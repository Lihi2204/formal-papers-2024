module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark K. Transtrum, Gus L. W. Hart, Tyler J.
   Jarvis, Jared P. Whitehead, "eGAD! double descent is explained by Generalized Aliasing
   Decomposition", arXiv:2408.08294, https://arxiv.org/abs/2408.08294. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# ODE Collocation, Sturm–Liouville Sine Basis, and Legendre Design Matrices

Formalizes the differential-equation collocation and Legendre-node applications of
`arXiv:2408.08294` (Sections 3.3 and 4.1.2):

- **ODE collocation (`sec:collocation`, `\label{eq:collocation}`, `\label{eq:ODEexample}`)**:
  `collocationDesignMatrix`, `collocationDesignMatrix_mulVec`, `bvpExactSol`, `bvpExactSol_unique`,
  `bvpExactSol_unique_of_contDiff`, `sineBasis`, `deriv_deriv_sineBasis`, `sineCollocNode`,
  `sum_sineBasis_mul_sineCollocNode`, `sineCollocMatrix`, `sineCollocMatrix_transpose_mul_self`,
  `l2_opNorm_pinv_sineCollocMatrix`, `isUnit_sineCollocMatrix`.
- **Legendre basis and Gauss–Legendre nodes (`sec:discussion`)**: `legendre_natDegree`,
  `legendre_eval_one`, `legendre_l2_orthogonal`, `gaussLegendreNodes`,
  `eval_legendre_gaussLegendreNodes`, `legendreDesignMatrix`,
  `isUnit_legendreDesignMatrix_iff_injective`,
  `isUnit_legendreDesignMatrix_gaussLegendreNodes`.
- **Non-vacuity witnesses**: `sineCollocation_bvp_witness_two`,
  `legendre_gaussLegendre_witness_two`.

## Source correspondence

- Section `\ref{sec:collocation}`, Eqs. `\label{eq:collocation}` and `\label{eq:ODEexample}`:
  `collocationDesignMatrix`, `collocationDesignMatrix_mulVec`, `bvpExactSol`, `bvpExactSol_unique`,
  `bvpExactSol_unique_of_contDiff`, `sineBasis`, `deriv_deriv_sineBasis`, `sineCollocNode`,
  `sum_sineBasis_mul_sineCollocNode`, `sineCollocMatrix`, `sineCollocMatrix_transpose_mul_self`,
  `l2_opNorm_pinv_sineCollocMatrix`, `isUnit_sineCollocMatrix`.
- Section `\ref{sec:discussion}` ("Choosing Training Points"): `legendre_natDegree`,
  `legendre_eval_one`, `legendre_l2_orthogonal`, `gaussLegendreNodes`,
  `eval_legendre_gaussLegendreNodes`, `legendreDesignMatrix`, `det_legendreDesignMatrix_eq`,
  `isUnit_legendreDesignMatrix_iff_injective`, `isUnit_legendreDesignMatrix_gaussLegendreNodes`.

## Formalization notes

None.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Polynomial Real

namespace Papers.arxiv_2408_08294

private lemma l2_opNorm_one_eq_one_real {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    ‖(1 : Matrix α α ℝ)‖ = 1 := by
  refine le_antisymm Matrix.l2_opNorm_one_le ?_
  obtain ⟨i₀⟩ := ‹Nonempty α›
  let e : EuclideanSpace ℝ α := WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
  have he : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by simp [e]
    exact (sq_eq_one_iff.mp hsq).resolve_right fun h ↦ by linarith [norm_nonneg e]
  have hle := (1 : Matrix α α ℝ).l2_opNorm_mulVec e
  rw [Matrix.one_mulVec] at hle
  change ‖e‖ ≤ ‖(1 : Matrix α α ℝ)‖ * ‖e‖ at hle
  rwa [he, mul_one] at hle

/-! ### 1. Differential Equation Collocation and Sturm–Liouville Sine Basis -/

section CollocationBVP

/-- Collocation design matrix `(M_TM)_{i,ℓ} = (L_op ψ_ℓ)(x_i)` reducing a linear operator equation
`L_op u = f` in basis `ψ` at collocation points `x_i` to linear regression `M_TM θ = f(x)`. -/
def collocationDesignMatrix {n m : ℕ} (L_op : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (ψ : ℕ → ℝ → ℝ)
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i ℓ ↦ L_op (ψ ℓ.1) (x i)

/-- Defining equation for `collocationDesignMatrix`. -/
theorem collocationDesignMatrix_def {n m : ℕ} (L_op : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (ψ : ℕ → ℝ → ℝ)
    (x : Fin n → ℝ) :
    collocationDesignMatrix (m := m) L_op ψ x = Matrix.of fun i ℓ ↦ L_op (ψ ℓ.1) (x i) := by rfl

@[simp, grind =]
theorem collocationDesignMatrix_apply {n m : ℕ} (L_op : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (ψ : ℕ → ℝ → ℝ)
    (x : Fin n → ℝ) (i : Fin n) (ℓ : Fin m) :
    collocationDesignMatrix (m := m) L_op ψ x i ℓ = L_op (ψ ℓ.1) (x i) := by rfl

/-- Collocation-to-regression equivalence: `(M_TM θ)_i = L_op (∑_ℓ θ_ℓ ψ_ℓ) (x_i)`. -/
theorem collocationDesignMatrix_mulVec {n m : ℕ} (L_op : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (ψ : ℕ → ℝ → ℝ)
    (x : Fin n → ℝ) (θ : Fin m → ℝ) (i : Fin n) :
    (collocationDesignMatrix (m := m) L_op ψ x *ᵥ θ) i =
      L_op (∑ ℓ : Fin m, θ ℓ • ψ ℓ.1) (x i) := by
  simp only [Matrix.mulVec, dotProduct, collocationDesignMatrix_apply, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Exact solution `u(x) = (x³ - π² x) / 6` to the Dirichlet boundary value problem
`u''(x) = x`, `u(0) = u(π) = 0`. -/
noncomputable def bvpExactSol (x : ℝ) : ℝ := (x ^ 3 - Real.pi ^ 2 * x) / 6

/-- Defining equation for `bvpExactSol`. -/
theorem bvpExactSol_def : bvpExactSol = fun x ↦ (x ^ 3 - Real.pi ^ 2 * x) / 6 := by rfl

@[simp, grind =]
theorem bvpExactSol_apply (x : ℝ) : bvpExactSol x = (x ^ 3 - Real.pi ^ 2 * x) / 6 := by rfl

/-- Left Dirichlet boundary value `bvpExactSol 0 = 0`. -/
theorem bvpExactSol_zero : bvpExactSol 0 = 0 := by simp

/-- Right Dirichlet boundary value `bvpExactSol π = 0`. -/
theorem bvpExactSol_pi : bvpExactSol Real.pi = 0 := by simp [bvpExactSol_apply]; ring

/-- First derivative of `bvpExactSol`. -/
theorem hasDerivAt_bvpExactSol (x : ℝ) :
    HasDerivAt bvpExactSol ((3 * x ^ 2 - Real.pi ^ 2) / 6) x := by
  rw [bvpExactSol_def]
  exact (((hasDerivAt_pow 3 x).sub
    ((hasDerivAt_id x).const_mul (Real.pi ^ 2))).div_const 6).congr_deriv (by ring)

/-- Derivative formula `deriv bvpExactSol x = (3 x² - π²) / 6`. -/
theorem deriv_bvpExactSol (x : ℝ) : deriv bvpExactSol x = (3 * x ^ 2 - Real.pi ^ 2) / 6 :=
  (hasDerivAt_bvpExactSol x).deriv

/-- Second derivative `HasDerivAt (deriv bvpExactSol) x x`. -/
theorem hasDerivAt_deriv_bvpExactSol (x : ℝ) : HasDerivAt (deriv bvpExactSol) x x := by
  rw [show deriv bvpExactSol = fun t : ℝ ↦ (3 * t ^ 2 - Real.pi ^ 2) / 6 from
    funext deriv_bvpExactSol]
  exact ((((hasDerivAt_pow 2 x).const_mul 3).sub
    (hasDerivAt_const x (Real.pi ^ 2))).div_const 6).congr_deriv (by ring)

/-- Exact ODE verification `bvpExactSol''(x) = x`. -/
theorem deriv_deriv_bvpExactSol (x : ℝ) : deriv (deriv bvpExactSol) x = x :=
  (hasDerivAt_deriv_bvpExactSol x).deriv

/-- **Uniqueness for the Dirichlet BVP `u''(x) = x` on `[0, π]`**: any `u` with
`HasDerivAt u (u' x) x` and `HasDerivAt u' x x` on `[0, π]` and `u(0) = u(π) = 0` equals
`bvpExactSol` on `[0, π]`. -/
theorem bvpExactSol_unique {u u' : ℝ → ℝ}
    (hu : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, HasDerivAt u (u' x) x)
    (hu' : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, HasDerivAt u' x x)
    (hu0 : u 0 = 0) (hupi : u Real.pi = 0)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) Real.pi) : u x = bvpExactSol x := by
  let w : ℝ → ℝ := fun t ↦ u t - bvpExactSol t
  let w' : ℝ → ℝ := fun t ↦ u' t - deriv bvpExactSol t
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hpi_mem : Real.pi ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  have hw'_const : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, w' t = w' 0 := fun t ht ↦ by
    have hmv := (convex_Icc (0 : ℝ) Real.pi).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := (0 : ℝ)) (f := w') (f' := fun _ ↦ (0 : ℝ))
      (fun s hs ↦ (((hu' s hs).sub (hasDerivAt_deriv_bvpExactSol s)).congr_deriv
        (sub_self s)).hasDerivWithinAt) (fun _ _ ↦ by simp) h0_mem ht
    rw [zero_mul, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero] at hmv; exact hmv
  let c : ℝ := w' 0
  let g : ℝ → ℝ := fun t ↦ w t - c * t
  have hg_const : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, g t = g 0 := fun t ht ↦ by
    have hmv := (convex_Icc (0 : ℝ) Real.pi).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := (0 : ℝ)) (f := g) (f' := fun _ ↦ (0 : ℝ))
      (fun s hs ↦ by
        have hws : HasDerivAt w (w' s) s := (hu s hs).sub
          ((hasDerivAt_bvpExactSol s).congr_deriv (deriv_bvpExactSol s).symm)
        have hgs : HasDerivAt g (w' s - c) s :=
          hws.sub (((hasDerivAt_id s).const_mul c).congr_deriv (mul_one c))
        rw [hw'_const s hs, sub_self] at hgs; exact hgs.hasDerivWithinAt)
      (fun _ _ ↦ by simp) h0_mem ht
    rw [zero_mul, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero] at hmv; exact hmv
  have hg0 : g 0 = 0 := by simp [g, w, hu0]
  have hw_lin : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, w t = c * t := fun t ht ↦ by
    have h := hg_const t ht; rw [hg0] at h; exact sub_eq_zero.mp h
  have hc_pi : c * Real.pi = 0 := by
    rw [← hw_lin Real.pi hpi_mem]; dsimp [w]; rw [hupi, bvpExactSol_pi, sub_self]
  have hc0 : c = 0 := (mul_eq_zero.mp hc_pi).resolve_right Real.pi_ne_zero
  have hwx := hw_lin x hx; rw [hc0, zero_mul] at hwx; exact sub_eq_zero.mp hwx

/-- `ContDiff ℝ 2` formulation of uniqueness for `u''(x) = x`, `u(0) = u(π) = 0` on `[0, π]`. -/
theorem bvpExactSol_unique_of_contDiff {u : ℝ → ℝ} (hcd : ContDiff ℝ 2 u)
    (hode : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, deriv (deriv u) x = x)
    (hu0 : u 0 = 0) (hupi : u Real.pi = 0)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) Real.pi) : u x = bvpExactSol x := by
  refine bvpExactSol_unique (u' := deriv u)
    (fun t _ ↦ (hcd.differentiable (by norm_num) t).hasDerivAt)
    (fun t ht ↦ ?_) hu0 hupi hx
  have hd1 : Differentiable ℝ (deriv u) := (hcd.iterate_deriv' 1 1).differentiable (by norm_num)
  simpa [hode t ht] using (hd1 t).hasDerivAt

/-- Sturm–Liouville sine basis function `ψ_ℓ(x) = sin(ℓ x)`. -/
noncomputable def sineBasis (ℓ : ℕ) (x : ℝ) : ℝ := Real.sin ((ℓ : ℝ) * x)

/-- Defining equation for `sineBasis`. -/
theorem sineBasis_def (ℓ : ℕ) : sineBasis ℓ = fun x ↦ Real.sin ((ℓ : ℝ) * x) := by rfl

@[simp, grind =]
theorem sineBasis_apply (ℓ : ℕ) (x : ℝ) : sineBasis ℓ x = Real.sin ((ℓ : ℝ) * x) := by rfl

/-- Left boundary condition `ψ_ℓ(0) = 0`. -/
theorem sineBasis_zero (ℓ : ℕ) : sineBasis ℓ 0 = 0 := by simp

/-- Right boundary condition `ψ_ℓ(π) = 0`. -/
theorem sineBasis_pi (ℓ : ℕ) : sineBasis ℓ Real.pi = 0 := by simp [sineBasis_apply]

/-- First derivative of `sineBasis ℓ`. -/
theorem hasDerivAt_sineBasis (ℓ : ℕ) (x : ℝ) :
    HasDerivAt (sineBasis ℓ) ((ℓ : ℝ) * Real.cos ((ℓ : ℝ) * x)) x := by
  rw [sineBasis_def]
  exact ((Real.hasDerivAt_sin ((ℓ : ℝ) * x)).comp x
    (((hasDerivAt_id x).const_mul (ℓ : ℝ)).congr_deriv (mul_one (ℓ : ℝ)))).congr_deriv (by ring)

/-- Eigenfunction identity `ψ_ℓ''(x) = -ℓ² ψ_ℓ(x)`. -/
theorem deriv_deriv_sineBasis (ℓ : ℕ) (x : ℝ) :
    deriv (deriv (sineBasis ℓ)) x = -((ℓ : ℝ) ^ 2) * sineBasis ℓ x := by
  rw [show deriv (sineBasis ℓ) = fun t ↦ (ℓ : ℝ) * Real.cos ((ℓ : ℝ) * t) from
    funext fun t ↦ (hasDerivAt_sineBasis ℓ t).deriv]
  have h := ((Real.hasDerivAt_cos ((ℓ : ℝ) * x)).comp x
    (((hasDerivAt_id x).const_mul (ℓ : ℝ)).congr_deriv (mul_one (ℓ : ℝ)))).const_mul (ℓ : ℝ)
  simpa using (h.congr_deriv (by simp; ring)).deriv

/-- Uniform interior collocation nodes `x_j = π(j + 1)/(n + 1)` on `(0, π)`. -/
noncomputable def sineCollocNode (n : ℕ) (j : Fin n) : ℝ :=
  Real.pi * ((j : ℝ) + 1) / ((n : ℝ) + 1)

/-- Defining equation for `sineCollocNode`. -/
theorem sineCollocNode_def (n : ℕ) :
    sineCollocNode n = fun j : Fin n ↦ Real.pi * ((j : ℝ) + 1) / ((n : ℝ) + 1) := by rfl

@[simp, grind =]
theorem sineCollocNode_apply (n : ℕ) (j : Fin n) :
    sineCollocNode n j = Real.pi * ((j : ℝ) + 1) / ((n : ℝ) + 1) := by rfl

private lemma cos_int_eq_natAbs (m : ℤ) (x : ℝ) :
    Real.cos ((m : ℝ) * x) = Real.cos ((m.natAbs : ℝ) * x) := by
  rcases Int.natAbs_eq m with h | h <;> conv_lhs => rw [h]
  · simp
  · simp [neg_mul, Real.cos_neg]

private lemma sum_range_cos_pi_div_nat (n : ℕ) {m : ℕ} (hm0 : 0 < m) (hm_lt : m < 2 * (n + 1)) :
    ∑ j ∈ Finset.range (n + 1), Real.cos ((m : ℝ) * (Real.pi / ((n : ℝ) + 1)) * j) =
      if Even m then 0 else 1 := by
  let a : ℝ := (m : ℝ) * (Real.pi / ((n : ℝ) + 1))
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have ha_ne : ∀ k : ℤ, a ≠ k * (2 * Real.pi) := fun k hk ↦ by
    have hmul : (m : ℝ) = k * (2 * ((n : ℝ) + 1)) := by
      calc (m : ℝ) = a * ((n : ℝ) + 1) / Real.pi := by
            simp only [a]; field_simp [Real.pi_ne_zero, hn1]
        _ = (k * (2 * Real.pi)) * ((n : ℝ) + 1) / Real.pi := by rw [hk]
        _ = k * (2 * ((n : ℝ) + 1)) := by field_simp [Real.pi_ne_zero]
    have hmulZ : (m : ℤ) = k * (2 * ((n : ℤ) + 1)) := by exact_mod_cast hmul
    rcases le_or_gt k 0 with hk0 | hk1
    · have : k * (2 * ((n : ℤ) + 1)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk0 (by omega)
      omega
    · have : 2 * ((n : ℤ) + 1) ≤ k * (2 * ((n : ℤ) + 1)) := le_mul_of_one_le_left (by omega) hk1
      omega
  have hsum := Real.sum_cos (n + 1) ha_ne 0
  have hrew : (∑ j ∈ Finset.range (n + 1),
      Real.cos ((m : ℝ) * (Real.pi / ((n : ℝ) + 1)) * j)) =
      ∑ j ∈ Finset.range (n + 1), Real.cos (a * j + 0) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [a]
  rw [hrew, hsum]
  have hsin_a_pos : 0 < Real.sin (a / 2) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    have hm_real : (m : ℝ) < 2 * ((n : ℝ) + 1) := by exact_mod_cast hm_lt
    rw [show a / 2 = (m : ℝ) * Real.pi / (2 * ((n : ℝ) + 1)) by
        simp only [a]; field_simp [hn1], div_lt_iff₀ (by positivity)]
    linarith [mul_lt_mul_of_pos_right hm_real Real.pi_pos]
  have harg1 : ((n + 1 : ℕ) : ℝ) * a / 2 = (m : ℝ) * Real.pi / 2 := by
    push_cast; dsimp only [a]; field_simp [hn1]
  have harg2 : (((n + 1 : ℕ) : ℝ) - 1) * a / 2 + 0 = (m : ℝ) * Real.pi / 2 - a / 2 := by
    rw [add_zero, sub_mul, one_mul, sub_div, harg1]
  rw [harg1, harg2]
  split_ifs with heven
  · obtain ⟨r, rfl⟩ := heven
    rw [show (((r + r : ℕ) : ℝ) * Real.pi / 2) = (r : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi, zero_mul, zero_div]
  · obtain ⟨r, hr⟩ := Nat.odd_iff.mpr (Nat.not_even_iff.mp heven)
    have hm_eq : (m : ℝ) * Real.pi / 2 = (r : ℝ) * Real.pi + Real.pi / 2 := by
      rw [hr]; push_cast; ring
    rw [hm_eq, Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, Real.cos_pi_div_two,
      Real.sin_pi_div_two, mul_zero, mul_one, zero_add,
      show (r : ℝ) * Real.pi + Real.pi / 2 - a / 2 =
        (r : ℝ) * Real.pi + (Real.pi / 2 - a / 2) by ring,
      Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, Real.cos_pi_div_two_sub,
      zero_mul, sub_zero, ← mul_assoc, ← mul_pow,
      show (-1 : ℝ) * (-1) = 1 by norm_num, one_pow, one_mul, div_self hsin_a_pos.ne']

private lemma sum_range_cos_pi_div (n : ℕ) {m : ℤ}
    (hm_lo : -(2 * ((n : ℤ) + 1)) < m) (hm_hi : m < 2 * ((n : ℤ) + 1)) :
    ∑ j ∈ Finset.range (n + 1), Real.cos ((m : ℝ) * (Real.pi / ((n : ℝ) + 1)) * j) =
      if m = 0 then (n : ℝ) + 1 else if Even m then 0 else 1 := by
  have hrew : ∀ j : ℕ, Real.cos ((m : ℝ) * (Real.pi / ((n : ℝ) + 1)) * j) =
      Real.cos ((m.natAbs : ℝ) * (Real.pi / ((n : ℝ) + 1)) * j) := fun j ↦ by
    rw [mul_assoc, mul_assoc ((m.natAbs : ℝ)), cos_int_eq_natAbs]
  simp_rw [hrew]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · rw [sum_range_cos_pi_div_nat n (Int.natAbs_pos.mpr hm0) (by omega)]
    simp [hm0, Int.natAbs_even]

/-- **Discrete orthogonality of Sturm–Liouville sine basis** at uniform collocation nodes
`x_j = π(j + 1)/(n + 1)` for `1 ≤ k, l ≤ n`. -/
theorem sum_sineBasis_mul_sineCollocNode {n k l : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hl1 : 1 ≤ l) (hln : l ≤ n) :
    ∑ j : Fin n, sineBasis k (sineCollocNode n j) * sineBasis l (sineCollocNode n j) =
      if k = l then ((n : ℝ) + 1) / 2 else 0 := by
  have hfin : ∑ j : Fin n,
      sineBasis k (sineCollocNode n j) * sineBasis l (sineCollocNode n j) =
      ∑ j ∈ Finset.range (n + 1),
        Real.sin ((k : ℝ) * (Real.pi * (j : ℝ) / ((n : ℝ) + 1))) *
          Real.sin ((l : ℝ) * (Real.pi * (j : ℝ) / ((n : ℝ) + 1))) := by
    simp only [sineBasis_apply, sineCollocNode_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦
      Real.sin ((k : ℝ) * (Real.pi * ((j : ℝ) + 1) / ((n : ℝ) + 1))) *
        Real.sin ((l : ℝ) * (Real.pi * ((j : ℝ) + 1) / ((n : ℝ) + 1)))),
      Finset.sum_range_succ' (fun j ↦
        Real.sin ((k : ℝ) * (Real.pi * (j : ℝ) / ((n : ℝ) + 1))) *
          Real.sin ((l : ℝ) * (Real.pi * (j : ℝ) / ((n : ℝ) + 1)))) n]
    simp
  have h2sum : 2 * ∑ j ∈ Finset.range (n + 1),
      Real.sin ((k : ℝ) * (Real.pi * (j : ℝ) / ((n : ℝ) + 1))) *
        Real.sin ((l : ℝ) * (Real.pi * (j : ℝ) / ((n : ℝ) + 1))) =
      (∑ j ∈ Finset.range (n + 1),
        Real.cos ((((k : ℤ) - l : ℤ) : ℝ) * (Real.pi / ((n : ℝ) + 1)) * j)) -
      (∑ j ∈ Finset.range (n + 1),
        Real.cos ((((k : ℤ) + l : ℤ) : ℝ) * (Real.pi / ((n : ℝ) + 1)) * j)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, Real.two_mul_sin_mul_sin]
    congr 2 <;> [push_cast; push_cast] <;> ring
  have hdiff := sum_range_cos_pi_div n (m := (k : ℤ) - l) (by omega) (by omega)
  have hadd := sum_range_cos_pi_div n (m := (k : ℤ) + l) (by omega) (by omega)
  have hval : 2 * ∑ j : Fin n,
      sineBasis k (sineCollocNode n j) * sineBasis l (sineCollocNode n j) =
      if k = l then (n : ℝ) + 1 else 0 := by
    rw [hfin, h2sum, hdiff, hadd]
    by_cases hkl : k = l
    · subst hkl
      have hadd0 : (k : ℤ) + k ≠ 0 := by omega
      have hev : Even ((k : ℤ) + k) := ⟨k, by omega⟩
      simp [hadd0, hev]
    · have hne_sub : (k : ℤ) - l ≠ 0 := by omega
      have hne_add : (k : ℤ) + l ≠ 0 := by omega
      have hev_iff : Even ((k : ℤ) - l) ↔ Even ((k : ℤ) + l) := by
        rw [Int.even_sub, Int.even_add]
      simp only [hkl, ↓reduceIte, hne_sub, hne_add, hev_iff]
      split_ifs <;> ring
  split_ifs at hval ⊢ with hkl <;> linarith

/-- Normalized sine collocation design matrix `M_{j,ℓ} = √(2 / (n + 1)) sin((ℓ + 1) x_j)`. -/
noncomputable def sineCollocMatrix (n m : ℕ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun j ℓ ↦ Real.sqrt (2 / ((n : ℝ) + 1)) * sineBasis (ℓ.1 + 1) (sineCollocNode n j)

/-- Defining equation for `sineCollocMatrix`. -/
theorem sineCollocMatrix_def (n m : ℕ) :
    sineCollocMatrix n m = Matrix.of fun j ℓ ↦
      Real.sqrt (2 / ((n : ℝ) + 1)) * sineBasis (ℓ.1 + 1) (sineCollocNode n j) := by rfl

@[grind =]
theorem sineCollocMatrix_apply (n m : ℕ) (j : Fin n) (ℓ : Fin m) :
    sineCollocMatrix n m j ℓ =
      Real.sqrt (2 / ((n : ℝ) + 1)) * sineBasis (ℓ.1 + 1) (sineCollocNode n j) := by rfl

/-- For `m ≤ n`, the normalized sine collocation matrix has orthonormal columns `Mᵀ * M = 1`. -/
theorem sineCollocMatrix_transpose_mul_self {n m : ℕ} (hm : m ≤ n) :
    (sineCollocMatrix n m)ᵀ * sineCollocMatrix n m = 1 := by
  ext k l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sineCollocMatrix_apply, Matrix.one_apply]
  have hpos : (0 : ℝ) ≤ 2 / ((n : ℝ) + 1) := by positivity
  have hsum : ∑ j : Fin n,
      (Real.sqrt (2 / ((n : ℝ) + 1)) * sineBasis (k.1 + 1) (sineCollocNode n j)) *
        (Real.sqrt (2 / ((n : ℝ) + 1)) * sineBasis (l.1 + 1) (sineCollocNode n j)) =
      (2 / ((n : ℝ) + 1)) * ∑ j : Fin n,
        sineBasis (k.1 + 1) (sineCollocNode n j) * sineBasis (l.1 + 1) (sineCollocNode n j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (Real.sqrt (2 / ((n : ℝ) + 1)) * sineBasis (k.1 + 1) (sineCollocNode n j)) *
        (Real.sqrt (2 / ((n : ℝ) + 1)) * sineBasis (l.1 + 1) (sineCollocNode n j)) =
        (Real.sqrt (2 / ((n : ℝ) + 1)) * Real.sqrt (2 / ((n : ℝ) + 1))) *
        (sineBasis (k.1 + 1) (sineCollocNode n j) *
          sineBasis (l.1 + 1) (sineCollocNode n j)) by ring, Real.mul_self_sqrt hpos]
  rw [hsum, sum_sineBasis_mul_sineCollocNode (by omega) (by omega) (by omega) (by omega)]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  by_cases hkl : k = l
  · subst hkl; simp only [↓reduceIte]; field_simp [hn1]
  · have hkl_val : k.1 ≠ l.1 := Fin.val_ne_of_ne hkl
    simp [hkl, hkl_val]

/-- Any real matrix with `1 ≤ m` orthonormal columns (`Mᵀ * M = 1`) has `M.pinv = Mᵀ` and
unit pseudoinverse norm `‖M.pinv‖ = 1`. -/
theorem l2_opNorm_pinv_eq_one_of_transpose_mul_self {n m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin n) (Fin m) ℝ) (horth : Mᵀ * M = 1) :
    M.pinv = Mᵀ ∧ ‖M.pinv‖ = 1 := by
  have hH : Mᴴ = Mᵀ := Matrix.conjTranspose_eq_transpose_of_trivial M
  have hpinv : M.pinv = Mᵀ := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_assoc, horth, Matrix.mul_one]
    · rw [horth, Matrix.one_mul]
    · rw [← hH]; exact Matrix.isHermitian_mul_conjTranspose_self M
    · rw [← hH, hH, horth]; exact Matrix.isHermitian_one
  refine ⟨hpinv, ?_⟩
  rw [hpinv, ← hH, Matrix.l2_opNorm_conjTranspose]
  have hsq : ‖M‖ * ‖M‖ = ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hH, horth]
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [l2_opNorm_one_eq_one_real] at hsq
  have hsq' : ‖M‖ ^ 2 = 1 := by linarith [sq ‖M‖]
  exact (sq_eq_one_iff.mp hsq').resolve_right fun h ↦ by linarith [norm_nonneg M]

/-- For `1 ≤ m ≤ n`, `sineCollocMatrix n m` satisfies `M.pinv = Mᵀ` and `‖M.pinv‖ = 1`. -/
theorem l2_opNorm_pinv_sineCollocMatrix {n m : ℕ} (hm0 : 0 < m) (hm : m ≤ n) :
    (sineCollocMatrix n m).pinv = (sineCollocMatrix n m)ᵀ ∧
      ‖(sineCollocMatrix n m).pinv‖ = 1 :=
  l2_opNorm_pinv_eq_one_of_transpose_mul_self hm0 (sineCollocMatrix n m)
    (sineCollocMatrix_transpose_mul_self hm)

/-- At `m = n`, `sineCollocMatrix n n` is invertible (`IsUnit`). -/
theorem isUnit_sineCollocMatrix (n : ℕ) : IsUnit (sineCollocMatrix n n) := by
  have hsq : (sineCollocMatrix n n).det ^ 2 = 1 := by
    have h := congrArg Matrix.det (sineCollocMatrix_transpose_mul_self (n := n) le_rfl)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    linarith [sq (sineCollocMatrix n n).det]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0; rw [h0] at hsq; norm_num at hsq

end CollocationBVP

/-! ### 2. Legendre Polynomial Basis and Gauss–Legendre Nodes -/

section LegendreBasis

/-- Degree of the `k`-th Legendre polynomial. -/
theorem legendre_natDegree (k : ℕ) : (Polynomial.legendre k).natDegree = k :=
  Polynomial.natDegree_legendre k

/-- Normalization `P_k(1) = 1` of the `k`-th Legendre polynomial. -/
theorem legendre_eval_one (k : ℕ) : (Polynomial.legendre k).eval 1 = 1 :=
  Polynomial.legendre_eval_one k

/-- `L²([-1, 1])` orthogonality of classical Legendre polynomials. -/
theorem legendre_l2_orthogonal (m k : ℕ) :
    ∫ t in (-1 : ℝ)..1, (Polynomial.legendre m).eval t * (Polynomial.legendre k).eval t =
      if m = k then 2 / (2 * (m : ℝ) + 1) else 0 :=
  Polynomial.integral_legendre_mul_legendre m k

/-- The `n` Legendre–Gauss nodes on `(-1, 1)`, rescaled from `Quadrature.gaussLegendreUnitNodes`.
-/
noncomputable def gaussLegendreNodes (n : ℕ) (j : Fin n) : ℝ :=
  2 * Quadrature.gaussLegendreUnitNodes (n - 1) ⟨j.1, by have := j.isLt; omega⟩ - 1

/-- Defining equation for `gaussLegendreNodes`. -/
theorem gaussLegendreNodes_def (n : ℕ) :
    gaussLegendreNodes n = fun j : Fin n ↦
      2 * Quadrature.gaussLegendreUnitNodes (n - 1) ⟨j.1, by have := j.isLt; omega⟩ - 1 := by
  rfl

@[simp, grind =]
theorem gaussLegendreNodes_apply (n : ℕ) (j : Fin n) :
    gaussLegendreNodes n j =
      2 * Quadrature.gaussLegendreUnitNodes (n - 1) ⟨j.1, by have := j.isLt; omega⟩ - 1 := by
  rfl

/-- `gaussLegendreNodes n` is strictly increasing. -/
theorem strictMono_gaussLegendreNodes (n : ℕ) : StrictMono (gaussLegendreNodes n) := by
  intro i j hij
  simp only [gaussLegendreNodes_apply]
  have h := Quadrature.strictMono_gaussLegendreUnitNodes (n - 1) (show
    (⟨i.1, by have := i.isLt; omega⟩ : Fin (n - 1 + 1)) <
      ⟨j.1, by have := j.isLt; omega⟩ from hij)
  linarith

/-- The `n` Gauss–Legendre nodes are pairwise distinct. -/
theorem injective_gaussLegendreNodes (n : ℕ) : Function.Injective (gaussLegendreNodes n) :=
  (strictMono_gaussLegendreNodes n).injective

/-- Every Gauss–Legendre node lies strictly inside `(-1, 1)`. -/
theorem gaussLegendreNodes_mem_Ioo (n : ℕ) (j : Fin n) :
    gaussLegendreNodes n j ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hu := Quadrature.gaussLegendreUnitNodes_mem_Ioo (n - 1) ⟨j.1, by have := j.isLt; omega⟩
  rw [gaussLegendreNodes_apply]; constructor <;> linarith [hu.1, hu.2]

/-- Every `n`-point Gauss–Legendre node is a root of the `n`-th Legendre polynomial `P_n`. -/
theorem eval_legendre_gaussLegendreNodes (n : ℕ) (j : Fin n) :
    (Polynomial.legendre n).eval (gaussLegendreNodes n j) = 0 := by
  have hn : n - 1 + 1 = n := by have := j.isLt; omega
  rw [Polynomial.legendre_eval_eq_neg_one_pow_mul_aeval_add_one_div_two]
  have hmid : (gaussLegendreNodes n j + 1) / 2 =
      Quadrature.gaussLegendreUnitNodes (n - 1) ⟨j.1, by omega⟩ := by
    simp only [gaussLegendreNodes_apply]; ring
  have hroot := Quadrature.eval_shiftedLegendreReal_gaussLegendreUnitNodes (n - 1)
    ⟨j.1, by have := j.isLt; omega⟩
  rw [Quadrature.shiftedLegendreReal_def] at hroot
  have hshift : Polynomial.shiftedLegendre n = Polynomial.shiftedLegendre (n - 1 + 1) :=
    congrArg Polynomial.shiftedLegendre hn.symm
  rw [hmid, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hshift]
  have hmap : (Polynomial.shiftedLegendre (n - 1 + 1)).map (algebraMap ℤ ℝ) =
      (Polynomial.shiftedLegendre (n - 1 + 1)).map (Int.castRingHom ℝ) := rfl
  rw [hmap, hroot, mul_zero]

/-- Legendre polynomial design matrix `(M_TM)_{i,j} = P_j(t_i)`. -/
noncomputable def legendreDesignMatrix {n m : ℕ} (t : Fin n → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (Polynomial.legendre j.1).eval (t i)

/-- Defining equation for `legendreDesignMatrix`. -/
theorem legendreDesignMatrix_def {n m : ℕ} (t : Fin n → ℝ) :
    legendreDesignMatrix (m := m) t =
      Matrix.of fun i j ↦ (Polynomial.legendre j.1).eval (t i) := by rfl

@[grind =]
theorem legendreDesignMatrix_apply {n m : ℕ} (t : Fin n → ℝ) (i : Fin n) (j : Fin m) :
    legendreDesignMatrix (m := m) t i j = (Polynomial.legendre j.1).eval (t i) := by rfl

/-- Determinant relation between the square Legendre design matrix and the Vandermonde matrix
via `Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde`. -/
theorem det_legendreDesignMatrix_eq (n : ℕ) (t : Fin n → ℝ) :
    (legendreDesignMatrix (m := n) t).det =
      (Matrix.vandermonde t).det * ∏ j : Fin n, (Polynomial.legendre j.1).leadingCoeff := by
  let d : Fin n → ℝ := fun j ↦ (Polynomial.legendre j.1).leadingCoeff
  have hd_ne : ∀ j : Fin n, d j ≠ 0 := fun j ↦
    Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.legendre_ne_zero j.1)
  let p : Fin n → ℝ[X] := fun j ↦ Polynomial.C (d j)⁻¹ * Polynomial.legendre j.1
  have hp_deg : ∀ j : Fin n, (p j).natDegree = j.1 := fun j ↦ by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero (hd_ne j)), Polynomial.natDegree_legendre]
  have hp_monic : ∀ j : Fin n, (p j).Monic := fun j ↦ by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ (hd_ne j)
  have hfac : legendreDesignMatrix (m := n) t =
      (Matrix.of fun i j ↦ (p j).eval (t i)) * Matrix.diagonal d := by
    ext i j
    simp only [legendreDesignMatrix_apply, Matrix.mul_diagonal, Matrix.of_apply, p,
      Polynomial.eval_mul, Polynomial.eval_C]
    rw [mul_comm (d j)⁻¹, mul_assoc, inv_mul_cancel₀ (hd_ne j), mul_one]
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal,
    ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde t p hp_deg hp_monic]

/-- The square `n × n` Legendre design matrix is invertible iff `t` is injective. -/
theorem isUnit_legendreDesignMatrix_iff_injective {n : ℕ} (t : Fin n → ℝ) :
    IsUnit (legendreDesignMatrix (m := n) t) ↔ Function.Injective t := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_legendreDesignMatrix_eq,
    mul_ne_zero_iff]
  have hprod_ne : (∏ j : Fin n, (Polynomial.legendre j.1).leadingCoeff) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.legendre_ne_zero j.1)
  rw [Matrix.det_vandermonde_ne_zero_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hprod_ne⟩⟩

/-- Evaluating the first `n` Legendre polynomials at the `n` Legendre–Gauss nodes gives an
invertible design matrix. -/
theorem isUnit_legendreDesignMatrix_gaussLegendreNodes (n : ℕ) :
    IsUnit (legendreDesignMatrix (m := n) (gaussLegendreNodes n)) :=
  (isUnit_legendreDesignMatrix_iff_injective (gaussLegendreNodes n)).mpr
    (injective_gaussLegendreNodes n)

end LegendreBasis

/-! ### 3. Non-Vacuity Witnesses -/

section CollocationAndLegendreWitnesses

/-- Non-vacuity witness for ODE collocation and the Dirichlet BVP (`n = 2`). -/
theorem sineCollocation_bvp_witness_two :
    sineCollocNode 2 0 = Real.pi / 3 ∧ sineCollocNode 2 1 = 2 * Real.pi / 3 ∧
      (sineCollocMatrix 2 2)ᵀ * sineCollocMatrix 2 2 = 1 ∧
      ‖(sineCollocMatrix 2 2).pinv‖ = 1 ∧
      bvpExactSol (Real.pi / 2) = -(Real.pi ^ 3) / 16 ∧
      bvpExactSol 0 = 0 ∧ bvpExactSol Real.pi = 0 := by
  refine ⟨?_, ?_, sineCollocMatrix_transpose_mul_self (n := 2) le_rfl,
    (l2_opNorm_pinv_sineCollocMatrix (n := 2) (m := 2) (by decide) le_rfl).2, ?_,
    bvpExactSol_zero, bvpExactSol_pi⟩
  · simp [sineCollocNode_apply]; ring
  · simp [sineCollocNode_apply]; ring
  · simp [bvpExactSol_apply]; ring

/-- Non-vacuity witness for `2 × 2` Legendre design at Gauss–Legendre nodes in `(-1, 1)`. -/
theorem legendre_gaussLegendre_witness_two :
    IsUnit (legendreDesignMatrix (m := 2) (gaussLegendreNodes 2)) ∧
      (Polynomial.legendre 2).eval (gaussLegendreNodes 2 0) = 0 ∧
      gaussLegendreNodes 2 0 ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨isUnit_legendreDesignMatrix_gaussLegendreNodes 2,
    eval_legendre_gaussLegendreNodes 2 0, gaussLegendreNodes_mem_Ioo 2 0⟩

end CollocationAndLegendreWitnesses

end Papers.arxiv_2408_08294
