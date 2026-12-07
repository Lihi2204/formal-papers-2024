module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Gerald V. Dunne, Karen
   Yeats, "Tree-tubings and the combinatorics of resurgent Dyson-Schwinger equations",
   arXiv:2408.15883, https://arxiv.org/abs/2408.15883, DOI: https://doi.org/10.4171/AIHPD/215.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import Mathlib.Data.Rat.Init
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2408_15883.DSEAlgebra
public import Papers.arxiv_2408_15883.SeriesSystem

import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# RGE Recurrence, All-Orders DSE--RGE Equivalence, and Section 2 Errata

Formalizes the renormalization group equation (RGE) recurrence and all-orders equivalence with
the bivariate Dyson--Schwinger equation Eq. (1) from Section 2 of `arXiv:2408.15883v3`
(`resurgent_tubings.tex`), together with Errata 1--2, under standard Lean axioms:

1. **Bivariate $x$-Euler operator & RGE coefficients**: `eulerOpX`, `rgeNegCoeff`,
   `rgeNegSeries`, `rgePlusCoeff`, and `rgeNegCoeff_neg_eq_neg_rgePlusCoeff`.
2. **All-orders DSE $\leftrightarrow$ RGE equivalence**: PDEs `derivative_rgeNegSeries` and
   `derivative_ringInverse_rgeNegSeries`, tower representation
   `tower_eq_X_mul_factorial_coeff_ringInverse`, `coeff_rgePlusCoeff_of_tower`,
   `dseSolution_neg_eq_rgeNegSeries_of_tower` (`s = -1`), and
   `dseSolution_pos_eq_rescale_neg_rgeNegSeries_of_tower` (`s = 1`, $x \mapsto -x$).
3. **Section 2 Errata**: `erratum_1a_missing_const_one`, `erratum_1b_yukawa_sign_mismatch`,
   `erratum_2a_zero_index_rge`, and `erratum_2b_rge_pointing_sign`.

## Source correspondence

- `resurgent_tubings.tex` (`arXiv:2408.15883v3`):
  - Section 2, RGE & Eq. (1)--(2) `\label{eq anomalous dim}`: `rgeNegCoeff`, `rgePlusCoeff`,
    `dseSolution_neg_eq_rgeNegSeries_of_tower`,
    `dseSolution_pos_eq_rescale_neg_rgeNegSeries_of_tower`.

## Formalization Notes

- Section 2, `\label{eq tubing soln}` (`arXiv:2408.15883v3`): `erratum_1a_missing_const_one` and
  `erratum_1b_yukawa_sign_mismatch`.
- Section 2, RGE display (`arXiv:2408.15883v3`): `erratum_2a_zero_index_rge` and
  `erratum_2b_rge_pointing_sign`.
-/

public section

namespace Papers.arxiv_2408_15883

open Finset PowerSeries
open scoped BigOperators

section RGEAndEquivalence

variable {R : Type*} [CommRing R]

/-- Coefficientwise $x$-Euler operator $x \frac{\partial}{\partial x}$ acting on bivariate
formal power series `PowerSeries (PowerSeries R)`. -/
noncomputable def eulerOpX :
    PowerSeries (PowerSeries R) →ₗ[R] PowerSeries (PowerSeries R) where
  toFun F := PowerSeries.mk fun k ↦ eulerOp (coeff k F)
  map_add' F G := by ext k; simp [map_add]
  map_smul' r F := by
    ext k; simp only [PowerSeries.coeff_mk, coeff_smul, LinearMap.map_smul, RingHom.id_apply]

/-- Coefficient `[L^k] (eulerOpX F) = eulerOp ([L^k] F)`. -/
@[simp]
theorem coeff_eulerOpX (F : PowerSeries (PowerSeries R)) (k : ℕ) :
    coeff k (eulerOpX F) = eulerOp (coeff k F) := by
  dsimp [eulerOpX]; exact coeff_mk k _

private theorem eulerOpX_one : eulerOpX (1 : PowerSeries (PowerSeries R)) = 0 := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [coeff_eulerOpX, map_zero]; rcases k with _ | k <;> simp [coeff_one, eulerOp_def]

private theorem eulerOp_mul (f g : PowerSeries R) :
    eulerOp (f * g) = eulerOp f * g + f * eulerOp g := by
  rw [eulerOp_def, eulerOp_def, eulerOp_def, (PowerSeries.derivative).leibniz f g]
  simp only [smul_eq_mul]; ring

private theorem eulerOpX_mul (F G : PowerSeries (PowerSeries R)) :
    eulerOpX (F * G) = eulerOpX F * G + F * eulerOpX G := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [map_add, coeff_eulerOpX, coeff_mul, map_sum, coeff_mul, coeff_mul, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_; rw [eulerOp_mul, coeff_eulerOpX, coeff_eulerOpX]

private theorem pointingOp_X_mul (f : PowerSeries R) :
    pointingOp (X * f) = 2 * X * eulerOp f + X * f := by
  ext n; rcases n with _ | n
  · simp [coeff_pointingOp]
  · have h2 : (2 : PowerSeries R) * X * eulerOp f = X * (C (2 : R) * eulerOp f) := by
      rw [← map_ofNat C 2]; ring
    rw [coeff_pointingOp, coeff_succ_X_mul, map_add, h2, coeff_succ_X_mul, coeff_C_mul,
      coeff_succ_X_mul, coeff_eulerOp]
    push_cast; ring

private theorem pointingOp_C_mul (r : R) (f : PowerSeries R) :
    pointingOp (C r * f) = C r * pointingOp f := by
  ext n; rw [coeff_pointingOp, coeff_C_mul, coeff_C_mul, coeff_pointingOp]; ring

private theorem two_mul_eulerOp_sub (f : PowerSeries R) : 2 * eulerOp f - f = pointingOp f := by
  ext n; rw [map_sub, ← map_ofNat C 2, coeff_C_mul, coeff_eulerOp, coeff_pointingOp]; ring

section RGEBody

variable [Algebra ℚ R]

/-- Coefficients $\Gamma_k^-$ of the RGE series $G_-(x, L) = 1 + \sum_{k \ge 1} \Gamma_k^-(x) L^k$
defined by $\Gamma_0^- = 1$ and $\Gamma_{k+1}^- = \frac{1}{k+1} \gamma (1 - 2x\partial_x)
\Gamma_k^-$. Plugging in `-γ` yields $1 - \sum_{k \ge 1} \Gamma_k^+(x) L^k$. -/
noncomputable def rgeNegCoeff (γ : PowerSeries R) : ℕ → PowerSeries R
  | 0 => 1
  | k + 1 =>
      C (algebraMap ℚ R (((k + 1 : ℕ) : ℚ)⁻¹)) * γ * (-pointingOp (rgeNegCoeff γ k))

/-- Base case `rgeNegCoeff γ 0 = 1`. -/
@[simp] theorem rgeNegCoeff_zero (γ : PowerSeries R) : rgeNegCoeff γ 0 = 1 := by rfl

/-- Recurrence step for `rgeNegCoeff γ (k + 1)`. -/
theorem rgeNegCoeff_succ (γ : PowerSeries R) (k : ℕ) :
    rgeNegCoeff γ (k + 1) =
      C (algebraMap ℚ R (((k + 1 : ℕ) : ℚ)⁻¹)) * γ * (-pointingOp (rgeNegCoeff γ k)) := by rfl

/-- Formal bivariate series $\sum_{k \ge 0} \Gamma_k^-(x) L^k$. -/
noncomputable def rgeNegSeries (γ : PowerSeries R) : PowerSeries (PowerSeries R) :=
  PowerSeries.mk (rgeNegCoeff γ)

/-- Definitional characterization of `rgeNegSeries`. -/
theorem rgeNegSeries_def (γ : PowerSeries R) :
    rgeNegSeries γ = PowerSeries.mk (rgeNegCoeff γ) := by rfl

/-- Coefficient `[L^k] (rgeNegSeries γ) = rgeNegCoeff γ k`. -/
@[simp]
theorem coeff_rgeNegSeries (γ : PowerSeries R) (k : ℕ) :
    coeff k (rgeNegSeries γ) = rgeNegCoeff γ k := by
  rw [rgeNegSeries_def, coeff_mk]

/-- Constant coefficient `constantCoeff (rgeNegSeries γ) = 1`. -/
@[simp]
theorem constantCoeff_rgeNegSeries (γ : PowerSeries R) : constantCoeff (rgeNegSeries γ) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_rgeNegSeries, rgeNegCoeff_zero]

/-- Coefficients $\Gamma_k^+$ satisfying $\Gamma_0^+ = 1$, $\Gamma_1^+ = \gamma$, and
$\Gamma_{k+1}^+ = \frac{1}{k+1} \gamma (2x\partial_x - 1) \Gamma_k^+$ for $k \ge 1$. -/
noncomputable def rgePlusCoeff (γ : PowerSeries R) : ℕ → PowerSeries R
  | 0 => 1
  | 1 => γ
  | k + 2 =>
      C (algebraMap ℚ R (((k + 2 : ℕ) : ℚ)⁻¹)) * γ * pointingOp (rgePlusCoeff γ (k + 1))

/-- Base case `rgePlusCoeff γ 0 = 1`. -/
@[simp] theorem rgePlusCoeff_zero (γ : PowerSeries R) : rgePlusCoeff γ 0 = 1 := by rfl

/-- Degree-1 case `rgePlusCoeff γ 1 = γ`. -/
@[simp] theorem rgePlusCoeff_one (γ : PowerSeries R) : rgePlusCoeff γ 1 = γ := by rfl

/-- Recurrence step for `rgePlusCoeff γ (k + 2)`. -/
theorem rgePlusCoeff_add_two (γ : PowerSeries R) (k : ℕ) :
    rgePlusCoeff γ (k + 2) =
      C (algebraMap ℚ R (((k + 2 : ℕ) : ℚ)⁻¹)) * γ * pointingOp (rgePlusCoeff γ (k + 1)) := by rfl

/-- For every `k ≥ 1`, `rgeNegCoeff (-γ) k = - rgePlusCoeff γ k`. -/
theorem rgeNegCoeff_neg_eq_neg_rgePlusCoeff (γ : PowerSeries R) {k : ℕ} (hk : 1 ≤ k) :
    rgeNegCoeff (-γ) k = - rgePlusCoeff γ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · rw [rgeNegCoeff_succ, rgeNegCoeff_zero, rgePlusCoeff_one]
      have hpt : pointingOp (1 : PowerSeries R) = -1 := by
        ext n; rcases n with _ | n <;> simp [coeff_pointingOp]
      rw [hpt]; norm_num
    · rw [rgeNegCoeff_succ, ih (by omega), rgePlusCoeff_add_two, LinearMap.map_neg, neg_neg]
      ring

/-- The $L$-derivative PDE $\partial_L G_- = \gamma (2x \partial_x - 1) G_-$ for
$G_- = \mathrm{rgeNegSeries}\ (-\gamma)$. -/
theorem derivative_rgeNegSeries (γ : PowerSeries R) :
    PowerSeries.derivative (rgeNegSeries (-γ)) =
      C γ * (2 * eulerOpX (rgeNegSeries (-γ)) - rgeNegSeries (-γ)) := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [coeff_derivative, coeff_rgeNegSeries, rgeNegCoeff_succ, coeff_C_mul, map_sub,
    show ((2 : PowerSeries (PowerSeries R)) * eulerOpX (rgeNegSeries (-γ))) =
      C (2 : PowerSeries R) * eulerOpX (rgeNegSeries (-γ)) from by rw [← map_ofNat C 2],
    coeff_C_mul, coeff_eulerOpX, coeff_rgeNegSeries, two_mul_eulerOp_sub]
  have hcast : ((k : PowerSeries R) + 1) = C (algebraMap ℚ R (((k + 1 : ℕ) : ℚ))) := by
    rw [map_natCast, map_natCast, Nat.cast_succ]
  have hinv : algebraMap ℚ R (((k + 1 : ℕ) : ℚ)⁻¹) * algebraMap ℚ R ((k + 1 : ℕ) : ℚ) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), map_one]
  rw [hcast]
  calc C (algebraMap ℚ R (((k + 1 : ℕ) : ℚ)⁻¹)) * -γ * -pointingOp (rgeNegCoeff (-γ) k) *
          C (algebraMap ℚ R ((k + 1 : ℕ) : ℚ))
      = (C (algebraMap ℚ R (((k + 1 : ℕ) : ℚ)⁻¹)) * C (algebraMap ℚ R ((k + 1 : ℕ) : ℚ))) *
          (γ * pointingOp (rgeNegCoeff (-γ) k)) := by ring
    _ = γ * pointingOp (rgeNegCoeff (-γ) k) := by rw [← map_mul, hinv, map_one, one_mul]

/-- The dual $L$-derivative PDE $\partial_L H_- = \gamma (2x \partial_x + 1) H_-$ for
$H_- = G_-^{-1}$. -/
theorem derivative_ringInverse_rgeNegSeries (γ : PowerSeries R) :
    PowerSeries.derivative (Ring.inverse (rgeNegSeries (-γ))) =
      C γ * (2 * eulerOpX (Ring.inverse (rgeNegSeries (-γ))) +
        Ring.inverse (rgeNegSeries (-γ))) := by
  let G := rgeNegSeries (-γ); let H := Ring.inverse G
  change PowerSeries.derivative H = C γ * (2 * eulerOpX H + H)
  have hunit : IsUnit G :=
    isUnit_iff_constantCoeff.mpr ((constantCoeff_rgeNegSeries (-γ)).symm ▸ isUnit_one)
  let u : (PowerSeries (PowerSeries R))ˣ :=
    ⟨G, H, Ring.mul_inverse_cancel G hunit, Ring.inverse_mul_cancel G hunit⟩
  have hderiv : PowerSeries.derivative H = - H ^ 2 * PowerSeries.derivative G := by
    simpa [u] using PowerSeries.derivative_inv u
  have heuler : G * eulerOpX H + eulerOpX G * H = 0 := by
    have he := congrArg eulerOpX (Ring.mul_inverse_cancel G hunit)
    rw [eulerOpX_mul, eulerOpX_one] at he; simpa [add_comm] using he
  have heuler2 : H ^ 2 * eulerOpX G = - eulerOpX H := by
    have h2 : eulerOpX G * H = -(G * eulerOpX H) := eq_neg_of_add_eq_zero_right heuler
    calc H ^ 2 * eulerOpX G = H * (eulerOpX G * H) := by ring
      _ = -(H * G * eulerOpX H) := by rw [h2]; ring
      _ = -eulerOpX H := by rw [Ring.inverse_mul_cancel G hunit, one_mul]
  rw [hderiv, derivative_rgeNegSeries γ]
  calc -H ^ 2 * (C γ * (2 * eulerOpX G - G))
      = C γ * (-2 * (H ^ 2 * eulerOpX G) + H * (H * G)) := by ring
    _ = C γ * (2 * eulerOpX H + H) := by
        rw [heuler2, Ring.inverse_mul_cancel G hunit, mul_one]; ring

omit [Algebra ℚ R] in
private theorem tower_divisible {γ : PowerSeries R} {T : ℕ → PowerSeries R}
    (hγ0 : constantCoeff γ = 0) (_hT0 : T 0 = 0) (hT1 : T 1 = X)
    (hTstep : ∀ b ≥ 1, T (b + 1) = γ * pointingOp (T b)) :
    ∀ b n : ℕ, n < b → coeff n (T b) = 0 := by
  intro b; induction b with
  | zero => intro n hn; omega
  | succ b ih =>
    intro n hn; rcases b with _ | b
    · obtain rfl : n = 0 := by omega
      simp [hT1]
    · rw [hTstep (b + 1) (by omega), coeff_mul]
      refine sum_eq_zero fun p hp ↦ ?_
      have hp_sum : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.mp hp
      rcases eq_zero_or_pos p.1 with hp1 | hp1
      · rw [hp1, coeff_zero_eq_constantCoeff, hγ0, zero_mul]
      · rw [coeff_pointingOp, ih p.2 (by omega), mul_zero, mul_zero]

/-- All-orders finite $b$-sum expansion of $\Gamma_k^+$ for any tower `T` satisfying
$T_1 = x$, $T_{b+1} = \gamma (2x\partial_x - 1) T_b$, and $\gamma = \sum_{b \ge 1} c_{b-1} T_b$. -/
theorem coeff_rgePlusCoeff_of_tower (c : ℕ → R) (γ : PowerSeries R) (T : ℕ → PowerSeries R)
    (hγ0 : constantCoeff γ = 0) (hT0 : T 0 = 0) (hT1 : T 1 = X)
    (hTstep : ∀ b ≥ 1, T (b + 1) = γ * pointingOp (T b))
    (hγ_sum : ∀ n : ℕ, coeff n γ = ∑ b ∈ Icc 1 n, c (b - 1) * coeff n (T b)) :
    ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
      coeff n (rgePlusCoeff γ k) =
        algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * ∑ b ∈ Icc k n, c (b - k) * coeff n (T b) := by
  have hTdiv := tower_divisible hγ0 hT0 hT1 hTstep
  intro k hk; induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · intro n; rw [rgePlusCoeff_one, Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul]
      exact hγ_sum n
    · intro n; rw [rgePlusCoeff_add_two]
      let P : PowerSeries R := ∑ b ∈ Icc (k + 1) n,
        C (algebraMap ℚ R (((k + 1).factorial : ℚ)⁻¹) * c (b - (k + 1))) * T b
      have hagree : ∀ j ≤ n, coeff j (rgePlusCoeff γ (k + 1)) = coeff j P := fun j hj ↦ by
        rw [ih (by omega) j, show P = _ from rfl, map_sum]
        simp_rw [coeff_C_mul, mul_assoc]; rw [← mul_sum]; congr 1
        refine sum_subset (Finset.Icc_subset_Icc_right hj) fun b hb hbj ↦ ?_
        have hlt : j < b := by
          by_contra hle; exact hbj (mem_Icc.mpr ⟨(mem_Icc.mp hb).1, by omega⟩)
        rw [hTdiv b j hlt, mul_zero]
      have hmul_eq : coeff n (γ * pointingOp (rgePlusCoeff γ (k + 1))) =
          coeff n (γ * pointingOp P) := by
        rw [coeff_mul, coeff_mul]; refine sum_congr rfl fun p hp ↦ ?_
        have hp_sum : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.mp hp
        rw [coeff_pointingOp, coeff_pointingOp, hagree p.2 (by omega)]
      rw [mul_assoc, coeff_C_mul, hmul_eq]
      have hP_eval : coeff n (γ * pointingOp P) = algebraMap ℚ R (((k + 1).factorial : ℚ)⁻¹) *
          ∑ b ∈ Icc (k + 1) n, c (b - (k + 1)) * coeff n (T (b + 1)) := by
        simp only [P, map_sum, mul_sum]
        have hsmul : ∀ b : ℕ, γ * pointingOp (C (algebraMap ℚ R (((k + 1).factorial : ℚ)⁻¹) *
              c (b - (k + 1))) * T b) =
            C (algebraMap ℚ R (((k + 1).factorial : ℚ)⁻¹) * c (b - (k + 1))) *
              (γ * pointingOp (T b)) := fun b ↦ by rw [pointingOp_C_mul, mul_left_comm]
        simp_rw [hsmul, coeff_C_mul, mul_assoc, ← mul_sum]; congr 1
        refine sum_congr rfl fun b hb ↦ ?_
        rw [hTstep b (by have := (mem_Icc.mp hb).1; omega)]
      rw [hP_eval]
      have hreindex : ∑ b ∈ Icc (k + 1) n, c (b - (k + 1)) * coeff n (T (b + 1)) =
          ∑ b' ∈ Icc (k + 2) n, c (b' - (k + 2)) * coeff n (T b') := by
        have h0 : ∀ b' ∈ Icc (k + 2) (n + 1), b' ∉ Icc (k + 2) n →
            c (b' - (k + 2)) * coeff n (T b') = 0 := fun b' hb' hnot ↦ by
          have hlt : n < b' := by
            by_contra hle; exact hnot (mem_Icc.mpr ⟨(mem_Icc.mp hb').1, by omega⟩)
          rw [hTdiv b' n hlt, mul_zero]
        have hbij : ∑ b ∈ Icc (k + 1) n, c (b - (k + 1)) * coeff n (T (b + 1)) =
            ∑ b' ∈ Icc (k + 2) (n + 1), c (b' - (k + 2)) * coeff n (T b') :=
          sum_nbij' (fun b ↦ b + 1) (fun b' ↦ b' - 1)
            (fun b hb ↦ by have := mem_Icc.mp hb; exact mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun b' hb' ↦ by have := mem_Icc.mp hb'; exact mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun _ _ ↦ by omega) (fun b' hb' ↦ by have := mem_Icc.mp hb'; omega)
            (fun _ _ ↦ by congr 2; omega)
        rw [hbij, sum_subset (Finset.Icc_subset_Icc_right (by omega)) h0]
      rw [hreindex, ← mul_assoc, ← map_mul, show (k + 2 : ℕ) = k + 1 + 1 from rfl]
      congr 2
      rw [Nat.factorial_succ (k + 1), Nat.cast_mul, mul_inv, mul_comm]

/-- For every $m \ge 0$, $T_{m+1}(x) = x \, m! \, [L^m] G_-(x, L)^{-1}$. -/
theorem tower_eq_X_mul_factorial_coeff_ringInverse (γ : PowerSeries R) (T : ℕ → PowerSeries R)
    (hT1 : T 1 = X) (hTstep : ∀ b ≥ 1, T (b + 1) = γ * pointingOp (T b)) (m : ℕ) :
    T (m + 1) = X * C ((m.factorial : ℕ) : R) * coeff m (Ring.inverse (rgeNegSeries (-γ))) := by
  induction m with
  | zero =>
    have h0 : coeff 0 (Ring.inverse (rgeNegSeries (-γ))) = 1 := by
      rw [coeff_ringInverse_of_const_one (constantCoeff_rgeNegSeries (-γ)) 0,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    rw [hT1, h0, Nat.factorial_zero, Nat.cast_one, map_one, mul_one, mul_one]
  | succ m ih =>
    have hpde := congrArg (coeff m) (derivative_ringInverse_rgeNegSeries γ)
    rw [coeff_derivative, coeff_C_mul, map_add,
      show ((2 : PowerSeries (PowerSeries R)) * eulerOpX (Ring.inverse (rgeNegSeries (-γ)))) =
        C (2 : PowerSeries R) * eulerOpX (Ring.inverse (rgeNegSeries (-γ))) from by
          rw [← map_ofNat C 2],
      coeff_C_mul, coeff_eulerOpX] at hpde
    have hcast : ((m : PowerSeries R) + 1) = C ((m + 1 : ℕ) : R) := by
      rw [map_natCast, Nat.cast_succ]
    rw [hcast] at hpde; rw [hTstep (m + 1) (by omega), ih]
    have hLHS : X * C (((m + 1).factorial : ℕ) : R) *
          coeff (m + 1) (Ring.inverse (rgeNegSeries (-γ))) =
        X * C ((m.factorial : ℕ) : R) *
          (coeff (m + 1) (Ring.inverse (rgeNegSeries (-γ))) * C ((m + 1 : ℕ) : R)) := by
      rw [Nat.factorial_succ, Nat.cast_mul, map_mul]; ring
    have hlin : pointingOp (X * C ((m.factorial : ℕ) : R) *
          coeff m (Ring.inverse (rgeNegSeries (-γ)))) =
        C ((m.factorial : ℕ) : R) *
          pointingOp (X * coeff m (Ring.inverse (rgeNegSeries (-γ)))) := by
      rw [show X * C ((m.factorial : ℕ) : R) * coeff m (Ring.inverse (rgeNegSeries (-γ))) =
        C ((m.factorial : ℕ) : R) * (X * coeff m (Ring.inverse (rgeNegSeries (-γ)))) from by ring,
        pointingOp_C_mul]
    rw [hLHS, hpde, hlin, pointingOp_X_mul]; ring

/-- **All-orders algebraic DSE ↔ RGE equivalence (sign-corrected DSE)**:
for any $\gamma(x)$ (`constantCoeff γ = 0`) and tower $T_b(x)$ with $T_0 = 0$, $T_1 = x$,
$T_{b+1} = \gamma (2x\partial_x - 1) T_b$, and $\gamma = \sum_{b \ge 1} c_{b-1} T_b$, the RGE
series `rgeNegSeries (-γ)` equals `dseSolution c (-1)`. -/
theorem dseSolution_neg_eq_rgeNegSeries_of_tower (c : ℕ → R) (γ : PowerSeries R)
    (T : ℕ → PowerSeries R) (hγ0 : constantCoeff γ = 0) (hT0 : T 0 = 0) (hT1 : T 1 = X)
    (hTstep : ∀ b ≥ 1, T (b + 1) = γ * pointingOp (T b))
    (hγ_sum : ∀ n : ℕ, coeff n γ = ∑ b ∈ Icc 1 n, c (b - 1) * coeff n (T b)) :
    rgeNegSeries (-γ) = dseSolution c (-1) := by
  refine eq_dseSolution_of_isDSESolution ((isDSESolution_def c (-1) (rgeNegSeries (-γ))).mpr
    ⟨constantCoeff_rgeNegSeries (-γ), (isXPowDivisible_def _).mpr ?_, ?_⟩)
  · intro m n hnm; rcases m with _ | m
    · omega
    · rw [coeff_rgeNegSeries, rgeNegCoeff_neg_eq_neg_rgePlusCoeff γ (by omega), map_neg,
        coeff_rgePlusCoeff_of_tower c γ T hγ0 hT0 hT1 hTstep hγ_sum (m + 1) (by omega) n,
        Finset.Icc_eq_empty (by omega), sum_empty, mul_zero, neg_zero]
  · refine PowerSeries.ext fun k ↦ ?_; rcases k with _ | k
    · rw [coeff_zero_eq_constantCoeff, constantCoeff_rgeNegSeries]; simp
    · ext n; rw [coeff_rgeNegSeries, rgeNegCoeff_neg_eq_neg_rgePlusCoeff γ (by omega), map_neg,
        map_add, coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)),
        zero_add, coeff_C_mul, mul_assoc, coeff_C_mul, neg_one_mul]
      rcases n with _ | n
      · rw [coeff_rgePlusCoeff_of_tower c γ T hγ0 hT0 hT1 hTstep hγ_sum (k + 1) (by omega) 0,
          Finset.Icc_eq_empty (by omega), sum_empty, mul_zero, neg_zero, coeff_zero_X_mul, neg_zero]
      · rw [coeff_succ_X_mul, coeff_coeff_dseApply c _ (by omega) n,
          coeff_rgePlusCoeff_of_tower c γ T hγ0 hT0 hT1 hTstep hγ_sum (k + 1) (by omega) (n + 1)]
        congr 2
        refine sum_nbij' (fun b ↦ b - 1) (fun m ↦ m + 1)
          (fun b hb ↦ by have := mem_Icc.mp hb; exact mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun m hm ↦ by have := mem_Icc.mp hm; exact mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun b hb ↦ by have := mem_Icc.mp hb; omega) (fun _ _ ↦ by omega) fun b hb ↦ ?_
        have hb_mem := mem_Icc.mp hb
        have hT_eq := tower_eq_X_mul_factorial_coeff_ringInverse γ T hT1 hTstep (b - 1)
        rw [show b - 1 + 1 = b by omega] at hT_eq
        have hc_eq := congrArg (coeff (n + 1)) hT_eq
        rw [mul_assoc, coeff_succ_X_mul, coeff_C_mul] at hc_eq
        rw [hc_eq, show b - 1 + 1 - (k + 1) = b - (k + 1) by omega, mul_comm (c _)]

/-- **All-orders algebraic DSE ↔ RGE equivalence (printed Eq. (1))**:
substituting $x \mapsto -x$ into `rgeNegSeries (-γ)` solves Eq. (1) with `s = 1`. -/
theorem dseSolution_pos_eq_rescale_neg_rgeNegSeries_of_tower (c : ℕ → R) (γ : PowerSeries R)
    (T : ℕ → PowerSeries R) (hγ0 : constantCoeff γ = 0) (hT0 : T 0 = 0) (hT1 : T 1 = X)
    (hTstep : ∀ b ≥ 1, T (b + 1) = γ * pointingOp (T b))
    (hγ_sum : ∀ n : ℕ, coeff n γ = ∑ b ∈ Icc 1 n, c (b - 1) * coeff n (T b)) :
    PowerSeries.map (PowerSeries.rescale (-1 : R)) (rgeNegSeries (-γ)) = dseSolution c 1 := by
  let φ : PowerSeries R →+* PowerSeries R := PowerSeries.rescale (-1 : R)
  have hneg := dseSolution_neg_eq_rgeNegSeries_of_tower c γ T hγ0 hT0 hT1 hTstep hγ_sum
  have hsol := (isDSESolution_def c (-1 : R) (rgeNegSeries (-γ))).mp
    (hneg ▸ isDSESolution_dseSolution c (-1 : R))
  have hdiv := (isXPowDivisible_def _).mp hsol.2.1
  refine eq_dseSolution_of_isDSESolution ((isDSESolution_def c 1 _).mpr
    ⟨?_, (isXPowDivisible_def _).mpr ?_, ?_⟩)
  · rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hsol.1, map_one]
  · intro m n hnm; rw [coeff_map, coeff_rescale, hdiv m n hnm, mul_zero]
  · have hmap := congrArg (PowerSeries.map φ) hsol.2.2
    rw [map_add, map_one, map_mul, PowerSeries.map_C] at hmap
    have hφX : φ (C (-1 : R) * X) = C (1 : R) * X := by
      ext n; rcases n with _ | _ | n <;> simp [φ]
    have hdse_map : PowerSeries.map φ (dseApply c (Ring.inverse (rgeNegSeries (-γ)))) =
        dseApply c (Ring.inverse (PowerSeries.map φ (rgeNegSeries (-γ)))) := by
      rw [← map_ringInverse_of_const_one φ hsol.1]
      ext k n; rcases k with _ | k
      · simp
      · rw [coeff_map, coeff_rescale, coeff_coeff_dseApply _ _ (Nat.le_add_left 1 k) n,
          coeff_coeff_dseApply _ _ (Nat.le_add_left 1 k) n, mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun m _ ↦ ?_; rw [coeff_map, coeff_rescale]; ring
    rw [hφX, hdse_map] at hmap; exact hmap

/-- **Erratum 1(a)** (`arXiv:2408.15883v3`, Section 2):
every formal bivariate series $S_{\mathrm{tube}}(x, L)$ with $[x^0 L^0] S_{\mathrm{tube}} = 0$
fails Eq. (1) because $[x^0 L^0] G(x, L) = 1$. -/
theorem erratum_1a_missing_const_one [Nontrivial R] (c : ℕ → R) (s : R)
    (S_tube : PowerSeries (PowerSeries R)) (hS00 : coeff 0 (coeff 0 S_tube) = 0) :
    coeff 0 (coeff 0 S_tube) ≠ coeff 0 (coeff 0 (dseSolution c s)) := by
  have hconst : constantCoeff (dseSolution c s) = 1 :=
    ((isDSESolution_def c s _).mp (isDSESolution_dseSolution c s)).1
  have h0 : coeff 0 (dseSolution c s) = 1 := by
    rw [coeff_zero_eq_constantCoeff, hconst]
  have h1 : coeff 0 (coeff 0 (dseSolution c s)) = 1 := by
    rw [h0, coeff_zero_eq_constantCoeff, map_one]
  rw [hS00, h1]; exact zero_ne_one

/-- **Erratum 1(b)** (`arXiv:2408.15883v3`, Eq. (1) vs Eq. (2)):
on Yukawa Mellin coefficients $c_i = 2^{-(i+1)}$, $[x^2 L^1] G = -1/8$ (`s = 1`), whereas Eq. (2)
has $[x^2] \gamma(x) = +1/8$; with `s = -1`, $-[x^2 L^1] G_- = +1/8$. -/
theorem erratum_1b_yukawa_sign_mismatch :
    coeff 2 (coeff 1 (dseSolution yukawaMellinCoeff 1)) = -1 / 8 ∧
    coeff 2 (coeff 1 (dseSolution yukawaMellinCoeff (-1))) = -1 / 8 ∧
    -coeff 2 (coeff 1 (dseSolution yukawaMellinCoeff (-1))) = 1 / 8 ∧
    yukawaMellinCoeff 0 * yukawaMellinCoeff 1 = 1 / 8 := by
  rw [coeff_two_one_dseSolution, coeff_two_one_dseSolution]
  simp only [yukawaMellinCoeff_apply]; norm_num

omit [Algebra ℚ R] in
/-- **Erratum 2(a)** (`arXiv:2408.15883v3`, Section 2, RGE display):
if $G(x, L) = 1 + \sum_{k=0}^\infty \Gamma_k(x) L^k$ has $[L^0] G = 1$, then $\Gamma_0(x) = 0$,
so literal $\Gamma_k = \frac{1}{k} \gamma (1 - 2x\partial_x) \Gamma_{k-1}$ yields
$\Gamma_1(x) = 0 \ne \gamma(x)$ whenever $\gamma(x) \ne 0$. -/
theorem erratum_2a_zero_index_rge {γ : PowerSeries R} (hγ : γ ≠ 0)
    (Γ : ℕ → PowerSeries R) (hG0 : constantCoeff (1 + PowerSeries.mk Γ) = 1)
    (hΓ1 : Γ 1 = γ * (-pointingOp (Γ 0))) : Γ 0 = 0 ∧ Γ 1 = 0 ∧ Γ 1 ≠ γ := by
  have h0 : Γ 0 = 0 := by
    have hc := hG0; rw [map_add, map_one, ← coeff_zero_eq_constantCoeff, coeff_mk] at hc
    simpa using hc
  have h1 : Γ 1 = 0 := by rw [hΓ1, h0, LinearMap.map_zero, neg_zero, mul_zero]
  exact ⟨h0, h1, fun heq ↦ hγ (h1.symm.trans heq).symm⟩

/-- **Erratum 2(b)** (`arXiv:2408.15883v3`, Section 2, RGE display):
on $G_+(x, L) = 1 + S_{\mathrm{tube}}(x, L)$ where $\Gamma_1 = +\gamma = c_0 x + \cdots$, the
printed sign $\frac{1}{2} \gamma (1 - 2x\partial_x)\gamma$ yields $[x^2] = -\frac{1}{2} c_0^2$,
differing in sign from $[x^2 L^2] S_{\mathrm{tube}} = +\frac{1}{2} c_0^2$ whenever $c_0^2 \ne 0$.
-/
theorem erratum_2b_rge_pointing_sign (c : ℕ → R) (hc0 : c 0 ^ 2 ≠ 0) (γ : PowerSeries R)
    (hγ1 : coeff 1 γ = c 0) (hγ0 : constantCoeff γ = 0) :
    coeff 2 (C (algebraMap ℚ R (1 / 2)) * γ * (-pointingOp γ)) =
      - algebraMap ℚ R (1 / 2) * c 0 ^ 2 ∧
    coeff 2 (C (algebraMap ℚ R (1 / 2)) * γ * (-pointingOp γ)) ≠
      algebraMap ℚ R (1 / 2) * c 0 ^ 2 := by
  have hcalc : coeff 2 (C (algebraMap ℚ R (1 / 2)) * γ * (-pointingOp γ)) =
      - algebraMap ℚ R (1 / 2) * c 0 ^ 2 := by
    rw [mul_assoc, coeff_C_mul, coeff_mul,
      show antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide,
      sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [coeff_zero_eq_constantCoeff, hγ0, zero_mul, map_neg, coeff_pointingOp,
      mul_zero, zero_add, Nat.cast_one, hγ1]; ring
  refine ⟨hcalc, ?_⟩; rw [hcalc]; intro heq
  have h2 : algebraMap ℚ R (1 / 2) * c 0 ^ 2 + algebraMap ℚ R (1 / 2) * c 0 ^ 2 = 0 := by
    calc algebraMap ℚ R (1 / 2) * c 0 ^ 2 + algebraMap ℚ R (1 / 2) * c 0 ^ 2
        = (- algebraMap ℚ R (1 / 2) * c 0 ^ 2) + algebraMap ℚ R (1 / 2) * c 0 ^ 2 := by
          nth_rw 1 [heq]
      _ = 0 := by ring
  have h1 : algebraMap ℚ R (1 / 2 + 1 / 2) * c 0 ^ 2 = 0 := by
    rw [map_add]; simpa [add_mul] using h2
  rw [show (1 / 2 + 1 / 2 : ℚ) = 1 by norm_num, map_one, one_mul] at h1; exact hc0 h1

end RGEBody

end RGEAndEquivalence

end Papers.arxiv_2408_15883
