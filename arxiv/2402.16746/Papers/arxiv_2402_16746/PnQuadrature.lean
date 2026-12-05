module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Patwardhan, Martin Frank, Jonas
   Kusch, "Asymptotic-preserving and energy stable dynamical low-rank approximation for thermal
   radiative transfer equations", arXiv:2402.16746v1, https://arxiv.org/abs/2402.16746v1, DOI:
   https://doi.org/10.1137/24M1646303. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial

/-!
# P_N Legendre Moment Basis and Gauss–Legendre Flux Matrix Factorization

Formalizes the angular P_N discretization and Gauss–Legendre quadrature factorization of the
flux matrix from Section 2.1.2, Section 3.1, and Appendix A of `arXiv:2402.16746`.

## Main declarations

- `orthonormalLegendre`, `legendreNormSq`, `legendreNorm`, `legendreRecA`: normalized Legendre
  polynomials `P_k = P̃_k / γ_k` with `γ_k² = 2 / (2k + 1)` and recurrence coefficients
  `a_k = (k + 1) / √((2k + 1)(2k + 3))`.
- `glNode`, `glWeight`, `betaN`: `(N + 1)`-point Gauss–Legendre quadrature nodes `μ_k ∈ (-1, 1)`,
  positive weights `w_k > 0`, and `β_N = max_k w_k (N + 1) ≥ 2`.
- `fullTransformMatrix` (`T_f`), `truncTransformMatrix` (`T`), `fullFluxMatrix` (`A_f`),
  `fluxMatrix` (`A`), `absFluxMatrix` (`|A|`), `fluxMatrixPos` (`A⁺`), `fluxMatrixNeg` (`A⁻`).
- `momentCouplingVec` (`b`), `scaledCouplingVec` (`a`), `fullCouplingVec` (`a_f`),
  `extendMicVec` (`v`), `hatMicVec` (`v̂`).
- `pnPreservation_absFluxMatrix`, `pnPreservation_coupling`, `pnPreservation_fluxMatrixSq_add`,
  `pnPreservation_fluxMatrixSq_le`: P_N preservation identities and repaired `A²` relation.

## Source correspondence

- `main.tex`, Section 2.1.2 (`eq:ModalMacMicSys`), Section 3.1,
  and Appendix A (`\label{lemma:PnPreservation}`).

## Source discrepancies

- In `\label{lemma:PnPreservation}` (`main.tex:1122-1127`), the identity
  `gᵀ A² g = v̂ᵀ M² v̂` omits the rank-one contribution `(aᵀ g)² = a₀² g₁²`; the true identity is
  `gᵀ A² g + (aᵀ g)² = v̂ᵀ M² v̂`, yielding `gᵀ A² g ≤ v̂ᵀ M² v̂`.
-/

public section

namespace Papers.arxiv_2402_16746

open scoped Matrix
open Polynomial

/-! ### 1. Orthonormal Legendre Polynomials and Three-Term Recurrence -/

/-- Squared `L²([-1, 1])` normalization `γ_k² = 2 / (2k + 1)` of the `k`-th Legendre polynomial. -/
noncomputable def legendreNormSq (k : ℕ) : ℝ :=
  2 / (2 * (k : ℝ) + 1)

/-- Definitional expansion of `legendreNormSq`. -/
theorem legendreNormSq_def (k : ℕ) : legendreNormSq k = 2 / (2 * (k : ℝ) + 1) := (rfl)

/-- Matching `legendreNormSq k` with `Polynomial.jacobiNormSq 0 0 k`. -/
theorem legendreNormSq_eq_jacobiNormSq (k : ℕ) :
    legendreNormSq k = jacobiNormSq 0 0 k :=
  (jacobiNormSq_zero_zero k).symm

/-- Positivity `0 < legendreNormSq k`. -/
theorem legendreNormSq_pos (k : ℕ) : 0 < legendreNormSq k := by
  rw [legendreNormSq_def]
  positivity

/-- Normalization constant `γ_0² = 2`. -/
@[simp] theorem legendreNormSq_zero : legendreNormSq 0 = 2 := by
  simp [legendreNormSq_def]

/-- Normalization constant `γ_1² = 2 / 3`. -/
@[simp] theorem legendreNormSq_one : legendreNormSq 1 = 2 / 3 := by
  norm_num [legendreNormSq_def]

/-- `L²([-1, 1])` norm `γ_k = √(2 / (2k + 1))` of the `k`-th Legendre polynomial. -/
noncomputable def legendreNorm (k : ℕ) : ℝ :=
  Real.sqrt (legendreNormSq k)

/-- Definitional expansion of `legendreNorm`. -/
theorem legendreNorm_def (k : ℕ) : legendreNorm k = Real.sqrt (legendreNormSq k) := (rfl)

/-- Positivity `0 < legendreNorm k`. -/
theorem legendreNorm_pos (k : ℕ) : 0 < legendreNorm k :=
  Real.sqrt_pos.mpr (legendreNormSq_pos k)

/-- Nonvanishing `legendreNorm k ≠ 0`. -/
theorem legendreNorm_ne_zero (k : ℕ) : legendreNorm k ≠ 0 :=
  (legendreNorm_pos k).ne'

/-- Squared `legendreNorm k` equals `legendreNormSq k`. -/
@[simp] theorem legendreNorm_sq (k : ℕ) : legendreNorm k ^ 2 = legendreNormSq k :=
  Real.sq_sqrt (legendreNormSq_pos k).le

/-- Three-term Legendre recurrence coefficient `a_k = (k + 1) / √((2k + 1)(2k + 3))`. -/
noncomputable def legendreRecA (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) / Real.sqrt ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3))

/-- Definitional expansion of `legendreRecA`. -/
theorem legendreRecA_def (k : ℕ) :
    legendreRecA k = ((k : ℝ) + 1) / Real.sqrt ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3)) := (rfl)

/-- Positivity `0 < legendreRecA k`. -/
theorem legendreRecA_pos (k : ℕ) : 0 < legendreRecA k := by
  rw [legendreRecA_def]
  positivity

/-- Ratio `γ_1 / γ_0 = a_0 = 1 / √3`. -/
theorem legendreNorm_one_div_zero : legendreNorm 1 / legendreNorm 0 = legendreRecA 0 := by
  rw [legendreNorm_def, legendreNorm_def, legendreNormSq_one, legendreNormSq_zero,
    legendreRecA_def]
  norm_num
  rw [div_div, mul_comm (Real.sqrt 3), ← div_div, div_self (by positivity), one_div]

/-- Explicit value `a_0 = 1 / √3`. -/
theorem legendreRecA_zero : legendreRecA 0 = 1 / Real.sqrt 3 := by
  norm_num [legendreRecA_def]

/-- The `k`-th orthonormal Legendre polynomial `P_k = P̃_k / γ_k` on `[-1, 1]`. -/
noncomputable def orthonormalLegendre (k : ℕ) : ℝ[X] :=
  orthonormalJacobiPoly 0 0 k

/-- Definitional expansion of `orthonormalLegendre`. -/
theorem orthonormalLegendre_def (k : ℕ) :
    orthonormalLegendre k = orthonormalJacobiPoly 0 0 k := (rfl)

/-- Degree bound `(orthonormalLegendre k).natDegree = k`. -/
@[simp] theorem natDegree_orthonormalLegendre (k : ℕ) :
    (orthonormalLegendre k).natDegree = k :=
  natDegree_orthonormalJacobiPoly (by norm_num) (by norm_num) k

/-- Degree bound `(orthonormalLegendre k).degree = k`. -/
theorem degree_orthonormalLegendre (k : ℕ) :
    (orthonormalLegendre k).degree = k := by
  rw [orthonormalLegendre_def,
    degree_eq_natDegree (orthonormalJacobiPoly_ne_zero (by norm_num) (by norm_num) k),
    natDegree_orthonormalJacobiPoly (by norm_num) (by norm_num) k]

/-- Vanishing diagonal recurrence coefficient `orthonormalJacobiRecB 0 0 k = 0`. -/
theorem orthonormalJacobiRecB_zero_zero (k : ℕ) :
    orthonormalJacobiRecB 0 0 k = 0 := by
  cases k with
  | zero => rw [orthonormalJacobiRecB_zero (by norm_num) (by norm_num)]; norm_num
  | succ m =>
    rw [orthonormalJacobiRecB_eq (by norm_num) (by norm_num) (Nat.succ_pos m)]
    ring

/-- Explicit off-diagonal recurrence coefficient `orthonormalJacobiRecA 0 0 (k + 1) = a_k`. -/
theorem orthonormalJacobiRecA_zero_zero_succ (k : ℕ) :
    orthonormalJacobiRecA 0 0 (k + 1) = legendreRecA k := by
  rw [orthonormalJacobiRecA_eq (by norm_num) (by norm_num) (Nat.succ_pos k) (Or.inr (by norm_num)),
    legendreRecA_def]
  have h1 : (0 : ℝ) < (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) := by positivity
  have hnum : ((((k + 1 : ℕ) : ℝ)) * (↑(k + 1) + 0) * (↑(k + 1) + 0) * (↑(k + 1) + 0 + 0) /
      ((2 * ↑(k + 1) + 0 + 0 - 1) * (2 * ↑(k + 1) + 0 + 0 + 1))) =
      ((k : ℝ) + 1) ^ 4 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3)) := by
    push_cast; ring
  rw [hnum, Real.sqrt_div (by positivity),
    show ((k : ℝ) + 1) ^ 4 = (((k : ℝ) + 1) ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  have hden : 2 * ((k + 1 : ℕ) : ℝ) + 0 + 0 = 2 * ((k : ℝ) + 1) := by push_cast; ring
  rw [hden]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk1]

/-- Symmetric three-term recurrence `X * P_k = a_k P_{k+1} + a_{k-1} P_{k-1}`. -/
theorem X_mul_orthonormalLegendre (k : ℕ) :
    X * orthonormalLegendre k =
      C (legendreRecA k) * orthonormalLegendre (k + 1) +
        if k = 0 then 0 else C (legendreRecA (k - 1)) * orthonormalLegendre (k - 1) := by
  rw [orthonormalLegendre_def, X_mul_orthonormalJacobiPoly (by norm_num) (by norm_num) k,
    orthonormalJacobiRecB_zero_zero, map_zero, zero_mul, add_zero,
    orthonormalJacobiRecA_zero_zero_succ]
  split_ifs with hk
  · rfl
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [Nat.succ_sub_one, orthonormalJacobiRecA_zero_zero_succ]; rfl

/-- Explicit evaluation `P_0(μ) = 1 / √2`. -/
@[simp] theorem orthonormalLegendre_zero_eval (μ : ℝ) :
    (orthonormalLegendre 0).eval μ = (Real.sqrt 2)⁻¹ := by
  simp [orthonormalLegendre_def, orthonormalJacobiPoly_zero, jacobiNormSq_zero_zero]

/-- Explicit evaluation `P_1(μ) = √(3 / 2) * μ`. -/
@[simp] theorem orthonormalLegendre_one_eval (μ : ℝ) :
    (orthonormalLegendre 1).eval μ = Real.sqrt (3 / 2) * μ := by
  rw [orthonormalLegendre_def, orthonormalJacobiPoly_def, jacobiNormSq_zero_zero, jacobiPoly_one]
  simp only [Nat.cast_one, add_zero, sub_zero, zero_div, map_zero, zero_add,
    eval_mul, eval_C, eval_X]
  norm_num

/-- `L²([-1, 1])` orthonormality of `orthonormalLegendre`. -/
theorem integral_orthonormalLegendre_mul (m k : ℕ) :
    ∫ μ in (-1 : ℝ)..1, (orthonormalLegendre m).eval μ * (orthonormalLegendre k).eval μ =
      if m = k then 1 else 0 := by
  have h := integral_orthonormalJacobiPoly_mul_intervalIntegral
    (α := 0) (β := 0) (by norm_num) (by norm_num) m k
  simpa [orthonormalLegendre_def, jacobiWeight_def] using h

/-! ### 2. Gauss–Legendre Quadrature Nodes, Weights, and Transform Matrices -/

/-- The `k`-th Gauss–Legendre quadrature node `μ_k ∈ (-1, 1)` of the `(N + 1)`-point rule. -/
noncomputable def glNode (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  jacobiZero 0 0 (N + 1) k

/-- Definitional expansion of `glNode`. -/
theorem glNode_def (N : ℕ) (k : Fin (N + 1)) :
    glNode N k = jacobiZero 0 0 (N + 1) k := (rfl)

/-- Interior localization `glNode N k ∈ Set.Ioo (-1) 1`. -/
theorem glNode_mem_Ioo (N : ℕ) (k : Fin (N + 1)) : glNode N k ∈ Set.Ioo (-1 : ℝ) 1 :=
  jacobiZero_mem_Ioo (by norm_num) (by norm_num) (N + 1) k

/-- Strict bound `|glNode N k| < 1`. -/
theorem abs_glNode_lt_one (N : ℕ) (k : Fin (N + 1)) : |glNode N k| < 1 :=
  abs_lt.mpr (glNode_mem_Ioo N k)

/-- The `k`-th Gauss–Legendre quadrature weight `w_k > 0` on `[-1, 1]` of the `(N + 1)`-point
rule. -/
noncomputable def glWeight (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  gaussJacobiWeight 0 0 (N + 1) k

/-- Definitional expansion of `glWeight`. -/
theorem glWeight_def (N : ℕ) (k : Fin (N + 1)) :
    glWeight N k = gaussJacobiWeight 0 0 (N + 1) k := (rfl)

/-- Strict positivity `0 < glWeight N k`. -/
theorem glWeight_pos (N : ℕ) (k : Fin (N + 1)) : 0 < glWeight N k :=
  gaussJacobiWeight_pos (by norm_num) (by norm_num) (N + 1) k

/-- Total weight `∑ k, w_k = 2`. -/
theorem sum_glWeight (N : ℕ) : ∑ k : Fin (N + 1), glWeight N k = 2 := by
  have h := sum_gaussJacobiWeight (α := 0) (β := 0) (by norm_num) (by norm_num) (Nat.succ_pos N)
  simpa [glWeight_def, jacobiNormSq_zero_zero] using h

/-- CFL constant `β_N = max_k w_k (N + 1)`. -/
noncomputable def betaN (N : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin (N + 1) ↦ glWeight N k * ((N : ℝ) + 1)

/-- Definitional expansion of `betaN`. -/
theorem betaN_def (N : ℕ) :
    betaN N = Finset.univ.sup' Finset.univ_nonempty
      fun k : Fin (N + 1) ↦ glWeight N k * ((N : ℝ) + 1) := (rfl)

/-- Upper bound `((N : ℝ) + 1) * glWeight N k ≤ betaN N`. -/
theorem mul_glWeight_le_betaN (N : ℕ) (k : Fin (N + 1)) :
    ((N : ℝ) + 1) * glWeight N k ≤ betaN N := by
  rw [betaN_def, mul_comm]
  exact Finset.le_sup' (fun j : Fin (N + 1) ↦ glWeight N j * ((N : ℝ) + 1)) (Finset.mem_univ k)

/-- Universal lower bound `2 ≤ betaN N` (since `∑ k, w_k = 2` over `N + 1` nodes). -/
theorem two_le_betaN (N : ℕ) : 2 ≤ betaN N := by
  have hsum : ∑ k : Fin (N + 1), ((N : ℝ) + 1) * glWeight N k = 2 * ((N : ℝ) + 1) := by
    rw [← Finset.mul_sum, sum_glWeight]; ring
  have hle : ∑ k : Fin (N + 1), ((N : ℝ) + 1) * glWeight N k ≤
      ∑ _k : Fin (N + 1), betaN N :=
    Finset.sum_le_sum fun k _ ↦ mul_glWeight_le_betaN N k
  rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hle
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  nlinarith

/-- Strict positivity `0 < betaN N`. -/
theorem betaN_pos (N : ℕ) : 0 < betaN N :=
  lt_of_lt_of_le (by norm_num) (two_le_betaN N)

private lemma sum_cos_sq_ge_of_nonneg_le (N : ℕ) {w : ℝ} (hw0 : 0 ≤ w) (hwpi : w ≤ Real.pi / 2) :
    ((N : ℝ) + 1) / 4 ≤ ∑ m ∈ Finset.range (N + 1), Real.cos ((m : ℝ) * w) ^ 2 := by
  rcases eq_or_lt_of_le hw0 with rfl | hw_pos
  · simp only [mul_zero, Real.cos_zero, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    linarith
  · have hsin_pos : 0 < Real.sin w :=
      Real.sin_pos_of_pos_of_lt_pi hw_pos (lt_of_le_of_lt hwpi (half_lt_self Real.pi_pos))
    have hterm : ∀ m : ℕ, 4 * Real.sin w * Real.cos ((m : ℝ) * w) ^ 2 = 2 * Real.sin w +
        (Real.sin ((2 * ((m + 1 : ℕ) : ℝ) - 1) * w) - Real.sin ((2 * (m : ℝ) - 1) * w)) := by
      intro m
      have hc2 : 2 * Real.cos ((m : ℝ) * w) ^ 2 = 1 + Real.cos (2 * (m : ℝ) * w) := by
        rw [show 2 * (m : ℝ) * w = 2 * ((m : ℝ) * w) by ring, Real.cos_two_mul]; ring
      have hs1 : Real.sin ((2 * ((m + 1 : ℕ) : ℝ) - 1) * w) =
          Real.sin (2 * (m : ℝ) * w) * Real.cos w + Real.cos (2 * (m : ℝ) * w) * Real.sin w := by
        rw [show (2 * ((m + 1 : ℕ) : ℝ) - 1) * w = 2 * (m : ℝ) * w + w by push_cast; ring,
          Real.sin_add]
      have hs2 : Real.sin ((2 * (m : ℝ) - 1) * w) =
          Real.sin (2 * (m : ℝ) * w) * Real.cos w - Real.cos (2 * (m : ℝ) * w) * Real.sin w := by
        rw [show (2 * (m : ℝ) - 1) * w = 2 * (m : ℝ) * w - w by ring, Real.sin_sub]
      rw [hs1, hs2]
      calc 4 * Real.sin w * Real.cos ((m : ℝ) * w) ^ 2
          = 2 * Real.sin w * (2 * Real.cos ((m : ℝ) * w) ^ 2) := by ring
        _ = 2 * Real.sin w * (1 + Real.cos (2 * (m : ℝ) * w)) := by rw [hc2]
        _ = 2 * Real.sin w + _ := by ring
    have hsum : 4 * Real.sin w * ∑ m ∈ Finset.range (N + 1), Real.cos ((m : ℝ) * w) ^ 2 =
        (2 * (N : ℝ) + 3) * Real.sin w + Real.sin ((2 * (N : ℝ) + 1) * w) := by
      rw [Finset.mul_sum]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.sum_range_sub (fun m : ℕ ↦ Real.sin ((2 * (m : ℝ) - 1) * w)) (N + 1)]
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_zero, show (2 * (0 : ℝ) - 1) * w = -w by ring,
        Real.sin_neg, show (2 * ((N : ℝ) + 1) - 1) * w = (2 * (N : ℝ) + 1) * w by ring]
      ring
    have hbd : ((N : ℝ) + 1) * Real.sin w ≤
        (2 * (N : ℝ) + 3) * Real.sin w + Real.sin ((2 * (N : ℝ) + 1) * w) := by
      by_cases hle : (2 * (N : ℝ) + 1) * w ≤ Real.pi
      · have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hle
        nlinarith
      · push Not at hle
        have hj : 2 / Real.pi * w ≤ Real.sin w := Real.mul_le_sin hw0 hwpi
        have h2 : 2 < (2 * (N : ℝ) + 1) * (2 / Real.pi * w) := by
          have hmul := mul_lt_mul_of_pos_left hle (show (0 : ℝ) < 2 / Real.pi by positivity)
          rw [div_mul_cancel₀ _ Real.pi_ne_zero] at hmul
          linarith [show 2 / Real.pi * ((2 * (N : ℝ) + 1) * w) =
            (2 * (N : ℝ) + 1) * (2 / Real.pi * w) by ring]
        have hsin_gt : 2 < (2 * (N : ℝ) + 1) * Real.sin w :=
          lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left hj (by positivity))
        have hbig : 1 < ((N : ℝ) + 2) * Real.sin w := by
          have : 2 * (((N : ℝ) + 2) * Real.sin w) =
              (2 * (N : ℝ) + 1) * Real.sin w + 3 * Real.sin w := by ring
          linarith
        have hneg := Real.neg_one_le_sin ((2 * (N : ℝ) + 1) * w)
        linarith
    have h4 : 4 * Real.sin w * (((N : ℝ) + 1) / 4) ≤
        4 * Real.sin w * ∑ m ∈ Finset.range (N + 1), Real.cos ((m : ℝ) * w) ^ 2 := by
      rw [hsum, show 4 * Real.sin w * (((N : ℝ) + 1) / 4) = ((N : ℝ) + 1) * Real.sin w by ring]
      exact hbd
    exact le_of_mul_le_mul_left h4 (by positivity)

private lemma sum_cos_sq_ge (N : ℕ) (u : ℝ) :
    ((N : ℝ) + 1) / 4 ≤ ∑ m ∈ Finset.range (N + 1), Real.cos ((m : ℝ) * u) ^ 2 := by
  let k : ℤ := round (u / Real.pi)
  let v : ℝ := u - (k : ℝ) * Real.pi
  have hv_le : |v| ≤ Real.pi / 2 := by
    have hr := abs_sub_round (u / Real.pi)
    have hv_eq : v = (u / Real.pi - (k : ℝ)) * Real.pi := by
      dsimp only [v, k]; field_simp [Real.pi_ne_zero]
    rw [hv_eq, abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have heq : ∀ m : ℕ, Real.cos ((m : ℝ) * u) ^ 2 = Real.cos ((m : ℝ) * |v|) ^ 2 := fun m ↦ by
    have hmu : (m : ℝ) * u = (m : ℝ) * v + (((m : ℤ) * k : ℤ) : ℝ) * Real.pi := by
      dsimp only [v]; push_cast; ring
    rw [hmu, Real.cos_add_int_mul_pi, mul_pow, ← zpow_natCast, ← zpow_mul,
      show ((m : ℤ) * k) * ((2 : ℕ) : ℤ) = (2 : ℤ) * ((m : ℤ) * k) by ring,
      zpow_mul, show ((-1 : ℝ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow, one_mul]
    rcases abs_choice v with hpos | hneg
    · rw [hpos]
    · rw [hneg, mul_neg, Real.cos_neg]
  simp_rw [heq]
  exact sum_cos_sq_ge_of_nonneg_le N (abs_nonneg v) hv_le

private lemma integral_cos_mul_cos_zero_pi (m l : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * θ) * Real.cos ((l : ℝ) * θ) =
      if m = l then if m = 0 then Real.pi else Real.pi / 2 else 0 := by
  have hint_cos : ∀ k : ℤ, k ≠ 0 →
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) = 0 := fun k hk ↦ by
    have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hderiv : ∀ θ ∈ Set.uIcc 0 Real.pi,
        HasDerivAt (fun t ↦ Real.sin ((k : ℝ) * t) / (k : ℝ)) (Real.cos ((k : ℝ) * θ)) θ :=
      fun θ _ ↦ by
        have hs := (Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ
          ((hasDerivAt_const_mul (k : ℝ)).congr_deriv (by ring))
        simpa [mul_div_cancel_right₀ _ hk'] using hs.div_const (k : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun θ ↦ Real.cos ((k : ℝ) * θ)).intervalIntegrable _ _)]
    simp [Real.sin_int_mul_pi]
  have hprod : ∀ θ : ℝ, Real.cos ((m : ℝ) * θ) * Real.cos ((l : ℝ) * θ) =
      (1 / 2 : ℝ) * (Real.cos ((((m : ℤ) + l : ℤ) : ℝ) * θ) +
        Real.cos ((((m : ℤ) - l : ℤ) : ℝ) * θ)) := fun θ ↦ by
    have h1 := Real.cos_add ((m : ℝ) * θ) ((l : ℝ) * θ)
    have h2 := Real.cos_sub ((m : ℝ) * θ) ((l : ℝ) * θ)
    push_cast
    rw [show ((m : ℝ) + (l : ℝ)) * θ = (m : ℝ) * θ + (l : ℝ) * θ by ring,
      show ((m : ℝ) - (l : ℝ)) * θ = (m : ℝ) * θ - (l : ℝ) * θ by ring, h1, h2]
    ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun θ ↦
      Real.cos ((((m : ℤ) + l : ℤ) : ℝ) * θ)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ ↦
      Real.cos ((((m : ℤ) - l : ℤ) : ℝ) * θ)).intervalIntegrable _ _)]
  by_cases hml : m = l
  · subst hml
    by_cases hm : m = 0
    · subst hm; simp; ring
    · have hadd : (m : ℤ) + (m : ℤ) ≠ 0 := by omega
      have hsub : (((m : ℤ) - (m : ℤ) : ℤ) : ℝ) = 0 := by norm_num
      simp only [↓reduceIte, hm]
      rw [hint_cos ((m : ℤ) + m) hadd, hsub]
      simp; ring
  · have hadd : (m : ℤ) + (l : ℤ) ≠ 0 := by omega
    have hsub : (m : ℤ) - (l : ℤ) ≠ 0 := by omega
    simp only [hml, ↓reduceIte]
    rw [hint_cos ((m : ℤ) + l) hadd, hint_cos ((m : ℤ) - l) hsub]; ring

/-- **Uniform CFL constant bound (`lemma:boundedness`, `main.tex:1147, 1325`)**:
`β_N = max_k w_k (N + 1) ≤ 4 π` for all `N : ℕ`. -/
theorem betaN_le_four_pi (N : ℕ) : betaN N ≤ 4 * Real.pi := by
  rw [betaN_def]
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  let x₀ := glNode N k
  have hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨(glNode_mem_Ioo N k).1.le, (glNode_mem_Ioo N k).2.le⟩
  let θ₀ := Real.arccos x₀
  have hcos₀ : Real.cos θ₀ = x₀ := Real.cos_arccos hx₀.1 hx₀.2
  let c : ℕ → ℝ := fun m ↦ Real.cos ((m : ℝ) * θ₀)
  let q : ℝ[X] := ∑ m ∈ Finset.range (N + 1), C (c m) * Chebyshev.T ℝ (m : ℤ)
  have hq_deg : q.natDegree ≤ N :=
    natDegree_sum_le_of_forall_le _ _ fun m hm ↦ (natDegree_mul_le).trans (by
      rw [natDegree_C, zero_add, Chebyshev.natDegree_T, Int.natAbs_natCast]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  have hq2_deg : (q ^ 2).natDegree < 2 * (N + 1) := by
    rw [sq]; exact lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add hq_deg hq_deg)) (by omega)
  have hquad := integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight_of_natDegree_lt
    (α := 0) (β := 0) (by norm_num) (by norm_num) hq2_deg
  have heval_sum : ∀ θ : ℝ, q.eval (Real.cos θ) =
      ∑ m ∈ Finset.range (N + 1), c m * Real.cos ((m : ℝ) * θ) := fun θ ↦ by
    simp only [q, Polynomial.eval_finsetSum, eval_mul, eval_C]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Chebyshev.T_real_cos]; norm_cast
  have hq_x₀ : q.eval x₀ = ∑ m ∈ Finset.range (N + 1), c m ^ 2 := by
    rw [← hcos₀, heval_sum θ₀]
    exact Finset.sum_congr rfl fun m _ ↦ (sq (c m)).symm
  have hq_x₀_ge : ((N : ℝ) + 1) / 4 ≤ q.eval x₀ := hq_x₀ ▸ sum_cos_sq_ge N θ₀
  have hq_x₀_pos : 0 < q.eval x₀ := lt_of_lt_of_le (by positivity) hq_x₀_ge
  have hpt_le : glWeight N k * q.eval x₀ ^ 2 ≤ ∫ x in (-1 : ℝ)..1, q.eval x ^ 2 := by
    have hL : (fun x : ℝ ↦ jacobiWeight 0 0 x * (q ^ 2).eval x) = fun x ↦ q.eval x ^ 2 := by
      ext x; simp [jacobiWeight_def, pow_two]
    rw [hL] at hquad
    rw [hquad]
    refine (Finset.single_le_sum (f := fun j : Fin (N + 1) ↦
      glWeight N j * (q ^ 2).eval (glNode N j)) (fun j _ ↦ by
        rw [eval_pow]; exact mul_nonneg (glWeight_pos N j).le (sq_nonneg _))
      (Finset.mem_univ k)).trans_eq' (by simp [x₀])
  have hcov : ∫ x in (-1 : ℝ)..1, q.eval x ^ 2 =
      ∫ θ in (0 : ℝ)..Real.pi, q.eval (Real.cos θ) ^ 2 * Real.sin θ := by
    have hc := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.pi)
      (f := Real.cos) (f' := fun θ ↦ -Real.sin θ) (g := fun x ↦ q.eval x ^ 2)
      (fun θ _ ↦ Real.hasDerivAt_cos θ) (by fun_prop) (by fun_prop)
    simp only [Function.comp_apply, Real.cos_zero, Real.cos_pi] at hc
    have hc_lhs : ∫ θ in (0 : ℝ)..Real.pi, q.eval (Real.cos θ) ^ 2 * (-Real.sin θ) =
        -∫ θ in (0 : ℝ)..Real.pi, q.eval (Real.cos θ) ^ 2 * Real.sin θ := by
      simp_rw [mul_neg, intervalIntegral.integral_neg]
    have hc_rhs : ∫ x in (1 : ℝ)..(-1), q.eval x ^ 2 = -∫ x in (-1 : ℝ)..1, q.eval x ^ 2 :=
      intervalIntegral.integral_symm (-1 : ℝ) 1
    linarith [hc, hc_lhs, hc_rhs]
  have hsin_le : ∫ θ in (0 : ℝ)..Real.pi, q.eval (Real.cos θ) ^ 2 * Real.sin θ ≤
      ∫ θ in (0 : ℝ)..Real.pi, q.eval (Real.cos θ) ^ 2 :=
    intervalIntegral.integral_mono_on Real.pi_pos.le
      ((by fun_prop : Continuous fun θ ↦ q.eval (Real.cos θ) ^ 2 * Real.sin θ).intervalIntegrable
        _ _)
      ((by fun_prop : Continuous fun θ ↦ q.eval (Real.cos θ) ^ 2).intervalIntegrable _ _)
      fun θ _ ↦ mul_le_of_le_one_right (sq_nonneg _) (Real.sin_le_one θ)
  have horth : ∫ θ in (0 : ℝ)..Real.pi, q.eval (Real.cos θ) ^ 2 ≤ Real.pi * q.eval x₀ := by
    have hsq_exp : ∀ θ : ℝ, q.eval (Real.cos θ) ^ 2 =
        ∑ m ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
          (c m * c l) * (Real.cos ((m : ℝ) * θ) * Real.cos ((l : ℝ) * θ)) := fun θ ↦ by
      rw [heval_sum θ, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hsq_exp]
    rw [intervalIntegral.integral_finsetSum fun m _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _]
    have hinner : ∀ m ∈ Finset.range (N + 1),
        (∫ θ in (0 : ℝ)..Real.pi, ∑ l ∈ Finset.range (N + 1),
          (c m * c l) * (Real.cos ((m : ℝ) * θ) * Real.cos ((l : ℝ) * θ))) =
          c m ^ 2 * (if m = 0 then Real.pi else Real.pi / 2) := fun m hm_mem ↦ by
      rw [intervalIntegral.integral_finsetSum fun l _ ↦
        Continuous.intervalIntegrable (by fun_prop) _ _]
      simp_rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos_zero_pi]
      rw [Finset.sum_eq_single m (fun l _ hl ↦ by simp [Ne.symm hl])
        (fun hm_abs ↦ absurd hm_mem hm_abs)]
      simp [sq]
    rw [Finset.sum_congr rfl hinner, hq_x₀, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    split_ifs with hm
    · rw [mul_comm]
    · have := mul_le_mul_of_nonneg_left (show Real.pi / 2 ≤ Real.pi by linarith [Real.pi_pos])
        (sq_nonneg (c m))
      linarith
  have hmain : glWeight N k * q.eval x₀ ^ 2 ≤ Real.pi * q.eval x₀ :=
    hpt_le.trans (hcov ▸ hsin_le.trans horth)
  have h1 : glWeight N k * q.eval x₀ ≤ Real.pi := by nlinarith
  have h2 : glWeight N k * (((N : ℝ) + 1) / 4) ≤ Real.pi :=
    (mul_le_mul_of_nonneg_left hq_x₀_ge (glWeight_pos N k).le).trans h1
  linarith

/-- Uniform boundedness `∃ C : ℝ, ∀ N : ℕ, betaN N ≤ C` (`lemma:boundedness`,
`main.tex:1147, 1325`). -/
theorem exists_betaN_uniform_bound : ∃ C : ℝ, ∀ N : ℕ, betaN N ≤ C :=
  ⟨4 * Real.pi, betaN_le_four_pi⟩

/-- Discrete orthonormality of `orthonormalLegendre` on `(N + 1)`-point Gauss–Legendre nodes for
degrees `m, k < N + 1`. -/
theorem sum_glWeight_mul_orthonormalLegendre (N : ℕ) {m k : ℕ}
    (hm : m < N + 1) (hk : k < N + 1) :
    ∑ j : Fin (N + 1), glWeight N j *
        (orthonormalLegendre m).eval (glNode N j) *
        (orthonormalLegendre k).eval (glNode N j) =
      if m = k then 1 else 0 := by
  have h := sum_gaussJacobiWeight_mul_jacobiPoly_mul
    (α := 0) (β := 0) (by norm_num) (by norm_num) hm hk
  simp only [orthonormalLegendre_def, orthonormalJacobiPoly_def, glWeight_def, glNode_def,
    eval_mul, eval_C]
  have hnorm_m : 0 < jacobiNormSq 0 0 m := jacobiNormSq_pos (by norm_num) (by norm_num) m
  have hfactor : ∑ j : Fin (N + 1),
      gaussJacobiWeight 0 0 (N + 1) j *
        ((Real.sqrt (jacobiNormSq 0 0 m))⁻¹ *
          (jacobiPoly ℝ 0 0 m).eval (jacobiZero 0 0 (N + 1) j)) *
        ((Real.sqrt (jacobiNormSq 0 0 k))⁻¹ *
          (jacobiPoly ℝ 0 0 k).eval (jacobiZero 0 0 (N + 1) j)) =
      (Real.sqrt (jacobiNormSq 0 0 m))⁻¹ * (Real.sqrt (jacobiNormSq 0 0 k))⁻¹ *
        ∑ j : Fin (N + 1), gaussJacobiWeight 0 0 (N + 1) j *
          (jacobiPoly ℝ 0 0 m).eval (jacobiZero 0 0 (N + 1) j) *
          (jacobiPoly ℝ 0 0 k).eval (jacobiZero 0 0 (N + 1) j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfactor, h]
  split_ifs with hmk
  · subst hmk
    rw [← mul_inv, Real.mul_self_sqrt hnorm_m.le, inv_mul_cancel₀ hnorm_m.ne']
  · simp

/-- Gauss–Legendre exactness for `∫ μ in (-1)..1, μ * P_m(μ) * P_k(μ) dμ` when `m, k ≤ N`. -/
theorem integral_X_mul_orthonormalLegendre_eq_sum (N : ℕ) {m k : ℕ}
    (hm : m ≤ N) (hk : k ≤ N) :
    ∫ μ in (-1 : ℝ)..1, μ * (orthonormalLegendre m).eval μ * (orthonormalLegendre k).eval μ =
      ∑ j : Fin (N + 1), glWeight N j * glNode N j *
        (orthonormalLegendre m).eval (glNode N j) *
        (orthonormalLegendre k).eval (glNode N j) := by
  let p : ℝ[X] := X * orthonormalLegendre m * orthonormalLegendre k
  have hpdeg : p.natDegree < 2 * (N + 1) := by
    have h1 : (X * orthonormalLegendre m * orthonormalLegendre k).natDegree ≤
        (X * orthonormalLegendre m).natDegree + (orthonormalLegendre k).natDegree :=
      natDegree_mul_le
    have h2 : (X * orthonormalLegendre m).natDegree ≤
        X.natDegree + (orthonormalLegendre m).natDegree :=
      natDegree_mul_le
    rw [natDegree_X, natDegree_orthonormalLegendre] at h2
    rw [natDegree_orthonormalLegendre] at h1
    change (X * orthonormalLegendre m * orthonormalLegendre k).natDegree < 2 * (N + 1)
    omega
  have hquad := integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight_of_natDegree_lt
    (α := 0) (β := 0) (by norm_num) (by norm_num) hpdeg
  have hL : (fun μ : ℝ ↦ jacobiWeight 0 0 μ * p.eval μ) =
      fun μ : ℝ ↦ μ * (orthonormalLegendre m).eval μ * (orthonormalLegendre k).eval μ := by
    ext μ; simp [p, jacobiWeight_def, eval_mul, eval_X]
  rw [hL] at hquad
  rw [hquad]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [p, glWeight_def, glNode_def, eval_mul, eval_X]; ring

/-- Full `(N + 1) × (N + 1)` Gauss–Legendre modal-to-nodal orthogonal transform `T_f`. -/
noncomputable def fullTransformMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i k ↦ Real.sqrt (glWeight N k) * (orthonormalLegendre i).eval (glNode N k)

/-- Entrywise evaluation of `fullTransformMatrix`. -/
@[simp] theorem fullTransformMatrix_apply (N : ℕ) (i k : Fin (N + 1)) :
    fullTransformMatrix N i k =
      Real.sqrt (glWeight N k) * (orthonormalLegendre i).eval (glNode N k) := (rfl)

/-- Orthogonality `T_f * T_fᵀ = 1`. -/
theorem fullTransformMatrix_mul_transpose (N : ℕ) :
    fullTransformMatrix N * (fullTransformMatrix N)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : (∑ k : Fin (N + 1),
      fullTransformMatrix N i k * (fullTransformMatrix N)ᵀ k j) =
      ∑ k : Fin (N + 1), glWeight N k *
        (orthonormalLegendre i).eval (glNode N k) *
        (orthonormalLegendre j).eval (glNode N k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.transpose_apply, fullTransformMatrix_apply]
    have hmul : (Real.sqrt (glWeight N k) * (orthonormalLegendre i).eval (glNode N k)) *
        (Real.sqrt (glWeight N k) * (orthonormalLegendre j).eval (glNode N k)) =
        (Real.sqrt (glWeight N k) * Real.sqrt (glWeight N k)) *
          (orthonormalLegendre i).eval (glNode N k) *
          (orthonormalLegendre j).eval (glNode N k) := by ring
    rw [hmul, Real.mul_self_sqrt (glWeight_pos N k).le]
  rw [hsum, sum_glWeight_mul_orthonormalLegendre N i.isLt j.isLt]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
    simp [hij, hne]

/-- `T_f` lies in `Matrix.orthogonalGroup (Fin (N + 1)) ℝ`. -/
theorem fullTransformMatrix_mem_orthogonalGroup (N : ℕ) :
    fullTransformMatrix N ∈ Matrix.orthogonalGroup (Fin (N + 1)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  exact fullTransformMatrix_mul_transpose N

/-- Transpose orthogonality `T_fᵀ * T_f = 1`. -/
theorem fullTransformMatrix_transpose_mul (N : ℕ) :
    (fullTransformMatrix N)ᵀ * fullTransformMatrix N = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff').mp (fullTransformMatrix_mem_orthogonalGroup N)
  simpa [Matrix.star_eq_conjTranspose] using h

/-- Truncated `N × (N + 1)` Gauss–Legendre transform matrix `T` with `T_{ik} = √(w_k) P_{i+1}(μ_k)`.
-/
noncomputable def truncTransformMatrix (N : ℕ) : Matrix (Fin N) (Fin (N + 1)) ℝ :=
  Matrix.of fun i k ↦ fullTransformMatrix N i.succ k

/-- Entrywise evaluation of `truncTransformMatrix`. -/
@[simp] theorem truncTransformMatrix_apply (N : ℕ) (i : Fin N) (k : Fin (N + 1)) :
    truncTransformMatrix N i k =
      Real.sqrt (glWeight N k) * (orthonormalLegendre (i.1 + 1)).eval (glNode N k) := (rfl)

/-- Row orthonormality `T * Tᵀ = 1`. -/
theorem truncTransformMatrix_mul_transpose (N : ℕ) :
    truncTransformMatrix N * (truncTransformMatrix N)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hmul : (∑ k : Fin (N + 1),
      truncTransformMatrix N i k * (truncTransformMatrix N)ᵀ k j) =
      (fullTransformMatrix N * (fullTransformMatrix N)ᵀ) i.succ j.succ := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.transpose_apply, truncTransformMatrix_apply, fullTransformMatrix_apply,
      Fin.val_succ]
  rw [hmul, fullTransformMatrix_mul_transpose, Matrix.one_apply]
  simp [Fin.succ_inj]

/-- Orthogonal-row property `(Tᵀ).IsOrthonormalCols` (`T * Tᵀ = 1`). -/
theorem truncTransformMatrix_transpose_isOrthonormalCols (N : ℕ) :
    (truncTransformMatrix N)ᵀ.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]
  exact truncTransformMatrix_mul_transpose N

/-- Diagonal matrix `M = diag(μ_0, ..., μ_N)` of Gauss–Legendre nodes. -/
noncomputable def nodeDiagMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal (glNode N)

/-- Definitional expansion of `nodeDiagMatrix`. -/
theorem nodeDiagMatrix_def (N : ℕ) :
    nodeDiagMatrix N = Matrix.diagonal (glNode N) := (rfl)

/-- Entrywise evaluation of `nodeDiagMatrix`. -/
@[simp] theorem nodeDiagMatrix_apply (N : ℕ) (i j : Fin (N + 1)) :
    nodeDiagMatrix N i j = if i = j then glNode N i else 0 := by
  rw [nodeDiagMatrix_def, Matrix.diagonal_apply]

/-- Diagonal matrix `|M| = diag(|μ_0|, ..., |μ_N|)`. -/
noncomputable def absNodeDiagMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal (fun k ↦ |glNode N k|)

/-- Definitional expansion of `absNodeDiagMatrix`. -/
theorem absNodeDiagMatrix_def (N : ℕ) :
    absNodeDiagMatrix N = Matrix.diagonal (fun k ↦ |glNode N k|) := (rfl)

/-- Entrywise evaluation of `absNodeDiagMatrix`. -/
@[simp] theorem absNodeDiagMatrix_apply (N : ℕ) (i j : Fin (N + 1)) :
    absNodeDiagMatrix N i j = if i = j then |glNode N i| else 0 := by
  rw [absNodeDiagMatrix_def, Matrix.diagonal_apply]

/-! ### 3. Full and Truncated P_N Flux Matrices and Stabilization Matrices -/

private lemma dotProduct_mulVec_left {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma dotProduct_mulVec_right {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : m → ℝ) (y : n → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Full `(N + 1) × (N + 1)` P_N flux matrix `A_f = T_f M T_fᵀ`. -/
noncomputable def fullFluxMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fullTransformMatrix N * nodeDiagMatrix N * (fullTransformMatrix N)ᵀ

/-- Definitional expansion of `fullFluxMatrix`. -/
theorem fullFluxMatrix_def (N : ℕ) :
    fullFluxMatrix N = fullTransformMatrix N * nodeDiagMatrix N * (fullTransformMatrix N)ᵀ :=
  (rfl)

/-- Entrywise integral representation `(A_f)_{ij} = ∫_{-1}^1 μ P_i(μ) P_j(μ) dμ`. -/
theorem fullFluxMatrix_apply_eq_integral (N : ℕ) (i j : Fin (N + 1)) :
    fullFluxMatrix N i j = ∫ μ in (-1 : ℝ)..1,
      μ * (orthonormalLegendre i).eval μ * (orthonormalLegendre j).eval μ := by
  rw [fullFluxMatrix_def, Matrix.mul_assoc, Matrix.mul_apply]
  have hsum : (∑ k : Fin (N + 1), fullTransformMatrix N i k *
      (nodeDiagMatrix N * (fullTransformMatrix N)ᵀ) k j) =
      ∑ k : Fin (N + 1), glWeight N k * glNode N k *
        (orthonormalLegendre i).eval (glNode N k) *
        (orthonormalLegendre j).eval (glNode N k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [nodeDiagMatrix_def, Matrix.diagonal_mul, Matrix.transpose_apply, fullTransformMatrix_apply,
      fullTransformMatrix_apply]
    have h : (Real.sqrt (glWeight N k) * (orthonormalLegendre i).eval (glNode N k)) *
        (glNode N k * (Real.sqrt (glWeight N k) * (orthonormalLegendre j).eval (glNode N k))) =
        (Real.sqrt (glWeight N k) * Real.sqrt (glWeight N k)) * glNode N k *
          (orthonormalLegendre i).eval (glNode N k) *
          (orthonormalLegendre j).eval (glNode N k) := by ring
    rw [h, Real.mul_self_sqrt (glWeight_pos N k).le]
  rw [hsum]
  exact (integral_X_mul_orthonormalLegendre_eq_sum N (Nat.lt_succ_iff.mp i.isLt)
    (Nat.lt_succ_iff.mp j.isLt)).symm

/-- Tridiagonal closed form of `(A_f)_{ij}` via `legendreRecA`. -/
theorem fullFluxMatrix_apply (N : ℕ) (i j : Fin (N + 1)) :
    fullFluxMatrix N i j =
      (if i.1 + 1 = j.1 then legendreRecA i.1 else 0) +
        (if j.1 + 1 = i.1 then legendreRecA j.1 else 0) := by
  rw [fullFluxMatrix_apply_eq_integral]
  have hint : ∀ (m : ℕ), ∫ μ in (-1 : ℝ)..1,
      μ * (orthonormalLegendre m).eval μ * (orthonormalLegendre j).eval μ =
      legendreRecA m * (if m + 1 = j.1 then 1 else 0) +
        (if m = 0 then 0 else legendreRecA (m - 1) * (if m - 1 = j.1 then 1 else 0)) := by
    intro m
    have hfun : (fun μ : ℝ ↦
        μ * (orthonormalLegendre m).eval μ * (orthonormalLegendre j).eval μ) =
        fun μ : ℝ ↦ legendreRecA m *
            ((orthonormalLegendre (m + 1)).eval μ * (orthonormalLegendre j).eval μ) +
          if m = 0 then 0 else legendreRecA (m - 1) *
            ((orthonormalLegendre (m - 1)).eval μ * (orthonormalLegendre j).eval μ) := by
      ext μ
      have hrec := congrArg (eval μ) (X_mul_orthonormalLegendre m)
      simp only [eval_mul, eval_X, eval_C, eval_add] at hrec
      by_cases hm : m = 0
      · simp only [hm, ↓reduceIte, eval_zero, add_zero] at hrec ⊢
        rw [hrec]; ring
      · simp only [hm, ↓reduceIte, eval_mul, eval_C] at hrec ⊢
        rw [hrec]; ring
    rw [hfun]
    have hi1 : IntervalIntegrable (fun μ : ℝ ↦ legendreRecA m *
        ((orthonormalLegendre (m + 1)).eval μ * (orthonormalLegendre j).eval μ))
        MeasureTheory.volume (-1) 1 :=
      (((Polynomial.continuous _).mul (Polynomial.continuous _)).const_mul _).intervalIntegrable
        _ _
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte, add_zero]
      rw [intervalIntegral.integral_const_mul, integral_orthonormalLegendre_mul]
    · simp only [hm, ↓reduceIte]
      have hi2 : IntervalIntegrable (fun μ : ℝ ↦ legendreRecA (m - 1) *
            ((orthonormalLegendre (m - 1)).eval μ * (orthonormalLegendre j).eval μ))
          MeasureTheory.volume (-1) 1 :=
        (((Polynomial.continuous _).mul (Polynomial.continuous _)).const_mul _).intervalIntegrable
          _ _
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_orthonormalLegendre_mul,
        integral_orthonormalLegendre_mul]
  rw [hint i.1]
  by_cases hi0 : i.1 = 0
  · simp only [hi0, ↓reduceIte, add_zero, mul_ite, mul_one, mul_zero]
    by_cases hj : j.1 = 1
    · simp [hj]
    · have h1 : (1 : ℕ) ≠ j.1 := fun h ↦ hj h.symm
      simp [h1]
  · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    simp only [hm_eq, Nat.succ_sub_one, mul_ite, mul_one, mul_zero]
    by_cases h1 : m + 1 + 1 = j.1 <;> by_cases h2 : j.1 + 1 = m + 1
    · exfalso; omega
    · have hne1 : m ≠ j.1 := by omega
      have hne2 : j.1 ≠ m := hne1.symm
      simp [h1, hne1, hne2]
    · have heq : m = j.1 := by omega
      simp [heq]
    · have hne1 : m ≠ j.1 := by omega
      have hne2 : j.1 ≠ m := hne1.symm
      simp [h1, hne1, hne2]

/-- Truncated `N × N` P_N flux matrix `A = T M Tᵀ`. -/
noncomputable def fluxMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  truncTransformMatrix N * nodeDiagMatrix N * (truncTransformMatrix N)ᵀ

/-- Definitional expansion of `fluxMatrix`. -/
theorem fluxMatrix_def (N : ℕ) :
    fluxMatrix N = truncTransformMatrix N * nodeDiagMatrix N * (truncTransformMatrix N)ᵀ := (rfl)

/-- Matching entries of `fluxMatrix N` and `fullFluxMatrix N` at shifted indices `i.succ`,
`j.succ`. -/
theorem fluxMatrix_apply_eq_full (N : ℕ) (i j : Fin N) :
    fluxMatrix N i j = fullFluxMatrix N i.succ j.succ := by
  rw [fluxMatrix_def, fullFluxMatrix_def, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [nodeDiagMatrix_def, Matrix.diagonal_mul, Matrix.transpose_apply,
    truncTransformMatrix_apply, fullTransformMatrix_apply, Fin.val_succ]

/-- Explicit tridiagonal entries of `fluxMatrix N`. -/
theorem fluxMatrix_apply (N : ℕ) (i j : Fin N) :
    fluxMatrix N i j =
      (if i.1 + 1 = j.1 then legendreRecA (i.1 + 1) else 0) +
        (if j.1 + 1 = i.1 then legendreRecA (j.1 + 1) else 0) := by
  rw [fluxMatrix_apply_eq_full, fullFluxMatrix_apply]
  simp only [Fin.val_succ, Nat.add_right_cancel_iff]

/-- Symmetry `Aᵀ = A`. -/
@[simp] theorem fluxMatrix_transpose (N : ℕ) : (fluxMatrix N)ᵀ = fluxMatrix N := by
  ext i j
  rw [Matrix.transpose_apply, fluxMatrix_apply, fluxMatrix_apply, add_comm]

/-- Stabilization matrix `|A| = T |M| Tᵀ`. -/
noncomputable def absFluxMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  truncTransformMatrix N * absNodeDiagMatrix N * (truncTransformMatrix N)ᵀ

/-- Definitional expansion of `absFluxMatrix`. -/
theorem absFluxMatrix_def (N : ℕ) :
    absFluxMatrix N = truncTransformMatrix N * absNodeDiagMatrix N * (truncTransformMatrix N)ᵀ :=
  (rfl)

/-- Symmetry `|A|ᵀ = |A|`. -/
@[simp] theorem absFluxMatrix_transpose (N : ℕ) : (absFluxMatrix N)ᵀ = absFluxMatrix N := by
  rw [absFluxMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    absNodeDiagMatrix_def, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Positive upwind flux matrix `A⁺ = (1/2) T (M + |M|) Tᵀ`. -/
noncomputable def fluxMatrixPos (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / 2 : ℝ) •
    (truncTransformMatrix N * (nodeDiagMatrix N + absNodeDiagMatrix N) * (truncTransformMatrix N)ᵀ)

/-- Definitional expansion of `fluxMatrixPos`. -/
theorem fluxMatrixPos_def (N : ℕ) :
    fluxMatrixPos N = (1 / 2 : ℝ) •
      (truncTransformMatrix N * (nodeDiagMatrix N + absNodeDiagMatrix N) *
        (truncTransformMatrix N)ᵀ) := (rfl)

/-- Symmetry `(A⁺)ᵀ = A⁺`. -/
@[simp] theorem fluxMatrixPos_transpose (N : ℕ) : (fluxMatrixPos N)ᵀ = fluxMatrixPos N := by
  rw [fluxMatrixPos_def, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_add, nodeDiagMatrix_def, absNodeDiagMatrix_def,
    Matrix.diagonal_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Negative upwind flux matrix `A⁻ = (1/2) T (M - |M|) Tᵀ`. -/
noncomputable def fluxMatrixNeg (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / 2 : ℝ) •
    (truncTransformMatrix N * (nodeDiagMatrix N - absNodeDiagMatrix N) * (truncTransformMatrix N)ᵀ)

/-- Definitional expansion of `fluxMatrixNeg`. -/
theorem fluxMatrixNeg_def (N : ℕ) :
    fluxMatrixNeg N = (1 / 2 : ℝ) •
      (truncTransformMatrix N * (nodeDiagMatrix N - absNodeDiagMatrix N) *
        (truncTransformMatrix N)ᵀ) := (rfl)

/-- Symmetry `(A⁻)ᵀ = A⁻`. -/
@[simp] theorem fluxMatrixNeg_transpose (N : ℕ) : (fluxMatrixNeg N)ᵀ = fluxMatrixNeg N := by
  rw [fluxMatrixNeg_def, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_sub, nodeDiagMatrix_def, absNodeDiagMatrix_def,
    Matrix.diagonal_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Flux splitting identity `A = A⁺ + A⁻`. -/
theorem fluxMatrix_eq_pos_add_neg (N : ℕ) :
    fluxMatrix N = fluxMatrixPos N + fluxMatrixNeg N := by
  rw [fluxMatrixPos_def, fluxMatrixNeg_def, ← smul_add,
    ← Matrix.add_mul, ← Matrix.mul_add]
  have hM : (nodeDiagMatrix N + absNodeDiagMatrix N) +
      (nodeDiagMatrix N - absNodeDiagMatrix N) = (2 : ℝ) • nodeDiagMatrix N := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, nodeDiagMatrix_apply, absNodeDiagMatrix_apply,
      Matrix.smul_apply, smul_eq_mul]
    by_cases h : i = j
    · simp [h]; ring
    · simp [h]
  rw [hM, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  norm_num [fluxMatrix_def]

/-- Stabilization splitting identity `|A| = A⁺ - A⁻`. -/
theorem absFluxMatrix_eq_pos_sub_neg (N : ℕ) :
    absFluxMatrix N = fluxMatrixPos N - fluxMatrixNeg N := by
  rw [fluxMatrixPos_def, fluxMatrixNeg_def, ← smul_sub,
    ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hM : (nodeDiagMatrix N + absNodeDiagMatrix N) -
      (nodeDiagMatrix N - absNodeDiagMatrix N) = (2 : ℝ) • absNodeDiagMatrix N := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, nodeDiagMatrix_apply, absNodeDiagMatrix_apply,
      Matrix.smul_apply, smul_eq_mul]
    by_cases h : i = j
    · simp [h]; ring
    · simp [h]
  rw [hM, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  norm_num [absFluxMatrix_def]

/-- Positive semidefiniteness `0 ≤ u ⬝ᵥ (|A| *ᵥ u)`. -/
theorem dotProduct_absFluxMatrix_nonneg (N : ℕ) (u : Fin N → ℝ) :
    0 ≤ u ⬝ᵥ (absFluxMatrix N *ᵥ u) := by
  rw [absFluxMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    absNodeDiagMatrix_def, dotProduct]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  have : 0 ≤ |glNode N k| := abs_nonneg _
  nlinarith [sq_nonneg (((truncTransformMatrix N)ᵀ *ᵥ u) k)]

/-- Positive semidefiniteness `0 ≤ u ⬝ᵥ (A⁺ *ᵥ u)`. -/
theorem dotProduct_fluxMatrixPos_nonneg (N : ℕ) (u : Fin N → ℝ) :
    0 ≤ u ⬝ᵥ (fluxMatrixPos N *ᵥ u) := by
  rw [fluxMatrixPos_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  refine mul_nonneg (by norm_num) ?_
  rw [dotProduct]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  simp only [Matrix.add_mulVec, Pi.add_apply, nodeDiagMatrix_def, absNodeDiagMatrix_def,
    Matrix.mulVec_diagonal]
  have hle : 0 ≤ glNode N k + |glNode N k| := neg_le_iff_add_nonneg.mp (neg_abs_le (glNode N k))
  nlinarith [sq_nonneg (((truncTransformMatrix N)ᵀ *ᵥ u) k)]

/-- Negative semidefiniteness `u ⬝ᵥ (A⁻ *ᵥ u) ≤ 0`. -/
theorem dotProduct_fluxMatrixNeg_nonpos (N : ℕ) (u : Fin N → ℝ) :
    u ⬝ᵥ (fluxMatrixNeg N *ᵥ u) ≤ 0 := by
  rw [fluxMatrixNeg_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_
  rw [dotProduct]
  refine Finset.sum_nonpos fun k _ ↦ ?_
  simp only [Matrix.sub_mulVec, Pi.sub_apply, nodeDiagMatrix_def, absNodeDiagMatrix_def,
    Matrix.mulVec_diagonal]
  have hle : glNode N k - |glNode N k| ≤ 0 := sub_nonpos.mpr (le_abs_self (glNode N k))
  nlinarith [sq_nonneg (((truncTransformMatrix N)ᵀ *ᵥ u) k)]

/-! ### 4. Coupling Vectors and P_N Preservation (`lemma:PnPreservation`) -/

/-- Moment coupling vector `b = (γ_1, 0, ..., 0)ᵀ ∈ ℝ^N`. -/
noncomputable def momentCouplingVec (N : ℕ) : Fin N → ℝ :=
  fun i ↦ if i.1 = 0 then legendreNorm 1 else 0

/-- Entrywise evaluation of `momentCouplingVec`. -/
@[simp] theorem momentCouplingVec_apply (N : ℕ) (i : Fin N) :
    momentCouplingVec N i = if i.1 = 0 then legendreNorm 1 else 0 := (rfl)

/-- Scaled coupling vector `a = γ_0⁻¹ b = (a_0, 0, ..., 0)ᵀ ∈ ℝ^N`. -/
noncomputable def scaledCouplingVec (N : ℕ) : Fin N → ℝ :=
  (legendreNorm 0)⁻¹ • momentCouplingVec N

/-- Definitional expansion of `scaledCouplingVec`. -/
theorem scaledCouplingVec_def (N : ℕ) :
    scaledCouplingVec N = (legendreNorm 0)⁻¹ • momentCouplingVec N := (rfl)

/-- Entrywise evaluation of `scaledCouplingVec`. -/
@[simp] theorem scaledCouplingVec_apply (N : ℕ) (i : Fin N) :
    scaledCouplingVec N i = if i.1 = 0 then legendreRecA 0 else 0 := by
  rw [scaledCouplingVec_def, Pi.smul_apply, momentCouplingVec_apply, smul_eq_mul]
  split_ifs
  · rw [inv_mul_eq_div, legendreNorm_one_div_zero]
  · simp

/-- Full-system coupling vector `a_f = (0, a_0, 0, ..., 0)ᵀ ∈ ℝ^(N + 1)`. -/
noncomputable def fullCouplingVec (N : ℕ) : Fin (N + 1) → ℝ :=
  fun i ↦ if i.1 = 1 then legendreRecA 0 else 0

/-- Entrywise evaluation of `fullCouplingVec`. -/
@[simp] theorem fullCouplingVec_apply (N : ℕ) (i : Fin (N + 1)) :
    fullCouplingVec N i = if i.1 = 1 then legendreRecA 0 else 0 := (rfl)

/-- Zero-extended moment vector `v = (0, g_1, ..., g_N)ᵀ ∈ ℝ^(N + 1)`. -/
def extendMicVec (N : ℕ) (g : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  Fin.cons 0 g

/-- Definitional expansion of `extendMicVec`. -/
theorem extendMicVec_def (N : ℕ) (g : Fin N → ℝ) :
    extendMicVec N g = Fin.cons 0 g := (rfl)

/-- Zero entry of `extendMicVec`. -/
@[simp] theorem extendMicVec_zero (N : ℕ) (g : Fin N → ℝ) :
    extendMicVec N g 0 = 0 := (rfl)

/-- Successor entry of `extendMicVec`. -/
@[simp] theorem extendMicVec_succ (N : ℕ) (g : Fin N → ℝ) (i : Fin N) :
    extendMicVec N g i.succ = g i := (rfl)

/-- Transformed vector `v̂ = T_fᵀ v ∈ ℝ^(N + 1)` (= `Tᵀ g`). -/
noncomputable def hatMicVec (N : ℕ) (g : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  (fullTransformMatrix N)ᵀ *ᵥ extendMicVec N g

/-- Definitional expansion of `hatMicVec`. -/
theorem hatMicVec_def (N : ℕ) (g : Fin N → ℝ) :
    hatMicVec N g = (fullTransformMatrix N)ᵀ *ᵥ extendMicVec N g := (rfl)

/-- Definitional equivalence `hatMicVec N g = (truncTransformMatrix N)ᵀ *ᵥ g`. -/
theorem hatMicVec_eq_trunc (N : ℕ) (g : Fin N → ℝ) :
    hatMicVec N g = (truncTransformMatrix N)ᵀ *ᵥ g := by
  ext k
  rw [hatMicVec_def, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_succ]
  simp [extendMicVec_zero, extendMicVec_succ, truncTransformMatrix_apply]

/-- Norm preservation `v̂ ⬝ᵥ v̂ = g ⬝ᵥ g`. -/
theorem dotProduct_hatMicVec_self (N : ℕ) (g : Fin N → ℝ) :
    hatMicVec N g ⬝ᵥ hatMicVec N g = g ⬝ᵥ g := by
  rw [hatMicVec_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose, Matrix.mulVec_mulVec, fullTransformMatrix_mul_transpose,
    Matrix.one_mulVec, dotProduct, Fin.sum_univ_succ]
  simp [extendMicVec_zero, extendMicVec_succ, dotProduct]

/-- Block action `A_f *ᵥ (0, g) = (a ⬝ᵥ g, A *ᵥ g)`. -/
theorem fullFluxMatrix_mulVec_extendMicVec (N : ℕ) (g : Fin N → ℝ) :
    fullFluxMatrix N *ᵥ extendMicVec N g =
      Fin.cons (scaledCouplingVec N ⬝ᵥ g) (fluxMatrix N *ᵥ g) := by
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [extendMicVec_zero, mul_zero, zero_add, extendMicVec_succ, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fullFluxMatrix_apply, scaledCouplingVec_apply]
    simp only [Fin.val_zero, Fin.val_succ, zero_add, Nat.succ_ne_zero, ↓reduceIte, add_zero]
    by_cases hj : j.1 = 0
    · simp [hj]
    · simp [hj]
  | succ i =>
    rw [Fin.cons_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [extendMicVec_zero, mul_zero, zero_add, extendMicVec_succ]
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fluxMatrix_apply_eq_full]

/-- **Repaired Lemma 3.4 (`lemma:PnPreservation`, Part 1)**:
`gᵀ A² g + (aᵀ g)² = v̂ᵀ M² v̂` (for `g₁ ≠ 0`, `gᵀ A² g < v̂ᵀ M² v̂`). -/
theorem pnPreservation_fluxMatrixSq_add (N : ℕ) (g : Fin N → ℝ) :
    g ⬝ᵥ ((fluxMatrix N ^ 2) *ᵥ g) + (scaledCouplingVec N ⬝ᵥ g) ^ 2 =
      hatMicVec N g ⬝ᵥ ((nodeDiagMatrix N ^ 2) *ᵥ hatMicVec N g) := by
  have h1 : (fullFluxMatrix N *ᵥ extendMicVec N g) ⬝ᵥ (fullFluxMatrix N *ᵥ extendMicVec N g) =
      g ⬝ᵥ ((fluxMatrix N ^ 2) *ᵥ g) + (scaledCouplingVec N ⬝ᵥ g) ^ 2 := by
    rw [fullFluxMatrix_mulVec_extendMicVec, dotProduct, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hrest : (∑ i : Fin N, (fluxMatrix N *ᵥ g) i * (fluxMatrix N *ᵥ g) i) =
        g ⬝ᵥ ((fluxMatrix N ^ 2) *ᵥ g) := by
      rw [← dotProduct, dotProduct_mulVec_left, fluxMatrix_transpose, Matrix.mulVec_mulVec, ← sq]
    rw [hrest]; ring
  have h2 : (fullFluxMatrix N *ᵥ extendMicVec N g) ⬝ᵥ (fullFluxMatrix N *ᵥ extendMicVec N g) =
      hatMicVec N g ⬝ᵥ ((nodeDiagMatrix N ^ 2) *ᵥ hatMicVec N g) := by
    rw [fullFluxMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← hatMicVec_def, dotProduct_mulVec_left, Matrix.mulVec_mulVec,
      fullTransformMatrix_transpose_mul, Matrix.one_mulVec, dotProduct_mulVec_left,
      nodeDiagMatrix_def, Matrix.diagonal_transpose, ← nodeDiagMatrix_def, Matrix.mulVec_mulVec,
      ← sq]
  exact h1.symm.trans h2

/-- Inequality consequence of repaired Lemma 3.4: `gᵀ A² g ≤ v̂ᵀ M² v̂`. -/
theorem pnPreservation_fluxMatrixSq_le (N : ℕ) (g : Fin N → ℝ) :
    g ⬝ᵥ ((fluxMatrix N ^ 2) *ᵥ g) ≤
      hatMicVec N g ⬝ᵥ ((nodeDiagMatrix N ^ 2) *ᵥ hatMicVec N g) := by
  linarith [pnPreservation_fluxMatrixSq_add N g, sq_nonneg (scaledCouplingVec N ⬝ᵥ g)]

/-- **Lemma 3.4 (`lemma:PnPreservation`, Part 2)**: `gᵀ |A| g = v̂ᵀ |M| v̂`. -/
theorem pnPreservation_absFluxMatrix (N : ℕ) (g : Fin N → ℝ) :
    g ⬝ᵥ (absFluxMatrix N *ᵥ g) =
      hatMicVec N g ⬝ᵥ (absNodeDiagMatrix N *ᵥ hatMicVec N g) := by
  rw [absFluxMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← hatMicVec_eq_trunc, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    ← hatMicVec_eq_trunc]

/-- **Lemma 3.4 (`lemma:PnPreservation`, Part 3)**:
`gᵀ (a aᵀ) g = v̂ᵀ (T_fᵀ a_f a_fᵀ T_f) v̂`. -/
theorem pnPreservation_coupling (N : ℕ) (g : Fin N → ℝ) :
    (scaledCouplingVec N ⬝ᵥ g) ^ 2 =
      (((fullTransformMatrix N)ᵀ *ᵥ fullCouplingVec N) ⬝ᵥ hatMicVec N g) ^ 2 := by
  have hdot : ((fullTransformMatrix N)ᵀ *ᵥ fullCouplingVec N) ⬝ᵥ hatMicVec N g =
      scaledCouplingVec N ⬝ᵥ g := by
    rw [hatMicVec_def, dotProduct_mulVec_left, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
      fullTransformMatrix_mul_transpose, Matrix.one_mulVec, dotProduct_comm, dotProduct,
      Fin.sum_univ_succ, fullCouplingVec_apply]
    simp only [Fin.val_zero, Nat.zero_ne_one, ↓reduceIte, extendMicVec_zero, mul_zero, zero_add,
      fullCouplingVec_apply, Fin.val_succ, Nat.add_eq_right, extendMicVec_succ, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [scaledCouplingVec_apply, mul_comm]
  rw [hdot]

/-- Coupling transform identity (`main.tex:1302`):
`(T_fᵀ a_f)_k = √(w_k / 2) * μ_k`. -/
theorem fullTransformMatrix_transpose_mulVec_fullCouplingVec (N : ℕ) (k : Fin (N + 1)) :
    ((fullTransformMatrix N)ᵀ *ᵥ fullCouplingVec N) k =
      Real.sqrt (glWeight N k / 2) * glNode N k := by
  cases N with
  | zero =>
    have hk0 : k = 0 := Fin.eq_zero k
    subst hk0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    simp only [Matrix.transpose_apply, fullTransformMatrix_apply, fullCouplingVec_apply,
      Fin.val_zero, Nat.zero_ne_one, ↓reduceIte, mul_zero]
    have hzero : glNode 0 0 = 0 := by
      have := jacobiLargestZero_one (α := 0) (β := 0) (by norm_num) (by norm_num)
      simpa [glNode_def, jacobiLargestZero_def] using this
    simp [hzero]
  | succ M =>
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Matrix.transpose_apply, fullTransformMatrix_apply, fullCouplingVec_apply,
      Fin.val_zero, Nat.zero_ne_one, ↓reduceIte, mul_zero, zero_add, Fin.val_succ,
      Nat.add_eq_right, zero_add]
    have hsum : (∑ i : Fin M, Real.sqrt (glWeight (M + 1) k) *
        (orthonormalLegendre (i.1 + 1 + 1)).eval (glNode (M + 1) k) *
        if i.1 + 1 = 0 then legendreRecA 0 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp
    rw [hsum, add_zero, orthonormalLegendre_one_eval, legendreRecA_zero,
      Real.sqrt_div (glWeight_pos (M + 1) k).le]
    have h3 : (Real.sqrt 3)⁻¹ * Real.sqrt (3 / 2) = (Real.sqrt 2)⁻¹ := by
      rw [Real.sqrt_div (by norm_num), inv_mul_eq_div, div_div,
        div_mul_cancel_right₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
    calc Real.sqrt (glWeight (M + 1) k) * (Real.sqrt (3 / 2) * glNode (M + 1) k) *
          (1 / Real.sqrt 3)
        = Real.sqrt (glWeight (M + 1) k) * ((Real.sqrt 3)⁻¹ * Real.sqrt (3 / 2)) *
            glNode (M + 1) k := by ring
      _ = Real.sqrt (glWeight (M + 1) k) / Real.sqrt 2 * glNode (M + 1) k := by
          rw [h3, div_eq_mul_inv]

/-- Quadratic bound `(A⁺)² + (A⁻)² ≤ T M² Tᵀ` used in repaired `lemma:boundedness`. -/
theorem dotProduct_fluxMatrixPos_sq_add_neg_sq_le (N : ℕ) (d : Fin N → ℝ) :
    d ⬝ᵥ (((fluxMatrixPos N) ^ 2 + (fluxMatrixNeg N) ^ 2) *ᵥ d) ≤
      hatMicVec N d ⬝ᵥ ((nodeDiagMatrix N ^ 2) *ᵥ hatMicVec N d) := by
  let Dp : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    (1 / 2 : ℝ) • (nodeDiagMatrix N + absNodeDiagMatrix N)
  let Dm : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    (1 / 2 : ℝ) • (nodeDiagMatrix N - absNodeDiagMatrix N)
  have hP_eq : fluxMatrixPos N = truncTransformMatrix N * Dp * (truncTransformMatrix N)ᵀ := by
    rw [fluxMatrixPos_def, Matrix.mul_smul, Matrix.smul_mul]
  have hM_eq : fluxMatrixNeg N = truncTransformMatrix N * Dm * (truncTransformMatrix N)ᵀ := by
    rw [fluxMatrixNeg_def, Matrix.mul_smul, Matrix.smul_mul]
  let T := truncTransformMatrix N
  let y : Fin (N + 1) → ℝ := Tᵀ *ᵥ d
  have hTT : ∀ z : Fin (N + 1) → ℝ,
      (T *ᵥ z) ⬝ᵥ (T *ᵥ z) = (Tᵀ *ᵥ (T *ᵥ z)) ⬝ᵥ (Tᵀ *ᵥ (T *ᵥ z)) := by
    intro z
    calc (T *ᵥ z) ⬝ᵥ (T *ᵥ z)
        = (T *ᵥ z) ⬝ᵥ ((T * Tᵀ) *ᵥ (T *ᵥ z)) := by
            rw [truncTransformMatrix_mul_transpose, Matrix.one_mulVec]
      _ = (T *ᵥ z) ⬝ᵥ (T *ᵥ (Tᵀ *ᵥ (T *ᵥ z))) := by rw [← Matrix.mulVec_mulVec]
      _ = (Tᵀ *ᵥ (T *ᵥ z)) ⬝ᵥ (Tᵀ *ᵥ (T *ᵥ z)) := dotProduct_mulVec_right T _ _
  have hproj : ∀ z : Fin (N + 1) → ℝ, (Tᵀ *ᵥ (T *ᵥ z)) ⬝ᵥ (Tᵀ *ᵥ (T *ᵥ z)) ≤ z ⬝ᵥ z := by
    intro z
    have horth : (Tᵀ *ᵥ (T *ᵥ z)) ⬝ᵥ (z - Tᵀ *ᵥ (T *ᵥ z)) = 0 := by
      rw [dotProduct_sub, dotProduct_mulVec_left, Matrix.transpose_transpose, ← hTT z, sub_self]
    have hdot : (Tᵀ *ᵥ (T *ᵥ z)) ⬝ᵥ z = (Tᵀ *ᵥ (T *ᵥ z)) ⬝ᵥ (Tᵀ *ᵥ (T *ᵥ z)) := by
      have h1 := horth
      rw [dotProduct_sub] at h1
      linarith
    have hsplit : (z - Tᵀ *ᵥ (T *ᵥ z)) ⬝ᵥ (z - Tᵀ *ᵥ (T *ᵥ z)) =
        z ⬝ᵥ z - (Tᵀ *ᵥ (T *ᵥ z)) ⬝ᵥ (Tᵀ *ᵥ (T *ᵥ z)) := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub,
        dotProduct_comm z (Tᵀ *ᵥ (T *ᵥ z)), hdot]
      ring
    have hnonneg : 0 ≤ (z - Tᵀ *ᵥ (T *ᵥ z)) ⬝ᵥ (z - Tᵀ *ᵥ (T *ᵥ z)) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    linarith
  have hDp_sq : d ⬝ᵥ ((fluxMatrixPos N ^ 2) *ᵥ d) ≤ (Dp *ᵥ y) ⬝ᵥ (Dp *ᵥ y) := by
    have hlhs : d ⬝ᵥ ((fluxMatrixPos N ^ 2) *ᵥ d) = (T *ᵥ (Dp *ᵥ y)) ⬝ᵥ (T *ᵥ (Dp *ᵥ y)) := by
      rw [sq, ← Matrix.mulVec_mulVec, dotProduct_mulVec_right, fluxMatrixPos_transpose,
        hP_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hlhs, hTT]
    exact hproj (Dp *ᵥ y)
  have hDm_sq : d ⬝ᵥ ((fluxMatrixNeg N ^ 2) *ᵥ d) ≤ (Dm *ᵥ y) ⬝ᵥ (Dm *ᵥ y) := by
    have hlhs : d ⬝ᵥ ((fluxMatrixNeg N ^ 2) *ᵥ d) = (T *ᵥ (Dm *ᵥ y)) ⬝ᵥ (T *ᵥ (Dm *ᵥ y)) := by
      rw [sq, ← Matrix.mulVec_mulVec, dotProduct_mulVec_right, fluxMatrixNeg_transpose,
        hM_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hlhs, hTT]
    exact hproj (Dm *ᵥ y)
  have hdiag : (Dp *ᵥ y) ⬝ᵥ (Dp *ᵥ y) + (Dm *ᵥ y) ⬝ᵥ (Dm *ᵥ y) =
      hatMicVec N d ⬝ᵥ ((nodeDiagMatrix N ^ 2) *ᵥ hatMicVec N d) := by
    rw [hatMicVec_eq_trunc]
    change (Dp *ᵥ y) ⬝ᵥ (Dp *ᵥ y) + (Dm *ᵥ y) ⬝ᵥ (Dm *ᵥ y) =
      y ⬝ᵥ ((nodeDiagMatrix N ^ 2) *ᵥ y)
    have hM2 : nodeDiagMatrix N ^ 2 = Matrix.diagonal (fun k ↦ glNode N k ^ 2) := by
      rw [sq, nodeDiagMatrix_def, Matrix.diagonal_mul_diagonal]
      congr 1; ext k; ring
    rw [dotProduct, dotProduct, dotProduct, ← Finset.sum_add_distrib, hM2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Dp, Dm, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.add_mulVec,
      Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply, nodeDiagMatrix_def, absNodeDiagMatrix_def,
      Matrix.mulVec_diagonal]
    have hsq : |glNode N k| ^ 2 = glNode N k ^ 2 := sq_abs (glNode N k)
    linear_combination (1 / 2 : ℝ) * (y k) ^ 2 * hsq
  calc d ⬝ᵥ (((fluxMatrixPos N) ^ 2 + (fluxMatrixNeg N) ^ 2) *ᵥ d)
      = d ⬝ᵥ ((fluxMatrixPos N ^ 2) *ᵥ d) + d ⬝ᵥ ((fluxMatrixNeg N ^ 2) *ᵥ d) := by
          rw [Matrix.add_mulVec, dotProduct_add]
    _ ≤ (Dp *ᵥ y) ⬝ᵥ (Dp *ᵥ y) + (Dm *ᵥ y) ⬝ᵥ (Dm *ᵥ y) := add_le_add hDp_sq hDm_sq
    _ = hatMicVec N d ⬝ᵥ ((nodeDiagMatrix N ^ 2) *ᵥ hatMicVec N d) := hdiag

end Papers.arxiv_2402_16746
