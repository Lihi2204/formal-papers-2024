module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arunima Bhattacharya, Micah Warren, Daniel
   Weser, "A Liouville type theorem for ancient Lagrangian mean curvature flows",
   arXiv:2407.12733, https://arxiv.org/abs/2407.12733, DOI:
   https://doi.org/10.1080/03605302.2024.2439351. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12733.LinearizedOperator

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Det.Rpow

/-!
# Jacobi Inequality for Convex Potential Lagrangian Mean Curvature Flow

Formalization of the second part of Section 2 (*Jacobi Inequality*) of Arunima Bhattacharya,
Micah Warren, and Daniel Weser, *A Liouville type theorem for ancient Lagrangian Mean Curvature
flows* (`arXiv:2407.12733`, `arxiv.tex`, lines 232–328), under
standard Lean axioms: the pointwise algebraic spectral inequality and the parabolic Jacobi
inequality $L_u b + 2 \lvert \nabla_g b \rvert^2 / b \le 0$ for smooth convex solutions of
$\partial_t u = \Theta(D^2_x u) - \Theta_0$, together with `Fin 2` witnesses.

## Main declarations
- `Papers.arxiv_2407_12733.lagrangian_jacobi_algebraic_inequality`
- `Papers.arxiv_2407_12733.lagrangian_jacobi_inequality`,
  `lagrangian_jacobi_inequality_zero_phase`, `lagrangian_jacobi_inequality_of_convexOn`,
  `lagrangian_jacobi_inequality_of_nhds`
- `Papers.arxiv_2407_12733.lagrangian_jacobi_inequality_fin2_witness`,
  `lagrangian_jacobi_algebraic_sharpness_fin2`

## Source correspondence
Section 2 (`lines 232–328`) of `arxiv.tex`: Lemma 2.1 and
`\label{jacobi ineq}` (`lagrangian_jacobi_inequality`, `lagrangian_jacobi_inequality_zero_phase`,
`lagrangian_jacobi_inequality_of_convexOn`).

## Formalization Notes
Two intermediate display slips appear in the proof of Lemma 2.1 in `arxiv.tex` (neither affects
subsequent lines or the final inequality): (1) line 273 writes `+ 2 g^{ii} Du_{ik} \cdot Du_{il}`
instead of `- 2 g^{ii} Du_{ik} \cdot Du_{il}` (restored on line 279); (2) line 300 has a stray `L`
in `-2 g^{ii} g^{jj} g^{kk} (\lambda_i + \lambda_j) \lambda_k L u_{ijk}^2` (dropped on line 313).
-/

public section
noncomputable section
namespace Papers.arxiv_2407_12733

open CurvatureFlow Filter Function Matrix Set Topology TauCeti
open scoped ContDiff Gradient MatrixOrder RealInnerProductSpace

/-! ### Pointwise algebraic spectral inequality -/
section AlgebraicJacobi

/-- Pointwise algebraic Jacobi inequality for $n > 0$, $\lambda_i \ge 0$,
$G_i = (1 + \lambda_i^2)^{-1}$, and any 3-tensor $T_{ijk}$. -/
theorem lagrangian_jacobi_algebraic_inequality {n : ℕ} (hn : 0 < n)
    (lam : Fin n → ℝ) (hlam : ∀ i : Fin n, 0 ≤ lam i) (T : Fin n → Fin n → Fin n → ℝ) :
    let G : Fin n → ℝ := fun i ↦ (1 + (lam i) ^ 2)⁻¹
    (1 / (n : ℝ)) * ∑ i : Fin n, G i * (∑ k : Fin n, G k * lam k * T i k k) ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        G i * G j * G k * (1 + lam j * lam k) * (T i j k) ^ 2 := by
  intro G; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hG_pos : ∀ i : Fin n, 0 < G i := fun i ↦ inv_pos.mpr (by positivity)
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcs : (∑ k : Fin n, G k * lam k * T i k k) ^ 2 ≤
      (n : ℝ) * ∑ k : Fin n, (G k * lam k * T i k k) ^ 2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (Fin n))) (f := fun k ↦ G k * lam k * T i k k)
  calc (1 / (n : ℝ)) * (G i * (∑ k : Fin n, G k * lam k * T i k k) ^ 2)
      ≤ (1 / (n : ℝ)) * (G i * ((n : ℝ) * ∑ k : Fin n, (G k * lam k * T i k k) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (hG_pos i).le) (by positivity)
    _ = ∑ k : Fin n, G i * G k * G k * (lam k * lam k) * (T i k k) ^ 2 := by
        rw [show (1 / (n : ℝ)) * (G i * ((n : ℝ) * ∑ k : Fin n, (G k * lam k * T i k k) ^ 2)) =
            G i * ∑ k : Fin n, (G k * lam k * T i k k) ^ 2 by field_simp [hn_pos.ne'],
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ ∑ k : Fin n, ∑ j : Fin n, G i * G j * G k * (1 + lam j * lam k) * (T i j k) ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hdiag : G i * G k * G k * (lam k * lam k) * (T i k k) ^ 2 ≤
            G i * G k * G k * (1 + lam k * lam k) * (T i k k) ^ 2 := by
          have := (hG_pos i).le; have := (hG_pos k).le
          linarith [show 0 ≤ G i * G k * G k * (T i k k) ^ 2 by positivity]
        exact hdiag.trans (Finset.single_le_sum (f := fun j ↦
          G i * G j * G k * (1 + lam j * lam k) * (T i j k) ^ 2) (fun j _ ↦ by
            have := (hG_pos i).le; have := (hG_pos j).le; have := (hG_pos k).le
            have := hlam j; have := hlam k; positivity) (Finset.mem_univ k))
    _ = ∑ j : Fin n, ∑ k : Fin n, G i * G j * G k * (1 + lam j * lam k) * (T i j k) ^ 2 :=
        Finset.sum_comm
private lemma jacobi_diagonal_algebra {n : ℕ} (hn : 0 < n) {b0 : ℝ} (hb0 : 0 < b0)
    (lam : Fin n → ℝ) (hlam : ∀ i, 0 ≤ lam i) (T : Fin n → Fin n → Fin n → ℝ)
    (hT12 : ∀ i j k, T i j k = T j i k) (hT23 : ∀ i j k, T i j k = T i k j)
    (ut : Fin n → ℝ) (u4 : Fin n → Fin n → ℝ)
    (hLukk : ∀ k, ut k - ∑ i, (1 + (lam i) ^ 2)⁻¹ * u4 i k =
      -∑ i, ∑ j, (1 + (lam i) ^ 2)⁻¹ * (1 + (lam j) ^ 2)⁻¹ * (lam i + lam j) * (T i j k) ^ 2) :
    let G : Fin n → ℝ := fun i ↦ (1 + (lam i) ^ 2)⁻¹
    let gb : Fin n → ℝ := fun i ↦ (b0 / (n : ℝ)) * ∑ k : Fin n, G k * lam k * T i k k
    let diib : Fin n → ℝ := fun i ↦ (b0 / (2 * (n : ℝ))) *
      ((∑ k : Fin n, G k * (2 * lam k * u4 i k + 2 * ∑ m : Fin n, (T i m k) ^ 2)) -
        ∑ k : Fin n, ∑ l : Fin n, G k * G l * (lam k + lam l) ^ 2 * (T i k l) ^ 2) + (gb i) ^ 2 / b0
    (b0 / (n : ℝ)) * (∑ k : Fin n, G k * lam k * ut k) - (∑ i : Fin n, G i * diib i) +
      2 * (∑ i : Fin n, G i * (gb i) ^ 2) / b0 ≤ 0 := by
  intro G gb diib; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hG_mul : ∀ j : Fin n, G j * (1 + (lam j) ^ 2) = 1 := fun j ↦ inv_mul_cancel₀ (by positivity)
  let S_ik := ∑ i, ∑ j, ∑ k, G i * G j * G k * (lam j * lam k) * (T i j k) ^ 2
  let S_j2 := ∑ i, ∑ j, ∑ k, G i * G j * G k * (lam j) ^ 2 * (T i j k) ^ 2
  let S_1 := ∑ i, ∑ j, ∑ k, G i * G j * G k * (T i j k) ^ 2
  let S_g := ∑ i, G i * (∑ k, G k * lam k * T i k k) ^ 2
  have hsym_ik : (∑ i, ∑ j, ∑ k, G i * G j * G k * (lam i * lam k) * (T i j k) ^ 2) = S_ik := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by rw [hT12 j i k]; ring
  have hsym_k2 : (∑ i, ∑ j, ∑ k, G i * G j * G k * (lam k) ^ 2 * (T i j k) ^ 2) = S_j2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hT23 i k j]; ring
  have hLukk_sum :
      (∑ k, 2 * G k * lam k * ut k) = (∑ k, 2 * G k * lam k * ∑ i, G i * u4 i k) - 4 * S_ik := by
    have h1 : (∑ k, (2 * G k * lam k * ut k - 2 * G k * lam k * ∑ i, G i * u4 i k)) =
        (-2) * ∑ i, ∑ j, ∑ k, G i * G j * G k * (lam i + lam j) * lam k * (T i j k) ^ 2 := by
      have hstep : (∑ k, (2 * G k * lam k * ut k - 2 * G k * lam k * ∑ i, G i * u4 i k)) =
          ∑ k, ∑ i, ∑ j, (-2) * (G i * G j * G k * (lam i + lam j) * lam k * (T i j k) ^ 2) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← mul_sub]; dsimp only [G]
        rw [hLukk k, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hstep]; simp_rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have h2 : (∑ i, ∑ j, ∑ k, G i * G j * G k * (lam i + lam j) * lam k * (T i j k) ^ 2) =
        2 * S_ik := by
      simp_rw [show ∀ i j k : Fin n, G i * G j * G k * (lam i + lam j) * lam k * (T i j k) ^ 2 =
          G i * G j * G k * (lam i * lam k) * (T i j k) ^ 2 +
          G i * G j * G k * (lam j * lam k) * (T i j k) ^ 2 from fun _ _ _ ↦ by ring,
        Finset.sum_add_distrib, hsym_ik]; dsimp only [S_ik]; ring
    rw [Finset.sum_sub_distrib, h2] at h1; linarith
  have hmid : (∑ i, ∑ j, ∑ k, G i * G k * (T i j k) ^ 2) = S_1 + S_j2 := by
    simp_rw [show ∀ i j k : Fin n, G i * G k * (T i j k) ^ 2 =
        G i * G j * G k * (T i j k) ^ 2 + G i * G j * G k * (lam j) ^ 2 * (T i j k) ^ 2 from
      fun i j k ↦ by linear_combination G i * G k * (T i j k) ^ 2 * (hG_mul j).symm,
      Finset.sum_add_distrib]; rfl
  have hsq : (∑ i, ∑ j, ∑ k, G i * G j * G k * (lam j + lam k) ^ 2 * (T i j k) ^ 2) =
      2 * S_j2 + 2 * S_ik := by
    simp_rw [show ∀ i j k : Fin n, G i * G j * G k * (lam j + lam k) ^ 2 * (T i j k) ^ 2 =
        G i * G j * G k * (lam j) ^ 2 * (T i j k) ^ 2 +
        2 * (G i * G j * G k * (lam j * lam k) * (T i j k) ^ 2) +
        G i * G j * G k * (lam k) ^ 2 * (T i j k) ^ 2 from fun _ _ _ ↦ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, hsym_k2]; dsimp only [S_j2, S_ik]; ring
  have hdiib_sum : (∑ i, G i * diib i) = (b0 / (2 * (n : ℝ))) *
      ((∑ k, 2 * G k * lam k * ∑ i, G i * u4 i k) + 2 * (S_1 + S_j2) - (2 * S_j2 + 2 * S_ik)) +
      (∑ i, G i * (gb i) ^ 2) / b0 := by
    have h1 : (∑ i, G i * ∑ k, G k * (2 * lam k * u4 i k)) =
        ∑ k, 2 * G k * lam k * ∑ i, G i * u4 i k := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : (∑ i, G i * ∑ k, G k * (2 * ∑ m, (T i m k) ^ 2)) = 2 * (S_1 + S_j2) := by
      rw [← hmid, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have h3 : (∑ i, G i * ∑ k, ∑ l, G k * G l * (lam k + lam l) ^ 2 * (T i k l) ^ 2) =
        2 * S_j2 + 2 * S_ik := by
      rw [← hsq]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← h1, ← h2, ← h3, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only [diib]; simp_rw [mul_add, Finset.sum_add_distrib]; ring
  have hgb_sq : (∑ i, G i * (gb i) ^ 2) = (b0 ^ 2 / (n : ℝ) ^ 2) * S_g := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [gb]; ring
  have hut_rw : (b0 / (n : ℝ)) * (∑ k, G k * lam k * ut k) =
      (b0 / (2 * (n : ℝ))) * ∑ k, 2 * G k * lam k * ut k := by
    rw [show (∑ k, 2 * G k * lam k * ut k) = 2 * ∑ k, G k * lam k * ut k by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; field_simp [hn_pos.ne']
  have hlhs : (b0 / (n : ℝ)) * (∑ k, G k * lam k * ut k) - (∑ i, G i * diib i) +
      2 * (∑ i, G i * (gb i) ^ 2) / b0 = (b0 / (n : ℝ)) * ((1 / (n : ℝ)) * S_g - (S_1 + S_ik)) := by
    rw [hut_rw, hdiib_sum, hLukk_sum, hgb_sq]; field_simp [hn_pos.ne', hb0.ne']; ring
  have hS1ik : S_1 + S_ik =
      ∑ i, ∑ j, ∑ k, G i * G j * G k * (1 + lam j * lam k) * (T i j k) ^ 2 := by
    simp_rw [show ∀ i j k : Fin n, G i * G j * G k * (1 + lam j * lam k) * (T i j k) ^ 2 =
        G i * G j * G k * (T i j k) ^ 2 + G i * G j * G k * (lam j * lam k) * (T i j k) ^ 2 from
      fun _ _ _ ↦ by ring, Finset.sum_add_distrib]; rfl
  rw [hlhs, hS1ik]
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hb0.le hn_pos.le)
    (sub_nonpos.mpr (lagrangian_jacobi_algebraic_inequality hn lam hlam T))
end AlgebraicJacobi

section DetRpowHelpers
open scoped Matrix.Norms.Operator
variable {n : ℕ}
local notation "Mat[" n "]" => Matrix (Fin n) (Fin n) ℝ
private lemma hasDerivAt_matrix_of_entries {A : ℝ → Mat[n]} {V : Mat[n]} {t₀ : ℝ}
    (hA : ∀ i j : Fin n, HasDerivAt (fun s ↦ A s i j) (V i j) t₀) : HasDerivAt A V t₀ := by
  let L : (Fin n → Fin n → ℝ) →L[ℝ] Mat[n] := ⟨(Matrix.ofLinearEquiv ℝ).toLinearMap, by
    simpa using (continuous_id : Continuous fun M : Fin n → Fin n → ℝ ↦ M).matrixOf⟩
  exact L.hasFDerivAt.comp_hasDerivAt t₀
    (hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hA i j)
private lemma hasDerivAt_matrix_inv {A : ℝ → Mat[n]} {V : Mat[n]} {t₀ : ℝ}
    (hA : ∀ i j : Fin n, HasDerivAt (fun s ↦ A s i j) (V i j) t₀) (hne : (A t₀).det ≠ 0) :
    HasDerivAt (fun s ↦ (A s)⁻¹) (-(A t₀)⁻¹ * V * (A t₀)⁻¹) t₀ := by
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ)
    (Matrix.nonsingInvUnit (A t₀) hne.isUnit)).comp_hasDerivAt t₀ (hasDerivAt_matrix_of_entries hA)
  rw [show (fun s ↦ (A s)⁻¹) = Ring.inverse ∘ A from
    funext fun s ↦ Matrix.nonsing_inv_eq_ringInverse (A s)]
  exact h.congr_deriv (by simp [ContinuousLinearMap.mulLeftRight_apply, neg_mul]; rfl)
private lemma hasDerivAt_trace_inv_mul_entries {A B : ℝ → Mat[n]} {A' B' : Mat[n]} {t₀ : ℝ}
    (hA : ∀ i j : Fin n, HasDerivAt (fun s ↦ A s i j) (A' i j) t₀) (hne : (A t₀).det ≠ 0)
    (hB : ∀ i j : Fin n, HasDerivAt (fun s ↦ B s i j) (B' i j) t₀) :
    HasDerivAt (fun s ↦ ((A s)⁻¹ * B s).trace)
      (((-(A t₀)⁻¹ * A' * (A t₀)⁻¹) * B t₀ + (A t₀)⁻¹ * B').trace) t₀ :=
  ((hasDerivAt_matrix_inv hA hne).mul (hasDerivAt_matrix_of_entries hB)).matrix_trace
private lemma hasDerivAt_trace_mul_inv_entries {A B : ℝ → Mat[n]} {A' B' : Mat[n]} {t₀ : ℝ}
    (hB : ∀ i j : Fin n, HasDerivAt (fun s ↦ B s i j) (B' i j) t₀)
    (hA : ∀ i j : Fin n, HasDerivAt (fun s ↦ A s i j) (A' i j) t₀) (hne : (A t₀).det ≠ 0) :
    HasDerivAt (fun s ↦ (B s * (A s)⁻¹).trace)
      ((B' * (A t₀)⁻¹ + B t₀ * (-(A t₀)⁻¹ * A' * (A t₀)⁻¹)).trace) t₀ :=
  ((hasDerivAt_matrix_of_entries hB).mul (hasDerivAt_matrix_inv hA hne)).matrix_trace
private lemma hasDerivAt_abs_det_rpow_entries {A : ℝ → Mat[n]} {V : Mat[n]} {r t₀ : ℝ}
    (hA : ∀ i j : Fin n, HasDerivAt (fun s ↦ A s i j) (V i j) t₀) (hne : (A t₀).det ≠ 0) :
    HasDerivAt (fun s ↦ |(A s).det| ^ r) (r * (V * (A t₀)⁻¹).trace * |(A t₀).det| ^ r) t₀ :=
  Matrix.hasDerivAt_abs_det_rpow (hasDerivAt_matrix_of_entries hA) hne
private lemma hasDerivAt_deriv_abs_det_rpow_entries {A V : ℝ → Mat[n]} {r t₀ h' : ℝ}
    (hA : ∀ᶠ s in 𝓝 t₀, ∀ i j : Fin n, HasDerivAt (fun τ ↦ A τ i j) (V s i j) s)
    (hne : (A t₀).det ≠ 0) (hh : HasDerivAt (fun s ↦ (V s * (A s)⁻¹).trace) h' t₀) :
    HasDerivAt (deriv (fun s ↦ |(A s).det| ^ r))
      ((r * h' + (r * (V t₀ * (A t₀)⁻¹).trace) ^ 2) * |(A t₀).det| ^ r) t₀ :=
  Matrix.hasDerivAt_deriv_abs_det_rpow (hA.mono fun _ ↦ hasDerivAt_matrix_of_entries) hne hh
end DetRpowHelpers

/-! ### Diagonal reduction and proof of the parabolic Jacobi inequality -/
section JacobiProof
variable {n : ℕ}
local notation "Euc[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "Mat[" n "]" => Matrix (Fin n) (Fin n) ℝ
local notation "dt" => timeFDeriv
local notation "dx" => coordFDeriv
private lemma cd_dt {f : ℝ × Euc[n] → ℝ} {p : ℝ × Euc[n]} (hf : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (dt f) p := contDiffAt_timeFDeriv hf (by simp)
private lemma cd_dx {f : ℝ × Euc[n] → ℝ} {p : ℝ × Euc[n]} (hf : ContDiffAt ℝ ∞ f p) (k : Fin n) :
    ContDiffAt ℝ ∞ (dx k f) p := contDiffAt_coordFDeriv hf (by simp) k
private lemma hasDerivAt_axis_at {f : ℝ × Euc[n] → ℝ} {t s : ℝ} {i : Fin n}
    (hf : DifferentiableAt ℝ f (t, s • EuclideanSpace.single i (1 : ℝ))) :
    HasDerivAt (fun τ : ℝ ↦ f (t, τ • EuclideanSpace.single i (1 : ℝ)))
      (dx i f (t, s • EuclideanSpace.single i (1 : ℝ))) s := by
  have h1 := (hasDerivAt_id s).smul_const (EuclideanSpace.single i (1 : ℝ)); rw [one_smul] at h1
  rw [coordFDeriv_def]; exact hf.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s t).prodMk h1)
private lemma hasDerivAt_axis_zero {f : ℝ × Euc[n] → ℝ} {t : ℝ} (i : Fin n)
    (hf : DifferentiableAt ℝ f (t, 0)) :
    HasDerivAt (fun τ : ℝ ↦ f (t, τ • EuclideanSpace.single i (1 : ℝ))) (dx i f (t, 0)) 0 := by
  have h := hasDerivAt_axis_at (f := f) (t := t) (s := 0) (i := i)
    (by simpa only [zero_smul] using hf); rwa [zero_smul] at h
private lemma sum_mul_ite_eq {a c : Fin n → ℝ} (l : Fin n) :
    (∑ m : Fin n, a m * (if m = l then c m else 0)) = a l * c l := by
  rw [Finset.sum_eq_single l] <;> simp +contextual
private lemma sum_ite_mul_eq {a c : Fin n → ℝ} (k : Fin n) :
    (∑ m : Fin n, (if m = k then c m else 0) * a m) = c k * a k := by
  rw [Finset.sum_eq_single k] <;> simp +contextual
private lemma trace_neg_diag_mul_diag_mul (G : Fin n → ℝ) (M N : Mat[n]) :
    ((-(Matrix.diagonal G) * M * Matrix.diagonal G) * N).trace =
      -∑ i : Fin n, ∑ j : Fin n, G i * G j * M i j * N j i := by
  simp only [Matrix.trace, Matrix.diag_apply, neg_mul, Matrix.neg_apply, Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
private lemma deriv_deriv_axis_eq_spatialHessianMatrix {φ : ℝ → Euc[n] → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 (φ t) 0) (i : Fin n) :
    deriv (deriv (fun s : ℝ ↦ φ t (s • EuclideanSpace.single i (1 : ℝ)))) 0 =
      TauCeti.PDE.spatialHessianMatrix φ t 0 i i := by
  let e_i := EuclideanSpace.single i (1 : ℝ)
  have hline : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ τ • e_i) e_i s := fun s ↦ by
    have h := (hasDerivAt_id s).smul_const e_i; rwa [one_smul] at h
  have hcont : ContinuousAt (fun s : ℝ ↦ s • e_i) 0 :=
    (continuous_id.smul continuous_const).continuousAt
  have hev_d : deriv (fun s : ℝ ↦ φ t (s • e_i)) =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ fderiv ℝ (φ t) (s • e_i) e_i := by
    filter_upwards [hcont.eventually
      (by simpa only [zero_smul] using hφ.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞))] with s hs
    exact ((hs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (hline s)).deriv
  have hfd2 := (hφ.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hcomp : HasDerivAt (fun s : ℝ ↦ fderiv ℝ (φ t) (s • e_i) e_i)
      (fderiv ℝ (fderiv ℝ (φ t)) 0 e_i e_i) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ e_i).hasFDerivAt.comp (0 : Euc[n])
      hfd2.hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) (hline 0) (zero_smul ℝ e_i).symm
  rw [hev_d.deriv_eq, hcomp.deriv, TauCeti.PDE.spatialHessianMatrix_apply]
private def metricAxisDeriv (u : ℝ → Euc[n] → ℝ) (i : Fin n) (q : ℝ × Euc[n]) : Mat[n] :=
  Matrix.of fun k l ↦ ∑ m : Fin n,
    (dx i (dx m (dx k (Function.uncurry u))) q * dx m (dx l (Function.uncurry u)) q +
      dx m (dx k (Function.uncurry u)) q * dx i (dx m (dx l (Function.uncurry u))) q)

private lemma diagonal_first_order_identities (hn : 0 < n) {u : ℝ → Euc[n] → ℝ} {t : ℝ}
    {lam : Fin n → ℝ} (hu_sm : ContDiffAt ℝ ∞ (Function.uncurry u) (t, 0))
    (hdiag : TauCeti.PDE.spatialHessianMatrix u t 0 = Matrix.diagonal lam) :
    let f := Function.uncurry u; let G : Fin n → ℝ := fun i ↦ (1 + (lam i) ^ 2)⁻¹
    (graphicalLagrangianMetric (TauCeti.PDE.spatialHessianMatrix u t 0))⁻¹ = Matrix.diagonal G ∧
    (∀ i k l, metricAxisDeriv u i (t, 0) k l = (lam k + lam l) * dx i (dx k (dx l f)) (t, 0)) ∧
    (∀ i : Fin n, ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), ∀ k l : Fin n, HasDerivAt (fun τ ↦
        graphicalLagrangianMetric (TauCeti.PDE.spatialHessianMatrix u t
          (τ • EuclideanSpace.single i 1)) k l)
      (metricAxisDeriv u i (t, s • EuclideanSpace.single i 1) k l) s) ∧
    deriv (fun s ↦ lagrangianPotentialVolumeRoot u s 0) t =
      (lagrangianPotentialVolumeRoot u t 0 / (n : ℝ)) *
        ∑ k : Fin n, G k * lam k * dt (dx k (dx k f)) (t, 0) ∧
    (∀ i : Fin n, gradient (lagrangianPotentialVolumeRoot u t) 0 i =
      (lagrangianPotentialVolumeRoot u t 0 / (n : ℝ)) *
        ∑ k : Fin n, G k * lam k * dx i (dx k (dx k f)) (t, 0)) := by
  intro f G; let e : Fin n → Euc[n] := fun i ↦ EuclideanSpace.single i 1
  let g : ℝ × Euc[n] → Mat[n] := fun q ↦
    graphicalLagrangianMetric (TauCeti.PDE.spatialHessianMatrix u q.1 q.2)
  let r : ℝ := 1 / (2 * (n : ℝ)); have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hu2 : ContDiffAt ℝ 2 f (t, 0) := hu_sm.of_le (by simp)
  have hu₂_cd : ∀ i j, ContDiffAt ℝ ∞ (dx i (dx j f)) (t, 0) := fun i j ↦ cd_dx (cd_dx hu_sm j) i
  have hu₂_0 : ∀ i j, dx i (dx j (Function.uncurry u)) (t, 0) = if i = j then lam i else 0 :=
    fun i j ↦ by rw [← spatialHessianMatrix_eq_coordFDeriv hu2 i j, hdiag, Matrix.diagonal_apply]
  have hg0 : g (t, 0) = Matrix.diagonal (fun i ↦ 1 + (lam i) ^ 2) := by
    ext k l; simp only [g, hdiag, graphicalLagrangianMetric_apply, Matrix.diagonal_apply]
    by_cases hkl : k = l
    · subst hkl; simp only [↓reduceIte, Matrix.one_apply_eq, sq]; rw [sum_mul_ite_eq]; simp
    · simp only [hkl, ↓reduceIte, Matrix.one_apply_ne hkl, zero_add]
      exact Finset.sum_eq_zero fun m _ ↦ by by_cases hmk : m = k <;> simp [hmk, hkl]
  have hg0_inv : (g (t, 0))⁻¹ = Matrix.diagonal G := by
    rw [hg0]; exact Matrix.inv_eq_right_inv (by rw [Matrix.diagonal_mul_diagonal,
      show (fun i ↦ (1 + (lam i) ^ 2) * G i) = fun _ ↦ (1 : ℝ) by
        ext i; exact mul_inv_cancel₀ (by positivity), Matrix.diagonal_one])
  have hg_ev : ∀ᶠ q in 𝓝 (t, 0), ∀ k l,
      g q k l = (1 : Mat[n]) k l + ∑ m : Fin n, dx m (dx k f) q * dx m (dx l f) q := by
    filter_upwards [hu2.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)] with q hq k l
    simp only [g, graphicalLagrangianMetric_apply]; congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [spatialHessianMatrix_eq_coordFDeriv hq m k, spatialHessianMatrix_eq_coordFDeriv hq m l]
  have hVg_0 : ∀ i k l, metricAxisDeriv u i (t, 0) k l =
      (lam k + lam l) * dx i (dx k (dx l f)) (t, 0) := fun i k l ↦ by
    simp only [metricAxisDeriv, Matrix.of_apply, Finset.sum_add_distrib]; simp_rw [hu₂_0]
    rw [sum_mul_ite_eq l, sum_ite_mul_eq k, coordFDeriv_sym23 hu2 i l k]; dsimp only [f]; ring
  have hgi_deriv : ∀ i : Fin n, ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), ∀ k l : Fin n,
      HasDerivAt (fun τ ↦ g (t, τ • e i) k l) (metricAxisDeriv u i (t, s • e i) k l) s := fun i ↦ by
    have hcont : ContinuousAt (fun s : ℝ ↦ (t, s • e i)) 0 :=
      continuousAt_const.prodMk (continuous_id.smul continuous_const).continuousAt
    have hdiff_all : ∀ᶠ q in 𝓝 (t, 0), ∀ m k : Fin n, DifferentiableAt ℝ (dx m (dx k f)) q := by
      rw [Filter.eventually_all]; intro m; rw [Filter.eventually_all]; intro k
      filter_upwards [((hu₂_cd m k).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually
        (by decide)] with q hq; exact hq.differentiableAt one_ne_zero
    filter_upwards [hcont.eventually
      (by simpa only [zero_smul] using (hg_ev.and hdiff_all).eventually_nhds)] with s hs k l
    have hev_s : (fun τ ↦ g (t, τ • e i) k l) =ᶠ[𝓝 s]
        fun τ ↦ (1 : Mat[n]) k l + ∑ m, dx m (dx k f) (t, τ • e i) * dx m (dx l f) (t, τ • e i) :=
      ((continuousAt_const.prodMk (continuous_id.smul continuous_const).continuousAt).eventually
        hs).mono fun _ hτ ↦ hτ.1 k l
    exact ((HasDerivAt.fun_sum fun m _ ↦ (hasDerivAt_axis_at (hs.self_of_nhds.2 m k)).mul
      (hasDerivAt_axis_at (hs.self_of_nhds.2 m l))).const_add _).congr_of_eventuallyEq hev_s
  let g_t : Mat[n] := Matrix.of fun k l ↦ (lam k + lam l) * dt (dx k (dx l f)) (t, 0)
  have hgt_deriv : ∀ k l : Fin n, HasDerivAt (fun s ↦ g (s, 0) k l) (g_t k l) t := fun k l ↦ by
    have hev : (fun s ↦ g (s, 0) k l) =ᶠ[𝓝 t]
        fun s ↦ (1 : Mat[n]) k l + ∑ m, dx m (dx k f) (s, 0) * dx m (dx l f) (s, 0) :=
      ((continuousAt_id.prodMk continuousAt_const).eventually hg_ev).mono fun _ hs ↦ hs k l
    refine (((HasDerivAt.fun_sum fun m _ ↦
      (hasDerivAt_timeFDeriv ((hu₂_cd m k).differentiableAt (by simp))).mul
        (hasDerivAt_timeFDeriv ((hu₂_cd m l).differentiableAt (by simp)))).const_add
        _).congr_of_eventuallyEq hev).congr_deriv ?_
    have hcomm_ut : dt (dx l (dx k f)) (t, 0) = dt (dx k (dx l f)) (t, 0) :=
      timeFDeriv_congr (by filter_upwards [hu2.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)]
                             with q hq; exact coordFDeriv_comm hq l k)
    dsimp only [g_t, f]; simp only [Finset.sum_add_distrib, Matrix.of_apply]; simp_rw [hu₂_0]
    rw [sum_mul_ite_eq l, sum_ite_mul_eq k, hcomm_ut]; ring
  have hdt_b : deriv (fun s ↦ lagrangianPotentialVolumeRoot u s 0) t =
      (lagrangianPotentialVolumeRoot u t 0 / (n : ℝ)) *
        ∑ k : Fin n, G k * lam k * dt (dx k (dx k f)) (t, 0) := by
    have hd := hasDerivAt_abs_det_rpow_entries (r := r) hgt_deriv
      (det_graphicalLagrangianMetric_pos _).ne'
    have htr : (g_t * (g (t, 0))⁻¹).trace = 2 * ∑ k, G k * lam k * dt (dx k (dx k f)) (t, 0) := by
      rw [hg0_inv, Matrix.trace]; dsimp only [g_t]
      simp only [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [show (fun s ↦ lagrangianPotentialVolumeRoot u s 0) = fun s ↦ |(g (s, 0)).det| ^ r from
        funext fun s ↦ lagrangianPotentialVolumeRoot_eq_abs_det_rpow u s 0,
      hd.deriv, htr, ← lagrangianPotentialVolumeRoot_eq_abs_det_rpow u t 0]
    dsimp only [r]; field_simp [hn_pos.ne']
  have hgrad_b : ∀ i : Fin n, gradient (lagrangianPotentialVolumeRoot u t) 0 i =
      (lagrangianPotentialVolumeRoot u t 0 / (n : ℝ)) *
        ∑ k : Fin n, G k * lam k * dx i (dx k (dx k f)) (t, 0) := fun i ↦ by
    have hcd_b := contDiffAt_lagrangianPotentialVolumeRoot hu_sm
    have hdb_axis : HasDerivAt (fun s : ℝ ↦ lagrangianPotentialVolumeRoot u t (s • e i))
        (gradient (lagrangianPotentialVolumeRoot u t) 0 i) 0 := by
      rw [← fderiv_single_eq_gradient_apply, fderiv_space_eq_coordFDeriv
        (u := lagrangianPotentialVolumeRoot u) (hcd_b.differentiableAt (by simp)) i]
      exact hasDerivAt_axis_zero i (hcd_b.differentiableAt (by simp))
    have hd_rpow := hasDerivAt_abs_det_rpow_entries (r := r)
      (by simpa only [zero_smul] using (hgi_deriv i).self_of_nhds)
      (by simpa only [zero_smul] using (det_graphicalLagrangianMetric_pos _).ne')
    have htr : (metricAxisDeriv u i (t, 0) * (g (t, 0))⁻¹).trace =
        2 * ∑ k : Fin n, G k * lam k * dx i (dx k (dx k f)) (t, 0) := by
      rw [hg0_inv, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_diagonal, hVg_0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [show (fun s : ℝ ↦ lagrangianPotentialVolumeRoot u t (s • e i)) =
        fun s ↦ |(g (t, s • e i)).det| ^ r from
        funext fun s ↦ lagrangianPotentialVolumeRoot_eq_abs_det_rpow u t (s • e i)] at hdb_axis
    have huniq := hdb_axis.unique hd_rpow; simp only [zero_smul] at huniq
    rw [huniq, htr, ← lagrangianPotentialVolumeRoot_eq_abs_det_rpow u t 0]
    dsimp only [r]; field_simp [hn_pos.ne']
  exact ⟨hg0_inv, hVg_0, hgi_deriv, hdt_b, hgrad_b⟩

private lemma diagonal_Lukk_eq {Θ₀ : ℝ} {u : ℝ → Euc[n] → ℝ} {t : ℝ} {lam : Fin n → ℝ}
    (hu_sm : ContDiffAt ℝ ∞ (Function.uncurry u) (t, 0))
    (hu_pde : ∀ᶠ y in 𝓝 (0 : Euc[n]), deriv (fun s ↦ u s y) t =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t y) - Θ₀)
    (hg0_inv : (graphicalLagrangianMetric (TauCeti.PDE.spatialHessianMatrix u t 0))⁻¹ =
      Matrix.diagonal (fun i ↦ (1 + (lam i) ^ 2)⁻¹))
    (hVg_0 : ∀ i k l, metricAxisDeriv u i (t, 0) k l =
      (lam k + lam l) * dx i (dx k (dx l (Function.uncurry u))) (t, 0))
    (hgi_deriv : ∀ i k l : Fin n, HasDerivAt (fun τ : ℝ ↦ graphicalLagrangianMetric
          (TauCeti.PDE.spatialHessianMatrix u t (τ • EuclideanSpace.single i (1 : ℝ))) k l)
        (metricAxisDeriv u i (t, 0) k l) 0) (k : Fin n) :
    let f := Function.uncurry u; let G : Fin n → ℝ := fun i ↦ (1 + (lam i) ^ 2)⁻¹
    dt (dx k (dx k f)) (t, 0) - ∑ i : Fin n, G i * dx i (dx i (dx k (dx k f))) (t, 0) =
      -∑ i : Fin n, ∑ j : Fin n,
        G i * G j * (lam i + lam j) * (dx i (dx j (dx k f)) (t, 0)) ^ 2 := by
  intro f G; let e : Fin n → Euc[n] := fun i ↦ EuclideanSpace.single i 1
  let g : ℝ × Euc[n] → Mat[n] := fun q ↦
    graphicalLagrangianMetric (TauCeti.PDE.spatialHessianMatrix u q.1 q.2)
  let Hk : ℝ × Euc[n] → Mat[n] := fun q ↦ Matrix.of fun i j ↦ dx i (dx j (dx k f)) q
  let Hk' : Mat[n] := Matrix.of fun i j ↦ dx k (dx i (dx j (dx k f))) (t, 0)
  have hu3 : ContDiffAt ℝ 3 f (t, 0) := hu_sm.of_le (by simp)
  have hu2 : ContDiffAt ℝ 2 f (t, 0) := hu_sm.of_le (by simp)
  have hT_sym12 : ∀ i j m, dx i (dx j (dx m f)) (t, 0) = dx j (dx i (dx m f)) (t, 0) :=
    fun i j m ↦ coordFDeriv_comm ((cd_dx hu_sm m).of_le (by simp)) i j
  have hu₄_sym : ∀ i : Fin n,
      dx k (dx i (dx i (dx k f))) (t, 0) = dx i (dx i (dx k (dx k f))) (t, 0) := fun i ↦ by
    rw [coordFDeriv_comm ((cd_dx (cd_dx hu_sm k) i).of_le (by simp)) k i]
    exact coordFDeriv_congr i (by
      filter_upwards [hu3.eventually (by decide : (3 : WithTop ℕ∞) ≠ ∞)] with q hq
      exact coordFDeriv_comm (contDiffAt_coordFDeriv (m := 2) hq (by decide) k) k i)
  have hev_eq21 : ∀ᶠ y : Euc[n] in 𝓝 0, dt (dx k f) (t, y) = ((g (t, y))⁻¹ * Hk (t, y)).trace := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      (hu3.eventually (by decide : (3 : WithTop ℕ∞) ≠ ∞)), hu_pde.eventually_nhds] with y hy hypde
    dsimp only [id_eq] at hy
    have h0 := lagrangianParabolicOp_partialDeriv_eq_zero_c3 hy hypde k
    rw [lagrangianParabolicOp_def, sub_eq_zero] at h0
    let uk : ℝ → Euc[n] → ℝ := fun s z ↦ fderiv ℝ (u s) z (e k)
    have hev_uk : Function.uncurry uk =ᶠ[𝓝 (t, y)] dx k f := by
      filter_upwards [(hy.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).eventually (by decide)]
        with q' hq'; exact fderiv_space_eq_coordFDeriv (hq'.differentiableAt (by decide)) k
    have huk_cd : ContDiffAt ℝ 2 (Function.uncurry uk) (t, y) :=
      (contDiffAt_coordFDeriv (m := 2) hy (by decide) k).congr_of_eventuallyEq hev_uk
    have hHk_eq : TauCeti.PDE.spatialHessianMatrix uk t y = Hk (t, y) := by
      ext i j; rw [spatialHessianMatrix_eq_coordFDeriv (p := (t, y)) huk_cd i j]
      simp only [Hk, Matrix.of_apply]
      exact coordFDeriv_congr i (hev_uk.eventuallyEq_nhds.mono fun _ hq' ↦ coordFDeriv_congr j hq')
    rwa [deriv_time_eq_timeFDeriv (p := (t, y)) (huk_cd.differentiableAt (by decide)),
      timeFDeriv_congr hev_uk, hHk_eq] at h0
  have hlhs_d :
      HasDerivAt (fun s : ℝ ↦ dt (dx k f) (t, s • e k)) (dt (dx k (dx k f)) (t, 0)) 0 := by
    rw [timeFDeriv_coordFDeriv_comm ((cd_dx hu_sm k).of_le (by simp)) k]
    exact hasDerivAt_axis_zero k ((cd_dt (cd_dx hu_sm k)).differentiableAt (by simp))
  have hHk_d : ∀ i j, HasDerivAt (fun s : ℝ ↦ Hk (t, s • e k) i j) (Hk' i j) 0 := fun i j ↦
    hasDerivAt_axis_zero k ((cd_dx (cd_dx (cd_dx hu_sm k) j) i).differentiableAt (by simp))
  have hg0_ne : (g (t, (0 : ℝ) • e k)).det ≠ 0 := by
    simpa only [zero_smul] using (det_graphicalLagrangianMetric_pos _).ne'
  have hrhs_d := hasDerivAt_trace_inv_mul_entries (hgi_deriv k) hg0_ne hHk_d
  have hcont_axis : ContinuousAt (fun s : ℝ ↦ s • e k) 0 :=
    (continuous_id.smul continuous_const).continuousAt
  have hev0 : ∀ᶠ y in 𝓝 ((0 : ℝ) • e k), dt (dx k f) (t, y) = ((g (t, y))⁻¹ * Hk (t, y)).trace := by
    rwa [zero_smul]
  have hev_axis : (fun s : ℝ ↦ ((g (t, s • e k))⁻¹ * Hk (t, s • e k)).trace) =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ dt (dx k f) (t, s • e k) := (hcont_axis.eventually hev0).mono fun _ hs ↦ hs.symm
  have huniq := (hlhs_d.congr_of_eventuallyEq hev_axis).unique hrhs_d
  simp only [zero_smul, Matrix.trace_add] at huniq
  have htr_a : ((-(g (t, 0))⁻¹ * metricAxisDeriv u k (t, 0) * (g (t, 0))⁻¹) * Hk (t, 0)).trace =
      -∑ i : Fin n, ∑ j : Fin n,
        G i * G j * (lam i + lam j) * (dx i (dx j (dx k f)) (t, 0)) ^ 2 := by
    rw [hg0_inv, trace_neg_diag_mul_diag_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hVg_0 k i j]; simp only [Hk, Matrix.of_apply]
    rw [hT_sym12 k i j, coordFDeriv_sym23 hu2 i k j, hT_sym12 j i k]; ring
  have htr_b : ((g (t, 0))⁻¹ * Hk').trace = ∑ i, G i * dx i (dx i (dx k (dx k f))) (t, 0) := by
    rw [hg0_inv, Matrix.trace]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Matrix.diag_apply, Matrix.diagonal_mul, Hk', Matrix.of_apply, hu₄_sym i]; rfl
  rw [htr_a, htr_b] at huniq; linarith

private lemma diagonal_hess_b_eq (hn : 0 < n) {u : ℝ → Euc[n] → ℝ} {t : ℝ} {lam : Fin n → ℝ}
    (hu_sm : ContDiffAt ℝ ∞ (Function.uncurry u) (t, 0))
    (hdiag : TauCeti.PDE.spatialHessianMatrix u t 0 = Matrix.diagonal lam) (i : Fin n) :
    let f := Function.uncurry u; let b := lagrangianPotentialVolumeRoot u
    let G : Fin n → ℝ := fun j ↦ (1 + (lam j) ^ 2)⁻¹
    let T : Fin n → Fin n → Fin n → ℝ := fun a c d ↦ dx a (dx c (dx d f)) (t, 0)
    TauCeti.PDE.spatialHessianMatrix b t 0 i i = (b t 0 / (2 * (n : ℝ))) *
      ((∑ k : Fin n, G k * (2 * lam k * dx i (dx i (dx k (dx k f))) (t, 0) +
          2 * ∑ m : Fin n, (T i m k) ^ 2)) -
        ∑ k : Fin n, ∑ l : Fin n, G k * G l * (lam k + lam l) ^ 2 * (T i k l) ^ 2) +
      (gradient (b t) 0 i) ^ 2 / b t 0 := by
  intro f b G T; let e : Fin n → Euc[n] := fun j ↦ EuclideanSpace.single j 1
  let g : ℝ × Euc[n] → Mat[n] := fun q ↦
    graphicalLagrangianMetric (TauCeti.PDE.spatialHessianMatrix u q.1 q.2)
  let r : ℝ := 1 / (2 * (n : ℝ)); have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hb_pos : 0 < b t 0 := lagrangianPotentialVolumeRoot_pos u t 0
  have hu2 : ContDiffAt ℝ 2 f (t, 0) := hu_sm.of_le (by simp)
  obtain ⟨hg0_inv, hVg_0, hgi_deriv, _, hgrad_b⟩ := diagonal_first_order_identities hn hu_sm hdiag
  have hu₂_cd : ∀ a c, ContDiffAt ℝ ∞ (dx a (dx c f)) (t, 0) := fun a c ↦ cd_dx (cd_dx hu_sm c) a
  have hu₂_0 : ∀ a c, dx a (dx c (Function.uncurry u)) (t, 0) = if a = c then lam a else 0 :=
    fun a c ↦ by rw [← spatialHessianMatrix_eq_coordFDeriv hu2 a c, hdiag, Matrix.diagonal_apply]
  have hu₄_sym34 : ∀ k l,
      dx i (dx i (dx l (dx k f))) (t, 0) = dx i (dx i (dx k (dx l f))) (t, 0) := fun k l ↦
    coordFDeriv_congr i (by filter_upwards [hu2.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)]
                              with q hq; exact coordFDeriv_sym23 hq i l k)
  let gii : Mat[n] := Matrix.of fun k l ↦
    (lam k + lam l) * dx i (dx i (dx k (dx l f))) (t, 0) + 2 * ∑ m : Fin n, T i m k * T i m l
  have hVg_deriv : ∀ k l : Fin n,
      HasDerivAt (fun s : ℝ ↦ metricAxisDeriv u i (t, s • e i) k l) (gii k l) 0 := fun k l ↦ by
    have hsum : HasDerivAt (fun s : ℝ ↦ metricAxisDeriv u i (t, s • e i) k l)
        (∑ m : Fin n, ((dx i (dx i (dx m (dx k f))) (t, 0) * dx m (dx l f) (t, 0) +
            dx i (dx m (dx k f)) (t, 0) * dx i (dx m (dx l f)) (t, 0)) +
          (dx i (dx m (dx k f)) (t, 0) * dx i (dx m (dx l f)) (t, 0) +
            dx m (dx k f) (t, 0) * dx i (dx i (dx m (dx l f))) (t, 0)))) 0 := by
      simp only [metricAxisDeriv, Matrix.of_apply]
      refine HasDerivAt.fun_sum fun m _ ↦ HasDerivAt.add ?_ ?_
      · simpa only [zero_smul] using
          (hasDerivAt_axis_zero i ((cd_dx (hu₂_cd m k) i).differentiableAt (by simp))).fun_mul
            (hasDerivAt_axis_zero i ((hu₂_cd m l).differentiableAt (by simp)))
      · simpa only [zero_smul] using
          (hasDerivAt_axis_zero i ((hu₂_cd m k).differentiableAt (by simp))).fun_mul
            (hasDerivAt_axis_zero i ((cd_dx (hu₂_cd m l) i).differentiableAt (by simp)))
    refine hsum.congr_deriv ?_; dsimp only [f]; simp_rw [hu₂_0, Finset.sum_add_distrib]
    rw [sum_mul_ite_eq l, sum_ite_mul_eq k, hu₄_sym34 k l]
    simp only [gii, Matrix.of_apply, T, f]; ring
  have hcd_b : ContDiffAt ℝ 2 (b t) 0 :=
    ((contDiffAt_lagrangianPotentialVolumeRoot hu_sm).comp (0 : Euc[n])
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  rw [← deriv_deriv_axis_eq_spatialHessianMatrix hcd_b i,
    show (fun s : ℝ ↦ b t (s • e i)) = fun s ↦ |(g (t, s • e i)).det| ^ r from
      funext fun s ↦ lagrangianPotentialVolumeRoot_eq_abs_det_rpow u t (s • e i)]
  have hg0_ne : (g (t, (0 : ℝ) • e i)).det ≠ 0 := by
    simpa only [zero_smul] using (det_graphicalLagrangianMetric_pos _).ne'
  have htr_d := hasDerivAt_trace_mul_inv_entries hVg_deriv (hgi_deriv i).self_of_nhds hg0_ne
  rw [(hasDerivAt_deriv_abs_det_rpow_entries (r := r) (hgi_deriv i) hg0_ne htr_d).deriv]
  simp only [zero_smul]
  have htr1 : (gii * (g (t, 0))⁻¹).trace = ∑ k : Fin n,
      G k * (2 * lam k * dx i (dx i (dx k (dx k f))) (t, 0) + 2 * ∑ m : Fin n, (T i m k) ^ 2) := by
    rw [hg0_inv, Matrix.trace]; exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Matrix.diag_apply, Matrix.mul_diagonal, gii, Matrix.of_apply, sq]; ring
  have htr2 : (metricAxisDeriv u i (t, 0) *
        (-(g (t, 0))⁻¹ * metricAxisDeriv u i (t, 0) * (g (t, 0))⁻¹)).trace =
      -∑ k : Fin n, ∑ l : Fin n, G k * G l * (lam k + lam l) ^ 2 * (T i k l) ^ 2 := by
    rw [Matrix.trace_mul_comm, hg0_inv, trace_neg_diag_mul_diag_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hVg_0 i k l, hVg_0 i l k, coordFDeriv_sym23 hu2 i l k]; dsimp only [T]; ring
  have htr0 : r * (metricAxisDeriv u i (t, 0) * (g (t, 0))⁻¹).trace =
      gradient (b t) 0 i / b t 0 := by
    rw [hg0_inv, Matrix.trace, hgrad_b i]; simp only [Matrix.diag_apply, Matrix.mul_diagonal, hVg_0]
    set S₀ : ℝ := ∑ k : Fin n, G k * lam k * dx i (dx k (dx k f)) (t, 0)
    have hs : (∑ k : Fin n, (lam k + lam k) * dx i (dx k (dx k f)) (t, 0) * G k) = 2 * S₀ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    change r * (∑ k, (lam k + lam k) * dx i (dx k (dx k f)) (t, 0) * G k) =
      (b t 0 / (n : ℝ) * S₀) / b t 0
    rw [hs]; dsimp only [r]; field_simp [hn_pos.ne', hb_pos.ne']
  rw [Matrix.trace_add, htr1, htr2, htr0, ← lagrangianPotentialVolumeRoot_eq_abs_det_rpow u t 0]
  set A₁ : ℝ := ∑ k : Fin n, G k * (2 * lam k * dx i (dx i (dx k (dx k f))) (t, 0) +
    2 * ∑ m : Fin n, (T i m k) ^ 2)
  set A₂ : ℝ := ∑ k : Fin n, ∑ l : Fin n, G k * G l * (lam k + lam l) ^ 2 * (T i k l) ^ 2
  change (r * (A₁ + -A₂) + (gradient (b t) 0 i / b t 0) ^ 2) * b t 0 =
    b t 0 / (2 * (n : ℝ)) * (A₁ - A₂) + (gradient (b t) 0 i) ^ 2 / b t 0
  dsimp only [r]; field_simp [hn_pos.ne', hb_pos.ne']; ring

private lemma lagrangian_jacobi_inequality_diagonal (hn : 0 < n) {Θ₀ : ℝ}
    {u : ℝ → Euc[n] → ℝ} {t : ℝ} {lam : Fin n → ℝ}
    (hu_sm : ContDiffAt ℝ ∞ (Function.uncurry u) (t, 0))
    (hu_pde : ∀ᶠ y in 𝓝 (0 : Euc[n]), deriv (fun s ↦ u s y) t =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t y) - Θ₀)
    (hdiag : TauCeti.PDE.spatialHessianMatrix u t 0 = Matrix.diagonal lam)
    (hlam : ∀ k : Fin n, 0 ≤ lam k) :
    lagrangianParabolicOp u (lagrangianPotentialVolumeRoot u) t 0 +
      2 * lagrangianGradNormSq u (lagrangianPotentialVolumeRoot u) t 0 /
        lagrangianPotentialVolumeRoot u t 0 ≤ 0 := by
  let f := Function.uncurry u; let b := lagrangianPotentialVolumeRoot u
  let G : Fin n → ℝ := fun i ↦ (1 + (lam i) ^ 2)⁻¹
  let T : Fin n → Fin n → Fin n → ℝ := fun i j k ↦ dx i (dx j (dx k f)) (t, 0)
  obtain ⟨hg0_inv, hVg_0, hgi_deriv, hdt_b, hgrad_b⟩ :=
    diagonal_first_order_identities hn hu_sm hdiag
  have htr_b : (∑ i, ∑ j, (graphicalLagrangianMetric
      (TauCeti.PDE.spatialHessianMatrix u t 0))⁻¹ i j *
      TauCeti.PDE.spatialHessianMatrix b t 0 i j) =
      ∑ i, G i * TauCeti.PDE.spatialHessianMatrix b t 0 i i := by
    rw [hg0_inv]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji]) (by simp)]; simp [G]
  have hgradSq_b : lagrangianGradNormSq u b t 0 = ∑ i, G i * (gradient (b t) 0 i) ^ 2 := by
    rw [lagrangianGradNormSq_eq_sum, hg0_inv]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji]) (by simp)]; simp [G]; ring
  have hsum_dii : (∑ i : Fin n, G i * TauCeti.PDE.spatialHessianMatrix b t 0 i i) =
      ∑ i : Fin n, G i * ((b t 0 / (2 * (n : ℝ))) *
        ((∑ k : Fin n, G k * (2 * lam k * dx i (dx i (dx k (dx k f))) (t, 0) +
            2 * ∑ m : Fin n, (T i m k) ^ 2)) -
          ∑ k : Fin n, ∑ l : Fin n, G k * G l * (lam k + lam l) ^ 2 * (T i k l) ^ 2) +
        ((b t 0 / (n : ℝ)) * ∑ k : Fin n, G k * lam k * T i k k) ^ 2 / b t 0) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [diagonal_hess_b_eq hn hu_sm hdiag i, hgrad_b i]
  have hsum_gb : (∑ i : Fin n, G i * (gradient (b t) 0 i) ^ 2) =
      ∑ i : Fin n, G i * ((b t 0 / (n : ℝ)) * ∑ k : Fin n, G k * lam k * T i k k) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hgrad_b i]
  rw [lagrangianParabolicOp_eq_sub_sum, htr_b, hdt_b, hgradSq_b, hsum_dii, hsum_gb]
  exact jacobi_diagonal_algebra hn (lagrangianPotentialVolumeRoot_pos u t 0) lam hlam T
    (fun i j k ↦ coordFDeriv_comm ((cd_dx hu_sm k).of_le (by simp)) i j)
    (fun i j k ↦ coordFDeriv_sym23 (hu_sm.of_le (by simp)) i j k)
    (fun k ↦ dt (dx k (dx k f)) (t, 0)) (fun i k ↦ dx i (dx i (dx k (dx k f))) (t, 0))
    (fun k ↦ diagonal_Lukk_eq hu_sm hu_pde hg0_inv hVg_0 (fun i ↦ by
      simpa only [zero_smul] using (hgi_deriv i).self_of_nhds) k)

/-- Parabolic Jacobi inequality for the graphical volume root: for $n > 0$ and any function $u$
smooth at `(t, x)` satisfying $\partial_t u(t, y) = \Theta(D^2_x u(t, y)) - \Theta_0$ near $x$ at
time $t$ with $D^2_x u(t, x) \ge 0$, $L_u b(t, x) + 2 \lvert \nabla_g b \rvert^2 / b \le 0$. -/
theorem lagrangian_jacobi_inequality (hn : 0 < n) {Θ₀ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu_sm : ContDiffAt ℝ ∞ (Function.uncurry u) (t, x))
    (hu_pde : ∀ᶠ y in 𝓝 x, deriv (fun s ↦ u s y) t =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t y) - Θ₀)
    (hpsd : (TauCeti.PDE.spatialHessianMatrix u t x).PosSemidef) :
    lagrangianParabolicOp u (lagrangianPotentialVolumeRoot u) t x +
      2 * lagrangianGradNormSq u (lagrangianPotentialVolumeRoot u) t x /
        lagrangianPotentialVolumeRoot u t x ≤ 0 := by
  let S := TauCeti.PDE.spatialHessianMatrix u t x; have hS : S.IsHermitian := hpsd.isHermitian
  let U : Mat[n] := hS.eigenvectorUnitary
  have hUU : U * Uᵀ = 1 := Unitary.coe_mul_star_self hS.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := Unitary.coe_star_mul_self hS.eigenvectorUnitary
  have hS_spec : S = U * Matrix.diagonal hS.eigenvalues * Uᵀ := by
    have hs := hS.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hs
    have hstar : star U = Uᵀ := rfl
    simpa only [U, hstar, RCLike.ofReal_real_eq_id, Function.id_comp] using hs
  let Q := orthoCoordCLM U; let v : ℝ → Euc[n] → ℝ := fun s y ↦ u s (x + Q y)
  let b_rot : ℝ → Euc[n] → ℝ := fun s y ↦ lagrangianPotentialVolumeRoot u s (x + Q y)
  let φ : ℝ × Euc[n] → ℝ × Euc[n] := fun p ↦ (p.1, x + Q p.2)
  have hmap_cd : ContDiff ℝ ∞ φ :=
    contDiff_fst.prodMk (contDiff_const.add (Q.contDiff.comp contDiff_snd))
  have hQ0 : x + Q 0 = x := by simp [Q, map_zero]
  have hφ0 : φ (t, (0 : Euc[n])) = (t, x) := by simp [φ]
  have hv_sm : ContDiffAt ℝ ∞ (Function.uncurry v) (t, (0 : Euc[n])) :=
    (hφ0.symm ▸ hu_sm : ContDiffAt ℝ ∞ (Function.uncurry u) (φ (t, (0 : Euc[n])))).comp
      (t, (0 : Euc[n])) (hmap_cd.contDiffAt (x := (t, (0 : Euc[n]))))
  have hv_hess_ev : ∀ᶠ p : ℝ × Euc[n] in 𝓝 (t, (0 : Euc[n])),
      TauCeti.PDE.spatialHessianMatrix v p.1 p.2 =
        Uᵀ * TauCeti.PDE.spatialHessianMatrix u p.1 (x + Q p.2) * U := by
    have hu2 : ContDiffAt ℝ 2 (Function.uncurry u) (t, x) := hu_sm.of_le (by simp)
    filter_upwards [(hmap_cd.continuous.continuousAt (x := (t, (0 : Euc[n])))).eventually
      (hφ0.symm ▸ hu2.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞))] with p hp
    exact spatialHessianMatrix_comp_orthoCoordCLM U x p.1 p.2
      (hp.comp (x + Q p.2) (contDiffAt_const.prodMk contDiffAt_id))
  have hv_hess_0 : TauCeti.PDE.spatialHessianMatrix v t 0 = Uᵀ * S * U := by
    simpa only [S, hQ0] using hv_hess_ev.self_of_nhds
  have hv_diag : TauCeti.PDE.spatialHessianMatrix v t 0 = Matrix.diagonal hS.eigenvalues := by
    calc TauCeti.PDE.spatialHessianMatrix v t 0
        = Uᵀ * (U * Matrix.diagonal hS.eigenvalues * Uᵀ) * U := by
          rw [hv_hess_0, congrArg (fun M ↦ Uᵀ * M * U) hS_spec]
      _ = (Uᵀ * U) * Matrix.diagonal hS.eigenvalues * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hS.eigenvalues := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  have hv_pde : ∀ᶠ y : Euc[n] in 𝓝 (0 : Euc[n]), deriv (fun s ↦ v s y) t =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix v t y) - Θ₀ := by
    have hev_p : ∀ᶠ y : Euc[n] in 𝓝 (0 : Euc[n]), deriv (fun s ↦ u s (x + Q y)) t =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t (x + Q y)) - Θ₀ :=
      (continuousAt_const.add Q.continuous.continuousAt).eventually (hQ0.symm ▸ hu_pde)
    filter_upwards [hev_p, (continuousAt_const.prodMk continuousAt_id).eventually hv_hess_ev]
      with y hy hhess
    dsimp only [id_eq] at hhess; change deriv (fun s ↦ u s (x + Q y)) t = _
    rw [hy, hhess, lagrangianHessianAngle_conj_orthogonal hUU]
  have hjac_v :=
    lagrangian_jacobi_inequality_diagonal hn hv_sm hv_pde hv_diag hpsd.eigenvalues_nonneg
  have hbv_eq : ∀ᶠ p : ℝ × Euc[n] in 𝓝 (t, (0 : Euc[n])),
      lagrangianPotentialVolumeRoot v p.1 p.2 = b_rot p.1 p.2 := by
    filter_upwards [hv_hess_ev] with p hp
    rw [lagrangianPotentialVolumeRoot_def, hp, lagrangianVolumeRoot_conj_orthogonal hUU]
    exact (lagrangianPotentialVolumeRoot_def u p.1 (x + Q p.2)).symm
  have hbv0 : lagrangianPotentialVolumeRoot v t 0 = lagrangianPotentialVolumeRoot u t x := by
    simpa only [b_rot, hQ0] using hbv_eq.self_of_nhds
  have hu_x2 : ContDiffAt ℝ 2 (u t) x :=
    (hu_sm.comp x (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  have hbu_x2 : ContDiffAt ℝ 2 (lagrangianPotentialVolumeRoot u t) x :=
    ((contDiffAt_lagrangianPotentialVolumeRoot hu_sm).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  have hev_y : lagrangianPotentialVolumeRoot v t =ᶠ[𝓝 (0 : Euc[n])] b_rot t :=
    (continuousAt_const.prodMk continuousAt_id).eventually hbv_eq
  have hL_eq : lagrangianParabolicOp v (lagrangianPotentialVolumeRoot v) t 0 =
      lagrangianParabolicOp u (lagrangianPotentialVolumeRoot u) t x := by
    have hdt_eq : deriv (fun s ↦ lagrangianPotentialVolumeRoot v s 0) t =
        deriv (fun s ↦ b_rot s 0) t :=
      Filter.EventuallyEq.deriv_eq ((continuousAt_id.prodMk continuousAt_const).eventually hbv_eq)
    have hhess_eq : TauCeti.PDE.spatialHessianMatrix (lagrangianPotentialVolumeRoot v) t 0 =
        TauCeti.PDE.spatialHessianMatrix b_rot t 0 := by
      ext i j; rw [TauCeti.PDE.spatialHessianMatrix_apply, TauCeti.PDE.spatialHessianMatrix_apply]
      exact DFunLike.congr_fun (DFunLike.congr_fun
        (Filter.EventuallyEq.fderiv_eq (hev_y.eventuallyEq_nhds.mono fun _ hy ↦ hy.fderiv_eq)) _) _
    rw [lagrangianParabolicOp_def, hdt_eq, hhess_eq, ← lagrangianParabolicOp_def]
    exact lagrangianParabolicOp_comp_orthoCoordCLM hUU hu_x2 hbu_x2
  have hgradSq_eq : lagrangianGradNormSq v (lagrangianPotentialVolumeRoot v) t 0 =
      lagrangianGradNormSq u (lagrangianPotentialVolumeRoot u) t x := by
    have hgrad_eq : gradient (lagrangianPotentialVolumeRoot v t) 0 = gradient (b_rot t) 0 := by
      ext k
      rw [← fderiv_single_eq_gradient_apply, hev_y.fderiv_eq, fderiv_single_eq_gradient_apply]
    rw [lagrangianGradNormSq_def, hgrad_eq, ← lagrangianGradNormSq_def]
    exact lagrangianGradNormSq_comp_orthoCoordCLM hUU hu_x2 (hbu_x2.differentiableAt (by decide))
  rwa [hL_eq, hgradSq_eq, hbv0] at hjac_v

/-- Zero-phase specialization of the parabolic Jacobi inequality for smooth solutions of
$\partial_t u(t, y) = \Theta(D^2_x u(t, y))$ near $x$ at time $t$ with $D^2_x u(t, x) \ge 0$. -/
theorem lagrangian_jacobi_inequality_zero_phase (hn : 0 < n)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu_sm : ContDiffAt ℝ ∞ (Function.uncurry u) (t, x))
    (hu_pde : ∀ᶠ y in 𝓝 x, deriv (fun s ↦ u s y) t =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t y))
    (hpsd : (TauCeti.PDE.spatialHessianMatrix u t x).PosSemidef) :
    lagrangianParabolicOp u (lagrangianPotentialVolumeRoot u) t x +
      2 * lagrangianGradNormSq u (lagrangianPotentialVolumeRoot u) t x /
        lagrangianPotentialVolumeRoot u t x ≤ 0 :=
  lagrangian_jacobi_inequality (Θ₀ := 0) hn hu_sm
    (hu_pde.mono fun _ hy ↦ by rw [hy, sub_zero]) hpsd
/-- Spatial `ConvexOn` version of the parabolic Jacobi inequality when `u t` is convex on a
neighborhood `s ∈ 𝓝 x`. -/
theorem lagrangian_jacobi_inequality_of_convexOn (hn : 0 < n) {Θ₀ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {s : Set (EuclideanSpace ℝ (Fin n))}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu_sm : ContDiffAt ℝ ∞ (Function.uncurry u) (t, x))
    (hu_pde : ∀ᶠ y in 𝓝 x, deriv (fun s ↦ u s y) t =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t y) - Θ₀)
    (hconv : ConvexOn ℝ s (u t)) (hs : s ∈ 𝓝 x) :
    lagrangianParabolicOp u (lagrangianPotentialVolumeRoot u) t x +
      2 * lagrangianGradNormSq u (lagrangianPotentialVolumeRoot u) t x /
        lagrangianPotentialVolumeRoot u t x ≤ 0 :=
  lagrangian_jacobi_inequality hn hu_sm hu_pde
    (spatialHessianMatrix_posSemidef_of_convexOn hconv hs
      ((hu_sm.comp x (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)))
/-- Spacetime-neighborhood version of the parabolic Jacobi inequality. -/
theorem lagrangian_jacobi_inequality_of_nhds (hn : 0 < n) {Θ₀ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu_sm : ContDiffAt ℝ ∞ (Function.uncurry u) (t, x))
    (hu_pde : ∀ᶠ p in 𝓝 (t, x), deriv (fun s ↦ u s p.2) p.1 =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u p.1 p.2) - Θ₀)
    (hpsd : (TauCeti.PDE.spatialHessianMatrix u t x).PosSemidef) :
    lagrangianParabolicOp u (lagrangianPotentialVolumeRoot u) t x +
      2 * lagrangianGradNormSq u (lagrangianPotentialVolumeRoot u) t x /
        lagrangianPotentialVolumeRoot u t x ≤ 0 :=
  lagrangian_jacobi_inequality hn hu_sm
    ((continuousAt_const.prodMk continuousAt_id).eventually hu_pde) hpsd
end JacobiProof

/-! ### Non-vacuity and sharpness witnesses on `Fin 2` -/
section Fin2Witnesses
/-- Active positive witness on `Fin 2` with $D^2_x u = \mathrm{diag}(1,2) > 0$, $b = 10^{1/4} > 1$,
$L_u u_k = 0$, and $L_u b + 2 \lvert \nabla_g b \rvert^2 / b \le 0$. -/
theorem lagrangian_jacobi_inequality_fin2_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let u := lagrangianQuadraticPotential A 0 0 0
    (TauCeti.PDE.spatialHessianMatrix u 0 0).PosDef ∧
      lagrangianPotentialVolumeRoot u 0 0 = (10 : ℝ) ^ (1 / 4 : ℝ) ∧
      1 < lagrangianPotentialVolumeRoot u 0 0 ∧
      (∀ k : Fin 2, lagrangianParabolicOp u
        (fun s y ↦ fderiv ℝ (u s) y (EuclideanSpace.single k 1)) 0 0 = 0) ∧
      lagrangianParabolicOp u (lagrangianPotentialVolumeRoot u) 0 0 +
        2 * lagrangianGradNormSq u (lagrangianPotentialVolumeRoot u) 0 0 /
          lagrangianPotentialVolumeRoot u 0 0 ≤ 0 := by
  intro A u
  have hA_symm : A.IsSymm := Matrix.isSymm_diagonal ![1, 2]
  have hA_pd : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hhess : ∀ s y, TauCeti.PDE.spatialHessianMatrix u s y = A := fun s y ↦
    spatialHessianMatrix_lagrangianQuadraticPotential hA_symm 0 0 0 s y
  have hsm : ContDiffAt ℝ ∞ (Function.uncurry u) (0, 0) :=
    (contDiff_lagrangianQuadraticPotential A 0 0 0).contDiffAt
  have hpde : ∀ᶠ y : EuclideanSpace ℝ (Fin 2) in 𝓝 0, deriv (fun s ↦ u s y) 0 =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u 0 y) - 0 :=
    Filter.Eventually.of_forall fun y ↦ by rw [deriv_time_lagrangianQuadraticPotential, hhess]
  have hdet : (graphicalLagrangianMetric A).det = 10 := by
    have hg : graphicalLagrangianMetric A = Matrix.diagonal ![2, 5] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, graphicalLagrangianMetric_apply, Fin.sum_univ_two] <;> norm_num
    rw [hg, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hb_val : lagrangianPotentialVolumeRoot u 0 0 = (10 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [lagrangianPotentialVolumeRoot_def, hhess, lagrangianVolumeRoot_eq_det_rpow, hdet,
      Fintype.card_fin]; norm_num
  refine ⟨by rwa [hhess], hb_val,
    by rw [hb_val]; exact Real.one_lt_rpow (by norm_num) (by norm_num),
    fun k ↦ lagrangianParabolicOp_partialDeriv_eq_zero hsm hpde k,
    lagrangian_jacobi_inequality (by decide) hsm hpde (by rw [hhess]; exact hA_pd.posSemidef)⟩
/-- Algebraic sharpness witness on `Fin 2`: for $\lambda = (2, -2)$ and symmetric 3-tensor
$T_{ijk} = [i+j+k=1]$, dropping $\lambda_k \ge 0$ gives difference $3/125 > 0$. -/
theorem lagrangian_jacobi_algebraic_sharpness_fin2 :
    let lam : Fin 2 → ℝ := ![2, -2]
    let G : Fin 2 → ℝ := fun i ↦ (1 + (lam i) ^ 2)⁻¹
    let T : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i j k ↦ if i.val + j.val + k.val = 1 then 1 else 0
    (¬ ∀ k : Fin 2, 0 ≤ lam k) ∧
      (∀ i j k : Fin 2, T i j k = T j i k ∧ T i j k = T i k j) ∧
      (1 / (2 : ℝ)) * ∑ i : Fin 2, G i * (∑ k : Fin 2, G k * lam k * T i k k) ^ 2 -
        ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
          G i * G j * G k * (1 + lam j * lam k) * (T i j k) ^ 2 = 3 / 125 ∧
      0 < (1 / (2 : ℝ)) * ∑ i : Fin 2, G i * (∑ k : Fin 2, G k * lam k * T i k k) ^ 2 -
        ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
          G i * G j * G k * (1 + lam j * lam k) * (T i j k) ^ 2 := by
  intro lam G T
  refine ⟨fun h ↦ by have h1 := h 1; norm_num [lam] at h1,
    fun i j k ↦ ⟨by dsimp only [T]; rw [add_comm i.val j.val],
      by dsimp only [T]; rw [add_right_comm i.val j.val k.val]⟩, ?_, ?_⟩ <;>
    (simp only [Fin.sum_univ_two, G, lam, T]; norm_num)
end Fin2Witnesses
end Papers.arxiv_2407_12733
end
