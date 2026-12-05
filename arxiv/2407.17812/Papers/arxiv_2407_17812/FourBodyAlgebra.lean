module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Moeckel, "Partially rigid motions
   in the n-body problem", arXiv:2407.17812 (v1), https://arxiv.org/abs/2407.17812. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2407_17812.MatrixReps

import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Topology.Order.IntermediateValue

/-!
# Algebraic Elimination for the Unhinged Four-Body Problem

Section 4 algebra showing that the Newtonian four-body problem admits no hinged solutions:
the normalized $5 \times 4$ linear system for $\ddot{g}_{ij} = 0$ ($(i, j) \ne (3, 4)$), the
equal-distance case $k_{13} = k_{14} = k_{23} = k_{24} = 1$, polynomial elimination of
$(\rho_{13}, \rho_{23}, \rho_{12})$ into three degree-9 polynomials in $x = r_{34}^{-1}$,
simultaneous vanishing of $S = \{p^1_0, p^1_9, p^2_0, p^2_6, p^3_6, p^3_9\}$, and existence of a
nontrivial univariate polynomial constraint on $x$.

## Main declarations

- `Papers.arxiv_2407_17812.fourBodyFixedPairs`, `Papers.arxiv_2407_17812.fourBodySysMatrix`,
  `Papers.arxiv_2407_17812.coordGDdotRHS_fourBody_eq_fourBodySysMatrix`: normalized $5 \times 4$
  linear system of Section 4 and its exact bridge to `coordGDdotRHS`.
- `Papers.arxiv_2407_17812.fourBodySysMatrix_submatrix_det_eq_zero_all_one`,
  `Papers.arxiv_2407_17812.fourBody_all_one_eq_four`,
  `Papers.arxiv_2407_17812.exists_sol_fourBodySysMatrix_all_one_iff`: $k_{ij} = 1$ minors and
  exact solvability characterization $x^3 = 4$.
- `Papers.arxiv_2407_17812.fourBody_elim_rho13_rho23`, `Papers.arxiv_2407_17812.fourBodyPoly1`,
  `Papers.arxiv_2407_17812.fourBodyPoly2`, `Papers.arxiv_2407_17812.fourBodyPoly3`,
  `Papers.arxiv_2407_17812.eval_fourBodyPolys_eq_zero`: Steps 1–2 elimination and sparse degree-9
  polynomials $f_i(x) = p^i_0 + p^i_3 x^3 + p^i_5 x^5 + p^i_6 x^6 + p^i_8 x^8 + p^i_9 x^9$.
- `Papers.arxiv_2407_17812.six_coeffs_zero_dichotomy_polys`,
  `Papers.arxiv_2407_17812.six_coeffs_zero_k24_poly`,
  `Papers.arxiv_2407_17812.all_k_eq_one_of_six_coeffs_zero`,
  `Papers.arxiv_2407_17812.exists_nonzero_poly_constraint_fourBody`: Step 3 factorization forcing
  $k_{13} = k_{14} = k_{23} = k_{24} = 1$, and master polynomial constraint on $x$.
- `Papers.arxiv_2407_17812.errata_fourBody_a22_counterexample`,
  `Papers.arxiv_2407_17812.errata_fourBody_rows24_singular_counterexample`,
  `Papers.arxiv_2407_17812.errata_fourBody_all_one_five_x3_eq_two_counterexample`:
  counterexamples for the three Section-4 typographical discrepancies in `arXiv:2407.17812v1`.

## Source correspondence

From `Unhinged8.tex` (`arXiv:2407.17812v1`):
- Normalized $5 \times 4$ system (`Unhinged8.tex:438-466`): `fourBodyFixedPairs`,
  `fourBodySysMatrix`, `coordGDdotRHS_fourBody_eq_fourBodySysMatrix`,
  `fourBodySysMatrix_mulVec_eq_zero_of_coordGDdotRHS_eq_zero`,
  `fourBodySysMatrix_mulVec_normalized`.
- Equal-distance case (`Unhinged8.tex:468-470`): `fourBodySysMatrix_submatrix_det_eq_zero_all_one`,
  `fourBody_all_one_row_eqs`, `fourBody_all_one_eq_four`,
  `exists_sol_fourBodySysMatrix_all_one_iff`.
- Steps 1–3 (`Unhinged8.tex:474-500`): `fourBody_elim_rho13_rho23`, `fourBodyPoly1`,
  `fourBodyPoly2`, `fourBodyPoly3`, `fourBodyPolys_sparse_structure`, `eval_fourBodyPolys_eq_zero`,
  `six_coeffs_zero_dichotomy_polys`, `six_coeffs_zero_k24_poly`, `all_k_eq_one_of_six_coeffs_zero`,
  `all_k_eq_one_of_polys_eq_zero`, `exists_nonzero_poly_constraint_fourBody`.

## Formalization Notes

Three localized typographical discrepancies in Section 4 of `arXiv:2407.17812v1` are repaired:
1. `Unhinged8.tex:455`: $a_{22}$ is printed as $m_1(1 - k_{23}^3) + k_{14}^3 - x^3$, whereas
   expanding $\ddot{g}_{13}$ gives $m_2(1 - k_{23}^3) + k_{14}^3 - x^3$
   (`errata_fourBody_a22_counterexample`).
2. `Unhinged8.tex:479-482`: Step 1 cites rows 2 and 4 ($\ddot{g}_{13} = \ddot{g}_{23} = 0$) to
   solve for $(\rho_{13}, \rho_{23})$, whereas rows 3 and 5 ($\ddot{g}_{14} = \ddot{g}_{24} = 0$,
   0-indexed rows 2 and 4) are the diagonal equations with pivots $m_3(x^3 - k_{13}^3)$ and
   $m_3(x^3 - k_{23}^3)$ (`errata_fourBody_rows24_singular_counterexample`).
3. `Unhinged8.tex:488`: the recap sentence writes $5x^3 = 2$ for the $k_{ij} = 1$ case, whereas
   `Unhinged8.tex:470` and `500` establish $x^3 = 4$
   (`errata_fourBody_all_one_five_x3_eq_two_counterexample`).
-/

public section

namespace Papers.arxiv_2407_17812

open Dynamics Polynomial
open scoped InnerProductSpace Matrix

/-! ### 1. Normalized $5 \times 4$ linear system for $\ddot{g}_{ij} = 0$ -/

section FourBodySystem

/-- The five fixed-distance index pairs `(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)` in `Fin 4`
indexing rows `0..4` of the normalized four-body system (`(i, j) ≠ (2, 3)`). -/
def fourBodyFixedPairs : Fin 5 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]

lemma fourBodyFixedPairs_def :
    fourBodyFixedPairs = ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)] := by rfl

@[simp] lemma fourBodyFixedPairs_zero : fourBodyFixedPairs 0 = (0, 1) := by rfl
@[simp] lemma fourBodyFixedPairs_one : fourBodyFixedPairs 1 = (0, 2) := by rfl
@[simp] lemma fourBodyFixedPairs_two : fourBodyFixedPairs 2 = (0, 3) := by rfl
@[simp] lemma fourBodyFixedPairs_three : fourBodyFixedPairs 3 = (1, 2) := by rfl
@[simp] lemma fourBodyFixedPairs_four : fourBodyFixedPairs 4 = (1, 3) := by rfl

/-- Normalized $5 \times 4$ linear-system matrix $A$ of Section 4 (`Unhinged8.tex:443-461`), with
the repaired $(2, 2)$-entry $a_{22} = m_2(1 - k_{23}^3) + k_{14}^3 - x^3$, acting on
$(\rho_{12}, \rho_{13}, \rho_{23}, g_{34})$ under $m_4 = 1$ and $r_{12} = k_{12} = 1$. -/
noncomputable def fourBodySysMatrix (m1 m2 m3 k13 k14 k23 k24 x : ℝ) : Matrix (Fin 5) (Fin 4) ℝ :=
  let a11 := m3 * (k13 ^ 3 - k23 ^ 3) + k14 ^ 3 - k24 ^ 3
  let a22 := m2 * (1 - k23 ^ 3) + k14 ^ 3 - x ^ 3
  let a33 := m1 * (1 - k13 ^ 3) + k24 ^ 3 - x ^ 3
  let a24 := (3 / 4 : ℝ) * x ^ 5 * (k13⁻¹ ^ 2 - k14⁻¹ ^ 2) + k14 ^ 3 - (1 / 4 : ℝ) * x ^ 3
  let a34 := m3 * ((3 / 4 : ℝ) * x ^ 5 * (k14⁻¹ ^ 2 - k13⁻¹ ^ 2) + k13 ^ 3 - (1 / 4 : ℝ) * x ^ 3)
  let a44 := (3 / 4 : ℝ) * x ^ 5 * (k23⁻¹ ^ 2 - k24⁻¹ ^ 2) + k24 ^ 3 - (1 / 4 : ℝ) * x ^ 3
  let a54 := m3 * ((3 / 4 : ℝ) * x ^ 5 * (k24⁻¹ ^ 2 - k23⁻¹ ^ 2) + k23 ^ 3 - (1 / 4 : ℝ) * x ^ 3)
  Matrix.of ![![a11, m3 * (k23 ^ 3 - k13 ^ 3), m3 * (k13 ^ 3 - k23 ^ 3), 0],
    ![(k23 ^ 3 - 1) * m2, a22, (k23 ^ 3 - 1) * m2, a24],
    ![(k24 ^ 3 - 1) * m2, m3 * (x ^ 3 - k13 ^ 3), 0, a34],
    ![(1 - k13 ^ 3) * m1, (k13 ^ 3 - 1) * m1, a33, a44],
    ![(1 - k14 ^ 3) * m1, 0, m3 * (x ^ 3 - k23 ^ 3), a54]]

lemma fourBodySysMatrix_def (m1 m2 m3 k13 k14 k23 k24 x : ℝ) :
    fourBodySysMatrix m1 m2 m3 k13 k14 k23 k24 x =
      let a11 := m3 * (k13 ^ 3 - k23 ^ 3) + k14 ^ 3 - k24 ^ 3
      let a22 := m2 * (1 - k23 ^ 3) + k14 ^ 3 - x ^ 3
      let a33 := m1 * (1 - k13 ^ 3) + k24 ^ 3 - x ^ 3
      let a24 := (3 / 4 : ℝ) * x ^ 5 * (k13⁻¹ ^ 2 - k14⁻¹ ^ 2) + k14 ^ 3 - (1 / 4 : ℝ) * x ^ 3
      let a34 := m3 * ((3 / 4 : ℝ) * x ^ 5 * (k14⁻¹ ^ 2 - k13⁻¹ ^ 2) +
        k13 ^ 3 - (1 / 4 : ℝ) * x ^ 3)
      let a44 := (3 / 4 : ℝ) * x ^ 5 * (k23⁻¹ ^ 2 - k24⁻¹ ^ 2) + k24 ^ 3 - (1 / 4 : ℝ) * x ^ 3
      let a54 := m3 * ((3 / 4 : ℝ) * x ^ 5 * (k24⁻¹ ^ 2 - k23⁻¹ ^ 2) +
        k23 ^ 3 - (1 / 4 : ℝ) * x ^ 3)
      Matrix.of ![![a11, m3 * (k23 ^ 3 - k13 ^ 3), m3 * (k13 ^ 3 - k23 ^ 3), 0],
        ![(k23 ^ 3 - 1) * m2, a22, (k23 ^ 3 - 1) * m2, a24],
        ![(k24 ^ 3 - 1) * m2, m3 * (x ^ 3 - k13 ^ 3), 0, a34],
        ![(1 - k13 ^ 3) * m1, (k13 ^ 3 - 1) * m1, a33, a44],
        ![(1 - k14 ^ 3) * m1, 0, m3 * (x ^ 3 - k23 ^ 3), a54]] := by rfl

private lemma coordRho_self_eq_zero {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (q v : Fin n → E) (i : Fin n) : coordRho q v i i = 0 := by
  linarith [coordRho_antisymm q v i i]

/-- Exact algebraic bridge from `coordGDdotRHS` on `Fin 4` to `2 * (fourBodySysMatrix ... *ᵥ w)`
under the normalizations $m_4 = 1$, $\|q_0 - q_1\| = 1$, and $g_{ij} = 0$ for $(i, j) \ne (2, 3)$.
-/
theorem coordGDdotRHS_fourBody_eq_fourBodySysMatrix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : Fin 4 → ℝ) (q v : Fin 4 → E)
    (hq : IsCollisionFree q) (hm4 : m 3 = 1) (hr01 : ‖q 0 - q 1‖ = 1)
    (hg01 : coordG q v 0 1 = 0) (hg02 : coordG q v 0 2 = 0) (hg03 : coordG q v 0 3 = 0)
    (hg12 : coordG q v 1 2 = 0) (hg13 : coordG q v 1 3 = 0) (idx : Fin 5) :
    coordGDdotRHS m q v (fourBodyFixedPairs idx).1 (fourBodyFixedPairs idx).2 =
      2 * (fourBodySysMatrix (m 0) (m 1) (m 2)
        ‖q 0 - q 2‖⁻¹ ‖q 0 - q 3‖⁻¹ ‖q 1 - q 2‖⁻¹ ‖q 1 - q 3‖⁻¹ ‖q 2 - q 3‖⁻¹ *ᵥ
        ![coordRho q v 0 1, coordRho q v 0 2, coordRho q v 1 2, coordG q v 2 3]) idx := by
  have hr23 : ‖q 2 - q 3‖ ≠ 0 := hq.norm_sub_ne_zero (by decide)
  have hr10 : ‖q 1 - q 0‖ = 1 := by rw [norm_sub_rev, hr01]
  have hg_self : ∀ a : Fin 4, coordG q v a a = 0 := fun a ↦ by simp [coordG_eq_inner]
  have hg10 := (coordG_comm q v 1 0).trans hg01; have hg20 := (coordG_comm q v 2 0).trans hg02
  have hg30 := (coordG_comm q v 3 0).trans hg03; have hg21 := (coordG_comm q v 2 1).trans hg12
  have hg31 := (coordG_comm q v 3 1).trans hg13
  have hlast : (lastIdx 4 : Fin 4) = 3 := by rw [lastIdx_def]; rfl
  have hrho_r3 : ∀ a : Fin 4, coordRho q v a 3 = 0 := fun a ↦ by
    rw [← hlast, ← skewRep_gramR_apply, skewRep_last_right (gramR_isSkew q v)]
  have hrho_l3 : ∀ a : Fin 4, coordRho q v 3 a = 0 := fun a ↦ by
    rw [← hlast, ← skewRep_gramR_apply, skewRep_last_left (gramR_isSkew q v)]
  have her0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  have her1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
  have her2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
  have her3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
  rcases (by decide : ∀ s : Fin 5, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) idx with
    rfl | rfl | rfl | rfl | rfl <;>
  · rw [coordGDdotRHS_def, eVec_dotProduct_mulVec_eVec, eVec_dotProduct_mulVec_eVec,
      eVec_dotProduct_mulVec_eVec]
    simp only [fourBodyFixedPairs_def, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_four, symmRep_gramG_apply, skewRep_gramR_apply,
      symmRep_gramB_apply, albouyChencinerA_def, wintnerConleyMatrix_def,
      albouyChencinerADot_def, Matrix.neg_apply, Matrix.of_apply, fourBodySysMatrix_def,
      Matrix.mulVec, dotProduct, Matrix.cons_val, Fin.isValue]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, her0, her1, her2, her3,
      Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, or_self, not_false_eq_true,
      Finset.sum_singleton, sub_self, norm_zero, hg_self, hg01, hg02, hg03, hg12, hg13,
      hg10, hg20, hg30, hg21, hg31, coordG_comm q v 3 2, coordRho_self_eq_zero q v, hrho_r3,
      hrho_l3, coordRho_antisymm q v 1 0, coordRho_antisymm q v 2 0, coordRho_antisymm q v 2 1,
      hr01, hr10, norm_sub_rev (q 2) (q 0), norm_sub_rev (q 3) (q 0), norm_sub_rev (q 2) (q 1),
      norm_sub_rev (q 3) (q 1), norm_sub_rev (q 3) (q 2), hm4, inv_inv, div_eq_mul_inv, inv_pow,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, one_pow, inv_one]
    field_simp [hr23]; ring

/-- Vector-form consequence of `coordGDdotRHS_fourBody_eq_fourBodySysMatrix`: when the five
fixed-pair `coordG` and `coordGDdotRHS` values vanish, the state vector lies in the kernel of
`fourBodySysMatrix`. -/
theorem fourBodySysMatrix_mulVec_eq_zero_of_coordGDdotRHS_eq_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : Fin 4 → ℝ) (q v : Fin 4 → E)
    (hq : IsCollisionFree q) (hm4 : m 3 = 1) (hr01 : ‖q 0 - q 1‖ = 1)
    (hg01 : coordG q v 0 1 = 0) (hg02 : coordG q v 0 2 = 0) (hg03 : coordG q v 0 3 = 0)
    (hg12 : coordG q v 1 2 = 0) (hg13 : coordG q v 1 3 = 0)
    (hdd01 : coordGDdotRHS m q v 0 1 = 0) (hdd02 : coordGDdotRHS m q v 0 2 = 0)
    (hdd03 : coordGDdotRHS m q v 0 3 = 0) (hdd12 : coordGDdotRHS m q v 1 2 = 0)
    (hdd13 : coordGDdotRHS m q v 1 3 = 0) :
    fourBodySysMatrix (m 0) (m 1) (m 2)
      ‖q 0 - q 2‖⁻¹ ‖q 0 - q 3‖⁻¹ ‖q 1 - q 2‖⁻¹ ‖q 1 - q 3‖⁻¹ ‖q 2 - q 3‖⁻¹ *ᵥ
      ![coordRho q v 0 1, coordRho q v 0 2, coordRho q v 1 2, coordG q v 2 3] = 0 := by
  ext idx
  have h := coordGDdotRHS_fourBody_eq_fourBodySysMatrix m q v hq hm4 hr01
    hg01 hg02 hg03 hg12 hg13 idx
  rcases (by decide : ∀ s : Fin 5, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) idx with
    rfl | rfl | rfl | rfl | rfl <;>
    simp only [fourBodyFixedPairs_def, Matrix.cons_val, Fin.isValue, Pi.zero_apply] at h ⊢ <;>
    linarith

/-- Linearity normalization (`Unhinged8.tex:465`): any homogeneous solution with $g_{34} \ne 0$
rescales to an inhomogeneous solution with $g_{34} = 1$. -/
theorem fourBodySysMatrix_mulVec_normalized {m1 m2 m3 k13 k14 k23 k24 x ρ12 ρ13 ρ23 g23 : ℝ}
    (hg23 : g23 ≠ 0)
    (hsol : fourBodySysMatrix m1 m2 m3 k13 k14 k23 k24 x *ᵥ ![ρ12, ρ13, ρ23, g23] = 0) :
    fourBodySysMatrix m1 m2 m3 k13 k14 k23 k24 x *ᵥ ![ρ12 / g23, ρ13 / g23, ρ23 / g23, 1] = 0 := by
  have hvec : (![ρ12 / g23, ρ13 / g23, ρ23 / g23, 1] : Fin 4 → ℝ) =
      g23⁻¹ • ![ρ12, ρ13, ρ23, g23] := by
    ext j
    rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with rfl | rfl | rfl | rfl <;>
      simp [div_eq_mul_inv, mul_comm, mul_inv_cancel₀ hg23]
  rw [hvec, Matrix.mulVec_smul, hsol, smul_zero]

end FourBodySystem

/-! ### 2. Equal-distance case $k_{13} = k_{14} = k_{23} = k_{24} = 1$ -/

section AllOneCase

/-- When $k_{13} = k_{14} = k_{23} = k_{24} = 1$, all five $4 \times 4$ minors obtained by omitting
one row of `fourBodySysMatrix` vanish identically (`Unhinged8.tex:468`). -/
theorem fourBodySysMatrix_submatrix_det_eq_zero_all_one (m1 m2 m3 x : ℝ) (r : Fin 5) :
    ((fourBodySysMatrix m1 m2 m3 1 1 1 1 x).submatrix r.succAbove id).det = 0 := by
  refine Matrix.det_eq_zero_of_column_eq_zero 0 fun i ↦ ?_
  simp only [Matrix.submatrix_apply, id_eq]
  rcases (by decide : ∀ s : Fin 5, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) (r.succAbove i) with
    hs | hs | hs | hs | hs <;>
    rw [hs] <;> simp only [fourBodySysMatrix_def, Matrix.of_apply, Matrix.cons_val, Fin.isValue] <;>
    ring

/-- Displayed equations from the second and third rows of `fourBodySysMatrix` when all $k_{ij} = 1$
and $g_{34} = 1$ (`Unhinged8.tex:469`). -/
theorem fourBody_all_one_row_eqs {m1 m2 m3 x ρ12 ρ13 ρ23 : ℝ} (hm3 : 0 < m3)
    (hsol : fourBodySysMatrix m1 m2 m3 1 1 1 1 x *ᵥ ![ρ12, ρ13, ρ23, 1] = 0) :
    (x ^ 3 - 1) * ρ13 = 1 - x ^ 3 / 4 ∧ (x ^ 3 - 1) * ρ13 = x ^ 3 / 4 - 1 := by
  have h1 := congrFun hsol 1; have h2 := congrFun hsol 2
  simp only [fourBodySysMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val, Fin.isValue, Pi.zero_apply, inv_one, one_pow, sub_self, mul_zero, zero_mul,
    add_zero, zero_add] at h1 h2
  have hfac : m3 * ((x ^ 3 - 1) * ρ13 - (x ^ 3 / 4 - 1)) = 0 := by linear_combination h2
  exact ⟨by linarith, by linarith [(mul_eq_zero.mp hfac).resolve_left hm3.ne']⟩

/-- In the equal-distance case $k_{13} = k_{14} = k_{23} = k_{24} = 1$ with $m_3 > 0$, the
normalized system with $g_{34} = 1$ is solvable only if $x^3 = 4$ (`Unhinged8.tex:470`). -/
theorem fourBody_all_one_eq_four {m1 m2 m3 x ρ12 ρ13 ρ23 : ℝ} (hm3 : 0 < m3)
    (hsol : fourBodySysMatrix m1 m2 m3 1 1 1 1 x *ᵥ ![ρ12, ρ13, ρ23, 1] = 0) : x ^ 3 = 4 := by
  obtain ⟨heq1, heq2⟩ := fourBody_all_one_row_eqs hm3 hsol; linarith

/-- Exact solvability characterization for $k_{13} = k_{14} = k_{23} = k_{24} = 1$: with $m_3 > 0$,
a solution $(\rho_{12}, \rho_{13}, \rho_{23})$ exists if and only if $x^3 = 4$. -/
theorem exists_sol_fourBodySysMatrix_all_one_iff {m1 m2 m3 x : ℝ} (hm3 : 0 < m3) :
    (∃ ρ12 ρ13 ρ23 : ℝ, fourBodySysMatrix m1 m2 m3 1 1 1 1 x *ᵥ ![ρ12, ρ13, ρ23, 1] = 0) ↔
      x ^ 3 = 4 := by
  refine ⟨fun ⟨_, _, _, hsol⟩ ↦ fourBody_all_one_eq_four hm3 hsol, fun hx ↦ ⟨0, 0, 0, ?_⟩⟩
  ext idx
  rcases (by decide : ∀ s : Fin 5, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) idx with
    rfl | rfl | rfl | rfl | rfl <;>
    simp only [fourBodySysMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val, Fin.isValue, Pi.zero_apply, inv_one, one_pow, hx] <;>
    ring

end AllOneCase

/-! ### 3. Steps 1–3: Polynomial elimination and six-coefficient factorization -/

section PolynomialElimination

private lemma pow_three_ne_of_ne {a b : ℝ} (h : a ≠ b) : a ^ 3 ≠ b ^ 3 := fun heq ↦ by
  have hid : (a - b) * ((a + b / 2) ^ 2 + 3 / 4 * b ^ 2) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hid with hab | hsq
  · exact h (sub_eq_zero.mp hab)
  · have hb0 : b = 0 := by nlinarith [sq_nonneg (a + b / 2), sq_nonneg b]
    exact h (by nlinarith [sq_nonneg (a + b / 2), sq_nonneg b])

private lemma eq_of_pow_three_eq {a b : ℝ} (h : a ^ 3 = b ^ 3) : a = b := by
  by_contra hne; exact pow_three_ne_of_ne hne h

/-- **Step 1** (`Unhinged8.tex:474, 479-480`, repaired to 0-indexed rows 2 and 4, i.e.
$\ddot{g}_{14} = \ddot{g}_{24} = 0$): when $m_3 > 0$, $x \ne k_{13}$, and $x \ne k_{23}$, the
pivots $m_3(x^3 - k_{13}^3)$ and $m_3(x^3 - k_{23}^3)$ are nonzero and uniquely express
$\rho_{13}$ and $\rho_{23}$ as linear functions of $\rho_{12}$. -/
theorem fourBody_elim_rho13_rho23 {m1 m2 m3 k13 k14 k23 k24 x ρ12 ρ13 ρ23 : ℝ}
    (hm3 : 0 < m3) (hx13 : x ≠ k13) (hx23 : x ≠ k23)
    (hsol : fourBodySysMatrix m1 m2 m3 k13 k14 k23 k24 x *ᵥ ![ρ12, ρ13, ρ23, 1] = 0) :
    m3 * (x ^ 3 - k13 ^ 3) ≠ 0 ∧ m3 * (x ^ 3 - k23 ^ 3) ≠ 0 ∧
      m3 * (x ^ 3 - k13 ^ 3) * ρ13 = -(k24 ^ 3 - 1) * m2 * ρ12 -
        m3 * ((3 / 4 : ℝ) * x ^ 5 * (k14⁻¹ ^ 2 - k13⁻¹ ^ 2) + k13 ^ 3 - (1 / 4 : ℝ) * x ^ 3) ∧
      m3 * (x ^ 3 - k23 ^ 3) * ρ23 = -(1 - k14 ^ 3) * m1 * ρ12 -
        m3 * ((3 / 4 : ℝ) * x ^ 5 * (k24⁻¹ ^ 2 - k23⁻¹ ^ 2) + k23 ^ 3 - (1 / 4 : ℝ) * x ^ 3) := by
  have hr2 := congrFun hsol 2; have hr4 := congrFun hsol 4
  simp only [fourBodySysMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val, Fin.isValue, Pi.zero_apply] at hr2 hr4
  exact ⟨mul_ne_zero hm3.ne' (sub_ne_zero.mpr (pow_three_ne_of_ne hx13)),
    mul_ne_zero hm3.ne' (sub_ne_zero.mpr (pow_three_ne_of_ne hx23)), by linarith, by linarith⟩

private abbrev ElimRowTuple := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
private abbrev SparseDeg9Tuple := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

private def elimSideTerms (K2 u e L al_j al_k c0_j c3_j c0_k c3_k
    de0_j de3_j de5_j de0_k de3_k de5_k : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let Q0 := al_j * c0_k - al_k * c0_j; let Q3 := al_j * c3_k - al_k * c3_j
  let R0 := c0_j * de0_k - c0_k * de0_j
  let R3 := c0_j * de3_k - c0_k * de3_j + c3_j * de0_k - c3_k * de0_j
  let R5 := c0_j * de5_k - c0_k * de5_j
  let R6 := c3_j * de3_k - c3_k * de3_j; let R8 := c3_j * de5_k - c3_k * de5_j
  (Q0 * (-4 * K2 * u) + L * R0, Q0 * K2 + Q3 * (-4 * K2 * u) + L * R3,
    Q0 * e + L * R5, Q3 * K2 + L * R6, Q3 * e + L * R8)

private def elimQuotientCoeffs (K2 u13 u23 e24 e44 L13 L23 : ℝ)
    (rj rk : ElimRowTuple) : SparseDeg9Tuple :=
  let al_j := rj.1; let c10_j := rj.2.1; let c13_j := rj.2.2.1; let c20_j := rj.2.2.2.1
  let c23_j := rj.2.2.2.2.1; let de0_j := rj.2.2.2.2.2.1
  let de3_j := rj.2.2.2.2.2.2.1; let de5_j := rj.2.2.2.2.2.2.2
  let al_k := rk.1; let c10_k := rk.2.1; let c13_k := rk.2.2.1; let c20_k := rk.2.2.2.1
  let c23_k := rk.2.2.2.2.1; let de0_k := rk.2.2.2.2.2.1
  let de3_k := rk.2.2.2.2.2.2.1; let de5_k := rk.2.2.2.2.2.2.2
  let P0 := al_j * de0_k - al_k * de0_j; let P3 := al_j * de3_k - al_k * de3_j
  let P5 := al_j * de5_k - al_k * de5_j
  let s1 := elimSideTerms K2 u13 e24 L13 al_j al_k c10_j c13_j c10_k c13_k
    de0_j de3_j de5_j de0_k de3_k de5_k
  let s2 := elimSideTerms K2 u23 e44 L23 al_j al_k c20_j c23_j c20_k c23_k
    de0_j de3_j de5_j de0_k de3_k de5_k
  let C0 := c10_j * c20_k - c10_k * c20_j
  let C3 := c10_j * c23_k - c10_k * c23_j + c13_j * c20_k - c13_k * c20_j
  let C6 := c13_j * c23_k - c13_k * c23_j
  let N0 := L13 * (-4 * K2 * u23) - L23 * (-4 * K2 * u13)
  let N3 := (L13 - L23) * K2; let N5 := L13 * e44 - L23 * e24
  (P0 * u13 * u23 - s1.1 * u23 - s2.1 * u13 + C0 * N0,
    P3 * u13 * u23 - P0 * (u13 + u23) + s1.1 - s1.2.1 * u23 +
      s2.1 - s2.2.1 * u13 + C0 * N3 + C3 * N0,
    P5 * u13 * u23 - s1.2.2.1 * u23 - s2.2.2.1 * u13 + C0 * N5,
    P0 - P3 * (u13 + u23) + s1.2.1 - s1.2.2.2.1 * u23 +
      s2.2.1 - s2.2.2.2.1 * u13 + C3 * N3 + C6 * N0,
    -P5 * (u13 + u23) + s1.2.2.1 - s1.2.2.2.2 * u23 + s2.2.2.1 - s2.2.2.2.2 * u13 + C3 * N5,
    P3 + s1.2.2.2.1 + s2.2.2.2.1 + C6 * N3)

private noncomputable def sparseDeg9Poly (c : SparseDeg9Tuple) : Polynomial ℝ :=
  C c.1 + C c.2.1 * X ^ 3 + C c.2.2.1 * X ^ 5 + C c.2.2.2.1 * X ^ 6 +
    C c.2.2.2.2.1 * X ^ 8 + C c.2.2.2.2.2 * X ^ 9

private def fourBodyElimRows (m1 m2 m3 k13 k14 k23 k24 : ℝ) :
    ElimRowTuple × ElimRowTuple × ElimRowTuple :=
  let K2 := k13 ^ 2 * k14 ^ 2 * k23 ^ 2 * k24 ^ 2
  let u13 := k13 ^ 3; let u14 := k14 ^ 3; let u23 := k23 ^ 3; let u24 := k24 ^ 3
  let e24 := 3 * k23 ^ 2 * k24 ^ 2 * (k14 ^ 2 - k13 ^ 2)
  let e44 := 3 * k13 ^ 2 * k14 ^ 2 * (k24 ^ 2 - k23 ^ 2)
  ((m3 * (u13 - u23) + u14 - u24, u23 - u13, 0, u13 - u23, 0, 0, 0, 0),
    ((u23 - 1) * m2 * m3, m2 * (1 - u23) + u14, -1, (u23 - 1) * m2, 0, 4 * K2 * u14, -K2, e24),
    ((1 - u13) * m1 * m3, (u13 - 1) * m1, 0, m1 * (1 - u13) + u24, -1, 4 * K2 * u24, -K2, e44))

private noncomputable def fourBodyElimPairPoly (m1 m2 m3 k13 k14 k23 k24 : ℝ)
    (sel : ElimRowTuple × ElimRowTuple × ElimRowTuple → ElimRowTuple × ElimRowTuple) :
    Polynomial ℝ :=
  let K2 := k13 ^ 2 * k14 ^ 2 * k23 ^ 2 * k24 ^ 2
  let e24 := 3 * k23 ^ 2 * k24 ^ 2 * (k14 ^ 2 - k13 ^ 2)
  let e44 := 3 * k13 ^ 2 * k14 ^ 2 * (k24 ^ 2 - k23 ^ 2)
  let p := sel (fourBodyElimRows m1 m2 m3 k13 k14 k23 k24)
  sparseDeg9Poly (elimQuotientCoeffs K2 (k13 ^ 3) (k23 ^ 3) e24 e44
    (-(k24 ^ 3 - 1) * m2) (-(1 - k14 ^ 3) * m1) p.1 p.2)

/-- First Step-2 degree-9 elimination polynomial $f_1(x)$ (`Unhinged8.tex:482-486`). -/
noncomputable def fourBodyPoly1 (m1 m2 m3 k13 k14 k23 k24 : ℝ) : Polynomial ℝ :=
  fourBodyElimPairPoly m1 m2 m3 k13 k14 k23 k24 fun r ↦ (r.2.1, r.2.2)

/-- Second Step-2 degree-9 elimination polynomial $f_2(x)$ (`Unhinged8.tex:482-486`). -/
noncomputable def fourBodyPoly2 (m1 m2 m3 k13 k14 k23 k24 : ℝ) : Polynomial ℝ :=
  fourBodyElimPairPoly m1 m2 m3 k13 k14 k23 k24 fun r ↦ (r.2.2, r.1)

/-- Third Step-2 degree-9 elimination polynomial $f_3(x)$ (`Unhinged8.tex:482-486`). -/
noncomputable def fourBodyPoly3 (m1 m2 m3 k13 k14 k23 k24 : ℝ) : Polynomial ℝ :=
  fourBodyElimPairPoly m1 m2 m3 k13 k14 k23 k24 fun r ↦ (r.1, r.2.1)

private lemma sparseDeg9Poly_coeff_zero (c : SparseDeg9Tuple) :
    (sparseDeg9Poly c).coeff 0 = c.1 := by simp [sparseDeg9Poly]
private lemma sparseDeg9Poly_coeff_six (c : SparseDeg9Tuple) :
    (sparseDeg9Poly c).coeff 6 = c.2.2.2.1 := by simp [sparseDeg9Poly]
private lemma sparseDeg9Poly_coeff_nine (c : SparseDeg9Tuple) :
    (sparseDeg9Poly c).coeff 9 = c.2.2.2.2.2 := by simp [sparseDeg9Poly]

private lemma sparseDeg9Poly_coeff_eq_zero_of_not_mem (c : SparseDeg9Tuple) {d : ℕ}
    (h0 : d ≠ 0) (h3 : d ≠ 3) (h5 : d ≠ 5) (h6 : d ≠ 6) (h8 : d ≠ 8) (h9 : d ≠ 9) :
    (sparseDeg9Poly c).coeff d = 0 := by simp [sparseDeg9Poly, coeff_C, h0, h3, h5, h6, h8, h9]

private lemma sparseDeg9Poly_natDegree_le (c : SparseDeg9Tuple) :
    (sparseDeg9Poly c).natDegree ≤ 9 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ _ ↦ sparseDeg9Poly_coeff_eq_zero_of_not_mem c
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Degree-9 bound and missing-term structure (`Unhinged8.tex:485-486`): each $f_i$ has degree at
most $9$ and zero coefficients in degrees $1, 2, 4, 7$. -/
theorem fourBodyPolys_sparse_structure (m1 m2 m3 k13 k14 k23 k24 : ℝ) :
    (fourBodyPoly1 m1 m2 m3 k13 k14 k23 k24).natDegree ≤ 9 ∧
      (fourBodyPoly2 m1 m2 m3 k13 k14 k23 k24).natDegree ≤ 9 ∧
      (fourBodyPoly3 m1 m2 m3 k13 k14 k23 k24).natDegree ≤ 9 ∧
      ∀ d ∈ ({1, 2, 4, 7} : Finset ℕ),
        (fourBodyPoly1 m1 m2 m3 k13 k14 k23 k24).coeff d = 0 ∧
        (fourBodyPoly2 m1 m2 m3 k13 k14 k23 k24).coeff d = 0 ∧
        (fourBodyPoly3 m1 m2 m3 k13 k14 k23 k24).coeff d = 0 := by
  refine ⟨sparseDeg9Poly_natDegree_le _, sparseDeg9Poly_natDegree_le _,
    sparseDeg9Poly_natDegree_le _, fun d hd ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  have h (c : SparseDeg9Tuple) : (sparseDeg9Poly c).coeff d = 0 :=
    sparseDeg9Poly_coeff_eq_zero_of_not_mem c
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨h _, h _, h _⟩

/-- **Step 2** (`Unhinged8.tex:482-486`): for positive $m_3$ and nonzero $k_{13}, k_{14}, k_{23},
k_{24}$, every solution of the normalized $5 \times 4$ system with $g_{34} = 1$, $x \ne k_{13}$,
and $x \ne k_{23}$ is a common root of `fourBodyPoly1`, `fourBodyPoly2`, and `fourBodyPoly3`. -/
theorem eval_fourBodyPolys_eq_zero {m1 m2 m3 k13 k14 k23 k24 x ρ12 ρ13 ρ23 : ℝ}
    (hm3 : 0 < m3) (hk13 : k13 ≠ 0) (hk14 : k14 ≠ 0) (hk23 : k23 ≠ 0) (hk24 : k24 ≠ 0)
    (hx13 : x ≠ k13) (hx23 : x ≠ k23)
    (hsol : fourBodySysMatrix m1 m2 m3 k13 k14 k23 k24 x *ᵥ ![ρ12, ρ13, ρ23, 1] = 0) :
    (fourBodyPoly1 m1 m2 m3 k13 k14 k23 k24).eval x = 0 ∧
      (fourBodyPoly2 m1 m2 m3 k13 k14 k23 k24).eval x = 0 ∧
      (fourBodyPoly3 m1 m2 m3 k13 k14 k23 k24).eval x = 0 := by
  obtain ⟨_, _, he13, he23⟩ := fourBody_elim_rho13_rho23 hm3 hx13 hx23 hsol
  have hr0 := congrFun hsol 0; have hr1 := congrFun hsol 1; have hr3 := congrFun hsol 3
  simp only [fourBodySysMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val, Fin.isValue, Pi.zero_apply] at hr0 hr1 hr3
  set K2 := k13 ^ 2 * k14 ^ 2 * k23 ^ 2 * k24 ^ 2
  set D13 := x ^ 3 - k13 ^ 3; set D23 := x ^ 3 - k23 ^ 3
  set e24 := 3 * k23 ^ 2 * k24 ^ 2 * (k14 ^ 2 - k13 ^ 2)
  set e44 := 3 * k13 ^ 2 * k14 ^ 2 * (k24 ^ 2 - k23 ^ 2)
  set a24_p := e24 * x ^ 5 + 4 * K2 * k14 ^ 3 - K2 * x ^ 3
  set a34_p := -e24 * x ^ 5 + 4 * K2 * k13 ^ 3 - K2 * x ^ 3
  set a44_p := e44 * x ^ 5 + 4 * K2 * k24 ^ 3 - K2 * x ^ 3
  set a54_p := -e44 * x ^ 5 + 4 * K2 * k23 ^ 3 - K2 * x ^ 3
  have ha24 : 4 * K2 * ((3 / 4 : ℝ) * x ^ 5 * (k13⁻¹ ^ 2 - k14⁻¹ ^ 2) +
      k14 ^ 3 - (1 / 4 : ℝ) * x ^ 3) = a24_p := by dsimp only [K2, e24, a24_p]; field_simp
  have ha34 : 4 * K2 * (m3 * ((3 / 4 : ℝ) * x ^ 5 * (k14⁻¹ ^ 2 - k13⁻¹ ^ 2) +
      k13 ^ 3 - (1 / 4 : ℝ) * x ^ 3)) = m3 * a34_p := by
    dsimp only [K2, e24, a34_p]; field_simp; ring
  have ha44 : 4 * K2 * ((3 / 4 : ℝ) * x ^ 5 * (k23⁻¹ ^ 2 - k24⁻¹ ^ 2) +
      k24 ^ 3 - (1 / 4 : ℝ) * x ^ 3) = a44_p := by dsimp only [K2, e44, a44_p]; field_simp
  have ha54 : 4 * K2 * (m3 * ((3 / 4 : ℝ) * x ^ 5 * (k24⁻¹ ^ 2 - k23⁻¹ ^ 2) +
      k23 ^ 3 - (1 / 4 : ℝ) * x ^ 3)) = m3 * a54_p := by
    dsimp only [K2, e44, a54_p]; field_simp; ring
  set σ := 4 * K2 * ρ12 / m3
  have hσ : 4 * K2 * ρ12 = m3 * σ := (mul_div_cancel₀ _ hm3.ne').symm
  have hρ13 : 4 * K2 * D13 * ρ13 = -(k24 ^ 3 - 1) * m2 * σ - a34_p := by
    have hmul : m3 * (4 * K2 * D13 * ρ13 - (-(k24 ^ 3 - 1) * m2 * σ - a34_p)) = 0 := by
      dsimp only [D13]; linear_combination 4 * K2 * he13 - (k24 ^ 3 - 1) * m2 * hσ - ha34
    linarith [(mul_eq_zero.mp hmul).resolve_left hm3.ne']
  have hρ23 : 4 * K2 * D23 * ρ23 = -(1 - k14 ^ 3) * m1 * σ - a54_p := by
    have hmul : m3 * (4 * K2 * D23 * ρ23 - (-(1 - k14 ^ 3) * m1 * σ - a54_p)) = 0 := by
      dsimp only [D23]; linear_combination 4 * K2 * he23 - (1 - k14 ^ 3) * m1 * hσ - ha54
    linarith [(mul_eq_zero.mp hmul).resolve_left hm3.ne']
  set A1 := (m3 * (k13 ^ 3 - k23 ^ 3) + k14 ^ 3 - k24 ^ 3) * D13 * D23 -
    (k23 ^ 3 - k13 ^ 3) * D23 * (k24 ^ 3 - 1) * m2 - (k13 ^ 3 - k23 ^ 3) * D13 * (1 - k14 ^ 3) * m1
  set B1 := -(k23 ^ 3 - k13 ^ 3) * D23 * a34_p - (k13 ^ 3 - k23 ^ 3) * D13 * a54_p
  set A2 := (k23 ^ 3 - 1) * m2 * m3 * D13 * D23 -
    (m2 * (1 - k23 ^ 3) + k14 ^ 3 - x ^ 3) * D23 * (k24 ^ 3 - 1) * m2 -
    (k23 ^ 3 - 1) * m2 * D13 * (1 - k14 ^ 3) * m1
  set B2 := -(m2 * (1 - k23 ^ 3) + k14 ^ 3 - x ^ 3) * D23 * a34_p -
    (k23 ^ 3 - 1) * m2 * D13 * a54_p + a24_p * D13 * D23
  set A3 := (1 - k13 ^ 3) * m1 * m3 * D13 * D23 -
    (k13 ^ 3 - 1) * m1 * D23 * (k24 ^ 3 - 1) * m2 -
    (m1 * (1 - k13 ^ 3) + k24 ^ 3 - x ^ 3) * D13 * (1 - k14 ^ 3) * m1
  set B3 := -(k13 ^ 3 - 1) * m1 * D23 * a34_p -
    (m1 * (1 - k13 ^ 3) + k24 ^ 3 - x ^ 3) * D13 * a54_p + a44_p * D13 * D23
  have heq1 : A1 * σ + B1 = 0 := by
    have hmul : m3 * (A1 * σ + B1) = 0 := by
      dsimp only [A1, B1]
      linear_combination 4 * K2 * D13 * D23 * hr0 -
        (m3 * (k13 ^ 3 - k23 ^ 3) + k14 ^ 3 - k24 ^ 3) * D13 * D23 * hσ -
        m3 * (k23 ^ 3 - k13 ^ 3) * D23 * hρ13 - m3 * (k13 ^ 3 - k23 ^ 3) * D13 * hρ23
    exact (mul_eq_zero.mp hmul).resolve_left hm3.ne'
  have heq2 : A2 * σ + B2 = 0 := by
    dsimp only [A2, B2]
    linear_combination 4 * K2 * D13 * D23 * hr1 - (k23 ^ 3 - 1) * m2 * D13 * D23 * hσ -
      (m2 * (1 - k23 ^ 3) + k14 ^ 3 - x ^ 3) * D23 * hρ13 -
      (k23 ^ 3 - 1) * m2 * D13 * hρ23 - D13 * D23 * ha24
  have heq3 : A3 * σ + B3 = 0 := by
    dsimp only [A3, B3]
    linear_combination 4 * K2 * D13 * D23 * hr3 - (1 - k13 ^ 3) * m1 * D13 * D23 * hσ -
      (k13 ^ 3 - 1) * m1 * D23 * hρ13 -
      (m1 * (1 - k13 ^ 3) + k24 ^ 3 - x ^ 3) * D13 * hρ23 - D13 * D23 * ha44
  have hdet1 : A2 * B3 - A3 * B2 = 0 := by linear_combination A2 * heq3 - A3 * heq2
  have hdet2 : A3 * B1 - A1 * B3 = 0 := by linear_combination A3 * heq1 - A1 * heq3
  have hdet3 : A1 * B2 - A2 * B1 = 0 := by linear_combination A1 * heq2 - A2 * heq1
  have hD : D13 * D23 ≠ 0 := mul_ne_zero
    (sub_ne_zero.mpr (pow_three_ne_of_ne hx13)) (sub_ne_zero.mpr (pow_three_ne_of_ne hx23))
  have hfac1 : D13 * D23 * (fourBodyPoly1 m1 m2 m3 k13 k14 k23 k24).eval x = A2 * B3 - A3 * B2 := by
    simp only [fourBodyPoly1, fourBodyElimPairPoly, sparseDeg9Poly, fourBodyElimRows,
      elimQuotientCoeffs, elimSideTerms, eval_add, eval_mul, eval_pow, eval_C, eval_X, A2, B2, A3,
      B3, D13, D23, a24_p, a34_p, a44_p, a54_p, e24, e44, K2]; ring
  have hfac2 : D13 * D23 * (fourBodyPoly2 m1 m2 m3 k13 k14 k23 k24).eval x = A3 * B1 - A1 * B3 := by
    simp only [fourBodyPoly2, fourBodyElimPairPoly, sparseDeg9Poly, fourBodyElimRows,
      elimQuotientCoeffs, elimSideTerms, eval_add, eval_mul, eval_pow, eval_C, eval_X, A1, B1, A3,
      B3, D13, D23, a34_p, a44_p, a54_p, e24, e44, K2]; ring
  have hfac3 : D13 * D23 * (fourBodyPoly3 m1 m2 m3 k13 k14 k23 k24).eval x = A1 * B2 - A2 * B1 := by
    simp only [fourBodyPoly3, fourBodyElimPairPoly, sparseDeg9Poly, fourBodyElimRows,
      elimQuotientCoeffs, elimSideTerms, eval_add, eval_mul, eval_pow, eval_C, eval_X, A1, B1, A2,
      B2, D13, D23, a24_p, a34_p, a54_p, e24, e44, K2]; ring
  exact ⟨(mul_eq_zero.mp (hfac1.trans hdet1)).resolve_left hD,
    (mul_eq_zero.mp (hfac2.trans hdet2)).resolve_left hD,
    (mul_eq_zero.mp (hfac3.trans hdet3)).resolve_left hD⟩

private lemma six_coeffs_zero_cubes_eq {m1 m2 m3 k13 k14 k23 k24 : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3) (hk13 : 0 < k13) (hk14 : 0 < k14)
    (hk23 : 0 < k23) (hk24 : 0 < k24)
    (hp1_9 : (fourBodyPoly1 m1 m2 m3 k13 k14 k23 k24).coeff 9 = 0)
    (hp2_0 : (fourBodyPoly2 m1 m2 m3 k13 k14 k23 k24).coeff 0 = 0)
    (hp2_6 : (fourBodyPoly2 m1 m2 m3 k13 k14 k23 k24).coeff 6 = 0)
    (hp3_6 : (fourBodyPoly3 m1 m2 m3 k13 k14 k23 k24).coeff 6 = 0)
    (hp3_9 : (fourBodyPoly3 m1 m2 m3 k13 k14 k23 k24).coeff 9 = 0) :
    k13 ^ 3 = k23 ^ 3 ∧ k14 ^ 3 = k24 ^ 3 ∧ k14 ^ 3 = 1 + m3 * (1 - k13 ^ 3) := by
  set K2 := k13 ^ 2 * k14 ^ 2 * k23 ^ 2 * k24 ^ 2
  have hK2 : 0 < K2 := by positivity
  have h39 : 2 * K2 * (-m3 * k13 ^ 3 + m3 * k23 ^ 3 - k14 ^ 3 + k24 ^ 3) = 0 := by
    rw [← hp3_9, fourBodyPoly3, fourBodyElimPairPoly, sparseDeg9Poly_coeff_nine]
    dsimp only [fourBodyElimRows, elimQuotientCoeffs, elimSideTerms, K2]; ring
  have h19 : 2 * K2 * (m1 * (1 + m3 - k14 ^ 3 - m3 * k13 ^ 3) +
      m2 * (1 + m3 - k24 ^ 3 - m3 * k23 ^ 3)) = 0 := by
    rw [← hp1_9, fourBodyPoly1, fourBodyElimPairPoly, sparseDeg9Poly_coeff_nine]
    dsimp only [fourBodyElimRows, elimQuotientCoeffs, elimSideTerms, K2]; ring
  have hrel39 := (mul_eq_zero.mp h39).resolve_left (by positivity)
  have hrel19 := (mul_eq_zero.mp h19).resolve_left (by positivity)
  have hsum_m : (m1 + m2) * (1 + m3 - k24 ^ 3 - m3 * k23 ^ 3) = 0 := by
    linear_combination hrel19 - m1 * hrel39
  have hu24_rel := (mul_eq_zero.mp hsum_m).resolve_left (by linarith)
  have hu24 : k24 ^ 3 = 1 + m3 * (1 - k23 ^ 3) := by linarith
  have hu14 : k14 ^ 3 = 1 + m3 * (1 - k13 ^ 3) := by linarith
  have hlin_prod : 4 * K2 * m3 * ((k13 ^ 3 - k23 ^ 3) *
      (m1 * (1 - k13 ^ 3) + m2 * (1 - k23 ^ 3))) = 0 := by
    have hid : (fourBodyPoly2 m1 m2 m3 k13 k14 k23 k24).coeff 6 -
        (fourBodyPoly3 m1 m2 m3 k13 k14 k23 k24).coeff 6 =
        4 * K2 * m3 * ((k13 ^ 3 - k23 ^ 3) * (m1 * (1 - k13 ^ 3) + m2 * (1 - k23 ^ 3))) := by
      rw [fourBodyPoly2, fourBodyPoly3, fourBodyElimPairPoly, fourBodyElimPairPoly,
        sparseDeg9Poly_coeff_six, sparseDeg9Poly_coeff_six]
      dsimp only [fourBodyElimRows, elimQuotientCoeffs, elimSideTerms, K2]; rw [hu14, hu24]; ring
    rw [← hid, hp2_6, hp3_6, sub_self]
  have hquad_prod : 8 * K2 * k24 ^ 3 * m3 * ((k13 ^ 3 - k23 ^ 3) *
      (m1 * k13 ^ 3 * (1 - k13 ^ 3) + m2 * k23 ^ 3 * (1 - k23 ^ 3))) = 0 := by
    have hid : (fourBodyPoly2 m1 m2 m3 k13 k14 k23 k24).coeff 0 =
        8 * K2 * k24 ^ 3 * m3 * ((k13 ^ 3 - k23 ^ 3) *
          (m1 * k13 ^ 3 * (1 - k13 ^ 3) + m2 * k23 ^ 3 * (1 - k23 ^ 3))) := by
      rw [fourBodyPoly2, fourBodyElimPairPoly, sparseDeg9Poly_coeff_zero]
      dsimp only [fourBodyElimRows, elimQuotientCoeffs, elimSideTerms, K2]; rw [hu14, hu24]; ring
    exact hid.symm.trans hp2_0
  have heq_lin := (mul_eq_zero.mp hlin_prod).resolve_left (by positivity)
  have heq_quad := (mul_eq_zero.mp hquad_prod).resolve_left (by positivity)
  have hu_eq : k13 ^ 3 = k23 ^ 3 := by
    by_contra hne
    have hl := (mul_eq_zero.mp heq_lin).resolve_left (sub_ne_zero.mpr hne)
    have hq := (mul_eq_zero.mp heq_quad).resolve_left (sub_ne_zero.mpr hne)
    have hcomb : m2 * (k23 ^ 3 - k13 ^ 3) * (1 - k23 ^ 3) = 0 := by
      linear_combination hq - k13 ^ 3 * hl
    have hu23_one :=
      (mul_eq_zero.mp hcomb).resolve_left (mul_ne_zero hm2.ne' (sub_ne_zero.mpr (Ne.symm hne)))
    have hm1_eq : m1 * (1 - k13 ^ 3) = 0 := by linear_combination hl - m2 * hu23_one
    exact hne (by linarith [(mul_eq_zero.mp hm1_eq).resolve_left hm1.ne'])
  exact ⟨hu_eq, by rw [hu14, hu24, hu_eq], hu14⟩

/-- Intermediate Gröbner-basis factored equations (`Unhinged8.tex:491`). -/
theorem six_coeffs_zero_dichotomy_polys {m1 m2 m3 k13 k14 k23 k24 : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3) (hk13 : 0 < k13) (hk14 : 0 < k14)
    (hk23 : 0 < k23) (hk24 : 0 < k24)
    (hp1_9 : (fourBodyPoly1 m1 m2 m3 k13 k14 k23 k24).coeff 9 = 0)
    (hp2_0 : (fourBodyPoly2 m1 m2 m3 k13 k14 k23 k24).coeff 0 = 0)
    (hp2_6 : (fourBodyPoly2 m1 m2 m3 k13 k14 k23 k24).coeff 6 = 0)
    (hp3_6 : (fourBodyPoly3 m1 m2 m3 k13 k14 k23 k24).coeff 6 = 0)
    (hp3_9 : (fourBodyPoly3 m1 m2 m3 k13 k14 k23 k24).coeff 9 = 0) :
    m2 * (m1 + m2) * (k24 ^ 3 - 1) * (k14 ^ 3 - k24 ^ 3) = 0 ∧
      m2 * (m1 + m2) * (k24 ^ 3 - 1) * (k13 ^ 3 - k23 ^ 3) = 0 := by
  obtain ⟨hu13, hu14, _⟩ := six_coeffs_zero_cubes_eq hm1 hm2 hm3 hk13 hk14 hk23 hk24
    hp1_9 hp2_0 hp2_6 hp3_6 hp3_9
  rw [hu13, hu14]; exact ⟨by ring, by ring⟩

private lemma p1_zero_factored_of_cubes_eq {m1 m2 m3 k13 k14 k23 k24 : ℝ}
    (hu_eq : k13 ^ 3 = k23 ^ 3) (hu14_eq : k14 ^ 3 = k24 ^ 3)
    (hu14 : k14 ^ 3 = 1 + m3 * (1 - k13 ^ 3)) :
    (fourBodyPoly1 m1 m2 m3 k13 k14 k23 k24).coeff 0 =
      8 * (k13 ^ 2 * k14 ^ 2 * k23 ^ 2 * k24 ^ 2) *
        (k13 ^ 3 * k14 ^ 3 * (m1 + m2) * m3 * (1 + m1 + m2 + m3) * (k13 ^ 3 - 1) ^ 2) := by
  rw [fourBodyPoly1, fourBodyElimPairPoly, sparseDeg9Poly_coeff_zero]
  dsimp only [fourBodyElimRows, elimQuotientCoeffs, elimSideTerms]
  rw [← hu_eq, ← hu14_eq, hu14]; ring

/-- Intermediate Step-3 univariate factor equation in $k_{24}$ (`Unhinged8.tex:497`). -/
theorem six_coeffs_zero_k24_poly {m1 m2 m3 k13 k14 k23 k24 : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3) (hk13 : 0 < k13) (hk14 : 0 < k14)
    (hk23 : 0 < k23) (hk24 : 0 < k24)
    (hp1_0 : (fourBodyPoly1 m1 m2 m3 k13 k14 k23 k24).coeff 0 = 0)
    (hp1_9 : (fourBodyPoly1 m1 m2 m3 k13 k14 k23 k24).coeff 9 = 0)
    (hp2_0 : (fourBodyPoly2 m1 m2 m3 k13 k14 k23 k24).coeff 0 = 0)
    (hp2_6 : (fourBodyPoly2 m1 m2 m3 k13 k14 k23 k24).coeff 6 = 0)
    (hp3_6 : (fourBodyPoly3 m1 m2 m3 k13 k14 k23 k24).coeff 6 = 0)
    (hp3_9 : (fourBodyPoly3 m1 m2 m3 k13 k14 k23 k24).coeff 9 = 0) :
    (m1 + m2) ^ 2 * (1 + m1 + m2 + m3) * k24 ^ 3 * (k24 ^ 3 - 1) ^ 2 *
      (m3 - k24 ^ 3 + 1) = 0 := by
  obtain ⟨hu_eq, hu14_eq, hu14⟩ := six_coeffs_zero_cubes_eq hm1 hm2 hm3 hk13 hk14 hk23 hk24
    hp1_9 hp2_0 hp2_6 hp3_6 hp3_9
  have hid := (p1_zero_factored_of_cubes_eq (m1 := m1) (m2 := m2) hu_eq hu14_eq hu14).symm.trans
    hp1_0
  have hcore := (mul_eq_zero.mp hid).resolve_left (by positivity)
  rw [← hu14_eq]; rw [hu14] at hcore ⊢; linear_combination (m1 + m2) * m3 ^ 2 * hcore

/-- **Step 3** (`Unhinged8.tex:488-500`): for positive masses $m_1, m_2, m_3$ and positive
reciprocal distances $k_{13}, k_{14}, k_{23}, k_{24}$, simultaneous vanishing of the six
coefficients $S = \{p^1_0, p^1_9, p^2_0, p^2_6, p^3_6, p^3_9\}$ forces
$k_{13} = k_{14} = k_{23} = k_{24} = 1$. -/
theorem all_k_eq_one_of_six_coeffs_zero {m1 m2 m3 k13 k14 k23 k24 : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3) (hk13 : 0 < k13) (hk14 : 0 < k14)
    (hk23 : 0 < k23) (hk24 : 0 < k24)
    (hp1_0 : (fourBodyPoly1 m1 m2 m3 k13 k14 k23 k24).coeff 0 = 0)
    (hp1_9 : (fourBodyPoly1 m1 m2 m3 k13 k14 k23 k24).coeff 9 = 0)
    (hp2_0 : (fourBodyPoly2 m1 m2 m3 k13 k14 k23 k24).coeff 0 = 0)
    (hp2_6 : (fourBodyPoly2 m1 m2 m3 k13 k14 k23 k24).coeff 6 = 0)
    (hp3_6 : (fourBodyPoly3 m1 m2 m3 k13 k14 k23 k24).coeff 6 = 0)
    (hp3_9 : (fourBodyPoly3 m1 m2 m3 k13 k14 k23 k24).coeff 9 = 0) :
    k13 = 1 ∧ k14 = 1 ∧ k23 = 1 ∧ k24 = 1 := by
  obtain ⟨hu_eq, hu14_eq, hu14⟩ := six_coeffs_zero_cubes_eq hm1 hm2 hm3 hk13 hk14 hk23 hk24
    hp1_9 hp2_0 hp2_6 hp3_6 hp3_9
  have hid := (p1_zero_factored_of_cubes_eq (m1 := m1) (m2 := m2) hu_eq hu14_eq hu14).symm.trans
    hp1_0
  have hcore := (mul_eq_zero.mp hid).resolve_left (by positivity)
  have hsq : (k13 ^ 3 - 1) ^ 2 = 0 := (mul_eq_zero.mp hcore).resolve_left (by positivity)
  have hk13_3 : k13 ^ 3 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hk23_3 : k23 ^ 3 = 1 := hu_eq.symm.trans hk13_3
  have hk14_3 : k14 ^ 3 = 1 := by rw [hu14, hk13_3]; ring
  have hk24_3 : k24 ^ 3 = 1 := hu14_eq.symm.trans hk14_3
  exact ⟨eq_of_pow_three_eq (by simpa using hk13_3), eq_of_pow_three_eq (by simpa using hk14_3),
    eq_of_pow_three_eq (by simpa using hk23_3), eq_of_pow_three_eq (by simpa using hk24_3)⟩

/-- Consequently, all 18 coefficients of $f_1, f_2, f_3$ vanish simultaneously only when
$k_{13} = k_{14} = k_{23} = k_{24} = 1$ (`Unhinged8.tex:488`). -/
theorem all_k_eq_one_of_polys_eq_zero {m1 m2 m3 k13 k14 k23 k24 : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3) (hk13 : 0 < k13) (hk14 : 0 < k14)
    (hk23 : 0 < k23) (hk24 : 0 < k24)
    (hf1 : fourBodyPoly1 m1 m2 m3 k13 k14 k23 k24 = 0)
    (hf2 : fourBodyPoly2 m1 m2 m3 k13 k14 k23 k24 = 0)
    (hf3 : fourBodyPoly3 m1 m2 m3 k13 k14 k23 k24 = 0) :
    k13 = 1 ∧ k14 = 1 ∧ k23 = 1 ∧ k24 = 1 :=
  all_k_eq_one_of_six_coeffs_zero hm1 hm2 hm3 hk13 hk14 hk23 hk24
    (by simp [hf1]) (by simp [hf1]) (by simp [hf2]) (by simp [hf2]) (by simp [hf3]) (by simp [hf3])

private lemma X_sub_C_ne_zero (c : ℝ) : (X - C c : Polynomial ℝ) ≠ 0 := fun h ↦ by
  have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) h; simp at hc

/-- **Master algebraic constraint (`Unhinged8.tex:466, 500`)**: for every choice of positive masses
$m_1, m_2, m_3$ and positive reciprocal distances $k_{13}, k_{14}, k_{23}, k_{24}$, there exists a
nonzero polynomial $P \in \mathbb{R}[X]$ that vanishes on $x$ whenever the normalized $5 \times 4$
system with $g_{34} = 1$ admits a solution $(\rho_{12}, \rho_{13}, \rho_{23})$. -/
theorem exists_nonzero_poly_constraint_fourBody {m1 m2 m3 k13 k14 k23 k24 : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3)
    (hk13 : 0 < k13) (hk14 : 0 < k14) (hk23 : 0 < k23) (hk24 : 0 < k24) :
    ∃ P : Polynomial ℝ, P ≠ 0 ∧ ∀ x ρ12 ρ13 ρ23 : ℝ,
      fourBodySysMatrix m1 m2 m3 k13 k14 k23 k24 x *ᵥ ![ρ12, ρ13, ρ23, 1] = 0 → P.eval x = 0 := by
  by_cases hk : k13 = 1 ∧ k14 = 1 ∧ k23 = 1 ∧ k24 = 1
  · rcases hk with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨X ^ 3 - C 4, fun h0 ↦ ?_, fun x ρ12 ρ13 ρ23 hsol ↦ ?_⟩
    · have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 3) h0; simp at hc
    · simp [fourBody_all_one_eq_four hm3 hsol]
  · have hnot_all : fourBodyPoly1 m1 m2 m3 k13 k14 k23 k24 ≠ 0 ∨
        fourBodyPoly2 m1 m2 m3 k13 k14 k23 k24 ≠ 0 ∨
        fourBodyPoly3 m1 m2 m3 k13 k14 k23 k24 ≠ 0 := by
      by_contra h; push Not at h
      exact hk (all_k_eq_one_of_polys_eq_zero hm1 hm2 hm3 hk13 hk14 hk23 hk24 h.1 h.2.1 h.2.2)
    have wrap (Q : Polynomial ℝ) (hQ : Q ≠ 0)
        (hQeval : ∀ x ρ12 ρ13 ρ23 : ℝ, x ≠ k13 → x ≠ k23 →
          fourBodySysMatrix m1 m2 m3 k13 k14 k23 k24 x *ᵥ ![ρ12, ρ13, ρ23, 1] = 0 → Q.eval x = 0) :
        ∃ P : Polynomial ℝ, P ≠ 0 ∧ ∀ x ρ12 ρ13 ρ23 : ℝ,
          fourBodySysMatrix m1 m2 m3 k13 k14 k23 k24 x *ᵥ ![ρ12, ρ13, ρ23, 1] = 0 → P.eval x = 0 :=
      ⟨(X - C k13) * (X - C k23) * Q,
        mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero k13) (X_sub_C_ne_zero k23)) hQ,
        fun x ρ12 ρ13 ρ23 hsol ↦ by
          by_cases hx13 : x = k13
          · simp [hx13]
          · by_cases hx23 : x = k23
            · simp [hx23]
            · simp [hQeval x ρ12 ρ13 ρ23 hx13 hx23 hsol]⟩
    rcases hnot_all with hQ1 | hQ2 | hQ3
    · exact wrap _ hQ1 fun x ρ12 ρ13 ρ23 hx13 hx23 hsol ↦
        (eval_fourBodyPolys_eq_zero hm3 hk13.ne' hk14.ne' hk23.ne' hk24.ne' hx13 hx23 hsol).1
    · exact wrap _ hQ2 fun x ρ12 ρ13 ρ23 hx13 hx23 hsol ↦
        (eval_fourBodyPolys_eq_zero hm3 hk13.ne' hk14.ne' hk23.ne' hk24.ne' hx13 hx23 hsol).2.1
    · exact wrap _ hQ3 fun x ρ12 ρ13 ρ23 hx13 hx23 hsol ↦
        (eval_fourBodyPolys_eq_zero hm3 hk13.ne' hk14.ne' hk23.ne' hk24.ne' hx13 hx23 hsol).2.2

/-- Homogeneous form of `exists_nonzero_poly_constraint_fourBody`: one fixed nonzero polynomial
$P \in \mathbb{R}[X]$ annihilates $x$ across all homogeneous solutions with $g_{34} \ne 0$. -/
theorem exists_nonzero_poly_constraint_fourBody_of_g23_ne_zero {m1 m2 m3 k13 k14 k23 k24 : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3)
    (hk13 : 0 < k13) (hk14 : 0 < k14) (hk23 : 0 < k23) (hk24 : 0 < k24) :
    ∃ P : Polynomial ℝ, P ≠ 0 ∧ ∀ x ρ12 ρ13 ρ23 g23 : ℝ, g23 ≠ 0 →
      fourBodySysMatrix m1 m2 m3 k13 k14 k23 k24 x *ᵥ ![ρ12, ρ13, ρ23, g23] = 0 → P.eval x = 0 := by
  obtain ⟨P, hP0, hP⟩ := exists_nonzero_poly_constraint_fourBody hm1 hm2 hm3 hk13 hk14 hk23 hk24
  exact ⟨P, hP0, fun x ρ12 ρ13 ρ23 g23 hg23 hsol ↦
    hP x (ρ12 / g23) (ρ13 / g23) (ρ23 / g23) (fourBodySysMatrix_mulVec_normalized hg23 hsol)⟩

end PolynomialElimination

/-! ### 4. Counterexamples for Section-4 typographical discrepancies -/

section ErrataCounterexamples

/-- **Counterexample 1 (`Unhinged8.tex:455`)**: on $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`),
there exist strictly positive masses $m$ with $m_4 = 1$, a collision-free configuration $q$ with
$\|q_0 - q_1\| = 1$, and velocities $v$ with $g_{ij} = 0$ for all $(i, j)$ such that
`coordGDdotRHS m q v 0 2` does not equal twice the printed second row of $A$ where $a_{22}$ uses
$m_1(1 - k_{23}^3)$ instead of $m_2(1 - k_{23}^3)$. -/
theorem errata_fourBody_a22_counterexample :
    ∃ (m : Fin 4 → ℝ) (q v : Fin 4 → EuclideanSpace ℝ (Fin 3)),
      (∀ i, 0 < m i) ∧ m 3 = 1 ∧ IsCollisionFree q ∧ ‖q 0 - q 1‖ = 1 ∧
      (∀ i j, coordG q v i j = 0) ∧
      let k13 := ‖q 0 - q 2‖⁻¹; let k14 := ‖q 0 - q 3‖⁻¹
      let k23 := ‖q 1 - q 2‖⁻¹; let x := ‖q 2 - q 3‖⁻¹
      coordGDdotRHS m q v 0 2 ≠
        2 * ((k23 ^ 3 - 1) * m 1 * coordRho q v 0 1 +
          (m 0 * (1 - k23 ^ 3) + k14 ^ 3 - x ^ 3) * coordRho q v 0 2 +
          (k23 ^ 3 - 1) * m 1 * coordRho q v 1 2 +
          ((3 / 4 : ℝ) * x ^ 5 * (k13⁻¹ ^ 2 - k14⁻¹ ^ 2) +
            k14 ^ 3 - (1 / 4 : ℝ) * x ^ 3) * coordG q v 2 3) := by
  let m : Fin 4 → ℝ := ![1, 2, 1, 1]
  let q : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![1, 0, 1],
      WithLp.toLp 2 ![0, 2, 0], WithLp.toLp 2 ![0, 0, 0]]
  let v : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 1, 0],
      WithLp.toLp 2 ![-2, 0, 0], WithLp.toLp 2 ![0, 0, 0]]
  have hm : ∀ i, 0 < m i := fun i ↦ by fin_cases i <;> simp [m]
  have hcf : IsCollisionFree q := by
    rw [isCollisionFree_iff]; intro a b hab heq
    have h0 : ‖q a - q b‖ ^ 2 = 0 := by rw [heq, sub_self, norm_zero]; norm_num
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h0
    fin_cases a <;> fin_cases b <;>
      first | exact hab rfl | (simp [q] at h0; done) | (simp [q] at h0; norm_num at h0)
  have hr01_sq : ‖q 0 - q 1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [q]
  have hr01 : ‖q 0 - q 1‖ = 1 := by nlinarith [norm_nonneg (q 0 - q 1)]
  have hg : ∀ i j, coordG q v i j = 0 := fun i j ↦ by
    rw [coordG_eq_inner, PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [q, v]
  refine ⟨m, q, v, hm, rfl, hcf, hr01, hg, ?_⟩
  dsimp only
  have hbridge := coordGDdotRHS_fourBody_eq_fourBodySysMatrix m q v hcf rfl hr01
    (hg 0 1) (hg 0 2) (hg 0 3) (hg 1 2) (hg 1 3) 1
  simp only [fourBodyFixedPairs_one] at hbridge; rw [hbridge]
  have hrho02 : coordRho q v 0 2 = -2 := by
    have hlast : (lastIdx 4 : Fin 4) = 3 := by rw [lastIdx_def]; rfl
    rw [coordRho_def, hlast, eVec_dotProduct_mulVec_eVec]
    simp [gramR_apply, PiLp.inner_apply, Fin.sum_univ_three, q, v]; norm_num
  have hr12_sq : ‖q 1 - q 2‖ ^ 2 = 6 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [q]; norm_num
  have hk23_ne : ‖q 1 - q 2‖⁻¹ ^ 3 ≠ 1 := fun hk1 ↦ by
    have hr1 : ‖q 1 - q 2‖ = 1 := inv_eq_one.mp (eq_of_pow_three_eq (by simpa using hk1))
    rw [hr1] at hr12_sq; norm_num at hr12_sq
  intro heq
  simp only [fourBodySysMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val, Fin.isValue, m] at heq
  have hdiff : (1 - ‖q 1 - q 2‖⁻¹ ^ 3) * coordRho q v 0 2 = 0 := by linarith
  rw [hrho02] at hdiff; exact hk23_ne (by linarith)

/-- **Counterexample 2 (`Unhinged8.tex:479-480`)**: there exist positive masses $m$ with $m_4 = 1$
and a genuine collision-free configuration $q$ in $\mathbb{R}^2$ satisfying $\|q_0 - q_1\| = 1$,
$x \ne k_{13}$, and $x \ne k_{23}$ for which the $2 \times 2$ submatrix in $(\rho_{13}, \rho_{23})$
of rows 2 and 4 of $A$ ($\ddot{g}_{13}, \ddot{g}_{23}$, 0-indexed rows 1 and 3) is singular,
whereas rows 3 and 5 ($\ddot{g}_{14}, \ddot{g}_{24}$, 0-indexed rows 2 and 4) have nonzero
determinant. -/
theorem errata_fourBody_rows24_singular_counterexample :
    ∃ (m : Fin 4 → ℝ) (q : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      (∀ i, 0 < m i) ∧ m 3 = 1 ∧ IsCollisionFree q ∧ ‖q 0 - q 1‖ = 1 ∧
      let k13 := ‖q 0 - q 2‖⁻¹; let k14 := ‖q 0 - q 3‖⁻¹
      let k23 := ‖q 1 - q 2‖⁻¹; let k24 := ‖q 1 - q 3‖⁻¹; let x := ‖q 2 - q 3‖⁻¹
      let A := fourBodySysMatrix (m 0) (m 1) (m 2) k13 k14 k23 k24 x
      x ≠ k13 ∧ x ≠ k23 ∧
        (A.submatrix ![1, 3] ![1, 2]).det = 0 ∧ (A.submatrix ![2, 4] ![1, 2]).det ≠ 0 := by
  let m : Fin 4 → ℝ := ![1, 1, 1, 1]
  let q : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![-(1 / 2 : ℝ), 0], WithLp.toLp 2 ![1 / 2, 0],
      WithLp.toLp 2 ![0, -(1 / 6 : ℝ)], WithLp.toLp 2 ![0, 2 / 3]]
  have hm : ∀ i, 0 < m i := fun i ↦ by fin_cases i <;> simp [m]
  have hsq01 : ‖q 0 - q 1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [q]; norm_num
  have hsq02 : ‖q 0 - q 2‖ ^ 2 = 10 / 36 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [q]; norm_num
  have hsq12 : ‖q 1 - q 2‖ ^ 2 = 10 / 36 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [q]; norm_num
  have hsq03 : ‖q 0 - q 3‖ ^ 2 = 25 / 36 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [q]; norm_num
  have hsq13 : ‖q 1 - q 3‖ ^ 2 = 25 / 36 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [q]; norm_num
  have hsq23 : ‖q 2 - q 3‖ ^ 2 = 25 / 36 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [q]; norm_num
  have hcf : IsCollisionFree q := by
    rw [isCollisionFree_iff]; intro a b hab heq
    have h0 : ‖q a - q b‖ ^ 2 = 0 := by rw [heq, sub_self, norm_zero]; norm_num
    rcases (by decide : ∀ s : Fin 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) a with
        rfl | rfl | rfl | rfl <;>
      rcases (by decide : ∀ s : Fin 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) b with
        rfl | rfl | rfl | rfl <;>
      first | exact hab rfl | (rw [norm_sub_rev] at h0; linarith) | linarith
  have hr01 : ‖q 0 - q 1‖ = 1 := by nlinarith [norm_nonneg (q 0 - q 1)]
  have h02_eq : ‖q 0 - q 2‖ = ‖q 1 - q 2‖ := by
    nlinarith [norm_nonneg (q 0 - q 2), norm_nonneg (q 1 - q 2)]
  have h03_eq : ‖q 0 - q 3‖ = ‖q 2 - q 3‖ := by
    nlinarith [norm_nonneg (q 0 - q 3), norm_nonneg (q 2 - q 3)]
  have h13_eq : ‖q 1 - q 3‖ = ‖q 2 - q 3‖ := by
    nlinarith [norm_nonneg (q 1 - q 3), norm_nonneg (q 2 - q 3)]
  have hx13 : ‖q 2 - q 3‖⁻¹ ≠ ‖q 0 - q 2‖⁻¹ := fun h ↦ by
    have heq := inv_inj.mp h
    have : ‖q 2 - q 3‖ ^ 2 = ‖q 0 - q 2‖ ^ 2 := by rw [heq]
    linarith
  have hx23 : ‖q 2 - q 3‖⁻¹ ≠ ‖q 1 - q 2‖⁻¹ := h02_eq ▸ hx13
  refine ⟨m, q, hm, rfl, hcf, hr01, hx13, hx23, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, fourBodySysMatrix_def, Matrix.of_apply,
      Matrix.cons_val, Fin.isValue, m, h02_eq, h03_eq, h13_eq]
    ring
  · rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, fourBodySysMatrix_def, Matrix.of_apply,
      Matrix.cons_val, Fin.isValue, m, h02_eq]
    have hpow := sub_ne_zero.mpr (pow_three_ne_of_ne hx23)
    have hdet_eq :
        (1 * (‖q 2 - q 3‖⁻¹ ^ 3 - ‖q 1 - q 2‖⁻¹ ^ 3)) *
            (1 * (‖q 2 - q 3‖⁻¹ ^ 3 - ‖q 1 - q 2‖⁻¹ ^ 3)) - 0 * 0 =
          (‖q 2 - q 3‖⁻¹ ^ 3 - ‖q 1 - q 2‖⁻¹ ^ 3) ^ 2 := by ring
    rw [hdet_eq]
    exact pow_ne_zero 2 hpow

/-- **Counterexample 3 (`Unhinged8.tex:488`)**: there exists a genuine collision-free
configuration $q$ in $\mathbb{R}^3$ with the five fixed distances equal to $1$ and $x = r_{34}^{-1}$
satisfying $5x^3 = 2$, and no $x \in \mathbb{R}$ with $5x^3 = 2$ solves `fourBodySysMatrix` when
$m_1 = m_2 = m_3 = 1$ and $k_{13} = k_{14} = k_{23} = k_{24} = 1$. -/
theorem errata_fourBody_all_one_five_x3_eq_two_counterexample :
    (∃ q : Fin 4 → EuclideanSpace ℝ (Fin 3),
      IsCollisionFree q ∧ ‖q 0 - q 1‖ = 1 ∧ ‖q 0 - q 2‖ = 1 ∧ ‖q 0 - q 3‖ = 1 ∧
      ‖q 1 - q 2‖ = 1 ∧ ‖q 1 - q 3‖ = 1 ∧ 5 * (‖q 2 - q 3‖⁻¹) ^ 3 = 2) ∧
      ∀ x ρ12 ρ13 ρ23 : ℝ, 5 * x ^ 3 = 2 →
        fourBodySysMatrix 1 1 1 1 1 1 1 x *ᵥ ![ρ12, ρ13, ρ23, 1] ≠ 0 := by
  refine ⟨?_, fun x ρ12 ρ13 ρ23 hx hsol ↦ ?_⟩
  · let s3 : ℝ := Real.sqrt 3
    have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    let q : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 3) := fun u ↦
      ![WithLp.toLp 2 ![-(1 / 2 : ℝ), 0, 0], WithLp.toLp 2 ![1 / 2, 0, 0],
        WithLp.toLp 2 ![0, s3 / 2, 0], WithLp.toLp 2 ![0, u, Real.sqrt (3 / 4 - u ^ 2)]]
    let f : ℝ → ℝ := fun u ↦ 5 * (‖q u 2 - q u 3‖⁻¹) ^ 3
    have hsq23 : ∀ u ∈ Set.Icc (-(s3 / 2)) 0, ‖q u 2 - q u 3‖ ^ 2 = 3 / 2 - s3 * u := by
      intro u hu
      have hu2 : u ^ 2 ≤ 3 / 4 := by nlinarith [hu.1, hu.2, hs3_sq]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [q, Real.sq_sqrt (by linarith : 0 ≤ 3 / 4 - u ^ 2)]; linarith [hs3_sq]
    have hpos23 : ∀ u ∈ Set.Icc (-(s3 / 2)) 0, 0 < ‖q u 2 - q u 3‖ := fun u hu ↦ by
      have hsq : 0 < ‖q u 2 - q u 3‖ ^ 2 := by
        rw [hsq23 u hu]; nlinarith [hu.2, hs3_pos]
      exact lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by rw [← h0] at hsq; norm_num at hsq
    have hcont_d : ContinuousOn (fun u ↦ ‖q u 2 - q u 3‖) (Set.Icc (-(s3 / 2)) 0) := by
      refine Continuous.continuousOn ?_
      have hq3 : Continuous (fun u : ℝ ↦ q u 3) := by
        change Continuous (fun u : ℝ ↦ WithLp.toLp 2 ![0, u, Real.sqrt (3 / 4 - u ^ 2)])
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
        rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl | rfl | rfl <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
      exact (continuous_const.sub hq3).norm
    have hcont : ContinuousOn f (Set.Icc (-(s3 / 2)) 0) :=
      ((hcont_d.inv₀ fun u hu ↦ (hpos23 u hu).ne').pow 3).const_mul 5
    have hlo : f (-(s3 / 2)) ≤ 2 := by
      have h3 : ‖q (-(s3 / 2)) 2 - q (-(s3 / 2)) 3‖ = s3 := by
        have hsq : ‖q (-(s3 / 2)) 2 - q (-(s3 / 2)) 3‖ ^ 2 = s3 ^ 2 := by
          rw [hsq23 _ ⟨le_rfl, by linarith⟩, hs3_sq]; linarith [hs3_sq]
        nlinarith [norm_nonneg (q (-(s3 / 2)) 2 - q (-(s3 / 2)) 3), hs3_pos]
      have hnum : 5 * (s3⁻¹) ^ 3 ≤ 2 ↔ 5 ≤ 2 * s3 ^ 3 := by
        rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hs3_pos 3)]
      dsimp only [f]; rw [h3, hnum]
      nlinarith [sq_nonneg (s3 - 3 / 2), hs3_sq, hs3_pos]
    have hhi : 2 ≤ f 0 := by
      have h0sq : ‖q 0 2 - q 0 3‖ ^ 2 = 3 / 2 := by
        rw [hsq23 0 ⟨by linarith, le_rfl⟩]; ring
      have hpos := hpos23 0 ⟨by linarith, le_rfl⟩
      have hnum : 2 ≤ 5 * (‖q 0 2 - q 0 3‖⁻¹) ^ 3 ↔
          2 * ‖q 0 2 - q 0 3‖ ^ 3 ≤ 5 := by
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos 3)]
      dsimp only [f]; rw [hnum]
      have hcube_sq : (2 * ‖q 0 2 - q 0 3‖ ^ 3) ^ 2 < 5 ^ 2 := by
        calc (2 * ‖q 0 2 - q 0 3‖ ^ 3) ^ 2 = 4 * (‖q 0 2 - q 0 3‖ ^ 2) ^ 3 := by ring
          _ = 4 * (3 / 2) ^ 3 := by rw [h0sq]
          _ < 5 ^ 2 := by norm_num
      nlinarith [pow_pos hpos 3]
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc (by linarith : -(s3 / 2) ≤ 0) hcont ⟨hlo, hhi⟩
    have h01 : ‖q u 0 - q u 1‖ = 1 := by
      have hsq : ‖q u 0 - q u 1‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [q]; norm_num
      nlinarith [norm_nonneg (q u 0 - q u 1)]
    have h02 : ‖q u 0 - q u 2‖ = 1 := by
      have hsq : ‖q u 0 - q u 2‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [q]; linarith [hs3_sq]
      nlinarith [norm_nonneg (q u 0 - q u 2)]
    have h12 : ‖q u 1 - q u 2‖ = 1 := by
      have hsq : ‖q u 1 - q u 2‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [q]; linarith [hs3_sq]
      nlinarith [norm_nonneg (q u 1 - q u 2)]
    have hu2 : u ^ 2 ≤ 3 / 4 := by nlinarith [hu.1, hu.2, hs3_sq]
    have h03 : ‖q u 0 - q u 3‖ = 1 := by
      have hsq : ‖q u 0 - q u 3‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp [q, Real.sq_sqrt (by linarith : 0 ≤ 3 / 4 - u ^ 2)]; ring
      nlinarith [norm_nonneg (q u 0 - q u 3)]
    have h13 : ‖q u 1 - q u 3‖ = 1 := by
      have hsq : ‖q u 1 - q u 3‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp [q, Real.sq_sqrt (by linarith : 0 ≤ 3 / 4 - u ^ 2)]; ring
      nlinarith [norm_nonneg (q u 1 - q u 3)]
    have hcf : IsCollisionFree (q u) := by
      rw [isCollisionFree_iff]; intro a b hab heq
      have h0 : ‖q u a - q u b‖ = 0 := by rw [heq, sub_self, norm_zero]
      have h23ne := (hpos23 u hu).ne'
      rcases (by decide : ∀ s : Fin 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) a with
          rfl | rfl | rfl | rfl <;>
        rcases (by decide : ∀ s : Fin 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) b with
          rfl | rfl | rfl | rfl <;>
        first
        | exact hab rfl | (rw [norm_sub_rev] at h0; linarith)
        | exact h23ne h0 | exact h23ne ((norm_sub_rev _ _).trans h0) | linarith
    exact ⟨q u, hcf, h01, h02, h03, h12, h13, hfu⟩
  · linarith [fourBody_all_one_eq_four (by norm_num) hsol]

end ErrataCounterexamples

end Papers.arxiv_2407_17812
