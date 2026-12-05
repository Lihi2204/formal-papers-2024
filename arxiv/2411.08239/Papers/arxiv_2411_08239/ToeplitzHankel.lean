module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanling Deng, "Exact Eigenvalues and
   Eigenvectors for Some n-Dimensional Matrices", arXiv:2411.08239,
   https://arxiv.org/abs/2411.08239. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08239.GhostFolding
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Exact Eigenpairs for Symmetric, Non-Persymmetric Toeplitz-Plus-Hankel Matrices

This module formalizes Section 2.1 of Quanling Deng, *Exact Eigenvalues and Eigenvectors for Some
n-Dimensional Matrices* (`arXiv:2411.08239`), establishing closed-form generalized eigenpairs,
eigenvector bases, and eigenvalue exhaustiveness for three families of symmetric, non-persymmetric
Toeplitz-plus-Hankel matrix pencils `(A, B)`:

- **Set 1 (Theorem 2.1, `\ref{thm:set1}`, `\eqref{eq:set1}`)**:
  `A = T^{(\alpha, m)} - H^{(\alpha, m)}`, `B = T^{(\beta, m)} - H^{(\beta, m)}`.
- **Set 2 (Corollary 2.2, `\ref{thm:set2}`, `\eqref{eq:set2}`)**:
  `A = T^{(\alpha, m)} - G^{(\alpha, m)}`, `B = T^{(\beta, m)} - G^{(\beta, m)}`, where
  `G^{(\xi, m)}` is the anti-diagonal transpose `antiHankelSet2`.
- **Mixed Dirichlet-Neumann Remark (repaired `\eqref{eq:h2}` and `\eqref{eq:set22}`)**:
  `A = T^{(\alpha, m)} + H_{\mathrm{mix}}^{(\alpha, m)}`,
  `B = T^{(\beta, m)} + H_{\mathrm{mix}}^{(\beta, m)}`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2411_08239.eigValSet1`, `Papers.arxiv_2411_08239.eigVecSet1`,
  `Papers.arxiv_2411_08239.eigBasisSet1`, `Papers.arxiv_2411_08239.thm_set1`,
  `Papers.arxiv_2411_08239.mem_range_eigValSet1_of_mulVec_eq`.
* `Papers.arxiv_2411_08239.eigVecSet2`, `Papers.arxiv_2411_08239.eigBasisSet2`,
  `Papers.arxiv_2411_08239.thm_set2`,
  `Papers.arxiv_2411_08239.mem_range_eigValSet2_of_mulVec_eq`.
* `Papers.arxiv_2411_08239.eigValSetMixed`, `Papers.arxiv_2411_08239.eigVecSetMixed`,
  `Papers.arxiv_2411_08239.eigBasisSetMixed`, `Papers.arxiv_2411_08239.remark_setMixed`,
  `Papers.arxiv_2411_08239.mem_range_eigValSetMixed_of_mulVec_eq`.

## Source correspondence

Corresponds to Section 2.1 (`\ref{thm:set1}`, `\ref{thm:set2}`, and the Remark surrounding
`\eqref{eq:h2}` and `\eqref{eq:set22}`) of `gmevp.tex` (`arXiv:2411.08239`).

## Formalization Notes

For the Section 2.1 mixed Dirichlet-Neumann Remark, `remark_setMixed` uses the ghost-reflection
Hankel matrix `hankelSetMixed` and the matching half-integer eigenvalue frequency
`(j + 1/2) * π / n` in `eigValSetMixed`, repairing the indexing offset in literal `\eqref{eq:h2}`
and the unshifted frequency `j * π / n` printed in literal `\eqref{eq:set22}`.
-/

public section

namespace Papers.arxiv_2411_08239

/-! ### 1. Shared Generalized Eigenpair and Basis Exhaustiveness Helpers -/

section Helpers

private lemma linearIndependent_smul_of_ne_zero {n : ℕ} {C : ℂ} (hC : C ≠ 0)
    {v : Fin n → Fin n → ℂ} (hv : LinearIndependent ℂ v) :
    LinearIndependent ℂ (fun j ↦ C • v j) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro c hc j
  have hsum : (∑ i : Fin n, (c i * C) • v i) = 0 := by
    simpa [smul_smul] using hc
  exact (mul_eq_zero.mp (hv (fun i ↦ c i * C) hsum j)).resolve_right hC

private lemma mulVec_eq_div_smul_mulVec {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    {v : Fin n → ℂ} {num den C : ℂ} (hden : den ≠ 0)
    (hA : Matrix.mulVec A v = num • v) (hB : Matrix.mulVec B v = den • v) :
    Matrix.mulVec A (C • v) = (num / den) • Matrix.mulVec B (C • v) := by
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hA, hB, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp

private lemma hasEigenvector_inv_mul_of_mulVec_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hB : IsUnit B) {x : Fin n → ℂ} (hx : x ≠ 0) {μ : ℂ}
    (heq : Matrix.mulVec A x = μ • Matrix.mulVec B x) :
    Module.End.HasEigenvector (Matrix.mulVecLin (B⁻¹ * A)) μ x := by
  rw [Module.End.hasEigenvector_iff]
  refine ⟨?_, hx⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, heq,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det B).mp hB), Matrix.one_mulVec]

private lemma mem_range_of_basis_genEigenvector {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hB : IsUnit B) (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (lam : Fin n → ℂ)
    (hb : ∀ j : Fin n, Matrix.mulVec A (b j) = lam j • Matrix.mulVec B (b j))
    {μ : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0) (heq : Matrix.mulVec A v = μ • Matrix.mulVec B v) :
    μ ∈ Set.range lam := by
  let c : Fin n → ℂ := b.repr v
  have hv_repr : v = ∑ j : Fin n, c j • b j := by
    simp [c]
  have hc_ne : ∃ j₀ : Fin n, c j₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    rw [hv_repr]
    simp [h]
  rcases hc_ne with ⟨j₀, hj₀⟩
  have hBmul : Matrix.mulVec B (∑ j : Fin n, (c j * (lam j - μ)) • b j) = 0 := by
    have hA : Matrix.mulVec A v = ∑ j : Fin n, (c j * lam j) • Matrix.mulVec B (b j) := by
      calc
        Matrix.mulVec A v = Matrix.mulVec A (∑ j : Fin n, c j • b j) := by rw [hv_repr]
        _ = ∑ j : Fin n, c j • Matrix.mulVec A (b j) := by
          simp_rw [← Matrix.mulVecLin_apply, map_sum, map_smul]
        _ = ∑ j : Fin n, (c j * lam j) • Matrix.mulVec B (b j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hb j, smul_smul]
    have hB' : μ • Matrix.mulVec B v = ∑ j : Fin n, (c j * μ) • Matrix.mulVec B (b j) := by
      calc
        μ • Matrix.mulVec B v = μ • Matrix.mulVec B (∑ j : Fin n, c j • b j) := by rw [hv_repr]
        _ = ∑ j : Fin n, (μ * c j) • Matrix.mulVec B (b j) := by
          simp_rw [← Matrix.mulVecLin_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
        _ = ∑ j : Fin n, (c j * μ) • Matrix.mulVec B (b j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_comm]
    calc
      Matrix.mulVec B (∑ j : Fin n, (c j * (lam j - μ)) • b j)
          = ∑ j : Fin n, (c j * (lam j - μ)) • Matrix.mulVec B (b j) := by
            simp_rw [← Matrix.mulVecLin_apply, map_sum, map_smul]
      _ = ∑ j : Fin n, (c j * lam j) • Matrix.mulVec B (b j) -
            ∑ j : Fin n, (c j * μ) • Matrix.mulVec B (b j) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← sub_smul, mul_sub]
      _ = Matrix.mulVec A v - μ • Matrix.mulVec B v := by rw [← hA, ← hB']
      _ = 0 := sub_eq_zero.mpr heq
  have hsum0 : ∑ j : Fin n, (c j * (lam j - μ)) • b j = 0 := by
    calc
      ∑ j : Fin n, (c j * (lam j - μ)) • b j
          = Matrix.mulVec (1 : Matrix (Fin n) (Fin n) ℂ)
              (∑ j : Fin n, (c j * (lam j - μ)) • b j) := (Matrix.one_mulVec _).symm
      _ = Matrix.mulVec (B⁻¹ * B) (∑ j : Fin n, (c j * (lam j - μ)) • b j) := by
            rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det B).mp hB)]
      _ = Matrix.mulVec B⁻¹ (Matrix.mulVec B (∑ j : Fin n, (c j * (lam j - μ)) • b j)) :=
            (Matrix.mulVec_mulVec _ B⁻¹ B).symm
      _ = Matrix.mulVec B⁻¹ 0 := by rw [hBmul]
      _ = 0 := Matrix.mulVec_zero B⁻¹
  have hcoeff : c j₀ * (lam j₀ - μ) = 0 :=
    (Fintype.linearIndependent_iff.mp b.linearIndependent) (fun j ↦ c j * (lam j - μ)) hsum0 j₀
  have hdiff : lam j₀ - μ = 0 := (mul_eq_zero.mp hcoeff).resolve_left hj₀
  exact ⟨j₀, sub_eq_zero.mp hdiff⟩

end Helpers

/-! ### 2. Theorem 2.1: Exact Eigenpairs for Set 1 -/

section Set1

/-- Exact generalized eigenvalue `λ_j` for Set 1 (Theorem 2.1, `\eqref{eq:set1}`) and Set 2
(Corollary 2.2, `\eqref{eq:set2}`), using 0-based `j : Fin n`. -/
noncomputable def eigValSet1 (n m : ℕ) (α β : ℕ → ℂ) (j : Fin n) : ℂ :=
  (α 0 + 2 * ∑ l ∈ Finset.Icc 1 m, α l *
    (Real.cos ((l : ℝ) * (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1 / 2))) : ℂ)) /
  (β 0 + 2 * ∑ l ∈ Finset.Icc 1 m, β l *
    (Real.cos ((l : ℝ) * (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1 / 2))) : ℂ))

/-- Definitional expansion of `eigValSet1`. -/
theorem eigValSet1_def (n m : ℕ) (α β : ℕ → ℂ) (j : Fin n) :
    eigValSet1 n m α β j =
      (α 0 + 2 * ∑ l ∈ Finset.Icc 1 m, α l *
        (Real.cos ((l : ℝ) * (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1 / 2))) : ℂ)) /
      (β 0 + 2 * ∑ l ∈ Finset.Icc 1 m, β l *
        (Real.cos ((l : ℝ) * (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1 / 2))) : ℂ)) :=
  (rfl)

/-- Exact generalized eigenvector `x_j` for Set 1 (Theorem 2.1, `\eqref{eq:set1}`), scaled by
`C : ℂ`, using 0-based `j : Fin n`. -/
noncomputable def eigVecSet1 (n : ℕ) (C : ℂ) (j : Fin n) : Fin n → ℂ :=
  C • (Complex.ofReal ∘ modeSet1 n j)

/-- Definitional expansion of `eigVecSet1`. -/
theorem eigVecSet1_def (n : ℕ) (C : ℂ) (j : Fin n) :
    eigVecSet1 n C j = C • (Complex.ofReal ∘ modeSet1 n j) :=
  (rfl)

/-- Component formula for `eigVecSet1`. -/
@[simp, grind =]
theorem eigVecSet1_apply (n : ℕ) (C : ℂ) (j k : Fin n) :
    eigVecSet1 n C j k =
      C * Complex.sin (((j.1 : ℂ) + 1) * (Real.pi : ℂ) * ((k.1 : ℂ) + 2⁻¹) /
        ((n : ℂ) + 2⁻¹)) := by
  simp [eigVecSet1_def]

/-- Every Set 1 eigenvector `eigVecSet1 n C j` is nonzero whenever `C ≠ 0`. -/
theorem eigVecSet1_ne_zero {n : ℕ} {C : ℂ} (hC : C ≠ 0) (j : Fin n) : eigVecSet1 n C j ≠ 0 := by
  rw [eigVecSet1_def]
  exact smul_ne_zero hC (ofReal_comp_modeSet1_ne_zero n j)

/-- Linear independence of the Set 1 eigenvector family `{eigVecSet1 n C j}` for `C ≠ 0`. -/
theorem linearIndependent_eigVecSet1 {n : ℕ} {C : ℂ} (hC : C ≠ 0) :
    LinearIndependent ℂ (eigVecSet1 n C) := by
  have hfun : eigVecSet1 n C = fun j ↦ C • (Complex.ofReal ∘ modeSet1 n j) :=
    funext (eigVecSet1_def n C)
  rw [hfun]
  exact linearIndependent_smul_of_ne_zero hC (linearIndependent_ofReal_modeSet1 n)

/-- Basis of `Fin n → ℂ` formed by the Set 1 eigenvectors `eigVecSet1 n C` for `C ≠ 0`. -/
noncomputable def eigBasisSet1 {n : ℕ} {C : ℂ} (hC : C ≠ 0) :
    Module.Basis (Fin n) ℂ (Fin n → ℂ) := by
  classical
  exact basisOfPiSpaceOfLinearIndependent (linearIndependent_eigVecSet1 hC)

/-- Coercion of `eigBasisSet1` to a family of vectors equals `eigVecSet1 n C`. -/
@[simp]
theorem coe_eigBasisSet1 {n : ℕ} {C : ℂ} (hC : C ≠ 0) :
    ⇑(eigBasisSet1 hC) = eigVecSet1 n C := by
  classical
  rw [eigBasisSet1]
  exact coe_basisOfPiSpaceOfLinearIndependent (linearIndependent_eigVecSet1 hC)

/-- **Theorem 2.1 (`thm:set1`, `\eqref{eq:set1}`)**: for `n ≥ 2`, `1 ≤ m ≤ n - 1`, and
invertible `B = T^{(\beta, m)} - H^{(\beta, m)}`, each `(eigValSet1 n m α β j, eigVecSet1 n C j)`
with `C ≠ 0` is a generalized eigenpair of `(T^{(\alpha, m)} - H^{(\alpha, m)}, B)` and an
ordinary eigenpair of `B⁻¹ * (T^{(\alpha, m)} - H^{(\alpha, m)})`. -/
theorem thm_set1 (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m ∧ m ≤ n - 1) (α β : ℕ → ℂ)
    (hB : IsUnit (symmBandedToeplitz n m β - hankelSet1 n m β)) {C : ℂ} (hC : C ≠ 0)
    (j : Fin n) :
    Matrix.mulVec (symmBandedToeplitz n m α - hankelSet1 n m α) (eigVecSet1 n C j) =
      eigValSet1 n m α β j •
        Matrix.mulVec (symmBandedToeplitz n m β - hankelSet1 n m β) (eigVecSet1 n C j) ∧
    eigVecSet1 n C j ≠ 0 ∧
    Module.End.HasEigenvector
      (Matrix.mulVecLin
        ((symmBandedToeplitz n m β - hankelSet1 n m β)⁻¹ *
          (symmBandedToeplitz n m α - hankelSet1 n m α)))
      (eigValSet1 n m α β j) (eigVecSet1 n C j) := by
  have hm_lt : m < n := Nat.lt_of_le_sub_one (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) hm.2
  have hm_le : m ≤ n := hm_lt.le
  have hmul :
      Matrix.mulVec (symmBandedToeplitz n m α - hankelSet1 n m α) (eigVecSet1 n C j) =
        eigValSet1 n m α β j •
          Matrix.mulVec (symmBandedToeplitz n m β - hankelSet1 n m β) (eigVecSet1 n C j) := by
    rw [eigVecSet1_def, eigValSet1_def]
    exact mulVec_eq_div_smul_mulVec _ _
      (eigValSet1_denom_ne_zero hm_le hB j)
      (symmBandedToeplitz_sub_hankelSet1_mulVec hm_le α j)
      (symmBandedToeplitz_sub_hankelSet1_mulVec hm_le β j)
  have hne : eigVecSet1 n C j ≠ 0 := eigVecSet1_ne_zero hC j
  exact ⟨hmul, hne, hasEigenvector_inv_mul_of_mulVec_eq hB hne hmul⟩

/-- Exhaustiveness for Set 1: every generalized eigenvalue `μ` of
`(T^{(\alpha, m)} - H^{(\alpha, m)}, T^{(\beta, m)} - H^{(\beta, m)})` with a nonzero
eigenvector lies in `Set.range (eigValSet1 n m α β)`. -/
theorem mem_range_eigValSet1_of_mulVec_eq (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m ∧ m ≤ n - 1)
    (α β : ℕ → ℂ) (hB : IsUnit (symmBandedToeplitz n m β - hankelSet1 n m β))
    {μ : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0)
    (heq : Matrix.mulVec (symmBandedToeplitz n m α - hankelSet1 n m α) v =
      μ • Matrix.mulVec (symmBandedToeplitz n m β - hankelSet1 n m β) v) :
    μ ∈ Set.range (eigValSet1 n m α β) := by
  refine mem_range_of_basis_genEigenvector hB (eigBasisSet1 (n := n) one_ne_zero)
    (eigValSet1 n m α β) (fun j ↦ ?_) hv heq
  rw [coe_eigBasisSet1]
  exact (thm_set1 n m hn hm α β hB one_ne_zero j).1

end Set1

/-! ### 3. Corollary 2.2: Exact Eigenpairs for Set 2 -/

section Set2

/-- Exact generalized eigenvector `x_j` for Set 2 (Corollary 2.2, `\eqref{eq:set2}`), scaled by
`C : ℂ`, using 0-based `j : Fin n`. -/
noncomputable def eigVecSet2 (n : ℕ) (C : ℂ) (j : Fin n) : Fin n → ℂ :=
  C • (Complex.ofReal ∘ modeSet2 n j)

/-- Definitional expansion of `eigVecSet2`. -/
theorem eigVecSet2_def (n : ℕ) (C : ℂ) (j : Fin n) :
    eigVecSet2 n C j = C • (Complex.ofReal ∘ modeSet2 n j) :=
  (rfl)

/-- Component formula for `eigVecSet2`. -/
@[simp, grind =]
theorem eigVecSet2_apply (n : ℕ) (C : ℂ) (j k : Fin n) :
    eigVecSet2 n C j k =
      C * Complex.sin (((j.1 : ℂ) + 1) * (Real.pi : ℂ) * ((n : ℂ) - (k.1 : ℂ) - 2⁻¹) /
        ((n : ℂ) + 2⁻¹)) := by
  simp [eigVecSet2_def]

/-- Every Set 2 eigenvector `eigVecSet2 n C j` is nonzero whenever `C ≠ 0`. -/
theorem eigVecSet2_ne_zero {n : ℕ} {C : ℂ} (hC : C ≠ 0) (j : Fin n) : eigVecSet2 n C j ≠ 0 := by
  rw [eigVecSet2_def]
  exact smul_ne_zero hC (ofReal_comp_modeSet2_ne_zero n j)

/-- Linear independence of the Set 2 eigenvector family `{eigVecSet2 n C j}` for `C ≠ 0`. -/
theorem linearIndependent_eigVecSet2 {n : ℕ} {C : ℂ} (hC : C ≠ 0) :
    LinearIndependent ℂ (eigVecSet2 n C) := by
  have hfun : eigVecSet2 n C = fun j ↦ C • (Complex.ofReal ∘ modeSet2 n j) :=
    funext (eigVecSet2_def n C)
  rw [hfun]
  exact linearIndependent_smul_of_ne_zero hC (linearIndependent_ofReal_modeSet2 n)

/-- Basis of `Fin n → ℂ` formed by the Set 2 eigenvectors `eigVecSet2 n C` for `C ≠ 0`. -/
noncomputable def eigBasisSet2 {n : ℕ} {C : ℂ} (hC : C ≠ 0) :
    Module.Basis (Fin n) ℂ (Fin n → ℂ) := by
  classical
  exact basisOfPiSpaceOfLinearIndependent (linearIndependent_eigVecSet2 hC)

/-- Coercion of `eigBasisSet2` to a family of vectors equals `eigVecSet2 n C`. -/
@[simp]
theorem coe_eigBasisSet2 {n : ℕ} {C : ℂ} (hC : C ≠ 0) :
    ⇑(eigBasisSet2 hC) = eigVecSet2 n C := by
  classical
  rw [eigBasisSet2]
  exact coe_basisOfPiSpaceOfLinearIndependent (linearIndependent_eigVecSet2 hC)

/-- **Corollary 2.2 (`thm:set2`, `\eqref{eq:set2}`)**: for `n ≥ 2`, `1 ≤ m ≤ n - 1`, and
invertible `B = T^{(\beta, m)} - G^{(\beta, m)}` (where `G = antiHankelSet2`), each
`(eigValSet1 n m α β j, eigVecSet2 n C j)` with `C ≠ 0` is a generalized eigenpair of
`(T^{(\alpha, m)} - G^{(\alpha, m)}, B)` and an ordinary eigenpair of
`B⁻¹ * (T^{(\alpha, m)} - G^{(\alpha, m)})`. -/
theorem thm_set2 (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m ∧ m ≤ n - 1) (α β : ℕ → ℂ)
    (hB : IsUnit (symmBandedToeplitz n m β - antiHankelSet2 n m β)) {C : ℂ} (hC : C ≠ 0)
    (j : Fin n) :
    Matrix.mulVec (symmBandedToeplitz n m α - antiHankelSet2 n m α) (eigVecSet2 n C j) =
      eigValSet1 n m α β j •
        Matrix.mulVec (symmBandedToeplitz n m β - antiHankelSet2 n m β) (eigVecSet2 n C j) ∧
    eigVecSet2 n C j ≠ 0 ∧
    Module.End.HasEigenvector
      (Matrix.mulVecLin
        ((symmBandedToeplitz n m β - antiHankelSet2 n m β)⁻¹ *
          (symmBandedToeplitz n m α - antiHankelSet2 n m α)))
      (eigValSet1 n m α β j) (eigVecSet2 n C j) := by
  have hm_lt : m < n := Nat.lt_of_le_sub_one (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) hm.2
  have hm_le : m ≤ n := hm_lt.le
  have hmul :
      Matrix.mulVec (symmBandedToeplitz n m α - antiHankelSet2 n m α) (eigVecSet2 n C j) =
        eigValSet1 n m α β j •
          Matrix.mulVec (symmBandedToeplitz n m β - antiHankelSet2 n m β)
            (eigVecSet2 n C j) := by
    rw [eigVecSet2_def, eigValSet1_def]
    exact mulVec_eq_div_smul_mulVec _ _
      (eigValSet2_denom_ne_zero hm_le hB j)
      (symmBandedToeplitz_sub_antiHankelSet2_mulVec hm_le α j)
      (symmBandedToeplitz_sub_antiHankelSet2_mulVec hm_le β j)
  have hne : eigVecSet2 n C j ≠ 0 := eigVecSet2_ne_zero hC j
  exact ⟨hmul, hne, hasEigenvector_inv_mul_of_mulVec_eq hB hne hmul⟩

/-- Exhaustiveness for Set 2: every generalized eigenvalue `μ` of
`(T^{(\alpha, m)} - G^{(\alpha, m)}, T^{(\beta, m)} - G^{(\beta, m)})` with a nonzero
eigenvector lies in `Set.range (eigValSet1 n m α β)`. -/
theorem mem_range_eigValSet2_of_mulVec_eq (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m ∧ m ≤ n - 1)
    (α β : ℕ → ℂ) (hB : IsUnit (symmBandedToeplitz n m β - antiHankelSet2 n m β))
    {μ : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0)
    (heq : Matrix.mulVec (symmBandedToeplitz n m α - antiHankelSet2 n m α) v =
      μ • Matrix.mulVec (symmBandedToeplitz n m β - antiHankelSet2 n m β) v) :
    μ ∈ Set.range (eigValSet1 n m α β) := by
  refine mem_range_of_basis_genEigenvector hB (eigBasisSet2 (n := n) one_ne_zero)
    (eigValSet1 n m α β) (fun j ↦ ?_) hv heq
  rw [coe_eigBasisSet2]
  exact (thm_set2 n m hn hm α β hB one_ne_zero j).1

end Set2

/-! ### 4. Repaired Section 2.1 Remark: Mixed Dirichlet-Neumann Boundary Conditions -/

section SetMixed

/-- Exact generalized eigenvalue `λ_j` for the repaired mixed Dirichlet-Neumann case in the
Section 2.1 Remark (using frequency `(j + 1/2) * π / n` for 0-based `j : Fin n`). -/
noncomputable def eigValSetMixed (n m : ℕ) (α β : ℕ → ℂ) (j : Fin n) : ℂ :=
  (α 0 + 2 * ∑ l ∈ Finset.Icc 1 m, α l *
    (Real.cos ((l : ℝ) * (((j.1 : ℝ) + 1 / 2) * Real.pi / (n : ℝ))) : ℂ)) /
  (β 0 + 2 * ∑ l ∈ Finset.Icc 1 m, β l *
    (Real.cos ((l : ℝ) * (((j.1 : ℝ) + 1 / 2) * Real.pi / (n : ℝ))) : ℂ))

/-- Definitional expansion of `eigValSetMixed`. -/
theorem eigValSetMixed_def (n m : ℕ) (α β : ℕ → ℂ) (j : Fin n) :
    eigValSetMixed n m α β j =
      (α 0 + 2 * ∑ l ∈ Finset.Icc 1 m, α l *
        (Real.cos ((l : ℝ) * (((j.1 : ℝ) + 1 / 2) * Real.pi / (n : ℝ))) : ℂ)) /
      (β 0 + 2 * ∑ l ∈ Finset.Icc 1 m, β l *
        (Real.cos ((l : ℝ) * (((j.1 : ℝ) + 1 / 2) * Real.pi / (n : ℝ))) : ℂ)) :=
  (rfl)

/-- Exact generalized eigenvector `x_j` for the mixed Dirichlet-Neumann case in the Section 2.1
Remark (`\eqref{eq:set22}`), scaled by `C : ℂ`, using 0-based `j : Fin n`. -/
noncomputable def eigVecSetMixed (n : ℕ) (C : ℂ) (j : Fin n) : Fin n → ℂ :=
  C • (Complex.ofReal ∘ modeMixed n j)

/-- Definitional expansion of `eigVecSetMixed`. -/
theorem eigVecSetMixed_def (n : ℕ) (C : ℂ) (j : Fin n) :
    eigVecSetMixed n C j = C • (Complex.ofReal ∘ modeMixed n j) :=
  (rfl)

/-- Component formula for `eigVecSetMixed`. -/
@[simp, grind =]
theorem eigVecSetMixed_apply (n : ℕ) (C : ℂ) (j k : Fin n) :
    eigVecSetMixed n C j k =
      C * Complex.sin (((j.1 : ℂ) + 2⁻¹) * (Real.pi : ℂ) * ((k.1 : ℂ) + 2⁻¹) / (n : ℂ)) := by
  simp [eigVecSetMixed_def]

/-- Every mixed Dirichlet-Neumann eigenvector `eigVecSetMixed n C j` is nonzero when `C ≠ 0`. -/
theorem eigVecSetMixed_ne_zero {n : ℕ} {C : ℂ} (hC : C ≠ 0) (j : Fin n) :
    eigVecSetMixed n C j ≠ 0 := by
  rw [eigVecSetMixed_def]
  exact smul_ne_zero hC (ofReal_comp_modeMixed_ne_zero n j)

/-- Linear independence of the mixed Dirichlet-Neumann eigenvector family
`{eigVecSetMixed n C j}` for `C ≠ 0`. -/
theorem linearIndependent_eigVecSetMixed {n : ℕ} {C : ℂ} (hC : C ≠ 0) :
    LinearIndependent ℂ (eigVecSetMixed n C) := by
  have hfun : eigVecSetMixed n C = fun j ↦ C • (Complex.ofReal ∘ modeMixed n j) :=
    funext (eigVecSetMixed_def n C)
  rw [hfun]
  exact linearIndependent_smul_of_ne_zero hC (linearIndependent_ofReal_modeMixed n)

/-- Basis of `Fin n → ℂ` formed by the mixed-BC eigenvectors `eigVecSetMixed n C` for `C ≠ 0`. -/
noncomputable def eigBasisSetMixed {n : ℕ} {C : ℂ} (hC : C ≠ 0) :
    Module.Basis (Fin n) ℂ (Fin n → ℂ) := by
  classical
  exact basisOfPiSpaceOfLinearIndependent (linearIndependent_eigVecSetMixed hC)

/-- Coercion of `eigBasisSetMixed` to a family of vectors equals `eigVecSetMixed n C`. -/
@[simp]
theorem coe_eigBasisSetMixed {n : ℕ} {C : ℂ} (hC : C ≠ 0) :
    ⇑(eigBasisSetMixed hC) = eigVecSetMixed n C := by
  classical
  rw [eigBasisSetMixed]
  exact coe_basisOfPiSpaceOfLinearIndependent (linearIndependent_eigVecSetMixed hC)

/-- **Section 2.1 Remark (repaired `\eqref{eq:h2}` and `\eqref{eq:set22}`)**: for `n ≥ 2`,
`1 ≤ m ≤ n - 1`, and invertible `B = T^{(\beta, m)} + H_{\mathrm{mix}}^{(\beta, m)}`, each
`(eigValSetMixed n m α β j, eigVecSetMixed n C j)` with `C ≠ 0` is a generalized eigenpair of
`(T^{(\alpha, m)} + H_{\mathrm{mix}}^{(\alpha, m)}, B)` and an ordinary eigenpair of
`B⁻¹ * (T^{(\alpha, m)} + H_{\mathrm{mix}}^{(\alpha, m)})`. -/
theorem remark_setMixed (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m ∧ m ≤ n - 1) (α β : ℕ → ℂ)
    (hB : IsUnit (symmBandedToeplitz n m β + hankelSetMixed n m β)) {C : ℂ} (hC : C ≠ 0)
    (j : Fin n) :
    Matrix.mulVec (symmBandedToeplitz n m α + hankelSetMixed n m α) (eigVecSetMixed n C j) =
      eigValSetMixed n m α β j •
        Matrix.mulVec (symmBandedToeplitz n m β + hankelSetMixed n m β)
          (eigVecSetMixed n C j) ∧
    eigVecSetMixed n C j ≠ 0 ∧
    Module.End.HasEigenvector
      (Matrix.mulVecLin
        ((symmBandedToeplitz n m β + hankelSetMixed n m β)⁻¹ *
          (symmBandedToeplitz n m α + hankelSetMixed n m α)))
      (eigValSetMixed n m α β j) (eigVecSetMixed n C j) := by
  have hm_lt : m < n := Nat.lt_of_le_sub_one (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) hm.2
  have hm_le : m ≤ n := hm_lt.le
  have hmul :
      Matrix.mulVec (symmBandedToeplitz n m α + hankelSetMixed n m α) (eigVecSetMixed n C j) =
        eigValSetMixed n m α β j •
          Matrix.mulVec (symmBandedToeplitz n m β + hankelSetMixed n m β)
            (eigVecSetMixed n C j) := by
    rw [eigVecSetMixed_def, eigValSetMixed_def]
    exact mulVec_eq_div_smul_mulVec _ _
      (eigValSetMixed_denom_ne_zero hm_le hB j)
      (symmBandedToeplitz_add_hankelSetMixed_mulVec hm_le α j)
      (symmBandedToeplitz_add_hankelSetMixed_mulVec hm_le β j)
  have hne : eigVecSetMixed n C j ≠ 0 := eigVecSetMixed_ne_zero hC j
  exact ⟨hmul, hne, hasEigenvector_inv_mul_of_mulVec_eq hB hne hmul⟩

/-- Exhaustiveness for the repaired mixed Dirichlet-Neumann Remark: every generalized eigenvalue
`μ` of `(T^{(\alpha, m)} + H_{\mathrm{mix}}^{(\alpha, m)}, T^{(\beta, m)} +
H_{\mathrm{mix}}^{(\beta, m)})` with a nonzero eigenvector lies in
`Set.range (eigValSetMixed n m α β)`. -/
theorem mem_range_eigValSetMixed_of_mulVec_eq (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m ∧ m ≤ n - 1)
    (α β : ℕ → ℂ) (hB : IsUnit (symmBandedToeplitz n m β + hankelSetMixed n m β))
    {μ : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0)
    (heq : Matrix.mulVec (symmBandedToeplitz n m α + hankelSetMixed n m α) v =
      μ • Matrix.mulVec (symmBandedToeplitz n m β + hankelSetMixed n m β) v) :
    μ ∈ Set.range (eigValSetMixed n m α β) := by
  refine mem_range_of_basis_genEigenvector hB (eigBasisSetMixed (n := n) one_ne_zero)
    (eigValSetMixed n m α β) (fun j ↦ ?_) hv heq
  rw [coe_eigBasisSetMixed]
  exact (remark_setMixed n m hn hm α β hB one_ne_zero j).1

end SetMixed

/-! ### 5. Intended-Domain Non-Vacuity Examples (`n = 3, m = 1`) -/

section NonVacuityExamples

private def sampleAlpha : ℕ → ℂ :=
  fun k ↦ if h : k < 3 then (![2, -1, 0] : Fin 3 → ℂ) ⟨k, h⟩ else 0

private def sampleBeta : ℕ → ℂ :=
  fun k ↦ if h : k < 3 then (![3, 1, 0] : Fin 3 → ℂ) ⟨k, h⟩ else 0

private lemma sampleBeta_set1_isUnit :
    IsUnit (symmBandedToeplitz 3 1 sampleBeta - hankelSet1 3 1 sampleBeta) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, symmBandedToeplitz_apply, hankelSet1_apply, sampleBeta]
  norm_num

private lemma sampleBeta_set2_isUnit :
    IsUnit (symmBandedToeplitz 3 1 sampleBeta - antiHankelSet2 3 1 sampleBeta) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, symmBandedToeplitz_apply, antiHankelSet2_apply, hankelSet1_apply,
    sampleBeta]
  norm_num

private lemma sampleBeta_setMixed_isUnit :
    IsUnit (symmBandedToeplitz 3 1 sampleBeta + hankelSetMixed 3 1 sampleBeta) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]
  simp only [Matrix.add_apply, symmBandedToeplitz_apply, hankelSetMixed_apply, sampleBeta]
  norm_num

/-- Non-vacuity witness for `thm_set1` with `n = 3`, `m = 1`, non-diagonal invertible `B`, and
non-trivial `α`. -/
example (j : Fin 3) :
    (symmBandedToeplitz 3 1 sampleBeta - hankelSet1 3 1 sampleBeta) 0 1 ≠ 0 ∧
    Matrix.mulVec (symmBandedToeplitz 3 1 sampleAlpha - hankelSet1 3 1 sampleAlpha)
        (eigVecSet1 3 1 j) =
      eigValSet1 3 1 sampleAlpha sampleBeta j •
        Matrix.mulVec (symmBandedToeplitz 3 1 sampleBeta - hankelSet1 3 1 sampleBeta)
          (eigVecSet1 3 1 j) := by
  refine ⟨?_, (thm_set1 3 1 (by decide) ⟨by decide, by decide⟩ sampleAlpha sampleBeta
    sampleBeta_set1_isUnit one_ne_zero j).1⟩
  simp [symmBandedToeplitz_apply, hankelSet1_apply, sampleBeta]

/-- Non-vacuity witness for `thm_set2` with `n = 3`, `m = 1`, non-diagonal invertible `B`, and
non-trivial `α`. -/
example (j : Fin 3) :
    (symmBandedToeplitz 3 1 sampleBeta - antiHankelSet2 3 1 sampleBeta) 0 1 ≠ 0 ∧
    Matrix.mulVec (symmBandedToeplitz 3 1 sampleAlpha - antiHankelSet2 3 1 sampleAlpha)
        (eigVecSet2 3 1 j) =
      eigValSet1 3 1 sampleAlpha sampleBeta j •
        Matrix.mulVec (symmBandedToeplitz 3 1 sampleBeta - antiHankelSet2 3 1 sampleBeta)
          (eigVecSet2 3 1 j) := by
  refine ⟨?_, (thm_set2 3 1 (by decide) ⟨by decide, by decide⟩ sampleAlpha sampleBeta
    sampleBeta_set2_isUnit one_ne_zero j).1⟩
  simp [symmBandedToeplitz_apply, antiHankelSet2_apply, hankelSet1_apply, sampleBeta]

/-- Non-vacuity witness for `remark_setMixed` with `n = 3`, `m = 1`, non-diagonal invertible `B`,
and non-trivial `α`. -/
example (j : Fin 3) :
    (symmBandedToeplitz 3 1 sampleBeta + hankelSetMixed 3 1 sampleBeta) 0 1 ≠ 0 ∧
    Matrix.mulVec (symmBandedToeplitz 3 1 sampleAlpha + hankelSetMixed 3 1 sampleAlpha)
        (eigVecSetMixed 3 1 j) =
      eigValSetMixed 3 1 sampleAlpha sampleBeta j •
        Matrix.mulVec (symmBandedToeplitz 3 1 sampleBeta + hankelSetMixed 3 1 sampleBeta)
          (eigVecSetMixed 3 1 j) := by
  refine ⟨?_, (remark_setMixed 3 1 (by decide) ⟨by decide, by decide⟩ sampleAlpha sampleBeta
    sampleBeta_setMixed_isUnit one_ne_zero j).1⟩
  simp [symmBandedToeplitz_apply, hankelSetMixed_apply, sampleBeta]

end NonVacuityExamples

end Papers.arxiv_2411_08239
