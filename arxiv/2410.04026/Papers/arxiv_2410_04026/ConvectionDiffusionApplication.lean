module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Y. Al-Dweik, Abdallah Sayyed-Ahmad,
   "Efficient tensor-based approach to solving linear systems involving Kronecker sum of
   matrices", arXiv:2410.04026 (v2), https://arxiv.org/abs/2410.04026. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2410_04026.GeneralKroneckerSolver

/-!
# Steady-State 2D Convection–Diffusion Equation via Fromm's Scheme and Schur Solver

This module formalizes the two-dimensional steady-state convection–diffusion discretization and
Schur tensor solver application from Ahmad Y. Al-Dweik and Abdallah Sayyed-Ahmad, *"Efficient
tensor-based approach to solving linear systems involving Kronecker sum of matrices"*
(`arXiv:2410.04026v2`).

## Main declarations

* `Papers.arxiv_2410_04026.frommConvection`: the `N × N` non-symmetric Fromm convection stencil
  with main diagonal `3`, first superdiagonal `-5`, second superdiagonal `1`, and first
  subdiagonal `1`.
* `Papers.arxiv_2410_04026.frommConvectionOp`, `Papers.arxiv_2410_04026.convDiff2DOp`:
  one-dimensional convection–diffusion matrix `Aᵢ = (ν / h²) • T_N + (cᵢ / (4 * h)) • B_N` and
  two-dimensional Kronecker-sum operator `A₂ ⊕ A₁`.
* `Papers.arxiv_2410_04026.frommSecondDiffMatrix`,
  `Papers.arxiv_2410_04026.frommConvection_add_transpose_eq`,
  `Papers.arxiv_2410_04026.frommConvectionOp_quadratic_pos`: exact factorization
  `B_N + B_Nᵀ = D₂ᵀ * D₂` where `D₂ : Matrix (Fin (N + 2)) (Fin N) ℝ` is the second-difference
  operator, proving `(B_N *ᵥ v) ⬝ᵥ v ≥ 0` and strict coercivity `0 < (Aᵢ *ᵥ v) ⬝ᵥ v` for all
  `v ≠ 0`, `ν > 0`, `c ≥ 0`, `h > 0`.
* `Papers.arxiv_2410_04026.re_diag_schur_frommConvectionOp_pos`,
  `Papers.arxiv_2410_04026.frommConvectionOp_schur_diag_sum_ne_zero`,
  `Papers.arxiv_2410_04026.convDiff2D_solve_of_schur`: every eigenvalue `(Tᵢ) k k` in a complex
  Schur decomposition of `Aᵢ` has strictly positive real part `(Tᵢ k k).re > 0`, whence
  `T₁ i i + T₂ j j ≠ 0` and the tensor-based Schur solver `generalMatrixSolver2` unconditionally
  yields the unique exact solution of `(A₂ ⊕ A₁) *ᵥ X.vec = Y.vec`.
* `Papers.arxiv_2410_04026.convDiff2DStepK`,
  `Papers.arxiv_2410_04026.convDiff2DStepX`,
  `Papers.arxiv_2410_04026.convDiff2DSolver`: explicit seven-step Schur tensor algorithm.
* `Papers.arxiv_2410_04026.manufacturedConvDiffSol`,
  `Papers.arxiv_2410_04026.manufacturedConvDiffSol_boundary`,
  `Papers.arxiv_2410_04026.manufacturedConvDiffSol_pde`: manufactured solution
  `u(x, y) = 16 (x - x²)(y - y²)` on `[0, 1]²` with homogeneous Dirichlet boundary conditions and
  explicit forcing `-ν ∇² u + c · ∇ u`.

## Source correspondence

* Section 5.3, eqs. (5.44)–(5.48), Steps 1–7, and relative-error / convergence discussion
  (`arXiv:2410.04026v2`, lines 585–642).
-/

public section

namespace Papers.arxiv_2410_04026

open Matrix Complex
open scoped BigOperators Kronecker ComplexConjugate

/-! ### 1. Fromm Convection Matrix, Coercivity, and Complex Schur Eigenvalue Positivity -/

section FrommDiscretization

/-- Unscaled `N × N` non-symmetric Fromm convection matrix `B_N`:
* main diagonal (`i = j`): `3`,
* first superdiagonal (`i + 1 = j`): `-5`,
* second superdiagonal (`i + 2 = j`): `1`,
* first subdiagonal (`j + 1 = i`): `1`,
* zero elsewhere. -/
def frommConvection (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then 3
    else if i.1 + 1 = j.1 then -5
    else if i.1 + 2 = j.1 then 1
    else if j.1 + 1 = i.1 then 1
    else 0

/-- Definitional expansion of `frommConvection`. -/
theorem frommConvection_def (N : ℕ) :
    frommConvection N =
      Matrix.of fun i j ↦
        if i.1 = j.1 then 3
        else if i.1 + 1 = j.1 then -5
        else if i.1 + 2 = j.1 then 1
        else if j.1 + 1 = i.1 then 1
        else 0 := by
  rw [frommConvection]

/-- Entrywise evaluation of `frommConvection`. -/
@[simp]
theorem frommConvection_apply (N : ℕ) (i j : Fin N) :
    frommConvection N i j =
      if i.1 = j.1 then 3
      else if i.1 + 1 = j.1 then -5
      else if i.1 + 2 = j.1 then 1
      else if j.1 + 1 = i.1 then 1
      else 0 := by
  rw [frommConvection_def, Matrix.of_apply]

/-- `(N + 2) × N` second-order finite-difference incidence matrix `D₂` with entries `(D₂)_{k, j} =`
`1` if `k = j`, `-2` if `k = j + 1`, `1` if `k = j + 2`, and `0` otherwise.
Satisfies `(D₂)ᵀ * D₂ = frommConvection N + (frommConvection N)ᵀ`. -/
def frommSecondDiffMatrix (N : ℕ) : Matrix (Fin (N + 2)) (Fin N) ℝ :=
  Matrix.of fun k j ↦
    if k.1 = j.1 then 1
    else if k.1 = j.1 + 1 then -2
    else if k.1 = j.1 + 2 then 1
    else 0

/-- Entrywise formula for `frommSecondDiffMatrix`. -/
@[simp]
theorem frommSecondDiffMatrix_apply (N : ℕ) (k : Fin (N + 2)) (j : Fin N) :
    frommSecondDiffMatrix N k j =
      if k.1 = j.1 then 1
      else if k.1 = j.1 + 1 then -2
      else if k.1 = j.1 + 2 then 1
      else 0 := by
  rw [frommSecondDiffMatrix, Matrix.of_apply]

/-- **Exact sum-of-squares identity for Fromm's convection stencil**:
`frommConvection N + (frommConvection N)ᵀ = (frommSecondDiffMatrix N)ᵀ * frommSecondDiffMatrix N`.
In particular, `B_N + B_Nᵀ` is symmetric positive semidefinite for every `N : ℕ`. -/
theorem frommConvection_add_transpose_eq (N : ℕ) :
    frommConvection N + (frommConvection N)ᵀ =
      (frommSecondDiffMatrix N)ᵀ * frommSecondDiffMatrix N := by
  ext i j
  rw [Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_apply]
  have hf_add : ∀ k : Fin (N + 2),
      (frommSecondDiffMatrix N)ᵀ i k * frommSecondDiffMatrix N k j =
        (if k.1 = i.1 then frommSecondDiffMatrix N k j else 0) +
        (if k.1 = i.1 + 1 then -2 * frommSecondDiffMatrix N k j else 0) +
        (if k.1 = i.1 + 2 then frommSecondDiffMatrix N k j else 0) := by
    intro k
    rw [Matrix.transpose_apply, frommSecondDiffMatrix_apply]
    by_cases h0 : k.1 = i.1
    · have h0_eq : (if k.1 = i.1 then (1 : ℝ) else if k.1 = i.1 + 1 then -2
          else if k.1 = i.1 + 2 then 1 else 0) = 1 :=
        ite_eq_left_iff.mpr fun h ↦ absurd h0 h
      have h1_eq : (if k.1 = i.1 + 1 then -2 * frommSecondDiffMatrix N k j else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ by omega
      have h2_eq : (if k.1 = i.1 + 2 then frommSecondDiffMatrix N k j else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ by omega
      rw [h0_eq, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), h1_eq, h2_eq]
      ring
    · by_cases h1 : k.1 = i.1 + 1
      · have h0_eq : (if k.1 = i.1 then (1 : ℝ) else if k.1 = i.1 + 1 then -2
            else if k.1 = i.1 + 2 then 1 else 0) = -2 := by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0,
            ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
        have h0_z : (if k.1 = i.1 then frommSecondDiffMatrix N k j else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h h0
        have h1_s : (if k.1 = i.1 + 1 then -2 * frommSecondDiffMatrix N k j else 0) =
            -2 * frommSecondDiffMatrix N k j := ite_eq_left_iff.mpr fun h ↦ absurd h1 h
        have h2_z : (if k.1 = i.1 + 2 then frommSecondDiffMatrix N k j else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ by omega
        rw [h0_eq, h0_z, h1_s, h2_z]
        ring
      · by_cases h2 : k.1 = i.1 + 2
        · have h0_eq : (if k.1 = i.1 then (1 : ℝ) else if k.1 = i.1 + 1 then -2
              else if k.1 = i.1 + 2 then 1 else 0) = 1 := by
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0,
              ite_eq_right_iff.mpr fun h ↦ absurd h h1,
              ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
          have h0_z : (if k.1 = i.1 then frommSecondDiffMatrix N k j else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h h0
          have h1_z : (if k.1 = i.1 + 1 then -2 * frommSecondDiffMatrix N k j else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h h1
          have h2_s : (if k.1 = i.1 + 2 then frommSecondDiffMatrix N k j else 0) =
              frommSecondDiffMatrix N k j := ite_eq_left_iff.mpr fun h ↦ absurd h2 h
          rw [h0_eq, h0_z, h1_z, h2_s]
          ring
        · have h0_eq : (if k.1 = i.1 then (1 : ℝ) else if k.1 = i.1 + 1 then -2
              else if k.1 = i.1 + 2 then 1 else 0) = 0 := by
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0,
              ite_eq_right_iff.mpr fun h ↦ absurd h h1,
              ite_eq_right_iff.mpr fun h ↦ absurd h h2]
          have h0_z : (if k.1 = i.1 then frommSecondDiffMatrix N k j else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h h0
          have h1_z : (if k.1 = i.1 + 1 then -2 * frommSecondDiffMatrix N k j else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h h1
          have h2_z : (if k.1 = i.1 + 2 then frommSecondDiffMatrix N k j else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h h2
          rw [h0_eq, h0_z, h1_z, h2_z]
          ring
  simp_rw [hf_add, Finset.sum_add_distrib]
  let k0 : Fin (N + 2) := ⟨i.1, by omega⟩
  let k1 : Fin (N + 2) := ⟨i.1 + 1, by omega⟩
  let k2 : Fin (N + 2) := ⟨i.1 + 2, by omega⟩
  have hs0 : (∑ k : Fin (N + 2), if k.1 = i.1 then frommSecondDiffMatrix N k j else 0) =
      frommSecondDiffMatrix N k0 j := by
    rw [Finset.sum_eq_single k0
      (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hk)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hs1 : (∑ k : Fin (N + 2),
      if k.1 = i.1 + 1 then -2 * frommSecondDiffMatrix N k j else 0) =
      -2 * frommSecondDiffMatrix N k1 j := by
    rw [Finset.sum_eq_single k1
      (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hk)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hs2 : (∑ k : Fin (N + 2), if k.1 = i.1 + 2 then frommSecondDiffMatrix N k j else 0) =
      frommSecondDiffMatrix N k2 j := by
    rw [Finset.sum_eq_single k2
      (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hk)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  rw [hs0, hs1, hs2]
  simp only [frommConvection_apply, frommSecondDiffMatrix_apply, k0, k1, k2]
  have hb_eval : ∀ a b : ℕ,
      (if a = b then (3 : ℝ) else if a + 1 = b then -5
        else if a + 2 = b then 1 else if b + 1 = a then 1 else 0) +
      (if b = a then (3 : ℝ) else if b + 1 = a then -5
        else if b + 2 = a then 1 else if a + 1 = b then 1 else 0) =
      ((if a = b then (1 : ℝ) else if a = b + 1 then -2 else if a = b + 2 then 1 else 0) +
        -2 * (if a + 1 = b then 1 else if a + 1 = b + 1 then -2
          else if a + 1 = b + 2 then 1 else 0)) +
      (if a + 2 = b then 1 else if a + 2 = b + 1 then -2
        else if a + 2 = b + 2 then 1 else 0) := by
    intro a b
    have hcases :
        b = a + 1 ∨ b = a + 2 ∨ a + 2 < b ∨ a = b ∨ a = b + 1 ∨ a = b + 2 ∨ b + 2 < a := by
      omega
    rcases hcases with rfl | rfl | hgt | rfl | rfl | rfl | hgt <;>
      · repeat (first | rw [ite_eq_left_iff.mpr fun h ↦ by omega] |
          rw [ite_eq_right_iff.mpr fun h ↦ by omega])
        norm_num
  exact hb_eval i.1 j.1

/-- Nonnegativity of the quadratic form `v ⬝ᵥ (frommConvection N *ᵥ v)` for all `v : Fin N → ℝ`.
-/
theorem frommConvection_quadratic_nonneg (N : ℕ) (v : Fin N → ℝ) :
    0 ≤ dotProduct v (frommConvection N *ᵥ v) := by
  have hsym : dotProduct v (frommConvection N *ᵥ v) =
      dotProduct v ((frommConvection N)ᵀ *ᵥ v) := by
    rw [dotProduct_comm, dotProduct_mulVec]
    have hvt : v ᵥ* (frommConvection N)ᵀ = (frommConvection N) *ᵥ v := by
      rw [← mulVec_transpose, Matrix.transpose_transpose]
    rw [hvt]
  have h2 : 2 * dotProduct v (frommConvection N *ᵥ v) =
      dotProduct v ((frommConvection N + (frommConvection N)ᵀ) *ᵥ v) := by
    rw [Matrix.add_mulVec, dotProduct_add, ← hsym]
    ring
  rw [frommConvection_add_transpose_eq] at h2
  have hrhs : dotProduct v (((frommSecondDiffMatrix N)ᵀ * frommSecondDiffMatrix N) *ᵥ v) =
      dotProduct (frommSecondDiffMatrix N *ᵥ v) (frommSecondDiffMatrix N *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [hrhs] at h2
  have hnonneg : 0 ≤ dotProduct (frommSecondDiffMatrix N *ᵥ v) (frommSecondDiffMatrix N *ᵥ v) :=
    Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
  linarith

/-- One-dimensional convection–diffusion matrix:
`A_i = (ν / h²) • poissonTridiag N + (c_i / (4 * h)) • frommConvection N`. -/
noncomputable def frommConvectionOp (N : ℕ) (ν c h : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (ν / h ^ 2) • Matrix.poissonTridiag N + (c / (4 * h)) • frommConvection N

/-- Definitional expansion of `frommConvectionOp`. -/
theorem frommConvectionOp_def (N : ℕ) (ν c h : ℝ) :
    frommConvectionOp N ν c h =
      (ν / h ^ 2) • Matrix.poissonTridiag N + (c / (4 * h)) • frommConvection N := by
  rw [frommConvectionOp]

/-- Two-dimensional discrete convection–diffusion Kronecker-sum operator `A₂ ⊕ A₁` matching
`X * A₂ᵀ + A₁ * X = Y`. -/
noncomputable def convDiff2DOp (N : ℕ) (ν c₁ c₂ h : ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  kroneckerSum (frommConvectionOp N ν c₂ h) (frommConvectionOp N ν c₁ h)

/-- Definitional expansion of `convDiff2DOp`. -/
theorem convDiff2DOp_def (N : ℕ) (ν c₁ c₂ h : ℝ) :
    convDiff2DOp N ν c₁ c₂ h =
      kroneckerSum (frommConvectionOp N ν c₂ h) (frommConvectionOp N ν c₁ h) := by
  rw [convDiff2DOp]

/-- Strict real coercivity of `frommConvectionOp`:
for `ν > 0`, `c ≥ 0`, `h > 0`, and any nonzero real vector `v ≠ 0`,
`(v ⬝ᵥ (A *ᵥ v)) > 0`. -/
theorem frommConvectionOp_quadratic_pos (N : ℕ) {ν c h : ℝ}
    (hν : 0 < ν) (hc : 0 ≤ c) (hh : 0 < h) {v : Fin N → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v (frommConvectionOp N ν c h *ᵥ v) := by
  rw [frommConvectionOp_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hdiff : 0 < dotProduct v (Matrix.poissonTridiag N *ᵥ v) :=
    (Matrix.posDef_poissonTridiag N).dotProduct_mulVec_pos hv
  have hconv : 0 ≤ dotProduct v (frommConvection N *ᵥ v) :=
    frommConvection_quadratic_nonneg N v
  have hk1 : 0 < ν / h ^ 2 := by positivity
  have hk2 : 0 ≤ c / (4 * h) := by positivity
  have ht1 : 0 < (ν / h ^ 2) * dotProduct v (Matrix.poissonTridiag N *ᵥ v) := mul_pos hk1 hdiff
  have ht2 : 0 ≤ (c / (4 * h)) * dotProduct v (frommConvection N *ᵥ v) := mul_nonneg hk2 hconv
  linarith

/-- Complex Hermitian-part coercivity: for any nonzero vector `w : Fin N → ℂ`,
`Re (star w ⬝ᵥ ((A.map ofReal) *ᵥ w)) > 0` whenever `ν > 0`, `c ≥ 0`, `h > 0`. -/
theorem re_dotProduct_frommConvectionOp_complex_pos (N : ℕ) {ν c h : ℝ}
    (hν : 0 < ν) (hc : 0 ≤ c) (hh : 0 < h) {w : Fin N → ℂ} (hw : w ≠ 0) :
    0 < (dotProduct (star w) ((frommConvectionOp N ν c h).map Complex.ofReal *ᵥ w)).re := by
  let A := frommConvectionOp N ν c h
  let u : Fin N → ℝ := fun i ↦ (w i).re
  let v : Fin N → ℝ := fun i ↦ (w i).im
  have hquad : (dotProduct (star w) (A.map Complex.ofReal *ᵥ w)).re =
      dotProduct u (A *ᵥ u) + dotProduct v (A *ᵥ v) := by
    have hsplit : ∀ i : Fin N,
        (starRingEnd ℂ (w i) * ∑ j : Fin N, ↑(A i j) * w j).re =
          u i * ∑ j : Fin N, A i j * u j + v i * ∑ j : Fin N, A i j * v j := by
      intro i
      rw [Finset.mul_sum, Complex.re_sum]
      have hterm : ∀ j : Fin N, (starRingEnd ℂ (w i) * (↑(A i j) * w j)).re =
          u i * (A i j * u j) + v i * (A i j * v j) := by
        intro j
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.mul_im, zero_mul, sub_zero, add_zero, u, v]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum : (dotProduct (star w) (A.map Complex.ofReal *ᵥ w)).re =
        ∑ i : Fin N, (starRingEnd ℂ (w i) * ∑ j : Fin N, ↑(A i j) * w j).re := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
        Complex.re_sum]
    rw [hsum, Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib]
    rfl
  rw [hquad]
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! hboth
    apply hw
    ext i
    exact Complex.ext (congr_fun hboth.1 i) (congr_fun hboth.2 i)
  have hnu : 0 ≤ dotProduct u (A *ᵥ u) := by
    by_cases hu : u = 0
    · simp [hu]
    · exact (frommConvectionOp_quadratic_pos N hν hc hh hu).le
  have hnv : 0 ≤ dotProduct v (A *ᵥ v) := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (frommConvectionOp_quadratic_pos N hν hc hh hv).le
  rcases huv_ne with hu | hv
  · exact add_pos_of_pos_of_nonneg (frommConvectionOp_quadratic_pos N hν hc hh hu) hnv
  · exact add_pos_of_nonneg_of_pos hnu (frommConvectionOp_quadratic_pos N hν hc hh hv)

/-- **Eigenvalue real-part positivity for complex Schur forms**:
For any `U ∈ unitaryGroup (Fin N) ℂ` putting `T = Uᴴ * A_ℂ * U` in upper-triangular form,
every diagonal entry (eigenvalue) satisfies `0 < (T k k).re`. -/
theorem re_diag_schur_frommConvectionOp_pos (N : ℕ) {ν c h : ℝ}
    (hν : 0 < ν) (hc : 0 ≤ c) (hh : 0 < h)
    {U T : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ unitaryGroup (Fin N) ℂ)
    (hT : T.IsUpperTriangular) (hA : (frommConvectionOp N ν c h).map Complex.ofReal = U * T * Uᴴ)
    (k : Fin N) :
    0 < (T k k).re := by
  let Aℂ := (frommConvectionOp N ν c h).map Complex.ofReal
  have hU_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hT_eq : T = Uᴴ * Aℂ * U := by
    calc T = 1 * T * 1 := by simp
      _ = (Uᴴ * U) * T * (Uᴴ * U) := by rw [hU_mul]
      _ = Uᴴ * (U * T * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * Aℂ * U := by rw [← hA]
  have hchar : Aℂ.charpoly.eval (T k k) = 0 := by
    have hT' : (star U * Aℂ * U).IsUpperTriangular := by
      simpa [star_eq_conjTranspose, ← hT_eq] using hT
    have hprod := Matrix.charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular hU hT'
    rw [hprod, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp [star_eq_conjTranspose, ← hT_eq]
  rw [Matrix.eval_charpoly] at hchar
  have hneg : Matrix.scalar (Fin N) (T k k) - Aℂ = -(Aℂ - T k k • 1) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hneg, Matrix.det_neg, Fintype.card_fin, mul_eq_zero] at hchar
  have hdet0 : (Aℂ - T k k • (1 : Matrix (Fin N) (Fin N) ℂ)).det = 0 :=
    hchar.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have heig : Aℂ *ᵥ w = T k k • w :=
    sub_eq_zero.mp
      (by simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hw_ker)
  have hwnorm : 0 < (dotProduct (star w) w).re := by
    have hsum : (dotProduct (star w) w).re = ∑ i : Fin N, Complex.normSq (w i) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum,
        Complex.conj_mul']
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hsum]
    have hex : ∃ i : Fin N, w i ≠ 0 := by
      by_contra! hall
      exact hw_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (w i))
      ⟨i₀, Finset.mem_univ _, Complex.normSq_pos.mpr hi₀⟩
  have hpos := re_dotProduct_frommConvectionOp_complex_pos N hν hc hh hw_ne
  change 0 < (dotProduct (star w) (Aℂ *ᵥ w)).re at hpos
  rw [heig, dotProduct_smul, smul_eq_mul, Complex.mul_re] at hpos
  have him : (dotProduct (star w) w).im = 0 := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.im_sum, Complex.conj_mul']
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Complex.ofReal_pow, Complex.ofReal_im]
  rw [him, mul_zero, sub_zero] at hpos
  exact pos_of_mul_pos_left hpos hwnorm.le

/-- **Nonvanishing eigenvalue-sum condition for the 2D convection–diffusion operator**:
for any Schur decompositions of `A₁ = frommConvectionOp N ν c₁ h` and
`A₂ = frommConvectionOp N ν c₂ h` over `ℂ`, `T₁ i i + T₂ j j ≠ 0` for all `i, j : Fin N`. -/
theorem frommConvectionOp_schur_diag_sum_ne_zero (N : ℕ) {ν c₁ c₂ h : ℝ}
    (hν : 0 < ν) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hh : 0 < h)
    {U₁ U₂ T₁ T₂ : Matrix (Fin N) (Fin N) ℂ}
    (hU₁ : U₁ ∈ unitaryGroup (Fin N) ℂ) (hU₂ : U₂ ∈ unitaryGroup (Fin N) ℂ)
    (hT₁ : T₁.IsUpperTriangular) (hT₂ : T₂.IsUpperTriangular)
    (hA₁ : (frommConvectionOp N ν c₁ h).map Complex.ofReal = U₁ * T₁ * U₁ᴴ)
    (hA₂ : (frommConvectionOp N ν c₂ h).map Complex.ofReal = U₂ * T₂ * U₂ᴴ)
    (i j : Fin N) :
    T₁ i i + T₂ j j ≠ 0 := by
  intro hzero
  have hr1 := re_diag_schur_frommConvectionOp_pos N hν hc₁ hh hU₁ hT₁ hA₁ i
  have hr2 := re_diag_schur_frommConvectionOp_pos N hν hc₂ hh hU₂ hT₂ hA₂ j
  have hre : (T₁ i i + T₂ j j).re = 0 := by rw [hzero, Complex.zero_re]
  rw [Complex.add_re] at hre
  linarith

end FrommDiscretization

/-! ### 2. Steps 1–7 Tensor-Based Schur Solver Theorem -/

section ConvectionDiffusionSolver

/-- Recursive sequence `K_j` given by `generalMatrixK2 U₁ U₂ T₁ T₂ Y`:
* `K₀ = C ⊙ (U₁ᴴ * Y * U₂)` (where `C i j = (T₁ i i + T₂ j j)⁻¹`),
* `K_{j+1} = C ⊙ (T̃₁ * K_j + K_j * T̃₂ᵀ)` for `j : ℕ`. -/
noncomputable def convDiff2DStepK {N : ℕ}
    (U₁ U₂ T₁ T₂ Y : Matrix (Fin N) (Fin N) ℂ) : ℕ → Matrix (Fin N) (Fin N) ℂ :=
  generalMatrixK2 U₁ U₂ T₁ T₂ Y

/-- Definitional expansion of `convDiff2DStepK`. -/
theorem convDiff2DStepK_def {N : ℕ}
    (U₁ U₂ T₁ T₂ Y : Matrix (Fin N) (Fin N) ℂ) (j : ℕ) :
    convDiff2DStepK U₁ U₂ T₁ T₂ Y j = generalMatrixK2 U₁ U₂ T₁ T₂ Y j := by
  rfl

/-- Base step `K₀` of `convDiff2DStepK`. -/
@[simp]
theorem convDiff2DStepK_zero {N : ℕ}
    (U₁ U₂ T₁ T₂ Y : Matrix (Fin N) (Fin N) ℂ) :
    convDiff2DStepK U₁ U₂ T₁ T₂ Y 0 =
      (Matrix.of fun i j ↦ (T₁ i i + T₂ j j)⁻¹) ⊙ (U₁ᴴ * Y * U₂) := by
  simp [convDiff2DStepK]

/-- Recursive step `K_{j+1}` of `convDiff2DStepK`. -/
@[simp]
theorem convDiff2DStepK_succ {N : ℕ}
    (U₁ U₂ T₁ T₂ Y : Matrix (Fin N) (Fin N) ℂ) (j : ℕ) :
    convDiff2DStepK U₁ U₂ T₁ T₂ Y (j + 1) =
      (Matrix.of fun i j ↦ (T₁ i i + T₂ j j)⁻¹) ⊙
        (strictUpperPart T₁ * convDiff2DStepK U₁ U₂ T₁ T₂ Y j +
          convDiff2DStepK U₁ U₂ T₁ T₂ Y j * (strictUpperPart T₂)ᵀ) := by
  simp [convDiff2DStepK]

/-- Alternating nilpotent Schur sum
`X = U₁ * (∑ j < N², (-1)^j • K_j) * (U₂.map star)ᴴ = U₁ * (∑ j < N², (-1)^j • K_j) * U₂ᵀ`,
conjugating `U₂` to `U₂.map star` for complex Schur factors. -/
noncomputable def convDiff2DStepX {N : ℕ}
    (U₁ U₂ T₁ T₂ Y : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  generalMatrixSolver2 U₁ (U₂.map star) T₁ T₂ (N * N) Y

/-- Expansion of `convDiff2DStepX` in terms of `convDiff2DStepK`. -/
theorem convDiff2DStepX_eq_sum {N : ℕ}
    (U₁ U₂ T₁ T₂ Y : Matrix (Fin N) (Fin N) ℂ) :
    convDiff2DStepX U₁ U₂ T₁ T₂ Y =
      U₁ * (∑ j ∈ Finset.range (N * N),
        (-1 : ℂ) ^ j • convDiff2DStepK U₁ (U₂.map star) T₁ T₂ Y j) * (U₂.map star)ᴴ := by
  rw [convDiff2DStepX, generalMatrixSolver2_def]
  rfl

/-- Vectorized solution `u = vec X` computed from `convDiff2DStepX` via
`(Matrix.vecLinearEquiv ℂ (Fin N) (Fin N)).symm b`. -/
noncomputable def convDiff2DSolver {N : ℕ}
    (U₁ U₂ T₁ T₂ : Matrix (Fin N) (Fin N) ℂ) (b : Fin N × Fin N → ℂ) :
    Fin N × Fin N → ℂ :=
  (convDiff2DStepX U₁ U₂ T₁ T₂ ((Matrix.vecLinearEquiv ℂ (Fin N) (Fin N)).symm b)).vec

/-- Unconditional Schur solver existence and uniqueness theorem for `convDiff2DOp`:
for any `N : ℕ`, `ν > 0`, `c₁ ≥ 0`, `c₂ ≥ 0`, `h > 0`, the complexified Fromm discrete
convection–diffusion matrices `A₁, A₂` admit unitary Schur decompositions `Aᵢ = Uᵢ * Tᵢ * Uᵢᴴ` with
nonvanishing eigenvalue sums `T₁ i i + T₂ j j ≠ 0`, and for every `Y : Matrix (Fin N) (Fin N) ℂ`,
`(convDiff2DOp N ν c₁ c₂ h).map Complex.ofReal *ᵥ X.vec = Y.vec` has the unique solution
`X = convDiff2DStepX U₁ U₂ T₁ T₂ Y`. -/
theorem convDiff2D_solve_of_schur (N : ℕ) {ν c₁ c₂ h : ℝ}
    (hν : 0 < ν) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hh : 0 < h) :
    ∃ U₁ ∈ unitaryGroup (Fin N) ℂ, ∃ U₂ ∈ unitaryGroup (Fin N) ℂ,
    ∃ T₁ : Matrix (Fin N) (Fin N) ℂ, ∃ T₂ : Matrix (Fin N) (Fin N) ℂ,
      T₁.IsUpperTriangular ∧ T₂.IsUpperTriangular ∧
      (frommConvectionOp N ν c₁ h).map Complex.ofReal = U₁ * T₁ * U₁ᴴ ∧
      (frommConvectionOp N ν c₂ h).map Complex.ofReal = U₂ * T₂ * U₂ᴴ ∧
      (∀ i j, T₁ i i + T₂ j j ≠ 0) ∧
      (∀ Y : Matrix (Fin N) (Fin N) ℂ,
        (∃! X : Matrix (Fin N) (Fin N) ℂ,
          (convDiff2DOp N ν c₁ c₂ h).map Complex.ofReal *ᵥ X.vec = Y.vec) ∧
          (convDiff2DOp N ν c₁ c₂ h).map Complex.ofReal *ᵥ
            (convDiff2DStepX U₁ U₂ T₁ T₂ Y).vec = Y.vec) := by
  let A₁ := (frommConvectionOp N ν c₁ h).map Complex.ofReal
  let A₂ := (frommConvectionOp N ν c₂ h).map Complex.ofReal
  have hmap : (convDiff2DOp N ν c₁ c₂ h).map Complex.ofReal = kroneckerSum A₂ A₁ := by
    rw [convDiff2DOp_def]
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    simp only [Matrix.map_apply, kroneckerSum_apply, A₁, A₂]
    split_ifs <;> simp
  obtain ⟨U₁, hU₁, U₂, hU₂, T₁, T₂, hT₁, hT₂, hA₁, hA₂, hsolve⟩ :=
    generalKroneckerSum2_solve_of_schur A₁ A₂
  have hsum : ∀ i j, T₁ i i + T₂ j j ≠ 0 :=
    frommConvectionOp_schur_diag_sum_ne_zero N hν hc₁ hc₂ hh hU₁ hU₂ hT₁ hT₂ hA₁ hA₂
  refine ⟨U₁, hU₁, U₂, hU₂, T₁, T₂, hT₁, hT₂, hA₁, hA₂, hsum, ?_⟩
  intro Y
  simpa only [hmap, convDiff2DStepX] using hsolve hsum Y

/-- Vector equivalence for the Schur solver: given unitary Schur decompositions of `A₁` and `A₂`,
`(convDiff2DOp N ν c₁ c₂ h).map Complex.ofReal *ᵥ u = b ↔ u = convDiff2DSolver U₁ U₂ T₁ T₂ b`. -/
theorem convDiff2DSolver_solve_iff (N : ℕ) {ν c₁ c₂ h : ℝ}
    (hν : 0 < ν) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hh : 0 < h)
    {U₁ U₂ T₁ T₂ : Matrix (Fin N) (Fin N) ℂ}
    (hU₁ : U₁ ∈ unitaryGroup (Fin N) ℂ) (hU₂ : U₂ ∈ unitaryGroup (Fin N) ℂ)
    (hT₁ : T₁.IsUpperTriangular) (hT₂ : T₂.IsUpperTriangular)
    (hA₁ : (frommConvectionOp N ν c₁ h).map Complex.ofReal = U₁ * T₁ * U₁ᴴ)
    (hA₂ : (frommConvectionOp N ν c₂ h).map Complex.ofReal = U₂ * T₂ * U₂ᴴ)
    (u b : Fin N × Fin N → ℂ) :
    (convDiff2DOp N ν c₁ c₂ h).map Complex.ofReal *ᵥ u = b ↔
      u = convDiff2DSolver U₁ U₂ T₁ T₂ b := by
  have hsum := frommConvectionOp_schur_diag_sum_ne_zero N hν hc₁ hc₂ hh hU₁ hU₂ hT₁ hT₂ hA₁ hA₂
  have hmap : (convDiff2DOp N ν c₁ c₂ h).map Complex.ofReal =
      kroneckerSum ((frommConvectionOp N ν c₂ h).map Complex.ofReal)
        ((frommConvectionOp N ν c₁ h).map Complex.ofReal) := by
    rw [convDiff2DOp_def]
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    simp only [Matrix.map_apply, kroneckerSum_apply]
    split_ifs <;> simp
  let X := (Matrix.vecLinearEquiv ℂ (Fin N) (Fin N)).symm u
  let Y := (Matrix.vecLinearEquiv ℂ (Fin N) (Fin N)).symm b
  have hu : u = X.vec := by
    ext ⟨j, i⟩; simp [X]
  have hb : b = Y.vec := by
    ext ⟨j, i⟩; simp [Y]
  rw [hu, hb, hmap, convDiff2DSolver, convDiff2DStepX, Matrix.vec_inj]
  simpa [Y, Matrix.vecLinearEquiv_symm_vec] using
    generalKroneckerSum2_solve_iff
      ((frommConvectionOp N ν c₁ h).map Complex.ofReal)
      ((frommConvectionOp N ν c₂ h).map Complex.ofReal)
      U₁ U₂ T₁ T₂ hU₁ hU₂ hT₁ hT₂ hA₁ hA₂ hsum X Y

/-- Real system lifts faithfully: if `X : Matrix (Fin N) (Fin N) ℝ` solves
`convDiff2DOp N ν c₁ c₂ h *ᵥ X.vec = Y.vec`, then `X.map Complex.ofReal` equals
`convDiff2DStepX U₁ U₂ T₁ T₂ (Y.map Complex.ofReal)`, and conversely any real matrix whose complex
lift equals `convDiff2DStepX` solves the real discrete convection–diffusion system. -/
theorem convDiff2D_real_iff_convDiff2DStepX (N : ℕ) {ν c₁ c₂ h : ℝ}
    (hν : 0 < ν) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hh : 0 < h)
    {U₁ U₂ T₁ T₂ : Matrix (Fin N) (Fin N) ℂ}
    (hU₁ : U₁ ∈ unitaryGroup (Fin N) ℂ) (hU₂ : U₂ ∈ unitaryGroup (Fin N) ℂ)
    (hT₁ : T₁.IsUpperTriangular) (hT₂ : T₂.IsUpperTriangular)
    (hA₁ : (frommConvectionOp N ν c₁ h).map Complex.ofReal = U₁ * T₁ * U₁ᴴ)
    (hA₂ : (frommConvectionOp N ν c₂ h).map Complex.ofReal = U₂ * T₂ * U₂ᴴ)
    (X Y : Matrix (Fin N) (Fin N) ℝ) :
    convDiff2DOp N ν c₁ c₂ h *ᵥ X.vec = Y.vec ↔
      X.map Complex.ofReal = convDiff2DStepX U₁ U₂ T₁ T₂ (Y.map Complex.ofReal) := by
  have hsum := frommConvectionOp_schur_diag_sum_ne_zero N hν hc₁ hc₂ hh hU₁ hU₂ hT₁ hT₂ hA₁ hA₂
  have hmap : (convDiff2DOp N ν c₁ c₂ h).map Complex.ofReal =
      kroneckerSum ((frommConvectionOp N ν c₂ h).map Complex.ofReal)
        ((frommConvectionOp N ν c₁ h).map Complex.ofReal) := by
    rw [convDiff2DOp_def]
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    simp only [Matrix.map_apply, kroneckerSum_apply]
    split_ifs <;> simp
  have hinj : (convDiff2DOp N ν c₁ c₂ h *ᵥ X.vec = Y.vec) ↔
      ((convDiff2DOp N ν c₁ c₂ h).map Complex.ofReal *ᵥ (X.map Complex.ofReal).vec =
        (Y.map Complex.ofReal).vec) := by
    have hvec : ∀ (M : Matrix (Fin N) (Fin N) ℝ) (p : Fin N × Fin N),
        (M.map Complex.ofReal).vec p = Complex.ofReal (M.vec p) := fun M ⟨j, i⟩ ↦ rfl
    constructor
    · intro hxy
      ext ⟨j, i⟩
      have hcoord := congr_fun hxy (j, i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hvec] at hcoord ⊢
      exact_mod_cast hcoord
    · intro hxy
      ext ⟨j, i⟩
      have hcoord := congr_fun hxy (j, i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hvec] at hcoord ⊢
      exact Complex.ofReal_injective (by
        simpa only [← Complex.ofReal_sum, ← Complex.ofReal_mul] using hcoord)
  rw [hinj, hmap, convDiff2DStepX]
  exact generalKroneckerSum2_solve_iff
    ((frommConvectionOp N ν c₁ h).map Complex.ofReal)
    ((frommConvectionOp N ν c₂ h).map Complex.ofReal)
    U₁ U₂ T₁ T₂ hU₁ hU₂ hT₁ hT₂ hA₁ hA₂ hsum (X.map Complex.ofReal) (Y.map Complex.ofReal)

/-- Symmetric convection case `c₁ = c₂`, where `A₁ ⊕ A₂ = A₂ ⊕ A₁` equals `convDiff2DOp`. -/
theorem convDiff2DOp_eq_of_c_eq (N : ℕ) (ν c h : ℝ) :
    convDiff2DOp N ν c c h =
      kroneckerSum (frommConvectionOp N ν c h) (frommConvectionOp N ν c h) := by
  rw [convDiff2DOp_def]

end ConvectionDiffusionSolver

/-! ### 3. Manufactured 2D Convection–Diffusion Solution on `[0, 1] × [0, 1]` -/

section ManufacturedConvDiff

/-- Exact polynomial solution `u(x, y) = 16 * (x - x ^ 2) * (y - y ^ 2)`. -/
def manufacturedConvDiffSol (x y : ℝ) : ℝ :=
  16 * (x - x ^ 2) * (y - y ^ 2)

/-- Homogeneous Dirichlet boundary conditions on `∂([0, 1] × [0, 1])`:
`u = 0` whenever `x = 0`, `x = 1`, `y = 0`, or `y = 1`. -/
theorem manufacturedConvDiffSol_boundary {x y : ℝ} (hb : x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1) :
    manufacturedConvDiffSol x y = 0 := by
  rcases hb with rfl | rfl | rfl | rfl <;> simp [manufacturedConvDiffSol]

/-- Explicit convection–diffusion PDE forcing for `u(x, y) = 16(x - x²)(y - y²)`:
`-ν * (u_xx + u_yy) + c₁ * u_x + c₂ * u_y =`
`32 * ν * ((y - y²) + (x - x²)) + 16 * c₁ * (1 - 2x) * (y - y²) + 16 * c₂ * (x - x²) * (1 - 2y)`.
-/
theorem manufacturedConvDiffSol_pde (ν c₁ c₂ x y : ℝ) :
    -ν * (iteratedDeriv 2 (fun s ↦ manufacturedConvDiffSol s y) x +
        iteratedDeriv 2 (fun t ↦ manufacturedConvDiffSol x t) y) +
      c₁ * deriv (fun s ↦ manufacturedConvDiffSol s y) x +
      c₂ * deriv (fun t ↦ manufacturedConvDiffSol x t) y =
        32 * ν * ((y - y ^ 2) + (x - x ^ 2)) +
          16 * c₁ * (1 - 2 * x) * (y - y ^ 2) +
          16 * c₂ * (x - x ^ 2) * (1 - 2 * y) := by
  have hpoly1 (z : ℝ) :
      HasDerivAt (fun s : ℝ ↦ s - s ^ 2) (1 - 2 * z) z := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * z) z := by
      have hmul := (hasDerivAt_id z).fun_mul (hasDerivAt_id z)
      simpa [pow_two, two_mul] using hmul
    simpa using (hasDerivAt_id z).fun_sub hsq
  have hpoly2 (z : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) z := by
    simpa using (hasDerivAt_const z (1 : ℝ)).fun_sub ((hasDerivAt_id z).const_mul 2)
  have hx_fn : (fun s ↦ manufacturedConvDiffSol s y) =
      fun s ↦ (16 * (y - y ^ 2)) * (s - s ^ 2) := by
    ext s; simp only [manufacturedConvDiffSol]; ring
  have hy_fn : (fun t ↦ manufacturedConvDiffSol x t) =
      fun t ↦ (16 * (x - x ^ 2)) * (t - t ^ 2) := by
    ext t; simp only [manufacturedConvDiffSol]
  have hderiv_poly : deriv (fun s : ℝ ↦ s - s ^ 2) = fun s ↦ 1 - 2 * s :=
    funext fun s ↦ (hpoly1 s).deriv
  have hd1x : deriv (fun s ↦ manufacturedConvDiffSol s y) x = 16 * (1 - 2 * x) * (y - y ^ 2) := by
    rw [hx_fn, deriv_const_mul_field, hderiv_poly]
    ring
  have hd1y : deriv (fun t ↦ manufacturedConvDiffSol x t) y = 16 * (x - x ^ 2) * (1 - 2 * y) := by
    rw [hy_fn, deriv_const_mul_field, hderiv_poly]
  have hd2_poly (z : ℝ) : iteratedDeriv 2 (fun s ↦ s - s ^ 2) z = -2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_poly]
    exact (hpoly2 z).deriv
  have hd2x : iteratedDeriv 2 (fun s ↦ manufacturedConvDiffSol s y) x = -32 * (y - y ^ 2) := by
    rw [hx_fn, iteratedDeriv_const_mul_field, hd2_poly]
    ring
  have hd2y : iteratedDeriv 2 (fun t ↦ manufacturedConvDiffSol x t) y = -32 * (x - x ^ 2) := by
    rw [hy_fn, iteratedDeriv_const_mul_field, hd2_poly]
    ring
  rw [hd2x, hd2y, hd1x, hd1y]
  ring

end ManufacturedConvDiff

end Papers.arxiv_2410_04026
