module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eda Yilmaz, Georgii Oblapenko, Manuel
   Torrilhon, "On Nonlinear Closures for Moment Equations Based on Orthogonal Polynomials",
   arXiv:2407.05894, https://arxiv.org/abs/2407.05894, DOI: https://doi.org/10.1137/24m1679069.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.GaussianQuadrature.Defs
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Fin.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Strict Cauchy Interlacing, Jacobi Tridiagonal Matrices, and Orthogonal Polynomial Roots

This module formalizes Appendix B (`\label{sec:Interlacing-Theorem}`) of *On Nonlinear Closures
for Moment Equations Based on Orthogonal Polynomials* (`arXiv:2407.05894`) under standard Lean
axioms.

We define the increasing eigenvalue enumeration `sortedEigenvalues` on `Fin n` and the bordered
symmetric matrix `borderedSymmMatrix B b c`, proving the strict Cauchy interlacing / Poincaré
separation theorem when `B` has simple eigenvalues and no eigenvector orthogonal to `b`, together
with the degenerate `b = 0` characteristic-polynomial split. Using `Polynomial.jacobiMatrix`, we
identify its characteristic polynomial with `monicThreeTermPoly α β m`, establish by
backward tridiagonal sweep that no nonzero eigenvector vanishes in its last coordinate when
off-diagonal entries are nonzero, and deduce strict root interlacing both for `(p_n, p_{n+1})` and
for the modified `(n + 1)`-st polynomial `p̂_{n+1}(z) = p_{n+1}(z) - χ β_n p_{n-1}(z)` for all
`χ > -1` (plus sharpness at `χ = -1`).

## Main declarations

* `Papers.arxiv_2407_05894.sortedEigenvalues`, `monotone_sortedEigenvalues`,
  `charpoly_eq_prod_sortedEigenvalues`, `isRoot_charpoly_iff_mem_range_sortedEigenvalues`.
* `Papers.arxiv_2407_05894.borderedSymmMatrix`, `isSymm_borderedSymmMatrix`,
  `isHermitian_borderedSymmMatrix`, `strict_interlacing_borderedSymmMatrix`,
  `charpoly_borderedSymmMatrix_zero_border`,
  `mem_range_sortedEigenvalues_borderedSymmMatrix_zero_border_iff`.
* `Papers.arxiv_2407_05894.jacobiMatrix_succ_eq_borderedSymmMatrix`,
  `charpoly_jacobiMatrix_add_two`, `charpoly_jacobiMatrix_eq_monicThreeTerm`,
  `eigenvector_jacobiMatrix_succ_last_ne_zero`, `eigenvector_jacobiMatrix_last_ne_zero`,
  `strictMono_sortedEigenvalues_jacobiMatrix`, `strict_interlacing_jacobiMatrix`.
* `Papers.arxiv_2407_05894.exists_strictMono_roots_monicThreeTerm`,
  `strict_interlacing_monicThreeTerm`, `exists_strictMono_roots_mul_monicThreeTerm`,
  `monicThreeTerm_congr`, `modified_monicThreeTerm_eq_monicThreeTerm`,
  `strict_interlacing_modified_monicThreeTerm`,
  `exists_strictMono_roots_mul_modified_monicThreeTerm`, `modified_monicThreeTerm_neg_one`,
  `not_exists_strictMono_roots_mul_modified_monicThreeTerm_neg_one`.

## Source correspondence

* Appendix B (`\label{sec:Interlacing-Theorem}`, `PaperGramianClosure.tex` lines 1420–1491):
  * Bordered symmetric matrix & Cauchy Interlacing / Poincaré Separation Theorem (lines 1425–1442):
    `sortedEigenvalues`, `borderedSymmMatrix`, `strict_interlacing_borderedSymmMatrix`.
  * Degenerate `b = 0` remark (lines 1444–1445): `charpoly_borderedSymmMatrix_zero_border`,
    `mem_range_sortedEigenvalues_borderedSymmMatrix_zero_border_iff`.
  * Three-term recurrence `\label{eq:three-term-rec}` and Jacobi matrix `\label{eq:three-term-mat}`
    (lines 1447–1469; trailing `p_{k-1}(c)` / `p_{n-1}(c)` in lines 1450, 1479 denotes `p(z)`):
    `Polynomial.jacobiMatrix`, `charpoly_jacobiMatrix_eq_monicThreeTerm`,
    `eigenvector_jacobiMatrix_last_ne_zero`, `strict_interlacing_monicThreeTerm`,
    `exists_strictMono_roots_mul_monicThreeTerm`.
  * Modified polynomial `p̂_{n+1}` for `χ > -1` (lines 1471–1490, `\label{cor:ext-Gramian-strict}`):
    `modified_monicThreeTerm_eq_monicThreeTerm`, `strict_interlacing_modified_monicThreeTerm`,
    `exists_strictMono_roots_mul_modified_monicThreeTerm`, `modified_monicThreeTerm_neg_one`,
    `not_exists_strictMono_roots_mul_modified_monicThreeTerm_neg_one`.
-/

@[expose] public section

noncomputable section

open scoped Matrix Polynomial

namespace Papers.arxiv_2407_05894

/-! ### 1. Increasing Sorted Eigenvalues & Bordered Symmetric Matrices -/

/-- Increasing enumeration `μ_0 ≤ μ_1 ≤ … ≤ μ_{n-1}` of the real eigenvalues of an `n × n`
Hermitian real matrix `A`, reversing Mathlib's decreasing `Matrix.IsHermitian.eigenvalues₀`. -/
def sortedEigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) : Fin n → ℝ :=
  fun i ↦ hA.eigenvalues₀ ⟨n - 1 - (i : ℕ), by rw [Fintype.card_fin]; omega⟩

theorem sortedEigenvalues_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    sortedEigenvalues hA = fun i : Fin n ↦ hA.eigenvalues₀
      ⟨n - 1 - (i : ℕ), by have := i.isLt; rw [Fintype.card_fin]; omega⟩ := rfl

@[simp, grind =] theorem sortedEigenvalues_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) :
    sortedEigenvalues hA i = hA.eigenvalues₀ ⟨n - 1 - (i : ℕ), by rw [Fintype.card_fin]; omega⟩ :=
  rfl

private theorem sortedEigenvalues_congr {n : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : A₁ = A₂) (h₁ : A₁.IsHermitian) (h₂ : A₂.IsHermitian) :
    sortedEigenvalues h₁ = sortedEigenvalues h₂ := by subst h; rfl

/-- The increasing eigenvalue enumeration `sortedEigenvalues hA` is monotone. -/
theorem monotone_sortedEigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Monotone (sortedEigenvalues hA) := fun i j hij ↦ by
  apply hA.eigenvalues₀_antitone
  change n - 1 - (j : ℕ) ≤ n - 1 - (i : ℕ)
  have hij' : (i : ℕ) ≤ (j : ℕ) := hij; omega

private def sortedEigenvaluesEquiv (n : ℕ) : Fin n ≃ Fin n :=
  (Fin.revPerm.trans (finCongr (Fintype.card_fin n).symm)).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))

private theorem eigenvalues_sortedEigenvaluesEquiv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) :
    hA.eigenvalues (sortedEigenvaluesEquiv n i) = sortedEigenvalues hA i := by
  simp only [sortedEigenvaluesEquiv, Equiv.trans_apply, Matrix.IsHermitian.eigenvalues,
    Equiv.symm_apply_apply, sortedEigenvalues_apply]
  congr 1; ext
  simp only [finCongr_apply, Fin.val_cast, Fin.revPerm_apply, Fin.val_rev]; omega

/-- The characteristic polynomial of a real Hermitian matrix factors over `sortedEigenvalues hA`. -/
theorem charpoly_eq_prod_sortedEigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    A.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (sortedEigenvalues hA i)) := by
  rw [hA.charpoly_eq, ← Equiv.prod_comp (sortedEigenvaluesEquiv n)]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [eigenvalues_sortedEigenvaluesEquiv]

/-- Real roots of `A.charpoly` coincide with `Set.range (sortedEigenvalues hA)`. -/
theorem isRoot_charpoly_iff_mem_range_sortedEigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (μ : ℝ) :
    A.charpoly.IsRoot μ ↔ μ ∈ Set.range (sortedEigenvalues hA) := by
  rw [Polynomial.IsRoot.def, charpoly_eq_prod_sortedEigenvalues hA, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero, Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

private def sortedEigenvector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (i : Fin n) : Fin n → ℝ :=
  ⇑(hA.eigenvectorBasis (sortedEigenvaluesEquiv n i))

private theorem sortedEigenvector_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) : sortedEigenvector hA i ≠ 0 := fun h0 ↦
  hA.eigenvectorBasis.orthonormal.ne_zero (sortedEigenvaluesEquiv n i)
    (PiLp.ext fun k ↦ congrFun h0 k)

private theorem mulVec_sortedEigenvector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) :
    A *ᵥ sortedEigenvector hA i = sortedEigenvalues hA i • sortedEigenvector hA i := by
  simpa [sortedEigenvector, eigenvalues_sortedEigenvaluesEquiv] using
    hA.mulVec_eigenvectorBasis (sortedEigenvaluesEquiv n i)

private theorem eq_sum_dotProduct_sortedEigenvector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x : Fin n → ℝ) :
    x = ∑ k : Fin n, dotProduct (sortedEigenvector hA k) x • sortedEigenvector hA k := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  have hU_star : star U = Uᵀ := by ext r s; simp [Matrix.star_apply]
  have hUU : U * Uᵀ = 1 := by
    simpa [U, hU_star] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hx : U *ᵥ (Uᵀ *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  ext r; conv_lhs => rw [← hx]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Equiv.sum_comp (sortedEigenvaluesEquiv n)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcol : U r (sortedEigenvaluesEquiv n k) = sortedEigenvector hA k r :=
    hA.eigenvectorUnitary_apply r (sortedEigenvaluesEquiv n k)
  have hrow : Uᵀ (sortedEigenvaluesEquiv n k) = sortedEigenvector hA k :=
    hA.eigenvectorUnitary_transpose_apply (sortedEigenvaluesEquiv n k)
  rw [hcol, hrow, mul_comm]

/-- The `(m + 1) × (m + 1)` bordered real matrix with principal `m × m` block `B`, border vector
`b : Fin m → ℝ` in the last column and row, and bottom-right scalar `c : ℝ`. -/
def borderedSymmMatrix {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (c : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases c b j)
    (fun i₀ ↦ Fin.lastCases (b i₀) (fun j₀ ↦ B i₀ j₀) j) i

theorem borderedSymmMatrix_def {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (c : ℝ) :
    borderedSymmMatrix B b c = Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases c b j)
      (fun i₀ ↦ Fin.lastCases (b i₀) (fun j₀ ↦ B i₀ j₀) j) i := rfl

@[simp, grind =] theorem borderedSymmMatrix_castSucc_castSucc {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (c : ℝ) (i j : Fin m) :
    borderedSymmMatrix B b c i.castSucc j.castSucc = B i j := by simp [borderedSymmMatrix_def]

@[simp, grind =] theorem borderedSymmMatrix_castSucc_last {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) (c : ℝ) (i : Fin m) :
    borderedSymmMatrix B b c i.castSucc (Fin.last m) = b i := by simp [borderedSymmMatrix_def]

@[simp, grind =] theorem borderedSymmMatrix_last_castSucc {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) (c : ℝ) (j : Fin m) :
    borderedSymmMatrix B b c (Fin.last m) j.castSucc = b j := by simp [borderedSymmMatrix_def]

@[simp, grind =] theorem borderedSymmMatrix_last_last {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) (c : ℝ) :
    borderedSymmMatrix B b c (Fin.last m) (Fin.last m) = c := by simp [borderedSymmMatrix_def]

/-- Extracting the leading `m × m` principal submatrix of `borderedSymmMatrix B b c` recovers `B`.
-/
@[simp, grind =] theorem submatrix_castSucc_borderedSymmMatrix {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (c : ℝ) :
    (borderedSymmMatrix B b c).submatrix Fin.castSucc Fin.castSucc = B := by ext i j; simp

/-- If `B` is symmetric, then `borderedSymmMatrix B b c` is symmetric. -/
theorem isSymm_borderedSymmMatrix {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    (b : Fin m → ℝ) (c : ℝ) : (borderedSymmMatrix B b c).IsSymm := by
  ext i j
  refine Fin.lastCases (Fin.lastCases ?_ (fun _ ↦ ?_) j)
    (fun _ ↦ Fin.lastCases ?_ (fun _ ↦ ?_) j) i <;> simp [hB.apply]

/-- If `B` is symmetric, then `borderedSymmMatrix B b c` is Hermitian over `ℝ`. -/
theorem isHermitian_borderedSymmMatrix {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    (b : Fin m → ℝ) (c : ℝ) : (borderedSymmMatrix B b c).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_borderedSymmMatrix hB b c)

/-! ### 2. Strict Cauchy Interlacing / Poincaré Separation Theorem -/

private theorem dotProduct_mulVec_of_isSymm {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.IsSymm) (u x : Fin m → ℝ) : dotProduct u (B *ᵥ x) = dotProduct (B *ᵥ u) x := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hB.apply j i]; ring

private theorem eigenvalues₀_congr {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : M₁ = M₂) (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian) :
    h₁.eigenvalues₀ = h₂.eigenvalues₀ := by subst h; rfl

private theorem sortedEigenvalues_borderedSymmMatrix_le {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.IsSymm) (b : Fin m → ℝ) (c : ℝ) (i : Fin m) :
    sortedEigenvalues (isHermitian_borderedSymmMatrix hB b c) i.castSucc ≤
      sortedEigenvalues (Matrix.isHermitian_iff_isSymm.mpr hB) i ∧
    sortedEigenvalues (Matrix.isHermitian_iff_isSymm.mpr hB) i ≤
      sortedEigenvalues (isHermitian_borderedSymmMatrix hB b c) i.succ := by
  let hA := isHermitian_borderedSymmMatrix hB b c
  let hBH := Matrix.isHermitian_iff_isSymm.mpr hB
  have heig_sub : (hA.submatrix Fin.castSuccEmb).eigenvalues₀ = hBH.eigenvalues₀ :=
    eigenvalues₀_congr (submatrix_castSucc_borderedSymmMatrix B b c)
      (hA.submatrix Fin.castSuccEmb) hBH
  let idxB : Fin (Fintype.card (Fin m)) := ⟨m - 1 - (i : ℕ), by rw [Fintype.card_fin]; omega⟩
  constructor
  · have hlow := hA.eigenvalues₀_le_eigenvalues₀_submatrix Fin.castSuccEmb idxB
    rw [heig_sub] at hlow
    refine le_trans (le_of_eq ?_) hlow
    rw [sortedEigenvalues_apply]; congr 1; apply Fin.ext
    simp only [idxB, Fin.val_castSucc, Fin.val_cast, Fin.val_addNat, Fintype.card_fin]; omega
  · have hhigh := hA.eigenvalues₀_submatrix_le Fin.castSuccEmb idxB
    rw [heig_sub] at hhigh
    refine le_trans hhigh (le_of_eq ?_)
    rw [sortedEigenvalues_apply]; congr 1; apply Fin.ext
    simp only [idxB, Fin.val_castLE, Fin.val_succ]; omega

/-- **Strict Cauchy Interlacing / Poincaré Separation Theorem**: if a real symmetric matrix `B`
has strictly increasing eigenvalues and no nonzero eigenvector orthogonal to `b`, then the
eigenvalues of `borderedSymmMatrix B b c` are strictly increasing and strictly interlace those of
`B`. -/
theorem strict_interlacing_borderedSymmMatrix {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.IsSymm) (b : Fin m → ℝ) (c : ℝ)
    (hB_strict : StrictMono (sortedEigenvalues (Matrix.isHermitian_iff_isSymm.mpr hB)))
    (hb : ∀ v : Fin m → ℝ, v ≠ 0 → (∃ lam : ℝ, B *ᵥ v = lam • v) → dotProduct v b ≠ 0) :
    StrictMono (sortedEigenvalues (isHermitian_borderedSymmMatrix hB b c)) ∧
      ∀ i : Fin m,
        sortedEigenvalues (isHermitian_borderedSymmMatrix hB b c) i.castSucc <
          sortedEigenvalues (Matrix.isHermitian_iff_isSymm.mpr hB) i ∧
        sortedEigenvalues (Matrix.isHermitian_iff_isSymm.mpr hB) i <
          sortedEigenvalues (isHermitian_borderedSymmMatrix hB b c) i.succ := by
  let A := borderedSymmMatrix B b c
  let hA := isHermitian_borderedSymmMatrix hB b c
  let hBH := Matrix.isHermitian_iff_isSymm.mpr hB
  have hne : ∀ (j : Fin (m + 1)) (i : Fin m),
      sortedEigenvalues hA j ≠ sortedEigenvalues hBH i := by
    intro j i heq
    let μ := sortedEigenvalues hBH i
    let w := sortedEigenvector hA j
    have hw : w ≠ 0 := sortedEigenvector_ne_zero hA j
    have hAw : A *ᵥ w = μ • w := by have hm := mulVec_sortedEigenvector hA j; rwa [heq] at hm
    let x : Fin m → ℝ := fun k ↦ w k.castSucc
    let t : ℝ := w (Fin.last m)
    have htop : ∀ r : Fin m, (B *ᵥ x) r + t * b r = μ * x r := fun r ↦ by
      have hrow := congrFun hAw r.castSucc
      simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
        borderedSymmMatrix_castSucc_castSucc, borderedSymmMatrix_castSucc_last, Pi.smul_apply,
        smul_eq_mul] at hrow ⊢
      change (∑ k : Fin m, B r k * w k.castSucc) + w (Fin.last m) * b r = μ * w r.castSucc
      linarith
    have hbot : dotProduct b x + c * t = μ * t := by
      simpa only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
        borderedSymmMatrix_last_castSucc, borderedSymmMatrix_last_last, Pi.smul_apply,
        smul_eq_mul] using congrFun hAw (Fin.last m)
    have hproj : ∀ k : Fin m,
        (sortedEigenvalues hBH k - μ) * dotProduct (sortedEigenvector hBH k) x +
          t * dotProduct (sortedEigenvector hBH k) b = 0 := fun k ↦ by
      let q := sortedEigenvector hBH k
      have h1 : dotProduct q (B *ᵥ x) + t * dotProduct q b = μ * dotProduct q x := by
        simp only [dotProduct, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by linear_combination q r * htop r
      rw [dotProduct_mulVec_of_isSymm hB q x, mulVec_sortedEigenvector, smul_dotProduct,
        smul_eq_mul] at h1
      linarith
    have hqi_b : dotProduct (sortedEigenvector hBH i) b ≠ 0 :=
      hb (sortedEigenvector hBH i) (sortedEigenvector_ne_zero hBH i)
        ⟨sortedEigenvalues hBH i, mulVec_sortedEigenvector hBH i⟩
    have ht0 : t = 0 := by
      have hi := hproj i; simp only [μ, sub_self, zero_mul, zero_add] at hi
      exact (mul_eq_zero.mp hi).resolve_right hqi_b
    have hcoeff_zero : ∀ k : Fin m, k ≠ i →
        dotProduct (sortedEigenvector hBH k) x = 0 := fun k hki ↦ by
      have hk := hproj k; rw [ht0, zero_mul, add_zero] at hk
      exact (mul_eq_zero.mp hk).resolve_left (sub_ne_zero.mpr (hB_strict.injective.ne hki))
    have hx_eq : x = dotProduct (sortedEigenvector hBH i) x • sortedEigenvector hBH i := by
      conv_lhs => rw [eq_sum_dotProduct_sortedEigenvector hBH x]
      exact Finset.sum_eq_single i (fun k _ hki ↦ by rw [hcoeff_zero k hki, zero_smul])
        (fun hi_mem ↦ absurd (Finset.mem_univ i) hi_mem)
    have hci_ne : dotProduct (sortedEigenvector hBH i) x ≠ 0 := fun hci ↦ hw <| by
      have hx0 : x = 0 := by rw [hx_eq, hci, zero_smul]
      ext l; exact Fin.lastCases ht0 (fun r ↦ congrFun hx0 r) l
    rw [ht0, mul_zero, add_zero, mul_zero, dotProduct_comm, hx_eq, smul_dotProduct,
      smul_eq_mul] at hbot
    exact mul_ne_zero hci_ne hqi_b hbot
  have hinter : ∀ i : Fin m,
      sortedEigenvalues hA i.castSucc < sortedEigenvalues hBH i ∧
      sortedEigenvalues hBH i < sortedEigenvalues hA i.succ := fun i ↦ by
    obtain ⟨hle1, hle2⟩ := sortedEigenvalues_borderedSymmMatrix_le hB b c i
    exact ⟨lt_of_le_of_ne hle1 (hne i.castSucc i), lt_of_le_of_ne hle2 (hne i.succ i).symm⟩
  exact ⟨Fin.strictMono_iff_lt_succ.mpr fun i ↦ (hinter i).1.trans (hinter i).2, hinter⟩

private theorem charmatrix_submatrix_injective {R : Type*} [CommRing R] {m n : Type*}
    [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n] (M : Matrix n n R) {f : m → n}
    (hf : Function.Injective f) : M.charmatrix.submatrix f f = (M.submatrix f f).charmatrix := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, hf.ne hij]

/-- When `b = 0`, `(borderedSymmMatrix B 0 c).charpoly = B.charpoly * (X - C c)`. -/
theorem charpoly_borderedSymmMatrix_zero_border {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) :
    (borderedSymmMatrix B 0 c).charpoly = B.charpoly * (Polynomial.X - Polynomial.C c) := by
  change (borderedSymmMatrix B 0 c).charmatrix.det = B.charpoly * (Polynomial.X - Polynomial.C c)
  rw [Matrix.det_succ_row _ (Fin.last m), Fin.sum_univ_castSucc]
  have hsum : ∑ j : Fin m,
      (-1 : ℝ[X]) ^ ((Fin.last m : ℕ) + (j.castSucc : ℕ)) *
        (borderedSymmMatrix B 0 c).charmatrix (Fin.last m) j.castSucc *
        ((borderedSymmMatrix B 0 c).charmatrix.submatrix
          (Fin.last m).succAbove j.castSucc.succAbove).det = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      simp [Matrix.charmatrix_apply_ne _ _ _ (Fin.castSucc_lt_last j).ne']
  rw [hsum, zero_add, Fin.succAbove_last, Fin.val_last,
    charmatrix_submatrix_injective _ (Fin.castSucc_injective m),
    submatrix_castSucc_borderedSymmMatrix, Matrix.charmatrix_apply_eq,
    borderedSymmMatrix_last_last, Even.neg_one_pow ⟨m, rfl⟩, one_mul]
  exact mul_comm _ _

/-- When `b = 0`, the eigenvalues of `borderedSymmMatrix B 0 c` are those of `B` together with `c`.
-/
theorem mem_range_sortedEigenvalues_borderedSymmMatrix_zero_border_iff {m : ℕ}
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm) (c μ : ℝ) :
    μ ∈ Set.range (sortedEigenvalues (isHermitian_borderedSymmMatrix hB 0 c)) ↔
      μ ∈ Set.range (sortedEigenvalues (Matrix.isHermitian_iff_isSymm.mpr hB)) ∨ μ = c := by
  rw [← isRoot_charpoly_iff_mem_range_sortedEigenvalues (isHermitian_borderedSymmMatrix hB 0 c),
    ← isRoot_charpoly_iff_mem_range_sortedEigenvalues (Matrix.isHermitian_iff_isSymm.mpr hB),
    charpoly_borderedSymmMatrix_zero_border, Polynomial.IsRoot.def, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero]
  rfl

/-! ### 3. Symmetric Tridiagonal Jacobi Matrices & Three-Term Polynomial Root Interlacing -/

/-- Bordered block decomposition of `Polynomial.jacobiMatrix α γ (k + 1)` into leading principal
block `Polynomial.jacobiMatrix α γ k`, border vector `(0, …, 0, γ k)`, and bottom-right entry
`α k`. -/
theorem jacobiMatrix_succ_eq_borderedSymmMatrix (α γ : ℕ → ℝ) (k : ℕ) :
    Polynomial.jacobiMatrix α γ (k + 1) =
      borderedSymmMatrix (Polynomial.jacobiMatrix α γ k)
        (fun i : Fin k ↦ if (i : ℕ) + 1 = k then γ k else 0) (α k) := by
  ext i j
  refine Fin.lastCases (Fin.lastCases ?_ (fun j₀ ↦ ?_) j)
    (fun i₀ ↦ Fin.lastCases ?_ (fun j₀ ↦ ?_) j) i
  · simp
  · simp only [borderedSymmMatrix_last_castSucc, Polynomial.jacobiMatrix_apply, Fin.val_last,
      Fin.val_castSucc]
    have hj : (j₀ : ℕ) < k := j₀.isLt
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp only [borderedSymmMatrix_castSucc_last, Polynomial.jacobiMatrix_apply, Fin.val_castSucc,
      Fin.val_last]
    have hi : (i₀ : ℕ) < k := i₀.isLt
    rw [ite_eq_right (by omega)]
    by_cases hik : (i₀ : ℕ) + 1 = k
    · rw [ite_eq_left hik, ite_eq_left hik]
    · rw [ite_eq_right hik, ite_eq_right (by omega), ite_eq_right hik]
  · simp [Polynomial.jacobiMatrix_apply]

@[simp] private theorem submatrix_castSucc_jacobiMatrix (α γ : ℕ → ℝ) (k : ℕ) :
    (Polynomial.jacobiMatrix α γ (k + 1)).submatrix Fin.castSucc Fin.castSucc =
      Polynomial.jacobiMatrix α γ k := by
  rw [jacobiMatrix_succ_eq_borderedSymmMatrix, submatrix_castSucc_borderedSymmMatrix]

private theorem charmatrix_jacobiMatrix_minor_det (α γ : ℕ → ℝ) (k : ℕ) :
    (((Polynomial.jacobiMatrix α γ (k + 2)).charmatrix).submatrix Fin.castSucc
      ((Fin.last k).castSucc.succAbove)).det =
      -Polynomial.C (γ (k + 1)) * (Polynomial.jacobiMatrix α γ k).charpoly := by
  set M := (Polynomial.jacobiMatrix α γ (k + 2)).charmatrix
  set N := M.submatrix Fin.castSucc ((Fin.last k).castSucc.succAbove)
  have hcol_last : (Fin.last k).castSucc.succAbove (Fin.last k) = Fin.last (k + 1) := by
    ext; simp [Fin.succAbove]
  have hcol_cast : ∀ j₀ : Fin k,
      (Fin.last k).castSucc.succAbove j₀.castSucc = j₀.castSucc.castSucc := fun j₀ ↦ by
    ext; simp [Fin.succAbove, Fin.lt_def, j₀.isLt]
  have hlast_entry : N (Fin.last k) (Fin.last k) = -Polynomial.C (γ (k + 1)) := by
    simp only [N, M, Matrix.submatrix_apply, hcol_last]
    have hne : (Fin.last k).castSucc ≠ Fin.last (k + 1) := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    rw [Matrix.charmatrix_apply_ne _ _ _ hne, Polynomial.jacobiMatrix_apply, Fin.val_castSucc,
      Fin.val_last, Fin.val_last, ite_eq_right (by omega), ite_eq_left rfl]
  have hzero_col : ∀ i₀ : Fin k, N i₀.castSucc (Fin.last k) = 0 := fun i₀ ↦ by
    simp only [N, M, Matrix.submatrix_apply, hcol_last]
    have hi₀ : (i₀ : ℕ) < k := i₀.isLt
    have hne : i₀.castSucc.castSucc ≠ Fin.last (k + 1) := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega
    rw [Matrix.charmatrix_apply_ne _ _ _ hne, Polynomial.jacobiMatrix_apply, Fin.val_castSucc,
      Fin.val_castSucc, Fin.val_last, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), Polynomial.C_0, neg_zero]
  have hsub : N.submatrix Fin.castSucc Fin.castSucc =
      (Polynomial.jacobiMatrix α γ k).charmatrix := by
    have h1 := charmatrix_submatrix_injective (Polynomial.jacobiMatrix α γ (k + 2))
      ((Fin.castSucc_injective (k + 1)).comp (Fin.castSucc_injective k))
    rw [show (Polynomial.jacobiMatrix α γ (k + 2)).submatrix (Fin.castSucc ∘ Fin.castSucc)
          (Fin.castSucc ∘ Fin.castSucc) = Polynomial.jacobiMatrix α γ k by
        rw [← Matrix.submatrix_submatrix, submatrix_castSucc_jacobiMatrix,
          submatrix_castSucc_jacobiMatrix]] at h1
    refine Matrix.ext fun i₀ j₀ ↦ ?_
    simpa only [N, M, Matrix.submatrix_apply, hcol_cast, Function.comp_apply] using
      congrArg (fun P ↦ P i₀ j₀) h1
  rw [Matrix.det_succ_column N (Fin.last k), Fin.sum_univ_castSucc]
  have hsum : ∑ i₀ : Fin k,
      (-1 : ℝ[X]) ^ ((i₀.castSucc : ℕ) + (Fin.last k : ℕ)) * N i₀.castSucc (Fin.last k) *
        (N.submatrix i₀.castSucc.succAbove (Fin.last k).succAbove).det = 0 :=
    Finset.sum_eq_zero fun i₀ _ ↦ by rw [hzero_col i₀, mul_zero, zero_mul]
  rw [hsum, zero_add, Fin.succAbove_last, Fin.val_last, Even.neg_one_pow ⟨k, rfl⟩, one_mul,
    hlast_entry, hsub]
  rfl

/-- Three-term Laplace recurrence for the characteristic polynomial of
`Polynomial.jacobiMatrix α γ`. -/
theorem charpoly_jacobiMatrix_add_two (α γ : ℕ → ℝ) (k : ℕ) :
    (Polynomial.jacobiMatrix α γ (k + 2)).charpoly =
      (Polynomial.X - Polynomial.C (α (k + 1))) *
          (Polynomial.jacobiMatrix α γ (k + 1)).charpoly -
        Polynomial.C (γ (k + 1) ^ 2) * (Polynomial.jacobiMatrix α γ k).charpoly := by
  rw [Matrix.charpoly,
    Matrix.det_succ_row (Polynomial.jacobiMatrix α γ (k + 2)).charmatrix (Fin.last (k + 1)),
    Fin.sum_univ_castSucc]
  have htop : (Polynomial.jacobiMatrix α γ (k + 2)).charmatrix.submatrix Fin.castSucc
      Fin.castSucc = (Polynomial.jacobiMatrix α γ (k + 1)).charmatrix := by
    rw [charmatrix_submatrix_injective _ (Fin.castSucc_injective (k + 1)),
      submatrix_castSucc_jacobiMatrix]
  have hsum : ∑ j : Fin (k + 1),
      (-1 : ℝ[X]) ^ ((Fin.last (k + 1) : ℕ) + (j.castSucc : ℕ)) *
        (Polynomial.jacobiMatrix α γ (k + 2)).charmatrix (Fin.last (k + 1)) j.castSucc *
        ((Polynomial.jacobiMatrix α γ (k + 2)).charmatrix.submatrix
          (Fin.last (k + 1)).succAbove j.castSucc.succAbove).det =
      -Polynomial.C (γ (k + 1) ^ 2) * (Polynomial.jacobiMatrix α γ k).charpoly := by
    rw [Finset.sum_eq_single (Fin.last k)]
    · have hne : Fin.last (k + 1) ≠ (Fin.last k).castSucc := (Fin.castSucc_lt_last _).ne'
      have hentry :
          (Polynomial.jacobiMatrix α γ (k + 2)).charmatrix (Fin.last (k + 1))
            (Fin.last k).castSucc = -Polynomial.C (γ (k + 1)) := by
        rw [Matrix.charmatrix_apply_ne _ _ _ hne, Polynomial.jacobiMatrix_apply, Fin.val_last,
          Fin.val_castSucc, Fin.val_last, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left rfl]
      have hsign : (-1 : ℝ[X]) ^ ((Fin.last (k + 1) : ℕ) + ((Fin.last k).castSucc : ℕ)) = -1 := by
        simp only [Fin.val_last, Fin.val_castSucc]; exact Odd.neg_one_pow ⟨k, by omega⟩
      rw [Fin.succAbove_last, hsign, hentry, charmatrix_jacobiMatrix_minor_det, sq,
        Polynomial.C_mul]
      ring
    · intro j _ hj
      have hj_lt : (j : ℕ) < k := by
        have h1 : (j : ℕ) < k + 1 := j.isLt
        have h2 : (j : ℕ) ≠ k := fun hv ↦ hj (Fin.ext (by simp [hv]))
        omega
      have hentry : (Polynomial.jacobiMatrix α γ (k + 2)).charmatrix
          (Fin.last (k + 1)) j.castSucc = 0 := by
        rw [Matrix.charmatrix_apply_ne _ _ _ (Fin.castSucc_lt_last j).ne',
          Polynomial.jacobiMatrix_apply, Fin.val_last, Fin.val_castSucc,
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          Polynomial.C_0, neg_zero]
      rw [hentry, mul_zero, zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  have hdiag : (Polynomial.jacobiMatrix α γ (k + 2)).charmatrix
      (Fin.last (k + 1)) (Fin.last (k + 1)) = Polynomial.X - Polynomial.C (α (k + 1)) := by
    rw [Matrix.charmatrix_apply_eq, Polynomial.jacobiMatrix_apply, Fin.val_last, ite_eq_left rfl]
  rw [hsum, Fin.succAbove_last, Fin.val_last, Even.neg_one_pow ⟨k + 1, rfl⟩, one_mul, hdiag, htop]
  change -Polynomial.C (γ (k + 1) ^ 2) * (Polynomial.jacobiMatrix α γ k).charpoly +
      (Polynomial.X - Polynomial.C (α (k + 1))) *
        (Polynomial.jacobiMatrix α γ (k + 1)).charpoly = _
  ring

/-- Monic polynomial sequence defined by the three-term recurrence
`p₀ = 1`, `p₁ = X - C (α 0)`, and
`p_{k+2} = (X - C (α (k + 1))) * p_{k+1} - C (β (k + 1)) * p_k`. -/
def monicThreeTermPoly {R : Type*} [CommRing R] (α β : ℕ → R) : ℕ → R[X]
  | 0 => 1
  | 1 => Polynomial.X - Polynomial.C (α 0)
  | k + 2 => (Polynomial.X - Polynomial.C (α (k + 1))) * monicThreeTermPoly α β (k + 1) -
      Polynomial.C (β (k + 1)) * monicThreeTermPoly α β k

@[simp] theorem monicThreeTermPoly_zero {R : Type*} [CommRing R] (α β : ℕ → R) :
    monicThreeTermPoly α β 0 = 1 := rfl

@[simp] theorem monicThreeTermPoly_one {R : Type*} [CommRing R] (α β : ℕ → R) :
    monicThreeTermPoly α β 1 = Polynomial.X - Polynomial.C (α 0) := rfl

theorem monicThreeTermPoly_add_two {R : Type*} [CommRing R] (α β : ℕ → R) (k : ℕ) :
    monicThreeTermPoly α β (k + 2) =
      (Polynomial.X - Polynomial.C (α (k + 1))) * monicThreeTermPoly α β (k + 1) -
        Polynomial.C (β (k + 1)) * monicThreeTermPoly α β k := rfl

private theorem monic_and_degree_monicThreeTermPoly {R : Type*} [CommRing R] [Nontrivial R]
    (α β : ℕ → R) (n : ℕ) :
    (monicThreeTermPoly α β n).Monic ∧ (monicThreeTermPoly α β n).degree = (n : WithBot ℕ) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨Polynomial.monic_one, by simp⟩
  | one => exact ⟨Polynomial.monic_X_sub_C (α 0), by simp⟩
  | more k ih0 ih1 =>
    rw [monicThreeTermPoly_add_two]
    have hq_mon : ((Polynomial.X - Polynomial.C (α (k + 1))) *
        monicThreeTermPoly α β (k + 1)).Monic :=
      (Polynomial.monic_X_sub_C (α (k + 1))).mul ih1.1
    have hq_deg : ((Polynomial.X - Polynomial.C (α (k + 1))) *
        monicThreeTermPoly α β (k + 1)).degree = ((k + 2 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_mul' (by
            rw [(Polynomial.monic_X_sub_C (α (k + 1))).leadingCoeff, ih1.1.leadingCoeff, mul_one]
            exact one_ne_zero),
        Polynomial.degree_X_sub_C, ih1.2]
      exact_mod_cast Nat.add_comm 1 (k + 1)
    have hr_deg : (Polynomial.C (β (k + 1)) * monicThreeTermPoly α β k).degree <
        ((Polynomial.X - Polynomial.C (α (k + 1))) * monicThreeTermPoly α β (k + 1)).degree := by
      rw [hq_deg]
      exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr
        ((Polynomial.natDegree_C_mul_le (β (k + 1)) (monicThreeTermPoly α β k)).trans_lt
          (by rw [Polynomial.natDegree_eq_of_degree_eq_some ih0.2]; omega)))
    exact ⟨hq_mon.sub_of_left hr_deg,
      (Polynomial.degree_sub_eq_left_of_degree_lt hr_deg).trans hq_deg⟩

theorem monic_monicThreeTermPoly {R : Type*} [CommRing R] [Nontrivial R] (α β : ℕ → R) (n : ℕ) :
    (monicThreeTermPoly α β n).Monic := (monic_and_degree_monicThreeTermPoly α β n).1

theorem natDegree_monicThreeTermPoly {R : Type*} [CommRing R] [Nontrivial R] (α β : ℕ → R)
    (n : ℕ) : (monicThreeTermPoly α β n).natDegree = n :=
  Polynomial.natDegree_eq_of_degree_eq_some (monic_and_degree_monicThreeTermPoly α β n).2

/-- Whenever `γ k ^ 2 = β k` for all `1 ≤ k < m`, `(Polynomial.jacobiMatrix α γ m).charpoly`
coincides with `monicThreeTermPoly α β m`. -/
theorem charpoly_jacobiMatrix_eq_monicThreeTerm (α γ β : ℕ → ℝ) (m : ℕ)
    (hγβ : ∀ k, 1 ≤ k → k < m → γ k ^ 2 = β k) :
    (Polynomial.jacobiMatrix α γ m).charpoly = monicThreeTermPoly α β m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [monicThreeTermPoly_one]
    change (Polynomial.jacobiMatrix α γ 1).charmatrix.det = _
    rw [Matrix.det_fin_one, Matrix.charmatrix_apply_eq]; simp
  | more k ih0 ih1 =>
    rw [charpoly_jacobiMatrix_add_two, monicThreeTermPoly_add_two,
      ih1 (fun r hr1 hr2 ↦ hγβ r hr1 (by omega)), ih0 (fun r hr1 hr2 ↦ hγβ r hr1 (by omega)),
      hγβ (k + 1) (by omega) (by omega)]

/-- **Backward tridiagonal sweep**: if all off-diagonal entries `γ 1, …, γ k` are nonzero, then
every nonzero eigenvector of `Polynomial.jacobiMatrix α γ (k + 1)` has nonzero last entry. -/
theorem eigenvector_jacobiMatrix_succ_last_ne_zero {α γ : ℕ → ℝ} {k : ℕ}
    (hγ : ∀ r, 1 ≤ r → r < k + 1 → γ r ≠ 0) {v : Fin (k + 1) → ℝ} (hv : v ≠ 0)
    {lam : ℝ} (heig : Polynomial.jacobiMatrix α γ (k + 1) *ᵥ v = lam • v) :
    v (Fin.last k) ≠ 0 := fun hlast ↦ hv <| by
  have htail : ∀ d : ℕ, d ≤ k → ∀ i : Fin (k + 1), k - d ≤ (i : ℕ) → v i = 0 := by
    intro d; induction d with
    | zero =>
      intro _ i hi
      rw [show i = Fin.last k from Fin.ext (by simp; omega), hlast]
    | succ d ih =>
      intro hd1 i hi
      set r : ℕ := k - d
      have hr1 : 1 ≤ r := by omega
      have hrk : r < k + 1 := by omega
      have ih' := ih (by omega)
      set rowIdx : Fin (k + 1) := ⟨r, hrk⟩
      set prevIdx : Fin (k + 1) := ⟨r - 1, by omega⟩
      have hrow := congrFun heig rowIdx
      rw [Pi.smul_apply, smul_eq_mul, ih' rowIdx (by change k - d ≤ r; omega), mul_zero] at hrow
      simp only [Matrix.mulVec, dotProduct] at hrow
      rw [Finset.sum_eq_single prevIdx] at hrow
      · have hentry : Polynomial.jacobiMatrix α γ (k + 1) rowIdx prevIdx = γ r := by
          rw [Polynomial.jacobiMatrix_apply]
          have hv1 : (rowIdx : ℕ) = r := rfl
          have hv2 : (prevIdx : ℕ) = r - 1 := rfl
          rw [hv1, hv2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [hentry] at hrow
        have hprev0 : v prevIdx = 0 := (mul_eq_zero.mp hrow).resolve_left (hγ r hr1 hrk)
        by_cases hiprev : (i : ℕ) = r - 1
        · rw [show i = prevIdx from Fin.ext hiprev, hprev0]
        · exact ih' i (by omega)
      · intro j _ hj
        by_cases hjr : r ≤ (j : ℕ)
        · rw [ih' j hjr, mul_zero]
        · have hj_lt : (j : ℕ) < r - 1 := by
            have hj_ne : (j : ℕ) ≠ r - 1 := fun hv' ↦ hj (Fin.ext hv')
            omega
          have hentry : Polynomial.jacobiMatrix α γ (k + 1) rowIdx j = 0 := by
            rw [Polynomial.jacobiMatrix_apply]
            have hv1 : (rowIdx : ℕ) = r := rfl
            rw [hv1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [hentry, zero_mul]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  ext i; exact htail k le_rfl i (by omega)

/-- Formulation of `eigenvector_jacobiMatrix_succ_last_ne_zero` for arbitrary `m ≥ 1`. -/
theorem eigenvector_jacobiMatrix_last_ne_zero {α γ : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hγ : ∀ k, 1 ≤ k → k < m → γ k ≠ 0) {v : Fin m → ℝ} (hv : v ≠ 0)
    {lam : ℝ} (heig : Polynomial.jacobiMatrix α γ m *ᵥ v = lam • v) :
    v ⟨m - 1, by omega⟩ ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact eigenvector_jacobiMatrix_succ_last_ne_zero hγ hv heig

private theorem dotProduct_tridiagBorder_ne_zero {α γ : ℕ → ℝ} {k : ℕ}
    (hγ : ∀ r, 1 ≤ r → r ≤ k + 1 → γ r ≠ 0) {v : Fin (k + 1) → ℝ} (hv : v ≠ 0)
    (heig : ∃ lam : ℝ, Polynomial.jacobiMatrix α γ (k + 1) *ᵥ v = lam • v) :
    dotProduct v (fun i : Fin (k + 1) ↦ if (i : ℕ) + 1 = k + 1 then γ (k + 1) else 0) ≠ 0 := by
  rcases heig with ⟨lam, hlam⟩
  have hlast := eigenvector_jacobiMatrix_succ_last_ne_zero
    (fun r hr1 hr2 ↦ hγ r hr1 (by omega)) hv hlam
  have hdot : dotProduct v (fun i : Fin (k + 1) ↦ if (i : ℕ) + 1 = k + 1 then γ (k + 1) else 0) =
      v (Fin.last k) * γ (k + 1) := by
    simp only [dotProduct]
    rw [Finset.sum_eq_single (Fin.last k)]
    · simp
    · intro i _ hi
      rw [ite_eq_right (fun hv' ↦ hi (Fin.ext (by simp; omega))), mul_zero]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  rw [hdot]
  exact mul_ne_zero hlast (hγ (k + 1) (by omega) le_rfl)

/-- Every Jacobi matrix `Polynomial.jacobiMatrix α γ m` with nonzero off-diagonal entries
`γ 1, …, γ (m - 1)` has `m` strictly increasing real eigenvalues. -/
theorem strictMono_sortedEigenvalues_jacobiMatrix (α γ : ℕ → ℝ) (m : ℕ)
    (hγ : ∀ k, 1 ≤ k → k < m → γ k ≠ 0) :
    StrictMono (sortedEigenvalues (Polynomial.jacobiMatrix_isHermitian α γ m)) := by
  induction m with
  | zero => exact fun a ↦ a.elim0
  | succ k ih =>
    rcases k with _ | k'
    · intro a b hab
      have ha : (a : ℕ) < 1 := a.isLt; have hb : (b : ℕ) < 1 := b.isLt
      have hab' : (a : ℕ) < (b : ℕ) := hab; omega
    · have hstrict := (strict_interlacing_borderedSymmMatrix
        (Polynomial.jacobiMatrix_isSymm α γ (k' + 1))
        (fun i ↦ if (i : ℕ) + 1 = k' + 1 then γ (k' + 1) else 0) (α (k' + 1))
        (ih fun r hr1 hr2 ↦ hγ r hr1 (by omega))
        (fun _ hv heig ↦ dotProduct_tridiagBorder_ne_zero
          (fun r hr1 hr2 ↦ hγ r hr1 (by omega)) hv heig)).1
      rwa [sortedEigenvalues_congr (jacobiMatrix_succ_eq_borderedSymmMatrix α γ (k' + 1))
        (Polynomial.jacobiMatrix_isHermitian α γ (k' + 2)) _]

/-- Strict eigenvalue interlacing between consecutive Jacobi matrices
`Polynomial.jacobiMatrix α γ n` and `Polynomial.jacobiMatrix α γ (n + 1)` when `1 ≤ n` and
`γ 1, …, γ n` are nonzero. -/
theorem strict_interlacing_jacobiMatrix {α γ : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hγ : ∀ k, 1 ≤ k → k ≤ n → γ k ≠ 0) :
    StrictMono (sortedEigenvalues (Polynomial.jacobiMatrix_isHermitian α γ n)) ∧
      StrictMono (sortedEigenvalues (Polynomial.jacobiMatrix_isHermitian α γ (n + 1))) ∧
      ∀ i : Fin n,
        sortedEigenvalues (Polynomial.jacobiMatrix_isHermitian α γ (n + 1)) i.castSucc <
          sortedEigenvalues (Polynomial.jacobiMatrix_isHermitian α γ n) i ∧
        sortedEigenvalues (Polynomial.jacobiMatrix_isHermitian α γ n) i <
          sortedEigenvalues (Polynomial.jacobiMatrix_isHermitian α γ (n + 1)) i.succ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hstrict_n := strictMono_sortedEigenvalues_jacobiMatrix α γ (k + 1)
    (fun r hr1 hr2 ↦ hγ r hr1 (by omega))
  let bVec : Fin (k + 1) → ℝ := fun i ↦ if (i : ℕ) + 1 = k + 1 then γ (k + 1) else 0
  obtain ⟨hstrict_succ, hinter⟩ := strict_interlacing_borderedSymmMatrix
    (Polynomial.jacobiMatrix_isSymm α γ (k + 1)) bVec (α (k + 1)) hstrict_n
    (fun _ hv heig ↦ dotProduct_tridiagBorder_ne_zero hγ hv heig)
  have hcongr := sortedEigenvalues_congr (jacobiMatrix_succ_eq_borderedSymmMatrix α γ (k + 1))
    (Polynomial.jacobiMatrix_isHermitian α γ (k + 2))
    (isHermitian_borderedSymmMatrix (Polynomial.jacobiMatrix_isSymm α γ (k + 1)) bVec (α (k + 1)))
  rw [← hcongr] at hstrict_succ hinter
  exact ⟨hstrict_n, hstrict_succ, hinter⟩

/-- For every `n : ℕ`, if `0 < β k` for `1 ≤ k < n`, then `monicThreeTermPoly α β n` has `n`
strictly increasing real roots. -/
theorem exists_strictMono_roots_monicThreeTerm (n : ℕ) {α β : ℕ → ℝ}
    (hβ : ∀ k, 1 ≤ k → k < n → 0 < β k) :
    ∃ r : Fin n → ℝ, StrictMono r ∧
      ∀ i : Fin n, (monicThreeTermPoly α β n).IsRoot (r i) := by
  let γ : ℕ → ℝ := fun k ↦ Real.sqrt (β k)
  refine ⟨sortedEigenvalues (Polynomial.jacobiMatrix_isHermitian α γ n),
    strictMono_sortedEigenvalues_jacobiMatrix α γ n
      (fun k hk1 hk2 ↦ Real.sqrt_ne_zero'.mpr (hβ k hk1 hk2)), fun i ↦ ?_⟩
  rw [← charpoly_jacobiMatrix_eq_monicThreeTerm α γ β n
      (fun k hk1 hk2 ↦ Real.sq_sqrt (hβ k hk1 hk2).le),
    isRoot_charpoly_iff_mem_range_sortedEigenvalues (Polynomial.jacobiMatrix_isHermitian α γ n)]
  exact ⟨i, rfl⟩

/-- **Strict Root Interlacing for Three-Term Orthogonal Polynomials**: for `1 ≤ n` and positive
recurrence coefficients `β 1, …, β n > 0`, `monicThreeTermPoly α β n` and
`monicThreeTermPoly α β (n + 1)` admit strictly increasing real root tuples `r_n` and `r_succ`
satisfying `r_succ i.castSucc < r_n i < r_succ i.succ` for every `i : Fin n`. -/
theorem strict_interlacing_monicThreeTerm {n : ℕ} (hn : 1 ≤ n) {α β : ℕ → ℝ}
    (hβ : ∀ k, 1 ≤ k → k ≤ n → 0 < β k) :
    ∃ (r_n : Fin n → ℝ) (r_succ : Fin (n + 1) → ℝ),
      StrictMono r_n ∧ StrictMono r_succ ∧
      (∀ i : Fin n, (monicThreeTermPoly α β n).IsRoot (r_n i)) ∧
      (∀ j : Fin (n + 1), (monicThreeTermPoly α β (n + 1)).IsRoot (r_succ j)) ∧
      ∀ i : Fin n, r_succ i.castSucc < r_n i ∧ r_n i < r_succ i.succ := by
  let γ : ℕ → ℝ := fun k ↦ Real.sqrt (β k)
  obtain ⟨hstrict_n, hstrict_succ, hinter⟩ :=
    strict_interlacing_jacobiMatrix (α := α) (γ := γ) hn
      (fun k hk1 hk2 ↦ Real.sqrt_ne_zero'.mpr (hβ k hk1 hk2))
  refine ⟨sortedEigenvalues (Polynomial.jacobiMatrix_isHermitian α γ n),
    sortedEigenvalues (Polynomial.jacobiMatrix_isHermitian α γ (n + 1)),
    hstrict_n, hstrict_succ, fun i ↦ ?_, fun j ↦ ?_, hinter⟩
  · rw [← charpoly_jacobiMatrix_eq_monicThreeTerm α γ β n
        (fun k hk1 hk2 ↦ Real.sq_sqrt (hβ k hk1 (by omega)).le),
      isRoot_charpoly_iff_mem_range_sortedEigenvalues (Polynomial.jacobiMatrix_isHermitian α γ n)]
    exact ⟨i, rfl⟩
  · rw [← charpoly_jacobiMatrix_eq_monicThreeTerm α γ β (n + 1)
        (fun k hk1 hk2 ↦ Real.sq_sqrt (hβ k hk1 (by omega)).le),
      isRoot_charpoly_iff_mem_range_sortedEigenvalues
        (Polynomial.jacobiMatrix_isHermitian α γ (n + 1))]
    exact ⟨j, rfl⟩

private def interleaveTuples {n : ℕ} (r_succ : Fin (n + 1) → ℝ) (r_n : Fin n → ℝ) :
    Fin (2 * n + 1) → ℝ :=
  fun k ↦ if hk : (k : ℕ) % 2 = 0 then r_succ ⟨(k : ℕ) / 2, by omega⟩
    else r_n ⟨(k : ℕ) / 2, by omega⟩

private theorem strictMono_interleaveTuples {n : ℕ} {r_succ : Fin (n + 1) → ℝ}
    {r_n : Fin n → ℝ}
    (hinter : ∀ i : Fin n, r_succ i.castSucc < r_n i ∧ r_n i < r_succ i.succ) :
    StrictMono (interleaveTuples r_succ r_n) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
  have hk_lt : (k : ℕ) < 2 * n := k.isLt
  simp only [interleaveTuples, Fin.val_castSucc, Fin.val_succ]
  split_ifs with h1 h2 h2
  · omega
  · have hlt := (hinter ⟨(k : ℕ) / 2, by omega⟩).1
    have hidx2 : (⟨(k : ℕ) / 2, by omega⟩ : Fin n) =
        ⟨((k : ℕ) + 1) / 2, by omega⟩ := Fin.ext (by simp; omega)
    exact hidx2 ▸ hlt
  · have hlt := (hinter ⟨(k : ℕ) / 2, by omega⟩).2
    have hidx2 : (⟨(k : ℕ) / 2, by omega⟩ : Fin n).succ =
        ⟨((k : ℕ) + 1) / 2, by omega⟩ := Fin.ext (by simp; omega)
    rwa [hidx2] at hlt
  · omega

private theorem isRoot_mul_interleaveTuples {n : ℕ} {p q : ℝ[X]} {r_succ : Fin (n + 1) → ℝ}
    {r_n : Fin n → ℝ} (hp : ∀ i, p.IsRoot (r_n i)) (hq : ∀ j, q.IsRoot (r_succ j))
    (k : Fin (2 * n + 1)) : (p * q).IsRoot (interleaveTuples r_succ r_n k) := by
  rw [Polynomial.IsRoot.def, Polynomial.eval_mul]; dsimp [interleaveTuples]
  split_ifs
  · rw [Polynomial.IsRoot.def.mp (hq _), mul_zero]
  · rw [Polynomial.IsRoot.def.mp (hp _), zero_mul]

/-- For every `n : ℕ` (including `n = 0`), if `0 < β k` for `1 ≤ k ≤ n`, then the product
`monicThreeTermPoly α β n * monicThreeTermPoly α β (n + 1)` has `2 * n + 1` strictly increasing
real roots. -/
theorem exists_strictMono_roots_mul_monicThreeTerm (n : ℕ) {α β : ℕ → ℝ}
    (hβ : ∀ k, 1 ≤ k → k ≤ n → 0 < β k) :
    ∃ r : Fin (2 * n + 1) → ℝ, StrictMono r ∧
      ∀ i : Fin (2 * n + 1),
        (monicThreeTermPoly α β n * monicThreeTermPoly α β (n + 1)).IsRoot (r i) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨fun _ ↦ α 0, fun a b hab ↦ ?_, fun _ ↦ by simp⟩
    have ha : (a : ℕ) < 1 := a.isLt; have hb : (b : ℕ) < 1 := b.isLt
    have hab' : (a : ℕ) < (b : ℕ) := hab; omega
  · obtain ⟨r_n, r_succ, _, _, hroot_n, hroot_succ, hinter⟩ :=
      strict_interlacing_monicThreeTerm (Nat.one_le_iff_ne_zero.mpr hn0) hβ
    exact ⟨interleaveTuples r_succ r_n, strictMono_interleaveTuples hinter,
      isRoot_mul_interleaveTuples hroot_n hroot_succ⟩

/-! ### 4. Modified `(n + 1)`-st Orthogonal Polynomial Interlacing & `χ = -1` Sharpness -/

/-- `monicThreeTermPoly α β m` depends only on `α 0, …, α (m - 1)` and `β 1, …, β (m - 1)`. -/
theorem monicThreeTerm_congr {R : Type*} [CommRing R] {α₁ α₂ β₁ β₂ : ℕ → R} {m : ℕ}
    (hα : ∀ k < m, α₁ k = α₂ k) (hβ : ∀ k, 1 ≤ k → k < m → β₁ k = β₂ k) :
    monicThreeTermPoly α₁ β₁ m = monicThreeTermPoly α₂ β₂ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp [hα 0 Nat.zero_lt_one]
  | more k ih0 ih1 =>
    rw [monicThreeTermPoly_add_two, monicThreeTermPoly_add_two,
      hα (k + 1) (by omega), hβ (k + 1) (by omega) (by omega),
      ih1 (fun r hr ↦ hα r (by omega)) (fun r hr1 hr2 ↦ hβ r hr1 (by omega)),
      ih0 (fun r hr ↦ hα r (by omega)) (fun r hr1 hr2 ↦ hβ r hr1 (by omega))]

/-- Algebraic identity expressing `p_{n+1}(z) - χ β_n p_{n-1}(z)` (`1 ≤ n`) as
`monicThreeTermPoly α β' (n + 1)` with modified `n`-th coefficient `β' n = (1 + χ) * β n`. -/
theorem modified_monicThreeTerm_eq_monicThreeTerm {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (α β : ℕ → R) (χ : R) :
    monicThreeTermPoly α β (n + 1) -
        Polynomial.C (χ * β n) * monicThreeTermPoly α β (n - 1) =
      monicThreeTermPoly α (fun k ↦ if k = n then (1 + χ) * β n else β k) (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let β' : ℕ → R := fun k ↦ if k = m + 1 then (1 + χ) * β (m + 1) else β k
  change monicThreeTermPoly α β (m + 2) -
      Polynomial.C (χ * β (m + 1)) * monicThreeTermPoly α β (m + 1 - 1) =
    monicThreeTermPoly α β' (m + 2)
  rw [Nat.add_sub_cancel, monicThreeTermPoly_add_two, monicThreeTermPoly_add_two,
    monicThreeTerm_congr (β₁ := β') (fun _ _ ↦ rfl) (fun _ _ hk ↦ ite_eq_right (by omega)),
    monicThreeTerm_congr (β₁ := β') (fun _ _ ↦ rfl) (fun _ _ hk ↦ ite_eq_right (by omega))]
  simp only [β', ite_true, add_mul, one_mul, Polynomial.C_add]; ring

/-- **Strict Interlacing for the Modified `(n + 1)`-st Polynomial**: for `1 ≤ n`, `β 1, …, β n > 0`,
and `-1 < χ`, the roots of `monicThreeTermPoly α β n` and
`monicThreeTermPoly α β (n + 1) - C (χ * β n) * monicThreeTermPoly α β (n - 1)` strictly
interlace. -/
theorem strict_interlacing_modified_monicThreeTerm {n : ℕ} (hn : 1 ≤ n) {α β : ℕ → ℝ} {χ : ℝ}
    (hβ : ∀ k, 1 ≤ k → k ≤ n → 0 < β k) (hχ : -1 < χ) :
    ∃ (r_n : Fin n → ℝ) (r_hat : Fin (n + 1) → ℝ),
      StrictMono r_n ∧ StrictMono r_hat ∧
      (∀ i : Fin n, (monicThreeTermPoly α β n).IsRoot (r_n i)) ∧
      (∀ j : Fin (n + 1),
        (monicThreeTermPoly α β (n + 1) -
          Polynomial.C (χ * β n) * monicThreeTermPoly α β (n - 1)).IsRoot (r_hat j)) ∧
      ∀ i : Fin n, r_hat i.castSucc < r_n i ∧ r_n i < r_hat i.succ := by
  let β' : ℕ → ℝ := fun k ↦ if k = n then (1 + χ) * β n else β k
  have hβ' : ∀ k, 1 ≤ k → k ≤ n → 0 < β' k := fun k hk1 hk2 ↦ by
    dsimp [β']; split_ifs
    · exact mul_pos (by linarith) (hβ n hn le_rfl)
    · exact hβ k hk1 hk2
  rw [modified_monicThreeTerm_eq_monicThreeTerm hn α β χ,
    ← monicThreeTerm_congr (α₁ := α) (β₁ := β') (fun _ _ ↦ rfl)
      (fun _ _ hk ↦ ite_eq_right (by omega))]
  exact strict_interlacing_monicThreeTerm hn hβ'

/-- For `1 ≤ n`, `β 1, …, β n > 0`, and `-1 < χ`, the extended Gramian characteristic polynomial
factorization `p_n(z) (p_{n+1}(z) - χ β_n p_{n-1}(z))` has `2 * n + 1` strictly increasing real
roots. -/
theorem exists_strictMono_roots_mul_modified_monicThreeTerm {n : ℕ} (hn : 1 ≤ n) {α β : ℕ → ℝ}
    {χ : ℝ} (hβ : ∀ k, 1 ≤ k → k ≤ n → 0 < β k) (hχ : -1 < χ) :
    ∃ r : Fin (2 * n + 1) → ℝ, StrictMono r ∧
      ∀ i : Fin (2 * n + 1),
        (monicThreeTermPoly α β n *
          (monicThreeTermPoly α β (n + 1) -
            Polynomial.C (χ * β n) * monicThreeTermPoly α β (n - 1))).IsRoot (r i) := by
  obtain ⟨r_n, r_hat, _, _, hroot_n, hroot_hat, hinter⟩ :=
    strict_interlacing_modified_monicThreeTerm hn hβ hχ
  exact ⟨interleaveTuples r_hat r_n, strictMono_interleaveTuples hinter,
    isRoot_mul_interleaveTuples hroot_n hroot_hat⟩

/-- At the critical parameter `χ = -1` (`1 ≤ n`), the modified `(n + 1)`-st polynomial collapses to
`(X - C (α n)) * monicThreeTermPoly α β n`, sharing all roots of `monicThreeTermPoly α β n`. -/
theorem modified_monicThreeTerm_neg_one {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (α β : ℕ → R) :
    monicThreeTermPoly α β (n + 1) -
        Polynomial.C ((-1 : R) * β n) * monicThreeTermPoly α β (n - 1) =
      (Polynomial.X - Polynomial.C (α n)) * monicThreeTermPoly α β n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change monicThreeTermPoly α β (m + 2) -
      Polynomial.C ((-1 : R) * β (m + 1)) * monicThreeTermPoly α β (m + 1 - 1) = _
  rw [Nat.add_sub_cancel, monicThreeTermPoly_add_two]
  simp only [neg_one_mul, Polynomial.C_neg]; ring

/-- Sharpness of `-1 < χ`: at `χ = -1` and `1 ≤ n`, `p_n * (p_{n+1} - (-1) * β_n * p_{n-1})` has at
most `n + 1 < 2 * n + 1` distinct real roots, so no strictly increasing `(2 * n + 1)`-tuple of real
roots exists. -/
theorem not_exists_strictMono_roots_mul_modified_monicThreeTerm_neg_one {n : ℕ} (hn : 1 ≤ n)
    (α β : ℕ → ℝ) :
    ¬ ∃ r : Fin (2 * n + 1) → ℝ, StrictMono r ∧
      ∀ i : Fin (2 * n + 1),
        (monicThreeTermPoly α β n *
          (monicThreeTermPoly α β (n + 1) -
            Polynomial.C ((-1 : ℝ) * β n) * monicThreeTermPoly α β (n - 1))).IsRoot
          (r i) := by
  rintro ⟨r, hr_mono, hr_root⟩
  let q : ℝ[X] := (Polynomial.X - Polynomial.C (α n)) * monicThreeTermPoly α β n
  have hq_monic : q.Monic :=
    (Polynomial.monic_X_sub_C (α n)).mul (monic_monicThreeTermPoly α β n)
  have hq_deg : q.natDegree = n + 1 := by
    rw [(Polynomial.monic_X_sub_C (α n)).natDegree_mul (monic_monicThreeTermPoly α β n),
      Polynomial.natDegree_X_sub_C, natDegree_monicThreeTermPoly, add_comm]
  have hsub : Finset.univ.image r ⊆ q.roots.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have hi := hr_root i
    rw [modified_monicThreeTerm_neg_one hn α β, Polynomial.IsRoot.def, Polynomial.eval_mul,
      Polynomial.eval_mul] at hi
    have hqi : q.IsRoot (r i) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_mul]
      rcases mul_eq_zero.mp hi with hp0 | hq0
      · rw [hp0, mul_zero]
      · exact hq0
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_monic.ne_zero).mpr hqi)
  have hcard1 : 2 * n + 1 = (Finset.univ.image r).card := by
    rw [Finset.card_image_of_injective _ hr_mono.injective, Finset.card_fin]
  have hcard2 : (Finset.univ.image r).card ≤ n + 1 :=
    (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le q.roots).trans ((Polynomial.card_roots' q).trans hq_deg.le))
  omega

end Papers.arxiv_2407_05894

end
