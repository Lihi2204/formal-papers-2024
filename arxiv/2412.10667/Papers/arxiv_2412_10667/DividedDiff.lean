module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kalev, Itay Hen, "A simple quantum
   simulation algorithm with near-optimal precision scaling", arXiv:2412.10667,
   https://arxiv.org/abs/2412.10667, DOI: https://doi.org/10.1088/2058-9565/ae075a. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Instances.Matrix
public import PaperLib.Algebra.Polynomial.DividedDifference
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exponential Divided Differences and Leibniz Subdivision

This module formalizes the divided-difference theory for the complex exponential function
`z ↦ e^{-i τ z}` used in Sections 2–3 and Appendix A of Amir Kalev and Itay Hen,
*A simple quantum simulation algorithm with near-optimal precision scaling* (`arXiv:2412.10667`).

## Main definitions

* `subSlice`: contiguous subtuple `(x a, ..., x b)` of `x : Fin (q + 1) → ℝ` for `a ≤ b`.
* `bidiagMatrix`: upper-bidiagonal matrix `B(x)` with diagonal `x 0, ..., x q` and superdiagonal
  `1`, whose exponential `exp ((-i τ) • B(x))` encodes all divided differences uniformly for
  arbitrary (possibly repeated) real nodes.
* `expDividedDiff`: the divided difference `e^{-i τ [x_0, ..., x_q]}`.
* `completeHomogeneous`: the complete homogeneous symmetric polynomial `[x_0, ..., x_q]^{q + m}`.
* `monChainsBetween`, `monChains`: nondecreasing `K`-chains `a = c_0 ≤ c_1 ≤ ... ≤ c_K = b`.

## Main results

* `expDividedDiff_zero`, `expDividedDiff_recursion`, `expDividedDiff_const`,
  `expDividedDiff_distinct`, `expDividedDiff_eq_lagrange_dividedDiff`: Appendix A identities
  (Eqs. `eq:divideddifference2`, `eq:ddr`, `eq:divideddifference3`).
* `expDividedDiff_hasSum_completeHomogeneous`: Taylor expansion via complete homogeneous symmetric
  polynomials (Appendix A, Eq. `eq:ts`).
* `expDividedDiff_add`, `expDividedDiff_split`, `expDividedDiff_subdivide`: two-term and `K`-fold
  Leibniz rules (Section 3.2, Eq. `eq:etau`).
-/

public section

namespace Papers.arxiv_2412_10667

open Complex Finset Matrix
open scoped Matrix.Norms.L2Operator

/-! ### Subslices and upper-bidiagonal matrix representation -/

/-- The contiguous subtuple `(x a, x (a + 1), ..., x b)` of `x : Fin (q + 1) → ℝ` for `a ≤ b`. -/
def subSlice {q : ℕ} (x : Fin (q + 1) → ℝ) (a b : Fin (q + 1)) (hab : a ≤ b) :
    Fin (b.1 - a.1 + 1) → ℝ :=
  fun k ↦ x ⟨a.1 + k.1, by omega⟩

@[simp]
theorem subSlice_apply {q : ℕ} (x : Fin (q + 1) → ℝ) (a b : Fin (q + 1)) (hab : a ≤ b)
    (k : Fin (b.1 - a.1 + 1)) :
    subSlice x a b hab k = x ⟨a.1 + k.1, by omega⟩ := by
  rfl

/-- The upper-bidiagonal `(q + 1) × (q + 1)` complex matrix with diagonal `x` and superdiagonal
equal to `1`. -/
noncomputable def bidiagMatrix {q : ℕ} (x : Fin (q + 1) → ℝ) :
    Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (x i : ℂ) else if i.1 + 1 = j.1 then 1 else 0

@[simp]
theorem bidiagMatrix_apply_diag {q : ℕ} (x : Fin (q + 1) → ℝ) (i : Fin (q + 1)) :
    bidiagMatrix x i i = (x i : ℂ) := by
  simp [bidiagMatrix]

theorem bidiagMatrix_apply_superdiag {q : ℕ} (x : Fin (q + 1) → ℝ) (i j : Fin (q + 1))
    (h : i.1 + 1 = j.1) : bidiagMatrix x i j = 1 := by
  have hne : i ≠ j := fun heq ↦ by rw [heq] at h; omega
  simp [bidiagMatrix, hne, h]

theorem bidiagMatrix_apply_of_lt {q : ℕ} (x : Fin (q + 1) → ℝ) {i j : Fin (q + 1)} (h : j < i) :
    bidiagMatrix x i j = 0 := by
  have h1 : i ≠ j := ne_of_gt h
  have h2 : i.1 + 1 ≠ j.1 := by
    have : j.1 < i.1 := h
    omega
  simp [bidiagMatrix, h1, h2]

theorem bidiagMatrix_apply_of_gt_succ {q : ℕ} (x : Fin (q + 1) → ℝ) {i j : Fin (q + 1)}
    (h : i.1 + 1 < j.1) : bidiagMatrix x i j = 0 := by
  have h1 : i ≠ j := fun heq ↦ by rw [heq] at h; omega
  have h2 : i.1 + 1 ≠ j.1 := ne_of_lt h
  simp [bidiagMatrix, h1, h2]

private theorem bidiagMatrix_pow_eq_zero_of_lt {q : ℕ} (x : Fin (q + 1) → ℝ) :
    ∀ (n : ℕ) {i j : Fin (q + 1)}, j < i → (bidiagMatrix x ^ n) i j = 0
  | 0, i, j, hij => by
    simp [ne_of_gt hij]
  | n + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k < i
    · rw [bidiagMatrix_pow_eq_zero_of_lt x n hki, zero_mul]
    · have hik : i ≤ k := le_of_not_gt hki
      have hjk : j < k := lt_of_lt_of_le hij hik
      rw [bidiagMatrix_apply_of_lt x hjk, mul_zero]

private theorem bidiagMatrix_pow_subSlice {q : ℕ} (x : Fin (q + 1) → ℝ)
    (a b : Fin (q + 1)) (hab : a ≤ b) :
    ∀ (n : ℕ) (i j : Fin (b.1 - a.1 + 1)),
      (bidiagMatrix x ^ n) ⟨a.1 + i.1, by omega⟩ ⟨a.1 + j.1, by omega⟩ =
        (bidiagMatrix (subSlice x a b hab) ^ n) i j
  | 0, i, j => by
    simp only [pow_zero, Matrix.one_apply]
    have hiff : (⟨a.1 + i.1, by omega⟩ : Fin (q + 1)) = ⟨a.1 + j.1, by omega⟩ ↔ i = j := by
      simp [Fin.ext_iff]
    simp [hiff]
  | n + 1, i, j => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    have hfilter :
        ∑ k : Fin (q + 1), (bidiagMatrix x ^ n) ⟨a.1 + i.1, by omega⟩ k *
            bidiagMatrix x k ⟨a.1 + j.1, by omega⟩ =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (q + 1) ↦ a.1 ≤ k.1 ∧ k.1 ≤ b.1),
            (bidiagMatrix x ^ n) ⟨a.1 + i.1, by omega⟩ k *
              bidiagMatrix x k ⟨a.1 + j.1, by omega⟩ := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hk
      rcases hk with hlt | hgt
      · have hlt' : k < (⟨a.1 + i.1, by omega⟩ : Fin (q + 1)) := by
          change k.1 < a.1 + i.1; omega
        rw [bidiagMatrix_pow_eq_zero_of_lt x n hlt', zero_mul]
      · have hgt' : (⟨a.1 + j.1, by omega⟩ : Fin (q + 1)) < k := by
          change a.1 + j.1 < k.1; omega
        rw [bidiagMatrix_apply_of_lt x hgt', mul_zero]
    rw [hfilter]
    symm
    refine Finset.sum_nbij (fun k : Fin (b.1 - a.1 + 1) ↦ (⟨a.1 + k.1, by omega⟩ : Fin (q + 1)))
      (fun k _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun k₁ _ k₂ _ h ↦ by ext; simp only [Fin.mk.injEq] at h; omega)
      (fun k hk ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨⟨k.1 - a.1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp; omega)
      (fun k _ ↦ ?_)
    rw [bidiagMatrix_pow_subSlice x a b hab n i k]
    congr 1
    simp only [bidiagMatrix, Matrix.of_apply, subSlice_apply]
    have heq1 : (k = j) ↔
        (⟨a.1 + k.1, by omega⟩ : Fin (q + 1)) = ⟨a.1 + j.1, by omega⟩ := by
      simp [Fin.ext_iff]
    have heq2 : (k.1 + 1 = j.1) ↔ (a.1 + k.1 + 1 = a.1 + j.1) := by omega
    by_cases hkj : k = j
    · subst hkj; simp
    · simp only [hkj, ↓reduceIte, heq1.not.mp hkj]
      by_cases hs : k.1 + 1 = j.1
      · simp [hs, heq2.mp hs]
      · simp [hs, heq2.not.mp hs]

private theorem exp_bidiagMatrix_apply_of_lt {q : ℕ} (c : ℂ) (x : Fin (q + 1) → ℝ)
    {i j : Fin (q + 1)} (hij : j < i) :
    NormedSpace.exp (c • bidiagMatrix x) i j = 0 := by
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • bidiagMatrix x)
  have hentry : HasSum (fun n ↦ (((n.factorial : ℂ)⁻¹ • (c • bidiagMatrix x) ^ n) i j))
      (NormedSpace.exp (c • bidiagMatrix x) i j) :=
    hsum.map
      (AddMonoidHom.mk' (fun M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ ↦ M i j) (fun _ _ ↦ rfl))
      ((continuous_apply j).comp (continuous_apply i))
  have hzero : (fun n ↦ (((n.factorial : ℂ)⁻¹ • (c • bidiagMatrix x) ^ n) i j)) = fun _ ↦ 0 := by
    ext n
    simp only [Matrix.smul_apply, smul_pow, smul_eq_mul,
      bidiagMatrix_pow_eq_zero_of_lt x n hij, mul_zero]
  rw [hzero] at hentry
  exact hentry.unique hasSum_zero

private theorem exp_bidiagMatrix_subSlice {q : ℕ} (c : ℂ) (x : Fin (q + 1) → ℝ)
    (a b : Fin (q + 1)) (hab : a ≤ b) :
    NormedSpace.exp (c • bidiagMatrix x) a b =
      NormedSpace.exp (c • bidiagMatrix (subSlice x a b hab)) 0 (Fin.last (b.1 - a.1)) := by
  have hsum1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • bidiagMatrix x)
  have hsum2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • bidiagMatrix (subSlice x a b hab))
  have h1 : HasSum (fun n ↦ (((n.factorial : ℂ)⁻¹ • (c • bidiagMatrix x) ^ n) a b))
      (NormedSpace.exp (c • bidiagMatrix x) a b) :=
    hsum1.map
      (AddMonoidHom.mk' (fun M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ ↦ M a b) (fun _ _ ↦ rfl))
      ((continuous_apply b).comp (continuous_apply a))
  have h2 : HasSum
      (fun n ↦ (((n.factorial : ℂ)⁻¹ • (c • bidiagMatrix (subSlice x a b hab)) ^ n)
        0 (Fin.last (b.1 - a.1))))
      (NormedSpace.exp (c • bidiagMatrix (subSlice x a b hab)) 0 (Fin.last (b.1 - a.1))) :=
    hsum2.map
      (AddMonoidHom.mk'
        (fun M : Matrix (Fin (b.1 - a.1 + 1)) (Fin (b.1 - a.1 + 1)) ℂ ↦ M 0 (Fin.last (b.1 - a.1)))
        (fun _ _ ↦ rfl))
      ((continuous_apply (Fin.last (b.1 - a.1))).comp (continuous_apply 0))
  have hterm :
      (fun n ↦ (((n.factorial : ℂ)⁻¹ • (c • bidiagMatrix x) ^ n) a b)) =
        (fun n ↦ (((n.factorial : ℂ)⁻¹ • (c • bidiagMatrix (subSlice x a b hab)) ^ n)
          0 (Fin.last (b.1 - a.1)))) := by
    ext n
    simp only [Matrix.smul_apply, smul_pow, smul_eq_mul]
    have hp := bidiagMatrix_pow_subSlice x a b hab n 0 (Fin.last (b.1 - a.1))
    have ha : (⟨a.1 + (0 : Fin (b.1 - a.1 + 1)).1, by omega⟩ : Fin (q + 1)) = a := by
      ext; simp
    have hb : (⟨a.1 + (Fin.last (b.1 - a.1)).1, by omega⟩ : Fin (q + 1)) = b := by
      ext; simp; omega
    rw [ha, hb] at hp
    rw [hp]
  rw [hterm] at h1
  exact h1.unique h2

/-- The divided difference `e^{-i τ [x_0, ..., x_q]}` of the complex exponential function
`z ↦ e^{-i τ z}` over real nodes `x_0, ..., x_q` (possibly with repetitions), defined
unconditionally as the `(0, q)` entry of `exp ((-i τ) • B(x))`. -/
noncomputable def expDividedDiff (τ : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ) : ℂ :=
  NormedSpace.exp ((-Complex.I * (τ : ℂ)) • bidiagMatrix x) 0 (Fin.last q)

/-- Every upper-triangular entry `(a, b)` (`a ≤ b`) of `exp ((-i τ) • B(x))` equals the
divided difference on the contiguous subslice `(x_a, ..., x_b)`. -/
theorem exp_bidiagMatrix_apply_eq_expDividedDiff {q : ℕ} (τ : ℝ) (x : Fin (q + 1) → ℝ)
    {a b : Fin (q + 1)} (hab : a ≤ b) :
    NormedSpace.exp ((-Complex.I * (τ : ℂ)) • bidiagMatrix x) a b =
      expDividedDiff τ (subSlice x a b hab) :=
  exp_bidiagMatrix_subSlice (-Complex.I * (τ : ℂ)) x a b hab

/-- Every strictly lower-triangular entry `(a, b)` (`b < a`) of `exp ((-i τ) • B(x))` vanishes. -/
theorem exp_bidiagMatrix_apply_eq_zero_of_lt {q : ℕ} (τ : ℝ) (x : Fin (q + 1) → ℝ)
    {a b : Fin (q + 1)} (hba : b < a) :
    NormedSpace.exp ((-Complex.I * (τ : ℂ)) • bidiagMatrix x) a b = 0 :=
  exp_bidiagMatrix_apply_of_lt (-Complex.I * (τ : ℂ)) x hba

/-- The top-right `(0, q)` entry of `exp ((-i τ) • B(x))` is `expDividedDiff τ x`. -/
theorem exp_bidiagMatrix_top_right (τ : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ) :
    NormedSpace.exp ((-Complex.I * (τ : ℂ)) • bidiagMatrix x) 0 (Fin.last q) =
      expDividedDiff τ x := by
  rfl

/-! ### Appendix A identities -/

/-- Base case `q = 0` (Appendix A, Eq. `eq:divideddifference3`): `e^{-i τ [x_0]} = e^{-i τ x_0}`. -/
@[simp]
theorem expDividedDiff_zero (τ : ℝ) (x : Fin 1 → ℝ) :
    expDividedDiff τ x = Complex.exp (-Complex.I * (τ : ℂ) * (x 0 : ℂ)) := by
  unfold expDividedDiff
  have hdiag : (-Complex.I * (τ : ℂ)) • bidiagMatrix x =
      Matrix.diagonal (fun _ : Fin 1 ↦ -Complex.I * (τ : ℂ) * (x 0 : ℂ)) := by
    ext i j
    fin_cases i; fin_cases j
    simp [bidiagMatrix]
  rw [hdiag, Matrix.exp_diagonal]
  simp [← Complex.exp_eq_exp_ℂ]

/-- At `τ = 0`, `e^{0 [x_0, ..., x_q]}` equals `1` for `q = 0` and `0` for `q ≥ 1`. -/
theorem expDividedDiff_at_zero {q : ℕ} (x : Fin (q + 1) → ℝ) :
    expDividedDiff 0 x = if q = 0 then 1 else 0 := by
  unfold expDividedDiff
  simp only [Complex.ofReal_zero, mul_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_apply]
  by_cases hq : q = 0
  · subst hq; simp
  · have hne : (0 : Fin (q + 1)) ≠ Fin.last q := by
      intro h
      have := congrArg Fin.val h
      simp at this
      exact hq this.symm
    simp [hq, hne]

/-- Shift invariance of exponential divided differences (Appendix B, Eq. `eq:bound_DeltaE`):
`e^{-i τ [x_0 + c, ..., x_q + c]} = e^{-i τ c} e^{-i τ [x_0, ..., x_q]}`. -/
theorem expDividedDiff_shift (τ c : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ) :
    expDividedDiff τ (fun j ↦ x j + c) =
      Complex.exp (-Complex.I * (τ : ℂ) * (c : ℂ)) * expDividedDiff τ x := by
  unfold expDividedDiff
  have hB : bidiagMatrix (fun j ↦ x j + c) = (c : ℂ) • (1 : Matrix (Fin (q + 1)) _ ℂ) +
      bidiagMatrix x := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [bidiagMatrix, add_comm]
    · simp only [bidiagMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, hij, ↓reduceIte, smul_eq_mul, mul_zero, zero_add]
  have hcomm : Commute (((-Complex.I * (τ : ℂ)) * (c : ℂ)) • (1 : Matrix (Fin (q + 1)) _ ℂ))
      ((-Complex.I * (τ : ℂ)) • bidiagMatrix x) :=
    (Commute.one_left (bidiagMatrix x)).smul_left _ |>.smul_right _
  have hexp_add : NormedSpace.exp (((-Complex.I * (τ : ℂ)) * (c : ℂ)) •
        (1 : Matrix (Fin (q + 1)) _ ℂ) + (-Complex.I * (τ : ℂ)) • bidiagMatrix x) =
      NormedSpace.exp (((-Complex.I * (τ : ℂ)) * (c : ℂ)) • (1 : Matrix (Fin (q + 1)) _ ℂ)) *
        NormedSpace.exp ((-Complex.I * (τ : ℂ)) • bidiagMatrix x) :=
    Matrix.exp_add_of_commute _ _ hcomm
  rw [hB, smul_add, smul_smul, hexp_add]
  have hexp1 : NormedSpace.exp (((-Complex.I * (τ : ℂ)) * (c : ℂ)) •
      (1 : Matrix (Fin (q + 1)) _ ℂ)) =
      Matrix.diagonal (fun _ ↦ Complex.exp (-Complex.I * (τ : ℂ) * (c : ℂ))) := by
    have h1 : (((-Complex.I * (τ : ℂ)) * (c : ℂ)) • (1 : Matrix (Fin (q + 1)) _ ℂ)) =
        Matrix.diagonal (fun _ ↦ -Complex.I * (τ : ℂ) * (c : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [h1, Matrix.exp_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, ← Complex.exp_eq_exp_ℂ]
  rw [hexp1, Matrix.diagonal_mul]

/-- The divided-difference recursion relation (Appendix A, Eq. `eq:ddr`):
`(x_q - x_0) e^{-i τ [x_0, ..., x_q]} = e^{-i τ [x_1, ..., x_q]} - e^{-i τ [x_0, ..., x_{q-1}]}`.
Holds unconditionally without requiring `x_q ≠ x_0`. -/
theorem expDividedDiff_recursion (τ : ℝ) {q : ℕ} (x : Fin (q + 2) → ℝ) :
    ((x (Fin.last (q + 1)) - x 0 : ℝ) : ℂ) * expDividedDiff τ x =
      expDividedDiff τ (x ∘ Fin.succ) - expDividedDiff τ (x ∘ Fin.castSucc) := by
  have hcomm : bidiagMatrix x * NormedSpace.exp ((-Complex.I * (τ : ℂ)) • bidiagMatrix x) =
      NormedSpace.exp ((-Complex.I * (τ : ℂ)) • bidiagMatrix x) * bidiagMatrix x :=
    (Commute.smul_right (Commute.refl (bidiagMatrix x)) (-Complex.I * (τ : ℂ))).exp_right
  have hentry := congrArg (fun M ↦ M 0 (Fin.last (q + 1))) hcomm
  rw [Matrix.mul_apply, Matrix.mul_apply] at hentry
  have hlhs : ∑ k : Fin (q + 2), bidiagMatrix x 0 k *
        NormedSpace.exp ((-Complex.I * (τ : ℂ)) • bidiagMatrix x) k (Fin.last (q + 1)) =
      (x 0 : ℂ) * NormedSpace.exp ((-Complex.I * (τ : ℂ)) • bidiagMatrix x) 0 (Fin.last (q + 1)) +
        NormedSpace.exp ((-Complex.I * (τ : ℂ)) • bidiagMatrix x)
          (Fin.succ 0) (Fin.last (q + 1)) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest : ∑ k : Fin q, bidiagMatrix x 0 k.succ.succ *
        NormedSpace.exp ((-Complex.I * (τ : ℂ)) • bidiagMatrix x)
          k.succ.succ (Fin.last (q + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [bidiagMatrix_apply_of_gt_succ x (by simp), zero_mul]
    rw [hrest, add_zero, bidiagMatrix_apply_diag,
      bidiagMatrix_apply_superdiag x 0 (Fin.succ 0) (by simp), one_mul]
  have hrhs : ∑ k : Fin (q + 2),
        NormedSpace.exp ((-Complex.I * (τ : ℂ)) • bidiagMatrix x) 0 k *
          bidiagMatrix x k (Fin.last (q + 1)) =
      NormedSpace.exp ((-Complex.I * (τ : ℂ)) • bidiagMatrix x) 0 (Fin.castSucc (Fin.last q)) +
        NormedSpace.exp ((-Complex.I * (τ : ℂ)) • bidiagMatrix x) 0 (Fin.last (q + 1)) *
          (x (Fin.last (q + 1)) : ℂ) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hrest : ∑ k : Fin q,
        NormedSpace.exp ((-Complex.I * (τ : ℂ)) • bidiagMatrix x) 0 k.castSucc.castSucc *
          bidiagMatrix x k.castSucc.castSucc (Fin.last (q + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hgt : k.castSucc.castSucc.1 + 1 < (Fin.last (q + 1) : Fin (q + 2)).1 := by
        simp only [Fin.val_castSucc, Fin.val_last]; omega
      rw [bidiagMatrix_apply_of_gt_succ x hgt, mul_zero]
    rw [hrest, zero_add, bidiagMatrix_apply_diag,
      bidiagMatrix_apply_superdiag x (Fin.castSucc (Fin.last q)) (Fin.last (q + 1)) (by simp),
      mul_one]
  rw [hlhs, hrhs] at hentry
  have hE1 : NormedSpace.exp ((-Complex.I * (τ : ℂ)) • bidiagMatrix x)
      (Fin.succ 0) (Fin.last (q + 1)) = expDividedDiff τ (x ∘ Fin.succ) := by
    have h1le : (Fin.succ 0 : Fin (q + 2)) ≤ Fin.last (q + 1) := by
      change (1 : ℕ) ≤ q + 1; omega
    rw [exp_bidiagMatrix_apply_eq_expDividedDiff τ x h1le]
    have hlen : (Fin.last (q + 1) : Fin (q + 2)).1 - (Fin.succ 0 : Fin (q + 2)).1 = q := by simp
    have hcast : ∀ (m : ℕ) (hm : m = q) (y : Fin (m + 1) → ℝ),
        (∀ k : Fin (m + 1), y k = (x ∘ Fin.succ) ⟨k.1, by omega⟩) →
        expDividedDiff τ y = expDividedDiff τ (x ∘ Fin.succ) := by
      rintro _ rfl y hy; congr 1; ext k; exact hy k
    refine hcast _ hlen _ fun k ↦ ?_
    simp only [subSlice_apply, Function.comp_apply, Fin.succ_mk, Fin.val_succ, Fin.val_zero]
    congr 1; ext; dsimp; omega
  have hE0 : NormedSpace.exp ((-Complex.I * (τ : ℂ)) • bidiagMatrix x)
      0 (Fin.castSucc (Fin.last q)) = expDividedDiff τ (x ∘ Fin.castSucc) := by
    have h0le : (0 : Fin (q + 2)) ≤ Fin.castSucc (Fin.last q) := Fin.zero_le _
    rw [exp_bidiagMatrix_apply_eq_expDividedDiff τ x h0le]
    have hlen : (Fin.castSucc (Fin.last q) : Fin (q + 2)).1 - (0 : Fin (q + 2)).1 = q := by simp
    have hcast : ∀ (m : ℕ) (hm : m = q) (y : Fin (m + 1) → ℝ),
        (∀ k : Fin (m + 1), y k = (x ∘ Fin.castSucc) ⟨k.1, by omega⟩) →
        expDividedDiff τ y = expDividedDiff τ (x ∘ Fin.castSucc) := by
      rintro _ rfl y hy; congr 1; ext k; exact hy k
    refine hcast _ hlen _ fun k ↦ ?_
    simp [subSlice, Fin.castSucc]
  rw [hE1, hE0] at hentry
  have hmain : NormedSpace.exp ((-Complex.I * (τ : ℂ)) • bidiagMatrix x) 0 (Fin.last (q + 1)) =
      expDividedDiff τ x := rfl
  rw [hmain] at hentry
  push_cast
  linear_combination -hentry

/-- Repeated-node formula (Appendix A): when all nodes equal `c`,
`e^{-i τ [c, ..., c]} = (-i τ)^q / q! · e^{-i τ c}`. -/
theorem expDividedDiff_const (τ c : ℝ) (q : ℕ) :
    expDividedDiff τ (fun _ : Fin (q + 1) ↦ c) =
      (-Complex.I * (τ : ℂ)) ^ q / (q.factorial : ℂ) *
        Complex.exp (-Complex.I * (τ : ℂ) * (c : ℂ)) := by
  have hshift := expDividedDiff_shift τ c (fun _ : Fin (q + 1) ↦ (0 : ℝ))
  simp only [zero_add] at hshift
  rw [hshift, mul_comm]
  congr 1
  unfold expDividedDiff
  have hpow : ∀ (n : ℕ) (i j : Fin (q + 1)),
      (bidiagMatrix (fun _ : Fin (q + 1) ↦ (0 : ℝ)) ^ n) i j =
        if i.1 + n = j.1 then 1 else 0 := by
    intro n
    induction n with
    | zero =>
      intro i j
      simp [Matrix.one_apply, Fin.ext_iff]
    | succ n ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      by_cases h : i.1 + (n + 1) = j.1
      · have hlt : i.1 + n < q + 1 := by omega
        let k₀ : Fin (q + 1) := ⟨i.1 + n, hlt⟩
        rw [Finset.sum_eq_single k₀]
        · rw [ih i k₀]
          simp only [k₀, ↓reduceIte, one_mul]
          rw [bidiagMatrix_apply_superdiag _ k₀ j h]
          simp [h]
        · intro k _ hk
          rw [ih i k]
          have hne : i.1 + n ≠ k.1 := fun heq ↦ hk (Fin.ext heq.symm)
          simp [hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · rw [ite_eq_right_iff.mpr (fun hc ↦ (h hc).elim)]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [ih i k]
        split_ifs with hik
        · rw [one_mul]
          by_cases hkj : k = j
          · subst hkj; simp [bidiagMatrix]
          · have hne2 : k.1 + 1 ≠ j.1 := by omega
            simp [bidiagMatrix, hkj, hne2]
        · rw [zero_mul]
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    ((-Complex.I * (τ : ℂ)) • bidiagMatrix (fun _ : Fin (q + 1) ↦ (0 : ℝ)))
  have hentry : HasSum
      (fun n ↦ (((n.factorial : ℂ)⁻¹ •
        ((-Complex.I * (τ : ℂ)) • bidiagMatrix (fun _ : Fin (q + 1) ↦ (0 : ℝ))) ^ n)
        0 (Fin.last q)))
      (NormedSpace.exp ((-Complex.I * (τ : ℂ)) •
        bidiagMatrix (fun _ : Fin (q + 1) ↦ (0 : ℝ))) 0 (Fin.last q)) :=
    hsum.map
      (AddMonoidHom.mk'
        (fun M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ ↦ M 0 (Fin.last q)) (fun _ _ ↦ rfl))
      ((continuous_apply (Fin.last q)).comp (continuous_apply 0))
  have hsingle : HasSum
      (fun n ↦ (((n.factorial : ℂ)⁻¹ •
        ((-Complex.I * (τ : ℂ)) • bidiagMatrix (fun _ : Fin (q + 1) ↦ (0 : ℝ))) ^ n)
        0 (Fin.last q)))
      ((-Complex.I * (τ : ℂ)) ^ q / (q.factorial : ℂ)) := by
    refine (hasSum_ite_eq q ((-Complex.I * (τ : ℂ)) ^ q / (q.factorial : ℂ))).congr_fun fun n ↦ ?_
    by_cases hnq : n = q
    · subst hnq
      simp only [Matrix.smul_apply, smul_pow, smul_eq_mul, hpow n 0 (Fin.last n),
        Fin.val_zero, zero_add, Fin.val_last, ↓reduceIte, mul_one, div_eq_inv_mul]
    · simp only [Matrix.smul_apply, smul_pow, smul_eq_mul, hpow n 0 (Fin.last q),
        Fin.val_zero, zero_add, Fin.val_last, hnq, ↓reduceIte, mul_zero]
  exact hentry.unique hsingle

/-- Distinct-node formula (Appendix A, Eqs. `eq:divideddifference2` and (33)):
for injective real nodes `x_0, ..., x_q`,
`e^{-i τ [x_0, ..., x_q]} = ∑_j e^{-i τ x_j} / ∏_{k ≠ j} (x_j - x_k)`. -/
theorem expDividedDiff_distinct (τ : ℝ) :
    ∀ {q : ℕ} {x : Fin (q + 1) → ℝ}, Function.Injective x →
      expDividedDiff τ x =
        ∑ j : Fin (q + 1),
          Complex.exp (-Complex.I * (τ : ℂ) * (x j : ℂ)) /
            ∏ k ∈ Finset.univ.erase j, ((x j - x k : ℝ) : ℂ)
  | 0, x, _ => by
    simp [expDividedDiff_zero]
  | q + 1, x, hx => by
    have hrec := expDividedDiff_recursion τ x
    have hne0l : (x (Fin.last (q + 1)) : ℂ) - (x 0 : ℂ) ≠ 0 := by
      have hne : x (Fin.last (q + 1)) ≠ x 0 := fun h ↦ by
        have := hx h
        have hv := congrArg Fin.val this
        simp at hv
      exact sub_ne_zero.mpr (Complex.ofReal_injective.ne hne)
    have hrec' : expDividedDiff τ x =
        (expDividedDiff τ (x ∘ Fin.succ) - expDividedDiff τ (x ∘ Fin.castSucc)) /
          ((x (Fin.last (q + 1)) : ℂ) - (x 0 : ℂ)) := by
      rw [eq_div_iff hne0l, mul_comm]
      simpa using hrec
    rw [hrec',
      expDividedDiff_distinct τ (hx.comp (Fin.succ_injective _)),
      expDividedDiff_distinct τ (hx.comp (Fin.castSucc_injective _))]
    have hne_pair : ∀ {a b : Fin (q + 2)}, a ≠ b → ((x a - x b : ℝ) : ℂ) ≠ 0 := by
      intro a b hab
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hx.ne hab))
    rw [sub_div, Finset.sum_div, Finset.sum_div]
    simp only [Function.comp_apply]
    conv_rhs => rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    rw [Fin.sum_univ_castSucc (f := fun j : Fin (q + 1) ↦
        Complex.exp (-Complex.I * (τ : ℂ) * (x j.succ : ℂ)) /
          (∏ k ∈ Finset.univ.erase j, ((x j.succ - x k.succ : ℝ) : ℂ)) /
          ((x (Fin.last (q + 1)) : ℂ) - (x 0 : ℂ)))]
    rw [Fin.sum_univ_succ (f := fun j : Fin (q + 1) ↦
        Complex.exp (-Complex.I * (τ : ℂ) * (x j.castSucc : ℂ)) /
          (∏ k ∈ Finset.univ.erase j, ((x j.castSucc - x k.castSucc : ℝ) : ℂ)) /
          ((x (Fin.last (q + 1)) : ℂ) - (x 0 : ℂ)))]
    have hprod_zero :
        ∏ k ∈ Finset.univ.erase (0 : Fin (q + 2)), ((x 0 - x k : ℝ) : ℂ) =
          ((x 0 - x (Fin.last (q + 1)) : ℝ) : ℂ) *
            ∏ k ∈ Finset.univ.erase (0 : Fin (q + 1)), ((x 0 - x k.castSucc : ℝ) : ℂ) := by
      have hmem : Fin.last (q + 1) ∈ Finset.univ.erase (0 : Fin (q + 2)) :=
        Finset.mem_erase.mpr ⟨Fin.last_pos.ne', Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hmem]
      congr 1
      symm
      refine Finset.prod_nbij Fin.castSucc
        (fun k hk ↦ by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
          exact ⟨Fin.castSucc_ne_last k, fun h ↦ hk (Fin.castSucc_injective _ h)⟩)
        (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
        (fun k hk ↦ by
          simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hk
          obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hk.1
          exact ⟨j, Finset.mem_coe.mpr <| Finset.mem_erase.mpr
            ⟨fun h ↦ hk.2 (by simp [h]), Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hprod_last :
        ∏ k ∈ Finset.univ.erase (Fin.last (q + 1)), ((x (Fin.last (q + 1)) - x k : ℝ) : ℂ) =
          ((x (Fin.last (q + 1)) - x 0 : ℝ) : ℂ) *
            ∏ k ∈ Finset.univ.erase (Fin.last q),
              ((x (Fin.last (q + 1)) - x k.succ : ℝ) : ℂ) := by
      have hmem : (0 : Fin (q + 2)) ∈ Finset.univ.erase (Fin.last (q + 1)) :=
        Finset.mem_erase.mpr ⟨Fin.last_pos.ne, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hmem]
      congr 1
      symm
      refine Finset.prod_nbij Fin.succ
        (fun k hk ↦ by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
          exact ⟨Fin.succ_ne_zero k,
            fun h ↦ hk (Fin.succ_injective _ (by simpa [Fin.succ_last] using h))⟩)
        (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
        (fun k hk ↦ by
          simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hk
          obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk.1
          exact ⟨j, Finset.mem_coe.mpr <| Finset.mem_erase.mpr
            ⟨fun h ↦ hk.2 (by simpa [Fin.succ_last] using congrArg Fin.succ h), Finset.mem_univ _⟩,
            rfl⟩)
        (fun _ _ ↦ rfl)
    have hprod_mid_succ (j : Fin q) :
        ∏ k ∈ Finset.univ.erase j.castSucc.succ, ((x j.castSucc.succ - x k : ℝ) : ℂ) =
          ((x j.castSucc.succ - x 0 : ℝ) : ℂ) *
            ∏ k ∈ Finset.univ.erase j.castSucc, ((x j.castSucc.succ - x k.succ : ℝ) : ℂ) := by
      have hmem : (0 : Fin (q + 2)) ∈ Finset.univ.erase j.castSucc.succ :=
        Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero _).symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hmem]
      congr 1
      symm
      refine Finset.prod_nbij Fin.succ
        (fun k hk ↦ by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
          exact ⟨Fin.succ_ne_zero k, fun h ↦ hk (Fin.succ_injective _ h)⟩)
        (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
        (fun k hk ↦ by
          simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hk
          obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hk.1
          exact ⟨i, Finset.mem_coe.mpr <| Finset.mem_erase.mpr
            ⟨fun h ↦ hk.2 (congrArg Fin.succ h), Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hprod_mid_cast (j : Fin q) :
        ∏ k ∈ Finset.univ.erase j.succ.castSucc, ((x j.succ.castSucc - x k : ℝ) : ℂ) =
          ((x j.succ.castSucc - x (Fin.last (q + 1)) : ℝ) : ℂ) *
            ∏ k ∈ Finset.univ.erase j.succ, ((x j.succ.castSucc - x k.castSucc : ℝ) : ℂ) := by
      have hmem : Fin.last (q + 1) ∈ Finset.univ.erase j.succ.castSucc :=
        Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last _).symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hmem]
      congr 1
      symm
      refine Finset.prod_nbij Fin.castSucc
        (fun k hk ↦ by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
          exact ⟨Fin.castSucc_ne_last k, fun h ↦ hk (Fin.castSucc_injective _ h)⟩)
        (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
        (fun k hk ↦ by
          simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hk
          obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hk.1
          exact ⟨i, Finset.mem_coe.mpr <| Finset.mem_erase.mpr
            ⟨fun h ↦ hk.2 (congrArg Fin.castSucc h), Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hterm0 :
        -(Complex.exp (-Complex.I * (τ : ℂ) * (x (0 : Fin (q + 1)).castSucc : ℂ)) /
          (∏ k ∈ Finset.univ.erase (0 : Fin (q + 1)),
            ((x (0 : Fin (q + 1)).castSucc - x k.castSucc : ℝ) : ℂ)) /
          ((x (Fin.last (q + 1)) : ℂ) - (x 0 : ℂ))) =
        Complex.exp (-Complex.I * (τ : ℂ) * (x 0 : ℂ)) /
          ∏ k ∈ Finset.univ.erase (0 : Fin (q + 2)), ((x 0 - x k : ℝ) : ℂ) := by
      rw [hprod_zero]
      simp only [Fin.castSucc_zero]
      have hp0 : ∏ k ∈ Finset.univ.erase (0 : Fin (q + 1)),
          ((x 0 - x k.castSucc : ℝ) : ℂ) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ hne_pair fun h ↦ ?_
        exact (Finset.mem_erase.mp hk).1 (Fin.castSucc_injective _ (by simpa using h.symm))
      have hne_0l : (x 0 : ℂ) - (x (Fin.last (q + 1)) : ℂ) ≠ 0 := by
        intro h; exact hne0l (by linear_combination -h)
      push_cast
      field_simp [hne0l, hne_0l, hp0]
      ring
    have hterml :
        Complex.exp (-Complex.I * (τ : ℂ) * (x (Fin.last q).succ : ℂ)) /
          (∏ k ∈ Finset.univ.erase (Fin.last q),
            ((x (Fin.last q).succ - x k.succ : ℝ) : ℂ)) /
          ((x (Fin.last (q + 1)) : ℂ) - (x 0 : ℂ)) =
        Complex.exp (-Complex.I * (τ : ℂ) * (x (Fin.last (q + 1)) : ℂ)) /
          ∏ k ∈ Finset.univ.erase (Fin.last (q + 1)), ((x (Fin.last (q + 1)) - x k : ℝ) : ℂ) := by
      rw [hprod_last]
      simp only [Fin.succ_last]
      have hpl : ∏ k ∈ Finset.univ.erase (Fin.last q),
          ((x (Fin.last (q + 1)) - x k.succ : ℝ) : ℂ) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ hne_pair fun h ↦ ?_
        exact (Finset.mem_erase.mp hk).1
          (Fin.succ_injective _ (by simpa [Fin.succ_last] using h.symm))
      push_cast
      field_simp [hne0l, hpl]
    have hmid :
        (∑ j : Fin q,
          Complex.exp (-Complex.I * (τ : ℂ) * (x j.castSucc.succ : ℂ)) /
            (∏ k ∈ Finset.univ.erase j.castSucc,
              ((x j.castSucc.succ - x k.succ : ℝ) : ℂ)) /
            ((x (Fin.last (q + 1)) : ℂ) - (x 0 : ℂ))) -
        (∑ j : Fin q,
          Complex.exp (-Complex.I * (τ : ℂ) * (x j.succ.castSucc : ℂ)) /
            (∏ k ∈ Finset.univ.erase j.succ,
              ((x j.succ.castSucc - x k.castSucc : ℝ) : ℂ)) /
            ((x (Fin.last (q + 1)) : ℂ) - (x 0 : ℂ))) =
        ∑ j : Fin q,
          Complex.exp (-Complex.I * (τ : ℂ) * (x j.castSucc.succ : ℂ)) /
            ∏ k ∈ Finset.univ.erase j.castSucc.succ, ((x j.castSucc.succ - x k : ℝ) : ℂ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjeq : j.succ.castSucc = j.castSucc.succ := by ext; simp
      have hps := hprod_mid_succ j
      have hpc := hprod_mid_cast j
      rw [hjeq] at hpc ⊢
      have hPne : ∏ k ∈ Finset.univ.erase j.castSucc.succ,
          ((x j.castSucc.succ - x k : ℝ) : ℂ) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k hk ↦ hne_pair (Finset.mem_erase.mp hk).1.symm
      have hdiff0 : ((x j.castSucc.succ - x 0 : ℝ) : ℂ) ≠ 0 :=
        hne_pair (Fin.succ_ne_zero _)
      have hdiffl : ((x j.castSucc.succ - x (Fin.last (q + 1)) : ℝ) : ℂ) ≠ 0 :=
        hne_pair (by rw [← hjeq]; exact Fin.castSucc_ne_last _)
      have h1 : ∏ k ∈ Finset.univ.erase j.castSucc,
          ((x j.castSucc.succ - x k.succ : ℝ) : ℂ) =
          (∏ k ∈ Finset.univ.erase j.castSucc.succ, ((x j.castSucc.succ - x k : ℝ) : ℂ)) /
            ((x j.castSucc.succ - x 0 : ℝ) : ℂ) := by
        rw [eq_div_iff hdiff0, mul_comm]; exact hps.symm
      have h2 : ∏ k ∈ Finset.univ.erase j.succ,
          ((x j.castSucc.succ - x k.castSucc : ℝ) : ℂ) =
          (∏ k ∈ Finset.univ.erase j.castSucc.succ, ((x j.castSucc.succ - x k : ℝ) : ℂ)) /
            ((x j.castSucc.succ - x (Fin.last (q + 1)) : ℝ) : ℂ) := by
        rw [eq_div_iff hdiffl, mul_comm]; exact hpc.symm
      rw [h1, h2]
      push_cast at hne0l hdiff0 hdiffl ⊢
      field_simp [hPne, hne0l, hdiff0, hdiffl]
      ring
    simp only [Fin.succ_last] at hterml ⊢
    linear_combination hterm0 + hterml + hmid

/-- Bridge to `PaperLib`'s `Lagrange.dividedDiff`: for injective real nodes `x`, `expDividedDiff`
coincides with `Lagrange.dividedDiff` applied to `z ↦ e^{-i τ z}`. -/
theorem expDividedDiff_eq_lagrange_dividedDiff (τ : ℝ) {q : ℕ} {x : Fin (q + 1) → ℝ}
    (hx : Function.Injective x) :
    expDividedDiff τ x =
      Lagrange.dividedDiff (fun j ↦ (x j : ℂ))
        (fun z ↦ Complex.exp (-Complex.I * (τ : ℂ) * z)) := by
  rw [expDividedDiff_distinct τ hx, Lagrange.dividedDiff_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [div_eq_mul_inv, Complex.ofReal_sub, Finset.prod_inv_distrib]

/-! ### Complete homogeneous symmetric polynomials and Taylor series (Appendix A, Eq. `eq:ts`) -/

/-- The complete homogeneous symmetric polynomial of degree `m` in `x_0, ..., x_q`, denoted
`[x_0, ..., x_q]^{q + m}` in Appendix A, Eq. `eq:ts`. -/
def completeHomogeneous {q : ℕ} (x : Fin (q + 1) → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Nat.antidiagonalTuple (q + 1) m, ∏ j : Fin (q + 1), x j ^ k j

@[simp]
theorem completeHomogeneous_zero {q : ℕ} (x : Fin (q + 1) → ℝ) :
    completeHomogeneous x 0 = 1 := by
  unfold completeHomogeneous
  rw [Finset.Nat.antidiagonalTuple_zero_right]
  simp

theorem completeHomogeneous_fin_one (x : Fin 1 → ℝ) (m : ℕ) :
    completeHomogeneous x m = x 0 ^ m := by
  simp [completeHomogeneous, Finset.Nat.antidiagonalTuple_one]

/-- Pascal-type recurrence for complete homogeneous symmetric polynomials:
`h_{m + 1}(x_0, ..., x_{q + 1}) = x_0 h_m(x_0, ..., x_{q + 1}) + h_{m + 1}(x_1, ..., x_{q + 1})`. -/
theorem completeHomogeneous_succ_succ {q : ℕ} (x : Fin (q + 2) → ℝ) (m : ℕ) :
    completeHomogeneous x (m + 1) =
      x 0 * completeHomogeneous x m + completeHomogeneous (x ∘ Fin.succ) (m + 1) := by
  unfold completeHomogeneous
  rw [Finset.mul_sum]
  have hpart := (Finset.sum_filter_add_sum_filter_not
    (Finset.Nat.antidiagonalTuple (q + 2) (m + 1)) (fun k : Fin (q + 2) → ℕ ↦ 0 < k 0)
    (fun k ↦ ∏ j : Fin (q + 2), x j ^ k j)).symm
  rw [hpart]
  congr 1
  · refine Finset.sum_nbij
      (fun k : Fin (q + 2) → ℕ ↦ Fin.cons (k 0 - 1) (k ∘ Fin.succ))
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hk ⊢
        rcases hk with ⟨hsum, hpos⟩
        rw [Fin.sum_univ_succ] at hsum ⊢
        simp only [Fin.cons_zero, Fin.cons_succ]
        change k 0 - 1 + ∑ i : Fin (q + 1), k i.succ = m
        omega)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
        ext j
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · have h0 := congrFun heq 0
          simp only [Fin.cons_zero] at h0
          omega
        · simpa [Fin.cons_succ] using congrFun heq i.succ)
      (fun k' hk' ↦ by
        simp only [Finset.mem_coe, Finset.Nat.mem_antidiagonalTuple] at hk'
        refine ⟨Fin.cons (k' 0 + 1) (k' ∘ Fin.succ), ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple,
            Fin.cons_zero]
          refine ⟨?_, Nat.succ_pos _⟩
          rw [Fin.sum_univ_succ] at hk' ⊢
          simp only [Fin.cons_zero, Fin.cons_succ]
          change k' 0 + 1 + ∑ i : Fin (q + 1), k' i.succ = m + 1
          omega
        · ext j
          refine Fin.cases (by simp) (fun i ↦ by simp) j)
      (fun k hk ↦ by
        simp only [Finset.mem_filter] at hk
        conv_lhs => rw [Fin.prod_univ_succ]
        conv_rhs => rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hpow : x 0 ^ k 0 = x 0 * x 0 ^ (k 0 - 1) := by
          obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk.2)
          rw [hr, pow_succ', Nat.succ_sub_one]
        rw [hpow, mul_assoc]
        rfl)
  · refine Finset.sum_nbij
      (fun k : Fin (q + 2) → ℕ ↦ k ∘ Fin.succ)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, not_lt,
          Nat.le_zero] at hk ⊢
        rw [Fin.sum_univ_succ, hk.2, zero_add] at hk
        exact hk.1)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, not_lt, Nat.le_zero] at hk₁ hk₂
        ext j
        refine Fin.cases (by rw [hk₁.2, hk₂.2]) (fun i ↦ congrFun heq i) j)
      (fun k' hk' ↦ by
        simp only [Finset.mem_coe, Finset.Nat.mem_antidiagonalTuple] at hk'
        refine ⟨Fin.cons 0 k', ?_, by ext i; simp⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple,
          Fin.cons_zero, lt_self_iff_false, not_false_eq_true, and_true]
        rw [Fin.sum_univ_succ]
        simpa using hk')
      (fun k hk ↦ by
        simp only [Finset.mem_filter, not_lt, Nat.le_zero] at hk
        rw [Fin.prod_univ_succ, hk.2, pow_zero, one_mul]
        rfl)

/-- Power entries of `bidiagMatrix x` match the complete homogeneous symmetric polynomials
(Appendix A, Eq. `eq:ts`): `(B(x)^n)_{0, q}` vanishes for `n < q` and equals
`completeHomogeneous x (n - q)` for `n ≥ q`. -/
theorem bidiagMatrix_pow_top_right :
    ∀ {q : ℕ} (x : Fin (q + 1) → ℝ) (n : ℕ),
      (bidiagMatrix x ^ n) 0 (Fin.last q) =
        if n < q then 0 else (completeHomogeneous x (n - q) : ℂ)
  | 0, x, n => by
    have hdiag : bidiagMatrix x = Matrix.diagonal (fun _ : Fin 1 ↦ (x 0 : ℂ)) := by
      ext i j; fin_cases i; fin_cases j; simp [bidiagMatrix]
    rw [hdiag, Matrix.diagonal_pow]
    simp [completeHomogeneous_fin_one]
  | q + 1, x, 0 => by
    have hne : (0 : Fin (q + 2)) ≠ Fin.last (q + 1) := Fin.last_pos.ne
    simp [hne]
  | q + 1, x, n + 1 => by
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest : ∑ k : Fin q, bidiagMatrix x 0 k.succ.succ *
        (bidiagMatrix x ^ n) k.succ.succ (Fin.last (q + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [bidiagMatrix_apply_of_gt_succ x (by simp), zero_mul]
    rw [hrest, add_zero, bidiagMatrix_apply_diag,
      bidiagMatrix_apply_superdiag x 0 (Fin.succ 0) (by simp), one_mul]
    have hsub1 : (bidiagMatrix x ^ n) (Fin.succ 0) (Fin.last (q + 1)) =
        (bidiagMatrix (x ∘ Fin.succ) ^ n) 0 (Fin.last q) := by
      have h1le : (Fin.succ 0 : Fin (q + 2)) ≤ Fin.last (q + 1) := by
        change (1 : ℕ) ≤ q + 1; omega
      set m : ℕ := (Fin.last (q + 1) : Fin (q + 2)).1 - (Fin.succ 0 : Fin (q + 2)).1
      have hlen : m = q := by simp [m]
      have hp := bidiagMatrix_pow_subSlice x (Fin.succ 0) (Fin.last (q + 1)) h1le n
        (0 : Fin (m + 1)) (Fin.last m)
      have ha : (⟨(Fin.succ 0 : Fin (q + 2)).1 + (0 : Fin (m + 1)).1, by omega⟩ : Fin (q + 2)) =
          Fin.succ 0 := by ext; simp
      have hb : (⟨(Fin.succ 0 : Fin (q + 2)).1 + (Fin.last m).1, by omega⟩ : Fin (q + 2)) =
          Fin.last (q + 1) := by ext; simp [m]; omega
      rw [ha, hb] at hp
      rw [hp]
      have hcast : ∀ (k : ℕ) (hk : k = q) (y : Fin (k + 1) → ℝ),
          (∀ j : Fin (k + 1), y j = (x ∘ Fin.succ) ⟨j.1, by omega⟩) →
          (bidiagMatrix y ^ n) 0 (Fin.last k) =
            (bidiagMatrix (x ∘ Fin.succ) ^ n) 0 (Fin.last q) := by
        rintro _ rfl y hy
        have hy' : y = x ∘ Fin.succ := by ext j; exact hy j
        rw [hy']
      exact hcast m hlen (subSlice x (Fin.succ 0) (Fin.last (q + 1)) h1le) fun j ↦ by
        simp only [subSlice_apply, Function.comp_apply, Fin.succ_mk, Fin.val_succ, Fin.val_zero]
        congr 1; ext; dsimp; omega
    rw [hsub1, bidiagMatrix_pow_top_right x n, bidiagMatrix_pow_top_right (x ∘ Fin.succ) n]
    by_cases hlt : n + 1 < q + 1
    · have h1 : n < q + 1 := by omega
      have h2 : n < q := by omega
      simp [hlt, h1, h2]
    · by_cases heq : n = q
      · subst heq
        simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, completeHomogeneous_zero,
          Complex.ofReal_one, Nat.lt_add_one, mul_zero, zero_add]
      · have h1 : ¬ n < q + 1 := by omega
        have h2 : ¬ n < q := by omega
        have hsub : n + 1 - (q + 1) = (n - (q + 1)) + 1 := by omega
        have hsub' : n - q = (n - (q + 1)) + 1 := by omega
        simp only [hlt, h1, h2, ↓reduceIte, hsub, hsub']
        rw [completeHomogeneous_succ_succ]
        push_cast
        ring

/-- Taylor expansion of `e^{-i τ [x_0, ..., x_q]}` in complete homogeneous symmetric polynomials
(Appendix A, Eqs. (30)–(32)):
`e^{-i τ [x_0, ..., x_q]} = ∑_{m=0}^∞ ((-i τ)^{q + m} / (q + m)!) · completeHomogeneous x m`. -/
theorem expDividedDiff_hasSum_completeHomogeneous (τ : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ) :
    HasSum (fun m : ℕ ↦
        (-Complex.I * (τ : ℂ)) ^ (q + m) / ((q + m).factorial : ℂ) *
          (completeHomogeneous x m : ℂ))
      (expDividedDiff τ x) := by
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    ((-Complex.I * (τ : ℂ)) • bidiagMatrix x)
  have hentry : HasSum
      (fun n ↦ (((n.factorial : ℂ)⁻¹ • ((-Complex.I * (τ : ℂ)) • bidiagMatrix x) ^ n)
        0 (Fin.last q)))
      (expDividedDiff τ x) :=
    hsum.map
      (AddMonoidHom.mk'
        (fun M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ ↦ M 0 (Fin.last q)) (fun _ _ ↦ rfl))
      ((continuous_apply (Fin.last q)).comp (continuous_apply 0))
  have hshift := (hasSum_nat_add_iff' q).mpr hentry
  have hhead : ∑ i ∈ Finset.range q,
      (((i.factorial : ℂ)⁻¹ • ((-Complex.I * (τ : ℂ)) • bidiagMatrix x) ^ i)
        0 (Fin.last q)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hlt : i < q := Finset.mem_range.mp hi
    rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      bidiagMatrix_pow_top_right x i, ite_eq_left_iff.mpr (fun hc ↦ (hc hlt).elim), mul_zero,
      mul_zero]
  rw [hhead, sub_zero] at hshift
  refine hshift.congr_fun fun m ↦ ?_
  have hnotlt : ¬ m + q < q := by omega
  rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    bidiagMatrix_pow_top_right x (m + q), ite_eq_right_iff.mpr (fun hc ↦ (hnotlt hc).elim),
    Nat.add_sub_cancel, add_comm m q]
  ring

/-! ### Leibniz rule and `K`-fold subdivision (Section 3.2, Eqs. (8)–(9)) -/

/-- Two-term Leibniz rule for exponential divided differences (Section 3.2, Eq. (8)):
`e^{-i (τ₁ + τ₂) [x_0, ..., x_q]} = ∑_j e^{-i τ₁ [x_0, ..., x_j]} e^{-i τ₂ [x_j, ..., x_q]}`. -/
theorem expDividedDiff_add (τ₁ τ₂ : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ) :
    expDividedDiff (τ₁ + τ₂) x =
      ∑ j : Fin (q + 1),
        expDividedDiff τ₁ (subSlice x 0 j (Fin.zero_le j)) *
          expDividedDiff τ₂ (subSlice x j (Fin.last q) (Fin.le_last j)) := by
  unfold expDividedDiff
  have hsmul : (-Complex.I * ((τ₁ + τ₂ : ℝ) : ℂ)) • bidiagMatrix x =
      (-Complex.I * (τ₁ : ℂ)) • bidiagMatrix x + (-Complex.I * (τ₂ : ℂ)) • bidiagMatrix x := by
    push_cast; rw [mul_add, add_smul]
  have hcomm : Commute ((-Complex.I * (τ₁ : ℂ)) • bidiagMatrix x)
      ((-Complex.I * (τ₂ : ℂ)) • bidiagMatrix x) :=
    (Commute.refl _).smul_left _ |>.smul_right _
  have hexp_add : NormedSpace.exp ((-Complex.I * (τ₁ : ℂ)) • bidiagMatrix x +
        (-Complex.I * (τ₂ : ℂ)) • bidiagMatrix x) =
      NormedSpace.exp ((-Complex.I * (τ₁ : ℂ)) • bidiagMatrix x) *
        NormedSpace.exp ((-Complex.I * (τ₂ : ℂ)) • bidiagMatrix x) :=
    Matrix.exp_add_of_commute _ _ hcomm
  rw [hsmul, hexp_add, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [exp_bidiagMatrix_apply_eq_expDividedDiff τ₁ x (Fin.zero_le j),
    exp_bidiagMatrix_apply_eq_expDividedDiff τ₂ x (Fin.le_last j)]
  rfl

/-- Parameterized splitting form of Eq. (8): for any `ξ : ℝ`,
`e^{-i τ [x_0, ..., x_q]} = ∑_j e^{-i ξ τ [x_0, ..., x_j]} e^{-i (1 - ξ) τ [x_j, ..., x_q]}`. -/
theorem expDividedDiff_split (τ ξ : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ) :
    expDividedDiff τ x =
      ∑ j : Fin (q + 1),
        expDividedDiff (ξ * τ) (subSlice x 0 j (Fin.zero_le j)) *
          expDividedDiff ((1 - ξ) * τ) (subSlice x j (Fin.last q) (Fin.le_last j)) := by
  have h : ξ * τ + (1 - ξ) * τ = τ := by ring
  simpa only [h] using expDividedDiff_add (ξ * τ) ((1 - ξ) * τ) x

/-- Nondecreasing `K`-chains `a = c_0 ≤ c_1 ≤ ... ≤ c_K = b` in `Fin (q + 1)`. -/
def monChainsBetween {q : ℕ} (K : ℕ) (a b : Fin (q + 1)) :
    Finset (Fin (K + 1) → Fin (q + 1)) :=
  Finset.univ.filter fun c ↦ Monotone c ∧ c 0 = a ∧ c (Fin.last K) = b

/-- Membership characterization for `monChainsBetween`. -/
theorem mem_monChainsBetween {q K : ℕ} {a b : Fin (q + 1)}
    {c : Fin (K + 1) → Fin (q + 1)} :
    c ∈ monChainsBetween K a b ↔ Monotone c ∧ c 0 = a ∧ c (Fin.last K) = b := by
  simp [monChainsBetween]

/-- Nondecreasing `K`-chains `0 = c_0 ≤ c_1 ≤ ... ≤ c_K = q` (Section 3.2, Eq. `eq:etau`). -/
def monChains (K q : ℕ) : Finset (Fin (K + 1) → Fin (q + 1)) :=
  monChainsBetween K 0 (Fin.last q)

/-- `monChains K q` equals `monChainsBetween K 0 (Fin.last q)`. -/
theorem monChains_eq_monChainsBetween (K q : ℕ) :
    monChains K q = monChainsBetween K 0 (Fin.last q) := by
  rfl

/-- Membership characterization for `monChains`. -/
theorem mem_monChains {K q : ℕ} {c : Fin (K + 1) → Fin (q + 1)} :
    c ∈ monChains K q ↔ Monotone c ∧ c 0 = 0 ∧ c (Fin.last K) = Fin.last q := by
  simp [monChains, monChainsBetween]

/-- For any upper-triangular matrix `M`, `(M ^ K) a b` expands as the sum over all nondecreasing
`K`-chains `a = c_0 ≤ c_1 ≤ ... ≤ c_K = b` of `∏ l, M (c l) (c (l + 1))`. -/
theorem upperTriangular_pow_apply_eq_sum_monChains {q : ℕ}
    {M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ}
    (hM : ∀ a b : Fin (q + 1), b < a → M a b = 0) :
    ∀ (K : ℕ) (a b : Fin (q + 1)),
      (M ^ K) a b =
        ∑ c ∈ monChainsBetween K a b, ∏ l : Fin K, M (c l.castSucc) (c l.succ)
  | 0, a, b => by
    simp only [pow_zero, Matrix.one_apply, Finset.univ_eq_empty, Finset.prod_empty,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    by_cases hab : a = b
    · subst hab
      have hcard : (monChainsBetween 0 a a).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨fun _ ↦ a, ?_⟩
        ext c
        simp only [monChainsBetween, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, h0, _⟩
          ext i; fin_cases i; exact congrArg Fin.val h0
        · rintro rfl
          exact ⟨monotone_const, rfl, rfl⟩
      rw [hcard]; simp
    · have hempty : monChainsBetween 0 a b = ∅ := by
        ext c
        simp only [monChainsBetween, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        rintro ⟨_, h0, h1⟩
        exact hab (h0.symm.trans (by simpa using h1))
      rw [hempty]; simp [hab]
  | K + 1, a, b => by
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [upperTriangular_pow_apply_eq_sum_monChains hM K]
    have hfilt :
        ∑ k : Fin (q + 1),
          (∑ c ∈ monChainsBetween K a k, ∏ l : Fin K, M (c l.castSucc) (c l.succ)) * M k b =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (q + 1) ↦ k ≤ b),
          ∑ c ∈ monChainsBetween K a k,
            (∏ l : Fin K, M (c l.castSucc) (c l.succ)) * M k b := by
      simp_rw [Finset.sum_mul]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
      simp [hM k b hk]
    rw [hfilt, Finset.sum_sigma']
    refine Finset.sum_nbij
      (fun p : Σ k : Fin (q + 1), (Fin (K + 1) → Fin (q + 1)) ↦ Fin.snoc p.2 b)
      (fun p hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
          true_and, monChainsBetween] at hp ⊢
        refine ⟨?_, ?_, Fin.snoc_last _ _⟩
        · intro i j hij
          induction i using Fin.lastCases with
          | last =>
            have hj : j = Fin.last (K + 1) := le_antisymm (Fin.le_last j) hij
            subst hj; exact le_rfl
          | cast i' =>
            induction j using Fin.lastCases with
            | last =>
              simp only [Fin.snoc_castSucc, Fin.snoc_last]
              exact (hp.2.1 (Fin.le_last i')).trans (hp.2.2.2.le.trans hp.1)
            | cast j' =>
              simp only [Fin.snoc_castSucc]
              exact hp.2.1 (Fin.castSucc_le_castSucc_iff.mp hij)
        · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; exact hp.2.2.1)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
          true_and, monChainsBetween] at hp₁ hp₂
        have h2 : p₁.2 = p₂.2 := by
          funext i
          have := congrArg (fun f ↦ f i.castSucc) heq
          simpa [Fin.snoc_castSucc] using this
        have h1 : p₁.1 = p₂.1 := by
          rw [← hp₁.2.2.2, ← hp₂.2.2.2, h2]
        exact Sigma.ext h1 (heq_of_eq h2))
      (fun c hc ↦ by
        simp only [monChainsBetween, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
          true_and] at hc
        refine ⟨⟨c (Fin.castSucc (Fin.last K)), c ∘ Fin.castSucc⟩, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
            true_and, monChainsBetween]
          refine ⟨?_, hc.1.comp Fin.strictMono_castSucc.monotone, ?_, rfl⟩
          · rw [← hc.2.2]; exact hc.1 (Fin.le_last _)
          · simpa using hc.2.1
        · ext i
          induction i using Fin.lastCases with
          | last => simp [Fin.snoc_last, hc.2.2]
          | cast i' => simp [Fin.snoc_castSucc])
      (fun p hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
          true_and, monChainsBetween] at hp
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hp.2.2.2]
        congr 1
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        have hcs : l.castSucc.succ = l.succ.castSucc := by ext; simp
        rw [hcs, Fin.snoc_castSucc])

/-- The `K`-fold Leibniz subdivision identity (Section 3.2, Eq. `eq:etau`):
`e^{-i τ [x_0, ..., x_q]} = (exp ((-i (τ/K)) • B(x))^K)_{0, q}` equals the sum over all
nondecreasing chains `0 = c_0 ≤ c_1 ≤ ... ≤ c_K = q` of
`∏_l e^{-i (τ/K) [x_{c_l}, ..., x_{c_{l+1}}]}`. -/
theorem expDividedDiff_subdivide {K : ℕ} (hK : 0 < K) (τ : ℝ) {q : ℕ}
    (x : Fin (q + 1) → ℝ) :
    expDividedDiff τ x =
      ∑ c ∈ monChains K q,
        ∏ l : Fin K,
          NormedSpace.exp ((-Complex.I * ((τ / K : ℝ) : ℂ)) • bidiagMatrix x)
            (c l.castSucc) (c l.succ) := by
  have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hpow : NormedSpace.exp ((-Complex.I * (τ : ℂ)) • bidiagMatrix x) =
      NormedSpace.exp ((-Complex.I * ((τ / K : ℝ) : ℂ)) • bidiagMatrix x) ^ K := by
    rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 2
    push_cast
    field_simp [hK0]
  unfold expDividedDiff
  rw [hpow]
  exact upperTriangular_pow_apply_eq_sum_monChains
    (fun a b hba ↦ exp_bidiagMatrix_apply_eq_zero_of_lt (τ / K) x hba) K 0 (Fin.last q)

end Papers.arxiv_2412_10667
