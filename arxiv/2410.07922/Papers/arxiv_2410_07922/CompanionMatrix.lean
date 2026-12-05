module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Solutions for $k$-generalized
   Fibonacci numbers using Fuss-Catalan numbers", arXiv:2410.07922 (v1),
   https://arxiv.org/abs/2410.07922v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07922.BasisSequences
public import PaperLib.Algebra.LinearRecurrence.Companion
public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.Algebra.MvPolynomial.DicksonTwo
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Papers.arxiv_2410_07922.FussCatalanRoots

/-!
# Companion Matrix Formalism for Constant-Coefficient Linear Recurrences

This module formalizes Section 8 of S. R. Mane, *Solutions for
$k$-generalized Fibonacci numbers using Fuss-Catalan numbers* (`arXiv:2410.07922v1`), covering
the companion matrix $C_k$, its bridges to `LinearRecurrence.companionMatrix`
and `Matrix.companion`, its characteristic polynomial, determinant, trace, invertibility,
eigenvectors, eigenvalues, power iteration (eq. (8.4)), column-basis correspondence,
Proposition 8.1, and the Chen--Louck multinomial entry formula
(`\label{eq:cijn}`, eq. (8.3)).

## Main declarations

* `Papers.arxiv_2410_07922.maneCompanion`,
  `Papers.arxiv_2410_07922.maneCompanion_eq_transpose_submatrix_companion`,
  `Papers.arxiv_2410_07922.maneCompanion_eq_submatrix_companionMatrix`,
  `Papers.arxiv_2410_07922.maneCompanion_eq_reindex_companionMatrix`,
  `Papers.arxiv_2410_07922.charpoly_maneCompanion`, `Papers.arxiv_2410_07922.det_maneCompanion`,
  `Papers.arxiv_2410_07922.trace_maneCompanion`,
  `Papers.arxiv_2410_07922.isUnit_maneCompanion_iff`,
  `Papers.arxiv_2410_07922.maneCompanion_mulVec_eigenvector`,
  `Papers.arxiv_2410_07922.maneCompanion_eigenvector_ne_zero`,
  `Papers.arxiv_2410_07922.hasEigenvalue_toLin'_maneCompanion_of_isRoot`,
  `Papers.arxiv_2410_07922.hasEigenvalue_toLin'_maneCompanion_fibRoot`: companion matrix
  $C_k$, canonical bridges, spectral/determinant formulas, eigenvectors, and
  eigenvalues.
* `Papers.arxiv_2410_07922.maneCompanion_pow_mulVec_solution`,
  `Papers.arxiv_2410_07922.maneCompanion_pow_entry_eq_basisGenSeq`: power iteration on
  recurrence solutions (eq. (8.4)) and column-basis correspondence.
* `Papers.arxiv_2410_07922.maneCompanion_pow_entry_eq_sum_col_zero_add`,
  `Papers.arxiv_2410_07922.maneCompanion_pow_entry_ident`: column-zero expansion and
  Proposition 8.1 for `i.1 < n + j.1`.
* `Papers.arxiv_2410_07922.weightedTuples`, `Papers.arxiv_2410_07922.chenLouckWeight`,
  `Papers.arxiv_2410_07922.chenLouckWeight_cast_eq`,
  `Papers.arxiv_2410_07922.maneCompanion_pow_zero_zero_eq_multinomial`,
  `Papers.arxiv_2410_07922.maneCompanion_pow_entry_eq_chenLouck`,
  `Papers.arxiv_2410_07922.maneCompanion_pow_entry_eq_chenLouck_field`: Chen--Louck
  multinomial entry formula.
* `Papers.arxiv_2410_07922.maneCompanion_column_index_typo_counterexample`,
  `Papers.arxiv_2410_07922.prop8_1_missing_bound_counterexample`: verified errata witnesses.

## Source correspondence

* `\label{sec:compmtx}`, lines 756--759: `maneCompanion`,
  `maneCompanion_eq_transpose_submatrix_companion`, `maneCompanion_eq_submatrix_companionMatrix`,
  `maneCompanion_eq_reindex_companionMatrix`, `charpoly_maneCompanion`, `det_maneCompanion`,
  `trace_maneCompanion`, `isUnit_maneCompanion_iff`, `maneCompanion_mulVec_eigenvector`,
  `maneCompanion_eigenvector_ne_zero`, `hasEigenvalue_toLin'_maneCompanion_of_isRoot`,
  `hasEigenvalue_toLin'_maneCompanion_fibRoot`
* Eq. (8.4) and line 781: `maneCompanion_pow_mulVec_solution`,
  `maneCompanion_pow_entry_eq_basisGenSeq`
* `\label{thm:ident_cmpmtx}`, `\label{eq:cijn_ident}`:
  `maneCompanion_pow_entry_eq_sum_col_zero_add`, `maneCompanion_pow_entry_ident`
* `\label{eq:cijn}` (eq. (8.3)): `weightedTuples`, `chenLouckWeight`, `chenLouckWeight_cast_eq`,
  `maneCompanion_pow_zero_zero_eq_multinomial`, `maneCompanion_pow_entry_eq_chenLouck`,
  `maneCompanion_pow_entry_eq_chenLouck_field`

## Formalization Notes

1. Index sign typo in `arXiv:2410.07922v1` (line 781): line 781 prints
   $W_{k-j}(n - k - i) = c_{i,j}^{(n)}$ instead of $W_{k-j}(n + k - i) = c_{i,j}^{(n)}$;
   `maneCompanion_column_index_typo_counterexample` witnesses $W_1(-1) = 1/2 \ne 3 = c_{1,1}^{(2)}$
   at $k = 2$, $n = 2$, $\beta = (1, 2)$ over $\mathbb{Q}$.
2. Missing index bound in Proposition 8.1 (`\label{thm:ident_cmpmtx}`,
   lines 782--790 of `arXiv:2410.07922v1`): `\label{eq:cijn_ident}` requires $n > i - j$
   (`i.1 < n + j.1` in 0-based indexing). `prop8_1_missing_bound_counterexample` witnesses the
   boundary failure $1 \ne 0$ at $k = 3$, $n = 1$, $i = \langle 2, \_ \rangle$,
   $j = \langle 1, \_ \rangle$ over $\mathbb{Z}$.
-/

public section

open Finset Polynomial PaperLib
open scoped Matrix Nat

namespace Papers.arxiv_2410_07922

/-! ### 1. Companion matrix definition, bridges, and spectral properties -/

section DefinitionAndCharpoly

/-- The $k \times k$ Mane / Chen--Louck companion matrix $C_k$ (`\label{eq:ck}` of
`arXiv:2410.07922v1`) associated to recurrence coefficients $\beta : \mathrm{Fin}\,k \to R$,
with row `0` given by $\beta$ and subdiagonal `(j + 1, j)` entries equal to `1`. -/
@[expose]
def maneCompanion {k : ℕ} {R : Type*} [Semiring R] (β : Fin k → R) :
    Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j ↦ if i.1 = 0 then β j else if i.1 = j.1 + 1 then 1 else 0

/-- Definitional unfolding of `maneCompanion`. -/
theorem maneCompanion_def {k : ℕ} {R : Type*} [Semiring R] (β : Fin k → R) :
    maneCompanion β =
      Matrix.of fun i j ↦ if i.1 = 0 then β j else if i.1 = j.1 + 1 then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `maneCompanion`. -/
@[simp, grind =]
theorem maneCompanion_apply {k : ℕ} {R : Type*} [Semiring R] (β : Fin k → R) (i j : Fin k) :
    maneCompanion β i j = if i.1 = 0 then β j else if i.1 = j.1 + 1 then 1 else 0 :=
  rfl

/-- Row `0` of `maneCompanion β` equals `β`. -/
theorem maneCompanion_zero_row {d : ℕ} {R : Type*} [Semiring R]
    (β : Fin (d + 1) → R) (j : Fin (d + 1)) :
    maneCompanion β 0 j = β j := by
  rw [maneCompanion_apply, Fin.val_zero, ite_eq_left rfl]

/-- Successor row `i.succ` of `maneCompanion β` has `1` at `i.castSucc` and `0` elsewhere. -/
theorem maneCompanion_succ_row {d : ℕ} {R : Type*} [Semiring R]
    (β : Fin (d + 1) → R) (i : Fin d) (j : Fin (d + 1)) :
    maneCompanion β i.succ j = if j = i.castSucc then 1 else 0 := by
  rw [maneCompanion_apply, Fin.val_succ, ite_eq_right (Nat.succ_ne_zero i.1)]
  congr 1
  exact propext ⟨fun h ↦ Fin.ext (by simp only [Fin.val_castSucc]; omega),
    fun h ↦ by subst h; simp [Fin.val_castSucc]⟩

private lemma charPoly_genRecurrence_coeff_fin {k : ℕ} {R : Type*} [CommRing R]
    (β : Fin k → R) (i : Fin k) :
    (genRecurrence β).charPoly.coeff i.1 = -β i.rev := by
  have hi : i.1 < (genRecurrence β).order := by rw [genRecurrence_order]; exact i.isLt
  rw [LinearRecurrence.charPoly_coeff_of_lt hi]
  exact congrArg (fun x ↦ -x) (genRecurrence_coeffs β ⟨i.1, hi⟩)

/-- Bridge between `maneCompanion β` and `Matrix.companion`: `maneCompanion β` equals the
transpose of `Matrix.companion k (genRecurrence β).charPoly` reindexed by `Fin.revPerm`. -/
theorem maneCompanion_eq_transpose_submatrix_companion {k : ℕ} {R : Type*} [CommRing R]
    (β : Fin k → R) :
    maneCompanion β =
      ((Matrix.companion k (genRecurrence β).charPoly)ᵀ).submatrix Fin.revPerm Fin.revPerm := by
  ext i j
  rw [maneCompanion_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
    Matrix.companion_apply, Fin.revPerm_apply, Fin.revPerm_apply]
  have hi := i.isLt; have hj := j.isLt
  by_cases hi0 : i.1 = 0
  · have hnot : ¬ (i.rev.1 + 1 < k) := by rw [Fin.val_rev, hi0]; omega
    rw [ite_eq_left hi0, ite_eq_right hnot, charPoly_genRecurrence_coeff_fin, neg_neg, Fin.rev_rev]
  · have hlt : i.rev.1 + 1 < k := by rw [Fin.val_rev]; omega
    rw [ite_eq_right hi0, ite_eq_left hlt]
    have heq : j.rev.1 = i.rev.1 + 1 ↔ i.1 = j.1 + 1 := by
      rw [Fin.val_rev, Fin.val_rev]; omega
    simp only [heq]

/-- Bridge between `maneCompanion β` and `LinearRecurrence.companionMatrix`: `maneCompanion β`
equals `(genRecurrence β).companionMatrix` reindexed on both rows and columns by `Fin.revPerm`. -/
theorem maneCompanion_eq_submatrix_companionMatrix {k : ℕ} {R : Type*} [CommRing R]
    (β : Fin k → R) :
    maneCompanion β =
      (genRecurrence β).companionMatrix.submatrix
        (Fin.revPerm.trans (Fin.castOrderIso (genRecurrence_order β).symm).toEquiv)
        (Fin.revPerm.trans (Fin.castOrderIso (genRecurrence_order β).symm).toEquiv) := by
  ext i j
  rw [maneCompanion_apply, Matrix.submatrix_apply]
  have hi := i.isLt; have hj := j.isLt
  set r := (Fin.revPerm.trans (Fin.castOrderIso (genRecurrence_order β).symm).toEquiv) i
  set c := (Fin.revPerm.trans (Fin.castOrderIso (genRecurrence_order β).symm).toEquiv) j
  have hr_val : r.1 = k - 1 - i.1 := by
    change ((Fin.cast (genRecurrence_order β).symm i.rev : Fin (genRecurrence β).order).1) =
      k - 1 - i.1
    rw [Fin.val_cast, Fin.val_rev]
    omega
  have hc_val : c.1 = k - 1 - j.1 := by
    change ((Fin.cast (genRecurrence_order β).symm j.rev : Fin (genRecurrence β).order).1) =
      k - 1 - j.1
    rw [Fin.val_cast, Fin.val_rev]
    omega
  have hord : (genRecurrence β).order = k := genRecurrence_order β
  by_cases hi0 : i.1 = 0
  · have hnot : ¬ (r.1 + 1 < (genRecurrence β).order) := by omega
    rw [ite_eq_left hi0, LinearRecurrence.companionMatrix_apply_of_not_lt _ hnot]
    change β j = β c.rev
    congr 1
    ext
    have hc := c.isLt
    rw [Fin.val_rev]
    omega
  · have hlt : r.1 + 1 < (genRecurrence β).order := by omega
    rw [ite_eq_right hi0, LinearRecurrence.companionMatrix_apply_of_lt _ hlt]
    have heq : (⟨r.1 + 1, hlt⟩ : Fin (genRecurrence β).order) = c ↔ i.1 = j.1 + 1 := by
      rw [Fin.ext_iff]
      dsimp only
      omega
    simp only [heq]

/-- Permutation-similarity conjugate form of `maneCompanion_eq_submatrix_companionMatrix` via
`Matrix.reindex`. -/
theorem maneCompanion_eq_reindex_companionMatrix {k : ℕ} {R : Type*} [CommRing R]
    (β : Fin k → R) :
    maneCompanion β =
      Matrix.reindex
        ((Fin.revPerm.trans (Fin.castOrderIso (genRecurrence_order β).symm).toEquiv).symm)
        ((Fin.revPerm.trans (Fin.castOrderIso (genRecurrence_order β).symm).toEquiv).symm)
        (genRecurrence β).companionMatrix := by
  rw [Matrix.reindex_apply, Equiv.symm_symm, maneCompanion_eq_submatrix_companionMatrix]

/-- The characteristic polynomial of `maneCompanion β` equals `(genRecurrence β).charPoly`
(`\label{sec:compmtx}` of `arXiv:2410.07922v1`). -/
theorem charpoly_maneCompanion {k : ℕ} {R : Type*} [CommRing R] (β : Fin k → R) :
    (maneCompanion β).charpoly = (genRecurrence β).charPoly := by
  rw [maneCompanion_eq_reindex_companionMatrix, Matrix.charpoly_reindex,
    LinearRecurrence.charpoly_companionMatrix]

/-- Determinant of `maneCompanion β` for `0 < k`:
$\det(C_k) = (-1)^{k + 1} \beta_{k - 1}$. -/
theorem det_maneCompanion {k : ℕ} {R : Type*} [CommRing R] (hk : 0 < k) (β : Fin k → R) :
    (maneCompanion β).det = (-1) ^ (k + 1) * β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
  rw [maneCompanion_eq_reindex_companionMatrix, Matrix.det_reindex_self,
    LinearRecurrence.det_companionMatrix]
  have hord : (genRecurrence β).order = k := genRecurrence_order β
  have hk_ord : 0 < (genRecurrence β).order := by rw [hord]; exact hk
  have hcoeff := charPoly_genRecurrence_coeff_fin β ⟨0, hk⟩
  have h0_eq : (genRecurrence β).charPoly.coeff
      (⟨0, hk_ord⟩ : Fin (genRecurrence β).order).1 =
        -β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
    have h0 : (⟨0, hk_ord⟩ : Fin (genRecurrence β).order).1 = (⟨0, hk⟩ : Fin k).1 := rfl
    rw [h0, hcoeff]
    have hrev : (⟨0, hk⟩ : Fin k).rev = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
      ext; simp [Fin.val_rev]
    rw [hrev]
  rw [h0_eq, hord, pow_succ]
  ring

/-- Trace of `maneCompanion β` for `0 < k`: $\mathrm{tr}(C_k) = \beta_0$. -/
theorem trace_maneCompanion {k : ℕ} {R : Type*} [Semiring R] (hk : 0 < k) (β : Fin k → R) :
    (maneCompanion β).trace = β ⟨0, hk⟩ := by
  rw [Matrix.trace, Finset.sum_eq_single ⟨0, hk⟩]
  · simp [Matrix.diag_apply, maneCompanion_apply]
  · intro i _ hi
    have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [Matrix.diag_apply, maneCompanion_apply, hi0]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- For `0 < k`, `maneCompanion β` is invertible over `R` if and only if the final recurrence
coefficient $\beta_{k - 1}$ is a unit in `R`. -/
theorem isUnit_maneCompanion_iff {k : ℕ} {R : Type*} [CommRing R] (hk : 0 < k) (β : Fin k → R) :
    IsUnit (maneCompanion β) ↔ IsUnit (β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_maneCompanion hk β,
    (IsUnit.pow (k + 1) isUnit_neg_one).mul_left_iff]

end DefinitionAndCharpoly

/-! ### 2. Power iteration, eigenvectors, and column-basis correspondence -/

section PowerIteration

private lemma maneCompanion_mulVec_apply {k : ℕ} {R : Type*} [Semiring R]
    (β : Fin k → R) (v : Fin k → R) (i : Fin k) :
    (maneCompanion β *ᵥ v) i =
      if i.1 = 0 then ∑ j : Fin k, β j * v j
      else v ⟨i.1 - 1, by have := i.isLt; omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  by_cases hi0 : i.1 = 0
  · rw [ite_eq_left hi0]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [maneCompanion_apply, ite_eq_left hi0]
  · rw [ite_eq_right hi0, Finset.sum_eq_single ⟨i.1 - 1, by have := i.isLt; omega⟩]
    · rw [maneCompanion_apply, ite_eq_right hi0, ite_eq_left (by dsimp only; omega), one_mul]
    · intro j _ hjne; rw [maneCompanion_apply, ite_eq_right hi0,
        ite_eq_right (fun h ↦ hjne (Fin.ext (by dsimp only; omega))), zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- For `0 < k` and any root `r : R` of `(maneCompanion β).charpoly`, the power vector
`fun i : Fin k ↦ r ^ (k - 1 - i.1)` is an eigenvector of `maneCompanion β` with eigenvalue `r`. -/
theorem maneCompanion_mulVec_eigenvector {k : ℕ} {R : Type*} [CommRing R]
    (hk : 0 < k) (β : Fin k → R) {r : R} (hr : (maneCompanion β).charpoly.IsRoot r) :
    maneCompanion β *ᵥ (fun i : Fin k ↦ r ^ (k - 1 - i.1)) =
      r • (fun i : Fin k ↦ r ^ (k - 1 - i.1)) := by
  rw [charpoly_maneCompanion, Polynomial.IsRoot.def, charPoly_genRecurrence, eval_sub,
    eval_pow, eval_X, Polynomial.eval_finsetSum] at hr
  have hsum : ∑ j : Fin k, β j * r ^ (k - 1 - j.1) = r ^ k := by
    have h0 : r ^ k - ∑ j : Fin k, β j * r ^ (k - 1 - j.1) = 0 := by
      simpa [eval_mul, eval_C, eval_pow, eval_X] using hr
    exact (sub_eq_zero.mp h0).symm
  ext i
  rw [maneCompanion_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  have hi := i.isLt
  by_cases hi0 : i.1 = 0
  · rw [ite_eq_left hi0, hsum, hi0, Nat.sub_zero, ← pow_succ']
    congr 1; omega
  · have hexp : k - 1 - (⟨i.1 - 1, by omega⟩ : Fin k).1 = k - 1 - i.1 + 1 := by
      dsimp only
      omega
    rw [ite_eq_right hi0, hexp, pow_succ']

/-- For `0 < k` over a nontrivial commutative ring `R`, the companion eigenvector
`fun i : Fin k ↦ r ^ (k - 1 - i.1)` is nonzero (its last entry equals `1`). -/
theorem maneCompanion_eigenvector_ne_zero {k : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (hk : 0 < k) (r : R) :
    (fun i : Fin k ↦ r ^ (k - 1 - i.1)) ≠ 0 := by
  intro h
  have hlast := congrFun h ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  simp at hlast

/-- Every root `r : K` of `(maneCompanion β).charpoly` over a field `K` is an eigenvalue of the
associated linear endomorphism `Matrix.toLin' (maneCompanion β)` (`\label{sec:compmtx}` of
`arXiv:2410.07922v1`). -/
theorem hasEigenvalue_toLin'_maneCompanion_of_isRoot {k : ℕ} {K : Type*} [Field K]
    (hk : 0 < k) (β : Fin k → K) {r : K} (hr : (maneCompanion β).charpoly.IsRoot r) :
    Module.End.HasEigenvalue (Matrix.toLin' (maneCompanion β)) r := by
  rw [Module.End.hasEigenvalue_iff]
  intro hbot
  apply maneCompanion_eigenvector_ne_zero hk r
  rw [← Submodule.mem_bot K, ← hbot, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  exact maneCompanion_mulVec_eigenvector hk β hr

/-- In the $k$-generalized Fibonacci specialization $\beta_1 = \dots = \beta_k = 1$, every root
`fibRoot k j` ($j : \mathrm{Fin}\,k$, $2 \le k$) is an eigenvalue of the companion matrix
endomorphism `Matrix.toLin' (maneCompanion (fun _ : Fin k ↦ (1 : ℂ)))`
(`arXiv:2410.07922v1`, lines 756--759). -/
theorem hasEigenvalue_toLin'_maneCompanion_fibRoot {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    Module.End.HasEigenvalue
      (Matrix.toLin' (maneCompanion (fun _ : Fin k ↦ (1 : ℂ)))) (fibRoot k j) := by
  refine hasEigenvalue_toLin'_maneCompanion_of_isRoot (by omega) _ ?_
  rw [charpoly_maneCompanion, genRecurrence_one_eq_fibRecurrence]
  exact isRoot_fibRoot_auxPoly hk j

/-- Power iteration of `maneCompanion β` on any solution `f` of `genRecurrence β`
(eq. (8.4), line 772 of `arXiv:2410.07922v1`): multiplying `maneCompanion β ^ n` on the right
by `(f (k - 1), ..., f 0)` advances the index window by `n`. -/
theorem maneCompanion_pow_mulVec_solution {k : ℕ} {R : Type*} [CommSemiring R]
    (β : Fin k → R) (n : ℕ) {f : ℕ → R} (hf : (genRecurrence β).IsSolution f) :
    (maneCompanion β ^ n) *ᵥ (fun i : Fin k ↦ f (k - 1 - i.1)) =
      fun i : Fin k ↦ f (n + k - 1 - i.1) := by
  induction n with
  | zero => rw [pow_zero, Matrix.one_mulVec]; ext i; simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]; ext i; rw [maneCompanion_mulVec_apply]
    have hi := i.isLt
    by_cases hi0 : i.1 = 0
    · rw [ite_eq_left hi0, show n + 1 + k - 1 - i.1 = n + k by omega]
      exact ((isSolution_genRecurrence_iff β f).mp hf n).symm
    · rw [ite_eq_right hi0]; dsimp only
      rw [show n + k - 1 - (i.1 - 1) = n + 1 + k - 1 - i.1 by omega]

/-- Column-basis correspondence (`\label{sec:compmtx}`, line 781 of `arXiv:2410.07922v1`, with
corrected index `n + k - 1 - i.1`): the `(i, j)` entry of `maneCompanion β ^ n` equals
`basisGenSeq β ⟨k - 1 - j.1, _⟩ (n + k - 1 - i.1)`. -/
theorem maneCompanion_pow_entry_eq_basisGenSeq {k : ℕ} {R : Type*} [CommSemiring R]
    (β : Fin k → R) (n : ℕ) (i j : Fin k) :
    (maneCompanion β ^ n) i j =
      basisGenSeq β ⟨k - 1 - j.1, by have := j.isLt; omega⟩ (n + k - 1 - i.1) := by
  let col : Fin k := ⟨k - 1 - j.1, by have := j.isLt; omega⟩
  have hsol := maneCompanion_pow_mulVec_solution β n (basisGenSeq_isSolution β col)
  have hvec : (fun r : Fin k ↦ basisGenSeq β col (k - 1 - r.1)) = Pi.single j (1 : R) := by
    ext r; have hr := r.isLt
    have hinit := basisGenSeq_init β col ⟨k - 1 - r.1, by omega⟩
    dsimp only at hinit ⊢; rw [hinit]
    by_cases hrj : r = j
    · subst hrj; rw [Pi.single_eq_same, ite_eq_left (Fin.ext rfl)]
    · rw [Pi.single_eq_of_ne hrj, ite_eq_right]
      intro hfin; have hv := congrArg Fin.val hfin; dsimp only [col] at hv
      have := j.isLt; exact hrj (Fin.ext (by omega))
  have hpt := congrFun hsol i
  rwa [hvec, Matrix.mulVec_single_one] at hpt

private lemma basisGenSeq_last_eq_zero_of_lt {k : ℕ} {R : Type*} [CommSemiring R]
    (hk : 0 < k) (β : Fin k → R) {m : ℕ} (hm : m < k - 1) :
    basisGenSeq β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ m = 0 := by
  have hne : (⟨m, by omega⟩ : Fin k) ≠ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only at hv; omega
  simpa [hne] using basisGenSeq_init β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ⟨m, by omega⟩

/-- Entries in column `0` of `maneCompanion β ^ n` vanish when `n < i.1` and shift to the
`(0, 0)` entry of `maneCompanion β ^ (n - i.1)` when `i.1 ≤ n`. -/
theorem maneCompanion_pow_entry_col_zero {k : ℕ} {R : Type*} [CommSemiring R]
    (β : Fin k → R) (n : ℕ) (i : Fin k) :
    (maneCompanion β ^ n) i ⟨0, i.pos⟩ =
      if i.1 ≤ n then (maneCompanion β ^ (n - i.1)) ⟨0, i.pos⟩ ⟨0, i.pos⟩ else 0 := by
  have hi := i.isLt
  rw [maneCompanion_pow_entry_eq_basisGenSeq]; dsimp only [Nat.sub_zero]
  split_ifs with hin
  · rw [maneCompanion_pow_entry_eq_basisGenSeq]; dsimp only [Nat.sub_zero]
    rw [show n + k - 1 - i.1 = n - i.1 + k - 1 by omega]
  · exact basisGenSeq_last_eq_zero_of_lt i.pos β (by omega)

end PowerIteration

/-! ### 3. Proposition 8.1: column-zero expansion of companion matrix powers -/

section Proposition81

/-- Exact column-zero expansion for every entry of `maneCompanion β ^ n` when `1 ≤ n`:
the indicator `if n + j.1 = i.1 then 1 else 0` accounts for the diagonal boundary case
`n = i - j` omitted in `\label{eq:cijn_ident}`. -/
theorem maneCompanion_pow_entry_eq_sum_col_zero_add {k : ℕ} {R : Type*} [CommSemiring R]
    (β : Fin k → R) {n : ℕ} (hn : 1 ≤ n) (i j : Fin k) :
    (maneCompanion β ^ n) i j =
      (if n + j.1 = i.1 then (1 : R) else 0) +
        ∑ s : Fin (min (k - 1 - j.1) (n - 1) + 1),
          β ⟨j.1 + s.1, by have := s.isLt; have := j.isLt; omega⟩ *
            (maneCompanion β ^ (n - s.1 - 1)) i ⟨0, i.pos⟩ := by
  have hi := i.isLt; have hj := j.isLt
  by_cases hle : n + j.1 ≤ i.1
  · have hsum :
        ∑ s : Fin (min (k - 1 - j.1) (n - 1) + 1),
          β ⟨j.1 + s.1, by have := s.isLt; omega⟩ *
            (maneCompanion β ^ (n - s.1 - 1)) i ⟨0, i.pos⟩ = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by
        rw [maneCompanion_pow_entry_col_zero, ite_eq_right (by omega), mul_zero]
    rw [hsum, add_zero, maneCompanion_pow_entry_eq_basisGenSeq]
    have hinit := basisGenSeq_init β ⟨k - 1 - j.1, by omega⟩ ⟨n + k - 1 - i.1, by omega⟩
    dsimp only at hinit; rw [hinit]; congr 1
    exact propext ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega,
      fun h ↦ Fin.ext (by dsimp only; omega)⟩
  · have hij : i.1 < n + j.1 := Nat.lt_of_not_le hle
    rw [ite_eq_right (by omega), zero_add, maneCompanion_pow_entry_eq_basisGenSeq,
      basisGenSeq_eq_sum_last β ⟨k - 1 - j.1, by omega⟩ (by dsimp only; omega)]
    let m₀ : ℕ := min (k - 1 - j.1) (n - 1) + 1
    let f : Fin (k - 1 - j.1 + 1) → R := fun s ↦
      β ⟨k - 1 - (k - 1 - j.1) + s.1, by have := s.isLt; omega⟩ *
        basisGenSeq β ⟨k - 1, Nat.sub_lt i.pos Nat.zero_lt_one⟩ (n + k - 1 - i.1 - s.1 - 1)
    have hfilter : ∑ s : Fin (k - 1 - j.1 + 1), f s =
        ∑ s ∈ Finset.univ.filter (fun s : Fin (k - 1 - j.1 + 1) ↦ s.1 < m₀), f s := by
      rw [← Finset.sum_subset
        (Finset.filter_subset (fun s : Fin (k - 1 - j.1 + 1) ↦ s.1 < m₀) Finset.univ)]
      intro s _ hs_not
      have hs_ge : m₀ ≤ s.1 := Nat.le_of_not_lt fun h ↦
        hs_not (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)
      have := s.isLt; dsimp only [m₀] at hs_ge; dsimp only [f]
      rw [basisGenSeq_last_eq_zero_of_lt i.pos β (by omega), mul_zero]
    rw [hfilter, eq_comm]
    refine Finset.sum_nbij' (fun s ↦ ⟨s.1, by have := s.isLt; dsimp only [m₀] at *; omega⟩)
      (fun s ↦ ⟨min s.1 (m₀ - 1), by dsimp only [m₀]; omega⟩)
      (fun s _ ↦ mem_filter.mpr ⟨mem_univ _, s.isLt⟩) (fun _ _ ↦ mem_univ _)
      (fun s _ ↦ Fin.ext (Nat.min_eq_left (Nat.lt_succ_iff.mp s.isLt)))
      (fun s hs ↦ Fin.ext (Nat.min_eq_left (Nat.lt_succ_iff.mp (mem_filter.mp hs).2)))
      fun s _ ↦ ?_
    have hs := s.isLt
    rw [maneCompanion_pow_entry_eq_basisGenSeq]; dsimp only [f, Nat.sub_zero]
    rw [show (⟨j.1 + s.1, by omega⟩ : Fin k) = ⟨k - 1 - (k - 1 - j.1) + s.1, by omega⟩ from
        Fin.ext (by dsimp only; omega),
      show n - s.1 - 1 + k - 1 - i.1 = n + k - 1 - i.1 - s.1 - 1 by omega]

/-- **Proposition 8.1** (`\label{thm:ident_cmpmtx}`, `\label{eq:cijn_ident}` of
`arXiv:2410.07922v1`): for `1 ≤ n` and `i.1 < n + j.1` (corresponding to $n > i - j$ in
1-based indexing, including $j = 2, \dots, k$), `(maneCompanion β ^ n) i j` expands as a
linear combination of column-`0` entries of lower powers. -/
theorem maneCompanion_pow_entry_ident {k : ℕ} {R : Type*} [CommSemiring R]
    (β : Fin k → R) {n : ℕ} (hn : 1 ≤ n) {i j : Fin k} (hij : i.1 < n + j.1) :
    (maneCompanion β ^ n) i j =
      ∑ s : Fin (min (k - 1 - j.1) (n - 1) + 1),
        β ⟨j.1 + s.1, by have := s.isLt; have := j.isLt; omega⟩ *
          (maneCompanion β ^ (n - s.1 - 1)) i ⟨0, i.pos⟩ := by
  rw [maneCompanion_pow_entry_eq_sum_col_zero_add β hn i j, ite_eq_right (by omega), zero_add]

end Proposition81

/-! ### 4. Chen--Louck multinomial entry formula -/

section ChenLouckFormula

/-- Finite set of $k$-tuples $a : \mathrm{Fin}\,k \to \mathbb{N}$ satisfying
$\sum_{r=0}^{k-1} (r + 1) a_r = w$ (`\label{eq:cijn}` of `arXiv:2410.07922v1`),
bridged to `MvPolynomial.weightedTuples`. -/
public abbrev weightedTuples (k w : ℕ) : Finset (Fin k → ℕ) :=
  MvPolynomial.weightedTuples k w

/-- Definitional unfolding of `weightedTuples`. -/
theorem weightedTuples_def (k w : ℕ) :
    weightedTuples k w =
      (Fintype.piFinset fun _ ↦ Finset.range (w + 1)).filter
        (fun a ↦ ∑ r : Fin k, (r.1 + 1) * a r = w) :=
  rfl

/-- Membership characterization of `weightedTuples k w`. -/
theorem mem_weightedTuples {k w : ℕ} {a : Fin k → ℕ} :
    a ∈ weightedTuples k w ↔ ∑ r : Fin k, (r.1 + 1) * a r = w :=
  MvPolynomial.mem_weightedTuples

private lemma weightedTuples_zero (k : ℕ) : weightedTuples k 0 = {0} :=
  MvPolynomial.weightedTuples_zero k

private lemma sum_pos_of_mem_weightedTuples_pos {k w : ℕ} (hw : 0 < w)
    {a : Fin k → ℕ} (ha : a ∈ weightedTuples k w) : 0 < ∑ r : Fin k, a r := by
  rw [mem_weightedTuples] at ha; by_contra h0
  have hzero : ∀ r : Fin k, a r = 0 := fun r ↦ by
    have := Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r); omega
  have : ∑ r : Fin k, (r.1 + 1) * a r = 0 := Finset.sum_eq_zero fun r _ ↦ by rw [hzero r, mul_zero]
  omega

private lemma sum_tail_eq_zero_of_mem_weightedTuples_le {k w : ℕ} {j : Fin k} (hw : w ≤ j.1)
    {a : Fin k → ℕ} (ha : a ∈ weightedTuples k w) : ∑ r ∈ Finset.Ici j, a r = 0 := by
  rw [mem_weightedTuples] at ha
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hjr := Fin.le_def.mp (Finset.mem_Ici.mp hr)
  have hle := Finset.single_le_sum (f := fun t : Fin k ↦ (t.1 + 1) * a t)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
  by_contra hne
  have := Nat.le_mul_of_pos_right (r.1 + 1) (Nat.pos_of_ne_zero hne); omega

/-- Integer Chen--Louck multinomial weight
$\frac{\sum_{r \ge j} a_r}{\sum_r a_r} \binom{\sum_r a_r}{a_0, \dots, a_{k-1}}$
(`1` when $\sum_r a_r = 0$, matching `\label{eq:cijn}` of `arXiv:2410.07922v1`). -/
@[expose]
def chenLouckWeight {k : ℕ} (a : Fin k → ℕ) (j : Fin k) : ℕ :=
  let sumAll := ∑ r : Fin k, a r
  let sumTail := ∑ r ∈ Finset.Ici j, a r
  if sumAll = 0 then 1 else sumTail * (sumAll - 1)! / ∏ r : Fin k, (a r)!

/-- Definitional unfolding of `chenLouckWeight`. -/
theorem chenLouckWeight_def {k : ℕ} (a : Fin k → ℕ) (j : Fin k) :
    chenLouckWeight a j =
      let sumAll := ∑ r : Fin k, a r
      let sumTail := ∑ r ∈ Finset.Ici j, a r
      if sumAll = 0 then 1 else sumTail * (sumAll - 1)! / ∏ r : Fin k, (a r)! :=
  rfl

/-- At the zero tuple `0 : Fin k → ℕ`, `chenLouckWeight 0 j = 1`. -/
@[simp]
theorem chenLouckWeight_zero {k : ℕ} (j : Fin k) : chenLouckWeight (0 : Fin k → ℕ) j = 1 := by
  simp [chenLouckWeight_def]

/-- In column `0`, `chenLouckWeight a ⟨0, hk⟩` reduces to `Nat.multinomial Finset.univ a`. -/
theorem chenLouckWeight_col_zero {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) :
    chenLouckWeight a ⟨0, hk⟩ = Nat.multinomial Finset.univ a := by
  rw [chenLouckWeight_def]
  have hIci : Finset.Ici (⟨0, hk⟩ : Fin k) = Finset.univ := by
    ext r; simp only [Finset.mem_Ici, Finset.mem_univ, iff_true]
    exact Fin.mk_le_mk.mpr (Nat.zero_le r.1)
  rw [hIci]; dsimp only
  split_ifs with h0
  · rw [Nat.multinomial, h0, Nat.factorial_zero]
    have ha0 : ∀ r : Fin k, a r = 0 := fun r ↦ by
      have := Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r); omega
    rw [Finset.prod_eq_one fun r _ ↦ by rw [ha0 r, Nat.factorial_zero], Nat.div_one]
  · rw [Nat.multinomial, Nat.mul_factorial_pred h0]

private lemma sum_fun_update {k : ℕ} (g : Fin k → ℕ → ℕ) (a : Fin k → ℕ) (s : Fin k) (c : ℕ) :
    ∑ r : Fin k, g r (Function.update a s c r) + g s (a s) =
      ∑ r : Fin k, g r (a r) + g s c := by
  have h1 := Finset.add_sum_erase Finset.univ (fun r ↦ g r (a r)) (Finset.mem_univ s)
  have h2 := Finset.add_sum_erase Finset.univ (fun r ↦ g r (Function.update a s c r))
    (Finset.mem_univ s)
  have hrest : ∑ r ∈ Finset.univ.erase s, g r (Function.update a s c r) =
      ∑ r ∈ Finset.univ.erase s, g r (a r) :=
    Finset.sum_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  rw [Function.update_self, hrest] at h2; omega

private lemma prod_factorial_update {k : ℕ} (a : Fin k → ℕ) {s : Fin k} (hs : 0 < a s) :
    ∏ r : Fin k, (a r)! = a s * ∏ r : Fin k, (Function.update a s (a s - 1) r)! := by
  rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ (a r)!) (Finset.mem_univ s),
    ← Finset.mul_prod_erase Finset.univ (fun r ↦ (Function.update a s (a s - 1) r)!)
      (Finset.mem_univ s),
    Function.update_self, ← mul_assoc, ← Nat.mul_factorial_pred hs.ne']
  congr 1
  exact Finset.prod_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]

private lemma prod_factorial_mul_sum_multinomial_update {k : ℕ} (a : Fin k → ℕ) (j : Fin k) :
    (∏ r : Fin k, (a r)!) * ∑ s ∈ (Finset.Ici j).filter (fun s ↦ 0 < a s),
        Nat.multinomial Finset.univ (Function.update a s (a s - 1)) =
      (∑ r ∈ Finset.Ici j, a r) * (∑ r : Fin k, a r - 1)! := by
  rw [Finset.mul_sum]
  have hterm : ∑ s ∈ (Finset.Ici j).filter (fun s ↦ 0 < a s), (∏ r : Fin k, (a r)!) *
        Nat.multinomial Finset.univ (Function.update a s (a s - 1)) =
      ∑ s ∈ (Finset.Ici j).filter (fun s ↦ 0 < a s), a s * (∑ r : Fin k, a r - 1)! := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have has : 0 < a s := (Finset.mem_filter.mp hs).2
    have hsum := sum_fun_update (fun _ n ↦ n) a s (a s - 1)
    rw [prod_factorial_update a has, mul_assoc, Nat.multinomial_spec,
      show ∑ r, Function.update a s (a s - 1) r = ∑ r, a r - 1 by omega]
  rw [hterm, ← Finset.sum_mul, Finset.sum_filter]
  exact congrArg (· * (∑ r : Fin k, a r - 1)!)
    (Finset.sum_congr rfl fun s _ ↦ by split_ifs with h0 <;> [rfl; omega])

private lemma chenLouckWeight_eq_sum_multinomial_update {k : ℕ} (a : Fin k → ℕ) (j : Fin k)
    (ha : 0 < ∑ r : Fin k, a r) :
    chenLouckWeight a j = ∑ s ∈ (Finset.Ici j).filter (fun s ↦ 0 < a s),
      Nat.multinomial Finset.univ (Function.update a s (a s - 1)) := by
  rw [chenLouckWeight_def, ite_eq_right ha.ne']
  exact Nat.div_eq_of_eq_mul_right (Finset.prod_pos fun r _ ↦ Nat.factorial_pos (a r))
    (prod_factorial_mul_sum_multinomial_update a j).symm

/-- Fundamental integer identity relating `chenLouckWeight a j` to `Nat.multinomial`. -/
theorem chenLouckWeight_mul_sum {k : ℕ} (a : Fin k → ℕ) (j : Fin k) :
    chenLouckWeight a j * (∑ r : Fin k, a r) =
      (∑ r ∈ Finset.Ici j, a r) * Nat.multinomial Finset.univ a := by
  by_cases ha : ∑ r : Fin k, a r = 0
  · have hzero : ∀ r : Fin k, a r = 0 := fun r ↦ by
      have := Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r); omega
    rw [ha, mul_zero, Finset.sum_eq_zero fun r _ ↦ hzero r, zero_mul]
  · have ha_pos : 0 < ∑ r : Fin k, a r := Nat.pos_of_ne_zero ha
    apply Nat.mul_right_cancel (Finset.prod_pos fun r _ ↦ Nat.factorial_pos (a r))
    calc
      chenLouckWeight a j * (∑ r : Fin k, a r) * ∏ r : Fin k, (a r)!
          = (∏ r : Fin k, (a r)!) * chenLouckWeight a j * (∑ r : Fin k, a r) := by ring
      _ = (∑ r ∈ Finset.Ici j, a r) * (∑ r : Fin k, a r - 1)! * (∑ r : Fin k, a r) := by
            rw [chenLouckWeight_eq_sum_multinomial_update a j ha_pos,
              prod_factorial_mul_sum_multinomial_update a j]
      _ = (∑ r ∈ Finset.Ici j, a r) * (∑ r : Fin k, a r)! := by
            rw [mul_assoc, mul_comm (∑ r : Fin k, a r - 1)! _, Nat.mul_factorial_pred ha]
      _ = (∑ r ∈ Finset.Ici j, a r) * Nat.multinomial Finset.univ a * ∏ r : Fin k, (a r)! := by
            rw [← Nat.multinomial_spec Finset.univ a]; ring

/-- Over a characteristic-zero field `K`, for any tuple `a : Fin k → ℕ` with `0 < ∑ r, a r`,
`(chenLouckWeight a j : K)` equals the Chen--Louck ratio
$(\sum_{r \ge j} a_r / \sum_r a_r) \binom{\sum_r a_r}{a_0, \dots, a_{k-1}}$. -/
theorem chenLouckWeight_cast_eq {k : ℕ} {K : Type*} [Field K] [CharZero K]
    (a : Fin k → ℕ) (j : Fin k) (ha : 0 < ∑ r : Fin k, a r) :
    (chenLouckWeight a j : K) =
      (∑ r ∈ Finset.Ici j, (a r : K)) / (∑ r : Fin k, (a r : K)) *
        (Nat.multinomial Finset.univ a : K) := by
  have hsum_ne : (∑ r : Fin k, (a r : K)) ≠ 0 := by
    rw [← Nat.cast_sum]; exact Nat.cast_ne_zero.mpr ha.ne'
  have hnat : ((chenLouckWeight a j * ∑ r : Fin k, a r : ℕ) : K) =
      (((∑ r ∈ Finset.Ici j, a r) * Nat.multinomial Finset.univ a : ℕ) : K) := by
    exact_mod_cast chenLouckWeight_mul_sum a j
  push_cast at hnat
  rw [div_mul_eq_mul_div, eq_div_iff hsum_ne]
  exact hnat

private lemma sum_weightedTuples_chenLouckWeight_step {k w : ℕ} {R : Type*} [CommSemiring R]
    (β : Fin k → R) (j : Fin k) (hw : 1 ≤ w) :
    ∑ a ∈ weightedTuples k w,
        (chenLouckWeight a j : R) * ∏ r : Fin k, β r ^ a r =
      ∑ s ∈ (Finset.Ici j).filter (fun s : Fin k ↦ s.1 + 1 ≤ w),
        β s * ∑ b ∈ weightedTuples k (w - (s.1 + 1)),
          (Nat.multinomial Finset.univ b : R) * ∏ r : Fin k, β r ^ b r := by
  have hL : ∑ a ∈ weightedTuples k w, (chenLouckWeight a j : R) * ∏ r : Fin k, β r ^ a r =
      ∑ a ∈ weightedTuples k w, ∑ s ∈ (Finset.Ici j).filter (fun s ↦ 0 < a s),
        (Nat.multinomial Finset.univ (Function.update a s (a s - 1)) : R) *
          ∏ r : Fin k, β r ^ a r :=
    Finset.sum_congr rfl fun a ha ↦ by
      rw [chenLouckWeight_eq_sum_multinomial_update a j (sum_pos_of_mem_weightedTuples_pos hw ha),
        Nat.cast_sum, Finset.sum_mul]
  rw [hL]; simp_rw [Finset.mul_sum]; rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2, Function.update p.1 p.2 (p.1 p.2 - 1)⟩)
    (fun q ↦ ⟨Function.update q.2 q.1 (q.2 q.1 + 1), q.1⟩)
    (fun ⟨a, s⟩ hp ↦ ?_) (fun ⟨s, b⟩ hq ↦ ?_) (fun ⟨a, s⟩ hp ↦ ?_)
    (fun ⟨s, b⟩ _ ↦ ?_) (fun ⟨a, s⟩ hp ↦ ?_)
  · simp only [Finset.mem_sigma, mem_weightedTuples, Finset.mem_filter, Finset.mem_Ici] at hp ⊢
    have := Finset.single_le_sum (f := fun r : Fin k ↦ (r.1 + 1) * a r)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
    have := Nat.le_mul_of_pos_right (s.1 + 1) hp.2.2
    have := sum_fun_update (fun r n ↦ (r.1 + 1) * n) a s (a s - 1)
    have : (s.1 + 1) * (a s - 1) + (s.1 + 1) = (s.1 + 1) * a s := by
      rw [Nat.mul_sub_left_distrib, mul_one]; omega
    exact ⟨⟨hp.2.1, by omega⟩, by omega⟩
  · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ici, mem_weightedTuples] at hq ⊢
    have := sum_fun_update (fun r n ↦ (r.1 + 1) * n) b s (b s + 1)
    rw [mul_add, mul_one] at this
    exact ⟨by omega, hq.1.1, by rw [Function.update_self]; exact Nat.succ_pos (b s)⟩
  · simp only [Finset.mem_sigma, Finset.mem_filter] at hp
    refine Sigma.ext (funext fun r ↦ ?_) (heq_of_eq rfl)
    by_cases hrs : r = s
    · subst hrs; simp only [Function.update_self]; omega
    · simp [Function.update_of_ne hrs]
  · refine Sigma.ext rfl (heq_of_eq (funext fun r ↦ ?_))
    by_cases hrs : r = s <;> simp [hrs]
  · simp only [Finset.mem_sigma, Finset.mem_filter] at hp
    dsimp only; rw [mul_left_comm]; congr 1
    rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ β r ^ a r) (Finset.mem_univ s),
      ← Finset.mul_prod_erase Finset.univ (fun r ↦ β r ^ Function.update a s (a s - 1) r)
        (Finset.mem_univ s),
      Function.update_self, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.2.2]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun r hr ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)])

private lemma sum_col_zero_eq_sum_Ici {k : ℕ} {R : Type*} [CommSemiring R]
    (β : Fin k → R) {n : ℕ} (hn : 1 ≤ n) (i j : Fin k) :
    ∑ s : Fin (min (k - 1 - j.1) (n - 1) + 1),
        β ⟨j.1 + s.1, by have := s.isLt; have := j.isLt; omega⟩ *
          (maneCompanion β ^ (n - s.1 - 1)) i ⟨0, i.pos⟩ =
      ∑ r ∈ (Finset.Ici j).filter (fun r : Fin k ↦ r.1 + 1 ≤ n + j.1 - i.1),
        β r * (maneCompanion β ^ (n + j.1 - i.1 - (r.1 + 1))) ⟨0, i.pos⟩ ⟨0, i.pos⟩ := by
  have hj := j.isLt; let m₀ : ℕ := min (k - 1 - j.1) (n - 1) + 1
  have hcol : ∑ s : Fin m₀, β ⟨j.1 + s.1, by have := s.isLt; dsimp only [m₀] at *; omega⟩ *
        (maneCompanion β ^ (n - s.1 - 1)) i ⟨0, i.pos⟩ =
      ∑ s ∈ Finset.univ.filter (fun s : Fin m₀ ↦ i.1 ≤ n - s.1 - 1),
        β ⟨j.1 + s.1, by have := s.isLt; dsimp only [m₀] at *; omega⟩ *
          (maneCompanion β ^ (n - s.1 - 1 - i.1)) ⟨0, i.pos⟩ ⟨0, i.pos⟩ := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun s : Fin m₀ ↦ i.1 ≤ n - s.1 - 1) univ)]
    · exact Finset.sum_congr rfl fun s hs ↦ by
        rw [maneCompanion_pow_entry_col_zero, ite_eq_left (Finset.mem_filter.mp hs).2]
    · intro s _ hs_not
      have hnot : ¬ i.1 ≤ n - s.1 - 1 := fun h ↦ hs_not (mem_filter.mpr ⟨mem_univ s, h⟩)
      rw [maneCompanion_pow_entry_col_zero, ite_eq_right hnot, mul_zero]
  rw [hcol]
  refine Finset.sum_nbij' (fun s ↦ ⟨j.1 + s.1, by have := s.isLt; dsimp only [m₀] at *; omega⟩)
    (fun r ↦ ⟨min (r.1 - j.1) (m₀ - 1), by dsimp only [m₀]; omega⟩)
    (fun s hs ↦ mem_filter.mpr ⟨mem_Ici.mpr (Fin.mk_le_mk.mpr (by omega)),
      by have := (mem_filter.mp hs).2; have := s.isLt; dsimp only [m₀] at *; omega⟩)
    (fun r hr ↦ by
      have := Fin.le_def.mp (mem_Ici.mp (mem_filter.mp hr).1)
      have := (mem_filter.mp hr).2; have := r.isLt
      have hmin : min (r.1 - j.1) (m₀ - 1) = r.1 - j.1 :=
        Nat.min_eq_left (by dsimp only [m₀] at *; omega)
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩; dsimp only; rw [hmin]; omega)
    (fun s _ ↦ by have := s.isLt; ext; dsimp only [m₀] at *; omega)
    (fun r hr ↦ by
      have := Fin.le_def.mp (mem_Ici.mp (mem_filter.mp hr).1)
      have := (mem_filter.mp hr).2; have := r.isLt; ext; dsimp only [m₀] at *; omega)
    (fun s hs ↦ by
      have := (mem_filter.mp hs).2; have := s.isLt; dsimp only [m₀] at *
      rw [show n - s.1 - 1 - i.1 = n + j.1 - i.1 - (j.1 + s.1 + 1) by omega])

/-- Multinomial formula for the `(0, 0)` entry of `maneCompanion β ^ n`
(`\label{eq:cijn}` at $i = j = 1$ of `arXiv:2410.07922v1`). -/
theorem maneCompanion_pow_zero_zero_eq_multinomial {k : ℕ} {R : Type*} [CommSemiring R]
    (hk : 0 < k) (β : Fin k → R) (n : ℕ) :
    (maneCompanion β ^ n) ⟨0, hk⟩ ⟨0, hk⟩ =
      ∑ a ∈ weightedTuples k n, (Nat.multinomial Finset.univ a : R) * ∏ r : Fin k, β r ^ a r := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · have hm0 : Nat.multinomial Finset.univ (0 : Fin k → ℕ) = 1 := by
        simpa [chenLouckWeight_zero] using (chenLouckWeight_col_zero hk (0 : Fin k → ℕ)).symm
      rw [pow_zero, Matrix.one_apply_eq, weightedTuples_zero, Finset.sum_singleton, hm0]; simp
    · have hn1 : 1 ≤ m + 1 := Nat.succ_pos m
      let j0 : Fin k := ⟨0, hk⟩
      rw [maneCompanion_pow_entry_ident β hn1 (show j0.1 < m + 1 + j0.1 by dsimp [j0]; omega),
        sum_col_zero_eq_sum_Ici β hn1 j0 j0]
      have hcol0 : ∑ a ∈ weightedTuples k (m + 1), (chenLouckWeight a j0 : R) * ∏ r, β r ^ a r =
          ∑ a ∈ weightedTuples k (m + 1), (Nat.multinomial univ a : R) * ∏ r, β r ^ a r :=
        Finset.sum_congr rfl fun a _ ↦ by rw [chenLouckWeight_col_zero hk a]
      rw [← hcol0, sum_weightedTuples_chenLouckWeight_step β j0 hn1]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_le : r.1 + 1 ≤ m + 1 := (Finset.mem_filter.mp hr).2
      rw [show j0.1 = 0 from rfl, add_zero, Nat.sub_zero, ih (m + 1 - (r.1 + 1)) (by omega)]

/-- General Chen--Louck entry formula for `maneCompanion β ^ n` over any commutative semiring `R`
(`\label{eq:cijn}`, eq. (8.3) of `arXiv:2410.07922v1`): entries below the `n`-shifted diagonal
vanish (`n + j.1 < i.1`), entries on it equal `1` (`n + j.1 = i.1`), and entries above it equal
the weighted multinomial sum with `chenLouckWeight`. -/
theorem maneCompanion_pow_entry_eq_chenLouck {k : ℕ} {R : Type*} [CommSemiring R]
    (β : Fin k → R) (n : ℕ) (i j : Fin k) :
    (maneCompanion β ^ n) i j =
      if n + j.1 < i.1 then 0
      else if n + j.1 = i.1 then 1
      else ∑ a ∈ weightedTuples k (n + j.1 - i.1),
        (chenLouckWeight a j : R) * ∏ r : Fin k, β r ^ a r := by
  have hi := i.isLt; have hj := j.isLt
  split_ifs with hlt heq
  · rcases Nat.eq_zero_or_pos n with rfl | hn1
    · rw [pow_zero, Matrix.one_apply_ne (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega))).symm]
    · rw [maneCompanion_pow_entry_eq_sum_col_zero_add β hn1 i j, ite_eq_right (by omega),
        zero_add, Finset.sum_eq_zero fun s _ ↦ by
          rw [maneCompanion_pow_entry_col_zero, ite_eq_right (by omega), mul_zero]]
  · rcases Nat.eq_zero_or_pos n with rfl | hn1
    · rw [pow_zero, show i = j from Fin.ext (by omega), Matrix.one_apply_eq]
    · rw [maneCompanion_pow_entry_eq_sum_col_zero_add β hn1 i j, ite_eq_left heq,
        Finset.sum_eq_zero fun s _ ↦ by
          rw [maneCompanion_pow_entry_col_zero, ite_eq_right (by omega), mul_zero], add_zero]
  · have hij : i.1 < n + j.1 := by omega
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · rw [pow_zero, Matrix.one_apply_ne (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega))), eq_comm]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      simp only [Nat.zero_add] at ha
      rw [chenLouckWeight_def, ite_eq_right (sum_pos_of_mem_weightedTuples_pos (by omega) ha).ne',
        sum_tail_eq_zero_of_mem_weightedTuples_le (Nat.sub_le j.1 i.1) ha, zero_mul, Nat.zero_div,
        Nat.cast_zero, zero_mul]
    · rw [maneCompanion_pow_entry_ident β hn1 hij, sum_col_zero_eq_sum_Ici β hn1 i j,
        sum_weightedTuples_chenLouckWeight_step β j (by omega)]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [maneCompanion_pow_zero_zero_eq_multinomial i.pos]

/-- Chen--Louck multinomial entry formula (`\label{eq:cijn}`, eq. (8.3) of `arXiv:2410.07922v1`)
over any characteristic-zero field `K` when `i.1 < n + j.1`. -/
theorem maneCompanion_pow_entry_eq_chenLouck_field {k : ℕ} {K : Type*} [Field K] [CharZero K]
    (β : Fin k → K) (n : ℕ) (i j : Fin k) (hij : i.1 < n + j.1) :
    (maneCompanion β ^ n) i j =
      ∑ a ∈ weightedTuples k (n + j.1 - i.1),
        (∑ r ∈ Finset.Ici j, (a r : K)) / (∑ r : Fin k, (a r : K)) *
          (Nat.multinomial Finset.univ a : K) * ∏ r : Fin k, β r ^ a r := by
  rw [maneCompanion_pow_entry_eq_chenLouck, ite_eq_right (by omega), ite_eq_right (by omega)]
  exact Finset.sum_congr rfl fun a ha ↦ by
    rw [chenLouckWeight_cast_eq a j (sum_pos_of_mem_weightedTuples_pos (by omega) ha)]

end ChenLouckFormula

/-! ### 5. Verified errata witnesses -/

section ErrataWitnesses

/-- Concrete counterexample witnessing the index sign typo in line 781 of `arXiv:2410.07922v1`:
at $k = 2$, $n = 2$, $\beta = (1, 2)$ over $\mathbb{Q}$, and $i = j = 1$ (0-based `0, 0`),
the printed expression $W_{k-j}(n - k - i) = W_1(-1)$ evaluates to `1 / 2`, whereas
$c_{1,1}^{(2)} = (C_2^2)_{0,0} = 3$. -/
theorem maneCompanion_column_index_typo_counterexample :
    ∃ hunit : IsUnit ((![1, 2] : Fin 2 → ℚ)
        ⟨2 - 1, Nat.sub_lt Nat.zero_lt_two Nat.zero_lt_one⟩),
      basisGenSeqInt Nat.zero_lt_two (![1, 2] : Fin 2 → ℚ) hunit 1 ((2 : ℤ) - 2 - 1) = 1 / 2 ∧
        (maneCompanion (![1, 2] : Fin 2 → ℚ) ^ 2) 0 0 = 3 ∧
        basisGenSeqInt Nat.zero_lt_two (![1, 2] : Fin 2 → ℚ) hunit 1 ((2 : ℤ) - 2 - 1) ≠
          (maneCompanion (![1, 2] : Fin 2 → ℚ) ^ 2) 0 0 := by
  let β : Fin 2 → ℚ := ![1, 2]
  have hunit : IsUnit (β ⟨2 - 1, Nat.sub_lt Nat.zero_lt_two Nat.zero_lt_one⟩) := by simp [β]
  have hint : basisGenSeqInt Nat.zero_lt_two β hunit 1 ((2 : ℤ) - 2 - 1) = 1 / 2 := by
    have hrec := basisGenSeqInt_rec Nat.zero_lt_two β hunit 1 (-1)
    conv_lhs at hrec => rw [show (-1 : ℤ) + (2 : ℕ) = (1 : ℕ) by norm_num, basisGenSeqInt_natCast]
    rw [Fin.sum_univ_two, show (-1 : ℤ) + (2 : ℕ) - 1 - ((0 : Fin 2) : ℤ) = (0 : ℕ) by norm_num,
      show (-1 : ℤ) + (2 : ℕ) - 1 - ((1 : Fin 2) : ℤ) = -1 by norm_num, basisGenSeqInt_natCast,
      show basisGenSeq β 1 1 = basisGenSeq β 1 (1 : Fin 2) from rfl,
      show basisGenSeq β 1 0 = basisGenSeq β 1 (0 : Fin 2) from rfl,
      basisGenSeq_init, basisGenSeq_init] at hrec
    simp only [β, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.reduceEq,
      ↓reduceIte] at hrec
    rw [show (2 : ℤ) - 2 - 1 = -1 by norm_num]; linarith
  have hmat : (maneCompanion β ^ 2) 0 0 = 3 := by
    rw [pow_two, Matrix.mul_apply, Fin.sum_univ_two]; simp [maneCompanion_apply]; norm_num [β]
  exact ⟨hunit, hint, hmat, by rw [hint, hmat]; norm_num⟩

/-- Concrete counterexample witnessing the missing index bound $n > i - j$ (`i.1 < n + j.1`) in
Proposition 8.1 (`\label{thm:ident_cmpmtx}`, lines 782--790 of
`arXiv:2410.07922v1`): for $k = 3$, $n = 1$, `i = ⟨2, _⟩`, `j = ⟨1, _⟩` over $\mathbb{Z}$, the
left-hand side equals `1` while the right-hand sum equals `0`. -/
theorem prop8_1_missing_bound_counterexample (β : Fin 3 → ℤ) :
    (maneCompanion β ^ 1) (2 : Fin 3) (1 : Fin 3) = 1 ∧
      (∑ s : Fin (min (3 - 1 - 1) (1 - 1) + 1),
        β ⟨1 + s.1, Nat.add_lt_add_left (Nat.lt_of_lt_of_le s.isLt
            (Nat.succ_le_succ (Nat.min_le_left (3 - 1 - 1) (1 - 1)))) 1⟩ *
          (maneCompanion β ^ (1 - s.1 - 1)) (2 : Fin 3) (0 : Fin 3)) = 0 ∧
      (maneCompanion β ^ 1) (2 : Fin 3) (1 : Fin 3) ≠
        ∑ s : Fin (min (3 - 1 - 1) (1 - 1) + 1),
          β ⟨1 + s.1, Nat.add_lt_add_left (Nat.lt_of_lt_of_le s.isLt
              (Nat.succ_le_succ (Nat.min_le_left (3 - 1 - 1) (1 - 1)))) 1⟩ *
            (maneCompanion β ^ (1 - s.1 - 1)) (2 : Fin 3) (0 : Fin 3) := by
  have hlhs : (maneCompanion β ^ 1) (2 : Fin 3) (1 : Fin 3) = 1 := by
    rw [pow_one, maneCompanion_apply]; simp
  have hrhs : (∑ s : Fin (min (3 - 1 - 1) (1 - 1) + 1),
      β ⟨1 + s.1, Nat.add_lt_add_left (Nat.lt_of_lt_of_le s.isLt
          (Nat.succ_le_succ (Nat.min_le_left (3 - 1 - 1) (1 - 1)))) 1⟩ *
        (maneCompanion β ^ (1 - s.1 - 1)) (2 : Fin 3) (0 : Fin 3)) = 0 := by simp
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; exact one_ne_zero⟩

end ErrataWitnesses

end Papers.arxiv_2410_07922
