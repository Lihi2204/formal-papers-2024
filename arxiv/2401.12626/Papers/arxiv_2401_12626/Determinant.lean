module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Yannick De
   Bruijn, Ping Liu, Clemens Thalhammer, "Spectra and pseudo-spectra of tridiagonal $k$-Toeplitz
   matrices and the topological origin of the non-Hermitian skin effect", arXiv:2401.12626 (v1),
   https://arxiv.org/abs/2401.12626. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12626.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Algebra.Polynomial

/-!
# Determinant Expansion, Winding Equivalences, and Root Bounds

Appendix A (`lem:tridiagonaldeterminant`, `equ:detexpansion1`, `equ:defiglambda1`), winding
equivalences `(2.11)-(2.13)`, Argument-Principle root localization on `|z| = R`, compactness of
`closure (omegaLower ...)`, `closure (omegaUpper ...)`, and `closure (sigmaWind ...)`, and
Erratum A.1 (`k = 4` counterexample), all under standard Lean axioms.

Main declarations in `Papers.arxiv_2401_12626`: `tridiagBlockPoly`, `innerMinorPoly`,
`rawInnerMinorPoly`, `detConstPoly`, `rawDetConstPoly`, `natDegree_tridiagBlockPoly_det`,
`natDegree_innerMinorPoly_le`, `natDegree_detConstPoly`, `det_tridiagSymbol_sub`,
`erratum_lemmaA1_k4`, `tridiagQuadPoly`, `mul_det_tridiagSymbol_sub_eq_eval_tridiagQuadPoly`,
`discriminant_eq_zero_of_dvd_tridiagQuadPoly`, `finite_admitsDoubleRoot`,
`ncard_admitsDoubleRoot_le`, `det_tridiagSymbolCircle_sub`, `mem_sigmaWind_iff_laurent`,
`mem_sigmaWind_iff_laurent_sub`, `mem_sigmaWind_iff_contour_windingNumber`,
`unitCircleWinding_det_eq_sum_eigenvalueLoops`, `unitCircleWinding_det_eq_sum_eigenvalueBranches`,
`exists_tridiagQuad_roots`, `norm_roots_lt_of_unitCircleWinding_pos_scaled`,
`norm_roots_gt_of_unitCircleWinding_neg_scaled`, `exists_roots_norm_lt_of_mem_omegaLower`,
`exists_roots_norm_gt_of_mem_omegaUpper`, `sigmaWind_eq_omegaLower_union_omegaUpper`,
`isCompact_closure_omegaLower`, `isCompact_closure_omegaUpper`, `isCompact_closure_sigmaWind`.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Matrix unitInterval

namespace Papers.arxiv_2401_12626

/-! ### 1. Polynomial Tridiagonal Blocks, Inner Minor, and Degree Bounds -/

private lemma eval_det_eq_map_det {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial ℂ)) (μ : ℂ) :
    M.det.eval μ = (M.map (Polynomial.eval μ)).det :=
  (Polynomial.evalRingHom μ).map_det M

/-- The `(k × k)` tridiagonal polynomial matrix `A₀ - X • 1` over `Polynomial ℂ`. -/
def tridiagBlockPoly {k : ℕ} (a b c : Fin k → ℂ) :
    Matrix (Fin k) (Fin k) (Polynomial ℂ) :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then Polynomial.C (a i) - Polynomial.X
    else if i.1 + 1 = j.1 then Polynomial.C (b i)
    else if j.1 + 1 = i.1 then Polynomial.C (c j) else 0

/-- Definitional expansion of `tridiagBlockPoly`. -/
theorem tridiagBlockPoly_def {k : ℕ} (a b c : Fin k → ℂ) :
    tridiagBlockPoly a b c = Matrix.of fun i j ↦
      if i.1 = j.1 then Polynomial.C (a i) - Polynomial.X
      else if i.1 + 1 = j.1 then Polynomial.C (b i)
      else if j.1 + 1 = i.1 then Polynomial.C (c j) else 0 := (rfl)

@[simp] theorem tridiagBlockPoly_apply {k : ℕ} (a b c : Fin k → ℂ) (i j : Fin k) :
    tridiagBlockPoly a b c i j =
      if i.1 = j.1 then Polynomial.C (a i) - Polynomial.X
      else if i.1 + 1 = j.1 then Polynomial.C (b i)
      else if j.1 + 1 = i.1 then Polynomial.C (c j) else 0 := (rfl)

/-- Evaluating `tridiagBlockPoly a b c` entrywise at `μ : ℂ` recovers `blockA0 a b c - μ • 1`. -/
@[simp] theorem map_eval_tridiagBlockPoly {k : ℕ} (a b c : Fin k → ℂ) (μ : ℂ) :
    (tridiagBlockPoly a b c).map (Polynomial.eval μ) = blockA0 a b c - μ • 1 := by
  ext i j
  simp only [Matrix.map_apply, tridiagBlockPoly_apply, Matrix.sub_apply, blockA0_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    by_cases h1 : i.1 + 1 = j.1 <;> by_cases h2 : j.1 + 1 = i.1 <;> simp [hij, hne, h1, h2]

/-- Evaluating `(tridiagBlockPoly a b c).det` at `μ : ℂ` gives `(blockA0 a b c - μ • 1).det`. -/
@[simp] theorem eval_det_tridiagBlockPoly {k : ℕ} (a b c : Fin k → ℂ) (μ : ℂ) :
    (tridiagBlockPoly a b c).det.eval μ = (blockA0 a b c - μ • 1).det := by
  rw [eval_det_eq_map_det, map_eval_tridiagBlockPoly]

/-- The repaired inner `(k - 2) × (k - 2)` principal minor polynomial `p(λ)` in `(A.2)`, using
subdiagonal entries `c_2, ..., c_{k-2}` in 1-indexed notation (`c ⟨j.1 + 1, _⟩` in 0-indexed
notation) for `3 ≤ k`, `1` for `k = 2`, and `0` for `k ≤ 1`. -/
def innerMinorPoly {k : ℕ} (a b c : Fin k → ℂ) : Polynomial ℂ :=
  if k ≤ 1 then 0 else if k = 2 then 1 else
    (Matrix.of fun i j : Fin (k - 2) ↦
      if i.1 = j.1 then Polynomial.C (a ⟨i.1 + 1, by omega⟩) - Polynomial.X
      else if i.1 + 1 = j.1 then Polynomial.C (b ⟨i.1 + 1, by omega⟩)
      else if j.1 + 1 = i.1 then Polynomial.C (c ⟨j.1 + 1, by omega⟩) else 0).det

/-- Definitional expansion of `innerMinorPoly`. -/
theorem innerMinorPoly_def {k : ℕ} (a b c : Fin k → ℂ) :
    innerMinorPoly a b c =
      if k ≤ 1 then 0 else if k = 2 then 1 else
        (Matrix.of fun i j : Fin (k - 2) ↦
          if i.1 = j.1 then Polynomial.C (a ⟨i.1 + 1, by omega⟩) - Polynomial.X
          else if i.1 + 1 = j.1 then Polynomial.C (b ⟨i.1 + 1, by omega⟩)
          else if j.1 + 1 = i.1 then Polynomial.C (c ⟨j.1 + 1, by omega⟩) else 0).det := (rfl)

@[simp] theorem innerMinorPoly_zero (a b c : Fin 0 → ℂ) : innerMinorPoly a b c = 0 := by
  rw [innerMinorPoly_def]; simp

@[simp] theorem innerMinorPoly_one (a b c : Fin 1 → ℂ) : innerMinorPoly a b c = 0 := by
  rw [innerMinorPoly_def]; simp

@[simp] theorem innerMinorPoly_two (a b c : Fin 2 → ℂ) : innerMinorPoly a b c = 1 := by
  rw [innerMinorPoly_def]; simp

/-- Characterization of `innerMinorPoly` for `3 ≤ k`. -/
theorem innerMinorPoly_of_three_le {k : ℕ} (hk : 3 ≤ k) (a b c : Fin k → ℂ) :
    innerMinorPoly a b c =
      (Matrix.of fun i j : Fin (k - 2) ↦
        if i.1 = j.1 then Polynomial.C (a ⟨i.1 + 1, by omega⟩) - Polynomial.X
        else if i.1 + 1 = j.1 then Polynomial.C (b ⟨i.1 + 1, by omega⟩)
        else if j.1 + 1 = i.1 then Polynomial.C (c ⟨j.1 + 1, by omega⟩) else 0).det := by
  rw [innerMinorPoly_def]; simp [show ¬ k ≤ 1 by omega, show k ≠ 2 by omega]

/-- The paper's literal `(A.2)` inner minor polynomial `p(λ)` with subdiagonal entries
`c_3, ..., c_{k-1}` in 1-indexed notation (`c ⟨j.1 + 2, _⟩` in 0-indexed notation). -/
def rawInnerMinorPoly {k : ℕ} (a b c : Fin k → ℂ) : Polynomial ℂ :=
  if k ≤ 1 then 0 else if k = 2 then 1 else
    (Matrix.of fun i j : Fin (k - 2) ↦
      if i.1 = j.1 then Polynomial.C (a ⟨i.1 + 1, by omega⟩) - Polynomial.X
      else if i.1 + 1 = j.1 then Polynomial.C (b ⟨i.1 + 1, by omega⟩)
      else if h : j.1 + 1 = i.1 then Polynomial.C (c ⟨j.1 + 2, by omega⟩) else 0).det

/-- Definitional expansion of `rawInnerMinorPoly`. -/
theorem rawInnerMinorPoly_def {k : ℕ} (a b c : Fin k → ℂ) :
    rawInnerMinorPoly a b c =
      if k ≤ 1 then 0 else if k = 2 then 1 else
        (Matrix.of fun i j : Fin (k - 2) ↦
          if i.1 = j.1 then Polynomial.C (a ⟨i.1 + 1, by omega⟩) - Polynomial.X
          else if i.1 + 1 = j.1 then Polynomial.C (b ⟨i.1 + 1, by omega⟩)
          else if h : j.1 + 1 = i.1 then Polynomial.C (c ⟨j.1 + 2, by omega⟩) else 0).det :=
  (rfl)

@[simp] theorem rawInnerMinorPoly_zero (a b c : Fin 0 → ℂ) : rawInnerMinorPoly a b c = 0 := by
  rw [rawInnerMinorPoly_def]; simp

@[simp] theorem rawInnerMinorPoly_one (a b c : Fin 1 → ℂ) : rawInnerMinorPoly a b c = 0 := by
  rw [rawInnerMinorPoly_def]; simp

@[simp] theorem rawInnerMinorPoly_two (a b c : Fin 2 → ℂ) : rawInnerMinorPoly a b c = 1 := by
  rw [rawInnerMinorPoly_def]; simp

/-- The constant-in-`z` polynomial `g(λ) = det(A₀ - λ I) - b_{k-1} c_{k-1} p(λ)` in `(A.1)`
and `(A.2)`, using the repaired `innerMinorPoly`. -/
def detConstPoly {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) : Polynomial ℂ :=
  (tridiagBlockPoly a b c).det -
    Polynomial.C
      (b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) *
      innerMinorPoly a b c

/-- Definitional expansion of `detConstPoly`. -/
theorem detConstPoly_def {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    detConstPoly hk a b c = (tridiagBlockPoly a b c).det - Polynomial.C
      (b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) *
      innerMinorPoly a b c := (rfl)

@[simp] theorem eval_detConstPoly {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) :
    (detConstPoly hk a b c).eval μ =
      (blockA0 a b c - μ • 1).det -
        b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ *
          (innerMinorPoly a b c).eval μ := by
  rw [detConstPoly_def]; simp

/-- The paper's literal `(A.2)` polynomial `g(λ)` formed with `rawInnerMinorPoly`. -/
def rawDetConstPoly {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) : Polynomial ℂ :=
  (tridiagBlockPoly a b c).det -
    Polynomial.C
      (b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) *
      rawInnerMinorPoly a b c

/-- Definitional expansion of `rawDetConstPoly`. -/
theorem rawDetConstPoly_def {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    rawDetConstPoly hk a b c = (tridiagBlockPoly a b c).det - Polynomial.C
      (b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) *
      rawInnerMinorPoly a b c := (rfl)

@[simp] theorem eval_rawDetConstPoly {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) :
    (rawDetConstPoly hk a b c).eval μ =
      (blockA0 a b c - μ • 1).det -
        b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ *
          (rawInnerMinorPoly a b c).eval μ := by
  rw [rawDetConstPoly_def]; simp

private lemma leadingCoeff_add_of_natDegree_lt_left {p q : Polynomial ℂ}
    (hlt : q.natDegree < p.natDegree) : (p + q).leadingCoeff = p.leadingCoeff := by
  rw [Polynomial.leadingCoeff, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
    Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, add_zero]; rfl

private lemma natDegree_and_leadingCoeff_tridiag_det {n : ℕ} (d e f : Fin n → ℂ) :
    let M : Matrix (Fin n) (Fin n) (Polynomial ℂ) := Matrix.of fun i j ↦
      if i.1 = j.1 then Polynomial.C (d i) - Polynomial.X
      else if i.1 + 1 = j.1 then Polynomial.C (e i)
      else if j.1 + 1 = i.1 then Polynomial.C (f j) else 0
    M.det.natDegree = n ∧ M.det.leadingCoeff = (-1 : ℂ) ^ n := by
  intro M
  have hdeg1 (c : ℂ) : (Polynomial.C c - Polynomial.X).natDegree = 1 := by
    rw [show Polynomial.C c - Polynomial.X = -(Polynomial.X - Polynomial.C c) by ring,
      Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
  have hlead1 (c : ℂ) : (Polynomial.C c - Polynomial.X).leadingCoeff = -1 := by
    rw [show Polynomial.C c - Polynomial.X = -(Polynomial.X - Polynomial.C c) by ring,
      Polynomial.leadingCoeff_neg, (Polynomial.monic_X_sub_C c).leadingCoeff]
  have hdiag (i) : M i i = Polynomial.C (d i) - Polynomial.X := by simp [M]
  have hoff (i j : Fin n) (hij : i ≠ j) : ∃ c : ℂ, M i j = Polynomial.C c := by
    have hv : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    by_cases h1 : i.1 + 1 = j.1
    · exact ⟨e i, by simp [M, hv, h1]⟩
    · by_cases h2 : j.1 + 1 = i.1
      · exact ⟨f j, by simp [M, hv, h1, h2]⟩
      · exact ⟨0, by simp [M, hv, h1, h2]⟩
  cases n with
  | zero => simp [Matrix.det_fin_zero]
  | succ m =>
    let diagTerm : Polynomial ℂ := ∏ i : Fin (m + 1), (Polynomial.C (d i) - Polynomial.X)
    have hdiag_deg : diagTerm.natDegree = m + 1 := by
      rw [Polynomial.natDegree_prod _ _ fun i _ h ↦ by
        have h1 := congrArg Polynomial.natDegree h; rw [hdeg1, Polynomial.natDegree_zero] at h1
        omega]
      simp [hdeg1]
    have hdiag_lead : diagTerm.leadingCoeff = (-1 : ℂ) ^ (m + 1) := by
      rw [Polynomial.leadingCoeff_prod]; simp [hlead1]
    let term (p : Equiv.Perm (Fin (m + 1))) : Polynomial ℂ :=
      ((Equiv.Perm.sign p : ℤ) : Polynomial ℂ) * ∏ i : Fin (m + 1), M (p i) i
    have hterm_lt : ∀ p ∈ Finset.univ.erase (1 : Equiv.Perm (Fin (m + 1))),
        (term p).natDegree < m + 1 := fun p hp ↦ by
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (m + 1), p i₀ ≠ i₀ := by
        by_contra hall; push Not at hall; exact Finset.ne_of_mem_erase hp (Equiv.ext hall)
      have hdeg_le : ∀ i ∈ Finset.univ.erase i₀, (M (p i) i).natDegree ≤ 1 := fun i _ ↦ by
        by_cases hfix : p i = i
        · rw [hfix, hdiag, hdeg1]
        · obtain ⟨c, hc⟩ := hoff (p i) i hfix; rw [hc, Polynomial.natDegree_C]; omega
      have hsum_le : ∑ i : Fin (m + 1), (M (p i) i).natDegree ≤ m := by
        obtain ⟨c₀, hc₀⟩ := hoff (p i₀) i₀ hi₀
        have hi₀m : i₀ ∈ (Finset.univ : Finset (Fin (m + 1))) := Finset.mem_univ i₀
        rw [← Finset.add_sum_erase _ _ hi₀m, hc₀, Polynomial.natDegree_C, zero_add]
        exact (Finset.sum_le_card_nsmul _ _ _ hdeg_le).trans
          (by simp [Finset.card_erase_of_mem hi₀m])
      have hsmul : term p =
          Polynomial.C ((Equiv.Perm.sign p : ℤ) : ℂ) * ∏ i : Fin (m + 1), M (p i) i := by
        simp [term]
      calc (term p).natDegree
          ≤ (Polynomial.C ((Equiv.Perm.sign p : ℤ) : ℂ)).natDegree +
              (∏ i : Fin (m + 1), M (p i) i).natDegree := hsmul ▸ Polynomial.natDegree_mul_le
        _ ≤ 0 + m := by
            rw [Polynomial.natDegree_C]
            exact Nat.add_le_add_left ((Polynomial.natDegree_prod_le _ _).trans hsum_le) 0
        _ < m + 1 := by omega
    let rest := ∑ p ∈ Finset.univ.erase (1 : Equiv.Perm (Fin (m + 1))), term p
    have hrest_lt : rest.natDegree < diagTerm.natDegree := by
      rw [hdiag_deg]; refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]; exact ⟨Nat.succ_pos m, hterm_lt⟩
    have hdet_eq : M.det = diagTerm + rest := by
      rw [Matrix.det_apply',
        ← Finset.add_sum_erase Finset.univ term (Finset.mem_univ (1 : Equiv.Perm (Fin (m + 1)))),
        show term 1 = diagTerm by simp [term, diagTerm, hdiag]]
    exact ⟨by rw [hdet_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hrest_lt, hdiag_deg],
      by rw [hdet_eq, leadingCoeff_add_of_natDegree_lt_left hrest_lt, hdiag_lead]⟩

/-- The determinant of `tridiagBlockPoly a b c` has degree `k`. -/
theorem natDegree_tridiagBlockPoly_det {k : ℕ} (a b c : Fin k → ℂ) :
    (tridiagBlockPoly a b c).det.natDegree = k := by
  rw [tridiagBlockPoly_def]; exact (natDegree_and_leadingCoeff_tridiag_det a b c).1

/-- The leading coefficient of `(tridiagBlockPoly a b c).det` is `(-1) ^ k`. -/
theorem leadingCoeff_tridiagBlockPoly_det {k : ℕ} (a b c : Fin k → ℂ) :
    (tridiagBlockPoly a b c).det.leadingCoeff = (-1 : ℂ) ^ k := by
  rw [tridiagBlockPoly_def]; exact (natDegree_and_leadingCoeff_tridiag_det a b c).2

/-- For `2 ≤ k` (and in fact for all `k : ℕ`), `innerMinorPoly a b c` has degree at most
`k - 2`. -/
theorem natDegree_innerMinorPoly_le {k : ℕ} (a b c : Fin k → ℂ) :
    (innerMinorPoly a b c).natDegree ≤ k - 2 := by
  rw [innerMinorPoly_def]
  split_ifs with hk1 hk2 <;> [simp; simp; exact (natDegree_and_leadingCoeff_tridiag_det
    (fun i : Fin (k - 2) ↦ a ⟨i.1 + 1, by omega⟩) (fun i : Fin (k - 2) ↦ b ⟨i.1 + 1, by omega⟩)
    (fun j : Fin (k - 2) ↦ c ⟨j.1 + 1, by omega⟩)).1.le]

private lemma natDegree_tail_lt {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    (-(Polynomial.C (b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ *
        c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) * innerMinorPoly a b c)).natDegree <
      (tridiagBlockPoly a b c).det.natDegree := by
  rw [Polynomial.natDegree_neg, natDegree_tridiagBlockPoly_det]
  refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, zero_add]
  exact (natDegree_innerMinorPoly_le a b c).trans_lt (by omega)

/-- For `0 < k`, `detConstPoly hk a b c` has exact degree `k`. -/
theorem natDegree_detConstPoly {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    (detConstPoly hk a b c).natDegree = k := by
  rw [detConstPoly_def, sub_eq_add_neg,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt (natDegree_tail_lt hk a b c),
    natDegree_tridiagBlockPoly_det]

/-- For `0 < k`, the leading coefficient of `detConstPoly hk a b c` is `(-1) ^ k`. -/
theorem leadingCoeff_detConstPoly {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    (detConstPoly hk a b c).leadingCoeff = (-1 : ℂ) ^ k := by
  rw [detConstPoly_def, sub_eq_add_neg,
    leadingCoeff_add_of_natDegree_lt_left (natDegree_tail_lt hk a b c),
    leadingCoeff_tridiagBlockPoly_det]

/-- For `0 < k`, `detConstPoly hk a b c` is nonzero. -/
theorem detConstPoly_ne_zero {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    detConstPoly hk a b c ≠ 0 := fun h0 ↦ by
  have hlead := leadingCoeff_detConstPoly hk a b c
  rw [h0, Polynomial.leadingCoeff_zero] at hlead
  exact pow_ne_zero k (by norm_num : (-1 : ℂ) ≠ 0) hlead.symm

/-! ### 2. Lemma A.1 Determinant Expansion, Erratum A.1, and Double-Root Bound -/

private lemma det_updateRow_single_sub {n : ℕ} (a b c : Fin (n + 3) → ℂ) (μ : ℂ) :
    ((blockA0 a b c - μ • 1).updateRow 0 (Pi.single (Fin.last (n + 2)) 1)).det =
        (-1 : ℂ) ^ (n + 2) * ∏ r : Fin (n + 2), c ⟨r.1, by omega⟩ ∧
      ((blockA0 a b c - μ • 1).updateRow (Fin.last (n + 2)) (Pi.single 0 1)).det =
        (-1 : ℂ) ^ (n + 2) * ∏ r : Fin (n + 2), b ⟨r.1, by omega⟩ ∧
      (((blockA0 a b c - μ • 1).updateRow 0 (Pi.single (Fin.last (n + 2)) 1)).updateRow
          (Fin.last (n + 2)) (Pi.single 0 1)).det = - (innerMinorPoly a b c).eval μ := by
  let last : Fin (n + 3) := Fin.last (n + 2)
  have h0last : (0 : Fin (n + 3)) ≠ last := Fin.ne_of_val_ne (by simp [last])
  refine ⟨?_, ?_, ?_⟩
  · let M := (blockA0 a b c - μ • 1).updateRow 0 (Pi.single last 1)
    change M.det = _; rw [Matrix.det_succ_row_zero M, Finset.sum_eq_single last]
    · rw [show M 0 last = 1 by simp [M, last], mul_one]; congr 1
      let S : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := M.submatrix Fin.succ last.succAbove
      have hS_tri : S.IsUpperTriangular := fun r s hsr ↦ by
        have hsr' : s.1 < r.1 := hsr; change M r.succ (last.succAbove s) = 0; dsimp only [M]
        rw [Matrix.updateRow_ne (Fin.succ_ne_zero r), Fin.succAbove_last]
        simp only [Matrix.sub_apply, blockA0_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
        split_ifs <;> first | omega | ring
      rw [show S.det = ∏ r, S r r from Matrix.det_of_isUpperTriangular hS_tri]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      change M r.succ (last.succAbove r) = c ⟨r.1, by omega⟩; dsimp only [M]
      rw [Matrix.updateRow_ne (Fin.succ_ne_zero r), Fin.succAbove_last]
      simp only [Matrix.sub_apply, blockA0_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | omega | simp; rfl
    · intro j _ hj; simp [M, hj]
    · simp
  · let M := (blockA0 a b c - μ • 1).updateRow last (Pi.single 0 1)
    change M.det = _; rw [Matrix.det_succ_row M last, Finset.sum_eq_single (0 : Fin (n + 3))]
    · rw [show M last 0 = 1 by simp [M], Fin.val_zero, add_zero, mul_one]; congr 1
      let T : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := M.submatrix last.succAbove Fin.succ
      have hT_tri : T.IsLowerTriangular := fun r s hrs ↦ by
        have hrs' : r.1 < s.1 := hrs; change M (last.succAbove r) s.succ = 0; dsimp only [M]
        rw [Matrix.updateRow_ne (Fin.succAbove_ne last r), Fin.succAbove_last]
        simp only [Matrix.sub_apply, blockA0_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
        split_ifs <;> first | omega | ring
      rw [show (M.submatrix last.succAbove (Fin.succAbove 0)).det = T.det from rfl,
        Matrix.det_of_isLowerTriangular T hT_tri]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      change M (last.succAbove r) r.succ = b ⟨r.1, by omega⟩; dsimp only [M]
      rw [Matrix.updateRow_ne (Fin.succAbove_ne last r), Fin.succAbove_last]
      simp only [Matrix.sub_apply, blockA0_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | omega | simp; rfl
    · intro j _ hj; simp [M, hj]
    · simp
  · let M₁ := (blockA0 a b c - μ • 1).updateRow 0 (Pi.single last 1)
    let M₂ := M₁.updateRow last (Pi.single 0 1)
    change M₂.det = _; rw [Matrix.det_succ_row_zero M₂, Finset.sum_eq_single last]
    · have hM₂0 : M₂ 0 last = 1 := by
        dsimp only [M₂]; rw [Matrix.updateRow_ne h0last]; simp [M₁, last]
      rw [hM₂0, mul_one]; simp only [last, Fin.val_last]
      let S : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := M₂.submatrix Fin.succ last.succAbove
      let last' : Fin (n + 2) := Fin.last (n + 1)
      have hS_exp : S.det = (-1 : ℂ) ^ (n + 1) * (S.submatrix last'.succAbove Fin.succ).det := by
        rw [Matrix.det_succ_row S last', Finset.sum_eq_single (0 : Fin (n + 2))]
        · have hS0 : S last' 0 = 1 := by
            change M₂ last'.succ (last.succAbove 0) = 1
            rw [Fin.succ_last, Fin.succAbove_last]; simp [M₂, last]
          rw [hS0, Fin.val_last, Fin.val_zero, add_zero, mul_one]; rfl
        · intro j _ hj
          have hj_ne : last.succAbove j ≠ 0 := by
            rw [Fin.succAbove_last]
            exact fun h0 ↦ hj (Fin.ext (by simpa using congrArg Fin.val h0))
          have hSj : S last' j = 0 := by
            change M₂ last'.succ (last.succAbove j) = 0; rw [Fin.succ_last]; dsimp only [M₂]
            rw [Matrix.updateRow_self, Pi.single_apply, ite_eq_right hj_ne]
          simp [hSj]
        · simp
      have hsign : (-1 : ℂ) ^ (n + 2) * (-1 : ℂ) ^ (n + 1) = -1 := by
        rw [← pow_add, show (n + 2) + (n + 1) = 2 * (n + 1) + 1 by omega, pow_add, pow_mul]
        norm_num
      rw [hS_exp, ← mul_assoc, hsign, neg_mul, one_mul]; congr 1
      rw [innerMinorPoly_of_three_le (by omega : 3 ≤ n + 3), eval_det_eq_map_det]
      congr 1; ext i j
      have hi_eq : (last'.succAbove i).succ = ⟨i.1 + 1, by omega⟩ := by
        rw [Fin.succAbove_last]; rfl
      have hj_eq : last.succAbove j.succ = ⟨j.1 + 1, by omega⟩ := by
        rw [Fin.succAbove_last]; rfl
      have hrlast : (last'.succAbove i).succ ≠ last := by
        rw [hi_eq]; intro h; have := congrArg Fin.val h; simp [last] at this; omega
      change M₂ (last'.succAbove i).succ (last.succAbove j.succ) = _; dsimp only [M₂, M₁]
      rw [Matrix.updateRow_ne hrlast, Matrix.updateRow_ne (Fin.succ_ne_zero _), hi_eq, hj_eq]
      simp only [Matrix.sub_apply, blockA0_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Matrix.map_apply, Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> first | omega | simp
    · intro j _ hj; dsimp only [M₂]; rw [Matrix.updateRow_ne h0last]; simp [M₁, hj]
    · simp

/-- **Lemma A.1 (`lem:tridiagonaldeterminant`)**: for every `k ≥ 1`, periodic parameters
`a, b, c : Fin k → ℂ`, `μ : ℂ`, and `z ≠ 0`,
`det(f(z) - μ I) = (-1)^{k+1} (∏ c_i) z + (-1)^{k+1} (∏ b_i) z⁻¹ + g(μ)`. -/
theorem det_tridiagSymbol_sub {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ z : ℂ) (hz : z ≠ 0) :
    (tridiagSymbol hk a b c z - μ • 1).det =
      (-1 : ℂ) ^ (k + 1) * (∏ i : Fin k, c i) * z +
        (-1 : ℂ) ^ (k + 1) * (∏ i : Fin k, b i) * z⁻¹ +
        (detConstPoly hk a b c).eval μ := by
  by_cases hk1 : k = 1
  · subst hk1
    have hM : tridiagSymbol Nat.one_pos a b c z - μ • 1 =
        Matrix.of fun _ _ : Fin 1 ↦ b 0 * z⁻¹ + a 0 + c 0 * z - μ := by
      ext i j; fin_cases i; fin_cases j; simp [tridiagSymbol_one_apply]
    have hA0 : (blockA0 a b c - μ • (1 : Matrix (Fin 1) (Fin 1) ℂ)).det = a 0 - μ := by
      rw [Matrix.det_fin_one]; simp [blockA0_apply]
    rw [hM, Matrix.det_fin_one, eval_detConstPoly, hA0, innerMinorPoly_one, Polynomial.eval_zero]
    norm_num [Fin.prod_univ_one]; ring
  · by_cases hk2 : k = 2
    · subst hk2
      have hM : tridiagSymbol (by decide : 0 < 2) a b c z - μ • 1 =
          !![a 0 - μ, b 0 + z * c 1; c 0 + z⁻¹ * b 1, a 1 - μ] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [tridiagSymbol_apply_of_two_le (by decide : 2 ≤ 2)]
      have hA0 : (blockA0 a b c - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
          (a 0 - μ) * (a 1 - μ) - b 0 * c 0 := by rw [Matrix.det_fin_two]; simp [blockA0_apply]
      rw [hM, Matrix.det_fin_two, eval_detConstPoly, hA0, innerMinorPoly_two, Polynomial.eval_one]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.prod_univ_two]
      norm_num; field_simp [hz]; ring
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
      let last : Fin (n + 3) := Fin.last (n + 2)
      let D : Matrix (Fin (n + 3)) (Fin (n + 3)) ℂ := blockA0 a b c - μ • 1
      have h0last : (0 : Fin (n + 3)) ≠ last := Fin.ne_of_val_ne (by simp [last])
      have hM_eq : tridiagSymbol (by omega : 0 < n + 3) a b c z - μ • 1 =
          (D.updateRow 0 (D 0 + (z * c last) • Pi.single last 1)).updateRow
            last (D last + (z⁻¹ * b last) • Pi.single 0 1) := by
        ext i j
        have hlast_idx : (⟨n + 3 - 1, by omega⟩ : Fin (n + 3)) = last := Fin.ext rfl
        rw [Matrix.sub_apply, tridiagSymbol_def, Matrix.add_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.smul_apply, blockAMinus1_apply, blockAPlus1_apply,
          smul_eq_mul, smul_eq_mul, hlast_idx,
          show z⁻¹ * (if i.1 = n + 3 - 1 ∧ j.1 = 0 then b last else 0) + blockA0 a b c i j +
              z * (if i.1 = 0 ∧ j.1 = n + 3 - 1 then c last else 0) -
              (μ • (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℂ)) i j =
            D i j + (z⁻¹ * (if i.1 = n + 3 - 1 ∧ j.1 = 0 then b last else 0) +
              z * (if i.1 = 0 ∧ j.1 = n + 3 - 1 then c last else 0)) by
            dsimp only [D]; rw [Matrix.sub_apply]; ring]
        by_cases hilast : i = last
        · subst hilast
          rw [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            ite_eq_right (show ¬ (last.1 = 0 ∧ j.1 = n + 3 - 1) by simp [last]), mul_zero,
            add_zero]
          by_cases hj0 : j = 0
          · subst hj0
            rw [ite_eq_left (show last.1 = n + 3 - 1 ∧ (0 : Fin (n + 3)).1 = 0 by simp [last]),
              ite_eq_left rfl, mul_one]
          · rw [ite_eq_right (show ¬ (last.1 = n + 3 - 1 ∧ j.1 = 0) from
              fun ⟨_, h⟩ ↦ hj0 (Fin.ext h)), ite_eq_right hj0, mul_zero, mul_zero, add_zero]
        · rw [Matrix.updateRow_ne hilast]
          have hilastv : i.1 ≠ n + 3 - 1 := fun h ↦ hilast (Fin.ext (by simp [last]; omega))
          rw [ite_eq_right (show ¬ (i.1 = n + 3 - 1 ∧ j.1 = 0) from fun ⟨h, _⟩ ↦ hilastv h),
            mul_zero, zero_add]
          by_cases hi0 : i = 0
          · subst hi0
            rw [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
            by_cases hj : j = last
            · subst hj
              rw [ite_eq_left (show (0 : Fin (n + 3)).1 = 0 ∧ last.1 = n + 3 - 1 by simp [last]),
                ite_eq_left rfl, mul_one]
            · rw [ite_eq_right (show ¬ ((0 : Fin (n + 3)).1 = 0 ∧ j.1 = n + 3 - 1) from
                fun ⟨_, h⟩ ↦ hj (Fin.ext (by simp [last]; omega))), ite_eq_right hj, mul_zero,
                mul_zero, add_zero]
          · rw [Matrix.updateRow_ne hi0, ite_eq_right (show ¬ (i.1 = 0 ∧ j.1 = n + 3 - 1) from
              fun ⟨h, _⟩ ↦ hi0 (Fin.ext h)), mul_zero, add_zero]
      have hrestore : (D.updateRow 0 (D 0 + (z * c last) • Pi.single last 1)).updateRow
          last (D last) = D.updateRow 0 (D 0 + (z * c last) • Pi.single last 1) := by
        ext i j; by_cases hi : i = last <;> simp [Matrix.updateRow_apply, hi, h0last.symm]
      have hswap : (D.updateRow 0 (D 0 + (z * c last) • Pi.single last 1)).updateRow
          last (Pi.single 0 1) = (D.updateRow last (Pi.single 0 1)).updateRow
            0 (D 0 + (z * c last) • Pi.single last 1) := Matrix.updateRow_comm _ h0last _ _
      have hself : (D.updateRow last (Pi.single 0 1)).updateRow 0 (D 0) =
          D.updateRow last (Pi.single 0 1) := by
        ext i j; by_cases hi : i = 0 <;> simp [Matrix.updateRow_apply, hi, h0last]
      have hswap₂ : (D.updateRow last (Pi.single 0 1)).updateRow 0 (Pi.single last 1) =
          (D.updateRow 0 (Pi.single last 1)).updateRow last (Pi.single 0 1) :=
        Matrix.updateRow_comm _ h0last.symm _ _
      rw [hM_eq, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, hrestore,
        Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, hswap,
        Matrix.det_updateRow_add, Matrix.det_updateRow_smul, hself, hswap₂]
      change D.det + z * c last * (D.updateRow 0 (Pi.single last 1)).det +
        z⁻¹ * b last * ((D.updateRow last (Pi.single 0 1)).det + z * c last *
          ((D.updateRow 0 (Pi.single last 1)).updateRow last (Pi.single 0 1)).det) = _
      obtain ⟨hdet0, hdetL, hdetC⟩ := det_updateRow_single_sub a b c μ
      dsimp only [D, last]; rw [hdet0, hdetL, hdetC, eval_detConstPoly]
      have hsign : (-1 : ℂ) ^ (n + 3 + 1) = (-1 : ℂ) ^ (n + 2) := by
        rw [show n + 3 + 1 = (n + 2) + 2 by omega, pow_add]; norm_num
      have hprod_c : ∏ i : Fin (n + 3), c i =
          c (Fin.last (n + 2)) * ∏ r : Fin (n + 2), c ⟨r.1, by omega⟩ := by
        rw [Fin.prod_univ_castSucc, mul_comm]; rfl
      have hprod_b : ∏ i : Fin (n + 3), b i =
          b (Fin.last (n + 2)) * ∏ r : Fin (n + 2), b ⟨r.1, by omega⟩ := by
        rw [Fin.prod_univ_castSucc, mul_comm]; rfl
      rw [hsign, hprod_c, hprod_b, show (⟨n + 3 - 1, _⟩ : Fin (n + 3)) = Fin.last (n + 2) from
        Fin.ext rfl]
      field_simp [hz]; ring

/-- **Erratum A.1 (`Appendix.tex` (A.2), `k = 4` counterexample)**: for `k = 4`, `a = fun _ ↦ 10`,
`b = fun _ ↦ 1`, `c = ![1, 1, 2, 1]`, `μ = 0`, and `z = 1`, we have `∏ b ≠ 0`, `∏ c ≠ 0`,
`0 ∉ sigmaDet ...`, and the literal paper expansion formed with `rawDetConstPoly` differs from
`(tridiagSymbol ... 1 - 0 • 1).det`. -/
theorem erratum_lemmaA1_k4 :
    let hk : 0 < 4 := by decide
    let a : Fin 4 → ℂ := fun _ ↦ 10
    let b : Fin 4 → ℂ := fun _ ↦ 1
    let c : Fin 4 → ℂ := ![1, 1, 2, 1]
    (∏ i : Fin 4, b i ≠ 0) ∧ (∏ i : Fin 4, c i ≠ 0) ∧ ((0 : ℂ) ∉ sigmaDet hk a b c) ∧
    ((-1 : ℂ) ^ (4 + 1) * (∏ i : Fin 4, c i) * 1 +
        (-1 : ℂ) ^ (4 + 1) * (∏ i : Fin 4, b i) * (1 : ℂ)⁻¹ +
        (rawDetConstPoly hk a b c).eval 0 ≠
      (tridiagSymbol hk a b c 1 - (0 : ℂ) • 1).det) := by
  intro hk a b c
  have hprod_b : ∏ i : Fin 4, b i = 1 := by simp [b]
  have hprod_c : ∏ i : Fin 4, c i = 2 := by norm_num [Fin.prod_univ_four, c]
  have hA0 : (blockA0 a b c - (0 : ℂ) • 1).det = 9602 := by
    rw [zero_smul, sub_zero, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have h0 : ((blockA0 a b c).submatrix Fin.succ (0 : Fin 4).succAbove).det = 970 := by
      rw [Matrix.det_fin_three]; simp [a, b, c, blockA0_apply]; norm_num
    have h1 : ((blockA0 a b c).submatrix Fin.succ (1 : Fin 4).succAbove).det = 98 := by
      have hsa : ((1 : Fin 4).succAbove 0 = 0) ∧ ((1 : Fin 4).succAbove 1 = 2) ∧
          ((1 : Fin 4).succAbove 2 = 3) := ⟨rfl, rfl, rfl⟩
      rw [Matrix.det_fin_three]; simp [hsa, a, b, c, blockA0_apply]; norm_num
    rw [show blockA0 a b c 0 0 = 10 by simp [a, blockA0_apply],
      show blockA0 a b c 0 1 = 1 by simp [b, blockA0_apply],
      show blockA0 a b c 0 2 = 0 by simp [blockA0_apply],
      show blockA0 a b c 0 3 = 0 by simp [blockA0_apply], h0, h1]
    norm_num
  have hinner : (innerMinorPoly a b c).eval 0 = 99 := by
    rw [innerMinorPoly_of_three_le (by decide : 3 ≤ 4), eval_det_eq_map_det, Matrix.det_fin_two]
    simp [a, b, c]; norm_num
  have hraw_inner : (rawInnerMinorPoly a b c).eval 0 = 98 := by
    rw [rawInnerMinorPoly_def]
    simp only [show ¬ (4 ≤ 1) by decide, ↓reduceIte, show (4 : ℕ) ≠ 2 by decide,
      eval_det_eq_map_det]
    rw [Matrix.det_fin_two]
    simp [a, b, c]; norm_num
  have hg : (detConstPoly hk a b c).eval 0 = 9503 := by
    rw [eval_detConstPoly, hA0, hinner]; simp [b, c]; norm_num
  have hraw_g : (rawDetConstPoly hk a b c).eval 0 = 9504 := by
    rw [eval_rawDetConstPoly, hA0, hraw_inner]; simp [b, c]; norm_num
  refine ⟨by rw [hprod_b]; exact one_ne_zero, by rw [hprod_c]; norm_num, ?_, ?_⟩
  · rw [mem_sigmaDet_iff_exists_norm_one]; rintro ⟨z, hz1, hdet⟩
    rw [det_tridiagSymbol_sub hk a b c 0 z (fun h ↦ by simp [h] at hz1),
      hprod_c, hprod_b, hg] at hdet
    have hnorm := congrArg Norm.norm (by linear_combination hdet : (9503 : ℂ) = 2 * z + z⁻¹)
    have hle : ‖2 * z + z⁻¹‖ ≤ 3 :=
      (norm_add_le _ _).trans (by simp [norm_inv, hz1]; norm_num)
    have h9503 : ‖(9503 : ℂ)‖ = 9503 := by norm_num
    linarith
  · rw [det_tridiagSymbol_sub hk a b c 0 1 one_ne_zero, hprod_c, hprod_b, hg, hraw_g]; norm_num

/-- The quadratic polynomial `A z² + g(μ) z + B` obtained by multiplying `det(f(z) - μ I)` by `z`,
where `A = (-1)^{k+1} ∏ c_i` and `B = (-1)^{k+1} ∏ b_i`. -/
def tridiagQuadPoly {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) : Polynomial ℂ :=
  Polynomial.C ((-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i) * Polynomial.X ^ 2 +
    Polynomial.C ((detConstPoly hk a b c).eval μ) * Polynomial.X +
    Polynomial.C ((-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, b i)

/-- Definitional expansion of `tridiagQuadPoly`. -/
theorem tridiagQuadPoly_def {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) :
    tridiagQuadPoly hk a b c μ =
      Polynomial.C ((-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i) * Polynomial.X ^ 2 +
        Polynomial.C ((detConstPoly hk a b c).eval μ) * Polynomial.X +
        Polynomial.C ((-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, b i) := (rfl)

@[simp] theorem eval_tridiagQuadPoly {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ z : ℂ) :
    (tridiagQuadPoly hk a b c μ).eval z =
      (-1 : ℂ) ^ (k + 1) * (∏ i : Fin k, c i) * z ^ 2 +
        (detConstPoly hk a b c).eval μ * z +
        (-1 : ℂ) ^ (k + 1) * (∏ i : Fin k, b i) := by
  rw [tridiagQuadPoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, mul_assoc]

/-- Clearing the `z⁻¹` denominator: `z * det(f(z) - μ I) = (tridiagQuadPoly hk a b c μ).eval z`
for every `z ≠ 0`. -/
theorem mul_det_tridiagSymbol_sub_eq_eval_tridiagQuadPoly {k : ℕ} (hk : 0 < k)
    (a b c : Fin k → ℂ) (μ z : ℂ) (hz : z ≠ 0) :
    z * (tridiagSymbol hk a b c z - μ • 1).det = (tridiagQuadPoly hk a b c μ).eval z := by
  rw [det_tridiagSymbol_sub hk a b c μ z hz, eval_tridiagQuadPoly]; field_simp [hz]; ring

/-- Double-root discriminant condition: if `(X - C z₀) ^ 2 ∣ tridiagQuadPoly hk a b c μ` for some
`z₀ ≠ 0`, then `g(μ)² - 4 A B = 0`. -/
theorem discriminant_eq_zero_of_dvd_tridiagQuadPoly {k : ℕ} (hk : 0 < k)
    (a b c : Fin k → ℂ) (μ : ℂ)
    (hdouble : ∃ z₀ : ℂ, z₀ ≠ 0 ∧ (Polynomial.X - Polynomial.C z₀) ^ 2 ∣
      tridiagQuadPoly hk a b c μ) :
    (detConstPoly hk a b c).eval μ ^ 2 -
      4 * ((-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i) *
        ((-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, b i) = 0 := by
  obtain ⟨z₀, _, r, hr⟩ := hdouble
  have hQ0 : (tridiagQuadPoly hk a b c μ).eval z₀ = 0 := by rw [hr]; simp
  have hdQ0 : (tridiagQuadPoly hk a b c μ).derivative.eval z₀ = 0 := by
    have hderiv := congrArg Polynomial.derivative hr
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow] at hderiv
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_pow] using congrArg (Polynomial.eval z₀) hderiv
  have hderiv_eval : (tridiagQuadPoly hk a b c μ).derivative.eval z₀ =
      2 * ((-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i) * z₀ + (detConstPoly hk a b c).eval μ := by
    rw [tridiagQuadPoly_def]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_X_pow, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one, Polynomial.derivative_X, mul_one, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, add_zero]; ring
  rw [eval_tridiagQuadPoly] at hQ0; rw [hderiv_eval] at hdQ0
  linear_combination hdQ0 * (2 * ((-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i) * z₀ +
    (detConstPoly hk a b c).eval μ) - 4 * ((-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i) * hQ0

private lemma exists_discPoly_admitsDoubleRoot {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    ∃ D : Polynomial ℂ, D.natDegree = 2 * k ∧ D ≠ 0 ∧
      {μ : ℂ | ∃ z₀ : ℂ, z₀ ≠ 0 ∧
        (Polynomial.X - Polynomial.C z₀) ^ 2 ∣ tridiagQuadPoly hk a b c μ} ⊆
        (D.roots.toFinset : Set ℂ) := by
  let D : Polynomial ℂ := detConstPoly hk a b c ^ 2 -
    Polynomial.C (4 * ((-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i) *
      ((-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, b i))
  have hpow : (detConstPoly hk a b c ^ 2).natDegree = 2 * k := by
    rw [Polynomial.natDegree_pow, natDegree_detConstPoly hk a b c, mul_comm]
  have hlt : (Polynomial.C (4 * ((-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i) *
      ((-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, b i))).natDegree <
      (detConstPoly hk a b c ^ 2).natDegree := by rw [Polynomial.natDegree_C, hpow]; omega
  have hdeg : D.natDegree = 2 * k := by
    dsimp only [D]; rw [sub_eq_add_neg,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hlt), hpow]
  have hne : D ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  refine ⟨D, hdeg, hne, fun μ hμ ↦ ?_⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
  simpa only [D, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C] using
    discriminant_eq_zero_of_dvd_tridiagQuadPoly hk a b c μ hμ

/-- The set of `μ : ℂ` for which `det(f(z) - μ I)` admits a double root `z₀ ≠ 0` is finite. -/
theorem finite_admitsDoubleRoot {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    {μ : ℂ | ∃ z₀ : ℂ, z₀ ≠ 0 ∧
      (Polynomial.X - Polynomial.C z₀) ^ 2 ∣ tridiagQuadPoly hk a b c μ}.Finite := by
  obtain ⟨D, _, _, hsub⟩ := exists_discPoly_admitsDoubleRoot hk a b c
  exact D.roots.toFinset.finite_toSet.subset hsub

/-- **Lemma A.1 double-root bound**: at most `2 * k` values of `μ : ℂ` admit a double root
`z₀ ≠ 0` of `det(f(z) - μ I) = 0`. -/
theorem ncard_admitsDoubleRoot_le {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    {μ : ℂ | ∃ z₀ : ℂ, z₀ ≠ 0 ∧
      (Polynomial.X - Polynomial.C z₀) ^ 2 ∣ tridiagQuadPoly hk a b c μ}.ncard ≤ 2 * k := by
  obtain ⟨D, hdeg, _, hsub⟩ := exists_discPoly_admitsDoubleRoot hk a b c
  calc {μ : ℂ | ∃ z₀ : ℂ, z₀ ≠ 0 ∧
          (Polynomial.X - Polynomial.C z₀) ^ 2 ∣ tridiagQuadPoly hk a b c μ}.ncard
      ≤ (D.roots.toFinset : Set ℂ).ncard := Set.ncard_le_ncard hsub D.roots.toFinset.finite_toSet
    _ = D.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ D.roots.card := Multiset.toFinset_card_le _
    _ ≤ D.natDegree := Polynomial.card_roots' _
    _ = 2 * k := hdeg

/-! ### 3. Winding Characterizations `(2.11)-(2.13)` -/

private def detCircleLoop {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) :
    C(UnitAddCircle, ℂ) :=
  ⟨fun t ↦ (tridiagSymbolCircle hk a b c t - μ • 1).det,
    ((tridiagSymbolCircle hk a b c).continuous.sub continuous_const).matrix_det⟩

private def laurentLoop {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) :
    C(UnitAddCircle, ℂ) :=
  ⟨fun t ↦ (-1 : ℂ) ^ (k + 1) * (∏ i : Fin k, c i) * fourier (T := 1) 1 t +
      (-1 : ℂ) ^ (k + 1) * (∏ i : Fin k, b i) * (fourier (T := 1) 1 t)⁻¹ +
      (detConstPoly hk a b c).eval μ,
    ((continuous_const.mul (fourier (T := 1) 1).continuous).add
      (continuous_const.mul ((fourier (T := 1) 1).continuous.inv₀
        (TauCeti.fourier_apply_ne_zero (T := 1) 1)))).add continuous_const⟩

private def laurentSubLoop {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) :
    C(UnitAddCircle, ℂ) :=
  ⟨fun t ↦ (-1 : ℂ) ^ (k + 1) * ((∏ i : Fin k, c i) * fourier (T := 1) 1 t +
      (∏ i : Fin k, b i) * fourier (T := 1) (-1) t) - (-(detConstPoly hk a b c).eval μ),
    (continuous_const.mul ((continuous_const.mul (fourier (T := 1) 1).continuous).add
      (continuous_const.mul (fourier (T := 1) (-1)).continuous))).sub continuous_const⟩

private lemma exists_winding_ne_zero_iff_of_eq (φ ψ : C(UnitAddCircle, ℂ))
    (heq : ∀ t : UnitAddCircle, φ t = ψ t) :
    (∃ h : ∀ t, φ t ≠ 0, Toeplitz.unitCircleWinding φ h ≠ 0) ↔
      (∃ h : ∀ t, ψ t ≠ 0, Toeplitz.unitCircleWinding ψ h ≠ 0) :=
  ⟨fun ⟨h, hw⟩ ↦ ⟨fun t ↦ heq t ▸ h t, by rwa [← Toeplitz.unitCircleWinding_congr _ _ heq]⟩,
   fun ⟨h, hw⟩ ↦ ⟨fun t ↦ (heq t).symm ▸ h t, by rwa [Toeplitz.unitCircleWinding_congr _ _ heq]⟩⟩

/-- Pointwise Laurent expansion of `(tridiagSymbolCircle hk a b c t - μ • 1).det` on
`UnitAddCircle`. -/
theorem det_tridiagSymbolCircle_sub {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ)
    (t : UnitAddCircle) :
    (tridiagSymbolCircle hk a b c t - μ • 1).det =
      (-1 : ℂ) ^ (k + 1) * (∏ i : Fin k, c i) * fourier (T := 1) 1 t +
        (-1 : ℂ) ^ (k + 1) * (∏ i : Fin k, b i) * (fourier (T := 1) 1 t)⁻¹ +
        (detConstPoly hk a b c).eval μ := by
  rw [tridiagSymbolCircle_apply]
  exact det_tridiagSymbol_sub hk a b c μ _ (TauCeti.fourier_apply_ne_zero (T := 1) 1 t)

/-- Equivalence `(2.11) ↔ (2.12)` around `0`: `μ ∈ sigmaWind hk a b c` iff the quadratic Laurent
loop `t ↦ A e^{2π i t} + B e^{-2π i t} + g(μ)` is nowhere-vanishing with nonzero winding number
around `0`. -/
theorem mem_sigmaWind_iff_laurent {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) :
    μ ∈ sigmaWind hk a b c ↔
      ∃ h : ∀ t : UnitAddCircle,
        (-1 : ℂ) ^ (k + 1) * (∏ i : Fin k, c i) * fourier (T := 1) 1 t +
          (-1 : ℂ) ^ (k + 1) * (∏ i : Fin k, b i) * (fourier (T := 1) 1 t)⁻¹ +
          (detConstPoly hk a b c).eval μ ≠ 0,
        Toeplitz.unitCircleWinding
          ⟨fun t ↦
            (-1 : ℂ) ^ (k + 1) * (∏ i : Fin k, c i) * fourier (T := 1) 1 t +
              (-1 : ℂ) ^ (k + 1) * (∏ i : Fin k, b i) * (fourier (T := 1) 1 t)⁻¹ +
              (detConstPoly hk a b c).eval μ,
            ((continuous_const.mul (fourier (T := 1) 1).continuous).add
              (continuous_const.mul ((fourier (T := 1) 1).continuous.inv₀
                (TauCeti.fourier_apply_ne_zero (T := 1) 1)))).add continuous_const⟩ h ≠ 0 := by
  rw [mem_sigmaWind_iff]
  exact exists_winding_ne_zero_iff_of_eq (detCircleLoop hk a b c μ) (laurentLoop hk a b c μ)
    (det_tridiagSymbolCircle_sub hk a b c μ)

/-- Equivalence `(2.11) ↔ (2.12)` centered at `-g(μ)` via `Toeplitz.unitCircleWinding`:
`μ ∈ sigmaWind hk a b c` iff `t ↦ (-1)^{k+1} ((∏ c) e^{2π i t} + (∏ b) e^{-2π i t}) - (-g(μ))`
is nowhere-vanishing with nonzero winding number. -/
theorem mem_sigmaWind_iff_laurent_sub {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) :
    μ ∈ sigmaWind hk a b c ↔
      ∃ h : ∀ t : UnitAddCircle,
        (-1 : ℂ) ^ (k + 1) *
            ((∏ i : Fin k, c i) * fourier (T := 1) 1 t +
              (∏ i : Fin k, b i) * fourier (T := 1) (-1) t) -
          (-(detConstPoly hk a b c).eval μ) ≠ 0,
        Toeplitz.unitCircleWinding
          ⟨fun t ↦
            (-1 : ℂ) ^ (k + 1) *
                ((∏ i : Fin k, c i) * fourier (T := 1) 1 t +
                  (∏ i : Fin k, b i) * fourier (T := 1) (-1) t) -
              (-(detConstPoly hk a b c).eval μ),
            (continuous_const.mul ((continuous_const.mul (fourier (T := 1) 1).continuous).add
              (continuous_const.mul (fourier (T := 1) (-1)).continuous))).sub
              continuous_const⟩ h ≠ 0 := by
  rw [mem_sigmaWind_iff_laurent]
  refine exists_winding_ne_zero_iff_of_eq (laurentLoop hk a b c μ) (laurentSubLoop hk a b c μ)
    fun t ↦ ?_
  dsimp only [laurentLoop, laurentSubLoop, ContinuousMap.coe_mk]
  rw [inv_eq_of_mul_eq_one_left (TauCeti.fourier_neg_mul_fourier (T := 1) 1 t)]; ring

/-- Analytic contour-winding equivalence for `(2.11) ↔ (2.12)`: `μ ∈ sigmaWind hk a b c` iff the
curve `θ ↦ (-1)^{k+1} ((∏ c) e^{iθ} + (∏ b) e^{-iθ})` avoids `-g(μ)` on `[0, 2π]` and has
nonzero `TauCeti.Contour.windingNumber` about `-g(μ)`. -/
theorem mem_sigmaWind_iff_contour_windingNumber {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (μ : ℂ) :
    μ ∈ sigmaWind hk a b c ↔
      (∀ θ : ℝ,
        (-1 : ℂ) ^ (k + 1) *
            ((∏ i : Fin k, c i) * Complex.exp ((θ : ℂ) * Complex.I) +
              (∏ i : Fin k, b i) * Complex.exp (-((θ : ℂ) * Complex.I))) ≠
          -(detConstPoly hk a b c).eval μ) ∧
      TauCeti.Contour.windingNumber
          (fun θ : ℝ ↦
            (-1 : ℂ) ^ (k + 1) *
              ((∏ i : Fin k, c i) * Complex.exp ((θ : ℂ) * Complex.I) +
                (∏ i : Fin k, b i) * Complex.exp (-((θ : ℂ) * Complex.I))))
          0 (2 * Real.pi) (-(detConstPoly hk a b c).eval μ) ≠ 0 := by
  let γ : ℝ → ℂ := fun θ ↦
    (-1 : ℂ) ^ (k + 1) *
      ((∏ i : Fin k, c i) * Complex.exp ((θ : ℂ) * Complex.I) +
        (∏ i : Fin k, b i) * Complex.exp (-((θ : ℂ) * Complex.I)))
  let w : ℂ := -(detConstPoly hk a b c).eval μ
  let φ := laurentSubLoop hk a b c μ
  have hγ_diff : ContDiff ℝ 1 γ := contDiff_const.mul
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.mul contDiff_const).neg.cexp))
  have hφγ : ∀ t : ℝ, φ (t : UnitAddCircle) = γ (2 * Real.pi * t) - w := fun t ↦ by
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (t : ℂ) / (1 : ℝ) =
        ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * (t : ℂ) / (1 : ℝ) =
        -(((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    change (-1 : ℂ) ^ (k + 1) *
        ((∏ i : Fin k, c i) * fourier (T := 1) 1 (t : UnitAddCircle) +
          (∏ i : Fin k, b i) * fourier (T := 1) (-1) (t : UnitAddCircle)) - w =
      γ (2 * Real.pi * t) - w
    rw [fourier_coe_apply, fourier_coe_apply, h1, h2]
  have havoid_iff : (∀ t : UnitAddCircle, φ t ≠ 0) ↔ ∀ θ : ℝ, γ θ ≠ w :=
    ⟨fun h θ hθ ↦ by
      have h0 := h ((θ / (2 * Real.pi) : ℝ) : UnitAddCircle)
      rw [hφγ, mul_div_cancel₀ θ (by positivity), hθ, sub_self] at h0; exact h0 rfl,
     fun h t ht ↦ by
      obtain ⟨x, -, rfl⟩ := show t ∈ (fun x : ℝ ↦ (x : UnitAddCircle)) '' Set.Ico 0 (0 + 1) by
        rw [AddCircle.coe_image_Ico_eq (1 : ℝ) 0]; exact Set.mem_univ t
      rw [hφγ, sub_eq_zero] at ht; exact h (2 * Real.pi * x) ht⟩
  rw [mem_sigmaWind_iff_laurent_sub]
  refine ⟨fun ⟨h, hw⟩ ↦ ⟨havoid_iff.mp h, ?_⟩, fun ⟨havoid, hw⟩ ↦ ⟨havoid_iff.mpr havoid, ?_⟩⟩
  · rw [← Toeplitz.unitCircleWinding_eq_contour_windingNumber φ h hγ_diff hφγ]
    exact Int.cast_ne_zero.mpr hw
  · intro h0
    have hwind := Toeplitz.unitCircleWinding_eq_contour_windingNumber φ
      (havoid_iff.mpr havoid) hγ_diff hφγ
    have hφ0 : Toeplitz.unitCircleWinding φ (havoid_iff.mpr havoid) = 0 := by
      simpa [φ, laurentSubLoop] using h0
    rw [hφ0, Int.cast_zero] at hwind; exact hw hwind.symm

/-- **Winding equivalence `(2.11) ↔ (2.13)` for single-valued eigenvalue loops**: if continuous
loops `eig : Fin k → C(UnitAddCircle, ℂ)` factor `det(f(t) - μ' I) = ∏ j, (eig j t - μ')` on
`UnitAddCircle`, then `unitCircleWinding (det(f - μ I)) = ∑ j, unitCircleWinding (eig j - μ)`. -/
theorem unitCircleWinding_det_eq_sum_eigenvalueLoops {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (μ : ℂ) (eig : Fin k → C(UnitAddCircle, ℂ))
    (hfac : ∀ (t : UnitAddCircle) (μ' : ℂ),
      (tridiagSymbolCircle hk a b c t - μ' • 1).det = ∏ j : Fin k, (eig j t - μ'))
    (h : ∀ t : UnitAddCircle, (tridiagSymbolCircle hk a b c t - μ • 1).det ≠ 0) :
    ∃ hlam : ∀ (j : Fin k) (t : UnitAddCircle), eig j t - μ ≠ 0,
      Toeplitz.unitCircleWinding
          ⟨fun t ↦ (tridiagSymbolCircle hk a b c t - μ • 1).det,
            ((tridiagSymbolCircle hk a b c).continuous.sub continuous_const).matrix_det⟩ h =
        ∑ j : Fin k,
          Toeplitz.unitCircleWinding
            ⟨fun t ↦ eig j t - μ, (eig j).continuous.sub continuous_const⟩ (hlam j) := by
  have hlam : ∀ (j : Fin k) (t : UnitAddCircle), eig j t - μ ≠ 0 := fun j t hj ↦
    (h t) (by rw [hfac t μ]; exact Finset.prod_eq_zero (Finset.mem_univ j) hj)
  refine ⟨hlam, ?_⟩
  let φ : Fin k → C(UnitAddCircle, ℂ) :=
    fun j ↦ ⟨fun t ↦ eig j t - μ, (eig j).continuous.sub continuous_const⟩
  have hprod_ne : ∀ t : UnitAddCircle, (∏ j : Fin k, φ j) t ≠ 0 := fun t ↦ by
    have hval : (∏ j : Fin k, φ j) t = ∏ j : Fin k, (eig j t - μ) := by simp [φ]
    rw [hval, ← hfac t μ]; exact h t
  rw [Toeplitz.unitCircleWinding_congr _ hprod_ne fun t ↦ by simpa [φ] using hfac t μ]
  exact Toeplitz.unitCircleWinding_prod Finset.univ φ hlam hprod_ne

/-- **Winding equivalence `(2.11) ↔ (2.13)` for continuous `[0, 1]` eigenvalue branches with
monodromy permutation**: given `branch : Fin k → C(I, ℂ)` and `perm : Equiv.Perm (Fin k)` with
`branch j 1 = branch (perm j) 0` and `det(f(e^{2π i t}) - μ' I) = ∏ j, (branch j t - μ')`, there
exist continuous real argument lifts `θ : Fin k → C(I, ℝ)` whose monodromy jumps
`θ j 1 - θ (perm j) 0` are integer multiples of `2π` and whose total argument increment equals
`2π * unitCircleWinding (det(f - μ I))`. -/
theorem unitCircleWinding_det_eq_sum_eigenvalueBranches {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (μ : ℂ) (branch : Fin k → C(unitInterval, ℂ)) (perm : Equiv.Perm (Fin k))
    (hmono : ∀ j : Fin k, branch j 1 = branch (perm j) 0)
    (hfac : ∀ (t : unitInterval) (μ' : ℂ),
      (tridiagSymbolCircle hk a b c ((t : ℝ) : UnitAddCircle) - μ' • 1).det =
        ∏ j : Fin k, (branch j t - μ'))
    (h : ∀ t : UnitAddCircle, (tridiagSymbolCircle hk a b c t - μ • 1).det ≠ 0) :
    ∃ θ : Fin k → C(unitInterval, ℝ),
      (∀ (j : Fin k) (t : unitInterval),
        branch j t - μ =
          (‖branch j t - μ‖ : ℂ) * Complex.exp ((θ j t : ℂ) * Complex.I)) ∧
      (∀ j : Fin k, ∃ m : ℤ, θ j 1 - θ (perm j) 0 = 2 * Real.pi * (m : ℝ)) ∧
      (∑ j : Fin k, (θ j 1 - θ j 0) =
        2 * Real.pi *
          (Toeplitz.unitCircleWinding
            ⟨fun t ↦ (tridiagSymbolCircle hk a b c t - μ • 1).det,
              ((tridiagSymbolCircle hk a b c).continuous.sub continuous_const).matrix_det⟩ h :
            ℝ)) := by
  have hlam : ∀ (j : Fin k) (t : unitInterval), branch j t - μ ≠ 0 := fun j t hj ↦
    (h ((t : ℝ) : UnitAddCircle)) (by
      rw [hfac t μ]; exact Finset.prod_eq_zero (Finset.mem_univ j) hj)
  have hdiv_norm {z : ℂ} (hz : z ≠ 0) :
      z / (‖z‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 ∧
        z / (‖z‖ : ℂ) = Complex.exp ((Complex.arg z : ℂ) * Complex.I) :=
    ⟨by rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)],
      by rw [div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)), mul_comm,
          Complex.norm_mul_exp_arg_mul_I]⟩
  have hstep : ∀ j : Fin k, ∃ θj : C(unitInterval, ℝ), ∀ t : unitInterval,
      branch j t - μ = (‖branch j t - μ‖ : ℂ) * Complex.exp ((θj t : ℂ) * Complex.I) := by
    intro j
    have hc : Continuous fun t : unitInterval ↦ branch j t - μ :=
      (branch j).continuous.sub continuous_const
    let γ : Path (Circle.exp (Complex.arg (branch j 0 - μ)))
        (Circle.exp (Complex.arg (branch j 1 - μ))) :=
      { toFun := fun t ↦ ⟨(branch j t - μ) / (‖branch j t - μ‖ : ℂ), (hdiv_norm (hlam j t)).1⟩
        continuous_toFun := Continuous.subtype_mk
          (hc.div (Complex.continuous_ofReal.comp hc.norm) fun t ↦
            Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hlam j t))) _
        source' := Circle.ext (by simp [(hdiv_norm (hlam j 0)).2])
        target' := Circle.ext (by simp [(hdiv_norm (hlam j 1)).2]) }
    obtain ⟨θj, hθj⟩ := Circle.exists_lift γ
    refine ⟨θj, fun t ↦ ?_⟩
    have hval := congrArg (Subtype.val : Circle → ℂ) (hθj t)
    have hnorm : (‖branch j t - μ‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hlam j t))
    rw [Circle.coe_exp, show ((γ t : Circle) : ℂ) = (branch j t - μ) / (‖branch j t - μ‖ : ℂ)
      from rfl, eq_div_iff hnorm, mul_comm] at hval; exact hval.symm
  choose θ hθ_lift using hstep
  have hm_exists : ∀ j : Fin k, ∃ m : ℤ, θ j 1 - θ (perm j) 0 = 2 * Real.pi * (m : ℝ) := by
    intro j
    have hnorm : (‖branch (perm j) 0 - μ‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hlam (perm j) 0))
    have h1' : (‖branch (perm j) 0 - μ‖ : ℂ) * Complex.exp ((θ j 1 : ℂ) * Complex.I) =
        (‖branch (perm j) 0 - μ‖ : ℂ) * Complex.exp ((θ (perm j) 0 : ℂ) * Complex.I) := by
      rw [← hθ_lift (perm j) 0, ← hmono j]; exact (hθ_lift j 1).symm
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp
      (Circle.ext (by simpa [Circle.coe_exp] using mul_left_cancel₀ hnorm h1'))
    exact ⟨m, by linarith⟩
  choose m hm using hm_exists
  let Θ : ℝ → ℝ := fun t ↦ ∑ j : Fin k, θ j (Set.projIcc 0 1 zero_le_one t)
  have hΘ_cont : ContinuousOn Θ (Set.Icc 0 1) :=
    Continuous.continuousOn (by fun_prop)
  have hΘ_lift : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (tridiagSymbolCircle hk a b c (t : UnitAddCircle) - μ • 1).det =
        (‖(tridiagSymbolCircle hk a b c (t : UnitAddCircle) - μ • 1).det‖ : ℂ) *
          Complex.exp ((Θ t : ℂ) * Complex.I) := fun t ht ↦ by
    let ti : unitInterval := ⟨t, ht⟩; rw [hfac ti μ]
    have hprod_eq : ∏ j : Fin k, (branch j ti - μ) =
        (∏ j : Fin k, (‖branch j ti - μ‖ : ℂ)) *
          ∏ j : Fin k, Complex.exp ((θ j ti : ℂ) * Complex.I) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ hθ_lift j ti
    have hexp_sum : ∏ j : Fin k, Complex.exp ((θ j ti : ℂ) * Complex.I) =
        Complex.exp ((Θ t : ℂ) * Complex.I) := by
      rw [← Complex.exp_sum]; congr 1
      simp only [Θ, Set.projIcc_of_mem zero_le_one ht, ti, Complex.ofReal_sum, Finset.sum_mul]
    rw [hprod_eq]
    have hnorm_prod : ‖(∏ j : Fin k, (‖branch j ti - μ‖ : ℂ)) *
        ∏ j : Fin k, Complex.exp ((θ j ti : ℂ) * Complex.I)‖ =
        ∏ j : Fin k, ‖branch j ti - μ‖ := by
      rw [norm_mul, norm_prod, norm_prod,
        Finset.prod_eq_one fun j _ ↦ Complex.norm_exp_ofReal_mul_I (θ j ti), mul_one]
      exact Finset.prod_congr rfl fun j _ ↦ by simp
    rw [hnorm_prod, Complex.ofReal_prod, hexp_sum]
  have hΘ_sub : Θ 1 - Θ 0 = 2 * Real.pi * ((∑ j : Fin k, m j : ℤ) : ℝ) := by
    calc Θ 1 - Θ 0 = ∑ j : Fin k, θ j 1 - ∑ j : Fin k, θ j 0 := by
          simp only [Θ, Set.projIcc_of_mem zero_le_one (Set.right_mem_Icc.mpr zero_le_one),
            Set.projIcc_of_mem zero_le_one (Set.left_mem_Icc.mpr zero_le_one)]; rfl
      _ = ∑ j : Fin k, θ j 1 - ∑ j : Fin k, θ (perm j) 0 := by
          rw [(Equiv.sum_comp perm fun j ↦ θ j 0).symm]
      _ = ∑ j : Fin k, (θ j 1 - θ (perm j) 0) := by rw [Finset.sum_sub_distrib]
      _ = 2 * Real.pi * ((∑ j : Fin k, m j : ℤ) : ℝ) := by
          simp_rw [hm, ← Finset.mul_sum]; push_cast; rfl
  have hwind := Toeplitz.unitCircleWinding_eq_of_argLift (detCircleLoop hk a b c μ) h hΘ_cont
    hΘ_lift hΘ_sub
  refine ⟨θ, hθ_lift, fun j ↦ ⟨m j, hm j⟩, ?_⟩
  have hwind' : Toeplitz.unitCircleWinding
      ⟨fun t ↦ (tridiagSymbolCircle hk a b c t - μ • 1).det,
        ((tridiagSymbolCircle hk a b c).continuous.sub continuous_const).matrix_det⟩ h =
      ∑ j : Fin k, m j := hwind
  rw [hwind', ← hΘ_sub]; simp [Θ, Finset.sum_sub_distrib]

/-! ### 4. Argument-Principle Root Localization on `|z| = R` and Compactness -/

/-- When `∏ b_i ≠ 0` and `∏ c_i ≠ 0`, `det(f(z) - μ I)` factors over `ℂ \ {0}` as
`A z⁻¹ (z - z₁) (z - z₂)` with nonzero roots `z₁, z₂ : ℂ` and `A = (-1)^{k+1} ∏ c_i`. -/
theorem exists_tridiagQuad_roots {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ)
    (hb : ∏ i : Fin k, b i ≠ 0) (hc : ∏ i : Fin k, c i ≠ 0) :
    ∃ z₁ z₂ : ℂ, z₁ ≠ 0 ∧ z₂ ≠ 0 ∧
      ∀ z : ℂ, z ≠ 0 →
        (tridiagSymbol hk a b c z - μ • 1).det =
          ((-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i) * z⁻¹ * (z - z₁) * (z - z₂) := by
  let A : ℂ := (-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i
  let B : ℂ := (-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, b i
  let g : ℂ := (detConstPoly hk a b c).eval μ
  have hA : A ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hc
  have hB : B ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hb
  let Q : Polynomial ℂ := tridiagQuadPoly hk a b c μ
  have hQ_deg : Q.natDegree = 2 := by
    have hlt : (Polynomial.C g * Polynomial.X + Polynomial.C B).natDegree <
        (Polynomial.C A * Polynomial.X ^ 2).natDegree := by
      rw [Polynomial.natDegree_C_mul_X_pow 2 A hA]
      refine (Polynomial.natDegree_add_le _ _).trans_lt ?_
      have h1 : (Polynomial.C g * Polynomial.X).natDegree ≤ 1 :=
        Polynomial.natDegree_mul_le.trans (by simp)
      have h0 : (Polynomial.C B).natDegree = 0 := Polynomial.natDegree_C B
      omega
    rw [show Q = Polynomial.C A * Polynomial.X ^ 2 +
          (Polynomial.C g * Polynomial.X + Polynomial.C B) by
          dsimp only [Q]; rw [tridiagQuadPoly_def]; ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
      Polynomial.natDegree_C_mul_X_pow 2 A hA]
  obtain ⟨z₁, hz₁_root⟩ := IsAlgClosed.exists_root Q (fun hd ↦ by
    have : Q.natDegree = 0 := by rw [Polynomial.natDegree, hd]; rfl
    omega)
  have hQ_z₁ : A * z₁ ^ 2 + g * z₁ + B = 0 := by simpa [Q, A, B, g] using hz₁_root
  let z₂ : ℂ := -g / A - z₁
  have hz₁z₂ : A * z₁ * z₂ = B := by
    have h1 : A * z₁ * z₂ = -(A * z₁ ^ 2 + g * z₁) := by dsimp only [z₂]; field_simp [hA]; ring
    linear_combination h1 - hQ_z₁
  refine ⟨z₁, z₂, fun h0 ↦ hB (by simpa [h0] using hz₁z₂.symm),
    fun h0 ↦ hB (by simpa [h0] using hz₁z₂.symm), fun z hz ↦ ?_⟩
  have hmul : z * (tridiagSymbol hk a b c z - μ • 1).det = A * (z - z₁) * (z - z₂) := by
    rw [mul_det_tridiagSymbol_sub_eq_eval_tridiagQuadPoly hk a b c μ z hz, eval_tridiagQuadPoly]
    have hsum : -A * (z₁ + z₂) = g := by dsimp only [z₂]; field_simp [hA]; ring
    calc (-1 : ℂ) ^ (k + 1) * (∏ i : Fin k, c i) * z ^ 2 + g * z +
          (-1 : ℂ) ^ (k + 1) * (∏ i : Fin k, b i)
        = A * z ^ 2 + (-A * (z₁ + z₂)) * z + A * z₁ * z₂ := by rw [hsum, hz₁z₂]
      _ = A * (z - z₁) * (z - z₂) := by ring
  calc (tridiagSymbol hk a b c z - μ • 1).det
      = z⁻¹ * (z * (tridiagSymbol hk a b c z - μ • 1).det) := by
          rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    _ = A * z⁻¹ * (z - z₁) * (z - z₂) := by rw [hmul]; ring

private lemma unitCircleWinding_tridiagSymbolScaledCircle_eq {k : ℕ} (hk : 0 < k)
    (a b c : Fin k → ℂ) {μ z₁ z₂ : ℂ} {R : ℝ} (hR : 0 < R) (hc : ∏ i : Fin k, c i ≠ 0)
    (hfac : ∀ z : ℂ, z ≠ 0 →
      (tridiagSymbol hk a b c z - μ • 1).det =
        ((-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i) * z⁻¹ * (z - z₁) * (z - z₂))
    (h : ∀ t : UnitAddCircle, (tridiagSymbolScaledCircle hk a b c R t - μ • 1).det ≠ 0) :
    ‖z₁‖ ≠ R ∧ ‖z₂‖ ≠ R ∧
      Toeplitz.unitCircleWinding
        ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c R t - μ • 1).det,
          ((tridiagSymbolScaledCircle hk a b c R).continuous.sub continuous_const).matrix_det⟩ h =
        (if ‖z₁‖ < R then (1 : ℤ) else 0) + (if ‖z₂‖ < R then 1 else 0) - 1 := by
  let A : ℂ := (-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i
  let B : ℂ := (-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, b i
  have hA : A ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hc
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have havoid (w : ℂ) (hw : ‖w‖ = R)
      (hw_zero : ∀ z ≠ 0, z = w → (tridiagSymbol hk a b c z - μ • 1).det = 0) : False := by
    have hnorm1 : ‖w / (R : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, hw, div_self hR.ne']
    let x : ℝ := Complex.arg (w / (R : ℂ)) / (2 * Real.pi)
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hft : fourier (T := 1) 1 (x : UnitAddCircle) = w / (R : ℂ) := by
      rw [fourier_coe_apply, show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) /
          (1 : ℝ) = (Complex.arg (w / (R : ℂ)) : ℂ) * Complex.I by
        simp only [x, Int.cast_one, mul_one, Complex.ofReal_one, div_one, Complex.ofReal_div,
          Complex.ofReal_mul, Complex.ofReal_ofNat]; field_simp [hpi]]
      have hp := Complex.norm_mul_exp_arg_mul_I (w / (R : ℂ))
      rwa [hnorm1, Complex.ofReal_one, one_mul] at hp
    have hRt : (R : ℂ) * fourier (T := 1) 1 (x : UnitAddCircle) = w := by
      rw [hft, mul_div_cancel₀ w hRc]
    exact h (x : UnitAddCircle) (by
      simpa [tridiagSymbolScaledCircle_apply] using
        hw_zero _ (hRt.symm ▸ norm_pos_iff.mp (hw.symm ▸ hR)) hRt)
  have hz₁ : ‖z₁‖ ≠ R := fun heq ↦ havoid z₁ heq fun z hz hzw ↦ by
    rw [hfac z hz, hzw, sub_self, mul_zero, zero_mul]
  have hz₂ : ‖z₂‖ ≠ R := fun heq ↦ havoid z₂ heq fun z hz hzw ↦ by
    rw [hfac z hz, hzw, sub_self, mul_zero]
  have hfac' : ∀ z : ℂ, z ≠ 0 →
      A * z + B * z⁻¹ + (detConstPoly hk a b c).eval μ = A * z⁻¹ * (z - z₁) * (z - z₂) :=
    fun z hz ↦ by rw [← det_tridiagSymbol_sub hk a b c μ z hz]; exact hfac z hz
  have hψ_eq : ∀ t : UnitAddCircle,
      (tridiagSymbolScaledCircle hk a b c R t - μ • 1).det =
        A * ((R : ℂ) * fourier (T := 1) 1 t) +
          B * ((R : ℂ) * fourier (T := 1) 1 t)⁻¹ + (detConstPoly hk a b c).eval μ := fun t ↦ by
    rw [tridiagSymbolScaledCircle_apply]
    exact det_tridiagSymbol_sub hk a b c μ _
      (mul_ne_zero hRc (TauCeti.fourier_apply_ne_zero (T := 1) 1 t))
  exact ⟨hz₁, hz₂, Toeplitz.unitCircleWinding_laurentQuad hR hA hfac' hz₁ hz₂ _ hψ_eq h⟩

/-- **Argument Principle for `Ω_r` (`0 < wind`) on `|z| = R`**: if `∏ c_i ≠ 0`, `0 < R`, and
`det(f(z) - μ I) = A z⁻¹ (z - z₁) (z - z₂)` has positive winding number on `|z| = R`, then
both roots satisfy `‖z₁‖ < R` and `‖z₂‖ < R`. -/
theorem norm_roots_lt_of_unitCircleWinding_pos_scaled {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    {μ z₁ z₂ : ℂ} {R : ℝ} (hR : 0 < R) (hc : ∏ i : Fin k, c i ≠ 0)
    (hfac : ∀ z : ℂ, z ≠ 0 →
      (tridiagSymbol hk a b c z - μ • 1).det =
        ((-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i) * z⁻¹ * (z - z₁) * (z - z₂))
    (h : ∀ t : UnitAddCircle, (tridiagSymbolScaledCircle hk a b c R t - μ • 1).det ≠ 0)
    (hpos : 0 < Toeplitz.unitCircleWinding
      ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c R t - μ • 1).det,
        ((tridiagSymbolScaledCircle hk a b c R).continuous.sub continuous_const).matrix_det⟩ h) :
    ‖z₁‖ < R ∧ ‖z₂‖ < R := by
  obtain ⟨_, _, hwind⟩ := unitCircleWinding_tridiagSymbolScaledCircle_eq hk a b c hR hc hfac h
  rw [hwind] at hpos; by_cases h1 : ‖z₁‖ < R <;> by_cases h2 : ‖z₂‖ < R <;> simp [h1, h2] at hpos
  exact ⟨h1, h2⟩

/-- **Argument Principle for `Ω^R` (`wind < 0`) on `|z| = R`**: if `∏ c_i ≠ 0`, `0 < R`, and
`det(f(z) - μ I) = A z⁻¹ (z - z₁) (z - z₂)` has negative winding number on `|z| = R`, then both
roots satisfy `R < ‖z₁‖` and `R < ‖z₂‖`. -/
theorem norm_roots_gt_of_unitCircleWinding_neg_scaled {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    {μ z₁ z₂ : ℂ} {R : ℝ} (hR : 0 < R) (hc : ∏ i : Fin k, c i ≠ 0)
    (hfac : ∀ z : ℂ, z ≠ 0 →
      (tridiagSymbol hk a b c z - μ • 1).det =
        ((-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i) * z⁻¹ * (z - z₁) * (z - z₂))
    (h : ∀ t : UnitAddCircle, (tridiagSymbolScaledCircle hk a b c R t - μ • 1).det ≠ 0)
    (hneg : Toeplitz.unitCircleWinding
      ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c R t - μ • 1).det,
        ((tridiagSymbolScaledCircle hk a b c R).continuous.sub continuous_const).matrix_det⟩ h <
      0) :
    R < ‖z₁‖ ∧ R < ‖z₂‖ := by
  obtain ⟨hz₁, hz₂, hwind⟩ := unitCircleWinding_tridiagSymbolScaledCircle_eq hk a b c hR hc hfac h
  rw [hwind] at hneg; by_cases h1 : ‖z₁‖ < R <;> by_cases h2 : ‖z₂‖ < R <;> simp [h1, h2] at hneg
  exact ⟨lt_of_le_of_ne (not_lt.mp h1) hz₁.symm, lt_of_le_of_ne (not_lt.mp h2) hz₂.symm⟩

/-- Every `μ ∈ omegaLower hk a b c r` (for `0 < r`, `∏ b ≠ 0`, `∏ c ≠ 0`) admits two nonzero
roots `z₁, z₂` of `det(f(z) - μ I) = 0` inside the open disk `‖z_j‖ < r`. -/
theorem exists_roots_norm_lt_of_mem_omegaLower {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    {r : ℝ} (hr : 0 < r) (hb : ∏ i : Fin k, b i ≠ 0) (hc : ∏ i : Fin k, c i ≠ 0)
    {μ : ℂ} (hμ : μ ∈ omegaLower hk a b c r) :
    ∃ z₁ z₂ : ℂ, z₁ ≠ 0 ∧ z₂ ≠ 0 ∧ ‖z₁‖ < r ∧ ‖z₂‖ < r ∧
      ∀ z : ℂ, z ≠ 0 →
        (tridiagSymbol hk a b c z - μ • 1).det =
          ((-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i) * z⁻¹ * (z - z₁) * (z - z₂) := by
  obtain ⟨h, hpos⟩ := (mem_omegaLower_iff).mp hμ
  obtain ⟨z₁, z₂, hz₁, hz₂, hfac⟩ := exists_tridiagQuad_roots hk a b c μ hb hc
  obtain ⟨h1, h2⟩ := norm_roots_lt_of_unitCircleWinding_pos_scaled hk a b c hr hc hfac h hpos
  exact ⟨z₁, z₂, hz₁, hz₂, h1, h2, hfac⟩

/-- Every `μ ∈ omegaUpper hk a b c R` (for `0 < R`, `∏ b ≠ 0`, `∏ c ≠ 0`) admits two nonzero
roots `z₁, z₂` of `det(f(z) - μ I) = 0` outside the closed disk `R < ‖z_j‖`. -/
theorem exists_roots_norm_gt_of_mem_omegaUpper {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    {R : ℝ} (hR : 0 < R) (hb : ∏ i : Fin k, b i ≠ 0) (hc : ∏ i : Fin k, c i ≠ 0)
    {μ : ℂ} (hμ : μ ∈ omegaUpper hk a b c R) :
    ∃ z₁ z₂ : ℂ, z₁ ≠ 0 ∧ z₂ ≠ 0 ∧ R < ‖z₁‖ ∧ R < ‖z₂‖ ∧
      ∀ z : ℂ, z ≠ 0 →
        (tridiagSymbol hk a b c z - μ • 1).det =
          ((-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i) * z⁻¹ * (z - z₁) * (z - z₂) := by
  obtain ⟨h, hneg⟩ := (mem_omegaUpper_iff).mp hμ
  obtain ⟨z₁, z₂, hz₁, hz₂, hfac⟩ := exists_tridiagQuad_roots hk a b c μ hb hc
  obtain ⟨h1, h2⟩ := norm_roots_gt_of_unitCircleWinding_neg_scaled hk a b c hR hc hfac h hneg
  exact ⟨z₁, z₂, hz₁, hz₂, h1, h2, hfac⟩

/-- `sigmaWind` equals `omegaLower ... 1 ∪ omegaUpper ... 1`. -/
theorem sigmaWind_eq_omegaLower_union_omegaUpper {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    sigmaWind hk a b c = omegaLower hk a b c 1 ∪ omegaUpper hk a b c 1 := by
  ext μ; simp only [mem_sigmaWind_iff, mem_union, mem_omegaLower_iff, mem_omegaUpper_iff,
    tridiagSymbolScaledCircle_one]
  exact ⟨fun ⟨h, hw⟩ ↦ (lt_or_gt_of_ne hw).elim (fun hlt ↦ Or.inr ⟨h, hlt⟩)
      (fun hgt ↦ Or.inl ⟨h, hgt⟩),
    fun h ↦ h.elim (fun ⟨h, hpos⟩ ↦ ⟨h, hpos.ne'⟩) (fun ⟨h, hneg⟩ ↦ ⟨h, hneg.ne⟩)⟩

private lemma exists_radius_unitCircleWinding_scaled_eq_zero {k : ℕ} (hk : 0 < k)
    (a b c : Fin k → ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ M : ℝ, ∀ μ : ℂ, μ ∉ Metric.closedBall (0 : ℂ) M →
      ∀ h : ∀ t : UnitAddCircle, (tridiagSymbolScaledCircle hk a b c r t - μ • 1).det ≠ 0,
        Toeplitz.unitCircleWinding
          ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c r t - μ • 1).det,
            ((tridiagSymbolScaledCircle hk a b c r).continuous.sub
              continuous_const).matrix_det⟩ h = 0 := by
  let A : ℂ := (-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i
  let B : ℂ := (-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, b i
  let C₀ : ℝ := ‖A‖ * r + ‖B‖ * r⁻¹
  have hdeg : 0 < (detConstPoly hk a b c).degree := by
    rw [Polynomial.degree_eq_natDegree (detConstPoly_ne_zero hk a b c),
      natDegree_detConstPoly hk a b c]; exact Nat.cast_pos.mpr hk
  obtain ⟨K, hK_compact, hK⟩ := Filter.mem_cocompact.mp (Filter.tendsto_atTop.mp
    (Polynomial.tendsto_norm_atTop (detConstPoly hk a b c) hdeg tendsto_norm_cocompact_atTop)
    (C₀ + 1))
  obtain ⟨M, hKM⟩ := hK_compact.isBounded.subset_closedBall 0
  refine ⟨M, fun μ hμ h ↦ ?_⟩
  have hg_big : C₀ + 1 ≤ ‖(detConstPoly hk a b c).eval μ‖ := hK fun hmem ↦ hμ (hKM hmem)
  have hg_ne : (detConstPoly hk a b c).eval μ ≠ 0 := by
    have hC₀ : 0 ≤ C₀ := by positivity
    exact norm_pos_iff.mp (by linarith)
  let zLoop : UnitAddCircle → ℂ := fun t ↦ (r : ℂ) * fourier (T := 1) 1 t
  have hRc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hzLoop_ne (t : UnitAddCircle) : zLoop t ≠ 0 :=
    mul_ne_zero hRc (TauCeti.fourier_apply_ne_zero (T := 1) 1 t)
  have hzLoop_norm (t : UnitAddCircle) : ‖zLoop t‖ = r := by
    obtain ⟨x, -, rfl⟩ := show t ∈ (fun x : ℝ ↦ (x : UnitAddCircle)) '' Set.Ico 0 (0 + 1) by
      rw [AddCircle.coe_image_Ico_eq (1 : ℝ) 0]; exact Set.mem_univ t
    have harg : (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) / (1 : ℝ)) =
        ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [zLoop, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, fourier_coe_apply,
      harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  let rem : UnitAddCircle → ℂ := fun t ↦ A * zLoop t + B * (zLoop t)⁻¹
  have hrem_cont : Continuous rem :=
    (continuous_const.mul (continuous_const.mul (fourier (T := 1) 1).continuous)).add
      (continuous_const.mul ((continuous_const.mul (fourier (T := 1) 1).continuous).inv₀
        hzLoop_ne))
  have hrem_bound (t : UnitAddCircle) : ‖rem t‖ ≤ C₀ := by
    calc ‖A * zLoop t + B * (zLoop t)⁻¹‖
        ≤ ‖A * zLoop t‖ + ‖B * (zLoop t)⁻¹‖ := norm_add_le _ _
      _ = C₀ := by simp only [norm_mul, norm_inv, hzLoop_norm t]; rfl
  let H : C(unitInterval × UnitAddCircle, ℂ) :=
    ⟨fun p ↦ (detConstPoly hk a b c).eval μ + ((p.1 : ℝ) : ℂ) * rem p.2,
      continuous_const.add
        ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
          (hrem_cont.comp continuous_snd))⟩
  have hH : ∀ p : unitInterval × UnitAddCircle, H p ≠ 0 := fun p hp ↦ by
    have hnorm := congrArg Norm.norm (eq_neg_of_add_eq_zero_left hp)
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg p.1.2.1] at hnorm
    have hle : (p.1 : ℝ) * ‖rem p.2‖ ≤ 1 * C₀ :=
      mul_le_mul p.1.2.2 (hrem_bound p.2) (norm_nonneg _) zero_le_one
    linarith
  have h0 : Toeplitz.unitCircleWinding (H.curry 0) (fun t ↦ by simpa using hH (0, t)) = 0 := by
    rw [Toeplitz.unitCircleWinding_congr
      (φ := H.curry 0) (ψ := ContinuousMap.const UnitAddCircle ((detConstPoly hk a b c).eval μ))
      (fun t ↦ by simpa using hH (0, t)) (fun _ ↦ hg_ne) fun t ↦ by simp [H],
      Toeplitz.unitCircleWinding_const hg_ne]
  have h1 : Toeplitz.unitCircleWinding (H.curry 1) (fun t ↦ by simpa using hH (1, t)) =
      Toeplitz.unitCircleWinding
        ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c r t - μ • 1).det,
          ((tridiagSymbolScaledCircle hk a b c r).continuous.sub
            continuous_const).matrix_det⟩ h := by
    refine Toeplitz.unitCircleWinding_congr _ _ fun t ↦ ?_
    simp only [ContinuousMap.curry_apply, ContinuousMap.coe_mk, H, Set.Icc.coe_one,
      Complex.ofReal_one, one_mul, rem, tridiagSymbolScaledCircle_apply]
    rw [det_tridiagSymbol_sub hk a b c μ _ (hzLoop_ne t)]; ring
  rw [← h1, ← Toeplitz.unitCircleWinding_eq_of_homotopy H hH, h0]

private lemma isCompact_closure_of_winding_subset {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    {r : ℝ} (hr : 0 < r) (S : Set ℂ)
    (hS : ∀ μ ∈ S, ∃ h : ∀ t, (tridiagSymbolScaledCircle hk a b c r t - μ • 1).det ≠ 0,
      Toeplitz.unitCircleWinding
        ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c r t - μ • 1).det,
          ((tridiagSymbolScaledCircle hk a b c r).continuous.sub
            continuous_const).matrix_det⟩ h ≠ 0) :
    IsCompact (closure S) := by
  obtain ⟨M, hM⟩ := exists_radius_unitCircleWinding_scaled_eq_zero hk a b c hr
  have hsub : S ⊆ Metric.closedBall (0 : ℂ) M := fun μ hμ ↦ by
    by_contra hnot; obtain ⟨h, hne⟩ := hS μ hμ; exact hne (hM μ hnot h)
  exact (isCompact_closedBall (0 : ℂ) M).of_isClosed_subset isClosed_closure
    (closure_minimal hsub Metric.isClosed_closedBall)

/-- For arbitrary `a, b, c : Fin k → ℂ` and `0 < r`, `closure (omegaLower hk a b c r)` is
compact in `ℂ`. -/
theorem isCompact_closure_omegaLower {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    {r : ℝ} (hr : 0 < r) : IsCompact (closure (omegaLower hk a b c r)) :=
  isCompact_closure_of_winding_subset hk a b c hr _ fun _ hμ ↦
    let ⟨h, hp⟩ := (mem_omegaLower_iff).mp hμ; ⟨h, hp.ne'⟩

/-- For arbitrary `a, b, c : Fin k → ℂ` and `0 < R`, `closure (omegaUpper hk a b c R)` is
compact in `ℂ`. -/
theorem isCompact_closure_omegaUpper {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    {R : ℝ} (hR : 0 < R) : IsCompact (closure (omegaUpper hk a b c R)) :=
  isCompact_closure_of_winding_subset hk a b c hR _ fun _ hμ ↦
    let ⟨h, hn⟩ := (mem_omegaUpper_iff).mp hμ; ⟨h, hn.ne⟩

/-- For arbitrary `a, b, c : Fin k → ℂ`, `closure (sigmaWind hk a b c)` is compact in `ℂ`. -/
theorem isCompact_closure_sigmaWind {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    IsCompact (closure (sigmaWind hk a b c)) := by
  rw [sigmaWind_eq_omegaLower_union_omegaUpper, closure_union]
  exact (isCompact_closure_omegaLower hk a b c one_pos).union
    (isCompact_closure_omegaUpper hk a b c one_pos)

end Papers.arxiv_2401_12626
end
