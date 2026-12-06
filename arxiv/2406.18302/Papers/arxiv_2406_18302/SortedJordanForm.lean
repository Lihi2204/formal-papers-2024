module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Duc Anh, "Rank of the derivative of
   the projection to symmetrized polydisc", arXiv:2406.18302 (v1),
   https://arxiv.org/abs/2406.18302v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18302.Defs
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic

import PaperLib.LinearAlgebra.Charpoly.Minpoly
import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Sorted Jordan Normal Form, Eigenvalue Multiplicities, and Minimal Polynomial Degree

Formalizes Section 2.3 (sorted Jordan normal form per eigenvalue and block-boundary indices) and
the minimal-polynomial degree formula of Section 2.4 in Tran Duc Anh, *Rank of the derivative of
the projection to symmetrized polydisc* (`arXiv:2406.18302v1`, lines 155–177):

1. **Grouped and sorted Jordan normal form**:
   `bigJordanBlock`, `groupedJordanMatrix`, `blockStart`, `F0Lambda`, `dLambda`, the superdiagonal
   zero characterization `mem_F0Lambda_iff_superdiag_eq_zero`, the threshold equivalence
   `dLambda_ge_two_iff`, and existence `exists_sorted_jordan_form`.
2. **Characteristic polynomial, spectrum, and minimal polynomial**:
   `charpoly_groupedJordanMatrix`, `rootMultiplicity_charpoly_eq_sum_blk` (identifying `m_λ` with
   algebraic multiplicity), `spectrum_eq_range_of_isSimilar_groupedJordanMatrix`,
   `minpoly_eq_prod_X_sub_pow_maxBlock`, and `natDegree_minpoly_eq_sum_maxBlock`
   (`m = ∑_{λ ∈ Sp(B)} s_λ`).

## Main declarations

* `Papers.arxiv_2406_18302.bigJordanBlock`,
  `Papers.arxiv_2406_18302.groupedJordanMatrix`,
  `Papers.arxiv_2406_18302.blockStart`, `Papers.arxiv_2406_18302.F0Lambda`,
  `Papers.arxiv_2406_18302.dLambda`.
* `Papers.arxiv_2406_18302.mem_F0Lambda_iff_superdiag_eq_zero`,
  `Papers.arxiv_2406_18302.dLambda_ge_two_iff`,
  `Papers.arxiv_2406_18302.exists_sorted_jordan_form`.
* `Papers.arxiv_2406_18302.charpoly_groupedJordanMatrix`,
  `Papers.arxiv_2406_18302.rootMultiplicity_charpoly_eq_sum_blk`,
  `Papers.arxiv_2406_18302.spectrum_eq_range_of_isSimilar_groupedJordanMatrix`,
  `Papers.arxiv_2406_18302.minpoly_eq_prod_X_sub_pow_maxBlock`,
  `Papers.arxiv_2406_18302.natDegree_minpoly_eq_sum_maxBlock`.

## Source correspondence

* Section 2.3 (`main.tex`, lines 155–170):
  `bigJordanBlock`, `groupedJordanMatrix`, `F0Lambda`, `dLambda`,
  `mem_F0Lambda_iff_superdiag_eq_zero`, `exists_sorted_jordan_form`,
  `rootMultiplicity_charpoly_eq_sum_blk`.
* Section 2.4 (`main.tex`, lines 177, 189–191):
  `spectrum_eq_range_of_isSimilar_groupedJordanMatrix`, `natDegree_minpoly_eq_sum_maxBlock`,
  `dLambda_ge_two_iff`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2406_18302

open scoped Matrix BigOperators

/-! ### 1. Grouped Jordan matrices and block-start index sets -/

section GroupedJordanDefs

/-- Big Jordan block for a single eigenvalue `λ` with elementary block sizes `blk : Fin s → ℕ`. -/
def bigJordanBlock {s : ℕ} (lam : ℂ) (blk : Fin s → ℕ) :
    Matrix (Fin (∑ i, blk i)) (Fin (∑ i, blk i)) ℂ :=
  Matrix.jordanNormalMatrix blk (fun _ ↦ lam) rfl

/-- Definitional expansion of `bigJordanBlock`. -/
theorem bigJordanBlock_def {s : ℕ} (lam : ℂ) (blk : Fin s → ℕ) :
    bigJordanBlock lam blk = Matrix.jordanNormalMatrix blk (fun _ ↦ lam) rfl := by rfl

/-- Diagonal elementary block entries of `bigJordanBlock`. -/
theorem bigJordanBlock_apply_same {s : ℕ} (lam : ℂ) (blk : Fin s → ℕ)
    (u : Fin s) (i j : Fin (blk u)) :
    bigJordanBlock lam blk (finSigmaFinEquiv ⟨u, i⟩) (finSigmaFinEquiv ⟨u, j⟩) =
      Matrix.upperJordanBlock (blk u) lam i j := by
  rw [bigJordanBlock_def]
  exact Matrix.jordanNormalMatrix_apply_same blk (fun _ ↦ lam) rfl u i j

/-- Off-diagonal elementary block entries of `bigJordanBlock` vanish. -/
theorem bigJordanBlock_apply_ne {s : ℕ} (lam : ℂ) (blk : Fin s → ℕ)
    {u₁ u₂ : Fin s} (hu : u₁ ≠ u₂) (i : Fin (blk u₁)) (j : Fin (blk u₂)) :
    bigJordanBlock lam blk (finSigmaFinEquiv ⟨u₁, i⟩) (finSigmaFinEquiv ⟨u₂, j⟩) = 0 := by
  rw [bigJordanBlock_def]
  exact Matrix.jordanNormalMatrix_apply_ne blk (fun _ ↦ lam) rfl hu i j

/-- Jordan normal matrix grouped by eigenvalues `Λ : Fin q → ℂ` with block-size families
`blk p : Fin (s p) → ℕ`. -/
def groupedJordanMatrix {q n : ℕ} (Λ : Fin q → ℂ) {s : Fin q → ℕ}
    (blk : ∀ p : Fin q, Fin (s p) → ℕ)
    (hsum : ∑ p : Fin q, ∑ i : Fin (s p), blk p i = n) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.sigmaBlockDiag (fun p ↦ ∑ i, blk p i) hsum (fun p ↦ bigJordanBlock (Λ p) (blk p))

/-- Definitional expansion of `groupedJordanMatrix`. -/
theorem groupedJordanMatrix_def {q n : ℕ} (Λ : Fin q → ℂ) {s : Fin q → ℕ}
    (blk : ∀ p : Fin q, Fin (s p) → ℕ)
    (hsum : ∑ p : Fin q, ∑ i : Fin (s p), blk p i = n) :
    groupedJordanMatrix Λ blk hsum =
      Matrix.sigmaBlockDiag (fun p ↦ ∑ i, blk p i) hsum
        (fun p ↦ bigJordanBlock (Λ p) (blk p)) := by rfl

/-- Diagonal eigenvalue-block entries of `groupedJordanMatrix`. -/
theorem groupedJordanMatrix_apply_same {q n : ℕ} (Λ : Fin q → ℂ) {s : Fin q → ℕ}
    (blk : ∀ p : Fin q, Fin (s p) → ℕ)
    (hsum : ∑ p : Fin q, ∑ i : Fin (s p), blk p i = n)
    (p : Fin q) (a b : Fin (∑ i, blk p i)) :
    groupedJordanMatrix Λ blk hsum
        ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨p, a⟩)
        ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨p, b⟩) =
      bigJordanBlock (Λ p) (blk p) a b := by
  rw [groupedJordanMatrix_def]
  exact Matrix.sigmaBlockDiag_apply_same (fun p' ↦ ∑ i, blk p' i) hsum
    (fun p' ↦ bigJordanBlock (Λ p') (blk p')) p a b

/-- Off-diagonal eigenvalue-block entries of `groupedJordanMatrix` vanish. -/
theorem groupedJordanMatrix_apply_ne {q n : ℕ} (Λ : Fin q → ℂ) {s : Fin q → ℕ}
    (blk : ∀ p : Fin q, Fin (s p) → ℕ)
    (hsum : ∑ p : Fin q, ∑ i : Fin (s p), blk p i = n)
    {p₁ p₂ : Fin q} (hp : p₁ ≠ p₂) (a : Fin (∑ i, blk p₁ i)) (b : Fin (∑ i, blk p₂ i)) :
    groupedJordanMatrix Λ blk hsum
        ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨p₁, a⟩)
        ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨p₂, b⟩) = 0 := by
  rw [groupedJordanMatrix_def]
  exact Matrix.sigmaBlockDiag_apply_ne (fun p' ↦ ∑ i, blk p' i) hsum
    (fun p' ↦ bigJordanBlock (Λ p') (blk p')) hp a b

/-- One-based starting position `b_u` of the `u`-th elementary Jordan block in `bigJordanBlock`. -/
def blockStart {s : ℕ} (blk : Fin s → ℕ) (u : Fin s) : ℕ :=
  1 + ∑ t ∈ Finset.univ.filter (· < u), blk t

/-- Definitional expansion of `blockStart`. -/
theorem blockStart_def {s : ℕ} (blk : Fin s → ℕ) (u : Fin s) :
    blockStart blk u = 1 + ∑ t ∈ Finset.univ.filter (· < u), blk t := by rfl

/-- The set `F_0^λ = {1 = b_1 < b_2 < ... < b_s}` of `1`-based positions where `b_{j-1,j} = 0`
in a big Jordan block with block sizes `blk`. -/
def F0Lambda {s : ℕ} (blk : Fin s → ℕ) : Finset ℕ :=
  Finset.univ.image (blockStart blk)

/-- Definitional expansion of `F0Lambda`. -/
theorem F0Lambda_def {s : ℕ} (blk : Fin s → ℕ) :
    F0Lambda blk = Finset.univ.image (blockStart blk) := by rfl

/-- The paper's index count `d_i^λ = 1 + #(F_0^λ ∩ [m_λ - i + 2 .. m_λ])`, using integer bounds
to avoid natural-number underflow for all `i : ℕ`. -/
def dLambda (m : ℕ) (F0 : Finset ℕ) (i : ℕ) : ℕ :=
  1 + (F0.filter fun j : ℕ ↦ (m : ℤ) - (i : ℤ) + 2 ≤ (j : ℤ) ∧ (j : ℤ) ≤ (m : ℤ)).card

/-- Definitional expansion of `dLambda`. -/
theorem dLambda_def (m : ℕ) (F0 : Finset ℕ) (i : ℕ) :
    dLambda m F0 i =
      1 + (F0.filter fun j : ℕ ↦ (m : ℤ) - (i : ℤ) + 2 ≤ (j : ℤ) ∧ (j : ℤ) ≤ (m : ℤ)).card := by
  rfl

/-- `blockStart blk` is strictly monotone when every block size is positive. -/
theorem blockStart_strictMono {s : ℕ} {blk : Fin s → ℕ} (hpos : ∀ i, 0 < blk i) :
    StrictMono (blockStart blk) := by
  intro u v huv
  rw [blockStart_def, blockStart_def]
  have hsub : insert u (Finset.univ.filter (· < u)) ⊆ Finset.univ.filter (· < v) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rcases ht with rfl | ht
    · exact huv
    · exact ht.trans huv
  have hunot : u ∉ Finset.univ.filter (· < u) := by simp
  have hle := Finset.sum_le_sum_of_subset (f := blk) hsub
  rw [Finset.sum_insert hunot] at hle
  have hu := hpos u
  omega

/-- Partition of `∑ t, blk t` at `u₀ : Fin s`. -/
theorem blockStart_add_tail {s : ℕ} (blk : Fin s → ℕ) (u₀ : Fin s) :
    (∑ t ∈ Finset.univ.filter (· < u₀), blk t) +
        ∑ t ∈ Finset.univ.filter (u₀ ≤ ·), blk t =
      ∑ t : Fin s, blk t := by
  have hdisj : Disjoint (Finset.univ.filter (· < u₀)) (Finset.univ.filter (u₀ ≤ ·)) :=
    Finset.disjoint_filter.mpr fun t _ h1 h2 ↦ (not_le.mpr h1) h2
  rw [← Finset.sum_union hdisj]
  congr 1
  ext t
  simp [lt_or_ge]

/-- Each `blockStart blk u` is at most `∑ t, blk t` when block sizes are positive. -/
theorem blockStart_le_sum {s : ℕ} {blk : Fin s → ℕ} (hpos : ∀ i, 0 < blk i) (u : Fin s) :
    blockStart blk u ≤ ∑ t : Fin s, blk t := by
  rw [blockStart_def, ← blockStart_add_tail blk u]
  have hu_mem : u ∈ Finset.univ.filter (u ≤ ·) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have hge : blk u ≤ ∑ t ∈ Finset.univ.filter (u ≤ ·), blk t :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu_mem
  have hu := hpos u
  omega

/-- Membership in `F0Lambda blk` coincides with `1` or vanishing superdiagonal entries
`(j - 2, j - 1)` of `bigJordanBlock lam blk` on `1 ≤ j ≤ ∑ i, blk i`. -/
theorem mem_F0Lambda_iff_superdiag_eq_zero {s : ℕ} (lam : ℂ) {blk : Fin s → ℕ}
    (hpos : ∀ i, 0 < blk i) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ ∑ i, blk i) :
    j ∈ F0Lambda blk ↔
      j = 1 ∨
        ∃ hj2 : 2 ≤ j,
          bigJordanBlock lam blk ⟨j - 2, by omega⟩ ⟨j - 1, by omega⟩ = 0 := by
  have h1 : ∀ u : Fin s, (finSigmaFinEquiv ⟨u, ⟨0, hpos u⟩⟩ : ℕ) + 1 = blockStart blk u := by
    intro u
    rw [blockStart_def, finSigmaFinEquiv_apply]
    have hsum_eq : ∑ i : Fin u.1, blk (Fin.castLE u.2.le i) =
        ∑ t ∈ Finset.univ.filter (· < u), blk t := by
      refine Finset.sum_bij (fun i _ ↦ Fin.castLE u.2.le i) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr i.isLt⟩
      · intro _ _ _ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro t ht
        exact ⟨⟨t.1, Fin.lt_def.mp (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _
        rfl
    rw [hsum_eq]
    dsimp only
    omega
  constructor
  · intro hj
    rw [F0Lambda_def, Finset.mem_image] at hj
    rcases hj with ⟨u, _, rfl⟩
    by_cases hu : u.1 = 0
    · left
      have hfil : Finset.univ.filter (· < u) = ∅ := by
        ext t
        simp [Fin.lt_def, hu]
      rw [blockStart_def, hfil, Finset.sum_empty, add_zero]
    · right
      have hs : 0 < s := u.pos
      have hgt1 : 1 < blockStart blk u := by
        have h0_lt : (⟨0, hs⟩ : Fin s) < u := Fin.lt_def.mpr (Nat.pos_of_ne_zero hu)
        have hlt0 := blockStart_strictMono hpos h0_lt
        have hb0 : blockStart blk ⟨0, hs⟩ = 1 := by
          have hfil : Finset.univ.filter (· < (⟨0, hs⟩ : Fin s)) = ∅ := by
            ext t
            simp [Fin.lt_def]
          rw [blockStart_def, hfil, Finset.sum_empty, add_zero]
        omega
      refine ⟨hgt1, ?_⟩
      have hc_lt : blockStart blk u - 1 < ∑ i, blk i := by
        have := blockStart_le_sum hpos u
        omega
      have hr_lt : blockStart blk u - 2 < ∑ i, blk i := by omega
      have hc_eq : (⟨blockStart blk u - 1, hc_lt⟩ : Fin (∑ i, blk i)) =
          finSigmaFinEquiv ⟨u, ⟨0, hpos u⟩⟩ := Fin.ext (by
        dsimp only
        have := h1 u
        omega)
      obtain ⟨⟨u', a'⟩, ha'⟩ :=
        finSigmaFinEquiv.surjective (⟨blockStart blk u - 2, hr_lt⟩ : Fin (∑ i, blk i))
      have hu'_ne : u' ≠ u := by
        intro heq
        subst heq
        have hval_r : (finSigmaFinEquiv ⟨u', a'⟩ : ℕ) = blockStart blk u' - 2 :=
          congrArg Fin.val ha'
        have h1' : blockStart blk u' ≤ (finSigmaFinEquiv ⟨u', a'⟩ : ℕ) + 1 := by
          rw [finSigmaFinEquiv_apply, blockStart_def]
          have hsum_eq : ∑ i : Fin u'.1, blk (Fin.castLE u'.2.le i) =
              ∑ t ∈ Finset.univ.filter (· < u'), blk t := by
            refine Finset.sum_bij (fun i _ ↦ Fin.castLE u'.2.le i) ?_ ?_ ?_ ?_
            · intro i _
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr i.isLt⟩
            · intro _ _ _ _ h
              exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro t ht
              exact ⟨⟨t.1, Fin.lt_def.mp (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _,
                Fin.ext rfl⟩
            · intro _ _
              rfl
          rw [hsum_eq]
          omega
        omega
      have hcon :
          bigJordanBlock lam blk ⟨blockStart blk u - 2, hr_lt⟩ ⟨blockStart blk u - 1, hc_lt⟩ =
            bigJordanBlock lam blk (finSigmaFinEquiv ⟨u', a'⟩)
              (finSigmaFinEquiv ⟨u, ⟨0, hpos u⟩⟩) :=
        congrArg₂ (bigJordanBlock lam blk) ha'.symm hc_eq
      rw [hcon]
      exact bigJordanBlock_apply_ne lam blk hu'_ne a' ⟨0, hpos u⟩
  · rintro (rfl | ⟨hj2, hzero⟩)
    · have hs : 0 < s := by
        by_contra h0
        have hs0 : s = 0 := by omega
        subst hs0
        simp at hjm
      rw [F0Lambda_def, Finset.mem_image]
      refine ⟨⟨0, hs⟩, Finset.mem_univ _, ?_⟩
      have hfil : Finset.univ.filter (· < (⟨0, hs⟩ : Fin s)) = ∅ := by
        ext t
        simp [Fin.lt_def]
      rw [blockStart_def, hfil, Finset.sum_empty, add_zero]
    · obtain ⟨⟨u, a⟩, hc_eq⟩ :=
        finSigmaFinEquiv.surjective (⟨j - 1, by omega⟩ : Fin (∑ i, blk i))
      have ha0 : a.1 = 0 := by
        by_contra ha_ne
        have ha_pos : 0 < a.1 := Nat.pos_of_ne_zero ha_ne
        let a' : Fin (blk u) := ⟨a.1 - 1, by omega⟩
        have hr_eq : (⟨j - 2, by omega⟩ : Fin (∑ i, blk i)) = finSigmaFinEquiv ⟨u, a'⟩ := by
          apply Fin.ext
          have hc_val := congrArg Fin.val hc_eq
          rw [finSigmaFinEquiv_apply] at hc_val ⊢
          dsimp only [a'] at hc_val ⊢
          omega
        have hentry :
            bigJordanBlock lam blk ⟨j - 2, by omega⟩ ⟨j - 1, by omega⟩ = 1 := by
          have hcon :
              bigJordanBlock lam blk ⟨j - 2, by omega⟩ ⟨j - 1, by omega⟩ =
                bigJordanBlock lam blk (finSigmaFinEquiv ⟨u, a'⟩)
                  (finSigmaFinEquiv ⟨u, a⟩) :=
            congrArg₂ (bigJordanBlock lam blk) hr_eq hc_eq.symm
          rw [hcon, bigJordanBlock_apply_same]
          exact Matrix.upperJordanBlock_apply_superdiag (blk u) lam (by dsimp [a']; omega)
        rw [hzero] at hentry
        norm_num at hentry
      have ha_fin : a = ⟨0, hpos u⟩ := Fin.ext ha0
      subst ha_fin
      have hj_eq : j = blockStart blk u := by
        have hc_val : (finSigmaFinEquiv ⟨u, ⟨0, hpos u⟩⟩ : ℕ) = j - 1 :=
          congrArg Fin.val hc_eq
        have h1u := h1 u
        omega
      rw [hj_eq, F0Lambda_def, Finset.mem_image]
      exact ⟨u, Finset.mem_univ _, rfl⟩

/-- Threshold criterion `d_{m_λ - k}^λ ≥ 2 ↔ k < m_λ - s_λ` in terms of the last elementary
block size `blk ⟨s - 1, _⟩`. -/
theorem dLambda_ge_two_iff {s : ℕ} (hs : 0 < s) {blk : Fin s → ℕ}
    (hpos : ∀ i, 0 < blk i) {k : ℕ} (hk : k < ∑ i, blk i) :
    2 ≤ dLambda (∑ i, blk i) (F0Lambda blk) ((∑ i, blk i) - k) ↔
      k < (∑ i, blk i) - blk ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ := by
  let m := ∑ i, blk i
  let u_last : Fin s := ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩
  have hlast_eq : blockStart blk u_last + blk u_last = m + 1 := by
    rw [blockStart_def]
    have hlt_ne : Finset.univ.filter (u_last ≤ ·) = {u_last} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
        Fin.ext_iff]
      dsimp only [u_last]
      omega
    have hsum := blockStart_add_tail blk u_last
    rw [hlt_ne, Finset.sum_singleton] at hsum
    change _ + blk u_last = m at hsum
    omega
  have hfilt_eq :
      (F0Lambda blk).filter (fun j : ℕ ↦ (m : ℤ) - ((m - k : ℕ) : ℤ) + 2 ≤ (j : ℤ) ∧
          (j : ℤ) ≤ (m : ℤ)) =
        (F0Lambda blk).filter (fun j : ℕ ↦ k + 2 ≤ j ∧ j ≤ m) := by
    ext j
    simp only [Finset.mem_filter]
    have hk_m : k < m := hk
    constructor
    · rintro ⟨hj, h1, h2⟩
      exact ⟨hj, by omega, by omega⟩
    · rintro ⟨hj, h1, h2⟩
      exact ⟨hj, by omega, by omega⟩
  change 2 ≤ dLambda m (F0Lambda blk) (m - k) ↔ k < m - blk u_last
  rw [dLambda_def, hfilt_eq]
  rw [show (2 : ℕ) ≤ 1 + ((F0Lambda blk).filter fun j ↦ k + 2 ≤ j ∧ j ≤ m).card ↔
      0 < ((F0Lambda blk).filter fun j ↦ k + 2 ≤ j ∧ j ≤ m).card by omega,
    Finset.card_pos, Finset.Nonempty]
  constructor
  · rintro ⟨j, hj⟩
    rw [Finset.mem_filter, F0Lambda_def, Finset.mem_image] at hj
    rcases hj with ⟨⟨u, _, rfl⟩, hk2, _⟩
    have hle : blockStart blk u ≤ blockStart blk u_last :=
      (blockStart_strictMono hpos).monotone (Fin.le_def.mpr (by dsimp [u_last]; omega))
    omega
  · intro hklt
    refine ⟨blockStart blk u_last, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
    · rw [F0Lambda_def, Finset.mem_image]
      exact ⟨u_last, Finset.mem_univ _, rfl⟩
    · omega
    · exact blockStart_le_sum hpos u_last

end GroupedJordanDefs

/-! ### 2. Sorted Jordan normal form existence and minimal polynomial formulas -/

section SortedJordanExistence

/-- Matrix similarity preserves `minpoly ℂ`. -/
theorem minpoly_eq_of_isSimilar {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (h : A.IsSimilar B) :
    minpoly ℂ A = minpoly ℂ B := by
  obtain ⟨e, he⟩ := Matrix.IsSimilar.linearEquiv_conj.mp h
  rw [← Matrix.minpoly_toLin' A, ← Matrix.minpoly_toLin' B]
  change minpoly ℂ A.mulVecLin = minpoly ℂ B.mulVecLin
  rw [← he]
  exact (minpoly.algEquiv_eq (LinearEquiv.conjAlgEquiv ℂ e) A.mulVecLin).symm

private lemma jordanNormalMatrix_reindex_eq_groupedJordanMatrix {q n : ℕ}
    (Λ : Fin q → ℂ) {s : Fin q → ℕ} (blk : ∀ p : Fin q, Fin (s p) → ℕ)
    (hsum : ∑ p : Fin q, ∑ i : Fin (s p), blk p i = n) :
    ∃ (rFlat : Fin (∑ p, s p) → ℕ) (μFlat : Fin (∑ p, s p) → ℂ)
      (hsumFlat : ∑ u, rFlat u = n),
      (∀ p i, rFlat (finSigmaFinEquiv ⟨p, i⟩) = blk p i) ∧
      (∀ p i, μFlat (finSigmaFinEquiv ⟨p, i⟩) = Λ p) ∧
      (Matrix.jordanNormalMatrix rFlat μFlat hsumFlat).IsSimilar
        (groupedJordanMatrix Λ blk hsum) := by
  let eFlat : ((p : Fin q) × Fin (s p)) ≃ Fin (∑ p, s p) := finSigmaFinEquiv
  let rFlat : Fin (∑ p, s p) → ℕ := fun u ↦ blk (eFlat.symm u).1 (eFlat.symm u).2
  let μFlat : Fin (∑ p, s p) → ℂ := fun u ↦ Λ (eFlat.symm u).1
  have hrFlat : ∀ p i, rFlat (eFlat ⟨p, i⟩) = blk p i := fun p i ↦ by
    dsimp only [rFlat]
    rw [eFlat.symm_apply_apply]
  have hμFlat : ∀ p i, μFlat (eFlat ⟨p, i⟩) = Λ p := fun p i ↦ by
    dsimp only [μFlat]
    rw [eFlat.symm_apply_apply]
  have hsumFlat : ∑ u, rFlat u = n := by
    rw [← eFlat.sum_comp, Fintype.sum_sigma]
    simp_rw [hrFlat]
    exact hsum
  let σ₁ : ((u : Fin (∑ p, s p)) × Fin (rFlat u)) ≃ Fin n :=
    finSigmaFinEquiv.trans (finCongr hsumFlat)
  let σ₂ : ((p : Fin q) × Fin (∑ i : Fin (s p), blk p i)) ≃ Fin n :=
    finSigmaFinEquiv.trans (finCongr hsum)
  have hrFlat' : ∀ x : (p : Fin q) × Fin (s p), rFlat (eFlat x) = blk x.1 x.2 :=
    fun ⟨p, i⟩ ↦ hrFlat p i
  let τ₁₂ :
      ((p : Fin q) × Fin (∑ i : Fin (s p), blk p i)) ≃
        ((u : Fin (∑ p, s p)) × Fin (rFlat u)) :=
    (Equiv.sigmaCongrRight fun _ ↦ finSigmaFinEquiv.symm).trans
      ((Equiv.sigmaAssoc fun (p : Fin q) (i : Fin (s p)) ↦ Fin (blk p i)).symm.trans
        ((Equiv.sigmaCongrRight fun x ↦ finCongr (hrFlat' x).symm).trans
          (@Equiv.sigmaCongrLeft _ _ (fun u ↦ Fin (rFlat u)) eFlat)))
  let π : Fin n ≃ Fin n := σ₁.symm.trans (τ₁₂.symm.trans σ₂)
  have hre : (Matrix.jordanNormalMatrix rFlat μFlat hsumFlat).reindex π π =
      groupedJordanMatrix Λ blk hsum := by
    ext x y
    obtain ⟨⟨p₁, b₁⟩, rfl⟩ := σ₂.surjective x
    obtain ⟨⟨p₂, b₂⟩, rfl⟩ := σ₂.surjective y
    obtain ⟨⟨i₁, a₁⟩, rfl⟩ := finSigmaFinEquiv.surjective b₁
    obtain ⟨⟨i₂, a₂⟩, rfl⟩ := finSigmaFinEquiv.surjective b₂
    have hπ : ∀ p (i : Fin (s p)) (a : Fin (blk p i)),
        π.symm (σ₂ ⟨p, finSigmaFinEquiv ⟨i, a⟩⟩) =
          σ₁ ⟨eFlat ⟨p, i⟩, Fin.cast (hrFlat p i).symm a⟩ := by
      intro p i a
      dsimp only [π, Equiv.symm_trans_apply, Equiv.symm_symm]
      rw [σ₂.symm_apply_apply]
      dsimp only [τ₁₂, Equiv.trans_apply]
      have hstep :
          (Equiv.sigmaCongrRight fun (_ : Fin q) ↦ finSigmaFinEquiv.symm)
              ⟨p, finSigmaFinEquiv ⟨i, a⟩⟩ = ⟨p, ⟨i, a⟩⟩ := by
        rw [Equiv.sigmaCongrRight_apply, finSigmaFinEquiv.symm_apply_apply]
      rw [hstep]
      rfl
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hπ p₁ i₁ a₁, hπ p₂ i₂ a₂]
    by_cases hp : p₁ = p₂
    · subst hp
      rw [show σ₂ ⟨p₁, finSigmaFinEquiv ⟨i₁, a₁⟩⟩ =
          (finSigmaFinEquiv.trans (finCongr hsum)) ⟨p₁, finSigmaFinEquiv ⟨i₁, a₁⟩⟩ from rfl,
        show σ₂ ⟨p₁, finSigmaFinEquiv ⟨i₂, a₂⟩⟩ =
          (finSigmaFinEquiv.trans (finCongr hsum)) ⟨p₁, finSigmaFinEquiv ⟨i₂, a₂⟩⟩ from rfl,
        groupedJordanMatrix_apply_same]
      by_cases hi : i₁ = i₂
      · subst hi
        rw [bigJordanBlock_apply_same]
        change Matrix.jordanNormalMatrix rFlat μFlat hsumFlat
            (Fin.cast hsumFlat (finSigmaFinEquiv ⟨eFlat ⟨p₁, i₁⟩, _⟩))
            (Fin.cast hsumFlat (finSigmaFinEquiv ⟨eFlat ⟨p₁, i₁⟩, _⟩)) = _
        rw [Matrix.jordanNormalMatrix_apply_same, hμFlat]
        simp [Matrix.upperJordanBlock_apply]
      · rw [bigJordanBlock_apply_ne _ _ hi]
        have hene : eFlat ⟨p₁, i₁⟩ ≠ eFlat ⟨p₁, i₂⟩ := fun h ↦
          hi (eq_of_heq (Sigma.ext_iff.mp (eFlat.injective h)).2)
        change Matrix.jordanNormalMatrix rFlat μFlat hsumFlat
            (Fin.cast hsumFlat (finSigmaFinEquiv ⟨eFlat ⟨p₁, i₁⟩, _⟩))
            (Fin.cast hsumFlat (finSigmaFinEquiv ⟨eFlat ⟨p₁, i₂⟩, _⟩)) = 0
        exact Matrix.jordanNormalMatrix_apply_ne rFlat μFlat hsumFlat hene _ _
    · rw [show σ₂ ⟨p₁, finSigmaFinEquiv ⟨i₁, a₁⟩⟩ =
          (finSigmaFinEquiv.trans (finCongr hsum)) ⟨p₁, finSigmaFinEquiv ⟨i₁, a₁⟩⟩ from rfl,
        show σ₂ ⟨p₂, finSigmaFinEquiv ⟨i₂, a₂⟩⟩ =
          (finSigmaFinEquiv.trans (finCongr hsum)) ⟨p₂, finSigmaFinEquiv ⟨i₂, a₂⟩⟩ from rfl,
        groupedJordanMatrix_apply_ne _ _ _ hp]
      have hene : eFlat ⟨p₁, i₁⟩ ≠ eFlat ⟨p₂, i₂⟩ := fun h ↦
        hp (congrArg Sigma.fst (eFlat.injective h))
      change Matrix.jordanNormalMatrix rFlat μFlat hsumFlat
          (Fin.cast hsumFlat (finSigmaFinEquiv ⟨eFlat ⟨p₁, i₁⟩, _⟩))
          (Fin.cast hsumFlat (finSigmaFinEquiv ⟨eFlat ⟨p₂, i₂⟩, _⟩)) = 0
      exact Matrix.jordanNormalMatrix_apply_ne rFlat μFlat hsumFlat hene _ _
  refine ⟨rFlat, μFlat, hsumFlat, hrFlat, hμFlat, ?_⟩
  rw [← hre]
  exact Matrix.IsSimilar.reindex π _

/-- Every `n × n` complex matrix is similar to a grouped Jordan normal matrix with distinct
eigenvalues `Λ : Fin q → ℂ` and elementary block sizes per eigenvalue sorted in nondecreasing
order. -/
theorem exists_sorted_jordan_form {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (q : ℕ) (Λ : Fin q → ℂ) (s : Fin q → ℕ) (blk : ∀ p : Fin q, Fin (s p) → ℕ)
      (hsum : ∑ p : Fin q, ∑ i : Fin (s p), blk p i = n),
      Function.Injective Λ ∧ (∀ p, 0 < s p) ∧ (∀ p i, 0 < blk p i) ∧ (∀ p, Monotone (blk p)) ∧
      B.IsSimilar (groupedJordanMatrix Λ blk hsum) := by
  classical
  obtain ⟨p₀, r₀, μ₀, hsum₀, hr₀_pos, hsim₀⟩ := Matrix.exists_isSimilar_jordanNormalMatrix B
  let E : Finset ℂ := Finset.univ.image μ₀
  let q := E.card
  let eE : Fin q ≃ E := E.equivFin.symm
  let Λ : Fin q → ℂ := fun p ↦ (eE p).1
  have hΛ_inj : Function.Injective Λ := fun p₁ p₂ h ↦ eE.injective (Subtype.ext h)
  let enc : Fin p₀ → ℕ := fun k ↦ r₀ k * (p₀ + 1) + k.1
  have henc_inj : Function.Injective enc := by
    intro k₁ k₂ h
    dsimp only [enc] at h
    have h1 := k₁.isLt
    have h2 := k₂.isLt
    have hr_eq : r₀ k₁ = r₀ k₂ := by
      rcases lt_trichotomy (r₀ k₁) (r₀ k₂) with hlt | heq | hgt
      · exfalso; nlinarith
      · exact heq
      · exfalso; nlinarith
    exact Fin.ext (by nlinarith)
  have henc_le : ∀ k₁ k₂ : Fin p₀, enc k₁ ≤ enc k₂ → r₀ k₁ ≤ r₀ k₂ := by
    intro k₁ k₂ hle
    dsimp only [enc] at hle
    have h1 := k₁.isLt
    have h2 := k₂.isLt
    by_contra hnot
    have hgt : r₀ k₂ + 1 ≤ r₀ k₁ := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
    nlinarith
  let S_p : Fin q → Finset (Fin p₀) := fun p ↦ Finset.univ.filter (fun k ↦ μ₀ k = Λ p)
  let L_nat : Fin q → List ℕ := fun p ↦ ((S_p p).image enc).sort (· ≤ ·)
  have hmem_L : ∀ p (m : ℕ), m ∈ L_nat p ↔ ∃ k ∈ S_p p, enc k = m := by
    intro p m
    rw [Finset.mem_sort, Finset.mem_image]
  let s : Fin q → ℕ := fun p ↦ (L_nat p).length
  let ι : ∀ p : Fin q, Fin (s p) → Fin p₀ := fun p i ↦
    (Exists.choose ((hmem_L p ((L_nat p)[i.1])).mp (List.getElem_mem _)))
  have hι_spec : ∀ p (i : Fin (s p)),
      ι p i ∈ S_p p ∧ enc (ι p i) = (L_nat p)[i.1] := fun p i ↦
    Exists.choose_spec ((hmem_L p ((L_nat p)[i.1])).mp (List.getElem_mem _))
  let blk : ∀ p : Fin q, Fin (s p) → ℕ := fun p i ↦ r₀ (ι p i)
  have hs_pos : ∀ p, 0 < s p := by
    intro p
    have hpE : Λ p ∈ E := (eE p).2
    rw [Finset.mem_image] at hpE
    rcases hpE with ⟨k, _, hk⟩
    have hm : enc k ∈ L_nat p :=
      (hmem_L p (enc k)).mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩, rfl⟩
    exact List.length_pos_of_mem hm
  have hblk_pos : ∀ p i, 0 < blk p i := fun p i ↦ hr₀_pos (ι p i)
  have hblk_mono : ∀ p, Monotone (blk p) := by
    intro p i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hsort : (L_nat p).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
      have hget : (L_nat p)[i.1] ≤ (L_nat p)[j.1] := List.Pairwise.rel_get_of_lt hsort hlt
      rw [← (hι_spec p i).2, ← (hι_spec p j).2] at hget
      exact henc_le _ _ hget
  have hμ_eq : ∀ p i, μ₀ (ι p i) = Λ p := fun p i ↦
    (Finset.mem_filter.mp (hι_spec p i).1).2
  let ιSig : ((p : Fin q) × Fin (s p)) → Fin p₀ := fun x ↦ ι x.1 x.2
  have hιSig_bij : Function.Bijective ιSig := by
    constructor
    · rintro ⟨p₁, i₁⟩ ⟨p₂, i₂⟩ heq
      dsimp only [ιSig] at heq
      have hΛ : Λ p₁ = Λ p₂ := by
        rw [← hμ_eq p₁ i₁, ← hμ_eq p₂ i₂]
        exact congrArg μ₀ heq
      have hp : p₁ = p₂ := hΛ_inj hΛ
      subst hp
      have hnd : (L_nat p₁).Nodup := Finset.sort_nodup _ _
      have hget_eq : (L_nat p₁)[i₁] = (L_nat p₁)[i₂] := by
        change (L_nat p₁)[i₁.1] = (L_nat p₁)[i₂.1]
        rw [← (hι_spec p₁ i₁).2, ← (hι_spec p₁ i₂).2, heq]
      have hi : i₁ = i₂ := (List.nodup_iff_injective_getElem.mp hnd) hget_eq
      subst hi
      rfl
    · intro k
      have hkE : μ₀ k ∈ E := Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
      let p : Fin q := eE.symm ⟨μ₀ k, hkE⟩
      have hkΛ : μ₀ k = Λ p := congrArg Subtype.val (eE.apply_symm_apply ⟨μ₀ k, hkE⟩).symm
      have hk_mem : enc k ∈ L_nat p :=
        (hmem_L p (enc k)).mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkΛ⟩, rfl⟩
      obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hk_mem
      refine ⟨⟨p, ⟨i, hi_lt⟩⟩, ?_⟩
      dsimp only [ιSig]
      exact henc_inj ((hι_spec p ⟨i, hi_lt⟩).2.trans hi_eq)
  let eBlock : ((p : Fin q) × Fin (s p)) ≃ Fin p₀ := Equiv.ofBijective ιSig hιSig_bij
  let ePerm : Fin (∑ p, s p) ≃ Fin p₀ := finSigmaFinEquiv.symm.trans eBlock
  have hsum : ∑ p : Fin q, ∑ i : Fin (s p), blk p i = n := by
    have hsum1 : ∑ x : (p : Fin q) × Fin (s p), r₀ (eBlock x) = ∑ k : Fin p₀, r₀ k :=
      Fintype.sum_equiv eBlock _ r₀ (fun _ ↦ rfl)
    rw [Fintype.sum_sigma] at hsum1
    exact hsum1.trans hsum₀
  obtain ⟨rFlat, μFlat, hsumFlat, hrFlat, hμFlat, hsim_re⟩ :=
    jordanNormalMatrix_reindex_eq_groupedJordanMatrix Λ blk hsum
  have hsim_jnf :
      (Matrix.jordanNormalMatrix r₀ μ₀ hsum₀).IsSimilar
        (Matrix.jordanNormalMatrix rFlat μFlat hsumFlat) := by
    refine Matrix.isSimilar_jordanNormalMatrix_equiv hsum₀ hsumFlat ePerm.symm (fun k ↦ ?_)
      (fun k ↦ ?_)
    · obtain ⟨⟨p, i⟩, rfl⟩ := eBlock.surjective k
      dsimp only [ePerm, Equiv.symm_trans_apply, Equiv.symm_symm]
      rw [eBlock.symm_apply_apply, hrFlat]
      rfl
    · obtain ⟨⟨p, i⟩, rfl⟩ := eBlock.surjective k
      dsimp only [ePerm, Equiv.symm_trans_apply, Equiv.symm_symm]
      rw [eBlock.symm_apply_apply, hμFlat]
      exact (hμ_eq p i).symm
  exact ⟨q, Λ, s, blk, hsum, hΛ_inj, hs_pos, hblk_pos, hblk_mono,
    (hsim₀.trans hsim_jnf).trans hsim_re⟩

private lemma isCoprime_X_sub_C_of_ne {a b : ℂ} (hab : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  refine ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, ?_⟩
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  calc
    Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
        -Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C b)
      = Polynomial.C (b - a)⁻¹ * (Polynomial.C b - Polynomial.C a) := by ring
    _ = Polynomial.C ((b - a)⁻¹ * (b - a)) := by rw [← map_sub, ← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]

/-- Characteristic polynomial of `groupedJordanMatrix`:
`charpoly = ∏ p, (X - C (Λ p)) ^ (∑ i, blk p i)`. -/
theorem charpoly_groupedJordanMatrix {q n : ℕ} (Λ : Fin q → ℂ) {s : Fin q → ℕ}
    (blk : ∀ p : Fin q, Fin (s p) → ℕ)
    (hsum : ∑ p : Fin q, ∑ i : Fin (s p), blk p i = n) :
    (groupedJordanMatrix Λ blk hsum).charpoly =
      ∏ p : Fin q, (Polynomial.X - Polynomial.C (Λ p)) ^ (∑ i : Fin (s p), blk p i) := by
  have htri : (groupedJordanMatrix Λ blk hsum).IsUpperTriangular := by
    rw [groupedJordanMatrix_def]
    refine Matrix.isUpperTriangular_sigmaBlockDiag _ hsum fun p ↦ ?_
    rw [bigJordanBlock_def]
    exact Matrix.isUpperTriangular_jordanNormalMatrix _ _ rfl
  rw [Matrix.charpoly_of_isUpperTriangular _ htri]
  let eOuter : ((p : Fin q) × Fin (∑ i : Fin (s p), blk p i)) ≃ Fin n :=
    finSigmaFinEquiv.trans (finCongr hsum)
  rw [← eOuter.prod_comp]
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hdiag : ∀ a : Fin (∑ i : Fin (s p), blk p i),
      groupedJordanMatrix Λ blk hsum (eOuter ⟨p, a⟩) (eOuter ⟨p, a⟩) = Λ p := by
    intro a
    obtain ⟨⟨u, i⟩, rfl⟩ := finSigmaFinEquiv.surjective a
    change groupedJordanMatrix Λ blk hsum
        ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨p, finSigmaFinEquiv ⟨u, i⟩⟩)
        ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨p, finSigmaFinEquiv ⟨u, i⟩⟩) = Λ p
    rw [groupedJordanMatrix_apply_same, bigJordanBlock_apply_same,
      Matrix.upperJordanBlock_apply_diag]
  simp_rw [hdiag, Finset.prod_const, Finset.card_fin]

/-- For `B` similar to `groupedJordanMatrix Λ blk hsum` with distinct eigenvalues `Λ`, the block
size `m_{λ_p} = ∑ i, blk p i` equals the algebraic multiplicity of `Λ p` in `B.charpoly`. -/
theorem rootMultiplicity_charpoly_eq_sum_blk {q n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    {Λ : Fin q → ℂ} (hΛ : Function.Injective Λ) {s : Fin q → ℕ}
    {blk : ∀ p : Fin q, Fin (s p) → ℕ}
    (hsum : ∑ p : Fin q, ∑ i : Fin (s p), blk p i = n)
    (hsim : B.IsSimilar (groupedJordanMatrix Λ blk hsum)) (p : Fin q) :
    B.charpoly.rootMultiplicity (Λ p) = ∑ i : Fin (s p), blk p i := by
  rw [hsim.charpoly_eq, charpoly_groupedJordanMatrix]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
  let rest : Polynomial ℂ :=
    ∏ p' ∈ Finset.univ.erase p,
      (Polynomial.X - Polynomial.C (Λ p')) ^ (∑ i : Fin (s p'), blk p' i)
  have hrest_eval : rest.eval (Λ p) ≠ 0 := by
    simp only [rest, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [Finset.prod_ne_zero_iff]
    intro p' hp'
    have hne : p' ≠ p := (Finset.mem_erase.mp hp').1
    exact pow_ne_zero _ (sub_ne_zero.mpr (hΛ.ne hne).symm)
  have hrest_ne : rest ≠ 0 := fun h0 ↦ hrest_eval (by simp [h0])
  have hpow_ne :
      ((Polynomial.X - Polynomial.C (Λ p)) ^ (∑ i : Fin (s p), blk p i) : Polynomial ℂ) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (Λ p))
  change
    (((Polynomial.X - Polynomial.C (Λ p)) ^ (∑ i : Fin (s p), blk p i)) * rest).rootMultiplicity
      (Λ p) = _
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hpow_ne hrest_ne),
    Polynomial.rootMultiplicity_X_sub_C_pow,
    Polynomial.rootMultiplicity_eq_zero hrest_eval, add_zero]

/-- For `B` similar to `groupedJordanMatrix Λ blk hsum` with positive total block sizes per
eigenvalue, `spectrum ℂ B = Set.range Λ`. -/
theorem spectrum_eq_range_of_isSimilar_groupedJordanMatrix {q n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℂ} {Λ : Fin q → ℂ} {s : Fin q → ℕ}
    {blk : ∀ p : Fin q, Fin (s p) → ℕ}
    (hsum : ∑ p : Fin q, ∑ i : Fin (s p), blk p i = n)
    (hs : ∀ p, 0 < s p) (hpos : ∀ p i, 0 < blk p i)
    (hsim : B.IsSimilar (groupedJordanMatrix Λ blk hsum)) :
    spectrum ℂ B = Set.range Λ := by
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hsim.charpoly_eq, charpoly_groupedJordanMatrix,
    Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Set.mem_range]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hp)).symm⟩
  · rintro ⟨p, rfl⟩
    have hm_pos : 0 < ∑ i : Fin (s p), blk p i := by
      have h0 : (⟨0, hs p⟩ : Fin (s p)) ∈ Finset.univ := Finset.mem_univ _
      exact lt_of_lt_of_le (hpos p ⟨0, hs p⟩)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0)
    exact ⟨p, by rw [sub_self, zero_pow hm_pos.ne']⟩

private lemma maxGenEigenspaceIndex_groupedJordanMatrix {q n : ℕ} {Λ : Fin q → ℂ}
    (hΛ : Function.Injective Λ) {s : Fin q → ℕ} {blk : ∀ p : Fin q, Fin (s p) → ℕ}
    (hsum : ∑ p : Fin q, ∑ i : Fin (s p), blk p i = n) (hs : ∀ p, 0 < s p)
    (hmono : ∀ p, Monotone (blk p)) (p : Fin q) :
    Module.End.maxGenEigenspaceIndex (groupedJordanMatrix Λ blk hsum).mulVecLin (Λ p) =
      blk p ⟨s p - 1, Nat.sub_lt (hs p) zero_lt_one⟩ := by
  let J := groupedJordanMatrix Λ blk hsum
  let f : Module.End ℂ (Fin n → ℂ) := J.mulVecLin
  let u_last : Fin (s p) := ⟨s p - 1, Nat.sub_lt (hs p) zero_lt_one⟩
  let m_max := blk p u_last
  have hle_max : ∀ i : Fin (s p), blk p i ≤ m_max := fun i ↦
    hmono p (Fin.le_def.mpr (by dsimp [u_last]; omega))
  have hker_dim : ∀ k : ℕ,
      Module.finrank ℂ
          (LinearMap.ker (((J - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (Λ p)) ^ k).mulVecLin)) =
        ∑ i : Fin (s p), min k (blk p i) := by
    intro k
    have hmat :
        (J - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (Λ p)) ^ k =
          Matrix.sigmaBlockDiag (fun p' ↦ ∑ i, blk p' i) hsum
            (fun p' ↦ (bigJordanBlock (Λ p') (blk p') -
              algebraMap ℂ (Matrix (Fin (∑ i, blk p' i)) (Fin (∑ i, blk p' i)) ℂ)
                (Λ p)) ^ k) := by
      dsimp only [J]
      rw [groupedJordanMatrix_def, ← Matrix.sigmaBlockDiag_algebraMap _ hsum (Λ p),
        ← Matrix.sigmaBlockDiag_sub, ← Matrix.sigmaBlockDiag_pow]
      rfl
    rw [hmat, Matrix.finrank_ker_sigmaBlockDiag, Finset.sum_eq_single p]
    · rw [bigJordanBlock_def, Matrix.finrank_ker_jordanNormalMatrix_sub_pow]
      simp
    · intro p' _ hp'
      rw [bigJordanBlock_def, Matrix.finrank_ker_jordanNormalMatrix_sub_pow]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      exfalso
      exact hp' (hΛ (Finset.mem_filter.mp hi).2)
    · intro hmem
      exact (hmem (Finset.mem_univ p)).elim
  have hgen_dim : ∀ k : ℕ,
      Module.finrank ℂ (f.genEigenspace (Λ p) k) =
        ∑ i : Fin (s p), min k (blk p i) := by
    intro k
    rw [Module.End.genEigenspace_nat]
    have hpow_lin :
        (f - Λ p • (1 : Module.End ℂ (Fin n → ℂ))) ^ k =
          ((J - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (Λ p)) ^ k).mulVecLin := by
      let φ := Matrix.toLinAlgEquiv' (n := Fin n) (R := ℂ)
      have hf_eq : f = φ J := rfl
      have hscalar : Λ p • (1 : Module.End ℂ (Fin n → ℂ)) =
          φ (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (Λ p)) := by
        rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]
      change (f - Λ p • (1 : Module.End ℂ (Fin n → ℂ))) ^ k =
        φ ((J - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (Λ p)) ^ k)
      rw [hf_eq, hscalar, ← map_sub, ← map_pow]
    rw [hpow_lin]
    exact hker_dim k
  have hmax_ge :
      f.genEigenspace (Λ p) m_max = f.maxGenEigenspace (Λ p) := by
    let idx := f.maxGenEigenspaceIndex (Λ p)
    let K := max m_max idx
    have hle1 : f.genEigenspace (Λ p) m_max ≤ f.genEigenspace (Λ p) K :=
      (f.genEigenspace (Λ p)).monotone (by exact_mod_cast le_max_left m_max idx)
    have hfin :
        Module.finrank ℂ (f.genEigenspace (Λ p) m_max) =
          Module.finrank ℂ (f.genEigenspace (Λ p) K) := by
      rw [hgen_dim, hgen_dim]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [min_eq_right (hle_max i), min_eq_right ((hle_max i).trans (le_max_left _ _))]
    have hEqK : f.genEigenspace (Λ p) m_max = f.genEigenspace (Λ p) K :=
      Submodule.eq_of_le_of_finrank_eq hle1 hfin
    have hmax_le : f.maxGenEigenspace (Λ p) ≤ f.genEigenspace (Λ p) K := by
      rw [f.maxGenEigenspace_eq]
      exact (f.genEigenspace (Λ p)).monotone (by exact_mod_cast le_max_right m_max idx)
    exact le_antisymm (f.genEigenspace_le_maximal (Λ p) m_max) (hmax_le.trans hEqK.ge)
  change f.maxGenEigenspaceIndex (Λ p) = m_max
  rw [f.maxGenEigenspaceIndex_eq_rootMultiplicity_minpoly]
  have hr_le :
      (minpoly ℂ f).rootMultiplicity (Λ p) ≤ m_max :=
    (f.genEigenspace_eq_maxGenEigenspace_iff_rootMultiplicity_minpoly_le
      (Λ p) m_max).mp hmax_ge
  refine le_antisymm hr_le ?_
  by_contra! hr_lt
  let r := (minpoly ℂ f).rootMultiplicity (Λ p)
  have hr_eq : f.genEigenspace (Λ p) r = f.genEigenspace (Λ p) m_max :=
    (f.maxGenEigenspace_eq_genEigenspace_rootMultiplicity_minpoly (Λ p)).symm.trans
      hmax_ge.symm
  have hfin_lt :
      Module.finrank ℂ (f.genEigenspace (Λ p) r) <
        Module.finrank ℂ (f.genEigenspace (Λ p) m_max) := by
    rw [hgen_dim, hgen_dim]
    refine Finset.sum_lt_sum (fun i _ ↦ min_le_min_right (blk p i) hr_lt.le) ?_
    refine ⟨u_last, Finset.mem_univ _, ?_⟩
    change min r m_max < min m_max m_max
    rw [min_eq_left hr_lt.le, min_self]
    exact hr_lt
  rw [hr_eq] at hfin_lt
  exact lt_irrefl _ hfin_lt

/-- Exact minimal polynomial factorization
`minpoly ℂ B = ∏ p, (X - C (Λ p)) ^ s_{Λ p}` for any matrix `B` similar to a grouped Jordan
normal matrix with distinct eigenvalues `Λ` and nondecreasing positive block sizes. -/
theorem minpoly_eq_prod_X_sub_pow_maxBlock {q n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    {Λ : Fin q → ℂ} (hΛ : Function.Injective Λ) {s : Fin q → ℕ}
    {blk : ∀ p : Fin q, Fin (s p) → ℕ}
    (hsum : ∑ p : Fin q, ∑ i : Fin (s p), blk p i = n)
    (hs : ∀ p, 0 < s p) (hmono : ∀ p, Monotone (blk p))
    (hsim : B.IsSimilar (groupedJordanMatrix Λ blk hsum)) :
    minpoly ℂ B =
      ∏ p : Fin q,
        (Polynomial.X - Polynomial.C (Λ p)) ^ blk p ⟨s p - 1, Nat.sub_lt (hs p) zero_lt_one⟩ := by
  let J := groupedJordanMatrix Λ blk hsum
  let P : Polynomial ℂ :=
    ∏ p : Fin q,
      (Polynomial.X - Polynomial.C (Λ p)) ^ blk p ⟨s p - 1, Nat.sub_lt (hs p) zero_lt_one⟩
  rw [minpoly_eq_of_isSimilar hsim]
  have hP_mon : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun p _ ↦ (Polynomial.monic_X_sub_C (Λ p)).pow _
  have hJ_mon : (minpoly ℂ J).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral J)
  have hdvd₁ : P ∣ minpoly ℂ J := by
    refine Fintype.prod_dvd_of_coprime ?_ fun p ↦ ?_
    · intro p₁ p₂ hne
      exact (isCoprime_X_sub_C_of_ne (hΛ.ne hne)).pow
    · have hmax := maxGenEigenspaceIndex_groupedJordanMatrix hΛ hsum hs hmono p
      rw [Module.End.maxGenEigenspaceIndex_eq_rootMultiplicity_minpoly] at hmax
      have hmin_eq : minpoly ℂ (groupedJordanMatrix Λ blk hsum).mulVecLin = minpoly ℂ J :=
        Matrix.minpoly_toLin' J
      rw [hmin_eq] at hmax
      rw [← hmax]
      exact Polynomial.pow_rootMultiplicity_dvd (minpoly ℂ J) (Λ p)
  have hdvd₂ : minpoly ℂ J ∣ P := by
    refine minpoly.dvd ℂ J ?_
    dsimp only [J]
    rw [groupedJordanMatrix_def, Matrix.aeval_sigmaBlockDiag]
    have hzero : (fun p : Fin q ↦ Polynomial.aeval (bigJordanBlock (Λ p) (blk p)) P) = 0 := by
      ext p a b
      dsimp only [P]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p), map_mul]
      have hfac0 :
          Polynomial.aeval (bigJordanBlock (Λ p) (blk p))
              ((Polynomial.X - Polynomial.C (Λ p)) ^
                blk p ⟨s p - 1, Nat.sub_lt (hs p) zero_lt_one⟩) = 0 := by
        rw [bigJordanBlock_def, Matrix.aeval_jordanNormalMatrix]
        have hblk0 :
            (fun i : Fin (s p) ↦
                Polynomial.aeval (Matrix.upperJordanBlock (blk p i) (Λ p))
                  ((Polynomial.X - Polynomial.C (Λ p)) ^
                    blk p ⟨s p - 1, Nat.sub_lt (hs p) zero_lt_one⟩)) = 0 := by
          ext i r c
          rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            Matrix.upperJordanBlock_sub_algebraMap]
          have hle : blk p i ≤ blk p ⟨s p - 1, Nat.sub_lt (hs p) zero_lt_one⟩ :=
            hmono p (Fin.le_def.mpr (by dsimp; omega))
          rw [PaperLib.Matrix.superdiagonalShift_pow_eq_zero_of_le hle]
          rfl
        rw [hblk0, Matrix.sigmaBlockDiag_zero]
      rw [hfac0, Matrix.zero_mul]
      rfl
    rw [hzero, Matrix.sigmaBlockDiag_zero]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hJ_mon hP_mon hdvd₂
    (Polynomial.natDegree_le_of_dvd hdvd₁ hJ_mon.ne_zero)).symm

/-- Minimal polynomial degree formula: `(minpoly ℂ B).natDegree` equals the sum of the largest
elementary Jordan block sizes across the distinct eigenvalues of `B`. -/
theorem natDegree_minpoly_eq_sum_maxBlock {q n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    {Λ : Fin q → ℂ} (hΛ : Function.Injective Λ) {s : Fin q → ℕ}
    {blk : ∀ p : Fin q, Fin (s p) → ℕ}
    (hsum : ∑ p : Fin q, ∑ i : Fin (s p), blk p i = n)
    (hs : ∀ p, 0 < s p) (hmono : ∀ p, Monotone (blk p))
    (hsim : B.IsSimilar (groupedJordanMatrix Λ blk hsum)) :
    (minpoly ℂ B).natDegree =
      ∑ p : Fin q, blk p ⟨s p - 1, Nat.sub_lt (hs p) zero_lt_one⟩ := by
  rw [minpoly_eq_prod_X_sub_pow_maxBlock hΛ hsum hs hmono hsim,
    Polynomial.natDegree_prod_of_monic _ _ (fun p _ ↦ (Polynomial.monic_X_sub_C (Λ p)).pow _)]
  simp

/-- Annihilation bound for `groupedJordanMatrix`: if every elementary block size `blk p i` is at
most `d p`, then `minpoly ℂ (groupedJordanMatrix Λ blk hsum)` divides
`∏ p, (X - C (Λ p)) ^ d p`. -/
theorem minpoly_groupedJordanMatrix_dvd_prod {q n : ℕ} (Λ : Fin q → ℂ) {s : Fin q → ℕ}
    (blk : ∀ p : Fin q, Fin (s p) → ℕ)
    (hsum : ∑ p : Fin q, ∑ i : Fin (s p), blk p i = n)
    (d : Fin q → ℕ) (hle : ∀ p i, blk p i ≤ d p) :
    minpoly ℂ (groupedJordanMatrix Λ blk hsum) ∣
      ∏ p : Fin q, (Polynomial.X - Polynomial.C (Λ p)) ^ d p := by
  let P : Polynomial ℂ := ∏ p : Fin q, (Polynomial.X - Polynomial.C (Λ p)) ^ d p
  refine minpoly.dvd ℂ (groupedJordanMatrix Λ blk hsum) ?_
  rw [groupedJordanMatrix_def, Matrix.aeval_sigmaBlockDiag]
  have hzero : (fun p : Fin q ↦ Polynomial.aeval (bigJordanBlock (Λ p) (blk p)) P) = 0 := by
    ext p a b
    dsimp only [P]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p), map_mul]
    have hfac0 :
        Polynomial.aeval (bigJordanBlock (Λ p) (blk p))
            ((Polynomial.X - Polynomial.C (Λ p)) ^ d p) = 0 := by
      rw [bigJordanBlock_def, Matrix.aeval_jordanNormalMatrix]
      have hblk0 :
          (fun i : Fin (s p) ↦
              Polynomial.aeval (Matrix.upperJordanBlock (blk p i) (Λ p))
                ((Polynomial.X - Polynomial.C (Λ p)) ^ d p)) = 0 := by
        ext i r c
        rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
          Matrix.upperJordanBlock_sub_algebraMap,
          PaperLib.Matrix.superdiagonalShift_pow_eq_zero_of_le (hle p i)]
        rfl
      rw [hblk0, Matrix.sigmaBlockDiag_zero]
    rw [hfac0, Matrix.zero_mul]
    rfl
  rw [hzero, Matrix.sigmaBlockDiag_zero]

end SortedJordanExistence

end Papers.arxiv_2406_18302
