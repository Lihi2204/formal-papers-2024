module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, Jacob Glidewell, "The
   Ross-Darboux-Stieltjes Integral", arXiv:2405.18341, https://arxiv.org/abs/2405.18341.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, OFS and Jacob Glidewell,
"The Ross-Darboux-Stieltjes Integral", arXiv:2405.18341 (v1), https://arxiv.org/abs/2405.18341.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2405_18341/README.md.
-/

public import Papers.arxiv_2405_18341.Partitions

import Mathlib.Algebra.BigOperators.Fin

/-!
# Partition Refinements, Point Insertion, and Interval Splitting

This module formalizes partition refinements, common refinements, single-point insertion with
inductive refinement principle `induction_insert`, interval splitting (`restrictLeft`,
`restrictRight`) and concatenation (`append`), cell midpoints, and piecewise step constructors for
David Cruz-Uribe, OFS and Jacob Glidewell, *The Ross-Darboux-Stieltjes Integral*
(`arXiv:2405.18341v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18341.IntervalPartition.IsRefinement`, `IsCommonRefinement`,
  `commonRefinement`, `insertPt`, `IsRefinement.induction_insert`: refinement order and induction.
* `Papers.arxiv_2405_18341.IntervalPartition.restrictLeft`, `restrictRight`, `append`,
  `cellMid`, `cellVal`, `mkStep`: interval splitting, concatenation, and step construction.

## Source correspondence

* Section 2, Definition 2.2: `IsRefinement`, `IsCommonRefinement`,
  `commonRefinement`, `insertPt`, `IsRefinement.induction_insert`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_18341

namespace IntervalPartition

section Refinement

variable {a b : ℝ}

/-- Partition `Q` is a refinement of `P` if `P.pointSet ⊆ Q.pointSet`. -/
def IsRefinement (Q P : IntervalPartition a b) : Prop := P.pointSet ⊆ Q.pointSet

theorem isRefinement_def (Q P : IntervalPartition a b) :
    Q.IsRefinement P = (P.pointSet ⊆ Q.pointSet) := rfl

@[simp, grind =]
theorem isRefinement_iff {Q P : IntervalPartition a b} :
    Q.IsRefinement P ↔ P.pointSet ⊆ Q.pointSet := Iff.rfl

/-- Refinement is reflexive. -/
theorem isRefinement_refl (P : IntervalPartition a b) : P.IsRefinement P := Finset.Subset.refl _

/-- Refinement is transitive. -/
theorem IsRefinement.trans {R Q P : IntervalPartition a b}
    (hRQ : R.IsRefinement Q) (hQP : Q.IsRefinement P) : R.IsRefinement P :=
  Finset.Subset.trans hQP hRQ

/-- Refinement is antisymmetric. -/
theorem IsRefinement.antisymm {Q P : IntervalPartition a b}
    (hQP : Q.IsRefinement P) (hPQ : P.IsRefinement Q) : Q = P :=
  eq_of_pointSet_eq (Finset.Subset.antisymm hPQ hQP)

/-- Every cell of a refinement `Q` of `P` is enclosed between consecutive nodes of some cell of
`P`. -/
theorem IsRefinement.exists_pts_le {Q P : IntervalPartition a b} (hQP : Q.IsRefinement P)
    (j : Fin Q.n) :
    ∃ i : Fin P.n, P.pts i.castSucc ≤ Q.pts j.castSucc ∧ Q.pts j.succ ≤ P.pts i.succ := by
  let mid : ℝ := (Q.pts j.castSucc + Q.pts j.succ) / 2
  have hmidQ : mid ∈ Q.openCell j := by
    have hlt := Q.pts_castSucc_lt_succ j; exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hmidIcc : mid ∈ Set.Icc a b := Set.Ioo_subset_Icc_self (Q.openCell_subset_Ioo j hmidQ)
  have hmidP : mid ∉ P.pointSet := fun hm ↦ Q.notMem_openCell_of_mem_pointSet (hQP hm) j hmidQ
  obtain ⟨i, hi, -⟩ := P.existsUnique_mem_openCell_of_notMem_pointSet hmidIcc hmidP
  obtain ⟨k₁, hk₁⟩ := mem_pointSet.mp (hQP (P.pts_mem_pointSet i.castSucc))
  obtain ⟨k₂, hk₂⟩ := mem_pointSet.mp (hQP (P.pts_mem_pointSet i.succ))
  have hk₁_lt : k₁ < j.succ := Q.strictMono.lt_iff_lt.mp (by linarith [hi.1, hmidQ.2])
  have hk₂_gt : j.castSucc < k₂ := Q.strictMono.lt_iff_lt.mp (by linarith [hi.2, hmidQ.1])
  have hk₁_le : k₁ ≤ j.castSucc := by
    simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hk₁_lt ⊢; omega
  have hk₂_ge : j.succ ≤ k₂ := by
    simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hk₂_gt ⊢; omega
  exact ⟨i, hk₁ ▸ Q.strictMono.monotone hk₁_le, hk₂ ▸ Q.strictMono.monotone hk₂_ge⟩

/-- Every open cell of a refinement `Q` of `P` is contained in some open cell of `P`. -/
theorem IsRefinement.exists_openCell_superset {Q P : IntervalPartition a b}
    (hQP : Q.IsRefinement P) (j : Fin Q.n) : ∃ i : Fin P.n, Q.openCell j ⊆ P.openCell i := by
  obtain ⟨i, h1, h2⟩ := hQP.exists_pts_le j
  exact ⟨i, fun _ hx ↦ ⟨h1.trans_lt hx.1, hx.2.trans_le h2⟩⟩

/-- Passing to a refinement does not increase the mesh size. -/
theorem mesh_le_of_isRefinement {Q P : IntervalPartition a b} (hQP : Q.IsRefinement P) :
    Q.mesh ≤ P.mesh :=
  mesh_le_iff.mpr fun j ↦ by obtain ⟨i, h1, h2⟩ := hQP.exists_pts_le j; linarith [P.sub_le_mesh i]

/-- `R` is a common refinement of `P` and `Q` if it refines both. -/
def IsCommonRefinement (R P Q : IntervalPartition a b) : Prop := R.IsRefinement P ∧ R.IsRefinement Q
theorem isCommonRefinement_def (R P Q : IntervalPartition a b) :
    R.IsCommonRefinement P Q = (R.IsRefinement P ∧ R.IsRefinement Q) := rfl
@[simp, grind =] theorem isCommonRefinement_iff {R P Q : IntervalPartition a b} :
    R.IsCommonRefinement P Q ↔ R.IsRefinement P ∧ R.IsRefinement Q := Iff.rfl

/-- The minimal common refinement `P ∪ Q` of two partitions `P` and `Q` of `[a, b]`. -/
def commonRefinement (P Q : IntervalPartition a b) : IntervalPartition a b :=
  ofFinset P.lt_endpoints (P.pointSet ∪ Q.pointSet)
    (by rw [Finset.coe_union]; exact Set.union_subset P.pointSet_subset_Icc Q.pointSet_subset_Icc)
    (Finset.mem_union_left _ P.left_mem_pointSet) (Finset.mem_union_left _ P.right_mem_pointSet)
@[simp, grind =] theorem pointSet_commonRefinement (P Q : IntervalPartition a b) :
    (P.commonRefinement Q).pointSet = P.pointSet ∪ Q.pointSet := by simp [commonRefinement]
/-- `P.commonRefinement Q` is a common refinement of `P` and `Q`. -/
theorem isCommonRefinement_commonRefinement (P Q : IntervalPartition a b) :
    (P.commonRefinement Q).IsCommonRefinement P Q := by simp [IsCommonRefinement, IsRefinement]

/-- Insert a point `y ∈ [a, b]` into a partition `P`. -/
def insertPt (P : IntervalPartition a b) (y : ℝ) (hy : y ∈ Set.Icc a b) : IntervalPartition a b :=
  ofFinset P.lt_endpoints (insert y P.pointSet)
    (by rw [Finset.coe_insert]; exact Set.insert_subset hy P.pointSet_subset_Icc)
    (Finset.mem_insert_of_mem P.left_mem_pointSet) (Finset.mem_insert_of_mem P.right_mem_pointSet)
@[simp, grind =] theorem pointSet_insertPt (P : IntervalPartition a b) (y : ℝ)
    (hy : y ∈ Set.Icc a b) : (P.insertPt y hy).pointSet = insert y P.pointSet := by simp [insertPt]
/-- Inserting a point produces a refinement. -/
theorem isRefinement_insertPt (P : IntervalPartition a b) (y : ℝ) (hy : y ∈ Set.Icc a b) :
    (P.insertPt y hy).IsRefinement P := by simp [IsRefinement]
/-- Inserting a point already in `P.pointSet` leaves `P` unchanged. -/
theorem insertPt_eq_self_of_mem {P : IntervalPartition a b} {y : ℝ} (hy : y ∈ Set.Icc a b)
    (hyP : y ∈ P.pointSet) : P.insertPt y hy = P :=
  eq_of_pointSet_eq (by simp [Finset.insert_eq_of_mem hyP])
/-- Inserting a new point `y ∉ P.pointSet` increments the subinterval count by `1`. -/
theorem insertPt_n_of_notMem {P : IntervalPartition a b} {y : ℝ} (hy : y ∈ Set.Icc a b)
    (hyP : y ∉ P.pointSet) : (P.insertPt y hy).n = P.n + 1 := by
  have hc := (P.insertPt y hy).card_pointSet
  rw [pointSet_insertPt, Finset.card_insert_of_notMem hyP, P.card_pointSet] at hc; omega

private def insertCellPts (P : IntervalPartition a b) (ℓ : Fin P.n) (y : ℝ)
    (k : Fin (P.n + 1 + 1)) : ℝ :=
  if hk : k.val ≤ ℓ.val then P.pts ⟨k.val, by omega⟩
  else if k.val = ℓ.val + 1 then y
  else P.pts ⟨k.val - 1, by omega⟩

private def insertCellPartition (P : IntervalPartition a b) (ℓ : Fin P.n) (y : ℝ)
    (hy : y ∈ P.openCell ℓ) : IntervalPartition a b where
  n := P.n + 1
  hn := Nat.succ_pos P.n
  pts := insertCellPts P ℓ y
  strictMono i j hij := by
    simp only [Fin.lt_def] at hij
    dsimp only [insertCellPts]
    split_ifs with hi1 hi2 hj1 hj2 hj2
    · exact P.strictMono (Fin.lt_def.mpr hij)
    · exact (P.strictMono.monotone (Fin.le_def.mpr hi1)).trans_lt hy.1
    · have h1 : P.pts ⟨i.val, by omega⟩ ≤ P.pts ℓ.castSucc :=
        P.strictMono.monotone (Fin.le_def.mpr hi1)
      have h2 : P.pts ℓ.succ ≤ P.pts ⟨j.val - 1, by omega⟩ :=
        P.strictMono.monotone (Fin.le_def.mpr (by simp [Fin.val_succ]; omega))
      exact (h1.trans_lt (hy.1.trans hy.2)).trans_le h2
    · omega
    · omega
    · exact hy.2.trans_le (P.strictMono.monotone (Fin.le_def.mpr (by simp [Fin.val_succ]; omega)))
    · omega
    · omega
    · exact P.strictMono (Fin.lt_def.mpr (by dsimp; omega))
  pts_zero := by simp [insertCellPts]
  pts_last := by
    have h1 : ¬ (P.n + 1 ≤ ℓ.val) := by omega
    have h2 : P.n + 1 ≠ ℓ.val + 1 := by omega
    simp only [insertCellPts, Fin.val_last, h1, ↓reduceDIte, h2, ↓reduceIte]
    exact P.pts_last

private theorem insertPt_eq_insertCellPartition {P : IntervalPartition a b} {ℓ : Fin P.n} {y : ℝ}
    (hy : y ∈ P.openCell ℓ) :
    P.insertPt y (Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo ℓ hy)) =
      insertCellPartition P ℓ y hy := by
  apply eq_of_pointSet_eq
  rw [pointSet_insertPt]
  ext x
  simp only [mem_pointSet, Finset.mem_insert]
  dsimp only [insertCellPartition]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · refine ⟨⟨ℓ.val + 1, by omega⟩, ?_⟩
      simp only [insertCellPts, Nat.not_succ_le_self, ↓reduceDIte, ↓reduceIte]
    · by_cases hi : i.val ≤ ℓ.val
      · exact ⟨⟨i.val, by omega⟩, by simp only [insertCellPts, hi, ↓reduceDIte]⟩
      · have h1 : ¬ (i.val + 1 ≤ ℓ.val) := by omega
        have h2 : i.val + 1 ≠ ℓ.val + 1 := by omega
        refine ⟨⟨i.val + 1, by omega⟩, ?_⟩
        simp only [insertCellPts, h1, h2, ↓reduceDIte, ↓reduceIte]
        rfl
  · rintro ⟨k, rfl⟩
    dsimp only [insertCellPts]
    split_ifs with hk1 hk2
    · exact Or.inr ⟨⟨k.val, by omega⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨k.val - 1, by omega⟩, rfl⟩

private theorem insertCellPts_lt {P : IntervalPartition a b} {ℓ : Fin P.n} {y : ℝ}
    {j : Fin (P.n + 1)} (hj : j.val < ℓ.val) :
    (insertCellPts P ℓ y j.castSucc, insertCellPts P ℓ y j.succ) =
      (P.pts (Fin.castSucc ⟨j.val, by omega⟩), P.pts (Fin.succ ⟨j.val, by omega⟩)) := by
  have h1 : j.val ≤ ℓ.val := hj.le; have h2 : j.val + 1 ≤ ℓ.val := hj
  simp only [insertCellPts, Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]; rfl

private theorem insertCellPts_eq (P : IntervalPartition a b) (ℓ : Fin P.n) (y : ℝ) :
    (insertCellPts P ℓ y ℓ.castSucc.castSucc, insertCellPts P ℓ y ℓ.castSucc.succ) =
      (P.pts ℓ.castSucc, y) := by
  simp only [insertCellPts, Fin.val_castSucc, Fin.val_succ, le_rfl, Nat.not_succ_le_self,
    ↓reduceDIte, ↓reduceIte]; rfl

private theorem insertCellPts_succ (P : IntervalPartition a b) (ℓ : Fin P.n) (y : ℝ) :
    (insertCellPts P ℓ y ℓ.succ.castSucc, insertCellPts P ℓ y ℓ.succ.succ) =
      (y, P.pts ℓ.succ) := by
  simp only [insertCellPts, Fin.val_castSucc, Fin.val_succ, Nat.not_succ_le_self,
    show ¬ (ℓ.val + 1 + 1 ≤ ℓ.val) by omega, show ℓ.val + 1 + 1 ≠ ℓ.val + 1 by omega,
    ↓reduceDIte, ↓reduceIte]; rfl

private theorem insertCellPts_gt {P : IntervalPartition a b} {ℓ : Fin P.n} {y : ℝ}
    {j : Fin (P.n + 1)} (hj : ℓ.val + 1 < j.val) :
    (insertCellPts P ℓ y j.castSucc, insertCellPts P ℓ y j.succ) =
      (P.pts (Fin.castSucc ⟨j.val - 1, by omega⟩), P.pts (Fin.succ ⟨j.val - 1, by omega⟩)) := by
  have h1 : ¬ (j.val ≤ ℓ.val) := by omega
  have h2 : j.val ≠ ℓ.val + 1 := by omega
  have h3 : ¬ (j.val + 1 ≤ ℓ.val) := by omega
  have h4 : j.val + 1 ≠ ℓ.val + 1 := by omega
  simp only [insertCellPts, Fin.val_castSucc, Fin.val_succ, h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte]
  exact Prod.ext rfl (congrArg P.pts (Fin.ext (by dsimp; omega)))

/-- When `y ∈ P.openCell ℓ`, every open cell of `P.insertPt y _` is either `(pts ℓ.castSucc, y)`,
`(y, pts ℓ.succ)`, or an unchanged open cell `P.openCell i` with `i ≠ ℓ`. -/
theorem openCell_insertPt_cases {P : IntervalPartition a b} {ℓ : Fin P.n} {y : ℝ}
    (hy : y ∈ P.openCell ℓ)
    (j : Fin (P.insertPt y (Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo ℓ hy))).n) :
    let Q := P.insertPt y (Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo ℓ hy))
    Q.openCell j = Set.Ioo (P.pts ℓ.castSucc) y ∨
      Q.openCell j = Set.Ioo y (P.pts ℓ.succ) ∨
      ∃ i : Fin P.n, i ≠ ℓ ∧ Q.openCell j = P.openCell i := by
  suffices ∀ (R : IntervalPartition a b), R = insertCellPartition P ℓ y hy → ∀ k : Fin R.n,
      R.openCell k = Set.Ioo (P.pts ℓ.castSucc) y ∨
        R.openCell k = Set.Ioo y (P.pts ℓ.succ) ∨
        ∃ i : Fin P.n, i ≠ ℓ ∧ R.openCell k = P.openCell i from
    this _ (insertPt_eq_insertCellPartition hy) j
  rintro _ rfl j; dsimp only [insertCellPartition] at j
  by_cases hjlt : j.val < ℓ.val
  · have hp := insertCellPts_lt (P := P) (y := y) hjlt
    exact Or.inr (Or.inr ⟨⟨j.val, by omega⟩, fun h ↦ hjlt.ne (congrArg Fin.val h),
      congrArg₂ Set.Ioo (congrArg Prod.fst hp) (congrArg Prod.snd hp)⟩)
  · by_cases hjeq : j.val = ℓ.val
    · have hj : j = ℓ.castSucc := Fin.ext hjeq; subst hj
      have hp := insertCellPts_eq P ℓ y
      exact Or.inl (congrArg₂ Set.Ioo (congrArg Prod.fst hp) (congrArg Prod.snd hp))
    · by_cases hj1 : j.val = ℓ.val + 1
      · have hj : j = ℓ.succ := Fin.ext hj1; subst hj
        have hp := insertCellPts_succ P ℓ y
        exact Or.inr (Or.inl (congrArg₂ Set.Ioo (congrArg Prod.fst hp) (congrArg Prod.snd hp)))
      · have hp := insertCellPts_gt (P := P) (ℓ := ℓ) (y := y) (j := j) (by omega)
        exact Or.inr (Or.inr ⟨⟨j.val - 1, by omega⟩,
          fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega,
          congrArg₂ Set.Ioo (congrArg Prod.fst hp) (congrArg Prod.snd hp)⟩)

/-- Node-sum splitting formula when inserting a new point `y ∉ P.pointSet`. -/
theorem sum_insertPt_pts {P : IntervalPartition a b} {y : ℝ} (hy : y ∈ Set.Icc a b)
    (hyP : y ∉ P.pointSet) (F : ℝ → ℝ) :
    (∑ j : Fin ((P.insertPt y hy).n + 1), F ((P.insertPt y hy).pts j)) =
      F y + ∑ i : Fin (P.n + 1), F (P.pts i) := by
  let Q := P.insertPt y hy
  have hQsum : ∑ x ∈ Q.pointSet, F x = ∑ j : Fin (Q.n + 1), F (Q.pts j) :=
    Finset.sum_image fun _ _ _ _ h ↦ Q.strictMono.injective h
  have hPsum : ∑ x ∈ P.pointSet, F x = ∑ i : Fin (P.n + 1), F (P.pts i) :=
    Finset.sum_image fun _ _ _ _ h ↦ P.strictMono.injective h
  rw [← hQsum, ← hPsum, pointSet_insertPt, Finset.sum_insert hyP]

/-- Cell-sum splitting formula when inserting `y ∈ P.openCell ℓ`. -/
theorem sum_insertPt_openCell {P : IntervalPartition a b} {ℓ : Fin P.n} {y : ℝ}
    (hy : y ∈ P.openCell ℓ) (Φ : ℝ → ℝ → ℝ) :
    let Q := P.insertPt y (Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo ℓ hy))
    (∑ j : Fin Q.n, Φ (Q.pts j.castSucc) (Q.pts j.succ)) +
        Φ (P.pts ℓ.castSucc) (P.pts ℓ.succ) =
      Φ (P.pts ℓ.castSucc) y + Φ y (P.pts ℓ.succ) +
        ∑ i : Fin P.n, Φ (P.pts i.castSucc) (P.pts i.succ) := by
  let cellSum (R : IntervalPartition a b) : ℝ :=
    ∑ j : Fin R.n, Φ (R.pts j.castSucc) (R.pts j.succ)
  change cellSum (P.insertPt y _) + Φ (P.pts ℓ.castSucc) (P.pts ℓ.succ) = _
  rw [insertPt_eq_insertCellPartition hy]; dsimp only [cellSum, insertCellPartition]
  rw [Fin.sum_univ_succAbove _ ℓ.castSucc, ← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ)]
  have hhead := insertCellPts_eq P ℓ y
  have hmid : Φ (insertCellPts P ℓ y (ℓ.castSucc.succAbove ℓ).castSucc)
      (insertCellPts P ℓ y (ℓ.castSucc.succAbove ℓ).succ) = Φ y (P.pts ℓ.succ) := by
    rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]
    have hp := insertCellPts_succ P ℓ y
    exact congrArg₂ Φ (congrArg Prod.fst hp) (congrArg Prod.snd hp)
  have hrest : (∑ i ∈ Finset.univ.erase ℓ,
      Φ (insertCellPts P ℓ y (ℓ.castSucc.succAbove i).castSucc)
        (insertCellPts P ℓ y (ℓ.castSucc.succAbove i).succ)) =
      ∑ i ∈ Finset.univ.erase ℓ, Φ (P.pts i.castSucc) (P.pts i.succ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases (Finset.mem_erase.mp hi).1.lt_or_gt with hlt | hgt
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt)]
      have hp := insertCellPts_lt (P := P) (ℓ := ℓ) (y := y) (j := i.castSucc) hlt
      exact congrArg₂ Φ (congrArg Prod.fst hp) (congrArg Prod.snd hp)
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hgt.le)]
      have hp := insertCellPts_gt (P := P) (ℓ := ℓ) (y := y) (j := i.succ)
        (by simp only [Fin.val_succ]; exact Nat.succ_lt_succ hgt)
      exact congrArg₂ Φ (congrArg Prod.fst hp) (congrArg Prod.snd hp)
  have hP := Finset.add_sum_erase Finset.univ
    (fun i : Fin P.n ↦ Φ (P.pts i.castSucc) (P.pts i.succ)) (Finset.mem_univ ℓ)
  rw [congrArg₂ Φ (congrArg Prod.fst hhead) (congrArg Prod.snd hhead), hmid, hrest]
  linarith [hP]

/-- Inductive principle on partition refinements by single-point insertion of interior points not
yet in the intermediate partition. -/
theorem IsRefinement.induction_insert {P Q : IntervalPartition a b} (hQP : Q.IsRefinement P)
    {motive : IntervalPartition a b → Prop} (base : motive P)
    (step : ∀ (R : IntervalPartition a b) (y : ℝ) (hy : y ∈ Set.Ioo a b),
      R.IsRefinement P → Q.IsRefinement R → y ∈ Q.pointSet → y ∉ R.pointSet →
      motive R → motive (R.insertPt y (Set.Ioo_subset_Icc_self hy))) :
    motive Q := by
  let mkPart (D : Finset ℝ) (hD : D ⊆ Q.pointSet \ P.pointSet) : IntervalPartition a b :=
    ofFinset P.lt_endpoints (P.pointSet ∪ D)
      (by
        rw [Finset.coe_union]
        exact Set.union_subset P.pointSet_subset_Icc
          ((Finset.coe_subset.mpr (hD.trans Finset.sdiff_subset)).trans Q.pointSet_subset_Icc))
      (Finset.mem_union_left _ P.left_mem_pointSet) (Finset.mem_union_left _ P.right_mem_pointSet)
  have hgen : ∀ (D : Finset ℝ) (hD : D ⊆ Q.pointSet \ P.pointSet), motive (mkPart D hD) := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro h0
      have heq : mkPart ∅ h0 = P := eq_of_pointSet_eq (by simp [mkPart])
      exact heq ▸ base
    | insert y D hyD ih =>
      intro hD
      have hy_mem := hD (Finset.mem_insert_self y D)
      have hyQ : y ∈ Q.pointSet := (Finset.mem_sdiff.mp hy_mem).1
      have hyP : y ∉ P.pointSet := (Finset.mem_sdiff.mp hy_mem).2
      have hDsub : D ⊆ Q.pointSet \ P.pointSet := (Finset.subset_insert y D).trans hD
      have hyIoo := P.mem_Ioo_of_mem_Icc_of_notMem_pointSet (Q.pointSet_subset_Icc hyQ) hyP
      have hRP : (mkPart D hDsub).IsRefinement P := by simp [mkPart, IsRefinement]
      have hQR : Q.IsRefinement (mkPart D hDsub) := by
        rw [isRefinement_iff]; dsimp only [mkPart]; rw [pointSet_ofFinset]
        exact Finset.union_subset hQP (hDsub.trans Finset.sdiff_subset)
      have hyR : y ∉ (mkPart D hDsub).pointSet := by simp [mkPart, hyP, hyD]
      have hins : mkPart (insert y D) hD =
          (mkPart D hDsub).insertPt y (Set.Ioo_subset_Icc_self hyIoo) :=
        eq_of_pointSet_eq (by simp [mkPart, Finset.union_insert])
      exact hins ▸ step (mkPart D hDsub) y hyIoo hRP hQR hyQ hyR (ih hDsub)
  have heqQ : mkPart (Q.pointSet \ P.pointSet) (Finset.Subset.refl _) = Q :=
    eq_of_pointSet_eq (by simp [mkPart, Finset.union_sdiff_of_subset hQP])
  exact heqQ ▸ hgen (Q.pointSet \ P.pointSet) (Finset.Subset.refl _)

/-- Restrict a partition `P` of `[a, b]` to `[a, m]` at an interior partition node `m`. -/
def restrictLeft (P : IntervalPartition a b) {m : ℝ} (hm : m ∈ Set.Ioo a b)
    (hmP : m ∈ P.pointSet) : IntervalPartition a m :=
  ofFinset hm.1 (P.pointSet.filter (· ≤ m))
    (fun _ hx ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      exact ⟨(P.pointSet_subset_Icc hx.1).1, hx.2⟩)
    (Finset.mem_filter.mpr ⟨P.left_mem_pointSet, hm.1.le⟩)
    (Finset.mem_filter.mpr ⟨hmP, le_rfl⟩)

@[simp, grind =] theorem pointSet_restrictLeft (P : IntervalPartition a b) {m : ℝ}
    (hm : m ∈ Set.Ioo a b) (hmP : m ∈ P.pointSet) :
    (P.restrictLeft hm hmP).pointSet = P.pointSet.filter (· ≤ m) := pointSet_ofFinset _ _ _ _ _

/-- Restrict a partition `P` of `[a, b]` to `[m, b]` at an interior partition node `m`. -/
def restrictRight (P : IntervalPartition a b) {m : ℝ} (hm : m ∈ Set.Ioo a b)
    (hmP : m ∈ P.pointSet) : IntervalPartition m b :=
  ofFinset hm.2 (P.pointSet.filter (m ≤ ·))
    (fun _ hx ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hx; exact ⟨hx.2, (P.pointSet_subset_Icc hx.1).2⟩)
    (Finset.mem_filter.mpr ⟨hmP, le_rfl⟩) (Finset.mem_filter.mpr ⟨P.right_mem_pointSet, hm.2.le⟩)
@[simp, grind =] theorem pointSet_restrictRight (P : IntervalPartition a b) {m : ℝ}
    (hm : m ∈ Set.Ioo a b) (hmP : m ∈ P.pointSet) :
    (P.restrictRight hm hmP).pointSet = P.pointSet.filter (m ≤ ·) := pointSet_ofFinset _ _ _ _ _

/-- Concatenate a partition `P₁` of `[a, m]` and a partition `P₂` of `[m, b]`. -/
def append {a m b : ℝ} (P₁ : IntervalPartition a m) (P₂ : IntervalPartition m b) :
    IntervalPartition a b where
  n := P₁.n + P₂.n
  hn := Nat.add_pos_left P₁.hn P₂.n
  pts k := if hk : k.val ≤ P₁.n then P₁.pts ⟨k.val, Nat.lt_succ_of_le hk⟩
    else P₂.pts ⟨k.val - P₁.n, by omega⟩
  strictMono i j hij := by
    simp only [Fin.lt_def] at hij; dsimp only; split_ifs with hi hj hj
    · exact P₁.strictMono (Fin.lt_def.mpr hij)
    · have h1 := (P₁.pts_mem_Icc ⟨i.val, Nat.lt_succ_of_le hi⟩).2
      have hpos : (0 : Fin (P₂.n + 1)) < ⟨j.val - P₁.n, by omega⟩ :=
        Fin.lt_def.mpr (by dsimp; omega)
      exact h1.trans_lt (by simpa using P₂.strictMono hpos)
    · omega
    · exact P₂.strictMono (Fin.lt_def.mpr (by dsimp; omega))
  pts_zero := by simp
  pts_last := by
    have hnot : ¬ (P₁.n + P₂.n ≤ P₁.n) := by have := P₂.hn; omega
    simp only [Fin.val_last, hnot, ↓reduceDIte]
    have hidx : (⟨P₁.n + P₂.n - P₁.n, by omega⟩ : Fin (P₂.n + 1)) = Fin.last P₂.n := by ext; simp
    rw [hidx, P₂.pts_last]
@[simp] theorem append_n {a m b : ℝ} (P₁ : IntervalPartition a m) (P₂ : IntervalPartition m b) :
    (P₁.append P₂).n = P₁.n + P₂.n := rfl
@[simp, grind =] theorem pointSet_append {a m b : ℝ} (P₁ : IntervalPartition a m)
    (P₂ : IntervalPartition m b) : (P₁.append P₂).pointSet = P₁.pointSet ∪ P₂.pointSet := by
  ext x; simp only [mem_pointSet, Finset.mem_union]; dsimp only [append]; refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩; split_ifs with hk
    · exact Or.inl ⟨⟨k.val, Nat.lt_succ_of_le hk⟩, rfl⟩
    · exact Or.inr ⟨⟨k.val - P₁.n, by omega⟩, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨⟨i.val, by omega⟩, by simp [Nat.le_of_lt_succ i.isLt]⟩
    · by_cases hj0 : j.val = 0
      · have h0 : j = 0 := Fin.ext hj0; subst h0; refine ⟨⟨P₁.n, by omega⟩, ?_⟩
        dsimp only; split_ifs with hk
        · exact P₁.pts_last.trans P₂.pts_zero.symm
        · omega
      · have hnot : ¬ (P₁.n + j.val ≤ P₁.n) := by omega
        exact ⟨⟨P₁.n + j.val, by omega⟩, by simp [hnot]⟩

/-- Re-appending `restrictLeft` and `restrictRight` recovers `P`. -/
theorem append_restrictLeft_restrictRight (P : IntervalPartition a b) {m : ℝ}
    (hm : m ∈ Set.Ioo a b) (hmP : m ∈ P.pointSet) :
    (P.restrictLeft hm hmP).append (P.restrictRight hm hmP) = P := by
  apply eq_of_pointSet_eq
  ext x
  simp only [pointSet_append, pointSet_restrictLeft, pointSet_restrictRight, Finset.mem_union,
    Finset.mem_filter]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ (le_total x m).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩

private theorem append_pts_castAdd {a m b : ℝ} (P₁ : IntervalPartition a m)
    (P₂ : IntervalPartition m b) (i : Fin P₁.n) :
    ((P₁.append P₂).pts (Fin.castAdd P₂.n i).castSucc,
      (P₁.append P₂).pts (Fin.castAdd P₂.n i).succ) =
      (P₁.pts i.castSucc, P₁.pts i.succ) := by
  have h1 : i.val ≤ P₁.n := i.isLt.le
  have h2 : i.val + 1 ≤ P₁.n := i.isLt
  simp only [append, Fin.val_castSucc, Fin.val_castAdd, Fin.val_succ, h1, h2, ↓reduceDIte]
  rfl

private theorem append_pts_natAdd {a m b : ℝ} (P₁ : IntervalPartition a m)
    (P₂ : IntervalPartition m b) (j : Fin P₂.n) :
    ((P₁.append P₂).pts (Fin.natAdd P₁.n j).castSucc,
      (P₁.append P₂).pts (Fin.natAdd P₁.n j).succ) =
      (P₂.pts j.castSucc, P₂.pts j.succ) := by
  have h2 : ¬ (P₁.n + j.val + 1 ≤ P₁.n) := by omega
  by_cases hj0 : j.val = 0
  · have hj_eq : j = ⟨0, P₂.hn⟩ := Fin.ext hj0
    subst hj_eq
    simp only [append, Fin.val_castSucc, Fin.val_natAdd, add_zero, le_rfl, ↓reduceDIte,
      Fin.val_succ, Nat.not_succ_le_self, add_tsub_cancel_left]
    exact Prod.ext (P₁.pts_last.trans P₂.pts_zero.symm) rfl
  · have h1 : ¬ (P₁.n + j.val ≤ P₁.n) := by omega
    simp only [append, Fin.val_castSucc, Fin.val_natAdd, h1, ↓reduceDIte, Fin.val_succ, h2]
    exact Prod.ext (congrArg P₂.pts (Fin.ext (by dsimp; omega)))
      (congrArg P₂.pts (Fin.ext (by dsimp; omega)))

/-- Left open cells of `P₁.append P₂` match those of `P₁`. -/
theorem openCell_append_castAdd {a m b : ℝ} (P₁ : IntervalPartition a m)
    (P₂ : IntervalPartition m b) (i : Fin P₁.n) :
    (P₁.append P₂).openCell (Fin.castAdd P₂.n i) = P₁.openCell i := by
  have hp := append_pts_castAdd P₁ P₂ i
  exact congrArg₂ Set.Ioo (congrArg Prod.fst hp) (congrArg Prod.snd hp)

/-- Right open cells of `P₁.append P₂` match those of `P₂`. -/
theorem openCell_append_natAdd {a m b : ℝ} (P₁ : IntervalPartition a m)
    (P₂ : IntervalPartition m b) (j : Fin P₂.n) :
    (P₁.append P₂).openCell (Fin.natAdd P₁.n j) = P₂.openCell j := by
  have hp := append_pts_natAdd P₁ P₂ j
  exact congrArg₂ Set.Ioo (congrArg Prod.fst hp) (congrArg Prod.snd hp)

/-- Node-sum splitting formula across `P₁.append P₂`. -/
theorem sum_append_pts {a m b : ℝ} (P₁ : IntervalPartition a m) (P₂ : IntervalPartition m b)
    (F : ℝ → ℝ) :
    (∑ k : Fin ((P₁.append P₂).n + 1), F ((P₁.append P₂).pts k)) + F m =
      (∑ i : Fin (P₁.n + 1), F (P₁.pts i)) + (∑ j : Fin (P₂.n + 1), F (P₂.pts j)) := by
  have hinter : P₁.pointSet ∩ P₂.pointSet = {m} := by
    ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
    refine ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (P₁.pointSet_subset_Icc h1).2
      (P₂.pointSet_subset_Icc h2).1, ?_⟩
    rintro rfl
    exact ⟨P₁.right_mem_pointSet, P₂.left_mem_pointSet⟩
  have h1 : ∑ x ∈ P₁.pointSet, F x = ∑ i : Fin (P₁.n + 1), F (P₁.pts i) :=
    Finset.sum_image fun _ _ _ _ h ↦ P₁.strictMono.injective h
  have h2 : ∑ x ∈ P₂.pointSet, F x = ∑ j : Fin (P₂.n + 1), F (P₂.pts j) :=
    Finset.sum_image fun _ _ _ _ h ↦ P₂.strictMono.injective h
  have h12 : ∑ x ∈ (P₁.append P₂).pointSet, F x =
      ∑ k : Fin ((P₁.append P₂).n + 1), F ((P₁.append P₂).pts k) :=
    Finset.sum_image fun _ _ _ _ h ↦ (P₁.append P₂).strictMono.injective h
  rw [← h1, ← h2, ← h12, pointSet_append, ← Finset.sum_union_inter, hinter, Finset.sum_singleton]

/-- Cell-sum splitting formula across `P₁.append P₂`. -/
theorem sum_append_openCell {a m b : ℝ} (P₁ : IntervalPartition a m) (P₂ : IntervalPartition m b)
    (Φ : ℝ → ℝ → ℝ) :
    (∑ k : Fin (P₁.append P₂).n, Φ ((P₁.append P₂).pts k.castSucc) ((P₁.append P₂).pts k.succ)) =
      (∑ i : Fin P₁.n, Φ (P₁.pts i.castSucc) (P₁.pts i.succ)) +
        (∑ j : Fin P₂.n, Φ (P₂.pts j.castSucc) (P₂.pts j.succ)) := by
  change ∑ k : Fin (P₁.n + P₂.n),
      Φ ((P₁.append P₂).pts k.castSucc) ((P₁.append P₂).pts k.succ) = _
  rw [Fin.sum_univ_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_)
  · have hp := append_pts_castAdd P₁ P₂ i
    exact congrArg₂ Φ (congrArg Prod.fst hp) (congrArg Prod.snd hp)
  · have hp := append_pts_natAdd P₁ P₂ j
    exact congrArg₂ Φ (congrArg Prod.fst hp) (congrArg Prod.snd hp)

/-- Midpoint `(pts i.castSucc + pts i.succ) / 2` of the `i`-th cell of `P`. -/
def cellMid (P : IntervalPartition a b) (i : Fin P.n) : ℝ :=
  (P.pts i.castSucc + P.pts i.succ) / 2
theorem cellMid_def (P : IntervalPartition a b) (i : Fin P.n) :
    P.cellMid i = (P.pts i.castSucc + P.pts i.succ) / 2 := rfl
/-- The midpoint `P.cellMid i` lies in `P.openCell i`. -/
theorem cellMid_mem_openCell (P : IntervalPartition a b) (i : Fin P.n) :
    P.cellMid i ∈ P.openCell i := by
  have hlt := P.pts_castSucc_lt_succ i
  exact ⟨by dsimp [cellMid]; linarith, by dsimp [cellMid]; linarith⟩

/-- Representative value `f (P.cellMid i)` of `f` on the `i`-th open cell of `P`. -/
def cellVal (P : IntervalPartition a b) (f : ℝ → ℝ) (i : Fin P.n) : ℝ := f (P.cellMid i)
theorem cellVal_def (P : IntervalPartition a b) (f : ℝ → ℝ) :
    P.cellVal f = fun i ↦ f (P.cellMid i) := rfl
@[simp, grind =] theorem cellVal_apply (P : IntervalPartition a b) (f : ℝ → ℝ) (i : Fin P.n) :
    P.cellVal f i = f (P.cellMid i) := rfl

/-- Piecewise step function on `[a, b]` taking `ptVal i` at node `P.pts i`, `cellConst j` on
`P.openCell j`, and `0` outside `[a, b]`. -/
def mkStep (P : IntervalPartition a b) (ptVal : Fin (P.n + 1) → ℝ)
    (cellConst : Fin P.n → ℝ) (x : ℝ) : ℝ :=
  if hi : ∃ i : Fin (P.n + 1), P.pts i = x then ptVal hi.choose
  else dite (h := Classical.propDecidable _) (∃ j : Fin P.n, x ∈ P.openCell j)
    (fun hj ↦ cellConst hj.choose) (fun _ ↦ 0)
theorem mkStep_def (P : IntervalPartition a b) (ptVal : Fin (P.n + 1) → ℝ)
    (cellConst : Fin P.n → ℝ) (x : ℝ) :
    P.mkStep ptVal cellConst x =
      if hi : ∃ i : Fin (P.n + 1), P.pts i = x then ptVal hi.choose
      else dite (h := Classical.propDecidable _) (∃ j : Fin P.n, x ∈ P.openCell j)
        (fun hj ↦ cellConst hj.choose) (fun _ ↦ 0) := rfl
@[simp, grind =] theorem mkStep_pts (P : IntervalPartition a b) (ptVal : Fin (P.n + 1) → ℝ)
    (cellConst : Fin P.n → ℝ) (i : Fin (P.n + 1)) :
    P.mkStep ptVal cellConst (P.pts i) = ptVal i := by
  classical
  dsimp only [mkStep]; split_ifs with hi
  · exact congrArg ptVal (P.strictMono.injective hi.choose_spec)
  · exact (hi ⟨i, rfl⟩).elim
  · exact (hi ⟨i, rfl⟩).elim

/-- On the `j`-th open cell, `P.mkStep ptVal cellConst` equals `cellConst j`. -/
theorem mkStep_of_mem_openCell (P : IntervalPartition a b) (ptVal : Fin (P.n + 1) → ℝ)
    (cellConst : Fin P.n → ℝ) {j : Fin P.n} {x : ℝ} (hx : x ∈ P.openCell j) :
    P.mkStep ptVal cellConst x = cellConst j := by
  classical
  dsimp only [mkStep]; split_ifs with hi hj
  · rcases hi with ⟨i, rfl⟩; exact (P.pts_notMem_openCell i j hx).elim
  · congr 1; by_contra hne
    exact Set.disjoint_left.mp
      (P.pairwiseDisjoint_openCell (Set.mem_univ hj.choose) (Set.mem_univ j) hne)
      hj.choose_spec hx
  · exact (hj ⟨j, hx⟩).elim
@[grind =] theorem cellVal_mkStep (P : IntervalPartition a b) (ptVal : Fin (P.n + 1) → ℝ)
    (cellConst : Fin P.n → ℝ) (j : Fin P.n) :
    P.cellVal (P.mkStep ptVal cellConst) j = cellConst j :=
  P.mkStep_of_mem_openCell ptVal cellConst (P.cellMid_mem_openCell j)

end Refinement

end IntervalPartition

end Papers.arxiv_2405_18341
