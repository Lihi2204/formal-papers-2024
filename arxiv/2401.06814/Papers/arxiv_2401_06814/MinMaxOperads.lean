module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnauld Mesinga Mwafise, Gi-Sang Cheon,
   Hong Joon Choi, Samuele Giraudo, "Operad Structure of Poset Matrices", arXiv:2401.06814,
   https://arxiv.org/abs/2401.06814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06814.BoxOperad
import Mathlib.Tactic.FinCases

/-!
# Minimal-Grafting, Maximal-Grafting, and Simultaneous Min-Max Partial Compositions

The minimal-element grafting operad, maximal-element grafting operad, and simultaneous min-max
partial composition on poset matrices from *Operad Structure of Poset Matrices*
(`arXiv:2401.06814`), proved under standard Lean axioms. Grafting via `\mathrm{Min}_i(A, B)` or
`\mathrm{Max}_i(A, B)` yields two additional nonsymmetric set operads on `\mathcal{PM}` distinct
from `\square_i`, while combining both yields poset matrices but violates sequential associativity.

## Main declarations

* `Papers.arxiv_2401_06814.minBlock`, `Papers.arxiv_2401_06814.posetComp01`,
  `Papers.arxiv_2401_06814.isMinimalElem_posetComp01_iff`,
  `Papers.arxiv_2401_06814.posetComp01Operad`.
* `Papers.arxiv_2401_06814.maxBlock`, `Papers.arxiv_2401_06814.posetComp10`,
  `Papers.arxiv_2401_06814.isMaximalElem_posetComp10_iff`,
  `Papers.arxiv_2401_06814.posetComp10Operad`.
* `Papers.arxiv_2401_06814.posetComp11`, `Papers.arxiv_2401_06814.example29A`,
  `Papers.arxiv_2401_06814.example29B`, `Papers.arxiv_2401_06814.example29C`,
  `Papers.arxiv_2401_06814.posetBoxOperad_ne_posetComp01Operad`,
  `Papers.arxiv_2401_06814.posetBoxOperad_ne_posetComp10Operad`,
  `Papers.arxiv_2401_06814.posetComp01Operad_ne_posetComp10Operad`,
  `Papers.arxiv_2401_06814.posetComp11_not_assoc`,
  `Papers.arxiv_2401_06814.not_forall_posetComp11_assoc`.

## Source correspondence

* Section 2, Theorem 2.6 `\label{thm3}` (`\label{min}`, lines 509–600): `minBlock`,
  `posetComp01`, `isMinimalElem_posetComp01_iff`, `posetComp01_assoc`, `posetComp01_comm`,
  `idOne_posetComp01`, `posetComp01_idOne`, `posetComp01Operad`.
* Section 2, Theorem 2.7 `\label{thm4}` (`\label{eq3}`, lines 602–626): `maxBlock`, `posetComp10`,
  `isMaximalElem_posetComp10_iff`, `posetComp10_assoc`, `posetComp10_comm`, `idOne_posetComp10`,
  `posetComp10_idOne`, `posetComp10Operad`.
* Section 2, Theorem 2.8 `\label{thmMinMaxPoset}`, Example 2.9 `\label{minmaxops}`,
  Remark 2.10 (lines 628–768): `posetComp11`, `example29A`, `example29B`, `example29C`,
  `posetBox_example29`, `posetComp01_example29`, `posetComp10_example29`, `posetComp11_example29`,
  `posetBoxOperad_ne_posetComp01Operad`, `posetBoxOperad_ne_posetComp10Operad`,
  `posetComp01Operad_ne_posetComp10Operad`, `posetComp11_not_assoc`,
  `not_forall_posetComp11_assoc`.
-/

public section

namespace Papers.arxiv_2401_06814

open scoped Matrix

private theorem ite_zero_congr {P Q : Prop} [Decidable P] [Decidable Q] {a b : ℕ}
    (hPQ : P ↔ Q) (hab : a = b) : (if P then a else 0) = if Q then b else 0 := by
  by_cases hP : P
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hP h,
      ite_eq_left_iff.mpr fun h ↦ absurd (hPQ.mp hP) h, hab]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP,
      ite_eq_right_iff.mpr fun h ↦ absurd (hPQ.mpr h) hP]

private theorem ite_ite_zero_eq {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    {a b : ℕ} (hR : R ↔ Q ∧ P) (hab : a = b) :
    (if P then if Q then a else 0 else 0) = if R then b else 0 := by
  by_cases hP : P <;> by_cases hQ : Q
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hP h, ite_eq_left_iff.mpr fun h ↦ absurd hQ h,
      ite_eq_left_iff.mpr fun h ↦ absurd (hR.mpr ⟨hQ, hP⟩) h, hab]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hP h, ite_eq_right_iff.mpr fun h ↦ absurd h hQ,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hQ (hR.mp h).1)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hP (hR.mp h).2)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hP (hR.mp h).2)]

/-! ### 1. Second Set Operad: Minimal-Element Grafting (`\PosetComposition{0}{1}_i`) -/

private theorem eq_of_isMinimalElem_of_apply_eq_one {m : ℕ} {B : PosetMatrix m} {b b' : Fin m}
    (hb : IsMinimalElem B b) (h : B b b' = 1) : b' = b := by
  rcases eq_or_lt_of_le (B.le_of_apply_eq_one h) with heq | hlt
  · exact heq
  · have := isMinimalElem_iff_forall_lt.mp hb b' hlt; omega

/-- Minimal-element grafting block `\mathrm{Min}_i(A, B)` of size `(n - 1 - i) × m`: column `c` is
`A^{(i)}` if `c` is minimal in `B.Poset`, and `0` otherwise. -/
@[expose] def minBlock {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) :
    Matrix (Fin (n - 1 - i.1)) (Fin m) ℕ :=
  Matrix.of fun r c ↦ if IsMinimalElem B c then colBelow A i r 0 else 0

@[simp, grind =] theorem minBlock_apply {n m : ℕ} (A : PosetMatrix n) (i : Fin n)
    (B : PosetMatrix m) (r : Fin (n - 1 - i.1)) (c : Fin m) :
    minBlock A i B r c = if IsMinimalElem B c then colBelow A i r 0 else 0 := rfl

theorem isPosetMatrix_posetComp01 {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) :
    IsPosetMatrix (partialCompMatrix A i B (repRowLeft m A i) (minBlock A i B)) := by
  refine isPosetMatrix_partialCompMatrix A i B (repRowLeft m A i) (minBlock A i B)
    (fun _ _ ↦ A.apply_eq_zero_or_one _ _)
    (fun r _ ↦ by
      simp only [minBlock_apply]
      split_ifs <;> [exact colBelow_apply_eq_zero_or_one A i r 0; exact Or.inl rfl])
    (fun _ _ _ h1 h2 ↦ rowLeft_trans_blockTL A i h1 h2) (fun _ _ _ _ h2 ↦ h2)
    (fun r b c hV hU ↦ ?_) (fun r b b' hV hBB' ↦ ?_) (fun r r' b hBR hV ↦ ?_)
  · simp only [minBlock_apply] at hV; split_ifs at hV with hmin
    exact blockBL_eq_one_of_colBelow_of_rowLeft A i hV hU
  · simp only [minBlock_apply] at hV ⊢; split_ifs at hV with hmin
    cases eq_of_isMinimalElem_of_apply_eq_one hmin hBB'
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmin h]; exact hV
  · simp only [minBlock_apply] at hV ⊢; split_ifs at hV with hmin
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmin h]; exact blockBR_trans_colBelow A i hBR hV

/-- Minimal-grafting partial composition `A ∘^{01}_i B : PosetMatrix (n + m - 1)` with
`U_i = repRowLeft m A i` and `V_i = minBlock A i B`. -/
@[expose] def posetComp01 {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) :
    PosetMatrix (n + m - 1) where
  toMatrix := partialCompMatrix A i B (repRowLeft m A i) (minBlock A i B)
  isPosetMatrix := by exact isPosetMatrix_posetComp01 A i B

@[simp] theorem posetComp01_toMatrix {n m : ℕ} (A : PosetMatrix n) (i : Fin n)
    (B : PosetMatrix m) :
    (posetComp01 A i B).toMatrix = partialCompMatrix A i B (repRowLeft m A i) (minBlock A i B) :=
  rfl

theorem posetComp01_apply_mid {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m)
    {r c : Fin (n + m - 1)} (hr₁ : i.1 ≤ r.1) (hr₂ : r.1 < i.1 + m)
    (hc₁ : i.1 ≤ c.1) (hc₂ : c.1 < i.1 + m) :
    posetComp01 A i B r c = B ⟨r.1 - i.1, by omega⟩ ⟨c.1 - i.1, by omega⟩ :=
  partialBlockMatrix_apply_mid_mid A i B (repRowLeft m A i) (blockBL A i) (minBlock A i B)
    hr₁ hr₂ hc₁ hc₂

theorem posetComp01_apply_out_midCol {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m)
    {r c : Fin (n + m - 1)} (hr : ¬ (i.1 ≤ r.1 ∧ r.1 < i.1 + m))
    (hc₁ : i.1 ≤ c.1) (hc₂ : c.1 < i.1 + m) :
    posetComp01 A i B r c =
      if IsMinimalElem B ⟨c.1 - i.1, by omega⟩ then A (boxProj i m r) i else 0 := by
  change partialBlockMatrix A i B (repRowLeft m A i) (blockBL A i) (minBlock A i B) r c = _
  by_cases hr₁ : r.1 < i.1
  · rw [partialBlockMatrix_apply_lt_ge A i B _ _ _ hr₁ hc₁]
    have hA0 : A (boxProj i m r) i = 0 :=
      A.apply_eq_zero_of_lt (by rw [Fin.lt_def, boxProj_val_lt i m hr₁]; exact hr₁)
    rw [hA0]; split_ifs <;> rfl
  · have hr₂ : i.1 + m ≤ r.1 := by omega
    rw [partialBlockMatrix_apply_gt_mid A i B _ _ _ hr₂ hc₁ hc₂, minBlock_apply, colBelow_apply]
    split_ifs with hmin
    · exact A.apply_congr (boxProj_val_gt i m hr₂).symm rfl
    · rfl

theorem posetComp01_apply_out_nonMidCol {n m : ℕ} (A : PosetMatrix n) (i : Fin n)
    (B : PosetMatrix m) {r c : Fin (n + m - 1)} (hc : ¬ (i.1 ≤ c.1 ∧ c.1 < i.1 + m)) :
    posetComp01 A i B r c = A (boxProj i m r) (boxProj i m c) := by
  change partialBlockMatrix A i B (repRowLeft m A i) (blockBL A i) (minBlock A i B) r c = _
  rw [partialBlockMatrix_eq_of_not_mid_col A i B _ _ (minBlock A i B) (repColBelow m A i) hc]
  exact posetBox_apply_of_not_mid A i B (by omega)

/-- Unified minimal-element characterization of `posetComp01 B j C` when `1 ≤ k`. -/
theorem isMinimalElem_posetComp01_iff {m k : ℕ} (hk : 1 ≤ k) (B : PosetMatrix m) (j : Fin m)
    (C : PosetMatrix k) (x : Fin (m + k - 1)) :
    IsMinimalElem (posetComp01 B j C) x ↔
      IsMinimalElem B (boxProj j k x) ∧
        ∀ (hx₁ : j.1 ≤ x.1) (hx₂ : x.1 < j.1 + k), IsMinimalElem C ⟨x.1 - j.1, by omega⟩ := by
  simp only [isMinimalElem_iff_forall_lt]
  by_cases hx₁ : x.1 < j.1
  · rw [and_iff_left (fun h₁ _ ↦ absurd h₁ (not_le_of_gt hx₁))]
    refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
    · have hy' : y.1 < x.1 := by rw [← boxProj_val_lt j k hx₁]; exact hy
      have hxy := h ⟨y.1, by omega⟩ hy'
      rw [posetComp01_apply_out_nonMidCol B j C (by dsimp; omega)] at hxy
      exact (B.apply_congr rfl (boxProj_val_lt j k (by dsimp; omega))).symm.trans hxy
    · have hyx : y.1 < x.1 := hy
      rw [posetComp01_apply_out_nonMidCol B j C (by omega)]
      exact h _ (by rw [Fin.lt_def]; simp only [boxProj_val_eq_if]; split_ifs <;> omega)
  · by_cases hx₂ : x.1 < j.1 + k
    · have hx₁' : j.1 ≤ x.1 := le_of_not_gt hx₁
      rw [boxProj_eq_self_of_mid j k hx₁' hx₂]
      refine ⟨fun h ↦ ⟨fun y hy ↦ ?_, fun _ _ y hy ↦ ?_⟩, fun ⟨hB, hC⟩ y hy ↦ ?_⟩
      · have hy' : y.1 < j.1 := hy
        have hxy := h ⟨y.1, by omega⟩ (by rw [Fin.lt_def]; dsimp; omega)
        rw [posetComp01_apply_out_nonMidCol B j C (by dsimp; omega),
          boxProj_eq_self_of_mid j k hx₁' hx₂] at hxy
        exact (B.apply_congr rfl (boxProj_val_lt j k hy')).symm.trans hxy
      · have hy' : y.1 < x.1 - j.1 := hy
        have hxy := h ⟨j.1 + y.1, by omega⟩ (by rw [Fin.lt_def]; dsimp; omega)
        rw [posetComp01_apply_mid B j C hx₁' hx₂ (by dsimp; omega) (by dsimp; omega)] at hxy
        exact (C.apply_congr rfl (by dsimp; omega)).symm.trans hxy
      · have hyx : y.1 < x.1 := hy
        by_cases hy₁ : y.1 < j.1
        · rw [posetComp01_apply_out_nonMidCol B j C (by omega),
            boxProj_eq_self_of_mid j k hx₁' hx₂]
          exact hB _ (by rw [Fin.lt_def, boxProj_val_lt j k hy₁]; exact hy₁)
        · rw [posetComp01_apply_mid B j C hx₁' hx₂ (le_of_not_gt hy₁) (by omega)]
          exact hC hx₁' hx₂ _ (by rw [Fin.lt_def]; dsimp; omega)
    · have hxge : j.1 + k ≤ x.1 := le_of_not_gt hx₂
      rw [and_iff_left (fun _ h₂ ↦ absurd h₂ hx₂)]
      refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
      · have hyx : y.1 < (boxProj j k x).1 := hy
        rw [boxProj_val_gt j k hxge] at hyx
        rcases lt_trichotomy y.1 j.1 with hylt | hyeq | hygt
        · have hxy := h ⟨y.1, by omega⟩ (by rw [Fin.lt_def]; dsimp; omega)
          rw [posetComp01_apply_out_nonMidCol B j C (by dsimp; omega)] at hxy
          exact (B.apply_congr rfl (boxProj_val_lt j k hylt)).symm.trans hxy
        · have hxy := h ⟨j.1, by omega⟩ (by rw [Fin.lt_def]; dsimp; omega)
          rw [posetComp01_apply_out_midCol B j C (by omega) (by dsimp; omega)
            (by dsimp; omega)] at hxy
          have hmin0 : IsMinimalElem C ⟨(⟨j.1, by omega⟩ : Fin (m + k - 1)).1 - j.1,
              by dsimp; omega⟩ :=
            isMinimalElem_iff_zero_or_rowLeft_eq_zero.mpr (Or.inl (by dsimp; omega))
          rw [ite_eq_left_iff.mpr fun hno ↦ absurd hmin0 hno] at hxy
          exact (B.apply_congr rfl hyeq.symm).symm.trans hxy
        · have hxy := h ⟨y.1 + k - 1, by omega⟩ (by rw [Fin.lt_def]; dsimp; omega)
          rw [posetComp01_apply_out_nonMidCol B j C (by dsimp; omega)] at hxy
          exact (B.apply_congr rfl
            (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)).symm.trans hxy
      · have hyx : y.1 < x.1 := hy
        by_cases hymid : j.1 ≤ y.1 ∧ y.1 < j.1 + k
        · rw [posetComp01_apply_out_midCol B j C (by omega) hymid.1 hymid.2]
          have hBj : B (boxProj j k x) j = 0 :=
            h j (by rw [Fin.lt_def]; simp only [boxProj_val_eq_if]; split_ifs; omega)
          rw [hBj]; split_ifs <;> rfl
        · rw [posetComp01_apply_out_nonMidCol B j C hymid]
          exact h _ (by rw [Fin.lt_def]; simp only [boxProj_val_eq_if]; split_ifs <;> omega)

theorem isMinimalElem_posetComp01_iff_lt {m k : ℕ} (hk : 1 ≤ k) (B : PosetMatrix m) (j : Fin m)
    (C : PosetMatrix k) {x : Fin (m + k - 1)} (hx : x.1 < j.1) :
    IsMinimalElem (posetComp01 B j C) x ↔ IsMinimalElem B ⟨x.1, Nat.lt_trans hx j.2⟩ := by
  rw [isMinimalElem_posetComp01_iff hk B j C x,
    show boxProj j k x = ⟨x.1, Nat.lt_trans hx j.2⟩ from Fin.ext (boxProj_val_lt j k hx),
    and_iff_left (fun h₁ _ ↦ absurd h₁ (not_le_of_gt hx))]

theorem isMinimalElem_posetComp01_iff_mid {m k : ℕ} (B : PosetMatrix m) (j : Fin m)
    (C : PosetMatrix k) (c : Fin k) :
    IsMinimalElem (posetComp01 B j C) ⟨j.1 + c.1, by omega⟩ ↔
      IsMinimalElem B j ∧ IsMinimalElem C c := by
  have hk : 1 ≤ k := by have := c.2; omega
  rw [isMinimalElem_posetComp01_iff hk B j C ⟨j.1 + c.1, by omega⟩,
    boxProj_eq_self_of_mid j k (by dsimp; omega) (by dsimp; omega)]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h _ _ ↦ ?_⟩
  · convert h (by dsimp; omega) (by dsimp; omega); dsimp; omega
  · convert h; dsimp; omega

theorem isMinimalElem_posetComp01_iff_ge {m k : ℕ} (hk : 1 ≤ k) (B : PosetMatrix m) (j : Fin m)
    (C : PosetMatrix k) {x : Fin (m + k - 1)} (hx : j.1 + k ≤ x.1) :
    IsMinimalElem (posetComp01 B j C) x ↔ IsMinimalElem B ⟨x.1 - k + 1, by omega⟩ := by
  rw [isMinimalElem_posetComp01_iff hk B j C x,
    show boxProj j k x = ⟨x.1 - k + 1, by omega⟩ from
      Fin.ext (by dsimp; simp only [boxProj_val_eq_if]; split_ifs <;> omega),
    and_iff_left (fun _ h₂ ↦ absurd h₂ (not_lt_of_ge hx))]

private theorem boxProj_assoc_mid_iff {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (i : Fin n) (j : Fin m) {x : ℕ} (hx : x < (n + m - 1) + k - 1) :
    let p := boxProj (⟨i.1 + j.1, by omega⟩ : Fin (n + m - 1)) k ⟨x, hx⟩
    (i.1 ≤ p.1 ∧ p.1 < i.1 + m) ↔ (i.1 ≤ x ∧ x < i.1 + (m + k - 1)) := by
  simp only [boxProj_val_eq_if]; split_ifs <;> omega

private theorem boxProj_assoc_outer {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (i : Fin n) (j : Fin m) {x : ℕ} (hx : x < (n + m - 1) + k - 1)
    (hx' : x < n + (m + k - 1) - 1) :
    boxProj i m (boxProj (⟨i.1 + j.1, by omega⟩ : Fin (n + m - 1)) k ⟨x, hx⟩) =
      boxProj i (m + k - 1) ⟨x, hx'⟩ := by
  apply Fin.ext; simp only [boxProj_val_eq_if]; split_ifs <;> omega

private theorem boxProj_assoc_mid_sub {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (i : Fin n) (j : Fin m) {x : ℕ} (hx : x < (n + m - 1) + k - 1)
    (hx₁ : i.1 ≤ x) (hx₂ : x < i.1 + (m + k - 1)) :
    (boxProj (⟨i.1 + j.1, by omega⟩ : Fin (n + m - 1)) k ⟨x, hx⟩).1 - i.1 =
      (boxProj j k ⟨x - i.1, by omega⟩).1 := by
  simp only [boxProj_val_eq_if]; split_ifs <;> omega

private theorem boxProj_comm_midLeft_iff {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {i j : Fin n} (hij : i < j) {x : ℕ} (hx : x < (n + m - 1) + k - 1) :
    let p := boxProj (⟨j.1 + m - 1, by omega⟩ : Fin (n + m - 1)) k ⟨x, hx⟩
    (i.1 ≤ p.1 ∧ p.1 < i.1 + m) ↔ (i.1 ≤ x ∧ x < i.1 + m) := by
  have hij' : i.1 < j.1 := hij
  simp only [boxProj_val_eq_if]; split_ifs <;> omega

private theorem boxProj_comm_midRight_iff {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {i j : Fin n} (hij : i < j) {x : ℕ} (hx : x < (n + k - 1) + m - 1) :
    let q := boxProj (⟨i.1, by omega⟩ : Fin (n + k - 1)) m ⟨x, hx⟩
    (j.1 ≤ q.1 ∧ q.1 < j.1 + k) ↔ (j.1 + m - 1 ≤ x ∧ x < j.1 + m - 1 + k) := by
  have hij' : i.1 < j.1 := hij
  simp only [boxProj_val_eq_if]; split_ifs <;> omega

private theorem boxProj_comm_outer {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {i j : Fin n} (hij : i < j) {x : ℕ} (hx : x < (n + m - 1) + k - 1)
    (hx' : x < (n + k - 1) + m - 1) :
    boxProj i m (boxProj (⟨j.1 + m - 1, by omega⟩ : Fin (n + m - 1)) k ⟨x, hx⟩) =
      boxProj j k (boxProj (⟨i.1, by omega⟩ : Fin (n + k - 1)) m ⟨x, hx'⟩) := by
  have hij' : i.1 < j.1 := hij
  apply Fin.ext; simp only [boxProj_val_eq_if]; split_ifs <;> omega

private theorem boxProj_comm_midLeft_sub {n m k : ℕ} (hm : 1 ≤ m) (_hk : 1 ≤ k)
    {i j : Fin n} (hij : i < j) {x : ℕ} (hx : x < (n + m - 1) + k - 1)
    (hxim : x < i.1 + m) :
    (boxProj (⟨j.1 + m - 1, by omega⟩ : Fin (n + m - 1)) k ⟨x, hx⟩).1 - i.1 = x - i.1 := by
  have hij' : i.1 < j.1 := hij
  rw [boxProj_val_lt _ _ (by dsimp; omega)]

private theorem boxProj_comm_midRight_sub {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {i j : Fin n} (hij : i < j) {x : ℕ} (hx : x < (n + k - 1) + m - 1)
    (hxj : j.1 + m - 1 ≤ x) :
    (boxProj (⟨i.1, by omega⟩ : Fin (n + k - 1)) m ⟨x, hx⟩).1 - j.1 = x - (j.1 + m - 1) := by
  have hij' : i.1 < j.1 := hij
  rw [boxProj_val_gt _ _ (by dsimp; omega)]; dsimp; omega

/-- Sequential associativity of `posetComp01`:
`(A ∘^{01}_i B) ∘^{01}_{i+j-1} C = A ∘^{01}_i (B ∘^{01}_j C)`. -/
theorem posetComp01_assoc {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (i : Fin n) (j : Fin m)
    (A : PosetMatrix n) (B : PosetMatrix m) (C : PosetMatrix k) :
    posetComp01 (posetComp01 A i B) ⟨i.1 + j.1, by omega⟩ C ≍
      posetComp01 A i (posetComp01 B j C) := by
  have hn : (n + m - 1) + k - 1 = n + (m + k - 1) - 1 := by omega
  refine PosetMatrix.heq_of_forall_apply hn fun r c hr hc ↦ ?_
  have hr' : r < n + (m + k - 1) - 1 := hn ▸ hr
  have hc' : c < n + (m + k - 1) - 1 := hn ▸ hc
  change posetComp01 (posetComp01 A i B) ⟨i.1 + j.1, by omega⟩ C ⟨r, hr⟩ ⟨c, hc⟩ =
    posetComp01 A i (posetComp01 B j C) ⟨r, hr'⟩ ⟨c, hc'⟩
  by_cases hcC : i.1 + j.1 ≤ c ∧ c < i.1 + j.1 + k
  · by_cases hrC : i.1 + j.1 ≤ r ∧ r < i.1 + j.1 + k
    · rw [posetComp01_apply_mid _ _ C hrC.1 hrC.2 hcC.1 hcC.2,
        posetComp01_apply_mid A i _ (by dsimp; omega) (by dsimp; omega)
          (by dsimp; omega) (by dsimp; omega),
        posetComp01_apply_mid B j C (by dsimp; omega) (by dsimp; omega)
          (by dsimp; omega) (by dsimp; omega)]
      exact C.apply_congr (by dsimp; omega) (by dsimp; omega)
    · rw [posetComp01_apply_out_midCol _ _ C hrC hcC.1 hcC.2]
      by_cases hrM : i.1 ≤ r ∧ r < i.1 + (m + k - 1)
      · have hrP := (boxProj_assoc_mid_iff hm hk i j hr).mpr hrM
        rw [posetComp01_apply_mid A i B hrP.1 hrP.2 (by dsimp; omega) (by dsimp; omega),
          posetComp01_apply_mid A i _ hrM.1 hrM.2 (by dsimp; omega) (by dsimp; omega),
          posetComp01_apply_out_midCol B j C (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
        refine ite_zero_congr ?_
          (B.apply_congr (boxProj_assoc_mid_sub hm hk i j hr hrM.1 hrM.2) (by dsimp; omega))
        rw [show (⟨c - (i.1 + j.1), by omega⟩ : Fin k) = ⟨c - i.1 - j.1, by omega⟩ from
          Fin.ext (by simp; omega)]
      · rw [posetComp01_apply_out_midCol A i B (mt (boxProj_assoc_mid_iff hm hk i j hr).mp hrM)
            (by dsimp; omega) (by dsimp; omega),
          posetComp01_apply_out_midCol A i _ hrM (by dsimp; omega) (by dsimp; omega)]
        refine ite_ite_zero_eq ?_
          (A.apply_congr (congr_arg Fin.val (boxProj_assoc_outer hm hk i j hr hr')) rfl)
        rw [show (⟨i.1 + j.1 - i.1, by omega⟩ : Fin m) = j from Fin.ext (by simp),
          show (⟨c - i.1, by omega⟩ : Fin (m + k - 1)) = ⟨j.1 + (c - (i.1 + j.1)), by omega⟩ from
            Fin.ext (by simp; omega)]
        exact isMinimalElem_posetComp01_iff_mid B j C ⟨c - (i.1 + j.1), by omega⟩
  · rw [posetComp01_apply_out_nonMidCol _ _ C hcC]
    by_cases hcM : i.1 ≤ c ∧ c < i.1 + (m + k - 1)
    · have hcP := (boxProj_assoc_mid_iff hm hk i j hc).mpr hcM
      by_cases hrM : i.1 ≤ r ∧ r < i.1 + (m + k - 1)
      · have hrP := (boxProj_assoc_mid_iff hm hk i j hr).mpr hrM
        rw [posetComp01_apply_mid A i B hrP.1 hrP.2 hcP.1 hcP.2,
          posetComp01_apply_mid A i _ hrM.1 hrM.2 hcM.1 hcM.2,
          posetComp01_apply_out_nonMidCol B j C (by dsimp; omega)]
        exact B.apply_congr (boxProj_assoc_mid_sub hm hk i j hr hrM.1 hrM.2)
          (boxProj_assoc_mid_sub hm hk i j hc hcM.1 hcM.2)
      · rw [posetComp01_apply_out_midCol A i B (mt (boxProj_assoc_mid_iff hm hk i j hr).mp hrM)
            hcP.1 hcP.2,
          posetComp01_apply_out_midCol A i _ hrM hcM.1 hcM.2]
        refine ite_zero_congr ?_
          (A.apply_congr (congr_arg Fin.val (boxProj_assoc_outer hm hk i j hr hr')) rfl)
        rw [isMinimalElem_posetComp01_iff hk B j C ⟨c - i.1, by omega⟩,
          and_iff_left (fun h₁ h₂ ↦ absurd ⟨by dsimp at h₁; omega, by dsimp at h₂; omega⟩ hcC)]
        exact iff_of_eq (congrArg (IsMinimalElem B)
          (Fin.ext (boxProj_assoc_mid_sub hm hk i j hc hcM.1 hcM.2)))
    · rw [posetComp01_apply_out_nonMidCol A i B (mt (boxProj_assoc_mid_iff hm hk i j hc).mp hcM),
        posetComp01_apply_out_nonMidCol A i _ hcM,
        boxProj_assoc_outer hm hk i j hr hr', boxProj_assoc_outer hm hk i j hc hc']

/-- Parallel associativity of `posetComp01`:
`(A ∘^{01}_i B) ∘^{01}_{j+m-1} C = (A ∘^{01}_j C) ∘^{01}_i B` for `i < j`. -/
theorem posetComp01_comm {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {i j : Fin n} (hij : i < j)
    (A : PosetMatrix n) (B : PosetMatrix m) (C : PosetMatrix k) :
    posetComp01 (posetComp01 A i B) ⟨j.1 + m - 1, by omega⟩ C ≍
      posetComp01 (posetComp01 A j C) ⟨i.1, by omega⟩ B := by
  have hij' : i.1 < j.1 := hij
  refine PosetMatrix.heq_comm_of_forall_apply hm hk fun r c hr hc hr' hc' ↦ ?_
  by_cases hcB : i.1 ≤ c ∧ c < i.1 + m
  · have hcP := (boxProj_comm_midLeft_iff hm hk hij hc).mpr hcB
    rw [posetComp01_apply_out_nonMidCol _ _ C (by dsimp; omega)]
    by_cases hrB : i.1 ≤ r ∧ r < i.1 + m
    · have hrP := (boxProj_comm_midLeft_iff hm hk hij hr).mpr hrB
      rw [posetComp01_apply_mid A i B hrP.1 hrP.2 hcP.1 hcP.2,
        posetComp01_apply_mid _ _ B hrB.1 hrB.2 hcB.1 hcB.2]
      exact B.apply_congr (boxProj_comm_midLeft_sub hm hk hij hr hrB.2)
        (boxProj_comm_midLeft_sub hm hk hij hc hcB.2)
    · rw [posetComp01_apply_out_midCol A i B (mt (boxProj_comm_midLeft_iff hm hk hij hr).mp hrB)
          hcP.1 hcP.2,
        posetComp01_apply_out_midCol _ _ B hrB hcB.1 hcB.2,
        posetComp01_apply_out_nonMidCol A j C (by dsimp; omega)]
      refine ite_zero_congr ?_
        (A.apply_congr (congr_arg Fin.val (boxProj_comm_outer hm hk hij hr hr'))
          (boxProj_val_lt j k (x := ⟨i.1, by omega⟩) hij).symm)
      exact iff_of_eq (congrArg (IsMinimalElem B)
        (Fin.ext (boxProj_comm_midLeft_sub hm hk hij hc hcB.2)))
  · by_cases hcC : j.1 + m - 1 ≤ c ∧ c < j.1 + m - 1 + k
    · have hcQ := (boxProj_comm_midRight_iff hm hk hij hc').mpr hcC
      rw [posetComp01_apply_out_nonMidCol _ _ B hcB]
      by_cases hrC : j.1 + m - 1 ≤ r ∧ r < j.1 + m - 1 + k
      · have hrQ := (boxProj_comm_midRight_iff hm hk hij hr').mpr hrC
        rw [posetComp01_apply_mid _ _ C hrC.1 hrC.2 hcC.1 hcC.2,
          posetComp01_apply_mid A j C hrQ.1 hrQ.2 hcQ.1 hcQ.2]
        exact C.apply_congr (boxProj_comm_midRight_sub hm hk hij hr' hrC.1).symm
          (boxProj_comm_midRight_sub hm hk hij hc' hcC.1).symm
      · rw [posetComp01_apply_out_midCol _ _ C hrC hcC.1 hcC.2,
          posetComp01_apply_out_nonMidCol A i B (by dsimp; omega),
          posetComp01_apply_out_midCol A j C (mt (boxProj_comm_midRight_iff hm hk hij hr').mp hrC)
            hcQ.1 hcQ.2]
        refine ite_zero_congr ?_
          (A.apply_congr (congr_arg Fin.val (boxProj_comm_outer hm hk hij hr hr'))
            (by rw [boxProj_val_gt i m (by dsimp; omega)]; dsimp; omega))
        exact iff_of_eq (congrArg (IsMinimalElem C)
          (Fin.ext (boxProj_comm_midRight_sub hm hk hij hc' hcC.1).symm))
    · rw [posetComp01_apply_out_nonMidCol _ _ C hcC,
        posetComp01_apply_out_nonMidCol A i B (mt (boxProj_comm_midLeft_iff hm hk hij hc).mp hcB),
        posetComp01_apply_out_nonMidCol _ _ B hcB,
        posetComp01_apply_out_nonMidCol A j C (mt (boxProj_comm_midRight_iff hm hk hij hc').mp hcC),
        boxProj_comm_outer hm hk hij hr hr', boxProj_comm_outer hm hk hij hc hc']


/-- Left unitality of `posetComp01`: `[1] ∘^{01}_1 A ≍ A` for `1 ≤ n`. -/
theorem idOne_posetComp01 {n : ℕ} (hn : 1 ≤ n) (A : PosetMatrix n) :
    posetComp01 PosetMatrix.idOne ⟨0, Nat.one_pos⟩ A ≍ A := by
  have h1 : 1 + n - 1 = n := by omega
  refine PosetMatrix.heq_of_forall_apply h1 fun r c hr hc ↦ ?_
  have hr' : r < n := h1 ▸ hr
  have hc' : c < n := h1 ▸ hc
  change posetComp01 PosetMatrix.idOne ⟨0, Nat.one_pos⟩ A ⟨r, hr⟩ ⟨c, hc⟩ = A ⟨r, hr'⟩ ⟨c, hc'⟩
  rw [posetComp01_apply_mid PosetMatrix.idOne _ A (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega)]
  exact A.apply_congr rfl rfl

/-- Right unitality of `posetComp01`: `A ∘^{01}_i [1] = A`. -/
@[simp] theorem posetComp01_idOne {n : ℕ} (i : Fin n) (A : PosetMatrix n) :
    posetComp01 A i PosetMatrix.idOne = A := by
  ext r c
  by_cases hc : i.1 ≤ c.1 ∧ c.1 < i.1 + 1
  · by_cases hr : i.1 ≤ r.1 ∧ r.1 < i.1 + 1
    · rw [posetComp01_apply_mid A i PosetMatrix.idOne hr.1 hr.2 hc.1 hc.2, PosetMatrix.idOne_apply]
      rw [Fin.ext (by omega : r.1 = i.1), Fin.ext (by omega : c.1 = i.1), A.apply_diag]
    · rw [posetComp01_apply_out_midCol A i PosetMatrix.idOne hr hc.1 hc.2]
      have hmin : IsMinimalElem PosetMatrix.idOne ⟨c.1 - i.1, by omega⟩ :=
        isMinimalElem_iff_zero_or_rowLeft_eq_zero.mpr (Or.inl (by dsimp; omega))
      rw [ite_eq_left_iff.mpr fun hno ↦ absurd hmin hno]
      exact A.apply_congr (by simp only [boxProj_val_eq_if]; split_ifs <;> omega) (by omega)
  · rw [posetComp01_apply_out_nonMidCol A i PosetMatrix.idOne hc]
    exact A.apply_congr
      (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
      (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)

/-- The minimal-element grafting nonsymmetric set operad on poset matrices (`∘^{01}_i`). -/
@[expose] def posetComp01Operad : SetOperad where
  Op := PosetMatrix
  unit := PosetMatrix.idOne
  partialComp _hm i A B := posetComp01 A i B
  partialComp_assoc hm hk i j A B C := posetComp01_assoc hm hk i j A B C
  partialComp_comm hm hk _ _ hij A B C := posetComp01_comm hm hk hij A B C
  unit_partialComp hn A := idOne_posetComp01 hn A
  partialComp_unit i A := posetComp01_idOne i A

/-! ### 2. Third Set Operad: Maximal-Element Grafting (`\PosetComposition{1}{0}_i`) -/

private theorem eq_of_isMaximalElem_of_apply_eq_one {m : ℕ} {B : PosetMatrix m} {b b' : Fin m}
    (hb' : IsMaximalElem B b') (h : B b b' = 1) : b = b' := by
  rcases eq_or_lt_of_le (B.le_of_apply_eq_one h) with heq | hlt
  · exact heq.symm
  · have := isMaximalElem_iff_forall_gt.mp hb' b hlt; omega

/-- Maximal-element grafting block `\mathrm{Max}_i(A, B)` of size `m × i`: row `r` is `A_{(i)}` if
`r` is maximal in `B.Poset`, and `0` otherwise. -/
@[expose] def maxBlock {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) :
    Matrix (Fin m) (Fin i.1) ℕ :=
  Matrix.of fun r c ↦ if IsMaximalElem B r then rowLeft A i 0 c else 0

@[simp, grind =] theorem maxBlock_apply {n m : ℕ} (A : PosetMatrix n) (i : Fin n)
    (B : PosetMatrix m) (r : Fin m) (c : Fin i.1) :
    maxBlock A i B r c = if IsMaximalElem B r then rowLeft A i 0 c else 0 := rfl

theorem isPosetMatrix_posetComp10 {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) :
    IsPosetMatrix (partialCompMatrix A i B (maxBlock A i B) (repColBelow m A i)) := by
  refine isPosetMatrix_partialCompMatrix A i B (maxBlock A i B) (repColBelow m A i)
    (fun _ c ↦ by
      simp only [maxBlock_apply]
      split_ifs <;> [exact rowLeft_apply_eq_zero_or_one A i 0 c; exact Or.inl rfl])
    (fun _ _ ↦ A.apply_eq_zero_or_one _ _)
    (fun b c c' hU hTL ↦ ?_) (fun b b' c hBB' hU ↦ ?_) (fun r b c hV hU ↦ ?_)
    (fun _ _ _ h1 _ ↦ h1) (fun _ _ _ h1 h2 ↦ blockBR_trans_colBelow A i h1 h2)
  · simp only [maxBlock_apply] at hU ⊢; split_ifs at hU with hmax
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmax h]; exact rowLeft_trans_blockTL A i hU hTL
  · simp only [maxBlock_apply] at hU ⊢; split_ifs at hU with hmax
    cases eq_of_isMaximalElem_of_apply_eq_one hmax hBB'
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmax h]; exact hU
  · simp only [maxBlock_apply] at hU; split_ifs at hU with hmax
    exact blockBL_eq_one_of_colBelow_of_rowLeft A i hV hU

/-- Maximal-grafting partial composition `A ∘^{10}_i B : PosetMatrix (n + m - 1)` with
`U_i = maxBlock A i B` and `V_i = repColBelow m A i`. -/
@[expose] def posetComp10 {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) :
    PosetMatrix (n + m - 1) where
  toMatrix := partialCompMatrix A i B (maxBlock A i B) (repColBelow m A i)
  isPosetMatrix := by exact isPosetMatrix_posetComp10 A i B

@[simp] theorem posetComp10_toMatrix {n m : ℕ} (A : PosetMatrix n) (i : Fin n)
    (B : PosetMatrix m) :
    (posetComp10 A i B).toMatrix = partialCompMatrix A i B (maxBlock A i B) (repColBelow m A i) :=
  rfl

theorem posetComp10_apply_mid {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m)
    {r c : Fin (n + m - 1)} (hr₁ : i.1 ≤ r.1) (hr₂ : r.1 < i.1 + m)
    (hc₁ : i.1 ≤ c.1) (hc₂ : c.1 < i.1 + m) :
    posetComp10 A i B r c = B ⟨r.1 - i.1, by omega⟩ ⟨c.1 - i.1, by omega⟩ :=
  partialBlockMatrix_apply_mid_mid A i B (maxBlock A i B) (blockBL A i) (repColBelow m A i)
    hr₁ hr₂ hc₁ hc₂

theorem posetComp10_apply_out_midRow {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m)
    {r c : Fin (n + m - 1)} (hr₁ : i.1 ≤ r.1) (hr₂ : r.1 < i.1 + m)
    (hc : ¬ (i.1 ≤ c.1 ∧ c.1 < i.1 + m)) :
    posetComp10 A i B r c =
      if IsMaximalElem B ⟨r.1 - i.1, by omega⟩ then A i (boxProj i m c) else 0 := by
  change partialBlockMatrix A i B (maxBlock A i B) (blockBL A i) (repColBelow m A i) r c = _
  by_cases hc₁ : c.1 < i.1
  · rw [partialBlockMatrix_apply_mid_lt A i B _ _ _ hr₁ hr₂ hc₁, maxBlock_apply, rowLeft_apply]
    exact ite_zero_congr Iff.rfl (A.apply_congr rfl (boxProj_val_lt i m hc₁).symm)
  · have hc₂ : i.1 + m ≤ c.1 := by omega
    rw [partialBlockMatrix_apply_mid_gt A i B _ _ _ hr₁ hr₂ hc₂]
    have hA0 : A i (boxProj i m c) = 0 :=
      A.apply_eq_zero_of_lt (by rw [Fin.lt_def, boxProj_val_gt i m hc₂]; omega)
    rw [hA0]; split_ifs <;> rfl

theorem posetComp10_apply_out_nonMidRow {n m : ℕ} (A : PosetMatrix n) (i : Fin n)
    (B : PosetMatrix m) {r c : Fin (n + m - 1)} (hr : ¬ (i.1 ≤ r.1 ∧ r.1 < i.1 + m)) :
    posetComp10 A i B r c = A (boxProj i m r) (boxProj i m c) := by
  change partialBlockMatrix A i B (maxBlock A i B) (blockBL A i) (repColBelow m A i) r c = _
  rw [partialBlockMatrix_eq_of_not_mid_row A i B (maxBlock A i B) (repRowLeft m A i) _ _ hr]
  exact posetBox_apply_of_not_mid A i B (by omega)

/-- Unified maximal-element characterization of `posetComp10 B j C` when `1 ≤ k`. -/
theorem isMaximalElem_posetComp10_iff {m k : ℕ} (hk : 1 ≤ k) (B : PosetMatrix m) (j : Fin m)
    (C : PosetMatrix k) (x : Fin (m + k - 1)) :
    IsMaximalElem (posetComp10 B j C) x ↔
      IsMaximalElem B (boxProj j k x) ∧
        ∀ (hx₁ : j.1 ≤ x.1) (hx₂ : x.1 < j.1 + k), IsMaximalElem C ⟨x.1 - j.1, by omega⟩ := by
  simp only [isMaximalElem_iff_forall_gt]
  by_cases hx₁ : x.1 < j.1
  · rw [and_iff_left (fun h₁ _ ↦ absurd h₁ (not_le_of_gt hx₁))]
    refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
    · have hxy' : x.1 < y.1 := by rw [← boxProj_val_lt j k hx₁]; exact hy
      rcases lt_trichotomy y.1 j.1 with hylt | hyeq | hygt
      · have hyx := h ⟨y.1, by omega⟩ (by rw [Fin.lt_def]; exact hxy')
        rw [posetComp10_apply_out_nonMidRow B j C (by dsimp; omega)] at hyx
        exact (B.apply_congr (boxProj_val_lt j k hylt) rfl).symm.trans hyx
      · have hyx := h ⟨j.1 + k - 1, by omega⟩ (by rw [Fin.lt_def]; dsimp; omega)
        rw [posetComp10_apply_out_midRow B j C (by dsimp; omega) (by dsimp; omega)
          (by omega)] at hyx
        have hmaxL : IsMaximalElem C ⟨(⟨j.1 + k - 1, by omega⟩ : Fin (m + k - 1)).1 - j.1,
            by dsimp; omega⟩ :=
          isMaximalElem_iff_last_or_colBelow_eq_zero.mpr (Or.inl (by dsimp; omega))
        rw [ite_eq_left_iff.mpr fun hno ↦ absurd hmaxL hno] at hyx
        exact (B.apply_congr hyeq rfl).trans hyx
      · have hyx := h ⟨y.1 + k - 1, by omega⟩ (by rw [Fin.lt_def]; dsimp; omega)
        rw [posetComp10_apply_out_nonMidRow B j C (by dsimp; omega)] at hyx
        exact (B.apply_congr
          (by simp only [boxProj_val_eq_if]; split_ifs <;> omega) rfl).symm.trans hyx
    · have hxy' : x.1 < y.1 := hy
      by_cases hymid : j.1 ≤ y.1 ∧ y.1 < j.1 + k
      · rw [posetComp10_apply_out_midRow B j C hymid.1 hymid.2 (by omega)]
        have hBj : B j (boxProj j k x) = 0 :=
          h j (by rw [Fin.lt_def, boxProj_val_lt j k hx₁]; exact hx₁)
        rw [hBj]; split_ifs <;> rfl
      · rw [posetComp10_apply_out_nonMidRow B j C hymid]
        exact h _ (by rw [Fin.lt_def]; simp only [boxProj_val_eq_if]; split_ifs <;> omega)
  · by_cases hx₂ : x.1 < j.1 + k
    · have hx₁' : j.1 ≤ x.1 := le_of_not_gt hx₁
      rw [boxProj_eq_self_of_mid j k hx₁' hx₂]
      refine ⟨fun h ↦ ⟨fun y hy ↦ ?_, fun _ _ y hy ↦ ?_⟩, fun ⟨hB, hC⟩ y hy ↦ ?_⟩
      · have hy' : j.1 < y.1 := hy
        have hyx := h ⟨y.1 + k - 1, by omega⟩ (by rw [Fin.lt_def]; dsimp; omega)
        rw [posetComp10_apply_out_nonMidRow B j C (by dsimp; omega),
          boxProj_eq_self_of_mid j k hx₁' hx₂] at hyx
        exact (B.apply_congr
          (by simp only [boxProj_val_eq_if]; split_ifs <;> omega) rfl).symm.trans hyx
      · have hy' : x.1 - j.1 < y.1 := hy
        have hyx := h ⟨j.1 + y.1, by omega⟩ (by rw [Fin.lt_def]; dsimp; omega)
        rw [posetComp10_apply_mid B j C (by dsimp; omega) (by dsimp; omega) hx₁' hx₂] at hyx
        exact (C.apply_congr (by dsimp; omega) rfl).symm.trans hyx
      · have hxy' : x.1 < y.1 := hy
        by_cases hy₂ : y.1 < j.1 + k
        · rw [posetComp10_apply_mid B j C (by omega) hy₂ hx₁' hx₂]
          exact hC hx₁' hx₂ _ (by rw [Fin.lt_def]; dsimp; omega)
        · rw [posetComp10_apply_out_nonMidRow B j C (by omega),
            boxProj_eq_self_of_mid j k hx₁' hx₂]
          exact hB _ (by rw [Fin.lt_def]; simp only [boxProj_val_eq_if]; split_ifs <;> omega)
    · have hxge : j.1 + k ≤ x.1 := le_of_not_gt hx₂
      rw [and_iff_left (fun _ h₂ ↦ absurd h₂ hx₂)]
      refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
      · have hyx' : (boxProj j k x).1 < y.1 := hy
        rw [boxProj_val_gt j k hxge] at hyx'
        have hyx := h ⟨y.1 + k - 1, by omega⟩ (by rw [Fin.lt_def]; dsimp; omega)
        rw [posetComp10_apply_out_nonMidRow B j C (by dsimp; omega)] at hyx
        exact (B.apply_congr
          (by simp only [boxProj_val_eq_if]; split_ifs <;> omega) rfl).symm.trans hyx
      · have hxy' : x.1 < y.1 := hy
        rw [posetComp10_apply_out_nonMidRow B j C (by omega)]
        exact h _ (by rw [Fin.lt_def]; simp only [boxProj_val_eq_if]; split_ifs <;> omega)

theorem isMaximalElem_posetComp10_iff_lt {m k : ℕ} (hk : 1 ≤ k) (B : PosetMatrix m) (j : Fin m)
    (C : PosetMatrix k) {x : Fin (m + k - 1)} (hx : x.1 < j.1) :
    IsMaximalElem (posetComp10 B j C) x ↔ IsMaximalElem B ⟨x.1, Nat.lt_trans hx j.2⟩ := by
  rw [isMaximalElem_posetComp10_iff hk B j C x,
    show boxProj j k x = ⟨x.1, Nat.lt_trans hx j.2⟩ from Fin.ext (boxProj_val_lt j k hx),
    and_iff_left (fun h₁ _ ↦ absurd h₁ (not_le_of_gt hx))]

theorem isMaximalElem_posetComp10_iff_mid {m k : ℕ} (B : PosetMatrix m) (j : Fin m)
    (C : PosetMatrix k) (r : Fin k) :
    IsMaximalElem (posetComp10 B j C) ⟨j.1 + r.1, by omega⟩ ↔
      IsMaximalElem B j ∧ IsMaximalElem C r := by
  have hk : 1 ≤ k := by have := r.2; omega
  rw [isMaximalElem_posetComp10_iff hk B j C ⟨j.1 + r.1, by omega⟩,
    boxProj_eq_self_of_mid j k (by dsimp; omega) (by dsimp; omega)]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h _ _ ↦ ?_⟩
  · convert h (by dsimp; omega) (by dsimp; omega); dsimp; omega
  · convert h; dsimp; omega

theorem isMaximalElem_posetComp10_iff_ge {m k : ℕ} (hk : 1 ≤ k) (B : PosetMatrix m) (j : Fin m)
    (C : PosetMatrix k) {x : Fin (m + k - 1)} (hx : j.1 + k ≤ x.1) :
    IsMaximalElem (posetComp10 B j C) x ↔ IsMaximalElem B ⟨x.1 - k + 1, by omega⟩ := by
  rw [isMaximalElem_posetComp10_iff hk B j C x,
    show boxProj j k x = ⟨x.1 - k + 1, by omega⟩ from
      Fin.ext (by dsimp; simp only [boxProj_val_eq_if]; split_ifs <;> omega),
    and_iff_left (fun _ h₂ ↦ absurd h₂ (not_lt_of_ge hx))]

/-- Sequential associativity of `posetComp10`:
`(A ∘^{10}_i B) ∘^{10}_{i+j-1} C = A ∘^{10}_i (B ∘^{10}_j C)`. -/
theorem posetComp10_assoc {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (i : Fin n) (j : Fin m)
    (A : PosetMatrix n) (B : PosetMatrix m) (C : PosetMatrix k) :
    posetComp10 (posetComp10 A i B) ⟨i.1 + j.1, by omega⟩ C ≍
      posetComp10 A i (posetComp10 B j C) := by
  have hn : (n + m - 1) + k - 1 = n + (m + k - 1) - 1 := by omega
  refine PosetMatrix.heq_of_forall_apply hn fun r c hr hc ↦ ?_
  have hr' : r < n + (m + k - 1) - 1 := hn ▸ hr
  have hc' : c < n + (m + k - 1) - 1 := hn ▸ hc
  change posetComp10 (posetComp10 A i B) ⟨i.1 + j.1, by omega⟩ C ⟨r, hr⟩ ⟨c, hc⟩ =
    posetComp10 A i (posetComp10 B j C) ⟨r, hr'⟩ ⟨c, hc'⟩
  by_cases hrC : i.1 + j.1 ≤ r ∧ r < i.1 + j.1 + k
  · by_cases hcC : i.1 + j.1 ≤ c ∧ c < i.1 + j.1 + k
    · rw [posetComp10_apply_mid _ _ C hrC.1 hrC.2 hcC.1 hcC.2,
        posetComp10_apply_mid A i _ (by dsimp; omega) (by dsimp; omega)
          (by dsimp; omega) (by dsimp; omega),
        posetComp10_apply_mid B j C (by dsimp; omega) (by dsimp; omega)
          (by dsimp; omega) (by dsimp; omega)]
      exact C.apply_congr (by dsimp; omega) (by dsimp; omega)
    · rw [posetComp10_apply_out_midRow _ _ C hrC.1 hrC.2 hcC]
      by_cases hcM : i.1 ≤ c ∧ c < i.1 + (m + k - 1)
      · have hcP := (boxProj_assoc_mid_iff hm hk i j hc).mpr hcM
        rw [posetComp10_apply_mid A i B (by dsimp; omega) (by dsimp; omega) hcP.1 hcP.2,
          posetComp10_apply_mid A i _ (by dsimp; omega) (by dsimp; omega) hcM.1 hcM.2,
          posetComp10_apply_out_midRow B j C (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
        refine ite_zero_congr ?_
          (B.apply_congr (by dsimp; omega) (boxProj_assoc_mid_sub hm hk i j hc hcM.1 hcM.2))
        rw [show (⟨r - (i.1 + j.1), by omega⟩ : Fin k) = ⟨r - i.1 - j.1, by omega⟩ from
          Fin.ext (by simp; omega)]
      · rw [posetComp10_apply_out_midRow A i B (by dsimp; omega) (by dsimp; omega)
            (mt (boxProj_assoc_mid_iff hm hk i j hc).mp hcM),
          posetComp10_apply_out_midRow A i _ (by dsimp; omega) (by dsimp; omega) hcM]
        refine ite_ite_zero_eq ?_
          (A.apply_congr rfl (congr_arg Fin.val (boxProj_assoc_outer hm hk i j hc hc')))
        rw [show (⟨i.1 + j.1 - i.1, by omega⟩ : Fin m) = j from Fin.ext (by simp),
          show (⟨r - i.1, by omega⟩ : Fin (m + k - 1)) = ⟨j.1 + (r - (i.1 + j.1)), by omega⟩ from
            Fin.ext (by simp; omega)]
        exact isMaximalElem_posetComp10_iff_mid B j C ⟨r - (i.1 + j.1), by omega⟩
  · rw [posetComp10_apply_out_nonMidRow _ _ C hrC]
    by_cases hrM : i.1 ≤ r ∧ r < i.1 + (m + k - 1)
    · have hrP := (boxProj_assoc_mid_iff hm hk i j hr).mpr hrM
      by_cases hcM : i.1 ≤ c ∧ c < i.1 + (m + k - 1)
      · have hcP := (boxProj_assoc_mid_iff hm hk i j hc).mpr hcM
        rw [posetComp10_apply_mid A i B hrP.1 hrP.2 hcP.1 hcP.2,
          posetComp10_apply_mid A i _ hrM.1 hrM.2 hcM.1 hcM.2,
          posetComp10_apply_out_nonMidRow B j C (by dsimp; omega)]
        exact B.apply_congr (boxProj_assoc_mid_sub hm hk i j hr hrM.1 hrM.2)
          (boxProj_assoc_mid_sub hm hk i j hc hcM.1 hcM.2)
      · rw [posetComp10_apply_out_midRow A i B hrP.1 hrP.2
            (mt (boxProj_assoc_mid_iff hm hk i j hc).mp hcM),
          posetComp10_apply_out_midRow A i _ hrM.1 hrM.2 hcM]
        refine ite_zero_congr ?_
          (A.apply_congr rfl (congr_arg Fin.val (boxProj_assoc_outer hm hk i j hc hc')))
        rw [isMaximalElem_posetComp10_iff hk B j C ⟨r - i.1, by omega⟩,
          and_iff_left (fun h₁ h₂ ↦ absurd ⟨by dsimp at h₁; omega, by dsimp at h₂; omega⟩ hrC)]
        exact iff_of_eq (congrArg (IsMaximalElem B)
          (Fin.ext (boxProj_assoc_mid_sub hm hk i j hr hrM.1 hrM.2)))
    · rw [posetComp10_apply_out_nonMidRow A i B (mt (boxProj_assoc_mid_iff hm hk i j hr).mp hrM),
        posetComp10_apply_out_nonMidRow A i _ hrM,
        boxProj_assoc_outer hm hk i j hr hr', boxProj_assoc_outer hm hk i j hc hc']

/-- Parallel associativity of `posetComp10`:
`(A ∘^{10}_i B) ∘^{10}_{j+m-1} C = (A ∘^{10}_j C) ∘^{10}_i B` for `i < j`. -/
theorem posetComp10_comm {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {i j : Fin n} (hij : i < j)
    (A : PosetMatrix n) (B : PosetMatrix m) (C : PosetMatrix k) :
    posetComp10 (posetComp10 A i B) ⟨j.1 + m - 1, by omega⟩ C ≍
      posetComp10 (posetComp10 A j C) ⟨i.1, by omega⟩ B := by
  have hij' : i.1 < j.1 := hij
  refine PosetMatrix.heq_comm_of_forall_apply hm hk fun r c hr hc hr' hc' ↦ ?_
  by_cases hrB : i.1 ≤ r ∧ r < i.1 + m
  · have hrP := (boxProj_comm_midLeft_iff hm hk hij hr).mpr hrB
    rw [posetComp10_apply_out_nonMidRow _ _ C (by dsimp; omega)]
    by_cases hcB : i.1 ≤ c ∧ c < i.1 + m
    · have hcP := (boxProj_comm_midLeft_iff hm hk hij hc).mpr hcB
      rw [posetComp10_apply_mid A i B hrP.1 hrP.2 hcP.1 hcP.2,
        posetComp10_apply_mid _ _ B hrB.1 hrB.2 hcB.1 hcB.2]
      exact B.apply_congr (boxProj_comm_midLeft_sub hm hk hij hr hrB.2)
        (boxProj_comm_midLeft_sub hm hk hij hc hcB.2)
    · rw [posetComp10_apply_out_midRow A i B hrP.1 hrP.2
          (mt (boxProj_comm_midLeft_iff hm hk hij hc).mp hcB),
        posetComp10_apply_out_midRow _ _ B hrB.1 hrB.2 hcB,
        posetComp10_apply_out_nonMidRow A j C (by dsimp; omega)]
      refine ite_zero_congr ?_
        (A.apply_congr (boxProj_val_lt j k (x := ⟨i.1, by omega⟩) hij).symm
          (congr_arg Fin.val (boxProj_comm_outer hm hk hij hc hc')))
      exact iff_of_eq (congrArg (IsMaximalElem B)
        (Fin.ext (boxProj_comm_midLeft_sub hm hk hij hr hrB.2)))
  · by_cases hrC : j.1 + m - 1 ≤ r ∧ r < j.1 + m - 1 + k
    · have hrQ := (boxProj_comm_midRight_iff hm hk hij hr').mpr hrC
      rw [posetComp10_apply_out_nonMidRow _ _ B hrB]
      by_cases hcC : j.1 + m - 1 ≤ c ∧ c < j.1 + m - 1 + k
      · have hcQ := (boxProj_comm_midRight_iff hm hk hij hc').mpr hcC
        rw [posetComp10_apply_mid _ _ C hrC.1 hrC.2 hcC.1 hcC.2,
          posetComp10_apply_mid A j C hrQ.1 hrQ.2 hcQ.1 hcQ.2]
        exact C.apply_congr (boxProj_comm_midRight_sub hm hk hij hr' hrC.1).symm
          (boxProj_comm_midRight_sub hm hk hij hc' hcC.1).symm
      · rw [posetComp10_apply_out_midRow _ _ C hrC.1 hrC.2 hcC,
          posetComp10_apply_out_nonMidRow A i B (by dsimp; omega),
          posetComp10_apply_out_midRow A j C hrQ.1 hrQ.2
            (mt (boxProj_comm_midRight_iff hm hk hij hc').mp hcC)]
        refine ite_zero_congr ?_
          (A.apply_congr (by rw [boxProj_val_gt i m (by dsimp; omega)]; dsimp; omega)
            (congr_arg Fin.val (boxProj_comm_outer hm hk hij hc hc')))
        exact iff_of_eq (congrArg (IsMaximalElem C)
          (Fin.ext (boxProj_comm_midRight_sub hm hk hij hr' hrC.1).symm))
    · rw [posetComp10_apply_out_nonMidRow _ _ C hrC,
        posetComp10_apply_out_nonMidRow A i B (mt (boxProj_comm_midLeft_iff hm hk hij hr).mp hrB),
        posetComp10_apply_out_nonMidRow _ _ B hrB,
        posetComp10_apply_out_nonMidRow A j C (mt (boxProj_comm_midRight_iff hm hk hij hr').mp hrC),
        boxProj_comm_outer hm hk hij hr hr', boxProj_comm_outer hm hk hij hc hc']

/-- Left unitality of `posetComp10`: `[1] ∘^{10}_1 A ≍ A` for `1 ≤ n`. -/
theorem idOne_posetComp10 {n : ℕ} (hn : 1 ≤ n) (A : PosetMatrix n) :
    posetComp10 PosetMatrix.idOne ⟨0, Nat.one_pos⟩ A ≍ A := by
  have h1 : 1 + n - 1 = n := by omega
  refine PosetMatrix.heq_of_forall_apply h1 fun r c hr hc ↦ ?_
  have hr' : r < n := h1 ▸ hr
  have hc' : c < n := h1 ▸ hc
  change posetComp10 PosetMatrix.idOne ⟨0, Nat.one_pos⟩ A ⟨r, hr⟩ ⟨c, hc⟩ = A ⟨r, hr'⟩ ⟨c, hc'⟩
  rw [posetComp10_apply_mid PosetMatrix.idOne _ A (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega)]
  exact A.apply_congr rfl rfl

/-- Right unitality of `posetComp10`: `A ∘^{10}_i [1] = A`. -/
@[simp] theorem posetComp10_idOne {n : ℕ} (i : Fin n) (A : PosetMatrix n) :
    posetComp10 A i PosetMatrix.idOne = A := by
  ext r c
  by_cases hr : i.1 ≤ r.1 ∧ r.1 < i.1 + 1
  · by_cases hc : i.1 ≤ c.1 ∧ c.1 < i.1 + 1
    · rw [posetComp10_apply_mid A i PosetMatrix.idOne hr.1 hr.2 hc.1 hc.2, PosetMatrix.idOne_apply]
      rw [Fin.ext (by omega : r.1 = i.1), Fin.ext (by omega : c.1 = i.1), A.apply_diag]
    · rw [posetComp10_apply_out_midRow A i PosetMatrix.idOne hr.1 hr.2 hc]
      have hmax : IsMaximalElem PosetMatrix.idOne ⟨r.1 - i.1, by omega⟩ :=
        isMaximalElem_iff_last_or_colBelow_eq_zero.mpr (Or.inl (by dsimp; omega))
      rw [ite_eq_left_iff.mpr fun hno ↦ absurd hmax hno]
      exact A.apply_congr (by omega) (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
  · rw [posetComp10_apply_out_nonMidRow A i PosetMatrix.idOne hr]
    exact A.apply_congr
      (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
      (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)

/-- The maximal-element grafting nonsymmetric set operad on poset matrices (`∘^{10}_i`). -/
@[expose] def posetComp10Operad : SetOperad where
  Op := PosetMatrix
  unit := PosetMatrix.idOne
  partialComp _hm i A B := posetComp10 A i B
  partialComp_assoc hm hk i j A B C := posetComp10_assoc hm hk i j A B C
  partialComp_comm hm hk _ _ hij A B C := posetComp10_comm hm hk hij A B C
  unit_partialComp hn A := idOne_posetComp10 hn A
  partialComp_unit i A := posetComp10_idOne i A

/-! ### 3. Min-Max Composition (`\PosetComposition{1}{1}_i`), Examples, and Non-Operadicity -/

theorem isPosetMatrix_posetComp11 {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) :
    IsPosetMatrix (partialCompMatrix A i B (maxBlock A i B) (minBlock A i B)) := by
  refine isPosetMatrix_partialCompMatrix A i B (maxBlock A i B) (minBlock A i B)
    (fun _ c ↦ by
      simp only [maxBlock_apply]
      split_ifs <;> [exact rowLeft_apply_eq_zero_or_one A i 0 c; exact Or.inl rfl])
    (fun r _ ↦ by
      simp only [minBlock_apply]
      split_ifs <;> [exact colBelow_apply_eq_zero_or_one A i r 0; exact Or.inl rfl])
    (fun b c c' hU hTL ↦ ?_) (fun b b' c hBB' hU ↦ ?_) (fun r b c hV hU ↦ ?_)
    (fun r b b' hV hBB' ↦ ?_) (fun r r' b hBR hV ↦ ?_)
  · simp only [maxBlock_apply] at hU ⊢; split_ifs at hU with hmax
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmax h]; exact rowLeft_trans_blockTL A i hU hTL
  · simp only [maxBlock_apply] at hU ⊢; split_ifs at hU with hmax
    cases eq_of_isMaximalElem_of_apply_eq_one hmax hBB'
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmax h]; exact hU
  · simp only [minBlock_apply, maxBlock_apply] at hV hU; split_ifs at hV hU with hmin hmax
    exact blockBL_eq_one_of_colBelow_of_rowLeft A i hV hU
  · simp only [minBlock_apply] at hV ⊢; split_ifs at hV with hmin
    cases eq_of_isMinimalElem_of_apply_eq_one hmin hBB'
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmin h]; exact hV
  · simp only [minBlock_apply] at hV ⊢; split_ifs at hV with hmin
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmin h]; exact blockBR_trans_colBelow A i hBR hV

/-- Simultaneous minimal/maximal-grafting partial composition
`A ∘^{11}_i B : PosetMatrix (n + m - 1)` with `U_i = maxBlock A i B` and `V_i = minBlock A i B`. -/
@[expose] def posetComp11 {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) :
    PosetMatrix (n + m - 1) where
  toMatrix := partialCompMatrix A i B (maxBlock A i B) (minBlock A i B)
  isPosetMatrix := by exact isPosetMatrix_posetComp11 A i B

@[simp] theorem posetComp11_toMatrix {n m : ℕ} (A : PosetMatrix n) (i : Fin n)
    (B : PosetMatrix m) :
    (posetComp11 A i B).toMatrix = partialCompMatrix A i B (maxBlock A i B) (minBlock A i B) :=
  rfl

/-- Benchmark `4 × 4` diamond poset matrix `1 0 0 0; 1 1 0 0; 1 0 1 0; 1 1 1 1` (Example 2.9). -/
@[expose] def example29A : PosetMatrix 4 where
  toMatrix := Matrix.of fun r c ↦
    match r.1, c.1 with
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => 1
    | _, _ => 0
  isPosetMatrix := by decide

/-- Benchmark `3 × 3` V-shaped poset matrix `1 0 0; 1 1 0; 1 0 1` (Example 2.9). -/
@[expose] def example29B : PosetMatrix 3 where
  toMatrix := Matrix.of fun r c ↦
    match r.1, c.1 with
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 2 => 1
    | _, _ => 0
  isPosetMatrix := by decide

/-- Benchmark `2 × 2` chain poset matrix `1 0; 1 1` (Example 2.9). -/
@[expose] def example29C : PosetMatrix 2 := PosetMatrix.chain 2

theorem posetBox_example29 :
    (posetBox example29A 1 example29B).toMatrix =
      Matrix.of fun r c : Fin 6 ↦
        match r.1, c.1 with
        | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 3 | 4, 0 | 4, 4 => 1
        | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 => 1
        | _, _ => 0 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

theorem posetComp01_example29 :
    (posetComp01 example29A 1 example29B).toMatrix =
      Matrix.of fun r c : Fin 6 ↦
        match r.1, c.1 with
        | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 3 | 4, 0 | 4, 4 => 1
        | 5, 0 | 5, 1 | 5, 4 | 5, 5 => 1
        | _, _ => 0 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

theorem posetComp10_example29 :
    (posetComp10 example29A 1 example29B).toMatrix =
      Matrix.of fun r c : Fin 6 ↦
        match r.1, c.1 with
        | 0, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 3 | 4, 0 | 4, 4 => 1
        | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 => 1
        | _, _ => 0 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

theorem posetComp11_example29 :
    (posetComp11 example29A 1 example29B).toMatrix =
      Matrix.of fun r c : Fin 6 ↦
        match r.1, c.1 with
        | 0, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 3 | 4, 0 | 4, 4 => 1
        | 5, 0 | 5, 1 | 5, 4 | 5, 5 => 1
        | _, _ => 0 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

private theorem setOperad_partialComp_heq {O₁ O₂ : SetOperad} (h : O₁ = O₂) {n m : ℕ}
    (hm : 1 ≤ m) (i : Fin n) (A : O₁.Op n) (B : O₁.Op m) (A' : O₂.Op n) (B' : O₂.Op m)
    (hA : A ≍ A') (hB : B ≍ B') :
    O₁.partialComp hm i A B ≍ O₂.partialComp hm i A' B' := by
  subst h; cases hA; cases hB; exact HEq.rfl

theorem posetBoxOperad_ne_posetComp01Operad : posetBoxOperad ≠ posetComp01Operad := by
  intro h
  have hcomp : posetBox example29A 1 example29B = posetComp01 example29A 1 example29B :=
    eq_of_heq (setOperad_partialComp_heq h (by omega) 1 example29A example29B
      example29A example29B HEq.rfl HEq.rfl)
  have h52 := congr_arg (fun M : PosetMatrix 6 ↦ M 5 2) hcomp
  revert h52; decide

theorem posetBoxOperad_ne_posetComp10Operad : posetBoxOperad ≠ posetComp10Operad := by
  intro h
  have hcomp : posetBox example29A 1 example29B = posetComp10 example29A 1 example29B :=
    eq_of_heq (setOperad_partialComp_heq h (by omega) 1 example29A example29B
      example29A example29B HEq.rfl HEq.rfl)
  have h10 := congr_arg (fun M : PosetMatrix 6 ↦ M 1 0) hcomp
  revert h10; decide

theorem posetComp01Operad_ne_posetComp10Operad : posetComp01Operad ≠ posetComp10Operad := by
  intro h
  have hcomp : posetComp01 example29A 1 example29B = posetComp10 example29A 1 example29B :=
    eq_of_heq (setOperad_partialComp_heq h (by omega) 1 example29A example29B
      example29A example29B HEq.rfl HEq.rfl)
  have h10 := congr_arg (fun M : PosetMatrix 6 ↦ M 1 0) hcomp
  revert h10; decide

theorem posetComp11_example29_lhs_apply :
    posetComp11 (posetComp11 example29A 1 example29B) 3 example29C 6 3 = 0 := by decide

theorem posetComp11_example29_rhs_apply :
    posetComp11 example29A 1 (posetComp11 example29B 2 example29C) 6 3 = 1 := by decide

/-- The simultaneous minimal/maximal grafting operation `posetComp11` violates sequential
associativity: for `A = example29A`, `B = example29B`, `C = example29C`, `i = 1` (1-indexed `2`),
and `j = 2` (1-indexed `3`), `(A ∘^{11}_i B) ∘^{11}_{i+j-1} C ≠ A ∘^{11}_i (B ∘^{11}_j C)`. -/
theorem posetComp11_not_assoc :
    posetComp11 (posetComp11 example29A 1 example29B) 3 example29C ≠
      posetComp11 example29A 1 (posetComp11 example29B 2 example29C) := by
  intro h
  have h63 := congr_arg (fun M : PosetMatrix 7 ↦ M 6 3) h
  rw [posetComp11_example29_lhs_apply, posetComp11_example29_rhs_apply] at h63
  omega

/-- Universal negation of the `SetOperad` sequential associativity law for `posetComp11`. -/
theorem not_forall_posetComp11_assoc :
    ¬ ∀ {n m k : ℕ} (_ : 1 ≤ m) (_ : 1 ≤ k) (i : Fin n) (j : Fin m)
      (A : PosetMatrix n) (B : PosetMatrix m) (C : PosetMatrix k),
      posetComp11 (posetComp11 A i B) ⟨i.1 + j.1, by omega⟩ C ≍
        posetComp11 A i (posetComp11 B j C) := by
  intro hall
  exact posetComp11_not_assoc (eq_of_heq (hall (by omega : 1 ≤ 3) (by omega : 1 ≤ 2)
    (1 : Fin 4) (2 : Fin 3) example29A example29B example29C))

end Papers.arxiv_2401_06814
end
