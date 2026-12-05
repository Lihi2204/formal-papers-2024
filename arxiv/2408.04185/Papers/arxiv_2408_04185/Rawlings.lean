module

/- Source paper attribution (adapted work):
   Adapted from: Kaimei Huang, Zhicong Lin, and Sherry H. F. Yan,
   "On a conjecture concerning the r-Euler-Mahonian statistic on permutations",
   arXiv:2408.04185 (https://arxiv.org/abs/2408.04185) and J. Combin. Theory Ser. A
   213 (2025), 106008 (https://doi.org/10.1016/j.jcta.2025.106008).
   Copyright (c) 2024-2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization adapted from
   the source; no endorsement by the original authors is implied.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Papers.arxiv_2408_04185.Defs

/-!
# Section 2.1: Rawlings's Insertion Method and the $q$-Factorial Identity

This module formalizes Rawlings's $r$-maj-labeling and insertion bijection from Section 2.1 of
`main.tex` together with MacMahon's $q$-factorial generating
identity (Section 1, Eq. `\eqref{invmaj}`) and its $r$-major extension:

1. **Rawlings's $r$-maj-labeling**: `rawlingsSpecialPos`,
   `rawlingsSpecialLetters`, `rawlingsSpaceLabel`, and the bundled bijection
   `rawlingsSpaceLabelEquiv`, with the exact cardinality formula
   `card_rawlingsSpecialPos` (`|S(π)| = rdes(π) + r - 1` for `1 ≤ r ≤ m + 1`).
2. **Top-value insertion and Rawlings's map**: `insertValueTop`,
   `insertValueTopEquiv`, `rawlingsMap`, and
   `rawlingsMapEquiv`.
3. **Rawlings's lemma (`\ref{Raw}`)**: `rDescentCount_rawlingsMap` and
   `rMajorIndex_rawlingsMap`, tracking how `rdes` and `rmaj` change under insertion.
4. **Generating identities (`\eqref{invmaj}`)**: `invCount_insertValueTop`,
   `sum_perm_pow_invCount_eq_qFactorial`,
   `sum_perm_pow_invCount_eq_prod_qInt`,
   `sum_perm_pow_rMajorIndex_eq_qFactorial`,
   `sum_perm_pow_rMajorIndex_eq_sum_perm_pow_invCount`,
   `sum_perm_pow_majorIndex_eq_qFactorial`, and
   `sum_perm_pow_majorIndex_eq_sum_perm_pow_invCount`.
5. **Running example**: `fin9_rawlings_running_example` verifying the $2$-maj-labeling
   and `rawlingsMap 2 π 7` for $\pi = 475398216 \in \mathfrak{S}_9$.

## Main declarations

- `rawlingsSpecialPos`, `card_rawlingsSpecialPos`,
  `rawlingsSpecialLetters`, `rawlingsSpaceLabel`,
  `rawlingsSpaceLabelEquiv`.
- `insertValueTop`, `insertValueTopEquiv`, `rawlingsMap`,
  `rawlingsMapEquiv`.
- `rDescentCount_rawlingsMap`, `rMajorIndex_rawlingsMap`.
- `invCount_insertValueTop`, `sum_perm_pow_invCount_eq_qFactorial`,
  `sum_perm_pow_invCount_eq_prod_qInt`,
  `sum_perm_pow_rMajorIndex_eq_qFactorial`,
  `sum_perm_pow_rMajorIndex_eq_sum_perm_pow_invCount`,
  `sum_perm_pow_majorIndex_eq_qFactorial`,
  `sum_perm_pow_majorIndex_eq_sum_perm_pow_invCount`.
- `fin9_rawlings_running_example`.

## Source correspondence

- `main.tex`:
  - Section 1, Eq. `\eqref{invmaj}` (lines 122–126): `sum_perm_pow_invCount_eq_qFactorial`,
    `sum_perm_pow_invCount_eq_prod_qInt`, `sum_perm_pow_majorIndex_eq_qFactorial`,
    `sum_perm_pow_majorIndex_eq_sum_perm_pow_invCount`.
  - Section 2.1, $r$-maj-labeling and $\phi^{\mathrm{maj}}_{r,n}$ (lines 242–265):
    `rawlingsSpecialPos`, `card_rawlingsSpecialPos`, `rawlingsSpecialLetters`,
    `rawlingsSpaceLabel`, `rawlingsSpaceLabelEquiv`, `insertValueTop`, `insertValueTopEquiv`,
    `rawlingsMap`, `rawlingsMapEquiv`, `fin9_rawlings_running_example`.
  - Lemma `\ref{Raw}` (lines 269–282): `rDescentCount_rawlingsMap`, `rMajorIndex_rawlingsMap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04185

open Equiv (Perm)
open Equiv.Perm

private lemma fin_eq_last_or_eq_castSucc {m : ℕ} (p : Fin (m + 1)) :
    p = Fin.last m ∨ ∃ k : Fin m, p = k.castSucc := by
  cases p using Fin.lastCases with
  | last => exact Or.inl rfl
  | cast k => exact Or.inr ⟨k, rfl⟩

section RawlingsLabeling

/-- Positions `k : Fin m` in `π : Perm (Fin m)` whose letters belong to Rawlings's special set
$S(\pi) = \{\pi_i \mid \pi_{i-1} \ge \pi_i + r\} \cup \{\pi_i \mid \pi_i > (m + 1) - r\}$. -/
def rawlingsSpecialPos {m : ℕ} (π : Perm (Fin m)) (r : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun k : Fin m ↦
    (∃ j : Fin m, (j : ℕ) + 1 = (k : ℕ) ∧ j ∈ (rDescentSet π) r) ∨ m + 1 ≤ (π k : ℕ) + r

theorem rawlingsSpecialPos_def {m : ℕ} (π : Perm (Fin m)) (r : ℕ) :
    (rawlingsSpecialPos π) r = Finset.univ.filter fun k : Fin m ↦
      (∃ j : Fin m, (j : ℕ) + 1 = (k : ℕ) ∧ j ∈ (rDescentSet π) r) ∨ m + 1 ≤ (π k : ℕ) + r :=
  rfl

@[simp, grind =]
theorem mem_rawlingsSpecialPos_iff {m : ℕ} (π : Perm (Fin m)) (r : ℕ) (k : Fin m) :
    k ∈ (rawlingsSpecialPos π) r ↔
      (∃ j : Fin m, (j : ℕ) + 1 = (k : ℕ) ∧ j ∈ (rDescentSet π) r) ∨ m + 1 ≤ (π k : ℕ) + r := by
  simp [rawlingsSpecialPos_def]

/-- The letters `π k` corresponding to Rawlings's special positions
`k ∈ (rawlingsSpecialPos π) r`. -/
def rawlingsSpecialLetters {m : ℕ} (π : Perm (Fin m)) (r : ℕ) : Finset (Fin m) :=
  ((rawlingsSpecialPos π) r).image π

theorem rawlingsSpecialLetters_def {m : ℕ} (π : Perm (Fin m)) (r : ℕ) :
    (rawlingsSpecialLetters π) r = ((rawlingsSpecialPos π) r).image π :=
  rfl

@[simp, grind =]
theorem mem_rawlingsSpecialLetters_iff {m : ℕ} (π : Perm (Fin m)) (r : ℕ) (v : Fin m) :
    v ∈ (rawlingsSpecialLetters π) r ↔
      (∃ j : Fin m, (j : ℕ) + 1 = (π.symm v : ℕ) ∧ j ∈ (rDescentSet π) r) ∨
        m + 1 ≤ (v : ℕ) + r := by
  simp only [rawlingsSpecialLetters_def, Finset.mem_image, mem_rawlingsSpecialPos_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simpa [Equiv.symm_apply_apply] using hk
  · intro hv
    exact ⟨π.symm v, by simpa [Equiv.apply_symm_apply] using hv, π.apply_symm_apply v⟩

@[simp, grind =]
theorem card_rawlingsSpecialLetters {m : ℕ} (π : Perm (Fin m)) (r : ℕ) :
    ((rawlingsSpecialLetters π) r).card = ((rawlingsSpecialPos π) r).card :=
  Finset.card_image_of_injective _ π.injective

private lemma not_top_of_pred_mem_rDescentSet {m : ℕ} {π : Perm (Fin m)} {r : ℕ} {k : Fin m}
    (hk : ∃ j : Fin m, (j : ℕ) + 1 = (k : ℕ) ∧ j ∈ (rDescentSet π) r) :
    ¬ m + 1 ≤ (π k : ℕ) + r := by
  rcases hk with ⟨j, hjk, hj⟩
  rw [mem_rDescentSet_iff, isRDescentAt_iff] at hj
  rcases hj with ⟨hjlt, hjle⟩
  have hkeq : (⟨(j : ℕ) + 1, hjlt⟩ : Fin m) = k := Fin.ext hjk
  rw [hkeq] at hjle
  have hlt : (π j : ℕ) < m := (π j).isLt
  omega

/-- Cardinality of Rawlings's special position set: for `1 ≤ r` and `r ≤ m + 1`,
`((rawlingsSpecialPos π) r).card = (rDescentCount π) r + r - 1`. -/
theorem card_rawlingsSpecialPos {m : ℕ} (π : Perm (Fin m)) {r : ℕ}
    (hr1 : 1 ≤ r) (hrm : r ≤ m + 1) :
    ((rawlingsSpecialPos π) r).card = (rDescentCount π) r + r - 1 := by
  let A : Finset (Fin m) :=
    Finset.univ.filter fun k : Fin m ↦ ∃ j : Fin m, (j : ℕ) + 1 = (k : ℕ) ∧ j ∈ (rDescentSet π) r
  let B : Finset (Fin m) :=
    Finset.univ.filter fun k : Fin m ↦ m + 1 ≤ (π k : ℕ) + r
  have hunion : (rawlingsSpecialPos π) r = A ∪ B := by
    ext k
    simp [A, B, mem_rawlingsSpecialPos_iff]
  have hdisj : _root_.Disjoint A B := by
    rw [Finset.disjoint_left]
    intro k hkA hkB
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hkA
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hkB
    exact not_top_of_pred_mem_rDescentSet hkA hkB
  have hA : A.card = (rDescentCount π) r := by
    rw [rDescentCount_def]
    refine Finset.card_bij (fun k _ ↦ ⟨(k : ℕ) - 1, by omega⟩) ?_ ?_ ?_
    · intro k hk
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rcases hk with ⟨j, hjk, hj⟩
      have hjeq : (⟨(k : ℕ) - 1, by omega⟩ : Fin m) = j := Fin.ext (by simp; omega)
      simpa [hjeq] using hj
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      rcases hk₁ with ⟨j₁, hj₁, _⟩
      rcases hk₂ with ⟨j₂, hj₂, _⟩
      have hval : (k₁ : ℕ) - 1 = (k₂ : ℕ) - 1 := by
        simpa only [Fin.val_mk] using congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro j hj
      have hj' := hj
      rw [mem_rDescentSet_iff, isRDescentAt_iff] at hj'
      rcases hj' with ⟨hjlt, _⟩
      refine ⟨⟨(j : ℕ) + 1, hjlt⟩, ?_, Fin.ext (by simp)⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j, rfl, hj⟩
  have hB : B.card = r - 1 := by
    let V : Finset (Fin m) := Finset.univ.filter fun v : Fin m ↦ m + 1 ≤ (v : ℕ) + r
    have hBV : B.card = V.card := by
      refine Finset.card_bij (fun k _ ↦ π k) ?_ (fun _ _ _ _ h ↦ π.injective h) ?_
      · intro k hk
        simp only [B, V, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hk
      · intro v hv
        simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨π.symm v, ?_, π.apply_symm_apply v⟩
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        exact hv
    rw [hBV]
    have hV : V = (Finset.Ico (m + 1 - r) m).attach.map
        ⟨fun i ↦ ⟨i.1, (Finset.mem_Ico.mp i.2).2⟩,
          fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
      ext v
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Fin.ext_iff, Subtype.exists, Finset.mem_Ico]
      constructor
      · intro hv
        exact ⟨(v : ℕ), ⟨by omega, v.isLt⟩, rfl⟩
      · rintro ⟨a, ⟨ha1, _⟩, rfl⟩
        omega
    rw [hV, Finset.card_map, Finset.card_attach, Nat.card_Ico]
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, hA, hB]
  omega

/-- Rawlings's $r$-maj-labeling of the `m + 1` spaces of `π : Perm (Fin m)`:
`Fin.last m` receives `0`, spaces before `k ∈ (rawlingsSpecialPos π) r` are labeled right-to-left
with `1, ..., |S|`, and the remaining spaces are labeled left-to-right with `|S| + 1, ..., m`. -/
def rawlingsSpaceLabel {m : ℕ} (π : Perm (Fin m)) (r : ℕ) : Fin (m + 1) → Fin (m + 1) :=
  Fin.lastCases 0 fun k ↦
    let S := (rawlingsSpecialPos π) r
    if k ∈ S then
      ⟨(S.filter (k ≤ ·)).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))⟩
    else
      ⟨S.card + (Sᶜ.filter (· ≤ k)).card,
        Nat.lt_succ_of_le (by
          have hdisj : _root_.Disjoint S (Sᶜ.filter (· ≤ k)) := Finset.disjoint_left.mpr
            fun _ hx1 hx2 ↦ (Finset.mem_compl.mp (Finset.mem_filter.mp hx2).1) hx1
          rw [← Finset.card_union_of_disjoint hdisj]
          exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m))⟩

theorem rawlingsSpaceLabel_def {m : ℕ} (π : Perm (Fin m)) (r : ℕ) :
    (rawlingsSpaceLabel π) r =
      Fin.lastCases 0 fun k ↦
        let S := (rawlingsSpecialPos π) r
        if k ∈ S then
          ⟨(S.filter (k ≤ ·)).card,
            Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))⟩
        else
          ⟨S.card + (Sᶜ.filter (· ≤ k)).card,
            Nat.lt_succ_of_le (by
              have hdisj : _root_.Disjoint S (Sᶜ.filter (· ≤ k)) := Finset.disjoint_left.mpr
                fun _ hx1 hx2 ↦ (Finset.mem_compl.mp (Finset.mem_filter.mp hx2).1) hx1
              rw [← Finset.card_union_of_disjoint hdisj]
              exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m))⟩ :=
  rfl

@[simp, grind =]
theorem rawlingsSpaceLabel_last {m : ℕ} (π : Perm (Fin m)) (r : ℕ) :
    (rawlingsSpaceLabel π) r (Fin.last m) = 0 :=
  Fin.lastCases_last

@[simp]
theorem rawlingsSpaceLabel_castSucc_of_mem {m : ℕ} {π : Perm (Fin m)} {r : ℕ} {k : Fin m}
    (hk : k ∈ (rawlingsSpecialPos π) r) :
    (rawlingsSpaceLabel π) r k.castSucc =
      ⟨(((rawlingsSpecialPos π) r).filter (k ≤ ·)).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))⟩ := by
  dsimp only [rawlingsSpaceLabel]
  rw [Fin.lastCases_castSucc]
  simp only [hk, ite_true]

@[simp]
theorem rawlingsSpaceLabel_castSucc_of_notMem {m : ℕ} {π : Perm (Fin m)} {r : ℕ} {k : Fin m}
    (hk : k ∉ (rawlingsSpecialPos π) r) :
    (rawlingsSpaceLabel π) r k.castSucc =
      ⟨((rawlingsSpecialPos π) r).card + (((rawlingsSpecialPos π) r)ᶜ.filter (· ≤ k)).card,
        Nat.lt_succ_of_le (by
          have hdisj : _root_.Disjoint ((rawlingsSpecialPos π) r)
              (((rawlingsSpecialPos π) r)ᶜ.filter (· ≤ k)) := Finset.disjoint_left.mpr
            fun _ hx1 hx2 ↦ (Finset.mem_compl.mp (Finset.mem_filter.mp hx2).1) hx1
          rw [← Finset.card_union_of_disjoint hdisj]
          exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m))⟩ := by
  dsimp only [rawlingsSpaceLabel]
  rw [Fin.lastCases_castSucc]
  simp only [hk, ite_false]

private lemma val_rawlingsSpaceLabel_castSucc_of_mem {m : ℕ} {π : Perm (Fin m)} {r : ℕ}
    {k : Fin m} (hk : k ∈ (rawlingsSpecialPos π) r) :
    ((rawlingsSpaceLabel π) r k.castSucc : ℕ) =
      (((rawlingsSpecialPos π) r).filter (k ≤ ·)).card := by
  simp [hk]

private lemma val_rawlingsSpaceLabel_castSucc_of_notMem {m : ℕ} {π : Perm (Fin m)} {r : ℕ}
    {k : Fin m} (hk : k ∉ (rawlingsSpecialPos π) r) :
    ((rawlingsSpaceLabel π) r k.castSucc : ℕ) =
      ((rawlingsSpecialPos π) r).card + (((rawlingsSpecialPos π) r)ᶜ.filter (· ≤ k)).card := by
  simp [hk]

private lemma pos_val_rawlingsSpaceLabel_castSucc {m : ℕ} (π : Perm (Fin m)) (r : ℕ)
    (k : Fin m) : 1 ≤ ((rawlingsSpaceLabel π) r k.castSucc : ℕ) := by
  by_cases hk : k ∈ (rawlingsSpecialPos π) r
  · rw [val_rawlingsSpaceLabel_castSucc_of_mem hk]
    exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, le_rfl⟩⟩
  · rw [val_rawlingsSpaceLabel_castSucc_of_notMem hk]
    have hpos : 1 ≤ (((rawlingsSpecialPos π) r)ᶜ.filter (· ≤ k)).card :=
      Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hk, le_rfl⟩⟩
    omega

private lemma le_card_rawlingsSpaceLabel_castSucc_of_mem {m : ℕ} {π : Perm (Fin m)} {r : ℕ}
    {k : Fin m} (hk : k ∈ (rawlingsSpecialPos π) r) :
    ((rawlingsSpaceLabel π) r k.castSucc : ℕ) ≤ ((rawlingsSpecialPos π) r).card := by
  rw [val_rawlingsSpaceLabel_castSucc_of_mem hk]
  exact Finset.card_le_card (Finset.filter_subset _ _)

private lemma card_lt_rawlingsSpaceLabel_castSucc_of_notMem {m : ℕ} {π : Perm (Fin m)} {r : ℕ}
    {k : Fin m} (hk : k ∉ (rawlingsSpecialPos π) r) :
    ((rawlingsSpecialPos π) r).card < ((rawlingsSpaceLabel π) r k.castSucc : ℕ) := by
  rw [val_rawlingsSpaceLabel_castSucc_of_notMem hk]
  have hpos : 0 < (((rawlingsSpecialPos π) r)ᶜ.filter (· ≤ k)).card :=
    Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hk, le_rfl⟩⟩
  omega

/-- Rawlings's $r$-maj-labeling `(rawlingsSpaceLabel π) r` is injective on `Fin (m + 1)`. -/
theorem rawlingsSpaceLabel_injective {m : ℕ} (π : Perm (Fin m)) (r : ℕ) :
    Function.Injective ((rawlingsSpaceLabel π) r) := by
  have hcast : ∀ k₁ k₂ : Fin m,
      (rawlingsSpaceLabel π) r k₁.castSucc = (rawlingsSpaceLabel π) r k₂.castSucc → k₁ = k₂ := by
    intro k₁ k₂ heq
    have hval : ((rawlingsSpaceLabel π) r k₁.castSucc : ℕ) =
        ((rawlingsSpaceLabel π) r k₂.castSucc : ℕ) := congrArg Fin.val heq
    by_cases hk₁ : k₁ ∈ (rawlingsSpecialPos π) r <;> by_cases hk₂ : k₂ ∈ (rawlingsSpecialPos π) r
    · rw [val_rawlingsSpaceLabel_castSucc_of_mem hk₁,
        val_rawlingsSpaceLabel_castSucc_of_mem hk₂] at hval
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have hss : ((rawlingsSpecialPos π) r).filter (k₂ ≤ ·) ⊂
            ((rawlingsSpecialPos π) r).filter (k₁ ≤ ·) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx ↦ ?_, fun h ↦ ?_⟩
          · simp only [Finset.mem_filter] at hx ⊢
            exact ⟨hx.1, hlt.le.trans hx.2⟩
          · have hk1mem : k₁ ∈ ((rawlingsSpecialPos π) r).filter (k₂ ≤ ·) := by
              rw [h]
              exact Finset.mem_filter.mpr ⟨hk₁, le_rfl⟩
            exact (Finset.mem_filter.mp hk1mem).2.not_gt hlt
        exact absurd hval (Finset.card_lt_card hss).ne'
      · rfl
      · have hss : ((rawlingsSpecialPos π) r).filter (k₁ ≤ ·) ⊂
            ((rawlingsSpecialPos π) r).filter (k₂ ≤ ·) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx ↦ ?_, fun h ↦ ?_⟩
          · simp only [Finset.mem_filter] at hx ⊢
            exact ⟨hx.1, hgt.le.trans hx.2⟩
          · have hk2mem : k₂ ∈ ((rawlingsSpecialPos π) r).filter (k₁ ≤ ·) := by
              rw [h]
              exact Finset.mem_filter.mpr ⟨hk₂, le_rfl⟩
            exact (Finset.mem_filter.mp hk2mem).2.not_gt hgt
        exact absurd hval (Finset.card_lt_card hss).ne
    · have h1 := le_card_rawlingsSpaceLabel_castSucc_of_mem hk₁
      have h2 := card_lt_rawlingsSpaceLabel_castSucc_of_notMem hk₂
      omega
    · have h1 := card_lt_rawlingsSpaceLabel_castSucc_of_notMem hk₁
      have h2 := le_card_rawlingsSpaceLabel_castSucc_of_mem hk₂
      omega
    · rw [val_rawlingsSpaceLabel_castSucc_of_notMem hk₁,
        val_rawlingsSpaceLabel_castSucc_of_notMem hk₂] at hval
      have hcard : (((rawlingsSpecialPos π) r)ᶜ.filter (· ≤ k₁)).card =
          (((rawlingsSpecialPos π) r)ᶜ.filter (· ≤ k₂)).card := by omega
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have hss : ((rawlingsSpecialPos π) r)ᶜ.filter (· ≤ k₁) ⊂
            ((rawlingsSpecialPos π) r)ᶜ.filter (· ≤ k₂) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx ↦ ?_, fun h ↦ ?_⟩
          · simp only [Finset.mem_filter] at hx ⊢
            exact ⟨hx.1, hx.2.trans hlt.le⟩
          · have hk2mem : k₂ ∈ ((rawlingsSpecialPos π) r)ᶜ.filter (· ≤ k₁) := by
              rw [h]
              exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hk₂, le_rfl⟩
            exact (Finset.mem_filter.mp hk2mem).2.not_gt hlt
        exact absurd hcard (Finset.card_lt_card hss).ne
      · rfl
      · have hss : ((rawlingsSpecialPos π) r)ᶜ.filter (· ≤ k₂) ⊂
            ((rawlingsSpecialPos π) r)ᶜ.filter (· ≤ k₁) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx ↦ ?_, fun h ↦ ?_⟩
          · simp only [Finset.mem_filter] at hx ⊢
            exact ⟨hx.1, hx.2.trans hgt.le⟩
          · have hk1mem : k₁ ∈ ((rawlingsSpecialPos π) r)ᶜ.filter (· ≤ k₂) := by
              rw [h]
              exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hk₁, le_rfl⟩
            exact (Finset.mem_filter.mp hk1mem).2.not_gt hgt
        exact absurd hcard (Finset.card_lt_card hss).ne'
  intro p₁ p₂ hp
  cases p₁ using Fin.lastCases <;> cases p₂ using Fin.lastCases
  · rfl
  · rename_i k₂
    have hpos := pos_val_rawlingsSpaceLabel_castSucc π r k₂
    have hval : ((rawlingsSpaceLabel π) r (Fin.last m) : ℕ) =
        ((rawlingsSpaceLabel π) r k₂.castSucc : ℕ) := congrArg Fin.val hp
    rw [rawlingsSpaceLabel_last, Fin.val_zero] at hval
    omega
  · rename_i k₁
    have hpos := pos_val_rawlingsSpaceLabel_castSucc π r k₁
    have hval : ((rawlingsSpaceLabel π) r k₁.castSucc : ℕ) =
        ((rawlingsSpaceLabel π) r (Fin.last m) : ℕ) := congrArg Fin.val hp
    rw [rawlingsSpaceLabel_last, Fin.val_zero] at hval
    omega
  · rename_i k₁ k₂
    exact congrArg Fin.castSucc (hcast k₁ k₂ hp)

/-- Bundled equivalence `Fin (m + 1) ≃ Fin (m + 1)` given by Rawlings's $r$-maj-labeling. -/
noncomputable def rawlingsSpaceLabelEquiv {m : ℕ} (π : Perm (Fin m)) (r : ℕ) :
    Fin (m + 1) ≃ Fin (m + 1) :=
  Equiv.ofBijective ((rawlingsSpaceLabel π) r)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨rawlingsSpaceLabel_injective π r, rfl⟩)

@[simp]
theorem rawlingsSpaceLabelEquiv_apply {m : ℕ} (π : Perm (Fin m)) (r : ℕ) (p : Fin (m + 1)) :
    (rawlingsSpaceLabelEquiv π) r p = (rawlingsSpaceLabel π) r p :=
  rfl

private lemma rawlingsSpaceLabelEquiv_symm_eq_last_iff {m : ℕ} (π : Perm (Fin m)) (r : ℕ)
    (c : Fin (m + 1)) :
    ((rawlingsSpaceLabelEquiv π) r).symm c = Fin.last m ↔ (c : ℕ) = 0 := by
  rw [Equiv.symm_apply_eq, rawlingsSpaceLabelEquiv_apply, rawlingsSpaceLabel_last, Fin.ext_iff,
    Fin.val_zero]

private lemma rawlingsSpaceLabelEquiv_symm_mem_iff {m : ℕ} (π : Perm (Fin m)) (r : ℕ)
    (c : Fin (m + 1)) :
    (∃ k ∈ (rawlingsSpecialPos π) r, ((rawlingsSpaceLabelEquiv π) r).symm c = k.castSucc) ↔
      1 ≤ (c : ℕ) ∧ (c : ℕ) ≤ ((rawlingsSpecialPos π) r).card := by
  have hc : (rawlingsSpaceLabel π) r (((rawlingsSpaceLabelEquiv π) r).symm c) = c := by
    simpa only [rawlingsSpaceLabelEquiv_apply] using
      ((rawlingsSpaceLabelEquiv π) r).apply_symm_apply c
  constructor
  · rintro ⟨k, hk, hpk⟩
    rw [hpk] at hc
    rw [← hc]
    exact ⟨pos_val_rawlingsSpaceLabel_castSucc π r k,
      le_card_rawlingsSpaceLabel_castSucc_of_mem hk⟩
  · rintro ⟨hc1, hc2⟩
    rcases fin_eq_last_or_eq_castSucc (((rawlingsSpaceLabelEquiv π) r).symm c) with hp | ⟨k, hp⟩
    · rw [hp] at hc
      have h0 : (c : ℕ) = 0 := by
        rw [← hc, rawlingsSpaceLabel_last, Fin.val_zero]
      omega
    · by_cases hkS : k ∈ (rawlingsSpecialPos π) r
      · exact ⟨k, hkS, hp⟩
      · have hgt := card_lt_rawlingsSpaceLabel_castSucc_of_notMem hkS
        rw [hp] at hc
        rw [hc] at hgt
        omega

private lemma rawlingsSpaceLabelEquiv_symm_notMem_iff {m : ℕ} (π : Perm (Fin m)) (r : ℕ)
    (c : Fin (m + 1)) :
    (∃ k ∉ (rawlingsSpecialPos π) r, ((rawlingsSpaceLabelEquiv π) r).symm c = k.castSucc) ↔
      ((rawlingsSpecialPos π) r).card < (c : ℕ) := by
  have hc : (rawlingsSpaceLabel π) r (((rawlingsSpaceLabelEquiv π) r).symm c) = c := by
    simpa only [rawlingsSpaceLabelEquiv_apply] using
      ((rawlingsSpaceLabelEquiv π) r).apply_symm_apply c
  constructor
  · rintro ⟨k, hk, hpk⟩
    rw [hpk] at hc
    rw [← hc]
    exact card_lt_rawlingsSpaceLabel_castSucc_of_notMem hk
  · intro hlt
    rcases fin_eq_last_or_eq_castSucc (((rawlingsSpaceLabelEquiv π) r).symm c) with hp | ⟨k, hp⟩
    · rw [hp] at hc
      have h0 : (c : ℕ) = 0 := by
        rw [← hc, rawlingsSpaceLabel_last, Fin.val_zero]
      omega
    · by_cases hkS : k ∈ (rawlingsSpecialPos π) r
      · have hle := le_card_rawlingsSpaceLabel_castSucc_of_mem hkS
        rw [hp] at hc
        rw [hc] at hle
        omega
      · exact ⟨k, hkS, hp⟩

end RawlingsLabeling

section InsertValueTopAndRawlingsMap

/-- Insert `Fin.last m` at index `p : Fin (m + 1)` into `π : Perm (Fin m)`, shifting the existing
values `π j` via `Fin.castSucc` at `p.succAbove j`. -/
def insertValueTop {m : ℕ} (p : Fin (m + 1)) (π : Perm (Fin m)) : Perm (Fin (m + 1)) where
  toFun := p.insertNth (Fin.last m) (Fin.castSucc ∘ π)
  invFun := Fin.lastCases p (fun v ↦ p.succAbove (π.symm v))
  left_inv x := by
    refine Fin.succAboveCases p ?_ (fun j ↦ ?_) x
    · simp [Fin.insertNth_apply_same]
    · simp [Fin.insertNth_apply_succAbove]
  right_inv y := by
    refine Fin.lastCases ?_ (fun v ↦ ?_) y
    · simp [Fin.insertNth_apply_same]
    · simp [Fin.insertNth_apply_succAbove]

@[simp]
theorem insertValueTop_apply_same {m : ℕ} (p : Fin (m + 1)) (π : Perm (Fin m)) :
    insertValueTop p π p = Fin.last m :=
  Fin.insertNth_apply_same (α := fun _ ↦ Fin (m + 1)) p (Fin.last m) (Fin.castSucc ∘ π)

@[simp]
theorem insertValueTop_apply_succAbove {m : ℕ} (p : Fin (m + 1)) (π : Perm (Fin m)) (j : Fin m) :
    insertValueTop p π (p.succAbove j) = (π j).castSucc :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin (m + 1)) p (Fin.last m) (Fin.castSucc ∘ π) j

@[simp]
theorem insertValueTop_symm_last {m : ℕ} (p : Fin (m + 1)) (π : Perm (Fin m)) :
    (insertValueTop p π).symm (Fin.last m) = p :=
  (insertValueTop p π).injective (by simp)

@[simp]
theorem insertValueTop_symm_castSucc {m : ℕ} (p : Fin (m + 1)) (π : Perm (Fin m)) (v : Fin m) :
    (insertValueTop p π).symm v.castSucc = p.succAbove (π.symm v) :=
  (insertValueTop p π).injective (by simp)

theorem insertValueTop_uncurry_injective {m : ℕ} :
    Function.Injective (fun x : Fin (m + 1) × Perm (Fin m) ↦ insertValueTop x.1 x.2) := by
  rintro ⟨p₁, π₁⟩ ⟨p₂, π₂⟩ h
  have hp : p₁ = p₂ := by
    have hlast := congrArg (fun σ : Perm (Fin (m + 1)) ↦ σ.symm (Fin.last m)) h
    simpa using hlast
  subst hp
  have hπ : π₁ = π₂ := by
    ext j
    have hj := congrArg (fun σ : Perm (Fin (m + 1)) ↦ (σ (p₁.succAbove j) : ℕ)) h
    simpa using hj
  rw [hπ]

/-- Equivalence `Fin (m + 1) × Perm (Fin m) ≃ Perm (Fin (m + 1))` induced by `insertValueTop`. -/
noncomputable def insertValueTopEquiv {m : ℕ} :
    Fin (m + 1) × Perm (Fin m) ≃ Perm (Fin (m + 1)) :=
  Equiv.ofBijective (fun x ↦ insertValueTop x.1 x.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨insertValueTop_uncurry_injective, by
      rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin,
        Fintype.card_fin, Nat.factorial_succ]⟩)

@[simp]
theorem insertValueTopEquiv_apply {m : ℕ} (p : Fin (m + 1)) (π : Perm (Fin m)) :
    insertValueTopEquiv (p, π) = insertValueTop p π :=
  rfl

/-- Rawlings's insertion map $\phi^{\mathrm{maj}}_{r, m + 1}(\pi, c)$: inserts `Fin.last m` at
the space of `π` labeled `c` under `(rawlingsSpaceLabelEquiv π) r`. -/
noncomputable def rawlingsMap {m : ℕ} (r : ℕ) (π : Perm (Fin m)) (c : Fin (m + 1)) :
    Perm (Fin (m + 1)) :=
  insertValueTop (((rawlingsSpaceLabelEquiv π) r).symm c) π

theorem rawlingsMap_def {m : ℕ} (r : ℕ) (π : Perm (Fin m)) (c : Fin (m + 1)) :
    rawlingsMap r π c = insertValueTop (((rawlingsSpaceLabelEquiv π) r).symm c) π :=
  rfl

/-- Rawlings's insertion map bundled as a bijection
`Perm (Fin m) × Fin (m + 1) ≃ Perm (Fin (m + 1))`. -/
noncomputable def rawlingsMapEquiv (m r : ℕ) :
    Perm (Fin m) × Fin (m + 1) ≃ Perm (Fin (m + 1)) where
  toFun x := rawlingsMap r x.1 x.2
  invFun σ :=
    let x := insertValueTopEquiv.symm σ
    (x.2, (rawlingsSpaceLabelEquiv x.2) r x.1)
  left_inv x := by
    rcases x with ⟨π, c⟩
    dsimp only
    rw [rawlingsMap_def, ← insertValueTopEquiv_apply, Equiv.symm_apply_apply]
    simp
  right_inv σ := by
    dsimp only
    rw [rawlingsMap_def, Equiv.symm_apply_apply, ← insertValueTopEquiv_apply,
      Equiv.apply_symm_apply]

@[simp]
theorem rawlingsMapEquiv_apply (m r : ℕ) (x : Perm (Fin m) × Fin (m + 1)) :
    rawlingsMapEquiv m r x = rawlingsMap r x.1 x.2 :=
  rfl

end InsertValueTopAndRawlingsMap

section RawlingsLemma

private lemma card_rInvSet_insertValueTop {m : ℕ} (p : Fin (m + 1)) (π : Perm (Fin m)) (r : ℕ) :
    ((rInvSet (insertValueTop p π)) r).card = ((rInvSet π) r).card +
      (Finset.univ.filter fun j : Fin m ↦ p ≤ j.castSucc ∧ m + 1 ≤ (π j : ℕ) + r).card := by
  let τ := insertValueTop p π
  let embA : Fin m × Fin m ↪ Fin (m + 1) × Fin (m + 1) :=
    ⟨fun q ↦ (p.succAbove q.1, p.succAbove q.2), fun _ _ h ↦ by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (p.succAbove_right_injective h.1) (p.succAbove_right_injective h.2)⟩
  let embB : Fin m ↪ Fin (m + 1) × Fin (m + 1) :=
    ⟨fun j ↦ (p, p.succAbove j), fun _ _ h ↦ by
      simp only [Prod.mk.injEq] at h
      exact p.succAbove_right_injective h.2⟩
  let A : Finset (Fin (m + 1) × Fin (m + 1)) := ((rInvSet π) r).map embA
  let B : Finset (Fin (m + 1) × Fin (m + 1)) :=
    (Finset.univ.filter fun j : Fin m ↦ p ≤ j.castSucc ∧ m + 1 ≤ (π j : ℕ) + r).map embB
  have hAB : (rInvSet τ) r = A ∪ B := by
    ext ⟨a, b⟩
    simp only [A, B, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_rInvSet_iff, Prod.exists, embA, embB]
    constructor
    · rintro ⟨hab, hτba, hτab⟩
      have hbp : b ≠ p := by
        rintro rfl
        rw [insertValueTop_apply_same] at hτba
        exact (Fin.le_last _).not_gt hτba
      obtain ⟨j, hjb⟩ := Fin.exists_succAbove_eq hbp
      rw [← hjb] at hab hτba hτab
      rcases eq_or_ne a p with hap | hap
      · refine Or.inr ⟨j, ⟨?_, ?_⟩, ?_⟩
        · by_contra hlt
          rw [not_le] at hlt
          rw [hap, Fin.succAbove_of_castSucc_lt p j hlt] at hab
          exact hab.not_gt hlt
        · have hjval : (τ (p.succAbove j) : ℕ) = (π j : ℕ) := by
            simp [τ]
          have hpval : (τ p : ℕ) = m := by simp [τ]
          rw [hap] at hτab
          omega
        · exact Prod.ext hap.symm hjb
      · obtain ⟨i, hia⟩ := Fin.exists_succAbove_eq hap
        rw [← hia] at hab hτba hτab
        refine Or.inl ⟨i, j, ?_, ?_⟩
        · rw [Fin.succAbove_lt_succAbove_iff] at hab
          have hτi : τ (p.succAbove i) = (π i).castSucc := insertValueTop_apply_succAbove p π i
          have hτj : τ (p.succAbove j) = (π j).castSucc := insertValueTop_apply_succAbove p π j
          rw [hτi, hτj] at hτba hτab
          exact ⟨hab, hτba, hτab⟩
        · exact Prod.ext hia hjb
    · rintro (⟨i, j, ⟨hij, hji, hlt⟩, heq⟩ | ⟨j, ⟨hpj, hjr⟩, heq⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        refine ⟨Fin.succAbove_lt_succAbove_iff.mpr hij, ?_, ?_⟩
        · simpa [τ] using hji
        · simpa [τ] using hlt
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hpb : p < p.succAbove j := by
          rw [Fin.succAbove_of_le_castSucc p j hpj]
          exact Fin.lt_def.mpr (Nat.lt_succ_of_le hpj)
        refine ⟨hpb, ?_, ?_⟩
        · simp [τ, Fin.castSucc_lt_last]
        · simpa [τ] using hjr
  have hdisj : _root_.Disjoint A B := by
    rw [Finset.disjoint_left]
    intro q hqA hqB
    simp only [A, B, Finset.mem_map] at hqA hqB
    rcases hqA with ⟨⟨i, j⟩, _, rfl⟩
    rcases hqB with ⟨k, _, hk⟩
    exact Fin.succAbove_ne p i (congrArg Prod.fst hk).symm
  rw [hAB, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

private lemma rDescentSet_insertValueTop_last {m : ℕ} (π : Perm (Fin m)) (r : ℕ) :
    (rDescentSet (insertValueTop (Fin.last m) π)) r = ((rDescentSet π) r).map Fin.castSuccEmb := by
  let τ := insertValueTop (Fin.last m) π
  ext i
  cases i using Fin.lastCases with
  | last => simp
  | cast u =>
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right,
      castSucc_mem_rDescentSet_iff]
    have hτu : τ u.castSucc = (π u).castSucc := by
      simpa [τ] using insertValueTop_apply_succAbove (Fin.last m) π u
    rw [hτu]
    by_cases hu : (u : ℕ) + 1 < m
    · let u' : Fin m := ⟨(u : ℕ) + 1, hu⟩
      have hsucc : u.succ = (Fin.last m).succAbove u' := by
        rw [Fin.succAbove_last]
        exact Fin.ext rfl
      have hτu' : τ u.succ = (π u').castSucc := by
        rw [hsucc]
        exact insertValueTop_apply_succAbove (Fin.last m) π u'
      rw [hτu', Fin.val_castSucc, Fin.val_castSucc, mem_rDescentSet_iff, isRDescentAt_iff]
      exact ⟨fun hle ↦ ⟨hu, hle⟩, fun ⟨_, hle⟩ ↦ hle⟩
    · have hum : (u : ℕ) + 1 = m := by omega
      have hsucc : u.succ = Fin.last m := Fin.ext hum
      have hτu' : τ u.succ = Fin.last m := by
        rw [hsucc]
        exact insertValueTop_apply_same (Fin.last m) π
      rw [hτu', Fin.val_last, Fin.val_castSucc, mem_rDescentSet_iff, isRDescentAt_iff]
      have hlt : (π u : ℕ) < m := (π u).isLt
      constructor
      · intro hle; omega
      · intro ⟨h, _⟩; exact absurd h hu

private lemma rDescentSet_insertValueTop_castSucc {m : ℕ} (k : Fin m) (π : Perm (Fin m))
    (r : ℕ) :
    (rDescentSet (insertValueTop k.castSucc π)) r =
      (((rDescentSet π) r).filter fun j : Fin m ↦ (j : ℕ) + 1 < (k : ℕ)).map Fin.castSuccEmb ∪
        (((rDescentSet π) r).filter fun j : Fin m ↦ k ≤ j).map (Fin.succEmb m) ∪
        if (π k : ℕ) + r ≤ m then {k.castSucc} else ∅ := by
  let τ := insertValueTop k.castSucc π
  ext i
  cases i using Fin.lastCases with
  | last =>
    simp only [not_mem_rDescentSet_last, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
      Fin.castSuccEmb_apply, Fin.coe_succEmb, Fin.castSucc_ne_last, and_false, exists_false,
      false_or, false_iff, not_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, ⟨hj, _⟩, hjk⟩
      rw [mem_rDescentSet_iff, isRDescentAt_iff] at hj
      rcases hj with ⟨hjlt, _⟩
      have hjv := congrArg Fin.val hjk
      simp only [Fin.val_succ, Fin.val_last] at hjv
      omega
    · split_ifs with hle
      · simp [(Fin.castSucc_ne_last k).symm]
      · simp
  | cast u =>
    simp only [castSucc_mem_rDescentSet_iff, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
      Fin.castSuccEmb_apply, Fin.coe_succEmb, Fin.castSucc_inj]
    rcases lt_trichotomy ((u : ℕ) + 1) (k : ℕ) with hlt1 | heq1 | hgt1
    · have huk : u < k := Fin.lt_def.mpr (by omega)
      let u' : Fin m := ⟨(u : ℕ) + 1, by omega⟩
      have hτu : τ u.castSucc = (π u).castSucc := by
        simpa [τ, Fin.succAbove_of_castSucc_lt k.castSucc u huk] using
          insertValueTop_apply_succAbove k.castSucc π u
      have hu'lt : u' < k := Fin.lt_def.mpr (by simpa [u'] using hlt1)
      have hτu' : τ u.succ = (π u').castSucc := by
        have hsu : u.succ = k.castSucc.succAbove u' := by
          rw [Fin.succAbove_of_castSucc_lt k.castSucc u' hu'lt]
          exact Fin.ext rfl
        rw [hsu]
        exact insertValueTop_apply_succAbove k.castSucc π u'
      rw [hτu, hτu', Fin.val_castSucc, Fin.val_castSucc]
      constructor
      · intro hle
        refine Or.inl (Or.inl ⟨u, ⟨?_, hlt1⟩, rfl⟩)
        rw [mem_rDescentSet_iff, isRDescentAt_iff]
        exact ⟨by omega, hle⟩
      · rintro ((⟨j, ⟨hj, _⟩, rfl⟩ | ⟨j, ⟨_, hkj⟩, hju⟩) | hmem)
        · rw [mem_rDescentSet_iff, isRDescentAt_iff] at hj
          rcases hj with ⟨hjlt, hjle⟩
          have hjeq : (⟨(j : ℕ) + 1, hjlt⟩ : Fin m) = u' := Fin.ext rfl
          simpa [hjeq] using hjle
        · have hval : (j : ℕ) + 1 = (u : ℕ) := by
            simpa only [Fin.val_succ, Fin.val_castSucc] using congrArg Fin.val hju
          have hkv : (k : ℕ) ≤ (j : ℕ) := hkj
          omega
        · split_ifs at hmem with hkm
          · simp only [Finset.mem_singleton, Fin.castSucc_inj] at hmem
            subst hmem
            omega
          · simp at hmem
    · have hτu : τ u.castSucc = (π u).castSucc := by
        have huk : u < k := Fin.lt_def.mpr (by omega)
        simpa [τ, Fin.succAbove_of_castSucc_lt k.castSucc u huk] using
          insertValueTop_apply_succAbove k.castSucc π u
      have hτu' : τ u.succ = Fin.last m := by
        have hsu : u.succ = k.castSucc := Fin.ext heq1
        rw [hsu]
        exact insertValueTop_apply_same k.castSucc π
      rw [hτu, hτu', Fin.val_last, Fin.val_castSucc]
      have hlt : (π u : ℕ) < m := (π u).isLt
      constructor
      · intro hle; omega
      · rintro ((⟨j, ⟨_, hjlt⟩, rfl⟩ | ⟨j, ⟨_, hkj⟩, hju⟩) | hmem)
        · omega
        · have hval : (j : ℕ) + 1 = (u : ℕ) := by
            simpa only [Fin.val_succ, Fin.val_castSucc] using congrArg Fin.val hju
          have hkv : (k : ℕ) ≤ (j : ℕ) := hkj
          omega
        · split_ifs at hmem with hkm
          · simp only [Finset.mem_singleton, Fin.castSucc_inj] at hmem
            omega
          · simp at hmem
    · rcases eq_or_lt_of_le (show (k : ℕ) ≤ (u : ℕ) by omega) with rfl_val | hku
      · have huk : u = k := Fin.ext rfl_val.symm
        subst huk
        have hτu : τ u.castSucc = Fin.last m := insertValueTop_apply_same u.castSucc π
        have hτu' : τ u.succ = (π u).castSucc := by
          have hsu : u.succ = u.castSucc.succAbove u := by
            rw [Fin.succAbove_of_le_castSucc u.castSucc u le_rfl]
          rw [hsu]
          exact insertValueTop_apply_succAbove u.castSucc π u
        rw [hτu, hτu', Fin.val_last, Fin.val_castSucc]
        constructor
        · intro hle
          exact Or.inr (by simp [hle])
        · rintro ((⟨j, ⟨_, hjlt⟩, rfl⟩ | ⟨j, ⟨_, hkj⟩, hju⟩) | hmem)
          · omega
          · have hval : (j : ℕ) + 1 = (u : ℕ) := by
              simpa only [Fin.val_succ, Fin.val_castSucc] using congrArg Fin.val hju
            have hkv : (u : ℕ) ≤ (j : ℕ) := hkj
            omega
          · split_ifs at hmem with hkm
            · exact hkm
            · simp at hmem
      · have hku_nat : (k : ℕ) < (u : ℕ) := hku
        let j0 : Fin m := ⟨(u : ℕ) - 1, by omega⟩
        have hj0val : (j0 : ℕ) = (u : ℕ) - 1 := rfl
        have hj0k : k ≤ j0 := Fin.le_def.mpr (by omega)
        have hj0succ : j0.succ = u.castSucc := Fin.ext (by
          rw [Fin.val_succ, Fin.val_castSucc, hj0val]
          omega)
        have hτu : τ u.castSucc = (π j0).castSucc := by
          have hsu : u.castSucc = k.castSucc.succAbove j0 := by
            rw [Fin.succAbove_of_le_castSucc k.castSucc j0 hj0k, hj0succ]
          rw [hsu]
          exact insertValueTop_apply_succAbove k.castSucc π j0
        have hτu' : τ u.succ = (π u).castSucc := by
          have hku_cast : k.castSucc ≤ u.castSucc := Fin.le_def.mpr (by
            rw [Fin.val_castSucc, Fin.val_castSucc]; omega)
          have hsu : u.succ = k.castSucc.succAbove u := by
            rw [Fin.succAbove_of_le_castSucc k.castSucc u hku_cast]
          rw [hsu]
          exact insertValueTop_apply_succAbove k.castSucc π u
        rw [hτu, hτu', Fin.val_castSucc, Fin.val_castSucc]
        constructor
        · intro hle
          refine Or.inl (Or.inr ⟨j0, ⟨?_, hj0k⟩, hj0succ⟩)
          rw [mem_rDescentSet_iff, isRDescentAt_iff]
          exact ⟨by omega, by
            have hu_eq : (⟨(j0 : ℕ) + 1, by omega⟩ : Fin m) = u := Fin.ext (by
              simp only [hj0val]; omega)
            simpa [hu_eq] using hle⟩
        · rintro ((⟨j, ⟨_, hjlt⟩, rfl⟩ | ⟨j, ⟨hj, _⟩, hju⟩) | hmem)
          · omega
          · have hval : (j : ℕ) + 1 = (u : ℕ) := by
              simpa only [Fin.val_succ, Fin.val_castSucc] using congrArg Fin.val hju
            have hjj0 : j = j0 := Fin.ext (by omega)
            subst hjj0
            rw [mem_rDescentSet_iff, isRDescentAt_iff] at hj
            rcases hj with ⟨hjlt, hjle⟩
            have hu_eq : (⟨(j0 : ℕ) + 1, hjlt⟩ : Fin m) = u := Fin.ext (by
              simp only [hj0val]; omega)
            simpa [hu_eq] using hjle
          · split_ifs at hmem with hkm
            · simp only [Finset.mem_singleton, Fin.castSucc_inj] at hmem
              omega
            · simp at hmem

private lemma disjoint_rDescentSet_parts {m : ℕ} (k : Fin m) (π : Perm (Fin m)) (r : ℕ) :
    _root_.Disjoint
      ((((rDescentSet π) r).filter fun j : Fin m ↦ (j : ℕ) + 1 < (k : ℕ)).map Fin.castSuccEmb)
      ((((rDescentSet π) r).filter fun j : Fin m ↦ k ≤ j).map (Fin.succEmb m)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_map, Finset.mem_filter, Fin.castSuccEmb_apply, Fin.coe_succEmb] at hx1 hx2
  rcases hx1 with ⟨j₁, ⟨_, hj₁⟩, rfl⟩
  rcases hx2 with ⟨j₂, ⟨_, hj₂⟩, hj₂eq⟩
  have hval := congrArg Fin.val hj₂eq
  simp only [Fin.val_succ, Fin.val_castSucc] at hval
  have hkj₂ : (k : ℕ) ≤ (j₂ : ℕ) := hj₂
  omega

private lemma disjoint_rDescentSet_singleton {m : ℕ} (k : Fin m) (π : Perm (Fin m)) (r : ℕ) :
    _root_.Disjoint
      ((((rDescentSet π) r).filter fun j : Fin m ↦ (j : ℕ) + 1 < (k : ℕ)).map Fin.castSuccEmb ∪
        (((rDescentSet π) r).filter fun j : Fin m ↦ k ≤ j).map (Fin.succEmb m))
      (if (π k : ℕ) + r ≤ m then ({k.castSucc} : Finset (Fin (m + 1))) else ∅) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  split_ifs at hx2 with hkm
  · simp only [Finset.mem_singleton] at hx2
    subst hx2
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Fin.castSuccEmb_apply,
      Fin.coe_succEmb] at hx1
    rcases hx1 with ⟨j₁, ⟨_, hj₁⟩, hj₁eq⟩ | ⟨j₂, ⟨_, hj₂⟩, hj₂eq⟩
    · have hval := congrArg Fin.val hj₁eq
      simp only [Fin.val_castSucc] at hval
      omega
    · have hval := congrArg Fin.val hj₂eq
      simp only [Fin.val_succ, Fin.val_castSucc] at hval
      have hkj₂ : (k : ℕ) ≤ (j₂ : ℕ) := hj₂
      omega
  · simp at hx2

private lemma rDescentSet_partition_eq {m : ℕ} (k : Fin m) (π : Perm (Fin m)) (r : ℕ) :
    (rDescentSet π) r =
      (((rDescentSet π) r).filter fun j : Fin m ↦ (j : ℕ) + 1 < (k : ℕ)) ∪
        (((rDescentSet π) r).filter fun j : Fin m ↦ (j : ℕ) + 1 = (k : ℕ)) ∪
        (((rDescentSet π) r).filter fun j : Fin m ↦ k ≤ j) := by
  ext j
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hj
    rcases lt_trichotomy ((j : ℕ) + 1) (k : ℕ) with h | h | h
    · exact Or.inl (Or.inl ⟨hj, h⟩)
    · exact Or.inl (Or.inr ⟨hj, h⟩)
    · exact Or.inr ⟨hj, Fin.le_def.mpr (by omega)⟩
  · rintro ((⟨hj, _⟩ | ⟨hj, _⟩) | ⟨hj, _⟩) <;> exact hj

private lemma rDescentSet_partition_card {m : ℕ} (k : Fin m) (π : Perm (Fin m)) (r : ℕ) :
    ((rDescentSet π) r).card =
      (((rDescentSet π) r).filter fun j : Fin m ↦ (j : ℕ) + 1 < (k : ℕ)).card +
      (((rDescentSet π) r).filter fun j : Fin m ↦ (j : ℕ) + 1 = (k : ℕ)).card +
      (((rDescentSet π) r).filter fun j : Fin m ↦ k ≤ j).card := by
  have hd12 : _root_.Disjoint
      (((rDescentSet π) r).filter fun j : Fin m ↦ (j : ℕ) + 1 < (k : ℕ))
      (((rDescentSet π) r).filter fun j : Fin m ↦ (j : ℕ) + 1 = (k : ℕ)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter] at hj1 hj2
    omega
  have hd123 : _root_.Disjoint
      ((((rDescentSet π) r).filter fun j : Fin m ↦ (j : ℕ) + 1 < (k : ℕ)) ∪
        (((rDescentSet π) r).filter fun j : Fin m ↦ (j : ℕ) + 1 = (k : ℕ)))
      (((rDescentSet π) r).filter fun j : Fin m ↦ k ≤ j) := by
    rw [Finset.disjoint_left]
    intro j hj12 hj3
    simp only [Finset.mem_union, Finset.mem_filter] at hj12 hj3
    have hkj : (k : ℕ) ≤ (j : ℕ) := hj3.2
    rcases hj12 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  conv_lhs => rw [rDescentSet_partition_eq k π r]
  rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]

private lemma rDescentSet_partition_sum {m : ℕ} (k : Fin m) (π : Perm (Fin m)) (r : ℕ) :
    (∑ j ∈ (rDescentSet π) r, ((j : ℕ) + 1)) =
      (∑ j ∈ ((rDescentSet π) r).filter fun j : Fin m ↦ (j : ℕ) + 1 < (k : ℕ), ((j : ℕ) + 1)) +
      (∑ j ∈ ((rDescentSet π) r).filter fun j : Fin m ↦ (j : ℕ) + 1 = (k : ℕ), ((j : ℕ) + 1)) +
      (∑ j ∈ ((rDescentSet π) r).filter fun j : Fin m ↦ k ≤ j, ((j : ℕ) + 1)) := by
  have hd12 : _root_.Disjoint
      (((rDescentSet π) r).filter fun j : Fin m ↦ (j : ℕ) + 1 < (k : ℕ))
      (((rDescentSet π) r).filter fun j : Fin m ↦ (j : ℕ) + 1 = (k : ℕ)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter] at hj1 hj2
    omega
  have hd123 : _root_.Disjoint
      ((((rDescentSet π) r).filter fun j : Fin m ↦ (j : ℕ) + 1 < (k : ℕ)) ∪
        (((rDescentSet π) r).filter fun j : Fin m ↦ (j : ℕ) + 1 = (k : ℕ)))
      (((rDescentSet π) r).filter fun j : Fin m ↦ k ≤ j) := by
    rw [Finset.disjoint_left]
    intro j hj12 hj3
    simp only [Finset.mem_union, Finset.mem_filter] at hj12 hj3
    have hkj : (k : ℕ) ≤ (j : ℕ) := hj3.2
    rcases hj12 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  conv_lhs => rw [rDescentSet_partition_eq k π r]
  rw [Finset.sum_union hd123, Finset.sum_union hd12]

private lemma card_filter_rDescentSet_ge_eq {m : ℕ} (k : Fin m) (π : Perm (Fin m)) (r : ℕ) :
    (((rDescentSet π) r).filter fun j : Fin m ↦ k ≤ j).card =
      (((rawlingsSpecialPos π) r).filter fun x : Fin m ↦
        k < x ∧ ∃ j : Fin m, (j : ℕ) + 1 = (x : ℕ) ∧ j ∈ (rDescentSet π) r).card := by
  refine Finset.card_bij
    (fun j hj ↦ ⟨(j : ℕ) + 1, by
      have hj' := (Finset.mem_filter.mp hj).1
      rw [mem_rDescentSet_iff, isRDescentAt_iff] at hj'
      exact hj'.1⟩) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, mem_rawlingsSpecialPos_iff] at hj ⊢
    have hkj : (k : ℕ) ≤ (j : ℕ) := hj.2
    refine ⟨Or.inl ⟨j, rfl, hj.1⟩, Fin.lt_def.mpr (by simp; omega), j, rfl, hj.1⟩
  · intro j₁ _ j₂ _ h
    have hval : (j₁ : ℕ) + 1 = (j₂ : ℕ) + 1 := by
      simpa only [Fin.val_mk] using congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro x hx
    simp only [Finset.mem_filter, mem_rawlingsSpecialPos_iff] at hx
    rcases hx.2.2 with ⟨j, hjx, hj⟩
    have hkx : (k : ℕ) < (x : ℕ) := hx.2.1
    refine ⟨j, Finset.mem_filter.mpr ⟨hj, Fin.le_def.mpr (by omega)⟩, Fin.ext hjx⟩

private lemma card_filter_top_ge_eq {m : ℕ} (k : Fin m) (π : Perm (Fin m)) (r : ℕ) :
    (Finset.univ.filter fun j : Fin m ↦ k.castSucc ≤ j.castSucc ∧ m + 1 ≤ (π j : ℕ) + r).card =
      (((rawlingsSpecialPos π) r).filter fun x : Fin m ↦
        k ≤ x ∧ m + 1 ≤ (π x : ℕ) + r).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_le_castSucc_iff,
    mem_rawlingsSpecialPos_iff]
  exact ⟨fun ⟨hkx, hxr⟩ ↦ ⟨Or.inr hxr, hkx, hxr⟩, fun ⟨_, hkx, hxr⟩ ↦ ⟨hkx, hxr⟩⟩

/-- Lemma `\ref{Raw}`, part 1: effect of `rawlingsMap` on `rDescentCount`. -/
theorem rDescentCount_rawlingsMap {m : ℕ} (r : ℕ) (hr1 : 1 ≤ r) (hrm : r ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    (rDescentCount (rawlingsMap r π c)) r =
      if (c : ℕ) ≤ (rDescentCount π) r + r - 1 then (rDescentCount π) r
      else (rDescentCount π) r + 1 := by
  rw [rawlingsMap_def, rDescentCount_def, ← card_rawlingsSpecialPos π hr1 hrm]
  rcases fin_eq_last_or_eq_castSucc (((rawlingsSpaceLabelEquiv π) r).symm c) with
    hp_last | ⟨k, hp_cast⟩
  · rw [hp_last]
    have hc0 : (c : ℕ) = 0 := (rawlingsSpaceLabelEquiv_symm_eq_last_iff π r c).mp hp_last
    have hcle : (c : ℕ) ≤ ((rawlingsSpecialPos π) r).card := by omega
    rw [show ((if (c : ℕ) ≤ ((rawlingsSpecialPos π) r).card then
          (rDescentCount π) r else (rDescentCount π) r + 1) = (rDescentCount π) r) from by
        simp only [hcle, ite_true],
      rDescentSet_insertValueTop_last π r, Finset.card_map, rDescentCount_def]
  · rw [hp_cast]
    have hpart := rDescentSet_partition_card k π r
    have hset := rDescentSet_insertValueTop_castSucc k π r
    rw [hset, Finset.card_union_of_disjoint (disjoint_rDescentSet_singleton k π r),
      Finset.card_union_of_disjoint (disjoint_rDescentSet_parts k π r),
      Finset.card_map, Finset.card_map]
    by_cases hkS : k ∈ (rawlingsSpecialPos π) r
    · have hc_le : (c : ℕ) ≤ ((rawlingsSpecialPos π) r).card :=
        ((rawlingsSpaceLabelEquiv_symm_mem_iff π r c).mp ⟨k, hkS, hp_cast⟩).2
      simp only [hc_le, ite_true]
      rw [mem_rawlingsSpecialPos_iff] at hkS
      rcases hkS with hk1 | hk2
      · have hnot : ¬ m + 1 ≤ (π k : ℕ) + r := not_top_of_pred_mem_rDescentSet hk1
        have hkm : (π k : ℕ) + r ≤ m := by omega
        have hD2 : (((rDescentSet π) r).filter fun j : Fin m ↦ (j : ℕ) + 1 = (k : ℕ)).card = 1 := by
          rcases hk1 with ⟨j, hjk, hj⟩
          have hsingleton :
              ((rDescentSet π) r).filter (fun j' : Fin m ↦ (j' : ℕ) + 1 = (k : ℕ)) = {j} := by
            ext j'
            simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h ↦ Fin.ext (by omega), fun h ↦ h ▸ ⟨hj, hjk⟩⟩
          rw [hsingleton, Finset.card_singleton]
        simp only [hkm, ite_true, Finset.card_singleton]
        rw [rDescentCount_def, hpart, hD2]
        omega
      · have hnot1 : ¬ (∃ j : Fin m, (j : ℕ) + 1 = (k : ℕ) ∧ j ∈ (rDescentSet π) r) :=
          fun h ↦ not_top_of_pred_mem_rDescentSet h hk2
        have hD2 : (((rDescentSet π) r).filter fun j : Fin m ↦ (j : ℕ) + 1 = (k : ℕ)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hj hjk
          exact hnot1 ⟨j, hjk, hj⟩
        have hkm : ¬ (π k : ℕ) + r ≤ m := by omega
        simp only [hkm, ite_false, Finset.card_empty]
        rw [rDescentCount_def, hpart, hD2]
        omega
    · have hc_gt : ((rawlingsSpecialPos π) r).card < (c : ℕ) :=
        (rawlingsSpaceLabelEquiv_symm_notMem_iff π r c).mp ⟨k, hkS, hp_cast⟩
      simp only [not_le.mpr hc_gt, ite_false]
      rw [mem_rawlingsSpecialPos_iff, not_or] at hkS
      have hD2 : (((rDescentSet π) r).filter fun j : Fin m ↦ (j : ℕ) + 1 = (k : ℕ)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j hj hjk
        exact hkS.1 ⟨j, hjk, hj⟩
      have hkm : (π k : ℕ) + r ≤ m := by omega
      simp only [hkm, ite_true, Finset.card_singleton]
      rw [rDescentCount_def, hpart, hD2]
      omega

/-- Lemma `\ref{Raw}`, part 2: effect of `rawlingsMap` on `rMajorIndex` (valid for all
`r : ℕ`). -/
theorem rMajorIndex_rawlingsMap {m : ℕ} (r : ℕ) (π : Perm (Fin m)) (c : Fin (m + 1)) :
    (rMajorIndex (rawlingsMap r π c)) r = (rMajorIndex π) r + (c : ℕ) := by
  rw [rawlingsMap_def, rMajorIndex_def, rMajorIndex_def]
  have hc_eq :
      ((rawlingsSpaceLabel π) r (((rawlingsSpaceLabelEquiv π) r).symm c) : ℕ) = (c : ℕ) := by
    have := ((rawlingsSpaceLabelEquiv π) r).apply_symm_apply c
    simpa only [rawlingsSpaceLabelEquiv_apply] using congrArg Fin.val this
  rcases fin_eq_last_or_eq_castSucc (((rawlingsSpaceLabelEquiv π) r).symm c) with
    hp_last | ⟨k, hp_cast⟩
  · rw [hp_last]
    have hc0 : (c : ℕ) = 0 := (rawlingsSpaceLabelEquiv_symm_eq_last_iff π r c).mp hp_last
    rw [hc0, add_zero, rDescentSet_insertValueTop_last π r, Finset.sum_map,
      card_rInvSet_insertValueTop]
    have hfilt : (Finset.univ.filter fun j : Fin m ↦
        Fin.last m ≤ j.castSucc ∧ m + 1 ≤ (π j : ℕ) + r) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro hle
      exact absurd hle (not_le_of_gt (Fin.castSucc_lt_last j))
    rw [hfilt, Finset.card_empty, add_zero]
    rfl
  · rw [hp_cast]
    have hsum := rDescentSet_partition_sum k π r
    have hset := rDescentSet_insertValueTop_castSucc k π r
    rw [hset, Finset.sum_union (disjoint_rDescentSet_singleton k π r),
      Finset.sum_union (disjoint_rDescentSet_parts k π r),
      Finset.sum_map, Finset.sum_map, card_rInvSet_insertValueTop]
    have hmap1 :
        ∑ j ∈ ((rDescentSet π) r).filter (fun j : Fin m ↦ (j : ℕ) + 1 < (k : ℕ)),
          (((Fin.castSuccEmb j : Fin (m + 1)) : ℕ) + 1) =
        ∑ j ∈ ((rDescentSet π) r).filter (fun j : Fin m ↦ (j : ℕ) + 1 < (k : ℕ)),
          ((j : ℕ) + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ by simp
    have hmap2 :
        ∑ j ∈ ((rDescentSet π) r).filter (fun j : Fin m ↦ k ≤ j),
          (((Fin.succEmb m j : Fin (m + 1)) : ℕ) + 1) =
        (∑ j ∈ ((rDescentSet π) r).filter (fun j : Fin m ↦ k ≤ j), ((j : ℕ) + 1)) +
          (((rDescentSet π) r).filter fun j : Fin m ↦ k ≤ j).card := by
      have hterm :
          ∑ j ∈ ((rDescentSet π) r).filter (fun j : Fin m ↦ k ≤ j),
            (((Fin.succEmb m j : Fin (m + 1)) : ℕ) + 1) =
          ∑ j ∈ ((rDescentSet π) r).filter (fun j : Fin m ↦ k ≤ j), (((j : ℕ) + 1) + 1) := by
        refine Finset.sum_congr rfl fun j _ ↦ by simp
      rw [hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hmap1, hmap2, card_filter_rDescentSet_ge_eq, card_filter_top_ge_eq]
    have hsplitS : ∀ x : Fin m, x ∈ (rawlingsSpecialPos π) r →
        ((∃ j : Fin m, (j : ℕ) + 1 = (x : ℕ) ∧ j ∈ (rDescentSet π) r) ↔
          ¬ m + 1 ≤ (π x : ℕ) + r) := by
      intro x hx
      rw [mem_rawlingsSpecialPos_iff] at hx
      constructor
      · exact not_top_of_pred_mem_rDescentSet
      · intro hnot
        exact hx.resolve_right hnot
    by_cases hkS : k ∈ (rawlingsSpecialPos π) r
    · have hc_val : (c : ℕ) = (((rawlingsSpecialPos π) r).filter (k ≤ ·)).card := by
        rw [← hc_eq, hp_cast, val_rawlingsSpaceLabel_castSucc_of_mem hkS]
      have hSfilt : (((rawlingsSpecialPos π) r).filter (k ≤ ·)).card =
          (((rawlingsSpecialPos π) r).filter fun x : Fin m ↦
            k ≤ x ∧ ∃ j : Fin m, (j : ℕ) + 1 = (x : ℕ) ∧ j ∈ (rDescentSet π) r).card +
          (((rawlingsSpecialPos π) r).filter fun x : Fin m ↦
            k ≤ x ∧ m + 1 ≤ (π x : ℕ) + r).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext x
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hx, hkx⟩
            by_cases h1 : ∃ j : Fin m, (j : ℕ) + 1 = (x : ℕ) ∧ j ∈ (rDescentSet π) r
            · exact Or.inl ⟨hx, hkx, h1⟩
            · exact Or.inr ⟨hx, hkx, by
                by_contra hnot
                exact h1 ((hsplitS x hx).mpr hnot)⟩
          · rintro (⟨hx, hkx, _⟩ | ⟨hx, hkx, _⟩) <;> exact ⟨hx, hkx⟩
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_filter] at hx1 hx2
          exact not_top_of_pred_mem_rDescentSet hx1.2.2 hx2.2.2
      rw [hc_val, hSfilt]
      have hkS' := hkS
      rw [mem_rawlingsSpecialPos_iff] at hkS'
      rcases hkS' with hk1 | hk2
      · have hnot : ¬ m + 1 ≤ (π k : ℕ) + r := not_top_of_pred_mem_rDescentSet hk1
        have hkm : (π k : ℕ) + r ≤ m := by omega
        have hD2 :
            ∑ j ∈ ((rDescentSet π) r).filter (fun j : Fin m ↦ (j : ℕ) + 1 = (k : ℕ)),
              ((j : ℕ) + 1) = (k : ℕ) := by
          rcases hk1 with ⟨j, hjk, hj⟩
          have hsingleton :
              ((rDescentSet π) r).filter (fun j' : Fin m ↦ (j' : ℕ) + 1 = (k : ℕ)) = {j} := by
            ext j'
            simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h ↦ Fin.ext (by omega), fun h ↦ h ▸ ⟨hj, hjk⟩⟩
          rw [hsingleton, Finset.sum_singleton, hjk]
        have hSplit1 :
            (((rawlingsSpecialPos π) r).filter fun x : Fin m ↦
              k ≤ x ∧ ∃ j : Fin m, (j : ℕ) + 1 = (x : ℕ) ∧ j ∈ (rDescentSet π) r).card =
            1 + (((rawlingsSpecialPos π) r).filter fun x : Fin m ↦
              k < x ∧ ∃ j : Fin m, (j : ℕ) + 1 = (x : ℕ) ∧ j ∈ (rDescentSet π) r).card := by
          have hun :
              ((rawlingsSpecialPos π) r).filter (fun x : Fin m ↦
                k ≤ x ∧ ∃ j : Fin m, (j : ℕ) + 1 = (x : ℕ) ∧ j ∈ (rDescentSet π) r) =
              {k} ∪ ((rawlingsSpecialPos π) r).filter (fun x : Fin m ↦
                k < x ∧ ∃ j : Fin m, (j : ℕ) + 1 = (x : ℕ) ∧ j ∈ (rDescentSet π) r) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
            constructor
            · rintro ⟨hx, hkx, h1⟩
              rcases eq_or_lt_of_le hkx with rfl | hlt
              · exact Or.inl rfl
              · exact Or.inr ⟨hx, hlt, h1⟩
            · rintro (rfl | ⟨hx, hlt, h1⟩)
              · exact ⟨hkS, le_rfl, hk1⟩
              · exact ⟨hx, hlt.le, h1⟩
          rw [hun, Finset.card_union_of_disjoint, Finset.card_singleton]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_singleton] at hx1
          subst hx1
          simp only [Finset.mem_filter] at hx2
          exact hx2.2.1.false
        simp only [hkm, ite_true, Finset.sum_singleton, Fin.val_castSucc]
        rw [hsum, hD2, hSplit1]
        omega
      · have hnot1 : ¬ (∃ j : Fin m, (j : ℕ) + 1 = (k : ℕ) ∧ j ∈ (rDescentSet π) r) :=
          fun h ↦ not_top_of_pred_mem_rDescentSet h hk2
        have hD2 :
            ∑ j ∈ ((rDescentSet π) r).filter (fun j : Fin m ↦ (j : ℕ) + 1 = (k : ℕ)),
              ((j : ℕ) + 1) = 0 := by
          have hempty :
              ((rDescentSet π) r).filter (fun j : Fin m ↦ (j : ℕ) + 1 = (k : ℕ)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro j hj hjk
            exact hnot1 ⟨j, hjk, hj⟩
          rw [hempty, Finset.sum_empty]
        have hkm : ¬ (π k : ℕ) + r ≤ m := by omega
        have hSplit1 :
            (((rawlingsSpecialPos π) r).filter fun x : Fin m ↦
              k ≤ x ∧ ∃ j : Fin m, (j : ℕ) + 1 = (x : ℕ) ∧ j ∈ (rDescentSet π) r).card =
            (((rawlingsSpecialPos π) r).filter fun x : Fin m ↦
              k < x ∧ ∃ j : Fin m, (j : ℕ) + 1 = (x : ℕ) ∧ j ∈ (rDescentSet π) r).card := by
          congr 1
          ext x
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hx, hkx, h1⟩
            rcases eq_or_lt_of_le hkx with rfl | hlt
            · exact absurd h1 hnot1
            · exact ⟨hx, hlt, h1⟩
          · rintro ⟨hx, hlt, h1⟩
            exact ⟨hx, hlt.le, h1⟩
        simp only [hkm, ite_false, Finset.sum_empty]
        rw [hsum, hD2, hSplit1]
        omega
    · have hc_val : (c : ℕ) = ((rawlingsSpecialPos π) r).card +
          (((rawlingsSpecialPos π) r)ᶜ.filter (· ≤ k)).card := by
        rw [← hc_eq, hp_cast, val_rawlingsSpaceLabel_castSucc_of_notMem hkS]
      have hkS' := hkS
      rw [mem_rawlingsSpecialPos_iff, not_or] at hkS'
      have hD2 :
          ∑ j ∈ ((rDescentSet π) r).filter (fun j : Fin m ↦ (j : ℕ) + 1 = (k : ℕ)),
            ((j : ℕ) + 1) = 0 := by
        have hempty :
            ((rDescentSet π) r).filter (fun j : Fin m ↦ (j : ℕ) + 1 = (k : ℕ)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j hj hjk
          exact hkS'.1 ⟨j, hjk, hj⟩
        rw [hempty, Finset.sum_empty]
      have hkm : (π k : ℕ) + r ≤ m := by omega
      have hS_split : ((rawlingsSpecialPos π) r).card =
          (((rawlingsSpecialPos π) r).filter (· ≤ k)).card +
            (((rawlingsSpecialPos π) r).filter (k < ·)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext x
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hx
            rcases le_or_gt x k with h | h
            · exact Or.inl ⟨hx, h⟩
            · exact Or.inr ⟨hx, h⟩
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_filter] at hx1 hx2
          exact hx2.2.not_ge hx1.2
      have hle_k : (((rawlingsSpecialPos π) r).filter (· ≤ k)).card +
          (((rawlingsSpecialPos π) r)ᶜ.filter (· ≤ k)).card = (k : ℕ) + 1 := by
        rw [← Finset.card_union_of_disjoint]
        · have hun : ((rawlingsSpecialPos π) r).filter (· ≤ k) ∪
              ((rawlingsSpecialPos π) r)ᶜ.filter (· ≤ k) = Finset.univ.filter (· ≤ k) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ,
              true_and]
            tauto
          rw [hun]
          have hIic : (Finset.univ.filter fun x : Fin m ↦ x ≤ k) = Finset.Iic k := by
            ext x; simp
          rw [hIic, Fin.card_Iic]
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_filter, Finset.mem_compl] at hx1 hx2
          exact hx2.1 hx1.1
      have hgt_k : (((rawlingsSpecialPos π) r).filter (k < ·)).card =
          (((rawlingsSpecialPos π) r).filter fun x : Fin m ↦
            k < x ∧ ∃ j : Fin m, (j : ℕ) + 1 = (x : ℕ) ∧ j ∈ (rDescentSet π) r).card +
          (((rawlingsSpecialPos π) r).filter fun x : Fin m ↦
            k ≤ x ∧ m + 1 ≤ (π x : ℕ) + r).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext x
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hx, hkx⟩
            by_cases h1 : ∃ j : Fin m, (j : ℕ) + 1 = (x : ℕ) ∧ j ∈ (rDescentSet π) r
            · exact Or.inl ⟨hx, hkx, h1⟩
            · exact Or.inr ⟨hx, hkx.le, by
                by_contra hnot
                exact h1 ((hsplitS x hx).mpr hnot)⟩
          · rintro (⟨hx, hkx, _⟩ | ⟨hx, hkx, h2⟩)
            · exact ⟨hx, hkx⟩
            · rcases eq_or_lt_of_le hkx with rfl | hlt
              · exact absurd h2 hkS'.2
              · exact ⟨hx, hlt⟩
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_filter] at hx1 hx2
          exact not_top_of_pred_mem_rDescentSet hx1.2.2 hx2.2.2
      simp only [hkm, ite_true, Finset.sum_singleton, Fin.val_castSucc]
      rw [hsum, hD2, hc_val, hS_split]
      omega

end RawlingsLemma

section GeneratingIdentities

/-- Inserting `Fin.last m` at index `p : Fin (m + 1)` into `π : Perm (Fin m)` adds `m - p`
inversions. -/
theorem invCount_insertValueTop {m : ℕ} (p : Fin (m + 1)) (π : Perm (Fin m)) :
    (invCount (insertValueTop p π)) = (invCount π) + (m - (p : ℕ)) := by
  let τ := insertValueTop p π
  rw [invCount_def, Finset.card_univ_inversions_eq_comp_succAbove τ p, invCount_def]
  have hcomp :
      (Finset.univ.inversions (τ ∘ p.succAbove)).card = (Finset.univ.inversions π).card := by
    congr 1
    ext ⟨i, j⟩
    simp only [Finset.mem_inversions, Finset.mem_univ, Function.comp_apply, true_and, τ,
      insertValueTop_apply_succAbove, Fin.castSucc_lt_castSucc_iff]
  have hright : (Finset.univ.filter fun j : Fin (m + 1) ↦ p < j ∧ τ j < τ p).card =
      m - (p : ℕ) := by
    have hfilt : (Finset.univ.filter fun j : Fin (m + 1) ↦ p < j ∧ τ j < τ p) =
        Finset.Ioi p := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi,
        and_iff_left_iff_imp]
      intro hpj
      have hjp : j ≠ p := hpj.ne'
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hjp
      rw [← hk]
      simp [τ, Fin.castSucc_lt_last]
    rw [hfilt, Fin.card_Ioi]
    omega
  have hleft : (Finset.univ.filter fun i : Fin (m + 1) ↦ i < p ∧ τ p < τ i).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hlt
    have hmax : τ i ≤ τ p := by
      simp [τ, Fin.le_last]
    exact hmax.not_gt hlt.2
  rw [hcomp, hright, hleft, add_zero]

/-- MacMahon's inversion generating identity (Eq. `\eqref{invmaj}`):
$\sum_{\sigma \in \mathfrak{S}_n} q^{\mathrm{inv}(\sigma)} = [n]_q!$. -/
theorem sum_perm_pow_invCount_eq_qFactorial {R : Type*} [CommSemiring R] (n : ℕ) (q : R) :
    ∑ σ : Perm (Fin n), q ^ (invCount σ) = QAnalogue.qFactorial q n := by
  induction n with
  | zero =>
    simp [QAnalogue.qFactorial_zero]
  | succ m ih =>
    rw [QAnalogue.qFactorial_succ, ← ih]
    rw [← Fintype.sum_equiv insertValueTopEquiv
      (fun x : Fin (m + 1) × Perm (Fin m) ↦ q ^ (invCount (insertValueTop x.1 x.2)))
      (fun σ : Perm (Fin (m + 1)) ↦ q ^ (invCount σ))
      (fun _ ↦ rfl)]
    simp_rw [invCount_insertValueTop, pow_add, Fintype.sum_prod_type]
    have hsum : ∀ p : Fin (m + 1),
        (∑ π : Perm (Fin m), q ^ (invCount π) * q ^ (m - (p : ℕ))) =
          (∑ π : Perm (Fin m), q ^ (invCount π)) * q ^ (m - (p : ℕ)) := fun p ↦ by
      rw [← Finset.sum_mul]
    simp_rw [hsum, ← Finset.mul_sum]
    have hqint : (∑ p : Fin (m + 1), q ^ (m - (p : ℕ))) = QAnalogue.qInt q (m + 1) := by
      rw [← Equiv.sum_comp Fin.revPerm (fun p : Fin (m + 1) ↦ q ^ (m - (p : ℕ)))]
      have hrev : ∀ p : Fin (m + 1), m - (Fin.revPerm p : ℕ) = (p : ℕ) := fun p ↦ by
        simp only [Fin.revPerm_apply, Fin.val_rev]
        omega
      simp_rw [hrev]
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ q ^ i), QAnalogue.qInt_def]
    rw [hqint]

/-- MacMahon's inversion generating identity in product form:
$\sum_{\sigma \in \mathfrak{S}_n} q^{\mathrm{inv}(\sigma)} = \prod_{i = 1}^n [i]_q$. -/
theorem sum_perm_pow_invCount_eq_prod_qInt {R : Type*} [CommSemiring R] (n : ℕ) (q : R) :
    ∑ σ : Perm (Fin n), q ^ (invCount σ) = ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt q i := by
  rw [sum_perm_pow_invCount_eq_qFactorial, QAnalogue.qFactorial_eq_prod_Icc]

/-- Rawlings's $r$-major index generating identity (valid for all `r : ℕ`):
$\sum_{\sigma \in \mathfrak{S}_n} q^{\mathrm{rmaj}(\sigma)} = [n]_q!$. -/
theorem sum_perm_pow_rMajorIndex_eq_qFactorial {R : Type*} [CommSemiring R] (n r : ℕ)
    (q : R) :
    ∑ σ : Perm (Fin n), q ^ (rMajorIndex σ) r = QAnalogue.qFactorial q n := by
  induction n with
  | zero =>
    simp [QAnalogue.qFactorial_zero]
  | succ m ih =>
    rw [QAnalogue.qFactorial_succ, ← ih]
    rw [← Fintype.sum_equiv (rawlingsMapEquiv m r)
      (fun x : Perm (Fin m) × Fin (m + 1) ↦ q ^ (rMajorIndex (rawlingsMap r x.1 x.2)) r)
      (fun σ : Perm (Fin (m + 1)) ↦ q ^ (rMajorIndex σ) r)
      (fun _ ↦ rfl)]
    simp_rw [rMajorIndex_rawlingsMap r, pow_add, Fintype.sum_prod_type]
    have hsum : ∀ π : Perm (Fin m),
        (∑ c : Fin (m + 1), q ^ (rMajorIndex π) r * q ^ (c : ℕ)) =
          q ^ (rMajorIndex π) r * QAnalogue.qInt q (m + 1) := fun π ↦ by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ q ^ i), QAnalogue.qInt_def]
    simp_rw [hsum, ← Finset.sum_mul]

/-- Equidistribution of `rMajorIndex r` and `invCount` over `Perm (Fin n)` for all `r : ℕ`. -/
theorem sum_perm_pow_rMajorIndex_eq_sum_perm_pow_invCount {R : Type*} [CommSemiring R] (n r : ℕ)
    (q : R) :
    ∑ σ : Perm (Fin n), q ^ (rMajorIndex σ) r = ∑ σ : Perm (Fin n), q ^ (invCount σ) := by
  rw [sum_perm_pow_rMajorIndex_eq_qFactorial n r q, sum_perm_pow_invCount_eq_qFactorial]

/-- MacMahon's major-index generating identity (Eq. `\eqref{invmaj}`):
$\sum_{\sigma \in \mathfrak{S}_n} q^{\mathrm{maj}(\sigma)} = [n]_q!$. -/
theorem sum_perm_pow_majorIndex_eq_qFactorial {R : Type*} [CommSemiring R] (n : ℕ) (q : R) :
    ∑ σ : Perm (Fin n), q ^ σ.majorIndex = QAnalogue.qFactorial q n := by
  simp_rw [← rMajorIndex_one]
  exact sum_perm_pow_rMajorIndex_eq_qFactorial n 1 q

/-- MacMahon's equidistribution theorem (Eq. `\eqref{invmaj}`):
$\sum_{\sigma \in \mathfrak{S}_n} q^{\mathrm{maj}(\sigma)} =
\sum_{\sigma \in \mathfrak{S}_n} q^{\mathrm{inv}(\sigma)}$. -/
theorem sum_perm_pow_majorIndex_eq_sum_perm_pow_invCount {R : Type*} [CommSemiring R]
    (n : ℕ) (q : R) :
    ∑ σ : Perm (Fin n), q ^ σ.majorIndex = ∑ σ : Perm (Fin n), q ^ (invCount σ) := by
  rw [sum_perm_pow_majorIndex_eq_qFactorial, sum_perm_pow_invCount_eq_qFactorial]

end GeneratingIdentities

section Witnesses

/-- Verification of Rawlings's $2$-maj-labeling and insertion on the paper's running example
$\pi = 475398216 \in \mathfrak{S}_9$, where the space labels are `[5, 6, 4, 3, 2, 7, 1, 8, 9, 0]`
and $\phi^{\mathrm{maj}}_{2, 10}(\pi, 7) = 47539(10)8216$. -/
theorem fin9_rawlings_running_example :
    let π := (PatternPerm.ofList [4, 7, 5, 3, 9, 8, 2, 1, 6]
      (by decide) (by decide) (by decide)).perm
    let τ := (PatternPerm.ofList [4, 7, 5, 3, 9, 10, 8, 2, 1, 6]
      (by decide) (by decide) (by decide)).perm
    (List.finRange 10).map (fun p ↦ ((rawlingsSpaceLabel π) 2 p : ℕ)) =
        [5, 6, 4, 3, 2, 7, 1, 8, 9, 0] ∧
      rawlingsMap 2 π 7 = τ := by
  intro π τ
  constructor
  · decide
  · rw [rawlingsMap_def]
    have hp : ((rawlingsSpaceLabelEquiv π) 2).symm 7 = 5 := by
      rw [Equiv.symm_apply_eq, rawlingsSpaceLabelEquiv_apply]
      decide
    rw [hp]
    ext i
    fin_cases i <;> decide

end Witnesses

end Papers.arxiv_2408_04185
