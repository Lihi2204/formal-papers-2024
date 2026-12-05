module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Tarannikov, "On the number of
   partitions of the hypercube ${\bf Z}_q^n$ into large subcubes", arXiv:2411.04479,
   https://arxiv.org/abs/2411.04479, DOI: https://doi.org/10.33048/semi.2024.21.096. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2411_04479.StarMatrix

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# The Bang Operation on Star Matrices (Section 5)

This module formalizes Section 5 of Yuriy Tarannikov's preprint `arXiv:2411.04479`:

Given an equidimension codimension-`m` partition matrix `M : StarMatrix q r n`, a column
`i : Fin n`, and a symbol `a : Fin q`, the 5-step **bang operation** produces a new star matrix
`bangMatrix M hM i a`:
1. Delete column `i`.
2. Delete all rows in which column `i` contains a numerical value different from `a`.
3. Duplicate each row in which column `i` contains `some a` into `q` identical rows.
4. For each resulting stripe of `q` identical rows, add a new column containing `0, ..., q - 1`
   on that stripe and `*` (`none`) outside.
5. Delete any all-`*` columns.

We prove that the resulting matrix has the exact same row count `r`, is again an equidimension
codimension-`m` partition matrix (`bangMatrix_isEquidimPartitionMatrix`), is Agievich-primitive
(`bangMatrix_isAPrimitiveMatrix`), and satisfies the exact column count formula
`bangMatrix_colCount_formula`.

## Main declarations

- `Papers.arxiv_2411_04479.BangRowData`, `Papers.arxiv_2411_04479.bangRowEquiv`.
- `Papers.arxiv_2411_04479.bangNewColType`, `Papers.arxiv_2411_04479.bangRawColType`,
  `Papers.arxiv_2411_04479.bangKeepFinset`, `Papers.arxiv_2411_04479.bangKeepCard`.
- `Papers.arxiv_2411_04479.bangRawMatrix`, `Papers.arxiv_2411_04479.bangMatrix`.
- `Papers.arxiv_2411_04479.bangRawMatrix_isEquidimPartitionMatrix`,
  `Papers.arxiv_2411_04479.bangMatrix_isEquidimPartitionMatrix`,
  `Papers.arxiv_2411_04479.bangMatrix_isAPrimitiveMatrix`,
  `Papers.arxiv_2411_04479.bangMatrix_colCount_formula`.

## Source correspondence

Corresponds to Section 5 of `main.tex` (`arXiv:2411.04479`,
pp. 9–11).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_04479

section BangOperation

/-- Row index data for Steps 2–3 of the bang operation on column `i` with value `a`:
either `(r', none)` where `M r' i = none` (unsplit row), or `(r', some b)` where `M r' i = some a`
and `b : Fin q` indexes the `q` duplicated copies of row `r'`. -/
abbrev BangRowData {q r n : ℕ} (M : StarMatrix q r n) (i : Fin n) (a : Fin q) :=
  { p : Fin r × Option (Fin q) //
    (M p.1 i = none ∧ p.2 = none) ∨ (M p.1 i = some a ∧ p.2.isSome) }

/-- Fresh columns added in Step 4: one per duplicated stripe `r'` where `M r' i = some a`. -/
abbrev bangNewColType {q r n : ℕ} (M : StarMatrix q r n) (i : Fin n) (a : Fin q) : Type :=
  { r' : Fin r // M r' i = some a }

/-- Column index type after Steps 1–4 of the bang operation (before Step 5 deletes all-`*`
columns): remaining original columns `{ j : Fin n // j ≠ i }` plus fresh stripe columns. -/
abbrev bangRawColType {q r n : ℕ} (M : StarMatrix q r n) (i : Fin n) (a : Fin q) : Type :=
  { j : Fin n // j ≠ i } ⊕ bangNewColType M i a

/-- Raw entry evaluation for Steps 1–4 of the bang operation before deleting all-`*` columns. -/
def bangRawEntry {q r n : ℕ} (M : StarMatrix q r n) (i : Fin n) (a : Fin q)
    (row : BangRowData M i a) : bangRawColType M i a → Option (Fin q)
  | Sum.inl ⟨j, _⟩ => M row.1.1 j
  | Sum.inr ⟨r₀, _⟩ => if row.1.1 = r₀ then row.1.2 else none

@[simp]
lemma bangRawEntry_inl {q r n : ℕ} (M : StarMatrix q r n) (i : Fin n) (a : Fin q)
    (row : BangRowData M i a) (j : { j : Fin n // j ≠ i }) :
    bangRawEntry M i a row (Sum.inl j) = M row.1.1 j.1 := rfl

@[simp]
lemma bangRawEntry_inr {q r n : ℕ} (M : StarMatrix q r n) (i : Fin n) (a : Fin q)
    (row : BangRowData M i a) (r₀ : bangNewColType M i a) :
    bangRawEntry M i a row (Sum.inr r₀) = if row.1.1 = r₀.1 then row.1.2 else none := rfl

/-- Surviving columns after Step 5 (non-all-`*` columns of `bangRawColType M i a`). -/
abbrev bangKeepColType {q r n : ℕ} (M : StarMatrix q r n) (i : Fin n) (a : Fin q) : Type :=
  { k : bangRawColType M i a //
    ∃ row : BangRowData M i a, (bangRawEntry M i a row k).isSome }

/-- Decomposition of `BangRowData M i a` into unsplit `*`-rows (`Sum.inl`) and `q`-duplicated
rows (`Sum.inr`). -/
def bangRowEquivData {q r n : ℕ} (M : StarMatrix q r n) (i : Fin n) (a : Fin q) :
    BangRowData M i a ≃
      { r' : Fin r // M r' i = none } ⊕ ({ r' : Fin r // M r' i = some a } × Fin q) :=
  { toFun := fun ⟨⟨r', c⟩, h⟩ ↦
      match c with
      | none => Sum.inl ⟨r', by
          rcases h with h1 | h2
          · exact h1.1
          · simp at h2⟩
      | some b => Sum.inr (⟨r', by
          rcases h with h1 | h2
          · simp at h1
          · exact h2.1⟩, b)
    invFun := fun
      | Sum.inl ⟨r', hr'⟩ => ⟨(r', none), Or.inl ⟨hr', rfl⟩⟩
      | Sum.inr (⟨r', hr'⟩, b) => ⟨(r', some b), Or.inr ⟨hr', rfl⟩⟩
    left_inv := fun ⟨⟨r', c⟩, h⟩ ↦ by rcases c with _ | b <;> rfl
    right_inv := fun
      | Sum.inl ⟨r', hr'⟩ => rfl
      | Sum.inr (⟨r', hr'⟩, b) => rfl }

lemma card_bangRowData {q r n m : ℕ} {M : StarMatrix q r n}
    (hM : IsEquidimPartitionMatrix M m) (i : Fin n) (a : Fin q) :
    Fintype.card { r' : Fin r // M r' i = none } +
      Fintype.card { r' : Fin r // M r' i = some a } * q = r := by
  classical
  have hcardNone : Fintype.card { r' : Fin r // M r' i = none } = r - colSize M i := by
    rw [Fintype.card_subtype, colSize_def, colSupp_def]
    have hsum : (Finset.univ.filter fun r' : Fin r ↦ (M r' i).isSome).card +
        (Finset.univ.filter fun r' : Fin r ↦ M r' i = none).card = r := by
      have h1 : (Finset.univ.filter fun r' : Fin r ↦ M r' i = none) =
          Finset.univ.filter fun r' : Fin r ↦ ¬ (M r' i).isSome := by
        ext r'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases M r' i <;> simp
      rw [h1]
      simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
        (p := fun r' ↦ (M r' i).isSome)
    omega
  have hcardA : q * Fintype.card { r' : Fin r // M r' i = some a } = colSize M i := by
    rw [Fintype.card_subtype]
    exact (colSize_eq_mul_card_eq_some hM i a).symm
  have hle : colSize M i ≤ r := by
    rw [colSize_def, colSupp_def]
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin r)) (fun r' ↦ (M r' i).isSome)
  rw [hcardNone, mul_comm _ q, hcardA]
  exact Nat.sub_add_cancel hle

/-- Canonical equivalence `Fin r ≃ BangRowData M i a`, preserving the row count `r`. -/
noncomputable def bangRowEquiv {q r n m : ℕ} (M : StarMatrix q r n)
    (hM : IsEquidimPartitionMatrix M m) (i : Fin n) (a : Fin q) :
    Fin r ≃ BangRowData M i a := by
  classical
  let eNone : { r' : Fin r // M r' i = none } ≃
      Fin (Fintype.card { r' : Fin r // M r' i = none }) := Fintype.equivFin _
  let eA : { r' : Fin r // M r' i = some a } ≃
      Fin (Fintype.card { r' : Fin r // M r' i = some a }) := Fintype.equivFin _
  let eProd : ({ r' : Fin r // M r' i = some a } × Fin q) ≃
      Fin (Fintype.card { r' : Fin r // M r' i = some a } * q) :=
    (Equiv.prodCongr eA (Equiv.refl _)).trans finProdFinEquiv
  let eFin : ({ r' : Fin r // M r' i = none } ⊕ ({ r' : Fin r // M r' i = some a } × Fin q)) ≃
      Fin (Fintype.card { r' : Fin r // M r' i = none } +
        Fintype.card { r' : Fin r // M r' i = some a } * q) :=
    (Equiv.sumCongr eNone eProd).trans finSumFinEquiv
  let eR : Fin r ≃ Fin (Fintype.card { r' : Fin r // M r' i = none } +
      Fintype.card { r' : Fin r // M r' i = some a } * q) :=
    finCongr (card_bangRowData hM i a).symm
  exact eR.trans (eFin.symm.trans (bangRowEquivData M i a).symm)

lemma card_bangNewColType {q r n m : ℕ} (hq : 1 ≤ q) {M : StarMatrix q r n}
    (hM : IsEquidimPartitionMatrix M m) (i : Fin n) (a : Fin q) :
    (Finset.univ.filter fun r' : Fin r ↦ M r' i = some a).card = colSize M i / q := by
  have h1 := colSize_eq_mul_card_eq_some hM i a
  rw [h1, Nat.mul_div_right _ hq]

/-- Raw column count after Steps 1–4 (equals `(n - 1) + colSize M i / q` for `q ≥ 1`). -/
def bangRawColCount {q r n : ℕ} (M : StarMatrix q r n) (i : Fin n) (a : Fin q) : ℕ :=
  (n - 1) + (Finset.univ.filter fun r' : Fin r ↦ M r' i = some a).card

lemma bangRawColCount_eq {q r n m : ℕ} (hq : 1 ≤ q) {M : StarMatrix q r n}
    (hM : IsEquidimPartitionMatrix M m) (i : Fin n) (a : Fin q) :
    bangRawColCount M i a = (n - 1) + colSize M i / q := by
  rw [bangRawColCount, card_bangNewColType hq hM i a]

/-- Canonical column equivalence for Steps 1–4 of the bang operation (before Step 5). -/
noncomputable def bangRawColEquiv {q r n : ℕ} (M : StarMatrix q r n) (i : Fin n) (a : Fin q) :
    bangRawColType M i a ≃ Fin (bangRawColCount M i a) := by
  classical
  let e1 : { j : Fin n // j ≠ i } ≃ Fin (n - 1) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have h1 : Fintype.card { j : Fin n // j = i } = 1 := Fintype.card_unique
      rw [h1])
  let e2 : bangNewColType M i a ≃
      Fin (Finset.univ.filter fun r' : Fin r ↦ M r' i = some a).card :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype])
  exact (Equiv.sumCongr e1 e2).trans finSumFinEquiv

/-- Raw matrix (with `Fin r` rows and `Fin (bangRawColCount M i a)` columns)
after Steps 1–4 of the bang operation. -/
noncomputable def bangRawMatrix {q r n m : ℕ} (M : StarMatrix q r n)
    (hM : IsEquidimPartitionMatrix M m) (i : Fin n) (a : Fin q) :
    StarMatrix q r (bangRawColCount M i a) :=
  fun u v ↦
    bangRawEntry M i a (bangRowEquiv M hM i a u) ((bangRawColEquiv M i a).symm v)

private lemma bangRawEntry_mem_subcube_iff {q r n : ℕ} (M : StarMatrix q r n)
    (i : Fin n) (a : Fin q) (row : BangRowData M i a) (w : bangRawColType M i a → Fin q) :
    (∀ k c, bangRawEntry M i a row k = some c → w k = c) ↔
      ((fun j ↦ if hj : j = i then a else w (Sum.inl ⟨j, hj⟩)) ∈
          subcubeFinset (M row.1.1)) ∧
        ∀ (r₀ : bangNewColType M i a) (b : Fin q),
          row.1 = (r₀.1, some b) → w (Sum.inr r₀) = b := by
  let v : Fin n → Fin q := fun j ↦ if hj : j = i then a else w (Sum.inl ⟨j, hj⟩)
  change (∀ k c, bangRawEntry M i a row k = some c → w k = c) ↔
    v ∈ subcubeFinset (M row.1.1) ∧
      ∀ (r₀ : bangNewColType M i a) (b : Fin q), row.1 = (r₀.1, some b) → w (Sum.inr r₀) = b
  rw [mem_subcubeFinset_iff]
  rcases row with ⟨⟨r', c⟩, hrow⟩
  constructor
  · intro hw
    refine ⟨fun j d hjd ↦ ?_, fun r₀ b hrb ↦ ?_⟩
    · by_cases hj : j = i
      · subst hj
        simp only [v, ↓reduceDIte]
        rcases hrow with ⟨hnone, _⟩ | ⟨ha, _⟩
        · rw [hnone] at hjd; simp at hjd
        · rw [ha] at hjd; exact Option.some.inj hjd
      · simp only [v, hj, ↓reduceDIte]
        exact hw (Sum.inl ⟨j, hj⟩) d hjd
    · have hrr : r' = r₀.1 := congrArg Prod.fst hrb
      have hcb : c = some b := congrArg Prod.snd hrb
      have h1 : bangRawEntry M i a ⟨(r', c), hrow⟩ (Sum.inr r₀) = some b := by
        rw [bangRawEntry_inr]
        simp [hrr, hcb]
      exact hw (Sum.inr r₀) b h1
  · rintro ⟨hv, hbr⟩ k d hkd
    rcases k with ⟨j, hj⟩ | r₀
    · rw [bangRawEntry_inl] at hkd
      have hvj := hv j d hkd
      simpa [v, hj] using hvj
    · rw [bangRawEntry_inr] at hkd
      dsimp only at hkd
      by_cases hrr : r' = r₀.1
      · simp only [hrr, ↓reduceIte] at hkd
        rcases hrow with ⟨hnone, _⟩ | ⟨_, hcs⟩
        · rw [hrr, r₀.2] at hnone; simp at hnone
        · obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.mp hcs
          have hdb : b = d := Option.some.inj hkd
          subst hdb
          exact hbr r₀ b (Prod.ext hrr rfl)
      · simp only [hrr, ↓reduceIte] at hkd
        simp at hkd

private lemma bangRawMatrix_isPartitionMatrix {q r n m : ℕ}
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M m) (i : Fin n) (a : Fin q) :
    IsPartitionMatrix (bangRawMatrix M hM i a) := by
  classical
  let eC := bangRawColEquiv M i a
  let eR := bangRowEquiv M hM i a
  intro w'
  let w : bangRawColType M i a → Fin q := fun k ↦ w' (eC k)
  let v : Fin n → Fin q := fun j ↦ if hj : j = i then a else w (Sum.inl ⟨j, hj⟩)
  obtain ⟨r', hvr', huniq_v⟩ := hM.1 v
  have hrow : ∃ row : BangRowData M i a,
      (∀ k d, bangRawEntry M i a row k = some d → w k = d) ∧
      row.1.1 = r' := by
    cases hri : M r' i with
    | none =>
      refine ⟨⟨(r', none), Or.inl ⟨hri, rfl⟩⟩, ?_, rfl⟩
      rw [bangRawEntry_mem_subcube_iff]
      exact ⟨hvr', fun _ _ hrb ↦ by simp at hrb⟩
    | some a' =>
      have ha' : a' = a := by
        have := eq_of_mem_subcubeFinset_of_eq_some hvr' hri
        simpa [v] using this.symm
      have hria : M r' i = some a := ha' ▸ hri
      let r₀ : bangNewColType M i a := ⟨r', hria⟩
      let b : Fin q := w (Sum.inr r₀)
      refine ⟨⟨(r', some b), Or.inr ⟨hria, rfl⟩⟩, ?_, rfl⟩
      rw [bangRawEntry_mem_subcube_iff]
      refine ⟨hvr', fun r₁ b₁ hrb ↦ ?_⟩
      have h1 : r₁.1 = r' := (congrArg Prod.fst hrb).symm
      have hr₁ : r₁ = r₀ := Subtype.ext h1
      have hb₁ : b = b₁ := Option.some.inj (congrArg Prod.snd hrb)
      subst hr₁; subst hb₁; rfl
  rcases hrow with ⟨row, hwrow, hrr'⟩
  refine ⟨eR.symm row, ?_, fun u' hu' ↦ ?_⟩
  · change w' ∈ subcubeFinset (bangRawMatrix M hM i a (eR.symm row))
    rw [mem_subcubeFinset_iff]
    intro col d hcd
    have h1 : bangRawEntry M i a row (eC.symm col) = some d := by
      simpa [bangRawMatrix, eR, eC] using hcd
    have h2 := hwrow (eC.symm col) d h1
    simpa [w, eC.apply_symm_apply] using h2
  · change w' ∈ subcubeFinset (bangRawMatrix M hM i a u') at hu'
    rw [mem_subcubeFinset_iff] at hu'
    have hw' : ∀ k d, bangRawEntry M i a (eR u') k = some d → w k = d := fun k d hkd ↦
      hu' (eC k) d (by simpa [bangRawMatrix, eC, eR] using hkd)
    rw [bangRawEntry_mem_subcube_iff] at hw'
    have hur : (eR u').1.1 = r' := huniq_v _ hw'.1
    apply eR.injective
    rw [eR.apply_symm_apply]
    apply Subtype.ext
    rcases row with ⟨⟨row1, row2⟩, hrowP⟩
    rcases heR : eR u' with ⟨⟨u1, u2⟩, huP⟩
    rw [heR] at hur hw'
    dsimp only at hur hrr'
    have hu1_eq : u1 = row1 := hur.trans hrr'.symm
    subst hu1_eq
    change (u1, u2) = (u1, row2)
    rcases hrowP with ⟨hnone, hrow2⟩ | ⟨ha, hcs⟩
    · rcases huP with ⟨_, hu2⟩ | ⟨ha', _⟩
      · exact Prod.ext rfl (hu2.trans hrow2.symm)
      · rw [hnone] at ha'; simp at ha'
    · rcases huP with ⟨hnone, _⟩ | ⟨_, hcs'⟩
      · rw [ha] at hnone; simp at hnone
      · obtain ⟨b₁, hb₁eq⟩ := Option.isSome_iff_exists.mp hcs
        obtain ⟨b₂, hb₂eq⟩ := Option.isSome_iff_exists.mp hcs'
        have hb₁ : w (Sum.inr ⟨u1, ha⟩) = b₁ :=
          ((bangRawEntry_mem_subcube_iff M i a ⟨(u1, row2), Or.inr ⟨ha, hcs⟩⟩ w).mp
            hwrow).2 ⟨u1, ha⟩ b₁ (Prod.ext rfl hb₁eq)
        have hb₂ : w (Sum.inr ⟨u1, ha⟩) = b₂ := hw'.2 ⟨u1, ha⟩ b₂ (Prod.ext rfl hb₂eq)
        exact Prod.ext rfl (hb₂eq.trans ((hb₂.symm.trans hb₁) ▸ hb₁eq.symm))

private lemma bangRawMatrix_fixedCount {q r n m : ℕ}
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M m) (i : Fin n) (a : Fin q)
    (u : Fin r) : fixedCount (bangRawMatrix M hM i a u) = m := by
  classical
  let eC := bangRawColEquiv M i a
  let eR := bangRowEquiv M hM i a
  set row := eR u
  have hfix_raw : (Finset.univ.filter fun k : bangRawColType M i a ↦
      (bangRawEntry M i a row k).isSome).card = m := by
    rcases row with ⟨⟨r', c⟩, hrow⟩
    rcases hrow with ⟨hnone, hcn⟩ | ⟨ha, hcs⟩
    · have hset : Finset.univ.filter (fun k : bangRawColType M i a ↦
          (bangRawEntry M i a ⟨(r', c), Or.inl ⟨hnone, hcn⟩⟩ k).isSome) =
          (Finset.univ.filter fun j : { j : Fin n // j ≠ i } ↦
            (M r' j.1).isSome).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext k
        rcases k with ⟨j, hj⟩ | ⟨r₀, hr₀⟩
        · simp
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, bangRawEntry_inr,
            Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
            iff_false]
          intro h
          have hcn' : c = none := hcn
          rw [hcn'] at h
          split_ifs at h <;> simp at h
      rw [hset, Finset.card_map]
      have hMset : Finset.univ.filter (fun j : Fin n ↦ (M r' j).isSome) =
          (Finset.univ.filter fun j : { j : Fin n // j ≠ i } ↦ (M r' j.1).isSome).map
            ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk, Subtype.exists]
        exact ⟨fun hj ↦ ⟨j, by rintro rfl; simp [hnone] at hj, hj, rfl⟩,
          fun ⟨_, _, hj', rfl⟩ ↦ hj'⟩
      have hm := hM.2 r'
      rw [fixedCount_def, hMset, Finset.card_map] at hm
      exact hm
    · obtain ⟨b, hcb⟩ := Option.isSome_iff_exists.mp hcs
      have hset : Finset.univ.filter (fun k : bangRawColType M i a ↦
          (bangRawEntry M i a ⟨(r', c), Or.inr ⟨ha, hcs⟩⟩ k).isSome) =
          insert (Sum.inr ⟨r', ha⟩)
            ((Finset.univ.filter fun j : { j : Fin n // j ≠ i } ↦
              (M r' j.1).isSome).map ⟨Sum.inl, Sum.inl_injective⟩) := by
        ext k
        rcases k with ⟨j, hj⟩ | ⟨r₀, hr₀⟩
        · simp
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, bangRawEntry_inr,
            Finset.mem_insert, Sum.inr.injEq, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · intro h; split_ifs at h with heq
            · exact Or.inl (Subtype.ext heq.symm)
            · simp at h
          · rintro (h | ⟨⟨_, _⟩, _, hc⟩)
            · have heq : r' = r₀ := (congrArg Subtype.val h).symm
              simp [heq, hcs]
            · simp at hc
      have hnot : (Sum.inr ⟨r', ha⟩ : bangRawColType M i a) ∉
          (Finset.univ.filter fun j : { j : Fin n // j ≠ i } ↦
            (M r' j.1).isSome).map ⟨Sum.inl, Sum.inl_injective⟩ := by simp
      rw [hset, Finset.card_insert_of_notMem hnot, Finset.card_map]
      have hMset : Finset.univ.filter (fun j : Fin n ↦ (M r' j).isSome) =
          insert i ((Finset.univ.filter fun j : { j : Fin n // j ≠ i } ↦
            (M r' j.1).isSome).map ⟨Subtype.val, Subtype.val_injective⟩) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
        exact ⟨fun hj ↦ if hji : j = i then Or.inl hji else Or.inr ⟨j, hji, hj, rfl⟩,
          fun h ↦ h.elim (fun hji ↦ by rw [hji]; simp [ha]) fun ⟨_, _, hj', rfl⟩ ↦ hj'⟩
      have hnoti : i ∉ (Finset.univ.filter fun j : { j : Fin n // j ≠ i } ↦
          (M r' j.1).isSome).map ⟨Subtype.val, Subtype.val_injective⟩ := by simp
      have hm := hM.2 r'
      rw [fixedCount_def, hMset, Finset.card_insert_of_notMem hnoti, Finset.card_map] at hm
      omega
  rw [fixedCount_def]
  calc
    (Finset.univ.filter fun v ↦ (bangRawMatrix M hM i a u v).isSome).card
        = (Finset.univ.filter fun k : bangRawColType M i a ↦
            (bangRawEntry M i a row k).isSome).card := by
          refine Finset.card_bij (fun v _ ↦ eC.symm v)
            (fun v hv ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv)
            (fun _ _ _ _ h ↦ eC.symm.injective h)
            (fun k hk ↦ ⟨eC k, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
              refine ⟨?_, eC.symm_apply_apply k⟩
              change (bangRawEntry M i a row (eC.symm (eC k))).isSome
              rwa [eC.symm_apply_apply]⟩)
    _ = m := hfix_raw

/-- Every row of `bangRawMatrix` fixes exactly `m` coordinates, and `bangRawMatrix` is an
equidimension codimension-`m` partition matrix. -/
theorem bangRawMatrix_isEquidimPartitionMatrix {q r n m : ℕ}
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M m) (i : Fin n) (a : Fin q) :
    IsEquidimPartitionMatrix (bangRawMatrix M hM i a) m :=
  ⟨bangRawMatrix_isPartitionMatrix hM i a, bangRawMatrix_fixedCount hM i a⟩

/-- The finset of raw columns in `Fin (bangRawColCount M i a)` that are not all-`*`
(Step 5 of the bang operation). -/
noncomputable def bangKeepFinset {q r n m : ℕ} (M : StarMatrix q r n)
    (hM : IsEquidimPartitionMatrix M m) (i : Fin n) (a : Fin q) :
    Finset (Fin (bangRawColCount M i a)) := by
  classical
  exact Finset.univ.filter fun col ↦ ∃ u : Fin r, (bangRawMatrix M hM i a u col).isSome

/-- Number of surviving columns of `bangMatrix M hM i a` after deleting all-`*` columns. -/
noncomputable def bangKeepCard {q r n m : ℕ} (M : StarMatrix q r n)
    (hM : IsEquidimPartitionMatrix M m) (i : Fin n) (a : Fin q) : ℕ :=
  (bangKeepFinset M hM i a).card

/-- Order isomorphism reindexing the surviving columns `bangKeepFinset M hM i a` as
`Fin (bangKeepCard M hM i a)`. -/
noncomputable def bangKeepEquiv {q r n m : ℕ} (M : StarMatrix q r n)
    (hM : IsEquidimPartitionMatrix M m) (i : Fin n) (a : Fin q) :
    Fin (bangKeepCard M hM i a) ≃ bangKeepFinset M hM i a :=
  ((bangKeepFinset M hM i a).orderIsoOfFin rfl).toEquiv

/-- Given an equidimension codimension-`m` partition matrix `M : StarMatrix q r n`, column
`i : Fin n`, and symbol `a : Fin q`, `bangMatrix M hM i a` is the resulting
`r × bangKeepCard M hM i a` star matrix produced by the 5-step bang operation after deleting
all-`*` columns. -/
noncomputable def bangMatrix {q r n m : ℕ} (M : StarMatrix q r n)
    (hM : IsEquidimPartitionMatrix M m) (i : Fin n) (a : Fin q) :
    StarMatrix q r (bangKeepCard M hM i a) :=
  fun u v ↦ bangRawMatrix M hM i a u (bangKeepEquiv M hM i a v).1

/-- `bangMatrix M hM i a` is an equidimension codimension-`m` partition matrix. -/
theorem bangMatrix_isEquidimPartitionMatrix {q r n m : ℕ} (hq : 1 ≤ q)
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M m) (i : Fin n) (a : Fin q) :
    IsEquidimPartitionMatrix (bangMatrix M hM i a) m := by
  classical
  have hraw := bangRawMatrix_isEquidimPartitionMatrix hM i a
  let eK := bangKeepEquiv M hM i a
  let incl : Fin (bangKeepCard M hM i a) ↪ Fin (bangRawColCount M i a) :=
    ⟨fun v ↦ (eK v).1, fun v₁ v₂ h ↦ eK.injective (Subtype.ext h)⟩
  have hincl_eq : ∀ u v, bangMatrix M hM i a u v = bangRawMatrix M hM i a u (incl v) :=
    fun _ _ ↦ rfl
  have hnon_keep : ∀ u col, col ∉ Set.range incl → bangRawMatrix M hM i a u col = none := by
    intro u col hnot
    by_contra hsome
    have hs : (bangRawMatrix M hM i a u col).isSome := Option.isSome_iff_ne_none.mpr hsome
    have hmem : col ∈ bangKeepFinset M hM i a := by
      simp only [bangKeepFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u, hs⟩
    exact hnot ⟨eK.symm ⟨col, hmem⟩, congrArg Subtype.val (eK.apply_symm_apply ⟨col, hmem⟩)⟩
  constructor
  · intro w
    let w' : Fin (bangRawColCount M i a) → Fin q := fun col ↦
      if h : col ∈ Set.range incl then w (Classical.choose h) else ⟨0, hq⟩
    have hw'_apply : ∀ v, w' (incl v) = w v := fun v ↦ by
      have hv : incl v ∈ Set.range incl := ⟨v, rfl⟩
      dsimp only [w']
      simp only [hv, ↓reduceDIte]
      exact congrArg w (incl.injective (Classical.choose_spec hv))
    obtain ⟨u, hu, huniq⟩ := hraw.1 w'
    refine ⟨u, ?_, fun u' hu' ↦ ?_⟩
    · change w ∈ subcubeFinset (bangMatrix M hM i a u)
      rw [mem_subcubeFinset_iff]
      intro v d hvd
      rw [hincl_eq] at hvd
      rw [← hw'_apply v]
      exact eq_of_mem_subcubeFinset_of_eq_some hu hvd
    · change w ∈ subcubeFinset (bangMatrix M hM i a u') at hu'
      apply huniq
      rw [mem_subcubeFinset_iff]
      intro col d hcd
      by_cases hcol : col ∈ Set.range incl
      · rcases hcol with ⟨v, rfl⟩
        rw [hw'_apply v]
        exact eq_of_mem_subcubeFinset_of_eq_some hu' (by rw [hincl_eq]; exact hcd)
      · rw [hnon_keep u' col hcol] at hcd
        simp at hcd
  · intro u
    rw [fixedCount_def]
    have hcard : (Finset.univ.filter fun v ↦ (bangMatrix M hM i a u v).isSome).card =
        (Finset.univ.filter fun col ↦ (bangRawMatrix M hM i a u col).isSome).card := by
      refine Finset.card_bij (fun v _ ↦ incl v) ?_ (fun _ _ _ _ h ↦ incl.injective h) ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rwa [← hincl_eq]
      · intro col hcol
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcol
        have hmem : col ∈ Set.range incl := by
          by_contra hnot
          rw [hnon_keep u col hnot] at hcol
          simp at hcol
        rcases hmem with ⟨v, rfl⟩
        refine ⟨v, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rwa [hincl_eq]
    rw [hcard, ← fixedCount_def, hraw.2 u]

/-- The bang matrix `bangMatrix M hM i a` is Agievich-primitive (by Step 5). -/
theorem bangMatrix_isAPrimitiveMatrix {q r n m : ℕ} {M : StarMatrix q r n}
    (hM : IsEquidimPartitionMatrix M m) (i : Fin n) (a : Fin q) :
    IsAPrimitiveMatrix (bangMatrix M hM i a) := by
  classical
  intro v
  have hv := (bangKeepEquiv M hM i a v).2
  simp only [bangKeepFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  rcases hv with ⟨u, hu⟩
  exact ⟨u, mem_colSupp_iff.mpr hu⟩

/-- Every fresh stripe column `Sum.inr r₀` added in Step 4 survives Step 5. -/
lemma bangKeepColType_mem_inr {q r n : ℕ} (hq : 1 ≤ q) {M : StarMatrix q r n}
    (i : Fin n) (a : Fin q) (r₀ : bangNewColType M i a) :
    ∃ row : BangRowData M i a, (bangRawEntry M i a row (Sum.inr r₀)).isSome := by
  refine ⟨⟨(r₀.1, some ⟨0, hq⟩), Or.inr ⟨r₀.2, rfl⟩⟩, ?_⟩
  rw [bangRawEntry_inr]
  simp

/-- An original column `j ≠ i` not inserted into `i` survives Step 5 unconditionally. -/
lemma bangKeepColType_mem_inl_of_not_inserted {q r n : ℕ}
    {M : StarMatrix q r n} (i : Fin n) (a : Fin q) {j : Fin n} (hji : j ≠ i)
    (hnot : ¬ IsInsertedInto M j i) :
    ∃ row : BangRowData M i a, (bangRawEntry M i a row (Sum.inl ⟨j, hji⟩)).isSome := by
  rw [isInsertedInto_iff, Finset.not_subset] at hnot
  rcases hnot with ⟨r', hr'j, hr'i⟩
  rw [mem_colSupp_iff] at hr'j hr'i
  have hi_none : M r' i = none := Option.not_isSome_iff_eq_none.mp hr'i
  exact ⟨⟨(r', none), Or.inl ⟨hi_none, rfl⟩⟩, hr'j⟩

/-- Exact formula for the number of columns of `bangMatrix M hM i a`. -/
lemma bangMatrix_colCount_formula {q r n m : ℕ} (hq : 1 ≤ q)
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M m) (i : Fin n) (a : Fin q) :
    bangKeepCard M hM i a =
      (Finset.univ.filter fun j : { j : Fin n // j ≠ i } ↦
        ∃ r' : Fin r, (M r' j.1).isSome ∧ (M r' i = none ∨ M r' i = some a)).card +
      colSize M i / q := by
  classical
  let sInl := Finset.univ.filter fun j : { j : Fin n // j ≠ i } ↦
    ∃ r' : Fin r, (M r' j.1).isSome ∧ (M r' i = none ∨ M r' i = some a)
  let eC := bangRawColEquiv M i a
  let eR := bangRowEquiv M hM i a
  have hcard : bangKeepCard M hM i a =
      (Finset.univ.filter fun k : bangRawColType M i a ↦
        ∃ row : BangRowData M i a, (bangRawEntry M i a row k).isSome).card := by
    rw [bangKeepCard]
    refine Finset.card_bij (fun col _ ↦ eC.symm col) ?_ (fun _ _ _ _ h ↦ eC.symm.injective h) ?_
    · intro col hcol
      simp only [bangKeepFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hcol ⊢
      rcases hcol with ⟨u, hu⟩
      exact ⟨eR u, hu⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rcases hk with ⟨row, hrow⟩
      refine ⟨eC k, ?_, eC.symm_apply_apply k⟩
      rw [bangKeepFinset, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ⟨eR.symm row, ?_⟩⟩
      change (bangRawEntry M i a (eR (eR.symm row)) (eC.symm (eC k))).isSome
      simpa [eR.apply_symm_apply, eC.symm_apply_apply] using hrow
  let e : { k : bangRawColType M i a //
      ∃ row : BangRowData M i a, (bangRawEntry M i a row k).isSome } ≃
      sInl ⊕ bangNewColType M i a :=
    { toFun := fun ⟨k, hk⟩ ↦
        match k with
        | Sum.inl j => Sum.inl ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rcases hk with ⟨⟨⟨r', c⟩, hrow⟩, hsome⟩
            refine ⟨r', hsome, ?_⟩
            rcases hrow with h1 | h2
            · exact Or.inl h1.1
            · exact Or.inr h2.1⟩⟩
        | Sum.inr r₀ => Sum.inr r₀
      invFun := fun
        | Sum.inl ⟨j, hj⟩ => ⟨Sum.inl j, by
            rcases (Finset.mem_filter.mp hj).2 with ⟨r', hr'j, hr'i | hr'i⟩
            · exact ⟨⟨(r', none), Or.inl ⟨hr'i, rfl⟩⟩, hr'j⟩
            · exact ⟨⟨(r', some ⟨0, hq⟩), Or.inr ⟨hr'i, rfl⟩⟩, hr'j⟩⟩
        | Sum.inr r₀ => ⟨Sum.inr r₀, bangKeepColType_mem_inr hq i a r₀⟩
      left_inv := fun ⟨k, hk⟩ ↦ by rcases k with j | r₀ <;> rfl
      right_inv := fun
        | Sum.inl ⟨j, hj⟩ => rfl
        | Sum.inr r₀ => rfl }
  rw [hcard, ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sum, Fintype.card_coe,
    Fintype.card_subtype, card_bangNewColType hq hM i a]

end BangOperation

end Papers.arxiv_2411_04479
