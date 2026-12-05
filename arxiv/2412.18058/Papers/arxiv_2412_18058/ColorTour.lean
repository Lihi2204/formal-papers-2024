module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martha Du Preez, William Q. Erickson,
   Jonathan Feigert, Markus Hunziker, Jonathan Meddaugh, Mitchell Minyard, Mark R. Sepanski,
   Kyle Rosengartner, "Robinson-Schensted shapes arising from cycle decompositions",
   arXiv:2412.18058 (v1), https://arxiv.org/abs/2412.18058. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.List
public import Papers.arxiv_2412_18058.Defs

/-!
# Canonical Arrow Tour on a Cell Subset of a Young Diagram

Formalizes the canonical top-bottom-top-bottom spiral and slashed-column arrow tour on any
subset `S : Finset ↥μ.cells` of a Young diagram `μ` (`arXiv:2412.18058v1`, Construction 3.4, Step 2,
and the Section 4 monochromatic tour construction), under standard Lean axioms inside
`namespace Papers.arxiv_2412_18058`.

## Main declarations

- `Papers.arxiv_2412_18058.spiralPredIndex`, `Papers.arxiv_2412_18058.colSpiral`: spiral
  predecessor index and column spiral ordering.
- `Papers.arxiv_2412_18058.colorColCells`, `Papers.arxiv_2412_18058.IsSlashedCol`,
  `Papers.arxiv_2412_18058.colorUnslashedCells`, `Papers.arxiv_2412_18058.colorSlashedCells`:
  column cell slices and slashed/unslashed classification on `S`.
- `Papers.arxiv_2412_18058.colorTour`, `Papers.arxiv_2412_18058.colorCellCycle`: canonical arrow
  tour and cyclic permutation on `↥μ.cells` supported on `S`, together with predecessor lemmas
  (`colorCellCycle_inv_unslashed_pos`, `colorCellCycle_inv_top_of_prev`,
  `colorCellCycle_inv_top_first`, `colorCellCycle_inv_slashed`,
  `snd_lt_colorCellCycle_inv_slashed`).

## Source correspondence

Formalizes the arrow-tour construction and predecessor structure of `arXiv:2412.18058v1`
(`main.tex:603-642`, Construction 3.4, Step 2, and Section 4.1).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2412_18058
open TauCeti

/-! ### Canonical arrow tour and cyclic cell permutation on a cell subset -/

private def spiralIndexEquiv (m : ℕ) : Fin m ≃ Fin m where
  toFun := fun ⟨k, _⟩ ↦ ⟨if k % 2 = 0 then k / 2 else m - 1 - k / 2, by split_ifs <;> omega⟩
  invFun := fun ⟨i, _⟩ ↦
    ⟨if i < (m + 1) / 2 then 2 * i else 2 * (m - 1 - i) + 1, by split_ifs <;> omega⟩
  left_inv := fun ⟨_, _⟩ ↦ by apply Fin.ext; dsimp only; split_ifs <;> omega
  right_inv := fun ⟨_, _⟩ ↦ by apply Fin.ext; dsimp only; split_ifs <;> omega

/-- Source index inside an unslashed column list of length `m` feeding into position `i > 0`. -/
def spiralPredIndex (m i : ℕ) : ℕ := if i < (m + 1) / 2 then m - i else m - 1 - i

/-- Defining equation for `spiralPredIndex`. -/
@[simp, grind =] theorem spiralPredIndex_apply (m i : ℕ) :
    spiralPredIndex m i = if i < (m + 1) / 2 then m - i else m - 1 - i := by rfl

/-- Bounds on `spiralPredIndex m i` for `0 < i < m`. -/
theorem spiralPredIndex_lt {m i : ℕ} (hi0 : 0 < i) (hi : i < m) : spiralPredIndex m i < m := by
  simp only [spiralPredIndex]; split_ifs <;> omega

/-- `spiralPredIndex m` strictly reverses order on `{0, ..., m - 1}`. -/
theorem spiralPredIndex_anti {m i₁ i₂ : ℕ} (h₁₂ : i₁ < i₂) (hi₂ : i₂ < m) :
    spiralPredIndex m i₂ < spiralPredIndex m i₁ := by
  simp only [spiralPredIndex]; split_ifs <;> omega

/-- Top-bottom-top-bottom spiral reordering of an unslashed column list `U`. -/
def colSpiral {α : Type*} (U : List α) : List α :=
  List.ofFn fun k : Fin U.length ↦
    U[if k.val % 2 = 0 then k.val / 2 else U.length - 1 - k.val / 2]'(
      by have := k.isLt; split_ifs <;> omega)

/-- Defining equation for `colSpiral`. -/
theorem colSpiral_def {α : Type*} (U : List α) : colSpiral U = List.ofFn fun k : Fin U.length ↦
    U[if k.val % 2 = 0 then k.val / 2 else U.length - 1 - k.val / 2]'(
      by have := k.isLt; split_ifs <;> omega) := by rfl

/-- `colSpiral` preserves list length. -/
@[simp, grind =] theorem length_colSpiral {α : Type*} (U : List α) :
    (colSpiral U).length = U.length := by simp [colSpiral]

/-- `colSpiral [] = []`. -/
@[simp, grind =] theorem colSpiral_nil {α : Type*} : colSpiral ([] : List α) = [] := by
  simp [colSpiral]

private theorem getElem_colSpiral_eq {α : Type*} (U : List α) (k : Fin U.length) :
    (colSpiral U)[k.val]'(by simp) = U.get (spiralIndexEquiv U.length k) := by
  rcases k with ⟨k, hk⟩
  simp only [colSpiral, List.getElem_ofFn, List.get_eq_getElem, spiralIndexEquiv, Equiv.coe_fn_mk]

/-- `colSpiral U` has the same elements as `U`. -/
@[simp, grind =] theorem mem_colSpiral {α : Type*} {U : List α} {x : α} :
    x ∈ colSpiral U ↔ x ∈ U := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    rw [getElem_colSpiral_eq U ⟨k, by simpa using hk⟩]; exact List.get_mem _ _
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    let k := (spiralIndexEquiv U.length).symm ⟨i, hi⟩
    have heq : (colSpiral U)[k.val]'(by simp) = U[i] := by
      rw [getElem_colSpiral_eq U k, (spiralIndexEquiv _).apply_symm_apply, List.get_eq_getElem]
    exact heq ▸ List.getElem_mem (by simp)

/-- `colSpiral` preserves `List.Nodup`. -/
theorem nodup_colSpiral {α : Type*} {U : List α} (hU : U.Nodup) : (colSpiral U).Nodup := by
  rw [List.nodup_iff_injective_get] at hU ⊢
  intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ heq; simp only [List.get_eq_getElem] at heq
  rw [getElem_colSpiral_eq U ⟨k₁, by simpa using hk₁⟩,
    getElem_colSpiral_eq U ⟨k₂, by simpa using hk₂⟩] at heq
  have h := (spiralIndexEquiv U.length).injective (hU heq)
  exact Fin.ext (Fin.mk.inj_iff.mp h)

private theorem head_colSpiral {α : Type*} {U : List α} (hU : U ≠ []) (hne : colSpiral U ≠ []) :
    (colSpiral U).head hne = U[0]'(List.length_pos_iff.mpr hU) := by
  rw [List.head_eq_getElem_zero, getElem_colSpiral_eq U ⟨0, List.length_pos_iff.mpr hU⟩]
  exact congrArg U.get (Fin.ext (by simp [spiralIndexEquiv]))

private theorem getLast_colSpiral {α : Type*} {U : List α} (hU : U ≠ []) (hne : colSpiral U ≠ []) :
    (colSpiral U).getLast hne =
      U[U.length / 2]'(Nat.div_lt_self (List.length_pos_iff.mpr hU) (by decide)) := by
  have hm : 0 < U.length := List.length_pos_iff.mpr hU
  rw [List.getLast_eq_getElem]; simp only [length_colSpiral]
  rw [getElem_colSpiral_eq U ⟨U.length - 1, by omega⟩]
  exact congrArg U.get (Fin.ext (by
    simp only [spiralIndexEquiv, Equiv.coe_fn_mk]; split_ifs <;> omega))

/-- Cells of `S` in column `j`, sorted top-to-bottom by increasing row coordinate. -/
def colorColCells (μ : YoungDiagram) (S : Finset ↥μ.cells) (j : ℕ) : List ↥μ.cells :=
  ((List.finRange (μ.colLen j)).map fun r ↦
    (⟨(r.val, j), YoungDiagram.mem_iff_lt_colLen.mpr r.isLt⟩ : ↥μ.cells)).filter (· ∈ S)

/-- Defining equation for `colorColCells`. -/
theorem colorColCells_def (μ : YoungDiagram) (S : Finset ↥μ.cells) (j : ℕ) :
    colorColCells μ S j = ((List.finRange (μ.colLen j)).map fun r ↦
      (⟨(r.val, j), YoungDiagram.mem_iff_lt_colLen.mpr r.isLt⟩ : ↥μ.cells)).filter (· ∈ S) := by
  rfl

/-- Membership in `colorColCells μ S j`. -/
@[simp, grind =] theorem mem_colorColCells {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    {c : ↥μ.cells} : c ∈ colorColCells μ S j ↔ c ∈ S ∧ c.1.2 = j := by
  simp only [colorColCells, List.mem_filter, decide_eq_true_eq, List.mem_map, List.mem_finRange,
    true_and]
  exact ⟨fun ⟨⟨r, hr⟩, hS⟩ ↦ ⟨hS, by rw [← hr]⟩, fun ⟨hS, hj⟩ ↦ ⟨⟨⟨c.1.1,
    YoungDiagram.mem_iff_lt_colLen.mp (hj ▸ show (c.1.1, c.1.2) ∈ μ from c.2)⟩,
    Subtype.ext (Prod.ext rfl hj.symm)⟩, hS⟩⟩

/-- `colorColCells μ S j` is duplicate-free. -/
theorem nodup_colorColCells (μ : YoungDiagram) (S : Finset ↥μ.cells) (j : ℕ) :
    (colorColCells μ S j).Nodup :=
  List.Nodup.filter _ ((List.nodup_finRange _).map fun _ _ h ↦
    Fin.ext (congrArg (fun c : ↥μ.cells ↦ c.1.1) h))

/-- Row coordinates in `colorColCells μ S j` strictly increase from top to bottom. -/
theorem pairwise_fst_lt_colorColCells (μ : YoungDiagram) (S : Finset ↥μ.cells) (j : ℕ) :
    (colorColCells μ S j).Pairwise (fun c₁ c₂ ↦ c₁.1.1 < c₂.1.1) :=
  List.Pairwise.filter _ (List.pairwise_map.mpr
    ((List.pairwise_lt_finRange (μ.colLen j)).imp fun h ↦ Fin.lt_def.mp h))

/-- Beyond `μ.rowLen 0`, `colorColCells μ S j` is empty. -/
theorem colorColCells_eq_nil_of_le {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hj : μ.rowLen 0 ≤ j) : colorColCells μ S j = [] := by
  have hcol : μ.colLen j = 0 := Nat.eq_zero_of_not_pos fun hpos ↦
    not_lt_of_ge hj (YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hpos))
  simp [colorColCells, hcol]

/-- Column `j` of `S` is slashed when `S` has `≥ 2` cells in column `j` and `≥ 1` cell to its
right. -/
def IsSlashedCol (μ : YoungDiagram) (S : Finset ↥μ.cells) (j : ℕ) : Prop :=
  2 ≤ (colorColCells μ S j).length ∧ ∃ j' > j, colorColCells μ S j' ≠ []

/-- Unfolding equivalence for `IsSlashedCol`. -/
theorem isSlashedCol_iff {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ} :
    IsSlashedCol μ S j ↔
      2 ≤ (colorColCells μ S j).length ∧ ∃ j' > j, colorColCells μ S j' ≠ [] := by rfl

/-- Decidability of `IsSlashedCol μ S j`. -/
instance instDecidableIsSlashedCol (μ : YoungDiagram) (S : Finset ↥μ.cells) (j : ℕ) :
    Decidable (IsSlashedCol μ S j) :=
  decidable_of_iff (2 ≤ (colorColCells μ S j).length ∧
      ∃ j' ∈ List.range (μ.rowLen 0), j < j' ∧ colorColCells μ S j' ≠ []) <| by
    rw [isSlashedCol_iff]
    exact ⟨fun ⟨h2, j', _, hj', hne⟩ ↦ ⟨h2, j', hj', hne⟩,
      fun ⟨h2, j', hj', hne⟩ ↦ ⟨h2, j', List.mem_range.mpr
        (by by_contra hge; exact hne (colorColCells_eq_nil_of_le (not_lt.mp hge))), hj', hne⟩⟩

/-- If `IsSlashedCol μ S j`, then `colorColCells μ S j ≠ []`. -/
theorem colorColCells_ne_nil_of_slashed {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hsl : IsSlashedCol μ S j) : colorColCells μ S j ≠ [] := by
  obtain ⟨h2, -⟩ := isSlashedCol_iff.mp hsl; intro h; simp [h] at h2

/-- Unslashed cells of `S` in column `j` (top-to-bottom). -/
def colorUnslashedCells (μ : YoungDiagram) (S : Finset ↥μ.cells) (j : ℕ) : List ↥μ.cells :=
  if IsSlashedCol μ S j then (colorColCells μ S j).dropLast else colorColCells μ S j

/-- Defining equation for `colorUnslashedCells`. -/
theorem colorUnslashedCells_def (μ : YoungDiagram) (S : Finset ↥μ.cells) (j : ℕ) :
    colorUnslashedCells μ S j =
      if IsSlashedCol μ S j then (colorColCells μ S j).dropLast else colorColCells μ S j := by rfl

/-- `colorUnslashedCells μ S j = []` iff `colorColCells μ S j = []`. -/
@[simp, grind =] theorem colorUnslashedCells_eq_nil_iff {μ : YoungDiagram} {S : Finset ↥μ.cells}
    {j : ℕ} : colorUnslashedCells μ S j = [] ↔ colorColCells μ S j = [] := by
  rw [colorUnslashedCells_def]; split_ifs with hsl
  · obtain ⟨h2, -⟩ := isSlashedCol_iff.mp hsl
    exact ⟨fun h ↦ by have hlen := congrArg List.length h; simp at hlen; omega,
      fun h ↦ absurd h (colorColCells_ne_nil_of_slashed hsl)⟩
  · rfl

/-- Slashed bottom cells of `S` ordered from left to right. -/
def colorSlashedCells (μ : YoungDiagram) (S : Finset ↥μ.cells) : List ↥μ.cells :=
  (List.range (μ.rowLen 0)).filterMap fun j ↦
    if IsSlashedCol μ S j then (colorColCells μ S j).getLast? else none

/-- Defining equation for `colorSlashedCells`. -/
theorem colorSlashedCells_def (μ : YoungDiagram) (S : Finset ↥μ.cells) :
    colorSlashedCells μ S = (List.range (μ.rowLen 0)).filterMap fun j ↦
      if IsSlashedCol μ S j then (colorColCells μ S j).getLast? else none := by rfl

/-- The canonical arrow tour on `S : Finset ↥μ.cells` (Construction 3.4, Step 2). -/
def colorTour (μ : YoungDiagram) (S : Finset ↥μ.cells) : List ↥μ.cells :=
  ((List.range (μ.rowLen 0)).flatMap fun j ↦ colSpiral (colorUnslashedCells μ S j)) ++
    (colorSlashedCells μ S).reverse

/-- Defining equation for `colorTour`. -/
theorem colorTour_def (μ : YoungDiagram) (S : Finset ↥μ.cells) : colorTour μ S =
    ((List.range (μ.rowLen 0)).flatMap fun j ↦ colSpiral (colorUnslashedCells μ S j)) ++
      (colorSlashedCells μ S).reverse := by rfl

private theorem lt_rowLen_zero_of_slashed {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hsl : IsSlashedCol μ S j) : j < μ.rowLen 0 := by
  by_contra hge
  exact colorColCells_ne_nil_of_slashed hsl (colorColCells_eq_nil_of_le (not_lt.mp hge))

private theorem mem_colorSlashedCells_iff {μ : YoungDiagram} {S : Finset ↥μ.cells} {c : ↥μ.cells} :
    c ∈ colorSlashedCells μ S ↔ ∃ (j : ℕ) (hsl : IsSlashedCol μ S j),
      c = (colorColCells μ S j).getLast (colorColCells_ne_nil_of_slashed hsl) := by
  simp only [colorSlashedCells, List.mem_filterMap, List.mem_range]
  refine ⟨fun ⟨j, _, h⟩ ↦ ?_, fun ⟨j, hsl, hc⟩ ↦ ⟨j, lt_rowLen_zero_of_slashed hsl, ?_⟩⟩
  · split_ifs at h with hsl
    rw [List.getLast?_eq_some_getLast (colorColCells_ne_nil_of_slashed hsl)] at h
    exact ⟨j, hsl, (Option.some.inj h).symm⟩
  · simp [hsl, List.getLast?_eq_some_getLast (colorColCells_ne_nil_of_slashed hsl), hc]

/-- Every cell in `colorUnslashedCells μ S j` lies in column `j`. -/
theorem snd_of_mem_colorUnslashedCells {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    {c : ↥μ.cells} (hc : c ∈ colorUnslashedCells μ S j) : c.1.2 = j := by
  rw [colorUnslashedCells_def] at hc; split_ifs at hc
  · exact (mem_colorColCells.mp (List.dropLast_subset _ hc)).2
  · exact (mem_colorColCells.mp hc).2

/-- A cell belongs to `colorTour μ S` iff it belongs to `S`. -/
@[simp, grind =] theorem mem_colorTour {μ : YoungDiagram} {S : Finset ↥μ.cells} {c : ↥μ.cells} :
    c ∈ colorTour μ S ↔ c ∈ S := by
  rw [colorTour_def, List.mem_append, List.mem_flatMap, List.mem_reverse, mem_colorSlashedCells_iff]
  refine ⟨?_, fun hcS ↦ ?_⟩
  · rintro (⟨j, _, hsp⟩ | ⟨j, hsl, rfl⟩)
    · rw [mem_colSpiral, colorUnslashedCells_def] at hsp; split_ifs at hsp
      · exact (mem_colorColCells.mp (List.dropLast_subset _ hsp)).1
      · exact (mem_colorColCells.mp hsp).1
    · exact (mem_colorColCells.mp (List.getLast_mem _)).1
  · have hj : c.1.2 < μ.rowLen 0 :=
      (YoungDiagram.mem_iff_lt_rowLen.mp (show (c.1.1, c.1.2) ∈ μ from c.2)).trans_le
        (μ.rowLen_anti 0 c.1.1 (Nat.zero_le _))
    have hc_col : c ∈ colorColCells μ S c.1.2 := mem_colorColCells.mpr ⟨hcS, rfl⟩
    by_cases hsl : IsSlashedCol μ S c.1.2
    · rw [← List.dropLast_append_getLast (colorColCells_ne_nil_of_slashed hsl),
        List.mem_append, List.mem_singleton] at hc_col
      exact hc_col.elim
        (fun h ↦ Or.inl ⟨c.1.2, List.mem_range.mpr hj,
          mem_colSpiral.mpr (by simpa [colorUnslashedCells_def, hsl] using h)⟩)
        (fun h ↦ Or.inr ⟨c.1.2, hsl, h⟩)
    · exact Or.inl ⟨c.1.2, List.mem_range.mpr hj,
        mem_colSpiral.mpr (by simpa [colorUnslashedCells_def, hsl] using hc_col)⟩

/-- `colorTour μ S` is duplicate-free. -/
theorem nodup_colorTour (μ : YoungDiagram) (S : Finset ↥μ.cells) : (colorTour μ S).Nodup := by
  rw [colorTour_def]
  have hU : ((List.range (μ.rowLen 0)).flatMap fun j ↦
      colSpiral (colorUnslashedCells μ S j)).Nodup := by
    rw [List.nodup_flatMap]; refine ⟨fun j _ ↦ nodup_colSpiral ?_, ?_⟩
    · rw [colorUnslashedCells_def]; split_ifs
      · exact (nodup_colorColCells μ S j).sublist (List.dropLast_sublist _)
      · exact nodup_colorColCells μ S j
    · refine List.nodup_range.pairwise_of_forall_ne fun j₁ _ j₂ _ hne c hc₁ hc₂ ↦ hne ?_
      rw [← snd_of_mem_colorUnslashedCells (mem_colSpiral.mp hc₁),
        ← snd_of_mem_colorUnslashedCells (mem_colSpiral.mp hc₂)]
  have hS : (colorSlashedCells μ S).reverse.Nodup := by
    rw [List.nodup_reverse, colorSlashedCells_def]
    refine List.Nodup.filterMap ?_ List.nodup_range; intro j₁ j₂ c h₁ h₂
    split_ifs at h₁ with hs₁ <;> [skip; simp at h₁]
    split_ifs at h₂ with hs₂ <;> [skip; simp at h₂]
    rw [Option.mem_def, List.getLast?_eq_some_getLast (colorColCells_ne_nil_of_slashed hs₁)] at h₁
    rw [Option.mem_def, List.getLast?_eq_some_getLast (colorColCells_ne_nil_of_slashed hs₂)] at h₂
    exact (mem_colorColCells.mp ((Option.some.inj h₁).symm ▸ List.getLast_mem _)).2.symm.trans
      (mem_colorColCells.mp ((Option.some.inj h₂).symm ▸ List.getLast_mem _)).2
  refine hU.append hS fun c hcU hcS ↦ ?_
  rw [List.mem_flatMap] at hcU; obtain ⟨j₁, _, hcU⟩ := hcU
  rw [List.mem_reverse, mem_colorSlashedCells_iff] at hcS; obtain ⟨j₂, hsl₂, rfl⟩ := hcS
  have hne₂ := colorColCells_ne_nil_of_slashed hsl₂
  have hj₁₂ : j₂ = j₁ := (mem_colorColCells.mp (List.getLast_mem hne₂)).2.symm.trans
    (snd_of_mem_colorUnslashedCells (mem_colSpiral.mp hcU))
  subst hj₁₂; rw [mem_colSpiral, colorUnslashedCells_def] at hcU
  simp only [hsl₂, ↓reduceIte] at hcU
  have hnd := nodup_colorColCells μ S j₂; rw [← List.dropLast_append_getLast hne₂] at hnd
  exact (List.nodup_append.mp hnd).2.2 _ hcU _ (List.mem_singleton.mpr rfl) rfl

/-- `(colorTour μ S).toFinset = S`. -/
@[simp, grind =] theorem toFinset_colorTour (μ : YoungDiagram) (S : Finset ↥μ.cells) :
    (colorTour μ S).toFinset = S := by ext c; simp

/-- `(colorTour μ S).length = S.card`. -/
@[simp, grind =] theorem length_colorTour (μ : YoungDiagram) (S : Finset ↥μ.cells) :
    (colorTour μ S).length = S.card := by
  have h := List.toFinset_card_of_nodup (nodup_colorTour μ S)
  rwa [toFinset_colorTour, eq_comm] at h

/-- Cyclic cell permutation on `↥μ.cells` induced by `colorTour μ S`. -/
def colorCellCycle (μ : YoungDiagram) (S : Finset ↥μ.cells) : Equiv.Perm ↥μ.cells :=
  (colorTour μ S).formPerm

/-- Defining equation for `colorCellCycle`. -/
theorem colorCellCycle_def (μ : YoungDiagram) (S : Finset ↥μ.cells) :
    colorCellCycle μ S = (colorTour μ S).formPerm := by rfl

/-- `colorCellCycle μ S` advances index `k` to `(k + 1) % S.card` along `colorTour μ S`. -/
theorem colorCellCycle_apply_getElem (μ : YoungDiagram) (S : Finset ↥μ.cells) (k : ℕ)
    (hk : k < S.card) :
    colorCellCycle μ S ((colorTour μ S)[k]'(by rwa [length_colorTour])) =
      (colorTour μ S)[(k + 1) % S.card]'(by
        rw [length_colorTour]; exact Nat.mod_lt _ (Nat.zero_le k |>.trans_lt hk)) := by
  simpa only [colorCellCycle_def, length_colorTour] using List.formPerm_apply_getElem
    (colorTour μ S) (nodup_colorTour μ S) k (by rwa [length_colorTour])

/-- `colorCellCycle μ S` fixes every cell outside `S`. -/
@[simp, grind =] theorem colorCellCycle_apply_of_notMem {μ : YoungDiagram} {S : Finset ↥μ.cells}
    {c : ↥μ.cells} (hc : c ∉ S) : colorCellCycle μ S c = c :=
  List.formPerm_apply_of_notMem (by simpa using hc)

/-- `(colorCellCycle μ S)⁻¹` fixes every cell outside `S`. -/
@[simp, grind =] theorem colorCellCycle_inv_apply_of_notMem {μ : YoungDiagram}
    {S : Finset ↥μ.cells} {c : ↥μ.cells} (hc : c ∉ S) : (colorCellCycle μ S)⁻¹ c = c :=
  (colorCellCycle μ S).symm_apply_eq.mpr (colorCellCycle_apply_of_notMem hc).symm

/-- `colorCellCycle μ S c ∈ S` iff `c ∈ S`. -/
@[simp, grind =] theorem colorCellCycle_mem_iff {μ : YoungDiagram} {S : Finset ↥μ.cells}
    {c : ↥μ.cells} : colorCellCycle μ S c ∈ S ↔ c ∈ S := by
  simpa only [colorCellCycle_def, mem_colorTour] using
    List.formPerm_mem_iff_mem (l := colorTour μ S) (x := c)

/-- `(colorCellCycle μ S).symm c ∈ S` iff `c ∈ S`. -/
@[simp, grind =] theorem colorCellCycle_symm_mem_iff {μ : YoungDiagram} {S : Finset ↥μ.cells}
    {c : ↥μ.cells} : (colorCellCycle μ S).symm c ∈ S ↔ c ∈ S :=
  ⟨fun h ↦ by simpa using colorCellCycle_mem_iff.mpr h, fun h ↦ by
    by_contra hn; have heq := colorCellCycle_apply_of_notMem hn
    simp only [Equiv.apply_symm_apply] at heq; exact hn (heq ▸ h)⟩

/-- `(colorCellCycle μ S)⁻¹ c ∈ S` iff `c ∈ S`. -/
@[grind =] theorem colorCellCycle_inv_mem_iff {μ : YoungDiagram} {S : Finset ↥μ.cells}
    {c : ↥μ.cells} : (colorCellCycle μ S)⁻¹ c ∈ S ↔ c ∈ S :=
  colorCellCycle_symm_mem_iff

/-- When `S` is non-empty, restricting `colorCellCycle μ S` to `S` has `fullCycleType = {S.card}`.
-/
theorem fullCycleType_subtypePerm_colorCellCycle {μ : YoungDiagram} {S : Finset ↥μ.cells}
    (hS : S.Nonempty) :
    ((colorCellCycle μ S).subtypePerm fun _ ↦ colorCellCycle_mem_iff).fullCycleType = {S.card} := by
  have hlen : 0 < (colorTour μ S).length := by rw [length_colorTour]; exact Finset.card_pos.mpr hS
  let x₀ : ↥S := ⟨(colorTour μ S)[0]'hlen, mem_colorTour.mp (List.getElem_mem hlen)⟩
  let τS := (colorCellCycle μ S).subtypePerm fun _ ↦ colorCellCycle_mem_iff
  have hpow : ∀ k : ℕ, ((τS ^ k) x₀).val = (colorCellCycle μ S ^ k) x₀.val := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.Perm.subtypePerm_apply, ← ih]
  have hsame : ∀ y : ↥S, τS.SameCycle x₀ y := fun y ↦ by
    obtain ⟨k, hk, hy⟩ := List.getElem_of_mem (mem_colorTour.mpr y.2)
    refine ⟨(k : ℤ), Subtype.ext ?_⟩
    rw [zpow_natCast, hpow k, colorCellCycle_def,
      List.formPerm_pow_apply_getElem _ (nodup_colorTour μ S) k 0 hlen]
    exact (congrArg (colorTour μ S).get
      (Fin.ext (by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt hk))).trans hy
  rw [Equiv.Perm.fullCycleType_of_forall_sameCycle τS hsame, Fintype.card_coe]

private theorem formPerm_inv_of_infix {α : Type*} [DecidableEq α] {l : List α} {u v : α}
    (hl : l.Nodup) (hex : ∃ pre suf, l = pre ++ u :: v :: suf) : (l.formPerm)⁻¹ v = u := by
  obtain ⟨pre, suf, rfl⟩ := hex; set w := pre ++ u :: v :: suf
  have hk : pre.length + 1 < w.length := by simp [w]
  have hstep := List.formPerm_apply_lt_getElem w hl pre.length hk
  rw [show w[pre.length]'(Nat.lt_of_succ_lt hk) = u by simp [w],
    show w[pre.length + 1]'hk = v by simp [w]] at hstep
  exact w.formPerm.symm_apply_eq.mpr hstep.symm

private theorem formPerm_inv_head {α : Type*} [DecidableEq α] {l : List α} (hne : l ≠ []) :
    (l.formPerm)⁻¹ (l.head hne) = l.getLast hne := by
  rcases l with _ | ⟨x, xs⟩; · exact absurd rfl hne
  exact (x :: xs).formPerm.symm_apply_eq.mpr (List.formPerm_apply_getLast x xs).symm

private theorem range_split {N j : ℕ} (hj : j < N) :
    List.range N = List.range j ++ [j] ++ (List.range N).drop (j + 1) := by
  have h1 : (List.range N).take j = List.range j := by simp [Nat.min_eq_left hj.le]
  have h2 : (List.range N).drop j = j :: (List.range N).drop (j + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [hj]), List.getElem_range]
  conv_lhs => rw [← List.take_append_drop j (List.range N), h1, h2]
  simp only [List.append_assoc, List.singleton_append]

private theorem flatMap_range_first {α : Type*} {N j : ℕ} (hj : j < N) (f : ℕ → List α)
    (h0 : ∀ k < j, f k = []) : ∃ suf, (List.range N).flatMap f = f j ++ suf := by
  have hp : (List.range j).flatMap f = [] :=
    List.flatMap_eq_nil_iff.mpr fun k hk ↦ h0 k (List.mem_range.mp hk)
  exact ⟨((List.range N).drop (j + 1)).flatMap f, by
    conv_lhs => rw [range_split hj]
    simp only [List.flatMap_append, List.flatMap_singleton, hp, List.nil_append]⟩

private theorem flatMap_range_last {α : Type*} {N j : ℕ} (hj : j < N) (f : ℕ → List α)
    (h0 : ∀ k, j < k → k < N → f k = []) : ∃ pre, (List.range N).flatMap f = pre ++ f j := by
  have hs : ((List.range N).drop (j + 1)).flatMap f = [] :=
    List.flatMap_eq_nil_iff.mpr fun k hk ↦ by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
      simpa using h0 _ (by omega) (by simp at hi; omega)
  exact ⟨(List.range j).flatMap f, by
    conv_lhs => rw [range_split hj]
    simp only [List.flatMap_append, List.flatMap_singleton, hs, List.append_nil]⟩

private theorem flatMap_range_adj {α : Type*} {N j₁ j₂ : ℕ} (hj₁₂ : j₁ < j₂) (hj₂ : j₂ < N)
    (f : ℕ → List α) (hmid : ∀ k, j₁ < k → k < j₂ → f k = []) :
    ∃ pre suf, (List.range N).flatMap f = pre ++ f j₁ ++ f j₂ ++ suf := by
  obtain ⟨pre₁, h₁⟩ := flatMap_range_last hj₁₂ f hmid
  exact ⟨pre₁, ((List.range N).drop (j₂ + 1)).flatMap f, by
    conv_lhs => rw [range_split hj₂]
    simp only [List.flatMap_append, List.flatMap_singleton, h₁, List.append_assoc]⟩

private theorem colSpiral_ends {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hne : colorColCells μ S j ≠ []) :
    (∃ tl, colSpiral (colorUnslashedCells μ S j) =
      ((colorColCells μ S j)[0]'(List.length_pos_iff.mpr hne)) :: tl) ∧
    (∃ init, colSpiral (colorUnslashedCells μ S j) = init ++
      [(colorUnslashedCells μ S j)[(colorUnslashedCells μ S j).length / 2]'(
        Nat.div_lt_self (List.length_pos_iff.mpr
          (mt colorUnslashedCells_eq_nil_iff.mp hne)) (by decide))]) := by
  have hU : colorUnslashedCells μ S j ≠ [] := mt colorUnslashedCells_eq_nil_iff.mp hne
  have hsp : colSpiral (colorUnslashedCells μ S j) ≠ [] := fun h ↦
    hU (List.eq_nil_of_length_eq_zero (by simpa using congrArg List.length h))
  have htop : (colorUnslashedCells μ S j)[0]'(List.length_pos_iff.mpr hU) =
      (colorColCells μ S j)[0]'(List.length_pos_iff.mpr hne) := by
    simp only [colorUnslashedCells_def]; split_ifs <;> [exact List.getElem_dropLast _; rfl]
  exact ⟨⟨_, (List.cons_head_tail hsp).symm.trans
      (congrArg (· :: _) ((head_colSpiral hU hsp).trans htop))⟩,
    ⟨_, (List.dropLast_append_getLast hsp).symm.trans
      (congrArg (_ ++ [·]) (getLast_colSpiral hU hsp))⟩⟩

private theorem filterMap_eq_flatMap {α β : Type*} (l : List α) (g : α → Option β) :
    l.filterMap g = l.flatMap fun x ↦ (g x).toList := by
  induction l with | nil => rfl | cons a l ih => cases h : g a <;> simp [h, ih]

/-- Predecessor of any non-top unslashed cell `(colorUnslashedCells μ S j)[i]` (`0 < i < m`). -/
theorem colorCellCycle_inv_unslashed_pos {μ : YoungDiagram} {S : Finset ↥μ.cells} {j i : ℕ}
    (hi0 : 0 < i) (hi : i < (colorUnslashedCells μ S j).length) :
    (colorCellCycle μ S)⁻¹ ((colorUnslashedCells μ S j)[i]'hi) =
      (colorUnslashedCells μ S j)[spiralPredIndex (colorUnslashedCells μ S j).length i]'(
        spiralPredIndex_lt hi0 hi) := by
  have hj : j < μ.rowLen 0 := by
    by_contra hge; exact absurd hi (by
      simp [(colorUnslashedCells_eq_nil_iff (S := S)).mpr
        (colorColCells_eq_nil_of_le (not_lt.mp hge))])
  set U := colorUnslashedCells μ S j
  let k := (spiralIndexEquiv U.length).symm ⟨i, hi⟩
  have hk0 : 0 < k.val := by
    simp only [k, spiralIndexEquiv, Equiv.coe_fn_symm_mk]; split_ifs <;> omega
  have hkm : k.val < (colSpiral U).length := by simp
  have hp_lt := spiralPredIndex_lt hi0 hi
  have hk_pred : (colSpiral U)[k.val - 1]'(by omega) = U[spiralPredIndex U.length i]'hp_lt := by
    rw [getElem_colSpiral_eq U ⟨k.val - 1, by omega⟩]; change _ = U.get ⟨_, hp_lt⟩
    refine congrArg U.get (Fin.ext ?_)
    simp only [spiralIndexEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, k, spiralPredIndex]
    split_ifs <;> omega
  have hk_cur : (colSpiral U)[k.val]'hkm = U[i]'hi := by
    rw [getElem_colSpiral_eq U k, (spiralIndexEquiv U.length).apply_symm_apply, List.get_eq_getElem]
  have hsp : colSpiral U = (colSpiral U).take (k.val - 1) ++
      U[spiralPredIndex U.length i]'hp_lt :: U[i]'hi :: (colSpiral U).drop (k.val + 1) := by
    conv_lhs => rw [← List.take_append_drop (k.val - 1) (colSpiral U)]
    rw [List.drop_eq_getElem_cons (by omega), show k.val - 1 + 1 = k.val by omega,
      List.drop_eq_getElem_cons hkm, hk_pred, hk_cur]
  rw [colorCellCycle_def]; refine formPerm_inv_of_infix (nodup_colorTour μ S)
    ⟨((List.range j).flatMap fun t ↦ colSpiral (colorUnslashedCells μ S t)) ++
        (colSpiral U).take (k.val - 1),
      (colSpiral U).drop (k.val + 1) ++
        (((List.range (μ.rowLen 0)).drop (j + 1)).flatMap fun t ↦
          colSpiral (colorUnslashedCells μ S t)) ++ (colorSlashedCells μ S).reverse, ?_⟩
  conv_lhs => rw [colorTour_def, range_split hj]
  simp only [List.flatMap_append, List.flatMap_singleton]
  change _ ++ colSpiral U ++ _ ++ _ = _
  conv_lhs => rw [hsp]
  simp only [List.append_assoc, List.cons_append]; rfl

/-- If `j₁ < j₂` are consecutive non-empty columns of `S`, `(colorCellCycle μ S)⁻¹` maps the top
cell of `S` in column `j₂` to `(U j₁)[(U j₁).length / 2]` in column `j₁`. -/
theorem colorCellCycle_inv_top_of_prev {μ : YoungDiagram} {S : Finset ↥μ.cells} {j₁ j₂ : ℕ}
    (hj₁₂ : j₁ < j₂) (hne₁ : colorColCells μ S j₁ ≠ []) (hne₂ : colorColCells μ S j₂ ≠ [])
    (hemp : ∀ j, j₁ < j → j < j₂ → colorColCells μ S j = []) :
    (colorCellCycle μ S)⁻¹ ((colorColCells μ S j₂)[0]'(List.length_pos_iff.mpr hne₂)) =
      (colorUnslashedCells μ S j₁)[(colorUnslashedCells μ S j₁).length / 2]'(
        Nat.div_lt_self (List.length_pos_iff.mpr
          (mt colorUnslashedCells_eq_nil_iff.mp hne₁)) (by decide)) := by
  have hj₂ : j₂ < μ.rowLen 0 := by
    by_contra hge; exact hne₂ (colorColCells_eq_nil_of_le (not_lt.mp hge))
  obtain ⟨_, init₁, hsp₁⟩ := colSpiral_ends hne₁
  obtain ⟨⟨tl₂, hsp₂⟩, _⟩ := colSpiral_ends hne₂
  obtain ⟨pre, suf, hfl⟩ := flatMap_range_adj hj₁₂ hj₂
    (fun j ↦ colSpiral (colorUnslashedCells μ S j)) fun k hk₁ hk₂ ↦
      by simp [colorUnslashedCells_eq_nil_iff.mpr (hemp k hk₁ hk₂)]
  rw [colorCellCycle_def]; refine formPerm_inv_of_infix (nodup_colorTour μ S)
    ⟨pre ++ init₁, tl₂ ++ suf ++ (colorSlashedCells μ S).reverse, ?_⟩
  conv_lhs => rw [colorTour_def, hfl, hsp₁, hsp₂]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- For the leftmost non-empty column `j₀` of `S`, `(colorCellCycle μ S)⁻¹` maps the top cell
`(colorColCells μ S j₀)[0]` to `(colorTour μ S).getLast _`. -/
theorem colorCellCycle_inv_top_first {μ : YoungDiagram} {S : Finset ↥μ.cells} {j₀ : ℕ}
    (hne₀ : colorColCells μ S j₀ ≠ []) (hfirst : ∀ j < j₀, colorColCells μ S j = [])
    (htour_ne : colorTour μ S ≠ []) :
    (colorCellCycle μ S)⁻¹ ((colorColCells μ S j₀)[0]'(List.length_pos_iff.mpr hne₀)) =
      (colorTour μ S).getLast htour_ne := by
  have hj₀ : j₀ < μ.rowLen 0 := by
    by_contra hge; exact hne₀ (colorColCells_eq_nil_of_le (not_lt.mp hge))
  obtain ⟨⟨tl₀, hsp₀⟩, _⟩ := colSpiral_ends hne₀
  obtain ⟨suf, hfl⟩ := flatMap_range_first hj₀ (fun j ↦ colSpiral (colorUnslashedCells μ S j))
    fun k hk ↦ by simp [colorUnslashedCells_eq_nil_iff.mpr (hfirst k hk)]
  have hhead : (colorTour μ S).head htour_ne =
      (colorColCells μ S j₀)[0]'(List.length_pos_iff.mpr hne₀) := by
    have heq := colorTour_def μ S; rw [hfl, hsp₀, List.cons_append] at heq; simp [heq]
  rw [← hhead, colorCellCycle_def]; exact formPerm_inv_head htour_ne

/-- When `j₀` is the leftmost slashed column of `S`, `(colorTour μ S).getLast _` equals
`(colorColCells μ S j₀).getLast _`. -/
theorem getLast_colorTour_of_first_slashed {μ : YoungDiagram} {S : Finset ↥μ.cells} {j₀ : ℕ}
    (hsl₀ : IsSlashedCol μ S j₀) (hfirst : ∀ j < j₀, ¬ IsSlashedCol μ S j)
    (hne : colorTour μ S ≠ []) :
    (colorTour μ S).getLast hne =
      (colorColCells μ S j₀).getLast (colorColCells_ne_nil_of_slashed hsl₀) := by
  let g := fun j : ℕ ↦
    ((if IsSlashedCol μ S j then (colorColCells μ S j).getLast? else none)).toList
  have hge_eq : colorSlashedCells μ S = (List.range (μ.rowLen 0)).flatMap g :=
    filterMap_eq_flatMap _ _
  obtain ⟨suf, hfl⟩ := flatMap_range_first (lt_rowLen_zero_of_slashed hsl₀) g
    fun k hk ↦ by simp [g, hfirst k hk]
  have hg₀ : g j₀ = [(colorColCells μ S j₀).getLast (colorColCells_ne_nil_of_slashed hsl₀)] := by
    simp [g, hsl₀, List.getLast?_eq_some_getLast (colorColCells_ne_nil_of_slashed hsl₀)]
  have heq := colorTour_def μ S; rw [hge_eq, hfl, hg₀] at heq; simp [heq]

/-- Explicit predecessor formula for any slashed bottom cell `(colorColCells μ S j).getLast _`. -/
theorem colorCellCycle_inv_slashed {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hsl : IsSlashedCol μ S j) :
    (∀ {j₂ : ℕ} (_hj : j < j₂) (hsl₂ : IsSlashedCol μ S j₂),
      (∀ k, j < k → k < j₂ → ¬ IsSlashedCol μ S k) →
      (colorCellCycle μ S)⁻¹ ((colorColCells μ S j).getLast (colorColCells_ne_nil_of_slashed hsl)) =
        (colorColCells μ S j₂).getLast (colorColCells_ne_nil_of_slashed hsl₂)) ∧
    (∀ {j_last : ℕ} (hne_last : colorColCells μ S j_last ≠ []),
      (∀ k > j_last, colorColCells μ S k = []) → (∀ k > j, ¬ IsSlashedCol μ S k) →
      (colorCellCycle μ S)⁻¹ ((colorColCells μ S j).getLast (colorColCells_ne_nil_of_slashed hsl)) =
        (colorUnslashedCells μ S j_last)[(colorUnslashedCells μ S j_last).length / 2]'(
          Nat.div_lt_self (List.length_pos_iff.mpr
            (mt colorUnslashedCells_eq_nil_iff.mp hne_last)) (by decide))) := by
  let g := fun k : ℕ ↦
    ((if IsSlashedCol μ S k then (colorColCells μ S k).getLast? else none)).toList
  have hge_eq : colorSlashedCells μ S = (List.range (μ.rowLen 0)).flatMap g :=
    filterMap_eq_flatMap _ _
  have hgj : g j = [(colorColCells μ S j).getLast (colorColCells_ne_nil_of_slashed hsl)] := by
    simp [g, hsl, List.getLast?_eq_some_getLast (colorColCells_ne_nil_of_slashed hsl)]
  refine ⟨fun {j₂} hj hsl₂ hmid ↦ ?_, fun {j_last} hne_last hlast hno_sl ↦ ?_⟩
  · obtain ⟨pre, suf, hfl⟩ := flatMap_range_adj hj (lt_rowLen_zero_of_slashed hsl₂) g
      fun k hk₁ hk₂ ↦ by simp [g, hmid k hk₁ hk₂]
    have hgj₂ : g j₂ = [(colorColCells μ S j₂).getLast (colorColCells_ne_nil_of_slashed hsl₂)] := by
      simp [g, hsl₂, List.getLast?_eq_some_getLast (colorColCells_ne_nil_of_slashed hsl₂)]
    rw [colorCellCycle_def]; refine formPerm_inv_of_infix (nodup_colorTour μ S)
      ⟨((List.range (μ.rowLen 0)).flatMap fun k ↦ colSpiral (colorUnslashedCells μ S k)) ++
          suf.reverse, pre.reverse, ?_⟩
    rw [colorTour_def, hge_eq, hfl, hgj, hgj₂]; simp [List.append_assoc]
  · have hjlast : j_last < μ.rowLen 0 := by
      by_contra hge; exact hne_last (colorColCells_eq_nil_of_le (not_lt.mp hge))
    obtain ⟨_, init_last, hsp⟩ := colSpiral_ends hne_last
    obtain ⟨preU, hflU⟩ := flatMap_range_last hjlast
      (fun k ↦ colSpiral (colorUnslashedCells μ S k)) fun k hk _ ↦
        by simp [colorUnslashedCells_eq_nil_iff.mpr (hlast k hk)]
    obtain ⟨preS, hflS⟩ := flatMap_range_last (lt_rowLen_zero_of_slashed hsl) g
      fun k hk _ ↦ by simp [g, hno_sl k hk]
    rw [colorCellCycle_def]; refine formPerm_inv_of_infix (nodup_colorTour μ S)
      ⟨preU ++ init_last, preS.reverse, ?_⟩
    rw [colorTour_def, hflU, hsp, hge_eq, hflS, hgj]; simp [List.append_assoc]

/-- For every slashed column `j` of `S`, `(colorCellCycle μ S)⁻¹` maps the slashed bottom cell of
column `j` to a cell in a column strictly greater than `j`. -/
theorem snd_lt_colorCellCycle_inv_slashed {μ : YoungDiagram} {S : Finset ↥μ.cells} {j : ℕ}
    (hsl : IsSlashedCol μ S j) :
    j < ((colorCellCycle μ S)⁻¹
      ((colorColCells μ S j).getLast (colorColCells_ne_nil_of_slashed hsl))).1.2 := by
  classical
  by_cases hex : ∃ k > j, IsSlashedCol μ S k
  · obtain ⟨hjk₀, hsl_k₀⟩ := Nat.find_spec hex
    rw [(colorCellCycle_inv_slashed hsl).1 hjk₀ hsl_k₀
      fun k hjk hkk₀ hk ↦ Nat.find_min hex hkk₀ ⟨hjk, hk⟩,
      (mem_colorColCells.mp (List.getLast_mem _)).2]; exact hjk₀
  · push Not at hex
    let active := (Finset.range (μ.rowLen 0)).filter (colorColCells μ S · ≠ [])
    obtain ⟨_, ⟨j', hj', hne_j'⟩⟩ := isSlashedCol_iff.mp hsl
    have hj'_mem : j' ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (by by_contra hge; exact hne_j' (colorColCells_eq_nil_of_le (not_lt.mp hge))), hne_j'⟩
    let j_last := active.max' ⟨j', hj'_mem⟩
    have hne_last : colorColCells μ S j_last ≠ [] :=
      (Finset.mem_filter.mp (Finset.max'_mem active ⟨j', hj'_mem⟩)).2
    have hlast : ∀ k > j_last, colorColCells μ S k = [] := fun k hk ↦ by
      by_contra hnek
      exact not_lt_of_ge (Finset.le_max' active k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (by by_contra hge; exact hnek (colorColCells_eq_nil_of_le (not_lt.mp hge))), hnek⟩)) hk
    rw [(colorCellCycle_inv_slashed hsl).2 hne_last hlast hex,
      snd_of_mem_colorUnslashedCells (List.getElem_mem _)]
    exact hj'.trans_le (Finset.le_max' active j' hj'_mem)

/-- Relabeling `t` by `(t.trans (finCongr h)).permCongr π⁻¹` moves entries along `π⁻¹`. -/
theorem relabelOfCard_permCongr_apply {μ : YoungDiagram} {n : ℕ} (h : μ.card = n)
    (t : YoungTableau μ) (π : Equiv.Perm ↥μ.cells) (c : ↥μ.cells) :
    relabelOfCard h ((t.trans (finCongr h)).permCongr π⁻¹) t c = t (π⁻¹ c) := by
  subst h; simp

end Papers.arxiv_2412_18058
