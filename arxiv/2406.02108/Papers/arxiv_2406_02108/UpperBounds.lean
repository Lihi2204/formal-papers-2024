module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reijo Jaakkola, Antti Kuusisto, Miikka
   Vilander, "Description Complexity of Unary Structures in First-Order Logic with Links to
   Entropy", arXiv:2406.02108v1, https://arxiv.org/abs/2406.02108v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02108.TypesAndEntropy
public import Mathlib.Data.List.Sort

/-!
# Linear-Size Upper Bound Formulas for Unary Structures (Part 1)

Formalizes the first half of Section 3 (`sec:upperbounds`) of Jaakkola, Kuusisto, and Vilander,
*Description Complexity of Unary Structures in First-Order Logic with Links to Entropy*
(`arXiv:2406.02108`): the additive constant `c_τ`, ascending type counts, the realized-support
`FO_1`-sentence, and the parallel lower-bound counting formula `φ(T, m)`. The companion module
`Papers.«arxiv-2406.02108».UpperBoundsMain` constructs the upper-bound counting formula `χ(T, m)`
and establishes the main upper bounds (`thm:upper-bound`, `cor:maximum-description-complexity`,
`thm:d-upper-bound`, and its global `FO_d` corollary).

## Main declarations

- `cTau`: vocabulary-dependent additive constant `15 * |τ| * 2^|τ|`.
- `sortedTypes`, `sortedTypeCounts`, `realizedTypes`, `maxTypeCount`, `secondMaxTypeCount`:
  ascending enumeration of unary types by multiplicity and largest/second-largest counts.
- `realizedSupportFormula`: `FO_1`-sentence characterizing the exact set of realized types.
- `allFromOne`, `psiLowerStep`, `psiLowerAux`, `psiLowerOne`, `psiLowerBody`, `phiLower`:
  parallel linear-size lower-bound counting sentence `φ(T, m)` with quantifier rank `≤ max m_i`
  and size `≤ 3 * max m_i + 4 * |τ| * |T| - 3`.

## Source correspondence

- Source preprint `uusi_arxiv.tex`, Section 3 (`sec:upperbounds`):
  - Constant `c_τ = 15|τ|2^{|τ|}`: `cTau`.
  - Realized-types support sentence: `realizedSupportFormula`.
  - Parallel lower-bound counting formula `φ(T, m)`: `phiLower`, `isSentence_phiLower`,
    `quantifierRank_phiLower_le`, `size_phiLower_le`, `satSentence_phiLower_iff`.

## Formalization notes

Note that `Nonempty τ` is assumed explicitly, matching the paper's convention
`τ = {P_1, ..., P_k}` with `k ≥ 1`).
-/

@[expose] public section

namespace Papers.arxiv_2406_02108

open FirstOrder FirstOrder.Language

noncomputable section

section ConstantCTau

/-- Vocabulary-dependent additive constant `c_τ = 15 * |τ| * 2^|τ|`. -/
def cTau (τ : Type*) [Fintype τ] : ℕ := 15 * Fintype.card τ * 2 ^ Fintype.card τ

/-- Definitional unfolding of `cTau`. -/
lemma cTau_def (τ : Type*) [Fintype τ] :
    cTau τ = 15 * Fintype.card τ * 2 ^ Fintype.card τ := rfl

theorem cTau_pos (τ : Type*) [Fintype τ] [Nonempty τ] : 0 < cTau τ := by
  have hk : 0 < Fintype.card τ := Fintype.card_pos
  rw [cTau_def]
  positivity

end ConstantCTau

section SortedTypeCounts

/-- All unary `τ`-types sorted in ascending order of their multiplicities in `M`. -/
def sortedTypes {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) : List (UnaryType τ) :=
  List.insertionSort (fun π₁ π₂ ↦ typeCount M π₁ ≤ typeCount M π₂)
    (Finset.univ : Finset (UnaryType τ)).toList

lemma sortedTypes_def {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (M : UnaryModel τ n) :
    sortedTypes M = List.insertionSort (fun π₁ π₂ ↦ typeCount M π₁ ≤ typeCount M π₂)
      (Finset.univ : Finset (UnaryType τ)).toList := rfl

theorem sortedTypes_perm {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (M : UnaryModel τ n) :
    (sortedTypes M).Perm (Finset.univ : Finset (UnaryType τ)).toList :=
  List.perm_insertionSort _ _

theorem nodup_sortedTypes {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) : (sortedTypes M).Nodup :=
  (sortedTypes_perm M).nodup_iff.2 (Finset.nodup_toList _)

theorem mem_sortedTypes {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) (π : UnaryType τ) : π ∈ sortedTypes M := by
  rw [(sortedTypes_perm M).mem_iff, Finset.mem_toList]
  exact Finset.mem_univ π

theorem length_sortedTypes {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) : (sortedTypes M).length = Fintype.card (UnaryType τ) := by
  rw [(sortedTypes_perm M).length_eq, Finset.length_toList, Finset.card_univ]

theorem length_sortedTypes_eq_pow {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) : (sortedTypes M).length = 2 ^ Fintype.card τ := by
  rw [length_sortedTypes, Fintype.card_finset]

theorem pairwise_sortedTypes {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) :
    (sortedTypes M).Pairwise (fun π₁ π₂ ↦ typeCount M π₁ ≤ typeCount M π₂) :=
  @List.pairwise_insertionSort (UnaryType τ) (fun π₁ π₂ ↦ typeCount M π₁ ≤ typeCount M π₂) _
    ⟨fun _ _ ↦ Nat.le_total _ _⟩ ⟨fun _ _ _ ↦ Nat.le_trans⟩ _

/-- Ascending vector of all `2^|τ|` type counts of `M`. -/
def sortedTypeCounts {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) : Fin (Fintype.card (UnaryType τ)) → ℕ :=
  fun i ↦ typeCount M ((sortedTypes M)[i.cast (length_sortedTypes M).symm])

lemma sortedTypeCounts_def {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) (i : Fin (Fintype.card (UnaryType τ))) :
    sortedTypeCounts M i = typeCount M ((sortedTypes M)[i.cast (length_sortedTypes M).symm]) :=
  rfl

theorem monotone_sortedTypeCounts {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) : Monotone (sortedTypeCounts M) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.1 (pairwise_sortedTypes M)) i.1 j.1
      (by rw [length_sortedTypes]; exact i.2) (by rw [length_sortedTypes]; exact j.2) hlt

/-- List of types realized in `M` (`0 < typeCount M π`), sorted ascending by multiplicity. -/
def realizedTypes {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) : List (UnaryType τ) :=
  (sortedTypes M).filter (fun π ↦ decide (0 < typeCount M π))

lemma realizedTypes_def {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (M : UnaryModel τ n) :
    realizedTypes M = (sortedTypes M).filter (fun π ↦ decide (0 < typeCount M π)) := rfl

theorem nodup_realizedTypes {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) : (realizedTypes M).Nodup :=
  (nodup_sortedTypes M).filter _

@[simp] theorem mem_realizedTypes_iff {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) (π : UnaryType τ) : π ∈ realizedTypes M ↔ 0 < typeCount M π := by
  simp [realizedTypes, mem_sortedTypes M π]

theorem pairwise_realizedTypes {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) :
    (realizedTypes M).Pairwise (fun π₁ π₂ ↦ typeCount M π₁ ≤ typeCount M π₂) :=
  (pairwise_sortedTypes M).filter _

theorem realizedTypes_length_le {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) : (realizedTypes M).length ≤ 2 ^ Fintype.card τ :=
  (List.length_filter_le _ _).trans (length_sortedTypes_eq_pow M).le

theorem realizedTypes_ne_nil_iff {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) : realizedTypes M ≠ [] ↔ 0 < n := by
  constructor
  · intro hne
    obtain ⟨π, hπ⟩ := List.exists_mem_of_ne_nil _ hne
    have hpos : 0 < typeCount M π := (mem_realizedTypes_iff M π).1 hπ
    exact Nat.lt_of_lt_of_le hpos (typeCount_le M π)
  · intro hn hemp
    have hzero : ∀ π : UnaryType τ, typeCount M π = 0 := fun π ↦ by
      by_contra hpos
      have hm : π ∈ realizedTypes M := (mem_realizedTypes_iff M π).2 (Nat.pos_of_ne_zero hpos)
      rw [hemp] at hm
      simp at hm
    have hsum := sum_typeCount M
    simp only [hzero, Finset.sum_const_zero] at hsum
    omega

theorem sum_realizedTypes_typeCount {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) : ((realizedTypes M).map (typeCount M)).sum = n := by
  have hto : (realizedTypes M).toFinset =
      Finset.univ.filter (fun π : UnaryType τ ↦ typeCount M π ≠ 0) := by
    ext π; simp [mem_realizedTypes_iff, Nat.pos_iff_ne_zero]
  rw [← List.sum_toFinset _ (nodup_realizedTypes M), hto, Finset.sum_filter_ne_zero]
  exact sum_typeCount M

/-- Maximum type multiplicity `max_π |π|_M` (equals `0` when `n = 0`). -/
def maxTypeCount {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (M : UnaryModel τ n) : ℕ :=
  if h : (realizedTypes M).length = 0 then 0
  else typeCount M ((realizedTypes M)[(realizedTypes M).length - 1])

lemma maxTypeCount_def {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (M : UnaryModel τ n) :
    maxTypeCount M = if h : (realizedTypes M).length = 0 then 0
      else typeCount M ((realizedTypes M)[(realizedTypes M).length - 1]) := rfl

/-- Second largest type multiplicity across all `UnaryType τ` (`0` if `≤ 1` realized type). -/
def secondMaxTypeCount {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) : ℕ :=
  if h : (realizedTypes M).length ≤ 1 then 0
  else typeCount M ((realizedTypes M)[(realizedTypes M).length - 2])

lemma secondMaxTypeCount_def {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) : secondMaxTypeCount M = if h : (realizedTypes M).length ≤ 1 then 0
      else typeCount M ((realizedTypes M)[(realizedTypes M).length - 2]) := rfl

private lemma pairwise_getElem_le_last {α : Type*} {r : α → α → Prop} {L : List α}
    (hp : L.Pairwise r) {i : ℕ} (hi : i < L.length) :
    i = L.length - 1 ∨ r L[i] L[L.length - 1] := by
  by_cases heq : i = L.length - 1
  · exact Or.inl heq
  · exact Or.inr ((List.pairwise_iff_getElem.1 hp) i (L.length - 1) hi (by omega) (by omega))

theorem typeCount_le_maxTypeCount {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) (π : UnaryType τ) : typeCount M π ≤ maxTypeCount M := by
  by_cases h0 : typeCount M π = 0
  · simp [h0]
  · have hm : π ∈ realizedTypes M := (mem_realizedTypes_iff M π).2 (Nat.pos_of_ne_zero h0)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
    have hlen : (realizedTypes M).length ≠ 0 := by omega
    rw [maxTypeCount_def, dite_eq_right hlen]
    rcases pairwise_getElem_le_last (pairwise_realizedTypes M) hi with rfl | hle
    · exact le_rfl
    · exact hle

theorem maxTypeCount_eq_sup {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) :
    maxTypeCount M = (Finset.univ : Finset (UnaryType τ)).sup (typeCount M) := by
  apply le_antisymm
  · rw [maxTypeCount_def]
    split_ifs with h0
    · exact Nat.zero_le _
    · exact Finset.le_sup (f := typeCount M) (Finset.mem_univ _)
  · exact Finset.sup_le fun π _ ↦ typeCount_le_maxTypeCount M π

theorem maxTypeCount_eq_getLast {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) (hne : realizedTypes M ≠ []) :
    maxTypeCount M = typeCount M ((realizedTypes M).getLast hne) := by
  have hlen : (realizedTypes M).length ≠ 0 := (List.length_pos_of_ne_nil hne).ne'
  rw [maxTypeCount_def, dite_eq_right hlen, List.getLast_eq_getElem]

theorem secondMaxTypeCount_le_maxTypeCount {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) : secondMaxTypeCount M ≤ maxTypeCount M := by
  rw [secondMaxTypeCount_def]
  split_ifs with hle
  · exact Nat.zero_le _
  · exact typeCount_le_maxTypeCount M _

theorem secondMaxTypeCount_add_maxTypeCount_le {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) : secondMaxTypeCount M + maxTypeCount M ≤ n := by
  by_cases h1 : (realizedTypes M).length ≤ 1
  · rw [secondMaxTypeCount_def, dite_eq_left h1, zero_add, maxTypeCount_def]
    split_ifs with h0
    · exact Nat.zero_le _
    · exact typeCount_le M _
  · have hlen : 2 ≤ (realizedTypes M).length := by omega
    let i₁ : Fin (realizedTypes M).length := ⟨(realizedTypes M).length - 2, by omega⟩
    let i₂ : Fin (realizedTypes M).length := ⟨(realizedTypes M).length - 1, by omega⟩
    have hne_idx : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]; omega
    have hne : (realizedTypes M)[i₁.1] ≠ (realizedTypes M)[i₂.1] := fun heq ↦
      hne_idx ((List.nodup_iff_injective_getElem.1 (nodup_realizedTypes M)) heq)
    rw [secondMaxTypeCount_def, dite_eq_right h1, maxTypeCount_def,
      dite_eq_right (by omega : (realizedTypes M).length ≠ 0)]
    change typeCount M (realizedTypes M)[i₁.1] + typeCount M (realizedTypes M)[i₂.1] ≤ n
    have hsum := sum_typeCount M
    have hsub : ({(realizedTypes M)[i₁.1], (realizedTypes M)[i₂.1]} : Finset (UnaryType τ)) ⊆
        Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := typeCount M) hsub
    rw [Finset.sum_pair hne, hsum] at hle
    exact hle

theorem exists_distinct_types_of_secondMaxTypeCount_pos {τ : Type*} [Fintype τ] [DecidableEq τ]
    {n : ℕ} {M : UnaryModel τ n} (hpos : 0 < secondMaxTypeCount M) :
    ∃ π₁ π₂ : UnaryType τ, π₁ ≠ π₂ ∧ typeCount M π₁ = secondMaxTypeCount M ∧
      typeCount M π₂ = maxTypeCount M ∧ 0 < typeCount M π₁ ∧ typeCount M π₁ ≤ typeCount M π₂ := by
  have h1 : ¬ (realizedTypes M).length ≤ 1 := fun hle ↦ by
    rw [secondMaxTypeCount_def, dite_eq_left hle] at hpos
    exact Nat.lt_irrefl 0 hpos
  let i₁ : Fin (realizedTypes M).length := ⟨(realizedTypes M).length - 2, by omega⟩
  let i₂ : Fin (realizedTypes M).length := ⟨(realizedTypes M).length - 1, by omega⟩
  have hne_idx : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]; omega
  have hne : (realizedTypes M)[i₁.1] ≠ (realizedTypes M)[i₂.1] := fun heq ↦
    hne_idx ((List.nodup_iff_injective_getElem.1 (nodup_realizedTypes M)) heq)
  have hc1 : typeCount M (realizedTypes M)[i₁.1] = secondMaxTypeCount M := by
    rw [secondMaxTypeCount_def, dite_eq_right h1]
  have hc2 : typeCount M (realizedTypes M)[i₂.1] = maxTypeCount M := by
    rw [maxTypeCount_def, dite_eq_right (by omega : (realizedTypes M).length ≠ 0)]
  exact ⟨(realizedTypes M)[i₁.1], (realizedTypes M)[i₂.1], hne, hc1, hc2, hc1 ▸ hpos,
    hc1 ▸ hc2 ▸ secondMaxTypeCount_le_maxTypeCount M⟩

theorem exists_max_secondMax_types {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) :
    ∃ π₂ : UnaryType τ, typeCount M π₂ = maxTypeCount M ∧
      secondMaxTypeCount M = (Finset.univ.erase π₂).sup (typeCount M) := by
  by_cases h0 : (realizedTypes M).length = 0
  · refine ⟨∅, ?_, ?_⟩
    · rw [maxTypeCount_def, dite_eq_left h0]
      by_contra hne
      have hm := (mem_realizedTypes_iff M ∅).2 (Nat.pos_of_ne_zero hne)
      rw [List.length_eq_zero_iff.1 h0] at hm
      simp at hm
    · rw [secondMaxTypeCount_def, dite_eq_left (by omega)]
      symm
      exact Nat.le_zero.1 <| Finset.sup_le fun π _ ↦ by
        change typeCount M π ≤ 0
        by_contra hne
        have hm := (mem_realizedTypes_iff M π).2 (by omega)
        rw [List.length_eq_zero_iff.1 h0] at hm
        simp at hm
  · let i₂ : Fin (realizedTypes M).length :=
      ⟨(realizedTypes M).length - 1, Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos⟩
    let π₂ := (realizedTypes M)[i₂.1]
    refine ⟨π₂, by rw [maxTypeCount_def, dite_eq_right h0], ?_⟩
    apply le_antisymm
    · rw [secondMaxTypeCount_def]
      split_ifs with h1
      · exact Nat.zero_le _
      · let i₁ : Fin (realizedTypes M).length := ⟨(realizedTypes M).length - 2, by omega⟩
        have hne_idx : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]; omega
        have hne : (realizedTypes M)[i₁.1] ≠ π₂ := fun heq ↦
          hne_idx ((List.nodup_iff_injective_getElem.1 (nodup_realizedTypes M)) heq)
        exact Finset.le_sup (f := typeCount M) (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)
    · refine Finset.sup_le fun π hπ ↦ ?_
      rcases Finset.mem_erase.1 hπ with ⟨hne, _⟩
      by_cases hp : typeCount M π = 0
      · simp [hp]
      · have hm : π ∈ realizedTypes M := (mem_realizedTypes_iff M π).2 (Nat.pos_of_ne_zero hp)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
        have hine : i ≠ (realizedTypes M).length - 1 := fun heq ↦ hne (by simp [π₂, i₂, heq])
        have hlt_last : i < (realizedTypes M).length - 1 := by omega
        have h1 : ¬ (realizedTypes M).length ≤ 1 := by omega
        rw [secondMaxTypeCount_def, dite_eq_right h1]
        by_cases heq2 : i = (realizedTypes M).length - 2
        · subst heq2; exact le_rfl
        · exact (List.pairwise_iff_getElem.1 (pairwise_realizedTypes M)) i
            ((realizedTypes M).length - 2) hi (by omega) (by omega)

end SortedTypeCounts

section RealizedSupportFormula

private lemma fv_neq {τ : Type*} (x y : ℕ) : (UnaryFormula.neq (τ := τ) x y).freeVars = {x, y} := by
  simp
private lemma fv_or {τ : Type*} (φ ψ : UnaryFormula τ) :
    (UnaryFormula.or φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by simp
private lemma fv_and {τ : Type*} (φ ψ : UnaryFormula τ) :
    (UnaryFormula.and φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by simp
private lemma fv_ex {τ : Type*} (x : ℕ) (φ : UnaryFormula τ) :
    (UnaryFormula.ex x φ).freeVars = φ.freeVars.erase x := by simp
private lemma fv_all {τ : Type*} (x : ℕ) (φ : UnaryFormula τ) :
    (UnaryFormula.all x φ).freeVars = φ.freeVars.erase x := by simp

private lemma ac_neq {τ : Type*} (x y : ℕ) : (UnaryFormula.neq (τ := τ) x y).atomCount = 1 := by
  simp
private lemma ac_or {τ : Type*} (φ ψ : UnaryFormula τ) :
    (UnaryFormula.or φ ψ).atomCount = φ.atomCount + ψ.atomCount := by simp
private lemma ac_and {τ : Type*} (φ ψ : UnaryFormula τ) :
    (UnaryFormula.and φ ψ).atomCount = φ.atomCount + ψ.atomCount := by simp
private lemma ac_ex {τ : Type*} (x : ℕ) (φ : UnaryFormula τ) :
    (UnaryFormula.ex x φ).atomCount = φ.atomCount := by simp
private lemma ac_all {τ : Type*} (x : ℕ) (φ : UnaryFormula τ) :
    (UnaryFormula.all x φ).atomCount = φ.atomCount := by simp

private lemma qc_and {τ : Type*} (φ ψ : UnaryFormula τ) :
    (UnaryFormula.and φ ψ).quantifierCount = φ.quantifierCount + ψ.quantifierCount := by simp
private lemma qc_ex {τ : Type*} (x : ℕ) (φ : UnaryFormula τ) :
    (UnaryFormula.ex x φ).quantifierCount = φ.quantifierCount + 1 := by simp
private lemma qc_all {τ : Type*} (x : ℕ) (φ : UnaryFormula τ) :
    (UnaryFormula.all x φ).quantifierCount = φ.quantifierCount + 1 := by simp

private lemma qr_and {τ : Type*} (φ ψ : UnaryFormula τ) :
    (UnaryFormula.and φ ψ).quantifierRank = max φ.quantifierRank ψ.quantifierRank := by simp
private lemma qr_ex {τ : Type*} (x : ℕ) (φ : UnaryFormula τ) :
    (UnaryFormula.ex x φ).quantifierRank = φ.quantifierRank + 1 := by simp
private lemma qr_all {τ : Type*} (x : ℕ) (φ : UnaryFormula τ) :
    (UnaryFormula.all x φ).quantifierRank = φ.quantifierRank + 1 := by simp

private lemma sz_all_eq {τ : Type*} :
    (UnaryFormula.all (τ := τ) 0 (.eq 0 0)).size = 2 := by simp

private lemma realize_eq_iff {τ M : Type*} (S : (unaryLang τ).Structure M)
    (s : Interp M) (x y : ℕ) :
    Realize S s (.eq x y) ↔ ∃ a b, s x = some a ∧ s y = some b ∧ a = b := Iff.rfl
private lemma realize_neq_iff {τ M : Type*} (S : (unaryLang τ).Structure M)
    (s : Interp M) (x y : ℕ) :
    Realize S s (.neq x y) ↔ ∃ a b, s x = some a ∧ s y = some b ∧ a ≠ b := Iff.rfl

private lemma sum_map_const {α : Type*} (L : List α) (f : α → ℕ) (c : ℕ)
    (hc : ∀ x ∈ L, f x = c) : (L.map f).sum = c * L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      hc a List.mem_cons_self, ih (fun x hx ↦ hc x (List.mem_cons_of_mem _ hx))]
    ring

private lemma bigOr_atomCount {τ : Type*} :
    ∀ (L : List (UnaryFormula τ)) (dflt : UnaryFormula τ), L ≠ [] →
      (UnaryFormula.bigOr L dflt).atomCount = (L.map UnaryFormula.atomCount).sum
  | [], _, hL => absurd rfl hL
  | [_], _, _ => by simp
  | _ :: ψ :: rest, dflt, _ => by
    simp [bigOr_atomCount (ψ :: rest) dflt (List.cons_ne_nil _ _)]

private lemma bigAnd_atomCount {τ : Type*} :
    ∀ (L : List (UnaryFormula τ)) (dflt : UnaryFormula τ), L ≠ [] →
      (UnaryFormula.bigAnd L dflt).atomCount = (L.map UnaryFormula.atomCount).sum
  | [], _, hL => absurd rfl hL
  | [_], _, _ => by simp
  | _ :: ψ :: rest, dflt, _ => by
    simp [bigAnd_atomCount (ψ :: rest) dflt (List.cons_ne_nil _ _)]

private lemma bigOr_quantifierCount {τ : Type*} :
    ∀ (L : List (UnaryFormula τ)) (dflt : UnaryFormula τ), L ≠ [] →
      (UnaryFormula.bigOr L dflt).quantifierCount =
        (L.map UnaryFormula.quantifierCount).sum
  | [], _, hL => absurd rfl hL
  | [_], _, _ => by simp
  | _ :: ψ :: rest, dflt, _ => by
    simp [bigOr_quantifierCount (ψ :: rest) dflt (List.cons_ne_nil _ _)]

private lemma bigAnd_quantifierCount {τ : Type*} :
    ∀ (L : List (UnaryFormula τ)) (dflt : UnaryFormula τ), L ≠ [] →
      (UnaryFormula.bigAnd L dflt).quantifierCount =
        (L.map UnaryFormula.quantifierCount).sum
  | [], _, hL => absurd rfl hL
  | [_], _, _ => by simp
  | _ :: ψ :: rest, dflt, _ => by
    simp [bigAnd_quantifierCount (ψ :: rest) dflt (List.cons_ne_nil _ _)]

private lemma bigOr_ind_ne {τ : Type*} (P : UnaryFormula τ → Prop)
    (hOr : ∀ φ ψ, P φ → P ψ → P (.or φ ψ)) :
    ∀ (L : List (UnaryFormula τ)) (dflt : UnaryFormula τ),
      L ≠ [] → (∀ φ ∈ L, P φ) → P (UnaryFormula.bigOr L dflt)
  | [], _, hL, _ => absurd rfl hL
  | [φ], _, _, hL => hL φ (by simp)
  | φ :: ψ :: rest, dflt, _, hL =>
    hOr _ _ (hL φ (by simp))
      (bigOr_ind_ne P hOr (ψ :: rest) dflt (List.cons_ne_nil _ _)
        (fun χ hχ ↦ hL χ (by simp [hχ])))

private lemma bigAnd_ind_ne {τ : Type*} (P : UnaryFormula τ → Prop)
    (hAnd : ∀ φ ψ, P φ → P ψ → P (.and φ ψ)) :
    ∀ (L : List (UnaryFormula τ)) (dflt : UnaryFormula τ),
      L ≠ [] → (∀ φ ∈ L, P φ) → P (UnaryFormula.bigAnd L dflt)
  | [], _, hL, _ => absurd rfl hL
  | [φ], _, _, hL => hL φ (by simp)
  | φ :: ψ :: rest, dflt, _, hL =>
    hAnd _ _ (hL φ (by simp))
      (bigAnd_ind_ne P hAnd (ψ :: rest) dflt (List.cons_ne_nil _ _)
        (fun χ hχ ↦ hL χ (by simp [hχ])))

private lemma isQF_bigOr {τ : Type*} {L : List (UnaryFormula τ)} {dflt : UnaryFormula τ}
    (hL : L ≠ []) (h : ∀ φ ∈ L, φ.IsQF) : (UnaryFormula.bigOr L dflt).IsQF :=
  bigOr_ind_ne UnaryFormula.IsQF (fun _ _ h₁ h₂ ↦ ⟨h₁, h₂⟩) L dflt hL h

private lemma isQF_bigAnd {τ : Type*} {L : List (UnaryFormula τ)} {dflt : UnaryFormula τ}
    (hL : L ≠ []) (h : ∀ φ ∈ L, φ.IsQF) : (UnaryFormula.bigAnd L dflt).IsQF :=
  bigAnd_ind_ne UnaryFormula.IsQF (fun _ _ h₁ h₂ ↦ ⟨h₁, h₂⟩) L dflt hL h

private lemma freeVars_bigOr_subset {τ : Type*} {S : Finset ℕ}
    {L : List (UnaryFormula τ)} {dflt : UnaryFormula τ}
    (hL : L ≠ []) (h : ∀ φ ∈ L, φ.freeVars ⊆ S) : (UnaryFormula.bigOr L dflt).freeVars ⊆ S :=
  bigOr_ind_ne (fun φ ↦ φ.freeVars ⊆ S) (fun _ _ ↦ Finset.union_subset) L dflt hL h

private lemma freeVars_bigAnd_subset {τ : Type*} {S : Finset ℕ}
    {L : List (UnaryFormula τ)} {dflt : UnaryFormula τ}
    (hL : L ≠ []) (h : ∀ φ ∈ L, φ.freeVars ⊆ S) : (UnaryFormula.bigAnd L dflt).freeVars ⊆ S :=
  bigAnd_ind_ne (fun φ ↦ φ.freeVars ⊆ S) (fun _ _ ↦ Finset.union_subset) L dflt hL h

private lemma freeVars_typeFormula_subset_of_mem {τ : Type*} [Fintype τ] [DecidableEq τ]
    {S : Finset ℕ} (π : UnaryType τ) {x : ℕ} (hx : x ∈ S) :
    (typeFormula π x).freeVars ⊆ S :=
  (freeVars_typeFormula_subset π x).trans (Finset.singleton_subset_iff.2 hx)

private lemma atomCount_typeFormula {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    (π : UnaryType τ) (x : ℕ) : (typeFormula π x).atomCount = Fintype.card τ := by
  have hne : ((Finset.univ : Finset τ).toList.map fun P ↦
      if P ∈ π then UnaryFormula.pred P x else UnaryFormula.npred P x) ≠ [] := by
    simp [Finset.univ_nonempty.ne_empty]
  rw [typeFormula_def, bigAnd_atomCount _ (.eq x x) hne, List.map_map,
    sum_map_const _ _ 1 (fun P _ ↦ by dsimp; split_ifs <;> simp)]
  simp

private lemma quantifierCount_typeFormula {τ : Type*} [Fintype τ] [DecidableEq τ]
    (π : UnaryType τ) (x : ℕ) : (typeFormula π x).quantifierCount = 0 :=
  (UnaryFormula.isQF_iff_quantifierCount_eq_zero _).1 (isQF_typeFormula π x)

private lemma realize_neg_typeFormula {τ M : Type*} [Fintype τ] [DecidableEq τ]
    (S : (unaryLang τ).Structure M) (π : UnaryType τ) {x : ℕ} {s : Interp M} {a : M}
    (hx : s x = some a) : Realize S s (typeFormula π x).neg ↔ typeOf S a ≠ π := by
  have hdom : (↑(typeFormula π x).freeVars : Set ℕ) ⊆ s.dom := fun y hy ↦ by
    have hyx : y = x := Finset.mem_singleton.1 (freeVars_typeFormula_subset π x hy)
    subst hyx; simp [Interp.mem_dom_iff, hx]
  rw [realize_neg_iff S (typeFormula π x) hdom, realize_typeFormula S π hx]

/-- Sentence `⋀_{π ∈ T} ∃ x, π(x) ∧ ∀ x, ⋁_{π ∈ T} π(x)` stating `M'` realizes precisely `T`. -/
def realizedSupportFormula {τ : Type*} [Fintype τ] [DecidableEq τ]
    (T : List (UnaryType τ)) : UnaryFormula τ :=
  .and
    (UnaryFormula.bigAnd (T.map fun π ↦ UnaryFormula.ex 0 (typeFormula π 0)) (.eq 0 0))
    (.all 0 (UnaryFormula.bigOr (T.map fun π ↦ typeFormula π 0) (.eq 0 0)))

lemma realizedSupportFormula_def {τ : Type*} [Fintype τ] [DecidableEq τ]
    (T : List (UnaryType τ)) :
    realizedSupportFormula T =
      .and
        (UnaryFormula.bigAnd (T.map fun π ↦ UnaryFormula.ex 0 (typeFormula π 0)) (.eq 0 0))
        (.all 0 (UnaryFormula.bigOr (T.map fun π ↦ typeFormula π 0) (.eq 0 0))) := rfl

private lemma erase_subset_singleton {s : Finset ℕ} {x : ℕ} (h : s ⊆ {x}) :
    s.erase x = ∅ :=
  Finset.eq_empty_iff_forall_notMem.2 fun _ hy ↦
    (Finset.mem_erase.1 hy).1 (Finset.mem_singleton.1 (h (Finset.mem_erase.1 hy).2))

theorem isSentence_realizedSupportFormula {τ : Type*} [Fintype τ] [DecidableEq τ]
    {T : List (UnaryType τ)} (hT : T ≠ []) : (realizedSupportFormula T).IsSentence := by
  have hmap1 : T.map (fun π ↦ UnaryFormula.ex 0 (typeFormula π 0)) ≠ [] := by simp [hT]
  have hmap2 : T.map (fun π ↦ typeFormula π 0) ≠ [] := by simp [hT]
  rw [UnaryFormula.isSentence_def, realizedSupportFormula_def, fv_and]
  have h1 : (UnaryFormula.bigAnd (T.map fun π ↦ UnaryFormula.ex 0 (typeFormula π 0))
      (.eq 0 0)).freeVars = ∅ := by
    rw [← Finset.subset_empty]
    refine freeVars_bigAnd_subset hmap1 fun φ hφ ↦ ?_
    rcases List.mem_map.1 hφ with ⟨π, _, rfl⟩
    rw [fv_ex, erase_subset_singleton (freeVars_typeFormula_subset π 0)]
  have h2 : (UnaryFormula.bigOr (T.map fun π ↦ typeFormula π 0) (.eq 0 0)).freeVars ⊆ {0} := by
    refine freeVars_bigOr_subset hmap2 fun φ hφ ↦ ?_
    rcases List.mem_map.1 hφ with ⟨π, _, rfl⟩
    exact freeVars_typeFormula_subset π 0
  rw [h1, Finset.empty_union, fv_all, erase_subset_singleton h2]

theorem quantifierRank_realizedSupportFormula {τ : Type*} [Fintype τ] [DecidableEq τ]
    {T : List (UnaryType τ)} (hT : T ≠ []) :
    (realizedSupportFormula T).quantifierRank = 1 := by
  have hmap1 : T.map (fun π ↦ UnaryFormula.ex 0 (typeFormula π 0)) ≠ [] := by simp [hT]
  have hmap2 : T.map (fun π ↦ typeFormula π 0) ≠ [] := by simp [hT]
  rw [realizedSupportFormula_def, qr_and]
  have h1 : (UnaryFormula.bigAnd (T.map fun π ↦ UnaryFormula.ex 0 (typeFormula π 0))
      (.eq 0 0)).quantifierRank = 1 :=
    bigAnd_ind_ne (fun φ ↦ φ.quantifierRank = 1) (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]) _ _ hmap1
      fun φ hφ ↦ by rcases List.mem_map.1 hφ with ⟨π, _, rfl⟩; simp
  have h2 : (UnaryFormula.bigOr (T.map fun π ↦ typeFormula π 0) (.eq 0 0)).quantifierRank = 0 :=
    bigOr_ind_ne (fun φ ↦ φ.quantifierRank = 0) (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]) _ _ hmap2
      fun φ hφ ↦ by rcases List.mem_map.1 hφ with ⟨π, _, rfl⟩; simp
  rw [h1, qr_all, h2]
  rfl

theorem atomCount_realizedSupportFormula {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {T : List (UnaryType τ)} (hT : T ≠ []) :
    (realizedSupportFormula T).atomCount = 2 * Fintype.card τ * T.length := by
  have hmap1 : T.map (fun π ↦ UnaryFormula.ex 0 (typeFormula π 0)) ≠ [] := by simp [hT]
  have hmap2 : T.map (fun π ↦ typeFormula π 0) ≠ [] := by simp [hT]
  rw [realizedSupportFormula_def, ac_and, bigAnd_atomCount _ _ hmap1, ac_all,
    bigOr_atomCount _ _ hmap2, List.map_map, List.map_map,
    sum_map_const _ _ (Fintype.card τ) (fun π _ ↦ by dsimp; rw [atomCount_typeFormula]),
    sum_map_const _ _ (Fintype.card τ) (fun π _ ↦ by dsimp; rw [atomCount_typeFormula])]
  ring

theorem quantifierCount_realizedSupportFormula {τ : Type*} [Fintype τ] [DecidableEq τ]
    {T : List (UnaryType τ)} (hT : T ≠ []) :
    (realizedSupportFormula T).quantifierCount = T.length + 1 := by
  have hmap1 : T.map (fun π ↦ UnaryFormula.ex 0 (typeFormula π 0)) ≠ [] := by simp [hT]
  have hmap2 : T.map (fun π ↦ typeFormula π 0) ≠ [] := by simp [hT]
  rw [realizedSupportFormula_def, qc_and, bigAnd_quantifierCount _ _ hmap1, qc_all,
    bigOr_quantifierCount _ _ hmap2, List.map_map, List.map_map,
    sum_map_const _ _ 1 (fun π _ ↦ by dsimp; rw [quantifierCount_typeFormula]),
    sum_map_const _ _ 0 (fun π _ ↦ by dsimp; rw [quantifierCount_typeFormula])]
  ring

theorem size_realizedSupportFormula {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {T : List (UnaryType τ)} (hT : T ≠ []) :
    (realizedSupportFormula T).size = 4 * Fintype.card τ * T.length + T.length := by
  rw [UnaryFormula.size_eq_two_mul_atomCount_add_quantifierCount_sub_one,
    atomCount_realizedSupportFormula hT, quantifierCount_realizedSupportFormula hT,
    ← Nat.add_assoc, Nat.add_sub_cancel]
  ring

theorem satSentence_realizedSupportFormula_iff {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M' : UnaryModel τ n) {T : List (UnaryType τ)} (hT : T ≠ []) :
    SatSentence M' (realizedSupportFormula T) ↔ ∀ π : UnaryType τ, 0 < typeCount M' π ↔ π ∈ T := by
  have hmap1 : T.map (fun π ↦ UnaryFormula.ex 0 (typeFormula π 0)) ≠ [] := by simp [hT]
  have hmap2 : T.map (fun π ↦ typeFormula π 0) ≠ [] := by simp [hT]
  rw [satSentence_def, realizedSupportFormula_def, realize_and,
    realize_bigAnd _ _ _ _ hmap1, realize_all]
  simp_rw [realize_bigOr _ _ _ _ hmap2]
  constructor
  · rintro ⟨hex, hall⟩ π
    constructor
    · intro hpos
      obtain ⟨a, ha⟩ := (typeCount_pos_iff M' π).1 hpos
      obtain ⟨φ, hφ, hsat⟩ := hall a
      rcases List.mem_map.1 hφ with ⟨π', hπ', rfl⟩
      rw [realize_typeFormula M' π' (Interp.update_self _ _ _), ha] at hsat
      exact hsat ▸ hπ'
    · intro hmem
      obtain ⟨a, ha⟩ := (realize_ex M' emptyInterp 0 _).1 (hex _ (List.mem_map.2 ⟨π, hmem, rfl⟩))
      rw [realize_typeFormula M' π (Interp.update_self _ _ _)] at ha
      exact (typeCount_pos_iff M' π).2 ⟨a, ha⟩
  · intro hiff
    refine ⟨?_, fun a ↦ ?_⟩
    · intro φ hφ
      rcases List.mem_map.1 hφ with ⟨π, hπ, rfl⟩
      obtain ⟨a, ha⟩ := (typeCount_pos_iff M' π).1 ((hiff π).2 hπ)
      exact (realize_ex M' emptyInterp 0 _).2
        ⟨a, (realize_typeFormula M' π (Interp.update_self _ _ _)).2 ha⟩
    · have hmem : typeOf M' a ∈ T := (hiff (typeOf M' a)).1 ((typeCount_pos_iff M' _).2 ⟨a, rfl⟩)
      exact ⟨typeFormula (typeOf M' a) 0, List.mem_map.2 ⟨_, hmem, rfl⟩,
        (realize_typeFormula M' (typeOf M' a) (Interp.update_self _ _ _)).2 rfl⟩

end RealizedSupportFormula

section LowerBoundFormula

/-- Prefix `∀ x_1 ... ∀ x_k` binding variables `1, ..., k`. -/
def allFromOne {τ : Type*} : ℕ → UnaryFormula τ → UnaryFormula τ
  | 0, φ => φ
  | k + 1, φ => .all (k + 1) (allFromOne k φ)

private lemma freeVars_allFromOne {τ : Type*} : ∀ (k : ℕ) (φ : UnaryFormula τ),
    (allFromOne k φ).freeVars = φ.freeVars \ Finset.Icc 1 k
  | 0, φ => by simp [allFromOne]
  | k + 1, φ => by
    rw [allFromOne, fv_all, freeVars_allFromOne k φ]
    ext x
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_Icc]
    exact ⟨fun ⟨hn, hm, hc⟩ ↦ ⟨hm, fun ⟨a, b⟩ ↦ hc ⟨a, by omega⟩⟩,
      fun ⟨hm, hc⟩ ↦ ⟨fun heq ↦ hc ⟨by omega, by omega⟩, hm, fun ⟨a, b⟩ ↦ hc ⟨a, by omega⟩⟩⟩

private lemma quantifierRank_allFromOne {τ : Type*} : ∀ (k : ℕ) (φ : UnaryFormula τ),
    (allFromOne k φ).quantifierRank = φ.quantifierRank + k
  | 0, φ => rfl
  | k + 1, φ => by rw [allFromOne, qr_all, quantifierRank_allFromOne k φ]; omega

private lemma quantifierCount_allFromOne {τ : Type*} : ∀ (k : ℕ) (φ : UnaryFormula τ),
    (allFromOne k φ).quantifierCount = φ.quantifierCount + k
  | 0, φ => rfl
  | k + 1, φ => by rw [allFromOne, qc_all, quantifierCount_allFromOne k φ]; omega

private lemma atomCount_allFromOne {τ : Type*} : ∀ (k : ℕ) (φ : UnaryFormula τ),
    (allFromOne k φ).atomCount = φ.atomCount
  | 0, φ => rfl
  | k + 1, φ => by rw [allFromOne, ac_all, atomCount_allFromOne k φ]

private def updateFromOne {M : Type*} {k : ℕ} (s : Interp M) (f : Fin k → M) : Interp M :=
  fun x ↦ if _ : 1 ≤ x ∧ x ≤ k then some (f ⟨x - 1, by omega⟩) else s x

private lemma updateFromOne_snoc {M : Type*} {k : ℕ} (s : Interp M) (f : Fin k → M) (a : M) :
    updateFromOne (s.update (k + 1) a) f = updateFromOne s (Fin.snoc f a) := by
  funext x
  dsimp only [updateFromOne]
  by_cases hx : 1 ≤ x ∧ x ≤ k
  · have hx1 : 1 ≤ x ∧ x ≤ k + 1 := ⟨hx.1, by omega⟩
    rw [dite_eq_left hx, dite_eq_left hx1]
    congr 1
    have hi : (⟨x - 1, by omega⟩ : Fin (k + 1)) = (⟨x - 1, by omega⟩ : Fin k).castSucc := rfl
    rw [hi, Fin.snoc_castSucc]
  · by_cases hxeq : x = k + 1
    · subst hxeq
      have hx1 : 1 ≤ k + 1 ∧ k + 1 ≤ k + 1 := ⟨by omega, le_rfl⟩
      rw [dite_eq_right hx, dite_eq_left hx1, Interp.update_self]
      congr 1
      have heq : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := by ext; simp
      rw [heq, Fin.snoc_last]
    · have hx1 : ¬ (1 ≤ x ∧ x ≤ k + 1) := by omega
      rw [dite_eq_right hx, dite_eq_right hx1, Interp.update_of_ne _ hxeq]

private lemma realize_allFromOne {τ M : Type*} (S : (unaryLang τ).Structure M)
    (φ : UnaryFormula τ) : ∀ (k : ℕ) (s : Interp M),
      Realize S s (allFromOne k φ) ↔ ∀ f : Fin k → M, Realize S (updateFromOne s f) φ
  | 0, s => by
    have hupd : ∀ f : Fin 0 → M, updateFromOne s f = s := fun _ ↦ by
      funext x; dsimp only [updateFromOne]
      rw [dite_eq_right (by omega : ¬ (1 ≤ x ∧ x ≤ 0))]
    simp only [allFromOne, hupd]
    exact ⟨fun h _ ↦ h, fun h ↦ h Fin.elim0⟩
  | k + 1, s => by
    simp only [allFromOne, realize_all, realize_allFromOne S φ k, updateFromOne_snoc]
    exact ⟨fun h g ↦ by simpa [Fin.snoc_init_self] using h (g (Fin.last k)) (Fin.init g),
      fun h a f ↦ h (Fin.snoc f a)⟩

private lemma foldr_max_mem : ∀ {m : List ℕ}, m ≠ [] → m.foldr max 0 ∈ m
  | [], hm => absurd rfl hm
  | [a], _ => by simp
  | a :: b :: t', _ => by
    change max a ((b :: t').foldr max 0) ∈ a :: b :: t'
    rcases max_choice a ((b :: t').foldr max 0) with h | h
    · rw [h]; exact List.mem_cons_self
    · rw [h]; exact List.mem_cons_of_mem _ (foldr_max_mem (List.cons_ne_nil _ _))

private lemma le_foldr_max {m : List ℕ} : ∀ {c : ℕ}, c ∈ m → c ≤ m.foldr max 0 := by
  induction m with
  | nil => intro c hc; simp at hc
  | cons a t ih =>
    intro c hc
    simp only [List.mem_cons, List.foldr_cons] at hc ⊢
    rcases hc with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

/-- Fuel-indexed recursive core for `psiLowerAux`. -/
def psiLowerStep {τ : Type*} [Fintype τ] [DecidableEq τ]
    (pairs : List (UnaryType τ × ℕ)) (m_r : ℕ) : ℕ → ℕ → UnaryFormula τ
  | 0, _ =>
    let eqMr := pairs.filter (fun p ↦ p.2 = m_r)
    .and (.neq 0 (m_r - 1))
      (UnaryFormula.bigOr (eqMr.map fun p ↦ .and (typeFormula p.1 1) (typeFormula p.1 0))
        (.eq 0 0))
  | fuel + 1, i =>
    let eqI := pairs.filter (fun p ↦ p.2 = i)
    let next := psiLowerStep pairs m_r fuel (i + 1)
    if eqI = [] then .and (.neq 0 (i - 1)) next
    else .and (.neq 0 (i - 1))
      (.or (UnaryFormula.bigOr (eqI.map fun p ↦ .and (typeFormula p.1 1) (typeFormula p.1 0))
        (.eq 0 0)) next)

/-- Recursive subformula `ψ_i` for parallel lower-bound counting from `i` up to `m_r`. -/
def psiLowerAux {τ : Type*} [Fintype τ] [DecidableEq τ]
    (pairs : List (UnaryType τ × ℕ)) (m_r i : ℕ) : UnaryFormula τ :=
  psiLowerStep pairs m_r (m_r - i) i

/-- Helper `ψ_1` handling types with multiplicity `1` on top of `ψ_2`. -/
def psiLowerOne {τ : Type*} [Fintype τ] [DecidableEq τ]
    (pairs : List (UnaryType τ × ℕ)) (m_r : ℕ) : UnaryFormula τ :=
  let eq1 := pairs.filter (fun p ↦ p.2 = 1)
  let psi2 := psiLowerAux pairs m_r 2
  if eq1 = [] then psi2
  else .or (UnaryFormula.bigOr (eq1.map fun p ↦ typeFormula p.1 1) (.eq 0 0)) psi2

/-- Body of `φ(T, m)` before wrapping universal/existential quantifiers (for `2 ≤ m_r`). -/
def psiLowerBody {τ : Type*} [Fintype τ] [DecidableEq τ]
    (T : List (UnaryType τ)) (m : List ℕ) : UnaryFormula τ :=
  let m_r := m.foldr max 0
  let psi1 := psiLowerOne (T.zip m) m_r
  let ignored := T.drop m.length
  if ignored = [] then psi1
  else .or (UnaryFormula.bigOr (ignored.map fun π ↦ typeFormula π 1) (.eq 0 0)) psi1

/-- Parallel linear-size lower-bound sentence `φ(T, m)` checking `∀ i ≤ r, m_i ≤ |π_i|_M`.
Returns `∀ x, x = x` when `max m ≤ 1`. -/
def phiLower {τ : Type*} [Fintype τ] [DecidableEq τ]
    (T : List (UnaryType τ)) (m : List ℕ) : UnaryFormula τ :=
  let m_r := m.foldr max 0
  if m_r ≤ 1 then .all 0 (.eq 0 0)
  else allFromOne (m_r - 1) (.ex 0 (psiLowerBody T m))

lemma phiLower_def {τ : Type*} [Fintype τ] [DecidableEq τ]
    (T : List (UnaryType τ)) (m : List ℕ) :
    phiLower T m = if m.foldr max 0 ≤ 1 then .all 0 (.eq 0 0)
      else allFromOne (m.foldr max 0 - 1) (.ex 0 (psiLowerBody T m)) := rfl

private lemma isQF_psiLowerStep {τ : Type*} [Fintype τ] [DecidableEq τ]
    (pairs : List (UnaryType τ × ℕ)) (m_r : ℕ) :
    ∀ (fuel i : ℕ), (psiLowerStep pairs m_r fuel i).IsQF
  | 0, _ => by
    dsimp only [psiLowerStep]
    refine ⟨by simp, ?_⟩
    by_cases he : pairs.filter (fun p ↦ p.2 = m_r) = []
    · simp [he]
    · refine isQF_bigOr (mt List.map_eq_nil_iff.1 he) fun φ hφ ↦ ?_
      rcases List.mem_map.1 hφ with ⟨p, _, rfl⟩
      exact ⟨isQF_typeFormula p.1 1, isQF_typeFormula p.1 0⟩
  | fuel + 1, i => by
    dsimp only [psiLowerStep]
    have ih := isQF_psiLowerStep pairs m_r fuel (i + 1)
    split_ifs with he
    · exact ⟨by simp, ih⟩
    · refine ⟨by simp, ⟨isQF_bigOr (mt List.map_eq_nil_iff.1 he) fun φ hφ ↦ ?_, ih⟩⟩
      rcases List.mem_map.1 hφ with ⟨p, _, rfl⟩
      exact ⟨isQF_typeFormula p.1 1, isQF_typeFormula p.1 0⟩

private lemma isQF_psiLowerBody {τ : Type*} [Fintype τ] [DecidableEq τ]
    (T : List (UnaryType τ)) (m : List ℕ) : (psiLowerBody T m).IsQF := by
  have h1 : (psiLowerOne (T.zip m) (m.foldr max 0)).IsQF := by
    dsimp only [psiLowerOne]
    have h2 : (psiLowerAux (T.zip m) (m.foldr max 0) 2).IsQF := isQF_psiLowerStep _ _ _ _
    split_ifs with he1
    · exact h2
    · refine ⟨isQF_bigOr (mt List.map_eq_nil_iff.1 he1) fun φ hφ ↦ ?_, h2⟩
      rcases List.mem_map.1 hφ with ⟨p, _, rfl⟩; exact isQF_typeFormula p.1 1
  dsimp only [psiLowerBody]
  split_ifs with hign
  · exact h1
  · refine ⟨isQF_bigOr (mt List.map_eq_nil_iff.1 hign) fun φ hφ ↦ ?_, h1⟩
    rcases List.mem_map.1 hφ with ⟨π, _, rfl⟩; exact isQF_typeFormula π 1

private lemma freeVars_psiLowerStep_subset {τ : Type*} [Fintype τ] [DecidableEq τ]
    (pairs : List (UnaryType τ × ℕ)) {m_r : ℕ} (hmr : 2 ≤ m_r) :
    ∀ (fuel i : ℕ), 2 ≤ i → i + fuel = m_r →
      (psiLowerStep pairs m_r fuel i).freeVars ⊆ insert 0 (Finset.Icc 1 (m_r - 1))
  | 0, _, _, _ => by
    dsimp only [psiLowerStep]; rw [fv_and]
    refine Finset.union_subset ?_ ?_
    · rw [fv_neq]
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton.1 hx']
        exact Finset.mem_insert_of_mem (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    · by_cases he : pairs.filter (fun p ↦ p.2 = m_r) = []
      · simp [he]
      · refine freeVars_bigOr_subset (mt List.map_eq_nil_iff.1 he) fun φ hφ ↦ ?_
        rcases List.mem_map.1 hφ with ⟨p, _, rfl⟩
        rw [fv_and]
        exact Finset.union_subset
          (freeVars_typeFormula_subset_of_mem p.1
            (Finset.mem_insert_of_mem (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)))
          (freeVars_typeFormula_subset_of_mem p.1 (Finset.mem_insert_self _ _))
  | fuel + 1, i, hi, hsum => by
    dsimp only [psiLowerStep]
    have ih := freeVars_psiLowerStep_subset pairs hmr fuel (i + 1) (by omega) (by omega)
    have hneq_sub : (UnaryFormula.neq (τ := τ) 0 (i - 1)).freeVars ⊆
        insert 0 (Finset.Icc 1 (m_r - 1)) := by
      rw [fv_neq]
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton.1 hx']
        exact Finset.mem_insert_of_mem (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    split_ifs with he
    · rw [fv_and]; exact Finset.union_subset hneq_sub ih
    · rw [fv_and, fv_or]
      refine Finset.union_subset hneq_sub (Finset.union_subset ?_ ih)
      refine freeVars_bigOr_subset (mt List.map_eq_nil_iff.1 he) fun φ hφ ↦ ?_
      rcases List.mem_map.1 hφ with ⟨p, _, rfl⟩
      rw [fv_and]
      exact Finset.union_subset
        (freeVars_typeFormula_subset_of_mem p.1
          (Finset.mem_insert_of_mem (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)))
        (freeVars_typeFormula_subset_of_mem p.1 (Finset.mem_insert_self _ _))

private lemma freeVars_psiLowerBody_subset {τ : Type*} [Fintype τ] [DecidableEq τ]
    (T : List (UnaryType τ)) (m : List ℕ) (hmr : 2 ≤ m.foldr max 0) :
    (psiLowerBody T m).freeVars ⊆ insert 0 (Finset.Icc 1 (m.foldr max 0 - 1)) := by
  have h1mem : 1 ∈ insert 0 (Finset.Icc 1 (m.foldr max 0 - 1)) :=
    Finset.mem_insert_of_mem (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
  have h1 : (psiLowerOne (T.zip m) (m.foldr max 0)).freeVars ⊆
      insert 0 (Finset.Icc 1 (m.foldr max 0 - 1)) := by
    dsimp only [psiLowerOne]
    have h2 : (psiLowerAux (T.zip m) (m.foldr max 0) 2).freeVars ⊆
        insert 0 (Finset.Icc 1 (m.foldr max 0 - 1)) := by
      rw [psiLowerAux]
      exact freeVars_psiLowerStep_subset (T.zip m) hmr (m.foldr max 0 - 2) 2 le_rfl (by omega)
    split_ifs with he1
    · exact h2
    · rw [fv_or]
      refine Finset.union_subset (freeVars_bigOr_subset (mt List.map_eq_nil_iff.1 he1)
        fun φ hφ ↦ ?_) h2
      rcases List.mem_map.1 hφ with ⟨p, _, rfl⟩
      exact freeVars_typeFormula_subset_of_mem p.1 h1mem
  dsimp only [psiLowerBody]
  split_ifs with hign
  · exact h1
  · rw [fv_or]
    refine Finset.union_subset (freeVars_bigOr_subset (mt List.map_eq_nil_iff.1 hign)
      fun φ hφ ↦ ?_) h1
    rcases List.mem_map.1 hφ with ⟨π, _, rfl⟩
    exact freeVars_typeFormula_subset_of_mem π h1mem

theorem isSentence_phiLower {τ : Type*} [Fintype τ] [DecidableEq τ]
    (T : List (UnaryType τ)) (m : List ℕ) : (phiLower T m).IsSentence := by
  rw [UnaryFormula.isSentence_def, phiLower_def]
  split_ifs with hle
  · simp
  · rw [freeVars_allFromOne, fv_ex, Finset.sdiff_eq_empty_iff_subset]
    have hsub := freeVars_psiLowerBody_subset T m (by omega)
    intro x hx
    rcases Finset.mem_erase.1 hx with ⟨hx0, hmem⟩
    rcases Finset.mem_insert.1 (hsub hmem) with rfl | hx1
    · exact absurd rfl hx0
    · exact hx1

theorem quantifierRank_phiLower_le {τ : Type*} [Fintype τ] [DecidableEq τ]
    (T : List (UnaryType τ)) (m : List ℕ) :
    (phiLower T m).quantifierRank ≤ max 1 (m.foldr max 0) := by
  rw [phiLower_def]
  split_ifs with hle
  · simp
  · rw [quantifierRank_allFromOne, qr_ex,
      (UnaryFormula.isQF_iff_quantifierRank_eq_zero _).1 (isQF_psiLowerBody T m), zero_add]
    omega

theorem quantifierRank_phiLower_le_of_pos {τ : Type*} [Fintype τ] [DecidableEq τ]
    (T : List (UnaryType τ)) {m : List ℕ} (hm : m ≠ []) (hpos : ∀ c ∈ m, 1 ≤ c) :
    (phiLower T m).quantifierRank ≤ m.foldr max 0 :=
  (quantifierRank_phiLower_le T m).trans (by have := hpos _ (foldr_max_mem hm); omega)

private lemma atomCount_psiLowerStep {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    (pairs : List (UnaryType τ × ℕ)) {m_r : ℕ}
    (hle : ∀ p ∈ pairs, p.2 ≤ m_r) (hex : ∃ p ∈ pairs, p.2 = m_r) :
    ∀ (fuel i : ℕ), i + fuel = m_r →
      (psiLowerStep pairs m_r fuel i).atomCount =
        (fuel + 1) + 2 * Fintype.card τ * (pairs.filter (fun p ↦ decide (i ≤ p.2))).length
  | 0, i, hsum => by
    have himr : i = m_r := by omega
    subst himr; dsimp only [psiLowerStep]
    have hfilt_eq : pairs.filter (fun p ↦ decide (i ≤ p.2)) = pairs.filter (fun p ↦ p.2 = i) :=
      List.filter_congr fun p hp ↦ by have := hle p hp; simp only [decide_eq_decide]; omega
    have hne : pairs.filter (fun p ↦ p.2 = i) ≠ [] := by
      obtain ⟨p, hp, hpeq⟩ := hex
      exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hp, by simpa using hpeq⟩)
    rw [ac_and, ac_neq, bigOr_atomCount _ _ (mt List.map_eq_nil_iff.1 hne), List.map_map,
      hfilt_eq, sum_map_const _ _ (2 * Fintype.card τ) (fun p _ ↦ by
        dsimp; rw [atomCount_typeFormula, atomCount_typeFormula, two_mul]), zero_add]
  | fuel + 1, i, hsum => by
    dsimp only [psiLowerStep]
    have ih := atomCount_psiLowerStep pairs hle hex fuel (i + 1) (by omega)
    split_ifs with he
    · have hfilt_eq : pairs.filter (fun p ↦ decide (i ≤ p.2)) =
          pairs.filter (fun p ↦ decide (i + 1 ≤ p.2)) :=
        List.filter_congr fun p hp ↦ by
          have hne_p : p.2 ≠ i := fun heq ↦ by
            have hm : p ∈ pairs.filter (fun p ↦ p.2 = i) := by
              rw [List.mem_filter]; exact ⟨hp, by simpa using heq⟩
            rw [he] at hm; simp at hm
          simp only [decide_eq_decide]; omega
      rw [ac_and, ac_neq, ih, hfilt_eq]; omega
    · have hpart : (pairs.filter (fun p ↦ decide (i ≤ p.2))).length =
          (pairs.filter (fun p ↦ p.2 = i)).length +
            (pairs.filter (fun p ↦ decide (i + 1 ≤ p.2))).length := by
        clear ih he hsum hex hle
        induction pairs with
        | nil => simp
        | cons p ps ihp =>
          simp only [List.filter_cons, decide_eq_true_eq]
          by_cases h1 : p.2 = i <;> by_cases h2 : i ≤ p.2 <;> by_cases h3 : i + 1 ≤ p.2 <;>
            simp [h1, h2, h3] at ihp ⊢ <;> omega
      rw [ac_and, ac_neq, ac_or, bigOr_atomCount _ _ (mt List.map_eq_nil_iff.1 he),
        List.map_map, ih, hpart, sum_map_const _ _ (2 * Fintype.card τ) (fun p _ ↦ by
          dsimp; rw [atomCount_typeFormula, atomCount_typeFormula, two_mul]), mul_add]
      omega

theorem size_phiLower_le {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {T : List (UnaryType τ)} (hT : T ≠ []) {m : List ℕ} (hm : m ≠ [])
    (hlen : m.length ≤ T.length) (hpos : ∀ c ∈ m, 1 ≤ c) :
    (phiLower T m).size ≤ 3 * m.foldr max 0 + 4 * Fintype.card τ * T.length - 3 := by
  have hk : 1 ≤ Fintype.card τ := Fintype.card_pos
  have hl : 1 ≤ T.length := List.length_pos_of_ne_nil hT
  have h4 : 4 ≤ 4 * Fintype.card τ * T.length :=
    calc 4 = 4 * 1 * 1 := by norm_num
      _ ≤ 4 * Fintype.card τ * T.length := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hk) hl
  have h1 : 1 ≤ m.foldr max 0 := hpos _ (foldr_max_mem hm)
  rw [phiLower_def]
  split_ifs with hle1
  · rw [sz_all_eq]; omega
  · have hmr2 : 2 ≤ m.foldr max 0 := by omega
    have hzip : (T.zip m).length = m.length := by simp [Nat.min_eq_right hlen]
    have hle_p : ∀ p ∈ T.zip m, p.2 ≤ m.foldr max 0 := fun p hp ↦
      le_foldr_max (List.of_mem_zip hp).2
    have hex_p : ∃ p ∈ T.zip m, p.2 = m.foldr max 0 := by
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 (foldr_max_mem hm)
      refine ⟨(T.zip m)[i]'(by omega), List.getElem_mem (by omega), ?_⟩
      simp [List.getElem_zip, heq]
    have hatom2 : (psiLowerAux (T.zip m) (m.foldr max 0) 2).atomCount =
        (m.foldr max 0 - 1) +
          2 * Fintype.card τ * ((T.zip m).filter (fun p ↦ decide (2 ≤ p.2))).length := by
      rw [psiLowerAux,
        atomCount_psiLowerStep (T.zip m) hle_p hex_p (m.foldr max 0 - 2) 2 (by omega)]
      congr 1; omega
    have hatom1 : (psiLowerOne (T.zip m) (m.foldr max 0)).atomCount ≤
        (m.foldr max 0 - 1) + 2 * Fintype.card τ * m.length := by
      have hsub_len : ((T.zip m).filter (fun p ↦ p.2 = 1)).length +
          ((T.zip m).filter (fun p ↦ decide (2 ≤ p.2))).length ≤ (T.zip m).length := by
        clear hatom2 hle_p hex_p h1 hmr2 hle1 hT hm hlen hpos hk hl h4 hzip
        induction T.zip m with
        | nil => simp
        | cons p ps ih =>
          simp only [List.filter_cons, decide_eq_true_eq, List.length_cons]
          by_cases h1p : p.2 = 1 <;> by_cases h2p : 2 ≤ p.2 <;> simp [h1p, h2p] <;> omega
      dsimp only [psiLowerOne]
      split_ifs with he1
      · rw [hatom2]
        have hle2 : ((T.zip m).filter (fun p ↦ decide (2 ≤ p.2))).length ≤ m.length := by
          rw [← hzip]; exact List.length_filter_le _ _
        have hmul := Nat.mul_le_mul_left (2 * Fintype.card τ) hle2
        omega
      · rw [ac_or, bigOr_atomCount _ _ (mt List.map_eq_nil_iff.1 he1), List.map_map, hatom2,
          sum_map_const _ _ (Fintype.card τ) (fun p _ ↦ by dsimp; rw [atomCount_typeFormula])]
        have hmul : Fintype.card τ * ((T.zip m).filter (fun p ↦ p.2 = 1)).length +
            2 * Fintype.card τ * ((T.zip m).filter (fun p ↦ decide (2 ≤ p.2))).length ≤
            2 * Fintype.card τ * m.length := by
          calc Fintype.card τ * ((T.zip m).filter (fun p ↦ p.2 = 1)).length +
                2 * Fintype.card τ * ((T.zip m).filter (fun p ↦ decide (2 ≤ p.2))).length
              ≤ 2 * Fintype.card τ * ((T.zip m).filter (fun p ↦ p.2 = 1)).length +
                2 * Fintype.card τ * ((T.zip m).filter (fun p ↦ decide (2 ≤ p.2))).length :=
                Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
            _ = 2 * Fintype.card τ * (((T.zip m).filter (fun p ↦ p.2 = 1)).length +
                ((T.zip m).filter (fun p ↦ decide (2 ≤ p.2))).length) := by ring
            _ ≤ 2 * Fintype.card τ * m.length := Nat.mul_le_mul_left _ (hsub_len.trans hzip.le)
        omega
    have hatom_body : (psiLowerBody T m).atomCount ≤
        (m.foldr max 0 - 1) + 2 * Fintype.card τ * T.length := by
      dsimp only [psiLowerBody]
      split_ifs with hign
      · exact hatom1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hlen) _)
      · rw [ac_or, bigOr_atomCount _ _ (mt List.map_eq_nil_iff.1 hign), List.map_map,
          sum_map_const _ _ (Fintype.card τ) (fun π _ ↦ by dsimp; rw [atomCount_typeFormula]),
          List.length_drop]
        have hmul : Fintype.card τ * (T.length - m.length) + 2 * Fintype.card τ * m.length ≤
            2 * Fintype.card τ * T.length := by
          calc Fintype.card τ * (T.length - m.length) + 2 * Fintype.card τ * m.length
              ≤ 2 * Fintype.card τ * (T.length - m.length) + 2 * Fintype.card τ * m.length :=
                Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
            _ = 2 * Fintype.card τ * ((T.length - m.length) + m.length) := by ring
            _ = 2 * Fintype.card τ * T.length := by rw [Nat.sub_add_cancel hlen]
        omega
    rw [UnaryFormula.size_eq_two_mul_atomCount_add_quantifierCount_sub_one,
      atomCount_allFromOne, ac_ex, quantifierCount_allFromOne, qc_ex,
      (UnaryFormula.isQF_iff_quantifierCount_eq_zero _).1 (isQF_psiLowerBody T m), zero_add]
    have hq : 1 + (m.foldr max 0 - 1) = m.foldr max 0 := by omega
    rw [hq]
    calc 2 * (psiLowerBody T m).atomCount + m.foldr max 0 - 1
        ≤ 2 * ((m.foldr max 0 - 1) + 2 * Fintype.card τ * T.length) + m.foldr max 0 - 1 :=
          Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hatom_body) _) 1
      _ = 3 * m.foldr max 0 + 4 * Fintype.card τ * T.length - 3 := by
          have hlin : 2 * (2 * Fintype.card τ * T.length) = 4 * Fintype.card τ * T.length := by
            ring
          omega

private lemma realize_psiLowerStep_iff {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M' : UnaryModel τ n) (pairs : List (UnaryType τ × ℕ)) {m_r : ℕ}
    (hle : ∀ p ∈ pairs, p.2 ≤ m_r) (hex : ∃ p ∈ pairs, p.2 = m_r)
    {s : Interp (Fin n)} {y : Fin n} {x : ℕ → Fin n}
    (hy : s 0 = some y) (hx : ∀ j, 1 ≤ j → j ≤ m_r - 1 → s j = some (x j)) :
    ∀ (fuel i : ℕ), 2 ≤ i → i + fuel = m_r →
      (Realize M' s (psiLowerStep pairs m_r fuel i) ↔
        ∃ p ∈ pairs, i ≤ p.2 ∧ typeOf M' (x 1) = p.1 ∧ typeOf M' y = p.1 ∧
          ∀ j, i - 1 ≤ j → j < p.2 → y ≠ x j)
  | 0, i, hi2, hsum => by
    have himr : i = m_r := by omega
    subst himr; dsimp only [psiLowerStep]
    have hx1 : s 1 = some (x 1) := hx 1 (by omega) (by omega)
    have hxm : s (i - 1) = some (x (i - 1)) := hx (i - 1) (by omega) (by omega)
    have hne_mr : pairs.filter (fun p ↦ p.2 = i) ≠ [] := by
      obtain ⟨p, hp, hpeq⟩ := hex
      exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hp, by simpa using hpeq⟩)
    rw [realize_and, show Realize M' s (.neq 0 (i - 1)) ↔ y ≠ x (i - 1) by
        simp [realize_neq_iff, hy, hxm],
      realize_bigOr _ _ _ _ (mt List.map_eq_nil_iff.1 hne_mr)]
    constructor
    · rintro ⟨hne_y, φ, hφ, hsat⟩
      rcases List.mem_map.1 hφ with ⟨p, hp, rfl⟩
      rcases List.mem_filter.1 hp with ⟨hp_mem, hp_eq⟩
      simp only [decide_eq_true_eq] at hp_eq
      rw [realize_and, realize_typeFormula M' p.1 hx1, realize_typeFormula M' p.1 hy] at hsat
      refine ⟨p, hp_mem, hp_eq.symm.le, hsat.1, hsat.2, fun j hj1 hj2 ↦ ?_⟩
      have : j = i - 1 := by omega
      subst this; exact hne_y
    · rintro ⟨p, hp_mem, hip, htx1, hty, hne_j⟩
      have hpeq : p.2 = i := le_antisymm (hle p hp_mem) hip
      refine ⟨hne_j (i - 1) le_rfl (by omega), .and (typeFormula p.1 1) (typeFormula p.1 0),
        List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp_mem, by simpa using hpeq⟩, rfl⟩, ?_⟩
      rw [realize_and, realize_typeFormula M' p.1 hx1, realize_typeFormula M' p.1 hy]
      exact ⟨htx1, hty⟩
  | fuel + 1, i, hi2, hsum => by
    dsimp only [psiLowerStep]
    have ih := realize_psiLowerStep_iff M' pairs hle hex hy hx fuel (i + 1) (by omega) (by omega)
    have hx1 : s 1 = some (x 1) := hx 1 (by omega) (by omega)
    have hxm : s (i - 1) = some (x (i - 1)) := hx (i - 1) (by omega) (by omega)
    by_cases hnil : pairs.filter (fun p ↦ p.2 = i) = []
    · have hnone : ∀ p ∈ pairs, p.2 ≠ i := fun p hp hpi ↦ by
        have hm : p ∈ pairs.filter (fun p ↦ p.2 = i) := by
          rw [List.mem_filter]; exact ⟨hp, by simpa using hpi⟩
        rw [hnil] at hm; simp at hm
      rw [ite_eq_left hnil, realize_and,
        show Realize M' s (.neq 0 (i - 1)) ↔ y ≠ x (i - 1) by simp [realize_neq_iff, hy, hxm],
        ih]
      constructor
      · rintro ⟨hne_y, p, hp_mem, hip, htx1, hty, hne_j⟩
        refine ⟨p, hp_mem, Nat.le_of_succ_le hip, htx1, hty, fun j hj1 hj2 ↦ ?_⟩
        by_cases hj : j = i - 1
        · subst hj; exact hne_y
        · exact hne_j j (by omega) hj2
      · rintro ⟨p, hp_mem, hip, htx1, hty, hne_j⟩
        have hip1 : i + 1 ≤ p.2 := lt_of_le_of_ne hip (fun h ↦ hnone p hp_mem h.symm)
        refine ⟨hne_j (i - 1) le_rfl (by omega), p, hp_mem, hip1, htx1, hty,
          fun j hj1 hj2 ↦ hne_j j (by omega) hj2⟩
    · rw [ite_eq_right hnil, realize_and,
        show Realize M' s (.neq 0 (i - 1)) ↔ y ≠ x (i - 1) by simp [realize_neq_iff, hy, hxm],
        realize_or, realize_bigOr _ _ _ _ (mt List.map_eq_nil_iff.1 hnil), ih]
      constructor
      · rintro ⟨hne_y, ⟨φ, hφ, hsat⟩ | ⟨p, hp_mem, hip, htx1, hty, hne_j⟩⟩
        · rcases List.mem_map.1 hφ with ⟨p, hp, rfl⟩
          rcases List.mem_filter.1 hp with ⟨hp_mem, hp_eq⟩
          simp only [decide_eq_true_eq] at hp_eq
          rw [realize_and, realize_typeFormula M' p.1 hx1, realize_typeFormula M' p.1 hy] at hsat
          refine ⟨p, hp_mem, hp_eq.symm.le, hsat.1, hsat.2, fun j hj1 hj2 ↦ ?_⟩
          have : j = i - 1 := by omega
          subst this; exact hne_y
        · refine ⟨p, hp_mem, Nat.le_of_succ_le hip, htx1, hty, fun j hj1 hj2 ↦ ?_⟩
          by_cases hj : j = i - 1
          · subst hj; exact hne_y
          · exact hne_j j (by omega) hj2
      · rintro ⟨p, hp_mem, hip, htx1, hty, hne_j⟩
        refine ⟨hne_j (i - 1) le_rfl (by omega), ?_⟩
        by_cases hpeq : p.2 = i
        · refine Or.inl ⟨.and (typeFormula p.1 1) (typeFormula p.1 0),
            List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp_mem, by simpa using hpeq⟩, rfl⟩, ?_⟩
          rw [realize_and, realize_typeFormula M' p.1 hx1, realize_typeFormula M' p.1 hy]
          exact ⟨htx1, hty⟩
        · exact Or.inr ⟨p, hp_mem, by omega, htx1, hty, fun j hj1 hj2 ↦ hne_j j (by omega) hj2⟩

private lemma nodup_zip_eq_fst {α β : Type*} {L : List α} (hL : L.Nodup) {M : List β}
    {p₁ p₂ : α × β} (hp₁ : p₁ ∈ L.zip M) (hp₂ : p₂ ∈ L.zip M) (hfst : p₁.1 = p₂.1) :
    p₁ = p₂ := by
  obtain ⟨i₁, hi₁, hget₁⟩ := List.mem_iff_getElem.1 hp₁
  obtain ⟨i₂, hi₂, hget₂⟩ := List.mem_iff_getElem.1 hp₂
  rw [List.length_zip] at hi₁ hi₂
  have h1 : p₁ = (L[i₁], M[i₁]) := by rw [← hget₁, List.getElem_zip]
  have h2 : p₂ = (L[i₂], M[i₂]) := by rw [← hget₂, List.getElem_zip]
  have hLi : L[i₁] = L[i₂] := by
    have := congrArg Prod.fst h1; have := congrArg Prod.fst h2; simp_all
  have hinj := List.nodup_iff_injective_getElem.1 hL
  have hi_eq : i₁ = i₂ := Fin.ext_iff.1 (@hinj ⟨i₁, by omega⟩ ⟨i₂, by omega⟩ hLi)
  subst hi_eq; rw [h1, h2]

private lemma nodup_zip_notMem_drop {α β : Type*} {L : List α} (hL : L.Nodup) {M : List β}
    {p : α × β} (hp : p ∈ L.zip M) : p.1 ∉ L.drop M.length := by
  intro hdrop
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hp
  rw [List.length_zip] at hi
  have hp1 : p.1 = L[i] := by rw [← hget, List.getElem_zip]
  obtain ⟨j, hj, hgetj⟩ := List.mem_iff_getElem.1 hdrop
  rw [List.length_drop] at hj; rw [List.getElem_drop] at hgetj
  have hLi : L[i] = L[M.length + j] := hp1 ▸ hgetj.symm
  have hinj := List.nodup_iff_injective_getElem.1 hL
  have heq := @hinj ⟨i, by omega⟩ ⟨M.length + j, by omega⟩ hLi
  simp only [Fin.mk.injEq] at heq; omega

private lemma mem_zip_or_drop_of_mem {α β : Type*} {L : List α} {M : List β}
    (hlen : M.length ≤ L.length) {a : α} (ha : a ∈ L) :
    (∃ p ∈ L.zip M, p.1 = a) ∨ a ∈ L.drop M.length := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  by_cases him : i < M.length
  · refine Or.inl ⟨(L[i], M[i]), List.mem_iff_getElem.2 ⟨i, by simp [Nat.min_eq_right hlen, him],
      by simp [List.getElem_zip]⟩, rfl⟩
  · refine Or.inr (List.mem_iff_getElem.2 ⟨i - M.length, by rw [List.length_drop]; omega, ?_⟩)
    rw [List.getElem_drop]; congr 1; omega

theorem satSentence_phiLower_iff {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (hn : 0 < n) (M' : UnaryModel τ n) {T : List (UnaryType τ)} (hT_nodup : T.Nodup)
    (hreal : ∀ π : UnaryType τ, 0 < typeCount M' π ↔ π ∈ T)
    {m : List ℕ} (hlen : m.length ≤ T.length) (hpos : ∀ c ∈ m, 1 ≤ c) :
    SatSentence M' (phiLower T m) ↔ ∀ p ∈ T.zip m, p.2 ≤ typeCount M' p.1 := by
  rw [phiLower_def]
  split_ifs with hle1
  · constructor
    · intro _ p hp
      have hm_le : p.2 ≤ m.foldr max 0 := le_foldr_max (List.of_mem_zip hp).2
      have hpos_p := (hreal p.1).2 (List.of_mem_zip hp).1
      omega
    · intro _; rw [satSentence_def, realize_all]; intro a
      exact ⟨a, a, Interp.update_self _ _ _, Interp.update_self _ _ _, rfl⟩
  · have hmr2 : 2 ≤ m.foldr max 0 := by omega
    have hm_ne : m ≠ [] := fun hemp ↦ by simp [hemp] at hmr2
    have hzip_len : (T.zip m).length = m.length := by simp [Nat.min_eq_right hlen]
    have hle_p : ∀ p ∈ T.zip m, p.2 ≤ m.foldr max 0 := fun p hp ↦
      le_foldr_max (List.of_mem_zip hp).2
    have hex_p : ∃ p ∈ T.zip m, p.2 = m.foldr max 0 := by
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 (foldr_max_mem hm_ne)
      refine ⟨(T.zip m)[i]'(by omega), List.getElem_mem (by omega), ?_⟩
      simp [List.getElem_zip, heq]
    rw [satSentence_def, realize_allFromOne]; simp_rw [realize_ex]
    constructor
    · intro hsat p₀ hp₀
      by_cases hp1 : p₀.2 = 1
      · have hpos_p := (hreal p₀.1).2 (List.of_mem_zip hp₀).1; omega
      · have hp2 : 2 ≤ p₀.2 := by have := hpos p₀.2 (List.of_mem_zip hp₀).2; omega
        by_contra hlt; push Not at hlt
        let S := Finset.univ.filter (fun a : Fin n ↦ typeOf M' a = p₀.1)
        have hS_pos : 0 < S.card := by
          rw [← typeCount_def]; exact (hreal p₀.1).2 (List.of_mem_zip hp₀).1
        have hS_lt : S.card < p₀.2 := by rw [← typeCount_def]; exact hlt
        let eS : Fin S.card ≃ S := S.equivFin.symm
        let f : Fin (m.foldr max 0 - 1) → Fin n := fun j ↦
          (eS ⟨min j.1 (S.card - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
            (Nat.sub_lt hS_pos Nat.one_pos)⟩).1
        obtain ⟨y, hy_sat⟩ := hsat f
        let x : ℕ → Fin n := fun j ↦
          if _ : 1 ≤ j ∧ j ≤ m.foldr max 0 - 1 then f ⟨j - 1, by omega⟩ else ⟨0, hn⟩
        have hy0 : ((updateFromOne emptyInterp f).update 0 y) 0 = some y := Interp.update_self _ _ _
        have hxj : ∀ j, 1 ≤ j → j ≤ m.foldr max 0 - 1 →
            ((updateFromOne emptyInterp f).update 0 y) j = some (x j) := fun j hj1 hj2 ↦ by
          rw [Interp.update_of_ne _ (by omega : j ≠ 0)]
          simp only [updateFromOne, x, hj1, hj2, and_self, dite_eq_left]
        have hx1_type : typeOf M' (x 1) = p₀.1 := by
          have hmr_sub : 1 ≤ m.foldr max 0 - 1 := by omega
          have hmem : (eS ⟨min 0 (S.card - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
              (Nat.sub_lt hS_pos Nat.one_pos)⟩).1 ∈ S := (eS _).2
          simpa [x, f, hmr_sub] using (Finset.mem_filter.1 hmem).2
        have hnot_ign : p₀.1 ∉ T.drop m.length := nodup_zip_notMem_drop hT_nodup hp₀
        have hbody : Realize M' ((updateFromOne emptyInterp f).update 0 y)
            (psiLowerAux (T.zip m) (m.foldr max 0) 2) := by
          dsimp only [psiLowerBody] at hy_sat
          have h1_step : Realize M' ((updateFromOne emptyInterp f).update 0 y)
              (psiLowerOne (T.zip m) (m.foldr max 0)) := by
            by_cases hign : T.drop m.length = []
            · rwa [ite_eq_left hign] at hy_sat
            · rw [ite_eq_right hign, realize_or] at hy_sat
              rcases hy_sat with hign_sat | hrest
              · rw [realize_bigOr _ _ _ _ (mt List.map_eq_nil_iff.1 hign)] at hign_sat
                rcases hign_sat with ⟨φ, hφ, hsat_φ⟩
                rcases List.mem_map.1 hφ with ⟨π, hπ, rfl⟩
                rw [realize_typeFormula M' π (hxj 1 le_rfl (by omega)), hx1_type] at hsat_φ
                exact absurd (hsat_φ.symm ▸ hπ) hnot_ign
              · exact hrest
          dsimp only [psiLowerOne] at h1_step
          by_cases he1 : (T.zip m).filter (fun p ↦ p.2 = 1) = []
          · rwa [ite_eq_left he1] at h1_step
          · rw [ite_eq_right he1, realize_or] at h1_step
            rcases h1_step with h1_sat | hrest
            · rw [realize_bigOr _ _ _ _ (mt List.map_eq_nil_iff.1 he1)] at h1_sat
              rcases h1_sat with ⟨φ, hφ, hsat_φ⟩
              rcases List.mem_map.1 hφ with ⟨p, hp, rfl⟩
              rcases List.mem_filter.1 hp with ⟨hp_mem, hp_eq⟩
              simp only [decide_eq_true_eq] at hp_eq
              rw [realize_typeFormula M' p.1 (hxj 1 le_rfl (by omega)), hx1_type] at hsat_φ
              have heq_p := nodup_zip_eq_fst hT_nodup hp₀ hp_mem hsat_φ
              rw [← heq_p] at hp_eq; omega
            · exact hrest
        obtain ⟨p, hp_mem, hp_ge2, htx1, hty, hne_j⟩ :=
          (realize_psiLowerStep_iff M' (T.zip m) hle_p hex_p hy0 hxj
            (m.foldr max 0 - 2) 2 le_rfl (by omega)).1 hbody
        have heq_p : p = p₀ := nodup_zip_eq_fst hT_nodup hp_mem hp₀ (htx1.symm.trans hx1_type)
        subst heq_p
        obtain ⟨i, hi_eq⟩ := eS.surjective ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hty⟩⟩
        have hle_mr : p.2 ≤ m.foldr max 0 := hle_p p hp_mem
        have hj_lt : i.1 + 1 < p.2 := by omega
        have hj_ge : 1 ≤ i.1 + 1 := by omega
        have hj_mr : i.1 + 1 ≤ m.foldr max 0 - 1 := by omega
        have hy_eq : y = x (i.1 + 1) := by
          have hfin : (⟨min (i.1 + 1 - 1) (S.card - 1),
              Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hS_pos Nat.one_pos)⟩ :
              Fin S.card) = i := by ext; simp; omega
          have heval : x (i.1 + 1) = (eS ⟨min (i.1 + 1 - 1) (S.card - 1),
              Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hS_pos Nat.one_pos)⟩).1 := by
            simp [x, f, hj_ge, hj_mr]
          rw [heval, hfin, hi_eq]
        exact hne_j (i.1 + 1) hj_ge hj_lt hy_eq
    · intro hle_cnt f
      let x : ℕ → Fin n := fun j ↦
        if _ : 1 ≤ j ∧ j ≤ m.foldr max 0 - 1 then f ⟨j - 1, by omega⟩ else ⟨0, hn⟩
      let π₁ := typeOf M' (x 1)
      have hπ₁_T : π₁ ∈ T := (hreal π₁).1 ((typeCount_pos_iff M' π₁).2 ⟨x 1, rfl⟩)
      have hxj : ∀ y : Fin n, ∀ j, 1 ≤ j → j ≤ m.foldr max 0 - 1 →
          ((updateFromOne emptyInterp f).update 0 y) j = some (x j) := fun y j hj1 hj2 ↦ by
        rw [Interp.update_of_ne _ (by omega : j ≠ 0)]
        simp only [updateFromOne, x, hj1, hj2, and_self, dite_eq_left]
      rcases mem_zip_or_drop_of_mem hlen hπ₁_T with ⟨p₀, hp₀, hp₀_fst⟩ | hign_mem
      · by_cases hp1 : p₀.2 = 1
        · refine ⟨⟨0, hn⟩, ?_⟩; dsimp only [psiLowerBody]
          have he1 : (T.zip m).filter (fun p ↦ p.2 = 1) ≠ [] :=
            List.ne_nil_of_mem (List.mem_filter.2 ⟨hp₀, by simpa using hp1⟩)
          have hpsi1 : Realize M' ((updateFromOne emptyInterp f).update 0 ⟨0, hn⟩)
              (psiLowerOne (T.zip m) (m.foldr max 0)) := by
            dsimp only [psiLowerOne]; rw [ite_eq_right he1, realize_or]
            refine Or.inl ?_; rw [realize_bigOr _ _ _ _ (mt List.map_eq_nil_iff.1 he1)]
            refine ⟨typeFormula p₀.1 1,
              List.mem_map.2 ⟨p₀, List.mem_filter.2 ⟨hp₀, by simpa using hp1⟩, rfl⟩, ?_⟩
            rw [realize_typeFormula M' p₀.1 (hxj _ 1 le_rfl (by omega))]; exact hp₀_fst.symm
          split_ifs
          · exact hpsi1
          · exact (realize_or _ _ _ _).2 (Or.inr hpsi1)
        · have hp2 : 2 ≤ p₀.2 := by have := hpos p₀.2 (List.of_mem_zip hp₀).2; omega
          have hcnt := hle_cnt p₀ hp₀
          let S := Finset.univ.filter (fun a : Fin n ↦ typeOf M' a = p₀.1)
          let A := (Finset.Ico 1 p₀.2).image x
          have hA_card : A.card < S.card := by
            have h1 : A.card ≤ (Finset.Ico 1 p₀.2).card := Finset.card_image_le
            have h2 : (Finset.Ico 1 p₀.2).card = p₀.2 - 1 := Nat.card_Ico 1 p₀.2
            have h3 : S.card = typeCount M' p₀.1 := (typeCount_def M' p₀.1).symm
            omega
          obtain ⟨y, hy⟩ := Finset.sdiff_nonempty.2 fun hsub ↦
            absurd (Finset.card_le_card hsub) (not_le_of_gt hA_card)
          rcases Finset.mem_sdiff.1 hy with ⟨hyS, hyA⟩
          have hty : typeOf M' y = p₀.1 := (Finset.mem_filter.1 hyS).2
          have hne_j : ∀ j, 1 ≤ j → j < p₀.2 → y ≠ x j := fun j hj1 hj2 heq ↦
            hyA (Finset.mem_image.2 ⟨j, Finset.mem_Ico.2 ⟨hj1, hj2⟩, heq.symm⟩)
          have haux := (realize_psiLowerStep_iff M' (T.zip m) hle_p hex_p
            (Interp.update_self _ _ _) (hxj y) (m.foldr max 0 - 2) 2 le_rfl (by omega)).2
            ⟨p₀, hp₀, hp2, hp₀_fst.symm, hty, hne_j⟩
          refine ⟨y, ?_⟩; dsimp only [psiLowerBody]
          have hpsi1 : Realize M' ((updateFromOne emptyInterp f).update 0 y)
              (psiLowerOne (T.zip m) (m.foldr max 0)) := by
            dsimp only [psiLowerOne]; split_ifs
            · exact haux
            · exact (realize_or _ _ _ _).2 (Or.inr haux)
          split_ifs
          · exact hpsi1
          · exact (realize_or _ _ _ _).2 (Or.inr hpsi1)
      · refine ⟨⟨0, hn⟩, ?_⟩; dsimp only [psiLowerBody]
        have hign : T.drop m.length ≠ [] := List.ne_nil_of_mem hign_mem
        rw [ite_eq_right hign, realize_or]; refine Or.inl ?_
        rw [realize_bigOr _ _ _ _ (mt List.map_eq_nil_iff.1 hign)]
        exact ⟨typeFormula π₁ 1, List.mem_map.2 ⟨π₁, hign_mem, rfl⟩,
          (realize_typeFormula M' π₁ (hxj _ 1 le_rfl (by omega))).2 rfl⟩

end LowerBoundFormula

end

end Papers.arxiv_2406_02108
