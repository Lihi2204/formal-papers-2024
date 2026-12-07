module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Prasad, Ellen Vitercik,
   Maria-Florina Balcan, Tuomas Sandholm, "New Sequence-Independent Lifting Techniques for
   Cutting Planes and When They Induce Facets", arXiv:2401.13773,
   https://arxiv.org/abs/2401.13773. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GomoryCut.Disjunction
public import Papers.arxiv_2401_13773.Defs
import Papers.arxiv_2401_13773.Superadditive

/-!
# Cover Cut Generation, Lifting Methods, and Branch-and-Cut Node Selection

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
cover cut generation routines, Section 3 worked example, lifting method dispatch (`GNS`, `PC`,
`Smart`), cut efficacy, and Algorithm 1 in Section 3 of Prasad,
Vitercik, Balcan, and Sandholm (`arXiv:2401.13773`):

- **LP support and deterministic orderings** (`activeSupport`, `descKeyRel`, `ascKeyRel`,
  `sortDescBy`, `sortAscBy`).
- **Five cover cut generation routines** (`minimalPrefixCover`, `contiguousCovers`,
  `spreadCovers`, `heaviestContiguousCover`, `evictLightest`, `defaultCover`, `bangForBuckCover`,
  `CoverCutMethod`, `generateCovers`): every generated subset belongs to `activeSupport xLP` and
  satisfies `IsMinimalCover a b C`.
- **Section 3 worked example** (`sec3Weights`, `sec3XLP`, `sec3Obj`, `section3_example`):
  verification of all five routines on the eight-variable knapsack instance.
- **Lifting methods and Algorithm 1** (`LiftingMethod`, `applyLiftingMethod`,
  `Optimization.cutEfficacy`, `candidateCuts`, `branchAndCutNodeCuts`,
  `branchAndCutNodeCuts_sound`).

## Source correspondence

- `arxiv.tex:206`: `activeSupport`.
- `arxiv.tex:208-216`: `contiguousCovers`, `spreadCovers`, `heaviestContiguousCover`,
  `evictLightest`, `defaultCover`, `bangForBuckCover`.
- `arxiv.tex:218-220`: `section3_example`.
- `arxiv.tex:225`: `LiftingMethod`, `applyLiftingMethod`.
- `arxiv.tex:230-248`: `Optimization.cutEfficacy`,
  `branchAndCutNodeCuts`, `branchAndCutNodeCuts_sound`.

## Formalization Notes

See `README.md#formalization-notes` for Section 2 and Appendix A errata; no errata occur in
Section 3.
-/

public section

namespace Papers.arxiv_2401_13773

open Optimization.KnapsackCover

section SupportAndOrdering

/-- Positive LP support $\mathcal{I} = \{i : x^{\mathrm{LP}}_i > 0\}$. -/
noncomputable def activeSupport {ι : Type*} [Fintype ι] (xLP : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ 0 < xLP i

lemma activeSupport_def {ι : Type*} [Fintype ι] (xLP : ι → ℝ) :
    activeSupport xLP = Finset.univ.filter fun i ↦ 0 < xLP i := by rfl

@[simp, grind =] lemma mem_activeSupport_iff {ι : Type*} [Fintype ι] {xLP : ι → ℝ} {i : ι} :
    i ∈ activeSupport xLP ↔ 0 < xLP i := by simp [activeSupport_def]

/-- Deterministic descending comparator by `key`, breaking ties by `i ≤ j`. -/
def descKeyRel {ι α : Type*} [LinearOrder ι] [LinearOrder α] (key : ι → α)
    (i j : ι) : Prop :=
  key j < key i ∨ (key j = key i ∧ i ≤ j)

lemma descKeyRel_def {ι α : Type*} [LinearOrder ι] [LinearOrder α] (key : ι → α) (i j : ι) :
    descKeyRel key i j = (key j < key i ∨ (key j = key i ∧ i ≤ j)) := by rfl

@[simp, grind =] lemma descKeyRel_iff {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    {key : ι → α} {i j : ι} :
    descKeyRel key i j ↔ key j < key i ∨ (key j = key i ∧ i ≤ j) := by rfl

/-- Deterministic ascending comparator by `key`, breaking ties by `i ≤ j`. -/
def ascKeyRel {ι α : Type*} [LinearOrder ι] [LinearOrder α] (key : ι → α)
    (i j : ι) : Prop :=
  key i < key j ∨ (key i = key j ∧ i ≤ j)

lemma ascKeyRel_def {ι α : Type*} [LinearOrder ι] [LinearOrder α] (key : ι → α) (i j : ι) :
    ascKeyRel key i j = (key i < key j ∨ (key i = key j ∧ i ≤ j)) := by rfl

@[simp, grind =] lemma ascKeyRel_iff {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    {key : ι → α} {i j : ι} :
    ascKeyRel key i j ↔ key i < key j ∨ (key i = key j ∧ i ≤ j) := by rfl

/-- Decidability instance for `descKeyRel`. -/
scoped instance instDecidableRelDescKeyRel {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    (key : ι → α) : DecidableRel (descKeyRel key) := fun i j ↦
  decidable_of_iff (key j < key i ∨ (key j = key i ∧ i ≤ j)) descKeyRel_iff.symm

scoped instance instIsTransDescKeyRel {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    (key : ι → α) : IsTrans ι (descKeyRel key) :=
  ⟨fun _ _ _ hab hbc ↦ by
    rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbc with h2 | ⟨e2, l2⟩
    exacts [Or.inl (h2.trans h1), Or.inl (e2 ▸ h1), Or.inl (e1 ▸ h2),
      Or.inr ⟨e2.trans e1, l1.trans l2⟩]⟩

scoped instance instAntisymmDescKeyRel {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    (key : ι → α) : Std.Antisymm (descKeyRel key) :=
  ⟨fun _ _ hab hba ↦ by
    rcases hab with h1 | ⟨_, l1⟩ <;> rcases hba with h2 | ⟨_, l2⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd h1 (by simp_all)
    · exact absurd h2 (by simp_all)
    · exact le_antisymm l1 l2⟩

scoped instance instTotalDescKeyRel {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    (key : ι → α) : Std.Total (descKeyRel key) :=
  ⟨fun i j ↦ by
    rcases lt_trichotomy (key j) (key i) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact (le_total i j).elim (fun h ↦ Or.inl (Or.inr ⟨heq, h⟩))
        (fun h ↦ Or.inr (Or.inr ⟨heq.symm, h⟩))
    · exact Or.inr (Or.inl hgt)⟩

/-- Decidability instance for `ascKeyRel`. -/
scoped instance instDecidableRelAscKeyRel {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    (key : ι → α) : DecidableRel (ascKeyRel key) := fun i j ↦
  decidable_of_iff (key i < key j ∨ (key i = key j ∧ i ≤ j)) ascKeyRel_iff.symm

scoped instance instIsTransAscKeyRel {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    (key : ι → α) : IsTrans ι (ascKeyRel key) :=
  ⟨fun _ _ _ hab hbc ↦ by
    rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbc with h2 | ⟨e2, l2⟩
    exacts [Or.inl (h1.trans h2), Or.inl (e2 ▸ h1), Or.inl (e1 ▸ h2),
      Or.inr ⟨e1.trans e2, l1.trans l2⟩]⟩

scoped instance instAntisymmAscKeyRel {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    (key : ι → α) : Std.Antisymm (ascKeyRel key) :=
  ⟨fun _ _ hab hba ↦ by
    rcases hab with h1 | ⟨_, l1⟩ <;> rcases hba with h2 | ⟨_, l2⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd h1 (by simp_all)
    · exact absurd h2 (by simp_all)
    · exact le_antisymm l1 l2⟩

scoped instance instTotalAscKeyRel {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    (key : ι → α) : Std.Total (ascKeyRel key) :=
  ⟨fun i j ↦ by
    rcases lt_trichotomy (key i) (key j) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact (le_total i j).elim (fun h ↦ Or.inl (Or.inr ⟨heq, h⟩))
        (fun h ↦ Or.inr (Or.inr ⟨heq.symm, h⟩))
    · exact Or.inr (Or.inl hgt)⟩

/-- Deterministic descending sort of `S : Finset ι` by `key`. -/
def sortDescBy {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    (key : ι → α) (S : Finset ι) : List ι :=
  S.sort (descKeyRel key)

lemma sortDescBy_def {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    (key : ι → α) (S : Finset ι) : sortDescBy key S = S.sort (descKeyRel key) := by rfl

lemma sortDescBy_nodup {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    (key : ι → α) (S : Finset ι) : (sortDescBy key S).Nodup :=
  (S.sort_perm_toList (descKeyRel key)).nodup_iff.mpr S.nodup_toList

@[simp] lemma mem_sortDescBy_iff {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    {key : ι → α} {S : Finset ι} {i : ι} : i ∈ sortDescBy key S ↔ i ∈ S :=
  Finset.mem_sort (descKeyRel key)

lemma toFinset_sortDescBy {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    (key : ι → α) (S : Finset ι) : (sortDescBy key S).toFinset = S := by ext i; simp

lemma sortDescBy_pairwise {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    (key : ι → α) (S : Finset ι) : (sortDescBy key S).Pairwise (descKeyRel key) :=
  S.pairwise_sort (descKeyRel key)

lemma sortDescBy_pairwise_le {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    (key : ι → α) (S : Finset ι) : (sortDescBy key S).Pairwise (fun i j ↦ key j ≤ key i) :=
  (sortDescBy_pairwise key S).imp fun h ↦ h.elim (fun hlt ↦ hlt.le) fun ⟨heq, _⟩ ↦ heq.le

lemma sortDescBy_eq_of {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    (key : ι → α) (S : Finset ι) {L : List ι}
    (hNodup : L.Nodup) (hMem : L.toFinset = S) (hPair : L.Pairwise (descKeyRel key)) :
    sortDescBy key S = L :=
  (List.perm_of_nodup_nodup_toFinset_eq (sortDescBy_nodup key S) hNodup
    (by rw [toFinset_sortDescBy, hMem])).eq_of_pairwise' (sortDescBy_pairwise key S) hPair

/-- Deterministic ascending sort of `S : Finset ι` by `key`. -/
def sortAscBy {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    (key : ι → α) (S : Finset ι) : List ι :=
  S.sort (ascKeyRel key)

lemma sortAscBy_def {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    (key : ι → α) (S : Finset ι) : sortAscBy key S = S.sort (ascKeyRel key) := by rfl

lemma sortAscBy_nodup {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    (key : ι → α) (S : Finset ι) : (sortAscBy key S).Nodup :=
  (S.sort_perm_toList (ascKeyRel key)).nodup_iff.mpr S.nodup_toList

@[simp] lemma mem_sortAscBy_iff {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    {key : ι → α} {S : Finset ι} {i : ι} : i ∈ sortAscBy key S ↔ i ∈ S :=
  Finset.mem_sort (ascKeyRel key)

lemma toFinset_sortAscBy {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    (key : ι → α) (S : Finset ι) : (sortAscBy key S).toFinset = S := by ext i; simp

lemma sortAscBy_pairwise {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    (key : ι → α) (S : Finset ι) : (sortAscBy key S).Pairwise (ascKeyRel key) :=
  S.pairwise_sort (ascKeyRel key)

lemma sortAscBy_eq_of {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    (key : ι → α) (S : Finset ι) {L : List ι}
    (hNodup : L.Nodup) (hMem : L.toFinset = S) (hPair : L.Pairwise (ascKeyRel key)) :
    sortAscBy key S = L :=
  (List.perm_of_nodup_nodup_toFinset_eq (sortAscBy_nodup key S) hNodup
    (by rw [toFinset_sortAscBy, hMem])).eq_of_pairwise' (sortAscBy_pairwise key S) hPair

end SupportAndOrdering

section CoverCutGeneration

/-- Shortest nonempty prefix of `L` whose `a`-weight sum strictly exceeds `b`, if one exists. -/
def minimalPrefixList {ι : Type*} (a : ι → ℕ) (b : ℕ) : List ι → Option (List ι)
  | [] => none
  | x :: xs =>
    if b < a x then some [x] else (minimalPrefixList a (b - a x) xs).map (x :: ·)

private lemma minimalPrefixList_nil {ι : Type*} (a : ι → ℕ) (b : ℕ) :
    minimalPrefixList a b [] = none := by rfl

lemma minimalPrefixList_cons {ι : Type*} (a : ι → ℕ) (b : ℕ) (x : ι) (xs : List ι) :
    minimalPrefixList a b (x :: xs) =
      if b < a x then some [x] else (minimalPrefixList a (b - a x) xs).map (x :: ·) := by rfl

private lemma minimalPrefixList_eq_none_iff {ι : Type*} (a : ι → ℕ) :
    ∀ (b : ℕ) (L : List ι), minimalPrefixList a b L = none ↔ (L.map a).sum ≤ b
  | _, [] => by simp [minimalPrefixList_nil]
  | b, x :: xs => by
    rw [minimalPrefixList_cons]; split_ifs with hlt
    · simp only [List.map_cons, List.sum_cons, false_iff, not_le]; omega
    · simp only [Option.map_eq_none_iff, minimalPrefixList_eq_none_iff a (b - a x) xs,
        List.map_cons, List.sum_cons]; omega

private lemma minimalPrefixList_some_props {ι : Type*} (a : ι → ℕ) :
    ∀ {b : ℕ} {L P : List ι}, minimalPrefixList a b L = some P →
      P ≠ [] ∧ P.Sublist L ∧ b < (P.map a).sum ∧ (P.dropLast.map a).sum ≤ b
  | _, [], _, h => by simp [minimalPrefixList_nil] at h
  | b, x :: xs, P, h => by
    rw [minimalPrefixList_cons] at h; split_ifs at h with hlt
    · obtain rfl := Option.some.inj h
      exact ⟨List.cons_ne_nil _ _, List.Sublist.cons_cons x (List.nil_sublist xs),
        by simp [hlt], by simp⟩
    · obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hQne, hQsub, hQgt, hQdrop⟩ := minimalPrefixList_some_props a hQ
      have hdrop : (x :: Q).dropLast = x :: Q.dropLast := by
        cases Q with | nil => exact absurd rfl hQne | cons _ _ => rfl
      refine ⟨List.cons_ne_nil _ _, hQsub.cons_cons x,
        (by simp only [List.map_cons, List.sum_cons]; omega), ?_⟩
      rw [hdrop, List.map_cons, List.sum_cons]; omega

/-- Shortest prefix of `L` forming a cover of `(a, b)`, returned as a `Finset ι`. -/
def minimalPrefixCover {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (b : ℕ) (L : List ι) :
    Option (Finset ι) :=
  (minimalPrefixList a b L).map List.toFinset

lemma minimalPrefixCover_def {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (b : ℕ) (L : List ι) :
    minimalPrefixCover a b L = (minimalPrefixList a b L).map List.toFinset := by rfl

lemma minimalPrefixCover_eq_none_iff {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {L : List ι} : minimalPrefixCover a b L = none ↔ (L.map a).sum ≤ b := by
  rw [minimalPrefixCover_def, Option.map_eq_none_iff, minimalPrefixList_eq_none_iff]

lemma minimalPrefixCover_isCover {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {L : List ι} (hNodup : L.Nodup) {C : Finset ι} (hC : minimalPrefixCover a b L = some C) :
    IsCover a b C ∧ C ⊆ L.toFinset := by
  obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.mp hC
  obtain ⟨_, hPsub, hPgt, _⟩ := minimalPrefixList_some_props a hP
  exact ⟨isCover_iff.mpr (by rwa [List.sum_toFinset a (hNodup.sublist hPsub)]),
    fun _ hx ↦ List.mem_toFinset.mpr (hPsub.subset (List.mem_toFinset.mp hx))⟩

lemma minimalPrefixCover_isMinimalCover {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {L : List ι} (hNodup : L.Nodup) (hDesc : L.Pairwise fun i j ↦ a j ≤ a i)
    {C : Finset ι} (hC : minimalPrefixCover a b L = some C) :
    IsMinimalCover a b C ∧ C ⊆ L.toFinset := by
  obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.mp hC
  obtain ⟨hPne, hPsub, hPgt, hPdrop⟩ := minimalPrefixList_some_props a hP
  have hPnodup := hNodup.sublist hPsub
  have hPdesc := hDesc.sublist hPsub
  refine ⟨isMinimalCover_iff.mpr ⟨isCover_iff.mpr (by rwa [List.sum_toFinset a hPnodup]),
    fun i hi ↦ ?_⟩, fun _ hx ↦ List.mem_toFinset.mpr (hPsub.subset (List.mem_toFinset.mp hx))⟩
  let last := P.getLast hPne
  have hlast_le : a last ≤ a i := by
    have hsplit : P.dropLast ++ [last] = P := List.dropLast_append_getLast hPne
    rcases List.mem_append.mp (hsplit.symm ▸ List.mem_toFinset.mp hi) with hd | hl
    · exact (List.pairwise_append.mp (hsplit ▸ hPdesc)).2.2 i hd last (by simp)
    · rw [List.mem_singleton.mp hl]
  have hsum_split : (P.dropLast.map a).sum + a last = (P.map a).sum := by
    conv_rhs => rw [← List.dropLast_append_getLast hPne]
    simp [last]
  have herase := Finset.sum_erase_add P.toFinset a hi
  rw [List.sum_toFinset a hPnodup] at herase; omega

/-- Contiguous cover cuts generated from tails of a weight-descending list `L`. -/
def contiguousCoversList {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (b : ℕ) (L : List ι) :
    List (Finset ι) :=
  (List.range L.length).filterMap fun i ↦ minimalPrefixCover a b (L.drop i)

lemma contiguousCoversList_def {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (b : ℕ) (L : List ι) :
    contiguousCoversList a b L =
      (List.range L.length).filterMap fun i ↦ minimalPrefixCover a b (L.drop i) := by rfl

/-- **Contiguous covers** generated from the active LP support `activeSupport xLP`. -/
noncomputable def contiguousCovers {ι : Type*} [Fintype ι] [LinearOrder ι]
    (a : ι → ℕ) (b : ℕ) (xLP : ι → ℝ) : List (Finset ι) :=
  contiguousCoversList a b (sortDescBy a (activeSupport xLP))

lemma contiguousCovers_def {ι : Type*} [Fintype ι] [LinearOrder ι]
    (a : ι → ℕ) (b : ℕ) (xLP : ι → ℝ) :
    contiguousCovers a b xLP = contiguousCoversList a b (sortDescBy a (activeSupport xLP)) := by
  rfl

theorem contiguousCovers_isMinimalCover {ι : Type*} [Fintype ι] [LinearOrder ι]
    {a : ι → ℕ} {b : ℕ} {xLP : ι → ℝ} {C : Finset ι} (hC : C ∈ contiguousCovers a b xLP) :
    IsMinimalCover a b C ∧ C ⊆ activeSupport xLP := by
  rw [contiguousCovers_def, contiguousCoversList_def, List.mem_filterMap] at hC
  obtain ⟨i, _, hi⟩ := hC
  let L := sortDescBy a (activeSupport xLP)
  obtain ⟨hMin, hSub⟩ := minimalPrefixCover_isMinimalCover
    ((sortDescBy_nodup a _).sublist (List.drop_sublist i L))
    ((sortDescBy_pairwise_le a _).sublist (List.drop_sublist i L)) hi
  refine ⟨hMin, hSub.trans fun _ hx ↦ ?_⟩
  rw [← toFinset_sortDescBy a (activeSupport xLP), List.mem_toFinset]
  exact (List.drop_sublist i L).subset (List.mem_toFinset.mp hx)

/-- Minimal `k ∈ [j + 1, L.length)` yielding a minimal cover `{L[i]} ∪ {L[j], ..., L[k]}`. -/
def spreadCoverAt {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (b : ℕ) (L : List ι)
    (i j : ℕ) : Option (Finset ι) :=
  if hi : i < L.length then
    ((List.range L.length).drop (j + 1)).findSome? fun k ↦
      let C := insert L[i] ((L.drop j).take (k + 1 - j)).toFinset
      if decide (b < ∑ m ∈ C, a m ∧ ∀ x ∈ C, ∑ m ∈ C.erase x, a m ≤ b) then some C else none
  else none

lemma spreadCoverAt_def {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (b : ℕ) (L : List ι) (i j : ℕ) :
    spreadCoverAt a b L i j =
      if hi : i < L.length then
        ((List.range L.length).drop (j + 1)).findSome? fun k ↦
          let C := insert L[i] ((L.drop j).take (k + 1 - j)).toFinset
          if decide (b < ∑ m ∈ C, a m ∧ ∀ x ∈ C, ∑ m ∈ C.erase x, a m ≤ b) then some C
          else none
      else none := by rfl

/-- Spread cover with head `L[i]`, choosing the maximal `j > i` admitting a minimal cover. -/
def spreadCoverForHead {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (b : ℕ) (L : List ι)
    (i : ℕ) : Option (Finset ι) :=
  (((List.range L.length).drop (i + 1)).reverse).findSome? (spreadCoverAt a b L i)

lemma spreadCoverForHead_def {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (b : ℕ) (L : List ι)
    (i : ℕ) :
    spreadCoverForHead a b L i =
      (((List.range L.length).drop (i + 1)).reverse).findSome? (spreadCoverAt a b L i) := by rfl

/-- Spread cover cuts generated from a weight-descending list `L`. -/
def spreadCoversList {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (b : ℕ) (L : List ι) :
    List (Finset ι) :=
  (List.range L.length).filterMap (spreadCoverForHead a b L)

lemma spreadCoversList_def {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (b : ℕ) (L : List ι) :
    spreadCoversList a b L = (List.range L.length).filterMap (spreadCoverForHead a b L) := by rfl

/-- **Spread covers** generated from the active LP support `activeSupport xLP`. -/
noncomputable def spreadCovers {ι : Type*} [Fintype ι] [LinearOrder ι]
    (a : ι → ℕ) (b : ℕ) (xLP : ι → ℝ) : List (Finset ι) :=
  spreadCoversList a b (sortDescBy a (activeSupport xLP))

lemma spreadCovers_def {ι : Type*} [Fintype ι] [LinearOrder ι]
    (a : ι → ℕ) (b : ℕ) (xLP : ι → ℝ) :
    spreadCovers a b xLP = spreadCoversList a b (sortDescBy a (activeSupport xLP)) := by rfl

private lemma mem_drop_range_of_bounds {n j k : ℕ} (hjk : j ≤ k) (hkn : k < n) :
    k ∈ (List.range n).drop j := by
  have hlen : k - j < ((List.range n).drop j).length := by
    rw [List.length_drop, List.length_range]; omega
  have hget : ((List.range n).drop j)[k - j]'hlen = k := by
    rw [List.getElem_drop, List.getElem_range]; omega
  exact hget ▸ List.getElem_mem hlen

private lemma pairwise_lt_drop_range (n j : ℕ) : ((List.range n).drop j).Pairwise (· < ·) :=
  (List.pairwise_iff_getElem.mpr fun _ _ _ _ h ↦ by simpa using h).sublist (List.drop_sublist j _)

private lemma spreadCoverAt_spec {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {L : List ι} {i j : ℕ} {C : Finset ι} (hC : spreadCoverAt a b L i j = some C) :
    ∃ (hi : i < L.length) (k : ℕ), j < k ∧ k < L.length ∧
      C = insert L[i] ((L.drop j).take (k + 1 - j)).toFinset ∧
      IsMinimalCover a b C ∧ C ⊆ L.toFinset ∧
      ∀ k', j < k' → k' < k →
        ¬ IsMinimalCover a b (insert L[i] ((L.drop j).take (k' + 1 - j)).toFinset) := by
  rw [spreadCoverAt_def] at hC; split_ifs at hC with hi
  obtain ⟨l₁, k, l₂, hEq, hSome, hNone⟩ := List.findSome?_eq_some_iff.mp hC
  have hk_lt : k < L.length :=
    List.mem_range.mp ((List.drop_subset (j + 1) _) (hEq ▸ List.mem_append.mpr (Or.inr (by simp))))
  have hjk : j < k := by
    have hlt_len : l₁.length < ((List.range L.length).drop (j + 1)).length := by rw [hEq]; simp
    have hget : ((List.range L.length).drop (j + 1))[l₁.length]'hlt_len = k := by simp [hEq]
    rw [List.getElem_drop, List.getElem_range] at hget; omega
  dsimp only at hSome; split_ifs at hSome with hMinB
  obtain rfl := Option.some.inj hSome
  have hMin : IsMinimalCover a b (insert L[i] ((L.drop j).take (k + 1 - j)).toFinset) := by
    rw [isMinimalCover_iff, isCover_iff]; exact decide_eq_true_eq.mp hMinB
  have hSub : insert L[i] ((L.drop j).take (k + 1 - j)).toFinset ⊆ L.toFinset := fun x hx ↦ by
    rw [Finset.mem_insert] at hx; rw [List.mem_toFinset]
    exact hx.elim (fun h ↦ h ▸ List.getElem_mem hi)
      fun h ↦ (List.drop_subset j L) ((List.take_subset _ _) (List.mem_toFinset.mp h))
  refine ⟨hi, k, hjk, hk_lt, rfl, hMin, hSub, fun k' hjk' hk'k hMin' ↦ ?_⟩
  have hpair := hEq ▸ pairwise_lt_drop_range L.length (j + 1)
  have hk'_mem := hEq ▸ mem_drop_range_of_bounds hjk' (hk'k.trans hk_lt)
  have hk'_in_l₁ : k' ∈ l₁ := by
    rcases List.mem_append.mp hk'_mem with hl₁ | hl₂
    · exact hl₁
    · rcases List.mem_cons.mp hl₂ with rfl | hk'_l₂
      · exact absurd hk'k (lt_irrefl _)
      · exact absurd (hk'k.trans
          ((List.pairwise_cons.mp (List.pairwise_append.mp hpair).2.1).1 k' hk'_l₂)) (lt_irrefl _)
  have hnone' := hNone k' hk'_in_l₁
  dsimp only at hnone'; split_ifs at hnone' with hB'
  rw [isMinimalCover_iff, isCover_iff] at hMin'
  exact absurd (decide_eq_true hMin') hB'

theorem spreadCoverForHead_spec {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {L : List ι} {i : ℕ} {C : Finset ι} (hC : spreadCoverForHead a b L i = some C) :
    ∃ (hi : i < L.length) (j k : ℕ), i < j ∧ j < k ∧ k < L.length ∧
      C = insert L[i] ((L.drop j).take (k + 1 - j)).toFinset ∧
      IsMinimalCover a b C ∧ C ⊆ L.toFinset ∧
      (∀ k', j < k' → k' < k →
        ¬ IsMinimalCover a b (insert L[i] ((L.drop j).take (k' + 1 - j)).toFinset)) ∧
      (∀ j', j < j' → j' < L.length → spreadCoverAt a b L i j' = none) := by
  rw [spreadCoverForHead_def] at hC
  obtain ⟨l₁, j, l₂, hEq, hSome, hNone⟩ := List.findSome?_eq_some_iff.mp hC
  obtain ⟨hi, k, hjk, hk_lt, rfl, hMin, hSub, hk_min⟩ := spreadCoverAt_spec hSome
  have hij : i < j := by
    obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp
      (List.mem_reverse.mp (hEq ▸ List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
    rw [List.getElem_drop, List.getElem_range] at hm_eq; omega
  refine ⟨hi, j, k, hij, hjk, hk_lt, rfl, hMin, hSub, hk_min, fun j' hjj' hj'_lt ↦ ?_⟩
  have hpair_rev : (((List.range L.length).drop (i + 1)).reverse).Pairwise (· > ·) :=
    List.pairwise_reverse.mpr ((pairwise_lt_drop_range L.length (i + 1)).imp fun h ↦ h)
  rw [hEq] at hpair_rev
  have hj'_mem : j' ∈ l₁ ++ j :: l₂ :=
    hEq ▸ List.mem_reverse.mpr (mem_drop_range_of_bounds (by omega) hj'_lt)
  have hj'_in_l₁ : j' ∈ l₁ := by
    rcases List.mem_append.mp hj'_mem with hl₁ | hl₂
    · exact hl₁
    · rcases List.mem_cons.mp hl₂ with rfl | hj'_l₂
      · exact absurd hjj' (lt_irrefl _)
      · exact absurd (hjj'.trans
          ((List.pairwise_cons.mp (List.pairwise_append.mp hpair_rev).2.1).1 j' hj'_l₂))
          (lt_irrefl _)
  exact hNone j' hj'_in_l₁

theorem spreadCoverForHead_card_ge_three {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {L : List ι} (hNodup : L.Nodup) {i : ℕ} {C : Finset ι}
    (hC : spreadCoverForHead a b L i = some C) : 3 ≤ C.card := by
  obtain ⟨hi, j, k, hij, hjk, hk_lt, rfl, _, _, _, _⟩ := spreadCoverForHead_spec hC
  have hj_lt : j < L.length := hjk.trans hk_lt
  have hj_mem : L[j] ∈ (L.drop j).take (k + 1 - j) := by
    have h0 : 0 < ((L.drop j).take (k + 1 - j)).length := by
      simp only [List.length_take, List.length_drop]; omega
    have hget : ((L.drop j).take (k + 1 - j))[0]'h0 = L[j] := by
      simp [List.getElem_take, List.getElem_drop]
    exact hget ▸ List.getElem_mem h0
  have hk_mem : L[k] ∈ (L.drop j).take (k + 1 - j) := by
    have hkj : k - j < ((L.drop j).take (k + 1 - j)).length := by
      simp only [List.length_take, List.length_drop]; omega
    have hget : ((L.drop j).take (k + 1 - j))[k - j]'hkj = L[k] := by
      rw [List.getElem_take, List.getElem_drop]
      congr 1; omega
    exact hget ▸ List.getElem_mem hkj
  have hij_ne : L[i] ≠ L[j] := fun h ↦ by
    have := (List.Nodup.getElem_inj_iff hNodup).mp h; omega
  have hik_ne : L[i] ≠ L[k] := fun h ↦ by
    have := (List.Nodup.getElem_inj_iff hNodup).mp h; omega
  have hjk_ne : L[j] ≠ L[k] := fun h ↦ by
    have := (List.Nodup.getElem_inj_iff hNodup).mp h; omega
  have hsub : ({L[i], L[j], L[k]} : Finset ι) ⊆
      insert L[i] ((L.drop j).take (k + 1 - j)).toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (List.mem_toFinset.mpr hj_mem)
    · exact Or.inr (List.mem_toFinset.mpr hk_mem)
  have hcard : ({L[i], L[j], L[k]} : Finset ι).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hjk_ne]
    · simp [hij_ne, hik_ne]
  exact hcard ▸ Finset.card_le_card hsub

theorem spreadCovers_isMinimalCover {ι : Type*} [Fintype ι] [LinearOrder ι]
    {a : ι → ℕ} {b : ℕ} {xLP : ι → ℝ} {C : Finset ι} (hC : C ∈ spreadCovers a b xLP) :
    IsMinimalCover a b C ∧ C ⊆ activeSupport xLP := by
  rw [spreadCovers_def, spreadCoversList_def, List.mem_filterMap] at hC
  obtain ⟨_, _, hi⟩ := hC
  obtain ⟨_, _, _, _, _, _, rfl, hMin, hSub, _, _⟩ := spreadCoverForHead_spec hi
  exact ⟨hMin, hSub.trans fun _ hx ↦ mem_sortDescBy_iff.mp (List.mem_toFinset.mp hx)⟩

theorem spreadCovers_card_ge_three {ι : Type*} [Fintype ι] [LinearOrder ι]
    {a : ι → ℕ} {b : ℕ} {xLP : ι → ℝ} {C : Finset ι} (hC : C ∈ spreadCovers a b xLP) :
    3 ≤ C.card := by
  rw [spreadCovers_def, spreadCoversList_def, List.mem_filterMap] at hC
  obtain ⟨_, _, hi⟩ := hC
  exact spreadCoverForHead_card_ge_three (sortDescBy_nodup a (activeSupport xLP)) hi


/-- **Heaviest contiguous cover**: the contiguous minimal cover starting at index `0`. -/
noncomputable def heaviestContiguousCover {ι : Type*} [Fintype ι] [LinearOrder ι]
    (a : ι → ℕ) (b : ℕ) (xLP : ι → ℝ) : Option (Finset ι) :=
  minimalPrefixCover a b (sortDescBy a (activeSupport xLP))

lemma heaviestContiguousCover_def {ι : Type*} [Fintype ι] [LinearOrder ι]
    (a : ι → ℕ) (b : ℕ) (xLP : ι → ℝ) :
    heaviestContiguousCover a b xLP =
      minimalPrefixCover a b (sortDescBy a (activeSupport xLP)) := by rfl

theorem heaviestContiguousCover_eq_head? {ι : Type*} [Fintype ι] [LinearOrder ι]
    (a : ι → ℕ) (b : ℕ) (xLP : ι → ℝ) :
    heaviestContiguousCover a b xLP = (contiguousCovers a b xLP).head? := by
  rw [heaviestContiguousCover_def, contiguousCovers_def, contiguousCoversList_def]
  cases hL : sortDescBy a (activeSupport xLP) with
  | nil => simp [minimalPrefixCover_def, minimalPrefixList_nil]
  | cons x xs =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons]
    cases hm : minimalPrefixCover a b (x :: xs) with
    | some C => simp [hm]
    | none =>
      have hsum_le := minimalPrefixCover_eq_none_iff.mp hm
      have hfm : List.filterMap (fun i ↦ minimalPrefixCover a b ((x :: xs).drop i))
          ((List.range xs.length).map Nat.succ) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro k _; rw [minimalPrefixCover_eq_none_iff]
        exact (((List.drop_sublist k _).map a).sum_le_sum (fun _ _ ↦ Nat.zero_le _)).trans
          hsum_le
      simp [hm, hfm]

theorem heaviestContiguousCover_isMinimalCover {ι : Type*} [Fintype ι] [LinearOrder ι]
    {a : ι → ℕ} {b : ℕ} {xLP : ι → ℝ} {C : Finset ι}
    (hC : heaviestContiguousCover a b xLP = some C) :
    IsMinimalCover a b C ∧ C ⊆ activeSupport xLP := by
  rw [heaviestContiguousCover_eq_head?] at hC
  exact contiguousCovers_isMinimalCover (List.mem_of_mem_head? hC)

/-- Auxiliary accumulator loop for `evictLightest`. -/
def evictLightestAux {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (b : ℕ) :
    ℕ → List ι → Finset ι
  | _, [] => ∅
  | rem, x :: xs =>
    if b < rem - a x then evictLightestAux a b (rem - a x) xs
    else insert x (evictLightestAux a b rem xs)

lemma evictLightestAux_eq {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (b rem : ℕ) (L : List ι) :
    evictLightestAux a b rem L = match L with
      | [] => ∅
      | x :: xs =>
        if b < rem - a x then evictLightestAux a b (rem - a x) xs
        else insert x (evictLightestAux a b rem xs) := by
  cases L <;> rfl

private lemma evictLightestAux_props {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (b : ℕ) :
    ∀ (rem : ℕ) (L : List ι), L.Nodup → (L.map a).sum ≤ rem → b < rem →
      let R := evictLightestAux a b rem L
      let kept := rem - (L.map a).sum
      R ⊆ L.toFinset ∧ b < kept + ∑ y ∈ R, a y ∧
        ∀ y ∈ R, kept + ∑ z ∈ R, a z - a y ≤ b
  | _, [], _, _, hgt => by simp [evictLightestAux, hgt]
  | rem, x :: xs, hNodup, hSum, hgt => by
    obtain ⟨hx_not, hxs_nodup⟩ := List.nodup_cons.mp hNodup
    have hxs_sum : (xs.map a).sum ≤ rem := by
      simp only [List.map_cons, List.sum_cons] at hSum; omega
    have hxs_sub : (xs.map a).sum ≤ rem - a x := by
      simp only [List.map_cons, List.sum_cons] at hSum; omega
    dsimp only; rw [evictLightestAux]
    split_ifs with hdrop
    · obtain ⟨hsub, hcov, her⟩ :=
        evictLightestAux_props a b (rem - a x) xs hxs_nodup hxs_sub hdrop
      have hkept : rem - a x - (xs.map a).sum = rem - ((x :: xs).map a).sum := by
        simp only [List.map_cons, List.sum_cons]; omega
      rw [hkept] at hcov her
      exact ⟨hsub.trans (fun y hy ↦ by simp [List.mem_toFinset.mp hy]), hcov, her⟩
    · obtain ⟨hsub, hcov, her⟩ := evictLightestAux_props a b rem xs hxs_nodup hxs_sum hgt
      have hsum_ins : ∑ z ∈ insert x (evictLightestAux a b rem xs), a z =
          a x + ∑ z ∈ evictLightestAux a b rem xs, a z :=
        Finset.sum_insert fun hxR ↦ hx_not (List.mem_toFinset.mp (hsub hxR))
      have hkept : rem - (xs.map a).sum = rem - ((x :: xs).map a).sum + a x := by
        simp only [List.map_cons, List.sum_cons] at hSum ⊢; omega
      have hR'_le : ∑ z ∈ evictLightestAux a b rem xs, a z ≤ (xs.map a).sum :=
        (Finset.sum_le_sum_of_subset hsub).trans_eq (List.sum_toFinset a hxs_nodup)
      refine ⟨Finset.insert_subset_iff.mpr ⟨by simp, hsub.trans (fun y hy ↦ by simp [hy])⟩,
        by rw [hsum_ins]; rw [hkept] at hcov; omega, fun y hy ↦ ?_⟩
      rw [hsum_ins]; rcases Finset.mem_insert.mp hy with rfl | hy'
      · simp only [List.map_cons, List.sum_cons] at hSum ⊢; omega
      · have hy_le := her y hy'; rw [hkept] at hy_le; omega

/-- Evicts items in order from `L` while the remaining weight sum stays strictly above `b`. -/
def evictLightest {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (b : ℕ) (L : List ι) : Finset ι :=
  evictLightestAux a b (L.map a).sum L

lemma evictLightest_def {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (b : ℕ) (L : List ι) :
    evictLightest a b L = evictLightestAux a b (L.map a).sum L := by rfl

theorem evictLightest_isMinimalCover {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {L : List ι} (hNodup : L.Nodup) (hCover : b < (L.map a).sum) :
    IsMinimalCover a b (evictLightest a b L) ∧ evictLightest a b L ⊆ L.toFinset := by
  obtain ⟨hsub, hcov, her⟩ := evictLightestAux_props a b (L.map a).sum L hNodup le_rfl hCover
  rw [Nat.sub_self, zero_add] at hcov her; rw [← evictLightest_def] at hsub hcov her
  refine ⟨isMinimalCover_iff.mpr ⟨isCover_iff.mpr hcov, fun i hi ↦ ?_⟩, hsub⟩
  have hsum_er := Finset.sum_erase_add (evictLightest a b L) a hi
  have hi_le := her i hi; omega

private lemma minimalPrefix_evict_isMinimalCover {ι α : Type*} [Fintype ι] [LinearOrder ι]
    [LinearOrder α] {key : ι → α} {a : ι → ℕ} {b : ℕ} {xLP : ι → ℝ} {C : Finset ι}
    (hC : (minimalPrefixCover a b (sortDescBy key (activeSupport xLP))).map
      (fun S ↦ evictLightest a b (sortAscBy a S)) = some C) :
    IsMinimalCover a b C ∧ C ⊆ activeSupport xLP := by
  obtain ⟨S, hS, rfl⟩ := Option.map_eq_some_iff.mp hC
  obtain ⟨hSCov, hSSub⟩ := minimalPrefixCover_isCover (sortDescBy_nodup key _) hS
  have hLnodup := sortAscBy_nodup a S
  have hLsum : b < ((sortAscBy a S).map a).sum := by
    rw [← List.sum_toFinset a hLnodup, toFinset_sortAscBy]; exact isCover_iff.mp hSCov
  obtain ⟨hMin, hSub⟩ := evictLightest_isMinimalCover hLnodup hLsum
  rw [toFinset_sortAscBy] at hSub; rw [toFinset_sortDescBy] at hSSub
  exact ⟨hMin, hSub.trans hSSub⟩

/-- **Default cover**: sort `activeSupport xLP` descending by `xLP`, take the minimal cover
prefix, and evict lightest items first until minimal. -/
noncomputable def defaultCover {ι : Type*} [Fintype ι] [LinearOrder ι]
    (a : ι → ℕ) (b : ℕ) (xLP : ι → ℝ) : Option (Finset ι) :=
  (minimalPrefixCover a b (sortDescBy xLP (activeSupport xLP))).map
    fun S ↦ evictLightest a b (sortAscBy a S)

lemma defaultCover_def {ι : Type*} [Fintype ι] [LinearOrder ι]
    (a : ι → ℕ) (b : ℕ) (xLP : ι → ℝ) :
    defaultCover a b xLP = (minimalPrefixCover a b (sortDescBy xLP (activeSupport xLP))).map
      fun S ↦ evictLightest a b (sortAscBy a S) := by rfl

theorem defaultCover_isMinimalCover {ι : Type*} [Fintype ι] [LinearOrder ι]
    {a : ι → ℕ} {b : ℕ} {xLP : ι → ℝ} {C : Finset ι} (hC : defaultCover a b xLP = some C) :
    IsMinimalCover a b C ∧ C ⊆ activeSupport xLP :=
  minimalPrefix_evict_isMinimalCover (defaultCover_def a b xLP ▸ hC)

/-- **Bang-for-buck cover**: sort `activeSupport xLP` descending by `c i / a i`, take the minimal
cover prefix, and evict lightest items first until minimal. -/
noncomputable def bangForBuckCover {ι : Type*} [Fintype ι] [LinearOrder ι]
    (a : ι → ℕ) (b : ℕ) (c xLP : ι → ℝ) : Option (Finset ι) :=
  (minimalPrefixCover a b (sortDescBy (fun i ↦ c i / (a i : ℝ)) (activeSupport xLP))).map
    fun S ↦ evictLightest a b (sortAscBy a S)

lemma bangForBuckCover_def {ι : Type*} [Fintype ι] [LinearOrder ι]
    (a : ι → ℕ) (b : ℕ) (c xLP : ι → ℝ) :
    bangForBuckCover a b c xLP =
      (minimalPrefixCover a b (sortDescBy (fun i ↦ c i / (a i : ℝ)) (activeSupport xLP))).map
        fun S ↦ evictLightest a b (sortAscBy a S) := by rfl

theorem bangForBuckCover_isMinimalCover {ι : Type*} [Fintype ι] [LinearOrder ι]
    {a : ι → ℕ} {b : ℕ} {c xLP : ι → ℝ} {C : Finset ι}
    (hC : bangForBuckCover a b c xLP = some C) :
    IsMinimalCover a b C ∧ C ⊆ activeSupport xLP :=
  minimalPrefix_evict_isMinimalCover (bangForBuckCover_def a b c xLP ▸ hC)

/-- Five cover cut generation routines for knapsack constraints. -/
inductive CoverCutMethod : Type
  | contiguous | spread | heaviestContiguous | default | bangForBuck
  deriving DecidableEq, Repr

/-- Dispatches one of the five cover cut generation routines. -/
noncomputable def generateCovers {ι : Type*} [Fintype ι] [LinearOrder ι]
    (cm : CoverCutMethod) (a : ι → ℕ) (b : ℕ) (c xLP : ι → ℝ) : List (Finset ι) :=
  match cm with
  | .contiguous => contiguousCovers a b xLP
  | .spread => spreadCovers a b xLP
  | .heaviestContiguous => (heaviestContiguousCover a b xLP).toList
  | .default => (defaultCover a b xLP).toList
  | .bangForBuck => (bangForBuckCover a b c xLP).toList

lemma generateCovers_def {ι : Type*} [Fintype ι] [LinearOrder ι]
    (cm : CoverCutMethod) (a : ι → ℕ) (b : ℕ) (c xLP : ι → ℝ) :
    generateCovers cm a b c xLP = match cm with
      | .contiguous => contiguousCovers a b xLP
      | .spread => spreadCovers a b xLP
      | .heaviestContiguous => (heaviestContiguousCover a b xLP).toList
      | .default => (defaultCover a b xLP).toList
      | .bangForBuck => (bangForBuckCover a b c xLP).toList := by rfl

theorem generateCovers_isMinimalCover {ι : Type*} [Fintype ι] [LinearOrder ι]
    {cm : CoverCutMethod} {a : ι → ℕ} {b : ℕ} {c xLP : ι → ℝ} {C : Finset ι}
    (hC : C ∈ generateCovers cm a b c xLP) :
    IsMinimalCover a b C ∧ C ⊆ activeSupport xLP := by
  cases cm with
  | contiguous => exact contiguousCovers_isMinimalCover hC
  | spread => exact spreadCovers_isMinimalCover hC
  | heaviestContiguous => exact heaviestContiguousCover_isMinimalCover (Option.mem_toList.mp hC)
  | default => exact defaultCover_isMinimalCover (Option.mem_toList.mp hC)
  | bangForBuck => exact bangForBuckCover_isMinimalCover (Option.mem_toList.mp hC)

end CoverCutGeneration

section Section3Example

/-- Eight-variable knapsack weights for the fractional LP cover-cut benchmark instance. -/
def sec3Weights : Fin 8 → ℕ := ![10, 9, 8, 7, 6, 6, 5, 4]

lemma sec3Weights_def : sec3Weights = ![10, 9, 8, 7, 6, 6, 5, 4] := by rfl

/-- Fractional LP solution for the eight-variable cover-cut instance. -/
noncomputable def sec3XLP : Fin 8 → ℝ := ![1 / 10, 4 / 5, 7 / 10, 2 / 5, 0, 1, 1 / 5, 4 / 5]

lemma sec3XLP_def :
    sec3XLP = (![1 / 10, 4 / 5, 7 / 10, 2 / 5, 0, 1, 1 / 5, 4 / 5] : Fin 8 → ℝ) := by rfl

/-- Objective coefficients for the eight-variable cover-cut instance. -/
noncomputable def sec3Obj : Fin 8 → ℝ := ![5, 7, 9, 1, 2, 6, 6, 5]

lemma sec3Obj_def : sec3Obj = (![5, 7, 9, 1, 2, 6, 6, 5] : Fin 8 → ℝ) := by rfl

/-- Exact verification across all five cover cut generation methods on the eight-variable
instance. -/
theorem section3_example :
    activeSupport sec3XLP = ({0, 1, 2, 3, 5, 6, 7} : Finset (Fin 8)) ∧
      contiguousCovers sec3Weights 26 sec3XLP =
        [({0, 1, 2} : Finset (Fin 8)), {1, 2, 3, 5}, {2, 3, 5, 6, 7}] ∧
      spreadCovers sec3Weights 26 sec3XLP =
        [({0, 3, 5, 6} : Finset (Fin 8)), {1, 3, 5, 6}, {2, 3, 5, 6, 7}] ∧
      heaviestContiguousCover sec3Weights 26 sec3XLP = some ({0, 1, 2} : Finset (Fin 8)) ∧
      defaultCover sec3Weights 26 sec3XLP = some ({1, 2, 5, 7} : Finset (Fin 8)) ∧
      bangForBuckCover sec3Weights 26 sec3Obj sec3XLP = some ({1, 2, 5, 6} : Finset (Fin 8)) := by
  have hAct : activeSupport sec3XLP = ({0, 1, 2, 3, 5, 6, 7} : Finset (Fin 8)) := by
    ext i; rw [mem_activeSupport_iff]; fin_cases i <;> simp [sec3XLP_def]
  have hSortWt : sortDescBy sec3Weights (activeSupport sec3XLP) = [0, 1, 2, 3, 5, 6, 7] := by
    refine sortDescBy_eq_of sec3Weights _ (by decide) (by rw [hAct]; decide) ?_
    simp [descKeyRel_iff, sec3Weights_def]
  have hSortXLP : sortDescBy sec3XLP (activeSupport sec3XLP) = [5, 1, 7, 2, 3, 6, 0] := by
    refine sortDescBy_eq_of sec3XLP _ (by decide) (by rw [hAct]; decide) ?_
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, descKeyRel_iff, sec3XLP_def]; norm_num
  have hSortBFB : sortDescBy (fun i ↦ sec3Obj i / (sec3Weights i : ℝ))
      (activeSupport sec3XLP) = [7, 6, 2, 5, 1, 0, 3] := by
    refine sortDescBy_eq_of _ _ (by decide) (by rw [hAct]; decide) ?_
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, descKeyRel_iff, sec3Obj_def, sec3Weights_def]
    norm_num
  have hDefault : defaultCover sec3Weights 26 sec3XLP = some ({1, 2, 5, 7} : Finset (Fin 8)) := by
    have hPre : minimalPrefixCover sec3Weights 26 [5, 1, 7, 2, 3, 6, 0] =
        some ({5, 1, 7, 2} : Finset (Fin 8)) := by decide
    have hAsc : sortAscBy sec3Weights ({5, 1, 7, 2} : Finset (Fin 8)) = [7, 5, 2, 1] := by
      refine sortAscBy_eq_of sec3Weights _ (by decide) (by decide) ?_
      simp [ascKeyRel_iff, sec3Weights_def]
    rw [defaultCover_def, hSortXLP, hPre, Option.map_some, hAsc]; decide
  have hBFB : bangForBuckCover sec3Weights 26 sec3Obj sec3XLP =
      some ({1, 2, 5, 6} : Finset (Fin 8)) := by
    have hPre : minimalPrefixCover sec3Weights 26 [7, 6, 2, 5, 1, 0, 3] =
        some ({7, 6, 2, 5, 1} : Finset (Fin 8)) := by decide
    have hAsc : sortAscBy sec3Weights ({7, 6, 2, 5, 1} : Finset (Fin 8)) = [7, 6, 5, 2, 1] := by
      refine sortAscBy_eq_of sec3Weights _ (by decide) (by decide) ?_
      simp [ascKeyRel_iff, sec3Weights_def]
    rw [bangForBuckCover_def, hSortBFB, hPre, Option.map_some, hAsc]; decide
  refine ⟨hAct, ?_, ?_, ?_, hDefault, hBFB⟩
  · rw [contiguousCovers_def, hSortWt]; decide
  · rw [spreadCovers_def, hSortWt]; decide
  · rw [heaviestContiguousCover_def, hSortWt]; decide

end Section3Example

section LiftingAndBranchAndCut

/-- Sequence-independent lifting methods for cover inequalities (`gns`, `pc`, and `smart`). -/
inductive LiftingMethod : Type
  | gns | pc | smart
  deriving DecidableEq, Repr

/-- Lifted cover inequality coefficients produced by GNS lifting `gnsPaperLiftingFn`. -/
noncomputable def gnsCutCoeffs {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (b : ℕ)
    (C : Finset ι) : ι → ℝ :=
  liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ)

lemma gnsCutCoeffs_def {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    gnsCutCoeffs a b C = liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ) := by rfl

@[simp] lemma gnsCutCoeffs_apply {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (b : ℕ)
    (C : Finset ι) (j : ι) :
    gnsCutCoeffs a b C j = if j ∈ C then 1 else gnsPaperLiftingFn a b C (a j : ℝ) := by
  rw [gnsCutCoeffs_def, liftedCutCoeffs_def]

/-- Lifted cover inequality coefficients produced by PC lifting `pcLiftingFn`. -/
noncomputable def pcCutCoeffs {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (b : ℕ)
    (C : Finset ι) : ι → ℝ :=
  liftedCutCoeffs C fun j ↦ pcLiftingFn a b C (a j : ℝ)

lemma pcCutCoeffs_def {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    pcCutCoeffs a b C = liftedCutCoeffs C fun j ↦ pcLiftingFn a b C (a j : ℝ) := by rfl

@[simp] lemma pcCutCoeffs_apply {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (b : ℕ)
    (C : Finset ι) (j : ι) :
    pcCutCoeffs a b C j = if j ∈ C then 1 else pcLiftingFn a b C (a j : ℝ) := by
  rw [pcCutCoeffs_def, liftedCutCoeffs_def]

/-- Applies lifting method `m` (`gns`, `pc`, or `smart`) to minimal cover `C` of `(a, b)`. -/
noncomputable def applyLiftingMethod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : LiftingMethod) (a : ι → ℕ) (b : ℕ) (C : Finset ι) : List (ι → ℝ) :=
  let gnsCut := gnsCutCoeffs a b C
  let pcCut := pcCutCoeffs a b C
  let β : ℝ := (C.card : ℝ) - 1
  match m with
  | .gns => [gnsCut]
  | .pc =>
    if guRho a b C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C then [pcCut] else [gnsCut]
  | .smart =>
    if guRho a b C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C then
      @ite (List (ι → ℝ)) (CutDominates pcCut gnsCut β β) (Classical.propDecidable _)
        [pcCut]
        (@ite (List (ι → ℝ)) (CutDominates gnsCut pcCut β β) (Classical.propDecidable _)
          [gnsCut] [pcCut, gnsCut])
    else [gnsCut]

lemma applyLiftingMethod_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : LiftingMethod) (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    applyLiftingMethod m a b C =
      let gnsCut := gnsCutCoeffs a b C
      let pcCut := pcCutCoeffs a b C
      let β : ℝ := (C.card : ℝ) - 1
      match m with
      | .gns => [gnsCut]
      | .pc =>
        if guRho a b C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C then [pcCut] else [gnsCut]
      | .smart =>
        if guRho a b C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C then
          @ite (List (ι → ℝ)) (CutDominates pcCut gnsCut β β) (Classical.propDecidable _)
            [pcCut]
            (@ite (List (ι → ℝ)) (CutDominates gnsCut pcCut β β) (Classical.propDecidable _)
              [gnsCut] [pcCut, gnsCut])
        else [gnsCut] := by rfl

lemma applyLiftingMethod_mem_cases {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : LiftingMethod} {a : ι → ℕ} {b : ℕ} {C : Finset ι} {γ : ι → ℝ}
    (hγ : γ ∈ applyLiftingMethod m a b C) :
    γ = gnsCutCoeffs a b C ∨
      (guRho a b C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C ∧ γ = pcCutCoeffs a b C) := by
  rw [applyLiftingMethod_def] at hγ
  cases m with
  | gns => simp only [List.mem_singleton] at hγ; exact Or.inl hγ
  | pc =>
    dsimp only at hγ; split_ifs at hγ with hμρ
    · simp only [List.mem_singleton] at hγ; exact Or.inr ⟨hμρ, hγ⟩
    · simp only [List.mem_singleton] at hγ; exact Or.inl hγ
  | smart =>
    dsimp only at hγ; split_ifs at hγ with hμρ hdom1 hdom2
    · simp only [List.mem_singleton] at hγ; exact Or.inr ⟨hμρ, hγ⟩
    · simp only [List.mem_singleton] at hγ; exact Or.inl hγ
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
      exact hγ.elim (fun h ↦ Or.inr ⟨hμρ, h⟩) Or.inl
    · simp only [List.mem_singleton] at hγ; exact Or.inl hγ

lemma applyLiftingMethod_eq_on_cover {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : LiftingMethod} {a : ι → ℕ} {b : ℕ} {C : Finset ι} {γ : ι → ℝ}
    (hγ : γ ∈ applyLiftingMethod m a b C) {j : ι} (hj : j ∈ C) : γ j = 1 := by
  rcases applyLiftingMethod_mem_cases hγ with rfl | ⟨_, rfl⟩ <;> simp [hj]

lemma applyLiftingMethod_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : LiftingMethod} {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : C.Nonempty) {γ : ι → ℝ}
    (hγ : γ ∈ applyLiftingMethod m a b C) : γ ≠ 0 := fun h0 ↦ by
  obtain ⟨j, hj⟩ := hC; have h1 := applyLiftingMethod_eq_on_cover hγ hj
  rw [h0] at h1; norm_num at h1

/-- Every lifted cut produced by `applyLiftingMethod` on a minimal cover `C` is valid on
`knapsackPolytope a b`. -/
theorem applyLiftingMethod_valid {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : LiftingMethod} {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C)
    {γ : ι → ℝ} (hγ : γ ∈ applyLiftingMethod m a b C)
    {x : ι → ℝ} (hx : x ∈ knapsackPolytope a b) :
    ∑ j, γ j * x j ≤ (C.card : ℝ) - 1 := by
  rcases applyLiftingMethod_mem_cases hγ with rfl | ⟨hμρ, rfl⟩
  · rw [gnsCutCoeffs_def, sum_liftedCutCoeffs_mul]
    simpa only [gnsPaperLiftingFn_def] using gns_lifting_valid hC hx
  · rw [pcCutCoeffs_def, sum_liftedCutCoeffs_mul]
    exact pcLiftingFn_valid_knapsackPolytope hC hμρ hx

/-- In the `smart` method, `PC` dominates `GNS` on `[0, 1]^ι` iff
`gnsPaperLiftingFn a b C (a j) ≤ pcLiftingFn a b C (a j)` for all `j ∉ C`. -/
theorem cutDominates_pc_gns_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C) :
    CutDominates (pcCutCoeffs a b C) (gnsCutCoeffs a b C)
        ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) ↔
      ∀ j ∉ C, gnsPaperLiftingFn a b C (a j : ℝ) ≤ pcLiftingFn a b C (a j : ℝ) := by
  rw [pcCutCoeffs_def, gnsCutCoeffs_def]
  exact cutDominates_liftedCut_iff hC.nonempty fun _ _ ↦
    pcLiftingFn_mem_Icc hC (Nat.cast_nonneg _)

/-- In the `smart` method, `GNS` dominates `PC` on `[0, 1]^ι` iff
`pcLiftingFn a b C (a j) ≤ gnsPaperLiftingFn a b C (a j)` for all `j ∉ C`. -/
theorem cutDominates_gns_pc_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C) :
    CutDominates (gnsCutCoeffs a b C) (pcCutCoeffs a b C)
        ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) ↔
      ∀ j ∉ C, pcLiftingFn a b C (a j : ℝ) ≤ gnsPaperLiftingFn a b C (a j : ℝ) := by
  rw [gnsCutCoeffs_def, pcCutCoeffs_def]
  exact cutDominates_liftedCut_iff hC.nonempty fun _ _ ↦
    gnsPaperLiftingFn_mem_Icc hC (Nat.cast_nonneg _)

/-- The `smart` lifting method never returns two distinct cuts with one dominating the other. -/
theorem applyLiftingMethod_smart_no_dom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι} {γ₁ γ₂ : ι → ℝ}
    (h1 : γ₁ ∈ applyLiftingMethod .smart a b C)
    (h2 : γ₂ ∈ applyLiftingMethod .smart a b C) (hne : γ₁ ≠ γ₂) :
    ¬ CutDominates γ₁ γ₂ ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) := by
  rw [applyLiftingMethod_def] at h1 h2; dsimp only at h1 h2
  split_ifs at h1 h2 with hμρ hdom1 hdom2
  · simp only [List.mem_singleton] at h1 h2; exact absurd (h1.trans h2.symm) hne
  · simp only [List.mem_singleton] at h1 h2; exact absurd (h1.trans h2.symm) hne
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    exacts [absurd rfl hne, hdom1, hdom2, absurd rfl hne]
  · simp only [List.mem_singleton] at h1 h2; exact absurd (h1.trans h2.symm) hne

/-- Candidate separating lifted cover cuts generated across all `m` knapsack constraints for
cover cut method `cm` and lifting method `lm`, deduplicated as a set matching Algorithm 1. -/
noncomputable def candidateCuts {ι : Type*} [Fintype ι] [LinearOrder ι]
    (m : ℕ) (a : Fin m → ι → ℕ) (b : Fin m → ℕ)
    (cm : CoverCutMethod) (lm : LiftingMethod) (c xLP : ι → ℝ) : List ((ι → ℝ) × ℝ) :=
  @List.dedup _ (Classical.decEq ((ι → ℝ) × ℝ))
    ((List.finRange m).flatMap fun r ↦
      (generateCovers cm (a r) (b r) c xLP).flatMap fun C ↦
        (applyLiftingMethod lm (a r) (b r) C).filterMap fun γ ↦
          let β : ℝ := (C.card : ℝ) - 1
          if β < ∑ j, γ j * xLP j then some (γ, β) else none)

lemma candidateCuts_def {ι : Type*} [Fintype ι] [LinearOrder ι]
    (m : ℕ) (a : Fin m → ι → ℕ) (b : Fin m → ℕ)
    (cm : CoverCutMethod) (lm : LiftingMethod) (c xLP : ι → ℝ) :
    candidateCuts m a b cm lm c xLP =
      @List.dedup _ (Classical.decEq ((ι → ℝ) × ℝ))
        ((List.finRange m).flatMap fun r ↦
          (generateCovers cm (a r) (b r) c xLP).flatMap fun C ↦
            (applyLiftingMethod lm (a r) (b r) C).filterMap fun γ ↦
              let β : ℝ := (C.card : ℝ) - 1
              if β < ∑ j, γ j * xLP j then some (γ, β) else none) := by rfl

theorem candidateCuts_nodup {ι : Type*} [Fintype ι] [LinearOrder ι]
    (m : ℕ) (a : Fin m → ι → ℕ) (b : Fin m → ℕ)
    (cm : CoverCutMethod) (lm : LiftingMethod) (c xLP : ι → ℝ) :
    (candidateCuts m a b cm lm c xLP).Nodup := by
  rw [candidateCuts_def]
  exact @List.nodup_dedup _ (Classical.decEq ((ι → ℝ) × ℝ)) _

/-- Branch-and-cut node cut selector: generates separating candidate lifted cover cuts across
all `m` constraints, sorts descending by `Optimization.cutEfficacy`, and keeps the top `ℓ` cuts. -/
noncomputable def branchAndCutNodeCuts {ι : Type*} [Fintype ι] [LinearOrder ι]
    (m : ℕ) (a : Fin m → ι → ℕ) (b : Fin m → ℕ)
    (cm : CoverCutMethod) (lm : LiftingMethod) (c xLP : ι → ℝ) (ℓ : ℕ) :
    List ((ι → ℝ) × ℝ) :=
  ((candidateCuts m a b cm lm c xLP).mergeSort
    (fun u v ↦
      decide (Optimization.cutEfficacy v.1 v.2 xLP ≤
        Optimization.cutEfficacy u.1 u.2 xLP))).take ℓ

lemma branchAndCutNodeCuts_def {ι : Type*} [Fintype ι] [LinearOrder ι]
    (m : ℕ) (a : Fin m → ι → ℕ) (b : Fin m → ℕ)
    (cm : CoverCutMethod) (lm : LiftingMethod) (c xLP : ι → ℝ) (ℓ : ℕ) :
    branchAndCutNodeCuts m a b cm lm c xLP ℓ =
      ((candidateCuts m a b cm lm c xLP).mergeSort
        (fun u v ↦
          decide (Optimization.cutEfficacy v.1 v.2 xLP ≤
            Optimization.cutEfficacy u.1 u.2 xLP))).take ℓ := by rfl

theorem branchAndCutNodeCuts_nodup {ι : Type*} [Fintype ι] [LinearOrder ι]
    (m : ℕ) (a : Fin m → ι → ℕ) (b : Fin m → ℕ)
    (cm : CoverCutMethod) (lm : LiftingMethod) (c xLP : ι → ℝ) (ℓ : ℕ) :
    (branchAndCutNodeCuts m a b cm lm c xLP ℓ).Nodup := by
  rw [branchAndCutNodeCuts_def]
  exact ((List.mergeSort_perm _ _).nodup_iff.mpr (candidateCuts_nodup m a b cm lm c xLP)).take

theorem branchAndCutNodeCuts_length {ι : Type*} [Fintype ι] [LinearOrder ι]
    (m : ℕ) (a : Fin m → ι → ℕ) (b : Fin m → ℕ)
    (cm : CoverCutMethod) (lm : LiftingMethod) (c xLP : ι → ℝ) (ℓ : ℕ) :
    (branchAndCutNodeCuts m a b cm lm c xLP ℓ).length =
      min ℓ (candidateCuts m a b cm lm c xLP).length := by
  rw [branchAndCutNodeCuts_def, List.length_take, List.length_mergeSort]

/-- Soundness, positive Euclidean halfspace distance/efficacy, and efficacy-maximality of the
branch-and-cut node selector `branchAndCutNodeCuts` across all five cover cut generation routines
and all three lifting methods. -/
theorem branchAndCutNodeCuts_sound {ι : Type*} [Fintype ι] [LinearOrder ι]
    {m : ℕ} {a : Fin m → ι → ℕ} {b : Fin m → ℕ}
    {cm : CoverCutMethod} {lm : LiftingMethod} {c xLP : ι → ℝ} {ℓ : ℕ} :
    let cuts := branchAndCutNodeCuts m a b cm lm c xLP ℓ
    let cands := candidateCuts m a b cm lm c xLP
    cuts.length ≤ ℓ ∧
      ∀ p ∈ cuts,
        p.2 < ∑ j, p.1 j * xLP j ∧
        p.1 ≠ 0 ∧
        0 < Optimization.cutEfficacy p.1 p.2 xLP ∧
        Optimization.cutEfficacy p.1 p.2 xLP =
          Metric.infDist (WithLp.toLp 2 xLP)
            {y : EuclideanSpace ℝ ι | p.1 ⬝ᵥ WithLp.ofLp y ≤ p.2} ∧
        (∀ x ∈ ⋂ r : Fin m, knapsackPolytope (a r) (b r), ∑ j, p.1 j * x j ≤ p.2) ∧
        ∀ q ∈ cands, q ∉ cuts →
          Optimization.cutEfficacy q.1 q.2 xLP ≤ Optimization.cutEfficacy p.1 p.2 xLP := by
  intro cuts cands
  let leEff : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ → Bool :=
    fun u v ↦
      decide (Optimization.cutEfficacy v.1 v.2 xLP ≤ Optimization.cutEfficacy u.1 u.2 xLP)
  let sorted := cands.mergeSort leEff
  have hcuts_eq : cuts = sorted.take ℓ := branchAndCutNodeCuts_def m a b cm lm c xLP ℓ
  have hperm : sorted.Perm cands := List.mergeSort_perm cands leEff
  have hpair : sorted.Pairwise
      (fun u v ↦ Optimization.cutEfficacy v.1 v.2 xLP ≤ Optimization.cutEfficacy u.1 u.2 xLP) :=
    (List.pairwise_mergeSort
      (fun _ _ _ h1 h2 ↦ by simp only [leEff, decide_eq_true_eq] at h1 h2 ⊢; exact h2.trans h1)
      (fun _ _ ↦ by simp only [leEff, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      cands).imp fun h ↦ by simpa [leEff] using h
  refine ⟨by rw [hcuts_eq]; simp, fun p hp ↦ ?_⟩
  have hp_take : p ∈ sorted.take ℓ := hcuts_eq ▸ hp
  have hp_cands : p ∈ cands := hperm.mem_iff.mp (List.take_subset ℓ sorted hp_take)
  rw [show cands = candidateCuts m a b cm lm c xLP from rfl, candidateCuts_def] at hp_cands
  rw [@List.mem_dedup _ (Classical.decEq ((ι → ℝ) × ℝ)) _ _, List.mem_flatMap] at hp_cands
  obtain ⟨r, _, hr⟩ := hp_cands
  rw [List.mem_flatMap] at hr; obtain ⟨C, hCmem, hC⟩ := hr
  rw [List.mem_filterMap] at hC; obtain ⟨γ, hγmem, hγ⟩ := hC
  dsimp only at hγ; split_ifs at hγ with hsep
  obtain rfl := Option.some.inj hγ
  have hCmin := (generateCovers_isMinimalCover hCmem).1
  have hγ_ne := applyLiftingMethod_ne_zero hCmin.nonempty hγmem
  have hsep_dot : (C.card : ℝ) - 1 < γ ⬝ᵥ xLP := hsep
  refine ⟨hsep, hγ_ne, (Optimization.cutEfficacy_pos_iff hγ_ne _ xLP).mpr hsep_dot,
    Optimization.cutEfficacy_eq_infDist_halfspace hγ_ne hsep_dot.le, fun x hx ↦ ?_,
    fun q hqc hqnot ↦ ?_⟩
  · exact applyLiftingMethod_valid hCmin hγmem (Set.mem_iInter.mp hx r)
  · have hsplit : sorted.take ℓ ++ sorted.drop ℓ = sorted := List.take_append_drop ℓ sorted
    have hq_drop : q ∈ sorted.drop ℓ := by
      rcases List.mem_append.mp (hsplit.symm ▸ hperm.mem_iff.mpr hqc) with hq1 | hq2
      · exact absurd (hcuts_eq ▸ hq1) hqnot
      · exact hq2
    exact (List.pairwise_append.mp (hsplit ▸ hpair)).2.2 (γ, (C.card : ℝ) - 1) hp_take q hq_drop

end LiftingAndBranchAndCut

end Papers.arxiv_2401_13773
