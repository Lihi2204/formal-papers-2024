module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hansen Shieh, Michael Yang, Ashley Yu,
   "Stack-Sorting with Dotted-Pattern-Avoiding Stacks", arXiv:2411.11914 (v2),
   https://arxiv.org/abs/2411.11914. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.StackSort
public import PaperLib.Combinatorics.PermutationPattern.TopStatistics
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Dotted-Pattern Avoidance, Stack-Sorting Maps, and Order

Core definitions and basic theorems for *Stack-Sorting with Dotted-Pattern-Avoiding Stacks*
(`arXiv:2411.11914v2`), stated on the canonical carriers `Equiv.Perm (Fin n)`, `PatternPerm`,
`IsOrderIsomorphic`, `Equiv.Perm.toWord`, `Equiv.Perm.ofWord`, and `Equiv.Perm.stackSort`.

## Main declarations

- **Barred and dotted patterns**: `BarredPattern`, `DottedPattern`, `listWeaklyAvoidsBarred`,
  `listAvoidsDotted`, `permWeaklyAvoidsBarred`, `permAvoidsDotted`, the four length-2 dotted
  patterns `dottedPattern1Dot2`, `dottedPatternDot12`, `dottedPattern2Dot1`,
  `dottedPatternDot21`, and index-pair / stack-push characterizations.
- **Dotted-pattern stack-sorting maps and machines**: `dottedStackSortAux`, `dottedStackSortList`,
  `dottedStackSort`, `oneDotTwoStackSort`, `dotOneTwoStackSort`, `twoDotOneStackSort`,
  `dotTwoOneStackSort`, `dottedMachine`, `oneDotTwoMachine`, `twoDotOneMachine`,
  `toWord_stackSort`, `toWord_oneDotTwoMachine`, `toWord_twoDotOneMachine`, the reduction
  theorem `oneDotTwoStackSort_eq_dotOneTwoStackSort` / `dotTwoOneStackSort_eq_twoDotOneStackSort`,
  and the Figure 2 witness `oneDotTwoStackSort_3124_witness`.
- **Sortability, order, and sortedness**: `IsMapTStackSortable`, `IsMapTSorted`,
  `IsMapPeriodicPt`, `orderOfSet`, `orderOfSetZero`, `IsHighlySorted`, `IsMinimallySorted`, and
  `IsMinimallySortedZero`.

## Source correspondence

Corresponds to `introduction.tex` and `nutsandbolts.tex` (`arXiv:2411.11914v2`):
- `introduction.tex:5,7`: `IsMapTStackSortable`, `IsMapTSorted`.
- `introduction.tex:95,97,99` and Figure 2: `BarredPattern`, `DottedPattern`,
  `listWeaklyAvoidsBarred`, `listAvoidsDotted`, `dottedStackSortList`, `dottedStackSort`,
  `dottedMachine`, and `oneDotTwoStackSort_3124_witness`.
- `nutsandbolts.tex:10,12,14`: `orderOfSet`, `IsHighlySorted`, `IsMinimallySorted`.
- Theorem 2.1 (`nutsandbolts.tex:18-22`): `oneDotTwoStackSort_eq_dotOneTwoStackSort` and
  `dotTwoOneStackSort_eq_twoDotOneStackSort`.
-/

public section

namespace Papers.arxiv_2411_11914

/-! ### 1. Barred and dotted pattern avoidance -/

section BarredAndDotted

/-- A barred permutation pattern `\bar{τ}` consists of a finite permutation `perm` together with
a subset `barred` of barred positions leaving at least one unbarred entry. -/
structure BarredPattern where
  /-- Underlying permutation pattern `τ`. -/
  perm : PatternPerm
  /-- Positions in `Fin perm.size` marked with a bar. -/
  barred : Finset (Fin perm.size)
  /-- At least one entry remains unbarred so `\hat{τ}` is nonempty. -/
  unbarred_nonempty : (Finset.univ \ barred).Nonempty

/-- The unbarred subpattern `\hat{τ}` obtained from `bp.perm` by deleting all barred entries. -/
def BarredPattern.unbarredPattern (bp : BarredPattern) : PatternPerm :=
  bp.perm.subperm (Finset.univ \ bp.barred) bp.unbarred_nonempty

@[simp] theorem BarredPattern.size_unbarredPattern (bp : BarredPattern) :
    bp.unbarredPattern.size = (Finset.univ \ bp.barred).card := by
  simp [BarredPattern.unbarredPattern]

/-- A dotted permutation pattern `\dot{τ}` consists of a finite permutation `perm` together with
a nonempty proper subset `dots` of dotted positions. -/
structure DottedPattern where
  /-- Underlying permutation pattern `τ`. -/
  perm : PatternPerm
  /-- Positions in `Fin perm.size` marked with a dot. -/
  dots : Finset (Fin perm.size)
  /-- At least one position is dotted. -/
  dots_nonempty : dots.Nonempty
  /-- At least one position is not dotted. -/
  dots_ssubset : dots ⊂ Finset.univ

/-- The barred pattern `\bar{τ}^j` obtained from a dotted pattern `dp` by barring a non-dotted
position `j ∉ dp.dots`. -/
def DottedPattern.barredVariant (dp : DottedPattern) (j : Fin dp.perm.size)
    (hj : j ∉ dp.dots) : BarredPattern where
  perm := dp.perm
  barred := {j}
  unbarred_nonempty := by
    obtain ⟨d, hd⟩ := dp.dots_nonempty
    exact ⟨d, Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ d, fun hdj ↦ hj (Finset.mem_singleton.mp hdj ▸ hd)⟩⟩

/-- A list `w : List α` over a linear order weakly avoids the barred pattern `bp` iff every
occurrence of the unbarred pattern `bp.unbarredPattern` in `w` extends to an occurrence of
`bp.perm` in `w`. -/
def listWeaklyAvoidsBarred {α : Type*} [LinearOrder α] (bp : BarredPattern)
    (w : List α) : Prop :=
  ∀ e : Fin bp.unbarredPattern.size → Fin w.length,
    StrictMono e → IsOrderIsomorphic (fun i ↦ w[e i]) bp.unbarredPattern.perm →
      ∃ f : Fin bp.perm.size → Fin w.length,
        StrictMono f ∧ IsOrderIsomorphic (fun i ↦ w[f i]) bp.perm.perm ∧ ∀ i, ∃ k, f k = e i

theorem listWeaklyAvoidsBarred_def {α : Type*} [LinearOrder α] (bp : BarredPattern)
    (w : List α) :
    listWeaklyAvoidsBarred bp w ↔
      ∀ e : Fin bp.unbarredPattern.size → Fin w.length,
        StrictMono e → IsOrderIsomorphic (fun i ↦ w[e i]) bp.unbarredPattern.perm →
          ∃ f : Fin bp.perm.size → Fin w.length,
            StrictMono f ∧ IsOrderIsomorphic (fun i ↦ w[f i]) bp.perm.perm ∧
              ∀ i, ∃ k, f k = e i := by rfl

/-- Computable decidability of `listWeaklyAvoidsBarred`. -/
instance instDecidableListWeaklyAvoidsBarred {α : Type*} [LinearOrder α]
    (bp : BarredPattern) (w : List α) : Decidable (listWeaklyAvoidsBarred bp w) :=
  inferInstanceAs (Decidable (∀ e : Fin bp.unbarredPattern.size → Fin w.length,
    (∀ a b, a < b → e a < e b) →
      (∀ i j, w[e i] < w[e j] ↔ bp.unbarredPattern.perm i < bp.unbarredPattern.perm j) →
      ∃ f : Fin bp.perm.size → Fin w.length,
        (∀ a b, a < b → f a < f b) ∧
          (∀ i j, w[f i] < w[f j] ↔ bp.perm.perm i < bp.perm.perm j) ∧ ∀ i, ∃ k, f k = e i))

/-- A list `w : List α` avoids the dotted pattern `dp` iff it weakly avoids `dp.barredVariant j hj`
for every non-dotted index `j ∉ dp.dots`. -/
def listAvoidsDotted {α : Type*} [LinearOrder α] (dp : DottedPattern) (w : List α) : Prop :=
  ∀ (j : Fin dp.perm.size) (hj : j ∉ dp.dots), listWeaklyAvoidsBarred (dp.barredVariant j hj) w

theorem listAvoidsDotted_def {α : Type*} [LinearOrder α] (dp : DottedPattern) (w : List α) :
    listAvoidsDotted dp w ↔
      ∀ (j : Fin dp.perm.size) (hj : j ∉ dp.dots),
        listWeaklyAvoidsBarred (dp.barredVariant j hj) w := by rfl

/-- Computable decidability of `listAvoidsDotted`. -/
instance instDecidableListAvoidsDotted {α : Type*} [LinearOrder α]
    (dp : DottedPattern) (w : List α) : Decidable (listAvoidsDotted dp w) :=
  inferInstanceAs (Decidable (∀ j : Fin dp.perm.size,
    ∀ hj : j ∉ dp.dots, listWeaklyAvoidsBarred (dp.barredVariant j hj) w))

/-- A permutation `ω : Equiv.Perm (Fin n)` weakly avoids the barred pattern `bp` iff its
one-line word `ω.toWord` weakly avoids `bp`. -/
def permWeaklyAvoidsBarred {n : ℕ} (bp : BarredPattern) (ω : Equiv.Perm (Fin n)) : Prop :=
  listWeaklyAvoidsBarred bp ω.toWord

/-- A permutation `ω : Equiv.Perm (Fin n)` avoids the dotted pattern `dp` iff its one-line word
`ω.toWord` avoids `dp`. -/
def permAvoidsDotted {n : ℕ} (dp : DottedPattern) (ω : Equiv.Perm (Fin n)) : Prop :=
  listAvoidsDotted dp ω.toWord

theorem permWeaklyAvoidsBarred_def {n : ℕ} (bp : BarredPattern) (ω : Equiv.Perm (Fin n)) :
    permWeaklyAvoidsBarred bp ω ↔ listWeaklyAvoidsBarred bp ω.toWord := by rfl

theorem permAvoidsDotted_def {n : ℕ} (dp : DottedPattern) (ω : Equiv.Perm (Fin n)) :
    permAvoidsDotted dp ω ↔ listAvoidsDotted dp ω.toWord := by rfl

private def mkLen2Dotted (p : PatternPerm) (hsz : p.size = 2) (d : Fin 2) : DottedPattern where
  perm := p
  dots := {d.cast hsz.symm}
  dots_nonempty := ⟨d.cast hsz.symm, Finset.mem_singleton_self _⟩
  dots_ssubset := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ ?_⟩
    let o : Fin 2 := ⟨1 - d.val, by omega⟩
    have ho : o.cast hsz.symm ∈ ({d.cast hsz.symm} : Finset (Fin p.size)) :=
      h.symm ▸ Finset.mem_univ _
    rw [Finset.mem_singleton, Fin.ext_iff] at ho
    dsimp [o] at ho
    omega

/-- The length-2 dotted pattern `1\dot{2}`. -/
def dottedPattern1Dot2 : DottedPattern :=
  mkLen2Dotted PatternPerm.perm12 PatternPerm.size_perm12 1

/-- The length-2 dotted pattern `\dot{1}2`. -/
def dottedPatternDot12 : DottedPattern :=
  mkLen2Dotted PatternPerm.perm12 PatternPerm.size_perm12 0

/-- The length-2 dotted pattern `2\dot{1}`. -/
def dottedPattern2Dot1 : DottedPattern :=
  mkLen2Dotted PatternPerm.perm21 PatternPerm.size_perm21 1

/-- The length-2 dotted pattern `\dot{2}1`. -/
def dottedPatternDot21 : DottedPattern :=
  mkLen2Dotted PatternPerm.perm21 PatternPerm.size_perm21 0

private lemma size_unbarred_of_size_two {dp : DottedPattern} (hsz : dp.perm.size = 2)
    {j : Fin dp.perm.size} (hj : j ∉ dp.dots) :
    (dp.barredVariant j hj).unbarredPattern.size = 1 := by
  have hc : (Finset.univ \ (dp.barredVariant j hj).barred).card = 1 := by
    change (Finset.univ \ ({j} : Finset (Fin dp.perm.size))).card = 1
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_singleton, hsz]
  simpa only [BarredPattern.size_unbarredPattern] using hc

private lemma listWeaklyAvoidsBarred_size_two_iff {α : Type*} [LinearOrder α]
    (bp : BarredPattern) (hsz2 : bp.perm.size = 2) (hsz1 : bp.unbarredPattern.size = 1)
    (w : List α) :
    listWeaklyAvoidsBarred bp w ↔
      ∀ i : Fin w.length, ∃ k : Fin w.length,
        (i < k ∧
          (w[i] < w[k] ↔ bp.perm.perm ⟨0, by omega⟩ < bp.perm.perm ⟨1, by omega⟩) ∧
          (w[k] < w[i] ↔ bp.perm.perm ⟨1, by omega⟩ < bp.perm.perm ⟨0, by omega⟩)) ∨
        (k < i ∧
          (w[k] < w[i] ↔ bp.perm.perm ⟨0, by omega⟩ < bp.perm.perm ⟨1, by omega⟩) ∧
          (w[i] < w[k] ↔ bp.perm.perm ⟨1, by omega⟩ < bp.perm.perm ⟨0, by omega⟩)) := by
  let p0 : Fin bp.perm.size := ⟨0, by omega⟩
  let p1 : Fin bp.perm.size := ⟨1, by omega⟩
  have h01 : p0 < p1 := Fin.lt_def.mpr Nat.zero_lt_one
  rw [listWeaklyAvoidsBarred_def]
  constructor
  · intro h i
    let e : Fin bp.unbarredPattern.size → Fin w.length := fun _ ↦ i
    have he_mono : StrictMono e := fun x y hxy ↦ by
      have hx := x.isLt; have hy := y.isLt; change x.val < y.val at hxy; omega
    have he_iso : IsOrderIsomorphic (fun t ↦ w[e t]) bp.unbarredPattern.perm := by
      intro x y
      have hxy : x = y := Fin.ext (by have := x.isLt; have := y.isLt; omega)
      subst hxy; exact ⟨fun h' ↦ absurd h' (lt_irrefl _), fun h' ↦ absurd h' (lt_irrefl _)⟩
    obtain ⟨f, hf_mono, hf_iso, hf_ext⟩ := h e he_mono he_iso
    obtain ⟨k0, hk0⟩ := hf_ext ⟨0, by omega⟩
    have hf01 : f p0 < f p1 := hf_mono h01
    have hw01 := hf_iso p0 p1
    have hw10 := hf_iso p1 p0
    have hk_cases : k0 = p0 ∨ k0 = p1 := by
      have := k0.isLt
      rcases (show k0.val = 0 ∨ k0.val = 1 by omega) with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    rcases hk_cases with rfl | rfl
    · have hk0' : f p0 = i := hk0
      exact ⟨f p1, Or.inl ⟨hk0' ▸ hf01, by rw [← hk0']; exact hw01, by rw [← hk0']; exact hw10⟩⟩
    · have hk0' : f p1 = i := hk0
      exact ⟨f p0, Or.inr ⟨hk0' ▸ hf01, by rw [← hk0']; exact hw01, by rw [← hk0']; exact hw10⟩⟩
  · intro h e _ _
    let i : Fin w.length := e ⟨0, by omega⟩
    have mk_iso : ∀ {u v : Fin w.length}, u < v →
        (w[u] < w[v] ↔ bp.perm.perm p0 < bp.perm.perm p1) →
        (w[v] < w[u] ↔ bp.perm.perm p1 < bp.perm.perm p0) →
        let f : Fin bp.perm.size → Fin w.length := fun t ↦ if t.val = 0 then u else v
        StrictMono f ∧ IsOrderIsomorphic (fun t ↦ w[f t]) bp.perm.perm := by
      intro u v huv hord01 hord10 f
      refine ⟨fun a b hab ↦ ?_, fun a b ↦ ?_⟩
      · have ha := a.isLt; have hb := b.isLt; change a.val < b.val at hab
        have ha0 : a.val = 0 := by omega
        have hb1 : b.val = 1 := by omega
        simp only [f, ha0, hb1, ↓reduceIte, one_ne_zero]
        exact huv
      · have ha : a = p0 ∨ a = p1 := by
          have := a.isLt
          rcases (show a.val = 0 ∨ a.val = 1 by omega) with h0 | h1
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext h1)
        have hb : b = p0 ∨ b = p1 := by
          have := b.isLt
          rcases (show b.val = 0 ∨ b.val = 1 by omega) with h0 | h1
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext h1)
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · simp
        · simpa [f, p0, p1] using hord01
        · simpa [f, p0, p1] using hord10
        · simp
    obtain ⟨k, ⟨hik, h01', h10'⟩ | ⟨hki, h01', h10'⟩⟩ := h i
    · refine ⟨fun t ↦ if t.val = 0 then i else k,
        (mk_iso hik h01' h10').1, (mk_iso hik h01' h10').2, fun r ↦ ?_⟩
      have hr : r = ⟨0, by omega⟩ := Fin.ext (by have := r.isLt; omega)
      subst hr; exact ⟨p0, by simp [p0, i]⟩
    · refine ⟨fun t ↦ if t.val = 0 then k else i,
        (mk_iso hki h01' h10').1, (mk_iso hki h01' h10').2, fun r ↦ ?_⟩
      have hr : r = ⟨0, by omega⟩ := Fin.ext (by have := r.isLt; omega)
      subst hr; exact ⟨p1, by simp [p1, i]⟩

private lemma listAvoidsDotted_mkLen2_iff {α : Type*} [LinearOrder α]
    (p : PatternPerm) (hsz : p.size = 2) (d : Fin 2) (w : List α) :
    listAvoidsDotted (mkLen2Dotted p hsz d) w ↔
      ∀ i : Fin w.length, ∃ k : Fin w.length,
        (i < k ∧
          (w[i] < w[k] ↔ p.perm ⟨0, by omega⟩ < p.perm ⟨1, by omega⟩) ∧
          (w[k] < w[i] ↔ p.perm ⟨1, by omega⟩ < p.perm ⟨0, by omega⟩)) ∨
        (k < i ∧
          (w[k] < w[i] ↔ p.perm ⟨0, by omega⟩ < p.perm ⟨1, by omega⟩) ∧
          (w[i] < w[k] ↔ p.perm ⟨1, by omega⟩ < p.perm ⟨0, by omega⟩)) := by
  let dp := mkLen2Dotted p hsz d
  let o : Fin 2 := ⟨1 - d.val, by omega⟩
  have ho : o.cast hsz.symm ∉ dp.dots := by
    change o.cast hsz.symm ∉ ({d.cast hsz.symm} : Finset (Fin p.size))
    rw [Finset.mem_singleton, Fin.ext_iff]
    dsimp [o]; omega
  rw [listAvoidsDotted_def]
  constructor
  · intro h
    exact (listWeaklyAvoidsBarred_size_two_iff (dp.barredVariant _ ho) hsz
      (size_unbarred_of_size_two hsz ho) w).mp (h _ ho)
  · intro h j hj
    exact (listWeaklyAvoidsBarred_size_two_iff (dp.barredVariant j hj) hsz
      (size_unbarred_of_size_two hsz hj) w).mpr h

private lemma perm12_zero_lt_one :
    PatternPerm.perm12.perm ⟨0, by rw [PatternPerm.size_perm12]; decide⟩ <
      PatternPerm.perm12.perm ⟨1, by rw [PatternPerm.size_perm12]; decide⟩ := by
  decide

private lemma perm21_one_lt_zero :
    PatternPerm.perm21.perm ⟨1, by rw [PatternPerm.size_perm21]; decide⟩ <
      PatternPerm.perm21.perm ⟨0, by rw [PatternPerm.size_perm21]; decide⟩ := by
  decide

private lemma listAvoidsDotted_perm12_iff {α : Type*} [LinearOrder α] (d : Fin 2) (w : List α) :
    listAvoidsDotted (mkLen2Dotted PatternPerm.perm12 PatternPerm.size_perm12 d) w ↔
      ∀ i : Fin w.length, ∃ k : Fin w.length, (i < k ∧ w[i] < w[k]) ∨ (k < i ∧ w[k] < w[i]) := by
  rw [listAvoidsDotted_mkLen2_iff]
  have h10 : ¬ (PatternPerm.perm12.perm ⟨1, by rw [PatternPerm.size_perm12]; decide⟩ <
      PatternPerm.perm12.perm ⟨0, by rw [PatternPerm.size_perm12]; decide⟩) :=
    not_lt_of_gt perm12_zero_lt_one
  simp only [perm12_zero_lt_one, h10, iff_true, iff_false]
  constructor <;> intro h i
  · obtain ⟨k, ⟨hik, hlt, _⟩ | ⟨hki, hlt, _⟩⟩ := h i
    · exact ⟨k, Or.inl ⟨hik, hlt⟩⟩
    · exact ⟨k, Or.inr ⟨hki, hlt⟩⟩
  · obtain ⟨k, ⟨hik, hlt⟩ | ⟨hki, hlt⟩⟩ := h i
    · exact ⟨k, Or.inl ⟨hik, hlt, not_lt_of_gt hlt⟩⟩
    · exact ⟨k, Or.inr ⟨hki, hlt, not_lt_of_gt hlt⟩⟩

private lemma listAvoidsDotted_perm21_iff {α : Type*} [LinearOrder α] (d : Fin 2) (w : List α) :
    listAvoidsDotted (mkLen2Dotted PatternPerm.perm21 PatternPerm.size_perm21 d) w ↔
      ∀ i : Fin w.length, ∃ k : Fin w.length, (i < k ∧ w[k] < w[i]) ∨ (k < i ∧ w[i] < w[k]) := by
  rw [listAvoidsDotted_mkLen2_iff]
  have h01 : ¬ (PatternPerm.perm21.perm ⟨0, by rw [PatternPerm.size_perm21]; decide⟩ <
      PatternPerm.perm21.perm ⟨1, by rw [PatternPerm.size_perm21]; decide⟩) :=
    not_lt_of_gt perm21_one_lt_zero
  simp only [perm21_one_lt_zero, h01, iff_true, iff_false]
  constructor <;> intro h i
  · obtain ⟨k, ⟨hik, _, hlt⟩ | ⟨hki, _, hlt⟩⟩ := h i
    · exact ⟨k, Or.inl ⟨hik, hlt⟩⟩
    · exact ⟨k, Or.inr ⟨hki, hlt⟩⟩
  · obtain ⟨k, ⟨hik, hlt⟩ | ⟨hki, hlt⟩⟩ := h i
    · exact ⟨k, Or.inl ⟨hik, not_lt_of_gt hlt, hlt⟩⟩
    · exact ⟨k, Or.inr ⟨hki, not_lt_of_gt hlt, hlt⟩⟩

/-- `w` avoids `1\dot{2}` iff every entry of `w` participates in an occurrence of `12`. -/
theorem listAvoidsDotted_dottedPattern1Dot2_iff {α : Type*} [LinearOrder α] (w : List α) :
    listAvoidsDotted dottedPattern1Dot2 w ↔
      ∀ i : Fin w.length, ∃ k : Fin w.length, (i < k ∧ w[i] < w[k]) ∨ (k < i ∧ w[k] < w[i]) :=
  listAvoidsDotted_perm12_iff 1 w

/-- `w` avoids `\dot{1}2` iff every entry of `w` participates in an occurrence of `12`. -/
theorem listAvoidsDotted_dottedPatternDot12_iff {α : Type*} [LinearOrder α] (w : List α) :
    listAvoidsDotted dottedPatternDot12 w ↔
      ∀ i : Fin w.length, ∃ k : Fin w.length, (i < k ∧ w[i] < w[k]) ∨ (k < i ∧ w[k] < w[i]) :=
  listAvoidsDotted_perm12_iff 0 w

/-- `w` avoids `2\dot{1}` iff every entry of `w` participates in an occurrence of `21`. -/
theorem listAvoidsDotted_dottedPattern2Dot1_iff {α : Type*} [LinearOrder α] (w : List α) :
    listAvoidsDotted dottedPattern2Dot1 w ↔
      ∀ i : Fin w.length, ∃ k : Fin w.length, (i < k ∧ w[k] < w[i]) ∨ (k < i ∧ w[i] < w[k]) :=
  listAvoidsDotted_perm21_iff 1 w

/-- `w` avoids `\dot{2}1` iff every entry of `w` participates in an occurrence of `21`. -/
theorem listAvoidsDotted_dottedPatternDot21_iff {α : Type*} [LinearOrder α] (w : List α) :
    listAvoidsDotted dottedPatternDot21 w ↔
      ∀ i : Fin w.length, ∃ k : Fin w.length, (i < k ∧ w[k] < w[i]) ∨ (k < i ∧ w[i] < w[k]) :=
  listAvoidsDotted_perm21_iff 0 w

private lemma list_cons_getElem_sub_one {α : Type*} {x y : α} {ys : List α} {k : ℕ}
    (hkpos : 0 < k) (hklt : k < (x :: y :: ys).length) :
    (x :: y :: ys)[k]'hklt = (y :: ys)[k - 1]'(by simp at hklt ⊢; omega) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
  rfl

private lemma listAvoidsDotted_cons_rel_iff {α : Type*} {r : α → α → Prop} {P : List α → Prop}
    (hP : ∀ w : List α, P w ↔
      ∀ i : Fin w.length, ∃ k : Fin w.length, (i < k ∧ r w[i] w[k]) ∨ (k < i ∧ r w[k] w[i]))
    {x y : α} {ys : List α} (hstk : ys = [] ∨ P (y :: ys)) :
    P (x :: y :: ys) ↔ ∃ z ∈ y :: ys, r x z := by
  rw [hP (x :: y :: ys)]
  constructor
  · intro h
    obtain ⟨k, ⟨hkpos_fin, hk⟩ | ⟨hk, _⟩⟩ := h ⟨0, by simp⟩
    · have hkpos : 0 < k.val := hkpos_fin
      have hklt : k.val - 1 < (y :: ys).length := by
        have := k.isLt; simp only [List.length_cons] at this ⊢; omega
      refine ⟨(y :: ys)[k.val - 1]'hklt, List.getElem_mem hklt, ?_⟩
      rw [← list_cons_getElem_sub_one hkpos k.isLt]
      exact hk
    · exact absurd (Fin.lt_def.mp hk) (Nat.not_lt_zero _)
  · rintro ⟨z, hz, hxz⟩ i
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hz
    have hm1 : m + 1 < (x :: y :: ys).length := by simp at hm ⊢; omega
    by_cases hi : i.val = 0
    · refine ⟨⟨m + 1, hm1⟩, Or.inl ⟨Fin.lt_def.mpr (by dsimp; omega), ?_⟩⟩
      have hi0 : i = ⟨0, by simp⟩ := Fin.ext hi
      subst hi0; simpa using hxz
    · rcases hstk with rfl | hprev
      · have hi1 : i.val = 1 := by have := i.isLt; simp at this; omega
        have hi_eq : i = ⟨1, by simp⟩ := Fin.ext hi1
        subst hi_eq
        refine ⟨⟨0, by simp⟩, Or.inr ⟨Fin.lt_def.mpr (by norm_num), ?_⟩⟩
        have hm0 : m = 0 := by simp at hm; omega
        subst hm0; simpa using hxz
      · rw [hP (y :: ys)] at hprev
        have hilen : i.val < (x :: y :: ys).length := i.isLt
        have hipos : 0 < i.val := Nat.pos_of_ne_zero hi
        have hipred : i.val - 1 < (y :: ys).length := by simp at hilen ⊢; omega
        obtain ⟨k, hkl | hkr⟩ := hprev ⟨i.val - 1, hipred⟩
        · have hklen : k.val < (y :: ys).length := k.isLt
          have hk1 : k.val + 1 < (x :: y :: ys).length := by simp at hklen ⊢; omega
          have hik : i.val - 1 < k.val := hkl.1
          have hi_eq : i = ⟨(i.val - 1) + 1, (Nat.sub_add_cancel hipos).symm ▸ hilen⟩ :=
            Fin.ext (Nat.sub_add_cancel hipos).symm
          refine ⟨⟨k.val + 1, hk1⟩, Or.inl ⟨Fin.lt_def.mpr (by dsimp; omega), ?_⟩⟩
          rw [hi_eq]; simpa using hkl.2
        · have hklen : k.val < (y :: ys).length := k.isLt
          have hk1 : k.val + 1 < (x :: y :: ys).length := by simp at hklen ⊢; omega
          have hki : k.val < i.val - 1 := hkr.1
          have hi_eq : i = ⟨(i.val - 1) + 1, (Nat.sub_add_cancel hipos).symm ▸ hilen⟩ :=
            Fin.ext (Nat.sub_add_cancel hipos).symm
          refine ⟨⟨k.val + 1, hk1⟩, Or.inr ⟨Fin.lt_def.mpr (by dsimp; omega), ?_⟩⟩
          rw [hi_eq]; simpa using hkr.2

/-- Pushing `x` onto a nonempty stack `y :: ys` maintains `1\dot{2}`-avoidance iff some stack
entry exceeds `x`. -/
theorem listAvoidsDotted_cons_12_iff {α : Type*} [LinearOrder α] {x y : α} {ys : List α}
    (hstk : ys = [] ∨ listAvoidsDotted dottedPattern1Dot2 (y :: ys)) :
    listAvoidsDotted dottedPattern1Dot2 (x :: y :: ys) ↔ ∃ z ∈ y :: ys, x < z :=
  listAvoidsDotted_cons_rel_iff listAvoidsDotted_dottedPattern1Dot2_iff hstk

/-- Pushing `x` onto a nonempty stack `y :: ys` maintains `2\dot{1}`-avoidance iff some stack
entry is less than `x`. -/
theorem listAvoidsDotted_cons_21_iff {α : Type*} [LinearOrder α] {x y : α} {ys : List α}
    (hstk : ys = [] ∨ listAvoidsDotted dottedPattern2Dot1 (y :: ys)) :
    listAvoidsDotted dottedPattern2Dot1 (x :: y :: ys) ↔ ∃ z ∈ y :: ys, z < x :=
  listAvoidsDotted_cons_rel_iff (r := fun a b ↦ b < a)
    listAvoidsDotted_dottedPattern2Dot1_iff hstk

end BarredAndDotted

/-! ### 2. Dotted-pattern-avoiding stack-sorting maps and machines -/

section DottedStackSort

/-- State-machine auxiliary step for greedy right-to-left stack-sorting avoiding a dotted pattern
`dp` (with stack stored top-to-bottom in `stk` and output stored reversed in `outRev`). -/
def dottedStackSortAux {α : Type*} [LinearOrder α] (dp : DottedPattern) :
    List α → List α → List α → List α
  | [], stk, outRev => outRev.reverse ++ stk
  | x :: xs, [], outRev => dottedStackSortAux dp xs [x] outRev
  | x :: xs, y :: ys, outRev =>
    if listAvoidsDotted dp (x :: y :: ys) then
      dottedStackSortAux dp xs (x :: y :: ys) outRev
    else
      dottedStackSortAux dp (x :: xs) ys (y :: outRev)
termination_by inp stk _ => 2 * inp.length + stk.length

@[simp] theorem dottedStackSortAux_nil {α : Type*} [LinearOrder α] (dp : DottedPattern)
    (stk outRev : List α) :
    dottedStackSortAux dp [] stk outRev = outRev.reverse ++ stk := by
  rw [dottedStackSortAux.eq_1 (dp := dp)]

theorem dottedStackSortAux_cons_nil {α : Type*} [LinearOrder α] (dp : DottedPattern)
    (x : α) (xs outRev : List α) :
    dottedStackSortAux dp (x :: xs) [] outRev = dottedStackSortAux dp xs [x] outRev := by
  rw [dottedStackSortAux.eq_2 (dp := dp)]

theorem dottedStackSortAux_cons_cons {α : Type*} [LinearOrder α] (dp : DottedPattern)
    (x y : α) (xs ys outRev : List α) :
    dottedStackSortAux dp (x :: xs) (y :: ys) outRev =
      if listAvoidsDotted dp (x :: y :: ys) then
        dottedStackSortAux dp xs (x :: y :: ys) outRev
      else
        dottedStackSortAux dp (x :: xs) ys (y :: outRev) := by
  rw [dottedStackSortAux.eq_3 (dp := dp)]

/-- Prepending already-emitted output `pref` to the reversed output buffer factors out as
`pref.reverse ++ ...`. -/
theorem dottedStackSortAux_append_outRev {α : Type*} [LinearOrder α] (dp : DottedPattern)
    (inp stk outRev pref : List α) :
    dottedStackSortAux dp inp stk (outRev ++ pref) =
      pref.reverse ++ dottedStackSortAux dp inp stk outRev := by
  match inp, stk with
  | [], stk =>
    simp [List.append_assoc]
  | x :: xs, [] =>
    rw [dottedStackSortAux_cons_nil, dottedStackSortAux_cons_nil]
    exact dottedStackSortAux_append_outRev dp xs [x] outRev pref
  | x :: xs, y :: ys =>
    rw [dottedStackSortAux_cons_cons, dottedStackSortAux_cons_cons]
    split_ifs
    · exact dottedStackSortAux_append_outRev dp xs (x :: y :: ys) outRev pref
    · simpa [List.cons_append] using
        dottedStackSortAux_append_outRev dp (x :: xs) ys (y :: outRev) pref
termination_by 2 * inp.length + stk.length

/-- Stack-sorting operator `s_{\dot{τ}}` on linearly ordered lists. -/
def dottedStackSortList {α : Type*} [LinearOrder α] (dp : DottedPattern) (l : List α) : List α :=
  dottedStackSortAux dp l [] []

theorem dottedStackSortList_def {α : Type*} [LinearOrder α] (dp : DottedPattern) (l : List α) :
    dottedStackSortList dp l = dottedStackSortAux dp l [] [] := by rfl

@[simp] theorem dottedStackSortList_nil {α : Type*} [LinearOrder α] (dp : DottedPattern) :
    dottedStackSortList dp ([] : List α) = [] :=
  dottedStackSortAux_nil dp [] []

private theorem perm_dottedStackSortAux {α : Type*} [LinearOrder α] (dp : DottedPattern)
    (inp stk outRev : List α) :
    (dottedStackSortAux dp inp stk outRev).Perm (outRev.reverse ++ stk ++ inp) := by
  match inp, stk with
  | [], stk => simp
  | x :: xs, [] =>
    rw [dottedStackSortAux_cons_nil]
    simpa [List.append_assoc] using
      (perm_dottedStackSortAux dp xs [x] outRev).trans (by simp)
  | x :: xs, y :: ys =>
    rw [dottedStackSortAux_cons_cons]
    split_ifs
    · refine (perm_dottedStackSortAux dp xs (x :: y :: ys) outRev).trans ?_
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left _ (by
        simpa [List.append_assoc] using
          (List.perm_middle (a := x) (l₁ := y :: ys) (l₂ := xs)).symm)
    · refine (perm_dottedStackSortAux dp (x :: xs) ys (y :: outRev)).trans ?_
      simp [List.append_assoc]
termination_by 2 * inp.length + stk.length

/-- `dottedStackSortList dp l` is always a list permutation of `l`. -/
theorem perm_dottedStackSortList {α : Type*} [LinearOrder α] (dp : DottedPattern) (l : List α) :
    (dottedStackSortList dp l).Perm l := by
  rw [dottedStackSortList_def]
  simpa using perm_dottedStackSortAux dp l [] []

@[simp] theorem length_dottedStackSortList {α : Type*} [LinearOrder α]
    (dp : DottedPattern) (l : List α) : (dottedStackSortList dp l).length = l.length :=
  (perm_dottedStackSortList dp l).length_eq

theorem nodup_dottedStackSortList {α : Type*} [LinearOrder α]
    (dp : DottedPattern) {l : List α} (h : l.Nodup) : (dottedStackSortList dp l).Nodup :=
  (perm_dottedStackSortList dp l).nodup_iff.mpr h

/-- `dottedStackSort dp` lifted to `Equiv.Perm (Fin n)` via `Equiv.Perm.toWord` and
`Equiv.Perm.ofWord`. -/
def dottedStackSort (dp : DottedPattern) {n : ℕ} (ω : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Equiv.Perm.ofWord (dottedStackSortList dp ω.toWord)
    ((perm_dottedStackSortList dp ω.toWord).trans ω.perm_toWord_finRange)

@[simp] theorem toWord_dottedStackSort (dp : DottedPattern) {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    (dottedStackSort dp ω).toWord = dottedStackSortList dp ω.toWord :=
  Equiv.Perm.toWord_ofWord (dottedStackSortList dp ω.toWord) _

/-- The dotted pattern-avoiding stack-sorting map `s_{1\dot{2}}`. -/
def oneDotTwoStackSort {n : ℕ} (ω : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  dottedStackSort dottedPattern1Dot2 ω

/-- The dotted pattern-avoiding stack-sorting map `s_{\dot{1}2}`. -/
def dotOneTwoStackSort {n : ℕ} (ω : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  dottedStackSort dottedPatternDot12 ω

/-- The dotted pattern-avoiding stack-sorting map `s_{2\dot{1}}`. -/
def twoDotOneStackSort {n : ℕ} (ω : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  dottedStackSort dottedPattern2Dot1 ω

/-- The dotted pattern-avoiding stack-sorting map `s_{\dot{2}1}`. -/
def dotTwoOneStackSort {n : ℕ} (ω : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  dottedStackSort dottedPatternDot21 ω

theorem oneDotTwoStackSort_def {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    oneDotTwoStackSort ω = dottedStackSort dottedPattern1Dot2 ω := by rw [oneDotTwoStackSort]

theorem dotOneTwoStackSort_def {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    dotOneTwoStackSort ω = dottedStackSort dottedPatternDot12 ω := by rw [dotOneTwoStackSort]

theorem twoDotOneStackSort_def {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    twoDotOneStackSort ω = dottedStackSort dottedPattern2Dot1 ω := by rw [twoDotOneStackSort]

theorem dotTwoOneStackSort_def {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    dotTwoOneStackSort ω = dottedStackSort dottedPatternDot21 ω := by rw [dotTwoOneStackSort]

@[simp] theorem toWord_oneDotTwoStackSort_eq_list {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    (oneDotTwoStackSort ω).toWord = dottedStackSortList dottedPattern1Dot2 ω.toWord :=
  toWord_dottedStackSort dottedPattern1Dot2 ω

@[simp] theorem toWord_twoDotOneStackSort_eq_list {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    (twoDotOneStackSort ω).toWord = dottedStackSortList dottedPattern2Dot1 ω.toWord :=
  toWord_dottedStackSort dottedPattern2Dot1 ω

private theorem dottedStackSortAux_congr {α : Type*} [LinearOrder α]
    {dp₁ dp₂ : DottedPattern}
    (hdp : ∀ w : List α, listAvoidsDotted dp₁ w ↔ listAvoidsDotted dp₂ w)
    (inp stk outRev : List α) :
    dottedStackSortAux dp₁ inp stk outRev = dottedStackSortAux dp₂ inp stk outRev := by
  match inp, stk with
  | [], stk => simp
  | x :: xs, [] =>
    rw [dottedStackSortAux_cons_nil, dottedStackSortAux_cons_nil]
    exact dottedStackSortAux_congr hdp xs [x] outRev
  | x :: xs, y :: ys =>
    simp only [dottedStackSortAux_cons_cons, hdp (x :: y :: ys)]
    split_ifs
    · exact dottedStackSortAux_congr hdp xs (x :: y :: ys) outRev
    · exact dottedStackSortAux_congr hdp (x :: xs) ys (y :: outRev)
termination_by 2 * inp.length + stk.length

/-- The stack-sorting maps `s_{1\dot{2}}` and `s_{\dot{1}2}` coincide on `Equiv.Perm (Fin n)`. -/
theorem oneDotTwoStackSort_eq_dotOneTwoStackSort {n : ℕ} :
    (oneDotTwoStackSort (n := n)) = dotOneTwoStackSort := by
  funext ω
  apply Equiv.Perm.toWord_injective
  simp only [oneDotTwoStackSort_def, dotOneTwoStackSort_def, toWord_dottedStackSort,
    dottedStackSortList_def]
  exact dottedStackSortAux_congr (fun w ↦
    (listAvoidsDotted_dottedPattern1Dot2_iff w).trans
      (listAvoidsDotted_dottedPatternDot12_iff w).symm) ω.toWord [] []

/-- The stack-sorting maps `s_{\dot{2}1}` and `s_{2\dot{1}}` coincide on `Equiv.Perm (Fin n)`. -/
theorem dotTwoOneStackSort_eq_twoDotOneStackSort {n : ℕ} :
    (dotTwoOneStackSort (n := n)) = twoDotOneStackSort := by
  funext ω
  apply Equiv.Perm.toWord_injective
  simp only [dotTwoOneStackSort_def, twoDotOneStackSort_def, toWord_dottedStackSort,
    dottedStackSortList_def]
  exact dottedStackSortAux_congr (fun w ↦
    (listAvoidsDotted_dottedPatternDot21_iff w).trans
      (listAvoidsDotted_dottedPattern2Dot1_iff w).symm) ω.toWord [] []

/-- Verification of the worked example `s_{1\dot{2}}(3124) = 2134` in `Equiv.Perm (Fin 4)`. -/
theorem oneDotTwoStackSort_3124_witness :
    let p : Equiv.Perm (Fin 4) := Equiv.Perm.ofWord [(2 : Fin 4), 0, 1, 3] (by decide)
    let q : Equiv.Perm (Fin 4) := Equiv.Perm.ofWord [(1 : Fin 4), 0, 2, 3] (by decide)
    oneDotTwoStackSort p = q := by
  intro p q
  apply Equiv.Perm.toWord_injective
  have h1 : listAvoidsDotted dottedPattern1Dot2 [(0 : Fin 4), 2] :=
    (listAvoidsDotted_cons_12_iff (Or.inl rfl)).mpr ⟨2, by simp, by decide⟩
  have h2 : listAvoidsDotted dottedPattern1Dot2 [(1 : Fin 4), 0, 2] :=
    (listAvoidsDotted_cons_12_iff (Or.inr h1)).mpr ⟨2, by simp, by decide⟩
  have h3 : ¬ listAvoidsDotted dottedPattern1Dot2 [(3 : Fin 4), 1, 0, 2] := by
    rw [listAvoidsDotted_cons_12_iff (Or.inr h2)]; decide
  have h4 : ¬ listAvoidsDotted dottedPattern1Dot2 [(3 : Fin 4), 0, 2] := by
    rw [listAvoidsDotted_cons_12_iff (Or.inr h1)]; decide
  have h5 : ¬ listAvoidsDotted dottedPattern1Dot2 [(3 : Fin 4), 2] := by
    rw [listAvoidsDotted_cons_12_iff (Or.inl rfl)]; decide
  rw [toWord_oneDotTwoStackSort_eq_list, dottedStackSortList_def]
  simp only [p, q, Equiv.Perm.toWord_ofWord]
  simp only [dottedStackSortAux_cons_nil, dottedStackSortAux_cons_cons, dottedStackSortAux_nil,
    h1, h2, h3, h4, h5, ↓reduceIte]
  rfl

/-- The dotted-pattern-avoiding machine `s ∘ s_{\dot{τ}}` composed with West's stack-sorting map
`Equiv.Perm.stackSort`. -/
def dottedMachine (dp : DottedPattern) {n : ℕ} (ω : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (dottedStackSort dp ω).stackSort

/-- The `1\dot{2}` machine `s ∘ s_{1\dot{2}}`. -/
def oneDotTwoMachine {n : ℕ} (ω : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (oneDotTwoStackSort ω).stackSort

/-- The `2\dot{1}` machine `s ∘ s_{2\dot{1}}`. -/
def twoDotOneMachine {n : ℕ} (ω : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (twoDotOneStackSort ω).stackSort

theorem dottedMachine_def (dp : DottedPattern) {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    dottedMachine dp ω = (dottedStackSort dp ω).stackSort := by rfl

theorem oneDotTwoMachine_def {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    oneDotTwoMachine ω = (oneDotTwoStackSort ω).stackSort := by rw [oneDotTwoMachine]

theorem twoDotOneMachine_def {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    twoDotOneMachine ω = (twoDotOneStackSort ω).stackSort := by rw [twoDotOneMachine]

theorem toWord_stackSort {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.stackSort.toWord = ω.toWord.stackSort := by
  simpa [Equiv.Perm.toWord_def] using Equiv.Perm.map_finRange_stackSort ω

theorem toWord_oneDotTwoMachine {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    (oneDotTwoMachine ω).toWord = (oneDotTwoStackSort ω).toWord.stackSort :=
  toWord_stackSort (oneDotTwoStackSort ω)

theorem toWord_twoDotOneMachine {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    (twoDotOneMachine ω).toWord = (twoDotOneStackSort ω).toWord.stackSort :=
  toWord_stackSort (twoDotOneStackSort ω)

private theorem dottedStackSortAux_12_of_pairwise_lt {α : Type*} [LinearOrder α]
    (l outRev : List α) (hpw : l.Pairwise (· < ·)) :
    dottedStackSortAux dottedPattern1Dot2 l [] outRev = outRev.reverse ++ l := by
  induction l generalizing outRev with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp [dottedStackSortAux_cons_nil]
    | cons b t' =>
      have hab : a < b := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
      have hpw_bt : (b :: t').Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      have hnot : ¬ listAvoidsDotted dottedPattern1Dot2 [b, a] := by
        rw [listAvoidsDotted_cons_12_iff (Or.inl rfl)]
        simp [not_lt_of_gt hab]
      rw [dottedStackSortAux_cons_nil, dottedStackSortAux_cons_cons]
      simp only [hnot, ↓reduceIte]
      rw [ih (a :: outRev) hpw_bt]
      simp

@[simp] theorem oneDotTwoStackSort_one (n : ℕ) :
    oneDotTwoStackSort (1 : Equiv.Perm (Fin n)) = 1 := by
  apply Equiv.Perm.toWord_injective
  have hw : (1 : Equiv.Perm (Fin n)).toWord = List.finRange n := by simp [Equiv.Perm.toWord_def]
  have hpw : (List.finRange n).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun _ _ _ _ h ↦ by simpa using h
  rw [toWord_oneDotTwoStackSort_eq_list, dottedStackSortList_def, hw]
  simpa using dottedStackSortAux_12_of_pairwise_lt (List.finRange n) [] hpw

@[simp] theorem oneDotTwoMachine_one (n : ℕ) :
    oneDotTwoMachine (1 : Equiv.Perm (Fin n)) = 1 := by
  rw [oneDotTwoMachine_def, oneDotTwoStackSort_one, Equiv.Perm.stackSort_one]

@[simp] theorem iterate_oneDotTwoStackSort_one (n t : ℕ) :
    oneDotTwoStackSort^[t] (1 : Equiv.Perm (Fin n)) = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, oneDotTwoStackSort_one]

@[simp] theorem iterate_oneDotTwoMachine_one (n t : ℕ) :
    oneDotTwoMachine^[t] (1 : Equiv.Perm (Fin n)) = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, oneDotTwoMachine_one]

end DottedStackSort

/-! ### 3. Sortability, order, highly sorted, and minimally sorted permutations -/

section OrderAndSortability

/-- A permutation `ω : Equiv.Perm (Fin n)` is `t`-stack-sortable under a stack-sorting map or
machine `f` iff `f^[t] ω = 1`. -/
def IsMapTStackSortable {n : ℕ} (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) (t : ℕ)
    (ω : Equiv.Perm (Fin n)) : Prop :=
  f^[t] ω = 1

@[simp] theorem isMapTStackSortable_iff {n : ℕ}
    (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) (t : ℕ) (ω : Equiv.Perm (Fin n)) :
    IsMapTStackSortable f t ω ↔ f^[t] ω = 1 := Iff.rfl

/-- Decidability of `IsMapTStackSortable`. -/
instance instDecidableIsMapTStackSortable {n : ℕ}
    (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) (t : ℕ) (ω : Equiv.Perm (Fin n)) :
    Decidable (IsMapTStackSortable f t ω) :=
  inferInstanceAs (Decidable (f^[t] ω = 1))

theorem isMapTStackSortable_west_iff {n : ℕ} (t : ℕ) (ω : Equiv.Perm (Fin n)) :
    IsMapTStackSortable Equiv.Perm.stackSort t ω ↔ ω.IsStackSortable t := Iff.rfl

/-- A permutation `ω` is `t`-sorted under `f` iff it lies in the image of `f^[t]`. -/
def IsMapTSorted {n : ℕ} (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) (t : ℕ)
    (ω : Equiv.Perm (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), f^[t] σ = ω

@[simp] theorem isMapTSorted_iff {n : ℕ}
    (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) (t : ℕ) (ω : Equiv.Perm (Fin n)) :
    IsMapTSorted f t ω ↔ ∃ σ : Equiv.Perm (Fin n), f^[t] σ = ω := Iff.rfl

/-- Decidability of `IsMapTSorted`. -/
instance instDecidableIsMapTSorted {n : ℕ}
    (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) (t : ℕ) (ω : Equiv.Perm (Fin n)) :
    Decidable (IsMapTSorted f t ω) :=
  inferInstanceAs (Decidable (∃ σ : Equiv.Perm (Fin n), f^[t] σ = ω))

/-- `ω` is a periodic point of `f` iff `f^[p] ω = ω` for some positive integer `p ≥ 1`. -/
def IsMapPeriodicPt {n : ℕ} (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n))
    (ω : Equiv.Perm (Fin n)) : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ f^[p] ω = ω

theorem isMapPeriodicPt_iff_mem_periodicPts {n : ℕ}
    (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) (ω : Equiv.Perm (Fin n)) :
    IsMapPeriodicPt f ω ↔ ω ∈ Function.periodicPts f := by
  simp only [IsMapPeriodicPt, Function.mem_periodicPts, Function.IsPeriodicPt]
  exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨p, hp, h⟩, fun ⟨p, hp, h⟩ ↦ ⟨p, hp, h⟩⟩

private theorem isMapPeriodicPt_iterate_of_le {n : ℕ}
    {f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)} {ω : Equiv.Perm (Fin n)} {a b : ℕ}
    (hab : a ≤ b) (ha : IsMapPeriodicPt f (f^[a] ω)) : IsMapPeriodicPt f (f^[b] ω) := by
  obtain ⟨p, hp, heq⟩ := ha
  refine ⟨p, hp, ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [add_comm a d, Function.iterate_add_apply, ← Function.iterate_add_apply f p d,
    add_comm p d, Function.iterate_add_apply, heq]

/-- Every finite set of permutations on `Fin n` becomes eventually periodic under iteration of any
endomorphism `f`. -/
theorem exists_pos_iterate_periodicPt {n : ℕ}
    (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) (P : Set (Equiv.Perm (Fin n))) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ ω ∈ P, IsMapPeriodicPt f (f^[k] ω) := by
  classical
  have hsingle : ∀ ω : Equiv.Perm (Fin n), ∃ k : ℕ, 1 ≤ k ∧ IsMapPeriodicPt f (f^[k] ω) := by
    intro ω
    have hnotinj : ¬ Function.Injective (fun i : ℕ ↦ f^[i + 1] ω) :=
      not_injective_infinite_finite (fun i : ℕ ↦ f^[i + 1] ω)
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hnotinj
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨i + 1, Nat.succ_pos i, j - i, Nat.sub_pos_of_lt hlt, ?_⟩
      rw [← Function.iterate_add_apply, show j - i + (i + 1) = j + 1 by omega, hij]
    · refine ⟨j + 1, Nat.succ_pos j, i - j, Nat.sub_pos_of_lt hlt, ?_⟩
      rw [← Function.iterate_add_apply, show i - j + (j + 1) = i + 1 by omega, hij]
  choose k hk_pos hk_per using hsingle
  let K : ℕ := 1 + Finset.univ.sup k
  refine ⟨K, by omega, fun ω _ ↦ isMapPeriodicPt_iterate_of_le ?_ (hk_per ω)⟩
  exact Nat.le_trans (Finset.le_sup (Finset.mem_univ ω)) (Nat.le_add_left _ 1)

/-- The order `ord_f(P)` of a set `P` of permutations with respect to `f`, defined as the smallest
positive integer `k ≥ 1` such that `f^[k] ω` is periodic for all `ω ∈ P`. -/
noncomputable def orderOfSet {n : ℕ} (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n))
    (P : Set (Equiv.Perm (Fin n))) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_pos_iterate_periodicPt f P)

theorem orderOfSet_pos {n : ℕ} (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n))
    (P : Set (Equiv.Perm (Fin n))) : 1 ≤ orderOfSet f P :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_pos_iterate_periodicPt f P)).1

theorem isMapPeriodicPt_iterate_orderOfSet {n : ℕ}
    (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) (P : Set (Equiv.Perm (Fin n)))
    {ω : Equiv.Perm (Fin n)} (hω : ω ∈ P) :
    IsMapPeriodicPt f (f^[orderOfSet f P] ω) :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_pos_iterate_periodicPt f P)).2 ω hω

theorem orderOfSet_le {n : ℕ} (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n))
    (P : Set (Equiv.Perm (Fin n))) {k : ℕ} (hk : 1 ≤ k)
    (hper : ∀ ω ∈ P, IsMapPeriodicPt f (f^[k] ω)) : orderOfSet f P ≤ k :=
  @Nat.find_min' _ (Classical.decPred _) (exists_pos_iterate_periodicPt f P) k ⟨hk, hper⟩

theorem exists_zero_iterate_periodicPt {n : ℕ}
    (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) (P : Set (Equiv.Perm (Fin n))) :
    ∃ k : ℕ, ∀ ω ∈ P, IsMapPeriodicPt f (f^[k] ω) :=
  let ⟨k, _, hk⟩ := exists_pos_iterate_periodicPt f P
  ⟨k, hk⟩

/-- Nonnegative variant `ord^0_f(P)` (smallest `k ≥ 0` such that `f^[k] ω` is periodic for all
`ω ∈ P`), useful for comparing the `n = 2` boundary in Section 5. -/
noncomputable def orderOfSetZero {n : ℕ} (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n))
    (P : Set (Equiv.Perm (Fin n))) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_zero_iterate_periodicPt f P)

theorem isMapPeriodicPt_iterate_orderOfSetZero {n : ℕ}
    (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) (P : Set (Equiv.Perm (Fin n)))
    {ω : Equiv.Perm (Fin n)} (hω : ω ∈ P) :
    IsMapPeriodicPt f (f^[orderOfSetZero f P] ω) :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_zero_iterate_periodicPt f P)) ω hω

theorem orderOfSetZero_le {n : ℕ} (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n))
    (P : Set (Equiv.Perm (Fin n))) {k : ℕ}
    (hper : ∀ ω ∈ P, IsMapPeriodicPt f (f^[k] ω)) : orderOfSetZero f P ≤ k :=
  @Nat.find_min' _ (Classical.decPred _) (exists_zero_iterate_periodicPt f P) k hper

/-- `ω` is `t`-highly sorted under `f` iff `ω` is `t`-sorted (lies in `f^[t](S_n)`). -/
def IsHighlySorted {n : ℕ} (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) (t : ℕ)
    (ω : Equiv.Perm (Fin n)) : Prop :=
  IsMapTSorted f t ω

@[simp] theorem isHighlySorted_iff {n : ℕ}
    (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) (t : ℕ) (ω : Equiv.Perm (Fin n)) :
    IsHighlySorted f t ω ↔ IsMapTSorted f t ω := Iff.rfl

/-- Decidability of `IsHighlySorted`. -/
instance instDecidableIsHighlySorted {n : ℕ}
    (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) (t : ℕ) (ω : Equiv.Perm (Fin n)) :
    Decidable (IsHighlySorted f t ω) :=
  decidable_of_iff (IsMapTSorted f t ω) (isHighlySorted_iff f t ω).symm

/-- `ω` is minimally sorted under `f` iff `orderOfSet f {ω} = orderOfSet f Set.univ`. -/
def IsMinimallySorted {n : ℕ} (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n))
    (ω : Equiv.Perm (Fin n)) : Prop :=
  orderOfSet f {ω} = orderOfSet f Set.univ

@[simp] theorem isMinimallySorted_iff {n : ℕ}
    (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) (ω : Equiv.Perm (Fin n)) :
    IsMinimallySorted f ω ↔ orderOfSet f {ω} = orderOfSet f Set.univ := Iff.rfl

/-- Nonnegative-order variant of `IsMinimallySorted`. -/
def IsMinimallySortedZero {n : ℕ} (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n))
    (ω : Equiv.Perm (Fin n)) : Prop :=
  orderOfSetZero f {ω} = orderOfSetZero f Set.univ

@[simp] theorem isMinimallySortedZero_iff {n : ℕ}
    (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) (ω : Equiv.Perm (Fin n)) :
    IsMinimallySortedZero f ω ↔ orderOfSetZero f {ω} = orderOfSetZero f Set.univ := Iff.rfl

end OrderAndSortability

end Papers.arxiv_2411_11914
