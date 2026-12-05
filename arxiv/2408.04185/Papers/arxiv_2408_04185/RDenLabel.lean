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

public import Papers.arxiv_2408_04185.Han

/-!
# Section 3 (Part 1): $r$-Level Den-Labeling and $r$-Level Grande-Fixed Places

This module formalizes the $r$-level labeling and restricted permutation subsets from Section 3 of
`main.tex` on `Equiv.Perm (Fin m)` and `Equiv.Perm (Fin (m + 1))`
(0-indexed in correspondence with 1-indexed $\{1, \dots, n\}$ for $n = m + 1$):

1. **Low-index decomposition $\mathcal{A}(\pi)$ and $\mathcal{B}(\pi)$**:
   `rLowExcedancePlaces` ($\mathcal{A}(\pi)$) and
   `rLowNonExcedancePlaces` ($\mathcal{B}(\pi)$), together with their partition and
   cardinality identities.
2. **$r$-level-den-labeling**: `rDenLabel` and `rDenLabelEquiv`, together
   with Remark `\ref{ob1}` (`rDenLabel_castSucc_eq_denLabel_of_le`) identifying the
   $r$-level-den-labeling with `denLabel` at all indices $x \ge r$.
3. **$r$-level grande-fixed places and restricted subsets**: `IsRGrandeFixedAt`,
   `rGrandeFixedSet`, `rGrandeFixedCompl` ($\mathfrak{S}_{n,r}$), and
   `rGrandeFixedComplStar` ($\mathfrak{S}^*_{n,r}$).
4. **Running examples**: `fin9_rDenLabel_running_example` and
   `fin9_rGrandeFixed_running_example`.

## Main declarations

- `rLowExcedancePlaces`, `rLowNonExcedancePlaces`,
  `card_rLowNonExcedancePlaces_add_card_rExcedanceLetters`.
- `rDenLabel`, `rDenLabelEquiv`,
  `rDenLabel_castSucc_eq_denLabel_of_le`,
  `rDenLabelEquiv_symm_eq_denLabelEquiv_symm_of_ge`.
- `IsRGrandeFixedAt`, `rGrandeFixedSet`,
  `rGrandeFixedCompl`, `rGrandeFixedComplStar`.
- `fin9_rDenLabel_running_example`, `fin9_rGrandeFixed_running_example`.

## Source correspondence

- `main.tex` (Section 3, lines 360–430):
  - $\mathcal{A}(\pi)$, $\mathcal{B}(\pi)$, $r$-level-den-labeling, and Remark `\ref{ob1}`
    (lines 360–394): `rLowExcedancePlaces`, `rLowNonExcedancePlaces`, `rDenLabel`,
    `rDenLabelEquiv`, `rDenLabel_castSucc_eq_denLabel_of_le`, `fin9_rDenLabel_running_example`.
  - $r$-level grande-fixed places, $\mathfrak{S}_{n,r}$, and $\mathfrak{S}^*_{n,r}$
    (lines 425–430): `IsRGrandeFixedAt`, `rGrandeFixedSet`, `rGrandeFixedCompl`,
    `rGrandeFixedComplStar`, `fin9_rGrandeFixed_running_example`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04185

open Equiv (Perm)
open Equiv.Perm

section LowPartition

variable {m : ℕ}

/-- The finset $\mathcal{A}(\pi) = \{i \mid \pi_i \ge r,\, i < r\}$ of $r$-level excedance places
strictly before position $r$ (1-indexed), i.e. `(i : ℕ) + 1 < r ∧ r ≤ (π i : ℕ) + 1`. -/
def rLowExcedancePlaces (π : Perm (Fin m)) (r : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ (i : ℕ) + 1 < r ∧ r ≤ (π i : ℕ) + 1

theorem rLowExcedancePlaces_def (π : Perm (Fin m)) (r : ℕ) :
    (rLowExcedancePlaces π) r =
      Finset.univ.filter fun i : Fin m ↦ (i : ℕ) + 1 < r ∧ r ≤ (π i : ℕ) + 1 :=
  rfl

@[simp, grind =]
theorem mem_rLowExcedancePlaces_iff (π : Perm (Fin m)) (r : ℕ) (i : Fin m) :
    i ∈ (rLowExcedancePlaces π) r ↔ (i : ℕ) + 1 < r ∧ r ≤ (π i : ℕ) + 1 := by
  simp [rLowExcedancePlaces_def]

/-- The finset $\mathcal{B}(\pi) = \{i \mid \pi_i < r,\, i < r\}$ of non-$r$-level excedance
places strictly before position $r$ (1-indexed), i.e. `(i : ℕ) + 1 < r ∧ (π i : ℕ) + 1 < r`. -/
def rLowNonExcedancePlaces (π : Perm (Fin m)) (r : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ (i : ℕ) + 1 < r ∧ (π i : ℕ) + 1 < r

theorem rLowNonExcedancePlaces_def (π : Perm (Fin m)) (r : ℕ) :
    (rLowNonExcedancePlaces π) r =
      Finset.univ.filter fun i : Fin m ↦ (i : ℕ) + 1 < r ∧ (π i : ℕ) + 1 < r :=
  rfl

@[simp, grind =]
theorem mem_rLowNonExcedancePlaces_iff (π : Perm (Fin m)) (r : ℕ) (i : Fin m) :
    i ∈ (rLowNonExcedancePlaces π) r ↔ (i : ℕ) + 1 < r ∧ (π i : ℕ) + 1 < r := by
  simp [rLowNonExcedancePlaces_def]

@[simp, grind =]
theorem rLowExcedancePlaces_one (π : Perm (Fin m)) : (rLowExcedancePlaces π) 1 = ∅ := by
  ext i; simp

@[simp, grind =]
theorem rLowNonExcedancePlaces_one (π : Perm (Fin m)) : (rLowNonExcedancePlaces π) 1 = ∅ := by
  ext i; simp

theorem rLowExcedancePlaces_subset_rExcedancePlaces (π : Perm (Fin m)) (r : ℕ) :
    (rLowExcedancePlaces π) r ⊆ (rExcedancePlaces π) r := by
  intro i hi
  rw [mem_rLowExcedancePlaces_iff] at hi
  rw [mem_rExcedancePlaces_iff]
  exact ⟨Fin.lt_def.mpr (by omega), hi.2⟩

theorem disjoint_rLowExcedancePlaces_rExcedanceSet (π : Perm (Fin m)) (r : ℕ) :
    _root_.Disjoint ((rLowExcedancePlaces π) r) ((rExcedanceSet π) r) := by
  rw [Finset.disjoint_left]
  intro i hiA hiE
  rw [mem_rLowExcedancePlaces_iff] at hiA
  rw [mem_rExcedanceSet_iff] at hiE
  omega

theorem rLowExcedancePlaces_union_rExcedanceSet (π : Perm (Fin m)) (r : ℕ) :
    (rLowExcedancePlaces π) r ∪ (rExcedanceSet π) r = (rExcedancePlaces π) r := by
  ext i
  simp only [Finset.mem_union, mem_rLowExcedancePlaces_iff, mem_rExcedanceSet_iff,
    mem_rExcedancePlaces_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Fin.lt_def.mpr (by omega), h2⟩
    · exact ⟨h1, le_trans h2 (Nat.add_le_add_right h1.le 1)⟩
  · rintro ⟨h1, h2⟩
    rcases lt_or_ge ((i : ℕ) + 1) r with hlt | hle
    · exact Or.inl ⟨hlt, h2⟩
    · exact Or.inr ⟨h1, hle⟩

theorem card_rLowExcedancePlaces_add_rExcedanceCount (π : Perm (Fin m)) (r : ℕ) :
    ((rLowExcedancePlaces π) r).card + (rExcedanceCount π) r = ((rExcedancePlaces π) r).card := by
  rw [rExcedanceCount_def,
    ← Finset.card_union_of_disjoint (disjoint_rLowExcedancePlaces_rExcedanceSet π r),
    rLowExcedancePlaces_union_rExcedanceSet]

theorem disjoint_rLowExcedancePlaces_rLowNonExcedancePlaces (π : Perm (Fin m)) (r : ℕ) :
    _root_.Disjoint ((rLowExcedancePlaces π) r) ((rLowNonExcedancePlaces π) r) := by
  rw [Finset.disjoint_left]
  intro i hiA hiB
  rw [mem_rLowExcedancePlaces_iff] at hiA
  rw [mem_rLowNonExcedancePlaces_iff] at hiB
  omega

theorem card_rLowExcedancePlaces_add_rLowNonExcedancePlaces (π : Perm (Fin m)) {r : ℕ}
    (hr1 : 1 ≤ r) (hrm : r ≤ m + 1) :
    ((rLowExcedancePlaces π) r).card + ((rLowNonExcedancePlaces π) r).card = r - 1 := by
  rw [← Finset.card_union_of_disjoint (disjoint_rLowExcedancePlaces_rLowNonExcedancePlaces π r)]
  have hun : (rLowExcedancePlaces π) r ∪ (rLowNonExcedancePlaces π) r =
      Finset.univ.filter fun i : Fin m ↦ (i : ℕ) + 1 < r := by
    ext i
    simp only [Finset.mem_union, mem_rLowExcedancePlaces_iff, mem_rLowNonExcedancePlaces_iff,
      Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hun, ← Finset.card_range (r - 1)]
  refine Finset.card_bij (fun i _ ↦ (i : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.mem_range]
    omega
  · intro a ha
    rw [Finset.mem_range] at ha
    refine ⟨⟨a, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

theorem card_rLowNonExcedancePlaces_add_card_rExcedanceLetters (π : Perm (Fin m)) {r : ℕ}
    (hr1 : 1 ≤ r) (hrm : r ≤ m + 1) :
    ((rLowNonExcedancePlaces π) r).card + ((rExcedanceLetters π) r).card =
      (rExcedanceCount π) r + r - 1 := by
  have h1 := card_rLowExcedancePlaces_add_rExcedanceCount π r
  have h2 := card_rLowExcedancePlaces_add_rLowNonExcedancePlaces π hr1 hrm
  rw [card_rExcedanceLetters]
  omega

theorem disjoint_rLowNonExcedancePlaces_rExcedanceLetters (π : Perm (Fin m)) (r : ℕ) :
    _root_.Disjoint ((rLowNonExcedancePlaces π) r) ((rExcedanceLetters π) r) := by
  rw [Finset.disjoint_left]
  intro x hxB hxE
  rw [mem_rLowNonExcedancePlaces_iff] at hxB
  rw [mem_rExcedanceLetters_iff] at hxE
  omega

theorem notMem_rLowNonExcedancePlaces_of_le (π : Perm (Fin m)) {r : ℕ} {x : Fin m}
    (hx : r ≤ (x : ℕ) + 1) : x ∉ (rLowNonExcedancePlaces π) r := by
  rw [mem_rLowNonExcedancePlaces_iff]
  omega

theorem notMem_rLowExcedancePlaces_of_le (π : Perm (Fin m)) {r : ℕ} {x : Fin m}
    (hx : r ≤ (x : ℕ) + 1) : x ∉ (rLowExcedancePlaces π) r := by
  rw [mem_rLowExcedancePlaces_iff]
  omega

theorem mem_rLowNonExcedancePlaces_implies_notMem_rExcedancePlaces (π : Perm (Fin m)) (r : ℕ)
    {x : Fin m} (hx : x ∈ (rLowNonExcedancePlaces π) r) : x ∉ (rExcedancePlaces π) r := by
  rw [mem_rLowNonExcedancePlaces_iff] at hx
  rw [mem_rExcedancePlaces_iff]
  omega

end LowPartition

section RDenLabel

variable {m : ℕ}

/-- The $r$-level-den-labeling of the `m + 1` spaces around `{0, ..., m - 1}` for
`π : Perm (Fin m)`: `Fin.last m` receives `0`, `x.castSucc` with `x ∈ (rExcedanceLetters π) r`
receives `(((rExcedanceLetters π) r).filter (x ≤ ·)).card`, `x.castSucc` with
`x ∈ (rLowNonExcedancePlaces π) r` receives
`((rExcedanceLetters π) r).card + (((rLowNonExcedancePlaces π) r).filter (· ≤ x)).card`, and the
remaining `x.castSucc` receive
`((rExcedanceLetters π) r).card + ((rLowNonExcedancePlaces π) r).card +
(((rExcedanceLetters π) r ∪ (rLowNonExcedancePlaces π) r)ᶜ.filter (· ≤ x)).card`. -/
def rDenLabel (π : Perm (Fin m)) (r : ℕ) : Fin (m + 1) → Fin (m + 1) :=
  Fin.lastCases 0 fun x ↦
    let E := (rExcedanceLetters π) r
    let B := (rLowNonExcedancePlaces π) r
    if x ∈ E then
      ⟨(E.filter (x ≤ ·)).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))⟩
    else if x ∈ B then
      ⟨E.card + (B.filter (· ≤ x)).card, by
        have h1 : (B.filter (· ≤ x)).card ≤ B.card := Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : E.card + B.card = (E ∪ B).card :=
          (Finset.card_union_of_disjoint
            (disjoint_rLowNonExcedancePlaces_rExcedanceLetters π r).symm).symm
        have h3 : (E ∪ B).card ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
        omega⟩
    else
      ⟨E.card + B.card + ((E ∪ B)ᶜ.filter (· ≤ x)).card, by
        have h1 : ((E ∪ B)ᶜ.filter (· ≤ x)).card ≤ (E ∪ B)ᶜ.card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : E.card + B.card = (E ∪ B).card :=
          (Finset.card_union_of_disjoint
            (disjoint_rLowNonExcedancePlaces_rExcedanceLetters π r).symm).symm
        have h3 : (E ∪ B).card + (E ∪ B)ᶜ.card = m := by
          rw [Finset.card_add_card_compl, Fintype.card_fin]
        omega⟩

theorem rDenLabel_def (π : Perm (Fin m)) (r : ℕ) :
    (rDenLabel π) r =
      Fin.lastCases 0 fun x ↦
        let E := (rExcedanceLetters π) r
        let B := (rLowNonExcedancePlaces π) r
        if x ∈ E then
          ⟨(E.filter (x ≤ ·)).card,
            Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))⟩
        else if x ∈ B then
          ⟨E.card + (B.filter (· ≤ x)).card, by
            have h1 : (B.filter (· ≤ x)).card ≤ B.card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            have h2 : E.card + B.card = (E ∪ B).card :=
              (Finset.card_union_of_disjoint
                (disjoint_rLowNonExcedancePlaces_rExcedanceLetters π r).symm).symm
            have h3 : (E ∪ B).card ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
            omega⟩
        else
          ⟨E.card + B.card + ((E ∪ B)ᶜ.filter (· ≤ x)).card, by
            have h1 : ((E ∪ B)ᶜ.filter (· ≤ x)).card ≤ (E ∪ B)ᶜ.card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            have h2 : E.card + B.card = (E ∪ B).card :=
              (Finset.card_union_of_disjoint
                (disjoint_rLowNonExcedancePlaces_rExcedanceLetters π r).symm).symm
            have h3 : (E ∪ B).card + (E ∪ B)ᶜ.card = m := by
              rw [Finset.card_add_card_compl, Fintype.card_fin]
            omega⟩ :=
  rfl

@[simp, grind =]
theorem rDenLabel_last (π : Perm (Fin m)) (r : ℕ) : (rDenLabel π) r (Fin.last m) = 0 := by
  dsimp only [rDenLabel]
  rw [Fin.lastCases_last]

theorem rDenLabel_castSucc_of_mem_rExcedanceLetters {π : Perm (Fin m)} {r : ℕ} {x : Fin m}
    (hx : x ∈ (rExcedanceLetters π) r) :
    ((rDenLabel π) r x.castSucc : ℕ) = (((rExcedanceLetters π) r).filter (x ≤ ·)).card := by
  dsimp only [rDenLabel]
  rw [Fin.lastCases_castSucc, ite_eq_left hx]

theorem rDenLabel_castSucc_of_mem_rLowNonExcedancePlaces {π : Perm (Fin m)} {r : ℕ} {x : Fin m}
    (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    ((rDenLabel π) r x.castSucc : ℕ) =
      ((rExcedanceLetters π) r).card + (((rLowNonExcedancePlaces π) r).filter (· ≤ x)).card := by
  have hxE : x ∉ (rExcedanceLetters π) r :=
    Finset.disjoint_left.mp (disjoint_rLowNonExcedancePlaces_rExcedanceLetters π r) hx
  dsimp only [rDenLabel]
  rw [Fin.lastCases_castSucc, ite_eq_right hxE, ite_eq_left hx]

theorem rDenLabel_castSucc_of_notMem {π : Perm (Fin m)} {r : ℕ} {x : Fin m}
    (hxE : x ∉ (rExcedanceLetters π) r) (hxB : x ∉ (rLowNonExcedancePlaces π) r) :
    ((rDenLabel π) r x.castSucc : ℕ) =
      ((rExcedanceLetters π) r).card + ((rLowNonExcedancePlaces π) r).card +
        ((((rExcedanceLetters π) r ∪ (rLowNonExcedancePlaces π) r)ᶜ).filter (· ≤ x)).card := by
  dsimp only [rDenLabel]
  rw [Fin.lastCases_castSucc, ite_eq_right hxE, ite_eq_right hxB]

theorem rDenLabel_castSucc_pos (π : Perm (Fin m)) (r : ℕ) (x : Fin m) :
    0 < ((rDenLabel π) r x.castSucc : ℕ) := by
  by_cases hxE : x ∈ (rExcedanceLetters π) r
  · rw [rDenLabel_castSucc_of_mem_rExcedanceLetters hxE]
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxE, le_rfl⟩⟩
  · by_cases hxB : x ∈ (rLowNonExcedancePlaces π) r
    · rw [rDenLabel_castSucc_of_mem_rLowNonExcedancePlaces hxB]
      have hpos : 0 < (((rLowNonExcedancePlaces π) r).filter (· ≤ x)).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxB, le_rfl⟩⟩
      omega
    · rw [rDenLabel_castSucc_of_notMem hxE hxB]
      have hpos :
          0 < ((((rExcedanceLetters π) r ∪ (rLowNonExcedancePlaces π) r)ᶜ).filter (· ≤ x)).card :=
        Finset.card_pos.mpr
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr (by simp [hxE, hxB]), le_rfl⟩⟩
      omega

theorem rDenLabel_castSucc_ne_zero (π : Perm (Fin m)) (r : ℕ) (x : Fin m) :
    (rDenLabel π) r x.castSucc ≠ 0 := fun h ↦ by
  have hpos := rDenLabel_castSucc_pos π r x
  rw [h, Fin.val_zero] at hpos
  exact Nat.lt_irrefl 0 hpos

@[simp, grind =]
theorem rDenLabel_eq_zero_iff (π : Perm (Fin m)) (r : ℕ) (p : Fin (m + 1)) :
    (rDenLabel π) r p = 0 ↔ p = Fin.last m := by
  refine Fin.lastCases (by simp) (fun x ↦ ?_) p
  exact ⟨fun h ↦ absurd h (rDenLabel_castSucc_ne_zero π r x),
    fun h ↦ absurd h (Fin.castSucc_ne_last x)⟩

theorem rDenLabel_castSucc_le_card_of_mem {π : Perm (Fin m)} {r : ℕ} {x : Fin m}
    (hx : x ∈ (rExcedanceLetters π) r) :
    ((rDenLabel π) r x.castSucc : ℕ) ≤ ((rExcedanceLetters π) r).card := by
  rw [rDenLabel_castSucc_of_mem_rExcedanceLetters hx]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem card_lt_rDenLabel_castSucc_of_mem_rLowNonExcedancePlaces {π : Perm (Fin m)} {r : ℕ}
    {x : Fin m} (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    ((rExcedanceLetters π) r).card < ((rDenLabel π) r x.castSucc : ℕ) ∧
      ((rDenLabel π) r x.castSucc : ℕ) ≤
        ((rExcedanceLetters π) r).card + ((rLowNonExcedancePlaces π) r).card := by
  rw [rDenLabel_castSucc_of_mem_rLowNonExcedancePlaces hx]
  have hpos : 0 < (((rLowNonExcedancePlaces π) r).filter (· ≤ x)).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, le_rfl⟩⟩
  have hle : (((rLowNonExcedancePlaces π) r).filter (· ≤ x)).card ≤
      ((rLowNonExcedancePlaces π) r).card := Finset.card_le_card (Finset.filter_subset _ _)
  omega

theorem card_add_lt_rDenLabel_castSucc_of_notMem {π : Perm (Fin m)} {r : ℕ} {x : Fin m}
    (hxE : x ∉ (rExcedanceLetters π) r) (hxB : x ∉ (rLowNonExcedancePlaces π) r) :
    ((rExcedanceLetters π) r).card + ((rLowNonExcedancePlaces π) r).card <
      ((rDenLabel π) r x.castSucc : ℕ) := by
  rw [rDenLabel_castSucc_of_notMem hxE hxB]
  have hpos :
      0 < ((((rExcedanceLetters π) r ∪ (rLowNonExcedancePlaces π) r)ᶜ).filter (· ≤ x)).card :=
    Finset.card_pos.mpr
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr (by simp [hxE, hxB]), le_rfl⟩⟩
  omega

private lemma card_filter_ge_strictAnti {E : Finset (Fin m)} {x y : Fin m}
    (hx : x ∈ E) (hxy : x < y) : (E.filter (y ≤ ·)).card < (E.filter (x ≤ ·)).card :=
  Finset.card_lt_card ⟨fun _ hz ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hz).1, hxy.le.trans (Finset.mem_filter.mp hz).2⟩,
    fun hsub ↦ (not_le_of_gt hxy)
      (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hx, le_rfl⟩))).2⟩

private lemma card_filter_le_strictMono {S : Finset (Fin m)} {x y : Fin m}
    (hy : y ∈ S) (hxy : x < y) : (S.filter (· ≤ x)).card < (S.filter (· ≤ y)).card :=
  Finset.card_lt_card ⟨fun _ hz ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans hxy.le⟩,
    fun hsub ↦ (not_le_of_gt hxy)
      (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hy, le_rfl⟩))).2⟩

/-- `(rDenLabel π) r` is injective on `Fin (m + 1)`. -/
theorem rDenLabel_injective (π : Perm (Fin m)) (r : ℕ) :
    Function.Injective ((rDenLabel π) r) := by
  intro p q hpq
  refine Fin.lastCases (fun h ↦ ?_) (fun x h ↦ ?_) p hpq
  · rw [rDenLabel_last] at h; exact ((rDenLabel_eq_zero_iff π r q).mp h.symm).symm
  · refine Fin.lastCases (fun h ↦ ?_) (fun y h ↦ ?_) q h
    · rw [rDenLabel_last] at h; exact absurd h (rDenLabel_castSucc_ne_zero π r x)
    · have hval : ((rDenLabel π) r x.castSucc : ℕ) = ((rDenLabel π) r y.castSucc : ℕ) :=
        congrArg Fin.val h
      by_cases hxE : x ∈ (rExcedanceLetters π) r <;> by_cases hyE : y ∈ (rExcedanceLetters π) r
      · rw [rDenLabel_castSucc_of_mem_rExcedanceLetters hxE,
          rDenLabel_castSucc_of_mem_rExcedanceLetters hyE] at hval
        rcases lt_trichotomy x y with hlt | rfl | hgt
        · exact absurd hval.symm (card_filter_ge_strictAnti hxE hlt).ne
        · rfl
        · exact absurd hval (card_filter_ge_strictAnti hyE hgt).ne
      · have hx1 := rDenLabel_castSucc_le_card_of_mem hxE
        by_cases hyB : y ∈ (rLowNonExcedancePlaces π) r
        · have hy1 := (card_lt_rDenLabel_castSucc_of_mem_rLowNonExcedancePlaces hyB).1; omega
        · have hy1 := card_add_lt_rDenLabel_castSucc_of_notMem hyE hyB; omega
      · have hy1 := rDenLabel_castSucc_le_card_of_mem hyE
        by_cases hxB : x ∈ (rLowNonExcedancePlaces π) r
        · have hx1 := (card_lt_rDenLabel_castSucc_of_mem_rLowNonExcedancePlaces hxB).1; omega
        · have hx1 := card_add_lt_rDenLabel_castSucc_of_notMem hxE hxB; omega
      · by_cases hxB : x ∈ (rLowNonExcedancePlaces π) r <;>
          by_cases hyB : y ∈ (rLowNonExcedancePlaces π) r
        · rw [rDenLabel_castSucc_of_mem_rLowNonExcedancePlaces hxB,
            rDenLabel_castSucc_of_mem_rLowNonExcedancePlaces hyB] at hval
          have hval' : (((rLowNonExcedancePlaces π) r).filter (· ≤ x)).card =
              (((rLowNonExcedancePlaces π) r).filter (· ≤ y)).card := by omega
          rcases lt_trichotomy x y with hlt | rfl | hgt
          · exact absurd hval' (card_filter_le_strictMono hyB hlt).ne
          · rfl
          · exact absurd hval'.symm (card_filter_le_strictMono hxB hgt).ne
        · have hx1 := (card_lt_rDenLabel_castSucc_of_mem_rLowNonExcedancePlaces hxB).2
          have hy1 := card_add_lt_rDenLabel_castSucc_of_notMem hyE hyB; omega
        · have hy1 := (card_lt_rDenLabel_castSucc_of_mem_rLowNonExcedancePlaces hyB).2
          have hx1 := card_add_lt_rDenLabel_castSucc_of_notMem hxE hxB; omega
        · rw [rDenLabel_castSucc_of_notMem hxE hxB, rDenLabel_castSucc_of_notMem hyE hyB] at hval
          have hval' :
              ((((rExcedanceLetters π) r ∪ (rLowNonExcedancePlaces π) r)ᶜ).filter (· ≤ x)).card =
                ((((rExcedanceLetters π) r ∪ (rLowNonExcedancePlaces π) r)ᶜ).filter
                  (· ≤ y)).card := by
            omega
          have hxC : x ∈ ((rExcedanceLetters π) r ∪ (rLowNonExcedancePlaces π) r)ᶜ :=
            Finset.mem_compl.mpr (by simp [hxE, hxB])
          have hyC : y ∈ ((rExcedanceLetters π) r ∪ (rLowNonExcedancePlaces π) r)ᶜ :=
            Finset.mem_compl.mpr (by simp [hyE, hyB])
          rcases lt_trichotomy x y with hlt | rfl | hgt
          · exact absurd hval' (card_filter_le_strictMono hyC hlt).ne
          · rfl
          · exact absurd hval'.symm (card_filter_le_strictMono hxC hgt).ne

/-- The $r$-level-den-labeling bundled as a bijection `Fin (m + 1) ≃ Fin (m + 1)`. -/
noncomputable def rDenLabelEquiv (π : Perm (Fin m)) (r : ℕ) : Fin (m + 1) ≃ Fin (m + 1) :=
  Equiv.ofBijective ((rDenLabel π) r)
    ((Fintype.bijective_iff_injective_and_card ((rDenLabel π) r)).mpr
      ⟨rDenLabel_injective π r, rfl⟩)

@[simp, grind =]
theorem rDenLabelEquiv_apply (π : Perm (Fin m)) (r : ℕ) (p : Fin (m + 1)) :
    (rDenLabelEquiv π) r p = (rDenLabel π) r p :=
  rfl

@[simp, grind =]
theorem rDenLabelEquiv_symm_zero (π : Perm (Fin m)) (r : ℕ) :
    ((rDenLabelEquiv π) r).symm 0 = Fin.last m :=
  ((rDenLabelEquiv π) r).symm_apply_eq.mpr (rDenLabel_last π r).symm

@[simp, grind =]
theorem rDenLabelEquiv_symm_eq_last_iff (π : Perm (Fin m)) (r : ℕ) (c : Fin (m + 1)) :
    ((rDenLabelEquiv π) r).symm c = Fin.last m ↔ c = 0 := by
  rw [Equiv.symm_apply_eq, rDenLabelEquiv_apply, rDenLabel_last, eq_comm]

theorem exists_castSucc_rDenLabelEquiv_symm_of_ne_zero (π : Perm (Fin m)) (r : ℕ)
    {c : Fin (m + 1)} (hc : c ≠ 0) :
    ∃ x : Fin m, ((rDenLabelEquiv π) r).symm c = x.castSucc := by
  obtain ⟨x, hx⟩ := Fin.exists_castSucc_eq.mpr
    (fun h ↦ hc ((rDenLabelEquiv_symm_eq_last_iff π r c).mp h))
  exact ⟨x, hx.symm⟩

theorem rDenLabel_le_iff (π : Perm (Fin m)) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m + 1)
    (p : Fin (m + 1)) :
    ((rDenLabel π) r p : ℕ) ≤ (rExcedanceCount π) r + r - 1 ↔
      p = Fin.last m ∨
        ∃ x ∈ (rExcedanceLetters π) r ∪ (rLowNonExcedancePlaces π) r, p = x.castSucc := by
  rw [← card_rLowNonExcedancePlaces_add_card_rExcedanceLetters π hr1 hrm]
  refine Fin.lastCases (by simp) (fun x ↦ ?_) p
  simp only [Fin.castSucc_ne_last, false_or, Finset.mem_union, Fin.castSucc_inj, exists_eq_right']
  by_cases hxE : x ∈ (rExcedanceLetters π) r
  · have h1 := rDenLabel_castSucc_le_card_of_mem hxE
    exact iff_of_true (by omega) (Or.inl hxE)
  · by_cases hxB : x ∈ (rLowNonExcedancePlaces π) r
    · have h1 := (card_lt_rDenLabel_castSucc_of_mem_rLowNonExcedancePlaces hxB).2
      exact iff_of_true (by omega) (Or.inr hxB)
    · have hgt := card_add_lt_rDenLabel_castSucc_of_notMem hxE hxB
      exact iff_of_false (by omega) (not_or.mpr ⟨hxE, hxB⟩)

theorem le_rDenLabel_of_mem_rLowExcedancePlaces (π : Perm (Fin m)) {r : ℕ} (hr1 : 1 ≤ r)
    (hrm : r ≤ m + 1) {x : Fin m} (hx : x ∈ (rLowExcedancePlaces π) r) :
    ((rDenLabel π) r x.castSucc : ℕ) =
      (rExcedanceCount π) r + r - 1 + (((rLowExcedancePlaces π) r).filter (· ≤ x)).card := by
  have hxE : x ∉ (rExcedanceLetters π) r := by
    rw [mem_rLowExcedancePlaces_iff] at hx
    rw [mem_rExcedanceLetters_iff]
    intro h
    exact (Fin.lt_def.mp h.1).not_ge (by omega)
  have hxB : x ∉ (rLowNonExcedancePlaces π) r :=
    Finset.disjoint_left.mp (disjoint_rLowExcedancePlaces_rLowNonExcedancePlaces π r) hx
  rw [rDenLabel_castSucc_of_notMem hxE hxB,
    Nat.add_comm ((rExcedanceLetters π) r).card ((rLowNonExcedancePlaces π) r).card,
    card_rLowNonExcedancePlaces_add_card_rExcedanceLetters π hr1 hrm]
  congr 2
  ext u
  simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_union, mem_rExcedanceLetters_iff,
    mem_rLowNonExcedancePlaces_iff, mem_rLowExcedancePlaces_iff]
  have hxr : (x : ℕ) + 1 < r := (mem_rLowExcedancePlaces_iff π r x).mp hx |>.1
  constructor
  · rintro ⟨hu, hux⟩
    have hur : (u : ℕ) + 1 < r := by
      have : (u : ℕ) ≤ (x : ℕ) := hux
      omega
    have hu_ge : r ≤ (π u : ℕ) + 1 := by
      by_contra hlt
      exact hu (Or.inr ⟨hur, by omega⟩)
    exact ⟨⟨hur, hu_ge⟩, hux⟩
  · rintro ⟨⟨hur, hu_ge⟩, hux⟩
    refine ⟨not_or.mpr ⟨fun hE ↦ ?_, fun hB ↦ by omega⟩, hux⟩
    exact (Fin.lt_def.mp hE.1).not_ge (by omega)

theorem rDenLabel_of_mem_rLowNonExcedancePlaces_eq (π : Perm (Fin m)) {r : ℕ} {x : Fin m}
    (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    ((rDenLabel π) r x.castSucc : ℕ) =
      (rExcedanceCount π) r +
        (((rLowExcedancePlaces π) r).filter (· < x)).card +
        (((rLowExcedancePlaces π) r).filter (x < ·)).card +
        (((rLowNonExcedancePlaces π) r).filter (· ≤ x)).card ∧
      (x : ℕ) + 1 =
        (((rLowExcedancePlaces π) r).filter (· < x)).card +
        (((rLowNonExcedancePlaces π) r).filter (· ≤ x)).card := by
  have hA : ((rLowExcedancePlaces π) r).card =
      (((rLowExcedancePlaces π) r).filter (· < x)).card +
        (((rLowExcedancePlaces π) r).filter (x < ·)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hi
        rcases lt_trichotomy i x with h | rfl | h
        · exact Or.inl ⟨hi, h⟩
        · exact absurd hi (Finset.disjoint_right.mp
            (disjoint_rLowExcedancePlaces_rLowNonExcedancePlaces π r) hx)
        · exact Or.inr ⟨hi, h⟩
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter] at hi1 hi2
      exact (hi1.2.trans hi2.2).false
  have hB : (x : ℕ) + 1 =
      (((rLowExcedancePlaces π) r).filter (· < x)).card +
        (((rLowNonExcedancePlaces π) r).filter (· ≤ x)).card := by
    rw [← Finset.card_union_of_disjoint]
    · have hun : ((rLowExcedancePlaces π) r).filter (· < x) ∪
          ((rLowNonExcedancePlaces π) r).filter (· ≤ x) = Finset.Iic x := by
        ext i
        have hxr : (x : ℕ) + 1 < r := (mem_rLowNonExcedancePlaces_iff π r x).mp hx |>.1
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Iic,
          mem_rLowExcedancePlaces_iff, mem_rLowNonExcedancePlaces_iff]
        constructor
        · rintro (⟨_, hix⟩ | ⟨_, hix⟩)
          · exact hix.le
          · exact hix
        · intro hix
          have hir : (i : ℕ) + 1 < r := by
            have : (i : ℕ) ≤ (x : ℕ) := hix
            omega
          rcases lt_or_ge ((π i : ℕ) + 1) r with hlt | hge
          · exact Or.inr ⟨⟨hir, hlt⟩, hix⟩
          · refine Or.inl ⟨⟨hir, hge⟩, lt_of_le_of_ne hix ?_⟩
            rintro rfl
            have := (mem_rLowNonExcedancePlaces_iff π r i).mp hx |>.2
            omega
      rw [hun, Fin.card_Iic]
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter] at hi1 hi2
      exact Finset.disjoint_left.mp
        (disjoint_rLowExcedancePlaces_rLowNonExcedancePlaces π r) hi1.1 hi2.1
  refine ⟨?_, hB⟩
  rw [rDenLabel_castSucc_of_mem_rLowNonExcedancePlaces hx, card_rExcedanceLetters,
    ← card_rLowExcedancePlaces_add_rExcedanceCount, hA]
  omega

/-- **Remark `\ref{ob1}`**: for every index `x : Fin m` with `r ≤ (x : ℕ) + 1` (i.e. $x \ge r$
in 1-indexed notation), the $r$-level-den-labeling `(rDenLabel π) r x.castSucc` coincides with
`(denLabel π) x.castSucc`. -/
theorem rDenLabel_castSucc_eq_denLabel_of_le (π : Perm (Fin m)) {r : ℕ} {x : Fin m}
    (hx : r ≤ (x : ℕ) + 1) :
    (rDenLabel π) r x.castSucc = (denLabel π) x.castSucc := by
  apply Fin.ext
  have hEsub : (rExcedanceLetters π) r =
      ((rExcedanceLetters π) 1).filter fun v : Fin m ↦ r ≤ (v : ℕ) + 1 := by
    ext v
    simp only [mem_rExcedanceLetters_iff, Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, Nat.succ_pos _⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  have hE_ge : ((rExcedanceLetters π) r).filter (x ≤ ·) =
      ((rExcedanceLetters π) 1).filter (x ≤ ·) := by
    ext v
    simp only [Finset.mem_filter, mem_rExcedanceLetters_iff]
    constructor
    · rintro ⟨⟨h1, _⟩, hxv⟩
      exact ⟨⟨h1, Nat.succ_pos _⟩, hxv⟩
    · rintro ⟨⟨h1, _⟩, hxv⟩
      have hrv : r ≤ (v : ℕ) + 1 := hx.trans (Nat.add_le_add_right hxv 1)
      exact ⟨⟨h1, hrv⟩, hxv⟩
  have hxE_iff : x ∈ (rExcedanceLetters π) r ↔ x ∈ (rExcedanceLetters π) 1 := by
    simp only [mem_rExcedanceLetters_iff]
    exact ⟨fun h ↦ ⟨h.1, Nat.succ_pos _⟩, fun h ↦ ⟨h.1, hx⟩⟩
  by_cases hxE : x ∈ (rExcedanceLetters π) r
  · rw [rDenLabel_castSucc_of_mem_rExcedanceLetters hxE,
      denLabel_castSucc_of_mem (hxE_iff.mp hxE), hE_ge]
  · have hxE1 : x ∉ (rExcedanceLetters π) 1 := fun h ↦ hxE (hxE_iff.mpr h)
    have hxB : x ∉ (rLowNonExcedancePlaces π) r := notMem_rLowNonExcedancePlaces_of_le π hx
    rw [rDenLabel_castSucc_of_notMem hxE hxB, denLabel_castSucc_of_notMem hxE1,
      ← card_rExcedanceLetters_one]
    have hsplit (S : Finset (Fin m)) (hxS : x ∉ S) :
        S.card + (Sᶜ.filter (· ≤ x)).card = (S.filter (x < ·)).card + ((x : ℕ) + 1) := by
      have hS_split : S.card = (S.filter (· ≤ x)).card + (S.filter (x < ·)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext v
          simp only [Finset.mem_union, Finset.mem_filter]
          exact ⟨fun hv ↦ (le_or_gt v x).elim (fun h ↦ Or.inl ⟨hv, h⟩) (fun h ↦ Or.inr ⟨hv, h⟩),
            fun h ↦ h.elim And.left And.left⟩
        · rw [Finset.disjoint_left]
          intro v hv1 hv2
          simp only [Finset.mem_filter] at hv1 hv2
          exact hv2.2.not_ge hv1.2
      have hIic : (S.filter (· ≤ x)).card + (Sᶜ.filter (· ≤ x)).card = (x : ℕ) + 1 := by
        rw [← Finset.card_union_of_disjoint]
        · have hun : S.filter (· ≤ x) ∪ Sᶜ.filter (· ≤ x) = Finset.Iic x := by
            ext v
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_Iic]
            tauto
          rw [hun, Fin.card_Iic]
        · rw [Finset.disjoint_left]
          intro v hv1 hv2
          simp only [Finset.mem_filter, Finset.mem_compl] at hv1 hv2
          exact hv2.1 hv1.1
      have _ := hxS
      omega
    have hEB_split :
        ((rExcedanceLetters π) r).card + ((rLowNonExcedancePlaces π) r).card =
          ((rExcedanceLetters π) r ∪ (rLowNonExcedancePlaces π) r).card :=
      (Finset.card_union_of_disjoint
        (disjoint_rLowNonExcedancePlaces_rExcedanceLetters π r).symm).symm
    have hEB_gt : ((rExcedanceLetters π) r ∪ (rLowNonExcedancePlaces π) r).filter (x < ·) =
        ((rExcedanceLetters π) 1).filter (x < ·) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_union, mem_rExcedanceLetters_iff,
        mem_rLowNonExcedancePlaces_iff]
      constructor
      · rintro ⟨h_mem, hxv⟩
        rcases h_mem with ⟨h1, _⟩ | ⟨hvr, _⟩
        · exact ⟨⟨h1, Nat.succ_pos _⟩, hxv⟩
        · have : (x : ℕ) < (v : ℕ) := hxv
          omega
      · rintro ⟨⟨h1, _⟩, hxv⟩
        have hrv : r ≤ (v : ℕ) + 1 := by
          have : (x : ℕ) < (v : ℕ) := hxv
          omega
        exact ⟨Or.inl ⟨h1, hrv⟩, hxv⟩
    rw [hEB_split,
      hsplit ((rExcedanceLetters π) r ∪ (rLowNonExcedancePlaces π) r) (by simp [hxE, hxB]),
      hsplit ((rExcedanceLetters π) 1) hxE1, hEB_gt]

theorem rDenLabelEquiv_symm_eq_denLabelEquiv_symm_of_ge (π : Perm (Fin m)) {r : ℕ}
    {c : Fin (m + 1)} {x : Fin m} (hx : ((rDenLabelEquiv π) r).symm c = x.castSucc)
    (hr : r ≤ (x : ℕ) + 1) :
    ((rDenLabelEquiv π) r).symm c = (denLabelEquiv π).symm c := by
  rw [hx, Equiv.eq_symm_apply, denLabelEquiv_apply, ← rDenLabel_castSucc_eq_denLabel_of_le π hr,
    ← rDenLabelEquiv_apply, ← hx, Equiv.apply_symm_apply]

end RDenLabel

section RGrandeFixed

variable {n : ℕ}

/-- Position `i : Fin n` is an *$r$-level grande-fixed place* of `τ : Perm (Fin n)` when
`r ≤ (i : ℕ) + 1` (i.e. $i \ge r$ in 1-indexed notation) and `(IsGrandeFixedAt τ) i`. -/
def IsRGrandeFixedAt (τ : Perm (Fin n)) (r : ℕ) (i : Fin n) : Prop :=
  r ≤ (i : ℕ) + 1 ∧ (IsGrandeFixedAt τ) i

@[simp, grind =]
theorem isRGrandeFixedAt_iff (τ : Perm (Fin n)) (r : ℕ) (i : Fin n) :
    (IsRGrandeFixedAt τ) r i ↔ r ≤ (i : ℕ) + 1 ∧ (IsGrandeFixedAt τ) i :=
  Iff.rfl

/-- Computable decidability of `IsRGrandeFixedAt` on `Fin n`. -/
@[instance_reducible]
def instDecidablePredIsRGrandeFixedAt (τ : Perm (Fin n)) (r : ℕ) :
    DecidablePred ((IsRGrandeFixedAt τ) r) :=
  fun i ↦
    let _ : Decidable ((IsGrandeFixedAt τ) i) := instDecidablePredIsGrandeFixedAt τ i
    inferInstanceAs (Decidable (r ≤ (i : ℕ) + 1 ∧ (IsGrandeFixedAt τ) i))

attribute [local instance] instDecidablePredIsRGrandeFixedAt

/-- The finset of $r$-level grande-fixed places of `τ : Perm (Fin n)`. -/
def rGrandeFixedSet (τ : Perm (Fin n)) (r : ℕ) : Finset (Fin n) :=
  let _ : DecidablePred ((IsRGrandeFixedAt τ) r) := instDecidablePredIsRGrandeFixedAt τ r
  Finset.univ.filter ((IsRGrandeFixedAt τ) r)

theorem rGrandeFixedSet_def (τ : Perm (Fin n)) (r : ℕ) :
    (rGrandeFixedSet τ) r = Finset.univ.filter ((IsRGrandeFixedAt τ) r) :=
  rfl

@[simp, grind =]
theorem mem_rGrandeFixedSet_iff (τ : Perm (Fin n)) (r : ℕ) (i : Fin n) :
    i ∈ (rGrandeFixedSet τ) r ↔ (IsRGrandeFixedAt τ) r i := by
  simp [rGrandeFixedSet_def]

@[simp, grind =]
theorem rGrandeFixedSet_one (τ : Perm (Fin n)) : (rGrandeFixedSet τ) 1 = (grandeFixedSet τ) := by
  ext i
  simp

/-- Characterization of `IsRGrandeFixedAt` in terms of `r`-level excedance letters
`(rExcedanceLetters τ) r`. -/
theorem isRGrandeFixedAt_iff_not_mem_rExcedanceLetters (τ : Perm (Fin n)) (r : ℕ) (i : Fin n) :
    (IsRGrandeFixedAt τ) r i ↔
      r ≤ (i : ℕ) + 1 ∧
        (τ i = i ∨ (i < τ i ∧ ∀ v ∈ (rExcedanceLetters τ) r, ¬ (i ≤ v ∧ v < τ i))) := by
  rw [isRGrandeFixedAt_iff, isGrandeFixedAt_iff_not_mem_rExcedanceLetters]
  refine and_congr_right fun hri ↦ or_congr_right (and_congr_right fun _ ↦ ?_)
  constructor
  · intro h v hv hrange
    rw [mem_rExcedanceLetters_iff] at hv
    exact h v (by rw [mem_rExcedanceLetters_iff]; exact ⟨hv.1, Nat.succ_pos _⟩) hrange
  · intro h v hv hrange
    rw [mem_rExcedanceLetters_iff] at hv
    have hrv : r ≤ (v : ℕ) + 1 := hri.trans (Nat.add_le_add_right hrange.1 1)
    exact h v (by rw [mem_rExcedanceLetters_iff]; exact ⟨hv.1, hrv⟩) hrange

/-- The subset $\mathfrak{S}_{n, r} \subseteq \mathfrak{S}_n$ of permutations with no
$r$-level grande-fixed places. -/
def rGrandeFixedCompl (n r : ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun τ : Perm (Fin n) ↦ (rGrandeFixedSet τ) r = ∅

theorem rGrandeFixedCompl_def (n r : ℕ) :
    rGrandeFixedCompl n r = Finset.univ.filter fun τ : Perm (Fin n) ↦ (rGrandeFixedSet τ) r = ∅ :=
  rfl

@[simp, grind =]
theorem mem_rGrandeFixedCompl_iff {n r : ℕ} (τ : Perm (Fin n)) :
    τ ∈ rGrandeFixedCompl n r ↔ (rGrandeFixedSet τ) r = ∅ := by
  simp [rGrandeFixedCompl_def]

/-- The subset $\mathfrak{S}^*_{n, r} = \{\tau \in \mathfrak{S}_{n, r} \mid r \in
\mathrm{Excp}_r(\tau)\}$ for `1 ≤ r ≤ n` (in 0-indexed `Fin n`, position `⟨r - 1, ...⟩`). -/
def rGrandeFixedComplStar (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n) : Finset (Perm (Fin n)) :=
  (rGrandeFixedCompl n r).filter fun τ : Perm (Fin n) ↦
    ⟨r - 1, by omega⟩ ∈ (rExcedancePlaces τ) r

theorem rGrandeFixedComplStar_def (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    rGrandeFixedComplStar n r hr1 hrn =
      (rGrandeFixedCompl n r).filter fun τ : Perm (Fin n) ↦
        ⟨r - 1, by omega⟩ ∈ (rExcedancePlaces τ) r :=
  rfl

@[simp, grind =]
theorem mem_rGrandeFixedComplStar_iff {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) (τ : Perm (Fin n)) :
    τ ∈ rGrandeFixedComplStar n r hr1 hrn ↔
      τ ∈ rGrandeFixedCompl n r ∧ ⟨r - 1, by omega⟩ ∈ (rExcedancePlaces τ) r := by
  simp [rGrandeFixedComplStar_def]

end RGrandeFixed

section Witnesses

/-- Verification of the paper's $5$-level-den-labeling example on $\pi = 836295417 \in
\mathfrak{S}_9$: `rDenLabel π 5` produces `[6, 4, 7, 5, 8, 3, 9, 2, 1, 0]`. -/
theorem fin9_rDenLabel_running_example :
    let π := (PatternPerm.ofList [8, 3, 6, 2, 9, 5, 4, 1, 7]
      (by decide) (by decide) (by decide)).perm
    (∀ i : Fin 10, ((rDenLabel π) 5 i).val = ([6, 4, 7, 5, 8, 3, 9, 2, 1, 0] : List ℕ)[i.val]) := by
  intro π i
  fin_cases i <;> decide

/-- Verification of the paper's $3$-level grande-fixed place example on
$\tau = 436259817 \in \mathfrak{S}_9$: the 0-indexed $3$-level grande-fixed places are `{4, 6}`
(1-indexed `5` and `7`), while `2` and `5` (1-indexed `3` and `6`) are not. -/
theorem fin9_rGrandeFixed_running_example :
    let τ : Perm (Fin 9) := (PatternPerm.ofList [4, 3, 6, 2, 5, 9, 8, 1, 7]
      (by decide) (by decide) (by decide)).perm
    (rGrandeFixedSet τ) 3 = {4, 6} ∧
      (2 : Fin 9) ∉ (rGrandeFixedSet τ) 3 ∧ (5 : Fin 9) ∉ (rGrandeFixedSet τ) 3 := by
  dsimp only
  decide

end Witnesses

end Papers.arxiv_2408_04185
