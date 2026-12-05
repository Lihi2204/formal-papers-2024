
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathanaël Hassler, Vincent Vajnovszki,
   Dennis Wong, "Greedy Gray Codes for some Restricted Classes of Binary Words",
   arXiv:2406.16405, https://arxiv.org/abs/2406.16405, DOI:
   https://doi.org/10.4204/EPTCS.403.23. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16405.Defs

/-!
# Section 1.2: Homogeneous Gray Codes, Suffix-Partitioned Lists, and the Greedy Algorithm

This module formalizes Section 1.2 of Hassler, Vajnovszki, and Wong (*Greedy Gray Codes for some
Restricted Classes of Binary Words*, `arXiv:2406.16405`, EPTCS 403, 2024, pp. 108–112):

1. **Homogeneous transpositions**:
   - `swapBits w i j`: swaps bit `i` (set to `false`) and bit `j` (set to `true`) in `w`.
   - `IsHomogeneousMove w i j`: bit `i` of `w` is `true` (`1`), bit `j` of `w` is `false` (`0`),
     and every bit strictly between `i` and `j` is `false` (no `1`'s between the transposed bits).
   - `HomogeneousTransposition u v`: `v` is obtained from `u` by a homogeneous transposition.
   - Symmetry, irreflexivity, length and weight preservation, uniqueness of indices `(i, j)`, and
     suffix-cancellation `homogeneousTransposition_append_iff`.
2. **Homogeneous Gray codes and suffix-partitioned lists**:
   - `IsHomogeneousGrayCode S L`: `L` contains each word of `S` exactly once (`L.Nodup` and
     `∀ w, w ∈ L ↔ w ∈ S`) and consecutive words differ by a homogeneous transposition
     (`L.IsChain HomogeneousTransposition`).
   - `IsSuffixPartitioned L`: for every suffix `s`, words in `L` having suffix `s` appear
     consecutively in `L`.
   - Closure under suffix appending (`IsSuffixPartitioned.map_append_suffix`) and disjoint
     last-letter list concatenation (`IsSuffixPartitioned.append_of_last_bit_ne`).
3. **Definition 1.1: The greedy Gray code algorithm**:
   - `PairLex`: lexicographical priority order on `(i, j)` (`i` leftmost `1`, then `j` leftmost
     `0`).
   - `greedyNext S visited w`: selects the `PairLex`-first valid homogeneous transposition from `w`
     into `S \ visited`.
   - `greedyAux` and `greedyList S α`: the list $\mathcal{L}$ obtained by applying the greedy Gray
     code algorithm for $S$ to initial word $\alpha \in S$.
-/

@[expose] public section

namespace Papers.arxiv_2406_16405

open Finset

/-! ## Homogeneous Transpositions -/

/-- Replaces position `i` with `false` (`0`) and position `j` with `true` (`1`) in `w`. -/
def swapBits (w : List Bool) (i j : ℕ) : List Bool :=
  (w.set i false).set j true

lemma swapBits_def (w : List Bool) (i j : ℕ) :
    swapBits w i j = (w.set i false).set j true := rfl

@[simp]
lemma length_swapBits (w : List Bool) (i j : ℕ) :
    (swapBits w i j).length = w.length := by
  simp [swapBits]

/-- Predicate asserting that transposing the `1` at index `i` with the `0` at index `j` in `w`
is a homogeneous transposition (with no `1`'s strictly between `i` and `j`). -/
def IsHomogeneousMove (w : List Bool) (i j : ℕ) : Prop :=
  i < w.length ∧ j < w.length ∧ w[i]? = some true ∧ w[j]? = some false ∧
    ∀ r, min i j < r → r < max i j → w[r]? = some false

instance instDecidableIsHomogeneousMove (w : List Bool) (i j : ℕ) :
    Decidable (IsHomogeneousMove w i j) := by
  unfold IsHomogeneousMove
  exact decidable_of_iff
    (i < w.length ∧ j < w.length ∧ w[i]? = some true ∧ w[j]? = some false ∧
      ((List.range (max i j)).all (fun r =>
        decide (min i j < r → w[r]? = some false))) = true)
    (by
      rw [List.all_eq_true]
      refine and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun _ => and_congr_right fun _ => ?_
      constructor
      · intro h r h1 h2
        have hr : r ∈ List.range (max i j) := List.mem_range.mpr h2
        exact (of_decide_eq_true (h r hr)) h1
      · intro h r hr
        rw [decide_eq_true_eq]
        intro h1
        exact h r h1 (List.mem_range.mp hr))

lemma IsHomogeneousMove.ne {w : List Bool} {i j : ℕ} (h : IsHomogeneousMove w i j) :
    i ≠ j := by
  rintro rfl
  have h1 := h.2.2.1
  have h2 := h.2.2.2.1
  rw [h1] at h2
  cases h2

lemma getElem?_swapBits_first {w : List Bool} {i j : ℕ} (h : IsHomogeneousMove w i j) :
    (swapBits w i j)[i]? = some false := by
  have hij : j ≠ i := h.ne.symm
  simp [swapBits, hij, h.1]

lemma getElem?_swapBits_second {w : List Bool} {i j : ℕ} (h : IsHomogeneousMove w i j) :
    (swapBits w i j)[j]? = some true := by
  simp [swapBits, h.2.1]

lemma getElem?_swapBits_of_ne {w : List Bool} {i j r : ℕ} (hri : r ≠ i) (hrj : r ≠ j) :
    (swapBits w i j)[r]? = w[r]? := by
  simp [swapBits, hri.symm, hrj.symm]

lemma IsHomogeneousMove.symm {w : List Bool} {i j : ℕ} (h : IsHomogeneousMove w i j) :
    IsHomogeneousMove (swapBits w i j) j i := by
  refine ⟨by simp [h.2.1], by simp [h.1], getElem?_swapBits_second h,
    getElem?_swapBits_first h, fun r hmin hmax => ?_⟩
  rw [min_comm] at hmin
  rw [max_comm] at hmax
  have hri : r ≠ i := by omega
  have hrj : r ≠ j := by omega
  rw [getElem?_swapBits_of_ne hri hrj]
  exact h.2.2.2.2 r hmin hmax

lemma swapBits_swapBits {w : List Bool} {i j : ℕ} (h : IsHomogeneousMove w i j) :
    swapBits (swapBits w i j) j i = w := by
  refine List.ext_getElem? (fun r => ?_)
  by_cases hri : r = i
  · subst hri
    rw [swapBits, List.getElem?_set_self (by simp [h.1]), h.2.2.1]
  · by_cases hrj : r = j
    · subst hrj
      rw [getElem?_swapBits_first (IsHomogeneousMove.symm h), h.2.2.2.1]
    · rw [getElem?_swapBits_of_ne hrj hri, getElem?_swapBits_of_ne hri hrj]

lemma eq_of_isHomogeneousMove_of_swapBits_eq {w : List Bool} {i₁ j₁ i₂ j₂ : ℕ}
    (h₁ : IsHomogeneousMove w i₁ j₁) (h₂ : IsHomogeneousMove w i₂ j₂)
    (heq : swapBits w i₁ j₁ = swapBits w i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · by_contra hne
    have hbit : (swapBits w i₂ j₂)[i₁]? = some false := by
      rw [← heq]
      exact getElem?_swapBits_first h₁
    by_cases hij : i₁ = j₂
    · subst hij
      rw [getElem?_swapBits_second h₂] at hbit
      cases hbit
    · rw [getElem?_swapBits_of_ne hne hij, h₁.2.2.1] at hbit
      cases hbit
  · by_contra hne
    have hbit : (swapBits w i₂ j₂)[j₁]? = some true := by
      rw [← heq]
      exact getElem?_swapBits_second h₁
    by_cases hij : j₁ = i₂
    · subst hij
      rw [getElem?_swapBits_first h₂] at hbit
      cases hbit
    · rw [getElem?_swapBits_of_ne hij hne, h₁.2.2.2.1] at hbit
      cases hbit

private lemma count_true_set_false_of_getElem? {w : List Bool} {i : ℕ}
    (hi : w[i]? = some true) :
    (w.set i false).count true + 1 = w.count true := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b w ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      have hrec := ih hi
      cases b with
      | false => simpa using hrec
      | true =>
        simp only [List.set_cons_succ, List.count_cons_self]
        omega

private lemma count_true_set_true_of_getElem? {w : List Bool} {j : ℕ}
    (hj : w[j]? = some false) :
    (w.set j true).count true = w.count true + 1 := by
  induction w generalizing j with
  | nil => simp at hj
  | cons b w ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      simp
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      have hrec := ih hj
      cases b with
      | false => simpa using hrec
      | true =>
        simp only [List.set_cons_succ, List.count_cons_self]
        omega

lemma weight_swapBits_of_isHomogeneousMove {w : List Bool} {i j : ℕ}
    (h : IsHomogeneousMove w i j) :
    weight (swapBits w i j) = weight w := by
  rw [weight_eq_count_true, weight_eq_count_true, swapBits]
  have hj : (w.set i false)[j]? = some false := by
    rw [List.getElem?_set_ne h.ne, h.2.2.2.1]
  have h1 := count_true_set_true_of_getElem? hj
  have h2 := count_true_set_false_of_getElem? h.2.2.1
  omega

lemma swapBits_append_of_lt {w s : List Bool} {i j : ℕ}
    (hi : i < w.length) (hj : j < w.length) :
    swapBits (w ++ s) i j = swapBits w i j ++ s := by
  have hj' : j < (w.set i false).length := by simp [hj]
  rw [swapBits, List.set_append_left _ _ hi, List.set_append_left _ _ hj']
  rfl

lemma isHomogeneousMove_append_iff_of_lt {w s : List Bool} {i j : ℕ}
    (hi : i < w.length) (hj : j < w.length) :
    IsHomogeneousMove (w ++ s) i j ↔ IsHomogeneousMove w i j := by
  unfold IsHomogeneousMove
  have hi' : i < (w ++ s).length := by simp; omega
  have hj' : j < (w ++ s).length := by simp; omega
  rw [List.getElem?_append_left hi, List.getElem?_append_left hj]
  refine ⟨fun ⟨_, _, h1, h2, h3⟩ => ⟨hi, hj, h1, h2, fun r hmin hmax => ?_⟩,
    fun ⟨_, _, h1, h2, h3⟩ => ⟨hi', hj', h1, h2, fun r hmin hmax => ?_⟩⟩
  · have hr : r < w.length := by omega
    rw [← List.getElem?_append_left hr]
    exact h3 r hmin hmax
  · have hr : r < w.length := by omega
    rw [List.getElem?_append_left hr]
    exact h3 r hmin hmax

lemma lt_length_of_isHomogeneousMove_append_of_suffix {w s : List Bool} {i j : ℕ}
    (h : IsHomogeneousMove (w ++ s) i j) (hs : s <:+ swapBits (w ++ s) i j) :
    i < w.length ∧ j < w.length := by
  rcases hs with ⟨u, hu⟩
  have hlen : u.length = w.length := by
    have := congrArg List.length hu
    simp only [List.length_append, length_swapBits] at this
    omega
  constructor
  · by_contra hi
    have hi_ge : w.length ≤ i := Nat.le_of_not_lt hi
    have h1 : (swapBits (w ++ s) i j)[i]? = some false := getElem?_swapBits_first h
    have h2 : (swapBits (w ++ s) i j)[i]? = some true := by
      rw [← hu, List.getElem?_append_right (by omega), hlen,
        ← List.getElem?_append_right hi_ge, h.2.2.1]
    rw [h1] at h2
    cases h2
  · by_contra hj
    have hj_ge : w.length ≤ j := Nat.le_of_not_lt hj
    have h1 : (swapBits (w ++ s) i j)[j]? = some true := getElem?_swapBits_second h
    have h2 : (swapBits (w ++ s) i j)[j]? = some false := by
      rw [← hu, List.getElem?_append_right (by omega), hlen,
        ← List.getElem?_append_right hj_ge, h.2.2.2.1]
    rw [h1] at h2
    cases h2

/-- Two binary words `u` and `v` differ by a homogeneous transposition if `v` is obtained from `u`
by transposing a `1` with a `0` with no `1`'s strictly between them. -/
def HomogeneousTransposition (u v : List Bool) : Prop :=
  ∃ i j, IsHomogeneousMove u i j ∧ v = swapBits u i j

lemma HomogeneousTransposition.symm {u v : List Bool} (h : HomogeneousTransposition u v) :
    HomogeneousTransposition v u := by
  rcases h with ⟨i, j, hm, rfl⟩
  exact ⟨j, i, hm.symm, (swapBits_swapBits hm).symm⟩

lemma HomogeneousTransposition.ne {u v : List Bool} (h : HomogeneousTransposition u v) :
    u ≠ v := by
  rcases h with ⟨i, j, hm, rfl⟩
  intro heq
  have h1 := hm.2.2.1
  have h2 := getElem?_swapBits_first hm
  rw [← heq, h1] at h2
  cases h2

lemma HomogeneousTransposition.length_eq {u v : List Bool} (h : HomogeneousTransposition u v) :
    u.length = v.length := by
  rcases h with ⟨i, j, _, rfl⟩
  simp

lemma HomogeneousTransposition.weight_eq {u v : List Bool} (h : HomogeneousTransposition u v) :
    weight u = weight v := by
  rcases h with ⟨i, j, hm, rfl⟩
  exact (weight_swapBits_of_isHomogeneousMove hm).symm

lemma homogeneousTransposition_append_iff {u v : List Bool} (s : List Bool) :
    HomogeneousTransposition (u ++ s) (v ++ s) ↔ HomogeneousTransposition u v := by
  constructor
  · rintro ⟨i, j, hm, heq⟩
    have hlt := lt_length_of_isHomogeneousMove_append_of_suffix hm ⟨v, heq⟩
    rw [swapBits_append_of_lt hlt.1 hlt.2] at heq
    exact ⟨i, j, (isHomogeneousMove_append_iff_of_lt hlt.1 hlt.2).mp hm,
      List.append_inj_left' heq rfl⟩
  · rintro ⟨i, j, hm, rfl⟩
    exact ⟨i, j, (isHomogeneousMove_append_iff_of_lt hm.1 hm.2.1).mpr hm,
      (swapBits_append_of_lt hm.1 hm.2.1).symm⟩

/-! ## Homogeneous Gray Codes and Suffix-Partitioned Lists -/

/-- A list `L` is a homogeneous Gray code for a finite word set `S` if `L` contains each word of
`S` exactly once and consecutive words in `L` differ by a homogeneous transposition. -/
def IsHomogeneousGrayCode (S : Finset (List Bool)) (L : List (List Bool)) : Prop :=
  L.Nodup ∧ (∀ w, w ∈ L ↔ w ∈ S) ∧ L.IsChain HomogeneousTransposition

lemma isHomogeneousGrayCode_def (S : Finset (List Bool)) (L : List (List Bool)) :
    IsHomogeneousGrayCode S L ↔
      L.Nodup ∧ (∀ w, w ∈ L ↔ w ∈ S) ∧ L.IsChain HomogeneousTransposition := Iff.rfl

/-- A list `L` of binary words is *suffix partitioned* if for every suffix `s`, the words in `L`
having suffix `s` appear consecutively in `L`. -/
def IsSuffixPartitioned (L : List (List Bool)) : Prop :=
  ∀ (s : List Bool) (i j k : ℕ) (hi : i < L.length) (hj : j < L.length) (hk : k < L.length),
    i ≤ j → j ≤ k → s <:+ L[i] → s <:+ L[k] → s <:+ L[j]

@[simp]
lemma isSuffixPartitioned_nil : IsSuffixPartitioned [] := by
  intro _ _ _ _ hi
  simp at hi

@[simp]
lemma isSuffixPartitioned_singleton (w : List Bool) : IsSuffixPartitioned [w] := by
  intro s i j k hi hj _ _ _ hsi _
  have hi0 : i = 0 := by simp at hi; omega
  have hj0 : j = 0 := by simp at hj; omega
  subst hi0 hj0
  exact hsi

private lemma suffix_append_cases {s w t : List Bool} (h : s <:+ w ++ t) :
    s <:+ t ∨ ∃ s', s = s' ++ t ∧ s' <:+ w := by
  rcases h with ⟨u, hu⟩
  rcases List.append_eq_append_iff.mp hu with ⟨a, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · exact Or.inr ⟨a, rfl, u, rfl⟩
  · exact Or.inl ⟨c, rfl⟩

/-- Appending a common suffix `t` to every word in a suffix-partitioned list preserves
`IsSuffixPartitioned`. -/
lemma IsSuffixPartitioned.map_append_suffix {L : List (List Bool)}
    (hL : IsSuffixPartitioned L) (t : List Bool) :
    IsSuffixPartitioned (L.map (· ++ t)) := by
  intro s i j k hi hj hk hij hjk hsi hsk
  simp only [List.length_map] at hi hj hk
  simp only [List.getElem_map] at hsi hsk ⊢
  rcases suffix_append_cases hsi with hst | ⟨s', rfl, hs'i⟩
  · exact hst.trans (List.suffix_append L[j] t)
  · have hs'k : s' <:+ L[k] := by
      rcases hsk with ⟨u, hu⟩
      rw [← List.append_assoc] at hu
      exact ⟨u, List.append_inj_left' hu rfl⟩
    rcases hL s' i j k hi hj hk hij hjk hs'i hs'k with ⟨u, hu⟩
    exact ⟨u, by rw [← List.append_assoc, hu]⟩

/-- Concatenating two suffix-partitioned lists whose words end with distinct final bits `b₁ ≠ b₂`
yields a suffix-partitioned list. -/
lemma IsSuffixPartitioned.append_of_last_bit_ne {L₁ L₂ : List (List Bool)} {b₁ b₂ : Bool}
    (hL₁ : IsSuffixPartitioned L₁) (hL₂ : IsSuffixPartitioned L₂)
    (hb₁ : ∀ w ∈ L₁, [b₁] <:+ w) (hb₂ : ∀ w ∈ L₂, [b₂] <:+ w) (hne : b₁ ≠ b₂) :
    IsSuffixPartitioned (L₁ ++ L₂) := by
  intro s i j k hi hj hk hij hjk hsi hsk
  rcases List.eq_nil_or_concat s with rfl | ⟨s', b, rfl⟩
  · exact List.nil_suffix
  · rw [List.concat_eq_append] at hsi hsk ⊢
    have hbi : [b] <:+ (L₁ ++ L₂)[i] := (List.suffix_append s' [b]).trans hsi
    have hbk : [b] <:+ (L₁ ++ L₂)[k] := (List.suffix_append s' [b]).trans hsk
    have h_side : ∀ idx (hidx : idx < (L₁ ++ L₂).length),
        [b] <:+ (L₁ ++ L₂)[idx] → (b = b₁ ∧ idx < L₁.length) ∨ (b = b₂ ∧ L₁.length ≤ idx) := by
      intro idx hidx hb
      rcases lt_or_ge idx L₁.length with hlt | hge
      · rw [List.getElem_append_left hlt] at hb
        have hb1 := hb₁ L₁[idx] (List.getElem_mem hlt)
        rcases hb with ⟨u, hu⟩
        rcases hb1 with ⟨v, hv⟩
        have hlast := congrArg List.getLast? (hu.trans hv.symm)
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.some.injEq] at hlast
        exact Or.inl ⟨hlast, hlt⟩
      · rw [List.getElem_append_right hge] at hb
        have hlt2 : idx - L₁.length < L₂.length := by simp at hidx; omega
        have hb2 := hb₂ L₂[idx - L₁.length] (List.getElem_mem hlt2)
        rcases hb with ⟨u, hu⟩
        rcases hb2 with ⟨v, hv⟩
        have hlast := congrArg List.getLast? (hu.trans hv.symm)
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.some.injEq] at hlast
        exact Or.inr ⟨hlast, hge⟩
    rcases h_side i hi hbi with ⟨rfl, hi1⟩ | ⟨rfl, hi2⟩
    · rcases h_side k hk hbk with ⟨_, hk1⟩ | ⟨heq, _⟩
      · have hj1 : j < L₁.length := by omega
        rw [List.getElem_append_left hi1] at hsi
        rw [List.getElem_append_left hk1] at hsk
        rw [List.getElem_append_left hj1]
        exact hL₁ (s' ++ [b]) i j k hi1 hj1 hk1 hij hjk hsi hsk
      · exact False.elim (hne heq)
    · rcases h_side k hk hbk with ⟨heq, _⟩ | ⟨_, hk2⟩
      · exact False.elim (hne heq.symm)
      · have hj2 : L₁.length ≤ j := by omega
        rw [List.getElem_append_right hi2] at hsi
        rw [List.getElem_append_right hk2] at hsk
        rw [List.getElem_append_right hj2]
        simp only [List.length_append] at hi hj hk
        exact hL₂ (s' ++ [b]) (i - L₁.length) (j - L₁.length) (k - L₁.length)
          (by omega) (by omega) (by omega) (by omega) (by omega) hsi hsk

/-! ## Definition 1.1: The Greedy Gray Code Algorithm -/

/-- Lexicographical priority order on index pairs `(i, j)`: leftmost `1` (`i`), then leftmost `0`
(`j`). -/
def PairLex (p q : ℕ × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

/-- Strict lexicographical priority order on index pairs `(i, j)`. -/
def StrictPairLex (p q : ℕ × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

lemma PairLex.refl (p : ℕ × ℕ) : PairLex p p :=
  Or.inr ⟨rfl, le_rfl⟩

lemma PairLex.antisymm {p q : ℕ × ℕ} (h1 : PairLex p q) (h2 : PairLex q p) : p = q := by
  ext <;> rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩ <;> omega

lemma StrictPairLex.pairLex {p q : ℕ × ℕ} (h : StrictPairLex p q) : PairLex p q := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, Nat.le_of_lt h2⟩

/-- All index pairs `(i, j)` with `i < n` and `j < n` listed in strict lexicographical order. -/
def candidatePairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap (fun i => (List.range n).map (fun j => (i, j)))

@[simp]
lemma mem_candidatePairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ candidatePairs n ↔ p.1 < n ∧ p.2 < n := by
  rcases p with ⟨i, j⟩
  simp [candidatePairs]

private lemma pairwise_lt_range : ∀ n : ℕ, (List.range n).Pairwise (· < ·)
  | 0 => List.Pairwise.nil
  | n + 1 => by
    rw [List.range_succ, List.pairwise_append]
    refine ⟨pairwise_lt_range n, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    simp only [List.mem_range] at ha
    simp only [List.mem_singleton] at hb
    subst hb
    exact ha

private lemma pairwise_strictPairLex_map_range (i n : ℕ) :
    (List.map (fun j => (i, j)) (List.range n)).Pairwise StrictPairLex := by
  rw [List.pairwise_map]
  exact (pairwise_lt_range n).imp (fun h => Or.inr ⟨rfl, h⟩)

private lemma pairwise_strictPairLex_flatMap_aux (l : List ℕ) (n : ℕ)
    (hl : l.Pairwise (· < ·)) :
    (l.flatMap (fun i => (List.range n).map (fun j => (i, j)))).Pairwise StrictPairLex := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rcases List.pairwise_cons.mp hl with ⟨hi, htl⟩
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨pairwise_strictPairLex_map_range i n, ih htl, ?_⟩
    intro a ha b hb
    rcases List.mem_map.mp ha with ⟨j₁, _, rfl⟩
    rcases List.mem_flatMap.mp hb with ⟨i₂, hi₂, hb'⟩
    rcases List.mem_map.mp hb' with ⟨j₂, _, rfl⟩
    exact Or.inl (hi i₂ hi₂)

lemma pairwise_strictPairLex_candidatePairs (n : ℕ) :
    (candidatePairs n).Pairwise StrictPairLex :=
  pairwise_strictPairLex_flatMap_aux (List.range n) n (pairwise_lt_range n)

/-- Boolean check whether `p = (i, j)` is a valid homogeneous transposition from `w` to an
unvisited word in `S \ visited`. -/
def isValidGreedyPair (S : Finset (List Bool)) (visited : List (List Bool))
    (w : List Bool) (p : ℕ × ℕ) : Bool :=
  decide (IsHomogeneousMove w p.1 p.2 ∧ swapBits w p.1 p.2 ∈ S ∧ swapBits w p.1 p.2 ∉ visited)

lemma isValidGreedyPair_eq_true_iff {S : Finset (List Bool)} {visited : List (List Bool)}
    {w : List Bool} {p : ℕ × ℕ} :
    isValidGreedyPair S visited w p = true ↔
      IsHomogeneousMove w p.1 p.2 ∧ swapBits w p.1 p.2 ∈ S ∧ swapBits w p.1 p.2 ∉ visited := by
  simp [isValidGreedyPair]

/-- Selects the `PairLex`-first valid homogeneous transposition index pair `(i, j)` from `w` into
`S \ visited`. -/
def greedyNextPair (S : Finset (List Bool)) (visited : List (List Bool))
    (w : List Bool) : Option (ℕ × ℕ) :=
  (candidatePairs w.length).find? (isValidGreedyPair S visited w)

/-- **Definition 1.1 (Step 2)**: Given set `S`, current list `visited`, and last word `w`,
homogeneously transposes the leftmost possible `1` with the leftmost possible `0` so that the
resulting word is in `S` but not in `visited`. -/
def greedyNext (S : Finset (List Bool)) (visited : List (List Bool))
    (w : List Bool) : Option (List Bool) :=
  (greedyNextPair S visited w).map (fun p => swapBits w p.1 p.2)

private lemma find?_eq_some_iff_of_pairwise {α : Type*} {R S : α → α → Prop}
    (hrefl : ∀ x, R x x) (hanti : ∀ {x y}, R x y → R y x → x = y)
    (himp : ∀ {x y}, S x y → R x y) {l : List α} (hl : l.Pairwise S)
    (P : α → Bool) (x : α) :
    l.find? P = some x ↔ x ∈ l ∧ P x = true ∧ ∀ y ∈ l, P y = true → R x y := by
  constructor
  · intro h
    rcases List.find?_eq_some_iff_append.mp h with ⟨hp, as, bs, heq, has⟩
    refine ⟨by rw [heq]; simp, hp, fun y hy hpy => ?_⟩
    rw [heq] at hy hl
    simp only [List.mem_append, List.mem_cons] at hy
    rcases hy with hya | hyx | hyb
    · exfalso
      have hfalse := has y hya
      rw [hpy] at hfalse
      cases hfalse
    · subst hyx
      exact hrefl y
    · rw [List.pairwise_append] at hl
      rcases List.pairwise_cons.mp hl.2.1 with ⟨hxb, _⟩
      exact himp (hxb y hyb)
  · rintro ⟨hxl, hpx, hmin⟩
    have hnone : l.find? P ≠ none := by
      rw [Ne, List.find?_eq_none]
      intro hall
      exact hall x hxl hpx
    rcases Option.ne_none_iff_exists'.mp hnone with ⟨x', hx'⟩
    rcases List.find?_eq_some_iff_append.mp hx' with ⟨hpx', as, bs, heq, has⟩
    have hx'l : x' ∈ l := by rw [heq]; simp
    have h1 : R x x' := hmin x' hx'l hpx'
    have h2 : R x' x := by
      rw [heq] at hxl hl
      simp only [List.mem_append, List.mem_cons] at hxl
      rcases hxl with hxa | hxx' | hxb
      · exfalso
        have hfalse := has x hxa
        rw [hpx] at hfalse
        cases hfalse
      · subst hxx'
        exact hrefl x
      · rw [List.pairwise_append] at hl
        rcases List.pairwise_cons.mp hl.2.1 with ⟨hx'b, _⟩
        exact himp (hx'b x hxb)
    rw [hanti h2 h1] at hx'
    exact hx'

lemma greedyNextPair_eq_some_iff {S : Finset (List Bool)} {visited : List (List Bool)}
    {w : List Bool} {p : ℕ × ℕ} :
    greedyNextPair S visited w = some p ↔
      isValidGreedyPair S visited w p = true ∧
        ∀ q, isValidGreedyPair S visited w q = true → PairLex p q := by
  unfold greedyNextPair
  rw [find?_eq_some_iff_of_pairwise PairLex.refl (fun h1 h2 => PairLex.antisymm h1 h2)
    (fun h => StrictPairLex.pairLex h) (pairwise_strictPairLex_candidatePairs w.length)]
  constructor
  · rintro ⟨_, hp, hmin⟩
    refine ⟨hp, fun q hq => ?_⟩
    have hqm : q ∈ candidatePairs w.length := by
      rcases (isValidGreedyPair_eq_true_iff.mp hq).1 with ⟨h1, h2, _⟩
      exact mem_candidatePairs.mpr ⟨h1, h2⟩
    exact hmin q hqm hq
  · rintro ⟨hp, hmin⟩
    have hpm : p ∈ candidatePairs w.length := by
      rcases (isValidGreedyPair_eq_true_iff.mp hp).1 with ⟨h1, h2, _⟩
      exact mem_candidatePairs.mpr ⟨h1, h2⟩
    exact ⟨hpm, hp, fun q _ hq => hmin q hq⟩

lemma greedyNextPair_eq_none_iff {S : Finset (List Bool)} {visited : List (List Bool)}
    {w : List Bool} :
    greedyNextPair S visited w = none ↔
      ∀ p, isValidGreedyPair S visited w p = false := by
  unfold greedyNextPair
  rw [List.find?_eq_none]
  simp only [Bool.not_eq_true]
  constructor
  · intro h p
    by_cases hp : p ∈ candidatePairs w.length
    · exact h p hp
    · rw [Bool.eq_false_iff, Ne, isValidGreedyPair_eq_true_iff]
      rintro ⟨⟨h1, h2, _⟩, _⟩
      exact hp (mem_candidatePairs.mpr ⟨h1, h2⟩)
  · intro h p _
    exact h p

lemma greedyNext_eq_none_iff {S : Finset (List Bool)} {visited : List (List Bool)}
    {w : List Bool} :
    greedyNext S visited w = none ↔
      ∀ i j, IsHomogeneousMove w i j → swapBits w i j ∈ S → swapBits w i j ∈ visited := by
  unfold greedyNext
  rw [Option.map_eq_none_iff, greedyNextPair_eq_none_iff]
  constructor
  · intro h i j hm hs
    by_contra hnv
    have htrue : isValidGreedyPair S visited w (i, j) = true :=
      isValidGreedyPair_eq_true_iff.mpr ⟨hm, hs, hnv⟩
    rw [h (i, j)] at htrue
    cases htrue
  · intro h ⟨i, j⟩
    rw [Bool.eq_false_iff, Ne, isValidGreedyPair_eq_true_iff]
    rintro ⟨hm, hs, hnv⟩
    exact hnv (h i j hm hs)

lemma greedyNext_eq_some_iff {S : Finset (List Bool)} {visited : List (List Bool)}
    {w w' : List Bool} :
    greedyNext S visited w = some w' ↔
      ∃ i j, w' = swapBits w i j ∧
        isValidGreedyPair S visited w (i, j) = true ∧
        ∀ i' j', isValidGreedyPair S visited w (i', j') = true → PairLex (i, j) (i', j') := by
  unfold greedyNext
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨i, j⟩, hp, rfl⟩
    rw [greedyNextPair_eq_some_iff] at hp
    exact ⟨i, j, rfl, hp.1, fun i' j' h' => hp.2 (i', j') h'⟩
  · rintro ⟨i, j, rfl, hp, hmin⟩
    refine ⟨(i, j), ?_, rfl⟩
    rw [greedyNextPair_eq_some_iff]
    exact ⟨hp, fun ⟨i', j'⟩ h' => hmin i' j' h'⟩

/-- Fuel-driven loop of Definition 1.1 appending greedy next words to `L`. -/
def greedyAux (S : Finset (List Bool)) :
    ℕ → List (List Bool) → List Bool → List (List Bool)
  | 0, L, _ => L
  | fuel + 1, L, w =>
    match greedyNext S L w with
    | none => L
    | some w' => greedyAux S fuel (L ++ [w']) w'

lemma greedyAux_succ (S : Finset (List Bool)) (fuel : ℕ) (L : List (List Bool)) (w : List Bool) :
    greedyAux S (fuel + 1) L w =
      match greedyNext S L w with
      | none => L
      | some w' => greedyAux S fuel (L ++ [w']) w' := rfl

/-- **Definition 1.1**: The list $\mathcal{L}$ obtained by applying the greedy Gray code algorithm
for the finite word set $S$ to initial word $\alpha$. -/
def greedyList (S : Finset (List Bool)) (α : List Bool) : List (List Bool) :=
  if α ∈ S then greedyAux S S.card [α] α else []

lemma greedyList_def (S : Finset (List Bool)) (α : List Bool) :
    greedyList S α = if α ∈ S then greedyAux S S.card [α] α else [] := rfl

end Papers.arxiv_2406_16405
