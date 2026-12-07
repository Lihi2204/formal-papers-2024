module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, "Avoidance
   of vincular patterns by Catalan words", arXiv:2405.12435 (v2),
   https://arxiv.org/abs/2405.12435. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12435.SeriesEval

import Mathlib.Data.Nat.Choose.Bounds

/-!
# Descent-Top Combinatorics for Vincular Patterns `21-2` and `21-3`

This module formalizes the shared descent-top combinatorics used in Subsection 3.2 of Toufik
Mansour and Mark Shattuck, *"Avoidance of vincular patterns by Catalan words"*
(`arXiv:2405.12435v2`), proved under standard Lean axioms:

- **Descent-top subsequences** (`descentTops`, `descentTopsWithLast`,
  `post_descent_rel_iff_pairwise_descentTopsWithLast`).
- **Weakly increasing `+0/+1` step words** (`weakIncStepWords`, `card_weakIncStepWords`,
  `last_le_of_mem_weakIncStepWords`).
- **Rightmost descent-top decomposition and snoc partition** (`card_rightmostDescentTop_decomp`,
  `card_snoc_partition_sub`).

## Main declarations

- `Papers.arxiv_2405_12435.descentTops`, `descentTopsWithLast`, `weakIncStepWords`
- `Papers.arxiv_2405_12435.card_weakIncStepWords`, `card_rightmostDescentTop_decomp`
- `Papers.arxiv_2405_12435.post_descent_rel_iff_pairwise_descentTopsWithLast`
- `Papers.arxiv_2405_12435.card_snoc_partition_sub`

## Source correspondence

- `main.tex`, Subsection 3.2 (The cases `21-2` and `21-3`):
  combinatorial descent-top characterizations and last-letter recurrence decompositions for
  `\label{21-2lem1}` and `\label{21-3lem1}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_12435

open Finset

/-! ### Descent-top subsequence and weakly increasing `+0/+1` step words -/

/-- Sequence of descent tops `w[i]` (where `w[i + 1] < w[i]`) of `w : List ℕ`, left to right. -/
def descentTops : List ℕ → List ℕ
  | [] | [_] => []
  | x :: y :: rest => if y < x then x :: descentTops (y :: rest) else descentTops (y :: rest)

@[simp] theorem descentTops_nil : descentTops [] = [] := by unfold descentTops; rfl
@[simp] theorem descentTops_singleton (x : ℕ) : descentTops [x] = [] := by unfold descentTops; rfl

@[simp] theorem descentTops_cons_cons (x y : ℕ) (rest : List ℕ) :
    descentTops (x :: y :: rest) =
      if y < x then x :: descentTops (y :: rest) else descentTops (y :: rest) := by
  rw [descentTops]

/-- Subsequence of `w : List ℕ` formed by its descent tops followed by its final letter. -/
def descentTopsWithLast : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if y < x then x :: descentTopsWithLast (y :: rest) else descentTopsWithLast (y :: rest)

@[simp] theorem descentTopsWithLast_nil : descentTopsWithLast [] = [] := by
  unfold descentTopsWithLast; rfl
@[simp] theorem descentTopsWithLast_singleton (x : ℕ) : descentTopsWithLast [x] = [x] := by
  unfold descentTopsWithLast; rfl

@[simp] theorem descentTopsWithLast_cons_cons (x y : ℕ) (rest : List ℕ) :
    descentTopsWithLast (x :: y :: rest) =
    (if y < x then x :: descentTopsWithLast (y :: rest)
      else descentTopsWithLast (y :: rest)) := by
  rw [descentTopsWithLast]

/-- On any nonempty word `w`, `descentTopsWithLast w = descentTops w ++ [w.getLast hw]`. -/
theorem descentTopsWithLast_eq_append_getLast :
    ∀ {w : List ℕ} (hw : w ≠ []), descentTopsWithLast w = descentTops w ++ [w.getLast hw]
  | [], hw => (hw rfl).elim
  | [_], _ => by simp
  | _ :: y :: rest, _ => by
    have ih := descentTopsWithLast_eq_append_getLast (List.cons_ne_nil y rest)
    simp only [descentTopsWithLast_cons_cons, descentTops_cons_cons, ih]; split_ifs <;> simp

/-- Every entry of `descentTopsWithLast w` belongs to `w`. -/
theorem mem_of_mem_descentTopsWithLast :
    ∀ {w : List ℕ} {z : ℕ}, z ∈ descentTopsWithLast w → z ∈ w
  | [], _, hz => by simp at hz
  | [_], _, hz => by simpa using hz
  | x :: y :: rest, _, hz => by
    rw [descentTopsWithLast_cons_cons] at hz; split_ifs at hz
    · exact (List.mem_cons.mp hz).elim (· ▸ List.mem_cons_self)
        (fun h ↦ List.mem_cons_of_mem x (mem_of_mem_descentTopsWithLast h))
    · exact List.mem_cons_of_mem x (mem_of_mem_descentTopsWithLast hz)

/-- Every entry `u ∈ w` is bounded above by some entry of `descentTopsWithLast w`. -/
theorem exists_le_mem_descentTopsWithLast :
    ∀ {w : List ℕ} {u : ℕ}, u ∈ w → ∃ z ∈ descentTopsWithLast w, u ≤ z
  | [], _, hu => by simp at hu
  | [x], _, hu => ⟨x, by simp, (List.mem_singleton.mp hu).le⟩
  | x :: y :: rest, u, hu => by
    rw [descentTopsWithLast_cons_cons]
    rcases List.mem_cons.mp hu with rfl | hu'
    · split_ifs
      · exact ⟨u, List.mem_cons_self, le_refl u⟩
      · obtain ⟨z, hz, hyz⟩ :=
          exists_le_mem_descentTopsWithLast (w := y :: rest) List.mem_cons_self
        exact ⟨z, hz, by omega⟩
    · obtain ⟨z, hz, huz⟩ := exists_le_mem_descentTopsWithLast hu'
      split_ifs
      · exact ⟨z, List.mem_cons_of_mem x hz, huz⟩
      · exact ⟨z, hz, huz⟩

/-- Descent tops of a concatenation `u ++ v` of two nonempty words. -/
theorem descentTops_append :
    ∀ {u v : List ℕ} (hu : u ≠ []) (hv : v ≠ []),
      descentTops (u ++ v) =
        (if v.head hv < u.getLast hu then descentTops u ++ [u.getLast hu] else descentTops u) ++
          descentTops v
  | [], _, hu, _ => (hu rfl).elim
  | [b], v, _, hv => by
    rcases v with _ | ⟨c, vs⟩; · exact (hv rfl).elim
    simp only [List.singleton_append, descentTops_cons_cons, descentTops_singleton,
      List.getLast_singleton, List.head_cons, List.nil_append]; split_ifs <;> simp
  | x :: y :: us, v, _, hv => by
    have ih := descentTops_append (List.cons_ne_nil y us) hv
    change descentTops (x :: (y :: (us ++ v))) =
      (if v.head hv < (y :: us).getLast (List.cons_ne_nil y us) then
        descentTops (x :: y :: us) ++ [(y :: us).getLast (List.cons_ne_nil y us)]
      else descentTops (x :: y :: us)) ++ descentTops v
    rw [descentTops_cons_cons, descentTops_cons_cons]
    change (if y < x then x :: descentTops ((y :: us) ++ v)
      else descentTops ((y :: us) ++ v)) = _
    rw [ih]; split_ifs <;> simp

/-- Descent tops after appending a single letter `c` to a nonempty word `w`. -/
theorem descentTops_concat {w : List ℕ} (hw : w ≠ []) (c : ℕ) :
    descentTops (w ++ [c]) =
      if c < w.getLast hw then descentTops w ++ [w.getLast hw] else descentTops w := by
  rw [descentTops_append hw (List.cons_ne_nil c []), descentTops_singleton, List.append_nil,
    List.head_cons]

/-- A word has no descent tops iff it is weakly increasing (`Pairwise (· ≤ ·)`). -/
theorem descentTops_eq_nil_iff_pairwise_le :
    ∀ {w : List ℕ}, descentTops w = [] ↔ w.Pairwise (· ≤ ·)
  | [] | [_] => by simp
  | _ :: y :: rest => by
    rw [descentTops_cons_cons, List.pairwise_cons]; split_ifs
    · exact ⟨by simp, fun ⟨hall, _⟩ ↦ absurd (hall y List.mem_cons_self) (by omega)⟩
    · rw [descentTops_eq_nil_iff_pairwise_le]
      refine ⟨fun ih ↦ ⟨fun z hz ↦ (List.mem_cons.mp hz).elim (by omega) fun hz' ↦ ?_, ih⟩,
        And.right⟩
      have := (List.pairwise_cons.mp ih).1 z hz'; omega

/-- Prefix-heredity of `AvoidsVincular21`. -/
theorem avoidsVincular21_prefix {p₁ p₂ p₃ : ℕ} {u v : List ℕ}
    (hav : AvoidsVincular21 p₁ p₂ p₃ (u ++ v)) : AvoidsVincular21 p₁ p₂ p₃ u :=
  fun ⟨i, k, hik, hk, hiso⟩ ↦ hav ⟨i, k, hik, by rw [List.length_append]; omega, by
    rwa [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
      List.getElem_append_left hk]⟩

/-- General equivalence for any binary relation `R` (`>` or `≥`) transitive with `≤`:
every entry strictly right of a descent `w[i] > w[i + 1]` satisfies `R w[i] w[k]` iff
`descentTopsWithLast w` is `Pairwise R` (provided `y < x → R x y`). -/
theorem post_descent_rel_iff_pairwise_descentTopsWithLast (R : ℕ → ℕ → Prop)
    (hgt : ∀ {x y : ℕ}, y < x → R x y) (htrans : ∀ {x z u : ℕ}, R x z → u ≤ z → R x u) :
    ∀ {w : List ℕ},
      (∀ (i k : ℕ) (hik : i + 1 < k) (hk : k < w.length),
        w[i + 1]'(Nat.lt_trans hik hk) < w[i]'(Nat.lt_trans (Nat.lt_of_succ_lt hik) hk) →
          R (w[i]'(Nat.lt_trans (Nat.lt_of_succ_lt hik) hk)) (w[k]'hk)) ↔
        (descentTopsWithLast w).Pairwise R
  | [] => by simp
  | [_] => ⟨fun _ ↦ by simp, fun _ _ _ _ hk ↦ by simp at hk; omega⟩
  | x :: y :: rest => by
    rw [descentTopsWithLast_cons_cons]
    have ih := post_descent_rel_iff_pairwise_descentTopsWithLast R hgt htrans (w := y :: rest)
    split_ifs with hlt
    · rw [List.pairwise_cons, ← ih]
      refine ⟨fun hall ↦ ⟨fun z hz ↦ ?_, fun i k hik hk hd ↦ ?_⟩,
        fun ⟨hz_rel, hrest⟩ i k hik hk hd ↦ ?_⟩
      · rcases List.mem_cons.mp (mem_of_mem_descentTopsWithLast hz) with rfl | hmem
        · exact hgt hlt
        · obtain ⟨r, _, rfl⟩ := List.getElem_of_mem hmem
          simpa [show (x :: y :: rest)[r + 2]'(by simp; omega) = rest[r] by simp] using
            hall 0 (r + 2) (by omega) (by simp; omega) (by simpa using hlt)
      · have hs := hall (i + 1) (k + 1) (by omega) (by simp at hk ⊢; omega)
          (by simpa [List.getElem_cons_succ] using hd)
        simpa [List.getElem_cons_succ] using hs
      · cases i with
        | zero =>
          obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
          have hr : r < rest.length := by simp at hk; omega
          obtain ⟨z, hz, hrz⟩ :=
            exists_le_mem_descentTopsWithLast (List.mem_cons_of_mem y (List.getElem_mem hr))
          simpa using htrans (hz_rel z hz) hrz
        | succ j =>
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          simpa [List.getElem_cons_succ] using hrest j k' (by omega) (by simp at hk ⊢; omega)
            (by simpa [List.getElem_cons_succ] using hd)
    · rw [← ih]
      refine ⟨fun hall i k hik hk hd ↦ ?_, fun hrest i k hik hk hd ↦ ?_⟩
      · have hs := hall (i + 1) (k + 1) (by omega) (by simp at hk ⊢; omega)
          (by simpa [List.getElem_cons_succ] using hd)
        simpa [List.getElem_cons_succ] using hs
      · cases i with
        | zero => exact (hlt (by simpa using hd)).elim
        | succ j =>
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          simpa [List.getElem_cons_succ] using hrest j k' (by omega) (by simp at hk ⊢; omega)
            (by simpa [List.getElem_cons_succ] using hd)

/-- Constructive finite set of weakly increasing `+0/+1` step words of length `len` with first
letter `first` and final letter `last`. -/
def weakIncStepWords : ℕ → ℕ → ℕ → Finset (List ℕ)
  | 0, _, _ => ∅
  | 1, first, last => if 1 ≤ first ∧ first = last then {[first]} else ∅
  | r + 2, first, last =>
    if 1 ≤ first ∧ first ≤ last then
      ((weakIncStepWords (r + 1) first last).image (first :: ·)) ∪
        (if first < last then
          (weakIncStepWords (r + 1) (first + 1) last).image (first :: ·)
        else ∅)
    else ∅

@[simp] theorem weakIncStepWords_zero (first last : ℕ) : weakIncStepWords 0 first last = ∅ := by
  unfold weakIncStepWords; rfl

private lemma cons_weakInc_ok {r first last b : ℕ} {u : List ℕ}
    (hf1 : 1 ≤ first) (hfb : first ≤ b) (hbs : b ≤ first + 1)
    (hu : u.length = r + 1 ∧ IsStepWord u ∧ u.Pairwise (· ≤ ·) ∧
      u.head? = some b ∧ u.getLast? = some last) :
    (first :: u).length = r + 2 ∧ IsStepWord (first :: u) ∧ (first :: u).Pairwise (· ≤ ·) ∧
      (first :: u).head? = some first ∧ (first :: u).getLast? = some last := by
  obtain ⟨hul, hus, hup, huh, hulast⟩ := hu
  rcases u with _ | ⟨c, bs⟩; · simp at huh
  simp only [List.head?_cons, Option.some.injEq] at huh; subst huh
  refine ⟨by simp [hul], isStepWord_cons_cons.mpr ⟨hf1, hbs, hus⟩,
    List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hup⟩, by simp, by simpa using hulast⟩
  rcases List.mem_cons.mp hz with rfl | hz'
  · exact hfb
  · have := (List.pairwise_cons.mp hup).1 z hz'; omega

/-- Exact membership characterization for `weakIncStepWords`. -/
@[simp, grind =]
theorem mem_weakIncStepWords_iff {len first last : ℕ} {w : List ℕ} :
    w ∈ weakIncStepWords len first last ↔
      w.length = len ∧ IsStepWord w ∧ w.Pairwise (· ≤ ·) ∧
        w.head? = some first ∧ w.getLast? = some last := by
  induction len generalizing first last w with
  | zero =>
    refine ⟨by simp, fun ⟨hlen, _, _, hhead, _⟩ ↦ ?_⟩
    rw [List.length_eq_zero_iff.mp hlen] at hhead; simp at hhead
  | succ m ih =>
    cases m with
    | zero =>
      unfold weakIncStepWords; split_ifs with hcond
      · obtain ⟨hf1, rfl⟩ := hcond; rw [Finset.mem_singleton]
        exact ⟨by rintro rfl; simp [hf1],
          fun ⟨hlen, _, _, hhead, _⟩ ↦ by rcases w with _ | ⟨a, _ | _⟩ <;> simp_all⟩
      · refine ⟨by simp, fun ⟨hlen, hstep, _, hhead, hlast⟩ ↦ ?_⟩
        rcases w with _ | ⟨a, _ | _⟩ <;> simp at hlen
        simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hhead hlast
        subst a; subst last; exact (hcond ⟨isStepWord_singleton.mp hstep, rfl⟩).elim
    | succ r =>
      unfold weakIncStepWords; split_ifs with hcond hlt
      · simp only [Finset.mem_union, Finset.mem_image, ih]
        refine ⟨by rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
            <;> [exact cons_weakInc_ok hcond.1 (le_refl _) (by omega) hu;
                 exact cons_weakInc_ok hcond.1 (by omega) (le_refl _) hu], ?_⟩
        rintro ⟨hl, hs, hp, hh, hgl⟩
        rcases w with _ | ⟨a, _ | ⟨b, bs⟩⟩ <;> try (simp at hl; done)
        have hl' : bs.length = r := by simp only [List.length_cons] at hl; omega
        simp only [List.head?_cons, Option.some.injEq] at hh; subst a
        obtain ⟨_, hab_s, hus⟩ := isStepWord_cons_cons.mp hs
        obtain ⟨hall, hup⟩ := List.pairwise_cons.mp hp
        have hab_le := hall b List.mem_cons_self
        rcases (show b = first ∨ b = first + 1 by omega) with hb | hb <;> subst b
        · exact Or.inl ⟨first :: bs, ⟨by simp [hl'], hus, hup, by simp, by simpa using hgl⟩, rfl⟩
        · exact Or.inr
            ⟨(first + 1) :: bs, ⟨by simp [hl'], hus, hup, by simp, by simpa using hgl⟩, rfl⟩
      · obtain ⟨hf1, hfl⟩ := hcond; have hfl_eq : last = first := by omega
        subst last; simp only [Finset.union_empty, Finset.mem_image, ih]
        refine ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ cons_weakInc_ok hf1 (le_refl _) (by omega) hu, ?_⟩
        rintro ⟨hl, hs, hp, hh, hgl⟩
        rcases w with _ | ⟨a, _ | ⟨b, bs⟩⟩ <;> try (simp at hl; done)
        have hl' : bs.length = r := by simp only [List.length_cons] at hl; omega
        simp only [List.head?_cons, Option.some.injEq] at hh; subst a
        obtain ⟨_, _, hus⟩ := isStepWord_cons_cons.mp hs
        obtain ⟨hall, hup⟩ := List.pairwise_cons.mp hp
        have hab_le := hall b List.mem_cons_self
        have hulast : (b :: bs).getLast? = some first := by simpa using hgl
        have hmem : first ∈ b :: bs :=
          Option.some.inj ((List.getLast?_eq_some_getLast (List.cons_ne_nil b bs)).symm.trans
            hulast) ▸ List.getLast_mem _
        have hbf : b ≤ first :=
          (List.mem_cons.mp hmem).elim (fun e ↦ e.symm.le) ((List.pairwise_cons.mp hup).1 _)
        have hb_eq : b = first := by omega
        subst b; exact ⟨first :: bs, ⟨by simp [hl'], hus, hup, by simp, hulast⟩, rfl⟩
      · refine ⟨by simp, fun ⟨hl, hs, hp, hh, hgl⟩ ↦ ?_⟩
        rcases w with _ | ⟨a, bs⟩; · simp at hl
        simp only [List.head?_cons, Option.some.injEq] at hh; subst a
        have hmem : last ∈ first :: bs :=
          Option.some.inj ((List.getLast?_eq_some_getLast (List.cons_ne_nil first bs)).symm.trans
            hgl) ▸ List.getLast_mem _
        exact (hcond ⟨hs.1 first List.mem_cons_self,
          (List.mem_cons.mp hmem).elim (fun e ↦ e.symm.le) ((List.pairwise_cons.mp hp).1 _)⟩).elim

/-- Number of weakly increasing `+0/+1` step words of length `len ≥ 1` from `first` (`≥ 1`) to
`last` (`≥ first`). -/
theorem card_weakIncStepWords {len first last : ℕ} (hlen : 1 ≤ len) (hf : 1 ≤ first)
    (hfl : first ≤ last) :
    (weakIncStepWords len first last).card = Nat.choose (len - 1) (last - first) := by
  obtain ⟨r, rfl⟩ : ∃ r, len = r + 1 := ⟨len - 1, by omega⟩
  clear hlen
  induction r generalizing first last with
  | zero =>
    unfold weakIncStepWords
    rcases eq_or_lt_of_le hfl with rfl | hlt
    · simp [hf]
    · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
      simp [Nat.choose_eq_zero_of_lt (by omega : 0 < last - first)]
  | succ r ih =>
    unfold weakIncStepWords
    rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hf, hfl⟩).elim]
    rcases eq_or_lt_of_le hfl with rfl | hlt
    · simp only [lt_irrefl, ↓reduceIte, Finset.union_empty, Nat.sub_self, Nat.choose_zero_right]
      rw [Finset.card_image_of_injective _ List.cons_injective, ih hf (le_refl _)]; simp
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
      have hdisj : Disjoint ((weakIncStepWords (r + 1) first last).image (first :: ·))
          ((weakIncStepWords (r + 1) (first + 1) last).image (first :: ·)) :=
        Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
          rw [Finset.mem_image] at hw1 hw2
          obtain ⟨u₁, hu₁, rfl⟩ := hw1; obtain ⟨u₂, hu₂, heq⟩ := hw2
          obtain rfl := (List.cons.inj heq).2
          have h1 := (mem_weakIncStepWords_iff.mp hu₁).2.2.2.1
          have h2 := (mem_weakIncStepWords_iff.mp hu₂).2.2.2.1
          rw [h1] at h2; simp at h2
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ List.cons_injective,
        Finset.card_image_of_injective _ List.cons_injective,
        ih hf hfl, ih (by omega) (by omega)]
      obtain ⟨k, hk⟩ : ∃ k, last - first = k + 1 := ⟨last - first - 1, by omega⟩
      simp only [Nat.add_sub_cancel, hk, show last - (first + 1) = k by omega]
      rw [add_comm, Nat.choose_succ_succ]

/-- Every word `w ∈ weakIncStepWords len first last` satisfies `last ≤ first + (len - 1)`. -/
theorem last_le_of_mem_weakIncStepWords {len first last : ℕ} {w : List ℕ}
    (hw : w ∈ weakIncStepWords len first last) : 1 ≤ len ∧ 1 ≤ first ∧ first ≤ last ∧
      last ≤ first + (len - 1) := by
  rcases eq_zero_or_pos len with rfl | hlen
  · simp at hw
  · have hmem := mem_weakIncStepWords_iff.mp hw
    rcases w with _ | ⟨a, bs⟩
    · simp at hmem
    · have hf_eq : a = first := by simpa using hmem.2.2.2.1
      subst hf_eq
      have hf1 : 1 ≤ a := hmem.2.1.1 a List.mem_cons_self
      have hmem_last : last ∈ a :: bs := by
        have heq := Option.some.inj
          ((List.getLast?_eq_some_getLast (List.cons_ne_nil a bs)).symm.trans hmem.2.2.2.2)
        exact heq ▸ List.getLast_mem _
      have hfl : a ≤ last := (List.mem_cons.mp hmem_last).elim (fun e ↦ e.symm.le)
        ((List.pairwise_cons.mp hmem.2.2.1).1 _)
      have hcard_pos : 0 < (weakIncStepWords len a last).card :=
        Finset.card_pos.mpr ⟨a :: bs, hw⟩
      rw [card_weakIncStepWords hlen hf1 hfl] at hcard_pos
      have hle : last - a ≤ len - 1 := by
        by_contra hgt; push Not at hgt
        rw [Nat.choose_eq_zero_of_lt hgt] at hcard_pos; omega
      exact ⟨hlen, hf1, hfl, by omega⟩

/-- Rightmost-descent decomposition for any prefix-hereditary Catalan word family:
words `w` of length `L ≥ 1` ending in `c` whose rightmost descent top equals `d` (`d ≤ c + 1`)
biject with pairs `(α, β)` where `α` has length `L + 1 - m`, ends in `d`, and `β` is a weakly
increasing step word of length `m - 1` starting in `b ∈ {1, …, d - 1}` and ending in `c`. -/
theorem card_rightmostDescentTop_decomp {P : List ℕ → Prop} [DecidablePred P]
    {L c d : ℕ} (hL : 1 ≤ L) (hdc : d ≤ c + 1)
    (hpref : ∀ {u v : List ℕ}, IsCatalanWord (u ++ v) → P (u ++ v) → P u)
    (hext : ∀ {α β : List ℕ},
      (hα_ne : α ≠ []) → IsCatalanWord α → P α → α.getLast hα_ne = d →
      IsCatalanWord (α ++ β) →
      descentTopsWithLast (α ++ β) = descentTopsWithLast α ++ [c] → P (α ++ β)) :
    let cell := fun k x ↦ ((catalanWords k).filter P).filter fun w ↦ w.getLast? = some x
    ((cell L c).filter fun w ↦ ∃ hne : descentTops w ≠ [], (descentTops w).getLast hne = d).card =
      ∑ b ∈ Finset.Icc 1 (d - 1),
        ∑ m ∈ Finset.Icc (c + 2 - b) (L + 1 - d),
          Nat.choose (m - 2) (c - b) * (cell (L + 1 - m) d).card := by
  intro cell
  let idxSet : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.Icc 1 (d - 1)).sigma fun b ↦ Finset.Icc (c + 2 - b) (L + 1 - d)
  let pieces : (Σ _ : ℕ, ℕ) → Finset (List ℕ) := fun bm ↦
    ((cell (L + 1 - bm.2) d) ×ˢ (weakIncStepWords (bm.2 - 1) bm.1 c)).image fun p ↦ p.1 ++ p.2
  have hsplit_desc : ∀ {w : List ℕ},
      descentTops w ≠ [] → ∃ (k : ℕ) (_ : 1 ≤ k) (hk : k < w.length),
        w[k]'hk < w[k - 1]'(by omega) ∧ (w.drop k).Pairwise (· ≤ ·) := by
    intro w hne; induction w with
    | nil => simp at hne
    | cons _ rest ih =>
      rcases rest with _ | ⟨y, ys⟩; · simp at hne
      by_cases hrest : descentTops (y :: ys) = []
      · rw [descentTops_cons_cons, hrest] at hne; split_ifs at hne with hlt
        · exact ⟨1, le_refl 1, by simp, by simpa using hlt,
            by simpa using descentTops_eq_nil_iff_pairwise_le.mp hrest⟩
        · simp at hne
      · obtain ⟨k, hk1, hklen, hklt, hkpair⟩ := ih hrest
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact ⟨k' + 2, by omega, by simp at hklen ⊢; omega,
          by simpa [List.getElem_cons_succ] using hklt, by simpa using hkpair⟩
  have hpart : ((cell L c).filter fun w ↦
      ∃ hne : descentTops w ≠ [], (descentTops w).getLast hne = d) =
        idxSet.biUnion pieces := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_biUnion, idxSet, Finset.mem_sigma, Finset.mem_Icc,
      Sigma.exists]
    constructor
    · rintro ⟨hw_cell, hne_dt, hdt_last⟩
      dsimp only [cell] at hw_cell; simp only [Finset.mem_filter, mem_catalanWords_iff] at hw_cell
      obtain ⟨⟨⟨hw_len, hw_cat⟩, hwP⟩, hw_last⟩ := hw_cell
      obtain ⟨k, hk1, hklen, hk_desc, hk_pair⟩ := hsplit_desc hne_dt
      set α := w.take k; set β := w.drop k
      have hw_eq : α ++ β = w := List.take_append_drop k w
      have hα_len : α.length = k := List.length_take_of_le (by omega)
      have hβ_len : β.length = L - k := by simp [β, hw_len]
      have hα_ne : α ≠ [] := by intro h; simp [h] at hα_len; omega
      have hβ_ne : β ≠ [] := by intro h; simp [h] at hβ_len; omega
      have hα_last_val : α.getLast hα_ne = w[k - 1]'(by omega) := by
        rw [List.getLast_eq_getElem hα_ne]; simp [α, hα_len]
      have hβ_head_val : β.head hβ_ne = w[k]'(by omega) := by
        rw [List.head_eq_getElem hβ_ne]; simp [β]
      have hdt_eq : descentTops w = descentTops α ++ [α.getLast hα_ne] := by
        have hd := descentTops_append hα_ne hβ_ne
        rw [hw_eq, descentTops_eq_nil_iff_pairwise_le.mpr hk_pair, List.append_nil,
          ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim] at hd
        exact hd
      have hd_eq : α.getLast hα_ne = d := by
        have hgl : (descentTops w).getLast hne_dt = α.getLast hα_ne := by simp [hdt_eq]
        omega
      set b := β.head hβ_ne; set m := L + 1 - k
      have hb1 : 1 ≤ b := hw_cat.1.1 b (hw_eq ▸ List.mem_append_right α (List.head_mem hβ_ne))
      have hα_cat : IsCatalanWord α := by
        rw [isCatalanWord_def, isStepWord_def]
        refine ⟨⟨fun x hx ↦ hw_cat.1.1 x (List.mem_of_mem_take hx), fun i hi ↦ ?_⟩, fun _ ↦ ?_⟩
        · simpa [α, List.getElem_take] using hw_cat.1.2 i (by omega)
        · have hw_ne : w ≠ [] := by intro h; simp [h] at hw_len; omega
          have h0 := hw_cat.2 hw_ne; rw [List.head_eq_getElem] at h0 ⊢; simpa [α] using h0
      have hβ_step : IsStepWord β := by
        rw [isStepWord_def]
        refine ⟨fun x hx ↦ hw_cat.1.1 x (hw_eq ▸ List.mem_append_right α hx), fun i hi ↦ ?_⟩
        simpa [β, List.getElem_drop, Nat.add_assoc] using hw_cat.1.2 (k + i) (by omega)
      have hβ_last : β.getLast? = some c := by
        rwa [← hw_eq, List.getLast?_append_of_ne_nil α hβ_ne] at hw_last
      have hβ_mem : β ∈ weakIncStepWords (m - 1) b c :=
        mem_weakIncStepWords_iff.mpr
          ⟨by omega, hβ_step, hk_pair, List.head?_eq_some_head hβ_ne, hβ_last⟩
      have hβ_bounds := last_le_of_mem_weakIncStepWords hβ_mem
      have hd_le_k : d ≤ k := by
        have hm := mem_Icc_of_isCatalanWord hα_cat (hd_eq ▸ List.getLast_mem hα_ne); omega
      have hα_cell : α ∈ cell (L + 1 - m) d := by
        dsimp only [cell]; simp only [Finset.mem_filter, mem_catalanWords_iff]
        exact ⟨⟨⟨by omega, hα_cat⟩, hpref (hw_eq.symm ▸ hw_cat) (hw_eq.symm ▸ hwP)⟩,
          by rw [List.getLast?_eq_some_getLast hα_ne, hd_eq]⟩
      refine ⟨b, m, ⟨⟨hb1, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
      simp only [pieces, Finset.mem_image, Finset.mem_product, Prod.exists]
      exact ⟨α, β, ⟨hα_cell, hβ_mem⟩, hw_eq⟩
    · rintro ⟨b, m, ⟨⟨hb1, hbd⟩, ⟨hm_lo, hm_hi⟩⟩, hw_p⟩
      simp only [pieces, Finset.mem_image, Finset.mem_product, Prod.exists] at hw_p
      obtain ⟨α, β, ⟨hα_cell, hβ_mem⟩, rfl⟩ := hw_p
      dsimp only [cell] at hα_cell ⊢
      simp only [Finset.mem_filter, mem_catalanWords_iff] at hα_cell ⊢
      obtain ⟨⟨⟨hα_len, hα_cat⟩, hαP⟩, hα_last⟩ := hα_cell
      obtain ⟨hβ_len, hβ_step, hβ_pair, hβ_head, hβ_last⟩ := mem_weakIncStepWords_iff.mp hβ_mem
      have hb_lt_d : b < d := by omega
      have hα_ne : α ≠ [] := by intro h; simp [h] at hα_last
      have hβ_ne : β ≠ [] := by intro h; simp [h] at hβ_head
      have hα_last_val : α.getLast hα_ne = d :=
        Option.some.inj ((List.getLast?_eq_some_getLast hα_ne).symm.trans hα_last)
      have hβ_head_val : β.head hβ_ne = b :=
        Option.some.inj ((List.head?_eq_some_head hβ_ne).symm.trans hβ_head)
      have hβ_last_val : β.getLast hβ_ne = c :=
        Option.some.inj ((List.getLast?_eq_some_getLast hβ_ne).symm.trans hβ_last)
      have hw_cat : IsCatalanWord (α ++ β) := by
        rw [isCatalanWord_def, isStepWord_def]
        refine ⟨⟨fun x hx ↦ (List.mem_append.mp hx).elim (hα_cat.1.1 x) (hβ_step.1 x),
          fun i hi ↦ ?_⟩, fun _ ↦ ?_⟩
        · rw [List.length_append] at hi
          rcases lt_or_ge (i + 1) α.length with hi1 | hi1
          · rw [List.getElem_append_left hi1, List.getElem_append_left (by omega)]
            exact hα_cat.1.2 i hi1
          · rcases eq_or_lt_of_le hi1 with hieq | hilt
            · have hi_lt : i < α.length := by omega
              have h0 : (α ++ β)[i + 1] = β[0]'(by omega) := by
                rw [List.getElem_append_right (by omega)]; simp [hieq]
              have h1 : (α ++ β)[i] = α.getLast hα_ne := by
                rw [List.getElem_append_left hi_lt, List.getLast_eq_getElem hα_ne]; congr 1; omega
              rw [h0, h1, hα_last_val, ← List.head_eq_getElem hβ_ne, hβ_head_val]; omega
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              simpa [show i + 1 - α.length = i - α.length + 1 by omega] using
                hβ_step.2 (i - α.length) (by omega)
        · rw [List.head_append_of_ne_nil hα_ne]; exact hα_cat.2 hα_ne
      have hdt_eq : descentTops (α ++ β) = descentTops α ++ [d] := by
        rw [descentTops_append hα_ne hβ_ne, descentTops_eq_nil_iff_pairwise_le.mpr hβ_pair,
          List.append_nil, hα_last_val, hβ_head_val,
          ite_eq_left_iff.mpr fun h ↦ (h hb_lt_d).elim]
      have hw_ne : α ++ β ≠ [] := List.append_ne_nil_of_left_ne_nil hα_ne β
      have hgl_ab : (α ++ β).getLast hw_ne = c := Option.some.inj
        ((List.getLast?_eq_some_getLast hw_ne).symm.trans
          (by rw [List.getLast?_append_of_ne_nil α hβ_ne, hβ_last]))
      have hdtl_eq : descentTopsWithLast (α ++ β) = descentTopsWithLast α ++ [c] := by
        rw [descentTopsWithLast_eq_append_getLast hw_ne, hdt_eq, hgl_ab,
          ← hα_last_val, ← descentTopsWithLast_eq_append_getLast hα_ne]
      exact ⟨⟨⟨⟨by rw [List.length_append, hα_len, hβ_len]; omega, hw_cat⟩,
        hext hα_ne hα_cat hαP hα_last_val hw_cat hdtl_eq⟩,
        by rw [List.getLast?_append_of_ne_nil α hβ_ne, hβ_last]⟩,
        ⟨by simp [hdt_eq], by simp [hdt_eq]⟩⟩
  have hunique_len : ∀ {α₁ β₁ α₂ β₂ : List ℕ} {b₁ m₁ b₂ m₂ : ℕ},
      α₁ ∈ cell (L + 1 - m₁) d → β₁ ∈ weakIncStepWords (m₁ - 1) b₁ c →
      α₂ ∈ cell (L + 1 - m₂) d → β₂ ∈ weakIncStepWords (m₂ - 1) b₂ c → b₂ < d →
      α₁ ++ β₁ = α₂ ++ β₂ → α₂.length ≤ α₁.length := by
    intro α₁ β₁ α₂ β₂ b₁ m₁ b₂ m₂ _ hβ₁ hα₂ hβ₂ hb₂ heq
    by_contra hlt_neg; push Not at hlt_neg
    obtain ⟨_, hα₂_last⟩ := Finset.mem_filter.mp hα₂
    obtain ⟨_, _, hβ₁_p, _, _⟩ := mem_weakIncStepWords_iff.mp hβ₁
    obtain ⟨_, _, _, hβ₂_h, _⟩ := mem_weakIncStepWords_iff.mp hβ₂
    have hα₂_ne : α₂ ≠ [] := by intro h; simp [h] at hα₂_last
    have hβ₂_ne : β₂ ≠ [] := by intro h; simp [h] at hβ₂_h
    have hα₂_pos := List.length_pos_iff.mpr hα₂_ne
    have hβ₂_pos := List.length_pos_iff.mpr hβ₂_ne
    have htot : α₁.length + β₁.length = α₂.length + β₂.length := by
      simpa using congr_arg List.length heq
    have hi1 : α₂.length - 1 - α₁.length < β₁.length := by omega
    have hi2 : α₂.length - α₁.length < β₁.length := by omega
    have hv1 : β₁[α₂.length - 1 - α₁.length] = d := by
      have h12 : (α₁ ++ β₁)[α₂.length - 1]'(by rw [List.length_append]; omega) =
          (α₂ ++ β₂)[α₂.length - 1]'(by rw [List.length_append]; omega) := by simp [heq]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega),
        ← List.getLast_eq_getElem hα₂_ne] at h12
      exact h12.trans (Option.some.inj ((List.getLast?_eq_some_getLast hα₂_ne).symm.trans hα₂_last))
    have hv2 : β₁[α₂.length - α₁.length] = b₂ := by
      have h12 : (α₁ ++ β₁)[α₂.length]'(by rw [List.length_append]; omega) =
          (α₂ ++ β₂)[α₂.length]'(by rw [List.length_append]; omega) := by simp [heq]
      rw [List.getElem_append_right (by omega), List.getElem_append_right (le_refl _)] at h12
      have h0 : β₂[α₂.length - α₂.length]'(by omega) = β₂.head hβ₂_ne := by
        rw [List.head_eq_getElem]; congr 1; omega
      exact h12.trans (h0.trans
        (Option.some.inj ((List.head?_eq_some_head hβ₂_ne).symm.trans hβ₂_h)))
    have := List.pairwise_iff_getElem.mp hβ₁_p _ _ hi1 hi2 (by omega); omega
  have hdisj : (idxSet : Set (Σ _ : ℕ, ℕ)).PairwiseDisjoint pieces := by
    rintro ⟨b₁, m₁⟩ hm1_mem ⟨b₂, m₂⟩ hm2_mem hne
    simp only [Finset.mem_coe, idxSet, Finset.mem_sigma, Finset.mem_Icc] at hm1_mem hm2_mem
    refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ hne ?_
    simp only [pieces, Finset.mem_image, Finset.mem_product, Prod.exists] at hw1 hw2
    obtain ⟨α₁, β₁, ⟨hα₁, hβ₁⟩, rfl⟩ := hw1; obtain ⟨α₂, β₂, ⟨hα₂, hβ₂⟩, heq⟩ := hw2
    obtain ⟨hα_eq, hβ_eq⟩ := List.append_inj heq.symm
      (le_antisymm (hunique_len hα₂ hβ₂ hα₁ hβ₁ (by omega) heq)
        (hunique_len hα₁ hβ₁ hα₂ hβ₂ (by omega) heq.symm))
    subst hα_eq; subst hβ_eq
    have hb_eq : b₁ = b₂ := Option.some.inj
      ((mem_weakIncStepWords_iff.mp hβ₁).2.2.2.1.symm.trans
        (mem_weakIncStepWords_iff.mp hβ₂).2.2.2.1)
    have h1 := (mem_weakIncStepWords_iff.mp hβ₁).1; have h2 := (mem_weakIncStepWords_iff.mp hβ₂).1
    have hm_eq : m₁ = m₂ := by omega
    subst hb_eq; subst hm_eq; rfl
  rw [hpart, Finset.card_biUnion hdisj, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hb hm
  have hinj : Set.InjOn (fun p : List ℕ × List ℕ ↦ p.1 ++ p.2)
      (((cell (L + 1 - m) d) ×ˢ (weakIncStepWords (m - 1) b c) : Finset _) : Set _) := by
    rintro ⟨α₁, β₁⟩ h1 ⟨α₂, β₂⟩ h2 heq
    simp only [cell, Finset.mem_coe, Finset.mem_product, Finset.mem_filter,
      mem_catalanWords_iff] at h1 h2
    obtain ⟨hα_eq, hβ_eq⟩ := List.append_inj heq (h1.1.1.1.1.trans h2.1.1.1.1.symm)
    exact Prod.ext hα_eq hβ_eq
  dsimp only [pieces]
  rw [Finset.card_image_of_injOn hinj, Finset.card_product,
    card_weakIncStepWords (by omega) hb.1 (by omega), show m - 1 - 1 = m - 2 by omega, mul_comm]

/-- Reusable last-letter appending partition: if appending `a` (`2 ≤ a ≤ n`) to `ρ ∈ cell (n - 1) b`
(`a - 1 ≤ b ≤ n - 1`) preserves `P` unconditionally for `b ≥ a` and iff `ρ ∉ S` for `b = a - 1`,
then `(cell n a).card + S.card = ∑_{j=a-1}^{n-1} (cell (n - 1) j).card`. -/
theorem card_snoc_partition_sub {P : List ℕ → Prop} [DecidablePred P]
    {n a : ℕ} (hn : 2 ≤ n) (ha2 : 2 ≤ a) (han : a ≤ n)
    (hpref : ∀ {u v : List ℕ}, P (u ++ v) → P u)
    (S : Finset (List ℕ))
    (hS_sub : S ⊆ ((catalanWords (n - 1)).filter P).filter fun w ↦ w.getLast? = some (a - 1))
    (hsnoc : ∀ {ρ : List ℕ} {b : ℕ},
      ρ ∈ ((catalanWords (n - 1)).filter P).filter (fun w ↦ w.getLast? = some b) →
      a - 1 ≤ b → b ≤ n - 1 → (P (ρ ++ [a]) ↔ (b = a - 1 → ρ ∉ S))) :
    let cell := fun k x ↦ ((catalanWords k).filter P).filter fun w ↦ w.getLast? = some x
    S.card ≤ (cell (n - 1) (a - 1)).card ∧
      (cell n a).card + S.card = ∑ j ∈ Finset.Icc (a - 1) (n - 1), (cell (n - 1) j).card := by
  intro cell; refine ⟨Finset.card_le_card hS_sub, ?_⟩
  let validPrev : Finset (List ℕ) :=
    ((Finset.Icc a (n - 1)).biUnion fun b ↦ cell (n - 1) b) ∪ (cell (n - 1) (a - 1) \ S)
  have hbij : (cell n a).card = validPrev.card := by
    refine (Finset.card_bij (fun ρ _ ↦ ρ ++ [a]) ?_ (fun _ _ _ _ h ↦ List.append_inj_left' h rfl)
      ?_).symm
    · intro ρ hρ
      simp only [validPrev, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_sdiff] at hρ
      obtain ⟨b, hb_lo, hb_hi, hρb, hP⟩ :
          ∃ b, a - 1 ≤ b ∧ b ≤ n - 1 ∧ ρ ∈ cell (n - 1) b ∧ P (ρ ++ [a]) := by
        rcases hρ with ⟨b, ⟨hba, hbn⟩, hρb⟩ | ⟨hρa1, hnotS⟩
        · exact ⟨b, by omega, hbn, hρb, (hsnoc hρb (by omega) hbn).mpr fun h ↦ by omega⟩
        · exact ⟨a - 1, le_refl _, by omega, hρa1,
            (hsnoc hρa1 (le_refl _) (by omega)).mpr fun _ ↦ hnotS⟩
      simp only [cell, Finset.mem_filter, mem_catalanWords_iff] at hρb ⊢
      have hρ_ne : ρ ≠ [] := by intro h; simp [h] at hρb
      have hb_eq : ρ.getLast hρ_ne = b :=
        Option.some.inj ((List.getLast?_eq_some_getLast hρ_ne).symm.trans hρb.2)
      exact ⟨⟨⟨by simp [hρb.1.1.1]; omega,
        (isCatalanWord_concat_iff hρ_ne a).mpr ⟨hρb.1.1.2, by omega, by omega⟩⟩, hP⟩, by simp⟩
    · intro w hw; simp only [cell, Finset.mem_filter, mem_catalanWords_iff] at hw
      obtain ⟨⟨⟨hlen, hcat⟩, hwP⟩, hlast⟩ := hw
      have hw_ne : w ≠ [] := by intro h; simp [h] at hlen; omega
      have ha_eq : w.getLast hw_ne = a :=
        Option.some.inj (List.getLast?_eq_some_getLast hw_ne ▸ hlast)
      set ρ := w.dropLast
      have hsplit : ρ ++ [a] = w := ha_eq ▸ List.dropLast_append_getLast hw_ne
      have hρ_len : ρ.length = n - 1 := by simp [ρ, hlen]
      have hρ_ne : ρ ≠ [] := by intro h; simp [h] at hρ_len; omega
      rw [← hsplit] at hcat hwP
      obtain ⟨hρ_cat, _, _⟩ := (isCatalanWord_concat_iff hρ_ne a).mp hcat
      let b := ρ.getLast hρ_ne
      have hb_hi : b ≤ n - 1 :=
        hρ_len ▸ (mem_Icc_of_isCatalanWord hρ_cat (List.getLast_mem hρ_ne)).2
      have hρ_cell : ρ ∈ cell (n - 1) b := by
        simp only [cell, Finset.mem_filter, mem_catalanWords_iff]
        exact ⟨⟨⟨hρ_len, hρ_cat⟩, hpref hwP⟩, List.getLast?_eq_some_getLast hρ_ne⟩
      have hnotS := (hsnoc hρ_cell (by omega) hb_hi).mp hwP
      refine ⟨ρ, ?_, hsplit⟩
      simp only [validPrev, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_sdiff]
      rcases eq_or_lt_of_le (show a - 1 ≤ b by omega) with hbeq | hblt
      · exact Or.inr ⟨hbeq ▸ hρ_cell, hnotS hbeq.symm⟩
      · exact Or.inl ⟨b, ⟨by omega, hb_hi⟩, hρ_cell⟩
  have hdisj_b : (Finset.Icc a (n - 1) : Set ℕ).PairwiseDisjoint (cell (n - 1)) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne (Option.some.inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  have hdisj_u : Disjoint ((Finset.Icc a (n - 1)).biUnion fun b ↦ cell (n - 1) b)
      (cell (n - 1) (a - 1) \ S) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_sdiff] at h1 h2
    obtain ⟨b, ⟨_, _⟩, hρb⟩ := h1
    have := Option.some.inj
      ((Finset.mem_filter.mp hρb).2.symm.trans (Finset.mem_filter.mp h2.1).2)
    omega
  have hcard_vp : validPrev.card = (∑ j ∈ Finset.Icc a (n - 1), (cell (n - 1) j).card) +
      ((cell (n - 1) (a - 1)).card - S.card) := by
    simp only [validPrev]
    rw [Finset.card_union_of_disjoint hdisj_u, Finset.card_biUnion hdisj_b,
      Finset.card_sdiff_of_subset hS_sub]
  have hS_le : S.card ≤ (cell (n - 1) (a - 1)).card := Finset.card_le_card hS_sub
  have hins : Finset.Icc (a - 1) (n - 1) = insert (a - 1) (Finset.Icc a (n - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hbij, hcard_vp, hins, Finset.sum_insert (by simp; omega)]; omega


end Papers.arxiv_2405_12435
