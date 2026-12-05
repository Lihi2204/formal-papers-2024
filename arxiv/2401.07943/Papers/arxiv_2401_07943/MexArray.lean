module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Hennessey,
   "Tree and Tripod Nim", arXiv:2401.07943 (v1),
   https://arxiv.org/abs/2401.07943v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2401_07943/README.md. -/

public import Mathlib.Data.Finset.Max

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat

/-!
# Tripod Nim Mex Array

This module formalizes the minimal excluded natural number (`natMex`) and the recursive
two-dimensional minimal-excluded-value array `tripodMexArray` ($C_c(a, b)$) for Tripod Nim with
center $c$, together with its algebraic symmetries, power-of-two divisibility blocks, center
diagonal values, explicit arithmetico-periodic closed forms for rows $0$ through $7$ of centers
$2$ and $5$, and equality of the $[0, 8)$ shadows of centers $2$ and $5$ on $[8, \infty)^2$.

## Main declarations

- `natMex`: computable minimal excluded natural number of a `Finset ℕ`, with characterization
  lemmas `natMex_notMem`, `mem_of_lt_natMex`, `natMex_le_of_notMem`, `natMex_eq_iff`, and
  `natMex_le_card`.
- `tripodMexArray`: computable 2D Tripod Nim mex array $C_c(a, b)$, with boundary evaluations,
  interior `natMex` unfolding `tripodMexArray_pos_pos`, symmetry `tripodMexArray_comm`, 3-cycle
  locator property `tripodMexArray_eq_iff_cycle`, row/column involutions and bijections, and
  diagonal zero characterization `tripodMexArray_diag_eq_zero_iff`.
- `tripodMexArray_eq_xor_of_dvd_succ` and `tripodMexArray_center_diag`: bitwise XOR behavior on
  sub-center blocks where $2^j \mid c + 1$ and exact evaluation of the center diagonal $C_c(c, c)$.
- `tripodMexArray_two_lt_eight_iff_five`: periodic closed forms for rows $0..7$ of centers $2$
  and $5$, radius-$4$ diagonal bands, and agreement of $C_2(a, b) < 8$ with $C_5(a, b) < 8$ for
  all $a, b \ge 8$.

## Source correspondence

- Section 6 (`main.tex`, lines 691–798, `arXiv:2401.07943v1`): definition of $C_c(a, b)$,
  row/column extension to $0$, symmetry $C_c(a, b) = C_c(b, a)$, 3-cycle locator property
  $C_c(a, b) = d \iff C_c(b, d) = a$, row/column involutions and bijections, diagonal zeros, and
  recursive row-by-row `mex` generation.
- Section 7.1 (`main.tex`, lines 811–871): sub-center bitwise XOR evaluation and characterization
  of the all-equal position $C_c(c, c)$ for centers $c = 2^k - 1$ versus non-trivial centers.
- Section 7.2 (`main.tex`, lines 885–901): periodicity of rows $0..7$ for centers $2$ and $5$ and
  identical shadows $C_2(a, b) < 8 \iff C_5(a, b) < 8$ on $[8, \infty)^2$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_07943

/-! ### Finite Natural-Number `mex` -/

/-- Every finite set `s : Finset ℕ` misses at least one element of `{0, ..., s.card}`. -/
theorem filter_range_notMem_nonempty (s : Finset ℕ) :
    ((Finset.range (s.card + 1)).filter (· ∉ s)).Nonempty := by
  by_contra! h
  have hsub : Finset.range (s.card + 1) ⊆ s := fun x hx ↦ by
    by_contra hx'
    exact Finset.notMem_empty x (h ▸ Finset.mem_filter.mpr ⟨hx, hx'⟩)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  omega

/-- Minimal excluded natural number (`mex`) of a finite set `s : Finset ℕ`, defined computably
as the least element of `{0, ..., s.card}` not belonging to `s`. -/
def natMex (s : Finset ℕ) : ℕ :=
  ((Finset.range (s.card + 1)).filter (· ∉ s)).min' (filter_range_notMem_nonempty s)

theorem natMex_def (s : Finset ℕ) :
    natMex s = ((Finset.range (s.card + 1)).filter (· ∉ s)).min'
      (filter_range_notMem_nonempty s) :=
  rfl

@[simp]
theorem natMex_empty : natMex ∅ = 0 := by
  simp [natMex]

/-- The minimal excluded value `natMex s` does not belong to `s`. -/
theorem natMex_notMem (s : Finset ℕ) : natMex s ∉ s := by
  rw [natMex_def]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (filter_range_notMem_nonempty s))).2

/-- The minimal excluded value `natMex s` is at most `s.card`. -/
theorem natMex_le_card (s : Finset ℕ) : natMex s ≤ s.card := by
  rw [natMex_def]
  have hr := Finset.mem_range.mp
    (Finset.mem_filter.mp (Finset.min'_mem _ (filter_range_notMem_nonempty s))).1
  omega

/-- Any natural number outside `s` is an upper bound for `natMex s`. -/
theorem natMex_le_of_notMem {s : Finset ℕ} {n : ℕ} (hn : n ∉ s) : natMex s ≤ n := by
  by_cases hle : n < s.card + 1
  · rw [natMex_def]
    exact Finset.min'_le _ n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hle, hn⟩)
  · have hcard := natMex_le_card s
    omega

/-- Every natural number strictly smaller than `natMex s` belongs to `s`. -/
theorem mem_of_lt_natMex {s : Finset ℕ} {n : ℕ} (hn : n < natMex s) : n ∈ s := by
  by_contra hn'
  exact absurd (natMex_le_of_notMem hn') (not_le_of_gt hn)

/-- `natMex s = n` if and only if `n ∉ s` and every `m < n` belongs to `s`. -/
theorem natMex_eq_iff {s : Finset ℕ} {n : ℕ} :
    natMex s = n ↔ n ∉ s ∧ ∀ m < n, m ∈ s := by
  constructor
  · rintro rfl
    exact ⟨natMex_notMem s, fun _ hm ↦ mem_of_lt_natMex hm⟩
  · rintro ⟨hn, hall⟩
    apply le_antisymm (natMex_le_of_notMem hn)
    by_contra! hlt
    exact natMex_notMem s (hall _ hlt)

/-- Shifting `s` up by `k` and adjoining `{0, ..., k - 1}` shifts `natMex` by `k`. -/
theorem natMex_range_union_image_add (s : Finset ℕ) (k : ℕ) :
    natMex (Finset.range k ∪ s.image (· + k)) = natMex s + k := by
  rw [natMex_eq_iff]
  refine ⟨?_, fun m hm ↦ ?_⟩
  · simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image, not_or, not_lt]
    refine ⟨Nat.le_add_left k (natMex s), ?_⟩
    rintro ⟨x, hx, hxk⟩
    have hxeq : x = natMex s := by omega
    exact natMex_notMem s (hxeq ▸ hx)
  · simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
    by_cases hmk : m < k
    · exact Or.inl hmk
    · refine Or.inr ⟨m - k, mem_of_lt_natMex (by omega), by omega⟩

/-! ### Recursive 2D Tripod Nim Mex Array -/

/-- The recursive two-dimensional minimal-excluded-value array $C_c(a, b)$ for Tripod Nim with
center $c$. Row and column $0$ satisfy $C_c(0, 0) = c$ and $C_c(0, n) = C_c(n, 0) = 0$ if $n = c$
else $n$ for $n > 0$; interior entries $(a, b)$ with $a, b > 0$ equal the `natMex` of all entries
strictly above $(a, b)$ in column $b$ and strictly left of $(a, b)$ in row $a$. -/
def tripodMexArray (c a b : ℕ) : ℕ :=
  match a, b with
  | 0, 0 => c
  | 0, b' + 1 => if b' + 1 = c then 0 else b' + 1
  | a' + 1, 0 => if a' + 1 = c then 0 else a' + 1
  | a' + 1, b' + 1 =>
    natMex (((Finset.range (a' + 1)).attach.image
        fun i ↦ tripodMexArray c i.1 (b' + 1)) ∪
      ((Finset.range (b' + 1)).attach.image
        fun j ↦ tripodMexArray c (a' + 1) j.1))
termination_by a + b
decreasing_by
  · have hi := Finset.mem_range.mp i.2; omega
  · have hj := Finset.mem_range.mp j.2; omega

theorem tripodMexArray_def (c a b : ℕ) :
    tripodMexArray c a b =
      match a, b with
      | 0, 0 => c
      | 0, b' + 1 => if b' + 1 = c then 0 else b' + 1
      | a' + 1, 0 => if a' + 1 = c then 0 else a' + 1
      | a' + 1, b' + 1 =>
        natMex (((Finset.range (a' + 1)).attach.image
            fun i ↦ tripodMexArray c i.1 (b' + 1)) ∪
          ((Finset.range (b' + 1)).attach.image
            fun j ↦ tripodMexArray c (a' + 1) j.1)) := by
  rw [tripodMexArray.eq_def]

@[simp]
theorem tripodMexArray_zero_zero (c : ℕ) : tripodMexArray c 0 0 = c := by
  rw [tripodMexArray.eq_def]

@[simp]
theorem tripodMexArray_zero_left (c : ℕ) {b : ℕ} (hb : 0 < b) :
    tripodMexArray c 0 b = if b = c then 0 else b := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [tripodMexArray.eq_def]

@[simp]
theorem tripodMexArray_zero_right (c : ℕ) {a : ℕ} (ha : 0 < a) :
    tripodMexArray c a 0 = if a = c then 0 else a := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [tripodMexArray.eq_def]

/-- Interior recurrence for `tripodMexArray c a b` when `0 < a` and `0 < b`. -/
theorem tripodMexArray_pos_pos (c : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    tripodMexArray c a b =
      natMex (((Finset.range a).image fun a' ↦ tripodMexArray c a' b) ∪
        ((Finset.range b).image fun b' ↦ tripodMexArray c a b')) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [tripodMexArray.eq_def]
  dsimp only
  congr 1
  ext x
  simp

/-- Pointwise characterization of `tripodMexArray c a b = d` for interior coordinates `a, b > 0`. -/
theorem tripodMexArray_eq_iff (c : ℕ) {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) :
    tripodMexArray c a b = d ↔
      (∀ a' < a, tripodMexArray c a' b ≠ d) ∧
      (∀ b' < b, tripodMexArray c a b' ≠ d) ∧
      ∀ d' < d, (∃ a' < a, tripodMexArray c a' b = d') ∨
        (∃ b' < b, tripodMexArray c a b' = d') := by
  rw [tripodMexArray_pos_pos c ha hb, natMex_eq_iff]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or, not_exists, not_and]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

/-- Every interior entry `tripodMexArray c a b` (`a, b > 0`) is at most `a + b`. -/
theorem tripodMexArray_le_add (c : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    tripodMexArray c a b ≤ a + b := by
  rw [tripodMexArray_pos_pos c ha hb]
  calc
    natMex (((Finset.range a).image fun a' ↦ tripodMexArray c a' b) ∪
        ((Finset.range b).image fun b' ↦ tripodMexArray c a b'))
      ≤ (((Finset.range a).image fun a' ↦ tripodMexArray c a' b) ∪
          ((Finset.range b).image fun b' ↦ tripodMexArray c a b')).card := natMex_le_card _
    _ ≤ ((Finset.range a).image fun a' ↦ tripodMexArray c a' b).card +
          ((Finset.range b).image fun b' ↦ tripodMexArray c a b').card := Finset.card_union_le _ _
    _ ≤ (Finset.range a).card + (Finset.range b).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = a + b := by simp

/-- Symmetry of the Tripod Nim mex array: $C_c(a, b) = C_c(b, a)$. -/
theorem tripodMexArray_comm (c a b : ℕ) :
    tripodMexArray c a b = tripodMexArray c b a := by
  suffices ∀ s a b, a + b = s → tripodMexArray c a b = tripodMexArray c b a from
    this (a + b) a b rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hs
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · rfl
      · simp [hb]
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp [ha]
      · rw [tripodMexArray_pos_pos c ha hb, tripodMexArray_pos_pos c hb ha, Finset.union_comm]
        congr 2
        · refine Finset.image_congr fun b' hb' ↦ ?_
          simp only [Finset.mem_coe, Finset.mem_range] at hb'
          exact ih (a + b') (by omega) a b' rfl
        · refine Finset.image_congr fun a' ha' ↦ ?_
          simp only [Finset.mem_coe, Finset.mem_range] at ha'
          exact ih (a' + b) (by omega) a' b rfl

/-! ### Row/Column Injectivity, Diagonal Zeros, and the 3-Cycle Locator Property -/

/-- Distinct rows in the same column have distinct `tripodMexArray` entries when `0 < c`. -/
theorem tripodMexArray_ne_of_lt_left {c a₁ a₂ b : ℕ} (hc : 0 < c) (hlt : a₁ < a₂) :
    tripodMexArray c a₁ b ≠ tripodMexArray c a₂ b := by
  have ha₂ : 0 < a₂ := by omega
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rcases Nat.eq_zero_or_pos a₁ with rfl | ha₁
    · rw [tripodMexArray_zero_zero, tripodMexArray_zero_right c ha₂]
      split_ifs <;> omega
    · rw [tripodMexArray_zero_right c ha₁, tripodMexArray_zero_right c ha₂]
      split_ifs <;> omega
  · exact ((tripodMexArray_eq_iff c ha₂ hb).mp rfl).1 a₁ hlt

/-- Distinct columns in the same row have distinct `tripodMexArray` entries when `0 < c`. -/
theorem tripodMexArray_ne_of_lt_right {c a b₁ b₂ : ℕ} (hc : 0 < c) (hlt : b₁ < b₂) :
    tripodMexArray c a b₁ ≠ tripodMexArray c a b₂ := by
  rw [tripodMexArray_comm c a b₁, tripodMexArray_comm c a b₂]
  exact tripodMexArray_ne_of_lt_left hc hlt

/-- Every column of `tripodMexArray c` (`0 < c`) is injective. -/
theorem injective_tripodMexArray_col {c : ℕ} (hc : 0 < c) (b : ℕ) :
    Function.Injective (fun a ↦ tripodMexArray c a b) := by
  intro a₁ a₂ heq
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · exact absurd heq (tripodMexArray_ne_of_lt_left hc hlt)
  · rfl
  · exact absurd heq.symm (tripodMexArray_ne_of_lt_left hc hgt)

/-- Every row of `tripodMexArray c` (`0 < c`) is injective. -/
theorem injective_tripodMexArray_row {c : ℕ} (hc : 0 < c) (a : ℕ) :
    Function.Injective (tripodMexArray c a) := by
  intro b₁ b₂ heq
  exact injective_tripodMexArray_col hc a
    ((tripodMexArray_comm c b₁ a).trans (heq.trans (tripodMexArray_comm c a b₂)))

/-- For `0 < c` and `0 < a`, the main-diagonal entry `tripodMexArray c a a` is `0` if and only if
`a ≠ c`. -/
theorem tripodMexArray_diag_eq_zero_iff {c a : ℕ} (hc : 0 < c) (ha : 0 < a) :
    tripodMexArray c a a = 0 ↔ a ≠ c := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    rw [tripodMexArray_eq_iff c ha ha]
    constructor
    · rintro ⟨hcol, -, -⟩ rfl
      have h0 : tripodMexArray a 0 a = 0 := by simp [ha]
      exact hcol 0 ha h0
    · intro hne
      have hcol : ∀ a' < a, tripodMexArray c a' a ≠ 0 := by
        intro a' ha'
        rcases Nat.eq_zero_or_pos a' with rfl | ha'0
        · simp [ha, ha.ne', hne]
        · by_cases ha'c : a' = c
          · subst ha'c
            have hc0 : tripodMexArray a' a' 0 = 0 := by simp [ha'0]
            exact fun h ↦ absurd (injective_tripodMexArray_row ha'0 a' (h.trans hc0.symm)) ha.ne'
          · have hdiag : tripodMexArray c a' a' = 0 := (ih a' ha' ha'0).mpr ha'c
            exact fun h ↦
              absurd (injective_tripodMexArray_row hc a' (h.trans hdiag.symm)) ha'.ne'
      refine ⟨hcol, fun b' hb' ↦ ?_, fun d' hd' ↦ by omega⟩
      rw [tripodMexArray_comm c a b']
      exact hcol b' hb'

private lemma tripodMexArray_eq_zero_iff {c a b : ℕ} (hc : 0 < c) :
    tripodMexArray c a b = 0 ↔
      (a = 0 ∧ b = c) ∨ (a = c ∧ b = 0) ∨ (0 < a ∧ a = b ∧ a ≠ c) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp only [tripodMexArray_zero_zero]; omega
    · simp only [tripodMexArray_zero_left c hb]
      by_cases hbc : b = c <;> simp [hbc, hb.ne']
  · by_cases hac : a = c
    · subst hac
      have h0 : tripodMexArray a a 0 = 0 := by simp [ha]
      constructor
      · intro h
        exact Or.inr (Or.inl ⟨rfl, injective_tripodMexArray_row ha a (h.trans h0.symm)⟩)
      · rintro (⟨h1, -⟩ | ⟨-, rfl⟩ | ⟨-, -, hne⟩)
        · omega
        · exact h0
        · exact absurd rfl hne
    · have hdiag : tripodMexArray c a a = 0 := (tripodMexArray_diag_eq_zero_iff hc ha).mpr hac
      constructor
      · intro h
        exact Or.inr (Or.inr ⟨ha, (injective_tripodMexArray_row hc a (h.trans hdiag.symm)).symm,
          hac⟩)
      · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, rfl, -⟩)
        · omega
        · exact absurd rfl hac
        · exact hdiag

private lemma tripodMexArray_cycle_imp {c : ℕ} (hc : 0 < c) :
    ∀ s a b d, a + b + d = s → tripodMexArray c a b = d → tripodMexArray c b d = a := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b d hs hab
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp only [tripodMexArray_zero_zero] at hab
        subst hab; simp [hc]
      · simp only [tripodMexArray_zero_left c hb] at hab
        by_cases hbc : b = c
        · subst hbc; simp only [↓reduceIte] at hab; subst hab; simp [hc]
        · simp only [hbc, ↓reduceIte] at hab; subst hab
          exact (tripodMexArray_diag_eq_zero_iff hc hb).mpr hbc
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp only [tripodMexArray_zero_right c ha] at hab
        by_cases hac : a = c
        · subst hac; simp only [↓reduceIte] at hab; subst hab; simp
        · simp only [hac, ↓reduceIte] at hab; subst hab; simp [ha, hac]
      · rcases Nat.eq_zero_or_pos d with rfl | hd
        · rcases (tripodMexArray_eq_zero_iff hc).mp hab with
            ⟨rfl, -⟩ | ⟨-, rfl⟩ | ⟨-, rfl, hac⟩
          · omega
          · omega
          · simp [ha, hac]
        · rw [tripodMexArray_eq_iff c hb hd]
          refine ⟨fun b' hb' hbd ↦ ?_, fun d' hd' hbd' ↦ ?_, fun a' ha' ↦ ?_⟩
          · have h1 := ih (b' + d + a) (by omega) b' d a rfl hbd
            have h2 := ih (d + a + b') (by omega) d a b' rfl h1
            exact tripodMexArray_ne_of_lt_right hc hb' (h2.trans hab.symm)
          · have h1 := ih (b + d' + a) (by omega) b d' a rfl hbd'
            have h2 := ih (d' + a + b) (by omega) d' a b rfl h1
            omega
          · set w := tripodMexArray c a' b with hw
            have hwd : w ≠ d := fun heq ↦
              tripodMexArray_ne_of_lt_left hc ha' (hw.symm.trans (heq.trans hab.symm))
            rcases lt_or_gt_of_ne hwd with hwlt | hwgt
            · exact Or.inr ⟨w, hwlt, ih (a' + b + w) (by omega) a' b w rfl hw.symm⟩
            · rcases Nat.eq_zero_or_pos a' with rfl | ha'0
              · have hw0 : w = if b = c then 0 else b := by
                  rw [hw, tripodMexArray_zero_left c hb]
                have hbc : b ≠ c := by rintro rfl; simp at hw0; omega
                have hwb : w = b := by simpa [hbc] using hw0
                by_cases hdc : d = c
                · subst hdc
                  exact Or.inl ⟨0, hb, by simp [hd]⟩
                · exact Or.inl ⟨d, by omega, (tripodMexArray_diag_eq_zero_iff hc hd).mpr hdc⟩
              · have hmem := ((tripodMexArray_eq_iff c ha'0 hb).mp hw.symm).2.2 d hwgt
                rcases hmem with ⟨a'', ha'', ha''d⟩ | ⟨b', hb', hb'd⟩
                · exact absurd (ha''d.trans hab.symm)
                    (tripodMexArray_ne_of_lt_left hc (lt_trans ha'' ha'))
                · exact Or.inl ⟨b', hb', ih (a' + b' + d) (by omega) a' b' d rfl hb'd⟩

/-- The 3-cycle locator property of the Tripod Nim mex array (`0 < c`):
$C_c(a, b) = d \iff C_c(b, d) = a$. -/
theorem tripodMexArray_eq_iff_cycle {c : ℕ} (hc : 0 < c) (a b d : ℕ) :
    tripodMexArray c a b = d ↔ tripodMexArray c b d = a := by
  constructor
  · exact tripodMexArray_cycle_imp hc (a + b + d) a b d rfl
  · intro hbd
    have hda := tripodMexArray_cycle_imp hc (b + d + a) b d a rfl hbd
    exact tripodMexArray_cycle_imp hc (d + a + b) d a b rfl hda

private lemma tripodMexArray_eq_iff_cycle_two {c : ℕ} (hc : 0 < c) (a b d : ℕ) :
    tripodMexArray c a b = d ↔ tripodMexArray c d a = b :=
  (tripodMexArray_eq_iff_cycle hc a b d).trans (tripodMexArray_eq_iff_cycle hc b d a)

/-- Every row of `tripodMexArray c` (`0 < c`) is an involution: $C_c(a, C_c(a, b)) = b$. -/
@[simp]
theorem tripodMexArray_involution_right {c : ℕ} (hc : 0 < c) (a b : ℕ) :
    tripodMexArray c a (tripodMexArray c a b) = b := by
  rw [tripodMexArray_comm]
  exact (tripodMexArray_eq_iff_cycle_two hc a b (tripodMexArray c a b)).mp rfl

/-- Every column of `tripodMexArray c` (`0 < c`) is an involution: $C_c(C_c(a, b), b) = a$. -/
@[simp]
theorem tripodMexArray_involution_left {c : ℕ} (hc : 0 < c) (a b : ℕ) :
    tripodMexArray c (tripodMexArray c a b) b = a := by
  rw [tripodMexArray_comm c _ b, tripodMexArray_comm c a b]
  exact tripodMexArray_involution_right hc b a

/-- Every row of `tripodMexArray c` (`0 < c`) is a bijection `ℕ → ℕ`. -/
theorem bijective_tripodMexArray_row {c : ℕ} (hc : 0 < c) (a : ℕ) :
    Function.Bijective (tripodMexArray c a) :=
  Function.Involutive.bijective (tripodMexArray_involution_right hc a)

/-- Every column of `tripodMexArray c` (`0 < c`) is a bijection `ℕ → ℕ`. -/
theorem bijective_tripodMexArray_col {c : ℕ} (hc : 0 < c) (b : ℕ) :
    Function.Bijective (fun a ↦ tripodMexArray c a b) :=
  Function.Involutive.bijective (fun a ↦ tripodMexArray_involution_left hc a b)

/-! ### Sub-Center Bitwise XOR, Power-of-Two Divisibility Blocks, and Center Diagonal -/

/-- On `[0, c)² \ {(0, 0)}`, `tripodMexArray c a b` coincides with bitwise XOR `a ^^^ b`. -/
theorem tripodMexArray_eq_xor_of_lt {c a b : ℕ} (ha : a < c) (hb : b < c)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    tripodMexArray c a b = a ^^^ b := by
  suffices ∀ s a b, a + b = s → a < c → b < c → (a ≠ 0 ∨ b ≠ 0) →
      tripodMexArray c a b = a ^^^ b from this (a + b) a b rfl ha hb hab
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hs ha hb hab
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · have hb0 : 0 < b := by rcases hab with h | h <;> omega
      simp [hb0, hb.ne]
    · rcases Nat.eq_zero_or_pos b with rfl | hb0
      · simp [ha0, ha.ne]
      · rw [tripodMexArray_eq_iff c ha0 hb0]
        refine ⟨fun a' ha' ↦ ?_, fun b' hb' ↦ ?_, fun d' hd' ↦ ?_⟩
        · rw [ih (a' + b) (by omega) a' b rfl (lt_trans ha' ha) hb (Or.inr hb0.ne')]
          intro h
          have := congrArg (· ^^^ b) h
          simp only [Nat.xor_xor_cancel_right] at this
          omega
        · rw [ih (a + b') (by omega) a b' rfl ha (lt_trans hb' hb) (Or.inl ha0.ne')]
          intro h
          have := congrArg (a ^^^ ·) h
          simp only [Nat.xor_xor_cancel_left] at this
          omega
        · rcases Nat.lt_xor_cases hd' with ha' | hb'
          · refine Or.inl ⟨d' ^^^ b, ha', ?_⟩
            rw [ih ((d' ^^^ b) + b) (by omega) (d' ^^^ b) b rfl (lt_trans ha' ha) hb
              (Or.inr hb0.ne'), Nat.xor_xor_cancel_right]
          · rw [Nat.xor_comm] at hb'
            refine Or.inr ⟨a ^^^ d', hb', ?_⟩
            rw [ih (a + (a ^^^ d')) (by omega) a (a ^^^ d') rfl ha (lt_trans hb' hb)
              (Or.inl ha0.ne'), Nat.xor_xor_cancel_left]

private lemma mul_two_pow_sub_one_split {m j : ℕ} (hm : 1 ≤ m) :
    m * 2 ^ j - 1 = 2 ^ j * (m - 1) + (2 ^ j - 1) := by
  have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hmul : m * 2 ^ j = 2 ^ j * (m - 1) + 2 ^ j := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  omega

private lemma testBit_mul_two_pow_sub_one {m j i : ℕ} (hm : 1 ≤ m) (hi : i < j) :
    (m * 2 ^ j - 1).testBit i = true := by
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  rw [mul_two_pow_sub_one_split hm, Nat.testBit_two_pow_mul_add _ (Nat.sub_one_lt hpos.ne')]
  simp [hi, Nat.testBit_two_pow_sub_one]

private lemma xor_lt_of_lt_two_pow_of_mul_sub_one {c m j v : ℕ} (hc : c = m * 2 ^ j - 1)
    (hm : 1 ≤ m) (hv₁ : 1 ≤ v) (hv₂ : v < 2 ^ j) :
    v ^^^ c < c := by
  obtain ⟨i, hi, himax⟩ := Nat.exists_most_significant_bit (by omega : v ≠ 0)
  have hij : i < j := by
    by_contra! hji
    have hfalse := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv₂
      (Nat.pow_le_pow_right (by omega) hji))
    exact Bool.false_ne_true (hfalse.symm.trans hi)
  have hci : c.testBit i = true := hc ▸ testBit_mul_two_pow_sub_one hm hij
  refine Nat.lt_of_testBit i ?_ hci fun k hk ↦ ?_
  · simp [hi, hci]
  · simp [himax k hk]

/-- Power-of-two divisibility block theorem: when `c = m * 2 ^ j - 1` with `2 ≤ m` and `1 ≤ j`
(so `2 ^ j ∣ c + 1` and `2 ^ j < c`), every row `v` with `1 ≤ v < 2 ^ j` equals bitwise XOR
`v ^^^ b` across all columns `b : ℕ`. -/
theorem tripodMexArray_eq_xor_of_dvd_succ {c m j v : ℕ} (hc : c = m * 2 ^ j - 1)
    (hm : 2 ≤ m) (hj : 1 ≤ j) (hv₁ : 1 ≤ v) (hv₂ : v < 2 ^ j) (b : ℕ) :
    tripodMexArray c v b = v ^^^ b := by
  have hpow : 2 ≤ 2 ^ j := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hj)
  have h2jc : 2 ^ j < c := by
    have : 2 * 2 ^ j ≤ m * 2 ^ j := Nat.mul_le_mul_right (2 ^ j) hm
    omega
  have hcpos : 0 < c := by omega
  induction v using Nat.strong_induction_on generalizing b with
  | ind v ihv =>
    induction b using Nat.strong_induction_on with
    | ind b ihb =>
      have hvc : v < c := lt_trans hv₂ h2jc
      rcases lt_trichotomy b c with hbc | hbc | hcb
      · exact tripodMexArray_eq_xor_of_lt hvc hbc (Or.inl (by omega))
      · subst b
        have hxlt : v ^^^ c < c :=
          xor_lt_of_lt_two_pow_of_mul_sub_one hc (by omega) hv₁ hv₂
        have h1 : tripodMexArray c v (v ^^^ c) = c := by
          rw [tripodMexArray_eq_xor_of_lt hvc hxlt (Or.inl (by omega)), Nat.xor_xor_cancel_left]
        have h2 := tripodMexArray_involution_right hcpos v (v ^^^ c)
        rwa [h1] at h2
      · rw [tripodMexArray_eq_iff c (by omega) (by omega)]
        refine ⟨fun v' hv' ↦ ?_, fun b' hb' ↦ ?_, fun d' hd' ↦ ?_⟩
        · rcases Nat.eq_zero_or_pos v' with rfl | hv'0
          · rw [tripodMexArray_zero_left c (by omega)]
            simp only [hcb.ne', ↓reduceIte]
            intro h
            have := congrArg (· ^^^ b) h
            simp only [Nat.xor_self, Nat.xor_xor_cancel_right] at this
            omega
          · rw [ihv v' hv' hv'0 (lt_trans hv' hv₂) b]
            intro h
            have := congrArg (· ^^^ b) h
            simp only [Nat.xor_xor_cancel_right] at this
            omega
        · rw [ihb b' hb']
          intro h
          have := congrArg (v ^^^ ·) h
          simp only [Nat.xor_xor_cancel_left] at this
          omega
        · rcases Nat.lt_xor_cases hd' with hv' | hb'
          · rcases Nat.eq_zero_or_pos (d' ^^^ b) with hz | hv'0
            · have hd'b : d' = b := by
                have := congrArg (· ^^^ b) hz
                simpa [Nat.xor_xor_cancel_right] using this
              subst hd'b
              exact Or.inl ⟨0, by omega, by simp [show 0 < d' by omega, hcb.ne']⟩
            · refine Or.inl ⟨d' ^^^ b, hv', ?_⟩
              rw [ihv (d' ^^^ b) hv' hv'0 (lt_trans hv' hv₂) b, Nat.xor_xor_cancel_right]
          · rw [Nat.xor_comm] at hb'
            refine Or.inr ⟨v ^^^ d', hb', ?_⟩
            rw [ihb (v ^^^ d') hb', Nat.xor_xor_cancel_left]

private lemma mem_col_center_iff {c d : ℕ} (hc : 0 < c) (hd₀ : 0 < d) (hd : d < c) :
    (∃ a < c, tripodMexArray c a c = d) ↔ d ^^^ c < c := by
  constructor
  · rintro ⟨a, hac, had⟩
    have hca : tripodMexArray c d a = c := (tripodMexArray_eq_iff_cycle_two hc a c d).mp had
    rw [tripodMexArray_eq_xor_of_lt hd hac (Or.inl hd₀.ne')] at hca
    have haeq : a = d ^^^ c := by
      have := congrArg (d ^^^ ·) hca
      simpa [Nat.xor_xor_cancel_left] using this
    rwa [← haeq]
  · intro hxlt
    refine ⟨d ^^^ c, hxlt, ?_⟩
    rw [tripodMexArray_eq_iff_cycle_two hc,
      tripodMexArray_eq_xor_of_lt hd hxlt (Or.inl hd₀.ne'), Nat.xor_xor_cancel_left]

/-- For a center of the form `c = 2 ^ k - 1` (`1 ≤ k`), the center diagonal satisfies
`tripodMexArray c c c = c`. -/
theorem tripodMexArray_center_diag_of_two_pow_sub_one {c k : ℕ} (hk : 1 ≤ k)
    (hc : c = 2 ^ k - 1) :
    tripodMexArray c c c = c := by
  have hpow : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hk)
  have hcpos : 0 < c := by omega
  have hsub : Finset.range c ⊆ (Finset.range c).image (fun a ↦ tripodMexArray c a c) := by
    intro d hd
    have hdc : d < c := Finset.mem_range.mp hd
    rw [Finset.mem_image]
    rcases Nat.eq_zero_or_pos d with rfl | hd₀
    · exact ⟨0, Finset.mem_range.mpr hcpos, by simp [hcpos]⟩
    · obtain ⟨a, hac, had⟩ := (mem_col_center_iff hcpos hd₀ hdc).mpr
        (xor_lt_of_lt_two_pow_of_mul_sub_one (m := 1) (by simpa using hc) (by omega) hd₀
          (by omega))
      exact ⟨a, Finset.mem_range.mpr hac, had⟩
  have hcardle : ((Finset.range c).image (fun a ↦ tripodMexArray c a c)).card ≤
      (Finset.range c).card := Finset.card_image_le
  have heq : (Finset.range c).image (fun a ↦ tripodMexArray c a c) = Finset.range c :=
    (Finset.eq_of_subset_of_card_le hsub hcardle).symm
  rw [tripodMexArray_pos_pos c hcpos hcpos]
  have hcomm : ((Finset.range c).image fun b' ↦ tripodMexArray c c b') =
      (Finset.range c).image fun a' ↦ tripodMexArray c a' c :=
    Finset.image_congr fun b' _ ↦ tripodMexArray_comm c c b'
  rw [hcomm, Finset.union_idempotent, heq, natMex_eq_iff]
  simp

private lemma exists_two_pow_valuation {n : ℕ} (hn : 0 < n) :
    ∃ j, 2 ^ j ∣ n ∧ ¬ 2 ^ (j + 1) ∣ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hodd : n % 2 = 1
    · refine ⟨0, ⟨n, by simp⟩, ?_⟩
      rintro ⟨q, hq⟩; omega
    · have heven : n = 2 * (n / 2) := by omega
      obtain ⟨j, hdvd, hndvd⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨j + 1, ?_, ?_⟩
      · obtain ⟨q, hq⟩ := hdvd
        exact ⟨q, by rw [heven, hq, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]⟩
      · rintro ⟨q, hq⟩
        refine hndvd ⟨q, ?_⟩
        have hmul : 2 * (n / 2) = 2 * (2 ^ (j + 1) * q) := by
          rw [← heven, hq, Nat.pow_succ (2 : ℕ) (j + 1), Nat.mul_comm (2 ^ (j + 1)) 2,
            Nat.mul_assoc]
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hmul

/-- Center diagonal theorem: for any `0 < c`, if `c = 2 ^ k - 1` for some `k ≥ 1` then
`tripodMexArray c c c = c`; otherwise, if `j` is the 2-adic valuation of `c + 1`
(`2 ^ j ∣ c + 1` and `¬ 2 ^ (j + 1) ∣ c + 1`), then `tripodMexArray c c c = 2 ^ j` and
`1 ≤ tripodMexArray c c c < c`. -/
theorem tripodMexArray_center_diag {c : ℕ} (hc : 0 < c) :
    ((∃ k ≥ 1, c = 2 ^ k - 1) → tripodMexArray c c c = c) ∧
    ((¬ ∃ k ≥ 1, c = 2 ^ k - 1) →
      ∀ j, 2 ^ j ∣ c + 1 → ¬ 2 ^ (j + 1) ∣ c + 1 →
        tripodMexArray c c c = 2 ^ j ∧ 1 ≤ tripodMexArray c c c ∧ tripodMexArray c c c < c) := by
  refine ⟨fun ⟨k, hk, hck⟩ ↦ tripodMexArray_center_diag_of_two_pow_sub_one hk hck, ?_⟩
  intro hnot j hdvd hndvd
  obtain ⟨m, hm⟩ := hdvd
  have hmodd : m % 2 = 1 := by
    by_contra! hmeven
    obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : m % 2 = 0)
    refine hndvd ⟨q, ?_⟩
    rw [hm, Nat.pow_succ, Nat.mul_assoc]
  have hmge3 : 3 ≤ m := by
    by_contra! hmlt
    have hm1 : m = 1 := by rcases m with _ | _ | _ <;> omega
    subst hm1
    have hj1 : 1 ≤ j := by rcases j with _ | j' <;> simp_all
    exact hnot ⟨j, hj1, by omega⟩
  have hceq : c = m * 2 ^ j - 1 := by rw [Nat.mul_comm]; omega
  have h2jc : 2 ^ j < c := by
    have : 3 * 2 ^ j ≤ m * 2 ^ j := Nat.mul_le_mul_right (2 ^ j) hmge3
    have : 0 < 2 ^ j := Nat.two_pow_pos j
    omega
  have hcj_false : c.testBit j = false := by
    obtain ⟨q, hq⟩ : ∃ q, m - 1 = 2 * q := ⟨(m - 1) / 2, by omega⟩
    have hsplit : c = 2 ^ (j + 1) * q + (2 ^ j - 1) := by
      rw [hceq, mul_two_pow_sub_one_split (by omega), hq, Nat.pow_succ, Nat.mul_assoc]
    have hlt2j1 : 2 ^ j - 1 < 2 ^ (j + 1) := by
      have hp : 0 < 2 ^ j := Nat.two_pow_pos j
      rw [Nat.pow_succ]; omega
    rw [hsplit, Nat.testBit_two_pow_mul_add _ hlt2j1]
    simp [Nat.testBit_two_pow_sub_one]
  have heq2j : tripodMexArray c c c = 2 ^ j := by
    rw [tripodMexArray_eq_iff c hc hc]
    have hnotmem : ∀ a < c, tripodMexArray c a c ≠ 2 ^ j := by
      intro a hac haeq
      have hxlt := (mem_col_center_iff hc (Nat.two_pow_pos j) h2jc).mp ⟨a, hac, haeq⟩
      have hgt : c < (2 ^ j) ^^^ c := by
        refine Nat.lt_of_testBit j hcj_false ?_ fun k hk ↦ ?_
        · simp [hcj_false]
        · simp [Nat.testBit_two_pow_of_ne (ne_of_lt hk)]
      exact absurd hxlt (not_lt_of_gt hgt)
    refine ⟨hnotmem, fun b hb hbeq ↦ hnotmem b hb (by rwa [tripodMexArray_comm]), fun d hd ↦ ?_⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd₀
    · exact Or.inl ⟨0, hc, by simp [hc]⟩
    · obtain ⟨a, hac, had⟩ := (mem_col_center_iff hc hd₀ (lt_trans hd h2jc)).mpr
        (xor_lt_of_lt_two_pow_of_mul_sub_one hceq (by omega) hd₀ hd)
      exact Or.inl ⟨a, hac, had⟩
  exact ⟨heq2j, heq2j ▸ Nat.one_le_two_pow, heq2j ▸ h2jc⟩

/-- For `0 < c`, the center diagonal satisfies `tripodMexArray c c c = c` if and only if
`c = 2 ^ k - 1` for some `k ≥ 1`. -/
theorem tripodMexArray_center_diag_eq_self_iff {c : ℕ} (hc : 0 < c) :
    tripodMexArray c c c = c ↔ ∃ k ≥ 1, c = 2 ^ k - 1 := by
  constructor
  · intro heq
    by_contra hnot
    obtain ⟨j, hdvd, hndvd⟩ := exists_two_pow_valuation (Nat.succ_pos c)
    have hlt := ((tripodMexArray_center_diag hc).2 hnot j hdvd hndvd).2.2
    omega
  · exact (tripodMexArray_center_diag hc).1

/-! ### Row-Periodicity Transfer and Tail-Recursive Dynamic-Programming Grid -/

/-- General periodicity-transfer theorem for row `d > 0` of `tripodMexArray c`: if all rows
`d' < d` satisfy `C_c(d', a + p) = C_c(d', a) + p` for `a ≥ a₀` (`a₀ > 0`) and the prefix of
row `d` up to `a₀ + p` equals `[0, p) ∪ {C_c(d, b) + p | b < a₀}`, then row `d` satisfies
`C_c(d, a + p) = C_c(d, a) + p` for all `a ≥ a₀`. -/
theorem tripodMexArray_add_period {c d a₀ p : ℕ} (hd : 0 < d) (ha₀ : 0 < a₀)
    (habove : ∀ d' < d, ∀ a ≥ a₀, tripodMexArray c d' (a + p) = tripodMexArray c d' a + p)
    (hbase : (Finset.range (a₀ + p)).image (tripodMexArray c d) =
      Finset.range p ∪ (Finset.range a₀).image (fun b ↦ tripodMexArray c d b + p)) :
    ∀ a ≥ a₀, tripodMexArray c d (a + p) = tripodMexArray c d a + p := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha
    have hapos : 0 < a := lt_of_lt_of_le ha₀ ha
    rw [tripodMexArray_pos_pos c hd (by omega), tripodMexArray_pos_pos c hd hapos]
    have hcol : ((Finset.range d).image fun d' ↦ tripodMexArray c d' (a + p)) =
        ((Finset.range d).image fun d' ↦ tripodMexArray c d' a).image (· + p) := by
      rw [Finset.image_image]
      exact Finset.image_congr fun d' hd' ↦ habove d' (Finset.mem_range.mp hd') a ha
    have hsplit : Finset.range (a + p) =
        Finset.range (a₀ + p) ∪ (Finset.Ico a₀ a).image (· + p) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · by_cases hx0 : x < a₀ + p
        · exact Or.inl hx0
        · exact Or.inr ⟨x - p, ⟨by omega, by omega⟩, by omega⟩
      · rcases hx with hx0 | ⟨b, ⟨_, hba⟩, rfl⟩ <;> omega
    have hrow : (Finset.range (a + p)).image (tripodMexArray c d) =
        Finset.range p ∪ ((Finset.range a).image (tripodMexArray c d)).image (· + p) := by
      rw [hsplit, Finset.image_union, hbase]
      have hico : ((Finset.Ico a₀ a).image (· + p)).image (tripodMexArray c d) =
          (Finset.Ico a₀ a).image (fun b ↦ tripodMexArray c d b + p) := by
        ext y
        simp only [Finset.mem_image, Finset.mem_Ico]
        constructor
        · rintro ⟨x, ⟨b, ⟨hb1, hb2⟩, rfl⟩, rfl⟩
          exact ⟨b, ⟨hb1, hb2⟩, (ih b hb2 hb1).symm⟩
        · rintro ⟨b, ⟨hb1, hb2⟩, rfl⟩
          exact ⟨b + p, ⟨b, ⟨hb1, hb2⟩, rfl⟩, ih b hb2 hb1⟩
      rw [hico, Finset.union_assoc]
      congr 1
      ext y
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro (⟨b, hb, rfl⟩ | ⟨b, ⟨_, hb⟩, rfl⟩)
        · exact ⟨_, ⟨b, lt_of_lt_of_le hb ha, rfl⟩, rfl⟩
        · exact ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        by_cases hb0 : b < a₀
        · exact Or.inl ⟨b, hb0, rfl⟩
        · exact Or.inr ⟨b, ⟨by omega, hb⟩, rfl⟩
    rw [hcol, hrow, ← Finset.union_left_comm, ← Finset.image_union,
      natMex_range_union_image_add]

private def listMexAux (xs : List ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if xs.contains n then listMexAux xs fuel (n + 1) else n

private def listMex (xs : List ℕ) : ℕ :=
  listMexAux xs (xs.length + 1) 0

private lemma listMexAux_eq_natMex (xs : List ℕ) :
    ∀ fuel n, (∀ m < n, m ∈ xs) → xs.toFinset.card + 1 ≤ n + fuel →
      listMexAux xs fuel n = natMex xs.toFinset
  | 0, n, hprev, hfuel => by
    have hsub : Finset.range n ⊆ xs.toFinset := fun m hm ↦
      List.mem_toFinset.mpr (hprev m (Finset.mem_range.mp hm))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    omega
  | fuel + 1, n, hprev, hfuel => by
    simp only [listMexAux, List.contains_eq_mem, decide_eq_true_eq]
    split_ifs with hn
    · refine listMexAux_eq_natMex xs fuel (n + 1) (fun m hm ↦ ?_) (by omega)
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
      · exact hprev m hlt
      · exact hn
    · symm
      rw [natMex_eq_iff]
      exact ⟨fun h ↦ hn (List.mem_toFinset.mp h),
        fun m hm ↦ List.mem_toFinset.mpr (hprev m hm)⟩

private lemma listMex_eq_natMex (xs : List ℕ) : listMex xs = natMex xs.toFinset :=
  listMexAux_eq_natMex xs (xs.length + 1) 0 (by simp) (by
    have := List.toFinset_card_le xs; omega)

private def cellVal (c a b : ℕ) (revRows : List (List ℕ)) (revRow : List ℕ) : ℕ :=
  if a = 0 then (if b = 0 then c else if b = c then 0 else b)
  else if b = 0 then (if a = c then 0 else a)
  else listMex (revRows.map (fun r ↦ r.getD b 0) ++ revRow)

private def buildRowRev (c a width : ℕ) (revRows : List (List ℕ)) :
    ℕ → List ℕ → List ℕ
  | 0, revRow => revRow.reverse
  | rem + 1, revRow =>
    let b := width - (rem + 1)
    buildRowRev c a width revRows rem (cellVal c a b revRows revRow :: revRow)

private def buildGridRev (c numRows width : ℕ) : ℕ → List (List ℕ) → List (List ℕ)
  | 0, revRows => revRows.reverse
  | rem + 1, revRows =>
    let a := numRows - (rem + 1)
    buildGridRev c numRows width rem (buildRowRev c a width revRows width [] :: revRows)

private def tripodMexGrid (c numRows width : ℕ) : List (List ℕ) :=
  buildGridRev c numRows width numRows []

private lemma cellVal_eq (c a b : ℕ) (revRows : List (List ℕ)) (revRow : List ℕ)
    (hrowsLen : revRows.length = a)
    (hrows : ∀ i < a, (revRows.reverse.getD i []).getD b 0 = tripodMexArray c i b)
    (hrowLen : revRow.length = b)
    (hrow : ∀ j < b, revRow.reverse.getD j 0 = tripodMexArray c a j) :
    cellVal c a b revRows revRow = tripodMexArray c a b := by
  simp only [cellVal]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · simp [hb, hb.ne']
  · simp only [ha.ne', ↓reduceIte]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [ha]
    · simp only [hb.ne', ↓reduceIte, listMex_eq_natMex, tripodMexArray_pos_pos c ha hb]
      congr 1
      ext x
      simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_map,
        Finset.mem_image, Finset.mem_range]
      refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
      · rintro ⟨r, hr, rfl⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
        have hka : revRows.length - 1 - k < a := by omega
        have hkr : revRows.length - 1 - k < revRows.reverse.length := by
          rw [List.length_reverse]; omega
        refine ⟨revRows.length - 1 - k, hka, ?_⟩
        have hv := hrows _ hka
        rw [List.getD_eq_getElem?_getD (l := revRows.reverse),
          List.getElem?_eq_getElem hkr, Option.getD_some, List.getElem_reverse] at hv
        rw [← hv]
        congr 2; omega
      · rintro ⟨i, hi, rfl⟩
        have hir : i < revRows.reverse.length := by simp [hrowsLen, hi]
        refine ⟨revRows.reverse[i], List.mem_reverse.mp (List.getElem_mem hir), ?_⟩
        have hv := hrows i hi
        rwa [List.getD_eq_getElem?_getD (l := revRows.reverse),
          List.getElem?_eq_getElem hir, Option.getD_some] at hv
      · intro hx
        rw [← List.mem_reverse] at hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hjb : j < b := by rw [List.length_reverse, hrowLen] at hj; exact hj
        refine ⟨j, hjb, ?_⟩
        have hv := hrow j hjb
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hv
        exact hv.symm
      · rintro ⟨j, hj, rfl⟩
        rw [← hrow j hj, ← List.mem_reverse]
        have hjr : j < revRow.reverse.length := by simp [hrowLen, hj]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr, Option.getD_some]
        exact List.getElem_mem hjr

private lemma buildRowRev_spec (c a width : ℕ) (revRows : List (List ℕ))
    (hrowsLen : revRows.length = a)
    (hrows : ∀ i < a, ∀ b < width,
      (revRows.reverse.getD i []).getD b 0 = tripodMexArray c i b) :
    ∀ rem ≤ width, ∀ revRow : List ℕ,
      revRow.length = width - rem →
      (∀ j < width - rem, revRow.reverse.getD j 0 = tripodMexArray c a j) →
      (buildRowRev c a width revRows rem revRow).length = width ∧
      ∀ b < width, (buildRowRev c a width revRows rem revRow).getD b 0 =
        tripodMexArray c a b
  | 0, _, revRow, hlen, hval => by
    simp only [buildRowRev, Nat.sub_zero] at hlen hval ⊢
    exact ⟨by simp [hlen], hval⟩
  | rem + 1, hrem, revRow, hlen, hval => by
    set b := width - (rem + 1)
    have hbw : b < width := by omega
    have hv := cellVal_eq c a b revRows revRow hrowsLen (fun i hi ↦ hrows i hi b hbw) hlen hval
    refine buildRowRev_spec c a width revRows hrowsLen hrows rem (by omega)
      (cellVal c a b revRows revRow :: revRow) (by simp [hlen]; omega) fun j hj ↦ ?_
    rw [List.reverse_cons, List.getD_eq_getElem?_getD]
    rcases lt_or_eq_of_le (show j ≤ b by omega) with hlt | rfl
    · have hjlen : j < revRow.reverse.length := by simp [hlen]; omega
      rw [List.getElem?_append_left hjlen, ← List.getD_eq_getElem?_getD]
      exact hval j hlt
    · have hblen : revRow.reverse.length = b := by simp [hlen]
      rw [List.getElem?_append_right (by omega), hblen, Nat.sub_self]
      simp [hv]

private lemma buildGridRev_spec (c numRows width : ℕ) :
    ∀ rem ≤ numRows, ∀ revRows : List (List ℕ),
      revRows.length = numRows - rem →
      (∀ i < numRows - rem, (revRows.reverse.getD i []).length = width ∧
        ∀ b < width, (revRows.reverse.getD i []).getD b 0 = tripodMexArray c i b) →
      (buildGridRev c numRows width rem revRows).length = numRows ∧
      ∀ a < numRows, ((buildGridRev c numRows width rem revRows).getD a []).length = width ∧
        ∀ b < width, ((buildGridRev c numRows width rem revRows).getD a []).getD b 0 =
          tripodMexArray c a b
  | 0, _, revRows, hlen, hval => by
    simp only [buildGridRev, Nat.sub_zero] at hlen hval ⊢
    exact ⟨by simp [hlen], hval⟩
  | rem + 1, hrem, revRows, hlen, hval => by
    set a := numRows - (rem + 1)
    have hrow := buildRowRev_spec c a width revRows hlen (fun i hi b hb ↦ (hval i hi).2 b hb)
      width (le_refl width) [] (by simp) (by simp)
    refine buildGridRev_spec c numRows width rem (by omega)
      (buildRowRev c a width revRows width [] :: revRows) (by simp [hlen]; omega) fun i hi ↦ ?_
    rw [List.reverse_cons, List.getD_eq_getElem?_getD]
    rcases lt_or_eq_of_le (show i ≤ a by omega) with hlt | rfl
    · have hilen : i < revRows.reverse.length := by simp [hlen]; omega
      rw [List.getElem?_append_left hilen, ← List.getD_eq_getElem?_getD]
      exact hval i hlt
    · have halen : revRows.reverse.length = a := by simp [hlen]
      rw [List.getElem?_append_right (by omega), halen, Nat.sub_self]
      simpa using hrow

private lemma tripodMexGrid_spec (c numRows width : ℕ) :
    (tripodMexGrid c numRows width).length = numRows ∧
    ∀ a < numRows, ((tripodMexGrid c numRows width).getD a []).length = width ∧
      ∀ b < width,
        ((tripodMexGrid c numRows width).getD a []).getD b 0 = tripodMexArray c a b :=
  buildGridRev_spec c numRows width numRows (le_refl numRows) [] (by simp) (by simp)

/-! ### Explicit Periodic Closed Forms for Rows `0..7` of Centers `2` and `5` -/

private def checkBasePeriod (a₀ p : ℕ) (row : List ℕ) : Bool :=
  let lhs := (List.range (a₀ + p)).map fun b ↦ row.getD b 0
  let rhs := List.range p ++ (List.range a₀).map fun b ↦ row.getD b 0 + p
  lhs.all rhs.contains && rhs.all lhs.contains

private lemma finset_eq_of_checkBasePeriod {c d a₀ p : ℕ} {row : List ℕ}
    (hrow : ∀ b < a₀ + p, row.getD b 0 = tripodMexArray c d b)
    (hchk : checkBasePeriod a₀ p row = true) :
    (Finset.range (a₀ + p)).image (tripodMexArray c d) =
      Finset.range p ∪ (Finset.range a₀).image (fun b ↦ tripodMexArray c d b + p) := by
  simp only [checkBasePeriod, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
    decide_eq_true_eq] at hchk
  have hlhs : ∀ x, x ∈ (List.range (a₀ + p)).map (fun b ↦ row.getD b 0) ↔
      x ∈ (Finset.range (a₀ + p)).image (tripodMexArray c d) := by
    intro x
    simp only [List.mem_map, List.mem_range, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨b, hb, hbx⟩ ↦ ⟨b, hb, (hrow b hb).symm.trans hbx⟩,
      fun ⟨b, hb, hbx⟩ ↦ ⟨b, hb, (hrow b hb).trans hbx⟩⟩
  have hrhs : ∀ x, x ∈ List.range p ++ (List.range a₀).map (fun b ↦ row.getD b 0 + p) ↔
      x ∈ Finset.range p ∪ (Finset.range a₀).image (fun b ↦ tripodMexArray c d b + p) := by
    intro x
    simp only [List.mem_append, List.mem_range, List.mem_map, Finset.mem_union, Finset.mem_range,
      Finset.mem_image]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨b, hb, rfl⟩; exact ⟨b, hb, congrArg (· + p) (hrow b (by omega)).symm⟩
    · rintro ⟨b, hb, rfl⟩; exact ⟨b, hb, congrArg (· + p) (hrow b (by omega))⟩
  ext x
  rw [← hlhs, ← hrhs]
  exact ⟨fun hx ↦ hchk.1 x hx, fun hx ↦ hchk.2 x hx⟩

private lemma grid_two_base_periods :
    ((tripodMexGrid 2 8 48).drop 1).all (checkBasePeriod 24 24) = true := by
  decide

private lemma grid_five_base_periods :
    ((tripodMexGrid 5 8 48).drop 1).all (checkBasePeriod 24 24) = true := by
  decide

private lemma getD_mem_drop_one {g : List (List ℕ)} {d : ℕ} (hlen : g.length = 8)
    (hd0 : 0 < d) (hd : d < 8) : g.getD d [] ∈ g.drop 1 := by
  have hdlen : d - 1 < (g.drop 1).length := by rw [List.length_drop, hlen]; omega
  have hget : (g.drop 1)[d - 1]'hdlen = g.getD d [] := by
    have hd' : d < g.length := by rw [hlen]; exact hd
    rw [List.getElem_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd',
      Option.getD_some]
    congr 1; omega
  exact hget ▸ List.getElem_mem hdlen

private lemma add_twentyFour_of_base_periods {c : ℕ} (hc : c < 24)
    (hgrid : ((tripodMexGrid c 8 48).drop 1).all (checkBasePeriod 24 24) = true) :
    ∀ {d a : ℕ}, d < 8 → 24 ≤ a →
      tripodMexArray c d (a + 24) = tripodMexArray c d a + 24 := by
  intro d a hd ha
  induction d using Nat.strong_induction_on generalizing a with
  | ind d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · simp [show 0 < a + 24 by omega, show 0 < a by omega,
        show a + 24 ≠ c by omega, show a ≠ c by omega]
    · refine tripodMexArray_add_period hd0 (by omega : 0 < 24)
        (fun d' hd' a' ha' ↦ ih d' hd' (lt_trans hd' hd) ha') ?_ a ha
      obtain ⟨hlen, hspec⟩ := tripodMexGrid_spec c 8 48
      exact finset_eq_of_checkBasePeriod (hspec d hd).2
        ((List.all_eq_true.mp hgrid) _ (getD_mem_drop_one hlen hd0 hd))

/-- Period-`24` shift law for rows `d < 8` of center `2` starting at `a = 24`. -/
theorem tripodMexArray_two_add_twentyFour {d a : ℕ} (hd : d < 8) (ha : 24 ≤ a) :
    tripodMexArray 2 d (a + 24) = tripodMexArray 2 d a + 24 :=
  add_twentyFour_of_base_periods (by omega) grid_two_base_periods hd ha

/-- Period-`24` shift law for rows `d < 8` of center `5` starting at `a = 24`. -/
theorem tripodMexArray_five_add_twentyFour {d a : ℕ} (hd : d < 8) (ha : 24 ≤ a) :
    tripodMexArray 5 d (a + 24) = tripodMexArray 5 d a + 24 :=
  add_twentyFour_of_base_periods (by omega) grid_five_base_periods hd ha

private lemma add_twentyFour_xor_of_lt_eight {v : ℕ} (hv : v < 8) (a : ℕ) :
    (a + 24) ^^^ v = (a ^^^ v) + 24 := by
  have hdiv : ∀ q r : ℕ, r < 8 → (8 * q + r) ^^^ v = 8 * q + (r ^^^ v) := by
    intro q r hr
    have hrv : r ^^^ v < 8 := Nat.xor_lt_two_pow (n := 3) hr hv
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 3
    · have hr' : r < 2 ^ 3 := hr
      have hrv' : r ^^^ v < 2 ^ 3 := hrv
      change ((2 ^ 3 * q + r) ^^^ v).testBit i = (2 ^ 3 * q + (r ^^^ v)).testBit i
      rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hr',
        Nat.testBit_two_pow_mul_add _ hrv']
      simp [hi, Nat.testBit_xor]
    · have hpowle : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ i)
      have hvfalse : v.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv hpowle)
      rw [Nat.testBit_xor, hvfalse, Bool.xor_false]
      obtain ⟨k, rfl⟩ : ∃ k, i = 3 + k := ⟨i - 3, by omega⟩
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_add]
      have h1 : (8 * q + r) / (2 ^ 3 * 2 ^ k) = q / 2 ^ k := by
        rw [← Nat.div_div_eq_div_mul]; congr 1; omega
      have h2 : (8 * q + (r ^^^ v)) / (2 ^ 3 * 2 ^ k) = q / 2 ^ k := by
        rw [← Nat.div_div_eq_div_mul]; congr 1; omega
      rw [h1, h2]
  have ha1 : a = 8 * (a / 8) + a % 8 := (Nat.div_add_mod a 8).symm
  have ha2 : a + 24 = 8 * (a / 8 + 3) + a % 8 := by omega
  rw [ha2, hdiv (a / 8 + 3) (a % 8) (Nat.mod_lt a (by omega))]
  conv_rhs => rw [ha1, hdiv (a / 8) (a % 8) (Nat.mod_lt a (by omega))]
  omega

/-- Periodic formula for row `4` of center `2` (`a ≥ 24`, period `12`). -/
def tripodTwoRowFour (a : ℕ) : ℕ :=
  match a % 12 with
  | 0 | 1 | 6 | 11 => a - 3
  | 4 | 7 => a - 2
  | 2 | 5 => a + 2
  | _ => a + 3

/-- Periodic formula for row `5` of center `2` (`a ≥ 24`, period `12`). -/
def tripodTwoRowFive (a : ℕ) : ℕ :=
  match a % 12 with
  | 2 | 7 | 8 | 9 => a - 3
  | 0 | 3 => a - 2
  | 1 | 10 => a + 2
  | _ => a + 3

/-- Periodic formula for row `6` of center `2` (`a ≥ 24`, period `12`). -/
def tripodTwoRowSix (a : ℕ) : ℕ :=
  match a % 12 with
  | 3 | 4 | 5 | 10 => a - 3
  | 8 | 11 => a - 2
  | 6 | 9 => a + 2
  | _ => a + 3

private def checkRowWindow (row : List ℕ) (f : ℕ → ℕ) : Bool :=
  (List.range 48).all fun b ↦ (row.getD b 0 == f b) || decide (b < 24)

private lemma row_eq_of_window {c d : ℕ} (hd : d < 8)
    (hper : ∀ {a : ℕ}, 24 ≤ a → tripodMexArray c d (a + 24) = tripodMexArray c d a + 24)
    {f : ℕ → ℕ} (hf : ∀ x ≥ 24, f (x + 24) = f x + 24)
    (hchk : checkRowWindow ((tripodMexGrid c 8 48).getD d []) f = true) :
    ∀ {a : ℕ}, 24 ≤ a → tripodMexArray c d a = f a := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha
    by_cases hlt : a < 48
    · simp only [checkRowWindow, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hchk
      rcases hchk a hlt with heq | hlt24
      · rwa [((tripodMexGrid_spec c 8 48).2 d hd).2 a hlt] at heq
      · omega
    · have ha' : 24 ≤ a - 24 := by omega
      have heq : a = a - 24 + 24 := by omega
      rw [heq, hper ha', hf (a - 24) ha', ih (a - 24) (by omega) ha']

private def twoFormula : ℕ → ℕ → ℕ
  | 0, a => a
  | 1, a => if a % 2 = 0 then a - 1 else a + 1
  | 2, a => if a % 4 = 1 || a % 4 = 2 then a - 2 else a + 2
  | 3, a => a ^^^ 1
  | 4, a => tripodTwoRowFour a
  | 5, a => tripodTwoRowFive a
  | 6, a => tripodTwoRowSix a
  | _, a => a ^^^ 4

private def fiveFormula : ℕ → ℕ → ℕ
  | 0, a => a
  | 1, a => a ^^^ 1
  | 2, a => if a % 2 = 0 then a - 1 else a + 1
  | 3, a => a ^^^ 2
  | 4, a => if a % 4 < 2 then a - 2 else a + 2
  | 5, a => if a % 6 < 3 then a - 3 else a + 3
  | 6, a => if a % 6 < 3 then a + 3 else a - 3
  | _, a => a ^^^ 4

private def checkRowsFrom (f : ℕ → ℕ → ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | d, row :: rows => checkRowWindow row (f d) && checkRowsFrom f (d + 1) rows

private lemma checkRowsFrom_getD {f : ℕ → ℕ → ℕ} :
    ∀ (d₀ : ℕ) (rows : List (List ℕ)),
      checkRowsFrom f d₀ rows = true →
      ∀ k < rows.length, checkRowWindow (rows.getD k []) (f (d₀ + k)) = true
  | _, [], _, k, hk => by simp at hk
  | d₀, row :: rows, hchk, 0, _ => by
    simp only [checkRowsFrom, Bool.and_eq_true] at hchk
    simpa using hchk.1
  | d₀, row :: rows, hchk, k + 1, hk => by
    simp only [checkRowsFrom, Bool.and_eq_true] at hchk
    have hk' : k < rows.length := by rw [List.length_cons] at hk; omega
    have := checkRowsFrom_getD (d₀ + 1) rows hchk.2 k hk'
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

private lemma grid_two_closed_forms :
    checkRowsFrom twoFormula 0 (tripodMexGrid 2 8 48) = true := by
  decide

private lemma grid_five_closed_forms :
    checkRowsFrom fiveFormula 0 (tripodMexGrid 5 8 48) = true := by
  decide

private lemma two_row_eq {d : ℕ} (hd : d < 8)
    (hf : ∀ x ≥ 24, twoFormula d (x + 24) = twoFormula d x + 24) {a : ℕ} (ha : 24 ≤ a) :
    tripodMexArray 2 d a = twoFormula d a := by
  have hd' : d < (tripodMexGrid 2 8 48).length := by rw [(tripodMexGrid_spec 2 8 48).1]; exact hd
  have hchk := checkRowsFrom_getD 0 (tripodMexGrid 2 8 48) grid_two_closed_forms d hd'
  rw [Nat.zero_add] at hchk
  exact row_eq_of_window hd (tripodMexArray_two_add_twentyFour hd) hf hchk ha

private lemma five_row_eq {d : ℕ} (hd : d < 8)
    (hf : ∀ x ≥ 24, fiveFormula d (x + 24) = fiveFormula d x + 24) {a : ℕ} (ha : 24 ≤ a) :
    tripodMexArray 5 d a = fiveFormula d a := by
  have hd' : d < (tripodMexGrid 5 8 48).length := by rw [(tripodMexGrid_spec 5 8 48).1]; exact hd
  have hchk := checkRowsFrom_getD 0 (tripodMexGrid 5 8 48) grid_five_closed_forms d hd'
  rw [Nat.zero_add] at hchk
  exact row_eq_of_window hd (tripodMexArray_five_add_twentyFour hd) hf hchk ha

/-- Row `0` of center `2` satisfies `tripodMexArray 2 0 a = a` for all `a ≥ 3`. -/
theorem tripodMexArray_two_zero {a : ℕ} (ha : 3 ≤ a) :
    tripodMexArray 2 0 a = a := by
  simp [show 0 < a by omega, show a ≠ 2 by omega]

/-- Row `1` of center `2` satisfies `tripodMexArray 2 1 a = if a % 2 = 0 then a - 1 else a + 1`
for all `a ≥ 24`. -/
theorem tripodMexArray_two_one {a : ℕ} (ha : 24 ≤ a) :
    tripodMexArray 2 1 a = if a % 2 = 0 then a - 1 else a + 1 :=
  two_row_eq (d := 1) (by omega)
    (fun x hx ↦ by simp only [twoFormula, show (x + 24) % 2 = x % 2 by omega]; split_ifs <;> omega)
    ha

/-- Row `2` of center `2` has period `4` with offsets `+2, -2, -2, +2` modulo `4` for `a ≥ 24`. -/
theorem tripodMexArray_two_two {a : ℕ} (ha : 24 ≤ a) :
    tripodMexArray 2 2 a = if a % 4 = 1 ∨ a % 4 = 2 then a - 2 else a + 2 := by
  have heq := two_row_eq (d := 2) (by omega)
    (fun x hx ↦ by simp only [twoFormula, show (x + 24) % 4 = x % 4 by omega]; split_ifs <;> omega)
    ha
  simpa [twoFormula, Bool.or_eq_true] using heq

/-- Row `3` of center `2` satisfies `tripodMexArray 2 3 a = a ^^^ 1` for all `a ≥ 24`. -/
theorem tripodMexArray_two_three {a : ℕ} (ha : 24 ≤ a) :
    tripodMexArray 2 3 a = a ^^^ 1 :=
  two_row_eq (d := 3) (by omega) (fun x _ ↦ add_twentyFour_xor_of_lt_eight (by omega) x) ha

/-- Row `4` of center `2` equals `tripodTwoRowFour a` (period `12`) for all `a ≥ 24`. -/
theorem tripodMexArray_two_four {a : ℕ} (ha : 24 ≤ a) :
    tripodMexArray 2 4 a = tripodTwoRowFour a :=
  two_row_eq (d := 4) (by omega) (fun x hx ↦ by
    simp only [twoFormula, tripodTwoRowFour, show (x + 24) % 12 = x % 12 by omega]
    split <;> omega) ha

/-- Row `5` of center `2` equals `tripodTwoRowFive a` (period `12`) for all `a ≥ 24`. -/
theorem tripodMexArray_two_five {a : ℕ} (ha : 24 ≤ a) :
    tripodMexArray 2 5 a = tripodTwoRowFive a :=
  two_row_eq (d := 5) (by omega) (fun x hx ↦ by
    simp only [twoFormula, tripodTwoRowFive, show (x + 24) % 12 = x % 12 by omega]
    split <;> omega) ha

/-- Row `6` of center `2` equals `tripodTwoRowSix a` (period `12`) for all `a ≥ 24`. -/
theorem tripodMexArray_two_six {a : ℕ} (ha : 24 ≤ a) :
    tripodMexArray 2 6 a = tripodTwoRowSix a :=
  two_row_eq (d := 6) (by omega) (fun x hx ↦ by
    simp only [twoFormula, tripodTwoRowSix, show (x + 24) % 12 = x % 12 by omega]
    split <;> omega) ha

/-- Row `7` of center `2` satisfies `tripodMexArray 2 7 a = a ^^^ 4` for all `a ≥ 24`. -/
theorem tripodMexArray_two_seven {a : ℕ} (ha : 24 ≤ a) :
    tripodMexArray 2 7 a = a ^^^ 4 :=
  two_row_eq (d := 7) (by omega) (fun x _ ↦ add_twentyFour_xor_of_lt_eight (by omega) x) ha

/-- Row `0` of center `5` satisfies `tripodMexArray 5 0 a = a` for all `a ≥ 6`. -/
theorem tripodMexArray_five_zero {a : ℕ} (ha : 6 ≤ a) :
    tripodMexArray 5 0 a = a := by
  simp [show 0 < a by omega, show a ≠ 5 by omega]

/-- Row `1` of center `5` satisfies `tripodMexArray 5 1 a = a ^^^ 1` for all `a : ℕ`. -/
theorem tripodMexArray_five_one (a : ℕ) :
    tripodMexArray 5 1 a = a ^^^ 1 := by
  rw [Nat.xor_comm]
  exact tripodMexArray_eq_xor_of_dvd_succ (m := 3) (j := 1) rfl (by omega) (by omega)
    (by omega) (by omega) a

/-- Row `2` of center `5` satisfies `tripodMexArray 5 2 a = if a % 2 = 0 then a - 1 else a + 1`
for all `a ≥ 24`. -/
theorem tripodMexArray_five_two {a : ℕ} (ha : 24 ≤ a) :
    tripodMexArray 5 2 a = if a % 2 = 0 then a - 1 else a + 1 :=
  five_row_eq (d := 2) (by omega)
    (fun x hx ↦ by simp only [fiveFormula, show (x + 24) % 2 = x % 2 by omega]; split_ifs <;> omega)
    ha

/-- Row `3` of center `5` satisfies `tripodMexArray 5 3 a = a ^^^ 2` for all `a ≥ 24`. -/
theorem tripodMexArray_five_three {a : ℕ} (ha : 24 ≤ a) :
    tripodMexArray 5 3 a = a ^^^ 2 :=
  five_row_eq (d := 3) (by omega) (fun x _ ↦ add_twentyFour_xor_of_lt_eight (by omega) x) ha

/-- Row `4` of center `5` satisfies `tripodMexArray 5 4 a = if a % 4 < 2 then a - 2 else a + 2`
for all `a ≥ 24`. -/
theorem tripodMexArray_five_four {a : ℕ} (ha : 24 ≤ a) :
    tripodMexArray 5 4 a = if a % 4 < 2 then a - 2 else a + 2 :=
  five_row_eq (d := 4) (by omega)
    (fun x hx ↦ by simp only [fiveFormula, show (x + 24) % 4 = x % 4 by omega]; split_ifs <;> omega)
    ha

/-- Row `5` of center `5` satisfies `tripodMexArray 5 5 a = if a % 6 < 3 then a - 3 else a + 3`
for all `a ≥ 24`. -/
theorem tripodMexArray_five_five {a : ℕ} (ha : 24 ≤ a) :
    tripodMexArray 5 5 a = if a % 6 < 3 then a - 3 else a + 3 :=
  five_row_eq (d := 5) (by omega)
    (fun x hx ↦ by simp only [fiveFormula, show (x + 24) % 6 = x % 6 by omega]; split_ifs <;> omega)
    ha

/-- Row `6` of center `5` satisfies `tripodMexArray 5 6 a = if a % 6 < 3 then a + 3 else a - 3`
for all `a ≥ 24`. -/
theorem tripodMexArray_five_six {a : ℕ} (ha : 24 ≤ a) :
    tripodMexArray 5 6 a = if a % 6 < 3 then a + 3 else a - 3 :=
  five_row_eq (d := 6) (by omega)
    (fun x hx ↦ by simp only [fiveFormula, show (x + 24) % 6 = x % 6 by omega]; split_ifs <;> omega)
    ha

/-- Row `7` of center `5` satisfies `tripodMexArray 5 7 a = a ^^^ 4` for all `a ≥ 24`. -/
theorem tripodMexArray_five_seven {a : ℕ} (ha : 24 ≤ a) :
    tripodMexArray 5 7 a = a ^^^ 4 :=
  five_row_eq (d := 7) (by omega) (fun x _ ↦ add_twentyFour_xor_of_lt_eight (by omega) x) ha

/-! ### Diagonal Band of Radius `4` and Shadow Equality of Centers `2` and `5` on `[8, ∞)²` -/

private def checkBandCols (g7 : List (List ℕ)) : Bool :=
  (List.range 48).all fun a ↦
    let vals := g7.map fun row ↦ row.getD a 0
    let band := (List.range 7).map fun i ↦ a - 3 + i
    (vals.all band.contains && band.all vals.contains) || decide (a < 24)

private def checkBandSevenWindow : List (List ℕ) → Bool
  | [r0, r1, r2, r3, r4, r5, r6, _] => checkBandCols [r0, r1, r2, r3, r4, r5, r6]
  | _ => false

private lemma grid_two_band_seven : checkBandSevenWindow (tripodMexGrid 2 8 48) = true := by
  decide

private lemma grid_five_band_seven : checkBandSevenWindow (tripodMexGrid 5 8 48) = true := by
  decide

private lemma checkBandSevenWindow_eq {g : List (List ℕ)}
    (h : checkBandSevenWindow g = true) :
    ∃ r0 r1 r2 r3 r4 r5 r6 r7,
      g = [r0, r1, r2, r3, r4, r5, r6, r7] ∧
      checkBandCols [r0, r1, r2, r3, r4, r5, r6] = true := by
  unfold checkBandSevenWindow at h
  split at h
  · rename_i r0 r1 r2 r3 r4 r5 r6 r7
    exact ⟨r0, r1, r2, r3, r4, r5, r6, r7, rfl, h⟩
  · contradiction

private lemma image_lt_seven_eq_band {c : ℕ}
    (hper : ∀ {d a : ℕ}, d < 8 → 24 ≤ a →
      tripodMexArray c d (a + 24) = tripodMexArray c d a + 24)
    (hwin : checkBandSevenWindow (tripodMexGrid c 8 48) = true) :
    ∀ {a : ℕ}, 24 ≤ a →
      (Finset.range 7).image (fun d ↦ tripodMexArray c d a) =
        (Finset.range 7).image (fun i ↦ a - 3 + i) := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha
    by_cases hlt : a < 48
    · obtain ⟨_, hspec⟩ := tripodMexGrid_spec c 8 48
      obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hg, hcols⟩ := checkBandSevenWindow_eq hwin
      simp only [checkBandCols, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hcols
      have hk : (∀ x ∈ [r0, r1, r2, r3, r4, r5, r6].map (fun row ↦ row.getD a 0),
          x ∈ (List.range 7).map (fun i ↦ a - 3 + i)) ∧
          ∀ x ∈ (List.range 7).map (fun i ↦ a - 3 + i),
          x ∈ [r0, r1, r2, r3, r4, r5, r6].map (fun row ↦ row.getD a 0) := by
        rcases hcols a hlt with hboth | hlt24
        · exact hboth
        · omega
      have hmap : [r0, r1, r2, r3, r4, r5, r6].map (fun row ↦ row.getD a 0) =
          (List.range 7).map (fun d ↦
            ([r0, r1, r2, r3, r4, r5, r6, r7].getD d []).getD a 0) := rfl
      rw [hmap] at hk
      have hvals : ∀ x, x ∈ (List.range 7).map (fun d ↦
          ([r0, r1, r2, r3, r4, r5, r6, r7].getD d []).getD a 0) ↔
          x ∈ (Finset.range 7).image (fun d ↦ tripodMexArray c d a) := by
        intro x
        simp only [List.mem_map, List.mem_range, Finset.mem_image, Finset.mem_range]
        refine ⟨fun ⟨d, hd, hdx⟩ ↦ ⟨d, hd, ?_⟩, fun ⟨d, hd, hdx⟩ ↦ ⟨d, hd, ?_⟩⟩
        · have hv := (hspec d (by omega)).2 a hlt
          rw [hg] at hv; exact hv.symm.trans hdx
        · have hv := (hspec d (by omega)).2 a hlt
          rw [hg] at hv; exact hv.trans hdx
      ext x
      rw [← hvals]
      simp only [Finset.mem_image, Finset.mem_range, List.mem_map, List.mem_range] at hk ⊢
      exact ⟨fun hx ↦ hk.1 x hx, fun hx ↦ hk.2 x hx⟩
    · have ha' : 24 ≤ a - 24 := by omega
      have h1 : (Finset.range 7).image (fun d ↦ tripodMexArray c d a) =
          ((Finset.range 7).image (fun d ↦ tripodMexArray c d (a - 24))).image (· + 24) := by
        ext y
        simp only [Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨d, hd, rfl⟩
          refine ⟨tripodMexArray c d (a - 24), ⟨d, hd, rfl⟩, ?_⟩
          have hstep := hper (d := d) (a := a - 24) (by omega) ha'
          rw [show a - 24 + 24 = a by omega] at hstep
          exact hstep.symm
        · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
          refine ⟨d, hd, ?_⟩
          have hstep := hper (d := d) (a := a - 24) (by omega) ha'
          rwa [show a - 24 + 24 = a by omega] at hstep
      rw [h1, ih (a - 24) (by omega) ha']
      ext y
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨a - 24 - 3 + i, ⟨i, hi, rfl⟩, by omega⟩

private lemma tripodMexArray_lt_iff_exists {c a b k : ℕ} (hc : 0 < c) :
    tripodMexArray c a b < k ↔ ∃ d < k, tripodMexArray c d a = b := by
  constructor
  · intro hlt
    exact ⟨tripodMexArray c a b, hlt,
      (tripodMexArray_eq_iff_cycle_two hc a b (tripodMexArray c a b)).mp rfl⟩
  · rintro ⟨d, hd, hda⟩
    have hab : tripodMexArray c a b = d := (tripodMexArray_eq_iff_cycle_two hc a b d).mpr hda
    omega

/-- Band of radius `4` for center `2`: for `a ≥ 24` and any `b : ℕ`,
`tripodMexArray 2 a b ≤ 6 ↔ a ≤ b + 3 ∧ b ≤ a + 3`. -/
theorem tripodMexArray_two_le_six_iff {a b : ℕ} (ha : 24 ≤ a) :
    tripodMexArray 2 a b ≤ 6 ↔ a ≤ b + 3 ∧ b ≤ a + 3 := by
  rw [← Nat.lt_succ_iff, tripodMexArray_lt_iff_exists (by omega : 0 < 2)]
  have himg := Finset.ext_iff.mp
    (image_lt_seven_eq_band tripodMexArray_two_add_twentyFour grid_two_band_seven ha) b
  simp only [Finset.mem_image, Finset.mem_range] at himg
  rw [himg]
  exact ⟨fun ⟨i, hi, hbi⟩ ↦ by omega, fun ⟨h1, h2⟩ ↦ ⟨b + 3 - a, by omega, by omega⟩⟩

/-- Band of radius `4` for center `5`: for `a ≥ 24` and any `b : ℕ`,
`tripodMexArray 5 a b ≤ 6 ↔ a ≤ b + 3 ∧ b ≤ a + 3`. -/
theorem tripodMexArray_five_le_six_iff {a b : ℕ} (ha : 24 ≤ a) :
    tripodMexArray 5 a b ≤ 6 ↔ a ≤ b + 3 ∧ b ≤ a + 3 := by
  rw [← Nat.lt_succ_iff, tripodMexArray_lt_iff_exists (by omega : 0 < 5)]
  have himg := Finset.ext_iff.mp
    (image_lt_seven_eq_band tripodMexArray_five_add_twentyFour grid_five_band_seven ha) b
  simp only [Finset.mem_image, Finset.mem_range] at himg
  rw [himg]
  exact ⟨fun ⟨i, hi, hbi⟩ ↦ by omega, fun ⟨h1, h2⟩ ↦ ⟨b + 3 - a, by omega, by omega⟩⟩

/-- Exact characterization of `tripodMexArray 2 a b < 8` for `a ≥ 24`. -/
theorem tripodMexArray_two_lt_eight_iff {a b : ℕ} (ha : 24 ≤ a) :
    tripodMexArray 2 a b < 8 ↔ (a ≤ b + 3 ∧ b ≤ a + 3) ∨ b = (a ^^^ 4) := by
  have hsplit : tripodMexArray 2 a b < 8 ↔
      tripodMexArray 2 a b ≤ 6 ∨ tripodMexArray 2 a b = 7 := by omega
  have h7 : tripodMexArray 2 a b = 7 ↔ b = (a ^^^ 4) := by
    rw [tripodMexArray_eq_iff_cycle_two (by omega : 0 < 2), tripodMexArray_two_seven ha, eq_comm]
  rw [hsplit, tripodMexArray_two_le_six_iff ha, h7]

/-- Exact characterization of `tripodMexArray 5 a b < 8` for `a ≥ 24`. -/
theorem tripodMexArray_five_lt_eight_iff {a b : ℕ} (ha : 24 ≤ a) :
    tripodMexArray 5 a b < 8 ↔ (a ≤ b + 3 ∧ b ≤ a + 3) ∨ b = (a ^^^ 4) := by
  have hsplit : tripodMexArray 5 a b < 8 ↔
      tripodMexArray 5 a b ≤ 6 ∨ tripodMexArray 5 a b = 7 := by omega
  have h7 : tripodMexArray 5 a b = 7 ↔ b = (a ^^^ 4) := by
    rw [tripodMexArray_eq_iff_cycle_two (by omega : 0 < 5), tripodMexArray_five_seven ha, eq_comm]
  rw [hsplit, tripodMexArray_five_le_six_iff ha, h7]

/-- For `a ≥ 28` and `d < 8`, both `tripodMexArray 2 d a ≥ 24` and `tripodMexArray 5 d a ≥ 24`. -/
theorem twentyFour_le_tripodMexArray_two_and_five {d a : ℕ} (hd : d < 8) (ha : 28 ≤ a) :
    24 ≤ tripodMexArray 2 d a ∧ 24 ≤ tripodMexArray 5 d a := by
  have hxor : 24 ≤ a ^^^ 4 := by
    have hbase : ∀ x ∈ List.range 24, 24 ≤ (28 + x) ^^^ 4 := by decide
    have hq : ∀ k : ℕ, 24 ≤ (28 + k) ^^^ 4 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        by_cases hk : k < 24
        · exact hbase k (List.mem_range.mpr hk)
        · have heq : 28 + k = (28 + (k - 24)) + 24 := by omega
          rw [heq, add_twentyFour_xor_of_lt_eight (by omega)]
          have := ih (k - 24) (by omega)
          omega
    simpa [Nat.add_sub_of_le ha] using hq (a - 28)
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hd) with hd7 | rfl
  · have h2 : tripodMexArray 2 a (tripodMexArray 2 d a) ≤ 6 := by
      have heq : tripodMexArray 2 a (tripodMexArray 2 d a) = d :=
        (tripodMexArray_eq_iff_cycle_two (by omega : 0 < 2) a _ d).mpr rfl
      omega
    have h5 : tripodMexArray 5 a (tripodMexArray 5 d a) ≤ 6 := by
      have heq : tripodMexArray 5 a (tripodMexArray 5 d a) = d :=
        (tripodMexArray_eq_iff_cycle_two (by omega : 0 < 5) a _ d).mpr rfl
      omega
    have hb2 := (tripodMexArray_two_le_six_iff (by omega)).mp h2
    have hb5 := (tripodMexArray_five_le_six_iff (by omega)).mp h5
    omega
  · rw [tripodMexArray_two_seven (by omega), tripodMexArray_five_seven (by omega)]
    exact ⟨hxor, hxor⟩

private def checkMidBoxShadow (g2 g5 : List (List ℕ)) : Bool :=
  (List.range 16).all fun k ↦
    let a := 8 + k
    let s2 := ((List.range 8).map fun d ↦ (g2.getD d []).getD a 0).filter (8 ≤ ·)
    let s5 := ((List.range 8).map fun d ↦ (g5.getD d []).getD a 0).filter (8 ≤ ·)
    s2.all s5.contains && s5.all s2.contains

private lemma grid_mid_box_shadow :
    checkMidBoxShadow (tripodMexGrid 2 8 24) (tripodMexGrid 5 8 24) = true := by
  decide

private lemma mem_mid_box_iff {c a b : ℕ} (ha : a < 24) (hb : 8 ≤ b) :
    b ∈ ((List.range 8).map fun d ↦
      ((tripodMexGrid c 8 24).getD d []).getD a 0).filter (8 ≤ ·) ↔
      ∃ d < 8, tripodMexArray c d a = b := by
  obtain ⟨_, hspec⟩ := tripodMexGrid_spec c 8 24
  simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨d, hd, hdb⟩, _⟩
    exact ⟨d, hd, ((hspec d hd).2 a ha).symm.trans hdb⟩
  · rintro ⟨d, hd, hdb⟩
    exact ⟨⟨d, hd, ((hspec d hd).2 a ha).trans hdb⟩, hb⟩

/-- Two-five shadow equivalence on `[8, ∞)²`: for all `a ≥ 8` and `b ≥ 8`,
`tripodMexArray 2 a b < 8 ↔ tripodMexArray 5 a b < 8`. -/
theorem tripodMexArray_two_lt_eight_iff_five {a b : ℕ} (ha : 8 ≤ a) (hb : 8 ≤ b) :
    tripodMexArray 2 a b < 8 ↔ tripodMexArray 5 a b < 8 := by
  by_cases ha24 : 24 ≤ a
  · rw [tripodMexArray_two_lt_eight_iff ha24, tripodMexArray_five_lt_eight_iff ha24]
  · by_cases hb24 : 24 ≤ b
    · rw [tripodMexArray_comm 2 a b, tripodMexArray_comm 5 a b,
        tripodMexArray_two_lt_eight_iff hb24, tripodMexArray_five_lt_eight_iff hb24]
    · rw [tripodMexArray_lt_iff_exists (by omega : 0 < 2),
        tripodMexArray_lt_iff_exists (by omega : 0 < 5),
        ← mem_mid_box_iff (by omega) hb, ← mem_mid_box_iff (by omega) hb]
      have hchk := grid_mid_box_shadow
      simp only [checkMidBoxShadow, List.all_eq_true, List.mem_range, Bool.and_eq_true,
        List.contains_eq_mem, decide_eq_true_eq] at hchk
      have hk := hchk (a - 8) (by omega)
      rw [show 8 + (a - 8) = a by omega] at hk
      exact ⟨fun h ↦ hk.1 b h, fun h ↦ hk.2 b h⟩

end Papers.arxiv_2401_07943
