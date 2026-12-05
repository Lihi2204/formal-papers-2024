module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Water Cells in Compositions of 1s and 2s", arXiv:2412.11528,
   https://arxiv.org/abs/2412.11528, DOI: https://doi.org/10.1080/00150517.2025.2513335.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11528.Diagonals

/-!
# Closed Form and Recurrences for Water-Cell Diagonals

This module completes Section 2.2 ("Water cell diagonals") of Hopkins and Tangboonduangjit
(`arXiv:2412.11528`) under standard Lean axioms, proving `\eqref{df}` (`Theorem dp`), verifying
`C_ie(4)`, `C_ie(5)`, and `Table dfbij` (`n = 5, 6`), and establishing the initial terms and
recurrences for `d(n)` with exact boundary corrections.

## Main declarations (in `Papers.arxiv_2412_11528`)

- `mkComp`, `blocks_mkComp`: `Composition m` list constructor and block API.
- `cieOddEquiv`, `cieEvenEquiv`: `C_ie(2m - 1) ≃ C(m) ⊕ (C(m) \ {(m)})` and
  `C_ie(2m) ≃ 2 C(m) ⊕ (C(m) \ {(m)})`.
- `cie_two_mul_sub_one`, `cie_two_mul`, `d_two_mul_sub_one`, `d_two_mul`, `d_closed_form`:
  closed-form formulas `\eqref{df}` for `n ≥ 1`.
- `cie_four`, `cie_five`, `cie_four_elements`, `cie_five_elements`, `table_dfbij_five`,
  `table_dfbij_six`: concrete counts, elements, and `Table dfbij` (`m = 3`) correspondences.
- `d_zero`, `d_initial_values`, `d_rec_two_step`, `d_linear_rec`, `d_linear_rec_int`,
  `d_two_ne_two_mul_d_zero_add_one`, `d_three_ne_linear_rec`: initial values, recurrences,
  and boundary counterexamples at `n = 2, 3`.

## Source correspondence

- `HopTang25.tex`, Section 2.2 (`lines 436–461, 472–487, 513–548`).

## Formalization Notes

- `HopTang25.tex:547` (`d(n) = 2 d(n - 2) + 1` for `n ≥ 2`): fails at `n = 2`
  (`d_two_ne_two_mul_d_zero_add_one`), holds for `n ≥ 3` (`d_rec_two_step`).
- `HopTang25.tex:546` (`d(n) = d(n - 1) + 2 d(n - 2) - 2 d(n - 3)` for `n ≥ 3`): fails at
  `n = 3` (`d_three_ne_linear_rec`), holds for `n ≥ 4` (`d_linear_rec`, `d_linear_rec_int`).
-/

public section

namespace Papers.arxiv_2412_11528

open Combinatorics

/-! ### 1. Composition Constructor and Generic List Helpers -/

/-- Constructor for `Composition m` from a list of positive parts summing to `m`. -/
@[expose] def mkComp {m : ℕ} (l : List ℕ) (hp : ∀ x ∈ l, 0 < x) (hs : l.sum = m) :
    Composition m :=
  ⟨l, fun {_} hx ↦ hp _ hx, hs⟩

/-- Block list of a composition constructed via `mkComp`. -/
@[simp]
theorem blocks_mkComp {m : ℕ} (l : List ℕ) (hp : ∀ x ∈ l, 0 < x) (hs : l.sum = m) :
    (mkComp l hp hs).blocks = l :=
  rfl

private lemma list_sum_map_two (xs : List ℕ) : (xs.map (2 * ·)).sum = 2 * xs.sum := by
  induction xs with
  | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private lemma list_sum_map_div_two {xs : List ℕ} (h : ∀ x ∈ xs, Even x) :
    2 * (xs.map (· / 2)).sum = xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases h x (by simp) with ⟨k, rfl⟩
    have ih' := ih (fun y hy ↦ h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons] at ih' ⊢; omega

private lemma list_map_div_two_two (xs : List ℕ) : (xs.map (2 * ·)).map (· / 2) = xs := by
  induction xs with | nil => rfl | cons _ _ ih => simp [ih]

private lemma list_map_two_div_two {xs : List ℕ} (h : ∀ x ∈ xs, Even x) :
    (xs.map (· / 2)).map (2 * ·) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases h x (by simp) with ⟨k, rfl⟩
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨by omega, ih (fun y hy ↦ h y (by simp [hy]))⟩

private lemma list_eq_singleton_of_length_eq_one {l : List ℕ} (h : l.length = 1) :
    ∃ a, l = [a] := by
  rcases l with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> [simp at h; exact ⟨a, rfl⟩; simp at h]

private lemma list_eq_cons_cons_of_two_le {l : List ℕ} (h : 2 ≤ l.length) :
    ∃ a x xs, l = a :: x :: xs := by
  rcases l with _ | ⟨a, _ | ⟨x, xs⟩⟩ <;> [simp at h; simp at h; exact ⟨a, x, xs, rfl⟩]

private lemma ne_single_iff_two_le_length {m : ℕ} (hm : 1 ≤ m) (c : Composition m) :
    c ≠ Composition.single m (by omega) ↔ 2 ≤ c.blocks.length := by
  have hpos : 1 ≤ c.blocks.length := c.length_pos_of_pos (by omega)
  constructor
  · intro hne; by_contra hlt
    obtain ⟨a, hc⟩ := list_eq_singleton_of_length_eq_one (by omega : c.blocks.length = 1)
    have ha : a = m := by simpa [hc] using c.blocks_sum
    subst ha; apply hne; ext1; simpa using hc
  · intro hlen heq
    have h := congrArg Composition.length heq
    simp only [Composition.length, Composition.single_blocks, List.length_singleton] at h; omega

private lemma internal_even_of_dropLast_even {l : List ℕ} (h : ∀ y ∈ l.dropLast, Even y) :
    ∀ i : Fin l.length, 0 < i.1 → i.1 + 1 < l.length → Even l[i] := by
  intro i _ hil; have hid : i.1 < l.dropLast.length := by rw [List.length_dropLast]; omega
  change Even l[i.1]; rw [← List.getElem_dropLast hid]; exact h _ (List.getElem_mem hid)

private lemma cie_odd_parity_sub_one {m : ℕ} (hm : 1 ≤ m) (c : CieSet (2 * m - 1))
    (hlen : 2 ≤ c.1.blocks.length) :
    Xor (Odd c.1.blocks[0]) (Odd c.1.blocks[c.1.blocks.length - 1]) := by
  let c' : CieSet (2 * (m - 1) + 1) :=
    ⟨⟨c.1.blocks, c.1.blocks_pos, by rw [c.1.blocks_sum]; omega⟩, c.2⟩
  simpa using cie_odd_parity c' hlen

private lemma cie_tail_even_of_last_even {n : ℕ} (c : CieSet n) (hpos : 1 ≤ c.1.blocks.length)
    (hlast : Even c.1.blocks[c.1.blocks.length - 1]) : ∀ x ∈ c.1.blocks.tail, Even x := by
  intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hj1 : j + 1 < c.1.blocks.length := by rw [List.length_tail] at hj; omega
  rw [List.getElem_tail]
  by_cases hlt : j + 2 < c.1.blocks.length
  · exact c.2 ⟨j + 1, hj1⟩ (Nat.succ_pos j) hlt
  · have heq : j + 1 = c.1.blocks.length - 1 := by omega
    simpa [heq] using hlast

private lemma cie_dropLast_even_of_first_even {n : ℕ} (c : CieSet n)
    (hpos : 1 ≤ c.1.blocks.length) (hfirst : Even c.1.blocks[0]) :
    ∀ x ∈ c.1.blocks.dropLast, Even x := by
  intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hj1 : j + 1 < c.1.blocks.length := by rw [List.length_dropLast] at hj; omega
  rw [List.getElem_dropLast hj]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact hfirst
  · exact c.2 ⟨j, by omega⟩ hj0 hj1

private lemma cie_dropLast_tail_even {n : ℕ} (c : CieSet n) (hlen : 2 ≤ c.1.blocks.length) :
    ∀ x ∈ c.1.blocks.dropLast.tail, Even x := by
  intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hj1 : j + 1 < c.1.blocks.dropLast.length := by rw [List.length_tail] at hj; omega
  have hjlen : j + 2 < c.1.blocks.length := by rw [List.length_dropLast] at hj1; omega
  rw [List.getElem_tail, List.getElem_dropLast hj1]
  exact c.2 ⟨j + 1, by omega⟩ (Nat.succ_pos j) hjlen

private lemma cie_tail_dropLast_even {a x : ℕ} {xs : List ℕ} {n : ℕ} (c : CieSet n)
    (hblk : c.1.blocks = a :: x :: xs) : ∀ w ∈ (x :: xs).dropLast, Even w := by
  intro w hw; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
  have hj1 : j + 1 < (a :: x :: xs).length := by
    rw [List.length_dropLast, List.length_cons] at hj; simp only [List.length_cons]; omega
  have hjlen : j + 2 < (a :: x :: xs).length := by
    rw [List.length_dropLast, List.length_cons] at hj; simp only [List.length_cons]; omega
  have hev := c.2 ⟨j + 1, by simpa [hblk] using hj1⟩
    (Nat.succ_pos j) (by simpa [hblk] using hjlen)
  rw [List.getElem_dropLast hj]; simpa [hblk] using hev

private lemma cie_all_even_of_first_even {m : ℕ} (hm : 1 ≤ m) (c : CieSet (2 * m))
    (hfirst : Even (c.1.blocks[0]'(c.1.length_pos_of_pos (by omega)))) :
    ∀ b ∈ c.1.blocks, Even b := by
  by_cases hlen : 2 ≤ c.1.blocks.length
  · rcases cie_even_parity c hlen with hall | ⟨hodd, _⟩
    · exact hall
    · exact absurd hfirst (Nat.not_even_iff_odd.mpr hodd)
  · have hpos : 1 ≤ c.1.blocks.length := c.1.length_pos_of_pos (by omega)
    obtain ⟨a, hl⟩ := list_eq_singleton_of_length_eq_one (by omega : c.1.blocks.length = 1)
    have ha : a = 2 * m := by simpa [hl] using c.1.blocks_sum
    intro b hb; rw [hl, List.mem_singleton] at hb; subst hb; rw [ha]; exact ⟨m, by omega⟩

private def mapInitLast (f g : ℕ → ℕ) : List ℕ → List ℕ
  | [] => [] | [b] => [g b] | x :: y :: ys => f x :: mapInitLast f g (y :: ys)

private lemma mapInitLast_length (f g : ℕ → ℕ) (l : List ℕ) :
    (mapInitLast f g l).length = l.length := by
  match l with
  | [] => rfl | [_] => rfl
  | _ :: y :: ys =>
    simp only [mapInitLast, List.length_cons]
    exact congrArg Nat.succ (mapInitLast_length f g (y :: ys))

private lemma mapInitLast_ne_nil (f g : ℕ → ℕ) {l : List ℕ} (hne : l ≠ []) :
    mapInitLast f g l ≠ [] := by
  rw [← List.length_pos_iff, mapInitLast_length]; exact List.length_pos_iff.mpr hne

private lemma mapInitLast_pos (f g : ℕ → ℕ) {l : List ℕ}
    (hf : ∀ x ∈ l.dropLast, 0 < f x) (hg : ∀ h : l ≠ [], 0 < g (l.getLast h)) :
    ∀ y ∈ mapInitLast f g l, 0 < y := by
  match l with
  | [] => simp [mapInitLast]
  | [b] =>
    intro y hy; simp only [mapInitLast, List.mem_singleton] at hy
    subst hy; exact hg (by simp)
  | x :: y :: ys =>
    intro z hz; simp only [mapInitLast, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hf x (by simp [List.dropLast_cons_of_ne_nil])
    · exact mapInitLast_pos f g (fun w hw ↦ hf w (by simp [List.dropLast_cons_of_ne_nil, hw]))
        (fun _ ↦ by simpa [List.getLast_cons] using hg (by simp)) z hz

private lemma mapInitLast_dropLast (f g : ℕ → ℕ) (l : List ℕ) :
    (mapInitLast f g l).dropLast = l.dropLast.map f := by
  match l with
  | [] => rfl | [_] => rfl
  | x :: y :: ys =>
    rw [mapInitLast, List.dropLast_cons_of_ne_nil (mapInitLast_ne_nil f g (by simp)),
      List.dropLast_cons_of_ne_nil (by simp), List.map_cons, mapInitLast_dropLast]

private lemma mapInitLast_getLast (f g : ℕ → ℕ) {l : List ℕ} (hne : l ≠ []) :
    (mapInitLast f g l).getLast (mapInitLast_ne_nil f g hne) = g (l.getLast hne) := by
  match l with
  | [] => exact absurd rfl hne | [_] => rfl
  | _ :: y :: ys =>
    simp only [mapInitLast]; rw [List.getLast_cons (mapInitLast_ne_nil f g (by simp)),
      List.getLast_cons (by simp), mapInitLast_getLast]

private lemma mapInitLast_comp_eq_self (f g f' g' : ℕ → ℕ) {l : List ℕ}
    (hf : ∀ x ∈ l.dropLast, f' (f x) = x)
    (hg : ∀ h : l ≠ [], g' (g (l.getLast h)) = l.getLast h) :
    mapInitLast f' g' (mapInitLast f g l) = l := by
  match l with
  | [] => rfl
  | [b] => simp only [mapInitLast, List.cons.injEq, and_true]; simpa using hg (by simp)
  | x :: y :: ys =>
    rcases hm : mapInitLast f g (y :: ys) with _ | ⟨z, zs⟩
    · exact absurd hm (mapInitLast_ne_nil f g (by simp))
    · have hrec := mapInitLast_comp_eq_self f g f' g' (l := y :: ys)
        (fun w hw ↦ hf w (by simp [List.dropLast_cons_of_ne_nil, hw]))
        (fun _ ↦ by simpa [List.getLast_cons] using hg (by simp))
      rw [hm] at hrec; simp only [mapInitLast, hm, hrec, List.cons.injEq, and_true]
      exact hf x (by simp [List.dropLast_cons_of_ne_nil])

private lemma mapInitLast_sum_double_sub {l : List ℕ} (hne : l ≠ []) (hl : ∀ x ∈ l, 0 < x) :
    (mapInitLast (2 * ·) (fun b ↦ 2 * b - 1) l).sum = 2 * l.sum - 1 := by
  match l with
  | [] => exact absurd rfl hne | [b] => simp [mapInitLast]
  | x :: y :: ys =>
    have hrec := mapInitLast_sum_double_sub (l := y :: ys) (by simp)
      (fun w hw ↦ hl w (by simp [hw]))
    have hy := hl y (by simp); have hys : 1 ≤ (y :: ys).sum := by simp only [List.sum_cons]; omega
    simp only [mapInitLast, List.sum_cons, hrec]; omega

private lemma mapInitLast_sum_double_add {l : List ℕ} (hne : l ≠ []) :
    (mapInitLast (2 * ·) (fun b ↦ 2 * b + 1) l).sum = 2 * l.sum + 1 := by
  match l with
  | [] => exact absurd rfl hne | [b] => simp [mapInitLast]
  | x :: y :: ys =>
    have hrec := mapInitLast_sum_double_add (l := y :: ys) (by simp)
    simp only [mapInitLast, List.sum_cons, hrec]; omega

private lemma mapInitLast_sum_halve_inc {l : List ℕ} (hne : l ≠ [])
    (hlast : Odd (l.getLast hne)) (hdrop : ∀ x ∈ l.dropLast, Even x) :
    2 * (mapInitLast (· / 2) (fun b ↦ (b + 1) / 2) l).sum = l.sum + 1 := by
  match l with
  | [] => exact absurd rfl hne
  | [b] => rcases hlast with ⟨k, rfl⟩; simp only [mapInitLast, List.sum_singleton]; omega
  | x :: y :: ys =>
    rcases hdrop x (by simp [List.dropLast_cons_of_ne_nil]) with ⟨k, rfl⟩
    have hrec := mapInitLast_sum_halve_inc (l := y :: ys) (by simp)
      (by simpa [List.getLast_cons] using hlast)
      (fun w hw ↦ hdrop w (by simp [List.dropLast_cons_of_ne_nil, hw]))
    simp only [mapInitLast, List.sum_cons] at hrec ⊢; omega

private lemma mapInitLast_sum_halve_dec {l : List ℕ} (hne : l ≠ [])
    (hlast : Odd (l.getLast hne)) (hdrop : ∀ x ∈ l.dropLast, Even x) :
    2 * (mapInitLast (· / 2) (fun b ↦ (b - 1) / 2) l).sum + 1 = l.sum := by
  match l with
  | [] => exact absurd rfl hne
  | [b] => rcases hlast with ⟨k, rfl⟩; simp only [mapInitLast, List.sum_singleton]; omega
  | x :: y :: ys =>
    rcases hdrop x (by simp [List.dropLast_cons_of_ne_nil]) with ⟨k, rfl⟩
    have hrec := mapInitLast_sum_halve_dec (l := y :: ys) (by simp)
      (by simpa [List.getLast_cons] using hlast)
      (fun w hw ↦ hdrop w (by simp [List.dropLast_cons_of_ne_nil, hw]))
    simp only [mapInitLast, List.sum_cons] at hrec ⊢; omega

/-! ### 2. First-Part Helpers and `cieOddEquiv` -/

private def doubleDecFirst : List ℕ → List ℕ
  | [] => [] | a :: xs => (2 * a - 1) :: xs.map (2 * ·)

private def incFirstHalve : List ℕ → List ℕ
  | [] => [] | a :: xs => ((a + 1) / 2) :: xs.map (· / 2)

private lemma doubleDecFirst_length (l : List ℕ) : (doubleDecFirst l).length = l.length := by
  cases l <;> simp [doubleDecFirst]

private lemma doubleDecFirst_pos {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) :
    ∀ y ∈ doubleDecFirst l, 0 < y := by
  rcases l with _ | ⟨a, xs⟩
  · simp [doubleDecFirst]
  · intro y hy; simp only [doubleDecFirst, List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | ⟨x, hx, rfl⟩
    · have := hl a (by simp); omega
    · have := hl x (by simp [hx]); omega

private lemma doubleDecFirst_sum {l : List ℕ} (hne : l ≠ []) (hl : ∀ x ∈ l, 0 < x) :
    (doubleDecFirst l).sum = 2 * l.sum - 1 := by
  rcases l with _ | ⟨a, xs⟩
  · exact absurd rfl hne
  · have := hl a (by simp); simp only [doubleDecFirst, List.sum_cons, list_sum_map_two]; omega

private lemma doubleDecFirst_head_mod {l : List ℕ} (hne : l ≠ []) (hl : ∀ x ∈ l, 0 < x) :
    (doubleDecFirst l)[0]'(by rw [doubleDecFirst_length]; exact List.length_pos_iff.mpr hne) % 2 =
      1 := by
  rcases l with _ | ⟨a, _⟩
  · exact absurd rfl hne
  · have := hl a (by simp); change (2 * a - 1) % 2 = 1; omega

private lemma doubleDecFirst_internal_even (l : List ℕ) :
    ∀ i : Fin (doubleDecFirst l).length, 0 < i.1 → i.1 + 1 < (doubleDecFirst l).length →
      Even (doubleDecFirst l)[i] := by
  rcases l with _ | ⟨a, xs⟩
  · intro ⟨_, hi⟩; simp [doubleDecFirst] at hi
  · intro ⟨i, hi⟩ hi0 _; rcases i with _ | j
    · simp at hi0
    · have hj : j < xs.length := by
        simp only [doubleDecFirst, List.length_cons, List.length_map] at hi; omega
      change Even ((doubleDecFirst (a :: xs))[j + 1]'hi)
      simp only [doubleDecFirst, List.getElem_cons_succ, List.getElem_map]
      exact ⟨xs[j], by omega⟩

private lemma incFirstHalve_pos {l : List ℕ} (hne : l ≠ [])
    (h0 : 0 < l[0]'(List.length_pos_iff.mpr hne)) (htail : ∀ x ∈ l.tail, Even x ∧ 0 < x) :
    ∀ y ∈ incFirstHalve l, 0 < y := by
  rcases l with _ | ⟨a, xs⟩
  · exact absurd rfl hne
  · intro y hy; simp only [incFirstHalve, List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | ⟨x, hx, rfl⟩
    · simp only [List.getElem_cons_zero] at h0; omega
    · obtain ⟨⟨_, rfl⟩, hxpos⟩ := htail x hx; omega

private lemma incFirstHalve_sum {l : List ℕ} (hne : l ≠ [])
    (h0 : Odd (l[0]'(List.length_pos_iff.mpr hne))) (htail : ∀ x ∈ l.tail, Even x) :
    2 * (incFirstHalve l).sum = l.sum + 1 := by
  rcases l with _ | ⟨a, xs⟩
  · exact absurd rfl hne
  · simp only [List.getElem_cons_zero] at h0; rcases h0 with ⟨k, rfl⟩
    have hxs := list_sum_map_div_two htail
    simp only [incFirstHalve, List.sum_cons, List.tail_cons] at hxs ⊢; omega

private lemma incFirstHalve_doubleDecFirst {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) :
    incFirstHalve (doubleDecFirst l) = l := by
  rcases l with _ | ⟨a, xs⟩
  · rfl
  · have := hl a (by simp); simp only [doubleDecFirst, incFirstHalve, List.cons.injEq]
    exact ⟨by omega, list_map_div_two_two xs⟩

private lemma doubleDecFirst_incFirstHalve {l : List ℕ} (hne : l ≠ [])
    (h0 : Odd (l[0]'(List.length_pos_iff.mpr hne))) (htail : ∀ x ∈ l.tail, Even x) :
    doubleDecFirst (incFirstHalve l) = l := by
  rcases l with _ | ⟨a, xs⟩
  · exact absurd rfl hne
  · simp only [List.getElem_cons_zero] at h0; rcases h0 with ⟨k, rfl⟩
    simp only [incFirstHalve, doubleDecFirst, List.cons.injEq]
    exact ⟨by omega, list_map_two_div_two htail⟩

private lemma odd_tail_even_of_head_mod {m : ℕ} (hm : 1 ≤ m) (c : CieSet (2 * m - 1))
    (hmod : (c.1.blocks[0]'(c.1.length_pos_of_pos (by omega))) % 2 = 1) :
    ∀ x ∈ c.1.blocks.tail, Even x := by
  have hpos : 1 ≤ c.1.blocks.length := c.1.length_pos_of_pos (by omega)
  by_cases hlen : 2 ≤ c.1.blocks.length
  · have hodd0 : Odd c.1.blocks[0] := Nat.odd_iff.mpr hmod
    have hnot : ¬ Odd c.1.blocks[c.1.blocks.length - 1] := by
      rcases cie_odd_parity_sub_one hm c hlen with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exact absurd hodd0 h2
    exact cie_tail_even_of_last_even c hpos (Nat.not_odd_iff_even.mp hnot)
  · obtain ⟨a, hl⟩ := list_eq_singleton_of_length_eq_one (by omega : c.1.blocks.length = 1)
    simp [hl]

private lemma odd_last_and_dropLast_of_head_mod_ne {m : ℕ} (hm : 1 ≤ m) (c : CieSet (2 * m - 1))
    (hmod : (c.1.blocks[0]'(c.1.length_pos_of_pos (by omega))) % 2 ≠ 1) :
    2 ≤ c.1.blocks.length ∧
      Odd (c.1.blocks.getLast (List.length_pos_iff.mp (c.1.length_pos_of_pos (by omega)))) ∧
      ∀ x ∈ c.1.blocks.dropLast, Even x := by
  have hpos : 1 ≤ c.1.blocks.length := c.1.length_pos_of_pos (by omega)
  have hne : c.1.blocks ≠ [] := List.length_pos_iff.mp hpos
  have hlen : 2 ≤ c.1.blocks.length := by
    by_contra hlt
    obtain ⟨a, hl⟩ := list_eq_singleton_of_length_eq_one (by omega : c.1.blocks.length = 1)
    have ha : a = 2 * m - 1 := by simpa [hl] using c.1.blocks_sum
    apply hmod; simp_rw [hl]; change a % 2 = 1; omega
  have hnot0 : ¬ Odd c.1.blocks[0] := fun h ↦ hmod (Nat.odd_iff.mp h)
  have hoddLast : Odd (c.1.blocks.getLast hne) := by
    rw [List.getLast_eq_getElem]
    rcases cie_odd_parity_sub_one hm c hlen with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 hnot0
    · exact h1
  exact ⟨hlen, hoddLast, cie_dropLast_even_of_first_even c hpos (Nat.not_odd_iff_even.mp hnot0)⟩

/-- Explicit bijection `C_ie(2m - 1) ≃ C(m) ⊕ (C(m) \ {(m)})` for `m ≥ 1` (`Theorem dp`). -/
def cieOddEquiv (m : ℕ) (hm : 1 ≤ m) :
    CieSet (2 * m - 1) ≃
      Composition m ⊕ {c : Composition m // c ≠ Composition.single m (by omega)} where
  toFun c :=
    have hlen_pos : 0 < c.1.blocks.length := c.1.length_pos_of_pos (by omega)
    have hne : c.1.blocks ≠ [] := List.length_pos_iff.mp hlen_pos
    if hmod : (c.1.blocks[0]'hlen_pos) % 2 = 1 then
      have htail := odd_tail_even_of_head_mod hm c hmod
      Sum.inl (mkComp (incFirstHalve c.1.blocks)
        (incFirstHalve_pos hne (c.1.blocks_pos (List.getElem_mem hlen_pos))
          (fun x hx ↦ ⟨htail x hx, c.1.blocks_pos (List.mem_of_mem_tail hx)⟩))
        (by have hs := incFirstHalve_sum hne (Nat.odd_iff.mpr hmod) htail
            rw [c.1.blocks_sum] at hs; omega))
    else
      have hinfo := odd_last_and_dropLast_of_head_mod_ne hm c hmod
      let c' : Composition m := mkComp (mapInitLast (· / 2) (fun b ↦ (b + 1) / 2) c.1.blocks)
        (mapInitLast_pos (· / 2) (fun b ↦ (b + 1) / 2)
          (fun x hx ↦ by
            obtain ⟨k, rfl⟩ := hinfo.2.2 x hx
            have hxpos := c.1.blocks_pos (List.mem_of_mem_dropLast hx); omega)
          (fun h ↦ by have hlpos := c.1.blocks_pos (List.getLast_mem h); omega))
        (by have hs := mapInitLast_sum_halve_inc hne hinfo.2.1 hinfo.2.2
            rw [c.1.blocks_sum] at hs; omega)
      Sum.inr ⟨c', (ne_single_iff_two_le_length hm c').mpr
        (by rw [blocks_mkComp, mapInitLast_length]; exact hinfo.1)⟩
  invFun
    | Sum.inl c =>
      have hne : c.blocks ≠ [] := List.length_pos_iff.mp (c.length_pos_of_pos (by omega))
      mkCie (doubleDecFirst c.blocks) (doubleDecFirst_pos (fun _ hx ↦ c.blocks_pos hx))
        (by rw [doubleDecFirst_sum hne (fun _ hx ↦ c.blocks_pos hx), c.blocks_sum])
        (doubleDecFirst_internal_even c.blocks)
    | Sum.inr ⟨c, _⟩ =>
      have hne : c.blocks ≠ [] := List.length_pos_iff.mp (c.length_pos_of_pos (by omega))
      have hev : ∀ y ∈ (mapInitLast (2 * ·) (fun b ↦ 2 * b - 1) c.blocks).dropLast, Even y := by
        rw [mapInitLast_dropLast]; intro y hy
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; exact ⟨x, by omega⟩
      mkCie (mapInitLast (2 * ·) (fun b ↦ 2 * b - 1) c.blocks)
        (mapInitLast_pos (2 * ·) (fun b ↦ 2 * b - 1)
          (fun x hx ↦ by have hxpos := c.blocks_pos (List.mem_of_mem_dropLast hx); omega)
          (fun h ↦ by have hlpos := c.blocks_pos (List.getLast_mem h); omega))
        (by rw [mapInitLast_sum_double_sub hne (fun _ hx ↦ c.blocks_pos hx), c.blocks_sum])
        (internal_even_of_dropLast_even hev)
  left_inv c := by
    have hlen_pos : 0 < c.1.blocks.length := c.1.length_pos_of_pos (by omega)
    have hne : c.1.blocks ≠ [] := List.length_pos_iff.mp hlen_pos
    dsimp only; split_ifs with hmod
    · apply Subtype.ext; ext1; exact doubleDecFirst_incFirstHalve hne (Nat.odd_iff.mpr hmod)
        (odd_tail_even_of_head_mod hm c hmod)
    · have hinfo := odd_last_and_dropLast_of_head_mod_ne hm c hmod
      apply Subtype.ext; ext1
      exact mapInitLast_comp_eq_self (· / 2) (fun b ↦ (b + 1) / 2) (2 * ·) (fun b ↦ 2 * b - 1)
        (fun x hx ↦ by rcases hinfo.2.2 x hx with ⟨k, rfl⟩; omega)
        (fun _ ↦ by rcases hinfo.2.1 with ⟨k, hk⟩; omega)
  right_inv
    | Sum.inl c => by
      have hne : c.blocks ≠ [] := List.length_pos_iff.mp (c.length_pos_of_pos (by omega))
      have hmod := doubleDecFirst_head_mod hne (fun _ hx ↦ c.blocks_pos hx)
      dsimp only; split_ifs with hcond
      · congr 1; ext1; exact incFirstHalve_doubleDecFirst (fun _ hx ↦ c.blocks_pos hx)
      · exact absurd (by simpa [blocks_mkCie] using hmod) hcond
    | Sum.inr ⟨c, hc⟩ => by
      obtain ⟨a, x, xs, hblk⟩ :=
        list_eq_cons_cons_of_two_le ((ne_single_iff_two_le_length hm c).mp hc)
      dsimp only; split_ifs with hcond
      · exfalso; simp only [blocks_mkCie, hblk, mapInitLast, List.getElem_cons_zero] at hcond
        omega
      · congr 1; apply Subtype.ext; ext1
        exact mapInitLast_comp_eq_self (2 * ·) (fun b ↦ 2 * b - 1) (· / 2) (fun b ↦ (b + 1) / 2)
          (fun _ _ ↦ by omega)
          (fun h ↦ by have hlpos := c.blocks_pos (List.getLast_mem h); omega)

/-! ### 3. Even-Case Operations and `cieEvenEquiv` -/

private def doubleDecFirstIncLast : List ℕ → List ℕ
  | a :: x :: xs => (2 * a - 1) :: mapInitLast (2 * ·) (2 * · + 1) (x :: xs) | l => l.map (2 * ·)

private def incFirstDecLastHalve : List ℕ → List ℕ
  | a :: x :: xs => ((a + 1) / 2) :: mapInitLast (· / 2) (fun b ↦ (b - 1) / 2) (x :: xs)
  | l => l.map (· / 2)

private lemma doubleDecFirstIncLast_pos {l : List ℕ} (hl : ∀ x ∈ l, 0 < x)
    (hlen : 2 ≤ l.length) : ∀ y ∈ doubleDecFirstIncLast l, 0 < y := by
  obtain ⟨a, x, xs, rfl⟩ := list_eq_cons_cons_of_two_le hlen
  intro z hz; simp only [doubleDecFirstIncLast, List.mem_cons] at hz
  rcases hz with rfl | hz
  · have := hl a (by simp); omega
  · exact mapInitLast_pos (2 * ·) (2 * · + 1)
      (fun w hw ↦ by have := hl w (by simp [List.mem_of_mem_dropLast hw]); omega)
      (fun _ ↦ by omega) z hz

private lemma doubleDecFirstIncLast_sum {l : List ℕ} (hl : ∀ x ∈ l, 0 < x)
    (hlen : 2 ≤ l.length) : (doubleDecFirstIncLast l).sum = 2 * l.sum := by
  obtain ⟨a, x, xs, rfl⟩ := list_eq_cons_cons_of_two_le hlen
  have := hl a (by simp); have hrec := mapInitLast_sum_double_add (l := x :: xs) (by simp)
  simp only [doubleDecFirstIncLast, List.sum_cons, hrec]; omega

private lemma doubleDecFirstIncLast_internal_even (l : List ℕ) :
    ∀ i : Fin (doubleDecFirstIncLast l).length, 0 < i.1 →
      i.1 + 1 < (doubleDecFirstIncLast l).length → Even (doubleDecFirstIncLast l)[i] := by
  rcases l with _ | ⟨a, _ | ⟨x, xs⟩⟩
  · intro ⟨_, hi⟩; simp [doubleDecFirstIncLast] at hi
  · intro ⟨_, _⟩ _ hil; simp [doubleDecFirstIncLast] at hil
  · intro ⟨i, hi⟩ hi0 hil; rcases i with _ | j
    · simp at hi0
    · change Even ((doubleDecFirstIncLast (a :: x :: xs))[j + 1]'hi)
      simp only [doubleDecFirstIncLast, List.length_cons, mapInitLast_length] at hi hil ⊢
      have hj : j < (mapInitLast (2 * ·) (2 * · + 1) (x :: xs)).dropLast.length := by
        rw [List.length_dropLast, mapInitLast_length]
        simp only [List.length_cons] at hil ⊢; omega
      have hmem : (mapInitLast (2 * ·) (2 * · + 1) (x :: xs)).dropLast[j]'hj ∈
          (x :: xs).dropLast.map (2 * ·) := by
        rw [← mapInitLast_dropLast]; exact List.getElem_mem hj
      obtain ⟨w, _, heq⟩ := List.mem_map.mp hmem
      rw [List.getElem_cons_succ, ← List.getElem_dropLast hj, ← heq]; exact ⟨w, by omega⟩

private lemma doubleDecFirstAppendOne_internal_even {l : List ℕ} (hne : l ≠ []) :
    ∀ i : Fin (doubleDecFirst l ++ [1]).length, 0 < i.1 →
      i.1 + 1 < (doubleDecFirst l ++ [1]).length → Even (doubleDecFirst l ++ [1])[i] := by
  rcases l with _ | ⟨a, xs⟩
  · exact absurd rfl hne
  · intro ⟨i, hi⟩ hi0 hil; rcases i with _ | j
    · simp at hi0
    · have hj : j < xs.length := by
        simp only [doubleDecFirst, List.length_append, List.length_cons, List.length_map,
          List.length_nil] at hil
        omega
      change Even ((doubleDecFirst (a :: xs) ++ [1])[j + 1]'hi); simp [doubleDecFirst, hj]

private lemma even_branch_odd_last {m : ℕ} (hm : 1 ≤ m) (c : CieSet (2 * m))
    (hmod0 : (c.1.blocks[0]'(c.1.length_pos_of_pos (by omega))) % 2 ≠ 0) :
    2 ≤ c.1.blocks.length ∧
      Odd (c.1.blocks[0]'(c.1.length_pos_of_pos (by omega))) ∧
      Odd (c.1.blocks.getLast (List.length_pos_iff.mp (c.1.length_pos_of_pos (by omega)))) := by
  have hpos : 1 ≤ c.1.blocks.length := c.1.length_pos_of_pos (by omega)
  have hnot0 : ¬ Even c.1.blocks[0] := fun h ↦ hmod0 (Nat.even_iff.mp h)
  have hlen : 2 ≤ c.1.blocks.length := by
    by_contra hlt
    obtain ⟨a, hl⟩ := list_eq_singleton_of_length_eq_one (by omega : c.1.blocks.length = 1)
    have ha : a = 2 * m := by simpa [hl] using c.1.blocks_sum
    apply hnot0; simp_rw [hl]; change Even a; rw [ha]; exact ⟨m, by omega⟩
  rcases cie_even_parity c hlen with hall | ⟨ho0, hol⟩
  · exact absurd (hall _ (List.getElem_mem hpos)) hnot0
  · exact ⟨hlen, ho0, by rwa [List.getLast_eq_getElem]⟩

private lemma incFirstDecLastHalve_pos {m a x : ℕ} {xs : List ℕ} (c : CieSet (2 * m))
    (hblk : c.1.blocks = a :: x :: xs) (ho : Odd ((x :: xs).getLast (by simp)))
    (hne1 : (x :: xs).getLast (by simp) ≠ 1) :
    ∀ y ∈ incFirstDecLastHalve c.1.blocks, 0 < y := by
  rw [hblk]; intro z hz; simp only [incFirstDecLastHalve, List.mem_cons] at hz
  rcases hz with rfl | hz
  · have ha : 0 < a := c.1.blocks_pos (by rw [hblk]; simp); omega
  · have hdrop := cie_tail_dropLast_even c hblk
    exact mapInitLast_pos (· / 2) (fun b ↦ (b - 1) / 2)
      (fun w hw ↦ by
        rcases hdrop w hw with ⟨k, rfl⟩
        have hwpos : 0 < k + k := c.1.blocks_pos
          (by rw [hblk]; exact List.mem_cons_of_mem a (List.mem_of_mem_dropLast hw))
        omega)
      (fun _ ↦ by rcases ho with ⟨k, hk⟩; omega) z hz

private lemma incFirstDecLastHalve_sum {m a x : ℕ} {xs : List ℕ} (c : CieSet (2 * m))
    (hblk : c.1.blocks = a :: x :: xs) (ho0 : Odd a) (hol : Odd ((x :: xs).getLast (by simp))) :
    (incFirstDecLastHalve c.1.blocks).sum = m := by
  rw [hblk]
  have hrec :=
    mapInitLast_sum_halve_dec (l := x :: xs) (by simp) hol (cie_tail_dropLast_even c hblk)
  have hcsum : a + (x :: xs).sum = 2 * m := by
    have hs := c.1.blocks_sum; rw [hblk, List.sum_cons] at hs; exact hs
  rcases ho0 with ⟨k, rfl⟩; simp only [incFirstDecLastHalve, List.sum_cons]; omega

/-- Explicit bijection `C_ie(2m) ≃ 2 C(m) ⊕ (C(m) \ {(m)})` for `m ≥ 1` (`Theorem dp`). -/
def cieEvenEquiv (m : ℕ) (hm : 1 ≤ m) :
    CieSet (2 * m) ≃
      Composition m ⊕ Composition m ⊕ {c : Composition m // c ≠ Composition.single m (by omega)}
    where
  toFun c :=
    have hlen_pos : 0 < c.1.blocks.length := c.1.length_pos_of_pos (by omega)
    have hne : c.1.blocks ≠ [] := List.length_pos_iff.mp hlen_pos
    if hmod0 : (c.1.blocks[0]'hlen_pos) % 2 = 0 then
      have hall := cie_all_even_of_first_even hm c (Nat.even_iff.mpr hmod0)
      Sum.inl (mkComp (c.1.blocks.map (· / 2))
        (fun y hy ↦ by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; obtain ⟨k, rfl⟩ := hall x hx
          have hxpos := c.1.blocks_pos hx; omega)
        (by have hs := list_sum_map_div_two hall; rw [c.1.blocks_sum] at hs; omega))
    else if hlast1 : c.1.blocks.getLast hne = 1 then
      have hinfo := even_branch_odd_last hm c hmod0
      have hdrop_ne : c.1.blocks.dropLast ≠ [] := by
        rw [← List.length_pos_iff, List.length_dropLast]; omega
      have hdrop_sum : c.1.blocks.dropLast.sum = 2 * m - 1 := by
        have hsum := congrArg List.sum (List.dropLast_append_getLast hne)
        rw [List.sum_append, List.sum_singleton, hlast1, c.1.blocks_sum] at hsum; omega
      have hdrop_0 : c.1.blocks.dropLast[0]'(List.length_pos_iff.mpr hdrop_ne) =
          c.1.blocks[0]'hlen_pos := List.getElem_dropLast _
      have htail := cie_dropLast_tail_even c hinfo.1
      Sum.inr (Sum.inl (mkComp (incFirstHalve c.1.blocks.dropLast)
        (incFirstHalve_pos hdrop_ne
          (c.1.blocks_pos (List.mem_of_mem_dropLast (List.getElem_mem _)))
          (fun x hx ↦ ⟨htail x hx,
            c.1.blocks_pos (List.mem_of_mem_dropLast (List.mem_of_mem_tail hx))⟩))
        (by have hs := incFirstHalve_sum hdrop_ne (by rw [hdrop_0]; exact hinfo.2.1) htail
            rw [hdrop_sum] at hs; omega)))
    else
      have hinfo := even_branch_odd_last hm c hmod0
      have hpos : ∀ y ∈ incFirstDecLastHalve c.1.blocks, 0 < y := by
        obtain ⟨a, x, xs, hblk⟩ := list_eq_cons_cons_of_two_le hinfo.1
        simpa [hblk] using incFirstDecLastHalve_pos c hblk
          (by simpa [hblk, List.getLast_cons] using hinfo.2.2)
          (by simpa [hblk, List.getLast_cons] using hlast1)
      have hsum : (incFirstDecLastHalve c.1.blocks).sum = m := by
        obtain ⟨a, x, xs, hblk⟩ := list_eq_cons_cons_of_two_le hinfo.1
        simpa [hblk] using incFirstDecLastHalve_sum c hblk
          (by simpa [hblk] using hinfo.2.1)
          (by simpa [hblk, List.getLast_cons] using hinfo.2.2)
      let c' : Composition m := mkComp (incFirstDecLastHalve c.1.blocks) hpos hsum
      have hc' : c' ≠ Composition.single m (by omega) :=
        (ne_single_iff_two_le_length hm c').mpr (by
          obtain ⟨a, x, xs, hblk⟩ := list_eq_cons_cons_of_two_le hinfo.1
          rw [blocks_mkComp, hblk]
          simp only [incFirstDecLastHalve, List.length_cons, mapInitLast_length]; omega)
      Sum.inr (Sum.inr ⟨c', hc'⟩)
  invFun
    | Sum.inl c =>
      mkCie (c.blocks.map (2 * ·))
        (fun y hy ↦ by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; have := c.blocks_pos hx; omega)
        (by rw [list_sum_map_two, c.blocks_sum])
        (fun ⟨i, hi⟩ _ _ ↦ by
          change Even ((c.blocks.map (2 * ·))[i]'hi)
          rw [List.getElem_map]; exact ⟨c.blocks[i]'(by simpa using hi), by omega⟩)
    | Sum.inr (Sum.inl c) =>
      have hne : c.blocks ≠ [] := List.length_pos_iff.mp (c.length_pos_of_pos (by omega))
      mkCie (doubleDecFirst c.blocks ++ [1])
        (fun y hy ↦ by
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact doubleDecFirst_pos (fun _ hx ↦ c.blocks_pos hx) y hy
          · omega)
        (by rw [List.sum_append, List.sum_singleton,
              doubleDecFirst_sum hne (fun _ hx ↦ c.blocks_pos hx), c.blocks_sum]; omega)
        (doubleDecFirstAppendOne_internal_even hne)
    | Sum.inr (Sum.inr ⟨c, hc⟩) =>
      have hlen : 2 ≤ c.blocks.length := (ne_single_iff_two_le_length hm c).mp hc
      mkCie (doubleDecFirstIncLast c.blocks)
        (doubleDecFirstIncLast_pos (fun _ hx ↦ c.blocks_pos hx) hlen)
        (by rw [doubleDecFirstIncLast_sum (fun _ hx ↦ c.blocks_pos hx) hlen, c.blocks_sum])
        (doubleDecFirstIncLast_internal_even c.blocks)
  left_inv c := by
    have hlen_pos : 0 < c.1.blocks.length := c.1.length_pos_of_pos (by omega)
    have hne : c.1.blocks ≠ [] := List.length_pos_iff.mp hlen_pos
    dsimp only; split_ifs with hmod0 hlast1
    · apply Subtype.ext; ext1
      exact list_map_two_div_two (cie_all_even_of_first_even hm c (Nat.even_iff.mpr hmod0))
    · have hinfo := even_branch_odd_last hm c hmod0
      have hdrop_ne : c.1.blocks.dropLast ≠ [] := by
        rw [← List.length_pos_iff, List.length_dropLast]; omega
      have hdrop_0 : c.1.blocks.dropLast[0]'(List.length_pos_iff.mpr hdrop_ne) =
          c.1.blocks[0]'hlen_pos := List.getElem_dropLast _
      apply Subtype.ext; ext1
      rw [blocks_mkCie, blocks_mkComp, doubleDecFirst_incFirstHalve hdrop_ne
        (by rw [hdrop_0]; exact hinfo.2.1) (cie_dropLast_tail_even c hinfo.1)]
      simpa [hlast1] using List.dropLast_append_getLast hne
    · have hinfo := even_branch_odd_last hm c hmod0
      apply Subtype.ext; ext1; rw [blocks_mkCie, blocks_mkComp]
      obtain ⟨a, x, xs, hblk⟩ := list_eq_cons_cons_of_two_le hinfo.1
      rw [hblk]
      rcases hdl : mapInitLast (· / 2) (fun b ↦ (b - 1) / 2) (x :: xs) with _ | ⟨y, ys⟩
      · exact absurd hdl (mapInitLast_ne_nil _ _ (by simp))
      · have ho0 : Odd a := by simpa [hblk] using hinfo.2.1
        have hol : Odd ((x :: xs).getLast (by simp)) := by
          simpa [hblk, List.getLast_cons] using hinfo.2.2
        have hdrop := cie_tail_dropLast_even c hblk
        have hinc : mapInitLast (2 * ·) (2 * · + 1) (y :: ys) = x :: xs := by
          rw [← hdl]
          exact mapInitLast_comp_eq_self (· / 2) (fun b ↦ (b - 1) / 2) (2 * ·) (2 * · + 1)
            (fun w hw ↦ by rcases hdrop w hw with ⟨k, rfl⟩; omega)
            (fun _ ↦ by rcases hol with ⟨k, hk⟩; omega)
        rcases ho0 with ⟨k, hk⟩
        simp only [incFirstDecLastHalve, hdl, doubleDecFirstIncLast, List.cons.injEq]
        exact ⟨by omega, hinc⟩
  right_inv
    | Sum.inl c => by
      dsimp only; split_ifs with h0
      · congr 1; ext1; exact list_map_div_two_two c.blocks
      · exact absurd (by simp) h0
      · exact absurd (by simp) h0
    | Sum.inr (Sum.inl c) => by
      have hlen_pos : 0 < c.blocks.length := c.length_pos_of_pos (by omega)
      have hne : c.blocks ≠ [] := List.length_pos_iff.mp hlen_pos
      have hmod1 : (doubleDecFirst c.blocks ++ [1])[0]'(by simp) % 2 = 1 := by
        rw [List.getElem_append_left (by rw [doubleDecFirst_length]; exact hlen_pos)]
        exact doubleDecFirst_head_mod hne (fun _ hx ↦ c.blocks_pos hx)
      dsimp only; split_ifs with h0 h1
      · simp only [blocks_mkCie] at h0; omega
      · congr 1; congr 1; ext1; simp only [blocks_mkComp, blocks_mkCie, List.dropLast_concat]
        exact incFirstHalve_doubleDecFirst (fun _ hx ↦ c.blocks_pos hx)
      · exact absurd (by simp) h1
    | Sum.inr (Sum.inr ⟨c, hc⟩) => by
      obtain ⟨a, x, ys, hblk⟩ :=
        list_eq_cons_cons_of_two_le ((ne_single_iff_two_le_length hm c).mp hc)
      have ha : 0 < a := c.blocks_pos (by rw [hblk]; simp)
      have hne := mapInitLast_ne_nil (2 * ·) (2 * · + 1) (by simp : x :: ys ≠ [])
      dsimp only; split_ifs with h0 h1
      · simp only [blocks_mkCie, hblk, doubleDecFirstIncLast, List.getElem_cons_zero] at h0
        omega
      · simp only [blocks_mkCie, hblk, doubleDecFirstIncLast] at h1
        rw [List.getLast_cons hne, mapInitLast_getLast _ _ (by simp)] at h1
        have hlpos : 0 < (x :: ys).getLast (by simp) := c.blocks_pos
          (by rw [hblk]; exact List.mem_cons_of_mem a (List.getLast_mem (by simp : x :: ys ≠ [])))
        omega
      · congr 1; congr 1; apply Subtype.ext; ext1
        rcases hinc : mapInitLast (2 * ·) (2 * · + 1) (x :: ys) with _ | ⟨z, zs⟩
        · exact absurd hinc hne
        · have hdec : mapInitLast (· / 2) (fun b ↦ (b - 1) / 2) (z :: zs) = x :: ys := by
            rw [← hinc]; exact mapInitLast_comp_eq_self (2 * ·) (2 * · + 1) (· / 2)
              (fun b ↦ (b - 1) / 2) (fun _ _ ↦ by omega) (fun _ ↦ by omega)
          simp only [blocks_mkComp, blocks_mkCie, doubleDecFirstIncLast, hinc,
            incFirstDecLastHalve, hdec, hblk, List.cons.injEq, and_true]; omega

/-! ### 4. Closed-Form Enumeration `\eqref{df}` and Concrete Examples -/

private lemma card_ne_composition {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card {c : Composition m // c ≠ Composition.single m (by omega)} =
      2 ^ (m - 1) - 1 := by
  let s := Composition.single m (by omega)
  have e : {c : Composition m // c ≠ s} ⊕ Unit ≃ Composition m :=
    { toFun := Sum.elim Subtype.val (fun _ ↦ s)
      invFun := fun c ↦ if h : c = s then Sum.inr () else Sum.inl ⟨c, h⟩
      left_inv := by
        rintro (⟨c, hc⟩ | ⟨⟩) <;> dsimp <;> split_ifs with h
        · exact absurd h hc
        · rfl
        · rfl
        · exact absurd rfl h
      right_inv := fun c ↦ by by_cases h : c = s <;> simp [h] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_unit, composition_card m] at hcard
  have hge : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
  change Fintype.card {c : Composition m // c ≠ s} = _; omega

/-- Closed-form count of internal-even compositions of odd `n = 2m - 1` (`m ≥ 1`):
`c_ie(2m - 1) = 2^m - 1` (`Theorem dp`). -/
theorem cie_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) : cie (2 * m - 1) = 2 ^ m - 1 := by
  rw [cie_def, Fintype.card_congr (cieOddEquiv m hm), Fintype.card_sum, composition_card m,
    card_ne_composition hm]
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hge : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by omega); omega

/-- Closed-form count of internal-even compositions of even `n = 2m` (`m ≥ 1`):
`c_ie(2m) = 3 * 2^(m - 1) - 1` (`Theorem dp`). -/
theorem cie_two_mul {m : ℕ} (hm : 1 ≤ m) : cie (2 * m) = 3 * 2 ^ (m - 1) - 1 := by
  rw [cie_def, Fintype.card_congr (cieEvenEquiv m hm), Fintype.card_sum, Fintype.card_sum,
    composition_card m, card_ne_composition hm]
  have hge : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by omega); omega

/-- Closed-form diagonal sum for odd `n = 2m - 1` (`m ≥ 1`): `d(2m - 1) = 2^m - 1`. -/
theorem d_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) : d (2 * m - 1) = 2 ^ m - 1 := by
  rw [d_eq_cie, cie_two_mul_sub_one hm]

/-- Closed-form diagonal sum for even `n = 2m` (`m ≥ 1`): `d(2m) = 3 * 2^(m - 1) - 1`. -/
theorem d_two_mul {m : ℕ} (hm : 1 ≤ m) : d (2 * m) = 3 * 2 ^ (m - 1) - 1 := by
  rw [d_eq_cie, cie_two_mul hm]

/-- Closed-form formula for the diagonal sums `d(n)` (`n ≥ 1`) in `Theorem dp` (`\eqref{df}`). -/
theorem d_closed_form {n : ℕ} (hn : 1 ≤ n) :
    d n = if n % 2 = 1 then 2 ^ ((n + 1) / 2) - 1 else 3 * 2 ^ (n / 2 - 1) - 1 := by
  split_ifs with hodd
  · have hm : 1 ≤ (n + 1) / 2 := by omega
    have h2 : 2 * ((n + 1) / 2) - 1 = n := by omega
    rw [← h2, d_two_mul_sub_one hm]; congr 2; omega
  · have hm : 1 ≤ n / 2 := by omega
    have h2 : 2 * (n / 2) = n := by omega
    rw [← h2, d_two_mul hm]; congr 3; omega

/-- Concrete count `c_ie(4) = 5` from the running examples of `C_ie(n)`. -/
theorem cie_four : cie 4 = 5 := by simpa using cie_two_mul (m := 2) (by decide)

/-- Concrete count `c_ie(5) = 7` from the running examples of `C_ie(n)`. -/
theorem cie_five : cie 5 = 7 := by simpa using cie_two_mul_sub_one (m := 3) (by decide)

/-- Exact characterization of `C_ie(4) = {(4), (3, 1), (2, 2), (1, 3), (1, 2, 1)}`. -/
theorem cie_four_elements (c : CieSet 4) :
    c.1.blocks ∈ [[4], [3, 1], [2, 2], [1, 3], [1, 2, 1]] := by
  let s : Finset (CieSet 4) :=
    { mkCie [4] (by decide) (by decide) (by decide),
      mkCie [3, 1] (by decide) (by decide) (by decide),
      mkCie [2, 2] (by decide) (by decide) (by decide),
      mkCie [1, 3] (by decide) (by decide) (by decide),
      mkCie [1, 2, 1] (by decide) (by decide) (by decide) }
  have huniv : s = Finset.univ :=
    Finset.eq_univ_of_card s (by rw [show s.card = 5 by decide, ← cie_def, cie_four])
  have hmem : c ∈ s := huniv ▸ Finset.mem_univ c
  simp only [s, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact characterization of
`C_ie(5) = {(5), (4, 1), (3, 2), (2, 3), (2, 2, 1), (1, 4), (1, 2, 2)}`. -/
theorem cie_five_elements (c : CieSet 5) :
    c.1.blocks ∈ [[5], [4, 1], [3, 2], [2, 3], [2, 2, 1], [1, 4], [1, 2, 2]] := by
  let s : Finset (CieSet 5) :=
    { mkCie [5] (by decide) (by decide) (by decide),
      mkCie [4, 1] (by decide) (by decide) (by decide),
      mkCie [3, 2] (by decide) (by decide) (by decide),
      mkCie [2, 3] (by decide) (by decide) (by decide),
      mkCie [2, 2, 1] (by decide) (by decide) (by decide),
      mkCie [1, 4] (by decide) (by decide) (by decide),
      mkCie [1, 2, 2] (by decide) (by decide) (by decide) }
  have huniv : s = Finset.univ :=
    Finset.eq_univ_of_card s (by rw [show s.card = 7 by decide, ← cie_def, cie_five])
  have hmem : c ∈ s := huniv ▸ Finset.mem_univ c
  simp only [s, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### 5. Verification of `Table dfbij` (`n = 5, 6`, `m = 3`) -/

/-- Concrete verification of all `7` correspondences in the `n = 5` (`m = 3`) half of
`Table dfbij`. -/
theorem table_dfbij_five :
    let e := (cieOddEquiv 3 (by decide)).symm
    (e (Sum.inl (mkComp [3] (by decide) (by decide)))).1.blocks = [5] ∧
    (e (Sum.inl (mkComp [2, 1] (by decide) (by decide)))).1.blocks = [3, 2] ∧
    (e (Sum.inl (mkComp [1, 2] (by decide) (by decide)))).1.blocks = [1, 4] ∧
    (e (Sum.inl (mkComp [1, 1, 1] (by decide) (by decide)))).1.blocks = [1, 2, 2] ∧
    (e (Sum.inr ⟨mkComp [2, 1] (by decide) (by decide), by decide⟩)).1.blocks = [4, 1] ∧
    (e (Sum.inr ⟨mkComp [1, 2] (by decide) (by decide), by decide⟩)).1.blocks = [2, 3] ∧
    (e (Sum.inr ⟨mkComp [1, 1, 1] (by decide) (by decide), by decide⟩)).1.blocks = [2, 2, 1] := by
  decide

/-- Concrete verification of all `11` correspondences in the `n = 6` (`m = 3`) half of
`Table dfbij`. -/
theorem table_dfbij_six :
    let e := (cieEvenEquiv 3 (by decide)).symm
    (e (Sum.inl (mkComp [3] (by decide) (by decide)))).1.blocks = [6] ∧
    (e (Sum.inl (mkComp [2, 1] (by decide) (by decide)))).1.blocks = [4, 2] ∧
    (e (Sum.inl (mkComp [1, 2] (by decide) (by decide)))).1.blocks = [2, 4] ∧
    (e (Sum.inl (mkComp [1, 1, 1] (by decide) (by decide)))).1.blocks = [2, 2, 2] ∧
    (e (Sum.inr (Sum.inl (mkComp [3] (by decide) (by decide))))).1.blocks = [5, 1] ∧
    (e (Sum.inr (Sum.inl (mkComp [2, 1] (by decide) (by decide))))).1.blocks = [3, 2, 1] ∧
    (e (Sum.inr (Sum.inl (mkComp [1, 2] (by decide) (by decide))))).1.blocks = [1, 4, 1] ∧
    (e (Sum.inr (Sum.inl (mkComp [1, 1, 1] (by decide) (by decide))))).1.blocks = [1, 2, 2, 1] ∧
    (e (Sum.inr (Sum.inr ⟨mkComp [2, 1] (by decide) (by decide), by decide⟩))).1.blocks = [3, 3] ∧
    (e (Sum.inr (Sum.inr ⟨mkComp [1, 2] (by decide) (by decide), by decide⟩))).1.blocks = [1, 5] ∧
    (e (Sum.inr (Sum.inr ⟨mkComp [1, 1, 1] (by decide) (by decide), by decide⟩))).1.blocks =
      [1, 2, 3] := by
  decide

/-! ### 6. Initial Terms, Recurrences, and Boundary Errata for `d(n)` -/

/-- Base value `d(0) = 1`, counting the empty composition. -/
theorem d_zero : d 0 = 1 := by
  rw [d_eq_cie, cie_def, Fintype.card_eq_one_iff]
  refine ⟨mkCie [] (by simp) rfl (fun i _ _ ↦ absurd i.2 (by simp)), fun c ↦ ?_⟩
  apply Subtype.ext; ext1; exact c.1.blocks_eq_nil.mpr rfl

/-- The first ten diagonal sums `d(0), ..., d(9)` match `1, 1, 2, 3, 5, 7, 11, 15, 23, 31`. -/
theorem d_initial_values :
    [d 0, d 1, d 2, d 3, d 4, d 5, d 6, d 7, d 8, d 9] = [1, 1, 2, 3, 5, 7, 11, 15, 23, 31] := by
  rw [d_zero]; (iterate 9 rw [d_closed_form]) <;> decide

/-- Two-step recurrence `d(n) = 2 d(n - 2) + 1`, valid for all `n ≥ 3` (sharp bound correcting the
`n ≥ 2` claim in `HopTang25.tex`). -/
theorem d_rec_two_step {n : ℕ} (hn : 3 ≤ n) : d n = 2 * d (n - 2) + 1 := by
  rw [d_closed_form (by omega), d_closed_form (by omega), show (n - 2) % 2 = n % 2 by omega]
  split_ifs with hodd
  · rw [show (n + 1) / 2 = (n - 2 + 1) / 2 + 1 by omega, pow_succ']
    have := Nat.one_le_pow ((n - 2 + 1) / 2) 2 (by omega); omega
  · rw [show n / 2 - 1 = ((n - 2) / 2 - 1) + 1 by omega, pow_succ']
    have := Nat.one_le_pow ((n - 2) / 2 - 1) 2 (by omega); omega

/-- Boundary counterexample at `n = 2` for the two-step recurrence:
`d(2) = 2 ≠ 3 = 2 d(0) + 1`. -/
theorem d_two_ne_two_mul_d_zero_add_one : d 2 ≠ 2 * d 0 + 1 := by
  have h2 : d 2 = 2 := by simpa using d_two_mul (m := 1) (by decide)
  rw [h2, d_zero]; decide

/-- Linear recurrence `d(n) + 2 d(n - 3) = d(n - 1) + 2 d(n - 2)` in `ℕ`, valid for all `n ≥ 4`
(sharp bound correcting the `n ≥ 3` claim in `HopTang25.tex`). -/
theorem d_linear_rec {n : ℕ} (hn : 4 ≤ n) : d n + 2 * d (n - 3) = d (n - 1) + 2 * d (n - 2) := by
  have h1 := d_rec_two_step (n := n) (by omega)
  have h2 := d_rec_two_step (n := n - 1) (by omega)
  rw [show n - 1 - 2 = n - 3 by omega] at h2; omega

/-- Signed linear recurrence `d(n) = d(n - 1) + 2 d(n - 2) - 2 d(n - 3)` in `ℤ`, valid for all
`n ≥ 4`. -/
theorem d_linear_rec_int {n : ℕ} (hn : 4 ≤ n) :
    (d n : ℤ) = d (n - 1) + 2 * d (n - 2) - 2 * d (n - 3) := by
  have h := d_linear_rec hn; omega

/-- Boundary counterexample at `n = 3` for the linear recurrence:
`d(3) = 3 ≠ 2 = d(2) + 2 d(1) - 2 d(0)`. -/
theorem d_three_ne_linear_rec : (d 3 : ℤ) ≠ d 2 + 2 * d 1 - 2 * d 0 := by
  rw [d_closed_form (by omega), d_closed_form (by omega), d_closed_form (by omega), d_zero]
  decide

end Papers.arxiv_2412_11528
