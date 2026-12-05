module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Schnoebelen, Isa Vialard, "On the
   piecewise complexity of words", arXiv:2412.16560, https://arxiv.org/abs/2412.16560. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16560.ComplexityBounds

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Piecewise Complexity of Binary Words: `h = ρ + 1`, Block Formula, and `1,1`-Reduction

Formalization of Section 5 (`sec-binary`, first part) and Appendices A.1–A.2 of Philippe
Schnoebelen and Isa Vialard, "On the piecewise complexity of words" (`arXiv:2412.16560`).

## Main definitions

* `altBlocks`: binary word `a^{n₁} b^{n₂} ⋯` built from a starting letter and block lengths.
* `cumBlockLen`: cumulative block length `λ_i = n₁ + ⋯ + n_i`.
* `flipWord`: letter-swapping involution `w ↦ w̃` on a binary alphabet.
* `runLengths`: sequence of maximal alternating block lengths of a binary word.

## Main results

* `piecewiseComplexity_eq_minimalityIndex_add_one_of_card_eq_two` (Theorem `thm-h-m-2letter`):
  for `|A| = 2`, `h(u) = ρ(u) + 1`.
* `getElem_rVector_altBlocks` (Appendix Lemma `eq-rix`) and `getElem_lVector_altBlocks` (`eq-lix`).
* `minimalityIndex_altBlocks` (Lemma `lem-h-binary-ni>=2`, Eq. `eq-rho-altab`).
* `getElem_rVector_u11v_shift` (Appendix Lemma A.2) and `minimalityIndex_insert_ab`
  (Lemma `lem-h-binary-u11v`).
-/

public section

namespace Papers.arxiv_2412_16560

universe u

section TheoremHM2Letter

variable {A : Type u}

/-- Theorem `thm-h-m-2letter` (general form for `|A| ≤ 2`, `[Nonempty A]`):
`h(u) = ρ(u) + 1` for every word `u`. -/
theorem piecewiseComplexity_eq_minimalityIndex_add_one_of_card_le_two [Fintype A] [Nonempty A]
    (hcard : Fintype.card A ≤ 2) (u : List A) :
    piecewiseComplexity u = minimalityIndex u + 1 := by
  classical
  apply le_antisymm _ (minimalityIndex_add_one_le_piecewiseComplexity u)
  obtain ⟨u₁, u₂, x, hu_eq, hh⟩ := exists_split_piecewiseComplexity u
  rw [hh]
  have huniq : ∀ y z : A, y ≠ x → z ≠ x → y = z := by
    intro y z hy hz
    by_contra hyz
    have hsub : ({x, y, z} : Finset A).card ≤ Fintype.card A := Finset.card_le_univ _
    have h3 : ({x, y, z} : Finset A).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hyz]
      · simp [Ne.symm hy, Ne.symm hz]
    omega
  rcases List.eq_nil_or_concat u₁ with rfl | ⟨u₁', c, rfl⟩
  · cases u₂ with
    | nil =>
      rw [hu_eq]
      simp
    | cons d u₂' =>
      by_cases hdx : d = x
      · subst d
        rw [leftDistLetter_cons_self]
        have hrho := sideDist_add_one_le_minimalityIndex (u := u) (v₁ := []) (a := x) (v₂ := u₂')
          (by simpa using hu_eq)
        omega
      · rw [rightDistLetter_nil, leftDistLetter_cons_of_ne (Ne.symm hdx)]
        have hle1 : min (leftDistLetter d u₂' + 1) (leftDistLetter x u₂') ≤
            leftDistLetter d u₂' + 1 := min_le_left _ _
        have hrho := sideDist_add_one_le_minimalityIndex (u := u) (v₁ := []) (a := d) (v₂ := u₂')
          (by simpa using hu_eq)
        rw [rightDistLetter_nil] at hrho
        omega
  · rw [List.concat_eq_append] at hu_eq ⊢
    by_cases hcx : c = x
    · subst c
      rw [rightDistLetter_concat_self]
      have hrho := sideDist_add_one_le_minimalityIndex (u := u) (v₁ := u₁') (a := x) (v₂ := u₂)
        (by simpa [List.append_assoc] using hu_eq)
      omega
    · cases u₂ with
      | nil =>
        rw [leftDistLetter_nil, rightDistLetter_concat_of_ne _ (Ne.symm hcx)]
        have hle1 : min (rightDistLetter u₁' c + 1) (rightDistLetter u₁' x) ≤
            rightDistLetter u₁' c + 1 := min_le_left _ _
        have hrho := sideDist_add_one_le_minimalityIndex (u := u) (v₁ := u₁') (a := c) (v₂ := [])
          (by simpa using hu_eq)
        rw [leftDistLetter_nil] at hrho
        omega
      | cons d u₂' =>
        by_cases hdx : d = x
        · subst d
          rw [leftDistLetter_cons_self]
          have hrho := sideDist_add_one_le_minimalityIndex (u := u) (v₁ := u₁' ++ [c]) (a := x)
            (v₂ := u₂') hu_eq
          omega
        · have hcd : c = d := huniq c d hcx hdx
          subst d
          rw [rightDistLetter_concat_of_ne _ (Ne.symm hcx),
            leftDistLetter_cons_of_ne (Ne.symm hcx)]
          have h1 : min (rightDistLetter u₁' c + 1) (rightDistLetter u₁' x) ≤
              rightDistLetter u₁' c + 1 := min_le_left _ _
          have h2 : min (leftDistLetter c u₂' + 1) (leftDistLetter x u₂') ≤
              leftDistLetter c u₂' + 1 := min_le_left _ _
          have hrho := sideDist_add_one_le_minimalityIndex (u := u) (v₁ := u₁' ++ [c]) (a := c)
            (v₂ := u₂') hu_eq
          rw [rightDistLetter_concat_self] at hrho
          omega

/-- Theorem `thm-h-m-2letter`: assume `|A| = 2`; then `h(u) = ρ(u) + 1` for any `u ∈ A*`. -/
theorem piecewiseComplexity_eq_minimalityIndex_add_one_of_card_eq_two [Fintype A]
    (hcard : Fintype.card A = 2) (u : List A) :
    piecewiseComplexity u = minimalityIndex u + 1 := by
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  exact piecewiseComplexity_eq_minimalityIndex_add_one_of_card_le_two (by omega) u

/-- Specialization of Theorem `thm-h-m-2letter` to `Bool`. -/
theorem piecewiseComplexity_bool (u : List Bool) :
    piecewiseComplexity u = minimalityIndex u + 1 :=
  piecewiseComplexity_eq_minimalityIndex_add_one_of_card_eq_two Fintype.card_bool u

/-- Appending `x` copies of `a` to `u` adds `x` to `r(u, a)`. -/
theorem rightDistLetter_append_replicate_self (u : List A) (a : A) (x : ℕ) :
    rightDistLetter (u ++ List.replicate x a) a = rightDistLetter u a + x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [List.replicate_succ', ← List.append_assoc, rightDistLetter_concat_self, ih]
    omega

/-- `r(a^n, a) = n`. -/
@[simp]
theorem rightDistLetter_replicate_self (a : A) (n : ℕ) :
    rightDistLetter (List.replicate n a) a = n := by
  simpa using rightDistLetter_append_replicate_self ([] : List A) a n

/-- `ℓ(a, a^n) = n`. -/
@[simp]
theorem leftDistLetter_replicate_self (a : A) (n : ℕ) :
    leftDistLetter a (List.replicate n a) = n := by
  rw [leftDistLetter_eq_rightDistLetter_reverse, List.reverse_replicate,
    rightDistLetter_replicate_self]

end TheoremHM2Letter

section BinaryDefinitions

/-- Alternating binary word over `Bool` starting with `start` and having block lengths `ns`:
`altBlocks false [n₁, n₂, …] = false^{n₁} ++ true^{n₂} ++ ⋯`. -/
def altBlocks (start : Bool) : List ℕ → List Bool
  | [] => []
  | n :: ns => List.replicate n start ++ altBlocks (!start) ns

@[simp]
theorem altBlocks_nil (start : Bool) : altBlocks start [] = [] := by rfl

@[simp]
theorem altBlocks_cons (start : Bool) (n : ℕ) (ns : List ℕ) :
    altBlocks start (n :: ns) = List.replicate n start ++ altBlocks (!start) ns := by rfl

/-- Cumulative block length `λ_i = n₁ + ⋯ + n_i` (0-indexed prefix sum of `ns`). -/
def cumBlockLen (ns : List ℕ) (i : ℕ) : ℕ :=
  (ns.take i).sum

theorem cumBlockLen_eq (ns : List ℕ) (i : ℕ) : cumBlockLen ns i = (ns.take i).sum := by rfl

@[simp]
theorem cumBlockLen_zero (ns : List ℕ) : cumBlockLen ns 0 = 0 := by
  simp [cumBlockLen]

/-- Flip every letter of a binary word over `Bool`: `a ↦ !a`. -/
def flipWord (u : List Bool) : List Bool :=
  u.map (!·)

theorem flipWord_eq_map (u : List Bool) : flipWord u = u.map (!·) := by rfl

@[simp]
theorem flipWord_nil : flipWord [] = [] := by rfl

@[simp]
theorem flipWord_cons (a : Bool) (u : List Bool) :
    flipWord (a :: u) = (!a) :: flipWord u := by rfl

@[simp]
theorem flipWord_append (u v : List Bool) :
    flipWord (u ++ v) = flipWord u ++ flipWord v := by
  simp [flipWord]

@[simp]
theorem length_flipWord (u : List Bool) : (flipWord u).length = u.length := by
  simp [flipWord]

@[simp]
theorem flipWord_replicate (n : ℕ) (a : Bool) :
    flipWord (List.replicate n a) = List.replicate n (!a) := by
  simp [flipWord]

theorem getElem_flipWord (u : List Bool) {i : ℕ} (hi : i < (flipWord u).length) :
    (flipWord u)[i]'hi = !(u[i]'(by simpa using hi)) := by
  simp [flipWord]

theorem take_flipWord (u : List Bool) (n : ℕ) :
    (flipWord u).take n = flipWord (u.take n) := by
  simp [flipWord, List.map_take]

theorem drop_flipWord (u : List Bool) (n : ℕ) :
    (flipWord u).drop n = flipWord (u.drop n) := by
  simp [flipWord, List.map_drop]

theorem reverse_flipWord (u : List Bool) :
    (flipWord u).reverse = flipWord u.reverse := by
  simp [flipWord, List.map_reverse]

/-- `flipWord` is an involution. -/
@[simp]
theorem flipWord_flipWord (u : List Bool) : flipWord (flipWord u) = u := by
  simp [flipWord, Function.comp_def]

private theorem bool_not_injective : Function.Injective Bool.not :=
  Function.Involutive.injective Bool.not_not

/-- `flipWord` preserves `rightDistLetter`. -/
theorem rightDistLetter_flipWord (u : List Bool) (c : Bool) :
    rightDistLetter (flipWord u) (!c) = rightDistLetter u c :=
  rightDistLetter_map_injective bool_not_injective u c

/-- `flipWord` preserves `leftDistLetter`. -/
theorem leftDistLetter_flipWord (c : Bool) (u : List Bool) :
    leftDistLetter (!c) (flipWord u) = leftDistLetter c u :=
  leftDistLetter_map_injective bool_not_injective c u

/-- `flipWord` preserves `minimalityIndex`. -/
@[simp]
theorem minimalityIndex_flipWord (u : List Bool) :
    minimalityIndex (flipWord u) = minimalityIndex u :=
  minimalityIndex_map_injective bool_not_injective u

/-- `flipWord` preserves `piecewiseComplexity`. -/
@[simp]
theorem piecewiseComplexity_flipWord (u : List Bool) :
    piecewiseComplexity (flipWord u) = piecewiseComplexity u := by
  rw [piecewiseComplexity_bool, piecewiseComplexity_bool, minimalityIndex_flipWord]

/-- Parity helper for alternating block letters. -/
theorem xor_parity_succ (s : Bool) (n : ℕ) :
    xor s ((n + 1) % 2 == 1) = !(xor s (n % 2 == 1)) := by
  cases s <;> rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]

/-- Parity helper for negating the left operand of `xor`. -/
theorem xor_not_left (s b : Bool) : xor (!s) b = !(xor s b) := by
  cases s <;> cases b <;> rfl

/-- `altBlocks (!start) ns = flipWord (altBlocks start ns)`. -/
theorem altBlocks_not (start : Bool) (ns : List ℕ) :
    altBlocks (!start) ns = flipWord (altBlocks start ns) := by
  induction ns generalizing start with
  | nil => rfl
  | cons n ns ih =>
    simp only [altBlocks_cons, flipWord_append, flipWord_replicate]
    rw [ih (!start)]

/-- Length of `altBlocks start ns` equals `ns.sum`. -/
@[simp]
theorem length_altBlocks (start : Bool) (ns : List ℕ) :
    (altBlocks start ns).length = ns.sum := by
  induction ns generalizing start with
  | nil => rfl
  | cons n ns ih => simp [altBlocks_cons, ih]

/-- `altBlocks` splits at concatenation of block-length lists. -/
theorem altBlocks_append (start : Bool) (ns ms : List ℕ) :
    altBlocks start (ns ++ ms) =
      altBlocks start ns ++ altBlocks (xor start (ns.length % 2 == 1)) ms := by
  induction ns generalizing start with
  | nil => simp
  | cons n ns ih =>
    simp only [List.cons_append, altBlocks_cons, List.append_assoc, List.length_cons]
    congr 1
    rw [ih (!start), xor_not_left, xor_parity_succ]

/-- Reversal of `altBlocks start ns` equals `altBlocks` of `ns.reverse` with appropriate start. -/
theorem reverse_altBlocks (start : Bool) (ns : List ℕ) :
    (altBlocks start ns).reverse =
      altBlocks (xor start ((ns.length - 1) % 2 == 1)) ns.reverse := by
  induction ns generalizing start with
  | nil => simp
  | cons n ns ih =>
    cases ns with
    | nil => simp
    | cons m ms =>
      have hih := ih (!start)
      simp only [List.length_cons, Nat.add_sub_cancel] at hih
      rw [altBlocks_cons, List.reverse_append, List.reverse_replicate, hih]
      conv_rhs => rw [List.reverse_cons, altBlocks_append]
      simp only [List.length_cons, List.length_reverse, altBlocks_cons, altBlocks_nil,
        List.append_nil, Nat.add_sub_cancel]
      have hparity1 : xor (!start) (ms.length % 2 == 1) = xor start ((ms.length + 1) % 2 == 1) := by
        rw [xor_not_left, xor_parity_succ]
      have hparity2 : xor (xor start ((ms.length + 1) % 2 == 1)) ((ms.length + 1) % 2 == 1) =
          start := by
        cases start <;> cases ((ms.length + 1) % 2 == 1) <;> rfl
      rw [hparity1, hparity2]

/-- Decompose any `List Bool` into alternating positive block lengths (`runLengths`). -/
def runLengths : List Bool → List ℕ
  | [] => []
  | a :: xs =>
    match runLengths xs with
    | [] => [1]
    | n :: ns =>
      match xs with
      | [] => [1]
      | b :: _ => if a = b then (n + 1) :: ns else 1 :: n :: ns

theorem runLengths_cons_cons (a b : Bool) (ys : List Bool) :
    runLengths (a :: b :: ys) =
      match runLengths (b :: ys) with
      | [] => [1]
      | n :: ns => if a = b then (n + 1) :: ns else 1 :: n :: ns := by rfl

/-- Every block length in `runLengths u` is positive. -/
theorem runLengths_pos (u : List Bool) : ∀ n ∈ runLengths u, 1 ≤ n := by
  induction u with
  | nil => simp [runLengths]
  | cons a xs ih =>
    cases xs with
    | nil => simp [runLengths]
    | cons b ys =>
      rw [runLengths_cons_cons]
      cases hrl : runLengths (b :: ys) with
      | nil => simp
      | cons n ns =>
        have hpos : ∀ m ∈ n :: ns, 1 ≤ m := by rw [← hrl]; exact ih
        split_ifs
        · intro m hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · have := hpos n List.mem_cons_self; omega
          · exact hpos m (List.mem_cons_of_mem n hm')
        · intro m hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact le_rfl
          · exact hpos m hm'

/-- Reconstructing `u` from its first letter and `runLengths u`. -/
theorem altBlocks_runLengths (u : List Bool) (hu : u ≠ []) :
    altBlocks (u.head hu) (runLengths u) = u := by
  induction u with
  | nil => exact absurd rfl hu
  | cons a xs ih =>
    cases xs with
    | nil => simp [runLengths]
    | cons b ys =>
      have hih := ih (List.cons_ne_nil b ys)
      simp only [List.head_cons] at hih ⊢
      have hne : runLengths (b :: ys) ≠ [] := by
        intro hnil
        rw [hnil] at hih
        simp at hih
      rw [runLengths_cons_cons]
      cases hrl : runLengths (b :: ys) with
      | nil => exact absurd hrl hne
      | cons n ns =>
        rw [hrl] at hih
        split_ifs with hab
        · subst b
          rw [altBlocks_cons, List.replicate_succ, List.cons_append]
          rw [altBlocks_cons] at hih
          rw [hih]
        · have hb : b = !a := by cases a <;> cases b <;> simp_all
          rw [altBlocks_cons, List.replicate_one, List.singleton_append, ← hb, hih]

end BinaryDefinitions

section SideDistShiftHelpers

/-- Appending `x ≥ 1` copies of `a` to `u` sets `r(u ++ a^x, !a) = min (r(u, a) + 1) (r(u, !a))`. -/
theorem rightDistLetter_append_replicate_not (u : List Bool) (a : Bool) {x : ℕ}
    (hx : 1 ≤ x) :
    rightDistLetter (u ++ List.replicate x a) (!a) =
      min (rightDistLetter u a + 1) (rightDistLetter u (!a)) := by
  induction x with
  | zero => omega
  | succ x ih =>
    cases x with
    | zero =>
      simpa using rightDistLetter_concat_of_ne u (a := !a) (b := a) (by cases a <;> decide)
    | succ k =>
      rw [List.replicate_succ', ← List.append_assoc,
        rightDistLetter_concat_of_ne _ (a := !a) (b := a) (by cases a <;> decide),
        rightDistLetter_append_replicate_self, ih (by omega)]
      omega

/-- Lock-step shift invariance of `(R4)`: if `r(x, c) = r(y, c) + d` for both `c : Bool`,
then `r(x ++ s, c) = r(y ++ s, c) + d` for every suffix `s` and letter `c`. -/
theorem rightDistLetter_shift_lockstep {x y : List Bool} {d : ℕ}
    (h0 : ∀ c : Bool, rightDistLetter x c = rightDistLetter y c + d) (s : List Bool) (c : Bool) :
    rightDistLetter (x ++ s) c = rightDistLetter (y ++ s) c + d := by
  induction s using List.reverseRecOn generalizing c with
  | nil => simpa using h0 c
  | append_singleton s' b ih =>
    rw [← List.append_assoc, ← List.append_assoc, rightDistLetter_concat, rightDistLetter_concat]
    split_ifs
    · rw [ih c]; omega
    · rw [ih b, ih c]; omega

/-- Lock-step flip invariance of `(R4)`: if `r(x, !c) = r(y, c)` for both `c : Bool`,
then `r(x ++ flipWord s, !c) = r(y ++ s, c)` for every suffix `s` and letter `c`. -/
theorem rightDistLetter_flip_lockstep {x y : List Bool}
    (h0 : ∀ c : Bool, rightDistLetter x (!c) = rightDistLetter y c) (s : List Bool) (c : Bool) :
    rightDistLetter (x ++ flipWord s) (!c) = rightDistLetter (y ++ s) c := by
  induction s using List.reverseRecOn generalizing c with
  | nil => simpa using h0 c
  | append_singleton s' b ih =>
    have hflip : flipWord (s' ++ [b]) = flipWord s' ++ [!b] := by simp
    rw [hflip, ← List.append_assoc, ← List.append_assoc, rightDistLetter_concat,
      rightDistLetter_concat]
    have hiff : ((!c) = (!b)) ↔ (c = b) := by cases c <;> cases b <;> decide
    by_cases hcb : c = b
    · subst c
      simp only [↓reduceIte, ih b]
    · have hncb : (!c) ≠ (!b) := fun h ↦ hcb (hiff.mp h)
      simp only [hncb, hcb, ↓reduceIte, ih b, ih c]

end SideDistShiftHelpers

section AppendixA1

/-- Position bound: `cumBlockLen ns i + (x - 1) < (altBlocks start ns).length`. -/
theorem cumBlockLen_add_lt_length_altBlocks (start : Bool) (ns : List ℕ) {i x : ℕ}
    (hi : i < ns.length) (hx1 : 1 ≤ x) (hx2 : x ≤ ns[i]) :
    cumBlockLen ns i + (x - 1) < (altBlocks start ns).length := by
  rw [length_altBlocks, cumBlockLen_eq]
  have h1 : ns.take (i + 1) = ns.take i ++ [ns[i]] := by
    rw [List.take_add_one]; simp [hi]
  have h2 : (ns.take (i + 1)).sum ≤ ns.sum := by
    have hsplit := (List.take_append_drop (i + 1) ns).symm
    conv_rhs => rw [hsplit]
    rw [List.sum_append]
    exact Nat.le_add_right _ _
  rw [h1, List.sum_append, List.sum_singleton] at h2
  omega

/-- Every index `p < ns.sum` falls into a unique block `i < ns.length`. -/
private theorem exists_block_of_lt_sum (ns : List ℕ) {p : ℕ} (hp : p < ns.sum) :
    ∃ i : ℕ, ∃ hi : i < ns.length, cumBlockLen ns i ≤ p ∧ p < cumBlockLen ns i + ns[i] := by
  induction ns generalizing p with
  | nil => simp at hp
  | cons a tl ih =>
    by_cases hlt : p < a
    · exact ⟨0, by simp, by simp, by simpa using hlt⟩
    · have hp' : p - a < tl.sum := by simp at hp; omega
      obtain ⟨j, hj, h1, h2⟩ := ih hp'
      refine ⟨j + 1, by simp; omega, ?_, ?_⟩
      · simp only [cumBlockLen_eq, List.take_succ_cons, List.sum_cons] at h1 ⊢
        omega
      · simp only [cumBlockLen_eq, List.take_succ_cons, List.sum_cons,
          List.getElem_cons_succ] at h2 ⊢
        omega

/-- Prefix pair invariant for `altBlocks` when interior blocks have length `≥ 2`. -/
private theorem rightDistLetter_altBlocks_prefix (start : Bool) (ns : List ℕ) (i : ℕ)
    (hi : i ≤ ns.length) (hpos : ∀ j (hj : j < ns.length), 1 ≤ ns[j])
    (hge2 : ∀ j (hj : j < ns.length), 0 < j → j < i → 2 ≤ ns[j]) :
    let cur := xor start (i % 2 == 1)
    let pref := altBlocks start (ns.take i)
    (i = 0 → rightDistLetter pref cur = 0 ∧ rightDistLetter pref (!cur) = 0) ∧
    (i = 1 → rightDistLetter pref cur = 0 ∧ 1 ≤ rightDistLetter pref (!cur)) ∧
    (2 ≤ i → rightDistLetter pref cur = i - 1 ∧ i ≤ rightDistLetter pref (!cur)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi_lt : i < ns.length := by omega
    have htake : ns.take (i + 1) = ns.take i ++ [ns[i]'hi_lt] := by
      rw [List.take_add_one]; simp [hi_lt]
    have hlen_take : (ns.take i).length = i := List.length_take_of_le (by omega)
    have hpref : altBlocks start (ns.take (i + 1)) =
        altBlocks start (ns.take i) ++ List.replicate ns[i] (xor start (i % 2 == 1)) := by
      rw [htake, altBlocks_append, hlen_take]
      simp
    have hcur_eq : xor start ((i + 1) % 2 == 1) = !(xor start (i % 2 == 1)) :=
      xor_parity_succ start i
    have hih := ih (by omega) (fun j hj h1 h2 ↦ hge2 j hj h1 (by omega))
    have hni_pos : 1 ≤ ns[i] := hpos i hi_lt
    refine ⟨by omega, ?_, ?_⟩
    · intro hi1
      have hi0 : i = 0 := by omega
      subst hi0
      obtain ⟨h0, -, -⟩ := hih
      obtain ⟨h0a, h0b⟩ := h0 rfl
      rw [hpref, hcur_eq]
      simp only [Bool.not_not]
      rw [rightDistLetter_append_replicate_not _ _ hni_pos, rightDistLetter_append_replicate_self,
        h0a, h0b]
      exact ⟨by simp, by omega⟩
    · intro hi2
      rw [hpref, hcur_eq]
      simp only [Bool.not_not]
      rw [rightDistLetter_append_replicate_not _ _ hni_pos, rightDistLetter_append_replicate_self]
      have hni_ge2 : 2 ≤ ns[i] := hge2 i hi_lt (by omega) (by omega)
      by_cases hi1 : i = 1
      · subst hi1
        obtain ⟨-, h1, -⟩ := hih
        obtain ⟨h1a, _⟩ := h1 rfl
        rw [h1a]
        exact ⟨by omega, by omega⟩
      · obtain ⟨-, -, h2⟩ := hih
        obtain ⟨h2a, _⟩ := h2 (by omega)
        rw [h2a]
        exact ⟨by omega, by omega⟩

/-- Take/getElem helper for `altBlocks`: at position `p = cumBlockLen ns i + (x - 1)` with
`0 ≤ i < ns.length` and `1 ≤ x ≤ ns[i]`, the prefix `take p` and letter at `p`. -/
private theorem take_and_getElem_altBlocks (start : Bool) (ns : List ℕ) {i x : ℕ}
    (hi : i < ns.length) (hx1 : 1 ≤ x) (hx2 : x ≤ ns[i]) :
    let u := altBlocks start ns
    let p := cumBlockLen ns i + (x - 1)
    let c := xor start (i % 2 == 1)
    u.take p = altBlocks start (ns.take i) ++ List.replicate (x - 1) c ∧
    u[p]'(cumBlockLen_add_lt_length_altBlocks start ns hi hx1 hx2) = c := by
  have hns : ns = ns.take i ++ ns[i] :: ns.drop (i + 1) := by
    have h1 := (List.take_append_drop i ns).symm
    rw [List.drop_eq_getElem_cons hi] at h1
    exact h1
  have hlen_take : (ns.take i).length = i := List.length_take_of_le (by omega)
  have hu_eq : altBlocks start ns =
      altBlocks start (ns.take i) ++
        (List.replicate ns[i] (xor start (i % 2 == 1)) ++
          altBlocks (!(xor start (i % 2 == 1))) (ns.drop (i + 1))) := by
    conv_lhs => rw [hns]
    rw [altBlocks_append, hlen_take, altBlocks_cons]
  have hlen_pref : (altBlocks start (ns.take i)).length = cumBlockLen ns i := by
    rw [length_altBlocks, cumBlockLen_eq]
  have hp_lt : cumBlockLen ns i + (x - 1) < (altBlocks start ns).length :=
    cumBlockLen_add_lt_length_altBlocks start ns hi hx1 hx2
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hu_eq]
    rw [List.take_append, hlen_pref, List.take_of_length_le (by omega),
      show cumBlockLen ns i + (x - 1) - cumBlockLen ns i = x - 1 by omega,
      List.take_append_of_le_length (by simp; omega), List.take_replicate,
      Nat.min_eq_left (by omega)]
  · have hget : (altBlocks start ns)[cumBlockLen ns i + (x - 1)]'hp_lt =
        (altBlocks start (ns.take i) ++
          (List.replicate ns[i] (xor start (i % 2 == 1)) ++
            altBlocks (!(xor start (i % 2 == 1))) (ns.drop (i + 1))))[
              cumBlockLen ns i + (x - 1)]'(hu_eq ▸ hp_lt) := by
      simp [hu_eq]
    rw [hget, List.getElem_append_right (by omega)]
    have hsub : cumBlockLen ns i + (x - 1) - (altBlocks start (ns.take i)).length = x - 1 := by
      rw [hlen_pref]; omega
    simp only [hsub]
    rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]

/-- Appendix Lemma A.1 (`eq-rix`): for a binary word `u = altBlocks start ns` whose interior blocks
satisfy `n_j ≥ 2` (`1 ≤ j < k - 1`, 0-indexed), at position `p = λ_i + (x - 1)` (`0 ≤ i < k`,
`1 ≤ x ≤ n_i`), `r_p = i + x - 1` if `i = 0`, and `r_p = i + x - 2` if `i > 0`. -/
theorem getElem_rVector_altBlocks (start : Bool) (ns : List ℕ)
    (hpos : ∀ j (hj : j < ns.length), 1 ≤ ns[j])
    (hge2 : ∀ j (hj : j < ns.length), 0 < j → j + 1 < ns.length → 2 ≤ ns[j])
    {i x : ℕ} (hi : i < ns.length) (hx1 : 1 ≤ x) (hx2 : x ≤ ns[i]) :
    let u := altBlocks start ns
    let p := cumBlockLen ns i + (x - 1)
    (rVector u)[p]'(by
      rw [length_rVector]
      exact cumBlockLen_add_lt_length_altBlocks start ns hi hx1 hx2) =
      if i = 0 then x - 1 else i + x - 2 := by
  dsimp only
  obtain ⟨htake, hget⟩ := take_and_getElem_altBlocks start ns hi hx1 hx2
  rw [getElem_rVector, htake, hget, rightDistLetter_append_replicate_self]
  have hinv := rightDistLetter_altBlocks_prefix start ns i (by omega) hpos
    (fun j hj h1 h2 ↦ hge2 j hj h1 (by omega))
  dsimp only at hinv
  split_ifs with hi0
  · subst hi0
    rw [hinv.1 rfl |>.1]
    omega
  · by_cases hi1 : i = 1
    · subst hi1
      rw [hinv.2.1 rfl |>.1]
      omega
    · rw [(hinv.2.2 (by omega)).1]
      omega

/-- Appendix Equation `eq-lix`: for `u = altBlocks start ns` with interior blocks `≥ 2`, at
position `p = λ_i + (x - 1)` (`0 ≤ i < k`, `1 ≤ x ≤ n_i`),
`ℓ_p = (k - 1 - i) + (n_i - x)` if `i = k - 1`, and `(k - 1 - i) + (n_i - x) - 1` if `i < k - 1`.
-/
theorem getElem_lVector_altBlocks (start : Bool) (ns : List ℕ)
    (hpos : ∀ j (hj : j < ns.length), 1 ≤ ns[j])
    (hge2 : ∀ j (hj : j < ns.length), 0 < j → j + 1 < ns.length → 2 ≤ ns[j])
    {i x : ℕ} (hi : i < ns.length) (hx1 : 1 ≤ x) (hx2 : x ≤ ns[i]) :
    let u := altBlocks start ns
    let p := cumBlockLen ns i + (x - 1)
    (lVector u)[p]'(by
      rw [length_lVector]
      exact cumBlockLen_add_lt_length_altBlocks start ns hi hx1 hx2) =
      if i + 1 = ns.length then ns[i] - x else ns.length - 1 - i + ns[i] - x - 1 := by
  dsimp only
  have hp_lt := cumBlockLen_add_lt_length_altBlocks start ns hi hx1 hx2
  set u := altBlocks start ns
  set p := cumBlockLen ns i + (x - 1)
  have hl_rev : (lVector u)[p]'(by rw [length_lVector]; exact hp_lt) =
      (rVector u.reverse)[u.length - 1 - p]'(by
        rw [length_rVector, List.length_reverse]; omega) := by
    rw [getElem_lVector, getElem_rVector, leftDistLetter_eq_rightDistLetter_reverse]
    congr 1
    · rw [List.take_reverse]; congr 2; omega
    · rw [List.getElem_reverse]; congr 1; omega
  rw [hl_rev]
  set start' := xor start ((ns.length - 1) % 2 == 1)
  have hrev_eq : u.reverse = altBlocks start' ns.reverse := reverse_altBlocks start ns
  set i' := ns.length - 1 - i
  set x' := ns[i] + 1 - x
  have hi' : i' < ns.reverse.length := by simp [i']; omega
  have hget_rev : ns.reverse[i']'hi' = ns[i] := by
    rw [List.getElem_reverse]; congr 1; omega
  have hx'1 : 1 ≤ x' := by omega
  have hx'2 : x' ≤ ns.reverse[i']'hi' := by rw [hget_rev]; omega
  have hpos_rev : ∀ j (hj : j < ns.reverse.length), 1 ≤ ns.reverse[j] := by
    intro j hj
    rw [List.getElem_reverse]
    exact hpos (ns.length - 1 - j) (by simp at hj; omega)
  have hge2_rev : ∀ j (hj : j < ns.reverse.length), 0 < j → j + 1 < ns.reverse.length →
      2 ≤ ns.reverse[j] := by
    intro j hj h1 h2
    rw [List.getElem_reverse]
    have hlt1 : ns.length - 1 - j < ns.length := by simp at hj; omega
    have hgt0 : 0 < ns.length - 1 - j := by simp at h2; omega
    exact hge2 (ns.length - 1 - j) hlt1 hgt0 (by omega)
  have hcum_rev : cumBlockLen ns.reverse i' + (x' - 1) = u.length - 1 - p := by
    have htake_rev : ns.reverse.take i' = (ns.drop (i + 1)).reverse := by
      rw [List.take_reverse]; congr 2; omega
    have hsplit_ns : ns = ns.take i ++ ns[i] :: ns.drop (i + 1) := by
      have h1 := (List.take_append_drop i ns).symm
      rw [List.drop_eq_getElem_cons hi] at h1
      exact h1
    have hsum_eq : ns.sum = cumBlockLen ns i + ns[i] + (ns.drop (i + 1)).sum := by
      conv_lhs => rw [hsplit_ns]
      rw [List.sum_append, List.sum_cons, cumBlockLen_eq]
      omega
    have hu_len : u.length = ns.sum := length_altBlocks start ns
    rw [cumBlockLen_eq, htake_rev, List.sum_reverse]
    omega
  have hr_alt := getElem_rVector_altBlocks start' ns.reverse hpos_rev hge2_rev hi' hx'1 hx'2
  dsimp only at hr_alt
  have hstep : (rVector u.reverse)[u.length - 1 - p]'(by
        rw [length_rVector, List.length_reverse]; omega) =
      (rVector (altBlocks start' ns.reverse))[cumBlockLen ns.reverse i' + (x' - 1)]'(by
        rw [length_rVector]
        exact cumBlockLen_add_lt_length_altBlocks start' ns.reverse hi' hx'1 hx'2) := by
    simp only [hrev_eq, hcum_rev]
  rw [hstep, hr_alt]
  split_ifs with h1 h2 h2 <;> omega

/-- Lemma `lem-h-binary-ni>=2` (Eq. `eq-rho-altab`):
for a binary word `u = altBlocks start ns` with `k = ns.length ≥ 2`, `n_0, n_{k-1} ≥ 1`, and
interior blocks `n_j ≥ 2`,
`ρ(u) = k + max(n_0 + 1, n_{k-1} + 1, n_1, …, n_{k-2}) - 3`. -/
theorem minimalityIndex_altBlocks (start : Bool) (ns : List ℕ) (hk : 2 ≤ ns.length)
    (hpos : ∀ j (hj : j < ns.length), 1 ≤ ns[j])
    (hge2 : ∀ j (hj : j < ns.length), 0 < j → j + 1 < ns.length → 2 ≤ ns[j]) :
    minimalityIndex (altBlocks start ns) =
      ns.length +
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun j : Fin ns.length ↦
            if j.1 = 0 ∨ j.1 + 1 = ns.length then ns[j.1] + 1 else ns[j.1]) - 3 := by
  set u := altBlocks start ns
  set M := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun j : Fin ns.length ↦
      if j.1 = 0 ∨ j.1 + 1 = ns.length then ns[j.1] + 1 else ns[j.1])
  have hM_ge2 : 2 ≤ M := by
    have h0 := Finset.le_sup' (f := fun j : Fin ns.length ↦
      if j.1 = 0 ∨ j.1 + 1 = ns.length then ns[j.1] + 1 else ns[j.1])
      (Finset.mem_univ ⟨0, by omega⟩)
    simp only [true_or, ↓reduceIte] at h0
    have := hpos 0 (by omega)
    omega
  have hu_ne : u ≠ [] := by
    intro hnil
    have hlen : u.length = ns.sum := length_altBlocks start ns
    rw [hnil, List.length_nil] at hlen
    have h0 : ns[0]'(by omega) ≤ ns.sum := by
      cases ns with
      | nil => simp at hk
      | cons a tl => simp
    have := hpos 0 (by omega)
    omega
  have hblock_val : ∀ (i : ℕ) (hi : i < ns.length) (x : ℕ) (hx1 : 1 ≤ x) (hx2 : x ≤ ns[i]),
      let p := cumBlockLen ns i + (x - 1)
      have hp : p < u.length := cumBlockLen_add_lt_length_altBlocks start ns hi hx1 hx2
      (rVector u)[p]'(by rw [length_rVector]; exact hp) +
        (lVector u)[p]'(by rw [length_lVector]; exact hp) + 1 =
        ns.length + (if i = 0 ∨ i + 1 = ns.length then ns[i] + 1 else ns[i]) - 3 := by
    intro i hi x hx1 hx2
    dsimp only
    rw [getElem_rVector_altBlocks start ns hpos hge2 hi hx1 hx2,
      getElem_lVector_altBlocks start ns hpos hge2 hi hx1 hx2]
    split_ifs <;> omega
  rw [minimalityIndex_eq_sup_rVector_lVector hu_ne]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun idx _ ↦ ?_
    have hidx_sum : idx.1 < ns.sum := by simpa [u, length_altBlocks] using idx.2
    obtain ⟨i, hi, hlo, hhi⟩ := exists_block_of_lt_sum ns hidx_sum
    let x := idx.1 - cumBlockLen ns i + 1
    have hx1 : 1 ≤ x := by omega
    have hx2 : x ≤ ns[i] := by omega
    have hp_eq : cumBlockLen ns i + (x - 1) = idx.1 := by omega
    have hv := hblock_val i hi x hx1 hx2
    dsimp only at hv
    have heq_idx : (rVector u)[idx.1]'(by simp) + (lVector u)[idx.1]'(by simp) + 1 =
        ns.length + (if i = 0 ∨ i + 1 = ns.length then ns[i] + 1 else ns[i]) - 3 := by
      simpa only [hp_eq] using hv
    rw [heq_idx]
    have hle_M := Finset.le_sup' (f := fun j : Fin ns.length ↦
      if j.1 = 0 ∨ j.1 + 1 = ns.length then ns[j.1] + 1 else ns[j.1])
      (Finset.mem_univ ⟨i, hi⟩)
    dsimp only at hle_M
    omega
  · obtain ⟨j, -, hjmax⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin ns.length)))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j : Fin ns.length ↦
        if j.1 = 0 ∨ j.1 + 1 = ns.length then ns[j.1] + 1 else ns[j.1])
    have hx1 : 1 ≤ (1 : ℕ) := le_rfl
    have hx2 : 1 ≤ ns[j.1] := hpos j.1 j.2
    have hp_lt := cumBlockLen_add_lt_length_altBlocks start ns j.2 hx1 hx2
    have hv := hblock_val j.1 j.2 1 hx1 hx2
    dsimp only at hv
    have hle := Finset.le_sup' (f := fun i : Fin u.length ↦
      (rVector u)[i.1]'(by simp) + (lVector u)[i.1]'(by simp) + 1)
      (Finset.mem_univ ⟨cumBlockLen ns j.1 + (1 - 1), hp_lt⟩)
    have hM_eq : M = if j.1 = 0 ∨ j.1 + 1 = ns.length then ns[j.1] + 1 else ns[j.1] := hjmax
    rw [hM_eq]
    simpa only [hv] using hle

end AppendixA1

section AppendixA2

/-- Appendix Lemma A.2 (L1715): for `w = u ++ [a, !a] ++ v` and `w' = u ++ v` where `u` does not
end with `a` and `v` does not start with `!a`, every `r`-vector entry at position `i ≥ |u|` of
`w'` shifts by `+1` to position `i + 2` of `w`. -/
theorem getElem_rVector_u11v_shift (u v : List Bool) (a : Bool)
    (hu : u.getLast? ≠ some a) (hv : v.head? ≠ some (!a))
    {i : ℕ} (hi_lo : u.length ≤ i) (hi_hi : i < (u ++ v).length) :
    (rVector (u ++ [a, !a] ++ v))[i + 2]'(by simp at hi_hi ⊢; omega) =
      1 + (rVector (u ++ v))[i]'(by simpa using hi_hi) := by
  have hpa_le : rightDistLetter u a ≤ rightDistLetter u (!a) := by
    rcases List.eq_nil_or_concat u with rfl | ⟨u', c, rfl⟩
    · simp
    · rw [List.concat_eq_append]
      have hca : c ≠ a := fun h ↦ hu (by simp [h])
      have hc_eq : c = !a := by cases a <;> cases c <;> simp_all
      subst c
      rw [rightDistLetter_concat_of_ne u' (by cases a <;> decide), rightDistLetter_concat_self]
      exact min_le_left _ _
  cases v with
  | nil => simp at hi_hi; omega
  | cons d v' =>
    have hda : d = a := by
      have hne : d ≠ !a := fun h ↦ hv (by simp [h])
      cases a <;> cases d <;> simp_all
    subst d
    by_cases hi0 : i = u.length
    · subst hi0
      rw [getElem_rVector, getElem_rVector]
      have htake1 : (u ++ [a, !a] ++ a :: v').take (u.length + 2) = u ++ [a, !a] := by
        rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega)]
        have : u.length + 2 - u.length = 2 := by omega
        simp [this]
      have htake2 : (u ++ a :: v').take u.length = u := by simp
      have hget1 : (u ++ [a, !a] ++ a :: v')[u.length + 2]'(by simp) = a := by
        simp [List.append_assoc]
      have hget2 : (u ++ a :: v')[u.length]'(by simp) = a := by simp
      rw [htake1, htake2, hget1, hget2]
      have hstep : u ++ [a, !a] = (u ++ [a]) ++ [!a] := by simp
      rw [hstep, rightDistLetter_concat_of_ne _ (by cases a <;> decide),
        rightDistLetter_concat_self, rightDistLetter_concat_of_ne _ (by cases a <;> decide)]
      omega
    · set j := i - (u.length + 1)
      have hj_lt : j < v'.length := by simp at hi_hi; omega
      have hlock : ∀ c : Bool,
          rightDistLetter (u ++ [a, !a, a]) c = rightDistLetter (u ++ [a]) c + 1 := by
        have hstep1 : rightDistLetter (u ++ [a, !a]) a = rightDistLetter u a + 1 := by
          have h1 : u ++ [a, !a] = (u ++ [a]) ++ [!a] := by simp
          rw [h1, rightDistLetter_concat_of_ne _ (by cases a <;> decide),
            rightDistLetter_concat_self, rightDistLetter_concat_of_ne _ (by cases a <;> decide)]
          omega
        have hstep2 : rightDistLetter (u ++ [a, !a]) (!a) =
            min (rightDistLetter u a + 1) (rightDistLetter u (!a)) + 1 := by
          have h1 : u ++ [a, !a] = (u ++ [a]) ++ [!a] := by simp
          rw [h1, rightDistLetter_concat_self,
            rightDistLetter_concat_of_ne _ (by cases a <;> decide)]
        intro c
        have h3 : u ++ [a, !a, a] = (u ++ [a, !a]) ++ [a] := by simp
        by_cases hca : c = a
        · subst c
          rw [h3, rightDistLetter_concat_self, hstep1, rightDistLetter_concat_self]
        · have hc_eq : c = !a := by cases a <;> cases c <;> simp_all
          subst c
          rw [h3, rightDistLetter_concat_of_ne _ (by cases a <;> decide), hstep1, hstep2,
            rightDistLetter_concat_of_ne _ (by cases a <;> decide)]
          omega
      rw [getElem_rVector, getElem_rVector]
      have htake1 : (u ++ [a, !a] ++ a :: v').take (i + 2) =
          (u ++ [a, !a, a]) ++ v'.take j := by
        have h1 : u ++ [a, !a] ++ a :: v' = (u ++ [a, !a, a]) ++ v' := by simp [List.append_assoc]
        rw [h1, List.take_append, List.take_of_length_le (by simp; omega)]
        have : i + 2 - (u ++ [a, !a, a]).length = j := by simp; omega
        rw [this]
      have htake2 : (u ++ a :: v').take i = (u ++ [a]) ++ v'.take j := by
        have h1 : u ++ a :: v' = (u ++ [a]) ++ v' := by simp [List.append_assoc]
        rw [h1, List.take_append, List.take_of_length_le (by simp; omega)]
        have : i - (u ++ [a]).length = j := by simp; omega
        rw [this]
      have hget1 : (u ++ [a, !a] ++ a :: v')[i + 2]'(by simp at hi_hi ⊢; omega) = v'[j]'hj_lt := by
        have h1 : u ++ [a, !a] ++ a :: v' = (u ++ [a, !a, a]) ++ v' := by simp [List.append_assoc]
        simp only [h1]
        rw [List.getElem_append_right (by simp; omega)]
        congr 1; simp; omega
      have hget2 : (u ++ a :: v')[i]'(by simpa using hi_hi) = v'[j]'hj_lt := by
        have h1 : u ++ a :: v' = (u ++ [a]) ++ v' := by simp [List.append_assoc]
        simp only [h1]
        rw [List.getElem_append_right (by simp; omega)]
        congr 1; simp; omega
      rw [htake1, htake2, hget1, hget2, rightDistLetter_shift_lockstep hlock (v'.take j)]
      omega

/-- Lemma `lem-h-binary-u11v` (over `Bool`):
if `u` does not end with `a` and `v` does not start with `!a`, then
`ρ(u ++ [a, !a] ++ v) = 1 + ρ(u ++ v)`. -/
theorem minimalityIndex_insert_ab_bool (u v : List Bool) (a : Bool)
    (hu : u.getLast? ≠ some a) (hv : v.head? ≠ some (!a)) :
    minimalityIndex (u ++ [a, !a] ++ v) = 1 + minimalityIndex (u ++ v) := by
  set w := u ++ [a, !a] ++ v
  set w' := u ++ v
  have hw_ne : w ≠ [] := by simp [w]
  have hl_shift : ∀ i (hi : i < u.length),
      (lVector w)[i]'(by simp [w]; omega) =
        1 + (lVector w')[i]'(by simp [w']; omega) := by
    intro i hi
    have hrev_w : w.reverse = v.reverse ++ [!a, a] ++ u.reverse := by
      simp [w, List.reverse_append, List.append_assoc]
    have hrev_w' : w'.reverse = v.reverse ++ u.reverse := by
      simp [w', List.reverse_append]
    have hv_rev : v.reverse.getLast? ≠ some (!a) := by
      simpa [List.getLast?_reverse] using hv
    have hu_rev : u.reverse.head? ≠ some (!(!a)) := by
      simpa [List.head?_reverse] using hu
    have hidx_lo : v.reverse.length ≤ v.length + (u.length - 1 - i) := by simp
    have hidx_hi : v.length + (u.length - 1 - i) < (v.reverse ++ u.reverse).length := by
      simp; omega
    have hr := getElem_rVector_u11v_shift v.reverse u.reverse (!a) hv_rev hu_rev hidx_lo hidx_hi
    simp only [Bool.not_not] at hr
    have hl1 : (lVector w)[i]'(by simp [w]; omega) =
        (rVector (v.reverse ++ [!a, a] ++ u.reverse))[v.length + (u.length - 1 - i) + 2]'(by
          simp; omega) := by
      rw [getElem_lVector, getElem_rVector, leftDistLetter_eq_rightDistLetter_reverse]
      simp only [← hrev_w]
      congr 1
      · rw [List.take_reverse]; congr 2; simp [w]; omega
      · rw [List.getElem_reverse]; congr 1; simp [w]; omega
    have hl2 : (lVector w')[i]'(by simp [w']; omega) =
        (rVector (v.reverse ++ u.reverse))[v.length + (u.length - 1 - i)]'(by
          simp; omega) := by
      rw [getElem_lVector, getElem_rVector, leftDistLetter_eq_rightDistLetter_reverse]
      simp only [← hrev_w']
      congr 1
      · rw [List.take_reverse]; congr 2; simp [w']; omega
      · rw [List.getElem_reverse]; congr 1; simp [w']; omega
    rw [hl1, hl2, hr]
  have hr_pref : ∀ i (hi : i < u.length),
      (rVector w)[i]'(by simp [w]; omega) = (rVector w')[i]'(by simp [w']; omega) := by
    intro i hi
    rw [getElem_rVector, getElem_rVector]
    have h1 : w.take i = u.take i := by
      simp only [w, List.append_assoc]
      rw [List.take_append_of_le_length (by omega)]
    have h2 : w'.take i = u.take i := List.take_append_of_le_length (by omega)
    have g1 : w[i]'(by simp [w]; omega) = u[i]'hi := by
      simp only [w, List.append_assoc]; exact List.getElem_append_left hi
    have g2 : w'[i]'(by simp [w']; omega) = u[i]'hi := List.getElem_append_left hi
    rw [h1, h2, g1, g2]
  have hl_suff : ∀ i (hi1 : u.length ≤ i) (hi2 : i < w'.length),
      (lVector w)[i + 2]'(by simp [w, w'] at hi2 ⊢; omega) =
        (lVector w')[i]'(by simpa using hi2) := by
    intro i hi1 hi2
    rw [getElem_lVector, getElem_lVector]
    have h1 : w.drop (i + 2 + 1) = v.drop (i - u.length + 1) := by
      have hw_eq : w = (u ++ [a, !a]) ++ v := rfl
      rw [hw_eq, List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
      congr 1; simp; omega
    have h2 : w'.drop (i + 1) = v.drop (i - u.length + 1) := by
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
      congr 1; omega
    have g1 : w[i + 2]'(by simp [w, w'] at hi2 ⊢; omega) =
        v[i - u.length]'(by simp [w'] at hi2; omega) := by
      have hw_eq : w = (u ++ [a, !a]) ++ v := rfl
      simp only [hw_eq]
      rw [List.getElem_append_right (by simp; omega)]
      congr 1; simp
    have g2 : w'[i]'(by simpa using hi2) = v[i - u.length]'(by simp [w'] at hi2; omega) := by
      rw [List.getElem_append_right hi1]
    rw [h1, h2, g1, g2]
  have hw_len : w.length = u.length + 2 + v.length := by simp [w]; omega
  have hw'_len : w'.length = u.length + v.length := by simp [w']
  by_cases hboth : w' = []
  · have hu0 : u = [] := (List.append_eq_nil_iff.mp hboth).1
    have hv0 : v = [] := (List.append_eq_nil_iff.mp hboth).2
    have hw_eq : w = [a, !a] := by simp [w, hu0, hv0]
    rw [hw_eq, hboth, minimalityIndex_nil, Nat.add_zero]
    rw [minimalityIndex_eq_sup_rVector_lVector (by simp)]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun idx _ ↦ ?_
      have hidx : idx.1 = 0 ∨ idx.1 = 1 := by have := idx.2; simp at this; omega
      rcases hidx with h0 | h1
      · simp only [h0, getElem_rVector, getElem_lVector]
        have hnot : a ∉ [!a] := by cases a <;> decide
        simp [rightDistLetter_nil, leftDistLetter_eq_zero_of_not_mem hnot]
      · simp only [h1, getElem_rVector, getElem_lVector]
        have hnot : (!a) ∉ [a] := by cases a <;> decide
        simp [rightDistLetter_eq_zero_of_not_mem hnot, leftDistLetter_nil]
    · have h0 := Finset.le_sup' (f := fun i : Fin [a, !a].length ↦
        (rVector [a, !a])[i.1]'(by rw [length_rVector]; exact i.2) +
          (lVector [a, !a])[i.1]'(by rw [length_lVector]; exact i.2) + 1)
        (Finset.mem_univ ⟨0, by simp⟩)
      dsimp only at h0
      omega
  · rw [minimalityIndex_eq_sup_rVector_lVector hw_ne,
      minimalityIndex_eq_sup_rVector_lVector hboth]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun idx _ ↦ ?_
      by_cases hlt : idx.1 < u.length
      · rw [hr_pref idx.1 hlt, hl_shift idx.1 hlt]
        have hle := Finset.le_sup' (f := fun i : Fin w'.length ↦
          (rVector w')[i.1]'(by simp) + (lVector w')[i.1]'(by simp) + 1)
          (Finset.mem_univ ⟨idx.1, by omega⟩)
        dsimp only at hle
        omega
      · by_cases hgt : u.length + 2 ≤ idx.1
        · set j := idx.1 - 2
          have hj1 : u.length ≤ j := by omega
          have hj2 : j < w'.length := by have := idx.2; omega
          have hidx_eq : j + 2 = idx.1 := by omega
          have hr_s : (rVector w)[j + 2]'(by rw [length_rVector]; omega) =
              1 + (rVector w')[j]'(by rw [length_rVector]; exact hj2) :=
            getElem_rVector_u11v_shift u v a hu hv hj1 hj2
          have hl_s := hl_suff j hj1 hj2
          have hsum : (rVector w)[idx.1]'(by simp) + (lVector w)[idx.1]'(by simp) + 1 =
              1 + ((rVector w')[j]'(by rw [length_rVector]; exact hj2) +
                (lVector w')[j]'(by rw [length_lVector]; exact hj2) + 1) := by
            simp only [← hidx_eq]
            omega
          rw [hsum]
          have hle := Finset.le_sup' (f := fun i : Fin w'.length ↦
            (rVector w')[i.1]'(by simp) + (lVector w')[i.1]'(by simp) + 1)
            (Finset.mem_univ ⟨j, hj2⟩)
          dsimp only at hle
          omega
        · rcases (show idx.1 = u.length ∨ idx.1 = u.length + 1 by omega) with hK | hK1
          · have hget_K : (rVector w)[idx.1]'(by simp) + (lVector w)[idx.1]'(by simp) =
                rightDistLetter u a + leftDistLetter a ((!a) :: v) := by
              rw [getElem_rVector, getElem_lVector]
              have ht : w.take idx.1 = u := by rw [hK]; simp [w, List.append_assoc]
              have hg : w[idx.1]'idx.2 = a := by simp [w, hK, List.append_assoc]
              have hd : w.drop (idx.1 + 1) = (!a) :: v := by
                rw [hK]; simp [w, List.append_assoc, List.drop_append]
              rw [ht, hg, hd]
            rw [hget_K]
            cases v with
            | nil =>
              rcases List.eq_nil_or_concat u with rfl | ⟨u', c, rfl⟩
              · exact absurd rfl hboth
              · rw [List.concat_eq_append]
                have hc : c = !a := by
                  have hne : c ≠ a := fun h ↦ hu (by simp [h])
                  cases a <;> cases c <;> simp_all
                subst c
                have hle_sup := Finset.le_sup' (f := fun i : Fin w'.length ↦
                  (rVector w')[i.1]'(by simp) + (lVector w')[i.1]'(by simp) + 1)
                  (Finset.mem_univ ⟨u'.length, by simp [w']⟩)
                dsimp only at hle_sup
                have hr_end : (rVector w')[u'.length]'(by simp [w']) =
                    rightDistLetter u' (!a) := by
                  rw [getElem_rVector]; simp [w']
                rw [hr_end] at hle_sup
                rw [leftDistLetter_eq_zero_of_not_mem (by cases a <;> decide),
                  rightDistLetter_concat_of_ne u' (by cases a <;> decide)]
                have hmin1 : min (rightDistLetter u' (!a) + 1) (rightDistLetter u' a) ≤
                    rightDistLetter u' (!a) + 1 := min_le_left _ _
                omega
            | cons d v' =>
              have hd : d = a := by
                have hne : d ≠ !a := fun h ↦ hv (by simp [h])
                cases a <;> cases d <;> simp_all
              subst d
              rw [leftDistLetter_cons_of_ne (by cases a <;> decide), leftDistLetter_cons_self]
              have hmin1 : min (leftDistLetter (!a) (a :: v') + 1) (leftDistLetter a v' + 1) ≤
                  leftDistLetter a v' + 1 := min_le_right _ _
              have hle_sup := Finset.le_sup' (f := fun i : Fin w'.length ↦
                (rVector w')[i.1]'(by simp) + (lVector w')[i.1]'(by simp) + 1)
                (Finset.mem_univ ⟨u.length, by simp [w']⟩)
              dsimp only at hle_sup
              have hr_v : (rVector w')[u.length]'(by simp [w']) = rightDistLetter u a := by
                rw [getElem_rVector]; simp [w']
              have hl_v : (lVector w')[u.length]'(by simp [w']) = leftDistLetter a v' := by
                rw [getElem_lVector]; simp [w']
              rw [hr_v, hl_v] at hle_sup
              omega
          · have hget_K1 : (rVector w)[idx.1]'(by simp) + (lVector w)[idx.1]'(by simp) =
                rightDistLetter (u ++ [a]) (!a) + leftDistLetter (!a) v := by
              rw [getElem_rVector, getElem_lVector]
              have ht : w.take idx.1 = u ++ [a] := by
                simp only [w, hK1, List.append_assoc]
                rw [List.take_append, List.take_of_length_le (by omega)]
                simp
              have hg : w[idx.1]'idx.2 = !a := by
                simp only [w, hK1, List.append_assoc]
                rw [List.getElem_append_right (by omega)]
                simp
              have hd : w.drop (idx.1 + 1) = v := by
                simp only [w, hK1]
                rw [List.drop_append, List.drop_eq_nil_of_le (by simp)]
                simp
              rw [ht, hg, hd]
            rw [hget_K1]
            rcases List.eq_nil_or_concat u with rfl | ⟨u', c, rfl⟩
            · cases v with
              | nil => exact absurd rfl hboth
              | cons d v' =>
                have hd : d = a := by
                  have hne : d ≠ !a := fun h ↦ hv (by simp [h])
                  cases a <;> cases d <;> simp_all
                subst d
                rw [List.nil_append, rightDistLetter_eq_zero_of_not_mem (by cases a <;> decide),
                  leftDistLetter_cons_of_ne (by cases a <;> decide)]
                have hmin1 : min (leftDistLetter a v' + 1) (leftDistLetter (!a) v') ≤
                    leftDistLetter a v' + 1 := min_le_left _ _
                have hle_sup := Finset.le_sup' (f := fun i : Fin w'.length ↦
                  (rVector w')[i.1]'(by simp) + (lVector w')[i.1]'(by simp) + 1)
                  (Finset.mem_univ ⟨0, by simp [w']⟩)
                dsimp only at hle_sup
                have hl_v : (lVector w')[0]'(by simp [w']) = leftDistLetter a v' := by
                  rw [getElem_lVector]; simp [w']
                rw [hl_v] at hle_sup
                omega
            · rw [List.concat_eq_append]
              have hc : c = !a := by
                have hne : c ≠ a := fun h ↦ hu (by simp [h])
                cases a <;> cases c <;> simp_all
              subst c
              rw [rightDistLetter_concat_of_ne _ (by cases a <;> decide),
                rightDistLetter_concat_self]
              have hmin1 : min (rightDistLetter (u' ++ [!a]) a + 1)
                  (rightDistLetter u' (!a) + 1) ≤ rightDistLetter u' (!a) + 1 := min_le_right _ _
              have hle_sup := Finset.le_sup' (f := fun i : Fin w'.length ↦
                (rVector w')[i.1]'(by simp) + (lVector w')[i.1]'(by simp) + 1)
                (Finset.mem_univ ⟨u'.length, by simp [w']⟩)
              dsimp only at hle_sup
              have hr_u : (rVector w')[u'.length]'(by simp [w']) = rightDistLetter u' (!a) := by
                rw [getElem_rVector]; simp [w', List.append_assoc]
              have hl_u : (lVector w')[u'.length]'(by simp [w']) = leftDistLetter (!a) v := by
                rw [getElem_lVector]
                have hd : w'.drop (u'.length + 1) = v := by
                  simp [w', List.append_assoc, List.drop_append]
                have hg : w'[u'.length]'(by simp [w']) = !a := by
                  simp [w', List.append_assoc]
                rw [hd, hg]
              rw [hr_u, hl_u] at hle_sup
              omega
    · obtain ⟨idx, -, hmax⟩ := Finset.exists_mem_eq_sup'
        (s := (Finset.univ : Finset (Fin w'.length)))
        ⟨⟨0, List.length_pos_of_ne_nil hboth⟩, Finset.mem_univ _⟩
        (fun i : Fin w'.length ↦ (rVector w')[i.1]'(by simp) + (lVector w')[i.1]'(by simp) + 1)
      rw [hmax]
      by_cases hlt : idx.1 < u.length
      · have hle := Finset.le_sup' (f := fun i : Fin w.length ↦
          (rVector w)[i.1]'(by simp) + (lVector w)[i.1]'(by simp) + 1)
          (Finset.mem_univ ⟨idx.1, by omega⟩)
        dsimp only at hle
        rw [hr_pref idx.1 hlt, hl_shift idx.1 hlt] at hle
        omega
      · have hge : u.length ≤ idx.1 := by omega
        have hle := Finset.le_sup' (f := fun i : Fin w.length ↦
          (rVector w)[i.1]'(by simp) + (lVector w)[i.1]'(by simp) + 1)
          (Finset.mem_univ ⟨idx.1 + 2, by have := idx.2; omega⟩)
        have hr_s : (rVector w)[idx.1 + 2]'(by rw [length_rVector]; have := idx.2; omega) =
            1 + (rVector w')[idx.1]'(by rw [length_rVector]; exact idx.2) :=
          getElem_rVector_u11v_shift u v a hu hv hge idx.2
        have hl_s := hl_suff idx.1 hge idx.2
        dsimp only at hle
        omega

/-- Lemma `lem-h-binary-u11v` (general 2-letter alphabet `A = {a, b}`):
if `u` does not end with `a` and `v` does not start with `b`, then
`ρ(u ++ [a, b] ++ v) = 1 + ρ(u ++ v)`. -/
theorem minimalityIndex_insert_ab {A : Type u} {a b : A} (hab : a ≠ b)
    (hbin : ∀ c : A, c = a ∨ c = b) (u v : List A)
    (hu : u.getLast? ≠ some a) (hv : v.head? ≠ some b) :
    minimalityIndex (u ++ [a, b] ++ v) = 1 + minimalityIndex (u ++ v) := by
  classical
  let f : Bool → A := fun c ↦ if c then b else a
  have hf : Function.Injective f := by
    intro x y h
    cases x <;> cases y <;> simp_all [f, hab.symm]
  let g : A → Bool := fun c ↦ decide (c = b)
  have hfg : ∀ x : A, f (g x) = x := by
    intro x
    rcases hbin x with rfl | rfl <;> simp [f, g, hab]
  have hu_eq : (u.map g).map f = u := by simp [List.map_map, Function.comp_def, hfg]
  have hv_eq : (v.map g).map f = v := by simp [List.map_map, Function.comp_def, hfg]
  have hu_last : (u.map g).getLast? ≠ some false := by
    intro h
    apply hu
    have h1 := congrArg (Option.map f) h
    rw [← List.getLast?_map, hu_eq] at h1
    simpa [f] using h1
  have hv_head : (v.map g).head? ≠ some (!false) := by
    intro h
    apply hv
    have h1 := congrArg (Option.map f) h
    rw [← List.head?_map, hv_eq] at h1
    simpa [f] using h1
  have hbool := minimalityIndex_insert_ab_bool (u.map g) (v.map g) false hu_last hv_head
  have h1 : (u.map g ++ [false, !false] ++ v.map g).map f = u ++ [a, b] ++ v := by
    simp [hu_eq, hv_eq, f]
  have h2 : (u.map g ++ v.map g).map f = u ++ v := by simp [hu_eq, hv_eq]
  rw [← h1, ← h2, minimalityIndex_map_injective hf, minimalityIndex_map_injective hf]
  exact hbool

end AppendixA2

end Papers.arxiv_2412_16560
