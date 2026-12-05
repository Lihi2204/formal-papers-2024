module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirabel Hu, Daniel Sleator, and William
   Tsin, "Wythoff's Nim with Finite Alterations", arXiv:2408.02851,
   https://arxiv.org/abs/2408.02851. Original paper copyright (c) 2024 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs formalized in Lean 4; no endorsement by the original authors or licensors is
   implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Properties of the Wythoff String Update Rule

Formalization of the Wythoff string update rule (`properties.tex` lines 118–126) and Section 4
(`bitstrings.tex` lines 1–283) of Mirabel Hu, Daniel Sleator, and William Tsin, *"Wythoff's Nim
with Finite Alterations"* (`arXiv:2408.02851`), plus the orbit-mismatch density theorem used in
Section 5.

## Main declarations

* **Counters & Wythoff update/substitution**: `WythoffNim.countZeros`, `WythoffNim.countOnes`,
  `WythoffNim.wythoffUpdate`, `WythoffNim.wythoffSubst`, `wythoffUpdate_iter_eq_wythoffSubst`,
  `head?_wythoffSubst`, `getLast?_wythoffSubst`, `wythoffSubst_no_adj_ones`,
  `wythoffSubst_no_three_zeros`, `countZeros_wythoffSubst`, `countOnes_wythoffSubst`,
  `length_wythoffSubst`, `countZeros_eq_sub_wythoffSubst`, `countOnes_eq_sub_wythoffSubst`,
  `exists_prefix_wythoffSubst_of_not_ends_zero`.
* **Balanced bitstrings**: `WythoffNim.IsBalanced`, `exists_balanced_wythoffUpdate`,
  `IsBalanced.wythoffSubst`.
* **Area & invariance**: `WythoffNim.IsBelow`, `WythoffNim.IsAbove`, `WythoffNim.IsBetween`,
  `not_isAbove_and_isBelow`, `isBetween_bounds`, `WythoffNim.areaCells`, `WythoffNim.areaBetween`,
  `WythoffNim.forwardAreaMap`, `WythoffNim.backwardAreaMap`, `isBetween_wythoffSubst_of_isBetween`,
  `isBetween_of_isBetween_wythoffSubst`, `isBetween_wythoffSubst_iff`, `areaBetween_wythoffSubst`,
  `areaBetween_example_ten`.
* **Defects & separation**: `WythoffNim.IsDefect`, `WythoffNim.defectIndices`,
  `WythoffNim.defectCount`, `WythoffNim.DifferByDefects`,
  `differByDefects_iff_isBetween_disjoint_coords`,
  `defectCount_eq_areaBetween_of_differByDefects`, `isBetween_strict_order_of_differByDefects`.
* **Convergence & preservation**: `backwardAreaMap_iterate`,
  `exists_differByDefects_wythoffSubst_iterate`, `exists_differByDefects_wythoffUpdate_iterate`,
  `differByDefects_wythoffSubst`, `defectCount_wythoffSubst`.
* **Orbit density**: `WythoffNim.trueHeads`, `WythoffNim.headAndShiftMatch`,
  `WythoffNim.mismatchCount`, `trueHeads_wythoffSubst_duration`,
  `card_not_headAndShiftMatch_during_wythoffSubst`, `tendsto_mismatchCount_div`.

## Source correspondence

* `properties.tex` lines 118–126: `wythoffUpdate`, `length_wythoffUpdate`.
* `bitstrings.tex` lines 3–19: `IsBalanced`, `exists_balanced_wythoffUpdate`.
* `bitstrings.tex` lines 21–35: `wythoffSubst`, `wythoffUpdate_iter_eq_wythoffSubst`,
  `head?_wythoffSubst` through `exists_prefix_wythoffSubst_of_not_ends_zero`.
* `bitstrings.tex` lines 43–143: `IsBelow`,
  `IsAbove`, `IsBetween`, `areaBetween`, `areaBetween_example_ten`,
  `isBetween_wythoffSubst_of_isBetween`, `isBetween_of_isBetween_wythoffSubst`,
  `areaBetween_wythoffSubst`.
* `bitstrings.tex` lines 160–203: `IsDefect`, `DifferByDefects`,
  `differByDefects_iff_isBetween_disjoint_coords`, `defectCount_eq_areaBetween_of_differByDefects`,
  `isBetween_strict_order_of_differByDefects`.
* `bitstrings.tex` lines 206–283 (`\label{fibmap}`, Defect Preservation): `backwardAreaMap_iterate`,
  `exists_differByDefects_wythoffSubst_iterate`, `exists_differByDefects_wythoffUpdate_iterate`,
  `differByDefects_wythoffSubst`, `defectCount_wythoffSubst`.

## Formalization Notes

All theorem and lemma statements in `bitstrings.tex` hold as stated. Minor typographical slips in
the informal proofs of `bitstrings.tex` are bypassed cleanly:
* Lines 77 and 85 consider suffixes with `k - l - 1` zeros (resp. `k - l` ones), which can be
  nonpositive for arbitrary witnessing prefixes; using `take (x + y + 1)` avoids that choice.
* Line 134 writes `x - y - (y - k)` for `(x - l) - (y + k) = x - y - (l + k)`.
* Lines 197 and 199 write `x + y - 1` for 1-based defect index `x + y + 1` and swap "ones"/"zeros".
-/

@[expose] public section

namespace WythoffNim

/-! ### Bitstring Counters -/

/-- Number of `false` (`0`) bits in a bitstring. -/
def countZeros (s : List Bool) : ℕ := s.count false
/-- Number of `true` (`1`) bits in a bitstring. -/
def countOnes (s : List Bool) : ℕ := s.count true

/-- Definitional unfolding of `countZeros`. -/
theorem countZeros_def (s : List Bool) : countZeros s = s.count false := rfl
/-- Definitional unfolding of `countOnes`. -/
theorem countOnes_def (s : List Bool) : countOnes s = s.count true := rfl
@[simp] theorem countZeros_nil : countZeros [] = 0 := rfl
@[simp] theorem countOnes_nil : countOnes [] = 0 := rfl
@[simp] theorem countZeros_cons (b : Bool) (s : List Bool) :
    countZeros (b :: s) = countZeros s + if b then 0 else 1 := by cases b <;> simp [countZeros]
@[simp] theorem countOnes_cons (b : Bool) (s : List Bool) :
    countOnes (b :: s) = countOnes s + if b then 1 else 0 := by cases b <;> simp [countOnes]
@[simp] theorem countZeros_append (s t : List Bool) :
    countZeros (s ++ t) = countZeros s + countZeros t := by simp [countZeros, List.count_append]
@[simp] theorem countOnes_append (s t : List Bool) :
    countOnes (s ++ t) = countOnes s + countOnes t := by simp [countOnes, List.count_append]
@[simp] theorem countZeros_add_countOnes (s : List Bool) :
    countZeros s + countOnes s = s.length := by
  induction s with | nil => simp | cons b _ ih => cases b <;> simp <;> omega

/-- The number of `0` bits in `s` is at most `s.length`. -/
theorem countZeros_le_length (s : List Bool) : countZeros s ≤ s.length := by
  have := countZeros_add_countOnes s; omega
/-- The number of `1` bits in `s` is at most `s.length`. -/
theorem countOnes_le_length (s : List Bool) : countOnes s ≤ s.length := by
  have := countZeros_add_countOnes s; omega
/-- Prefix monotonicity for `countZeros`. -/
theorem countZeros_le_of_prefix {p s : List Bool} (hp : p <+: s) : countZeros p ≤ countZeros s := by
  rcases hp with ⟨r, rfl⟩; simp
/-- Prefix monotonicity for `countOnes`. -/
theorem countOnes_le_of_prefix {p s : List Bool} (hp : p <+: s) : countOnes p ≤ countOnes s := by
  rcases hp with ⟨r, rfl⟩; simp

private theorem eq_take_of_prefix {p s : List Bool} (hp : p <+: s) : s.take p.length = p := by
  rcases hp with ⟨r, rfl⟩; simp
private theorem prefix_of_prefix_le_length {p q s : List Bool}
    (hp : p <+: s) (hq : q <+: s) (hlen : p.length ≤ q.length) : p <+: q := by
  rcases hp with ⟨r₁, h₁⟩; rcases hq with ⟨r₂, h₂⟩
  have htake := congrArg (List.take p.length) (h₁.trans h₂.symm)
  simp only [List.take_left, List.take_append_of_le_length hlen] at htake
  exact htake ▸ List.take_prefix p.length q
private theorem countZeros_take_succ {s : List Bool} {i : ℕ} (hi : i < s.length) :
    countZeros (s.take (i + 1)) = countZeros (s.take i) + if s[i] then 0 else 1 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]; cases s[i] <;> simp
private theorem countOnes_take_succ {s : List Bool} {i : ℕ} (hi : i < s.length) :
    countOnes (s.take (i + 1)) = countOnes (s.take i) + if s[i] then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]; cases s[i] <;> simp

/-! ### Wythoff Update and Substitution -/

/-- One step of the Wythoff string update rule (`[] ↦ []`, `0r ↦ 1r0`, `1r ↦ r01`). -/
def wythoffUpdate : List Bool → List Bool
  | [] => []
  | false :: r => true :: (r ++ [false])
  | true :: r => r ++ [false, true]

/-- The substitution morphism `w` sending `0 ↦ 001` and `1 ↦ 01`. -/
def wythoffSubst (s : List Bool) : List Bool :=
  s.flatMap fun b ↦ if b then [false, true] else [false, false, true]

@[simp] theorem wythoffUpdate_nil : wythoffUpdate [] = [] := rfl
@[simp] theorem wythoffUpdate_cons_false (r : List Bool) :
    wythoffUpdate (false :: r) = true :: (r ++ [false]) := rfl
@[simp] theorem wythoffUpdate_cons_true (r : List Bool) :
    wythoffUpdate (true :: r) = r ++ [false, true] := rfl
@[simp] theorem wythoffSubst_nil : wythoffSubst [] = [] := rfl
@[simp] theorem wythoffSubst_cons_false (r : List Bool) :
    wythoffSubst (false :: r) = false :: false :: true :: wythoffSubst r := rfl
@[simp] theorem wythoffSubst_cons_true (r : List Bool) :
    wythoffSubst (true :: r) = false :: true :: wythoffSubst r := rfl
@[simp] theorem wythoffSubst_append (s t : List Bool) :
    wythoffSubst (s ++ t) = wythoffSubst s ++ wythoffSubst t := by simp [wythoffSubst]

/-- Non-empty strings stay non-empty under `wythoffUpdate`. -/
theorem wythoffUpdate_ne_nil {s : List Bool} (hs : s ≠ []) : wythoffUpdate s ≠ [] := by
  cases s with | nil => exact absurd rfl hs | cons b _ => cases b <;> simp
@[simp] theorem wythoffUpdate_eq_nil_iff {s : List Bool} : wythoffUpdate s = [] ↔ s = [] := by
  cases s with | nil => simp | cons b _ => cases b <;> simp

/-- A Wythoff update increases the length of any non-empty bitstring by `1`. -/
theorem length_wythoffUpdate {s : List Bool} (hs : s ≠ []) :
    (wythoffUpdate s).length = s.length + 1 := by
  cases s with | nil => exact absurd rfl hs | cons b _ => cases b <;> simp

/-- Length of an iterated Wythoff update for non-empty strings. -/
theorem length_wythoffUpdate_iterate {s : List Bool} (hs : s ≠ []) (k : ℕ) :
    (wythoffUpdate^[k] s).length = s.length + k := by
  induction k with | zero => simp | succ k ih =>
    have hne : wythoffUpdate^[k] s ≠ [] := fun h ↦ by
      rw [h] at ih; simp at ih; exact hs (List.length_eq_zero_iff.mp (by omega))
    rw [Function.iterate_succ_apply', length_wythoffUpdate hne, ih]; omega

/-- Equal-length strings keep equal lengths under iterated Wythoff updates. -/
theorem length_wythoffUpdate_iterate_eq {s t : List Bool} (hlen : s.length = t.length) (k : ℕ) :
    (wythoffUpdate^[k] s).length = (wythoffUpdate^[k] t).length := by
  by_cases hs : s = []
  · have ht : t = [] := List.length_eq_zero_iff.mp (by rw [← hlen, hs]; rfl)
    subst hs ht; simp [Function.iterate_fixed wythoffUpdate_nil]
  · exact (length_wythoffUpdate_iterate hs k).trans
      (hlen ▸ (length_wythoffUpdate_iterate
        (fun h ↦ hs (List.length_eq_zero_iff.mp (by rw [hlen, h]; rfl))) k).symm)

/-- Change in the number of `1` bits after one Wythoff update. -/
theorem countOnes_wythoffUpdate (s : List Bool) :
    countOnes (wythoffUpdate s) = countOnes s + if s.head? = some false then 1 else 0 := by
  cases s with | nil => simp | cons b _ => cases b <;> simp
/-- Change in the number of `0` bits after one Wythoff update. -/
theorem countZeros_wythoffUpdate (s : List Bool) :
    countZeros (wythoffUpdate s) = countZeros s + if s.head? = some true then 1 else 0 := by
  cases s with | nil => simp | cons b _ => cases b <;> simp

private theorem wythoffUpdate_bit_step (b : Bool) (r acc : List Bool) :
    wythoffUpdate^[if b then 1 else 2] ((b :: r) ++ acc) = r ++ (acc ++ wythoffSubst [b]) := by
  cases b <;> simp [Function.iterate_succ_apply']
private theorem wythoffUpdate_iter_append (p acc : List Bool) :
    wythoffUpdate^[2 * countZeros p + countOnes p] (p ++ acc) = acc ++ wythoffSubst p := by
  induction p generalizing acc with | nil => simp | cons b r ih =>
    have hk : 2 * countZeros (b :: r) + countOnes (b :: r) =
        (2 * countZeros r + countOnes r) + if b then 1 else 2 := by cases b <;> simp <;> omega
    rw [hk, Function.iterate_add_apply, wythoffUpdate_bit_step, ih, List.append_assoc,
      ← wythoffSubst_append]; rfl

/-- Applying `2 * 0_s + 1_s` Wythoff updates to `s` yields `wythoffSubst s`. -/
theorem wythoffUpdate_iter_eq_wythoffSubst (s : List Bool) :
    wythoffUpdate^[2 * countZeros s + countOnes s] s = wythoffSubst s := by
  simpa using wythoffUpdate_iter_append s []
@[simp] theorem wythoffSubst_eq_nil_iff {s : List Bool} : wythoffSubst s = [] ↔ s = [] := by
  cases s with | nil => simp | cons b _ => cases b <;> simp

/-- Prefix preservation under `wythoffSubst`. -/
theorem wythoffSubst_prefix {p s : List Bool} (hp : p <+: s) :
    wythoffSubst p <+: wythoffSubst s := by
  rcases hp with ⟨r, rfl⟩; rw [wythoffSubst_append]; exact List.prefix_append _ _
/-- For any nonempty `s`, the first bit of `wythoffSubst s` is `0` (`false`). -/
theorem head?_wythoffSubst {s : List Bool} (hs : s ≠ []) : (wythoffSubst s).head? = some false := by
  cases s with | nil => exact absurd rfl hs | cons b _ => cases b <;> simp
/-- For any nonempty `s`, the last bit of `wythoffSubst s` is `1` (`true`). -/
theorem getLast?_wythoffSubst {s : List Bool} (hs : s ≠ []) :
    (wythoffSubst s).getLast? = some true := by
  induction s with | nil => exact absurd rfl hs | cons b r ih =>
    by_cases hr : r = []
    · subst hr; cases b <;> simp
    · rw [show wythoffSubst (b :: r) = wythoffSubst [b] ++ wythoffSubst r by cases b <;> rfl,
        List.getLast?_append_of_ne_nil _ (mt wythoffSubst_eq_nil_iff.mp hr)]; exact ih hr

/-- No two consecutive characters of `wythoffSubst s` are both `1`. -/
theorem wythoffSubst_no_adj_ones (s : List Bool) (i : ℕ) :
    ¬ ((wythoffSubst s)[i]? = some true ∧ (wythoffSubst s)[i + 1]? = some true) := by
  have h0 : ∀ u, (wythoffSubst u)[0]? ≠ some true := fun u ↦ by
    cases u with | nil => simp | cons b _ => cases b <;> simp
  induction s generalizing i with | nil => simp | cons b r ih =>
    cases b <;> [rcases i with _ | _ | _ | k; rcases i with _ | _ | k] <;> simp [h0 r, ih]

/-- No three consecutive characters of `wythoffSubst s` are all `0`. -/
theorem wythoffSubst_no_three_zeros (s : List Bool) (i : ℕ) :
    ¬ ((wythoffSubst s)[i]? = some false ∧
        (wythoffSubst s)[i + 1]? = some false ∧ (wythoffSubst s)[i + 2]? = some false) := by
  induction s generalizing i with | nil => simp | cons b r ih =>
    cases b <;> [rcases i with _ | _ | _ | k; rcases i with _ | _ | k] <;> simp [ih]

/-- Number of `0` bits in `wythoffSubst s`. -/
theorem countZeros_wythoffSubst (s : List Bool) :
    countZeros (wythoffSubst s) = 2 * countZeros s + countOnes s := by
  induction s with | nil => simp | cons b r ih =>
    have := countZeros_add_countOnes r; cases b <;> simp [ih] <;> omega
/-- Number of `1` bits in `wythoffSubst s`. -/
theorem countOnes_wythoffSubst (s : List Bool) :
    countOnes (wythoffSubst s) = countZeros s + countOnes s := by
  induction s with | nil => simp | cons b r ih =>
    have := countZeros_add_countOnes r; cases b <;> simp [ih] <;> omega
/-- The number of `1` bits in `wythoffSubst s` equals `s.length`. -/
theorem countOnes_wythoffSubst_eq_length (s : List Bool) :
    countOnes (wythoffSubst s) = s.length := by
  rw [countOnes_wythoffSubst, countZeros_add_countOnes]
/-- Total length formula for `wythoffSubst s`. -/
theorem length_wythoffSubst (s : List Bool) :
    (wythoffSubst s).length = 3 * countZeros s + 2 * countOnes s := by
  rw [← countZeros_add_countOnes (wythoffSubst s), countZeros_wythoffSubst, countOnes_wythoffSubst]
  omega
/-- Recovering `countZeros s` from `wythoffSubst s`. -/
theorem countZeros_eq_sub_wythoffSubst (s : List Bool) :
    countZeros s = countZeros (wythoffSubst s) - countOnes (wythoffSubst s) := by
  rw [countZeros_wythoffSubst, countOnes_wythoffSubst]; omega
/-- Recovering `countOnes s` from `wythoffSubst s`. -/
theorem countOnes_eq_sub_wythoffSubst (s : List Bool) :
    countOnes s = 2 * countOnes (wythoffSubst s) - countZeros (wythoffSubst s) := by
  rw [countZeros_wythoffSubst, countOnes_wythoffSubst]; omega

/-- Any prefix of `wythoffSubst s` not ending in `0` is `wythoffSubst σ` for a prefix `σ` of `s`. -/
theorem exists_prefix_wythoffSubst_of_not_ends_zero {s p : List Bool}
    (hp : p <+: wythoffSubst s) (hlast : p.getLast? ≠ some false) :
    ∃ σ, σ <+: s ∧ wythoffSubst σ = p := by
  induction s generalizing p with
  | nil => rw [wythoffSubst_nil, List.prefix_nil] at hp; exact ⟨[], by simp, by simp [hp]⟩
  | cons b r ih =>
    by_cases hp0 : p = []
    · exact ⟨[], by simp, by simp [hp0]⟩
    · rw [show wythoffSubst (b :: r) = wythoffSubst [b] ++ wythoffSubst r by cases b <;> rfl] at hp
      have hge : (wythoffSubst [b]).length ≤ p.length := by
        by_contra hlt
        obtain ⟨_, hsuf⟩ := prefix_of_prefix_le_length hp (List.prefix_append _ _) (by omega)
        apply hlast
        cases b <;> rcases p with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;>
          simp_all [wythoffSubst]
      obtain ⟨q, hqeq⟩ := prefix_of_prefix_le_length (List.prefix_append _ _) hp hge
      have hqpref : q <+: wythoffSubst r := by
        rcases hp with ⟨suf, hsuf⟩; rw [← hqeq, List.append_assoc] at hsuf
        exact ⟨suf, List.append_cancel_left hsuf⟩
      have hqlast : q.getLast? ≠ some false := fun hqf ↦ by
        cases hq : q with | nil => simp [hq] at hqf | cons x xs =>
          apply hlast; rw [← hqeq, hq, List.getLast?_append_of_ne_nil _ (by simp)]
          simpa [hq] using hqf
      obtain ⟨σ, hσ, hσeq⟩ := ih hqpref hqlast
      exact ⟨b :: σ, List.cons_prefix_cons.mpr ⟨rfl, hσ⟩, by cases b <;> simp [← hqeq, hσeq]⟩

/-! ### Balanced Bitstrings -/

/-- Two bitstrings are balanced if they have equal length and equal numbers of `1` bits. -/
def IsBalanced (s t : List Bool) : Prop := s.length = t.length ∧ countOnes s = countOnes t
/-- Definitional characterization of `IsBalanced`. -/
theorem isBalanced_iff (s t : List Bool) :
    IsBalanced s t ↔ s.length = t.length ∧ countOnes s = countOnes t := Iff.rfl

/-- Decidability of `IsBalanced`. -/
instance instDecidableIsBalanced (s t : List Bool) : Decidable (IsBalanced s t) :=
  decidable_of_iff _ (isBalanced_iff s t).symm

/-- Symmetry of `IsBalanced`. -/
theorem IsBalanced.symm {s t : List Bool} (h : IsBalanced s t) : IsBalanced t s :=
  ⟨h.1.symm, h.2.symm⟩
/-- Reflexivity of `IsBalanced`. -/
theorem IsBalanced.refl (s : List Bool) : IsBalanced s s := ⟨rfl, rfl⟩
/-- Transitivity of `IsBalanced`. -/
theorem IsBalanced.trans {s t u : List Bool} (h₁ : IsBalanced s t) (h₂ : IsBalanced t u) :
    IsBalanced s u := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
/-- Equal lengths of balanced bitstrings. -/
theorem IsBalanced.length_eq {s t : List Bool} (h : IsBalanced s t) : s.length = t.length := h.1
/-- Equal `1`-bit counts of balanced bitstrings. -/
theorem IsBalanced.countOnes_eq {s t : List Bool} (h : IsBalanced s t) :
    countOnes s = countOnes t := h.2
/-- Equal `0`-bit counts of balanced bitstrings. -/
theorem IsBalanced.countZeros_eq {s t : List Bool} (h : IsBalanced s t) :
    countZeros s = countZeros t := by
  have := countZeros_add_countOnes s; have := countZeros_add_countOnes t
  have := h.1; have := h.2; omega

/-- Substitution `wythoffSubst` preserves balancedness. -/
theorem IsBalanced.wythoffSubst {s t : List Bool} (h : IsBalanced s t) :
    IsBalanced (wythoffSubst s) (wythoffSubst t) :=
  ⟨by rw [length_wythoffSubst, length_wythoffSubst, h.countZeros_eq, h.countOnes_eq],
   by rw [countOnes_wythoffSubst_eq_length, countOnes_wythoffSubst_eq_length, h.length_eq]⟩

private theorem exists_balanced_wythoffUpdate_aux :
    ∀ (δ : ℕ) (s t : List Bool), s.length = t.length → countOnes s ≤ countOnes t →
      countOnes t - countOnes s = δ →
      ∃ k : ℕ, IsBalanced (wythoffUpdate^[k] s) (wythoffUpdate^[k] t) := by
  have hmono : ∀ u {m n},
      m ≤ n → countOnes (wythoffUpdate^[m] u) ≤ countOnes (wythoffUpdate^[n] u) :=
    fun u {m n} hmn ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hmn; rw [Function.iterate_add_apply]
      induction k with | zero => simp | succ k _ =>
        rw [Function.iterate_succ_apply']
        have := countOnes_wythoffUpdate (wythoffUpdate^[k] (wythoffUpdate^[m] u)); omega
  have hivt : ∀ {f : ℕ → ℤ} {K : ℕ}, 0 ≤ f 0 → f K ≤ 0 → (∀ k, |f (k + 1) - f k| ≤ 1) →
      ∃ k ≤ K, f k = 0 := fun {f K} h0 hK hstep ↦ by
    induction K with | zero => exact ⟨0, le_rfl, le_antisymm hK h0⟩ | succ K ih =>
      by_cases hK' : f K ≤ 0
      · obtain ⟨k, hk, hfk⟩ := ih hK'; exact ⟨k, Nat.le_succ_of_le hk, hfk⟩
      · have := abs_le.mp (hstep K); exact ⟨K + 1, le_rfl, by omega⟩
  have hpref : ∀ {u : List Bool} {m : ℕ}, m + 1 ≤ countZeros u →
      ∃ p suf, u = p ++ (false :: suf) ∧ countZeros p = m := fun {u} ↦ by
    induction u with | nil => simp | cons b r ih => cases b with
      | false => intro m hm; cases m with
        | zero => exact ⟨[], r, rfl, rfl⟩
        | succ m => obtain ⟨p, suf, hreq, hp⟩ := ih (by simp at hm; omega)
                    exact ⟨false :: p, suf, by simp [hreq], by simp [hp]⟩
      | true => intro m hm; obtain ⟨p, suf, hreq, hp⟩ := ih (by simp at hm; omega)
                exact ⟨true :: p, suf, by simp [hreq], by simp [hp]⟩
  intro δ; induction δ using Nat.strongRecOn with | ind δ ih =>
  intro s t hlen hle hδ
  by_cases heq : countOnes s = countOnes t
  · exact ⟨0, hlen, heq⟩
  · have h0 : countZeros t < countZeros s := by
      have := countZeros_add_countOnes s; have := countZeros_add_countOnes t; omega
    obtain ⟨p, suf, hs_eq, hp0⟩ := hpref (Nat.succ_le_of_lt h0)
    have hones_s : countOnes s = countOnes p + countOnes suf := by
      have := congrArg countOnes hs_eq; simp at this; omega
    let k₀ := 2 * countZeros p + countOnes p; let K := 2 * countZeros t + countOnes t
    have hs_k01 : countOnes (wythoffUpdate^[k₀ + 1] s) = countOnes s + countZeros t + 1 := by
      have hiter : wythoffUpdate^[k₀] s = false :: (suf ++ wythoffSubst p) := by
        conv_lhs => rw [hs_eq]
        simpa [k₀] using wythoffUpdate_iter_append p (false :: suf)
      rw [Function.iterate_succ_apply', hiter, wythoffUpdate_cons_false, countOnes_cons,
        countOnes_append, countOnes_append, countOnes_wythoffSubst]; simp [hp0, hones_s]; omega
    have hsK_ge : countOnes s + countZeros t + 1 ≤ countOnes (wythoffUpdate^[K] s) :=
      hs_k01 ▸ hmono s (by dsimp [k₀, K]; omega)
    have htK_eq : countOnes (wythoffUpdate^[K] t) = countOnes t + countZeros t := by
      dsimp [K]; rw [wythoffUpdate_iter_eq_wythoffSubst, countOnes_wythoffSubst]; omega
    let sK := wythoffUpdate^[K] s; let tK := wythoffUpdate^[K] t
    by_cases hcross : countOnes tK ≤ countOnes sK
    · let f : ℕ → ℤ := fun k ↦
        (countOnes (wythoffUpdate^[k] t) : ℤ) - (countOnes (wythoffUpdate^[k] s) : ℤ)
      have hstep : ∀ k, |f (k + 1) - f k| ≤ 1 := fun k ↦ by
        simp only [f, Function.iterate_succ_apply', countOnes_wythoffUpdate]
        rcases (wythoffUpdate^[k] t).head? with _ | (_ | _) <;>
          rcases (wythoffUpdate^[k] s).head? with _ | (_ | _) <;> simp
      obtain ⟨k, _, hfk⟩ := hivt (by dsimp [f]; omega)
        (by dsimp [f]; change (countOnes tK : ℤ) - (countOnes sK : ℤ) ≤ 0; omega) hstep
      exact ⟨k, length_wythoffUpdate_iterate_eq hlen k, by dsimp [f] at hfk; omega⟩
    · obtain ⟨k', hk'⟩ := ih (countOnes tK - countOnes sK)
        (by change countOnes (wythoffUpdate^[K] t) - countOnes (wythoffUpdate^[K] s) < δ
            rw [htK_eq]; omega)
        sK tK (length_wythoffUpdate_iterate_eq hlen K) (by omega) rfl
      exact ⟨k' + K, by simpa [sK, tK, Function.iterate_add_apply] using hk'⟩

/-- Repeatedly applying `wythoffUpdate` to two bitstrings of equal length eventually yields
balanced bitstrings. -/
theorem exists_balanced_wythoffUpdate {s t : List Bool} (hlen : s.length = t.length) :
    ∃ k : ℕ, IsBalanced (wythoffUpdate^[k] s) (wythoffUpdate^[k] t) := by
  by_cases h : countOnes s ≤ countOnes t
  · exact exists_balanced_wythoffUpdate_aux (countOnes t - countOnes s) s t hlen h rfl
  · obtain ⟨k, hk⟩ := exists_balanced_wythoffUpdate_aux
      (countOnes s - countOnes t) t s hlen.symm (by omega) rfl
    exact ⟨k, hk.symm⟩

/-! ### Units of Area, Forward/Backward Maps, and Area Invariance -/

/-- `(x, y)` lies below `s` if a prefix of `s` has at most `x` zeros and at least `y + 1` ones. -/
def IsBelow (p : ℤ × ℤ) (s : List Bool) : Prop :=
  ∃ pre, pre <+: s ∧ (countZeros pre : ℤ) ≤ p.1 ∧ p.2 + 1 ≤ (countOnes pre : ℤ)
/-- `(x, y)` lies above `s` if a prefix of `s` has at most `y` ones and at least `x + 1` zeros. -/
def IsAbove (p : ℤ × ℤ) (s : List Bool) : Prop :=
  ∃ pre, pre <+: s ∧ (countOnes pre : ℤ) ≤ p.2 ∧ p.1 + 1 ≤ (countZeros pre : ℤ)
/-- `(x, y)` lies between `s` and `t` if it is above one and below the other. -/
def IsBetween (p : ℤ × ℤ) (s t : List Bool) : Prop :=
  (IsAbove p s ∧ IsBelow p t) ∨ (IsBelow p s ∧ IsAbove p t)

/-- Definitional characterization of `IsBelow`. -/
theorem isBelow_iff (p : ℤ × ℤ) (s : List Bool) : IsBelow p s ↔
    ∃ pre, pre <+: s ∧ (countZeros pre : ℤ) ≤ p.1 ∧ p.2 + 1 ≤ (countOnes pre : ℤ) := Iff.rfl
/-- Definitional characterization of `IsAbove`. -/
theorem isAbove_iff (p : ℤ × ℤ) (s : List Bool) : IsAbove p s ↔
    ∃ pre, pre <+: s ∧ (countOnes pre : ℤ) ≤ p.2 ∧ p.1 + 1 ≤ (countZeros pre : ℤ) := Iff.rfl
/-- Definitional characterization of `IsBetween`. -/
theorem isBetween_iff (p : ℤ × ℤ) (s t : List Bool) :
    IsBetween p s t ↔ (IsAbove p s ∧ IsBelow p t) ∨ (IsBelow p s ∧ IsAbove p t) := Iff.rfl

/-- Symmetry of `IsBetween`. -/
theorem IsBetween.symm {p : ℤ × ℤ} {s t : List Bool} (h : IsBetween p s t) : IsBetween p t s := by
  rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> [exact Or.inr ⟨hb, ha⟩; exact Or.inl ⟨ha, hb⟩]

/-- Bounded-length characterization of `IsBelow` via `s.take k`. -/
theorem isBelow_iff_exists_take (p : ℤ × ℤ) (s : List Bool) :
    IsBelow p s ↔ ∃ k ∈ Finset.range (s.length + 1),
      (countZeros (s.take k) : ℤ) ≤ p.1 ∧ p.2 + 1 ≤ (countOnes (s.take k) : ℤ) :=
  ⟨fun ⟨pre, hp, hz, ho⟩ ↦ ⟨pre.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hp.length_le),
      by rw [eq_take_of_prefix hp]; exact ⟨hz, ho⟩⟩,
    fun ⟨k, _, h⟩ ↦ ⟨s.take k, List.take_prefix k s, h⟩⟩
/-- Bounded-length characterization of `IsAbove` via `s.take k`. -/
theorem isAbove_iff_exists_take (p : ℤ × ℤ) (s : List Bool) :
    IsAbove p s ↔ ∃ k ∈ Finset.range (s.length + 1),
      (countOnes (s.take k) : ℤ) ≤ p.2 ∧ p.1 + 1 ≤ (countZeros (s.take k) : ℤ) :=
  ⟨fun ⟨pre, hp, ho, hz⟩ ↦ ⟨pre.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hp.length_le),
      by rw [eq_take_of_prefix hp]; exact ⟨ho, hz⟩⟩,
    fun ⟨k, _, h⟩ ↦ ⟨s.take k, List.take_prefix k s, h⟩⟩

/-- Decidability of `IsBelow`. -/
instance instDecidableIsBelow (p : ℤ × ℤ) (s : List Bool) : Decidable (IsBelow p s) :=
  decidable_of_iff _ (isBelow_iff_exists_take p s).symm
/-- Decidability of `IsAbove`. -/
instance instDecidableIsAbove (p : ℤ × ℤ) (s : List Bool) : Decidable (IsAbove p s) :=
  decidable_of_iff _ (isAbove_iff_exists_take p s).symm
/-- Decidability of `IsBetween`. -/
instance instDecidableIsBetween (p : ℤ × ℤ) (s t : List Bool) : Decidable (IsBetween p s t) :=
  inferInstanceAs (Decidable ((IsAbove p s ∧ IsBelow p t) ∨ (IsBelow p s ∧ IsAbove p t)))

/-- A unit square cannot simultaneously lie above and below the same bitstring. -/
theorem not_isAbove_and_isBelow {p : ℤ × ℤ} {s : List Bool} : ¬ (IsAbove p s ∧ IsBelow p s) := by
  rintro ⟨⟨p₁, hp₁, ho₁, hz₁⟩, ⟨p₂, hp₂, hz₂, ho₂⟩⟩
  rcases le_total p₁.length p₂.length with hlen | hlen
  · have := countZeros_le_of_prefix (prefix_of_prefix_le_length hp₁ hp₂ hlen); omega
  · have := countOnes_le_of_prefix (prefix_of_prefix_le_length hp₂ hp₁ hlen); omega

/-- Coordinate bounds implied by `IsBelow`. -/
theorem isBelow_bounds {p : ℤ × ℤ} {s : List Bool} (h : IsBelow p s) :
    0 ≤ p.1 ∧ p.2 + 1 ≤ (countOnes s : ℤ) := by
  rcases h with ⟨pre, hpre, _, _⟩; have := countOnes_le_of_prefix hpre; omega
/-- Coordinate bounds implied by `IsAbove`. -/
theorem isAbove_bounds {p : ℤ × ℤ} {s : List Bool} (h : IsAbove p s) :
    0 ≤ p.2 ∧ p.1 + 1 ≤ (countZeros s : ℤ) := by
  rcases h with ⟨pre, hpre, _, _⟩; have := countZeros_le_of_prefix hpre; omega
/-- Coordinate bounds for any unit square between two balanced bitstrings. -/
theorem isBetween_bounds {p : ℤ × ℤ} {s t : List Bool}
    (hbal : IsBalanced s t) (hbet : IsBetween p s t) :
    0 ≤ p.1 ∧ p.1 < (countZeros s : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < (countOnes s : ℤ) := by
  rcases hbet with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · have := isAbove_bounds ha; have := isBelow_bounds hb; have := hbal.countOnes_eq; omega
  · have := isBelow_bounds hb; have := isAbove_bounds ha
    have := hbal.countZeros_eq; have := hbal.countOnes_eq; omega

/-- Finite set of lattice unit squares between `s` and `t`. -/
def areaCells (s t : List Bool) : Finset (ℤ × ℤ) :=
  (Finset.Ico (0 : ℤ) (countZeros s) ×ˢ Finset.Ico (0 : ℤ) (countOnes s)).filter
    fun p ↦ IsBetween p s t
/-- Definitional unfolding of `areaCells`. -/
theorem areaCells_def (s t : List Bool) : areaCells s t =
    (Finset.Ico (0 : ℤ) (countZeros s) ×ˢ Finset.Ico (0 : ℤ) (countOnes s)).filter
      fun p ↦ IsBetween p s t := rfl
/-- Number of unit squares of area between two balanced bitstrings. -/
def areaBetween (s t : List Bool) : ℕ := (areaCells s t).card
/-- Definitional unfolding of `areaBetween`. -/
theorem areaBetween_def (s t : List Bool) : areaBetween s t = (areaCells s t).card := rfl

/-- Membership characterization for `areaCells` when `s` and `t` are balanced. -/
theorem mem_areaCells_iff {s t : List Bool} (hbal : IsBalanced s t) {p : ℤ × ℤ} :
    p ∈ areaCells s t ↔ IsBetween p s t := by
  simp only [areaCells, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
  exact ⟨fun h ↦ h.2, fun h ↦
    let ⟨hx0, hx1, hy0, hy1⟩ := isBetween_bounds hbal h; ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, h⟩⟩

/-- Forward coordinate map `(x, y) ↦ (2x + y + 1, x + y)` induced by `wythoffSubst`. -/
def forwardAreaMap (p : ℤ × ℤ) : ℤ × ℤ := (2 * p.1 + p.2 + 1, p.1 + p.2)
/-- Backward area coordinate map `(x, y) ↦ (x - y - 1, 2y - x + 1)` inverse to `forwardAreaMap`. -/
def backwardAreaMap (p : ℤ × ℤ) : ℤ × ℤ := (p.1 - p.2 - 1, 2 * p.2 - p.1 + 1)
/-- Definitional unfolding of `forwardAreaMap`. -/
theorem forwardAreaMap_def (p : ℤ × ℤ) : forwardAreaMap p = (2 * p.1 + p.2 + 1, p.1 + p.2) := rfl
/-- Definitional unfolding of `backwardAreaMap`. -/
theorem backwardAreaMap_def (p : ℤ × ℤ) :
    backwardAreaMap p = (p.1 - p.2 - 1, 2 * p.2 - p.1 + 1) := rfl
@[simp] theorem backwardAreaMap_forwardAreaMap (p : ℤ × ℤ) :
    backwardAreaMap (forwardAreaMap p) = p := by
  ext <;> simp [forwardAreaMap, backwardAreaMap] <;> ring
@[simp] theorem forwardAreaMap_backwardAreaMap (p : ℤ × ℤ) :
    forwardAreaMap (backwardAreaMap p) = p := by
  ext <;> simp [forwardAreaMap, backwardAreaMap] <;> ring

/-- Injectivity of `forwardAreaMap`. -/
theorem forwardAreaMap_injective : Function.Injective forwardAreaMap := fun _ _ h ↦ by
  simpa using congrArg backwardAreaMap h
/-- Injectivity of `backwardAreaMap`. -/
theorem backwardAreaMap_injective : Function.Injective backwardAreaMap := fun _ _ h ↦ by
  simpa using congrArg forwardAreaMap h

private theorem isAbove_and_isBelow_forwardAreaMap {s t : List Bool} (hbal : IsBalanced s t)
    {p : ℤ × ℤ} (hs : IsAbove p s) (ht : IsBelow p t) :
    IsAbove (forwardAreaMap p) (wythoffSubst s) ∧ IsBelow (forwardAreaMap p) (wythoffSubst t) := by
  have ⟨hx0, _, hy0, _⟩ := isBetween_bounds hbal (Or.inl ⟨hs, ht⟩)
  let n : ℕ := (p.1 + p.2 + 1).toNat
  have hn_int : (n : ℤ) = p.1 + p.2 + 1 := Int.toNat_of_nonneg (by omega)
  have hlen_s : n ≤ s.length := by have := countZeros_add_countOnes s; omega
  have hs₀_len : (s.take n).length = n := List.length_take_of_le hlen_s
  have ht₀_len : (t.take n).length = n := List.length_take_of_le (hbal.length_eq ▸ hlen_s)
  have hs₀_ne : s.take n ≠ [] := fun h ↦ by rw [h] at hs₀_len; simp at hs₀_len; omega
  have := countZeros_add_countOnes (s.take n); have := countZeros_add_countOnes (t.take n)
  have hs₀_zeros : p.1 + 1 ≤ (countZeros (s.take n) : ℤ) := by
    rcases hs with ⟨s', hs', _, _⟩; rcases le_total s'.length n with h | h
    · have := countZeros_le_of_prefix
        (prefix_of_prefix_le_length hs' (List.take_prefix n s) (by omega)); omega
    · have := countOnes_le_of_prefix
        (prefix_of_prefix_le_length (List.take_prefix n s) hs' (by omega)); omega
  have ht₀_zeros : (countZeros (t.take n) : ℤ) ≤ p.1 := by
    rcases ht with ⟨t', ht', _, _⟩; rcases le_total n t'.length with h | h
    · have := countZeros_le_of_prefix
        (prefix_of_prefix_le_length (List.take_prefix n t) ht' (by omega)); omega
    · have := countOnes_le_of_prefix
        (prefix_of_prefix_le_length ht' (List.take_prefix n t) (by omega)); omega
  have hsplit := List.dropLast_append_getLast? true (getLast?_wythoffSubst hs₀_ne)
  have hc1 : countOnes (wythoffSubst (s.take n)).dropLast + 1 =
      countOnes (wythoffSubst (s.take n)) := by simpa using congrArg countOnes hsplit
  have hc0 : countZeros (wythoffSubst (s.take n)).dropLast =
      countZeros (wythoffSubst (s.take n)) := by simpa using congrArg countZeros hsplit
  refine ⟨⟨(wythoffSubst (s.take n)).dropLast,
      List.IsPrefix.trans ⟨[true], hsplit⟩ (wythoffSubst_prefix (List.take_prefix n s)), ?_, ?_⟩,
    ⟨wythoffSubst (t.take n), wythoffSubst_prefix (List.take_prefix n t), ?_, ?_⟩⟩
  · rw [countOnes_wythoffSubst_eq_length, hs₀_len] at hc1
    change (countOnes (wythoffSubst (s.take n)).dropLast : ℤ) ≤ p.1 + p.2; omega
  · rw [hc0, countZeros_wythoffSubst]
    change (2 * p.1 + p.2 + 1) + 1 ≤ (2 * countZeros (s.take n) + countOnes (s.take n) : ℤ); omega
  · rw [countZeros_wythoffSubst]
    change (2 * countZeros (t.take n) + countOnes (t.take n) : ℤ) ≤ 2 * p.1 + p.2 + 1; omega
  · rw [countOnes_wythoffSubst_eq_length, ht₀_len]; change p.1 + p.2 + 1 ≤ (n : ℤ); omega

/-- `forwardAreaMap` maps units of area between balanced `s` and `t` to units of area between
`wythoffSubst s` and `wythoffSubst t`. -/
theorem isBetween_wythoffSubst_of_isBetween {s t : List Bool} (hbal : IsBalanced s t)
    {p : ℤ × ℤ} (hp : IsBetween p s t) :
    IsBetween (forwardAreaMap p) (wythoffSubst s) (wythoffSubst t) := by
  rcases hp with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact Or.inl (isAbove_and_isBelow_forwardAreaMap hbal hs ht)
  · exact Or.inr (isAbove_and_isBelow_forwardAreaMap hbal.symm ht hs).symm

private theorem exists_prefix_wythoffSubst_ends_true {s p : List Bool}
    (hs : s ≠ []) (hp : p <+: wythoffSubst s) :
    ∃ p', p' <+: wythoffSubst s ∧ p'.getLast? = some true ∧
      countZeros p ≤ countZeros p' ∧ countOnes p' ≤ countOnes p + 1 := by
  induction s generalizing p with | nil => exact absurd rfl hs | cons b r ih =>
    let blk := wythoffSubst [b]
    have hcons : wythoffSubst (b :: r) = blk ++ wythoffSubst r := by cases b <;> rfl
    have hblk_last : blk.getLast? = some true := by cases b <;> rfl
    have hblk_ones : countOnes blk = 1 := by cases b <;> simp [blk, wythoffSubst]
    rw [hcons] at hp ⊢
    by_cases hle : p.length ≤ blk.length
    · exact ⟨blk, List.prefix_append _ _, hblk_last,
        countZeros_le_of_prefix (prefix_of_prefix_le_length hp (List.prefix_append _ _) hle),
        by rw [hblk_ones]; omega⟩
    · have hr : r ≠ [] := fun h ↦ by
        subst h; rw [wythoffSubst_nil, List.append_nil] at hp; exact hle hp.length_le
      obtain ⟨q, hqeq⟩ := prefix_of_prefix_le_length (List.prefix_append _ _) hp (by omega)
      have hqpref : q <+: wythoffSubst r := by
        rcases hp with ⟨suf, hsuf⟩; rw [← hqeq, List.append_assoc] at hsuf
        exact ⟨suf, List.append_cancel_left hsuf⟩
      obtain ⟨q', ⟨suf', hsuf'⟩, hqlast, _, _⟩ := ih hr hqpref
      refine ⟨blk ++ q', ⟨suf', by rw [List.append_assoc, hsuf']⟩,
        by rw [List.getLast?_append_of_ne_nil _ (fun h ↦ by simp [h] at hqlast)]; exact hqlast,
        by rw [← hqeq, countZeros_append, countZeros_append]; omega,
        by rw [← hqeq, countOnes_append, countOnes_append]; omega⟩

private theorem isAbove_and_isBelow_backwardAreaMap {s t : List Bool} {p : ℤ × ℤ}
    (hs : IsAbove p (wythoffSubst s)) (ht : IsBelow p (wythoffSubst t)) :
    IsAbove (backwardAreaMap p) s ∧ IsBelow (backwardAreaMap p) t := by
  have hx0 : 0 ≤ p.1 := (isBelow_bounds ht).1; have hy0 : 0 ≤ p.2 := (isAbove_bounds hs).1
  rcases hs with ⟨s', hs', ho', hz'⟩; rcases ht with ⟨t', ht', hz_t, ho_t⟩
  have hs_ne : s ≠ [] := fun h ↦ by
    rw [h, wythoffSubst_nil, List.prefix_nil] at hs'; simp [hs'] at hz'; omega
  obtain ⟨s'', hs'', hslast, _, _⟩ := exists_prefix_wythoffSubst_ends_true hs_ne hs'
  obtain ⟨σ, hσ, hσeq⟩ := exists_prefix_wythoffSubst_of_not_ends_zero hs'' (by simp [hslast])
  have hex : ∀ q : List Bool, ∃ q', q' <+: q ∧ q'.getLast? ≠ some false ∧
      countOnes q' = countOnes q ∧ countZeros q' ≤ countZeros q := fun q ↦ by
    induction q using List.reverseRecOn with
    | nil => exact ⟨[], List.prefix_rfl, by simp, rfl, le_rfl⟩
    | append_singleton q a ih => cases a with
      | false =>
        obtain ⟨p', hp', hpl, h1, h0⟩ := ih
        exact ⟨p', hp'.trans (List.prefix_append q [false]), hpl, by simpa using h1, by simp; omega⟩
      | true => exact ⟨q ++ [true], List.prefix_rfl, by simp, rfl, le_rfl⟩
  obtain ⟨t'', ht''_sub, htlast, _, _⟩ := hex t'
  obtain ⟨τ, hτ, hτeq⟩ := exists_prefix_wythoffSubst_of_not_ends_zero (ht''_sub.trans ht') htlast
  have hs0 := hσeq ▸ countZeros_wythoffSubst σ; have hs1 := hσeq ▸ countOnes_wythoffSubst σ
  have ht0 := hτeq ▸ countZeros_wythoffSubst τ; have ht1 := hτeq ▸ countOnes_wythoffSubst τ
  exact ⟨⟨σ, hσ, by change (countOnes σ : ℤ) ≤ 2 * p.2 - p.1 + 1; omega,
      by change (p.1 - p.2 - 1) + 1 ≤ (countZeros σ : ℤ); omega⟩,
    ⟨τ, hτ, by change (countZeros τ : ℤ) ≤ p.1 - p.2 - 1; omega,
      by change (2 * p.2 - p.1 + 1) + 1 ≤ (countOnes τ : ℤ); omega⟩⟩

/-- `backwardAreaMap` maps units of area between `wythoffSubst s` and `wythoffSubst t` back to
units of area between `s` and `t`. -/
theorem isBetween_of_isBetween_wythoffSubst {s t : List Bool} {p : ℤ × ℤ}
    (hp : IsBetween p (wythoffSubst s) (wythoffSubst t)) : IsBetween (backwardAreaMap p) s t := by
  rcases hp with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact Or.inl (isAbove_and_isBelow_backwardAreaMap hs ht)
  · exact Or.inr (isAbove_and_isBelow_backwardAreaMap ht hs).symm

/-- Equivalence of `IsBetween` under `forwardAreaMap` and `wythoffSubst`. -/
theorem isBetween_wythoffSubst_iff {s t : List Bool} (hbal : IsBalanced s t) (p : ℤ × ℤ) :
    IsBetween (forwardAreaMap p) (wythoffSubst s) (wythoffSubst t) ↔ IsBetween p s t :=
  ⟨fun hp ↦ by simpa using isBetween_of_isBetween_wythoffSubst hp,
    isBetween_wythoffSubst_of_isBetween hbal⟩

/-- `wythoffSubst` preserves the area between two balanced bitstrings. -/
theorem areaBetween_wythoffSubst {s t : List Bool} (hbal : IsBalanced s t) :
    areaBetween (wythoffSubst s) (wythoffSubst t) = areaBetween s t := by
  symm; refine Finset.card_bij (fun p _ ↦ forwardAreaMap p)
    (fun p hp ↦ (mem_areaCells_iff hbal.wythoffSubst).mpr
      (isBetween_wythoffSubst_of_isBetween hbal ((mem_areaCells_iff hbal).mp hp)))
    (fun _ _ _ _ h ↦ forwardAreaMap_injective h)
    (fun q hq ↦ ⟨backwardAreaMap q, (mem_areaCells_iff hbal).mpr
      (isBetween_of_isBetween_wythoffSubst ((mem_areaCells_iff hbal.wythoffSubst).mp hq)), by simp⟩)

/-- Concrete area-`10` example for `00100111` and `11001100`, invariant under `wythoffSubst`. -/
theorem areaBetween_example_ten :
    let s := [false, false, true, false, false, true, true, true]
    let t := [true, true, false, false, true, true, false, false]
    areaBetween s t = 10 ∧ areaBetween (wythoffSubst s) (wythoffSubst t) = 10 := by
  intro s t
  have hbal : IsBalanced s t := by decide
  have hs : areaBetween s t = 10 := by decide
  exact ⟨hs, (areaBetween_wythoffSubst hbal).trans hs⟩

/-! ### Defects and Separation -/

/-- A 0-based index `i` is a defect between `s` and `t` if `i + 1 < s.length`, the prefixes of
length `i` are balanced, `s[i] ≠ t[i]`, `s[i] ≠ s[i + 1]`, and `s[i + 1] ≠ t[i + 1]`. -/
def IsDefect (s t : List Bool) (i : ℕ) : Prop :=
  i + 1 < s.length ∧ IsBalanced (s.take i) (t.take i) ∧
    s[i]? ≠ t[i]? ∧ s[i]? ≠ s[i + 1]? ∧ s[i + 1]? ≠ t[i + 1]?
/-- Definitional characterization of `IsDefect`. -/
theorem isDefect_iff (s t : List Bool) (i : ℕ) :
    IsDefect s t i ↔ i + 1 < s.length ∧ IsBalanced (s.take i) (t.take i) ∧
      s[i]? ≠ t[i]? ∧ s[i]? ≠ s[i + 1]? ∧ s[i + 1]? ≠ t[i + 1]? := Iff.rfl

/-- Decidability of `IsDefect`. -/
instance instDecidableIsDefect (s t : List Bool) (i : ℕ) : Decidable (IsDefect s t i) :=
  decidable_of_iff _ (isDefect_iff s t i).symm

private theorem isDefect_bits {s t : List Bool} (hlen : s.length = t.length) {i : ℕ}
    (h : IsDefect s t i) :
    t[i]'(by have := h.1; omega) = !s[i]'(by have := h.1; omega) ∧
    s[i + 1]'h.1 = !s[i]'(by have := h.1; omega) ∧
    t[i + 1]'(by have := h.1; omega) = s[i]'(by have := h.1; omega) := by
  rcases h with ⟨hi, _, h0, hs, h1⟩
  simp only [List.getElem?_eq_getElem (by omega : i < s.length),
    List.getElem?_eq_getElem (by omega : i < t.length),
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega : i + 1 < t.length)]
    at h0 hs h1
  cases hs0 : s[i] <;> cases hs1' : s[i + 1] <;>
    cases ht0 : t[i] <;> cases ht1' : t[i + 1] <;> simp_all

/-- Symmetry of `IsDefect` for equal-length bitstrings. -/
theorem IsDefect.symm {s t : List Bool} (hlen : s.length = t.length) {i : ℕ}
    (h : IsDefect s t i) : IsDefect t s i := by
  obtain ⟨ht0, hs1, ht1⟩ := isDefect_bits hlen h; have hi := h.1
  refine ⟨by omega, h.2.1.symm, ?_, ?_, ?_⟩ <;>
    simp only [List.getElem?_eq_getElem (by omega : i < s.length),
      List.getElem?_eq_getElem (by omega : i < t.length), List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (by omega : i + 1 < t.length), ht0, hs1, ht1] <;>
    cases hs0 : s[i] <;> simp

/-- At a defect `i`, the prefixes of length `i + 2` remain balanced. -/
theorem IsDefect.balanced_take_add_two {s t : List Bool} (hlen : s.length = t.length) {i : ℕ}
    (h : IsDefect s t i) : IsBalanced (s.take (i + 2)) (t.take (i + 2)) := by
  have hi := h.1; obtain ⟨ht0, hs1, ht1⟩ := isDefect_bits hlen h
  refine ⟨by simp [List.length_take_of_le (by omega : i + 2 ≤ s.length),
    List.length_take_of_le (by omega : i + 2 ≤ t.length)], ?_⟩
  rw [countOnes_take_succ hi, countOnes_take_succ (by omega : i < s.length),
    countOnes_take_succ (by omega : i + 1 < t.length),
    countOnes_take_succ (by omega : i < t.length), h.2.1.countOnes_eq, ht0, hs1, ht1]
  cases s[i] <;> simp

private theorem IsDefect.not_balanced_take_add_one {s t : List Bool} (hlen : s.length = t.length)
    {i : ℕ} (h : IsDefect s t i) : ¬ IsBalanced (s.take (i + 1)) (t.take (i + 1)) := by
  intro hbal1; have hi := h.1; obtain ⟨ht0, _, _⟩ := isDefect_bits hlen h
  have h1 := hbal1.countOnes_eq
  rw [countOnes_take_succ (by omega : i < s.length),
    countOnes_take_succ (by omega : i < t.length), h.2.1.countOnes_eq, ht0] at h1
  cases hs0 : s[i] <;> simp [hs0] at h1

/-- Two consecutive indices cannot both be defects. -/
theorem IsDefect.not_isDefect_succ {s t : List Bool} (hlen : s.length = t.length) {i : ℕ}
    (h : IsDefect s t i) : ¬ IsDefect s t (i + 1) :=
  fun h1 ↦ h.not_balanced_take_add_one hlen h1.2.1

/-- Finset of defect indices between `s` and `t`. -/
def defectIndices (s t : List Bool) : Finset ℕ :=
  (Finset.range s.length).filter (fun i ↦ IsDefect s t i)
/-- Definitional unfolding of `defectIndices`. -/
theorem defectIndices_def (s t : List Bool) :
    defectIndices s t = (Finset.range s.length).filter (fun i ↦ IsDefect s t i) := rfl
/-- Number of defect indices between `s` and `t`. -/
def defectCount (s t : List Bool) : ℕ := (defectIndices s t).card
/-- Definitional unfolding of `defectCount`. -/
theorem defectCount_def (s t : List Bool) : defectCount s t = (defectIndices s t).card := rfl
/-- Membership characterization for `defectIndices`. -/
theorem mem_defectIndices_iff {s t : List Bool} {i : ℕ} :
    i ∈ defectIndices s t ↔ IsDefect s t i := by
  simp only [defectIndices, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by have := h.1; omega, h⟩⟩

/-- Two bitstrings differ by defects if they are balanced and every mismatch lies at a defect
index or immediately after one. -/
def DifferByDefects (s t : List Bool) : Prop :=
  IsBalanced s t ∧
    ∀ i < s.length, s[i]? ≠ t[i]? → IsDefect s t i ∨ (0 < i ∧ IsDefect s t (i - 1))
/-- Definitional characterization of `DifferByDefects`. -/
theorem differByDefects_iff (s t : List Bool) :
    DifferByDefects s t ↔ IsBalanced s t ∧
      ∀ i < s.length, s[i]? ≠ t[i]? → IsDefect s t i ∨ (0 < i ∧ IsDefect s t (i - 1)) := Iff.rfl

/-- Balancedness implied by `DifferByDefects`. -/
theorem DifferByDefects.isBalanced {s t : List Bool} (h : DifferByDefects s t) :
    IsBalanced s t := h.1
/-- Symmetry of `DifferByDefects`. -/
theorem DifferByDefects.symm {s t : List Bool} (h : DifferByDefects s t) : DifferByDefects t s := by
  refine ⟨h.1.symm, fun i hi hne ↦ ?_⟩
  rcases h.2 i (by rw [h.1.length_eq]; exact hi) hne.symm with hd | ⟨hpos, hd⟩
  · exact Or.inl (hd.symm h.1.length_eq)
  · exact Or.inr ⟨hpos, hd.symm h.1.length_eq⟩

private theorem prefix_dichotomy_of_step {s t : List Bool} (hlen : s.length = t.length)
    (hstep : ∀ k < s.length, IsBalanced (s.take k) (t.take k) → s[k]? ≠ t[k]? → IsDefect s t k) :
    ∀ k ≤ s.length, (0 < k ∧ IsDefect s t (k - 1)) ∨ IsBalanced (s.take k) (t.take k) := by
  intro k hk; induction k with | zero => exact Or.inr ⟨rfl, rfl⟩ | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨_, hdk⟩ | hbalk
    · rw [← show k - 1 + 2 = k + 1 by omega]; exact Or.inr (hdk.balanced_take_add_two hlen)
    · by_cases heq : s[k]? = t[k]?
      · have hkt : k + 1 ≤ t.length := (by omega)
        have hbit : s[k]'hk = t[k]'hkt := Option.some.inj (by
          simpa [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hkt] using heq)
        refine Or.inr ⟨by simp [List.length_take_of_le hk, List.length_take_of_le hkt], ?_⟩
        rw [countOnes_take_succ hk, countOnes_take_succ hkt, hbalk.countOnes_eq, hbit]
      · exact Or.inl ⟨Nat.succ_pos k, by simpa using hstep k hk hbalk heq⟩
private theorem prefix_dichotomy_of_differByDefects {s t : List Bool} (h : DifferByDefects s t) :
    ∀ k ≤ s.length, (0 < k ∧ IsDefect s t (k - 1)) ∨ IsBalanced (s.take k) (t.take k) :=
  prefix_dichotomy_of_step h.1.length_eq fun k hk hbalk hne ↦ by
    rcases h.2 k hk hne with hdk | ⟨_, hdk⟩
    · exact hdk
    · rw [← show k - 1 + 1 = k by omega] at hbalk
      exact absurd hbalk (hdk.not_balanced_take_add_one h.1.length_eq)
private theorem isBetween_at_defect {s t : List Bool} (hlen : s.length = t.length) {i : ℕ}
    (h : IsDefect s t i) :
    IsBetween ((countZeros (s.take i) : ℤ), (countOnes (s.take i) : ℤ)) s t := by
  have hi := h.1; have his : i < s.length := (by omega); have hit : i < t.length := (by omega)
  have hbal := h.2.1; obtain ⟨ht0, _, _⟩ := isDefect_bits hlen h
  cases hs0 : s[i] <;> [left; right] <;>
    refine ⟨⟨s.take (i + 1), List.take_prefix _ _, ?_, ?_⟩,
      ⟨t.take (i + 1), List.take_prefix _ _, ?_, ?_⟩⟩ <;>
    simp [countOnes_take_succ, countZeros_take_succ, his, hit, hs0, ht0,
      hbal.countZeros_eq, hbal.countOnes_eq]
private theorem not_balanced_take_of_above_below {u v pu pv : List Bool}
    (hlen : u.length = v.length) (q : ℤ × ℤ)
    (hpu : pu <+: u) (ho : (countOnes pu : ℤ) ≤ q.2) (hz : q.1 + 1 ≤ (countZeros pu : ℤ))
    (hpv : pv <+: v) (hzv : (countZeros pv : ℤ) ≤ q.1) (hov : q.2 + 1 ≤ (countOnes pv : ℤ)) :
    ¬ IsBalanced (u.take pu.length) (v.take pu.length) ∧
      ¬ IsBalanced (u.take pv.length) (v.take pv.length) := by
  have := hpu.length_le; have := hpv.length_le
  rcases le_total pv.length pu.length with h | h
  · have h1 : ∀ {k}, pv.length ≤ k → k ≤ pu.length → ¬ IsBalanced (u.take k) (v.take k) :=
      fun {k} _ _ hb ↦ by
        have := countOnes_le_of_prefix
          (prefix_of_prefix_le_length hpv (List.take_prefix k v) (by simp; omega))
        have := countOnes_le_of_prefix
          (prefix_of_prefix_le_length (List.take_prefix k u) hpu (by simp; omega))
        rw [← hb.countOnes_eq] at *; omega
    exact ⟨h1 h le_rfl, h1 le_rfl h⟩
  · have h2 : ∀ {k}, pu.length ≤ k → k ≤ pv.length → ¬ IsBalanced (u.take k) (v.take k) :=
      fun {k} _ _ hb ↦ by
        have := countZeros_le_of_prefix
          (prefix_of_prefix_le_length hpu (List.take_prefix k u) (by simp; omega))
        have := countZeros_le_of_prefix
          (prefix_of_prefix_le_length (List.take_prefix k v) hpv (by simp; omega))
        rw [← hb.countZeros_eq] at *; omega
    exact ⟨h2 le_rfl h, h2 h le_rfl⟩
private theorem isBetween_eq_defect_coords {s t : List Bool} (h : DifferByDefects s t)
    {p : ℤ × ℤ} (hp : IsBetween p s t) :
    ∃ i ∈ defectIndices s t, p = ((countZeros (s.take i) : ℤ), (countOnes (s.take i) : ℤ)) := by
  suffices aux : ∀ (u v : List Bool), DifferByDefects u v → ∀ (q : ℤ × ℤ), IsAbove q u →
      IsBelow q v → ∃ i ∈ defectIndices u v,
        q = ((countZeros (u.take i) : ℤ), (countOnes (u.take i) : ℤ)) by
    rcases hp with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact aux s t h p ha hb
    · obtain ⟨i, hi, hq⟩ := aux t s h.symm p ha hb
      rw [mem_defectIndices_iff] at hi; have hd := hi.symm h.1.length_eq.symm
      exact ⟨i, mem_defectIndices_iff.mpr hd, by rw [hq, hd.2.1.countZeros_eq, hd.2.1.countOnes_eq]⟩
  intro u v huv q ⟨pu, hpu, hou, hzu⟩ ⟨pv, hpv, hzv, hov⟩
  have hlen := huv.1.length_eq
  obtain ⟨hnu, hnv⟩ := not_balanced_take_of_above_below hlen q hpu hou hzu hpv hzv hov
  obtain ⟨hupos, hdu⟩ :=
    (prefix_dichotomy_of_differByDefects huv pu.length hpu.length_le).resolve_right hnu
  obtain ⟨hvpos, hdv⟩ := (prefix_dichotomy_of_differByDefects huv pv.length
    (by have := hpv.length_le; omega)).resolve_right hnv
  let i := pu.length - 1; let j := pv.length - 1
  have hi_eq : i + 1 = pu.length := Nat.sub_add_cancel hupos
  have hj_eq : j + 1 = pv.length := Nat.sub_add_cancel hvpos
  change IsDefect u v i at hdu; change IsDefect u v j at hdv
  have hij : i = j := by
    rcases lt_trichotomy i j with hlt | hij | hgt
    · have hle : i + 2 ≤ pv.length := by
        by_contra hc; rw [show j = i + 1 by omega] at hdv; exact hdu.not_isDefect_succ hlen hdv
      have hb2 := hdu.balanced_take_add_two hlen; have := hdu.1
      have := countZeros_le_of_prefix
        (prefix_of_prefix_le_length (List.take_prefix (i + 2) v) hpv (by simp; omega))
      have := countZeros_le_of_prefix
        (prefix_of_prefix_le_length hpu (List.take_prefix (i + 2) u) (by simp; omega))
      rw [← hb2.countZeros_eq] at *; omega
    · exact hij
    · have hle : j + 2 ≤ pu.length := by
        by_contra hc; rw [show i = j + 1 by omega] at hdu; exact hdv.not_isDefect_succ hlen hdu
      have hb2 := hdv.balanced_take_add_two hlen; have := hdv.1
      have := countOnes_le_of_prefix
        (prefix_of_prefix_le_length (List.take_prefix (j + 2) u) hpu (by simp; omega))
      have := countOnes_le_of_prefix
        (prefix_of_prefix_le_length hpv (List.take_prefix (j + 2) v) (by simp; omega))
      rw [← hb2.countOnes_eq] at *; omega
  obtain ⟨ht0, _, _⟩ := isDefect_bits hlen hdu
  have his : i < u.length := (by have := hdu.1; omega); have hit : i < v.length := (by omega)
  rw [← eq_take_of_prefix hpu, ← hi_eq] at hzu hou
  rw [countZeros_take_succ his] at hzu; rw [countOnes_take_succ his] at hou
  rw [← eq_take_of_prefix hpv, ← hj_eq, ← hij] at hzv hov
  rw [countZeros_take_succ hit, ht0, hdu.2.1.symm.countZeros_eq] at hzv
  rw [countOnes_take_succ hit, ht0, hdu.2.1.symm.countOnes_eq] at hov
  cases hs0 : u[i] <;> simp [hs0] at hzu hou hzv hov
  · exact ⟨i, mem_defectIndices_iff.mpr hdu, by ext <;> simp <;> omega⟩
  · omega
private theorem defect_coords_strictMono {s t : List Bool} (hlen : s.length = t.length)
    {i j : ℕ} (hi : IsDefect s t i) (hj : IsDefect s t j) (hij : i < j) :
    countZeros (s.take i) < countZeros (s.take j) ∧
      countOnes (s.take i) < countOnes (s.take j) := by
  have hle : i + 2 ≤ j := by
    by_contra hc; rw [show j = i + 1 by omega] at hj; exact hi.not_isDefect_succ hlen hj
  have hi1 := hi.1; have his : i < s.length := (by omega)
  obtain ⟨_, hs1, _⟩ := isDefect_bits hlen hi
  have hpref : s.take (i + 2) <+: s.take j :=
    prefix_of_prefix_le_length (List.take_prefix _ s) (List.take_prefix _ s) (by simp; omega)
  have hz := countZeros_le_of_prefix hpref; have ho := countOnes_le_of_prefix hpref
  rw [countZeros_take_succ hi1, countZeros_take_succ his, hs1] at hz
  rw [countOnes_take_succ hi1, countOnes_take_succ his, hs1] at ho
  cases hs0 : s[i] <;> simp [hs0] at hz ho <;> omega
private theorem defect_at_false_true {s t : List Bool} (hbal : IsBalanced s t)
    (hdisj : ∀ p q, IsBetween p s t → IsBetween q s t → p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2)
    {k : ℕ} (hk1 : k + 1 < s.length) (hbalk : IsBalanced (s.take k) (t.take k))
    (hs0 : s[k]'(by omega) = false) (ht0 : t[k]'(by rw [← hbal.length_eq]; omega) = true) :
    s[k + 1]'hk1 = true ∧ t[k + 1]'(by rw [← hbal.length_eq]; exact hk1) = false := by
  have := hbal.length_eq
  have hklt : k < s.length := (by omega); have hklt' : k < t.length := (by omega)
  have hk1' : k + 1 < t.length := (by omega)
  let z : ℤ := countZeros (s.take k); let o : ℤ := countOnes (s.take k)
  have hzs := hbalk.symm.countZeros_eq; have hos := hbalk.symm.countOnes_eq
  have hs_abv : IsAbove (z, o) s := ⟨s.take (k + 1), List.take_prefix _ _,
    by simp [countOnes_take_succ hklt, hs0, o], by simp [countZeros_take_succ hklt, hs0, z]⟩
  have ht_bel : IsBelow (z, o) t := ⟨t.take (k + 1), List.take_prefix _ _,
    by simp [countZeros_take_succ hklt', ht0, hzs, z],
    by simp [countOnes_take_succ hklt', ht0, hos, o]⟩
  refine ⟨?_, ?_⟩
  · by_contra hc; have hs1f := Bool.eq_false_iff.mpr hc
    exact (hdisj (z, o) (z + 1, o) (Or.inl ⟨hs_abv, ht_bel⟩) (Or.inl
      ⟨⟨s.take (k + 2), List.take_prefix _ _,
        by simp [countOnes_take_succ hk1, countOnes_take_succ hklt, hs0, hs1f, o],
        by simp [countZeros_take_succ hk1, countZeros_take_succ hklt, hs0, hs1f, z]⟩,
       let ⟨p, hp, hz, ho⟩ := ht_bel; ⟨p, hp, by omega, ho⟩⟩) (by simp)).2 rfl
  · by_contra hc; have ht1t := Bool.eq_true_of_not_eq_false hc
    exact (hdisj (z, o) (z, o + 1) (Or.inl ⟨hs_abv, ht_bel⟩) (Or.inl
      ⟨let ⟨p, hp, ho, hz⟩ := hs_abv; ⟨p, hp, by omega, hz⟩,
       ⟨t.take (k + 2), List.take_prefix _ _,
        by simp [countZeros_take_succ hk1', countZeros_take_succ hklt', ht0, ht1t, hzs, z],
        by simp [countOnes_take_succ hk1', countOnes_take_succ hklt', ht0, ht1t, hos, o]⟩⟩)
      (by simp)).1 rfl
private theorem prefix_dichotomy_of_disjoint_coords {s t : List Bool} (hbal : IsBalanced s t)
    (hdisj : ∀ p q, IsBetween p s t → IsBetween q s t → p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) :
    ∀ k ≤ s.length, (0 < k ∧ IsDefect s t (k - 1)) ∨ IsBalanced (s.take k) (t.take k) :=
  prefix_dichotomy_of_step hbal.length_eq fun k hklt hbalk heq ↦ by
    have hklt' : k < t.length := hbal.length_eq ▸ hklt
    have hne_bits : s[k] ≠ t[k] := fun hbit ↦ heq (by
      rw [List.getElem?_eq_getElem hklt, List.getElem?_eq_getElem hklt', hbit])
    have hk1 : k + 1 < s.length := by
      by_contra hc; have h1s := countOnes_take_succ hklt; have h1t := countOnes_take_succ hklt'
      rw [show s.take (k + 1) = s by simp [show k + 1 = s.length by omega]] at h1s
      rw [show t.take (k + 1) = t by simp [show k + 1 = t.length by rw [← hbal.length_eq]; omega]]
        at h1t
      rw [hbal.countOnes_eq, hbalk.countOnes_eq] at h1s
      cases hs_b : s[k] <;> cases ht_b : t[k] <;> simp [hs_b, ht_b] at h1s h1t hne_bits <;> omega
    have hk1' : k + 1 < t.length := hbal.length_eq ▸ hk1
    have hsucc_ne : s[k] ≠ s[k + 1] ∧ s[k + 1] ≠ t[k + 1] := by
      cases hs0 : s[k]
      · have ht0 := Bool.eq_true_of_not_eq_false (by rw [hs0] at hne_bits; exact hne_bits.symm)
        obtain ⟨hs1, ht1⟩ := defect_at_false_true hbal hdisj hk1 hbalk hs0 ht0; simp [hs1, ht1]
      · have ht0 := Bool.eq_false_iff.mpr (by rw [hs0] at hne_bits; exact hne_bits.symm)
        obtain ⟨ht1, hs1⟩ := defect_at_false_true hbal.symm
          (fun p q hp hq hpq ↦ hdisj p q hp.symm hq.symm hpq) hk1' hbalk.symm ht0 hs0
        simp [hs1, ht1]
    refine ⟨hk1, hbalk, heq, ?_, ?_⟩
    · simpa [List.getElem?_eq_getElem hklt, List.getElem?_eq_getElem hk1] using hsucc_ne.1
    · simpa [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk1'] using hsucc_ne.2

/-- Strict coordinate ordering for distinct units of area between strings differing by defects. -/
theorem isBetween_strict_order_of_differByDefects {s t : List Bool} (h : DifferByDefects s t)
    {p q : ℤ × ℤ} (hp : IsBetween p s t) (hq : IsBetween q s t) (hpq : p ≠ q) :
    (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2) := by
  obtain ⟨i, hi, rfl⟩ := isBetween_eq_defect_coords h hp
  obtain ⟨j, hj, rfl⟩ := isBetween_eq_defect_coords h hq
  rw [mem_defectIndices_iff] at hi hj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have := defect_coords_strictMono h.1.length_eq hi hj hlt; exact Or.inl ⟨by omega, by omega⟩
  · exact absurd rfl hpq
  · have := defect_coords_strictMono h.1.length_eq hj hi hgt; exact Or.inr ⟨by omega, by omega⟩

/-- Balanced strings differ by defects if and only if distinct units of area between them share
neither x- nor y-coordinate. -/
theorem differByDefects_iff_isBetween_disjoint_coords {s t : List Bool} (hbal : IsBalanced s t) :
    (∀ p q, IsBetween p s t → IsBetween q s t → p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) ↔
      DifferByDefects s t := by
  refine ⟨fun hdisj ↦ ⟨hbal, fun i hi hne ↦ ?_⟩, fun h p q hp hq hpq ↦ ?_⟩
  · rcases prefix_dichotomy_of_disjoint_coords hbal hdisj i hi.le with ⟨hpos, hd⟩ | hbi
    · exact Or.inr ⟨hpos, hd⟩
    · rcases prefix_dichotomy_of_disjoint_coords hbal hdisj (i + 1) hi with ⟨_, hd⟩ | hbi1
      · exact Or.inl hd
      · exfalso; have hi' : i < t.length := hbal.length_eq ▸ hi; have h1 := hbi1.countOnes_eq
        rw [countOnes_take_succ hi, countOnes_take_succ hi', hbi.countOnes_eq] at h1
        apply hne; rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi']
        cases hs_b : s[i] <;> cases ht_b : t[i] <;> simp [hs_b, ht_b] at h1 ⊢
  · rcases isBetween_strict_order_of_differByDefects h hp hq hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.ne, h2.ne⟩
    · exact ⟨h1.ne', h2.ne'⟩

/-- When balanced bitstrings `s` and `t` differ by defects, the number of defects equals the
area between `s` and `t`. -/
theorem defectCount_eq_areaBetween_of_differByDefects {s t : List Bool} (h : DifferByDefects s t) :
    defectCount s t = areaBetween s t := by
  refine Finset.card_bij
    (fun i _ ↦ ((countZeros (s.take i) : ℤ), (countOnes (s.take i) : ℤ))) ?_ ?_ ?_
  · intro i hi; rw [mem_defectIndices_iff] at hi; rw [mem_areaCells_iff h.isBalanced]
    exact isBetween_at_defect h.isBalanced.length_eq hi
  · intro i hi j hj hij; rw [mem_defectIndices_iff] at hi hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have := (defect_coords_strictMono h.isBalanced.length_eq hi hj hlt).1
      simp only [Prod.mk.injEq] at hij; omega
    · rfl
    · have := (defect_coords_strictMono h.isBalanced.length_eq hj hi hgt).1
      simp only [Prod.mk.injEq] at hij; omega
  · intro p hp; rw [mem_areaCells_iff h.isBalanced] at hp
    obtain ⟨i, hi, rfl⟩ := isBetween_eq_defect_coords h hp; exact ⟨i, hi, rfl⟩

/-! ### Fibonacci Iterates, Convergence, and Defect Preservation -/

/-- Closed form for `backwardAreaMap^[n]` (`1 ≤ n`) in terms of Fibonacci numbers. -/
theorem backwardAreaMap_iterate (n : ℕ) (hn : 1 ≤ n) (p : ℤ × ℤ) :
    backwardAreaMap^[n] p =
      ((Nat.fib (2 * n - 1) : ℤ) * p.1 - (Nat.fib (2 * n) : ℤ) * p.2 - (Nat.fib (2 * n) : ℤ),
       -(Nat.fib (2 * n) : ℤ) * p.1 + (Nat.fib (2 * n + 1) : ℤ) * p.2 +
         (Nat.fib (2 * n + 1) : ℤ) - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  induction m with
  | zero =>
    ext <;> simp [backwardAreaMap, Nat.fib_one, Nat.fib_two, show Nat.fib 3 = 2 from rfl]; ring
  | succ m ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply', ih, show (m + 1).succ = m + 2 from rfl]
    have hfib : ∀ k, (Nat.fib (k + 2) : ℤ) = Nat.fib k + Nat.fib (k + 1) :=
      fun k ↦ by exact_mod_cast Nat.fib_add_two
    have h23 := hfib (2 * m + 1); have h24 := hfib (2 * m + 2); have h25 := hfib (2 * m + 3)
    simp only [Nat.add_assoc] at h23 h24 h25
    rw [show 2 * (m + 2) - 1 = 2 * m + 3 by omega, show 2 * (m + 2) + 1 = 2 * m + 5 by omega,
      show 2 * (m + 2) = 2 * m + 4 by omega, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      show 2 * (m + 1) + 1 = 2 * m + 3 by omega, show 2 * (m + 1) = 2 * m + 2 by omega]
    simp only [backwardAreaMap, Prod.mk.injEq]
    constructor <;> [rw [h24, h23]; rw [h25, h24, h23]] <;> ring

/-- For any balanced bitstrings `s` and `t`, iterating `wythoffSubst` eventually yields strings
that differ by defects. -/
theorem exists_differByDefects_wythoffSubst_iterate {s t : List Bool} (hbal : IsBalanced s t) :
    ∃ n : ℕ, DifferByDefects (wythoffSubst^[n] s) (wythoffSubst^[n] t) := by
  let n := s.length + 1; have hn : 1 ≤ n := by omega
  have hbal_n : IsBalanced (wythoffSubst^[n] s) (wythoffSubst^[n] t) := by
    clear hn; induction n with | zero => exact hbal | succ k ih =>
      simpa [Function.iterate_succ_apply'] using ih.wythoffSubst
  have hback : ∀ k q, IsBetween q (wythoffSubst^[k] s) (wythoffSubst^[k] t) →
      IsBetween (backwardAreaMap^[k] q) s t := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      intro q hq; rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hq
      rw [Function.iterate_succ_apply]; exact ih _ (isBetween_of_isBetween_wythoffSubst hq)
  have hfib2n : n ≤ Nat.fib (2 * n) := by
    clear hn hbal_n; induction n using Nat.twoStepInduction with
    | zero => simp | one => simp | more k _ ih2 =>
      have := Nat.fib_pos.mpr (show 0 < 2 * (k + 1) + 1 by omega)
      rw [show 2 * (k + 2) = 2 * (k + 1) + 2 by omega, Nat.fib_add_two]; omega
  have hfib2n1 : n ≤ Nat.fib (2 * n + 1) := hfib2n.trans (Nat.fib_mono (by omega))
  refine ⟨n, (differByDefects_iff_isBetween_disjoint_coords hbal_n).mp fun p q hp hq hpq ↦ ?_⟩
  have hbp := isBetween_bounds hbal (hback n p hp); have hbq := isBetween_bounds hbal (hback n q hq)
  have hc1 := countOnes_le_length s
  have hdiff2 : (backwardAreaMap^[n] p).2 - (backwardAreaMap^[n] q).2 =
      -(Nat.fib (2 * n) : ℤ) * (p.1 - q.1) + (Nat.fib (2 * n + 1) : ℤ) * (p.2 - q.2) := by
    rw [backwardAreaMap_iterate n hn p, backwardAreaMap_iterate n hn q]; ring
  have hbound2 : |(backwardAreaMap^[n] p).2 - (backwardAreaMap^[n] q).2| < (n : ℤ) := by
    rw [abs_lt]; constructor <;> omega
  have hzero : ∀ (a : ℕ) (b : ℤ), n ≤ a → |(a : ℤ) * b| < (n : ℤ) → b = 0 := fun a b ha hlt ↦ by
    by_contra hb; have := Int.one_le_abs hb
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg a)] at hlt; nlinarith
  exact ⟨fun hx ↦ hpq (Prod.ext hx (sub_eq_zero.mp (hzero _ _ hfib2n1 (by
    have h2 := hbound2; rw [hdiff2] at h2; simpa [hx] using h2)))),
   fun hy ↦ hpq (Prod.ext (sub_eq_zero.mp (hzero _ _ hfib2n (by
    have h2 := hbound2; rw [hdiff2] at h2; simpa [hy, abs_neg] using h2))) hy)⟩

/-- Cumulative Wythoff-update step count corresponding to `n` applications of `wythoffSubst`. -/
def substSteps (s : List Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => substSteps s n + (2 * countZeros (wythoffSubst^[n] s) + countOnes (wythoffSubst^[n] s))
@[simp] theorem substSteps_zero (s : List Bool) : substSteps s 0 = 0 := rfl
/-- Recursive step equation for `substSteps`. -/
theorem substSteps_succ (s : List Bool) (n : ℕ) : substSteps s (n + 1) =
    substSteps s n + (2 * countZeros (wythoffSubst^[n] s) + countOnes (wythoffSubst^[n] s)) := rfl

/-- Orbit alignment between `wythoffUpdate^[substSteps s n]` and `wythoffSubst^[n]`. -/
theorem wythoffUpdate_iter_substSteps (s : List Bool) (n : ℕ) :
    wythoffUpdate^[substSteps s n] s = wythoffSubst^[n] s := by
  induction n with | zero => simp | succ n ih =>
    rw [substSteps_succ, Nat.add_comm (substSteps s n), Function.iterate_add_apply, ih,
      wythoffUpdate_iter_eq_wythoffSubst, Function.iterate_succ_apply']
/-- Balanced bitstrings have identical `substSteps` schedules. -/
theorem substSteps_eq_of_isBalanced {s t : List Bool} (hbal : IsBalanced s t) (n : ℕ) :
    substSteps s n = substSteps t n := by
  induction n with | zero => rfl | succ n ih =>
    have hbal_n : IsBalanced (wythoffSubst^[n] s) (wythoffSubst^[n] t) := by
      clear ih; induction n with | zero => exact hbal | succ k ihk =>
        simpa [Function.iterate_succ_apply'] using ihk.wythoffSubst
    rw [substSteps_succ, substSteps_succ, ih, hbal_n.countZeros_eq, hbal_n.countOnes_eq]

/-- Equal-length bitstrings eventually differ by defects under iterated `wythoffUpdate`. -/
theorem exists_differByDefects_wythoffUpdate_iterate {s t : List Bool}
    (hlen : s.length = t.length) :
    ∃ k : ℕ, DifferByDefects (wythoffUpdate^[k] s) (wythoffUpdate^[k] t) := by
  obtain ⟨k₀, hk₀⟩ := exists_balanced_wythoffUpdate hlen
  obtain ⟨n, hn⟩ := exists_differByDefects_wythoffSubst_iterate hk₀
  refine ⟨substSteps (wythoffUpdate^[k₀] s) n + k₀, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, wythoffUpdate_iter_substSteps,
    substSteps_eq_of_isBalanced hk₀ n, wythoffUpdate_iter_substSteps]; exact hn

/-- `wythoffSubst` preserves `DifferByDefects`. -/
theorem differByDefects_wythoffSubst {s t : List Bool} (h : DifferByDefects s t) :
    DifferByDefects (wythoffSubst s) (wythoffSubst t) := by
  rw [← differByDefects_iff_isBetween_disjoint_coords h.isBalanced.wythoffSubst]
  intro p' q' hp' hq' hpq'
  rcases isBetween_strict_order_of_differByDefects h (isBetween_of_isBetween_wythoffSubst hp')
    (isBetween_of_isBetween_wythoffSubst hq') (fun heq ↦ hpq' (backwardAreaMap_injective heq)) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · rw [← forwardAreaMap_backwardAreaMap p', ← forwardAreaMap_backwardAreaMap q']
      simp only [forwardAreaMap]; exact ⟨by omega, by omega⟩
/-- `wythoffSubst` preserves `defectCount` on bitstrings differing by defects. -/
theorem defectCount_wythoffSubst {s t : List Bool} (h : DifferByDefects s t) :
    defectCount (wythoffSubst s) (wythoffSubst t) = defectCount s t := by
  rw [defectCount_eq_areaBetween_of_differByDefects (differByDefects_wythoffSubst h),
    areaBetween_wythoffSubst h.isBalanced, ← defectCount_eq_areaBetween_of_differByDefects h]

/-! ### Defect-Step Density Along Wythoff-Update Orbits -/

/-- Number of steps `k < m` at which `wythoffUpdate^[k] s` begins with `1` (`true`). -/
def trueHeads (s : List Bool) (m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun k ↦ (wythoffUpdate^[k] s).head? = some true)).card
/-- Definitional unfolding of `trueHeads`. -/
theorem trueHeads_def (s : List Bool) (m : ℕ) : trueHeads s m =
    ((Finset.range m).filter (fun k ↦ (wythoffUpdate^[k] s).head? = some true)).card := rfl

/-- At step `k`, `s` and `t` have matching head bits and equal cumulative `true`-head counts. -/
def headAndShiftMatch (s t : List Bool) (k : ℕ) : Prop :=
  (wythoffUpdate^[k] s).head? = (wythoffUpdate^[k] t).head? ∧ trueHeads s k = trueHeads t k
/-- Definitional characterization of `headAndShiftMatch`. -/
theorem headAndShiftMatch_iff (s t : List Bool) (k : ℕ) : headAndShiftMatch s t k ↔
    (wythoffUpdate^[k] s).head? = (wythoffUpdate^[k] t).head? ∧ trueHeads s k = trueHeads t k :=
  Iff.rfl

/-- Decidability of `headAndShiftMatch`. -/
instance instDecidableHeadAndShiftMatch (s t : List Bool) (k : ℕ) :
    Decidable (headAndShiftMatch s t k) := decidable_of_iff _ (headAndShiftMatch_iff s t k).symm

/-- Number of steps `k < N` at which `headAndShiftMatch s t k` fails. -/
def mismatchCount (s t : List Bool) (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun k ↦ ¬ headAndShiftMatch s t k)).card
/-- Definitional unfolding of `mismatchCount`. -/
theorem mismatchCount_def (s t : List Bool) (N : ℕ) :
    mismatchCount s t N = ((Finset.range N).filter (fun k ↦ ¬ headAndShiftMatch s t k)).card := rfl

@[simp] theorem trueHeads_zero (s : List Bool) : trueHeads s 0 = 0 := by simp [trueHeads]
/-- Recursive step equation for `trueHeads`. -/
theorem trueHeads_succ (s : List Bool) (m : ℕ) : trueHeads s (m + 1) =
    trueHeads s m + if (wythoffUpdate^[m] s).head? = some true then 1 else 0 := by
  by_cases hm : (wythoffUpdate^[m] s).head? = some true <;>
    simp [trueHeads, Finset.range_add_one, Finset.filter_insert, hm]

/-- Additivity of `trueHeads` across shifted orbit segments. -/
theorem trueHeads_add (s : List Bool) (a b : ℕ) :
    trueHeads s (a + b) = trueHeads s a + trueHeads (wythoffUpdate^[a] s) b := by
  induction b with | zero => simp | succ b ih =>
    rw [← Nat.add_assoc, trueHeads_succ, trueHeads_succ, ih, Nat.add_assoc,
      Nat.add_comm a b, Function.iterate_add_apply]

@[simp] theorem mismatchCount_zero (s t : List Bool) : mismatchCount s t 0 = 0 := by
  simp [mismatchCount]
/-- Recursive step equation for `mismatchCount`. -/
theorem mismatchCount_succ (s t : List Bool) (N : ℕ) : mismatchCount s t (N + 1) =
    mismatchCount s t N + if headAndShiftMatch s t N then 0 else 1 := by
  by_cases hN : headAndShiftMatch s t N <;>
    simp [mismatchCount, Finset.range_add_one, Finset.filter_insert, hN]

/-- Monotonicity of `mismatchCount` in the step horizon. -/
theorem mismatchCount_mono (s t : List Bool) {m n : ℕ} (hmn : m ≤ n) :
    mismatchCount s t m ≤ mismatchCount s t n :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hmn))
/-- Symmetry of `mismatchCount` in the two bitstrings. -/
theorem mismatchCount_comm (s t : List Bool) (N : ℕ) :
    mismatchCount s t N = mismatchCount t s N := by
  simp only [mismatchCount]; congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_range, headAndShiftMatch_iff]
  exact and_congr_right fun _ ↦ not_congr
    ⟨fun ⟨a, b⟩ ↦ ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ ↦ ⟨a.symm, b.symm⟩⟩
/-- Orbit additivity of `mismatchCount` at any step where `trueHeads` agrees. -/
theorem mismatchCount_add {s t : List Bool} {a : ℕ} (ha : trueHeads s a = trueHeads t a) (b : ℕ) :
    mismatchCount s t (a + b) =
      mismatchCount s t a + mismatchCount (wythoffUpdate^[a] s) (wythoffUpdate^[a] t) b := by
  induction b with | zero => simp | succ b ih =>
    have hiff : headAndShiftMatch s t (a + b) ↔
        headAndShiftMatch (wythoffUpdate^[a] s) (wythoffUpdate^[a] t) b := by
      simp only [headAndShiftMatch_iff]
      rw [Nat.add_comm a b, Function.iterate_add_apply, Function.iterate_add_apply,
        Nat.add_comm b a, trueHeads_add, trueHeads_add, ha, Nat.add_left_cancel_iff]
    rw [← Nat.add_assoc, mismatchCount_succ, mismatchCount_succ, ih, Nat.add_assoc]
    by_cases h : headAndShiftMatch s t (a + b) <;> [simp [h, hiff.mp h]; simp [h, mt hiff.mpr h]]

private theorem mismatchCount_cons_same_step (b : Bool) (r w acc₁ acc₂ : List Bool) :
    mismatchCount (b :: (r ++ acc₁)) (b :: (w ++ acc₂)) (if b then 1 else 2) = 0 ∧
      trueHeads (b :: (r ++ acc₁)) (if b then 1 else 2) = 1 ∧
      trueHeads (b :: (w ++ acc₂)) (if b then 1 else 2) = 1 := by
  have ht : ∀ c u, trueHeads (c :: u) 1 = if c then 1 else 0 := fun c u ↦ by
    rw [← Nat.zero_add 1, trueHeads_succ, trueHeads_zero]; cases c <;> simp
  have th2 : ∀ u, trueHeads (false :: u) 2 = 1 := fun u ↦ by
    rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, trueHeads_succ, trueHeads_succ, trueHeads_zero]; simp
  cases b
  · refine ⟨?_, th2 _, th2 _⟩
    rw [show (if false then 1 else 2) = 0 + 1 + 1 from rfl, mismatchCount_succ,
      mismatchCount_succ, mismatchCount_zero]; simp [headAndShiftMatch, ht]
  · refine ⟨?_, by simpa using ht true _, by simpa using ht true _⟩
    rw [show (if true then 1 else 2) = 0 + 1 from rfl, mismatchCount_succ, mismatchCount_zero]
    simp [headAndShiftMatch]
private theorem trueHeads_wythoffSubst_duration_append (p acc : List Bool) :
    trueHeads (p ++ acc) (2 * countZeros p + countOnes p) = p.length := by
  induction p generalizing acc with | nil => simp | cons b r ih =>
    have hk : 2 * countZeros (b :: r) + countOnes (b :: r) =
        (if b then 1 else 2) + (2 * countZeros r + countOnes r) := by cases b <;> simp <;> omega
    rw [List.cons_append, hk, trueHeads_add, (mismatchCount_cons_same_step b r r acc acc).2.1,
      ← List.cons_append, wythoffUpdate_bit_step, ih]; simp; omega

/-- Over one `wythoffSubst` duration `2 * 0_s + 1_s`, the `1`-head step count equals `s.length`. -/
theorem trueHeads_wythoffSubst_duration (s : List Bool) :
    trueHeads s (2 * countZeros s + countOnes s) = s.length := by
  simpa using trueHeads_wythoffSubst_duration_append s []

private theorem isDefect_cons_same_iff (b : Bool) (r w : List Bool) (j : ℕ) :
    IsDefect (b :: r) (b :: w) (j + 1) ↔ IsDefect r w j := by
  simp only [isDefect_iff, List.length_cons, Nat.add_lt_add_iff_right, List.take_succ_cons,
    List.getElem?_cons_succ, isBalanced_iff, countOnes_cons]
  constructor <;> rintro ⟨hj, ⟨hl, ho⟩, h0, hs, h1⟩ <;> exact ⟨hj, ⟨by omega, by omega⟩, h0, hs, h1⟩
private theorem differByDefects_cons_same {b : Bool} {r w : List Bool}
    (h : DifferByDefects (b :: r) (b :: w)) :
    DifferByDefects r w ∧ defectCount (b :: r) (b :: w) = defectCount r w := by
  have hb := h.isBalanced; simp only [isBalanced_iff, List.length_cons, countOnes_cons] at hb
  have h0_not : ¬ IsDefect (b :: r) (b :: w) 0 := by simp [isDefect_iff]
  have hset : defectIndices (b :: r) (b :: w) =
      (defectIndices r w).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext i; rcases i with _ | k <;> simp [mem_defectIndices_iff, h0_not, isDefect_cons_same_iff]
  refine ⟨⟨⟨by omega, by omega⟩, fun j hj hne ↦ ?_⟩, by simp [defectCount_def, hset]⟩
  rcases h.2 (j + 1) (by simpa using Nat.succ_lt_succ hj) (by simpa using hne) with hd | ⟨_, hd⟩
  · exact Or.inl ((isDefect_cons_same_iff b r w j).mp hd)
  · cases j with | zero => exact absurd hd h0_not | succ k =>
      exact Or.inr ⟨Nat.succ_pos k, (isDefect_cons_same_iff b r w k).mp (by simpa using hd)⟩
private theorem isDefect_cons_two_diff_iff (b : Bool) (r w : List Bool) (j : ℕ) :
    IsDefect (b :: (!b) :: r) ((!b) :: b :: w) (j + 2) ↔ IsDefect r w j := by
  simp only [isDefect_iff, List.length_cons, List.take_succ_cons,
    List.getElem?_cons_succ, isBalanced_iff, countOnes_cons]
  constructor <;> rintro ⟨hj, ⟨hl, ho⟩, h0, hs, h1⟩ <;>
    refine ⟨by omega, ⟨by omega, ?_⟩, h0, hs, h1⟩ <;> [cases b <;> simp at ho; cases b <;> simp] <;>
    omega
private theorem differByDefects_cons_two_diff {b : Bool} {r w : List Bool}
    (h : DifferByDefects (b :: (!b) :: r) ((!b) :: b :: w)) :
    DifferByDefects r w ∧ defectCount (b :: (!b) :: r) ((!b) :: b :: w) = defectCount r w + 1 := by
  have hb := h.isBalanced; simp only [isBalanced_iff, List.length_cons, countOnes_cons] at hb
  have h0_def : IsDefect (b :: (!b) :: r) ((!b) :: b :: w) 0 := by
    refine ⟨by simp, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩ <;> cases b <;> simp
  have h1_not : ¬ IsDefect (b :: (!b) :: r) ((!b) :: b :: w) 1 :=
    h0_def.not_isDefect_succ h.isBalanced.length_eq
  let f : ℕ ↪ ℕ := ⟨(· + 2), fun _ _ h ↦ Nat.add_right_cancel h⟩
  have hf : ∀ x, f x = x + 2 := fun _ ↦ rfl
  have hset : defectIndices (b :: (!b) :: r) ((!b) :: b :: w) =
      insert 0 ((defectIndices r w).map f) := by
    ext i; rcases i with _ | _ | k <;>
      simp [hf, h0_def, h1_not, mem_defectIndices_iff, isDefect_cons_two_diff_iff]
  refine ⟨⟨⟨by omega, by cases b <;> simp at hb <;> omega⟩, fun j hj hne ↦ ?_⟩, by
    simp [defectCount_def, hset, hf]⟩
  rcases h.2 (j + 2) (by simp; omega) (by simpa using hne) with hd | ⟨_, hd⟩
  · exact Or.inl ((isDefect_cons_two_diff_iff b r w j).mp hd)
  · cases j with | zero => exact absurd hd h1_not | succ k =>
      exact Or.inr ⟨Nat.succ_pos k, (isDefect_cons_two_diff_iff b r w k).mp (by simpa using hd)⟩

private theorem mismatchCount_defect_block (b : Bool) (r w acc₁ acc₂ : List Bool) :
    mismatchCount (b :: (!b) :: (r ++ acc₁)) ((!b) :: b :: (w ++ acc₂)) 3 = 2 ∧
      trueHeads (b :: (!b) :: (r ++ acc₁)) 3 = 2 ∧
      trueHeads ((!b) :: b :: (w ++ acc₂)) 3 = 2 := by
  have hfalse : ∀ r' w' a₁ a₂ : List Bool,
      mismatchCount (false :: true :: (r' ++ a₁)) (true :: false :: (w' ++ a₂)) 3 = 2 ∧
        trueHeads (false :: true :: (r' ++ a₁)) 3 = 2 ∧
        trueHeads (true :: false :: (w' ++ a₂)) 3 = 2 := fun r' w' a₁ a₂ ↦ by
    have h2a : trueHeads (false :: true :: (r' ++ a₁)) 2 = 1 := by
      rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, trueHeads_succ, trueHeads_succ, trueHeads_zero]; simp
    have h2b : trueHeads (true :: false :: (w' ++ a₂)) 2 = 1 := by
      rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, trueHeads_succ, trueHeads_succ, trueHeads_zero]; simp
    refine ⟨?_, by rw [show (3 : ℕ) = 2 + 1 from rfl, trueHeads_succ, h2a]; simp,
        by rw [show (3 : ℕ) = 2 + 1 from rfl, trueHeads_succ, h2b]; simp⟩
    rw [show (3 : ℕ) = 0 + 1 + 1 + 1 from rfl, mismatchCount_succ, mismatchCount_succ,
      mismatchCount_succ, mismatchCount_zero]; simp [headAndShiftMatch, h2a, h2b]
  cases b
  · exact hfalse r w acc₁ acc₂
  · obtain ⟨hm, h1, h2⟩ := hfalse w r acc₂ acc₁; rw [mismatchCount_comm] at hm; exact ⟨hm, h2, h1⟩
private theorem wythoffUpdate_defect_step (b : Bool) (r acc : List Bool) :
    wythoffUpdate^[3] (b :: (!b) :: (r ++ acc)) = r ++ (acc ++ wythoffSubst [b, !b]) := by
  cases b <;> simp [Function.iterate_succ_apply', List.append_assoc]
private theorem mismatchCount_append_roundSteps_aux :
    ∀ (n : ℕ) (u v acc₁ acc₂ : List Bool), u.length = n → DifferByDefects u v →
      mismatchCount (u ++ acc₁) (v ++ acc₂) (2 * countZeros u + countOnes u) =
        2 * defectCount u v := by
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
  intro u v acc₁ acc₂ hlen huv
  rcases u with _ | ⟨b, r⟩
  · have hv : v = [] := List.length_eq_zero_iff.mp (by rw [← huv.isBalanced.length_eq]; rfl)
    subst hv; simp [defectCount, defectIndices]
  · rcases v with _ | ⟨c, w⟩
    · have := huv.isBalanced.length_eq; simp at this
    · by_cases hbc : b = c
      · subst hbc; obtain ⟨hrw, hdc⟩ := differByDefects_cons_same huv; rw [hdc]
        obtain ⟨hm, hth₁, hth₂⟩ := mismatchCount_cons_same_step b r w acc₁ acc₂
        have hk : 2 * countZeros (b :: r) + countOnes (b :: r) =
            (if b then 1 else 2) + (2 * countZeros r + countOnes r) := by cases b <;> simp <;> omega
        rw [List.cons_append, List.cons_append, hk, mismatchCount_add (hth₁.trans hth₂.symm), hm,
          Nat.zero_add, ← List.cons_append, ← List.cons_append, wythoffUpdate_bit_step,
          wythoffUpdate_bit_step]
        exact ih r.length (by simp at hlen; omega) r w _ _ rfl hrw
      · have hdef0 : IsDefect (b :: r) (c :: w) 0 := by
          rcases huv.2 0 (by simp) (by simp [hbc]) with hd | ⟨hpos, _⟩ <;> [exact hd; omega]
        rcases r with _ | ⟨b', r'⟩; · have := hdef0.1; simp at this
        rcases w with _ | ⟨c', w'⟩
        · have := huv.isBalanced.length_eq; have := hdef0.1; simp at *
        obtain ⟨hc0, hb', hc'⟩ := isDefect_bits huv.isBalanced.length_eq hdef0
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hc0 hb' hc'
        rw [hc0, hb', hc'] at huv ⊢
        obtain ⟨hrw, hdc⟩ := differByDefects_cons_two_diff huv; rw [hdc]
        obtain ⟨hm3, hth₁, hth₂⟩ := mismatchCount_defect_block b r' w' acc₁ acc₂
        have hs : 2 * countZeros (b :: (!b) :: r') + countOnes (b :: (!b) :: r') =
            3 + (2 * countZeros r' + countOnes r') := by cases b <;> simp <;> omega
        rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, hs,
          mismatchCount_add (hth₁.trans hth₂.symm), hm3, wythoffUpdate_defect_step b,
          show (!b) :: b :: (w' ++ acc₂) = (!b) :: (!(!b)) :: (w' ++ acc₂) by simp,
          wythoffUpdate_defect_step (!b), ih r'.length (by simp at hlen; omega) r' w' _ _ rfl hrw]
        omega

/-- During one `wythoffSubst` round on bitstrings differing by defects, at most
`2 * defectCount s t` steps fail `headAndShiftMatch`. -/
theorem card_not_headAndShiftMatch_during_wythoffSubst {s t : List Bool}
    (hs : s ≠ []) (h : DifferByDefects s t) :
    mismatchCount s t (2 * countZeros s + countOnes s) ≤ 2 * defectCount s t := by
  cases s with | nil => exact absurd rfl hs | cons b r =>
    simpa using (mismatchCount_append_roundSteps_aux (b :: r).length (b :: r) t [] [] rfl h).le

private theorem two_pow_le_substSteps_add_one {s : List Bool} (hs : s ≠ []) (n : ℕ) :
    2 ^ n ≤ substSteps s n + 1 := by
  have hmul : ∀ k, 2 ^ k * s.length ≤ (wythoffSubst^[k] s).length := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [Function.iterate_succ_apply']
      have := countZeros_add_countOnes (wythoffSubst^[k] s)
      have := length_wythoffSubst (wythoffSubst^[k] s)
      have h2 : 2 ^ (k + 1) * s.length = 2 * (2 ^ k * s.length) := by ring
      omega
  have h1 : 1 ≤ s.length := Nat.pos_of_ne_zero (mt List.length_eq_zero_iff.mp hs)
  induction n with | zero => simp | succ n _ =>
    rw [substSteps_succ]
    have hlen : 2 ^ n ≤ (wythoffSubst^[n] s).length := by nlinarith [hmul n]
    have := countZeros_add_countOnes (wythoffSubst^[n] s); rw [Nat.pow_succ]; omega
private theorem mismatchCount_substSteps {s t : List Bool} (h : DifferByDefects s t) (n : ℕ) :
    mismatchCount s t (substSteps s n) = 2 * defectCount s t * n ∧
      trueHeads s (substSteps s n) = trueHeads t (substSteps t n) ∧
      DifferByDefects (wythoffSubst^[n] s) (wythoffSubst^[n] t) ∧
      defectCount (wythoffSubst^[n] s) (wythoffSubst^[n] t) = defectCount s t := by
  induction n with | zero => exact ⟨by simp, by simp, h, rfl⟩ | succ n ih =>
    obtain ⟨hmc, hth, hdn, hcn⟩ := ih
    have hs_eq := wythoffUpdate_iter_substSteps s n; have ht_eq := wythoffUpdate_iter_substSteps t n
    have hsteps_eq := substSteps_eq_of_isBalanced h.isBalanced n
    have hround := mismatchCount_append_roundSteps_aux (wythoffSubst^[n] s).length
      (wythoffSubst^[n] s) (wythoffSubst^[n] t) [] [] rfl hdn
    simp only [List.append_nil] at hround
    refine ⟨?_, ?_, by simpa [Function.iterate_succ_apply'] using differByDefects_wythoffSubst hdn,
      by simpa [Function.iterate_succ_apply'] using (defectCount_wythoffSubst hdn).trans hcn⟩
    · rw [substSteps_succ s n, mismatchCount_add (by rw [hth, hsteps_eq]), hs_eq, hsteps_eq,
        ht_eq, ← hsteps_eq, hround, hmc, hcn]; ring
    · rw [substSteps_succ s n, substSteps_succ t n, trueHeads_add s (substSteps s n),
        trueHeads_add t (substSteps t n), hs_eq, ht_eq, trueHeads_wythoffSubst_duration,
        trueHeads_wythoffSubst_duration, hth, hdn.isBalanced.length_eq]

/-- Along the `wythoffUpdate` orbit of two bitstrings differing by defects, the density of steps
at which `headAndShiftMatch` fails converges to `0`. -/
theorem tendsto_mismatchCount_div {s t : List Bool} (hs : s ≠ []) (h : DifferByDefects s t) :
    Filter.Tendsto (fun N : ℕ ↦ (mismatchCount s t N : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; let d : ℕ := defectCount s t
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (1 : ℝ) (8 * (2 * (d : ℝ)) ^ 2 / ε ^ 2))
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
  have hN_gt : 8 * (2 * (d : ℝ)) ^ 2 / ε ^ 2 < (N : ℝ) := lt_of_lt_of_le
    (lt_of_le_of_lt (le_max_right _ _) hN₀) (by exact_mod_cast le_trans (le_max_left N₀ 1) hN)
  have hpowN : ∀ k, k + 1 ≤ 2 ^ (k + 1) := fun k ↦ by
    induction k with | zero => decide | succ k ih => rw [Nat.pow_succ]; omega
  have hwin : ∀ k, 1 ≤ N → N ≤ substSteps s k →
      ∃ n ≤ k, 1 ≤ n ∧ substSteps s (n - 1) < N ∧ N ≤ substSteps s n := fun k h1 hk ↦ by
    induction k with | zero => simp at hk; omega | succ k ih =>
      by_cases hk' : N ≤ substSteps s k
      · obtain ⟨n, hnk, hn1, hlt, hle⟩ := ih hk'; exact ⟨n, Nat.le_succ_of_le hnk, hn1, hlt, hle⟩
      · exact ⟨k + 1, le_rfl, Nat.succ_pos k, by simpa using hk', hk⟩
  obtain ⟨n, _, hn1, hlt, hle⟩ := hwin (N + 1) hN1
    (by have := hpowN N; have := two_pow_le_substSteps_add_one hs (N + 1); omega)
  have hpow_n : 2 ^ n ≤ 2 * N := by
    have := two_pow_le_substSteps_add_one hs (n - 1)
    have : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn1, Nat.pow_succ, Nat.mul_comm]
    omega
  have hsq : ∀ m : ℕ, m ^ 2 ≤ 4 * 2 ^ m := fun m ↦ by
    induction m using Nat.strongRecOn with | ind m ih =>
      rcases m with _ | _ | _ | _ | k <;> try decide
      rw [show k + 1 + 1 + 1 + 1 = k + 4 by omega]
      have hsq : (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 := by zify; nlinarith [Int.natCast_nonneg k]
      have hih := ih (k + 3) (by omega)
      have h2 : 4 * 2 ^ (k + 4) = 2 * (4 * 2 ^ (k + 3)) := by rw [Nat.pow_succ]; ring
      omega
  have hsq_r : (n : ℝ) ^ 2 ≤ 8 * (N : ℝ) := by
    exact_mod_cast (hsq n).trans (by omega : 4 * 2 ^ n ≤ 8 * N)
  have hmc_r : (mismatchCount s t N : ℝ) ≤ 2 * (d : ℝ) * (n : ℝ) := by
    exact_mod_cast (mismatchCount_mono s t hle).trans_eq (mismatchCount_substSteps h n).1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hrat_sq : ((mismatchCount s t N : ℝ) / (N : ℝ)) ^ 2 < ε ^ 2 :=
    calc ((mismatchCount s t N : ℝ) / (N : ℝ)) ^ 2
        ≤ (2 * (d : ℝ) * (n : ℝ) / (N : ℝ)) ^ 2 := by gcongr
      _ = (2 * (d : ℝ)) ^ 2 * (n : ℝ) ^ 2 / (N : ℝ) ^ 2 := by ring
      _ ≤ (2 * (d : ℝ)) ^ 2 * (8 * (N : ℝ)) / (N : ℝ) ^ 2 := by gcongr
      _ = 8 * (2 * (d : ℝ)) ^ 2 / (N : ℝ) := by field_simp [hN_pos.ne']
      _ < ε ^ 2 := by
        rw [div_lt_iff₀ hN_pos]; have := sq_pos_of_pos hε; rw [div_lt_iff₀ this] at hN_gt; linarith
  nlinarith

end WythoffNim
