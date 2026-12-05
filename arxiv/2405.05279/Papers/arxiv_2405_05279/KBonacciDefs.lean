module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: PAVOL KEBIS, FLORIAN LUCA, JOEL OUAKNINE,
   ANDREW SCOONES, JAMES WORRELL, "Transcendence for Pisot morphic words over an algebraic
   base", arXiv:2405.05279, https://arxiv.org/abs/2405.05279, DOI:
   https://doi.org/10.1017/etds.2026.10324. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.BalancedPair
public import Papers.arxiv_2405_05279.Echoing

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# `k`-Bonacci Substitutions, Words, Tribonacci Numbers, and Balanced-Pair Tiles

Formalization of the `k`-bonacci and Tribonacci substitutions and fixed-point words, the Tribonacci
number sequence and iterate-length identity, strict growth of `k`-bonacci iterate lengths, the
iterated palindromic closures `pal(a)`, and the symbolic alphabet `Γ_k` of irreducible balanced
pairs under standard Lean axioms.

## Main declarations

* `kBonacciSubst`, `tribonacciSubst`, `isProlongableAt_kBonacciSubst`, `isPrimitive_kBonacciSubst`,
  `kBonacciWord`, `tribonacciWord`, `kBonacciWord_two`: `k`-bonacci and Tribonacci substitutions
  and infinite words, primitivity for `2 ≤ k`, and agreement with `fibonacciFinWord` at `k = 2`.
* `strictMono_length_iterate_kBonacciSubst`, `tribonacciNumber`,
  `length_iterate_tribonacciSubst`: strict growth of `|(applyWord (kBonacciSubst k))^[n] [0]|` for
  `2 ≤ k`, the Tribonacci number sequence `1, 2, 4, 7, 13, ...`, and exact equality with
  `|(applyWord tribonacciSubst)^[n] [0]|`.
* `kBonacciPal`, `palLeftQuot`, `palRightQuot`, `applyWord_kBonacciPal_append_zero`: iterated
  palindromic closures over `Fin k`, free-group prefix/suffix quotients, and the morphism identity
  `φ(pal(a)) ++ [0] = pal(a + 1)`.
* `KBonacciMismatch`, `KBonacciTile`, `KBonacciMismatch.toPair`, `KBonacciTile.toPair`,
  `isMismatch_toPair_mismatch`, `isIrreducibleBalancedPair_toPair`, `KBonacciTile.toPair_injective`:
  symbolic mismatch triples and balanced-pair tiles together with their injective realization as
  irreducible balanced pairs over `Fin k`.

## Source correspondence

Corresponds to `CobhamPisotarXiv.tex` (`arXiv:2405.05279`):
* `\label{sec:trib}` (lines 460–500) & `\label{sec:echo}` (lines 630–660): `tribonacciSubst`,
  `tribonacciWord`, `tribonacciNumber`, `length_iterate_tribonacciSubst`.
* `\label{sec:kbon}` (lines 1321–1383): `kBonacciSubst`, `kBonacciWord`,
  `strictMono_length_iterate_kBonacciSubst`, `kBonacciPal`, `KBonacciMismatch`, `KBonacciTile`,
  `KBonacciTile.toPair`.

## Formalization Notes

None.
-/

public section

open Finset Function InfiniteWord SymbolicDynamics.Substitution

namespace Papers.arxiv_2405_05279

/-! ### 1. `k`-Bonacci and Tribonacci Substitutions, Words, and Iterate Lengths -/

section KBonacciWord

/-- The `k`-bonacci substitution on `Fin k`: maps `a` to `[0, a + 1]` when `a + 1 < k`, and to
`[0]` when `a + 1 = k`. -/
def kBonacciSubst (k : ℕ) (a : Fin k) : List (Fin k) :=
  if h : a.1 + 1 < k then [⟨0, Nat.zero_lt_of_lt a.2⟩, ⟨a.1 + 1, h⟩]
  else [⟨0, Nat.zero_lt_of_lt a.2⟩]

theorem kBonacciSubst_def (k : ℕ) (a : Fin k) :
    kBonacciSubst k a =
      if h : a.1 + 1 < k then [⟨0, Nat.zero_lt_of_lt a.2⟩, ⟨a.1 + 1, h⟩]
      else [⟨0, Nat.zero_lt_of_lt a.2⟩] := by rfl

@[simp] theorem kBonacciSubst_of_lt {k : ℕ} {a : Fin k} (h : a.1 + 1 < k) :
    kBonacciSubst k a = [⟨0, Nat.zero_lt_of_lt a.2⟩, ⟨a.1 + 1, h⟩] := by simp [kBonacciSubst, h]

@[simp] theorem kBonacciSubst_of_ge {k : ℕ} {a : Fin k} (h : ¬ a.1 + 1 < k) :
    kBonacciSubst k a = [⟨0, Nat.zero_lt_of_lt a.2⟩] := by simp [kBonacciSubst, h]

/-- Every image `kBonacciSubst k a` has length at most `2`. -/
theorem length_kBonacciSubst_le_two (k : ℕ) (a : Fin k) :
    (kBonacciSubst k a).length ≤ 2 := by
  rw [kBonacciSubst_def]; split_ifs <;> simp

/-- At `k = 2`, `kBonacciSubst 2` coincides with `fibonacciSubstitution`. -/
theorem kBonacciSubst_two : kBonacciSubst 2 = fibonacciSubstitution := by
  ext a : 1; fin_cases a <;> rfl

/-- The Tribonacci substitution `0 ↦ [0, 1]`, `1 ↦ [0, 2]`, `2 ↦ [0]` on `Fin 3`. -/
def tribonacciSubst : Fin 3 → List (Fin 3) := kBonacciSubst 3

theorem tribonacciSubst_def : tribonacciSubst = kBonacciSubst 3 := by rfl
@[simp] theorem tribonacciSubst_zero : tribonacciSubst 0 = [0, 1] := by rfl
@[simp] theorem tribonacciSubst_one : tribonacciSubst 1 = [0, 2] := by rfl
@[simp] theorem tribonacciSubst_two : tribonacciSubst 2 = [0] := by rfl

/-- `kBonacciSubst k` is non-erasing for every `k : ℕ`. -/
theorem isNonErasing_kBonacciSubst (k : ℕ) : IsNonErasing (kBonacciSubst k) := by
  rw [isNonErasing_iff]; intro a; rw [kBonacciSubst_def]; split_ifs <;> simp

/-- For `2 ≤ k`, `kBonacciSubst k` is prolongable at letter `0`. -/
theorem isProlongableAt_kBonacciSubst {k : ℕ} (hk : 2 ≤ k) :
    IsProlongableAt (kBonacciSubst k) ⟨0, by omega⟩ := by
  rw [isProlongableAt_iff]
  refine ⟨isNonErasing_kBonacciSubst k, ?_, ?_⟩ <;>
    rw [kBonacciSubst_of_lt (by simp; omega)] <;> simp

private lemma zero_mem_iterate_kBonacciSubst {k : ℕ} (a : Fin k) :
    ∀ m : ℕ, 1 ≤ m → (⟨0, Nat.zero_lt_of_lt a.2⟩ : Fin k) ∈ (applyWord (kBonacciSubst k))^[m] [a]
  | 0, hm => by omega
  | 1, _ => by rw [iterate_one, applyWord_singleton, kBonacciSubst_def]; split_ifs <;> simp
  | m + 2, _ => by
    rw [iterate_succ_apply', applyWord_def, List.mem_flatMap]
    refine ⟨⟨0, Nat.zero_lt_of_lt a.2⟩, zero_mem_iterate_kBonacciSubst a (m + 1) (by omega), ?_⟩
    rw [kBonacciSubst_def]; split_ifs <;> simp

private lemma mem_iterate_kBonacciSubst {k : ℕ} (a : Fin k) :
    ∀ (r : ℕ) (hr : r < k) (m : ℕ), r + 1 ≤ m →
      (⟨r, hr⟩ : Fin k) ∈ (applyWord (kBonacciSubst k))^[m] [a]
  | 0, _, m, hm => zero_mem_iterate_kBonacciSubst a m hm
  | r + 1, hr, m, hm => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [iterate_succ_apply', applyWord_def, List.mem_flatMap]
    refine ⟨⟨r, by omega⟩, mem_iterate_kBonacciSubst a r (by omega) m' (by omega), ?_⟩
    rw [kBonacciSubst_of_lt hr]; simp

/-- For `2 ≤ k`, `kBonacciSubst k` is a primitive substitution. -/
theorem isPrimitive_kBonacciSubst {k : ℕ} (hk : 2 ≤ k) : IsPrimitive (kBonacciSubst k) := by
  rw [isPrimitive_iff_exists_pow_pos]
  refine ⟨isNonErasing_kBonacciSubst k, k, by omega, fun i j ↦ ?_⟩
  rw [← count_applyWord_iterate_singleton, List.count_pos_iff]
  exact mem_iterate_kBonacciSubst i j.1 j.2 k (by omega)

private lemma length_le_length_applyWord_kBonacciSubst (k : ℕ) :
    ∀ w : List (Fin k), w.length ≤ (applyWord (kBonacciSubst k) w).length
  | [] => by simp
  | a :: w => by
    rw [List.length_cons, applyWord_cons, List.length_append]
    have ha := (isNonErasing_kBonacciSubst k).length_pos a
    have hw := length_le_length_applyWord_kBonacciSubst k w
    omega

/-- For `2 ≤ k`, the iterate lengths `|φ^n(0)|` of `kBonacciSubst k` are strictly increasing in
`n : ℕ`. -/
theorem strictMono_length_iterate_kBonacciSubst {k : ℕ} (hk : 2 ≤ k) :
    StrictMono fun n : ℕ ↦ ((applyWord (kBonacciSubst k))^[n] [⟨0, by omega⟩]).length := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  set z : Fin k := ⟨0, by omega⟩
  have hz_mem : z ∈ (applyWord (kBonacciSubst k))^[n] [z] := by
    cases n with
    | zero => simp
    | succ m => exact zero_mem_iterate_kBonacciSubst z (m + 1) (by omega)
  obtain ⟨s₁, s₂, hsplit⟩ := List.append_of_mem hz_mem
  have hcons : s₁ ++ z :: s₂ = s₁ ++ [z] ++ s₂ := by simp
  rw [iterate_succ_apply', hsplit, hcons, applyWord_append, applyWord_append, applyWord_singleton,
    kBonacciSubst_of_lt (show z.1 + 1 < k by simp [z]; omega)]
  simp only [List.length_append, List.length_cons, List.length_nil]
  have h1 := length_le_length_applyWord_kBonacciSubst k s₁
  have h2 := length_le_length_applyWord_kBonacciSubst k s₂
  omega

/-- The infinite `k`-bonacci word `u = lim_{n → ∞} φ^n(0)` on `Fin k` for `2 ≤ k`. -/
def kBonacciWord (k : ℕ) (hk : 2 ≤ k) : ℕ → Fin k :=
  prolongFixedPoint (kBonacciSubst k) ⟨0, by omega⟩

theorem kBonacciWord_def (k : ℕ) (hk : 2 ≤ k) :
    kBonacciWord k hk = prolongFixedPoint (kBonacciSubst k) ⟨0, by omega⟩ := by rfl

@[simp] theorem kBonacciWord_zero {k : ℕ} (hk : 2 ≤ k) :
    kBonacciWord k hk 0 = ⟨0, by omega⟩ := by
  rw [kBonacciWord_def, prolongFixedPoint_zero]

/-- The infinite Tribonacci word on `Fin 3`. -/
def tribonacciWord : ℕ → Fin 3 := kBonacciWord 3 (by decide)

theorem tribonacciWord_def : tribonacciWord = kBonacciWord 3 (by decide) := by rfl

/-- `kBonacciWord k hk` is a fixed point of `kBonacciSubst k`. -/
theorem isFixedPoint_kBonacciWord {k : ℕ} (hk : 2 ≤ k) :
    IsFixedPoint (kBonacciSubst k) (kBonacciWord k hk) := by
  rw [kBonacciWord_def]
  exact isFixedPoint_prolongFixedPoint (isProlongableAt_kBonacciSubst hk)

/-- `kBonacciWord k hk` is uniformly recurrent. -/
theorem isUniformlyRecurrentOneSided_kBonacciWord {k : ℕ} (hk : 2 ≤ k) :
    IsUniformlyRecurrentOneSided (kBonacciWord k hk) :=
  (isPrimitive_kBonacciSubst hk).isUniformlyRecurrentOneSided_of_isFixedPoint
    (isFixedPoint_kBonacciWord hk)

private def boolToFin2 (b : Bool) : Fin 2 := if b then 1 else 0

private lemma iterate_fibonacciSubstitution_eq_map :
    ∀ n : ℕ, (applyWord fibonacciSubstitution)^[n] [0] =
      (List.fibonacciWordIter n).map boolToFin2
  | 0 => by simp [List.fibonacciWordIter_zero, boolToFin2]
  | n + 1 => by
    rw [iterate_succ_apply', iterate_fibonacciSubstitution_eq_map n, List.fibonacciWordIter_succ,
      List.fibonacciSubst_def, applyWord_def, List.flatMap_map, List.map_flatMap]
    congr 1; ext b; cases b <;> rfl

private lemma lt_fib_add_two : ∀ m : ℕ, m < Nat.fib (m + 2)
  | 0 => by decide
  | 1 => by decide
  | m + 2 => by
    have h1 := lt_fib_add_two m
    have h2 := lt_fib_add_two (m + 1)
    have h3 : Nat.fib (m + 2 + 2) = Nat.fib (m + 2) + Nat.fib (m + 1 + 2) := Nat.fib_add_two
    omega

/-- At `k = 2`, the `k`-bonacci word equals `fibonacciFinWord`. -/
theorem kBonacciWord_two : kBonacciWord 2 (by decide) = fibonacciFinWord := by
  ext m : 1
  have hiter : m < (List.fibonacciWordIter m).length := by
    rw [List.length_fibonacciWordIter]; exact lt_fib_add_two m
  have hlen : m < ((applyWord fibonacciSubstitution)^[m] [(0 : Fin 2)]).length := by
    rw [iterate_fibonacciSubstitution_eq_map, List.length_map]; exact hiter
  have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  rw [kBonacciWord_def, h0, kBonacciSubst_two,
    prolongFixedPoint_eq_getElem isProlongableAt_fibonacciSubstitution hlen]
  simp only [iterate_fibonacciSubstitution_eq_map, List.getElem_map, fibonacciFinWord_def,
    List.fibonacciWord_def, boolToFin2]
  rfl

/-- The Tribonacci number sequence `t_0 = 1`, `t_1 = 2`, `t_2 = 4`, and
`t_{n + 3} = t_{n + 2} + t_{n + 1} + t_n`. -/
def tribonacciNumber : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | n + 3 => tribonacciNumber (n + 2) + tribonacciNumber (n + 1) + tribonacciNumber n

theorem tribonacciNumber_def (n : ℕ) :
    tribonacciNumber n =
      match n with
      | 0 => 1
      | 1 => 2
      | 2 => 4
      | m + 3 => tribonacciNumber (m + 2) + tribonacciNumber (m + 1) + tribonacciNumber m := by
  cases n with
  | zero => rfl
  | succ n => cases n with
    | zero => rfl
    | succ n => cases n <;> rfl

@[simp] theorem tribonacciNumber_zero : tribonacciNumber 0 = 1 := by rfl
@[simp] theorem tribonacciNumber_one : tribonacciNumber 1 = 2 := by rfl
@[simp] theorem tribonacciNumber_two : tribonacciNumber 2 = 4 := by rfl

@[simp] theorem tribonacciNumber_add_three (n : ℕ) :
    tribonacciNumber (n + 3) =
      tribonacciNumber (n + 2) + tribonacciNumber (n + 1) + tribonacciNumber n := by rfl

/-- Every Tribonacci number `tribonacciNumber n` is strictly positive. -/
theorem tribonacciNumber_pos (n : ℕ) : 0 < tribonacciNumber n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => decide
    | m + 3 =>
      have := ih m (by omega)
      simp only [tribonacciNumber_add_three]; omega

private lemma length_iterate_tribonacciSubst_steps (n : ℕ) :
    ((applyWord tribonacciSubst)^[n + 1] [0]).length =
        ((applyWord tribonacciSubst)^[n] [0]).length +
          ((applyWord tribonacciSubst)^[n] [1]).length ∧
      ((applyWord tribonacciSubst)^[n + 1] [1]).length =
        ((applyWord tribonacciSubst)^[n] [0]).length +
          ((applyWord tribonacciSubst)^[n] [2]).length ∧
      ((applyWord tribonacciSubst)^[n + 1] [2]).length =
        ((applyWord tribonacciSubst)^[n] [0]).length := by
  refine ⟨?_, ?_, ?_⟩
  · rw [iterate_succ_apply, applyWord_singleton, tribonacciSubst_zero,
      show ([0, 1] : List (Fin 3)) = [0] ++ [1] from rfl, applyWord_iterate_append,
      List.length_append]
  · rw [iterate_succ_apply, applyWord_singleton, tribonacciSubst_one,
      show ([0, 2] : List (Fin 3)) = [0] ++ [2] from rfl, applyWord_iterate_append,
      List.length_append]
  · rw [iterate_succ_apply, applyWord_singleton, tribonacciSubst_two]

/-- For every `n : ℕ`, the word `(applyWord tribonacciSubst)^[n] [0]` has length
`tribonacciNumber n`. -/
theorem length_iterate_tribonacciSubst (n : ℕ) :
    ((applyWord tribonacciSubst)^[n] [0]).length = tribonacciNumber n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | 2 =>
      rw [(length_iterate_tribonacciSubst_steps 1).1,
        (length_iterate_tribonacciSubst_steps 0).1,
        (length_iterate_tribonacciSubst_steps 0).2.1]
      simp
    | m + 3 =>
      have s2 := (length_iterate_tribonacciSubst_steps (m + 2)).1
      have s1 := (length_iterate_tribonacciSubst_steps (m + 1)).2.1
      have s0 := (length_iterate_tribonacciSubst_steps m).2.2
      rw [s2, s1, s0, ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega),
        tribonacciNumber_add_three]
      omega

/-- The Tribonacci number sequence `tribonacciNumber` is strictly increasing. -/
theorem strictMono_tribonacciNumber : StrictMono tribonacciNumber := by
  have heq : tribonacciNumber = fun n : ℕ ↦ ((applyWord (kBonacciSubst 3))^[n] [0]).length := by
    ext n; rw [← tribonacciSubst_def, length_iterate_tribonacciSubst]
  rw [heq]
  exact strictMono_length_iterate_kBonacciSubst (by decide)

end KBonacciWord

/-! ### 2. Iterated Palindromic Closures and Irreducible Balanced-Pair Tiles -/

section PalindromesAndTiles

/-- Iterated palindromic closure `pal(a)` over `Fin k` for integer index `a` (`-1 ≤ a < k`):
`pal(-1) = []` and `pal(a) = pal(a - 1) ++ [a] ++ pal(a - 1)` for `0 ≤ a < k`. -/
def kBonacciPal (k : ℕ) (a : ℤ) : List (Fin k) :=
  if _ : 0 ≤ a ∧ a < k then
    kBonacciPal k (a - 1) ++ [⟨a.toNat, by omega⟩] ++ kBonacciPal k (a - 1)
  else []
termination_by (a + 1).toNat
decreasing_by omega

theorem kBonacciPal_def (k : ℕ) (a : ℤ) :
    kBonacciPal k a =
      if _ : 0 ≤ a ∧ a < k then
        kBonacciPal k (a - 1) ++ [⟨a.toNat, by omega⟩] ++ kBonacciPal k (a - 1)
      else [] := by
  rw [kBonacciPal]

@[simp] theorem kBonacciPal_neg_one (k : ℕ) : kBonacciPal k (-1) = [] := by
  rw [kBonacciPal]; simp

theorem kBonacciPal_of_nonneg {k : ℕ} {a : ℤ} (ha0 : 0 ≤ a) (hak : a < k) :
    kBonacciPal k a =
      kBonacciPal k (a - 1) ++ [⟨a.toNat, by omega⟩] ++ kBonacciPal k (a - 1) := by
  rw [kBonacciPal]; simp [ha0, hak]

@[simp] theorem kBonacciPal_zero {k : ℕ} (hk : 0 < k) :
    kBonacciPal k 0 = [⟨0, hk⟩] := by
  rw [kBonacciPal_of_nonneg le_rfl (by exact_mod_cast hk)]; simp

/-- Every iterated palindromic closure `kBonacciPal k a` is a palindrome. -/
@[simp] theorem reverse_kBonacciPal (k : ℕ) (a : ℤ) :
    (kBonacciPal k a).reverse = kBonacciPal k a := by
  induction hn : (a + 1).toNat using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases h : 0 ≤ a ∧ a < k
    · rw [kBonacciPal_of_nonneg h.1 h.2]
      have ihr := ih ((a - 1 + 1).toNat) (by omega) (a - 1) rfl
      simp [List.reverse_append, ihr, List.append_assoc]
    · rw [kBonacciPal]; simp [h]

/-- Length formula `|pal(a)| = 2^(a + 1) - 1` for `-1 ≤ a < k`. -/
theorem length_kBonacciPal {k : ℕ} {a : ℤ} (ha0 : -1 ≤ a) (hak : a < k) :
    (kBonacciPal k a).length = 2 ^ (a + 1).toNat - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, a = (m : ℤ) - 1 := ⟨(a + 1).toNat, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hm1, kBonacciPal_of_nonneg (by omega) (by omega), List.length_append, List.length_append,
      List.length_singleton, ih (by omega) (by omega)]
    have h1 : ((m : ℤ) - 1 + 1).toNat = m := by omega
    have h2 : ((m : ℤ) + 1).toNat = m + 1 := by omega
    have := Nat.one_le_pow m 2 (by decide)
    rw [h1, h2, Nat.pow_succ]; omega

/-- Every letter appearing in `kBonacciPal k a` (`-1 ≤ a < k`) has value at most `a`. -/
theorem val_le_of_mem_kBonacciPal {k : ℕ} {a : ℤ} (ha0 : -1 ≤ a) (hak : a < k)
    {x : Fin k} (hx : x ∈ kBonacciPal k a) : (x.1 : ℤ) ≤ a := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, a = (m : ℤ) - 1 := ⟨(a + 1).toNat, by omega⟩
  induction m with
  | zero => simp at hx
  | succ m ih =>
    have hm1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hm1, kBonacciPal_of_nonneg (by omega) (by omega)] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx
    · have := ih (by omega) (by omega) hx; omega
    · simp
    · have := ih (by omega) (by omega) hx; omega

/-- For `-1 ≤ c ≤ b < k`, `kBonacciPal k c` is a prefix of `kBonacciPal k b`. -/
theorem isPrefix_kBonacciPal {k : ℕ} {c b : ℤ} (hc : -1 ≤ c) (hcb : c ≤ b) (hb : b < k) :
    kBonacciPal k c <+: kBonacciPal k b := by
  induction hd : (b - c).toNat generalizing b with
  | zero =>
    have hcb_eq : c = b := by omega
    rw [hcb_eq]
  | succ d ih =>
    refine (ih (b := b - 1) (by omega) (by omega) (by omega)).trans ?_
    rw [kBonacciPal_of_nonneg (by omega) hb, List.append_assoc]
    exact List.prefix_append _ _

/-- For `-1 ≤ c ≤ b < k`, `kBonacciPal k c` is a suffix of `kBonacciPal k b`. -/
theorem isSuffix_kBonacciPal {k : ℕ} {c b : ℤ} (hc : -1 ≤ c) (hcb : c ≤ b) (hb : b < k) :
    kBonacciPal k c <:+ kBonacciPal k b := by
  rw [← List.reverse_prefix, reverse_kBonacciPal, reverse_kBonacciPal]
  exact isPrefix_kBonacciPal hc hcb hb

/-- Key morphism identity `φ(pal(a)) ++ [0] = pal(a + 1)` for `-1 ≤ a ≤ k - 2`. -/
theorem applyWord_kBonacciPal_append_zero {k : ℕ} (hk : 2 ≤ k) {a : ℤ}
    (ha_lo : -1 ≤ a) (ha_hi : a ≤ (k : ℤ) - 2) :
    applyWord (kBonacciSubst k) (kBonacciPal k a) ++ [⟨0, by omega⟩] =
      kBonacciPal k (a + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, a = (m : ℤ) - 1 := ⟨(a + 1).toNat, by omega⟩
  induction m with
  | zero =>
    rw [show ((0 : ℕ) : ℤ) - 1 = -1 by omega, kBonacciPal_neg_one, applyWord_nil, List.nil_append,
      show (-1 : ℤ) + 1 = 0 by omega, kBonacciPal_zero (by omega)]
  | succ m ih =>
    have hm_lt1 : m + 1 < k := by omega
    have ih' : applyWord (kBonacciSubst k) (kBonacciPal k ((m : ℤ) - 1)) ++ [⟨0, by omega⟩] =
        kBonacciPal k (m : ℤ) := by simpa using ih (by omega) (by omega)
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega,
      kBonacciPal_of_nonneg (by omega) (by omega), applyWord_append, applyWord_append,
      applyWord_singleton]
    have hsub : kBonacciSubst k ⟨(m : ℤ).toNat, by omega⟩ =
        [⟨0, by omega⟩, ⟨m + 1, hm_lt1⟩] := by
      rw [show (⟨(m : ℤ).toNat, by omega⟩ : Fin k) = ⟨m, by omega⟩ by ext; simp,
        kBonacciSubst_of_lt hm_lt1]
    have hgoal : kBonacciPal k ((m : ℤ) + 1) =
        kBonacciPal k (m : ℤ) ++ [⟨m + 1, hm_lt1⟩] ++ kBonacciPal k (m : ℤ) := by
      rw [kBonacciPal_of_nonneg (by omega) (by omega)]
      have h1 : (m : ℤ) + 1 - 1 = (m : ℤ) := by omega
      have h2 : (⟨((m : ℤ) + 1).toNat, by omega⟩ : Fin k) = ⟨m + 1, hm_lt1⟩ := by ext; simp
      rw [h1, h2]
    rw [hsub, hgoal, ← ih']; simp [List.append_assoc]

/-- Left free-group quotient `pal(c)⁻¹ pal(b)` (removing prefix `pal(c)` from `pal(b)`). -/
def palLeftQuot (k : ℕ) (c b : ℤ) : List (Fin k) :=
  (kBonacciPal k b).drop (kBonacciPal k c).length

theorem palLeftQuot_def (k : ℕ) (c b : ℤ) :
    palLeftQuot k c b = (kBonacciPal k b).drop (kBonacciPal k c).length := by rfl

/-- Right free-group quotient `pal(b) pal(c)⁻¹` (removing suffix `pal(c)` from `pal(b)`). -/
def palRightQuot (k : ℕ) (b c : ℤ) : List (Fin k) :=
  (kBonacciPal k b).take ((kBonacciPal k b).length - (kBonacciPal k c).length)

theorem palRightQuot_def (k : ℕ) (b c : ℤ) :
    palRightQuot k b c =
      (kBonacciPal k b).take ((kBonacciPal k b).length - (kBonacciPal k c).length) := by rfl

/-- Appending `palLeftQuot k c b` on the right of `kBonacciPal k c` recovers `kBonacciPal k b`. -/
theorem append_palLeftQuot {k : ℕ} {c b : ℤ} (hc : -1 ≤ c) (hcb : c ≤ b) (hb : b < k) :
    kBonacciPal k c ++ palLeftQuot k c b = kBonacciPal k b := by
  obtain ⟨w, hw⟩ := isPrefix_kBonacciPal hc hcb hb
  rw [palLeftQuot, ← hw, List.drop_left]

/-- Appending `kBonacciPal k c` on the right of `palRightQuot k b c` recovers `kBonacciPal k b`. -/
theorem palRightQuot_append {k : ℕ} {c b : ℤ} (hc : -1 ≤ c) (hcb : c ≤ b) (hb : b < k) :
    palRightQuot k b c ++ kBonacciPal k c = kBonacciPal k b := by
  obtain ⟨w, hw⟩ := isSuffix_kBonacciPal hc hcb hb
  rw [palRightQuot, ← hw, List.length_append, Nat.add_sub_cancel, List.take_left]

/-- Reversing `palLeftQuot k c b` yields `palRightQuot k b c`. -/
theorem reverse_palLeftQuot {k : ℕ} {c b : ℤ} (hc : -1 ≤ c) (hcb : c ≤ b) (hb : b < k) :
    (palLeftQuot k c b).reverse = palRightQuot k b c := by
  have h1 := congrArg List.reverse (append_palLeftQuot hc hcb hb)
  rw [List.reverse_append, reverse_kBonacciPal, reverse_kBonacciPal,
    ← palRightQuot_append hc hcb hb] at h1
  exact List.append_cancel_right h1

@[simp] theorem palLeftQuot_self (k : ℕ) (a : ℤ) : palLeftQuot k a a = [] := by
  simp [palLeftQuot]

@[simp] theorem palRightQuot_self (k : ℕ) (a : ℤ) : palRightQuot k a a = [] := by
  simp [palRightQuot]

@[simp] theorem palLeftQuot_neg_one (k : ℕ) (b : ℤ) : palLeftQuot k (-1) b = kBonacciPal k b := by
  simp [palLeftQuot]

@[simp] theorem palRightQuot_neg_one (k : ℕ) (b : ℤ) : palRightQuot k b (-1) = kBonacciPal k b := by
  simp [palRightQuot]

private lemma mem_b_palRightQuot {k : ℕ} {c b : ℤ} (hc : -1 ≤ c) (hcb : c < b) (hb : b < k) :
    (⟨b.toNat, by omega⟩ : Fin k) ∈ palRightQuot k b c := by
  have h1 : (kBonacciPal k (b - 1) ++ [⟨b.toNat, by omega⟩] ++ palRightQuot k (b - 1) c) ++
      kBonacciPal k c = palRightQuot k b c ++ kBonacciPal k c := by
    rw [List.append_assoc, List.append_assoc, palRightQuot_append hc (by omega) (by omega),
      ← List.append_assoc, ← kBonacciPal_of_nonneg (by omega) hb, palRightQuot_append hc hcb.le hb]
  rw [← List.append_cancel_right h1]; simp

private lemma val_le_of_mem_palRightQuot {k : ℕ} {c b : ℤ} (hb0 : -1 ≤ b) (hb : b < k)
    {x : Fin k} (hx : x ∈ palRightQuot k b c) : (x.1 : ℤ) ≤ b :=
  val_le_of_mem_kBonacciPal hb0 hb (List.mem_of_mem_take hx)

private lemma val_le_of_mem_palLeftQuot {k : ℕ} {c b : ℤ} (hb0 : -1 ≤ b) (hb : b < k)
    {x : Fin k} (hx : x ∈ palLeftQuot k c b) : (x.1 : ℤ) ≤ b :=
  val_le_of_mem_kBonacciPal hb0 hb (List.mem_of_mem_drop hx)

/-- Symbolic mismatch triple `[a, b, c]` in `Σ_⊥^3` (`-1 ≤ c < b < a < k` or
`-1 ≤ a < b < c < k`), forming the vertex set `Γ_0` of the mismatch incidence digraph. -/
@[ext]
structure KBonacciMismatch (k : ℕ) where
  /-- First coordinate in `Σ_⊥ = {-1, 0, ..., k - 1}`. -/
  a : ℤ
  /-- Middle coordinate in `Σ_⊥ = {-1, 0, ..., k - 1}`. -/
  b : ℤ
  /-- Third coordinate in `Σ_⊥ = {-1, 0, ..., k - 1}`. -/
  c : ℤ
  /-- Range bounds and strict monotonicity (`-1 ≤ c < b < a < k` or `-1 ≤ a < b < c < k`). -/
  hvalid : (-1 ≤ c ∧ c < b ∧ b < a ∧ a < k) ∨ (-1 ≤ a ∧ a < b ∧ b < c ∧ c < k)
  deriving DecidableEq

/-- Reversal involution `[a, b, c] ↦ [c, b, a]` on `KBonacciMismatch k`. -/
def KBonacciMismatch.swap {k : ℕ} (m : KBonacciMismatch k) : KBonacciMismatch k :=
  ⟨m.c, m.b, m.a, m.hvalid.symm⟩

theorem KBonacciMismatch.swap_def {k : ℕ} (m : KBonacciMismatch k) :
    m.swap = ⟨m.c, m.b, m.a, m.hvalid.symm⟩ := by rfl

@[simp] theorem KBonacciMismatch.swap_a {k : ℕ} (m : KBonacciMismatch k) : m.swap.a = m.c := by rfl
@[simp] theorem KBonacciMismatch.swap_b {k : ℕ} (m : KBonacciMismatch k) : m.swap.b = m.b := by rfl
@[simp] theorem KBonacciMismatch.swap_c {k : ℕ} (m : KBonacciMismatch k) : m.swap.c = m.a := by rfl

@[simp] theorem KBonacciMismatch.swap_swap {k : ℕ} (m : KBonacciMismatch k) : m.swap.swap = m := by
  ext <;> simp

/-- Every mismatch triple in `KBonacciMismatch k` requires `2 ≤ k`. -/
theorem KBonacciMismatch.two_le {k : ℕ} (m : KBonacciMismatch k) : 2 ≤ k := by
  have := m.hvalid; omega

/-- Equivalence encoding `KBonacciMismatch k` as a subtype of `(Fin (k + 1))^3`. -/
def kBonacciMismatchEquiv (k : ℕ) :
    {t : Fin (k + 1) × Fin (k + 1) × Fin (k + 1) //
      (t.2.2.1 < t.2.1.1 ∧ t.2.1.1 < t.1.1) ∨ (t.1.1 < t.2.1.1 ∧ t.2.1.1 < t.2.2.1)} ≃
      KBonacciMismatch k where
  toFun t := ⟨(t.1.1.1 : ℤ) - 1, (t.1.2.1.1 : ℤ) - 1, (t.1.2.2.1 : ℤ) - 1, by
    have := t.1.1.2; have := t.1.2.1.2; have := t.1.2.2.2
    rcases t.2 with h | h <;> [left; right] <;> omega⟩
  invFun m := ⟨(⟨(m.a + 1).toNat, by have := m.hvalid; omega⟩,
      ⟨(m.b + 1).toNat, by have := m.hvalid; omega⟩,
      ⟨(m.c + 1).toNat, by have := m.hvalid; omega⟩), by
    rcases m.hvalid with h | h <;> [left; right] <;> simp <;> omega⟩
  left_inv t := by ext <;> simp
  right_inv m := by have := m.hvalid; ext <;> simp <;> omega

/-- Finite type instance on `KBonacciMismatch k`. -/
instance instFintypeKBonacciMismatch (k : ℕ) : Fintype (KBonacciMismatch k) :=
  Fintype.ofEquiv _ (kBonacciMismatchEquiv k)

/-- Symbolic balanced-pair alphabet `Γ_k` consisting of coincidences `[a]` (`a : Fin k`) and
mismatch triples `[a, b, c]` (`KBonacciMismatch k`). -/
inductive KBonacciTile (k : ℕ)
  | coinc (a : Fin k)
  | mismatch (m : KBonacciMismatch k)
  deriving DecidableEq

/-- Top-bottom swap involution on `KBonacciTile k`. -/
def KBonacciTile.swap {k : ℕ} : KBonacciTile k → KBonacciTile k
  | .coinc a => .coinc a
  | .mismatch m => .mismatch m.swap

theorem KBonacciTile.swap_def {k : ℕ} (t : KBonacciTile k) :
    t.swap = match t with | .coinc a => .coinc a | .mismatch m => .mismatch m.swap := by rfl

@[simp] theorem KBonacciTile.swap_coinc {k : ℕ} (a : Fin k) :
    (KBonacciTile.coinc a).swap = .coinc a := by rfl

@[simp] theorem KBonacciTile.swap_mismatch {k : ℕ} (m : KBonacciMismatch k) :
    (KBonacciTile.mismatch m).swap = .mismatch m.swap := by rfl

@[simp] theorem KBonacciTile.swap_swap {k : ℕ} (t : KBonacciTile k) : t.swap.swap = t := by
  cases t <;> simp

/-- Equivalence between `Fin k ⊕ KBonacciMismatch k` and `KBonacciTile k`. -/
def kBonacciTileEquiv (k : ℕ) : Fin k ⊕ KBonacciMismatch k ≃ KBonacciTile k where
  toFun | .inl a => .coinc a | .inr m => .mismatch m
  invFun | .coinc a => .inl a | .mismatch m => .inr m
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Finite type instance on `KBonacciTile k`. -/
instance instFintypeKBonacciTile (k : ℕ) : Fintype (KBonacciTile k) :=
  Fintype.ofEquiv _ (kBonacciTileEquiv k)

/-- Concrete balanced-pair realization of a mismatch tile `[a, b, c]`. -/
def KBonacciMismatch.toPair {k : ℕ} (m : KBonacciMismatch k) : List (Fin k) × List (Fin k) :=
  have hv := m.hvalid
  if _ : m.c < m.b ∧ m.b < m.a then
    ([⟨m.a.toNat, by omega⟩] ++ palRightQuot k m.b m.c,
      palLeftQuot k m.c m.b ++ [⟨m.a.toNat, by omega⟩])
  else
    (palLeftQuot k m.a m.b ++ [⟨m.c.toNat, by omega⟩],
      [⟨m.c.toNat, by omega⟩] ++ palRightQuot k m.b m.a)

theorem KBonacciMismatch.toPair_def {k : ℕ} (m : KBonacciMismatch k) :
    m.toPair =
      have hv := m.hvalid
      if _ : m.c < m.b ∧ m.b < m.a then
        ([⟨m.a.toNat, by omega⟩] ++ palRightQuot k m.b m.c,
          palLeftQuot k m.c m.b ++ [⟨m.a.toNat, by omega⟩])
      else
        (palLeftQuot k m.a m.b ++ [⟨m.c.toNat, by omega⟩],
          [⟨m.c.toNat, by omega⟩] ++ palRightQuot k m.b m.a) := by rfl

theorem KBonacciMismatch.toPair_of_gt {k : ℕ} (m : KBonacciMismatch k)
    (h : m.c < m.b ∧ m.b < m.a) :
    m.toPair =
      ([⟨m.a.toNat, by have := m.hvalid; omega⟩] ++ palRightQuot k m.b m.c,
        palLeftQuot k m.c m.b ++ [⟨m.a.toNat, by have := m.hvalid; omega⟩]) := by
  simp [KBonacciMismatch.toPair, h]

theorem KBonacciMismatch.toPair_of_lt {k : ℕ} (m : KBonacciMismatch k)
    (h : m.a < m.b ∧ m.b < m.c) :
    m.toPair =
      (palLeftQuot k m.a m.b ++ [⟨m.c.toNat, by have := m.hvalid; omega⟩],
        [⟨m.c.toNat, by have := m.hvalid; omega⟩] ++ palRightQuot k m.b m.a) := by
  have hngt : ¬ (m.c < m.b ∧ m.b < m.a) := by omega
  simp [KBonacciMismatch.toPair, hngt]

@[simp] theorem KBonacciMismatch.toPair_swap {k : ℕ} (m : KBonacciMismatch k) :
    m.swap.toPair = m.toPair.swap := by
  rcases m.hvalid with ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩
  · rw [toPair_of_gt m ⟨h1, h2⟩, toPair_of_lt m.swap ⟨h1, h2⟩]; simp
  · rw [toPair_of_lt m ⟨h1, h2⟩, toPair_of_gt m.swap ⟨h1, h2⟩]; simp

/-- Explicit balanced-pair realization `([0, c], [c, 0])` of `[-1, 0, c]` for `1 ≤ c < k`. -/
theorem KBonacciMismatch.toPair_neg_one_zero {k c : ℕ} (hc0 : 1 ≤ c) (hck : c < k) :
    (⟨-1, 0, c, by right; omega⟩ : KBonacciMismatch k).toPair =
      ([⟨0, by omega⟩, ⟨c, hck⟩], [⟨c, hck⟩, ⟨0, by omega⟩]) := by
  set m : KBonacciMismatch k := ⟨-1, 0, c, by right; omega⟩
  rw [m.toPair_of_lt ⟨by simp [m], by simp [m]; omega⟩]
  simp [m, show 0 < k by omega]

/-- Explicit balanced-pair realization `([0, 1, 0, 2], [2, 0, 1, 0])` of the Tribonacci tile
`[-1, 1, 2]`. -/
theorem toPair_tribonacci_neg_one_one_two :
    (⟨-1, 1, 2, by right; omega⟩ : KBonacciMismatch 3).toPair =
      ([0, 1, 0, 2], [2, 0, 1, 0]) := by
  set m : KBonacciMismatch 3 := ⟨-1, 1, 2, by right; omega⟩
  rw [m.toPair_of_lt ⟨by simp [m], by simp [m]⟩]
  have hp1 : kBonacciPal 3 1 = [0, 1, 0] := by
    rw [kBonacciPal_of_nonneg (by omega) (by omega)]; simp
  simp [m, hp1]

/-- Concrete balanced-pair realization `toPair : KBonacciTile k → List (Fin k) × List (Fin k)`. -/
def KBonacciTile.toPair {k : ℕ} : KBonacciTile k → List (Fin k) × List (Fin k)
  | .coinc a => ([a], [a])
  | .mismatch m => m.toPair

theorem KBonacciTile.toPair_def {k : ℕ} (t : KBonacciTile k) :
    t.toPair = match t with | .coinc a => ([a], [a]) | .mismatch m => m.toPair := by rfl

@[simp] theorem KBonacciTile.toPair_coinc {k : ℕ} (a : Fin k) :
    (KBonacciTile.coinc a).toPair = ([a], [a]) := by rfl

@[simp] theorem KBonacciTile.toPair_mismatch {k : ℕ} (m : KBonacciMismatch k) :
    (KBonacciTile.mismatch m).toPair = m.toPair := by rfl

@[simp] theorem KBonacciTile.toPair_swap {k : ℕ} (t : KBonacciTile k) :
    t.swap.toPair = t.toPair.swap := by
  cases t with | coinc _ => simp | mismatch m => simp

private lemma isIrreducibleBalancedPair_symm {α : Type*} [DecidableEq α] {p : List α × List α}
    (hp : IsIrreducibleBalancedPair p) : IsIrreducibleBalancedPair p.swap := by
  rw [isIrreducibleBalancedPair_iff_no_proper_prefix] at hp ⊢
  exact ⟨hp.1.symm, fun r hr0 hrlen hbal ↦
    hp.2 r hr0 (by simpa [hp.1.length_eq] using hrlen) hbal.symm⟩

private lemma isIrreducibleBalancedPair_mismatch_gt {k : ℕ} (m : KBonacciMismatch k)
    (h : m.c < m.b ∧ m.b < m.a) : IsIrreducibleBalancedPair m.toPair := by
  have hv := m.hvalid
  rw [m.toPair_of_gt h, isIrreducibleBalancedPair_iff_no_proper_prefix]
  set aFin : Fin k := ⟨m.a.toNat, by omega⟩
  have hrev := reverse_palLeftQuot (k := k) (c := m.c) (b := m.b) (by omega) h.1.le (by omega)
  have hbal : IsBalancedPair ([aFin] ++ palRightQuot k m.b m.c,
      palLeftQuot k m.c m.b ++ [aFin]) := by
    rw [isBalancedPair_iff]
    refine ⟨by simp, by simp, fun x ↦ ?_⟩
    rw [← hrev, List.singleton_append, List.count_cons, List.count_reverse, List.count_append,
      List.count_singleton]
  refine ⟨hbal, fun r hr0 hrlen hpre ↦ ?_⟩
  simp only [List.singleton_append, List.length_cons] at hrlen hpre
  have hlen_eq : (palRightQuot k m.b m.c).length = (palLeftQuot k m.c m.b).length := by
    rw [← hrev, List.length_reverse]
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hcnt := hpre.2.2 aFin
  simp only [List.take_succ_cons, List.count_cons_self] at hcnt
  rw [List.take_append_of_le_length (by omega)] at hcnt
  have hnotmem : aFin ∉ (palLeftQuot k m.c m.b).take (r' + 1) := fun hx ↦ by
    have hle := val_le_of_mem_palLeftQuot (by omega) (by omega) (List.mem_of_mem_take hx)
    simp only [aFin] at hle; omega
  rw [List.count_eq_zero.mpr hnotmem] at hcnt; omega

/-- Every mismatch tile in `KBonacciMismatch k` realizes a genuine `IsMismatch` balanced pair. -/
theorem isMismatch_toPair_mismatch {k : ℕ} (m : KBonacciMismatch k) : IsMismatch m.toPair := by
  have hirr : IsIrreducibleBalancedPair m.toPair := by
    rcases m.hvalid with ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩
    · exact isIrreducibleBalancedPair_mismatch_gt m ⟨h1, h2⟩
    · simpa using isIrreducibleBalancedPair_symm
        (isIrreducibleBalancedPair_mismatch_gt m.swap ⟨h1, h2⟩)
  rw [isMismatch_iff, isCoincidence_iff_isBalancedPair_length_one]
  refine ⟨hirr, fun ⟨_, hlen⟩ ↦ ?_⟩
  rcases m.hvalid with ⟨hc, h1, h2, ha⟩ | ⟨ha, h1, h2, hc⟩
  · rw [m.toPair_of_gt ⟨h1, h2⟩] at hlen
    have hpos := List.length_pos_of_mem (mem_b_palRightQuot (k := k) (b := m.b) hc h1 (by omega))
    simp only [List.singleton_append, List.length_cons] at hlen; omega
  · rw [m.toPair_of_lt ⟨h1, h2⟩] at hlen
    have hpos := List.length_pos_of_mem (mem_b_palRightQuot (k := k) (b := m.b) ha h1 (by omega))
    have hrev := reverse_palLeftQuot (k := k) ha h1.le (by omega)
    simp only [List.length_append, List.length_singleton] at hlen
    rw [← List.length_reverse, hrev] at hlen; omega

/-- Every tile in `KBonacciTile k` realizes an irreducible balanced pair. -/
theorem isIrreducibleBalancedPair_toPair {k : ℕ} (t : KBonacciTile k) :
    IsIrreducibleBalancedPair t.toPair := by
  cases t with
  | coinc a => exact IsCoincidence.isIrreducibleBalancedPair ⟨a, rfl⟩
  | mismatch m => exact (isMismatch_toPair_mismatch m).1

/-- Every tile in `KBonacciTile k` realizes a balanced pair. -/
theorem isBalancedPair_toPair {k : ℕ} (t : KBonacciTile k) : IsBalancedPair t.toPair :=
  (isIrreducibleBalancedPair_toPair t).isBalancedPair

/-- For every tile `t : KBonacciTile k`, `t.toPair.1` and `t.toPair.2` have equal length. -/
theorem KBonacciTile.toPair_length_eq {k : ℕ} (t : KBonacciTile k) :
    t.toPair.1.length = t.toPair.2.length :=
  (isBalancedPair_toPair t).length_eq

/-- `t.toPair` is a coincidence if and only if `t` is of the form `KBonacciTile.coinc a`. -/
theorem isCoincidence_toPair_iff {k : ℕ} {t : KBonacciTile k} :
    IsCoincidence t.toPair ↔ ∃ a : Fin k, t = .coinc a := by
  cases t with
  | coinc a => simp [isCoincidence_iff]
  | mismatch m =>
    simp only [KBonacciTile.toPair_mismatch, reduceCtorEq, exists_false, iff_false]
    exact (isMismatch_toPair_mismatch m).2

private lemma mismatch_gt_inj {k : ℕ} {m₁ m₂ : KBonacciMismatch k}
    (h₁ : m₁.c < m₁.b ∧ m₁.b < m₁.a) (h₂ : m₂.c < m₂.b ∧ m₂.b < m₂.a)
    (heq : m₁.toPair = m₂.toPair) : m₁ = m₂ := by
  have hv₁ := m₁.hvalid; have hv₂ := m₂.hvalid
  rw [m₁.toPair_of_gt h₁, m₂.toPair_of_gt h₂, Prod.mk.injEq] at heq
  obtain ⟨htop, _⟩ := heq
  simp only [List.singleton_append, List.cons.injEq] at htop
  obtain ⟨ha_fin, hquot⟩ := htop
  have ha_eq : m₁.a = m₂.a := by have hv := congrArg Fin.val ha_fin; simp only at hv; omega
  have hb₁ : (⟨m₁.b.toNat, by omega⟩ : Fin k) ∈ palRightQuot k m₂.b m₂.c := by
    rw [← hquot]; exact mem_b_palRightQuot (k := k) (b := m₁.b) (by omega) h₁.1 (by omega)
  have hb₂ : (⟨m₂.b.toNat, by omega⟩ : Fin k) ∈ palRightQuot k m₁.b m₁.c := by
    rw [hquot]; exact mem_b_palRightQuot (k := k) (b := m₂.b) (by omega) h₂.1 (by omega)
  have hb_le₁ := val_le_of_mem_palRightQuot (b := m₂.b) (by omega) (by omega) hb₁
  have hb_le₂ := val_le_of_mem_palRightQuot (b := m₁.b) (by omega) (by omega) hb₂
  simp only at hb_le₁ hb_le₂
  have hb_eq : m₁.b = m₂.b := by omega
  have hlen₁ := congrArg List.length (palRightQuot_append (k := k) (c := m₁.c) (b := m₁.b)
    (by omega) h₁.1.le (by omega))
  have hlen₂ := congrArg List.length (palRightQuot_append (k := k) (c := m₂.c) (b := m₂.b)
    (by omega) h₂.1.le (by omega))
  have hqlen : (palRightQuot k m₁.b m₁.c).length = (palRightQuot k m₂.b m₂.c).length :=
    congrArg List.length hquot
  simp only [List.length_append, hb_eq] at hlen₁ hlen₂ hqlen
  have hpal_len : (kBonacciPal k m₁.c).length = (kBonacciPal k m₂.c).length := by omega
  rw [length_kBonacciPal (a := m₁.c) (by omega) (by omega),
    length_kBonacciPal (a := m₂.c) (by omega) (by omega)] at hpal_len
  have hp₁ := Nat.one_le_pow (m₁.c + 1).toNat 2 (by decide)
  have hp₂ := Nat.one_le_pow (m₂.c + 1).toNat 2 (by decide)
  have hpow_eq : (2 : ℕ) ^ (m₁.c + 1).toNat = 2 ^ (m₂.c + 1).toNat := by omega
  have hexp := Nat.pow_right_injective (by decide : 2 ≤ 2) hpow_eq
  ext <;> omega

private lemma mismatch_not_gt_and_lt {k : ℕ} {m₁ m₂ : KBonacciMismatch k}
    (h₁ : m₁.c < m₁.b ∧ m₁.b < m₁.a) (h₂ : m₂.a < m₂.b ∧ m₂.b < m₂.c) :
    m₁.toPair ≠ m₂.toPair := by
  have hv₁ := m₁.hvalid; have hv₂ := m₂.hvalid
  intro heq
  rw [m₁.toPair_of_gt h₁, m₂.toPair_of_lt h₂, Prod.mk.injEq] at heq
  obtain ⟨htop, hbot⟩ := heq
  have hmem : (⟨m₁.a.toNat, by omega⟩ : Fin k) ∈
      palLeftQuot k m₂.a m₂.b ++ [⟨m₂.c.toNat, by omega⟩] := by rw [← htop]; simp
  have ha_le_c : m₁.a ≤ m₂.c := by
    rcases List.mem_append.mp hmem with hx | hfin
    · have hle := val_le_of_mem_palLeftQuot (b := m₂.b) (by omega) (by omega) hx
      simp only at hle; omega
    · have hv := congrArg Fin.val (List.mem_singleton.mp hfin); simp only at hv; omega
  have hne : palLeftQuot k m₁.c m₁.b ≠ [] := fun hnil ↦ by
    have hrev := reverse_palLeftQuot (k := k) (by omega) h₁.1.le (by omega)
    rw [hnil, List.reverse_nil] at hrev
    exact List.not_mem_nil (hrev ▸ mem_b_palRightQuot (k := k) (b := m₁.b) (by omega) h₁.1
      (by omega))
  obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hne
  have hhead := congrArg List.head? hbot
  rw [hxs, List.cons_append, List.singleton_append, List.head?_cons, List.head?_cons,
    Option.some.injEq] at hhead
  have hx_le := val_le_of_mem_palLeftQuot (c := m₁.c) (b := m₁.b) (x := x) (by omega) (by omega)
    (by rw [hxs]; simp)
  rw [hhead] at hx_le
  have hm2c : ((⟨m₂.c.toNat, by omega⟩ : Fin k).1 : ℤ) = m₂.c := by simp; omega
  rw [hm2c] at hx_le; omega

/-- The realization map `KBonacciTile.toPair` is injective for every `k : ℕ`. -/
theorem KBonacciTile.toPair_injective (k : ℕ) : Injective (KBonacciTile.toPair (k := k)) := by
  intro t₁ t₂ heq
  cases t₁ with
  | coinc a₁ =>
    cases t₂ with
    | coinc a₂ =>
      simp only [toPair_coinc, Prod.mk.injEq, List.cons.injEq, and_true] at heq
      exact congrArg KBonacciTile.coinc heq.1
    | mismatch m₂ =>
      simp only [toPair_coinc, toPair_mismatch] at heq
      exact absurd ⟨a₁, heq.symm⟩ (isMismatch_toPair_mismatch m₂).2
  | mismatch m₁ =>
    cases t₂ with
    | coinc a₂ =>
      simp only [toPair_coinc, toPair_mismatch] at heq
      exact absurd ⟨a₂, heq⟩ (isMismatch_toPair_mismatch m₁).2
    | mismatch m₂ =>
      congr 1; simp only [toPair_mismatch] at heq
      rcases m₁.hvalid with ⟨_, h1a, h1b, _⟩ | ⟨_, h1a, h1b, _⟩ <;>
        rcases m₂.hvalid with ⟨_, h2a, h2b, _⟩ | ⟨_, h2a, h2b, _⟩
      · exact mismatch_gt_inj ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ heq
      · exact absurd heq (mismatch_not_gt_and_lt ⟨h1a, h1b⟩ ⟨h2a, h2b⟩)
      · exact absurd heq.symm (mismatch_not_gt_and_lt ⟨h2a, h2b⟩ ⟨h1a, h1b⟩)
      · have hs : m₁.swap.toPair = m₂.swap.toPair := by rw [m₁.toPair_swap, m₂.toPair_swap, heq]
        simpa using congrArg KBonacciMismatch.swap
          (mismatch_gt_inj (m₁ := m₁.swap) (m₂ := m₂.swap) ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ hs)

end PalindromesAndTiles

end Papers.arxiv_2405_05279
