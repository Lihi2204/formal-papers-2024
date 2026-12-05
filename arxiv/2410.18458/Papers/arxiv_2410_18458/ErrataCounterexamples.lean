module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, Miha Moškon, Miha Mraz,
   "On maximal almost balanced non-overlapping codes and non-overlapping codes with restricted
   run-lengths", arXiv:2410.18458 (v1), https://arxiv.org/abs/2410.18458v1, DOI:
   https://doi.org/10.1007/s40314-024-03055-0. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18458.BalancedCodes
public import Papers.arxiv_2410_18458.LevyRLLCodes
public import Papers.arxiv_2410_18458.RestrictedDyck
public import Papers.arxiv_2410_18458.RunLengthCodes

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Errata Counterexamples for `arXiv:2410.18458v1`

Collects machine-checked, genuine-carrier counterexamples proving that the printed statements
documented in `README.md#formalization-notes` fail under the standing assumptions of
Lidija Stanovnik, Miha Moškon, and Miha Mraz, *"On maximal almost balanced non-overlapping codes
and non-overlapping codes with restricted run-lengths"* (`arXiv:2410.18458v1`), alongside
references to the repaired theorems proved in the main modules.

## Counterexamples proved

1. `erratum_bilottaEven_size_summary` — Section 2.2 (L103–L104): omitting `i = 0` (`[m / 2]` vs
   `[0, m / 2]`) fails at `m = 0` (`1 ≠ 0`) and `m = 1` (`1 ≠ 0`).
2. `erratum_levyCode_prop1` — Section 2.2 Proposition 1 (`\label{proposition:size_levy}`, L135 &
   L143) at `(8, 2)`: `|C(8, 2)| = 3` vs L143 (`1`), L135 (`4`), and L135 with shifted `r - 1 + i`
   and unshifted `j`-bound `⌊(n / 2 - 2 * k) / r⌋` (`6`).
3. `erratum_section3_balanced_primitive_and_upperBound` — Section 3 First Proposition (L176) and
   Proposition 5 (`\label{balanced:upper_bound}`, L206): `μ(d)` vs `μ(n / d)` fails at `n = 4`,
   `ε = 0` (`4 ≠ -2`, and code size `1 > -1 / 2`).
4. `erratum_prop9_epsBalancedCode_size` — Section 3 Proposition 9 (`\label{proposition:size}`,
   L326): lower index `⟨i - k⟩` vs `⟨k + i - n⟩` fails at `n = 4`, `ε = 0.25` (`1 ≠ 0`).
5. `erratum_prop11_cyclicRLL_formula` — Section 4 First Proposition (L406): printed cyclic RLL
   multinomial formula gives `44 ≠ 6` at `(q, l, n) = (2, 2, 4)`.
6. `erratum_section4_primitive_rll_lemma_and_corollary` — Section 4 Lemma (L431) and Corollary
   (L437): fails at `(2, 2, 4)` (`4 ≠ -2`, `1 > -1 / 2`) and even with `μ(n / d)` at `(2, 1, 2)`
   (`2 ≠ 0`, `1 > 0`).
7. `erratum_prop12_rll_lowerBound` — Section 4 Second Proposition (L452): printed lower bound
   `(q - 1) ^ (l * m + 1 + r) * (q - 2) ^ m` gives `8 > 3 ≥ S_1(3, 4)` at `(q, l, n) = (3, 1, 4)`.
8. `erratum_prop15_dyckRLL_two` — Section 5 Proposition 15 (`\label{prop:d2n2}`, L578): Donaghey
   formula computes `|\mathcal{D}_{2(n-1), 2}|`, disagreeing with `|\mathcal{D}_{2n, 2}|` for
   `n ≥ 2` (`n = 2`: `1 ≠ 2`, `n = 3`: `2 ≠ 4`, `n = 4`: `4 ≠ 8`).
9. `erratum_prop16_and_expanded_levyRLL` — Section 5 Proposition 16 (L592) at `(6, 2, 2)` and
   `(6, 3, 3)`, and the expanded sandwich condition (L600) at `(10, 3, 3)`.
-/

public section

namespace Papers.arxiv_2410_18458

open Finset

/-! ### Helper arithmetic for Möbius values, singleton codes, and small cyclic RLL counts -/

private lemma moebius_two : (ArithmeticFunction.moebius 2 : ℤ) = -1 := by
  exact_mod_cast ArithmeticFunction.moebius_apply_prime Nat.prime_two

private lemma moebius_four : (ArithmeticFunction.moebius 4 : ℤ) = 0 := by
  rw [show (4 : ℕ) = 2 ^ 2 by rfl,
    ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by decide)]
  simp

private lemma isNonOverlapping_singleton_of_finset {α : Type*} {n : ℕ}
    {w : List α} (hlen : w.length = n)
    (hcut : ∀ k ∈ Finset.Ico 1 n, w.take k ≠ w.drop (n - k)) :
    IsNonOverlapping n ({w} : Finset (List α)) := by
  rw [isNonOverlapping_iff_take_ne_drop]
  refine ⟨fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact hlen, fun u hu v hv k hk ↦ ?_⟩
  rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
  exact hcut k hk

private lemma epsMinPos_four_zero : epsMinPos 4 0 = 2 := by
  rw [epsMinPos_def, show (0.5 - (0 : ℝ)) * ((4 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Nat.ceil_natCast]

private lemma epsMaxPos_four_zero : epsMaxPos 4 0 = 2 := by
  rw [epsMaxPos_def, show (0.5 + (0 : ℝ)) * ((4 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Nat.floor_natCast]

private lemma epsMinPos_two_zero : epsMinPos 2 0 = 1 := by
  rw [epsMinPos_def, show (0.5 - (0 : ℝ)) * ((2 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
    Nat.ceil_natCast]

private lemma epsMaxPos_two_zero : epsMaxPos 2 0 = 1 := by
  rw [epsMaxPos_def, show (0.5 + (0 : ℝ)) * ((2 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
    Nat.floor_natCast]

private lemma epsMinPos_one_zero : epsMinPos 1 0 = 1 := by
  rw [epsMinPos_def, show (0.5 - (0 : ℝ)) * ((1 : ℕ) : ℝ) = 0.5 by norm_num,
    Nat.ceil_eq_iff (by norm_num)]
  norm_num

private lemma epsMaxPos_one_zero : epsMaxPos 1 0 = 0 := by
  rw [epsMaxPos_def, show (0.5 + (0 : ℝ)) * ((1 : ℕ) : ℝ) = 0.5 by norm_num,
    Nat.floor_eq_iff (by norm_num)]
  norm_num

private lemma card_cyclicRLLWords_fin2_2_1 : (#(cyclicRLLWords (Fin 2) 2 1) : ℤ) = 2 := by
  rw [card_cyclicRLLWords_repaired (Fin 2) (by decide)]
  simp [Fintype.card_fin]

private lemma card_cyclicRLLWords_fin2_2_2 : (#(cyclicRLLWords (Fin 2) 2 2) : ℤ) = 4 := by
  rw [card_cyclicRLLWords_repaired (Fin 2) (by decide)]
  have hb : boundedCompCount 2 2 2 = 1 := by simp [boundedCompCount_def]
  simp [Fintype.card_fin, hb]

private lemma card_cyclicRLLWords_fin2_2_4 : (#(cyclicRLLWords (Fin 2) 2 4) : ℤ) = 6 := by
  rw [card_cyclicRLLWords_repaired (Fin 2) (by decide)]
  have hb2 : boundedCompCount 4 2 2 = 1 := by simp [boundedCompCount_def, Finset.sum_range_succ]
  have hb3 : boundedCompCount 4 3 2 = 3 := by simp [boundedCompCount_def]
  have hb4 : boundedCompCount 4 4 2 = 1 := by simp [boundedCompCount_def]
  rw [ite_eq_right_iff.mpr (by omega), zero_add,
    show Finset.Icc 2 4 = {2, 3, 4} by decide,
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.sum_singleton]
  norm_num [Fintype.card_fin, hb2, hb3, hb4]

/-! ### 1. Section 2.2 Bilotta even size display (L103–L104) -/

/-- Counterexample to Section 2.2 L103–L104 (`arXiv:2410.18458v1`): using `[m / 2]`
(`Icc 1 (m / 2)`) or `[(m + 1) / 2]` (`Icc 1 ((m + 1) / 2)`) omits the `i = 0` slice and fails at
`m = 0` (`1 ≠ 0`) and `m = 1` (`1 ≠ 0`). -/
theorem erratum_bilottaEven_size_summary :
    (bilottaEven 0).card = 1 ∧
      (∑ i ∈ Finset.Icc 1 (0 / 2), catalan i * catalan (0 - i)) = 0 ∧
      (bilottaEven 0).card ≠ ∑ i ∈ Finset.Icc 1 (0 / 2), catalan i * catalan (0 - i) ∧
    (bilottaEven 1).card = 1 ∧
      (∑ i ∈ Finset.Icc 1 ((1 + 1) / 2), catalan i * catalan (1 - i)) -
        catalan ((1 - 1) / 2) ^ 2 = 0 ∧
      (bilottaEven 1).card ≠
        (∑ i ∈ Finset.Icc 1 ((1 + 1) / 2), catalan i * catalan (1 - i)) -
          catalan ((1 - 1) / 2) ^ 2 := by
  have h0 : (bilottaEven 0).card = 1 := card_bilottaEven_zero
  have h1 : (bilottaEven 1).card = 1 := by
    rw [card_bilottaEven_odd (by decide), show Finset.Icc 0 ((1 + 1) / 2) = {0, 1} by decide,
      Finset.sum_pair (by decide)]
    norm_num [catalan_zero, catalan_one]
  have hbad1 :
      (∑ i ∈ Finset.Icc 1 ((1 + 1) / 2), catalan i * catalan (1 - i)) -
        catalan ((1 - 1) / 2) ^ 2 = 0 := by
    rw [show Finset.Icc 1 ((1 + 1) / 2) = {1} by decide, Finset.sum_singleton]
    norm_num [catalan_zero, catalan_one]
  refine ⟨h0, by decide, by rw [h0]; decide, h1, hbad1, by rw [h1, hbad1]; decide⟩

/-! ### 2. Section 2.2 Proposition 1 (`\label{proposition:size_levy}`, L135 & L143) -/

/-- Counterexamples to Section 2.2 Proposition 1 (`\label{proposition:size_levy}`, L135 & L143 of
`arXiv:2410.18458v1`) at `(n, k) = (8, 2)`:
- true size `|C(8, 2)| = 3`;
- printed L143 with `chooseInt ((r : ℤ) + i)` equals `1 ≠ 3`;
- printed L135 with `chooseInt ((r : ℤ) + i)` and `⌊(n / 2 - 2 * k) / r⌋` equals `4 ≠ 3`;
- even after shifting to `chooseInt ((r : ℤ) - 1 + i)`, L135's `⌊(n / 2 - 2 * k) / r⌋` gives
  `6 ≠ 3`. -/
theorem erratum_levyCode_prop1 :
    (levyCode 8 2).card = 3 ∧
      ((levyCode 8 2).card : ℤ) ≠
        (∑ r ∈ Finset.Icc (⌈((8 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ))⌉₊ - 1) (8 / 2 - 2),
          (∑ i ∈ Finset.Icc (-1 : ℤ) 1,
            (2 - |i|) * ((8 / 2 - 3).chooseInt ((r : ℤ) + i) : ℤ)) *
            boundedCompCount (8 / 2 - 2) r (2 - 1)) ∧
      ((levyCode 8 2).card : ℤ) ≠
        (∑ r ∈ Finset.Icc (⌈((8 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ))⌉₊ - 1) (8 / 2 - 2),
          ∑ i ∈ Finset.Icc (-1 : ℤ) 1,
            ∑ j ∈ Finset.range ((8 / 2 - 2 * 2) / r + 1),
              (-1 : ℤ) ^ j * (2 - |i|) * ((8 / 2 - 3).chooseInt ((r : ℤ) + i) : ℤ) *
                (r.choose j : ℤ) * ((8 / 2 - 2 - (2 - 1) * j - 1).choose (r - 1) : ℤ)) ∧
      ((levyCode 8 2).card : ℤ) ≠
        (∑ r ∈ Finset.Icc (⌈((8 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ))⌉₊ - 1) (8 / 2 - 2),
          ∑ i ∈ Finset.Icc (-1 : ℤ) 1,
            ∑ j ∈ Finset.range ((8 / 2 - 2 * 2) / r + 1),
              (-1 : ℤ) ^ j * (2 - |i|) * ((8 / 2 - 3).chooseInt ((r : ℤ) - 1 + i) : ℤ) *
                (r.choose j : ℤ) *
                ((8 / 2 - 2 - (2 - 1) * j - 1).choose (r - 1) : ℤ)) := by
  refine ⟨card_levyCode_eight_two, card_levyCode_eight_two_ne_unshifted.1,
    card_levyCode_eight_two_ne_unshifted.2, ?_⟩
  have hceil : ⌈((8 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ))⌉₊ = 2 := by
    rw [show ((8 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  rw [card_levyCode_eight_two, hceil]
  have hc0 : (1 : ℕ).chooseInt (-1) = 0 := Nat.chooseInt_of_neg 1 (by omega)
  have hc1 : (1 : ℕ).chooseInt 0 = 1 := Nat.chooseInt_zero_right 1
  have hc2 : (1 : ℕ).chooseInt 1 = 1 := Nat.chooseInt_self 1
  have hc3 : (1 : ℕ).chooseInt 2 = 0 := Nat.chooseInt_of_gt 1 (by omega)
  rw [show 2 - 1 = 1 by rfl, show 8 / 2 - 2 = 2 by rfl,
    show 8 / 2 - 2 * 2 = 0 by rfl, show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide,
    show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)),
    Finset.sum_singleton, Nat.zero_div]
  norm_num [hc0, hc1, hc2, hc3]

/-! ### 3. Section 3 Möbius balanced primitive words and upper bound (L176 & L206) -/

/-- Counterexample to Section 3 First Proposition (L176) and Proposition 5
(`\label{balanced:upper_bound}`, L206) of `arXiv:2410.18458v1` for binary polarity-balanced words of
length `4` (`posSet = {true}`, `ε = 0`):
- true primitive count `#(epsBalancedPrimitiveWords Bool {true} 4 0) = 4`;
- printed L176 formula with `μ(d)` evaluates to `-2 ≠ 4`;
- valid `0`-balanced non-overlapping code `{[false, false, true, true]}` has cardinality `1`,
  exceeding printed L206 upper bound `-2 / 4 = -1 / 2`. -/
theorem erratum_section3_balanced_primitive_and_upperBound :
    let posSet : Finset Bool := {true}
    let negSet : Finset Bool := {false}
    let printedSum : ℤ :=
      ∑ d ∈ (4 : ℕ).divisors, (ArithmeticFunction.moebius d : ℤ) *
        ((Finset.Icc 0 d).filter fun m ↦ epsMinPos d 0 ≤ m ∧ m ≤ epsMaxPos d 0).sum
          fun m ↦ (d.choose m : ℤ) * (posSet.card : ℤ) ^ m * (negSet.card : ℤ) ^ (d - m)
    let C : Finset (List Bool) := {[false, false, true, true]}
    #(epsBalancedPrimitiveWords Bool posSet 4 0) = 4 ∧
      printedSum = -2 ∧
      (#(epsBalancedPrimitiveWords Bool posSet 4 0) : ℤ) ≠ printedSum ∧
      IsNonOverlapping 4 C ∧
      (∀ w ∈ C, IsEpsBalanced posSet 0 w) ∧
      (printedSum : ℝ) / 4 < (C.card : ℝ) := by
  intro posSet negSet printedSum C
  have hdisj : Disjoint posSet negSet := by decide
  have hunion : posSet ∪ negSet = Finset.univ := by decide
  have hprim : #(epsBalancedPrimitiveWords Bool posSet 4 0) = 4 := by
    have h := card_epsBalancedPrimitiveWords_repaired (α := Bool) (posSet := posSet)
      (negSet := negSet) (n := 4) (by decide) hdisj hunion 0
    rw [show (4 : ℕ).divisors = {1, 2, 4} by decide,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4} : Finset ℕ)),
      Finset.sum_singleton] at h
    simp only [show (4 : ℕ) / 1 = 4 by rfl, show (4 : ℕ) / 2 = 2 by rfl,
      show (4 : ℕ) / 4 = 1 by rfl, moebius_four, moebius_two,
      ArithmeticFunction.moebius_apply_one, zero_mul, zero_add,
      epsMinPos_four_zero, epsMaxPos_four_zero] at h
    have hfilt2 : ((Finset.Icc 0 2).filter fun m ↦ 2 ≤ 2 * m ∧ 2 * m ≤ 2) = {1} := by decide
    have hfilt4 : ((Finset.Icc 0 4).filter fun m ↦ 2 ≤ 1 * m ∧ 1 * m ≤ 2) = {2} := by decide
    rw [hfilt2, hfilt4, Finset.sum_singleton, Finset.sum_singleton] at h
    norm_num [show posSet.card = 1 by decide, show negSet.card = 1 by decide] at h
    rw [show (Nat.choose 4 2 : ℤ) = 6 by decide] at h
    exact_mod_cast (show (#(epsBalancedPrimitiveWords Bool posSet 4 0) : ℤ) = 4 by omega)
  have hprinted : printedSum = -2 := by
    dsimp only [printedSum]
    rw [show (4 : ℕ).divisors = {1, 2, 4} by decide,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4} : Finset ℕ)),
      Finset.sum_singleton, ArithmeticFunction.moebius_apply_one, moebius_two, moebius_four,
      epsMinPos_one_zero, epsMaxPos_one_zero, epsMinPos_two_zero, epsMaxPos_two_zero,
      epsMinPos_four_zero, epsMaxPos_four_zero]
    have h1 : ((Finset.Icc 0 1).filter fun m ↦ 1 ≤ m ∧ m ≤ 0) = ∅ := by decide
    have h2 : ((Finset.Icc 0 2).filter fun m ↦ 1 ≤ m ∧ m ≤ 1) = {1} := by decide
    have h4 : ((Finset.Icc 0 4).filter fun m ↦ 2 ≤ m ∧ m ≤ 2) = {2} := by decide
    rw [h1, h2, h4, Finset.sum_empty, Finset.sum_singleton, Finset.sum_singleton]
    norm_num [show posSet.card = 1 by decide, show negSet.card = 1 by decide]
  have hC_no : IsNonOverlapping 4 C :=
    isNonOverlapping_singleton_of_finset rfl (by decide)
  have hC_bal : ∀ w ∈ C, IsEpsBalanced posSet 0 w := by
    intro w hw; simp only [C, Finset.mem_singleton] at hw; subst hw
    rw [isEpsBalanced_zero_iff_even (by decide), posCount_bool_singleton_true]; decide
  refine ⟨hprim, hprinted, by omega, hC_no, hC_bal, ?_⟩
  rw [hprinted]
  have hcard : C.card = 1 := by simp [C]
  rw [hcard]; norm_num

/-! ### 4. Section 3 Proposition 9 lower index (`\label{proposition:size}`, L326) -/

/-- Counterexample to Section 3 Proposition 9 (`\label{proposition:size}`, L326 of
`arXiv:2410.18458v1`): a `FimmelPartition Bool 4` with `(P.epsBalancedCode {true} 0.25).card = 1`,
whereas replacing the lower bound `⟨k + i - n⟩` by L326's printed `⟨i - k⟩` skips `(i, k, j) =
(3, 1, 1)` and evaluates to `0 ≠ 1`. -/
theorem erratum_prop9_epsBalancedCode_size :
    ∃ (P : FimmelPartition Bool 4),
      (P.epsBalancedCode ({true} : Finset Bool) 0.25).card = 1 ∧
      (∑ i ∈ Finset.Icc 1 (4 - 1),
        ∑ k ∈ Finset.Icc (epsMinPos 4 0.25) (epsMaxPos 4 0.25),
          ∑ j ∈ Finset.Icc (macaulayRamp (((i : ℕ) : ℤ) - (k : ℤ))) (min i k),
            (P.leftBal ({true} : Finset Bool) i j).card *
              (P.rightBal ({true} : Finset Bool) (4 - i) (k - j)).card) = 0 := by
  let P : FimmelPartition Bool 4 :=
    { left := fun i ↦ match i with
        | 1 => {[true]}
        | 2 => {[true, false]}
        | 3 => {[true, false, false]}
        | _ => ∅
      right := fun i ↦ match i with
        | 1 => {[false]}
        | _ => ∅
      left_one_nonempty := ⟨[true], by simp⟩
      right_one_nonempty := ⟨[false], by simp⟩
      disjoint_one := by decide
      union_one := by
        ext w
        simp only [Finset.mem_union, Finset.mem_singleton, List.mem_wordsOfLength]
        constructor
        · rintro (rfl | rfl) <;> rfl
        · intro hw; rcases w with _ | ⟨b, _ | _⟩
          · simp at hw
          · cases b <;> simp
          · simp at hw
      disjoint_step := fun {i} hi2 hi4 ↦ by
        rcases (show i = 2 ∨ i = 3 by omega) with rfl | rfl <;> decide
      union_step := fun {i} hi2 hi4 ↦ by
        ext w
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, mem_wordMul]
        rcases (show i = 2 ∨ i = 3 by omega) with rfl | rfl
        · constructor
          · rintro (h | h)
            · simp only [Finset.mem_singleton] at h; subst h
              exact ⟨1, ⟨le_rfl, le_rfl⟩, [true], by simp, [false], by simp, rfl⟩
            · simp at h
          · rintro ⟨j, ⟨hj1, hj2⟩, u, hu, v, hv, rfl⟩
            have hj : j = 1 := by omega
            subst hj; simp only [Finset.mem_singleton] at hu hv; subst hu hv
            exact Or.inl (Finset.mem_singleton_self _)
        · constructor
          · rintro (h | h)
            · simp only [Finset.mem_singleton] at h; subst h
              exact ⟨2, ⟨by omega, le_rfl⟩, [true, false], by simp, [false], by simp, rfl⟩
            · simp at h
          · rintro ⟨j, ⟨hj1, hj2⟩, u, hu, v, hv, rfl⟩
            rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
            · simp at hv
            · simp only [Finset.mem_singleton] at hu hv; subst hu hv
              exact Or.inl (Finset.mem_singleton_self _)
      outside_empty := fun {i} hi ↦ by
        rcases hi with rfl | hi4
        · simp
        · rcases i with _ | _ | _ | _ | k
          · simp
          · omega
          · omega
          · omega
          · simp }
  have hmin : epsMinPos 4 0.25 = 1 := by
    rw [epsMinPos_def, show (0.5 - (0.25 : ℝ)) * ((4 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
      Nat.ceil_natCast]
  have hmax : epsMaxPos 4 0.25 = 3 := by
    rw [epsMaxPos_def, show (0.5 + (0.25 : ℝ)) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Nat.floor_natCast]
  have hcode : P.code = {[true, false, false, false]} := by
    ext w
    simp only [FimmelPartition.code_def, FimmelPartition.levelUnion_def, Finset.mem_biUnion,
      Finset.mem_Icc, mem_wordMul, Finset.mem_singleton]
    constructor
    · rintro ⟨i, ⟨hi1, hi3⟩, u, hu, v, hv, rfl⟩
      rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
      · simp [P] at hv
      · simp [P] at hv
      · simp only [P, Finset.mem_singleton] at hu hv; subst hu hv; rfl
    · rintro rfl
      exact ⟨3, ⟨by omega, le_rfl⟩, [true, false, false], Finset.mem_singleton_self _, [false],
        Finset.mem_singleton_self _, rfl⟩
  have hbal : P.epsBalancedCode ({true} : Finset Bool) 0.25 = {[true, false, false, false]} := by
    ext w
    rw [P.epsBalancedCode_eq_filter, Finset.mem_filter, hcode, Finset.mem_singleton,
      isEpsBalanced_def]
    constructor
    · exact And.left
    · rintro rfl
      refine ⟨rfl, ?_⟩
      have hlen : ([true, false, false, false] : List Bool).length = 4 := rfl
      have hpos : posCount ({true} : Finset Bool) [true, false, false, false] = 1 := by
        rw [posCount_bool_singleton_true]; decide
      rw [hlen, hpos, hmin, hmax]; omega
  refine ⟨P, by rw [hbal, Finset.card_singleton], ?_⟩
  rw [hmin, hmax, show 4 - 1 = 3 by rfl]
  refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun k hk ↦
    Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hi hk hj
  have hR_empty : ∀ l ≠ 1, P.right l = ∅ := fun l hl ↦ by
    cases l with | zero => simp [P] | succ l' => cases l' with | zero => omega | succ _ => simp [P]
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
  · rw [show (4 : ℕ) - 1 = 3 by rfl, FimmelPartition.rightBal_def, hR_empty 3 (by decide),
      Finset.filter_empty, Finset.card_empty, mul_zero]
  · rw [show (4 : ℕ) - 2 = 2 by rfl, FimmelPartition.rightBal_def, hR_empty 2 (by decide),
      Finset.filter_empty, Finset.card_empty, mul_zero]
  · by_cases hj1 : j = 1
    · subst hj1
      by_cases hk1 : k = 1
      · subst hk1
        rw [macaulayRamp_def] at hj
        exfalso
        norm_num at hj
      · have hrb : P.rightBal ({true} : Finset Bool) (4 - 3) (k - 1) = ∅ := by
          ext w
          simp only [P.mem_rightBal_iff, Finset.notMem_empty, iff_false, not_and]
          intro hw hpos
          have hw_eq : w = [false] := Finset.mem_singleton.mp hw
          have hc0 : posCount ({true} : Finset Bool) [false] = 0 := by
            rw [posCount_bool_singleton_true]; decide
          rw [hw_eq, hc0] at hpos
          have hk_ge : 1 ≤ k := hk.1
          omega
        rw [hrb, Finset.card_empty, mul_zero]
    · have hlb : P.leftBal ({true} : Finset Bool) 3 j = ∅ := by
        ext w
        simp only [P.mem_leftBal_iff, Finset.notMem_empty, iff_false, not_and]
        intro hw hpos
        have hw_eq : w = [true, false, false] := Finset.mem_singleton.mp hw
        rw [hw_eq, posCount_bool_singleton_true] at hpos
        exact hj1 (hpos.symm.trans (by decide))
      rw [hlb, Finset.card_empty, zero_mul]

/-! ### 5. Section 4 Proposition 11 cyclic RLL formula (L406) -/

/-- Counterexample to Section 4 First Proposition (L406 of `arXiv:2410.18458v1`): at
`(q, l, n) = (2, 2, 4)`, `#(cyclicRLLWords (Fin 2) 2 4) = 6`, whereas L406's printed multinomial
sum over `(k₁, k₂)` with `k₁ + 2 * k₂ = 4` evaluates to `44 ≠ 6` (exceeding `2 ^ 4 = 16`). -/
theorem erratum_prop11_cyclicRLL_formula :
    let q : ℕ := 2
    let solutions := (Finset.Icc 0 4 ×ˢ Finset.Icc 0 4).filter fun p ↦ p.1 + 2 * p.2 = 4
    let printedFormula : ℤ :=
      solutions.sum fun p ↦
        (((p.1 + p.2).factorial / (p.1.factorial * p.2.factorial) : ℕ) : ℤ) *
          ((q : ℤ) - 1) * ((q : ℤ) ^ 3 - (q : ℤ) ^ 2 - (q : ℤ)) ^ (p.1 + p.2)
    (#(cyclicRLLWords (Fin 2) 2 4) : ℤ) = 6 ∧
      printedFormula = 44 ∧
      (#(cyclicRLLWords (Fin 2) 2 4) : ℤ) ≠ printedFormula ∧
      ((q : ℤ) ^ 4 < printedFormula) := by
  refine ⟨card_cyclicRLLWords_fin2_2_4, ?_, ?_, ?_⟩
  · decide
  · rw [card_cyclicRLLWords_fin2_2_4]; decide
  · decide

/-! ### 6. Section 4 Primitive RLL Lemma & Corollary (L431 & L437) -/

/-- Counterexamples to Section 4 Lemma (L431) and Corollary (L437) of `arXiv:2410.18458v1`:
1. At `(q, l, n) = (2, 2, 4)`, `#(primitiveCyclicRLLWords (Fin 2) 2 4) = 4`, whereas printed L431
   with `μ(d)` gives `-2 ≠ 4`, and printed L437 bound `-2 / 4 < 1 ≤ maxRLLNonOverlappingCard 2 2 4`.
2. At `(q, l, n) = (2, 1, 2)`, even replacing `μ(d)` by `μ(n / d)` without subtracting
   `if d ≤ l then q else 0` evaluates to `0 ≠ 2 = #(primitiveCyclicRLLWords (Fin 2) 1 2)`, while
   `1 ≤ maxRLLNonOverlappingCard 2 1 2`. -/
theorem erratum_section4_primitive_rll_lemma_and_corollary :
    let printed4 : ℤ := ∑ d ∈ (4 : ℕ).divisors,
      (ArithmeticFunction.moebius d : ℤ) * (#(cyclicRLLWords (Fin 2) 2 d) : ℤ)
    let unsub2 : ℤ := ∑ d ∈ (2 : ℕ).divisors,
      (ArithmeticFunction.moebius (2 / d) : ℤ) * (#(cyclicRLLWords (Fin 2) 1 d) : ℤ)
    #(primitiveCyclicRLLWords (Fin 2) 2 4) = 4 ∧
      printed4 = -2 ∧
      (#(primitiveCyclicRLLWords (Fin 2) 2 4) : ℤ) ≠ printed4 ∧
      (printed4 : ℝ) / 4 < (maxRLLNonOverlappingCard 2 2 4 : ℝ) ∧
    #(primitiveCyclicRLLWords (Fin 2) 1 2) = 2 ∧
      unsub2 = 0 ∧
      (#(primitiveCyclicRLLWords (Fin 2) 1 2) : ℤ) ≠ unsub2 ∧
      (unsub2 : ℝ) / 2 < (maxRLLNonOverlappingCard 2 1 2 : ℝ) := by
  have hprim4 : #(primitiveCyclicRLLWords (Fin 2) 2 4) = 4 := by
    have h := card_primitiveCyclicRLLWords_of_two_le (Fin 2) (l := 2) (n := 4) (by decide)
    rw [show (4 : ℕ).divisors = {1, 2, 4} by decide,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4} : Finset ℕ)),
      Finset.sum_singleton] at h
    norm_num [show (4 : ℕ) / 1 = 4 by rfl, show (4 : ℕ) / 2 = 2 by rfl,
      show (4 : ℕ) / 4 = 1 by rfl, moebius_four, moebius_two,
      ArithmeticFunction.moebius_apply_one, card_cyclicRLLWords_fin2_2_1,
      card_cyclicRLLWords_fin2_2_2, card_cyclicRLLWords_fin2_2_4, Fintype.card_fin] at h
    exact_mod_cast h
  have hprinted4 :
      (∑ d ∈ (4 : ℕ).divisors,
        (ArithmeticFunction.moebius d : ℤ) * (#(cyclicRLLWords (Fin 2) 2 d) : ℤ)) = -2 := by
    rw [show (4 : ℕ).divisors = {1, 2, 4} by decide,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4} : Finset ℕ)),
      Finset.sum_singleton]
    norm_num [ArithmeticFunction.moebius_apply_one, moebius_two, moebius_four,
      card_cyclicRLLWords_fin2_2_1, card_cyclicRLLWords_fin2_2_2, card_cyclicRLLWords_fin2_2_4]
  have hS4_ge : 1 ≤ maxRLLNonOverlappingCard 2 2 4 := by
    let C : Finset (List (Fin 2)) := {[(0 : Fin 2), 0, 1, 1]}
    have hC_no : IsNonOverlapping 4 C :=
      isNonOverlapping_singleton_of_finset rfl (by decide)
    have hC_rll : ∀ w ∈ C, ∀ a : Fin 2, List.HasMaxRun a 2 w := by
      intro w hw a; simp only [C, Finset.mem_singleton] at hw; subst hw
      rw [List.hasMaxRun_def]; fin_cases a <;> decide
    simpa [C, Fintype.card_fin] using card_le_maxRLLNonOverlappingCard (l := 2) hC_no hC_rll
  have hcyc21_1 : (#(cyclicRLLWords (Fin 2) 1 1) : ℤ) = 2 := by
    rw [card_cyclicRLLWords_repaired (Fin 2) (by decide)]
    simp [Fintype.card_fin]
  have hcyc21_2 : (#(cyclicRLLWords (Fin 2) 1 2) : ℤ) = 2 := by
    rw [card_cyclicRLLWords_l_eq_one (Fin 2) (by decide)]
    norm_num [Fintype.card_fin]
  have hprim2 : #(primitiveCyclicRLLWords (Fin 2) 1 2) = 2 := by
    have h := card_primitiveCyclicRLLWords_of_two_le (Fin 2) (l := 1) (n := 2) (by decide)
    rw [show (2 : ℕ).divisors = {1, 2} by decide,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton] at h
    norm_num [show (2 : ℕ) / 1 = 2 by rfl, show (2 : ℕ) / 2 = 1 by rfl,
      moebius_two, ArithmeticFunction.moebius_apply_one, hcyc21_1, hcyc21_2,
      Fintype.card_fin] at h
    exact_mod_cast h
  have hunsub2 :
      (∑ d ∈ (2 : ℕ).divisors,
        (ArithmeticFunction.moebius (2 / d) : ℤ) * (#(cyclicRLLWords (Fin 2) 1 d) : ℤ)) = 0 := by
    rw [show (2 : ℕ).divisors = {1, 2} by decide,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
    norm_num [show (2 : ℕ) / 1 = 2 by rfl, show (2 : ℕ) / 2 = 1 by rfl,
      moebius_two, ArithmeticFunction.moebius_apply_one, hcyc21_1, hcyc21_2]
  have hS2_ge : 1 ≤ maxRLLNonOverlappingCard 2 1 2 := by
    let C : Finset (List (Fin 2)) := {[(0 : Fin 2), 1]}
    have hC_no : IsNonOverlapping 2 C :=
      isNonOverlapping_singleton_of_finset rfl (by decide)
    have hC_rll : ∀ w ∈ C, ∀ a : Fin 2, List.HasMaxRun a 1 w := by
      intro w hw a; simp only [C, Finset.mem_singleton] at hw; subst hw
      rw [List.hasMaxRun_def]; fin_cases a <;> decide
    simpa [C, Fintype.card_fin] using card_le_maxRLLNonOverlappingCard (l := 1) hC_no hC_rll
  refine ⟨hprim4, hprinted4, by omega, ?_, hprim2, hunsub2, by omega, ?_⟩
  · have h1 : (1 : ℝ) ≤ (maxRLLNonOverlappingCard 2 2 4 : ℝ) := by exact_mod_cast hS4_ge
    rw [hprinted4]; linarith
  · have h1 : (1 : ℝ) ≤ (maxRLLNonOverlappingCard 2 1 2 : ℝ) := by exact_mod_cast hS2_ge
    rw [hunsub2]; linarith

/-! ### 7. Section 4 Proposition 12 RLL lower bound (L452) -/

/-- Counterexample to Section 4 Second Proposition (L452 of `arXiv:2410.18458v1`): at
`(q, l, n) = (3, 1, 4)` (`q > 2`, `n ≥ 3`, `1 ≤ l < n - 1`, `m = 2`, `r = 0`),
`maxRLLNonOverlappingCard 3 1 4 ≤ 3`, whereas the printed formula
`(q - 1) ^ (l * m + 1 + r) * (q - 2) ^ m` evaluates to `8 > 3`. -/
theorem erratum_prop12_rll_lowerBound :
    let q : ℕ := 3
    let l : ℕ := 1
    let n : ℕ := 4
    let m : ℕ := (n - 2) / l
    let r : ℕ := (n - 2) % l
    maxRLLNonOverlappingCard q l n ≤ 3 ∧
      (q - 1) ^ (l * m + 1 + r) * (q - 2) ^ m = 8 ∧
      maxRLLNonOverlappingCard q l n < (q - 1) ^ (l * m + 1 + r) * (q - 2) ^ m := by
  have hcyc2 : (#(cyclicRLLWords (Fin 3) 1 2) : ℤ) = 6 := by
    rw [card_cyclicRLLWords_l_eq_one (Fin 3) (by decide)]
    norm_num [Fintype.card_fin]
  have hcyc4 : (#(cyclicRLLWords (Fin 3) 1 4) : ℤ) = 18 := by
    rw [card_cyclicRLLWords_l_eq_one (Fin 3) (by decide)]
    norm_num [Fintype.card_fin]
  have hup := maxRLLNonOverlappingCard_le_rll_upperBound_repaired (q := 3) (l := 1) (n := 4)
    (by decide)
  rw [show (4 : ℕ).divisors = {1, 2, 4} by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.sum_singleton] at hup
  norm_num [show (4 : ℕ) / 1 = 4 by rfl, show (4 : ℕ) / 2 = 2 by rfl,
    show (4 : ℕ) / 4 = 1 by rfl, moebius_four, moebius_two,
    ArithmeticFunction.moebius_apply_one, hcyc2, hcyc4] at hup
  have hle : maxRLLNonOverlappingCard 3 1 4 ≤ 3 := by omega
  have hval : (3 - 1) ^ (1 * ((4 - 2) / 1) + 1 + (4 - 2) % 1) * (3 - 2) ^ ((4 - 2) / 1) = 8 := by
    decide
  refine ⟨hle, hval, ?_⟩
  rw [hval]; omega

/-! ### 8. Section 5 Proposition 15 Donaghey enumeration (`\label{prop:d2n2}`, L578) -/

/-- Counterexamples to Section 5 Proposition 15 (`\label{prop:d2n2}`, L578 of
`arXiv:2410.18458v1`): the printed sum evaluates to `|(dyckRLLWords (n - 1) 2).card|`, differing
from `|(dyckRLLWords n 2).card|` for all `n ≥ 2` (`n = 2`: `1 ≠ 2`, `n = 3`: `2 ≠ 4`,
`n = 4`: `4 ≠ 8`). -/
theorem erratum_prop15_dyckRLL_two :
    (∑ k ∈ Finset.range 2, (2 - k).choose (k + 1) * (2 - k).choose k / (2 - k)) ≠
        (dyckRLLWords 2 2).card ∧
      (∑ k ∈ Finset.range 3, (3 - k).choose (k + 1) * (3 - k).choose k / (3 - k)) ≠
        (dyckRLLWords 3 2).card ∧
      (∑ k ∈ Finset.range 4, (4 - k).choose (k + 1) * (4 - k).choose k / (4 - k)) ≠
        (dyckRLLWords 4 2).card := by
  refine ⟨?_, card_dyckRLLWords_two_ne_paper_three, ?_⟩
  · rw [card_dyckRLLWords_two_examples.2.2.1]; decide
  · rw [card_dyckRLLWords_two_examples.2.2.2.2]; decide

/-! ### 9. Section 5 Proposition 16 (L592) and expanded sandwich (L600) -/

/-- Counterexamples to Section 5 Proposition 16 (L592) and the expanded sandwich description
(L600) of `arXiv:2410.18458v1`:
1. Omitting the Macaulay shift `⟨r + i⟩` on `c(n / 2 - 2, ·, l - 1)` disagrees with
   `|C(n, k, l)|` at `(6, 2, 2)` (`2 ≠ 4`) and `(6, 3, 3)` (`1 ≠ 0`).
2. Requiring `c` in `0^k 1 c 1` to start with at most `l - 1` zeros (rather than ones) admits
   `c = [true, true, true, false, false]` at `(n, k, l) = (10, 3, 3)` and
   `c = [true, true, true, true, false, false, true, false, false]` at `(14, 3, 4)` (`l > k`),
   whose framed codewords `0^3 1 c 1` violate `List.HasMaxRun true l`. -/
theorem erratum_prop16_and_expanded_levyRLL :
    ((levyRLLCode 6 2 2).card : ℤ) ≠
      (∑ r ∈ Finset.Icc (⌈((6 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ))⌉₊ - 1) (6 / 2 - 2),
        ∑ i ∈ Finset.Icc (-1 : ℤ) 1,
          (2 - |i|) * boundedCompCount (6 / 2 - 2) r (2 - 1) *
            boundedCompCount (6 / 2 - 2) r (2 - 1)) ∧
    ((levyRLLCode 6 3 3).card : ℤ) ≠
      (∑ r ∈ Finset.Icc (⌈((6 : ℕ) : ℝ) / (2 * ((3 : ℕ) : ℝ))⌉₊ - 1) (6 / 2 - 3),
        ∑ i ∈ Finset.Icc (-1 : ℤ) 1,
          (2 - |i|) * boundedCompCount (6 / 2 - 3) r (3 - 1) *
            boundedCompCount (6 / 2 - 2) r (3 - 1)) ∧
    (let c : List Bool := [true, true, true, false, false]
     let w := List.replicate 3 false ++ [true] ++ c ++ [true]
     c.length = 10 - 3 - 2 ∧ c.count true = 10 / 2 - 2 ∧ List.HasMaxRun false (3 - 1) c ∧
       List.leadingRun false c ≤ 3 - 1 ∧ List.leadingRun true c.reverse ≤ 3 - 1 ∧
       List.HasMaxRun true 3 c ∧ ¬ List.HasMaxRun true 3 w ∧
       w ∉ expandedLevyRLLCode 10 3 3) ∧
    (let c : List Bool := [true, true, true, true, false, false, true, false, false]
     let w := List.replicate 3 false ++ [true] ++ c ++ [true]
     c.length = 14 - 3 - 2 ∧ c.count true = 14 / 2 - 2 ∧ List.HasMaxRun false (3 - 1) c ∧
       List.leadingRun false c ≤ 4 - 1 ∧ List.leadingRun true c.reverse ≤ 4 - 1 ∧
       List.HasMaxRun true 4 c ∧ ¬ List.HasMaxRun true 4 w ∧
       w ∉ expandedLevyRLLCode 14 3 4) := by
  refine ⟨card_levyRLLCode_errata_witness.1, card_levyRLLCode_errata_witness.2, ?_, ?_⟩
  · dsimp only
    refine ⟨rfl, rfl, by rw [List.hasMaxRun_def]; decide, by decide, by decide,
      by rw [List.hasMaxRun_def]; decide, ?_, ?_⟩
    · rw [List.hasMaxRun_def]; decide
    · rw [mem_expandedLevyRLLCode_iff]
      rintro ⟨_, c', _, _, _, _, hlead, _, heq⟩
      have hc' : c' = [true, true, true, false, false] := by
        have h1 := List.append_cancel_right heq
        simpa [List.append_assoc] using List.append_cancel_left h1
      subst hc'
      revert hlead; decide
  · dsimp only
    refine ⟨rfl, rfl, by rw [List.hasMaxRun_def]; decide, by decide, by decide,
      by rw [List.hasMaxRun_def]; decide, ?_, ?_⟩
    · rw [List.hasMaxRun_def]; decide
    · rw [mem_expandedLevyRLLCode_iff]
      rintro ⟨_, c', _, _, _, _, hlead, _, heq⟩
      have hc' : c' = [true, true, true, true, false, false, true, false, false] := by
        have h1 := List.append_cancel_right heq
        simpa [List.append_assoc] using List.append_cancel_left h1
      subst hc'
      revert hlead; decide

end Papers.arxiv_2410_18458
