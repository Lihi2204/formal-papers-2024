module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Huang, Sibo Wang, "DIPS: Optimal
   Dynamic Index for Poisson $\boldsymbol{\pi}$ps Sampling", arXiv:2412.19415,
   https://arxiv.org/abs/2412.19415. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19415.Defs
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Table Lookup Data Structure for Small Bounded-Weight PPS Instances

This module formalizes Section 3.3 (Lemma 4 `wss_lookup`, Algorithm 2 `alg:lookup`, Examples 1
and 2, and the double-logarithmic table-size bound for Theorem 1) of Jinchao Huang and Sibo Wang,
*DIPS: Optimal Dynamic Index for Poisson $\pi$ps Sampling* (`arXiv:2412.19415`):

- **Example 1** (`main.tex:466-468`): `example_naive_ceil_fails` showing naive ceiling rounding
  decreases inclusion probabilities.
- **Radix-$r$ encoding & bit-operation update** (`main.tex:477-480, 505, 540`): `encodeRadix`,
  `decodeRadix`, `updateDigitRadix`, and proof of the exact constant-time digit-update formula.
- **Concrete precomputed lookup array $A_\lambda$** (`main.tex:483-492, 525-529`): `tableArray`,
  generalized to allow digit `0` for inactive slots so the same shared table supports dynamic
  bucket activation/deactivation in Theorem 1 as well as Lemma 4 directly.
- **Example 2** (`main.tex:489-491`): `example_table_lookup_concrete` verifying $\lambda = 52$,
  $|A_{52}| = 25$, and exact counts $2, 8, 3, 12$.
- **Lemma 4** (`wss_lookup`, `main.tex:460-462`): `lemma_table_lookup` proving $m^{O(m^2)}$ table
  space, exact PPS distribution, $O(1)$ expected query time ($\le 7$), and $O(1)$ `change_w`
  (plus `insert`/`delete`) time.
- **Asymptotic space bound** (`main.tex:561`): `tableSpace_double_log_linear` proving
  $m^{C m^2} = O(n)$ for $m = \lceil \log_b \lceil \log_b n \rceil \rceil$.

## Main definitions

* `Papers.arxiv_2412_19415.encodeRadix`, `Papers.arxiv_2412_19415.decodeRadix`,
  `Papers.arxiv_2412_19415.updateDigitRadix`: radix-$r$ state encoding and $O(1)$ update.
* `Papers.arxiv_2412_19415.tableArray`: concrete precomputed array $A_\lambda$ of subsets.
* `Papers.arxiv_2412_19415.sharedTableSpace`: total space across all $r^m$ states.
* `Papers.arxiv_2412_19415.TableLookupState`: concrete dynamic state for Lemma 4 and Level-2
  chunks.

## Main results

* `Papers.arxiv_2412_19415.example_naive_ceil_fails`: Example 1 (`main.tex:466-468`).
* `Papers.arxiv_2412_19415.example_table_lookup_concrete`: Example 2 (`main.tex:489-491`).
* `Papers.arxiv_2412_19415.updateDigitRadix_eq_encodeRadix`: exactness of the $O(1)$ digit
  update formula (`main.tex:505, 540`).
* `Papers.arxiv_2412_19415.lemma_table_lookup`: Lemma 4 (`wss_lookup`).
* `Papers.arxiv_2412_19415.tableSpace_double_log_linear`: $m^{C m^2} = O(n)$ for
  $m = \lceil \log_b \lceil \log_b n \rceil \rceil$ (`main.tex:561`).
-/

public section

namespace Papers.arxiv_2412_19415

open scoped ENNReal NNReal

/-! ### Section 1: Example 1 (`main.tex:466-468`) -/

/-- **Example 1 (`main.tex:466-468`)**: For weights $w = (2.9, 7, 3.1, 4.7)$ and ceiling-rounded
weights $\lceil w \rceil = (3, 7, 4, 5)$, directly sampling with the rounded weights lowers
element 1's probability: $3 / (3 + 7 + 4 + 5) < 2.9 / (2.9 + 7 + 3.1 + 4.7)$. -/
theorem example_naive_ceil_fails :
    (3 : ℝ) / (3 + 7 + 4 + 5) < (29 / 10 : ℝ) / (29 / 10 + 7 + 31 / 10 + 47 / 10) := by
  norm_num

/-! ### Section 2: Base-$r$ Numeral Encoding and Constant-Time Digit Update -/

/-- Base-$r$ numeral encoding $\lambda = (\bar{w}(m)\,\bar{w}(m-1)\,\dots\,\bar{w}(1))_r$
(`main.tex:479`). -/
def encodeRadix (r : ℕ) {m : ℕ} (d : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, d i * r ^ i.val

/-- Decode digit vector from a base-$r$ integer $\lambda$. -/
def decodeRadix (r m : ℕ) (lam : ℕ) : Fin m → ℕ :=
  fun i => (lam / r ^ i.val) % r

/-- Constant-time generalized bit-operation digit update (`main.tex:505, 540`):
$\lfloor \lambda / r^{v+1} \rfloor r^{v+1} + \text{newDigit} \cdot r^v + (\lambda \bmod r^v)$
(0-indexed position `v`). -/
def updateDigitRadix (r lam v newDigit : ℕ) : ℕ :=
  (lam / r ^ (v + 1)) * r ^ (v + 1) + newDigit * r ^ v + lam % r ^ v

private theorem sum_pow_lt_of_digits_lt {r m : ℕ} {d : Fin m → ℕ} (hr : 0 < r)
    (hd : ∀ i, d i < r) (k : ℕ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), d i * r ^ i.val) < r ^ k := by
  induction k with
  | zero =>
    have hempty : Finset.univ.filter (fun i : Fin m => i.val < 0) = ∅ := by
      ext i; simp
    rw [hempty, Finset.sum_empty, pow_zero]
    exact zero_lt_one
  | succ k ih =>
    by_cases hkm : k < m
    · let idx : Fin m := ⟨k, hkm⟩
      have hsplit : Finset.univ.filter (fun i : Fin m => i.val < k + 1) =
          Insert.insert idx (Finset.univ.filter (fun i : Fin m => i.val < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, idx]
        omega
      have hnot : idx ∉ Finset.univ.filter (fun i : Fin m => i.val < k) := by
        simp [idx]
      rw [hsplit, Finset.sum_insert hnot]
      have hdk : d idx + 1 ≤ r := hd idx
      calc d idx * r ^ k + ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), d i * r ^ i.val
          < d idx * r ^ k + r ^ k := Nat.add_lt_add_left ih _
        _ = (d idx + 1) * r ^ k := by ring
        _ ≤ r * r ^ k := Nat.mul_le_mul_right _ hdk
        _ = r ^ (k + 1) := by rw [pow_succ']
    · have hfilt : Finset.univ.filter (fun i : Fin m => i.val < k + 1) =
          Finset.univ.filter (fun i : Fin m => i.val < k) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := i.isLt
        omega
      rw [hfilt]
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), d i * r ^ i.val
          < r ^ k := ih
        _ ≤ r ^ k * r := Nat.le_mul_of_pos_right _ hr
        _ = r ^ (k + 1) := by rw [pow_succ]

/-- Every valid digit vector encodes to an integer strictly smaller than $r^m$. -/
theorem encodeRadix_lt {r m : ℕ} {d : Fin m → ℕ} (hr : 0 < r) (hd : ∀ i, d i < r) :
    encodeRadix r d < r ^ m := by
  have hall : Finset.univ.filter (fun i : Fin m => i.val < m) = Finset.univ := by
    ext i; simp
  rw [encodeRadix, ← hall]
  exact sum_pow_lt_of_digits_lt hr hd m

private theorem encodeRadix_split {r m : ℕ} (d : Fin m → ℕ) (k : ℕ) :
    encodeRadix r d =
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => k ≤ i.val), d i * r ^ (i.val - k)) * r ^ k +
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), d i * r ^ i.val) := by
  rw [encodeRadix, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => k ≤ i.val)]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hki : k ≤ i.val := (Finset.mem_filter.mp hi).2
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hki]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp

private theorem encodeRadix_mod_pow {r m : ℕ} {d : Fin m → ℕ} (hr : 0 < r) (hd : ∀ i, d i < r)
    (k : ℕ) :
    encodeRadix r d % r ^ k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), d i * r ^ i.val := by
  rw [encodeRadix_split d k, add_comm, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (sum_pow_lt_of_digits_lt hr hd k)]

private theorem encodeRadix_div_pow {r m : ℕ} {d : Fin m → ℕ} (hr : 0 < r) (hd : ∀ i, d i < r)
    (k : ℕ) :
    encodeRadix r d / r ^ k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => k ≤ i.val), d i * r ^ (i.val - k) := by
  have hpow : 0 < r ^ k := pow_pos hr k
  rw [encodeRadix_split d k, add_comm, Nat.add_mul_div_right _ _ hpow,
    Nat.div_eq_of_lt (sum_pow_lt_of_digits_lt hr hd k), zero_add]

/-- Decoding `encodeRadix r d` recovers every digit of `d` whenever all digits are `< r`. -/
theorem decodeRadix_encodeRadix {r m : ℕ} {d : Fin m → ℕ} (hr : 0 < r) (hd : ∀ i, d i < r) :
    decodeRadix r m (encodeRadix r d) = d := by
  funext v
  rw [decodeRadix, encodeRadix_div_pow hr hd v.val]
  have hsplit : Finset.univ.filter (fun i : Fin m => v.val ≤ i.val) =
      Insert.insert v (Finset.univ.filter (fun i : Fin m => v.val + 1 ≤ i.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : v ∉ Finset.univ.filter (fun i : Fin m => v.val + 1 ≤ i.val) := by simp
  rw [hsplit, Finset.sum_insert hnot, Nat.sub_self, pow_zero, mul_one]
  have hmul : ∑ i ∈ Finset.univ.filter (fun i : Fin m => v.val + 1 ≤ i.val),
      d i * r ^ (i.val - v.val) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => v.val + 1 ≤ i.val),
        d i * r ^ (i.val - (v.val + 1))) * r := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hge : v.val + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
    rw [mul_assoc, ← pow_succ]
    congr 2
    omega
  rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hd v)]

/-- **Exactness of the generalized bit-operation update (`main.tex:505, 540`)**:
updating the $v$-th digit of $\lambda = \mathrm{encodeRadix}\, r\, d$ via `updateDigitRadix`
equals $\mathrm{encodeRadix}\, r\, (\mathrm{Function.update}\, d\, v\, \mathrm{newDigit})$. -/
theorem updateDigitRadix_eq_encodeRadix {r m : ℕ} {d : Fin m → ℕ} (hr : 0 < r)
    (hd : ∀ i, d i < r) (v : Fin m) {newDigit : ℕ} (hnew : newDigit < r) :
    updateDigitRadix r (encodeRadix r d) v.val newDigit =
      encodeRadix r (Function.update d v newDigit) := by
  have hd' : ∀ i, Function.update d v newDigit i < r := by
    intro i
    by_cases hi : i = v
    · subst hi; simpa using hnew
    · rw [Function.update_of_ne hi]; exact hd i
  rw [updateDigitRadix, encodeRadix_div_pow hr hd (v.val + 1), encodeRadix_mod_pow hr hd v.val]
  rw [encodeRadix_split (Function.update d v newDigit) v.val]
  have hhigh : Finset.univ.filter (fun i : Fin m => v.val ≤ i.val) =
      Insert.insert v (Finset.univ.filter (fun i : Fin m => v.val + 1 ≤ i.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : v ∉ Finset.univ.filter (fun i : Fin m => v.val + 1 ≤ i.val) := by simp
  rw [hhigh, Finset.sum_insert hnot, Function.update_self, Nat.sub_self, pow_zero, mul_one,
    add_mul]
  have hsum_hi :
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => v.val + 1 ≤ i.val),
        Function.update d v newDigit i * r ^ (i.val - v.val)) * r ^ v.val =
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => v.val + 1 ≤ i.val),
        d i * r ^ (i.val - (v.val + 1))) * r ^ (v.val + 1) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hge : v.val + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
    have hne : i ≠ v := fun h => by rw [h] at hge; omega
    rw [Function.update_of_ne hne, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
    congr 2
    omega
  have hsum_lo :
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < v.val),
        Function.update d v newDigit i * r ^ i.val) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < v.val), d i * r ^ i.val := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt : i.val < v.val := (Finset.mem_filter.mp hi).2
    have hne : i ≠ v := fun h => by rw [h] at hlt; omega
    rw [Function.update_of_ne hne]
  rw [hsum_hi, hsum_lo]
  ring

/-! ### Section 3: Precomputed Lookup Table Array $A_\lambda$ (`main.tex:483-492, 525-529`) -/

/-- Active (nonzero-digit) slots of a digit vector `d : Fin m → ℕ`. -/
def activeSlots {m : ℕ} (d : Fin m → ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => 0 < d i

/-- Number of active slots in a digit vector. -/
def activeCount {m : ℕ} (d : Fin m → ℕ) : ℕ :=
  (activeSlots d).card

/-- Sum $\overline{W} = \sum_{i} \bar{w}(i)$ of integer digits. -/
def digitSum {m : ℕ} (d : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, d i

/-- Denominator $\overline{W} - k$ used in the lookup table probabilities (`main.tex:469, 484`),
where $k$ is the number of active slots ($k = m$ when all slots are active). -/
def tableDenom {m : ℕ} (d : Fin m → ℕ) : ℕ :=
  digitSum d - activeCount d

/-- Validity predicate for lookup-table digit vectors: every active slot has digit $\ge 2$
(since $w^o(v) > 1 \implies \lceil w^o(v) \rceil \ge 2$), while inactive slots have digit `0`. -/
def DigitValid {m : ℕ} (d : Fin m → ℕ) : Prop :=
  ∀ i : Fin m, d i = 0 ∨ 2 ≤ d i

private theorem digitSum_eq_sum_active {m : ℕ} (d : Fin m → ℕ) :
    digitSum d = ∑ i ∈ activeSlots d, d i := by
  rw [digitSum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => 0 < d i)]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ 0 < d i), d i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle := (Finset.mem_filter.mp hi).2
    omega
  rw [h0, add_zero]
  rfl

/-- Lower bound $\overline{W} \ge 2 k$ for valid digit vectors. -/
theorem two_mul_activeCount_le_digitSum {m : ℕ} {d : Fin m → ℕ} (hd : DigitValid d) :
    2 * activeCount d ≤ digitSum d := by
  rw [digitSum_eq_sum_active, activeCount]
  calc 2 * (activeSlots d).card = ∑ _i ∈ activeSlots d, 2 := by simp [mul_comm]
    _ ≤ ∑ i ∈ activeSlots d, d i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hpos : 0 < d i := (Finset.mem_filter.mp hi).2
        rcases hd i with h0 | h2
        · omega
        · exact h2

/-- When at least $2$ slots are active and every active digit is $\ge 2$, every active digit is
bounded above by $\overline{W} - k$ (`main.tex:469`). -/
theorem digit_le_tableDenom {m : ℕ} {d : Fin m → ℕ} (hd : DigitValid d)
    (hk : 2 ≤ activeCount d) (v : Fin m) :
    d v ≤ tableDenom d := by
  by_cases hv : v ∈ activeSlots d
  · have hsum : digitSum d = d v + ∑ u ∈ (activeSlots d).erase v, d u := by
      rw [digitSum_eq_sum_active, Finset.add_sum_erase _ _ hv]
    have herase : 2 * (activeCount d - 1) ≤ ∑ u ∈ (activeSlots d).erase v, d u := by
      have hcard : ((activeSlots d).erase v).card = activeCount d - 1 := by
        rw [activeCount, Finset.card_erase_of_mem hv]
      calc 2 * (activeCount d - 1) = ∑ _u ∈ (activeSlots d).erase v, 2 := by
            simp [hcard, mul_comm]
        _ ≤ ∑ u ∈ (activeSlots d).erase v, d u := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hpos : 0 < d u := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2
            rcases hd u with h0 | h2
            · omega
            · exact h2
    rw [tableDenom]
    omega
  · have hdv0 : d v = 0 := by
      simp only [activeSlots, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
      omega
    rw [hdv0]
    exact Nat.zero_le _

/-- Expected table subset size bound (`main.tex:498`):
$\frac{\overline{W}}{\overline{W} - k} \le 2$ whenever $k \ge 2$ and every active digit is $\ge 2$.
-/
theorem digitSum_div_tableDenom_le_two {m : ℕ} {d : Fin m → ℕ} (hd : DigitValid d)
    (hk : 2 ≤ activeCount d) :
    (digitSum d : ℝ) / (tableDenom d : ℝ) ≤ 2 := by
  have h2k : 2 * activeCount d ≤ digitSum d := two_mul_activeCount_le_digitSum hd
  have hden_pos : 0 < tableDenom d := by rw [tableDenom]; omega
  rw [div_le_iff₀ (Nat.cast_pos.mpr hden_pos)]
  have hnat : digitSum d ≤ 2 * tableDenom d := by rw [tableDenom]; omega
  exact_mod_cast hnat

private theorem list_sum_map_toList {β : Type*} (s : Finset β) (f : β → ℕ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- Integer multiplicity of subset $T$ in array $A_\lambda$ (`main.tex:484, 527`):
$\prod_{v \in T} \bar{w}(v)
\prod_{u \in \mathrm{active} \setminus T} (\overline{W} - k - \bar{w}(u))$. -/
def subsetWeight {m : ℕ} (d : Fin m → ℕ) (T : Finset (Fin m)) : ℕ :=
  if T ⊆ activeSlots d then
    (∏ v ∈ T, d v) * (∏ u ∈ activeSlots d \ T, (tableDenom d - d u))
  else 0

/-- The multiplicities of all active subsets sum to $(\overline{W} - k)^k$ (`main.tex:488`). -/
theorem sum_subsetWeight_eq {m : ℕ} {d : Fin m → ℕ} (hd : DigitValid d) (hk : 2 ≤ activeCount d) :
    (∑ T ∈ (activeSlots d).powerset, subsetWeight d T) = tableDenom d ^ activeCount d := by
  have hprod : ∏ v ∈ activeSlots d, (d v + (tableDenom d - d v)) =
      tableDenom d ^ activeCount d := by
    have hconst : ∀ v ∈ activeSlots d, d v + (tableDenom d - d v) = tableDenom d :=
      fun v _ => Nat.add_sub_of_le (digit_le_tableDenom hd hk v)
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, activeCount]
  rw [← hprod, Finset.prod_add]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTsub : T ⊆ activeSlots d := Finset.mem_powerset.mp hT
  simp [subsetWeight, hTsub]

/-- Concrete precomputed lookup array $A_\lambda$ (`main.tex:488, 525-529`), storing each active
subset `T` with exact multiplicity `subsetWeight d T`. -/
noncomputable def tableArray {m : ℕ} (d : Fin m → ℕ) : List (Finset (Fin m)) :=
  (activeSlots d).powerset.toList.flatMap fun T => List.replicate (subsetWeight d T) T

/-- Exact length of the precomputed lookup array $A_\lambda$: $|A_\lambda| = (\overline{W} - k)^k$.
-/
theorem tableArray_length {m : ℕ} {d : Fin m → ℕ} (hd : DigitValid d) (hk : 2 ≤ activeCount d) :
    (tableArray d).length = tableDenom d ^ activeCount d := by
  rw [tableArray, List.length_flatMap]
  simp only [List.length_replicate]
  rw [list_sum_map_toList, sum_subsetWeight_eq hd hk]

/-- Exact multiplicity of subset `T` inside `tableArray d`. -/
theorem tableArray_count {m : ℕ} (d : Fin m → ℕ) (T : Finset (Fin m)) :
    (tableArray d).count T = subsetWeight d T := by
  rw [tableArray, List.count_flatMap]
  have hterm : (fun S : Finset (Fin m) => List.count T (List.replicate (subsetWeight d S) S)) =
      fun S => if S = T then subsetWeight d S else 0 := by
    funext S
    rw [List.count_replicate]
    by_cases hST : S = T
    · subst hST; simp
    · have h1 : (S == T) = false := beq_false_of_ne hST
      simp [h1, hST]
  rw [list_sum_map_toList]
  have hsum_eq : (∑ S ∈ (activeSlots d).powerset,
      (List.count T ∘ fun S => List.replicate (subsetWeight d S) S) S) =
      ∑ S ∈ (activeSlots d).powerset, if S = T then subsetWeight d S else 0 :=
    Finset.sum_congr rfl fun S _ => congrFun hterm S
  rw [hsum_eq]
  by_cases hT : T ∈ (activeSlots d).powerset
  · rw [Finset.sum_eq_single T]
    · simp
    · intro S _ hST; simp [hST]
    · intro hnot; exact absurd hT hnot
  · have hnotSub : ¬ T ⊆ activeSlots d := fun h => hT (Finset.mem_powerset.mpr h)
    rw [subsetWeight, ite_eq_right hnotSub]
    refine Finset.sum_eq_zero fun S hS => ?_
    have hne : S ≠ T := fun h => hT (h ▸ hS)
    simp [hne]

/-- Sampling a uniform entry from `tableArray d` produces the exact overestimated subset sampling
distribution $\bar{p}(T) = \prod_{v \in T} \frac{\bar{w}(v)}{\overline{W} - k}
\prod_{u \notin T} \left(1 - \frac{\bar{w}(u)}{\overline{W} - k}\right)$ (`main.tex:484, 548`). -/
theorem tableArray_uniform_eq_ssPMF {m : ℕ} {d : Fin m → ℕ} (hd : DigitValid d)
    (hk : 2 ≤ activeCount d) [NeZero (tableArray d).length] :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin (tableArray d).length)).map
      fun i => (tableArray d)[i.val]'i.isLt) =
      ssPMF (activeSlots d) (fun v => (d v : ℝ) / (tableDenom d : ℝ))
        (fun v _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (fun v _ => by
          have h2k := two_mul_activeCount_le_digitSum hd
          have hden_pos : 0 < tableDenom d := by rw [tableDenom]; omega
          rw [div_le_one (Nat.cast_pos.mpr hden_pos)]
          exact_mod_cast digit_le_tableDenom hd hk v) := by
  have h2k := two_mul_activeCount_le_digitSum hd
  have hden_pos : 0 < tableDenom d := by rw [tableDenom]; omega
  have hdenR : (0 : ℝ) < tableDenom d := Nat.cast_pos.mpr hden_pos
  ext T
  rw [PMF.map_apply, tsum_fintype]
  have hcount : (∑ i : Fin (tableArray d).length,
      if T = (tableArray d)[i.val]'i.isLt then
        Cslib.Probability.PMF.uniformOfFintype (Fin (tableArray d).length) i
      else 0) =
      ((tableArray d).count T : ℝ≥0∞) / ((tableArray d).length : ℝ≥0∞) := by
    have hcard : (Finset.univ.filter fun i : Fin (tableArray d).length =>
        T = (tableArray d)[i.val]'i.isLt).card = (tableArray d).count T := by
      rw [List.count_eq_countP, List.countP_eq_length_filter]
      have hbij : (Finset.univ.filter fun i : Fin (tableArray d).length =>
          T = (tableArray d)[i.val]'i.isLt).card =
          ((List.finRange (tableArray d).length).filter fun i =>
            ((tableArray d)[i.val]'i.isLt == T)).length := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
          List.mem_filter, List.mem_finRange, beq_iff_eq]
        exact eq_comm
      rw [hbij]
      have hmap : (tableArray d).filter (· == T) =
          ((List.finRange (tableArray d).length).filter fun i =>
            ((tableArray d)[i.val]'i.isLt == T)).map fun i => (tableArray d)[i.val]'i.isLt := by
        have hofFn : tableArray d =
            (List.finRange (tableArray d).length).map fun i => (tableArray d)[i.val]'i.isLt := by
          rw [← List.ofFn_eq_map, List.ofFn_getElem]
        conv_lhs => rw [hofFn]
        rw [List.filter_map]
        rfl
      rw [hmap, List.length_map]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard, div_eq_mul_inv]
  trans (((tableArray d).count T : ℝ≥0∞) / ((tableArray d).length : ℝ≥0∞))
  · refine (Finset.sum_congr rfl fun i _ => ?_).trans hcount
    by_cases h : T = (tableArray d)[i.val]'i.isLt <;> simp [h]
  rw [tableArray_count, tableArray_length hd hk]
  by_cases hT : T ⊆ activeSlots d
  · rw [ssPMF_apply_of_subset _ _ hT, subsetWeight, ite_eq_left hT]
    have hcast_num : (((∏ v ∈ T, d v) * ∏ u ∈ activeSlots d \ T, (tableDenom d - d u) : ℕ) : ℝ≥0∞) =
        ENNReal.ofReal ((∏ v ∈ T, (d v : ℝ)) *
          ∏ u ∈ activeSlots d \ T, ((tableDenom d : ℝ) - (d u : ℝ))) := by
      rw [← ENNReal.ofReal_natCast]
      congr 1
      push_cast
      congr 1
      refine Finset.prod_congr rfl fun u hu => ?_
      exact Nat.cast_sub (digit_le_tableDenom hd hk u)
    have hcast_den : ((tableDenom d ^ activeCount d : ℕ) : ℝ≥0∞) =
        ENNReal.ofReal ((tableDenom d : ℝ) ^ activeCount d) := by
      rw [← ENNReal.ofReal_natCast]; push_cast; rfl
    rw [hcast_num, hcast_den, ← ENNReal.ofReal_div_of_pos (pow_pos hdenR _)]
    have hcard_split : T.card + (activeSlots d \ T).card = activeCount d := by
      rw [activeCount, add_comm, Finset.card_sdiff_add_card_eq_card hT]
    have hprod_rhs :
        (∏ v ∈ T, ENNReal.ofReal ((d v : ℝ) / (tableDenom d : ℝ))) *
          (∏ u ∈ activeSlots d \ T, ENNReal.ofReal (1 - (d u : ℝ) / (tableDenom d : ℝ))) =
        ENNReal.ofReal ((∏ v ∈ T, ((d v : ℝ) / (tableDenom d : ℝ))) *
          (∏ u ∈ activeSlots d \ T, (1 - (d u : ℝ) / (tableDenom d : ℝ)))) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun v _ => div_nonneg (Nat.cast_nonneg _) hdenR.le),
        ← ENNReal.ofReal_prod_of_nonneg (fun u _ => sub_nonneg.mpr
          ((div_le_one hdenR).mpr (by exact_mod_cast digit_le_tableDenom hd hk u))),
        ← ENNReal.ofReal_mul (Finset.prod_nonneg fun v _ =>
          div_nonneg (Nat.cast_nonneg _) hdenR.le)]
    rw [hprod_rhs]
    congr 1
    have h1sub : ∀ u ∈ activeSlots d \ T,
        1 - (d u : ℝ) / (tableDenom d : ℝ) =
          ((tableDenom d : ℝ) - (d u : ℝ)) / (tableDenom d : ℝ) :=
      fun u _ => by field_simp [hdenR.ne']
    rw [Finset.prod_congr rfl h1sub, Finset.prod_div_distrib, Finset.prod_div_distrib,
      Finset.prod_const, Finset.prod_const, div_mul_div_comm, ← pow_add, hcard_split]
  · rw [ssPMF_apply_of_not_subset _ _ hT, subsetWeight, ite_eq_right hT]
    simp

/-! ### Section 4: Example 2 (`main.tex:489-491`) -/

/-- **Example 2 (`main.tex:489-491`)**: For $\mathcal{S}^o = \{1, 2\}$ (`Fin 2`), $b = 2$, $d = 2$,
$\bar{w}(0) = 4$, $\bar{w}(1) = 3$, radix $r = 16$: $\lambda = 52$, $|A_{52}| = 25$, and the
precomputed table array contains $\emptyset$ twice, $\{0\}$ $8$ times, $\{1\}$ $3$ times, and
$\{0, 1\}$ $12$ times. -/
theorem example_table_lookup_concrete :
    let d : Fin 2 → ℕ := ![4, 3]
    encodeRadix 16 d = 52 ∧
    (tableArray d).length = 25 ∧
    (tableArray d).count ∅ = 2 ∧
    (tableArray d).count {0} = 8 ∧
    (tableArray d).count {1} = 3 ∧
    (tableArray d).count ({0, 1} : Finset (Fin 2)) = 12 := by
  let d : Fin 2 → ℕ := ![4, 3]
  have hd : DigitValid d := by
    intro i; fin_cases i <;> right <;> decide
  have hact : activeSlots d = Finset.univ := by
    ext i; fin_cases i <;> simp [activeSlots, d]
  have hk : activeCount d = 2 := by
    rw [activeCount, hact, Finset.card_fin]
  have hsum : digitSum d = 7 := by
    simp [digitSum, Fin.sum_univ_two, d]
  have hden : tableDenom d = 5 := by
    rw [tableDenom, hsum, hk]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [encodeRadix, Fin.sum_univ_two]
  · rw [tableArray_length hd (by omega), hden, hk]
    norm_num
  · rw [tableArray_count, subsetWeight, hact, hden]
    simp [Fin.prod_univ_two]
  · rw [tableArray_count, subsetWeight, hact, hden]
    have hsdiff : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
    simp [hsdiff]
  · rw [tableArray_count, subsetWeight, hact, hden]
    have hsdiff : (Finset.univ : Finset (Fin 2)) \ {1} = {0} := by decide
    simp [hsdiff]
  · rw [tableArray_count, subsetWeight, hact, hden]
    have hall : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
    simp [hall, Fin.prod_univ_two]

/-! ### Section 5: Global Shared Table Space Bound (`main.tex:492, 561`) -/

/-- Radix $r = b^{dm} + 1$ allowing digits in $\{0, 1, \dots, b^{dm}\}$ (with `0` encoding an
inactive slot and $2 \le \bar{w} \le b^{dm}$ encoding active weights in $(1, b^{dm}]$). -/
def tableRadix (b d m : ℕ) : ℕ :=
  b ^ (d * m) + 1

/-- Total memory usage (in words) of the shared precomputed lookup table over all $r^m$ encoded
states $\lambda$, charging $m$ words per subset entry in $A_\lambda$ plus $1$ header word per
state (`main.tex:492`). -/
noncomputable def sharedTableSpace (b d m : ℕ) : ℕ :=
  let r := tableRadix b d m
  ∑ lam ∈ Finset.range (r ^ m), ((tableArray (decodeRadix r m lam)).length * m + 1)

private theorem tableArray_length_le_of_digits_lt {r m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, d i < r) :
    (tableArray d).length ≤ (m * r) ^ m := by
  rw [tableArray, List.length_flatMap]
  simp only [List.length_replicate]
  rw [list_sum_map_toList]
  have hsum_le : digitSum d ≤ m * r := by
    rw [digitSum]
    calc ∑ i : Fin m, d i ≤ ∑ _i : Fin m, r := Finset.sum_le_sum fun i _ => (hd i).le
      _ = m * r := by simp
  have hden_le : tableDenom d ≤ m * r := (Nat.sub_le _ _).trans hsum_le
  have hbound : ∑ T ∈ (activeSlots d).powerset, subsetWeight d T ≤
      ∏ v ∈ activeSlots d, (d v + (tableDenom d - d v)) := by
    rw [Finset.prod_add]
    refine Finset.sum_le_sum fun T hT => ?_
    simp [subsetWeight, Finset.mem_powerset.mp hT]
  have hterm_le : ∀ v ∈ activeSlots d, d v + (tableDenom d - d v) ≤ m * r := by
    intro v _
    by_cases hle : d v ≤ tableDenom d
    · rw [Nat.add_sub_of_le hle]; exact hden_le
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_le hle), add_zero]
      have hdv_le : d v ≤ digitSum d :=
        Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      exact hdv_le.trans hsum_le
  have hprod_le : ∏ v ∈ activeSlots d, (d v + (tableDenom d - d v)) ≤ (m * r) ^ activeCount d := by
    calc ∏ v ∈ activeSlots d, (d v + (tableDenom d - d v))
        ≤ ∏ _v ∈ activeSlots d, (m * r) := by
          gcongr with v hv
          exact hterm_le v hv
      _ = (m * r) ^ activeCount d := by rw [Finset.prod_const, activeCount]
  have hcnt_le : activeCount d ≤ m := by
    rw [activeCount]
    exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
  cases m with
  | zero =>
    have h0 : activeCount d = 0 := Nat.eq_zero_of_le_zero hcnt_le
    exact (hbound.trans hprod_le).trans (by simp [h0])
  | succ m' =>
    by_cases hr0 : r = 0
    · subst hr0
      exact absurd (hd ⟨0, Nat.zero_lt_succ m'⟩) (Nat.not_lt_zero _)
    · have hmr1 : 1 ≤ (m' + 1) * r := Nat.mul_pos (Nat.succ_pos m') (Nat.pos_of_ne_zero hr0)
      exact (hbound.trans hprod_le).trans (Nat.pow_le_pow_right hmr1 hcnt_le)

/-- Explicit upper bound on `sharedTableSpace`: for $b \ge 2$, $m \ge 2$,
$\mathrm{sharedTableSpace}(b, d, m) \le m^{C m^2}$ with explicit constant
$C = 4 + 2 (d + 1) \lceil \log_2 b \rceil$ (`main.tex:461, 492`). -/
theorem sharedTableSpace_le_pow_sq {b d m : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m) :
    sharedTableSpace b d m ≤ m ^ ((4 + 2 * (d + 1) * Nat.clog 2 b) * m ^ 2) := by
  set r := tableRadix b d m
  have hr_pos : 0 < r := Nat.succ_pos _
  have hsum : sharedTableSpace b d m ≤ r ^ m * ((m * r) ^ m * m + 1) := by
    rw [sharedTableSpace]
    calc ∑ lam ∈ Finset.range (r ^ m), ((tableArray (decodeRadix r m lam)).length * m + 1)
        ≤ ∑ _lam ∈ Finset.range (r ^ m), ((m * r) ^ m * m + 1) := by
          refine Finset.sum_le_sum fun lam _ => ?_
          have hdig : ∀ i : Fin m, decodeRadix r m lam i < r :=
            fun i => Nat.mod_lt _ hr_pos
          have hlen := tableArray_length_le_of_digits_lt hdig
          exact Nat.add_le_add_right (Nat.mul_le_mul_right m hlen) 1
      _ = r ^ m * ((m * r) ^ m * m + 1) := by simp
  have hr_le : r ≤ b ^ ((d + 1) * m) := by
    have h1 : 1 ≤ b ^ (d * m) := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 * b ^ (d * m) ≤ b ^ m * b ^ (d * m) := by
      refine Nat.mul_le_mul_right _ ?_
      calc 2 ≤ b := hb
        _ = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    calc r = b ^ (d * m) + 1 := rfl
      _ ≤ b ^ (d * m) + b ^ (d * m) := Nat.add_le_add_left h1 _
      _ = 2 * b ^ (d * m) := by ring
      _ ≤ b ^ m * b ^ (d * m) := h2
      _ = b ^ ((d + 1) * m) := by rw [← pow_add]; congr 1; ring
  have hb_le : b ≤ m ^ Nat.clog 2 b := by
    have h2b : b ≤ 2 ^ Nat.clog 2 b := Nat.le_pow_clog (by decide : 1 < 2) b
    exact h2b.trans (Nat.pow_le_pow_left hm _)
  have hr_le_m : r ≤ m ^ ((d + 1) * Nat.clog 2 b * m) := by
    calc r ≤ b ^ ((d + 1) * m) := hr_le
      _ ≤ (m ^ Nat.clog 2 b) ^ ((d + 1) * m) := Nat.pow_le_pow_left hb_le _
      _ = m ^ ((d + 1) * Nat.clog 2 b * m) := by rw [← pow_mul]; congr 1; ring
  set L := (d + 1) * Nat.clog 2 b
  have hrm : r ^ m ≤ m ^ (L * m ^ 2) := by
    calc r ^ m ≤ (m ^ (L * m)) ^ m := Nat.pow_le_pow_left hr_le_m m
      _ = m ^ (L * m ^ 2) := by rw [← pow_mul]; congr 1; ring
  have hterm1 : (m * r) ^ m * m + 1 ≤ m ^ ((L + 4) * m ^ 2) := by
    have hmr : m * r ≤ m ^ (1 + L * m) := by
      calc m * r ≤ m ^ 1 * m ^ (L * m) := by rw [pow_one]; exact Nat.mul_le_mul_left m hr_le_m
        _ = m ^ (1 + L * m) := (pow_add m 1 (L * m)).symm
    have hmrm : (m * r) ^ m ≤ m ^ (m + L * m ^ 2) := by
      calc (m * r) ^ m ≤ (m ^ (1 + L * m)) ^ m := Nat.pow_le_pow_left hmr m
        _ = m ^ (m + L * m ^ 2) := by rw [← pow_mul]; congr 1; ring
    have hpos : 1 ≤ m ^ (m + L * m ^ 2 + 1) := Nat.one_le_pow _ _ (by omega)
    calc (m * r) ^ m * m + 1
        ≤ m ^ (m + L * m ^ 2) * m + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right m hmrm) 1
      _ = m ^ (m + L * m ^ 2 + 1) + 1 := by rw [← pow_succ]
      _ ≤ m ^ (m + L * m ^ 2 + 1) + m ^ (m + L * m ^ 2 + 1) := Nat.add_le_add_left hpos _
      _ = 2 * m ^ (m + L * m ^ 2 + 1) := by ring
      _ ≤ m * m ^ (m + L * m ^ 2 + 1) := Nat.mul_le_mul_right _ hm
      _ = m ^ (m + L * m ^ 2 + 2) := by rw [← pow_succ']
      _ ≤ m ^ ((L + 4) * m ^ 2) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          have hm2 : m ≤ m ^ 2 := by nlinarith
          have h4 : 2 ≤ 3 * m ^ 2 := by nlinarith
          nlinarith
  calc sharedTableSpace b d m
      ≤ r ^ m * ((m * r) ^ m * m + 1) := hsum
    _ ≤ m ^ (L * m ^ 2) * m ^ ((L + 4) * m ^ 2) := Nat.mul_le_mul hrm hterm1
    _ = m ^ ((4 + 2 * (d + 1) * Nat.clog 2 b) * m ^ 2) := by
        rw [← pow_add]
        congr 1
        simp only [L]
        ring

/-! ### Section 6: Dynamic Table Lookup State and Lemma 4 (`wss_lookup`, `main.tex:460-557`) -/

/-- Concrete dynamic state for a single table-lookup PPS instance on `Fin m` (`main.tex:476-556`).
When multiple Level-2 chunks share the global precomputed table for `(b, d, m)`, each chunk stores
only its active slot set, weights, digits, base-$r$ code $\lambda$, and scalar totals, taking
$O(k)$ space where $k$ is its number of active elements. -/
structure TableLookupState (b d m : ℕ) where
  /-- Currently active slots (those with weight in $(1, b^{dm}]$). -/
  active : Finset (Fin m)
  /-- Real weight function $w^o$. -/
  weights : Fin m → ℝ
  /-- Integer digits $\bar{w}(i) = \lceil w^o(i) \rceil$ for active slots, and `0` otherwise. -/
  digits : Fin m → ℕ
  /-- Base-$r$ encoding $\lambda$ of `digits`. -/
  code : ℕ
  /-- Total real weight $W = \sum_{i \in \mathrm{active}} w^o(i)$. -/
  totalWeight : ℝ
  /-- Sum of digits $\overline{W} = \sum_{i \in \mathrm{active}} \bar{w}(i)$. -/
  digitSumVal : ℕ
  /-- Number of active slots $k = |\mathrm{active}|$. -/
  activeCountVal : ℕ
  /-- Scaling parameter $c \in (0, 1]$. -/
  paramC : ℝ

namespace TableLookupState

variable {b d m : ℕ}

/-- Representation invariant of `TableLookupState`. -/
structure Valid (s : TableLookupState b d m) : Prop where
  /-- Scaling constant $c > 0$. -/
  paramC_pos : 0 < s.paramC
  /-- Scaling constant $c \le 1$. -/
  paramC_le_one : s.paramC ≤ 1
  /-- Every active element has weight strictly greater than $1$. -/
  weight_gt_one : ∀ i ∈ s.active, 1 < s.weights i
  /-- Every active element has weight at most $b^{dm}$. -/
  weight_le_bound : ∀ i ∈ s.active, s.weights i ≤ (b ^ (d * m) : ℝ)
  /-- Digits match $\lceil w^o(i) \rceil$ on active slots and `0` on inactive slots. -/
  digits_eq : ∀ i, s.digits i = if i ∈ s.active then ⌈s.weights i⌉₊ else 0
  /-- Cached `code` equals `encodeRadix (tableRadix b d m) s.digits`. -/
  code_eq : s.code = encodeRadix (tableRadix b d m) s.digits
  /-- Cached `totalWeight` equals $\sum_{i \in \mathrm{active}} w^o(i)$. -/
  totalWeight_eq : s.totalWeight = ∑ i ∈ s.active, s.weights i
  /-- Cached `digitSumVal` equals `digitSum s.digits`. -/
  digitSum_eq : s.digitSumVal = digitSum s.digits
  /-- Cached `activeCountVal` equals `s.active.card`. -/
  activeCount_eq : s.activeCountVal = s.active.card

/-- Per-instance metadata space (excluding the shared precomputed table): $O(k)$ where $k$ is the
number of active slots. -/
def localSpace (s : TableLookupState b d m) : ℕ :=
  3 * s.activeCountVal + 6

/-- Per-instance metadata space of a valid `TableLookupState` equals `3 * |active| + 6`. -/
theorem Valid.localSpace_eq {s : TableLookupState b d m} (hs : s.Valid) :
    s.localSpace = 3 * s.active.card + 6 := by
  unfold localSpace; rw [hs.activeCount_eq]

/-- Induced `PPSInstance` on `Fin m` represented by `s`. -/
def toPPSInstance (s : TableLookupState b d m) (hs : s.Valid) : PPSInstance (Fin m) where
  elems := s.active
  weight := s.weights
  paramC := s.paramC
  paramC_pos := hs.paramC_pos
  paramC_le_one := hs.paramC_le_one
  weight_nonneg := fun i hi => by linarith [hs.weight_gt_one i hi]

theorem toPPSInstance_elems {s : TableLookupState b d m} (hs : s.Valid) :
    (s.toPPSInstance hs).elems = s.active := by
  rfl

theorem toPPSInstance_weight {s : TableLookupState b d m} (hs : s.Valid) :
    (s.toPPSInstance hs).weight = s.weights := by
  rfl

theorem toPPSInstance_paramC {s : TableLookupState b d m} (hs : s.Valid) :
    (s.toPPSInstance hs).paramC = s.paramC := by
  rfl

theorem valid_digits_lt {s : TableLookupState b d m} (hs : s.Valid) (i : Fin m) :
    s.digits i < tableRadix b d m := by
  rw [hs.digits_eq i, tableRadix]
  by_cases hi : i ∈ s.active
  · rw [ite_eq_left hi]
    have hle : ⌈s.weights i⌉₊ ≤ b ^ (d * m) :=
      Nat.ceil_le.mpr (by exact_mod_cast hs.weight_le_bound i hi)
    omega
  · rw [ite_eq_right hi]
    exact Nat.succ_pos _

theorem valid_digitValid {s : TableLookupState b d m} (hs : s.Valid) : DigitValid s.digits := by
  intro i
  rw [hs.digits_eq i]
  by_cases hi : i ∈ s.active
  · right
    rw [ite_eq_left hi]
    have h1 : 1 < ⌈s.weights i⌉₊ := Nat.lt_ceil.mpr (by simpa using hs.weight_gt_one i hi)
    omega
  · left
    exact ite_eq_right hi

theorem valid_activeSlots {s : TableLookupState b d m} (hs : s.Valid) :
    activeSlots s.digits = s.active := by
  ext i
  simp only [activeSlots, Finset.mem_filter, Finset.mem_univ, true_and, hs.digits_eq i]
  by_cases hi : i ∈ s.active
  · rw [ite_eq_left hi]
    have hpos : 0 < s.weights i := by linarith [hs.weight_gt_one i hi]
    exact ⟨fun _ => hi, fun _ => Nat.ceil_pos.mpr hpos⟩
  · rw [ite_eq_right hi]
    simp [hi]

theorem valid_tableDenom_lt_totalWeight {s : TableLookupState b d m} (hs : s.Valid)
    (hk : 2 ≤ s.activeCountVal) :
    (tableDenom s.digits : ℝ) < s.totalWeight := by
  have hact := valid_activeSlots hs
  have hdv := valid_digitValid hs
  have hcnt : activeCount s.digits = s.active.card := by rw [activeCount, hact]
  have h2k : 2 * activeCount s.digits ≤ digitSum s.digits := two_mul_activeCount_le_digitSum hdv
  have hden_cast : (tableDenom s.digits : ℝ) =
      ∑ i ∈ s.active, ((s.digits i : ℝ) - 1) := by
    rw [tableDenom, Nat.cast_sub (by omega : activeCount s.digits ≤ digitSum s.digits),
      digitSum_eq_sum_active, hact, hcnt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, Nat.cast_sum]
  rw [hden_cast, hs.totalWeight_eq]
  have hne : s.active.Nonempty := Finset.card_pos.mp (by rw [← hs.activeCount_eq]; omega)
  refine Finset.sum_lt_sum_of_nonempty hne fun i hi => ?_
  rw [hs.digits_eq i, ite_eq_left hi]
  have hlt : (⌈s.weights i⌉₊ : ℝ) < s.weights i + 1 :=
    Nat.ceil_lt_add_one (by linarith [hs.weight_gt_one i hi])
  linarith

/-- Empty `TableLookupState` for a chunk with scaling constant `c`. -/
def empty (c : ℝ) : TableLookupState b d m where
  active := ∅
  weights := fun _ => 0
  digits := fun _ => 0
  code := 0
  totalWeight := 0
  digitSumVal := 0
  activeCountVal := 0
  paramC := c

/-- The empty `TableLookupState` has empty active set. -/
theorem empty_active (c : ℝ) : (empty (b := b) (d := d) (m := m) c).active = ∅ := by
  rfl

/-- The empty `TableLookupState` stores scaling constant `c`. -/
theorem empty_paramC (c : ℝ) : (empty (b := b) (d := d) (m := m) c).paramC = c := by
  rfl

theorem valid_empty {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (empty (b := b) (d := d) (m := m) c).Valid where
  paramC_pos := hc0
  paramC_le_one := hc1
  weight_gt_one := fun _ h => absurd h (Finset.notMem_empty _)
  weight_le_bound := fun _ h => absurd h (Finset.notMem_empty _)
  digits_eq := fun _ => by simp [empty]
  code_eq := by simp [empty, encodeRadix]
  totalWeight_eq := by simp [empty]
  digitSum_eq := by simp [empty, digitSum]
  activeCount_eq := by simp [empty]

/-- Initialize a `TableLookupState` from `(S, w, c)` in `4 * |S| + 2` steps (excluding shared
precomputed table construction). -/
noncomputable def init (S : Finset (Fin m)) (w : Fin m → ℝ) (c : ℝ) :
    TableLookupState b d m × ℕ :=
  let digs : Fin m → ℕ := fun i => if i ∈ S then ⌈w i⌉₊ else 0
  ({ active := S
     weights := w
     digits := digs
     code := encodeRadix (tableRadix b d m) digs
     totalWeight := ∑ i ∈ S, w i
     digitSumVal := digitSum digs
     activeCountVal := S.card
     paramC := c }, 4 * S.card + 2)

theorem valid_init {S : Finset (Fin m)} {w : Fin m → ℝ} {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hlo : ∀ i ∈ S, 1 < w i) (hhi : ∀ i ∈ S, w i ≤ (b ^ (d * m) : ℝ)) :
    let res := init (b := b) (d := d) (m := m) S w c
    res.1.Valid ∧ res.1.active = S ∧ res.1.weights = w ∧ res.1.paramC = c ∧
      res.1.localSpace = 3 * S.card + 6 ∧ res.2 = 4 * S.card + 2 := by
  dsimp only [init]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨hc0, hc1, hlo, hhi, fun _ => rfl, rfl, rfl, rfl, rfl⟩

/-- `change_w(v, wNew)` in `10` steps using the generalized bit-operation update
(`main.tex:505, 532-542`). -/
noncomputable def changeWeight (s : TableLookupState b d m) (v : Fin m) (wNew : ℝ) :
    TableLookupState b d m × ℕ :=
  let newDig := ⌈wNew⌉₊
  let oldDig := s.digits v
  let r := tableRadix b d m
  ({ active := s.active
     weights := Function.update s.weights v wNew
     digits := Function.update s.digits v newDig
     code := updateDigitRadix r s.code v.val newDig
     totalWeight := s.totalWeight - s.weights v + wNew
     digitSumVal := s.digitSumVal - oldDig + newDig
     activeCountVal := s.activeCountVal
     paramC := s.paramC }, 10)

theorem valid_changeWeight {s : TableLookupState b d m} (hs : s.Valid) {v : Fin m}
    (hv : v ∈ s.active) {wNew : ℝ} (hlo : 1 < wNew) (hhi : wNew ≤ (b ^ (d * m) : ℝ)) :
    let res := s.changeWeight v wNew
    res.1.Valid ∧ res.1.active = s.active ∧ res.1.weights = Function.update s.weights v wNew ∧
      res.1.paramC = s.paramC ∧ res.1.localSpace = s.localSpace ∧ res.2 = 10 := by
  dsimp only [changeWeight]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  have hnew_lt : ⌈wNew⌉₊ < tableRadix b d m := by
    rw [tableRadix]; have := Nat.ceil_le.mpr (by exact_mod_cast hhi); omega
  refine ⟨hs.paramC_pos, hs.paramC_le_one, ?_, ?_, ?_, ?_, ?_, ?_, hs.activeCount_eq⟩
  · intro i hi
    dsimp only at hi ⊢
    by_cases hiv : i = v
    · subst hiv; simpa using hlo
    · rw [Function.update_of_ne hiv]; exact hs.weight_gt_one i hi
  · intro i hi
    dsimp only at hi ⊢
    by_cases hiv : i = v
    · subst hiv; simpa using hhi
    · rw [Function.update_of_ne hiv]; exact hs.weight_le_bound i hi
  · intro i
    dsimp only
    by_cases hiv : i = v
    · subst hiv; simp [hv]
    · rw [Function.update_of_ne hiv, Function.update_of_ne hiv, hs.digits_eq i]
  · dsimp only
    rw [hs.code_eq]
    exact updateDigitRadix_eq_encodeRadix (Nat.succ_pos _) (valid_digits_lt hs) v hnew_lt
  · dsimp only
    rw [hs.totalWeight_eq, ← Finset.add_sum_erase _ _ hv,
      ← Finset.add_sum_erase _ (Function.update s.weights v wNew) hv, Function.update_self]
    have hsum : ∑ i ∈ s.active.erase v, Function.update s.weights v wNew i =
        ∑ i ∈ s.active.erase v, s.weights i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    rw [hsum]
    ring
  · dsimp only
    rw [hs.digitSum_eq, digitSum, digitSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
      ← Finset.add_sum_erase _ (Function.update s.digits v ⌈wNew⌉₊) (Finset.mem_univ v),
      Function.update_self]
    have hsum : ∑ i ∈ Finset.univ.erase v, Function.update s.digits v ⌈wNew⌉₊ i =
        ∑ i ∈ Finset.univ.erase v, s.digits i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    rw [hsum]
    omega

/-- Activate an empty slot `v ∉ s.active` with weight `wNew ∈ (1, b^{dm}]` in `10` steps. -/
noncomputable def insert (s : TableLookupState b d m) (v : Fin m) (wNew : ℝ) :
    TableLookupState b d m × ℕ :=
  let newDig := ⌈wNew⌉₊
  let r := tableRadix b d m
  ({ active := Insert.insert v s.active
     weights := Function.update s.weights v wNew
     digits := Function.update s.digits v newDig
     code := updateDigitRadix r s.code v.val newDig
     totalWeight := s.totalWeight + wNew
     digitSumVal := s.digitSumVal + newDig
     activeCountVal := s.activeCountVal + 1
     paramC := s.paramC }, 10)

theorem valid_insert {s : TableLookupState b d m} (hs : s.Valid) {v : Fin m}
    (hv : v ∉ s.active) {wNew : ℝ} (hlo : 1 < wNew) (hhi : wNew ≤ (b ^ (d * m) : ℝ)) :
    let res := s.insert v wNew
    res.1.Valid ∧ res.1.active = Insert.insert v s.active ∧
      res.1.weights = Function.update s.weights v wNew ∧
      res.1.paramC = s.paramC ∧ res.1.localSpace = 3 * (s.active.card + 1) + 6 ∧ res.2 = 10 := by
  dsimp only [insert]
  refine ⟨?_, rfl, rfl, rfl, by simp [localSpace, hs.activeCount_eq], rfl⟩
  have hnew_lt : ⌈wNew⌉₊ < tableRadix b d m := by
    rw [tableRadix]; have := Nat.ceil_le.mpr (by exact_mod_cast hhi); omega
  have hdv0 : s.digits v = 0 := by rw [hs.digits_eq v, ite_eq_right hv]
  refine ⟨hs.paramC_pos, hs.paramC_le_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    dsimp only at hi ⊢
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · simpa using hlo
    · rw [Function.update_of_ne (fun h : i = v => hv (h ▸ hi'))]; exact hs.weight_gt_one i hi'
  · intro i hi
    dsimp only at hi ⊢
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · simpa using hhi
    · rw [Function.update_of_ne (fun h : i = v => hv (h ▸ hi'))]; exact hs.weight_le_bound i hi'
  · intro i
    dsimp only
    by_cases hiv : i = v
    · subst hiv; simp
    · rw [Function.update_of_ne hiv, Function.update_of_ne hiv, hs.digits_eq i]
      simp [hiv]
  · dsimp only
    rw [hs.code_eq]
    exact updateDigitRadix_eq_encodeRadix (Nat.succ_pos _) (valid_digits_lt hs) v hnew_lt
  · dsimp only
    rw [Finset.sum_insert hv, Function.update_self, hs.totalWeight_eq]
    have hsum : ∑ i ∈ s.active, Function.update s.weights v wNew i =
        ∑ i ∈ s.active, s.weights i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (fun h : i = v => hv (h ▸ hi)) _ _
    rw [hsum]
    ring
  · dsimp only
    rw [hs.digitSum_eq, digitSum, digitSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
      ← Finset.add_sum_erase _ (Function.update s.digits v ⌈wNew⌉₊) (Finset.mem_univ v),
      Function.update_self, hdv0, zero_add]
    have hsum : ∑ i ∈ Finset.univ.erase v, Function.update s.digits v ⌈wNew⌉₊ i =
        ∑ i ∈ Finset.univ.erase v, s.digits i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    rw [hsum]
    omega
  · dsimp only
    rw [Finset.card_insert_of_notMem hv, hs.activeCount_eq]

/-- Deactivate an active slot `v ∈ s.active` (setting its digit to `0`) in `10` steps. -/
def delete (s : TableLookupState b d m) (v : Fin m) : TableLookupState b d m × ℕ :=
  let oldDig := s.digits v
  let r := tableRadix b d m
  ({ active := s.active.erase v
     weights := s.weights
     digits := Function.update s.digits v 0
     code := updateDigitRadix r s.code v.val 0
     totalWeight := s.totalWeight - s.weights v
     digitSumVal := s.digitSumVal - oldDig
     activeCountVal := s.activeCountVal - 1
     paramC := s.paramC }, 10)

theorem valid_delete {s : TableLookupState b d m} (hs : s.Valid) {v : Fin m}
    (hv : v ∈ s.active) :
    let res := s.delete v
    res.1.Valid ∧ res.1.active = s.active.erase v ∧ res.1.weights = s.weights ∧
      res.1.paramC = s.paramC ∧ res.1.localSpace = 3 * (s.active.card - 1) + 6 ∧ res.2 = 10 := by
  dsimp only [delete]
  refine ⟨?_, rfl, rfl, rfl, by simp [localSpace, hs.activeCount_eq], rfl⟩
  refine ⟨hs.paramC_pos, hs.paramC_le_one,
    fun i hi => hs.weight_gt_one i (Finset.mem_of_mem_erase hi),
    fun i hi => hs.weight_le_bound i (Finset.mem_of_mem_erase hi), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    by_cases hiv : i = v
    · subst hiv; simp
    · rw [Function.update_of_ne hiv, hs.digits_eq i]
      simp [hiv]
  · dsimp only
    rw [hs.code_eq]
    exact updateDigitRadix_eq_encodeRadix (Nat.succ_pos _) (valid_digits_lt hs) v (Nat.succ_pos _)
  · dsimp only
    rw [hs.totalWeight_eq]
    have hsum := Finset.add_sum_erase s.active s.weights hv
    linarith
  · dsimp only
    rw [hs.digitSum_eq, digitSum, digitSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
      ← Finset.add_sum_erase _ (Function.update s.digits v 0) (Finset.mem_univ v),
      Function.update_self, zero_add]
    have hsum : ∑ i ∈ Finset.univ.erase v, Function.update s.digits v 0 i =
        ∑ i ∈ Finset.univ.erase v, s.digits i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    rw [hsum]
    omega
  · dsimp only
    rw [Finset.card_erase_of_mem hv, hs.activeCount_eq]

/-- Query operation using the precomputed table $A_\lambda$ followed by independent rejection
sampling (Algorithm 2 `query`, `main.tex:494-500, 544-556`). Handles $k = 0$ and $k = 1$
directly in $O(1)$ time, and uses $A_\lambda$ for $k \ge 2$. -/
noncomputable def query (s : TableLookupState b d m) : CostedPMF (Finset (Fin m)) := by
  classical
  let r := tableRadix b d m
  let dec := decodeRadix r m s.code
  let arr := tableArray dec
  exact if h0 : s.activeCountVal = 0 then
    CostedPMF.pureCost ∅ 1
  else if h1 : s.activeCountVal = 1 then
    thinFinsetCosted
      (fun v => min 1 (max 0 (s.paramC * s.weights v / s.totalWeight)))
      (fun _ => le_min zero_le_one (le_max_left 0 _))
      (fun _ => min_le_left 1 _)
      s.active
  else if hlen : 0 < arr.length then
    have : NeZero arr.length := ⟨hlen.ne'⟩
    let denomR : ℝ := (s.digitSumVal - s.activeCountVal : ℕ)
    let rejProb : Fin m → ℝ := fun v =>
      min 1 (max 0 ((s.paramC * s.weights v / (s.digits v : ℝ)) * (denomR / s.totalWeight)))
    CostedPMF.seq (unifFinCosted arr.length) fun idx =>
      CostedPMF.addCost 1 <|
        thinFinsetCosted rejProb
          (fun _ => le_min zero_le_one (le_max_left 0 _))
          (fun _ => min_le_left 1 _)
          (arr[idx.val]'idx.isLt)
  else
    CostedPMF.pureCost ∅ 1

/-- **Correctness and $O(1)$ expected query time of `TableLookupState.query`** (`main.tex:494-501`):
outputs the exact PPS distribution `ppsPMF` in expected time at most `7` steps. -/
theorem query_spec {s : TableLookupState b d m} (hs : s.Valid) :
    (s.query).output = ppsPMF (s.toPPSInstance hs) ∧
    (s.query).expectedTime ≤ 7 := by
  unfold query
  by_cases h0 : s.activeCountVal = 0
  · rw [dite_eq_left h0]
    have hempty : s.active = ∅ := Finset.card_eq_zero.mp (hs.activeCount_eq ▸ h0)
    constructor
    · rw [CostedPMF.output_pureCost, ppsPMF_eq_ssPMF]
      ext X
      by_cases hX : X = ∅
      · subst hX
        rw [ssPMF_apply_of_subset _ _ (Finset.empty_subset _)]
        simp [toPPSInstance, hempty]
      · have hnot : ¬ X ⊆ (s.toPPSInstance hs).elems := by
          simp [toPPSInstance, hempty, hX]
        rw [ssPMF_apply_of_not_subset _ _ hnot, PMF.pure_apply, ite_eq_right hX]
    · rw [CostedPMF.expectedTime_pureCost]
      norm_num
  · rw [dite_eq_right h0]
    by_cases h1 : s.activeCountVal = 1
    · rw [dite_eq_left h1]
      have hcard1 : s.active.card = 1 := hs.activeCount_eq ▸ h1
      constructor
      · rw [output_thinFinsetCosted, ppsPMF_eq_ssPMF]
        refine ssPMF_congr fun v hv => ?_
        have hW : (s.toPPSInstance hs).totalWeight = s.totalWeight := by
          rw [PPSInstance.totalWeight_eq]; exact hs.totalWeight_eq.symm
        have hp0 := (s.toPPSInstance hs).inclProb_nonneg hv
        have hp1 := (s.toPPSInstance hs).inclProb_le_one hv
        rw [(s.toPPSInstance hs).inclProb_eq, hW] at hp0 hp1 ⊢
        dsimp only [toPPSInstance] at hp0 hp1 ⊢
        rw [max_eq_right hp0, min_eq_right hp1]
      · rw [expectedTime_thinFinsetCosted, hcard1]
        norm_num
    · rw [dite_eq_right h1]
      have hk2 : 2 ≤ s.activeCountVal := by omega
      have hact : activeSlots s.digits = s.active := valid_activeSlots hs
      have hcnt : activeCount s.digits = s.activeCountVal := by
        rw [activeCount, hact, hs.activeCount_eq]
      have hdv : DigitValid s.digits := valid_digitValid hs
      have hdec : decodeRadix (tableRadix b d m) m s.code = s.digits := by
        rw [hs.code_eq]
        exact decodeRadix_encodeRadix (Nat.succ_pos _) (valid_digits_lt hs)
      have h2k : 2 * activeCount s.digits ≤ digitSum s.digits :=
        two_mul_activeCount_le_digitSum hdv
      have hden_pos : 0 < tableDenom s.digits := by rw [tableDenom]; omega
      have hlen_eq : (tableArray (decodeRadix (tableRadix b d m) m s.code)).length =
          tableDenom s.digits ^ activeCount s.digits := by
        rw [hdec, tableArray_length hdv (by omega)]
      have hlen_pos : 0 < (tableArray (decodeRadix (tableRadix b d m) m s.code)).length := by
        rw [hlen_eq]; exact pow_pos hden_pos _
      let _ : NeZero (tableArray (decodeRadix (tableRadix b d m) m s.code)).length :=
        ⟨hlen_pos.ne'⟩
      rw [dite_eq_left hlen_pos]
      have hW_pos : 0 < s.totalWeight := by
        have hlt := valid_tableDenom_lt_totalWeight hs hk2
        have hden0 : (0 : ℝ) < tableDenom s.digits := Nat.cast_pos.mpr hden_pos
        linarith
      have hden_eq : s.digitSumVal - s.activeCountVal = tableDenom s.digits := by
        rw [hs.digitSum_eq, tableDenom, hcnt]
      have hunif := tableArray_uniform_eq_ssPMF (d := decodeRadix (tableRadix b d m) m s.code)
        (hdec ▸ hdv) (by rw [hdec, hcnt]; exact hk2)
      set rejProb : Fin m → ℝ := fun v =>
        min 1 (max 0 ((s.paramC * s.weights v / (s.digits v : ℝ)) *
          (((s.digitSumVal - s.activeCountVal : ℕ) : ℝ) / s.totalWeight)))
      have hrej_eq : ∀ v ∈ s.active,
          rejProb v = (s.paramC * s.weights v / (s.digits v : ℝ)) *
            ((tableDenom s.digits : ℝ) / s.totalWeight) := by
        intro v hv
        simp only [rejProb, hden_eq]
        have hdv_pos : (0 : ℝ) < s.digits v := by
          rw [hs.digits_eq v, ite_eq_left hv]
          exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by linarith [hs.weight_gt_one v hv]))
        have hw_pos : 0 < s.weights v := by linarith [hs.weight_gt_one v hv]
        have hw_le_d : s.weights v ≤ (s.digits v : ℝ) := by
          rw [hs.digits_eq v, ite_eq_left hv]; exact Nat.le_ceil _
        have hden_lt_W : (tableDenom s.digits : ℝ) < s.totalWeight :=
          valid_tableDenom_lt_totalWeight hs hk2
        have h0' : 0 ≤ (s.paramC * s.weights v / (s.digits v : ℝ)) *
            ((tableDenom s.digits : ℝ) / s.totalWeight) :=
          mul_nonneg (div_nonneg (mul_nonneg hs.paramC_pos.le hw_pos.le) hdv_pos.le)
            (div_nonneg (Nat.cast_nonneg _) hW_pos.le)
        have h1' : (s.paramC * s.weights v / (s.digits v : ℝ)) *
            ((tableDenom s.digits : ℝ) / s.totalWeight) ≤ 1 := by
          have ha : s.paramC * s.weights v / (s.digits v : ℝ) ≤ 1 := by
            rw [div_le_one hdv_pos]
            calc s.paramC * s.weights v ≤ 1 * s.weights v :=
                  mul_le_mul_of_nonneg_right hs.paramC_le_one hw_pos.le
              _ = s.weights v := one_mul _
              _ ≤ s.digits v := hw_le_d
          have hb : (tableDenom s.digits : ℝ) / s.totalWeight ≤ 1 :=
            (div_le_one hW_pos).mpr hden_lt_W.le
          exact mul_le_one_of_unit ha (div_nonneg (Nat.cast_nonneg _) hW_pos.le) hb
        rw [max_eq_right h0', min_eq_right h1']
      constructor
      · rw [CostedPMF.output_seq, output_unifFinCosted]
        simp_rw [CostedPMF.output_addCost, output_thinFinsetCosted]
        have hbind_map :
            ((Cslib.Probability.PMF.uniformOfFintype
                (Fin (tableArray (decodeRadix (tableRadix b d m) m s.code)).length)).bind
              fun idx =>
                ssPMF ((tableArray (decodeRadix (tableRadix b d m) m s.code))[idx.val]'idx.isLt)
                  rejProb (fun _ _ => le_min zero_le_one (le_max_left 0 _))
                  (fun _ _ => min_le_left 1 _)) =
            (((Cslib.Probability.PMF.uniformOfFintype
                (Fin (tableArray (decodeRadix (tableRadix b d m) m s.code)).length)).map
                fun idx =>
                  (tableArray (decodeRadix (tableRadix b d m) m s.code))[idx.val]'idx.isLt).bind
              fun T => ssPMF T rejProb (fun _ _ => le_min zero_le_one (le_max_left 0 _))
                (fun _ _ => min_le_left 1 _)) := by
          rw [PMF.bind_map]; rfl
        rw [hbind_map, hunif, ssPMF_thin]
        have hact_dec : activeSlots (decodeRadix (tableRadix b d m) m s.code) = s.active := by
          rw [hdec, hact]
        have hcongr : ∀ v ∈ activeSlots (decodeRadix (tableRadix b d m) m s.code),
            ((decodeRadix (tableRadix b d m) m s.code v : ℝ) /
              (tableDenom (decodeRadix (tableRadix b d m) m s.code) : ℝ)) * rejProb v =
            (s.toPPSInstance hs).inclProb v := by
          intro v hv
          have hvA : v ∈ s.active := hact_dec ▸ hv
          rw [hdec, hrej_eq v hvA, (s.toPPSInstance hs).inclProb_eq]
          have hW : (s.toPPSInstance hs).totalWeight = s.totalWeight := by
            rw [PPSInstance.totalWeight_eq]; exact hs.totalWeight_eq.symm
          rw [hW]
          have hdv_pos : (0 : ℝ) < s.digits v := by
            rw [hs.digits_eq v, ite_eq_left hvA]
            exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by linarith [hs.weight_gt_one v hvA]))
          have hdenR : (0 : ℝ) < tableDenom s.digits := Nat.cast_pos.mpr hden_pos
          change ((s.digits v : ℝ) / (tableDenom s.digits : ℝ)) *
              ((s.paramC * s.weights v / (s.digits v : ℝ)) *
                ((tableDenom s.digits : ℝ) / s.totalWeight)) =
              s.paramC * s.weights v / s.totalWeight
          field_simp [hdv_pos.ne', hdenR.ne', hW_pos.ne']
        rw [ssPMF_congr
            (hq0 := fun v hv => (s.toPPSInstance hs).inclProb_nonneg
              (by dsimp only [toPPSInstance]; rwa [← hact_dec]))
            (hq1 := fun v hv => (s.toPPSInstance hs).inclProb_le_one
              (by dsimp only [toPPSInstance]; rwa [← hact_dec]))
            hcongr,
          ppsPMF_eq_ssPMF]
        ext X
        by_cases hX : X ⊆ (s.toPPSInstance hs).elems
        · have hX' : X ⊆ activeSlots (decodeRadix (tableRadix b d m) m s.code) := by
            rw [hact_dec]; exact hX
          rw [ssPMF_apply_of_subset _ _ hX', ssPMF_apply_of_subset _ _ hX, hact_dec]
          rfl
        · have hX' : ¬ X ⊆ activeSlots (decodeRadix (tableRadix b d m) m s.code) := by
            rw [hact_dec]; exact hX
          rw [ssPMF_apply_of_not_subset _ _ hX', ssPMF_apply_of_not_subset _ _ hX]
      · rw [CostedPMF.expectedTime_seq, expectedTime_unifFinCosted, output_unifFinCosted]
        simp_rw [CostedPMF.expectedTime_addCost, expectedTime_thinFinsetCosted, Nat.cast_one]
        set arr := tableArray (decodeRadix (tableRadix b d m) m s.code)
        have htsum_map :
            (∑' idx : Fin arr.length,
              Cslib.Probability.PMF.uniformOfFintype (Fin arr.length) idx *
                (1 + (1 + 2 * ((arr[idx.val]'idx.isLt).card : ℝ≥0∞)))) =
            ∑' T : Finset (Fin m),
              ((Cslib.Probability.PMF.uniformOfFintype (Fin arr.length)).map
                fun idx => arr[idx.val]'idx.isLt) T * (2 + 2 * (T.card : ℝ≥0∞)) := by
          rw [Cslib.Probability.PMF.tsum_map_mul]
          refine tsum_congr fun idx => ?_
          congr 1
          ring
        rw [htsum_map, hunif]
        simp_rw [mul_add, ← mul_assoc]
        rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        have hmul2 : ∀ μ : PMF (Finset (Fin m)),
            (∑' T : Finset (Fin m), μ T * 2 * (T.card : ℝ≥0∞)) =
              2 * ∑' T : Finset (Fin m), μ T * (T.card : ℝ≥0∞) := by
          intro μ
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun T => ?_
          ring
        rw [hmul2, ssPMF_expected_card]
        have hexp_le :
            (∑ v ∈ activeSlots (decodeRadix (tableRadix b d m) m s.code),
              ENNReal.ofReal ((decodeRadix (tableRadix b d m) m s.code v : ℝ) /
                (tableDenom (decodeRadix (tableRadix b d m) m s.code) : ℝ))) ≤ 2 := by
          rw [hdec, ← ENNReal.ofReal_sum_of_nonneg (fun v _ =>
            div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), ← Finset.sum_div,
            ← Nat.cast_sum, ← digitSum_eq_sum_active]
          calc ENNReal.ofReal ((digitSum s.digits : ℝ) / (tableDenom s.digits : ℝ))
              ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal
                (digitSum_div_tableDenom_le_two hdv (by omega))
            _ = 2 := by norm_num
        calc (1 : ℝ≥0∞) + (2 + 2 * ∑ v ∈ activeSlots (decodeRadix (tableRadix b d m) m s.code),
              ENNReal.ofReal ((decodeRadix (tableRadix b d m) m s.code v : ℝ) /
                (tableDenom (decodeRadix (tableRadix b d m) m s.code) : ℝ)))
            ≤ 1 + (2 + 2 * 2) := by gcongr
          _ = 7 := by norm_num

end TableLookupState

/-- **Lemma 4 (table lookup, `wss_lookup`, `main.tex:460-462`)**:
For $\mathcal{S}^o = \mathrm{Fin}\, m$ ($m \ge 2$), $b \ge 2$, $d \ge 1$, and any PPS instance with
$1 < w^o(v) \le b^{dm}$ for all $v \in \mathrm{Fin}\, m$:
1. The shared lookup table has size at most $m^{C m^2}$ (`C = 4 + 2 (d + 1) ⌈log₂ b⌉`);
2. `TableLookupState.init` initializes a valid state in $O(m)$ steps (`4 * m + 2`);
3. `TableLookupState.query` outputs the exact PPS distribution in $O(1)$ expected time ($\le 7$);
4. `TableLookupState.changeWeight` preserves validity and exactness in $10$ worst-case steps. -/
theorem lemma_table_lookup {b d m : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m)
    (w : Fin m → ℝ) (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hlo : ∀ v : Fin m, 1 < w v) (hhi : ∀ v : Fin m, w v ≤ (b ^ (d * m) : ℝ)) :
    let initRes := TableLookupState.init (b := b) (d := d) (m := m) Finset.univ w c
    sharedTableSpace b d m ≤ m ^ ((4 + 2 * (d + 1) * Nat.clog 2 b) * m ^ 2) ∧
    initRes.1.Valid ∧
    (∀ hs : initRes.1.Valid,
      initRes.1.query.output = ppsPMF (initRes.1.toPPSInstance hs) ∧
      initRes.1.query.expectedTime ≤ 7) ∧
    (∀ (v : Fin m) (wNew : ℝ), 1 < wNew → wNew ≤ (b ^ (d * m) : ℝ) →
      let updRes := initRes.1.changeWeight v wNew
      updRes.1.Valid ∧ updRes.1.weights = Function.update w v wNew ∧ updRes.2 = 10) := by
  have hinit := TableLookupState.valid_init (b := b) (d := d) (m := m)
    (S := Finset.univ) (w := w) (c := c) hc0 hc1 (fun v _ => hlo v) (fun v _ => hhi v)
  refine ⟨sharedTableSpace_le_pow_sq hb hm, hinit.1,
    fun hs => TableLookupState.query_spec hs, ?_⟩
  intro v wNew hlo' hhi'
  have hupd := TableLookupState.valid_changeWeight hinit.1 (Finset.mem_univ v) hlo' hhi'
  exact ⟨hupd.1, hupd.2.2.1, hupd.2.2.2.2.2⟩

/-! ### Section 7: Double-Logarithmic Asymptotic Space Bound (`main.tex:561`) -/

private theorem pow_four_le_two_pow_pred : ∀ m : ℕ, 18 ≤ m → m ^ 4 ≤ 2 ^ (m - 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by
      have h1 : 18 ≤ k := hk
      nlinarith [sq_nonneg k, sq_nonneg (k ^ 2)]
    have hpow : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
      have hk1 : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hk1, pow_succ']
    rw [hpow]
    exact hstep.trans (Nat.mul_le_mul_left 2 ih)

private theorem le_two_pow_self : ∀ m : ℕ, m ≤ 2 ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega

/-- **Asymptotic space bound (`main.tex:561`)**:
For any base $b \ge 2$ and constant $C \in \mathbb{N}$, letting
$m(n) = \max(2, \lceil \log_b \lceil \log_b n \rceil \rceil)$, there is an explicit constant
$K = (\max(18, C))^{C \cdot (\max(18, C))^2}$ (independent of $n$) such that
$m(n)^{C \cdot m(n)^2} \le K \cdot n$ for all $n \ge 1$. -/
theorem tableSpace_double_log_linear (b C : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    let m := max 2 (Nat.clog b (Nat.clog b n))
    let M0 := max 18 C
    m ^ (C * m ^ 2) ≤ (M0 ^ (C * M0 ^ 2)) * n := by
  intro m M0
  by_cases hm : m ≤ M0
  · have hpow : m ^ (C * m ^ 2) ≤ M0 ^ (C * M0 ^ 2) := by
      calc m ^ (C * m ^ 2) ≤ M0 ^ (C * m ^ 2) := Nat.pow_le_pow_left hm _
        _ ≤ M0 ^ (C * M0 ^ 2) :=
            Nat.pow_le_pow_right (by omega : 1 ≤ M0)
              (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hm 2))
    exact hpow.trans (Nat.le_mul_of_pos_right _ hn)
  · have hm_gt : M0 < m := Nat.lt_of_not_le hm
    have hm18 : 18 ≤ m := by omega
    have hmC : C ≤ m := by omega
    have hm_eq : m = Nat.clog b (Nat.clog b n) := by
      dsimp only [m]
      have : 2 < Nat.clog b (Nat.clog b n) := by
        by_contra hle
        have : max 2 (Nat.clog b (Nat.clog b n)) = 2 := max_eq_left (Nat.le_of_not_lt hle)
        omega
      exact max_eq_right (by omega)
    have hlt1 : b ^ (m - 1) < Nat.clog b n := by
      have hm_pos : 0 < m := by omega
      have h1 : m - 1 < Nat.clog b (Nat.clog b n) := by omega
      exact (Nat.lt_clog_iff_pow_lt (by omega : 1 < b)).mp h1
    have hlt2 : b ^ (Nat.clog b n - 1) < n := by
      have hclog_pos : 0 < Nat.clog b n := by
        have := Nat.one_le_pow (m - 1) b (by omega)
        omega
      have h1 : Nat.clog b n - 1 < Nat.clog b n := by omega
      exact (Nat.lt_clog_iff_pow_lt (by omega : 1 < b)).mp h1
    have htower : 2 ^ (2 ^ (m - 1)) ≤ n := by
      have hsub : 2 ^ (m - 1) ≤ Nat.clog b n - 1 := by
        have h2b : 2 ^ (m - 1) ≤ b ^ (m - 1) := Nat.pow_le_pow_left hb _
        omega
      calc 2 ^ (2 ^ (m - 1)) ≤ 2 ^ (Nat.clog b n - 1) := Nat.pow_le_pow_right (by decide) hsub
        _ ≤ b ^ (Nat.clog b n - 1) := Nat.pow_le_pow_left hb _
        _ ≤ n := hlt2.le
    have hcm3 : C * m ^ 3 ≤ 2 ^ (m - 1) := by
      calc C * m ^ 3 ≤ m * m ^ 3 := Nat.mul_le_mul_right _ hmC
        _ = m ^ 4 := by ring
        _ ≤ 2 ^ (m - 1) := pow_four_le_two_pow_pred m hm18
    have hbound : m ^ (C * m ^ 2) ≤ n := by
      calc m ^ (C * m ^ 2) ≤ (2 ^ m) ^ (C * m ^ 2) := Nat.pow_le_pow_left (le_two_pow_self m) _
        _ = 2 ^ (C * m ^ 3) := by rw [← pow_mul]; congr 1; ring
        _ ≤ 2 ^ (2 ^ (m - 1)) := Nat.pow_le_pow_right (by decide) hcm3
        _ ≤ n := htower
    have hKpos : 1 ≤ M0 ^ (C * M0 ^ 2) := Nat.one_le_pow _ _ (by omega)
    exact hbound.trans (Nat.le_mul_of_pos_left n hKpos)

/-- Specialization of `sharedTableSpace_le_pow_sq` and `tableSpace_double_log_linear` to the
Level-2 lookup table with `d = 3`: for every $b \ge 2$ and $n \ge 1$, the shared lookup table has
linear space $O(n)$ with an explicit constant `tableLinearConst b` independent of $n$. -/
def tableLinearConst (b : ℕ) : ℕ :=
  let C := 4 + 2 * (3 + 1) * Nat.clog 2 b
  let M0 := max 18 C
  M0 ^ (C * M0 ^ 2)

/-- Linear space bound for the Level-2 shared lookup table (`main.tex:559-562`). -/
theorem sharedTableSpace_double_log_le (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    let m := max 2 (Nat.clog b (Nat.clog b n))
    sharedTableSpace b 3 m ≤ tableLinearConst b * n := by
  intro m
  have hm : 2 ≤ m := le_max_left 2 _
  exact (sharedTableSpace_le_pow_sq hb hm).trans
    (tableSpace_double_log_linear b (4 + 2 * (3 + 1) * Nat.clog 2 b) hb hn)

end Papers.arxiv_2412_19415
