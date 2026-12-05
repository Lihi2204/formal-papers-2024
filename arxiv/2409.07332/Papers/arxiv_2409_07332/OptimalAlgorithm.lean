module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver O'Brien, Christoph Sünderhauf,
   "Quantum state preparation via piecewise QSVT", arXiv:2409.07332,
   https://arxiv.org/abs/2409.07332, DOI: https://doi.org/10.22331/q-2025-07-03-1786. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07332.Defs

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Greedy Dyadic Partitioning Algorithm (Section 3.3, Algorithm 1)

Formalization of Section 3.3 (`section:algorithm`, Algorithm 1 `alg:piecewise_classical_approx`,
lines 709–734) of O'Brien and Sünderhauf, "Quantum state preparation via piecewise QSVT"
(`arXiv:2409.07332`).

## Main definitions

* `Papers.arxiv_2409_07332.twoVal`:
  computable 2-adic valuation `max { l | 2^l ∣ r }` for `r > 0` (line 725).
* `Papers.arxiv_2409_07332.optimalDyadicSegments`:
  computable implementation of Algorithm 1 returning the list of dyadic segments (matching the
  cutpoints `cuts` of lines 722–733).
* `Papers.arxiv_2409_07332.optimalDyadicPartition`:
  bundles `optimalDyadicSegments` into a valid `DyadicPartition n` (Conditions (2)–(3)).
* `Papers.arxiv_2409_07332.algLiteralQueries` and
  `Papers.arxiv_2409_07332.algSkipSingletonQueries`:
  exact query counts to `ErrPolyApprox` for the literal while-loop of Algorithm 1 and the
  singleton-skipping refinement.

## Main results

* `Papers.arxiv_2409_07332.optimalDyadicPartition_good`:
  every segment produced by Algorithm 1 satisfies `good s = true`.
* `Papers.arxiv_2409_07332.optimalDyadicPartition_optimal`:
  **Exact optimality** (line 711 & caption line 717) — for *any* `ErrPolyApprox` oracle whose
  singletons pass (no monotonicity assumed), Algorithm 1 produces the minimum possible number of
  segments among all valid `DyadicPartition n` whose segments pass the oracle.
* `Papers.arxiv_2409_07332.algLiteralQueries_le`:
  exact potential bound `algLiteralQueries ≤ 2 * 2^n - 1` for all `n`, and
  `algLiteralQueries ≤ 2^n * n` (`N log_2 N`) for all `n ≥ 2`.
* `Papers.arxiv_2409_07332.algLiteralQueries_counterexample_n1`:
  witness at `n = 1` (`N = 2`) where the literal while-loop of Algorithm 1 makes `3 > 2 = N log_2 N`
  queries (recorded in `## Formalization Notes`).
* `Papers.arxiv_2409_07332.algSkipSingletonQueries_le`:
  exact potential bound `algSkipSingletonQueries ≤ 2^n - 1 ≤ 2^n * n` for all `n ≥ 0`.
-/

public section

namespace Papers.arxiv_2409_07332

/-! ### 2-adic valuation and binary popcount potential -/

/-- Computable 2-adic valuation `max { l | 2^l ∣ r }` for `r > 0` (Algorithm 1, line 725). -/
public def twoVal (r : ℕ) : ℕ :=
  if h : r = 0 then 0
  else if r % 2 = 0 then twoVal (r / 2) + 1
  else 0
termination_by r
decreasing_by
  omega

/-- Binary popcount (number of `1`-bits) of `r : ℕ`. -/
public def popcount (r : ℕ) : ℕ :=
  if h : r = 0 then 0
  else r % 2 + popcount (r / 2)
termination_by r
decreasing_by
  omega

/-- `2 ^ twoVal r ∣ r` for every `r > 0`. -/
public theorem two_pow_twoVal_dvd : ∀ r : ℕ, 0 < r → 2 ^ twoVal r ∣ r := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    unfold twoVal
    have hne : r ≠ 0 := hr.ne'
    simp only [hne, dite_false]
    by_cases hev : r % 2 = 0
    · simp only [hev, ite_true]
      have hpos : 0 < r / 2 := by omega
      have hlt : r / 2 < r := by omega
      rcases ih (r / 2) hlt hpos with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      calc r = 2 * (r / 2) := by omega
        _ = 2 * (2 ^ twoVal (r / 2) * q) := by conv_lhs => rw [hq]
        _ = 2 ^ (twoVal (r / 2) + 1) * q := by rw [pow_succ']; ring
    · simp [hev]

/-- `twoVal r` is maximal: if `2 ^ l ∣ r` and `0 < r`, then `l ≤ twoVal r`. -/
public theorem le_twoVal_of_two_pow_dvd : ∀ r : ℕ, 0 < r → ∀ l : ℕ, 2 ^ l ∣ r → l ≤ twoVal r := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr l hdvd
    unfold twoVal
    have hne : r ≠ 0 := hr.ne'
    simp only [hne, dite_false]
    rcases l with _ | l
    · exact Nat.zero_le _
    · rcases hdvd with ⟨q, hq⟩
      have hq2 : r = 2 * (2 ^ l * q) := by rw [hq, pow_succ']; ring
      have hev : r % 2 = 0 := by omega
      simp only [hev, ite_true]
      have hpos : 0 < r / 2 := by omega
      have hlt : r / 2 < r := by omega
      have hdvd' : 2 ^ l ∣ r / 2 := ⟨q, by omega⟩
      exact Nat.add_le_add_right (ih (r / 2) hlt hpos l hdvd') 1

/-- `2 ^ twoVal r ≤ r` for `0 < r`, so `max(RHS - 2^l, 0) = RHS - 2^l` on line 726. -/
public theorem two_pow_twoVal_le {r : ℕ} (hr : 0 < r) : 2 ^ twoVal r ≤ r :=
  Nat.le_of_dvd hr (two_pow_twoVal_dvd r hr)

/-- `twoVal (2 ^ n) = n`. -/
public theorem twoVal_two_pow (n : ℕ) : twoVal (2 ^ n) = n := by
  apply le_antisymm
  · have hle := two_pow_twoVal_le (Nat.two_pow_pos n)
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle
  · exact le_twoVal_of_two_pow_dvd (2 ^ n) (Nat.two_pow_pos n) n dvd_rfl

/-- `popcount 0 = 0`. -/
private theorem popcount_zero : popcount 0 = 0 := by
  unfold popcount; simp

/-- `popcount (2 * k) = popcount k`. -/
private theorem popcount_two_mul (k : ℕ) : popcount (2 * k) = popcount k := by
  by_cases hk : k = 0
  · subst hk; rfl
  · conv_lhs => unfold popcount
    have hne : 2 * k ≠ 0 := by omega
    have hmod : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    simp [hne, hmod, hdiv]

/-- `popcount (2 * k + 1) = popcount k + 1`. -/
private theorem popcount_two_mul_add_one (k : ℕ) : popcount (2 * k + 1) = popcount k + 1 := by
  conv_lhs => unfold popcount
  have hne : 2 * k + 1 ≠ 0 := by omega
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [hmod, hdiv]
  omega

/-- `popcount (2 ^ n) = 1`. -/
public theorem popcount_two_pow (n : ℕ) : popcount (2 ^ n) = 1 := by
  induction n with
  | zero =>
    rw [pow_zero]
    simpa [popcount_zero] using popcount_two_mul_add_one 0
  | succ n ih =>
    rw [pow_succ', popcount_two_mul, ih]

/-- Popcount of `m * 2 ^ k + (2 ^ k - 1) = popcount m + k`. -/
private theorem popcount_shift_ones :
    ∀ k m : ℕ, popcount (m * 2 ^ k + (2 ^ k - 1)) = popcount m + k
  | 0, m => by simp
  | k + 1, m => by
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have harg : m * 2 ^ (k + 1) + (2 ^ (k + 1) - 1) = 2 * (m * 2 ^ k + (2 ^ k - 1)) + 1 := by
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      have h1 : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by omega
      calc m * 2 ^ (k + 1) + (2 ^ (k + 1) - 1)
          = m * (2 * 2 ^ k) + (2 * (2 ^ k - 1) + 1) := by rw [h1, h2]
        _ = 2 * (m * 2 ^ k + (2 ^ k - 1)) + 1 := by ring
    rw [harg, popcount_two_mul_add_one, popcount_shift_ones k m]
    omega

/-- Exact popcount change when subtracting `2 ^ j` (`j ≤ twoVal r`) from `r > 0`:
`popcount (r - 2 ^ j) + 1 = popcount r + (twoVal r - j)`. -/
private theorem popcount_sub_two_pow {r j : ℕ} (hr : 0 < r) (hj : j ≤ twoVal r) :
    popcount (r - 2 ^ j) + 1 = popcount r + (twoVal r - j) := by
  set l := twoVal r
  rcases two_pow_twoVal_dvd r hr with ⟨q, hq⟩
  have hq_odd : q % 2 = 1 := by
    by_contra hne
    have hev : q % 2 = 0 := by omega
    have hdvd : 2 ^ (l + 1) ∣ r := ⟨q / 2, by
      calc r = 2 ^ l * q := hq
        _ = 2 ^ l * (2 * (q / 2)) := by congr 1; omega
        _ = 2 ^ (l + 1) * (q / 2) := by rw [pow_succ]; ring⟩
    have hle := le_twoVal_of_two_pow_dvd r hr (l + 1) hdvd
    omega
  set m := q / 2
  have hq_eq : q = 2 * m + 1 := by omega
  have hr_eq : r = (2 * m + 1) * 2 ^ l := by rw [hq, hq_eq, mul_comm]
  have hpow_pop : ∀ k a : ℕ, popcount (a * 2 ^ k) = popcount a := by
    intro k
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      have : a * 2 ^ (k + 1) = 2 * (a * 2 ^ k) := by rw [pow_succ']; ring
      rw [this, popcount_two_mul, ih]
  have hpop_r : popcount r = popcount m + 1 := by
    rw [hr_eq, hpow_pop l (2 * m + 1), popcount_two_mul_add_one]
  have hsub_eq : r - 2 ^ j = ((2 * m) * 2 ^ (l - j) + (2 ^ (l - j) - 1)) * 2 ^ j := by
    have hpow : 2 ^ l = 2 ^ (l - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
    have h1 : 2 ^ l - 2 ^ j = (2 ^ (l - j) - 1) * 2 ^ j := by
      rw [hpow, Nat.sub_mul, one_mul]
    have h2 : 2 ^ j ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hj
    calc r - 2 ^ j = (2 * m * 2 ^ l + 2 ^ l) - 2 ^ j := by rw [hr_eq]; ring_nf
      _ = 2 * m * 2 ^ l + (2 ^ l - 2 ^ j) := Nat.add_sub_assoc h2 _
      _ = 2 * m * (2 ^ (l - j) * 2 ^ j) + (2 ^ (l - j) - 1) * 2 ^ j := by rw [h1, hpow]
      _ = ((2 * m) * 2 ^ (l - j) + (2 ^ (l - j) - 1)) * 2 ^ j := by ring
  rw [hsub_eq, hpow_pop j, popcount_shift_ones (l - j) (2 * m), popcount_two_mul, hpop_r]
  omega

/-- `popcount r ≤ r` for all `r : ℕ`. -/
private theorem popcount_le (r : ℕ) : popcount r ≤ r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    unfold popcount
    by_cases h0 : r = 0
    · simp [h0]
    · simp only [h0, dite_false]
      have hlt : r / 2 < r := by omega
      have h1 := ih (r / 2) hlt
      omega

/-! ### Algorithm 1: Computable Greedy Dyadic Partitioning -/

/-- Inner while-loop of Algorithm 1 (lines 727–729): starting from `j = twoVal r` down to `0`,
finds the largest `j ≤ cap` such that `good ⟨r / 2^j - 1, j⟩ = true`, returning `0` if none of
`j > 0` pass. -/
public def findBestLogLen (good : DyadicSegment → Bool) (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    if good ⟨r / 2 ^ (j + 1) - 1, j + 1⟩ then j + 1
    else findBestLogLen good r j

private theorem findBestLogLen_le (good : DyadicSegment → Bool) (r : ℕ) :
    ∀ cap : ℕ, findBestLogLen good r cap ≤ cap
  | 0 => le_rfl
  | j + 1 => by
    unfold findBestLogLen
    split_ifs
    · exact le_rfl
    · exact Nat.le_succ_of_le (findBestLogLen_le good r j)

private theorem findBestLogLen_good (good : DyadicSegment → Bool)
    (hsingle : ∀ x : ℕ, good ⟨x, 0⟩ = true) (r : ℕ) (hr : 0 < r) :
    ∀ cap : ℕ, good ⟨r / 2 ^ (findBestLogLen good r cap) - 1, findBestLogLen good r cap⟩ = true
  | 0 => by simpa [findBestLogLen] using hsingle (r - 1)
  | j + 1 => by
    unfold findBestLogLen
    split_ifs with h
    · exact h
    · exact findBestLogLen_good good hsingle r hr j

private theorem findBestLogLen_maximal (good : DyadicSegment → Bool) (r : ℕ) :
    ∀ cap j : ℕ, findBestLogLen good r cap < j → j ≤ cap →
      good ⟨r / 2 ^ j - 1, j⟩ = false
  | 0, j, _, hle => by omega
  | cap + 1, j, hlt, hle => by
    unfold findBestLogLen at hlt
    split_ifs at hlt with h
    · omega
    · by_cases hjeq : j = cap + 1
      · subst hjeq
        exact Bool.eq_false_iff.mpr (by simpa using h)
      · exact findBestLogLen_maximal good r cap j hlt (by omega)

/-- Number of queries made by the **literal** inner while-loop of Algorithm 1 (line 727) starting
from `l = twoVal r` and stopping at `j = findBestLogLen good r l`: `(l - j) + 1` queries. -/
public def innerLiteralQueries (good : DyadicSegment → Bool) (r : ℕ) : ℕ :=
  twoVal r - findBestLogLen good r (twoVal r) + 1

/-- Number of queries made by the **singleton-skipping** inner while-loop (which does not query
size-1 segments because a degree-0 constant fits any singleton exactly):
`l - j + 1` if `j ≥ 1`, and `l` if `j = 0`. -/
public def innerSkipSingletonQueries (good : DyadicSegment → Bool) (r : ℕ) : ℕ :=
  let j := findBestLogLen good r (twoVal r)
  if j = 0 then twoVal r else twoVal r - j + 1

/-- Outer while-loop of Algorithm 1 (lines 723–733) starting from `r`, returning the list of
dyadic segments covering `[0, r)` in right-to-left order. -/
public def optimalDyadicSegmentsAux (good : DyadicSegment → Bool) (r : ℕ) : List DyadicSegment :=
  if hr : r = 0 then []
  else
    let j := findBestLogLen good r (twoVal r)
    ⟨r / 2 ^ j - 1, j⟩ :: optimalDyadicSegmentsAux good (r - 2 ^ j)
termination_by r
decreasing_by
  have hpos : 0 < 2 ^ findBestLogLen good r (twoVal r) := Nat.two_pow_pos _
  omega

/-- Algorithm 1 (`alg:piecewise_classical_approx`, lines 716–734): computes the optimal dyadic
segments covering `[0, 2^n)` for an arbitrary `ErrPolyApprox` oracle `good`. -/
public def optimalDyadicSegments (good : DyadicSegment → Bool) (n : ℕ) : List DyadicSegment :=
  optimalDyadicSegmentsAux good (2 ^ n)

/-- Total queries made by the **literal** while-loop of Algorithm 1 starting from `r`. -/
public def algLiteralQueriesAux (good : DyadicSegment → Bool) (r : ℕ) : ℕ :=
  if r = 0 then 0
  else
    let j := findBestLogLen good r (twoVal r)
    innerLiteralQueries good r + algLiteralQueriesAux good (r - 2 ^ j)
termination_by r
decreasing_by
  have hpos : 0 < 2 ^ findBestLogLen good r (twoVal r) := Nat.two_pow_pos _
  omega

/-- Total queries made by the **literal** while-loop of Algorithm 1 on `N = 2^n`. -/
public def algLiteralQueries (good : DyadicSegment → Bool) (n : ℕ) : ℕ :=
  algLiteralQueriesAux good (2 ^ n)

/-- Total queries made by the **singleton-skipping** version of Algorithm 1 starting from `r`. -/
public def algSkipSingletonQueriesAux (good : DyadicSegment → Bool) (r : ℕ) : ℕ :=
  if r = 0 then 0
  else
    let j := findBestLogLen good r (twoVal r)
    innerSkipSingletonQueries good r + algSkipSingletonQueriesAux good (r - 2 ^ j)
termination_by r
decreasing_by
  have hpos : 0 < 2 ^ findBestLogLen good r (twoVal r) := Nat.two_pow_pos _
  omega

/-- Total queries made by the **singleton-skipping** version of Algorithm 1 on `N = 2^n`. -/
public def algSkipSingletonQueries (good : DyadicSegment → Bool) (n : ℕ) : ℕ :=
  algSkipSingletonQueriesAux good (2 ^ n)

/-! ### Query-Complexity Bounds (Potential Analysis & `n = 1` Counterexample) -/

private theorem algLiteralQueriesAux_le (good : DyadicSegment → Bool) :
    ∀ r : ℕ, algLiteralQueriesAux good r ≤ 2 * r - popcount r := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    unfold algLiteralQueriesAux
    by_cases h0 : r = 0
    · simp [h0, popcount_zero]
    · simp only [h0, ite_false]
      have hr : 0 < r := Nat.pos_of_ne_zero h0
      set j := findBestLogLen good r (twoVal r)
      have hj : j ≤ twoVal r := findBestLogLen_le good r (twoVal r)
      have h2j_le : 2 ^ j ≤ r :=
        le_trans (Nat.pow_le_pow_right (by norm_num) hj) (two_pow_twoVal_le hr)
      have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
      have hrec := ih (r - 2 ^ j) (by omega)
      have hpop := popcount_sub_two_pow hr hj
      have hpop_le := popcount_le r
      have hpop_sub_le := popcount_le (r - 2 ^ j)
      have hinner : innerLiteralQueries good r = twoVal r - j + 1 := rfl
      rw [hinner]
      omega

/-- **Exact literal query bound for Algorithm 1**: for any `good` oracle and any `n : ℕ`,
the literal while-loop of Algorithm 1 makes at most `2 * 2^n - 1` queries, which is strictly less
than `N log_2 N = 2^n * n` for every `n ≥ 2`. -/
public theorem algLiteralQueries_le (good : DyadicSegment → Bool) (n : ℕ) :
    algLiteralQueries good n ≤ 2 * 2 ^ n - 1 := by
  unfold algLiteralQueries
  simpa [popcount_two_pow] using algLiteralQueriesAux_le good (2 ^ n)

/-- For all `n ≥ 2`, the literal Algorithm 1 makes at most `N log_2 N` queries
(Algorithm 1 caption, line 717). -/
public theorem algLiteralQueries_le_N_log_N (good : DyadicSegment → Bool) {n : ℕ} (hn : 2 ≤ n) :
    algLiteralQueries good n ≤ 2 ^ n * n := by
  have h1 := algLiteralQueries_le good n
  have h2 : 2 * 2 ^ n ≤ 2 ^ n * n := by
    rw [mul_comm 2 (2 ^ n)]
    exact Nat.mul_le_mul_left (2 ^ n) hn
  omega

/-- **Counterexample at `n = 1` (`N = 2`)** for the literal while-loop of Algorithm 1 (line 717):
when the full interval `[0, 2)` fails `ErrPolyApprox` while singletons `[0, 1)` and `[1, 2)` pass,
the literal while-loop performs `3 > 2 = 2 * log_2 2` queries (`[0:2]`, `[1:2]`, `[0:1]`). -/
public theorem algLiteralQueries_counterexample_n1 :
    let good : DyadicSegment → Bool := fun s ↦ decide (s.logLen = 0)
    (∀ x : ℕ, good ⟨x, 0⟩ = true) ∧
      algLiteralQueries good 1 = 3 ∧ 2 ^ 1 * 1 < algLiteralQueries good 1 := by
  dsimp only
  have hq : algLiteralQueries (fun s ↦ decide (s.logLen = 0)) 1 = 3 := by
    unfold algLiteralQueries
    have h2 : twoVal 2 = 1 := by unfold twoVal; simp [twoVal]
    have h1 : twoVal 1 = 0 := by unfold twoVal; simp
    have hf2 : findBestLogLen (fun s ↦ decide (s.logLen = 0)) 2 1 = 0 := rfl
    have hf1 : findBestLogLen (fun s ↦ decide (s.logLen = 0)) 1 0 = 0 := rfl
    rw [show (2 ^ 1 : ℕ) = 2 by rfl]
    unfold algLiteralQueriesAux
    simp only [OfNat.ofNat_ne_zero, ite_false, innerLiteralQueries, h2, hf2, pow_zero]
    unfold algLiteralQueriesAux
    simp only [Nat.reduceSub, one_ne_zero, ite_false, innerLiteralQueries, h1, hf1, pow_zero,
      Nat.sub_self]
    unfold algLiteralQueriesAux
    simp
  exact ⟨fun _ ↦ rfl, hq, by omega⟩

private theorem algSkipSingletonQueriesAux_le (good : DyadicSegment → Bool) :
    ∀ r : ℕ, algSkipSingletonQueriesAux good r ≤ r - popcount r := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    unfold algSkipSingletonQueriesAux
    by_cases h0 : r = 0
    · simp [h0, popcount_zero]
    · simp only [h0, ite_false]
      have hr : 0 < r := Nat.pos_of_ne_zero h0
      set j := findBestLogLen good r (twoVal r)
      have hj : j ≤ twoVal r := findBestLogLen_le good r (twoVal r)
      have h2j_le : 2 ^ j ≤ r :=
        le_trans (Nat.pow_le_pow_right (by norm_num) hj) (two_pow_twoVal_le hr)
      have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
      have hrec := ih (r - 2 ^ j) (by omega)
      have hpop := popcount_sub_two_pow hr hj
      have hpop_le := popcount_le r
      have hpop_sub_le := popcount_le (r - 2 ^ j)
      have hinner : innerSkipSingletonQueries good r = if j = 0 then twoVal r else twoVal r - j + 1
          := rfl
      rw [hinner]
      by_cases hj0 : j = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hj0).elim)]
        have h2j1 : 2 ^ j = 1 := by simp [hj0]
        omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hj0 h).elim)]
        have h2j_ge : 2 ≤ 2 ^ j := by
          have : 1 ≤ j := Nat.pos_of_ne_zero hj0
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) this
        omega

/-- **Sharp query bound for singleton-skipping Algorithm 1**: skipping the trivial singleton test
(since degree-0 polynomials fit any single amplitude with zero error) yields at most
`2^n - 1 ≤ N log_2 N` queries for EVERY `n : ℕ` (including `n = 1`). -/
public theorem algSkipSingletonQueries_le (good : DyadicSegment → Bool) (n : ℕ) :
    algSkipSingletonQueries good n ≤ 2 ^ n - 1 ∧
      algSkipSingletonQueries good n ≤ 2 ^ n * n := by
  have h1 : algSkipSingletonQueries good n ≤ 2 ^ n - 1 := by
    unfold algSkipSingletonQueries
    simpa [popcount_two_pow] using algSkipSingletonQueriesAux_le good (2 ^ n)
  refine ⟨h1, ?_⟩
  rcases n with _ | n
  · simp at h1 ⊢; omega
  · have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    have hmul : 2 ^ (n + 1) ≤ 2 ^ (n + 1) * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
    omega

/-! ### Partition Validity, Non-Straddling Invariant, and Exact Optimality -/

/-- Helper: properties of the step segment `s = ⟨r / 2^j - 1, j⟩` when `0 < r` and
`j ≤ twoVal r`. -/
private theorem step_segment_bounds {r j : ℕ} (hr : 0 < r) (hj : j ≤ twoVal r) :
    let s : DyadicSegment := ⟨r / 2 ^ j - 1, j⟩
    s.start = r - 2 ^ j ∧ s.stop = r := by
  have hdvd : 2 ^ j ∣ r :=
    dvd_trans (Nat.pow_dvd_pow 2 hj) (two_pow_twoVal_dvd r hr)
  rcases hdvd with ⟨q, hq⟩
  have hqpos : 0 < q := by
    by_contra h0
    have : q = 0 := by omega
    rw [this, mul_zero] at hq
    omega
  have hdiv : r / 2 ^ j = q := by
    rw [hq, Nat.mul_div_cancel_left q (Nat.two_pow_pos j)]
  constructor
  · simp only [DyadicSegment.start_eq, hdiv]
    rw [Nat.sub_mul, one_mul, mul_comm q, ← hq]
  · simp only [DyadicSegment.stop_eq, hdiv, Nat.sub_add_cancel hqpos]
    rw [mul_comm q, ← hq]

/-- All segments produced by `optimalDyadicSegmentsAux good r` lie in `[0, r)`, partition `[0, r)`
disjointly, and satisfy `good s = true`. -/
private theorem optimalDyadicSegmentsAux_spec (good : DyadicSegment → Bool)
    (hsingle : ∀ x : ℕ, good ⟨x, 0⟩ = true) :
    ∀ r : ℕ,
      (∀ s ∈ optimalDyadicSegmentsAux good r, s.stop ≤ r ∧ good s = true) ∧
      (∀ x < r, ∃ s ∈ optimalDyadicSegmentsAux good r, s.mem x) ∧
      (optimalDyadicSegmentsAux good r).Pairwise (fun s t ↦ ∀ x, ¬(s.mem x ∧ t.mem x)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    unfold optimalDyadicSegmentsAux
    by_cases h0 : r = 0
    · simp [h0]
    · simp only [h0, dite_false]
      have hr : 0 < r := Nat.pos_of_ne_zero h0
      set j := findBestLogLen good r (twoVal r)
      have hj : j ≤ twoVal r := findBestLogLen_le good r (twoVal r)
      have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
      have h2j_le : 2 ^ j ≤ r :=
        le_trans (Nat.pow_le_pow_right (by norm_num) hj) (two_pow_twoVal_le hr)
      have hbounds := step_segment_bounds hr hj
      set s₀ : DyadicSegment := ⟨r / 2 ^ j - 1, j⟩
      have hs₀_good : good s₀ = true := findBestLogLen_good good hsingle r hr (twoVal r)
      rcases ih (r - 2 ^ j) (by omega) with ⟨hspec_rec, hcov_rec, hpw_rec⟩
      refine ⟨?_, ?_, ?_⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hmem
        · exact ⟨by omega, hs₀_good⟩
        · rcases hspec_rec s hmem with ⟨hstop, hg⟩
          exact ⟨by omega, hg⟩
      · intro x hx
        by_cases hlt : x < r - 2 ^ j
        · rcases hcov_rec x hlt with ⟨s, hmem, hmx⟩
          exact ⟨s, List.mem_cons_of_mem _ hmem, hmx⟩
        · refine ⟨s₀, List.mem_cons_self, (DyadicSegment.mem_iff s₀ x).mpr ⟨by omega, by omega⟩⟩
      · refine List.pairwise_cons.mpr ⟨?_, hpw_rec⟩
        intro t ht x ⟨hxs₀, hxt⟩
        have ht_stop := (hspec_rec t ht).1
        have hs₀_start : r - 2 ^ j ≤ x := hbounds.1 ▸ ((DyadicSegment.mem_iff s₀ x).mp hxs₀).1
        have hxt_lt : x < t.stop := ((DyadicSegment.mem_iff t x).mp hxt).2
        omega

/-- Bundled valid `DyadicPartition n` produced by Algorithm 1 (`alg:piecewise_classical_approx`).
-/
public def optimalDyadicPartition (good : DyadicSegment → Bool)
    (hsingle : ∀ x : ℕ, good ⟨x, 0⟩ = true) (n : ℕ) : DyadicPartition n where
  numSegments := (optimalDyadicSegments good n).length
  seg := fun i ↦ (optimalDyadicSegments good n)[i]
  stop_le := fun i ↦
    ((optimalDyadicSegmentsAux_spec good hsingle (2 ^ n)).1 _ (List.getElem_mem i.isLt)).1
  pairwise_disjoint := fun i j hij x ⟨hxi, hxj⟩ ↦ by
    have hpw := (optimalDyadicSegmentsAux_spec good hsingle (2 ^ n)).2.2
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hpw i.val j.val i.isLt j.isLt hlt x ⟨hxi, hxj⟩
    · exact List.pairwise_iff_getElem.mp hpw j.val i.val j.isLt i.isLt hgt x ⟨hxj, hxi⟩
  covers := fun x hx ↦ by
    rcases (optimalDyadicSegmentsAux_spec good hsingle (2 ^ n)).2.1 x hx with ⟨s, hs, hmx⟩
    rcases List.mem_iff_getElem.mp hs with ⟨k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, hmx⟩

/-- Every segment of `optimalDyadicPartition` passes the `ErrPolyApprox` oracle. -/
public theorem optimalDyadicPartition_good (good : DyadicSegment → Bool)
    (hsingle : ∀ x : ℕ, good ⟨x, 0⟩ = true) (n : ℕ)
    (i : Fin (optimalDyadicPartition good hsingle n).numSegments) :
    good ((optimalDyadicPartition good hsingle n).seg i) = true :=
  ((optimalDyadicSegmentsAux_spec good hsingle (2 ^ n)).1 _ (List.getElem_mem i.isLt)).2

/-- Key laminarity invariant of Algorithm 1: if no valid good segment strictly straddles `r`,
then every segment `s` produced by `optimalDyadicSegmentsAux good r` has the property that
no valid good segment strictly straddles `s.start` OR `s.stop`. -/
private theorem optimalDyadicSegmentsAux_no_straddle (good : DyadicSegment → Bool) (N : ℕ) :
    ∀ r : ℕ, r ≤ N →
      (∀ t : DyadicSegment, t.stop ≤ N → good t = true → t.start < r → t.stop ≤ r) →
      ∀ s ∈ optimalDyadicSegmentsAux good r,
        (∀ t : DyadicSegment, t.stop ≤ N → good t = true → t.start < s.start → t.stop ≤ s.start) ∧
        (∀ t : DyadicSegment, t.stop ≤ N → good t = true → t.start < s.stop → t.stop ≤ s.stop) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hrN hnostr
    unfold optimalDyadicSegmentsAux
    by_cases h0 : r = 0
    · simp [h0]
    · simp only [h0, dite_false]
      have hr : 0 < r := Nat.pos_of_ne_zero h0
      set j := findBestLogLen good r (twoVal r)
      have hj : j ≤ twoVal r := findBestLogLen_le good r (twoVal r)
      have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
      have h2j_le : 2 ^ j ≤ r :=
        le_trans (Nat.pow_le_pow_right (by norm_num) hj) (two_pow_twoVal_le hr)
      have hbounds := step_segment_bounds hr hj
      set s₀ : DyadicSegment := ⟨r / 2 ^ j - 1, j⟩
      have hnostr_start : ∀ t : DyadicSegment, t.stop ≤ N → good t = true →
          t.start < r - 2 ^ j → t.stop ≤ r - 2 ^ j := by
        intro t htN htg htstart
        by_contra hgt
        push Not at hgt
        have ht_le_r : t.stop ≤ r := hnostr t htN htg (by omega)
        -- `r - 2^j` lies in both `t` and `s₀`, so `t` and `s₀` overlap!
        have hmem_s₀ : s₀.mem (r - 2 ^ j) :=
          (DyadicSegment.mem_iff s₀ _).mpr ⟨by omega, by omega⟩
        have hmem_t : t.mem (r - 2 ^ j) :=
          (DyadicSegment.mem_iff t _).mpr ⟨by omega, by omega⟩
        have hlam := DyadicSegment.laminar s₀ t
        rcases hlam with hdisj | hs₀_sub_t | ht_sub_s₀
        · exact hdisj (r - 2 ^ j) ⟨hmem_s₀, hmem_t⟩
        · -- `s₀ ⊆ t`, so `r - 1 ∈ s₀ ⊆ t` implies `t.stop = r` and `t.logLen > j`
          have hm1 : s₀.mem (r - 1) := (DyadicSegment.mem_iff s₀ _).mpr ⟨by omega, by omega⟩
          have ht_m1 : t.mem (r - 1) := hs₀_sub_t (r - 1) hm1
          have ht_stop_eq : t.stop = r := by
            have := ((DyadicSegment.mem_iff t _).mp ht_m1).2
            omega
          have ht_dvd : 2 ^ t.logLen ∣ r := by
            rw [← DyadicSegment.length_eq t, ← ht_stop_eq]
            exact t.length_dvd_stop
          have ht_le_val : t.logLen ≤ twoVal r := le_twoVal_of_two_pow_dvd r hr t.logLen ht_dvd
          have ht_gt_j : j < t.logLen := by
            have hle : t.start + 2 ^ t.logLen = r := by
              rw [← DyadicSegment.length_eq t, ← DyadicSegment.stop_eq_start_add_length, ht_stop_eq]
            have : 2 ^ j < 2 ^ t.logLen := by omega
            exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp this
          have ht_eq : t = ⟨r / 2 ^ t.logLen - 1, t.logLen⟩ := by
            have htb := step_segment_bounds hr ht_le_val
            ext
            · have hmul : t.offset * 2 ^ t.logLen = (r / 2 ^ t.logLen - 1) * 2 ^ t.logLen := by
                have h1 : t.start = r - 2 ^ t.logLen := by
                  have hstop := t.stop_eq_start_add_length
                  rw [DyadicSegment.length_eq] at hstop
                  omega
                rw [← DyadicSegment.start_eq t, h1, ← htb.1, DyadicSegment.start_eq]
              exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos t.logLen) hmul
            · rfl
          have hfalse := findBestLogLen_maximal good r (twoVal r) t.logLen ht_gt_j ht_le_val
          rw [← ht_eq, htg] at hfalse
          exact Bool.noConfusion hfalse
        · -- `t ⊆ s₀` contradicts `t.start < r - 2^j = s₀.start`
          have ht_m : t.mem t.start := (DyadicSegment.mem_iff t _).mpr ⟨le_rfl, t.start_lt_stop⟩
          have hs₀_m : s₀.mem t.start := ht_sub_s₀ t.start ht_m
          have := ((DyadicSegment.mem_iff s₀ _).mp hs₀_m).1
          omega
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact ⟨fun t htN htg hlt ↦ by rw [hbounds.1] at hlt ⊢; exact hnostr_start t htN htg hlt,
               fun t htN htg hlt ↦ by rw [hbounds.2] at hlt ⊢; exact hnostr t htN htg hlt⟩
      · exact ih (r - 2 ^ j) (by omega) (by omega) hnostr_start s hmem

/-- **Exact Optimality of Algorithm 1** (Section 3.3, line 711 & caption line 717):
for ANY `ErrPolyApprox` oracle `good` (with no monotonicity assumption!) whose singletons pass,
and ANY valid dyadic partition `P : DyadicPartition n` whose segments all pass `good`,
the partition produced by Algorithm 1 has at most as many segments as `P`:
`(optimalDyadicPartition good hsingle n).numSegments ≤ P.numSegments`. -/
public theorem optimalDyadicPartition_optimal (good : DyadicSegment → Bool)
    (hsingle : ∀ x : ℕ, good ⟨x, 0⟩ = true) {n : ℕ} (P : DyadicPartition n)
    (hPgood : ∀ i : Fin P.numSegments, good (P.seg i) = true) :
    (optimalDyadicPartition good hsingle n).numSegments ≤ P.numSegments := by
  let Q := optimalDyadicPartition good hsingle n
  have hnostr := optimalDyadicSegmentsAux_no_straddle good (2 ^ n) (2 ^ n) le_rfl
    (fun t htN _ _ ↦ htN)
  -- Map each segment `i` of `Q` to the segment of `P` containing `(Q.seg i).start`
  have hstart_lt : ∀ i : Fin Q.numSegments, (Q.seg i).start < 2 ^ n := fun i ↦
    lt_of_lt_of_le (Q.seg i).start_lt_stop (Q.stop_le i)
  let f : Fin Q.numSegments → Fin P.numSegments :=
    fun i ↦ P.segOf ⟨(Q.seg i).start, hstart_lt i⟩
  have hf_sub : ∀ i : Fin Q.numSegments, ∀ x : ℕ, (P.seg (f i)).mem x → (Q.seg i).mem x := by
    intro i x hx
    have hmem_start := (DyadicSegment.mem_iff (P.seg (f i)) _).mp
      (P.mem_segOf ⟨(Q.seg i).start, hstart_lt i⟩)
    dsimp only at hmem_start
    have hx' := (DyadicSegment.mem_iff (P.seg (f i)) x).mp hx
    have hqi_mem : Q.seg i ∈ optimalDyadicSegmentsAux good (2 ^ n) := List.getElem_mem i.isLt
    rcases hnostr (Q.seg i) hqi_mem with ⟨hns_start, hns_stop⟩
    have hfi_stop_le : (P.seg (f i)).stop ≤ 2 ^ n := P.stop_le (f i)
    have hfi_good : good (P.seg (f i)) = true := hPgood (f i)
    have hstart_ge : (Q.seg i).start ≤ (P.seg (f i)).start := by
      by_contra hlt
      push Not at hlt
      have := hns_start (P.seg (f i)) hfi_stop_le hfi_good hlt
      have := hmem_start.2
      omega
    have hstop_le : (P.seg (f i)).stop ≤ (Q.seg i).stop := by
      have hstart_lt_stop : (P.seg (f i)).start < (Q.seg i).stop :=
        lt_of_le_of_lt hmem_start.1 (Q.seg i).start_lt_stop
      exact hns_stop (P.seg (f i)) hfi_stop_le hfi_good hstart_lt_stop
    exact (DyadicSegment.mem_iff (Q.seg i) x).mpr
      ⟨le_trans hstart_ge hx'.1, lt_of_lt_of_le hx'.2 hstop_le⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hpt : (P.seg (f i)).mem (P.seg (f i)).start :=
      (DyadicSegment.mem_iff (P.seg (f i)) _).mpr ⟨le_rfl, (P.seg (f i)).start_lt_stop⟩
    have hmi : (Q.seg i).mem (P.seg (f i)).start := hf_sub i _ hpt
    have hmj : (Q.seg j).mem (P.seg (f i)).start := hf_sub j _ (hij ▸ hpt)
    exact Q.pairwise_disjoint i j hne _ ⟨hmi, hmj⟩
  simpa using Fintype.card_le_of_injective f hf_inj

end Papers.arxiv_2409_07332
