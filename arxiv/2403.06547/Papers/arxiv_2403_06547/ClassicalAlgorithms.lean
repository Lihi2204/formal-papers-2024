module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Barbay, "Fun Maximizing Search,
   (Non) Instance Optimality, and Video Games for Parrots", arXiv:2403.06547,
   https://arxiv.org/abs/2403.06547. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06547.Defs

/-!
# Classical CAT / Sorted-Search Algorithms (`arXiv:2403.06547`, Sections 1.2–1.3)

Formalization and exact frustration analysis of the three classical one-dimensional CAT algorithms
discussed in Sections 1.2–1.3 (and the excluded `LONG` Section 3.1) of `arXiv:2403.06547`:

* `sequentialSearchQ` (`main.tex:465, 556, 662-665`): probes `lo, lo + 1, ...` linearly until
  reaching the first negative test or `hi`.
* `binarySearchQ` (`main.tex:480, 558, 668-671`): tests `lo` first and then delegates to
  `Cslib.Query.lowerBoundQ (lo + 1) hi` (`CslibFrontier.Algorithms.Lean.Query.BinarySearch`).
* `doublingSearchQ` (`main.tex:506, 560-561, 675-678`): tests `lo`, gallops by powers of two via
  `gallopUpAux`, and delegates the bracketed interval to `Cslib.Query.lowerBoundQ`.

## Main results

* `isCorrectCAT_sequentialSearchQ`, `frustration_sequentialSearchQ_of_lt`,
  `one_le_negativeTests_of_isCorrectCAT`, `isNegativeInstanceOptimal_sequentialSearchQ`:
  exact frustration `⟨1, p - lo + 1⟩` on `lo ≤ p < hi` and 1-instance-optimality of Sequential
  Search for negative tests alone.
* `isCorrectCAT_binarySearchQ`, `negativeTests_binarySearchQ_le`, `totalTests_binarySearchQ_le`,
  `frustration_binarySearchQ_worstCase`: worst-case bounds `(⌈log₂ n⌉, 1 + ⌈log₂ n⌉)` for `n ≥ 2`
  and exact attainment `(k, 1 + k)` at `n = 2 ^ k`, `p = lo + 1`.
* `isCorrectCAT_doublingSearchQ`, `negativeTests_doublingSearchQ_le`,
  `totalTests_doublingSearchQ_le`, `frustration_doublingSearchQ_worstCase`:
  bounds `negative ≤ 1 + ⌊log₂(p - lo)⌋`, `total ≤ 1 + 2 ⌈log₂(p - lo + 1)⌉`, and exact
  worst-case attainment `(1 + k, 3 + 2 k)` at `p = lo + 2 ^ k + 1`.
-/

public section

namespace Papers.arxiv_2403_06547

open Cslib
open Cslib.FreeM
open Cslib.Query

/-! ### Auxiliary Logarithm Lemmas -/

/-- For `m ≥ 2`, `Nat.log 2 (m - 1) + 1 = Nat.clog 2 m`. -/
theorem log_two_pred_add_one_eq_clog {m : ℕ} (hm : 2 ≤ m) :
    Nat.log 2 (m - 1) + 1 = Nat.clog 2 m := by
  have hm1 : 0 < m - 1 := by omega
  apply le_antisymm
  · rw [← Nat.lt_iff_add_one_le]
    have hpow : 2 ^ Nat.log 2 (m - 1) ≤ m - 1 := Nat.pow_log_le_self 2 hm1.ne'
    have hlt : 2 ^ Nat.log 2 (m - 1) < m := by omega
    exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hlt
  · rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    have hlt : m - 1 < 2 ^ (Nat.log 2 (m - 1) + 1) := Nat.lt_pow_succ_log_self (by decide) (m - 1)
    omega

/-- For `k ≥ 1`, `Nat.log 2 (2 ^ k - 1) + 1 = k`. -/
theorem log_two_pow_sub_one_add_one {k : ℕ} (hk : 1 ≤ k) :
    Nat.log 2 (2 ^ k - 1) + 1 = k := by
  have h2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  rw [log_two_pred_add_one_eq_clog h2, Nat.clog_pow 2 k (by decide)]

/-! ### Sequential Search (`main.tex:465, 556, 662-665`) -/

/-- Sequential Search on `[lo, hi)`: probes `lo, lo + 1, ...` until receiving a negative (`false`)
answer or exhausting `[lo, hi)`. -/
def sequentialSearchQ (lo hi : ℕ) : FreeM ProbeQuery ℕ :=
  if _ : lo < hi then do
    let b ← ProbeQuery.ask lo
    if b then sequentialSearchQ (lo + 1) hi else pure lo
  else
    pure lo
termination_by hi - lo
decreasing_by omega

/-- `sequentialSearchQ lo hi` queries only inside `[lo, hi)`. -/
theorem queriesWithin_sequentialSearchQ (lo hi : ℕ) :
    QueriesWithin lo hi (sequentialSearchQ lo hi) := by
  fun_induction sequentialSearchQ lo hi with
  | case1 lo hlt ih =>
    apply queriesWithin_bind (queriesWithin_ask le_rfl hlt)
    intro b
    cases b
    · exact queriesWithin_pure lo hi lo
    · exact ih.mono (by omega) le_rfl
  | case2 lo hle =>
    exact queriesWithin_pure lo hi lo

/-- `sequentialSearchQ lo hi` returns `p` for every `lo ≤ p ≤ hi`. -/
theorem eval_sequentialSearchQ {lo hi p : ℕ} (hlp : lo ≤ p) (hph : p ≤ hi) :
    (sequentialSearchQ lo hi).eval (thresholdOracle p) = p := by
  fun_induction sequentialSearchQ lo hi with
  | case1 lo hlt ih =>
    simp only [eval_bind, ProbeQuery.eval_ask, thresholdOracle_probe]
    by_cases hltp : lo < p
    · simp only [(thresholdPred_eq_true_iff p lo).mpr hltp, ↓reduceIte]
      exact ih (by omega)
    · simp only [(thresholdPred_eq_false_iff p lo).mpr (by omega), Bool.false_eq_true, ↓reduceIte,
        eval_pure]
      omega
  | case2 lo hle =>
    simp only [eval_pure]
    omega

/-- `sequentialSearchQ lo hi` is a correct CAT algorithm on `[lo, hi)`. -/
theorem isCorrectCAT_sequentialSearchQ (lo hi : ℕ) :
    IsCorrectCAT (sequentialSearchQ lo hi) lo hi :=
  (isCorrectCAT_iff _ _ _).mpr fun _ hlp hph ↦ eval_sequentialSearchQ hlp hph

/-- For `lo ≤ p < hi`, `sequentialSearchQ lo hi` makes exactly `1` negative test. -/
theorem negativeTests_sequentialSearchQ_of_lt {lo hi p : ℕ} (hlp : lo ≤ p) (hph : p < hi) :
    negativeTests (sequentialSearchQ lo hi) (thresholdOracle p) = 1 := by
  fun_induction sequentialSearchQ lo hi with
  | case1 lo hlt ih =>
    simp only [negativeTests_bind, negativeTests_ask, ProbeQuery.eval_ask, thresholdOracle_probe]
    by_cases hltp : lo < p
    · simp only [(thresholdPred_eq_true_iff p lo).mpr hltp, ↓reduceIte, zero_add]
      exact ih (by omega)
    · simp only [(thresholdPred_eq_false_iff p lo).mpr (by omega), Bool.false_eq_true, ↓reduceIte,
        negativeTests_pure, add_zero]
  | case2 lo hle =>
    omega

/-- For `lo ≤ p < hi`, `sequentialSearchQ lo hi` makes `p - lo + 1` total tests
(`p - lo` positive tests followed by `1` negative test at `p`). -/
theorem totalTests_sequentialSearchQ_of_lt {lo hi p : ℕ} (hlp : lo ≤ p) (hph : p < hi) :
    totalTests (sequentialSearchQ lo hi) (thresholdOracle p) = p - lo + 1 := by
  fun_induction sequentialSearchQ lo hi with
  | case1 lo hlt ih =>
    simp only [totalTests_bind, totalTests_ask, ProbeQuery.eval_ask, thresholdOracle_probe]
    by_cases hltp : lo < p
    · simp only [(thresholdPred_eq_true_iff p lo).mpr hltp, ↓reduceIte]
      have hsub := ih (by omega)
      omega
    · simp only [(thresholdPred_eq_false_iff p lo).mpr (by omega), Bool.false_eq_true, ↓reduceIte,
        totalTests_pure, add_zero]
      omega
  | case2 lo hle =>
    omega

/-- For `lo ≤ p < hi`, `sequentialSearchQ lo hi` makes `p - lo` positive tests. -/
theorem positiveTests_sequentialSearchQ_of_lt {lo hi p : ℕ} (hlp : lo ≤ p) (hph : p < hi) :
    positiveTests (sequentialSearchQ lo hi) (thresholdOracle p) = p - lo := by
  have hsum := positiveTests_add_negativeTests (sequentialSearchQ lo hi) (thresholdOracle p)
  rw [negativeTests_sequentialSearchQ_of_lt hlp hph, totalTests_sequentialSearchQ_of_lt hlp hph]
    at hsum
  omega

/-- Exact frustration of `sequentialSearchQ lo hi` for `lo ≤ p < hi`: `⟨1, p - lo + 1⟩`
(`main.tex:556`). -/
theorem frustration_sequentialSearchQ_of_lt {lo hi p : ℕ} (hlp : lo ≤ p) (hph : p < hi) :
    frustration (sequentialSearchQ lo hi) (thresholdOracle p) = ⟨1, p - lo + 1⟩ := by
  ext
  · rw [frustration_negative]
    exact negativeTests_sequentialSearchQ_of_lt hlp hph
  · rw [frustration_total]
    exact totalTests_sequentialSearchQ_of_lt hlp hph

/-- When `p = hi` (all items in `[lo, hi)` are known), `sequentialSearchQ lo hi` makes `0`
negative tests. -/
theorem negativeTests_sequentialSearchQ_eq_hi {lo hi : ℕ} (hle : lo ≤ hi) :
    negativeTests (sequentialSearchQ lo hi) (thresholdOracle hi) = 0 := by
  fun_induction sequentialSearchQ lo hi with
  | case1 lo hlt ih =>
    simp only [negativeTests_bind, negativeTests_ask, ProbeQuery.eval_ask, thresholdOracle_probe,
      (thresholdPred_eq_true_iff hi lo).mpr hlt, ↓reduceIte, zero_add]
    exact ih (by omega)
  | case2 lo hle' =>
    simp

/-- When `p = hi`, `sequentialSearchQ lo hi` makes `hi - lo` total tests. -/
theorem totalTests_sequentialSearchQ_eq_hi {lo hi : ℕ} (hle : lo ≤ hi) :
    totalTests (sequentialSearchQ lo hi) (thresholdOracle hi) = hi - lo := by
  fun_induction sequentialSearchQ lo hi with
  | case1 lo hlt ih =>
    simp only [totalTests_bind, totalTests_ask, ProbeQuery.eval_ask, thresholdOracle_probe,
      (thresholdPred_eq_true_iff hi lo).mpr hlt, ↓reduceIte]
    have hsub := ih (by omega)
    omega
  | case2 lo hle' =>
    simp; omega

/-- If a `FreeM ProbeQuery` program makes zero negative tests on `thresholdOracle p`, then it
cannot distinguish `thresholdOracle p` from `thresholdOracle (p + 1)`. -/
private theorem eval_eq_succ_of_negativeTests_eq_zero {α : Type} (A : FreeM ProbeQuery α) (p : ℕ)
    (h0 : negativeTests A (thresholdOracle p) = 0) :
    A.eval (thresholdOracle (p + 1)) = A.eval (thresholdOracle p) := by
  induction A with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | probe m =>
      change negativeTests (FreeM.lift (ProbeQuery.probe m) >>= cont) (thresholdOracle p) = 0 at h0
      rw [negativeTests_liftBind, thresholdOracle_probe] at h0
      have htrue : thresholdPred p m = true := by
        by_contra hf
        simp only [Bool.not_eq_true] at hf
        simp [hf] at h0
      have hm_lt : m < p := (thresholdPred_eq_true_iff p m).mp htrue
      have htrue' : thresholdPred (p + 1) m = true :=
        (thresholdPred_eq_true_iff (p + 1) m).mpr (by omega)
      have hsub : negativeTests (cont true) (thresholdOracle p) = 0 := by
        rw [htrue] at h0
        simpa using h0
      change (cont (thresholdPred (p + 1) m)).eval (thresholdOracle (p + 1)) =
        (cont (thresholdPred p m)).eval (thresholdOracle p)
      rw [htrue', htrue]
      exact ih true hsub

/-- Every correct CAT algorithm on `[lo, hi)` makes at least `1` negative test on every
strictly interior threshold `lo ≤ p < hi`. -/
theorem one_le_negativeTests_of_isCorrectCAT {A : FreeM ProbeQuery ℕ} {lo hi p : ℕ}
    (hA : IsCorrectCAT A lo hi) (hlp : lo ≤ p) (hph : p < hi) :
    1 ≤ negativeTests A (thresholdOracle p) := by
  rw [isCorrectCAT_iff] at hA
  by_contra hlt
  have h0 : negativeTests A (thresholdOracle p) = 0 := by omega
  have heq := eval_eq_succ_of_negativeTests_eq_zero A p h0
  rw [hA (p + 1) (by omega) (by omega), hA p hlp (by omega)] at heq
  omega

/-- Sharpness result: for negative tests alone (ignoring total tests), `sequentialSearchQ` is
`1`-instance-optimal (`main.tex:556, 767`). -/
theorem isNegativeInstanceOptimal_sequentialSearchQ :
    IsNegativeInstanceOptimal (fun n ↦ sequentialSearchQ 0 n) := by
  rw [isNegativeInstanceOptimal_iff]
  refine ⟨fun n ↦ isCorrectCAT_sequentialSearchQ 0 n, 1, 0, fun n p hp B hB ↦ ?_⟩
  simp only [one_mul, add_zero]
  rcases eq_or_lt_of_le hp with rfl | hlt
  · rw [negativeTests_sequentialSearchQ_eq_hi (Nat.zero_le p)]
    exact Nat.zero_le _
  · rw [negativeTests_sequentialSearchQ_of_lt (Nat.zero_le p) hlt]
    exact one_le_negativeTests_of_isCorrectCAT hB (Nat.zero_le p) hlt

/-! ### Binary Search via `Cslib.Query.lowerBoundQ` (`main.tex:480, 558, 668-671`) -/

/-- `Cslib.Query.lowerBoundQ lo hi` queries only inside `[lo, hi)`. -/
theorem queriesWithin_lowerBoundQ (lo hi : ℕ) :
    QueriesWithin lo hi (lowerBoundQ lo hi) := by
  unfold lowerBoundQ
  fun_induction lowerBoundBy ProbeQuery.ask lo hi with
  | case1 lo hi hlt ihR ihL =>
    apply queriesWithin_bind (queriesWithin_ask (by omega) (by omega))
    intro b
    cases b
    · exact ihL.mono le_rfl (by omega)
    · exact ihR.mono (by omega) le_rfl
  | case2 lo hi hle =>
    exact queriesWithin_pure lo hi lo

/-- `Cslib.Query.lowerBoundQ lo hi` returns `p` on `thresholdOracle p` for every `lo ≤ p ≤ hi`. -/
theorem eval_lowerBoundQ_thresholdOracle {lo hi p : ℕ} (hlp : lo ≤ p) (hph : p ≤ hi) :
    (lowerBoundQ lo hi).eval (thresholdOracle p) = p := by
  rw [eval_lowerBoundQ]
  have hspec :=
    Cslib.Algorithms.Lean.lowerBound_spec (thresholdPred p) (thresholdPred_antitone p lo hi)
  set r := Cslib.Algorithms.Lean.lowerBound (thresholdPred p) lo hi
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hfalse := hspec.2.2.2 r le_rfl (lt_of_lt_of_le hlt hph)
    have htrue := (thresholdPred_eq_true_iff p r).mpr hlt
    simp [hfalse] at htrue
  · have htrue := hspec.2.2.1 p hlp hgt
    have hfalse := (thresholdPred_eq_false_iff p p).mpr le_rfl
    simp [hfalse] at htrue

/-- Exact worst-case negative query count for `lowerBoundQ lo (lo + (2 ^ k - 1))` when `p = lo`:
every midpoint fails, producing exactly `k` negative tests. -/
theorem negativeTests_lowerBoundQ_pow_sub_one (lo k : ℕ) :
    negativeTests (lowerBoundQ lo (lo + (2 ^ k - 1))) (thresholdOracle lo) = k := by
  induction k with
  | zero =>
    unfold lowerBoundQ
    rw [lowerBoundBy, dite_eq_right (by omega)]
    exact negativeTests_pure lo (thresholdOracle lo)
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hlt : lo < lo + (2 ^ (k + 1) - 1) := by rw [pow_succ]; omega
    have hmid : (lo + (lo + (2 ^ (k + 1) - 1))) / 2 = lo + (2 ^ k - 1) := by
      rw [pow_succ]; omega
    unfold lowerBoundQ
    rw [lowerBoundBy, dite_eq_left hlt, hmid]
    simp only [negativeTests_bind, negativeTests_ask, ProbeQuery.eval_ask, thresholdOracle_probe,
      (thresholdPred_eq_false_iff lo (lo + (2 ^ k - 1))).mpr (by omega), Bool.false_eq_true,
      ↓reduceIte]
    change 1 + negativeTests (lowerBoundQ lo (lo + (2 ^ k - 1))) (thresholdOracle lo) = k + 1
    rw [ih]
    omega

/-- Exact worst-case total query count for `lowerBoundQ lo (lo + (2 ^ k - 1))` when `p = lo`. -/
theorem totalTests_lowerBoundQ_pow_sub_one (lo k : ℕ) :
    totalTests (lowerBoundQ lo (lo + (2 ^ k - 1))) (thresholdOracle lo) = k := by
  induction k with
  | zero =>
    unfold lowerBoundQ
    rw [lowerBoundBy, dite_eq_right (by omega)]
    exact totalTests_pure lo (thresholdOracle lo)
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hlt : lo < lo + (2 ^ (k + 1) - 1) := by rw [pow_succ]; omega
    have hmid : (lo + (lo + (2 ^ (k + 1) - 1))) / 2 = lo + (2 ^ k - 1) := by
      rw [pow_succ]; omega
    unfold lowerBoundQ
    rw [lowerBoundBy, dite_eq_left hlt, hmid]
    simp only [totalTests_bind, totalTests_ask, ProbeQuery.eval_ask, thresholdOracle_probe,
      (thresholdPred_eq_false_iff lo (lo + (2 ^ k - 1))).mpr (by omega), Bool.false_eq_true,
      ↓reduceIte]
    change 1 + totalTests (lowerBoundQ lo (lo + (2 ^ k - 1))) (thresholdOracle lo) = k + 1
    rw [ih]
    omega

/-- Binary Search as described in `main.tex:480`: tests the lowest index `lo` first (returning `lo`
if it fails), and otherwise invokes `Cslib.Query.lowerBoundQ (lo + 1) hi`. -/
def binarySearchQ (lo hi : ℕ) : FreeM ProbeQuery ℕ :=
  if lo < hi then do
    let b ← ProbeQuery.ask lo
    if b then lowerBoundQ (lo + 1) hi else pure lo
  else
    pure lo

/-- `binarySearchQ lo hi` queries only inside `[lo, hi)`. -/
theorem queriesWithin_binarySearchQ (lo hi : ℕ) :
    QueriesWithin lo hi (binarySearchQ lo hi) := by
  unfold binarySearchQ
  split_ifs with hlt
  · apply queriesWithin_bind (queriesWithin_ask le_rfl hlt)
    intro b
    cases b
    · exact queriesWithin_pure lo hi lo
    · exact (queriesWithin_lowerBoundQ (lo + 1) hi).mono (by omega) le_rfl
  · exact queriesWithin_pure lo hi lo

/-- `binarySearchQ lo hi` returns `p` for every `lo ≤ p ≤ hi`. -/
theorem eval_binarySearchQ {lo hi p : ℕ} (hlp : lo ≤ p) (hph : p ≤ hi) :
    (binarySearchQ lo hi).eval (thresholdOracle p) = p := by
  unfold binarySearchQ
  split_ifs with hlt
  · simp only [eval_bind, ProbeQuery.eval_ask, thresholdOracle_probe]
    by_cases hltp : lo < p
    · simp only [(thresholdPred_eq_true_iff p lo).mpr hltp, ↓reduceIte]
      exact eval_lowerBoundQ_thresholdOracle (by omega) hph
    · simp only [(thresholdPred_eq_false_iff p lo).mpr (by omega), Bool.false_eq_true, ↓reduceIte,
        eval_pure]
      omega
  · simp only [eval_pure]; omega

/-- `binarySearchQ lo hi` is a correct CAT algorithm on `[lo, hi)`. -/
theorem isCorrectCAT_binarySearchQ (lo hi : ℕ) :
    IsCorrectCAT (binarySearchQ lo hi) lo hi :=
  (isCorrectCAT_iff _ _ _).mpr fun _ hlp hph ↦ eval_binarySearchQ hlp hph

/-- Upper bound on total tests of `binarySearchQ`: at most `1 + ⌈log₂(hi - lo)⌉` for `hi - lo ≥ 2`
(`main.tex:558, 668-671`), using `Cslib.Query.countQueries_lowerBoundQ_le`. -/
theorem totalTests_binarySearchQ_le {lo hi p : ℕ} (hn : 2 ≤ hi - lo) :
    totalTests (binarySearchQ lo hi) (thresholdOracle p) ≤ 1 + Nat.clog 2 (hi - lo) := by
  unfold binarySearchQ
  have hlt : lo < hi := by omega
  simp only [hlt, ↓reduceIte, totalTests_bind, totalTests_ask, ProbeQuery.eval_ask,
    thresholdOracle_probe]
  by_cases hltp : lo < p
  · simp only [(thresholdPred_eq_true_iff p lo).mpr hltp, ↓reduceIte]
    have hlb : totalTests (lowerBoundQ (lo + 1) hi) (thresholdOracle p) ≤
        Nat.log 2 (hi - (lo + 1)) + 1 := by
      rw [totalTests_eq_countQueries]
      exact countQueries_lowerBoundQ_le (thresholdOracle p) (lo + 1) hi
    have hsub : hi - (lo + 1) = hi - lo - 1 := by omega
    rw [hsub, log_two_pred_add_one_eq_clog hn] at hlb
    omega
  · simp only [(thresholdPred_eq_false_iff p lo).mpr (by omega), Bool.false_eq_true, ↓reduceIte,
      totalTests_pure, add_zero]
    omega

/-- Upper bound on negative tests of `binarySearchQ`: at most `⌈log₂(hi - lo)⌉` for `hi - lo ≥ 2`
(`main.tex:558, 668-671`). -/
theorem negativeTests_binarySearchQ_le {lo hi p : ℕ} (hn : 2 ≤ hi - lo) :
    negativeTests (binarySearchQ lo hi) (thresholdOracle p) ≤ Nat.clog 2 (hi - lo) := by
  unfold binarySearchQ
  have hlt : lo < hi := by omega
  simp only [hlt, ↓reduceIte, negativeTests_bind, negativeTests_ask, ProbeQuery.eval_ask,
    thresholdOracle_probe]
  by_cases hltp : lo < p
  · simp only [(thresholdPred_eq_true_iff p lo).mpr hltp, ↓reduceIte, zero_add]
    have hneg_le : negativeTests (lowerBoundQ (lo + 1) hi) (thresholdOracle p) ≤
        totalTests (lowerBoundQ (lo + 1) hi) (thresholdOracle p) :=
      negativeTests_le_totalTests _ _
    have hlb : totalTests (lowerBoundQ (lo + 1) hi) (thresholdOracle p) ≤
        Nat.log 2 (hi - (lo + 1)) + 1 := by
      rw [totalTests_eq_countQueries]
      exact countQueries_lowerBoundQ_le (thresholdOracle p) (lo + 1) hi
    have hsub : hi - (lo + 1) = hi - lo - 1 := by omega
    rw [hsub, log_two_pred_add_one_eq_clog hn] at hlb
    omega
  · simp only [(thresholdPred_eq_false_iff p lo).mpr (by omega), Bool.false_eq_true, ↓reduceIte,
      negativeTests_pure, add_zero]
    have hpos : 0 < Nat.clog 2 (hi - lo) := by
      rw [Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
      omega
    omega

/-- Exact worst-case frustration of `binarySearchQ` on a domain of size `n = 2 ^ k` (`k ≥ 1`):
at threshold `p = lo + 1`, `frustration = ⟨k, 1 + k⟩ = ⟨log₂ n, 1 + log₂ n⟩`
(`main.tex:558, 668-671`). -/
theorem frustration_binarySearchQ_worstCase (lo : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    frustration (binarySearchQ lo (lo + 2 ^ k)) (thresholdOracle (lo + 1)) = ⟨k, 1 + k⟩ := by
  have hpow : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hlt : lo < lo + 2 ^ k := by omega
  have heq_hi : lo + 2 ^ k = (lo + 1) + (2 ^ k - 1) := by omega
  ext
  · rw [frustration_negative]
    unfold binarySearchQ
    simp only [hlt, ↓reduceIte, negativeTests_bind, negativeTests_ask, ProbeQuery.eval_ask,
      thresholdOracle_probe, (thresholdPred_eq_true_iff (lo + 1) lo).mpr (by omega), ↓reduceIte,
      zero_add]
    rw [heq_hi]
    exact negativeTests_lowerBoundQ_pow_sub_one (lo + 1) k
  · rw [frustration_total]
    unfold binarySearchQ
    simp only [hlt, ↓reduceIte, totalTests_bind, totalTests_ask, ProbeQuery.eval_ask,
      thresholdOracle_probe, (thresholdPred_eq_true_iff (lo + 1) lo).mpr (by omega), ↓reduceIte]
    rw [heq_hi, totalTests_lowerBoundQ_pow_sub_one (lo + 1) k]

/-! ### Bounded Upward Gallop and Doubling Search (`main.tex:506, 560-561, 675-678`) -/

/-- Bounded upward gallop from a known index `base` inside `[base, hi)`: probes
`base + step, base + 2 * step, ...` while `< hi` until hitting a negative test or `hi`,
returning `(l', r')` with `l'` known and `r'` either negative or `hi`. -/
def gallopUpAux (base hi prev step : ℕ) (hstep : 0 < step) : FreeM ProbeQuery (ℕ × ℕ) :=
  if _ : base + step < hi then do
    let b ← ProbeQuery.ask (base + step)
    if b then
      gallopUpAux base hi step (2 * step) (by omega)
    else
      pure (base + prev, base + step)
  else
    pure (base + prev, hi)
termination_by hi - (base + step)
decreasing_by omega

/-- `gallopUpAux base hi prev step` queries only inside `[base, hi)`. -/
theorem queriesWithin_gallopUpAux (base hi prev step : ℕ) (hstep : 0 < step) :
    QueriesWithin base hi (gallopUpAux base hi prev step hstep) := by
  fun_induction gallopUpAux base hi prev step hstep with
  | case1 prev step hstep hlt ih =>
    apply queriesWithin_bind (queriesWithin_ask (by omega) hlt)
    intro b
    cases b
    · exact queriesWithin_pure base hi _
    · exact ih
  | case2 =>
    exact queriesWithin_pure base hi _

/-- Any continuation `f (l', r')` that queries within `[base, hi)` whenever `base ≤ l'` and
`r' ≤ hi` composes with `gallopUpAux base hi prev step` inside `[base, hi)`. -/
theorem queriesWithin_gallopUpAux_bind {α : Type} (base hi prev step : ℕ) (hstep : 0 < step)
    (f : ℕ × ℕ → FreeM ProbeQuery α)
    (hf : ∀ l' r', base ≤ l' → r' ≤ hi → QueriesWithin base hi (f (l', r'))) :
    QueriesWithin base hi (gallopUpAux base hi prev step hstep >>= f) := by
  fun_induction gallopUpAux base hi prev step hstep with
  | case1 prev step hstep hlt ih =>
    rw [bind_assoc]
    apply queriesWithin_bind (queriesWithin_ask (by omega) hlt)
    intro b
    cases b
    · simpa using hf (base + prev) (base + step) (by omega) (by omega)
    · exact ih
  | case2 prev step hstep hle =>
    simpa using hf (base + prev) hi (by omega) le_rfl

/-- Bracket invariant of `gallopUpAux` tracking `prev ≤ step`: if `base + prev < p ≤ hi`, the
returned pair `(l', r')` satisfies `base + prev ≤ l' < p ≤ r' ≤ hi`, and strictly shrinks
`(base, hi)` whenever `base + 1 < hi` and `step = 1`. -/
theorem eval_gallopUpAux_bounds {base hi prev step p : ℕ} (hstep : 0 < step)
    (hpst : prev ≤ step) (hprev : base + prev < p) (hph : p ≤ hi) :
    let res := (gallopUpAux base hi prev step hstep).eval (thresholdOracle p)
    base + prev ≤ res.1 ∧ res.1 < p ∧ p ≤ res.2 ∧ res.2 ≤ hi ∧
      (base + 1 < hi → step = 1 ∨ 0 < prev → res.2 - res.1 < hi - base) := by
  fun_induction gallopUpAux base hi prev step hstep with
  | case1 prev step hstep hlt ih =>
    simp only [eval_bind, ProbeQuery.eval_ask, thresholdOracle_probe]
    by_cases hltp : base + step < p
    · simp only [(thresholdPred_eq_true_iff p (base + step)).mpr hltp, ↓reduceIte]
      have hres := ih (by omega) hltp
      refine ⟨by omega, hres.2.1, hres.2.2.1, hres.2.2.2.1, fun _ _ ↦ by omega⟩
    · simp only [(thresholdPred_eq_false_iff p (base + step)).mpr (by omega), Bool.false_eq_true,
        ↓reduceIte, eval_pure]
      refine ⟨le_rfl, hprev, by omega, by omega, fun _ _ ↦ by omega⟩
  | case2 prev step hstep hle =>
    simp only [eval_pure]
    refine ⟨le_rfl, hprev, hph, le_rfl, fun h1 hcond ↦ ?_⟩
    rcases hcond with rfl | hpos
    · omega
    · omega

/-- For every oracle, if `base + 1 < hi` and `step = 1` (or `prev > 0`), `gallopUpAux` strictly
shrinks the interval width `r' - l' < hi - base`. -/
theorem gallopUpAux_shrink_any (base hi prev step : ℕ) (hstep : 0 < step)
    (oracle : {ι : Type} → ProbeQuery ι → ι) (h1 : base + 1 < hi)
    (hcond : step = 1 ∨ 0 < prev) :
    let res := (gallopUpAux base hi prev step hstep).eval oracle
    res.2 - res.1 < hi - base := by
  fun_induction gallopUpAux base hi prev step hstep with
  | case1 prev step hstep hlt ih =>
    simp only [eval_bind, ProbeQuery.eval_ask]
    by_cases hb : oracle (.probe (base + step)) = true
    · simp only [hb, ↓reduceIte]
      exact ih (Or.inr hstep)
    · rw [Bool.not_eq_true] at hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte, eval_pure]
      omega
  | case2 prev step hstep hle =>
    simp only [eval_pure]
    rcases hcond with rfl | hpos
    · omega
    · omega

/-- `gallopUpAux` makes at most `1` negative test. -/
theorem negativeTests_gallopUpAux_le_one (base hi prev step p : ℕ) (hstep : 0 < step) :
    negativeTests (gallopUpAux base hi prev step hstep) (thresholdOracle p) ≤ 1 := by
  fun_induction gallopUpAux base hi prev step hstep with
  | case1 prev step hstep hlt ih =>
    simp only [negativeTests_bind, negativeTests_ask, ProbeQuery.eval_ask, thresholdOracle_probe]
    by_cases hltp : base + step < p
    · simp only [(thresholdPred_eq_true_iff p (base + step)).mpr hltp, ↓reduceIte, zero_add]
      exact ih
    · simp only [(thresholdPred_eq_false_iff p (base + step)).mpr (by omega), Bool.false_eq_true,
        ↓reduceIte, negativeTests_pure, add_zero, le_refl]
  | case2 =>
    simp

/-- Exact behavior of `gallopUpAux` starting at `step = 2 ^ j` given `m` positive steps before
`base + 2 ^ (j + m) ≥ p`. -/
private theorem gallopUpAux_pow_spec (base hi : ℕ) :
    ∀ (m j prev p : ℕ),
      base + prev < p → p ≤ hi →
      (∀ t, t < m → base + 2 ^ (j + t) < p) →
      p ≤ base + 2 ^ (j + m) →
      let prog := gallopUpAux base hi prev (2 ^ j) (Nat.two_pow_pos j)
      let res := prog.eval (thresholdOracle p)
      res.1 = (if m = 0 then base + prev else base + 2 ^ (j + m - 1)) ∧
      res.2 = min (base + 2 ^ (j + m)) hi ∧
      positiveTests prog (thresholdOracle p) = m ∧
      negativeTests prog (thresholdOracle p) = (if base + 2 ^ (j + m) < hi then 1 else 0) := by
  intro m
  induction m with
  | zero =>
    intro j prev p hprev hph _ hle
    simp only [add_zero] at hle ⊢
    rw [gallopUpAux]
    split_ifs with hlt
    · simp only [eval_bind, positiveTests_bind, negativeTests_bind, ProbeQuery.eval_ask,
        positiveTests_ask, negativeTests_ask, thresholdOracle_probe,
        (thresholdPred_eq_false_iff p (base + 2 ^ j)).mpr hle, Bool.false_eq_true, ↓reduceIte,
        eval_pure, positiveTests_pure, negativeTests_pure, add_zero]
      exact ⟨trivial, by omega, trivial, trivial⟩
    · simp only [eval_pure, positiveTests_pure, negativeTests_pure]
      exact ⟨trivial, by omega, trivial, trivial⟩
  | succ m ih =>
    intro j prev p hprev hph hlt_all hle
    have h0 : base + 2 ^ j < p := by simpa using hlt_all 0 (Nat.zero_lt_succ m)
    have hlt_hi : base + 2 ^ j < hi := lt_of_lt_of_le h0 hph
    rw [gallopUpAux, dite_eq_left hlt_hi]
    simp only [eval_bind, positiveTests_bind, negativeTests_bind, ProbeQuery.eval_ask,
      positiveTests_ask, negativeTests_ask, thresholdOracle_probe,
      (thresholdPred_eq_true_iff p (base + 2 ^ j)).mpr h0, ↓reduceIte, zero_add]
    have h2pow : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ, mul_comm]
    have hcast : gallopUpAux base hi (2 ^ j) (2 * 2 ^ j) (by positivity) =
        gallopUpAux base hi (2 ^ j) (2 ^ (j + 1)) (Nat.two_pow_pos (j + 1)) := by
      congr 1
    rw [hcast]
    have hlt_all' : ∀ t, t < m → base + 2 ^ (j + 1 + t) < p := by
      intro t ht
      have := hlt_all (t + 1) (by omega)
      rwa [show j + (t + 1) = j + 1 + t by omega] at this
    have hle' : p ≤ base + 2 ^ (j + 1 + m) := by
      rwa [show j + 1 + m = j + (m + 1) by omega]
    obtain ⟨h1, h2, hpos, hneg⟩ := ih (j + 1) (2 ^ j) p h0 hph hlt_all' hle'
    have hj : j + 1 + m = j + (m + 1) := by omega
    rw [hj] at h2 hneg
    refine ⟨?_, h2, by omega, hneg⟩
    rw [h1]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      congr 2
      omega

/-- Exact specification of an initial upward gallop `gallopUpAux base hi 0 1` when
`base < p ≤ hi`, parameterized by `c = Nat.clog 2 (p - base)`. -/
theorem gallopUpAux_exact {base hi p : ℕ} (hbp : base < p) (hph : p ≤ hi) :
    let c := Nat.clog 2 (p - base)
    let prog := gallopUpAux base hi 0 1 (by omega)
    let res := prog.eval (thresholdOracle p)
    res.1 = (if c = 0 then base else base + 2 ^ (c - 1)) ∧
    res.2 = min (base + 2 ^ c) hi ∧
    positiveTests prog (thresholdOracle p) = c ∧
    negativeTests prog (thresholdOracle p) = (if base + 2 ^ c < hi then 1 else 0) := by
  set c := Nat.clog 2 (p - base)
  have hle : p ≤ base + 2 ^ c := by
    have : p - base ≤ 2 ^ c := Nat.le_pow_clog (by decide : 1 < 2) (p - base)
    omega
  have hlt_all : ∀ t, t < c → base + 2 ^ (0 + t) < p := by
    intro t ht
    simp only [zero_add]
    have : 2 ^ t < p - base := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp ht
    omega
  have h := gallopUpAux_pow_spec base hi c 0 0 p (by omega) hph hlt_all (by simpa using hle)
  simpa only [zero_add, pow_zero, add_zero] using h

/-- Doubling Search (Bentley–Yao, `main.tex:506, 560-561, 675-678`): tests `lo`, gallops upward
by powers of two via `gallopUpAux`, and finishes with `Cslib.Query.lowerBoundQ`. -/
def doublingSearchQ (lo hi : ℕ) : FreeM ProbeQuery ℕ :=
  if lo < hi then do
    let b ← ProbeQuery.ask lo
    if b then do
      let lr ← gallopUpAux lo hi 0 1 (by omega)
      lowerBoundQ (lr.1 + 1) lr.2
    else
      pure lo
  else
    pure lo

/-- `doublingSearchQ lo hi` queries only inside `[lo, hi)`. -/
theorem queriesWithin_doublingSearchQ (lo hi : ℕ) :
    QueriesWithin lo hi (doublingSearchQ lo hi) := by
  unfold doublingSearchQ
  split_ifs with hlt
  · apply queriesWithin_bind (queriesWithin_ask le_rfl hlt)
    intro b
    cases b
    · exact queriesWithin_pure lo hi lo
    · exact queriesWithin_gallopUpAux_bind lo hi 0 1 (by omega)
        (fun lr ↦ lowerBoundQ (lr.1 + 1) lr.2)
        (fun l' r' hl' hr' ↦ (queriesWithin_lowerBoundQ (l' + 1) r').mono (by omega) hr')
  · exact queriesWithin_pure lo hi lo

/-- `doublingSearchQ lo hi` returns `p` for every `lo ≤ p ≤ hi`. -/
theorem eval_doublingSearchQ {lo hi p : ℕ} (hlp : lo ≤ p) (hph : p ≤ hi) :
    (doublingSearchQ lo hi).eval (thresholdOracle p) = p := by
  unfold doublingSearchQ
  split_ifs with hlt
  · simp only [eval_bind, ProbeQuery.eval_ask, thresholdOracle_probe]
    by_cases hltp : lo < p
    · simp only [(thresholdPred_eq_true_iff p lo).mpr hltp, ↓reduceIte, eval_bind]
      have hspec := eval_gallopUpAux_bounds (base := lo) (hi := hi) (prev := 0) (step := 1)
        (p := p) (by omega) (by omega) (by omega) hph
      exact eval_lowerBoundQ_thresholdOracle (by omega) hspec.2.2.1
    · simp only [(thresholdPred_eq_false_iff p lo).mpr (by omega), Bool.false_eq_true, ↓reduceIte,
        eval_pure]
      omega
  · simp only [eval_pure]; omega

/-- `doublingSearchQ lo hi` is a correct CAT algorithm on `[lo, hi)`. -/
theorem isCorrectCAT_doublingSearchQ (lo hi : ℕ) :
    IsCorrectCAT (doublingSearchQ lo hi) lo hi :=
  (isCorrectCAT_iff _ _ _).mpr fun _ hlp hph ↦ eval_doublingSearchQ hlp hph

/-- Upper bound on negative tests of `doublingSearchQ`: at most `1 + ⌊log₂(p - lo)⌋` for every
`lo ≤ p ≤ hi` (`main.tex:560-561, 675-678`). -/
theorem negativeTests_doublingSearchQ_le {lo hi p : ℕ} (hlp : lo ≤ p) (hph : p ≤ hi) :
    negativeTests (doublingSearchQ lo hi) (thresholdOracle p) ≤ 1 + Nat.log 2 (p - lo) := by
  unfold doublingSearchQ
  split_ifs with hlt
  · simp only [negativeTests_bind, negativeTests_ask, ProbeQuery.eval_ask, thresholdOracle_probe]
    by_cases hltp : lo < p
    · simp only [(thresholdPred_eq_true_iff p lo).mpr hltp, ↓reduceIte, zero_add,
        negativeTests_bind]
      obtain ⟨hl', hr', _, hneg_g⟩ := gallopUpAux_exact hltp hph
      set c := Nat.clog 2 (p - lo)
      set lr := (gallopUpAux lo hi 0 1 (by omega)).eval (thresholdOracle p)
      have hneg_g_le :
          negativeTests (gallopUpAux lo hi 0 1 (by omega)) (thresholdOracle p) ≤ 1 := by
        rw [hneg_g]; split_ifs <;> omega
      rcases Nat.eq_zero_or_pos c with hc0 | hcpos
      · have hle_len : lr.2 ≤ lr.1 + 1 := by
          rw [hl', hr', hc0]; simp
        have hlb0 : negativeTests (lowerBoundQ (lr.1 + 1) lr.2) (thresholdOracle p) = 0 := by
          have h0 := countQueries_lowerBoundQ_of_le (thresholdOracle p) hle_len
          have hle' := negativeTests_le_totalTests (lowerBoundQ (lr.1 + 1) lr.2) (thresholdOracle p)
          rw [totalTests_eq_countQueries] at hle'
          omega
        omega
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hcpos) with hc1 | hc2
        · have hle_len : lr.2 ≤ lr.1 + 1 := by
            rw [hl', hr', ← hc1]; simp
          have hlb0 : negativeTests (lowerBoundQ (lr.1 + 1) lr.2) (thresholdOracle p) = 0 := by
            have h0 := countQueries_lowerBoundQ_of_le (thresholdOracle p) hle_len
            have hle' :=
              negativeTests_le_totalTests (lowerBoundQ (lr.1 + 1) lr.2) (thresholdOracle p)
            rw [totalTests_eq_countQueries] at hle'
            omega
          omega
        · have hlen_le : lr.2 - (lr.1 + 1) ≤ 2 ^ (c - 1) - 1 := by
            rw [hl', hr']
            simp only [hcpos.ne', ↓reduceIte]
            have h2c : 2 ^ c = 2 * 2 ^ (c - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hcpos, pow_succ, mul_comm]
            omega
          have hlb : negativeTests (lowerBoundQ (lr.1 + 1) lr.2) (thresholdOracle p) ≤ c - 1 := by
            calc negativeTests (lowerBoundQ (lr.1 + 1) lr.2) (thresholdOracle p)
                ≤ totalTests (lowerBoundQ (lr.1 + 1) lr.2) (thresholdOracle p) :=
                  negativeTests_le_totalTests _ _
              _ ≤ Nat.log 2 (lr.2 - (lr.1 + 1)) + 1 := by
                  rw [totalTests_eq_countQueries]
                  exact countQueries_lowerBoundQ_le (thresholdOracle p) (lr.1 + 1) lr.2
              _ ≤ Nat.log 2 (2 ^ (c - 1) - 1) + 1 :=
                  Nat.add_le_add_right (Nat.log_mono_right hlen_le) 1
              _ = c - 1 := log_two_pow_sub_one_add_one (by omega)
          have hc_le : c ≤ Nat.log 2 (p - lo) + 1 := by
            have hd2 : 2 ≤ p - lo := by
              by_contra h1
              have : c ≤ 0 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
              omega
            change Nat.clog 2 (p - lo) ≤ Nat.log 2 (p - lo) + 1
            rw [← log_two_pred_add_one_eq_clog hd2]
            exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
          omega
    · simp only [(thresholdPred_eq_false_iff p lo).mpr (by omega), Bool.false_eq_true, ↓reduceIte,
        negativeTests_pure, add_zero]
      omega
  · simp

/-- Upper bound on total tests of `doublingSearchQ`: at most `1 + 2 * ⌈log₂(p - lo + 1)⌉` for
every `lo ≤ p ≤ hi` (`main.tex:560-561, 675-678`). -/
theorem totalTests_doublingSearchQ_le {lo hi p : ℕ} (hlp : lo ≤ p) (hph : p ≤ hi) :
    totalTests (doublingSearchQ lo hi) (thresholdOracle p) ≤
      1 + 2 * Nat.clog 2 (p - lo + 1) := by
  unfold doublingSearchQ
  split_ifs with hlt
  · simp only [totalTests_bind, totalTests_ask, ProbeQuery.eval_ask, thresholdOracle_probe]
    by_cases hltp : lo < p
    · simp only [(thresholdPred_eq_true_iff p lo).mpr hltp, ↓reduceIte, totalTests_bind]
      obtain ⟨hl', hr', hpos_g, hneg_g⟩ := gallopUpAux_exact hltp hph
      set c := Nat.clog 2 (p - lo)
      set lr := (gallopUpAux lo hi 0 1 (by omega)).eval (thresholdOracle p)
      have htot_g : totalTests (gallopUpAux lo hi 0 1 (by omega)) (thresholdOracle p) ≤ c + 1 := by
        have hsum :=
          positiveTests_add_negativeTests (gallopUpAux lo hi 0 1 (by omega)) (thresholdOracle p)
        rw [hpos_g, hneg_g] at hsum
        split_ifs at hsum <;> omega
      have hc_le : c ≤ Nat.clog 2 (p - lo + 1) := Nat.clog_mono_right 2 (by omega)
      rcases Nat.eq_zero_or_pos c with hc0 | hcpos
      · have hle_len : lr.2 ≤ lr.1 + 1 := by
          rw [hl', hr', hc0]; simp
        have hlb0 : totalTests (lowerBoundQ (lr.1 + 1) lr.2) (thresholdOracle p) = 0 := by
          rw [totalTests_eq_countQueries]
          exact countQueries_lowerBoundQ_of_le (thresholdOracle p) hle_len
        have hc1 : 1 ≤ Nat.clog 2 (p - lo + 1) := by
          rw [Nat.succ_le_iff, Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]; omega
        omega
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hcpos) with hc1 | hc2
        · have hle_len : lr.2 ≤ lr.1 + 1 := by
            rw [hl', hr', ← hc1]; simp
          have hlb0 : totalTests (lowerBoundQ (lr.1 + 1) lr.2) (thresholdOracle p) = 0 := by
            rw [totalTests_eq_countQueries]
            exact countQueries_lowerBoundQ_of_le (thresholdOracle p) hle_len
          omega
        · have hlen_le : lr.2 - (lr.1 + 1) ≤ 2 ^ (c - 1) - 1 := by
            rw [hl', hr']
            simp only [hcpos.ne', ↓reduceIte]
            have h2c : 2 ^ c = 2 * 2 ^ (c - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hcpos, pow_succ, mul_comm]
            omega
          have hlb : totalTests (lowerBoundQ (lr.1 + 1) lr.2) (thresholdOracle p) ≤ c - 1 := by
            calc totalTests (lowerBoundQ (lr.1 + 1) lr.2) (thresholdOracle p)
                ≤ Nat.log 2 (lr.2 - (lr.1 + 1)) + 1 := by
                  rw [totalTests_eq_countQueries]
                  exact countQueries_lowerBoundQ_le (thresholdOracle p) (lr.1 + 1) lr.2
              _ ≤ Nat.log 2 (2 ^ (c - 1) - 1) + 1 :=
                  Nat.add_le_add_right (Nat.log_mono_right hlen_le) 1
              _ = c - 1 := log_two_pow_sub_one_add_one (by omega)
          omega
    · simp only [(thresholdPred_eq_false_iff p lo).mpr (by omega), Bool.false_eq_true, ↓reduceIte,
        totalTests_pure, add_zero]
      omega
  · simp

/-- Exact worst-case frustration of `doublingSearchQ`: at `p = lo + 2 ^ k + 1` (with
`lo + 2 ^ (k + 1) < hi`), `frustration = ⟨1 + k, 3 + 2 * k⟩`, matching
`⟨1 + ⌊log₂(p - lo)⌋, 1 + 2 ⌈log₂(p - lo)⌉⟩` (`main.tex:560-561, 675-678`). -/
theorem frustration_doublingSearchQ_worstCase {lo hi k : ℕ}
    (hhi : lo + 2 ^ (k + 1) < hi) :
    frustration (doublingSearchQ lo hi) (thresholdOracle (lo + 2 ^ k + 1)) =
      ⟨1 + k, 3 + 2 * k⟩ := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hlt : lo < hi := by rw [pow_succ] at hhi; omega
  have hbp : lo < lo + 2 ^ k + 1 := by omega
  have hph : lo + 2 ^ k + 1 ≤ hi := by rw [pow_succ] at hhi; omega
  have hclog : Nat.clog 2 (lo + 2 ^ k + 1 - lo) = k + 1 := by
    rw [show lo + 2 ^ k + 1 - lo = 2 ^ k + 1 by omega]
    apply le_antisymm
    · rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_succ]; omega
    · rw [Nat.succ_le_iff, Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]; omega
  obtain ⟨hl', hr', hpos_g, hneg_g⟩ := gallopUpAux_exact hbp hph
  rw [hclog] at hl' hr' hpos_g hneg_g
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel] at hl' hr'
  have hr'_eq :
      ((gallopUpAux lo hi 0 1 (by omega)).eval (thresholdOracle (lo + 2 ^ k + 1))).2 =
        lo + 2 ^ (k + 1) := by
    rw [hr']; omega
  have hneg_g_eq :
      negativeTests (gallopUpAux lo hi 0 1 (by omega)) (thresholdOracle (lo + 2 ^ k + 1)) = 1 := by
    simp only [hneg_g, hhi, ↓reduceIte]
  have htot_g_eq :
      totalTests (gallopUpAux lo hi 0 1 (by omega)) (thresholdOracle (lo + 2 ^ k + 1)) =
        k + 2 := by
    have hsum := positiveTests_add_negativeTests (gallopUpAux lo hi 0 1 (by omega))
      (thresholdOracle (lo + 2 ^ k + 1))
    omega
  have heq_interval : lo + 2 ^ (k + 1) = (lo + 2 ^ k + 1) + (2 ^ k - 1) := by
    rw [pow_succ]; omega
  ext
  · rw [frustration_negative]
    unfold doublingSearchQ
    simp only [hlt, ↓reduceIte, negativeTests_bind, negativeTests_ask, ProbeQuery.eval_ask,
      thresholdOracle_probe, (thresholdPred_eq_true_iff _ lo).mpr hbp, ↓reduceIte, zero_add]
    rw [hneg_g_eq, hl', hr'_eq, heq_interval,
      negativeTests_lowerBoundQ_pow_sub_one (lo + 2 ^ k + 1) k]
  · rw [frustration_total]
    unfold doublingSearchQ
    simp only [hlt, ↓reduceIte, totalTests_bind, totalTests_ask, ProbeQuery.eval_ask,
      thresholdOracle_probe, (thresholdPred_eq_true_iff _ lo).mpr hbp, ↓reduceIte]
    rw [htot_g_eq, hl', hr'_eq, heq_interval,
      totalTests_lowerBoundQ_pow_sub_one (lo + 2 ^ k + 1) k]
    omega

end Papers.arxiv_2403_06547
