module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazma Akter Zinnia, Eisuke Hanada,
   "Optimizing Search Strategies: A Study of Two-Pointer Linear Search Implementation",
   arXiv:2406.16729, https://arxiv.org/abs/2406.16729. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16729.LinearAndBinary
public import Papers.arxiv_2406_16729.TwoPointer
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Comparisons, Lower Bounds, Table 2 Example, and Formalization Notes (`arXiv:2406.16729`)

Establishes:

* **Unsorted-array query-complexity lower bound** (`unsorted_search_lowerBound`): every
  deterministic equality-probe algorithm satisfying `IsUnsortedSearchAlg` makes at least `n`
  queries in the worst case (`Cslib.Query.LowerBound`), proving `twoPointerSearchQ` and
  `linearSearchQ` are both worst-case query-optimal on unsorted arrays.
* **Quantitative comparisons between linear, binary, and two-pointer search** (§3.3, §4.3, Table 2):
  strictly fewer loop iterations for two-pointer search (`⌈n/2⌉ < n` worst case and
  `⌊(n + 1)² / 4⌋ < n(n + 1)/2` average sum for `n ≥ 2`), identical uniform average-case element
  comparisons (`n(n + 1)/2`), and exact index ranges where two-pointer search uses more or fewer
  element comparisons than linear search.
* **Asymptotic bounds and separations** (`Asymptotics.IsTheta`, `IsBigO`, `IsLittleO`):
  binary search worst-case `Θ(log n)`, linear and two-pointer search worst/average `Θ(n)`,
  binary search `o(two-pointer)` on sorted data (refuting the literal Abstract/§5.3 claim that
  two-pointer has better asymptotic complexity than binary or linear search),
  and linear search `o(sort lower bound)` on unsorted data (Abstract, §3.3).
* **Table 2 worked example** (§4.3, Table 2): exact evaluation on `#[1, ..., 10]` for the 9th
  element (`9`) across linear search (`9`), two-pointer search (`2` iterations, `4` comparisons),
  §3.2 binary search (`3` midpoint probes; worst-case `4` on the 10th element), and `CslibFrontier`
  `lowerBoundQ` + final equality test (`3 + 1 = 4`).
* **Formalization-note counterexamples**: concrete disproofs of the §4.2 Version-1 pseudocode
  off-by-one initialization and right-pointer index reporting (§4.2 Version 1), and the
  §5.3 interior-element first-iteration claim (§5.3).
-/

public section

namespace Papers.arxiv_2406_16729

open Asymptotics Cslib Cslib.Algorithms.Lean Cslib.Query Filter

/-! ## Adversary Query-Complexity Lower Bound for Unsorted Array Search -/

/-- Indices probed during the evaluation of a `FreeM ProbeQuery` program against `oracle`. -/
private def queriedIndices {α : Type} (oracle : {ι : Type} → ProbeQuery ι → ι) :
    FreeM ProbeQuery α → List ℕ
  | .pure _ => []
  | .liftBind (.probe m) cont => m :: queriedIndices oracle (cont (oracle (.probe m)))

/-- The number of indices recorded by `queriedIndices` equals `FreeM.countQueries`. -/
private theorem queriedIndices_length {α : Type} (oracle : {ι : Type} → ProbeQuery ι → ι)
    (p : FreeM ProbeQuery α) :
    (queriedIndices oracle p).length = p.countQueries oracle := by
  induction p with
  | pure a =>
    change (queriedIndices oracle (.pure a)).length =
      (pure a : FreeM ProbeQuery α).countQueries oracle
    simp [queriedIndices, FreeM.countQueries_pure]
  | lift_bind op cont ih =>
    cases op with
    | probe m =>
      change (queriedIndices oracle (.liftBind (.probe m) cont)).length =
        (FreeM.lift (.probe m) >>= cont).countQueries oracle
      rw [queriedIndices, List.length_cons, ih, FreeM.countQueries_bind, FreeM.countQueries_lift,
        ProbeQuery.eval_ask, Nat.add_comm]

/-- If two probe predicates `t₁` and `t₂` agree on every index probed along `t₁`'s execution trace,
then `p` evaluates to the exact same result under both oracles. -/
private theorem eval_eq_of_agree_on_queried {α : Type} (t₁ t₂ : ℕ → Bool)
    (p : FreeM ProbeQuery α)
    (hagree : ∀ m ∈ queriedIndices (ProbeQuery.oracleOf t₁) p, t₁ m = t₂ m) :
    p.eval (ProbeQuery.oracleOf t₂) = p.eval (ProbeQuery.oracleOf t₁) := by
  induction p with
  | pure a =>
    simp [FreeM.eval_pure]
  | lift_bind op cont ih =>
    cases op with
    | probe m =>
      have hagree' : ∀ r ∈ m :: queriedIndices (ProbeQuery.oracleOf t₁) (cont (t₁ m)),
          t₁ r = t₂ r := by
        intro r hr
        exact hagree r hr
      have hm : t₁ m = t₂ m := hagree' m (by simp)
      have hsub :
          ∀ r ∈ queriedIndices (ProbeQuery.oracleOf t₁) (cont (t₁ m)), t₁ r = t₂ r := by
        intro r hr
        exact hagree' r (by simp [hr])
      change (FreeM.lift (.probe m) >>= cont).eval (ProbeQuery.oracleOf t₂) =
        (FreeM.lift (.probe m) >>= cont).eval (ProbeQuery.oracleOf t₁)
      rw [FreeM.eval_bind, FreeM.eval_bind, ProbeQuery.eval_ask, ProbeQuery.eval_ask,
        ProbeQuery.oracleOf_probe, ProbeQuery.oracleOf_probe, ← hm]
      exact ih (t₁ m) hsub

/-- Information-theoretic adversary lower bound: every deterministic equality-probe algorithm
satisfying `IsUnsortedSearchAlg` performs at least `n` queries in the worst case on arrays of
length `n` (`Cslib.Query.LowerBound`). -/
theorem unsorted_search_lowerBound {alg : ℕ → FreeM ProbeQuery (Option ℕ)}
    (halg : IsUnsortedSearchAlg alg) :
    LowerBound alg id id := by
  intro n
  let t₀ : ℕ → Bool := fun _ ↦ false
  refine ⟨n, le_refl n, ProbeQuery.oracleOf t₀, ?_⟩
  by_contra hlt
  have hlt' : (alg n).countQueries (ProbeQuery.oracleOf t₀) < n := Nat.lt_of_not_ge hlt
  let qs : Finset ℕ := (queriedIndices (ProbeQuery.oracleOf t₀) (alg n)).toFinset
  have hcard : qs.card < (Finset.range n).card := by
    rw [Finset.card_range]
    calc
      qs.card ≤ (queriedIndices (ProbeQuery.oracleOf t₀) (alg n)).length :=
        List.toFinset_card_le _
      _ = (alg n).countQueries (ProbeQuery.oracleOf t₀) :=
        queriedIndices_length (ProbeQuery.oracleOf t₀) (alg n)
      _ < n := hlt'
  obtain ⟨k, hk_range, hk_not_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hkn : k < n := Finset.mem_range.mp hk_range
  let t₁ : ℕ → Bool := fun m ↦ decide (m = k)
  have hagree : ∀ m ∈ queriedIndices (ProbeQuery.oracleOf t₀) (alg n), t₀ m = t₁ m := by
    intro m hm
    have hne : m ≠ k := fun hEq ↦ hk_not_mem (List.mem_toFinset.mpr (hEq ▸ hm))
    simp [t₀, t₁, hne]
  have heval_eq :
      (alg n).eval (ProbeQuery.oracleOf t₁) = (alg n).eval (ProbeQuery.oracleOf t₀) :=
    eval_eq_of_agree_on_queried t₀ t₁ (alg n) hagree
  have hnone : (alg n).eval (ProbeQuery.oracleOf t₀) = none := by
    cases hret : (alg n).eval (ProbeQuery.oracleOf t₀) with
    | none => rfl
    | some j =>
      have hfalse := (halg.sound n t₀ j hret).2
      simp [t₀] at hfalse
  have hsome : ((alg n).eval (ProbeQuery.oracleOf t₁)).isSome :=
    halg.complete n t₁ k hkn (by simp [t₁])
  rw [heval_eq, hnone] at hsome
  simp at hsome

/-- Joint non-vacuity witness for `IsUnsortedSearchAlg` on a concrete non-degenerate unsorted
array `#[5, 2, 9, 1, 7]`: both `linearSearchQ` and `twoPointerSearchQ` satisfy
`IsUnsortedSearchAlg` and correctly locate target `1` at index `3`. -/
theorem isUnsortedSearchAlg_nonvacuity_witness :
    IsUnsortedSearchAlg linearSearchQ ∧
      IsUnsortedSearchAlg twoPointerSearchQ ∧
      (linearSearchQ 5).eval (arrayEqOracle (#[5, 2, 9, 1, 7] : Array ℕ) 1) = some 3 ∧
      (twoPointerSearchQ 5).eval (arrayEqOracle (#[5, 2, 9, 1, 7] : Array ℕ) 1) = some 3 := by
  refine ⟨linearSearchQ_isUnsortedSearchAlg, twoPointerSearchQ_isUnsortedSearchAlg, ?_, ?_⟩
  · change (linearSearchQ (#[5, 2, 9, 1, 7] : Array ℕ).size).eval
        (arrayEqOracle (#[5, 2, 9, 1, 7] : Array ℕ) 1) = some 3
    rw [(linearSearchQ_eq_linearSearchM (#[5, 2, 9, 1, 7] : Array ℕ) 1).1]
    exact (linearSearchM_of_nodup (#[5, 2, 9, 1, 7] : Array ℕ) (by decide) (k := 3)
      (by decide)).1
  · change (twoPointerSearchQ (#[5, 2, 9, 1, 7] : Array ℕ).size).eval
        (arrayEqOracle (#[5, 2, 9, 1, 7] : Array ℕ) 1) = some 3
    rw [(twoPointerSearchQ_eq_cmpM (#[5, 2, 9, 1, 7] : Array ℕ) 1).1, twoPointerSearchCmpM_ret_eq]
    exact (twoPointerSearchM_of_nodup (#[5, 2, 9, 1, 7] : Array ℕ) (by decide) (k := 3)
      (by decide)).1

/-! ## Quantitative Comparisons: Linear vs. Two-Pointer Search -/

/-- Worst-case loop iterations: when `x` is absent from an array `a` of size `≥ 2`,
`twoPointerSearchM` performs strictly fewer loop iterations than `linearSearchM`
(`⌈n / 2⌉ < n`). -/
theorem twoPointer_worst_iters_lt_linear {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    (hsize : 2 ≤ a.size) (hnot : ∀ k (hk : k < a.size), a[k] ≠ x) :
    (twoPointerSearchM a x).time < (linearSearchM a x).time := by
  have htp_none : (twoPointerSearchM a x).ret = none :=
    (twoPointerSearchM_eq_none_iff a x).mpr hnot
  have hlin_none : (linearSearchM a x).ret = none :=
    (linearSearchM_eq_none_iff a x).mpr hnot
  rw [twoPointerSearchM_time_of_eq_none a x htp_none,
    linearSearchM_time_of_eq_none a x hlin_none]
  omega

/-- Average-case loop iterations: on every distinct-element array of size `n ≥ 2`, the total (hence
uniform average) loop-iteration count of `twoPointerSearchM` is strictly smaller than that of
`linearSearchM`. -/
theorem twoPointer_sum_iters_lt_linear {α : Type*} [DecidableEq α] (a : Array α)
    (hnodup : a.toList.Nodup) (hsize : 2 ≤ a.size) :
    ∑ k : Fin a.size, (twoPointerSearchM a a[k.1]).time <
      ∑ k : Fin a.size, (linearSearchM a a[k.1]).time := by
  rw [twoPointerSearchM_sum_time_of_nodup a hnodup]
  have hlin := linearSearchM_sum_time_of_nodup a hnodup
  have hbound : 2 * ((a.size + 1) ^ 2 / 4) < a.size * (a.size + 1) := by
    have h4 : 4 * ((a.size + 1) ^ 2 / 4) ≤ (a.size + 1) ^ 2 := Nat.mul_div_le _ 4
    have hsq : (a.size + 1) ^ 2 < 2 * (a.size * (a.size + 1)) := by
      have h1 : (a.size + 1) ^ 2 = (a.size + 1) * (a.size + 1) := sq (a.size + 1)
      have h2 : 2 * (a.size * (a.size + 1)) = (2 * a.size) * (a.size + 1) := by
        rw [Nat.mul_assoc]
      rw [h1, h2]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  omega

/-- Average-case element equality comparisons: on every distinct-element array `a`, the total (and
hence uniform average) number of element equality comparisons of `twoPointerSearchCmpM` is
identically equal to that of standard `linearSearchM`. -/
theorem twoPointer_sum_cmps_eq_linear {α : Type*} [DecidableEq α] (a : Array α)
    (hnodup : a.toList.Nodup) :
    ∑ k : Fin a.size, (twoPointerSearchCmpM a a[k.1]).time =
      ∑ k : Fin a.size, (linearSearchM a a[k.1]).time := by
  have htp := twoPointerSearchCmpM_sum_time_of_nodup a hnodup
  have hlin := linearSearchM_sum_time_of_nodup a hnodup
  omega

/-- On a distinct-element array, two-pointer search performs strictly *more* element equality
comparisons than standard linear search on every left-half interior index `0 < k ≤ (n - 1) / 2`. -/
theorem twoPointer_cmp_gt_linear_left_interior {α : Type*} [DecidableEq α] (a : Array α)
    (hnodup : a.toList.Nodup) {k : ℕ} (hk0 : 0 < k) (hk_left : 2 * k ≤ a.size - 1) :
    (linearSearchM a (a[k]'(by omega))).time <
      (twoPointerSearchCmpM a (a[k]'(by omega))).time := by
  have hk : k < a.size := by omega
  rw [(linearSearchM_of_nodup a hnodup hk).2, twoPointerSearchCmpM_of_nodup a hnodup hk,
    ite_eq_left hk_left]
  omega

/-- On a distinct-element array, two-pointer search performs strictly *fewer* element equality
comparisons than standard linear search on every right-tail index `k` with `2 * n ≤ 3 * k`. -/
theorem twoPointer_cmp_lt_linear_right_tail {α : Type*} [DecidableEq α] (a : Array α)
    (hnodup : a.toList.Nodup) {k : ℕ} (hk : k < a.size) (hk_right : 2 * a.size ≤ 3 * k) :
    (twoPointerSearchCmpM a a[k]).time < (linearSearchM a a[k]).time := by
  rw [(linearSearchM_of_nodup a hnodup hk).2, twoPointerSearchCmpM_of_nodup a hnodup hk]
  have hnot : ¬ (2 * k ≤ a.size - 1) := by omega
  rw [ite_eq_right hnot]
  omega

/-! ## Asymptotic Complexity Bounds and Separations -/

/-- Exact asymptotic order of binary search worst-case iterations:
`Nat.log 2 n + 1 = Θ(log n)` (Abstract, §3.2, §4.3). -/
theorem binarySearch_worst_isTheta_log :
    (fun n : ℕ ↦ ((Nat.log 2 n + 1 : ℕ) : ℝ)) =Θ[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [isBigO_iff]
    refine ⟨2 / Real.log 2, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
    have hlog_ge1 : 1 ≤ Nat.log 2 n := by
      have h1 : Nat.log 2 2 = 1 := by decide
      rw [← h1]
      exact Nat.log_mono_right hn
    have hpow_le : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog_le : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have h := Real.log_le_log (by positivity) hpow_le
      rwa [Real.log_pow] at h
    have hn_log_nonneg : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hn_log_nonneg]
    have hadd_le : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 * (Nat.log 2 n : ℝ) := by
      have h1' : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hlog_ge1
      push_cast
      linarith
    have hdiv : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr hlog_le
    calc
      ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 * (Nat.log 2 n : ℝ) := hadd_le
      _ ≤ 2 * (Real.log (n : ℝ) / Real.log 2) := by linarith
      _ = 2 / Real.log 2 * Real.log (n : ℝ) := by ring
  · rw [isBigO_iff]
    refine ⟨Real.log 2, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
    have hlt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hlog_lt : Real.log (n : ℝ) < ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := by
      have h := Real.log_lt_log (by exact_mod_cast (by omega : 0 < n)) hlt
      rwa [Real.log_pow] at h
    have hn_log_nonneg : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    rw [Real.norm_of_nonneg hn_log_nonneg, Real.norm_of_nonneg (by positivity)]
    linarith

/-- Binary search worst-case iterations are `O(log n)` (Abstract, §3.2, §4.3). -/
theorem binarySearch_worst_isBigO_log :
    (fun n : ℕ ↦ ((Nat.log 2 n + 1 : ℕ) : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) :=
  binarySearch_worst_isTheta_log.isBigO

/-- Two-pointer worst-case loop iterations `⌈n / 2⌉` are `Θ(n)` (`O(n)`, §4.2, §4.3). -/
theorem twoPointer_worst_iters_isTheta_id :
    (fun n : ℕ ↦ (((n + 1) / 2 : ℕ) : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rw [isBigO_iff]
    refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact_mod_cast (by omega : (n + 1) / 2 ≤ n)
  · rw [isBigO_iff]
    refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h2 : n ≤ 2 * ((n + 1) / 2) := by omega
    exact_mod_cast h2

/-- Two-pointer uniform average-case loop iterations `⌊(n + 1)² / 4⌋ / n` are `Θ(n)`
(`O(n)`, Abstract, §4.2). -/
theorem twoPointer_avg_iters_isTheta_id :
    (fun n : ℕ ↦ ((((n + 1) ^ 2 / 4 : ℕ) : ℝ) / (n : ℝ))) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rw [isBigO_iff]
    refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
      div_le_iff₀ hn_pos]
    have hle : (n + 1) ^ 2 / 4 ≤ n * n := by
      have h4 : (n + 1) ^ 2 ≤ 4 * (n * n) := by
        have h1 : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
        have h2 : 2 * n + 1 ≤ 3 * (n * n) := by nlinarith
        omega
      exact Nat.div_le_of_le_mul h4
    exact_mod_cast hle
  · rw [isBigO_iff]
    refine ⟨4, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hle : (n : ℝ) * (n : ℝ) ≤ 4 * (((n + 1) ^ 2 / 4 : ℕ) : ℝ) := by
      have hnat : n * n ≤ 4 * ((n + 1) ^ 2 / 4) := by
        have hrem : (n + 1) ^ 2 < 4 * ((n + 1) ^ 2 / 4) + 4 := by
          have := Nat.div_add_mod ((n + 1) ^ 2) 4
          have := Nat.mod_lt ((n + 1) ^ 2) (by decide : 0 < 4)
          omega
        have hsq : n * n + 2 * n + 1 = (n + 1) ^ 2 := by ring
        nlinarith
      exact_mod_cast hnat
    have hdiv : (n : ℝ) ≤ 4 * ((((n + 1) ^ 2 / 4 : ℕ) : ℝ) / (n : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hn_pos]
      exact hle
    exact hdiv

/-- Linear search uniform average-case comparisons `(n + 1) / 2` are `Θ(n)` (`O(n)`,
Abstract, §3.1). -/
theorem linearSearch_avg_isTheta_id :
    (fun n : ℕ ↦ ((n : ℝ) + 1) / 2) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rw [isBigO_iff]
    refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  · rw [isBigO_iff]
    refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    linarith

/-- Binary search (`O(log n)`) is strictly asymptotically faster (`=o[atTop]`) than two-pointer
linear search (`Θ(n)`) on sorted data (§3.3). -/
theorem binarySearch_isLittleO_twoPointer :
    (fun n : ℕ ↦ ((Nat.log 2 n + 1 : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (((n + 1) / 2 : ℕ) : ℝ)) := by
  have hlog_o_id : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    have h := (isLittleO_log_rpow_atTop (r := (1 : ℝ)) one_pos).comp_tendsto
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, Real.rpow_one] using h
  exact (binarySearch_worst_isTheta_log.isLittleO_congr_left.mpr
    (twoPointer_worst_iters_isTheta_id.isLittleO_congr_right.mpr hlog_o_id))

/-- Refutation of the literal Abstract/§5.3 Discussion claim that two-pointer
search has better asymptotic time complexity than binary search: `⌈n / 2⌉` is NOT `O(log n)`. -/
theorem not_twoPointer_isBigO_binary :
    ¬ ((fun n : ℕ ↦ (((n + 1) / 2 : ℕ) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ ((Nat.log 2 n + 1 : ℕ) : ℝ))) := by
  intro hO
  have hself :
      (fun n : ℕ ↦ (((n + 1) / 2 : ℕ) : ℝ)) =o[atTop]
        (fun n : ℕ ↦ (((n + 1) / 2 : ℕ) : ℝ)) :=
    hO.trans_isLittleO binarySearch_isLittleO_twoPointer
  have hlt := hself.bound (c := (1 / 2 : ℝ)) (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hlt
  have h := hN (max N 2) (le_max_left N 2)
  have hpos : (0 : ℝ) < (((max N 2 + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < (max N 2 + 1) / 2)
  rw [Real.norm_of_nonneg (le_of_lt hpos)] at h
  linarith

/-- Refutation of the literal Abstract/§5.3 Discussion claim that two-pointer
search has strictly better asymptotic time complexity than linear search: `⌈n / 2⌉` is NOT
`o(n)`. -/
theorem not_twoPointer_isLittleO_linear :
    ¬ ((fun n : ℕ ↦ (((n + 1) / 2 : ℕ) : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ))) := by
  intro ho
  have hlt := ho.bound (c := (1 / 4 : ℝ)) (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hlt
  let m : ℕ := max N 2
  have h := hN m (le_max_left N 2)
  have hm2 : 2 ≤ m := le_max_right N 2
  have hle : (m : ℝ) ≤ 2 * (((m + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m ≤ 2 * ((m + 1) / 2))
  have hpos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (by omega : 0 < m)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h
  linarith

/-- Helper bound: for every `k`, `2 ^ (k * n) < n!` for all `n ≥ (k + 1) * 2 ^ (k + 1) + 1`. -/
private theorem pow_mul_lt_factorial (k : ℕ) :
    ∀ n, (k + 1) * 2 ^ (k + 1) + 1 ≤ n → 2 ^ (k * n) < Nat.factorial n := by
  set B : ℕ := 2 ^ (k + 1)
  have hstep : ∀ m : ℕ, 2 ^ m * (2 ^ k) ^ m ≤ Nat.factorial (B + m) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
      exact Nat.factorial_pos B
    | succ m ih =>
      rw [show B + (m + 1) = (B + m) + 1 by omega, Nat.factorial_succ, Nat.pow_succ, Nat.pow_succ]
      have hbase : 2 * 2 ^ k = B := by
        dsimp only [B]
        rw [Nat.pow_succ, Nat.mul_comm]
      have hmul : 2 ^ m * 2 * ((2 ^ k) ^ m * 2 ^ k) = B * (2 ^ m * (2 ^ k) ^ m) := by
        rw [← hbase]
        ring
      rw [hmul]
      exact Nat.mul_le_mul (by omega) ih
  intro n hn
  let m : ℕ := n - B
  have hBn : B ≤ n := by
    have h1 : B ≤ (k + 1) * B := Nat.le_mul_of_pos_left B (Nat.succ_pos k)
    omega
  have hBm : B + m = n := by omega
  have hm_gt : k * B < m := by
    have hmul : (k + 1) * B = k * B + B := by ring
    omega
  have hpow_lt : 2 ^ (k * B) < 2 ^ m := Nat.pow_lt_pow_right (by decide : 1 < 2) hm_gt
  calc
    2 ^ (k * n) = 2 ^ (k * (B + m)) := by rw [hBm]
    _ = 2 ^ (k * B) * (2 ^ k) ^ m := by
      rw [Nat.mul_add, Nat.pow_add, Nat.pow_mul 2 k m]
    _ < 2 ^ m * (2 ^ k) ^ m :=
      Nat.mul_lt_mul_of_pos_right hpow_lt (Nat.pow_pos (Nat.pow_pos (by decide)))
    _ ≤ Nat.factorial (B + m) := hstep m
    _ = Nat.factorial n := by rw [hBm]

/-- Asymptotic sorting overhead (Abstract, §3.3): linear (and two-pointer) search's
worst-case complexity `n` is strictly asymptotically smaller (`=o[atTop]`) than the comparison-sort
query lower bound `Nat.clog 2 (n!)` (`Cslib.Query.IsSort.lowerBound_infinite`). -/
theorem linear_isLittleO_sortLowerBound :
    (fun n : ℕ ↦ (n : ℝ)) =o[atTop] (fun n : ℕ ↦ ((Nat.clog 2 (Nat.factorial n) : ℕ) : ℝ)) := by
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  have hk_pos : 0 < k := by
    have h0 : (0 : ℝ) < 1 / c := one_div_pos.mpr hc
    exact_mod_cast lt_trans h0 hk
  refine Filter.eventually_atTop.mpr ⟨(k + 1) * 2 ^ (k + 1) + 1, fun n hn ↦ ?_⟩
  have hfac : 2 ^ (k * n) < Nat.factorial n := pow_mul_lt_factorial k n hn
  have hclog : k * n < Nat.clog 2 (Nat.factorial n) := by
    by_contra hle
    have hle' : Nat.clog 2 (Nat.factorial n) ≤ k * n := Nat.le_of_not_lt hle
    have hbound := (Nat.clog_le_iff_le_pow (by decide)).mp hle'
    omega
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hclog_real : (k : ℝ) * (n : ℝ) ≤ ((Nat.clog 2 (Nat.factorial n) : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_lt hclog
  have hck : 1 ≤ c * (k : ℝ) := by
    have := (div_lt_iff₀ hc).mp hk
    linarith
  calc
    (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
    _ ≤ (c * (k : ℝ)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hck (by positivity)
    _ = c * ((k : ℝ) * (n : ℝ)) := by ring
    _ ≤ c * ((Nat.clog 2 (Nat.factorial n) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hclog_real (le_of_lt hc)

/-! ## Table 2 Worked Example (§4.3, Table 2: 10 Sorted Elements, Target = 9th Element) -/

/-- The 10-element sorted array `#[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]` from §4.3, Table 2. -/
def table2Array : Array ℕ := #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

/-- §4.3 Table 2, linear search: searching `table2Array` for the 9th element (`9`,
0-based index `8`) takes exactly `9` comparisons. -/
theorem table2_linearSearch :
    (linearSearchM table2Array 9).ret = some 8 ∧ (linearSearchM table2Array 9).time = 9 := by
  have h := linearSearchM_of_nodup table2Array (by decide) (k := 8) (by decide)
  exact h

/-- §4.3 Table 2, two-pointer search: searching `table2Array` for the 9th element
(`9`, 0-based index `8`) takes exactly `2` loop iterations (matching Table 2's reported `2`) and
`4` individual element equality comparisons (`a[0], a[9], a[1], a[8]`). -/
theorem table2_twoPointerSearch :
    (twoPointerSearchM table2Array 9).ret = some 8 ∧
      (twoPointerSearchM table2Array 9).time = 2 ∧
      (twoPointerSearchCmpM table2Array 9).time = 4 := by
  have hit := twoPointerSearchM_of_nodup table2Array (by decide) (k := 8) (by decide)
  have hcmp := twoPointerSearchCmpM_of_nodup table2Array (by decide) (k := 8) (by decide)
  exact ⟨hit.1, by simpa [table2Array] using hit.2, by simpa [table2Array] using hcmp⟩

/-- §4.3 Table 2, §3.2 binary search: under §3.2's literal 3-way early-exit binary
search (`mid = ⌊(beg + end) / 2⌋`), searching `table2Array` for the 9th element (`9`) takes `3`
midpoint probes (`mid = 4, 7, 8`), whereas the worst case on 10 elements (searching for the 10th
element `10`) takes `4` midpoint probes (`Nat.log 2 10 + 1 = 4`). -/
theorem table2_binarySearch_threeWay :
    (binarySearchM table2Array 9).ret = some 8 ∧
      (binarySearchM table2Array 9).time = 3 ∧
      (binarySearchM table2Array 10).ret = some 9 ∧
      (binarySearchM table2Array 10).time = 4 := by
  have h9 : binarySearchM table2Array 9 = ⟨some 8, 3⟩ := by
    rw [binarySearchM_eq_loop]
    have hsz : table2Array.size = 10 := rfl
    rw [hsz]
    have s1 := binarySearchLoop_of_gt table2Array 9 (lo := 0) (hi := 10) (by decide) (by decide)
    have s2 := binarySearchLoop_of_gt table2Array 9 (lo := 5) (hi := 10) (by decide) (by decide)
    have s3 := binarySearchLoop_of_eq table2Array 9 (lo := 8) (hi := 10) (by decide) (by decide)
    dsimp only at s1 s2 s3
    rw [s1, s2, s3]
    rfl
  have h10 : binarySearchM table2Array 10 = ⟨some 9, 4⟩ := by
    rw [binarySearchM_eq_loop]
    have hsz : table2Array.size = 10 := rfl
    rw [hsz]
    have s1 := binarySearchLoop_of_gt table2Array 10 (lo := 0) (hi := 10) (by decide) (by decide)
    have s2 := binarySearchLoop_of_gt table2Array 10 (lo := 5) (hi := 10) (by decide) (by decide)
    have s3 := binarySearchLoop_of_gt table2Array 10 (lo := 8) (hi := 10) (by decide) (by decide)
    have s4 := binarySearchLoop_of_eq table2Array 10 (lo := 9) (hi := 10) (by decide) (by decide)
    dsimp only at s1 s2 s3 s4
    rw [s1, s2, s3, s4]
    rfl
  exact ⟨congrArg TimeM.ret h9, congrArg TimeM.time h9,
    congrArg TimeM.ret h10, congrArg TimeM.time h10⟩

/-- §4.3 Table 2, `CslibFrontier` threshold-probe binary search (`lowerBoundQ` + 1
final equality check): searching `table2Array` for `9` locates index `8` using `3` threshold
probes plus `1` equality test (`4` total comparisons). -/
theorem table2_binarySearch_lowerBoundQ :
    (binarySearchLowerBoundQ 10).eval (arrayLtOracle table2Array 9) = 8 ∧
      (binarySearchLowerBoundQ 10).countQueries (arrayLtOracle table2Array 9) + 1 = 4 := by
  have h5 : arrayLtOracle table2Array 9 (.probe 5) = true := by
    rw [arrayLtOracle_probe, arrayLtTest_of_lt table2Array 9 (by decide)]
    decide
  have h8 : arrayLtOracle table2Array 9 (.probe 8) = false := by
    rw [arrayLtOracle_probe, arrayLtTest_of_lt table2Array 9 (by decide)]
    decide
  have h7 : arrayLtOracle table2Array 9 (.probe 7) = true := by
    rw [arrayLtOracle_probe, arrayLtTest_of_lt table2Array 9 (by decide)]
    decide
  have heval : (binarySearchLowerBoundQ 10).eval (arrayLtOracle table2Array 9) = 8 := by
    rw [binarySearchLowerBoundQ_eq, eval_lowerBoundQ]
    rw [lowerBound, dite_eq_left (by decide : 0 < 10)]
    simp only [Nat.zero_add, show (10 : ℕ) / 2 = 5 from rfl, h5, ↓reduceIte]
    rw [lowerBound, dite_eq_left (by decide : 6 < 10)]
    simp only [show (6 + 10) / 2 = 8 from rfl, h8, Bool.false_eq_true, ↓reduceIte]
    rw [lowerBound, dite_eq_left (by decide : 6 < 8)]
    simp only [show (6 + 8) / 2 = 7 from rfl, h7, ↓reduceIte]
    exact lowerBound_of_le _ (le_refl 8)
  have hcnt : (binarySearchLowerBoundQ 10).countQueries (arrayLtOracle table2Array 9) = 3 := by
    rw [binarySearchLowerBoundQ_eq]
    have step1 : lowerBoundQ 0 10 =
        (ProbeQuery.ask 5 >>= fun b ↦ if b then lowerBoundQ 6 10 else lowerBoundQ 0 5) := by
      rw [lowerBoundQ, lowerBoundBy, dite_eq_left (by decide : 0 < 10)]
      rfl
    have step2 : lowerBoundQ 6 10 =
        (ProbeQuery.ask 8 >>= fun b ↦ if b then lowerBoundQ 9 10 else lowerBoundQ 6 8) := by
      rw [lowerBoundQ, lowerBoundBy, dite_eq_left (by decide : 6 < 10)]
      rfl
    have step3 : lowerBoundQ 6 8 =
        (ProbeQuery.ask 7 >>= fun b ↦ if b then lowerBoundQ 8 8 else lowerBoundQ 6 7) := by
      rw [lowerBoundQ, lowerBoundBy, dite_eq_left (by decide : 6 < 8)]
      rfl
    rw [step1, FreeM.countQueries_bind, FreeM.countQueries_lift, ProbeQuery.eval_ask, h5,
      ite_eq_left rfl, step2, FreeM.countQueries_bind, FreeM.countQueries_lift,
      ProbeQuery.eval_ask, h8, ite_eq_right (by decide), step3, FreeM.countQueries_bind,
      FreeM.countQueries_lift, ProbeQuery.eval_ask, h7, ite_eq_left rfl,
      countQueries_lowerBoundQ_of_le _ (le_refl 8)]
  exact ⟨heval, by omega⟩

/-! ## Formalization-Note Counterexamples for Literal Source Discrepancies -/

/-- Counterexample to §4.2 Version 1 Step 1 (`i = 1, j = n - 1` under 0-based
indexing): on `#[42, 7]`, target `42` resides at index `0`, yet `twoPointerLiteralV1 #[42, 7] 42`
returns `none`. -/
theorem twoPointerLiteralV1_misses_index_zero :
    (#[42, 7] : Array ℕ)[0] = 42 ∧ twoPointerLiteralV1 (#[42, 7] : Array ℕ) 42 = none := by
  refine ⟨rfl, ?_⟩
  rw [twoPointerLiteralV1_of_pos (#[42, 7] : Array ℕ) 42 (by decide)]
  exact twoPointerLiteralV1Loop_of_eq_ne (#[42, 7] : Array ℕ) 42 (i := 1) (by decide) (by decide)

/-- Counterexample to §4.2 Version 1 Step 6 (unconditionally reporting `i`
whenever `a[i] = x ∨ a[j] = x`): on `#[10, 20, 30]` searching for `30`, `twoPointerLiteralV1`
returns `some 1` even though `#[10, 20, 30][1] = 20 ≠ 30`, and even with initialization
`i = 0, j = 2`, `twoPointerLiteralV1Loop` returns `some 0` while `#[10, 20, 30][0] = 10 ≠ 30`. -/
theorem twoPointerLiteralV1_wrong_index_on_right_hit :
    twoPointerLiteralV1 (#[10, 20, 30] : Array ℕ) 30 = some 1 ∧
      (#[10, 20, 30] : Array ℕ)[1] ≠ 30 ∧
      twoPointerLiteralV1Loop (#[10, 20, 30] : Array ℕ) 30 0 2 = some 0 ∧
      (#[10, 20, 30] : Array ℕ)[0] ≠ 30 := by
  refine ⟨?_, by decide, ?_, by decide⟩
  · rw [twoPointerLiteralV1_of_pos (#[10, 20, 30] : Array ℕ) 30 (by decide)]
    exact twoPointerLiteralV1Loop_of_hit (#[10, 20, 30] : Array ℕ) 30 (i := 1) (j := 2)
      (by decide) (Or.inr rfl)
  · exact twoPointerLiteralV1Loop_of_hit (#[10, 20, 30] : Array ℕ) 30 (i := 0) (j := 2)
      (by decide) (Or.inr rfl)

/-- Counterexample to the literal §5.3 statement that two-pointer search finds
any unique value in the first iteration: on `#[10, 20, 30]` (unique elements), searching for the
interior element `20` requires `2` iterations. -/
theorem twoPointerSearchM_not_first_iter_on_interior :
    (#[10, 20, 30] : Array ℕ).toList.Nodup ∧
      (twoPointerSearchM (#[10, 20, 30] : Array ℕ) 20).ret = some 1 ∧
      (twoPointerSearchM (#[10, 20, 30] : Array ℕ) 20).time = 2 := by
  have h := twoPointerSearchM_of_nodup (#[10, 20, 30] : Array ℕ) (by decide) (k := 1) (by decide)
  exact ⟨by decide, h.1, by simpa using h.2⟩

end Papers.arxiv_2406_16729
