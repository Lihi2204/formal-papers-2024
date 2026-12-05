module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuma Hidaka, Yusuke Matsui, "FlexFlood:
   Efficiently Updatable Learned Multi-dimensional Index", arXiv:2411.09205,
   https://arxiv.org/abs/2411.09205. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.BTree.Comparisons.Erase
public import CslibFrontier.DataStructure.BTree.Comparisons.Insert
public import CslibFrontier.DataStructure.BTree.Height
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2411_09205.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FlexFlood: Worst-Case Complexity of Vector Updates and Cell Re-Partitioning

This module formalizes Appendix C.1 and Appendix C.2 of `arXiv:2411.09205`
(`main.tex:327-351`):
1. Exact binary search on sorted axis boundary coordinates with comparison bound
   `≤ Nat.clog 2 (n + 1)` (`main.tex:330`).
2. Per-cell B-tree height, insert, and erase comparison complexity bounds `O(log N)` obtained
   directly from `Cslib.DataStructure.BTree` (`main.tex:330`).
3. Worst-case vector insertion / erasion complexity `O(log X + log N)` and `O(log N)` under
   `X < N` (`main.tex:329-330`).
4. Worst-case cell re-partition complexity `O(X + (N / x_d) log N)` for split and merge, and
   `O((N / x_d) log N)` for equalize (`main.tex:340-351`).

## Main results

- `Papers.arxiv_2411_09205.binarySearch_correct`, `binarySearch_comparisons_le_clog`: binary
  search on sorted boundaries locates the exact bin in at most `⌈log₂(n + 1)⌉` comparisons.
- `Papers.arxiv_2411_09205.cellBTree_insert_comparisons_le_real_log`,
  `cellBTree_erase_comparisons_le_real_log`: `Cslib.DataStructure.BTree` insert and erase take
  `O(log N)` comparisons.
- `Papers.arxiv_2411_09205.sum_log_eq_log_prod`, `vectorUpdateCost_le_of_totalCells_lt`,
  `vectorUpdateCost_isBigO`: Appendix C.1 `O(log N)` worst-case vector update bound.
- `Papers.arxiv_2411_09205.emptyCellSlideCost_le_two_mul`, `splitMergeWorstCost_le`,
  `splitMergeWorstCost_isBigO`, `equalizeWorstCost_isBigO`: Appendix C.2 worst-case cell
  re-partition bounds.
-/

public section

namespace Papers.arxiv_2411_09205

/-! ### Binary Search on Sorted Axis Boundaries (`main.tex:330`) -/

/-- Half-open binary search on an ordered array `f : Fin n → ℝ` over `[lo, hi]`, returning
`(binIndex, comparisonCount)` (`main.tex:330`). -/
noncomputable def binarySearchLoop {n : ℕ} (f : Fin n → ℝ) (x : ℝ) (lo hi : ℕ)
    (hhi : hi ≤ n) : ℕ × ℕ :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    let hmid : mid < n := by omega
    by
      classical
      exact if x < f ⟨mid, hmid⟩ then
        let res := binarySearchLoop f x lo mid (by omega)
        (res.1, res.2 + 1)
      else
        let res := binarySearchLoop f x (mid + 1) hi hhi
        (res.1, res.2 + 1)
  else
    (lo, 0)
termination_by hi - lo

/-- Binary search locating the bin index of `x` among `n` sorted boundary coordinates
`f : Fin n → ℝ`, returning `(binIndex, comparisonCount)` (`main.tex:330`). -/
noncomputable def binarySearch {n : ℕ} (f : Fin n → ℝ) (x : ℝ) : ℕ × ℕ :=
  binarySearchLoop f x 0 n (le_refl n)

private theorem binarySearchLoop_correct {n : ℕ} {f : Fin n → ℝ} (hf : StrictMono f) (x : ℝ)
    (lo hi : ℕ) (hlo_hi : lo ≤ hi) (hhi : hi ≤ n)
    (hleft : ∀ i : Fin n, i.1 < lo → f i ≤ x)
    (hright : ∀ i : Fin n, hi ≤ i.1 → x < f i) :
    let res := binarySearchLoop f x lo hi hhi
    lo ≤ res.1 ∧ res.1 ≤ hi ∧
      (∀ i : Fin n, i.1 < res.1 → f i ≤ x) ∧
      (∀ i : Fin n, res.1 ≤ i.1 → x < f i) := by
  classical
  induction hlen : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ d ih =>
    unfold binarySearchLoop
    split_ifs with hlt
    · dsimp only
      set mid := (lo + hi) / 2
      have hmid_lt : mid < n := by omega
      split_ifs with hcmp
      · have hright' : ∀ i : Fin n, mid ≤ i.1 → x < f i := by
          intro i hi_ge
          by_cases heq : i.1 = mid
          · have : i = ⟨mid, hmid_lt⟩ := Fin.ext heq
            simpa [this] using hcmp
          · exact lt_trans hcmp (hf (show (⟨mid, hmid_lt⟩ : Fin n) < i by
              exact Fin.mk_lt_mk.mpr (by omega)))
        have hrec := ih (mid - lo) (by omega) lo mid (by omega) (by omega) hleft hright' rfl
        refine ⟨hrec.1, le_trans hrec.2.1 (by omega), hrec.2.2.1, hrec.2.2.2⟩
      · have hle_mid : f ⟨mid, hmid_lt⟩ ≤ x := le_of_not_gt hcmp
        have hleft' : ∀ i : Fin n, i.1 < mid + 1 → f i ≤ x := by
          intro i hi_lt
          by_cases heq : i.1 = mid
          · have : i = ⟨mid, hmid_lt⟩ := Fin.ext heq
            simpa [this] using hle_mid
          · exact le_trans (le_of_lt (hf (show i < ⟨mid, hmid_lt⟩ by
              exact Fin.mk_lt_mk.mpr (by omega)))) hle_mid
        have hrec := ih (hi - (mid + 1)) (by omega) (mid + 1) hi (by omega) hhi hleft' hright rfl
        refine ⟨le_trans (by omega) hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩
    · have heq : lo = hi := by omega
      subst heq
      exact ⟨le_refl _, le_refl _, hleft, hright⟩

/-- Correctness of `binarySearch` on any strictly increasing boundary array `f : Fin n → ℝ`:
every boundary before the returned index is `≤ x`, and every boundary at or after it is `> x`. -/
theorem binarySearch_correct {n : ℕ} {f : Fin n → ℝ} (hf : StrictMono f) (x : ℝ) :
    (binarySearch f x).1 ≤ n ∧
      (∀ i : Fin n, i.1 < (binarySearch f x).1 → f i ≤ x) ∧
      (∀ i : Fin n, (binarySearch f x).1 ≤ i.1 → x < f i) := by
  have h := binarySearchLoop_correct hf x 0 n (Nat.zero_le n) (le_refl n)
    (fun i hi ↦ (Nat.not_lt_zero _ hi).elim)
    (fun i hi ↦ (not_le_of_gt i.2 hi).elim)
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- On an `AxisPartition`, `binarySearch` returns the exact bin index `p.locateBin x`
(`main.tex:330`). -/
theorem binarySearch_eq_locateBin (p : AxisPartition) (x : ℝ) :
    (binarySearch (fun i : Fin p.boundaries.length ↦ p.boundaries[i.1]'i.2) x).1 =
      (p.locateBin x).1 := by
  set f : Fin p.boundaries.length → ℝ := fun i ↦ p.boundaries[i.1]'i.2
  have hf : StrictMono f := fun i j hij ↦ p.boundaries_lt_of_lt i.2 j.2 hij
  have hc := binarySearch_correct hf x
  set b : Fin p.numBins := ⟨(binarySearch f x).1, Nat.lt_succ_of_le hc.1⟩
  have hcont : p.binContains b x := by
    rw [AxisPartition.binContains_iff]
    refine ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩
    · have hi : b.1 - 1 < p.boundaries.length := by
        have := b.2; have := p.numBins_eq; omega
      exact hc.2.1 ⟨b.1 - 1, hi⟩ (Nat.sub_lt hpos zero_lt_one)
    · exact hc.2.2 ⟨b.1, hlt⟩ (le_refl _)
  have heq : b = p.locateBin x := (p.binContains_eq_locateBin_iff b x).mp hcont
  exact congrArg Fin.val heq

private theorem binarySearchLoop_comparisons_le_clog {n : ℕ} (f : Fin n → ℝ) (x : ℝ)
    (lo hi : ℕ) (hhi : hi ≤ n) :
    (binarySearchLoop f x lo hi hhi).2 ≤ Nat.clog 2 (hi - lo + 1) := by
  classical
  induction hlen : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ d ih =>
    unfold binarySearchLoop
    split_ifs with hlt
    · dsimp only
      set mid := (lo + hi) / 2
      have hclog : Nat.clog 2 (hi - lo + 1) = Nat.clog 2 ((hi - lo + 2) / 2) + 1 := by
        have hgt : 1 < hi - lo + 1 := by omega
        have hstep := Nat.clog_of_one_lt (by norm_num : 1 < 2) hgt
        simpa [Nat.add_assoc] using hstep
      split_ifs
      · have hrec := ih (mid - lo) (by omega) lo mid (by omega) rfl
        have hmono : Nat.clog 2 (mid - lo + 1) ≤ Nat.clog 2 ((hi - lo + 2) / 2) :=
          Nat.clog_mono_right 2 (by omega)
        rw [← hlen, hclog]
        exact Nat.add_le_add_right (le_trans hrec hmono) 1
      · have hrec := ih (hi - (mid + 1)) (by omega) (mid + 1) hi hhi rfl
        have hmono : Nat.clog 2 (hi - (mid + 1) + 1) ≤ Nat.clog 2 ((hi - lo + 2) / 2) :=
          Nat.clog_mono_right 2 (by omega)
        rw [← hlen, hclog]
        exact Nat.add_le_add_right (le_trans hrec hmono) 1
    · exact Nat.zero_le _

/-- Binary search on `n` sorted boundary coordinates (`n + 1` bins) performs at most
`⌈log₂(n + 1)⌉ = Nat.clog 2 (n + 1)` comparisons (`main.tex:330`). -/
theorem binarySearch_comparisons_le_clog {n : ℕ} (f : Fin n → ℝ) (x : ℝ) :
    (binarySearch f x).2 ≤ Nat.clog 2 (n + 1) := by
  simpa [binarySearch] using binarySearchLoop_comparisons_le_clog f x 0 n (le_refl n)

/-- Upper bound relating discrete ceiling logarithm `Nat.clog 2 m` to `Real.logb 2 m`:
for `m ≥ 1`, `Nat.clog 2 m ≤ Real.logb 2 m + 1`. -/
theorem nat_clog_two_le_logb_add_one {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) + 1 := by
  by_cases hm1 : m = 1
  · subst hm1
    simp
  · have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) (by omega)
    have hpow_lt : 2 ^ (Nat.clog 2 m - 1) < m :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
    have hpow_real : (2 : ℝ) ^ (Nat.clog 2 m - 1) < (m : ℝ) := by exact_mod_cast hpow_lt
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hpow_real
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
    have hcast : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    linarith

/-! ### Per-Cell B-Tree Complexity via `Cslib.DataStructure.BTree` (`main.tex:330`) -/

/-- Height bound for a well-formed per-cell `CellBTree` of minimum degree `t` holding at most `N`
vectors, directly invoking `Cslib.DataStructure.BTree.IsWF.height_le_log` (`main.tex:330`). -/
theorem cellBTree_height_le_log {α β : Type*} [LinearOrder α] {t N : ℕ}
    {tr : CellBTree α β} (h : Cslib.DataStructure.BTree.IsWF t tr) (hsize : tr.size ≤ N) :
    tr.height ≤ Nat.log t ((N + 1) / 2) + 1 :=
  le_trans h.height_le_log (Nat.add_le_add_right (Nat.log_mono_right (Nat.div_le_div_right
    (Nat.add_le_add_right hsize 1))) 1)

/-- Worst-case comparison complexity of B-tree insertion into a cell holding at most `N` vectors,
directly invoking `Cslib.DataStructure.BTree.countQueries_insertQ_le_log` (`main.tex:330`). -/
theorem cellBTree_insert_comparisons_le_log {α β : Type} [LinearOrder α] {t N : ℕ}
    {tr : CellBTree α β} (oracle : {ι : Type} → Cslib.Query.LEQuery α ι → ι)
    (h : Cslib.DataStructure.BTree.IsWF t tr) (hsize : tr.size ≤ N) (k : α) (v : β) :
    (Cslib.DataStructure.BTree.insertQ t k v tr).countQueries oracle ≤
      2 * t * (Nat.log t ((N + 1) / 2) + 1) :=
  le_trans (Cslib.DataStructure.BTree.countQueries_insertQ_le_log oracle h)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right
      (Nat.div_le_div_right (Nat.add_le_add_right hsize 1))) 1))

/-- Worst-case comparison complexity of B-tree erasion from a cell holding at most `N` vectors,
directly invoking `Cslib.DataStructure.BTree.countQueries_eraseQ_le_log` (`main.tex:330`). -/
theorem cellBTree_erase_comparisons_le_log {α β : Type} [LinearOrder α] {t N : ℕ}
    {tr : CellBTree α β} (oracle : {ι : Type} → Cslib.Query.LEQuery α ι → ι)
    (h : Cslib.DataStructure.BTree.IsWF t tr) (hsize : tr.size ≤ N) (k : α) :
    (Cslib.DataStructure.BTree.eraseQ t k tr).countQueries oracle ≤
      2 * t * (Nat.log t ((N + 1) / 2) + 1) :=
  le_trans (Cslib.DataStructure.BTree.countQueries_eraseQ_le_log oracle h)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right
      (Nat.div_le_div_right (Nat.add_le_add_right hsize 1))) 1))

private theorem nat_log_btree_le_real_log {t N : ℕ} (ht : 2 ≤ t) (hN : 2 ≤ N) :
    ((Nat.log t ((N + 1) / 2) + 1 : ℕ) : ℝ) ≤ (2 / Real.log 2) * Real.log (N : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf_pos : 0 < (N + 1) / 2 := by omega
  have hpow_le : 2 ^ Nat.log t ((N + 1) / 2) ≤ N := by
    calc
      2 ^ Nat.log t ((N + 1) / 2) ≤ t ^ Nat.log t ((N + 1) / 2) := Nat.pow_le_pow_left ht _
      _ ≤ (N + 1) / 2 := Nat.pow_log_le_self t (by omega)
      _ ≤ N := by omega
  have hpow_real : (2 : ℝ) ^ Nat.log t ((N + 1) / 2) ≤ (N : ℝ) := by exact_mod_cast hpow_le
  have hlog_step : (Nat.log t ((N + 1) / 2) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (by positivity) hpow_real
    simpa [Real.log_pow] using h
  have h1_le : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hsum : ((Nat.log t ((N + 1) / 2) + 1 : ℕ) : ℝ) * Real.log 2 ≤ 2 * Real.log (N : ℝ) := by
    push_cast
    linarith
  have hdiv := (le_div_iff₀ hlog2_pos).mpr hsum
  calc
    ((Nat.log t ((N + 1) / 2) + 1 : ℕ) : ℝ) ≤ (2 * Real.log (N : ℝ)) / Real.log 2 := hdiv
    _ = (2 / Real.log 2) * Real.log (N : ℝ) := by ring

/-- Real-logarithmic `O(log N)` comparison bound for `Cslib.DataStructure.BTree` insertion when
`N ≥ 2` (`main.tex:330`). -/
theorem cellBTree_insert_comparisons_le_real_log {α β : Type} [LinearOrder α] {t N : ℕ}
    {tr : CellBTree α β} (oracle : {ι : Type} → Cslib.Query.LEQuery α ι → ι)
    (h : Cslib.DataStructure.BTree.IsWF t tr) (hsize : tr.size ≤ N) (hN : 2 ≤ N)
    (k : α) (v : β) :
    ((Cslib.DataStructure.BTree.insertQ t k v tr).countQueries oracle : ℝ) ≤
      (4 * (t : ℝ) / Real.log 2) * Real.log (N : ℝ) := by
  have hnat : ((Cslib.DataStructure.BTree.insertQ t k v tr).countQueries oracle : ℝ) ≤
      (2 * (t : ℝ)) * ((Nat.log t ((N + 1) / 2) + 1 : ℕ) : ℝ) := by
    exact_mod_cast cellBTree_insert_comparisons_le_log oracle h hsize k v
  have hlog := nat_log_btree_le_real_log h.two_le hN
  calc
    ((Cslib.DataStructure.BTree.insertQ t k v tr).countQueries oracle : ℝ)
      ≤ (2 * (t : ℝ)) * ((Nat.log t ((N + 1) / 2) + 1 : ℕ) : ℝ) := hnat
    _ ≤ (2 * (t : ℝ)) * ((2 / Real.log 2) * Real.log (N : ℝ)) := by gcongr
    _ = (4 * (t : ℝ) / Real.log 2) * Real.log (N : ℝ) := by ring

/-- Real-logarithmic `O(log N)` comparison bound for `Cslib.DataStructure.BTree` erasion when
`N ≥ 2` (`main.tex:330`). -/
theorem cellBTree_erase_comparisons_le_real_log {α β : Type} [LinearOrder α] {t N : ℕ}
    {tr : CellBTree α β} (oracle : {ι : Type} → Cslib.Query.LEQuery α ι → ι)
    (h : Cslib.DataStructure.BTree.IsWF t tr) (hsize : tr.size ≤ N) (hN : 2 ≤ N)
    (k : α) :
    ((Cslib.DataStructure.BTree.eraseQ t k tr).countQueries oracle : ℝ) ≤
      (4 * (t : ℝ) / Real.log 2) * Real.log (N : ℝ) := by
  have hnat : ((Cslib.DataStructure.BTree.eraseQ t k tr).countQueries oracle : ℝ) ≤
      (2 * (t : ℝ)) * ((Nat.log t ((N + 1) / 2) + 1 : ℕ) : ℝ) := by
    exact_mod_cast cellBTree_erase_comparisons_le_log oracle h hsize k
  have hlog := nat_log_btree_le_real_log h.two_le hN
  calc
    ((Cslib.DataStructure.BTree.eraseQ t k tr).countQueries oracle : ℝ)
      ≤ (2 * (t : ℝ)) * ((Nat.log t ((N + 1) / 2) + 1 : ℕ) : ℝ) := hnat
    _ ≤ (2 * (t : ℝ)) * ((2 / Real.log 2) * Real.log (N : ℝ)) := by gcongr
    _ = (4 * (t : ℝ) / Real.log 2) * Real.log (N : ℝ) := by ring

/-! ### Appendix C.1: Worst-Case Complexity of Vector Insertion / Erasion (`main.tex:329-330`) -/

/-- Exact logarithmic identity from Appendix C.1:
`∑_{d=1}^D log(x_d) = log(∏_{d=1}^D x_d) = log X` (`main.tex:330`). -/
theorem sum_log_eq_log_prod {D : ℕ} {x : Fin D → ℝ} (hx : ∀ d, 0 < x d) :
    ∑ d : Fin D, Real.log (x d) = Real.log (totalCellsReal x) := by
  rw [totalCellsReal_eq, Real.log_prod (fun d _ ↦ ne_of_gt (hx d))]

/-- Base-2 logarithmic identity from Appendix C.1:
`∑_{d=1}^D log₂(x_d) = log₂(∏_{d=1}^D x_d) = log₂ X` (`main.tex:330`). -/
theorem sum_logb_eq_logb_prod {D : ℕ} {x : Fin D → ℝ} (hx : ∀ d, 0 < x d) :
    ∑ d : Fin D, Real.logb 2 (x d) = Real.logb 2 (totalCellsReal x) := by
  simp only [Real.logb, div_eq_mul_inv, ← Finset.sum_mul, sum_log_eq_log_prod hx]

/-- Worst-case vector insertion / erasion cost model from Appendix C.1:
`c₁ · (∑_{d=1}^D log x_d) + c₂ · log N` (`main.tex:330`). -/
noncomputable def vectorUpdateCost {D : ℕ} (c₁ c₂ : ℝ) (x : Fin D → ℝ) (N : ℝ) : ℝ :=
  c₁ * (∑ d : Fin D, Real.log (x d)) + c₂ * Real.log N

/-- Algebraic expression for `vectorUpdateCost`. -/
theorem vectorUpdateCost_eq {D : ℕ} (c₁ c₂ : ℝ) (x : Fin D → ℝ) (N : ℝ) :
    vectorUpdateCost c₁ c₂ x N = c₁ * (∑ d : Fin D, Real.log (x d)) + c₂ * Real.log N := by
  rfl

/-- Rewriting `vectorUpdateCost` in terms of `X = ∏_d x_d`:
`c₁ · log X + c₂ · log N` (`main.tex:330`). -/
theorem vectorUpdateCost_eq_log_totalCells {D : ℕ} {c₁ c₂ N : ℝ} {x : Fin D → ℝ}
    (hx : ∀ d, 0 < x d) :
    vectorUpdateCost c₁ c₂ x N = c₁ * Real.log (totalCellsReal x) + c₂ * Real.log N := by
  rw [vectorUpdateCost_eq, sum_log_eq_log_prod hx]

/-- Nonnegativity of `vectorUpdateCost` when `x_d ≥ 1`, `N ≥ 1`, and `c₁, c₂ ≥ 0`. -/
theorem vectorUpdateCost_nonneg {D : ℕ} {c₁ c₂ N : ℝ} {x : Fin D → ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hx : ∀ d, 1 ≤ x d) (hN : 1 ≤ N) :
    0 ≤ vectorUpdateCost c₁ c₂ x N := by
  rw [vectorUpdateCost_eq]
  have hsum : 0 ≤ ∑ d : Fin D, Real.log (x d) :=
    Finset.sum_nonneg fun d _ ↦ Real.log_nonneg (hx d)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
  positivity

/-- Appendix C.1 worst-case bound (`main.tex:330`): when `0 < X < N` and `c₁ ≥ 0`,
`vectorUpdateCost c₁ c₂ x N ≤ (c₁ + c₂) · log N`. -/
theorem vectorUpdateCost_le_of_totalCells_lt {D : ℕ} {c₁ c₂ N : ℝ} {x : Fin D → ℝ}
    (hc₁ : 0 ≤ c₁) (hx : ∀ d, 0 < x d) (hXN : totalCellsReal x < N) :
    vectorUpdateCost c₁ c₂ x N ≤ (c₁ + c₂) * Real.log N := by
  rw [vectorUpdateCost_eq_log_totalCells hx]
  have hXpos : 0 < totalCellsReal x := totalCellsReal_pos hx
  have hlog : Real.log (totalCellsReal x) ≤ Real.log N := Real.log_le_log hXpos (le_of_lt hXN)
  nlinarith

/-- Asymptotic `O(log N)` statement for Appendix C.1 (`main.tex:330`):
along any parameter family where eventually `x_d ≥ 1` and `X < N`, the worst-case vector
insertion / erasion cost is `O(log N)`. -/
theorem vectorUpdateCost_isBigO {ι : Type*} {l : Filter ι} {D : ℕ} (c₁ c₂ : ℝ)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (x : ι → Fin D → ℝ) (N : ι → ℝ)
    (hvalid : ∀ᶠ i in l, (∀ d, 1 ≤ x i d) ∧ totalCellsReal (x i) < N i) :
    (fun i ↦ vectorUpdateCost c₁ c₂ (x i) (N i)) =O[l] (fun i ↦ Real.log (N i)) := by
  refine Asymptotics.IsBigO.of_bound (c₁ + c₂) ?_
  filter_upwards [hvalid] with i ⟨hx1, hXN⟩
  have hxpos : ∀ d, 0 < x i d := fun d ↦ lt_of_lt_of_le zero_lt_one (hx1 d)
  have hXge1 : 1 ≤ totalCellsReal (x i) := by
    have hlogX : 0 ≤ Real.log (totalCellsReal (x i)) := by
      rw [← sum_log_eq_log_prod hxpos]
      exact Finset.sum_nonneg fun d _ ↦ Real.log_nonneg (hx1 d)
    exact (Real.log_nonneg_iff (totalCellsReal_pos hxpos)).mp hlogX
  have hNge1 : 1 ≤ N i := le_of_lt (lt_of_le_of_lt hXge1 hXN)
  have hnonneg := vectorUpdateCost_nonneg hc₁ hc₂ hx1 hNge1
  have hlogN_nonneg : 0 ≤ Real.log (N i) := Real.log_nonneg hNge1
  have hle := vectorUpdateCost_le_of_totalCells_lt (c₂ := c₂) hc₁ hxpos hXN
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hlogN_nonneg]
  exact hle

/-- Concrete end-to-end discrete comparison bound for Appendix C.1 (`main.tex:330`):
performing binary search on every axis of a `GridIndex D` to locate the target cell plus
inserting into (or erasing from) a well-formed `Cslib.DataStructure.BTree` holding at most `N`
elements takes at most `log₂ X + D + (4 t / log 2) · log N` comparisons (which is
`≤ D + (1 + 4 t) · log₂ N` whenever `X < N`). -/
theorem concrete_vector_insert_comparisons_le {D t N : ℕ} {α β : Type} [LinearOrder α]
    (G : GridIndex D) (v : Fin D → ℝ) {tr : CellBTree α β}
    (oracle : {ι : Type} → Cslib.Query.LEQuery α ι → ι)
    (hwf : Cslib.DataStructure.BTree.IsWF t tr) (hsize : tr.size ≤ N) (hN : 2 ≤ N)
    (k : α) (val : β) :
    ((∑ d : Fin D,
        (binarySearch (fun i : Fin (G.partitions d).boundaries.length ↦
          (G.partitions d).boundaries[i.1]'i.2) (v d)).2 : ℕ) : ℝ) +
      ((Cslib.DataStructure.BTree.insertQ t k val tr).countQueries oracle : ℝ) ≤
      Real.logb 2 (G.totalCells : ℝ) + (D : ℝ) +
        (4 * (t : ℝ) / Real.log 2) * Real.log (N : ℝ) := by
  have hbin : ((∑ d : Fin D,
      (binarySearch (fun i : Fin (G.partitions d).boundaries.length ↦
        (G.partitions d).boundaries[i.1]'i.2) (v d)).2 : ℕ) : ℝ) ≤
      Real.logb 2 (G.totalCells : ℝ) + (D : ℝ) := by
    push_cast
    have hstep : ∀ d : Fin D,
        ((binarySearch (fun i : Fin (G.partitions d).boundaries.length ↦
          (G.partitions d).boundaries[i.1]'i.2) (v d)).2 : ℝ) ≤
          Real.logb 2 ((G.partitions d).numBins : ℝ) + 1 := by
      intro d
      have h1 : ((binarySearch (fun i : Fin (G.partitions d).boundaries.length ↦
          (G.partitions d).boundaries[i.1]'i.2) (v d)).2 : ℝ) ≤
          (Nat.clog 2 (G.partitions d).numBins : ℝ) := by
        exact_mod_cast binarySearch_comparisons_le_clog _ (v d)
      exact le_trans h1 (nat_clog_two_le_logb_add_one (G.partitions d).numBins_pos)
    calc
      ∑ d : Fin D,
          ((binarySearch (fun i : Fin (G.partitions d).boundaries.length ↦
            (G.partitions d).boundaries[i.1]'i.2) (v d)).2 : ℝ)
        ≤ ∑ d : Fin D, (Real.logb 2 ((G.partitions d).numBins : ℝ) + 1) :=
            Finset.sum_le_sum fun d _ ↦ hstep d
      _ = (∑ d : Fin D, Real.logb 2 ((G.partitions d).numBins : ℝ)) + (D : ℝ) := by
            rw [Finset.sum_add_distrib]
            simp
      _ = Real.logb 2 (G.totalCells : ℝ) + (D : ℝ) := by
            have hx : ∀ d : Fin D, (0 : ℝ) < ((G.partitions d).numBins : ℝ) := fun d ↦ by
              exact_mod_cast (G.partitions d).numBins_pos
            have hprod := sum_logb_eq_logb_prod hx
            rw [totalCellsReal_eq] at hprod
            rw [hprod, G.totalCells_eq, Nat.cast_prod]
  have hbt := cellBTree_insert_comparisons_le_real_log oracle hwf hsize hN k val
  linarith

/-! ### Appendix C.2: Worst-Case Complexity of Cell Re-Partition (`main.tex:340-351`) -/

/-- Empty-cell insertion/deletion cost on axis `d`: `X / x_d + X` (`main.tex:350`). -/
noncomputable def emptyCellSlideCost (X x_d : ℝ) : ℝ :=
  X / x_d + X

/-- Algebraic expression for `emptyCellSlideCost`. -/
theorem emptyCellSlideCost_eq (X x_d : ℝ) : emptyCellSlideCost X x_d = X / x_d + X := by
  rfl

/-- Appendix C.2 empty-cell bound (`main.tex:350`): for `X ≥ 0` and `x_d ≥ 1`,
`X / x_d + X ≤ 2 X`. -/
theorem emptyCellSlideCost_le_two_mul {X x_d : ℝ} (hX : 0 ≤ X) (hx : 1 ≤ x_d) :
    emptyCellSlideCost X x_d ≤ 2 * X := by
  rw [emptyCellSlideCost_eq]
  have hdiv : X / x_d ≤ X := div_le_self hX hx
  linarith

/-- Worst-case cost of a split or merge re-partition on axis `d`:
`c₁ · (X / x_d + X) + c₂ · (2N / x_d) · log N` (`main.tex:350`). -/
noncomputable def splitMergeWorstCost (c₁ c₂ X N x_d : ℝ) : ℝ :=
  c₁ * emptyCellSlideCost X x_d + c₂ * (2 * N / x_d) * Real.log N

/-- Algebraic expression for `splitMergeWorstCost`. -/
theorem splitMergeWorstCost_eq (c₁ c₂ X N x_d : ℝ) :
    splitMergeWorstCost c₁ c₂ X N x_d =
      c₁ * emptyCellSlideCost X x_d + c₂ * (2 * N / x_d) * Real.log N := by
  rfl

/-- Worst-case cost of an equalize re-partition on axis `d`:
`c₂ · (2N / x_d) · log N` (`main.tex:350`). -/
noncomputable def equalizeWorstCost (c₂ N x_d : ℝ) : ℝ :=
  c₂ * (2 * N / x_d) * Real.log N

/-- Algebraic expression for `equalizeWorstCost`. -/
theorem equalizeWorstCost_eq (c₂ N x_d : ℝ) :
    equalizeWorstCost c₂ N x_d = c₂ * (2 * N / x_d) * Real.log N := by
  rfl

/-- Nonnegativity of `splitMergeWorstCost`. -/
theorem splitMergeWorstCost_nonneg {c₁ c₂ X N x_d : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hX : 0 ≤ X) (hN : 1 ≤ N) (hx : 0 < x_d) :
    0 ≤ splitMergeWorstCost c₁ c₂ X N x_d := by
  rw [splitMergeWorstCost_eq, emptyCellSlideCost_eq]
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
  positivity

/-- Appendix C.2 worst-case bound for split and merge (`main.tex:350`):
for `c₁ ≥ 0`, `X ≥ 0`, `x_d ≥ 1`,
`splitMergeWorstCost c₁ c₂ X N x_d ≤ 2 c₁ · X + 2 c₂ · (N / x_d) · log N`. -/
theorem splitMergeWorstCost_le {c₁ c₂ X N x_d : ℝ}
    (hc₁ : 0 ≤ c₁) (hX : 0 ≤ X) (hx : 1 ≤ x_d) :
    splitMergeWorstCost c₁ c₂ X N x_d ≤ 2 * c₁ * X + 2 * c₂ * (N / x_d) * Real.log N := by
  rw [splitMergeWorstCost_eq]
  have hslide := emptyCellSlideCost_le_two_mul hX hx
  have h1 : c₁ * emptyCellSlideCost X x_d ≤ 2 * c₁ * X := by nlinarith
  have h2 : c₂ * (2 * N / x_d) * Real.log N = 2 * c₂ * (N / x_d) * Real.log N := by ring
  linarith

/-- Equalize does not slide cells, so its worst-case cost is bounded by `splitMergeWorstCost`
(`main.tex:350`). -/
theorem equalizeWorstCost_le_splitMergeWorstCost {c₁ c₂ X N x_d : ℝ}
    (hc₁ : 0 ≤ c₁) (hX : 0 ≤ X) (hx : 0 < x_d) :
    equalizeWorstCost c₂ N x_d ≤ splitMergeWorstCost c₁ c₂ X N x_d := by
  rw [equalizeWorstCost_eq, splitMergeWorstCost_eq, emptyCellSlideCost_eq]
  have hslide : 0 ≤ c₁ * (X / x_d + X) := by positivity
  linarith

/-- Asymptotic `O(X + (N / x_d) log N)` bound for split and merge (`main.tex:350`). -/
theorem splitMergeWorstCost_isBigO {ι : Type*} {l : Filter ι} (c₁ c₂ : ℝ)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (X N x_d : ι → ℝ)
    (hvalid : ∀ᶠ i in l, 0 ≤ X i ∧ 1 ≤ N i ∧ 1 ≤ x_d i) :
    (fun i ↦ splitMergeWorstCost c₁ c₂ (X i) (N i) (x_d i)) =O[l]
      (fun i ↦ X i + (N i / x_d i) * Real.log (N i)) := by
  refine Asymptotics.IsBigO.of_bound (2 * max c₁ c₂) ?_
  filter_upwards [hvalid] with i ⟨hX, hN, hx⟩
  have hxpos : 0 < x_d i := lt_of_lt_of_le zero_lt_one hx
  have hlogN : 0 ≤ Real.log (N i) := Real.log_nonneg hN
  have hterm : 0 ≤ (N i / x_d i) * Real.log (N i) := by positivity
  have hnonneg := splitMergeWorstCost_nonneg hc₁ hc₂ hX hN hxpos
  have hle := splitMergeWorstCost_le (c₂ := c₂) (N := N i) hc₁ hX hx
  have hm₁ : c₁ ≤ max c₁ c₂ := le_max_left c₁ c₂
  have hm₂ : c₂ ≤ max c₁ c₂ := le_max_right c₁ c₂
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
  nlinarith

/-- Asymptotic `O((N / x_d) log N)` bound for equalize (`main.tex:350`). -/
theorem equalizeWorstCost_isBigO {ι : Type*} {l : Filter ι} (c₂ : ℝ) (hc₂ : 0 ≤ c₂)
    (N x_d : ι → ℝ)
    (hvalid : ∀ᶠ i in l, 1 ≤ N i ∧ 0 < x_d i) :
    (fun i ↦ equalizeWorstCost c₂ (N i) (x_d i)) =O[l]
      (fun i ↦ (N i / x_d i) * Real.log (N i)) := by
  refine Asymptotics.IsBigO.of_bound (2 * c₂) ?_
  filter_upwards [hvalid] with i ⟨hN, hx⟩
  have hlogN : 0 ≤ Real.log (N i) := Real.log_nonneg hN
  have hterm : 0 ≤ (N i / x_d i) * Real.log (N i) := by positivity
  have heq : equalizeWorstCost c₂ (N i) (x_d i) = 2 * c₂ * ((N i / x_d i) * Real.log (N i)) := by
    rw [equalizeWorstCost_eq]; ring
  rw [heq, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hterm]

end Papers.arxiv_2411_09205

end
