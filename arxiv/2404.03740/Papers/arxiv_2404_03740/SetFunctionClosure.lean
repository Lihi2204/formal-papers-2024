module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Michael Hibbard, Takashi
   Tanaka, Ufuk Topcu, Abolfazl Hashemi, "Randomized Greedy Methods for Weak Submodular Sensor
   Selection with Robustness Considerations", arXiv:2404.03740 (arXiv:2404.03740v2),
   https://arxiv.org/abs/2404.03740, DOI: https://doi.org/10.1016/j.automatica.2024.111984.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03740.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Lemmas

/-!
# Weak-Submodular Closure Operations and Benchmark Set Functions

This module proves closure of weak submodularity under nonnegative weighted sums, arbitrary real
threshold truncations, and multi-objective truncated averages, together with non-degenerate
weak-submodular and infinite-ratio benchmark set functions.

## Main declarations

* `Papers.arxiv_2404_03740.isWeakSubmodular_sum_mul`,
  `Papers.arxiv_2404_03740.weakSubmodularityConst_sum_mul_le`,
  `Papers.arxiv_2404_03740.weakSubmodularityConst_sum_mul_le_sum`,
  `Papers.arxiv_2404_03740.isWeakSubmodular_mean`
* `Papers.arxiv_2404_03740.truncSetFn`, `Papers.arxiv_2404_03740.IsWeakSubmodular.truncSetFn`,
  `Papers.arxiv_2404_03740.IsWeakSubmodular.weakSubmodularityConst_truncSetFn_le`
* `Papers.arxiv_2404_03740.avgTruncSetFn`, `Papers.arxiv_2404_03740.k_le_avgTruncSetFn_iff`,
  `Papers.arxiv_2404_03740.avgTruncSetFn_eq_iff`,
  `Papers.arxiv_2404_03740.isWeakSubmodular_avgTruncSetFn`,
  `Papers.arxiv_2404_03740.weakSubmodularityConst_avgTruncSetFn_le`
* `Papers.arxiv_2404_03740.synergySetFn`,
  `Papers.arxiv_2404_03740.weakSubmodularityConst_synergySetFn_fin_two`,
  `Papers.arxiv_2404_03740.not_isSubmodular_synergySetFn_fin_two`,
  `Papers.arxiv_2404_03740.pairSynergyFinTwo`,
  `Papers.arxiv_2404_03740.ewsc_pairSynergyFinTwo`,
  `Papers.arxiv_2404_03740.not_isWeakSubmodular_pairSynergyFinTwo`

## Source correspondence

Formalizes `\label{thm:ws-sum}` (`main.tex:788–791`), `\label{thm:ws-truncation}`
(`main.tex:812–838`), multi-objective truncated-average saturation (`main.tex:743, 784, 856`), and
benchmark examples for `\label{def:weak-sub}` (`main.tex:243–258`) from
`main.tex` (`arXiv:2404.03740v2`).

## Formalization Notes

* Note: `\label{thm:ws-truncation}` (`main.tex:813`) writes `k ≤ 0` when introducing
  `$f_{(k)}(\mathcal{S}) := \min\{f(\mathcal{S}), k\}$`; `IsWeakSubmodular.truncSetFn`
  establishes weak submodularity for every real threshold `k : ℝ`.
-/

@[expose] public section

namespace Papers.arxiv_2404_03740

open scoped ENNReal

/-! ### Conic combinations, threshold truncation, and multi-objective truncated averages -/

section ConicAndTruncation

private lemma marginalReturn_sum_mul {E ι : Type*} [DecidableEq E] [Fintype ι] (a : ι → ℝ)
    (f : ι → Finset E → ℝ) (j : E) (S : Finset E) :
    marginalReturn (fun T ↦ ∑ i, a i * f i T) j S =
      ∑ i, a i * marginalReturn (f i) j S := by
  simp only [marginalReturn_def, ← Finset.sum_sub_distrib, mul_sub]

variable {E : Type*} [Fintype E] [DecidableEq E]

private lemma sum_mul_marginalReturn_le {ι : Type*} [Fintype ι] {a : ι → ℝ} {f : ι → Finset E → ℝ}
    {W : ℝ} (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, IsWeakSubmodular (f i))
    (hW : ∀ i, weakSubmodularityConst (f i) ≤ W) {S T : Finset E} (hST : S ⊆ T) {j : E}
    (hj : j ∉ T) :
    marginalReturn (fun U ↦ ∑ i, a i * f i U) j T ≤
      W * marginalReturn (fun U ↦ ∑ i, a i * f i U) j S := by
  rw [marginalReturn_sum_mul, marginalReturn_sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := (hf i).marginalReturn_le_mul_of_le (hW i) hST hj
  exact (mul_le_mul_of_nonneg_left hi (ha i)).trans_eq (mul_left_comm (a i) W _)

/-- Any finite nonnegative weighted sum `S ↦ ∑ i, a i * f i S` of weak-submodular set functions is
weak submodular. -/
theorem isWeakSubmodular_sum_mul {ι : Type*} [Fintype ι] {a : ι → ℝ} {f : ι → Finset E → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, IsWeakSubmodular (f i)) :
    IsWeakSubmodular (fun S ↦ ∑ i, a i * f i S) := by
  refine isWeakSubmodular_iff_exists_bound.mpr ⟨fun S T hST ↦ ?_,
    ∑ i, weakSubmodularityConst (f i),
    Finset.sum_nonneg fun i _ ↦ weakSubmodularityConst_nonneg (f i),
    fun S T hST j hj ↦ sum_mul_marginalReturn_le ha hf
      (fun i ↦ Finset.single_le_sum (fun k _ ↦ weakSubmodularityConst_nonneg (f k))
        (Finset.mem_univ i)) hST hj⟩
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ((hf i).monotone hST) (ha i)

/-- If each `f i` is weak submodular with `weakSubmodularityConst (f i) ≤ W` (`0 ≤ W`) and
`0 ≤ a i`, then the nonnegative weighted sum `S ↦ ∑ i, a i * f i S` also has
`weakSubmodularityConst` at most `W`. -/
theorem weakSubmodularityConst_sum_mul_le {ι : Type*} [Fintype ι] {a : ι → ℝ}
    {f : ι → Finset E → ℝ} {W : ℝ} (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, IsWeakSubmodular (f i))
    (hW0 : 0 ≤ W) (hW : ∀ i, weakSubmodularityConst (f i) ≤ W) :
    weakSubmodularityConst (fun S ↦ ∑ i, a i * f i S) ≤ W :=
  IsWeakSubmodular.weakSubmodularityConst_le hW0 fun _ _ hST _ hj ↦
    sum_mul_marginalReturn_le ha hf hW hST hj

/-- The weak-submodularity constant of a nonnegative weighted sum `S ↦ ∑ i, a i * f i S` of
weak-submodular set functions is at most the sum `∑ i, weakSubmodularityConst (f i)`. -/
theorem weakSubmodularityConst_sum_mul_le_sum {ι : Type*} [Fintype ι] {a : ι → ℝ}
    {f : ι → Finset E → ℝ} (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, IsWeakSubmodular (f i)) :
    weakSubmodularityConst (fun S ↦ ∑ i, a i * f i S) ≤
      ∑ i, weakSubmodularityConst (f i) :=
  weakSubmodularityConst_sum_mul_le ha hf
    (Finset.sum_nonneg fun i _ ↦ weakSubmodularityConst_nonneg (f i))
    fun i ↦ Finset.single_le_sum (fun k _ ↦ weakSubmodularityConst_nonneg (f k))
      (Finset.mem_univ i)

/-- Arithmetic mean `(n : ℝ)⁻¹ * ∑ i : Fin n, f i S` of weak-submodular set functions is weak
submodular. -/
theorem isWeakSubmodular_mean {n : ℕ} {f : Fin n → Finset E → ℝ}
    (hf : ∀ i, IsWeakSubmodular (f i)) :
    IsWeakSubmodular (fun S ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i S) := by
  have heq : (fun S ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i S) =
      fun S ↦ ∑ i : Fin n, (n : ℝ)⁻¹ * f i S :=
    funext fun S ↦ Finset.mul_sum _ _ _
  rw [heq]
  exact isWeakSubmodular_sum_mul (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n)) hf

end ConicAndTruncation

section TruncationDefs
variable {E : Type*}

/-- Threshold truncation `f_{(k)}(S) = min (f S) k` of a real-valued set function `f` at level
`k : ℝ`. -/
def truncSetFn (f : Finset E → ℝ) (k : ℝ) (S : Finset E) : ℝ :=
  min (f S) k

/-- Unapplied definitional formula for `truncSetFn`. -/
theorem truncSetFn_def (f : Finset E → ℝ) (k : ℝ) :
    truncSetFn f k = fun S ↦ min (f S) k := rfl

/-- Pointwise evaluation of `truncSetFn`. -/
@[simp, grind =] theorem truncSetFn_apply (f : Finset E → ℝ) (k : ℝ) (S : Finset E) :
    truncSetFn f k S = min (f S) k := rfl

/-- Truncating a monotone set function at any real threshold `k` preserves monotonicity. -/
theorem monotone_truncSetFn {f : Finset E → ℝ} (hf : Monotone f) (k : ℝ) :
    Monotone (truncSetFn f k) :=
  fun _ _ hST ↦ min_le_min_right k (hf hST)

/-- Truncating a monotone submodular set function at any real threshold `k` preserves
submodularity. -/
theorem isSubmodular_truncSetFn_of_monotone [DecidableEq E] {f : Finset E → ℝ}
    (hf_sub : TauCeti.IsSubmodular f) (hf_mono : Monotone f) (k : ℝ) :
    TauCeti.IsSubmodular (truncSetFn f k) := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro S T hST j hj
  simp only [marginalReturn_def, truncSetFn_apply]
  by_cases hkT : k ≤ f T
  · have hkTj : k ≤ f (insert j T) := hkT.trans (hf_mono (Finset.subset_insert j T))
    rw [min_eq_right hkTj, min_eq_right hkT, sub_self]
    exact sub_nonneg.mpr ((monotone_truncSetFn hf_mono k) (Finset.subset_insert j S))
  · push Not at hkT
    have hkS : f S ≤ k := (hf_mono hST).trans hkT.le
    rw [min_eq_left hkT.le, min_eq_left hkS]
    by_cases hkSj : f (insert j S) ≤ k
    · rw [min_eq_left hkSj]
      have hmin : min (f (insert j T)) k - f T ≤ f (insert j T) - f T :=
        sub_le_sub_right (min_le_left _ _) _
      exact hmin.trans (by
        simpa only [marginalReturn_def] using hf_sub.marginalReturn_le_of_subset hST hj)
    · push Not at hkSj
      have hkTj : k ≤ f (insert j T) :=
        hkSj.le.trans (hf_mono (Finset.insert_subset_insert j hST))
      rw [min_eq_right hkSj.le, min_eq_right hkTj]
      exact sub_le_sub_left (hf_mono hST) k

end TruncationDefs

section TruncationWeakSubmodular
variable {E : Type*} [Fintype E] [DecidableEq E]

private lemma marginalReturn_truncSetFn_le {f : Finset E → ℝ} (hf : IsWeakSubmodular f) (k : ℝ)
    {S T : Finset E} (hST : S ⊆ T) {j : E} (hj : j ∉ T) :
    marginalReturn (truncSetFn f k) j T ≤
      max (weakSubmodularityConst f) 1 * marginalReturn (truncSetFn f k) j S := by
  have hW0 : 0 ≤ max (weakSubmodularityConst f) 1 := zero_le_one.trans (le_max_right _ _)
  have hS_nonneg : 0 ≤ marginalReturn (truncSetFn f k) j S :=
    (monotone_truncSetFn hf.monotone k).marginalReturn_nonneg j S
  by_cases hkT : k ≤ f T
  · have hkTj : k ≤ f (insert j T) := hkT.trans (hf.monotone (Finset.subset_insert j T))
    have hT0 : marginalReturn (truncSetFn f k) j T = 0 := by
      rw [marginalReturn_def, truncSetFn_apply, truncSetFn_apply, min_eq_right hkTj,
        min_eq_right hkT, sub_self]
    rw [hT0]
    exact mul_nonneg hW0 hS_nonneg
  · push Not at hkT
    have hkS : f S ≤ k := (hf.monotone hST).trans hkT.le
    by_cases hkSj : f (insert j S) ≤ k
    · have hS_eq : marginalReturn (truncSetFn f k) j S = marginalReturn f j S := by
        rw [marginalReturn_def, marginalReturn_def, truncSetFn_apply, truncSetFn_apply,
          min_eq_left hkSj, min_eq_left hkS]
      have hT_le : marginalReturn (truncSetFn f k) j T ≤ marginalReturn f j T := by
        rw [marginalReturn_def, marginalReturn_def, truncSetFn_apply, truncSetFn_apply,
          min_eq_left hkT.le]
        exact sub_le_sub_right (min_le_left _ _) _
      rw [hS_eq]
      exact hT_le.trans (hf.marginalReturn_le_mul_of_le (le_max_left _ _) hST hj)
    · push Not at hkSj
      have hkTj : k ≤ f (insert j T) :=
        hkSj.le.trans (hf.monotone (Finset.insert_subset_insert j hST))
      have hT_eq : marginalReturn (truncSetFn f k) j T = k - f T := by
        rw [marginalReturn_def, truncSetFn_apply, truncSetFn_apply, min_eq_right hkTj,
          min_eq_left hkT.le]
      have hS_eq : marginalReturn (truncSetFn f k) j S = k - f S := by
        rw [marginalReturn_def, truncSetFn_apply, truncSetFn_apply, min_eq_right hkSj.le,
          min_eq_left hkS]
      rw [hT_eq, hS_eq]
      have h1 : k - f T ≤ 1 * (k - f S) := by
        rw [one_mul]
        exact sub_le_sub_left (hf.monotone hST) k
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hkS))

namespace IsWeakSubmodular

/-- Truncating any weak-submodular set function `f` at any real threshold `k : ℝ` yields a
weak-submodular set function. -/
theorem truncSetFn {f : Finset E → ℝ} (hf : IsWeakSubmodular f) (k : ℝ) :
    IsWeakSubmodular (Papers.arxiv_2404_03740.truncSetFn f k) :=
  isWeakSubmodular_iff_exists_bound.mpr ⟨monotone_truncSetFn hf.monotone k,
    max (weakSubmodularityConst f) 1, zero_le_one.trans (le_max_right _ _),
    fun _ _ hST _ hj ↦ marginalReturn_truncSetFn_le hf k hST hj⟩

/-- Quantitative weak-submodularity constant bound for threshold truncation: for every `k : ℝ`,
`weakSubmodularityConst (truncSetFn f k) ≤ max (weakSubmodularityConst f) 1`. -/
theorem weakSubmodularityConst_truncSetFn_le {f : Finset E → ℝ} (hf : IsWeakSubmodular f)
    (k : ℝ) :
    weakSubmodularityConst (Papers.arxiv_2404_03740.truncSetFn f k) ≤
      max (weakSubmodularityConst f) 1 :=
  weakSubmodularityConst_le (zero_le_one.trans (le_max_right _ _))
    fun _ _ hST _ hj ↦ marginalReturn_truncSetFn_le hf k hST hj

end IsWeakSubmodular

end TruncationWeakSubmodular

section AvgTruncSetFn
variable {E : Type*}

/-- Multi-objective truncated average `\bar{f}_{(k)}(S) = n⁻¹ * ∑ i : Fin n, min (f i S) k` across
a finite family of `n` real-valued set functions at threshold `k : ℝ`. -/
noncomputable def avgTruncSetFn {n : ℕ} (f : Fin n → Finset E → ℝ) (k : ℝ) (S : Finset E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, min (f i S) k

/-- Unapplied definitional formula for `avgTruncSetFn`. -/
theorem avgTruncSetFn_def {n : ℕ} (f : Fin n → Finset E → ℝ) (k : ℝ) :
    avgTruncSetFn f k = fun S ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, min (f i S) k := rfl

/-- Pointwise evaluation of `avgTruncSetFn`. -/
@[simp, grind =] theorem avgTruncSetFn_apply {n : ℕ} (f : Fin n → Finset E → ℝ) (k : ℝ)
    (S : Finset E) :
    avgTruncSetFn f k S = (n : ℝ)⁻¹ * ∑ i : Fin n, min (f i S) k := rfl

/-- Expansion of `avgTruncSetFn` as a uniform weighted sum of `truncSetFn (f i) k`. -/
theorem avgTruncSetFn_eq_sum_truncSetFn {n : ℕ} (f : Fin n → Finset E → ℝ) (k : ℝ)
    (S : Finset E) :
    avgTruncSetFn f k S = ∑ i : Fin n, (n : ℝ)⁻¹ * truncSetFn (f i) k S := by
  rw [avgTruncSetFn_apply, Finset.mul_sum]
  rfl

/-- If every `f i` vanishes on `∅` and `0 ≤ k`, then `avgTruncSetFn f k ∅ = 0`. -/
theorem avgTruncSetFn_empty {n : ℕ} {f : Fin n → Finset E → ℝ} {k : ℝ}
    (hf0 : ∀ i, f i ∅ = 0) (hk : 0 ≤ k) :
    avgTruncSetFn f k ∅ = 0 := by
  rw [avgTruncSetFn_apply, Finset.sum_eq_zero fun i _ ↦ ?_, mul_zero]
  rw [hf0 i, min_eq_left hk]

/-- When `0 < n`, `avgTruncSetFn f k S` never exceeds the truncation threshold `k`. -/
theorem avgTruncSetFn_le {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) (k : ℝ)
    (S : Finset E) :
    avgTruncSetFn f k S ≤ k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : ∑ i : Fin n, min (f i S) k ≤ (n : ℝ) * k :=
    (Finset.sum_le_sum fun i _ ↦ min_le_right (f i S) k).trans_eq (by simp)
  rw [avgTruncSetFn_apply]
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)).trans_eq
    (inv_mul_cancel_left₀ hn_pos.ne' k)

/-- **Saturation equivalence (inequality form)**: for `0 < n`, `k ≤ avgTruncSetFn f k S` holds if
and only if `k ≤ f i S` for every objective `i : Fin n`. -/
theorem k_le_avgTruncSetFn_iff {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ} {k : ℝ}
    {S : Finset E} :
    k ≤ avgTruncSetFn f k S ↔ ∀ i : Fin n, k ≤ f i S := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨fun hle i ↦ ?_, fun hall ↦ ?_⟩
  · by_contra! hlt
    have hstrict : ∑ j : Fin n, min (f j S) k < ∑ _j : Fin n, k :=
      Finset.sum_lt_sum (fun j _ ↦ min_le_right (f j S) k)
        ⟨i, Finset.mem_univ i, min_lt_iff.mpr (Or.inl hlt)⟩
    have havg_lt : avgTruncSetFn f k S < k := by
      rw [avgTruncSetFn_apply]
      have hmul := mul_lt_mul_of_pos_left hstrict (inv_pos.mpr hn_pos)
      simpa [inv_mul_cancel_left₀ hn_pos.ne'] using hmul
    exact havg_lt.not_ge hle
  · have hsum : ∑ i : Fin n, min (f i S) k = (n : ℝ) * k := by
      calc
        ∑ i : Fin n, min (f i S) k = ∑ _i : Fin n, k :=
          Finset.sum_congr rfl fun i _ ↦ min_eq_right (hall i)
        _ = (n : ℝ) * k := by simp
    rw [avgTruncSetFn_apply, hsum, inv_mul_cancel_left₀ hn_pos.ne']

/-- **Saturation equivalence (equality form)**: for `0 < n`, `avgTruncSetFn f k S = k` holds if and
only if `k ≤ f i S` for every objective `i : Fin n`. -/
theorem avgTruncSetFn_eq_iff {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ} {k : ℝ}
    {S : Finset E} :
    avgTruncSetFn f k S = k ↔ ∀ i : Fin n, k ≤ f i S :=
  ⟨fun heq ↦ (k_le_avgTruncSetFn_iff hn).mp heq.ge,
    fun hall ↦ le_antisymm (avgTruncSetFn_le hn f k S) ((k_le_avgTruncSetFn_iff hn).mpr hall)⟩

/-- If every `f i` is monotone and submodular, then `avgTruncSetFn f k` is submodular for every
threshold `k : ℝ`. -/
theorem isSubmodular_avgTruncSetFn [DecidableEq E] {n : ℕ} {f : Fin n → Finset E → ℝ}
    (hf_mono : ∀ i, Monotone (f i)) (hf_sub : ∀ i, TauCeti.IsSubmodular (f i)) (k : ℝ) :
    TauCeti.IsSubmodular (avgTruncSetFn f k) := by
  have heq : avgTruncSetFn f k = fun S ↦ ∑ i : Fin n, (n : ℝ)⁻¹ • truncSetFn (f i) k S :=
    funext fun S ↦ by simpa [smul_eq_mul] using avgTruncSetFn_eq_sum_truncSetFn f k S
  rw [heq]
  have hsum : ∀ s : Finset (Fin n),
      TauCeti.IsSubmodular (fun S ↦ ∑ i ∈ s, (n : ℝ)⁻¹ • truncSetFn (f i) k S) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      simpa using TauCeti.isSubmodular_const (0 : ℝ)
    | @insert i s' hi ih =>
      have hterm : TauCeti.IsSubmodular (fun S ↦ (n : ℝ)⁻¹ • truncSetFn (f i) k S) :=
        (isSubmodular_truncSetFn_of_monotone (hf_sub i) (hf_mono i) k).smul
          (inv_nonneg.mpr (Nat.cast_nonneg n))
      simpa only [Finset.sum_insert hi] using hterm.add ih
  exact hsum Finset.univ

/-- If every objective `f i` is weak submodular on `[Fintype E]`, then `avgTruncSetFn f k` is weak
submodular for every threshold `k : ℝ`. -/
theorem isWeakSubmodular_avgTruncSetFn [Fintype E] [DecidableEq E] {n : ℕ}
    {f : Fin n → Finset E → ℝ} (hf : ∀ i, IsWeakSubmodular (f i)) (k : ℝ) :
    IsWeakSubmodular (avgTruncSetFn f k) := by
  have heq : avgTruncSetFn f k = fun S ↦ ∑ i : Fin n, (n : ℝ)⁻¹ * truncSetFn (f i) k S :=
    funext (avgTruncSetFn_eq_sum_truncSetFn f k)
  rw [heq]
  exact isWeakSubmodular_sum_mul (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n))
    fun i ↦ (hf i).truncSetFn k

/-- If every objective `f i` is weak submodular with `weakSubmodularityConst (f i) ≤ W` and
`1 ≤ W`, then `weakSubmodularityConst (avgTruncSetFn f k) ≤ W`. -/
theorem weakSubmodularityConst_avgTruncSetFn_le [Fintype E] [DecidableEq E] {n : ℕ}
    {f : Fin n → Finset E → ℝ} {W : ℝ} (hf : ∀ i, IsWeakSubmodular (f i)) (hW1 : 1 ≤ W)
    (hW : ∀ i, weakSubmodularityConst (f i) ≤ W) (k : ℝ) :
    weakSubmodularityConst (avgTruncSetFn f k) ≤ W := by
  have heq : avgTruncSetFn f k = fun S ↦ ∑ i : Fin n, (n : ℝ)⁻¹ * truncSetFn (f i) k S :=
    funext (avgTruncSetFn_eq_sum_truncSetFn f k)
  rw [heq]
  exact weakSubmodularityConst_sum_mul_le (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n))
    (fun i ↦ (hf i).truncSetFn k) (zero_le_one.trans hW1)
    fun i ↦ ((hf i).weakSubmodularityConst_truncSetFn_le k).trans (max_le (hW i) hW1)

end AvgTruncSetFn

/-! ### Non-degenerate weak-submodular and infinite-ratio benchmark witnesses -/

section BenchmarkWitnesses

/-- Parametric synergy set function
`synergySetFn w a S = if h : S.Nonempty then w * (∑ j ∈ S, a j) - (w - 1) * S.sup' h a else 0`,
whose singleton values equal `a j` while multi-element combinations exhibit controlled
supermodular synergy factor `w ≥ 1`. -/
noncomputable def synergySetFn {E : Type*} (w : ℝ) (a : E → ℝ) (S : Finset E) : ℝ :=
  if h : S.Nonempty then w * (∑ j ∈ S, a j) - (w - 1) * S.sup' h a else 0

/-- Definitional formula for `synergySetFn`. -/
theorem synergySetFn_def {E : Type*} (w : ℝ) (a : E → ℝ) (S : Finset E) :
    synergySetFn w a S =
      if h : S.Nonempty then w * (∑ j ∈ S, a j) - (w - 1) * S.sup' h a else 0 := rfl

/-- `synergySetFn w a` is normalized at the empty set. -/
@[simp, grind =] theorem synergySetFn_empty {E : Type*} (w : ℝ) (a : E → ℝ) :
    synergySetFn w a ∅ = 0 := by
  simp [synergySetFn_def]

/-- On every singleton `{j}`, `synergySetFn w a {j} = a j`. -/
@[simp, grind =] theorem synergySetFn_singleton {E : Type*} (w : ℝ) (a : E → ℝ) (j : E) :
    synergySetFn w a {j} = a j := by
  simp [synergySetFn_def]
  ring

private lemma synergySetFn_marginalReturn_bounds {E : Type*} [DecidableEq E] {w : ℝ} {a : E → ℝ}
    (hw : 1 ≤ w) (ha : ∀ j, 0 ≤ a j) {S : Finset E} {j : E} (hj : j ∉ S) :
    a j ≤ marginalReturn (synergySetFn w a) j S ∧
      marginalReturn (synergySetFn w a) j S ≤ w * a j := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [marginalReturn_def, Finset.insert_empty, synergySetFn_singleton, synergySetFn_empty,
      sub_zero]
    exact ⟨le_rfl, le_mul_of_one_le_left (ha j) hw⟩
  · have hins : (insert j S).Nonempty := Finset.insert_nonempty j S
    have hsup_ins : (insert j S).sup' hins a = max (a j) (S.sup' hS a) :=
      Finset.sup'_insert hS a
    have hmg : marginalReturn (synergySetFn w a) j S =
        w * a j - (w - 1) * (max (a j) (S.sup' hS a) - S.sup' hS a) := by
      rw [marginalReturn_def, synergySetFn_def, synergySetFn_def,
        dite_eq_left_of_eq_true (eq_true hins), dite_eq_left_of_eq_true (eq_true hS),
        Finset.sum_insert hj, hsup_ins]
      ring
    let ⟨x₀, hx₀⟩ := hS
    have hsup_nonneg : 0 ≤ S.sup' hS a := (ha x₀).trans (Finset.le_sup' a hx₀)
    have hdiff_nonneg : 0 ≤ max (a j) (S.sup' hS a) - S.sup' hS a :=
      sub_nonneg.mpr (le_max_right _ _)
    have hdiff_le : max (a j) (S.sup' hS a) - S.sup' hS a ≤ a j :=
      sub_le_iff_le_add.mpr (max_le (le_add_of_nonneg_right hsup_nonneg)
        (le_add_of_nonneg_left (ha j)))
    have hw1 : 0 ≤ w - 1 := sub_nonneg.mpr hw
    rw [hmg]
    refine ⟨?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_left hdiff_le hw1
      linarith
    · have hmul := mul_nonneg hw1 hdiff_nonneg
      linarith

/-- Whenever `1 ≤ w` and `0 ≤ a j` for all `j`, `synergySetFn w a` is monotone. -/
theorem monotone_synergySetFn {E : Type*} {w : ℝ} {a : E → ℝ} (hw : 1 ≤ w)
    (ha : ∀ j, 0 ≤ a j) : Monotone (synergySetFn w a) := by
  classical
  exact monotone_iff_marginalReturn_nonneg.mpr fun _ j hj ↦
    (ha j).trans (synergySetFn_marginalReturn_bounds hw ha hj).1

/-- Whenever `1 ≤ w` and `0 ≤ a j` for all `j : E` on `[Fintype E]`, `synergySetFn w a` is weak
submodular. -/
theorem isWeakSubmodular_synergySetFn {E : Type*} [Fintype E] [DecidableEq E] {w : ℝ} {a : E → ℝ}
    (hw : 1 ≤ w) (ha : ∀ j, 0 ≤ a j) :
    IsWeakSubmodular (synergySetFn w a) := by
  refine isWeakSubmodular_iff_exists_bound.mpr ⟨monotone_synergySetFn hw ha, w,
    zero_le_one.trans hw, fun _ _ hST _ hjT ↦ ?_⟩
  have hjS := fun hjS ↦ hjT (hST hjS)
  exact (synergySetFn_marginalReturn_bounds hw ha hjT).2.trans
    (mul_le_mul_of_nonneg_left (synergySetFn_marginalReturn_bounds hw ha hjS).1
      (zero_le_one.trans hw))

/-- Whenever `1 ≤ w` and `0 ≤ a j` for all `j : E`, the weak-submodularity constant of
`synergySetFn w a` is at most `w`. -/
theorem weakSubmodularityConst_synergySetFn_le {E : Type*} [Fintype E] [DecidableEq E] {w : ℝ}
    {a : E → ℝ} (hw : 1 ≤ w) (ha : ∀ j, 0 ≤ a j) :
    weakSubmodularityConst (synergySetFn w a) ≤ w :=
  IsWeakSubmodular.weakSubmodularityConst_le (zero_le_one.trans hw) fun _ _ hST _ hjT ↦
    (synergySetFn_marginalReturn_bounds hw ha hjT).2.trans
      (mul_le_mul_of_nonneg_left
        (synergySetFn_marginalReturn_bounds hw ha fun hjS ↦ hjT (hST hjS)).1
        (zero_le_one.trans hw))

/-- On `Fin 2` with unit weights `fun _ ↦ 1` and any `1 ≤ w`, `synergySetFn w (fun _ ↦ 1)` achieves
exact weak-submodularity constant `w`. -/
theorem weakSubmodularityConst_synergySetFn_fin_two {w : ℝ} (hw : 1 ≤ w) :
    weakSubmodularityConst (synergySetFn w (fun _ : Fin 2 ↦ (1 : ℝ))) = w := by
  let a : Fin 2 → ℝ := fun _ ↦ 1
  have ha : ∀ j : Fin 2, 0 ≤ a j := fun _ ↦ zero_le_one
  have hws : IsWeakSubmodular (synergySetFn w a) := isWeakSubmodular_synergySetFn hw ha
  refine le_antisymm (weakSubmodularityConst_synergySetFn_le hw ha) ?_
  have hp : ((∅ : Finset (Fin 2)), ({1} : Finset (Fin 2)), (0 : Fin 2)) ∈
      weakSubmodularTriples (Fin 2) := by
    rw [mem_weakSubmodularTriples_iff]
    exact ⟨Finset.empty_subset _, by decide⟩
  rw [hws.weakSubmodularityConst_eq_sup_div ⟨_, hp⟩]
  have hS : marginalReturn (synergySetFn w a) 0 ∅ = 1 := by
    rw [marginalReturn_def, Finset.insert_empty, synergySetFn_singleton, synergySetFn_empty,
      sub_zero]
  have h01_ne : (insert (0 : Fin 2) ({1} : Finset (Fin 2))).Nonempty :=
    Finset.insert_nonempty 0 {1}
  have h01_sum : ∑ j ∈ insert (0 : Fin 2) ({1} : Finset (Fin 2)), a j = 2 := by
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [a]
  have h01_sup : (insert (0 : Fin 2) ({1} : Finset (Fin 2))).sup' h01_ne a = 1 :=
    le_antisymm (Finset.sup'_le h01_ne a fun _ _ ↦ le_rfl)
      (Finset.le_sup' a (Finset.mem_insert_self 0 {1}))
  have hT : marginalReturn (synergySetFn w a) 0 {1} = w := by
    rw [marginalReturn_def, synergySetFn_singleton, synergySetFn_def,
      dite_eq_left_of_eq_true (eq_true h01_ne), h01_sum, h01_sup]
    dsimp [a]
    ring
  have hratio : marginalReturn (synergySetFn w a) 0 {1} /
      marginalReturn (synergySetFn w a) 0 ∅ = w := by
    rw [hT, hS, div_one]
  exact hratio.symm.trans_le
    (Finset.le_sup' (fun p : Finset (Fin 2) × Finset (Fin 2) × Fin 2 ↦
      marginalReturn (synergySetFn w a) p.2.2 p.2.1 /
        marginalReturn (synergySetFn w a) p.2.2 p.1) hp)

/-- For every `1 < w`, `synergySetFn w (fun _ : Fin 2 ↦ 1)` is strictly weak submodular (monotone
and weak submodular, yet not submodular). -/
theorem not_isSubmodular_synergySetFn_fin_two {w : ℝ} (hw : 1 < w) :
    ¬ TauCeti.IsSubmodular (synergySetFn w (fun _ : Fin 2 ↦ (1 : ℝ))) := by
  intro hsub
  have hle : weakSubmodularityConst (synergySetFn w (fun _ : Fin 2 ↦ (1 : ℝ))) ≤ 1 :=
    weakSubmodularityConst_le_one_of_isSubmodular hsub
  rw [weakSubmodularityConst_synergySetFn_fin_two hw.le] at hle
  linarith

/-- Two-element pure pair-synergy indicator `S ↦ if S = Finset.univ then 1 else 0` on
`Finset (Fin 2)`, which has zero singleton marginals at `∅` yet unit marginal when completing
`Finset.univ`. -/
def pairSynergyFinTwo (S : Finset (Fin 2)) : ℝ :=
  if S = Finset.univ then 1 else 0

/-- Unapplied definitional formula for `pairSynergyFinTwo`. -/
theorem pairSynergyFinTwo_def :
    pairSynergyFinTwo = fun S : Finset (Fin 2) ↦ if S = Finset.univ then 1 else 0 := rfl

/-- Pointwise evaluation of `pairSynergyFinTwo`. -/
@[simp, grind =] theorem pairSynergyFinTwo_apply (S : Finset (Fin 2)) :
    pairSynergyFinTwo S = if S = Finset.univ then 1 else 0 := rfl

/-- `pairSynergyFinTwo` vanishes on `∅`. -/
theorem pairSynergyFinTwo_empty : pairSynergyFinTwo ∅ = 0 := by
  have hne : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
  simp [pairSynergyFinTwo_apply, hne]

/-- `pairSynergyFinTwo` is monotone with respect to subset inclusion. -/
theorem monotone_pairSynergyFinTwo : Monotone pairSynergyFinTwo := by
  intro S T hST
  simp only [pairSynergyFinTwo_apply]
  split_ifs with hS hT hT
  · exact le_rfl
  · subst hS
    exact absurd (Finset.eq_univ_of_forall fun x ↦ hST (Finset.mem_univ x)) hT
  · norm_num
  · exact le_rfl

/-- `pairSynergyFinTwo` has infinite extended weak-submodularity constant `ewsc = ⊤` because
`marginalReturn pairSynergyFinTwo 0 ∅ = 0` while `marginalReturn pairSynergyFinTwo 0 {1} = 1`. -/
theorem ewsc_pairSynergyFinTwo : ewsc pairSynergyFinTwo = ⊤ := by
  rw [ewsc_def, eq_top_iff]
  have hp : ((∅ : Finset (Fin 2)), ({1} : Finset (Fin 2)), (0 : Fin 2)) ∈
      weakSubmodularTriples (Fin 2) := by
    rw [mem_weakSubmodularTriples_iff]
    exact ⟨Finset.empty_subset _, by decide⟩
  have h0_ne : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have h1_ne : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have h01_eq : insert (0 : Fin 2) ({1} : Finset (Fin 2)) = Finset.univ := by decide
  have hmg0 : marginalReturn pairSynergyFinTwo 0 ∅ = 0 := by
    rw [marginalReturn_def, Finset.insert_empty, pairSynergyFinTwo_empty]
    simp only [pairSynergyFinTwo_apply, h0_ne, ↓reduceIte, sub_self]
  have hmg1 : marginalReturn pairSynergyFinTwo 0 {1} = 1 := by
    simp only [marginalReturn_def, h01_eq, pairSynergyFinTwo_apply, h1_ne, ↓reduceIte, sub_zero]
  have htop : ENNReal.ofReal (marginalReturn pairSynergyFinTwo 0 {1}) /
      ENNReal.ofReal (marginalReturn pairSynergyFinTwo 0 ∅) = ⊤ := by
    rw [hmg1, hmg0, ENNReal.ofReal_one, ENNReal.ofReal_zero, ENNReal.div_zero one_ne_zero]
  exact htop.symm.trans_le
    (Finset.le_sup (f := fun p : Finset (Fin 2) × Finset (Fin 2) × Fin 2 ↦
      ENNReal.ofReal (marginalReturn pairSynergyFinTwo p.2.2 p.2.1) /
        ENNReal.ofReal (marginalReturn pairSynergyFinTwo p.2.2 p.1)) hp)

/-- Although `pairSynergyFinTwo` is normalized and monotone, it is not weak submodular. -/
theorem not_isWeakSubmodular_pairSynergyFinTwo : ¬ IsWeakSubmodular pairSynergyFinTwo := by
  intro hf
  have hlt := hf.ewsc_lt_top
  rw [ewsc_pairSynergyFinTwo] at hlt
  exact lt_irrefl ⊤ hlt

end BenchmarkWitnesses

end Papers.arxiv_2404_03740

end
