module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Bruno, "Hardness and
   Approximability of Dimension Reduction on the Probability Simplex", arXiv:2407.16352 (v1),
   https://arxiv.org/abs/2407.16352v1, DOI: https://doi.org/10.3390/a17070296. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16352.Defs
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Probability Simplex Dimension Reduction: Approximation Algorithm and Tightness

Formalizes the First-Fit overstuffing approximation algorithm, its soundness and additive
`+ 1` approximation guarantee, a sharp pre-seeded sorted variant reaching the ordered positive
aggregation set $\mathcal{A}_m(p)$, and the asymptotic tightness family on `Fin 3` from Roberto
Bruno, *"Hardness and Approximability of Dimension Reduction on the Probability Simplex"*
(`arXiv:2407.16352v1`), under standard Lean axioms.

## Main declarations

- **First-Fit bin packing (`greedyApprox`)**: `firstFitBin`, `greedyCap`, `greedyApproxStep`,
  `greedyApproxAssign`, `greedyApprox`, `greedyApprox_weak_aggregation`, `lemma2_weak_soundness`,
  `lemma3_rel_entropy_sum`, `theorem2_weak_approximation`.
- **Sharp sorted seeded repair (`seededSortedGreedyApprox`)**: `seededGreedyApprox`,
  `seededSortedGreedyApprox`, `klDivBase2_comp_perm_le_of_antitone`,
  `seededSortedGreedyApprox_mem_aggregationSet`, `theorem2_sharp_approximation`.
- **Tightness family**: `tightnessDist`, `tightnessDist_mem_sortedPosSimplexSet`,
  `tightness_greedyApprox_eq`, `tightness_greedyApprox_limit`, `tightness_optDiv_eq`,
  `tightness_optDiv_upper`, `tightness_optDiv_limit`.

## Source correspondence

In `arXiv:2407.16352v1`:
- Section 4, Algorithm 1 (`GreedyApprox`): `greedyApproxStep`, `greedyApproxAssign`,
  `greedyApprox`.
- Section 4, Lemma 2: `greedyApprox_weak_aggregation`,
  `lemma2_weak_soundness`.
- Section 4, Lemma 3: `lemma3_rel_entropy_sum`.
- Section 4, Theorem 2: `theorem2_weak_approximation` (exact
  algorithm into `weakAggregationSet`) and `theorem2_sharp_approximation` (pre-seeded sorted
  repair into `aggregationSet`).
- Section 5 (`Concluding Remarks` tightness example): `tightnessDist`,
  `tightnessDist_mem_sortedPosSimplexSet`, `tightness_greedyApprox_eq`,
  `tightness_greedyApprox_limit`, `tightness_optDiv_eq`, `tightness_optDiv_upper`,
  `tightness_optDiv_limit`.

## Formalization Notes

Algorithm 1 (`GreedyApprox`) initializes all bins to `0` and leaves its output unsorted; on
genuine inputs $p \in \mathcal{P}_n$ such as $(9/10, 1/20, 1/20)$ with $m = 2$ (output $(1, 0)$)
or $(0.14^4, 0.11^4)$ with $m = 4$ (output $(0.28, 0.28, 0.33, 0.11)$), its output can leave
trailing bins empty or unsorted, so it lies in `weakAggregationSet p m` rather than
`aggregationSet p m` (see `Papers/arxiv_2407_16352/Errata.lean` and
`README.md#formalization-notes`). Pre-seeding
each bin `j < m` with `p j` and sorting the final loads non-increasingly
(`seededSortedGreedyApprox`) restores membership in `aggregationSet p m` with the same
`< optDiv + 1` guarantee.
-/

public section

namespace Papers.arxiv_2407_16352

open ProbabilityTheory InformationTheory

/-! ### Section 1: First-Fit Bin-Packing Mechanics and Invariants -/

/-- Smallest bin index `j : Fin m` satisfying `b j + w < cap j`, defaulting to `⟨0, hm₀⟩` when no
bin satisfies the strict capacity threshold. -/
noncomputable def firstFitBin {m : ℕ} (hm₀ : 0 < m) (b cap : Fin m → ℝ) (w : ℝ) : Fin m := by
  classical
  exact if h : ∃ j : Fin m, b j + w < cap j then Fin.find (fun j ↦ b j + w < cap j) h
    else ⟨0, hm₀⟩

/-- When a feasible bin exists, `firstFitBin` chooses a bin strictly below `cap`. -/
lemma firstFitBin_lt {m : ℕ} (hm₀ : 0 < m) {b cap : Fin m → ℝ} {w : ℝ}
    (h : ∃ j : Fin m, b j + w < cap j) :
    b (firstFitBin hm₀ b cap w) + w < cap (firstFitBin hm₀ b cap w) := by
  classical
  unfold firstFitBin; rw [dite_eq_left h]; exact Fin.find_spec h

/-- Characterizes `firstFitBin` when it selects bin `j`: bin `j` is feasible and every smaller
bin index fails the capacity test. -/
lemma firstFitBin_eq_of_minimal {m : ℕ} (hm₀ : 0 < m) {b cap : Fin m → ℝ} {w : ℝ} {j : Fin m}
    (hj : b j + w < cap j) (hmin : ∀ k : Fin m, k < j → ¬ (b k + w < cap k)) :
    firstFitBin hm₀ b cap w = j := by
  classical
  unfold firstFitBin
  have hex : ∃ k : Fin m, b k + w < cap k := ⟨j, hj⟩
  rw [dite_eq_left hex]; exact (Fin.find_eq_iff hex).mpr ⟨hj, hmin⟩

/-- Overstuffing capacity threshold `(1 + ∑_{r < m} p_r) * lb(p)_j` for bin `j : Fin m`. -/
noncomputable def greedyCap {n : ℕ} (p : Fin n → ℝ) (m : ℕ) (hm : m ≤ n) : Fin m → ℝ :=
  fun j ↦ (1 + ∑ r : Fin m, p (Fin.castLE hm r)) * lowerBoundDist p m hm j

/-- Definitional unfolding of `greedyCap`. -/
lemma greedyCap_def {n : ℕ} (p : Fin n → ℝ) (m : ℕ) (hm : m ≤ n) :
    greedyCap p m hm =
      fun j ↦ (1 + ∑ r : Fin m, p (Fin.castLE hm r)) * lowerBoundDist p m hm j := by
  unfold greedyCap; rfl

/-- Pointwise evaluation of `greedyCap`. -/
@[simp, grind =]
lemma greedyCap_apply {n : ℕ} (p : Fin n → ℝ) (m : ℕ) (hm : m ≤ n) (j : Fin m) :
    greedyCap p m hm j = (1 + ∑ r : Fin m, p (Fin.castLE hm r)) * lowerBoundDist p m hm j := by
  unfold greedyCap; rfl

/-- On `p ∈ sortedPosSimplexSet n` with `0 < m ≤ n`, `greedyCap p m hm j` simplifies to
`lowerBoundDist p m hm j + p (Fin.castLE hm j)`. -/
lemma greedyCap_eq {m n : ℕ} (hm₀ : 0 < m) (hm : m ≤ n) {p : Fin n → ℝ}
    (hp : p ∈ sortedPosSimplexSet n) (j : Fin m) :
    greedyCap p m hm j = lowerBoundDist p m hm j + p (Fin.castLE hm j) := by
  have hS : (∑ r : Fin m, p (Fin.castLE hm r)) ≠ 0 :=
    ((mem_sortedPosSimplexSet_iff.mp hp).prefixSum_pos hm₀ hm).ne'
  rw [greedyCap_apply, lowerBoundDist_apply, add_mul, one_mul, mul_div_cancel₀ _ hS]

/-- Single First-Fit step for an item of weight `w` against capacity thresholds `cap`, returning
the chosen bin index and updated bin load vector. -/
noncomputable def greedyApproxStep {m : ℕ} (hm₀ : 0 < m) (cap b : Fin m → ℝ) (w : ℝ) :
    Fin m × (Fin m → ℝ) :=
  let j := firstFitBin hm₀ b cap w
  (j, fun k ↦ if k = j then b k + w else b k)

/-- Definitional unfolding of `greedyApproxStep`. -/
lemma greedyApproxStep_def {m : ℕ} (hm₀ : 0 < m) (cap b : Fin m → ℝ) (w : ℝ) :
    greedyApproxStep hm₀ cap b w = (firstFitBin hm₀ b cap w,
      fun k ↦ if k = firstFitBin hm₀ b cap w then b k + w else b k) := by
  unfold greedyApproxStep; rfl

/-- First coordinate of `greedyApproxStep` is `firstFitBin`. -/
@[simp]
lemma greedyApproxStep_fst {m : ℕ} (hm₀ : 0 < m) (cap b : Fin m → ℝ) (w : ℝ) :
    (greedyApproxStep hm₀ cap b w).1 = firstFitBin hm₀ b cap w := by rw [greedyApproxStep_def]

/-- Second coordinate of `greedyApproxStep` updates only the selected bin by adding `w`. -/
@[simp]
lemma greedyApproxStep_snd {m : ℕ} (hm₀ : 0 < m) (cap b : Fin m → ℝ) (w : ℝ) (k : Fin m) :
    (greedyApproxStep hm₀ cap b w).2 k =
      if k = firstFitBin hm₀ b cap w then b k + w else b k := by rw [greedyApproxStep_def]

/-- Bin load vector after running `greedyApproxStep` sequentially for items `i` with `k₀ ≤ i < k`
starting from initial bin loads `b₀`. -/
noncomputable def firstFitLoadsFrom {n m : ℕ} (hm₀ : 0 < m) (cap b₀ : Fin m → ℝ)
    (p : Fin n → ℝ) (k₀ : ℕ) : ℕ → (Fin m → ℝ)
  | 0 => b₀
  | k + 1 =>
    let prev := firstFitLoadsFrom hm₀ cap b₀ p k₀ k
    if hk : k₀ ≤ k ∧ k < n then (greedyApproxStep hm₀ cap prev (p ⟨k, hk.2⟩)).2 else prev

/-- Initial load equation for `firstFitLoadsFrom` at `k = 0`. -/
@[simp]
lemma firstFitLoadsFrom_zero {n m : ℕ} (hm₀ : 0 < m) (cap b₀ : Fin m → ℝ)
    (p : Fin n → ℝ) (k₀ : ℕ) :
    firstFitLoadsFrom hm₀ cap b₀ p k₀ 0 = b₀ := by
  rw [firstFitLoadsFrom]

/-- Step equation for `firstFitLoadsFrom` at `k + 1`. -/
lemma firstFitLoadsFrom_succ {n m : ℕ} (hm₀ : 0 < m) (cap b₀ : Fin m → ℝ)
    (p : Fin n → ℝ) (k₀ k : ℕ) :
    firstFitLoadsFrom hm₀ cap b₀ p k₀ (k + 1) =
      let prev := firstFitLoadsFrom hm₀ cap b₀ p k₀ k
      if hk : k₀ ≤ k ∧ k < n then (greedyApproxStep hm₀ cap prev (p ⟨k, hk.2⟩)).2 else prev := by
  rw [firstFitLoadsFrom]

/-- Bin assignment `Fin n → Fin m` recording which bin each item `i : Fin n` is placed into
when First-Fit starts from step `k₀`, initial loads `b₀`, and prefix assignment `a₀`. -/
noncomputable def firstFitAssignFrom {n m : ℕ} (hm₀ : 0 < m) (cap b₀ : Fin m → ℝ)
    (a₀ : Fin n → Fin m) (p : Fin n → ℝ) (k₀ : ℕ) (i : Fin n) : Fin m :=
  if k₀ ≤ i.1 then (greedyApproxStep hm₀ cap (firstFitLoadsFrom hm₀ cap b₀ p k₀ i.1) (p i)).1
  else a₀ i

private lemma firstFitLoadsFrom_eq_add_sum {n m : ℕ} (hm₀ : 0 < m) (cap b₀ : Fin m → ℝ)
    (a₀ : Fin n → Fin m) (p : Fin n → ℝ) (k₀ k : ℕ) (j : Fin m) :
    firstFitLoadsFrom hm₀ cap b₀ p k₀ k j =
      b₀ j + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
        k₀ ≤ i.1 ∧ i.1 < k ∧ firstFitAssignFrom hm₀ cap b₀ a₀ p k₀ i = j), p i := by
  let filt (t : ℕ) : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    k₀ ≤ i.1 ∧ i.1 < t ∧ firstFitAssignFrom hm₀ cap b₀ a₀ p k₀ i = j
  change firstFitLoadsFrom hm₀ cap b₀ p k₀ k j = b₀ j + ∑ i ∈ filt k, p i
  induction k with
  | zero => simp [firstFitLoadsFrom, filt]
  | succ k ih =>
    rw [firstFitLoadsFrom]
    by_cases hk : k₀ ≤ k ∧ k < n
    · rw [dite_eq_left hk]; simp only [greedyApproxStep_snd]
      set i₀ : Fin n := ⟨k, hk.2⟩
      set j₀ : Fin m := firstFitBin hm₀ (firstFitLoadsFrom hm₀ cap b₀ p k₀ k) cap (p i₀)
      have ha_i₀ : firstFitAssignFrom hm₀ cap b₀ a₀ p k₀ i₀ = j₀ := by
        simp [firstFitAssignFrom, i₀, hk.1, j₀]
      split_ifs with hj
      · subst hj
        have hfilt : filt (k + 1) = insert i₀ (filt k) := by
          ext i; simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | heq
            · exact Or.inr ⟨h1, hlt, h3⟩
            · exact Or.inl (Fin.ext heq)
          · rintro (rfl | ⟨h1, h2, h3⟩)
            · exact ⟨hk.1, Nat.lt_succ_self k, ha_i₀⟩
            · exact ⟨h1, Nat.lt_succ_of_lt h2, h3⟩
        rw [ih, hfilt, Finset.sum_insert (by simp [filt, i₀])]; ring
      · have hfilt : filt (k + 1) = filt k := by
          ext i; simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, ?_, h3⟩,
            fun ⟨h1, h2, h3⟩ ↦ ⟨h1, Nat.lt_succ_of_lt h2, h3⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | heq
          · exact hlt
          · have hi_eq : i = i₀ := Fin.ext heq
            subst hi_eq; exact absurd (h3.symm.trans ha_i₀) hj
        rw [ih, hfilt]
    · rw [dite_eq_right hk, ih]; congr 2; ext i
      simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, Nat.lt_succ_of_lt h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, ?_, h3⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | heq
      · exact hlt
      · exact absurd ⟨heq ▸ h1, heq ▸ i.2⟩ hk

private lemma sum_firstFitLoadsFrom {n m : ℕ} (hm₀ : 0 < m) (cap b₀ : Fin m → ℝ)
    (a₀ : Fin n → Fin m) (p : Fin n → ℝ) (k₀ k : ℕ) :
    ∑ j : Fin m, firstFitLoadsFrom hm₀ cap b₀ p k₀ k j =
      (∑ j : Fin m, b₀ j) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k₀ ≤ i.1 ∧ i.1 < k), p i := by
  simp_rw [firstFitLoadsFrom_eq_add_sum hm₀ cap b₀ a₀ p k₀ k, Finset.sum_add_distrib]; congr 1
  have hpart := Finset.sum_fiberwise_eq_sum_filter
    (Finset.univ.filter (fun i : Fin n ↦ k₀ ≤ i.1 ∧ i.1 < k))
    Finset.univ (firstFitAssignFrom hm₀ cap b₀ a₀ p k₀) p
  simp only [Finset.mem_univ, Finset.filter_true] at hpart
  rw [← hpart]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto

private lemma exists_empty_bin_of_lt {n m : ℕ} (hm₀ : 0 < m) (hm : m ≤ n)
    (cap : Fin m → ℝ) {p : Fin n → ℝ} (hp : p ∈ sortedPosSimplexSet n)
    {k : ℕ} (hkm : k < m) (hkn : k < n) :
    ∃ j₀ : Fin m, j₀.1 ≤ k ∧
      firstFitLoadsFrom hm₀ cap 0 p 0 k j₀ + p ⟨k, hkn⟩ < greedyCap p m hm j₀ := by
  let assign := firstFitAssignFrom hm₀ cap 0 (fun _ ↦ ⟨0, hm₀⟩) p 0
  let sBins : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 ≤ k
  let sItems : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k
  have hsBins_card : sBins.card = k + 1 := by
    have hbij : sBins = Finset.image (Fin.castLE (Nat.succ_le_of_lt hkm)) Finset.univ := by
      ext j; simp only [sBins, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fin.ext_iff, Fin.val_castLE]
      exact ⟨fun hj ↦ ⟨⟨j.1, Nat.lt_succ_of_le hj⟩, rfl⟩,
        fun ⟨x, hx⟩ ↦ hx ▸ Nat.le_of_lt_succ x.2⟩
    rw [hbij, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]
  have hsItems_card : sItems.card = k := by
    have hbij : sItems = Finset.image (Fin.castLE hkn.le) Finset.univ := by
      ext i; simp only [sItems, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fin.ext_iff, Fin.val_castLE]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩
    rw [hbij, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]
  have hnot_sub : ¬ (sBins ⊆ sItems.image assign) := fun hsub ↦ by
    have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le; omega
  obtain ⟨j₀, hj₀_mem, hj₀_not⟩ := Finset.not_subset.mp hnot_sub
  have hj₀_le : j₀.1 ≤ k := (Finset.mem_filter.mp hj₀_mem).2
  have hload0 : firstFitLoadsFrom hm₀ cap 0 p 0 k j₀ = 0 := by
    rw [firstFitLoadsFrom_eq_add_sum hm₀ cap 0 (fun _ ↦ ⟨0, hm₀⟩) p 0 k j₀]
    have hemp : Finset.univ.filter (fun i : Fin n ↦ 0 ≤ i.1 ∧ i.1 < k ∧ assign i = j₀) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hj₀_not (Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2.1⟩, hi.2.2⟩)
    rw [hemp, Finset.sum_empty, Pi.zero_apply, zero_add]
  have hp_mono : p ⟨k, hkn⟩ ≤ p (Fin.castLE hm j₀) :=
    (mem_sortedPosSimplexSet_iff.mp hp).antitone (show (Fin.castLE hm j₀).1 ≤ k from hj₀_le)
  have hlb_pos : 0 < lowerBoundDist p m hm j₀ :=
    (mem_sortedPosSimplexSet_iff.mp (lowerBoundDist_mem_sortedPosSimplexSet hm₀ hm hp)).pos j₀
  refine ⟨j₀, hj₀_le, ?_⟩; rw [hload0, zero_add, greedyCap_eq hm₀ hm hp j₀]; linarith

private lemma exists_underfull_bin_of_ge {n m : ℕ} (hm₀ : 0 < m) (hm : m ≤ n)
    (cap b₀ : Fin m → ℝ) (a₀ : Fin n → Fin m) {p : Fin n → ℝ} (hp : p ∈ sortedPosSimplexSet n)
    {k₀ k : ℕ} (hk₀ : k₀ ≤ m)
    (hsum_b₀ : ∑ j : Fin m, b₀ j = ∑ i : Fin n, if i.1 < k₀ then p i else 0)
    (hmk : m ≤ k) (hkn : k < n) :
    ∃ j₀ : Fin m,
      firstFitLoadsFrom hm₀ cap b₀ p k₀ k j₀ + p ⟨k, hkn⟩ < greedyCap p m hm j₀ := by
  have hp_simp := mem_sortedPosSimplexSet_iff.mp hp
  have hsum_loads : ∑ j : Fin m, firstFitLoadsFrom hm₀ cap b₀ p k₀ k j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), p i := by
    rw [sum_firstFitLoadsFrom hm₀ cap b₀ a₀ p k₀ k, hsum_b₀,
      ← Finset.sum_filter (s := Finset.univ) (p := fun i : Fin n ↦ i.1 < k₀), ← Finset.sum_union]
    · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂; omega
  have hlt_one : ∑ j : Fin m, firstFitLoadsFrom hm₀ cap b₀ p k₀ k j < 1 := by
    rw [hsum_loads, ← hp_simp.sum_eq_one]
    exact Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ ⟨k, hkn⟩)
      (by simp) (hp_simp.pos ⟨k, hkn⟩) (fun i _ _ ↦ hp_simp.nonneg i)
  have hlb_sum : ∑ j : Fin m, lowerBoundDist p m hm j = 1 :=
    (mem_sortedPosSimplexSet_iff.mp (lowerBoundDist_mem_sortedPosSimplexSet hm₀ hm hp)).sum_eq_one
  obtain ⟨j₀, hj₀⟩ :
      ∃ j₀ : Fin m, firstFitLoadsFrom hm₀ cap b₀ p k₀ k j₀ < lowerBoundDist p m hm j₀ := by
    by_contra! hge; linarith [Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hge j]
  have hp_mono : p ⟨k, hkn⟩ ≤ p (Fin.castLE hm j₀) :=
    hp_simp.antitone (show (Fin.castLE hm j₀).1 ≤ k from le_of_lt (lt_of_lt_of_le j₀.2 hmk))
  refine ⟨j₀, ?_⟩; rw [greedyCap_eq hm₀ hm hp j₀]; linarith

private lemma logb_one_add_prefixSum_lt_one {m n : ℕ} (hm₀ : 0 < m) (hm : m < n)
    {p : Fin n → ℝ} (hp : p ∈ sortedPosSimplexSet n) :
    Real.logb 2 (1 + ∑ i : Fin m, p (Fin.castLE hm.le i)) < 1 := by
  have hp_simp := mem_sortedPosSimplexSet_iff.mp hp
  have hS_lt := hp_simp.prefixSum_lt_one hm
  have hS_pos := hp_simp.prefixSum_pos hm₀ hm.le
  exact ((Real.logb_lt_logb_iff one_lt_two (by linarith) zero_lt_two).mpr (by linarith)).trans_eq
    (Real.logb_self_eq_one one_lt_two)

/-! ### Section 2: Unmodified Algorithm 1 (`greedyApprox`) and Weak Soundness -/

/-- Bin assignment map `Fin n → Fin m` induced by the First-Fit greedy approximation algorithm. -/
noncomputable def greedyApproxAssign {n : ℕ} (p : Fin n → ℝ) (m : ℕ) (hm₀ : 0 < m)
    (hm : m ≤ n) : Fin n → Fin m :=
  firstFitAssignFrom hm₀ (greedyCap p m hm) 0 (fun _ ↦ ⟨0, hm₀⟩) p 0

/-- Output vector `(lb_0^n, ..., lb_{m-1}^n)` computed by the First-Fit greedy approximation
algorithm on `p : Fin n → ℝ` with target dimension `m ≤ n`. -/
noncomputable def greedyApprox {n : ℕ} (p : Fin n → ℝ) (m : ℕ) (hm : m ≤ n) : Fin m → ℝ :=
  if hm₀ : 0 < m then firstFitLoadsFrom hm₀ (greedyCap p m hm) 0 p 0 n
  else fun i ↦ absurd (Nat.zero_lt_of_lt i.2) hm₀

/-- Definitional unfolding of `greedyApprox` when `0 < m`. -/
lemma greedyApprox_def {n m : ℕ} (p : Fin n → ℝ) (hm₀ : 0 < m) (hm : m ≤ n) :
    greedyApprox p m hm = firstFitLoadsFrom hm₀ (greedyCap p m hm) 0 p 0 n := by
  unfold greedyApprox; exact dite_eq_left hm₀

private lemma greedyApprox_loads_lt_cap {m n : ℕ} (hm₀ : 0 < m) (hm : m ≤ n) {p : Fin n → ℝ}
    (hp : p ∈ sortedPosSimplexSet n) (k : ℕ) (hk : k ≤ n) (j : Fin m) :
    firstFitLoadsFrom hm₀ (greedyCap p m hm) 0 p 0 k j < greedyCap p m hm j := by
  have hp_simp := mem_sortedPosSimplexSet_iff.mp hp
  induction k generalizing j with
  | zero =>
    rw [firstFitLoadsFrom, Pi.zero_apply, greedyCap_eq hm₀ hm hp j]
    have hlb_pos : 0 < lowerBoundDist p m hm j :=
      (mem_sortedPosSimplexSet_iff.mp (lowerBoundDist_mem_sortedPosSimplexSet hm₀ hm hp)).pos j
    linarith [hp_simp.pos (Fin.castLE hm j)]
  | succ k ih =>
    have hkn : k < n := hk
    rw [firstFitLoadsFrom, dite_eq_left ⟨Nat.zero_le k, hkn⟩]
    have hex : ∃ j₀ : Fin m, firstFitLoadsFrom hm₀ (greedyCap p m hm) 0 p 0 k j₀ + p ⟨k, hkn⟩ <
        greedyCap p m hm j₀ := by
      by_cases hkm : k < m
      · obtain ⟨j₀, _, hj₀⟩ := exists_empty_bin_of_lt hm₀ hm (greedyCap p m hm) hp hkm hkn
        exact ⟨j₀, hj₀⟩
      · exact exists_underfull_bin_of_ge hm₀ hm (greedyCap p m hm) 0 (fun _ ↦ ⟨0, hm₀⟩) hp
          (Nat.zero_le m) (by simp) (not_lt.mp hkm) hkn
    simp only [greedyApproxStep_snd]
    split_ifs with hj
    · subst hj; exact firstFitBin_lt hm₀ hex
    · exact ih (Nat.le_of_succ_le hk) j

/-- Every coordinate of `greedyApprox p m hm` strictly satisfies the overstuffing capacity bound
`greedyApprox p m hm j < (1 + ∑ r < m, p r) * lb(p)_j`. -/
lemma greedyApprox_lt_greedyCap {m n : ℕ} (hm₀ : 0 < m) (hm : m ≤ n) {p : Fin n → ℝ}
    (hp : p ∈ sortedPosSimplexSet n) (j : Fin m) :
    greedyApprox p m hm j < greedyCap p m hm j := by
  rw [greedyApprox_def p hm₀ hm]; exact greedyApprox_loads_lt_cap hm₀ hm hp n le_rfl j

/-- `greedyApprox p m hm` is an aggregation of `p` induced by `greedyApproxAssign p m hm₀ hm`. -/
lemma greedyApprox_isAggregationOf {m n : ℕ} (hm₀ : 0 < m) (hm : m ≤ n) (p : Fin n → ℝ) :
    IsAggregationOf p (greedyApprox p m hm) := by
  refine isAggregationOf_iff_exists_fun.mpr ⟨greedyApproxAssign p m hm₀ hm, fun j ↦ ?_⟩
  rw [greedyApprox_def p hm₀ hm,
    firstFitLoadsFrom_eq_add_sum hm₀ (greedyCap p m hm) 0 (fun _ ↦ ⟨0, hm₀⟩) p 0 n j,
    Pi.zero_apply, zero_add]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨Nat.zero_le _, i.2, h⟩⟩

/-- Soundness of `greedyApprox` into `weakAggregationSet`: for `p ∈ \mathcal{P}_n` and
`0 < m < n`, `greedyApprox p m hm.le` is a valid probability distribution aggregated from `p`. -/
theorem greedyApprox_weak_aggregation {m n : ℕ} {p : Fin n → ℝ}
    (hp : p ∈ sortedPosSimplexSet n) (hm₀ : 0 < m) (hm : m < n) :
    greedyApprox p m hm.le ∈ weakAggregationSet p m := by
  have hagg := greedyApprox_isAggregationOf hm₀ hm.le p
  exact mem_weakAggregationSet_iff.mpr
    ⟨hagg.isProbDist (mem_sortedPosSimplexSet_iff.mp hp).isProbDist, hagg⟩

private lemma klDivBase2_lt_logb_one_add_of_lt_greedyCap {m n : ℕ} (hm₀ : 0 < m) (hm : m ≤ n)
    {p : Fin n → ℝ} (hp : p ∈ sortedPosSimplexSet n) {q : Fin m → ℝ}
    (hq_prob : IsProbDist q) (hq_lt : ∀ j : Fin m, q j < greedyCap p m hm j) :
    klDivBase2 le_rfl q (lowerBoundDist p m hm) <
      Real.logb 2 (1 + ∑ i : Fin m, p (Fin.castLE hm i)) := by
  set S : ℝ := ∑ i : Fin m, p (Fin.castLE hm i)
  have h1S_pos : 0 < 1 + S := by
    linarith [(mem_sortedPosSimplexSet_iff.mp hp).prefixSum_pos hm₀ hm]
  have hlb := mem_sortedPosSimplexSet_iff.mp (lowerBoundDist_mem_sortedPosSimplexSet hm₀ hm hp)
  rw [klDivBase2_eq_sum]
  have hterm : ∀ i : Fin m, 0 < q i →
      q i * Real.logb 2 (q i / lowerBoundDist p m hm i) < q i * Real.logb 2 (1 + S) := by
    intro i hq_pos
    refine mul_lt_mul_of_pos_left ((Real.logb_lt_logb_iff one_lt_two
      (div_pos hq_pos (hlb.pos i)) h1S_pos).mpr ?_) hq_pos
    rw [div_lt_iff₀ (hlb.pos i)]
    simpa [greedyCap_apply, S] using hq_lt i
  have hle : ∀ i : Fin m,
      q i * Real.logb 2 (q i / lowerBoundDist p m hm i) ≤ q i * Real.logb 2 (1 + S) := fun i ↦ by
    rcases (hq_prob.nonneg i).eq_or_lt with hq0 | hq_pos
    · simp [← hq0]
    · exact (hterm i hq_pos).le
  obtain ⟨i₀, hi₀_pos⟩ := hq_prob.exists_pos
  have hsum_lt := Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ _, hterm i₀ hi₀_pos⟩
  rwa [← Finset.sum_mul, hq_prob.sum_eq_one, one_mul] at hsum_lt

/-- Weak soundness bound: `greedyApprox p m hm.le` lies in
`weakAggregationSet p m` and satisfies
`D(\overline{q} \Vert lb(p)) < \log_2(1 + \sum_{i < m} p_i)`. -/
theorem lemma2_weak_soundness {m n : ℕ} {p : Fin n → ℝ}
    (hp : p ∈ sortedPosSimplexSet n) (hm₀ : 0 < m) (hm : m < n) :
    greedyApprox p m hm.le ∈ weakAggregationSet p m ∧
      klDivBase2 le_rfl (greedyApprox p m hm.le) (lowerBoundDist p m hm.le) <
        Real.logb 2 (1 + ∑ i : Fin m, p (Fin.castLE hm.le i)) := by
  have hweak := greedyApprox_weak_aggregation hp hm₀ hm
  refine ⟨hweak, klDivBase2_lt_logb_one_add_of_lt_greedyCap hm₀ hm.le hp
    (mem_weakAggregationSet_iff.mp hweak).1 (greedyApprox_lt_greedyCap hm₀ hm.le hp)⟩

/-- Relative entropy decomposition: for `p ∈ \mathcal{P}_n`,
`0 < m ≤ n`, and any probability distribution `q` on `Fin m`,
`D(q \Vert p) = D(q \Vert lb(p)) + D(lb(p) \Vert p)`. -/
theorem lemma3_rel_entropy_sum {m n : ℕ} {p : Fin n → ℝ}
    (hp : p ∈ sortedPosSimplexSet n) (hm₀ : 0 < m) (hm : m ≤ n) {q : Fin m → ℝ}
    (hq : IsProbDist q) :
    klDivBase2 hm q p =
      klDivBase2 le_rfl q (lowerBoundDist p m hm) + klDivBase2 hm (lowerBoundDist p m hm) p := by
  have hp_simp := mem_sortedPosSimplexSet_iff.mp hp
  set S : ℝ := ∑ j : Fin m, p (Fin.castLE hm j)
  have hS_pos : 0 < S := hp_simp.prefixSum_pos hm₀ hm
  rw [klDivBase2_lowerBoundDist hm₀ hm hp, klDivBase2_eq_sum, klDivBase2_eq_sum]
  have hsplit : ∀ i : Fin m, q i * Real.logb 2 (q i / p (Fin.castLE hm i)) =
      q i * Real.logb 2 (q i / lowerBoundDist p m hm i) + q i * (-Real.logb 2 S) := fun i ↦ by
    rcases (hq.nonneg i).eq_or_lt with hq0 | hq_pos
    · simp [← hq0]
    · have hlb_pos : 0 < lowerBoundDist p m hm i := by
        rw [lowerBoundDist_apply]; exact div_pos (hp_simp.pos _) hS_pos
      have hratio : q i / p (Fin.castLE hm i) = (q i / lowerBoundDist p m hm i) * S⁻¹ := by
        rw [lowerBoundDist_apply]; change _ = (q i / (p (Fin.castLE hm i) / S)) * S⁻¹; field_simp
      rw [hratio, Real.logb_mul (div_pos hq_pos hlb_pos).ne' (inv_ne_zero hS_pos.ne'),
        Real.logb_inv]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, hq.sum_eq_one, one_mul]; rfl

/-- Weak additive approximation guarantee: for `p ∈ \mathcal{P}_n`
and `0 < m < n`, `greedyApprox p m hm.le` lies in `weakAggregationSet p m` and satisfies
`D(\overline{q} \Vert p) < OPT + 1`. -/
theorem theorem2_weak_approximation {m n : ℕ} {p : Fin n → ℝ}
    (hp : p ∈ sortedPosSimplexSet n) (hm₀ : 0 < m) (hm : m < n) :
    greedyApprox p m hm.le ∈ weakAggregationSet p m ∧
      klDivBase2 hm.le (greedyApprox p m hm.le) p < optDiv p m hm.le + 1 := by
  obtain ⟨hweak, hsound⟩ := lemma2_weak_soundness hp hm₀ hm
  have hdecomp := lemma3_rel_entropy_sum hp hm₀ hm.le (mem_weakAggregationSet_iff.mp hweak).1
  have hlog_lt := logb_one_add_prefixSum_lt_one hm₀ hm hp
  have hopt := lowerBoundDist_le_optDiv hm₀ hm hp
  exact ⟨hweak, by linarith⟩

/-! ### Section 3: Sharp Repaired Algorithm Reaching $\mathcal{A}_m(p)$ -/

/-- Pre-seeded First-Fit bin loads prior to sorting: each bin `j : Fin m` starts with weight
`p (Fin.castLE hm j)`, and items `m, ..., n - 1` are placed greedily under `greedyCap`. -/
noncomputable def seededGreedyApprox {n : ℕ} (p : Fin n → ℝ) (m : ℕ) (hm : m ≤ n) : Fin m → ℝ :=
  if hm₀ : 0 < m then
    firstFitLoadsFrom hm₀ (greedyCap p m hm) (fun j ↦ p (Fin.castLE hm j)) p m n
  else fun i ↦ absurd (Nat.zero_lt_of_lt i.2) hm₀

/-- Definitional unfolding of `seededGreedyApprox` when `0 < m`. -/
lemma seededGreedyApprox_def {n m : ℕ} (p : Fin n → ℝ) (hm₀ : 0 < m) (hm : m ≤ n) :
    seededGreedyApprox p m hm =
      firstFitLoadsFrom hm₀ (greedyCap p m hm) (fun j ↦ p (Fin.castLE hm j)) p m n := by
  unfold seededGreedyApprox; exact dite_eq_left hm₀

/-- Sharp repaired approximation algorithm: pre-seeds bin `j < m` with `p j`, runs First-Fit on
items `m .. n - 1` under `greedyCap`, and sorts the resulting bin weights non-increasingly. -/
noncomputable def seededSortedGreedyApprox {n : ℕ} (p : Fin n → ℝ) (m : ℕ) (hm : m ≤ n) :
    Fin m → ℝ :=
  let b := seededGreedyApprox p m hm
  b ∘ Tuple.sortDesc b

/-- Definitional unfolding of `seededSortedGreedyApprox`. -/
lemma seededSortedGreedyApprox_def {n : ℕ} (p : Fin n → ℝ) (m : ℕ) (hm : m ≤ n) :
    seededSortedGreedyApprox p m hm =
      seededGreedyApprox p m hm ∘ Tuple.sortDesc (seededGreedyApprox p m hm) := by
  unfold seededSortedGreedyApprox; rfl

private noncomputable def seededSeedAssign {n m : ℕ} (hm₀ : 0 < m) : Fin n → Fin m :=
  fun i ↦ if hi : i.1 < m then ⟨i.1, hi⟩ else ⟨0, hm₀⟩

private lemma seededGreedyApprox_isAggregationOf {m n : ℕ} (hm₀ : 0 < m) (hm : m ≤ n)
    (p : Fin n → ℝ) : IsAggregationOf p (seededGreedyApprox p m hm) := by
  let a₀ : Fin n → Fin m := seededSeedAssign hm₀
  let assign := firstFitAssignFrom hm₀ (greedyCap p m hm) (fun j ↦ p (Fin.castLE hm j)) a₀ p m
  refine isAggregationOf_iff_exists_fun.mpr ⟨assign, fun j ↦ ?_⟩
  rw [seededGreedyApprox_def p hm₀ hm,
    firstFitLoadsFrom_eq_add_sum hm₀ (greedyCap p m hm) (fun j ↦ p (Fin.castLE hm j)) a₀ p m n j]
  have hsingle : Finset.univ.filter (fun i : Fin n ↦ i.1 < m ∧ assign i = j) =
      {Fin.castLE hm j} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨hi, heq⟩ ↦ ?_, fun heq ↦ heq ▸ ⟨j.2, by
      simp [assign, firstFitAssignFrom, not_le.mpr j.2, a₀, seededSeedAssign, j.2]⟩⟩
    have hass : assign i = ⟨i.1, hi⟩ := by
      simp [assign, firstFitAssignFrom, not_le.mpr hi, a₀, seededSeedAssign, hi]
    rw [hass] at heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
  rw [show p (Fin.castLE hm j) = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
      i.1 < m ∧ assign i = j), p i by rw [hsingle, Finset.sum_singleton], ← Finset.sum_union]
  · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ h2.2.2), fun hi ↦ by
      by_cases him : i.1 < m <;> [exact Or.inl ⟨him, hi⟩; exact Or.inr ⟨not_lt.mp him, i.2, hi⟩]⟩
  · refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂; omega

private lemma seededGreedyApprox_pos {m n : ℕ} (hm₀ : 0 < m) (hm : m ≤ n) {p : Fin n → ℝ}
    (hp : p ∈ sortedPosSimplexSet n) (j : Fin m) : 0 < seededGreedyApprox p m hm j := by
  have hp_simp := mem_sortedPosSimplexSet_iff.mp hp
  rw [seededGreedyApprox_def p hm₀ hm, firstFitLoadsFrom_eq_add_sum hm₀ (greedyCap p m hm)
    (fun r ↦ p (Fin.castLE hm r)) (seededSeedAssign hm₀) p m n j]
  linarith [hp_simp.pos (Fin.castLE hm j), Finset.sum_nonneg (s := Finset.univ.filter
    (fun i : Fin n ↦ m ≤ i.1 ∧ i.1 < n ∧ firstFitAssignFrom hm₀ (greedyCap p m hm)
      (fun r ↦ p (Fin.castLE hm r)) (seededSeedAssign hm₀) p m i = j))
    fun i _ ↦ hp_simp.nonneg i]

private lemma seededGreedyApprox_loads_lt_cap {m n : ℕ} (hm₀ : 0 < m) (hm : m ≤ n)
    {p : Fin n → ℝ} (hp : p ∈ sortedPosSimplexSet n) (k : ℕ) (hk : k ≤ n) (j : Fin m) :
    firstFitLoadsFrom hm₀ (greedyCap p m hm) (fun r ↦ p (Fin.castLE hm r)) p m k j <
      greedyCap p m hm j := by
  have hlb_pos : ∀ r : Fin m, 0 < lowerBoundDist p m hm r :=
    (mem_sortedPosSimplexSet_iff.mp (lowerBoundDist_mem_sortedPosSimplexSet hm₀ hm hp)).pos
  induction k generalizing j with
  | zero => rw [firstFitLoadsFrom, greedyCap_eq hm₀ hm hp j]; linarith [hlb_pos j]
  | succ k ih =>
    have hkn : k < n := hk; rw [firstFitLoadsFrom]
    by_cases hmk : m ≤ k
    · rw [dite_eq_left ⟨hmk, hkn⟩]
      have hsum_b₀ : (∑ r : Fin m, p (Fin.castLE hm r)) =
          ∑ i : Fin n, if i.1 < m then p i else 0 := by
        have hbij : Finset.univ.filter (fun i : Fin n ↦ i.1 < m) =
            Finset.univ.map (Fin.castLEEmb hm) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE]
          exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.2⟩
        rw [← Finset.sum_filter, hbij, Finset.sum_map]; rfl
      have hex := exists_underfull_bin_of_ge hm₀ hm (greedyCap p m hm)
        (fun r ↦ p (Fin.castLE hm r)) (seededSeedAssign hm₀) hp le_rfl hsum_b₀ hmk hkn
      simp only [greedyApproxStep_snd]
      split_ifs with hj
      · subst hj; exact firstFitBin_lt hm₀ hex
      · exact ih (Nat.le_of_succ_le hk) j
    · rw [dite_eq_right (fun h ↦ hmk h.1)]; exact ih (Nat.le_of_succ_le hk) j

private lemma seededGreedyApprox_lt_greedyCap {m n : ℕ} (hm₀ : 0 < m) (hm : m ≤ n)
    {p : Fin n → ℝ} (hp : p ∈ sortedPosSimplexSet n) (j : Fin m) :
    seededGreedyApprox p m hm j < greedyCap p m hm j := by
  rw [seededGreedyApprox_def p hm₀ hm]; exact seededGreedyApprox_loads_lt_cap hm₀ hm hp n le_rfl j

/-- Permutation invariance of base-2 Shannon entropy `shannonEntropyBase2`:
`shannonEntropyBase2 (q ∘ σ) = shannonEntropyBase2 q`. -/
lemma shannonEntropyBase2_comp_equiv {m : ℕ} (q : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    shannonEntropyBase2 (q ∘ σ) = shannonEntropyBase2 q := by
  rw [shannonEntropyBase2_def, shannonEntropyBase2_def]
  exact Equiv.sum_comp σ (fun i ↦ q i * Real.logb 2 (1 / q i))

private lemma shannonEntropyBase2_eq_inv_log_two_mul_sum_negMulLog {m : ℕ} (q : Fin m → ℝ) :
    shannonEntropyBase2 q = (Real.log 2)⁻¹ * ∑ i : Fin m, Real.negMulLog (q i) := by
  rw [shannonEntropyBase2_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.negMulLog, Real.logb, one_div, Real.log_inv]
  ring

/-- Rearrangement inequality for base-2 KL divergence against `lowerBoundDist`: sorting `b` into
non-increasing order via `σ` (`Antitone (b ∘ σ)`) never increases `D(b \Vert lb(p))`. -/
theorem klDivBase2_comp_perm_le_of_antitone {m n : ℕ} (hm₀ : 0 < m) (hm : m ≤ n)
    {p : Fin n → ℝ} (hp : p ∈ sortedPosSimplexSet n) {b : Fin m → ℝ}
    (hb : ∀ j : Fin m, 0 ≤ b j) {σ : Equiv.Perm (Fin m)} (hanti : Antitone (b ∘ σ)) :
    klDivBase2 le_rfl (b ∘ σ) (lowerBoundDist p m hm) ≤
      klDivBase2 le_rfl b (lowerBoundDist p m hm) := by
  set lb : Fin m → ℝ := lowerBoundDist p m hm
  have hlb := mem_sortedPosSimplexSet_iff.mp (lowerBoundDist_mem_sortedPosSimplexSet hm₀ hm hp)
  have h1 := klDivBase2_eq_cross_sub_entropy (q := b ∘ σ) le_rfl
    (fun i ↦ hb (σ i)) (fun i ↦ hlb.pos i)
  have h2 := klDivBase2_eq_cross_sub_entropy (q := b) le_rfl hb (fun i ↦ hlb.pos i)
  rw [h1, h2, shannonEntropyBase2_comp_equiv b σ]
  refine sub_le_sub_right ?_ _
  let g : Fin m → ℝ := fun i ↦ Real.logb 2 (1 / lb i)
  have hg_mono : Monotone g := fun i j hij ↦
    Real.logb_le_logb_of_le one_lt_two (one_div_pos.mpr (hlb.pos i))
      (one_div_le_one_div_of_le (hlb.pos j) (hlb.antitone hij))
  have hrearr := (hanti.antivary hg_mono).sum_mul_le_sum_comp_perm_mul (σ := σ⁻¹)
  change ∑ i : Fin m, (b ∘ σ) i * g i ≤ ∑ i : Fin m, b i * g i
  refine hrearr.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  change b (σ (σ.symm i)) * g i = b i * g i; rw [σ.apply_symm_apply]

/-- `seededSortedGreedyApprox p m hm.le` lies in the ordered positive aggregation set
$\mathcal{A}_m(p)$ for every `p ∈ \mathcal{P}_n` and `0 < m < n`. -/
theorem seededSortedGreedyApprox_mem_aggregationSet {m n : ℕ} {p : Fin n → ℝ}
    (hp : p ∈ sortedPosSimplexSet n) (hm₀ : 0 < m) (hm : m < n) :
    seededSortedGreedyApprox p m hm.le ∈ aggregationSet p m := by
  set b := seededGreedyApprox p m hm.le
  set σ : Equiv.Perm (Fin m) := Tuple.sortDesc b
  have hb_agg := seededGreedyApprox_isAggregationOf hm₀ hm.le p
  have hb_prob := hb_agg.isProbDist (mem_sortedPosSimplexSet_iff.mp hp).isProbDist
  have hb_pos := seededGreedyApprox_pos hm₀ hm.le hp
  rw [isAggregationOf_iff] at hb_agg; rcases hb_agg with ⟨part, hpart, hb_sum⟩
  rw [isFinsetPartition_iff] at hpart; rcases hpart with ⟨hdisj, hunion⟩
  rw [seededSortedGreedyApprox_def, mem_aggregationSet_iff, isSortedPosSimplex_iff,
    isAggregationOf_iff]
  refine ⟨⟨hb_prob.comp_equiv σ, Tuple.antitone_sortDesc b, fun j ↦ hb_pos (σ j)⟩,
    fun i ↦ part (σ i), isFinsetPartition_iff.mpr
      ⟨fun i₁ i₂ hne ↦ hdisj (σ i₁) (σ i₂) fun heq ↦ hne (σ.injective heq), ?_⟩,
    fun i ↦ hb_sum (σ i)⟩
  ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  rcases Finset.mem_biUnion.mp (hunion ▸ Finset.mem_univ j) with ⟨i, _, hi⟩
  exact ⟨σ.symm i, by simpa using hi⟩

/-- Sharp additive approximation guarantee: for `p ∈ \mathcal{P}_n`
and `0 < m < n`, `seededSortedGreedyApprox p m hm.le` lies in `aggregationSet p m` and satisfies
`D(\hat{q} \Vert p) < OPT + 1`. -/
theorem theorem2_sharp_approximation {m n : ℕ} {p : Fin n → ℝ}
    (hp : p ∈ sortedPosSimplexSet n) (hm₀ : 0 < m) (hm : m < n) :
    seededSortedGreedyApprox p m hm.le ∈ aggregationSet p m ∧
      klDivBase2 hm.le (seededSortedGreedyApprox p m hm.le) p < optDiv p m hm.le + 1 := by
  have hmem := seededSortedGreedyApprox_mem_aggregationSet hp hm₀ hm
  have hq_prob := (mem_aggregationSet_iff.mp hmem).1.isProbDist
  set b := seededGreedyApprox p m hm.le
  have hb_prob : IsProbDist b := (seededGreedyApprox_isAggregationOf hm₀ hm.le p).isProbDist
    (mem_sortedPosSimplexSet_iff.mp hp).isProbDist
  have hrearr :
      klDivBase2 le_rfl (seededSortedGreedyApprox p m hm.le) (lowerBoundDist p m hm.le) ≤
        klDivBase2 le_rfl b (lowerBoundDist p m hm.le) := by
    rw [seededSortedGreedyApprox_def]
    exact klDivBase2_comp_perm_le_of_antitone hm₀ hm.le hp (fun j ↦ hb_prob.nonneg j)
      (Tuple.antitone_sortDesc b)
  have hsound := lt_of_le_of_lt hrearr (klDivBase2_lt_logb_one_add_of_lt_greedyCap hm₀ hm.le hp
    hb_prob (seededGreedyApprox_lt_greedyCap hm₀ hm.le hp))
  have hdecomp := lemma3_rel_entropy_sum hp hm₀ hm.le hq_prob
  have hlog_lt := logb_one_add_prefixSum_lt_one hm₀ hm hp
  have hopt := lowerBoundDist_le_optDiv hm₀ hm hp
  refine ⟨hmem, ?_⟩; linarith

/-! ### Section 4: Tightness Family -/

/-- Tightness distribution family $p(\varepsilon) = (1/2 - \varepsilon, 1/2 - \varepsilon,
2\varepsilon)$ on `Fin 3`. -/
noncomputable def tightnessDist (ε : ℝ) : Fin 3 → ℝ := ![1 / 2 - ε, 1 / 2 - ε, 2 * ε]

/-- Definitional unfolding of `tightnessDist`. -/
lemma tightnessDist_def (ε : ℝ) : tightnessDist ε = ![1 / 2 - ε, 1 / 2 - ε, 2 * ε] := by
  unfold tightnessDist; rfl

/-- Pointwise evaluation of `tightnessDist`. -/
@[simp, grind =]
lemma tightnessDist_apply (ε : ℝ) (i : Fin 3) :
    tightnessDist ε i = ![1 / 2 - ε, 1 / 2 - ε, 2 * ε] i := by
  unfold tightnessDist; rfl

/-- For `0 < ε ≤ 1 / 6`, `tightnessDist ε` belongs to the ordered positive simplex
`\mathcal{P}_3`. -/
theorem tightnessDist_mem_sortedPosSimplexSet {ε : ℝ} (hε₀ : 0 < ε) (hε : ε ≤ 1 / 6) :
    tightnessDist ε ∈ sortedPosSimplexSet 3 := by
  rw [mem_sortedPosSimplexSet_iff, isSortedPosSimplex_iff]
  refine ⟨isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_three]; ring
  · fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  · fin_cases i <;> simp <;> linarith

private lemma tightness_greedyCap {ε : ℝ} (hε : ε ≤ 1 / 6) :
    greedyCap (tightnessDist ε) 2 (by omega) = ![1 - ε, 1 - ε] := by
  have hS : ∑ r : Fin 2, tightnessDist ε (Fin.castLE (by omega) r) = 1 - 2 * ε := by
    simp [Fin.sum_univ_two]; ring
  have hS_ne : 1 - 2 * ε ≠ 0 := by linarith
  ext j; rw [greedyCap_apply, lowerBoundDist_apply, hS]; fin_cases j
  all_goals (change (1 + (1 - 2 * ε)) * ((1 / 2 - ε) / (1 - 2 * ε)) = 1 - ε; field_simp; ring)

/-- On the tightness family `0 < ε ≤ 1 / 6`, `greedyApprox` outputs `![1 - 2 * ε, 2 * ε]`, which
already lies in `aggregationSet (tightnessDist ε) 2`. -/
theorem tightness_greedyApprox_eq {ε : ℝ} (hε₀ : 0 < ε) (hε : ε ≤ 1 / 6) :
    greedyApprox (tightnessDist ε) 2 (by omega) = ![1 - 2 * ε, 2 * ε] ∧
      greedyApprox (tightnessDist ε) 2 (by omega) ∈ aggregationSet (tightnessDist ε) 2 := by
  have hcap := tightness_greedyCap hε
  have hm₀ : (0 : ℕ) < 2 := by omega
  set cap := greedyCap (tightnessDist ε) 2 (by omega)
  have hstep (k : ℕ) (hk : k < 3) (prev : Fin 2 → ℝ) (j : Fin 2)
      (hprev : firstFitLoadsFrom hm₀ cap 0 (tightnessDist ε) 0 k = prev)
      (hbin : firstFitBin hm₀ prev cap (tightnessDist ε ⟨k, hk⟩) = j) :
      firstFitLoadsFrom hm₀ cap 0 (tightnessDist ε) 0 (k + 1) =
        fun r ↦ if r = j then prev r + tightnessDist ε ⟨k, hk⟩ else prev r := by
    rw [firstFitLoadsFrom, dite_eq_left ⟨Nat.zero_le k, hk⟩, hprev]; ext r
    rw [greedyApproxStep_snd, hbin]
  have h0 : firstFitLoadsFrom hm₀ cap 0 (tightnessDist ε) 0 0 = ![0, 0] := by
    ext j; fin_cases j <;> simp [firstFitLoadsFrom]
  have h1 : firstFitLoadsFrom hm₀ cap 0 (tightnessDist ε) 0 1 = ![1 / 2 - ε, 0] := by
    rw [hstep 0 (by omega) ![0, 0] 0 h0 (firstFitBin_eq_of_minimal hm₀
      (by rw [hcap, tightnessDist_apply]; change 0 + (1 / 2 - ε) < 1 - ε; linarith)
      (fun k hk ↦ absurd hk (Fin.not_lt_zero k)))]
    ext j; fin_cases j <;> simp [tightnessDist_apply]
  have h2 : firstFitLoadsFrom hm₀ cap 0 (tightnessDist ε) 0 2 = ![1 - 2 * ε, 0] := by
    rw [hstep 1 (by omega) ![1 / 2 - ε, 0] 0 h1 (firstFitBin_eq_of_minimal hm₀
      (by rw [hcap, tightnessDist_apply]; change (1 / 2 - ε) + (1 / 2 - ε) < 1 - ε; linarith)
      (fun k hk ↦ absurd hk (Fin.not_lt_zero k)))]
    ext j; fin_cases j <;> simp [tightnessDist_apply]; ring
  have h3 : firstFitLoadsFrom hm₀ cap 0 (tightnessDist ε) 0 3 = ![1 - 2 * ε, 2 * ε] := by
    rw [hstep 2 (by omega) ![1 - 2 * ε, 0] 1 h2 (firstFitBin_eq_of_minimal hm₀
      (by rw [hcap, tightnessDist_apply]; change 0 + 2 * ε < 1 - ε; linarith) (fun k hk ↦ by
        obtain rfl : k = 0 := Fin.ext (Nat.lt_one_iff.mp hk)
        rw [hcap, tightnessDist_apply]; change ¬ ((1 - 2 * ε) + 2 * ε < 1 - ε); linarith))]
    ext j; fin_cases j <;> simp [tightnessDist_apply]
  have heq : greedyApprox (tightnessDist ε) 2 (by omega) = ![1 - 2 * ε, 2 * ε] := by
    rw [greedyApprox_def (tightnessDist ε) hm₀ (by omega), h3]
  refine ⟨heq, ?_⟩
  rw [heq, mem_aggregationSet_iff, isSortedPosSimplex_iff]
  refine ⟨⟨isProbDist_iff.mpr ⟨fun j ↦ ?_, ?_⟩, fun i j hij ↦ ?_, fun j ↦ ?_⟩,
    isAggregationOf_iff_exists_fun.mpr ⟨![0, 0, 1], fun i ↦ ?_⟩⟩
  · fin_cases j <;> simp <;> linarith
  · simp [Fin.sum_univ_two]
  · fin_cases i <;> fin_cases j <;> simp_all; linarith
  · fin_cases j <;> simp <;> linarith
  · fin_cases i
    · rw [Finset.sum_filter, Fin.sum_univ_three]; simp [tightnessDist_apply]; ring
    · rw [Finset.sum_filter, Fin.sum_univ_three]; simp [tightnessDist_apply]

/-- As `ε → 0⁺`, the KL divergence of `greedyApprox (tightnessDist ε) 2` to `tightnessDist ε`
converges to `1`, showing the `+ 1` additive guarantee is tight. -/
theorem tightness_greedyApprox_limit :
    Filter.Tendsto
      (fun ε ↦ klDivBase2 (by omega : 2 ≤ 3)
        (greedyApprox (tightnessDist ε) 2 (by omega)) (tightnessDist ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hev : (fun ε ↦ klDivBase2 (by omega : 2 ≤ 3)
      (greedyApprox (tightnessDist ε) 2 (by omega)) (tightnessDist ε)) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ (1 - 2 * ε) +
      ((2 * ε * Real.log (2 * ε)) - (2 * ε * Real.log (1 / 2 - ε))) / Real.log 2) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 6)) fun ε hε ↦ ?_
    dsimp only
    rw [(tightness_greedyApprox_eq hε.1 hε.2.le).1, klDivBase2_eq_sum, Fin.sum_univ_two]
    have hhalf_ne : 1 / 2 - ε ≠ 0 := by linarith [hε.2]
    have htwo_eps_ne : (2 * ε) ≠ 0 := by linarith [hε.1]
    have hratio : (1 - 2 * ε) / (1 / 2 - ε) = 2 := by
      rw [show 1 - 2 * ε = 2 * (1 / 2 - ε) by ring, mul_div_cancel_right₀ _ hhalf_ne]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, tightnessDist_apply]
    change (1 - 2 * ε) * Real.logb 2 ((1 - 2 * ε) / (1 / 2 - ε)) +
        (2 * ε) * Real.logb 2 ((2 * ε) / (1 / 2 - ε)) =
      (1 - 2 * ε) + ((2 * ε * Real.log (2 * ε)) - (2 * ε * Real.log (1 / 2 - ε))) / Real.log 2
    rw [hratio, Real.logb_self_eq_one one_lt_two, mul_one, Real.logb,
      Real.log_div htwo_eps_ne hhalf_ne]; ring
  refine Filter.Tendsto.congr' hev.symm ?_
  have h1 : Filter.Tendsto (fun ε : ℝ ↦ 1 - 2 * ε) (nhds (0 : ℝ)) (nhds 1) := by
    simpa using (by fun_prop : ContinuousAt (fun ε : ℝ ↦ 1 - 2 * ε) 0).tendsto
  have h2 : Filter.Tendsto (fun ε : ℝ ↦ 2 * ε * Real.log (2 * ε)) (nhds (0 : ℝ)) (nhds 0) := by
    have hcont : Continuous (fun ε : ℝ ↦ (2 * ε) * Real.log (2 * ε)) := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto
  have h3 :
      Filter.Tendsto (fun ε : ℝ ↦ 2 * ε * Real.log (1 / 2 - ε)) (nhds (0 : ℝ)) (nhds 0) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ (2 * ε) * Real.log (1 / 2 - ε)) 0 := by
      fun_prop (disch := norm_num)
    simpa using hc.tendsto
  have hlim := h1.add ((h2.sub h3).div_const (Real.log 2))
  simp only [sub_self, zero_div, add_zero] at hlim; exact hlim.mono_left nhdsWithin_le_nhds

private lemma tightness_aggregationSet_cases {ε : ℝ} (hε₀ : 0 < ε) (hε : ε ≤ 1 / 6)
    {q : Fin 2 → ℝ} (hq : q ∈ aggregationSet (tightnessDist ε) 2) :
    q = ![1 / 2 + ε, 1 / 2 - ε] ∨ q = ![1 - 2 * ε, 2 * ε] := by
  rcases mem_aggregationSet_iff.mp hq with ⟨hq_simp, hagg⟩
  rcases isSortedPosSimplex_iff.mp hq_simp with ⟨_, hanti, hpos⟩
  obtain ⟨f, hf⟩ := isAggregationOf_iff_exists_fun.mp hagg
  have hq0_pos : 0 < q 0 := hpos 0
  have hq1_pos : 0 < q 1 := hpos 1
  have hq10 : q 1 ≤ q 0 := hanti (by omega : (0 : Fin 2) ≤ 1)
  have hf0 := hf 0
  have hf1 := hf 1
  rw [Finset.sum_filter, Fin.sum_univ_three] at hf0 hf1
  change q 0 = (if f 0 = 0 then 1 / 2 - ε else 0) + (if f 1 = 0 then 1 / 2 - ε else 0) +
      (if f 2 = 0 then 2 * ε else 0) at hf0
  change q 1 = (if f 0 = 1 then 1 / 2 - ε else 0) + (if f 1 = 1 then 1 / 2 - ε else 0) +
      (if f 2 = 1 then 2 * ε else 0) at hf1
  have h01 {x : Fin 2} : x = 0 ∨ x = 1 := by fin_cases x <;> simp
  rcases h01 (x := f 0) with h0 | h0 <;> rcases h01 (x := f 1) with h1 | h1 <;>
    rcases h01 (x := f 2) with h2 | h2 <;> rw [h0, h1, h2] at hf0 hf1 <;>
    simp only [ite_true, Fin.reduceEq, ite_false] at hf0 hf1
  · linarith
  · right; ext i; fin_cases i <;> simp [hf0, hf1]; linarith
  · left; ext i; fin_cases i <;> simp [hf0, hf1]; linarith
  · linarith
  · left; ext i; fin_cases i <;> simp [hf0, hf1]; linarith
  · linarith
  · linarith
  · linarith

/-- Exact optimal aggregation and optimal KL divergence on the tightness family `0 < ε ≤ 1 / 6`:
`q* = ![1 / 2 + ε, 1 / 2 - ε] ∈ \mathcal{A}_2(p(\varepsilon))` attains
`OPT = D(q* \Vert p(\varepsilon)) = (1 / 2 + ε) * \log_2((1 / 2 + ε) / (1 / 2 - ε))`. -/
theorem tightness_optDiv_eq {ε : ℝ} (hε₀ : 0 < ε) (hε : ε ≤ 1 / 6) :
    ![1 / 2 + ε, 1 / 2 - ε] ∈ aggregationSet (tightnessDist ε) 2 ∧
      klDivBase2 (by omega : 2 ≤ 3) ![1 / 2 + ε, 1 / 2 - ε] (tightnessDist ε) =
        (1 / 2 + ε) * Real.logb 2 ((1 / 2 + ε) / (1 / 2 - ε)) ∧
      optDiv (tightnessDist ε) 2 (by omega) =
        (1 / 2 + ε) * Real.logb 2 ((1 / 2 + ε) / (1 / 2 - ε)) := by
  have hp := tightnessDist_mem_sortedPosSimplexSet hε₀ hε
  let qstar : Fin 2 → ℝ := ![1 / 2 + ε, 1 / 2 - ε]
  let qbar : Fin 2 → ℝ := ![1 - 2 * ε, 2 * ε]
  have hqstar : qstar ∈ aggregationSet (tightnessDist ε) 2 := by
    rw [mem_aggregationSet_iff, isSortedPosSimplex_iff]
    refine ⟨⟨isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩, fun i j hij ↦ ?_, fun i ↦ ?_⟩,
      isAggregationOf_iff_exists_fun.mpr ⟨![0, 1, 0], fun i ↦ ?_⟩⟩
    · fin_cases i <;> simp [qstar] <;> linarith
    · simp [qstar, Fin.sum_univ_two]; ring
    · fin_cases i <;> fin_cases j <;> simp_all [qstar]; linarith
    · fin_cases i <;> simp [qstar] <;> linarith
    · fin_cases i
      · rw [Finset.sum_filter, Fin.sum_univ_three]; simp [qstar, tightnessDist_apply]; ring
      · rw [Finset.sum_filter, Fin.sum_univ_three]; simp [qstar, tightnessDist_apply]
  have hkl_star : klDivBase2 (by omega : 2 ≤ 3) qstar (tightnessDist ε) =
      (1 / 2 + ε) * Real.logb 2 ((1 / 2 + ε) / (1 / 2 - ε)) := by
    rw [klDivBase2_eq_sum, Fin.sum_univ_two]
    have hhalf_ne : (1 / 2 - ε) ≠ 0 := by linarith
    simp only [qstar, Matrix.cons_val_zero, Matrix.cons_val_one, tightnessDist_apply]
    change (1 / 2 + ε) * Real.logb 2 ((1 / 2 + ε) / (1 / 2 - ε)) +
        (1 / 2 - ε) * Real.logb 2 ((1 / 2 - ε) / (1 / 2 - ε)) =
      (1 / 2 + ε) * Real.logb 2 ((1 / 2 + ε) / (1 / 2 - ε))
    rw [div_self hhalf_ne, Real.logb_one, mul_zero, add_zero]
  have hstar_le_bar : klDivBase2 (by omega : 2 ≤ 3) qstar (tightnessDist ε) ≤
      klDivBase2 (by omega : 2 ≤ 3) qbar (tightnessDist ε) := by
    have hqbar_mem := (tightness_greedyApprox_eq hε₀ hε).1 ▸ (tightness_greedyApprox_eq hε₀ hε).2
    have hps_star := (mem_aggregationSet_iff.mp hqstar).1.isProbDist
    have hps_bar := (mem_aggregationSet_iff.mp hqbar_mem).1.isProbDist
    have hp_pos : ∀ i : Fin 2, 0 < tightnessDist ε (Fin.castLE (by omega) i) :=
      fun i ↦ (mem_sortedPosSimplexSet_iff.mp hp).pos _
    have hcross : ∀ {q : Fin 2 → ℝ}, IsProbDist q →
        (∑ i : Fin 2, q i * Real.logb 2 (1 / tightnessDist ε (Fin.castLE (by omega) i))) =
          Real.logb 2 (1 / (1 / 2 - ε)) := fun {q} hq ↦ by
      have hsum := hq.sum_eq_one
      rw [Fin.sum_univ_two] at hsum ⊢
      have hc0 : tightnessDist ε (Fin.castLE (by omega) (0 : Fin 2)) = 1 / 2 - ε := rfl
      have hc1 : tightnessDist ε (Fin.castLE (by omega) (1 : Fin 2)) = 1 / 2 - ε := rfl
      rw [hc0, hc1, ← add_mul, hsum, one_mul]
    rw [klDivBase2_eq_cross_sub_entropy (by omega) hps_star.nonneg hp_pos,
      klDivBase2_eq_cross_sub_entropy (by omega) hps_bar.nonneg hp_pos,
      hcross hps_star, hcross hps_bar, sub_le_sub_iff_left,
      shannonEntropyBase2_eq_inv_log_two_mul_sum_negMulLog,
      shannonEntropyBase2_eq_inv_log_two_mul_sum_negMulLog,
      mul_le_mul_iff_of_pos_left (inv_pos.mpr (Real.log_pos one_lt_two)),
      Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [qstar, qbar]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases lt_or_eq_of_le hε with hε_lt | rfl
    · have hden : 0 < 1 - 4 * ε := by linarith
      have hden_ne : 1 - 4 * ε ≠ 0 := hden.ne'
      let t : ℝ := (1 / 2 - ε) / (1 - 4 * ε)
      have ht_mul : t * (1 - 4 * ε) = 1 / 2 - ε := div_mul_cancel₀ _ hden_ne
      have h1t_mul : (1 - t) * (1 - 4 * ε) = 1 / 2 - 3 * ε := by linarith
      have ht₀ : 0 ≤ t := div_nonneg (by linarith) hden.le
      have ht₁ : 0 ≤ 1 - t := by nlinarith
      have htsum : t + (1 - t) = 1 := add_sub_cancel t 1
      have hx : (1 - 2 * ε : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr (by linarith)
      have hy : (2 * ε : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr (by linarith)
      have hc1 := Real.concaveOn_negMulLog.2 hx hy ht₀ ht₁ htsum
      have hc2 := Real.concaveOn_negMulLog.2 hx hy ht₁ ht₀ (by linarith)
      simp only [smul_eq_mul] at hc1 hc2
      have hcomb1 : t * (1 - 2 * ε) + (1 - t) * (2 * ε) = 1 / 2 + ε :=
        mul_right_cancel₀ hden_ne (by linear_combination (1 - 2 * ε) * ht_mul + (2 * ε) * h1t_mul)
      have hcomb2 : (1 - t) * (1 - 2 * ε) + t * (2 * ε) = 1 / 2 - ε :=
        mul_right_cancel₀ hden_ne (by linear_combination (1 - 2 * ε) * h1t_mul + (2 * ε) * ht_mul)
      rw [hcomb1] at hc1
      rw [hcomb2] at hc2
      linarith
    · norm_num
  have hopt : optDiv (tightnessDist ε) 2 (by omega) =
      klDivBase2 (by omega : 2 ≤ 3) qstar (tightnessDist ε) := by
    refine le_antisymm (optDiv_le_of_mem (by omega : 2 ≤ 3) hp hqstar) ?_
    obtain ⟨q₀, hq₀_mem, hq₀_eq⟩ := optDiv_attained (by omega : 0 < 2) (by omega : 2 ≤ 3) hp
    rw [← hq₀_eq]
    rcases tightness_aggregationSet_cases hε₀ hε hq₀_mem with rfl | rfl
    · exact le_rfl
    · exact hstar_le_bar
  exact ⟨hqstar, hkl_star, hopt.trans hkl_star⟩

/-- Upper bound on the optimal aggregation divergence for the tightness family `0 < ε ≤ 1 / 6`,
witnessed by `![1 / 2 + ε, 1 / 2 - ε] ∈ \mathcal{A}_2(p(\varepsilon))`. -/
theorem tightness_optDiv_upper {ε : ℝ} (hε₀ : 0 < ε) (hε : ε ≤ 1 / 6) :
    optDiv (tightnessDist ε) 2 (by omega) ≤
      (1 / 2 + ε) * Real.logb 2 ((1 / 2 + ε) / (1 / 2 - ε)) :=
  (tightness_optDiv_eq hε₀ hε).2.2.le

/-- As `ε → 0⁺`, the optimal achievable divergence `optDiv (tightnessDist ε) 2` converges to
`0`. -/
theorem tightness_optDiv_limit :
    Filter.Tendsto (fun ε ↦ optDiv (tightnessDist ε) 2 (by omega))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlow : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (0 : ℝ) ≤ optDiv (tightnessDist ε) 2 (by omega) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 6)) fun ε hε ↦ ?_
    have hp := tightnessDist_mem_sortedPosSimplexSet hε.1 hε.2.le
    obtain ⟨q, hq_mem, hq_eq⟩ := optDiv_attained (by omega : 0 < 2) (by omega : 2 ≤ 3) hp
    have hp_simp := mem_sortedPosSimplexSet_iff.mp hp
    rw [← hq_eq]
    exact klDivBase2_nonneg (by omega : 2 ≤ 3) (mem_aggregationSet_iff.mp hq_mem).1.isProbDist
      (fun i ↦ hp_simp.nonneg _) (hp_simp.prefixSum_le_one _)
      (fun i h0 ↦ absurd h0 (hp_simp.pos _).ne')
  have hup : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      optDiv (tightnessDist ε) 2 (by omega) ≤
        (1 / 2 + ε) * Real.logb 2 ((1 / 2 + ε) / (1 / 2 - ε)) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 6))
      fun _ hε ↦ tightness_optDiv_upper hε.1 hε.2.le
  have hcont : ContinuousAt
      (fun ε : ℝ ↦ (1 / 2 + ε) * Real.logb 2 ((1 / 2 + ε) / (1 / 2 - ε))) 0 :=
    (continuousAt_const.add continuousAt_id).mul (ContinuousAt.comp
      (Real.continuousAt_logb (b := 2) (by norm_num))
      ((continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
        (by norm_num)))
  have hup_lim : Filter.Tendsto
      (fun ε : ℝ ↦ (1 / 2 + ε) * Real.logb 2 ((1 / 2 + ε) / (1 / 2 - ε))) (nhds 0) (nhds 0) := by
    simpa using hcont.tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hup_lim.mono_left nhdsWithin_le_nhds) hlow hup

end Papers.arxiv_2407_16352
