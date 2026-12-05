module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Ashkan Safari, Tjark
   Vredeveld, "Smoothed Analysis of the k-Swap Neighborhood for Makespan Scheduling",
   arXiv:2411.17245, https://arxiv.org/abs/2411.17245. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_17245/README.md.
-/

public import Papers.arxiv_2411_17245.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Type-1 Improving `k`-Swaps: Monotonicity and Consecutive Run Bound

Formalization of Lemma 3.1 (`lem:llminMonotone`), Lemma 3.2 (`lem:fixTwojobs2`), and Corollary 3.3
(`cor:type1and2`) of Lars Rohwedder, Ashkan Safari, and Tjark Vredeveld, *"Smoothed Analysis of
the k-Swap Neighborhood for Makespan Scheduling"* (`arXiv:2411.17245`, Section 3).

## Main definitions

* `IsType1ImprovingKSwapStep`: single-step transition witnessed by a type-1 improving `k`-swap.
* `IsType2ImprovingKSwapStep`: single-step transition witnessed by a type-2 improving `k`-swap.

## Main results

* `gammaS_card_le_of_type1`: `|γ_s|` is non-increasing under any type-1 improving `k`-swap.
* `sortedLoad_mono_of_type1` (`lem:llminMonotone`): for every `ℓ` whose `ℓ`-min load machine
  belongs to `γ_s(t+1)`, `L_{ℓmin}(t) ≤ L_{ℓmin}(t+1)` across a type-1 improving `k`-swap.
* `exists_type1_sortedLoad_lt_of_mem_gammaS_prev`: concrete 4-machine, 5-job counterexample showing
  that monotonicity in Lemma 3.1 specifically refers to `γ_s(t+1)` and can fail for ranks that
  leave `γ_s(t)` into `γ_l(t+1)`.
* `no_repeat_type1_swap` (`lem:fixTwojobs2`): in a consecutive run of type-1 improving `k`-swaps,
  the same job pair `(A, B)` cannot be swapped again between a critical machine and an
  `ℓ`-min load machine.
* `type1_run_length_le` (`cor:type1and2`): any consecutive sequence of type-1 improving `k`-swaps
  has length at most `m * (2 * n) ^ k`.
-/

public section

namespace Papers.arxiv_2411_17245

open Finset
open Cslib.Algorithms.Lean.Scheduling

variable {n m : ℕ}

/-- Single-step transition witnessed by a type-1 improving `k`-swap. -/
def IsType1ImprovingKSwapStep [NeZero m] (k : ℕ) (p : Fin n → ℝ) (σ σ' : Fin n → Fin m) : Prop :=
  ∃ i i' A B, IsType1ImprovingKSwap k p σ i i' A B ∧ σ' = swapSchedule σ i i' A B

/-- Characterization of `IsType1ImprovingKSwapStep`. -/
theorem isType1ImprovingKSwapStep_iff [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ σ' : Fin n → Fin m} :
    IsType1ImprovingKSwapStep k p σ σ' ↔
      ∃ i i' A B, IsType1ImprovingKSwap k p σ i i' A B ∧ σ' = swapSchedule σ i i' A B :=
  Iff.rfl

/-- Single-step transition witnessed by a type-2 improving `k`-swap. -/
def IsType2ImprovingKSwapStep [NeZero m] (k : ℕ) (p : Fin n → ℝ) (σ σ' : Fin n → Fin m) : Prop :=
  ∃ i i' A B, IsType2ImprovingKSwap k p σ i i' A B ∧ σ' = swapSchedule σ i i' A B

/-- Characterization of `IsType2ImprovingKSwapStep`. -/
theorem isType2ImprovingKSwapStep_iff [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ σ' : Fin n → Fin m} :
    IsType2ImprovingKSwapStep k p σ σ' ↔
      ∃ i i' A B, IsType2ImprovingKSwap k p σ i i' A B ∧ σ' = swapSchedule σ i i' A B :=
  Iff.rfl

/-- Every improving `k`-swap step is either of type-1 or of type-2. -/
theorem isImprovingKSwapStep_iff_type1_or_type2 [NeZero m] {k : ℕ} {p : Fin n → ℝ}
    {σ σ' : Fin n → Fin m} :
    IsImprovingKSwapStep k p σ σ' ↔
      IsType1ImprovingKSwapStep k p σ σ' ∨ IsType2ImprovingKSwapStep k p σ σ' := by
  rw [isImprovingKSwapStep_iff, isType1ImprovingKSwapStep_iff, isType2ImprovingKSwapStep_iff]
  constructor
  · rintro ⟨i, i', A, B, himp, rfl⟩
    rcases isType1_or_isType2 himp with h1 | h2
    · exact Or.inl ⟨i, i', A, B, h1, rfl⟩
    · exact Or.inr ⟨i, i', A, B, h2, rfl⟩
  · rintro (⟨i, i', A, B, h1, rfl⟩ | ⟨i, i', A, B, h2, rfl⟩)
    · exact ⟨i, i', A, B, h1.isImproving, rfl⟩
    · exact ⟨i, i', A, B, h2.isImproving, rfl⟩

/-- The size of `γ_s` does not increase under a type-1 improving `k`-swap. -/
theorem gammaS_card_le_of_type1 [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m}
    {i i' : Fin m} {A B : Finset (Fin n)} (h : IsType1ImprovingKSwap k p σ i i' A B) :
    (gammaS k p (swapSchedule σ i i' A B)).card ≤ (gammaS k p σ).card := by
  set σ' := swapSchedule σ i i' A B
  have hms : makespan p σ' ≤ makespan p σ := makespan_swapSchedule_le h.isImproving
  have hi'_in : i' ∈ gammaS k p σ := mem_gammaS_of_isImprovingKSwap h.isImproving
  have hi'_out : i' ∉ gammaS k p σ' := not_mem_gammaS_iff_mem_gammaL.mpr h.mem_gammaL
  have hsub : (gammaS k p σ').erase i ⊆ (gammaS k p σ).erase i' := by
    intro r hr
    have hri : r ≠ i := (mem_erase.mp hr).1
    have hrS' : r ∈ gammaS k p σ' := (mem_erase.mp hr).2
    have hri' : r ≠ i' := fun hEq ↦ hi'_out (hEq ▸ hrS')
    refine mem_erase.mpr ⟨hri', mem_gammaS.mpr ?_⟩
    have hr_le : load p σ' r ≤ makespan p σ' - deltaMin k p := mem_gammaS.mp hrS'
    rw [load_swapSchedule_other h.isImproving.isKSwap hri hri'] at hr_le
    linarith
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hi'_in] at hcard
  by_cases hi_mem : i ∈ gammaS k p σ'
  · rw [Finset.card_erase_of_mem hi_mem] at hcard
    have hpos : 0 < (gammaS k p σ).card := Finset.card_pos.mpr ⟨i', hi'_in⟩
    omega
  · rw [Finset.erase_eq_of_notMem hi_mem] at hcard
    omega

/-- **Lemma 3.1 (`lem:llminMonotone`, `main.tex:1140–1143`)**: Under a type-1 improving `k`-swap in
iteration `t`, for every rank `ℓ` whose `ℓ`-min load machine lies in `γ_s(t+1)` (equivalently
`ℓ.val < |γ_s(t+1)|`), we have `L_{ℓmin}(t) ≤ L_{ℓmin}(t+1)`. -/
theorem sortedLoad_mono_of_type1 [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m}
    {i i' : Fin m} {A B : Finset (Fin n)} (h : IsType1ImprovingKSwap k p σ i i' A B)
    {ℓ : Fin m} (hℓ : ℓ.val < (gammaS k p (swapSchedule σ i i' A B)).card) :
    sortedLoad p σ ℓ ≤ sortedLoad p (swapSchedule σ i i' A B) ℓ := by
  classical
  let σ' := swapSchedule σ i i' A B
  let x := sortedLoad p σ' ℓ
  rw [sortedLoad_le_iff]
  have hx_le_thr : x ≤ makespan p σ' - deltaMin k p :=
    (sortedLoad_le_threshold_iff k p σ' ℓ).mpr hℓ
  have hℓ_lt : ℓ.val < (univ.filter fun r : Fin m ↦ load p σ' r ≤ x).card :=
    (sortedLoad_le_iff p σ' ℓ x).mp le_rfl
  let S' := univ.filter fun r : Fin m ↦ load p σ' r ≤ x
  let S := univ.filter fun r : Fin m ↦ load p σ r ≤ x
  have hi'_not_S' : i' ∉ S' := by
    intro hi'
    have h1 : load p σ' i' ≤ x := (mem_filter.mp hi').2
    have h2 : makespan p σ' - deltaMin k p < load p σ' i' := mem_gammaL.mp h.mem_gammaL
    linarith
  have hrest : S'.erase i ⊆ S := by
    intro r hr
    have hri : r ≠ i := (mem_erase.mp hr).1
    have hrS' : r ∈ S' := (mem_erase.mp hr).2
    have hri' : r ≠ i' := fun hEq ↦ hi'_not_S' (hEq ▸ hrS')
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hr_le : load p σ' r ≤ x := (mem_filter.mp hrS').2
    rwa [load_swapSchedule_other h.isImproving.isKSwap hri hri'] at hr_le
  have hcard : S'.card ≤ S.card := by
    by_cases hi_mem : i ∈ S'
    · have hi'_in_S : i' ∈ S := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hi_le : load p σ' i ≤ x := (mem_filter.mp hi_mem).2
        exact le_of_lt (h.isImproving.load_fst_gt.trans_le hi_le)
      have hi'_not_erase : i' ∉ S'.erase i := fun hm ↦ hi'_not_S' (mem_erase.mp hm).2
      have hsub : insert i' (S'.erase i) ⊆ S := insert_subset hi'_in_S hrest
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hi'_not_erase, Finset.card_erase_of_mem hi_mem] at h1
      have hpos : 0 < S'.card := Finset.card_pos.mpr ⟨i, hi_mem⟩
      omega
    · rw [Finset.erase_eq_of_notMem hi_mem] at hrest
      exact Finset.card_le_card hrest
  exact lt_of_lt_of_le hℓ_lt hcard

/-- Concrete 4-machine, 5-job, `1`-swap sharpness witness for Lemma 3.1 (`lem:llminMonotone`):
with processing times `p = (0.1, 0.5, 0.75, 0.6, 0.4) ∈ (0, 1]^5` and `δ_min = 0.1 > 0`, moving
the job of size `0.6` from machine 3 to machine 0 is a valid type-1 improving `1`-swap, rank
`ℓ = 2` (0-indexed, i.e., 3rd-min load) belongs to `γ_s(t)` before the swap (load `0.75 ≤ 0.9`),
leaves to `γ_l(t+1)` after the swap, and satisfies `L_{3min}(t+1) = 0.7 < 0.75 = L_{3min}(t)`. -/
theorem exists_type1_sortedLoad_lt_of_mem_gammaS_prev :
    ∃ (p : Fin 5 → ℝ) (σ : Fin 5 → Fin 4) (i i' : Fin 4) (A B : Finset (Fin 5)) (ℓ : Fin 4),
      (∀ j, 0 < p j ∧ p j ≤ 1) ∧
      0 < deltaMin 1 p ∧
      IsType1ImprovingKSwap 1 p σ i i' A B ∧
      ℓ.val < (gammaS 1 p σ).card ∧
      sortedLoad p (swapSchedule σ i i' A B) ℓ < sortedLoad p σ ℓ := by
  let p : Fin 5 → ℝ := ![1 / 10, 5 / 10, 75 / 100, 6 / 10, 4 / 10]
  let σ : Fin 5 → Fin 4 := ![0, 1, 2, 3, 3]
  let i : Fin 4 := 3
  let i' : Fin 4 := 0
  let A : Finset (Fin 5) := {3}
  let B : Finset (Fin 5) := ∅
  let σ' := swapSchedule σ i i' A B
  have hp_range : ∀ j : Fin 5, 0 < p j ∧ p j ≤ 1 := by
    intro j; fin_cases j <;> norm_num [p]
  have hδ_le : deltaMin 1 p ≤ 1 / 10 := by
    have hmem : ({(0 : Fin 5)}, (∅ : Finset (Fin 5))) ∈ validJobPairs 5 1 :=
      mem_validJobPairs.mpr ⟨Finset.disjoint_empty_right _, by simp, by simp⟩
    have hle := deltaMin_le p hmem
    simpa [p, subsetLoad_singleton, subsetLoad_empty] using hle
  have hδ_ge : (1 : ℝ) / 10 ≤ deltaMin 1 p := by
    rw [le_deltaMin_iff p _ (by omega) (by omega)]
    rintro ⟨A₁, B₁⟩ hab
    have h1 := mem_validJobPairs.mp hab
    have hsum : A₁.card + B₁.card = 1 := by omega
    rcases (show (A₁.card = 1 ∧ B₁.card = 0) ∨ (A₁.card = 0 ∧ B₁.card = 1) by omega) with
      ⟨hA, hB⟩ | ⟨hA, hB⟩
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hA
      have rflB : B₁ = ∅ := Finset.card_eq_zero.mp hB
      subst rflB
      simp only [subsetLoad_singleton, subsetLoad_empty, sub_zero]
      fin_cases j <;> norm_num [p]
    · have rflA : A₁ = ∅ := Finset.card_eq_zero.mp hA
      subst rflA
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hB
      simp only [subsetLoad_empty, subsetLoad_singleton, zero_sub, abs_neg]
      fin_cases j <;> norm_num [p]
  have hδ_eq : deltaMin 1 p = 1 / 10 := le_antisymm hδ_le hδ_ge
  have hload_σ : ∀ r : Fin 4, load p σ r = ![1 / 10, 5 / 10, 75 / 100, 1] r := by
    intro r
    rw [load_def, Finset.sum_filter, Fin.sum_univ_five]
    fin_cases r <;> simp [p, σ]
    norm_num
  have hms_σ : makespan p σ = 1 := by
    apply le_antisymm
    · rw [makespan_le_iff]
      intro r
      rw [hload_σ r]
      fin_cases r <;> norm_num
    · have h3 : load p σ 3 = 1 := by simpa using hload_σ 3
      exact h3 ▸ load_le_makespan p σ 3
  have hkswap : IsKSwap 1 σ i i' A B := by
    refine ⟨by decide, ?_, Finset.empty_subset _, by simp [A], by simp [A, B]⟩
    intro j hj
    have hj3 : j = 3 := Finset.mem_singleton.mp hj
    subst hj3
    simp [mem_jobSet, σ, i]
  have himp : IsImprovingKSwap 1 p σ i i' A B := by
    refine ⟨hkswap, ?_, ?_, ?_⟩
    · rw [isCritical_iff, hms_σ]
      simpa [i] using hload_σ 3
    · simp only [A, B, subsetLoad_singleton, subsetLoad_empty, sub_zero]
      norm_num [p]
    · simp only [A, B, i, i', subsetLoad_singleton, subsetLoad_empty, sub_zero]
      have h0 : load p σ 0 = 1 / 10 := by simpa using hload_σ 0
      have h3 : load p σ 3 = 1 := by simpa using hload_σ 3
      have hp3 : p 3 = 6 / 10 := by norm_num [p]
      linarith
  have hload_σ' : ∀ r : Fin 4, load p σ' r = ![7 / 10, 5 / 10, 75 / 100, 4 / 10] r := by
    have h0 := load_swapSchedule_snd (p := p) hkswap
    have h3 := load_swapSchedule_fst (p := p) hkswap
    have h1 := load_swapSchedule_other (p := p) hkswap (r := 1) (by decide) (by decide)
    have h2 := load_swapSchedule_other (p := p) hkswap (r := 2) (by decide) (by decide)
    have hp3 : subsetLoad p A - subsetLoad p B = 6 / 10 := by simp [A, B, p]
    have hl0 : load p σ 0 = 1 / 10 := by simpa using hload_σ 0
    have hl1 : load p σ 1 = 5 / 10 := by simpa using hload_σ 1
    have hl2 : load p σ 2 = 75 / 100 := by simpa using hload_σ 2
    have hl3 : load p σ 3 = 1 := by simpa using hload_σ 3
    intro r
    fin_cases r
    · change load p σ' 0 = 7 / 10; linarith
    · change load p σ' 1 = 5 / 10; linarith
    · change load p σ' 2 = 75 / 100; linarith
    · change load p σ' 3 = 4 / 10; linarith
  have hms_σ' : makespan p σ' = 75 / 100 := by
    apply le_antisymm
    · rw [makespan_le_iff]
      intro r
      rw [hload_σ' r]
      fin_cases r <;> norm_num
    · have h2 : load p σ' 2 = 75 / 100 := by simpa using hload_σ' 2
      exact h2 ▸ load_le_makespan p σ' 2
  have htype1 : IsType1ImprovingKSwap 1 p σ i i' A B := by
    refine ⟨himp, mem_gammaL.mpr ?_⟩
    change makespan p σ' - deltaMin 1 p < load p σ' 0
    have h0 : load p σ' 0 = 7 / 10 := by simpa using hload_σ' 0
    linarith [hms_σ', hδ_eq]
  have hγs_card : (gammaS 1 p σ).card = 3 := by
    have hEq : gammaS 1 p σ = {0, 1, 2} := by
      ext r
      rw [mem_gammaS, hload_σ r, hms_σ, hδ_eq]
      fin_cases r <;> norm_num
    rw [hEq]
    decide
  have hsort_σ : sortedLoad p σ 2 = 75 / 100 := by
    have hle : sortedLoad p σ 2 ≤ 75 / 100 := by
      rw [sortedLoad_le_iff]
      have hEq : (univ.filter fun r : Fin 4 ↦ load p σ r ≤ 75 / 100) = {0, 1, 2} := by
        ext r
        simp only [mem_filter, mem_univ, true_and, hload_σ r]
        fin_cases r <;> norm_num
      rw [hEq]; decide
    have hge : 75 / 100 ≤ sortedLoad p σ 2 := by
      by_contra hlt
      push Not at hlt
      have hcard := (sortedLoad_le_iff p σ 2 (sortedLoad p σ 2)).mp le_rfl
      have hsub : (univ.filter fun r : Fin 4 ↦ load p σ r ≤ sortedLoad p σ 2) ⊆ {0, 1} := by
        intro r hr
        have hle' : load p σ r ≤ sortedLoad p σ 2 := (mem_filter.mp hr).2
        rw [hload_σ r] at hle'
        fin_cases r
        · decide
        · decide
        · exfalso; dsimp at hle'; linarith
        · exfalso; dsimp at hle'; linarith
      have hle2 := Finset.card_le_card hsub
      have h2 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
      omega
    exact le_antisymm hle hge
  have hsort_σ' : sortedLoad p σ' 2 ≤ 7 / 10 := by
    rw [sortedLoad_le_iff]
    have hEq : (univ.filter fun r : Fin 4 ↦ load p σ' r ≤ 7 / 10) = {0, 1, 3} := by
      ext r
      simp only [mem_filter, mem_univ, true_and, hload_σ' r]
      fin_cases r <;> norm_num
    rw [hEq]; decide
  refine ⟨p, σ, i, i', A, B, 2, hp_range, by linarith [hδ_eq], htype1, by omega, ?_⟩
  change sortedLoad p σ' 2 < sortedLoad p σ 2
  linarith [hsort_σ, hsort_σ']

/-- As long as a machine `r ∈ γ_l` does not become critical during an improving `k`-swap sequence,
its job set and load remain unchanged and it remains in `γ_l`. -/
theorem machine_unchanged_until_critical [NeZero m] {k T : ℕ} {p : Fin n → ℝ}
    {σ : Fin (T + 1) → Fin n → Fin m} (hseq : IsImprovingKSwapSeq k p σ)
    {r : Fin m} {s₀ s₁ : Fin (T + 1)} (hs : s₀ ≤ s₁) (hr : r ∈ gammaL k p (σ s₀))
    (hnc : ∀ u : Fin T, s₀.val ≤ u.val → u.val < s₁.val → ¬ IsCritical p (σ u.castSucc) r) :
    jobSet (σ s₁) r = jobSet (σ s₀) r ∧
      load p (σ s₁) r = load p (σ s₀) r ∧
      r ∈ gammaL k p (σ s₁) := by
  induction s₁ using Fin.induction with
  | zero =>
    have hs0 : s₀ = 0 := Fin.ext (Nat.eq_zero_of_le_zero hs)
    subst hs0
    exact ⟨rfl, rfl, hr⟩
  | succ s₁ ih =>
    rcases eq_or_lt_of_le hs with rfl | hlt
    · exact ⟨rfl, rfl, hr⟩
    · have hs_le : s₀ ≤ s₁.castSucc := Fin.le_castSucc_iff.mpr hlt
      have hnc_prev : ∀ u : Fin T, s₀.val ≤ u.val → u.val < s₁.castSucc.val →
          ¬ IsCritical p (σ u.castSucc) r :=
        fun u hu1 hu2 ↦ hnc u hu1 (Nat.lt_trans hu2 (Nat.lt_succ_self _))
      obtain ⟨hjob, hload, hγ⟩ := ih hs_le hnc_prev
      obtain ⟨i, i', A, B, himp, hEq⟩ := isImprovingKSwapStep_iff.mp (hseq.step s₁)
      have hnotcrit : ¬ IsCritical p (σ s₁.castSucc) r :=
        hnc s₁ hs_le (Nat.lt_succ_self _)
      have hri : r ≠ i := fun hE ↦ hnotcrit (hE ▸ himp.isCritical)
      have hri' : r ≠ i' := fun hE ↦
        (not_mem_gammaS_iff_mem_gammaL.mpr hγ) (hE ▸ mem_gammaS_of_isImprovingKSwap himp)
      have hjob' : jobSet (σ s₁.succ) r = jobSet (σ s₁.castSucc) r := by
        rw [hEq]
        exact jobSet_swapSchedule_other himp.isKSwap hri hri'
      have hload' : load p (σ s₁.succ) r = load p (σ s₁.castSucc) r := by
        rw [hEq]
        exact load_swapSchedule_other himp.isKSwap hri hri'
      have hms' : makespan p (σ s₁.succ) ≤ makespan p (σ s₁.castSucc) := by
        rw [hEq]
        exact makespan_swapSchedule_le himp
      have hγ' : r ∈ gammaL k p (σ s₁.succ) := by
        rw [mem_gammaL, hload']
        linarith [mem_gammaL.mp hγ]
      exact ⟨hjob'.trans hjob, hload'.trans hload, hγ'⟩

/-- Multi-step monotonicity of `|γ_s|` and `sortedLoad` along a consecutive run of type-1 improving
`k`-swaps. -/
theorem sortedLoad_mono_of_type1_run [NeZero m] {k T : ℕ} {p : Fin n → ℝ}
    {σ : Fin (T + 1) → Fin n → Fin m}
    {s₀ s₁ : Fin (T + 1)} (hs : s₀ ≤ s₁)
    (htype1 : ∀ u : Fin T, s₀.val ≤ u.val → u.val < s₁.val →
      IsType1ImprovingKSwapStep k p (σ u.castSucc) (σ u.succ))
    {ℓ : Fin m} (hℓ : ℓ.val < (gammaS k p (σ s₁)).card) :
    sortedLoad p (σ s₀) ℓ ≤ sortedLoad p (σ s₁) ℓ := by
  induction s₁ using Fin.induction with
  | zero =>
    have hs0 : s₀ = 0 := Fin.ext (Nat.eq_zero_of_le_zero hs)
    subst hs0
    exact le_rfl
  | succ s₁ ih =>
    rcases eq_or_lt_of_le hs with rfl | hlt
    · exact le_rfl
    · have hs_le : s₀ ≤ s₁.castSucc := Fin.le_castSucc_iff.mpr hlt
      obtain ⟨i, i', A, B, ht1, hEq⟩ :=
        isType1ImprovingKSwapStep_iff.mp (htype1 s₁ hs_le (Nat.lt_succ_self _))
      have hℓ_prev : ℓ.val < (gammaS k p (σ s₁.castSucc)).card := by
        have hcard := gammaS_card_le_of_type1 ht1
        rw [← hEq] at hcard
        exact lt_of_lt_of_le hℓ hcard
      have hstep : sortedLoad p (σ s₁.castSucc) ℓ ≤ sortedLoad p (σ s₁.succ) ℓ := by
        rw [hEq]
        exact sortedLoad_mono_of_type1 ht1 (hEq ▸ hℓ)
      have hprev := ih hs_le
        (fun u hu1 hu2 ↦ htype1 u hu1 (Nat.lt_trans hu2 (Nat.lt_succ_self _))) hℓ_prev
      exact hprev.trans hstep

/-- **Lemma 3.2 (`lem:fixTwojobs2`, `main.tex:1153–1156`)**: If an improving `k`-swap of type-1 at
iteration `t₁` swaps `A` on critical machine `i₁` with `B` on an `ℓ`-min load machine `i₁'`, and
every step in `[t₁, t₂)` is of type-1, then at iteration `t₂ > t₁` it is impossible to perform an
improving `k`-swap of the same `A` (on a critical machine `i₂`) with `B` (on an `ℓ`-min load
machine `i₂'`). -/
theorem no_repeat_type1_swap [NeZero m] {k T : ℕ} {p : Fin n → ℝ}
    {σ : Fin (T + 1) → Fin n → Fin m} (hseq : IsImprovingKSwapSeq k p σ)
    {t₁ t₂ : Fin T} (ht : t₁ < t₂)
    (htype1 : ∀ u : Fin T, t₁.val ≤ u.val → u.val < t₂.val →
      IsType1ImprovingKSwapStep k p (σ u.castSucc) (σ u.succ))
    {i₁ i₁' i₂ i₂' ℓ : Fin m} {A B : Finset (Fin n)}
    (h1 : IsType1ImprovingKSwap k p (σ t₁.castSucc) i₁ i₁' A B)
    (h1_eq : σ t₁.succ = swapSchedule (σ t₁.castSucc) i₁ i₁' A B)
    (h1_lmin : IsLMinMachine p (σ t₁.castSucc) ℓ i₁')
    (h2 : IsImprovingKSwap k p (σ t₂.castSucc) i₂ i₂' A B)
    (h2_lmin : IsLMinMachine p (σ t₂.castSucc) ℓ i₂') : False := by
  classical
  have ht1_le_t2 : t₁.succ ≤ t₂.castSucc := by
    change t₁.val + 1 ≤ t₂.val
    exact ht
  have hi1'_γL : i₁' ∈ gammaL k p (σ t₁.succ) := h1_eq ▸ h1.mem_gammaL
  have hms_t2_le : makespan p (σ t₂.castSucc) ≤ load p (σ t₁.succ) i₁' := by
    let critSet := (univ : Finset (Fin T)).filter fun u ↦
      t₁.succ.val ≤ u.val ∧ u.val < t₂.castSucc.val ∧ IsCritical p (σ u.castSucc) i₁'
    by_cases hne : critSet.Nonempty
    · let u₀ := critSet.min' hne
      have hu₀_mem : u₀ ∈ critSet := Finset.min'_mem critSet hne
      have hu₀_props := (mem_filter.mp hu₀_mem).2
      have hnc : ∀ u : Fin T, t₁.succ.val ≤ u.val → u.val < u₀.castSucc.val →
          ¬ IsCritical p (σ u.castSucc) i₁' := by
        intro u hu1 hu2 hcr
        have hu_in : u ∈ critSet := mem_filter.mpr
          ⟨mem_univ _, hu1, Nat.lt_trans hu2 hu₀_props.2.1, hcr⟩
        have hle := Finset.min'_le critSet u hu_in
        exact not_lt_of_ge hle hu2
      have hunch := machine_unchanged_until_critical hseq (r := i₁')
        (s₀ := t₁.succ) (s₁ := u₀.castSucc) hu₀_props.1 hi1'_γL hnc
      have hms_u0 : makespan p (σ u₀.castSucc) = load p (σ t₁.succ) i₁' := by
        have hcr : load p (σ u₀.castSucc) i₁' = makespan p (σ u₀.castSucc) :=
          hu₀_props.2.2.load_eq
        linarith [hunch.2.1]
      have hle_u0 : u₀.castSucc ≤ t₂.castSucc := le_of_lt hu₀_props.2.1
      exact (makespan_antitone_of_seq hseq hle_u0).trans_eq hms_u0
    · have hnc : ∀ u : Fin T, t₁.succ.val ≤ u.val → u.val < t₂.castSucc.val →
          ¬ IsCritical p (σ u.castSucc) i₁' := by
        intro u hu1 hu2 hcr
        exact hne ⟨u, mem_filter.mpr ⟨mem_univ _, hu1, hu2, hcr⟩⟩
      have hunch := machine_unchanged_until_critical hseq (r := i₁')
        (s₀ := t₁.succ) (s₁ := t₂.castSucc) ht1_le_t2 hi1'_γL hnc
      obtain ⟨j, hjA⟩ := Finset.card_pos.mp
        (Nat.lt_of_lt_of_le Nat.zero_lt_one h1.isImproving.isKSwap.one_le_card_fst)
      have hj_i1' : j ∈ jobSet (σ t₂.castSucc) i₁' := by
        rw [hunch.1, h1_eq, jobSet_swapSchedule_snd h1.isImproving.isKSwap]
        exact mem_union_right _ hjA
      have hj_i2 : j ∈ jobSet (σ t₂.castSucc) i₂ := h2.isKSwap.subset_fst hjA
      have hi2_eq : i₂ = i₁' := (mem_jobSet.mp hj_i2).symm.trans (mem_jobSet.mp hj_i1')
      have hcr : load p (σ t₂.castSucc) i₁' = makespan p (σ t₂.castSucc) :=
        hi2_eq ▸ h2.isCritical.load_eq
      linarith [hunch.2.1]
  have hi2'_γS : i₂' ∈ gammaS k p (σ t₂.castSucc) := mem_gammaS_of_isImprovingKSwap h2
  have hℓ_lt : ℓ.val < (gammaS k p (σ t₂.castSucc)).card := by
    rw [← sortedLoad_le_threshold_iff, ← h2_lmin.load_eq]
    exact mem_gammaS.mp hi2'_γS
  have hsort_le : sortedLoad p (σ t₁.castSucc) ℓ ≤ sortedLoad p (σ t₂.castSucc) ℓ :=
    sortedLoad_mono_of_type1_run (le_of_lt ht) htype1 hℓ_lt
  have hload_i1'_next :
      load p (σ t₁.succ) i₁' = load p (σ t₁.castSucc) i₁' + (subsetLoad p A - subsetLoad p B) := by
    rw [h1_eq]
    exact load_swapSchedule_snd h1.isImproving.isKSwap
  linarith [h1_lmin.load_eq, h2_lmin.load_eq, h2.isCritical.load_eq, h2.sub_lt_load_sub]

/-- **Corollary 3.3 (`cor:type1and2`, `main.tex:1177–1180`)**: In any consecutive sequence of type-1
improving `k`-swaps, the number of iterations is at most `m * (2 * n) ^ k`. -/
theorem type1_run_length_le [NeZero m] {k L : ℕ} {p : Fin n → ℝ}
    {σ : Fin (L + 1) → Fin n → Fin m}
    (htype1 : ∀ t : Fin L, IsType1ImprovingKSwapStep k p (σ t.castSucc) (σ t.succ)) :
    L ≤ m * (2 * n) ^ k := by
  classical
  have hseq : IsImprovingKSwapSeq k p σ :=
    isImprovingKSwapSeq_iff.mpr fun t ↦
      isImprovingKSwapStep_iff_type1_or_type2.mpr (Or.inl (htype1 t))
  have htype1_wit : ∀ t : Fin L, ∃ i i' A B,
      IsType1ImprovingKSwap k p (σ t.castSucc) i i' A B ∧
        σ t.succ = swapSchedule (σ t.castSucc) i i' A B :=
    fun t ↦ isType1ImprovingKSwapStep_iff.mp (htype1 t)
  choose i i' A B hstep hEq using htype1_wit
  have hpair : ∀ t : Fin L, (A t, B t) ∈ validJobPairs n k := by
    intro t
    have hA1 : 1 ≤ (A t).card := (hstep t).isImproving.isKSwap.one_le_card_fst
    exact mem_validJobPairs.mpr
      ⟨(hstep t).isImproving.isKSwap.disjoint, by omega,
        (hstep t).isImproving.isKSwap.card_add_le⟩
  choose ℓ hℓ using fun t : Fin L ↦ exists_isLMinMachine p (σ t.castSucc) (i' t)
  let tag : Fin L → Fin m × { ab // ab ∈ validJobPairs n k } :=
    fun t ↦ (ℓ t, ⟨(A t, B t), hpair t⟩)
  have hinj : Function.Injective tag := by
    intro t₁ t₂ htag
    by_contra hne
    have hℓ_eq : ℓ t₁ = ℓ t₂ := congrArg Prod.fst htag
    have hab_eq : (A t₁, B t₁) = (A t₂, B t₂) := congrArg (fun z ↦ z.2.val) htag
    have hA_eq : A t₁ = A t₂ := congrArg Prod.fst hab_eq
    have hB_eq : B t₁ = B t₂ := congrArg Prod.snd hab_eq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact no_repeat_type1_swap hseq hlt (fun u _ _ ↦ htype1 u)
        (hstep t₁) (hEq t₁) (hℓ t₁)
        (hA_eq ▸ hB_eq ▸ (hstep t₂).isImproving) (hℓ_eq ▸ hℓ t₂)
    · exact no_repeat_type1_swap hseq hgt (fun u _ _ ↦ htype1 u)
        (hstep t₂) (hEq t₂) (hℓ t₂)
        (hA_eq.symm ▸ hB_eq.symm ▸ (hstep t₁).isImproving) (hℓ_eq.symm ▸ hℓ t₁)
  have hcard := Fintype.card_le_of_injective tag hinj
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe] at hcard
  exact hcard.trans (Nat.mul_le_mul_left m (card_validJobPairs_le n k))

end Papers.arxiv_2411_17245
