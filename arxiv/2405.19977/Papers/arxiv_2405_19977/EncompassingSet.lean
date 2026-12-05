module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Dütting, Federico Fusco, Silvio
   Lattanzi, Ashkan Norouzi-Fard, Morteza Zadimoghaddam, "Consistent Submodular Maximization",
   arXiv:2405.19977, https://arxiv.org/abs/2405.19977. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19977.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The Encompassing-Set Algorithm

This module formalizes Section 4 (`sec:window`, Algorithm `alg:window-swapping`, Lemma `lem:OPTvsV`,
Lemma `lem:SvsV`, and Theorem `thm:1consistent`) of *Consistent Submodular Maximization*
(`arXiv:2405.19977`).

The `Encompassing-Set` algorithm maintains a benchmark set `B_t` and a FIFO solution queue `S_t` of
the at most `k` most recently accepted elements. An arriving element `e_t` is accepted whenever its
marginal gain to `B_{t-1}` is at least `(β / k) * f(B_{t-1})`, where `β = 1.14`.

## Main definitions

* `Papers.arxiv_2405_19977.EncompassingState`: benchmark set `B` and ordered solution queue `S`.
* `Papers.arxiv_2405_19977.encompassingBeta`: threshold parameter `β = 114 / 100 = 1.14`.
* `Papers.arxiv_2405_19977.encompassingStep`, `Papers.arxiv_2405_19977.encompassingAlg`:
  one-pass streaming implementation as a `Cslib.Streaming.Algorithm`.

## Main results

* `Papers.arxiv_2405_19977.encompassing_opt_le_benchmark`: Lemma `lem:OPTvsV`,
  `f(OPT_t) ≤ (1 + β) * f(B_t)`.
* `Papers.arxiv_2405_19977.encompassing_benchmark_ge_sdiff`: Lemma `lem:SvsV`,
  `(1 + β / k)^k * f(B_t \ S_t) ≤ f(B_t)`.
* `Papers.arxiv_2405_19977.encompassing_approx_exact`: exact factor
  `((1 + β / k)^k * (1 + β)) / ((1 + β / k)^k - 1)`.
* `Papers.arxiv_2405_19977.encompassing_one_consistent_and_approx`: Theorem `thm:1consistent`
  (`1`-consistency and `3.147 + O(1 / k)` approximation).
-/

public section

namespace Papers.arxiv_2405_19977

open Cslib.Algorithms.Lean.Submodular

/-! ## Algorithm definition (`alg:window-swapping`) -/

/-- State of `Encompassing-Set`: the benchmark set `B` and the ordered queue `S` of the last at
most `k` accepted elements (oldest element at the head). -/
@[ext] structure EncompassingState (α : Type*) where
  /-- Current benchmark set `B_t`. -/
  benchmark : Finset α
  /-- Current solution elements in insertion order (`S_t`). -/
  solutionList : List α

/-- Default threshold parameter `β = 1.14` from Algorithm `alg:window-swapping`. -/
noncomputable def encompassingBeta : ℝ := 114 / 100

/-- Single insertion step of `Encompassing-Set` (`alg:window-swapping`). -/
noncomputable def encompassingStep {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (k : ℕ)
    (β : ℝ) (st : EncompassingState α) (e : α) : EncompassingState α := by
  classical
  exact
    if (β / (k : ℝ)) * f st.benchmark ≤ marginalGain f st.benchmark e then
      let B' := insert e st.benchmark
      let S' :=
        if e ∈ st.solutionList then st.solutionList
        else if st.solutionList.length < k then st.solutionList ++ [e]
        else st.solutionList.tail ++ [e]
      ⟨B', S'⟩
    else
      st

/-- `Encompassing-Set` packaged as a deterministic `Cslib.Streaming.Algorithm`. -/
noncomputable def encompassingAlg {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (k : ℕ)
    (β : ℝ) : Cslib.Streaming.Algorithm (EncompassingState α) α (Finset α) where
  init := ⟨∅, []⟩
  update := encompassingStep f k β
  output st := st.solutionList.toFinset

/-! ## Consistency and invariant analysis -/

section AlgorithmAnalysis

variable {α : Type*} [DecidableEq α]

private theorem toFinset_append_singleton (L : List α) (e : α) :
    (L ++ [e]).toFinset = insert e L.toFinset := by
  ext x
  simp

private theorem encompassingStep_output_subset (f : Finset α → ℝ) (k : ℕ) (β : ℝ)
    (st : EncompassingState α) (e : α) :
    (encompassingStep f k β st e).solutionList.toFinset ⊆ insert e st.solutionList.toFinset := by
  classical
  unfold encompassingStep
  split_ifs with htest hmem hlt
  · exact Finset.subset_insert e _
  · rw [toFinset_append_singleton]
  · rw [toFinset_append_singleton]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | htail
    · exact Finset.mem_insert_self x _
    · exact Finset.mem_insert_of_mem
        (List.mem_toFinset.mpr (List.mem_of_mem_tail (List.mem_toFinset.mp htail)))
  · exact Finset.subset_insert e _

/-- `Encompassing-Set` adds at most one new element to its solution per insertion
(`1`-consistency). -/
theorem encompassing_stepConsistent (f : Finset α → ℝ) (k : ℕ) (β : ℝ) :
    IsStepConsistent 1 (encompassingAlg f k β).run := by
  refine isStepConsistent_of_forall fun s e ↦ ?_
  have hrun : (encompassingAlg f k β).run (s ++ [e]) =
      (encompassingStep f k β ((encompassingAlg f k β).state s) e).solutionList.toFinset := by
    simp only [Cslib.Streaming.Algorithm.run, Cslib.Streaming.Algorithm.state_append,
      Cslib.Streaming.Algorithm.stateFrom_cons, Cslib.Streaming.Algorithm.stateFrom_nil,
      encompassingAlg]
  rw [hrun]
  have hsub : (encompassingStep f k β ((encompassingAlg f k β).state s) e).solutionList.toFinset \
      ((encompassingAlg f k β).run s) ⊆ {e} := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
    have hmem := encompassingStep_output_subset f k β ((encompassingAlg f k β).state s) e hx1
    rcases Finset.mem_insert.mp hmem with rfl | hxold
    · exact Finset.mem_singleton_self x
    · exact (hx2 hxold).elim
  calc
    ((encompassingStep f k β ((encompassingAlg f k β).state s) e).solutionList.toFinset \
        (encompassingAlg f k β).run s).card
        ≤ ({e} : Finset α).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton e

/-- `Encompassing-Set` is `1`-consistent on every stream. -/
theorem encompassing_consistent (f : Finset α → ℝ) (k : ℕ) (β : ℝ) (stream : List α) :
    IsConsistentOn 1 (encompassingAlg f k β).run stream :=
  (encompassing_stepConsistent f k β).isConsistentOn stream

private structure EncompassingInv (f : Finset α → ℝ) (k : ℕ) (β : ℝ)
    (seen : Finset α) (st : EncompassingState α) : Prop where
  benchmark_sub : st.benchmark ⊆ seen
  sol_sub_benchmark : st.solutionList.toFinset ⊆ st.benchmark
  len_le : st.solutionList.length ≤ k
  eq_of_lt : st.solutionList.length < k → st.benchmark = st.solutionList.toFinset
  rejected_bound : ∀ x ∈ seen, x ∉ st.benchmark →
    marginalGain f st.benchmark x ≤ (β / (k : ℝ)) * f st.benchmark
  tail_growth : ∀ i, i ≤ st.solutionList.length →
    (1 + β / (k : ℝ)) ^ (st.solutionList.length - i) *
      f (st.benchmark \ (st.solutionList.drop i).toFinset) ≤ f st.benchmark

private theorem encompassingInv_init (f : Finset α → ℝ) (k : ℕ) (β : ℝ) (hf0 : f ∅ = 0) :
    EncompassingInv f k β ∅ (encompassingAlg f k β).init where
  benchmark_sub := Finset.Subset.refl ∅
  sol_sub_benchmark := by simp [encompassingAlg]
  len_le := by simp [encompassingAlg]
  eq_of_lt := by simp [encompassingAlg]
  rejected_bound := by intro x hx; exact (Finset.notMem_empty x hx).elim
  tail_growth := by
    intro i hi
    simp only [encompassingAlg, List.length_nil, Nat.le_zero] at hi
    subst hi
    simp [encompassingAlg, hf0]

private theorem encompassingInv_step {f : Finset α → ℝ} {k : ℕ} {β : ℝ}
    (hk : 0 < k) (hβ : 0 < β) (hf0 : f ∅ = 0) (hmono : Monotone f) (hsub : IsSubmodular f)
    {seen : Finset α} {st : EncompassingState α} (hinv : EncompassingInv f k β seen st) (e : α) :
    EncompassingInv f k β (insert e seen) (encompassingStep f k β st e) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hβk_pos : 0 < β / (k : ℝ) := div_pos hβ hk_pos
  have h1βk_pos : 0 ≤ 1 + β / (k : ℝ) := by linarith
  unfold encompassingStep
  by_cases htest : (β / (k : ℝ)) * f st.benchmark ≤ marginalGain f st.benchmark e
  · simp only [htest, ↓reduceIte]
    -- Element `e` passes the marginal-gain threshold.
    have hgain_expand : (1 + β / (k : ℝ)) * f st.benchmark ≤ f (insert e st.benchmark) := by
      have hmg : marginalGain f st.benchmark e = f (insert e st.benchmark) - f st.benchmark := rfl
      linarith
    have hB'_sub : insert e st.benchmark ⊆ insert e seen :=
      Finset.insert_subset_insert e hinv.benchmark_sub
    have hrej' : ∀ x ∈ insert e seen, x ∉ insert e st.benchmark →
        marginalGain f (insert e st.benchmark) x ≤ (β / (k : ℝ)) * f (insert e st.benchmark) := by
      intro x hx hxnot
      have hne : x ≠ e := by
        rintro rfl
        exact hxnot (Finset.mem_insert_self x _)
      have hxseen : x ∈ seen := (Finset.mem_insert.mp hx).resolve_left hne
      have hxB : x ∉ st.benchmark := fun h ↦ hxnot (Finset.mem_insert_of_mem h)
      have hle1 := hsub.marginalGain_le x (Finset.subset_insert e st.benchmark) hxnot
      have hle2 := hinv.rejected_bound x hxseen hxB
      have hle3 : (β / (k : ℝ)) * f st.benchmark ≤ (β / (k : ℝ)) * f (insert e st.benchmark) :=
        mul_le_mul_of_nonneg_left (hmono (Finset.subset_insert e st.benchmark)) hβk_pos.le
      linarith
    -- Handle the case `e ∈ st.benchmark` first (forces `f st.benchmark = 0`).
    by_cases heB : e ∈ st.benchmark
    · have hfB0 : f st.benchmark = 0 := by
        have hmg0 : marginalGain f st.benchmark e = 0 := marginalGain_of_mem heB
        have hfB_nonneg : 0 ≤ f st.benchmark :=
          nonneg_of_empty_nonneg_of_monotone hf0.ge hmono st.benchmark
        have hle0 : (β / (k : ℝ)) * f st.benchmark ≤ 0 := hmg0 ▸ htest
        nlinarith
      have hBins : insert e st.benchmark = st.benchmark := Finset.insert_eq_of_mem heB
      have htail_zero : ∀ (L : List α) (i : ℕ),
          (1 + β / (k : ℝ)) ^ (L.length - i) *
            f (insert e st.benchmark \ (L.drop i).toFinset) ≤ f (insert e st.benchmark) := by
        intro L i
        rw [hBins, hfB0]
        have hsdiff_le : f (st.benchmark \ (L.drop i).toFinset) ≤ f st.benchmark :=
          hmono Finset.sdiff_subset
        have hsdiff_nonneg : 0 ≤ f (st.benchmark \ (L.drop i).toFinset) :=
          nonneg_of_empty_nonneg_of_monotone hf0.ge hmono _
        have hsdiff0 : f (st.benchmark \ (L.drop i).toFinset) = 0 := by linarith
        rw [hsdiff0, mul_zero]
      split_ifs with heS hlen
      · exact ⟨hB'_sub, hinv.sol_sub_benchmark.trans (Finset.subset_insert e _),
          hinv.len_le, fun hlt ↦ by rw [hBins, hinv.eq_of_lt hlt], hrej',
          fun i _ ↦ htail_zero st.solutionList i⟩
      · exfalso
        have heq := hinv.eq_of_lt hlen
        exact heS (List.mem_toFinset.mp (heq ▸ heB))
      · refine ⟨hB'_sub, ?_, ?_, ?_, hrej', fun i _ ↦ htail_zero (st.solutionList.tail ++ [e]) i⟩
        · rw [toFinset_append_singleton]
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | htail
          · exact Finset.mem_insert_self x _
          · exact Finset.mem_insert_of_mem (hinv.sol_sub_benchmark
              (List.mem_toFinset.mpr (List.mem_of_mem_tail (List.mem_toFinset.mp htail))))
        · have hlen_eq : st.solutionList.length = k := by have := hinv.len_le; omega
          simp [hlen_eq, hk]
        · intro hlt
          have hlen_eq : st.solutionList.length = k := by have := hinv.len_le; omega
          simp only [List.length_append, List.length_tail, List.length_singleton, hlen_eq] at hlt
          omega
    · -- Main case: `e ∉ st.benchmark`, hence `e ∉ st.solutionList`.
      have heS : e ∉ st.solutionList :=
        fun h ↦ heB (hinv.sol_sub_benchmark (List.mem_toFinset.mpr h))
      simp only [heS, ↓reduceIte]
      split_ifs with hlen
      · -- Subcase `|S| < k`: append `e` to `S`.
        refine ⟨hB'_sub, ?_, ?_, ?_, hrej', ?_⟩
        · rw [toFinset_append_singleton]
          exact Finset.insert_subset_insert e hinv.sol_sub_benchmark
        · simp only [List.length_append, List.length_singleton]
          omega
        · intro _
          rw [toFinset_append_singleton, hinv.eq_of_lt hlen]
        · intro i hi
          simp only [List.length_append, List.length_singleton] at hi ⊢
          by_cases hi_top : i = st.solutionList.length + 1
          · subst hi_top
            simp only [Nat.sub_self, pow_zero, one_mul]
            exact hmono Finset.sdiff_subset
          · have hi_le : i ≤ st.solutionList.length := by omega
            have hdrop : (st.solutionList ++ [e]).drop i = st.solutionList.drop i ++ [e] :=
              List.drop_append_of_le_length hi_le
            have hsdiff : insert e st.benchmark \ (st.solutionList.drop i ++ [e]).toFinset =
                st.benchmark \ (st.solutionList.drop i).toFinset := by
              rw [toFinset_append_singleton]
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
              constructor
              · rintro ⟨rfl | hxB, hxe, _⟩
                · exact (hxe rfl).elim
                · exact ⟨hxB, ‹_›⟩
              · rintro ⟨hxB, hxnot⟩
                exact ⟨Or.inr hxB, fun h ↦ heB (h ▸ hxB), hxnot⟩
            have hexp : st.solutionList.length + 1 - i = (st.solutionList.length - i) + 1 := by
              omega
            rw [hdrop, hsdiff, hexp, pow_succ', mul_assoc]
            calc
              (1 + β / (k : ℝ)) * ((1 + β / (k : ℝ)) ^ (st.solutionList.length - i) *
                  f (st.benchmark \ (st.solutionList.drop i).toFinset))
                  ≤ (1 + β / (k : ℝ)) * f st.benchmark :=
                    mul_le_mul_of_nonneg_left (hinv.tail_growth i hi_le) h1βk_pos
              _ ≤ f (insert e st.benchmark) := hgain_expand
      · -- Subcase `|S| = k`: drop oldest element (`tail`) and append `e`.
        have hlen_eq : st.solutionList.length = k := by have := hinv.len_le; omega
        have hlen_new : (st.solutionList.tail ++ [e]).length = k := by
          simp only [List.length_append, List.length_tail, List.length_singleton, hlen_eq]
          omega
        refine ⟨hB'_sub, ?_, le_of_eq hlen_new, fun hlt ↦ by dsimp only at hlt; omega, hrej', ?_⟩
        · rw [toFinset_append_singleton]
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | htail
          · exact Finset.mem_insert_self x _
          · exact Finset.mem_insert_of_mem (hinv.sol_sub_benchmark
              (List.mem_toFinset.mpr (List.mem_of_mem_tail (List.mem_toFinset.mp htail))))
        · intro i hi
          rw [hlen_new] at hi ⊢
          by_cases hi_top : i = k
          · subst hi_top
            simp only [Nat.sub_self, pow_zero, one_mul]
            exact hmono Finset.sdiff_subset
          · have hi_lt : i < k := by omega
            have hi_le_tail : i ≤ st.solutionList.tail.length := by
              rw [List.length_tail, hlen_eq]; omega
            have hdrop : (st.solutionList.tail ++ [e]).drop i =
                st.solutionList.drop (i + 1) ++ [e] := by
              rw [List.drop_append_of_le_length hi_le_tail, List.drop_tail]
            have hsdiff : insert e st.benchmark \ (st.solutionList.drop (i + 1) ++ [e]).toFinset =
                st.benchmark \ (st.solutionList.drop (i + 1)).toFinset := by
              rw [toFinset_append_singleton]
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
              constructor
              · rintro ⟨rfl | hxB, hxe, _⟩
                · exact (hxe rfl).elim
                · exact ⟨hxB, ‹_›⟩
              · rintro ⟨hxB, hxnot⟩
                exact ⟨Or.inr hxB, fun h ↦ heB (h ▸ hxB), hxnot⟩
            have hexp : k - i = (st.solutionList.length - (i + 1)) + 1 := by omega
            rw [hdrop, hsdiff, hexp, pow_succ', mul_assoc]
            calc
              (1 + β / (k : ℝ)) * ((1 + β / (k : ℝ)) ^ (st.solutionList.length - (i + 1)) *
                  f (st.benchmark \ (st.solutionList.drop (i + 1)).toFinset))
                  ≤ (1 + β / (k : ℝ)) * f st.benchmark :=
                    mul_le_mul_of_nonneg_left (hinv.tail_growth (i + 1) (by omega)) h1βk_pos
              _ ≤ f (insert e st.benchmark) := hgain_expand
  · -- Element `e` fails the marginal-gain threshold.
    simp only [htest, ↓reduceIte]
    push Not at htest
    refine ⟨hinv.benchmark_sub.trans (Finset.subset_insert e _), hinv.sol_sub_benchmark,
      hinv.len_le, hinv.eq_of_lt, ?_, hinv.tail_growth⟩
    intro x hx hxB
    rcases Finset.mem_insert.mp hx with rfl | hxseen
    · exact htest.le
    · exact hinv.rejected_bound x hxseen hxB

private theorem encompassingInv_state {f : Finset α → ℝ} {k : ℕ} {β : ℝ}
    (hk : 0 < k) (hβ : 0 < β) (hf0 : f ∅ = 0) (hmono : Monotone f) (hsub : IsSubmodular f)
    (s : List α) :
    EncompassingInv f k β s.toFinset ((encompassingAlg f k β).state s) := by
  induction s using List.reverseRecOn with
  | nil =>
    simpa only [List.toFinset_nil, Cslib.Streaming.Algorithm.state,
      Cslib.Streaming.Algorithm.stateFrom_nil] using encompassingInv_init f k β hf0
  | append_singleton s e ih =>
    rw [toFinset_append_singleton, Cslib.Streaming.Algorithm.state_append,
      Cslib.Streaming.Algorithm.stateFrom_cons, Cslib.Streaming.Algorithm.stateFrom_nil]
    exact encompassingInv_step hk hβ hf0 hmono hsub ih e

/-- `Encompassing-Set` maintains a feasible solution at every prefix of every stream. -/
theorem encompassing_feasible {f : Finset α → ℝ} {k : ℕ} {β : ℝ}
    (hk : 0 < k) (hβ : 0 < β) (hf0 : f ∅ = 0) (hmono : Monotone f) (hsub : IsSubmodular f)
    (stream : List α) :
    IsOnlineFeasible k (encompassingAlg f k β).run stream := by
  refine isOnlineFeasible_of_forall fun t _ ↦ ?_
  have hinv := encompassingInv_state hk hβ hf0 hmono hsub (stream.take t)
  refine ⟨hinv.sol_sub_benchmark.trans hinv.benchmark_sub, ?_⟩
  exact (List.toFinset_card_le _).trans hinv.len_le

/-- **Lemma 4.1 (`lem:OPTvsV`)**: After processing any stream prefix `s`, the benchmark set `B_t`
satisfies `f(OPT_t) ≤ (1 + β) * f(B_t)`. -/
theorem encompassing_opt_le_benchmark {f : Finset α → ℝ} {k : ℕ} {β : ℝ}
    (hk : 0 < k) (hβ : 0 < β) (hf0 : f ∅ = 0) (hmono : Monotone f) (hsub : IsSubmodular f)
    (s : List α) :
    optValue f k s.toFinset ≤
      (1 + β) * f ((encompassingAlg f k β).state s).benchmark := by
  have hinv := encompassingInv_state hk hβ hf0 hmono hsub s
  set B := ((encompassingAlg f k β).state s).benchmark
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfB_nonneg : 0 ≤ f B := nonneg_of_empty_nonneg_of_monotone hf0.ge hmono B
  have hβk_nonneg : 0 ≤ (β / (k : ℝ)) * f B := mul_nonneg (div_nonneg hβ.le hk_pos.le) hfB_nonneg
  rw [optValue_le_iff]
  intro O hO_sub hO_card
  have hsum := hsub.sub_le_sum_marginalGain_of_monotone hmono B O
  have hterm : ∑ x ∈ O \ B, marginalGain f B x ≤ ∑ _x ∈ O \ B, (β / (k : ℝ)) * f B := by
    refine Finset.sum_le_sum fun x hx ↦ ?_
    obtain ⟨hxO, hxB⟩ := Finset.mem_sdiff.mp hx
    exact hinv.rejected_bound x (hO_sub hxO) hxB
  have hcard_le : ((O \ B).card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hO_card
  have hbound : ∑ _x ∈ O \ B, (β / (k : ℝ)) * f B ≤ β * f B := by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc
      ((O \ B).card : ℝ) * ((β / (k : ℝ)) * f B)
          ≤ (k : ℝ) * ((β / (k : ℝ)) * f B) := mul_le_mul_of_nonneg_right hcard_le hβk_nonneg
      _ = β * f B := by field_simp
  linarith

/-- **Lemma 4.2 (`lem:SvsV`)**: After processing any stream prefix `s`,
`(1 + β / k)^k * f(B_t \ S_t) ≤ f(B_t)`. -/
theorem encompassing_benchmark_ge_sdiff {f : Finset α → ℝ} {k : ℕ} {β : ℝ}
    (hk : 0 < k) (hβ : 0 < β) (hf0 : f ∅ = 0) (hmono : Monotone f) (hsub : IsSubmodular f)
    (s : List α) :
    (1 + β / (k : ℝ)) ^ k *
        f (((encompassingAlg f k β).state s).benchmark \ (encompassingAlg f k β).run s) ≤
      f ((encompassingAlg f k β).state s).benchmark := by
  have hinv := encompassingInv_state hk hβ hf0 hmono hsub s
  set st := (encompassingAlg f k β).state s
  by_cases hlt : st.solutionList.length < k
  · have hEq : st.benchmark = st.solutionList.toFinset := hinv.eq_of_lt hlt
    have hsdiff : st.benchmark \ (encompassingAlg f k β).run s = ∅ := by
      change st.benchmark \ st.solutionList.toFinset = ∅
      rw [hEq, Finset.sdiff_self]
    rw [hsdiff, hf0, mul_zero]
    exact nonneg_of_empty_nonneg_of_monotone hf0.ge hmono st.benchmark
  · have hlen_eq : st.solutionList.length = k := by have := hinv.len_le; omega
    have h0 := hinv.tail_growth 0 (Nat.zero_le _)
    rw [hlen_eq, Nat.sub_zero, List.drop_zero] at h0
    exact h0

/-- Exact parametric approximation bound (`eq:multiplier`): for any `β > 0` and `k > 0`,
`f(OPT_t) ≤ ((1 + β / k)^k * (1 + β) / ((1 + β / k)^k - 1)) * f(S_t)`. -/
theorem encompassing_approx_exact {f : Finset α → ℝ} {k : ℕ} {β : ℝ}
    (hk : 0 < k) (hβ : 0 < β) (hf0 : f ∅ = 0) (hmono : Monotone f) (hsub : IsSubmodular f)
    (s : List α) :
    optValue f k s.toFinset ≤
      ((1 + β / (k : ℝ)) ^ k * (1 + β) / ((1 + β / (k : ℝ)) ^ k - 1)) *
        f ((encompassingAlg f k β).run s) := by
  set st := (encompassingAlg f k β).state s
  set B := st.benchmark
  set S := (encompassingAlg f k β).run s
  set R : ℝ := (1 + β / (k : ℝ)) ^ k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1_lt : 1 < 1 + β / (k : ℝ) := lt_add_of_pos_right 1 (div_pos hβ hk_pos)
  have hR_gt1 : 1 < R := one_lt_pow₀ h1_lt (Nat.ne_of_gt hk)
  have hR_pos : 0 < R := by linarith
  have hRm1_pos : 0 < R - 1 := by linarith
  have h1β_pos : 0 < 1 + β := by linarith
  have hS_sub_B : S ⊆ B := (encompassingInv_state hk hβ hf0 hmono hsub s).sol_sub_benchmark
  have hB_union : S ∪ (B \ S) = B := Finset.union_sdiff_of_subset hS_sub_B
  have hsubadd : f B ≤ f S + f (B \ S) := by
    have h := subadditive_of_isSubmodular hf0 hmono hsub S (B \ S)
    rwa [hB_union] at h
  have hlem2 : R * f (B \ S) ≤ f B := encompassing_benchmark_ge_sdiff hk hβ hf0 hmono hsub s
  have hlem1 : optValue f k s.toFinset ≤ (1 + β) * f B :=
    encompassing_opt_le_benchmark hk hβ hf0 hmono hsub s
  have hRS : (R - 1) * f B ≤ R * f S := by
    have hmul : R * f B ≤ R * f S + R * f (B \ S) := by
      calc
        R * f B ≤ R * (f S + f (B \ S)) := mul_le_mul_of_nonneg_left hsubadd hR_pos.le
        _ = R * f S + R * f (B \ S) := mul_add R (f S) (f (B \ S))
    linarith
  have hfB_le : f B ≤ (R / (R - 1)) * f S := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hRm1_pos]
    linarith
  calc
    optValue f k s.toFinset ≤ (1 + β) * f B := hlem1
    _ ≤ (1 + β) * ((R / (R - 1)) * f S) := mul_le_mul_of_nonneg_left hfB_le h1β_pos.le
    _ = (R * (1 + β) / (R - 1)) * f S := by ring

end AlgorithmAnalysis

/-! ## Exponential inequalities and numerical bound for `β = 1.14` (`thm:1consistent`) -/

section NumericalBounds

/-- Lower bound `(1 - β^2 / k) * exp β ≤ (1 + β / k)^k` for all `k > 0` and `β ≥ 0`. -/
theorem one_sub_sq_div_mul_exp_le_one_add_div_pow {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (hk : 0 < k) :
    (1 - β ^ 2 / (k : ℝ)) * Real.exp β ≤ (1 + β / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1_nonneg : 0 ≤ 1 + β / (k : ℝ) := by positivity
  by_cases hbig : 1 ≤ β ^ 2 / (k : ℝ)
  · have hlhs : (1 - β ^ 2 / (k : ℝ)) * Real.exp β ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos β).le
    exact hlhs.trans (pow_nonneg h1_nonneg k)
  · push Not at hbig
    set x : ℝ := β / (k : ℝ)
    have hx_nonneg : 0 ≤ x := div_nonneg hβ hk_pos.le
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hx2_lt1 : x ^ 2 < 1 := by
      have hkx2 : (k : ℝ) * x ^ 2 = β ^ 2 / (k : ℝ) := by
        simp only [x]
        field_simp
      nlinarith
    have hx_lt1 : x < 1 := by nlinarith
    have h1mx_nonneg : 0 ≤ 1 - x := by linarith
    have h1mx_exp : 1 - x ≤ Real.exp (-x) := by
      simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)
    have hpow_le : (1 - x) ^ k ≤ Real.exp (-β) := by
      calc
        (1 - x) ^ k ≤ (Real.exp (-x)) ^ k := pow_le_pow_left₀ h1mx_nonneg h1mx_exp k
        _ = Real.exp ((k : ℝ) * (-x)) := (Real.exp_nat_mul (-x) k).symm
        _ = Real.exp (-β) := by
          congr 1
          simp only [x]
          field_simp
    have hprod : (1 - x ^ 2) ^ k ≤ (1 + x) ^ k * Real.exp (-β) := by
      have hfac : (1 - x ^ 2) ^ k = (1 + x) ^ k * (1 - x) ^ k := by
        rw [← mul_pow]
        congr 1
        ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_left hpow_le (pow_nonneg h1_nonneg k)
    have hbern : 1 + (k : ℝ) * (-x ^ 2) ≤ (1 + (-x ^ 2)) ^ k :=
      one_add_mul_le_pow (by linarith) k
    have h1mβ2 : 1 - β ^ 2 / (k : ℝ) ≤ (1 - x ^ 2) ^ k := by
      have heq1 : 1 + (k : ℝ) * (-x ^ 2) = 1 - β ^ 2 / (k : ℝ) := by
        simp only [x]
        field_simp
        ring
      have heq2 : 1 + (-x ^ 2) = 1 - x ^ 2 := by ring
      rwa [heq1, heq2] at hbern
    have hcomb : 1 - β ^ 2 / (k : ℝ) ≤ (1 + x) ^ k * Real.exp (-β) := h1mβ2.trans hprod
    calc
      (1 - β ^ 2 / (k : ℝ)) * Real.exp β
          ≤ ((1 + x) ^ k * Real.exp (-β)) * Real.exp β :=
            mul_le_mul_of_nonneg_right hcomb (Real.exp_pos β).le
      _ = (1 + x) ^ k * (Real.exp (-β) * Real.exp β) := mul_assoc _ _ _
      _ = (1 + x) ^ k := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Numerical lower bound `3.1265 ≤ exp (1.14)` via the degree-7 Taylor partial sum. -/
theorem exp_encompassingBeta_ge : (31265 / 10000 : ℝ) ≤ Real.exp encompassingBeta := by
  have hsum := Real.sum_le_exp_of_nonneg (x := encompassingBeta)
    (by norm_num [encompassingBeta]) 8
  have hval : (31265 / 10000 : ℝ) ≤
      ∑ m ∈ Finset.range 8, encompassingBeta ^ m / (m.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, encompassingBeta]
    norm_num [Nat.factorial]
  exact hval.trans hsum

/-- Intermediate multiplier lower bound from the proof of Theorem `thm:1consistent`:
`((1 + β/k)^k - 1) / ((1 + β/k)^k * (1 + β)) ≥
  (exp β - 1) / (exp β * (1 + β)) - β^2 / (k * (1 + β))`. -/
theorem encompassing_multiplier_ge_exp_sub {β : ℝ} (hβ : 0 < β) {k : ℕ} (hk : 0 < k) :
    (Real.exp β - 1) / (Real.exp β * (1 + β)) - β ^ 2 / ((k : ℝ) * (1 + β)) ≤
      ((1 + β / (k : ℝ)) ^ k - 1) / ((1 + β / (k : ℝ)) ^ k * (1 + β)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1β_pos : 0 < 1 + β := by linarith
  have hexp_pos : 0 < Real.exp β := Real.exp_pos β
  set R : ℝ := (1 + β / (k : ℝ)) ^ k
  have h1_lt : 1 < 1 + β / (k : ℝ) := lt_add_of_pos_right 1 (div_pos hβ hk_pos)
  have hR_ge1 : 1 ≤ R := one_le_pow₀ h1_lt.le
  have hR_pos : 0 < R := by linarith
  have hmain := one_sub_sq_div_mul_exp_le_one_add_div_pow hβ.le hk
  have hinv : 1 / R - 1 / Real.exp β ≤ β ^ 2 / (k : ℝ) := by
    have hdiv : (1 - β ^ 2 / (k : ℝ)) / R ≤ 1 / Real.exp β := by
      rw [div_le_div_iff₀ hR_pos hexp_pos]
      linarith
    have hβR : β ^ 2 / ((k : ℝ) * R) ≤ β ^ 2 / (k : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hk_pos hR_pos) hk_pos]
      have hsq_nonneg : 0 ≤ β ^ 2 * (k : ℝ) := by positivity
      nlinarith
    have hsplit : (1 - β ^ 2 / (k : ℝ)) / R = 1 / R - β ^ 2 / ((k : ℝ) * R) := by
      field_simp
    linarith
  have hlhs : (Real.exp β - 1) / (Real.exp β * (1 + β)) - β ^ 2 / ((k : ℝ) * (1 + β)) =
      (1 - 1 / Real.exp β - β ^ 2 / (k : ℝ)) / (1 + β) := by
    field_simp
  have hrhs : (R - 1) / (R * (1 + β)) = (1 - 1 / R) / (1 + β) := by
    field_simp
  rw [hlhs, hrhs]
  exact div_le_div_of_nonneg_right (by linarith) h1β_pos.le

/-- Paper numerical lower bound from Theorem `thm:1consistent` (`β = 1.14`):
`0.3178 - 1 / k ≤ ((1 + β/k)^k - 1) / ((1 + β/k)^k * (1 + β))` for every `k > 0`. -/
theorem encompassing_multiplier_ge_numerical {k : ℕ} (hk : 0 < k) :
    (3178 / 10000 : ℝ) - 1 / (k : ℝ) ≤
      ((1 + encompassingBeta / (k : ℝ)) ^ k - 1) /
        ((1 + encompassingBeta / (k : ℝ)) ^ k * (1 + encompassingBeta)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hstep := encompassing_multiplier_ge_exp_sub (β := encompassingBeta)
    (by norm_num [encompassingBeta]) hk
  have hexp := exp_encompassingBeta_ge
  have hexp_pos : 0 < Real.exp encompassingBeta := Real.exp_pos encompassingBeta
  have hc0 : (317828 / 1000000 : ℝ) ≤
      (Real.exp encompassingBeta - 1) / (Real.exp encompassingBeta * (1 + encompassingBeta)) := by
    have h1β : (1 + encompassingBeta : ℝ) = 214 / 100 := by norm_num [encompassingBeta]
    rw [h1β, le_div_iff₀ (by positivity)]
    nlinarith
  have hβ2 : encompassingBeta ^ 2 / ((k : ℝ) * (1 + encompassingBeta)) ≤ 1 / (k : ℝ) := by
    have h1 : encompassingBeta ^ 2 / (1 + encompassingBeta) ≤ 1 := by
      norm_num [encompassingBeta]
    calc
      encompassingBeta ^ 2 / ((k : ℝ) * (1 + encompassingBeta))
          = (encompassingBeta ^ 2 / (1 + encompassingBeta)) / (k : ℝ) := by
            rw [mul_comm (k : ℝ), ← div_div]
      _ ≤ 1 / (k : ℝ) := div_le_div_of_nonneg_right h1 hk_pos.le
  linarith

/-- Explicit uniform upper bound on the exact `Encompassing-Set` approximation factor for all
`k > 0`: `((1 + β/k)^k * (1 + β)) / ((1 + β/k)^k - 1) ≤ 3.147 + 10 / k`. -/
theorem encompassing_factor_le {k : ℕ} (hk : 0 < k) :
    ((1 + encompassingBeta / (k : ℝ)) ^ k * (1 + encompassingBeta)) /
        ((1 + encompassingBeta / (k : ℝ)) ^ k - 1) ≤
      (3147 / 1000 : ℝ) + 10 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  by_cases hk5 : k < 5
  · interval_cases k <;> norm_num [encompassingBeta]
  · have hk_ge5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 5 ≤ k by omega)
    set R : ℝ := (1 + encompassingBeta / (k : ℝ)) ^ k
    have h1_lt : 1 < 1 + encompassingBeta / (k : ℝ) := by
      have hβ : (0 : ℝ) < encompassingBeta := by norm_num [encompassingBeta]
      exact lt_add_of_pos_right 1 (div_pos hβ hk_pos)
    have hRm1_pos : 0 < R - 1 := sub_pos.mpr (one_lt_pow₀ h1_lt (Nat.ne_of_gt hk))
    have h1β_pos : (0 : ℝ) < 1 + encompassingBeta := by norm_num [encompassingBeta]
    have hmult := encompassing_multiplier_ge_exp_sub (β := encompassingBeta)
      (by norm_num [encompassingBeta]) hk
    have hexp := exp_encompassingBeta_ge
    have hexp_pos : 0 < Real.exp encompassingBeta := Real.exp_pos encompassingBeta
    have hc0 : (317828 / 1000000 : ℝ) ≤
        (Real.exp encompassingBeta - 1) / (Real.exp encompassingBeta * (1 + encompassingBeta)) := by
      have h1β : (1 + encompassingBeta : ℝ) = 214 / 100 := by norm_num [encompassingBeta]
      rw [h1β, le_div_iff₀ (by positivity)]
      nlinarith
    have hβ2 : encompassingBeta ^ 2 / ((k : ℝ) * (1 + encompassingBeta)) ≤
        (6073 / 10000 : ℝ) / (k : ℝ) := by
      have h1 : encompassingBeta ^ 2 / (1 + encompassingBeta) ≤ 6073 / 10000 := by
        norm_num [encompassingBeta]
      calc
        encompassingBeta ^ 2 / ((k : ℝ) * (1 + encompassingBeta))
            = (encompassingBeta ^ 2 / (1 + encompassingBeta)) / (k : ℝ) := by
              rw [mul_comm (k : ℝ), ← div_div]
        _ ≤ (6073 / 10000 : ℝ) / (k : ℝ) := div_le_div_of_nonneg_right h1 hk_pos.le
    have hlb : (317828 / 1000000 : ℝ) - (6073 / 10000 : ℝ) / (k : ℝ) ≤
        (R - 1) / (R * (1 + encompassingBeta)) := by
      linarith
    have hlb_pos : 0 < (317828 / 1000000 : ℝ) - (6073 / 10000 : ℝ) / (k : ℝ) := by
      rw [sub_pos, div_lt_iff₀ hk_pos]
      nlinarith
    have hprod_ge1 : (1 : ℝ) ≤
        ((3147 / 1000 : ℝ) + 10 / (k : ℝ)) *
          ((317828 / 1000000 : ℝ) - (6073 / 10000 : ℝ) / (k : ℝ)) := by
      have hclear : (k : ℝ) ^ 2 ≤
          ((3147 / 1000 : ℝ) * (k : ℝ) + 10) *
            ((317828 / 1000000 : ℝ) * (k : ℝ) - 6073 / 10000) := by
        nlinarith
      have hfac : ((3147 / 1000 : ℝ) + 10 / (k : ℝ)) *
            ((317828 / 1000000 : ℝ) - (6073 / 10000 : ℝ) / (k : ℝ)) =
          (((3147 / 1000 : ℝ) * (k : ℝ) + 10) *
            ((317828 / 1000000 : ℝ) * (k : ℝ) - 6073 / 10000)) / (k : ℝ) ^ 2 := by
        field_simp
      rw [hfac, one_le_div (pow_pos hk_pos 2)]
      exact hclear
    have hinv_le : (R * (1 + encompassingBeta)) / (R - 1) ≤
        1 / ((317828 / 1000000 : ℝ) - (6073 / 10000 : ℝ) / (k : ℝ)) := by
      rw [div_le_div_iff₀ hRm1_pos hlb_pos, one_mul]
      have hR_pos : 0 < R := by linarith
      have h := (le_div_iff₀ (mul_pos hR_pos h1β_pos)).mp hlb
      linarith
    have hle_target : 1 / ((317828 / 1000000 : ℝ) - (6073 / 10000 : ℝ) / (k : ℝ)) ≤
        (3147 / 1000 : ℝ) + 10 / (k : ℝ) := by
      rw [div_le_iff₀ hlb_pos]
      linarith
    exact hinv_le.trans hle_target

end NumericalBounds

/-! ## Main theorem (`thm:1consistent`) -/

/-- **Theorem 4.3 (`thm:1consistent`), explicit constant form**: For every cardinality budget
`k > 0` and every normalized monotone submodular function `f`, `Encompassing-Set` (with
`β = 1.14`) is feasible, `1`-consistent, and maintains a `(3.147 + 10 / k)`-approximation on
every stream. -/
theorem encompassing_one_consistent_and_approx_explicit {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k) (hf0 : f ∅ = 0) (hmono : Monotone f)
    (hsub : IsSubmodular f) (stream : List α) :
    IsOnlineFeasible k (encompassingAlg f k encompassingBeta).run stream ∧
    IsConsistentOn 1 (encompassingAlg f k encompassingBeta).run stream ∧
    IsApproxOn f k ((3147 / 1000 : ℝ) + 10 / (k : ℝ))
      (encompassingAlg f k encompassingBeta).run stream := by
  have hβ : (0 : ℝ) < encompassingBeta := by norm_num [encompassingBeta]
  refine ⟨encompassing_feasible hk hβ hf0 hmono hsub stream,
    encompassing_consistent f k encompassingBeta stream, ?_⟩
  refine isApproxOn_of_forall fun t _ _ ↦ ?_
  have hexact := encompassing_approx_exact hk hβ hf0 hmono hsub (stream.take t)
  have hfac := encompassing_factor_le hk
  have hfS_nonneg : 0 ≤ f ((encompassingAlg f k encompassingBeta).run (stream.take t)) :=
    nonneg_of_empty_nonneg_of_monotone hf0.ge hmono _
  exact hexact.trans (mul_le_mul_of_nonneg_right hfac hfS_nonneg)

/-- **Theorem 4.3 (`thm:1consistent`)**: There exists a universal constant `C > 0` such that for
every cardinality budget `k > 0`, normalized monotone submodular function `f`, and stream,
`Encompassing-Set` is `1`-consistent and maintains a `(3.147 + C / k)`-approximation. -/
theorem encompassing_one_consistent_and_approx :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type*} [DecidableEq α] {f : Finset α → ℝ} {k : ℕ},
        0 < k → f ∅ = 0 → Monotone f → IsSubmodular f → ∀ stream : List α,
          IsOnlineFeasible k (encompassingAlg f k encompassingBeta).run stream ∧
          IsConsistentOn 1 (encompassingAlg f k encompassingBeta).run stream ∧
          IsApproxOn f k ((3147 / 1000 : ℝ) + C / (k : ℝ))
            (encompassingAlg f k encompassingBeta).run stream :=
  ⟨10, by norm_num, fun hk hf0 hmono hsub stream ↦
    encompassing_one_consistent_and_approx_explicit hk hf0 hmono hsub stream⟩

/-- Non-vacuity witness for Theorem `thm:1consistent` on a concrete nontrivial weighted coverage
instance with budget `k = 2`. -/
theorem encompassing_nonvacuity_witness :
    ∃ (f : Finset (Finset (Fin 4)) → ℝ) (stream : List (Finset (Fin 4))),
      f ∅ = 0 ∧ Monotone f ∧ IsSubmodular f ∧
      IsOnlineFeasible 2 (encompassingAlg f 2 encompassingBeta).run stream ∧
      IsConsistentOn 1 (encompassingAlg f 2 encompassingBeta).run stream ∧
      IsApproxOn f 2 ((3147 / 1000 : ℝ) + 10 / (2 : ℝ))
        (encompassingAlg f 2 encompassingBeta).run stream := by
  let f : Finset (Finset (Fin 4)) → ℝ := weightedCoverage id (fun _ : Fin 4 ↦ (1 : ℝ))
  let stream : List (Finset (Fin 4)) := [{0, 1}, {1, 2}, {2, 3}, {0, 3}]
  have hf0 : f ∅ = 0 := weightedCoverage_empty id (fun _ ↦ (1 : ℝ))
  have hmono : Monotone f := monotone_weightedCoverage id (fun _ ↦ zero_le_one)
  have hsub : IsSubmodular f := isSubmodular_weightedCoverage id (fun _ ↦ zero_le_one)
  have hmain := encompassing_one_consistent_and_approx_explicit (k := 2) (by omega)
    hf0 hmono hsub stream
  exact ⟨f, stream, hf0, hmono, hsub, hmain.1, hmain.2.1, hmain.2.2⟩

end Papers.arxiv_2405_19977
