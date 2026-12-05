module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Du Trinh, Nengkun Yu, "Adaptivity is
   not helpful for Pauli channel learning", arXiv:2403.09033, https://arxiv.org/abs/2403.09033,
   DOI: https://doi.org/10.22331/q-2025-09-24-1864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID.Occurrence
public import Papers.arxiv_2403_09033.Bisimulation
public import Papers.arxiv_2403_09033.Defs

import CslibFrontier.Probability.ChiSquare
import CslibFrontier.Probability.IID.CollisionCount
import CslibFrontier.Probability.Minimax.Assouad
import CslibFrontier.Probability.Minimax.LeCam
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Learning Complexity of Pauli Channels (Section 3.1)

This module formalizes Section 3.1 of Trinh and Yu (`arXiv:2403.09033`):

- Algorithm 1 (`empiricalDist`, `empiricalLearner`, `pauliLearningAlgorithm`, `main.tex:438-449`),
  the empirical frequency estimator on `N` i.i.d. samples from `P`;
- Lemma 3 (`lemma_exact_upper_bound_learning`, `main.tex:453-464`), exact upper bounds on sample
  complexity for `ℓ_p` learning across all `p ∈ [1, ∞]`;
- Lemma 4 (`lemma_lower_bound_learning`, `main.tex:465-479`), matching minimax lower bounds via
  Le Cam's two-point method and Assouad's hypercube lemma;
- Corollary 1 (`corollary_tight_bound_learning_regime1`–`regime4`, `main.tex:212-223`), tight
  query complexity bounds for learning `n`-qubit Pauli channels in `ℓ_p` distance across all four
  regimes;
- Boundary counterexample (`exists_zeroSample_pauliLearner_of_ge_sqrt_one_sub`), showing that for
  `2 ≤ p ≤ ∞` and `ε > √(1 - 4⁻ⁿ)`, the `0`-query uniform estimator succeeds with zero error.
-/

open scoped BigOperators ENNReal
open Cslib.Probability.PMF

namespace Papers.arxiv_2403_09033

public section

/-! ### Outer-measure helpers for randomized kernels -/

private lemma tsum_finset_sum_ennreal {ι β : Type*} (s : Finset ι) (f : ι → β → ℝ≥0∞) :
    ∑' b : β, ∑ i ∈ s, f i b = ∑ i ∈ s, ∑' b : β, f i b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [tsum_add, ih]

/-- Exact outer-measure evaluation of a `PMF.bind` over a finite index type `α`. -/
theorem bind_toOuterMeasure_eq_sum {α β : Type*} [Fintype α]
    (μ : PMF α) (K : α → PMF β) (S : Set β) :
    (μ.bind K).toOuterMeasure S = ∑ x : α, μ x * (K x).toOuterMeasure S := by
  rw [PMF.toOuterMeasure_apply]
  have hterm : ∀ b : β, S.indicator (μ.bind K) b = ∑ x : α, μ x * S.indicator (K x) b := fun b => by
    by_cases hb : b ∈ S
    · simp only [Set.indicator_of_mem hb, PMF.bind_apply, tsum_fintype]
    · simp [Set.indicator_of_notMem hb]
  simp_rw [hterm]
  rw [tsum_finset_sum_ennreal]
  exact Finset.sum_congr rfl fun x _ => by rw [ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]

private lemma toOuterMeasure_le_one {β : Type*} (q : PMF β) (S : Set β) :
    q.toOuterMeasure S ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  calc ∑' b, S.indicator q b ≤ ∑' b, q b := tsum_le_tsum fun b => Set.indicator_le_self S _ b
    _ = 1 := q.tsum_coe

/-- Real-valued outer-measure evaluation of a `PMF.bind` over a finite index type `α`. -/
theorem bind_toOuterMeasure_toReal {α β : Type*} [Fintype α]
    (μ : PMF α) (K : α → PMF β) (S : Set β) :
    ((μ.bind K).toOuterMeasure S).toReal =
      ∑ x : α, (μ x).toReal * ((K x).toOuterMeasure S).toReal := by
  rw [bind_toOuterMeasure_eq_sum, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun x _ => ENNReal.toReal_mul
  · exact fun x _ => ENNReal.mul_ne_top (μ.apply_ne_top x)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one (K x) S))

private lemma toOuterMeasure_compl_add {β : Type*} (q : PMF β) (S : Set β) :
    (q.toOuterMeasure S).toReal + (q.toOuterMeasure Sᶜ).toReal = 1 := by
  have hsum : q.toOuterMeasure S + q.toOuterMeasure Sᶜ = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
    have hpt : ∀ b : β, S.indicator q b + Sᶜ.indicator q b = q b := fun b => by
      by_cases hb : b ∈ S
      · simp [Set.indicator_of_mem hb, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hb)]
      · simp [Set.indicator_of_notMem hb, Set.indicator_of_mem (Set.mem_compl hb)]
    simp_rw [hpt]; exact q.tsum_coe
  have h1 := ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one q S)
  have h2 := ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one q Sᶜ)
  rw [← ENNReal.toReal_add h1 h2, hsum, ENNReal.toReal_one]

private lemma toOuterMeasure_union_ge_one {β : Type*} (q : PMF β) {S₁ S₂ : Set β}
    (huniv : S₁ ∪ S₂ = Set.univ) :
    1 ≤ (q.toOuterMeasure S₁).toReal + (q.toOuterMeasure S₂).toReal := by
  have hle : (1 : ℝ≥0∞) ≤ q.toOuterMeasure S₁ + q.toOuterMeasure S₂ := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add, ← q.tsum_coe]
    refine tsum_le_tsum fun b => ?_
    rcases (huniv.symm ▸ Set.mem_univ b : b ∈ S₁ ∪ S₂) with h1 | h2
    · rw [Set.indicator_of_mem h1]; exact le_self_add
    · rw [Set.indicator_of_mem h2]; exact le_add_self
  have h1 := ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one q S₁)
  have h2 := ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one q S₂)
  rw [← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) hle

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have hpos : 0 < 1 - x := by linarith
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [Real.exp_neg] at h1
  exact (le_inv_comm₀ hpos (Real.exp_pos x)).mp h1

/-! ### Algorithm 1: Empirical distribution learner (`main.tex:438-449`) -/

/-- The empirical frequency distribution `P̂_i = X_i / N` computed from `N > 0` samples
(Algorithm 1, `main.tex:438-449`). -/
noncomputable def empiricalDist {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (hN : 0 < N) (x : Fin N → α) : PMF α :=
  PMF.ofFintype (fun a => ENNReal.ofReal ((occurrenceCount x a : ℝ) / (N : ℝ))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => by positivity]
    have hsum : ∑ a : α, (occurrenceCount x a : ℝ) / (N : ℝ) = 1 := by
      rw [← Finset.sum_div]
      have hcnt : (∑ a : α, (occurrenceCount x a : ℝ)) = (N : ℝ) := by
        exact_mod_cast sum_occurrenceCount x
      rw [hcnt, div_self (Nat.cast_ne_zero.mpr hN.ne')]
    rw [hsum, ENNReal.ofReal_one])

theorem empiricalDist_apply_toReal {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (hN : 0 < N) (x : Fin N → α) (a : α) :
    (empiricalDist N hN x a).toReal = (occurrenceCount x a : ℝ) / (N : ℝ) := by
  unfold empiricalDist
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by positivity)]

/-- Deterministic classical empirical learner outputting `PMF.pure (empiricalDist N hN x)`
(Algorithm 1, `main.tex:438-449`). -/
noncomputable def empiricalLearner {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (hN : 0 < N) : (Fin N → α) → PMF (PMF α) :=
  fun x => PMF.pure (empiricalDist N hN x)

/-- Non-adaptive `N`-query quantum algorithm realizing Algorithm 1 via Bell-state sampling
(`main.tex:438-449`), paired with decoder `empiricalDist N hN`. -/
noncomputable def pauliLearningAlgorithm (n N : ℕ) :
    AdaptiveQuantumAlgorithm n N (Fin N → Fin n → Fin 4) :=
  nonAdaptiveBellAlgorithm n N PMF.pure

/-- Exact expected squared `ℓ_2` error of the empirical distribution:
`𝔼[‖P̂ - P‖₂²] = (1 - ∑_a P(a)²) / N ≤ 1 / N`. -/
theorem expected_lpDist_two_sq_empirical {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (hN : 0 < N) (P : PMF α) :
    ∑ x : Fin N → α, (iid P N x).toReal * lpDist 2 (empiricalDist N hN x) P ^ 2 =
      (1 - ∑ a : α, (P a).toReal ^ 2) / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [lpDist_two_sq, empiricalDist_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoord : ∀ a : α,
      ∑ x : Fin N → α,
        (iid P N x).toReal * ((occurrenceCount x a : ℝ) / (N : ℝ) - (P a).toReal) ^ 2 =
      ((P a).toReal - (P a).toReal ^ 2) / (N : ℝ) := fun a => by
    have hexp : ∀ x : Fin N → α,
        (iid P N x).toReal * ((occurrenceCount x a : ℝ) / (N : ℝ) - (P a).toReal) ^ 2 =
        ((iid P N x).toReal * ((occurrenceCount x a : ℝ) * (occurrenceCount x a : ℝ))) /
            (N : ℝ) ^ 2 -
          (2 * (P a).toReal / (N : ℝ)) * ((iid P N x).toReal * (occurrenceCount x a : ℝ)) +
          (P a).toReal ^ 2 * (iid P N x).toReal := fun x => by
      field_simp; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.mul_sum]
    rw [sum_iid_mul_occurrenceCount_mul_occurrenceCount P a a N,
      sum_iid_mul_occurrenceCount P a N, sum_toReal]
    simp only [↓reduceIte]
    field_simp
    ring
  simp_rw [hcoord, ← Finset.sum_div, Finset.sum_sub_distrib, sum_toReal]

theorem expected_lpDist_two_sq_empirical_le {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (hN : 0 < N) (P : PMF α) :
    ∑ x : Fin N → α, (iid P N x).toReal * lpDist 2 (empiricalDist N hN x) P ^ 2 ≤
      1 / (N : ℝ) := by
  rw [expected_lpDist_two_sq_empirical N hN P]
  have hsq : 0 ≤ ∑ a : α, (P a).toReal ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)

private lemma empiricalLearner_fail_le_of_expectation {α : Type*} [Fintype α] [DecidableEq α]
    {N : ℕ} (hN : 0 < N) (P : PMF α) (p : ℝ≥0∞) {ε c M : ℝ} (hc : 0 < c)
    (f : (Fin N → α) → ℝ) (hf_nn : ∀ x, 0 ≤ f x)
    (hmarkov : ∀ x, ε < lpDist p (empiricalDist N hN x) P → c ≤ f x)
    (hexp : ∑ x : Fin N → α, (iid P N x).toReal * f x ≤ M) :
    (((iid P N).bind (empiricalLearner N hN)).toOuterMeasure
      {Phat | ε < lpDist p Phat P}).toReal ≤ M / c := by
  rw [bind_toOuterMeasure_toReal]
  have hpt : ∀ x : Fin N → α,
      ((empiricalLearner N hN x).toOuterMeasure {Phat | ε < lpDist p Phat P}).toReal ≤
        f x / c := fun x => by
    unfold empiricalLearner
    rw [PMF.toOuterMeasure_pure_apply]
    by_cases hx : ε < lpDist p (empiricalDist N hN x) P
    · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, ENNReal.toReal_one]
      exact (one_le_div hc).mpr (hmarkov x hx)
    · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, ENNReal.toReal_zero]
      exact div_nonneg (hf_nn x) hc.le
  calc ∑ x : Fin N → α, (iid P N x).toReal *
          ((empiricalLearner N hN x).toOuterMeasure {Phat | ε < lpDist p Phat P}).toReal
      ≤ ∑ x : Fin N → α, (iid P N x).toReal * (f x / c) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) ENNReal.toReal_nonneg
    _ = (∑ x : Fin N → α, (iid P N x).toReal * f x) / c := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => by ring
    _ ≤ M / c := div_le_div_of_nonneg_right hexp hc.le

/-! ### Lemma 3: Exact upper bounds on learning sample complexity (`main.tex:453-464`) -/

private lemma isClassicalLearner_empirical_of_scale {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℝ≥0∞} {ε δ C D : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hD : 0 < D)
    {N : ℕ} (hN_bound : (1 / δ) * (C / D) ≤ N)
    (hfail : ∀ (hN : 0 < N) (P : PMF α),
      (((iid P N).bind (empiricalLearner N hN)).toOuterMeasure
        {Phat | ε < lpDist p Phat P}).toReal ≤ (C / (N : ℝ)) / D) :
    ∃ hN : 0 < N, IsClassicalLearner (empiricalLearner (α := α) N hN) p ε δ := by
  have hN_pos_real : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN_bound
  have hN : 0 < N := by exact_mod_cast hN_pos_real
  refine ⟨hN, (isClassicalLearner_iff _ _ _ _).mpr fun P => (hfail hN P).trans ?_⟩
  rw [div_div, div_le_iff₀ (mul_pos hN_pos_real hD)]
  have h1 : C / (δ * D) ≤ N := by convert hN_bound using 1; field_simp
  rw [div_le_iff₀ (mul_pos hδ hD)] at h1
  linarith

/-- Exact upper bound for empirical `ℓ_p` learning in Regime 1 (`1 ≤ p ≤ 2`):
`N ≥ (1 / δ) · |α|^{(2-p)/p} · ε⁻²` suffices (`main.tex:458`). -/
theorem isClassicalLearner_empirical_regime1 {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] {p ε δ : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hε : 0 < ε) (hδ : 0 < δ)
    {N : ℕ} (hN_bound : (1 / δ) * (Fintype.card α : ℝ) ^ ((2 - p) / p) * ε ^ (-2 : ℝ) ≤ N) :
    ∃ hN : 0 < N, IsClassicalLearner (empiricalLearner (α := α) N hN) (ENNReal.ofReal p) ε δ := by
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hN_bound' : (1 / δ) * ((Fintype.card α : ℝ) ^ ((2 - p) / p) / ε ^ 2) ≤ N := by
    have hεneg : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by rw [Real.rpow_neg hε.le, Real.rpow_two]
    rw [hεneg] at hN_bound; convert hN_bound using 1; ring
  refine isClassicalLearner_empirical_of_scale hδ (Real.rpow_pos_of_pos hcard_pos _)
    (sq_pos_of_pos hε) hN_bound' fun hN P => ?_
  refine empiricalLearner_fail_le_of_expectation hN P (ENNReal.ofReal p) (sq_pos_of_pos hε)
    (fun x => lpDist (ENNReal.ofReal p) (empiricalDist N hN x) P ^ 2)
    (fun _ => sq_nonneg _)
    (fun x hx => by
      have hnn := lpDist_nonneg (ENNReal.ofReal p) (empiricalDist N hN x) P
      exact sq_le_sq' (by linarith) hx.le) ?_
  have hpt : ∀ x : Fin N → α,
      lpDist (ENNReal.ofReal p) (empiricalDist N hN x) P ^ 2 ≤
        (Fintype.card α : ℝ) ^ ((2 - p) / p) *
          lpDist 2 (empiricalDist N hN x) P ^ 2 := fun x => by
    have h1 := lpDist_le_card_rpow_mul_lpDist_two hp1 hp2 (empiricalDist N hN x) P
    have hnn1 := lpDist_nonneg (ENNReal.ofReal p) (empiricalDist N hN x) P
    have hnn2 : 0 ≤ (Fintype.card α : ℝ) ^ ((2 - p) / (2 * p)) *
        lpDist 2 (empiricalDist N hN x) P :=
      mul_nonneg (Real.rpow_nonneg hcard_pos.le _) (lpDist_nonneg 2 _ _)
    have hsq := sq_le_sq' (by linarith : -(_ : ℝ) ≤ _) h1
    calc lpDist (ENNReal.ofReal p) (empiricalDist N hN x) P ^ 2
        ≤ ((Fintype.card α : ℝ) ^ ((2 - p) / (2 * p))) ^ 2 *
            lpDist 2 (empiricalDist N hN x) P ^ 2 := by simpa [mul_pow] using hsq
      _ = (Fintype.card α : ℝ) ^ ((2 - p) / p) * lpDist 2 (empiricalDist N hN x) P ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hcard_pos.le]
          congr 2; push_cast; field_simp
  calc ∑ x : Fin N → α,
          (iid P N x).toReal * lpDist (ENNReal.ofReal p) (empiricalDist N hN x) P ^ 2
      ≤ ∑ x : Fin N → α, (iid P N x).toReal *
          ((Fintype.card α : ℝ) ^ ((2 - p) / p) * lpDist 2 (empiricalDist N hN x) P ^ 2) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) ENNReal.toReal_nonneg
    _ = (Fintype.card α : ℝ) ^ ((2 - p) / p) *
          ∑ x : Fin N → α, (iid P N x).toReal * lpDist 2 (empiricalDist N hN x) P ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    _ ≤ (Fintype.card α : ℝ) ^ ((2 - p) / p) * (1 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (expected_lpDist_two_sq_empirical_le N hN P)
          (Real.rpow_nonneg hcard_pos.le _)
    _ = (Fintype.card α : ℝ) ^ ((2 - p) / p) / (N : ℝ) := by ring

/-- Exact upper bound for empirical `ℓ_p` learning in Regime 2 (`1 < p ≤ 2`):
`N ≥ (1 / δ) · (1 / 4) · (2 / ε)^{p/(p-1)}` suffices (`main.tex:459`). -/
theorem isClassicalLearner_empirical_regime2 {α : Type*} [Fintype α] [DecidableEq α]
    {p ε δ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hε : 0 < ε) (hδ : 0 < δ)
    {N : ℕ} (hN_bound : (1 / δ) * ((1 / 4 : ℝ) * (2 / ε) ^ (p / (p - 1))) ≤ N) :
    ∃ hN : 0 < N, IsClassicalLearner (empiricalLearner (α := α) N hN) (ENNReal.ofReal p) ε δ := by
  have hp_pos : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hexp_pos : 0 < p / (p - 1) := div_pos hp_pos hpm1
  have hN_bound' :
      (1 / δ) * (((1 / 4 : ℝ) * (2 : ℝ) ^ (p / (p - 1))) / ε ^ (p / (p - 1))) ≤ N := by
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) hε.le] at hN_bound
    convert hN_bound using 1; ring
  refine isClassicalLearner_empirical_of_scale hδ (by positivity)
    (Real.rpow_pos_of_pos hε _) hN_bound' fun hN P => ?_
  refine empiricalLearner_fail_le_of_expectation hN P (ENNReal.ofReal p)
    (Real.rpow_pos_of_pos hε _)
    (fun x => lpDist (ENNReal.ofReal p) (empiricalDist N hN x) P ^ (p / (p - 1)))
    (fun x => Real.rpow_nonneg (lpDist_nonneg _ _ _) _)
    (fun x hx => Real.rpow_le_rpow hε.le hx.le hexp_pos.le) ?_
  calc ∑ x : Fin N → α, (iid P N x).toReal *
          lpDist (ENNReal.ofReal p) (empiricalDist N hN x) P ^ (p / (p - 1))
      ≤ ∑ x : Fin N → α, (iid P N x).toReal *
          ((1 / 4 : ℝ) * (2 : ℝ) ^ (p / (p - 1)) * lpDist 2 (empiricalDist N hN x) P ^ 2) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (lpDist_rpow_le_two_rpow_mul_lpDist_two_sq hp1 hp2 (empiricalDist N hN x) P)
          ENNReal.toReal_nonneg
    _ = (1 / 4 : ℝ) * (2 : ℝ) ^ (p / (p - 1)) *
          ∑ x : Fin N → α, (iid P N x).toReal * lpDist 2 (empiricalDist N hN x) P ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    _ ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (p / (p - 1)) * (1 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (expected_lpDist_two_sq_empirical_le N hN P) (by positivity)
    _ = (1 / 4 : ℝ) * (2 : ℝ) ^ (p / (p - 1)) / (N : ℝ) := by ring

/-- Exact upper bound for empirical `ℓ_p` learning in Regime 3 (`2 ≤ p ≤ ∞`):
`N ≥ (1 / δ) · ε⁻²` suffices (`main.tex:460`). -/
theorem isClassicalLearner_empirical_regime3 {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℝ≥0∞} (hp : (2 : ℝ≥0∞) ≤ p) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {N : ℕ} (hN_bound : (1 / δ) * ε ^ (-2 : ℝ) ≤ N) :
    ∃ hN : 0 < N, IsClassicalLearner (empiricalLearner (α := α) N hN) p ε δ := by
  have hN_bound' : (1 / δ) * ((1 : ℝ) / ε ^ 2) ≤ N := by
    have hεneg : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by rw [Real.rpow_neg hε.le, Real.rpow_two]
    rw [hεneg] at hN_bound; convert hN_bound using 1; ring
  refine isClassicalLearner_empirical_of_scale hδ zero_lt_one (sq_pos_of_pos hε) hN_bound'
    fun hN P => ?_
  refine empiricalLearner_fail_le_of_expectation hN P p (sq_pos_of_pos hε)
    (fun x => lpDist 2 (empiricalDist N hN x) P ^ 2)
    (fun _ => sq_nonneg _)
    (fun x hx => by
      have hanti := lpDist_anti (by norm_num : (1 : ℝ≥0∞) ≤ 2) hp (empiricalDist N hN x) P
      have hnn := lpDist_nonneg 2 (empiricalDist N hN x) P
      exact sq_le_sq' (by linarith) (hx.le.trans hanti))
    (expected_lpDist_two_sq_empirical_le N hN P)

/-- **Lemma 3** (Exact Upper Bounds on Learning Sample Complexity, `main.tex:453-464`):
Algorithm 1 learns any `n`-qubit Pauli error distribution `P` within `ℓ_p` error `ε ∈ (0, 1)`
and failure probability at most `δ ∈ (0, 1)` using `N` samples in all three regimes. -/
theorem lemma_exact_upper_bound_learning (n : ℕ) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) :
    (∀ {p : ℝ}, 1 ≤ p → p ≤ 2 → ε ≤ 2 * (4 : ℝ) ^ (-(n : ℝ) * (p - 1) / p) →
      ∀ {N : ℕ}, (1 / δ) * (4 : ℝ) ^ ((n : ℝ) * (2 - p) / p) * ε ^ (-2 : ℝ) ≤ N →
        ∃ hN : 0 < N, IsClassicalLearner
          (empiricalLearner (α := Fin n → Fin 4) N hN) (ENNReal.ofReal p) ε δ) ∧
    (∀ {p : ℝ}, 1 ≤ p → p ≤ 2 → 2 * (4 : ℝ) ^ (-(n : ℝ) * (p - 1) / p) ≤ ε →
      ∀ {N : ℕ}, (1 / δ) * ((1 / 4 : ℝ) * (2 / ε) ^ (p / (p - 1))) ≤ N →
        ∃ hN : 0 < N, IsClassicalLearner
          (empiricalLearner (α := Fin n → Fin 4) N hN) (ENNReal.ofReal p) ε δ) ∧
    (∀ {p : ℝ≥0∞}, (2 : ℝ≥0∞) ≤ p →
      ∀ {N : ℕ}, (1 / δ) * ε ^ (-2 : ℝ) ≤ N →
        ∃ hN : 0 < N, IsClassicalLearner
          (empiricalLearner (α := Fin n → Fin 4) N hN) p ε δ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp1 hp2 _ N hN_bound
    have hcard : (Fintype.card (Fin n → Fin 4) : ℝ) ^ ((2 - p) / p) =
        (4 : ℝ) ^ ((n : ℝ) * (2 - p) / p) := by
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1; ring
    rw [← hcard] at hN_bound
    exact isClassicalLearner_empirical_regime1 hp1 hp2 hε0 hδ0 hN_bound
  · intro p hp1 hp2 hreg N hN_bound
    have hp1' : 1 < p := by
      by_contra hle
      have hpeq : p = 1 := le_antisymm (not_lt.mp hle) hp1
      subst hpeq
      simp only [sub_self, mul_zero, zero_div, Real.rpow_zero, mul_one] at hreg
      linarith
    exact isClassicalLearner_empirical_regime2 hp1' hp2 hε0 hδ0 hN_bound
  · intro p hp N hN_bound
    exact isClassicalLearner_empirical_regime3 hp hε0 hδ0 hN_bound

/-! ### Lemma 4: Minimax lower bounds on learning sample complexity (`main.tex:465-479`) -/

/-- Two-point biased Bernoulli distribution embedded on two distinct elements `a₀ ≠ a₁` of `α`. -/
private noncomputable def twoPointDist {α : Type*} [Fintype α] [DecidableEq α]
    (a₀ a₁ : α) {δ : ℝ} (hδ : |δ| < 1 / 2) : PMF α :=
  PMF.ofFintype
    (fun a => ENNReal.ofReal ((if a = a₀ then 1 / 2 - δ else 0) +
      (if a = a₁ then 1 / 2 + δ else 0)))
    (by
      have hab := abs_lt.mp hδ
      have hnn : ∀ a : α, 0 ≤ (if a = a₀ then (1 / 2 : ℝ) - δ else 0) +
          (if a = a₁ then 1 / 2 + δ else 0) := fun a => by
        split_ifs <;> linarith
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hnn a, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num)

private lemma twoPointDist_apply_toReal {α : Type*} [Fintype α] [DecidableEq α]
    (a₀ a₁ : α) {δ : ℝ} (hδ : |δ| < 1 / 2) (a : α) :
    (twoPointDist a₀ a₁ hδ a).toReal =
      (if a = a₀ then 1 / 2 - δ else 0) + (if a = a₁ then 1 / 2 + δ else 0) := by
  have hab := abs_lt.mp hδ
  unfold twoPointDist
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  split_ifs <;> linarith

private lemma twoPointDist_support {α : Type*} [Fintype α] [DecidableEq α]
    {a₀ a₁ : α} (hne : a₀ ≠ a₁) {δ₁ δ₂ : ℝ} (hδ₁ : |δ₁| < 1 / 2) (hδ₂ : |δ₂| < 1 / 2) :
    (twoPointDist a₀ a₁ hδ₁).support ⊆ (twoPointDist a₀ a₁ hδ₂).support := by
  intro a ha
  rw [PMF.mem_support_iff] at ha ⊢
  intro hzero
  apply ha
  have h1 := twoPointDist_apply_toReal a₀ a₁ hδ₂ a
  rw [hzero, ENNReal.toReal_zero] at h1
  have hab := abs_lt.mp hδ₂
  have ha0 : a ≠ a₀ := fun h => by subst h; simp [hne] at h1; linarith
  have ha1 : a ≠ a₁ := fun h => by subst h; simp [hne.symm] at h1; linarith
  unfold twoPointDist
  simp [PMF.ofFintype_apply, ha0, ha1]

private lemma chiSquare_twoPointDist {α : Type*} [Fintype α] [DecidableEq α]
    {a₀ a₁ : α} (hne : a₀ ≠ a₁) {δ : ℝ} (hδ : |δ| < 1 / 2) :
    chiSquare (twoPointDist a₀ a₁ hδ) (twoPointDist a₀ a₁ (by simpa using hδ : |-δ| < 1 / 2)) =
      4 * δ ^ 2 / (1 / 4 - δ ^ 2) := by
  have hsupp := twoPointDist_support hne hδ (by simpa using hδ : |-δ| < 1 / 2)
  rw [chiSquare_eq_sum hsupp]
  have hsplit : ∀ a : α,
      ((twoPointDist a₀ a₁ hδ a).toReal -
        (twoPointDist a₀ a₁ (by simpa using hδ : |-δ| < 1 / 2) a).toReal) ^ 2 /
      (twoPointDist a₀ a₁ (by simpa using hδ : |-δ| < 1 / 2) a).toReal =
      (if a = a₀ then (-(2 * δ)) ^ 2 / (1 / 2 + δ) else 0) +
      (if a = a₁ then (2 * δ) ^ 2 / (1 / 2 - δ) else 0) := fun a => by
    rw [twoPointDist_apply_toReal, twoPointDist_apply_toReal]
    by_cases h0 : a = a₀
    · subst h0; simp [hne]; ring_nf
    · by_cases h1 : a = a₁
      · subst h1; simp [hne.symm]; ring_nf
      · simp [h0, h1]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hab := abs_lt.mp hδ
  have h1 : (1 / 2 : ℝ) + δ ≠ 0 := by linarith
  have h2 : (1 / 2 : ℝ) - δ ≠ 0 := by linarith
  have h3 : (1 / 4 : ℝ) - δ ^ 2 ≠ 0 := by nlinarith
  rw [div_add_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h3]
  ring

/-- **Lemma 4 (Regime 3, `2 ≤ p ≤ ∞`)**: Any classical `(p, ε, δ)`-learner with `ε ∈ (0, 1/4]`
and `δ ≤ 1/3` on a domain of size `≥ 2` requires at least `(1 / 200) · ε⁻²` samples
(`main.tex:474`). -/
theorem classicalLearner_lower_bound_regime3 {α : Type*} [Fintype α]
    (hcard : 2 ≤ Fintype.card α) {p : ℝ≥0∞} (hp : (1 : ℝ≥0∞) ≤ p)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε_hi : ε ≤ 1 / 4) (hδ : δ ≤ 1 / 3)
    {N : ℕ} {L : (Fin N → α) → PMF (PMF α)} (hL : IsClassicalLearner L p ε δ) :
    (1 / 200 : ℝ) * ε ^ (-2 : ℝ) ≤ N := by
  classical
  have ⟨a₀, a₁, hne⟩ : ∃ a₀ a₁ : α, a₀ ≠ a₁ := Fintype.one_lt_card_iff.mp (by omega)
  have _ : Nonempty α := ⟨a₀⟩
  set η : ℝ := 5 / 4 * ε
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 5 / 16 := by simp only [η]; linarith
  have hη_lt : |η| < 1 / 2 := by rw [abs_of_pos hη_pos]; linarith
  have hη_neg : |-η| < 1 / 2 := by simpa using hη_lt
  let P₀ : PMF α := twoPointDist a₀ a₁ hη_lt
  let P₁ : PMF α := twoPointDist a₀ a₁ hη_neg
  have hsep_dist : 2 * ε < lpDist p P₀ P₁ := by
    have hinf : 2 * η ≤ lpDist ⊤ P₀ P₁ := by
      have ha0 : |(P₀ a₀).toReal - (P₁ a₀).toReal| ≤ lpDist ⊤ P₀ P₁ := by
        rw [lpDist_top_eq]
        exact le_ciSup (f := fun i : α => |(P₀ i).toReal - (P₁ i).toReal|)
          (Set.finite_range _).bddAbove a₀
      refine le_trans ?_ ha0
      simp only [P₀, P₁, twoPointDist_apply_toReal, ↓reduceIte, hne, add_zero]
      rw [show (1 / 2 - η) - (1 / 2 - -η) = -(2 * η) by ring, abs_neg, abs_of_pos (by linarith)]
    have hanti := lpDist_anti hp le_top P₀ P₁
    linarith [show 2 * ε < 2 * η by simp only [η]; linarith]
  rw [isClassicalLearner_iff] at hL
  have hlecam := leCam_add_ge (iid P₀ N) (iid P₁ N)
    (L₀ := fun x => ((L x).toOuterMeasure {Phat | ε < lpDist p Phat P₀}).toReal)
    (L₁ := fun x => ((L x).toOuterMeasure {Phat | ε < lpDist p Phat P₁}).toReal)
    (sep := 1)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (fun x => toOuterMeasure_union_ge_one (L x) (by
      ext Phat
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_contra hnot
      push Not at hnot
      have htri := lpDist_triangle hp P₀ Phat P₁
      rw [lpDist_comm p P₀ Phat] at htri
      linarith))
  simp only [one_mul, ← bind_toOuterMeasure_toReal] at hlecam
  have hdist_ge : (1 / 3 : ℝ) ≤ dist (iid P₀ N) (iid P₁ N) := by linarith [hL P₀, hL P₁]
  have hsupp := twoPointDist_support hne hη_lt hη_neg
  have hchi1 : chiSquare P₀ P₁ ≤ 50 * ε ^ 2 := by
    rw [chiSquare_twoPointDist hne hη_lt]
    have hden : (1 / 8 : ℝ) ≤ 1 / 4 - η ^ 2 := by
      have : η ^ 2 ≤ (5 / 16 : ℝ) ^ 2 := sq_le_sq' (by linarith) hη_le
      linarith
    calc 4 * η ^ 2 / (1 / 4 - η ^ 2)
        ≤ 4 * η ^ 2 / (1 / 8) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = 50 * ε ^ 2 := by simp only [η]; ring
  have hchiN : 4 / 9 ≤ Real.exp (50 * (N : ℝ) * ε ^ 2) - 1 := by
    have h4 := four_mul_dist_sq_le_chiSquare (support_iid_subset hsupp N)
    have hsq : (4 / 9 : ℝ) ≤ 4 * dist (iid P₀ N) (iid P₁ N) ^ 2 := by nlinarith
    have hten := one_add_chiSquare_iid hsupp N
    have hexp : (1 + chiSquare P₀ P₁) ^ N ≤ Real.exp (50 * (N : ℝ) * ε ^ 2) := by
      calc (1 + chiSquare P₀ P₁) ^ N
          ≤ (1 + 50 * ε ^ 2) ^ N :=
            pow_le_pow_left₀ (add_nonneg zero_le_one (chiSquare_nonneg _ _)) (by linarith) N
        _ ≤ (Real.exp (50 * ε ^ 2)) ^ N :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (50 * ε ^ 2)]) N
        _ = Real.exp (50 * (N : ℝ) * ε ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
    linarith
  have hexp_quarter : Real.exp (1 / 4 : ℝ) ≤ 13 / 9 := by
    have h1 := exp_le_inv_one_sub (by norm_num : (1 / 4 : ℝ) < 1)
    linarith [show (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 by norm_num]
  have hprod : (1 / 4 : ℝ) ≤ 50 * (N : ℝ) * ε ^ 2 := by
    have hle : Real.exp (1 / 4 : ℝ) ≤ Real.exp (50 * (N : ℝ) * ε ^ 2) := by linarith
    exact Real.exp_le_exp.mp hle
  have hεneg : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by rw [Real.rpow_neg hε0.le, Real.rpow_two]
  rw [hεneg]
  calc (1 / 200 : ℝ) * (ε ^ 2)⁻¹ = (1 / 200 : ℝ) / ε ^ 2 := by ring
    _ ≤ (N : ℝ) * ε ^ 2 / ε ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε)
    _ = N := mul_div_cancel_right₀ (N : ℝ) (sq_pos_of_pos hε0).ne'

/-- Embedded Paninski hypercube family on `m'` disjoint pairs inside `α` (`2 * m' ≤ |α|`),
with bias `η ∈ (0, 1/2]`. -/
private noncomputable def embeddedPaninski {α : Type*}
    {m' : ℕ} (hm' : 0 < m') (emb : (Fin m' × Bool) ↪ α)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (v : Fin m' → Bool) : PMF α :=
  let q : PMF (Fin m' × Bool) := PMF.ofFintype
    (fun y => ENNReal.ofReal ((1 + if y.2 = v y.1 then η else -η) / (2 * (m' : ℝ)))) (by
      have hm'r : (0 : ℝ) < m' := Nat.cast_pos.mpr hm'
      have hnn : ∀ y : Fin m' × Bool,
          0 ≤ (1 + if y.2 = v y.1 then η else -η) / (2 * (m' : ℝ)) := fun y => by
        apply div_nonneg _ (by positivity); split_ifs <;> linarith
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => hnn y]
      have hsum : ∑ y : Fin m' × Bool,
          (1 + if y.2 = v y.1 then η else -η) / (2 * (m' : ℝ)) = 1 := by
        rw [Fintype.sum_prod_type]
        have hpair : ∀ j : Fin m',
            ∑ b : Bool, (1 + if b = v j then η else -η) / (2 * (m' : ℝ)) =
              1 / (m' : ℝ) := fun j => by
          rw [Fintype.sum_bool]
          cases v j <;> simp <;> field_simp <;> ring
        simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      rw [hsum, ENNReal.ofReal_one])
  q.map emb

private lemma embeddedPaninski_apply_emb_toReal {α : Type*}
    {m' : ℕ} (hm' : 0 < m') (emb : (Fin m' × Bool) ↪ α)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (v : Fin m' → Bool) (y : Fin m' × Bool) :
    (embeddedPaninski hm' emb hη0 hη1 v (emb y)).toReal =
      (1 + if y.2 = v y.1 then η else -η) / (2 * (m' : ℝ)) := by
  unfold embeddedPaninski
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single y]
  · simp only [↓reduceIte, PMF.ofFintype_apply]
    rw [ENNReal.toReal_ofReal]
    apply div_nonneg _ (by positivity)
    split_ifs <;> linarith
  · intro z _ hzy
    simp [show emb y ≠ emb z from fun heq => hzy (emb.injective heq).symm]
  · simp

private lemma embeddedPaninski_apply_not_mem {α : Type*}
    {m' : ℕ} (hm' : 0 < m') (emb : (Fin m' × Bool) ↪ α)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (v : Fin m' → Bool) {a : α}
    (ha : a ∉ Set.range emb) :
    embeddedPaninski hm' emb hη0 hη1 v a = 0 := by
  unfold embeddedPaninski
  rw [PMF.map_apply, tsum_fintype]
  refine Finset.sum_eq_zero fun y _ => ?_
  simp [show a ≠ emb y from fun heq => ha ⟨y, heq.symm⟩]

private lemma embeddedPaninski_support_subset {α : Type*}
    {m' : ℕ} (hm' : 0 < m') (emb : (Fin m' × Bool) ↪ α)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (v w : Fin m' → Bool) :
    (embeddedPaninski hm' emb hη0 hη1 v).support ⊆
      (embeddedPaninski hm' emb hη0 hη1 w).support := by
  intro a ha
  rw [PMF.mem_support_iff] at ha ⊢
  have ⟨y, hy⟩ : a ∈ Set.range emb := by
    by_contra hnot
    exact ha (embeddedPaninski_apply_not_mem hm' emb hη0 hη1 v hnot)
  subst hy
  intro hzero
  have htr := embeddedPaninski_apply_emb_toReal hm' emb hη0 hη1 w y
  rw [hzero, ENNReal.toReal_zero] at htr
  have hpos : (0 : ℝ) < (1 + if y.2 = w y.1 then η else -η) / (2 * (m' : ℝ)) := by
    apply div_pos _ (by positivity); split_ifs <;> linarith
  linarith

private lemma chiSquare_embeddedPaninski_flip {α : Type*} [Finite α]
    {m' : ℕ} (hm' : 0 < m') (emb : (Fin m' × Bool) ↪ α)
    {η : ℝ} (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / 2) (v : Fin m' → Bool) (j : Fin m') :
    chiSquare (embeddedPaninski hm' emb hη0 (by linarith) v)
      (embeddedPaninski hm' emb hη0 (by linarith) (Function.update v j (!v j))) ≤
      16 / 3 * η ^ 2 / (m' : ℝ) := by
  have := Fintype.ofFinite α
  set w := Function.update v j (!v j)
  have hsupp := embeddedPaninski_support_subset hm' emb hη0 (by linarith) v w
  rw [chiSquare_eq_sum hsupp]
  have hsplit :
      (∑ a : α,
        ((embeddedPaninski hm' emb hη0 (by linarith) v a).toReal -
          (embeddedPaninski hm' emb hη0 (by linarith) w a).toReal) ^ 2 /
        (embeddedPaninski hm' emb hη0 (by linarith) w a).toReal) =
      ∑ y : Fin m' × Bool,
        ((embeddedPaninski hm' emb hη0 (by linarith) v (emb y)).toReal -
          (embeddedPaninski hm' emb hη0 (by linarith) w (emb y)).toReal) ^ 2 /
        (embeddedPaninski hm' emb hη0 (by linarith) w (emb y)).toReal := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
    · intro a _ ha
      have hnot : a ∉ Set.range emb := fun ⟨y, hy⟩ =>
        ha (Finset.mem_map.mpr ⟨y, Finset.mem_univ y, hy⟩)
      simp [embeddedPaninski_apply_not_mem hm' emb hη0 (by linarith) _ hnot]
  rw [hsplit, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp_rw [embeddedPaninski_apply_emb_toReal]
    rw [Fintype.sum_bool]
    simp only [w, Function.update_self]
    have hm'r : (0 : ℝ) < m' := Nat.cast_pos.mpr hm'
    have h1 : (1 : ℝ) - η ≠ 0 := by linarith
    have h2 : (1 : ℝ) + η ≠ 0 := by linarith
    have h3 : (1 : ℝ) - η ^ 2 ≠ 0 := by nlinarith
    have heq :
        (((1 + if true = v j then η else -η) / (2 * (m' : ℝ)) -
            (1 + if true = !v j then η else -η) / (2 * (m' : ℝ))) ^ 2 /
          ((1 + if true = !v j then η else -η) / (2 * (m' : ℝ))) +
        ((1 + if false = v j then η else -η) / (2 * (m' : ℝ)) -
            (1 + if false = !v j then η else -η) / (2 * (m' : ℝ))) ^ 2 /
          ((1 + if false = !v j then η else -η) / (2 * (m' : ℝ)))) =
        4 * η ^ 2 / ((m' : ℝ) * (1 - η ^ 2)) := by
      have hm0 : (m' : ℝ) ≠ 0 := hm'r.ne'
      cases hv : v j
      · simp only [Bool.not_false, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
          ← sub_eq_add_neg]
        field_simp [h1, h2, h3, hm0]; ring
      · simp only [Bool.not_true, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
          ← sub_eq_add_neg]
        field_simp [h1, h2, h3, hm0]; ring
    rw [heq]
    have hden : (3 / 4 : ℝ) * (m' : ℝ) ≤ (m' : ℝ) * (1 - η ^ 2) := by
      have hsq : η ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
    calc 4 * η ^ 2 / ((m' : ℝ) * (1 - η ^ 2))
        ≤ 4 * η ^ 2 / ((3 / 4 : ℝ) * (m' : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 16 / 3 * η ^ 2 / (m' : ℝ) := by ring
  · intro i _ hij
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [embeddedPaninski_apply_emb_toReal, w, Function.update_of_ne hij]
  · simp

/-- Unified Assouad hypercube lower bound for `1 ≤ p ≤ 2` on `m'` disjoint pairs inside `α`. -/
private lemma assouad_embedded_lower_bound {α : Type*} [Fintype α]
    {m' : ℕ} (hm' : 0 < m') (emb : (Fin m' × Bool) ↪ α)
    {p ε δ η : ℝ} (hp1 : 1 ≤ p) (hε0 : 0 < ε) (hδ : δ ≤ 1 / 3)
    (hη0 : 0 < η) (hη_le : η ≤ 1 / 2)
    (hη_sep : 12 * ε * (m' : ℝ) ^ ((p - 1) / p) ≤ η)
    {N : ℕ} {L : (Fin N → α) → PMF (PMF α)}
    (hL : IsClassicalLearner L (ENNReal.ofReal p) ε δ) :
    (1 / 100 : ℝ) * (m' : ℝ) / η ^ 2 ≤ N := by
  classical
  have hp_pos : 0 < p := by linarith
  have hm'r : (0 : ℝ) < m' := Nat.cast_pos.mpr hm'
  let P : (Fin m' → Bool) → PMF α := fun v => embeddedPaninski hm' emb hη0.le (by linarith) v
  let decodeBit : PMF α → Fin m' → Bool := fun Phat j =>
    decide ((Phat (emb (j, false))).toReal ≤ (Phat (emb (j, true))).toReal)
  by_contra hlt
  push Not at hlt
  have hsmall : 16 / 3 * (N : ℝ) * η ^ 2 / (m' : ℝ) ≤ 1 / 18 := by
    have h1 : (N : ℝ) * η ^ 2 < (1 / 100 : ℝ) * (m' : ℝ) := by
      rwa [lt_div_iff₀ (sq_pos_of_pos hη0)] at hlt
    exact (div_le_iff₀ hm'r).mpr (by linarith)
  have hdist_edge : ∀ (j : Fin m') (v : Fin m' → Bool),
      dist (iid (P v) N) (iid (P (Function.update v j (!v j))) N) ≤ 1 / 8 := fun j v => by
    have hsupp := embeddedPaninski_support_subset hm' emb hη0.le (by linarith)
      v (Function.update v j (!v j))
    have hchi1 := chiSquare_embeddedPaninski_flip hm' emb hη0.le hη_le v j
    have hten := one_add_chiSquare_iid hsupp N
    have hchiN : chiSquare (iid (P v) N) (iid (P (Function.update v j (!v j))) N) ≤ 1 / 17 := by
      have hexp : (1 + chiSquare (P v) (P (Function.update v j (!v j)))) ^ N ≤
          Real.exp (1 / 18 : ℝ) := by
        calc (1 + chiSquare (P v) (P (Function.update v j (!v j)))) ^ N
            ≤ (1 + 16 / 3 * η ^ 2 / (m' : ℝ)) ^ N :=
              pow_le_pow_left₀ (add_nonneg zero_le_one (chiSquare_nonneg _ _)) (by linarith) N
          _ ≤ (Real.exp (16 / 3 * η ^ 2 / (m' : ℝ))) ^ N :=
              pow_le_pow_left₀ (by positivity)
                (by linarith [Real.add_one_le_exp (16 / 3 * η ^ 2 / (m' : ℝ))]) N
          _ = Real.exp (16 / 3 * (N : ℝ) * η ^ 2 / (m' : ℝ)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (1 / 18 : ℝ) := Real.exp_le_exp.mpr hsmall
      have hexp_num : Real.exp (1 / 18 : ℝ) ≤ 18 / 17 := by
        have h1 := exp_le_inv_one_sub (by norm_num : (1 / 18 : ℝ) < 1)
        linarith [show (1 - (1 / 18 : ℝ))⁻¹ = 18 / 17 by norm_num]
      linarith
    calc dist (iid (P v) N) (iid (P (Function.update v j (!v j))) N)
        ≤ Real.sqrt (chiSquare (iid (P v) N) (iid (P (Function.update v j (!v j))) N)) / 2 :=
          dist_le_sqrt_chiSquare_div_two (support_iid_subset hsupp N)
      _ ≤ Real.sqrt (1 / 17 : ℝ) / 2 := by gcongr
      _ ≤ 1 / 8 := by
          have : Real.sqrt (1 / 17 : ℝ) ≤ 1 / 4 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          linarith
  obtain ⟨v, hv⟩ := assouad_exists_ge_of_dist_le (fun v => iid (P v) N)
    (coordLoss := fun j (q : PMF (PMF α)) v =>
      (q.toOuterMeasure {Phat | decodeBit Phat j ≠ v j}).toReal)
    (loss := fun (q : PMF (PMF α)) v =>
      ∑ j : Fin m', (q.toOuterMeasure {Phat | decodeBit Phat j ≠ v j}).toReal)
    (sep := 1) (τ := 1 / 8) zero_le_one hdist_edge
    (fun _ _ _ => ENNReal.toReal_nonneg) (fun _ _ => le_rfl)
    (fun j q v => by
      have hcompl : {Phat : PMF α | decodeBit Phat j ≠ Function.update v j (!v j) j} =
          {Phat : PMF α | decodeBit Phat j ≠ v j}ᶜ := by
        ext Phat
        simp only [Function.update_self, Set.mem_ofPred_eq, Set.mem_compl_iff]
        cases decodeBit Phat j <;> cases v j <;> decide
      rw [hcompl, toOuterMeasure_compl_add]) L
  simp only [Fintype.card_fin] at hv
  set μ_out : PMF (PMF α) := (iid (P v) N).bind L
  have hrhs_eq :
      (∑ x : Fin N → α, (iid (P v) N x).toReal *
        ∑ j : Fin m', ((L x).toOuterMeasure {Phat | decodeBit Phat j ≠ v j}).toReal) =
      ∑ j : Fin m', (μ_out.toOuterMeasure {Phat | decodeBit Phat j ≠ v j}).toReal := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => (bind_toOuterMeasure_toReal (iid (P v) N) L _).symm
  rw [hrhs_eq] at hv
  have hhamming : ∀ Phat : PMF α,
      lpDist (ENNReal.ofReal p) Phat (P v) ≤ ε →
      ((Finset.univ.filter fun j : Fin m' => decodeBit Phat j ≠ v j).card : ℝ) ≤
        (1 / 12 : ℝ) * (m' : ℝ) := fun Phat hPhat => by
    have hcoord_err : ∀ j : Fin m', decodeBit Phat j ≠ v j →
        (2 : ℝ) ^ (1 - p) * (η / (m' : ℝ)) ^ p ≤
          |(Phat (emb (j, true))).toReal - (P v (emb (j, true))).toReal| ^ p +
          |(Phat (emb (j, false))).toReal - (P v (emb (j, false))).toReal| ^ p := fun j hj => by
      set a := |(Phat (emb (j, true))).toReal - (P v (emb (j, true))).toReal|
      set b := |(Phat (emb (j, false))).toReal - (P v (emb (j, false))).toReal|
      have hab : η / (m' : ℝ) ≤ a + b := by
        have ht := embeddedPaninski_apply_emb_toReal hm' emb hη0.le (by linarith) v (j, true)
        have hf := embeddedPaninski_apply_emb_toReal hm' emb hη0.le (by linarith) v (j, false)
        cases hvj : v j
        · have hle : (Phat (emb (j, false))).toReal ≤ (Phat (emb (j, true))).toReal := by
            by_contra hlt'; exact hj (by simp [decodeBit, hvj, not_le.mpr (not_le.mp hlt')])
          have h1 : (P v (emb (j, false))).toReal - (P v (emb (j, true))).toReal =
              η / (m' : ℝ) := by simp only [P]; rw [ht, hf, hvj]; simp; field_simp; ring
          have ha : (Phat (emb (j, true))).toReal - (P v (emb (j, true))).toReal ≤ a :=
            le_abs_self _
          have hb : (P v (emb (j, false))).toReal - (Phat (emb (j, false))).toReal ≤ b :=
            le_trans (by linarith) (neg_le_abs _)
          linarith
        · have hlt' : (Phat (emb (j, true))).toReal < (Phat (emb (j, false))).toReal := by
            by_contra hle; exact hj (by simp [decodeBit, hvj, not_lt.mp hle])
          have h1 : (P v (emb (j, true))).toReal - (P v (emb (j, false))).toReal =
              η / (m' : ℝ) := by simp only [P]; rw [ht, hf, hvj]; simp; field_simp; ring
          have ha : (P v (emb (j, true))).toReal - (Phat (emb (j, true))).toReal ≤ a :=
            le_trans (by linarith) (neg_le_abs _)
          have hb : (Phat (emb (j, false))).toReal - (P v (emb (j, false))).toReal ≤ b :=
            le_abs_self _
          linarith
      have hconv : ((a + b) / 2) ^ p ≤ (a ^ p + b ^ p) / 2 := by
        have ha0 : 0 ≤ a := abs_nonneg _
        have hb0 : 0 ≤ b := abs_nonneg _
        have h := (convexOn_rpow hp1).2 (x := a) (y := b) (Set.mem_Ici.mpr ha0)
          (Set.mem_Ici.mpr hb0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at h
        convert h using 1 <;> ring_nf
      calc (2 : ℝ) ^ (1 - p) * (η / (m' : ℝ)) ^ p
          ≤ (2 : ℝ) ^ (1 - p) * (a + b) ^ p :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hab hp_pos.le) (by positivity)
        _ = 2 * ((a + b) / 2) ^ p := by
            rw [Real.div_rpow (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num),
              show (2 : ℝ) ^ (1 - p) = 2 / (2 : ℝ) ^ p by
                rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]]
            ring
        _ ≤ a ^ p + b ^ p := by linarith
    have hlp_ge :
        ((Finset.univ.filter fun j : Fin m' => decodeBit Phat j ≠ v j).card : ℝ) *
          ((2 : ℝ) ^ (1 - p) * (η / (m' : ℝ)) ^ p) ≤
        lpDist (ENNReal.ofReal p) Phat (P v) ^ p := by
      rw [lpDist_ofReal_eq hp_pos.le, ← Real.rpow_mul
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      calc ((Finset.univ.filter fun j : Fin m' => decodeBit Phat j ≠ v j).card : ℝ) *
              ((2 : ℝ) ^ (1 - p) * (η / (m' : ℝ)) ^ p)
          = ∑ j ∈ Finset.univ.filter (fun j : Fin m' => decodeBit Phat j ≠ v j),
              ((2 : ℝ) ^ (1 - p) * (η / (m' : ℝ)) ^ p) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m' => decodeBit Phat j ≠ v j),
              (|(Phat (emb (j, true))).toReal - (P v (emb (j, true))).toReal| ^ p +
                |(Phat (emb (j, false))).toReal - (P v (emb (j, false))).toReal| ^ p) :=
            Finset.sum_le_sum fun j hj => hcoord_err j (Finset.mem_filter.mp hj).2
        _ ≤ ∑ j : Fin m',
              (|(Phat (emb (j, true))).toReal - (P v (emb (j, true))).toReal| ^ p +
                |(Phat (emb (j, false))).toReal - (P v (emb (j, false))).toReal| ^ p) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ =>
              add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
        _ = ∑ y : Fin m' × Bool, |(Phat (emb y)).toReal - (P v (emb y)).toReal| ^ p := by
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun j _ =>
              (Fintype.sum_bool fun b =>
                |(Phat (emb (j, b))).toReal - (P v (emb (j, b))).toReal| ^ p).symm
        _ = ∑ a ∈ Finset.univ.map emb, |(Phat a).toReal - (P v a).toReal| ^ p :=
            (Finset.sum_map Finset.univ emb
              fun a => |(Phat a).toReal - (P v a).toReal| ^ p).symm
        _ ≤ ∑ a : α, |(Phat a).toReal - (P v a).toReal| ^ p :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
    have hlp_le : lpDist (ENNReal.ofReal p) Phat (P v) ^ p ≤ ε ^ p :=
      Real.rpow_le_rpow (lpDist_nonneg _ _ _) hPhat hp_pos.le
    have hratio : ε ^ p ≤ (1 / 12 : ℝ) * (m' : ℝ) * ((2 : ℝ) ^ (1 - p) * (η / (m' : ℝ)) ^ p) := by
      have h12 : (12 : ℝ) ^ p * ε ^ p * (m' : ℝ) ^ (p - 1) ≤ η ^ p := by
        calc (12 : ℝ) ^ p * ε ^ p * (m' : ℝ) ^ (p - 1)
            = (12 * ε) ^ p * ((m' : ℝ) ^ ((p - 1) / p)) ^ p := by
              rw [Real.mul_rpow (by norm_num) hε0.le, ← Real.rpow_mul hm'r.le,
                div_mul_cancel₀ _ hp_pos.ne']
          _ = (12 * ε * (m' : ℝ) ^ ((p - 1) / p)) ^ p :=
              (Real.mul_rpow (by positivity) (by positivity)).symm
          _ ≤ η ^ p := Real.rpow_le_rpow (by positivity) hη_sep hp_pos.le
      have h12ge : (12 : ℝ) * (2 : ℝ) ^ (p - 1) ≤ (12 : ℝ) ^ p := by
        have h6 : (2 : ℝ) ^ (p - 1) ≤ (12 : ℝ) ^ (p - 1) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith)
        calc (12 : ℝ) * (2 : ℝ) ^ (p - 1)
            ≤ (12 : ℝ) * (12 : ℝ) ^ (p - 1) := mul_le_mul_of_nonneg_left h6 (by norm_num)
          _ = (12 : ℝ) ^ p := by
              rw [← Real.rpow_one_add' (by norm_num : (0 : ℝ) ≤ 12) (by linarith)]; congr 1; ring
      have hmp : (m' : ℝ) * (m' : ℝ) ^ (p - 1) = (m' : ℝ) ^ p := by
        rw [← Real.rpow_one_add' hm'r.le (by linarith)]; congr 1; ring
      have hmul : 12 * (2 : ℝ) ^ (p - 1) * ε ^ p * (m' : ℝ) ^ (p - 1) ≤ η ^ p :=
        le_trans (by
          have hnn : 0 ≤ ε ^ p * (m' : ℝ) ^ (p - 1) := by positivity
          calc 12 * (2 : ℝ) ^ (p - 1) * ε ^ p * (m' : ℝ) ^ (p - 1)
              = (12 * (2 : ℝ) ^ (p - 1)) * (ε ^ p * (m' : ℝ) ^ (p - 1)) := by ring
            _ ≤ (12 : ℝ) ^ p * (ε ^ p * (m' : ℝ) ^ (p - 1)) :=
                mul_le_mul_of_nonneg_right h12ge hnn
            _ = (12 : ℝ) ^ p * ε ^ p * (m' : ℝ) ^ (p - 1) := by ring) h12
      rw [Real.div_rpow hη0.le hm'r.le]
      have hrhs_eq' : (1 / 12 : ℝ) * (m' : ℝ) * ((2 : ℝ) ^ (1 - p) * (η ^ p / (m' : ℝ) ^ p)) =
          η ^ p / (12 * (2 : ℝ) ^ (p - 1) * (m' : ℝ) ^ (p - 1)) := by
        have h2ne : (2 : ℝ) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        have hmne : (m' : ℝ) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hm'r _).ne'
        rw [← hmp]
        have h2sub : (2 : ℝ) ^ (1 - p) = ((2 : ℝ) ^ (p - 1))⁻¹ := by
          rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
        rw [h2sub]; field_simp
      rw [hrhs_eq', le_div_iff₀ (by positivity)]
      linarith
    exact le_of_mul_le_mul_right (hlp_ge.trans (hlp_le.trans hratio)) (by positivity)
  set E : Set (PMF α) := {Phat | ε < lpDist (ENNReal.ofReal p) Phat (P v)}
  have hsum_le_enn :
      (∑ j : Fin m', μ_out.toOuterMeasure {Phat | decodeBit Phat j ≠ v j}) ≤
      ENNReal.ofReal ((1 / 12 : ℝ) * (m' : ℝ)) + (m' : ℝ≥0∞) * μ_out.toOuterMeasure E := by
    simp_rw [PMF.toOuterMeasure_apply]
    rw [← tsum_finset_sum_ennreal, ← ENNReal.tsum_mul_left]
    have hone : ENNReal.ofReal ((1 / 12 : ℝ) * (m' : ℝ)) =
        ∑' Phat : PMF α, ENNReal.ofReal ((1 / 12 : ℝ) * (m' : ℝ)) * μ_out Phat := by
      rw [ENNReal.tsum_mul_left, μ_out.tsum_coe, mul_one]
    rw [hone, ← tsum_add]
    refine tsum_le_tsum fun Phat => ?_
    have hleft :
        (∑ j : Fin m', {Phat | decodeBit Phat j ≠ v j}.indicator μ_out Phat) =
        ((Finset.univ.filter fun j : Fin m' => decodeBit Phat j ≠ v j).card : ℝ≥0∞) *
          μ_out Phat := by
      have hterm : ∀ j : Fin m',
          {Phat | decodeBit Phat j ≠ v j}.indicator μ_out Phat =
          if decodeBit Phat j ≠ v j then μ_out Phat else 0 := fun j => by
        simp [Set.indicator]
      simp only [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hleft]
    by_cases hE : Phat ∈ E
    · rw [Set.indicator_of_mem hE]
      calc ((Finset.univ.filter fun j : Fin m' => decodeBit Phat j ≠ v j).card : ℝ≥0∞) *
              μ_out Phat
          ≤ (m' : ℝ≥0∞) * μ_out Phat := by
            gcongr; exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
        _ ≤ ENNReal.ofReal ((1 / 12 : ℝ) * (m' : ℝ)) * μ_out Phat +
              (m' : ℝ≥0∞) * μ_out Phat := le_add_self
    · rw [Set.indicator_of_notMem hE, mul_zero, add_zero]
      gcongr
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hhamming Phat (not_lt.mp hE))
  have hsum_le_real :
      (∑ j : Fin m', (μ_out.toOuterMeasure {Phat | decodeBit Phat j ≠ v j}).toReal) ≤
      (1 / 12 : ℝ) * (m' : ℝ) + (m' : ℝ) * (μ_out.toOuterMeasure E).toReal := by
    have hfin1 : ∀ j : Fin m', μ_out.toOuterMeasure {Phat | decodeBit Phat j ≠ v j} ≠ ⊤ :=
      fun j => ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one μ_out _)
    have hfinE : μ_out.toOuterMeasure E ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one μ_out E)
    have hfinM : (m' : ℝ≥0∞) * μ_out.toOuterMeasure E ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top m') hfinE
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfinM⟩)
      hsum_le_enn
    rw [ENNReal.toReal_sum (fun j _ => hfin1 j), ENNReal.toReal_add ENNReal.ofReal_ne_top hfinM,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_natCast] at htr
    exact htr
  rw [isClassicalLearner_iff] at hL
  have hL_v : (μ_out.toOuterMeasure E).toReal ≤ δ := hL (P v)
  have hfinal : (m' : ℝ) * (1 / 2 : ℝ) * (1 - 1 / 8) ≤ (1 / 12 : ℝ) * (m' : ℝ) + (m' : ℝ) * δ :=
    hv.trans (hsum_le_real.trans (by gcongr))
  nlinarith

/-- Helper: construct an embedding `(Fin m' × Bool) ↪ α` whenever `2 * m' ≤ Fintype.card α`. -/
private noncomputable def pairEmbedding {α : Type*} [Fintype α] {m' : ℕ}
    (h : 2 * m' ≤ Fintype.card α) : (Fin m' × Bool) ↪ α :=
  let e1 : (Fin m' × Bool) ≃ Fin (2 * m') :=
    (Fintype.equivFin (Fin m' × Bool)).trans
      (finCongr (by simp [Fintype.card_prod, mul_comm]))
  let e2 : Fin (2 * m') ↪ Fin (Fintype.card α) := Fin.castLEEmb h
  e1.toEmbedding.trans (e2.trans (Fintype.equivFin α).symm.toEmbedding)

/-- Shared sub-domain Assouad lower bound when `1 < p ≤ 2`, `ε ≤ 1/24`, and
`24 * ε * (|α| / 2)^{(p-1)/p} > 1`. -/
private lemma assouad_subdomain_lower_bound {α : Type*} [Fintype α]
    (hcard : 2 ≤ Fintype.card α) {p ε δ : ℝ} (hp1' : 1 < p)
    (hε0 : 0 < ε) (hε_sm : ε ≤ 1 / 24) (hδ : δ ≤ 1 / 3)
    (hgt : 1 < 24 * ε * ((Fintype.card α / 2 : ℕ) : ℝ) ^ ((p - 1) / p))
    {N : ℕ} {L : (Fin N → α) → PMF (PMF α)}
    (hL : IsClassicalLearner L (ENNReal.ofReal p) ε δ) :
    (1 / 50 : ℝ) * (1 / (24 * ε)) ^ (p / (p - 1)) ≤ N := by
  have hp_pos : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  set m : ℕ := Fintype.card α / 2
  have hm_pos : 0 < m := by omega
  have h2m_le : 2 * m ≤ Fintype.card α := Nat.mul_div_le (Fintype.card α) 2
  have hmr_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  set X : ℝ := (1 / (24 * ε)) ^ (p / (p - 1))
  have hX_ge1 : 1 ≤ X :=
    Real.one_le_rpow (by rw [one_le_div (by positivity)]; linarith) (by positivity)
  have hX_lt_m : X < m := by
    have h1 : 1 / (24 * ε) < (m : ℝ) ^ ((p - 1) / p) := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    calc X = (1 / (24 * ε)) ^ (p / (p - 1)) := rfl
      _ < ((m : ℝ) ^ ((p - 1) / p)) ^ (p / (p - 1)) :=
          Real.rpow_lt_rpow (by positivity) h1 (by positivity)
      _ = m := by
          rw [← Real.rpow_mul hmr_pos.le,
            show (p - 1) / p * (p / (p - 1)) = 1 by field_simp, Real.rpow_one]
  set m' : ℕ := Nat.floor X
  have hm'_pos : 0 < m' := Nat.floor_pos.mpr hX_ge1
  have hm'_le_X : (m' : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hm'_le_m : m' ≤ m := by
    have : (m' : ℝ) < m := lt_of_le_of_lt hm'_le_X hX_lt_m
    exact_mod_cast this.le
  have h2m'_le : 2 * m' ≤ Fintype.card α := le_trans (Nat.mul_le_mul_left 2 hm'_le_m) h2m_le
  have hX_div2 : X / 2 ≤ (m' : ℝ) := by
    have hlt' : X < (m' : ℝ) + 1 := Nat.lt_floor_add_one X
    have h1 : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'_pos
    linarith
  set η : ℝ := 12 * ε * (m' : ℝ) ^ ((p - 1) / p)
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 2 := by
    have hpow : (m' : ℝ) ^ ((p - 1) / p) ≤ 1 / (24 * ε) := by
      calc (m' : ℝ) ^ ((p - 1) / p)
          ≤ X ^ ((p - 1) / p) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hm'_le_X (by positivity)
        _ = 1 / (24 * ε) := by
            simp only [X]
            rw [← Real.rpow_mul (by positivity),
              show p / (p - 1) * ((p - 1) / p) = 1 by field_simp, Real.rpow_one]
    calc η = 12 * ε * (m' : ℝ) ^ ((p - 1) / p) := rfl
      _ ≤ 12 * ε * (1 / (24 * ε)) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 1 / 2 := by field_simp; ring
  have hlb := assouad_embedded_lower_bound hm'_pos (pairEmbedding h2m'_le) hp1'.le hε0 hδ hη_pos
    hη_le le_rfl hL
  have hη_sq_le : η ^ 2 ≤ 1 / 4 := by nlinarith
  calc (1 / 50 : ℝ) * X = (1 / 100 : ℝ) * (X / 2) / (1 / 4 : ℝ) := by ring
    _ ≤ (1 / 100 : ℝ) * (m' : ℝ) / η ^ 2 := by gcongr
    _ ≤ N := hlb

/-- **Lemma 4 (Regime 1, `1 ≤ p ≤ 2`, `ε ≤ |α|^{-(p-1)/p}`)**: Any classical `(p, ε, δ)`-learner
with `ε ∈ (0, 1/24]` and `δ ≤ 1/3` on a domain of size `k ≥ 2` requires
`Ω_p(k^{(2-p)/p} ε⁻²)` samples (`main.tex:472`). -/
theorem classicalLearner_lower_bound_regime1 {α : Type*} [Fintype α]
    (hcard : 2 ≤ Fintype.card α) {p ε δ : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hε0 : 0 < ε) (hε_hi : ε ≤ 1 / 24)
    (hreg : ε ≤ (Fintype.card α : ℝ) ^ (-(p - 1) / p))
    (hδ : δ ≤ 1 / 3)
    {N : ℕ} {L : (Fin N → α) → PMF (PMF α)}
    (hL : IsClassicalLearner L (ENNReal.ofReal p) ε δ) :
    (if p = 1 then (1 / 120000 : ℝ) else
      min (1 / 120000 : ℝ) ((1 / 30000 : ℝ) * (1 / 24 : ℝ) ^ (p / (p - 1)))) *
      (Fintype.card α : ℝ) ^ ((2 - p) / p) * ε ^ (-2 : ℝ) ≤ N := by
  have hp_pos : 0 < p := by linarith
  have hk_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr (by omega)
  set m : ℕ := Fintype.card α / 2
  have hm_pos : 0 < m := by omega
  have h2m_le : 2 * m ≤ Fintype.card α := Nat.mul_div_le (Fintype.card α) 2
  have hk_le_3m : (Fintype.card α : ℝ) ≤ 3 * (m : ℝ) := by
    have : Fintype.card α ≤ 3 * m := by omega
    exact_mod_cast this
  have hmr_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hεneg : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by rw [Real.rpow_neg hε0.le, Real.rpow_two]
  by_cases hcaseA : 24 * ε * (m : ℝ) ^ ((p - 1) / p) ≤ 1
  · set η : ℝ := 12 * ε * (m : ℝ) ^ ((p - 1) / p)
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ 1 / 2 := by simp only [η]; linarith
    have hlb := assouad_embedded_lower_bound hm_pos (pairEmbedding h2m_le) hp1 hε0 hδ hη_pos hη_le
      le_rfl hL
    have hm_rpow : (1 / 3 : ℝ) * (Fintype.card α : ℝ) ^ ((2 - p) / p) ≤
        (m : ℝ) ^ ((2 - p) / p) := by
      have hexp0 : 0 ≤ (2 - p) / p := div_nonneg (by linarith) hp_pos.le
      have hexp1 : (2 - p) / p ≤ 1 := (div_le_one hp_pos).mpr (by linarith)
      have h3 : (3 : ℝ) ^ ((2 - p) / p) ≤ 3 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp1).trans (by rw [Real.rpow_one])
      have h1 : (Fintype.card α : ℝ) ^ ((2 - p) / p) ≤
          (3 : ℝ) ^ ((2 - p) / p) * (m : ℝ) ^ ((2 - p) / p) := by
        rw [← Real.mul_rpow (by norm_num) hmr_pos.le]
        exact Real.rpow_le_rpow hk_pos.le hk_le_3m hexp0
      nlinarith [Real.rpow_nonneg hmr_pos.le ((2 - p) / p)]
    have hη_sq : (m : ℝ) / η ^ 2 = (1 / 144 : ℝ) * (m : ℝ) ^ ((2 - p) / p) * ε ^ (-2 : ℝ) := by
      rw [hεneg]
      simp only [η]
      have hpow : ((m : ℝ) ^ ((p - 1) / p)) ^ 2 = (m : ℝ) ^ (2 * (p - 1) / p) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hmr_pos.le]
        congr 1; push_cast; ring
      rw [mul_pow, mul_pow, hpow]
      have hdiv : (m : ℝ) / (m : ℝ) ^ (2 * (p - 1) / p) = (m : ℝ) ^ ((2 - p) / p) := by
        rw [div_eq_iff (Real.rpow_pos_of_pos hmr_pos _).ne', ← Real.rpow_add hmr_pos,
          show (2 - p) / p + 2 * (p - 1) / p = 1 by field_simp; ring, Real.rpow_one]
      calc (m : ℝ) / (12 ^ 2 * ε ^ 2 * (m : ℝ) ^ (2 * (p - 1) / p))
          = (1 / 144 : ℝ) * ((m : ℝ) / (m : ℝ) ^ (2 * (p - 1) / p)) * (ε ^ 2)⁻¹ := by
            field_simp; ring
        _ = (1 / 144 : ℝ) * (m : ℝ) ^ ((2 - p) / p) * (ε ^ 2)⁻¹ := by rw [hdiv]
    have hcoeff_le :
        (if p = 1 then (1 / 120000 : ℝ) else
          min (1 / 120000 : ℝ) ((1 / 30000 : ℝ) * (1 / 24 : ℝ) ^ (p / (p - 1)))) ≤
        (1 / 120000 : ℝ) := by
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    calc _ ≤ (1 / 120000 : ℝ) * (Fintype.card α : ℝ) ^ ((2 - p) / p) * ε ^ (-2 : ℝ) := by gcongr
      _ ≤ (1 / 100 : ℝ) * ((1 / 144 : ℝ) * ((1 / 3 : ℝ) * (Fintype.card α : ℝ) ^ ((2 - p) / p))) *
            ε ^ (-2 : ℝ) := by
          have hnn : 0 ≤ (Fintype.card α : ℝ) ^ ((2 - p) / p) * ε ^ (-2 : ℝ) := by positivity
          nlinarith
      _ ≤ (1 / 100 : ℝ) * ((1 / 144 : ℝ) * (m : ℝ) ^ ((2 - p) / p) * ε ^ (-2 : ℝ)) := by
          rw [mul_assoc (1 / 100 : ℝ)]; gcongr
      _ = (1 / 100 : ℝ) * (m : ℝ) / η ^ 2 := by rw [← hη_sq]; ring
      _ ≤ N := hlb
  · push Not at hcaseA
    have hp1' : 1 < p := by
      by_contra hle
      have hpeq : p = 1 := le_antisymm (not_lt.mp hle) hp1
      subst hpeq
      simp only [sub_self, zero_div, Real.rpow_zero, mul_one] at hcaseA
      linarith
    have hpm1 : 0 < p - 1 := by linarith
    have hN_ge_X := assouad_subdomain_lower_bound hcard hp1' hε0 hε_hi hδ hcaseA hL
    have hX_ge_k : (1 / 24 : ℝ) ^ (p / (p - 1)) * (Fintype.card α : ℝ) ≤
        (1 / (24 * ε)) ^ (p / (p - 1)) := by
      have h1 : (1 / 24 : ℝ) * (Fintype.card α : ℝ) ^ ((p - 1) / p) ≤ 1 / (24 * ε) := by
        have hinv : (Fintype.card α : ℝ) ^ ((p - 1) / p) ≤ ε⁻¹ := by
          have hneg : (Fintype.card α : ℝ) ^ (-(p - 1) / p) =
              ((Fintype.card α : ℝ) ^ ((p - 1) / p))⁻¹ := by
            rw [← Real.rpow_neg hk_pos.le]; congr 1; ring
          rw [hneg] at hreg
          exact (le_inv_comm₀ hε0 (by positivity)).mp hreg
        calc (1 / 24 : ℝ) * (Fintype.card α : ℝ) ^ ((p - 1) / p)
            ≤ (1 / 24 : ℝ) * ε⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
          _ = 1 / (24 * ε) := by field_simp
      calc (1 / 24 : ℝ) ^ (p / (p - 1)) * (Fintype.card α : ℝ)
          = (1 / 24 : ℝ) ^ (p / (p - 1)) *
              ((Fintype.card α : ℝ) ^ ((p - 1) / p)) ^ (p / (p - 1)) := by
            rw [← Real.rpow_mul hk_pos.le,
              show (p - 1) / p * (p / (p - 1)) = 1 by field_simp, Real.rpow_one]
        _ = ((1 / 24 : ℝ) * (Fintype.card α : ℝ) ^ ((p - 1) / p)) ^ (p / (p - 1)) :=
            (Real.mul_rpow (by norm_num) (by positivity)).symm
        _ ≤ (1 / (24 * ε)) ^ (p / (p - 1)) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    have htarget_le_k : (Fintype.card α : ℝ) ^ ((2 - p) / p) * ε ^ (-2 : ℝ) ≤
        576 * (Fintype.card α : ℝ) := by
      have hε_inv : ε⁻¹ < 24 * (m : ℝ) ^ ((p - 1) / p) := by
        rw [inv_lt_iff_one_lt_mul₀ hε0]; linarith
      have hm_le_k : (m : ℝ) ≤ (Fintype.card α : ℝ) := by
        exact_mod_cast Nat.div_le_self (Fintype.card α) 2
      have hε_inv_k : ε⁻¹ ≤ 24 * (Fintype.card α : ℝ) ^ ((p - 1) / p) :=
        hε_inv.le.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hmr_pos.le hm_le_k (by positivity)) (by norm_num))
      rw [hεneg, ← inv_pow]
      have hsq : (ε⁻¹) ^ 2 ≤ 576 * (Fintype.card α : ℝ) ^ (2 * (p - 1) / p) := by
        calc (ε⁻¹) ^ 2 ≤ (24 * (Fintype.card α : ℝ) ^ ((p - 1) / p)) ^ 2 :=
              sq_le_sq' (by linarith [inv_pos.mpr hε0]) hε_inv_k
          _ = 576 * ((Fintype.card α : ℝ) ^ ((p - 1) / p)) ^ 2 := by ring
          _ = 576 * (Fintype.card α : ℝ) ^ (2 * (p - 1) / p) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; congr 2; push_cast; ring
      calc (Fintype.card α : ℝ) ^ ((2 - p) / p) * (ε⁻¹) ^ 2
          ≤ (Fintype.card α : ℝ) ^ ((2 - p) / p) *
              (576 * (Fintype.card α : ℝ) ^ (2 * (p - 1) / p)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 576 * ((Fintype.card α : ℝ) ^ ((2 - p) / p) *
              (Fintype.card α : ℝ) ^ (2 * (p - 1) / p)) := by ring
        _ = 576 * (Fintype.card α : ℝ) := by
            rw [← Real.rpow_add hk_pos,
              show (2 - p) / p + 2 * (p - 1) / p = 1 by field_simp; ring, Real.rpow_one]
    simp only [hp1'.ne', ↓reduceIte]
    calc min (1 / 120000 : ℝ) ((1 / 30000 : ℝ) * (1 / 24 : ℝ) ^ (p / (p - 1))) *
            (Fintype.card α : ℝ) ^ ((2 - p) / p) * ε ^ (-2 : ℝ)
        ≤ ((1 / 30000 : ℝ) * (1 / 24 : ℝ) ^ (p / (p - 1))) *
            ((Fintype.card α : ℝ) ^ ((2 - p) / p) * ε ^ (-2 : ℝ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ ((1 / 30000 : ℝ) * (1 / 24 : ℝ) ^ (p / (p - 1))) * (576 * (Fintype.card α : ℝ)) :=
          mul_le_mul_of_nonneg_left htarget_le_k (by positivity)
      _ ≤ (1 / 50 : ℝ) * ((1 / 24 : ℝ) ^ (p / (p - 1)) * (Fintype.card α : ℝ)) := by
          have hnn : 0 ≤ (1 / 24 : ℝ) ^ (p / (p - 1)) * (Fintype.card α : ℝ) := by positivity
          nlinarith
      _ ≤ (1 / 50 : ℝ) * (1 / (24 * ε)) ^ (p / (p - 1)) :=
          mul_le_mul_of_nonneg_left hX_ge_k (by norm_num)
      _ ≤ N := hN_ge_X

/-- **Lemma 4 (Regime 2, `1 ≤ p ≤ 2`, `|α|^{-(p-1)/p} ≤ ε`)**: Any classical `(p, ε, δ)`-learner
with `ε ∈ (0, 1/4]` and `δ ≤ 1/3` on a domain of size `k ≥ 2` requires
`Ω_p((1 / ε)^{p/(p-1)})` samples (`main.tex:473`). -/
theorem classicalLearner_lower_bound_regime2 {α : Type*} [Fintype α]
    (hcard : 2 ≤ Fintype.card α) {p ε δ : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hε0 : 0 < ε) (hε_hi : ε ≤ 1 / 4)
    (hreg : (Fintype.card α : ℝ) ^ (-(p - 1) / p) ≤ ε)
    (hδ : δ ≤ 1 / 3)
    {N : ℕ} {L : (Fin N → α) → PMF (PMF α)}
    (hL : IsClassicalLearner L (ENNReal.ofReal p) ε δ) :
    (1 / 50 : ℝ) * (1 / 24 : ℝ) ^ (p / (p - 1)) * (1 / ε) ^ (p / (p - 1)) ≤ N := by
  have hp1' : 1 < p := by
    by_contra hle
    have hpeq : p = 1 := le_antisymm (not_lt.mp hle) hp1
    subst hpeq
    simp only [sub_self, neg_zero, zero_div, Real.rpow_zero] at hreg
    linarith
  have hp_pos : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hk_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr (by omega)
  by_cases hε_sm : ε ≤ 1 / 24
  · set m : ℕ := Fintype.card α / 2
    have hm_pos : 0 < m := by omega
    have hk_le_3m : (Fintype.card α : ℝ) ≤ 3 * (m : ℝ) := by
      have : Fintype.card α ≤ 3 * m := by omega
      exact_mod_cast this
    have hmr_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hgt : 1 < 24 * ε * (m : ℝ) ^ ((p - 1) / p) := by
      have hpow_m : (1 / 3 : ℝ) * (Fintype.card α : ℝ) ^ ((p - 1) / p) ≤
          (m : ℝ) ^ ((p - 1) / p) := by
        have hexp1 : (p - 1) / p ≤ 1 := (div_le_one hp_pos).mpr (by linarith)
        have h3r : (3 : ℝ) ^ ((p - 1) / p) ≤ 3 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp1).trans (by rw [Real.rpow_one])
        have hle : (Fintype.card α : ℝ) ^ ((p - 1) / p) ≤
            (3 : ℝ) ^ ((p - 1) / p) * (m : ℝ) ^ ((p - 1) / p) := by
          rw [← Real.mul_rpow (by norm_num) hmr_pos.le]
          exact Real.rpow_le_rpow hk_pos.le hk_le_3m (by positivity)
        nlinarith [Real.rpow_nonneg hmr_pos.le ((p - 1) / p)]
      have hinv : ε⁻¹ ≤ (Fintype.card α : ℝ) ^ ((p - 1) / p) := by
        have hneg : (Fintype.card α : ℝ) ^ (-(p - 1) / p) =
            ((Fintype.card α : ℝ) ^ ((p - 1) / p))⁻¹ := by
          rw [← Real.rpow_neg hk_pos.le]; congr 1; ring
        rw [hneg] at hreg
        exact (inv_le_comm₀ (by positivity) hε0).mp hreg
      have h1 : 1 / (24 * ε) < (m : ℝ) ^ ((p - 1) / p) := by
        calc 1 / (24 * ε) = (1 / 24 : ℝ) * ε⁻¹ := by field_simp
          _ ≤ (1 / 24 : ℝ) * (Fintype.card α : ℝ) ^ ((p - 1) / p) :=
              mul_le_mul_of_nonneg_left hinv (by norm_num)
          _ < (1 / 3 : ℝ) * (Fintype.card α : ℝ) ^ ((p - 1) / p) := by
              nlinarith [Real.rpow_pos_of_pos hk_pos ((p - 1) / p)]
          _ ≤ (m : ℝ) ^ ((p - 1) / p) := hpow_m
      have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 24 * ε)).mp h1
      linarith
    have hlb := assouad_subdomain_lower_bound hcard hp1' hε0 hε_sm hδ hgt hL
    have hX_eq : (1 / (24 * ε)) ^ (p / (p - 1)) =
        (1 / 24 : ℝ) ^ (p / (p - 1)) * (1 / ε) ^ (p / (p - 1)) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      congr 1; field_simp
    linarith [show (1 / 50 : ℝ) * (1 / (24 * ε)) ^ (p / (p - 1)) =
        (1 / 50 : ℝ) * (1 / 24 : ℝ) ^ (p / (p - 1)) * (1 / ε) ^ (p / (p - 1)) by rw [hX_eq]; ring]
  · push Not at hε_sm
    have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
    have hlc := classicalLearner_lower_bound_regime3 hcard hp_enn hε0 hε_hi hδ hL
    have hprod_le : (1 / 24 : ℝ) ^ (p / (p - 1)) * (1 / ε) ^ (p / (p - 1)) ≤ 1 := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      refine Real.rpow_le_one (by positivity) ?_ (by positivity)
      rw [show (1 / 24 : ℝ) * (1 / ε) = 1 / (24 * ε) by ring, div_le_one (by positivity)]
      linarith
    have hε_sq : (16 : ℝ) ≤ ε ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hε0.le, Real.rpow_two]
      have hsq : ε ^ 2 ≤ (16 : ℝ)⁻¹ := by norm_num; nlinarith
      exact (le_inv_comm₀ (by norm_num : (0 : ℝ) < 16) (sq_pos_of_pos hε0)).mpr hsq
    calc (1 / 50 : ℝ) * (1 / 24 : ℝ) ^ (p / (p - 1)) * (1 / ε) ^ (p / (p - 1))
        = (1 / 50 : ℝ) * ((1 / 24 : ℝ) ^ (p / (p - 1)) * (1 / ε) ^ (p / (p - 1))) := by ring
      _ ≤ (1 / 50 : ℝ) * 1 := mul_le_mul_of_nonneg_left hprod_le (by norm_num)
      _ ≤ (1 / 200 : ℝ) * 16 := by norm_num
      _ ≤ (1 / 200 : ℝ) * ε ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hε_sq (by norm_num)
      _ ≤ N := hlc

/-- **Lemma 4** (Lower Bounds on Learning Sample Complexity, `main.tex:465-479`):
Matching minimax lower bounds for learning `n`-qubit Pauli distributions (`n ≥ 1`) in all three
regimes at constant failure probability `δ ≤ 1/3`. -/
theorem lemma_lower_bound_learning {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : δ ≤ 1 / 3) :
    (∀ {p : ℝ}, 1 ≤ p → p ≤ 2 →
      ∃ c : ℝ, 0 < c ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 24 →
        ε ≤ (4 : ℝ) ^ (-(n : ℝ) * (p - 1) / p) →
        ∀ {N : ℕ} {L : (Fin N → Fin n → Fin 4) → PMF (PMF (Fin n → Fin 4))},
          IsClassicalLearner L (ENNReal.ofReal p) ε δ →
          c * (4 : ℝ) ^ ((n : ℝ) * (2 - p) / p) * ε ^ (-2 : ℝ) ≤ N) ∧
    (∀ {p : ℝ}, 1 ≤ p → p ≤ 2 →
      ∃ c : ℝ, 0 < c ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 4 →
        (4 : ℝ) ^ (-(n : ℝ) * (p - 1) / p) ≤ ε →
        ∀ {N : ℕ} {L : (Fin N → Fin n → Fin 4) → PMF (PMF (Fin n → Fin 4))},
          IsClassicalLearner L (ENNReal.ofReal p) ε δ →
          c * (1 / ε) ^ (p / (p - 1)) ≤ N) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ {p : ℝ≥0∞}, (2 : ℝ≥0∞) ≤ p →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 4 →
        ∀ {N : ℕ} {L : (Fin N → Fin n → Fin 4) → PMF (PMF (Fin n → Fin 4))},
          IsClassicalLearner L p ε δ → c * ε ^ (-2 : ℝ) ≤ N) := by
  have hcard : 2 ≤ Fintype.card (Fin n → Fin 4) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have h4 : 4 ^ 1 ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have h4n : (Fintype.card (Fin n → Fin 4) : ℝ) = (4 : ℝ) ^ n := by simp [Fintype.card_fin]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp1 hp2
    refine ⟨if p = 1 then 1 / 120000 else
        min (1 / 120000 : ℝ) ((1 / 30000 : ℝ) * (1 / 24 : ℝ) ^ (p / (p - 1))), ?_, ?_⟩
    · split_ifs
      · norm_num
      · exact lt_min (by norm_num) (by positivity)
    · intro ε hε0 hε_hi hreg N L hL
      have hreg' : ε ≤ (Fintype.card (Fin n → Fin 4) : ℝ) ^ (-(p - 1) / p) := by
        rw [h4n, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
        convert hreg using 2; ring
      have hpow : (Fintype.card (Fin n → Fin 4) : ℝ) ^ ((2 - p) / p) =
          (4 : ℝ) ^ ((n : ℝ) * (2 - p) / p) := by
        rw [h4n, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
        congr 1; ring
      rw [← hpow]
      exact classicalLearner_lower_bound_regime1 hcard hp1 hp2 hε0 hε_hi hreg' hδ hL
  · intro p hp1 hp2
    refine ⟨(1 / 50 : ℝ) * (1 / 24 : ℝ) ^ (p / (p - 1)), by positivity, ?_⟩
    intro ε hε0 hε_hi hreg N L hL
    have hreg' : (Fintype.card (Fin n → Fin 4) : ℝ) ^ (-(p - 1) / p) ≤ ε := by
      rw [h4n, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      convert hreg using 2; ring
    exact classicalLearner_lower_bound_regime2 hcard hp1 hp2 hε0 hε_hi hreg' hδ hL
  · refine ⟨1 / 200, by norm_num, ?_⟩
    intro p hp ε hε0 hε_hi N L hL
    exact classicalLearner_lower_bound_regime3 hcard (le_trans (by norm_num) hp) hε0 hε_hi hδ hL

/-! ### Boundary counterexample for `ε → 1` when `2 ≤ p ≤ ∞` (`main.tex:212-223, 465-479`) -/

/-- **Counterexample at `ε → 1` (`main.tex:219, 474`)**: for every `n`, `2 ≤ p ≤ ∞`, and
`ε > √(1 - 4⁻ⁿ)` (so `ε ∈ (√(1 - 4⁻ⁿ), 1)` is nonempty for `n ≥ 1`), the `0`-query constant
estimator outputting `U_{4^n}` learns every `n`-qubit Pauli channel within `ℓ_p` error `ε` with
failure probability `0`. Thus any `Ω(ε⁻²)` lower bound requires keeping `ε` away from `1`. -/
theorem exists_zeroSample_pauliLearner_of_ge_sqrt_one_sub {n : ℕ}
    {p : ℝ≥0∞} (hp : (2 : ℝ≥0∞) ≤ p) {ε : ℝ}
    (hε : Real.sqrt (1 - (4 : ℝ) ^ (-(n : ℝ))) < ε) :
    ∃ (Ω : Type) (_ : Fintype Ω) (alg : AdaptiveQuantumAlgorithm n 0 Ω)
      (decode : Ω → PMF (Fin n → Fin 4)), IsPauliLearner alg decode p ε 0 := by
  rw [exists_pauliLearner_iff_exists_classicalLearner]
  refine ⟨fun _ => PMF.pure (uniformOfFintype (Fin n → Fin 4)),
    fun _ => by simp, (isClassicalLearner_iff _ _ _ _).mpr fun P => ?_⟩
  have hle : lpDist p (uniformOfFintype (Fin n → Fin 4)) P ≤ ε := by
    have h2 : lpDist 2 (uniformOfFintype (Fin n → Fin 4)) P ≤
        Real.sqrt (1 - (4 : ℝ) ^ (-(n : ℝ))) := by
      have hcard : (Fintype.card (Fin n → Fin 4) : ℝ) = (4 : ℝ) ^ n := by simp [Fintype.card_fin]
      have hsq : lpDist 2 (uniformOfFintype (Fin n → Fin 4)) P ^ 2 =
          (∑ i : Fin n → Fin 4, (P i).toReal ^ 2) - (4 : ℝ) ^ (-(n : ℝ)) := by
        rw [lpDist_two_sq]
        have hu : ∀ i : Fin n → Fin 4,
            (uniformOfFintype (Fin n → Fin 4) i).toReal = ((4 : ℝ) ^ n)⁻¹ := fun i => by
          rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard]
        simp_rw [hu]
        have hexp : ∀ i : Fin n → Fin 4,
            (((4 : ℝ) ^ n)⁻¹ - (P i).toReal) ^ 2 =
              (P i).toReal ^ 2 - 2 * ((4 : ℝ) ^ n)⁻¹ * (P i).toReal +
                (((4 : ℝ) ^ n)⁻¹) ^ 2 := fun _ => by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          sum_toReal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_natCast]
        have h4ne : (4 : ℝ) ^ n ≠ 0 := by positivity
        field_simp; ring
      have hsum_le1 : ∑ i : Fin n → Fin 4, (P i).toReal ^ 2 ≤ 1 := by
        calc ∑ i : Fin n → Fin 4, (P i).toReal ^ 2
            ≤ ∑ i : Fin n → Fin 4, (P i).toReal :=
              Finset.sum_le_sum fun i _ => by
                have h0 : 0 ≤ (P i).toReal := ENNReal.toReal_nonneg
                have h1 : (P i).toReal ≤ 1 := by
                  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one P i)
                nlinarith
          _ = 1 := sum_toReal P
      calc lpDist 2 (uniformOfFintype (Fin n → Fin 4)) P
          = Real.sqrt (lpDist 2 (uniformOfFintype (Fin n → Fin 4)) P ^ 2) :=
            (Real.sqrt_sq (lpDist_nonneg 2 _ _)).symm
        _ ≤ Real.sqrt (1 - (4 : ℝ) ^ (-(n : ℝ))) := Real.sqrt_le_sqrt (by linarith)
    exact (lpDist_anti (by norm_num : (1 : ℝ≥0∞) ≤ 2) hp _ _).trans (h2.trans hε.le)
  have hzero : ((iid P 0).bind fun _ =>
      PMF.pure (uniformOfFintype (Fin n → Fin 4))).toOuterMeasure
        {Phat | ε < lpDist p Phat P} = 0 := by
    rw [bind_toOuterMeasure_eq_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [PMF.toOuterMeasure_pure_apply]; simp [not_lt.mpr hle]
  rw [hzero, ENNReal.toReal_zero]

/-! ### Corollary 1: Tight bounds for Pauli channel learning (`main.tex:212-223`) -/

/-- **Corollary 1 (Regime 1, `main.tex:216`)**: For `1 ≤ p ≤ 2` and `ε ≤ 4^{-n(p-1)/p}`,
learning an `n`-qubit Pauli channel in `ℓ_p` distance with constant success probability `2/3`
requires `Θ_p(4^{n(2-p)/p} ε⁻²)` channel queries. -/
theorem corollary_tight_bound_learning_regime1 {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    (∀ {ε : ℝ}, 0 < ε → ε < 1 → ε ≤ (4 : ℝ) ^ (-(n : ℝ) * (p - 1) / p) →
      ∀ {M : ℕ}, 3 * (4 : ℝ) ^ ((n : ℝ) * (2 - p) / p) * ε ^ (-2 : ℝ) ≤ M →
        ∃ (Ω : Type) (_ : Fintype Ω) (alg : AdaptiveQuantumAlgorithm n M Ω)
          (decode : Ω → PMF (Fin n → Fin 4)),
          IsPauliLearner alg decode (ENNReal.ofReal p) ε (1 / 3)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 24 →
      ε ≤ (4 : ℝ) ^ (-(n : ℝ) * (p - 1) / p) →
      ∀ {M : ℕ} {Ω : Type} [Fintype Ω] (alg : AdaptiveQuantumAlgorithm n M Ω)
        (decode : Ω → PMF (Fin n → Fin 4)),
        IsPauliLearner alg decode (ENNReal.ofReal p) ε (1 / 3) →
        c * (4 : ℝ) ^ ((n : ℝ) * (2 - p) / p) * ε ^ (-2 : ℝ) ≤ M) := by
  refine ⟨fun hε0 hε1 hreg M hM => ?_, ?_⟩
  · have hpos4 : (0 : ℝ) < (4 : ℝ) ^ (-(n : ℝ) * (p - 1) / p) := by positivity
    obtain ⟨hMpos, hL⟩ :=
      (lemma_exact_upper_bound_learning n hε0 hε1 (by norm_num : (0 : ℝ) < 1 / 3)).1
        hp1 hp2 (by linarith) (by simpa using hM)
    exact (exists_pauliLearner_iff_exists_classicalLearner (ENNReal.ofReal p) _ (1 / 3)).mpr
      ⟨empiricalLearner M hMpos, fun _ => by simp [empiricalLearner], hL⟩
  · obtain ⟨c, hc_pos, hlb⟩ := (lemma_lower_bound_learning hn (le_refl (1 / 3 : ℝ))).1 hp1 hp2
    exact ⟨c, hc_pos, fun hε0 hε_hi hreg M Ω _ alg decode hL =>
      let ⟨_, _, hCL⟩ := (exists_pauliLearner_iff_exists_classicalLearner _ _ _).mp
        ⟨Ω, inferInstance, alg, decode, hL⟩
      hlb hε0 hε_hi hreg hCL⟩

/-- **Corollary 1 (Regime 2, `main.tex:217`)**: For `1 ≤ p ≤ 2` and
`4^{-n(p-1)/p} ≤ ε ≤ 2 · 4^{-n(p-1)/p}`, learning an `n`-qubit Pauli channel in `ℓ_p` distance
with constant success probability `2/3` requires `Θ_p(4^n)` channel queries. -/
theorem corollary_tight_bound_learning_regime2 {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    (∀ {ε : ℝ}, 0 < ε → ε < 1 →
      (4 : ℝ) ^ (-(n : ℝ) * (p - 1) / p) ≤ ε →
      ε ≤ 2 * (4 : ℝ) ^ (-(n : ℝ) * (p - 1) / p) →
      ∀ {M : ℕ}, 3 * (4 : ℝ) ^ n ≤ M →
        ∃ (Ω : Type) (_ : Fintype Ω) (alg : AdaptiveQuantumAlgorithm n M Ω)
          (decode : Ω → PMF (Fin n → Fin 4)),
          IsPauliLearner alg decode (ENNReal.ofReal p) ε (1 / 3)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 4 →
      (4 : ℝ) ^ (-(n : ℝ) * (p - 1) / p) ≤ ε →
      ε ≤ 2 * (4 : ℝ) ^ (-(n : ℝ) * (p - 1) / p) →
      ∀ {M : ℕ} {Ω : Type} [Fintype Ω] (alg : AdaptiveQuantumAlgorithm n M Ω)
        (decode : Ω → PMF (Fin n → Fin 4)),
        IsPauliLearner alg decode (ENNReal.ofReal p) ε (1 / 3) →
        c * (4 : ℝ) ^ n ≤ M) := by
  have hp_pos : 0 < p := by linarith
  refine ⟨?_, ?_⟩
  · intro ε hε0 hε1 hlo hhi M hM
    have hM' : (1 / (1 / 3 : ℝ)) * (4 : ℝ) ^ ((n : ℝ) * (2 - p) / p) * ε ^ (-2 : ℝ) ≤ M := by
      have hε_neg : ε ^ (-2 : ℝ) ≤ (4 : ℝ) ^ (2 * (n : ℝ) * (p - 1) / p) := by
        rw [Real.rpow_neg hε0.le, Real.rpow_two]
        have hpos4 : (0 : ℝ) < (4 : ℝ) ^ (-(n : ℝ) * (p - 1) / p) := by positivity
        have hsq : (4 : ℝ) ^ (-(2 * (n : ℝ) * (p - 1) / p)) ≤ ε ^ 2 := by
          calc (4 : ℝ) ^ (-(2 * (n : ℝ) * (p - 1) / p))
              = ((4 : ℝ) ^ (-(n : ℝ) * (p - 1) / p)) ^ 2 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
                congr 1; push_cast; ring
            _ ≤ ε ^ 2 := sq_le_sq' (by linarith) hlo
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)] at hsq
        exact (inv_le_comm₀ (by positivity) (sq_pos_of_pos hε0)).mp hsq
      have hprod : (4 : ℝ) ^ ((n : ℝ) * (2 - p) / p) * (4 : ℝ) ^ (2 * (n : ℝ) * (p - 1) / p) =
          (4 : ℝ) ^ n := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4),
          show (n : ℝ) * (2 - p) / p + 2 * (n : ℝ) * (p - 1) / p = (n : ℝ) by field_simp; ring,
          Real.rpow_natCast]
      calc (1 / (1 / 3 : ℝ)) * (4 : ℝ) ^ ((n : ℝ) * (2 - p) / p) * ε ^ (-2 : ℝ)
          = 3 * ((4 : ℝ) ^ ((n : ℝ) * (2 - p) / p) * ε ^ (-2 : ℝ)) := by ring
        _ ≤ 3 * ((4 : ℝ) ^ ((n : ℝ) * (2 - p) / p) *
              (4 : ℝ) ^ (2 * (n : ℝ) * (p - 1) / p)) := by gcongr
        _ = 3 * (4 : ℝ) ^ n := by rw [hprod]
        _ ≤ M := hM
    obtain ⟨hMpos, hL⟩ :=
      (lemma_exact_upper_bound_learning n hε0 hε1 (by norm_num : (0 : ℝ) < 1 / 3)).1
        hp1 hp2 hhi hM'
    exact (exists_pauliLearner_iff_exists_classicalLearner (ENNReal.ofReal p) ε (1 / 3)).mpr
      ⟨empiricalLearner M hMpos, fun _ => by simp [empiricalLearner], hL⟩
  · obtain ⟨c, hc_pos, hlb⟩ := (lemma_lower_bound_learning hn (le_refl (1 / 3 : ℝ))).2.1 hp1 hp2
    refine ⟨c * (1 / 2 : ℝ) ^ (p / (p - 1)), by positivity, ?_⟩
    intro ε hε0 hε_hi hlo hhi M Ω _ alg decode hL
    have hp1' : 1 < p := by
      by_contra hle
      have hpeq : p = 1 := le_antisymm (not_lt.mp hle) hp1
      subst hpeq
      simp only [sub_self, mul_zero, zero_div, Real.rpow_zero] at hlo
      linarith
    have hpm1 : 0 < p - 1 := by linarith
    obtain ⟨L, _, hCL⟩ :=
      (exists_pauliLearner_iff_exists_classicalLearner (ENNReal.ofReal p) ε (1 / 3)).mp
        ⟨Ω, inferInstance, alg, decode, hL⟩
    have h1 := hlb hε0 hε_hi hlo hCL
    have hinv : (1 / 2 : ℝ) * (4 : ℝ) ^ ((n : ℝ) * (p - 1) / p) ≤ 1 / ε := by
      have hdiv : (4 : ℝ) ^ (-(n : ℝ) * (p - 1) / p) =
          ((4 : ℝ) ^ ((n : ℝ) * (p - 1) / p))⁻¹ := by
        rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]; congr 1; ring
      rw [hdiv] at hhi
      have hpos4 : (0 : ℝ) < (4 : ℝ) ^ ((n : ℝ) * (p - 1) / p) := by positivity
      have hle' : ε * (4 : ℝ) ^ ((n : ℝ) * (p - 1) / p) ≤ 2 := by
        have := mul_le_mul_of_nonneg_right hhi hpos4.le
        simpa [mul_assoc, inv_mul_cancel₀ hpos4.ne'] using this
      rw [le_div_iff₀ hε0]
      linarith
    have hpow : (1 / 2 : ℝ) ^ (p / (p - 1)) * (4 : ℝ) ^ n ≤ (1 / ε) ^ (p / (p - 1)) := by
      calc (1 / 2 : ℝ) ^ (p / (p - 1)) * (4 : ℝ) ^ n
          = (1 / 2 : ℝ) ^ (p / (p - 1)) *
              ((4 : ℝ) ^ ((n : ℝ) * (p - 1) / p)) ^ (p / (p - 1)) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
              show (n : ℝ) * (p - 1) / p * (p / (p - 1)) = (n : ℝ) by field_simp,
              Real.rpow_natCast]
        _ = ((1 / 2 : ℝ) * (4 : ℝ) ^ ((n : ℝ) * (p - 1) / p)) ^ (p / (p - 1)) :=
            (Real.mul_rpow (by norm_num) (by positivity)).symm
        _ ≤ (1 / ε) ^ (p / (p - 1)) := Real.rpow_le_rpow (by positivity) hinv (by positivity)
    calc c * (1 / 2 : ℝ) ^ (p / (p - 1)) * (4 : ℝ) ^ n
        = c * ((1 / 2 : ℝ) ^ (p / (p - 1)) * (4 : ℝ) ^ n) := by ring
      _ ≤ c * (1 / ε) ^ (p / (p - 1)) := mul_le_mul_of_nonneg_left hpow hc_pos.le
      _ ≤ M := h1

/-- **Corollary 1 (Regime 3, `main.tex:218`)**: For `1 ≤ p ≤ 2` and `ε ≥ 2 · 4^{-n(p-1)/p}`,
learning an `n`-qubit Pauli channel in `ℓ_p` distance with constant success probability `2/3`
requires `Θ_p((1 / ε)^{p/(p-1)})` channel queries. -/
theorem corollary_tight_bound_learning_regime3 {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    (∀ {ε : ℝ}, 0 < ε → ε < 1 → 2 * (4 : ℝ) ^ (-(n : ℝ) * (p - 1) / p) ≤ ε →
      ∀ {M : ℕ}, (3 / 4 : ℝ) * (2 / ε) ^ (p / (p - 1)) ≤ M →
        ∃ (Ω : Type) (_ : Fintype Ω) (alg : AdaptiveQuantumAlgorithm n M Ω)
          (decode : Ω → PMF (Fin n → Fin 4)),
          IsPauliLearner alg decode (ENNReal.ofReal p) ε (1 / 3)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 4 →
      2 * (4 : ℝ) ^ (-(n : ℝ) * (p - 1) / p) ≤ ε →
      ∀ {M : ℕ} {Ω : Type} [Fintype Ω] (alg : AdaptiveQuantumAlgorithm n M Ω)
        (decode : Ω → PMF (Fin n → Fin 4)),
        IsPauliLearner alg decode (ENNReal.ofReal p) ε (1 / 3) →
        c * (1 / ε) ^ (p / (p - 1)) ≤ M) := by
  refine ⟨fun hε0 hε1 hreg M hM => ?_, ?_⟩
  · obtain ⟨hMpos, hL⟩ :=
      (lemma_exact_upper_bound_learning n hε0 hε1 (by norm_num : (0 : ℝ) < 1 / 3)).2.1
        hp1 hp2 hreg (by convert hM using 1; ring)
    exact (exists_pauliLearner_iff_exists_classicalLearner (ENNReal.ofReal p) _ (1 / 3)).mpr
      ⟨empiricalLearner M hMpos, fun _ => by simp [empiricalLearner], hL⟩
  · obtain ⟨c, hc_pos, hlb⟩ := (lemma_lower_bound_learning hn (le_refl (1 / 3 : ℝ))).2.1 hp1 hp2
    refine ⟨c, hc_pos, fun hε0 hε_hi hreg M Ω _ alg decode hL => ?_⟩
    obtain ⟨_, _, hCL⟩ := (exists_pauliLearner_iff_exists_classicalLearner _ _ _).mp
      ⟨Ω, inferInstance, alg, decode, hL⟩
    have hpos4 : (0 : ℝ) < (4 : ℝ) ^ (-(n : ℝ) * (p - 1) / p) := by positivity
    exact hlb hε0 hε_hi (by linarith) hCL

/-- **Corollary 1 (Regime 4, `main.tex:219`)**: For `2 ≤ p ≤ ∞`, learning an `n`-qubit Pauli
channel in `ℓ_p` distance with constant success probability `2/3` requires `Θ(ε⁻²)` channel
queries. -/
theorem corollary_tight_bound_learning_regime4 {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ≥0∞} (hp : (2 : ℝ≥0∞) ≤ p) :
    (∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∀ {M : ℕ}, 3 * ε ^ (-2 : ℝ) ≤ M →
        ∃ (Ω : Type) (_ : Fintype Ω) (alg : AdaptiveQuantumAlgorithm n M Ω)
          (decode : Ω → PMF (Fin n → Fin 4)),
          IsPauliLearner alg decode p ε (1 / 3)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 4 →
      ∀ {M : ℕ} {Ω : Type} [Fintype Ω] (alg : AdaptiveQuantumAlgorithm n M Ω)
        (decode : Ω → PMF (Fin n → Fin 4)),
        IsPauliLearner alg decode p ε (1 / 3) → c * ε ^ (-2 : ℝ) ≤ M) := by
  refine ⟨fun hε0 hε1 M hM => ?_, ?_⟩
  · obtain ⟨hMpos, hL⟩ :=
      (lemma_exact_upper_bound_learning n hε0 hε1 (by norm_num : (0 : ℝ) < 1 / 3)).2.2
        hp (by simpa using hM)
    exact (exists_pauliLearner_iff_exists_classicalLearner p _ (1 / 3)).mpr
      ⟨empiricalLearner M hMpos, fun _ => by simp [empiricalLearner], hL⟩
  · obtain ⟨c, hc_pos, hlb⟩ := (lemma_lower_bound_learning hn (le_refl (1 / 3 : ℝ))).2.2
    exact ⟨c, hc_pos, fun hε0 hε_hi M Ω _ alg decode hL =>
      let ⟨_, _, hCL⟩ := (exists_pauliLearner_iff_exists_classicalLearner _ _ _).mp
        ⟨Ω, inferInstance, alg, decode, hL⟩
      hlb hp hε0 hε_hi hCL⟩

end

end Papers.arxiv_2403_09033
