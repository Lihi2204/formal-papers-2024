/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Vilkas, "Left-continuous random walk
   on $\mathbb{Z}$ and the parity of its hitting times", arXiv:2407.06903,
   https://arxiv.org/abs/2407.06903, DOI: https://doi.org/10.1007/s10959-025-01440-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2407_06903.Basic

import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

/-!
# Parity Splitting for Left-Continuous Random Walks (`arXiv:2407.06903`)

Parity-splitting identities for binomial random variables and exact even/odd hitting-time
probabilities of `-1` for left-continuous random walks on `ℤ` started at level `k ≥ -1`,
formalizing the hitting-parity decomposition in Timo Vilkas,
*Left-continuous random walk on $\mathbb{Z}$ and the parity of its hitting times*
(`left-continuous_RW.tex`, lines 230--245, `arXiv:2407.06903`).

## Main declarations

* Even/odd binomial weight and probability identities:
  `even_binomial_sum`, `odd_binomial_sum`, `binomial_even_prob`, `binomial_odd_prob`,
  `hasLaw_binomial_even_prob`, `hasLaw_binomial_odd_prob`.
* Exact even/odd hitting probabilities of `-1` under the canonical path law `walkLaw`:
  `walkLaw_neg_one_isEvenTime_hittingNegOne`, `walkLaw_neg_one_isOddTime_hittingNegOne`,
  `walkLaw_isEvenTime_hittingNegOne`, `walkLaw_isOddTime_hittingNegOne`.
* Unconditioned and conditioned process hitting-parity formulas for `walkFrom`:
  `isEvenTime_hittingNegOne_walkFrom`, `isOddTime_hittingNegOne_walkFrom`,
  `cond_isEvenTime_hittingNegOne_walkFrom`, `cond_isOddTime_hittingNegOne_walkFrom`.

## Source correspondence

* Proof of Theorem `\label{skipfree}` (`left-continuous_RW.tex`, lines 230--245):
  `even_binomial_sum`, `odd_binomial_sum`, `binomial_even_prob`, `binomial_odd_prob`,
  `hasLaw_binomial_even_prob`, `hasLaw_binomial_odd_prob`,
  `walkLaw_isEvenTime_hittingNegOne`, `walkLaw_isOddTime_hittingNegOne`,
  `isEvenTime_hittingNegOne_walkFrom`, `isOddTime_hittingNegOne_walkFrom`,
  `cond_isEvenTime_hittingNegOne_walkFrom`, `cond_isOddTime_hittingNegOne_walkFrom`.
-/

public section

namespace Papers.arxiv_2407_06903

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal ProbabilityTheory

section BinomialParity

private lemma binomial_sum_eq_one (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) = 1 := by
  calc
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)
      = ∑ k ∈ Finset.range (n + 1), p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ = (p + (1 - p)) ^ n := (add_pow p (1 - p) n).symm
    _ = 1 := by simp

private lemma alternating_binomial_sum (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) =
      (1 - 2 * p) ^ n := by
  calc
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k))
      = ∑ k ∈ Finset.range (n + 1), (-p) ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [neg_pow]
        ring
    _ = (-p + (1 - p)) ^ n := (add_pow (-p) (1 - p) n).symm
    _ = (1 - 2 * p) ^ n := by ring_nf

private lemma even_add_odd_binomial_sum (n : ℕ) (p : ℝ) :
    (∑ k ∈ (Finset.range (n + 1)).filter Even,
        (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) +
      (∑ k ∈ (Finset.range (n + 1)).filter Odd,
        (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) = 1 := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Even
    (fun k ↦ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k))
  have hodd : (Finset.range (n + 1)).filter (fun k ↦ ¬ Even k) =
      (Finset.range (n + 1)).filter Odd := by
    ext k
    simp [Nat.not_even_iff_odd]
  rw [hodd] at hsplit
  exact hsplit.trans (binomial_sum_eq_one n p)

private lemma even_sub_odd_binomial_sum (n : ℕ) (p : ℝ) :
    (∑ k ∈ (Finset.range (n + 1)).filter Even,
        (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) -
      (∑ k ∈ (Finset.range (n + 1)).filter Odd,
        (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) = (1 - 2 * p) ^ n := by
  let w : ℕ → ℝ := fun k ↦ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Even
    (fun k ↦ (-1 : ℝ) ^ k * w k)
  have heven : ∑ k ∈ (Finset.range (n + 1)).filter Even, (-1 : ℝ) ^ k * w k =
      ∑ k ∈ (Finset.range (n + 1)).filter Even, w k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [(Finset.mem_filter.1 hk).2.neg_one_pow, one_mul]
  have hodd : ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ ¬ Even k), (-1 : ℝ) ^ k * w k =
      -∑ k ∈ (Finset.range (n + 1)).filter Odd, w k := by
    have hfilt : (Finset.range (n + 1)).filter (fun k ↦ ¬ Even k) =
        (Finset.range (n + 1)).filter Odd := by
      ext k
      simp [Nat.not_even_iff_odd]
    rw [hfilt, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [(Finset.mem_filter.1 hk).2.neg_one_pow, neg_one_mul]
  rw [heven, hodd] at hsplit
  linarith [alternating_binomial_sum n p]

/-- Sum of the even-index binomial weights `C(n, k) * p ^ k * (1 - p) ^ (n - k)` over
`k ∈ {0, ..., n}` equals `(1 + (1 - 2 * p) ^ n) / 2`. -/
theorem even_binomial_sum (n : ℕ) (p : ℝ) :
    ∑ k ∈ (Finset.range (n + 1)).filter Even,
        (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) =
      (1 + (1 - 2 * p) ^ n) / 2 := by
  linarith [even_add_odd_binomial_sum n p, even_sub_odd_binomial_sum n p]

/-- Sum of the odd-index binomial weights `C(n, k) * p ^ k * (1 - p) ^ (n - k)` over
`k ∈ {0, ..., n}` equals `(1 - (1 - 2 * p) ^ n) / 2`. -/
theorem odd_binomial_sum (n : ℕ) (p : ℝ) :
    ∑ k ∈ (Finset.range (n + 1)).filter Odd,
        (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) =
      (1 - (1 - 2 * p) ^ n) / 2 := by
  linarith [even_add_odd_binomial_sum n p, even_sub_odd_binomial_sum n p]

private lemma binomial_real_pred (n : ℕ) (p : unitInterval) (P : ℕ → Prop) [DecidablePred P] :
    (ProbabilityTheory.binomial n p).real {k : ℕ | P k} =
      ∑ k ∈ (Finset.range (n + 1)).filter P,
        (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
  rw [measureReal_def, ProbabilityTheory.binomial_eq_sum_dirac n p]
  simp only [sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply, Set.mem_ofPred_eq,
    Pi.one_apply, mul_ite, mul_one, mul_zero]
  rw [ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp), ← n.range_succ_eq_Iic,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_ofReal ProbabilityTheory.binomial_nonneg
  · rfl

/-- For `Y ~ Bin(n, p)`, the probability that `Y` is even is `(1 + (1 - 2 * p) ^ n) / 2`. -/
theorem binomial_even_prob (n : ℕ) (p : unitInterval) :
    (ProbabilityTheory.binomial n p).real {k : ℕ | Even k} =
      (1 + (1 - 2 * (p : ℝ)) ^ n) / 2 := by
  classical
  rw [binomial_real_pred n p Even, even_binomial_sum]

/-- For `Y ~ Bin(n, p)`, the probability that `Y` is odd is `(1 - (1 - 2 * p) ^ n) / 2`. -/
theorem binomial_odd_prob (n : ℕ) (p : unitInterval) :
    (ProbabilityTheory.binomial n p).real {k : ℕ | Odd k} =
      (1 - (1 - 2 * (p : ℝ)) ^ n) / 2 := by
  classical
  rw [binomial_real_pred n p Odd, odd_binomial_sum]

/-- If `Y : Ω → ℕ` has law `Bin(n, p)` under `P`, then
`P(Y is even) = (1 + (1 - 2 * p) ^ n) / 2`. -/
theorem hasLaw_binomial_even_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℕ} {n : ℕ} {p : unitInterval} (hY : HasLaw Y (ProbabilityTheory.binomial n p) P) :
    P.real {ω | Even (Y ω)} = (1 + (1 - 2 * (p : ℝ)) ^ n) / 2 := by
  have hpre : {ω | Even (Y ω)} = Y ⁻¹' {k : ℕ | Even k} := rfl
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hY.aemeasurable MeasurableSet.of_discrete,
    hY.map_eq, binomial_even_prob]

/-- If `Y : Ω → ℕ` has law `Bin(n, p)` under `P`, then
`P(Y is odd) = (1 - (1 - 2 * p) ^ n) / 2`. -/
theorem hasLaw_binomial_odd_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℕ} {n : ℕ} {p : unitInterval} (hY : HasLaw Y (ProbabilityTheory.binomial n p) P) :
    P.real {ω | Odd (Y ω)} = (1 - (1 - 2 * (p : ℝ)) ^ n) / 2 := by
  have hpre : {ω | Odd (Y ω)} = Y ⁻¹' {k : ℕ | Odd k} := rfl
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hY.aemeasurable MeasurableSet.of_discrete,
    hY.map_eq, binomial_odd_prob]

end BinomialParity

section WalkLawParity

private lemma hittingAfter_congr {Ω₁ Ω₂ : Type*} {u₁ : ℕ → Ω₁ → ℤ} {u₂ : ℕ → Ω₂ → ℤ}
    {s : Set ℤ} {m : ℕ} {ω₁ : Ω₁} {ω₂ : Ω₂} (h : ∀ j, u₁ j ω₁ = u₂ j ω₂) :
    hittingAfter u₁ s m ω₁ = hittingAfter u₂ s m ω₂ := by
  classical
  simp only [hittingAfter_def, h]

private lemma measurableSet_withTop_isEvenTime : MeasurableSet {t : WithTop ℕ | IsEvenTime t} :=
  MeasurableSet.of_discrete

private lemma measurableSet_withTop_isOddTime : MeasurableSet {t : WithTop ℕ | IsOddTime t} :=
  MeasurableSet.of_discrete

private lemma isEvenTime_subset_ne_top {α : Type*} (f : α → WithTop ℕ) :
    {x | IsEvenTime (f x)} ⊆ {x | f x ≠ ⊤} := by
  intro x hx htop
  simp only [Set.mem_ofPred_eq] at hx htop
  rw [htop, isEvenTime_top] at hx
  exact hx

private lemma isOddTime_subset_ne_top {α : Type*} (f : α → WithTop ℕ) :
    {x | IsOddTime (f x)} ⊆ {x | f x ≠ ⊤} := by
  intro x hx htop
  simp only [Set.mem_ofPred_eq] at hx htop
  rw [htop, isOddTime_top] at hx
  exact hx

private lemma disjoint_isEvenTime_isOddTime {α : Type*} (f : α → WithTop ℕ) :
    Disjoint {x | IsEvenTime (f x)} {x | IsOddTime (f x)} := by
  refine Set.disjoint_left.2 fun x he ho ↦ ?_
  simp only [Set.mem_ofPred_eq] at he ho
  obtain ⟨n, hn, hfn⟩ := isEvenTime_iff_exists.1 he
  rw [hfn, isOddTime_coe] at ho
  exact Nat.not_even_iff_odd.2 ho hn

private lemma isEvenTime_union_isOddTime_eq_ne_top {α : Type*} (f : α → WithTop ℕ) :
    {x | IsEvenTime (f x)} ∪ {x | IsOddTime (f x)} = {x | f x ≠ ⊤} := by
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (he | ho)
    · exact isEvenTime_subset_ne_top f he
    · exact isOddTime_subset_ne_top f ho
  · intro hne
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hne
    rcases Nat.even_or_odd n with he | ho
    · exact Or.inl (by rw [← hn]; simp [he])
    · exact Or.inr (by rw [← hn]; simp [ho])

private lemma measurableSet_coord_isEvenTime :
    MeasurableSet {w : ℕ → ℤ | IsEvenTime (hittingNegOne (fun n x ↦ x n) w)} :=
  measurableSet_withTop_isEvenTime.preimage
    (measurable_hittingNegOne fun n ↦ measurable_pi_apply n)

private lemma measurableSet_coord_isOddTime :
    MeasurableSet {w : ℕ → ℤ | IsOddTime (hittingNegOne (fun n x ↦ x n) w)} :=
  measurableSet_withTop_isOddTime.preimage
    (measurable_hittingNegOne fun n ↦ measurable_pi_apply n)

private lemma measurableSet_coord_ne_top :
    MeasurableSet {w : ℕ → ℤ | hittingNegOne (fun n x ↦ x n) w ≠ ⊤} :=
  (measurableSet_singleton ⊤).compl.preimage
    (measurable_hittingNegOne fun n ↦ measurable_pi_apply n)

private lemma walkLaw_neg_one_hittingNegOne_eq_zero (μ : Measure ℤ) [IsProbabilityMeasure μ] :
    ∀ᵐ w ∂walkLaw μ (-1 : ℤ),
      hittingNegOne (fun n x ↦ x n) w = ((0 : ℕ) : WithTop ℕ) := by
  filter_upwards [walkLaw_ae_apply_zero μ (-1 : ℤ)] with w hw0
  have hle : hittingNegOne (fun n x ↦ x n) w ≤ (0 : WithTop ℕ) := by
    rw [hittingNegOne_def, ← WithTop.coe_zero]
    exact hittingAfter_le_of_mem (Nat.zero_le 0) (by simp [hw0])
  exact le_antisymm hle bot_le

/-- Starting at `-1`, the hitting time of `-1` is `0` (even) almost surely, so its even-time
probability is `1`. -/
theorem walkLaw_neg_one_isEvenTime_hittingNegOne (μ : Measure ℤ) [IsProbabilityMeasure μ] :
    (walkLaw μ (-1 : ℤ)).real
        {w : ℕ → ℤ | IsEvenTime (hittingNegOne (fun n x ↦ x n) w)} = 1 := by
  have hae : {w : ℕ → ℤ | IsEvenTime (hittingNegOne (fun n x ↦ x n) w)} =ᵐ[walkLaw μ (-1 : ℤ)]
      (Set.univ : Set (ℕ → ℤ)) := by
    filter_upwards [walkLaw_neg_one_hittingNegOne_eq_zero μ] with w h0
    simp only [Set.mem_univ]
    rw [h0, isEvenTime_coe]
    simp
  rw [measureReal_congr hae, probReal_univ]

/-- Starting at `-1`, the hitting time of `-1` is `0` (even) almost surely, so its odd-time
probability is `0`. -/
theorem walkLaw_neg_one_isOddTime_hittingNegOne (μ : Measure ℤ) [IsProbabilityMeasure μ] :
    (walkLaw μ (-1 : ℤ)).real
        {w : ℕ → ℤ | IsOddTime (hittingNegOne (fun n x ↦ x n) w)} = 0 := by
  have hae : {w : ℕ → ℤ | IsOddTime (hittingNegOne (fun n x ↦ x n) w)} =ᵐ[walkLaw μ (-1 : ℤ)]
      (∅ : Set (ℕ → ℤ)) := by
    filter_upwards [walkLaw_neg_one_hittingNegOne_eq_zero μ] with w h0
    simp only [Set.mem_empty_iff_false]
    rw [h0, isOddTime_coe]
    simp
  rw [measureReal_congr hae, measureReal_empty]

private lemma walkLaw_zero_parity (μ : Measure ℤ) [IsProbabilityMeasure μ] :
    (walkLaw μ 0).real {w : ℕ → ℤ | IsEvenTime (hittingNegOne (fun n x ↦ x n) w)} =
        rhoProb (walkLaw μ 0) (fun n x ↦ x n) *
          (1 - rhoOddProb (walkLaw μ 0) (fun n x ↦ x n)) ∧
      (walkLaw μ 0).real {w : ℕ → ℤ | IsOddTime (hittingNegOne (fun n x ↦ x n) w)} =
        rhoProb (walkLaw μ 0) (fun n x ↦ x n) *
          rhoOddProb (walkLaw μ 0) (fun n x ↦ x n) := by
  let F : Set (ℕ → ℤ) := {w | hittingNegOne (fun n x ↦ x n) w ≠ ⊤}
  let E : Set (ℕ → ℤ) := {w | IsEvenTime (hittingNegOne (fun n x ↦ x n) w)}
  let O : Set (ℕ → ℤ) := {w | IsOddTime (hittingNegOne (fun n x ↦ x n) w)}
  have hmul := ProbabilityTheory.cond_mul_eq_inter measurableSet_coord_ne_top O (walkLaw μ 0)
  have hFO : F ∩ O = O := Set.inter_eq_right.2 (isOddTime_subset_ne_top _)
  rw [hFO] at hmul
  have hO_real : (walkLaw μ 0).real O =
      rhoProb (walkLaw μ 0) (fun n x ↦ x n) * rhoOddProb (walkLaw μ 0) (fun n x ↦ x n) := by
    have hto := congrArg ENNReal.toReal hmul
    rw [ENNReal.toReal_mul] at hto
    rw [rhoProb_def, rhoOddProb_def, mul_comm]
    simpa only [measureReal_def] using hto.symm
  have hF_union : F = E ∪ O := (isEvenTime_union_isOddTime_eq_ne_top _).symm
  have hF_eq : (walkLaw μ 0).real F = (walkLaw μ 0).real E + (walkLaw μ 0).real O := by
    rw [hF_union]
    exact measureReal_union (disjoint_isEvenTime_isOddTime _) measurableSet_coord_isOddTime
  have hρ_eq : rhoProb (walkLaw μ 0) (fun n x ↦ x n) =
      (walkLaw μ 0).real E + (walkLaw μ 0).real O := by
    rw [rhoProb_def]
    exact hF_eq
  refine ⟨?_, hO_real⟩
  linarith

private lemma walkLaw_succ_inter_stoppedValue_shift (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (k : ℕ) {A : Set (ℕ → ℤ)}
    (hA : MeasurableSet[(isStoppingTime_hittingAfter_singleton_piLE (k : ℤ) 0).measurableSpace] A)
    {B : Set (ℕ → ℤ)} (hB : MeasurableSet B) :
    let τ := hittingAfter (fun n (w : ℕ → ℤ) ↦ w n) {(k : ℤ)} 0
    (walkLaw μ ((k : ℤ) + 1)).real
        (A ∩ {w | τ w ≠ ⊤} ∩ stoppedValue (fun n ↦ (shift ℤ)^[n]) τ ⁻¹' B) =
      (walkLaw μ ((k : ℤ) + 1)).real (A ∩ {w | τ w ≠ ⊤}) * (walkLaw μ (k : ℤ)).real B := by
  intro τ
  let hτ := isStoppingTime_hittingAfter_singleton_piLE (k : ℤ) 0
  have hy : ∀ w ∈ A ∩ {w | τ w ≠ ⊤}, stoppedValue (fun n w ↦ w n) τ w = (k : ℤ) := by
    intro w hw
    have hne : τ w ≠ ⊤ := hw.2
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hne
    rw [stoppedValue_of_eq hm.symm]
    have hmem : w (τ w).untopA ∈ ({(k : ℤ)} : Set ℤ) := hittingAfter_mem_set_of_ne_top hne
    have huntop : (τ w).untopA = m := by rw [← hm]; rfl
    rwa [huntop, Set.mem_singleton_iff] at hmem
  have hsm := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul
    (Measure.dirac ((k : ℤ) + 1)) (Measure.additiveWalk μ) hτ hA hy
  rw [← walkLaw_def μ ((k : ℤ) + 1), ← walkLaw_def μ (k : ℤ)] at hsm
  have hθ : Measurable (stoppedValue (fun n ↦ (shift ℤ)^[n]) τ) :=
    measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hτ.measurable'
  have hS : MeasurableSet (A ∩ {w | τ w ≠ ⊤}) :=
    (hτ.measurableSpace_le _ hA).inter ((measurableSet_singleton ⊤).preimage hτ.measurable').compl
  have hev := congrArg (fun ν : Measure (ℕ → ℤ) ↦ (ν B).toReal) hsm
  rw [Measure.map_apply hθ hB, Measure.restrict_apply' hS, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul] at hev
  rw [Set.inter_comm (A ∩ {w | τ w ≠ ⊤}) (stoppedValue (fun n ↦ (shift ℤ)^[n]) τ ⁻¹' B)]
  simpa only [measureReal_def] using hev

private lemma walkLaw_succ_hitting_sub_one (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (k : ℕ) {s : Set (WithTop ℕ)} (hs : MeasurableSet s) :
    let τ := hittingAfter (fun n (w : ℕ → ℤ) ↦ w n) {(k : ℤ)} 0
    (walkLaw μ ((k : ℤ) + 1)).real (τ ⁻¹' s) =
      (walkLaw μ 0).real ((hittingNegOne (fun n x ↦ x n)) ⁻¹' s) := by
  intro τ
  let φ : (ℕ → ℤ) → (ℕ → ℤ) := fun w n ↦ w n + ((k : ℤ) + 1)
  have hφ : Measurable φ := Measurable.of_eval fun n ↦ (measurable_pi_apply n).add_const _
  have hmap : (walkLaw μ 0).map φ = walkLaw μ ((k : ℤ) + 1) := by
    simpa [φ] using walkLaw_map_add μ 0 ((k : ℤ) + 1)
  have hτ_comp : ∀ w : ℕ → ℤ, τ (φ w) = hittingNegOne (fun n x ↦ x n) w := by
    intro w
    have hk : (-1 : ℤ) + ((k : ℤ) + 1) = (k : ℤ) := by ring
    have hshift := hittingAfter_add_const_singleton (fun n (x : ℕ → ℤ) ↦ x n)
      (-1 : ℤ) ((k : ℤ) + 1) 0 w
    rw [hk] at hshift
    rw [hittingNegOne_def]
    exact (hittingAfter_congr fun j ↦ rfl).trans hshift
  have hpre : φ ⁻¹' (τ ⁻¹' s) = (hittingNegOne (fun n x ↦ x n)) ⁻¹' s := by
    ext w
    simp [hτ_comp w]
  have hτm : Measurable τ := (isStoppingTime_hittingAfter_singleton_piLE (k : ℤ) 0).measurable'
  rw [← hmap, map_measureReal_apply hφ (hs.preimage hτm), hpre]

private lemma walkLaw_succ_even_odd_decomp {μ : Measure ℤ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, (-1 : ℤ) ≤ x) (k : ℕ) :
    (walkLaw μ ((k : ℤ) + 1)).real {w : ℕ → ℤ | IsEvenTime (hittingNegOne (fun n x ↦ x n) w)} =
      (walkLaw μ 0).real {w : ℕ → ℤ | IsEvenTime (hittingNegOne (fun n x ↦ x n) w)} *
          (walkLaw μ (k : ℤ)).real {w : ℕ → ℤ | IsEvenTime (hittingNegOne (fun n x ↦ x n) w)} +
        (walkLaw μ 0).real {w : ℕ → ℤ | IsOddTime (hittingNegOne (fun n x ↦ x n) w)} *
          (walkLaw μ (k : ℤ)).real {w : ℕ → ℤ | IsOddTime (hittingNegOne (fun n x ↦ x n) w)} ∧
    (walkLaw μ ((k : ℤ) + 1)).real {w : ℕ → ℤ | IsOddTime (hittingNegOne (fun n x ↦ x n) w)} =
      (walkLaw μ 0).real {w : ℕ → ℤ | IsOddTime (hittingNegOne (fun n x ↦ x n) w)} *
          (walkLaw μ (k : ℤ)).real {w : ℕ → ℤ | IsEvenTime (hittingNegOne (fun n x ↦ x n) w)} +
        (walkLaw μ 0).real {w : ℕ → ℤ | IsEvenTime (hittingNegOne (fun n x ↦ x n) w)} *
          (walkLaw μ (k : ℤ)).real {w : ℕ → ℤ | IsOddTime (hittingNegOne (fun n x ↦ x n) w)} := by
  let τ := hittingAfter (fun n (w : ℕ → ℤ) ↦ w n) {(k : ℤ)} 0
  let θ := stoppedValue (fun n ↦ (shift ℤ)^[n]) τ
  let hτ := isStoppingTime_hittingAfter_singleton_piLE (k : ℤ) 0
  let A_even : Set (ℕ → ℤ) := {w | IsEvenTime (τ w)}
  let A_odd : Set (ℕ → ℤ) := {w | IsOddTime (τ w)}
  let E : Set (ℕ → ℤ) := {w | IsEvenTime (hittingNegOne (fun n x ↦ x n) w)}
  let O : Set (ℕ → ℤ) := {w | IsOddTime (hittingNegOne (fun n x ↦ x n) w)}
  have hAe_eq : A_even ∩ {w | τ w ≠ ⊤} = A_even :=
    Set.inter_eq_left.2 (isEvenTime_subset_ne_top τ)
  have hAo_eq : A_odd ∩ {w | τ w ≠ ⊤} = A_odd :=
    Set.inter_eq_left.2 (isOddTime_subset_ne_top τ)
  have hθm : Measurable θ :=
    measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hτ.measurable'
  have hAe_m : MeasurableSet[hτ.measurableSpace] A_even := measurableSet_stopping_isEvenTime hτ
  have hAo_m : MeasurableSet[hτ.measurableSpace] A_odd := measurableSet_stopping_isOddTime hτ
  have hA_even_prob : (walkLaw μ ((k : ℤ) + 1)).real A_even = (walkLaw μ 0).real E :=
    walkLaw_succ_hitting_sub_one μ k measurableSet_withTop_isEvenTime
  have hA_odd_prob : (walkLaw μ ((k : ℤ) + 1)).real A_odd = (walkLaw μ 0).real O :=
    walkLaw_succ_hitting_sub_one μ k measurableSet_withTop_isOddTime
  have hae_split :
      (∀ᵐ w ∂walkLaw μ ((k : ℤ) + 1),
        hittingNegOne (fun n x ↦ x n) w = ⊤ ∧ τ w = ⊤ ∨
        ∃ m : ℕ, τ w = (m : WithTop ℕ) ∧
          hittingNegOne (fun n x ↦ x n) w =
            (m : WithTop ℕ) + hittingNegOne (fun n x ↦ x n) (θ w)) := by
    filter_upwards [walkLaw_ae_apply_zero μ ((k : ℤ) + 1),
      walkLaw_ae_neg_one_le_step hμ ((k : ℤ) + 1)] with w hw0 hw
    have hb : (-1 : ℤ) < w 0 := by omega
    have hsub : w 0 - 1 = (k : ℤ) := by omega
    have hL : hittingNegOne (fun n x ↦ x n) w =
        hittingAfter (fun n (_ : Unit) ↦ w n) {(-1 : ℤ)} 0 () := by
      rw [hittingNegOne_def]
      exact hittingAfter_congr fun j ↦ rfl
    have hτ_unit : hittingAfter (fun n (_ : Unit) ↦ w n) {(k : ℤ)} 0 () = τ w :=
      hittingAfter_congr fun j ↦ rfl
    cases hτw : τ w with
    | top =>
      refine Or.inl ⟨?_, rfl⟩
      by_contra hne
      rw [hL] at hne
      have hsub_lt := hittingAfter_sub_one_lt_top_of_lt_top hw hb (lt_top_iff_ne_top.2 hne)
      rw [hsub, hτ_unit, hτw] at hsub_lt
      exact absurd hsub_lt (lt_irrefl ⊤)
    | coe m =>
      refine Or.inr ⟨m, rfl, ?_⟩
      have hm_sub : hittingAfter (fun n (_ : Unit) ↦ w n) {w 0 - 1} 0 () = m := by
        rw [hsub, hτ_unit, hτw]; rfl
      have hdec := (hittingAfter_eq_add_of_hittingAfter_sub_one_eq hw hb hm_sub).2
      have hθw : θ w = (shift ℤ)^[m] w := stoppedValue_of_eq hτw
      have hR : hittingAfter (fun n (_ : Unit) ↦ w (m + n)) {(-1 : ℤ)} 0 () =
          hittingNegOne (fun n x ↦ x n) (θ w) := by
        rw [hittingNegOne_def]
        refine hittingAfter_congr fun j ↦ ?_
        rw [hθw, shift_iterate_apply, Nat.add_comm]
      rw [hL, ← hR]
      exact hdec
  have haeE : E =ᵐ[walkLaw μ ((k : ℤ) + 1)] ((A_even ∩ θ ⁻¹' E) ∪ (A_odd ∩ θ ⁻¹' O)) := by
    filter_upwards [hae_split] with w hw
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, E, O,
      A_even, A_odd]
    rcases hw with ⟨htop, hτtop⟩ | ⟨m, hτm, hdec⟩
    · simp [htop, hτtop]
    · rw [hdec, hτm, isEvenTime_coe_add, isEvenTime_coe, isOddTime_coe]
  have haeO : O =ᵐ[walkLaw μ ((k : ℤ) + 1)] ((A_odd ∩ θ ⁻¹' E) ∪ (A_even ∩ θ ⁻¹' O)) := by
    filter_upwards [hae_split] with w hw
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, E, O,
      A_even, A_odd]
    rcases hw with ⟨htop, hτtop⟩ | ⟨m, hτm, hdec⟩
    · simp [htop, hτtop]
    · rw [hdec, hτm, isOddTime_coe_add, isEvenTime_coe, isOddTime_coe]
  have hdisjE : Disjoint (A_even ∩ θ ⁻¹' E) (A_odd ∩ θ ⁻¹' O) :=
    (disjoint_isEvenTime_isOddTime τ).mono Set.inter_subset_left Set.inter_subset_left
  have hdisjO : Disjoint (A_odd ∩ θ ⁻¹' E) (A_even ∩ θ ⁻¹' O) :=
    (disjoint_isEvenTime_isOddTime τ).symm.mono Set.inter_subset_left Set.inter_subset_left
  have hEE := walkLaw_succ_inter_stoppedValue_shift μ k hAe_m measurableSet_coord_isEvenTime
  have hOO := walkLaw_succ_inter_stoppedValue_shift μ k hAo_m measurableSet_coord_isOddTime
  have hOE := walkLaw_succ_inter_stoppedValue_shift μ k hAo_m measurableSet_coord_isEvenTime
  have hEO := walkLaw_succ_inter_stoppedValue_shift μ k hAe_m measurableSet_coord_isOddTime
  change (walkLaw μ ((k : ℤ) + 1)).real (A_even ∩ {w | τ w ≠ ⊤} ∩ θ ⁻¹' E) = _ at hEE
  change (walkLaw μ ((k : ℤ) + 1)).real (A_odd ∩ {w | τ w ≠ ⊤} ∩ θ ⁻¹' O) = _ at hOO
  change (walkLaw μ ((k : ℤ) + 1)).real (A_odd ∩ {w | τ w ≠ ⊤} ∩ θ ⁻¹' E) = _ at hOE
  change (walkLaw μ ((k : ℤ) + 1)).real (A_even ∩ {w | τ w ≠ ⊤} ∩ θ ⁻¹' O) = _ at hEO
  rw [hAe_eq, hA_even_prob] at hEE hEO
  rw [hAo_eq, hA_odd_prob] at hOO hOE
  constructor
  · rw [measureReal_congr haeE,
      measureReal_union hdisjE ((hτ.measurableSpace_le _ hAo_m).inter
        (measurableSet_coord_isOddTime.preimage hθm)), hEE, hOO]
  · rw [measureReal_congr haeO,
      measureReal_union hdisjO ((hτ.measurableSpace_le _ hAe_m).inter
        (measurableSet_coord_isOddTime.preimage hθm)), hOE, hEO]

private lemma walkLaw_parity_nat {μ : Measure ℤ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, (-1 : ℤ) ≤ x) (k : ℕ) :
    (walkLaw μ (k : ℤ)).real {w : ℕ → ℤ | IsEvenTime (hittingNegOne (fun n x ↦ x n) w)} =
        (rhoProb (walkLaw μ 0) (fun n x ↦ x n) ^ (k + 1) / 2) *
          (1 + (1 - 2 * rhoOddProb (walkLaw μ 0) (fun n x ↦ x n)) ^ (k + 1)) ∧
      (walkLaw μ (k : ℤ)).real {w : ℕ → ℤ | IsOddTime (hittingNegOne (fun n x ↦ x n) w)} =
        (rhoProb (walkLaw μ 0) (fun n x ↦ x n) ^ (k + 1) / 2) *
          (1 - (1 - 2 * rhoOddProb (walkLaw μ 0) (fun n x ↦ x n)) ^ (k + 1)) := by
  induction k with
  | zero =>
    obtain ⟨h0e, h0o⟩ := walkLaw_zero_parity μ
    simp only [Nat.cast_zero, zero_add, pow_one]
    exact ⟨by rw [h0e]; ring, by rw [h0o]; ring⟩
  | succ k ih =>
    obtain ⟨h0e, h0o⟩ := walkLaw_zero_parity μ
    obtain ⟨hde, hdo⟩ := walkLaw_succ_even_odd_decomp hμ k
    rw [Nat.cast_succ]
    refine ⟨?_, ?_⟩
    · rw [hde, h0e, h0o, ih.1, ih.2]
      ring
    · rw [hdo, h0e, h0o, ih.1, ih.2]
      ring

/-- Exact probability that a left-continuous random walk with step law `μ` started at `k : ℕ`
first hits `-1` at an even time. -/
theorem walkLaw_isEvenTime_hittingNegOne {μ : Measure ℤ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, (-1 : ℤ) ≤ x) (k : ℕ) :
    (walkLaw μ (k : ℤ)).real {w : ℕ → ℤ | IsEvenTime (hittingNegOne (fun n x ↦ x n) w)} =
      (rhoProb (walkLaw μ 0) (fun n x ↦ x n) ^ (k + 1) / 2) *
        (1 + (1 - 2 * rhoOddProb (walkLaw μ 0) (fun n x ↦ x n)) ^ (k + 1)) :=
  (walkLaw_parity_nat hμ k).1

/-- Exact probability that a left-continuous random walk with step law `μ` started at `k : ℕ`
first hits `-1` at an odd time. -/
theorem walkLaw_isOddTime_hittingNegOne {μ : Measure ℤ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, (-1 : ℤ) ≤ x) (k : ℕ) :
    (walkLaw μ (k : ℤ)).real {w : ℕ → ℤ | IsOddTime (hittingNegOne (fun n x ↦ x n) w)} =
      (rhoProb (walkLaw μ 0) (fun n x ↦ x n) ^ (k + 1) / 2) *
        (1 - (1 - 2 * rhoOddProb (walkLaw μ 0) (fun n x ↦ x n)) ^ (k + 1)) :=
  (walkLaw_parity_nat hμ k).2

end WalkLawParity

section ProcessParity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}

omit [MeasurableSpace Ω] in
private lemma hittingNegOne_walkFrom_eq (k : ℤ) (ω : Ω) :
    hittingNegOne (walkFrom X k) ω =
      hittingNegOne (fun n x ↦ x n) (fun n ↦ walkFrom X k n ω) := by
  rw [hittingNegOne_def, hittingNegOne_def]
  exact hittingAfter_congr fun j ↦ rfl

private lemma walkFrom_parity_aux
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω) (k : ℕ) :
    P.real {ω | IsEvenTime (hittingNegOne (walkFrom X (k : ℤ)) ω)} =
        (rhoProb P (walkSum X) ^ (k + 1) / 2) *
          (1 + (1 - 2 * rhoOddProb P (walkSum X)) ^ (k + 1)) ∧
      P.real {ω | IsOddTime (hittingNegOne (walkFrom X (k : ℤ)) ω)} =
        (rhoProb P (walkSum X) ^ (k + 1) / 2) *
          (1 - (1 - 2 * rhoOddProb P (walkSum X)) ^ (k + 1)) := by
  have := hindep.isProbabilityMeasure
  let μ : Measure ℤ := P.map (X 0)
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).2 ‹_›
  have hlaw : ∀ n, HasLaw (X n) μ P := fun n ↦ ⟨(hXm n).aemeasurable, (hident n).map_eq⟩
  have hμ : ∀ᵐ x ∂μ, (-1 : ℤ) ≤ x := by
    change ∀ᵐ x ∂P.map (X 0), (-1 : ℤ) ≤ x
    rw [ae_map_iff (hXm 0).aemeasurable
      (measurableSet_Ici : MeasurableSet (Set.Ici (-1 : ℤ)))]
    exact hlc
  have hS_k := walkFrom_hasLaw_walkLaw hXm hindep hlaw (k : ℤ)
  have hS_0 := walkSum_hasLaw_walkLaw hXm hindep hlaw
  have hρ : rhoProb P (walkSum X) = rhoProb (walkLaw μ 0) (fun n x ↦ x n) :=
    rhoProb_eq_of_hasLaw hS_0
  have hρo : rhoOddProb P (walkSum X) = rhoOddProb (walkLaw μ 0) (fun n x ↦ x n) :=
    rhoOddProb_eq_of_hasLaw hS_0
  have hE_eq : P.real {ω | IsEvenTime (hittingNegOne (walkFrom X (k : ℤ)) ω)} =
      (walkLaw μ (k : ℤ)).real {w : ℕ → ℤ | IsEvenTime (hittingNegOne (fun n x ↦ x n) w)} := by
    have hpre : {ω | IsEvenTime (hittingNegOne (walkFrom X (k : ℤ)) ω)} =
        (fun ω n ↦ walkFrom X (k : ℤ) n ω) ⁻¹'
          {w : ℕ → ℤ | IsEvenTime (hittingNegOne (fun n x ↦ x n) w)} := by
      ext ω
      simp [hittingNegOne_walkFrom_eq]
    rw [hpre, ← map_measureReal_apply_of_aemeasurable hS_k.aemeasurable
      measurableSet_coord_isEvenTime, hS_k.map_eq]
  have hO_eq : P.real {ω | IsOddTime (hittingNegOne (walkFrom X (k : ℤ)) ω)} =
      (walkLaw μ (k : ℤ)).real {w : ℕ → ℤ | IsOddTime (hittingNegOne (fun n x ↦ x n) w)} := by
    have hpre : {ω | IsOddTime (hittingNegOne (walkFrom X (k : ℤ)) ω)} =
        (fun ω n ↦ walkFrom X (k : ℤ) n ω) ⁻¹'
          {w : ℕ → ℤ | IsOddTime (hittingNegOne (fun n x ↦ x n) w)} := by
      ext ω
      simp [hittingNegOne_walkFrom_eq]
    rw [hpre, ← map_measureReal_apply_of_aemeasurable hS_k.aemeasurable
      measurableSet_coord_isOddTime, hS_k.map_eq]
  rw [hE_eq, hO_eq, hρ, hρo]
  exact ⟨walkLaw_isEvenTime_hittingNegOne hμ k, walkLaw_isOddTime_hittingNegOne hμ k⟩

/-- Unconditional probability that a left-continuous walk `walkFrom X k` started at `k : ℕ`
first hits `-1` at an even time. -/
theorem isEvenTime_hittingNegOne_walkFrom
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω) (k : ℕ) :
    P.real {ω | IsEvenTime (hittingNegOne (walkFrom X (k : ℤ)) ω)} =
      (rhoProb P (walkSum X) ^ (k + 1) / 2) *
        (1 + (1 - 2 * rhoOddProb P (walkSum X)) ^ (k + 1)) :=
  (walkFrom_parity_aux hXm hindep hident hlc k).1

/-- Unconditional probability that a left-continuous walk `walkFrom X k` started at `k : ℕ`
first hits `-1` at an odd time. -/
theorem isOddTime_hittingNegOne_walkFrom
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω) (k : ℕ) :
    P.real {ω | IsOddTime (hittingNegOne (walkFrom X (k : ℤ)) ω)} =
      (rhoProb P (walkSum X) ^ (k + 1) / 2) *
        (1 - (1 - 2 * rhoOddProb P (walkSum X)) ^ (k + 1)) :=
  (walkFrom_parity_aux hXm hindep hident hlc k).2

private lemma walkFrom_hittingNegOne_ne_top_prob
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω) (k : ℕ) :
    P.real {ω | hittingNegOne (walkFrom X (k : ℤ)) ω ≠ ⊤} =
      rhoProb P (walkSum X) ^ (k + 1) := by
  have := hindep.isProbabilityMeasure
  have hOm : MeasurableSet {ω | IsOddTime (hittingNegOne (walkFrom X (k : ℤ)) ω)} :=
    measurableSet_withTop_isOddTime.preimage
      (measurable_hittingNegOne fun n ↦ measurable_walkFrom hXm (k : ℤ) n)
  rw [← isEvenTime_union_isOddTime_eq_ne_top (hittingNegOne (walkFrom X (k : ℤ))),
    measureReal_union (disjoint_isEvenTime_isOddTime _) hOm,
    isEvenTime_hittingNegOne_walkFrom hXm hindep hident hlc k,
    isOddTime_hittingNegOne_walkFrom hXm hindep hident hlc k]
  ring

private lemma cond_hittingNegOne_walkFrom_mul
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P) (k : ℕ)
    (s : Set Ω) (hs : s ⊆ {ω | hittingNegOne (walkFrom X (k : ℤ)) ω ≠ ⊤}) :
    (P[|{ω | hittingNegOne (walkFrom X (k : ℤ)) ω ≠ ⊤}]).real s *
        P.real {ω | hittingNegOne (walkFrom X (k : ℤ)) ω ≠ ⊤} =
      P.real s := by
  have := hindep.isProbabilityMeasure
  have hF : MeasurableSet {ω | hittingNegOne (walkFrom X (k : ℤ)) ω ≠ ⊤} :=
    (measurableSet_singleton ⊤).compl.preimage
      (measurable_hittingNegOne fun n ↦ measurable_walkFrom hXm (k : ℤ) n)
  have hmul := ProbabilityTheory.cond_mul_eq_inter' hF (measure_ne_top P _) s
  rw [Set.inter_eq_right.2 hs] at hmul
  have hto := congrArg ENNReal.toReal hmul
  rw [ENNReal.toReal_mul] at hto
  simpa only [measureReal_def] using hto

/-- Conditional probability that a left-continuous walk `walkFrom X k` started at `k : ℕ`
first hits `-1` at an even time, given that `-1` is hit in finite time
(when `rhoProb P (walkSum X) ≠ 0`). -/
theorem cond_isEvenTime_hittingNegOne_walkFrom
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hρ : rhoProb P (walkSum X) ≠ 0) (k : ℕ) :
    (P[|{ω | hittingNegOne (walkFrom X (k : ℤ)) ω ≠ ⊤}]).real
        {ω | IsEvenTime (hittingNegOne (walkFrom X (k : ℤ)) ω)} =
      (1 + (1 - 2 * rhoOddProb P (walkSum X)) ^ (k + 1)) / 2 := by
  have hreal := cond_hittingNegOne_walkFrom_mul hXm hindep k
    {ω | IsEvenTime (hittingNegOne (walkFrom X (k : ℤ)) ω)} (isEvenTime_subset_ne_top _)
  rw [walkFrom_hittingNegOne_ne_top_prob hXm hindep hident hlc k,
    isEvenTime_hittingNegOne_walkFrom hXm hindep hident hlc k] at hreal
  exact mul_right_cancel₀ (pow_ne_zero (k + 1) hρ) (by rw [hreal]; ring)

/-- Conditional probability that a left-continuous walk `walkFrom X k` started at `k : ℕ`
first hits `-1` at an odd time, given that `-1` is hit in finite time
(when `rhoProb P (walkSum X) ≠ 0`). -/
theorem cond_isOddTime_hittingNegOne_walkFrom
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hρ : rhoProb P (walkSum X) ≠ 0) (k : ℕ) :
    (P[|{ω | hittingNegOne (walkFrom X (k : ℤ)) ω ≠ ⊤}]).real
        {ω | IsOddTime (hittingNegOne (walkFrom X (k : ℤ)) ω)} =
      (1 - (1 - 2 * rhoOddProb P (walkSum X)) ^ (k + 1)) / 2 := by
  have hreal := cond_hittingNegOne_walkFrom_mul hXm hindep k
    {ω | IsOddTime (hittingNegOne (walkFrom X (k : ℤ)) ω)} (isOddTime_subset_ne_top _)
  rw [walkFrom_hittingNegOne_ne_top_prob hXm hindep hident hlc k,
    isOddTime_hittingNegOne_walkFrom hXm hindep hident hlc k] at hreal
  exact mul_right_cancel₀ (pow_ne_zero (k + 1) hρ) (by rw [hreal]; ring)

end ProcessParity

end Papers.arxiv_2407_06903
