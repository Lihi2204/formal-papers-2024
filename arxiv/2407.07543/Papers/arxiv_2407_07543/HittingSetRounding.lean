module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarel Cohen, Lior Kamma, Aikaterini
   Niklanovits, "A New Approach for Approximating Directed Rooted Networks", arXiv:2407.07543,
   https://arxiv.org/abs/2407.07543. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2407_07543.EllipsoidLP

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Rounding, Las Vegas Amplification, and Algorithm `appAlg:HSRR`

This module formalizes Appendix A (`main.tex:613-640`, Algorithm `appAlg:HSRR` and Lemma
`appC:hitSetEffApprox`) of Cohen, Kamma, and Niklanovits, *"A New Approach for Approximating
Directed Rooted Networks"* (`arXiv:2407.07543`), together with a split-rounding variant for
partitioned ground sets used to achieve an unconditional $O(|S|)$ strict-core cover approximation.

## Main definitions

* `Papers.arxiv_2407_07543.bernoulliSetPMF`, `multiRoundPMF`: product Bernoulli subset sampling
  and $r$-round independent union rounding.
* `Papers.arxiv_2407_07543.pmfProb`, `lasVegasPMF`: event probabilities and zero-error Las Vegas
  amplification tracking the failed-trial count in `PMF (α × ℕ)`.
* `Papers.arxiv_2407_07543.hsrrRounds`, `hsrrPMF`: Algorithm `appAlg:HSRR` (`main.tex:622-636`).
* `Papers.arxiv_2407_07543.splitRoundTrialPMF`, `splitRoundLasVegasPMF`: deterministic threshold
  rounding on `E_topᶜ` combined with `(s + 2)`-round Bernoulli rounding on `E_top`.

## Main results

* `Papers.arxiv_2407_07543.hsrr_support_spec`, `hsrr_prob_lt`: Lemma `appC:hitSetEffApprox`
  (`main.tex:613-615`).
* `Papers.arxiv_2407_07543.pmfProb_bind_ge`: sequential union bound for composing Las Vegas
  stages via `PMF.bind`.
* `Papers.arxiv_2407_07543.splitRoundLasVegas_support_spec`, `splitRoundLasVegas_prob_lt`:
  unconditional $32(s + 2)$-approximation for split-structured hitting-set instances.
-/

public section

namespace Papers.arxiv_2407_07543

open scoped ENNReal

section BernoulliRounding

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Product Bernoulli probability weight on `F : Finset E` for independent inclusion probabilities
`p : E → ℝ`. -/
def bernoulliWeight (p : E → ℝ) (F : Finset E) : ℝ :=
  (∏ e ∈ F, p e) * ∏ e ∈ Fᶜ, (1 - p e)

/-- Non-negativity of `bernoulliWeight p F` when `p e ∈ [0, 1]`. -/
theorem bernoulliWeight_nonneg {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (F : Finset E) :
    0 ≤ bernoulliWeight p F := by
  unfold bernoulliWeight
  exact mul_nonneg (Finset.prod_nonneg fun e _ ↦ (hp e).1)
    (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (hp e).2)

/-- `bernoulliWeight p` sums to `1` over all `F : Finset E`. -/
theorem sum_bernoulliWeight {p : E → ℝ} : ∑ F : Finset E, bernoulliWeight p F = 1 := by
  have h := Fintype.prod_add p (fun e ↦ 1 - p e)
  simp only [add_sub_cancel, Finset.prod_const_one] at h
  exact h.symm

/-- Product Bernoulli probability mass function on `Finset E`: each `e ∈ E` is included
independently with probability `p e`. -/
noncomputable def bernoulliSetPMF (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) : PMF (Finset E) :=
  ⟨fun F ↦ ENNReal.ofReal (bernoulliWeight p F), by
    have hsum : ∑ F : Finset E, ENNReal.ofReal (bernoulliWeight p F) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun F _ ↦ bernoulliWeight_nonneg hp F),
        sum_bernoulliWeight, ENNReal.ofReal_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

/-- Exact `ℝ≥0∞` probability mass of `bernoulliSetPMF p hp` at `F`. -/
theorem bernoulliSetPMF_apply {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (F : Finset E) :
    bernoulliSetPMF p hp F = ENNReal.ofReal (bernoulliWeight p F) := by
  rfl

/-- Real-valued probability mass of `bernoulliSetPMF p hp` at `F`. -/
theorem bernoulliSetPMF_toReal {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (F : Finset E) :
    (bernoulliSetPMF p hp F).toReal = bernoulliWeight p F :=
  ENNReal.toReal_ofReal (bernoulliWeight_nonneg hp F)

/-- Probability that a random set drawn from `bernoulliSetPMF p hp` misses every element of `U`:
$\Pr[F \cap U = \emptyset] = \prod_{e \in U} (1 - p_e)$. -/
theorem bernoulliSetPMF_prob_disjoint {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (U : Finset E) :
    ∑ F : Finset E, (if Disjoint F U then (bernoulliSetPMF p hp F).toReal else 0) =
      ∏ e ∈ U, (1 - p e) := by
  have hsum_filter :
      ∑ F : Finset E, (if Disjoint F U then (bernoulliSetPMF p hp F).toReal else 0) =
        ∑ F ∈ Uᶜ.powerset, bernoulliWeight p F := by
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun F : Finset E ↦ Disjoint F U) = Uᶜ.powerset := by
      ext F
      simp [Finset.subset_compl_iff_disjoint_right]
    rw [hfilt]
    exact Finset.sum_congr rfl fun F _ ↦ bernoulliSetPMF_toReal hp F
  rw [hsum_filter]
  have hfactor : ∀ F ∈ Uᶜ.powerset,
      bernoulliWeight p F =
        ((∏ e ∈ F, p e) * ∏ e ∈ Uᶜ \ F, (1 - p e)) * ∏ e ∈ U, (1 - p e) := by
    intro F hF
    rw [Finset.mem_powerset] at hF
    have hcompl : Fᶜ = (Uᶜ \ F) ∪ U := by
      ext e
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
      by_cases heU : e ∈ U
      · have heF : e ∉ F := fun h ↦ (Finset.mem_compl.mp (hF h)) heU
        simp [heU, heF]
      · simp [heU]
    have hdisj : Disjoint (Uᶜ \ F) U := by
      rw [Finset.disjoint_left]
      intro e he
      exact Finset.mem_compl.mp (Finset.mem_sdiff.mp he).1
    unfold bernoulliWeight
    rw [hcompl, Finset.prod_union hdisj, mul_assoc]
  rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul]
  have hpow := Finset.prod_add p (fun e ↦ 1 - p e) Uᶜ
  simp only [add_sub_cancel, Finset.prod_const_one] at hpow
  rw [← hpow, one_mul]

/-- Marginal probability that `e ∈ F` under `bernoulliSetPMF p hp` equals `p e`. -/
theorem bernoulliSetPMF_prob_mem {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (e : E) :
    ∑ F : Finset E, (if e ∈ F then (bernoulliSetPMF p hp F).toReal else 0) = p e := by
  have hdisj := bernoulliSetPMF_prob_disjoint hp {e}
  simp only [Finset.disjoint_singleton_right, Finset.prod_singleton] at hdisj
  have hsplit :
      (∑ F : Finset E, if e ∈ F then (bernoulliSetPMF p hp F).toReal else 0) +
        (∑ F : Finset E, if e ∉ F then (bernoulliSetPMF p hp F).toReal else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ F : Finset E,
        (if e ∈ F then (bernoulliSetPMF p hp F).toReal else 0) +
          (if e ∉ F then (bernoulliSetPMF p hp F).toReal else 0) = bernoulliWeight p F := by
      intro F
      by_cases he : e ∈ F <;> simp [he, bernoulliSetPMF_toReal]
    rw [Finset.sum_congr rfl (fun F _ ↦ h1 F), sum_bernoulliWeight]
  linarith

/-- Linearity of expectation for linear weights under `bernoulliSetPMF p hp`. -/
theorem bernoulliSetPMF_expect_weight {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (w : E → ℝ) :
    ∑ F : Finset E, (bernoulliSetPMF p hp F).toReal * (∑ e ∈ F, w e) = ∑ e, w e * p e := by
  have h1 : ∀ F : Finset E,
      (bernoulliSetPMF p hp F).toReal * (∑ e ∈ F, w e) =
        ∑ e : E, w e * (if e ∈ F then (bernoulliSetPMF p hp F).toReal else 0) := by
    intro F
    have hsub : ∑ e ∈ F, (bernoulliSetPMF p hp F).toReal * w e =
        ∑ e : E, if e ∈ F then (bernoulliSetPMF p hp F).toReal * w e else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.mul_sum, hsub]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun F _ ↦ h1 F), Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.mul_sum, bernoulliSetPMF_prob_mem hp e]

/-- $r$-round independent randomized rounding (`main.tex:626-627`): takes the union of $r$
independent draws from `bernoulliSetPMF p hp`. -/
noncomputable def multiRoundPMF (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) : ℕ → PMF (Finset E)
  | 0 => PMF.pure ∅
  | r + 1 =>
      (multiRoundPMF p hp r).bind fun F₁ ↦ PMF.map (fun F₂ ↦ F₁ ∪ F₂) (bernoulliSetPMF p hp)

omit [Fintype E] [DecidableEq E] in
/-- Inclusion probabilities `1 - (1 - p e)^r` stay in `[0, 1]`. -/
theorem one_sub_pow_mem_Icc {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (r : ℕ) (e : E) :
    0 ≤ 1 - (1 - p e) ^ r ∧ 1 - (1 - p e) ^ r ≤ 1 := by
  have h0 : 0 ≤ 1 - p e := sub_nonneg.mpr (hp e).2
  have h1 : 1 - p e ≤ 1 := sub_le_self 1 (hp e).1
  have hp0 : 0 ≤ (1 - p e) ^ r := pow_nonneg h0 r
  have hp1 : (1 - p e) ^ r ≤ 1 := pow_le_one₀ h0 h1
  exact ⟨by linarith, by linarith⟩

/-- Taking the union of two independent Bernoulli subset draws with probabilities `q` and `p`
yields a Bernoulli subset draw with probabilities `fun e ↦ 1 - (1 - q e) * (1 - p e)`. -/
private theorem bernoulliSetPMF_union_eq {q p : E → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) :
    (bernoulliSetPMF q hq).bind (fun F₁ ↦ PMF.map (fun F₂ ↦ F₁ ∪ F₂) (bernoulliSetPMF p hp)) =
      bernoulliSetPMF (fun e ↦ 1 - (1 - q e) * (1 - p e)) (fun e ↦ by
        have hq0 : 0 ≤ 1 - q e := sub_nonneg.mpr (hq e).2
        have hq1 : 1 - q e ≤ 1 := sub_le_self 1 (hq e).1
        have hp0 : 0 ≤ 1 - p e := sub_nonneg.mpr (hp e).2
        have hp1 : 1 - p e ≤ 1 := sub_le_self 1 (hp e).1
        exact ⟨by nlinarith, by nlinarith⟩) := by
  ext F
  simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype]
  have hLHS :
      (∑ F₁ : Finset E, bernoulliSetPMF q hq F₁ *
          ∑ F₂ : Finset E, @ite ℝ≥0∞ (F = F₁ ∪ F₂) (Classical.propDecidable _)
            (bernoulliSetPMF p hp F₂) 0) =
        ENNReal.ofReal (∑ F₁ : Finset E, ∑ F₂ : Finset E,
          if F₁ ∪ F₂ = F then bernoulliWeight q F₁ * bernoulliWeight p F₂ else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun F₁ _ ↦ Finset.sum_nonneg fun F₂ _ ↦ by
      split_ifs
      · exact mul_nonneg (bernoulliWeight_nonneg hq F₁) (bernoulliWeight_nonneg hp F₂)
      · exact le_rfl)]
    refine Finset.sum_congr rfl fun F₁ _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun F₂ _ ↦ by
      split_ifs
      · exact mul_nonneg (bernoulliWeight_nonneg hq F₁) (bernoulliWeight_nonneg hp F₂)
      · exact le_rfl), Finset.mul_sum]
    refine Finset.sum_congr rfl fun F₂ _ ↦ ?_
    by_cases heq : F₁ ∪ F₂ = F
    · have heq' : F = F₁ ∪ F₂ := heq.symm
      rw [ite_eq_left heq', ite_eq_left heq, bernoulliSetPMF_apply, bernoulliSetPMF_apply]
      exact (ENNReal.ofReal_mul (bernoulliWeight_nonneg hq F₁)).symm
    · have heq' : F ≠ F₁ ∪ F₂ := fun h ↦ heq h.symm
      rw [ite_eq_right heq', ite_eq_right heq, mul_zero, ENNReal.ofReal_zero]
  rw [hLHS, bernoulliSetPMF_apply]
  congr 1
  have hsplit :
      ∑ F₁ : Finset E, ∑ F₂ : Finset E,
          (if F₁ ∪ F₂ = F then bernoulliWeight q F₁ * bernoulliWeight p F₂ else 0) =
        ∑ F₁ ∈ F.powerset, ∑ F₂ ∈ F.powerset,
          (if F₁ ∪ F₂ = F then bernoulliWeight q F₁ * bernoulliWeight p F₂ else 0) := by
    rw [← Finset.sum_subset (Finset.subset_univ F.powerset)]
    · refine Finset.sum_congr rfl fun F₁ _ ↦ ?_
      rw [← Finset.sum_subset (Finset.subset_univ F.powerset)]
      intro F₂ _ hF₂
      rw [Finset.mem_powerset] at hF₂
      have hne : F₁ ∪ F₂ ≠ F := fun h ↦ hF₂ (h ▸ Finset.subset_union_right)
      simp [hne]
    · intro F₁ _ hF₁
      rw [Finset.mem_powerset] at hF₁
      refine Finset.sum_eq_zero fun F₂ _ ↦ ?_
      have hne : F₁ ∪ F₂ ≠ F := fun h ↦ hF₁ (h ▸ Finset.subset_union_left)
      simp [hne]
  rw [hsplit]
  have hinner : ∀ F₁ ∈ F.powerset,
      (∑ F₂ ∈ F.powerset,
          if F₁ ∪ F₂ = F then bernoulliWeight q F₁ * bernoulliWeight p F₂ else 0) =
        bernoulliWeight q F₁ *
          ((∏ e ∈ F \ F₁, p e) * ∏ e ∈ Fᶜ, (1 - p e)) := by
    intro F₁ hF₁
    rw [Finset.mem_powerset] at hF₁
    have hiff : ∀ F₂ ∈ F.powerset, (F₁ ∪ F₂ = F) ↔ F \ F₁ ⊆ F₂ := by
      intro F₂ hF₂
      rw [Finset.mem_powerset] at hF₂
      constructor
      · intro heq e he
        rw [Finset.mem_sdiff] at he
        have : e ∈ F₁ ∪ F₂ := heq.symm ▸ he.1
        exact (Finset.mem_union.mp this).resolve_left he.2
      · intro hsub
        refine Finset.Subset.antisymm (Finset.union_subset hF₁ hF₂) fun e he ↦ ?_
        by_cases he1 : e ∈ F₁
        · exact Finset.mem_union_left _ he1
        · exact Finset.mem_union_right _ (hsub (Finset.mem_sdiff.mpr ⟨he, he1⟩))
    have hrew :
        (∑ F₂ ∈ F.powerset,
            if F₁ ∪ F₂ = F then bernoulliWeight q F₁ * bernoulliWeight p F₂ else 0) =
          bernoulliWeight q F₁ *
            ∑ A ∈ F₁.powerset, bernoulliWeight p ((F \ F₁) ∪ A) := by
      rw [Finset.mul_sum]
      have hfilt : (F.powerset.filter (fun F₂ ↦ F₁ ∪ F₂ = F)) =
          F₁.powerset.image (fun A ↦ (F \ F₁) ∪ A) := by
        ext F₂
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
        constructor
        · rintro ⟨hF₂sub, heq⟩
          refine ⟨F₂ ∩ F₁, Finset.inter_subset_right, ?_⟩
          have hsub := (hiff F₂ (Finset.mem_powerset.mpr hF₂sub)).mp heq
          ext e
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
          by_cases he1 : e ∈ F₁
          · simp [he1]
          · exact ⟨fun h ↦ h.elim (fun h' ↦ hsub (Finset.mem_sdiff.mpr h')) (fun h' ↦ h'.1),
              fun h ↦ Or.inl ⟨hF₂sub h, he1⟩⟩
        · rintro ⟨A, hAsub, rfl⟩
          refine ⟨Finset.union_subset Finset.sdiff_subset (hAsub.trans hF₁), ?_⟩
          exact (hiff _ (Finset.mem_powerset.mpr
            (Finset.union_subset Finset.sdiff_subset (hAsub.trans hF₁)))).mpr
            Finset.subset_union_left
      rw [← Finset.sum_filter, hfilt, Finset.sum_image]
      intro A hA B hB hAB
      rw [Finset.mem_coe, Finset.mem_powerset] at hA hB
      ext e
      have hmem := Finset.ext_iff.mp hAB e
      simp only [Finset.mem_union, Finset.mem_sdiff] at hmem
      by_cases he1 : e ∈ F₁
      · simpa [he1] using hmem
      · exact ⟨fun h ↦ absurd (hA h) he1, fun h ↦ absurd (hB h) he1⟩
    rw [hrew]
    congr 1
    have hterm : ∀ A ∈ F₁.powerset,
        bernoulliWeight p ((F \ F₁) ∪ A) =
          ((∏ e ∈ A, p e) * ∏ e ∈ F₁ \ A, (1 - p e)) *
            ((∏ e ∈ F \ F₁, p e) * ∏ e ∈ Fᶜ, (1 - p e)) := by
      intro A hA
      rw [Finset.mem_powerset] at hA
      have hd1 : Disjoint (F \ F₁) A := Finset.disjoint_left.mpr fun e he hA' ↦
        (Finset.mem_sdiff.mp he).2 (hA hA')
      have hcomp : ((F \ F₁) ∪ A)ᶜ = (F₁ \ A) ∪ Fᶜ := by
        ext e
        simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
        by_cases heF : e ∈ F
        · by_cases he1 : e ∈ F₁
          · simp [heF, he1]
          · simp [heF, he1]
        · have he1 : e ∉ F₁ := fun h ↦ heF (hF₁ h)
          have heA : e ∉ A := fun h ↦ he1 (hA h)
          simp [heF, he1, heA]
      have hd2 : Disjoint (F₁ \ A) Fᶜ := Finset.disjoint_left.mpr fun e he hFc ↦
        (Finset.mem_compl.mp hFc) (hF₁ (Finset.mem_sdiff.mp he).1)
      unfold bernoulliWeight
      rw [Finset.prod_union hd1, hcomp, Finset.prod_union hd2]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hpow := Finset.prod_add p (fun e ↦ 1 - p e) F₁
    simp only [add_sub_cancel, Finset.prod_const_one] at hpow
    rw [← hpow, one_mul]
  rw [Finset.sum_congr rfl hinner]
  have houter : ∀ F₁ ∈ F.powerset,
      bernoulliWeight q F₁ * ((∏ e ∈ F \ F₁, p e) * ∏ e ∈ Fᶜ, (1 - p e)) =
        ((∏ e ∈ F₁, q e) * ∏ e ∈ F \ F₁, ((1 - q e) * p e)) *
          ∏ e ∈ Fᶜ, ((1 - q e) * (1 - p e)) := by
    intro F₁ hF₁
    rw [Finset.mem_powerset] at hF₁
    have hcomp : F₁ᶜ = (F \ F₁) ∪ Fᶜ := by
      ext e
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
      by_cases heF : e ∈ F
      · simp [heF]
      · have he1 : e ∉ F₁ := fun h ↦ heF (hF₁ h)
        simp [heF, he1]
    have hd : Disjoint (F \ F₁) Fᶜ := Finset.disjoint_left.mpr fun e he hFc ↦
      (Finset.mem_compl.mp hFc) (Finset.mem_sdiff.mp he).1
    unfold bernoulliWeight
    rw [hcomp, Finset.prod_union hd, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl houter, ← Finset.sum_mul]
  have hpow := Finset.prod_add q (fun e ↦ (1 - q e) * p e) F
  rw [← hpow]
  unfold bernoulliWeight
  congr 1
  · refine Finset.prod_congr rfl fun e _ ↦ by ring
  · refine Finset.prod_congr rfl fun e _ ↦ by ring

/-- Exact distribution of $r$-round independent rounding: `multiRoundPMF p hp r` is a product
Bernoulli distribution with inclusion probabilities `1 - (1 - p e)^r`. -/
theorem multiRoundPMF_eq_bernoulliSetPMF {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (r : ℕ) :
    multiRoundPMF p hp r =
      bernoulliSetPMF (fun e ↦ 1 - (1 - p e) ^ r) (one_sub_pow_mem_Icc hp r) := by
  induction r with
  | zero =>
    ext F
    simp only [multiRoundPMF, pow_zero, sub_self, PMF.pure_apply, bernoulliSetPMF_apply]
    by_cases hF : F = ∅
    · subst hF
      rw [ite_eq_left rfl]
      simp [bernoulliWeight]
    · rw [ite_eq_right hF]
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hF
      have h0 : ∏ _x ∈ F, (0 : ℝ) = 0 := Finset.prod_eq_zero he rfl
      simp [bernoulliWeight, h0]
  | succ r ih =>
    simp only [multiRoundPMF, ih]
    rw [bernoulliSetPMF_union_eq]
    congr 1
    funext e
    ring

/-- Bernoulli inequality bound: for `0 ≤ p ≤ 1` and `r : ℕ`, `1 - (1 - p)^r ≤ r * p`. -/
theorem one_sub_pow_le_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) :
    1 - (1 - p) ^ r ≤ (r : ℝ) * p := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hnn : 0 ≤ (1 - p) ^ r := pow_nonneg (sub_nonneg.mpr hp1) r
    have hle1 : (1 - p) ^ r ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp1) (sub_le_self 1 hp0)
    push_cast
    rw [pow_succ]
    nlinarith

omit [Fintype E] [DecidableEq E] in
/-- Exponential failure bound: for `p e ∈ [0, 1]`,
`∏ e ∈ U, (1 - p e)^r ≤ Real.exp (-(r : ℝ) * ∑ e ∈ U, p e)`. -/
theorem prod_one_sub_pow_le_exp {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (U : Finset E) (r : ℕ) :
    ∏ e ∈ U, (1 - p e) ^ r ≤ Real.exp (-(r : ℝ) * ∑ e ∈ U, p e) := by
  have hprod_le : ∏ e ∈ U, (1 - p e) ≤ ∏ e ∈ U, Real.exp (-p e) := by
    classical
    induction U using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.prod_insert has]
      have ha0 : 0 ≤ 1 - p a := sub_nonneg.mpr (hp a).2
      have ha_le : 1 - p a ≤ Real.exp (-p a) := by linarith [Real.add_one_le_exp (-p a)]
      have hs0 : 0 ≤ ∏ e ∈ s, (1 - p e) := Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (hp e).2
      exact mul_le_mul ha_le ih hs0 (Real.exp_pos _).le
  calc ∏ e ∈ U, (1 - p e) ^ r
      = (∏ e ∈ U, (1 - p e)) ^ r := Finset.prod_pow U r (fun e ↦ 1 - p e)
    _ ≤ (∏ e ∈ U, Real.exp (-p e)) ^ r :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (hp e).2) hprod_le r
    _ = (Real.exp (∑ e ∈ U, (-p e))) ^ r := by rw [Real.exp_sum]
    _ = Real.exp ((r : ℝ) * ∑ e ∈ U, (-p e)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (-(r : ℝ) * ∑ e ∈ U, p e) := by
        congr 1
        rw [Finset.sum_neg_distrib]
        ring

omit [DecidableEq E] in
/-- Finite Markov inequality for non-negative functions on `Finset E`. -/
theorem finite_markov {μ : PMF (Finset E)} {f : Finset E → ℝ}
    (hf : ∀ F, 0 ≤ f F) {a : ℝ} (ha : 0 < a) :
    ∑ F : Finset E, (if a < f F then (μ F).toReal else 0) ≤
      (∑ F : Finset E, (μ F).toReal * f F) / a := by
  rw [le_div_iff₀ ha, Finset.sum_mul]
  refine Finset.sum_le_sum fun F _ ↦ ?_
  split_ifs with h
  · have hμ : 0 ≤ (μ F).toReal := ENNReal.toReal_nonneg
    nlinarith
  · rw [zero_mul]
    exact mul_nonneg ENNReal.toReal_nonneg (hf F)

/-- **Single-trial success probability of Algorithm `appAlg:HSRR` (`main.tex:620-640`)**:
for any LP-feasible `x ∈ [0, 1]^E` and round count `r` with `4 * |𝒮| ≤ exp(r)`, a single $r$-round
randomized rounding trial outputs a feasible hitting set of weight at most `4 * r * lpWeight x`
with probability at least `1 / 2`. -/
theorem hsrrTrial_success_prob_ge_half (H : HittingSetInstance E) {x : E → ℝ}
    (hx01 : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (hxfeas : H.IsLPFeasible x) {r : ℕ}
    (hr : 4 * (H.sets.card : ℝ) ≤ Real.exp r) :
    (1 / 2 : ℝ) ≤
      ∑ F : Finset E,
        if H.IsFeasible F ∧ H.setWeight F ≤ 4 * (r : ℝ) * H.lpWeight x then
          (multiRoundPMF x hx01 r F).toReal
        else 0 := by
  set μ := multiRoundPMF x hx01 r
  set q : E → ℝ := fun e ↦ 1 - (1 - x e) ^ r
  have hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1 := one_sub_pow_mem_Icc hx01 r
  have hμ_eq : μ = bernoulliSetPMF q hq := multiRoundPMF_eq_bernoulliSetPMF hx01 r
  have htot : ∑ F : Finset E, (μ F).toReal = 1 := by
    rw [hμ_eq]
    simp_rw [bernoulliSetPMF_toReal]
    exact sum_bernoulliWeight
  have hfail_feas :
      ∑ F : Finset E, (if ¬ H.IsFeasible F then (μ F).toReal else 0) ≤ 1 / 4 := by
    have hpt : ∀ F : Finset E,
        (if ¬ H.IsFeasible F then (μ F).toReal else 0) ≤
          ∑ U ∈ H.sets, (if Disjoint F U then (μ F).toReal else 0) := by
      intro F
      by_cases hF : H.IsFeasible F
      · simp only [hF, not_true_eq_false, ↓reduceIte]
        exact Finset.sum_nonneg fun U _ ↦ by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      · simp only [hF, not_false_eq_true, ↓reduceIte]
        rw [HittingSetInstance.isFeasible_iff] at hF
        push Not at hF
        obtain ⟨U₀, hU₀, hdisj₀⟩ := hF
        have hdisj' : Disjoint F U₀ := Finset.disjoint_iff_inter_eq_empty.mpr hdisj₀
        have h1 := Finset.single_le_sum (f := fun U ↦ if Disjoint F U then (μ F).toReal else 0)
          (fun U _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) hU₀
        simpa [hdisj'] using h1
    calc ∑ F : Finset E, (if ¬ H.IsFeasible F then (μ F).toReal else 0)
        ≤ ∑ F : Finset E, ∑ U ∈ H.sets, (if Disjoint F U then (μ F).toReal else 0) :=
          Finset.sum_le_sum fun F _ ↦ hpt F
      _ = ∑ U ∈ H.sets, ∑ F : Finset E, (if Disjoint F U then (μ F).toReal else 0) :=
          Finset.sum_comm
      _ = ∑ U ∈ H.sets, ∏ e ∈ U, (1 - x e) ^ r := by
          refine Finset.sum_congr rfl fun U _ ↦ ?_
          rw [hμ_eq, bernoulliSetPMF_prob_disjoint hq U]
          refine Finset.prod_congr rfl fun e _ ↦ by simp [q]
      _ ≤ ∑ _U ∈ H.sets, Real.exp (-(r : ℝ)) := by
          refine Finset.sum_le_sum fun U hU ↦ ?_
          calc ∏ e ∈ U, (1 - x e) ^ r
              ≤ Real.exp (-(r : ℝ) * ∑ e ∈ U, x e) := prod_one_sub_pow_le_exp hx01 U r
            _ ≤ Real.exp (-(r : ℝ)) := by
                apply Real.exp_le_exp.mpr
                have hcov := hxfeas.cover U hU
                have hrnn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
                nlinarith
      _ = (H.sets.card : ℝ) * Real.exp (-(r : ℝ)) := by simp
      _ ≤ 1 / 4 := by
          rw [Real.exp_neg]
          have hexp_pos : 0 < Real.exp r := Real.exp_pos _
          rw [mul_inv_le_iff₀ hexp_pos]
          linarith
  have hfail_wt :
      ∑ F : Finset E, (if ¬ (H.setWeight F ≤ 4 * (r : ℝ) * H.lpWeight x) then (μ F).toReal else 0) ≤
        1 / 4 := by
    by_cases hwx : H.lpWeight x = 0
    · have hzero : ∀ F : Finset E,
          (if ¬ (H.setWeight F ≤ 4 * (r : ℝ) * H.lpWeight x) then (μ F).toReal else 0) = 0 := by
        intro F
        by_cases hok : H.setWeight F ≤ 4 * (r : ℝ) * H.lpWeight x
        · simp [hok]
        · simp only [hok, not_false_eq_true, ↓reduceIte]
          rw [hwx, mul_zero] at hok
          have hbad : 0 < H.setWeight F := lt_of_not_ge hok
          have hexp : ∑ G : Finset E, (μ G).toReal * H.setWeight G = 0 := by
            rw [hμ_eq]
            simp_rw [H.setWeight_eq_sum]
            rw [bernoulliSetPMF_expect_weight hq H.weight]
            have hle : ∑ e : E, H.weight e * q e ≤ (r : ℝ) * H.lpWeight x := by
              rw [H.lpWeight_eq_sum, Finset.mul_sum]
              refine Finset.sum_le_sum fun e _ ↦ ?_
              have h1 := one_sub_pow_le_mul (hx01 e).1 (hx01 e).2 r
              calc H.weight e * q e
                  ≤ H.weight e * ((r : ℝ) * x e) :=
                    mul_le_mul_of_nonneg_left h1 (H.weight_nonneg e)
                _ = (r : ℝ) * (H.weight e * x e) := by ring
            have hnn : 0 ≤ ∑ e : E, H.weight e * q e :=
              Finset.sum_nonneg fun e _ ↦ mul_nonneg (H.weight_nonneg e) (hq e).1
            rw [hwx, mul_zero] at hle
            linarith
          have hterm0 : (μ F).toReal * H.setWeight F = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun G _ ↦
              mul_nonneg ENNReal.toReal_nonneg (H.setWeight_nonneg G)).mp hexp F (Finset.mem_univ _)
          rcases mul_eq_zero.mp hterm0 with hμ0 | hw0
          · exact hμ0
          · linarith
      rw [Finset.sum_eq_zero fun F _ ↦ hzero F]
      norm_num
    · have hwx_pos : 0 < H.lpWeight x :=
        lt_of_le_of_ne (H.lpWeight_nonneg (fun e ↦ (hx01 e).1)) (Ne.symm hwx)
      by_cases hr0 : r = 0
      · subst hr0
        have hμ0 : μ = PMF.pure ∅ := by simp [μ, multiRoundPMF]
        have hsum0 :
            ∑ F : Finset E, (if ¬ (H.setWeight F ≤ 4 * (0 : ℕ) * H.lpWeight x) then
              (μ F).toReal else 0) = 0 := by
          refine Finset.sum_eq_zero fun F _ ↦ ?_
          by_cases hF : F = ∅
          · subst hF
            have : H.setWeight ∅ = 0 := by simp [H.setWeight_eq_sum]
            simp [this]
          · simp [hμ0, PMF.pure_apply, hF]
        rw [hsum0]
        norm_num
      · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
        have ha_pos : 0 < 4 * (r : ℝ) * H.lpWeight x := by positivity
        have hmarkov := finite_markov (μ := μ) H.setWeight_nonneg ha_pos
        have hexp_le : ∑ F : Finset E, (μ F).toReal * H.setWeight F ≤ (r : ℝ) * H.lpWeight x := by
          rw [hμ_eq]
          simp_rw [H.setWeight_eq_sum]
          rw [bernoulliSetPMF_expect_weight hq H.weight, H.lpWeight_eq_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun e _ ↦ ?_
          have h1 := one_sub_pow_le_mul (hx01 e).1 (hx01 e).2 r
          calc H.weight e * q e
              ≤ H.weight e * ((r : ℝ) * x e) := mul_le_mul_of_nonneg_left h1 (H.weight_nonneg e)
            _ = (r : ℝ) * (H.weight e * x e) := by ring
        have hrew : ∀ F : Finset E,
            (¬ (H.setWeight F ≤ 4 * (r : ℝ) * H.lpWeight x)) ↔
              (4 * (r : ℝ) * H.lpWeight x < H.setWeight F) := fun _ ↦ not_le
        simp_rw [hrew]
        calc ∑ F : Finset E,
              (if 4 * (r : ℝ) * H.lpWeight x < H.setWeight F then (μ F).toReal else 0)
            ≤ (∑ F : Finset E, (μ F).toReal * H.setWeight F) / (4 * (r : ℝ) * H.lpWeight x) :=
              hmarkov
          _ ≤ ((r : ℝ) * H.lpWeight x) / (4 * (r : ℝ) * H.lpWeight x) :=
              div_le_div_of_nonneg_right hexp_le ha_pos.le
          _ = 1 / 4 := by
              field_simp [hr_pos.ne', hwx_pos.ne']
  have hcompl :
      1 ≤ (∑ F : Finset E,
            if H.IsFeasible F ∧ H.setWeight F ≤ 4 * (r : ℝ) * H.lpWeight x then (μ F).toReal
            else 0) +
          (∑ F : Finset E, if ¬ H.IsFeasible F then (μ F).toReal else 0) +
          (∑ F : Finset E,
            if ¬ (H.setWeight F ≤ 4 * (r : ℝ) * H.lpWeight x) then (μ F).toReal else 0) := by
    rw [← htot, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun F _ ↦ ?_
    by_cases h1 : H.IsFeasible F <;> by_cases h2 : H.setWeight F ≤ 4 * (r : ℝ) * H.lpWeight x <;>
      simp [h1, h2, ENNReal.toReal_nonneg]
  linarith

end BernoulliRounding

section LasVegas

/-- Real-valued probability of a decidable event under a `PMF α`. -/
noncomputable def pmfProb {α : Type*} (μ : PMF α) (P : α → Prop) [DecidablePred P] : ℝ :=
  (∑' a, if P a then μ a else 0).toReal

/-- `pmfProb` lies in `[0, 1]`. -/
theorem pmfProb_mem_Icc {α : Type*} (μ : PMF α) (P : α → Prop) [DecidablePred P] :
    0 ≤ pmfProb μ P ∧ pmfProb μ P ≤ 1 := by
  unfold pmfProb
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have hle : (∑' a, if P a then μ a else 0) ≤ ∑' a, μ a :=
    tsum_le_tsum (fun a ↦ by by_cases h : P a <;> simp [h])
  rw [μ.tsum_coe] at hle
  exact (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle))

/-- On a finite type, `pmfProb` equals the finite sum of `(μ a).toReal`. -/
theorem pmfProb_eq_sum {α : Type*} [Fintype α] (μ : PMF α) (P : α → Prop) [DecidablePred P] :
    pmfProb μ P = ∑ a : α, if P a then (μ a).toReal else 0 := by
  unfold pmfProb
  rw [tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  · intro a _
    split_ifs
    · exact PMF.apply_ne_top μ a
    · exact ENNReal.zero_ne_top

/-- **Zero-error Las Vegas amplification (`lasVegasPMF`)**: given a single-trial distribution
`trial : PMF α` and an acceptance predicate `good : α → Prop` with positive success probability,
returns `(a, k) : α × ℕ` where `a` is the first accepted outcome (always satisfying `good a`) and
`k` is the number of failed trials before acceptance. -/
noncomputable def lasVegasPMF {α : Type*} (trial : PMF α) (good : α → Prop) [DecidablePred good]
    (hpos : 0 < ∑' a, if good a then trial a else 0) : PMF (α × ℕ) := by
  let q : ℝ≥0∞ := ∑' a, if good a then trial a else 0
  let pfail : ℝ≥0∞ := ∑' a, if ¬ good a then trial a else 0
  have hsum_qp : q + pfail = 1 := by
    dsimp [q, pfail]
    rw [← tsum_add]
    have hpt : ∀ a, (if good a then trial a else 0) + (if ¬ good a then trial a else 0) = trial a :=
      fun a ↦ by by_cases h : good a <;> simp [h]
    simp_rw [hpt]
    exact trial.tsum_coe
  have hq_ne_top : q ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hsum_qp
    exact ENNReal.top_ne_one hsum_qp
  have hpfail_lt : pfail < 1 := by
    have hq_ne0 : q ≠ 0 := hpos.ne'
    by_contra hge
    push Not at hge
    have h1 : 1 ≤ pfail := hge
    have h2 : q + 1 ≤ q + pfail := add_le_add_right h1 q
    rw [hsum_qp] at h2
    have hq0 : q = 0 := by
      have hfin : q.toReal + 1 ≤ 1 := by
        have := ENNReal.toReal_mono ENNReal.one_ne_top h2
        rwa [ENNReal.toReal_add hq_ne_top ENNReal.one_ne_top, ENNReal.toReal_one] at this
      have hqR0 : q.toReal = 0 := by linarith [ENNReal.toReal_nonneg (a := q)]
      exact (ENNReal.toReal_eq_zero_iff q).mp hqR0 |>.resolve_right hq_ne_top
    exact hq_ne0 hq0
  have hsub : 1 - pfail = q := by
    rw [← hsum_qp, add_comm, ENNReal.add_sub_cancel_left]
    exact ne_top_of_lt hpfail_lt
  refine ⟨fun x ↦ if good x.1 then pfail ^ x.2 * trial x.1 else 0, ?_⟩
  rw [CompleteLattice.summable.hasSum_iff, tsum_prod']
  have hinner : ∀ a : α,
      (∑' k : ℕ, if good a then pfail ^ k * trial a else 0) =
        q⁻¹ * (if good a then trial a else 0) := by
    intro a
    by_cases ha : good a
    · simp only [ha, ↓reduceIte]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, hsub]
    · simp [ha]
  simp_rw [hinner]
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.inv_mul_cancel hpos.ne' hq_ne_top

/-- Every outcome `(a, k)` in the support of `lasVegasPMF trial good hpos` satisfies `good a`. -/
theorem lasVegasPMF_support_good {α : Type*} (trial : PMF α) (good : α → Prop)
    [DecidablePred good] (hpos : 0 < ∑' a, if good a then trial a else 0)
    {x : α × ℕ} (hx : x ∈ (lasVegasPMF trial good hpos).support) : good x.1 := by
  rw [PMF.mem_support_iff] at hx
  unfold lasVegasPMF at hx
  change (if good x.1 then _ else 0) ≠ 0 at hx
  by_contra hng
  simp [hng] at hx

/-- Exact probability that `lasVegasPMF trial good hpos` terminates with strictly fewer than `M`
failed trials: $\Pr[k < M] = 1 - (1 - \Pr[\mathrm{good}])^M$. -/
theorem lasVegasPMF_prob_lt {α : Type*} (trial : PMF α) (good : α → Prop)
    [DecidablePred good] (hpos : 0 < ∑' a, if good a then trial a else 0) (M : ℕ) :
    pmfProb (lasVegasPMF trial good hpos) (fun x ↦ x.2 < M) =
      1 - (1 - pmfProb trial good) ^ M := by
  let q : ℝ≥0∞ := ∑' a, if good a then trial a else 0
  let pfail : ℝ≥0∞ := ∑' a, if ¬ good a then trial a else 0
  have hsum_qp : q + pfail = 1 := by
    dsimp [q, pfail]
    rw [← tsum_add]
    have hpt : ∀ a, (if good a then trial a else 0) + (if ¬ good a then trial a else 0) = trial a :=
      fun a ↦ by by_cases h : good a <;> simp [h]
    simp_rw [hpt]
    exact trial.tsum_coe
  have hq_ne_top : q ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hsum_qp
    exact ENNReal.top_ne_one hsum_qp
  have hpfail_ne_top : pfail ≠ ⊤ := by
    intro htop
    rw [htop, add_top] at hsum_qp
    exact ENNReal.top_ne_one hsum_qp
  have hreal_qp : q.toReal + pfail.toReal = 1 := by
    have := congrArg ENNReal.toReal hsum_qp
    rwa [ENNReal.toReal_add hq_ne_top hpfail_ne_top, ENNReal.toReal_one] at this
  have hsum_enn :
      (∑' x : α × ℕ, if x.2 < M then lasVegasPMF trial good hpos x else 0) =
        ∑ k ∈ Finset.range M, pfail ^ k * q := by
    rw [tsum_prod', tsum_comm]
    have hinner : ∀ k : ℕ,
        (∑' a : α, if k < M then lasVegasPMF trial good hpos (a, k) else 0) =
          if k < M then pfail ^ k * q else 0 := by
      intro k
      by_cases hk : k < M
      · simp only [hk, ↓reduceIte]
        have hrew : ∀ a : α,
            lasVegasPMF trial good hpos (a, k) =
              pfail ^ k * (if good a then trial a else 0) := by
          intro a
          unfold lasVegasPMF
          change (if good a then pfail ^ k * trial a else 0) = _
          split_ifs <;> simp
        simp_rw [hrew, ENNReal.tsum_mul_left]
        rfl
      · simp [hk]
    simp_rw [hinner]
    rw [tsum_eq_sum (s := Finset.range M)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      simp [hk]
    · intro k hk
      rw [Finset.mem_range] at hk
      simp [hk]
  unfold pmfProb
  rw [hsum_enn, ENNReal.toReal_sum]
  · have hq_eq : q.toReal = (∑' a, if good a then trial a else 0).toReal := rfl
    have hp_eq : pfail.toReal = 1 - q.toReal := by linarith
    have hterm : ∀ k ∈ Finset.range M, (pfail ^ k * q).toReal = pfail.toReal ^ k * q.toReal := by
      intro k _
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow]
    rw [Finset.sum_congr rfl hterm]
    have htele :
        ∀ n : ℕ, (∑ k ∈ Finset.range n, pfail.toReal ^ k * q.toReal) + pfail.toReal ^ n = 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, pow_succ, add_assoc]
        have hcomb : pfail.toReal ^ n * q.toReal + pfail.toReal ^ n * pfail.toReal =
            pfail.toReal ^ n := by
          calc pfail.toReal ^ n * q.toReal + pfail.toReal ^ n * pfail.toReal
              = pfail.toReal ^ n * (q.toReal + pfail.toReal) := by ring
            _ = pfail.toReal ^ n := by rw [hreal_qp, mul_one]
        rw [hcomb]
        exact ih
    have hM := htele M
    rw [← hq_eq, ← hp_eq]
    linarith
  · intro k _
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hpfail_ne_top) hq_ne_top

/-- When a single trial succeeds with probability at least `1 / 2`, `lasVegasPMF` terminates with
fewer than `M` failed trials with probability at least `1 - (1 / 2) ^ M`. -/
theorem lasVegasPMF_prob_lt_ge {α : Type*} (trial : PMF α) (good : α → Prop)
    [DecidablePred good] (hpos : 0 < ∑' a, if good a then trial a else 0)
    (hhalf : (1 / 2 : ℝ) ≤ pmfProb trial good) (M : ℕ) :
    1 - (1 / 2 : ℝ) ^ M ≤ pmfProb (lasVegasPMF trial good hpos) (fun x ↦ x.2 < M) := by
  rw [lasVegasPMF_prob_lt]
  have h1 : 0 ≤ 1 - pmfProb trial good := sub_nonneg.mpr (pmfProb_mem_Icc trial good).2
  have h2 : 1 - pmfProb trial good ≤ 1 / 2 := by linarith
  have hpow : (1 - pmfProb trial good) ^ M ≤ (1 / 2 : ℝ) ^ M := pow_le_pow_left₀ h1 h2 M
  linarith

/-- Complement identity for `pmfProb`: $\Pr[P] + \Pr[\neg P] = 1$. -/
theorem pmfProb_add_compl {α : Type*} (μ : PMF α) (P : α → Prop) [DecidablePred P] :
    pmfProb μ P + pmfProb μ (fun a ↦ ¬ P a) = 1 := by
  unfold pmfProb
  have hsum : (∑' a, if P a then μ a else 0) + (∑' a, if ¬ P a then μ a else 0) = 1 := by
    rw [← tsum_add]
    have hpt : ∀ a, (if P a then μ a else 0) + (if ¬ P a then μ a else 0) = μ a :=
      fun a ↦ by by_cases h : P a <;> simp [h]
    simp_rw [hpt]
    exact μ.tsum_coe
  have h1 : (∑' a, if P a then μ a else 0) ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hsum
    exact ENNReal.top_ne_one hsum
  have h2 : (∑' a, if ¬ P a then μ a else 0) ≠ ⊤ := by
    intro htop
    rw [htop, add_top] at hsum
    exact ENNReal.top_ne_one hsum
  have := congrArg ENNReal.toReal hsum
  rwa [ENNReal.toReal_add h1 h2, ENNReal.toReal_one] at this

/-- Monotonicity of `pmfProb` with respect to pointwise implication on `μ.support`. -/
theorem pmfProb_mono {α : Type*} (μ : PMF α) {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] (himp : ∀ a ∈ μ.support, P a → Q a) :
    pmfProb μ P ≤ pmfProb μ Q := by
  unfold pmfProb
  have hle : (∑' a, if P a then μ a else 0) ≤ ∑' a, if Q a then μ a else 0 := by
    refine tsum_le_tsum fun a ↦ ?_
    by_cases hP : P a
    · by_cases hμ : μ a = 0
      · simp [hP, hμ]
      · have ha_supp : a ∈ μ.support := by
          rw [PMF.mem_support_iff]
          exact hμ
        have hQ : Q a := himp a ha_supp hP
        simp [hP, hQ]
    · simp [hP]
  have htop : (∑' a, if Q a then μ a else 0) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc (∑' a, if Q a then μ a else 0)
        ≤ ∑' a, μ a := tsum_le_tsum fun a ↦ by by_cases h : Q a <;> simp [h]
      _ = 1 := μ.tsum_coe
  exact ENNReal.toReal_mono htop hle

/-- Probability of an event under `PMF.pure a`. -/
theorem pmfProb_pure {α : Type*} (a : α) (P : α → Prop) [DecidablePred P] :
    pmfProb (PMF.pure a) P = if P a then 1 else 0 := by
  unfold pmfProb
  have hrew : (∑' x, if P x then PMF.pure a x else 0) = if P a then 1 else 0 := by
    rw [tsum_eq_single a]
    · simp [PMF.pure_apply]
    · intro x hxa
      simp [PMF.pure_apply, hxa]
  rw [hrew]
  split_ifs <;> simp

/-- Probability of a mapped event under `PMF.map`. -/
theorem pmfProb_map {α β : Type*} (μ : PMF α) (f : α → β) (Q : β → Prop) [DecidablePred Q] :
    pmfProb (PMF.map f μ) Q = pmfProb μ (fun a ↦ Q (f a)) := by
  classical
  unfold pmfProb
  congr 1
  have hrew : ∀ b : β,
      (if Q b then PMF.map f μ b else 0) = ∑' a : α, if b = f a ∧ Q (f a) then μ a else 0 := by
    intro b
    rw [PMF.map_apply]
    by_cases hQb : Q b
    · simp only [hQb, ↓reduceIte]
      refine tsum_congr fun a ↦ ?_
      by_cases hbf : b = f a
      · subst hbf
        simp [hQb]
      · simp [hbf]
    · simp only [hQb, ↓reduceIte]
      symm
      refine tsum_eq_zero_iff.mpr fun a ↦ ?_
      by_cases hbf : b = f a
      · subst hbf
        simp [hQb]
      · simp [hbf]
  simp_rw [hrew]
  rw [tsum_comm]
  refine tsum_congr fun a ↦ ?_
  rw [tsum_eq_single (f a)]
  · simp
  · intro b hbf
    simp [hbf]

/-- Sequential union bound for `PMF.bind`: if `μ` satisfies `P` with failure probability at most
`δ₁` and every `a ∈ μ.support` satisfying `P a` makes `f a` satisfy `Q` with failure probability at
most `δ₂`, then `μ.bind f` satisfies `Q` with failure probability at most `δ₁ + δ₂`. -/
theorem pmfProb_bind_ge {α β : Type*} (μ : PMF α) (f : α → PMF β)
    (P : α → Prop) [DecidablePred P] (Q : β → Prop) [DecidablePred Q]
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h1 : 1 - δ₁ ≤ pmfProb μ P)
    (h2 : ∀ a ∈ μ.support, P a → 1 - δ₂ ≤ pmfProb (f a) Q) :
    1 - (δ₁ + δ₂) ≤ pmfProb (μ.bind f) Q := by
  have hfail1 : pmfProb μ (fun a ↦ ¬ P a) ≤ δ₁ := by
    have := pmfProb_add_compl μ P
    linarith
  have hfail2 : ∀ a ∈ μ.support, P a → pmfProb (f a) (fun b ↦ ¬ Q b) ≤ δ₂ := by
    intro a ha hPa
    have := pmfProb_add_compl (f a) Q
    linarith [h2 a ha hPa]
  have hfail_bind : pmfProb (μ.bind f) (fun b ↦ ¬ Q b) ≤ δ₁ + δ₂ := by
    have hsum_enn :
        (∑' b : β, if ¬ Q b then (μ.bind f) b else 0) ≤
          ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂ := by
      have hrew : ∀ b : β,
          (if ¬ Q b then (μ.bind f) b else 0) =
            ∑' a : α, μ a * (if ¬ Q b then f a b else 0) := by
        intro b
        rw [PMF.bind_apply]
        by_cases hQ : Q b
        · simp [hQ]
        · simp [hQ]
      simp_rw [hrew]
      rw [tsum_comm]
      have hinner : ∀ a : α,
          (∑' b : β, μ a * (if ¬ Q b then f a b else 0)) ≤
            (if ¬ P a then μ a else 0) + μ a * ENNReal.ofReal δ₂ := by
        intro a
        rw [ENNReal.tsum_mul_left]
        by_cases hμ0 : μ a = 0
        · simp [hμ0]
        · have ha_supp : a ∈ μ.support := by
            rw [PMF.mem_support_iff]
            exact hμ0
          by_cases hPa : P a
          · simp only [hPa, not_true_eq_false, ↓reduceIte, zero_add]
            have hle_real := hfail2 a ha_supp hPa
            have hne_top : (∑' b, if ¬ Q b then f a b else 0) ≠ ⊤ := by
              refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
              calc (∑' b, if ¬ Q b then f a b else 0)
                  ≤ ∑' b, f a b := tsum_le_tsum fun b ↦ by by_cases h : Q b <;> simp [h]
                _ = 1 := (f a).tsum_coe
            have hle_enn : (∑' b, if ¬ Q b then f a b else 0) ≤ ENNReal.ofReal δ₂ := by
              rw [← ENNReal.ofReal_toReal hne_top]
              exact ENNReal.ofReal_le_ofReal hle_real
            exact mul_le_mul_right hle_enn (μ a)
          · simp only [hPa, not_false_eq_true, ↓reduceIte]
            have hle_one : (∑' b : β, if ¬ Q b then f a b else 0) ≤ 1 := by
              calc (∑' b : β, if ¬ Q b then f a b else 0)
                  ≤ ∑' b : β, f a b := tsum_le_tsum fun b ↦ by by_cases h : Q b <;> simp [h]
                _ = 1 := (f a).tsum_coe
            calc μ a * (∑' b, if ¬ Q b then f a b else 0)
                ≤ μ a * 1 := mul_le_mul_right hle_one (μ a)
              _ = μ a := mul_one _
              _ ≤ μ a + μ a * ENNReal.ofReal δ₂ := le_self_add
      calc (∑' a : α, ∑' b : β, μ a * (if ¬ Q b then f a b else 0))
          ≤ ∑' a : α, ((if ¬ P a then μ a else 0) + μ a * ENNReal.ofReal δ₂) :=
            tsum_le_tsum hinner
        _ = (∑' a : α, if ¬ P a then μ a else 0) + (∑' a : α, μ a * ENNReal.ofReal δ₂) :=
            tsum_add
        _ = (∑' a : α, if ¬ P a then μ a else 0) + 1 * ENNReal.ofReal δ₂ := by
            rw [ENNReal.tsum_mul_right, μ.tsum_coe]
        _ = (∑' a : α, if ¬ P a then μ a else 0) + ENNReal.ofReal δ₂ := by rw [one_mul]
        _ ≤ ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂ := by
            refine add_le_add_left ?_ _
            have hne_top : (∑' a, if ¬ P a then μ a else 0) ≠ ⊤ := by
              refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
              calc (∑' a, if ¬ P a then μ a else 0)
                  ≤ ∑' a, μ a := tsum_le_tsum fun a ↦ by by_cases h : P a <;> simp [h]
                _ = 1 := μ.tsum_coe
            rw [← ENNReal.ofReal_toReal hne_top]
            exact ENNReal.ofReal_le_ofReal hfail1
    rw [← ENNReal.ofReal_add hδ₁ hδ₂] at hsum_enn
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg hδ₁ hδ₂) hsum_enn
  have hcomp := pmfProb_add_compl (μ.bind f) Q
  linarith

end LasVegas

section AlgorithmHSRR

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Number of independent randomized rounding rounds used by Algorithm `appAlg:HSRR`:
$r = \lceil \ln(4 |\mathcal{S}|) \rceil + 1$. -/
noncomputable def hsrrRounds (H : HittingSetInstance E) : ℕ :=
  Nat.ceil (Real.log (4 * (H.sets.card : ℝ))) + 1

/-- Explicit formula for `hsrrRounds H`. -/
theorem hsrrRounds_eq (H : HittingSetInstance E) :
    hsrrRounds H = Nat.ceil (Real.log (4 * (H.sets.card : ℝ))) + 1 := by
  rfl

/-- The round count `hsrrRounds H` always satisfies `4 * |𝒮| ≤ exp(r)` (`main.tex:631`). -/
theorem hsrrRounds_spec (H : HittingSetInstance E) :
    4 * (H.sets.card : ℝ) ≤ Real.exp (hsrrRounds H) := by
  by_cases h0 : H.sets.card = 0
  · simp only [h0, Nat.cast_zero, mul_zero]
    exact (Real.exp_pos _).le
  · have hpos : (0 : ℝ) < 4 * (H.sets.card : ℝ) := by
      have : (0 : ℝ) < H.sets.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      positivity
    have hlog : Real.log (4 * (H.sets.card : ℝ)) ≤ (hsrrRounds H : ℝ) := by
      unfold hsrrRounds
      push_cast
      linarith [Nat.le_ceil (Real.log (4 * (H.sets.card : ℝ)))]
    calc 4 * (H.sets.card : ℝ)
        = Real.exp (Real.log (4 * (H.sets.card : ℝ))) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (hsrrRounds H) := Real.exp_le_exp.mpr hlog

/-- Positive single-trial success probability of `hsrrRounds H` rounding, needed to form the
zero-error Las Vegas distribution `hsrrPMF`. -/
private theorem hsrr_single_trial_pos (H : HittingSetInstance E)
    {sep : (E → ℝ) → Option (Finset E)} (hsep : H.IsCoverSepOracle sep) :
    let x := H.ellipsoidSolveLP sep
    let hx := H.ellipsoidSolveLP_spec hsep
    let r := hsrrRounds H
    0 < ∑' F : Finset E,
      if H.IsFeasible F ∧ H.setWeight F ≤ 4 * (r : ℝ) * H.lpWeight x then
        multiRoundPMF x hx.2.1 r F
      else 0 := by
  intro x hx r
  have hge := hsrrTrial_success_prob_ge_half H hx.2.1 hx.1 (hsrrRounds_spec H)
  have hprob : (1 / 2 : ℝ) ≤
      pmfProb (multiRoundPMF x hx.2.1 r)
        (fun F ↦ H.IsFeasible F ∧ H.setWeight F ≤ 4 * (r : ℝ) * H.lpWeight x) := by
    rw [pmfProb_eq_sum]
    exact hge
  by_contra hnot
  have hzero : (∑' F : Finset E,
      if H.IsFeasible F ∧ H.setWeight F ≤ 4 * (r : ℝ) * H.lpWeight x then
        multiRoundPMF x hx.2.1 r F
      else 0) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  have hp0 : pmfProb (multiRoundPMF x hx.2.1 r)
      (fun F ↦ H.IsFeasible F ∧ H.setWeight F ≤ 4 * (r : ℝ) * H.lpWeight x) = 0 := by
    unfold pmfProb
    rw [hzero, ENNReal.toReal_zero]
  linarith

/-- **Algorithm `appAlg:HSRR` (`main.tex:620-640`)**: solves the hitting-set LP via the ellipsoid
method with separation oracle `sep`, then repeats `hsrrRounds H`-round Bernoulli randomized
rounding until obtaining a feasible hitting set of weight at most `4 * r * lpWeight x`, returning
`(F, failedTrials) : Finset E × ℕ`. -/
noncomputable def hsrrPMF (H : HittingSetInstance E)
    {sep : (E → ℝ) → Option (Finset E)} (hsep : H.IsCoverSepOracle sep) :
    PMF (Finset E × ℕ) :=
  let x := H.ellipsoidSolveLP sep
  let hx := H.ellipsoidSolveLP_spec hsep
  let r := hsrrRounds H
  lasVegasPMF (multiRoundPMF x hx.2.1 r)
    (fun F ↦ H.IsFeasible F ∧ H.setWeight F ≤ 4 * (r : ℝ) * H.lpWeight x)
    (hsrr_single_trial_pos H hsep)

/-- **Lemma `appC:hitSetEffApprox` (`main.tex:613-615`, Part 1 — zero-error guarantee)**:
every outcome `(F, k)` in the support of `hsrrPMF H hsep` is a feasible hitting set of weight at
most `16 * (⌈ln(4 |𝒮|)⌉ + 1) * H.optHittingSet` ($O(\log |\mathcal{S}|) \cdot \mathrm{opt}$). -/
theorem hsrr_support_spec (H : HittingSetInstance E)
    {sep : (E → ℝ) → Option (Finset E)} (hsep : H.IsCoverSepOracle sep)
    {res : Finset E × ℕ} (hres : res ∈ (hsrrPMF H hsep).support) :
    H.IsFeasible res.1 ∧
      H.setWeight res.1 ≤ 16 * (hsrrRounds H : ℝ) * H.optHittingSet := by
  have hgood := lasVegasPMF_support_good _ _ (hsrr_single_trial_pos H hsep) hres
  have hx := H.ellipsoidSolveLP_spec hsep
  refine ⟨hgood.1, ?_⟩
  have hopt := hx.2.2.2
  have hr_nn : (0 : ℝ) ≤ hsrrRounds H := Nat.cast_nonneg _
  calc H.setWeight res.1
      ≤ 4 * (hsrrRounds H : ℝ) * H.lpWeight (H.ellipsoidSolveLP sep) := hgood.2
    _ ≤ 4 * (hsrrRounds H : ℝ) * (4 * H.optHittingSet) :=
        mul_le_mul_of_nonneg_left hopt (by positivity)
    _ = 16 * (hsrrRounds H : ℝ) * H.optHittingSet := by ring

/-- **Lemma `appC:hitSetEffApprox` (`main.tex:613-615`, Part 2 — runtime tail bound)**:
for any trial budget `M : ℕ` (in particular `M = Fintype.card E` giving failure probability
$\le 2^{-|E|}$), `hsrrPMF H hsep` finishes with fewer than `M` failed trials with probability at
least `1 - (1 / 2) ^ M`. -/
theorem hsrr_prob_lt (H : HittingSetInstance E)
    {sep : (E → ℝ) → Option (Finset E)} (hsep : H.IsCoverSepOracle sep) (M : ℕ) :
    1 - (1 / 2 : ℝ) ^ M ≤ pmfProb (hsrrPMF H hsep) (fun res ↦ res.2 < M) := by
  have hx := H.ellipsoidSolveLP_spec hsep
  have hge := hsrrTrial_success_prob_ge_half H hx.2.1 hx.1 (hsrrRounds_spec H)
  have hprob : (1 / 2 : ℝ) ≤
      pmfProb (multiRoundPMF (H.ellipsoidSolveLP sep) hx.2.1 (hsrrRounds H))
        (fun F ↦ H.IsFeasible F ∧
          H.setWeight F ≤ 4 * (hsrrRounds H : ℝ) * H.lpWeight (H.ellipsoidSolveLP sep)) := by
    rw [pmfProb_eq_sum]
    exact hge
  exact lasVegasPMF_prob_lt_ge _ _ (hsrr_single_trial_pos H hsep) hprob M

end AlgorithmHSRR

section SplitRounding

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Deterministic threshold set on `E_topᶜ`: collects every `e ∉ E_top` with
`x e ≥ 1 / (2 * (s + 1))`. -/
noncomputable def splitTermSet (E_top : Finset E) (s : ℕ) (x : E → ℝ) : Finset E := by
  classical
  exact Finset.univ.filter fun e ↦ e ∉ E_top ∧ 1 / (2 * ((s : ℝ) + 1)) ≤ x e

/-- Rescaled Bernoulli probabilities on `E_top`: `min (2 * x e) 1` on `E_top` and `0` outside. -/
noncomputable def splitTopProb (E_top : Finset E) (x : E → ℝ) (e : E) : ℝ :=
  if e ∈ E_top then min (2 * x e) 1 else 0

omit [Fintype E] in
/-- `splitTopProb` lies in `[0, 1]` whenever `0 ≤ x`. -/
theorem splitTopProb_mem_Icc (E_top : Finset E) {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) (e : E) :
    0 ≤ splitTopProb E_top x e ∧ splitTopProb E_top x e ≤ 1 := by
  unfold splitTopProb
  split_ifs
  · exact ⟨le_min (by linarith [hx e]) zero_le_one, min_le_right _ _⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Single split-rounding trial: takes the union of the deterministic set `splitTermSet E_top s x`
with an `(s + 2)`-round independent Bernoulli draw on `E_top` with probabilities
`splitTopProb E_top x`. -/
noncomputable def splitRoundTrialPMF (E_top : Finset E) (s : ℕ) {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) :
    PMF (Finset E) :=
  PMF.map (fun A_top ↦ splitTermSet E_top s x ∪ A_top)
    (multiRoundPMF (splitTopProb E_top x) (splitTopProb_mem_Icc E_top hx) (s + 2))

/-- Elementary exponential bound: `4 * 2 ^ s ≤ Real.exp (s + 2)` for every `s : ℕ`. -/
private theorem four_mul_two_pow_le_exp (s : ℕ) :
    (4 : ℝ) * (2 : ℝ) ^ s ≤ Real.exp ((s + 2 : ℕ) : ℝ) := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ (s + 2) ≤ (Real.exp 1) ^ (s + 2) :=
    pow_le_pow_left₀ (by norm_num) h2e (s + 2)
  have hexp : (Real.exp 1) ^ (s + 2) = Real.exp ((s + 2 : ℕ) : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  have h4 : (4 : ℝ) * (2 : ℝ) ^ s = (2 : ℝ) ^ (s + 2) := by
    rw [pow_add]
    ring
  linarith

/-- **Single-trial success probability of split rounding**: if every `U ∈ H.sets` has at most
`s + 1` elements outside `E_top` and the projected family `{U ∩ E_top : U ∈ H.sets}` has
cardinality at most `2 ^ s`, then a single `splitRoundTrialPMF` trial outputs a feasible hitting
set of weight at most `8 * (s + 2) * H.lpWeight x` with probability at least `1 / 2`. -/
theorem splitRoundTrial_success_prob_ge_half (H : HittingSetInstance E) (E_top : Finset E)
    (s : ℕ) {x : E → ℝ} (hxfeas : H.IsLPFeasible x)
    (hcard_term : ∀ U ∈ H.sets, (U \ E_top).card ≤ s + 1)
    (hcard_top : (H.sets.image (fun U ↦ U ∩ E_top)).card ≤ 2 ^ s) :
    (1 / 2 : ℝ) ≤
      pmfProb (splitRoundTrialPMF E_top s hxfeas.nonneg)
        (fun F ↦ H.IsFeasible F ∧ H.setWeight F ≤ 8 * ((s : ℝ) + 2) * H.lpWeight x) := by
  classical
  set A_term := splitTermSet E_top s x
  set p := splitTopProb E_top x
  have hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1 := splitTopProb_mem_Icc E_top hxfeas.nonneg
  set r := s + 2
  set μ_top := multiRoundPMF p hp r
  set q : E → ℝ := fun e ↦ 1 - (1 - p e) ^ r
  have hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1 := one_sub_pow_mem_Icc hp r
  have hμ_eq : μ_top = bernoulliSetPMF q hq := multiRoundPMF_eq_bernoulliSetPMF hp r
  set W_top : ℝ := ∑ e ∈ E_top, H.weight e * x e
  set W_term : ℝ := ∑ e ∈ E_topᶜ, H.weight e * x e
  have hW_sum : W_top + W_term = H.lpWeight x := by
    rw [H.lpWeight_eq_sum]
    exact Finset.sum_add_sum_compl E_top (fun e ↦ H.weight e * x e)
  have hW_top_nn : 0 ≤ W_top :=
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (H.weight_nonneg e) (hxfeas.nonneg e)
  have hW_term_nn : 0 ≤ W_term :=
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (H.weight_nonneg e) (hxfeas.nonneg e)
  have hA_term_wt : H.setWeight A_term ≤ 2 * ((s : ℝ) + 1) * W_term := by
    rw [H.setWeight_eq_sum]
    have hsub : A_term ⊆ E_topᶜ := by
      intro e he
      simp only [A_term, splitTermSet, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact Finset.mem_compl.mpr he.1
    calc ∑ e ∈ A_term, H.weight e
        ≤ ∑ e ∈ A_term, 2 * ((s : ℝ) + 1) * (H.weight e * x e) := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          simp only [A_term, splitTermSet, Finset.mem_filter, Finset.mem_univ, true_and] at he
          have hpos : (0 : ℝ) < 2 * ((s : ℝ) + 1) := by positivity
          have h1 : 1 ≤ 2 * ((s : ℝ) + 1) * x e := by
            have := (div_le_iff₀ hpos).mp he.2
            linarith
          have hw := H.weight_nonneg e
          nlinarith
      _ ≤ ∑ e ∈ E_topᶜ, 2 * ((s : ℝ) + 1) * (H.weight e * x e) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ by
            have hw := H.weight_nonneg e
            have hx := hxfeas.nonneg e
            positivity
      _ = 2 * ((s : ℝ) + 1) * W_term := (Finset.mul_sum _ _ _).symm
  have hA_term_hits : ∀ U ∈ H.sets, (1 / 2 : ℝ) ≤ ∑ e ∈ U \ E_top, x e → (A_term ∩ U).Nonempty := by
    intro U hU hsum
    have hne : (U \ E_top).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hsum
      norm_num at hsum
    by_contra hno
    rw [Finset.not_nonempty_iff_eq_empty] at hno
    have hlt : ∀ e ∈ U \ E_top, x e < 1 / (2 * ((s : ℝ) + 1)) := by
      intro e he
      by_contra hge
      push Not at hge
      have heA : e ∈ A_term := by
        simp only [A_term, splitTermSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(Finset.mem_sdiff.mp he).2, hge⟩
      have heI : e ∈ A_term ∩ U := Finset.mem_inter.mpr ⟨heA, (Finset.mem_sdiff.mp he).1⟩
      rw [hno] at heI
      exact Finset.notMem_empty e heI
    have hstrict : ∑ e ∈ U \ E_top, x e <
        ((U \ E_top).card : ℝ) * (1 / (2 * ((s : ℝ) + 1))) := by
      calc ∑ e ∈ U \ E_top, x e
          < ∑ _e ∈ U \ E_top, (1 / (2 * ((s : ℝ) + 1))) := Finset.sum_lt_sum_of_nonempty hne hlt
        _ = ((U \ E_top).card : ℝ) * (1 / (2 * ((s : ℝ) + 1))) := by simp
    have hcard_le : ((U \ E_top).card : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast hcard_term U hU
    have hpos : (0 : ℝ) < 2 * ((s : ℝ) + 1) := by positivity
    have hle_half : ((U \ E_top).card : ℝ) * (1 / (2 * ((s : ℝ) + 1))) ≤ 1 / 2 := by
      calc ((U \ E_top).card : ℝ) * (1 / (2 * ((s : ℝ) + 1)))
          ≤ ((s : ℝ) + 1) * (1 / (2 * ((s : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 1 / 2 := by field_simp [hpos.ne']
    linarith
  set topFam :=
    (H.sets.filter fun U ↦ (1 / 2 : ℝ) ≤ ∑ e ∈ U ∩ E_top, x e).image (fun U ↦ U ∩ E_top)
  have htopFam_card : topFam.card ≤ 2 ^ s := by
    calc topFam.card
        ≤ (H.sets.image (fun U ↦ U ∩ E_top)).card :=
          Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
      _ ≤ 2 ^ s := hcard_top
  have htopFam_sum : ∀ W ∈ topFam, (1 : ℝ) ≤ ∑ e ∈ W, p e := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨U, hUfilt, rfl⟩
    have hhalf : (1 / 2 : ℝ) ≤ ∑ e ∈ U ∩ E_top, x e := (Finset.mem_filter.mp hUfilt).2
    by_cases hbig : ∃ e ∈ U ∩ E_top, 1 ≤ 2 * x e
    · obtain ⟨e₀, he₀, h2x⟩ := hbig
      have hp1 : p e₀ = 1 := by
        simp only [p, splitTopProb, (Finset.mem_inter.mp he₀).2, ↓reduceIte]
        exact min_eq_right h2x
      have h1 : p e₀ ≤ ∑ e ∈ U ∩ E_top, p e :=
        Finset.single_le_sum (f := p) (fun e _ ↦ (hp e).1) he₀
      linarith
    · push Not at hbig
      have heq : ∑ e ∈ U ∩ E_top, p e = ∑ e ∈ U ∩ E_top, 2 * x e := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        simp only [p, splitTopProb, (Finset.mem_inter.mp he).2, ↓reduceIte]
        exact min_eq_left (hbig e he).le
      rw [heq, ← Finset.mul_sum]
      linarith
  have hgood_imp : ∀ A_top : Finset E,
      (∀ W ∈ topFam, (A_top ∩ W).Nonempty) →
      H.setWeight A_top ≤ 8 * ((s : ℝ) + 2) * W_top →
      H.IsFeasible (A_term ∪ A_top) ∧
        H.setWeight (A_term ∪ A_top) ≤ 8 * ((s : ℝ) + 2) * H.lpWeight x := by
    intro A_top hhit hwt
    refine ⟨HittingSetInstance.isFeasible_iff.mpr fun U hU ↦ ?_, ?_⟩
    · by_cases htop_half : (1 / 2 : ℝ) ≤ ∑ e ∈ U ∩ E_top, x e
      · have hWmem : U ∩ E_top ∈ topFam :=
          Finset.mem_image.mpr ⟨U, Finset.mem_filter.mpr ⟨hU, htop_half⟩, rfl⟩
        obtain ⟨e, he⟩ := hhit (U ∩ E_top) hWmem
        rw [Finset.mem_inter, Finset.mem_inter] at he
        exact ⟨e, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ he.1, he.2.1⟩⟩
      · have hU_split : (∑ e ∈ U ∩ E_top, x e) + (∑ e ∈ U \ E_top, x e) = ∑ e ∈ U, x e := by
          have hd : Disjoint (U ∩ E_top) (U \ E_top) := Finset.disjoint_left.mpr fun e h1 h2 ↦
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
          have hu : (U ∩ E_top) ∪ (U \ E_top) = U := by
            ext e
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            by_cases he : e ∈ E_top <;> simp [he]
          rw [← Finset.sum_union hd, hu]
        have hterm_half : (1 / 2 : ℝ) ≤ ∑ e ∈ U \ E_top, x e := by
          linarith [hxfeas.cover U hU]
        obtain ⟨e, he⟩ := hA_term_hits U hU hterm_half
        rw [Finset.mem_inter] at he
        exact ⟨e, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ he.1, he.2⟩⟩
    · calc H.setWeight (A_term ∪ A_top)
          ≤ H.setWeight A_term + H.setWeight A_top := H.setWeight_union_le A_term A_top
        _ ≤ 2 * ((s : ℝ) + 1) * W_term + 8 * ((s : ℝ) + 2) * W_top := by linarith
        _ ≤ 8 * ((s : ℝ) + 2) * W_term + 8 * ((s : ℝ) + 2) * W_top := by nlinarith
        _ = 8 * ((s : ℝ) + 2) * H.lpWeight x := by rw [← hW_sum]; ring
  rw [splitRoundTrialPMF, pmfProb_map]
  refine le_trans ?_ (pmfProb_mono μ_top (P := fun A_top ↦
      (∀ W ∈ topFam, (A_top ∩ W).Nonempty) ∧ H.setWeight A_top ≤ 8 * ((s : ℝ) + 2) * W_top)
    (fun A_top _ h ↦ hgood_imp A_top h.1 h.2))
  rw [pmfProb_eq_sum]
  have htot : ∑ A : Finset E, (μ_top A).toReal = 1 := by
    rw [hμ_eq]
    simp_rw [bernoulliSetPMF_toReal]
    exact sum_bernoulliWeight
  have hfail_hit :
      ∑ A : Finset E, (if ¬ (∀ W ∈ topFam, (A ∩ W).Nonempty) then (μ_top A).toReal else 0) ≤
        1 / 4 := by
    have hpt : ∀ A : Finset E,
        (if ¬ (∀ W ∈ topFam, (A ∩ W).Nonempty) then (μ_top A).toReal else 0) ≤
          ∑ W ∈ topFam, (if Disjoint A W then (μ_top A).toReal else 0) := by
      intro A
      by_cases hA : ∀ W ∈ topFam, (A ∩ W).Nonempty
      · rw [ite_eq_right (not_not.mpr hA)]
        exact Finset.sum_nonneg fun W _ ↦ by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      · rw [ite_eq_left hA]
        push Not at hA
        obtain ⟨W₀, hW₀, hdisj₀⟩ := hA
        have hdisj' : Disjoint A W₀ := Finset.disjoint_iff_inter_eq_empty.mpr hdisj₀
        have h1 := Finset.single_le_sum (f := fun W ↦ if Disjoint A W then (μ_top A).toReal else 0)
          (fun W _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) hW₀
        simpa [hdisj'] using h1
    calc ∑ A : Finset E, (if ¬ (∀ W ∈ topFam, (A ∩ W).Nonempty) then (μ_top A).toReal else 0)
        ≤ ∑ A : Finset E, ∑ W ∈ topFam, (if Disjoint A W then (μ_top A).toReal else 0) :=
          Finset.sum_le_sum fun A _ ↦ hpt A
      _ = ∑ W ∈ topFam, ∑ A : Finset E, (if Disjoint A W then (μ_top A).toReal else 0) :=
          Finset.sum_comm
      _ = ∑ W ∈ topFam, ∏ e ∈ W, (1 - p e) ^ r := by
          refine Finset.sum_congr rfl fun W _ ↦ ?_
          rw [hμ_eq, bernoulliSetPMF_prob_disjoint hq W]
          refine Finset.prod_congr rfl fun e _ ↦ by simp [q]
      _ ≤ ∑ _W ∈ topFam, Real.exp (-(r : ℝ)) := by
          refine Finset.sum_le_sum fun W hW ↦ ?_
          calc ∏ e ∈ W, (1 - p e) ^ r
              ≤ Real.exp (-(r : ℝ) * ∑ e ∈ W, p e) := prod_one_sub_pow_le_exp hp W r
            _ ≤ Real.exp (-(r : ℝ)) := by
                apply Real.exp_le_exp.mpr
                have h1 := htopFam_sum W hW
                have hrnn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
                nlinarith
      _ = (topFam.card : ℝ) * Real.exp (-(r : ℝ)) := by simp
      _ ≤ ((2 : ℝ) ^ s) * Real.exp (-(r : ℝ)) := by
          have hcardR : (topFam.card : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast htopFam_card
          exact mul_le_mul_of_nonneg_right hcardR (Real.exp_pos _).le
      _ ≤ 1 / 4 := by
          rw [Real.exp_neg]
          have hexp_pos : 0 < Real.exp (r : ℝ) := Real.exp_pos _
          rw [mul_inv_le_iff₀ hexp_pos]
          linarith [four_mul_two_pow_le_exp s]
  have hexp_le : ∑ A : Finset E, (μ_top A).toReal * H.setWeight A ≤
      2 * ((s : ℝ) + 2) * W_top := by
    rw [hμ_eq]
    simp_rw [H.setWeight_eq_sum]
    rw [bernoulliSetPMF_expect_weight hq H.weight]
    have hpt : ∀ e : E, H.weight e * q e ≤
        if e ∈ E_top then 2 * ((s : ℝ) + 2) * (H.weight e * x e) else 0 := by
      intro e
      by_cases he : e ∈ E_top
      · simp only [he, ↓reduceIte]
        have h1 : q e ≤ (r : ℝ) * p e := one_sub_pow_le_mul (hp e).1 (hp e).2 r
        have hp_le : p e ≤ 2 * x e := by
          simp only [p, splitTopProb, he, ↓reduceIte]
          exact min_le_left _ _
        have hr_eq : (r : ℝ) = (s : ℝ) + 2 := by simp [r]
        have hw := H.weight_nonneg e
        have hrnn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        calc H.weight e * q e
            ≤ H.weight e * ((r : ℝ) * p e) := mul_le_mul_of_nonneg_left h1 hw
          _ ≤ H.weight e * ((r : ℝ) * (2 * x e)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp_le hrnn) hw
          _ = 2 * ((s : ℝ) + 2) * (H.weight e * x e) := by rw [hr_eq]; ring
      · have hp0 : p e = 0 := by simp [p, splitTopProb, he]
        have hq0 : q e = 0 := by simp [q, hp0]
        simp [he, hq0]
    calc ∑ e : E, H.weight e * q e
        ≤ ∑ e : E, (if e ∈ E_top then 2 * ((s : ℝ) + 2) * (H.weight e * x e) else 0) :=
          Finset.sum_le_sum fun e _ ↦ hpt e
      _ = ∑ e ∈ E_top, 2 * ((s : ℝ) + 2) * (H.weight e * x e) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = 2 * ((s : ℝ) + 2) * W_top := (Finset.mul_sum _ _ _).symm
  have hfail_wt :
      ∑ A : Finset E,
        (if ¬ (H.setWeight A ≤ 8 * ((s : ℝ) + 2) * W_top) then (μ_top A).toReal else 0) ≤
        1 / 4 := by
    by_cases hw0 : W_top = 0
    · have hzero : ∀ A : Finset E,
          (if ¬ (H.setWeight A ≤ 8 * ((s : ℝ) + 2) * W_top) then (μ_top A).toReal else 0) = 0 := by
        intro A
        by_cases hok : H.setWeight A ≤ 8 * ((s : ℝ) + 2) * W_top
        · simp [hok]
        · simp only [hok, not_false_eq_true, ↓reduceIte]
          rw [hw0, mul_zero] at hok hexp_le
          have hbad : 0 < H.setWeight A := lt_of_not_ge hok
          have hexp0 : ∑ B : Finset E, (μ_top B).toReal * H.setWeight B = 0 := by
            have hnn : 0 ≤ ∑ B : Finset E, (μ_top B).toReal * H.setWeight B :=
              Finset.sum_nonneg fun B _ ↦ mul_nonneg ENNReal.toReal_nonneg (H.setWeight_nonneg B)
            linarith
          have hterm0 : (μ_top A).toReal * H.setWeight A = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun B _ ↦
              mul_nonneg ENNReal.toReal_nonneg (H.setWeight_nonneg B)).mp hexp0 A
              (Finset.mem_univ _)
          rcases mul_eq_zero.mp hterm0 with hμ0 | hA0
          · exact hμ0
          · linarith
      rw [Finset.sum_eq_zero fun A _ ↦ hzero A]
      norm_num
    · have hw_pos : 0 < W_top := lt_of_le_of_ne hW_top_nn (Ne.symm hw0)
      have ha_pos : 0 < 8 * ((s : ℝ) + 2) * W_top := by positivity
      have hmarkov := finite_markov (μ := μ_top) H.setWeight_nonneg ha_pos
      have hrew : ∀ A : Finset E,
          (¬ (H.setWeight A ≤ 8 * ((s : ℝ) + 2) * W_top)) ↔
            (8 * ((s : ℝ) + 2) * W_top < H.setWeight A) := fun _ ↦ not_le
      simp_rw [hrew]
      calc ∑ A : Finset E,
            (if 8 * ((s : ℝ) + 2) * W_top < H.setWeight A then (μ_top A).toReal else 0)
          ≤ (∑ A : Finset E, (μ_top A).toReal * H.setWeight A) / (8 * ((s : ℝ) + 2) * W_top) :=
            hmarkov
        _ ≤ (2 * ((s : ℝ) + 2) * W_top) / (8 * ((s : ℝ) + 2) * W_top) :=
            div_le_div_of_nonneg_right hexp_le ha_pos.le
        _ = 1 / 4 := by
            have hs2 : ((s : ℝ) + 2) ≠ 0 := by positivity
            field_simp [hs2, hw_pos.ne']
            ring
  have hcompl :
      1 ≤ (∑ A : Finset E,
            if (∀ W ∈ topFam, (A ∩ W).Nonempty) ∧ H.setWeight A ≤ 8 * ((s : ℝ) + 2) * W_top then
              (μ_top A).toReal
            else 0) +
          (∑ A : Finset E,
            if ¬ (∀ W ∈ topFam, (A ∩ W).Nonempty) then (μ_top A).toReal else 0) +
          (∑ A : Finset E,
            if ¬ (H.setWeight A ≤ 8 * ((s : ℝ) + 2) * W_top) then (μ_top A).toReal else 0) := by
    rw [← htot, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A _ ↦ ?_
    have hnn : 0 ≤ (μ_top A).toReal := ENNReal.toReal_nonneg
    by_cases h1 : ∀ W ∈ topFam, (A ∩ W).Nonempty
    · by_cases h2 : H.setWeight A ≤ 8 * ((s : ℝ) + 2) * W_top
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_right (not_not.mpr h1), ite_eq_right (not_not.mpr h2)]
        linarith
      · rw [ite_eq_right (fun h ↦ h2 h.2), ite_eq_right (not_not.mpr h1), ite_eq_left h2]
        linarith
    · by_cases h2 : H.setWeight A ≤ 8 * ((s : ℝ) + 2) * W_top
      · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_left h1, ite_eq_right (not_not.mpr h2)]
        linarith
      · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_left h1, ite_eq_left h2]
        linarith
  linarith

/-- Positive single-trial success probability for `splitRoundLasVegasPMF`. -/
private theorem splitRound_single_trial_pos (H : HittingSetInstance E) (E_top : Finset E)
    (s : ℕ) {sep : (E → ℝ) → Option (Finset E)} (hsep : H.IsCoverSepOracle sep)
    (hcard_term : ∀ U ∈ H.sets, (U \ E_top).card ≤ s + 1)
    (hcard_top : (H.sets.image (fun U ↦ U ∩ E_top)).card ≤ 2 ^ s) :
    let x := H.ellipsoidSolveLP sep
    let hx := H.ellipsoidSolveLP_spec hsep
    0 < ∑' F : Finset E,
      if H.IsFeasible F ∧ H.setWeight F ≤ 8 * ((s : ℝ) + 2) * H.lpWeight x then
        splitRoundTrialPMF E_top s hx.1.nonneg F
      else 0 := by
  intro x hx
  have hprob := splitRoundTrial_success_prob_ge_half H E_top s hx.1 hcard_term hcard_top
  by_contra hnot
  have hzero : (∑' F : Finset E,
      if H.IsFeasible F ∧ H.setWeight F ≤ 8 * ((s : ℝ) + 2) * H.lpWeight x then
        splitRoundTrialPMF E_top s hx.1.nonneg F
      else 0) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  have hp0 : pmfProb (splitRoundTrialPMF E_top s hx.1.nonneg)
      (fun F ↦ H.IsFeasible F ∧ H.setWeight F ≤ 8 * ((s : ℝ) + 2) * H.lpWeight x) = 0 := by
    unfold pmfProb
    rw [hzero, ENNReal.toReal_zero]
  linarith

/-- Zero-error Las Vegas split-rounding algorithm for partitioned hitting-set instances:
solves the LP via `ellipsoidSolveLP`, then repeats `splitRoundTrialPMF` until obtaining a feasible
hitting set of weight at most `8 * (s + 2) * lpWeight x ≤ 32 * (s + 2) * optHittingSet`. -/
noncomputable def splitRoundLasVegasPMF (H : HittingSetInstance E) (E_top : Finset E) (s : ℕ)
    {sep : (E → ℝ) → Option (Finset E)} (hsep : H.IsCoverSepOracle sep)
    (hcard_term : ∀ U ∈ H.sets, (U \ E_top).card ≤ s + 1)
    (hcard_top : (H.sets.image (fun U ↦ U ∩ E_top)).card ≤ 2 ^ s) :
    PMF (Finset E × ℕ) :=
  let x := H.ellipsoidSolveLP sep
  let hx := H.ellipsoidSolveLP_spec hsep
  lasVegasPMF (splitRoundTrialPMF E_top s hx.1.nonneg)
    (fun F ↦ H.IsFeasible F ∧ H.setWeight F ≤ 8 * ((s : ℝ) + 2) * H.lpWeight x)
    (splitRound_single_trial_pos H E_top s hsep hcard_term hcard_top)

/-- **Zero-error guarantee for `splitRoundLasVegasPMF`**: every outcome `(F, k)` in the support is
a feasible hitting set of weight at most `32 * (s + 2) * H.optHittingSet`. -/
theorem splitRoundLasVegas_support_spec (H : HittingSetInstance E) (E_top : Finset E) (s : ℕ)
    {sep : (E → ℝ) → Option (Finset E)} (hsep : H.IsCoverSepOracle sep)
    (hcard_term : ∀ U ∈ H.sets, (U \ E_top).card ≤ s + 1)
    (hcard_top : (H.sets.image (fun U ↦ U ∩ E_top)).card ≤ 2 ^ s)
    {res : Finset E × ℕ}
    (hres : res ∈ (splitRoundLasVegasPMF H E_top s hsep hcard_term hcard_top).support) :
    H.IsFeasible res.1 ∧
      H.setWeight res.1 ≤ 32 * ((s : ℝ) + 2) * H.optHittingSet := by
  have hgood := lasVegasPMF_support_good _ _
    (splitRound_single_trial_pos H E_top s hsep hcard_term hcard_top) hres
  have hx := H.ellipsoidSolveLP_spec hsep
  refine ⟨hgood.1, ?_⟩
  have hopt := hx.2.2.2
  calc H.setWeight res.1
      ≤ 8 * ((s : ℝ) + 2) * H.lpWeight (H.ellipsoidSolveLP sep) := hgood.2
    _ ≤ 8 * ((s : ℝ) + 2) * (4 * H.optHittingSet) :=
        mul_le_mul_of_nonneg_left hopt (by positivity)
    _ = 32 * ((s : ℝ) + 2) * H.optHittingSet := by ring

/-- **Runtime tail bound for `splitRoundLasVegasPMF`**: for any trial budget `M : ℕ`,
`splitRoundLasVegasPMF` terminates with strictly fewer than `M` failed trials with probability at
least `1 - (1 / 2) ^ M`. -/
theorem splitRoundLasVegas_prob_lt (H : HittingSetInstance E) (E_top : Finset E) (s : ℕ)
    {sep : (E → ℝ) → Option (Finset E)} (hsep : H.IsCoverSepOracle sep)
    (hcard_term : ∀ U ∈ H.sets, (U \ E_top).card ≤ s + 1)
    (hcard_top : (H.sets.image (fun U ↦ U ∩ E_top)).card ≤ 2 ^ s) (M : ℕ) :
    1 - (1 / 2 : ℝ) ^ M ≤
      pmfProb (splitRoundLasVegasPMF H E_top s hsep hcard_term hcard_top)
        (fun res ↦ res.2 < M) := by
  have hx := H.ellipsoidSolveLP_spec hsep
  have hprob := splitRoundTrial_success_prob_ge_half H E_top s hx.1 hcard_term hcard_top
  exact lasVegasPMF_prob_lt_ge _ _
    (splitRound_single_trial_pos H E_top s hsep hcard_term hcard_top) hprob M

end SplitRounding

end Papers.arxiv_2407_07543
