module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathima Zarin Faizal, Asuman Ozdaglar,
   Martin J. Wainwright, "Finite-Sample Guarantees for Learning Dynamics in Zero-Sum Polymatrix
   Games", arXiv:2407.20128, https://arxiv.org/abs/2407.20128. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20128.Defs
public import Papers.arxiv_2407_20128.LyapunovSmoothness
public import Papers.arxiv_2407_20128.SpectralNorm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Full-Information Finite-Sample Convergence Guarantees

Formalizes the full-information smoothed best-response convergence guarantees from Faizal,
Ozdaglar, and Wainwright (`arXiv:2407.20128`, Sections `\label{SecFullPoly}`, and
`\label{SecFull2P}`):

1. One-step Lyapunov drift inequality (`stratLyap_algFullStep_le`).
2. Discrete linear-drift unrolling (`discrete_linear_drift_unroll`) and Nash gap bounds for
   constant, repaired inverse-linear, and repaired inverse-polynomial stepsize schedules
   (`nashGap_algFullIter_const_le`, `nashGap_algFullIter_invLinear_le`,
   `nashGap_algFullIter_invPoly_le`, `\label{ThmFullInfoPoly}(a,b,c)`).
3. Repaired iteration complexity bounds for general polymatrix games (`corFullInfoPoly_const`,
   `corFullInfoPoly_invLinear`, `corFullInfoPoly_invPoly`, `\label{CorFullInfoPoly}(a,b,c)`) and
   for two-player zero-sum matrix games (`thmFullInfo_const`, `thmFullInfo_invLinear`,
   `thmFullInfo_invPoly`, `\label{ThmFullInfo}(a,b,c)`).
-/

noncomputable section

open scoped BigOperators Matrix.Norms.L2Operator
open Finset InformationTheory ProbabilityTheory Set

namespace Papers.arxiv_2407_20128

public section

/-! ### 1. One-Step Drift Inequality (`EqnDriftStratLyap`) -/

section OneStepDrift

/-- Squared Euclidean distance between any two probability distributions on a finite set is at
most `2`. -/
theorem sum_sq_probDist_sub_le_two {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    ∑ a : X, (p a - q a) ^ 2 ≤ 2 := by
  have hterm : ∀ a : X, (p a - q a) ^ 2 ≤ p a + q a := fun a ↦ by
    have hp0 := hp.nonneg a
    have hp1 := hp.le_one a
    have hq0 := hq.nonneg a
    have hq1 := hq.le_one a
    nlinarith [mul_nonneg hp0 hq0]
  calc
    ∑ a : X, (p a - q a) ^ 2 ≤ ∑ a : X, (p a + q a) := Finset.sum_le_sum fun a _ ↦ hterm a
    _ = (∑ a : X, p a) + ∑ a : X, q a := Finset.sum_add_distrib
    _ = 2 := by rw [hp.sum_eq_one, hq.sum_eq_one]; norm_num

/-- Joint squared Euclidean distance between `regBestResp τ (expectedPayoff R π)` and `π` is at
most `2 * N`. -/
theorem sum_sum_sq_regBestResp_sub_le_two {ι : Type*} {A : ι → Type*}
    [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) {π : ∀ i, A i → ℝ}
    (hπ : ∀ i, IsProbDist (π i)) :
    ∑ i : ι, ∑ a : A i, (regBestResp τ (expectedPayoff R π i) a - π i a) ^ 2 ≤
      2 * (Fintype.card ι : ℝ) := by
  calc
    ∑ i : ι, ∑ a : A i, (regBestResp τ (expectedPayoff R π i) a - π i a) ^ 2
        ≤ ∑ _i : ι, (2 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦
            sum_sq_probDist_sub_le_two (isProbDist_regBestResp τ (expectedPayoff R π i)) (hπ i)
    _ = 2 * (Fintype.card ι : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- One-step drift inequality for the full-information update:
for `0 < τ` and `β ∈ [0, 1]`,
`V(π_{k+1}) ≤ (1 - β) V(π_k) + β τ N log A_max + N ‖R‖² β² / τ`. -/
theorem stratLyap_algFullStep_le {ι : Type*} {A : ι → Type*}
    [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [DecidableEq ι] [∀ i, DecidableEq (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ β : ℝ} (hτ : 0 < τ) (hβ : β ∈ Set.Icc 0 1)
    {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) :
    stratLyap R τ (algFullStep R τ β π) ≤
      (1 - β) * stratLyap R τ π + β * τ * (Fintype.card ι : ℝ) * Real.log (maxActions A) +
        (Fintype.card ι : ℝ) * ‖R‖ ^ 2 * β ^ 2 / τ := by
  have htaylor := stratLyap_le_add_grad_add_sq R hτ π (algFullStep R τ β π)
  have hdrift := gradStratLyap_inner_regBestResp_sub_le hR hτ hπ
  have hdiff : ∀ i (a : A i),
      algFullStep R τ β π i a - π i a =
        β * (regBestResp τ (expectedPayoff R π i) a - π i a) := fun i a ↦ by
    rw [algFullStep_apply]; ring
  have hlin : ∑ i : ι, ∑ a : A i,
      gradStratLyap R τ π i a * (algFullStep R τ β π i a - π i a) =
      β * ∑ i : ι, ∑ a : A i,
        gradStratLyap R τ π i a * (regBestResp τ (expectedPayoff R π i) a - π i a) := by
    simp_rw [hdiff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hquad_eq : ∑ i : ι, ∑ a : A i, (algFullStep R τ β π i a - π i a) ^ 2 =
      β ^ 2 * ∑ i : ι, ∑ a : A i, (regBestResp τ (expectedPayoff R π i) a - π i a) ^ 2 := by
    simp_rw [hdiff, mul_pow, Finset.mul_sum]
  have hlin_bd : β * ∑ i : ι, ∑ a : A i,
      gradStratLyap R τ π i a * (regBestResp τ (expectedPayoff R π i) a - π i a) ≤
      -β * stratLyap R τ π + β * τ * (Fintype.card ι : ℝ) * Real.log (maxActions A) := by
    have hmul := mul_le_mul_of_nonneg_left hdrift hβ.1
    linarith
  have hquad_bd : (‖R‖ ^ 2 / (2 * τ)) * ∑ i : ι, ∑ a : A i,
      (algFullStep R τ β π i a - π i a) ^ 2 ≤
      (Fintype.card ι : ℝ) * ‖R‖ ^ 2 * β ^ 2 / τ := by
    rw [hquad_eq]
    have hsq := sum_sum_sq_regBestResp_sub_le_two R τ hπ
    have hcoef : 0 ≤ (‖R‖ ^ 2 / (2 * τ)) * β ^ 2 := by positivity
    calc
      (‖R‖ ^ 2 / (2 * τ)) * (β ^ 2 *
          ∑ i : ι, ∑ a : A i, (regBestResp τ (expectedPayoff R π i) a - π i a) ^ 2)
          = ((‖R‖ ^ 2 / (2 * τ)) * β ^ 2) *
              ∑ i : ι, ∑ a : A i, (regBestResp τ (expectedPayoff R π i) a - π i a) ^ 2 := by
            ring
      _ ≤ ((‖R‖ ^ 2 / (2 * τ)) * β ^ 2) * (2 * (Fintype.card ι : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq hcoef
      _ = (Fintype.card ι : ℝ) * ‖R‖ ^ 2 * β ^ 2 / τ := by
            field_simp [hτ.ne']
  linarith

end OneStepDrift

/-! ### 2. Discrete Unrolling and Full-Information Nash Gap Bounds (`ThmFullInfoPoly`) -/

section DiscreteUnrollingAndThmFullInfoPoly

/-- Generic discrete linear-drift unrolling lemma: if `β (k + 1) ≤ 1` and
`V (k + 1) ≤ (1 - β (k + 1)) * V k + c₁ * β (k + 1) + c₂ * (β (k + 1)) ^ 2` for all `k < K`,
then `V K` is bounded in terms of the cumulative decay product and weighted `β ^ 2` sum. -/
theorem discrete_linear_drift_unroll {V β : ℕ → ℝ} {c₁ c₂ : ℝ} {K : ℕ}
    (hβ : ∀ k < K, β (k + 1) ≤ 1)
    (hstep : ∀ k < K,
      V (k + 1) ≤ (1 - β (k + 1)) * V k + c₁ * β (k + 1) + c₂ * (β (k + 1)) ^ 2) :
    V K ≤ (∏ j ∈ Finset.range K, (1 - β (j + 1))) * V 0 +
      c₁ * (1 - ∏ j ∈ Finset.range K, (1 - β (j + 1))) +
      c₂ * ∑ k ∈ Finset.range K,
        (β (k + 1)) ^ 2 * ∏ j ∈ Finset.Ico (k + 1) K, (1 - β (j + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hβK : 0 ≤ 1 - β (K + 1) := sub_nonneg.mpr (hβ K (Nat.lt_succ_self K))
    have ih' := ih (fun k hk ↦ hβ k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))
    have hmul := mul_le_mul_of_nonneg_left ih' hβK
    have hs := hstep K (Nat.lt_succ_self K)
    have hprod_succ :
        ∏ j ∈ Finset.range (K + 1), (1 - β (j + 1)) =
          (1 - β (K + 1)) * ∏ j ∈ Finset.range K, (1 - β (j + 1)) := by
      rw [Finset.prod_range_succ, mul_comm]
    have hsum_succ :
        ∑ k ∈ Finset.range (K + 1),
            (β (k + 1)) ^ 2 * ∏ j ∈ Finset.Ico (k + 1) (K + 1), (1 - β (j + 1)) =
          (1 - β (K + 1)) *
              (∑ k ∈ Finset.range K,
                (β (k + 1)) ^ 2 * ∏ j ∈ Finset.Ico (k + 1) K, (1 - β (j + 1))) +
            (β (K + 1)) ^ 2 := by
      rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [Finset.prod_Ico_succ_top hk]
      ring
    rw [hprod_succ, hsum_succ]
    linarith

private lemma stratLyap_algFullIter_unroll {ι : Type*} {A : ι → Type*}
    [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [DecidableEq ι] [∀ i, DecidableEq (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ : ℝ} (hτ : 0 < τ) {β : ℕ → ℝ} (hβ : ∀ k : ℕ, β (k + 1) ∈ Set.Icc 0 1)
    {π₁ : ∀ i, A i → ℝ} (hπ₁ : ∀ i, IsProbDist (π₁ i)) (K : ℕ) :
    stratLyap R τ (algFullIter R τ β π₁ K) ≤
      (∏ j ∈ Finset.range K, (1 - β (j + 1))) * stratLyap R τ π₁ +
        (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) *
          (1 - ∏ j ∈ Finset.range K, (1 - β (j + 1))) +
        ((Fintype.card ι : ℝ) * ‖R‖ ^ 2 / τ) * ∑ k ∈ Finset.range K,
          (β (k + 1)) ^ 2 * ∏ j ∈ Finset.Ico (k + 1) K, (1 - β (j + 1)) := by
  have hrec := discrete_linear_drift_unroll
    (V := fun k ↦ stratLyap R τ (algFullIter R τ β π₁ k))
    (c₁ := (Fintype.card ι : ℝ) * τ * Real.log (maxActions A))
    (c₂ := (Fintype.card ι : ℝ) * ‖R‖ ^ 2 / τ)
    (K := K) (fun k _ ↦ (hβ k).2) (fun k _ ↦ ?_)
  · simpa only [algFullIter_zero] using hrec
  · have hprob_k := isProbDist_algFullIter R τ hβ hπ₁ k
    have hstep := stratLyap_algFullStep_le hR hτ (hβ k) hprob_k
    rw [algFullIter_succ]
    refine hstep.trans_eq ?_
    ring

private lemma log_maxActions_nonneg {ι : Type*} {A : ι → Type*}
    [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] :
    0 ≤ Real.log (maxActions A) :=
  Real.log_nonneg (by exact_mod_cast (maxActions_pos (A := A)))

private lemma nashGap_le_stratLyap_aux {ι : Type*} {A : ι → Type*}
    [Fintype ι] [∀ i, Fintype (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ : ℝ} (hτ : 0 ≤ τ) {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) :
    nashGap R π ≤ stratLyap R τ π := by
  rw [nashGap_def, stratLyap_def]
  have hterm : ∀ i : ι,
      sSup ((fun p : A i → ℝ ↦
        ∑ a : A i, (p a - π i a) * expectedPayoff R π i a) '' {p | IsProbDist p}) ≤
      sSup ((fun p : A i → ℝ ↦
        (∑ a : A i, p a * expectedPayoff R π i a) + τ * finiteShannonEntropy p) ''
          {p | IsProbDist p}) -
        ∑ a : A i, π i a * expectedPayoff R π i a := by
    intro i
    have hne : ((fun p : A i → ℝ ↦
        ∑ a : A i, (p a - π i a) * expectedPayoff R π i a) '' {p | IsProbDist p}).Nonempty :=
      ⟨_, π i, hπ i, rfl⟩
    have hbdd : BddAbove ((fun p : A i → ℝ ↦
        (∑ a : A i, p a * expectedPayoff R π i a) + τ * finiteShannonEntropy p) ''
          {p | IsProbDist p}) := by
      refine ⟨(∑ a : A i, |expectedPayoff R π i a|) + τ * Real.log (Fintype.card (A i)), ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      have h1 : ∑ a : A i, p a * expectedPayoff R π i a ≤
          ∑ a : A i, |expectedPayoff R π i a| :=
        Finset.sum_le_sum fun a _ ↦
          (mul_le_mul_of_nonneg_left (le_abs_self _) (hp.nonneg a)).trans
            (by simpa using mul_le_mul_of_nonneg_right (hp.le_one a) (abs_nonneg _))
      have h2 : τ * finiteShannonEntropy p ≤ τ * Real.log (Fintype.card (A i)) :=
        mul_le_mul_of_nonneg_left (finiteShannonEntropy_le_log_card hp) hτ
      linarith
    refine csSup_le hne ?_
    rintro _ ⟨p, hp, rfl⟩
    have hent : 0 ≤ τ * finiteShannonEntropy p := mul_nonneg hτ (finiteShannonEntropy_nonneg hp)
    have hle := le_csSup hbdd ⟨p, hp, rfl⟩
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
  calc
    ∑ i : ι, sSup ((fun p : A i → ℝ ↦
        ∑ a : A i, (p a - π i a) * expectedPayoff R π i a) '' {p | IsProbDist p})
        ≤ ∑ i : ι, (sSup ((fun p : A i → ℝ ↦
            (∑ a : A i, p a * expectedPayoff R π i a) + τ * finiteShannonEntropy p) ''
              {p | IsProbDist p}) -
            ∑ a : A i, π i a * expectedPayoff R π i a) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i : ι, sSup ((fun p : A i → ℝ ↦
            (∑ a : A i, p a * expectedPayoff R π i a) + τ * finiteShannonEntropy p) ''
              {p | IsProbDist p})) -
          ∑ i : ι, ∑ a : A i, π i a * expectedPayoff R π i a := by rw [Finset.sum_sub_distrib]
    _ = ∑ i : ι, sSup ((fun p : A i → ℝ ↦
          (∑ a : A i, p a * expectedPayoff R π i a) + τ * finiteShannonEntropy p) ''
            {p | IsProbDist p}) := by rw [hR.sum_payoff_eq_zero hπ, sub_zero]

/-- Finite-sample Nash gap bound for full-information dynamics with constant stepsize
`\label{ThmFullInfoPoly}(a)`. -/
theorem nashGap_algFullIter_const_le {ι : Type*} {A : ι → Type*}
    [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [DecidableEq ι] [∀ i, DecidableEq (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ β : ℝ} (hτ : 0 < τ) (hβ : β ∈ Set.Ioo 0 1)
    {π₁ : ∀ i, A i → ℝ} (hπ₁ : ∀ i, IsProbDist (π₁ i)) (K : ℕ) :
    nashGap R (algFullIter R τ (fun _ ↦ β) π₁ K) ≤
      (1 - β) ^ K * stratLyap R τ π₁ +
        τ * (Fintype.card ι : ℝ) * Real.log (maxActions A) +
        (Fintype.card ι : ℝ) * ‖R‖ ^ 2 * β / τ := by
  have hquad_le :
      (∑ k ∈ Finset.range K, β ^ 2 * ∏ _j ∈ Finset.Ico (k + 1) K, (1 - β)) ≤ β := by
    induction K with
    | zero => simp [hβ.1.le]
    | succ K ih =>
      rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one]
      have hsub :
          (∑ k ∈ Finset.range K, β ^ 2 * ∏ _j ∈ Finset.Ico (k + 1) (K + 1), (1 - β)) =
            (1 - β) * ∑ k ∈ Finset.range K, β ^ 2 * ∏ _j ∈ Finset.Ico (k + 1) K, (1 - β) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [Finset.prod_Ico_succ_top hk]
        ring
      rw [hsub]
      have hmul := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hβ.2.le)
      linarith
  have hβ_cc : ∀ k : ℕ, (fun _ : ℕ ↦ β) (k + 1) ∈ Set.Icc 0 1 := fun _ ↦ ⟨hβ.1.le, hβ.2.le⟩
  have hgap := nashGap_le_stratLyap_aux hR hτ.le
    (isProbDist_algFullIter R τ (β := fun _ ↦ β) hβ_cc hπ₁ K)
  have hunroll := stratLyap_algFullIter_unroll hR hτ (β := fun _ ↦ β) hβ_cc hπ₁ K
  have hprod : ∏ _j ∈ Finset.range K, (1 - β) = (1 - β) ^ K := by
    rw [Finset.prod_const, Finset.card_range]
  have h1m : 1 - (1 - β) ^ K ≤ 1 := by
    linarith [pow_nonneg (sub_nonneg.mpr hβ.2.le) K]
  have hc1_nonneg : 0 ≤ (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hτ.le) log_maxActions_nonneg
  rw [hprod] at hunroll
  have hc2_nonneg : 0 ≤ (Fintype.card ι : ℝ) * ‖R‖ ^ 2 / τ := by positivity
  have hc1_bd := mul_le_mul_of_nonneg_left h1m hc1_nonneg
  have hc2_bd := mul_le_mul_of_nonneg_left hquad_le hc2_nonneg
  have hfinal :
      (1 - β) ^ K * stratLyap R τ π₁ +
        (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) * 1 +
        ((Fintype.card ι : ℝ) * ‖R‖ ^ 2 / τ) * β =
      (1 - β) ^ K * stratLyap R τ π₁ +
        τ * (Fintype.card ι : ℝ) * Real.log (maxActions A) +
        (Fintype.card ι : ℝ) * ‖R‖ ^ 2 * β / τ := by
    ring
  linarith

private lemma one_sub_mul_le_rpow_of_le_one {x p : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hp : 1 ≤ p) :
    1 - p * (1 - x) ≤ x ^ p := by
  have hdiff : Differentiable ℝ (fun u : ℝ ↦ u ^ p) := fun u ↦
    (Real.hasDerivAt_rpow_const (Or.inr hp)).differentiableAt
  have hderiv_le : ∀ u ∈ interior (Set.Icc x 1), deriv (fun t : ℝ ↦ t ^ p) u ≤ p := by
    intro u hu
    rw [interior_Icc] at hu
    rw [(Real.hasDerivAt_rpow_const (Or.inr hp)).deriv]
    have hpow : u ^ (p - 1) ≤ 1 :=
      Real.rpow_le_one (hx0.le.trans hu.1.le) hu.2.le (sub_nonneg.mpr hp)
    nlinarith [show 0 ≤ p by linarith]
  have hmvt := (convex_Icc x 1).image_sub_le_mul_sub_of_deriv_le hdiff.continuous.continuousOn
    hdiff.differentiableOn hderiv_le x (Set.left_mem_Icc.mpr hx1) 1 (Set.right_mem_Icc.mpr hx1)
    hx1
  rw [Real.one_rpow] at hmvt
  linarith

private lemma prod_Ico_div_succ {β : ℝ} {a b : ℕ} (hab : a ≤ b) :
    ∏ j ∈ Finset.Ico a b, ((j + 1 : ℝ) ^ β / (j + 2 : ℝ) ^ β) =
      ((a + 1 : ℝ) ^ β) / ((b + 1 : ℝ) ^ β) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0
    simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp [div_self (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (b + 1 + 1 : ℝ)) β).ne']
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      rw [Finset.prod_Ico_succ_top hab', ih hab']
      have hb1 : ((b + 1 : ℝ) ^ β) ≠ 0 :=
        (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (b + 1 : ℝ)) β).ne'
      have heq2 : ((b : ℝ) + 2 : ℝ) = ((b + 1 : ℕ) + 1 : ℝ) := by push_cast; ring
      rw [heq2, div_mul_div_cancel₀ hb1]

private lemma prod_Ico_one_sub_invLinear_le {β : ℝ} (hβ1 : 1 < β) (hβ2 : β ≤ 2)
    {a b : ℕ} (hab : a ≤ b) :
    ∏ j ∈ Finset.Ico a b, (1 - β / ((j : ℝ) + 2)) ≤
      ((a + 1 : ℝ) ^ β) / ((b + 1 : ℝ) ^ β) := by
  have hterm : ∀ j : ℕ, 0 ≤ 1 - β / ((j : ℝ) + 2) := fun j ↦ by
    have hj : (2 : ℝ) ≤ (j : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hle : ∀ j : ℕ,
      1 - β / ((j : ℝ) + 2) ≤ ((j + 1 : ℝ) ^ β) / ((j + 2 : ℝ) ^ β) := fun j ↦ by
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hx0 : 0 < ((j : ℝ) + 1) / ((j : ℝ) + 2) := div_pos hj1 hj2
    have hx1 : ((j : ℝ) + 1) / ((j : ℝ) + 2) ≤ 1 := (div_le_one hj2).mpr (by linarith)
    have hbern := one_sub_mul_le_rpow_of_le_one hx0 hx1 hβ1.le
    have h1x : 1 - β * (1 - ((j : ℝ) + 1) / ((j : ℝ) + 2)) = 1 - β / ((j : ℝ) + 2) := by
      field_simp [hj2.ne']
      ring
    rw [h1x, Real.div_rpow hj1.le hj2.le] at hbern
    simpa [Nat.cast_add] using hbern
  have hprod_le :
      ∏ j ∈ Finset.Ico a b, (1 - β / ((j : ℝ) + 2)) ≤
        ∏ j ∈ Finset.Ico a b, ((j + 1 : ℝ) ^ β / (j + 2 : ℝ) ^ β) :=
    Finset.prod_le_prod₀ (fun j _ ↦ hterm j) (fun j _ ↦ hle j)
  exact hprod_le.trans_eq (prod_Ico_div_succ hab)

private lemma invLinear_rpow_diff_ge {β : ℝ} (hβ1 : 1 < β) (hβ2 : β ≤ 2) (k : ℕ) :
    (β - 1) * ((k + 2 : ℝ) ^ (β - 2)) ≤ (k + 2 : ℝ) ^ (β - 1) - (k + 1 : ℝ) ^ (β - 1) := by
  set a : ℝ := (k + 1 : ℝ)
  have ha0 : 0 < a := by positivity
  have hab : a ≤ a + 1 := by linarith
  have hf_cont : ContinuousOn (fun u : ℝ ↦ u ^ (β - 1)) (Set.Icc a (a + 1)) :=
    ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (by linarith [hu.1])
  have hf_diff :
      DifferentiableOn ℝ (fun u : ℝ ↦ u ^ (β - 1)) (interior (Set.Icc a (a + 1))) := by
    intro u hu
    rw [interior_Icc] at hu
    have hu0 : (u : ℝ) ≠ 0 := by linarith [hu.1]
    exact (Real.hasDerivAt_rpow_const (p := β - 1)
      (Or.inl hu0)).differentiableAt.differentiableWithinAt
  have hderiv_ge : ∀ u ∈ interior (Set.Icc a (a + 1)),
      (β - 1) * (a + 1) ^ (β - 2) ≤ deriv (fun t : ℝ ↦ t ^ (β - 1)) u := by
    intro u hu
    rw [interior_Icc] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hder := (Real.hasDerivAt_rpow_const (p := β - 1) (Or.inl hu0.ne')).deriv
    rw [hder, show (β - 1) - 1 = β - 2 by ring]
    have hpow : (a + 1) ^ (β - 2) ≤ u ^ (β - 2) :=
      Real.rpow_le_rpow_of_nonpos hu0 hu.2.le (by linarith)
    exact mul_le_mul_of_nonneg_left hpow (by linarith)
  have hmvt := (convex_Icc a (a + 1)).mul_sub_le_image_sub_of_le_deriv hf_cont hf_diff hderiv_ge
    a (Set.left_mem_Icc.mpr hab) (a + 1) (Set.right_mem_Icc.mpr hab) hab
  have ha1 : a + 1 = (k + 2 : ℝ) := by simp [a]; ring
  rw [ha1, show (k + 2 : ℝ) - (k + 1 : ℝ) = 1 by ring, mul_one] at hmvt
  exact hmvt

/-- Finite-sample Nash gap bound for full-information dynamics with repaired inverse-linear
stepsize `\label{ThmFullInfoPoly}(b)`. -/
theorem nashGap_algFullIter_invLinear_le {ι : Type*} {A : ι → Type*}
    [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [DecidableEq ι] [∀ i, DecidableEq (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ β : ℝ} (hτ : 0 < τ) (hβ : β ∈ Set.Ioc 1 2)
    {π₁ : ∀ i, A i → ℝ} (hπ₁ : ∀ i, IsProbDist (π₁ i)) {K : ℕ} (hK : 1 ≤ K) :
    nashGap R (algFullIter R τ (fun m ↦ β / ((m : ℝ) + 1)) π₁ K) ≤
      stratLyap R τ π₁ / ((K + 1 : ℝ) ^ β) +
        8 * (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) +
        4 * (Fintype.card ι : ℝ) * ‖R‖ ^ 2 * β ^ 2 / (τ * (β - 1) * (K : ℝ)) := by
  let sched : ℕ → ℝ := fun m ↦ β / ((m : ℝ) + 1)
  have hβ_cc : ∀ k : ℕ, sched (k + 1) ∈ Set.Icc 0 1 := fun k ↦ by
    have hk : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
      push_cast; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    refine ⟨div_nonneg (by linarith [hβ.1]) (by linarith), ?_⟩
    rw [div_le_one (by linarith)]
    linarith [hβ.2]
  have hgap := nashGap_le_stratLyap_aux hR hτ.le (isProbDist_algFullIter R τ hβ_cc hπ₁ K)
  have hunroll := stratLyap_algFullIter_unroll hR hτ hβ_cc hπ₁ K
  have hsched_eq : ∀ k : ℕ, sched (k + 1) = β / ((k : ℝ) + 2) := fun k ↦ by
    simp only [sched, Nat.cast_add, Nat.cast_one]; ring
  have hprod_le : ∏ j ∈ Finset.range K, (1 - sched (j + 1)) ≤ 1 / ((K + 1 : ℝ) ^ β) := by
    simp_rw [hsched_eq]
    have hp := prod_Ico_one_sub_invLinear_le hβ.1 hβ.2 (Nat.zero_le K)
    simpa [Nat.Ico_zero_eq_range] using hp
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.range K, (1 - sched (j + 1)) :=
    Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hβ_cc j).2
  have hV1_nn : 0 ≤ stratLyap R τ π₁ := stratLyap_nonneg hR hτ.le hπ₁
  have hterm1 : (∏ j ∈ Finset.range K, (1 - sched (j + 1))) * stratLyap R τ π₁ ≤
      stratLyap R τ π₁ / ((K + 1 : ℝ) ^ β) := by
    calc
      (∏ j ∈ Finset.range K, (1 - sched (j + 1))) * stratLyap R τ π₁
          ≤ (1 / ((K + 1 : ℝ) ^ β)) * stratLyap R τ π₁ :=
            mul_le_mul_of_nonneg_right hprod_le hV1_nn
      _ = stratLyap R τ π₁ / ((K + 1 : ℝ) ^ β) := by ring
  have hc1_nn : 0 ≤ (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hτ.le) log_maxActions_nonneg
  have hterm2 : (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) *
        (1 - ∏ j ∈ Finset.range K, (1 - sched (j + 1))) ≤
      8 * (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) := by
    have h1m : 1 - ∏ j ∈ Finset.range K, (1 - sched (j + 1)) ≤ 8 := by linarith
    calc
      (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) *
          (1 - ∏ j ∈ Finset.range K, (1 - sched (j + 1)))
          ≤ (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) * 8 :=
            mul_le_mul_of_nonneg_left h1m hc1_nn
      _ = 8 * (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) := by ring
  have hquad_sum_le :
      (∑ k ∈ Finset.range K,
          (sched (k + 1)) ^ 2 * ∏ j ∈ Finset.Ico (k + 1) K, (1 - sched (j + 1))) ≤
        4 * β ^ 2 / ((β - 1) * (K : ℝ)) := by
    have hterm_le : ∀ k ∈ Finset.range K,
        (sched (k + 1)) ^ 2 * ∏ j ∈ Finset.Ico (k + 1) K, (1 - sched (j + 1)) ≤
          (β ^ 2 / ((K + 1 : ℝ) ^ β)) * (k + 2 : ℝ) ^ (β - 2) := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [hsched_eq k]
      have hsub_prod :
          ∏ j ∈ Finset.Ico (k + 1) K, (1 - β / ((j : ℝ) + 2)) ≤
            ((k + 2 : ℝ) ^ β) / ((K + 1 : ℝ) ^ β) := by
        have hp := prod_Ico_one_sub_invLinear_le hβ.1 hβ.2 (Nat.succ_le_of_lt hk)
        refine hp.trans_eq ?_
        push_cast
        ring_nf
      have hhk2 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
      have hpow_eq : (β / ((k : ℝ) + 2)) ^ 2 * (((k + 2 : ℝ) ^ β) / ((K + 1 : ℝ) ^ β)) =
          (β ^ 2 / ((K + 1 : ℝ) ^ β)) * (k + 2 : ℝ) ^ (β - 2) := by
        have hsub2 : ((k + 2 : ℝ) ^ (β - 2)) = (k + 2 : ℝ) ^ β / (k + 2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_sub hhk2 β 2
        rw [hsub2, Real.rpow_two, div_pow]
        have hk2_eq : ((k : ℝ) + 2) = (k + 2 : ℝ) := by ring
        rw [hk2_eq]
        field_simp [hhk2.ne']
      calc
        (β / ((k : ℝ) + 2)) ^ 2 * ∏ j ∈ Finset.Ico (k + 1) K, (1 - sched (j + 1))
            = (β / ((k : ℝ) + 2)) ^ 2 * ∏ j ∈ Finset.Ico (k + 1) K, (1 - β / ((j : ℝ) + 2)) := by
              simp_rw [hsched_eq]
        _ ≤ (β / ((k : ℝ) + 2)) ^ 2 * (((k + 2 : ℝ) ^ β) / ((K + 1 : ℝ) ^ β)) :=
              mul_le_mul_of_nonneg_left hsub_prod (sq_nonneg _)
        _ = (β ^ 2 / ((K + 1 : ℝ) ^ β)) * (k + 2 : ℝ) ^ (β - 2) := hpow_eq
    have hsum_mvt :
        (β - 1) * ∑ k ∈ Finset.range K, (k + 2 : ℝ) ^ (β - 2) ≤ (K + 1 : ℝ) ^ (β - 1) := by
      rw [Finset.mul_sum]
      calc
        ∑ k ∈ Finset.range K, (β - 1) * (k + 2 : ℝ) ^ (β - 2)
            ≤ ∑ k ∈ Finset.range K, ((k + 2 : ℝ) ^ (β - 1) - (k + 1 : ℝ) ^ (β - 1)) :=
              Finset.sum_le_sum fun k _ ↦ invLinear_rpow_diff_ge hβ.1 hβ.2 k
        _ = (K + 1 : ℝ) ^ (β - 1) - 1 := by
              have htel := Finset.sum_range_sub (fun k : ℕ ↦ (k + 1 : ℝ) ^ (β - 1)) K
              have h2 : (1 : ℝ) + 1 = 2 := by norm_num
              simpa [Nat.cast_add, Nat.cast_one, add_assoc, h2] using htel
        _ ≤ (K + 1 : ℝ) ^ (β - 1) := by linarith
    have hβm1 : 0 < β - 1 := by linarith [hβ.1]
    have hsum_rpow :
        ∑ k ∈ Finset.range K, (k + 2 : ℝ) ^ (β - 2) ≤ (K + 1 : ℝ) ^ (β - 1) / (β - 1) :=
      (le_div_iff₀ hβm1).mpr (by simpa [mul_comm] using hsum_mvt)
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hK1pos : (0 : ℝ) < (K + 1 : ℝ) := by linarith
    have hdiv_rpow : (K + 1 : ℝ) ^ (β - 1) / (K + 1 : ℝ) ^ β = 1 / (K + 1 : ℝ) := by
      rw [Real.rpow_sub hK1pos β 1, Real.rpow_one]
      have hpne : ((K + 1 : ℝ) ^ β) ≠ 0 := (Real.rpow_pos_of_pos hK1pos β).ne'
      field_simp [hpne, hK1pos.ne']
    calc
      ∑ k ∈ Finset.range K,
          (sched (k + 1)) ^ 2 * ∏ j ∈ Finset.Ico (k + 1) K, (1 - sched (j + 1))
          ≤ ∑ k ∈ Finset.range K, (β ^ 2 / ((K + 1 : ℝ) ^ β)) * (k + 2 : ℝ) ^ (β - 2) :=
            Finset.sum_le_sum hterm_le
      _ = (β ^ 2 / ((K + 1 : ℝ) ^ β)) * ∑ k ∈ Finset.range K, (k + 2 : ℝ) ^ (β - 2) := by
            rw [← Finset.mul_sum]
      _ ≤ (β ^ 2 / ((K + 1 : ℝ) ^ β)) * ((K + 1 : ℝ) ^ (β - 1) / (β - 1)) :=
            mul_le_mul_of_nonneg_left hsum_rpow (by positivity)
      _ = β ^ 2 / ((β - 1) * (K + 1 : ℝ)) := by
            rw [div_mul_div_comm, mul_comm ((K + 1 : ℝ) ^ β) (β - 1), ← div_mul_div_comm,
              hdiv_rpow]
            field_simp [hβm1.ne', hK1pos.ne']
      _ ≤ β ^ 2 / ((β - 1) * (K : ℝ)) := by
            refine div_le_div_of_nonneg_left (sq_nonneg β) (mul_pos hβm1 hKpos) ?_
            exact mul_le_mul_of_nonneg_left (by linarith) hβm1.le
      _ ≤ 4 * β ^ 2 / ((β - 1) * (K : ℝ)) := by
            refine div_le_div_of_nonneg_right ?_ (mul_pos hβm1 hKpos).le
            nlinarith [sq_nonneg β]
  have hc2_nn : 0 ≤ (Fintype.card ι : ℝ) * ‖R‖ ^ 2 / τ := by positivity
  have hterm3 : ((Fintype.card ι : ℝ) * ‖R‖ ^ 2 / τ) *
        ∑ k ∈ Finset.range K,
          (sched (k + 1)) ^ 2 * ∏ j ∈ Finset.Ico (k + 1) K, (1 - sched (j + 1)) ≤
      4 * (Fintype.card ι : ℝ) * ‖R‖ ^ 2 * β ^ 2 / (τ * (β - 1) * (K : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left hquad_sum_le hc2_nn).trans_eq ?_
    field_simp [hτ.ne']
  linarith

private lemma invPoly_integral_step {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {a : ℝ} (ha : 1 ≤ a) :
    ((a + 1) ^ (1 - η) - a ^ (1 - η)) / (1 - η) ≤ 1 / (a ^ η) := by
  have ha0 : 0 < a := by linarith
  have hab : a ≤ a + 1 := by linarith
  have hf_cont : ContinuousOn (fun u : ℝ ↦ u ^ (1 - η)) (Set.Icc a (a + 1)) :=
    ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (by linarith [hu.1])
  have hf_diff :
      DifferentiableOn ℝ (fun u : ℝ ↦ u ^ (1 - η)) (interior (Set.Icc a (a + 1))) := by
    intro u hu
    rw [interior_Icc] at hu
    have hu0 : (u : ℝ) ≠ 0 := by linarith [hu.1]
    exact (Real.hasDerivAt_rpow_const (p := 1 - η)
      (Or.inl hu0)).differentiableAt.differentiableWithinAt
  have hderiv_le : ∀ u ∈ interior (Set.Icc a (a + 1)),
      deriv (fun t : ℝ ↦ t ^ (1 - η)) u ≤ (1 - η) * a ^ (-η) := by
    intro u hu
    rw [interior_Icc] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    rw [(Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hu0.ne')).deriv,
      show (1 - η) - 1 = -η by ring]
    have hpow : u ^ (-η) ≤ a ^ (-η) := Real.rpow_le_rpow_of_nonpos ha0 hu.1.le (by linarith)
    exact mul_le_mul_of_nonneg_left hpow (by linarith)
  have hmvt := (convex_Icc a (a + 1)).image_sub_le_mul_sub_of_deriv_le hf_cont hf_diff hderiv_le
    a (Set.left_mem_Icc.mpr hab) (a + 1) (Set.right_mem_Icc.mpr hab) hab
  rw [show (a + 1) - a = 1 by ring, mul_one, Real.rpow_neg ha0.le, ← one_div, mul_comm] at hmvt
  exact (div_le_iff₀ (by linarith)).mpr hmvt

private lemma invPoly_czdm_step {β η : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη0 : 0 < η)
    (hη1 : η < 1) {a : ℝ} (ha1 : 1 ≤ a) (ha : (2 * η / β) ^ (1 / (1 - η)) ≤ a) :
    (1 - β / ((a + 1) ^ η)) * (2 * β / (a ^ η)) + (β / ((a + 1) ^ η)) ^ 2 ≤
      2 * β / ((a + 1) ^ η) := by
  have ha0 : 0 < a := by linarith
  have ha1_pos : 0 < a + 1 := by linarith
  have hab : a ≤ a + 1 := by linarith
  have hf_cont : ContinuousOn (fun u : ℝ ↦ u ^ η) (Set.Icc a (a + 1)) :=
    ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (by linarith [hu.1])
  have hf_diff : DifferentiableOn ℝ (fun u : ℝ ↦ u ^ η) (interior (Set.Icc a (a + 1))) := by
    intro u hu
    rw [interior_Icc] at hu
    have hu0 : (u : ℝ) ≠ 0 := by linarith [hu.1]
    exact (Real.hasDerivAt_rpow_const (p := η)
      (Or.inl hu0)).differentiableAt.differentiableWithinAt
  have hderiv_le : ∀ u ∈ interior (Set.Icc a (a + 1)),
      deriv (fun t : ℝ ↦ t ^ η) u ≤ η * a ^ (η - 1) := by
    intro u hu
    rw [interior_Icc] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    rw [(Real.hasDerivAt_rpow_const (p := η) (Or.inl hu0.ne')).deriv]
    have hpow : u ^ (η - 1) ≤ a ^ (η - 1) :=
      Real.rpow_le_rpow_of_nonpos ha0 hu.1.le (by linarith)
    exact mul_le_mul_of_nonneg_left hpow hη0.le
  have hdiff_pow : (a + 1) ^ η - a ^ η ≤ η * a ^ (η - 1) := by
    have hmvt := (convex_Icc a (a + 1)).image_sub_le_mul_sub_of_deriv_le hf_cont hf_diff hderiv_le
      a (Set.left_mem_Icc.mpr hab) (a + 1) (Set.right_mem_Icc.mpr hab) hab
    simpa [show a + 1 - a = 1 by ring] using hmvt
  have hk0_pow : 2 * η / β ≤ a ^ (1 - η) := by
    have h1mη : 0 < 1 - η := by linarith
    have hp := Real.rpow_le_rpow (by positivity) ha h1mη.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1mη.ne', Real.rpow_one] at hp
    exact hp
  have hcond : 2 * η * a ^ (η - 1) ≤ β := by
    have hmul := mul_le_mul_of_nonneg_right hk0_pow (Real.rpow_pos_of_pos ha0 (η - 1)).le
    rw [← Real.rpow_add ha0, show (1 - η) + (η - 1) = 0 by ring, Real.rpow_zero] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul hβ0.le
    have hlhs : β * (2 * η / β * a ^ (η - 1)) = 2 * η * a ^ (η - 1) := by
      field_simp [hβ0.ne']
    linarith
  set A : ℝ := a ^ η
  set B : ℝ := (a + 1) ^ η
  have hA0 : 0 < A := Real.rpow_pos_of_pos ha0 η
  have hB0 : 0 < B := Real.rpow_pos_of_pos ha1_pos η
  have hAB : A ≤ B := Real.rpow_le_rpow ha0.le hab hη0.le
  have hkey : 2 * B * (B - A) ≤ β * (2 * B - A) := by
    calc
      2 * B * (B - A) ≤ 2 * B * (η * a ^ (η - 1)) :=
        mul_le_mul_of_nonneg_left hdiff_pow (by positivity)
      _ = (2 * η * a ^ (η - 1)) * B := by ring
      _ ≤ β * B := mul_le_mul_of_nonneg_right hcond hB0.le
      _ ≤ β * (2 * B - A) := mul_le_mul_of_nonneg_left (by linarith) hβ0.le
  rw [← sub_nonneg]
  have hid :
      2 * β / B - ((1 - β / B) * (2 * β / A) + (β / B) ^ 2) =
        β * (β * (2 * B - A) - 2 * B * (B - A)) / (A * B ^ 2) := by
    field_simp [hA0.ne', hB0.ne']
    ring
  rw [hid]
  exact div_nonneg (mul_nonneg hβ0.le (sub_nonneg.mpr hkey)) (by positivity)

/-- Finite-sample Nash gap bound for full-information dynamics with repaired inverse-polynomial
stepsize `\label{ThmFullInfoPoly}(c)`. -/
theorem nashGap_algFullIter_invPoly_le {ι : Type*} {A : ι → Type*}
    [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [DecidableEq ι] [∀ i, DecidableEq (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ β η : ℝ} (hτ : 0 < τ) (hβ : β ∈ Set.Ioo 0 1) (hη : η ∈ Set.Ioo 0 1)
    {k₀ : ℕ} (hk₀ : (2 * η / β) ^ (1 / (1 - η)) ≤ (k₀ + 1 : ℝ))
    {π₁ : ∀ i, A i → ℝ} (hπ₁ : ∀ i, IsProbDist (π₁ i)) (K : ℕ) :
    nashGap R (algFullIter R τ (fun m ↦ β / ((m + k₀ : ℝ) ^ η)) π₁ K) ≤
      Real.exp (-(β / (1 - η)) *
        (((K + k₀ + 1 : ℝ) ^ (1 - η)) - ((1 + k₀ : ℝ) ^ (1 - η)))) *
          stratLyap R τ π₁ +
        (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) +
        2 * (Fintype.card ι : ℝ) * ‖R‖ ^ 2 * β / (τ * ((K + k₀ : ℝ) ^ η)) := by
  let sched : ℕ → ℝ := fun m ↦ β / ((m + k₀ : ℝ) ^ η)
  have hbase_ge : ∀ m : ℕ, 1 ≤ ((m + 1 : ℕ) + k₀ : ℝ) := fun m ↦ by
    push_cast
    linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m, show (0 : ℝ) ≤ k₀ from Nat.cast_nonneg k₀]
  have hβ_cc : ∀ k : ℕ, sched (k + 1) ∈ Set.Icc 0 1 := fun k ↦ by
    have hpow : 1 ≤ ((k + 1 : ℕ) + k₀ : ℝ) ^ η := Real.one_le_rpow (hbase_ge k) hη.1.le
    refine ⟨div_nonneg hβ.1.le (by positivity), ?_⟩
    rw [div_le_one (by positivity)]
    linarith [hβ.2]
  have hquad_pos : ∀ k : ℕ,
      (∑ m ∈ Finset.range (k + 1),
          (sched (m + 1)) ^ 2 * ∏ j ∈ Finset.Ico (m + 1) (k + 1), (1 - sched (j + 1))) ≤
        2 * sched (k + 1) := by
    intro k
    induction k with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Finset.Ico_self,
        Finset.prod_empty, mul_one]
      have hs0 := (hβ_cc 0).1
      have hs1 := (hβ_cc 0).2
      nlinarith
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one]
      have hsub :
          (∑ m ∈ Finset.range (k + 1),
              (sched (m + 1)) ^ 2 *
                ∏ j ∈ Finset.Ico (m + 1) (k + 1 + 1), (1 - sched (j + 1))) =
            (1 - sched (k + 1 + 1)) *
              ∑ m ∈ Finset.range (k + 1),
                (sched (m + 1)) ^ 2 *
                  ∏ j ∈ Finset.Ico (m + 1) (k + 1), (1 - sched (j + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        rw [Finset.prod_Ico_succ_top hm]
        ring
      rw [hsub]
      have hmul := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hβ_cc (k + 1)).2)
      have ha_le : (2 * η / β) ^ (1 / (1 - η)) ≤ ((k + 1 : ℕ) + k₀ : ℝ) :=
        hk₀.trans (by push_cast; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
      have hstep := invPoly_czdm_step hβ.1 hβ.2 hη.1 hη.2 (hbase_ge k) ha_le
      have hsc_k1 : sched (k + 1) = β / (((k + 1 : ℕ) + k₀ : ℝ) ^ η) := rfl
      have hsc_k2 : sched (k + 1 + 1) = β / ((((k + 1 : ℕ) + k₀ : ℝ) + 1) ^ η) := by
        simp only [sched, Nat.cast_add, Nat.cast_one]; ring_nf
      rw [hsc_k1, hsc_k2, mul_div_assoc' (2 : ℝ)] at hmul
      rw [hsc_k2, mul_div_assoc' (2 : ℝ)]
      linarith
  have hquad_le :
      (∑ m ∈ Finset.range K,
          (sched (m + 1)) ^ 2 * ∏ j ∈ Finset.Ico (m + 1) K, (1 - sched (j + 1))) ≤
        2 * β / ((K + k₀ : ℝ) ^ η) := by
    cases K with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_add]
      exact div_nonneg (mul_nonneg zero_le_two hβ.1.le)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    | succ k =>
      have hk := hquad_pos k
      simpa [sched, Nat.cast_add, Nat.cast_one, mul_div_assoc'] using hk
  have hgap := nashGap_le_stratLyap_aux hR hτ.le (isProbDist_algFullIter R τ hβ_cc hπ₁ K)
  have hunroll := stratLyap_algFullIter_unroll hR hτ hβ_cc hπ₁ K
  have hprod_le :
      ∏ j ∈ Finset.range K, (1 - sched (j + 1)) ≤
        Real.exp (-(β / (1 - η)) *
          (((K + k₀ + 1 : ℝ) ^ (1 - η)) - ((1 + k₀ : ℝ) ^ (1 - η)))) := by
    have h1 : ∏ j ∈ Finset.range K, (1 - sched (j + 1)) ≤
        ∏ j ∈ Finset.range K, Real.exp (-sched (j + 1)) :=
      Finset.prod_le_prod₀ (fun j _ ↦ sub_nonneg.mpr (hβ_cc j).2) fun j _ ↦ by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-sched (j + 1))
    have h2 : ∏ j ∈ Finset.range K, Real.exp (-sched (j + 1)) =
        Real.exp (-∑ j ∈ Finset.range K, sched (j + 1)) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
    have hsum_int :
        (β / (1 - η)) * (((K + k₀ + 1 : ℝ) ^ (1 - η)) - ((1 + k₀ : ℝ) ^ (1 - η))) ≤
          ∑ j ∈ Finset.range K, sched (j + 1) := by
      have htel :
          ((K + k₀ + 1 : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η)) / (1 - η) ≤
            ∑ j ∈ Finset.range K, 1 / (((j + 1 : ℕ) + k₀ : ℝ) ^ η) := by
        have hstep :
            ∑ j ∈ Finset.range K,
                ((((j + 1 : ℕ) + k₀ : ℝ) + 1) ^ (1 - η) -
                  ((j + 1 : ℕ) + k₀ : ℝ) ^ (1 - η)) / (1 - η) ≤
              ∑ j ∈ Finset.range K, 1 / (((j + 1 : ℕ) + k₀ : ℝ) ^ η) :=
          Finset.sum_le_sum fun j _ ↦ invPoly_integral_step hη.1 hη.2 (hbase_ge j)
        have htel' :
            (∑ j ∈ Finset.range K,
                ((((j + 1 : ℕ) + k₀ : ℝ) + 1) ^ (1 - η) -
                  ((j + 1 : ℕ) + k₀ : ℝ) ^ (1 - η)) / (1 - η)) =
              ((K + k₀ + 1 : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η)) / (1 - η) := by
          simp_rw [← Finset.sum_div]
          congr 1
          have hsub := Finset.sum_range_sub (fun j : ℕ ↦ ((j + 1 + k₀ : ℝ) ^ (1 - η))) K
          simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] using hsub
        rw [← htel']
        exact hstep
      have hmul := mul_le_mul_of_nonneg_left htel hβ.1.le
      have hlhs : β * (((K + k₀ + 1 : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η)) / (1 - η)) =
          (β / (1 - η)) * (((K + k₀ + 1 : ℝ) ^ (1 - η)) - ((1 + k₀ : ℝ) ^ (1 - η))) := by
        ring
      have hrhs : β * ∑ j ∈ Finset.range K, 1 / (((j + 1 : ℕ) + k₀ : ℝ) ^ η) =
          ∑ j ∈ Finset.range K, sched (j + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [sched, mul_one_div]
      rw [hlhs, hrhs] at hmul
      exact hmul
    rw [h2] at h1
    exact h1.trans (Real.exp_le_exp.mpr (by linarith))
  have hV1_nn : 0 ≤ stratLyap R τ π₁ := stratLyap_nonneg hR hτ.le hπ₁
  have hterm1 : (∏ j ∈ Finset.range K, (1 - sched (j + 1))) * stratLyap R τ π₁ ≤
      Real.exp (-(β / (1 - η)) *
        (((K + k₀ + 1 : ℝ) ^ (1 - η)) - ((1 + k₀ : ℝ) ^ (1 - η)))) * stratLyap R τ π₁ :=
    mul_le_mul_of_nonneg_right hprod_le hV1_nn
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.range K, (1 - sched (j + 1)) :=
    Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hβ_cc j).2
  have hc1_nn : 0 ≤ (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hτ.le) log_maxActions_nonneg
  have hterm2 : (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) *
        (1 - ∏ j ∈ Finset.range K, (1 - sched (j + 1))) ≤
      (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) := by
    have h1m : 1 - ∏ j ∈ Finset.range K, (1 - sched (j + 1)) ≤ 1 := by linarith
    calc
      (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) *
          (1 - ∏ j ∈ Finset.range K, (1 - sched (j + 1)))
          ≤ (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) * 1 :=
            mul_le_mul_of_nonneg_left h1m hc1_nn
      _ = (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) := mul_one _
  have hc2_nn : 0 ≤ (Fintype.card ι : ℝ) * ‖R‖ ^ 2 / τ := by positivity
  have hterm3 : ((Fintype.card ι : ℝ) * ‖R‖ ^ 2 / τ) *
        ∑ m ∈ Finset.range K,
          (sched (m + 1)) ^ 2 * ∏ j ∈ Finset.Ico (m + 1) K, (1 - sched (j + 1)) ≤
      2 * (Fintype.card ι : ℝ) * ‖R‖ ^ 2 * β / (τ * ((K + k₀ : ℝ) ^ η)) := by
    refine (mul_le_mul_of_nonneg_left hquad_le hc2_nn).trans_eq ?_
    ring
  linarith

end DiscreteUnrollingAndThmFullInfoPoly

/-! ### 3. Repaired Iteration Complexity Bounds (`CorFullInfoPoly`, `ThmFullInfo`) -/

section IterationComplexity

private lemma log_maxActions_pos_of_two_le {ι : Type*} {A : ι → Type*}
    [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)] (hAmax : 2 ≤ maxActions A) :
    0 < Real.log (maxActions A) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < maxActions A))

/-- Repaired iteration complexity bound for full-information dynamics with constant stepsize
`\label{CorFullInfoPoly}(a)`. -/
theorem corFullInfoPoly_const {ι : Type*} {A : ι → Type*}
    [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [DecidableEq ι] [∀ i, DecidableEq (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    (hAmax : 2 ≤ maxActions A) (hRnorm : 0 < ‖R‖)
    {ε : ℝ} (hε : 0 < ε) {π₁ : ∀ i, A i → ℝ} (hπ₁ : ∀ i, IsProbDist (π₁ i))
    (hβ1 : ε ^ 2 / (9 * (Fintype.card ι : ℝ) ^ 2 * ‖R‖ ^ 2 * Real.log (maxActions A)) < 1)
    {K : ℕ}
    (hK : (9 * (Fintype.card ι : ℝ) ^ 2 * ‖R‖ ^ 2 * Real.log (maxActions A) / ε ^ 2) *
      max 0 (Real.log (3 * stratLyap R
        (ε / (3 * (Fintype.card ι : ℝ) * Real.log (maxActions A))) π₁ / ε)) ≤ (K : ℝ)) :
    nashGap R (algFullIter R (ε / (3 * (Fintype.card ι : ℝ) * Real.log (maxActions A)))
      (fun _ ↦ ε ^ 2 / (9 * (Fintype.card ι : ℝ) ^ 2 * ‖R‖ ^ 2 * Real.log (maxActions A)))
      π₁ K) ≤ ε := by
  set N : ℝ := (Fintype.card ι : ℝ)
  set L : ℝ := Real.log (maxActions A)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hL : 0 < L := log_maxActions_pos_of_two_le hAmax
  set τ : ℝ := ε / (3 * N * L)
  set β : ℝ := ε ^ 2 / (9 * N ^ 2 * ‖R‖ ^ 2 * L)
  have hτ : 0 < τ := by positivity
  have hβ0 : 0 < β := by positivity
  have hmain := nashGap_algFullIter_const_le hR hτ ⟨hβ0, hβ1⟩ hπ₁ K
  have h2 : τ * N * L = ε / 3 := by
    dsimp only [τ]
    field_simp [hN.ne', hL.ne']
  have h3 : N * ‖R‖ ^ 2 * β / τ = ε / 3 := by
    dsimp only [τ, β]
    field_simp [hN.ne', hL.ne', hRnorm.ne', hε.ne']
    ring
  set V₁ : ℝ := stratLyap R τ π₁
  have hV1_nn : 0 ≤ V₁ := stratLyap_nonneg hR hτ.le hπ₁
  have h1 : (1 - β) ^ K * V₁ ≤ ε / 3 := by
    by_cases hV : 3 * V₁ ≤ ε
    · have hpow : (1 - β) ^ K ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hβ1.le) (by linarith)
      calc
        (1 - β) ^ K * V₁ ≤ 1 * V₁ := mul_le_mul_of_nonneg_right hpow hV1_nn
        _ = V₁ := one_mul _
        _ ≤ ε / 3 := by linarith
    · push Not at hV
      have hV1_pos : 0 < V₁ := by linarith
      have hratio_gt : 1 < 3 * V₁ / ε := (one_lt_div hε).mpr hV
      have hlog_pos : 0 < Real.log (3 * V₁ / ε) := Real.log_pos hratio_gt
      have hmax : max 0 (Real.log (3 * V₁ / ε)) = Real.log (3 * V₁ / ε) :=
        max_eq_right hlog_pos.le
      have hinv_eq : 9 * N ^ 2 * ‖R‖ ^ 2 * L / ε ^ 2 = β⁻¹ := by
        dsimp only [β]
        field_simp [hN.ne', hL.ne', hRnorm.ne', hε.ne']
      have hK' : β⁻¹ * Real.log (3 * V₁ / ε) ≤ (K : ℝ) := by
        simpa only [hmax, hinv_eq] using hK
      have hmul_K : Real.log (3 * V₁ / ε) ≤ β * (K : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hK' hβ0.le
        simpa [← mul_assoc, mul_inv_cancel₀ hβ0.ne'] using hm
      have hexp1 : 1 - β ≤ Real.exp (-β) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-β)
      have hpow_exp : (1 - β) ^ K ≤ Real.exp (-(β * (K : ℝ))) := by
        calc
          (1 - β) ^ K ≤ (Real.exp (-β)) ^ K :=
            pow_le_pow_left₀ (sub_nonneg.mpr hβ1.le) hexp1 K
          _ = Real.exp (-(β * (K : ℝ))) := by
            rw [← Real.exp_nat_mul]
            ring_nf
      have hexp2 : Real.exp (-(β * (K : ℝ))) ≤ ε / (3 * V₁) := by
        have hle : Real.exp (-(β * (K : ℝ))) ≤ Real.exp (-Real.log (3 * V₁ / ε)) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_neg (Real.log _), Real.exp_log (by positivity), inv_div] at hle
        exact hle
      calc
        (1 - β) ^ K * V₁ ≤ (ε / (3 * V₁)) * V₁ :=
          mul_le_mul_of_nonneg_right (hpow_exp.trans hexp2) hV1_nn
        _ = ε / 3 := by field_simp [hV1_pos.ne']
  linarith

/-- Repaired iteration complexity bound for full-information dynamics with inverse-linear
stepsize `\label{CorFullInfoPoly}(b)` (using `V₁ / ε` scaling). -/
theorem corFullInfoPoly_invLinear {ι : Type*} {A : ι → Type*}
    [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [DecidableEq ι] [∀ i, DecidableEq (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    (hAmax : 2 ≤ maxActions A) {ε β : ℝ} (hε : 0 < ε) (hβ : β ∈ Set.Ioc 1 2)
    {π₁ : ∀ i, A i → ℝ} (hπ₁ : ∀ i, IsProbDist (π₁ i)) {K : ℕ}
    (hK : max 1 (max ((3 * stratLyap R
          (ε / (24 * (Fintype.card ι : ℝ) * Real.log (maxActions A))) π₁ / ε) ^ (1 / β))
        (288 * (Fintype.card ι : ℝ) ^ 2 * ‖R‖ ^ 2 * β ^ 2 * Real.log (maxActions A) /
          ((β - 1) * ε ^ 2))) ≤ (K : ℝ)) :
    nashGap R (algFullIter R (ε / (24 * (Fintype.card ι : ℝ) * Real.log (maxActions A)))
      (fun m ↦ β / ((m : ℝ) + 1)) π₁ K) ≤ ε := by
  set N : ℝ := (Fintype.card ι : ℝ)
  set L : ℝ := Real.log (maxActions A)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hL : 0 < L := log_maxActions_pos_of_two_le hAmax
  set τ : ℝ := ε / (24 * N * L)
  have hτ : 0 < τ := by positivity
  have hK1_real : (1 : ℝ) ≤ (K : ℝ) := (le_max_left _ _).trans hK
  have hK1 : 1 ≤ K := Nat.one_le_cast.mp hK1_real
  have hmain := nashGap_algFullIter_invLinear_le hR hτ hβ hπ₁ hK1
  have h2 : 8 * N * τ * L = ε / 3 := by
    dsimp only [τ]
    field_simp [hN.ne', hL.ne']
    ring
  set V₁ : ℝ := stratLyap R τ π₁
  have hV1_nn : 0 ≤ V₁ := stratLyap_nonneg hR hτ.le hπ₁
  have hβ0 : 0 < β := by linarith [hβ.1]
  have h1 : V₁ / ((K + 1 : ℝ) ^ β) ≤ ε / 3 := by
    have hK_v : (3 * V₁ / ε) ^ (1 / β) ≤ (K : ℝ) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hK)
    have hrpow : 3 * V₁ / ε ≤ (K + 1 : ℝ) ^ β := by
      have hpow1 := Real.rpow_le_rpow (by positivity) hK_v hβ0.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one] at hpow1
      have hpow2 : (K : ℝ) ^ β ≤ (K + 1 : ℝ) ^ β :=
        Real.rpow_le_rpow (by linarith) (by linarith) hβ0.le
      exact hpow1.trans hpow2
    have hK1_pow : 0 < (K + 1 : ℝ) ^ β := Real.rpow_pos_of_pos (by linarith) β
    rw [div_le_iff₀ hK1_pow]
    have hmul := mul_le_mul_of_nonneg_left hrpow (div_nonneg hε.le (by norm_num : (0 : ℝ) ≤ 3))
    have hlhs : (ε / 3) * (3 * V₁ / ε) = V₁ := by field_simp [hε.ne']
    linarith
  have h3 : 4 * N * ‖R‖ ^ 2 * β ^ 2 / (τ * (β - 1) * (K : ℝ)) ≤ ε / 3 := by
    have hK_bd : 288 * N ^ 2 * ‖R‖ ^ 2 * β ^ 2 * L / ((β - 1) * ε ^ 2) ≤ (K : ℝ) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hK)
    have hβm1 : 0 < β - 1 := by linarith [hβ.1]
    have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
    have hden : 0 < τ * (β - 1) * (K : ℝ) := by positivity
    rw [div_le_iff₀ hden]
    have hcoef_nn : 0 ≤ ε ^ 2 * (β - 1) / (72 * N * L) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hK_bd hcoef_nn
    have hlhs :
        (ε ^ 2 * (β - 1) / (72 * N * L)) *
            (288 * N ^ 2 * ‖R‖ ^ 2 * β ^ 2 * L / ((β - 1) * ε ^ 2)) =
          4 * N * ‖R‖ ^ 2 * β ^ 2 := by
      field_simp [hN.ne', hL.ne', hβm1.ne', hε.ne']
      ring
    have hrhs : (ε ^ 2 * (β - 1) / (72 * N * L)) * (K : ℝ) =
        (ε / 3) * (τ * (β - 1) * (K : ℝ)) := by
      dsimp only [τ]
      field_simp [hN.ne', hL.ne']
      ring
    linarith
  linarith

/-- Two-condition repaired iteration complexity bound for full-information dynamics with
inverse-polynomial stepsize `\label{CorFullInfoPoly}(c)`. -/
theorem corFullInfoPoly_invPoly_of_le {ι : Type*} {A : ι → Type*}
    [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [DecidableEq ι] [∀ i, DecidableEq (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    (hAmax : 2 ≤ maxActions A) {ε β η : ℝ} (hε : 0 < ε)
    (hβ : β ∈ Set.Ioo 0 1) (hη : η ∈ Set.Ioo 0 1)
    {k₀ : ℕ} (hk₀ : (2 * η / β) ^ (1 / (1 - η)) ≤ (k₀ + 1 : ℝ))
    {π₁ : ∀ i, A i → ℝ} (hπ₁ : ∀ i, IsProbDist (π₁ i)) {K : ℕ}
    (hK₁ : ((k₀ + 1 : ℝ) ^ (1 - η) + ((1 - η) / β) *
      max 0 (Real.log (3 * stratLyap R
        (ε / (3 * (Fintype.card ι : ℝ) * Real.log (maxActions A))) π₁ / ε))) ^
          (1 / (1 - η)) ≤ (K + k₀ + 1 : ℝ))
    (hK₂ : (18 * (Fintype.card ι : ℝ) ^ 2 * ‖R‖ ^ 2 * β * Real.log (maxActions A) / ε ^ 2) ^
      (1 / η) ≤ (K + k₀ : ℝ)) :
    nashGap R (algFullIter R (ε / (3 * (Fintype.card ι : ℝ) * Real.log (maxActions A)))
      (fun m ↦ β / ((m + k₀ : ℝ) ^ η)) π₁ K) ≤ ε := by
  set N : ℝ := (Fintype.card ι : ℝ)
  set L : ℝ := Real.log (maxActions A)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hL : 0 < L := log_maxActions_pos_of_two_le hAmax
  set τ : ℝ := ε / (3 * N * L)
  have hτ : 0 < τ := by positivity
  have hmain := nashGap_algFullIter_invPoly_le hR hτ hβ hη hk₀ hπ₁ K
  have h2 : N * τ * L = ε / 3 := by
    dsimp only [τ]
    field_simp [hN.ne', hL.ne']
  set V₁ : ℝ := stratLyap R τ π₁
  have hV1_nn : 0 ≤ V₁ := stratLyap_nonneg hR hτ.le hπ₁
  have hβ0 : 0 < β := hβ.1
  have hη0 : 0 < η := hη.1
  have h1mη : 0 < 1 - η := by linarith [hη.2]
  have h1 : Real.exp (-(β / (1 - η)) *
      (((K + k₀ + 1 : ℝ) ^ (1 - η)) - ((1 + k₀ : ℝ) ^ (1 - η)))) * V₁ ≤ ε / 3 := by
    by_cases hV : 3 * V₁ ≤ ε
    · have hbase_le : (1 + k₀ : ℝ) ≤ (K + k₀ + 1 : ℝ) := by
        linarith [show (0 : ℝ) ≤ K from Nat.cast_nonneg K]
      have hpow_le : (1 + k₀ : ℝ) ^ (1 - η) ≤ (K + k₀ + 1 : ℝ) ^ (1 - η) :=
        Real.rpow_le_rpow (by positivity) hbase_le h1mη.le
      have hexp_le : Real.exp (-(β / (1 - η)) *
          (((K + k₀ + 1 : ℝ) ^ (1 - η)) - ((1 + k₀ : ℝ) ^ (1 - η)))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hβ0.le h1mη.le))
          (sub_nonneg.mpr hpow_le)
      calc
        Real.exp (-(β / (1 - η)) *
            (((K + k₀ + 1 : ℝ) ^ (1 - η)) - ((1 + k₀ : ℝ) ^ (1 - η)))) * V₁
            ≤ 1 * V₁ := mul_le_mul_of_nonneg_right hexp_le hV1_nn
        _ = V₁ := one_mul _
        _ ≤ ε / 3 := by linarith
    · push Not at hV
      have hV1_pos : 0 < V₁ := by linarith
      have hlog_pos : 0 < Real.log (3 * V₁ / ε) := Real.log_pos ((one_lt_div hε).mpr hV)
      have hmax : max 0 (Real.log (3 * V₁ / ε)) = Real.log (3 * V₁ / ε) :=
        max_eq_right hlog_pos.le
      have hK₁' : ((k₀ + 1 : ℝ) ^ (1 - η) + ((1 - η) / β) * Real.log (3 * V₁ / ε)) ^
          (1 / (1 - η)) ≤ (K + k₀ + 1 : ℝ) := by
        simpa only [hmax] using hK₁
      have hpow : (k₀ + 1 : ℝ) ^ (1 - η) + ((1 - η) / β) * Real.log (3 * V₁ / ε) ≤
          (K + k₀ + 1 : ℝ) ^ (1 - η) := by
        have hp := Real.rpow_le_rpow (by positivity) hK₁' h1mη.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1mη.ne', Real.rpow_one] at hp
        exact hp
      have hdiff : ((1 - η) / β) * Real.log (3 * V₁ / ε) ≤
          (K + k₀ + 1 : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η) := by
        have heq : (1 + k₀ : ℝ) ^ (1 - η) = (k₀ + 1 : ℝ) ^ (1 - η) := by rw [add_comm]
        linarith [heq]
      have hmul : Real.log (3 * V₁ / ε) ≤
          (β / (1 - η)) * (((K + k₀ + 1 : ℝ) ^ (1 - η)) - ((1 + k₀ : ℝ) ^ (1 - η))) := by
        have hm := mul_le_mul_of_nonneg_left hdiff (div_nonneg hβ0.le h1mη.le)
        have hlin : (β / (1 - η)) * (((1 - η) / β) * Real.log (3 * V₁ / ε)) =
            Real.log (3 * V₁ / ε) := by
          field_simp [hβ0.ne', h1mη.ne']
        linarith
      have hexp2 : Real.exp (-(β / (1 - η)) *
          (((K + k₀ + 1 : ℝ) ^ (1 - η)) - ((1 + k₀ : ℝ) ^ (1 - η)))) ≤ ε / (3 * V₁) := by
        have hle : Real.exp (-(β / (1 - η)) *
            (((K + k₀ + 1 : ℝ) ^ (1 - η)) - ((1 + k₀ : ℝ) ^ (1 - η)))) ≤
            Real.exp (-Real.log (3 * V₁ / ε)) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_neg (Real.log _), Real.exp_log (by positivity), inv_div] at hle
        exact hle
      calc
        Real.exp (-(β / (1 - η)) *
            (((K + k₀ + 1 : ℝ) ^ (1 - η)) - ((1 + k₀ : ℝ) ^ (1 - η)))) * V₁
            ≤ (ε / (3 * V₁)) * V₁ := mul_le_mul_of_nonneg_right hexp2 hV1_nn
        _ = ε / 3 := by field_simp [hV1_pos.ne']
  have h3 : 2 * N * ‖R‖ ^ 2 * β / (τ * ((K + k₀ : ℝ) ^ η)) ≤ ε / 3 := by
    by_cases hRn : ‖R‖ = 0
    · simp [hRn]; linarith
    · have hRpos : 0 < ‖R‖ := lt_of_le_of_ne (norm_nonneg R) (Ne.symm hRn)
      have hCpos : 0 < 18 * N ^ 2 * ‖R‖ ^ 2 * β * L / ε ^ 2 := by positivity
      have hpow_eta :
          18 * N ^ 2 * ‖R‖ ^ 2 * β * L / ε ^ 2 ≤ (K + k₀ : ℝ) ^ η := by
        have hp := Real.rpow_le_rpow (by positivity) hK₂ hη0.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη0.ne', Real.rpow_one] at hp
        exact hp
      have hKk_pos : 0 < (K + k₀ : ℝ) :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos hCpos (1 / η)) hK₂
      have hpow_pos : 0 < (K + k₀ : ℝ) ^ η := Real.rpow_pos_of_pos hKk_pos η
      rw [div_le_iff₀ (mul_pos hτ hpow_pos)]
      have hmul := mul_le_mul_of_nonneg_left hpow_eta (div_nonneg (sq_nonneg ε)
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) hN.le) hL.le))
      have hlhs : (ε ^ 2 / (9 * N * L)) * (18 * N ^ 2 * ‖R‖ ^ 2 * β * L / ε ^ 2) =
          2 * N * ‖R‖ ^ 2 * β := by
        field_simp [hN.ne', hL.ne', hε.ne']
        ring
      have hrhs : (ε ^ 2 / (9 * N * L)) * ((K + k₀ : ℝ) ^ η) =
          (ε / 3) * (τ * ((K + k₀ : ℝ) ^ η)) := by
        dsimp only [τ]
        field_simp [hN.ne', hL.ne']
        ring
      linarith
  linarith

/-- Sum-form repaired iteration complexity bound for full-information dynamics with
inverse-polynomial stepsize `\label{CorFullInfoPoly}(c)`. -/
theorem corFullInfoPoly_invPoly {ι : Type*} {A : ι → Type*}
    [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [DecidableEq ι] [∀ i, DecidableEq (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    (hAmax : 2 ≤ maxActions A) {ε β η : ℝ} (hε : 0 < ε)
    (hβ : β ∈ Set.Ioo 0 1) (hη : η ∈ Set.Ioo 0 1)
    {k₀ : ℕ} (hk₀ : (2 * η / β) ^ (1 / (1 - η)) ≤ (k₀ + 1 : ℝ))
    {π₁ : ∀ i, A i → ℝ} (hπ₁ : ∀ i, IsProbDist (π₁ i)) {K : ℕ}
    (hK : ((k₀ + 1 : ℝ) ^ (1 - η) + ((1 - η) / β) *
        max 0 (Real.log (3 * stratLyap R
          (ε / (3 * (Fintype.card ι : ℝ) * Real.log (maxActions A))) π₁ / ε))) ^
            (1 / (1 - η)) +
      (18 * (Fintype.card ι : ℝ) ^ 2 * ‖R‖ ^ 2 * β * Real.log (maxActions A) / ε ^ 2) ^
        (1 / η) ≤ (K : ℝ)) :
    nashGap R (algFullIter R (ε / (3 * (Fintype.card ι : ℝ) * Real.log (maxActions A)))
      (fun m ↦ β / ((m + k₀ : ℝ) ^ η)) π₁ K) ≤ ε := by
  have hβ0 : 0 < β := hβ.1
  have hη0 : 0 < η := hη.1
  have h1mη : 0 < 1 - η := by linarith [hη.2]
  have hL : 0 < Real.log (maxActions A) := log_maxActions_pos_of_two_le hAmax
  have hmax_nn : 0 ≤ max 0 (Real.log (3 * stratLyap R
      (ε / (3 * (Fintype.card ι : ℝ) * Real.log (maxActions A))) π₁ / ε)) := le_max_left _ _
  have h1_nn : 0 ≤ ((k₀ + 1 : ℝ) ^ (1 - η) + ((1 - η) / β) *
      max 0 (Real.log (3 * stratLyap R
        (ε / (3 * (Fintype.card ι : ℝ) * Real.log (maxActions A))) π₁ / ε))) ^
          (1 / (1 - η)) := Real.rpow_nonneg (by positivity) _
  have h2_nn : 0 ≤
      (18 * (Fintype.card ι : ℝ) ^ 2 * ‖R‖ ^ 2 * β * Real.log (maxActions A) / ε ^ 2) ^
        (1 / η) := Real.rpow_nonneg (by positivity) _
  have hk₀_nn : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
  exact corFullInfoPoly_invPoly_of_le hR hAmax hε hβ hη hk₀ hπ₁
    (by linarith) (by linarith)

section TwoPlayerFullInfo

universe u

/-- Maximum action cardinality of a two-player action family `TwoPlayerAction B₁ B₂`. -/
theorem maxActions_twoPlayerAction {B₁ B₂ : Type u} [Fintype B₁] [Fintype B₂] :
    maxActions (TwoPlayerAction B₁ B₂) = max (Fintype.card B₁) (Fintype.card B₂) := by
  rw [maxActions_def]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (max_le ?_ ?_)
  · fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact Finset.le_sup' (fun i : Fin 2 ↦ Fintype.card (TwoPlayerAction B₁ B₂ i))
      (Finset.mem_univ (0 : Fin 2))
  · exact Finset.le_sup' (fun i : Fin 2 ↦ Fintype.card (TwoPlayerAction B₁ B₂ i))
      (Finset.mem_univ (1 : Fin 2))

/-- Repaired two-player zero-sum iteration complexity with constant stepsize
`\label{ThmFullInfo}(a)` (restoring the omitted `Real.log A_max` factor in `τ`). -/
theorem thmFullInfo_const {B₁ B₂ : Type u}
    [Fintype B₁] [Nonempty B₁]
    [Fintype B₂] [Nonempty B₂] [DecidableEq B₂]
    {Rbar : Matrix B₁ B₂ ℝ} (hRbar : ∀ a b, |Rbar a b| ≤ 1)
    (hAmax : 2 ≤ max (Fintype.card B₁) (Fintype.card B₂)) (hRnorm : 0 < ‖Rbar‖)
    {ε : ℝ} (hε : 0 < ε) {p₁ : B₁ → ℝ} {q₁ : B₂ → ℝ}
    (hp₁ : IsProbDist p₁) (hq₁ : IsProbDist q₁)
    (hβ1 : ε ^ 2 / (36 * ‖Rbar‖ ^ 2 * Real.log (max (Fintype.card B₁) (Fintype.card B₂))) < 1)
    {K : ℕ}
    (hK : (36 * ‖Rbar‖ ^ 2 * Real.log (max (Fintype.card B₁) (Fintype.card B₂)) / ε ^ 2) *
      max 0 (Real.log (3 * stratLyap (twoPlayerBlockMatrix Rbar)
        (ε / (6 * Real.log (max (Fintype.card B₁) (Fintype.card B₂))))
        (twoPlayerProfile p₁ q₁) / ε)) ≤ (K : ℝ)) :
    nashGap (twoPlayerBlockMatrix Rbar)
      (algFullIter (twoPlayerBlockMatrix Rbar)
        (ε / (6 * Real.log (max (Fintype.card B₁) (Fintype.card B₂))))
        (fun _ ↦ ε ^ 2 /
          (36 * ‖Rbar‖ ^ 2 * Real.log (max (Fintype.card B₁) (Fintype.card B₂))))
        (twoPlayerProfile p₁ q₁) K) ≤ ε := by
  classical
  have hR := isZeroSumPolymatrixGame_twoPlayerBlockMatrix Rbar hRbar
  have hA : 2 ≤ maxActions (TwoPlayerAction B₁ B₂) := by
    rwa [maxActions_twoPlayerAction]
  have hRn : 0 < ‖twoPlayerBlockMatrix Rbar‖ := by
    rwa [l2_opNorm_twoPlayerBlockMatrix]
  have hπ₁ : ∀ i : Fin 2, IsProbDist (twoPlayerProfile p₁ q₁ i) :=
    Fin.forall_fin_two.mpr
      ⟨by rw [twoPlayerProfile_zero]; exact hp₁, by rw [twoPlayerProfile_one]; exact hq₁⟩
  have hβ1' : ε ^ 2 / (9 * (Fintype.card (Fin 2) : ℝ) ^ 2 *
      ‖twoPlayerBlockMatrix Rbar‖ ^ 2 * Real.log (maxActions (TwoPlayerAction B₁ B₂))) < 1 := by
    simpa only [maxActions_twoPlayerAction, Nat.cast_max, l2_opNorm_twoPlayerBlockMatrix,
      Fintype.card_fin, Nat.cast_ofNat, show (9 : ℝ) * (2 : ℝ) ^ 2 = 36 by norm_num] using hβ1
  have hK' : (9 * (Fintype.card (Fin 2) : ℝ) ^ 2 * ‖twoPlayerBlockMatrix Rbar‖ ^ 2 *
        Real.log (maxActions (TwoPlayerAction B₁ B₂)) / ε ^ 2) *
      max 0 (Real.log (3 * stratLyap (twoPlayerBlockMatrix Rbar)
        (ε / (3 * (Fintype.card (Fin 2) : ℝ) *
          Real.log (maxActions (TwoPlayerAction B₁ B₂))))
        (twoPlayerProfile p₁ q₁) / ε)) ≤ (K : ℝ) := by
    simpa only [maxActions_twoPlayerAction, Nat.cast_max, l2_opNorm_twoPlayerBlockMatrix,
      Fintype.card_fin, Nat.cast_ofNat, show (3 : ℝ) * 2 = 6 by norm_num,
      show (9 : ℝ) * (2 : ℝ) ^ 2 = 36 by norm_num] using hK
  have hres := corFullInfoPoly_const hR hA hRn hε hπ₁ hβ1' hK'
  simpa only [maxActions_twoPlayerAction, Nat.cast_max, l2_opNorm_twoPlayerBlockMatrix,
    Fintype.card_fin, Nat.cast_ofNat, show (3 : ℝ) * 2 = 6 by norm_num,
    show (9 : ℝ) * (2 : ℝ) ^ 2 = 36 by norm_num] using hres

/-- Repaired two-player zero-sum iteration complexity with inverse-linear stepsize
`\label{ThmFullInfo}(b)`. -/
theorem thmFullInfo_invLinear {B₁ B₂ : Type u}
    [Fintype B₁] [Nonempty B₁]
    [Fintype B₂] [Nonempty B₂] [DecidableEq B₂]
    {Rbar : Matrix B₁ B₂ ℝ} (hRbar : ∀ a b, |Rbar a b| ≤ 1)
    (hAmax : 2 ≤ max (Fintype.card B₁) (Fintype.card B₂))
    {ε β : ℝ} (hε : 0 < ε) (hβ : β ∈ Set.Ioc 1 2)
    {p₁ : B₁ → ℝ} {q₁ : B₂ → ℝ} (hp₁ : IsProbDist p₁) (hq₁ : IsProbDist q₁) {K : ℕ}
    (hK : max 1 (max ((3 * stratLyap (twoPlayerBlockMatrix Rbar)
          (ε / (48 * Real.log (max (Fintype.card B₁) (Fintype.card B₂))))
          (twoPlayerProfile p₁ q₁) / ε) ^ (1 / β))
        (1152 * ‖Rbar‖ ^ 2 * β ^ 2 * Real.log (max (Fintype.card B₁) (Fintype.card B₂)) /
          ((β - 1) * ε ^ 2))) ≤ (K : ℝ)) :
    nashGap (twoPlayerBlockMatrix Rbar)
      (algFullIter (twoPlayerBlockMatrix Rbar)
        (ε / (48 * Real.log (max (Fintype.card B₁) (Fintype.card B₂))))
        (fun m ↦ β / ((m : ℝ) + 1)) (twoPlayerProfile p₁ q₁) K) ≤ ε := by
  classical
  have hR := isZeroSumPolymatrixGame_twoPlayerBlockMatrix Rbar hRbar
  have hA : 2 ≤ maxActions (TwoPlayerAction B₁ B₂) := by
    rwa [maxActions_twoPlayerAction]
  have hπ₁ : ∀ i : Fin 2, IsProbDist (twoPlayerProfile p₁ q₁ i) :=
    Fin.forall_fin_two.mpr
      ⟨by rw [twoPlayerProfile_zero]; exact hp₁, by rw [twoPlayerProfile_one]; exact hq₁⟩
  have hK' : max 1 (max ((3 * stratLyap (twoPlayerBlockMatrix Rbar)
        (ε / (24 * (Fintype.card (Fin 2) : ℝ) *
          Real.log (maxActions (TwoPlayerAction B₁ B₂))))
        (twoPlayerProfile p₁ q₁) / ε) ^ (1 / β))
      (288 * (Fintype.card (Fin 2) : ℝ) ^ 2 * ‖twoPlayerBlockMatrix Rbar‖ ^ 2 * β ^ 2 *
        Real.log (maxActions (TwoPlayerAction B₁ B₂)) / ((β - 1) * ε ^ 2))) ≤ (K : ℝ) := by
    simpa only [maxActions_twoPlayerAction, Nat.cast_max, l2_opNorm_twoPlayerBlockMatrix,
      Fintype.card_fin, Nat.cast_ofNat, show (24 : ℝ) * 2 = 48 by norm_num,
      show (288 : ℝ) * (2 : ℝ) ^ 2 = 1152 by norm_num] using hK
  have hres := corFullInfoPoly_invLinear hR hA hε hβ hπ₁ hK'
  simpa only [maxActions_twoPlayerAction, Nat.cast_max, Fintype.card_fin, Nat.cast_ofNat,
    show (24 : ℝ) * 2 = 48 by norm_num] using hres

/-- Repaired two-player zero-sum iteration complexity with inverse-polynomial stepsize
`\label{ThmFullInfo}(c)`. -/
theorem thmFullInfo_invPoly {B₁ B₂ : Type u}
    [Fintype B₁] [Nonempty B₁]
    [Fintype B₂] [Nonempty B₂] [DecidableEq B₂]
    {Rbar : Matrix B₁ B₂ ℝ} (hRbar : ∀ a b, |Rbar a b| ≤ 1)
    (hAmax : 2 ≤ max (Fintype.card B₁) (Fintype.card B₂))
    {ε β η : ℝ} (hε : 0 < ε) (hβ : β ∈ Set.Ioo 0 1) (hη : η ∈ Set.Ioo 0 1)
    {k₀ : ℕ} (hk₀ : (2 * η / β) ^ (1 / (1 - η)) ≤ (k₀ + 1 : ℝ))
    {p₁ : B₁ → ℝ} {q₁ : B₂ → ℝ} (hp₁ : IsProbDist p₁) (hq₁ : IsProbDist q₁) {K : ℕ}
    (hK : ((k₀ + 1 : ℝ) ^ (1 - η) + ((1 - η) / β) *
        max 0 (Real.log (3 * stratLyap (twoPlayerBlockMatrix Rbar)
          (ε / (6 * Real.log (max (Fintype.card B₁) (Fintype.card B₂))))
          (twoPlayerProfile p₁ q₁) / ε))) ^
            (1 / (1 - η)) +
      (72 * ‖Rbar‖ ^ 2 * β * Real.log (max (Fintype.card B₁) (Fintype.card B₂)) / ε ^ 2) ^
        (1 / η) ≤ (K : ℝ)) :
    nashGap (twoPlayerBlockMatrix Rbar)
      (algFullIter (twoPlayerBlockMatrix Rbar)
        (ε / (6 * Real.log (max (Fintype.card B₁) (Fintype.card B₂))))
        (fun m ↦ β / ((m + k₀ : ℝ) ^ η)) (twoPlayerProfile p₁ q₁) K) ≤ ε := by
  classical
  have hR := isZeroSumPolymatrixGame_twoPlayerBlockMatrix Rbar hRbar
  have hA : 2 ≤ maxActions (TwoPlayerAction B₁ B₂) := by
    rwa [maxActions_twoPlayerAction]
  have hπ₁ : ∀ i : Fin 2, IsProbDist (twoPlayerProfile p₁ q₁ i) :=
    Fin.forall_fin_two.mpr
      ⟨by rw [twoPlayerProfile_zero]; exact hp₁, by rw [twoPlayerProfile_one]; exact hq₁⟩
  have hK' : ((k₀ + 1 : ℝ) ^ (1 - η) + ((1 - η) / β) *
        max 0 (Real.log (3 * stratLyap (twoPlayerBlockMatrix Rbar)
          (ε / (3 * (Fintype.card (Fin 2) : ℝ) *
            Real.log (maxActions (TwoPlayerAction B₁ B₂))))
          (twoPlayerProfile p₁ q₁) / ε))) ^ (1 / (1 - η)) +
      (18 * (Fintype.card (Fin 2) : ℝ) ^ 2 * ‖twoPlayerBlockMatrix Rbar‖ ^ 2 * β *
        Real.log (maxActions (TwoPlayerAction B₁ B₂)) / ε ^ 2) ^ (1 / η) ≤ (K : ℝ) := by
    simpa only [maxActions_twoPlayerAction, Nat.cast_max, l2_opNorm_twoPlayerBlockMatrix,
      Fintype.card_fin, Nat.cast_ofNat, show (3 : ℝ) * 2 = 6 by norm_num,
      show (18 : ℝ) * (2 : ℝ) ^ 2 = 72 by norm_num] using hK
  have hres := corFullInfoPoly_invPoly hR hA hε hβ hη hk₀ hπ₁ hK'
  simpa only [maxActions_twoPlayerAction, Nat.cast_max, Fintype.card_fin, Nat.cast_ofNat,
    show (3 : ℝ) * 2 = 6 by norm_num] using hres

end TwoPlayerFullInfo

end IterationComplexity

end

end Papers.arxiv_2407_20128

end
