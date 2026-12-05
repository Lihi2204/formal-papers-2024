module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthijs Ebbens, Nicole Funk, Jan
   Höckendorff, Christian Sohler, Vera Weil, "A Subquadratic Time Approximation Algorithm for
   Individually Fair k-Center", arXiv:2412.04943, https://arxiv.org/abs/2412.04943. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2412_04943.ApproxTwoTwo

import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 5.2: Approximating Fair Radii (`FairSampling` and `ApproxFairRadii`)

This module formalizes Section 5.2 of Ebbens, Funk, Höckendorff, Sohler, and Weil
(`arXiv:2412.04943`, `main.tex:377-523`):

* Algorithm 4 `FairSampling` (`main.tex:382-399`): `sampleLogCeil`, `sampleSize`, `rankThreshold`,
  `fairSamplingRadius`, and `fairSamplingProg`.
* Lemma `lem: fairsampling` (`main.tex:402-441`): `fairSampling_prob_ge` (proved via the
  multiplicative Chernoff bounds in `CslibFrontier.Probability.Chernoff` and union bound) and
  `countQueries_fairSamplingProg_le` (`O(n k \log(n / \delta))`).
* Algorithm 5 `ApproxFairRadii` (`main.tex:453-485`): `approxFairRadiiLoopProg` and
  `approxFairRadiiProg`.
* Lemma `lem: approx Fair Radii` (`main.tex:488-523`, also Result 2 at `main.tex:94-98`):
  `approxFairRadii_of_good_sample`, `approxFairRadii_prob_ge`, and
  `countQueries_approxFairRadiiProg_real_le` (`O(k n \log(n / \delta))` worst-case time on both
  success and failure runs).
-/

public section

namespace Papers.arxiv_2412_04943

open Cslib (FreeM)
open Cslib.Probability.PMF

section SamplingParams

/-- Logarithmic repetition factor `\lceil \ln(2 n / \delta) \rceil` (`main.tex:388-389`). -/
noncomputable def sampleLogCeil (n : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil (Real.log (2 * (n : ℝ) / δ))

/-- Sample size `s = 36 k \lceil \ln(2 n / \delta) \rceil` in Algorithm 4 (`main.tex:388`). -/
noncomputable def sampleSize (n k : ℕ) (δ : ℝ) : ℕ :=
  36 * k * sampleLogCeil n δ

/-- Rank threshold `t = 27 \lceil \ln(2 n / \delta) \rceil` in Algorithm 4 (`main.tex:389`). -/
noncomputable def rankThreshold (n : ℕ) (δ : ℝ) : ℕ :=
  27 * sampleLogCeil n δ

/-- For `1 ≤ n` and `0 < δ < 1`, `1 ≤ sampleLogCeil n δ` and
`\exp(-sampleLogCeil n δ) ≤ δ / (2 n)`. -/
theorem sampleLogCeil_spec {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 ≤ sampleLogCeil n δ ∧
    Real.exp (-(sampleLogCeil n δ : ℝ)) ≤ δ / (2 * (n : ℝ)) := by
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hgt1 : (1 : ℝ) < 2 * (n : ℝ) / δ := by
    rw [lt_div_iff₀ hδ0]
    linarith
  have hlog_pos : 0 < Real.log (2 * (n : ℝ) / δ) := Real.log_pos hgt1
  have hceil : Real.log (2 * (n : ℝ) / δ) ≤ (sampleLogCeil n δ : ℝ) := Nat.le_ceil _
  refine ⟨?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 fun h0 => by
      rw [h0, Nat.cast_zero] at hceil
      linarith
  · have hneg : -(sampleLogCeil n δ : ℝ) ≤ -Real.log (2 * (n : ℝ) / δ) := by linarith
    calc Real.exp (-(sampleLogCeil n δ : ℝ))
        ≤ Real.exp (-Real.log (2 * (n : ℝ) / δ)) := Real.exp_le_exp.2 hneg
      _ = (Real.exp (Real.log (2 * (n : ℝ) / δ)))⁻¹ := Real.exp_neg _
      _ = (2 * (n : ℝ) / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = δ / (2 * (n : ℝ)) := inv_div _ _

/-- Upper bound `sampleLogCeil n δ ≤ 3 * Real.log (2 * n / δ)` for `1 ≤ n` and `0 < δ < 1`,
and `≤ 5 * Real.log (n / δ)` for `2 ≤ n`. -/
theorem sampleLogCeil_le_real {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (sampleLogCeil n δ : ℝ) ≤ 3 * Real.log (2 * (n : ℝ) / δ) ∧
    (2 ≤ n → (sampleLogCeil n δ : ℝ) ≤ 6 * Real.log ((n : ℝ) / δ)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hge2 : (2 : ℝ) ≤ 2 * (n : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]
    nlinarith
  have hlog_ge : (1 : ℝ) / 2 ≤ Real.log (2 * (n : ℝ) / δ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hge2)
  have hlt : (sampleLogCeil n δ : ℝ) < Real.log (2 * (n : ℝ) / δ) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  refine ⟨by linarith, fun hn2 => ?_⟩
  have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hnd_ge : (2 : ℝ) ≤ (n : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]
    nlinarith
  have hlog_nd : Real.log 2 ≤ Real.log ((n : ℝ) / δ) := Real.log_le_log (by norm_num) hnd_ge
  have hsplit : Real.log (2 * (n : ℝ) / δ) = Real.log 2 + Real.log ((n : ℝ) / δ) := by
    rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
  linarith

/-- For `0 < k`, `0 < n`, `0 < δ < 1`, we have `1 ≤ rankThreshold n δ ≤ sampleSize n k δ`. -/
theorem rankThreshold_bounds {n k : ℕ} {δ : ℝ} (hn : 0 < n) (hk : 0 < k)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 ≤ rankThreshold n δ ∧ rankThreshold n δ ≤ sampleSize n k δ := by
  have hL := (sampleLogCeil_spec hn hδ0 hδ1).1
  have h36 : 27 ≤ 36 * k := by omega
  refine ⟨by simp [rankThreshold]; omega, ?_⟩
  simp only [rankThreshold, sampleSize]
  exact Nat.mul_le_mul_right _ h36

end SamplingParams

/-! ### Algorithm 4 (`FairSampling`) and Lemma `lem: fairsampling` -/

section FairSamplingAlgo

/-- Pure mathematical radius `r'(p)` returned by Algorithm 4 `FairSampling` (`main.tex:382-399`):
the `t`-th nearest neighbor distance from `p` in the uniform-with-replacement sample
`S : Fin s → P`. -/
noncomputable def fairSamplingRadius {P : Type*} [MetricSpace P] [Fintype P]
    (k : ℕ) (δ : ℝ) (S : Fin (sampleSize (Fintype.card P) k δ) → P) (p : P) : ℝ :=
  if h : 1 ≤ rankThreshold (Fintype.card P) δ ∧
      rankThreshold (Fintype.card P) δ ≤ sampleSize (Fintype.card P) k δ then
    TauCeti.orderStatistic ⟨rankThreshold (Fintype.card P) δ - 1, by omega⟩
      (fun j => dist p (S j))
  else
    0

/-- Indicator equivalence (`main.tex:411`): `r'(p) ≤ r` iff at least `t` samples fall in
`B(p, r)`. -/
theorem fairSamplingRadius_le_iff {P : Type*} [MetricSpace P] [Fintype P] [Nonempty P]
    {k : ℕ} {δ : ℝ} (hk : 0 < k) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (S : Fin (sampleSize (Fintype.card P) k δ) → P) (p : P) (r : ℝ) :
    fairSamplingRadius k δ S p ≤ r ↔
      (rankThreshold (Fintype.card P) δ : ℝ) ≤
        ∑ j : Fin (sampleSize (Fintype.card P) k δ),
          if dist p (S j) ≤ r then (1 : ℝ) else 0 := by
  classical
  have hb := rankThreshold_bounds (Fintype.card_pos (α := P)) hk hδ0 hδ1
  simp only [fairSamplingRadius, dite_eq_left hb, TauCeti.orderStatistic_le_iff]
  have hsum : (∑ j : Fin (sampleSize (Fintype.card P) k δ),
      if dist p (S j) ≤ r then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun j : Fin (sampleSize (Fintype.card P) k δ) =>
        dist p (S j) ≤ r).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [hsum]
  norm_cast
  change rankThreshold (Fintype.card P) δ - 1 < _ ↔ _
  omega

/-- Helper: binary union bound for `PMF.toOuterMeasure`. -/
private theorem toOuterMeasure_union_le {α : Type*} (μ : PMF α) (s t : Set α) :
    μ.toOuterMeasure (s ∪ t) ≤ μ.toOuterMeasure s + μ.toOuterMeasure t := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
    ← tsum_add]
  refine tsum_le_tsum fun x => ?_
  by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp [hs, ht]

/-- Helper: finite union bound on `toOuterMeasure` in `ℝ`. -/
private theorem toOuterMeasure_biUnion_toReal_le {α ι : Type*} (μ : PMF α) (s : Finset ι)
    (E : ι → Set α) :
    (μ.toOuterMeasure (⋃ i ∈ s, E i)).toReal ≤ ∑ i ∈ s, (μ.toOuterMeasure (E i)).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hunion : (⋃ i ∈ insert a s, E i) = E a ∪ ⋃ i ∈ s, E i := by
      ext x; simp
    rw [hunion, Finset.sum_insert ha]
    have hle : μ.toOuterMeasure (E a ∪ ⋃ i ∈ s, E i) ≤
        μ.toOuterMeasure (E a) + μ.toOuterMeasure (⋃ i ∈ s, E i) :=
      toOuterMeasure_union_le μ _ _
    have hreal : (μ.toOuterMeasure (E a ∪ ⋃ i ∈ s, E i)).toReal ≤
        (μ.toOuterMeasure (E a)).toReal + (μ.toOuterMeasure (⋃ i ∈ s, E i)).toReal := by
      calc (μ.toOuterMeasure (E a ∪ ⋃ i ∈ s, E i)).toReal
          ≤ (μ.toOuterMeasure (E a) + μ.toOuterMeasure (⋃ i ∈ s, E i)).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.2
              ⟨toOuterMeasure_ne_top μ _, toOuterMeasure_ne_top μ _⟩) hle
        _ = (μ.toOuterMeasure (E a)).toReal + (μ.toOuterMeasure (⋃ i ∈ s, E i)).toReal :=
            ENNReal.toReal_add (toOuterMeasure_ne_top μ _) (toOuterMeasure_ne_top μ _)
    linarith

/-- Helper: expectation of a ball indicator under `uniformOfFintype P`. -/
private theorem sum_uniform_ball_indicator {P : Type*} [MetricSpace P] [Fintype P] [Nonempty P]
    (p : P) (r : ℝ) :
    (∑ q : P, ((uniformOfFintype P) q).toReal *
      (by classical exact if dist p q ≤ r then (1 : ℝ) else 0)) =
      ((closedBallFinset p r).card : ℝ) / (Fintype.card P : ℝ) := by
  classical
  have hunif : ∀ q : P, ((uniformOfFintype P) q).toReal = ((Fintype.card P : ℝ))⁻¹ := by
    intro q
    simp [uniformOfFintype_apply, ENNReal.toReal_inv]
  simp_rw [hunif, ← Finset.mul_sum, Finset.sum_boole]
  have hcard : (Finset.univ.filter fun q : P => dist p q ≤ r).card =
      (closedBallFinset p r).card := by
    congr 1; ext q; simp
  rw [hcard, div_eq_inv_mul]

/-- **Lemma `lem: fairsampling` (Probability Guarantee)** (`main.tex:402-439`):
given `0 < k`, `6 * k ≤ n`, `δ ∈ (0, 1)`, and distinct distances from each point
(`∀ p, Function.Injective (dist p)`, implied by Section 5's distinct pairwise distances at
`main.tex:310`), under uniform-with-replacement sampling `uniformOfFintype (Fin s → P)`, with
probability at least `1 - δ` every `p ∈ P` satisfies `r_{3k}(p) < r'(p) ≤ r_k(p)`. -/
theorem fairSampling_prob_ge {P : Type*} [MetricSpace P] [Fintype P] [Nonempty P]
    {k : ℕ} {δ : ℝ} (hk : 0 < k) (hkn : 6 * k ≤ Fintype.card P)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hinj : ∀ p : P, Function.Injective (dist p)) :
    let s := sampleSize (Fintype.card P) k δ
    1 - δ ≤ ((uniformOfFintype (Fin s → P)).toOuterMeasure
      {S | ∀ p : P, fairRadius (3 * k) p < fairSamplingRadius k δ S p ∧
        fairSamplingRadius k δ S p ≤ fairRadius k p}).toReal := by
  classical
  set n := Fintype.card P
  set L := sampleLogCeil n δ
  set s := sampleSize n k δ
  set t := rankThreshold n δ
  set μ := uniformOfFintype (Fin s → P)
  have hpi : μ = pi (fun _ : Fin s => uniformOfFintype P) := pi_uniformOfFintype.symm
  have hn_pos : 0 < n := Fintype.card_pos (α := P)
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hLspec := sampleLogCeil_spec hn_pos hδ0 hδ1
  have hL_ge : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLspec.1
  have hexpL : Real.exp (-(L : ℝ)) ≤ δ / (2 * (n : ℝ)) := hLspec.2
  have hbad_p : ∀ p : P,
      (μ.toOuterMeasure
        {S | ¬ (fairRadius (3 * k) p < fairSamplingRadius k δ S p ∧
          fairSamplingRadius k δ S p ≤ fairRadius k p)}).toReal ≤
        δ / (n : ℝ) := by
    intro p
    set score3 : Fin s → P → ℝ := fun _ q => if dist p q ≤ fairRadius (3 * k) p then 1 else 0
    set score1 : Fin s → P → ℝ := fun _ q => if dist p q ≤ fairRadius k p then 1 else 0
    have hsc3 : ∀ j a, a ∈ (uniformOfFintype P).support → score3 j a ∈ Set.Icc 0 1 := by
      intro j a _; dsimp only [score3]; split_ifs <;> simp
    have hsc1 : ∀ j a, a ∈ (uniformOfFintype P).support → score1 j a ∈ Set.Icc 0 1 := by
      intro j a _; dsimp only [score1]; split_ifs <;> simp
    -- Mean bounds for `X^{3k}_p`
    have hmean3_eq : ∑ j : Fin s, ∑ a : P, ((uniformOfFintype P) a).toReal * score3 j a =
        (s : ℝ) * (((closedBallFinset p (fairRadius (3 * k) p)).card : ℝ) / (n : ℝ)) := by
      simp_rw [score3, sum_uniform_ball_indicator]
      simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, n]
    have hcard3_le : ((closedBallFinset p (fairRadius (3 * k) p)).card : ℝ) ≤
        (n : ℝ) / (2 * (k : ℝ)) := by
      rw [card_closedBallFinset_fairRadius_eq (m := 3 * k) (by omega) (hinj p)]
      have hceil_lt : (fairRank n (3 * k) : ℝ) < (n : ℝ) / ((3 * k : ℕ) : ℝ) + 1 :=
        fairRank_lt_div_add_one n (3 * k)
      have h6k : (6 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      have h1_le : (1 : ℝ) ≤ (n : ℝ) / (6 * (k : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hsum_eq : (n : ℝ) / ((3 * k : ℕ) : ℝ) + (n : ℝ) / (6 * (k : ℝ)) =
          (n : ℝ) / (2 * (k : ℝ)) := by
        push_cast
        field_simp
        ring
      linarith
    have hmean3_le : ∑ j : Fin s, ∑ a : P, ((uniformOfFintype P) a).toReal * score3 j a ≤
        18 * (L : ℝ) := by
      rw [hmean3_eq]
      have hprob : ((closedBallFinset p (fairRadius (3 * k) p)).card : ℝ) / (n : ℝ) ≤
          1 / (2 * (k : ℝ)) := by
        rw [div_le_div_iff₀ hn_r (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hcard3_le (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
        rw [div_mul_cancel₀ _ (by positivity)] at hmul
        linarith
      have hs_eq : (s : ℝ) = 36 * (k : ℝ) * (L : ℝ) := by
        simp [s, sampleSize, L]
      calc (s : ℝ) * (((closedBallFinset p (fairRadius (3 * k) p)).card : ℝ) / (n : ℝ))
          ≤ (s : ℝ) * (1 / (2 * (k : ℝ))) := mul_le_mul_of_nonneg_left hprob (Nat.cast_nonneg _)
        _ = 18 * (L : ℝ) := by
          rw [hs_eq]
          field_simp
          ring
    -- Upper tail Chernoff bound: `Pr(X^{3k}_p ≥ t) ≤ δ / (2 n)`
    have hupper : (μ.toOuterMeasure {S | (t : ℝ) ≤ ∑ j : Fin s, score3 j (S j)}).toReal ≤
        δ / (2 * (n : ℝ)) := by
      rw [hpi]
      have hch := pi_sum_ge_one_add_mul_of_le_one (p := fun _ : Fin s => uniformOfFintype P)
        score3 hsc3 hmean3_le (δ := 1 / 2) (by norm_num) (by norm_num)
      have ht_eq : (1 + (1 : ℝ) / 2) * (18 * (L : ℝ)) = (t : ℝ) := by
        simp [t, rankThreshold, L]; ring
      rw [ht_eq] at hch
      refine hch.trans ?_
      have hexp : Real.exp (-((1 / 2 : ℝ) ^ 2 * (18 * (L : ℝ)) / 3)) ≤ Real.exp (-(L : ℝ)) :=
        Real.exp_le_exp.2 (by linarith)
      exact hexp.trans hexpL
    -- Mean bound for `X^k_p`
    have hmean1_eq : ∑ j : Fin s, ∑ a : P, ((uniformOfFintype P) a).toReal * score1 j a =
        (s : ℝ) * (((closedBallFinset p (fairRadius k p)).card : ℝ) / (n : ℝ)) := by
      simp_rw [score1, sum_uniform_ball_indicator]
      simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, n]
    have hmean1_ge : 36 * (L : ℝ) ≤
        ∑ j : Fin s, ∑ a : P, ((uniformOfFintype P) a).toReal * score1 j a := by
      rw [hmean1_eq]
      have hcard1 := div_le_card_closedBallFinset_fairRadius hk p
      have hprob : 1 / (k : ℝ) ≤ ((closedBallFinset p (fairRadius k p)).card : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ hk_r hn_r]
        have hmul := mul_le_mul_of_nonneg_right hcard1 hk_r.le
        rw [div_mul_cancel₀ _ hk_r.ne'] at hmul
        linarith
      have hs_eq : (s : ℝ) = 36 * (k : ℝ) * (L : ℝ) := by
        simp [s, sampleSize, L]
      calc 36 * (L : ℝ)
          = (s : ℝ) * (1 / (k : ℝ)) := by rw [hs_eq]; field_simp
        _ ≤ (s : ℝ) * (((closedBallFinset p (fairRadius k p)).card : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hprob (Nat.cast_nonneg _)
    -- Lower tail Chernoff bound: `Pr(X^k_p < t) ≤ δ / (2 n)`
    have hlower : (μ.toOuterMeasure {S | ∑ j : Fin s, score1 j (S j) < (t : ℝ)}).toReal ≤
        δ / (2 * (n : ℝ)) := by
      have hsub : {S : Fin s → P | ∑ j : Fin s, score1 j (S j) < (t : ℝ)} ⊆
          {S : Fin s → P | ∑ j : Fin s, score1 j (S j) ≤ (t : ℝ)} := by
        intro S hS
        simp only [Set.mem_ofPred_eq] at hS ⊢
        exact le_of_lt hS
      have hmono : (μ.toOuterMeasure {S | ∑ j : Fin s, score1 j (S j) < (t : ℝ)}).toReal ≤
          (μ.toOuterMeasure {S | ∑ j : Fin s, score1 j (S j) ≤ (t : ℝ)}).toReal :=
        ENNReal.toReal_mono (toOuterMeasure_ne_top μ _) (μ.toOuterMeasure.mono hsub)
      refine hmono.trans ?_
      rw [hpi]
      have hch := pi_sum_le_one_sub_mul (p := fun _ : Fin s => uniformOfFintype P)
        score1 hsc1 hmean1_ge (δ := 1 / 4) (by norm_num)
      have ht_eq : (1 - (1 : ℝ) / 4) * (36 * (L : ℝ)) = (t : ℝ) := by
        simp [t, rankThreshold, L]; ring
      rw [ht_eq] at hch
      refine hch.trans ?_
      have hexp : Real.exp (-((1 / 4 : ℝ) ^ 2 * (36 * (L : ℝ)) / 2)) ≤ Real.exp (-(L : ℝ)) :=
        Real.exp_le_exp.2 (by linarith)
      exact hexp.trans hexpL
    -- Combine both events for fixed `p`
    have hset_sub : {S : Fin s → P |
        ¬ (fairRadius (3 * k) p < fairSamplingRadius k δ S p ∧
          fairSamplingRadius k δ S p ≤ fairRadius k p)} ⊆
        {S | (t : ℝ) ≤ ∑ j : Fin s, score3 j (S j)} ∪
          {S | ∑ j : Fin s, score1 j (S j) < (t : ℝ)} := by
      intro S hS
      simp only [Set.mem_ofPred_eq, not_and_or, not_lt, not_le] at hS
      rcases hS with h1 | h2
      · left
        simp only [Set.mem_ofPred_eq]
        exact (fairSamplingRadius_le_iff hk hδ0 hδ1 S p (fairRadius (3 * k) p)).1 h1
      · right
        simp only [Set.mem_ofPred_eq]
        by_contra hge
        have hge' : (t : ℝ) ≤ ∑ j : Fin s, score1 j (S j) := not_lt.1 hge
        exact not_le.2 h2 ((fairSamplingRadius_le_iff hk hδ0 hδ1 S p (fairRadius k p)).2 hge')
    have hle_union : μ.toOuterMeasure
        {S | ¬ (fairRadius (3 * k) p < fairSamplingRadius k δ S p ∧
          fairSamplingRadius k δ S p ≤ fairRadius k p)} ≤
        μ.toOuterMeasure {S | (t : ℝ) ≤ ∑ j : Fin s, score3 j (S j)} +
          μ.toOuterMeasure {S | ∑ j : Fin s, score1 j (S j) < (t : ℝ)} :=
      (μ.toOuterMeasure.mono hset_sub).trans (toOuterMeasure_union_le μ _ _)
    have hreal : (μ.toOuterMeasure
        {S | ¬ (fairRadius (3 * k) p < fairSamplingRadius k δ S p ∧
          fairSamplingRadius k δ S p ≤ fairRadius k p)}).toReal ≤
        (μ.toOuterMeasure {S | (t : ℝ) ≤ ∑ j : Fin s, score3 j (S j)}).toReal +
          (μ.toOuterMeasure {S | ∑ j : Fin s, score1 j (S j) < (t : ℝ)}).toReal := by
      calc _ ≤ (μ.toOuterMeasure {S | (t : ℝ) ≤ ∑ j : Fin s, score3 j (S j)} +
              μ.toOuterMeasure {S | ∑ j : Fin s, score1 j (S j) < (t : ℝ)}).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.2
              ⟨toOuterMeasure_ne_top μ _, toOuterMeasure_ne_top μ _⟩) hle_union
        _ = _ := ENNReal.toReal_add (toOuterMeasure_ne_top μ _) (toOuterMeasure_ne_top μ _)
    have hsum_half : δ / (2 * (n : ℝ)) + δ / (2 * (n : ℝ)) = δ / (n : ℝ) := by
      field_simp; ring
    linarith
  -- Union bound over all `p ∈ P`
  set good : Set (Fin s → P) :=
    {S | ∀ p : P, fairRadius (3 * k) p < fairSamplingRadius k δ S p ∧
      fairSamplingRadius k δ S p ≤ fairRadius k p}
  have hcompl_eq : goodᶜ = ⋃ p ∈ (Finset.univ : Finset P),
      {S | ¬ (fairRadius (3 * k) p < fairSamplingRadius k δ S p ∧
        fairSamplingRadius k δ S p ≤ fairRadius k p)} := by
    ext S
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_univ, exists_const, good]
    simp only [Set.mem_ofPred_eq, not_forall]
    exact Iff.rfl
  have hbad_le : (μ.toOuterMeasure goodᶜ).toReal ≤ δ := by
    rw [hcompl_eq]
    calc (μ.toOuterMeasure (⋃ p ∈ (Finset.univ : Finset P), _)).toReal
        ≤ ∑ p ∈ (Finset.univ : Finset P), (μ.toOuterMeasure _).toReal :=
          toOuterMeasure_biUnion_toReal_le μ Finset.univ _
      _ ≤ ∑ _p ∈ (Finset.univ : Finset P), δ / (n : ℝ) :=
          Finset.sum_le_sum fun p _ => hbad_p p
      _ = (n : ℝ) * (δ / (n : ℝ)) := by simp [n]
      _ = δ := mul_div_cancel₀ δ hn_r.ne'
  have hadd := toOuterMeasure_toReal_add_compl μ good
  linarith

/-- Charge `m` elementary steps (used for drawing `s` uniform samples in Algorithm 4). -/
@[expose] def tickMany {n : ℕ} : ℕ → FreeM (MetricOp n) Unit
  | 0 => pure ()
  | m + 1 => do
    let _ ← tickStep
    tickMany m

/-- `tickMany m` charges exactly `m` operations. -/
@[simp] theorem countQueries_tickMany {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (m : ℕ) : (tickMany (n := n) m).countQueries (metricOracle pts) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [tickMany, ih, Nat.add_comm]

/-- Inner loop of Algorithm 4 `FairSampling`: for each `i ∈ is`, query distances to the sample
`S` and select the `t`-th nearest neighbor distance via CLRS Theorem 9.3 (`selectProg`). -/
@[expose] noncomputable def fairSamplingLoopProg {n s : ℕ} (t : ℕ) (S : Fin s → Fin n) :
    List (Fin n) → FreeM (MetricOp n) (Fin n → ℝ)
  | [] => pure (fun _ => 0)
  | i :: is => do
    let ds ← mapDistProg i ((List.finRange s).map S)
    let r? ← selectProg (t - 1) ds
    let rest ← fairSamplingLoopProg t S is
    pure (fun j => if j = i then r?.getD 0 else rest j)

/-- **Algorithm 4 `FairSampling`** (`main.tex:382-399`) in `FreeM (MetricOp n)`, parameterized
explicitly by the uniform-with-replacement sample `S : Fin s → Fin n`. -/
@[expose] noncomputable def fairSamplingProg {n : ℕ} (k : ℕ) (δ : ℝ)
    (S : Fin (sampleSize n k δ) → Fin n) : FreeM (MetricOp n) (Fin n → ℝ) := do
  let _ ← tickMany (sampleSize n k δ)
  fairSamplingLoopProg (rankThreshold n δ) S (List.finRange n)

/-- `fairSamplingProg` evaluates to the exact order-statistic radius `fairSamplingRadius`. -/
theorem eval_fairSamplingProg {P : Type*} [MetricSpace P] [Fintype P] [Nonempty P]
    {k : ℕ} {δ : ℝ} (hk : 0 < k) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (e : Fin (Fintype.card P) ≃ P)
    (S : Fin (sampleSize (Fintype.card P) k δ) → Fin (Fintype.card P))
    (i : Fin (Fintype.card P)) :
    (fairSamplingProg k δ S).eval (metricOracle e) i =
      fairSamplingRadius k δ (fun j => e (S j)) (e i) := by
  have hb := rankThreshold_bounds (Fintype.card_pos (α := P)) hk hδ0 hδ1
  have hloop : ∀ is : List (Fin (Fintype.card P)), i ∈ is →
      (fairSamplingLoopProg (rankThreshold (Fintype.card P) δ) S is).eval (metricOracle e) i =
        fairSamplingRadius k δ (fun j => e (S j)) (e i) := by
    intro is hi
    induction is with
    | nil => simp at hi
    | cons a is ih =>
      simp only [fairSamplingLoopProg, FreeM.eval_bind, FreeM.eval_pure, eval_mapDistProg,
        eval_selectProg]
      by_cases hia : i = a
      · subst hia
        simp only [↓reduceIte, List.map_map]
        change (((List.finRange _).map (fun j => dist (e i) (e (S j)))).mergeSort[
          rankThreshold (Fintype.card P) δ - 1]?).getD 0 = _
        rw [mergeSort_map_finRange_eq_orderStatistic (fun j => dist (e i) (e (S j)))
          (rankThreshold (Fintype.card P) δ - 1) (by omega), Option.getD_some]
        simp [fairSamplingRadius, dite_eq_left hb]
      · simp only [hia, ↓reduceIte]
        exact ih ((List.mem_cons.1 hi).resolve_left hia)
  simp only [fairSamplingProg, FreeM.eval_bind]
  exact hloop (List.finRange (Fintype.card P)) (List.mem_finRange i)

/-- **Lemma `lem: fairsampling` (Running Time)** (`main.tex:404, 440`): for every sample `S`,
`fairSamplingProg` uses at most `s + 38 * n * s` (`≤ 1404 * n * k * ⌈ln(2n/δ)⌉`,
i.e. `O(n k \log(n / \delta))`) operations. -/
theorem countQueries_fairSamplingProg_le {P : Type*} [MetricSpace P] {n : ℕ}
    (pts : Fin n → P) (k : ℕ) (δ : ℝ) (S : Fin (sampleSize n k δ) → Fin n) :
    (fairSamplingProg k δ S).countQueries (metricOracle pts) ≤
      sampleSize n k δ + 38 * n * sampleSize n k δ := by
  have hloop : ∀ is : List (Fin n),
      (fairSamplingLoopProg (rankThreshold n δ) S is).countQueries (metricOracle pts) ≤
        38 * is.length * sampleSize n k δ := by
    intro is
    induction is with
    | nil => simp [fairSamplingLoopProg]
    | cons a is ih =>
      simp only [fairSamplingLoopProg, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
        countQueries_mapDistProg, eval_mapDistProg, List.length_map, List.length_finRange,
        List.length_cons]
      have hsel := countQueries_selectProg_le pts (rankThreshold n δ - 1)
        (((List.finRange (sampleSize n k δ)).map S).map fun j => dist (pts a) (pts j))
      simp only [List.length_map, List.length_finRange] at hsel
      have hmul : 38 * (is.length + 1) * sampleSize n k δ =
          38 * is.length * sampleSize n k δ + 38 * sampleSize n k δ := by ring
      omega
  simp only [fairSamplingProg, FreeM.countQueries_bind, countQueries_tickMany]
  have hl := hloop (List.finRange n)
  simp only [List.length_finRange] at hl
  omega

/-- Real-valued running-time bound for Algorithm 4 `FairSampling` (`main.tex:404, 440`):
at most `8500 * k * n * \ln(n / \delta)` (`O(n k \log(n / \delta))`) operations. -/
theorem countQueries_fairSamplingProg_real_le {P : Type*} [MetricSpace P] [Fintype P]
    [Nonempty P] {k : ℕ} {δ : ℝ} (hn : 2 ≤ Fintype.card P)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (e : Fin (Fintype.card P) ≃ P)
    (S : Fin (sampleSize (Fintype.card P) k δ) → Fin (Fintype.card P)) :
    ((fairSamplingProg k δ S).countQueries (metricOracle e) : ℝ) ≤
      8500 * (k : ℝ) * (Fintype.card P : ℝ) * Real.log ((Fintype.card P : ℝ) / δ) := by
  have hnat := countQueries_fairSamplingProg_le e k δ S
  have hn_pos : 0 < Fintype.card P := by omega
  have hL_le : (sampleLogCeil (Fintype.card P) δ : ℝ) ≤
      6 * Real.log ((Fintype.card P : ℝ) / δ) :=
    (sampleLogCeil_le_real hn_pos hδ0 hδ1).2 hn
  have hnd_ge : (2 : ℝ) ≤ (Fintype.card P : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]
    have : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hn
    nlinarith
  have hlog_pos : 0 ≤ Real.log ((Fintype.card P : ℝ) / δ) :=
    Real.log_nonneg (by linarith)
  have hs_le : (sampleSize (Fintype.card P) k δ : ℝ) ≤
      216 * (k : ℝ) * Real.log ((Fintype.card P : ℝ) / δ) := by
    have hs_eq : (sampleSize (Fintype.card P) k δ : ℝ) =
        36 * (k : ℝ) * (sampleLogCeil (Fintype.card P) δ : ℝ) := by
      simp [sampleSize]
    rw [hs_eq]
    have := mul_le_mul_of_nonneg_left hL_le (by positivity : (0 : ℝ) ≤ 36 * (k : ℝ))
    linarith
  have hn1 : (1 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hn_pos
  have hcast : ((fairSamplingProg k δ S).countQueries (metricOracle e) : ℝ) ≤
      (sampleSize (Fintype.card P) k δ : ℝ) +
      38 * (Fintype.card P : ℝ) * (sampleSize (Fintype.card P) k δ : ℝ) := by
    exact_mod_cast hnat
  have ht1 : (sampleSize (Fintype.card P) k δ : ℝ) ≤
      216 * (k : ℝ) * (Fintype.card P : ℝ) * Real.log ((Fintype.card P : ℝ) / δ) := by
    have := mul_le_mul_of_nonneg_right hn1
      (by positivity : (0 : ℝ) ≤ 216 * (k : ℝ) * Real.log ((Fintype.card P : ℝ) / δ))
    linarith
  have ht2 : 38 * (Fintype.card P : ℝ) * (sampleSize (Fintype.card P) k δ : ℝ) ≤
      8208 * (k : ℝ) * (Fintype.card P : ℝ) * Real.log ((Fintype.card P : ℝ) / δ) := by
    have := mul_le_mul_of_nonneg_left hs_le (by positivity : (0 : ℝ) ≤ 38 * (Fintype.card P : ℝ))
    linarith
  linarith

end FairSamplingAlgo

/-! ### Algorithm 5 (`ApproxFairRadii`) and Lemma `lem: approx Fair Radii` -/

section ApproxFairRadiiAlgo

/-- Search `C` for a point `q ∈ C` whose `r'`-ball intersects `B(p, r'(p))`, i.e.,
`d(p, q) ≤ r'(p) + r'(q)` (`main.tex:471`). Returns `some (q, d(p, q))` if found, charging at
most `2 * C.length` operations. -/
@[expose] def findIntersectingCenterProg {n : ℕ} (r' : Fin n → ℝ) (p : Fin n) :
    List (Fin n) → FreeM (MetricOp n) (Option (Fin n × ℝ))
  | [] => pure none
  | q :: qs => do
    let d ← askDist p q
    let hit ← askLe d (r' p + r' q)
    match hit with
    | true => pure (some (q, d))
    | false => findIntersectingCenterProg r' p qs

/-- Evaluation specification of `findIntersectingCenterProg`. -/
theorem eval_findIntersectingCenterProg {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (r' : Fin n → ℝ) (p : Fin n) (cs : List (Fin n)) :
    (∀ q d, (findIntersectingCenterProg r' p cs).eval (metricOracle pts) = some (q, d) →
      q ∈ cs ∧ d = dist (pts p) (pts q) ∧ dist (pts p) (pts q) ≤ r' p + r' q) ∧
    ((findIntersectingCenterProg r' p cs).eval (metricOracle pts) = none →
      ∀ q ∈ cs, r' p + r' q < dist (pts p) (pts q)) := by
  classical
  induction cs with
  | nil => simp [findIntersectingCenterProg]
  | cons q qs ih =>
    simp only [findIntersectingCenterProg, FreeM.eval_bind, eval_askDist, eval_askLe]
    by_cases h : dist (pts p) (pts q) ≤ r' p + r' q
    · simp only [h, decide_true, FreeM.eval_pure, Option.some.injEq, Prod.mk.injEq,
        reduceCtorEq, false_implies, and_true]
      rintro q' d ⟨rfl, rfl⟩
      exact ⟨List.mem_cons_self, rfl, h⟩
    · simp only [h, decide_false]
      refine ⟨fun q' d hsome => ?_, fun hnone q' hq' => ?_⟩
      · obtain ⟨hq', hd, hle⟩ := ih.1 q' d hsome
        exact ⟨List.mem_cons_of_mem q hq', hd, hle⟩
      · rcases List.mem_cons.1 hq' with rfl | hq''
        · exact lt_of_not_ge h
        · exact ih.2 hnone q' hq''

/-- `findIntersectingCenterProg` uses at most `2 * cs.length` operations. -/
theorem countQueries_findIntersectingCenterProg_le {P : Type*} [MetricSpace P] {n : ℕ}
    (pts : Fin n → P) (r' : Fin n → ℝ) (p : Fin n) (cs : List (Fin n)) :
    (findIntersectingCenterProg r' p cs).countQueries (metricOracle pts) ≤ 2 * cs.length := by
  induction cs with
  | nil => simp [findIntersectingCenterProg]
  | cons q qs ih =>
    simp only [findIntersectingCenterProg, FreeM.countQueries_bind, countQueries_askDist,
      countQueries_askLe, List.length_cons]
    cases (askLe (n := n) ((askDist p q).eval (metricOracle pts)) (r' p + r' q)).eval
        (metricOracle pts) with
    | true => dsimp only; simp
    | false => dsimp only; omega

/-- Main loop of Algorithm 5 `ApproxFairRadii` (`main.tex:468-484`), processing points `ps` sorted
non-decreasingly by `r'`, maintaining center set `C` (of size `≤ 3 k`) and output map `rtilde`.
Returns `none` (`Fail`) if `|C|` ever exceeds `3 k` (`main.tex:480-481`). -/
@[expose] noncomputable def approxFairRadiiLoopProg {n : ℕ} (k : ℕ) (r' : Fin n → ℝ) :
    List (Fin n) → List (Fin n) → (Fin n → ℝ) → FreeM (MetricOp n) (Option (Fin n → ℝ))
  | [], _, rtilde => pure (some rtilde)
  | p :: ps, C, rtilde => do
    let hit ← findIntersectingCenterProg r' p C
    match hit with
    | some (q, d) => do
      let _ ← tickStep
      let rtilde' := fun j => if j = p then d + rtilde q else rtilde j
      approxFairRadiiLoopProg k r' ps C rtilde'
    | none => do
      let rk ← computeFairRadiusProg k p
      let rtilde' := fun j => if j = p then rk else rtilde j
      let C' := C ++ [p]
      if 3 * k < C'.length then
        pure none
      else
        approxFairRadiiLoopProg k r' ps C' rtilde'

/-- **Algorithm 5 `ApproxFairRadii`** (`main.tex:453-485`) in `FreeM (MetricOp n)`:
1. Compute `r'` via `fairSamplingProg k δ S`.
2. Sort `P` non-decreasingly by `r'` via `sortByKeyProg` (equivalent to min-heap extraction).
3. Run `approxFairRadiiLoopProg`, computing exact fairness radii at most `3 k + 1` times. -/
@[expose] noncomputable def approxFairRadiiProg {n : ℕ} (k : ℕ) (δ : ℝ)
    (S : Fin (sampleSize n k δ) → Fin n) : FreeM (MetricOp n) (Option (Fin n → ℝ)) := do
  let r' ← fairSamplingProg k δ S
  let sorted ← sortByKeyProg r' (List.finRange n)
  approxFairRadiiLoopProg k r' sorted [] (fun _ => 0)

/-- Disjoint ball packing bound (`main.tex:518-520`): if `C` is a list of indices whose closed
balls `B(e q, r' q)` are pairwise disjoint (because `r' q₁ + r' q₂ < dist (e q₁) (e q₂)`) and
every `q ∈ C` has `fairRadius (3 * k) (e q) ≤ r' q`, then `C.length ≤ 3 * k`. -/
theorem length_le_three_mul_k_of_pairwise_disjoint {P : Type*} [MetricSpace P] [Fintype P]
    [Nonempty P] {k : ℕ} (hk : 0 < k) (e : Fin (Fintype.card P) ≃ P) (r' : Fin (Fintype.card P) → ℝ)
    (C : List (Fin (Fintype.card P)))
    (hlo : ∀ q ∈ C, fairRadius (3 * k) (e q) ≤ r' q)
    (hsep : C.Pairwise fun q₁ q₂ => r' q₁ + r' q₂ < dist (e q₁) (e q₂)) :
    C.length ≤ 3 * k := by
  classical
  -- Direct disjoint-union cardinality bound by induction on `C`
  have hball_sum : ∀ L : List (Fin (Fintype.card P)),
      (∀ q ∈ L, fairRadius (3 * k) (e q) ≤ r' q) →
      (L.Pairwise fun q₁ q₂ => r' q₁ + r' q₂ < dist (e q₁) (e q₂)) →
      (L.length : ℝ) * ((Fintype.card P : ℝ) / ((3 * k : ℕ) : ℝ)) ≤
        ((L.foldr (fun q acc => closedBallFinset (e q) (r' q) ∪ acc) ∅).card : ℝ) := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons a L ih =>
      intro hLlo hLsep
      rw [List.pairwise_cons] at hLsep
      have ha_lo : fairRadius (3 * k) (e a) ≤ r' a := hLlo a List.mem_cons_self
      have ha_card : (Fintype.card P : ℝ) / ((3 * k : ℕ) : ℝ) ≤
          ((closedBallFinset (e a) (r' a)).card : ℝ) := by
        have h1 := div_le_card_closedBallFinset_fairRadius (P := P) (k := 3 * k) (by omega) (e a)
        have h2 : (closedBallFinset (e a) (fairRadius (3 * k) (e a))).card ≤
            (closedBallFinset (e a) (r' a)).card := card_closedBallFinset_mono ha_lo
        exact h1.trans (by exact_mod_cast h2)
      have hdisj : Disjoint (closedBallFinset (e a) (r' a))
          (L.foldr (fun q acc => closedBallFinset (e q) (r' q) ∪ acc) ∅) := by
        rw [Finset.disjoint_left]
        intro x hxa hxL
        have hex : ∃ q ∈ L, x ∈ closedBallFinset (e q) (r' q) := by
          clear ih hLlo hLsep ha_lo ha_card hxa
          induction L with
          | nil => simp at hxL
          | cons b bs ihb =>
            simp only [List.foldr_cons, Finset.mem_union] at hxL
            rcases hxL with hxb | hxbs
            · exact ⟨b, List.mem_cons_self, hxb⟩
            · obtain ⟨q, hq, hxq⟩ := ihb hxbs
              exact ⟨q, List.mem_cons_of_mem b hq, hxq⟩
        obtain ⟨q, hq, hxq⟩ := hex
        rw [mem_closedBallFinset] at hxa hxq
        have htri : dist (e a) (e q) ≤ dist (e a) x + dist x (e q) := dist_triangle (e a) x (e q)
        rw [dist_comm x (e q)] at htri
        linarith [hLsep.1 q hq]
      simp only [List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
      have hih := ih (fun q hq => hLlo q (List.mem_cons_of_mem a hq)) hLsep.2
      linarith
  have hsum := hball_sum C hlo hsep
  have hle_univ : ((C.foldr (fun q acc => closedBallFinset (e q) (r' q) ∪ acc) ∅).card : ℝ) ≤
      (Fintype.card P : ℝ) := by
    exact_mod_cast Finset.card_le_univ _
  have hle : (C.length : ℝ) * ((Fintype.card P : ℝ) / ((3 * k : ℕ) : ℝ)) ≤ (Fintype.card P : ℝ) :=
    hsum.trans hle_univ
  have hn_pos : (0 : ℝ) < (Fintype.card P : ℝ) := Nat.cast_pos.2 (Fintype.card_pos (α := P))
  have h3k_pos : (0 : ℝ) < ((3 * k : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hmul : (C.length : ℝ) ≤ ((3 * k : ℕ) : ℝ) := by
    have h1 : (C.length : ℝ) * (Fintype.card P : ℝ) ≤
        (Fintype.card P : ℝ) * ((3 * k : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_right hle h3k_pos.le
      rwa [mul_assoc, div_mul_cancel₀ _ h3k_pos.ne'] at this
    nlinarith
  exact_mod_cast hmul

/-- Deterministic correctness of `approxFairRadiiLoopProg` whenever `r'` satisfies
`r_{3k}(p) < r'(p) ≤ r_k(p)` for all `p` (`main.tex:494-520`). -/
private theorem eval_approxFairRadiiLoopProg_good {P : Type*} [MetricSpace P] [Fintype P]
    [Nonempty P] {k : ℕ} (hk : 0 < k) (e : Fin (Fintype.card P) ≃ P)
    (r' : Fin (Fintype.card P) → ℝ)
    (hgood : ∀ i : Fin (Fintype.card P),
      fairRadius (3 * k) (e i) < r' i ∧ r' i ≤ fairRadius k (e i))
    (ps C : List (Fin (Fintype.card P))) (rtilde : Fin (Fintype.card P) → ℝ)
    (hC_exact : ∀ q ∈ C, rtilde q = fairRadius k (e q))
    (hC_sep : C.Pairwise fun q₁ q₂ => r' q₁ + r' q₂ < dist (e q₁) (e q₂))
    (hcross : ∀ q ∈ C, ∀ p ∈ ps, r' q ≤ r' p)
    (hps_sorted : ps.Pairwise fun p₁ p₂ => r' p₁ ≤ r' p₂)
    (hps_nodup : ps.Nodup)
    (hdisj_ps : ∀ q ∈ C, q ∉ ps) :
    ∃ r_out, (approxFairRadiiLoopProg k r' ps C rtilde).eval (metricOracle e) = some r_out ∧
      (∀ i ∈ ps, fairRadius k (e i) ≤ r_out i ∧ r_out i ≤ 5 * fairRadius k (e i)) ∧
      (∀ i, i ∉ ps → r_out i = rtilde i) := by
  induction ps generalizing C rtilde with
  | nil =>
    exact ⟨rtilde, rfl, fun _ hi => by simp at hi, fun _ _ => rfl⟩
  | cons p ps ih =>
    rw [List.pairwise_cons] at hps_sorted
    rw [List.nodup_cons] at hps_nodup
    have hfind := eval_findIntersectingCenterProg e r' p C
    simp only [approxFairRadiiLoopProg, FreeM.eval_bind]
    cases hhit : (findIntersectingCenterProg r' p C).eval (metricOracle e) with
    | some qd =>
      rcases qd with ⟨q, d⟩
      obtain ⟨hqC, hd_eq, hdist_le⟩ := hfind.1 q d hhit
      dsimp only
      simp only [FreeM.eval_bind]
      set rtilde' : Fin (Fintype.card P) → ℝ := fun j => if j = p then d + rtilde q else rtilde j
      have hC_exact' : ∀ x ∈ C, rtilde' x = fairRadius k (e x) := by
        intro x hx
        have hxp : x ≠ p := fun h => hdisj_ps x hx (h ▸ List.mem_cons_self)
        simp [rtilde', hxp, hC_exact x hx]
      obtain ⟨r_out, hrout_eq, hrout_ps, hrout_other⟩ :=
        ih C rtilde' hC_exact' hC_sep
          (fun x hx y hy => hcross x hx y (List.mem_cons_of_mem p hy))
          hps_sorted.2 hps_nodup.2 (fun x hx hy => hdisj_ps x hx (List.mem_cons_of_mem p hy))
      refine ⟨r_out, hrout_eq, ?_, ?_⟩
      · intro i hi
        rcases List.mem_cons.1 hi with rfl | hi'
        · rw [hrout_other i hps_nodup.1]
          simp only [rtilde', ↓reduceIte, hd_eq, hC_exact q hqC]
          have htri1 : fairRadius k (e i) ≤ dist (e i) (e q) + fairRadius k (e q) :=
            fairRadius_le_dist_add hk (e i) (e q)
          have htri2 : fairRadius k (e q) ≤ dist (e q) (e i) + fairRadius k (e i) :=
            fairRadius_le_dist_add hk (e q) (e i)
          rw [dist_comm (e q) (e i)] at htri2
          have hrq_le : r' q ≤ r' i := hcross q hqC i List.mem_cons_self
          have hri_le : r' i ≤ fairRadius k (e i) := (hgood i).2
          exact ⟨htri1, by linarith⟩
        · exact hrout_ps i hi'
      · intro i hi
        have hip : i ≠ p := fun h => hi (h ▸ List.mem_cons_self)
        have hips : i ∉ ps := fun h => hi (List.mem_cons_of_mem p h)
        rw [hrout_other i hips]
        simp [rtilde', hip]
    | none =>
      have hnohit := hfind.2 hhit
      dsimp only
      simp only [FreeM.eval_bind, eval_computeFairRadiusProg hk e p]
      set rtilde' : Fin (Fintype.card P) → ℝ :=
        fun j => if j = p then fairRadius k (e p) else rtilde j
      set C' := C ++ [p]
      have hC'_sep : C'.Pairwise fun q₁ q₂ => r' q₁ + r' q₂ < dist (e q₁) (e q₂) := by
        refine List.pairwise_append.2 ⟨hC_sep, List.pairwise_singleton _ _, ?_⟩
        intro q hq b hb
        rw [List.mem_singleton.1 hb, dist_comm, add_comm]
        exact hnohit q hq
      have hC'_len : C'.length ≤ 3 * k :=
        length_le_three_mul_k_of_pairwise_disjoint hk e r' C' (fun q _ => (hgood q).1.le) hC'_sep
      have hnot_gt : ¬ 3 * k < C'.length := not_lt.2 hC'_len
      simp only [ite_eq_right hnot_gt]
      have hC'_exact : ∀ x ∈ C', rtilde' x = fairRadius k (e x) := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · have hxp : x ≠ p := fun h => hdisj_ps x hx (h ▸ List.mem_cons_self)
          simp [rtilde', hxp, hC_exact x hx]
        · rw [List.mem_singleton.1 hx]
          simp [rtilde']
      have hcross' : ∀ x ∈ C', ∀ y ∈ ps, r' x ≤ r' y := by
        intro x hx y hy
        rcases List.mem_append.1 hx with hx | hx
        · exact hcross x hx y (List.mem_cons_of_mem p hy)
        · rw [List.mem_singleton.1 hx]
          exact hps_sorted.1 y hy
      have hdisj' : ∀ x ∈ C', x ∉ ps := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact fun hy => hdisj_ps x hx (List.mem_cons_of_mem p hy)
        · rw [List.mem_singleton.1 hx]
          exact hps_nodup.1
      obtain ⟨r_out, hrout_eq, hrout_ps, hrout_other⟩ :=
        ih C' rtilde' hC'_exact hC'_sep hcross' hps_sorted.2 hps_nodup.2 hdisj'
      refine ⟨r_out, hrout_eq, ?_, ?_⟩
      · intro i hi
        rcases List.mem_cons.1 hi with rfl | hi'
        · rw [hrout_other i hps_nodup.1]
          simp only [rtilde', ↓reduceIte]
          exact ⟨le_rfl, by linarith [fairRadius_nonneg k (e i)]⟩
        · exact hrout_ps i hi'
      · intro i hi
        have hip : i ≠ p := fun h => hi (h ▸ List.mem_cons_self)
        have hips : i ∉ ps := fun h => hi (List.mem_cons_of_mem p h)
        rw [hrout_other i hips]
        simp [rtilde', hip]

/-- Deterministic correctness of Algorithm 5 `approxFairRadiiProg`: for any sample `S` on which
`FairSampling` succeeds (`∀ p, r_{3k}(p) < r'(p) ≤ r_k(p)`), `approxFairRadiiProg` succeeds
(`= some r̃`) and produces a 5-approximation `r_k(p) ≤ r̃(p) ≤ 5 r_k(p)` for every `p ∈ P`. -/
theorem eval_approxFairRadiiProg_of_good_sample {P : Type*} [MetricSpace P] [Fintype P]
    [Nonempty P] {k : ℕ} {δ : ℝ} (hk : 0 < k) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (e : Fin (Fintype.card P) ≃ P)
    (S : Fin (sampleSize (Fintype.card P) k δ) → Fin (Fintype.card P))
    (hgood : ∀ p : P,
      fairRadius (3 * k) p < fairSamplingRadius k δ (fun j => e (S j)) p ∧
      fairSamplingRadius k δ (fun j => e (S j)) p ≤ fairRadius k p) :
    ∃ rtilde, (approxFairRadiiProg k δ S).eval (metricOracle e) = some rtilde ∧
      ∀ i : Fin (Fintype.card P),
        fairRadius k (e i) ≤ rtilde i ∧ rtilde i ≤ 5 * fairRadius k (e i) := by
  set r' := (fairSamplingProg k δ S).eval (metricOracle e)
  have hr'_good : ∀ i : Fin (Fintype.card P),
      fairRadius (3 * k) (e i) < r' i ∧ r' i ≤ fairRadius k (e i) := by
    intro i
    simpa [r', eval_fairSamplingProg hk hδ0 hδ1 e S i] using hgood (e i)
  set sorted := (sortByKeyProg r' (List.finRange (Fintype.card P))).eval (metricOracle e)
  have hperm : sorted.Perm (List.finRange (Fintype.card P)) :=
    perm_eval_sortByKeyProg e r' (List.finRange (Fintype.card P))
  have hsorted := pairwise_eval_sortByKeyProg e r' (List.finRange (Fintype.card P))
  have hnodup : sorted.Nodup := hperm.nodup_iff.2 (List.nodup_finRange _)
  obtain ⟨r_out, hrout_eq, hrout_ps, _⟩ :=
    eval_approxFairRadiiLoopProg_good hk e r' hr'_good sorted [] (fun _ => 0)
      (fun _ h => by simp at h) List.Pairwise.nil (fun _ h => by simp at h)
      hsorted hnodup (fun _ h => by simp at h)
  refine ⟨r_out, ?_, fun i => hrout_ps i (hperm.mem_iff.2 (List.mem_finRange i))⟩
  simpa [approxFairRadiiProg, FreeM.eval_bind, r', sorted] using hrout_eq

/-- Worst-case query-count bound for `approxFairRadiiLoopProg` (holds on both success and failure
runs, `main.tex:512-522`): at most `ps.length * (6 * k + 1) + (3 * k + 1 - C.length) * (38 * n)`
operations whenever `C.length ≤ 3 * k`. -/
theorem countQueries_approxFairRadiiLoopProg_le {P : Type*} [MetricSpace P] {n : ℕ}
    (pts : Fin n → P) (k : ℕ) (r' : Fin n → ℝ) (ps C : List (Fin n)) (rtilde : Fin n → ℝ)
    (hC : C.length ≤ 3 * k) :
    (approxFairRadiiLoopProg k r' ps C rtilde).countQueries (metricOracle pts) ≤
      ps.length * (6 * k + 1) + (3 * k + 1 - C.length) * (38 * n) := by
  induction ps generalizing C rtilde with
  | nil => simp [approxFairRadiiLoopProg]
  | cons p ps ih =>
    simp only [approxFairRadiiLoopProg, FreeM.countQueries_bind, List.length_cons]
    have hfind := countQueries_findIntersectingCenterProg_le pts r' p C
    have hmul_ps : (ps.length + 1) * (6 * k + 1) = ps.length * (6 * k + 1) + (6 * k + 1) := by ring
    cases (findIntersectingCenterProg r' p C).eval (metricOracle pts) with
    | some qd =>
      rcases qd with ⟨q, d⟩
      dsimp only
      simp only [FreeM.countQueries_bind, countQueries_tickStep]
      have hrec := ih C (fun j => if j = p then d + rtilde q else rtilde j) hC
      omega
    | none =>
      dsimp only
      simp only [FreeM.countQueries_bind, FreeM.countQueries_ite, FreeM.countQueries_pure]
      have hrk := countQueries_computeFairRadiusProg_le pts k p
      split_ifs with hgt
      · have h1 : 38 * n ≤ (3 * k + 1 - C.length) * (38 * n) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      · have hC' : (C ++ [p]).length ≤ 3 * k := by omega
        have hrec := ih (C ++ [p])
          (fun j => if j = p then (computeFairRadiusProg k p).eval (metricOracle pts) else rtilde j)
          hC'
        have hsub : (3 * k + 1 - C.length) * (38 * n) =
            (3 * k + 1 - (C ++ [p]).length) * (38 * n) + 38 * n := by
          have hlen : (C ++ [p]).length = C.length + 1 := by simp
          rw [hlen]
          have : 3 * k + 1 - C.length = (3 * k + 1 - (C.length + 1)) + 1 := by omega
          rw [this, Nat.add_mul, Nat.one_mul]
        omega

/-- Worst-case operation count of Algorithm 5 `approxFairRadiiProg` (for EVERY sample `S`, both
success and failure runs, `main.tex:512-522`). -/
theorem countQueries_approxFairRadiiProg_le {P : Type*} [MetricSpace P] {n : ℕ}
    (pts : Fin n → P) (k : ℕ) (δ : ℝ) (S : Fin (sampleSize n k δ) → Fin n) :
    (approxFairRadiiProg k δ S).countQueries (metricOracle pts) ≤
      sampleSize n k δ + 38 * n * sampleSize n k δ + n * Nat.clog 2 n +
        n * (6 * k + 1) + (3 * k + 1) * (38 * n) := by
  have hc1 := countQueries_fairSamplingProg_le pts k δ S
  set r' := (fairSamplingProg k δ S).eval (metricOracle pts)
  have hc2 := countQueries_sortByKeyProg_le pts r' (List.finRange n)
  simp only [List.length_finRange] at hc2
  set sorted := (sortByKeyProg r' (List.finRange n)).eval (metricOracle pts)
  have hsorted_len : sorted.length = n := by
    have hp := perm_eval_sortByKeyProg pts r' (List.finRange n)
    simpa [List.length_finRange] using hp.length_eq
  have hc3 :=
    countQueries_approxFairRadiiLoopProg_le pts k r' sorted [] (fun _ => 0) (Nat.zero_le _)
  simp only [List.length_nil, Nat.sub_zero, hsorted_len] at hc3
  have hbind : (approxFairRadiiProg k δ S).countQueries (metricOracle pts) =
      (fairSamplingProg k δ S).countQueries (metricOracle pts) +
      (sortByKeyProg r' (List.finRange n)).countQueries (metricOracle pts) +
      (approxFairRadiiLoopProg k r' sorted [] (fun _ => 0)).countQueries (metricOracle pts) := by
    simp only [approxFairRadiiProg, FreeM.countQueries_bind, add_assoc]
    rfl
  rw [hbind]
  omega

/-- Real-valued worst-case `O(k n \log(n / \delta))` running-time bound for Algorithm 5
`approxFairRadiiProg` (`main.tex:489, 512-522`). -/
theorem countQueries_approxFairRadiiProg_real_le {P : Type*} [MetricSpace P] [Fintype P]
    [Nonempty P] {k : ℕ} {δ : ℝ} (hk : 0 < k) (hn : 2 ≤ Fintype.card P)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (e : Fin (Fintype.card P) ≃ P)
    (S : Fin (sampleSize (Fintype.card P) k δ) → Fin (Fintype.card P)) :
    ((approxFairRadiiProg k δ S).countQueries (metricOracle e) : ℝ) ≤
      9000 * (k : ℝ) * (Fintype.card P : ℝ) * Real.log ((Fintype.card P : ℝ) / δ) := by
  have hnat := countQueries_approxFairRadiiProg_le e k δ S
  have hn_pos : 0 < Fintype.card P := by omega
  have hL_le : (sampleLogCeil (Fintype.card P) δ : ℝ) ≤
      6 * Real.log ((Fintype.card P : ℝ) / δ) :=
    (sampleLogCeil_le_real hn_pos hδ0 hδ1).2 hn
  have hnd_ge : (2 : ℝ) ≤ (Fintype.card P : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]
    have : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hn
    nlinarith
  have hlog_ge : (1 : ℝ) / 2 ≤ Real.log ((Fintype.card P : ℝ) / δ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hnd_ge)
  have hlogn_le : Real.log (Fintype.card P : ℝ) ≤ Real.log ((Fintype.card P : ℝ) / δ) :=
    Real.log_le_log (by positivity) (by
      rw [le_div_iff₀ hδ0]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card P)])
  have hclog_le : (Nat.clog 2 (Fintype.card P) : ℝ) ≤
      4 * Real.log ((Fintype.card P : ℝ) / δ) := by
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hnatlog : (Nat.log 2 (Fintype.card P) : ℝ) ≤
        Real.log (Fintype.card P : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      have hpow : ((2 ^ Nat.log 2 (Fintype.card P) : ℕ) : ℝ) ≤ (Fintype.card P : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hln := Real.log_le_log (by positivity) hpow
      simpa [Real.log_pow] using hln
    have hnatlog_le : (Nat.log 2 (Fintype.card P) : ℝ) ≤ 2 * Real.log (Fintype.card P : ℝ) := by
      have h1 : Real.log (Fintype.card P : ℝ) / Real.log 2 ≤
          Real.log (Fintype.card P : ℝ) / ((1 : ℝ) / 2) :=
        div_le_div_of_nonneg_left
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card P)))
          (by norm_num) half_le_log_two
      linarith
    have hcl : (Nat.clog 2 (Fintype.card P) : ℝ) ≤ (Nat.log 2 (Fintype.card P) : ℝ) + 1 := by
      have : Nat.clog 2 (Fintype.card P) ≤ Nat.log 2 (Fintype.card P) + 1 :=
        Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) (Fintype.card P)).le
      exact_mod_cast this
    linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn1 : (1 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hn_pos
  have hs_le : (sampleSize (Fintype.card P) k δ : ℝ) ≤
      216 * (k : ℝ) * Real.log ((Fintype.card P : ℝ) / δ) := by
    have hs_eq : (sampleSize (Fintype.card P) k δ : ℝ) =
        36 * (k : ℝ) * (sampleLogCeil (Fintype.card P) δ : ℝ) := by
      simp [sampleSize]
    rw [hs_eq]
    nlinarith
  have hcast : ((approxFairRadiiProg k δ S).countQueries (metricOracle e) : ℝ) ≤
      (sampleSize (Fintype.card P) k δ : ℝ) +
      38 * (Fintype.card P : ℝ) * (sampleSize (Fintype.card P) k δ : ℝ) +
      (Fintype.card P : ℝ) * (Nat.clog 2 (Fintype.card P) : ℝ) +
      (Fintype.card P : ℝ) * (6 * (k : ℝ) + 1) +
      (3 * (k : ℝ) + 1) * (38 * (Fintype.card P : ℝ)) := by
    exact_mod_cast hnat
  have hkn_log : (k : ℝ) * (Fintype.card P : ℝ) ≤
      2 * (k : ℝ) * (Fintype.card P : ℝ) * Real.log ((Fintype.card P : ℝ) / δ) := by
    have h1 : (1 : ℝ) ≤ 2 * Real.log ((Fintype.card P : ℝ) / δ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1
      (by positivity : (0 : ℝ) ≤ (k : ℝ) * (Fintype.card P : ℝ))
    linarith
  have ht1 : (sampleSize (Fintype.card P) k δ : ℝ) ≤
      216 * (k : ℝ) * (Fintype.card P : ℝ) * Real.log ((Fintype.card P : ℝ) / δ) := by
    have hmul := mul_le_mul_of_nonneg_right hn1
      (by positivity : (0 : ℝ) ≤ 216 * (k : ℝ) * Real.log ((Fintype.card P : ℝ) / δ))
    linarith
  have ht2 : 38 * (Fintype.card P : ℝ) * (sampleSize (Fintype.card P) k δ : ℝ) ≤
      8208 * (k : ℝ) * (Fintype.card P : ℝ) * Real.log ((Fintype.card P : ℝ) / δ) := by
    have := mul_le_mul_of_nonneg_left hs_le (by positivity : (0 : ℝ) ≤ 38 * (Fintype.card P : ℝ))
    linarith
  have ht3 : (Fintype.card P : ℝ) * (Nat.clog 2 (Fintype.card P) : ℝ) ≤
      4 * (k : ℝ) * (Fintype.card P : ℝ) * Real.log ((Fintype.card P : ℝ) / δ) := by
    have h1 := mul_le_mul_of_nonneg_left hclog_le (Nat.cast_nonneg (α := ℝ) (Fintype.card P))
    have h2 := mul_le_mul_of_nonneg_right hk1
      (by positivity : (0 : ℝ) ≤ 4 * (Fintype.card P : ℝ) * Real.log ((Fintype.card P : ℝ) / δ))
    linarith
  have ht4 : (Fintype.card P : ℝ) * (6 * (k : ℝ) + 1) +
      (3 * (k : ℝ) + 1) * (38 * (Fintype.card P : ℝ)) ≤
      320 * (k : ℝ) * (Fintype.card P : ℝ) * Real.log ((Fintype.card P : ℝ) / δ) := by
    have h1 : (Fintype.card P : ℝ) * (6 * (k : ℝ) + 1) +
        (3 * (k : ℝ) + 1) * (38 * (Fintype.card P : ℝ)) ≤
        160 * (k : ℝ) * (Fintype.card P : ℝ) := by nlinarith
    linarith
  linarith

/-- **Lemma `lem: approx Fair Radii` (Probability and Running Time; also Result 2 at
`main.tex:94-98`)** (`main.tex:488-523`): given `0 < k`, `6 * k ≤ n`, `δ ∈ (0, 1)`, and distinct
distances from each point (`∀ p, Function.Injective (dist p)`), Algorithm 5 `ApproxFairRadii`:
1. succeeds with probability at least `1 - δ` under uniform-with-replacement sampling and outputs
   `r̃` satisfying `r_k(p) ≤ r̃(p) ≤ 5 r_k(p)` for all `p ∈ P`; and
2. runs in at most `9000 k n \ln(n / \delta)` (`O(k n \log(n / \delta))`) operations for every
   sample `S` (both success and failure cases). -/
theorem lemma_approx_fair_radii {P : Type*} [MetricSpace P] [Fintype P] [Nonempty P]
    {k : ℕ} {δ : ℝ} (hk : 0 < k) (hkn : 6 * k ≤ Fintype.card P)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hinj : ∀ p : P, Function.Injective (dist p))
    (e : Fin (Fintype.card P) ≃ P) :
    let s := sampleSize (Fintype.card P) k δ
    1 - δ ≤ ((uniformOfFintype (Fin s → Fin (Fintype.card P))).toOuterMeasure
      {S | ∃ rtilde, (approxFairRadiiProg k δ S).eval (metricOracle e) = some rtilde ∧
        ∀ i : Fin (Fintype.card P),
          fairRadius k (e i) ≤ rtilde i ∧ rtilde i ≤ 5 * fairRadius k (e i)}).toReal ∧
    ∀ S : Fin s → Fin (Fintype.card P),
      ((approxFairRadiiProg k δ S).countQueries (metricOracle e) : ℝ) ≤
        9000 * (k : ℝ) * (Fintype.card P : ℝ) * Real.log ((Fintype.card P : ℝ) / δ) := by
  set s := sampleSize (Fintype.card P) k δ
  have hn2 : 2 ≤ Fintype.card P := by omega
  refine ⟨?_, fun S => countQueries_approxFairRadiiProg_real_le hk hn2 hδ0 hδ1 e S⟩
  -- Transfer uniform probability along `e` via bijection `(Fin s → Fin n) ≃ (Fin s → P)`
  have hprob := fairSampling_prob_ge hk hkn hδ0 hδ1 hinj
  set goodP : Set (Fin s → P) :=
    {S | ∀ p : P, fairRadius (3 * k) p < fairSamplingRadius k δ S p ∧
      fairSamplingRadius k δ S p ≤ fairRadius k p}
  set goodFin : Set (Fin s → Fin (Fintype.card P)) :=
    {S | ∀ p : P, fairRadius (3 * k) p < fairSamplingRadius k δ (fun j => e (S j)) p ∧
      fairSamplingRadius k δ (fun j => e (S j)) p ≤ fairRadius k p}
  set target : Set (Fin s → Fin (Fintype.card P)) :=
    {S | ∃ rtilde, (approxFairRadiiProg k δ S).eval (metricOracle e) = some rtilde ∧
      ∀ i : Fin (Fintype.card P),
        fairRadius k (e i) ≤ rtilde i ∧ rtilde i ≤ 5 * fairRadius k (e i)}
  have hsub : goodFin ⊆ target := fun S hS =>
    eval_approxFairRadiiProg_of_good_sample hk hδ0 hδ1 e S hS
  have heq_prob : ((uniformOfFintype (Fin s → Fin (Fintype.card P))).toOuterMeasure
      goodFin).toReal = ((uniformOfFintype (Fin s → P)).toOuterMeasure goodP).toReal := by
    classical
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
    let eqv : (Fin s → Fin (Fintype.card P)) ≃ (Fin s → P) := Equiv.piCongrRight fun _ => e
    refine Fintype.sum_equiv eqv _ _ fun S => ?_
    have hcard_eq : Fintype.card (Fin s → Fin (Fintype.card P)) = Fintype.card (Fin s → P) :=
      Fintype.card_congr eqv
    have hmem_iff : S ∈ goodFin ↔ eqv S ∈ goodP := Iff.rfl
    simp only [hmem_iff, uniformOfFintype_apply, hcard_eq]
  have hmono : ((uniformOfFintype (Fin s → Fin (Fintype.card P))).toOuterMeasure
      goodFin).toReal ≤
      ((uniformOfFintype (Fin s → Fin (Fintype.card P))).toOuterMeasure target).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ((uniformOfFintype _).toOuterMeasure.mono hsub)
  linarith

end ApproxFairRadiiAlgo

end Papers.arxiv_2412_04943
