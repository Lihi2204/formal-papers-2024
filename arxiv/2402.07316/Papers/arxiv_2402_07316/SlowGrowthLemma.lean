module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Zbarsky, "Bounds on Growth and
   Impossibility of Collapse for Point Vortex Systems", arXiv:2402.07316,
   https://arxiv.org/abs/2402.07316. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07316.SlowGrowthDefs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-!
# Slow-Growth Inductive Lemma

Formalization of Section 6 Lemma 12 (`\label{lem:nocollisionsandslowgrowth}`,
`\eqref{lemmaconclusion}`) from `arXiv:2402.07316` (*Bounds on Growth and Impossibility of
Collapse for Point Vortex Systems*) under standard Lean axioms:

* **Uniform `m ↦ -m`-symmetric threshold**: `lemma12Threshold m ε`, depending only on `m` and
  `ε`, controlling Claim 13 (`claim13Threshold`), scale-separation ratios (`clusterScaleConst`),
  energy approximation (`subclusterEnergyApproxConst`), and energy drift (`subclusterDerivConst`).
* **Gap-clustering equivalence relation**: geometric bucket pigeonhole over the `< k ^ 2`
  off-diagonal pairs `{μ < ν}` producing an empty log-scale gap `(z_low, 3 * A ^ 2 * z_low)` and
  an induced equivalence partition `U : Fin ℓ → Finset (Fin n)` (`2 ≤ ℓ < k`).
* **Bootstrap scale-separation preservation**: hitting-time continuity argument on `[0, L]`
  (applied forward or via time reversal `m ↦ -m`) proving that `U` and every composite class
  `U r` remain `clusterScaleConst m`-scale-separated across the entire interval.
* **Lemma 12**: `lemma12_subsetOrderMass_of_le`, `lemma12_subsetOrderMass`,
  `lemma12_subsetOrderMass_rpow`, `lemma12_orderMass_of_le`, `lemma12_orderMass`,
  `lemma12_simpleMass_of_le`, `lemma12_simpleMass`, and `lemma12_simpleMass_rpow`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_07316

open Filter Function Real Set
open scoped Topology

/-! ### Uniform Threshold and Elementary Logarithmic Scale Lemmas -/

section ThresholdAndScale

/-- Uniform `m ↦ -m`-symmetric threshold `T₀(m, ε) > 1` for Lemma 12, independent of cluster `S`
and partition size `k`. -/
def lemma12Threshold {n : ℕ} (m : Fin n → ℝ) (ε : ℝ) : ℝ :=
  max (Real.exp (32 * Real.log (2 * clusterScaleConst m) / ε) + 2)
    (Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ fun S : Finset (Fin n) ↦
      max (claim13Threshold m S (ε / 2))
        (Real.exp (4 * (2 * subclusterEnergyApproxConst m + subclusterDerivConst m) /
          (minSubclusterWeightBound m S * ε)) + 2))

/-- Definitional unfolding of `lemma12Threshold`. -/
theorem lemma12Threshold_def {n : ℕ} (m : Fin n → ℝ) (ε : ℝ) :
    lemma12Threshold m ε =
      max (Real.exp (32 * Real.log (2 * clusterScaleConst m) / ε) + 2)
        (Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ fun S : Finset (Fin n) ↦
          max (claim13Threshold m S (ε / 2))
            (Real.exp (4 * (2 * subclusterEnergyApproxConst m + subclusterDerivConst m) /
              (minSubclusterWeightBound m S * ε)) + 2)) := by rfl

/-- Mass-negation invariance `lemma12Threshold (-m) ε = lemma12Threshold m ε`. -/
@[simp, grind =]
theorem lemma12Threshold_neg {n : ℕ} (m : Fin n → ℝ) (ε : ℝ) :
    lemma12Threshold (-m) ε = lemma12Threshold m ε := by
  simp only [lemma12Threshold_def, clusterScaleConst_neg, claim13Threshold_neg,
    subclusterEnergyApproxConst_neg, subclusterDerivConst_neg, minSubclusterWeightBound_neg]

/-- `1 < lemma12Threshold m ε` for all `m` and `ε`. -/
theorem one_lt_lemma12Threshold {n : ℕ} (m : Fin n → ℝ) (ε : ℝ) :
    1 < lemma12Threshold m ε := by
  rw [lemma12Threshold_def]
  refine lt_of_lt_of_le ?_ (le_max_left _ _)
  linarith [Real.exp_pos (32 * Real.log (2 * clusterScaleConst m) / ε)]

private lemma norm_sub_le_three {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a - d‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ :=
  calc ‖a - d‖ = ‖(a - b) + (b - c) + (c - d)‖ := by congr 1; abel
    _ ≤ ‖(a - b) + (b - c)‖ + ‖c - d‖ := norm_add_le _ _
    _ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ := by gcongr; exact norm_add_le _ _

private lemma continuousOn_finset_sum_loc {α β M : Type*} [TopologicalSpace α]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M] (A : Finset β)
    {f : β → α → M} {s : Set α} (hf : ∀ i ∈ A, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ A, f i x) s := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a B ha ih =>
    exact ((hf a (Finset.mem_insert_self a B)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
      fun x _ ↦ by simp [Finset.sum_insert ha]

private lemma sup'_le_of_lemma12Threshold {n : ℕ} {m : Fin n → ℝ} {ε T : ℝ}
    (hT : lemma12Threshold m ε ≤ T) (S : Finset (Fin n)) :
    max (claim13Threshold m S (ε / 2))
      (Real.exp (4 * (2 * subclusterEnergyApproxConst m + subclusterDerivConst m) /
        (minSubclusterWeightBound m S * ε)) + 2) ≤ T :=
  (Finset.le_sup' _ (Finset.mem_univ S)).trans
    ((le_max_right _ _).trans ((lemma12Threshold_def m ε).symm ▸ hT))

private lemma claim13Threshold_le_of_lemma12Threshold {n : ℕ} {m : Fin n → ℝ} {ε T : ℝ}
    (hT : lemma12Threshold m ε ≤ T) (S : Finset (Fin n)) :
    claim13Threshold m S (ε / 2) ≤ T :=
  (le_max_left _ _).trans (sup'_le_of_lemma12Threshold hT S)

private lemma log_clusterScaleConst_le_of_lemma12Threshold {n : ℕ} {m : Fin n → ℝ} {ε T : ℝ}
    (hε : 0 < ε) (hT : lemma12Threshold m ε ≤ T) :
    Real.log (2 * clusterScaleConst m) ≤ (ε / 32) * Real.log T := by
  have hexp : Real.exp (32 * Real.log (2 * clusterScaleConst m) / ε) < T := by
    have hle := (le_max_left _ _).trans ((lemma12Threshold_def m ε).symm ▸ hT); linarith
  have hlog : 32 * Real.log (2 * clusterScaleConst m) / ε < Real.log T := by
    have := Real.log_lt_log (Real.exp_pos _) hexp; rwa [Real.log_exp] at this
  have hmul := (div_lt_iff₀ hε).mp hlog; rw [mul_comm (Real.log T) ε] at hmul; linarith

private lemma log_two_div_log_le_of_lemma12Threshold {n : ℕ} {m : Fin n → ℝ} {ε T : ℝ}
    (hε : 0 < ε) (hT : lemma12Threshold m ε ≤ T) : Real.log 2 / Real.log T ≤ ε / 32 := by
  have hlogT : 0 < Real.log T := Real.log_pos ((one_lt_lemma12Threshold m ε).trans_le hT)
  have hC0 := four_le_clusterScaleConst m
  have := (Real.log_le_log zero_lt_two (by linarith)).trans
    (log_clusterScaleConst_le_of_lemma12Threshold hε hT)
  rw [div_le_iff₀ hlogT]; linarith

private lemma two_mul_clusterScaleConst_le_rpow_of_lemma12Threshold {n : ℕ} {m : Fin n → ℝ}
    {ε T : ℝ} (hε : 0 < ε) (hT : lemma12Threshold m ε ≤ T) :
    2 * clusterScaleConst m ≤ T ^ (ε / 8) := by
  have hT1 : 1 < T := (one_lt_lemma12Threshold m ε).trans_le hT
  have hC0 := four_le_clusterScaleConst m
  have hexp := Real.exp_le_exp.mpr ((log_clusterScaleConst_le_of_lemma12Threshold hε hT).trans
    (mul_le_mul_of_nonneg_right (by linarith : ε / 32 ≤ ε / 8) (Real.log_pos hT1).le))
  rwa [Real.exp_log (by linarith), mul_comm (ε / 8) (Real.log T),
    ← Real.rpow_def_of_pos (zero_lt_one.trans hT1)] at hexp

private lemma four_mul_clusterScaleConst_le_rpow_of_lemma12Threshold {n : ℕ} {m : Fin n → ℝ}
    {ε T : ℝ} (hε : 0 < ε) (hT : lemma12Threshold m ε ≤ T) :
    4 * clusterScaleConst m ≤ T ^ (ε / 4) := by
  have hT1 : 1 < T := (one_lt_lemma12Threshold m ε).trans_le hT
  have hC0 := four_le_clusterScaleConst m
  have h2 := pow_le_pow_left₀ (by linarith)
    (two_mul_clusterScaleConst_le_rpow_of_lemma12Threshold hε hT) 2
  have h3 : (T ^ (ε / 8)) ^ (2 : ℕ) = T ^ (ε / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_lt_one.trans hT1).le]; push_cast; ring_nf
  exact (by nlinarith : 4 * clusterScaleConst m ≤ (2 * clusterScaleConst m) ^ 2).trans
    (h2.trans_eq h3)

private lemma deriv_approx_err_le_of_lemma12Threshold {n : ℕ} {m : Fin n → ℝ} {ε T : ℝ}
    (hε : 0 < ε) (hT : lemma12Threshold m ε ≤ T) (S : Finset (Fin n)) :
    (2 * subclusterEnergyApproxConst m + subclusterDerivConst m) /
        (minSubclusterWeightBound m S * Real.log T) ≤ ε / 4 := by
  have hlogT : 0 < Real.log T := Real.log_pos ((one_lt_lemma12Threshold m ε).trans_le hT)
  have hmin : 0 < minSubclusterWeightBound m S := minSubclusterWeightBound_pos m S
  have h2 := (le_max_right _ _).trans (sup'_le_of_lemma12Threshold hT S)
  have hlog : 4 * (2 * subclusterEnergyApproxConst m + subclusterDerivConst m) /
      (minSubclusterWeightBound m S * ε) < Real.log T := by
    have := Real.log_lt_log (Real.exp_pos _) (by linarith : _ < T); rwa [Real.log_exp] at this
  have hmul := (div_lt_iff₀ (mul_pos hmin hε)).mp hlog; rw [mul_comm (Real.log T)] at hmul
  rw [div_le_iff₀ (mul_pos hmin hlogT)]; linarith

private lemma clusterDist_le_rpow_of_le_shiftedLogDist {n : ℕ} {T c : ℝ} {m : Fin n → ℝ}
    {x : Fin n → ℂ} {A B : Finset (Fin n)} (hT : 1 < T) (hd : 0 < clusterDist m x A B)
    (hle : c ≤ shiftedLogDist T m x A B) : clusterDist m x A B ≤ T ^ (1 / 2 - c) :=
  (clusterDist_eq_rpow_shiftedLogDist hT hd).symm ▸
    Real.rpow_le_rpow_of_exponent_le hT.le (by linarith)

private lemma rpow_le_clusterDist_of_shiftedLogDist_le {n : ℕ} {T c : ℝ} {m : Fin n → ℝ}
    {x : Fin n → ℂ} {A B : Finset (Fin n)} (hT : 1 < T) (hd : 0 < clusterDist m x A B)
    (hle : shiftedLogDist T m x A B ≤ c) : T ^ (1 / 2 - c) ≤ clusterDist m x A B :=
  (clusterDist_eq_rpow_shiftedLogDist hT hd).symm ▸
    Real.rpow_le_rpow_of_exponent_le hT.le (by linarith)

private lemma le_shiftedLogDist_of_clusterDist_le_rpow {n : ℕ} {T c : ℝ} {m : Fin n → ℝ}
    {x : Fin n → ℂ} {A B : Finset (Fin n)} (hT : 1 < T) (hd : 0 < clusterDist m x A B)
    (hle : clusterDist m x A B ≤ T ^ (1 / 2 - c)) : c ≤ shiftedLogDist T m x A B := by
  have hlog := Real.log_le_log hd hle; rw [Real.log_rpow (zero_lt_one.trans hT)] at hlog
  rw [shiftedLogDist_apply, le_sub_iff_add_le, ← le_sub_iff_add_le',
    div_le_iff₀ (Real.log_pos hT)]; linarith

private lemma lt_shiftedLogDist_of_clusterDist_lt_rpow {n : ℕ} {T c : ℝ} {m : Fin n → ℝ}
    {x : Fin n → ℂ} {A B : Finset (Fin n)} (hT : 1 < T) (hd : 0 < clusterDist m x A B)
    (hlt : clusterDist m x A B < T ^ (1 / 2 - c)) : c < shiftedLogDist T m x A B := by
  have hlog := Real.log_lt_log hd hlt; rw [Real.log_rpow (zero_lt_one.trans hT)] at hlog
  rw [shiftedLogDist_apply, lt_sub_iff_add_lt, ← lt_sub_iff_add_lt',
    div_lt_iff₀ (Real.log_pos hT)]; linarith

private lemma half_eps_le_shiftedLogDist_of_dist_lt {n k : ℕ} {κ T ε f : ℝ} {m : Fin n → ℝ}
    {x : Fin n → ℂ} {S : Finset (Fin n)} {sub : Fin k → Finset (Fin n)} {b : Fin k → ℝ}
    (hT : 1 < T) (hlog2 : Real.log 2 / Real.log T ≤ ε / 32)
    (hκ : slowGrowthKappa S.card ≤ κ) (hm : SubsetOrderMassCondition κ m S)
    (hpart : IsSubclusterPartition S sub)
    (hsep : IsScaleSeparatedAt m T (clusterScaleConst m) x S sub b f)
    (hdist : ∀ a ∈ S, ∀ a' ∈ S, ‖x a - x a'‖ < T ^ (1 / 2 - ε))
    {μ ν : Fin k} (hμν : μ ≠ ν) : ε / 2 < shiftedLogDist T m x (sub μ) (sub ν) := by
  have hlogT : 0 < Real.log T := Real.log_pos hT; have hT_pos : 0 < T := zero_lt_one.trans hT
  have hκ_s := (cast_lt_slowGrowthKappa S.card).trans_le hκ
  obtain ⟨u, hu⟩ := hpart.nonempty μ; obtain ⟨v, hv⟩ := hpart.nonempty ν
  have huv := hdist u (hpart.subset μ hu) v (hpart.subset ν hv)
  obtain ⟨_, hsepμ, hisoμ⟩ := (isScaleSeparatedAt_iff.mp hsep).1 μ
  obtain ⟨_, hsepν, hisoν⟩ := (isScaleSeparatedAt_iff.mp hsep).1 ν
  have hbμ := hisoμ.norm_sub_ge hu (Finset.disjoint_left.mp (hpart.disjoint hμν.symm) hv)
  have hbν : b ν ≤ ‖x u - x v‖ := by
    rw [norm_sub_rev]
    exact hisoν.norm_sub_ge hv (Finset.disjoint_left.mp (hpart.disjoint hμν) hu)
  have hcu := norm_sub_clusterCenter_le_quarter hisoμ
    (hm.subsetMass_ne_zero hκ_s (hpart.subset μ) (hpart.nonempty μ)) hsepμ hu
  have hcv := norm_sub_clusterCenter_le_quarter hisoν
    (hm.subsetMass_ne_zero hκ_s (hpart.subset ν) (hpart.nonempty ν)) hsepν hv
  have htri : clusterDist m x (sub μ) (sub ν) ≤
      ‖x u - clusterCenter m x (sub μ)‖ + ‖x u - x v‖ + ‖x v - clusterCenter m x (sub ν)‖ := by
    rw [clusterDist_apply]
    simpa only [norm_sub_rev (clusterCenter m x (sub μ)) (x u)] using
      norm_sub_le_three (clusterCenter m x (sub μ)) (x u) (x v) (clusterCenter m x (sub ν))
  have hd_pos := (clusterDist_pos_of_scaleSeparated hκ_s hm hpart hsep hμν).2
  have hlog_lt : Real.log (clusterDist m x (sub μ) (sub ν)) <
      Real.log 2 + (1 / 2 - ε) * Real.log T := by
    have h1 := Real.log_lt_log hd_pos
      (by linarith : clusterDist m x (sub μ) (sub ν) < 2 * T ^ (1 / 2 - ε))
    rwa [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hT_pos _).ne',
      Real.log_rpow hT_pos] at h1
  have hdiv_lt : Real.log (clusterDist m x (sub μ) (sub ν)) / Real.log T <
      Real.log 2 / Real.log T + (1 / 2 - ε) := by
    rw [div_lt_iff₀ hlogT, add_mul, div_mul_cancel₀ _ hlogT.ne']; exact hlog_lt
  rw [shiftedLogDist_apply]; linarith [div_pos (Real.log_pos one_lt_two) hlogT]

private lemma abs_shiftedLogDist_sub_le_of_center_close {n : ℕ} {T : ℝ} {m : Fin n → ℝ}
    {x : Fin n → ℂ} {A₁ A₂ B₁ B₂ : Finset (Fin n)} (hT : 1 < T)
    (hd : 0 < clusterDist m x A₁ A₂)
    (hclose : ‖clusterCenter m x A₁ - clusterCenter m x B₁‖ +
        ‖clusterCenter m x A₂ - clusterCenter m x B₂‖ ≤ (1 / 2 : ℝ) * clusterDist m x A₁ A₂) :
    (1 / 2 : ℝ) * clusterDist m x A₁ A₂ ≤ clusterDist m x B₁ B₂ ∧
      clusterDist m x B₁ B₂ ≤ (3 / 2 : ℝ) * clusterDist m x A₁ A₂ ∧
      0 < clusterDist m x B₁ B₂ ∧
      |shiftedLogDist T m x B₁ B₂ - shiftedLogDist T m x A₁ A₂| ≤ Real.log 2 / Real.log T := by
  have htri1 : clusterDist m x A₁ A₂ ≤ ‖clusterCenter m x A₁ - clusterCenter m x B₁‖ +
      clusterDist m x B₁ B₂ + ‖clusterCenter m x A₂ - clusterCenter m x B₂‖ := by
    rw [clusterDist_apply, clusterDist_apply]
    simpa only [norm_sub_rev (clusterCenter m x B₂) (clusterCenter m x A₂)] using
      norm_sub_le_three (clusterCenter m x A₁) (clusterCenter m x B₁)
        (clusterCenter m x B₂) (clusterCenter m x A₂)
  have htri2 : clusterDist m x B₁ B₂ ≤ ‖clusterCenter m x A₁ - clusterCenter m x B₁‖ +
      clusterDist m x A₁ A₂ + ‖clusterCenter m x A₂ - clusterCenter m x B₂‖ := by
    rw [clusterDist_apply, clusterDist_apply]
    simpa only [norm_sub_rev (clusterCenter m x B₁) (clusterCenter m x A₁)] using
      norm_sub_le_three (clusterCenter m x B₁) (clusterCenter m x A₁)
        (clusterCenter m x A₂) (clusterCenter m x B₂)
  have hlow : (1 / 2 : ℝ) * clusterDist m x A₁ A₂ ≤ clusterDist m x B₁ B₂ := by linarith
  have hhigh : clusterDist m x B₁ B₂ ≤ (3 / 2 : ℝ) * clusterDist m x A₁ A₂ := by linarith
  have hdB : 0 < clusterDist m x B₁ B₂ := lt_of_lt_of_le (by linarith) hlow
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hlog_low : Real.log (clusterDist m x A₁ A₂) - Real.log 2 ≤
      Real.log (clusterDist m x B₁ B₂) := by
    have h1 := Real.log_le_log (half_pos hd) (by linarith : _ ≤ clusterDist m x B₁ B₂)
    rwa [Real.log_div hd.ne' two_ne_zero] at h1
  have hlog_high : Real.log (clusterDist m x B₁ B₂) ≤
      Real.log (clusterDist m x A₁ A₂) + Real.log 2 := by
    have h1 := Real.log_le_log hdB (hhigh.trans (by linarith : _ ≤ 2 * clusterDist m x A₁ A₂))
    rwa [Real.log_mul two_ne_zero hd.ne', add_comm (Real.log 2)] at h1
  refine ⟨hlow, hhigh, hdB, ?_⟩
  have heq : shiftedLogDist T m x B₁ B₂ - shiftedLogDist T m x A₁ A₂ =
      -(Real.log (clusterDist m x B₁ B₂) - Real.log (clusterDist m x A₁ A₂)) / Real.log T := by
    simp only [shiftedLogDist_apply]; ring
  rw [heq, abs_div, abs_neg, abs_of_pos hlogT]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hlogT.le

private lemma avgLogDist_sub_abs_le_on_Icc {n k : ℕ} {κ T f t₁ t₂ : ℝ} {m : Fin n → ℝ}
    {x : ℝ → Fin n → ℂ} {S : Finset (Fin n)} {sub : Fin k → Finset (Fin n)} {b : Fin k → ℝ}
    (hT : 1 < T) (hκ : (S.card : ℝ) < κ) (hm : SubsetOrderMassCondition κ m S)
    (hpart : IsSubclusterPartition S sub) (hx : IsPointVortexSolOn m (Icc t₁ t₂) x)
    (hlen : t₂ - t₁ ≤ T)
    (hsep : ∀ τ ∈ Icc t₁ t₂, IsScaleSeparatedAt m T (clusterScaleConst m) (x τ) S sub b f)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc t₁ t₂) (hs₂ : s₂ ∈ Icc t₁ t₂) :
    |avgLogDist T m (x s₁) S sub - avgLogDist T m (x s₂) S sub| ≤
      subclusterDerivConst m / (|subclusterMassWeightSum m sub| * Real.log T) := by
  have hsub : Icc (min s₁ s₂) (max s₁ s₂) ⊆ Icc t₁ t₂ :=
    Icc_subset_Icc (le_min hs₁.1 hs₂.1) (max_le hs₁.2 hs₂.2)
  have hchg := avgLogDist_change_le hT hκ hm hpart hx hsub (min_le_max (a := s₁) (b := s₂))
    (by have := le_min hs₁.1 hs₂.1; have := max_le hs₁.2 hs₂.2; linarith)
    (fun τ hτ ↦ hsep τ (hsub hτ))
  rcases le_total s₁ s₂ with h12 | h21
  · rwa [min_eq_left h12, max_eq_right h12, abs_sub_comm] at hchg
  · rwa [min_eq_right h21, max_eq_left h21] at hchg

end ThresholdAndScale

/-! ### Gap-Clustering Equivalence Relation (`3 ≤ k`) -/

section GapClustering

private lemma exists_empty_log_bucket {k : ℕ} (hk : 3 ≤ k) {ε' A : ℝ} (hε' : 0 < ε')
    (hA : 1 < A) {p : Fin k → Fin k → ℝ} (hp_symm : ∀ μ ν, p μ ν = p ν μ)
    (hp_ge : ∀ μ ν, μ ≠ ν → ε' ≤ p μ ν) {i₁ j₁ i₂ j₂ : Fin k} (hi₁ : i₁ < j₁) (hi₂ : i₂ < j₂)
    (hratio : (3 * A ^ 2) ^ (k ^ 2) ≤ p i₁ j₁ / p i₂ j₂) :
    ∃ z_low z_high : ℝ, ε' ≤ z_low ∧ z_high = 3 * A ^ 2 * z_low ∧
      (∀ μ ν : Fin k, μ ≠ ν → p μ ν ≤ z_low ∨ z_high ≤ p μ ν) ∧
      (∃ μ₀ ν₀ : Fin k, μ₀ ≠ ν₀ ∧ p μ₀ ν₀ ≤ z_low) ∧
      (∃ μ₁ ν₁ : Fin k, μ₁ ≠ ν₁ ∧ z_high ≤ p μ₁ ν₁) := by
  classical
  let G : ℝ := 3 * A ^ 2; have hG : 1 < G := by nlinarith
  let Pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun q : Fin k × Fin k ↦ q.1 < q.2
  have hPairs_ne : Pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩⟩
  have hPairs_card : Pairs.card < k ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq] using
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset
        (Finset.filter_subset _ (Finset.univ : Finset (Fin k × Fin k)))).mpr
        ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _,
          fun hm ↦ Nat.lt_irrefl 0 (Finset.mem_filter.mp hm).2⟩)
  obtain ⟨q_min, hq_mem, hq_min⟩ :=
    Finset.exists_min_image Pairs (fun q : Fin k × Fin k ↦ p q.1 q.2) hPairs_ne
  have hq_ne : q_min.1 ≠ q_min.2 := (Finset.mem_filter.mp hq_mem).2.ne
  let p_min : ℝ := p q_min.1 q_min.2; have hpmin_ge : ε' ≤ p_min := hp_ge q_min.1 q_min.2 hq_ne
  have hpmin_pos : 0 < p_min := hε'.trans_le hpmin_ge
  have hpmin_le : ∀ μ ν : Fin k, μ ≠ ν → p_min ≤ p μ ν := fun μ ν hμν ↦ by
    have hle := hq_min (min μ ν, max μ ν)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, min_lt_max.mpr hμν⟩)
    rcases lt_or_gt_of_ne hμν with h | h
    · simpa [min_eq_left h.le, max_eq_right h.le] using hle
    · simpa [min_eq_right h.le, max_eq_left h.le, hp_symm ν μ] using hle
  let Hit : Finset (Fin (k ^ 2)) := Finset.univ.filter fun r : Fin (k ^ 2) ↦
    ∃ q ∈ Pairs, p_min * G ^ r.val < p q.1 q.2 ∧ p q.1 q.2 < p_min * G ^ (r.val + 1)
  let f : Fin (k ^ 2) → Fin k × Fin k := fun r ↦
    if hr : r ∈ Hit then (Finset.mem_filter.mp hr).2.choose else q_min
  have hmaps : MapsTo f Hit Pairs := fun r hr ↦ by
    rw [show f r = (Finset.mem_filter.mp hr).2.choose from dite_eq_left_of_eq_true (eq_true hr)]
    exact (Finset.mem_filter.mp hr).2.choose_spec.1
  have hinj : InjOn f Hit := fun r₁ hr₁ r₂ hr₂ heq ↦ by
    have hf₁ : f r₁ = (Finset.mem_filter.mp hr₁).2.choose := dite_eq_left_of_eq_true (eq_true hr₁)
    have hf₂ : f r₂ = (Finset.mem_filter.mp hr₂).2.choose := dite_eq_left_of_eq_true (eq_true hr₂)
    have hspec₁ := (Finset.mem_filter.mp hr₁).2.choose_spec.2
    have hspec₂ := (Finset.mem_filter.mp hr₂).2.choose_spec.2
    rw [← hf₁, heq, hf₂] at hspec₁
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
    · nlinarith [mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hG.le (show r₁.val + 1 ≤ r₂.val from hlt)) hpmin_pos.le]
    · nlinarith [mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hG.le (show r₂.val + 1 ≤ r₁.val from hlt)) hpmin_pos.le]
  have hHit_lt : Hit.card < (Finset.univ : Finset (Fin (k ^ 2))).card := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_le_card_of_injOn f hmaps hinj).trans_lt hPairs_card
  obtain ⟨r₀, _, hr₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hHit_lt
  let z_low : ℝ := p_min * G ^ r₀.val; let z_high : ℝ := p_min * G ^ (r₀.val + 1)
  have hpow1 : (1 : ℝ) ≤ G ^ r₀.val := one_le_pow₀ hG.le
  refine ⟨z_low, z_high, hpmin_ge.trans (le_mul_of_one_le_right hpmin_pos.le hpow1),
    by dsimp only [z_low, z_high]; rw [pow_succ']; ring, ?_,
    ⟨q_min.1, q_min.2, hq_ne, le_mul_of_one_le_right hpmin_pos.le hpow1⟩, ⟨i₁, j₁, hi₁.ne, ?_⟩⟩
  · intro μ ν hμν; by_contra hmid; push Not at hmid
    have hp_eq : p (min μ ν) (max μ ν) = p μ ν := by
      rcases lt_or_gt_of_ne hμν with h | h
      · simp [min_eq_left h.le, max_eq_right h.le]
      · simp [min_eq_right h.le, max_eq_left h.le, hp_symm ν μ]
    exact hr₀_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(min μ ν, max μ ν),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, min_lt_max.mpr hμν⟩, by rwa [hp_eq]⟩⟩)
  · have hi₂_pos : 0 < p i₂ j₂ := hε'.trans_le (hp_ge i₂ j₂ hi₂.ne)
    have hmul : G ^ (k ^ 2) * p i₂ j₂ ≤ p i₁ j₁ := (le_div_iff₀ hi₂_pos).mp hratio
    have h1 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hG.le (show r₀.val + 1 ≤ k ^ 2 from r₀.isLt)) hpmin_pos.le
    have h2 := mul_le_mul_of_nonneg_right (hpmin_le i₂ j₂ hi₂.ne)
      (pow_nonneg (by positivity : (0 : ℝ) ≤ G) (k ^ 2))
    rw [mul_comm (p i₂ j₂)] at h2; exact h1.trans (h2.trans hmul)

private lemma equiv_class_partition {k : ℕ} (rRel : Fin k → Fin k → Prop)
    (hequiv : Equivalence rRel) :
    ∃ (ℓ : ℕ) (classSub : Fin ℓ → Finset (Fin k)),
      (∀ r : Fin ℓ, (classSub r).Nonempty) ∧
      Pairwise (fun r r' ↦ Disjoint (classSub r) (classSub r')) ∧
      Finset.univ.biUnion classSub = Finset.univ ∧
      ∀ r r' : Fin ℓ, ∀ μ ∈ classSub r, ∀ ν ∈ classSub r', r = r' ↔ rRel μ ν := by
  classical
  let C : Fin k → Finset (Fin k) := fun μ ↦ Finset.univ.filter fun ν ↦ rRel μ ν
  have hC_mem : ∀ μ ν, ν ∈ C μ ↔ rRel μ ν := fun μ ν ↦ by simp [C]
  have hC_eq : ∀ μ ν, C μ = C ν ↔ rRel μ ν := fun μ ν ↦ ⟨fun h ↦
    (hC_mem μ ν).mp (h ▸ (hC_mem ν ν).mpr (hequiv.refl ν)), fun h ↦ Finset.ext fun x ↦ by
    simp only [hC_mem]
    exact ⟨fun hx ↦ hequiv.trans (hequiv.symm h) hx, fun hx ↦ hequiv.trans h hx⟩⟩
  let Classes : Finset (Finset (Fin k)) := Finset.univ.image C
  let e : Fin Classes.card ≃ Classes := Classes.equivFin.symm
  let classSub : Fin Classes.card → Finset (Fin k) := fun r ↦ (e r).1
  have hrep : ∀ r : Fin Classes.card, ∃ a : Fin k, classSub r = C a := fun r ↦ by
    rcases Finset.mem_image.mp (e r).2 with ⟨a, _, ha⟩; exact ⟨a, ha.symm⟩
  refine ⟨Classes.card, classSub, fun r ↦ ?_, fun r r' hrr' ↦ ?_, ?_, fun r r' μ hμ ν hν ↦ ?_⟩
  · obtain ⟨a, ha⟩ := hrep r; exact ⟨a, by rw [ha, hC_mem]; exact hequiv.refl a⟩
  · obtain ⟨a, ha⟩ := hrep r; obtain ⟨b, hb⟩ := hrep r'
    refine Finset.disjoint_left.mpr fun μ hμr hμr' ↦ hrr' (e.injective (Subtype.ext ?_))
    rw [show (e r).1 = classSub r from rfl, show (e r').1 = classSub r' from rfl, ha, hb]
    exact (hC_eq a b).mpr (hequiv.trans ((hC_mem a μ).mp (ha ▸ hμr))
      (hequiv.symm ((hC_mem b μ).mp (hb ▸ hμr'))))
  · ext μ; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    let r := e.symm ⟨C μ, Finset.mem_image_of_mem C (Finset.mem_univ μ)⟩
    have heq : classSub r = C μ := congrArg Subtype.val (e.apply_symm_apply _)
    exact ⟨r, by rw [heq, hC_mem]; exact hequiv.refl μ⟩
  · obtain ⟨a, ha⟩ := hrep r; obtain ⟨b, hb⟩ := hrep r'
    rw [ha, hC_mem] at hμ; rw [hb, hC_mem] at hν
    refine ⟨?_, fun hrel ↦ e.injective (Subtype.ext ?_)⟩
    · rintro rfl
      exact hequiv.trans (hequiv.symm hμ) (hequiv.trans ((hC_eq a b).mp (ha.symm.trans hb)) hν)
    · rw [show (e r).1 = classSub r from rfl, show (e r').1 = classSub r' from rfl, ha, hb, hC_eq]
      exact hequiv.trans hμ (hequiv.trans hrel (hequiv.symm hν))

private lemma gapPartition_exists {n k : ℕ} {κ T f ε : ℝ} {m : Fin n → ℝ} {x : Fin n → ℂ}
    {S : Finset (Fin n)} {sub : Fin k → Finset (Fin n)} {b : Fin k → ℝ}
    (hk : 3 ≤ k) (hT : 1 < T) (hlog2 : Real.log 2 / Real.log T ≤ ε / 32)
    (hκ : slowGrowthKappa S.card ≤ κ) (hm : SubsetOrderMassCondition κ m S)
    (hpart : IsSubclusterPartition S sub)
    (hsep : IsScaleSeparatedAt m T (clusterScaleConst m) x S sub b f)
    (hdist_ge : ∀ μ ν : Fin k, μ ≠ ν → ε / 2 ≤ shiftedLogDist T m x (sub μ) (sub ν))
    {i₁ j₁ i₂ j₂ : Fin k} (hi₁ : i₁ < j₁) (hi₂ : i₂ < j₂)
    (hratio : (3 * (slowGrowthAlpha S.card (k - 1)) ^ 2) ^ (k ^ 2) ≤
      shiftedLogDist T m x (sub i₁) (sub j₁) / shiftedLogDist T m x (sub i₂) (sub j₂)) :
    ∃ (ℓ : ℕ) (z_low : ℝ) (U : Fin ℓ → Finset (Fin n)) (classSub : Fin ℓ → Finset (Fin k)),
      2 ≤ ℓ ∧ ℓ < k ∧ ε / 2 ≤ z_low ∧ IsSubclusterPartition S U ∧
      (∀ r : Fin ℓ, (classSub r).Nonempty) ∧
      Pairwise (fun r r' ↦ Disjoint (classSub r) (classSub r')) ∧
      Finset.univ.biUnion classSub = Finset.univ ∧
      (∀ r : Fin ℓ, U r = (classSub r).biUnion sub) ∧ (∀ r : Fin ℓ, (classSub r).card < k) ∧
      (∀ r r' : Fin ℓ, r ≠ r' → ∀ μ ∈ classSub r, ∀ ν ∈ classSub r',
        shiftedLogDist T m x (sub μ) (sub ν) ≤ z_low) ∧
      (∀ r : Fin ℓ, ∀ μ ∈ classSub r, ∀ ν ∈ classSub r, μ ≠ ν →
        3 * (slowGrowthAlpha S.card (k - 1)) ^ 2 * z_low ≤
          shiftedLogDist T m x (sub μ) (sub ν)) := by
  classical
  let A : ℝ := slowGrowthAlpha S.card (k - 1)
  have h2A : 2 ≤ A := two_le_slowGrowthAlpha S.card (k - 1)
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hε : 0 < ε := by
    have : 0 < Real.log 2 / Real.log T := div_pos (Real.log_pos one_lt_two) hlogT; linarith
  let p : Fin k → Fin k → ℝ := fun μ ν ↦ shiftedLogDist T m x (sub μ) (sub ν)
  obtain ⟨z_low, z_high, hz_ge, hz_eq, hgap, ⟨μ₀, ν₀, hμν₀, hlow₀⟩, ⟨μ₁, ν₁, hμν₁, hhigh₁⟩⟩ :=
    exists_empty_log_bucket hk (half_pos hε) (by linarith)
      (fun μ ν ↦ shiftedLogDist_comm T m x _ _) hdist_ge hi₁ hi₂ hratio
  have hz_pos : 0 < z_low := by linarith
  have hκ_s := (cast_lt_slowGrowthKappa S.card).trans_le hκ
  let rRel : Fin k → Fin k → Prop := fun μ ν ↦ μ = ν ∨ z_high ≤ p μ ν
  have hequiv : Equivalence rRel :=
    { refl := fun μ ↦ Or.inl rfl
      symm := fun {_ _} h ↦ h.elim (fun heq ↦ Or.inl heq.symm)
        (fun hle ↦ Or.inr (by rwa [show p _ _ = p _ _ from shiftedLogDist_comm T m x _ _]))
      trans := fun {a b c} hab hbc ↦ by
        by_cases hab_eq : a = b; · subst hab_eq; exact hbc
        by_cases hbc_eq : b = c; · subst hbc_eq; exact hab
        by_cases hac : a = c; · exact Or.inl hac
        right
        have hd_ab := clusterDist_le_rpow_of_le_shiftedLogDist hT
          (clusterDist_pos_of_scaleSeparated hκ_s hm hpart hsep hab_eq).2
          (hab.resolve_left hab_eq)
        have hd_bc := clusterDist_le_rpow_of_le_shiftedLogDist hT
          (clusterDist_pos_of_scaleSeparated hκ_s hm hpart hsep hbc_eq).2
          (hbc.resolve_left hbc_eq)
        have htri :=
          (clusterDist_triangle m x (sub a) (sub b) (sub c)).trans (add_le_add hd_ab hd_bc)
        have hdiff_ge : ε / 4 < z_high - z_low := by
          have : 4 ≤ A ^ 2 := by nlinarith
          rw [hz_eq]; nlinarith
        have hT_pos : 0 < T := zero_lt_one.trans hT
        have h2_lt : (2 : ℝ) < T ^ (z_high - z_low) := by
          have h1 : Real.log 2 ≤ (ε / 32) * Real.log T := (div_le_iff₀ hlogT).mp hlog2
          have hexp :=
            Real.exp_lt_exp.mpr (by nlinarith : Real.log 2 < (z_high - z_low) * Real.log T)
          rwa [Real.exp_log zero_lt_two, mul_comm (z_high - z_low) (Real.log T),
            ← Real.rpow_def_of_pos hT_pos] at hexp
        have hrpow_lt : 2 * T ^ (1 / 2 - z_high) < T ^ (1 / 2 - z_low) := by
          have hsplit : T ^ (1 / 2 - z_low) = T ^ (z_high - z_low) * T ^ (1 / 2 - z_high) := by
            rw [← Real.rpow_add hT_pos]; congr 1; ring
          rw [hsplit]; exact mul_lt_mul_of_pos_right h2_lt (Real.rpow_pos_of_pos hT_pos _)
        have hd_ac_lt : clusterDist m x (sub a) (sub c) < T ^ (1 / 2 - z_low) :=
          (htri.trans_eq (two_mul _).symm).trans_lt hrpow_lt
        exact (hgap a c hac).resolve_left (not_le_of_gt
          (lt_shiftedLogDist_of_clusterDist_lt_rpow hT
            (clusterDist_pos_of_scaleSeparated hκ_s hm hpart hsep hac).2 hd_ac_lt)) }
  obtain ⟨ℓ, classSub, hclass_ne, hclass_disj, hclass_univ, hrel_iff⟩ :=
    equiv_class_partition rRel hequiv
  let U : Fin ℓ → Finset (Fin n) := fun r ↦ (classSub r).biUnion sub
  have hmem : ∀ μ : Fin k, ∃ r : Fin ℓ, μ ∈ classSub r := fun μ ↦ by
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp (hclass_univ.symm ▸ Finset.mem_univ μ)
    exact ⟨r, hr⟩
  have hpartU : IsSubclusterPartition S U := isSubclusterPartition_iff.mpr
    ⟨fun r ↦ let ⟨μ, hμ⟩ := hclass_ne r; let ⟨a, ha⟩ := hpart.nonempty μ
        ⟨a, Finset.mem_biUnion.mpr ⟨μ, hμ, ha⟩⟩,
      fun r r' hrr' ↦ Finset.disjoint_left.mpr fun a ha ha' ↦ by
        rcases Finset.mem_biUnion.mp ha with ⟨μ, hμ, haμ⟩
        rcases Finset.mem_biUnion.mp ha' with ⟨ν, hν, haν⟩
        have hμν : μ = ν := by
          by_contra hne; exact Finset.disjoint_left.mp (hpart.disjoint hne) haμ haν
        subst hμν; exact Finset.disjoint_left.mp (hclass_disj hrr') hμ hν,
      by rw [← hpart.biUnion_eq]; ext a
         simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, U]
         exact ⟨fun ⟨_, μ, _, ha⟩ ↦ ⟨μ, ha⟩,
           fun ⟨μ, ha⟩ ↦ let ⟨r, hr⟩ := hmem μ; ⟨r, μ, hr, ha⟩⟩⟩
  have hℓ_ge2 : 2 ≤ ℓ := by
    obtain ⟨r₀, hr₀⟩ := hmem μ₀; obtain ⟨r₀', hr₀'⟩ := hmem ν₀
    have hrr' : r₀ ≠ r₀' := fun heq ↦ by
      rcases (hrel_iff r₀ r₀' μ₀ hr₀ ν₀ hr₀').mp heq with rfl | hge
      · exact hμν₀ rfl
      · have : 4 ≤ A ^ 2 := by nlinarith
        rw [hz_eq] at hge; nlinarith
    by_contra hlt; exact hrr' (Fin.ext (by omega))
  have hℓ_lt : ℓ < k := by
    obtain ⟨r₁, hr₁⟩ := hmem μ₁; obtain ⟨r₁', hr₁'⟩ := hmem ν₁
    have hrr' : r₁ = r₁' := (hrel_iff r₁ r₁' μ₁ hr₁ ν₁ hr₁').mpr (Or.inr hhigh₁)
    have hr₁_ge2 : 2 ≤ (classSub r₁).card :=
      Finset.one_lt_card.mpr ⟨μ₁, hr₁, ν₁, hrr' ▸ hr₁', hμν₁⟩
    have hsum_eq : ∑ r : Fin ℓ, (classSub r).card = k := by
      rw [← Finset.card_biUnion fun r _ r' _ h ↦ hclass_disj h, hclass_univ, Finset.card_fin]
    have hrest : ℓ - 1 ≤ ∑ r ∈ Finset.univ.erase r₁, (classSub r).card :=
      (by simp [Finset.card_erase_of_mem (Finset.mem_univ r₁)] :
        ℓ - 1 = ∑ _r ∈ Finset.univ.erase r₁, 1).trans_le
        (Finset.sum_le_sum fun r _ ↦ Finset.one_le_card.mpr (hclass_ne r))
    rw [← Finset.add_sum_erase Finset.univ (fun r ↦ (classSub r).card) (Finset.mem_univ r₁)]
      at hsum_eq
    omega
  have hclass_lt : ∀ r : Fin ℓ, (classSub r).card < k := fun r ↦ by
    obtain ⟨r', hrr'⟩ : ∃ r' : Fin ℓ, r' ≠ r :=
      if h : r = ⟨0, by omega⟩ then ⟨⟨1, by omega⟩, fun e ↦ by simp [Fin.ext_iff, h] at e⟩
      else ⟨⟨0, by omega⟩, Ne.symm h⟩
    obtain ⟨ν, hν⟩ := hclass_ne r'
    simpa [Finset.card_fin] using Finset.card_lt_card ((Finset.ssubset_iff_of_subset
      (Finset.subset_univ _)).mpr ⟨ν, Finset.mem_univ _, fun h ↦
      Finset.disjoint_left.mp (hclass_disj hrr') hν h⟩)
  refine ⟨ℓ, z_low, U, classSub, hℓ_ge2, hℓ_lt, hz_ge, hpartU, hclass_ne, hclass_disj,
    hclass_univ, fun _ ↦ rfl, hclass_lt, ?_, ?_⟩
  · intro r r' hrr' μ hμ ν hν
    exact (hgap μ ν fun h ↦ Finset.disjoint_left.mp (hclass_disj hrr') hμ (h ▸ hν)).resolve_right
      fun hge ↦ hrr' ((hrel_iff r r' μ hμ ν hν).mpr (Or.inr hge))
  · intro r μ hμ ν hν hμν
    exact ((hrel_iff r r μ hμ ν hν).mp rfl).elim (fun h ↦ False.elim (hμν h))
      fun hge ↦ hz_eq ▸ hge

end GapClustering

/-! ### Composite Cluster Bounds and Bootstrap Scale-Separation Preservation -/

section BootstrapPreservation

private lemma isSubclusterPartition_classSub {n k : ℕ} {S U : Finset (Fin n)}
    {sub : Fin k → Finset (Fin n)} (hpart : IsSubclusterPartition S sub)
    {C : Finset (Fin k)} (hU : U = C.biUnion sub) :
    let k_r := C.card; let e_r := C.equivFin.symm
    IsSubclusterPartition U (fun i : Fin k_r ↦ sub (e_r i).1) := by
  refine isSubclusterPartition_iff.mpr
    ⟨fun i ↦ hpart.nonempty _, fun i j hij ↦ hpart.disjoint fun heq ↦
      hij (C.equivFin.symm.injective (Subtype.ext heq)), ?_⟩
  rw [hU]; ext a
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, ha⟩ ↦ ⟨(C.equivFin.symm i).1, (C.equivFin.symm i).2, ha⟩,
    fun ⟨ν₀, hν₀, ha⟩ ↦ ⟨C.equivFin ⟨ν₀, hν₀⟩, by simpa using ha⟩⟩

private lemma isClusterAt_U_of_composite {n k : ℕ} {κ T f K : ℝ} {m : Fin n → ℝ}
    {y : Fin n → ℂ} {S : Finset (Fin n)} {sub : Fin k → Finset (Fin n)} {b : Fin k → ℝ}
    (hT : 1 < T) (hκ : slowGrowthKappa S.card ≤ κ) (hm : SubsetOrderMassCondition κ m S)
    (hpart : IsSubclusterPartition S sub)
    (hsep : IsScaleSeparatedAt m T (clusterScaleConst m) y S sub b f)
    {C : Finset (Fin k)} (hC_card : 2 ≤ C.card)
    (hK : ∀ μ ∈ C, ∀ ν ∈ C, μ ≠ ν → K ≤ shiftedLogDist T m y (sub μ) (sub ν)) :
    IsClusterAt y (C.biUnion sub) (2 * T ^ (1 / 2 - K)) := by
  have hκ_s := (cast_lt_slowGrowthKappa S.card).trans_le hκ
  have hU_ne : (C.biUnion sub).Nonempty := by
    obtain ⟨μ, hμ⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    obtain ⟨a, ha⟩ := hpart.nonempty μ; exact ⟨a, Finset.mem_biUnion.mpr ⟨μ, hμ, ha⟩⟩
  refine isClusterAt_iff.mpr ⟨hU_ne, fun a₁ ha₁ a₂ ha₂ ↦ ?_⟩
  rcases Finset.mem_biUnion.mp ha₁ with ⟨μ₁, hμ₁, ha₁μ⟩
  rcases Finset.mem_biUnion.mp ha₂ with ⟨μ₂, hμ₂, ha₂μ⟩
  have hb_bound : ∀ μ ∈ C, b μ ≤ 2 * T ^ (1 / 2 - K) := fun μ hμ ↦ by
    obtain ⟨ν, hν⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hμ]; omega :
      0 < (C.erase μ).card)
    have hμν : ν ≠ μ := (Finset.mem_erase.mp hν).1
    have hcs := clusterDist_pos_of_scaleSeparated hκ_s hm hpart hsep hμν.symm
    have hd_le := clusterDist_le_rpow_of_le_shiftedLogDist hT hcs.2
      (hK μ hμ ν (Finset.mem_of_mem_erase hν) hμν.symm)
    have hle_max : b μ ≤ max (b μ) (b ν) := le_max_left _ _; linarith [hcs.1]
  have hC0 : 4 ≤ clusterScaleConst m := four_le_clusterScaleConst m
  by_cases hμ₁₂ : μ₁ = μ₂
  · subst hμ₁₂; obtain ⟨_, hsep₁, hiso₁⟩ := (isScaleSeparatedAt_iff.mp hsep).1 μ₁
    have h1 := mul_le_mul_of_nonneg_right hC0 (by positivity : 0 ≤ b μ₁ ^ 2 / Real.sqrt T)
    exact (hiso₁.norm_sub_le ha₁μ ha₂μ).trans (by linarith [hb_bound μ₁ hμ₁])
  · obtain ⟨_, hsep₁, hiso₁⟩ := (isScaleSeparatedAt_iff.mp hsep).1 μ₁
    obtain ⟨_, hsep₂, hiso₂⟩ := (isScaleSeparatedAt_iff.mp hsep).1 μ₂
    have h1 := norm_sub_clusterCenter_le_quarter hiso₁
      (hm.subsetMass_ne_zero hκ_s (hpart.subset μ₁) (hpart.nonempty μ₁)) hsep₁ ha₁μ
    have h2 := norm_sub_clusterCenter_le_quarter hiso₂
      (hm.subsetMass_ne_zero hκ_s (hpart.subset μ₂) (hpart.nonempty μ₂)) hsep₂ ha₂μ
    have hcs := clusterDist_pos_of_scaleSeparated hκ_s hm hpart hsep hμ₁₂
    have hd_le := clusterDist_le_rpow_of_le_shiftedLogDist hT hcs.2 (hK μ₁ hμ₁ μ₂ hμ₂ hμ₁₂)
    have htri : ‖y a₁ - y a₂‖ ≤ ‖y a₁ - clusterCenter m y (sub μ₁)‖ +
        clusterDist m y (sub μ₁) (sub μ₂) + ‖y a₂ - clusterCenter m y (sub μ₂)‖ := by
      rw [clusterDist_apply]
      simpa only [norm_sub_rev (clusterCenter m y (sub μ₂)) (y a₂)] using
        norm_sub_le_three (y a₁) (clusterCenter m y (sub μ₁)) (clusterCenter m y (sub μ₂)) (y a₂)
    linarith [hb_bound μ₁ hμ₁, hb_bound μ₂ hμ₂]

private lemma norm_clusterCenter_U_sub_le {n k : ℕ} {κ T f K : ℝ} {m : Fin n → ℝ}
    {y : Fin n → ℂ} {S : Finset (Fin n)} {sub : Fin k → Finset (Fin n)} {b : Fin k → ℝ}
    (hT : 1 < T) (hκ : slowGrowthKappa S.card ≤ κ) (hm : SubsetOrderMassCondition κ m S)
    (hpart : IsSubclusterPartition S sub)
    (hsep : IsScaleSeparatedAt m T (clusterScaleConst m) y S sub b f)
    {C : Finset (Fin k)} {μ : Fin k} (hμ : μ ∈ C)
    (hK : ∀ μ₁ ∈ C, ∀ μ₂ ∈ C, μ₁ ≠ μ₂ → K ≤ shiftedLogDist T m y (sub μ₁) (sub μ₂)) :
    ‖clusterCenter m y (C.biUnion sub) - clusterCenter m y (sub μ)‖ ≤
      clusterScaleConst m * T ^ (1 / 2 - K) := by
  have hC0 : 4 ≤ clusterScaleConst m := four_le_clusterScaleConst m
  have hrpow_nn : 0 ≤ T ^ (1 / 2 - K) := (Real.rpow_pos_of_pos (zero_lt_one.trans hT) _).le
  rcases Nat.lt_or_ge C.card 2 with hcard1 | hcard2
  · obtain ⟨μ₀, hC_eq⟩ := Finset.card_eq_one.mp
      (by have := Finset.one_le_card.mpr ⟨μ, hμ⟩; omega : C.card = 1)
    rw [hC_eq, Finset.mem_singleton] at hμ; subst hμ
    rw [hC_eq, Finset.singleton_biUnion, sub_self, norm_zero]; positivity
  · have hκ_s := (cast_lt_slowGrowthKappa S.card).trans_le hκ
    have hmU : subsetMass m (C.biUnion sub) ≠ 0 := by
      obtain ⟨a, ha⟩ := hpart.nonempty μ
      exact hm.subsetMass_ne_zero hκ_s (Finset.biUnion_subset.mpr fun ν _ ↦ hpart.subset ν)
        ⟨a, Finset.mem_biUnion.mpr ⟨μ, hμ, ha⟩⟩
    have hmμ := hm.subsetMass_ne_zero hκ_s (hpart.subset μ) (hpart.nonempty μ)
    have hclust := isClusterAt_U_of_composite hT hκ hm hpart hsep hcard2 hK
    obtain ⟨ν, hν⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hμ]; omega :
      0 < (C.erase μ).card)
    have hμν : ν ≠ μ := (Finset.mem_erase.mp hν).1
    have hcs := clusterDist_pos_of_scaleSeparated hκ_s hm hpart hsep hμν.symm
    have hd_le := clusterDist_le_rpow_of_le_shiftedLogDist hT hcs.2
      (hK μ hμ ν (Finset.mem_of_mem_erase hν) hμν.symm)
    have hbμ : b μ ≤ 2 * T ^ (1 / 2 - K) := by linarith [hcs.1, le_max_left (b μ) (b ν)]
    obtain ⟨a, ha⟩ := hpart.nonempty μ
    obtain ⟨_, hsepμ, hisoμ⟩ := (isScaleSeparatedAt_iff.mp hsep).1 μ
    have h1 := norm_sub_clusterCenter_le_quarter hisoμ hmμ hsepμ ha
    have h2 := norm_sub_clusterCenter_le hclust hmU (Finset.mem_biUnion.mpr ⟨μ, hμ, ha⟩)
    have hratio : (∑ j ∈ C.biUnion sub, |m j|) / |subsetMass m (C.biUnion sub)| ≤
        clusterScaleConst m / 4 := by linarith [four_mul_massRatio_le_clusterScaleConst m hmU]
    have h2' : ‖y a - clusterCenter m y (C.biUnion sub)‖ ≤
        (clusterScaleConst m / 2) * T ^ (1 / 2 - K) := by
      have h3 := h2.trans (mul_le_mul_of_nonneg_right hratio (by positivity)); linarith
    have htri : ‖clusterCenter m y (C.biUnion sub) - clusterCenter m y (sub μ)‖ ≤
        ‖y a - clusterCenter m y (C.biUnion sub)‖ + ‖y a - clusterCenter m y (sub μ)‖ := by
      rw [norm_sub_rev (y a) (clusterCenter m y (C.biUnion sub))]
      simpa only [sub_add_sub_cancel] using
        norm_add_le (clusterCenter m y (C.biUnion sub) - y a) (y a - clusterCenter m y (sub μ))
    nlinarith

private lemma shiftedLogDist_U_sub_abs_le {n k ℓ : ℕ} {κ T f ε K L_lo : ℝ} {m : Fin n → ℝ}
    {y : Fin n → ℂ} {S : Finset (Fin n)} {sub : Fin k → Finset (Fin n)} {b : Fin k → ℝ}
    {U : Fin ℓ → Finset (Fin n)} {classSub : Fin ℓ → Finset (Fin k)}
    (hT : 1 < T) (h4C0 : 4 * clusterScaleConst m ≤ T ^ (ε / 4))
    (hκ : slowGrowthKappa S.card ≤ κ) (hm : SubsetOrderMassCondition κ m S)
    (hpart : IsSubclusterPartition S sub)
    (hsep : IsScaleSeparatedAt m T (clusterScaleConst m) y S sub b f)
    (hU_eq : ∀ r : Fin ℓ, U r = (classSub r).biUnion sub)
    {r₁ r₂ : Fin ℓ} {μ ν : Fin k} (hμ : μ ∈ classSub r₁) (hν : ν ∈ classSub r₂)
    (hK_r : ∀ r : Fin ℓ, ∀ μ₁ ∈ classSub r, ∀ μ₂ ∈ classSub r, μ₁ ≠ μ₂ →
      K ≤ shiftedLogDist T m y (sub μ₁) (sub μ₂))
    {A₁ A₂ B₁ B₂ : Finset (Fin n)}
    (hpair_eq : (A₁ = U r₁ ∧ A₂ = U r₂ ∧ B₁ = sub μ ∧ B₂ = sub ν) ∨
      (A₁ = sub μ ∧ A₂ = sub ν ∧ B₁ = U r₁ ∧ B₂ = U r₂))
    (hdA_ge : T ^ (1 / 2 - L_lo) ≤ clusterDist m y A₁ A₂) (hgap : ε / 4 ≤ K - L_lo) :
    (1 / 2 : ℝ) * clusterDist m y A₁ A₂ ≤ clusterDist m y B₁ B₂ ∧
      clusterDist m y B₁ B₂ ≤ (3 / 2 : ℝ) * clusterDist m y A₁ A₂ ∧
      0 < clusterDist m y B₁ B₂ ∧
      |shiftedLogDist T m y B₁ B₂ - shiftedLogDist T m y A₁ A₂| ≤ Real.log 2 / Real.log T := by
  have hT_pos : 0 < T := zero_lt_one.trans hT
  have hc1 := norm_clusterCenter_U_sub_le hT hκ hm hpart hsep hμ (hK_r r₁)
  have hc2 := norm_clusterCenter_U_sub_le hT hκ hm hpart hsep hν (hK_r r₂)
  rw [← hU_eq r₁] at hc1; rw [← hU_eq r₂] at hc2
  have hexp_eq : T ^ (1 / 2 - L_lo) = T ^ (K - L_lo) * T ^ (1 / 2 - K) := by
    rw [← Real.rpow_add hT_pos]; congr 1; ring
  have h4_le := h4C0.trans (Real.rpow_le_rpow_of_exponent_le hT.le hgap)
  have hnorm : ‖clusterCenter m y A₁ - clusterCenter m y B₁‖ +
      ‖clusterCenter m y A₂ - clusterCenter m y B₂‖ ≤
        2 * clusterScaleConst m * T ^ (1 / 2 - K) := by
    rcases hpair_eq with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · linarith
    · rw [norm_sub_rev (clusterCenter m y (sub μ)), norm_sub_rev (clusterCenter m y (sub ν))]
      linarith
  have hsum_le : ‖clusterCenter m y A₁ - clusterCenter m y B₁‖ +
      ‖clusterCenter m y A₂ - clusterCenter m y B₂‖ ≤ (1 / 2 : ℝ) * clusterDist m y A₁ A₂ :=
    calc _ ≤ 2 * clusterScaleConst m * T ^ (1 / 2 - K) := hnorm
      _ = (1 / 2 : ℝ) * ((4 * clusterScaleConst m) * T ^ (1 / 2 - K)) := by ring
      _ ≤ (1 / 2 : ℝ) * (T ^ (K - L_lo) * T ^ (1 / 2 - K)) := by gcongr
      _ = (1 / 2 : ℝ) * T ^ (1 / 2 - L_lo) := by rw [← hexp_eq]
      _ ≤ (1 / 2 : ℝ) * clusterDist m y A₁ A₂ := by gcongr
  exact abs_shiftedLogDist_sub_le_of_center_close hT
    ((Real.rpow_pos_of_pos hT_pos _).trans_le hdA_ge) hsum_le

private lemma composite_isScaleSeparatedAt {n k ℓ : ℕ} {κ T f ε z_low A : ℝ}
    {m : Fin n → ℝ} {y : Fin n → ℂ} {S : Finset (Fin n)} {sub : Fin k → Finset (Fin n)}
    {b : Fin k → ℝ} {U : Fin ℓ → Finset (Fin n)} {classSub : Fin ℓ → Finset (Fin k)}
    (hT : 1 < T) (hε : 0 < ε) (hz_low : ε / 2 ≤ z_low) (hA : 2 ≤ A)
    (h2C0 : 2 * clusterScaleConst m ≤ T ^ (ε / 8))
    (hκ : slowGrowthKappa S.card ≤ κ) (hm : SubsetOrderMassCondition κ m S)
    (hpart : IsSubclusterPartition S sub) (hpartU : IsSubclusterPartition S U)
    (hclass_ne : ∀ r : Fin ℓ, (classSub r).Nonempty)
    (hU_eq : ∀ r : Fin ℓ, U r = (classSub r).biUnion sub)
    (hsep : IsScaleSeparatedAt m T (clusterScaleConst m) y S sub b f)
    (hf_bd : S = Finset.univ ∨ T ^ (1 / 2 - z_low) ≤ f)
    (hRout : ∀ r r' : Fin ℓ, r ≠ r' →
      T ^ (1 / 2 - (9 / 8) * A * z_low) ≤ clusterDist m y (U r) (U r'))
    (hRin : ∀ r : Fin ℓ, ∀ μ ∈ classSub r, ∀ ν ∈ classSub r, μ ≠ ν →
      (11 / 4 : ℝ) * A * z_low ≤ shiftedLogDist T m y (sub μ) (sub ν)) :
    let b_U : ℝ := T ^ (1 / 2 - (5 / 4) * A * z_low)
    let b_U_vec : Fin ℓ → ℝ := fun r ↦
      if h : ∃ μ : Fin k, U r = sub μ then b h.choose else b_U
    IsScaleSeparatedAt m T (clusterScaleConst m) y S U b_U_vec f ∧
      ∀ r : Fin ℓ, 2 ≤ (classSub r).card →
        let k_r := (classSub r).card; let e_r := (classSub r).equivFin.symm
        IsScaleSeparatedAt m T (clusterScaleConst m) y (U r)
          (fun i : Fin k_r ↦ sub (e_r i).1) (fun i : Fin k_r ↦ b (e_r i).1) b_U := by
  classical
  have hT_pos : 0 < T := zero_lt_one.trans hT
  have hC0 : 4 ≤ clusterScaleConst m := four_le_clusterScaleConst m
  have hκ_s := (cast_lt_slowGrowthKappa S.card).trans_le hκ
  let q : ℝ := (5 / 4 : ℝ) * A * z_low; let b_U : ℝ := T ^ (1 / 2 - q)
  have hbU_pos : 0 < b_U := Real.rpow_pos_of_pos hT_pos _
  have hsq_val : b_U ^ 2 / Real.sqrt T = T ^ (1 / 2 - 2 * q) := by
    dsimp only [b_U]; rw [Real.sqrt_eq_rpow T, ← Real.rpow_natCast (T ^ (1 / 2 - q)) 2,
      ← Real.rpow_mul hT_pos.le, ← Real.rpow_sub hT_pos]
    congr 1; push_cast; ring
  have h2_rpow : ∀ c : ℝ, ε / 8 ≤ c → (2 : ℝ) ≤ T ^ c := fun c hc ↦
    (by linarith : (2 : ℝ) ≤ 2 * clusterScaleConst m).trans
      (h2C0.trans (Real.rpow_le_rpow_of_exponent_le hT.le hc))
  have hsep_bU : clusterScaleConst m * (b_U ^ 2 / Real.sqrt T) ≤ b_U := by
    have hsq : b_U ^ 2 / Real.sqrt T = T ^ (-q) * b_U := by
      rw [hsq_val]; dsimp only [b_U]; rw [← Real.rpow_add hT_pos]; congr 1; ring
    have hmul : clusterScaleConst m * T ^ (-q) ≤ 1 := by
      rw [Real.rpow_neg hT_pos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hT_pos _)]
      exact (by linarith : clusterScaleConst m ≤ 2 * clusterScaleConst m).trans
        (h2C0.trans (Real.rpow_le_rpow_of_exponent_le hT.le (by dsimp only [q]; nlinarith)))
    rw [hsq, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right hmul hbU_pos.le).trans_eq (one_mul _)
  have hclose_comp : ∀ r' : Fin ℓ, 2 ≤ (classSub r').card → ∀ a' ∈ U r',
      ‖y a' - clusterCenter m y (U r')‖ ≤
        (clusterScaleConst m / 2) * T ^ (1 / 2 - (11 / 4) * A * z_low) := fun r' hr' a' ha' ↦ by
    have hclust' := isClusterAt_U_of_composite hT hκ hm hpart hsep hr' (hRin r')
    rw [← hU_eq r'] at hclust'
    have hmUr' := hm.subsetMass_ne_zero hκ_s (hpartU.subset r') (hpartU.nonempty r')
    have hrat' : (∑ i ∈ U r', |m i|) / |subsetMass m (U r')| ≤ clusterScaleConst m / 4 := by
      linarith [four_mul_massRatio_le_clusterScaleConst m hmUr']
    exact (norm_sub_clusterCenter_le hclust' hmUr' ha').trans
      ((mul_le_mul_of_nonneg_right hrat' (by positivity)).trans_eq (by ring))
  have hcomp_iso : ∀ r : Fin ℓ, 2 ≤ (classSub r).card →
      IsIsolatedClusterAt y (U r) (b_U ^ 2 / Real.sqrt T) b_U := fun r hr_card ↦ by
    have hclust_raw := isClusterAt_U_of_composite hT hκ hm hpart hsep hr_card (hRin r)
    rw [← hU_eq r] at hclust_raw
    have hclust_bU : IsClusterAt y (U r) (b_U ^ 2 / Real.sqrt T) := by
      refine hclust_raw.mono ?_
      have hratio : b_U ^ 2 / Real.sqrt T =
          T ^ ((1 / 4 : ℝ) * A * z_low) * T ^ (1 / 2 - (11 / 4) * A * z_low) := by
        rw [hsq_val, ← Real.rpow_add hT_pos]; congr 1; dsimp only [q]; ring
      rw [hratio]
      exact mul_le_mul_of_nonneg_right (h2_rpow _ (by nlinarith))
        (Real.rpow_pos_of_pos hT_pos _).le
    refine isIsolatedClusterAt_iff.mpr ⟨hclust_bU, fun a ha j hj ↦ ?_⟩
    by_cases hjS : j ∈ S
    · obtain ⟨r', hjr'⟩ := hpartU.exists_mem hjS
      have hrr' : r ≠ r' := by rintro rfl; exact hj hjr'
      obtain ⟨ν, hν, hjν⟩ := Finset.mem_biUnion.mp (hU_eq r' ▸ hjr')
      have hclose_r : ‖clusterCenter m y (U r) - y a‖ ≤
          (clusterScaleConst m / 2) * T ^ (1 / 2 - (11 / 4) * A * z_low) :=
        (norm_sub_rev (clusterCenter m y (U r)) (y a)).trans_le (hclose_comp r hr_card a ha)
      have hd_rr' := hRout r r' hrr'
      have hδ : (clusterScaleConst m / 2) * T ^ (1 / 2 - (11 / 4) * A * z_low) ≤
          (1 / 4 : ℝ) * clusterDist m y (U r) (U r') := by
        have hexp_eq : T ^ (1 / 2 - (9 / 8) * A * z_low) =
            T ^ ((13 / 8 : ℝ) * A * z_low) * T ^ (1 / 2 - (11 / 4) * A * z_low) := by
          rw [← Real.rpow_add hT_pos]; congr 1; ring
        have hC_le := h2C0.trans (Real.rpow_le_rpow_of_exponent_le hT.le (by nlinarith :
          ε / 8 ≤ (13 / 8 : ℝ) * A * z_low))
        calc (clusterScaleConst m / 2) * T ^ (1 / 2 - (11 / 4) * A * z_low)
            = (1 / 4 : ℝ) * ((2 * clusterScaleConst m) * T ^ (1 / 2 - (11 / 4) * A * z_low)) := by
              ring
          _ ≤ (1 / 4 : ℝ) * T ^ (1 / 2 - (9 / 8) * A * z_low) := by
              rw [hexp_eq]; gcongr
          _ ≤ (1 / 4 : ℝ) * clusterDist m y (U r) (U r') := by gcongr
      have htri_y : clusterDist m y (U r) (U r') ≤
          ‖clusterCenter m y (U r) - y a‖ + ‖y a - y j‖ + ‖y j - clusterCenter m y (U r')‖ :=
        (clusterDist_apply _ _ _ _).symm ▸ norm_sub_le_three _ _ _ _
      have hhalf_d : (1 / 2 : ℝ) * clusterDist m y (U r) (U r') ≤ ‖y a - y j‖ := by
        rcases Nat.lt_or_ge (classSub r').card 2 with hcard1' | hcard2'
        · obtain ⟨ν₀, hC_eq'⟩ := Finset.card_eq_one.mp
            (by have := Finset.one_le_card.mpr ⟨ν, hν⟩; omega : (classSub r').card = 1)
          obtain rfl : ν = ν₀ := Finset.mem_singleton.mp (hC_eq' ▸ hν)
          obtain ⟨_, hsepν, hisoν⟩ := (isScaleSeparatedAt_iff.mp hsep).1 ν
          have hUr' : U r' = sub ν := by rw [hU_eq r', hC_eq', Finset.singleton_biUnion]
          have hbν_le : b ν ≤ ‖y a - y j‖ := by
            rw [norm_sub_rev]; exact hisoν.norm_sub_ge hjν fun haν ↦
              Finset.disjoint_left.mp (hpartU.disjoint hrr') ha (hUr' ▸ haν)
          have hclose_r' : ‖y j - clusterCenter m y (U r')‖ ≤ (1 / 4 : ℝ) * ‖y a - y j‖ := by
            rw [hUr']; exact (norm_sub_clusterCenter_le_quarter hisoν
              (hm.subsetMass_ne_zero hκ_s (hpart.subset ν) (hpart.nonempty ν))
              hsepν hjν).trans (by linarith)
          linarith
        · have hclose_r' := hclose_comp r' hcard2' j hjr'; linarith
      have hbU_le : b_U ≤ (1 / 2 : ℝ) * T ^ (1 / 2 - (9 / 8) * A * z_low) := by
        have h2_le := h2_rpow ((1 / 8 : ℝ) * A * z_low) (by nlinarith)
        have hexp_eq : T ^ (1 / 2 - (9 / 8) * A * z_low) =
            T ^ ((1 / 8 : ℝ) * A * z_low) * b_U := by
          dsimp only [b_U, q]; rw [← Real.rpow_add hT_pos]; congr 1; ring
        rw [hexp_eq]; nlinarith [mul_le_mul_of_nonneg_right h2_le hbU_pos.le]
      exact hbU_le.trans ((mul_le_mul_of_nonneg_left hd_rr' (by norm_num)).trans hhalf_d)
    · rcases hf_bd with hSu | hfle
      · exact False.elim (hjS (hSu ▸ Finset.mem_univ j))
      · rcases (isScaleSeparatedAt_iff.mp hsep).2 with hSu | ⟨_, _, hisoS⟩
        · exact False.elim (hjS (hSu ▸ Finset.mem_univ j))
        · exact (Real.rpow_le_rpow_of_exponent_le hT.le (by dsimp only [q]; nlinarith)).trans
            (hfle.trans (hisoS.norm_sub_ge (hpartU.subset r ha) hjS))
  refine ⟨isScaleSeparatedAt_iff.mpr ⟨fun r ↦ ?_, (isScaleSeparatedAt_iff.mp hsep).2⟩,
    fun r hr_card ↦ isScaleSeparatedAt_iff.mpr
      ⟨fun i ↦ (isScaleSeparatedAt_iff.mp hsep).1 ((classSub r).equivFin.symm i).1,
        Or.inr ⟨hbU_pos, hsep_bU, hcomp_iso r hr_card⟩⟩⟩
  split_ifs with hsing
  · simpa only [← hsing.choose_spec] using (isScaleSeparatedAt_iff.mp hsep).1 hsing.choose
  · have hcard2 : 2 ≤ (classSub r).card := by
      by_contra hlt
      obtain ⟨μ, hC_eq⟩ := Finset.card_eq_one.mp
        (by have := Finset.one_le_card.mpr (hclass_ne r); omega : (classSub r).card = 1)
      exact hsing ⟨μ, by rw [hU_eq r, hC_eq, Finset.singleton_biUnion]⟩
    exact ⟨hbU_pos, hsep_bU, hcomp_iso r hcard2⟩

private def Lemma12Stmt (k : ℕ) : Prop :=
  2 ≤ k → ∀ {n : ℕ} {m : Fin n → ℝ} {ε : ℝ}, 0 < ε →
    ∀ {S : Finset (Fin n)} {κ : ℝ}, slowGrowthKappa S.card ≤ κ →
    SubsetOrderMassCondition κ m S → ∀ {T : ℝ}, lemma12Threshold m ε ≤ T →
    ∀ {sub : Fin k → Finset (Fin n)}, IsSubclusterPartition S sub →
    ∀ {t₁ t₂ : ℝ} {x : ℝ → Fin n → ℂ} {b : Fin k → ℝ} {f : ℝ},
    t₁ ≤ t₂ → t₂ - t₁ ≤ T → IsPointVortexSolOn m (Icc t₁ t₂) x →
    (∀ τ ∈ Icc t₁ t₂, ∀ a ∈ S, ∀ a' ∈ S, ‖x τ a - x τ a'‖ < T ^ (1 / 2 - ε)) →
    (∀ τ ∈ Icc t₁ t₂, IsScaleSeparatedAt m T (clusterScaleConst m) (x τ) S sub b f) →
    ∀ s₁ ∈ Icc t₁ t₂, ∀ s₂ ∈ Icc t₁ t₂, ∀ i j : Fin k, i ≠ j →
      shiftedLogDist T m (x s₁) (sub i) (sub j) /
        shiftedLogDist T m (x s₂) (sub i) (sub j) < slowGrowthAlpha S.card k

private lemma three_mul_alpha_pred_le_alpha {s k : ℕ} (hk : 3 ≤ k) :
    3 * slowGrowthAlpha s (k - 1) ≤ slowGrowthAlpha s k := by
  let A := slowGrowthAlpha s (k - 1); have h2A : 2 ≤ A := two_le_slowGrowthAlpha s (k - 1)
  have hs1 : (1 : ℝ) ≤ ((s : ℝ) + 1) ^ 4 :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) s])
  have hpow : 3 * A ^ 2 ≤ (3 * A ^ 2) ^ (k ^ 2) := le_self_pow₀ (by nlinarith) (by positivity)
  have hsq : 3 * A ≤ Real.sqrt (slowGrowthAlpha s k) := by
    rw [sqrt_slowGrowthAlpha_eq (s := s) hk]
    have hmul : 32 * 1 * (3 * A ^ 2) ≤ 32 * ((s : ℝ) + 1) ^ 4 * (3 * A ^ 2) ^ (k ^ 2) := by gcongr
    nlinarith
  exact hsq.trans ((le_mul_of_one_le_right (by positivity) (by linarith)).trans_eq
    (Real.mul_self_sqrt (slowGrowthAlpha_pos s k).le))

private lemma bootstrap_contradiction_aux {n k ℓ : ℕ} {κ T ε f z_low L : ℝ}
    {m' : Fin n → ℝ} {y : ℝ → Fin n → ℂ} {S : Finset (Fin n)}
    {sub : Fin k → Finset (Fin n)} {b : Fin k → ℝ} {U : Fin ℓ → Finset (Fin n)}
    {classSub : Fin ℓ → Finset (Fin k)} {i₀ j₀ : Fin k}
    (ih : ∀ k' < k, Lemma12Stmt k')
    (hk : 3 ≤ k) (hℓ2 : 2 ≤ ℓ) (hℓk : ℓ < k) (hε : 0 < ε) (hz_low : ε / 2 ≤ z_low)
    (hL : 0 < L) (hLT : L ≤ T) (hκ : slowGrowthKappa S.card ≤ κ)
    (hm' : SubsetOrderMassCondition κ m' S) (hT : lemma12Threshold m' ε ≤ T)
    (hpart : IsSubclusterPartition S sub) (hpartU : IsSubclusterPartition S U)
    (hclass_ne : ∀ r : Fin ℓ, (classSub r).Nonempty)
    (hclass_disj : Pairwise fun r r' ↦ Disjoint (classSub r) (classSub r'))
    (hclass_univ : Finset.univ.biUnion classSub = Finset.univ)
    (hU_eq : ∀ r : Fin ℓ, U r = (classSub r).biUnion sub)
    (hclass_lt : ∀ r : Fin ℓ, (classSub r).card < k)
    (hy : IsPointVortexSolOn m' (Icc 0 L) y)
    (hdist : ∀ u ∈ Icc 0 L, ∀ a ∈ S, ∀ a' ∈ S, ‖y u a - y u a'‖ < T ^ (1 / 2 - ε))
    (hsep : ∀ u ∈ Icc 0 L, IsScaleSeparatedAt m' T (clusterScaleConst m') (y u) S sub b f)
    (h0_low : ∀ r r' : Fin ℓ, r ≠ r' → ∀ μ ∈ classSub r, ∀ ν ∈ classSub r',
      shiftedLogDist T m' (y 0) (sub μ) (sub ν) ≤ z_low)
    (h0_high : ∀ r : Fin ℓ, ∀ μ ∈ classSub r, ∀ ν ∈ classSub r, μ ≠ ν →
      3 * (slowGrowthAlpha S.card (k - 1)) ^ 2 * z_low ≤
        shiftedLogDist T m' (y 0) (sub μ) (sub ν))
    (hij₀ : i₀ ≠ j₀)
    (hbad : slowGrowthAlpha S.card k ≤
        shiftedLogDist T m' (y 0) (sub i₀) (sub j₀) /
          shiftedLogDist T m' (y L) (sub i₀) (sub j₀) ∨
      slowGrowthAlpha S.card k ≤
        shiftedLogDist T m' (y L) (sub i₀) (sub j₀) /
          shiftedLogDist T m' (y 0) (sub i₀) (sub j₀)) : False := by
  classical
  have hT1 : 1 < T := (one_lt_lemma12Threshold m' ε).trans_le hT
  have hT_pos : 0 < T := zero_lt_one.trans hT1
  have hlog2 := log_two_div_log_le_of_lemma12Threshold hε hT
  have h2C0 := two_mul_clusterScaleConst_le_rpow_of_lemma12Threshold hε hT
  have h4C0 := four_mul_clusterScaleConst_le_rpow_of_lemma12Threshold hε hT
  let A : ℝ := slowGrowthAlpha S.card (k - 1)
  have h2A : 2 ≤ A := two_le_slowGrowthAlpha S.card (k - 1)
  have hA_pos : 0 < A := (by linarith : (0 : ℝ) < A); have hz_pos : 0 < z_low := by linarith
  have hκ_s := (cast_lt_slowGrowthKappa S.card).trans_le hκ
  have hC0 : 4 ≤ clusterScaleConst m' := four_le_clusterScaleConst m'
  let z_high : ℝ := 3 * A ^ 2 * z_low; let R_out : ℝ := T ^ (1 / 2 - (9 / 8) * A * z_low)
  let R_in : ℝ := T ^ (1 / 2 - (11 / 4) * A * z_low)
  have hf_bd : S = Finset.univ ∨ T ^ (1 / 2 - z_low) ≤ f := by
    rcases (isScaleSeparatedAt_iff.mp (hsep 0 ⟨le_rfl, hL.le⟩)).2 with hSu | ⟨hf, hsepf, hisoS⟩
    · exact Or.inl hSu
    · right
      have h0ne1 : (⟨0, by omega⟩ : Fin ℓ) ≠ ⟨1, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h
      obtain ⟨μ₀, hμ₀⟩ := hclass_ne ⟨0, by omega⟩; obtain ⟨ν₀, hν₀⟩ := hclass_ne ⟨1, by omega⟩
      have hμν₀ : μ₀ ≠ ν₀ := fun h ↦ Finset.disjoint_left.mp (hclass_disj h0ne1) hμ₀ (h ▸ hν₀)
      obtain ⟨a₀, ha₀⟩ := hpart.nonempty μ₀; obtain ⟨b₀, hb₀⟩ := hpart.nonempty ν₀
      have hsep0 := hsep 0 ⟨le_rfl, hL.le⟩
      have hlow_d := rpow_le_clusterDist_of_shiftedLogDist_le hT1
        (clusterDist_pos_of_scaleSeparated hκ_s hm' hpart hsep0 hμν₀).2
        (h0_low _ _ h0ne1 μ₀ hμ₀ ν₀ hν₀)
      obtain ⟨_, hsepμ₀, hisoμ₀⟩ := (isScaleSeparatedAt_iff.mp hsep0).1 μ₀
      obtain ⟨_, hsepν₀, hisoν₀⟩ := (isScaleSeparatedAt_iff.mp hsep0).1 ν₀
      have hca := norm_sub_clusterCenter_le_quarter hisoμ₀
        (hm'.subsetMass_ne_zero hκ_s (hpart.subset μ₀) (hpart.nonempty μ₀)) hsepμ₀ ha₀
      have hcb := norm_sub_clusterCenter_le_quarter hisoν₀
        (hm'.subsetMass_ne_zero hκ_s (hpart.subset ν₀) (hpart.nonempty ν₀)) hsepν₀ hb₀
      have hba := hisoμ₀.norm_sub_ge ha₀ (Finset.disjoint_left.mp (hpart.disjoint hμν₀.symm) hb₀)
      have hbb : b ν₀ ≤ ‖y 0 a₀ - y 0 b₀‖ :=
        (hisoν₀.norm_sub_ge hb₀ (Finset.disjoint_left.mp (hpart.disjoint hμν₀) ha₀)).trans_eq
          (norm_sub_rev (y 0 b₀) (y 0 a₀))
      have htri :
          clusterDist m' (y 0) (sub μ₀) (sub ν₀) ≤ b μ₀ / 4 + ‖y 0 a₀ - y 0 b₀‖ + b ν₀ / 4 := by
        rw [clusterDist_apply]
        have h3 := norm_sub_le_three (clusterCenter m' (y 0) (sub μ₀)) (y 0 a₀) (y 0 b₀)
          (clusterCenter m' (y 0) (sub ν₀))
        rw [norm_sub_rev (clusterCenter m' (y 0) (sub μ₀)) (y 0 a₀)] at h3; linarith
      have hab_f := hisoS.norm_sub_le (hpart.subset μ₀ ha₀) (hpart.subset ν₀ hb₀)
      have hf4 := mul_le_mul_of_nonneg_right hC0 (by positivity : 0 ≤ f ^ 2 / Real.sqrt T)
      linarith
  let b_U_vec : Fin ℓ → ℝ := fun r ↦
    if h : ∃ μ : Fin k, U r = sub μ then b h.choose else T ^ (1 / 2 - (5 / 4) * A * z_low)
  have mk_sep : ∀ u ∈ Icc 0 L,
      (∀ r r' : Fin ℓ, r ≠ r' → R_out ≤ clusterDist m' (y u) (U r) (U r')) →
      (∀ r : Fin ℓ, ∀ μ ∈ classSub r, ∀ ν ∈ classSub r, μ ≠ ν →
        clusterDist m' (y u) (sub μ) (sub ν) ≤ R_in) →
      IsScaleSeparatedAt m' T (clusterScaleConst m') (y u) S U b_U_vec f ∧
      ∀ r : Fin ℓ, 2 ≤ (classSub r).card →
        let k_r := (classSub r).card; let e_r := (classSub r).equivFin.symm
        IsScaleSeparatedAt m' T (clusterScaleConst m') (y u) (U r)
          (fun i : Fin k_r ↦ sub (e_r i).1) (fun i : Fin k_r ↦ b (e_r i).1)
          (T ^ (1 / 2 - (5 / 4) * A * z_low)) := fun u hu hRo hRi ↦
    composite_isScaleSeparatedAt hT1 hε hz_low h2A h2C0 hκ hm' hpart hpartU
      hclass_ne hU_eq (hsep u hu) hf_bd hRo fun r μ hμ ν hν hμν ↦
        le_shiftedLogDist_of_clusterDist_le_rpow hT1
          (clusterDist_pos_of_scaleSeparated hκ_s hm' hpart (hsep u hu) hμν).2
          (hRi r μ hμ ν hν hμν)
  have h0_U_le : ∀ r r' : Fin ℓ, r ≠ r' →
      shiftedLogDist T m' (y 0) (U r) (U r') ≤ (17 / 16 : ℝ) * z_low ∧
        0 < clusterDist m' (y 0) (U r) (U r') := fun r r' hrr' ↦ by
    obtain ⟨μ, hμ⟩ := hclass_ne r; obtain ⟨ν, hν⟩ := hclass_ne r'
    have hμν : μ ≠ ν := fun h ↦ Finset.disjoint_left.mp (hclass_disj hrr') hμ (h ▸ hν)
    have hsep0 := hsep 0 ⟨le_rfl, hL.le⟩
    have hsub_ge := rpow_le_clusterDist_of_shiftedLogDist_le hT1
      (clusterDist_pos_of_scaleSeparated hκ_s hm' hpart hsep0 hμν).2 (h0_low r r' hrr' μ hμ ν hν)
    have h11 : 11 * z_low ≤ z_high - z_low := by
      have : 4 ≤ A ^ 2 := by nlinarith
      dsimp only [z_high]; nlinarith
    obtain ⟨_, _, hdU_pos, hdiff⟩ := shiftedLogDist_U_sub_abs_le hT1 h4C0 hκ hm' hpart hsep0
      hU_eq hμ hν h0_high (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hsub_ge (by linarith)
    exact ⟨by linarith [(abs_sub_le_iff.mp hdiff).1, h0_low r r' hrr' μ hμ ν hν], hdU_pos⟩
  have hboot : ∀ u ∈ Icc 0 L,
      (∀ r r' : Fin ℓ, r ≠ r' → R_out < clusterDist m' (y u) (U r) (U r')) ∧
      (∀ r : Fin ℓ, ∀ μ ∈ classSub r, ∀ ν ∈ classSub r, μ ≠ ν →
        clusterDist m' (y u) (sub μ) (sub ν) < R_in) := by
    by_contra hno
    let Bad (u : ℝ) : Prop :=
      (∃ r r' : Fin ℓ, r ≠ r' ∧ clusterDist m' (y u) (U r) (U r') ≤ R_out) ∨
      (∃ r : Fin ℓ, ∃ μ ∈ classSub r, ∃ ν ∈ classSub r, μ ≠ ν ∧
        R_in ≤ clusterDist m' (y u) (sub μ) (sub ν))
    obtain ⟨u₀, hu₀, hfail⟩ : ∃ u₀ ∈ Icc 0 L, Bad u₀ := by
      push Not at hno; rcases hno with ⟨u₀, hu₀, h⟩
      by_cases h1 : ∀ r r' : Fin ℓ, r ≠ r' → R_out < clusterDist m' (y u₀) (U r) (U r')
      · exact ⟨u₀, hu₀, Or.inr (h h1)⟩
      · push Not at h1; exact ⟨u₀, hu₀, Or.inl h1⟩
    let F : Set ℝ := {u ∈ Icc 0 u₀ | Bad u}
    have hIcc_sub : Icc 0 u₀ ⊆ Icc 0 L := Icc_subset_Icc_right hu₀.2
    have hcont_dist : ∀ A B : Finset (Fin n),
        ContinuousOn (fun u ↦ clusterDist m' (y u) A B) (Icc 0 u₀) := fun A B ↦ by
      have hc : ∀ C : Finset (Fin n),
          ContinuousOn (fun u ↦ clusterCenter m' (y u) C) (Icc 0 u₀) := fun C ↦ by
        simp only [clusterCenter_apply]
        exact (continuousOn_finset_sum_loc C fun i _ ↦
          ((hy.continuousOn i).mono hIcc_sub).const_smul (m' i)).const_smul (subsetMass m' C)⁻¹
      simp only [clusterDist_apply]; exact ((hc A).sub (hc B)).norm
    have hF_closed : IsClosed F := by
      have hFeq : F = (⋃ (r : Fin ℓ) (r' : Fin ℓ) (_ : r ≠ r'),
            {u ∈ Icc 0 u₀ | clusterDist m' (y u) (U r) (U r') ≤ R_out}) ∪
          (⋃ (r : Fin ℓ) (μ : Fin k) (ν : Fin k) (_ : μ ∈ classSub r ∧ ν ∈ classSub r ∧ μ ≠ ν),
            {u ∈ Icc 0 u₀ | R_in ≤ clusterDist m' (y u) (sub μ) (sub ν)}) := by
        ext u; simp only [F, Bad, mem_union, mem_sep_iff, mem_iUnion, exists_prop]
        exact ⟨fun ⟨hu, h⟩ ↦ h.elim (fun ⟨r, r', hrr', hle⟩ ↦ Or.inl ⟨r, r', hrr', hu, hle⟩)
            (fun ⟨r, μ, hμ, ν, hν, hμν, hge⟩ ↦ Or.inr ⟨r, μ, ν, ⟨hμ, hν, hμν⟩, hu, hge⟩),
          fun h ↦ h.elim (fun ⟨r, r', hrr', hu, hle⟩ ↦ ⟨hu, Or.inl ⟨r, r', hrr', hle⟩⟩)
            (fun ⟨r, μ, ν, ⟨hμ, hν, hμν⟩, hu, hge⟩ ↦ ⟨hu, Or.inr ⟨r, μ, hμ, ν, hν, hμν, hge⟩⟩)⟩
      rw [hFeq]
      exact (isClosed_iUnion_of_finite fun r ↦ isClosed_iUnion_of_finite fun r' ↦
        isClosed_iUnion_of_finite fun _ ↦
          (hcont_dist (U r) (U r')).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).union
        (isClosed_iUnion_of_finite fun r ↦ isClosed_iUnion_of_finite fun μ ↦
          isClosed_iUnion_of_finite fun ν ↦ isClosed_iUnion_of_finite fun _ ↦
            (hcont_dist (sub μ) (sub ν)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
    let u_star : ℝ := sInf F; have hF_bdd : BddBelow F := ⟨0, fun _ hu ↦ hu.1.1⟩
    have hu_mem : u_star ∈ F := hF_closed.csInf_mem ⟨u₀, ⟨hu₀.1, le_rfl⟩, hfail⟩ hF_bdd
    have hu_Icc : u_star ∈ Icc 0 u₀ := hu_mem.1
    have hu_star_pos : 0 < u_star := by
      refine lt_of_le_of_ne hu_Icc.1 fun h0 ↦ ?_
      rcases hu_mem.2 with ⟨r, r', hrr', hle⟩ | ⟨r, μ, hμ, ν, hν, hμν, hge⟩
      · obtain ⟨hp_le, hd_pos⟩ := h0_U_le r r' hrr'
        have hlt_exp := Real.rpow_lt_rpow_of_exponent_lt hT1
          (by nlinarith : 1 / 2 - (9 / 8 : ℝ) * A * z_low < 1 / 2 - (17 / 16 : ℝ) * z_low)
        rw [← h0] at hle
        exact not_le_of_gt (hlt_exp.trans_le
          (rpow_le_clusterDist_of_shiftedLogDist_le hT1 hd_pos hp_le)) hle
      · have hd_pos := (clusterDist_pos_of_scaleSeparated hκ_s hm' hpart
          (hsep 0 ⟨le_rfl, hL.le⟩) hμν).2
        have hAz : (11 / 4 : ℝ) * A < 3 * A ^ 2 := by nlinarith
        have hlt_exp := Real.rpow_lt_rpow_of_exponent_lt hT1
          (by nlinarith [mul_lt_mul_of_pos_right hAz hz_pos] :
            1 / 2 - 3 * A ^ 2 * z_low < 1 / 2 - (11 / 4 : ℝ) * A * z_low)
        rw [← h0] at hge
        exact not_le_of_gt ((clusterDist_le_rpow_of_le_shiftedLogDist hT1 hd_pos
          (h0_high r μ hμ ν hν hμν)).trans_lt hlt_exp) hge
    have hu_star_leT : u_star - 0 ≤ T := by
      simpa only [sub_zero] using (hu_Icc.2.trans hu₀.2).trans hLT
    have hIco_sub : Ico 0 u_star ⊆ Icc 0 u₀ :=
      Ico_subset_Icc_self.trans (Icc_subset_Icc_right hu_Icc.2)
    have hIcc_star_L : Icc 0 u_star ⊆ Icc 0 L := Icc_subset_Icc_right (hu_Icc.2.trans hu₀.2)
    have hne_bot : (𝓝[Ico 0 u_star] u_star).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hu_star_pos.ne]
      exact ⟨hu_star_pos.le, le_rfl⟩
    have hbefore : ∀ u ∈ Ico 0 u_star,
        (∀ r r' : Fin ℓ, r ≠ r' → R_out < clusterDist m' (y u) (U r) (U r')) ∧
        (∀ r : Fin ℓ, ∀ μ ∈ classSub r, ∀ ν ∈ classSub r, μ ≠ ν →
          clusterDist m' (y u) (sub μ) (sub ν) < R_in) := fun u hu ↦ by
      by_contra hnot
      have hu_F : u ∈ F := ⟨⟨hu.1, hu.2.le.trans hu_Icc.2⟩, by
        by_cases h1 : ∀ r r' : Fin ℓ, r ≠ r' → R_out < clusterDist m' (y u) (U r) (U r')
        · push Not at hnot; exact Or.inr (hnot h1)
        · push Not at h1; exact Or.inl h1⟩
      exact (csInf_le hF_bdd hu_F).not_gt hu.2
    have hstar_weak : ∀ u ∈ Icc 0 u_star,
        (∀ r r' : Fin ℓ, r ≠ r' → R_out ≤ clusterDist m' (y u) (U r) (U r')) ∧
        (∀ r : Fin ℓ, ∀ μ ∈ classSub r, ∀ ν ∈ classSub r, μ ≠ ν →
          clusterDist m' (y u) (sub μ) (sub ν) ≤ R_in) := fun u hu ↦ by
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · exact ⟨fun r r' hrr' ↦ ge_of_tendsto
            ((((hcont_dist (U r) (U r')).continuousWithinAt hu_Icc).mono hIco_sub).tendsto)
            (eventually_mem_nhdsWithin.mono fun w hw ↦ ((hbefore w hw).1 r r' hrr').le),
          fun r μ hμ ν hν hμν ↦ le_of_tendsto
            ((((hcont_dist (sub μ) (sub ν)).continuousWithinAt hu_Icc).mono hIco_sub).tendsto)
            (eventually_mem_nhdsWithin.mono fun w hw ↦ ((hbefore w hw).2 r μ hμ ν hν hμν).le)⟩
      · exact ⟨fun r r' hrr' ↦ ((hbefore u ⟨hu.1, hlt⟩).1 r r' hrr').le,
          fun r μ hμ ν hν hμν ↦ ((hbefore u ⟨hu.1, hlt⟩).2 r μ hμ ν hν hμν).le⟩
    have hsep_star := fun u (hu : u ∈ Icc 0 u_star) ↦
      mk_sep u (hIcc_star_L hu) (hstar_weak u hu).1 (hstar_weak u hu).2
    rcases hu_mem.2 with ⟨r, r', hrr', hle⟩ | ⟨r, μ, hμ, ν, hν, hμν, hge⟩
    · have hratio_U := ih ℓ hℓk hℓ2 hε hκ hm' hT hpartU hu_star_pos.le hu_star_leT
        (hy.mono hIcc_star_L) (fun u hu ↦ hdist u (hIcc_star_L hu))
        (fun u hu ↦ (hsep_star u hu).1) u_star ⟨hu_star_pos.le, le_rfl⟩
        0 ⟨le_rfl, hu_star_pos.le⟩ r r' hrr'
      have hp0_pos : 0 < shiftedLogDist T m' (y 0) (U r) (U r') := by
        linarith [half_eps_le_shiftedLogDist_of_dist_lt hT1 hlog2 hκ hm' hpartU
          (hsep_star 0 ⟨le_rfl, hu_star_pos.le⟩).1
          (fun a ha a' ha' ↦ hdist 0 ⟨le_rfl, hL.le⟩ a ha a' ha') hrr']
      have hα_le : slowGrowthAlpha S.card ℓ ≤ A := slowGrowthAlpha_mono S.card (by omega)
      have h1 := (div_lt_iff₀ hp0_pos).mp hratio_U
      have h2 := mul_le_mul hα_le (h0_U_le r r' hrr').1 hp0_pos.le hA_pos.le
      have hlt_log : shiftedLogDist T m' (y u_star) (U r) (U r') <
          (9 / 8 : ℝ) * A * z_low := by nlinarith
      have h_pos := (clusterDist_pos_of_scaleSeparated hκ_s hm' hpartU
        (hsep_star u_star ⟨hu_star_pos.le, le_rfl⟩).1 hrr').2
      exact not_lt_of_ge hle ((rpow_lt_rpow_of_exponent_lt hT1 (by linarith)).trans_eq
        (clusterDist_eq_rpow_shiftedLogDist hT1 h_pos).symm)
    · have hr_card : 2 ≤ (classSub r).card := Finset.one_lt_card.mpr ⟨μ, hμ, ν, hν, hμν⟩
      let k_r := (classSub r).card; let e_r := (classSub r).equivFin.symm
      let i_μ : Fin k_r := e_r.symm ⟨μ, hμ⟩; let i_ν : Fin k_r := e_r.symm ⟨ν, hν⟩
      have hij_r : i_μ ≠ i_ν := fun heq ↦ hμν (by
        have h1 := congrArg (fun x ↦ (e_r x).1) heq; simpa [i_μ, i_ν] using h1)
      have hratio_r := ih k_r (hclass_lt r) hr_card hε
        ((slowGrowthKappa_mono (Finset.card_le_card (hpartU.subset r))).trans hκ)
        (hm'.mono_subset (hpartU.subset r)) hT (isSubclusterPartition_classSub hpart (hU_eq r))
        hu_star_pos.le hu_star_leT (hy.mono hIcc_star_L)
        (fun u hu a ha a' ha' ↦ hdist u (hIcc_star_L hu) a
          (hpartU.subset r ha) a' (hpartU.subset r ha'))
        (fun u hu ↦ (hsep_star u hu).2 r hr_card)
        0 ⟨le_rfl, hu_star_pos.le⟩ u_star ⟨hu_star_pos.le, le_rfl⟩ i_μ i_ν hij_r
      rw [show sub (e_r i_μ).1 = sub μ by simp [i_μ],
        show sub (e_r i_ν).1 = sub ν by simp [i_ν]] at hratio_r
      have hp_star_pos : 0 < shiftedLogDist T m' (y u_star) (sub μ) (sub ν) := by
        linarith [half_eps_le_shiftedLogDist_of_dist_lt hT1 hlog2 hκ hm' hpart
          (hsep u_star (hIcc_star_L ⟨hu_star_pos.le, le_rfl⟩))
          (fun a ha a' ha' ↦ hdist u_star (hIcc_star_L ⟨hu_star_pos.le, le_rfl⟩) a ha a' ha') hμν]
      have hα_le : slowGrowthAlpha (U r).card k_r ≤ A :=
        (slowGrowthAlpha_mono_left (Finset.card_le_card (hpartU.subset r)) k_r).trans
          (slowGrowthAlpha_mono S.card (by have := hclass_lt r; omega))
      have h2 : 3 * A ^ 2 * z_low < A * shiftedLogDist T m' (y u_star) (sub μ) (sub ν) :=
        (h0_high r μ hμ ν hν hμν).trans_lt (((div_lt_iff₀ hp_star_pos).mp hratio_r).trans_le
          (mul_le_mul_of_nonneg_right hα_le hp_star_pos.le))
      have h3A : 3 * A * z_low < shiftedLogDist T m' (y u_star) (sub μ) (sub ν) := by
        have : A * (3 * A * z_low) = 3 * A ^ 2 * z_low := by ring
        nlinarith
      have hd_pos := (clusterDist_pos_of_scaleSeparated hκ_s hm' hpart
        (hsep u_star (hIcc_star_L ⟨hu_star_pos.le, le_rfl⟩)) hμν).2
      exact not_lt_of_ge hge (by
        rw [clusterDist_eq_rpow_shiftedLogDist hT1 hd_pos]
        exact Real.rpow_lt_rpow_of_exponent_lt hT1 (by nlinarith))
  have hsep_L := fun u (hu : u ∈ Icc 0 L) ↦ mk_sep u hu
    (fun r r' hrr' ↦ ((hboot u hu).1 r r' hrr').le)
    (fun r μ hμ ν hν hμν ↦ ((hboot u hu).2 r μ hμ ν hν hμν).le)
  have hmem_class : ∀ μ : Fin k, ∃ r : Fin ℓ, μ ∈ classSub r := fun μ ↦ by
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp (hclass_univ.symm ▸ Finset.mem_univ μ)
    exact ⟨r, hr⟩
  obtain ⟨r₁, hr₁⟩ := hmem_class i₀; obtain ⟨r₂, hr₂⟩ := hmem_class j₀
  have hL0 : L - 0 ≤ T := by simpa only [sub_zero] using hLT
  by_cases hr₁₂ : r₁ = r₂
  · subst hr₁₂
    have hr_card : 2 ≤ (classSub r₁).card := Finset.one_lt_card.mpr ⟨i₀, hr₁, j₀, hr₂, hij₀⟩
    let k_r := (classSub r₁).card; let e_r := (classSub r₁).equivFin.symm
    let a₁ : Fin k_r := e_r.symm ⟨i₀, hr₁⟩; let a₂ : Fin k_r := e_r.symm ⟨j₀, hr₂⟩
    have ha₁₂ : a₁ ≠ a₂ := fun heq ↦ hij₀ (by
      have h1 := congrArg (fun x ↦ (e_r x).1) heq; simpa [a₁, a₂] using h1)
    have hα_le : slowGrowthAlpha (U r₁).card k_r ≤ slowGrowthAlpha S.card k :=
      (slowGrowthAlpha_mono_left (Finset.card_le_card (hpartU.subset r₁)) k_r).trans
        (slowGrowthAlpha_mono S.card (hclass_lt r₁).le)
    have hpair : ∀ τ₁ ∈ Icc 0 L, ∀ τ₂ ∈ Icc 0 L,
        shiftedLogDist T m' (y τ₁) (sub i₀) (sub j₀) /
          shiftedLogDist T m' (y τ₂) (sub i₀) (sub j₀) < slowGrowthAlpha S.card k :=
      fun τ₁ hτ₁ τ₂ hτ₂ ↦ by
        have hlt := ih k_r (hclass_lt r₁) hr_card hε
          ((slowGrowthKappa_mono (Finset.card_le_card (hpartU.subset r₁))).trans hκ)
          (hm'.mono_subset (hpartU.subset r₁)) hT
          (isSubclusterPartition_classSub hpart (hU_eq r₁)) hL.le hL0 hy
          (fun u hu a ha a' ha' ↦ hdist u hu a (hpartU.subset r₁ ha) a' (hpartU.subset r₁ ha'))
          (fun u hu ↦ (hsep_L u hu).2 r₁ hr_card) τ₁ hτ₁ τ₂ hτ₂ a₁ a₂ ha₁₂
        have hlt' := hlt.trans_le hα_le
        rwa [show sub (e_r a₁).1 = sub i₀ by simp [a₁],
          show sub (e_r a₂).1 = sub j₀ by simp [a₂]] at hlt'
    exact hbad.elim (fun h1 ↦ not_lt_of_ge h1 (hpair 0 ⟨le_rfl, hL.le⟩ L ⟨hL.le, le_rfl⟩))
      fun h2 ↦ not_lt_of_ge h2 (hpair L ⟨hL.le, le_rfl⟩ 0 ⟨le_rfl, hL.le⟩)
  · have hα_U : slowGrowthAlpha S.card ℓ ≤ A := slowGrowthAlpha_mono S.card (by omega)
    have h3A_le : 3 * A ≤ slowGrowthAlpha S.card k := three_mul_alpha_pred_le_alpha hk
    have hcomp : ∀ u ∈ Icc 0 L,
        (1 / 2 : ℝ) * shiftedLogDist T m' (y u) (U r₁) (U r₂) ≤
          shiftedLogDist T m' (y u) (sub i₀) (sub j₀) ∧
        shiftedLogDist T m' (y u) (sub i₀) (sub j₀) ≤
          (3 / 2 : ℝ) * shiftedLogDist T m' (y u) (U r₁) (U r₂) ∧
        0 < shiftedLogDist T m' (y u) (U r₁) (U r₂) ∧
        0 < shiftedLogDist T m' (y u) (sub i₀) (sub j₀) := fun u hu ↦ by
      obtain ⟨_, _, _, hdiff⟩ := shiftedLogDist_U_sub_abs_le hT1 h4C0 hκ hm' hpart (hsep u hu)
        hU_eq hr₁ hr₂ (fun r μ₁ hμ₁ μ₂ hμ₂ hμν ↦ le_shiftedLogDist_of_clusterDist_le_rpow hT1
          (clusterDist_pos_of_scaleSeparated hκ_s hm' hpart (hsep u hu) hμν).2
          ((hboot u hu).2 r μ₁ hμ₁ μ₂ hμ₂ hμν).le)
        (Or.inl ⟨rfl, rfl, rfl, rfl⟩) ((hboot u hu).1 r₁ r₂ hr₁₂).le (by nlinarith)
      have hpU_gt := half_eps_le_shiftedLogDist_of_dist_lt hT1 hlog2 hκ hm' hpartU
        (hsep_L u hu).1 (fun a ha a' ha' ↦ hdist u hu a ha a' ha') hr₁₂
      have hps_gt := half_eps_le_shiftedLogDist_of_dist_lt hT1 hlog2 hκ hm' hpart
        (hsep u hu) (fun a ha a' ha' ↦ hdist u hu a ha a' ha') hij₀
      exact ⟨by linarith [(abs_sub_le_iff.mp (hdiff.trans hlog2)).2],
        by linarith [(abs_sub_le_iff.mp (hdiff.trans hlog2)).1], by linarith, by linarith⟩
    have hpair_diff : ∀ τ₁ ∈ Icc 0 L, ∀ τ₂ ∈ Icc 0 L,
        shiftedLogDist T m' (y τ₁) (sub i₀) (sub j₀) <
          slowGrowthAlpha S.card k * shiftedLogDist T m' (y τ₂) (sub i₀) (sub j₀) :=
      fun τ₁ hτ₁ τ₂ hτ₂ ↦ by
        have hU := ih ℓ hℓk hℓ2 hε hκ hm' hT hpartU hL.le hL0 hy hdist
          (fun u hu ↦ (hsep_L u hu).1) τ₁ hτ₁ τ₂ hτ₂ r₁ r₂ hr₁₂
        obtain ⟨_, h1_high, _, _⟩ := hcomp τ₁ hτ₁
        obtain ⟨h2_low, _, h2_U_pos, h2_ij_pos⟩ := hcomp τ₂ hτ₂
        have hU_lt := ((div_lt_iff₀ h2_U_pos).mp hU).trans_le
          (mul_le_mul_of_nonneg_right hα_U h2_U_pos.le)
        have hnum := mul_lt_mul_of_pos_left hU_lt (by norm_num : (0 : ℝ) < 3 / 2)
        have hden := mul_le_mul_of_nonneg_left h2_low (by positivity : (0 : ℝ) ≤ 3 * A)
        exact (by linarith : shiftedLogDist T m' (y τ₁) (sub i₀) (sub j₀) <
          3 * A * shiftedLogDist T m' (y τ₂) (sub i₀) (sub j₀)).trans_le
          (mul_le_mul_of_nonneg_right h3A_le h2_ij_pos.le)
    exact hbad.elim (fun h1 ↦ not_lt_of_ge ((le_div_iff₀ (hcomp L ⟨hL.le, le_rfl⟩).2.2.2).mp h1)
        (hpair_diff 0 ⟨le_rfl, hL.le⟩ L ⟨hL.le, le_rfl⟩))
      fun h2 ↦ not_lt_of_ge ((le_div_iff₀ (hcomp 0 ⟨le_rfl, hL.le⟩).2.2.2).mp h2)
        (hpair_diff L ⟨hL.le, le_rfl⟩ 0 ⟨le_rfl, hL.le⟩)

end BootstrapPreservation

/-! ### Strong Induction and Main Lemma 12 Theorems -/

section MainTheorems

private lemma lemma12_base_two : Lemma12Stmt 2 := by
  intro _ n m ε hε S κ hκ hm T hT sub hpart t₁ t₂ x b f _ht₁₂ hlen hx hdist hsep
    s₁ hs₁ s₂ hs₂ i j hij
  have hT1 : 1 < T := (one_lt_lemma12Threshold m ε).trans_le hT
  have hlog2 := log_two_div_log_le_of_lemma12Threshold hε hT
  have hκ_s := (cast_lt_slowGrowthKappa S.card).trans_le hκ
  obtain ⟨hD_min, hD_ne⟩ := minSubclusterWeightBound_le_abs_weightSum hκ hm (by omega) hpart
  have hD_fin2 : subclusterMassWeightSum m sub = subsetMass m (sub 0) * subsetMass m (sub 1) := by
    simp [subclusterMassWeightSum_apply, Fin.sum_univ_two]
  have hW_fin2 : ∀ τ : ℝ, (∑ μ : Fin 2, ∑ ν : Fin 2, if μ < ν then
        subsetMass m (sub μ) * subsetMass m (sub ν) * shiftedLogDist T m (x τ) (sub μ) (sub ν)
      else 0) / subclusterMassWeightSum m sub = shiftedLogDist T m (x τ) (sub 0) (sub 1) :=
    fun τ ↦ by
      rw [hD_fin2] at hD_ne ⊢
      simp only [Fin.sum_univ_two, Fin.isValue, show ¬ ((0 : Fin 2) < 0) from lt_irrefl _,
        show (0 : Fin 2) < 1 by decide, show ¬ ((1 : Fin 2) < 0) by decide,
        show ¬ ((1 : Fin 2) < 1) from lt_irrefl _, ↓reduceIte, add_zero, zero_add]
      exact mul_div_cancel_left₀ _ hD_ne
  have ha₁ := (hW_fin2 s₁) ▸ avgLogDist_approx hT1 hκ_s hm hpart (hsep s₁ hs₁) hD_ne
  have ha₂ := (hW_fin2 s₂) ▸ avgLogDist_approx hT1 hκ_s hm hpart (hsep s₂ hs₂) hD_ne
  have hchg := avgLogDist_sub_abs_le_on_Icc hT1 hκ_s hm hpart hx hlen hsep hs₁ hs₂
  have hlogT : 0 < Real.log T := Real.log_pos hT1
  have herr_le : (2 * subclusterEnergyApproxConst m + subclusterDerivConst m) /
      (|subclusterMassWeightSum m sub| * Real.log T) ≤ ε / 4 :=
    (div_le_div_of_nonneg_left (add_nonneg (mul_nonneg zero_le_two
        (subclusterEnergyApproxConst_pos m).le) (subclusterDerivConst_pos m).le)
      (mul_pos (minSubclusterWeightBound_pos m S) hlogT)
      (mul_le_mul_of_nonneg_right hD_min hlogT.le)).trans
      (deriv_approx_err_le_of_lemma12Threshold hε hT S)
  have hdiff01 : |shiftedLogDist T m (x s₁) (sub 0) (sub 1) -
      shiftedLogDist T m (x s₂) (sub 0) (sub 1)| ≤ ε / 4 := by
    let a1 := avgLogDist T m (x s₁) S sub; let a2 := avgLogDist T m (x s₂) S sub
    let p1 := shiftedLogDist T m (x s₁) (sub 0) (sub 1)
    let p2 := shiftedLogDist T m (x s₂) (sub 0) (sub 1)
    let d := |subclusterMassWeightSum m sub| * Real.log T
    have htri : |p1 - p2| ≤ |a1 - p1| + |a1 - a2| + |a2 - p2| := by
      simpa only [Real.norm_eq_abs, norm_sub_rev p1 a1] using norm_sub_le_three p1 a1 a2 p2
    have hsum_eq : subclusterEnergyApproxConst m / d + subclusterDerivConst m / d +
        subclusterEnergyApproxConst m / d =
        (2 * subclusterEnergyApproxConst m + subclusterDerivConst m) / d := by ring
    linarith
  have hp_eq : ∀ τ : ℝ, shiftedLogDist T m (x τ) (sub i) (sub j) =
      shiftedLogDist T m (x τ) (sub 0) (sub 1) := fun τ ↦ by
    fin_cases i <;> fin_cases j <;> first
      | exact False.elim (hij rfl) | rfl | exact shiftedLogDist_comm T m (x τ) (sub 1) (sub 0)
  rw [hp_eq s₁, hp_eq s₂]
  have hp2_gt := half_eps_le_shiftedLogDist_of_dist_lt hT1 hlog2 hκ hm hpart (hsep s₂ hs₂)
    (fun a ha a' ha' ↦ hdist s₂ hs₂ a ha a' ha') (by decide : (0 : Fin 2) ≠ 1)
  have hp2_pos : 0 < shiftedLogDist T m (x s₂) (sub 0) (sub 1) := (half_pos hε).trans hp2_gt
  rw [slowGrowthAlpha_two, div_lt_iff₀ hp2_pos]
  linarith [(abs_sub_le_iff.mp hdiff01).1]

private lemma lemma12_strong_ind : ∀ k : ℕ, Lemma12Stmt k := fun k ↦
  Nat.strong_induction_on k fun k ih ↦ by
    intro hk n m ε hε S κ hκ hm T hT sub hpart t₁ t₂ x b f ht₁₂ hlen hx hdist hsep
      s₁ hs₁ s₂ hs₂ i₀ j₀ hij₀
    rcases Nat.lt_or_ge k 3 with hk2 | hk3
    · obtain rfl : k = 2 := by omega
      exact lemma12_base_two le_rfl hε hκ hm hT hpart ht₁₂ hlen hx hdist hsep
        s₁ hs₁ s₂ hs₂ i₀ j₀ hij₀
    · by_contra hbad; push Not at hbad
      have hT1 : 1 < T := (one_lt_lemma12Threshold m ε).trans_le hT
      have hlog2 := log_two_div_log_le_of_lemma12Threshold hε hT
      have hκ_s := (cast_lt_slowGrowthKappa S.card).trans_le hκ
      have hp_ge : ∀ τ ∈ Icc t₁ t₂, ∀ μ ν : Fin k, μ ≠ ν →
          ε / 2 ≤ shiftedLogDist T m (x τ) (sub μ) (sub ν) := fun τ hτ μ ν hμν ↦
        (half_eps_le_shiftedLogDist_of_dist_lt hT1 hlog2 hκ hm hpart (hsep τ hτ)
          (fun a ha a' ha' ↦ hdist τ hτ a ha a' ha') hμν).le
      have hp2_pos : 0 < shiftedLogDist T m (x s₂) (sub i₀) (sub j₀) :=
        (half_pos hε).trans_le (hp_ge s₂ hs₂ i₀ j₀ hij₀)
      have hp1_ge_mul := (le_div_iff₀ hp2_pos).mp hbad
      have hs₁₂ : s₁ ≠ s₂ := by
        rintro rfl; rw [div_self hp2_pos.ne'] at hbad
        linarith [two_le_slowGrowthAlpha S.card k]
      have hclaim_exists : ∃ s ∈ ({s₁, s₂} : Set ℝ),
          Real.sqrt (slowGrowthAlpha S.card k) / 2 ≤
              avgLogDist T m (x s) S sub / shiftedLogDist T m (x s) (sub i₀) (sub j₀) ∨
            avgLogDist T m (x s) S sub / shiftedLogDist T m (x s) (sub i₀) (sub j₀) ≤
              2 / Real.sqrt (slowGrowthAlpha S.card k) := by
        by_contra hnone; push Not at hnone
        have hnot1 := hnone s₁ (by simp); have hnot2 := hnone s₂ (by simp)
        have hp1_pos : 0 < shiftedLogDist T m (x s₁) (sub i₀) (sub j₀) :=
          (half_pos hε).trans_le (hp_ge s₁ hs₁ i₀ j₀ hij₀)
        have hsqrt_pos := Real.sqrt_pos.mpr (slowGrowthAlpha_pos S.card k)
        have h1_gt := (lt_div_iff₀ hp1_pos).mp hnot1.2
        have h2_lt := (div_lt_iff₀ hp2_pos).mp hnot2.1
        have hmul_c : 2 * Real.sqrt (slowGrowthAlpha S.card k) ≤ (2 /
            Real.sqrt (slowGrowthAlpha S.card k)) * slowGrowthAlpha S.card k := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hsqrt_pos]
          nlinarith [Real.sq_sqrt (slowGrowthAlpha_pos S.card k).le]
        have hmul1 : 2 * Real.sqrt (slowGrowthAlpha S.card k) *
            shiftedLogDist T m (x s₂) (sub i₀) (sub j₀) ≤
            (2 / Real.sqrt (slowGrowthAlpha S.card k)) *
              shiftedLogDist T m (x s₁) (sub i₀) (sub j₀) :=
          (mul_le_mul_of_nonneg_right hmul_c hp2_pos.le).trans
            (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hp1_ge_mul (by positivity))
        have h12 : (1 : ℝ) < Real.sqrt (slowGrowthAlpha S.card k) :=
          Real.lt_sqrt_of_sq_lt (by norm_num; linarith [two_le_slowGrowthAlpha S.card k])
        have hlow : (3 / 4 : ℝ) * ε ≤ (3 / 2 : ℝ) * Real.sqrt (slowGrowthAlpha S.card k) *
            shiftedLogDist T m (x s₂) (sub i₀) (sub j₀) := by nlinarith [hp_ge s₂ hs₂ i₀ j₀ hij₀]
        obtain ⟨hD_min, _⟩ := minSubclusterWeightBound_le_abs_weightSum hκ hm (by omega) hpart
        have hchg := avgLogDist_sub_abs_le_on_Icc hT1 hκ_s hm hpart hx hlen hsep hs₁ hs₂
        have hlogT : 0 < Real.log T := Real.log_pos hT1
        have herr1 : subclusterDerivConst m / (|subclusterMassWeightSum m sub| * Real.log T) ≤
            (2 * subclusterEnergyApproxConst m + subclusterDerivConst m) /
              (minSubclusterWeightBound m S * Real.log T) :=
          div_le_div₀ (add_nonneg (mul_nonneg zero_le_two
              (subclusterEnergyApproxConst_pos m).le) (subclusterDerivConst_pos m).le)
            (by linarith [(subclusterEnergyApproxConst_pos m).le])
            (mul_pos (minSubclusterWeightBound_pos m S) hlogT)
            (mul_le_mul_of_nonneg_right hD_min hlogT.le)
        have hsub_le := (abs_sub_le_iff.mp
          (hchg.trans (herr1.trans (deriv_approx_err_le_of_lemma12Threshold hε hT S)))).1
        linarith
      obtain ⟨s, hs_mem, hclaim_s⟩ := hclaim_exists
      have hs_Icc : s ∈ Icc t₁ t₂ := by rcases hs_mem with rfl | rfl <;> assumption
      let s' : ℝ := if s = s₁ then s₂ else s₁
      have hs'_Icc : s' ∈ Icc t₁ t₂ := by dsimp only [s']; split_ifs <;> assumption
      have hss' : s ≠ s' := by
        rcases hs_mem with rfl | rfl
        · dsimp only [s']; rwa [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · dsimp only [s']; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs₁₂.symm]; exact hs₁₂.symm
      obtain ⟨i₁, j₁, i₂, j₂, hi₁, hi₂, hratio⟩ := claim13_distant_scales hk3 hκ hm hpart
        (hsep s hs_Icc) (half_pos hε) (hp_ge s hs_Icc)
        (claim13Threshold_le_of_lemma12Threshold hT S) hij₀ hclaim_s
      obtain ⟨ℓ, z_low, U, classSub, hℓ2, hℓk, hz_low, hpartU, hclass_ne, hclass_disj,
        hclass_univ, hU_eq, hclass_lt, h0_low, h0_high⟩ :=
        gapPartition_exists hk3 hT1 hlog2 hκ hm hpart (hsep s hs_Icc) (hp_ge s hs_Icc)
          hi₁ hi₂ hratio
      have hbad_ss' : slowGrowthAlpha S.card k ≤
            shiftedLogDist T m (x s) (sub i₀) (sub j₀) /
              shiftedLogDist T m (x s') (sub i₀) (sub j₀) ∨
          slowGrowthAlpha S.card k ≤
            shiftedLogDist T m (x s') (sub i₀) (sub j₀) /
              shiftedLogDist T m (x s) (sub i₀) (sub j₀) := by
        rcases hs_mem with rfl | rfl
        · left; dsimp only [s']; rwa [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · right; dsimp only [s']; rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hs₁₂.symm]
      rcases lt_or_gt_of_ne hss' with hlt | hlt
      · let L : ℝ := s' - s; have hL : 0 < L := sub_pos.mpr hlt
        have hLT : L ≤ T := by linarith [hs_Icc.1, hs'_Icc.2]
        have hmaps : Icc 0 L ⊆ (fun u ↦ u + s) ⁻¹' Icc t₁ t₂ := fun u hu ↦
          ⟨by linarith [hu.1, hs_Icc.1], by linarith [hu.2, hs'_Icc.2]⟩
        exact bootstrap_contradiction_aux ih hk3 hℓ2 hℓk hε hz_low hL hLT hκ hm hT
          hpart hpartU hclass_ne hclass_disj hclass_univ hU_eq hclass_lt ((hx.shift s).mono hmaps)
          (fun u hu ↦ hdist (u + s) (hmaps hu)) (fun u hu ↦ hsep (u + s) (hmaps hu))
          (by simpa only [zero_add] using h0_low) (by simpa only [zero_add] using h0_high)
          hij₀ (by simpa only [zero_add, show L + s = s' by dsimp only [L]; ring] using hbad_ss')
      · let L : ℝ := s - s'; have hL : 0 < L := sub_pos.mpr hlt
        have hLT : L ≤ T := by linarith [hs'_Icc.1, hs_Icc.2]
        have hmaps : Icc 0 L ⊆ (fun u ↦ s - u) ⁻¹' Icc t₁ t₂ := fun u hu ↦
          ⟨by linarith [hu.2, hs'_Icc.1], by linarith [hu.1, hs_Icc.2]⟩
        exact bootstrap_contradiction_aux ih hk3 hℓ2 hℓk hε hz_low hL hLT hκ hm.neg
          (by rwa [lemma12Threshold_neg]) hpart hpartU hclass_ne hclass_disj hclass_univ hU_eq
          hclass_lt ((hx.reverse s).mono hmaps) (fun u hu ↦ hdist (s - u) (hmaps hu))
          (fun u hu ↦ by
            simpa only [isScaleSeparatedAt_neg, clusterScaleConst_neg] using
              hsep (s - u) (hmaps hu))
          (fun r r' hrr' μ hμ ν hν ↦ by
            simpa only [shiftedLogDist_neg, sub_zero] using h0_low r r' hrr' μ hμ ν hν)
          (fun r μ hμ ν hν hμν ↦ by
            simpa only [shiftedLogDist_neg, sub_zero] using h0_high r μ hμ ν hν hμν)
          hij₀ (by simpa only [shiftedLogDist_neg, sub_zero,
            show s - L = s' by dsimp only [L]; ring] using hbad_ss')

/-- Explicit-threshold form of **Lemma 12** (`\label{lem:nocollisionsandslowgrowth}`,
`\eqref{lemmaconclusion}`) under `SubsetOrderMassCondition κ m S`
(`slowGrowthKappa S.card ≤ κ`). -/
theorem lemma12_subsetOrderMass_of_le {n k : ℕ} {m : Fin n → ℝ} {S : Finset (Fin n)}
    {κ ε T t₁ t₂ f : ℝ} {sub : Fin k → Finset (Fin n)} {x : ℝ → Fin n → ℂ} {b : Fin k → ℝ}
    (hκ : slowGrowthKappa S.card ≤ κ) (hm : SubsetOrderMassCondition κ m S) (hε : 0 < ε)
    (hT : lemma12Threshold m ε ≤ T) (hk : 2 ≤ k) (hpart : IsSubclusterPartition S sub)
    (ht₁₂ : t₁ ≤ t₂) (hlen : t₂ - t₁ ≤ T) (hx : IsPointVortexSolOn m (Icc t₁ t₂) x)
    (hdist : ∀ τ ∈ Icc t₁ t₂, ∀ a ∈ S, ∀ a' ∈ S, ‖x τ a - x τ a'‖ < T ^ (1 / 2 - ε))
    (hsep : ∀ τ ∈ Icc t₁ t₂, IsScaleSeparatedAt m T (clusterScaleConst m) (x τ) S sub b f)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc t₁ t₂) (hs₂ : s₂ ∈ Icc t₁ t₂) {i j : Fin k} (hij : i ≠ j) :
    shiftedLogDist T m (x s₁) (sub i) (sub j) / shiftedLogDist T m (x s₂) (sub i) (sub j) <
      slowGrowthAlpha S.card k :=
  lemma12_strong_ind k hk hε hκ hm hT hpart ht₁₂ hlen hx hdist hsep s₁ hs₁ s₂ hs₂ i j hij

/-- **Lemma 12** (`\label{lem:nocollisionsandslowgrowth}`, `\eqref{lemmaconclusion}`) under
`SubsetOrderMassCondition κ m S`: for `T` sufficiently large (depending only on `m` and `ε`),
inter-subcluster shifted logarithmic distances vary by less than `slowGrowthAlpha S.card k`. -/
theorem lemma12_subsetOrderMass {n : ℕ} {m : Fin n → ℝ} {S : Finset (Fin n)} {κ ε : ℝ}
    (hκ : slowGrowthKappa S.card ≤ κ) (hm : SubsetOrderMassCondition κ m S) (hε : 0 < ε) :
    ∃ T₀ > (1 : ℝ), ∀ {T : ℝ}, T₀ ≤ T →
      ∀ {k : ℕ} {sub : Fin k → Finset (Fin n)}, 2 ≤ k → IsSubclusterPartition S sub →
      ∀ {t₁ t₂ : ℝ} {x : ℝ → Fin n → ℂ} {b : Fin k → ℝ} {f : ℝ},
      t₁ ≤ t₂ → t₂ - t₁ ≤ T → IsPointVortexSolOn m (Icc t₁ t₂) x →
      (∀ τ ∈ Icc t₁ t₂, ∀ a ∈ S, ∀ a' ∈ S, ‖x τ a - x τ a'‖ < T ^ (1 / 2 - ε)) →
      (∀ τ ∈ Icc t₁ t₂, IsScaleSeparatedAt m T (clusterScaleConst m) (x τ) S sub b f) →
      ∀ s₁ ∈ Icc t₁ t₂, ∀ s₂ ∈ Icc t₁ t₂, ∀ i j : Fin k, i ≠ j →
        shiftedLogDist T m (x s₁) (sub i) (sub j) / shiftedLogDist T m (x s₂) (sub i) (sub j) <
          slowGrowthAlpha S.card k :=
  ⟨lemma12Threshold m ε, one_lt_lemma12Threshold m ε,
    fun hT _ _ hk hpart _ _ _ _ _ ht₁₂ hlen hx hdist hsep _ hs₁ _ hs₂ _ _ hij ↦
      lemma12_subsetOrderMass_of_le hκ hm hε hT hk hpart ht₁₂ hlen hx hdist hsep hs₁ hs₂ hij⟩

/-- Power-form statement of **Lemma 12** matching `\eqref{lemmaconclusion}` (`p₁ / p₂ < α(k)` when
`d(S_i, S_j) = T^(1/2 - p₁)` at `s₁` and `T^(1/2 - p₂)` at `s₂`) under
`SubsetOrderMassCondition`. -/
theorem lemma12_subsetOrderMass_rpow {n k : ℕ} {m : Fin n → ℝ} {S : Finset (Fin n)}
    {κ ε T t₁ t₂ f p₁ p₂ : ℝ} {sub : Fin k → Finset (Fin n)} {x : ℝ → Fin n → ℂ}
    {b : Fin k → ℝ} (hκ : slowGrowthKappa S.card ≤ κ) (hm : SubsetOrderMassCondition κ m S)
    (hε : 0 < ε) (hT : lemma12Threshold m ε ≤ T) (hk : 2 ≤ k)
    (hpart : IsSubclusterPartition S sub) (ht₁₂ : t₁ ≤ t₂) (hlen : t₂ - t₁ ≤ T)
    (hx : IsPointVortexSolOn m (Icc t₁ t₂) x)
    (hdist : ∀ τ ∈ Icc t₁ t₂, ∀ a ∈ S, ∀ a' ∈ S, ‖x τ a - x τ a'‖ < T ^ (1 / 2 - ε))
    (hsep : ∀ τ ∈ Icc t₁ t₂, IsScaleSeparatedAt m T (clusterScaleConst m) (x τ) S sub b f)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc t₁ t₂) (hs₂ : s₂ ∈ Icc t₁ t₂) {i j : Fin k} (hij : i ≠ j)
    (hp₁ : clusterDist m (x s₁) (sub i) (sub j) = T ^ (1 / 2 - p₁))
    (hp₂ : clusterDist m (x s₂) (sub i) (sub j) = T ^ (1 / 2 - p₂)) :
    p₁ / p₂ < slowGrowthAlpha S.card k := by
  have hT1 : 1 < T := (one_lt_lemma12Threshold m ε).trans_le hT
  rw [← shiftedLogDist_eq_of_clusterDist_eq_rpow hT1 hp₁,
    ← shiftedLogDist_eq_of_clusterDist_eq_rpow hT1 hp₂]
  exact lemma12_subsetOrderMass_of_le hκ hm hε hT hk hpart ht₁₂ hlen hx hdist hsep hs₁ hs₂ hij

/-- Explicit-threshold **Lemma 12** under `OrderMassCondition κ m` (`Condition 14`,
`slowGrowthKappa n ≤ κ`) with global distance bound `‖x τ a - x τ a'‖ < T ^ (1 / 2 - ε)`. -/
theorem lemma12_orderMass_of_le {n k : ℕ} {m : Fin n → ℝ} {S : Finset (Fin n)}
    {κ ε T t₁ t₂ f : ℝ} {sub : Fin k → Finset (Fin n)} {x : ℝ → Fin n → ℂ} {b : Fin k → ℝ}
    (hκ : slowGrowthKappa n ≤ κ) (hm : OrderMassCondition κ m) (hε : 0 < ε)
    (hT : lemma12Threshold m ε ≤ T) (hk : 2 ≤ k) (hpart : IsSubclusterPartition S sub)
    (ht₁₂ : t₁ ≤ t₂) (hlen : t₂ - t₁ ≤ T) (hx : IsPointVortexSolOn m (Icc t₁ t₂) x)
    (hdist : ∀ τ ∈ Icc t₁ t₂, ∀ a a' : Fin n, ‖x τ a - x τ a'‖ < T ^ (1 / 2 - ε))
    (hsep : ∀ τ ∈ Icc t₁ t₂, IsScaleSeparatedAt m T (clusterScaleConst m) (x τ) S sub b f)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc t₁ t₂) (hs₂ : s₂ ∈ Icc t₁ t₂) {i j : Fin k} (hij : i ≠ j) :
    shiftedLogDist T m (x s₁) (sub i) (sub j) / shiftedLogDist T m (x s₂) (sub i) (sub j) <
      slowGrowthAlpha n k := by
  have hS_le : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  exact (lemma12_subsetOrderMass_of_le ((slowGrowthKappa_mono hS_le).trans hκ)
    (SubsetOrderMassCondition.of_orderMassCondition hm S) hε hT hk hpart ht₁₂ hlen hx
    (fun τ hτ a _ a' _ ↦ hdist τ hτ a a') hsep hs₁ hs₂ hij).trans_le
    (slowGrowthAlpha_mono_left hS_le k)

/-- **Lemma 12** under `OrderMassCondition κ m`
(`Condition 14`, `slowGrowthKappa n ≤ κ`) and global distance bound
`‖x τ a - x τ a'‖ < T ^ (1 / 2 - ε)`. -/
theorem lemma12_orderMass {n : ℕ} {m : Fin n → ℝ} {κ ε : ℝ}
    (hκ : slowGrowthKappa n ≤ κ) (hm : OrderMassCondition κ m) (hε : 0 < ε) :
    ∃ T₀ > (1 : ℝ), ∀ {T : ℝ}, T₀ ≤ T →
      ∀ {S : Finset (Fin n)} {k : ℕ} {sub : Fin k → Finset (Fin n)},
      2 ≤ k → IsSubclusterPartition S sub →
      ∀ {t₁ t₂ : ℝ} {x : ℝ → Fin n → ℂ} {b : Fin k → ℝ} {f : ℝ},
      t₁ ≤ t₂ → t₂ - t₁ ≤ T → IsPointVortexSolOn m (Icc t₁ t₂) x →
      (∀ τ ∈ Icc t₁ t₂, ∀ a a' : Fin n, ‖x τ a - x τ a'‖ < T ^ (1 / 2 - ε)) →
      (∀ τ ∈ Icc t₁ t₂, IsScaleSeparatedAt m T (clusterScaleConst m) (x τ) S sub b f) →
      ∀ s₁ ∈ Icc t₁ t₂, ∀ s₂ ∈ Icc t₁ t₂, ∀ i j : Fin k, i ≠ j →
        shiftedLogDist T m (x s₁) (sub i) (sub j) / shiftedLogDist T m (x s₂) (sub i) (sub j) <
          slowGrowthAlpha n k :=
  ⟨lemma12Threshold m ε, one_lt_lemma12Threshold m ε,
    fun hT _ _ _ hk hpart _ _ _ _ _ ht₁₂ hlen hx hdist hsep _ hs₁ _ hs₂ _ _ hij ↦
      lemma12_orderMass_of_le hκ hm hε hT hk hpart ht₁₂ hlen hx hdist hsep hs₁ hs₂ hij⟩

/-- Explicit-threshold **Lemma 12** under `SimpleMassCondition κ h m` (`Condition 10`,
`slowGrowthKappa n ≤ κ`). -/
theorem lemma12_simpleMass_of_le {n h k : ℕ} {m : Fin n → ℝ} {S : Finset (Fin n)}
    {κ ε T t₁ t₂ f : ℝ} {sub : Fin k → Finset (Fin n)} {x : ℝ → Fin n → ℂ} {b : Fin k → ℝ}
    (hκ : slowGrowthKappa n ≤ κ) (hm : SimpleMassCondition κ h m) (hε : 0 < ε)
    (hT : lemma12Threshold m ε ≤ T) (hk : 2 ≤ k) (hpart : IsSubclusterPartition S sub)
    (ht₁₂ : t₁ ≤ t₂) (hlen : t₂ - t₁ ≤ T) (hx : IsPointVortexSolOn m (Icc t₁ t₂) x)
    (hdist : ∀ τ ∈ Icc t₁ t₂, ∀ a a' : Fin n, ‖x τ a - x τ a'‖ < T ^ (1 / 2 - ε))
    (hsep : ∀ τ ∈ Icc t₁ t₂, IsScaleSeparatedAt m T (clusterScaleConst m) (x τ) S sub b f)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc t₁ t₂) (hs₂ : s₂ ∈ Icc t₁ t₂) {i j : Fin k} (hij : i ≠ j) :
    shiftedLogDist T m (x s₁) (sub i) (sub j) / shiftedLogDist T m (x s₂) (sub i) (sub j) <
      slowGrowthAlpha n k :=
  lemma12_orderMass_of_le hκ (simpleMassCondition_to_orderMassCondition hm) hε hT hk hpart ht₁₂
    hlen hx hdist hsep hs₁ hs₂ hij

/-- **Lemma 12** (`\label{lem:nocollisionsandslowgrowth}`, `\eqref{lemmaconclusion}`) under
`SimpleMassCondition κ h m` (`Condition 10`, `slowGrowthKappa n ≤ κ`). -/
theorem lemma12_simpleMass {n h : ℕ} {m : Fin n → ℝ} {κ ε : ℝ}
    (hκ : slowGrowthKappa n ≤ κ) (hm : SimpleMassCondition κ h m) (hε : 0 < ε) :
    ∃ T₀ > (1 : ℝ), ∀ {T : ℝ}, T₀ ≤ T →
      ∀ {S : Finset (Fin n)} {k : ℕ} {sub : Fin k → Finset (Fin n)},
      2 ≤ k → IsSubclusterPartition S sub →
      ∀ {t₁ t₂ : ℝ} {x : ℝ → Fin n → ℂ} {b : Fin k → ℝ} {f : ℝ},
      t₁ ≤ t₂ → t₂ - t₁ ≤ T → IsPointVortexSolOn m (Icc t₁ t₂) x →
      (∀ τ ∈ Icc t₁ t₂, ∀ a a' : Fin n, ‖x τ a - x τ a'‖ < T ^ (1 / 2 - ε)) →
      (∀ τ ∈ Icc t₁ t₂, IsScaleSeparatedAt m T (clusterScaleConst m) (x τ) S sub b f) →
      ∀ s₁ ∈ Icc t₁ t₂, ∀ s₂ ∈ Icc t₁ t₂, ∀ i j : Fin k, i ≠ j →
        shiftedLogDist T m (x s₁) (sub i) (sub j) / shiftedLogDist T m (x s₂) (sub i) (sub j) <
          slowGrowthAlpha n k :=
  lemma12_orderMass hκ (simpleMassCondition_to_orderMassCondition hm) hε

/-- Power-form statement of **Lemma 12** under `SimpleMassCondition κ h m`, matching
`\eqref{lemmaconclusion}` (`p₁ / p₂ < α(k)` when `d(S_i, S_j) = T^(1/2 - p₁)` at `s₁` and
`T^(1/2 - p₂)` at `s₂`). -/
theorem lemma12_simpleMass_rpow {n h k : ℕ} {m : Fin n → ℝ} {S : Finset (Fin n)}
    {κ ε T t₁ t₂ f p₁ p₂ : ℝ} {sub : Fin k → Finset (Fin n)} {x : ℝ → Fin n → ℂ}
    {b : Fin k → ℝ} (hκ : slowGrowthKappa n ≤ κ) (hm : SimpleMassCondition κ h m) (hε : 0 < ε)
    (hT : lemma12Threshold m ε ≤ T) (hk : 2 ≤ k) (hpart : IsSubclusterPartition S sub)
    (ht₁₂ : t₁ ≤ t₂) (hlen : t₂ - t₁ ≤ T) (hx : IsPointVortexSolOn m (Icc t₁ t₂) x)
    (hdist : ∀ τ ∈ Icc t₁ t₂, ∀ a a' : Fin n, ‖x τ a - x τ a'‖ < T ^ (1 / 2 - ε))
    (hsep : ∀ τ ∈ Icc t₁ t₂, IsScaleSeparatedAt m T (clusterScaleConst m) (x τ) S sub b f)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc t₁ t₂) (hs₂ : s₂ ∈ Icc t₁ t₂) {i j : Fin k} (hij : i ≠ j)
    (hp₁ : clusterDist m (x s₁) (sub i) (sub j) = T ^ (1 / 2 - p₁))
    (hp₂ : clusterDist m (x s₂) (sub i) (sub j) = T ^ (1 / 2 - p₂)) :
    p₁ / p₂ < slowGrowthAlpha n k := by
  have hT1 : 1 < T := (one_lt_lemma12Threshold m ε).trans_le hT
  rw [← shiftedLogDist_eq_of_clusterDist_eq_rpow hT1 hp₁,
    ← shiftedLogDist_eq_of_clusterDist_eq_rpow hT1 hp₂]
  exact lemma12_simpleMass_of_le hκ hm hε hT hk hpart ht₁₂ hlen hx hdist hsep hs₁ hs₂ hij

end MainTheorems

end Papers.arxiv_2402_07316

end
