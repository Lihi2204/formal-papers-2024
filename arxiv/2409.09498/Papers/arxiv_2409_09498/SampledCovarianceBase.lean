module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamedou Ould-Haye, Anne Philippe,
   "Asymptotics for irregularly observed long memory processes", arXiv:2409.09498v2,
   https://arxiv.org/abs/2409.09498v1, DOI: https://doi.org/10.1016/j.spa.2025.104631. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.Autocovariance
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2409_09498.CausalLinearProcess
public import Papers.arxiv_2409_09498.RenewalQuantiles

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Base Definitions for Renewal-Sampled Covariance-Stationary Long-Memory Processes

Formalizes the unconditional discrete heavy-tail bridge and base covariance-stationarity definitions
for Section 2 of Ould-Haye and Philippe (`arXiv:2409.09498`) in Lean with standard axioms:
the discrete-lattice bridge without measurability assumptions on the tail factor, infinite mean
for `0 < α < 1`, continuous-time `L²` covariance stationarity (`IsContCovStationary`), slow-factor
decompositions (`covSlowFactor`, `discCovSlowFactor`), and renewal-sampled process and
autocovariance definitions.

## Main declarations

- `Papers.«arxiv-2409.09498».HasHeavyTail.of_discrete_Ioi_unconditional`,
  `Papers.«arxiv-2409.09498».HasHeavyTail.not_integrable_of_lt_one`.
- `Papers.«arxiv-2409.09498».IsContCovStationary`,
  `Papers.«arxiv-2409.09498».covSlowFactor`, `Papers.«arxiv-2409.09498».discCovSlowFactor`,
  `Papers.«arxiv-2409.09498».IsContCovStationary.covSlowFactor_spec`,
  `Papers.«arxiv-2409.09498».discCovSlowFactor_spec`.
- `Papers.«arxiv-2409.09498».IndepContProcessSeq`,
  `Papers.«arxiv-2409.09498».sampledContProcess`, `Papers.«arxiv-2409.09498».sampledDiscProcess`,
  `Papers.«arxiv-2409.09498».sampledContAutocov`, `Papers.«arxiv-2409.09498».sampledDiscAutocov`,
  `Papers.«arxiv-2409.09498».identDistrib_sum_Ico_renewalWalk`.

## Source correspondence

In `subsampling.tex` (Section 2, lines 88–150):
- `\label{cov_stat}`, `\label{exact1}`, `\label{sampled1}`: `IsContCovStationary`,
  `ProbabilityTheory.IsWeaklyStationary`, `ProbabilityTheory.autocovariance`, `covSlowFactor`,
  `discCovSlowFactor`, `sampledContProcess`, `sampledDiscProcess`, `sampledContAutocov`,
  `sampledDiscAutocov`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2409_09498

/-! ### 1. Unconditional Discrete-Tail Bridge and Infinite Mean for `0 < α < 1` -/

section DiscreteBridgeAndInfiniteMean

private lemma tailFactor_eq_of_one_le {μ : Measure ℝ} {α x : ℝ} (hx : 1 ≤ x) :
    tailFactor μ α x = x ^ α * μ.real (Set.Ici x) := by
  change (if 1 ≤ x then x ^ α * μ.real (Set.Ici x) else 1) = x ^ α * μ.real (Set.Ici x)
  exact ite_eq_left hx

/-- Discrete-tail bridge without measurability assumptions on `ℓ₀`: for a positive-integer-valued
random variable `Δ₀` satisfying `P.real {ω | k < Δ₀ ω} = k^{-α} ℓ₀(k)` for `k ≥ 1` with
`0 < α ≤ 1` and slowly varying `ℓ₀`, the pushforward `P.map Δ₀` satisfies
`HasHeavyTail (P.map Δ₀) α (tailFactor (P.map Δ₀) α)` and `tailFactor (P.map Δ₀) α k ~ ℓ₀ k` along
`ℕ`. -/
theorem HasHeavyTail.of_discrete_Ioi_unconditional {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Δ₀ : Ω → ℝ} (hΔ : Measurable Δ₀)
    (hint : ∀ᵐ ω ∂P, ∃ k : ℕ, 1 ≤ k ∧ Δ₀ ω = (k : ℝ)) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {ℓ₀ : ℝ → ℝ} (hℓ₀ : Asymptotics.IsSlowlyVarying ℓ₀)
    (htail : ∀ k : ℕ, 1 ≤ k → P.real {ω | (k : ℝ) < Δ₀ ω} = (k : ℝ) ^ (-α) * ℓ₀ k) :
    HasHeavyTail (P.map Δ₀) α (tailFactor (P.map Δ₀) α) ∧
      (fun k : ℕ ↦ tailFactor (P.map Δ₀) α k) ~[atTop] (fun k : ℕ ↦ ℓ₀ k) := by
  let μ : Measure ℝ := P.map Δ₀
  have hprob : IsProbabilityMeasure μ := ⟨by rw [Measure.map_apply hΔ MeasurableSet.univ]; simp⟩
  have hIic0 : μ (Set.Iic 0) = 0 := by
    rw [Measure.map_apply hΔ measurableSet_Iic, measure_eq_zero_iff_ae_notMem]
    exact hint.mono fun _ ⟨k, hk, hω⟩ ↦ by
      simp only [Set.mem_preimage, Set.mem_Iic, hω, not_le]
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  let f : ℕ → ℝ := fun n ↦ P.real {ω | (n : ℝ) < Δ₀ ω}
  have hf_anti : Antitone f := fun m n hmn ↦
    measureReal_mono fun _ (hω : (n : ℝ) < Δ₀ _) ↦ lt_of_le_of_lt (by exact_mod_cast hmn) hω
  have hℓ₀_ev_pos : ∀ᶠ x : ℝ in atTop, 0 < ℓ₀ x := (isSlowlyVarying_iff.mp hℓ₀).1
  have hℓ₀_div : ∀ c > (0 : ℝ), Tendsto (fun x : ℝ ↦ ℓ₀ (c * x) / ℓ₀ x) atTop (𝓝 1) :=
    (isSlowlyVarying_iff.mp hℓ₀).2
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hℓ₀_ev_pos
  let N₀ : ℕ := max 1 ⌈R₀⌉₊
  have hf_pos : ∀ k : ℕ, 1 ≤ k → 0 < f k := fun k hk ↦ by
    let m : ℕ := max k N₀
    have hm1 : 1 ≤ m := hk.trans (le_max_left _ _)
    have hmR : R₀ ≤ (m : ℝ) := (Nat.le_ceil R₀).trans
      (by exact_mod_cast (le_max_right 1 ⌈R₀⌉₊).trans (le_max_right k N₀))
    have hfm : 0 < f m := by
      dsimp only [f]; rw [htail m hm1]
      exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (hR₀ m hmR)
    exact hfm.trans_le (hf_anti (le_max_left k N₀))
  have hceil2 : ∀ x : ℝ, 1 < x → 2 ≤ ⌈x⌉₊ := fun x hx ↦ by
    by_contra hlt
    have : (⌈x⌉₊ : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_not_lt (by omega : ¬ 1 < ⌈x⌉₊)
    linarith [Nat.le_ceil x]
  have heq_f : ∀ x : ℝ, 1 < x → μ.real (Set.Ici x) = f (⌈x⌉₊ - 1) := fun x hx ↦ by
    have hc2 := hceil2 x hx
    rw [map_measureReal_apply hΔ measurableSet_Ici]
    refine measureReal_congr (hint.mono fun ω ⟨m, _, hω⟩ ↦ ?_)
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, hω]
    exact ⟨fun h ↦ by
        have h1 : ⌈x⌉₊ ≤ m := Nat.ceil_le.mpr h
        exact_mod_cast (by omega : ⌈x⌉₊ - 1 < m),
      fun h ↦ by
        have h1 : ⌈x⌉₊ - 1 < m := by exact_mod_cast h
        exact (Nat.le_ceil x).trans (by exact_mod_cast (by omega : ⌈x⌉₊ ≤ m))⟩
  have hf_scale : ∀ {p q : ℕ}, 1 ≤ p → 1 ≤ q →
      Tendsto (fun j : ℕ ↦ f (p * j) / f (q * j)) atTop (𝓝 (((p : ℝ) / (q : ℝ)) ^ (-α))) := by
    intro p q hp hq
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hp_lim : Tendsto (fun j : ℕ ↦ ℓ₀ ((p : ℝ) * (j : ℝ)) / ℓ₀ (j : ℝ)) atTop (𝓝 1) :=
      (hℓ₀_div p hp0).comp tendsto_natCast_atTop_atTop
    have hq_lim : Tendsto (fun j : ℕ ↦ ℓ₀ ((q : ℝ) * (j : ℝ)) / ℓ₀ (j : ℝ)) atTop (𝓝 1) :=
      (hℓ₀_div q hq0).comp tendsto_natCast_atTop_atTop
    have hcomb := tendsto_const_nhds (x := ((p : ℝ) / (q : ℝ)) ^ (-α)).mul
      (hp_lim.div hq_lim one_ne_zero)
    rw [div_one, mul_one] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with j hj
    have hj1 : 1 ≤ j := (le_max_left 1 ⌈R₀⌉₊).trans hj
    have hjR : R₀ ≤ (j : ℝ) := (Nat.le_ceil R₀).trans
      (by exact_mod_cast (le_max_right 1 ⌈R₀⌉₊).trans hj)
    have hℓj : 0 < ℓ₀ (j : ℝ) := hR₀ (j : ℝ) hjR
    have hqj_pos : 0 < ℓ₀ ((q : ℝ) * (j : ℝ)) := by
      have hfq := hf_pos (q * j) (Nat.mul_le_mul hq hj1)
      dsimp only [f] at hfq
      rw [htail (q * j) (Nat.mul_le_mul hq hj1), Nat.cast_mul] at hfq
      exact pos_of_mul_pos_right hfq (Real.rpow_nonneg (by positivity) _)
    dsimp only [f]
    rw [htail (p * j) (Nat.mul_le_mul hp hj1), htail (q * j) (Nat.mul_le_mul hq hj1),
      Nat.cast_mul, Nat.cast_mul, Real.mul_rpow hp0.le (by positivity),
      Real.mul_rpow hq0.le (by positivity), Real.div_rpow hp0.le hq0.le]
    have hjp : ((j : ℝ) ^ (-α)) ≠ 0 := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hj1) _).ne'
    have hqp : ((q : ℝ) ^ (-α)) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
    dsimp only [Pi.div_apply]
    field_simp [hjp, hqp, hℓj.ne', hqj_pos.ne']
  have hj_bounds : ∀ {q : ℕ}, 1 ≤ q → ∀ {x : ℝ}, (q : ℝ) + 1 < x →
      let j := ⌊(x - 1) / (q : ℝ)⌋₊
      1 ≤ j ∧ q * j ≤ ⌈x⌉₊ - 1 ∧ ⌈x⌉₊ - 1 ≤ q * (j + 1) := by
    intro q hq x hx j
    have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hx1 : 1 < x := by linarith
    have hc2 := hceil2 x hx1
    have hdiv1 : 1 ≤ (x - 1) / (q : ℝ) := (one_le_div hq0).mpr (by linarith)
    have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr
      (Nat.floor_pos.mpr hdiv1).ne'
    have hqj_le : (q : ℝ) * (j : ℝ) ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by
      have hfl := (le_div_iff₀' hq0).mp (Nat.floor_le (by positivity : 0 ≤ (x - 1) / (q : ℝ)))
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith [Nat.le_ceil x]
    have hle_qj1 : ((⌈x⌉₊ - 1 : ℕ) : ℝ) < ((q * (j + 1) + 1 : ℕ) : ℝ) := by
      have hlt := (div_lt_iff₀' hq0).mp (Nat.lt_floor_add_one ((x - 1) / (q : ℝ)))
      rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_add, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      linarith [Nat.ceil_lt_add_one (zero_lt_one.trans hx1).le]
    have hnat_lt : ⌈x⌉₊ - 1 < q * (j + 1) + 1 := by exact_mod_cast hle_qj1
    exact ⟨hj1, by exact_mod_cast hqj_le, by omega⟩
  have hrv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ μ.real (Set.Ici x)) (-α) := by
    rw [isRegularlyVarying_iff]
    refine ⟨(eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ ?_, fun c hc ↦ ?_⟩
    · rw [heq_f x hx]; have hc2 := hceil2 x hx; exact hf_pos _ (by omega)
    · refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · rcases le_or_gt a 0 with ha0 | ha_pos
        · filter_upwards [eventually_gt_atTop (max 1 (1 / c) + 1)] with x hx
          have hx1 : 1 < x := lt_of_le_of_lt (le_max_left 1 (1 / c)) (by linarith)
          have hcx1 : 1 < c * x := by
            have h1c : 1 / c < x := lt_of_le_of_lt (le_max_right 1 (1 / c)) (by linarith)
            rw [div_lt_iff₀ hc, mul_comm] at h1c
            exact h1c
          rw [heq_f (c * x) hcx1, heq_f x hx1]
          have hc2 := hceil2 x hx1; have hcc2 := hceil2 (c * x) hcx1
          exact ha0.trans_lt (div_pos (hf_pos _ (by omega)) (hf_pos _ (by omega)))
        · have hcont : Tendsto (fun r : ℝ ↦ r ^ (-α)) (𝓝[>] c) (𝓝 (c ^ (-α))) :=
            ((Real.continuousAt_rpow_const c (-α) (Or.inl hc.ne')).tendsto).mono_left
              nhdsWithin_le_nhds
          obtain ⟨r, hr_gt, hr_mem⟩ :=
            ((hcont.eventually (lt_mem_nhds ha)).and self_mem_nhdsWithin).exists
          have hcr : c < r := hr_mem
          let q : ℕ := ⌈2 / (r - c)⌉₊ + 1
          have hq1 : 1 ≤ q := by omega
          have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
          let p₂ : ℕ := ⌊c * (q : ℝ)⌋₊ + 1
          have hp₂1 : 1 ≤ p₂ := by omega
          have hc_lt_pq : c < (p₂ : ℝ) / (q : ℝ) := by
            rw [lt_div_iff₀ hq0]
            push_cast [p₂]
            exact Nat.lt_floor_add_one (c * (q : ℝ))
          have hpq_lt_r : (p₂ : ℝ) / (q : ℝ) < r := by
            have h2q : 2 / (q : ℝ) < r - c := by
              rw [div_lt_iff₀ hq0]
              have hle := Nat.le_ceil (2 / (r - c))
              have hlt : (⌈2 / (r - c)⌉₊ : ℝ) < q := by dsimp only [q]; push_cast; linarith
              have := (div_le_iff₀ (sub_pos.mpr hcr)).mp hle
              nlinarith [sub_pos.mpr hcr]
            have hp₂_le : (p₂ : ℝ) ≤ c * (q : ℝ) + 1 := by
              push_cast [p₂]
              linarith [Nat.floor_le (mul_nonneg hc.le hq0.le)]
            have hdiv : (p₂ : ℝ) / (q : ℝ) ≤ c + 1 / (q : ℝ) := by
              rw [div_le_iff₀ hq0, add_mul, one_div_mul_cancel hq0.ne']
              exact hp₂_le
            linarith [show 1 / (q : ℝ) < 2 / (q : ℝ) from div_lt_div_of_pos_right one_lt_two hq0]
          have ha_lt_pq : a < ((p₂ : ℝ) / (q : ℝ)) ^ (-α) :=
            hr_gt.trans (Real.rpow_lt_rpow_of_neg (hc.trans hc_lt_pq) hpq_lt_r
              (neg_lt_zero.mpr hα0))
          obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp
            ((hf_scale hp₂1 hq1).eventually (lt_mem_nhds ha_lt_pq))
          let η : ℝ := (p₂ : ℝ) / (q : ℝ) - c
          have hη : 0 < η := sub_pos.mpr hc_lt_pq
          let X₀ : ℝ := max ((q : ℝ) + 2)
            (max (2 / c) (max (((J₀ : ℝ) + 1) * (q : ℝ) + 2)
              (((p₂ : ℝ) * ((q : ℝ) + 1) + (q : ℝ)) / (η * (q : ℝ)) + 1)))
          filter_upwards [eventually_ge_atTop X₀] with x hx
          have hleX : (q : ℝ) + 2 ≤ X₀ := le_max_left _ _
          have hxq : (q : ℝ) + 1 < x := by linarith
          have hx1 : 1 < x := by linarith
          have hcx1 : 1 < c * x := by
            have h2c : 2 / c ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
            have := (div_le_iff₀ hc).mp h2c; linarith
          obtain ⟨hj1, hqj_le, _⟩ := hj_bounds hq1 hxq
          let j : ℕ := ⌊(x - 1) / (q : ℝ)⌋₊
          have hj_ge_J₀ : J₀ ≤ j := by
            have hxJ : ((J₀ : ℝ) + 1) * (q : ℝ) + 2 ≤ x :=
              ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
            have hdiv : (J₀ : ℝ) ≤ (x - 1) / (q : ℝ) := by
              rw [le_div_iff₀ hq0]; linarith
            exact Nat.le_floor hdiv
          have hcx_le_p₂j : ⌈c * x⌉₊ - 1 ≤ p₂ * j := by
            have hxη : ((p₂ : ℝ) * ((q : ℝ) + 1) + (q : ℝ)) / (η * (q : ℝ)) + 1 ≤ x :=
              ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
            have hηqx : (p₂ : ℝ) * ((q : ℝ) + 1) + (q : ℝ) < η * (q : ℝ) * x := by
              have hpos_ηq : 0 < η * (q : ℝ) := mul_pos hη hq0
              have := (div_lt_iff₀ hpos_ηq).mp (by linarith :
                ((p₂ : ℝ) * ((q : ℝ) + 1) + (q : ℝ)) / (η * (q : ℝ)) < x)
              linarith
            have hj_gt : (x - 1) / (q : ℝ) - 1 < (j : ℝ) := by
              linarith [Nat.lt_floor_add_one ((x - 1) / (q : ℝ))]
            have hp₂j_gt : c * x < (p₂ : ℝ) * (j : ℝ) := by
              have hmul := mul_lt_mul_of_pos_left hj_gt (Nat.cast_pos.mpr hp₂1 : (0 : ℝ) < p₂)
              have h_id : (p₂ : ℝ) * ((x - 1) / (q : ℝ) - 1) =
                  c * x + (η * (q : ℝ) * x - (p₂ : ℝ) * ((q : ℝ) + 1)) / (q : ℝ) := by
                dsimp only [η]; field_simp [hq0.ne']; ring
              have h_pos_rem : 1 < (η * (q : ℝ) * x - (p₂ : ℝ) * ((q : ℝ) + 1)) / (q : ℝ) := by
                rw [one_lt_div hq0]; linarith
              linarith
            have hcc2 := hceil2 (c * x) hcx1
            have hlt_cast : ((⌈c * x⌉₊ - 1 : ℕ) : ℝ) < ((p₂ * j + 1 : ℕ) : ℝ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
              linarith [Nat.ceil_lt_add_one (zero_lt_one.trans hcx1).le]
            have hlt_nat : ⌈c * x⌉₊ - 1 < p₂ * j + 1 := by exact_mod_cast hlt_cast
            omega
          rw [heq_f (c * x) hcx1, heq_f x hx1]
          have hc2 := hceil2 x hx1
          have hnum : f (p₂ * j) ≤ f (⌈c * x⌉₊ - 1) := hf_anti hcx_le_p₂j
          have hden : f (⌈x⌉₊ - 1) ≤ f (q * j) := hf_anti hqj_le
          have hratio_le : f (p₂ * j) / f (q * j) ≤ f (⌈c * x⌉₊ - 1) / f (⌈x⌉₊ - 1) :=
            div_le_div₀ (hf_pos _ (by have := hceil2 (c * x) hcx1; omega)).le hnum
              (hf_pos _ (by omega)) hden
          exact (hJ₀ j hj_ge_J₀).trans_le hratio_le
      · have hcont : Tendsto (fun r : ℝ ↦ r ^ (-α)) (𝓝[<] c) (𝓝 (c ^ (-α))) :=
          ((Real.continuousAt_rpow_const c (-α) (Or.inl hc.ne')).tendsto).mono_left
            nhdsWithin_le_nhds
        obtain ⟨r, hr_lt, hr_mem⟩ :=
          (((hcont.eventually (gt_mem_nhds hb)).and
            (nhdsWithin_le_nhds (eventually_gt_nhds (half_lt_self hc)))).and
              self_mem_nhdsWithin).exists
        rcases hr_lt with ⟨hr_b, hr_half⟩
        have hrc : r < c := hr_mem
        let q : ℕ := max (⌈3 / c⌉₊ + 1) (⌈2 / (c - r)⌉₊ + 1)
        have hq1 : 1 ≤ q := by omega
        have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
        have hcq3 : 3 < c * (q : ℝ) := by
          have hle : ⌈3 / c⌉₊ + 1 ≤ q := le_max_left _ _
          have h1 : 3 / c < (q : ℝ) :=
            (Nat.le_ceil (3 / c)).trans_lt (by exact_mod_cast Nat.lt_of_succ_le hle)
          linarith [(div_lt_iff₀ hc).mp h1]
        have hc2_ceil : 2 ≤ ⌈c * (q : ℝ)⌉₊ := hceil2 _ (by linarith)
        let p₁ : ℕ := ⌈c * (q : ℝ)⌉₊ - 1
        have hp₁1 : 1 ≤ p₁ := by omega
        have hp₁0 : (0 : ℝ) < p₁ := Nat.cast_pos.mpr hp₁1
        have hpq_lt_c : (p₁ : ℝ) / (q : ℝ) < c := by
          rw [div_lt_iff₀ hq0]; dsimp only [p₁]
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ c * (q : ℝ))]
        have hr_lt_pq : r < (p₁ : ℝ) / (q : ℝ) := by
          have h2q : 2 / (q : ℝ) < c - r := by
            rw [div_lt_iff₀ hq0]
            have hle : ⌈2 / (c - r)⌉₊ + 1 ≤ q := le_max_right _ _
            have hlt : 2 / (c - r) < (q : ℝ) :=
              (Nat.le_ceil (2 / (c - r))).trans_lt (by exact_mod_cast Nat.lt_of_succ_le hle)
            have := (div_lt_iff₀ (sub_pos.mpr hrc)).mp hlt
            nlinarith [sub_pos.mpr hrc]
          have hp₁_ge : c * (q : ℝ) - 1 ≤ (p₁ : ℝ) := by
            dsimp only [p₁]; rw [Nat.cast_sub (by omega), Nat.cast_one]
            linarith [Nat.le_ceil (c * (q : ℝ))]
          have hdiv : c - 1 / (q : ℝ) ≤ (p₁ : ℝ) / (q : ℝ) := by
            rw [le_div_iff₀ hq0, sub_mul, one_div_mul_cancel hq0.ne']
            exact hp₁_ge
          linarith [show 1 / (q : ℝ) < 2 / (q : ℝ) from div_lt_div_of_pos_right one_lt_two hq0]
        have hpq_lt_b : ((p₁ : ℝ) / (q : ℝ)) ^ (-α) < b :=
          (Real.rpow_lt_rpow_of_neg (half_pos hc |>.trans hr_half) hr_lt_pq
            (neg_lt_zero.mpr hα0)).trans hr_b
        obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp
          ((hf_scale hp₁1 hq1).eventually (gt_mem_nhds hpq_lt_b))
        let η₁ : ℝ := c - (p₁ : ℝ) / (q : ℝ)
        have hη₁ : 0 < η₁ := sub_pos.mpr hpq_lt_c
        let X₀ : ℝ := max ((q : ℝ) + 2)
          (max (2 / c) (max ((J₀ : ℝ) * (q : ℝ) + 2) (((p₁ : ℝ) + 2) / η₁ + 1)))
        filter_upwards [eventually_ge_atTop X₀] with x hx
        have hleX : (q : ℝ) + 2 ≤ X₀ := le_max_left _ _
        have hxq : (q : ℝ) + 1 < x := by linarith
        have hx1 : 1 < x := by linarith
        have hcx1 : 1 < c * x := by
          have h2c : 2 / c ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
          have := (div_le_iff₀ hc).mp h2c; linarith
        obtain ⟨hj1, _, hle_qj1⟩ := hj_bounds hq1 hxq
        let j : ℕ := ⌊(x - 1) / (q : ℝ)⌋₊
        have hj1_ge_J₀ : J₀ ≤ j + 1 := by
          have hxJ : (J₀ : ℝ) * (q : ℝ) + 2 ≤ x :=
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
          rcases eq_or_ne J₀ 0 with rfl | hJ0
          · omega
          · have hdiv : ((J₀ - 1 : ℕ) : ℝ) ≤ (x - 1) / (q : ℝ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_one, le_div_iff₀ hq0]
              nlinarith [hq0]
            have hfl := Nat.le_floor hdiv
            omega
        have hp₁j1_le : p₁ * (j + 1) ≤ ⌈c * x⌉₊ - 1 := by
          have hxη : ((p₁ : ℝ) + 2) / η₁ + 1 ≤ x :=
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
          have hηx : (p₁ : ℝ) + 2 < η₁ * x := by
            have := (div_lt_iff₀ hη₁).mp (by linarith : ((p₁ : ℝ) + 2) / η₁ < x)
            linarith
          have hj_le : (j : ℝ) ≤ (x - 1) / (q : ℝ) :=
            Nat.floor_le (by positivity : 0 ≤ (x - 1) / (q : ℝ))
          have hp₁_le_cx : ((p₁ * (j + 1) : ℕ) : ℝ) ≤ ((⌈c * x⌉₊ - 1 : ℕ) : ℝ) := by
            have hcc2 := hceil2 (c * x) hcx1
            rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_one]
            have hmul := mul_le_mul_of_nonneg_left hj_le hp₁0.le
            have h_id : (p₁ : ℝ) * ((x - 1) / (q : ℝ)) + (p₁ : ℝ) =
                c * x - η₁ * x + (p₁ : ℝ) - (p₁ : ℝ) / (q : ℝ) := by
              dsimp only [η₁]; field_simp [hq0.ne']; ring
            have hpos_div : 0 ≤ (p₁ : ℝ) / (q : ℝ) := by positivity
            have h_ceil_cx : c * x ≤ (⌈c * x⌉₊ : ℝ) := Nat.le_ceil (c * x)
            calc ((⌈c * (q : ℝ)⌉₊ : ℝ) - 1) * ((j : ℝ) + 1)
                = ((⌈c * (q : ℝ)⌉₊ : ℝ) - 1) * (j : ℝ) + ((⌈c * (q : ℝ)⌉₊ : ℝ) - 1) := by ring
              _ ≤ ((⌈c * (q : ℝ)⌉₊ : ℝ) - 1) * ((x - 1) / (q : ℝ)) +
                  ((⌈c * (q : ℝ)⌉₊ : ℝ) - 1) := by
                  dsimp only [p₁] at hmul
                  rw [Nat.cast_sub (by omega), Nat.cast_one] at hmul
                  linarith
              _ = c * x - η₁ * x + ((⌈c * (q : ℝ)⌉₊ : ℝ) - 1) -
                  ((⌈c * (q : ℝ)⌉₊ : ℝ) - 1) / (q : ℝ) := by
                  dsimp only [p₁] at h_id
                  rw [Nat.cast_sub (by omega), Nat.cast_one] at h_id
                  exact h_id
              _ ≤ ((⌈c * x⌉₊ - 1 : ℕ) : ℝ) := by
                  rw [Nat.cast_sub (by omega), Nat.cast_one]
                  dsimp only [p₁] at hpos_div hηx
                  rw [Nat.cast_sub (by omega), Nat.cast_one] at hpos_div hηx
                  linarith
          exact_mod_cast hp₁_le_cx
        rw [heq_f (c * x) hcx1, heq_f x hx1]
        have hnum : f (⌈c * x⌉₊ - 1) ≤ f (p₁ * (j + 1)) := hf_anti hp₁j1_le
        have hden : f (q * (j + 1)) ≤ f (⌈x⌉₊ - 1) := hf_anti hle_qj1
        have hratio_le : f (⌈c * x⌉₊ - 1) / f (⌈x⌉₊ - 1) ≤
            f (p₁ * (j + 1)) / f (q * (j + 1)) :=
          div_le_div₀ (hf_pos _ (Nat.mul_pos hp₁1 (Nat.succ_pos j))).le hnum
            (hf_pos _ (Nat.mul_pos hq1 (Nat.succ_pos j))) hden
        exact hratio_le.trans_lt (hJ₀ (j + 1) hj1_ge_J₀)
  have hsv_tf : Asymptotics.IsSlowlyVarying (tailFactor μ α) := by
    have hsv0 : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ x ^ α * μ.real (Set.Ici x)) := by
      simpa only [neg_neg] using
        isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hrv
    exact hsv0.congr ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦
      (tailFactor_eq_of_one_le hx).symm)
  have hht : HasHeavyTail μ α (tailFactor μ α) := by
    rw [hasHeavyTail_iff]
    refine ⟨hprob, hIic0, hα0, hα1, hsv_tf, fun x hx ↦ ?_⟩
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    rw [tailFactor_eq_of_one_le hx, ← mul_assoc, ← Real.rpow_add hx0, neg_add_cancel,
      Real.rpow_zero, one_mul]
  refine ⟨hht, ?_⟩
  have heq_ioi := hht.isEquivalent_measureReal_Ioi.comp_tendsto tendsto_natCast_atTop_atTop
  refine isEquivalent_of_tendsto_one ?_
  have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ (-α) * tailFactor μ α k) / μ.real (Set.Ioi k))
      atTop (𝓝 1) := by
    refine (isEquivalent_iff_tendsto_one ?_).mp heq_ioi.symm
    exact Eventually.of_forall fun k ↦ (hht.measureReal_Ioi_pos k).ne'
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 N₀)] with k hk
  have hk1 : 1 ≤ k := ((le_max_left 1 ⌈R₀⌉₊).trans (le_max_right 1 N₀)).trans hk
  have hkR : R₀ ≤ (k : ℝ) := (Nat.le_ceil R₀).trans
    (by exact_mod_cast ((le_max_right 1 ⌈R₀⌉₊).trans (le_max_right 1 N₀)).trans hk)
  have hℓk : 0 < ℓ₀ k := hR₀ k hkR
  have hioi : μ.real (Set.Ioi (k : ℝ)) = (k : ℝ) ^ (-α) * ℓ₀ k := by
    rw [map_measureReal_apply hΔ measurableSet_Ioi]; exact htail k hk1
  change ((k : ℝ) ^ (-α) * tailFactor μ α k) / μ.real (Set.Ioi (k : ℝ)) =
    tailFactor μ α k / ℓ₀ k
  rw [hioi, mul_div_mul_left _ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk1) _).ne']

/-- Every heavy-tail probability measure of index `0 < α < 1` has infinite first moment
(`¬ Integrable id μ`). -/
theorem HasHeavyTail.not_integrable_of_lt_one {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) (hα1 : α < 1) : ¬ Integrable id μ := by
  intro hint
  have := h.isProbabilityMeasure
  have hnn : 0 ≤ᵐ[μ] (id : ℝ → ℝ) := by
    simpa [Filter.EventuallyLE, ae_iff, Set.Iio_def] using
      measure_mono_null Set.Iio_subset_Iic_self h.measure_Iic_zero
  have htop : Tendsto (fun x : ℝ ↦ x ^ (1 - α) * tailFactor μ α x) atTop atTop :=
    h.isSlowlyVarying_tailFactor.tendsto_rpow_mul_atTop (measurable_tailFactor μ α)
      (sub_pos.mpr hα1)
  obtain ⟨x, hx1, hx_gt⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (htop.eventually (eventually_gt_atTop (∫ y, y ∂μ)))).exists
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hmarkov : x * μ.real (Set.Ici x) ≤ ∫ y, y ∂μ :=
    mul_meas_ge_le_integral_of_nonneg hnn hint x
  have heq : x * μ.real (Set.Ici x) = x ^ (1 - α) * tailFactor μ α x := by
    rw [h.measureReal_Ici hx1, ← h.eq_tailFactor_of_one_le hx1, ← mul_assoc,
      ← Real.rpow_one_add' hx0.le (by linarith : 1 + -α ≠ 0), sub_eq_add_neg]
  linarith

end DiscreteBridgeAndInfiniteMean

/-! ### 2. Covariance-Stationary Long-Memory Processes and Renewal Sampling (`\label{cov_stat}`,
`\label{exact1}`, `\label{sampled1}`) -/

section CovarianceStationaryProcesses

/-- A continuous-time real stochastic process `X : ℝ → Ω → ℝ` on `(Ω, P)` is **covariance
stationary** with autocovariance function `σ_X : ℝ → ℝ` if `P` is a probability measure, `X` is
jointly Borel measurable on `ℝ × Ω`, each `X t` lies in `L²(P)` with constant expectation, and
`cov[X (t + h), X t; P] = σ_X |h|` for all `t, h ∈ ℝ`. -/
def IsContCovStationary {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → ℝ) (σ_X : ℝ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ Measurable (Function.uncurry X) ∧ (∀ t : ℝ, MemLp (X t) 2 P) ∧
    (∀ t : ℝ, ∫ ω, X t ω ∂P = ∫ ω, X 0 ω ∂P) ∧
    ∀ t h : ℝ, cov[X (t + h), X t; P] = σ_X |h|

lemma isContCovStationary_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → ℝ) (σ_X : ℝ → ℝ) :
    IsContCovStationary P X σ_X ↔
      IsProbabilityMeasure P ∧ Measurable (Function.uncurry X) ∧ (∀ t : ℝ, MemLp (X t) 2 P) ∧
        (∀ t : ℝ, ∫ ω, X t ω ∂P = ∫ ω, X 0 ω ∂P) ∧
        ∀ t h : ℝ, cov[X (t + h), X t; P] = σ_X |h| := Iff.rfl

@[simp, grind =] lemma isContCovStationary_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {σ_X : ℝ → ℝ} :
    IsContCovStationary P X σ_X ↔
      IsProbabilityMeasure P ∧ Measurable (Function.uncurry X) ∧ (∀ t : ℝ, MemLp (X t) 2 P) ∧
        (∀ t : ℝ, ∫ ω, X t ω ∂P = ∫ ω, X 0 ω ∂P) ∧
        ∀ t h : ℝ, cov[X (t + h), X t; P] = σ_X |h| := Iff.rfl

namespace IsContCovStationary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ} {σ_X : ℝ → ℝ}

theorem isProbabilityMeasure (h : IsContCovStationary P X σ_X) : IsProbabilityMeasure P := h.1
theorem measurable_uncurry (h : IsContCovStationary P X σ_X) : Measurable (Function.uncurry X) :=
  h.2.1
theorem memLp_two (h : IsContCovStationary P X σ_X) (t : ℝ) : MemLp (X t) 2 P := h.2.2.1 t
theorem integral_eq (h : IsContCovStationary P X σ_X) (t : ℝ) :
    ∫ ω, X t ω ∂P = ∫ ω, X 0 ω ∂P := h.2.2.2.1 t
theorem covariance_add (h : IsContCovStationary P X σ_X) (t s : ℝ) :
    cov[X (t + s), X t; P] = σ_X |s| := h.2.2.2.2 t s

theorem measurable_eval (h : IsContCovStationary P X σ_X) (t : ℝ) : Measurable (X t) :=
  h.measurable_uncurry.comp (measurable_const.prodMk measurable_id)

theorem variance_eq (h : IsContCovStationary P X σ_X) (t : ℝ) : Var[X t; P] = σ_X 0 := by
  have := h.isProbabilityMeasure
  rw [← covariance_self (h.memLp_two t).aemeasurable]
  simpa using h.covariance_add t 0

theorem autocov_zero_nonneg (h : IsContCovStationary P X σ_X) : 0 ≤ σ_X 0 := by
  rw [← h.variance_eq 0]; exact variance_nonneg _ _

theorem covariance_eq_sub_abs (h : IsContCovStationary P X σ_X) (s t : ℝ) :
    cov[X s, X t; P] = σ_X |s - t| := by
  have h1 := h.covariance_add t (s - t)
  rwa [add_sub_cancel] at h1

/-- Cauchy–Schwarz bound `|σ_X |s|| ≤ σ_X 0` for any continuous-time covariance-stationary
process. -/
theorem abs_autocov_abs_le (h : IsContCovStationary P X σ_X) (s : ℝ) : |σ_X (|s|)| ≤ σ_X 0 := by
  have := h.isProbabilityMeasure
  rw [← h.covariance_add 0 s, zero_add]
  let m : ℝ := ∫ ω, X 0 ω ∂P
  let U : Ω → ℝ := fun ω ↦ X s ω - m
  let V : Ω → ℝ := fun ω ↦ X 0 ω - m
  have hU : MemLp U 2 P := (h.memLp_two s).sub (memLp_const m)
  have hV : MemLp V 2 P := (h.memLp_two 0).sub (memLp_const m)
  have hcov : cov[X s, X 0; P] = ∫ ω, U ω * V ω ∂P := by
    simp only [covariance, h.integral_eq s, U, V, m]
  have hvarU : ∫ ω, U ω ^ 2 ∂P = σ_X 0 := by
    rw [← h.variance_eq s, variance_eq_integral (h.memLp_two s).aemeasurable, h.integral_eq s]
  have hvarV : ∫ ω, V ω ^ 2 ∂P = σ_X 0 := by
    rw [← h.variance_eq 0, variance_eq_integral (h.memLp_two 0).aemeasurable]
  rw [hcov, ← Real.norm_eq_abs]
  calc ‖∫ ω, U ω * V ω ∂P‖
      ≤ ∫ ω, ‖U ω * V ω‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (U ω ^ 2 + V ω ^ 2) / 2 ∂P :=
        integral_mono (hU.integrable_mul hV).norm
          ((hU.integrable_sq.add hV.integrable_sq).div_const 2) fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          nlinarith [sq_nonneg (|U ω| - |V ω|), sq_abs (U ω), sq_abs (V ω)]
    _ = σ_X 0 := by
        rw [integral_div, integral_add hU.integrable_sq hV.integrable_sq, hvarU, hvarV]; ring

theorem abs_autocov_le (h : IsContCovStationary P X σ_X) {s : ℝ} (hs : 0 ≤ s) :
    |σ_X s| ≤ σ_X 0 := by
  simpa [abs_of_nonneg hs] using h.abs_autocov_abs_le s

theorem measurable_autocov_abs (h : IsContCovStationary P X σ_X) :
    Measurable (fun s : ℝ ↦ σ_X (|s|)) := by
  have := h.isProbabilityMeasure
  let m : ℝ := ∫ ω, X 0 ω ∂P
  have hprod : Measurable (fun p : ℝ × Ω ↦ (X p.1 p.2 - m) * (X 0 p.2 - m)) :=
    (h.measurable_uncurry.sub measurable_const).mul
      (((h.measurable_eval 0).comp measurable_snd).sub measurable_const)
  have hsm : StronglyMeasurable (fun s : ℝ ↦ ∫ ω, (X s ω - m) * (X 0 ω - m) ∂P) :=
    hprod.stronglyMeasurable.integral_prod_right'
  have heq : (fun s : ℝ ↦ σ_X (|s|)) = fun s : ℝ ↦ ∫ ω, (X s ω - m) * (X 0 ω - m) ∂P := by
    ext s; rw [← h.covariance_add 0 s, zero_add]; simp [covariance, h.integral_eq s, m]
  exact heq ▸ hsm.measurable

end IsContCovStationary

/-- Continuous-time covariance slow factor `u(y) := σ_X(y - 1) y^{1 - 2d}` satisfying
`σ_X(h) = u(h + 1) (h + 1)^{2d - 1}` for `h ≥ 0`. -/
def covSlowFactor (σ_X : ℝ → ℝ) (d : ℝ) (y : ℝ) : ℝ := σ_X (y - 1) * y ^ (1 - 2 * d)

lemma covSlowFactor_def (σ_X : ℝ → ℝ) (d : ℝ) (y : ℝ) :
    covSlowFactor σ_X d y = σ_X (y - 1) * y ^ (1 - 2 * d) := rfl

@[simp, grind =] lemma covSlowFactor_apply (σ_X : ℝ → ℝ) (d : ℝ) (y : ℝ) :
    covSlowFactor σ_X d y = σ_X (y - 1) * y ^ (1 - 2 * d) := rfl

/-- Discrete-time covariance slow factor `u(n) := σ_X(n - 1) n^{1 - 2d}` (`0` at `n = 0`)
satisfying `σ_X(h) = u(h + 1) (h + 1)^{2d - 1}` for `h : ℕ`. -/
def discCovSlowFactor (σ_X : ℤ → ℝ) (d : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else σ_X ((n - 1 : ℕ) : ℤ) * (n : ℝ) ^ (1 - 2 * d)

lemma discCovSlowFactor_def (σ_X : ℤ → ℝ) (d : ℝ) (n : ℕ) :
    discCovSlowFactor σ_X d n =
      if n = 0 then 0 else σ_X ((n - 1 : ℕ) : ℤ) * (n : ℝ) ^ (1 - 2 * d) := rfl

@[simp, grind =] lemma discCovSlowFactor_apply (σ_X : ℤ → ℝ) (d : ℝ) (n : ℕ) :
    discCovSlowFactor σ_X d n =
      if n = 0 then 0 else σ_X ((n - 1 : ℕ) : ℤ) * (n : ℝ) ^ (1 - 2 * d) := rfl

/-- Exact shifted power representation, uniform boundedness on `[1, ∞)`, and asymptotic limit of
`covSlowFactor` for a continuous-time covariance-stationary long-memory process. -/
theorem IsContCovStationary.covSlowFactor_spec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {σ_X : ℝ → ℝ} (hX : IsContCovStationary P X σ_X)
    {d C_tilde : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) (hC : 0 < C_tilde)
    (hasymp : Tendsto (fun h : ℝ ↦ σ_X h / h ^ (2 * d - 1)) atTop (𝓝 C_tilde)) :
    (∀ h : ℝ, 0 ≤ h → σ_X h = covSlowFactor σ_X d (h + 1) * (h + 1) ^ (2 * d - 1)) ∧
      Tendsto (covSlowFactor σ_X d) atTop (𝓝 C_tilde) ∧
      ∃ K > 0, ∀ y ≥ 1, |covSlowFactor σ_X d y| ≤ K := by
  have h_id : ∀ h : ℝ, 0 ≤ h → σ_X h = covSlowFactor σ_X d (h + 1) * (h + 1) ^ (2 * d - 1) :=
    fun h hh ↦ by
      have hp : 0 < h + 1 := by linarith
      rw [covSlowFactor_apply, add_sub_cancel_right, mul_assoc, ← Real.rpow_add hp,
        show (1 - 2 * d) + (2 * d - 1) = 0 by ring, Real.rpow_zero, mul_one]
  have h_lim : Tendsto (covSlowFactor σ_X d) atTop (𝓝 C_tilde) := by
    have hshift : Tendsto (fun y : ℝ ↦ σ_X (y - 1) / (y - 1) ^ (2 * d - 1)) atTop (𝓝 C_tilde) :=
      hasymp.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
    have hrat : Tendsto (fun y : ℝ ↦ (1 - y⁻¹) ^ (2 * d - 1)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun y : ℝ ↦ 1 - y⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
      rw [sub_zero] at h1
      have h2 := (Real.continuousAt_rpow_const 1 (2 * d - 1) (Or.inl one_ne_zero)).tendsto.comp h1
      simpa only [Function.comp_def, Real.one_rpow] using h2
    have hmul : Tendsto
        (fun y : ℝ ↦ (σ_X (y - 1) / (y - 1) ^ (2 * d - 1)) * (1 - y⁻¹) ^ (2 * d - 1))
        atTop (𝓝 C_tilde) := by simpa using hshift.mul hrat
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    have hy1 : 0 < y - 1 := sub_pos.mpr hy
    have h1y : 0 < 1 - y⁻¹ := by
      have : y⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy; linarith
    have heq : y - 1 = y * (1 - y⁻¹) := by field_simp [hy0.ne']
    rw [covSlowFactor_apply, heq, Real.mul_rpow hy0.le h1y.le]
    have hyp : y ^ (2 * d - 1) ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
    have h1yp : (1 - y⁻¹) ^ (2 * d - 1) ≠ 0 := (Real.rpow_pos_of_pos h1y _).ne'
    have hmul_one : y ^ (2 * d - 1) * y ^ (1 - 2 * d) = 1 := by
      rw [← Real.rpow_add hy0, show (2 * d - 1) + (1 - 2 * d) = 0 by ring, Real.rpow_zero]
    field_simp [hyp, h1yp]
    rw [mul_assoc, hmul_one, mul_one]
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (h_lim.eventually (Metric.ball_mem_nhds C_tilde hC))
  let M₀ : ℝ := max 1 Y₀
  have hM₀1 : 1 ≤ M₀ := le_max_left _ _
  let K : ℝ := max (2 * C_tilde) (σ_X 0 * M₀ ^ (1 - 2 * d) + 1)
  have hK_pos : 0 < K := lt_max_of_lt_left (by positivity)
  refine ⟨h_id, h_lim, K, hK_pos, fun y hy1 ↦ ?_⟩
  rcases le_or_gt y M₀ with hyM | hyM
  · have hcs := hX.abs_autocov_le (sub_nonneg.mpr hy1)
    have hpow : y ^ (1 - 2 * d) ≤ M₀ ^ (1 - 2 * d) :=
      Real.rpow_le_rpow (zero_le_one.trans hy1) hyM (by linarith)
    rw [covSlowFactor_apply, abs_mul, abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hy1) _)]
    have hprod : |σ_X (y - 1)| * y ^ (1 - 2 * d) ≤ σ_X 0 * M₀ ^ (1 - 2 * d) :=
      mul_le_mul hcs hpow (Real.rpow_nonneg (zero_le_one.trans hy1) _) hX.autocov_zero_nonneg
    exact (hprod.trans (by linarith)).trans (le_max_right _ _)
  · have hball := hY₀ y ((le_max_right 1 Y₀).trans hyM.le)
    rw [Real.dist_eq, abs_lt] at hball
    have habs : |covSlowFactor σ_X d y| ≤ 2 * C_tilde := abs_le.mpr ⟨by linarith, by linarith⟩
    exact habs.trans (le_max_left _ _)

/-- Exact shifted power representation, uniform boundedness on `{n ≥ 1}`, and asymptotic limit of
`discCovSlowFactor` for a discrete-time weakly stationary long-memory process. -/
theorem discCovSlowFactor_spec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X P)
    {d C_tilde : ℝ} (_hd0 : 0 < d) (hd1 : d < 1 / 2) (hC : 0 < C_tilde)
    (hasymp : Tendsto (fun h : ℕ ↦ autocovariance X P (h : ℤ) / (h : ℝ) ^ (2 * d - 1))
      atTop (𝓝 C_tilde)) :
    (∀ h : ℕ, autocovariance X P (h : ℤ) =
        discCovSlowFactor (autocovariance X P) d (h + 1) * ((h : ℝ) + 1) ^ (2 * d - 1)) ∧
      Tendsto (discCovSlowFactor (autocovariance X P) d) atTop (𝓝 C_tilde) ∧
      ∃ K > 0, ∀ n ≥ 1, |discCovSlowFactor (autocovariance X P) d n| ≤ K := by
  let σ_X : ℤ → ℝ := autocovariance X P
  have h_id : ∀ h : ℕ,
      σ_X (h : ℤ) = discCovSlowFactor σ_X d (h + 1) * ((h : ℝ) + 1) ^ (2 * d - 1) := fun h ↦ by
    have hp : (0 : ℝ) < (h : ℝ) + 1 := by positivity
    simp only [discCovSlowFactor_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [mul_assoc, ← Real.rpow_add hp, show (1 - 2 * d) + (2 * d - 1) = 0 by ring, Real.rpow_zero,
      mul_one]
  have h_lim : Tendsto (discCovSlowFactor σ_X d) atTop (𝓝 C_tilde) := by
    have hshift : Tendsto (fun n : ℕ ↦ σ_X ((n - 1 : ℕ) : ℤ) / ((n - 1 : ℕ) : ℝ) ^ (2 * d - 1))
        atTop (𝓝 C_tilde) :=
      (hasymp.comp (tendsto_sub_atTop_nat 1)).congr' (Eventually.of_forall fun _ ↦ rfl)
    have hrat : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹) ^ (2 * d - 1)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub
          ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h1
      have h2 := (Real.continuousAt_rpow_const 1 (2 * d - 1) (Or.inl one_ne_zero)).tendsto.comp h1
      simpa only [Function.comp_def, Real.one_rpow] using h2
    have hmul : Tendsto
        (fun n : ℕ ↦
          (σ_X ((n - 1 : ℕ) : ℤ) / ((n - 1 : ℕ) : ℝ) ^ (2 * d - 1)) * (1 - (n : ℝ)⁻¹) ^ (2 * d - 1))
        atTop (𝓝 C_tilde) := by simpa using hshift.mul hrat
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (0 : ℝ) < n := by positivity
    have h1n : 0 < 1 - (n : ℝ)⁻¹ := by
      have : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hn); linarith
    have heq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) * (1 - (n : ℝ)⁻¹) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [hn0.ne']
    simp only [discCovSlowFactor_apply, show n ≠ 0 by omega, ↓reduceIte]
    rw [heq, Real.mul_rpow hn0.le h1n.le]
    have hnp : (n : ℝ) ^ (2 * d - 1) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
    have h1np : (1 - (n : ℝ)⁻¹) ^ (2 * d - 1) ≠ 0 := (Real.rpow_pos_of_pos h1n _).ne'
    have hmul_one : (n : ℝ) ^ (2 * d - 1) * (n : ℝ) ^ (1 - 2 * d) = 1 := by
      rw [← Real.rpow_add hn0, show (2 * d - 1) + (1 - 2 * d) = 0 by ring, Real.rpow_zero]
    field_simp [hnp, h1np]
    have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos_num : 0 < (((n : ℝ) - 1) / (n : ℝ)) ^ (2 * d - 1) :=
      Real.rpow_pos_of_pos (div_pos (by linarith) hn0) _
    rw [mul_div_cancel_right₀ _ hpos_num.ne', mul_assoc, hmul_one, mul_one]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h_lim.eventually (Metric.ball_mem_nhds C_tilde hC))
  let M₀ : ℕ := max 1 N₀
  let K : ℝ := max (2 * C_tilde) (σ_X 0 * (M₀ : ℝ) ^ (1 - 2 * d) + 1)
  refine ⟨h_id, h_lim, K, lt_max_of_lt_left (by positivity), fun n hn1 ↦ ?_⟩
  rcases le_or_gt n M₀ with hnM | hnM
  · simp only [discCovSlowFactor_apply, show n ≠ 0 by omega, ↓reduceIte]
    have hcs := hX.abs_autocovariance_le ((n - 1 : ℕ) : ℤ)
    have hpow : (n : ℝ) ^ (1 - 2 * d) ≤ (M₀ : ℝ) ^ (1 - 2 * d) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnM) (by linarith)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    have hprod := mul_le_mul hcs hpow (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (autocovariance_zero_nonneg X P)
    exact (hprod.trans (by linarith)).trans (le_max_right _ _)
  · have hball := hN₀ n ((le_max_right 1 N₀).trans hnM.le)
    rw [Real.dist_eq, abs_lt] at hball
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_max_left _ _)

/-- Independence between a continuous-time process `X : ℝ → Ω → ℝ` and a sequence `Δ : ℕ → Ω → ℝ`
on `(Ω, mΩ, P)`: there exists a sub-σ-algebra `mX ≤ mΩ` such that `(t, ω) ↦ X t ω` is jointly
`Borel(ℝ) ⊗ mX`-measurable and `mX` is `P`-independent of `(Δ_i)_{i ∈ ℕ}`. -/
def IndepContProcessSeq {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → ℝ) (Δ : ℕ → Ω → ℝ) : Prop :=
  ∃ mX : MeasurableSpace Ω, mX ≤ mΩ ∧
    @Measurable (ℝ × Ω) ℝ (@MeasurableSpace.prod ℝ Ω inferInstance mX) inferInstance
      (Function.uncurry X) ∧
    ProbabilityTheory.Indep mX (MeasurableSpace.comap (fun ω i ↦ Δ i ω) MeasurableSpace.pi) P

lemma indepContProcessSeq_def {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → ℝ) (Δ : ℕ → Ω → ℝ) :
    IndepContProcessSeq P X Δ ↔
      ∃ mX : MeasurableSpace Ω, mX ≤ mΩ ∧
        @Measurable (ℝ × Ω) ℝ (@MeasurableSpace.prod ℝ Ω inferInstance mX) inferInstance
          (Function.uncurry X) ∧
        ProbabilityTheory.Indep mX
          (MeasurableSpace.comap (fun ω i ↦ Δ i ω) MeasurableSpace.pi) P := Iff.rfl

@[simp, grind =] lemma indepContProcessSeq_iff {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {Δ : ℕ → Ω → ℝ} :
    IndepContProcessSeq P X Δ ↔
      ∃ mX : MeasurableSpace Ω, mX ≤ mΩ ∧
        @Measurable (ℝ × Ω) ℝ (@MeasurableSpace.prod ℝ Ω inferInstance mX) inferInstance
          (Function.uncurry X) ∧
        ProbabilityTheory.Indep mX
          (MeasurableSpace.comap (fun ω i ↦ Δ i ω) MeasurableSpace.pi) P := Iff.rfl

/-- Renewal-sampled continuous-time process `Y_k(ω) = X(T_k(ω), ω)`. -/
def sampledContProcess {Ω : Type*} (X : ℝ → Ω → ℝ) (Δ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  X (renewalWalk Δ k ω) ω

lemma sampledContProcess_def {Ω : Type*} (X : ℝ → Ω → ℝ) (Δ : ℕ → Ω → ℝ) (k : ℕ) :
    sampledContProcess X Δ k = fun ω ↦ X (renewalWalk Δ k ω) ω := rfl

@[simp, grind =] lemma sampledContProcess_apply {Ω : Type*} (X : ℝ → Ω → ℝ) (Δ : ℕ → Ω → ℝ)
    (k : ℕ) (ω : Ω) : sampledContProcess X Δ k ω = X (renewalWalk Δ k ω) ω := rfl

/-- Theoretical lag-`h` autocovariance `σ_Y(h) = ∫ ω, σ_X(T_h(ω)) ∂P` of the renewal-sampled
continuous-time process. -/
def sampledContAutocov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (σ_X : ℝ → ℝ)
    (Δ : ℕ → Ω → ℝ) (h : ℕ) : ℝ :=
  ∫ ω, σ_X (renewalWalk Δ h ω) ∂P

lemma sampledContAutocov_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (σ_X : ℝ → ℝ)
    (Δ : ℕ → Ω → ℝ) (h : ℕ) :
    sampledContAutocov P σ_X Δ h = ∫ ω, σ_X (renewalWalk Δ h ω) ∂P := rfl

@[simp, grind =] lemma sampledContAutocov_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (σ_X : ℝ → ℝ) (Δ : ℕ → Ω → ℝ) (h : ℕ) :
    sampledContAutocov P σ_X Δ h = ∫ ω, σ_X (renewalWalk Δ h ω) ∂P := rfl

/-- Renewal-sampled discrete-time process `Y_k(ω) = X(T_k(ω), ω)`. -/
def sampledDiscProcess {Ω : Type*} (X : ℤ → Ω → ℝ) (τ : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  X (linearRenewalTime τ k ω : ℤ) ω

lemma sampledDiscProcess_def {Ω : Type*} (X : ℤ → Ω → ℝ) (τ : ℕ → Ω → ℕ) (k : ℕ) :
    sampledDiscProcess X τ k = fun ω ↦ X (linearRenewalTime τ k ω : ℤ) ω := rfl

@[simp, grind =] lemma sampledDiscProcess_apply {Ω : Type*} (X : ℤ → Ω → ℝ) (τ : ℕ → Ω → ℕ)
    (k : ℕ) (ω : Ω) : sampledDiscProcess X τ k ω = X (linearRenewalTime τ k ω : ℤ) ω := rfl

/-- Theoretical lag-`h` autocovariance `σ_Y(h) = ∫ ω, σ_X(T_h(ω)) ∂P` of the renewal-sampled
discrete-time process. -/
def sampledDiscAutocov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (σ_X : ℤ → ℝ)
    (τ : ℕ → Ω → ℕ) (h : ℕ) : ℝ :=
  ∫ ω, σ_X (linearRenewalTime τ h ω : ℤ) ∂P

lemma sampledDiscAutocov_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (σ_X : ℤ → ℝ)
    (τ : ℕ → Ω → ℕ) (h : ℕ) :
    sampledDiscAutocov P σ_X τ h = ∫ ω, σ_X (linearRenewalTime τ h ω : ℤ) ∂P := rfl

@[simp, grind =] lemma sampledDiscAutocov_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (σ_X : ℤ → ℝ) (τ : ℕ → Ω → ℕ) (h : ℕ) :
    sampledDiscAutocov P σ_X τ h = ∫ ω, σ_X (linearRenewalTime τ h ω : ℤ) ∂P := rfl

/-- Any `h`-step increment `∑ j ∈ [k, k + h), Δ j` of an i.i.d. sequence has the same
distribution as `renewalWalk Δ h`. -/
lemma identDistrib_sum_Ico_renewalWalk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Δ : ℕ → Ω → ℝ} {μ : Measure ℝ} (hindep : iIndepFun Δ P)
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (k h : ℕ) :
    IdentDistrib (fun ω ↦ ∑ j ∈ Finset.Ico k (k + h), Δ j ω) (renewalWalk Δ h) P P := by
  have h1 := hindep.hasLaw_finset_sum_convolutionPower hlaw (Finset.Ico k (k + h))
  have h2 := hindep.hasLaw_finset_sum_convolutionPower hlaw (Finset.range h)
  have hcard : (Finset.Ico k (k + h)).card = (Finset.range h).card := by
    simp [Nat.card_Ico]
  have hs1 : (∑ j ∈ Finset.Ico k (k + h), Δ j) = fun ω ↦ ∑ j ∈ Finset.Ico k (k + h), Δ j ω := by
    ext ω; simp
  have hs2 : (∑ j ∈ Finset.range h, Δ j) = renewalWalk Δ h := by ext ω; simp
  rw [hs1] at h1; rw [hs2] at h2
  exact ⟨h1.aemeasurable, h2.aemeasurable, h1.map_eq.trans (by rw [hcard, h2.map_eq])⟩

end CovarianceStationaryProcesses

end Papers.arxiv_2409_09498

end
