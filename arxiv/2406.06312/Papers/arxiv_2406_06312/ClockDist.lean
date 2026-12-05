module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import Papers.arxiv_2406_06312.MorrisCounter
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Morris Clock Parameters, Geometric Waiting Times, and Clock Distribution

Foundational parameters (`clockBits`, `clockStates`), geometric waiting times (`geomPMF`), and
the Morris clock running-time distribution `N = ∑_{k=1}^{M-1} τ_k` (`clockTimeDist`, MGF, mean,
second moment, and expected base-2 logarithm) from Tomer Berg, Or Ordentlich, and Ofer Shayevitz,
*Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`).

## Main declarations

* **Clock parameters**: `clockBits`, `clockStates`, `le_two_pow_clockBits`, `clockBits_pos`,
  `clockStates_ge_two`, `two_pow_clockBits_lt`, `clockStates_le_logb_add_two`,
  `two_pow_clockStates_ge`, `two_pow_clockStates_lt`.
* **Geometric waiting times**: `geomPMF`, `geomPMF_apply_zero`, `geomPMF_apply_succ`,
  `geomPMF_mgf`, `geomPMF_mean`, `geomPMF_second_moment`.
* **Clock running-time distribution**: `clockTimeDist`, `clockTimeDist_eq_zero_of_lt`,
  `clockTimeDist_mgf`, `clockTimeMean`, `clockTimeMean_hasSum`, `clockTimeMean_eq`,
  `clockTimeSecondMoment_le`, `clockTimeLogMean`, `clockTimeLogMean_summable`,
  `clockTimeLogMean_nonneg`, `clockTimeLogMean_le`.
-/

public section

noncomputable section

open scoped ENNReal NNReal BigOperators

open Filter Topology

namespace Papers.arxiv_2406_06312

/-! ### 1. Clock Parameters -/

section ClockParams

/-- Minimum integer `k` such that `⌈n^c⌉ ≤ 2^k` (`B` in Algorithm 3 of the paper). -/
def clockBits (n : ℕ) (c : ℝ) : ℕ :=
  Nat.clog 2 (Nat.ceil ((n : ℝ) ^ c))

theorem clockBits_def (n : ℕ) (c : ℝ) :
    clockBits n c = Nat.clog 2 (Nat.ceil ((n : ℝ) ^ c)) := by rfl

/-- Number of states `M = B + 1` of the Morris clock counter. -/
def clockStates (n : ℕ) (c : ℝ) : ℕ :=
  clockBits n c + 1

theorem clockStates_def (n : ℕ) (c : ℝ) :
    clockStates n c = clockBits n c + 1 := by rfl

theorem le_two_pow_clockBits {n : ℕ} {c : ℝ} :
    (n : ℝ) ^ c ≤ (2 : ℝ) ^ clockBits n c := by
  have h1 : (n : ℝ) ^ c ≤ (Nat.ceil ((n : ℝ) ^ c) : ℝ) := Nat.le_ceil _
  have h2 : Nat.ceil ((n : ℝ) ^ c) ≤ 2 ^ clockBits n c := Nat.le_pow_clog one_lt_two _
  exact h1.trans (by exact_mod_cast h2)

theorem clockBits_pos {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 0 < c) :
    1 ≤ clockBits n c := by
  have hnc : (1 : ℝ) < (n : ℝ) ^ c :=
    Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < n)) hc
  have hceil : 1 < Nat.ceil ((n : ℝ) ^ c) := by
    exact_mod_cast (lt_of_lt_of_le hnc (Nat.le_ceil _))
  have hlt : 0 < clockBits n c := by
    rw [clockBits_def, Nat.lt_clog_iff_pow_lt one_lt_two, pow_zero]
    exact hceil
  omega

theorem clockStates_ge_two {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 0 < c) :
    2 ≤ clockStates n c := by
  rw [clockStates_def]; have := clockBits_pos hn hc; omega

theorem two_pow_clockBits_lt {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 0 < c) :
    (2 : ℝ) ^ clockBits n c < 2 * (n : ℝ) ^ c := by
  have hB : 1 ≤ clockBits n c := clockBits_pos hn hc
  have hlt : 2 ^ (clockBits n c - 1) < Nat.ceil ((n : ℝ) ^ c) := by
    rw [← Nat.lt_clog_iff_pow_lt one_lt_two, ← clockBits_def]; omega
  have hle_sub : 2 ^ (clockBits n c - 1) ≤ Nat.ceil ((n : ℝ) ^ c) - 1 := by omega
  have hceil_lt : (Nat.ceil ((n : ℝ) ^ c) : ℝ) < (n : ℝ) ^ c + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hceil_pos : 1 ≤ Nat.ceil ((n : ℝ) ^ c) := by
    have hpos : (0 : ℝ) < (n : ℝ) ^ c := by positivity
    exact Nat.one_le_iff_ne_zero.mpr fun h0 => by linarith [Nat.ceil_eq_zero.mp h0]
  have hpow_lt : (2 : ℝ) ^ (clockBits n c - 1) < (n : ℝ) ^ c := by
    have h1 : ((2 ^ (clockBits n c - 1) : ℕ) : ℝ) ≤
        ((Nat.ceil ((n : ℝ) ^ c) - 1 : ℕ) : ℝ) := by exact_mod_cast hle_sub
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hceil_pos, Nat.cast_one] at h1
    linarith
  have hpow_eq : (2 : ℝ) ^ clockBits n c = 2 * (2 : ℝ) ^ (clockBits n c - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hB]
  linarith

theorem clockStates_le_logb_add_two {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 0 < c) :
    (clockStates n c : ℝ) ≤ c * Real.logb 2 n + 2 := by
  have hpow : (2 : ℝ) ^ clockBits n c < 2 * (n : ℝ) ^ c := two_pow_clockBits_lt hn hc
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog : Real.logb 2 ((2 : ℝ) ^ clockBits n c) < Real.logb 2 (2 * (n : ℝ) ^ c) :=
    Real.logb_lt_logb one_lt_two (by positivity) hpow
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
    Real.logb_mul (by norm_num) (by positivity),
    Real.logb_self_eq_one one_lt_two, Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at hlog
  rw [clockStates_def, Nat.cast_add, Nat.cast_one]
  linarith

theorem two_pow_clockStates_ge {n : ℕ} {c : ℝ} :
    2 * (n : ℝ) ^ c ≤ (2 : ℝ) ^ clockStates n c := by
  rw [clockStates_def, pow_succ']
  linarith [le_two_pow_clockBits (n := n) (c := c)]

theorem two_pow_clockStates_lt {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 0 < c) :
    (2 : ℝ) ^ clockStates n c < 4 * (n : ℝ) ^ c := by
  rw [clockStates_def, pow_succ']
  linarith [two_pow_clockBits_lt hn hc]

end ClockParams

/-! ### 2. Geometric Waiting-Time Distribution and Clock Running-Time Law -/

section GeomAndClock

private theorem pmf_tsum_toReal_eq_one {α : Type*} (p : PMF α) :
    ∑' a, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun a => PMF.apply_ne_top p a), PMF.tsum_coe, ENNReal.toReal_one]

private theorem pmf_summable_toReal {α : Type*} (p : PMF α) :
    Summable fun a => (p a).toReal :=
  ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)

private theorem hasSum_mul_nonneg {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ} {a b : ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ j, 0 ≤ g j) (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : ι × κ => f p.1 * g p.2) (a * b) := by
  refine hf.mul hg (summable_mul_of_summable_norm ?_ ?_)
  · exact hf.summable.congr fun i => (Real.norm_of_nonneg (hf0 i)).symm
  · exact hg.summable.congr fun j => (Real.norm_of_nonneg (hg0 j)).symm

private theorem hasSum_geom_shift {f : ℕ → ℝ} {S : ℝ}
    (hf : HasSum (fun k : ℕ => f (k + 1)) S) (h0 : f 0 = 0) : HasSum f S := by
  have hf' : HasSum (fun k : ℕ => f (k + 1)) (S - ∑ i ∈ Finset.range 1, f i) := by
    simpa [Finset.sum_range_one, h0] using hf
  exact (hasSum_nat_add_iff' 1).mp hf'

/-- Geometric probability mass function on `{1, 2, ...}` with success probability `p ∈ (0, 1]`:
`P(τ = m) = (1 - p)^(m - 1) * p` for `m ≥ 1`, and `0` for `m = 0`. -/
def geomPMF (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) : PMF ℕ :=
  ⟨fun m => match m with
    | 0 => 0
    | k + 1 => ENNReal.ofReal ((1 - p) ^ k * p), by
    have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hq1 : 1 - p < 1 := by linarith
    have hs : HasSum (fun k : ℕ => (1 - p) ^ k * p) 1 := by
      have hgeom := (hasSum_geometric_of_lt_one hq0 hq1).mul_right p
      have hval : (1 - (1 - p))⁻¹ * p = 1 := by
        rw [sub_sub_cancel]; exact inv_mul_cancel₀ hp0.ne'
      rwa [hval] at hgeom
    let g : ℕ → ℝ := fun m => match m with | 0 => 0 | k + 1 => (1 - p) ^ k * p
    have hg_sum : HasSum g 1 := hasSum_geom_shift hs rfl
    have hg_nn : ∀ m : ℕ, 0 ≤ g m := by
      rintro (_ | k)
      · exact le_rfl
      · exact mul_nonneg (pow_nonneg hq0 k) hp0.le
    have htsum : (∑' m : ℕ, ENNReal.ofReal (g m)) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum.summable, hg_sum.tsum_eq, ENNReal.ofReal_one]
    have hhas : HasSum (fun m : ℕ => ENNReal.ofReal (g m)) 1 :=
      htsum ▸ CompleteLattice.summable.hasSum
    exact hhas.congr_fun fun m => by cases m <;> simp [g]⟩

@[simp, grind =]
theorem geomPMF_apply_zero (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    geomPMF p hp0 hp1 0 = 0 := by rfl

@[simp, grind =]
theorem geomPMF_apply_succ (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (k : ℕ) :
    geomPMF p hp0 hp1 (k + 1) = ENNReal.ofReal ((1 - p) ^ k * p) := by rfl

private theorem geomPMF_toReal_succ (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (k : ℕ) :
    (geomPMF p hp0 hp1 (k + 1)).toReal = (1 - p) ^ k * p := by
  rw [geomPMF_apply_succ, ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (by linarith) k) hp0.le)]

theorem geomPMF_mgf {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {s : ℝ}
    (hs : (1 - p) * Real.exp s < 1) :
    HasSum (fun m : ℕ => Real.exp (s * m) * (geomPMF p hp0 hp1 m).toReal)
      (1 / (1 + p⁻¹ * (Real.exp (-s) - 1))) := by
  have hr0 : 0 ≤ (1 - p) * Real.exp s := mul_nonneg (by linarith) (Real.exp_pos s).le
  have hgeom := (hasSum_geometric_of_lt_one hr0 hs).mul_right (Real.exp s * p)
  have hval : (1 - (1 - p) * Real.exp s)⁻¹ * (Real.exp s * p) =
      1 / (1 + p⁻¹ * (Real.exp (-s) - 1)) := by
    have hden1 : 1 - (1 - p) * Real.exp s ≠ 0 := by linarith
    have hprod : Real.exp s * Real.exp (-s) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpne : p ≠ 0 := hp0.ne'
    have hrew : p * Real.exp s * (1 + p⁻¹ * (Real.exp (-s) - 1)) = 1 - (1 - p) * Real.exp s := by
      calc p * Real.exp s * (1 + p⁻¹ * (Real.exp (-s) - 1))
          = p * Real.exp s + (p * p⁻¹) * (Real.exp s * Real.exp (-s) - Real.exp s) := by ring
        _ = p * Real.exp s + 1 * (1 - Real.exp s) := by rw [mul_inv_cancel₀ hpne, hprod]
        _ = 1 - (1 - p) * Real.exp s := by ring
    have hden2 : 1 + p⁻¹ * (Real.exp (-s) - 1) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hrew; exact hden1 hrew.symm
    rw [one_div, inv_mul_eq_div, div_eq_iff hden1]
    calc Real.exp s * p
        = (1 + p⁻¹ * (Real.exp (-s) - 1))⁻¹ * (1 + p⁻¹ * (Real.exp (-s) - 1)) *
            (Real.exp s * p) := by rw [inv_mul_cancel₀ hden2, one_mul]
      _ = (1 + p⁻¹ * (Real.exp (-s) - 1))⁻¹ *
            (p * Real.exp s * (1 + p⁻¹ * (Real.exp (-s) - 1))) := by ring
      _ = (1 + p⁻¹ * (Real.exp (-s) - 1))⁻¹ * (1 - (1 - p) * Real.exp s) := by rw [hrew]
  rw [hval] at hgeom
  refine hasSum_geom_shift ?_ (by simp)
  refine hgeom.congr_fun fun k => ?_
  rw [geomPMF_toReal_succ, mul_pow, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add,
    ← Real.exp_nat_mul]
  rw [mul_comm (k : ℝ) s]; ring

theorem geomPMF_mean {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun m : ℕ => (m : ℝ) * (geomPMF p hp0 hp1 m).toReal) p⁻¹ := by
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hq1 : 1 - p < 1 := by linarith
  have hqnorm : ‖1 - p‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hqnorm).mul_right p
  have h2 := (hasSum_geometric_of_lt_one hq0 hq1).mul_right p
  have hadd := h1.add h2
  have hval : (1 - p) / (1 - (1 - p)) ^ 2 * p + (1 - (1 - p))⁻¹ * p = p⁻¹ := by
    have hpne : p ≠ 0 := hp0.ne'
    rw [sub_sub_cancel]; field_simp; ring
  rw [hval] at hadd
  refine hasSum_geom_shift ?_ (by simp)
  refine hadd.congr_fun fun k => ?_
  rw [geomPMF_toReal_succ, Nat.cast_add, Nat.cast_one]; ring

theorem geomPMF_second_moment {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun m : ℕ => (m : ℝ) ^ 2 * (geomPMF p hp0 hp1 m).toReal) ((2 - p) / p ^ 2) := by
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hq1 : 1 - p < 1 := by linarith
  have hqnorm : ‖1 - p‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hA : HasSum (fun k : ℕ => ((k : ℝ) ^ 2 + k) * (1 - p) ^ k)
      (2 * (1 - p) / p ^ 3) := by
    have hsum_k : HasSum (fun k : ℕ => (k : ℝ) * (1 - p) ^ k) ((1 - p) / p ^ 2) := by
      simpa [sub_sub_cancel] using hasSum_coe_mul_geometric_of_norm_lt_one hqnorm
    have hbound : Summable (fun k : ℕ => ((k : ℝ) ^ 2 + k) * (1 - p) ^ k) := by
      have hs := summable_pow_mul_geometric_of_norm_lt_one 2 hqnorm
      simpa [add_mul] using hs.add hsum_k.summable
    have hshift : Summable (fun k : ℕ =>
        (((k + 1 : ℕ) : ℝ) ^ 2 + (k + 1 : ℕ)) * (1 - p) ^ (k + 1)) :=
      (summable_nat_add_iff 1).2 hbound
    have hmul : Summable (fun k : ℕ => ((k : ℝ) ^ 2 + k) * (1 - p) ^ (k + 1)) := by
      simpa only [pow_succ, mul_assoc] using hbound.mul_right (1 - p)
    have hdiff_eq : ∀ k : ℕ,
        (((k + 1 : ℕ) : ℝ) ^ 2 + (k + 1 : ℕ)) * (1 - p) ^ (k + 1) -
        ((k : ℝ) ^ 2 + k) * (1 - p) ^ (k + 1) =
        2 * (1 - p) * (((k + 1 : ℕ) : ℝ) * (1 - p) ^ k) := fun k => by
      push_cast; rw [pow_succ]; ring
    have htsum_shift :
        ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2 + (k + 1 : ℕ)) * (1 - p) ^ (k + 1) =
        ∑' k : ℕ, ((k : ℝ) ^ 2 + k) * (1 - p) ^ k := by
      rw [hbound.tsum_eq_zero_add]; simp
    have htsum_mul :
        ∑' k : ℕ, ((k : ℝ) ^ 2 + k) * (1 - p) ^ (k + 1) =
        (1 - p) * ∑' k : ℕ, ((k : ℝ) ^ 2 + k) * (1 - p) ^ k := by
      rw [← tsum_mul_left]; exact tsum_congr fun k => by rw [pow_succ]; ring
    have htsum_rhs :
        ∑' k : ℕ, 2 * (1 - p) * (((k + 1 : ℕ) : ℝ) * (1 - p) ^ k) = 2 * (1 - p) / p ^ 2 := by
      have hgeom : HasSum (fun k : ℕ => (1 - p) ^ k) p⁻¹ := by
        simpa [sub_sub_cancel] using hasSum_geometric_of_lt_one hq0 hq1
      have hkp1 : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (1 - p) ^ k) (1 / p ^ 2) := by
        have h := hsum_k.add hgeom
        have hv : (1 - p) / p ^ 2 + p⁻¹ = 1 / p ^ 2 := by
          have hpne : p ≠ 0 := hp0.ne'; field_simp; ring
        rw [hv] at h
        exact h.congr_fun fun k => by push_cast; ring
      rw [tsum_mul_left, hkp1.tsum_eq]; ring
    have hsub := hshift.tsum_sub hmul
    simp_rw [hdiff_eq] at hsub
    rw [htsum_shift, htsum_mul, htsum_rhs] at hsub
    have hS : ∑' k : ℕ, ((k : ℝ) ^ 2 + k) * (1 - p) ^ k = 2 * (1 - p) / p ^ 3 := by
      have hpne : p ≠ 0 := hp0.ne'
      have hlin : p * ∑' k : ℕ, ((k : ℝ) ^ 2 + k) * (1 - p) ^ k = 2 * (1 - p) / p ^ 2 := by
        linarith
      calc ∑' k : ℕ, ((k : ℝ) ^ 2 + k) * (1 - p) ^ k
          = (p * ∑' k : ℕ, ((k : ℝ) ^ 2 + k) * (1 - p) ^ k) / p := by field_simp
        _ = (2 * (1 - p) / p ^ 2) / p := by rw [hlin]
        _ = 2 * (1 - p) / p ^ 3 := by field_simp
    exact hS ▸ hbound.hasSum
  have hmean := geomPMF_mean hp0 hp1
  have hmean_shift : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * ((1 - p) ^ k * p)) p⁻¹ := by
    have := (hasSum_nat_add_iff' 1).mpr hmean
    simp only [Finset.sum_range_one, Nat.cast_zero, geomPMF_apply_zero, ENNReal.toReal_zero,
      mul_zero, sub_zero] at this
    exact this.congr_fun fun k => by rw [geomPMF_toReal_succ]
  have hcomb := (hA.mul_right p).add hmean_shift
  have hval : 2 * (1 - p) / p ^ 3 * p + p⁻¹ = (2 - p) / p ^ 2 := by
    have hpne : p ≠ 0 := hp0.ne'; field_simp; ring
  rw [hval] at hcomb
  refine hasSum_geom_shift ?_ (by simp)
  refine hcomb.congr_fun fun k => ?_
  rw [geomPMF_toReal_succ, Nat.cast_add, Nat.cast_one]; ring

private theorem two_zpow_neg_pos (k : ℕ) : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity

private theorem two_zpow_neg_le_one (k : ℕ) : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 :=
  zpow_le_one_of_nonpos₀ (by norm_num) (by omega)

/-- Distribution of the Morris clock running time `N = ∑_{k=1}^{M-1} τ_k` with independent
`τ_k ~ Geo(2^{-k})`. For `M ≤ 1`, the sum is empty and `N = 0` deterministically. -/
def clockTimeDist : ℕ → PMF ℕ
  | 0 => PMF.pure 0
  | 1 => PMF.pure 0
  | M + 2 =>
      (clockTimeDist (M + 1)).bind fun a =>
        (geomPMF ((2 : ℝ) ^ (-((M + 1 : ℕ) : ℤ)))
          (by positivity) (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))).map (a + ·)

@[simp]
theorem clockTimeDist_zero : clockTimeDist 0 = PMF.pure 0 := by rfl

@[simp]
theorem clockTimeDist_one : clockTimeDist 1 = PMF.pure 0 := by rfl

theorem clockTimeDist_succ_of_pos {M : ℕ} (hM : 1 ≤ M) :
    clockTimeDist (M + 1) =
      (clockTimeDist M).bind fun a =>
        (geomPMF ((2 : ℝ) ^ (-(M : ℤ)))
          (by positivity) (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))).map (a + ·) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  rfl

/-- Convolution helper: expectation of `f (X + Y)` under independent `p, q : PMF ℕ`. -/
private theorem hasSum_add_convolution {p q : PMF ℕ} {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {S : ℝ}
    (hS : HasSum (fun ab : ℕ × ℕ =>
      f (ab.1 + ab.2) * ((p ab.1).toReal * (q ab.2).toReal)) S) :
    HasSum (fun m : ℕ => f m * ((p.bind fun a => q.map (a + ·)) m).toReal) S := by
  have hSnn : 0 ≤ S := hS.nonneg fun ab =>
    mul_nonneg (hf _) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hstep_enn : ∀ m : ℕ,
      (p.bind fun a => q.map (a + ·)) m =
        ∑' ab : ℕ × ℕ, if ab.1 + ab.2 = m then p ab.1 * q ab.2 else 0 := fun m => by
    rw [PMF.bind_apply, tsum_prod' (f := fun ab : ℕ × ℕ =>
      if ab.1 + ab.2 = m then p ab.1 * q ab.2 else 0)]
    refine tsum_congr fun a => ?_
    rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun b => ?_
    by_cases h : a + b = m
    · simp [h]
    · simp [h, Ne.symm h]
  have htsum_enn :
      (∑' m : ℕ, ENNReal.ofReal (f m) * (p.bind fun a => q.map (a + ·)) m) = ENNReal.ofReal S := by
    calc (∑' m : ℕ, ENNReal.ofReal (f m) * (p.bind fun a => q.map (a + ·)) m)
        = ∑' m : ℕ, ENNReal.ofReal (f m) *
            ∑' ab : ℕ × ℕ, if ab.1 + ab.2 = m then p ab.1 * q ab.2 else 0 := by
          simp_rw [hstep_enn]
      _ = ∑' m : ℕ, ∑' ab : ℕ × ℕ,
            if ab.1 + ab.2 = m then ENNReal.ofReal (f m) * (p ab.1 * q ab.2) else 0 := by
          refine tsum_congr fun m => ?_
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun ab => by split_ifs <;> simp
      _ = ∑' ab : ℕ × ℕ, ∑' m : ℕ,
            if ab.1 + ab.2 = m then ENNReal.ofReal (f m) * (p ab.1 * q ab.2) else 0 :=
          tsum_comm
      _ = ∑' ab : ℕ × ℕ, ENNReal.ofReal (f (ab.1 + ab.2)) * (p ab.1 * q ab.2) := by
          refine tsum_congr fun ab => ?_
          rw [tsum_eq_single (ab.1 + ab.2) (fun m hm => by simp [Ne.symm hm])]; simp
      _ = ∑' ab : ℕ × ℕ,
            ENNReal.ofReal (f (ab.1 + ab.2) * ((p ab.1).toReal * (q ab.2).toReal)) := by
          refine tsum_congr fun ab => ?_
          rw [ENNReal.ofReal_mul (hf _), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (PMF.apply_ne_top p ab.1),
            ENNReal.ofReal_toReal (PMF.apply_ne_top q ab.2)]
      _ = ENNReal.ofReal S := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun ab =>
            mul_nonneg (hf _) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
            hS.summable, hS.tsum_eq]
  have hterm_eq : ∀ m : ℕ,
      ENNReal.ofReal (f m * ((p.bind fun a => q.map (a + ·)) m).toReal) =
        ENNReal.ofReal (f m) * (p.bind fun a => q.map (a + ·)) m := fun m => by
    rw [ENNReal.ofReal_mul (hf m), ENNReal.ofReal_toReal (PMF.apply_ne_top _ m)]
  have hne_top :
      (∑' m : ℕ, ENNReal.ofReal (f m * ((p.bind fun a => q.map (a + ·)) m).toReal)) ≠ ∞ := by
    simp_rw [hterm_eq]; rw [htsum_enn]; exact ENNReal.ofReal_ne_top
  have hsumm : Summable fun m : ℕ => f m * ((p.bind fun a => q.map (a + ·)) m).toReal :=
    (ENNReal.summable_toReal hne_top).congr fun m =>
      ENNReal.toReal_ofReal (mul_nonneg (hf m) ENNReal.toReal_nonneg)
  have hval : ∑' m : ℕ, f m * ((p.bind fun a => q.map (a + ·)) m).toReal = S := by
    have h1 := ENNReal.tsum_toReal_eq (f := fun m =>
      ENNReal.ofReal (f m * ((p.bind fun a => q.map (a + ·)) m).toReal))
      (fun _ => ENNReal.ofReal_ne_top)
    have h2 : ∑' m : ℕ, (ENNReal.ofReal (f m * ((p.bind fun a => q.map (a + ·)) m).toReal)).toReal =
        ∑' m : ℕ, f m * ((p.bind fun a => q.map (a + ·)) m).toReal :=
      tsum_congr fun m => ENNReal.toReal_ofReal (mul_nonneg (hf m) ENNReal.toReal_nonneg)
    rw [h2] at h1
    rw [← h1]; simp_rw [hterm_eq]; rw [htsum_enn, ENNReal.toReal_ofReal hSnn]
  exact hval ▸ hsumm.hasSum

theorem clockTimeDist_eq_zero_of_lt {M m : ℕ} (hm : m < M - 1) :
    clockTimeDist M m = 0 := by
  induction M generalizing m with
  | zero => omega
  | succ M ih =>
    rcases M with _ | M
    · omega
    · rw [clockTimeDist_succ_of_pos (by omega : 1 ≤ M + 1), PMF.bind_apply, tsum_eq_zero_iff]
      intro a
      by_cases ha : a < M
      · simp [ih (by omega : a < (M + 1) - 1)]
      · rw [PMF.map_apply, mul_eq_zero]; right
        rw [tsum_eq_zero_iff]; intro b
        split_ifs with h
        · rcases b with _ | b
          · exact geomPMF_apply_zero _ _ _
          · omega
        · rfl

theorem clockTimeDist_mgf {M : ℕ} (hM : 1 ≤ M) {s : ℝ}
    (hs : ∀ k ∈ Finset.Ico 1 M, (1 - (2 : ℝ) ^ (-(k : ℤ))) * Real.exp s < 1) :
    HasSum (fun m : ℕ => Real.exp (s * m) * (clockTimeDist M m).toReal)
      (∏ k ∈ Finset.Ico 1 M, (1 / (1 + (2 : ℝ) ^ k * (Real.exp (-s) - 1)))) := by
  induction M with
  | zero => omega
  | succ M ih =>
    rcases M with _ | M
    · simp only [Finset.Ico_self, Finset.prod_empty]
      have h0 := hasSum_single (0 : ℕ)
        (f := fun m : ℕ => Real.exp (s * m) * (PMF.pure 0 m).toReal)
        (fun m hm => by simp [PMF.pure_apply, hm])
      simpa [clockTimeDist_one, PMF.pure_apply] using h0
    · have hM1 : 1 ≤ M + 1 := by omega
      have hih := ih hM1 fun k hk => hs k (Finset.Ico_subset_Ico_right (by omega) hk)
      have hlast : (1 - (2 : ℝ) ^ (-((M + 1 : ℕ) : ℤ))) * Real.exp s < 1 :=
        hs (M + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      have hgeo := geomPMF_mgf (two_zpow_neg_pos (M + 1)) (two_zpow_neg_le_one (M + 1)) hlast
      have hinv : ((2 : ℝ) ^ (-((M + 1 : ℕ) : ℤ)))⁻¹ = (2 : ℝ) ^ (M + 1) := by
        rw [zpow_neg, zpow_natCast, inv_inv]
      rw [hinv] at hgeo
      have hprod_sum :
          HasSum (fun ab : ℕ × ℕ =>
            Real.exp (s * ((ab.1 + ab.2 : ℕ) : ℝ)) *
              ((clockTimeDist (M + 1) ab.1).toReal *
                (geomPMF ((2 : ℝ) ^ (-((M + 1 : ℕ) : ℤ)))
                  (two_zpow_neg_pos (M + 1)) (two_zpow_neg_le_one (M + 1)) ab.2).toReal))
            ((∏ k ∈ Finset.Ico 1 (M + 1), (1 / (1 + (2 : ℝ) ^ k * (Real.exp (-s) - 1)))) *
              (1 / (1 + (2 : ℝ) ^ (M + 1) * (Real.exp (-s) - 1)))) := by
        have hmul := hasSum_mul_nonneg
          (fun _ => mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)
          (fun _ => mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg) hih hgeo
        refine hmul.congr_fun fun ab => ?_
        rw [Nat.cast_add, mul_add, Real.exp_add]; ring
      rw [clockTimeDist_succ_of_pos hM1, Finset.prod_Ico_succ_top hM1]
      exact hasSum_add_convolution (fun _ => (Real.exp_pos _).le) hprod_sum

/-- Expected Morris clock running time `𝔼[N]`. -/
def clockTimeMean (M : ℕ) : ℝ :=
  ∑' m : ℕ, (m : ℝ) * (clockTimeDist M m).toReal

theorem clockTimeMean_def (M : ℕ) :
    clockTimeMean M = ∑' m : ℕ, (m : ℝ) * (clockTimeDist M m).toReal := by rfl

theorem clockTimeMean_hasSum {M : ℕ} (hM : 1 ≤ M) :
    HasSum (fun m : ℕ => (m : ℝ) * (clockTimeDist M m).toReal) ((2 : ℝ) ^ M - 2) := by
  induction M with
  | zero => omega
  | succ M ih =>
    rcases M with _ | M
    · have h0 := hasSum_single (0 : ℕ)
        (f := fun m : ℕ => (m : ℝ) * (PMF.pure 0 m).toReal)
        (fun m hm => by simp [PMF.pure_apply, hm])
      have h0' : HasSum (fun m : ℕ => (m : ℝ) * (clockTimeDist 1 m).toReal) 0 := by
        simpa [clockTimeDist_one, PMF.pure_apply] using h0
      have hzero : (2 : ℝ) ^ 1 - 2 = 0 := by norm_num
      rwa [hzero]
    · have hM1 : 1 ≤ M + 1 := by omega
      have hih := ih hM1
      set p := (2 : ℝ) ^ (-((M + 1 : ℕ) : ℤ))
      set q := geomPMF p (two_zpow_neg_pos (M + 1)) (two_zpow_neg_le_one (M + 1))
      have hp_inv : p⁻¹ = (2 : ℝ) ^ (M + 1) := by
        simp only [p, zpow_neg, zpow_natCast, inv_inv]
      have hqmean : HasSum (fun b : ℕ => (b : ℝ) * (q b).toReal) ((2 : ℝ) ^ (M + 1)) := by
        rw [← hp_inv]; exact geomPMF_mean (two_zpow_neg_pos (M + 1)) (two_zpow_neg_le_one (M + 1))
      have hp1 : HasSum (fun a : ℕ => (clockTimeDist (M + 1) a).toReal) 1 := by
        rw [← pmf_tsum_toReal_eq_one (clockTimeDist (M + 1))]
        exact (pmf_summable_toReal _).hasSum
      have hq1 : HasSum (fun b : ℕ => (q b).toReal) 1 := by
        rw [← pmf_tsum_toReal_eq_one q]; exact (pmf_summable_toReal q).hasSum
      have h1 := hasSum_mul_nonneg
        (fun _ => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
        (fun _ => ENNReal.toReal_nonneg) hih hq1
      have h2 := hasSum_mul_nonneg
        (fun _ => ENNReal.toReal_nonneg)
        (fun _ => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) hp1 hqmean
      have hcomb := h1.add h2
      have hval : ((2 : ℝ) ^ (M + 1) - 2) * 1 + 1 * (2 : ℝ) ^ (M + 1) = (2 : ℝ) ^ (M + 2) - 2 := by
        rw [pow_succ]; ring
      rw [hval] at hcomb
      rw [clockTimeDist_succ_of_pos hM1]
      refine hasSum_add_convolution (fun n => Nat.cast_nonneg n) ?_
      exact hcomb.congr_fun fun ab => by rw [Nat.cast_add]; ring

theorem clockTimeMean_eq {M : ℕ} (hM : 1 ≤ M) :
    clockTimeMean M = (2 : ℝ) ^ M - 2 :=
  (clockTimeMean_hasSum hM).tsum_eq

private theorem clockTimeSecondMoment_hasSum {M : ℕ} (hM : 1 ≤ M) :
    ∃ S : ℝ, HasSum (fun m : ℕ => (m : ℝ) ^ 2 * (clockTimeDist M m).toReal) S ∧
      S ≤ ((2 : ℝ) ^ M - 2) ^ 2 + ((4 : ℝ) ^ M - 4) / 3 := by
  induction M with
  | zero => omega
  | succ M ih =>
    rcases M with _ | M
    · refine ⟨0, ?_, by norm_num⟩
      have h0 := hasSum_single (0 : ℕ)
        (f := fun m : ℕ => (m : ℝ) ^ 2 * (PMF.pure 0 m).toReal)
        (fun m hm => by simp [PMF.pure_apply, hm])
      simpa [clockTimeDist_one, PMF.pure_apply] using h0
    · have hM1 : 1 ≤ M + 1 := by omega
      obtain ⟨S, hS, hSle⟩ := ih hM1
      set p := (2 : ℝ) ^ (-((M + 1 : ℕ) : ℤ))
      set q := geomPMF p (two_zpow_neg_pos (M + 1)) (two_zpow_neg_le_one (M + 1))
      have hp_inv : p⁻¹ = (2 : ℝ) ^ (M + 1) := by
        simp only [p, zpow_neg, zpow_natCast, inv_inv]
      have hp1 : HasSum (fun a : ℕ => (clockTimeDist (M + 1) a).toReal) 1 := by
        rw [← pmf_tsum_toReal_eq_one (clockTimeDist (M + 1))]
        exact (pmf_summable_toReal _).hasSum
      have hq1 : HasSum (fun b : ℕ => (q b).toReal) 1 := by
        rw [← pmf_tsum_toReal_eq_one q]; exact (pmf_summable_toReal q).hasSum
      have hAmean := clockTimeMean_hasSum hM1
      have hBmean : HasSum (fun b : ℕ => (b : ℝ) * (q b).toReal) ((2 : ℝ) ^ (M + 1)) := by
        rw [← hp_inv]; exact geomPMF_mean (two_zpow_neg_pos (M + 1)) (two_zpow_neg_le_one (M + 1))
      have hB2 := geomPMF_second_moment (two_zpow_neg_pos (M + 1)) (two_zpow_neg_le_one (M + 1))
      have h1 := hasSum_mul_nonneg
        (fun _ => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)
        (fun _ => ENNReal.toReal_nonneg) hS hq1
      have h2 := (hasSum_mul_nonneg
        (fun _ => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
        (fun _ => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) hAmean hBmean).mul_left 2
      have h3 := hasSum_mul_nonneg
        (fun _ => ENNReal.toReal_nonneg)
        (fun _ => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg) hp1 hB2
      have hcomb := (h1.add h2).add h3
      refine ⟨S * 1 + 2 * (((2 : ℝ) ^ (M + 1) - 2) * (2 : ℝ) ^ (M + 1)) +
          1 * ((2 - p) / p ^ 2), ?_, ?_⟩
      · rw [clockTimeDist_succ_of_pos hM1]
        refine hasSum_add_convolution (fun _ => sq_nonneg _) ?_
        exact hcomb.congr_fun fun ab => by rw [Nat.cast_add]; ring
      · have hB2_le : (2 - p) / p ^ 2 ≤ 2 * ((2 : ℝ) ^ (M + 1)) ^ 2 := by
          have hp_pos : 0 < p := two_zpow_neg_pos (M + 1)
          have hinv2 : (p ^ 2)⁻¹ = ((2 : ℝ) ^ (M + 1)) ^ 2 := by rw [← inv_pow, hp_inv]
          rw [div_eq_mul_inv, hinv2]; nlinarith [sq_nonneg ((2 : ℝ) ^ (M + 1))]
        have h4 : (4 : ℝ) ^ (M + 1) = ((2 : ℝ) ^ (M + 1)) ^ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
        have h4s : (4 : ℝ) ^ (M + 2) = 4 * (4 : ℝ) ^ (M + 1) := by rw [pow_succ]; ring
        have h2s : (2 : ℝ) ^ (M + 2) = 2 * (2 : ℝ) ^ (M + 1) := by rw [pow_succ]; ring
        rw [h2s, h4s]; nlinarith [h4]

theorem clockTimeSecondMoment_le {M : ℕ} (hM : 2 ≤ M) :
    Summable (fun m : ℕ => (m : ℝ) ^ 2 * (clockTimeDist M m).toReal) ∧
      ∑' m : ℕ, (m : ℝ) ^ 2 * (clockTimeDist M m).toReal ≤ 2 * (clockTimeMean M) ^ 2 := by
  obtain ⟨S, hS, hSle⟩ := clockTimeSecondMoment_hasSum (by omega : 1 ≤ M)
  refine ⟨hS.summable, ?_⟩
  rw [hS.tsum_eq, clockTimeMean_eq (by omega : 1 ≤ M)]
  have h2ge : (4 : ℝ) ≤ (2 : ℝ) ^ M := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hM
  have h4eq : (4 : ℝ) ^ M = ((2 : ℝ) ^ M) ^ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have hvar : ((4 : ℝ) ^ M - 4) / 3 ≤ ((2 : ℝ) ^ M - 2) ^ 2 := by rw [h4eq]; nlinarith
  linarith

/-- Expected base-2 logarithm `𝔼[log₂ N]` of the Morris clock running time. -/
def clockTimeLogMean (M : ℕ) : ℝ :=
  ∑' m : ℕ, Real.logb 2 m * (clockTimeDist M m).toReal

theorem clockTimeLogMean_def (M : ℕ) :
    clockTimeLogMean M = ∑' m : ℕ, Real.logb 2 m * (clockTimeDist M m).toReal := by rfl

private theorem logb_two_le_id (m : ℕ) : Real.logb 2 (m : ℝ) ≤ (m : ℝ) := by
  rcases m with _ | m
  · simp
  · have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_pos : 0 < Real.log 2 := by linarith
    rw [Real.logb, div_le_iff₀ hlog2_pos]
    have hdiv : Real.log (((m + 1 : ℕ) : ℝ) / 2) ≤ ((m + 1 : ℕ) : ℝ) / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hm.ne' (by norm_num)] at hdiv
    nlinarith [Real.log_two_lt_d9]

theorem clockTimeLogMean_summable {M : ℕ} (hM : 1 ≤ M) :
    Summable (fun m : ℕ => Real.logb 2 m * (clockTimeDist M m).toReal) := by
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) (clockTimeMean_hasSum hM).summable
  · rcases m with _ | m
    · simp
    · exact mul_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast Nat.succ_pos m))
        ENNReal.toReal_nonneg
  · exact mul_le_mul_of_nonneg_right (logb_two_le_id m) ENNReal.toReal_nonneg

theorem clockTimeLogMean_nonneg {M : ℕ} : 0 ≤ clockTimeLogMean M := by
  refine tsum_nonneg fun m => ?_
  rcases m with _ | m
  · simp
  · exact mul_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast Nat.succ_pos m))
      ENNReal.toReal_nonneg

theorem clockTimeLogMean_le {M : ℕ} (hM : 2 ≤ M) : clockTimeLogMean M ≤ (M : ℝ) := by
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hterm : ∀ m : ℕ, Real.logb 2 m * (clockTimeDist M m).toReal ≤
      ((M : ℝ) + ((m : ℝ) / (2 : ℝ) ^ M - 1) / Real.log 2) * (clockTimeDist M m).toReal := by
    intro m
    rcases m with _ | m
    · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
    · refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have h1 : Real.logb 2 ((m + 1 : ℕ) : ℝ) =
          (M : ℝ) + Real.log (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) / Real.log 2 := by
        rw [Real.logb, Real.log_div hm_pos.ne' h2M_pos.ne', Real.log_pow]; field_simp; ring
      rw [h1]; gcongr
      exact Real.log_le_sub_one_of_pos (div_pos hm_pos h2M_pos)
  have hs1 : Summable (fun m : ℕ => ((M : ℝ) - 1 / Real.log 2) * (clockTimeDist M m).toReal) :=
    (pmf_summable_toReal _).mul_left _
  have hs2 : Summable (fun m : ℕ =>
      (1 / ((2 : ℝ) ^ M * Real.log 2)) * ((m : ℝ) * (clockTimeDist M m).toReal)) :=
    (clockTimeMean_hasSum (by omega)).summable.mul_left _
  have hdom : Summable (fun m : ℕ =>
      ((M : ℝ) + ((m : ℝ) / (2 : ℝ) ^ M - 1) / Real.log 2) * (clockTimeDist M m).toReal) :=
    (hs1.add hs2).congr fun m => by ring
  have htsum := (clockTimeLogMean_summable (by omega)).tsum_le_tsum hterm hdom
  rw [clockTimeLogMean_def]
  refine htsum.trans ?_
  have hrw : ∑' m : ℕ, ((M : ℝ) + ((m : ℝ) / (2 : ℝ) ^ M - 1) / Real.log 2) *
      (clockTimeDist M m).toReal =
      ((M : ℝ) - 1 / Real.log 2) * (∑' m : ℕ, (clockTimeDist M m).toReal) +
      (1 / ((2 : ℝ) ^ M * Real.log 2)) * (∑' m : ℕ, (m : ℝ) * (clockTimeDist M m).toReal) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_add hs2]
    exact tsum_congr fun m => by ring
  rw [hrw, pmf_tsum_toReal_eq_one, ← clockTimeMean_def, clockTimeMean_eq (by omega)]
  have hsub : ((2 : ℝ) ^ M - 2) / ((2 : ℝ) ^ M * Real.log 2) ≤ 1 / Real.log 2 := by
    rw [div_le_div_iff₀ (mul_pos h2M_pos hlog2_pos) hlog2_pos]; nlinarith
  calc ((M : ℝ) - 1 / Real.log 2) * 1 + 1 / ((2 : ℝ) ^ M * Real.log 2) * ((2 : ℝ) ^ M - 2)
      = (M : ℝ) - 1 / Real.log 2 + ((2 : ℝ) ^ M - 2) / ((2 : ℝ) ^ M * Real.log 2) := by ring
    _ ≤ (M : ℝ) := by linarith

end GeomAndClock

end Papers.arxiv_2406_06312

end
