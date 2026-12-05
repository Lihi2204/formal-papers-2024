module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. L. S. Prakasa Rao, "Nonparametric
   estimation of linear multiplier for processes driven by a bifractional Brownian motion",
   arXiv:2406.07889, https://arxiv.org/abs/2406.07889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by or affiliation with the original authors is implied. See
   Papers/arxiv-2406.07889/README.md.
-/

public import Papers.arxiv_2406_07889.ErrataConsistency

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.AtTopBotIxx
import Papers.arxiv_2406_07889.AlternateEstimator
import Papers.arxiv_2406_07889.KernelBasics
import Papers.arxiv_2406_07889.LinearSDE
import Papers.arxiv_2406_07889.MultiplierSmoothness

/-!
# Counterexamples for the Alternative Multiplier Estimator

Formal counterexamples on canonical bifractional Brownian motion and Duhamel SDE carriers
establishing three statement discrepancies in the construction and convergence-rate analysis of
the alternative multiplier estimator `altKernelEstimator` for known positive initial state
`x₀ > 0`:

1. Positive-probability non-nestedness of the unrepaired lower-barrier family
   `A_t = {ω | ∀ s ∈ [0, t], (1 / 2) x₀ exp(-L t) ≤ X_s(ω)}` on the canonical
   `(ℝ≥0 → ℝ)` bifractional Brownian SDE solution (`H = 3 / 4, K = 1`, `x₀ = 2`,
   `L = 1`, `θ ≡ 0`) when the barrier exponent uses `-L t` rather than `-L s`.
2. Divergence to `+∞` as `ε → 0⁺` of the rescaled uniform interior mean-squared error over
   `IsInHolderThetaClass 1 (1 / 2) 1 1` on `[1 / 2, 3 / 2] ⊂ (0, 2)` under the unscaled bandwidth
   `φ_wrong(ε) = ε^{1 / (ρ - H K)}` and rate exponent `min(4, 2 ρ / (ρ - H K))` (`ρ = 3 / 2`).
3. Uniform lower bound `1 / 8 ≤ E[(θ̃_0 - θ(0))²]` at the boundary endpoint `t = 0` for the
   constant multiplier `θ ≡ 1` and `boxcarKernel` across all noise amplitudes `ε : ℝ` and all
   bandwidths `φ ∈ (0, 2)`, refuting boundary consistency on `[a, b] ⊂ [0, T]` when `a = 0`.

## Main declarations

* `Papers.«arxiv-2406.07889».unrepairedAltGoodEvent`,
  `Papers.«arxiv-2406.07889».exists_measure_pos_unrepairedAltGoodEvent_diff`, and
  `Papers.«arxiv-2406.07889».not_nested_unrepaired_altGoodEvent`: the unrepaired constant-in-`s`
  lower-barrier event and a strictly positive-probability canonical SDE counterexample to
  nestedness `A_2 ⊆ A_1`.
* `Papers.«arxiv-2406.07889».tendsto_altKernelEstimator_wrong_bandwidth_rate_atTop` and
  `Papers.«arxiv-2406.07889».limsup_altKernelEstimator_wrong_bandwidth_rate_eq_top`: divergence of
  the rescaled uniform interior MSE to `+∞` (and `limsup = ⊤` in `EReal`) under the unscaled
  bandwidth `φ_wrong(ε) = ε^{1 / (3 / 2 - H K)}`.
* `Papers.«arxiv-2406.07889».altKernelEstimator_endpoint_zero_mse_ge` and
  `Papers.«arxiv-2406.07889».not_tendsto_altKernelEstimator_endpoint_zero_mse`: uniform boundary
  inconsistency `E[(θ̃_0 - θ(0))²] ≥ 1 / 8` at `t = 0` for every bandwidth schedule eventually in
  `(0, 2)`.

## Source correspondence

* `main.tex` (arXiv:2406.07889v1), Section 6 (pp. 10–11) and
  Theorem 6.1 (equation (6.8), p. 11).

## Formalization notes

* Section 6 defines `A_t = {ω | inf_{0 ≤ s ≤ t} X_s(ω) ≥ (1 / 2) x₀ exp(-L t)}`; because the
  barrier `(1 / 2) x₀ exp(-L t)` decreases with `t`, `A_t` is not nested even on canonical SDE
  paths (`exists_measure_pos_unrepairedAltGoodEvent_diff`, `not_nested_unrepaired_altGoodEvent`),
  whereas replacing `-L t` by `-L s` inside the infimum restores `A_t ⊆ A_s` for `s ≤ t`.
* Section 6 omits `φ_ε^{-2}` in the stochastic variance bound `D₃`, choosing
  `φ_ε = ε^{1 / (ρ - H K)}` and claiming `limsup < ∞` at rate `min(4, 2 ρ / (ρ - H K))` in
  Theorem 6.1; `tendsto_altKernelEstimator_wrong_bandwidth_rate_atTop` and
  `limsup_altKernelEstimator_wrong_bandwidth_rate_eq_top` show that the rescaled uniform MSE
  diverges to `+∞` for every `0 < H < 1`, `0 < K ≤ 1` with `1 / 2 < H * K`.
* Theorem 6.1 states `[a, b] ⊂ [0, T]` rather than `[a, b] ⊂ (0, T)`; at `t = 0`, kernel boundary
  truncation halves the drift integral for any symmetric normalized kernel, so
  `altKernelEstimator_endpoint_zero_mse_ge` gives `E[(θ̃_0 - θ(0))²] ≥ 1 / 8` for all `φ ∈ (0, 2)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2406_07889

/-! ### 1. Shared smoothness, Gaussian tail, and Wiener variance helpers -/

private lemma isInHolderThetaClass_const {c : ℝ} (hc : |c| ≤ 1) :
    IsInHolderThetaClass 1 (1 / 2) 1 1 (fun _ : ℝ ↦ c) := by
  rw [isInHolderThetaClass_iff]
  refine ⟨fun _ ↦ hc, fun j hj ↦ ?_, fun x y ↦ ?_⟩
  · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    rw [iteratedDeriv_zero]
    exact differentiable_const c
  · have hd1 : iteratedDeriv 1 (fun _ : ℝ ↦ c) = fun _ ↦ 0 := by ext; simp
    rw [hd1]
    simpa using Real.rpow_nonneg (abs_nonneg (x - y)) (1 / 2 : ℝ)

private lemma gaussianReal_Ioo_pos {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < gaussianReal 0 v (Ioo a b) := by
  rw [gaussianReal_apply 0 hv, lintegral_pos_iff_support (measurable_gaussianPDF 0 v)]
  have hsupp : Function.support (gaussianPDF 0 v) = univ := by
    ext x
    simp [gaussianPDF_def, gaussianPDFReal_pos 0 v x hv]
  rw [hsupp, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

private lemma gaussianReal_std_real_Ioi_one_pos :
    0 < (gaussianReal 0 1).real (Ioi (1 : ℝ)) := by
  have hpos_ioi : 0 < gaussianReal 0 1 (Ioi (1 : ℝ)) :=
    lt_of_lt_of_le (gaussianReal_Ioo_pos one_ne_zero (by norm_num : (1 : ℝ) < 2))
      (measure_mono Ioo_subset_Ioi_self)
  exact ENNReal.toReal_pos hpos_ioi.ne' (measure_ne_top _ _)

private lemma measureReal_gt_sqrt_var_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {v : ℝ≥0} (hlaw : HasLaw Z (gaussianReal 0 v) P) (hv : 0 < (v : ℝ)) :
    P.real {ω | Real.sqrt (v : ℝ) < Z ω} = (gaussianReal 0 1).real (Ioi (1 : ℝ)) := by
  let s : ℝ := Real.sqrt (v : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hv
  have hs_sq : s ^ 2 = (v : ℝ) := Real.sq_sqrt hv.le
  have hscaled := gaussianReal_const_mul hlaw s⁻¹
  have hv_one : NNReal.mk (s⁻¹ ^ 2) (sq_nonneg _) * v = 1 := by
    ext
    rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, inv_pow, hs_sq, inv_mul_cancel₀ hv.ne']
  rw [mul_zero, hv_one] at hscaled
  have hset : {ω | s < Z ω} = (fun ω ↦ s⁻¹ * Z ω) ⁻¹' Ioi (1 : ℝ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_Ioi]
    exact ⟨fun h ↦ by rwa [lt_inv_mul_iff₀ hs_pos, mul_one],
      fun h ↦ by rwa [lt_inv_mul_iff₀ hs_pos, mul_one] at h⟩
  rw [measureReal_def, measureReal_def, hset,
    ← Measure.map_apply_of_aemeasurable hscaled.aemeasurable measurableSet_Ioi, hscaled.map_eq]

/-! ### 2. Non-nestedness of the unrepaired lower-barrier event -/

/-- The unrepaired lower-barrier event
`{ω | ∀ s ∈ [0, t], (1 / 2) x₀ exp(-L t) ≤ X_s(ω)}` with fixed endpoint exponent `-L t`. -/
def unrepairedAltGoodEvent {Ω : Type*} (x₀ L t : ℝ) (X : ℝ → Ω → ℝ) : Set Ω :=
  {ω | ∀ s ∈ Icc (0 : ℝ) t, (1 / 2 : ℝ) * x₀ * Real.exp (-L * t) ≤ X s ω}

/-- Definitional unfolding of `unrepairedAltGoodEvent`. -/
theorem unrepairedAltGoodEvent_def {Ω : Type*} (x₀ L t : ℝ) (X : ℝ → Ω → ℝ) :
    unrepairedAltGoodEvent x₀ L t X =
      {ω | ∀ s ∈ Icc (0 : ℝ) t, (1 / 2 : ℝ) * x₀ * Real.exp (-L * t) ≤ X s ω} := by
  rfl

/-- Membership characterization for `unrepairedAltGoodEvent`. -/
@[simp, grind =]
theorem mem_unrepairedAltGoodEvent_iff {Ω : Type*} {x₀ L t : ℝ} {X : ℝ → Ω → ℝ} {ω : Ω} :
    ω ∈ unrepairedAltGoodEvent x₀ L t X ↔
      ∀ s ∈ Icc (0 : ℝ) t, (1 / 2 : ℝ) * x₀ * Real.exp (-L * t) ≤ X s ω := by
  rfl

private lemma two_rpow_three_halves : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * √2 := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

private noncomputable def bifbmRegressNum (s : ℝ) : ℝ :=
  2 * bifbmCov (3 / 4) 1 s.toNNReal 1 - bifbmCov (3 / 4) 1 s.toNNReal 2

private lemma continuous_bifbmCov_three_quarters_left (t : ℝ≥0) :
    Continuous (fun s : ℝ ↦ bifbmCov (3 / 4) 1 s.toNNReal t) := by
  simp only [bifbmCov_def]
  refine continuous_const.mul ?_
  have hpow : Continuous (fun s : ℝ ↦
      ((s.toNNReal : ℝ) ^ (2 * (3 / 4 : ℝ)) + (t : ℝ) ^ (2 * (3 / 4 : ℝ))) ^ (1 : ℝ)) :=
    (((NNReal.continuous_coe.comp continuous_real_toNNReal).rpow_const
      fun _ ↦ Or.inr (by norm_num)).add continuous_const).rpow_const
      fun _ ↦ Or.inr (by norm_num)
  have habs : Continuous (fun s : ℝ ↦ |(t : ℝ) - (s.toNNReal : ℝ)| ^ (2 * (3 / 4 : ℝ) * 1)) :=
    (continuous_const.sub (NNReal.continuous_coe.comp continuous_real_toNNReal)).abs.rpow_const
      fun _ ↦ Or.inr (by norm_num)
  exact hpow.sub habs

private lemma bifbmRegressNum_continuous : Continuous bifbmRegressNum :=
  (continuous_const.mul (continuous_bifbmCov_three_quarters_left 1)).sub
    (continuous_bifbmCov_three_quarters_left 2)

private lemma bifbmRegressNum_eq_on_Icc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) :
    bifbmRegressNum s =
      (1 / 2 : ℝ) * s ^ (3 / 2 : ℝ) + (1 / 2 : ℝ) * (2 - s) ^ (3 / 2 : ℝ) -
        |1 - s| ^ (3 / 2 : ℝ) + (1 - √2) := by
  rw [bifbmRegressNum, bifbmCov_apply, bifbmCov_apply, Real.coe_toNNReal s hs.1,
    NNReal.coe_one, NNReal.coe_ofNat]
  norm_num only
  simp only [Real.rpow_one]
  rw [abs_of_nonneg (sub_nonneg.mpr hs.2), two_rpow_three_halves]
  ring

private lemma bifbmRegressNum_symm {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) :
    bifbmRegressNum (2 - s) = bifbmRegressNum s := by
  have hs' : 2 - s ∈ Icc (0 : ℝ) 2 := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
  rw [bifbmRegressNum_eq_on_Icc hs, bifbmRegressNum_eq_on_Icc hs']
  have habs : |1 - (2 - s)| = |1 - s| := by
    rw [show (1 : ℝ) - (2 - s) = -(1 - s) by ring, abs_neg]
  rw [habs]
  ring

private lemma bifbmRegressNum_one : bifbmRegressNum 1 = 2 - √2 := by
  rw [bifbmRegressNum_eq_on_Icc ⟨by norm_num, by norm_num⟩]
  norm_num
  ring

private lemma bifbmRegressNum_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) :
    0 ≤ bifbmRegressNum s ∧ bifbmRegressNum s ≤ 2 - √2 := by
  let g_aux : ℝ → ℝ := fun r ↦
    (1 / 2 : ℝ) * r ^ (3 / 2 : ℝ) + (1 / 2 : ℝ) * (2 - r) ^ (3 / 2 : ℝ) -
      (1 - r) ^ (3 / 2 : ℝ) + (1 - √2)
  have hg_cont : ContinuousOn g_aux (Icc 0 1) := by
    refine Continuous.continuousOn ?_
    exact (((continuous_const.mul (Real.continuous_rpow_const (by norm_num))).add
      (continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
        fun _ ↦ Or.inr (by norm_num)))).sub
      ((continuous_const.sub continuous_id).rpow_const
        fun _ ↦ Or.inr (by norm_num))).add continuous_const
  have hg_deriv : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt g_aux ((3 / 4 : ℝ) * (√r + 2 * √(1 - r) - √(2 - r))) r := by
    intro r hr
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ (3 / 2 : ℝ))
        ((1 / 2 : ℝ) * ((3 / 2 : ℝ) * r ^ ((3 / 2 : ℝ) - 1))) r :=
      (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inr (by norm_num)) (x := r)).const_mul
        (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (2 - x) ^ (3 / 2 : ℝ))
        ((1 / 2 : ℝ) * (((3 / 2 : ℝ) * (2 - r) ^ ((3 / 2 : ℝ) - 1)) * (-1))) r :=
      ((Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inr (by norm_num))
        (x := 2 - r)).comp r
        (((hasDerivAt_const r (2 : ℝ)).sub (hasDerivAt_id r)).congr_deriv (by ring))).const_mul
        (1 / 2 : ℝ)
    have h3 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (3 / 2 : ℝ))
        (((3 / 2 : ℝ) * (1 - r) ^ ((3 / 2 : ℝ) - 1)) * (-1)) r :=
      (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inr (by norm_num))
        (x := 1 - r)).comp r
        (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).congr_deriv (by ring))
    refine (((h1.add h2).sub h3).add_const (1 - √2)).congr_deriv ?_
    have hp1 : r ^ ((3 / 2 : ℝ) - 1) = √r := by
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    have hp2 : (2 - r) ^ ((3 / 2 : ℝ) - 1) = √(2 - r) := by
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    have hp3 : (1 - r) ^ ((3 / 2 : ℝ) - 1) = √(1 - r) := by
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    rw [hp1, hp2, hp3]
    ring
  have hg_mono : MonotoneOn g_aux (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hg_cont ?_ ?_
    · intro r hr
      rw [interior_Icc] at hr
      exact (hg_deriv r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(hg_deriv r hr).deriv]
      have hsqrt_le : √(2 - r) ≤ √r + 2 * √(1 - r) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [add_sq, mul_pow, Real.sq_sqrt hr.1.le, Real.sq_sqrt (sub_nonneg.mpr hr.2.le)]
        nlinarith [Real.sqrt_nonneg r, Real.sqrt_nonneg (1 - r), hr.2]
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr hsqrt_le)
  have hg0 : g_aux 0 = 0 := by
    dsimp only [g_aux]
    norm_num
    rw [two_rpow_three_halves]
    ring
  have hg1 : g_aux 1 = 2 - √2 := by
    dsimp only [g_aux]
    norm_num
    ring
  have hIcc01 {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
      0 ≤ bifbmRegressNum r ∧ bifbmRegressNum r ≤ 2 - √2 := by
    have hEq : bifbmRegressNum r = g_aux r := by
      rw [bifbmRegressNum_eq_on_Icc ⟨hr.1, hr.2.trans (by norm_num)⟩]
      dsimp only [g_aux]
      rw [abs_of_nonneg (sub_nonneg.mpr hr.2)]
    rw [hEq, ← hg0, ← hg1]
    exact ⟨hg_mono ⟨le_rfl, zero_le_one⟩ hr hr.1, hg_mono hr ⟨zero_le_one, le_rfl⟩ hr.2⟩
  rcases le_total s 1 with hs1 | hs1
  · exact hIcc01 ⟨hs.1, hs1⟩
  · rw [← bifbmRegressNum_symm hs]
    exact hIcc01 ⟨sub_nonneg.mpr hs.2, by linarith⟩

private lemma exists_dyadicGrid2_tendsto {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) :
    ∃ idx : ℕ → ℕ × ℕ,
      Tendsto (fun n ↦ dyadicNode 2 (idx n).1 (min (idx n).2 (2 ^ (idx n).1))) atTop (𝓝 s) := by
  let δ : ℕ → ℝ := fun n ↦ 2 * (2⁻¹ : ℝ) ^ n
  let k : ℕ → ℕ := fun n ↦ min (Nat.floor (s / δ n)) (2 ^ n)
  refine ⟨fun n ↦ (n, k n), ?_⟩
  have hδ_pos (n : ℕ) : 0 < δ n := by positivity
  have hk_eq (n : ℕ) : k n = Nat.floor (s / δ n) := by
    refine min_eq_left ?_
    have hdiv_le : s / δ n ≤ (2 : ℝ) ^ n := by
      rw [div_le_iff₀ (hδ_pos n)]
      calc s ≤ 2 := hs.2
        _ = (2 : ℝ) ^ n * δ n := by
            dsimp only [δ]
            rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
    exact_mod_cast (Nat.floor_le (div_nonneg hs.1 (hδ_pos n).le)).trans hdiv_le
  have hmin_eq (n : ℕ) : min (k n) (2 ^ n) = k n := min_eq_left (min_le_right _ _)
  have hnode_eq (n : ℕ) :
      dyadicNode 2 n (min (k n) (2 ^ n)) = (Nat.floor (s / δ n) : ℝ) * δ n := by
    rw [hmin_eq n, hk_eq n, dyadicNode_def]
    dsimp only [δ]
    rw [inv_pow]
    ring
  have hlo (n : ℕ) : s - δ n ≤ dyadicNode 2 n (min (k n) (2 ^ n)) := by
    rw [hnode_eq n]
    have hlt : s < ((Nat.floor (s / δ n) : ℝ) + 1) * δ n :=
      (div_lt_iff₀ (hδ_pos n)).mp (Nat.lt_floor_add_one _)
    linarith
  have hhi (n : ℕ) : dyadicNode 2 n (min (k n) (2 ^ n)) ≤ s := by
    rw [hnode_eq n]
    exact (le_div_iff₀ (hδ_pos n)).mp (Nat.floor_le (div_nonneg hs.1 (hδ_pos n).le))
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul (2 : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub hδ_tend) tendsto_const_nhds hlo hhi

/-- Positive-probability counterexample on the canonical path space `ℝ≥0 → ℝ` refuting
nestedness of `unrepairedAltGoodEvent`: for `H = 3 / 4`, `K = 1`, `θ ≡ 0`, `x₀ = 2`, and `L = 1`,
there exists `ε > 0` such that the genuine Duhamel SDE solution `X = linearBifbmSDESolution 2 ε θ W`
satisfies `0 < P (unrepairedAltGoodEvent 2 1 2 X \ unrepairedAltGoodEvent 2 1 1 X)`. -/
theorem exists_measure_pos_unrepairedAltGoodEvent_diff :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P)
      (W : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ) (θ : ℝ → ℝ) (ε : ℝ),
      0 < ε ∧
      IsBifractionalBrownianMotion (3 / 4) 1 W P ∧
      IsInHolderThetaClass 1 (1 / 2) 1 1 θ ∧
      IsLinearBifbmSDESolution 2 ε 2 θ W P (linearBifbmSDESolution 2 ε θ W) ∧
      0 < P (unrepairedAltGoodEvent 2 1 2 (linearBifbmSDESolution 2 ε θ W) \
        unrepairedAltGoodEvent 2 1 1 (linearBifbmSDESolution 2 ε θ W)) := by
  obtain ⟨P, hP, W, hW, hW_cont, _⟩ := exists_continuous_isBifractionalBrownianMotion
    (H := 3 / 4) (K := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl
  let θ : ℝ → ℝ := fun _ ↦ 0
  have hθ : IsInHolderThetaClass 1 (1 / 2) 1 1 θ := isInHolderThetaClass_const (by norm_num)
  let Ω := ℝ≥0 → ℝ
  let Y : Ω → ℝ := fun ω ↦ 2 * W 1 ω - W 2 ω
  let σY2 : ℝ := 4 - 2 * √2
  have hσY2_pos : 0 < σY2 := by
    dsimp only [σY2]
    nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  let c : ℝ → ℝ := fun s ↦ bifbmRegressNum s / σY2
  have hc1 : c 1 = 1 / 2 := by
    dsimp only [c, σY2]
    rw [bifbmRegressNum_one, div_eq_div_iff hσY2_pos.ne' two_ne_zero]
    ring
  have hc_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) : 0 ≤ c s ∧ c s ≤ 1 / 2 := by
    obtain ⟨hg0, hg1⟩ := bifbmRegressNum_bounds hs
    refine ⟨div_nonneg hg0 hσY2_pos.le, ?_⟩
    rw [div_le_iff₀ hσY2_pos]
    dsimp only [σY2]
    linarith
  let R_res : ℝ → Ω → ℝ := fun s ω ↦ W s.toNNReal ω - c s * Y ω
  let D := ℕ × ℕ
  let q : D → ℝ := fun p ↦ dyadicNode 2 p.1 (min p.2 (2 ^ p.1))
  have hq_mem (p : D) : q p ∈ Icc (0 : ℝ) 2 :=
    dyadicNode_mem_Icc (by norm_num) p.1 (min_le_right _ _)
  let X_u : Unit → Ω → ℝ := fun _ ↦ Y
  let X_r : D → Ω → ℝ := fun p ↦ R_res (q p)
  have hgp : IsGaussianProcess (Sum.elim X_u X_r) P := by
    refine hW.isGaussianProcess.of_isGaussianProcess fun u ↦ ?_
    rcases u with _ | p
    · refine ⟨{1, 2},
        { toFun x := 2 * x ⟨1, by simp⟩ - x ⟨2, by simp⟩
          map_add' x y := by simp; ring
          map_smul' r x := by simp; ring },
        fun ω ↦ by simp [X_u, Y]⟩
    · refine ⟨{1, 2, (q p).toNNReal},
        { toFun x := x ⟨(q p).toNNReal, by simp⟩ -
            c (q p) * (2 * x ⟨1, by simp⟩ - x ⟨2, by simp⟩)
          map_add' x y := by simp; ring
          map_smul' r x := by simp; ring },
        fun ω ↦ by simp [X_r, R_res, Y]⟩
  have hY_gauss : HasGaussianLaw Y P := hgp.hasGaussianLaw_eval (Sum.inl ())
  have hY_memLp : MemLp Y 2 P := hY_gauss.memLp_two
  have hY_mean : ∫ ω, Y ω ∂P = 0 := by
    dsimp only [Y]
    rw [integral_sub ((hW.integrable_eval 1).const_mul 2) (hW.integrable_eval 2),
      integral_const_mul, hW.integral_eval, hW.integral_eval]
    ring
  have hW11 : bifbmCov (3 / 4) 1 1 1 = 1 := by
    rw [bifbmCov_self (by norm_num) one_ne_zero 1, NNReal.coe_one, Real.one_rpow]
  have hW22 : bifbmCov (3 / 4) 1 2 2 = 2 * √2 := by
    rw [bifbmCov_self (by norm_num) one_ne_zero 2, NNReal.coe_ofNat,
      show 2 * (3 / 4 : ℝ) * 1 = 3 / 2 by norm_num, two_rpow_three_halves]
  have hW12 : bifbmCov (3 / 4) 1 1 2 = √2 := by
    rw [bifbmCov_apply, NNReal.coe_one, NNReal.coe_ofNat]
    norm_num only
    rw [Real.rpow_one, two_rpow_three_halves]
    ring
  have hY_var : Var[Y; P] = σY2 := by
    rw [← covariance_self hY_gauss.aemeasurable]
    have hY_cov : cov[Y, Y; P] =
        4 * cov[W 1, W 1; P] - 4 * cov[W 1, W 2; P] + cov[W 2, W 2; P] := by
      have h1 : cov[Y, W 1; P] = 2 * cov[W 1, W 1; P] - cov[W 2, W 1; P] := by
        rw [show Y = (fun ω ↦ 2 * W 1 ω) - W 2 from rfl,
          covariance_sub_left ((hW.memLp_two_eval 1).const_mul 2) (hW.memLp_two_eval 2)
            (hW.memLp_two_eval 1), covariance_const_mul_left]
      have h2 : cov[Y, W 2; P] = 2 * cov[W 1, W 2; P] - cov[W 2, W 2; P] := by
        rw [show Y = (fun ω ↦ 2 * W 1 ω) - W 2 from rfl,
          covariance_sub_left ((hW.memLp_two_eval 1).const_mul 2) (hW.memLp_two_eval 2)
            (hW.memLp_two_eval 2), covariance_const_mul_left]
      have h3 : cov[Y, Y; P] = 2 * cov[Y, W 1; P] - cov[Y, W 2; P] := by
        nth_rw 1 [show Y = (fun ω ↦ 2 * W 1 ω) - W 2 from rfl]
        rw [covariance_sub_left ((hW.memLp_two_eval 1).const_mul 2) (hW.memLp_two_eval 2)
            hY_memLp, covariance_const_mul_left, covariance_comm (W 1) Y, covariance_comm (W 2) Y]
      rw [h3, h1, h2, covariance_comm (W 2) (W 1)]
      ring
    rw [hY_cov, hW.covariance_eval 1 1, hW.covariance_eval 1 2, hW.covariance_eval 2 2,
      hW11, hW12, hW22]
    dsimp only [σY2]
    ring
  have hcov_Y_W (s : ℝ) : cov[Y, W s.toNNReal; P] = bifbmRegressNum s := by
    rw [show Y = (fun ω ↦ 2 * W 1 ω) - W 2 from rfl,
      covariance_sub_left ((hW.memLp_two_eval 1).const_mul 2) (hW.memLp_two_eval 2)
        (hW.memLp_two_eval s.toNNReal), covariance_const_mul_left,
      hW.covariance_eval 1 s.toNNReal, hW.covariance_eval 2 s.toNNReal,
      bifbmCov_symm _ _ 1, bifbmCov_symm _ _ 2]
    rfl
  have hcov_Y_R (s : ℝ) : cov[Y, R_res s; P] = 0 := by
    rw [show R_res s = W s.toNNReal - (fun ω ↦ c s * Y ω) from rfl,
      covariance_sub_right hY_memLp (hW.memLp_two_eval s.toNNReal) (hY_memLp.const_mul _),
      covariance_const_mul_right, hcov_Y_W s, covariance_self hY_gauss.aemeasurable, hY_var]
    dsimp only [c]
    rw [div_mul_cancel₀ _ hσY2_pos.ne', sub_self]
  have h_indep : IndepFun (fun ω (_ : Unit) ↦ Y ω) (fun ω (p : D) ↦ R_res (q p) ω) P :=
    hgp.indepFun_of_covariance_eq_zero
      (fun _ ↦ hY_gauss.aemeasurable)
      (fun p ↦ (hW.aemeasurable (q p).toNNReal).sub (hY_gauss.aemeasurable.const_mul _))
      (fun _ p ↦ hcov_Y_R (q p))
  have hY_law : HasLaw Y (gaussianReal 0 σY2.toNNReal) P :=
    ⟨hY_gauss.aemeasurable, by rw [hY_gauss.map_eq_gaussianReal, hY_mean, hY_var]⟩
  have hσY2_nn_ne : σY2.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hσY2_pos).ne'
  let M_W : Ω → ℝ := fun ω ↦ sSup ((fun u : ℝ≥0 ↦ |W u ω|) '' Icc 0 2)
  have hMW_int : Integrable (fun ω ↦ M_W ω ^ 2) P :=
    hW.integrable_sSup_abs_Icc_sq (by norm_num) (by norm_num) le_rfl (by norm_num) 2
  let C_M : ℝ := max 1 (∫ ω, M_W ω ^ 2 ∂P)
  have hCM_ge : 1 ≤ C_M := le_max_left 1 _
  have hCM_pos : 0 < C_M := lt_of_lt_of_le zero_lt_one hCM_ge
  let B_W : ℝ := 2 * √C_M
  have hBW_pos : 0 < B_W := by positivity
  have hBW_sq : B_W ^ 2 = 4 * C_M := by
    dsimp only [B_W]
    rw [mul_pow, Real.sq_sqrt hCM_pos.le]
    norm_num
  let M : ℝ := (5 / 2 : ℝ) * B_W
  have hM_pos : 0 < M := by positivity
  have hR_le_M (ω : Ω) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) :
      |R_res s ω| ≤ (5 / 2 : ℝ) * M_W ω := by
    have hbdd : BddAbove ((fun u : ℝ≥0 ↦ |W u ω|) '' Icc 0 2) :=
      (isCompact_Icc.image_of_continuousOn (hW_cont ω).abs.continuousOn).bddAbove
    have hW1 : |W 1 ω| ≤ M_W ω :=
      le_csSup hbdd ⟨1, ⟨zero_le_one, by norm_num⟩, rfl⟩
    have hW2 : |W 2 ω| ≤ M_W ω :=
      le_csSup hbdd ⟨2, ⟨bot_le, le_rfl⟩, rfl⟩
    have hWs : |W s.toNNReal ω| ≤ M_W ω :=
      le_csSup hbdd ⟨s.toNNReal, ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩, rfl⟩
    have hY_le : |Y ω| ≤ 3 * M_W ω := by
      dsimp only [Y]
      calc |2 * W 1 ω - W 2 ω| ≤ |2 * W 1 ω| + |W 2 ω| := abs_sub _ _
        _ = 2 * |W 1 ω| + |W 2 ω| := by rw [abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * M_W ω + M_W ω := add_le_add (mul_le_mul_of_nonneg_left hW1 two_pos.le) hW2
        _ = 3 * M_W ω := by ring
    obtain ⟨hc0, hc_half⟩ := hc_bounds hs
    dsimp only [R_res]
    calc |W s.toNNReal ω - c s * Y ω| ≤ |W s.toNNReal ω| + |c s * Y ω| := abs_sub _ _
      _ = |W s.toNNReal ω| + c s * |Y ω| := by rw [abs_mul, abs_of_nonneg hc0]
      _ ≤ M_W ω + (1 / 2 : ℝ) * (3 * M_W ω) :=
          add_le_add hWs (mul_le_mul hc_half hY_le (abs_nonneg _) (by norm_num))
      _ = (5 / 2 : ℝ) * M_W ω := by ring
  let a : ℝ := 2 - Real.exp (-1)
  let b : ℝ := 2 - Real.exp (-2)
  have ha_pos : 0 < a := by
    have : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    dsimp only [a]
    linarith
  have ha_lt_b : a < b := by
    have : Real.exp (-2 : ℝ) < Real.exp (-1 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
    dsimp only [a, b]
    linarith
  let ε : ℝ := (b - a) / (6 * M)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr ha_lt_b) (by positivity)
  have h6εM : 6 * ε * M = b - a := by
    dsimp only [ε]
    field_simp [hM_pos.ne']
  let l : ℝ := 2 * (-a / ε - 3 * M)
  let u : ℝ := 2 * (-a / ε - 2 * M)
  have hl_lt_u : l < u := by
    dsimp only [l, u]
    linarith
  let S₁ : Set (Unit → ℝ) := Set.univ.pi fun _ ↦ Ioo l u
  let S₂ : Set (D → ℝ) := Set.univ.pi fun _ ↦ Icc (-M) M
  let E₁ : Set Ω := (fun ω (_ : Unit) ↦ Y ω) ⁻¹' S₁
  let E₂ : Set Ω := (fun ω (p : D) ↦ R_res (q p) ω) ⁻¹' S₂
  have hS₁_meas : MeasurableSet S₁ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hS₂_meas : MeasurableSet S₂ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hE₁_eq : E₁ = Y ⁻¹' Ioo l u := by
    ext ω
    simp [E₁, S₁]
  have hE₁_pos : 0 < P E₁ := by
    rw [hE₁_eq, ← Measure.map_apply_of_aemeasurable hY_law.aemeasurable measurableSet_Ioo,
      hY_law.map_eq]
    exact gaussianReal_Ioo_pos hσY2_nn_ne hl_lt_u
  have hE₂_pos : 0 < P E₂ := by
    have hsub_compl : E₂ᶜ ⊆ {ω : Ω | B_W ^ 2 ≤ M_W ω ^ 2} := by
      intro ω hω
      simp only [E₂, S₂, Set.mem_compl_iff, mem_preimage, Set.mem_univ_pi,
        not_forall] at hω
      obtain ⟨p, hp⟩ := hω
      have hgt : M < |R_res (q p) ω| := by
        by_contra hle
        exact hp (abs_le.mp (not_lt.mp hle))
      have hBW_lt : B_W < M_W ω := by
        have hle := hR_le_M ω (hq_mem p)
        dsimp only [M] at hgt
        linarith
      exact pow_le_pow_left₀ hBW_pos.le hBW_lt.le 2
    have hmarkov : B_W ^ 2 * P.real {ω : Ω | B_W ^ 2 ≤ M_W ω ^ 2} ≤ ∫ ω, M_W ω ^ 2 ∂P :=
      mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω ↦ sq_nonneg (M_W ω)) hMW_int (B_W ^ 2)
    have hcompl_le : P.real E₂ᶜ ≤ 1 / 4 := by
      have hm1 : P.real E₂ᶜ ≤ P.real {ω : Ω | B_W ^ 2 ≤ M_W ω ^ 2} :=
        ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub_compl)
      have hm2 : P.real {ω : Ω | B_W ^ 2 ≤ M_W ω ^ 2} ≤ 1 / 4 := by
        have hB_sq_pos : 0 < B_W ^ 2 := sq_pos_of_pos hBW_pos
        have hCM_ub : ∫ ω, M_W ω ^ 2 ∂P ≤ C_M := le_max_right 1 _
        have hdiv : P.real {ω : Ω | B_W ^ 2 ≤ M_W ω ^ 2} ≤ C_M / B_W ^ 2 := by
          rw [le_div_iff₀ hB_sq_pos, mul_comm]
          exact hmarkov.trans hCM_ub
        have hfrac : C_M / B_W ^ 2 = 1 / 4 := by
          rw [hBW_sq]
          field_simp [hCM_pos.ne']
        exact hdiv.trans_eq hfrac
      exact hm1.trans hm2
    have huniv : (1 : ℝ) ≤ P.real E₂ + P.real E₂ᶜ := by
      calc (1 : ℝ) = P.real (univ : Set Ω) := probReal_univ.symm
        _ = P.real (E₂ ∪ E₂ᶜ) := by rw [Set.union_compl_self]
        _ ≤ P.real E₂ + P.real E₂ᶜ := measureReal_union_le E₂ E₂ᶜ
    have hE₂_real_pos : (3 / 4 : ℝ) ≤ P.real E₂ := by linarith
    by_contra hle
    have h0 : P E₂ = 0 := le_antisymm (not_lt.mp hle) bot_le
    have hr0 : P.real E₂ = 0 := by simp [measureReal_def, h0]
    linarith
  have hinter_pos : 0 < P (E₁ ∩ E₂) := by
    rw [h_indep.measure_inter_preimage_eq_mul S₁ S₂ hS₁_meas hS₂_meas]
    exact ENNReal.mul_pos hE₁_pos.ne' hE₂_pos.ne'
  have hX_sol : IsLinearBifbmSDESolution 2 ε 2 θ W P (linearBifbmSDESolution 2 ε θ W) :=
    isLinearBifbmSDESolution_linearBifbmSDESolution (L := 1) (by norm_num)
      aestronglyMeasurable_const (fun _ _ ↦ by dsimp only [θ]; norm_num) hW
  have hX_eq (s : ℝ) (ω : Ω) :
      linearBifbmSDESolution 2 ε θ W s ω = 2 + ε * W s.toNNReal ω := by
    simp [linearBifbmSDESolution_apply, limitingODE_apply, θ]
  have hsub : E₁ ∩ E₂ ⊆
      unrepairedAltGoodEvent 2 1 2 (linearBifbmSDESolution 2 ε θ W) \
        unrepairedAltGoodEvent 2 1 1 (linearBifbmSDESolution 2 ε θ W) := by
    rintro ω ⟨hω₁, hω₂⟩
    rw [hE₁_eq, mem_preimage, mem_Ioo] at hω₁
    have hY_lo : -a / ε - 3 * M < (1 / 2 : ℝ) * Y ω := by
      dsimp only [l] at hω₁
      linarith [hω₁.1]
    have hY_hi : (1 / 2 : ℝ) * Y ω < -a / ε - 2 * M := by
      dsimp only [u] at hω₁
      linarith [hω₁.2]
    have hY_neg : Y ω < 0 := by
      have hneg : -a / ε - 2 * M < 0 := by
        have hnd : -a / ε = -(a / ε) := by ring
        have had : 0 < a / ε := div_pos ha_pos hε_pos
        linarith
      linarith
    have hR_Icc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) : |R_res s ω| ≤ M := by
      obtain ⟨idx, hidx_tend⟩ := exists_dyadicGrid2_tendsto hs
      have hR_cont : Continuous (fun r : ℝ ↦ R_res r ω) :=
        ((hW_cont ω).comp continuous_real_toNNReal).sub
          ((bifbmRegressNum_continuous.div_const σY2).mul continuous_const)
      have htend :
          Tendsto (fun n ↦ |R_res (q (idx n)) ω|) atTop (𝓝 |R_res s ω|) :=
        (continuous_abs.comp hR_cont).continuousAt.tendsto.comp hidx_tend
      refine le_of_tendsto htend (.of_forall fun n ↦ ?_)
      simp only [E₂, S₂, mem_preimage, Set.mem_univ_pi] at hω₂
      exact abs_le.mpr (hω₂ (idx n))
    refine ⟨?_, ?_⟩
    · rw [mem_unrepairedAltGoodEvent_iff]
      intro s hs
      have hR_lo : -M ≤ R_res s ω := (abs_le.mp (hR_Icc hs)).1
      have hc_le : (1 / 2 : ℝ) * Y ω ≤ c s * Y ω :=
        mul_le_mul_of_nonpos_right (hc_bounds hs).2 hY_neg.le
      have hW_gt : -b / ε < W s.toNNReal ω := by
        have hW_eq : W s.toNNReal ω = c s * Y ω + R_res s ω := by
          dsimp only [R_res]; ring
        have hba : -a / ε - 6 * M = -b / ε := by
          rw [eq_div_iff hε_pos.ne', sub_mul, div_mul_cancel₀ _ hε_pos.ne']
          linarith [h6εM]
        linarith
      have hmul := mul_lt_mul_of_pos_left hW_gt hε_pos
      have hεb : ε * (-b / ε) = -b := by field_simp [hε_pos.ne']
      rw [hX_eq s ω]
      have hleft : (1 / 2 : ℝ) * 2 * Real.exp (-1 * 2) = 2 - b := by
        dsimp only [b]; ring
      linarith
    · intro hmem1
      rw [mem_unrepairedAltGoodEvent_iff] at hmem1
      have h1 := hmem1 1 ⟨zero_le_one, le_rfl⟩
      have hR1 : R_res 1 ω ≤ M := (abs_le.mp (hR_Icc ⟨zero_le_one, by norm_num⟩)).2
      have hW1_lt : W 1 ω < -a / ε := by
        have hW_eq : W 1 ω = c 1 * Y ω + R_res 1 ω := by
          dsimp only [R_res]
          rw [Real.toNNReal_one]
          ring
        rw [hc1] at hW_eq
        linarith
      have hmul := mul_lt_mul_of_pos_left hW1_lt hε_pos
      have hεa : ε * (-a / ε) = -a := by field_simp [hε_pos.ne']
      rw [hX_eq 1 ω, Real.toNNReal_one] at h1
      have hleft : (1 / 2 : ℝ) * 2 * Real.exp (-1 * 1) = 2 - a := by
        dsimp only [a]; ring
      linarith
  exact ⟨P, hP, W, θ, ε, hε_pos, hW, hθ, hX_sol,
    lt_of_lt_of_le hinter_pos (measure_mono hsub)⟩

/-- Genuine SDE counterexample to nestedness of `unrepairedAltGoodEvent`: on the canonical path
space `ℝ≥0 → ℝ` with `H = 3 / 4`, `K = 1`, `θ ≡ 0`, `x₀ = 2`, and `L = 1`, there exists `ε > 0`
such that `unrepairedAltGoodEvent 2 1 2 X` is not contained in `unrepairedAltGoodEvent 2 1 1 X`
for `X = linearBifbmSDESolution 2 ε θ W`. -/
theorem not_nested_unrepaired_altGoodEvent :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P)
      (W : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ) (θ : ℝ → ℝ) (ε : ℝ),
      0 < ε ∧
      IsBifractionalBrownianMotion (3 / 4) 1 W P ∧
      IsInHolderThetaClass 1 (1 / 2) 1 1 θ ∧
      IsLinearBifbmSDESolution 2 ε 2 θ W P (linearBifbmSDESolution 2 ε θ W) ∧
      ¬ unrepairedAltGoodEvent 2 1 2 (linearBifbmSDESolution 2 ε θ W) ⊆
        unrepairedAltGoodEvent 2 1 1 (linearBifbmSDESolution 2 ε θ W) := by
  obtain ⟨P, hP, W, θ, ε, hε, hW, hθ, hX, hpos⟩ :=
    exists_measure_pos_unrepairedAltGoodEvent_diff
  refine ⟨P, hP, W, θ, ε, hε, hW, hθ, hX, fun hsub ↦ ?_⟩
  rw [sdiff_eq_empty.mpr hsub, measure_empty] at hpos
  exact lt_irrefl 0 hpos

/-! ### 3. Divergence of rescaled uniform MSE under the unscaled bandwidth -/

private lemma wrong_bandwidth_exponent_bounds {H K : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K) :
    let d : ℝ := (3 / 2 : ℝ) - H * K
    let r_wrong : ℝ := min 4 (2 * (3 / 2 : ℝ) / d)
    0 < d ∧ 1 / d < r_wrong ∧
      ∀ {ε : ℝ}, 0 < ε →
        ε ^ 2 * (ε ^ (1 / d)) ^ (2 * H * K - 2) = ε ^ (1 / d) := by
  intro d r_wrong
  have hHK1 : H * K < 1 := by nlinarith
  have hd_gt_half : 1 / 2 < d := by dsimp only [d]; linarith
  have hd_pos : 0 < d := by linarith
  have hlt4 : 1 / d < 4 := by rw [div_lt_iff₀ hd_pos]; linarith
  have hlt_frac : 1 / d < 2 * (3 / 2 : ℝ) / d := div_lt_div_of_pos_right (by norm_num) hd_pos
  refine ⟨hd_pos, lt_min hlt4 hlt_frac, fun {ε} hε ↦ ?_⟩
  rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
  congr 1; field_simp [hd_pos.ne']; dsimp only [d]; ring

private lemma mse_zero_theta_one_ge_of_var_and_tail {Ω : Type*} [MeasurableSpace Ω]
    {H K ε φ c_v : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hW : IsBifractionalBrownianMotion H K W P)
    (hφ_pos : 0 < φ) (hφ_le : φ ≤ 1 / 4) (hcv_pos : 0 < c_v)
    (hvar_ge : c_v * φ ^ (2 * H * K) ≤
      Var[hW.wienerIntegralL2 (2 : ℝ).toNNReal
        (toTimeLp (2 : ℝ).toNNReal (fun s ↦ boxcarKernel ((s - 1) / φ))); P])
    (htail_le :
      P.real (altGoodEvent 1 1 2 (linearBifbmSDESolution 1 ε (fun _ ↦ 0) W))ᶜ ≤
        (gaussianReal 0 1).real (Ioi (1 : ℝ)) / 2) :
    let θ₀ : ℝ → ℝ := fun _ ↦ 0
    let X₀ : ℝ → Ω → ℝ := linearBifbmSDESolution 1 ε θ₀ W
    let p₀ : ℝ := (gaussianReal 0 1).real (Ioi (1 : ℝ))
    (p₀ / 2) * ((2 * Real.exp 2) ^ 2 * c_v) * (ε ^ 2 * φ ^ (2 * H * K - 2)) ≤
      ∫ ω, (altKernelEstimator hW 1 1 2 θ₀ X₀ boxcarKernel ε φ 1 ω - θ₀ 1) ^ 2 ∂P := by
  intro θ₀ X₀ p₀
  have _hprob : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hθ₀ : IsInHolderThetaClass 1 (1 / 2) 1 1 θ₀ := isInHolderThetaClass_const (by norm_num)
  have hX₀ : IsLinearBifbmSDESolution 1 ε 2 θ₀ W P X₀ :=
    isLinearBifbmSDESolution_linearBifbmSDESolution (L := 1) (by norm_num)
      aestronglyMeasurable_const (fun _ _ ↦ by dsimp only [θ₀]; norm_num) hW
  obtain ⟨_, _, hC_ub⟩ :=
    altKernelEstimator_uniform_mse_bound (k := 1) (γ := 1 / 2) (x₀ := 1) (L := 1) (Lγ := 1)
      (a := 1 / 2) (b := 3 / 2) (T := 2) (by norm_num) hH0 hH1 hK0 hK1 hHK zero_lt_one zero_le_one
      (by norm_num) hW isOrderKernel_one_boxcarKernel
  have herr_int :
      Integrable (fun ω ↦
        (altKernelEstimator hW 1 1 2 θ₀ X₀ boxcarKernel ε φ 1 ω - θ₀ 1) ^ 2) P :=
    (hC_ub hφ_pos (by linarith) (by linarith) hθ₀ hX₀ 1 ⟨by norm_num, by norm_num⟩).1.integrable_sq
  have hker_symm :
      (fun s : ℝ ↦ boxcarKernel ((1 - s) / φ)) = fun s : ℝ ↦ boxcarKernel ((s - 1) / φ) := by
    ext s
    have hneg := congrFun boxcarKernel_neg ((s - 1) / φ)
    rwa [show -((s - 1) / φ) = (1 - s) / φ by ring] at hneg
  let Z : Lp ℝ 2 P :=
    hW.wienerIntegralL2 (2 : ℝ).toNNReal
      (toTimeLp (2 : ℝ).toNNReal (fun s ↦ boxcarKernel ((s - 1) / φ)))
  have hlaw : HasLaw (⇑Z) (gaussianReal 0 (‖Z‖₊ ^ 2)) P :=
    hW.hasLaw_wienerIntegralL2 hH0 hK0 hK1 hHK (2 : ℝ).toNNReal _
  have hv_coe : ((‖Z‖₊ ^ 2 : ℝ≥0) : ℝ) = Var[⇑Z; P] := by
    rw [hlaw.variance_eq, variance_id_gaussianReal]
  have hvar_pos : 0 < Var[⇑Z; P] :=
    lt_of_lt_of_le (mul_pos hcv_pos (Real.rpow_pos_of_pos hφ_pos _)) hvar_ge
  have hv_pos : 0 < ((‖Z‖₊ ^ 2 : ℝ≥0) : ℝ) := by rwa [hv_coe]
  let Gset : Set Ω := {ω | Real.sqrt ((‖Z‖₊ ^ 2 : ℝ≥0) : ℝ) < Z ω}
  have hG_real : P.real Gset = p₀ := measureReal_gt_sqrt_var_eq hlaw hv_pos
  have hG_null : NullMeasurableSet Gset P :=
    hlaw.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
  have hA_null : NullMeasurableSet (altGoodEvent 1 1 2 X₀) P :=
    nullMeasurableSet_altGoodEvent (by norm_num) hX₀.aemeasurable hX₀.ae_continuousOn
  obtain ⟨MG, hMG_sub, hMG_meas, hMG_ae⟩ := hG_null.exists_measurable_subset_ae_eq
  obtain ⟨SA, hSA_sub, hSA_meas, hSA_ae⟩ := hA_null.exists_measurable_subset_ae_eq
  let E : Set Ω := MG ∩ SA
  have hE_meas : MeasurableSet E := hMG_meas.inter hSA_meas
  have hMG_real : P.real MG = p₀ := by
    rw [← hG_real, measureReal_def, measureReal_def, measure_congr hMG_ae]
  have hSAc_real : P.real SAᶜ = P.real (altGoodEvent 1 1 2 X₀)ᶜ := by
    rw [measureReal_def, measureReal_def, measure_congr hSA_ae.compl]
  have hMG_cov : MG ⊆ E ∪ SAᶜ := fun ω hω ↦ by
    by_cases hS : ω ∈ SA
    · exact Or.inl ⟨hω, hS⟩
    · exact Or.inr hS
  have hE_real_ge : p₀ / 2 ≤ P.real E := by
    have hcov_le : P.real MG ≤ P.real E + P.real SAᶜ :=
      (measureReal_mono hMG_cov).trans (measureReal_union_le E SAᶜ)
    rw [hMG_real, hSAc_real] at hcov_le
    linarith [htail_le]
  let Bval : ℝ := ((2 * Real.exp 2) ^ 2 * c_v) * (ε ^ 2 * φ ^ (2 * H * K - 2))
  have hBval_nn : 0 ≤ Bval :=
    mul_nonneg (by positivity) (mul_nonneg (sq_nonneg ε) (Real.rpow_nonneg hφ_pos.le _))
  have hpow_shift : φ⁻¹ ^ 2 * φ ^ (2 * H * K) = φ ^ (2 * H * K - 2) := by
    have hinv2 : φ⁻¹ ^ 2 = φ ^ (-2 : ℝ) := by
      rw [inv_pow, ← Real.rpow_natCast φ 2, ← Real.rpow_neg hφ_pos.le]; norm_num
    rw [hinv2, ← Real.rpow_add hφ_pos]; congr 1; ring
  have hpt_le (ω : Ω) :
      E.indicator (fun _ ↦ Bval) ω ≤
        (altKernelEstimator hW 1 1 2 θ₀ X₀ boxcarKernel ε φ 1 ω - θ₀ 1) ^ 2 := by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      have hωG : Real.sqrt (Var[⇑Z; P]) < Z ω := by
        have hm := hMG_sub hω.1
        simpa only [Gset, hv_coe, Set.mem_ofPred_eq] using hm
      have hωA : ω ∈ altGoodEvent 1 1 2 X₀ := hSA_sub hω.2
      have hZ_sq : c_v * φ ^ (2 * H * K) ≤ (Z ω) ^ 2 := by
        have hsqrt_nn : 0 ≤ Real.sqrt (Var[⇑Z; P]) := Real.sqrt_nonneg _
        have hsq := pow_le_pow_left₀ hsqrt_nn hωG.le 2
        rw [Real.sq_sqrt hvar_pos.le] at hsq
        exact hvar_ge.trans hsq
      have hest :
          altKernelEstimator hW 1 1 2 θ₀ X₀ boxcarKernel ε φ 1 ω - θ₀ 1 =
            (2 * Real.exp 2) * (ε * φ⁻¹) * Z ω := by
        rw [altKernelEstimator_apply, Set.indicator_of_mem hωA, hker_symm]
        dsimp only [θ₀, Z]
        simp only [mul_zero, intervalIntegral.integral_zero, zero_add, inv_one, mul_one,
          one_mul, sub_zero]
        ring
      rw [hest]
      calc Bval
          = (2 * Real.exp 2) ^ 2 * (ε * φ⁻¹) ^ 2 * (c_v * φ ^ (2 * H * K)) := by
            dsimp only [Bval]
            rw [mul_pow, ← hpow_shift]
            ring
        _ ≤ (2 * Real.exp 2) ^ 2 * (ε * φ⁻¹) ^ 2 * (Z ω) ^ 2 :=
            mul_le_mul_of_nonneg_left hZ_sq (by positivity)
        _ = ((2 * Real.exp 2) * (ε * φ⁻¹) * Z ω) ^ 2 := by ring
    · rw [Set.indicator_of_notMem hω]
      exact sq_nonneg _
  have hint_ind : Integrable (E.indicator (fun _ ↦ Bval)) P :=
    (integrable_const Bval).indicator hE_meas
  calc (p₀ / 2) * ((2 * Real.exp 2) ^ 2 * c_v) * (ε ^ 2 * φ ^ (2 * H * K - 2))
      = (p₀ / 2) * Bval := by dsimp only [Bval]; ring
    _ ≤ P.real E * Bval := mul_le_mul_of_nonneg_right hE_real_ge hBval_nn
    _ = ∫ ω, E.indicator (fun _ ↦ Bval) ω ∂P := by
        rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul]
    _ ≤ ∫ ω, (altKernelEstimator hW 1 1 2 θ₀ X₀ boxcarKernel ε φ 1 ω - θ₀ 1) ^ 2 ∂P :=
        integral_mono hint_ind herr_int hpt_le

/-- Under the unscaled bandwidth `φ_wrong(ε) = ε^{1 / (3 / 2 - H K)}` (`k = 1`, `γ = 1 / 2`,
`ρ = 3 / 2`) and rate exponent `r_wrong = min(4, 2 (3 / 2) / (3 / 2 - H K))`, the rescaled
uniform interior mean-squared error of `altKernelEstimator` with `boxcarKernel` over
`IsInHolderThetaClass 1 (1 / 2) 1 1` on `[1 / 2, 3 / 2] ⊂ (0, 2)` diverges to `+∞` as `ε → 0⁺`. -/
theorem tendsto_altKernelEstimator_wrong_bandwidth_rate_atTop {Ω : Type*} [MeasurableSpace Ω]
    {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hW : IsBifractionalBrownianMotion H K W P) :
    let φ_wrong : ℝ → ℝ := fun ε ↦ ε ^ (1 / ((3 / 2 : ℝ) - H * K))
    let r_wrong : ℝ := min 4 (2 * (3 / 2 : ℝ) / ((3 / 2 : ℝ) - H * K))
    Tendsto
      (fun ε : ℝ ↦
        sSup ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
            sSup ((fun t : ℝ ↦
              ∫ ω, (altKernelEstimator hW 1 1 2 p.1 p.2 boxcarKernel ε (φ_wrong ε) t ω -
                p.1 t) ^ 2 ∂P) '' Icc (1 / 2) (3 / 2))) ''
            {p | IsInHolderThetaClass 1 (1 / 2) 1 1 p.1 ∧
              IsLinearBifbmSDESolution 1 ε 2 p.1 W P p.2}) *
          ε ^ (-r_wrong))
      (𝓝[>] 0) atTop := by
  intro φ_wrong r_wrong
  let d : ℝ := (3 / 2 : ℝ) - H * K
  obtain ⟨hd_pos, hinv_lt_r, hexp_id⟩ := wrong_bandwidth_exponent_bounds hH0 hH1 hK1 hHK
  have h1d_pos : 0 < 1 / d := div_pos one_pos hd_pos
  have hφ_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < φ_wrong ε :=
    Filter.Eventually.mono self_mem_nhdsWithin fun ε hε ↦ Real.rpow_pos_of_pos hε _
  have hφ_tend : Tendsto φ_wrong (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun ε : ℝ ↦ ε ^ (1 / d)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (1 / d))) :=
      (Real.continuous_rpow_const h1d_pos.le).tendsto 0
    rw [Real.zero_rpow h1d_pos.ne'] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hev_φ_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ), φ_wrong ε ≤ 1 / 4 :=
    hφ_tend.eventually (ge_mem_nhds (by norm_num))
  have hσ₂_pos : 0 < singularKernelVar H K boxcarKernel :=
    isOrderKernel_one_boxcarKernel.isCompactKernel.singularKernelVar_pos hH0 hH1 hK0 hK1 hHK
  let σ₂ : ℝ := singularKernelVar H K boxcarKernel
  have hvar_tend :=
    tendsto_scaled_variance_wienerIntegralL2_kernel (T := 2) (t := 1)
      hH0 hH1 hK0 hK1 hHK zero_lt_one (by norm_num)
      isOrderKernel_one_boxcarKernel.isCompactKernel hW hφ_pos hφ_tend
  have hev_var : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (σ₂ / 2) * φ_wrong ε ^ (2 * H * K) ≤
        Var[hW.wienerIntegralL2 (2 : ℝ).toNNReal
          (toTimeLp (2 : ℝ).toNNReal (fun s ↦ boxcarKernel ((s - 1) / φ_wrong ε))); P] := by
    filter_upwards [hφ_pos, hvar_tend.eventually (le_mem_nhds (half_lt_self hσ₂_pos))]
      with ε hφε hsc
    have hmul := mul_le_mul_of_nonneg_left hsc (Real.rpow_nonneg hφε.le (2 * H * K))
    have hcancel : φ_wrong ε ^ (2 * H * K) * φ_wrong ε ^ (-(2 * H * K)) = 1 := by
      rw [← Real.rpow_add hφε, add_neg_cancel, Real.rpow_zero]
    rw [← mul_assoc, hcancel, one_mul, mul_comm] at hmul
    exact hmul
  let p₀ : ℝ := (gaussianReal 0 1).real (Ioi (1 : ℝ))
  have hp₀_pos : 0 < p₀ := gaussianReal_std_real_Ioi_one_pos
  obtain ⟨C_A, _, hC_A⟩ := measureReal_compl_altGoodEvent_le hH0 hK0 hK1 hHK hW
  have hev_tail : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      P.real (altGoodEvent 1 1 2 (linearBifbmSDESolution 1 ε (fun _ ↦ 0) W))ᶜ ≤ p₀ / 2 := by
    let K_A : ℝ := C_A * (1 : ℝ)⁻¹ ^ 2 * Real.exp (4 * 1 * 2) * (2 : ℝ) ^ (2 * H * K)
    have htend_sq : Tendsto (fun ε : ℝ ↦ K_A * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((continuous_pow 2).tendsto (0 : ℝ)).const_mul K_A).mono_left nhdsWithin_le_nhds
    filter_upwards [htend_sq.eventually (ge_mem_nhds (half_pos hp₀_pos))] with ε hε_ub
    have hX₀ : IsLinearBifbmSDESolution 1 ε 2 (fun _ ↦ 0) W P
        (linearBifbmSDESolution 1 ε (fun _ ↦ 0) W) :=
      isLinearBifbmSDESolution_linearBifbmSDESolution (L := 1) (by norm_num)
        aestronglyMeasurable_const (fun _ _ ↦ by norm_num) hW
    exact (hC_A (by norm_num) zero_lt_one zero_le_one aestronglyMeasurable_const
      (fun _ _ ↦ by norm_num) hX₀).trans hε_ub
  obtain ⟨C_ub, _, hC_ub⟩ :=
    altKernelEstimator_uniform_mse_bound (k := 1) (γ := 1 / 2) (x₀ := 1) (L := 1) (Lγ := 1)
      (a := 1 / 2) (b := 3 / 2) (T := 2) (by norm_num) hH0 hH1 hK0 hK1 hHK zero_lt_one zero_le_one
      (by norm_num) hW isOrderKernel_one_boxcarKernel
  let c₀ : ℝ := (p₀ / 2) * ((2 * Real.exp 2) ^ 2 * (σ₂ / 2))
  have hc₀_pos : 0 < c₀ := by positivity
  let β : ℝ := r_wrong - 1 / d
  have hβ_pos : 0 < β := sub_pos.mpr hinv_lt_r
  have hev_lb : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      c₀ * ε ^ (-β) ≤
        sSup ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
            sSup ((fun t : ℝ ↦
              ∫ ω, (altKernelEstimator hW 1 1 2 p.1 p.2 boxcarKernel ε (φ_wrong ε) t ω -
                p.1 t) ^ 2 ∂P) '' Icc (1 / 2) (3 / 2))) ''
            {p | IsInHolderThetaClass 1 (1 / 2) 1 1 p.1 ∧
              IsLinearBifbmSDESolution 1 ε 2 p.1 W P p.2}) *
          ε ^ (-r_wrong) := by
    filter_upwards [self_mem_nhdsWithin, hφ_pos, hev_φ_le, hev_var, hev_tail]
      with ε hε hφε hφε_le hvar htail
    have hpt_lb := mse_zero_theta_one_ge_of_var_and_tail hH0 hH1 hK0 hK1 hHK hW hφε hφε_le
      (half_pos hσ₂_pos) hvar htail
    let R : ℝ := C_ub * (φ_wrong ε ^ (2 * (((1 : ℕ) : ℝ) + 1 / 2)) + ε ^ 2 +
      ε ^ 2 * φ_wrong ε ^ (2 * H * K - 2))
    have hmse_le (θ : ℝ → ℝ) (X : ℝ → Ω → ℝ)
        (hθ : IsInHolderThetaClass 1 (1 / 2) 1 1 θ)
        (hX : IsLinearBifbmSDESolution 1 ε 2 θ W P X)
        (t : ℝ) (ht : t ∈ Icc (1 / 2) (3 / 2)) :
        ∫ ω, (altKernelEstimator hW 1 1 2 θ X boxcarKernel ε (φ_wrong ε) t ω - θ t) ^ 2 ∂P ≤ R :=
      (hC_ub hφε (by linarith) (by linarith) hθ hX t ht).2
    have hinner_bdd (θ : ℝ → ℝ) (X : ℝ → Ω → ℝ)
        (hθ : IsInHolderThetaClass 1 (1 / 2) 1 1 θ)
        (hX : IsLinearBifbmSDESolution 1 ε 2 θ W P X) :
        BddAbove ((fun t : ℝ ↦
          ∫ ω, (altKernelEstimator hW 1 1 2 θ X boxcarKernel ε (φ_wrong ε) t ω - θ t) ^ 2 ∂P) ''
          Icc (1 / 2) (3 / 2)) := by
      refine ⟨R, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact hmse_le θ X hθ hX t ht
    have houter_bdd :
        BddAbove ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
          sSup ((fun t : ℝ ↦
            ∫ ω, (altKernelEstimator hW 1 1 2 p.1 p.2 boxcarKernel ε (φ_wrong ε) t ω -
              p.1 t) ^ 2 ∂P) '' Icc (1 / 2) (3 / 2))) ''
          {p | IsInHolderThetaClass 1 (1 / 2) 1 1 p.1 ∧
            IsLinearBifbmSDESolution 1 ε 2 p.1 W P p.2}) := by
      refine ⟨R, ?_⟩
      rintro _ ⟨⟨θ, X⟩, ⟨hθ, hX⟩, rfl⟩
      refine csSup_le ⟨_, ⟨1 / 2, by norm_num, rfl⟩⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hmse_le θ X hθ hX t ht
    let θ₀ : ℝ → ℝ := fun _ ↦ 0
    let X₀ : ℝ → Ω → ℝ := linearBifbmSDESolution 1 ε θ₀ W
    have hθ₀ : IsInHolderThetaClass 1 (1 / 2) 1 1 θ₀ := isInHolderThetaClass_const (by norm_num)
    have hX₀ : IsLinearBifbmSDESolution 1 ε 2 θ₀ W P X₀ :=
      isLinearBifbmSDESolution_linearBifbmSDESolution (L := 1) (by norm_num)
        aestronglyMeasurable_const (fun _ _ ↦ by dsimp only [θ₀]; norm_num) hW
    have hsup_in :
        ∫ ω, (altKernelEstimator hW 1 1 2 θ₀ X₀ boxcarKernel ε (φ_wrong ε) 1 ω - θ₀ 1) ^ 2 ∂P ≤
          sSup ((fun t : ℝ ↦
            ∫ ω, (altKernelEstimator hW 1 1 2 θ₀ X₀ boxcarKernel ε (φ_wrong ε) t ω -
              θ₀ t) ^ 2 ∂P) '' Icc (1 / 2) (3 / 2)) :=
      le_csSup (hinner_bdd θ₀ X₀ hθ₀ hX₀) ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hsup_out :
        sSup ((fun t : ℝ ↦
            ∫ ω, (altKernelEstimator hW 1 1 2 θ₀ X₀ boxcarKernel ε (φ_wrong ε) t ω -
              θ₀ t) ^ 2 ∂P) '' Icc (1 / 2) (3 / 2)) ≤
          sSup ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
            sSup ((fun t : ℝ ↦
              ∫ ω, (altKernelEstimator hW 1 1 2 p.1 p.2 boxcarKernel ε (φ_wrong ε) t ω -
                p.1 t) ^ 2 ∂P) '' Icc (1 / 2) (3 / 2))) ''
            {p | IsInHolderThetaClass 1 (1 / 2) 1 1 p.1 ∧
              IsLinearBifbmSDESolution 1 ε 2 p.1 W P p.2}) :=
      le_csSup houter_bdd ⟨(θ₀, X₀), ⟨hθ₀, hX₀⟩, rfl⟩
    have hcomb := (hpt_lb.trans hsup_in).trans hsup_out
    have hrpow_eq : (ε ^ 2 * φ_wrong ε ^ (2 * H * K - 2)) * ε ^ (-r_wrong) = ε ^ (-β) := by
      change (ε ^ 2 * (ε ^ (1 / d)) ^ (2 * H * K - 2)) * ε ^ (-r_wrong) = ε ^ (-β)
      rw [hexp_id hε, ← Real.rpow_add hε]
      congr 1; dsimp only [β]; ring
    calc c₀ * ε ^ (-β)
        = (c₀ * (ε ^ 2 * φ_wrong ε ^ (2 * H * K - 2))) * ε ^ (-r_wrong) := by
          rw [← hrpow_eq]; dsimp only [c₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcomb (Real.rpow_nonneg hε.le _)
  exact tendsto_atTop_mono' _ hev_lb
    (Tendsto.const_mul_atTop hc₀_pos (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hβ_pos)))

/-- `EReal` limsup formulation of `tendsto_altKernelEstimator_wrong_bandwidth_rate_atTop`: under
the unscaled bandwidth `φ_wrong(ε) = ε^{1 / (3 / 2 - H K)}`, the rescaled uniform interior MSE has
`limsup = ⊤` as `ε → 0⁺`. -/
theorem limsup_altKernelEstimator_wrong_bandwidth_rate_eq_top {Ω : Type*} [MeasurableSpace Ω]
    {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hW : IsBifractionalBrownianMotion H K W P) :
    let φ_wrong : ℝ → ℝ := fun ε ↦ ε ^ (1 / ((3 / 2 : ℝ) - H * K))
    let r_wrong : ℝ := min 4 (2 * (3 / 2 : ℝ) / ((3 / 2 : ℝ) - H * K))
    Filter.limsup
      (fun ε : ℝ ↦
        ((sSup ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
            sSup ((fun t : ℝ ↦
              ∫ ω, (altKernelEstimator hW 1 1 2 p.1 p.2 boxcarKernel ε (φ_wrong ε) t ω -
                p.1 t) ^ 2 ∂P) '' Icc (1 / 2) (3 / 2))) ''
            {p | IsInHolderThetaClass 1 (1 / 2) 1 1 p.1 ∧
              IsLinearBifbmSDESolution 1 ε 2 p.1 W P p.2}) *
          ε ^ (-r_wrong) : ℝ) : EReal))
      (𝓝[>] 0) = ⊤ := by
  intro φ_wrong r_wrong
  have htend := tendsto_altKernelEstimator_wrong_bandwidth_rate_atTop hH0 hH1 hK0 hK1 hHK hW
  exact (EReal.tendsto_coe_nhds_top_iff.mpr htend).limsup_eq

/-! ### 4. Boundary inconsistency at `t = 0` -/

private lemma boxcarKernel_endpoint_zero_drift_integral {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 2) :
    φ⁻¹ * (∫ s in (0 : ℝ)..2, boxcarKernel ((0 - s) / φ) * 1 ∂volume) = 1 / 2 := by
  have hφ0 : 0 < φ := hφ.1
  have hφ2 : φ < 2 := hφ.2
  have hcongr_left :
      EqOn (fun s : ℝ ↦ boxcarKernel ((0 - s) / φ) * 1) (fun _ ↦ (1 / 2 : ℝ)) (uIcc 0 φ) :=
    fun s hs ↦ by
      rw [uIcc_of_le hφ0.le] at hs
      have hmem : (0 - s) / φ ∈ Icc (-1 : ℝ) 1 :=
        ⟨(le_div_iff₀ hφ0).mpr (by linarith [hs.2]), (div_le_iff₀ hφ0).mpr (by linarith [hs.1])⟩
      dsimp only
      rw [mul_one, boxcarKernel_apply, Set.indicator_of_mem hmem]
  have hint_left :
      IntervalIntegrable (fun s : ℝ ↦ boxcarKernel ((0 - s) / φ) * 1) volume 0 φ := by
    refine IntervalIntegrable.congr_ae (f := fun _ ↦ (1 / 2 : ℝ))
      (intervalIntegrable_const (μ := volume)) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    exact (hcongr_left (uIoc_subset_uIcc hs)).symm
  have hval_left :
      (∫ s in (0 : ℝ)..φ, boxcarKernel ((0 - s) / φ) * 1 ∂volume) = φ / 2 := by
    rw [intervalIntegral.integral_congr hcongr_left, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hae_right :
      ∀ s ∈ uIoc φ 2, boxcarKernel ((0 - s) / φ) * 1 = (0 : ℝ) := fun s hs ↦ by
    rw [uIoc_of_le hφ2.le] at hs
    have hnot : (0 - s) / φ ∉ Icc (-1 : ℝ) 1 := fun hm ↦ by
      linarith [(le_div_iff₀ hφ0).mp hm.1, hs.1]
    rw [mul_one, boxcarKernel_apply, Set.indicator_of_notMem hnot]
  have hint_right :
      IntervalIntegrable (fun s : ℝ ↦ boxcarKernel ((0 - s) / φ) * 1) volume φ 2 := by
    refine IntervalIntegrable.congr_ae (f := fun _ ↦ (0 : ℝ))
      (intervalIntegrable_const (μ := volume)) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    exact (hae_right s hs).symm
  have hval_right :
      (∫ s in φ..2, boxcarKernel ((0 - s) / φ) * 1 ∂volume) = 0 := by
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hae_right),
      intervalIntegral.integral_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right, hval_left,
    hval_right, add_zero]
  field_simp [hφ0.ne']

private lemma measureReal_nonpos_centered_gaussian_ge_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → ℝ} {v : ℝ≥0}
    (hlaw : HasLaw U (gaussianReal 0 v) P) :
    (1 / 2 : ℝ) ≤ P.real {ω | U ω ≤ 0} := by
  have hneg_law : HasLaw (fun ω ↦ -U ω) (gaussianReal 0 v) P := by
    have hsc := gaussianReal_const_mul hlaw (-1 : ℝ)
    have hv_eq : NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg _) * v = v := by ext; norm_num
    rw [mul_zero, hv_eq] at hsc
    exact hsc.congr (.of_forall fun ω ↦ by ring)
  have hmeas_le : P {ω | U ω ≤ 0} = gaussianReal 0 v (Iic (0 : ℝ)) := by
    change P (U ⁻¹' Iic 0) = _
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic, hlaw.map_eq]
  have hmeas_ge : P {ω | 0 ≤ U ω} = gaussianReal 0 v (Iic (0 : ℝ)) := by
    have hset : {ω | 0 ≤ U ω} = (fun ω ↦ -U ω) ⁻¹' Iic (0 : ℝ) := by ext ω; simp
    rw [hset, ← Measure.map_apply_of_aemeasurable hneg_law.aemeasurable measurableSet_Iic,
      hneg_law.map_eq]
  have hreal_eq : P.real {ω | 0 ≤ U ω} = P.real {ω | U ω ≤ 0} := by
    rw [measureReal_def, measureReal_def, hmeas_ge, hmeas_le]
  have huniv : (univ : Set Ω) = {ω | U ω ≤ 0} ∪ {ω | 0 ≤ U ω} := by ext ω; simp [le_total]
  have hsum : (1 : ℝ) ≤ P.real {ω | U ω ≤ 0} + P.real {ω | 0 ≤ U ω} := by
    calc (1 : ℝ) = P.real univ := probReal_univ.symm
      _ = P.real ({ω | U ω ≤ 0} ∪ {ω | 0 ≤ U ω}) := by rw [huniv]
      _ ≤ P.real {ω | U ω ≤ 0} + P.real {ω | 0 ≤ U ω} := measureReal_union_le _ _
  linarith

/-- Uniform boundary mean-squared error lower bound at `t = 0`: for `θ₁ ≡ 1`, `x₀ = 1`, `L = 1`,
`T = 2`, and `boxcarKernel`, `θ₁` belongs to `IsInHolderThetaClass 1 (1 / 2) 1 1` and for every
`ε : ℝ` and every bandwidth `φ ∈ (0, 2)`, the canonical Duhamel SDE solution `X₁ ε` satisfies
`1 / 8 ≤ E[(θ̃_0 - θ₁(0))²]`. -/
theorem altKernelEstimator_endpoint_zero_mse_ge {Ω : Type*} [MeasurableSpace Ω]
    {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hH0 : 0 < H) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hW : IsBifractionalBrownianMotion H K W P) :
    let θ₁ : ℝ → ℝ := fun _ ↦ 1
    let X₁ : ℝ → ℝ → Ω → ℝ := fun ε ↦ linearBifbmSDESolution 1 ε θ₁ W
    IsInHolderThetaClass 1 (1 / 2) 1 1 θ₁ ∧
      ∀ (ε : ℝ) {φ : ℝ}, φ ∈ Ioo (0 : ℝ) 2 →
        IsLinearBifbmSDESolution 1 ε 2 θ₁ W P (X₁ ε) ∧
          (1 / 8 : ℝ) ≤
            ∫ ω, (altKernelEstimator hW 1 1 2 θ₁ (X₁ ε) boxcarKernel ε φ 0 ω - θ₁ 0) ^ 2 ∂P := by
  intro θ₁ X₁
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  refine ⟨isInHolderThetaClass_const (by norm_num), fun ε {φ} hφ ↦ ?_⟩
  have hX₁ : IsLinearBifbmSDESolution 1 ε 2 θ₁ W P (X₁ ε) :=
    isLinearBifbmSDESolution_linearBifbmSDESolution (L := 1) (by norm_num)
      aestronglyMeasurable_const (fun _ _ ↦ by dsimp only [θ₁]; norm_num) hW
  refine ⟨hX₁, ?_⟩
  have hdrift := boxcarKernel_endpoint_zero_drift_integral hφ
  let I_W : Lp ℝ 2 P :=
    hW.wienerIntegralL2 (2 : ℝ).toNNReal
      (toTimeLp (2 : ℝ).toNNReal (fun s ↦ boxcarKernel ((0 - s) / φ)))
  let c : ℝ := φ⁻¹ * (ε * (2 * (1 : ℝ)⁻¹ * Real.exp (1 * 2)))
  let U : Ω → ℝ := fun ω ↦ c * I_W ω
  let Aset : Set Ω := altGoodEvent 1 1 2 (X₁ ε)
  have hest_eq (ω : Ω) :
      altKernelEstimator hW 1 1 2 θ₁ (X₁ ε) boxcarKernel ε φ 0 ω =
        Aset.indicator (fun ω' ↦ (1 / 2 : ℝ) + U ω') ω := by
    rw [altKernelEstimator_apply]
    by_cases hω : ω ∈ Aset
    · simp only [Aset, Set.indicator_of_mem hω, θ₁, U, c, I_W]
      rw [mul_add, hdrift]; ring
    · simp only [Aset, Set.indicator_of_notMem hω]
  have hA_null : NullMeasurableSet Aset P :=
    nullMeasurableSet_altGoodEvent (by norm_num) hX₁.aemeasurable hX₁.ae_continuousOn
  have herr_lp :
      MemLp (fun ω ↦ altKernelEstimator hW 1 1 2 θ₁ (X₁ ε) boxcarKernel ε φ 0 ω - θ₁ 0) 2 P := by
    have hind_lp : MemLp (Aset.indicator (fun ω' ↦ (1 / 2 : ℝ) + U ω')) 2 P :=
      ((memLp_const (1 / 2 : ℝ)).add ((Lp.memLp I_W).const_mul c)).indicator hA_null
    simp_rw [hest_eq]
    exact hind_lp.sub (memLp_const (θ₁ 0))
  have hIW_law : HasLaw (⇑I_W) (gaussianReal 0 (‖I_W‖₊ ^ 2)) P :=
    hW.hasLaw_wienerIntegralL2 hH0 hK0 hK1 hHK (2 : ℝ).toNNReal _
  have hU_law : HasLaw U (gaussianReal 0 (NNReal.mk (c ^ 2) (sq_nonneg c) * ‖I_W‖₊ ^ 2)) P := by
    simpa only [mul_zero] using gaussianReal_const_mul hIW_law c
  have hhalf_le : (1 / 2 : ℝ) ≤ P.real {ω | U ω ≤ 0} :=
    measureReal_nonpos_centered_gaussian_ge_half hU_law
  have hU_null : NullMeasurableSet {ω | U ω ≤ 0} P :=
    hU_law.aemeasurable.nullMeasurableSet_preimage measurableSet_Iic
  obtain ⟨SU, hSU_sub, hSU_meas, hSU_ae⟩ := hU_null.exists_measurable_subset_ae_eq
  have hSU_real : P.real SU = P.real {ω | U ω ≤ 0} := by
    rw [measureReal_def, measureReal_def, measure_congr hSU_ae]
  have hpt_lb (ω : Ω) :
      SU.indicator (fun _ ↦ (1 / 4 : ℝ)) ω ≤
        (altKernelEstimator hW 1 1 2 θ₁ (X₁ ε) boxcarKernel ε φ 0 ω - θ₁ 0) ^ 2 := by
    by_cases hω : ω ∈ SU
    · rw [Set.indicator_of_mem hω, hest_eq ω]
      have hU_le : U ω ≤ 0 := hSU_sub hω
      by_cases hA : ω ∈ Aset
      · rw [Set.indicator_of_mem hA]; dsimp only [θ₁]; nlinarith
      · rw [Set.indicator_of_notMem hA]; dsimp only [θ₁]; norm_num
    · rw [Set.indicator_of_notMem hω]; exact sq_nonneg _
  calc (1 / 8 : ℝ)
      = (1 / 2 : ℝ) * (1 / 4 : ℝ) := by norm_num
    _ ≤ P.real SU * (1 / 4 : ℝ) := by
        rw [hSU_real]; exact mul_le_mul_of_nonneg_right hhalf_le (by norm_num)
    _ = ∫ ω, SU.indicator (fun _ ↦ (1 / 4 : ℝ)) ω ∂P := by
        rw [integral_indicator hSU_meas, setIntegral_const, smul_eq_mul]
    _ ≤ ∫ ω, (altKernelEstimator hW 1 1 2 θ₁ (X₁ ε) boxcarKernel ε φ 0 ω - θ₁ 0) ^ 2 ∂P :=
        integral_mono ((integrable_const (1 / 4 : ℝ)).indicator hSU_meas)
          herr_lp.integrable_sq hpt_lb

/-- Failure of $L^2(P)$ consistency of `altKernelEstimator` at the boundary endpoint `t = 0` for
every bandwidth schedule `φ_fn` eventually taking values in `(0, 2)` as `ε → 0⁺`. -/
theorem not_tendsto_altKernelEstimator_endpoint_zero_mse {Ω : Type*} [MeasurableSpace Ω]
    {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {φ_fn : ℝ → ℝ}
    (hH0 : 0 < H) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hW : IsBifractionalBrownianMotion H K W P)
    (hφ : ∀ᶠ ε in 𝓝[>] 0, φ_fn ε ∈ Ioo (0 : ℝ) 2) :
    let θ₁ : ℝ → ℝ := fun _ ↦ 1
    let X₁ : ℝ → ℝ → Ω → ℝ := fun ε ↦ linearBifbmSDESolution 1 ε θ₁ W
    ¬ Tendsto
        (fun ε : ℝ ↦
          ∫ ω, (altKernelEstimator hW 1 1 2 θ₁ (X₁ ε) boxcarKernel ε (φ_fn ε) 0 ω - θ₁ 0) ^ 2 ∂P)
        (𝓝[>] 0) (𝓝 0) := by
  intro θ₁ X₁ htend
  obtain ⟨_, hmse_ge⟩ := altKernelEstimator_endpoint_zero_mse_ge hH0 hK0 hK1 hHK hW
  have hev_ge := hφ.mono fun ε hφε ↦ (hmse_ge ε hφε).2
  have hev_lt := htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨_, hge, hlt⟩ := (hev_ge.and hev_lt).exists
  linarith

end Papers.arxiv_2406_07889
