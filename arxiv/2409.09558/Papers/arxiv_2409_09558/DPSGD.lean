module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie J. Su, "A Statistical Viewpoint on
   Differential Privacy: Hypothesis Testing, Representation and Blackwell's Theorem",
   arXiv:2409.09558 (v2), https://arxiv.org/abs/2409.09558. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09558.SymmHull

import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Privacy CLT, Log-Likelihood Ratios, and Private Convex Optimization for DP-SGD

This module formalizes the asymptotic Privacy CLT, log-likelihood ratio decomposition, and
private convex optimization results of Sections 4.1 and 4.2 of Weijie J. Su (2024),
*A Statistical Viewpoint on Differential Privacy: Hypothesis Testing, Representation and Blackwell's
Theorem* (`arXiv:2409.09558v2`), under standard Lean axioms:

1. **Privacy Central Limit Theorem asymptotics for DP-SGD (Section 4.1)**:
   - Asymptotic Gaussian privacy parameter $\mu = \nu \sqrt{e^{1/\sigma^2} - 1}$ (`dpSgdCltMu`),
     finite-horizon parameter $\frac{B}{n}\sqrt{T(e^{1/\sigma^2} - 1)}$ (`dpSgdFiniteCltMu`),
     and convergence `tendsto_cltGaussianParam_dpSgd` under $p_T \sqrt{T} \to \nu > 0$.
   - Single-step and swapped privacy-loss log-likelihood ratio functions (`dpSgdLLR₁`, `dpSgdLLR₂`)
     and variables $X_i^{(1)}, Y_i^{(1)}, X_i^{(2)}, Y_i^{(2)}$ (`dpSgdLLRNull₁`, `dpSgdLLRAlt₁`,
     `dpSgdLLRNull₂`, `dpSgdLLRAlt₂`), together with the mixture trade-off correspondence
     `tradeOff_gaussianReal_subsampleMixture`.
2. **Private convex optimization and finite-window shifted composition (Section 4.2)**:
   - Divergence $\frac{B}{n}\sqrt{T(e^{1/\sigma^2} - 1)} \to +\infty$ and privacy vacuity
     $G_{(B/n)\sqrt{T(e^{1/\sigma^2}-1)}}(\alpha) \to 0$ as $T \to \infty$ for all
     $\alpha \in (0, 1]$ (`tendsto_dpSgdFiniteCltMu_atTop`,
     `tendsto_gaussianTradeOff_dpSgdFiniteCltMu_zero`).
   - Shifted interpolation trajectory $\{\widetilde{\theta}_t\}_{t=0}^T$ matching $\theta'_t$ for
     $t \le \tau$ and landing at $\widetilde{\theta}_T = \theta_T$, replacing $T$ by $T - \tau$
     in the Gaussian composition bound (`shiftedNoisyIterates_eq_of_le`,
     `shiftedNoisyIterates_last`, `lastIterate_shifted_gaussianTradeOff_le`).

## Main declarations

- `Papers.«arxiv-2409.09558».dpSgdCltMu`, `Papers.«arxiv-2409.09558».dpSgdFiniteCltMu`,
  `Papers.«arxiv-2409.09558».dpSgdFiniteCltMu_eq_dpSgdCltMu`,
  `Papers.«arxiv-2409.09558».tendsto_cltGaussianParam_dpSgd`.
- `Papers.«arxiv-2409.09558».dpSgdLLR₁` (`dpSgdLLR₁_def`), `Papers.«arxiv-2409.09558».dpSgdLLR₂`,
  `Papers.«arxiv-2409.09558».dpSgdLLRNull₁`, `Papers.«arxiv-2409.09558».dpSgdLLRAlt₁`,
  `Papers.«arxiv-2409.09558».dpSgdLLRNull₂`, `Papers.«arxiv-2409.09558».dpSgdLLRAlt₂`,
  `Papers.«arxiv-2409.09558».tradeOff_gaussianReal_subsampleMixture`.
- `Papers.«arxiv-2409.09558».tendsto_dpSgdFiniteCltMu_atTop`,
  `Papers.«arxiv-2409.09558».tendsto_gaussianTradeOff_dpSgdFiniteCltMu_zero`,
  `Papers.«arxiv-2409.09558».shiftedNoisyIterates`,
  `Papers.«arxiv-2409.09558».shiftedNoisyIterates_eq_of_le`,
  `Papers.«arxiv-2409.09558».shiftedNoisyIterates_last`,
  `Papers.«arxiv-2409.09558».lastIterate_shifted_gaussianTradeOff_le`.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_09558

public section

/-! ### Privacy Central Limit Theorem and Log-Likelihood Ratios for DP-SGD -/

section DPSGDCLTAndLLR

/-- Asymptotic DP-SGD Gaussian privacy parameter $\mu = \nu \sqrt{e^{1/\sigma^2} - 1}$ in the
scaling regime $p \sqrt{T} \to \nu$ (Section 4.1). -/
noncomputable def dpSgdCltMu (ν σ : ℝ) : ℝ :=
  ν * √(Real.exp (1 / σ ^ 2) - 1)

/-- Definitional unfolding of `dpSgdCltMu`. -/
lemma dpSgdCltMu_def (ν σ : ℝ) :
    dpSgdCltMu ν σ = ν * √(Real.exp (1 / σ ^ 2) - 1) := by rfl

/-- Finite-horizon DP-SGD Gaussian privacy parameter
$\frac{B}{n} \sqrt{T (e^{1/\sigma^2} - 1)}$ (Section 4.1 & Section 4.2). -/
noncomputable def dpSgdFiniteCltMu (B n : ℝ) (T : ℕ) (σ : ℝ) : ℝ :=
  (B / n) * √((T : ℝ) * (Real.exp (1 / σ ^ 2) - 1))

/-- Definitional unfolding of `dpSgdFiniteCltMu`. -/
lemma dpSgdFiniteCltMu_def (B n : ℝ) (T : ℕ) (σ : ℝ) :
    dpSgdFiniteCltMu B n T σ = (B / n) * √((T : ℝ) * (Real.exp (1 / σ ^ 2) - 1)) := by rfl

/-- Exact algebraic bridge between `dpSgdFiniteCltMu` and `dpSgdCltMu`. -/
theorem dpSgdFiniteCltMu_eq_dpSgdCltMu (B n : ℝ) (T : ℕ) (σ : ℝ) :
    dpSgdFiniteCltMu B n T σ = dpSgdCltMu ((B / n) * √(T : ℝ)) σ := by
  rw [dpSgdFiniteCltMu_def, dpSgdCltMu_def, Real.sqrt_mul (Nat.cast_nonneg T), mul_assoc]

private lemma hasDerivAt_sq_id (t : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
  have h : HasDerivAt (fun x : ℝ ↦ x * x) (1 * t + t * 1) t :=
    (hasDerivAt_id t).mul (hasDerivAt_id t)
  convert h using 1
  · ext x; ring
  · ring

private lemma hasDerivAt_cube_id (t : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ 2) t := by
  have h : HasDerivAt (fun x : ℝ ↦ x ^ 2 * x) ((2 * t) * t + t ^ 2 * 1) t :=
    (hasDerivAt_sq_id t).mul (hasDerivAt_id t)
  convert h using 1
  · ext x; ring
  · ring

private lemma log_one_add_le_cubic {u : ℝ} (hu : -1 < u) :
    Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  have hderiv : ∀ t ∈ Set.Icc (min 0 u) (max 0 u),
      HasDerivAt (fun x ↦ x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x))
        (t ^ 3 / (1 + t)) t := by
    intro t ht
    have ht1 : -1 < t := by
      have : min 0 u ≤ t := ht.1
      linarith [lt_min (show (-1 : ℝ) < 0 by norm_num) hu]
    have h1t : 0 < 1 + t := by linarith
    have hd1 : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2 + x ^ 3 / 3) (1 - t + t ^ 2) t := by
      have h := ((hasDerivAt_id t).sub ((hasDerivAt_sq_id t).div_const 2)).add
        ((hasDerivAt_cube_id t).div_const 3)
      convert h using 1
      · ext x; simp [Pi.add_apply, Pi.sub_apply]
      · ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1t.ne'
    have hsub := hd1.sub hd2
    convert hsub using 1
    field_simp [h1t.ne']; ring
  rcases le_total 0 u with hu0 | hu0
  · have hmono : MonotoneOn (fun x ↦ x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x))
        (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_ (ContinuousOn.log (continuousOn_const.add continuousOn_id) ?_)
        · exact ((continuousOn_id.sub ((continuousOn_id.pow 2).div_const 2)).add
            ((continuousOn_id.pow 3).div_const 3))
        · intro x hx
          exact (by linarith [hx.1] : (0 : ℝ) < 1 + x).ne'
      · intro x hx
        rw [interior_Icc] at hx
        have hmem : x ∈ Set.Icc (min 0 u) (max 0 u) := by
          rw [min_eq_left hu0, max_eq_right hu0]; exact ⟨hx.1.le, hx.2.le⟩
        exact (hderiv x hmem).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hmem : x ∈ Set.Icc (min 0 u) (max 0 u) := by
          rw [min_eq_left hu0, max_eq_right hu0]; exact ⟨hx.1.le, hx.2.le⟩
        rw [(hderiv x hmem).deriv]
        exact div_nonneg (pow_nonneg hx.1.le 3) (by linarith [hx.1])
    have hval := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero, Real.log_one] at hval
    linarith
  · have hanti : AntitoneOn (fun x ↦ x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x))
        (Set.Icc u 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u 0) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_ (ContinuousOn.log (continuousOn_const.add continuousOn_id) ?_)
        · exact ((continuousOn_id.sub ((continuousOn_id.pow 2).div_const 2)).add
            ((continuousOn_id.pow 3).div_const 3))
        · intro x hx
          exact (by linarith [hx.1] : (0 : ℝ) < 1 + x).ne'
      · intro x hx
        rw [interior_Icc] at hx
        have hmem : x ∈ Set.Icc (min 0 u) (max 0 u) := by
          rw [min_eq_right hu0, max_eq_left hu0]; exact ⟨hx.1.le, hx.2.le⟩
        exact (hderiv x hmem).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hmem : x ∈ Set.Icc (min 0 u) (max 0 u) := by
          rw [min_eq_right hu0, max_eq_left hu0]; exact ⟨hx.1.le, hx.2.le⟩
        rw [(hderiv x hmem).deriv]
        have hx3 : x ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hx.2.le
        exact div_nonpos_of_nonpos_of_nonneg hx3 (by linarith [hx.1])
    have hval := hanti ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero, Real.log_one] at hval
    linarith

private lemma two_thirds_abs_cubic_le_log_one_add {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    u - u ^ 2 / 2 - 2 / 3 * |u| ^ 3 ≤ Real.log (1 + u) := by
  rcases le_total 0 u with hu0 | hu0
  · have hmono : MonotoneOn (fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2)) (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
      · refine (ContinuousOn.log (continuousOn_const.add continuousOn_id) ?_).sub ?_
        · intro x hx
          exact (by linarith [hx.1] : (0 : ℝ) < 1 + x).ne'
        · exact continuousOn_id.sub ((continuousOn_id.pow 2).div_const 2)
      · intro x hx
        rw [interior_Icc] at hx
        have h1x : 0 < 1 + x := by linarith [hx.1]
        have hd1 : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z)) (1 / (1 + x)) x := by
          simpa using ((hasDerivAt_id x).const_add 1).log h1x.ne'
        have hd2 : HasDerivAt (fun z : ℝ ↦ z - z ^ 2 / 2) (1 - x) x := by
          have h := (hasDerivAt_id x).sub ((hasDerivAt_sq_id x).div_const 2)
          convert h using 1
          · ext z; simp [Pi.sub_apply]
          · ring
        have hsub := hd1.sub hd2
        convert hsub.differentiableAt.differentiableWithinAt using 1
      · intro x hx
        rw [interior_Icc] at hx
        have h1x : 0 < 1 + x := by linarith [hx.1]
        have hd1 : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z)) (1 / (1 + x)) x := by
          simpa using ((hasDerivAt_id x).const_add 1).log h1x.ne'
        have hd2 : HasDerivAt (fun z : ℝ ↦ z - z ^ 2 / 2) (1 - x) x := by
          have h := (hasDerivAt_id x).sub ((hasDerivAt_sq_id x).div_const 2)
          convert h using 1
          · ext z; simp [Pi.sub_apply]
          · ring
        have hsub : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z) - (z - z ^ 2 / 2))
            (1 / (1 + x) - (1 - x)) x := by
          convert hd1.sub hd2 using 1
        rw [hsub.deriv]
        have hcalc : 1 / (1 + x) - (1 - x) = x ^ 2 / (1 + x) := by
          field_simp [h1x.ne']; ring
        rw [hcalc]
        exact div_nonneg (sq_nonneg x) h1x.le
    have hval := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div] at hval
    have hcub : (0 : ℝ) ≤ 2 / 3 * |u| ^ 3 := by positivity
    linarith [sub_nonneg.mp hval]
  · have hanti : AntitoneOn (fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2 + 2 / 3 * x ^ 3))
        (Set.Icc u 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u 0) ?_ ?_ ?_
      · refine (ContinuousOn.log (continuousOn_const.add continuousOn_id) ?_).sub ?_
        · intro x hx
          exact (by linarith [hx.1] : (0 : ℝ) < 1 + x).ne'
        · exact ((continuousOn_id.sub ((continuousOn_id.pow 2).div_const 2)).add
            (continuousOn_const.mul (continuousOn_id.pow 3)))
      · intro x hx
        rw [interior_Icc] at hx
        have h1x : 0 < 1 + x := by linarith [hx.1]
        have hd1 : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z)) (1 / (1 + x)) x := by
          simpa using ((hasDerivAt_id x).const_add 1).log h1x.ne'
        have hd2 : HasDerivAt (fun z : ℝ ↦ z - z ^ 2 / 2 + 2 / 3 * z ^ 3)
            (1 - x + 2 * x ^ 2) x := by
          have h := ((hasDerivAt_id x).sub ((hasDerivAt_sq_id x).div_const 2)).add
            ((hasDerivAt_cube_id x).const_mul (2 / 3))
          convert h using 1
          · ext z; simp [Pi.add_apply, Pi.sub_apply]
          · ring
        have hsub := hd1.sub hd2
        convert hsub.differentiableAt.differentiableWithinAt using 1
      · intro x hx
        rw [interior_Icc] at hx
        have h1x : 0 < 1 + x := by linarith [hx.1]
        have hd1 : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z)) (1 / (1 + x)) x := by
          simpa using ((hasDerivAt_id x).const_add 1).log h1x.ne'
        have hd2 : HasDerivAt (fun z : ℝ ↦ z - z ^ 2 / 2 + 2 / 3 * z ^ 3)
            (1 - x + 2 * x ^ 2) x := by
          have h := ((hasDerivAt_id x).sub ((hasDerivAt_sq_id x).div_const 2)).add
            ((hasDerivAt_cube_id x).const_mul (2 / 3))
          convert h using 1
          · ext z; simp [Pi.add_apply, Pi.sub_apply]
          · ring
        have hsub : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z) - (z - z ^ 2 / 2 + 2 / 3 * z ^ 3))
            (1 / (1 + x) - (1 - x + 2 * x ^ 2)) x := by
          convert hd1.sub hd2 using 1
        rw [hsub.deriv]
        have hcalc : 1 / (1 + x) - (1 - x + 2 * x ^ 2) =
            -(x ^ 2 * (1 + 2 * x)) / (1 + x) := by
          field_simp [h1x.ne']; ring
        rw [hcalc]
        have hx_gt : (-1 : ℝ) / 2 < x := by linarith [hu, hx.1]
        have h1_2x : 0 ≤ 1 + 2 * x := by linarith
        have hnum : 0 ≤ x ^ 2 * (1 + 2 * x) := mul_nonneg (sq_nonneg x) h1_2x
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) h1x.le
    have hval := hanti ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, mul_zero] at hval
    rw [abs_of_nonpos hu0]
    have hneg3 : (-u) ^ 3 = -(u ^ 3) := by ring
    linarith [sub_nonneg.mp hval]

private lemma abs_sq_log_one_add_sub_sq_le {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    |(Real.log (1 + u)) ^ 2 - u ^ 2| ≤ 6 * |u| ^ 3 := by
  have h1u : 0 < 1 + u := by linarith
  have hlog_abs : |Real.log (1 + u)| ≤ 2 * |u| := by
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg hu0]
      linarith [Real.log_le_sub_one_of_pos h1u]
    · rw [abs_of_nonpos (Real.log_nonpos h1u.le (by linarith)), abs_of_nonpos hu0]
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
      rw [Real.log_inv] at hinv
      have h12 : 1 / 2 ≤ 1 + u := by linarith
      have hdiv : (1 + u)⁻¹ - 1 ≤ 2 * (-u) := by
        rw [inv_eq_one_div, div_sub_one h1u.ne', div_le_iff₀ h1u]
        nlinarith
      linarith
  have hdiff_abs : |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
    have hup := log_one_add_le_cubic (by linarith : -1 < u)
    have hlow := two_thirds_abs_cubic_le_log_one_add hu
    rw [abs_le]
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0] at hlow
      have hlog_nn : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
      have hlog_le : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos h1u]
      rcases le_or_gt u (1 / 2) with hu12 | hu12
      · have hu3_le : u ^ 3 ≤ (1 / 2) * u ^ 2 := by nlinarith [sq_nonneg u]
        constructor <;> nlinarith [sq_nonneg u]
      · have hu_le : u ≤ 2 * u ^ 2 := by nlinarith
        constructor <;> linarith
    · rw [abs_of_nonpos hu0] at hlow
      have hneg3 : (-u) ^ 3 = -(u ^ 3) := by ring
      have hu3 : u ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hu0
      have hu2_le : -u ^ 3 ≤ (1 / 2) * u ^ 2 := by
        have : u ^ 2 * (u + 1 / 2) ≥ 0 := mul_nonneg (sq_nonneg u) (by linarith)
        linarith [show u ^ 3 = u ^ 2 * u by ring]
      constructor <;> nlinarith [sq_nonneg u]
  calc |(Real.log (1 + u)) ^ 2 - u ^ 2|
    _ = |Real.log (1 + u) - u| * |Real.log (1 + u) + u| := by
        rw [← abs_mul]; congr 1; ring
    _ ≤ (2 * u ^ 2) * (3 * |u|) := by
        refine mul_le_mul hdiff_abs ?_ (abs_nonneg _) (by positivity)
        calc |Real.log (1 + u) + u| ≤ |Real.log (1 + u)| + |u| := abs_add_le _ _
          _ ≤ 2 * |u| + |u| := add_le_add_left hlog_abs _
          _ = 3 * |u| := by ring
    _ = 6 * |u| ^ 3 := by
        rw [← sq_abs u]; ring

/-- **DP-SGD Privacy Central Limit Theorem Asymptotics (Section 4.1)**: for any
$\sigma > 0$, $\nu > 0$, and sequence of subsampling probabilities $p_T \in (0, 1)$ satisfying
$p_T \sqrt{T} \to \nu$ as $T \to \infty$, the privacy-CLT effective Gaussian parameter of
$(p_T G_{1/\sigma} + (1 - p_T)\mathrm{id})^{\otimes T}$ converges to
$\mu = \nu \sqrt{e^{1/\sigma^2} - 1}$. -/
theorem tendsto_cltGaussianParam_dpSgd {σ ν : ℝ} (hσ : 0 < σ) (hν : 0 < ν)
    {p : ℕ → ℝ} (hp_mem : ∀ T : ℕ, p T ∈ Set.Ioo 0 1)
    (hp_lim : Tendsto (fun T : ℕ ↦ p T * √(T : ℝ)) atTop (𝓝 ν)) :
    Tendsto (fun T : ℕ ↦
      cltGaussianParam (fun _ : Fin T ↦ subsampleTradeOff (p T) (gaussianTradeOff (1 / σ))))
      atTop (𝓝 (dpSgdCltMu ν σ)) := by
  let μ₁ : ℝ := 1 / σ
  have hμ₁ : 0 < μ₁ := one_div_pos.mpr hσ
  let W : ℝ → ℝ := fun z ↦ Real.exp (μ₁ * z - μ₁ ^ 2 / 2) - 1
  have hW_eq : ∀ z : ℝ, W z = Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) - 1 := fun z ↦ by
    dsimp only [W]
    rw [← Real.exp_add]
    congr 2; ring
  have hW_int1 : Integrable W (gaussianReal 0 1) := by
    have : W = fun z ↦ Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) - 1 := funext hW_eq
    rw [this]
    exact ((integrable_exp_mul_gaussianReal μ₁).const_mul _).sub (integrable_const 1)
  have hW_mean : ∫ z, W z ∂(gaussianReal 0 1) = 0 := by
    have : W = fun z ↦ Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) - 1 := funext hW_eq
    rw [this, integral_sub ((integrable_exp_mul_gaussianReal μ₁).const_mul _) (integrable_const 1),
      integral_const_mul, gaussian_exp_integral μ₁, integral_const, probReal_univ, smul_eq_mul,
      mul_one, ← Real.exp_add]
    have hzero : -μ₁ ^ 2 / 2 + μ₁ ^ 2 / 2 = 0 := by ring
    rw [hzero, Real.exp_zero, sub_self]
  have hW2_eq : ∀ z : ℝ, W z ^ 2 =
      Real.exp (-μ₁ ^ 2) * Real.exp ((2 * μ₁) * z) -
        2 * Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) + 1 := fun z ↦ by
    rw [hW_eq z]
    calc (Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) - 1) ^ 2
      _ = (Real.exp (-μ₁ ^ 2 / 2) * Real.exp (-μ₁ ^ 2 / 2)) *
            (Real.exp (μ₁ * z) * Real.exp (μ₁ * z)) -
            2 * Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) + 1 := by ring
      _ = Real.exp (-μ₁ ^ 2) * Real.exp ((2 * μ₁) * z) -
            2 * Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) + 1 := by
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf
  have hW_int2 : Integrable (fun z ↦ W z ^ 2) (gaussianReal 0 1) := by
    have : (fun z ↦ W z ^ 2) = fun z ↦
        Real.exp (-μ₁ ^ 2) * Real.exp ((2 * μ₁) * z) -
          2 * Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) + 1 := funext hW2_eq
    rw [this]
    exact (((integrable_exp_mul_gaussianReal (2 * μ₁)).const_mul _).sub
      ((integrable_exp_mul_gaussianReal μ₁).const_mul _)).add (integrable_const 1)
  have hW_var : ∫ z, W z ^ 2 ∂(gaussianReal 0 1) = Real.exp (1 / σ ^ 2) - 1 := by
    have hfn : (fun z ↦ W z ^ 2) = fun z ↦
        (Real.exp (-μ₁ ^ 2) * Real.exp ((2 * μ₁) * z) -
          2 * Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z)) + 1 :=
      funext hW2_eq
    rw [hfn,
      integral_add (f := fun z ↦ Real.exp (-μ₁ ^ 2) * Real.exp ((2 * μ₁) * z) -
        2 * Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z)) (g := fun _ ↦ (1 : ℝ))
        (((integrable_exp_mul_gaussianReal (2 * μ₁)).const_mul _).sub
          ((integrable_exp_mul_gaussianReal μ₁).const_mul _)) (integrable_const 1),
      integral_sub ((integrable_exp_mul_gaussianReal (2 * μ₁)).const_mul _)
        ((integrable_exp_mul_gaussianReal μ₁).const_mul _),
      integral_const_mul, integral_const_mul, gaussian_exp_integral (2 * μ₁),
      gaussian_exp_integral μ₁, integral_const, probReal_univ, smul_eq_mul, mul_one,
      mul_assoc 2, ← Real.exp_add, ← Real.exp_add]
    have h1 : -μ₁ ^ 2 + (2 * μ₁) ^ 2 / 2 = 1 / σ ^ 2 := by
      dsimp only [μ₁]; field_simp [hσ.ne']; ring
    have h2 : -μ₁ ^ 2 / 2 + μ₁ ^ 2 / 2 = 0 := by ring
    rw [h1, h2, Real.exp_zero]
    ring
  let B3 : ℝ → ℝ := fun z ↦ (Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) + 1) ^ 3
  have hB3_eq : ∀ z : ℝ, B3 z =
      Real.exp (-3 * μ₁ ^ 2 / 2) * Real.exp ((3 * μ₁) * z) +
        3 * Real.exp (-μ₁ ^ 2) * Real.exp ((2 * μ₁) * z) +
        3 * Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) + 1 := fun z ↦ by
    dsimp only [B3]
    calc (Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) + 1) ^ 3
      _ = (Real.exp (-μ₁ ^ 2 / 2) * Real.exp (-μ₁ ^ 2 / 2) * Real.exp (-μ₁ ^ 2 / 2)) *
            (Real.exp (μ₁ * z) * Real.exp (μ₁ * z) * Real.exp (μ₁ * z)) +
            3 * (Real.exp (-μ₁ ^ 2 / 2) * Real.exp (-μ₁ ^ 2 / 2)) *
              (Real.exp (μ₁ * z) * Real.exp (μ₁ * z)) +
            3 * Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) + 1 := by ring
      _ = Real.exp (-3 * μ₁ ^ 2 / 2) * Real.exp ((3 * μ₁) * z) +
            3 * Real.exp (-μ₁ ^ 2) * Real.exp ((2 * μ₁) * z) +
            3 * Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) + 1 := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          ring_nf
  have hB3_int : Integrable B3 (gaussianReal 0 1) := by
    have : B3 = fun z ↦
        Real.exp (-3 * μ₁ ^ 2 / 2) * Real.exp ((3 * μ₁) * z) +
          3 * Real.exp (-μ₁ ^ 2) * Real.exp ((2 * μ₁) * z) +
          3 * Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) + 1 := funext hB3_eq
    rw [this]
    exact ((((integrable_exp_mul_gaussianReal (3 * μ₁)).const_mul _).add
      ((integrable_exp_mul_gaussianReal (2 * μ₁)).const_mul _)).add
      ((integrable_exp_mul_gaussianReal μ₁).const_mul _)).add (integrable_const 1)
  have hW_int3 : Integrable (fun z ↦ |W z| ^ 3) (gaussianReal 0 1) := by
    refine Integrable.mono' hB3_int ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
    · have hcont_W : Continuous W :=
        (Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub continuous_const)).sub
          continuous_const
      exact (hcont_W.abs.pow 3).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
      have habs : |W z| ≤ Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) + 1 := by
        rw [hW_eq z]
        calc |Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) - 1|
          _ ≤ |Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z)| + |1| := abs_sub _ _
          _ = Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) + 1 := by
              rw [abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)), abs_one]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 3
  let M3 : ℝ := ∫ z, |W z| ^ 3 ∂(gaussianReal 0 1)
  have hM3_nonneg : 0 ≤ M3 := integral_nonneg fun z ↦ pow_nonneg (abs_nonneg _) 3
  let c : ℝ := Real.exp (1 / σ ^ 2) - 1
  have hc_pos : 0 < c := by
    dsimp only [c]
    have : 0 < 1 / σ ^ 2 := div_pos zero_lt_one (sq_pos_of_pos hσ)
    linarith [Real.one_lt_exp_iff.mpr this]
  have hderiv_sub : ∀ (q : ℝ), q ∈ Set.Ioo 0 1 → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      -deriv (subsampleTradeOff q (gaussianTradeOff μ₁)) x =
        1 + q * W ((gaussianReal 0 1).quantile (1 - x)) := by
    intro q hq x hx
    have heq : subsampleTradeOff q (gaussianTradeOff μ₁) =ᶠ[𝓝 x]
        fun y ↦ q * gaussianTradeOff μ₁ y + (1 - q) * (1 - y) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact subsampleTradeOff_of_mem_Icc q (gaussianTradeOff μ₁) ⟨hy.1.le, hy.2.le⟩
    have hd_g : HasDerivAt (gaussianTradeOff μ₁) (deriv (gaussianTradeOff μ₁) x) x := by
      have heq_g : gaussianTradeOff μ₁ =ᶠ[𝓝 x]
          fun z ↦ cdf (gaussianReal 0 1) (√2 * Real.erfInv (1 - 2 * z) - μ₁) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
        rw [gaussianTradeOff_apply_of_mem_Ioo hμ₁.le hz,
          quantile_gaussianReal_zero_one ⟨sub_pos.mpr hz.2, sub_lt_self 1 hz.1⟩,
          show 2 * (1 - z) - 1 = 1 - 2 * z by ring]
      refine (DifferentiableAt.congr_of_eventuallyEq ?_ heq_g).hasDerivAt
      have hy_mem : 1 - 2 * x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hd1 : HasDerivAt (fun z : ℝ ↦ 1 - 2 * z) (-2) x := by
        simpa using ((hasDerivAt_id x).const_mul 2).const_sub 1
      have hd2 := (((Real.hasDerivAt_erfInv hy_mem).comp x hd1).const_mul √2).sub_const μ₁
      exact ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp x hd2).differentiableAt
    have hd_lin : HasDerivAt (fun y : ℝ ↦ q * gaussianTradeOff μ₁ y + (1 - q) * (1 - y))
        (q * deriv (gaussianTradeOff μ₁) x + (1 - q) * (-1)) x := by
      have h := (hd_g.const_mul q).add (((hasDerivAt_id x).const_sub 1).const_mul (1 - q))
      convert h using 1
      ext y; simp [Pi.add_apply]
    rw [heq.deriv_eq, hd_lin.deriv, deriv_gaussianTradeOff_of_mem_Ioo hμ₁.le hx]
    dsimp only [W]
    ring
  have hcov : ∀ (F : ℝ → ℝ), Continuous F →
      ∫ x in Set.Ioo 0 1, F (W ((gaussianReal 0 1).quantile (1 - x))) =
        ∫ z, F (W z) ∂(gaussianReal 0 1) := by
    intro F hF
    have hcongr : EqOn (fun x ↦ F (W ((gaussianReal 0 1).quantile (1 - x))))
        (fun x ↦ F (W (-(gaussianReal 0 1).quantile x))) (Set.Ioo 0 1) := by
      intro x hx
      dsimp only
      have hq1 : (gaussianReal 0 1).quantile (1 - x) = -(gaussianReal 0 1).quantile x := by
        rw [quantile_gaussianReal_zero_one ⟨sub_pos.mpr hx.2, sub_lt_self 1 hx.1⟩,
          quantile_gaussianReal_zero_one hx, show 2 * (1 - x) - 1 = -(2 * x - 1) by ring,
          Real.erfInv_neg, mul_neg]
      rw [hq1]
    have hcont_W : Continuous W :=
      (Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub continuous_const)).sub
        continuous_const
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
    have hmap1 : ∫ x in Set.Ioo 0 1, F (W (-(gaussianReal 0 1).quantile x)) =
        ∫ z, F (W (-z)) ∂(gaussianReal 0 1) := by
      conv_rhs => rw [← Measure.map_quantile_volume_Ioo (gaussianReal 0 1)]
      exact (integral_map (Measure.measurable_quantile _).aemeasurable
        (hF.comp (hcont_W.comp continuous_neg)).aestronglyMeasurable).symm
    rw [hmap1]
    have hneg_map : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg, neg_zero]
    conv_rhs => rw [← hneg_map]
    exact (integral_map measurable_neg.aemeasurable (hF.comp hcont_W).aestronglyMeasurable).symm
  have hkl_est : ∀ {q : ℝ}, 0 < q → q ≤ 1 / 2 →
      |klTradeOff (subsampleTradeOff q (gaussianTradeOff μ₁)) - (1 / 2) * q ^ 2 * c| ≤
        (2 / 3) * q ^ 3 * M3 := by
    intro q hq0 hq12
    have hq_mem : q ∈ Set.Ioo 0 1 := ⟨hq0, by linarith⟩
    have hcongr_kl : EqOn
        (fun x ↦ Real.log (-deriv (subsampleTradeOff q (gaussianTradeOff μ₁)) x))
        (fun x ↦ Real.log (1 + q * W ((gaussianReal 0 1).quantile (1 - x))))
        (Set.Ioo 0 1) := fun x hx ↦ by
      dsimp only
      rw [hderiv_sub q hq_mem x hx]
    rw [klTradeOff_def, setIntegral_congr_fun measurableSet_Ioo hcongr_kl]
    let φ : ℝ → ℝ := fun w ↦ Real.log (max (1 + q * w) (1 / 2))
    have hφ_cont : Continuous φ :=
      Real.continuousOn_log.comp_continuous
        ((continuous_const.add (continuous_const.mul continuous_id)).max continuous_const)
        (fun w ↦ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)).ne')
    have hφ_eq : ∀ z : ℝ, φ (W z) = Real.log (1 + q * W z) := fun z ↦ by
      dsimp only [φ]
      have hw_gt : -1 < W z := by dsimp only [W]; linarith [Real.exp_pos (μ₁ * z - μ₁ ^ 2 / 2)]
      have h12 : 1 / 2 ≤ 1 + q * W z := by nlinarith
      rw [max_eq_left h12]
    have hcov_log : ∫ x in Set.Ioo 0 1, Real.log (1 + q * W ((gaussianReal 0 1).quantile (1 - x))) =
        ∫ z, Real.log (1 + q * W z) ∂(gaussianReal 0 1) := by
      have h1 : EqOn (fun x ↦ Real.log (1 + q * W ((gaussianReal 0 1).quantile (1 - x))))
          (fun x ↦ φ (W ((gaussianReal 0 1).quantile (1 - x)))) (Set.Ioo 0 1) :=
        fun x _ ↦ (hφ_eq ((gaussianReal 0 1).quantile (1 - x))).symm
      rw [setIntegral_congr_fun measurableSet_Ioo h1, hcov φ hφ_cont]
      exact integral_congr_ae (Filter.Eventually.of_forall hφ_eq)
    rw [hcov_log]
    have hint_log : Integrable (fun z ↦ Real.log (1 + q * W z)) (gaussianReal 0 1) := by
      refine Integrable.mono' (hW_int1.abs.const_mul (2 * q)) ?_
        (Filter.Eventually.of_forall fun z ↦ ?_)
      · have h_eq : (fun z ↦ Real.log (1 + q * W z)) = fun z ↦ φ (W z) :=
          funext fun z ↦ (hφ_eq z).symm
        rw [h_eq]
        have hcont_W : Continuous W :=
          (Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub continuous_const)).sub
            continuous_const
        exact (hφ_cont.comp hcont_W).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        have hw_gt : -1 < W z := by dsimp only [W]; linarith [Real.exp_pos (μ₁ * z - μ₁ ^ 2 / 2)]
        have h12 : -(1 / 2 : ℝ) ≤ q * W z := by nlinarith
        have habs_u : |q * W z| = q * |W z| := by rw [abs_mul, abs_of_pos hq0]
        have h1u : 0 < 1 + q * W z := by linarith
        have hlog_abs : |Real.log (1 + q * W z)| ≤ 2 * |q * W z| := by
          rcases le_total 0 (q * W z) with hu0 | hu0
          · rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg hu0]
            linarith [Real.log_le_sub_one_of_pos h1u]
          · rw [abs_of_nonpos (Real.log_nonpos h1u.le (by linarith)), abs_of_nonpos hu0]
            have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
            rw [Real.log_inv] at hinv
            have hdiv : (1 + q * W z)⁻¹ - 1 ≤ 2 * (-(q * W z)) := by
              rw [inv_eq_one_div, div_sub_one h1u.ne', div_le_iff₀ h1u]
              nlinarith
            linarith
        rw [habs_u] at hlog_abs
        linarith
    have hpoly_int : Integrable
        (fun z ↦ q * W z - (1 / 2) * q ^ 2 * W z ^ 2) (gaussianReal 0 1) :=
      (hW_int1.const_mul q).sub (hW_int2.const_mul ((1 / 2) * q ^ 2))
    have hpoly_val : ∫ z, (q * W z - (1 / 2) * q ^ 2 * W z ^ 2) ∂(gaussianReal 0 1) =
        -(1 / 2) * q ^ 2 * c := by
      rw [integral_sub (hW_int1.const_mul q) (hW_int2.const_mul ((1 / 2) * q ^ 2)),
        integral_const_mul, integral_const_mul, hW_mean, hW_var]
      dsimp only [c]; ring
    have hdiff_int := hint_log.sub hpoly_int
    have hpt : ∀ z : ℝ,
        |Real.log (1 + q * W z) - (q * W z - (1 / 2) * q ^ 2 * W z ^ 2)| ≤
          (2 / 3) * q ^ 3 * |W z| ^ 3 := fun z ↦ by
      have hw_gt : -1 < W z := by dsimp only [W]; linarith [Real.exp_pos (μ₁ * z - μ₁ ^ 2 / 2)]
      have h12 : -(1 / 2 : ℝ) ≤ q * W z := by nlinarith
      have hup := log_one_add_le_cubic (by linarith : -1 < q * W z)
      have hlow := two_thirds_abs_cubic_le_log_one_add h12
      rw [abs_mul, abs_of_pos hq0] at hlow
      have hq3 : 0 ≤ q ^ 3 := pow_nonneg hq0.le 3
      rw [abs_le]
      rcases le_total 0 (W z) with hw0 | hw0
      · have hw3_nonneg : 0 ≤ (q * W z) ^ 3 := pow_nonneg (mul_nonneg hq0.le hw0) 3
        rw [abs_of_nonneg hw0] at hlow ⊢
        constructor <;> nlinarith [pow_nonneg hw0 3]
      · have hw3_nonpos : (q * W z) ^ 3 ≤ 0 :=
          Odd.pow_nonpos (by decide) (mul_nonpos_of_nonneg_of_nonpos hq0.le hw0)
        rw [abs_of_nonpos hw0] at hlow ⊢
        have heq3 : (-W z) ^ 3 = -(W z ^ 3) := by ring
        have hq3_eq : (q * W z) ^ 3 = q ^ 3 * W z ^ 3 := by ring
        constructor <;> nlinarith [heq3, hq3_eq]
    calc |-(∫ z, Real.log (1 + q * W z) ∂(gaussianReal 0 1)) - (1 / 2) * q ^ 2 * c|
      _ = |∫ z, (Real.log (1 + q * W z) - (q * W z - (1 / 2) * q ^ 2 * W z ^ 2))
            ∂(gaussianReal 0 1)| := by
          rw [integral_sub hint_log hpoly_int, hpoly_val, ← abs_neg]
          congr 1; ring
      _ ≤ ∫ z, |Real.log (1 + q * W z) - (q * W z - (1 / 2) * q ^ 2 * W z ^ 2)|
            ∂(gaussianReal 0 1) := abs_integral_le_integral_abs
      _ ≤ ∫ z, (2 / 3) * q ^ 3 * |W z| ^ 3 ∂(gaussianReal 0 1) :=
          integral_mono hdiff_int.abs (hW_int3.const_mul ((2 / 3) * q ^ 3)) hpt
      _ = (2 / 3) * q ^ 3 * M3 := by
          rw [integral_const_mul]
  have hkap_est : ∀ {q : ℝ}, 0 < q → q ≤ 1 / 2 →
      |kappa2TradeOff (subsampleTradeOff q (gaussianTradeOff μ₁)) - q ^ 2 * c| ≤
        6 * q ^ 3 * M3 := by
    intro q hq0 hq12
    have hq_mem : q ∈ Set.Ioo 0 1 := ⟨hq0, by linarith⟩
    have hcongr_kap : EqOn
        (fun x ↦ (Real.log (-deriv (subsampleTradeOff q (gaussianTradeOff μ₁)) x)) ^ 2)
        (fun x ↦ (Real.log (1 + q * W ((gaussianReal 0 1).quantile (1 - x)))) ^ 2)
        (Set.Ioo 0 1) := fun x hx ↦ by
      dsimp only
      rw [hderiv_sub q hq_mem x hx]
    rw [kappa2TradeOff_def, setIntegral_congr_fun measurableSet_Ioo hcongr_kap]
    let φ2 : ℝ → ℝ := fun w ↦ (Real.log (max (1 + q * w) (1 / 2))) ^ 2
    have hφ2_cont : Continuous φ2 :=
      (Real.continuousOn_log.comp_continuous
        ((continuous_const.add (continuous_const.mul continuous_id)).max continuous_const)
        (fun w ↦ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)).ne')).pow 2
    have hφ2_eq : ∀ z : ℝ, φ2 (W z) = (Real.log (1 + q * W z)) ^ 2 := fun z ↦ by
      dsimp only [φ2]
      have hw_gt : -1 < W z := by dsimp only [W]; linarith [Real.exp_pos (μ₁ * z - μ₁ ^ 2 / 2)]
      have h12 : 1 / 2 ≤ 1 + q * W z := by nlinarith
      rw [max_eq_left h12]
    have hcov_log2 :
        ∫ x in Set.Ioo 0 1, (Real.log (1 + q * W ((gaussianReal 0 1).quantile (1 - x)))) ^ 2 =
          ∫ z, (Real.log (1 + q * W z)) ^ 2 ∂(gaussianReal 0 1) := by
      have h1 : EqOn (fun x ↦ (Real.log (1 + q * W ((gaussianReal 0 1).quantile (1 - x)))) ^ 2)
          (fun x ↦ φ2 (W ((gaussianReal 0 1).quantile (1 - x)))) (Set.Ioo 0 1) :=
        fun x _ ↦ (hφ2_eq ((gaussianReal 0 1).quantile (1 - x))).symm
      rw [setIntegral_congr_fun measurableSet_Ioo h1, hcov φ2 hφ2_cont]
      exact integral_congr_ae (Filter.Eventually.of_forall hφ2_eq)
    rw [hcov_log2]
    have hint_log2 : Integrable (fun z ↦ (Real.log (1 + q * W z)) ^ 2) (gaussianReal 0 1) := by
      refine Integrable.mono' (hW_int2.const_mul (4 * q ^ 2)) ?_
        (Filter.Eventually.of_forall fun z ↦ ?_)
      · have h_eq : (fun z ↦ (Real.log (1 + q * W z)) ^ 2) = fun z ↦ φ2 (W z) :=
          funext fun z ↦ (hφ2_eq z).symm
        rw [h_eq]
        have hcont_W : Continuous W :=
          (Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub continuous_const)).sub
            continuous_const
        exact (hφ2_cont.comp hcont_W).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hw_gt : -1 < W z := by dsimp only [W]; linarith [Real.exp_pos (μ₁ * z - μ₁ ^ 2 / 2)]
        have h12 : -(1 / 2 : ℝ) ≤ q * W z := by nlinarith
        have h1u : 0 < 1 + q * W z := by linarith
        have hlog_abs : |Real.log (1 + q * W z)| ≤ 2 * |q * W z| := by
          rcases le_total 0 (q * W z) with hu0 | hu0
          · rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg hu0]
            linarith [Real.log_le_sub_one_of_pos h1u]
          · rw [abs_of_nonpos (Real.log_nonpos h1u.le (by linarith)), abs_of_nonpos hu0]
            have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
            rw [Real.log_inv] at hinv
            have hdiv : (1 + q * W z)⁻¹ - 1 ≤ 2 * (-(q * W z)) := by
              rw [inv_eq_one_div, div_sub_one h1u.ne', div_le_iff₀ h1u]
              nlinarith
            linarith
        have hsq : (Real.log (1 + q * W z)) ^ 2 ≤ (2 * |q * W z|) ^ 2 := by
          rw [← sq_abs (Real.log (1 + q * W z))]
          exact pow_le_pow_left₀ (abs_nonneg _) hlog_abs 2
        calc (Real.log (1 + q * W z)) ^ 2
          _ ≤ (2 * |q * W z|) ^ 2 := hsq
          _ = 4 * q ^ 2 * W z ^ 2 := by
              rw [mul_pow, sq_abs, mul_pow]; ring
    have hq2_int : Integrable (fun z ↦ q ^ 2 * W z ^ 2) (gaussianReal 0 1) :=
      hW_int2.const_mul (q ^ 2)
    have hq2_val : ∫ z, q ^ 2 * W z ^ 2 ∂(gaussianReal 0 1) = q ^ 2 * c := by
      rw [integral_const_mul, hW_var]
    have hdiff2_int := hint_log2.sub hq2_int
    have hpt2 : ∀ z : ℝ,
        |(Real.log (1 + q * W z)) ^ 2 - q ^ 2 * W z ^ 2| ≤ 6 * q ^ 3 * |W z| ^ 3 := fun z ↦ by
      have hw_gt : -1 < W z := by dsimp only [W]; linarith [Real.exp_pos (μ₁ * z - μ₁ ^ 2 / 2)]
      have h12 : -(1 / 2 : ℝ) ≤ q * W z := by nlinarith
      have hb := abs_sq_log_one_add_sub_sq_le h12
      have hq3 : |q * W z| ^ 3 = q ^ 3 * |W z| ^ 3 := by
        rw [abs_mul, abs_of_pos hq0, mul_pow]
      have hsq : (q * W z) ^ 2 = q ^ 2 * W z ^ 2 := by ring
      rw [hsq, hq3, ← mul_assoc] at hb
      exact hb
    calc |∫ z, (Real.log (1 + q * W z)) ^ 2 ∂(gaussianReal 0 1) - q ^ 2 * c|
      _ = |∫ z, ((Real.log (1 + q * W z)) ^ 2 - q ^ 2 * W z ^ 2) ∂(gaussianReal 0 1)| := by
          rw [integral_sub hint_log2 hq2_int, hq2_val]
      _ ≤ ∫ z, |(Real.log (1 + q * W z)) ^ 2 - q ^ 2 * W z ^ 2| ∂(gaussianReal 0 1) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, 6 * q ^ 3 * |W z| ^ 3 ∂(gaussianReal 0 1) :=
          integral_mono hdiff2_int.abs (hW_int3.const_mul (6 * q ^ 3)) hpt2
      _ = 6 * q ^ 3 * M3 := by
          rw [integral_const_mul]
  have hp_zero : Tendsto p atTop (𝓝 0) := by
    have hsqrt_top : Tendsto (fun T : ℕ ↦ √(T : ℝ)) atTop atTop := by
      simp_rw [Real.sqrt_eq_rpow]
      exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    have hdiv := hp_lim.div_atTop hsqrt_top
    refine Tendsto.congr' ?_ hdiv
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hsq_ne : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
    simp [mul_div_cancel_right₀ _ hsq_ne]
  have hkl_ratio : Tendsto (fun T : ℕ ↦
      klTradeOff (subsampleTradeOff (p T) (gaussianTradeOff μ₁)) / (p T) ^ 2)
      atTop (𝓝 ((1 / 2) * c)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have hp_ev : ∀ᶠ T : ℕ in atTop, p T ≤ 1 / 2 := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hp_zero (1 / 2) (by norm_num)
      refine eventually_atTop.mpr ⟨N, fun T hT ↦ ?_⟩
      have hdist := hN T hT
      rw [Real.dist_eq, sub_zero, abs_of_pos (hp_mem T).1] at hdist
      linarith
    have hp_err : ∀ᶠ T : ℕ in atTop, (2 / 3) * M3 * p T < ε := by
      rcases eq_or_lt_of_le hM3_nonneg with hM0 | hMpos
      · exact Eventually.of_forall fun T ↦ by simp [← hM0, hε]
      · have hδ_pos : 0 < ε / ((2 / 3) * M3) := div_pos hε (by positivity)
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hp_zero _ hδ_pos
        refine eventually_atTop.mpr ⟨N, fun T hT ↦ ?_⟩
        have hdist := hN T hT
        rw [Real.dist_eq, sub_zero, abs_of_pos (hp_mem T).1] at hdist
        exact (lt_div_iff₀' (by positivity : 0 < (2 / 3) * M3)).mp hdist
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hp_ev.and hp_err)
    refine ⟨N, fun T hT ↦ ?_⟩
    obtain ⟨hp12, herr⟩ := hN T hT
    have hp0 : 0 < p T := (hp_mem T).1
    have hp2_pos : 0 < (p T) ^ 2 := sq_pos_of_pos hp0
    rw [Real.dist_eq]
    have h1 := hkl_est hp0 hp12
    calc |klTradeOff (subsampleTradeOff (p T) (gaussianTradeOff μ₁)) / (p T) ^ 2 - (1 / 2) * c|
      _ = |klTradeOff (subsampleTradeOff (p T) (gaussianTradeOff μ₁)) - (1 / 2) * (p T) ^ 2 * c| /
            (p T) ^ 2 := by
          rw [div_sub' hp2_pos.ne', abs_div, abs_of_pos hp2_pos]
          congr 2; ring
      _ ≤ ((2 / 3) * (p T) ^ 3 * M3) / (p T) ^ 2 :=
          div_le_div_of_nonneg_right h1 hp2_pos.le
      _ = (2 / 3) * M3 * p T := by field_simp [hp0.ne']
      _ < ε := herr
  have hkap_ratio : Tendsto (fun T : ℕ ↦
      kappa2TradeOff (subsampleTradeOff (p T) (gaussianTradeOff μ₁)) / (p T) ^ 2)
      atTop (𝓝 c) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have hp_ev : ∀ᶠ T : ℕ in atTop, p T ≤ 1 / 2 := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hp_zero (1 / 2) (by norm_num)
      refine eventually_atTop.mpr ⟨N, fun T hT ↦ ?_⟩
      have hdist := hN T hT
      rw [Real.dist_eq, sub_zero, abs_of_pos (hp_mem T).1] at hdist
      linarith
    have hp_err : ∀ᶠ T : ℕ in atTop, 6 * M3 * p T < ε := by
      rcases eq_or_lt_of_le hM3_nonneg with hM0 | hMpos
      · exact Eventually.of_forall fun T ↦ by simp [← hM0, hε]
      · have hδ_pos : 0 < ε / (6 * M3) := div_pos hε (by positivity)
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hp_zero _ hδ_pos
        refine eventually_atTop.mpr ⟨N, fun T hT ↦ ?_⟩
        have hdist := hN T hT
        rw [Real.dist_eq, sub_zero, abs_of_pos (hp_mem T).1] at hdist
        exact (lt_div_iff₀' (by positivity : 0 < 6 * M3)).mp hdist
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hp_ev.and hp_err)
    refine ⟨N, fun T hT ↦ ?_⟩
    obtain ⟨hp12, herr⟩ := hN T hT
    have hp0 : 0 < p T := (hp_mem T).1
    have hp2_pos : 0 < (p T) ^ 2 := sq_pos_of_pos hp0
    rw [Real.dist_eq]
    have h1 := hkap_est hp0 hp12
    calc |kappa2TradeOff (subsampleTradeOff (p T) (gaussianTradeOff μ₁)) / (p T) ^ 2 - c|
      _ = |kappa2TradeOff (subsampleTradeOff (p T) (gaussianTradeOff μ₁)) - (p T) ^ 2 * c| /
            (p T) ^ 2 := by
          rw [div_sub' hp2_pos.ne', abs_div, abs_of_pos hp2_pos]
      _ ≤ (6 * (p T) ^ 3 * M3) / (p T) ^ 2 :=
          div_le_div_of_nonneg_right h1 hp2_pos.le
      _ = 6 * M3 * p T := by field_simp [hp0.ne']
      _ < ε := herr
  have hnum : Tendsto (fun T : ℕ ↦
      2 * (klTradeOff (subsampleTradeOff (p T) (gaussianTradeOff μ₁)) / (p T) ^ 2) *
        (p T * √(T : ℝ))) atTop (𝓝 (ν * c)) := by
    have h := (hkl_ratio.const_mul 2).mul hp_lim
    convert h using 2
    ring
  have hden : Tendsto (fun T : ℕ ↦
      √(kappa2TradeOff (subsampleTradeOff (p T) (gaussianTradeOff μ₁)) / (p T) ^ 2))
      atTop (𝓝 √c) :=
    (Continuous.tendsto Real.continuous_sqrt c).comp hkap_ratio
  have hquot := hnum.div hden (Real.sqrt_pos.mpr hc_pos).ne'
  have hlim_eq : (ν * c) / √c = dpSgdCltMu ν σ := by
    rw [dpSgdCltMu_def]
    have hsq : √c ^ 2 = c := Real.sq_sqrt hc_pos.le
    calc (ν * c) / √c = (ν * (√c ^ 2)) / √c := by rw [hsq]
      _ = ν * √c := by field_simp [(Real.sqrt_pos.mpr hc_pos).ne']
  rw [hlim_eq] at hquot
  refine Tendsto.congr' ?_ hquot
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hp0 : 0 < p T := (hp_mem T).1
  rw [cltGaussianParam_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsqrt_prod :
      √((T : ℝ) * kappa2TradeOff (subsampleTradeOff (p T) (gaussianTradeOff μ₁))) =
        (p T * √(T : ℝ)) *
          √(kappa2TradeOff (subsampleTradeOff (p T) (gaussianTradeOff μ₁)) / (p T) ^ 2) := by
    rw [Real.sqrt_div' _ (sq_nonneg (p T)), Real.sqrt_sq hp0.le,
      Real.sqrt_mul hT_pos.le]
    field_simp [hp0.ne']
  rw [hsqrt_prod]
  have hp_ne : p T ≠ 0 := hp0.ne'
  have hsqT_ne : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
  have hT_sq : √(T : ℝ) * √(T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
  dsimp only [Pi.div_apply]
  calc (2 * (klTradeOff (subsampleTradeOff (p T) (gaussianTradeOff μ₁)) / (p T) ^ 2) *
          (p T * √(T : ℝ))) /
        √(kappa2TradeOff (subsampleTradeOff (p T) (gaussianTradeOff μ₁)) / (p T) ^ 2)
    _ = (2 * ((T : ℝ) * klTradeOff (subsampleTradeOff (p T) (gaussianTradeOff μ₁)))) /
          ((p T * √(T : ℝ)) *
            √(kappa2TradeOff (subsampleTradeOff (p T) (gaussianTradeOff μ₁)) / (p T) ^ 2)) := by
        have hnum_eq : 2 * ((T : ℝ) * klTradeOff (subsampleTradeOff (p T) (gaussianTradeOff μ₁))) =
            (2 * (klTradeOff (subsampleTradeOff (p T) (gaussianTradeOff μ₁)) / (p T) ^ 2)) *
              (p T * √(T : ℝ)) ^ 2 := by
          symm
          calc (2 * (klTradeOff (subsampleTradeOff (p T) (gaussianTradeOff μ₁)) / (p T) ^ 2)) *
                  (p T * √(T : ℝ)) ^ 2
            _ = 2 * (klTradeOff (subsampleTradeOff (p T) (gaussianTradeOff μ₁)) / (p T) ^ 2) *
                  ((p T) ^ 2 * (√(T : ℝ) * √(T : ℝ))) := by ring
            _ = 2 * ((T : ℝ) * klTradeOff (subsampleTradeOff (p T) (gaussianTradeOff μ₁))) := by
                rw [hT_sq]; field_simp [hp_ne]
        rw [hnum_eq]
        field_simp [hp_ne, hsqT_ne]

/-- Single-step DP-SGD privacy-loss log-likelihood ratio function
$\ell_{p, \sigma}^{(1)}(x) = \log(1 - p + p e^{x / \sigma - 1 / (2 \sigma^2)})$
(Section 4.1). -/
noncomputable def dpSgdLLR₁ (p σ x : ℝ) : ℝ :=
  Real.log (1 - p + p * Real.exp (x / σ - 1 / (2 * σ ^ 2)))

/-- Definitional unfolding of `dpSgdLLR₁`. -/
lemma dpSgdLLR₁_def (p σ x : ℝ) :
    dpSgdLLR₁ p σ x = Real.log (1 - p + p * Real.exp (x / σ - 1 / (2 * σ ^ 2))) := by rfl

/-- Swapped DP-SGD privacy-loss log-likelihood ratio function $\ell_{p, \sigma}^{(2)}(x) =
-\ell_{p, \sigma}^{(1)}(x)$. -/
noncomputable def dpSgdLLR₂ (p σ x : ℝ) : ℝ :=
  -dpSgdLLR₁ p σ x

/-- Null privacy-loss random variable $X_i^{(1)} = \log(1 - p + p e^{\xi_i / \sigma - 1 /
(2\sigma^2)})$ for $f = (p G_{1/\sigma} + (1 - p)\mathrm{id})^{\otimes m}$ (Section 4.1). -/
noncomputable def dpSgdLLRNull₁ {Ω : Type*} (p σ : ℝ) (ξ : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  dpSgdLLR₁ p σ (ξ i ω)

/-- Alternative privacy-loss random variable $Y_i^{(1)} = \log(1 - p + p e^{\zeta_i / \sigma - 1 /
(2\sigma^2)})$ for $f = (p G_{1/\sigma} + (1 - p)\mathrm{id})^{\otimes m}$ (Section 4.1). -/
noncomputable def dpSgdLLRAlt₁ {Ω : Type*} (p σ : ℝ) (ζ : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  dpSgdLLR₁ p σ (ζ i ω)

/-- Null privacy-loss random variable $X_i^{(2)} = -Y_i^{(1)}$ for $f^{-1}$ (Section 4.1). -/
noncomputable def dpSgdLLRNull₂ {Ω : Type*} (p σ : ℝ) (ζ : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  -dpSgdLLRAlt₁ p σ ζ i ω

/-- Alternative privacy-loss random variable $Y_i^{(2)} = -X_i^{(1)}$ for $f^{-1}$ (Section 4.1). -/
noncomputable def dpSgdLLRAlt₂ {Ω : Type*} (p σ : ℝ) (ξ : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  -dpSgdLLRNull₁ p σ ξ i ω

/-- **Subsampled Gaussian Mixture Trade-Off and LLR Duality (Section 4.1)**: for
$P_0 = \mathcal{N}(0, 1)$ and $Q_0 = (1 - p)\mathcal{N}(0, 1) + p \mathcal{N}(1 / \sigma, 1)$
with $p \in [0, 1]$ and $\sigma > 0$, $T(P_0, Q_0) = p G_{1 / \sigma} + (1 - p)\mathrm{id}$. -/
theorem tradeOff_gaussianReal_subsampleMixture {p σ : ℝ} (hp : p ∈ Set.Icc 0 1) :
    tradeOff (gaussianReal 0 1)
        (ENNReal.ofReal (1 - p) • gaussianReal 0 1 +
          ENNReal.ofReal p • gaussianReal (1 / σ) 1) =
      subsampleTradeOff p (gaussianTradeOff (1 / σ)) := by
  rw [tradeOff_subsample_mixture (gaussianReal 0 1) (gaussianReal (1 / σ) 1) hp,
    gaussianTradeOff_def (1 / σ)]

/-- Negation identity for swapped DP-SGD privacy-loss log-likelihood ratios:
$X_i^{(2)} = -Y_i^{(1)}$. -/
@[simp] lemma dpSgdLLRNull₂_eq_neg_alt₁ {Ω : Type*} (p σ : ℝ) (ζ : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    dpSgdLLRNull₂ p σ ζ i ω = -dpSgdLLRAlt₁ p σ ζ i ω := by rfl

/-- Negation identity $Y_i^{(2)} = -X_i^{(1)}$. -/
@[simp] lemma dpSgdLLRAlt₂_eq_neg_null₁ {Ω : Type*} (p σ : ℝ) (ξ : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    dpSgdLLRAlt₂ p σ ξ i ω = -dpSgdLLRNull₁ p σ ξ i ω := by rfl

end DPSGDCLTAndLLR

/-! ### Section 4.2: Private Convex Optimization and Finite-Window Shifted Composition -/

section PrivateConvexOptimization

/-- **Asymptotic Divergence of Full-Trajectory DP-SGD (Section 4.2)**: for fixed $B > 0$,
$n > 0$, and $\sigma > 0$, the Gaussian privacy parameter
$\frac{B}{n}\sqrt{T(e^{1/\sigma^2} - 1)} \to +\infty$ as $T \to \infty$. -/
theorem tendsto_dpSgdFiniteCltMu_atTop {B n σ : ℝ} (hB : 0 < B) (hn : 0 < n) (hσ : 0 < σ) :
    Tendsto (fun T : ℕ ↦ dpSgdFiniteCltMu B n T σ) atTop atTop := by
  have hbn : 0 < B / n := div_pos hB hn
  have hc : 0 < Real.exp (1 / σ ^ 2) - 1 := by
    have : 0 < 1 / σ ^ 2 := div_pos zero_lt_one (sq_pos_of_pos hσ)
    linarith [Real.one_lt_exp_iff.mpr this]
  have h1 : Tendsto (fun T : ℕ ↦ (T : ℝ) * (Real.exp (1 / σ ^ 2) - 1)) atTop atTop :=
    Tendsto.atTop_mul_const hc tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun T : ℕ ↦ √((T : ℝ) * (Real.exp (1 / σ ^ 2) - 1))) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h1
  exact Tendsto.const_mul_atTop hbn h2

/-- **Privacy Vacuity of Full-Trajectory DP-SGD as $T \to \infty$ (Section 4.2)**: for fixed
$B > 0$, $n > 0$, $\sigma > 0$, and every Type I error level $\alpha \in (0, 1]$,
$G_{(B/n)\sqrt{T(e^{1/\sigma^2} - 1)}}(\alpha) \to 0$ as $T \to \infty$. -/
theorem tendsto_gaussianTradeOff_dpSgdFiniteCltMu_zero {B n σ : ℝ} (hB : 0 < B) (hn : 0 < n)
    (hσ : 0 < σ) {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    Tendsto (fun T : ℕ ↦ gaussianTradeOff (dpSgdFiniteCltMu B n T σ) α) atTop (𝓝 0) := by
  have hmu := tendsto_dpSgdFiniteCltMu_atTop hB hn hσ
  rcases eq_or_lt_of_le hα.2 with rfl | hα_lt1
  · simp only [(isTradeOffFun_gaussianTradeOff _).apply_one]
    exact tendsto_const_nhds
  · have hα_ioo : α ∈ Set.Ioo 0 1 := ⟨hα.1, hα_lt1⟩
    let q : ℝ := (gaussianReal 0 1).quantile (1 - α)
    have hlim_arg : Tendsto (fun T : ℕ ↦ q - dpSgdFiniteCltMu B n T σ) atTop atBot := by
      simp_rw [sub_eq_add_neg]
      exact tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp hmu)
    have hcdf_bot : Tendsto (cdf (gaussianReal 0 1)) atBot (𝓝 0) :=
      tendsto_cdf_atBot (gaussianReal 0 1)
    have hcomp := hcdf_bot.comp hlim_arg
    refine Tendsto.congr' ?_ hcomp
    filter_upwards [hmu.eventually_ge_atTop 0] with T hT
    exact (gaussianTradeOff_apply_of_mem_Ioo hT hα_ioo).symm

/-- **Shifted Interpolation Trajectory (Section 4.2, Bok et al. 2024)**: given two iterate
sequences $\{\theta_t\}_{t=0}^T$ and $\{\theta'_t\}_{t=0}^T$ and an intermediate cutoff
$\tau < T$, constructs the auxiliary sequence $\{\widetilde{\theta}_t\}_{t=0}^T$ that coincides
with $\theta'_t$ for $t \le \tau$ and transitions linearly to $\widetilde{\theta}_T = \theta_T$. -/
noncomputable def shiftedNoisyIterates {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θ θ' : ℕ → E) (τ T t : ℕ) : E :=
  if t ≤ τ then θ' t
  else θ' t + (((t - τ : ℕ) : ℝ) / ((T - τ : ℕ) : ℝ)) • (θ T - θ' T)

/-- For all $t \le \tau$, the shifted auxiliary sequence agrees identically with $\theta'_t$,
incurring zero privacy divergence prior to step $\tau$ (Section 4.2). -/
@[simp] lemma shiftedNoisyIterates_eq_of_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θ θ' : ℕ → E) {τ T t : ℕ} (ht : t ≤ τ) :
    shiftedNoisyIterates θ θ' τ T t = θ' t := by
  simp [shiftedNoisyIterates, ht]

/-- At the final iteration $t = T > \tau$, the shifted auxiliary sequence lands identically at
$\widetilde{\theta}_T = \theta_T$ (Section 4.2). -/
@[simp] lemma shiftedNoisyIterates_last {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θ θ' : ℕ → E) {τ T : ℕ} (hτ : τ < T) :
    shiftedNoisyIterates θ θ' τ T T = θ T := by
  rw [shiftedNoisyIterates, ite_eq_right (not_le.mpr hτ)]
  have hpos : (0 : ℝ) < ((T - τ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hτ)
  rw [div_self hpos.ne', one_smul, add_sub_cancel]

/-- **Horizon-Independent Last-Iterate Shifted Composition Bound (Section 4.2)**: unrolling the
shifted interpolation backward from $T$ to $\tau$ over $T - \tau$ steps with per-step shifted
sensitivity $\Delta_{\mathrm{shift}} \ge 0$ and Gaussian noise scale $\sigma_{\mathrm{noise}} > 0$
yields a Gaussian trade-off parameter $\sqrt{T - \tau}\,(\Delta_{\mathrm{shift}} /
\sigma_{\mathrm{noise}})$ independent of the total horizon $T$ whenever $T - \tau \le K$. -/
theorem lastIterate_shifted_gaussianTradeOff_le {Δ_shift σ_noise : ℝ}
    (hΔ : 0 ≤ Δ_shift) (hσ : 0 < σ_noise) {τ T K : ℕ} (hwindow : T - τ ≤ K) :
    gaussianTradeOff (√(K : ℝ) * (Δ_shift / σ_noise)) ≤
      tradeOffTensorFin (fun _ : Fin (T - τ) ↦ gaussianTradeOff (Δ_shift / σ_noise)) := by
  rw [tradeOffTensorFin_gaussianTradeOff]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg (T - τ)),
    Real.sqrt_sq (div_nonneg hΔ hσ.le)]
  refine gaussianTradeOff_antitone_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hΔ hσ.le)) ?_
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr hwindow)) (div_nonneg hΔ hσ.le)

end PrivateConvexOptimization

end

end Papers.arxiv_2409_09558
