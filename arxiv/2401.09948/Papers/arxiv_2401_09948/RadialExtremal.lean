module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaogao Feng, Ruyue Tang, Ting Peng,
   "The extremal problem for weighted combined energy and the generalization of Nitsche inequality",
   arXiv:2401.09948 (staged source, 2024-01-18), https://arxiv.org/abs/2401.09948.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2401_09948.ParameterAlpha
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Extremal Radial Profiles, ODEs, and Exact 1D Energy Evaluations

This module builds on `Papers.arxiv_2401_09948.ParameterAlpha` to formalize the 1D extremal
radial profiles, their ordinary differential equation, smoothness and bijectivity onto `[1, R]`,
exact 1D weighted combined energy evaluations (`(2.25)` and `(2.30)`), and the `λ = 0` and
`λ = 2` specializations (Remarks 1.2–1.5) from Xiaogao Feng, Ruyue Tang, and Ting Peng,
*The extremal problem for weighted combined energy and the generalization of Nitsche inequality*
(`arXiv:2401.09948`, staged source 2024-01-18).

## Main declarations

* `Papers.arxiv_2401_09948.radialExtremalProfile`,
`Papers.arxiv_2401_09948.radialExtremalProfile_one`,
  `Papers.arxiv_2401_09948.radialExtremalProfile_r`,
  `Papers.arxiv_2401_09948.radialExtremalProfile_denom_pos`,
  `Papers.arxiv_2401_09948.exists_pos_radialExtremalProfile_denom_pos_Ioo`,
  `Papers.arxiv_2401_09948.radialExtremalProfile_pos`,
  `Papers.arxiv_2401_09948.contDiffOn_radialExtremalProfile`: endpoint values, denominator
  positivity (including on
  an open neighborhood `(1 - δ, r + δ)`), positivity, and smoothness for `λ ≠ 1`.
* `Papers.arxiv_2401_09948.radialExtremalProfile_ode_radicand_nonneg`,
  `Papers.arxiv_2401_09948.radialExtremalProfile_ode_radicand_pos`,
  `Papers.arxiv_2401_09948.hasDerivAt_radialExtremalProfile`,
  `Papers.arxiv_2401_09948.strictMonoOn_radialExtremalProfile`,
  `Papers.arxiv_2401_09948.bijOn_radialExtremalProfile_Icc`,
  `Papers.arxiv_2401_09948.bijOn_radialExtremalProfile_Ioo`,
  `Papers.arxiv_2401_09948.integral_radialExtremalProfile_energy`:
  first-order ODE, strict monotonicity, bijectivity onto `[1, R]` and `(1, R)`, and exact 1D
  weighted energy `(2.25)`.
* `Papers.arxiv_2401_09948.logPowerProfile`, `Papers.arxiv_2401_09948.logPowerProfile_one`,
`Papers.arxiv_2401_09948.logPowerProfile_r`,
  `Papers.arxiv_2401_09948.contDiffOn_logPowerProfile`,
  `Papers.arxiv_2401_09948.hasDerivAt_logPowerProfile`,
  `Papers.arxiv_2401_09948.strictMonoOn_logPowerProfile`,
  `Papers.arxiv_2401_09948.bijOn_logPowerProfile_Icc`,
  `Papers.arxiv_2401_09948.bijOn_logPowerProfile_Ioo`,
  `Papers.arxiv_2401_09948.integral_logPowerProfile_energy`: the `λ = 1`
  extremal radial profile `t ^ (log R / log r)`, bijectivity, and exact 1D weighted energy `(2.30)`.
* `Papers.arxiv_2401_09948.satisfiesNitsche_zero_iff`,
`Papers.arxiv_2401_09948.radialExtremalProfile_zero_eq`,
  `Papers.arxiv_2401_09948.satisfiesNitsche_two_iff`,
  `Papers.arxiv_2401_09948.radialExtremalProfile_two_eq`,
  `Papers.arxiv_2401_09948.nitscheAlphaRHS_two_eq`: specializations at `λ = 0` and `λ = 2`
  (Remarks 1.2–1.5).

## Source correspondence

* Equations `(1.12)`–`(1.20)` and Remarks 1.2–1.5 in Section 1 of `main.tex`:
  `Papers.arxiv_2401_09948.radialExtremalProfile`, `Papers.arxiv_2401_09948.logPowerProfile`,
  `Papers.arxiv_2401_09948.satisfiesNitsche_zero_iff`,
  `Papers.arxiv_2401_09948.radialExtremalProfile_zero_eq`,
  `Papers.arxiv_2401_09948.satisfiesNitsche_two_iff`,
  `Papers.arxiv_2401_09948.radialExtremalProfile_two_eq`,
  `Papers.arxiv_2401_09948.nitscheAlphaRHS_two_eq`.
* Equations `(2.23)`–`(2.30)` in Section 2 of `main.tex`:
  `Papers.arxiv_2401_09948.radialExtremalProfile_r`,
  `Papers.arxiv_2401_09948.hasDerivAt_radialExtremalProfile`,
  `Papers.arxiv_2401_09948.integral_radialExtremalProfile_energy`,
  `Papers.arxiv_2401_09948.integral_logPowerProfile_energy`.
-/

@[expose] public section

open Filter Set intervalIntegral
open scoped Real Topology

namespace Papers.arxiv_2401_09948

open Complex

/-! ### 1. Extremal 1D radial profiles for `λ ≠ 1` and `λ = 1` -/

/-- The 1D extremal radial profile `H(t)` on `[1, r]` for `λ ≠ 1`, defined via
`nitscheAlphaRHS a b lam t alpha`. -/
noncomputable def radialExtremalProfile (a b lam alpha t : ℝ) : ℝ :=
  nitscheAlphaRHS a b lam t alpha

lemma radialExtremalProfile_def (a b lam alpha t : ℝ) :
    radialExtremalProfile a b lam alpha t = nitscheAlphaRHS a b lam t alpha :=
  rfl

/-- Explicit formula for `radialExtremalProfile a b lam alpha t`. -/
theorem radialExtremalProfile_eq (a b lam alpha t : ℝ) :
    radialExtremalProfile a b lam alpha t =
      (2 ^ (lam - 1)⁻¹ * (1 + √(1 + alpha / b ^ 2)) ^ (lam - 1)⁻¹ * t ^ (b / a)) /
        ((1 + √(1 + alpha / b ^ 2)) ^ 2 -
          t ^ (2 * (lam - 1) * b / a) * (alpha / b ^ 2)) ^ (lam - 1)⁻¹ :=
  rfl

/-- The logarithmic power profile `t ^ (log R / log r)` on `[1, r]` for the `λ = 1` case. -/
noncomputable def logPowerProfile (r R t : ℝ) : ℝ :=
  t ^ (Real.log R / Real.log r)

lemma logPowerProfile_def (r R t : ℝ) :
    logPowerProfile r R t = t ^ (Real.log R / Real.log r) :=
  rfl

private lemma min_le_affine_rpow {a₀ b₀ c k γ t : ℝ} (ha₀ : 0 < a₀) (ht : t ∈ Icc a₀ b₀) :
    min (c + a₀ ^ γ * k) (c + b₀ ^ γ * k) ≤ c + t ^ γ * k := by
  have ht_pos : 0 < t := ha₀.trans_le ht.1
  have hb₀_pos : 0 < b₀ := ht_pos.trans_le ht.2
  have hbet : (a₀ ^ γ ≤ t ^ γ ∧ t ^ γ ≤ b₀ ^ γ) ∨ (b₀ ^ γ ≤ t ^ γ ∧ t ^ γ ≤ a₀ ^ γ) := by
    rcases le_or_gt 0 γ with hγ | hγ
    · exact Or.inl ⟨Real.rpow_le_rpow ha₀.le ht.1 hγ, Real.rpow_le_rpow ht_pos.le ht.2 hγ⟩
    · refine Or.inr ⟨?_, ?_⟩
      · rw [Real.rpow_def_of_pos hb₀_pos, Real.rpow_def_of_pos ht_pos]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_right (Real.log_le_log ht_pos ht.2) hγ.le)
      · rw [Real.rpow_def_of_pos ht_pos, Real.rpow_def_of_pos ha₀]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_right (Real.log_le_log ha₀ ht.1) hγ.le)
  rcases le_or_gt 0 k with hk | hk
  · rcases hbet with ⟨_, _⟩ | ⟨_, _⟩ <;> [exact (min_le_left _ _).trans (by nlinarith);
      exact (min_le_right _ _).trans (by nlinarith)]
  · rcases hbet with ⟨_, _⟩ | ⟨_, _⟩ <;> [exact (min_le_right _ _).trans (by nlinarith);
      exact (min_le_left _ _).trans (by nlinarith)]

private lemma affine_rpow_pos_Ioo {a₀ b₀ c k γ t : ℝ} (ha₀ : 0 < a₀) (hc : 0 < c) (hγ : γ ≠ 0)
    (ht : t ∈ Ioo a₀ b₀) (h0 : 0 ≤ c + a₀ ^ γ * k) (h1 : 0 ≤ c + b₀ ^ γ * k) :
    0 < c + t ^ γ * k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using hc
  have ht_pos : 0 < t := ha₀.trans ht.1
  have hb₀_pos : 0 < b₀ := ht_pos.trans ht.2
  have hstr : (a₀ ^ γ < t ^ γ ∧ t ^ γ < b₀ ^ γ) ∨ (b₀ ^ γ < t ^ γ ∧ t ^ γ < a₀ ^ γ) := by
    rcases lt_or_gt_of_ne hγ with hγn | hγp
    · refine Or.inr ⟨?_, ?_⟩
      · rw [Real.rpow_def_of_pos hb₀_pos, Real.rpow_def_of_pos ht_pos]
        exact Real.exp_lt_exp.mpr
          (mul_lt_mul_of_neg_right (Real.log_lt_log ht_pos ht.2) hγn)
      · rw [Real.rpow_def_of_pos ht_pos, Real.rpow_def_of_pos ha₀]
        exact Real.exp_lt_exp.mpr
          (mul_lt_mul_of_neg_right (Real.log_lt_log ha₀ ht.1) hγn)
    · exact Or.inl ⟨Real.rpow_lt_rpow ha₀.le ht.1 hγp, Real.rpow_lt_rpow ht_pos.le ht.2 hγp⟩
  rcases lt_or_gt_of_ne hk with hkn | hkp
  · rcases hstr with ⟨_, h2⟩ | ⟨_, h2⟩ <;> nlinarith
  · rcases hstr with ⟨h1', _⟩ | ⟨h1', _⟩ <;> nlinarith

/-! ### 2. Boundary values, ODE, bijectivity, and energy (`λ ≠ 1`) -/

/-- At the inner boundary `t = 1`, `radialExtremalProfile a b lam alpha 1 = 1` whenever `0 < b`
and `-b ^ 2 ≤ alpha`. -/
theorem radialExtremalProfile_one {a b lam alpha : ℝ} (hb : 0 < b) (hα : -b ^ 2 ≤ alpha) :
    radialExtremalProfile a b lam alpha 1 = 1 := by
  rw [radialExtremalProfile_eq]
  have hu2_nn : 0 ≤ 1 + alpha / b ^ 2 := by
    have : -1 ≤ alpha / b ^ 2 := (le_div_iff₀ (sq_pos_of_pos hb)).mpr (by linarith)
    linarith
  have hu2 := Real.sq_sqrt hu2_nn
  have h1u : 0 < 1 + √(1 + alpha / b ^ 2) := by positivity
  simp only [Real.one_rpow, mul_one, one_mul]
  rw [show (1 + √(1 + alpha / b ^ 2)) ^ 2 - alpha / b ^ 2 =
      2 * (1 + √(1 + alpha / b ^ 2)) by linear_combination hu2, Real.mul_rpow zero_le_two h1u.le]
  exact div_self (by positivity : (2 ^ (lam - 1)⁻¹ * (1 + √(1 + alpha / b ^ 2)) ^ (lam - 1)⁻¹) ≠ 0)

/-- At the outer boundary `t = r`, `radialExtremalProfile` with `nitscheAlphaParam a b lam r R`
evaluates to `R`. -/
theorem radialExtremalProfile_r {a b lam r R : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1)
    (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R) r = R :=
  nitscheAlphaParam_eq_rhs ha hb hlam hr hR hN

/-- Strict positivity of the denominator of `radialExtremalProfile` at `nitscheAlphaParam` across
the closed interval `Icc 1 r`. -/
theorem radialExtremalProfile_denom_pos {a b lam r R t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R)
    (ht : t ∈ Icc 1 r) :
    0 < (1 + √(1 + nitscheAlphaParam a b lam r R / b ^ 2)) ^ 2 -
      t ^ (2 * (lam - 1) * b / a) * (nitscheAlphaParam a b lam r R / b ^ 2) := by
  set α := nitscheAlphaParam a b lam r R
  have hu2 := Real.sq_sqrt
    (one_add_div_sq_nonneg hb hR.le (nitscheAlphaParam_ge ha hb hlam hr hR hN))
  have hD1 : 0 < (1 + √(1 + α / b ^ 2)) ^ 2 + 1 ^ (2 * (lam - 1) * b / a) * -(α / b ^ 2) := by
    rw [Real.one_rpow, one_mul,
      show (1 + √(1 + α / b ^ 2)) ^ 2 + -(α / b ^ 2) = 2 * (1 + √(1 + α / b ^ 2)) by
        linear_combination hu2]
    positivity
  have hDr : 0 < (1 + √(1 + α / b ^ 2)) ^ 2 + r ^ (2 * (lam - 1) * b / a) * -(α / b ^ 2) := by
    linarith [nitscheAlphaParam_denom_pos ha hb hlam hr hR hN]
  have hmin := min_le_affine_rpow zero_lt_one ht
    (c := (1 + √(1 + α / b ^ 2)) ^ 2) (k := -(α / b ^ 2)) (γ := 2 * (lam - 1) * b / a)
  linarith [lt_min hD1 hDr]

/-- There exists `δ ∈ (0, 1)` such that the denominator of `radialExtremalProfile` at
`nitscheAlphaParam a b lam r R` remains strictly positive on the open neighborhood
`Ioo (1 - δ) (r + δ)` containing `Icc 1 r`. -/
theorem exists_pos_radialExtremalProfile_denom_pos_Ioo {a b lam r R : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R)
    (hN : SatisfiesNitsche a b lam r R) :
    ∃ δ > 0, δ < 1 ∧ ∀ t ∈ Ioo (1 - δ) (r + δ),
      0 < (1 + √(1 + nitscheAlphaParam a b lam r R / b ^ 2)) ^ 2 -
        t ^ (2 * (lam - 1) * b / a) * (nitscheAlphaParam a b lam r R / b ^ 2) := by
  set α := nitscheAlphaParam a b lam r R
  set c := (1 + √(1 + α / b ^ 2)) ^ 2
  set γ := 2 * (lam - 1) * b / a
  set D : ℝ → ℝ := fun t ↦ c - t ^ γ * (α / b ^ 2)
  have hD1 : 0 < D 1 :=
    radialExtremalProfile_denom_pos ha hb hlam hr hR hN (left_mem_Icc.mpr hr.le)
  have hDr : 0 < D r :=
    radialExtremalProfile_denom_pos ha hb hlam hr hR hN (right_mem_Icc.mpr hr.le)
  have hcont1 : ContinuousAt D 1 :=
    continuousAt_const.sub ((continuousAt_id.rpow_const (Or.inl one_ne_zero)).mul
      continuousAt_const)
  have hcontr : ContinuousAt D r :=
    continuousAt_const.sub ((continuousAt_id.rpow_const
      (Or.inl (zero_lt_one.trans hr).ne')).mul continuousAt_const)
  rcases Metric.eventually_nhds_iff.mp (hcont1.eventually (lt_mem_nhds hD1)) with ⟨ε₁, hε₁, hB1⟩
  rcases Metric.eventually_nhds_iff.mp (hcontr.eventually (lt_mem_nhds hDr)) with ⟨ε₂, hε₂, hBr⟩
  refine ⟨min (1 / 2) (min (ε₁ / 2) (ε₂ / 2)), by positivity,
    (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  set δ := min (1 / 2) (min (ε₁ / 2) (ε₂ / 2))
  have hδ_pos : 0 < δ := by positivity
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hDa : 0 < D (1 - δ) := hB1 (by
    rw [Real.dist_eq, show (1 - δ) - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε₁)))
  have hDb : 0 < D (r + δ) := hBr (by
    rw [Real.dist_eq, show (r + δ) - r = δ by ring, abs_of_pos hδ_pos]
    exact (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε₂)))
  intro t ht
  have hmin := min_le_affine_rpow (a₀ := 1 - δ) (b₀ := r + δ) (by linarith)
    ⟨ht.1.le, ht.2.le⟩ (c := c) (k := -(α / b ^ 2)) (γ := γ)
  linarith [lt_min (by linarith : 0 < c + (1 - δ) ^ γ * -(α / b ^ 2))
    (by linarith : 0 < c + (r + δ) ^ γ * -(α / b ^ 2))]

/-- On `Icc 1 r`, `radialExtremalProfile` at `nitscheAlphaParam a b lam r R` is strictly positive.
-/
theorem radialExtremalProfile_pos {a b lam r R t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R)
    (ht : t ∈ Icc 1 r) :
    0 < radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R) t := by
  rw [radialExtremalProfile_eq]
  have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
  have hD_pos := radialExtremalProfile_denom_pos ha hb hlam hr hR hN ht
  have hden_rpow := Real.rpow_pos_of_pos hD_pos (lam - 1)⁻¹
  exact div_pos (by positivity) hden_rpow

/-- Smoothness (`ContDiffOn ℝ n` for arbitrary `n`, including `⊤` and `1`) of
`radialExtremalProfile` at `nitscheAlphaParam a b lam r R` on `Icc 1 r`. -/
theorem contDiffOn_radialExtremalProfile {a b lam r R : ℝ} {n : WithTop ℕ∞} (ha : 0 < a)
    (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R)
    (hN : SatisfiesNitsche a b lam r R) :
    ContDiffOn ℝ n (radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R)) (Icc 1 r) := by
  intro t ht
  refine ContDiffAt.contDiffWithinAt ?_
  have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
  have hD_pos := radialExtremalProfile_denom_pos ha hb hlam hr hR hN ht
  have ht1 := contDiffAt_id.rpow_const_of_ne (p := b / a) ht_pos.ne' (n := n)
  have ht2 := contDiffAt_id.rpow_const_of_ne (p := 2 * (lam - 1) * b / a) ht_pos.ne' (n := n)
  have hD : ContDiffAt ℝ n
      (fun x : ℝ ↦ (1 + √(1 + nitscheAlphaParam a b lam r R / b ^ 2)) ^ 2 -
        x ^ (2 * (lam - 1) * b / a) * (nitscheAlphaParam a b lam r R / b ^ 2)) t :=
    contDiffAt_const.sub (ht2.mul contDiffAt_const)
  exact (contDiffAt_const.mul ht1).div (hD.rpow_const_of_ne hD_pos.ne')
    (Real.rpow_pos_of_pos hD_pos _).ne'

private lemma radialExtremalProfile_rpow_lam_sub_one {a b lam r R t : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R)
    (hN : SatisfiesNitsche a b lam r R) (ht : t ∈ Icc 1 r) :
    radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R) t ^ (lam - 1) =
      2 * (1 + √(1 + nitscheAlphaParam a b lam r R / b ^ 2)) * t ^ ((lam - 1) * b / a) /
        ((1 + √(1 + nitscheAlphaParam a b lam r R / b ^ 2)) ^ 2 -
          t ^ (2 * (lam - 1) * b / a) * (nitscheAlphaParam a b lam r R / b ^ 2)) := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
  have hμ : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  set α := nitscheAlphaParam a b lam r R
  set D := (1 + √(1 + α / b ^ 2)) ^ 2 - t ^ (2 * (lam - 1) * b / a) * (α / b ^ 2)
  have hD_pos : 0 < D := radialExtremalProfile_denom_pos ha hb hlam hr hR hN ht
  have h1u : 0 < 1 + √(1 + α / b ^ 2) := by positivity
  rw [radialExtremalProfile_eq,
    Real.div_rpow (by positivity) (Real.rpow_pos_of_pos hD_pos _).le,
    Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos ht_pos _).le,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
    ← Real.rpow_mul h1u.le, ← Real.rpow_mul ht_pos.le, ← Real.rpow_mul hD_pos.le,
    inv_mul_cancel₀ hμ, show b / a * (lam - 1) = (lam - 1) * b / a by ring,
    Real.rpow_one, Real.rpow_one, Real.rpow_one]

private lemma radialExtremalProfile_num_endpoints {a b lam r R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    let α := nitscheAlphaParam a b lam r R
    let u := √(1 + α / b ^ 2)
    let v := √(1 + R ^ (2 * lam - 2) * α / b ^ 2)
    ((1 + u) ^ 2 + 1 ^ (2 * (lam - 1) * b / a) * (α / b ^ 2) = 2 * u * (1 + u)) ∧
      ((1 + u) ^ 2 + r ^ (2 * (lam - 1) * b / a) * (α / b ^ 2) =
        2 * (1 + u) ^ 2 * v / (1 + v)) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hμ : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  set α := nitscheAlphaParam a b lam r R
  have hα := nitscheAlphaParam_ge ha hb hlam hr hR hN
  have hu2 := Real.sq_sqrt (one_add_div_sq_nonneg hb hR.le hα)
  refine ⟨by rw [Real.one_rpow, one_mul]; linear_combination -hu2, ?_⟩
  have hHr := radialExtremalProfile_rpow_lam_sub_one ha hb hlam hr hR hN (right_mem_Icc.mpr hr.le)
  rw [radialExtremalProfile_r ha hb hlam hr hR hN] at hHr
  have hD_pos := nitscheAlphaParam_denom_pos ha hb hlam hr hR hN
  have hrel : R ^ (lam - 1) *
      ((1 + √(1 + α / b ^ 2)) ^ 2 - r ^ (2 * (lam - 1) * b / a) * (α / b ^ 2)) =
      2 * (1 + √(1 + α / b ^ 2)) * r ^ ((lam - 1) * b / a) := by
    have := (eq_div_iff hD_pos.ne').mp hHr; linear_combination this
  have hbase_pos : 0 < R ^ (lam - 1) * (1 + √(1 + α / b ^ 2)) /
      (1 + √(1 + R ^ (2 * lam - 2) * α / b ^ 2)) := by
    have := Real.rpow_pos_of_pos hR_pos (lam - 1); positivity
  have hquot_eq : R ^ (lam - 1) * (1 + √(1 + α / b ^ 2)) /
      (1 + √(1 + R ^ (2 * lam - 2) * α / b ^ 2)) = r ^ ((lam - 1) * b / a) := by
    have hp := congrArg (fun x : ℝ ↦ x ^ ((lam - 1) * b / a))
      (nitscheAlphaLHS_nitscheAlphaParam ha hb hlam hr hR hN)
    rw [nitscheAlphaLHS_def, ← Real.rpow_mul hbase_pos.le] at hp
    simpa [show (lam - 1)⁻¹ * (a / b) * ((lam - 1) * b / a) = 1 by
      field_simp [ha.ne', hb.ne', hμ]] using hp
  have hRμ_pos : 0 < R ^ (lam - 1) := Real.rpow_pos_of_pos hR_pos _
  have h1v_pos : 0 < 1 + √(1 + R ^ (2 * lam - 2) * α / b ^ 2) := by positivity
  generalize √(1 + α / b ^ 2) = u at *
  generalize √(1 + R ^ (2 * lam - 2) * α / b ^ 2) = v at *
  generalize r ^ (2 * (lam - 1) * b / a) = w at *
  generalize r ^ ((lam - 1) * b / a) = ρ at *
  generalize R ^ (lam - 1) = r1 at *
  generalize α / b ^ 2 = k at *
  have hq_mul : r1 * (1 + u) = ρ * (1 + v) := (div_eq_iff h1v_pos.ne').mp hquot_eq
  rw [eq_div_iff h1v_pos.ne']
  have hclear : r1 * (((1 + u) ^ 2 + w * k) * (1 + v) - 2 * (1 + u) ^ 2 * v) = 0 := by
    linear_combination -(1 + v) * hrel + 2 * (1 + u) * hq_mul
  rcases mul_eq_zero.mp hclear with hr10 | h0
  · exact absurd hr10 hRμ_pos.ne'
  · linarith

private lemma radialExtremalProfile_ode_radicand_eq_sq {a b lam r R t : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R)
    (hN : SatisfiesNitsche a b lam r R) (ht : t ∈ Icc 1 r) :
    let α := nitscheAlphaParam a b lam r R
    let H := radialExtremalProfile a b lam α
    b ^ 2 + α * H t ^ (2 * lam - 2) =
      (b * ((1 + √(1 + α / b ^ 2)) ^ 2 + t ^ (2 * (lam - 1) * b / a) * (α / b ^ 2)) /
        ((1 + √(1 + α / b ^ 2)) ^ 2 - t ^ (2 * (lam - 1) * b / a) * (α / b ^ 2))) ^ 2 := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
  set α := nitscheAlphaParam a b lam r R
  set H := radialExtremalProfile a b lam α
  have hHt_pos : 0 < H t := radialExtremalProfile_pos ha hb hlam hr hR hN ht
  have hD_pos := radialExtremalProfile_denom_pos ha hb hlam hr hR hN ht
  have hH_pow : H t ^ (2 * lam - 2) = (H t ^ (lam - 1)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hHt_pos.le]; congr 1; ring
  have ht_sq : (t ^ ((lam - 1) * b / a)) ^ 2 = t ^ (2 * (lam - 1) * b / a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; congr 1; ring
  have hrpow_H := radialExtremalProfile_rpow_lam_sub_one ha hb hlam hr hR hN ht
  change H t ^ (lam - 1) = _ at hrpow_H
  dsimp only
  rw [hH_pow, hrpow_H, ← ht_sq]
  rw [← ht_sq] at hD_pos
  have hb_ne : b ≠ 0 := hb.ne'
  have hden_ne : (1 + √(1 + α / b ^ 2)) ^ 2 -
      (t ^ ((lam - 1) * b / a)) ^ 2 * (α / b ^ 2) ≠ 0 := hD_pos.ne'
  generalize √(1 + α / b ^ 2) = u at hden_ne ⊢
  generalize t ^ ((lam - 1) * b / a) = s at hden_ne ⊢
  change b ^ 2 + α * (2 * (1 + u) * s / ((1 + u) ^ 2 - s ^ 2 * (α / b ^ 2))) ^ 2 =
    (b * ((1 + u) ^ 2 + s ^ 2 * (α / b ^ 2)) / ((1 + u) ^ 2 - s ^ 2 * (α / b ^ 2))) ^ 2
  have hα_div : α = b ^ 2 * (α / b ^ 2) := (mul_div_cancel₀ α (pow_ne_zero 2 hb_ne)).symm
  generalize α / b ^ 2 = k at hden_ne hα_div ⊢
  rw [hα_div]
  have hden2 : ((1 + u) ^ 2 - s ^ 2 * k) ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne
  rw [add_comm (b ^ 2), div_pow, div_pow, mul_div_assoc', div_add' _ _ _ hden2,
    div_eq_div_iff hden2 hden2]
  ring

/-- Nonnegativity of the radial ODE radicand `b ^ 2 + α * H t ^ (2 * lam - 2)` across `Icc 1 r`.
-/
theorem radialExtremalProfile_ode_radicand_nonneg {a b lam r R t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R)
    (ht : t ∈ Icc 1 r) :
    0 ≤ b ^ 2 + nitscheAlphaParam a b lam r R *
      radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R) t ^ (2 * lam - 2) := by
  rw [radialExtremalProfile_ode_radicand_eq_sq ha hb hlam hr hR hN ht]
  exact sq_nonneg _

/-- Strict positivity of the radial ODE radicand `b ^ 2 + α * H t ^ (2 * lam - 2)` on the open
interval `Ioo 1 r`. -/
theorem radialExtremalProfile_ode_radicand_pos {a b lam r R t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R)
    (ht : t ∈ Ioo 1 r) :
    0 < b ^ 2 + nitscheAlphaParam a b lam r R *
      radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R) t ^ (2 * lam - 2) := by
  have ht_cc : t ∈ Icc 1 r := ⟨ht.1.le, ht.2.le⟩
  rw [radialExtremalProfile_ode_radicand_eq_sq ha hb hlam hr hR hN ht_cc]
  obtain ⟨hend1, hendr⟩ := radialExtremalProfile_num_endpoints ha hb hlam hr hR hN
  set α := nitscheAlphaParam a b lam r R
  have hD_pos := radialExtremalProfile_denom_pos ha hb hlam hr hR hN ht_cc
  have hγ_ne : 2 * (lam - 1) * b / a ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hlam)) hb.ne') ha.ne'
  have h0 : 0 ≤ (1 + √(1 + α / b ^ 2)) ^ 2 + 1 ^ (2 * (lam - 1) * b / a) * (α / b ^ 2) := by
    rw [hend1]; positivity
  have h1 : 0 ≤ (1 + √(1 + α / b ^ 2)) ^ 2 + r ^ (2 * (lam - 1) * b / a) * (α / b ^ 2) := by
    rw [hendr]; positivity
  have hnum_pos := affine_rpow_pos_Ioo zero_lt_one (by positivity) hγ_ne ht h0 h1
  exact sq_pos_of_pos (div_pos (mul_pos hb hnum_pos) hD_pos)

private lemma radialExtremalProfile_ode_num_nonneg {a b lam r R t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R)
    (ht : t ∈ Icc 1 r) :
    0 ≤ (1 + √(1 + nitscheAlphaParam a b lam r R / b ^ 2)) ^ 2 +
      t ^ (2 * (lam - 1) * b / a) * (nitscheAlphaParam a b lam r R / b ^ 2) := by
  obtain ⟨hend1, hendr⟩ := radialExtremalProfile_num_endpoints ha hb hlam hr hR hN
  set α := nitscheAlphaParam a b lam r R
  have h0 : 0 ≤ (1 + √(1 + α / b ^ 2)) ^ 2 + 1 ^ (2 * (lam - 1) * b / a) * (α / b ^ 2) := by
    rw [hend1]; positivity
  have h1 : 0 ≤ (1 + √(1 + α / b ^ 2)) ^ 2 + r ^ (2 * (lam - 1) * b / a) * (α / b ^ 2) := by
    rw [hendr]; positivity
  exact (le_min h0 h1).trans (min_le_affine_rpow zero_lt_one ht
    (c := (1 + √(1 + α / b ^ 2)) ^ 2) (k := α / b ^ 2) (γ := 2 * (lam - 1) * b / a))

/-- First-order ODE satisfied by `H := radialExtremalProfile a b lam (nitscheAlphaParam a b lam
r R)` at every point `t ∈ Icc 1 r`:
`H'(t) = H(t) / (a * t) * √(b ^ 2 + α * H(t) ^ (2 * λ - 2))`. -/
theorem hasDerivAt_radialExtremalProfile {a b lam r R t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R)
    (ht : t ∈ Icc 1 r) :
    HasDerivAt (radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R))
      (radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R) t / (a * t) *
        √(b ^ 2 + nitscheAlphaParam a b lam r R *
          radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R) t ^ (2 * lam - 2)))
      t := by
  set α := nitscheAlphaParam a b lam r R
  set H := radialExtremalProfile a b lam α
  have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
  have hμ : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  have hD_pos := radialExtremalProfile_denom_pos ha hb hlam hr hR hN ht
  set u := √(1 + α / b ^ 2)
  set c := 2 ^ (lam - 1)⁻¹ * (1 + u) ^ (lam - 1)⁻¹
  set D : ℝ → ℝ := fun x ↦ (1 + u) ^ 2 - x ^ (2 * (lam - 1) * b / a) * (α / b ^ 2)
  have hnum_d := ((hasDerivAt_id t).rpow_const (p := b / a) (Or.inl ht_pos.ne')).const_mul c
  have hD_in :=
    ((hasDerivAt_id t).rpow_const (p := 2 * (lam - 1) * b / a) (Or.inl ht_pos.ne')).mul_const
      (α / b ^ 2)
  have hden_d :=
    (hD_in.const_sub ((1 + u) ^ 2)).rpow_const (p := (lam - 1)⁻¹) (Or.inl hD_pos.ne')
  have hH_d := hnum_d.div hden_d (Real.rpow_pos_of_pos hD_pos _).ne'
  change HasDerivAt H _ t at hH_d
  refine hH_d.congr_deriv ?_
  have hnum_nn := radialExtremalProfile_ode_num_nonneg ha hb hlam hr hR hN ht
  have hsqrt_ode : √(b ^ 2 + α * H t ^ (2 * lam - 2)) =
      b * ((1 + u) ^ 2 + t ^ (2 * (lam - 1) * b / a) * (α / b ^ 2)) / D t := by
    rw [radialExtremalProfile_ode_radicand_eq_sq ha hb hlam hr hR hN ht]
    exact Real.sqrt_sq (div_nonneg (mul_nonneg hb.le hnum_nn) hD_pos.le)
  rw [hsqrt_ode]
  have hHt_eq : H t = c * t ^ (b / a) / D t ^ (lam - 1)⁻¹ := rfl
  dsimp only [id_eq]
  rw [hHt_eq, Real.rpow_sub ht_pos, Real.rpow_one, Real.rpow_sub ht_pos, Real.rpow_one,
    Real.rpow_sub hD_pos, Real.rpow_one]
  have hD_eq : D t = (1 + u) ^ 2 - t ^ (2 * (lam - 1) * b / a) * (α / b ^ 2) := rfl
  have hDp_ne : D t ^ (lam - 1)⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hD_pos _).ne'
  have hD_ne : D t ≠ 0 := hD_pos.ne'
  rw [show (1 + u) ^ 2 + t ^ (2 * (lam - 1) * b / a) * (α / b ^ 2) =
    D t + 2 * t ^ (2 * (lam - 1) * b / a) * (α / b ^ 2) by rw [hD_eq]; ring]
  change (c * (1 * (b / a) * (t ^ (b / a) / t)) * D t ^ (lam - 1)⁻¹ -
      c * t ^ (b / a) * (-(1 * (2 * (lam - 1) * b / a) *
        (t ^ (2 * (lam - 1) * b / a) / t) * (α / b ^ 2)) * (lam - 1)⁻¹ *
        (D t ^ (lam - 1)⁻¹ / D t))) / (D t ^ (lam - 1)⁻¹) ^ 2 =
    c * t ^ (b / a) / D t ^ (lam - 1)⁻¹ / (a * t) *
      (b * (D t + 2 * t ^ (2 * (lam - 1) * b / a) * (α / b ^ 2)) / D t)
  generalize c = c₀, D t = d, D t ^ (lam - 1)⁻¹ = dp, t ^ (b / a) = tb,
    t ^ (2 * (lam - 1) * b / a) = tw at hDp_ne hD_ne
  field_simp [ha.ne', hb.ne', ht_pos.ne', hμ, hD_ne, hDp_ne]; ring

/-- Strictly increasing monotonicity of `radialExtremalProfile a b lam (nitscheAlphaParam a b lam
r R)` on `Icc 1 r`. -/
theorem strictMonoOn_radialExtremalProfile {a b lam r R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    StrictMonoOn (radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R)) (Icc 1 r) := by
  set α := nitscheAlphaParam a b lam r R
  set H := radialExtremalProfile a b lam α
  refine strictMonoOn_of_deriv_pos (convex_Icc 1 r)
    ((contDiffOn_radialExtremalProfile (n := 1) ha hb hlam hr hR hN).continuousOn) ?_
  rw [interior_Icc]
  intro t ht
  have ht_cc : t ∈ Icc 1 r := ⟨ht.1.le, ht.2.le⟩
  rw [(hasDerivAt_radialExtremalProfile ha hb hlam hr hR hN ht_cc).deriv]
  have hHt_pos : 0 < H t := radialExtremalProfile_pos ha hb hlam hr hR hN ht_cc
  have hsqrt_pos : 0 < √(b ^ 2 + α * H t ^ (2 * lam - 2)) :=
    Real.sqrt_pos.mpr (radialExtremalProfile_ode_radicand_pos ha hb hlam hr hR hN ht)
  exact mul_pos (div_pos hHt_pos (mul_pos ha (zero_lt_one.trans ht.1))) hsqrt_pos

/-- `radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R)` maps `Icc 1 r` bijectively onto
`Icc 1 R`. -/
theorem bijOn_radialExtremalProfile_Icc {a b lam r R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    BijOn (radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R)) (Icc 1 r) (Icc 1 R) := by
  set α := nitscheAlphaParam a b lam r R
  set H := radialExtremalProfile a b lam α
  have hmono := strictMonoOn_radialExtremalProfile ha hb hlam hr hR hN
  have hcont := (contDiffOn_radialExtremalProfile (n := 1) ha hb hlam hr hR hN).continuousOn
  have hα_ge : -b ^ 2 ≤ α :=
    (neg_sq_le_alphaLowerBound hR.le).trans (nitscheAlphaParam_ge ha hb hlam hr hR hN)
  have hH1 : H 1 = 1 := radialExtremalProfile_one hb hα_ge
  have hHr : H r = R := radialExtremalProfile_r ha hb hlam hr hR hN
  refine ⟨fun t ht ↦ ?_, hmono.injOn, fun y hy ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · have hle := hmono.monotoneOn (left_mem_Icc.mpr hr.le) ht ht.1
      change H 1 ≤ H t at hle; rwa [hH1] at hle
    · have hle := hmono.monotoneOn ht (right_mem_Icc.mpr hr.le) ht.2
      change H t ≤ H r at hle; rwa [hHr] at hle
  · refine intermediate_value_Icc hr.le hcont ⟨?_, ?_⟩
    · change H 1 ≤ y; rw [hH1]; exact hy.1
    · change y ≤ H r; rw [hHr]; exact hy.2

/-- `radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R)` maps `Ioo 1 r` bijectively onto
`Ioo 1 R`. -/
theorem bijOn_radialExtremalProfile_Ioo {a b lam r R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    BijOn (radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R)) (Ioo 1 r) (Ioo 1 R) := by
  set α := nitscheAlphaParam a b lam r R
  set H := radialExtremalProfile a b lam α
  have hmono := strictMonoOn_radialExtremalProfile ha hb hlam hr hR hN
  have hcont := (contDiffOn_radialExtremalProfile (n := 1) ha hb hlam hr hR hN).continuousOn
  have hα_ge : -b ^ 2 ≤ α :=
    (neg_sq_le_alphaLowerBound hR.le).trans (nitscheAlphaParam_ge ha hb hlam hr hR hN)
  have hH1 : H 1 = 1 := radialExtremalProfile_one hb hα_ge
  have hHr : H r = R := radialExtremalProfile_r ha hb hlam hr hR hN
  refine ⟨fun t ht ↦ ?_, hmono.injOn.mono Ioo_subset_Icc_self, fun y hy ↦ ?_⟩
  · have ht_cc : t ∈ Icc 1 r := Ioo_subset_Icc_self ht
    refine ⟨?_, ?_⟩
    · have hlt := hmono (left_mem_Icc.mpr hr.le) ht_cc ht.1
      change H 1 < H t at hlt; rwa [hH1] at hlt
    · have hlt := hmono ht_cc (right_mem_Icc.mpr hr.le) ht.2
      change H t < H r at hlt; rwa [hHr] at hlt
  · obtain ⟨t, ht_cc, ht_eq⟩ := intermediate_value_Icc hr.le hcont
      ⟨show H 1 ≤ y by rw [hH1]; exact hy.1.le, show y ≤ H r by rw [hHr]; exact hy.2.le⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht_cc.1 ?_, lt_of_le_of_ne ht_cc.2 ?_⟩, ht_eq⟩
    · rintro rfl; change H 1 = y at ht_eq; linarith [hH1, hy.1]
    · intro heq; rw [heq] at ht_eq; change H r = y at ht_eq; linarith [hHr, hy.2]

/-- Exact 1D weighted combined energy evaluation `(2.25)` for the extremal radial profile
`H := radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R)` on `[1, r]`. -/
theorem integral_radialExtremalProfile_energy {a b lam r R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    2 * π * ∫ t in (1 : ℝ)..r,
        (a ^ 2 * t ^ 2 *
          deriv (radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R)) t ^ 2 +
          b ^ 2 * radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R) t ^ 2) /
          (t * radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R) t ^ (2 * lam)) =
      (2 * π * a * b / (lam - 1)) *
        (√(1 + nitscheAlphaParam a b lam r R / b ^ 2) -
          R ^ (1 - lam) * √(R ^ (2 - 2 * lam) + nitscheAlphaParam a b lam r R / b ^ 2)) := by
  set α := nitscheAlphaParam a b lam r R
  set H := radialExtremalProfile a b lam α
  have hμ : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hα_ge : -b ^ 2 ≤ α :=
    (neg_sq_le_alphaLowerBound hR.le).trans (nitscheAlphaParam_ge ha hb hlam hr hR hN)
  have hH1 : H 1 = 1 := radialExtremalProfile_one hb hα_ge
  have hHr : H r = R := radialExtremalProfile_r ha hb hlam hr hR hN
  have hcont_H : ContinuousOn H (Icc 1 r) :=
    (contDiffOn_radialExtremalProfile (n := 1) ha hb hlam hr hR hN).continuousOn
  have h_integrand_eq : ∀ t ∈ Icc 1 r,
      (a ^ 2 * t ^ 2 * deriv H t ^ 2 + b ^ 2 * H t ^ 2) / (t * H t ^ (2 * lam)) =
        (2 * b ^ 2 * H t ^ 2 + α * H t ^ (2 * lam)) / (t * H t ^ (2 * lam)) := by
    intro t ht
    have hder := (hasDerivAt_radialExtremalProfile ha hb hlam hr hR hN ht).deriv
    have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
    have hHt_pos : 0 < H t := radialExtremalProfile_pos ha hb hlam hr hR hN ht
    have hsq : √(b ^ 2 + α * H t ^ (2 * lam - 2)) ^ 2 = b ^ 2 + α * H t ^ (2 * lam - 2) :=
      Real.sq_sqrt (radialExtremalProfile_ode_radicand_nonneg ha hb hlam hr hR hN ht)
    have hH2_mul : H t ^ 2 * H t ^ (2 * lam - 2) = H t ^ (2 * lam) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hHt_pos]; congr 1; ring
    rw [hder, mul_pow, div_pow, mul_pow, hsq]
    have hat : a ^ 2 * t ^ 2 ≠ 0 := (mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos ht_pos)).ne'
    have hcancel : a ^ 2 * t ^ 2 *
        (H t ^ 2 / (a ^ 2 * t ^ 2) * (b ^ 2 + α * H t ^ (2 * lam - 2))) =
        H t ^ 2 * (b ^ 2 + α * H t ^ (2 * lam - 2)) := by field_simp [hat]
    rw [hcancel]; congr 1; linear_combination α * hH2_mul
  set G : ℝ → ℝ := fun t ↦
    -(a / (lam - 1)) * (H t ^ (2 - 2 * lam) * √(b ^ 2 + α * H t ^ (2 * lam - 2)))
  have hG_cont : ContinuousOn G (Icc 1 r) := by
    have hH_pow1 := hcont_H.rpow_const (p := 2 - 2 * lam) fun t ht ↦
      Or.inl (radialExtremalProfile_pos ha hb hlam hr hR hN ht).ne'
    have hH_pow2 := hcont_H.rpow_const (p := 2 * lam - 2) fun t ht ↦
      Or.inl (radialExtremalProfile_pos ha hb hlam hr hR hN ht).ne'
    exact continuousOn_const.mul
      (hH_pow1.mul (continuousOn_const.add (continuousOn_const.mul hH_pow2)).sqrt)
  have hG_deriv : ∀ t ∈ Ioo 1 r,
      HasDerivAt G ((a ^ 2 * t ^ 2 * deriv H t ^ 2 + b ^ 2 * H t ^ 2) /
        (t * H t ^ (2 * lam))) t := by
    intro t ht
    have ht_cc : t ∈ Icc 1 r := Ioo_subset_Icc_self ht
    have ht_pos : 0 < t := zero_lt_one.trans ht.1
    have hHt_pos : 0 < H t := radialExtremalProfile_pos ha hb hlam hr hR hN ht_cc
    have hrad_pos := radialExtremalProfile_ode_radicand_pos ha hb hlam hr hR hN ht
    have hHd := hasDerivAt_radialExtremalProfile ha hb hlam hr hR hN ht_cc
    have h1 := hHd.rpow_const (p := 2 - 2 * lam) (Or.inl hHt_pos.ne')
    have h2 := ((hHd.rpow_const (p := 2 * lam - 2) (Or.inl hHt_pos.ne')).const_mul α).const_add
      (b ^ 2)
    have hprod := (h1.mul (h2.sqrt hrad_pos.ne')).const_mul (-(a / (lam - 1)))
    refine hprod.congr_deriv ?_
    rw [h_integrand_eq t ht_cc]
    set S := √(b ^ 2 + α * H t ^ (2 * lam - 2))
    have hS_pos : 0 < S := Real.sqrt_pos.mpr hrad_pos
    have hS_sq : S ^ 2 = b ^ 2 + α * H t ^ (2 * lam - 2) := Real.sq_sqrt hrad_pos.le
    have hH_a : H t * H t ^ (1 - 2 * lam) = H t ^ (2 - 2 * lam) := by
      calc _ = H t ^ (1 : ℝ) * H t ^ (1 - 2 * lam) := by rw [Real.rpow_one]
        _ = H t ^ (1 + (1 - 2 * lam)) := (Real.rpow_add hHt_pos _ _).symm
        _ = _ := by congr 1; ring
    have hH_b : H t ^ (2 - 2 * lam) * H t * H t ^ (2 * lam - 3) = 1 := by
      calc _ = H t ^ (2 - 2 * lam) * H t ^ (1 : ℝ) * H t ^ (2 * lam - 3) := by rw [Real.rpow_one]
        _ = H t ^ (2 - 2 * lam + 1 + (2 * lam - 3)) := by
          rw [Real.rpow_add hHt_pos, Real.rpow_add hHt_pos]
        _ = 1 := by rw [show 2 - 2 * lam + 1 + (2 * lam - 3) = 0 by ring, Real.rpow_zero]
    have hH_c : H t ^ (2 - 2 * lam) * H t ^ (2 * lam) = H t ^ 2 := by
      calc _ = H t ^ (2 - 2 * lam + 2 * lam) := (Real.rpow_add hHt_pos _ _).symm
        _ = H t ^ (2 : ℝ) := by congr 1; ring
        _ = _ := Real.rpow_natCast _ 2
    have hH_d : H t ^ (2 - 2 * lam) * H t ^ (2 * lam - 2) = 1 := by
      calc _ = H t ^ (2 - 2 * lam + (2 * lam - 2)) := (Real.rpow_add hHt_pos _ _).symm
        _ = 1 := by rw [show 2 - 2 * lam + (2 * lam - 2) = 0 by ring, Real.rpow_zero]
    have hH2_pos : 0 < H t ^ (2 * lam) := Real.rpow_pos_of_pos hHt_pos _
    rw [show H t ^ (2 - 2 * lam - 1) = H t ^ (1 - 2 * lam) by congr 1; ring,
      show H t ^ (2 * lam - 2 - 1) = H t ^ (2 * lam - 3) by congr 1; ring]
    have hclear1 : H t / (a * t) * S * (2 - 2 * lam) * H t ^ (1 - 2 * lam) * S =
        (2 - 2 * lam) * S ^ 2 * H t ^ (2 - 2 * lam) / (a * t) := by
      calc _ = (2 - 2 * lam) * S ^ 2 * (H t * H t ^ (1 - 2 * lam)) / (a * t) := by ring
        _ = _ := by rw [hH_a]
    have hclear2 : H t ^ (2 - 2 * lam) *
          (α * (H t / (a * t) * S * (2 * lam - 2) * H t ^ (2 * lam - 3)) / (2 * S)) =
        α * (lam - 1) / (a * t) := by
      have hnum2 : H t ^ (2 - 2 * lam) *
          (α * (H t / (a * t) * S * (2 * lam - 2) * H t ^ (2 * lam - 3))) =
          2 * S * α * (lam - 1) * (H t ^ (2 - 2 * lam) * H t * H t ^ (2 * lam - 3)) / (a * t) := by
        ring
      rw [mul_div_assoc', hnum2, hH_b, mul_one]; field_simp [ha.ne', ht_pos.ne', hS_pos.ne']
    have hLHS_simp : -(a / (lam - 1)) *
        (H t / (a * t) * S * (2 - 2 * lam) * H t ^ (1 - 2 * lam) * S +
          H t ^ (2 - 2 * lam) *
            (α * (H t / (a * t) * S * (2 * lam - 2) * H t ^ (2 * lam - 3)) / (2 * S))) =
        (2 * S ^ 2 * H t ^ (2 - 2 * lam) - α) / t := by
      rw [hclear1, hclear2]; field_simp [ha.ne', ht_pos.ne', hμ]; ring
    rw [hLHS_simp, hS_sq]
    have hexpand : (2 * (b ^ 2 + α * H t ^ (2 * lam - 2)) * H t ^ (2 - 2 * lam) - α) *
        H t ^ (2 * lam) = 2 * b ^ 2 * H t ^ 2 + α * H t ^ (2 * lam) := by
      calc _ = 2 * b ^ 2 * (H t ^ (2 - 2 * lam) * H t ^ (2 * lam)) +
          2 * α * (H t ^ (2 - 2 * lam) * H t ^ (2 * lam - 2)) * H t ^ (2 * lam) -
          α * H t ^ (2 * lam) := by ring
        _ = _ := by rw [hH_c, hH_d]; ring
    rw [← hexpand]; field_simp [ht_pos.ne', hH2_pos.ne']
  have h_integrable : IntervalIntegrable
      (fun t ↦ (a ^ 2 * t ^ 2 * deriv H t ^ 2 + b ^ 2 * H t ^ 2) / (t * H t ^ (2 * lam)))
      MeasureTheory.volume 1 r := by
    refine ContinuousOn.intervalIntegrable_of_Icc hr.le (ContinuousOn.congr ?_ h_integrand_eq)
    have hH2 := hcont_H.pow 2
    have hH2lam := hcont_H.rpow_const (p := 2 * lam) fun t ht ↦
      Or.inl (radialExtremalProfile_pos ha hb hlam hr hR hN ht).ne'
    exact ((continuousOn_const.mul hH2).add (continuousOn_const.mul hH2lam)).div
      (continuousOn_id.mul hH2lam) fun t ht ↦
        (mul_pos (zero_lt_one.trans_le ht.1)
          (Real.rpow_pos_of_pos (radialExtremalProfile_pos ha hb hlam hr hR hN ht) _)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le hG_cont hG_deriv h_integrable]
  have hG1 : G 1 = -(a / (lam - 1)) * (b * √(1 + α / b ^ 2)) := by
    dsimp only [G]
    rw [hH1, Real.one_rpow, Real.one_rpow, one_mul, mul_one,
      show b ^ 2 + α = b ^ 2 * (1 + α / b ^ 2) by field_simp [hb.ne'],
      Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
  have hGr : G r = -(a / (lam - 1)) *
      (b * R ^ (1 - lam) * √(R ^ (2 - 2 * lam) + α / b ^ 2)) := by
    dsimp only [G]; rw [hHr]
    have hR1m : R ^ (2 - 2 * lam) = R ^ (1 - lam) * R ^ (1 - lam) := by
      rw [← Real.rpow_add hR_pos]; congr 1; ring
    have hR2m : R ^ (1 - lam) * √(b ^ 2 + α * R ^ (2 * lam - 2)) =
        b * √(R ^ (2 - 2 * lam) + α / b ^ 2) := by
      have h1 : R ^ (1 - lam) = √(R ^ (2 - 2 * lam)) := by
        rw [hR1m, Real.sqrt_mul_self (Real.rpow_pos_of_pos hR_pos _).le]
      have hRexp : R ^ (2 - 2 * lam) * R ^ (2 * lam - 2) = 1 := by
        rw [← Real.rpow_add hR_pos, show 2 - 2 * lam + (2 * lam - 2) = 0 by ring, Real.rpow_zero]
      have h3 : R ^ (2 - 2 * lam) * (b ^ 2 + α * R ^ (2 * lam - 2)) =
          R ^ (2 - 2 * lam) * b ^ 2 + α := by linear_combination α * hRexp
      calc _ = √(R ^ (2 - 2 * lam)) * √(b ^ 2 + α * R ^ (2 * lam - 2)) := by rw [← h1]
        _ = √(R ^ (2 - 2 * lam) * (b ^ 2 + α * R ^ (2 * lam - 2))) :=
          (Real.sqrt_mul (Real.rpow_nonneg hR_pos.le _) _).symm
        _ = √(b ^ 2 * (R ^ (2 - 2 * lam) + α / b ^ 2)) := by
          congr 1; rw [h3]; field_simp [hb.ne']
        _ = √(b ^ 2) * √(R ^ (2 - 2 * lam) + α / b ^ 2) := Real.sqrt_mul (sq_nonneg b) _
        _ = _ := by rw [Real.sqrt_sq hb.le]
    calc _ = -(a / (lam - 1)) *
          (R ^ (1 - lam) * (R ^ (1 - lam) * √(b ^ 2 + α * R ^ (2 * lam - 2)))) := by
          rw [hR1m]; ring
      _ = _ := by rw [hR2m]; ring
  rw [hGr, hG1]; ring

/-! ### 3. Logarithmic power profile and exact 1D energy (`λ = 1`) -/

/-- At `t = 1`, `logPowerProfile r R 1 = 1`. -/
@[simp, grind =]
theorem logPowerProfile_one (r R : ℝ) : logPowerProfile r R 1 = 1 := by
  rw [logPowerProfile_def, Real.one_rpow]

/-- At `t = r`, `logPowerProfile r R r = R` whenever `1 < r` and `0 < R`. -/
theorem logPowerProfile_r {r R : ℝ} (hr : 1 < r) (hR : 0 < R) : logPowerProfile r R r = R := by
  rw [logPowerProfile_def, Real.rpow_def_of_pos (zero_lt_one.trans hr),
    mul_div_cancel₀ _ (Real.log_pos hr).ne', Real.exp_log hR]

/-- On `Icc 1 r` (for `1 < r`), `logPowerProfile r R` is strictly positive. -/
theorem logPowerProfile_pos {r R t : ℝ} (ht : 0 < t) : 0 < logPowerProfile r R t := by
  rw [logPowerProfile_def]; exact Real.rpow_pos_of_pos ht _

/-- Smoothness (`ContDiffOn ℝ n`) of `logPowerProfile r R` on `Icc 1 r` (for `1 ≤ r`). -/
theorem contDiffOn_logPowerProfile {r R : ℝ} {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (logPowerProfile r R) (Icc 1 r) := fun _ ht ↦
  (contDiffAt_id.rpow_const_of_ne (zero_lt_one.trans_le ht.1).ne').contDiffWithinAt

/-- Exact derivative of `logPowerProfile r R` at any `t > 0`. -/
theorem hasDerivAt_logPowerProfile {r R t : ℝ} (ht : 0 < t) :
    HasDerivAt (logPowerProfile r R)
      ((Real.log R / Real.log r) * t ^ (Real.log R / Real.log r - 1)) t := by
  have h := (hasDerivAt_id t).rpow_const (p := Real.log R / Real.log r) (Or.inl ht.ne')
  change HasDerivAt (logPowerProfile r R) _ t at h
  refine h.congr_deriv ?_; dsimp only [id_eq]; ring

/-- For `1 < r` and `1 < R`, `logPowerProfile r R` is strictly increasing on `Icc 1 r`. -/
theorem strictMonoOn_logPowerProfile {r R : ℝ} (hr : 1 < r) (hR : 1 < R) :
    StrictMonoOn (logPowerProfile r R) (Icc 1 r) := by
  have hexp : 0 < Real.log R / Real.log r := div_pos (Real.log_pos hR) (Real.log_pos hr)
  exact fun _ hx _ _ hxy ↦ Real.rpow_lt_rpow (zero_lt_one.trans_le hx.1).le hxy hexp

/-- For `1 < r` and `1 < R`, `logPowerProfile r R` maps `Icc 1 r` bijectively onto `Icc 1 R`. -/
theorem bijOn_logPowerProfile_Icc {r R : ℝ} (hr : 1 < r) (hR : 1 < R) :
    BijOn (logPowerProfile r R) (Icc 1 r) (Icc 1 R) := by
  have hmono := strictMonoOn_logPowerProfile hr hR
  have hcont := (contDiffOn_logPowerProfile (r := r) (R := R) (n := 1)).continuousOn
  have h1 := logPowerProfile_one r R
  have hr_eq := logPowerProfile_r hr (zero_lt_one.trans hR)
  refine ⟨fun t ht ↦ ?_, hmono.injOn, fun y hy ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [← h1]; exact hmono.monotoneOn (left_mem_Icc.mpr hr.le) ht ht.1
    · have := hmono.monotoneOn ht (right_mem_Icc.mpr hr.le) ht.2; rwa [hr_eq] at this
  · exact intermediate_value_Icc hr.le hcont (by rw [h1, hr_eq]; exact hy)

/-- For `1 < r` and `1 < R`, `logPowerProfile r R` maps `Ioo 1 r` bijectively onto `Ioo 1 R`. -/
theorem bijOn_logPowerProfile_Ioo {r R : ℝ} (hr : 1 < r) (hR : 1 < R) :
    BijOn (logPowerProfile r R) (Ioo 1 r) (Ioo 1 R) := by
  have hmono := strictMonoOn_logPowerProfile hr hR
  have hcont := (contDiffOn_logPowerProfile (r := r) (R := R) (n := 1)).continuousOn
  have h1 := logPowerProfile_one r R
  have hr_eq := logPowerProfile_r hr (zero_lt_one.trans hR)
  refine ⟨fun t ht ↦ ?_, hmono.injOn.mono Ioo_subset_Icc_self, fun y hy ↦ ?_⟩
  · have ht_cc : t ∈ Icc 1 r := Ioo_subset_Icc_self ht
    refine ⟨?_, ?_⟩
    · rw [← h1]; exact hmono (left_mem_Icc.mpr hr.le) ht_cc ht.1
    · have := hmono ht_cc (right_mem_Icc.mpr hr.le) ht.2; rwa [hr_eq] at this
  · obtain ⟨t, ht_cc, ht_eq⟩ := intermediate_value_Icc hr.le hcont
      (by rw [h1, hr_eq]; exact ⟨hy.1.le, hy.2.le⟩)
    refine ⟨t, ⟨lt_of_le_of_ne ht_cc.1 ?_, lt_of_le_of_ne ht_cc.2 ?_⟩, ht_eq⟩
    · rintro rfl; linarith [h1, hy.1]
    · rintro rfl; linarith [hr_eq, hy.2]

/-- Exact 1D weighted combined energy evaluation `(2.30)` for `logPowerProfile r R` on `[1, r]`
when `1 < r` and `1 < R`. -/
theorem integral_logPowerProfile_energy (a b : ℝ) {r R : ℝ} (hr : 1 < r) (hR : 1 < R) :
    2 * π * ∫ t in (1 : ℝ)..r,
        (a ^ 2 * t ^ 2 * deriv (logPowerProfile r R) t ^ 2 +
          b ^ 2 * logPowerProfile r R t ^ 2) /
          (t * logPowerProfile r R t ^ 2) =
      2 * π * Real.log R *
        (a ^ 2 * (Real.log R / Real.log r) + b ^ 2 * (Real.log r / Real.log R)) := by
  set c := Real.log R / Real.log r
  have hlogr : Real.log r ≠ 0 := (Real.log_pos hr).ne'
  have hlogR : Real.log R ≠ 0 := (Real.log_pos hR).ne'
  have h_eq : EqOn
      (fun t ↦ (a ^ 2 * t ^ 2 * deriv (logPowerProfile r R) t ^ 2 +
        b ^ 2 * logPowerProfile r R t ^ 2) / (t * logPowerProfile r R t ^ 2))
      (fun t ↦ (a ^ 2 * c ^ 2 + b ^ 2) * t⁻¹) (Icc 1 r) := by
    intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
    have hder := (hasDerivAt_logPowerProfile (r := r) (R := R) ht_pos).deriv
    have hH_pos : 0 < logPowerProfile r R t := logPowerProfile_pos ht_pos
    have ht_mul : t * t ^ (c - 1) = logPowerProfile r R t := by
      rw [logPowerProfile_def]
      calc _ = t ^ (1 : ℝ) * t ^ (c - 1) := by rw [Real.rpow_one]
        _ = t ^ (1 + (c - 1)) := (Real.rpow_add ht_pos _ _).symm
        _ = _ := by congr 1; ring
    dsimp only; rw [hder]
    have hnum : a ^ 2 * t ^ 2 * (c * t ^ (c - 1)) ^ 2 + b ^ 2 * logPowerProfile r R t ^ 2 =
        (a ^ 2 * c ^ 2 + b ^ 2) * logPowerProfile r R t ^ 2 := by
      calc _ = a ^ 2 * c ^ 2 * (t * t ^ (c - 1)) ^ 2 + b ^ 2 * logPowerProfile r R t ^ 2 := by ring
        _ = _ := by rw [ht_mul]; ring
    rw [hnum]; field_simp [ht_pos.ne', hH_pos.ne']
  have h_int_eq :
      ∫ t in (1 : ℝ)..r,
        (a ^ 2 * t ^ 2 * deriv (logPowerProfile r R) t ^ 2 +
          b ^ 2 * logPowerProfile r R t ^ 2) /
          (t * logPowerProfile r R t ^ 2) =
      ∫ t in (1 : ℝ)..r, (a ^ 2 * c ^ 2 + b ^ 2) * t⁻¹ :=
    intervalIntegral.integral_congr fun t ht ↦ h_eq (Set.uIcc_of_le hr.le ▸ ht)
  rw [h_int_eq, intervalIntegral.integral_const_mul,
    integral_inv (Set.notMem_uIcc_of_lt zero_lt_one (zero_lt_one.trans hr)), div_one]
  dsimp only [c]; field_simp [hlogr, hlogR]

/-! ### 4. Remarks 1.2–1.5: specializations at `λ = 0` and `λ = 2` -/

/-- Remark 1.4 (`λ = 0`, display `(1.12)`): for `0 < a`, `0 < b`, `1 ≤ r`, `1 ≤ R`,
`SatisfiesNitsche a b 0 r R` is equivalent to `R ≥ (1 + r ^ (2 * b / a)) / (2 * r ^ (b / a))`. -/
theorem satisfiesNitsche_zero_iff {a b r R : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 1 ≤ r)
    (hR : 1 ≤ R) :
    SatisfiesNitsche a b 0 r R ↔ (1 + r ^ (2 * b / a)) / (2 * r ^ (b / a)) ≤ R := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hba_pos : 0 < b / a := div_pos hb ha
  have hab_pos : 0 < a / b := div_pos ha hb
  have hrpow_pos : 0 < r ^ (b / a) := Real.rpow_pos_of_pos hr_pos _
  have hrpow_ge1 : 1 ≤ r ^ (b / a) := Real.one_le_rpow hr hba_pos.le
  rw [satisfiesNitsche_iff, nitscheBound_def, show |(0 : ℝ) - 1| = 1 by norm_num,
    inv_one, one_mul, Real.rpow_one, mul_one,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
  have hbase_nn : 0 ≤ R + √(R ^ 2 - 1) := by positivity
  have hr_le_iff : r ≤ (R + √(R ^ 2 - 1)) ^ (a / b) ↔ r ^ (b / a) ≤ R + √(R ^ 2 - 1) := by
    constructor
    · intro h
      have h1 := Real.rpow_le_rpow hr_pos.le h hba_pos.le
      rw [← Real.rpow_mul hbase_nn] at h1
      simpa [show a / b * (b / a) = 1 by field_simp [ha.ne', hb.ne']] using h1
    · intro h
      have h1 := Real.rpow_le_rpow hrpow_pos.le h hab_pos.le
      rw [← Real.rpow_mul hr_pos.le] at h1
      simpa [show b / a * (a / b) = 1 by field_simp [ha.ne', hb.ne']] using h1
  rw [hr_le_iff]
  have h2eq : (1 + r ^ (2 * b / a)) / (2 * r ^ (b / a)) =
      (r ^ (b / a) + (r ^ (b / a))⁻¹) / 2 := by
    rw [show r ^ (2 * b / a) = (r ^ (b / a)) ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; congr 1; ring]
    field_simp [hrpow_pos.ne']; ring
  rw [show (1 + r ^ ((2 : ℕ) * b / a)) / ((2 : ℕ) * r ^ (b / a)) =
      (1 + r ^ (2 * b / a)) / (2 * r ^ (b / a)) by norm_num, h2eq]
  have hsR_sq : √(R ^ 2 - 1) ^ 2 = R ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hR_sum_pos : 0 < R + √(R ^ 2 - 1) := by positivity
  constructor
  · intro h
    have hrecip : (R + √(R ^ 2 - 1))⁻¹ = R - √(R ^ 2 - 1) :=
      inv_eq_of_mul_eq_one_right (by linear_combination -hsR_sq)
    have hinv_le1 : (R + √(R ^ 2 - 1))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Real.sqrt_nonneg (R ^ 2 - 1)])
    have hprod : 0 ≤ (R + √(R ^ 2 - 1) - r ^ (b / a)) *
        (r ^ (b / a) - (R + √(R ^ 2 - 1))⁻¹) := mul_nonneg (by linarith) (by linarith)
    have hmul_id : (R + √(R ^ 2 - 1)) * (R + √(R ^ 2 - 1))⁻¹ = 1 :=
      mul_inv_cancel₀ hR_sum_pos.ne'
    have hid_r : r ^ (b / a) * (r ^ (b / a))⁻¹ = 1 := mul_inv_cancel₀ hrpow_pos.ne'
    have hM : R + √(R ^ 2 - 1) + (R + √(R ^ 2 - 1))⁻¹ = 2 * R := by linarith
    generalize r ^ (b / a) = ρ at hrpow_pos hprod hid_r ⊢
    have hclear : 0 ≤ ρ * ((R + √(R ^ 2 - 1) + (R + √(R ^ 2 - 1))⁻¹) - (ρ + ρ⁻¹)) := by
      have hexp : (R + √(R ^ 2 - 1) - ρ) * (ρ - (R + √(R ^ 2 - 1))⁻¹) +
          (R + √(R ^ 2 - 1)) * (R + √(R ^ 2 - 1))⁻¹ - ρ * ρ⁻¹ =
          ρ * ((R + √(R ^ 2 - 1) + (R + √(R ^ 2 - 1))⁻¹) - (ρ + ρ⁻¹)) := by ring
      linarith
    linarith [nonneg_of_mul_nonneg_right hclear hrpow_pos]
  · intro h
    have hsub_ge : (r ^ (b / a) - (r ^ (b / a))⁻¹) / 2 ≥ 0 := by
      have := inv_le_one_of_one_le₀ hrpow_ge1; linarith
    have hsq_le : ((r ^ (b / a) - (r ^ (b / a))⁻¹) / 2) ^ 2 ≤ R ^ 2 - 1 := by
      have hid : r ^ (b / a) * (r ^ (b / a))⁻¹ = 1 := mul_inv_cancel₀ hrpow_pos.ne'
      have h0_le : 0 ≤ (r ^ (b / a) + (r ^ (b / a))⁻¹) / 2 := by
        have := inv_pos.mpr hrpow_pos; linarith
      generalize r ^ (b / a) = ρ at hid hsub_ge h h0_le ⊢
      have h1 : ((ρ + ρ⁻¹) / 2) ^ 2 - 1 = ((ρ - ρ⁻¹) / 2) ^ 2 := by
        have h2 : ((ρ + ρ⁻¹) / 2) ^ 2 - ρ * ρ⁻¹ = ((ρ - ρ⁻¹) / 2) ^ 2 := by ring
        linarith
      nlinarith
    have hsqrt_le : (r ^ (b / a) - (r ^ (b / a))⁻¹) / 2 ≤ √(R ^ 2 - 1) := by
      rw [← Real.sqrt_sq hsub_ge]; exact Real.sqrt_le_sqrt hsq_le
    linarith

/-- Remark 1.2 (`λ = 0`): specialization of `radialExtremalProfile a b 0 alpha t` matching
Kalaj's radial extremal mapping formula. -/
theorem radialExtremalProfile_zero_eq (a b alpha t : ℝ) :
    radialExtremalProfile a b 0 alpha t =
      ((1 + √(1 + alpha / b ^ 2)) ^ 2 - t ^ (-2 * b / a) * (alpha / b ^ 2)) /
        (2 * (1 + √(1 + alpha / b ^ 2))) * t ^ (b / a) := by
  rw [radialExtremalProfile_eq, show ((0 : ℝ) - 1)⁻¹ = -1 by norm_num,
    show 2 * ((0 : ℝ) - 1) * b / a = -2 * b / a by ring,
    Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_neg_one]
  set u := √(1 + alpha / b ^ 2); set w := t ^ (-2 * b / a)
  set s := t ^ (b / a); set k := alpha / b ^ 2
  rw [div_inv_eq_mul, div_eq_mul_inv, mul_inv_rev]; ring

/-- Remark 1.5 (`λ = 2`, display `(1.13)`): `SatisfiesNitsche a b 2 r R` is equivalent to
`r ≤ (R + √(R ^ 2 - 1)) ^ (a / b)`. -/
theorem satisfiesNitsche_two_iff (a b r R : ℝ) :
    SatisfiesNitsche a b 2 r R ↔ r ≤ (R + √(R ^ 2 - 1)) ^ (a / b) := by
  rw [satisfiesNitsche_iff, nitscheBound_def, show |(2 : ℝ) - 1| = 1 by norm_num,
    inv_one, one_mul, Real.rpow_one, mul_one,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast]

/-- Remark 1.3 (`λ = 2`, display `(1.14)`): specialization of `radialExtremalProfile a b 2 alpha t`.
-/
theorem radialExtremalProfile_two_eq (a b alpha t : ℝ) :
    radialExtremalProfile a b 2 alpha t =
      (2 * (1 + √(1 + alpha / b ^ 2)) * t ^ (b / a)) /
        ((1 + √(1 + alpha / b ^ 2)) ^ 2 - t ^ (2 * b / a) * (alpha / b ^ 2)) := by
  rw [radialExtremalProfile_eq, show ((2 : ℝ) - 1)⁻¹ = 1 by norm_num,
    show 2 * ((2 : ℝ) - 1) * b / a = 2 * b / a by ring,
    Real.rpow_one, Real.rpow_one, Real.rpow_one]

/-- Remark 1.3 (`λ = 2`, display `(1.15)`): specialization of `nitscheAlphaRHS a b 2 r alpha`. -/
theorem nitscheAlphaRHS_two_eq (a b r alpha : ℝ) :
    nitscheAlphaRHS a b 2 r alpha =
      (2 * (1 + √(1 + alpha / b ^ 2)) * r ^ (b / a)) /
        ((1 + √(1 + alpha / b ^ 2)) ^ 2 - r ^ (2 * b / a) * (alpha / b ^ 2)) :=
  radialExtremalProfile_two_eq a b alpha r

end Papers.arxiv_2401_09948
