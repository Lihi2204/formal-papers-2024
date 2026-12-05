module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Michael M. H. Pang,
   "Optimal power‐weighted Birman–Hardy–Rellich‐type inequalities on finite intervals and
   annuli", arXiv:2408.01884, https://arxiv.org/abs/2408.01884, DOI:
   https://doi.org/10.1112/blms.70063. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.ComplexW12.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.BilinearMap
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Optimal Power-Weighted Differential Hardy Inequalities on Finite Intervals

This module formalizes Theorem 3.1 (`\lb{t3.1}`, eqs. `\lb{1.4}`--`\lb{1.5}` and
`\lb{3.1}`--`\lb{3.12}`) of Fritz Gesztesy and Michael M. H. Pang, *Optimal Power-Weighted
Birman--Hardy--Rellich-type Inequalities on Finite Intervals and Annuli* (`arXiv:2408.01884`),
under standard Lean axioms.

The first-order inequality is proved via an elementary Picone identity using the explicit positive
ground-state eigenfunction `diffHardyExtremal α a b` of the Sturm--Liouville expression
`-(x^α φ')' = diffHardyConst α a b · x^(α-2) φ`, and then extended by continuity to
`W_0^{1,2}((a, b))` and `W_0^{1,2}((a, b); ℂ)`.

## Main declarations

* `Papers.«arxiv-2408.01884».intervalOpen`: the open interval `(a, b)` as an element of
  `TopologicalSpace.Opens ℝ`.
* `Papers.«arxiv-2408.01884».diffHardyConst`: the optimal constant
  `(1 - α)^2 / 4 + (π / log (b / a))^2`.
* `Papers.«arxiv-2408.01884».diffHardyExtremal`: the extremal function
  `x ^ ((1 - α) / 2) * sin (π * log (x / a) / log (b / a))`.
* `Papers.«arxiv-2408.01884».diffHardy_ineq_smooth`,
  `Papers.«arxiv-2408.01884».diffHardy_ineq_smooth_setIntegral`:
  first-order power-weighted differential Hardy inequality for compactly supported `C^1` functions
  with values in any `[RCLike 𝕜]`.
* `Papers.«arxiv-2408.01884».diffHardy_ineq_w1p0`,
  `Papers.«arxiv-2408.01884».diffHardy_ineq_w12ZeroComplex`:
  first-order power-weighted differential Hardy inequality on real and complex `W_0^{1,2}((a, b))`.
* `Papers.«arxiv-2408.01884».exists_w1p0_diffHardyExtremal`,
  `Papers.«arxiv-2408.01884».diffHardy_equality_extremal`,
  `Papers.«arxiv-2408.01884».diffHardy_extremal_rhs_pos`,
  `Papers.«arxiv-2408.01884».diffHardyConst_optimal`:
  membership of the extremal function in `W_0^{1,2}((a, b))`, attainment of equality, and
  optimality of `diffHardyConst`.

## Source correspondence

Formalizes Theorem 3.1 (`\lb{t3.1}`) of `main.tex` (compiled text
strictly before `\end{document}`):
* `\lb{1.4}`, `\lb{1.5}`, `\lb{t3.1}`, `\lb{3.1}`--`\lb{3.12}`:
  `diffHardyConst`, `diffHardyExtremal`, `diffHardy_ineq_smooth`, `diffHardy_ineq_w1p0`,
  `diffHardy_ineq_w12ZeroComplex`, `exists_w1p0_diffHardyExtremal`, `diffHardy_equality_extremal`,
  `diffHardyConst_optimal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_01884

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal Gradient Topology

/-! ### Interval domain, differential Hardy constant, and extremal function -/

/-- The open interval `(a, b)` as an element of `TopologicalSpace.Opens ℝ`. -/
def intervalOpen (a b : ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨Set.Ioo a b, isOpen_Ioo⟩

/-- Definitional unfolding lemma for `intervalOpen`. -/
theorem intervalOpen_def (a b : ℝ) :
    intervalOpen a b = ⟨Set.Ioo a b, isOpen_Ioo⟩ :=
  rfl

@[simp]
theorem coe_intervalOpen (a b : ℝ) :
    ((intervalOpen a b : TopologicalSpace.Opens ℝ) : Set ℝ) = Set.Ioo a b :=
  rfl

/-- The optimal constant `(1 - α)^2 / 4 + (π / log (b / a))^2` in the power-weighted differential
Hardy inequality on `(a, b)`. -/
noncomputable def diffHardyConst (α a b : ℝ) : ℝ :=
  (1 - α) ^ 2 / 4 + (Real.pi / Real.log (b / a)) ^ 2

/-- Definitional unfolding lemma for `diffHardyConst`. -/
theorem diffHardyConst_def (α a b : ℝ) :
    diffHardyConst α a b = (1 - α) ^ 2 / 4 + (Real.pi / Real.log (b / a)) ^ 2 :=
  rfl

/-- For `0 < a < b`, the optimal differential Hardy constant `diffHardyConst α a b` is strictly
positive. -/
theorem diffHardyConst_pos {α a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < diffHardyConst α a b := by
  have hlog : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have hpi : 0 < Real.pi / Real.log (b / a) := div_pos Real.pi_pos hlog
  have hsq : 0 ≤ (1 - α) ^ 2 / 4 := by positivity
  rw [diffHardyConst_def]
  linarith [sq_pos_of_pos hpi]

/-- The extremal function `x ↦ x ^ ((1 - α) / 2) * sin (π * log (x / a) / log (b / a))` for the
power-weighted differential Hardy inequality on `(a, b)`. -/
noncomputable def diffHardyExtremal (α a b x : ℝ) : ℝ :=
  x ^ ((1 - α) / 2) * Real.sin (Real.pi * Real.log (x / a) / Real.log (b / a))

/-- Definitional unfolding lemma for `diffHardyExtremal`. -/
theorem diffHardyExtremal_def (α a b x : ℝ) :
    diffHardyExtremal α a b x =
      x ^ ((1 - α) / 2) * Real.sin (Real.pi * Real.log (x / a) / Real.log (b / a)) :=
  rfl

/-- For `0 < a < b`, the extremal function `diffHardyExtremal α a b` is strictly positive on
`(a, b)`. -/
theorem diffHardyExtremal_pos_on_Ioo {α a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : x ∈ Set.Ioo a b) : 0 < diffHardyExtremal α a b x := by
  have hxpos : 0 < x := ha.trans hx.1
  have hlog_ba : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have hlog_xa_pos : 0 < Real.log (x / a) := Real.log_pos ((one_lt_div ha).mpr hx.1)
  have hlog_xa_lt : Real.log (x / a) < Real.log (b / a) :=
    Real.log_lt_log (div_pos hxpos ha) ((div_lt_div_iff_of_pos_right ha).mpr hx.2)
  have harg_pos : 0 < Real.pi * Real.log (x / a) / Real.log (b / a) :=
    div_pos (mul_pos Real.pi_pos hlog_xa_pos) hlog_ba
  have harg_lt : Real.pi * Real.log (x / a) / Real.log (b / a) < Real.pi := by
    rw [div_lt_iff₀ hlog_ba]
    exact mul_lt_mul_of_pos_left hlog_xa_lt Real.pi_pos
  rw [diffHardyExtremal_def]
  exact mul_pos (Real.rpow_pos_of_pos hxpos _) (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt)

/-- For `0 < a`, the extremal function `diffHardyExtremal α a b` vanishes at the left endpoint `a`.
-/
theorem diffHardyExtremal_left {α a b : ℝ} (ha : 0 < a) :
    diffHardyExtremal α a b a = 0 := by
  simp [diffHardyExtremal_def, div_self ha.ne']

/-- For `0 < a < b`, the extremal function `diffHardyExtremal α a b` vanishes at the right
endpoint `b`. -/
theorem diffHardyExtremal_right {α a b : ℝ} (ha : 0 < a) (hab : a < b) :
    diffHardyExtremal α a b b = 0 := by
  have hlog : Real.log (b / a) ≠ 0 := (Real.log_pos ((one_lt_div ha).mpr hab)).ne'
  simp [diffHardyExtremal_def, mul_div_cancel_right₀ _ hlog]

/-- For `0 < a`, the extremal function `diffHardyExtremal α a b` is smooth (`ContDiffOn ℝ n`) on
`(0, ∞)` for every smoothness order `n`. -/
theorem contDiffOn_diffHardyExtremal {α a b : ℝ} (ha : 0 < a) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (diffHardyExtremal α a b) (Set.Ioi 0) := by
  have hpow : ContDiffOn ℝ n (fun x : ℝ ↦ x ^ ((1 - α) / 2)) (Set.Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun x hx ↦ ne_of_gt hx
  have hlog : ContDiffOn ℝ n (fun x : ℝ ↦ Real.log (x / a)) (Set.Ioi 0) :=
    (contDiffOn_id.div_const a).log fun x hx ↦ (div_pos hx ha).ne'
  have harg : ContDiffOn ℝ n (fun x : ℝ ↦ Real.pi * Real.log (x / a) / Real.log (b / a))
      (Set.Ioi 0) :=
    (contDiffOn_const.mul hlog).div_const _
  exact hpow.mul (Real.contDiff_sin.comp_contDiffOn harg)

/-! ### Sturm--Liouville ODE for the extremal function and Picone identity -/

private lemma continuousOn_rpow_Icc {a b : ℝ} (ha : 0 < a) (β : ℝ) :
    ContinuousOn (fun x : ℝ ↦ x ^ β) (Set.Icc a b) :=
  continuousOn_id.rpow_const fun x (hx : x ∈ Set.Icc a b) ↦ Or.inl (ha.trans_le hx.1).ne'

private lemma hasDerivAt_diffHardyPhase {a b x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.pi * Real.log (t / a) / Real.log (b / a))
      ((Real.pi / Real.log (b / a)) * x⁻¹) x := by
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t / a)) x⁻¹ x := by
    refine (((hasDerivAt_id x).div_const a).log (div_pos hx ha).ne').congr_deriv ?_
    simp only [id_eq]
    field_simp [ha.ne', hx.ne']
  refine ((hlog.const_mul Real.pi).div_const (Real.log (b / a))).congr_deriv ?_
  ring

private lemma hasDerivAt_diffHardyExtremal {α a b x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (diffHardyExtremal α a b)
      (x ^ ((1 - α) / 2 - 1) *
        ((1 - α) / 2 * Real.sin (Real.pi * Real.log (x / a) / Real.log (b / a)) +
          (Real.pi / Real.log (b / a)) *
            Real.cos (Real.pi * Real.log (x / a) / Real.log (b / a)))) x := by
  let γ : ℝ := (1 - α) / 2
  let freq : ℝ := Real.pi / Real.log (b / a)
  let θ : ℝ → ℝ := fun t ↦ Real.pi * Real.log (t / a) / Real.log (b / a)
  have hsin : HasDerivAt (fun t ↦ Real.sin (θ t)) (Real.cos (θ x) * (freq * x⁻¹)) x :=
    (hasDerivAt_diffHardyPhase ha hx).sin
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ γ) (γ * x ^ (γ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  refine (hpow.mul hsin).congr_deriv ?_
  have hrpow : x ^ γ * x⁻¹ = x ^ (γ - 1) := by
    rw [Real.rpow_sub_one hx.ne', div_eq_mul_inv]
  calc
    γ * x ^ (γ - 1) * Real.sin (θ x) + x ^ γ * (Real.cos (θ x) * (freq * x⁻¹))
        = γ * x ^ (γ - 1) * Real.sin (θ x) + (x ^ γ * x⁻¹) * (freq * Real.cos (θ x)) := by ring
    _ = γ * x ^ (γ - 1) * Real.sin (θ x) + x ^ (γ - 1) * (freq * Real.cos (θ x)) := by rw [hrpow]
    _ = x ^ (γ - 1) * (γ * Real.sin (θ x) + freq * Real.cos (θ x)) := by ring

private lemma rpow_mul_deriv_diffHardyExtremal {α a b x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    x ^ α * deriv (diffHardyExtremal α a b) x =
      x ^ (-(1 - α) / 2) *
        ((1 - α) / 2 * Real.sin (Real.pi * Real.log (x / a) / Real.log (b / a)) +
          (Real.pi / Real.log (b / a)) *
            Real.cos (Real.pi * Real.log (x / a) / Real.log (b / a))) := by
  rw [(hasDerivAt_diffHardyExtremal (α := α) (b := b) ha hx).deriv, ← mul_assoc,
    ← Real.rpow_add hx]
  congr 2
  ring

private lemma hasDerivAt_rpow_mul_deriv_diffHardyExtremal {α a b x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun t ↦ t ^ α * deriv (diffHardyExtremal α a b) t)
      (-diffHardyConst α a b * x ^ (α - 2) * diffHardyExtremal α a b x) x := by
  let γ : ℝ := (1 - α) / 2
  let freq : ℝ := Real.pi / Real.log (b / a)
  let θ : ℝ → ℝ := fun t ↦ Real.pi * Real.log (t / a) / Real.log (b / a)
  let g : ℝ → ℝ := fun t ↦ t ^ (-γ) * (γ * Real.sin (θ t) + freq * Real.cos (θ t))
  have heq : (fun t ↦ t ^ α * deriv (diffHardyExtremal α a b) t) =ᶠ[𝓝 x] g := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [rpow_mul_deriv_diffHardyExtremal ha ht]
    simp only [g, γ, freq, θ, neg_div]
  have hθ := hasDerivAt_diffHardyPhase (b := b) ha hx
  have htrig : HasDerivAt (fun t ↦ γ * Real.sin (θ t) + freq * Real.cos (θ t))
      (γ * (Real.cos (θ x) * (freq * x⁻¹)) + freq * (-(Real.sin (θ x)) * (freq * x⁻¹))) x :=
    (hθ.sin.const_mul γ).add (hθ.cos.const_mul freq)
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (-γ)) ((-γ) * x ^ (-γ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  refine ((hpow.mul htrig).congr_of_eventuallyEq heq).congr_deriv ?_
  have hr1 : x ^ (-γ) * x⁻¹ = x ^ (-γ - 1) := by
    rw [Real.rpow_sub_one hx.ne', div_eq_mul_inv]
  have hr2 : x ^ (α - 2) * x ^ γ = x ^ (-γ - 1) := by
    rw [← Real.rpow_add hx]
    congr 1
    simp only [γ]
    ring
  rw [diffHardyConst_def, diffHardyExtremal_def]
  have hγsq : (1 - α) ^ 2 / 4 = γ ^ 2 := by simp only [γ]; ring
  rw [hγsq]
  change (-γ) * x ^ (-γ - 1) * (γ * Real.sin (θ x) + freq * Real.cos (θ x)) +
      x ^ (-γ) * (γ * (Real.cos (θ x) * (freq * x⁻¹)) + freq * (-(Real.sin (θ x)) * (freq * x⁻¹))) =
    -(γ ^ 2 + freq ^ 2) * x ^ (α - 2) * (x ^ γ * Real.sin (θ x))
  calc
    (-γ) * x ^ (-γ - 1) * (γ * Real.sin (θ x) + freq * Real.cos (θ x)) +
        x ^ (-γ) * (γ * (Real.cos (θ x) * (freq * x⁻¹)) +
          freq * (-(Real.sin (θ x)) * (freq * x⁻¹)))
        = (-γ) * x ^ (-γ - 1) * (γ * Real.sin (θ x) + freq * Real.cos (θ x)) +
            (x ^ (-γ) * x⁻¹) * (γ * freq * Real.cos (θ x) - freq ^ 2 * Real.sin (θ x)) := by ring
    _ = (-γ) * x ^ (-γ - 1) * (γ * Real.sin (θ x) + freq * Real.cos (θ x)) +
            x ^ (-γ - 1) * (γ * freq * Real.cos (θ x) - freq ^ 2 * Real.sin (θ x)) := by rw [hr1]
    _ = -(γ ^ 2 + freq ^ 2) * x ^ (-γ - 1) * Real.sin (θ x) := by ring
    _ = -(γ ^ 2 + freq ^ 2) * (x ^ (α - 2) * x ^ γ) * Real.sin (θ x) := by rw [hr2]
    _ = -(γ ^ 2 + freq ^ 2) * x ^ (α - 2) * (x ^ γ * Real.sin (θ x)) := by ring

private lemma intervalIntegral_eq_of_tsupport_subset_Ioo {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hsupp : tsupport g ⊆ Set.Ioo c d) :
    ∫ x in a..b, g x = ∫ x in c..d, g x := by
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  have hsub_ac : Set.uIcc a c ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hac, Set.uIcc_of_le hab]
    exact fun x hx ↦ ⟨hx.1, hx.2.trans (hcd.trans hdb)⟩
  have hsub_cd : Set.uIcc c d ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hcd, Set.uIcc_of_le hab]
    exact fun x hx ↦ ⟨hac.trans hx.1, hx.2.trans hdb⟩
  have hsub_ad : Set.uIcc a d ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le (hac.trans hcd), Set.uIcc_of_le hab]
    exact fun x hx ↦ ⟨hx.1, hx.2.trans hdb⟩
  have hsub_db : Set.uIcc d b ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hdb, Set.uIcc_of_le hab]
    exact fun x hx ↦ ⟨(hac.trans hcd).trans hx.1, hx.2⟩
  have hzero_ac : ∫ x in a..c, g x = 0 := by
    refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hac] at hx
    exact image_eq_zero_of_notMem_tsupport fun h ↦ not_lt.mpr hx.2 (hsupp h).1
  have hzero_db : ∫ x in d..b, g x = 0 := by
    refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hdb] at hx
    exact image_eq_zero_of_notMem_tsupport fun h ↦ not_lt.mpr hx.1 (hsupp h).2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.mono_set hsub_ad)
    (hg.mono_set hsub_db), ← intervalIntegral.integral_add_adjacent_intervals (hg.mono_set hsub_ac)
    (hg.mono_set hsub_cd), hzero_ac, hzero_db, zero_add, add_zero]

private lemma diffHardy_ineq_smooth_real {α a b : ℝ} (ha : 0 < a) (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f)
    (hts : tsupport f ⊆ Set.Ioo a b) :
    diffHardyConst α a b * ∫ x in a..b, x ^ (α - 2) * (f x) ^ 2 ≤
      ∫ x in a..b, x ^ α * (deriv f x) ^ 2 := by
  let φ : ℝ → ℝ := diffHardyExtremal α a b
  let E₀ : ℝ := diffHardyConst α a b
  by_cases hne : (tsupport f).Nonempty
  · obtain ⟨m, hmK, hm_min⟩ := hsupp.exists_isMinOn hne continuousOn_id
    obtain ⟨M, hMK, hM_max⟩ := hsupp.exists_isMaxOn hne continuousOn_id
    have hm_Ioo : m ∈ Set.Ioo a b := hts hmK
    have hM_Ioo : M ∈ Set.Ioo a b := hts hMK
    have hmM : m ≤ M := hm_min hMK
    let c : ℝ := (a + m) / 2
    let d : ℝ := (M + b) / 2
    have hac : a < c := by dsimp only [c]; linarith [hm_Ioo.1]
    have hcm : c < m := by dsimp only [c]; linarith [hm_Ioo.1]
    have hMd : M < d := by dsimp only [d]; linarith [hM_Ioo.2]
    have hdb : d < b := by dsimp only [d]; linarith [hM_Ioo.2]
    have hcd : c ≤ d := by linarith
    have hIcc_sub : Set.Icc c d ⊆ Set.Ioo a b := fun x hx ↦
      ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩
    have hsupp_Ioo : tsupport f ⊆ Set.Ioo c d := fun x hx ↦
      ⟨hcm.trans_le (hm_min hx), (hM_max hx).trans_lt hMd⟩
    let q : ℝ → ℝ := fun x ↦ x ^ α * deriv φ x / φ x
    let H : ℝ → ℝ := fun x ↦ q x * (f x) ^ 2
    let H' : ℝ → ℝ := fun x ↦
      (-E₀ * x ^ (α - 2) - x ^ α * (deriv φ x / φ x) ^ 2) * (f x) ^ 2 +
        q x * (2 * f x * deriv f x)
    have hH_deriv : ∀ x ∈ Set.Icc c d, HasDerivAt H (H' x) x := by
      intro x hx
      have hxIoo : x ∈ Set.Ioo a b := hIcc_sub hx
      have hxpos : 0 < x := ha.trans hxIoo.1
      have hφpos : 0 < φ x := diffHardyExtremal_pos_on_Ioo ha hab hxIoo
      have hφ_deriv : HasDerivAt φ (deriv φ x) x :=
        (((contDiffOn_diffHardyExtremal (α := α) (b := b) ha (n := 1)).differentiableOn one_ne_zero
          x hxpos).differentiableAt (isOpen_Ioi.mem_nhds hxpos)).hasDerivAt
      have hnum_deriv : HasDerivAt (fun t ↦ t ^ α * deriv φ t)
          (-E₀ * x ^ (α - 2) * φ x) x :=
        hasDerivAt_rpow_mul_deriv_diffHardyExtremal ha hxpos
      have hq_deriv : HasDerivAt q (-E₀ * x ^ (α - 2) - x ^ α * (deriv φ x / φ x) ^ 2) x := by
        refine (hnum_deriv.div hφ_deriv hφpos.ne').congr_deriv ?_
        field_simp [hφpos.ne']
      have hf2_deriv : HasDerivAt (fun t ↦ (f t) ^ 2) (2 * f x * deriv f x) x := by
        convert (hf.differentiable one_ne_zero x).hasDerivAt.pow 2 using 1
        ring
      exact hq_deriv.mul hf2_deriv
    have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
      (contDiffOn_diffHardyExtremal (α := α) (b := b) ha (n := 1)).continuousOn.mono
        fun x hx ↦ ha.trans_le hx.1
    have hdφ_cont : ContinuousOn (deriv φ) (Set.Icc a b) :=
      ((contDiffOn_diffHardyExtremal (α := α) (b := b) ha (n := 1)).continuousOn_deriv_of_isOpen
        isOpen_Ioi le_rfl).mono fun x hx ↦ ha.trans_le hx.1
    have hsub_ab : Set.Icc c d ⊆ Set.Icc a b := hIcc_sub.trans Set.Ioo_subset_Icc_self
    have hratio : ContinuousOn (fun x ↦ deriv φ x / φ x) (Set.Icc c d) :=
      (hdφ_cont.mono hsub_ab).div (hφ_cont.mono hsub_ab)
        fun x hx ↦ (diffHardyExtremal_pos_on_Ioo ha hab (hIcc_sub hx)).ne'
    have hq_cont : ContinuousOn q (Set.Icc c d) :=
      (((continuousOn_rpow_Icc ha α).mono hsub_ab).mul (hdφ_cont.mono hsub_ab)).div
        (hφ_cont.mono hsub_ab) fun x hx ↦ (diffHardyExtremal_pos_on_Ioo ha hab (hIcc_sub hx)).ne'
    have hH'_cont : ContinuousOn H' (Set.Icc c d) :=
      (((continuousOn_const.mul ((continuousOn_rpow_Icc ha (α - 2)).mono hsub_ab)).sub
        (((continuousOn_rpow_Icc ha α).mono hsub_ab).mul (hratio.pow 2))).mul
          (hf.continuous.continuousOn.pow 2)).add
        (hq_cont.mul ((continuousOn_const.mul hf.continuous.continuousOn).mul
          (hf.continuous_deriv le_rfl).continuousOn))
    have hH_int : ∫ x in c..d, H' x = 0 := by
      have hc_not : c ∉ tsupport f := fun hc ↦ lt_irrefl c (hsupp_Ioo hc).1
      have hd_not : d ∉ tsupport f := fun hd ↦ lt_irrefl d (hsupp_Ioo hd).2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ hH_deriv x (by rwa [Set.uIcc_of_le hcd] at hx))
        (hH'_cont.intervalIntegrable_of_Icc hcd)]
      simp [H, image_eq_zero_of_notMem_tsupport hc_not, image_eq_zero_of_notMem_tsupport hd_not]
    have hint_lhs_ab : IntervalIntegrable (fun x ↦ x ^ (α - 2) * (f x) ^ 2) volume a b :=
      ((continuousOn_rpow_Icc ha (α - 2)).mul
        (hf.continuous.continuousOn.pow 2)).intervalIntegrable_of_Icc hab.le
    have hint_rhs_ab : IntervalIntegrable (fun x ↦ x ^ α * (deriv f x) ^ 2) volume a b :=
      ((continuousOn_rpow_Icc ha α).mul
        ((hf.continuous_deriv le_rfl).continuousOn.pow 2)).intervalIntegrable_of_Icc hab.le
    have hsub_uIcc : Set.uIcc c d ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hcd, Set.uIcc_of_le hab.le]
      exact hsub_ab
    have hpicone_cd : E₀ * ∫ x in c..d, x ^ (α - 2) * (f x) ^ 2 ≤
        ∫ x in c..d, x ^ α * (deriv f x) ^ 2 := by
      have hmono : ∫ x in c..d, (E₀ * (x ^ (α - 2) * (f x) ^ 2) + H' x) ≤
          ∫ x in c..d, x ^ α * (deriv f x) ^ 2 := by
        refine intervalIntegral.integral_mono_on hcd
          (((hint_lhs_ab.mono_set hsub_uIcc).const_mul E₀).add
            (hH'_cont.intervalIntegrable_of_Icc hcd))
          (hint_rhs_ab.mono_set hsub_uIcc) fun x hx ↦ ?_
        have hxα : 0 ≤ x ^ α := (Real.rpow_pos_of_pos (ha.trans (hIcc_sub hx).1) α).le
        have hsq : 0 ≤ x ^ α * (deriv f x - (deriv φ x / φ x) * f x) ^ 2 := by positivity
        have hid : x ^ α * (deriv f x) ^ 2 - (E₀ * (x ^ (α - 2) * (f x) ^ 2) + H' x) =
            x ^ α * (deriv f x - (deriv φ x / φ x) * f x) ^ 2 := by
          simp only [H', q]
          ring
        linarith
      rwa [intervalIntegral.integral_add ((hint_lhs_ab.mono_set hsub_uIcc).const_mul E₀)
        (hH'_cont.intervalIntegrable_of_Icc hcd), intervalIntegral.integral_const_mul,
        hH_int, add_zero] at hmono
    have hts_lhs : tsupport (fun x ↦ x ^ (α - 2) * (f x) ^ 2) ⊆ Set.Ioo c d :=
      ((tsupport_mul_subset_right (f := fun x ↦ x ^ (α - 2)) (g := fun x ↦ (f x) ^ 2)).trans
        (tsupport_comp_subset (g := fun y : ℝ ↦ y ^ 2) (by norm_num) f)).trans hsupp_Ioo
    have hts_rhs : tsupport (fun x ↦ x ^ α * (deriv f x) ^ 2) ⊆ Set.Ioo c d :=
      ((tsupport_mul_subset_right (f := fun x ↦ x ^ α) (g := fun x ↦ (deriv f x) ^ 2)).trans
        ((tsupport_comp_subset (g := fun y : ℝ ↦ y ^ 2) (by norm_num) (deriv f)).trans
          (tsupport_deriv_subset (𝕜 := ℝ)))).trans hsupp_Ioo
    rw [intervalIntegral_eq_of_tsupport_subset_Ioo hac.le hcd hdb.le hint_lhs_ab hts_lhs,
      intervalIntegral_eq_of_tsupport_subset_Ioo hac.le hcd hdb.le hint_rhs_ab hts_rhs]
    exact hpicone_cd
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hf0 : f = 0 := by
      ext x
      exact image_eq_zero_of_notMem_tsupport (by simp [hne])
    subst hf0
    simp

/-! ### First-order power-weighted differential Hardy inequality -/

/-- First-order power-weighted differential Hardy inequality for compactly supported `C¹`
functions on `(a, b)` with values in `𝕜` (`[RCLike 𝕜]`), written with interval integrals. -/
theorem diffHardy_ineq_smooth {𝕜 : Type*} [RCLike 𝕜] {α a b : ℝ} (ha : 0 < a) (hab : a < b)
    {f : ℝ → 𝕜} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f)
    (hts : tsupport f ⊆ Set.Ioo a b) :
    diffHardyConst α a b * ∫ x in a..b, x ^ (α - 2) * ‖f x‖ ^ 2 ≤
      ∫ x in a..b, x ^ α * ‖deriv f x‖ ^ 2 := by
  let fre : ℝ → ℝ := (RCLike.reCLM (K := 𝕜)) ∘ f
  let fim : ℝ → ℝ := (RCLike.imCLM (K := 𝕜)) ∘ f
  have hfre : ContDiff ℝ 1 fre := RCLike.reCLM.contDiff.comp hf
  have hfim : ContDiff ℝ 1 fim := RCLike.imCLM.contDiff.comp hf
  have hsupp_re : HasCompactSupport fre := hsupp.comp_left (map_zero RCLike.reCLM)
  have hsupp_im : HasCompactSupport fim := hsupp.comp_left (map_zero RCLike.imCLM)
  have hts_re : tsupport fre ⊆ Set.Ioo a b :=
    (tsupport_comp_subset (map_zero RCLike.reCLM) f).trans hts
  have hts_im : tsupport fim ⊆ Set.Ioo a b :=
    (tsupport_comp_subset (map_zero RCLike.imCLM) f).trans hts
  have hderiv_re : ∀ x, deriv fre x = RCLike.re (deriv f x) := fun x ↦
    ((RCLike.reCLM.hasFDerivAt.comp_hasDerivAt x
      (hf.differentiable one_ne_zero x).hasDerivAt).deriv).trans
      (congrFun RCLike.reCLM_apply (deriv f x))
  have hderiv_im : ∀ x, deriv fim x = RCLike.im (deriv f x) := fun x ↦
    ((RCLike.imCLM.hasFDerivAt.comp_hasDerivAt x
      (hf.differentiable one_ne_zero x).hasDerivAt).deriv).trans
      (congrFun RCLike.imCLM_apply (deriv f x))
  have hnorm_sq : ∀ z : 𝕜, ‖z‖ ^ 2 = (RCLike.re z) ^ 2 + (RCLike.im z) ^ 2 := fun z ↦ by
    rw [RCLike.norm_sq_eq_def, sq, sq]
  have hint_re_v : IntervalIntegrable (fun x ↦ x ^ (α - 2) * (fre x) ^ 2) volume a b :=
    ((continuousOn_rpow_Icc ha (α - 2)).mul
      (hfre.continuous.continuousOn.pow 2)).intervalIntegrable_of_Icc hab.le
  have hint_im_v : IntervalIntegrable (fun x ↦ x ^ (α - 2) * (fim x) ^ 2) volume a b :=
    ((continuousOn_rpow_Icc ha (α - 2)).mul
      (hfim.continuous.continuousOn.pow 2)).intervalIntegrable_of_Icc hab.le
  have hint_re_d : IntervalIntegrable (fun x ↦ x ^ α * (deriv fre x) ^ 2) volume a b :=
    ((continuousOn_rpow_Icc ha α).mul
      ((hfre.continuous_deriv le_rfl).continuousOn.pow 2)).intervalIntegrable_of_Icc hab.le
  have hint_im_d : IntervalIntegrable (fun x ↦ x ^ α * (deriv fim x) ^ 2) volume a b :=
    ((continuousOn_rpow_Icc ha α).mul
      ((hfim.continuous_deriv le_rfl).continuousOn.pow 2)).intervalIntegrable_of_Icc hab.le
  have hsplit_v : ∫ x in a..b, x ^ (α - 2) * ‖f x‖ ^ 2 =
      (∫ x in a..b, x ^ (α - 2) * (fre x) ^ 2) + ∫ x in a..b, x ^ (α - 2) * (fim x) ^ 2 := by
    rw [← intervalIntegral.integral_add hint_re_v hint_im_v]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [fre, fim, Function.comp_apply, RCLike.reCLM_apply, RCLike.imCLM_apply]
    rw [hnorm_sq (f x), mul_add]
  have hsplit_d : ∫ x in a..b, x ^ α * ‖deriv f x‖ ^ 2 =
      (∫ x in a..b, x ^ α * (deriv fre x) ^ 2) + ∫ x in a..b, x ^ α * (deriv fim x) ^ 2 := by
    rw [← intervalIntegral.integral_add hint_re_d hint_im_d]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [hnorm_sq (deriv f x), hderiv_re x, hderiv_im x, mul_add]
  rw [hsplit_v, hsplit_d, mul_add]
  exact add_le_add (diffHardy_ineq_smooth_real ha hab hfre hsupp_re hts_re)
    (diffHardy_ineq_smooth_real ha hab hfim hsupp_im hts_im)

/-- Set-integral form of `diffHardy_ineq_smooth` over `Set.Ioo a b`. -/
theorem diffHardy_ineq_smooth_setIntegral {𝕜 : Type*} [RCLike 𝕜] {α a b : ℝ} (ha : 0 < a)
    (hab : a < b) {f : ℝ → 𝕜} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f)
    (hts : tsupport f ⊆ Set.Ioo a b) :
    diffHardyConst α a b * ∫ x in Set.Ioo a b, x ^ (α - 2) * ‖f x‖ ^ 2 ≤
      ∫ x in Set.Ioo a b, x ^ α * ‖deriv f x‖ ^ 2 := by
  have h := diffHardy_ineq_smooth (α := α) ha hab hf hsupp hts
  rwa [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo] at h

/-! ### Continuity of weighted `L²` functionals and Sobolev extensions -/

private lemma memLp_top_rpow_mul_bilin {a b β : ℝ} (ha : 0 < a) :
    MemLp (fun x : ℝ ↦ (x ^ β) • ContinuousLinearMap.mul ℝ ℝ) ⊤
      (volume.restrict (Set.Ioo a b)) :=
  ((continuousOn_rpow_Icc (b := b) ha β).smul continuousOn_const).memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Set.Ioo_subset_Icc_self ⊤

private lemma integrable_weighted_sq {a b β : ℝ} (ha : 0 < a) {s : Set ℝ} (hs : s = Set.Ioo a b)
    (u : Lp ℝ 2 (volume.restrict s)) :
    IntegrableOn (fun x ↦ x ^ β * (u x) ^ 2) (Set.Ioo a b) volume := by
  subst hs
  have h := (memLp_top_rpow_mul_bilin (b := b) (β := β) ha).integrable_bilinear_apply
    (Lp.memLp u) (Lp.memLp u)
  exact h.congr (Filter.Eventually.of_forall fun x ↦ by simp [sq])

private lemma continuous_weighted_sq_integral {a b β : ℝ} (ha : 0 < a) {s : Set ℝ}
    (hs : s = Set.Ioo a b) :
    Continuous (fun u : Lp ℝ 2 (volume.restrict s) ↦
      ∫ x in Set.Ioo a b, x ^ β * (u x) ^ 2) := by
  subst hs
  let μ := volume.restrict (Set.Ioo a b)
  have hB := memLp_top_rpow_mul_bilin (a := a) (b := b) (β := β) ha
  let B := hB.toLp (fun x : ℝ ↦ (x ^ β) • ContinuousLinearMap.mul ℝ ℝ)
  have hcont : Continuous (fun u : Lp ℝ 2 μ ↦ TauCeti.lpBilinearMap μ B u u) :=
    (TauCeti.lpBilinearMap μ B).isBoundedBilinearMap.continuous.comp
      (continuous_id.prodMk continuous_id)
  refine hcont.congr fun u ↦ ?_
  rw [TauCeti.lpBilinearMap_apply]
  refine integral_congr_ae ?_
  filter_upwards [hB.coeFn_toLp] with x hx
  rw [hx]
  simp [sq]

/-- First-order power-weighted differential Hardy inequality on the real zero-boundary Sobolev
space `W_0^{1,2}((a, b))`. -/
theorem diffHardy_ineq_w1p0 {α a b : ℝ} (ha : 0 < a) (hab : a < b)
    (f : TauCeti.W1p0 volume (intervalOpen a b) 2) :
    diffHardyConst α a b *
        ∫ x in Set.Ioo a b, x ^ (α - 2) * (TauCeti.W1p.value f.1 x) ^ 2 ≤
      ∫ x in Set.Ioo a b, x ^ α * (TauCeti.W1p.gradient f.1 x) ^ 2 := by
  have hL : Continuous (fun u : TauCeti.W1p volume (intervalOpen a b) 2 ↦
      diffHardyConst α a b *
        ∫ x in Set.Ioo a b, x ^ (α - 2) * (TauCeti.W1p.value u x) ^ 2) := by
    have h := (continuous_weighted_sq_integral (b := b) (β := α - 2) ha
      (coe_intervalOpen a b)).comp TauCeti.W1p.valueL.continuous
    exact continuous_const.mul
      (by simpa only [Function.comp_def, TauCeti.W1p.valueL_apply] using h)
  have hR : Continuous (fun u : TauCeti.W1p volume (intervalOpen a b) 2 ↦
      ∫ x in Set.Ioo a b, x ^ α * (TauCeti.W1p.gradient u x) ^ 2) := by
    have h := (continuous_weighted_sq_integral (b := b) (β := α) ha
      (coe_intervalOpen a b)).comp TauCeti.W1p.gradientL.continuous
    simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply] using h
  have hsub := TauCeti.w1p0Submodule_subset_of_isClosed (mu := volume) (Omega := intervalOpen a b)
    (p := 2) (isClosed_le hL hR) fun φ ↦ ?_
  · exact hsub f.2
  · have hval : TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume (intervalOpen a b) 2 φ)
        =ᵐ[volume.restrict (Set.Ioo a b)] (φ : ℝ → ℝ) :=
      TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := intervalOpen a b) (p := 2) φ
    have hgrad : TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume (intervalOpen a b) 2 φ)
        =ᵐ[volume.restrict (Set.Ioo a b)] deriv (φ : ℝ → ℝ) := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
        (Omega := intervalOpen a b) 2 φ] with x hx
      rw [hx, gradient_eq_deriv']
    have hlhs : ∫ x in Set.Ioo a b,
        x ^ (α - 2) * (TauCeti.W1p.value
          (TauCeti.W1p.ofTestFunctionₗ volume (intervalOpen a b) 2 φ) x) ^ 2 =
        ∫ x in Set.Ioo a b, x ^ (α - 2) * ‖(φ : ℝ → ℝ) x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hval] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    have hrhs : ∫ x in Set.Ioo a b,
        x ^ α * (TauCeti.W1p.gradient
          (TauCeti.W1p.ofTestFunctionₗ volume (intervalOpen a b) 2 φ) x) ^ 2 =
        ∫ x in Set.Ioo a b, x ^ α * ‖deriv (φ : ℝ → ℝ) x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    change diffHardyConst α a b * _ ≤ _
    rw [hlhs, hrhs]
    exact diffHardy_ineq_smooth_setIntegral ha hab (φ.contDiff.of_le (by simp))
      φ.hasCompactSupport φ.tsupport_subset

/-- First-order power-weighted differential Hardy inequality on the complex zero-boundary Sobolev
space `W_0^{1,2}((a, b); ℂ)`. -/
theorem diffHardy_ineq_w12ZeroComplex {α a b : ℝ} (ha : 0 < a) (hab : a < b)
    (f : TauCeti.W12Complex volume (intervalOpen a b))
    (hf : f ∈ TauCeti.w12ZeroSubmodule volume (intervalOpen a b)) :
    diffHardyConst α a b *
        ∫ x in Set.Ioo a b, x ^ (α - 2) * ‖TauCeti.W12Complex.value f x‖ ^ 2 ≤
      ∫ x in Set.Ioo a b,
        x ^ α * ((TauCeti.W12Complex.gradRe f x) ^ 2 + (TauCeti.W12Complex.gradIm f x) ^ 2) := by
  obtain ⟨hre, him⟩ := (TauCeti.mem_w12ZeroSubmodule_iff f).mp hf
  have h1 := diffHardy_ineq_w1p0 (α := α) ha hab ⟨f.re, hre⟩
  have h2 := diffHardy_ineq_w1p0 (α := α) ha hab ⟨f.im, him⟩
  have hval : ∫ x in Set.Ioo a b, x ^ (α - 2) * ‖TauCeti.W12Complex.value f x‖ ^ 2 =
      (∫ x in Set.Ioo a b, x ^ (α - 2) * (TauCeti.W1p.value f.re x) ^ 2) +
        ∫ x in Set.Ioo a b, x ^ (α - 2) * (TauCeti.W1p.value f.im x) ^ 2 := by
    rw [← integral_add
        (integrable_weighted_sq (β := α - 2) ha (coe_intervalOpen a b) (TauCeti.W1p.value f.re))
        (integrable_weighted_sq (β := α - 2) ha (coe_intervalOpen a b) (TauCeti.W1p.value f.im))]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W12Complex.value_apply_ae f] with x hx
    rw [hx, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, zero_add]
    ring
  have hgrad : ∫ x in Set.Ioo a b,
      x ^ α * ((TauCeti.W12Complex.gradRe f x) ^ 2 + (TauCeti.W12Complex.gradIm f x) ^ 2) =
      (∫ x in Set.Ioo a b, x ^ α * (TauCeti.W1p.gradient f.re x) ^ 2) +
        ∫ x in Set.Ioo a b, x ^ α * (TauCeti.W1p.gradient f.im x) ^ 2 := by
    rw [← integral_add
        (integrable_weighted_sq (β := α) ha (coe_intervalOpen a b) (TauCeti.W1p.gradient f.re))
        (integrable_weighted_sq (β := α) ha (coe_intervalOpen a b) (TauCeti.W1p.gradient f.im))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.gradIm_def, mul_add]
  rw [hval, hgrad, mul_add]
  exact add_le_add h1 h2

/-! ### Extremal function in `W_0^{1,2}((a, b))`, equality, and optimality -/

/-- For `0 < a < b`, the extremal function `diffHardyExtremal α a b` belongs to `W_0^{1,2}((a, b))`
with weak derivative agreeing almost everywhere with `deriv (diffHardyExtremal α a b)`. -/
theorem exists_w1p0_diffHardyExtremal {α a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ u : TauCeti.W1p0 volume (intervalOpen a b) 2,
      TauCeti.W1p.value u.1 =ᵐ[volume.restrict (Set.Ioo a b)] diffHardyExtremal α a b ∧
        TauCeti.W1p.gradient u.1 =ᵐ[volume.restrict (Set.Ioo a b)]
          deriv (diffHardyExtremal α a b) := by
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx ↦ ha.trans_le hx.1
  have hφ1 : ContDiffOn ℝ 1 (diffHardyExtremal α a b) (Set.Ioi 0) :=
    contDiffOn_diffHardyExtremal ha
  obtain ⟨U, hval, hgrad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := intervalOpen a b) (p := 2) isOpen_Ioi hφ1 isCompact_Icc
    Set.Ioo_subset_Icc_self hIcc_sub
  have hU0 : U ∈ TauCeti.w1p0Submodule volume (intervalOpen a b) 2 := by
    refine TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top
      (by simpa only [coe_intervalOpen] using Metric.isBounded_Ioo a b)
      (g := diffHardyExtremal α a b)
      (by
        rw [coe_intervalOpen, closure_Ioo hab.ne]
        exact hφ1.continuousOn.mono hIcc_sub)
      (fun x hx ↦ ?_) hval
    rw [coe_intervalOpen, frontier_Ioo hab] at hx
    rcases hx with rfl | rfl
    · exact diffHardyExtremal_left ha
    · exact diffHardyExtremal_right ha hab
  refine ⟨⟨U, hU0⟩, hval, ?_⟩
  filter_upwards [hgrad] with x hx
  rw [hx, gradient_eq_deriv']

/-- Equality holds in the power-weighted differential Hardy inequality for the extremal function
`diffHardyExtremal α a b`. -/
theorem diffHardy_equality_extremal {α a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∫ x in Set.Ioo a b, x ^ α * (deriv (diffHardyExtremal α a b) x) ^ 2 =
      diffHardyConst α a b *
        ∫ x in Set.Ioo a b, x ^ (α - 2) * (diffHardyExtremal α a b x) ^ 2 := by
  let φ : ℝ → ℝ := diffHardyExtremal α a b
  let E₀ : ℝ := diffHardyConst α a b
  let F : ℝ → ℝ := fun x ↦ φ x * (x ^ α * deriv φ x)
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx ↦ ha.trans_le hx.1
  have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
    (contDiffOn_diffHardyExtremal (α := α) (b := b) ha (n := 1)).continuousOn.mono hIcc_sub
  have hdφ_cont : ContinuousOn (deriv φ) (Set.Icc a b) :=
    ((contDiffOn_diffHardyExtremal (α := α) (b := b) ha (n := 1)).continuousOn_deriv_of_isOpen
      isOpen_Ioi le_rfl).mono hIcc_sub
  have hint_lhs : IntervalIntegrable (fun x ↦ x ^ α * (deriv φ x) ^ 2) volume a b :=
    ((continuousOn_rpow_Icc ha α).mul (hdφ_cont.pow 2)).intervalIntegrable_of_Icc hab.le
  have hint_rhs : IntervalIntegrable (fun x ↦ x ^ (α - 2) * (φ x) ^ 2) volume a b :=
    ((continuousOn_rpow_Icc ha (α - 2)).mul (hφ_cont.pow 2)).intervalIntegrable_of_Icc hab.le
  have hF_deriv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt F (x ^ α * (deriv φ x) ^ 2 - E₀ * (x ^ (α - 2) * (φ x) ^ 2)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx
    have hxpos : 0 < x := ha.trans_le hx.1
    have hφ_d : HasDerivAt φ (deriv φ x) x :=
      (((contDiffOn_diffHardyExtremal (α := α) (b := b) ha (n := 1)).differentiableOn one_ne_zero
        x hxpos).differentiableAt (isOpen_Ioi.mem_nhds hxpos)).hasDerivAt
    have hq_d : HasDerivAt (fun t ↦ t ^ α * deriv φ t) (-E₀ * x ^ (α - 2) * φ x) x :=
      hasDerivAt_rpow_mul_deriv_diffHardyExtremal ha hxpos
    refine (hφ_d.mul hq_d).congr_deriv ?_
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hint_lhs.sub (hint_rhs.const_mul E₀))
  rw [intervalIntegral.integral_sub hint_lhs (hint_rhs.const_mul E₀),
    intervalIntegral.integral_const_mul] at hftc
  have hFa : F a = 0 := by simp [F, φ, diffHardyExtremal_left ha]
  have hFb : F b = 0 := by simp [F, φ, diffHardyExtremal_right ha hab]
  rw [hFa, hFb, sub_zero, sub_eq_zero] at hftc
  rwa [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc

/-- For `0 < a < b`, the weighted `L²` integral of the extremal function `diffHardyExtremal α a b`
is strictly positive. -/
theorem diffHardy_extremal_rhs_pos {α a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < ∫ x in Set.Ioo a b, x ^ (α - 2) * (diffHardyExtremal α a b x) ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ x ^ (α - 2) * (diffHardyExtremal α a b x) ^ 2
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx ↦ ha.trans_le hx.1
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (continuousOn_rpow_Icc ha (α - 2)).mul
      (((contDiffOn_diffHardyExtremal (α := α) (b := b) ha (n := 1)).continuousOn.mono hIcc_sub).pow
        2)
  have hg_int : IntegrableOn g (Set.Ioo a b) volume :=
    hg_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hg_pos : ∀ x ∈ Set.Ioo a b, 0 < g x := fun x hx ↦
    mul_pos (Real.rpow_pos_of_pos (ha.trans hx.1) _)
      (sq_pos_of_pos (diffHardyExtremal_pos_on_Ioo ha hab hx))
  have hg_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo a b)] g :=
    (ae_restrict_iff' measurableSet_Ioo).mpr <|
      Filter.Eventually.of_forall fun x hx ↦ (hg_pos x hx).le
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hg_nonneg hg_int]
  have hsupp : Set.Ioo a b ⊆ Function.support g := fun x hx ↦ (hg_pos x hx).ne'
  rw [Measure.restrict_apply' measurableSet_Ioo, Set.inter_eq_right.mpr hsupp, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

/-- The constant `diffHardyConst α a b` is optimal in the power-weighted differential Hardy
inequality on `W_0^{1,2}((a, b))`. -/
theorem diffHardyConst_optimal {α a b C : ℝ} (ha : 0 < a) (hab : a < b)
    (hC : ∀ f : TauCeti.W1p0 volume (intervalOpen a b) 2,
      C * ∫ x in Set.Ioo a b, x ^ (α - 2) * (TauCeti.W1p.value f.1 x) ^ 2 ≤
        ∫ x in Set.Ioo a b, x ^ α * (TauCeti.W1p.gradient f.1 x) ^ 2) :
    C ≤ diffHardyConst α a b := by
  obtain ⟨u, hv, hg⟩ := exists_w1p0_diffHardyExtremal (α := α) ha hab
  have hu := hC u
  have hlhs : ∫ x in Set.Ioo a b, x ^ (α - 2) * (TauCeti.W1p.value u.1 x) ^ 2 =
      ∫ x in Set.Ioo a b, x ^ (α - 2) * (diffHardyExtremal α a b x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hv] with x hx
    rw [hx]
  have hrhs : ∫ x in Set.Ioo a b, x ^ α * (TauCeti.W1p.gradient u.1 x) ^ 2 =
      ∫ x in Set.Ioo a b, x ^ α * (deriv (diffHardyExtremal α a b) x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx]
  rw [hlhs, hrhs, diffHardy_equality_extremal ha hab] at hu
  exact le_of_mul_le_mul_right hu (diffHardy_extremal_rhs_pos ha hab)


end Papers.arxiv_2408_01884
