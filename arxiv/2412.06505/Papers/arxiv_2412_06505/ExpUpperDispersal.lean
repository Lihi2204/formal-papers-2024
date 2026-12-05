module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emeric Bouin, Jérôme Coville, Xi Zhang,
"Acceleration or finite speed propagation in integro-differential equations with logarithmic Allee
effect", arXiv:2412.06505 (v1), https://arxiv.org/abs/2412.06505.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2412.06505/README.md.
-/

public import PaperLib.Analysis.PDE.NonlocalPropagation.Kernel
public import Papers.arxiv_2412_06505.Preliminaries
public import Papers.arxiv_2412_06505.ExpUpperODE
public import Papers.arxiv_2412_06505.ExpUpperEstimates

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential Acceleration Upper-Bound Dispersal Estimates (Zone 1 & Zone 2 Helpers)

Formalizes Section 4.1.2 setup, Zone-1 dispersal bound (Lemma `\ref{epubed}` Part I), and Zone-2
concavity and splitting helpers (`II₁` and `II₄`) from `main-arxiv.tex`
(`arXiv:2412.06505v1`, lines 1857–2050) under standard Lean axioms.

Lemma `\ref{epubed}` Part II, Proposition `\ref{epubpk}`, the viscosity supersolution bridge, and
the Zone-2 denominator counterexample live in `Papers.«arxiv-2412.06505».ExpUpperSupersol`.

## Main declarations

* `Papers.«arxiv-2412.06505».ExpUpper.isSymmetricLevyKernel_of_isDecayKernelHyp`: bridge from
  `IsDecayKernelHyp` to `IsSymmetricLevyKernel`.
* `Papers.«arxiv-2412.06505».ExpUpper.psiTrunc_pos`, `psiTrunc_le_one`, `antitone_psiTrunc_x`,
  `continuous_psiTrunc_x`, `continuousAt_xLevel_t`, `hasDerivAt_psiTrunc_t_of_gt`: regularity and
  basic bounds for the truncated super-solution `Ψ`.
* `Papers.«arxiv-2412.06505».ExpUpper.nonlocalInnerOp_psiTrunc_bound`: inner principal-value bound
  `I₁ = II₃` (`\eqref{esubl31}`).
* `Papers.«arxiv-2412.06505».ExpUpper.exists_nonlocalPVOp_psiTrunc_zone1`: Lemma `\ref{epubed}`
  Part I on Zone 1 `[x₁(t), x₁(t) + R(t))`.
* `Papers.«arxiv-2412.06505».ExpUpper.exists_v0Inv_psi_le_sub_xLevel`, `zone2_II1_le`,
  `zone2_II4_le`: concavity comparison `\eqref{esubx-xt}` and Zone-2 `II₁`, `II₄` estimates.

## Formalization Notes

* Concavity domain for `\eqref{esubx-xt}` (`lines 1945–1955`): `W_t(z)` is proved concave on the
  time-dependent interval `[R(t), ∞)` rather than a fixed `[L̃, ∞)`.
-/

public section

noncomputable section

open Filter MeasureTheory NonlocalPropagation Set
open scoped Topology

namespace Papers.arxiv_2412_06505.ExpUpper

/-! ### Section 1: Regularity and basic properties of `psiTrunc` and asymptotic helpers -/

private lemma one_mem_Ioc_two : (1 : ℝ) ∈ Ioc 0 2 := ⟨one_pos, one_le_two⟩
private lemma two_mem_Ioc_two : (2 : ℝ) ∈ Ioc 0 2 := ⟨two_pos, le_rfl⟩
private lemma one_sub_log_two_pos : 0 < 1 - Real.log 2 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (x := 1) one_ne_zero]
  linarith [(Real.log_lt_iff_lt_exp two_pos).mpr h2]

/-- Any kernel satisfying `IsDecayKernelHyp` is a symmetric nonnegative Lévy kernel. -/
theorem isSymmetricLevyKernel_of_isDecayKernelHyp {J Z : ℝ → ℝ} {J₀ J₁ R₀ : ℝ}
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀) : IsSymmetricLevyKernel J :=
  isSymmetricLevyKernel_iff.mpr
    ⟨hK.measurable_J, hK.nonneg_J, hK.symm_J, hK.integrableOn_sq_Icc, hK.integrableOn_outer⟩

/-- Elementary global bound `(ln x)^m / x^b ≤ (m / b)^m` for `m, b > 0` and `x ≥ 1`. -/
theorem rpow_log_div_rpow_le {m b x : ℝ} (hm : 0 < m) (hb : 0 < b) (hx : 1 ≤ x) :
    Real.log x ^ m / x ^ b ≤ (m / b) ^ m := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (b / m))
  rw [Real.log_rpow hx0] at h1
  have hlog : Real.log x ≤ (m / b) * x ^ (b / m) := by
    have h2 := mul_le_mul_of_nonneg_left (by linarith : b / m * Real.log x ≤ x ^ (b / m))
      (div_pos hm hb).le
    rwa [← mul_assoc, div_mul_div_cancel₀ hb.ne', div_self hm.ne', one_mul] at h2
  have hp := Real.rpow_le_rpow (Real.log_nonneg hx) hlog hm.le
  rw [Real.mul_rpow (div_pos hm hb).le (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le,
    div_mul_cancel₀ b hm.ne'] at hp
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hx0 b)).mpr hp

/-- Stretched exponential decay `t^a * exp (-c * t^b) → 0` as `t → ∞` for `b, c > 0`. -/
theorem tendsto_rpow_mul_exp_neg_zero {a b c : ℝ} (hc : 0 < c) (hb : 0 < b) :
    Tendsto (fun t : ℝ ↦ t ^ a * Real.exp (-c * t ^ b)) atTop (𝓝 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a / b) c hc).comp
    (tendsto_rpow_atTop hb)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Function.comp_apply, ← Real.rpow_mul ht.le, mul_div_cancel₀ a hb.ne', neg_mul]

/-- Stretched exponential growth `t^a * exp (c * t^b) → ∞` as `t → ∞` for `b, c > 0`. -/
theorem tendsto_rpow_mul_exp_atTop {a b c : ℝ} (hc : 0 < c) (hb : 0 < b) :
    Tendsto (fun t : ℝ ↦ t ^ a * Real.exp (c * t ^ b)) atTop atTop := by
  have hcomp : Tendsto (fun t : ℝ ↦ t ^ (-a) * Real.exp (-c * t ^ b)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_rpow_mul_exp_neg_zero hc hb,
      (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by change 0 < _; positivity⟩
  refine hcomp.inv_tendsto_nhdsGT_zero.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Pi.inv_apply, mul_inv, ← Real.rpow_neg ht.le, neg_neg, ← Real.exp_neg, neg_mul, neg_neg]

/-- Super-polynomial divergence `c * t^a * x_Λ(t) → ∞` as `t → ∞` for any `a : ℝ`, `c > 0`. -/
theorem tendsto_xLevel_mul_rpow_atTop {α r s p q κ L Λ c a : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2) (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ c * t ^ a * xLevel α r s p q κ L Λ t) atTop atTop := by
  have hα := h.alpha_pos; have hr := h.r_pos; have hs := h.s_pos
  obtain ⟨Cx, hCx, hX⟩ := xLevel_asymp h hΛ
  have hlim : Tendsto (fun t : ℝ ↦ (c * Cx) * (t ^ (a + (1 / (2 * s)) * (p + q / (α + 1))) *
      Real.exp ((1 / (2 * s)) * (r * (α + 1)) ^ (1 / (α + 1)) * t ^ (1 / (α + 1)))))
      atTop atTop :=
    (tendsto_rpow_mul_exp_atTop (by positivity) (by positivity)).const_mul_atTop (mul_pos hc hCx)
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [eventually_ge_atTop (max (tStar α r) 1)] with t ht
  have ht0 : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans ht)
  have hexp : 1 / (2 * s) * (r * (α + 1)) ^ (1 / (α + 1)) * t ^ (1 / (α + 1)) =
      1 / (2 * s) * (r * (α + 1) * t) ^ (1 / (α + 1)) := by
    rw [Real.mul_rpow (by positivity) ht0.le, mul_assoc]
  calc _ = c * t ^ a * (Cx * (t ^ ((1 / (2 * s)) * (p + q / (α + 1))) *
        Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))))) := by
        rw [hexp, Real.rpow_add ht0]; ring
    _ ≤ c * t ^ a * xLevel α r s p q κ L Λ t :=
        mul_le_mul_of_nonneg_left (hX t ((le_max_left _ _).trans ht)).1 (by positivity)

/-- Strict positivity `0 < psiTrunc α r s p q κ L t x` for all parameters. -/
theorem psiTrunc_pos (α r s p q κ L t x : ℝ) : 0 < psiTrunc α r s p q κ L t x := by
  rw [psiTrunc_def]; split_ifs
  · exact one_pos
  · exact psi_pos_of_xLevel_le

/-- Global upper bound `psiTrunc α r s p q κ L t x ≤ 1` for `t ≥ t⋆`. -/
theorem psiTrunc_le_one {α r s p q κ L t : ℝ} (h : IsExpUpperAdmissible α r s p q κ L)
    (ht : tStar α r ≤ t) (x : ℝ) : psiTrunc α r s p q κ L t x ≤ 1 := by
  rw [psiTrunc_def]; split_ifs with hlt
  · exact le_rfl
  · exact psi_le_of_xLevel_le h one_mem_Ioc_two ht (not_lt.mp hlt)

/-- Uniform bound `|psiTrunc ... t y| ≤ 1` for `t ≥ t⋆`. -/
theorem psiTrunc_bdd {α r s p q κ L t : ℝ} (h : IsExpUpperAdmissible α r s p q κ L)
    (ht : tStar α r ≤ t) : ∃ M, ∀ y, |psiTrunc α r s p q κ L t y| ≤ M :=
  ⟨1, fun y ↦ by rw [abs_of_pos (psiTrunc_pos _ _ _ _ _ _ _ _ _)]; exact psiTrunc_le_one h ht y⟩

/-- Global spatial antitonicity of `psiTrunc ... t` on `ℝ` for `t ≥ t⋆`. -/
theorem antitone_psiTrunc_x {α r s p q κ L t : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (ht : tStar α r ≤ t) :
    Antitone (psiTrunc α r s p q κ L t) := fun x y hxy ↦ by
  by_cases hx : x < xLevel α r s p q κ L 1 t
  · rw [psiTrunc_of_lt hx]; exact psiTrunc_le_one h ht y
  · rw [psiTrunc_of_ge (not_lt.mp hx), psiTrunc_of_ge ((not_lt.mp hx).trans hxy)]
    exact antitoneOn_psi_x h one_mem_Ioc_two ht (not_lt.mp hx) ((not_lt.mp hx).trans hxy) hxy

/-- Spatial continuity of `x ↦ psiTrunc α r s p q κ L t x` on `ℝ` for `t ≥ t⋆`. -/
theorem continuous_psiTrunc_x {α r s p q κ L t : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (ht : tStar α r ≤ t) :
    Continuous (psiTrunc α r s p q κ L t) := by
  have hcont : ContinuousOn (fun x ↦ psi α r s p q κ L t x) (Ici (xLevel α r s p q κ L 1 t)) :=
    fun x hx ↦ (hasDerivAt_psi_x h one_mem_Ioc_two ht hx).continuousAt.continuousWithinAt
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x (xLevel α r s p q κ L 1 t) with hx | heq | hx
  · exact (continuousAt_const (y := (1 : ℝ))).congr <| by
      filter_upwards [Iio_mem_nhds hx] with z hz using (psiTrunc_of_lt hz).symm
  · subst x; rw [continuousAt_iff_continuous_left_right]
    have hval : psiTrunc α r s p q κ L t (xLevel α r s p q κ L 1 t) = 1 := by
      rw [psiTrunc_of_ge le_rfl, psi_xLevel_eq h one_mem_Ioc_two ht]
    refine ⟨(continuousWithinAt_const (b := (1 : ℝ))).congr (fun z hz ↦ ?_) hval,
      (hcont _ le_rfl).congr (fun z hz ↦ psiTrunc_of_ge hz) (psiTrunc_of_ge le_rfl)⟩
    rcases lt_or_eq_of_le hz with hlt | rfl
    · exact psiTrunc_of_lt hlt
    · exact hval
  · exact ((hcont x hx.le).continuousAt (Ici_mem_nhds hx)).congr <| by
      filter_upwards [Ioi_mem_nhds hx] with z hz using (psiTrunc_of_ge hz.le).symm

/-- Temporal continuity of the moving level curve `t ↦ x_Λ(t)` at any `t ≥ t⋆`. -/
theorem continuousAt_xLevel_t {α r s p q κ L Λ t : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2) (ht : tStar α r ≤ t) :
    ContinuousAt (xLevel α r s p q κ L Λ) t := by
  have hα := h.alpha_pos; have hr := h.r_pos; have hκ := h.kappa_pos
  have ht0 : 0 < t := (tStar_pos hα hr).trans_le ht
  have hΛe : 0 < 1 - Real.log Λ :=
    one_sub_log_two_pos.trans_le (by linarith [Real.log_le_log hΛ.1 hΛ.2])
  have h1kt : 1 < 1 + κ * t ^ p := by linarith [mul_pos hκ (Real.rpow_pos_of_pos ht0 p)]
  have hbase : 1 < r * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1) := by
    linarith [one_le_r_mul_t hα hr ht, Real.rpow_pos_of_pos hΛe (α + 1)]
  let arg : ℝ → ℝ := fun τ ↦ (1 + κ * τ ^ p)⁻¹ *
    Real.exp (1 - (r * (α + 1) * τ + (1 - Real.log Λ) ^ (α + 1)) ^ (1 / (α + 1)))
  have h1 : ContinuousAt (fun τ : ℝ ↦ 1 + κ * τ ^ p) t :=
    continuousAt_const.add (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl ht0.ne')))
  have h2 : ContinuousAt (fun τ : ℝ ↦
      1 - (r * (α + 1) * τ + (1 - Real.log Λ) ^ (α + 1)) ^ (1 / (α + 1))) t :=
    continuousAt_const.sub (((continuousAt_const.mul continuousAt_id).add
      continuousAt_const).rpow_const (Or.inl (show r * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1) ≠ 0
        by linarith)))
  have harg_mem : arg t ∈ Ioo 0 1 := by
    have hexp_lt : Real.exp (1 - (r * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1)) ^
        (1 / (α + 1))) < 1 :=
      Real.exp_lt_one_iff.mpr (sub_neg.mpr (Real.one_lt_rpow hbase (by positivity)))
    exact ⟨by dsimp [arg]; positivity, (mul_lt_mul'' (inv_lt_one_of_one_lt₀ h1kt) hexp_lt
      (by positivity) (Real.exp_pos _).le).trans_eq (one_mul 1)⟩
  rw [show xLevel α r s p q κ L Λ = v0Inv s q L ∘ arg from funext (xLevel_def _ _ _ _ _ _ _ _)]
  exact (continuousAt_v0Inv h.s_pos h.q_pos h.exp_two_le_L h.two_mul_q_le harg_mem).comp
    ((h1.inv₀ (show 1 + κ * t ^ p ≠ 0 by linarith)).mul (Real.continuous_exp.continuousAt.comp h2))

/-- Exact temporal derivative of `Ψ` on `x > x₁(t)` for `t ≥ t⋆`. -/
theorem hasDerivAt_psiTrunc_t_of_gt {α r s p q κ L t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (ht : tStar α r ≤ t)
    (hx : xLevel α r s p q κ L 1 t < x) :
    HasDerivAt (fun τ ↦ psiTrunc α r s p q κ L τ x)
      (deriv (fun τ ↦ psi α r s p q κ L τ x) t) t := by
  have hd_psi := hasDerivAt_psi_t h one_mem_Ioc_two ht hx.le
  rw [hd_psi.deriv]
  exact hd_psi.congr_of_eventuallyEq <|
    ((continuousAt_xLevel_t h one_mem_Ioc_two ht).eventually (Iio_mem_nhds hx)).mono
      fun _ hτ ↦ psiTrunc_of_ge hτ.le

/-! ### Section 2: Inner `I₁ = II₃` estimate and Lemma `\ref{epubed}` Part I -/

private lemma psiTrunc_le_psi_of_xLevel_two_le {α r s p q κ L t y : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (ht : tStar α r ≤ t)
    (hy : xLevel α r s p q κ L 2 t ≤ y) :
    psiTrunc α r s p q κ L t y ≤ psi α r s p q κ L t y := by
  by_cases hlt : y < xLevel α r s p q κ L 1 t
  · rw [psiTrunc_of_lt hlt, ← psi_xLevel_eq h one_mem_Ioc_two ht]
    exact antitoneOn_psi_x h two_mem_Ioc_two ht hy (hy.trans hlt.le) hlt.le
  · rw [psiTrunc_of_ge (not_lt.mp hlt)]

private lemma div_one_sub_log_rpow_le_Ioc_two {α y₁ y₂ : ℝ} (hα : 0 < α)
    (hy₁ : 0 < y₁) (hy₂ : y₂ ≤ 2) (h12 : y₁ ≤ y₂) :
    y₁ / (1 - Real.log y₁) ^ α ≤ y₂ / (1 - Real.log y₂) ^ α := by
  have hS₂ : 0 < 1 - Real.log y₂ :=
    one_sub_log_two_pos.trans_le (by linarith [Real.log_le_log (hy₁.trans_le h12) hy₂])
  exact div_le_div₀ (hy₁.trans_le h12).le h12 (Real.rpow_pos_of_pos hS₂ α)
    (Real.rpow_le_rpow hS₂.le (by linarith [Real.log_le_log hy₁ h12]) hα.le)

private lemma psi_shift_one_sub_le {α r s p q κ L t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (ht : tStar α r ≤ t)
    (hx₁ : xLevel α r s p q κ L 1 t ≤ x) (hx : xLevel α r s p q κ L 2 t ≤ x - 1)
    (hstep : (2 * s * ((1 + |Real.log (cL s q L)|) / 2 + 2 * s) ^ α /
      (1 - Real.log 2) ^ α) * (Real.log (x - 1) ^ α / (x - 1)) ≤ 1 / 2) :
    psi α r s p q κ L t (x - 1) / (1 - Real.log (psi α r s p q κ L t (x - 1))) ^ α ≤
      Real.exp (1 / 2) * (2 : ℝ) ^ α *
        (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α) := by
  have hα := h.alpha_pos; have hs := h.s_pos
  have hdx := hasDerivAt_psi_x h two_mem_Ioc_two ht hx
  have hinc := convexOn_sub_shift_le_neg_mul_deriv (logConvexOn_psi_x h two_mem_Ioc_two ht)
    (by linarith : xLevel α r s p q κ L 2 t ≤ x) hx
    (hdx.log psi_pos_of_xLevel_le.ne').differentiableAt
  rw [(hdx.log psi_pos_of_xLevel_le.ne').deriv, ← hdx.deriv, neg_one_mul, ← neg_div] at hinc
  have hxm1_gt1 : 1 < x - 1 :=
    h.one_lt_L.trans (lt_of_lt_of_le (xLevel_gt_L h two_mem_Ioc_two ht) hx)
  have h_diff_le : Real.log (psi α r s p q κ L t (x - 1)) - Real.log (psi α r s p q κ L t x) ≤
      1 / 2 := by
    have h2 : -deriv (fun z ↦ psi α r s p q κ L t z) (x - 1) / psi α r s p q κ L t (x - 1) ≤
        (2 * s * ((1 + |Real.log (cL s q L)|) / 2 + 2 * s) ^ α) *
          (Real.log (x - 1) ^ α / (x - 1)) /
            (1 - Real.log (psi α r s p q κ L t (x - 1))) ^ α := by
      refine (div_le_div_of_nonneg_right (neg_le_neg (deriv_psi_x_bounds h two_mem_Ioc_two ht hx).1)
        psi_pos_of_xLevel_le.le).trans_eq ?_
      have : psi α r s p q κ L t (x - 1) ≠ 0 := psi_pos_of_xLevel_le.ne'; field_simp
    have hlg := Real.log_pos hxm1_gt1; have hxm : 0 < x - 1 := by linarith
    have h4 : (2 * s * ((1 + |Real.log (cL s q L)|) / 2 + 2 * s) ^ α) *
        (Real.log (x - 1) ^ α / (x - 1)) /
          (1 - Real.log (psi α r s p q κ L t (x - 1))) ^ α ≤
        (2 * s * ((1 + |Real.log (cL s q L)|) / 2 + 2 * s) ^ α /
          (1 - Real.log 2) ^ α) * (Real.log (x - 1) ^ α / (x - 1)) :=
      (div_le_div_of_nonneg_left (by positivity :
        0 ≤ (2 * s * ((1 + |Real.log (cL s q L)|) / 2 + 2 * s) ^ α) *
          (Real.log (x - 1) ^ α / (x - 1))) (Real.rpow_pos_of_pos one_sub_log_two_pos α)
        (Real.rpow_le_rpow one_sub_log_two_pos.le
          (one_sub_log_psi_ge_of_xLevel_le h two_mem_Ioc_two ht hx) hα.le)).trans_eq (by ring)
    exact hinc.trans (h2.trans (h4.trans hstep))
  have hpsi_ratio : psi α r s p q κ L t (x - 1) ≤ Real.exp (1 / 2) * psi α r s p q κ L t x := by
    have hexp := Real.exp_le_exp.mpr h_diff_le
    rw [Real.exp_sub, Real.exp_log psi_pos_of_xLevel_le, Real.exp_log psi_pos_of_xLevel_le] at hexp
    exact (div_le_iff₀ psi_pos_of_xLevel_le).mp hexp
  have hS_x_ge1 : 1 ≤ 1 - Real.log (psi α r s p q κ L t x) := by
    simpa [Real.log_one] using one_sub_log_psi_ge_of_xLevel_le h one_mem_Ioc_two ht hx₁
  have hS_x0 : 0 < 1 - Real.log (psi α r s p q κ L t x) := zero_lt_one.trans_le hS_x_ge1
  have hS_pow : (1 - Real.log (psi α r s p q κ L t x)) ^ α / (2 : ℝ) ^ α ≤
      (1 - Real.log (psi α r s p q κ L t (x - 1))) ^ α := by
    rw [show (1 - Real.log (psi α r s p q κ L t x)) ^ α / (2 : ℝ) ^ α =
        ((1 / 2) * (1 - Real.log (psi α r s p q κ L t x))) ^ α by
      rw [Real.mul_rpow (by norm_num) hS_x0.le, one_div, Real.inv_rpow zero_le_two, inv_mul_eq_div]]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hα.le
  refine (div_le_div₀ (mul_nonneg (Real.exp_nonneg _) psi_pos_of_xLevel_le.le) hpsi_ratio
    (div_pos (Real.rpow_pos_of_pos hS_x0 α) (Real.rpow_pos_of_pos zero_lt_two α))
    hS_pow).trans_eq ?_
  have h1 := (Real.rpow_pos_of_pos hS_x0 α).ne'; have h2 := (Real.rpow_pos_of_pos zero_lt_two α).ne'
  field_simp

/-- Inner principal-value dispersal bound `I₁ = II₃` (`\eqref{esubl31}`) on `[x₁(t), ∞)`. -/
theorem nonlocalInnerOp_psiTrunc_bound {α r s p q κ L : ℝ} {J Z : ℝ → ℝ}
    {J₀ J₁ R₀ : ℝ} (h : IsExpUpperAdmissible α r s p q κ L)
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀) :
    ∃ t_in ≥ tStar α r, ∃ C₁ > 0, ∀ t ≥ t_in, ∀ x ≥ xLevel α r s p q κ L 1 t,
      nonlocalInnerOp J 1 (psiTrunc α r s p q κ L t) x ≤
        C₁ * Real.exp (-(1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) *
          (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α) := by
  have hJ := isSymmetricLevyKernel_of_isDecayKernelHyp hK
  have hα := h.alpha_pos; have hr := h.r_pos; have hs := h.s_pos
  have hq := h.q_pos; have hp := h.p_pos; have hlog2 := one_sub_log_two_pos
  let M := (1 + |Real.log (cL s q L)|) / 2 + 2 * s
  let M_d2 := 4 * s ^ 2 * M ^ (2 * α) * (2 * α) ^ (2 * α) *
      ((1 + α) * (1 - Real.log 2) ^ (-(α + 1))) + 2 * s * M ^ α * α ^ α
  have hM_d2_pos : 0 < M_d2 := by dsimp [M_d2, M]; positivity
  obtain ⟨Cx2, hCx2, hX2⟩ := xLevel_asymp h two_mem_Ioc_two
  obtain ⟨C_sub, hC_sub, hSub⟩ := xLevel_sub_xLevel_asymp h zero_lt_one one_lt_two le_rfl
  let C₁ := (J₁ * M_d2 * Real.exp (1 / 2) * (2 : ℝ) ^ α) / Cx2
  have hC₁ : 0 < C₁ := by have := hK.J₁_pos; dsimp [C₁]; positivity
  have hc_rate : 0 < (1 / (2 * s)) * (r * (α + 1)) ^ (1 / (α + 1)) := by positivity
  have ht_gap_ev : ∀ᶠ t : ℝ in atTop,
      2 ≤ xLevel α r s p q κ L 1 t - xLevel α r s p q κ L 2 t := by
    have hlim : Tendsto (fun t : ℝ ↦ C_sub * (t ^ (-α / (α + 1) + (1 / (2 * s)) *
        (q / (α + 1) + p)) * Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)))))
        atTop atTop := by
      refine ((tendsto_rpow_mul_exp_atTop hc_rate (by positivity : 0 < 1 / (α + 1))
        (a := -α / (α + 1) + (1 / (2 * s)) * (q / (α + 1) + p))).const_mul_atTop hC_sub).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Real.mul_rpow (by positivity) ht.le, mul_assoc]
    exact (tendsto_atTop_mono' atTop
      ((eventually_ge_atTop (tStar α r)).mono fun t ht ↦ (hSub t ht).1) hlim).eventually
      (eventually_ge_atTop 2)
  let Kstep := 2 * s * M ^ α / (1 - Real.log 2) ^ α
  obtain ⟨Rstep, hRstep⟩ := eventually_atTop.mp
    (((by simpa [mul_zero] using (tendsto_log_rpow_div_rpow_atTop α zero_lt_one).const_mul Kstep) :
      Tendsto (fun z : ℝ ↦ Kstep * (Real.log z ^ α / z)) atTop (𝓝 0)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hx₂_ev : ∀ᶠ t : ℝ in atTop, Rstep ≤ xLevel α r s p q κ L 2 t :=
    ((tendsto_xLevel_mul_rpow_atTop h two_mem_Ioc_two one_pos (a := 0)).congr fun t ↦ by
      simp [Real.rpow_zero]).eventually (eventually_ge_atTop Rstep)
  obtain ⟨t_ev, ht_ev⟩ := eventually_atTop.mp
    ((ht_gap_ev.and hx₂_ev).and (eventually_ge_atTop (max (tStar α r) 1)))
  refine ⟨max t_ev (tStar α r), le_max_right _ _, C₁, hC₁, fun t ht x hx ↦ ?_⟩
  obtain ⟨⟨hgap, hx₂_step⟩, ht_ge⟩ := ht_ev t ((le_max_left _ _).trans ht)
  have htStar : tStar α r ≤ t := (le_max_left _ _).trans ht_ge
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht_ge
  set x₁ := xLevel α r s p q κ L 1 t; set x₂ := xLevel α r s p q κ L 2 t
  have hx₂_pos : 0 < x₂ := h.L_pos.trans (xLevel_gt_L h two_mem_Ioc_two htStar)
  have hx1_gt_x2 : x₂ < x - 1 := by linarith
  have hS_x1_pos : 0 < 1 - Real.log (psi α r s p q κ L t (x - 1)) :=
    hlog2.trans_le (one_sub_log_psi_ge_of_xLevel_le h two_mem_Ioc_two htStar hx1_gt_x2.le)
  have hS_x_pos : 0 < 1 - Real.log (psi α r s p q κ L t x) :=
    zero_lt_one.trans_le (by simpa [Real.log_one] using
      one_sub_log_psi_ge_of_xLevel_le h one_mem_Ioc_two htStar hx)
  by_cases hint : IntegrableOn
      (fun y ↦ (psiTrunc α r s p q κ L t (x + y) + psiTrunc α r s p q κ L t (x - y) -
        2 * psiTrunc α r s p q κ L t x) * J y) (Ioo (-1) 1) volume
  · set Md := (M_d2 / x₂) * (psi α r s p q κ L t (x - 1) /
      (1 - Real.log (psi α r s p q κ L t (x - 1))) ^ α)
    have hMd_nn : 0 ≤ Md := mul_nonneg (div_nonneg hM_d2_pos.le hx₂_pos.le)
      (div_nonneg psi_pos_of_xLevel_le.le (Real.rpow_nonneg hS_x1_pos.le α))
    have hdiff : ∀ y ∈ Ioo (-1 : ℝ) 1,
        psiTrunc α r s p q κ L t (x + y) + psiTrunc α r s p q κ L t (x - y) -
          2 * psiTrunc α r s p q κ L t x ≤ Md * y ^ 2 := fun y hy ↦ by
      have habs : |y| < 1 := abs_lt.mpr hy
      have hsub_y : Icc (x - |y|) (x + |y|) ⊆ Ioi x₂ := fun z hz ↦ by
        change x₂ < z; linarith [hz.1, hx1_gt_x2, habs]
      have hpsi_sd : psi α r s p q κ L t (x + y) + psi α r s p q κ L t (x - y) -
          2 * psi α r s p q κ L t x ≤ Md * y ^ 2 :=
        secondDiff_le_of_deriv_deriv_le
          (fun z hz ↦ (hasDerivAt_psi_x h two_mem_Ioc_two htStar
            (hsub_y hz).le).continuousAt.continuousWithinAt)
          (fun z hz ↦ (hasDerivAt_psi_x h two_mem_Ioc_two htStar
            (hsub_y (Ioo_subset_Icc_self hz)).le).differentiableAt)
          (fun z hz ↦ (hasDerivAt_psi_xx h two_mem_Ioc_two htStar
            (hsub_y (Ioo_subset_Icc_self hz)).le).differentiableAt) fun z hz ↦ by
          have hz_gt : x₂ < z := hsub_y (Ioo_subset_Icc_self hz)
          have hS_z : 0 < 1 - Real.log (psi α r s p q κ L t z) :=
            hlog2.trans_le (one_sub_log_psi_ge_of_xLevel_le h two_mem_Ioc_two htStar hz_gt.le)
          exact (deriv2_psi_x_bounds h two_mem_Ioc_two htStar hz_gt.le).2.trans <|
            mul_le_mul (div_le_div_of_nonneg_left hM_d2_pos.le hx₂_pos hz_gt.le)
              (div_one_sub_log_rpow_le_Ioc_two hα psi_pos_of_xLevel_le
                (psi_le_of_xLevel_le h two_mem_Ioc_two htStar hx1_gt_x2.le)
                (antitoneOn_psi_x h two_mem_Ioc_two htStar hx1_gt_x2.le hz_gt.le
                  (by linarith [hz.1, habs])))
              (div_nonneg psi_pos_of_xLevel_le.le (Real.rpow_nonneg hS_z.le α))
              (div_nonneg hM_d2_pos.le hx₂_pos.le)
      have h1 := psiTrunc_le_psi_of_xLevel_two_le (y := x + y) h htStar
        (by dsimp [x₂] at hx1_gt_x2; linarith [hy.1, hx1_gt_x2])
      have h2 := psiTrunc_le_psi_of_xLevel_two_le (y := x - y) h htStar
        (by dsimp [x₂] at hx1_gt_x2; linarith [hy.2, hx1_gt_x2])
      rw [psiTrunc_of_ge hx]; linarith
    have hinner := nonlocalInnerOp_le_of_secondDiff_le hJ one_pos hint hdiff
    rw [← MeasureTheory.integral_Icc_eq_integral_Ioo] at hinner
    have hshift := psi_shift_one_sub_le h htStar hx hx1_gt_x2.le
      (by simpa [Kstep, M] using (hRstep (x - 1) (hx₂_step.trans hx1_gt_x2.le)).le)
    have hx₂_lo : Cx2 * Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) ≤ x₂ := by
      have hpow : (1 : ℝ) ≤ t ^ ((1 / (2 * s)) * (p + q / (α + 1))) :=
        Real.one_le_rpow ht1 (by positivity)
      exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le hpow)
        hCx2.le).trans (hX2 t htStar).1
    have hx₂_inv : x₂⁻¹ ≤
        Cx2⁻¹ * Real.exp (-(1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) :=
      (inv_anti₀ (mul_pos hCx2 (Real.exp_pos _)) hx₂_lo).trans_eq <| by
        rw [mul_inv, ← Real.exp_neg, neg_mul_eq_neg_mul]
    have hsq_le : Md / 2 * ∫ y in Icc (-1 : ℝ) 1, y ^ 2 * J y ≤ Md * J₁ := by
      linarith [mul_le_mul_of_nonneg_left hK.integral_sq_Icc_le (div_nonneg hMd_nn zero_le_two)]
    refine hinner.trans (hsq_le.trans ?_)
    calc Md * J₁ = J₁ * M_d2 * x₂⁻¹ * (psi α r s p q κ L t (x - 1) /
          (1 - Real.log (psi α r s p q κ L t (x - 1))) ^ α) := by dsimp [Md]; ring
      _ ≤ J₁ * M_d2 * (Cx2⁻¹ * Real.exp (-(1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)))) *
            (Real.exp (1 / 2) * (2 : ℝ) ^ α *
              (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hx₂_inv (mul_nonneg hK.J₁_pos.le hM_d2_pos.le))
            hshift (div_nonneg psi_pos_of_xLevel_le.le (Real.rpow_nonneg hS_x1_pos.le α))
            (by have := hK.J₁_pos; positivity)
      _ = C₁ * Real.exp (-(1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) *
            (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α) := by
          dsimp [C₁]; ring
  · rw [nonlocalInnerOp_def, MeasureTheory.integral_undef hint, mul_zero]
    exact mul_nonneg (mul_nonneg hC₁.le (Real.exp_pos _).le)
      (div_nonneg psi_pos_of_xLevel_le.le (Real.rpow_nonneg hS_x_pos.le α))

/-- Lemma `\ref{epubed}` Part I: on Zone 1 `x ∈ [x₁(t), x₁(t) + R(t))` with
`R(t) = γ₃ t⁻¹ x₁(t)`, there exist `t₁ ≥ t⋆` and `C₁ > 0` bounding `D[Ψ](t, x)` by the inner
exponentially-small term minus `J₃ R(t) ∂_x ψ(t, x₁(t))`. -/
theorem exists_nonlocalPVOp_psiTrunc_zone1 {α r s p q κ L γ₃ : ℝ} {J Z : ℝ → ℝ}
    {J₀ J₁ R₀ : ℝ} (h : IsExpUpperAdmissible α r s p q κ L)
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀) (hγ₃ : 0 < γ₃) :
    ∃ t₁ ≥ tStar α r, ∃ C₁ > 0, ∀ t ≥ t₁,
      ∀ x ∈ Ico (xLevel α r s p q κ L 1 t)
        (xLevel α r s p q κ L 1 t + γ₃ * t⁻¹ * xLevel α r s p q κ L 1 t),
        nonlocalPVOp J (psiTrunc α r s p q κ L t) x ≤
          C₁ * Real.exp (-(1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) *
            (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α) -
          (∫ z in Ioi (1 : ℝ), J z) * (γ₃ * t⁻¹ * xLevel α r s p q κ L 1 t) *
            deriv (fun z ↦ psi α r s p q κ L t z) (xLevel α r s p q κ L 1 t) := by
  have hJ := isSymmetricLevyKernel_of_isDecayKernelHyp hK
  obtain ⟨t_in, _, C₁, hC₁, hIn⟩ := nonlocalInnerOp_psiTrunc_bound h hK
  refine ⟨max t_in (max (tStar α r) 1), (le_max_left _ _).trans (le_max_right _ _), C₁, hC₁,
    fun t ht x hx ↦ ?_⟩
  have ht_in' : t_in ≤ t := (le_max_left _ _).trans ht
  have htStar : tStar α r ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have ht0 : 0 < t := zero_lt_one.trans_le (((le_max_right _ _).trans (le_max_right _ _)).trans ht)
  set x₁ := xLevel α r s p q κ L 1 t; set R := γ₃ * t⁻¹ * x₁
  have hR_pos : 0 < R := by
    have := h.L_pos.trans (xLevel_gt_L h one_mem_Ioc_two htStar); dsimp [R]; positivity
  have hout_int := hJ.integrableOn_outer_diff x one_pos
    (continuous_psiTrunc_x h htStar).aestronglyMeasurable (psiTrunc_bdd h htStar)
  have h_right : ∫ y in Ici (1 : ℝ),
      (psiTrunc α r s p q κ L t (x - y) - psiTrunc α r s p q κ L t x) * J y ≤
      (∫ z in Ioi (1 : ℝ), J z) * (-R * deriv (fun z ↦ psi α r s p q κ L t z) x₁) := by
    have htan := convexOn_add_deriv_mul_le (convexOn_psi_x h one_mem_Ioc_two htStar)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith : x₁ ≤ x₁ + R))
      (hasDerivAt_psi_x h one_mem_Ioc_two htStar le_rfl).differentiableAt
    rw [psi_xLevel_eq h one_mem_Ioc_two htStar, add_sub_cancel_left] at htan
    have h_mono := antitoneOn_psi_x h one_mem_Ioc_two htStar hx.1 (hx.1.trans hx.2.le) hx.2.le
    calc _ ≤ ∫ y in Ici (1 : ℝ), (-R * deriv (fun z ↦ psi α r s p q κ L t z) x₁) * J y :=
          setIntegral_mono_on (hout_int.mono_set fun y hy ↦ le_trans hy (le_abs_self _))
            ((hJ.integrableOn_Ici_of_pos one_pos).const_mul _) measurableSet_Ici fun y _ ↦
            mul_le_mul_of_nonneg_right
              (by rw [psiTrunc_of_ge hx.1]; linarith [psiTrunc_le_one h htStar (x - y)])
              (hJ.nonneg y)
      _ = (∫ z in Ioi (1 : ℝ), J z) * (-R * deriv (fun z ↦ psi α r s p q κ L t z) x₁) := by
          rw [integral_const_mul, MeasureTheory.integral_Ici_eq_integral_Ioi, mul_comm]
  have h_left : ∫ y in Iic (-1 : ℝ),
      (psiTrunc α r s p q κ L t (x - y) - psiTrunc α r s p q κ L t x) * J y ≤ 0 :=
    setIntegral_nonpos measurableSet_Iic fun y (hy : y ≤ -1) ↦
      mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (antitone_psiTrunc_x h htStar (by linarith))) (hJ.nonneg y)
  rw [nonlocalPVOp_def, nonlocalOuterOp_eq_Iic_add_Ici one_pos hout_int]
  linarith [hIn t ht_in' x hx.1]

/-! ### Section 3: Concavity on `[R(t), ∞)` and Lemma `\ref{epubed}` Part II -/

private lemma hasDerivAt_deriv_v0_div_v0' {s q L x : ℝ} (hL : 1 < L) (hx : L < x) :
    HasDerivAt (fun z ↦ deriv (v0 s q L) z / v0 s q L z)
      ((2 * s - q / Real.log x - q / Real.log x ^ 2) / x ^ 2) x := by
  have hx0 : 0 < x := zero_lt_one.trans (hL.trans hx)
  have hlog : 0 < Real.log x := Real.log_pos (hL.trans hx)
  have hd_num : HasDerivAt (fun z ↦ -2 * s + q / Real.log z) (-(q * x⁻¹ / Real.log x ^ 2)) x :=
    ((((Real.hasDerivAt_log hx0.ne').inv hlog.ne').const_mul q).const_add (-2 * s)).congr_deriv
      (by ring)
  refine ((hd_num.div (hasDerivAt_id x) hx0.ne').congr_deriv ?_).congr_of_eventuallyEq ?_
  · have := hx0.ne'; have := hlog.ne'; simp only [id_eq]; field_simp; ring
  · filter_upwards [Ioi_mem_nhds hx] with z hz using deriv_v0_div_v0 hL hz

private lemma deriv_v0_div_v0_deriv_ge {s q L x : ℝ} (hs : 0 < s) (hL : Real.exp 2 ≤ L)
    (hqL : 2 * q ≤ s * Real.log L) (hx : L ≤ x) :
    s / x ^ 2 ≤ (2 * s - q / Real.log x - q / Real.log x ^ 2) / x ^ 2 := by
  have hlogL : 2 ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hL
  have hlogx : Real.log L ≤ Real.log x := Real.log_le_log ((Real.exp_pos 2).trans_le hL) hx
  have hlogx2 : 2 ≤ Real.log x := hlogL.trans hlogx
  have hq1 : q / Real.log x ≤ s / 2 := by
    rw [div_le_div_iff₀ (two_pos.trans_le hlogx2) two_pos]
    nlinarith [mul_le_mul_of_nonneg_left hlogx hs.le]
  have hq2 : q / Real.log x ^ 2 ≤ s / 4 := by
    rw [sq, ← div_div]; exact (div_le_div₀ (by positivity) hq1 two_pos hlogx2).trans_eq (by ring)
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg x)

/-- Concavity comparison `\eqref{esubx-xt}`: for `t` large enough and `x ≥ x₁(t) + R(t)`,
`v₀⁻¹((1 + κ t^p)⁻¹ ψ(t, x)) ≤ x - x₁(t)`. -/
theorem exists_v0Inv_psi_le_sub_xLevel {α r s p q κ L γ₃ : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hγ₃ : 0 < γ₃) :
    ∃ t_w ≥ max (tStar α r) 1, ∀ t ≥ t_w,
      ∀ x ≥ xLevel α r s p q κ L 1 t + γ₃ * t⁻¹ * xLevel α r s p q κ L 1 t,
        v0Inv s q L ((1 + κ * t ^ p)⁻¹ * psi α r s p q κ L t x) ≤
          x - xLevel α r s p q κ L 1 t := by
  have hα := h.alpha_pos; have hr := h.r_pos; have hs := h.s_pos
  have hq := h.q_pos; have hκ := h.kappa_pos; have ha1 : 0 < α + 1 := by linarith
  have hR_atTop : Tendsto (fun t : ℝ ↦ γ₃ * t⁻¹ * xLevel α r s p q κ L 1 t) atTop atTop :=
    (tendsto_xLevel_mul_rpow_atTop h one_mem_Ioc_two hγ₃ (a := -1)).congr' <|
      (eventually_gt_atTop (0 : ℝ)).mono fun t _ ↦ by rw [Real.rpow_neg_one]
  have hlog_ev : ∀ᶠ t : ℝ in atTop,
      2 * s * Real.log (t / γ₃) ≤ (1 / 2) * (r * (α + 1) * t) ^ (1 / (α + 1)) := by
    have ht1 : Tendsto (fun t : ℝ ↦ 2 * s * (Real.log t ^ (1 : ℝ) / t ^ (1 / (α + 1))))
        atTop (𝓝 0) := by
      simpa [mul_zero] using
        (tendsto_log_rpow_div_rpow_atTop 1 (by positivity : 0 < 1 / (α + 1))).const_mul (2 * s)
    have hpos : (0 : ℝ) < (1 / 4) * (r * (α + 1)) ^ (1 / (α + 1)) := by positivity
    have ht2 := ((tendsto_rpow_atTop (by positivity : 0 < 1 / (α + 1))).const_mul_atTop
      hpos).eventually (eventually_ge_atTop (2 * s * |Real.log γ₃|))
    filter_upwards [eventually_gt_atTop (0 : ℝ), ht1.eventually (Iio_mem_nhds hpos), ht2] with
      t ht h1 h2
    have htp := Real.rpow_pos_of_pos ht (1 / (α + 1))
    have h1' := mul_le_mul_of_nonneg_right h1.le htp.le
    rw [Real.rpow_one, mul_div_assoc', div_mul_cancel₀ _ htp.ne'] at h1'
    rw [Real.log_div ht.ne' hγ₃.ne', Real.mul_rpow (by positivity) ht.le]
    nlinarith [neg_abs_le (Real.log γ₃)]
  have hP_ev : ∀ᶠ t : ℝ in atTop, max (4 * α * s + 1) ((2 : ℝ) ^ (1 / (α + 1))) ≤
      (1 / 2) * (r * (α + 1) * t) ^ (1 / (α + 1)) :=
    (((tendsto_rpow_atTop (by positivity : 0 < 1 / (α + 1))).comp
      (tendsto_id.const_mul_atTop (by positivity))).const_mul_atTop (by norm_num)).eventually
      (eventually_ge_atTop _)
  have hslope_ev : ∀ᶠ t : ℝ in atTop,
      2 * s * (α + 1) * γ₃ * (2 * r * (α + 1)) ^ (α / (α + 1)) * t ^ (-1 / (α + 1)) ≤ 1 := by
    have hlim : Tendsto (fun t : ℝ ↦ 2 * s * (α + 1) * γ₃ *
        (2 * r * (α + 1)) ^ (α / (α + 1)) * t ^ (-1 / (α + 1))) atTop (𝓝 0) := by
      simpa [mul_zero, neg_div] using
        (tendsto_rpow_neg_atTop (by positivity : 0 < 1 / (α + 1))).const_mul
          (2 * s * (α + 1) * γ₃ * (2 * r * (α + 1)) ^ (α / (α + 1)))
    exact (hlim.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ ht ↦ ht.le
  obtain ⟨t_w, ht_w⟩ := eventually_atTop.mp
    (((hR_atTop.eventually (eventually_ge_atTop (L + 1))).and
      (eventually_ge_atTop (max (max (tStar α r) 1) γ₃))).and
      (hlog_ev.and (hP_ev.and hslope_ev)))
  refine ⟨max t_w (max (tStar α r) 1), le_max_right _ _, fun t ht x hx ↦ ?_⟩
  obtain ⟨⟨hRL1, ht_ge⟩, hlog_bd, hP_bd, hslope_bd⟩ := ht_w t ((le_max_left _ _).trans ht)
  have htStar : tStar α r ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht_ge
  have ht1 : 1 ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht_ge
  have htγ₃ : γ₃ ≤ t := (le_max_right _ _).trans ht_ge
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have h1kt_gt1 : 1 < 1 + κ * t ^ p := by linarith [mul_pos hκ (Real.rpow_pos_of_pos ht0 p)]
  set x₁ := xLevel α r s p q κ L 1 t; set R := γ₃ * t⁻¹ * x₁
  set A := (r * (α + 1) * t + 1) ^ (1 / (α + 1))
  have hx₁L : L < x₁ := xLevel_gt_L h one_mem_Ioc_two htStar
  have hx₁0 : 0 < x₁ := h.L_pos.trans hx₁L
  have hRL : L < R := by linarith
  have hR0 : 0 < R := h.L_pos.trans hRL
  have hR_le_x₁ : R ≤ x₁ := by
    have : γ₃ * t⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one ht0]; exact htγ₃
    dsimp [R]; nlinarith
  let P : ℝ → ℝ := fun z ↦ 1 - Real.log ((1 + κ * t ^ p) * v0 s q L z)
  let W : ℝ → ℝ := fun z ↦ P z ^ (α + 1)
  have hPx₁_eq : P x₁ = A := by
    have hrad := psiRadicand_pos_of_xLevel_le h one_mem_Ioc_two htStar le_rfl
    have heq := one_sub_log_psi_eq (α := α) (r := r) (s := s) (p := p) (q := q) (κ := κ) (L := L)
      (t := t) (x := x₁)
    rw [psi_xLevel_eq h one_mem_Ioc_two htStar, Real.log_one, sub_zero] at heq
    have hrad_nn : 0 ≤ P x₁ ^ (α + 1) - r * (α + 1) * t :=
      zero_le_one.trans (by simpa [Real.log_one] using hrad.2)
    have hpow := congrArg (fun u : ℝ ↦ u ^ (α + 1)) heq.symm
    rw [← Real.rpow_mul hrad_nn, one_div_mul_cancel ha1.ne', Real.rpow_one, Real.one_rpow] at hpow
    calc P x₁ = (P x₁ ^ (α + 1)) ^ (1 / (α + 1)) := by
          rw [← Real.rpow_mul hrad.1.le, mul_one_div_cancel ha1.ne', Real.rpow_one]
      _ = A := by rw [show P x₁ ^ (α + 1) = r * (α + 1) * t + 1 by linarith]
  have hPR_ge : (1 / 2) * (r * (α + 1) * t) ^ (1 / (α + 1)) ≤ P R := by
    have hv_div : v0 s q L R / v0 s q L x₁ ≤ (t / γ₃) ^ (2 * s) := by
      rw [v0_of_ge hRL.le, v0_of_ge hx₁L.le]
      have hlogx₁ : 0 < Real.log x₁ := h.log_L_pos.trans_le (Real.log_le_log h.L_pos hx₁L.le)
      have hcL := cL_pos (s := s) (q := q) h.one_lt_L
      calc _ ≤ (cL s q L * Real.log x₁ ^ q / R ^ (2 * s)) /
              (cL s q L * Real.log x₁ ^ q / x₁ ^ (2 * s)) :=
            div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (h.log_L_pos.trans_le (Real.log_le_log h.L_pos hRL.le)).le
                (Real.log_le_log hR0 hR_le_x₁) hq.le) hcL.le) (by positivity)) (by positivity)
        _ = (x₁ / R) ^ (2 * s) := by
            rw [Real.div_rpow hx₁0.le hR0.le]; have := hcL.ne'
            have := (Real.rpow_pos_of_pos hlogx₁ q).ne'
            have := (Real.rpow_pos_of_pos hR0 (2 * s)).ne'
            have := (Real.rpow_pos_of_pos hx₁0 (2 * s)).ne'; field_simp
        _ = (t / γ₃) ^ (2 * s) := by rw [show x₁ / R = t / γ₃ by dsimp [R]; field_simp]
    have hdiff : P x₁ - P R = Real.log (v0 s q L R / v0 s q L x₁) := by
      have h1k : 1 + κ * t ^ p ≠ 0 := by linarith
      have hv1 : v0 s q L x₁ ≠ 0 := (v0_pos h.one_lt_L x₁).ne'
      have hvR : v0 s q L R ≠ 0 := (v0_pos h.one_lt_L R).ne'
      dsimp [P]; rw [Real.log_mul h1k hv1, Real.log_mul h1k hvR, Real.log_div hvR hv1]; ring
    have hdiff_le : P x₁ - P R ≤ 2 * s * Real.log (t / γ₃) := by
      rw [hdiff]
      exact (Real.log_le_log (div_pos (v0_pos h.one_lt_L R) (v0_pos h.one_lt_L x₁)) hv_div).trans_eq
        (Real.log_rpow (div_pos ht0 hγ₃) (2 * s))
    have hA_ge : (r * (α + 1) * t) ^ (1 / (α + 1)) ≤ A :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    linarith [hPx₁_eq]
  have hP_ge_all : ∀ z ≥ R, max (4 * α * s + 1) ((2 : ℝ) ^ (1 / (α + 1))) ≤ P z := fun z hz ↦ by
    have hlog := Real.log_le_log (mul_v0_pos_of_xLevel_le h htStar) (mul_le_mul_of_nonneg_left
      (antitone_v0 hs hq h.exp_two_le_L h.two_mul_q_le hz) (by linarith : 0 ≤ 1 + κ * t ^ p))
    exact hP_bd.trans (hPR_ge.trans (by dsimp [P]; linarith))
  have hP_pos_all : ∀ z ≥ R, 0 < P z := fun z hz ↦
    (by positivity : (0 : ℝ) < 4 * α * s + 1).trans_le ((le_max_left _ _).trans (hP_ge_all z hz))
  have hdP : ∀ z, L < z → HasDerivAt P (-(deriv (v0 s q L) z / v0 s q L z)) z := fun z hz ↦ by
    have hv0 : 0 < v0 s q L z := v0_pos h.one_lt_L z
    have hdv := (hasDerivAt_v0 (s := s) (q := q) h.one_lt_L hz).differentiableAt.hasDerivAt
    refine (((hdv.const_mul (1 + κ * t ^ p)).log
      (mul_pos (by linarith) hv0).ne').const_sub 1).congr_deriv ?_
    have h1k : 1 + κ * t ^ p ≠ 0 := by linarith
    have hv0' : v0 s q L z ≠ 0 := hv0.ne'
    field_simp
  have hdW : ∀ z ≥ R, HasDerivAt W
      ((α + 1) * P z ^ α * (-(deriv (v0 s q L) z / v0 s q L z))) z := fun z hz ↦
    ((hdP z (hRL.trans_le hz)).rpow_const (p := α + 1)
      (Or.inl (hP_pos_all z hz).ne')).congr_deriv (by simp only [add_sub_cancel_right]; ring)
  have hd2W : ∀ z ≥ R, HasDerivAt (deriv W)
      ((α + 1) * P z ^ (α - 1) * (α * (deriv (v0 s q L) z / v0 s q L z) ^ 2 -
        P z * ((2 * s - q / Real.log z - q / Real.log z ^ 2) / z ^ 2))) z := fun z hz ↦ by
    have hzL : L < z := hRL.trans_le hz; have hPz := hP_pos_all z hz
    have hev : deriv W =ᶠ[𝓝 z] fun w ↦
        (α + 1) * P w ^ α * (-(deriv (v0 s q L) w / v0 s q L w)) := by
      filter_upwards [Ioi_mem_nhds hzL, (hdP z hzL).continuousAt.eventually (Ioi_mem_nhds hPz)] with
        w hwL hwP
      exact (((hdP w hwL).rpow_const (p := α + 1) (Or.inl hwP.ne')).congr_deriv
        (by simp only [add_sub_cancel_right]; ring)).deriv
    have hdp := ((hdP z hzL).rpow_const (p := α) (Or.inl hPz.ne')).const_mul (α + 1)
    have hdq := (hasDerivAt_deriv_v0_div_v0' (s := s) (q := q) h.one_lt_L hzL).neg
    refine ((hdp.mul hdq).congr_of_eventuallyEq hev).congr_deriv ?_
    have hPsplit : P z ^ α = P z ^ (α - 1) * P z := by
      rw [← Real.rpow_add_one hPz.ne', sub_add_cancel]
    simp only [Pi.neg_apply]; rw [hPsplit]; ring
  have hdW_anti : AntitoneOn (deriv W) (Ici R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici R)
      (fun z hz ↦ (hd2W z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hd2W z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      fun z hz ↦ ?_
    have hzR : R ≤ z := interior_subset hz; have hzL : L < z := hRL.trans_le hzR
    have hz0 : 0 < z := h.L_pos.trans hzL; rw [(hd2W z hzR).deriv]
    have hQb := deriv_v0_div_v0_bounds hs hq h.exp_two_le_L h.two_mul_q_le hzL
    have hQsq : (deriv (v0 s q L) z / v0 s q L z) ^ 2 ≤ 4 * s ^ 2 / z ^ 2 := by
      have h1 : -(deriv (v0 s q L) z / v0 s q L z) ≤ 2 * s / z := by
        have hQb1 := hQb.1; rw [show -2 * s / z = -(2 * s / z) by ring] at hQb1; linarith
      have h2 : 0 ≤ -(deriv (v0 s q L) z / v0 s q L z) := by
        have hQb2 := hQb.2; rw [show -s / z = -(s / z) by ring] at hQb2; linarith [div_pos hs hz0]
      calc _ = (-(deriv (v0 s q L) z / v0 s q L z)) ^ 2 := by ring
        _ ≤ (2 * s / z) ^ 2 := pow_le_pow_left₀ h2 h1 2
        _ = 4 * s ^ 2 / z ^ 2 := by ring
    have hP4 : 4 * α * s ≤ P z := by linarith [(le_max_left _ _).trans (hP_ge_all z hzR)]
    have hneg : α * (deriv (v0 s q L) z / v0 s q L z) ^ 2 -
        P z * ((2 * s - q / Real.log z - q / Real.log z ^ 2) / z ^ 2) ≤ 0 := by
      have h1 : α * (deriv (v0 s q L) z / v0 s q L z) ^ 2 ≤ 4 * α * s ^ 2 / z ^ 2 :=
        (mul_le_mul_of_nonneg_left hQsq hα.le).trans_eq (by ring)
      have h2 := mul_le_mul_of_nonneg_left
        (deriv_v0_div_v0_deriv_ge hs h.exp_two_le_L h.two_mul_q_le hzL.le) (hP_pos_all z hzR).le
      have h3 : 4 * α * s ^ 2 / z ^ 2 ≤ P z * (s / z ^ 2) :=
        (mul_le_mul_of_nonneg_right hP4 (div_nonneg hs.le (sq_nonneg z))).trans_eq' (by ring)
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg ha1.le (Real.rpow_nonneg (hP_pos_all z hzR).le _)) hneg
  have hD_anti : AntitoneOn (fun z ↦ W z - W (z - x₁)) (Ici (x₁ + R)) := by
    have hdD : ∀ z ∈ Ici (x₁ + R), HasDerivAt (fun w ↦ W w - W (w - x₁))
        (deriv W z - deriv W (z - x₁)) z := fun z (hz : x₁ + R ≤ z) ↦ by
      have h1 := (hdW z (by linarith)).differentiableAt.hasDerivAt
      have h2 := ((hdW (z - x₁) (by linarith)).differentiableAt.hasDerivAt).comp z
        ((hasDerivAt_id z).sub_const x₁)
      simpa only [Function.comp_def, Pi.sub_def, id_eq, mul_one] using h1.sub h2
    refine antitoneOn_of_deriv_nonpos (convex_Ici (x₁ + R))
      (fun z hz ↦ (hdD z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hdD z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      fun z hz ↦ ?_
    have hz' : x₁ + R ≤ z := interior_subset hz; rw [(hdD z hz').deriv]
    exact sub_nonpos.mpr (hdW_anti (by linarith : R ≤ z - x₁) (by linarith : R ≤ z) (by linarith))
  have hstep1 : W (x₁ + R) - W x₁ ≤ 1 := by
    obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope W (by linarith : x₁ < x₁ + R)
      (fun z hz ↦ (hdW z (hR_le_x₁.trans hz.1)).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hdW z (hR_le_x₁.trans hz.1.le)).differentiableAt.differentiableWithinAt)
    have hdiff_eq : W (x₁ + R) - W x₁ = deriv W ξ * R := by
      rw [eq_div_iff (by linarith : (x₁ + R) - x₁ ≠ 0)] at hmv; linarith
    have hd_le : deriv W ξ ≤ (α + 1) * A ^ α * (2 * s / x₁) := by
      refine (hdW_anti hR_le_x₁ (hR_le_x₁.trans hξ.1.le) hξ.1.le).trans ?_
      rw [(hdW x₁ hR_le_x₁).deriv, hPx₁_eq]
      have hQb := (deriv_v0_div_v0_bounds hs hq h.exp_two_le_L h.two_mul_q_le hx₁L).1
      rw [show -2 * s / x₁ = -(2 * s / x₁) by ring] at hQb
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hAα : A ^ α * t⁻¹ ≤ (2 * r * (α + 1)) ^ (α / (α + 1)) * t ^ (-1 / (α + 1)) := by
      have hAa : A ^ α ≤ (2 * r * (α + 1)) ^ (α / (α + 1)) * t ^ (α / (α + 1)) := by
        dsimp [A]; rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div,
          ← Real.mul_rpow (by positivity) ht0.le]
        exact Real.rpow_le_rpow (by positivity) (by linarith [one_le_r_mul_t hα hr htStar])
          (by positivity)
      calc A ^ α * t⁻¹ ≤ ((2 * r * (α + 1)) ^ (α / (α + 1)) * t ^ (α / (α + 1))) * t⁻¹ :=
            mul_le_mul_of_nonneg_right hAa (by positivity)
        _ = (2 * r * (α + 1)) ^ (α / (α + 1)) * t ^ (-1 / (α + 1)) := by
            rw [← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add ht0]; congr 2; field_simp; ring
    calc W (x₁ + R) - W x₁ = deriv W ξ * R := hdiff_eq
      _ ≤ (α + 1) * A ^ α * (2 * s / x₁) * (γ₃ * t⁻¹ * x₁) :=
          mul_le_mul_of_nonneg_right hd_le hR0.le
      _ = 2 * s * (α + 1) * γ₃ * (A ^ α * t⁻¹) := by field_simp [hx₁0.ne']
      _ ≤ 2 * s * (α + 1) * γ₃ * ((2 * r * (α + 1)) ^ (α / (α + 1)) * t ^ (-1 / (α + 1))) :=
          mul_le_mul_of_nonneg_left hAα (by positivity)
      _ ≤ 1 := by linarith
  have hWR_ge2 : 2 ≤ W R := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / (α + 1))) ^ (α + 1) := by
          rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel ha1.ne', Real.rpow_one]
      _ ≤ P R ^ (α + 1) :=
          Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans (hP_ge_all R le_rfl)) ha1.le
  have hWx₁_eq : W x₁ = r * (α + 1) * t + 1 := by
    dsimp [W]; rw [hPx₁_eq]; dsimp [A]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ha1.ne', Real.rpow_one]
  have hD_le : W x - W (x - x₁) ≤ r * (α + 1) * t := by
    have h1 := hD_anti (le_rfl : x₁ + R ≤ x₁ + R) hx hx
    dsimp only at h1; rw [add_sub_cancel_left] at h1; linarith
  have hWsub_ge : (1 - Real.log (psi α r s p q κ L t x)) ^ (α + 1) ≤ W (x - x₁) := by
    have hrad := (psiRadicand_pos_of_xLevel_le h one_mem_Ioc_two htStar (x := x) (by linarith)).2
    have hrad_nn : 0 ≤ W x - r * (α + 1) * t :=
      zero_le_one.trans (by simpa [Real.log_one] using hrad)
    rw [one_sub_log_psi_eq, ← Real.rpow_mul hrad_nn, one_div_mul_cancel ha1.ne', Real.rpow_one]
    linarith
  have hPsub_ge : 1 - Real.log (psi α r s p q κ L t x) ≤ P (x - x₁) := by
    have hS_nn : 0 ≤ 1 - Real.log (psi α r s p q κ L t x) :=
      zero_le_one.trans (by simpa [Real.log_one] using
        one_sub_log_psi_ge_of_xLevel_le h one_mem_Ioc_two htStar (x := x) (by linarith))
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hS_nn _) hWsub_ge
      (by positivity : 0 ≤ 1 / (α + 1))
    rwa [← Real.rpow_mul hS_nn, mul_one_div_cancel ha1.ne', Real.rpow_one,
      ← Real.rpow_mul (hP_pos_all (x - x₁) (by linarith)).le, mul_one_div_cancel ha1.ne',
      Real.rpow_one] at hr
  have hv_le : v0 s q L (x - x₁) ≤ (1 + κ * t ^ p)⁻¹ * psi α r s p q κ L t x := by
    refine (le_inv_mul_iff₀ (by linarith : 0 < 1 + κ * t ^ p)).mpr ?_
    rw [← Real.exp_log (mul_v0_pos_of_xLevel_le h htStar), ← Real.exp_log psi_pos_of_xLevel_le]
    exact Real.exp_le_exp.mpr (by dsimp [P] at hPsub_ge; linarith)
  have hy_mem : (1 + κ * t ^ p)⁻¹ * psi α r s p q κ L t x ∈ Ioc 0 1 :=
    ⟨mul_pos (inv_pos.mpr (by linarith)) psi_pos_of_xLevel_le,
      (mul_le_mul (inv_lt_one_of_one_lt₀ h1kt_gt1).le
        (psi_le_of_xLevel_le h one_mem_Ioc_two htStar (by linarith))
        psi_pos_of_xLevel_le.le zero_le_one).trans_eq (one_mul 1)⟩
  calc v0Inv s q L ((1 + κ * t ^ p)⁻¹ * psi α r s p q κ L t x)
      ≤ v0Inv s q L (v0 s q L (x - x₁)) :=
        (strictAntiOn_v0Inv hs hq h.exp_two_le_L h.two_mul_q_le).antitoneOn
          ⟨v0_pos h.one_lt_L _, v0_le_one hs hq h.exp_two_le_L h.two_mul_q_le _⟩ hy_mem hv_le
    _ = x - x₁ := v0Inv_v0 hs hq h.exp_two_le_L h.two_mul_q_le (by linarith)

/-- Uniform upper bound for `(ln x)^α / x * ∫_{1}^{B_x} y^{-2s} dy` across all `s > 0`. -/
theorem integral_Ico_rpow_neg_two_mul_le {α s B_x x : ℝ} (hs : 0 < s)
    (hBx1 : 1 ≤ B_x) (hBx_le : B_x ≤ x) (hlogx : 1 ≤ Real.log x) :
    (Real.log x ^ α / x) * ∫ y in Ico (1 : ℝ) B_x, y ^ (-2 * s) ≤
      (if 2 * s = 1 then 1 else |1 - 2 * s|⁻¹) *
        (Real.log x ^ (α + 1) / x ^ min (2 * s) 1) := by
  have hx0 : 0 < x := by linarith
  have hlogx0 : 0 < Real.log x := zero_lt_one.trans_le hlogx
  have hlog_mono : Real.log x ^ α ≤ Real.log x ^ (α + 1) :=
    Real.rpow_le_rpow_of_exponent_le hlogx (by linarith)
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hBx1]
  have hint : IntervalIntegrable (fun y : ℝ ↦ y ^ (-2 * s)) volume 1 B_x :=
    (ContinuousOn.rpow_const continuousOn_id fun y hy ↦ Or.inl <| by
      rw [Set.uIcc_of_le hBx1] at hy; simp only [id_eq]; linarith [hy.1]).intervalIntegrable
  have hftc_ne : ∀ hne : 1 - 2 * s ≠ 0, ∫ y in (1 : ℝ)..B_x, y ^ (-2 * s) =
      B_x ^ (1 - 2 * s) / (1 - 2 * s) - 1 / (1 - 2 * s) := fun hne ↦ by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ ↦ y ^ (1 - 2 * s) / (1 - 2 * s)) (fun y hy ↦ by
        rw [Set.uIcc_of_le hBx1] at hy
        refine ((Real.hasDerivAt_rpow_const (p := 1 - 2 * s)
          (Or.inl (by linarith [hy.1] : y ≠ 0))).div_const (1 - 2 * s)).congr_deriv ?_
        rw [show 1 - 2 * s - 1 = -2 * s by ring]; field_simp) hint
    simpa [Real.one_rpow] using h1
  rcases lt_trichotomy (2 * s) 1 with hlt | heq | hgt
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hlt.ne h).elim), abs_of_pos (sub_pos.mpr hlt),
      min_eq_left hlt.le, hftc_ne (by linarith)]
    have hval : B_x ^ (1 - 2 * s) / (1 - 2 * s) - 1 / (1 - 2 * s) ≤
        x ^ (1 - 2 * s) / (1 - 2 * s) := by
      have h1 := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (zero_le_one.trans hBx1) hBx_le (by linarith : 0 ≤ 1 - 2 * s))
        (by linarith : 0 ≤ 1 - 2 * s)
      have h2 : 0 < 1 / (1 - 2 * s) := by positivity
      linarith
    have hxpow : x ^ (1 - 2 * s) / x = (x ^ (2 * s))⁻¹ := by
      rw [Real.rpow_sub hx0, Real.rpow_one, div_div, mul_comm _ x, ← div_div, div_self hx0.ne',
        one_div]
    calc _ ≤ (Real.log x ^ α / x) * (x ^ (1 - 2 * s) / (1 - 2 * s)) :=
          mul_le_mul_of_nonneg_left hval (by positivity)
      _ = (1 - 2 * s)⁻¹ * (Real.log x ^ α / x ^ (2 * s)) := by
          rw [show (Real.log x ^ α / x) * (x ^ (1 - 2 * s) / (1 - 2 * s)) =
            (1 - 2 * s)⁻¹ * (Real.log x ^ α * (x ^ (1 - 2 * s) / x)) by ring, hxpow, div_eq_mul_inv]
      _ ≤ (1 - 2 * s)⁻¹ * (Real.log x ^ (α + 1) / x ^ (2 * s)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_mono (by positivity))
            (by positivity)
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h heq).elim), min_eq_right heq.ge, one_mul, Real.rpow_one]
    have hftc : ∫ y in (1 : ℝ)..B_x, y ^ (-2 * s) = Real.log B_x := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.log) (fun y hy ↦ by
        rw [Set.uIcc_of_le hBx1] at hy
        exact (Real.hasDerivAt_log (by linarith [hy.1])).congr_deriv <| by
          rw [show -2 * s = -1 by linarith, Real.rpow_neg_one]) hint
      simpa [Real.log_one] using h1
    rw [hftc]
    calc _ ≤ (Real.log x ^ α / x) * Real.log x :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hBx_le) (by positivity)
      _ = Real.log x ^ (α + 1) / x := by rw [Real.rpow_add_one hlogx0.ne']; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hgt.ne' h).elim), abs_of_neg (sub_neg.mpr hgt), neg_sub,
      min_eq_right hgt.le, Real.rpow_one, hftc_ne (by linarith)]
    have hval : B_x ^ (1 - 2 * s) / (1 - 2 * s) - 1 / (1 - 2 * s) ≤ (2 * s - 1)⁻¹ := by
      have hneg := div_nonpos_of_nonneg_of_nonpos
        (Real.rpow_nonneg (zero_le_one.trans hBx1) (1 - 2 * s)) (by linarith : 1 - 2 * s ≤ 0)
      have heq' : -(1 / (1 - 2 * s)) = (2 * s - 1)⁻¹ := by rw [one_div, ← inv_neg, neg_sub]
      linarith
    calc _ ≤ (Real.log x ^ α / x) * (2 * s - 1)⁻¹ := mul_le_mul_of_nonneg_left hval (by positivity)
      _ ≤ (2 * s - 1)⁻¹ * (Real.log x ^ (α + 1) / x) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hlog_mono hx0.le) (by positivity)

/-- A convex function on `[a, b]` is bounded above by the maximum of its endpoint values. -/
theorem convexOn_le_max_endpoints {g : ℝ → ℝ} {a b y : ℝ}
    (hg : ConvexOn ℝ (Icc a b) g) (hy : y ∈ Icc a b) : g y ≤ max (g a) (g b) := by
  rcases eq_or_lt_of_le (hy.1.trans hy.2) with rfl | hab
  · exact (le_antisymm hy.2 hy.1) ▸ le_max_left _ _
  · set θ := (y - a) / (b - a)
    have hθ₀ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hy.1) (sub_pos.mpr hab).le
    have hθ₁ : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one (sub_pos.mpr hab)).mpr (by linarith [hy.2]))
    have hconv := hg.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hθ₁ hθ₀ (by ring)
    simp only [smul_eq_mul] at hconv
    have hpt : (1 - θ) * a + θ * b = y := by dsimp [θ]; field_simp [(sub_pos.mpr hab).ne']; ring
    rw [hpt] at hconv
    calc g y ≤ (1 - θ) * max (g a) (g b) + θ * max (g a) (g b) := hconv.trans <| add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ₁)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ₀)
      _ = max (g a) (g b) := by ring

/-- Two-sided logarithmic bounds for `v₀⁻¹(y)` on `(0, 1]`. -/
theorem log_v0Inv_bounds {s q L y : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hL : Real.exp 2 ≤ L) (hqL : 2 * q ≤ s * Real.log L) (hy : y ∈ Ioc 0 1) :
    Real.log L - 1 / (2 * s) * Real.log y ≤ Real.log (v0Inv s q L y) ∧
      Real.log (v0Inv s q L y) ≤ (4 / 3) * (Real.log L - 1 / (2 * s) * Real.log y) := by
  set Y := v0Inv s q L y
  have hL1 : 1 < L := (Real.one_lt_exp_iff.mpr two_pos).trans_le hL
  have hL0 : 0 < L := zero_lt_one.trans hL1
  have hYL : L ≤ Y := v0Inv_ge_L hs hq hL hqL hy
  have hY0 : 0 < Y := hL0.trans_le hYL
  have hlogL : 0 < Real.log L := Real.log_pos hL1
  have hlogY : 0 < Real.log Y := hlogL.trans_le (Real.log_le_log hL0 hYL)
  have hlogy : Real.log y =
      2 * s * (Real.log L - Real.log Y) + q * Real.log (Real.log Y / Real.log L) := by
    have hv : y = L ^ (2 * s) / Real.log L ^ q * Real.log Y ^ q / Y ^ (2 * s) := by
      rw [← v0_v0Inv hs hq hL hqL hy, v0_of_ge hYL, cL_def]
    have h1 := (Real.rpow_pos_of_pos hL0 (2 * s)).ne'; have h2 := (Real.rpow_pos_of_pos hlogL q).ne'
    have h3 := (Real.rpow_pos_of_pos hlogY q).ne'; have h4 := (Real.rpow_pos_of_pos hY0 (2 * s)).ne'
    rw [hv, Real.log_div (mul_ne_zero (div_ne_zero h1 h2) h3) h4,
      Real.log_mul (div_ne_zero h1 h2) h3, Real.log_div h1 h2, Real.log_rpow hL0,
      Real.log_rpow hlogL, Real.log_rpow hlogY, Real.log_rpow hY0,
      Real.log_div hlogY.ne' hlogL.ne']; ring
  have hqlog_nn : 0 ≤ q * Real.log (Real.log Y / Real.log L) :=
    mul_nonneg hq.le (Real.log_nonneg ((one_le_div hlogL).mpr (Real.log_le_log hL0 hYL)))
  have hqlog_le : q * Real.log (Real.log Y / Real.log L) ≤ s / 2 * Real.log Y := by
    have h1 : Real.log (Real.log Y / Real.log L) ≤ Real.log Y / Real.log L := by
      linarith [Real.log_le_sub_one_of_pos (div_pos hlogY hlogL)]
    have h2 : q / Real.log L ≤ s / 2 := by rw [div_le_div_iff₀ hlogL two_pos]; linarith
    exact (mul_le_mul_of_nonneg_left h1 hq.le).trans <|
      (mul_le_mul_of_nonneg_right h2 hlogY.le).trans_eq' (by ring)
  have hsne : s ≠ 0 := hs.ne'
  refine ⟨?_, ?_⟩
  · have := div_le_div_of_nonneg_right (by linarith : 2 * s * Real.log L - Real.log y ≤
      2 * s * Real.log Y) (mul_pos two_pos hs).le
    calc _ = (2 * s * Real.log L - Real.log y) / (2 * s) := by field_simp
      _ ≤ (2 * s * Real.log Y) / (2 * s) := this
      _ = Real.log Y := by field_simp
  · have := div_le_div_of_nonneg_right (by linarith : (3 / 2) * s * Real.log Y ≤
      2 * s * Real.log L - Real.log y) (by positivity : 0 ≤ (3 / 2) * s)
    calc Real.log Y = ((3 / 2) * s * Real.log Y) / ((3 / 2) * s) := by field_simp
      _ ≤ (2 * s * Real.log L - Real.log y) / ((3 / 2) * s) := this
      _ = (4 / 3) * (Real.log L - 1 / (2 * s) * Real.log y) := by field_simp; ring

/-- Antitonicity of `z ↦ (ln z)^a / z^b` on `[exp (a / b), ∞)` for `a, b > 0`. -/
theorem antitoneOn_log_rpow_div_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AntitoneOn (fun z : ℝ ↦ Real.log z ^ a / z ^ b) (Ici (Real.exp (a / b))) := by
  have hd : ∀ z ∈ Ici (Real.exp (a / b)), HasDerivAt (fun w : ℝ ↦ Real.log w ^ a / w ^ b)
      ((a * Real.log z ^ (a - 1) * z⁻¹ * z ^ b - Real.log z ^ a * (b * z ^ (b - 1))) /
        (z ^ b) ^ 2) z := fun z hz ↦ by
    have hlog0 : 0 < Real.log z := (div_pos ha hb).trans_le
      (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hz)
    have hz0 : 0 < z := (Real.exp_pos _).trans_le hz
    exact ((by simpa [mul_comm, mul_left_comm, mul_assoc] using
      (Real.hasDerivAt_log hz0.ne').rpow_const (p := a) (Or.inl hlog0.ne')) :
      HasDerivAt (fun w ↦ Real.log w ^ a) _ z).div
      (by simpa using (hasDerivAt_id z).rpow_const (p := b) (Or.inl hz0.ne'))
      (Real.rpow_pos_of_pos hz0 b).ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt) fun z hz ↦ ?_
  have hz' : Real.exp (a / b) ≤ z := interior_subset hz
  have hlog_ge : a / b ≤ Real.log z := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hz'
  have hlog0 : 0 < Real.log z := (div_pos ha hb).trans_le hlog_ge
  have hz0 : 0 < z := (Real.exp_pos _).trans_le hz'
  rw [(hd z hz').deriv]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have heq : a * Real.log z ^ (a - 1) * z⁻¹ * z ^ b - Real.log z ^ a * (b * z ^ (b - 1)) =
      Real.log z ^ (a - 1) * z ^ (b - 1) * (a - b * Real.log z) := by
    rw [Real.rpow_sub hlog0 a 1, Real.rpow_sub hz0 b 1, Real.rpow_one, Real.rpow_one]
    have := hlog0.ne'; have := hz0.ne'; field_simp
  rw [heq]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (Real.rpow_nonneg hlog0.le _) (Real.rpow_nonneg hz0.le _))
    (by linarith [(div_le_iff₀ hb).mp hlog_ge])

/-- Zone-2 far-tail bound `II₁` (`\eqref{esubi1}`) on `y ∈ [x - x₁(t), ∞)`. -/
theorem zone2_II1_le {α r s p q κ L t x J₀ J₁ R₀ : ℝ} {J : ℝ → ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀)
    (htStar : tStar α r ≤ t) (ht1 : 1 ≤ t)
    (hx_sub1 : 1 ≤ x - xLevel α r s p q κ L 1 t)
    (hY_le : v0Inv s q L ((1 + κ * t ^ p)⁻¹ * psi α r s p q κ L t x) ≤
      x - xLevel α r s p q κ L 1 t) :
    ∫ y in Ici (x - xLevel α r s p q κ L 1 t),
      (psiTrunc α r s p q κ L t (x - y) - psiTrunc α r s p q κ L t x) * J y ≤
      (J₀ * (2 * s) ^ (q - 1) / cL s q L) *
        (κ⁻¹ * t ^ (-p) * (1 - Real.log (psi α r s p q κ L t x)) ^ (2 * α - q + 1)) *
        (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α) := by
  have hJ := isSymmetricLevyKernel_of_isDecayKernelHyp hK
  have hα := h.alpha_pos; have hs := h.s_pos; have hp := h.p_pos; have hq := h.q_pos
  have hJ₀ := hK.J₀_pos; have hcL_pos : 0 < cL s q L := cL_pos h.one_lt_L
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have h1kt_gt1 : 1 < 1 + κ * t ^ p := by
    linarith [mul_pos h.kappa_pos (Real.rpow_pos_of_pos ht0 p)]
  set x₁ := xLevel α r s p q κ L 1 t
  set S := 1 - Real.log (psi α r s p q κ L t x)
  have hS_ge1 : 1 ≤ S := by
    simpa [S, Real.log_one] using
      one_sub_log_psi_ge_of_xLevel_le h one_mem_Ioc_two htStar (by linarith)
  have hS0 : 0 < S := zero_lt_one.trans_le hS_ge1
  set y_arg := (1 + κ * t ^ p)⁻¹ * psi α r s p q κ L t x
  have hy_mem : y_arg ∈ Ioc 0 1 := ⟨mul_pos (inv_pos.mpr (by linarith)) psi_pos_of_xLevel_le,
    (mul_le_mul (inv_lt_one_of_one_lt₀ h1kt_gt1).le
      (psi_le_of_xLevel_le h one_mem_Ioc_two htStar (by linarith))
      psi_pos_of_xLevel_le.le zero_le_one).trans_eq (one_mul 1)⟩
  have hneg_logy : S ≤ -Real.log y_arg := by
    have hlog1 : 1 < Real.log (1 + κ * t ^ p) := (Real.lt_log_iff_exp_lt (by linarith)).mpr <| by
      have hkt := h.exp_one_le_kappa.trans
        (le_mul_of_one_le_right h.kappa_pos.le (Real.one_le_rpow ht1 hp.le))
      linarith
    dsimp [y_arg, S]
    rw [Real.log_mul (inv_ne_zero (by linarith)) psi_pos_of_xLevel_le.ne', Real.log_inv]; linarith
  have hy_arg_le : y_arg ≤ κ⁻¹ * t ^ (-p) * psi α r s p q κ L t x := by
    refine mul_le_mul_of_nonneg_right ?_ psi_pos_of_xLevel_le.le
    rw [Real.rpow_neg ht0.le, ← mul_inv]
    exact inv_anti₀ (mul_pos h.kappa_pos (Real.rpow_pos_of_pos ht0 p)) (by linarith)
  have hout_int := hJ.integrableOn_outer_diff x one_pos
    (continuous_psiTrunc_x h htStar).aestronglyMeasurable (psiTrunc_bdd h htStar)
  have htail : ∫ y in Ici (x - x₁),
      (psiTrunc α r s p q κ L t (x - y) - psiTrunc α r s p q κ L t x) * J y ≤
      J₀ / (2 * s) * (x - x₁) ^ (-2 * s) := by
    have hint_rpow : IntegrableOn (fun y : ℝ ↦ J₀ * y ^ (-(2 * s + 1))) (Ici (x - x₁)) volume := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith : 0 < x - x₁)).const_mul J₀
    calc _ ≤ ∫ y in Ici (x - x₁), J₀ * y ^ (-(2 * s + 1)) :=
          setIntegral_mono_on (hout_int.mono_set fun y hy ↦
            le_trans (hx_sub1.trans hy) (le_abs_self _))
            hint_rpow measurableSet_Ici fun y (hy : x - x₁ ≤ y) ↦
            (mul_le_of_le_one_left (hJ.nonneg y)
              (by linarith [psiTrunc_le_one h htStar (x - y),
                psiTrunc_pos α r s p q κ L t x])).trans (hK.le_mul_Z (hx_sub1.trans hy))
      _ = J₀ * ∫ y in Ioi (x - x₁), y ^ (-(1 + 2 * s)) := by
          rw [MeasureTheory.integral_Ici_eq_integral_Ioi, integral_const_mul]
          congr 2; ext y; congr 1; ring
      _ = J₀ / (2 * s) * (x - x₁) ^ (-2 * s) := by
          rw [integral_Ioi_rpow_neg_one_sub_two_mul hs (by linarith)]; ring
  have hS_div_le : S / (2 * s) ≤ Real.log L - 1 / (2 * s) * Real.log y_arg := by
    have h1 := mul_le_mul_of_nonneg_left hneg_logy (by positivity : 0 ≤ 1 / (2 * s))
    have h2 : S / (2 * s) = 1 / (2 * s) * S := by ring
    linarith [h.log_L_pos]
  have hlg_nn : 0 ≤ Real.log L - 1 / (2 * s) * Real.log y_arg :=
    (div_pos hS0 (mul_pos two_pos hs)).le.trans hS_div_le
  have hy0 : 0 < y_arg := hy_mem.1
  have hY2s : cL s q L * (S / (2 * s)) ^ q / y_arg ≤ (x - x₁) ^ (2 * s) := by
    have hv2s := Real.rpow_le_rpow (by positivity)
      ((v0Inv_bounds hs hq h.exp_two_le_L h.two_mul_q_le hy_mem).1.trans hY_le)
      (by positivity : 0 ≤ 2 * s)
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hcL_pos.le, ← Real.rpow_mul hlg_nn, ← Real.rpow_mul hy0.le,
      one_div_mul_cancel (by positivity), Real.rpow_one, Real.rpow_one,
      div_mul_cancel₀ q (by positivity), ← mul_div_assoc] at hv2s
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hS_div_le hq.le) hcL_pos.le) hy0.le).trans hv2s
  have hinv2s : (x - x₁) ^ (-2 * s) ≤ (2 * s) ^ q / cL s q L * (y_arg / S ^ q) := by
    rw [show -2 * s = -(2 * s) by ring, Real.rpow_neg (by linarith)]
    refine (inv_anti₀ (div_pos (mul_pos hcL_pos
      (Real.rpow_pos_of_pos (div_pos hS0 (by positivity)) q)) hy0) hY2s).trans_eq ?_
    rw [Real.div_rpow hS0.le (by positivity)]; field_simp
  calc _ ≤ J₀ / (2 * s) * ((2 * s) ^ q / cL s q L *
        (κ⁻¹ * t ^ (-p) * psi α r s p q κ L t x / S ^ q)) :=
        htail.trans (mul_le_mul_of_nonneg_left (hinv2s.trans (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hy_arg_le (by positivity)) (by positivity))) (by positivity))
    _ = (J₀ * (2 * s) ^ (q - 1) / cL s q L) * (κ⁻¹ * t ^ (-p) * S ^ (α - q)) *
          (psi α r s p q κ L t x / S ^ α) := by
        rw [Real.rpow_sub (by positivity) q 1, Real.rpow_one, Real.rpow_sub hS0 α q]
        have := (Real.rpow_pos_of_pos hS0 α).ne'; have := (Real.rpow_pos_of_pos hS0 q).ne'
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hS_ge1 (by linarith))
        (by have := h.kappa_pos; positivity)) (by positivity))
        (div_nonneg psi_pos_of_xLevel_le.le (Real.rpow_nonneg hS0.le α))

/-- Zone-2 near-outer bound `II₄` (`\eqref{esubi6}`) on `y ∈ [1, x B)`. -/
theorem zone2_II4_le {α r s p q κ L t x B J₀ J₁ R₀ : ℝ} {J : ℝ → ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀)
    (htStar : tStar α r ≤ t) (hx₁ : xLevel α r s p q κ L 1 t ≤ x)
    (hB_half : B < 1 / 2) (hBx1 : 1 < x * B) (hBx_sub : x * B < x - xLevel α r s p q κ L 1 t)
    (hshift_psi : psi α r s p q κ L t (x * (1 - B)) ≤ Real.exp (1 / 2) * psi α r s p q κ L t x)
    (hshift_S : (1 / 2) * (1 - Real.log (psi α r s p q κ L t x)) ≤
      1 - Real.log (psi α r s p q κ L t (x * (1 - B)))) :
    ∫ y in Ico (1 : ℝ) (x * B),
      (psiTrunc α r s p q κ L t (x - y) - psiTrunc α r s p q κ L t x) * J y ≤
      (2 * J₀ * (2 * s * ((1 + |Real.log (cL s q L)|) / 2 + 2 * s) ^ α) *
        Real.exp (1 / 2) * (2 : ℝ) ^ α * (if 2 * s = 1 then 1 else |1 - 2 * s|⁻¹)) *
        (Real.log x ^ (α + 1) / x ^ min (2 * s) 1) *
        (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α) := by
  have hJ := isSymmetricLevyKernel_of_isDecayKernelHyp hK
  have hα := h.alpha_pos; have hs := h.s_pos; have hJ₀ := hK.J₀_pos
  set x₁ := xLevel α r s p q κ L 1 t
  have hx₁L : L < x₁ := xLevel_gt_L h one_mem_Ioc_two htStar
  have hxL : L < x := hx₁L.trans_le hx₁; have hx0 : 0 < x := h.L_pos.trans hxL
  have hlogx2 : 2 ≤ Real.log x := h.two_le_log_L.trans (Real.log_le_log h.L_pos hxL.le)
  have hlogx0 : 0 < Real.log x := two_pos.trans_le hlogx2
  set S := 1 - Real.log (psi α r s p q κ L t x)
  have hS_ge1 : 1 ≤ S := by
    simpa [S, Real.log_one] using one_sub_log_psi_ge_of_xLevel_le h one_mem_Ioc_two htStar hx₁
  have hS0 : 0 < S := zero_lt_one.trans_le hS_ge1
  set pref := psi α r s p q κ L t x / S ^ α
  have hpref0 : 0 < pref := div_pos psi_pos_of_xLevel_le (Real.rpow_pos_of_pos hS0 α)
  set M₁ := 2 * s * ((1 + |Real.log (cL s q L)|) / 2 + 2 * s) ^ α
  have hM₁_pos : 0 < M₁ := by dsimp [M₁]; positivity
  have hfrac_B : psi α r s p q κ L t (x * (1 - B)) /
      (1 - Real.log (psi α r s p q κ L t (x * (1 - B)))) ^ α ≤
      Real.exp (1 / 2) * (2 : ℝ) ^ α * pref := by
    have hS_pow : S ^ α / (2 : ℝ) ^ α ≤
        (1 - Real.log (psi α r s p q κ L t (x * (1 - B)))) ^ α := by
      rw [show S ^ α / (2 : ℝ) ^ α = ((1 / 2) * S) ^ α by
        rw [Real.mul_rpow (by norm_num) hS0.le, one_div, Real.inv_rpow zero_le_two, inv_mul_eq_div]]
      exact Real.rpow_le_rpow (by positivity) hshift_S hα.le
    refine (div_le_div₀ (mul_nonneg (Real.exp_nonneg _) psi_pos_of_xLevel_le.le) hshift_psi
      (div_pos (Real.rpow_pos_of_pos hS0 α) (Real.rpow_pos_of_pos zero_lt_two α))
      hS_pow).trans_eq ?_
    dsimp [pref]; have := (Real.rpow_pos_of_pos hS0 α).ne'
    have := (Real.rpow_pos_of_pos zero_lt_two α).ne'; field_simp
  let K4 := 2 * J₀ * M₁ * Real.exp (1 / 2) * (2 : ℝ) ^ α * (Real.log x ^ α / x) * pref
  have hint_rpow : IntegrableOn (fun y : ℝ ↦ K4 * y ^ (-2 * s)) (Ico 1 (x * B)) volume :=
    (((ContinuousOn.rpow_const continuousOn_id fun y hy ↦
      Or.inl (by simp only [id_eq]; linarith [hy.1])).integrableOn_compact
      isCompact_Icc).mono_set Ico_subset_Icc_self).const_mul K4
  have hout_int := hJ.integrableOn_outer_diff x one_pos
    (continuous_psiTrunc_x h htStar).aestronglyMeasurable (psiTrunc_bdd h htStar)
  have hpt : ∀ y ∈ Ico (1 : ℝ) (x * B),
      (psiTrunc α r s p q κ L t (x - y) - psiTrunc α r s p q κ L t x) * J y ≤
        K4 * y ^ (-2 * s) := fun y hy ↦ by
    have hxy_ge : x * (1 - B) ≤ x - y := by linarith [hy.2]
    have hx1B_gt : x₁ < x * (1 - B) := by linarith
    have hxy_ge1 : x₁ ≤ x - y := hx1B_gt.le.trans hxy_ge
    rw [psiTrunc_of_ge hxy_ge1, psiTrunc_of_ge hx₁]
    have hconv := convexOn_sub_shift_le_neg_mul_deriv (convexOn_psi_x h one_mem_Ioc_two htStar)
      hx₁ hxy_ge1 (hasDerivAt_psi_x h one_mem_Ioc_two htStar hxy_ge1).differentiableAt
    have hneg : -deriv (fun z ↦ psi α r s p q κ L t z) (x - y) ≤
        M₁ * (Real.log (x - y) ^ α / (x - y)) *
          (psi α r s p q κ L t (x - y) / (1 - Real.log (psi α r s p q κ L t (x - y))) ^ α) := by
      dsimp [M₁]; linarith [(deriv_psi_x_bounds h one_mem_Ioc_two htStar hxy_ge1).1]
    have hdiv_xy : Real.log (x - y) ^ α / (x - y) ≤ 2 * (Real.log x ^ α / x) :=
      (div_le_div₀ (c := Real.log x ^ α) (d := x / 2) (by positivity) (Real.rpow_le_rpow
        (h.log_L_pos.trans_le (Real.log_le_log h.L_pos (hx₁L.trans_le hxy_ge1).le)).le
        (Real.log_le_log (h.L_pos.trans (hx₁L.trans_le hxy_ge1)) (by linarith [hy.1])) hα.le)
        (by linarith) (by nlinarith [hB_half, hxy_ge])).trans_eq (by ring)
    have hpsi_xy := (div_one_sub_log_rpow_le_Ioc_two hα psi_pos_of_xLevel_le
      ((psi_le_of_xLevel_le h one_mem_Ioc_two htStar hx1B_gt.le).trans one_le_two)
      (antitoneOn_psi_x h one_mem_Ioc_two htStar hx1B_gt.le hxy_ge1 hxy_ge)).trans hfrac_B
    have hS_xy : 0 < 1 - Real.log (psi α r s p q κ L t (x - y)) := zero_lt_one.trans_le <| by
      simpa [Real.log_one] using one_sub_log_psi_ge_of_xLevel_le h one_mem_Ioc_two htStar hxy_ge1
    have hprod_le : M₁ * (Real.log (x - y) ^ α / (x - y)) *
        (psi α r s p q κ L t (x - y) / (1 - Real.log (psi α r s p q κ L t (x - y))) ^ α) ≤
        2 * M₁ * Real.exp (1 / 2) * (2 : ℝ) ^ α * (Real.log x ^ α / x) * pref := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left hdiv_xy hM₁_pos.le) hpsi_xy
        (div_nonneg psi_pos_of_xLevel_le.le (Real.rpow_nonneg hS_xy.le α)) (by positivity)
      linarith
    have hy0 : 0 < y := by linarith [hy.1]
    have hJy : y * J y ≤ J₀ * y ^ (-2 * s) :=
      (mul_le_mul_of_nonneg_left (hK.le_mul_Z hy.1) hy0.le).trans_eq <| by
        rw [show -(2 * s + 1) = -2 * s + (-1) by ring, Real.rpow_add hy0, Real.rpow_neg_one]
        field_simp
    calc _ ≤ (y * (2 * M₁ * Real.exp (1 / 2) * (2 : ℝ) ^ α * (Real.log x ^ α / x) * pref)) * J y :=
          mul_le_mul_of_nonneg_right ((hconv.trans_eq (by ring)).trans
            (mul_le_mul_of_nonneg_left (hneg.trans hprod_le) hy0.le)) (hJ.nonneg y)
      _ = (2 * M₁ * Real.exp (1 / 2) * (2 : ℝ) ^ α * (Real.log x ^ α / x) * pref) * (y * J y) := by
          ring
      _ ≤ K4 * y ^ (-2 * s) :=
          (mul_le_mul_of_nonneg_left hJy (by positivity)).trans_eq (by dsimp [K4]; ring)
  have hint_bd := setIntegral_mono_on
    (hout_int.mono_set fun y (hy : y ∈ Ico (1 : ℝ) (x * B)) ↦ le_trans hy.1 (le_abs_self _))
    hint_rpow measurableSet_Ico hpt
  rw [integral_const_mul] at hint_bd
  calc _ ≤ (2 * J₀ * M₁ * Real.exp (1 / 2) * (2 : ℝ) ^ α * pref) *
        ((Real.log x ^ α / x) * ∫ y in Ico (1 : ℝ) (x * B), y ^ (-2 * s)) := by
        dsimp [K4] at hint_bd; linarith
    _ ≤ _ := (mul_le_mul_of_nonneg_left (integral_Ico_rpow_neg_two_mul_le hs hBx1.le
        (by nlinarith) (by linarith)) (by positivity)).trans_eq (by ring)

end Papers.arxiv_2412_06505.ExpUpper
end
