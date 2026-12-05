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
public import Papers.arxiv_2412_06505.AlgLowerODE
public import Papers.arxiv_2412_06505.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Algebraic-Acceleration Lower-Bound Dispersal Estimates

This module formalizes the three-zone nonlocal dispersal estimates for `subsolV` in Section 3.2.2
(Proposition `\ref{aplbed}`) and the general-kernel tail nonnegativity estimate used for Theorem
`\ref{net}` in Bouin, Coville, and Zhang (`arXiv:2412.06505v1`).

## Main declarations

All declarations live in `Papers.«arxiv-2412.06505».AlgLower`:

- `isSymmetricLevyKernel_of_decayKernelHyp`: bridges `IsDecayKernelHyp` to
  `NonlocalPropagation.IsSymmetricLevyKernel`.
- `c2Const`, `c4Const`, `eps0`, `epsLower`: dispersal constants and cutoff thresholds (with `K = 0`
  guarded).
- `nonlocalPVOp_subsolV_ge_of_gt_one`, `dispersal_subsolV_zone1`, `dispersal_subsolV_zone2`,
  `dispersal_subsolV_zone3`, `dispersal_subsolV_bounds`: Proposition `\ref{aplbed}`.
- `nonlocalPVOp_subsolV_nonneg_tail`: tail nonnegativity of `nonlocalPVOp J (subsolV α β ρ ε t)`
  on `x > xLevel α β ρ (ε / 18) t` for arbitrary `IsDecayKernelHyp` kernels.

## Source correspondence

- Section 3.2.2 (Proposition `\ref{aplbed}`, `\eqref{allbl1}`--`\eqref{allbl3}`):
  `c2Const`, `c4Const`, `dispersal_subsolV_zone1`, `dispersal_subsolV_zone2`,
  `dispersal_subsolV_zone3`, `dispersal_subsolV_bounds`.
- Theorem `\ref{net}` dispersal tail positivity: `nonlocalPVOp_subsolV_nonneg_tail`.
-/

public section

noncomputable section

open Filter MeasureTheory NonlocalPropagation Set Topology
open Papers.arxiv_2412_06505

namespace Papers.arxiv_2412_06505.AlgLower

/-! ### Kernel bridge and dispersal constants -/

/-- Every dispersal kernel satisfying `IsDecayKernelHyp` is a symmetric nonnegative Lévy kernel. -/
theorem isSymmetricLevyKernel_of_decayKernelHyp {J Z : ℝ → ℝ} {J₀ J₁ R₀ : ℝ}
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀) : IsSymmetricLevyKernel J :=
  isSymmetricLevyKernel_iff.mpr
    ⟨hK.measurable_J, hK.nonneg_J, hK.symm_J, hK.integrableOn_sq_Icc, hK.integrableOn_outer⟩

/-- Second-moment dispersal constant `C₂ = 6 (J₁ + J₀ ∫₁^∞ z² exp(-z^β) dz)` from
Proposition `\ref{aplbed}`. -/
def c2Const (β J₀ J₁ : ℝ) : ℝ :=
  6 * (J₁ + J₀ * ∫ z in Set.Ioi (1 : ℝ), z ^ 2 * Real.exp (-z ^ β))

theorem c2Const_def (β J₀ J₁ : ℝ) :
    c2Const β J₀ J₁ = 6 * (J₁ + J₀ * ∫ z in Set.Ioi (1 : ℝ), z ^ 2 * Real.exp (-z ^ β)) := by
  unfold c2Const; rfl

theorem c2Const_pos {β J₀ J₁ : ℝ} (hJ₀ : 0 < J₀) (hJ₁ : 0 < J₁) : 0 < c2Const β J₀ J₁ := by
  rw [c2Const_def]
  have hint : 0 ≤ ∫ z in Set.Ioi (1 : ℝ), z ^ 2 * Real.exp (-z ^ β) :=
    setIntegral_nonneg measurableSet_Ioi fun z _ ↦ mul_nonneg (sq_nonneg z) (Real.exp_nonneg _)
  nlinarith

/-- First-moment tail constant `C₄ = ∫₁^∞ z J(z) dz` from Proposition `\ref{aplbed}`. -/
def c4Const (J : ℝ → ℝ) : ℝ :=
  ∫ z in Set.Ioi (1 : ℝ), z * J z

theorem c4Const_def (J : ℝ → ℝ) : c4Const J = ∫ z in Set.Ioi (1 : ℝ), z * J z := by
  unfold c4Const; rfl

theorem c4Const_nonneg {J : ℝ → ℝ} (hJ : ∀ y, 0 ≤ J y) : 0 ≤ c4Const J := by
  rw [c4Const_def]
  exact setIntegral_nonneg measurableSet_Ioi fun z hz ↦
    mul_nonneg (zero_le_one.trans (le_of_lt hz)) (hJ z)

/-- Standing cutoff threshold `ε₀ = min(e⁻¹, ξ₀)` from Section 3.2.1. -/
def eps0 (ξ₀ : ℝ) : ℝ := min (Real.exp (-1)) ξ₀

theorem eps0_def (ξ₀ : ℝ) : eps0 ξ₀ = min (Real.exp (-1)) ξ₀ := by
  unfold eps0; rfl

theorem eps0_pos {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) : 0 < eps0 ξ₀ := by
  rw [eps0_def]; exact lt_min (Real.exp_pos _) hξ₀

theorem eps0_lt_one (ξ₀ : ℝ) : eps0 ξ₀ < 1 := by
  rw [eps0_def]
  exact (min_le_left _ _).trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))

/-- Lower-bound subsolution cutoff threshold guarding the `K = 0` case:
`eps0 ξ₀` when `K = 0`, and `min (1 / (2 * K)) (eps0 ξ₀)` otherwise. -/
def epsLower (K ξ₀ : ℝ) : ℝ :=
  if K = 0 then eps0 ξ₀ else min (1 / (2 * K)) (eps0 ξ₀)

theorem epsLower_def (K ξ₀ : ℝ) :
    epsLower K ξ₀ = if K = 0 then eps0 ξ₀ else min (1 / (2 * K)) (eps0 ξ₀) := by
  unfold epsLower; rfl

theorem epsLower_of_pos {K ξ₀ : ℝ} (hK : 0 < K) :
    epsLower K ξ₀ = min (1 / (2 * K)) (eps0 ξ₀) := by
  rw [epsLower_def, ite_eq_right_iff.mpr fun h ↦ absurd h hK.ne']

theorem epsLower_pos {K ξ₀ : ℝ} (hK : 0 ≤ K) (hξ₀ : 0 < ξ₀) : 0 < epsLower K ξ₀ := by
  rw [epsLower_def]; split_ifs with h0
  · exact eps0_pos hξ₀
  · exact lt_min (one_div_pos.mpr (mul_pos zero_lt_two (lt_of_le_of_ne hK (Ne.symm h0))))
      (eps0_pos hξ₀)

theorem epsLower_le_eps0 {K ξ₀ : ℝ} : epsLower K ξ₀ ≤ eps0 ξ₀ := by
  rw [epsLower_def]; split_ifs
  · exact le_rfl
  · exact min_le_right _ _

theorem mul_le_half_of_le_epsLower {K ξ₀ ε : ℝ} (hK : 0 ≤ K) (hε : ε ≤ epsLower K ξ₀) :
    K * ε ≤ 1 / 2 := by
  rw [epsLower_def] at hε; split_ifs at hε with h0
  · subst h0; norm_num
  · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm h0)
    have h1 : ε ≤ 1 / (2 * K) := hε.trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 hKpos.le
    calc
      K * ε ≤ K * (1 / (2 * K)) := h2
      _ = 1 / 2 := by field_simp [hKpos.ne']

/-! ### `subsolV` regularity and calculus extensions to `ε ∈ (0, 1)` -/

private lemma xLevel_one_lt_xLevel_ioo {α β ρ Λ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hΛ : Λ ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    xLevel α β ρ 1 t < xLevel α β ρ Λ t :=
  strictAntiOn_xLevel_level hα hβ hρ ht ⟨hΛ.1, hΛ.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hΛ.2

/-- Upper bound `w(t, x) ≤ ε` on `[x_ε(t), ∞)` for any `ε ∈ (0, 1)`. -/
theorem w_le_eps_of_lt_one {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 1) (ht : 0 ≤ t) (hx : xLevel α β ρ ε t ≤ x) :
    w α β ρ t x ≤ ε :=
  ((strictAntiOn_w_x hα hβ hρ hε ht).antitoneOn le_rfl hx hx).trans_eq
    (w_xLevel hα hβ hρ hε.1 hε.2.le ht)

private lemma subsolV_xLevel_ioo {α β ρ ε t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    subsolV α β ρ ε t (xLevel α β ρ ε t) = ε := by
  rw [subsolV_of_le le_rfl, w_xLevel hα hβ hρ hε.1 hε.2.le ht, gEps_self hε.1.ne']

/-- Range bound `subsolV α β ρ ε t x ∈ (0, ε]` for any `ε ∈ (0, 1)`. -/
theorem subsolV_mem_Ioc_of_lt_one {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    subsolV α β ρ ε t x ∈ Set.Ioc 0 ε := by
  by_cases hx : x < xLevel α β ρ ε t
  · rw [subsolV_of_lt hx]; exact ⟨hε.1, le_rfl⟩
  · have hw_le := w_le_eps_of_lt_one hα hβ hρ hε ht (not_lt.mp hx)
    rw [subsolV_of_le (not_lt.mp hx)]
    exact ⟨gEps_pos hε.1 (w_pos α β ρ t x) hw_le, gEps_le_self hε.1 hw_le⟩

/-- Spatial antitonicity of `subsolV α β ρ ε t` for any `ε ∈ (0, 1)`. -/
theorem antitone_subsolV_x_of_lt_one {α β ρ ε t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    Antitone (subsolV α β ρ ε t) := fun x₁ x₂ h12 ↦ by
  by_cases hx₂ : x₂ < xLevel α β ρ ε t
  · rw [subsolV_of_lt (lt_of_le_of_lt h12 hx₂), subsolV_of_lt hx₂]
  · by_cases hx₁ : x₁ < xLevel α β ρ ε t
    · rw [subsolV_of_lt hx₁]; exact (subsolV_mem_Ioc_of_lt_one hα hβ hρ hε ht).2
    · rw [subsolV_of_le (not_lt.mp hx₁), subsolV_of_le (not_lt.mp hx₂)]
      exact (strictMono_gEps hε.1).monotone
        ((strictAntiOn_w_x hα hβ hρ hε ht).antitoneOn (not_lt.mp hx₁) (not_lt.mp hx₂) h12)

/-- Lower comparison `w(t, x) ≤ subsolV α β ρ ε t x` on `[x_ε(t), ∞)` for `ε ∈ (0, 1)`. -/
theorem w_le_subsolV_of_lt_one {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 1) (ht : 0 ≤ t) (hx : xLevel α β ρ ε t ≤ x) :
    w α β ρ t x ≤ subsolV α β ρ ε t x := by
  rw [subsolV_of_le hx]
  exact le_gEps hε.1 (w_pos α β ρ t x).le (w_le_eps_of_lt_one hα hβ hρ hε ht hx)

/-- Upper comparison `subsolV α β ρ ε t x ≤ 3 w(t, x)` on `[x_ε(t), ∞)` for `ε ∈ (0, 1)`. -/
theorem subsolV_le_three_mul_w_of_lt_one {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 1) (ht : 0 ≤ t) (hx : xLevel α β ρ ε t ≤ x) :
    subsolV α β ρ ε t x ≤ 3 * w α β ρ t x := by
  rw [subsolV_of_le hx]
  exact gEps_le_three_mul hε.1 (w_le_eps_of_lt_one hα hβ hρ hε ht hx)

private lemma hasDerivAt_subsolV_t_ioo {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 1) (ht : 0 < t) :
    HasDerivAt (fun s ↦ subsolV α β ρ ε s x)
      (if x < xLevel α β ρ ε t then 0
       else 3 * ρ * (1 - w α β ρ t x / ε) ^ 2 * w α β ρ t x /
         (1 - Real.log (w α β ρ t x)) ^ α) t := by
  rcases lt_trichotomy x (xLevel α β ρ ε t) with hx_lt | rfl | hx_gt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx_lt h]
    refine (hasDerivAt_const t ε).congr_of_eventuallyEq ?_
    filter_upwards [(tendsto_order.mp (continuousAt_xLevel_t hα hρ hε ht.le β).tendsto).1 x hx_lt]
      with s hs
    exact subsolV_of_lt hs
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
      w_xLevel hα hβ hρ hε.1 hε.2.le ht.le, div_self hε.1.ne',
      show 3 * ρ * (1 - 1) ^ 2 * ε / (1 - Real.log ε) ^ α = 0 by ring]
    have hx1_lt := xLevel_one_lt_xLevel_ioo hα hβ hρ hε ht.le
    have hd_gw : HasDerivAt (fun s ↦ gEps ε (w α β ρ s (xLevel α β ρ ε t))) 0 t := by
      refine ((hasDerivAt_gEps hε.1.ne' _).comp t
        (hasDerivAt_w_t hα hβ hρ ht.le hx1_lt)).congr_deriv ?_
      rw [w_xLevel hα hβ hρ hε.1 hε.2.le ht.le, div_self hε.1.ne']; ring
    have h_left : HasDerivWithinAt (fun s ↦ subsolV α β ρ ε s (xLevel α β ρ ε t))
        0 (Set.Ioc 0 t) t :=
      hd_gw.hasDerivWithinAt.congr
        (fun s hs ↦ subsolV_of_le
          ((strictMonoOn_xLevel_t hα hβ hρ hε.1 hε.2.le).monotoneOn hs.1.le ht.le hs.2))
        (by rw [subsolV_xLevel_ioo hα hβ hρ hε ht.le, w_xLevel hα hβ hρ hε.1 hε.2.le ht.le,
              gEps_self hε.1.ne'])
    have h_oi : HasDerivWithinAt (fun s ↦ subsolV α β ρ ε s (xLevel α β ρ ε t))
        0 (Set.Ioi t) t :=
      (hasDerivAt_const t ε).hasDerivWithinAt.congr
        (fun s hs ↦ subsolV_of_lt
          (strictMonoOn_xLevel_t hα hβ hρ hε.1 hε.2.le ht.le (ht.trans hs).le hs))
        (subsolV_xLevel_ioo hα hβ hρ hε ht.le)
    refine (h_left.union h_oi.Ici_of_Ioi).hasDerivAt
      (Filter.mem_of_superset (Ioi_mem_nhds ht) fun s hs ↦
        (le_or_gt s t).imp (fun hst ↦ ⟨hs, hst⟩) le_of_lt)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx_gt.le)]
    have hx1_lt := lt_trans (xLevel_one_lt_xLevel_ioo hα hβ hρ hε ht.le) hx_gt
    have hgw : HasDerivAt (fun s ↦ gEps ε (w α β ρ s x))
        (3 * ρ * (1 - w α β ρ t x / ε) ^ 2 * w α β ρ t x /
          (1 - Real.log (w α β ρ t x)) ^ α) t := by
      refine ((hasDerivAt_gEps hε.1.ne' _).comp t
        (hasDerivAt_w_t hα hβ hρ ht.le hx1_lt)).congr_deriv ?_; ring
    refine hgw.congr_of_eventuallyEq ?_
    filter_upwards [(tendsto_order.mp (continuousAt_xLevel_t hα hρ hε ht.le β).tendsto).2 x hx_gt]
      with s hs
    exact subsolV_of_le hs.le

/-- Zero time derivative of `subsolV` on `x < x_ε(t)` for any `ε ∈ (0, 1)`. -/
theorem deriv_subsolV_t_of_lt_of_lt_one {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 1) (ht : 0 < t) (hx : x < xLevel α β ρ ε t) :
    deriv (fun s ↦ subsolV α β ρ ε s x) t = 0 := by
  rw [(hasDerivAt_subsolV_t_ioo hα hβ hρ hε ht).deriv, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Upper bound on `∂_t (subsolV)` on `x ≥ x_ε(t)` for any `ε ∈ (0, 1)`. -/
theorem deriv_subsolV_t_le_of_lt_one {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 1) (ht : 0 < t) (hx : xLevel α β ρ ε t ≤ x) :
    deriv (fun s ↦ subsolV α β ρ ε s x) t ≤
      3 * ρ * w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α := by
  rw [(hasDerivAt_subsolV_t_ioo hα hβ hρ hε ht).deriv,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]
  have hw_pos := w_pos α β ρ t x
  have hw_le := w_le_eps_of_lt_one hα hβ hρ hε ht.le hx
  have h1_sub_le : (1 - w α β ρ t x / ε) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ 1 - w α β ρ t x / ε := sub_nonneg.mpr ((div_le_one hε.1).mpr hw_le)
    have h1 : 0 ≤ w α β ρ t x / ε := div_nonneg hw_pos.le hε.1.le
    nlinarith
  have hx1_lt := lt_of_lt_of_le (xLevel_one_lt_xLevel_ioo hα hβ hρ hε ht.le) hx
  have hLw_pos : 0 < (1 - Real.log (w α β ρ t x)) ^ α :=
    Real.rpow_pos_of_pos (lt_trans zero_lt_one (one_lt_one_sub_log_w hα hβ hρ ht.le hx1_lt)) α
  rw [show 3 * ρ * (1 - w α β ρ t x / ε) ^ 2 * w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α =
      (1 - w α β ρ t x / ε) ^ 2 * (3 * ρ * w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) by ring]
  exact (mul_le_mul_of_nonneg_right h1_sub_le (by positivity)).trans_eq (one_mul _)

private lemma hasDerivAt_subsolV_x_ioo {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    HasDerivAt (subsolV α β ρ ε t)
      (if x < xLevel α β ρ ε t then 0
       else 3 * (1 - w α β ρ t x / ε) ^ 2 * deriv (w α β ρ t) x) x := by
  rcases lt_trichotomy x (xLevel α β ρ ε t) with hx_lt | rfl | hx_gt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx_lt h]
    refine (hasDerivAt_const x ε).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx_lt] with y hy; exact subsolV_of_lt hy
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
      w_xLevel hα hβ hρ hε.1 hε.2.le ht, div_self hε.1.ne',
      show 3 * (1 - 1) ^ 2 * deriv (w α β ρ t) (xLevel α β ρ ε t) = 0 by ring]
    have hx1_lt := xLevel_one_lt_xLevel_ioo hα hβ hρ hε ht
    have h_io : HasDerivWithinAt (subsolV α β ρ ε t) 0
        (Set.Iio (xLevel α β ρ ε t)) (xLevel α β ρ ε t) :=
      (hasDerivAt_const (xLevel α β ρ ε t) ε).hasDerivWithinAt.congr
        (fun _ hy ↦ subsolV_of_lt hy) (subsolV_xLevel_ioo hα hβ hρ hε ht)
    have hgw : HasDerivAt (fun y ↦ gEps ε (w α β ρ t y)) 0 (xLevel α β ρ ε t) := by
      refine ((hasDerivAt_gEps hε.1.ne' _).comp _
        (hasDerivAt_w_x hα hβ hρ ht hx1_lt)).congr_deriv ?_
      rw [w_xLevel hα hβ hρ hε.1 hε.2.le ht, div_self hε.1.ne']; ring
    have h_right : HasDerivWithinAt (subsolV α β ρ ε t) 0
        (Set.Ici (xLevel α β ρ ε t)) (xLevel α β ρ ε t) :=
      hgw.hasDerivWithinAt.congr (fun _ hy ↦ subsolV_of_le hy)
        (by rw [subsolV_xLevel_ioo hα hβ hρ hε ht, w_xLevel hα hβ hρ hε.1 hε.2.le ht,
              gEps_self hε.1.ne'])
    refine (h_io.Iic_of_Iio.union h_right).hasDerivAt ?_
    rw [Set.Iic_union_Ici]; exact Filter.univ_mem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx_gt.le)]
    have hx1_lt := lt_trans (xLevel_one_lt_xLevel_ioo hα hβ hρ hε ht) hx_gt
    have hgw := (hasDerivAt_gEps hε.1.ne' (w α β ρ t x)).comp x
      (hasDerivAt_w_x hα hβ hρ ht hx1_lt)
    have h_ev : subsolV α β ρ ε t =ᶠ[nhds x] fun y ↦ gEps ε (w α β ρ t y) := by
      filter_upwards [lt_mem_nhds hx_gt] with y hy; exact subsolV_of_le hy.le
    refine (hgw.congr_of_eventuallyEq h_ev).congr_deriv ?_
    rw [deriv_w_x hα hβ hρ ht hx1_lt]

/-- Spatial derivative lower bound for `subsolV` on `x ≥ x_ε(t)` for any `ε ∈ (0, 1)`. -/
theorem deriv_subsolV_x_ge_of_lt_one {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 1) (ht : 0 ≤ t) (hx : xLevel α β ρ ε t ≤ x) :
    -3 * (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) *
        (1 + x ^ β) ^ α * (β * x ^ (β - 1)) ≤
      deriv (subsolV α β ρ ε t) x := by
  have hx1_lt := lt_of_lt_of_le (xLevel_one_lt_xLevel_ioo hα hβ hρ hε ht) hx
  rw [(hasDerivAt_subsolV_x_ioo hα hβ hρ hε ht).deriv,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx), deriv_w_x hα hβ hρ ht hx1_lt]
  have hw_pos := w_pos α β ρ t x
  have hw_le := w_le_eps_of_lt_one hα hβ hρ hε ht hx
  have h1_sub_le : (1 - w α β ρ t x / ε) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ 1 - w α β ρ t x / ε := sub_nonneg.mpr ((div_le_one hε.1).mpr hw_le)
    have h1 : 0 ≤ w α β ρ t x / ε := div_nonneg hw_pos.le hε.1.le
    nlinarith
  have hx_pos : 0 < x := pos_of_xLevel_le hα hρ hε ht hx
  have hLw_pos : 0 < (1 - Real.log (w α β ρ t x)) ^ α :=
    Real.rpow_pos_of_pos (lt_trans zero_lt_one (one_lt_one_sub_log_w hα hβ hρ ht hx1_lt)) α
  have hmul := mul_le_mul_of_nonneg_right h1_sub_le
    (show 0 ≤ 3 * (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) *
      (1 + x ^ β) ^ α * (β * x ^ (β - 1)) by positivity)
  have hrew : 3 * (1 - w α β ρ t x / ε) ^ 2 *
      (-w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α * (β * x ^ (β - 1)) * (1 + x ^ β) ^ α) =
      -((1 - w α β ρ t x / ε) ^ 2 *
        (3 * (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) *
          (1 + x ^ β) ^ α * (β * x ^ (β - 1)))) := by ring
  rw [hrew]; linarith

private lemma hasDerivAt_deriv_subsolV_x_ioo {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hρ : 0 < ρ) (hε : ε ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    HasDerivAt (deriv (subsolV α β ρ ε t))
      (if x < xLevel α β ρ ε t then 0
       else 3 * (1 - w α β ρ t x / ε) *
         (-(2 / ε) * (deriv (w α β ρ t) x) ^ 2 +
           (1 - w α β ρ t x / ε) * deriv (deriv (w α β ρ t)) x)) x := by
  have h_deriv_eq : ∀ y, deriv (subsolV α β ρ ε t) y =
      if y < xLevel α β ρ ε t then 0
      else 3 * (1 - w α β ρ t y / ε) ^ 2 * deriv (w α β ρ t) y :=
    fun _ ↦ (hasDerivAt_subsolV_x_ioo hα hβ hρ hε ht).deriv
  rcases lt_trichotomy x (xLevel α β ρ ε t) with hx_lt | rfl | hx_gt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx_lt h]
    refine (hasDerivAt_const x 0).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx_lt] with y hy
    have hy' : y < xLevel α β ρ ε t := hy
    rw [h_deriv_eq, ite_eq_left_iff.mpr fun h ↦ absurd hy' h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
      w_xLevel hα hβ hρ hε.1 hε.2.le ht, div_self hε.1.ne']
    simp only [sub_self, mul_zero, zero_mul, add_zero]
    have hx1_lt := xLevel_one_lt_xLevel_ioo hα hβ hρ hε ht
    have hv'_at : deriv (subsolV α β ρ ε t) (xLevel α β ρ ε t) = 0 := by
      rw [h_deriv_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
        w_xLevel hα hβ hρ hε.1 hε.2.le ht, div_self hε.1.ne']
      ring
    have h_io : HasDerivWithinAt (deriv (subsolV α β ρ ε t)) 0
        (Set.Iio (xLevel α β ρ ε t)) (xLevel α β ρ ε t) :=
      (hasDerivAt_const (xLevel α β ρ ε t) 0).hasDerivWithinAt.congr
        (fun y hy ↦ by
          have hy' : y < xLevel α β ρ ε t := hy
          rw [h_deriv_eq, ite_eq_left_iff.mpr fun h ↦ absurd hy' h]) hv'_at
    have hd_g'_eq : HasDerivAt (fun y ↦ 3 * (1 - w α β ρ t y / ε) ^ 2)
        (-(6 / ε) * (1 - w α β ρ t (xLevel α β ρ ε t) / ε) *
          deriv (w α β ρ t) (xLevel α β ρ ε t)) (xLevel α β ρ ε t) :=
      (((hasDerivAt_gEps_deriv hε.1.ne' _).comp (xLevel α β ρ ε t)
        (hasDerivAt_w_x hα hβ hρ ht hx1_lt)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ (deriv_gEps hε.1.ne' _).symm)).congr_deriv
        (by rw [deriv_w_x hα hβ hρ ht hx1_lt])
    have hd_prod : HasDerivAt
        (fun y ↦ 3 * (1 - w α β ρ t y / ε) ^ 2 * deriv (w α β ρ t) y) 0
        (xLevel α β ρ ε t) := by
      refine (HasDerivAt.fun_mul hd_g'_eq
        (hasDerivAt_deriv_w_x hα hβ hρ ht hx1_lt)).congr_deriv ?_
      rw [w_xLevel hα hβ hρ hε.1 hε.2.le ht, div_self hε.1.ne']; simp
    have h_right : HasDerivWithinAt (deriv (subsolV α β ρ ε t)) 0
        (Set.Ici (xLevel α β ρ ε t)) (xLevel α β ρ ε t) :=
      hd_prod.hasDerivWithinAt.congr
        (fun y hy ↦ by
          have hy' : xLevel α β ρ ε t ≤ y := hy
          rw [h_deriv_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy')])
        (by rw [hv'_at, w_xLevel hα hβ hρ hε.1 hε.2.le ht, div_self hε.1.ne']; ring)
    refine (h_io.Iic_of_Iio.union h_right).hasDerivAt ?_
    rw [Set.Iic_union_Ici]; exact Filter.univ_mem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx_gt.le)]
    have hx1_lt := lt_trans (xLevel_one_lt_xLevel_ioo hα hβ hρ hε ht) hx_gt
    have hd_g'_eq : HasDerivAt (fun y ↦ 3 * (1 - w α β ρ t y / ε) ^ 2)
        (-(6 / ε) * (1 - w α β ρ t x / ε) * deriv (w α β ρ t) x) x :=
      (((hasDerivAt_gEps_deriv hε.1.ne' _).comp x
        (hasDerivAt_w_x hα hβ hρ ht hx1_lt)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ (deriv_gEps hε.1.ne' _).symm)).congr_deriv
        (by rw [deriv_w_x hα hβ hρ ht hx1_lt])
    have hd_prod := HasDerivAt.fun_mul hd_g'_eq (hasDerivAt_deriv_w_x hα hβ hρ ht hx1_lt)
    have h_ev : deriv (subsolV α β ρ ε t) =ᶠ[nhds x]
        fun y ↦ 3 * (1 - w α β ρ t y / ε) ^ 2 * deriv (w α β ρ t) y := by
      filter_upwards [lt_mem_nhds hx_gt] with y hy
      have hy' : xLevel α β ρ ε t < y := hy
      rw [h_deriv_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy'.le)]
    refine (hd_prod.congr_of_eventuallyEq h_ev).congr_deriv ?_
    rw [← deriv_deriv_w_x hα hβ hρ ht hx1_lt]; ring

/-- Global `C²` spatial regularity of `subsolV α β ρ ε t` for any `ε ∈ (0, 1)`. -/
theorem contDiff_subsolV_x_of_lt_one {α β ρ ε t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    ContDiff ℝ 2 (subsolV α β ρ ε t) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun _ ↦ (hasDerivAt_subsolV_x_ioo hα hβ hρ hε ht).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun _ ↦ (hasDerivAt_deriv_subsolV_x_ioo hα hβ hρ hε ht).differentiableAt, ?_⟩
  have h_eq : deriv (deriv (subsolV α β ρ ε t)) = fun x ↦
      if x ≤ xLevel α β ρ ε t then (0 : ℝ)
      else 3 * (1 - w α β ρ t x / ε) *
        (-(2 / ε) * (deriv (w α β ρ t) x) ^ 2 +
          (1 - w α β ρ t x / ε) * deriv (deriv (w α β ρ t)) x) := funext fun x ↦ by
    rw [(hasDerivAt_deriv_subsolV_x_ioo hα hβ hρ hε ht).deriv]
    rcases lt_trichotomy x (xLevel α β ρ ε t) with hx_lt | rfl | hx_gt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx_lt h,
        ite_eq_left_iff.mpr fun h ↦ absurd hx_lt.le h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
        ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
        w_xLevel hα hβ hρ hε.1 hε.2.le ht, div_self hε.1.ne']
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx_gt.le),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx_gt)]
  rw [h_eq]
  refine continuous_if_le continuous_id continuous_const continuousOn_const ?_ fun x hx ↦ ?_
  · set S := Set.Ioi (xLevel α β ρ 1 t)
    have hcw2 : ContDiffOn ℝ 2 (w α β ρ t) S := contDiffOn_w_x_Ioi hα hβ hρ ht 2
    have hcdw1 : ContDiffOn ℝ 1 (deriv (w α β ρ t)) S :=
      hcw2.deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hcddw : ContinuousOn (deriv (deriv (w α β ρ t))) S :=
      hcdw1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
    have h1 : ContinuousOn (fun x ↦ 1 - w α β ρ t x / ε) S :=
      continuousOn_const.sub (hcw2.continuousOn.div_const ε)
    refine ((continuousOn_const.mul h1).mul
      ((continuousOn_const.mul (hcdw1.continuousOn.pow 2)).add (h1.mul hcddw))).mono ?_
    exact fun x hx ↦ lt_of_lt_of_le (xLevel_one_lt_xLevel_ioo hα hβ hρ hε ht) hx
  · subst hx; rw [w_xLevel hα hβ hρ hε.1 hε.2.le ht, div_self hε.1.ne']; ring

private lemma deriv_deriv_subsolV_x_ge_global_ioo {α β ρ ε t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβα : β < 1 / (α + 1)) (hρ : 0 < ρ) (hε : ε ∈ Set.Ioo 0 1) (ht : 0 ≤ t) (z : ℝ) :
    -(6 / ε) * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 ≤
      deriv (deriv (subsolV α β ρ ε t)) z := by
  rw [(hasDerivAt_deriv_subsolV_x_ioo hα hβ hρ hε ht).deriv]
  by_cases hz : z < xLevel α β ρ ε t
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h]
    have hpos : 0 ≤ (6 / ε) * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 := by
      have := hε.1; positivity
    linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz]
    have hz_ge : xLevel α β ρ ε t ≤ z := not_lt.mp hz
    have hw_pos := w_pos α β ρ t z
    have hw_le := w_le_eps_of_lt_one hα hβ hρ hε ht hz_ge
    have h1_nonneg : 0 ≤ 1 - w α β ρ t z / ε := sub_nonneg.mpr ((div_le_one hε.1).mpr hw_le)
    have hx1_lt_xε := xLevel_one_lt_xLevel_ioo hα hβ hρ hε ht
    have hx1_lt := lt_of_lt_of_le hx1_lt_xε hz_ge
    have hddw_nonneg := deriv_deriv_w_x_nonneg hα hβ hβα hρ ht hx1_lt
    have h_step1 : -(6 / ε) * (deriv (w α β ρ t) z) ^ 2 ≤
        3 * (1 - w α β ρ t z / ε) *
          (-(2 / ε) * (deriv (w α β ρ t) z) ^ 2 +
            (1 - w α β ρ t z / ε) * deriv (deriv (w α β ρ t)) z) := by
      have h_drop : 3 * (1 - w α β ρ t z / ε) * (-(2 / ε) * (deriv (w α β ρ t) z) ^ 2) ≤
          3 * (1 - w α β ρ t z / ε) *
            (-(2 / ε) * (deriv (w α β ρ t) z) ^ 2 +
              (1 - w α β ρ t z / ε) * deriv (deriv (w α β ρ t)) z) :=
        mul_le_mul_of_nonneg_left (by linarith [mul_nonneg h1_nonneg hddw_nonneg]) (by positivity)
      have h_eq : 3 * (1 - w α β ρ t z / ε) * (-(2 / ε) * (deriv (w α β ρ t) z) ^ 2) -
          (-(6 / ε) * (deriv (w α β ρ t) z) ^ 2) =
            (6 * w α β ρ t z / ε ^ 2) * (deriv (w α β ρ t) z) ^ 2 := by
        have hε_ne : ε ≠ 0 := hε.1.ne'; field_simp; ring
      have h_pos : 0 ≤ (6 * w α β ρ t z / ε ^ 2) * (deriv (w α β ρ t) z) ^ 2 := by
        have := hε.1; positivity
      linarith
    have hcdw1 : ContDiffOn ℝ 1 (deriv (w α β ρ t)) (Set.Ioi (xLevel α β ρ 1 t)) :=
      (contDiffOn_w_x_Ioi hα hβ hρ ht 2).deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hdw_mono : MonotoneOn (deriv (w α β ρ t)) (Set.Ioi (xLevel α β ρ 1 t)) :=
      monotoneOn_of_deriv_nonneg (convex_Ioi _) hcdw1.continuousOn
        (fun y hy ↦ by
          rw [interior_Ioi] at hy
          exact (hasDerivAt_deriv_w_x hα hβ hρ ht hy).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ by
          rw [interior_Ioi] at hy
          exact deriv_deriv_w_x_nonneg hα hβ hβα hρ ht hy)
    have hdw_le : deriv (w α β ρ t) (xLevel α β ρ ε t) ≤ deriv (w α β ρ t) z :=
      hdw_mono hx1_lt_xε hx1_lt hz_ge
    have hdw_neg : deriv (w α β ρ t) z < 0 := deriv_w_x_neg hα hβ hρ ht hx1_lt
    have hsq_le : (deriv (w α β ρ t) z) ^ 2 ≤ (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 := by
      nlinarith
    have h_step0 : -(6 / ε) * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 ≤
        -(6 / ε) * (deriv (w α β ρ t) z) ^ 2 := by
      have h6 : 0 ≤ 6 / ε := by have := hε.1; positivity
      nlinarith
    exact h_step0.trans h_step1

/-- Tail convexity of `subsolV α β ρ ε t` on `[x_{ε/3}(t), ∞)` for any `ε ∈ (0, 1)`. -/
theorem convexOn_subsolV_x_of_lt_one {α β ρ ε t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβα : β < 1 / (α + 1)) (hρ : 0 < ρ) (hε : ε ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    ConvexOn ℝ (Set.Ici (xLevel α β ρ (ε / 3) t)) (subsolV α β ρ ε t) := by
  have hc2 := contDiff_subsolV_x_of_lt_one hα hβ hρ hε ht
  refine convexOn_of_deriv2_nonneg (convex_Ici _) hc2.continuous.continuousOn
    (fun _ _ ↦ (hasDerivAt_subsolV_x_ioo hα hβ hρ hε ht).differentiableAt.differentiableWithinAt)
    (fun _ _ ↦
      (hasDerivAt_deriv_subsolV_x_ioo hα hβ hρ hε ht).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ici]; intro x hx
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  have hε3_ioo : ε / 3 ∈ Set.Ioo 0 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hxε_lt_xε3 := strictAntiOn_xLevel_level hα hβ hρ ht ⟨hε3_ioo.1, hε3_ioo.2.le⟩
    ⟨hε.1, hε.2.le⟩ (by linarith [hε.1])
  have hx_ge_xε : xLevel α β ρ ε t ≤ x := le_of_lt (hxε_lt_xε3.trans hx)
  have hx1_lt := lt_of_lt_of_le (xLevel_one_lt_xLevel_ioo hα hβ hρ hε ht) hx_ge_xε
  have hw_le_ε3 : w α β ρ t x ≤ ε / 3 :=
    ((strictAntiOn_w_x hα hβ hρ hε3_ioo ht).antitoneOn le_rfl hx.le hx.le).trans_eq
      (w_xLevel hα hβ hρ hε3_ioo.1 hε3_ioo.2.le ht)
  rw [(hasDerivAt_deriv_subsolV_x_ioo hα hβ hρ hε ht).deriv,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx_ge_xε)]
  have hw_pos := w_pos α β ρ t x
  have h1_sub_pos : 0 ≤ 1 - w α β ρ t x / ε := by
    have : w α β ρ t x / ε ≤ 1 := (div_le_one hε.1).mpr (by linarith); linarith
  refine mul_nonneg (by positivity) ?_
  have hddw_ge := sq_grad_le_deriv_deriv_w_x hα hβ hβα hρ ht hx1_lt
  have hLw_pos := lt_trans zero_lt_one (one_lt_one_sub_log_w hα hβ hρ ht hx1_lt)
  have hx_pos : 0 < x := pos_of_xLevel_le hα hρ hε ht hx_ge_xε
  have h1x_pos : 0 < 1 + x ^ β := by positivity
  set G := w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ (2 * α) *
    (β * x ^ (β - 1)) ^ 2 * (1 + x ^ β) ^ (2 * α)
  have hG_nonneg : 0 ≤ G := by dsimp only [G]; positivity
  have hdw_sq_G : (deriv (w α β ρ t) x) ^ 2 = w α β ρ t x * G := by
    have hLw_2α : (1 - Real.log (w α β ρ t x)) ^ (2 * α) =
        ((1 - Real.log (w α β ρ t x)) ^ α) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLw_pos.le]; congr 1; ring
    have h1x_2α : (1 + x ^ β) ^ (2 * α) = ((1 + x ^ β) ^ α) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1x_pos.le]; congr 1; ring
    dsimp only [G]; rw [deriv_w_x hα hβ hρ ht hx1_lt, hLw_2α, h1x_2α]; ring
  have h_bracket_ge : (1 - 3 * w α β ρ t x / ε) * G ≤
      -(2 / ε) * (deriv (w α β ρ t) x) ^ 2 +
        (1 - w α β ρ t x / ε) * deriv (deriv (w α β ρ t)) x := by
    have h1 := mul_le_mul_of_nonneg_left hddw_ge h1_sub_pos
    have h_alg : -(2 / ε) * (w α β ρ t x * G) + (1 - w α β ρ t x / ε) * G =
        (1 - 3 * w α β ρ t x / ε) * G := by
      have hε_ne : ε ≠ 0 := hε.1.ne'; field_simp; ring
    rw [hdw_sq_G]; linarith
  have h_coef_nonneg : 0 ≤ 1 - 3 * w α β ρ t x / ε := by
    have : 3 * w α β ρ t x / ε ≤ 1 := (div_le_one hε.1).mpr (by linarith); linarith
  exact le_trans (mul_nonneg h_coef_nonneg hG_nonneg) h_bracket_ge

/-! ### Integral symmetry and moment helpers -/

private lemma setIntegral_Iio_neg_eq_Ioi (g : ℝ → ℝ) (r : ℝ) :
    ∫ y in Set.Iio (-r), g y = ∫ z in Set.Ioi r, g (-z) := by
  have hpre : Neg.neg ⁻¹' Set.Ioi r = Set.Iio (-r) := by
    ext y; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [← hpre]
  simpa using (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun z ↦ g (-z)) (Set.Ioi r)

private lemma setIntegral_Ioo_neg_eq_Ioo (g : ℝ → ℝ) (a b : ℝ) :
    ∫ y in Set.Ioo (-b) (-a), g y = ∫ z in Set.Ioo a b, g (-z) := by
  have hpre : Neg.neg ⁻¹' Set.Ioo a b = Set.Ioo (-b) (-a) := by
    ext y; simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [← hpre]
  simpa using (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun z ↦ g (-z)) (Set.Ioo a b)

private lemma integrableOn_rpow_mul_J_of_subexp {J : ℝ → ℝ} {β J₀ J₁ R₀ : ℝ} (hβ : 0 < β)
    (hK : IsDecayKernelHyp J (fun z ↦ Real.exp (-z ^ β)) J₀ J₁ R₀) (p : ℝ) :
    IntegrableOn (fun z : ℝ ↦ z ^ p * J z) (Set.Ici 1) volume := by
  refine ((integrableOn_rpow_mul_exp_neg_rpow hβ p).const_mul J₀).mono'
    ((measurable_id.pow_const p).mul hK.measurable_J).aestronglyMeasurable.restrict ?_
  rw [ae_restrict_iff' measurableSet_Ici]
  refine Eventually.of_forall fun z (hz : 1 ≤ z) ↦ ?_
  have hz_pos : 0 ≤ z := zero_le_one.trans hz
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hz_pos p) (hK.nonneg_J z))]
  calc
    z ^ p * J z ≤ z ^ p * (J₀ * Real.exp (-z ^ β)) :=
      mul_le_mul_of_nonneg_left (hK.le_mul_Z hz) (Real.rpow_nonneg hz_pos p)
    _ = J₀ * (z ^ p * Real.exp (-z ^ β)) := by ring

private lemma integrableOn_sq_mul_J_Ioi_of_subexp {J : ℝ → ℝ} {β J₀ J₁ R₀ : ℝ} (hβ : 0 < β)
    (hK : IsDecayKernelHyp J (fun z ↦ Real.exp (-z ^ β)) J₀ J₁ R₀) :
    IntegrableOn (fun z : ℝ ↦ z ^ 2 * J z) (Set.Ioi 1) volume := by
  refine ((integrableOn_rpow_mul_J_of_subexp hβ hK 2).mono_set Set.Ioi_subset_Ici_self).congr_fun
    (fun z _ ↦ ?_) measurableSet_Ioi
  simp

private lemma integrableOn_id_mul_J_Ioi_of_subexp {J : ℝ → ℝ} {β J₀ J₁ R₀ : ℝ} (hβ : 0 < β)
    (hK : IsDecayKernelHyp J (fun z ↦ Real.exp (-z ^ β)) J₀ J₁ R₀) :
    IntegrableOn (fun z : ℝ ↦ z * J z) (Set.Ioi 1) volume := by
  refine ((integrableOn_rpow_mul_J_of_subexp hβ hK 1).mono_set Set.Ioi_subset_Ici_self).congr_fun
    (fun z _ ↦ ?_) measurableSet_Ioi
  simp

private lemma integral_sq_Ioo_le_subexp {J : ℝ → ℝ} {β J₀ J₁ R₀ B : ℝ} (hβ : 0 < β)
    (hK : IsDecayKernelHyp J (fun z ↦ Real.exp (-z ^ β)) J₀ J₁ R₀) (hB : 1 < B) :
    ∫ y in Set.Ioo (-B) B, y ^ 2 * J y ≤
      2 * (J₁ + J₀ * ∫ z in Set.Ioi (1 : ℝ), z ^ 2 * Real.exp (-z ^ β)) := by
  have hJ := isSymmetricLevyKernel_of_decayKernelHyp hK
  have hint_B := hJ.integrableOn_sq_Ioo (zero_lt_one.trans hB)
  have hsplit : Set.Ioo (-B) B = Set.Ioo (-B) (-1) ∪ Set.Icc (-1) 1 ∪ Set.Ioo 1 B := by
    ext y; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_ge y (-1) with hlt | hge
      · exact Or.inl (Or.inl ⟨h1, hlt⟩)
      · rcases le_or_gt y 1 with hle | hgt
        · exact Or.inl (Or.inr ⟨hge, hle⟩)
        · exact Or.inr ⟨hgt, h2⟩
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> constructor <;> linarith
  have hsub1 : Set.Ioo (-B) (-1) ⊆ Set.Ioo (-B) B := fun _ hy ↦ ⟨hy.1, by linarith [hy.2]⟩
  have hsub2 : Set.Icc (-1) 1 ⊆ Set.Ioo (-B) B :=
    fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsub3 : Set.Ioo 1 B ⊆ Set.Ioo (-B) B := fun _ hy ↦ ⟨by linarith [hy.1], hy.2⟩
  have hdisj12 : Disjoint (Set.Ioo (-B) (-1)) (Set.Icc (-1) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2.1
  have hdisj123 : Disjoint (Set.Ioo (-B) (-1) ∪ Set.Icc (-1) 1) (Set.Ioo 1 B) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.elim (fun h ↦ by linarith [h.2, h2.1])
      (fun h ↦ h2.1.not_ge h.2)
  have heq_neg : ∫ y in Set.Ioo (-B) (-1), y ^ 2 * J y = ∫ z in Set.Ioo 1 B, z ^ 2 * J z := by
    rw [setIntegral_Ioo_neg_eq_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ by simp [hK.symm_J z]
  have htotal : ∫ y in Set.Ioo (-B) B, y ^ 2 * J y =
      (∫ y in Set.Icc (-1) 1, y ^ 2 * J y) + 2 * ∫ z in Set.Ioo 1 B, z ^ 2 * J z := by
    rw [hsplit,
      setIntegral_union hdisj123 measurableSet_Ioo
        ((hint_B.mono_set hsub1).union (hint_B.mono_set hsub2)) (hint_B.mono_set hsub3),
      setIntegral_union hdisj12 measurableSet_Icc (hint_B.mono_set hsub1) (hint_B.mono_set hsub2),
      heq_neg]
    ring
  have hint_exp : IntegrableOn (fun z : ℝ ↦ z ^ 2 * Real.exp (-z ^ β)) (Set.Ioi 1) volume := by
    refine ((integrableOn_rpow_mul_exp_neg_rpow hβ 2).mono_set
      Set.Ioi_subset_Ici_self).congr_fun (fun z _ ↦ ?_) measurableSet_Ioi
    simp
  have htail : ∫ z in Set.Ioo 1 B, z ^ 2 * J z ≤
      J₀ * ∫ z in Set.Ioi (1 : ℝ), z ^ 2 * Real.exp (-z ^ β) := by
    calc
      ∫ z in Set.Ioo 1 B, z ^ 2 * J z ≤ ∫ z in Set.Ioi 1, z ^ 2 * J z :=
        setIntegral_mono_set (integrableOn_sq_mul_J_Ioi_of_subexp hβ hK)
          (Eventually.of_forall fun z ↦ mul_nonneg (sq_nonneg z) (hK.nonneg_J z))
          (Eventually.of_forall fun _ hz ↦ hz.1)
      _ ≤ ∫ z in Set.Ioi (1 : ℝ), J₀ * (z ^ 2 * Real.exp (-z ^ β)) :=
        setIntegral_mono_on (integrableOn_sq_mul_J_Ioi_of_subexp hβ hK)
          (hint_exp.const_mul J₀) measurableSet_Ioi fun z hz ↦ by
            have hle := mul_le_mul_of_nonneg_left (hK.le_mul_Z (le_of_lt hz)) (sq_nonneg z)
            linarith
      _ = J₀ * ∫ z in Set.Ioi (1 : ℝ), z ^ 2 * Real.exp (-z ^ β) := integral_const_mul _ _
  have hcore := hK.integral_sq_Icc_le
  linarith

/-! ### General scale-`B` dispersal lower bound and Proposition `\ref{aplbed}` -/

private lemma subsolV_regularity_data {α β ρ ε t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    ContDiff ℝ 2 (subsolV α β ρ ε t) ∧
      AEStronglyMeasurable (subsolV α β ρ ε t) volume ∧
      ∃ M, ∀ y, |subsolV α β ρ ε t y| ≤ M := by
  have hc2 := contDiff_subsolV_x_of_lt_one hα hβ hρ hε ht
  refine ⟨hc2, hc2.continuous.aestronglyMeasurable, ⟨ε, fun y ↦ ?_⟩⟩
  have hm := subsolV_mem_Ioc_of_lt_one hα hβ hρ hε ht (x := y)
  rw [abs_of_pos hm.1]; exact hm.2

/-- Scale-`B` dispersal lower bound for `subsolV` under any `IsDecayKernelHyp` kernel (no upper
tail rate on `Z` required) and any `ε ∈ (0, 1)`. -/
theorem nonlocalPVOp_subsolV_ge_of_gt_one {J Z : ℝ → ℝ} {J₀ J₁ R₀ α β ρ ε t x B : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hβα : β < 1 / (α + 1)) (hρ : 0 < ρ)
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀) (hε : ε ∈ Set.Ioo 0 1) (ht : 0 ≤ t) (hB : 1 < B) :
    -(3 / ε) * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 *
        (∫ y in Set.Ioo (-B) B, y ^ 2 * J y) -
      ε * ∫ y in Set.Ioi B, J y ≤
    nonlocalPVOp J (subsolV α β ρ ε t) x := by
  have hJ := isSymmetricLevyKernel_of_decayKernelHyp hK
  have hB0 : 0 < B := zero_lt_one.trans hB
  obtain ⟨hc2, hmeas, hbdd⟩ := subsolV_regularity_data hα hβ hρ hε ht
  rw [hJ.nonlocalPVOp_eq_add_scale hB0 zero_lt_one hmeas hbdd hc2.contDiffOn]
  set m := -(6 / ε) * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2
  have hdiff : ∀ y ∈ Set.Ioo (-B) B,
      m * y ^ 2 ≤ subsolV α β ρ ε t (x + y) + subsolV α β ρ ε t (x - y) -
        2 * subsolV α β ρ ε t x := fun y _ ↦
    secondDiff_ge_of_deriv_deriv_ge hc2.continuous.continuousOn
      (fun z _ ↦ (hasDerivAt_subsolV_x_ioo hα hβ hρ hε ht).differentiableAt)
      (fun z _ ↦ (hasDerivAt_deriv_subsolV_x_ioo hα hβ hρ hε ht).differentiableAt)
      (fun z _ ↦ deriv_deriv_subsolV_x_ge_global_ioo hα hβ hβα hρ hε ht z)
  have h_in : -(3 / ε) * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 *
      (∫ y in Set.Ioo (-B) B, y ^ 2 * J y) ≤ nonlocalInnerOp J B (subsolV α β ρ ε t) x := by
    have hge := nonlocalInnerOp_ge_of_secondDiff_ge hJ hB0
      (hJ.integrableOn_inner hB0 zero_lt_one hmeas hbdd hc2.contDiffOn) hdiff
    have hm_half : m / 2 = -(3 / ε) * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 := by
      dsimp only [m]; ring
    rwa [hm_half] at hge
  have hout_int := hJ.integrableOn_outer_diff x hB0 hmeas hbdd
  have h_out : -(ε * ∫ y in Set.Ioi B, J y) ≤ nonlocalOuterOp J B (subsolV α β ρ ε t) x := by
    rw [nonlocalOuterOp_eq_Iio_add_Ioi hB0 hout_int]
    have hpos_right : 0 ≤ ∫ y in Set.Ioi B,
        (subsolV α β ρ ε t (x - y) - subsolV α β ρ ε t x) * J y := by
      refine setIntegral_nonneg measurableSet_Ioi fun y hy ↦ ?_
      have hxy : x - y ≤ x := by linarith [hB0.trans hy]
      have hanti := antitone_subsolV_x_of_lt_one hα hβ hρ hε ht hxy
      exact mul_nonneg (sub_nonneg.mpr hanti) (hK.nonneg_J y)
    have hint_left : IntegrableOn
        (fun y ↦ (subsolV α β ρ ε t (x - y) - subsolV α β ρ ε t x) * J y)
        (Set.Iio (-B)) volume :=
      hout_int.mono_set fun y (hy : y < -B) ↦ by
        change B ≤ |y|; rw [abs_of_neg (by linarith)]; linarith
    have hint_J_left : IntegrableOn J (Set.Iio (-B)) volume :=
      (hJ.integrableOn_Iic_neg_of_pos hB0).mono_set Set.Iio_subset_Iic_self
    have hleft_ge : -(ε * ∫ y in Set.Ioi B, J y) ≤
        ∫ y in Set.Iio (-B), (subsolV α β ρ ε t (x - y) - subsolV α β ρ ε t x) * J y := by
      have hmono : ∫ y in Set.Iio (-B), (-ε) * J y ≤
          ∫ y in Set.Iio (-B), (subsolV α β ρ ε t (x - y) - subsolV α β ρ ε t x) * J y := by
        refine setIntegral_mono_on (hint_J_left.const_mul (-ε)) hint_left measurableSet_Iio
          fun y _ ↦ mul_le_mul_of_nonneg_right ?_ (hK.nonneg_J y)
        have hm1 := subsolV_mem_Ioc_of_lt_one hα hβ hρ hε ht (x := x - y)
        have hm2 := subsolV_mem_Ioc_of_lt_one hα hβ hρ hε ht (x := x)
        linarith [hm1.1, hm2.2]
      rw [integral_const_mul, setIntegral_Iio_neg_eq_Ioi] at hmono
      have hsym : ∫ z in Set.Ioi B, J (-z) = ∫ z in Set.Ioi B, J z :=
        setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ hK.symm_J z
      rw [hsym] at hmono; linarith
    linarith
  linarith

/-- Uniform sub-exponential dispersal lower bound for `subsolV` across all `ε ∈ (0, 1)`, `t > 0`,
`x ∈ ℝ`, and `B > 1`. -/
theorem nonlocalPVOp_subsolV_ge_subexp_of_lt_one {J : ℝ → ℝ} {J₀ J₁ R₀ α β ρ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hβα : β < 1 / (α + 1)) (hρ : 0 < ρ)
    (hK : IsDecayKernelHyp J (fun z ↦ Real.exp (-z ^ β)) J₀ J₁ R₀) :
    ∃ C > 0, ∀ ε ∈ Set.Ioo 0 1, ∀ t > 0, ∀ x : ℝ, ∀ B > 1,
      nonlocalPVOp J (subsolV α β ρ ε t) x ≥
        -ε * C * B ^ (1 - β) * Real.exp (-B ^ β) -
          c2Const β J₀ J₁ / ε * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 := by
  have hβ1 : β < 1 := hβα.trans ((div_lt_one (by linarith)).mpr (by linarith))
  obtain ⟨_, _, C_up, hC_up, htail_bd⟩ := exists_subexp_tail_bounds hβ hβ1
  refine ⟨J₀ * C_up, mul_pos hK.J₀_pos hC_up, fun ε hε t ht x B hB ↦ ?_⟩
  have hbase := nonlocalPVOp_subsolV_ge_of_gt_one (x := x) hα hβ hβα hρ hK hε ht.le hB
  have hsq_le := integral_sq_Ioo_le_subexp hβ hK hB
  have hJ := isSymmetricLevyKernel_of_decayKernelHyp hK
  have hint_exp : IntegrableOn (fun z : ℝ ↦ Real.exp (-z ^ β)) (Set.Ioi B) volume := by
    have hsub : Set.Ioi B ⊆ Set.Ici 1 := fun _ hz ↦ hB.le.trans hz.le
    simpa using (integrableOn_rpow_mul_exp_neg_rpow hβ 0).mono_set hsub
  have hJ_tail : ∫ y in Set.Ioi B, J y ≤ J₀ * C_up * B ^ (1 - β) * Real.exp (-B ^ β) := by
    calc
      ∫ y in Set.Ioi B, J y ≤ ∫ y in Set.Ioi B, J₀ * Real.exp (-y ^ β) :=
        setIntegral_mono_on (hJ.integrableOn_Ioi_of_pos (zero_lt_one.trans hB))
          (hint_exp.const_mul J₀) measurableSet_Ioi fun z hz ↦ hK.le_mul_Z (hB.le.trans hz.le)
      _ = J₀ * ∫ y in Set.Ioi B, Real.exp (-y ^ β) := integral_const_mul _ _
      _ ≤ J₀ * (C_up * B ^ (1 - β) * Real.exp (-B ^ β)) :=
        mul_le_mul_of_nonneg_left (htail_bd B hB.le).2 hK.J₀_pos.le
      _ = J₀ * C_up * B ^ (1 - β) * Real.exp (-B ^ β) := by ring
  have hinner_bd :
      -(c2Const β J₀ J₁ / ε * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2) ≤
        -(3 / ε) * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 *
          (∫ y in Set.Ioo (-B) B, y ^ 2 * J y) := by
    have hcoef_nn : 0 ≤ (3 / ε) * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 := by
      have := hε.1; positivity
    have hmul := mul_le_mul_of_nonneg_left hsq_le hcoef_nn
    have hrew : 3 / ε * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 *
        (2 * (J₁ + J₀ * ∫ z in Set.Ioi (1 : ℝ), z ^ 2 * Real.exp (-z ^ β))) =
        c2Const β J₀ J₁ / ε * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 := by
      rw [c2Const_def]; ring
    linarith
  have houter_bd :
      -(ε * (J₀ * C_up) * B ^ (1 - β) * Real.exp (-B ^ β)) ≤ -(ε * ∫ y in Set.Ioi B, J y) := by
    have := mul_le_mul_of_nonneg_left hJ_tail hε.1.le; linarith
  linarith

/-- Proposition `\ref{aplbed}`, Part I (`\eqref{allbl1}`): dispersal lower bound on
`x < xLevel α β ρ ε t`. -/
theorem dispersal_subsolV_zone1 {J : ℝ → ℝ} {J₀ J₁ R₀ α β ρ ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hβα : β < 1 / (α + 1)) (hρ : 0 < ρ)
    (hK : IsDecayKernelHyp J (fun z ↦ Real.exp (-z ^ β)) J₀ J₁ R₀)
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) :
    ∃ C₁ > 0, ∀ t > 0, ∀ x < xLevel α β ρ ε t, ∀ B₁ > 1,
      nonlocalPVOp J (subsolV α β ρ ε t) x ≥
        -ε * C₁ * B₁ ^ (1 - β) * Real.exp (-B₁ ^ β) -
          c2Const β J₀ J₁ / ε * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 := by
  obtain ⟨C₁, hC₁, hbd⟩ := nonlocalPVOp_subsolV_ge_subexp_of_lt_one hα hβ hβα hρ hK
  have hε_ioo : ε ∈ Set.Ioo 0 1 := ⟨hε.1, hε.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))⟩
  exact ⟨C₁, hC₁, fun t ht x _ B₁ hB₁ ↦ hbd ε hε_ioo t ht x B₁ hB₁⟩

/-- Proposition `\ref{aplbed}`, Part II (`\eqref{allbl2}`): dispersal lower bound on
`x ∈ [xLevel α β ρ ε t, xLevel α β ρ (ε / 3) t + 1]`. -/
theorem dispersal_subsolV_zone2 {J : ℝ → ℝ} {J₀ J₁ R₀ α β ρ ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hβα : β < 1 / (α + 1)) (hρ : 0 < ρ)
    (hK : IsDecayKernelHyp J (fun z ↦ Real.exp (-z ^ β)) J₀ J₁ R₀)
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) :
    ∃ C₃ > 0, ∀ t > 0, ∀ x ∈ Set.Icc (xLevel α β ρ ε t) (xLevel α β ρ (ε / 3) t + 1),
      ∀ B₂ > 1,
      nonlocalPVOp J (subsolV α β ρ ε t) x ≥
        -c2Const β J₀ J₁ / ε * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 -
          C₃ * ε * B₂ ^ (1 - β) * Real.exp (-B₂ ^ β) := by
  obtain ⟨C₃, hC₃, hbd⟩ := nonlocalPVOp_subsolV_ge_subexp_of_lt_one hα hβ hβα hρ hK
  have hε_ioo : ε ∈ Set.Ioo 0 1 := ⟨hε.1, hε.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))⟩
  refine ⟨C₃, hC₃, fun t ht x _ B₂ hB₂ ↦ ?_⟩
  have h := hbd ε hε_ioo t ht x B₂ hB₂
  have hrew : -ε * C₃ * B₂ ^ (1 - β) * Real.exp (-B₂ ^ β) -
      c2Const β J₀ J₁ / ε * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 =
      -c2Const β J₀ J₁ / ε * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 -
      C₃ * ε * B₂ ^ (1 - β) * Real.exp (-B₂ ^ β) := by ring
  linarith

/-- Zone-III dispersal lower bound `c4Const J * ∂_x v ≤ D[v]` for `x > x_{ε/3}(t) + 1` and any
`ε ∈ (0, 1)`. -/
theorem dispersal_subsolV_zone3_of_lt_one {J : ℝ → ℝ} {J₀ J₁ R₀ α β ρ ε t x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hβα : β < 1 / (α + 1)) (hρ : 0 < ρ)
    (hK : IsDecayKernelHyp J (fun z ↦ Real.exp (-z ^ β)) J₀ J₁ R₀)
    (hε : ε ∈ Set.Ioo 0 1) (ht : 0 ≤ t) (hx : xLevel α β ρ (ε / 3) t + 1 < x) :
    nonlocalPVOp J (subsolV α β ρ ε t) x ≥ c4Const J * deriv (subsolV α β ρ ε t) x := by
  have hJ := isSymmetricLevyKernel_of_decayKernelHyp hK
  obtain ⟨_, hmeas, hbdd⟩ := subsolV_regularity_data hα hβ hρ hε ht
  have hconv := convexOn_subsolV_x_of_lt_one hα hβ hβα hρ hε ht
  rw [nonlocalPVOp_def]
  have h_in : 0 ≤ nonlocalInnerOp J 1 (subsolV α β ρ ε t) x :=
    nonlocalInnerOp_nonneg_of_convexOn hK.nonneg_J
      (hconv.subset (fun y hy ↦ by change xLevel α β ρ (ε / 3) t ≤ y; linarith [hy.1])
        (convex_Ioo _ _))
  have hout_int := hJ.integrableOn_outer_diff x zero_lt_one hmeas hbdd
  rw [nonlocalOuterOp_eq_Iio_add_Ioi zero_lt_one hout_int]
  have h_right : 0 ≤ ∫ y in Set.Ioi (1 : ℝ),
      (subsolV α β ρ ε t (x - y) - subsolV α β ρ ε t x) * J y := by
    refine setIntegral_nonneg measurableSet_Ioi fun y hy ↦ ?_
    have hxy : x - y ≤ x := by linarith [zero_lt_one.trans hy]
    exact mul_nonneg (sub_nonneg.mpr (antitone_subsolV_x_of_lt_one hα hβ hρ hε ht hxy))
      (hK.nonneg_J y)
  have hint_left : IntegrableOn
      (fun z ↦ (subsolV α β ρ ε t (x + z) - subsolV α β ρ ε t x) * J z) (Set.Ioi 1) volume := by
    have h1 : IntegrableOn
        (fun y ↦ (subsolV α β ρ ε t (x - y) - subsolV α β ρ ε t x) * J y)
        (Set.Iio (-1)) volume :=
      hout_int.mono_set fun y (hy : y < -1) ↦ by
        change 1 ≤ |y|; rw [abs_of_neg (by linarith)]; linarith
    have hpre : Neg.neg ⁻¹' Set.Iio (-1 : ℝ) = Set.Ioi 1 := by
      ext z; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hcomp := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr h1
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun z _ ↦ by dsimp; rw [sub_neg_eq_add, hK.symm_J z]) measurableSet_Ioi
  have h_left_eq :
      ∫ y in Set.Iio (-1 : ℝ), (subsolV α β ρ ε t (x - y) - subsolV α β ρ ε t x) * J y =
        ∫ z in Set.Ioi (1 : ℝ), (subsolV α β ρ ε t (x + z) - subsolV α β ρ ε t x) * J z := by
    rw [setIntegral_Iio_neg_eq_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by rw [sub_neg_eq_add, hK.symm_J z]
  have h_left_ge : c4Const J * deriv (subsolV α β ρ ε t) x ≤
      ∫ z in Set.Ioi (1 : ℝ), (subsolV α β ρ ε t (x + z) - subsolV α β ρ ε t x) * J z := by
    have hmono : ∫ z in Set.Ioi (1 : ℝ), deriv (subsolV α β ρ ε t) x * (z * J z) ≤
        ∫ z in Set.Ioi (1 : ℝ), (subsolV α β ρ ε t (x + z) - subsolV α β ρ ε t x) * J z := by
      refine setIntegral_mono_on
        ((integrableOn_id_mul_J_Ioi_of_subexp hβ hK).const_mul (deriv (subsolV α β ρ ε t) x))
        hint_left measurableSet_Ioi fun z hz ↦ ?_
      have htan := convexOn_add_deriv_mul_le hconv
        (show x ∈ Set.Ici (xLevel α β ρ (ε / 3) t) by change _ ≤ x; linarith)
        (show x + z ∈ Set.Ici (xLevel α β ρ (ε / 3) t) by
          change _ ≤ x + z; linarith [zero_lt_one.trans hz])
        (hasDerivAt_subsolV_x_ioo hα hβ hρ hε ht).differentiableAt
      have hinc : deriv (subsolV α β ρ ε t) x * z ≤
          subsolV α β ρ ε t (x + z) - subsolV α β ρ ε t x := by linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hinc (hK.nonneg_J z)
    rw [integral_const_mul, ← c4Const_def, mul_comm] at hmono
    exact hmono
  linarith

/-- Proposition `\ref{aplbed}`, Part III (`\eqref{allbl3}`): dispersal lower bound on
`x > xLevel α β ρ (ε / 3) t + 1`. -/
theorem dispersal_subsolV_zone3 {J : ℝ → ℝ} {J₀ J₁ R₀ α β ρ ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hβα : β < 1 / (α + 1)) (hρ : 0 < ρ)
    (hK : IsDecayKernelHyp J (fun z ↦ Real.exp (-z ^ β)) J₀ J₁ R₀)
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) :
    ∀ t > 0, ∀ x > xLevel α β ρ (ε / 3) t + 1,
      nonlocalPVOp J (subsolV α β ρ ε t) x ≥ c4Const J * deriv (subsolV α β ρ ε t) x :=
  fun _ ht _ hx ↦ dispersal_subsolV_zone3_of_lt_one hα hβ hβα hρ hK
    ⟨hε.1, hε.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))⟩ ht.le hx

/-- Proposition `\ref{aplbed}`: combined three-zone lower bounds for `nonlocalPVOp J (subsolV ...)`
under sub-exponential decay `Z(z) = exp(-z^β)`. -/
theorem dispersal_subsolV_bounds {J : ℝ → ℝ} {J₀ J₁ R₀ α β ρ ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hβα : β < 1 / (α + 1)) (hρ : 0 < ρ)
    (hK : IsDecayKernelHyp J (fun z ↦ Real.exp (-z ^ β)) J₀ J₁ R₀)
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) :
    (∃ C₁ > 0, ∀ t > 0, ∀ x < xLevel α β ρ ε t, ∀ B₁ > 1,
      nonlocalPVOp J (subsolV α β ρ ε t) x ≥
        -ε * C₁ * B₁ ^ (1 - β) * Real.exp (-B₁ ^ β) -
          c2Const β J₀ J₁ / ε * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2) ∧
    (∃ C₃ > 0, ∀ t > 0, ∀ x ∈ Set.Icc (xLevel α β ρ ε t) (xLevel α β ρ (ε / 3) t + 1),
      ∀ B₂ > 1,
      nonlocalPVOp J (subsolV α β ρ ε t) x ≥
        -c2Const β J₀ J₁ / ε * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 -
          C₃ * ε * B₂ ^ (1 - β) * Real.exp (-B₂ ^ β)) ∧
    (∀ t > 0, ∀ x > xLevel α β ρ (ε / 3) t + 1,
      nonlocalPVOp J (subsolV α β ρ ε t) x ≥ c4Const J * deriv (subsolV α β ρ ε t) x) :=
  ⟨dispersal_subsolV_zone1 hα hβ hβα hρ hK hε,
   dispersal_subsolV_zone2 hα hβ hβα hρ hK hε,
   dispersal_subsolV_zone3 hα hβ hβα hρ hK hε⟩

/-! ### General-kernel tail nonnegativity for Theorem `\ref{net}` -/

/-- General-kernel tail nonnegativity: for ANY `IsDecayKernelHyp J Z J₀ J₁ R₀` (with no upper tail
rate on `Z`), once `x_{ε/18}(t) - x_{ε/3}(t) ≥ 1`, `nonlocalPVOp J (subsolV α β ρ ε t) x ≥ 0`
for all `x > x_{ε/18}(t)`. -/
theorem nonlocalPVOp_subsolV_nonneg_tail {J Z : ℝ → ℝ} {J₀ J₁ R₀ α β ρ ε t x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hβα : β < 1 / (α + 1)) (hρ : 0 < ρ)
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀) (hε : ε ∈ Set.Ioo 0 1) (ht : 0 ≤ t)
    (hsep : 1 ≤ xLevel α β ρ (ε / 18) t - xLevel α β ρ (ε / 3) t)
    (hx : xLevel α β ρ (ε / 18) t < x) :
    0 ≤ nonlocalPVOp J (subsolV α β ρ ε t) x := by
  have hJ := isSymmetricLevyKernel_of_decayKernelHyp hK
  obtain ⟨_, hmeas, hbdd⟩ := subsolV_regularity_data hα hβ hρ hε ht
  have hconv := convexOn_subsolV_x_of_lt_one hα hβ hβα hρ hε ht
  rw [nonlocalPVOp_def]
  have h_in : 0 ≤ nonlocalInnerOp J 1 (subsolV α β ρ ε t) x :=
    nonlocalInnerOp_nonneg_of_convexOn hK.nonneg_J
      (hconv.subset (fun y hy ↦ by change xLevel α β ρ (ε / 3) t ≤ y; linarith [hy.1])
        (convex_Ioo _ _))
  have hout_int := hJ.integrableOn_outer_diff x zero_lt_one hmeas hbdd
  rw [nonlocalOuterOp_eq_Iio_add_Ioi zero_lt_one hout_int]
  have hint_pos : IntegrableOn
      (fun y ↦ (subsolV α β ρ ε t (x - y) - subsolV α β ρ ε t x) * J y) (Set.Ioi 1) volume :=
    hout_int.mono_set fun y (hy : 1 < y) ↦ by
      change 1 ≤ |y|; rw [abs_of_pos (zero_lt_one.trans hy)]; exact hy.le
  have hint_neg : IntegrableOn
      (fun z ↦ (subsolV α β ρ ε t (x + z) - subsolV α β ρ ε t x) * J z) (Set.Ioi 1) volume := by
    have h1 : IntegrableOn
        (fun y ↦ (subsolV α β ρ ε t (x - y) - subsolV α β ρ ε t x) * J y)
        (Set.Iio (-1)) volume :=
      hout_int.mono_set fun y (hy : y < -1) ↦ by
        change 1 ≤ |y|; rw [abs_of_neg (by linarith)]; linarith
    have hpre : Neg.neg ⁻¹' Set.Iio (-1 : ℝ) = Set.Ioi 1 := by
      ext z; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hcomp := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr h1
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun z _ ↦ by dsimp; rw [sub_neg_eq_add, hK.symm_J z]) measurableSet_Ioi
  have h_left_eq :
      ∫ y in Set.Iio (-1 : ℝ), (subsolV α β ρ ε t (x - y) - subsolV α β ρ ε t x) * J y =
        ∫ z in Set.Ioi (1 : ℝ), (subsolV α β ρ ε t (x + z) - subsolV α β ρ ε t x) * J z := by
    rw [setIntegral_Iio_neg_eq_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by rw [sub_neg_eq_add, hK.symm_J z]
  have h_out : 0 ≤ (∫ y in Set.Iio (-1 : ℝ),
      (subsolV α β ρ ε t (x - y) - subsolV α β ρ ε t x) * J y) +
      ∫ y in Set.Ioi (1 : ℝ), (subsolV α β ρ ε t (x - y) - subsolV α β ρ ε t x) * J y := by
    rw [h_left_eq, ← integral_add hint_neg hint_pos]
    have hε3_ioo : ε / 3 ∈ Set.Ioo 0 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
    have hε18_ioo : ε / 18 ∈ Set.Ioo 0 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
    have hxε_lt_xε3 := strictAntiOn_xLevel_level hα hβ hρ ht ⟨hε3_ioo.1, hε3_ioo.2.le⟩
      ⟨hε.1, hε.2.le⟩ (by linarith [hε.1])
    have hxε_lt_xε18 := strictAntiOn_xLevel_level hα hβ hρ ht ⟨hε18_ioo.1, hε18_ioo.2.le⟩
      ⟨hε.1, hε.2.le⟩ (by linarith [hε.1])
    have hw_x_le : w α β ρ t x ≤ ε / 18 :=
      ((strictAntiOn_w_x hα hβ hρ hε18_ioo ht).antitoneOn le_rfl hx.le hx.le).trans_eq
        (w_xLevel hα hβ hρ hε18_ioo.1 hε18_ioo.2.le ht)
    have hv_x_le : subsolV α β ρ ε t x ≤ ε / 6 := by
      have h3 := subsolV_le_three_mul_w_of_lt_one hα hβ hρ hε ht (hxε_lt_xε18.trans hx).le
      linarith
    refine setIntegral_nonneg measurableSet_Ioi fun z hz ↦ ?_
    have hrew : (subsolV α β ρ ε t (x + z) - subsolV α β ρ ε t x) * J z +
        (subsolV α β ρ ε t (x - z) - subsolV α β ρ ε t x) * J z =
        (subsolV α β ρ ε t (x + z) + subsolV α β ρ ε t (x - z) -
          2 * subsolV α β ρ ε t x) * J z := by ring
    rw [hrew]
    refine mul_nonneg ?_ (hK.nonneg_J z)
    by_cases hsub : xLevel α β ρ (ε / 3) t ≤ x - z
    · exact secondDiff_nonneg_of_convexOn hconv
        (show x + z ∈ Set.Ici (xLevel α β ρ (ε / 3) t) by
          change _ ≤ x + z; linarith [zero_lt_one.trans hz]) hsub
    · have hsub_lt : x - z < xLevel α β ρ (ε / 3) t := not_le.mp hsub
      have hv_xmz : ε / 3 ≤ subsolV α β ρ ε t (x - z) := calc
        ε / 3 = w α β ρ t (xLevel α β ρ (ε / 3) t) :=
          (w_xLevel hα hβ hρ hε3_ioo.1 hε3_ioo.2.le ht).symm
        _ ≤ subsolV α β ρ ε t (xLevel α β ρ (ε / 3) t) :=
          w_le_subsolV_of_lt_one hα hβ hρ hε ht hxε_lt_xε3.le
        _ ≤ subsolV α β ρ ε t (x - z) :=
          antitone_subsolV_x_of_lt_one hα hβ hρ hε ht hsub_lt.le
      have hv_xpz : 0 < subsolV α β ρ ε t (x + z) :=
        (subsolV_mem_Ioc_of_lt_one hα hβ hρ hε ht).1
      linarith
  linarith

/-! ### Disproof of the literal `(1 - φ₀(x)) ^ α` sign typo in `\eqref{alvx}` -/

/-- Disproof of the literal `(1 - φ₀(x))^α = (1 - x^β)^α` factor printed in `\eqref{alvx}`
(`main-arxiv.tex:1259–1260`, `arXiv:2412.06505v1`): for `α = 1`, any `0 < β < 1 / 2`, `ρ > 0`,
`ε ∈ (0, e⁻¹)`, `t > 0`, and `x > x_ε(t)`, we have `x > 1`, `1 - x^β < 0`, and `∂_x v(t, x) < 0`,
whereas both the printed derivative expression and its lower bound in `\eqref{alvx}` are strictly
positive. -/
theorem not_alvx_minus_sign {β ρ ε t x : ℝ}
    (hβ : 0 < β) (hρ : 0 < ρ) (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) (ht : 0 < t)
    (hx : xLevel 1 β ρ ε t < x) :
    deriv (subsolV 1 β ρ ε t) x ≠
        -3 * (1 - w 1 β ρ t x / ε) ^ 2 *
          (w 1 β ρ t x / (1 - Real.log (w 1 β ρ t x)) ^ (1 : ℝ)) *
          (1 - x ^ β) ^ (1 : ℝ) * (β * x ^ (β - 1)) ∧
      ¬ (-3 * (w 1 β ρ t x / (1 - Real.log (w 1 β ρ t x)) ^ (1 : ℝ)) *
          (1 - x ^ β) ^ (1 : ℝ) * (β * x ^ (β - 1)) ≤
        deriv (subsolV 1 β ρ ε t) x) := by
  have hε_ioo : ε ∈ Set.Ioo 0 1 := ⟨hε.1, hε.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))⟩
  have hx1_lt : xLevel 1 β ρ 1 t < x :=
    (xLevel_one_lt_xLevel_ioo one_pos hβ hρ hε_ioo ht.le).trans hx
  have hx_gt_one : 1 < x := (one_lt_xLevel one_pos hβ hρ hε ht.le).trans hx
  have hx_pos : 0 < x := zero_lt_one.trans hx_gt_one
  have hxb_gt_one : 1 < x ^ β := Real.one_lt_rpow hx_gt_one hβ
  have hw_pos : 0 < w 1 β ρ t x := w_pos 1 β ρ t x
  have hw_lt_eps : w 1 β ρ t x < ε :=
    (strictAntiOn_w_x one_pos hβ hρ hε_ioo ht.le le_rfl hx.le hx).trans_eq
      (w_xLevel one_pos hβ hρ hε.1 hε_ioo.2.le ht.le)
  have h1w_pos : 0 < 1 - w 1 β ρ t x / ε := sub_pos.mpr ((div_lt_one hε.1).mpr hw_lt_eps)
  have hL_pos : 0 < 1 - Real.log (w 1 β ρ t x) :=
    zero_lt_one.trans (one_lt_one_sub_log_w one_pos hβ hρ ht.le hx1_lt)
  have hderiv : deriv (subsolV 1 β ρ ε t) x =
      -3 * (1 - w 1 β ρ t x / ε) ^ 2 *
        (w 1 β ρ t x / (1 - Real.log (w 1 β ρ t x)) ^ (1 : ℝ)) *
        (1 + x ^ β) ^ (1 : ℝ) * (β * x ^ (β - 1)) :=
    (hasDerivAt_subsolV_x_of_le one_pos hβ hρ hε ht.le hx.le).deriv
  have h1px_pos : 0 < (1 + x ^ β) ^ (1 : ℝ) := by positivity
  have hderiv_neg : deriv (subsolV 1 β ρ ε t) x < 0 := by
    rw [hderiv]
    have hpos : 0 < 3 * (1 - w 1 β ρ t x / ε) ^ 2 *
        (w 1 β ρ t x / (1 - Real.log (w 1 β ρ t x)) ^ (1 : ℝ)) *
        (1 + x ^ β) ^ (1 : ℝ) * (β * x ^ (β - 1)) := by positivity
    linarith
  have h1mx_neg : (1 - x ^ β) ^ (1 : ℝ) < 0 := by rw [Real.rpow_one]; linarith
  have hrhs1_pos : 0 < -3 * (1 - w 1 β ρ t x / ε) ^ 2 *
      (w 1 β ρ t x / (1 - Real.log (w 1 β ρ t x)) ^ (1 : ℝ)) *
      (1 - x ^ β) ^ (1 : ℝ) * (β * x ^ (β - 1)) := by
    have hcoeff : 0 < 3 * (1 - w 1 β ρ t x / ε) ^ 2 *
        (w 1 β ρ t x / (1 - Real.log (w 1 β ρ t x)) ^ (1 : ℝ)) := by positivity
    have hxb_pos : 0 < β * x ^ (β - 1) := by positivity
    have hneg : 3 * (1 - w 1 β ρ t x / ε) ^ 2 *
        (w 1 β ρ t x / (1 - Real.log (w 1 β ρ t x)) ^ (1 : ℝ)) *
        (1 - x ^ β) ^ (1 : ℝ) * (β * x ^ (β - 1)) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hcoeff h1mx_neg) hxb_pos
    linarith
  have hrhs2_pos : 0 < -3 * (w 1 β ρ t x / (1 - Real.log (w 1 β ρ t x)) ^ (1 : ℝ)) *
      (1 - x ^ β) ^ (1 : ℝ) * (β * x ^ (β - 1)) := by
    have hcoeff : 0 < 3 * (w 1 β ρ t x / (1 - Real.log (w 1 β ρ t x)) ^ (1 : ℝ)) := by positivity
    have hxb_pos : 0 < β * x ^ (β - 1) := by positivity
    have hneg : 3 * (w 1 β ρ t x / (1 - Real.log (w 1 β ρ t x)) ^ (1 : ℝ)) *
        (1 - x ^ β) ^ (1 : ℝ) * (β * x ^ (β - 1)) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hcoeff h1mx_neg) hxb_pos
    linarith
  exact ⟨ne_of_lt (hderiv_neg.trans hrhs1_pos), not_le_of_gt (hderiv_neg.trans hrhs2_pos)⟩

/-- Concrete standing-hypothesis counterexample to the literal `(1 - φ₀(x))^α` formula in
`\eqref{alvx}` (`main-arxiv.tex:1259–1260`) at `α = 1`, `β = 1 / 4`, `ρ = 1`, `ε = 1 / 10`,
`t = 1`, and `x = x_ε(1) + 1`. -/
theorem exists_counterexample_alvx_minus_sign :
    ∃ (α β ρ ε t x : ℝ),
      0 < α ∧ 0 < β ∧ β < 1 / (α + 1) ∧ 0 < ρ ∧
      ε ∈ Set.Ioo 0 (Real.exp (-1)) ∧ 0 < t ∧ xLevel α β ρ ε t < x ∧
      deriv (subsolV α β ρ ε t) x ≠
        -3 * (1 - w α β ρ t x / ε) ^ 2 *
          (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) *
          (1 - x ^ β) ^ α * (β * x ^ (β - 1)) ∧
      ¬ (-3 * (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) *
          (1 - x ^ β) ^ α * (β * x ^ (β - 1)) ≤
        deriv (subsolV α β ρ ε t) x) := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have he4 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) :=
          mul_le_mul hhalf hhalf (by norm_num) (Real.exp_nonneg _)
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
  have he1 : (1 / 10 : ℝ) < Real.exp (-1) := by linarith
  let x : ℝ := xLevel 1 (1 / 4) 1 (1 / 10) 1 + 1
  have hdis := not_alvx_minus_sign (β := 1 / 4) (ρ := 1) (ε := 1 / 10) (t := 1) (x := x)
    (by norm_num) one_pos ⟨by norm_num, he1⟩ one_pos (by dsimp [x]; linarith)
  exact ⟨1, 1 / 4, 1, 1 / 10, 1, x, one_pos, by norm_num, by norm_num, one_pos,
    ⟨by norm_num, he1⟩, one_pos, by dsimp [x]; linarith, hdis.1, hdis.2⟩

end Papers.arxiv_2412_06505.AlgLower
end
