module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Bot, Dang-Khoa Nguyen, "Tikhonov
   regularization of monotone operator flows not only ensures strong convergence of the
   trajectories but also speeds up the vanishing of the residuals", arXiv:2406.00852,
   https://arxiv.org/abs/2406.00852, DOI: https://doi.org/10.1016/j.jco.2026.102029. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2406_00852.Defs
public import Papers.arxiv_2406_00852.TikhonovFlow

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Tikhonov Monotone Operator Flow: Extended-Real Index Rates and Schedule Corollaries

Explicit asymptotic convergence rates (`thm:Tikh:eps`), power-law and logarithmic regularization
corollaries (`thm:Tikh:q=1`, `thm:Tikh:0<q<1`, `thm:Tikh:loglog`), and an infinite-dimensional
`ℓ²(ℕ)` non-vacuity witness for the first-order monotone operator dynamical system with Tikhonov
regularization (`arXiv:2406.00852`, `main.tex`, Section 2.1).

## Main declarations

- **Extended-real index rate regimes (`thm:Tikh:eps`)**:
  `integral_neg_derivWithin_mul_tikhonovGamma`, `tikhonov_rates_of_one_lt_or_eq_one`,
  `tikhonov_rates_of_between_neg_one_and_one`, `tikhonov_rates_and_tendsto_of_epsIndex`.
- **Power-law and logarithmic schedules (`thm:Tikh:q=1`, `thm:Tikh:0<q<1`, `thm:Tikh:loglog`)**:
  `isTikhonovReg_alpha_div_t`, `tikhonov_alpha_div_t_rates_and_tendsto`,
  `isTikhonovReg_alpha_div_rpow`, `tikhonov_alpha_div_rpow_rates_and_tendsto`,
  `isTikhonovReg_inv_t_mul_log`, `tikhonov_inv_t_mul_log_rates_and_tendsto`.
- **Infinite-dimensional `ℓ²(ℕ)` witness**:
  `skewPairLp`, `skewShiftedLp`, `tikhonov_lp_nat_two_nonvacuity_witness`.

## Source correspondence

Anchored to `main.tex` (`\label{subsec21}`):

- `\label{thm:Tikh:eps}`, `\label{Tikh:ineg-gen}`, `\label{thm:Tikh:eps:rate}`:
  `integral_neg_derivWithin_mul_tikhonovGamma`, `tikhonov_rates_of_one_lt_or_eq_one`,
  `tikhonov_rates_of_between_neg_one_and_one`, and `tikhonov_rates_and_tendsto_of_epsIndex`.
- `\label{thm:Tikh:q=1}`:
  `isTikhonovReg_alpha_div_t` and `tikhonov_alpha_div_t_rates_and_tendsto`.
- `\label{thm:Tikh:0<q<1}`:
  `isTikhonovReg_alpha_div_rpow` and `tikhonov_alpha_div_rpow_rates_and_tendsto`.
- `\label{thm:Tikh:loglog}`:
  `isTikhonovReg_inv_t_mul_log` and `tikhonov_inv_t_mul_log_rates_and_tendsto`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_00852

open Asymptotics Filter MeasureTheory MonotoneEquation Set
open scoped Topology InnerProductSpace NNReal
/-! ### Section 5: Extended-Real Index Rate Regimes (`thm:Tikh:eps`) -/

section ExtendedRealIndexRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Integration-by-parts identity (`Tikh:ineg-gen`): for $C^1$ $\varepsilon$ on $[t_0, +\infty)$
and $t \ge t_0$,
$$\int_{t_0}^t (-\dot{\varepsilon}(u))\gamma_\varepsilon(u)\,du =
\varepsilon(t_0) - \varepsilon(t)\gamma_\varepsilon(t) +
\int_{t_0}^t \varepsilon(u)^2 \gamma_\varepsilon(u)\,du.$$ -/
theorem integral_neg_derivWithin_mul_tikhonovGamma
    {ε : ℝ → ℝ} {t₀ t : ℝ} (hε : ContDiffOn ℝ 1 ε (Set.Ici t₀)) (ht : t₀ ≤ t) :
    ∫ u in t₀..t, (-derivWithin ε (Set.Ici t₀) u) * tikhonovGamma t₀ ε u =
      ε t₀ - ε t * tikhonovGamma t₀ ε t + ∫ u in t₀..t, ε u ^ 2 * tikhonovGamma t₀ ε u := by
  have hε_cont : ContinuousOn ε (Set.Ici t₀) := hε.continuousOn
  have hε_d_cont : ContinuousOn (derivWithin ε (Set.Ici t₀)) (Set.Ici t₀) :=
    hε.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl
  have hγ_cont : ContinuousOn (tikhonovGamma t₀ ε) (Set.Ici t₀) := fun u hu ↦
    (hasDerivWithinAt_tikhonovGamma hε_cont hu).continuousWithinAt
  have hsub : uIcc t₀ t ⊆ Set.Ici t₀ := by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self
  have hε_d_int : IntervalIntegrable (derivWithin ε (Set.Ici t₀)) volume t₀ t :=
    (hε_d_cont.mono hsub).intervalIntegrable
  have hγ_d_int : IntervalIntegrable (fun u ↦ ε u * tikhonovGamma t₀ ε u) volume t₀ t :=
    ((hε_cont.mul hγ_cont).mono hsub).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (u := ε) (u' := derivWithin ε (Set.Ici t₀))
    (v := tikhonovGamma t₀ ε) (v' := fun u ↦ ε u * tikhonovGamma t₀ ε u)
    (fun u hu ↦
      ((hε.differentiableOn one_ne_zero u (hsub hu)).hasDerivWithinAt).mono hsub)
    (fun u hu ↦ (hasDerivWithinAt_tikhonovGamma hε_cont (hsub hu)).mono hsub)
    hε_d_int hγ_d_int
  have hlhs : ∫ u in t₀..t, (-derivWithin ε (Set.Ici t₀) u) * tikhonovGamma t₀ ε u =
      -∫ u in t₀..t, derivWithin ε (Set.Ici t₀) u * tikhonovGamma t₀ ε u := by
    simp_rw [neg_mul, intervalIntegral.integral_neg]
  have hrhs : ∫ u in t₀..t, ε u ^ 2 * tikhonovGamma t₀ ε u =
      ∫ u in t₀..t, ε u * (ε u * tikhonovGamma t₀ ε u) :=
    intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [hlhs, hrhs, tikhonovGamma_self, mul_one] at *
  linarith [hibp]

/-- Supercritical and critical extended-real index regimes ($1 < \varepsilon_i$ or
$\varepsilon_i = \varepsilon_s = 1$): $\|\dot{x}(t)\| = O(\gamma_\varepsilon(t)^{-1})$ and
$\|M(x(t))\| = O(\gamma_\varepsilon(t)^{-1})$. -/
theorem tikhonov_rates_of_one_lt_or_eq_one
    {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hM : IsMonotoneOperator M) (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hε : IsTikhonovReg t₀ ε) (hx : IsTikhonovFlowSol M ε t₀ x₀ x)
    (hidx : (1 : EReal) < epsInfIndex t₀ ε ∨
      (epsInfIndex t₀ ε = (1 : EReal) ∧ epsSupIndex t₀ ε = (1 : EReal))) :
    (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) =O[atTop] (fun t ↦ (tikhonovGamma t₀ ε t)⁻¹) ∧
      (fun t ↦ ‖M (x t)‖) =O[atTop] (fun t ↦ (tikhonovGamma t₀ ε t)⁻¹) := by
  obtain ⟨hε_cd, hε_pos, _, _⟩ := isTikhonovReg_iff.mp hε
  have hε_cont : ContinuousOn ε (Set.Ici t₀) := hε_cd.continuousOn
  obtain ⟨ξ, hξ⟩ := hne
  have hD_nn : 0 ≤ initAnchorBound x₀ 0 ξ := initAnchorBound_nonneg x₀ 0 ξ
  rcases hidx with hlt | ⟨hi1, hs1⟩
  · obtain ⟨c, hc1, hc_le⟩ :=
      exists_gt_forall_ge_of_coe_lt_sInf_Ici (c := (1 : ℝ)) (by simpa [epsInfIndex_def] using hlt)
    have hc_pos : 0 < c := zero_lt_one.trans hc1
    have hc_sub_pos : 0 < c - 1 := sub_pos.mpr hc1
    have hd_neg : ∀ u ≥ t₀, derivWithin ε (Set.Ici t₀) u ≤ 0 := fun u hu ↦ by
      have h2 := (le_div_iff₀ (sq_pos_of_pos (hε_pos u hu))).mp (hc_le u hu)
      nlinarith
    have hint_bd : ∀ t ≥ t₀,
        ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u ≤
          (c / (c - 1)) * (ε t₀ - ε t * tikhonovGamma t₀ ε t) := fun t ht ↦ by
      have hcongr1 : ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u =
          ∫ u in t₀..t, (-derivWithin ε (Set.Ici t₀) u) * tikhonovGamma t₀ ε u := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le ht] at hu
        rw [abs_of_nonpos (hd_neg u hu.1)]
      have hcongr2 : ∫ u in t₀..t, ε u ^ 2 * tikhonovGamma t₀ ε u ≤
          c⁻¹ * ∫ u in t₀..t, (-derivWithin ε (Set.Ici t₀) u) * tikhonovGamma t₀ ε u := by
        rw [← intervalIntegral.integral_const_mul]
        have hsub : uIcc t₀ t ⊆ Set.Ici t₀ := by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self
        have hε_d_cont : ContinuousOn (derivWithin ε (Set.Ici t₀)) (Set.Ici t₀) :=
          hε_cd.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl
        have hγ_cont : ContinuousOn (tikhonovGamma t₀ ε) (Set.Ici t₀) := fun u hu ↦
          (hasDerivWithinAt_tikhonovGamma hε_cont hu).continuousWithinAt
        refine intervalIntegral.integral_mono_on ht
          (((hε_cont.pow 2).mul hγ_cont).mono hsub).intervalIntegrable
          ((continuousOn_const.mul ((hε_d_cont.neg).mul hγ_cont)).mono hsub).intervalIntegrable
          fun u hu ↦ ?_
        have h2 : c * ε u ^ 2 ≤ -derivWithin ε (Set.Ici t₀) u :=
          (le_div_iff₀ (sq_pos_of_pos (hε_pos u hu.1))).mp (hc_le u hu.1)
        have h3 : ε u ^ 2 ≤ c⁻¹ * (-derivWithin ε (Set.Ici t₀) u) := by
          calc ε u ^ 2 = c⁻¹ * (c * ε u ^ 2) := by field_simp [hc_pos.ne']
            _ ≤ c⁻¹ * (-derivWithin ε (Set.Ici t₀) u) :=
                mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc_pos.le)
        calc ε u ^ 2 * tikhonovGamma t₀ ε u
            ≤ (c⁻¹ * (-derivWithin ε (Set.Ici t₀) u)) * tikhonovGamma t₀ ε u :=
              mul_le_mul_of_nonneg_right h3 (tikhonovGamma_pos t₀ ε u).le
          _ = c⁻¹ * ((-derivWithin ε (Set.Ici t₀) u) * tikhonovGamma t₀ ε u) := by ring
      have hibp := integral_neg_derivWithin_mul_tikhonovGamma hε_cd ht
      have hmul : ((c - 1) / c) *
          ∫ u in t₀..t, (-derivWithin ε (Set.Ici t₀) u) * tikhonovGamma t₀ ε u ≤
          ε t₀ - ε t * tikhonovGamma t₀ ε t := by
        rw [show (c - 1) / c = 1 - c⁻¹ by field_simp [hc_pos.ne']]
        linarith
      have hmul2 := mul_le_mul_of_nonneg_left hmul (div_pos hc_pos hc_sub_pos).le
      calc ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u
          = ∫ u in t₀..t, (-derivWithin ε (Set.Ici t₀) u) * tikhonovGamma t₀ ε u := hcongr1
        _ = (c / (c - 1) * ((c - 1) / c)) *
              ∫ u in t₀..t, (-derivWithin ε (Set.Ici t₀) u) * tikhonovGamma t₀ ε u := by
            rw [show c / (c - 1) * ((c - 1) / c) = 1 by
              field_simp [hc_pos.ne', hc_sub_pos.ne'], one_mul]
        _ ≤ c / (c - 1) * (ε t₀ - ε t * tikhonovGamma t₀ ε t) := by
            simpa only [mul_assoc] using hmul2
    have hεγ_le : ∀ t ≥ t₀, ε t * tikhonovGamma t₀ ε t ≤ ε t₀ := fun t ht ↦ by
      let P : ℝ → ℝ := derivWithin (tikhonovGamma t₀ ε) (Set.Ici t₀)
      have hP_eq : ∀ u ≥ t₀, P u = ε u * tikhonovGamma t₀ ε u :=
        fun u hu ↦ derivWithin_tikhonovGamma hε_cont hu
      have hP_cont : ContinuousOn P (Set.Ici t₀) := fun u hu ↦
        ((hasDerivWithinAt_derivWithin_tikhonovGamma hε_cd hu).continuousWithinAt)
      have hP_anti : AntitoneOn P (Set.Ici t₀) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici t₀) hP_cont ?_ ?_
        · rw [interior_Ici]
          exact fun u (hu : t₀ < u) ↦
            ((hasDerivWithinAt_derivWithin_tikhonovGamma hε_cd hu.le).hasDerivAt
              (Ici_mem_nhds hu)).differentiableAt.differentiableWithinAt
        · rw [interior_Ici]
          intro u (hu : t₀ < u)
          rw [((hasDerivWithinAt_derivWithin_tikhonovGamma hε_cd hu.le).hasDerivAt
            (Ici_mem_nhds hu)).deriv]
          have h2 : c * ε u ^ 2 ≤ -derivWithin ε (Set.Ici t₀) u :=
            (le_div_iff₀ (sq_pos_of_pos (hε_pos u hu.le))).mp (hc_le u hu.le)
          have h3 : derivWithin ε (Set.Ici t₀) u + ε u ^ 2 ≤ 0 := by
            nlinarith [sq_nonneg (ε u)]
          exact mul_nonpos_of_nonpos_of_nonneg h3 (tikhonovGamma_pos t₀ ε u).le
      simpa only [hP_eq t ht, hP_eq t₀ le_rfl, tikhonovGamma_self, mul_one] using
        hP_anti le_rfl ht ht
    let C₁ : ℝ := ‖M x₀‖ + 2 * initAnchorBound x₀ 0 ξ * (ε t₀ + (c / (c - 1)) * ε t₀)
    have hbd_main : ∀ t ≥ t₀,
        ‖M x₀‖ + 2 * initAnchorBound x₀ 0 ξ *
          (ε t₀ + ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u) ≤ C₁ := by
      intro t ht
      have hεγ_nn : 0 ≤ ε t * tikhonovGamma t₀ ε t :=
        mul_nonneg (hε_pos t ht).le (tikhonovGamma_pos t₀ ε t).le
      have hint_c : ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u ≤
          (c / (c - 1)) * ε t₀ :=
        (hint_bd t ht).trans
          (mul_le_mul_of_nonneg_left (by linarith) (div_pos hc_pos hc_sub_pos).le)
      dsimp only [C₁]; nlinarith
    have hvel_O : (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) =O[atTop]
        (fun t ↦ (tikhonovGamma t₀ ε t)⁻¹) := by
      refine IsBigO.of_bound C₁ ?_
      filter_upwards [eventually_ge_atTop t₀] with t ht
      rw [Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (inv_nonneg.mpr (tikhonovGamma_pos t₀ ε t).le)]
      have hpt := (tikhonov_pointwise_vel_and_op_le hM hξ hε_cd hε_pos hx ht).1
      calc ‖derivWithin x (Set.Ici t₀) t‖
          ≤ (tikhonovGamma t₀ ε t)⁻¹ * (‖M x₀‖ + 2 * initAnchorBound x₀ 0 ξ *
              (ε t₀ + ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u)) := hpt
        _ ≤ (tikhonovGamma t₀ ε t)⁻¹ * C₁ :=
            mul_le_mul_of_nonneg_left (hbd_main t ht) (inv_nonneg.mpr (tikhonovGamma_pos t₀ ε t).le)
        _ = C₁ * (tikhonovGamma t₀ ε t)⁻¹ := mul_comm _ _
    have hop_O : (fun t ↦ ‖M (x t)‖) =O[atTop] (fun t ↦ (tikhonovGamma t₀ ε t)⁻¹) := by
      refine IsBigO.of_bound (C₁ + 2 * initAnchorBound x₀ 0 ξ * ε t₀) ?_
      filter_upwards [eventually_ge_atTop t₀] with t ht
      rw [Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (inv_nonneg.mpr (tikhonovGamma_pos t₀ ε t).le)]
      have hpt := (tikhonov_pointwise_vel_and_op_le hM hξ hε_cd hε_pos hx ht).2
      have hγ_pos : 0 < tikhonovGamma t₀ ε t := tikhonovGamma_pos t₀ ε t
      have hε_inv : ε t ≤ ε t₀ * (tikhonovGamma t₀ ε t)⁻¹ := by
        calc ε t = (ε t * tikhonovGamma t₀ ε t) * (tikhonovGamma t₀ ε t)⁻¹ := by
              field_simp [hγ_pos.ne']
          _ ≤ ε t₀ * (tikhonovGamma t₀ ε t)⁻¹ :=
              mul_le_mul_of_nonneg_right (hεγ_le t ht) (inv_nonneg.mpr hγ_pos.le)
      have hA : (tikhonovGamma t₀ ε t)⁻¹ * (‖M x₀‖ + 2 * initAnchorBound x₀ 0 ξ *
          (ε t₀ + ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u)) ≤
          (tikhonovGamma t₀ ε t)⁻¹ * C₁ :=
        mul_le_mul_of_nonneg_left (hbd_main t ht) (inv_nonneg.mpr hγ_pos.le)
      have hB : 2 * initAnchorBound x₀ 0 ξ * ε t ≤
          2 * initAnchorBound x₀ 0 ξ * (ε t₀ * (tikhonovGamma t₀ ε t)⁻¹) :=
        mul_le_mul_of_nonneg_left hε_inv (by linarith)
      linarith
    exact ⟨hvel_O, hop_O⟩
  · have heq_crit : ∀ t ≥ t₀, derivWithin ε (Set.Ici t₀) t + ε t ^ 2 = 0 := by
      intro t ht
      have hi1' : sInf ((fun t ↦ ((-derivWithin ε (Set.Ici t₀) t / ε t ^ 2 : ℝ) : EReal)) ''
          Set.Ici t₀) = ((1 : ℝ) : EReal) := by
        simpa [epsInfIndex_def] using hi1
      have hs1' : sSup ((fun t ↦ ((-derivWithin ε (Set.Ici t₀) t / ε t ^ 2 : ℝ) : EReal)) ''
          Set.Ici t₀) = ((1 : ℝ) : EReal) := by
        simpa [epsSupIndex_def] using hs1
      have hratio := (sInf_eq_coe_and_sSup_eq_coe_Ici_iff.mp ⟨hi1', hs1'⟩) t ht
      rw [div_eq_one_iff_eq (sq_pos_of_pos (hε_pos t ht)).ne'] at hratio
      linarith
    have hvel_O : (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) =O[atTop]
        (fun t ↦ (tikhonovGamma t₀ ε t)⁻¹) := by
      refine IsBigO.of_bound ((‖M x₀‖ / ε t₀ + 2 * initAnchorBound x₀ 0 ξ) * ε t₀) ?_
      filter_upwards [eventually_ge_atTop t₀] with t ht
      rw [Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (inv_nonneg.mpr (tikhonovGamma_pos t₀ ε t).le)]
      obtain ⟨hprod, hvel, _⟩ :=
        tikhonov_norm_le_of_derivWithin_add_sq_eq_zero hM hξ hε_cd hε_pos heq_crit hx ht
      have hγ_pos : 0 < tikhonovGamma t₀ ε t := tikhonovGamma_pos t₀ ε t
      have hε_eq : ε t = ε t₀ * (tikhonovGamma t₀ ε t)⁻¹ := by
        rw [← hprod]; field_simp [hγ_pos.ne']
      refine hvel.trans_eq ?_; rw [hε_eq]; ring
    have hop_O : (fun t ↦ ‖M (x t)‖) =O[atTop] (fun t ↦ (tikhonovGamma t₀ ε t)⁻¹) := by
      refine IsBigO.of_bound ((‖M x₀‖ / ε t₀ + 4 * initAnchorBound x₀ 0 ξ) * ε t₀) ?_
      filter_upwards [eventually_ge_atTop t₀] with t ht
      rw [Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (inv_nonneg.mpr (tikhonovGamma_pos t₀ ε t).le)]
      obtain ⟨hprod, _, hop⟩ :=
        tikhonov_norm_le_of_derivWithin_add_sq_eq_zero hM hξ hε_cd hε_pos heq_crit hx ht
      have hγ_pos : 0 < tikhonovGamma t₀ ε t := tikhonovGamma_pos t₀ ε t
      have hε_eq : ε t = ε t₀ * (tikhonovGamma t₀ ε t)⁻¹ := by
        rw [← hprod]; field_simp [hγ_pos.ne']
      refine hop.trans_eq ?_; rw [hε_eq]; ring
    exact ⟨hvel_O, hop_O⟩

/-- Subcritical extended-real index regime ($-1 < \varepsilon_i \le \varepsilon_s < 1$):
$\|\dot{x}(t)\| = O(\varepsilon(t))$ and $\|M(x(t))\| = O(\varepsilon(t))$. -/
theorem tikhonov_rates_of_between_neg_one_and_one
    {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hM : IsMonotoneOperator M) (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hε : IsTikhonovReg t₀ ε) (hx : IsTikhonovFlowSol M ε t₀ x₀ x)
    (hidx : (-1 : EReal) < epsInfIndex t₀ ε ∧ epsSupIndex t₀ ε < (1 : EReal)) :
    (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) =O[atTop] ε ∧
      (fun t ↦ ‖M (x t)‖) =O[atTop] ε := by
  obtain ⟨hε_cd, hε_pos, _, _⟩ := isTikhonovReg_iff.mp hε
  have hε_cont : ContinuousOn ε (Set.Ici t₀) := hε_cd.continuousOn
  obtain ⟨ξ, hξ⟩ := hne
  obtain ⟨m, hm_nn, hm_lt, hm_bd⟩ :=
    exists_nonneg_lt_one_forall_abs_le_of_sInf_sSup_Ici
      (a := t₀) (f := fun t ↦ -derivWithin ε (Set.Ici t₀) t / ε t ^ 2)
      ⟨by simpa [epsInfIndex_def] using hidx.1, by simpa [epsSupIndex_def] using hidx.2⟩
  have h1m_pos : 0 < 1 - m := sub_pos.mpr hm_lt
  have hε_abs_bd : ∀ u ≥ t₀, |derivWithin ε (Set.Ici t₀) u| ≤ m * ε u ^ 2 := fun u hu ↦ by
    have h2 := hm_bd u hu
    rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos (hε_pos u hu))] at h2
    exact (div_le_iff₀ (sq_pos_of_pos (hε_pos u hu))).mp h2
  have hneg_bd : ∀ u ≥ t₀,
      m * (-derivWithin ε (Set.Ici t₀) u) ≤ ε u ^ 2 := fun u hu ↦ by
    have h1 := neg_le_abs (derivWithin ε (Set.Ici t₀) u)
    have h2 := h1.trans (hε_abs_bd u hu)
    by_cases hm0 : m = 0
    · rw [hm0, zero_mul]; exact sq_nonneg _
    · have hm_le1 : m * m ≤ 1 := by nlinarith [hm_nn, hm_lt]
      calc m * (-derivWithin ε (Set.Ici t₀) u)
          ≤ m * (m * ε u ^ 2) := mul_le_mul_of_nonneg_left h2 hm_nn
        _ = (m * m) * ε u ^ 2 := by ring
        _ ≤ 1 * ε u ^ 2 := mul_le_mul_of_nonneg_right hm_le1 (sq_nonneg _)
        _ = ε u ^ 2 := one_mul _
  have hint_bd : ∀ t ≥ t₀,
      ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u ≤
        (m / (1 - m)) * (ε t * tikhonovGamma t₀ ε t - ε t₀) := fun t ht ↦ by
    have hsub : uIcc t₀ t ⊆ Set.Ici t₀ := by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self
    have hε_d_cont : ContinuousOn (derivWithin ε (Set.Ici t₀)) (Set.Ici t₀) :=
      hε_cd.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl
    have hγ_cont : ContinuousOn (tikhonovGamma t₀ ε) (Set.Ici t₀) := fun u hu ↦
      (hasDerivWithinAt_tikhonovGamma hε_cont hu).continuousWithinAt
    have hibp := integral_neg_derivWithin_mul_tikhonovGamma hε_cd ht
    have hmono1 : ∫ u in t₀..t, m * ((-derivWithin ε (Set.Ici t₀) u) * tikhonovGamma t₀ ε u) ≤
        ∫ u in t₀..t, ε u ^ 2 * tikhonovGamma t₀ ε u := by
      refine intervalIntegral.integral_mono_on ht
        ((continuousOn_const.mul ((hε_d_cont.neg).mul hγ_cont)).mono hsub).intervalIntegrable
        (((hε_cont.pow 2).mul hγ_cont).mono hsub).intervalIntegrable fun u hu ↦ ?_
      calc m * ((-derivWithin ε (Set.Ici t₀) u) * tikhonovGamma t₀ ε u)
          = (m * (-derivWithin ε (Set.Ici t₀) u)) * tikhonovGamma t₀ ε u := by ring
        _ ≤ ε u ^ 2 * tikhonovGamma t₀ ε u :=
            mul_le_mul_of_nonneg_right (hneg_bd u hu.1) (tikhonovGamma_pos t₀ ε u).le
    rw [intervalIntegral.integral_const_mul] at hmono1
    have hneg_ge : -(1 - m) *
        ∫ u in t₀..t, (-derivWithin ε (Set.Ici t₀) u) * tikhonovGamma t₀ ε u ≤
        ε t * tikhonovGamma t₀ ε t - ε t₀ := by linarith
    have hmono2 : ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u ≤
        m * ∫ u in t₀..t, ε u ^ 2 * tikhonovGamma t₀ ε u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht
        (((hε_d_cont.abs).mul hγ_cont).mono hsub).intervalIntegrable
        ((continuousOn_const.mul ((hε_cont.pow 2).mul hγ_cont)).mono hsub).intervalIntegrable
        fun u hu ↦ ?_
      calc |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u
          ≤ (m * ε u ^ 2) * tikhonovGamma t₀ ε u :=
            mul_le_mul_of_nonneg_right (hε_abs_bd u hu.1) (tikhonovGamma_pos t₀ ε u).le
        _ = m * (ε u ^ 2 * tikhonovGamma t₀ ε u) := by ring
    have hcomb : (1 - m) * ∫ u in t₀..t, ε u ^ 2 * tikhonovGamma t₀ ε u ≤
        ε t * tikhonovGamma t₀ ε t - ε t₀ := by
      have h3 : ∫ u in t₀..t, (-derivWithin ε (Set.Ici t₀) u) * tikhonovGamma t₀ ε u ≤
          ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u := by
        refine intervalIntegral.integral_mono_on ht
          (((hε_d_cont.neg).mul hγ_cont).mono hsub).intervalIntegrable
          (((hε_d_cont.abs).mul hγ_cont).mono hsub).intervalIntegrable fun u _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (neg_le_abs _) (tikhonovGamma_pos t₀ ε u).le
      nlinarith
    have hdiv_le : ∫ u in t₀..t, ε u ^ 2 * tikhonovGamma t₀ ε u ≤
        (1 - m)⁻¹ * (ε t * tikhonovGamma t₀ ε t - ε t₀) := by
      have h4 := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr h1m_pos.le)
      rwa [inv_mul_cancel_left₀ h1m_pos.ne'] at h4
    calc ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u
        ≤ m * ∫ u in t₀..t, ε u ^ 2 * tikhonovGamma t₀ ε u := hmono2
      _ ≤ m * ((1 - m)⁻¹ * (ε t * tikhonovGamma t₀ ε t - ε t₀)) :=
          mul_le_mul_of_nonneg_left hdiv_le hm_nn
      _ = (m / (1 - m)) * (ε t * tikhonovGamma t₀ ε t - ε t₀) := by ring
  have hε0_le : ∀ t ≥ t₀, ε t₀ ≤ ε t * tikhonovGamma t₀ ε t := fun t ht ↦ by
    let P : ℝ → ℝ := derivWithin (tikhonovGamma t₀ ε) (Set.Ici t₀)
    have hP_eq : ∀ u ≥ t₀, P u = ε u * tikhonovGamma t₀ ε u :=
      fun u hu ↦ derivWithin_tikhonovGamma hε_cont hu
    have hP_cont : ContinuousOn P (Set.Ici t₀) := fun u hu ↦
      ((hasDerivWithinAt_derivWithin_tikhonovGamma hε_cd hu).continuousWithinAt)
    have hP_mono : MonotoneOn P (Set.Ici t₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici t₀) hP_cont ?_ ?_
      · rw [interior_Ici]
        exact fun u (hu : t₀ < u) ↦
          ((hasDerivWithinAt_derivWithin_tikhonovGamma hε_cd hu.le).hasDerivAt
            (Ici_mem_nhds hu)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro u (hu : t₀ < u)
        rw [((hasDerivWithinAt_derivWithin_tikhonovGamma hε_cd hu.le).hasDerivAt
          (Ici_mem_nhds hu)).deriv]
        have hneg : -derivWithin ε (Set.Ici t₀) u ≤ m * ε u ^ 2 :=
          (neg_le_abs _).trans (hε_abs_bd u hu.le)
        have h3 : 0 ≤ derivWithin ε (Set.Ici t₀) u + ε u ^ 2 := by
          nlinarith [sq_nonneg (ε u)]
        exact mul_nonneg h3 (tikhonovGamma_pos t₀ ε u).le
    simpa only [hP_eq t ht, hP_eq t₀ le_rfl, tikhonovGamma_self, mul_one] using
      hP_mono le_rfl ht ht
  have hpt_bd : ∀ t ≥ t₀,
      (tikhonovGamma t₀ ε t)⁻¹ * (‖M x₀‖ + 2 * initAnchorBound x₀ 0 ξ *
        (ε t₀ + ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u)) ≤
        (‖M x₀‖ / ε t₀ + 2 * initAnchorBound x₀ 0 ξ * (1 + m / (1 - m))) * ε t := by
    intro t ht
    have hγ_pos : 0 < tikhonovGamma t₀ ε t := tikhonovGamma_pos t₀ ε t
    have hε0_pos : 0 < ε t₀ := hε_pos t₀ le_rfl
    have hD_nn : 0 ≤ initAnchorBound x₀ 0 ξ := initAnchorBound_nonneg x₀ 0 ξ
    have hγ_inv : (tikhonovGamma t₀ ε t)⁻¹ ≤ (ε t₀)⁻¹ * ε t := by
      calc (tikhonovGamma t₀ ε t)⁻¹ = (ε t₀)⁻¹ * (ε t₀ * (tikhonovGamma t₀ ε t)⁻¹) := by
            field_simp [hε0_pos.ne']
        _ ≤ (ε t₀)⁻¹ * ((ε t * tikhonovGamma t₀ ε t) * (tikhonovGamma t₀ ε t)⁻¹) := by
            gcongr; exact hε0_le t ht
        _ = (ε t₀)⁻¹ * ε t := by field_simp [hγ_pos.ne']
    have hint_pos : ε t₀ + ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u ≤
        (1 + m / (1 - m)) * (ε t * tikhonovGamma t₀ ε t) := by
      have hb := hint_bd t ht
      have h0 : 0 ≤ (m / (1 - m)) * ε t₀ :=
        mul_nonneg (div_nonneg hm_nn h1m_pos.le) hε0_pos.le
      have h1_le : ε t₀ ≤ ε t * tikhonovGamma t₀ ε t := hε0_le t ht
      have h_eq : (1 + m / (1 - m)) * (ε t * tikhonovGamma t₀ ε t) =
          ε t * tikhonovGamma t₀ ε t + (m / (1 - m)) * (ε t * tikhonovGamma t₀ ε t) := by ring
      linarith [hb, h0, h1_le, h_eq]
    have h1 : (tikhonovGamma t₀ ε t)⁻¹ * ‖M x₀‖ ≤ (‖M x₀‖ / ε t₀) * ε t := by
      calc (tikhonovGamma t₀ ε t)⁻¹ * ‖M x₀‖
          ≤ ((ε t₀)⁻¹ * ε t) * ‖M x₀‖ := mul_le_mul_of_nonneg_right hγ_inv (norm_nonneg _)
        _ = (‖M x₀‖ / ε t₀) * ε t := by ring
    have h2 : (tikhonovGamma t₀ ε t)⁻¹ * (2 * initAnchorBound x₀ 0 ξ *
        (ε t₀ + ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u)) ≤
        (2 * initAnchorBound x₀ 0 ξ * (1 + m / (1 - m))) * ε t := by
      calc (tikhonovGamma t₀ ε t)⁻¹ * (2 * initAnchorBound x₀ 0 ξ *
            (ε t₀ + ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u))
          ≤ (tikhonovGamma t₀ ε t)⁻¹ * (2 * initAnchorBound x₀ 0 ξ *
              ((1 + m / (1 - m)) * (ε t * tikhonovGamma t₀ ε t))) := by
            gcongr
        _ = (2 * initAnchorBound x₀ 0 ξ * (1 + m / (1 - m))) * ε t := by
            field_simp [hγ_pos.ne']
    linarith
  have hvel_O : (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) =O[atTop] ε := by
    refine IsBigO.of_bound (‖M x₀‖ / ε t₀ + 2 * initAnchorBound x₀ 0 ξ * (1 + m / (1 - m))) ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (hε_pos t ht).le]
    exact (tikhonov_pointwise_vel_and_op_le hM hξ hε_cd hε_pos hx ht).1.trans (hpt_bd t ht)
  have hop_O : (fun t ↦ ‖M (x t)‖) =O[atTop] ε := by
    refine IsBigO.of_bound
      (‖M x₀‖ / ε t₀ + 2 * initAnchorBound x₀ 0 ξ * (1 + m / (1 - m)) +
        2 * initAnchorBound x₀ 0 ξ) ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (hε_pos t ht).le]
    have hpt := (tikhonov_pointwise_vel_and_op_le hM hξ hε_cd hε_pos hx ht).2
    linarith [hpt_bd t ht]
  exact ⟨hvel_O, hop_O⟩

/-- Full extended-real index rate theorem (`thm:Tikh:eps`): under `IsTikhonovReg t₀ ε` and the
index dichotomy `1 < ε_i` or `-1 < ε_i ≤ ε_s < 1` or `ε_i = ε_s = 1`, both `‖ẋ(t)‖` and
`‖M(x(t))‖` satisfy the corresponding asymptotic rate and `x(t) → π_{zer M}(0)` strongly. -/
theorem tikhonov_rates_and_tendsto_of_epsIndex
    {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hM : IsMonotoneOperator M) (hcont : Continuous M) (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hε : IsTikhonovReg t₀ ε) (hx : IsTikhonovFlowSol M ε t₀ x₀ x)
    (hidx : (1 : EReal) < epsInfIndex t₀ ε ∨
      ((-1 : EReal) < epsInfIndex t₀ ε ∧ epsSupIndex t₀ ε < (1 : EReal)) ∨
      (epsInfIndex t₀ ε = (1 : EReal) ∧ epsSupIndex t₀ ε = (1 : EReal))) :
    (((1 : EReal) < epsInfIndex t₀ ε ∨
        (epsInfIndex t₀ ε = (1 : EReal) ∧ epsSupIndex t₀ ε = (1 : EReal))) →
      (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) =O[atTop] (fun t ↦ (tikhonovGamma t₀ ε t)⁻¹) ∧
      (fun t ↦ ‖M (x t)‖) =O[atTop] (fun t ↦ (tikhonovGamma t₀ ε t)⁻¹)) ∧
    (((-1 : EReal) < epsInfIndex t₀ ε ∧ epsSupIndex t₀ ε < (1 : EReal)) →
      (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) =O[atTop] ε ∧
      (fun t ↦ ‖M (x t)‖) =O[atTop] ε) ∧
    Tendsto x atTop (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M) 0)) := by
  have h1 := fun h ↦ tikhonov_rates_of_one_lt_or_eq_one hM hne hε hx h
  have h2 := fun h ↦ tikhonov_rates_of_between_neg_one_and_one hM hne hε hx h
  obtain ⟨_, hε_pos, hε_zero, hε_div⟩ := isTikhonovReg_iff.mp hε
  have hM_zero : Tendsto (fun t ↦ ‖M (x t)‖) atTop (𝓝 0) := by
    have hγ_zero : Tendsto (fun t ↦ (tikhonovGamma t₀ ε t)⁻¹) atTop (𝓝 0) :=
      (tendsto_tikhonovGamma_atTop hε_div).inv_tendsto_atTop
    rcases hidx with hlt | hbet | heq
    · exact (h1 (Or.inl hlt)).2.trans_tendsto hγ_zero
    · exact (h2 hbet).2.trans_tendsto hε_zero
    · exact (h1 (Or.inr heq)).2.trans_tendsto hγ_zero
  exact ⟨h1, h2,
    tikhonov_tendsto_nearestPointProj_of_tendsto_norm_zero hM hcont hne hε hx hM_zero⟩

end ExtendedRealIndexRates

/-! ### Section 6: Power-Law and Logarithmic Regularization Schedules -/

section PowerLawAndLogSchedules

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Verification of `IsTikhonovReg t₀ (fun t ↦ α / t)`, exact formula for `tikhonovGamma`, and
extended-real index `epsInfIndex = epsSupIndex = (1 / α : ℝ)` for $t_0 > 0, \alpha > 0$. -/
theorem isTikhonovReg_alpha_div_t {t₀ α : ℝ} (ht₀ : 0 < t₀) (hα : 0 < α) :
    IsTikhonovReg t₀ (fun t ↦ α / t) ∧
      (∀ t ≥ t₀, tikhonovGamma t₀ (fun u ↦ α / u) t = (t / t₀) ^ α) ∧
      epsInfIndex t₀ (fun t ↦ α / t) = ((1 / α : ℝ) : EReal) ∧
      epsSupIndex t₀ (fun t ↦ α / t) = ((1 / α : ℝ) : EReal) := by
  have hpos : ∀ t ≥ t₀, 0 < α / t := fun t ht ↦ div_pos hα (lt_of_lt_of_le ht₀ ht)
  have hcd : ContDiffOn ℝ 1 (fun t ↦ α / t) (Set.Ici t₀) :=
    contDiffOn_const.div contDiffOn_id fun t ht ↦ (lt_of_lt_of_le ht₀ ht).ne'
  have hzero : Tendsto (fun t ↦ α / t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul α
  have hint_eq : ∀ t ≥ t₀, ∫ u in t₀..t, α / u = α * (Real.log t - Real.log t₀) := by
    intro t ht
    have hcont_log : ContinuousOn (fun u ↦ α * Real.log u) (uIcc t₀ t) := by
      rw [uIcc_of_le ht]
      exact continuousOn_const.mul (Real.continuousOn_log.mono fun u hu ↦
        (lt_of_lt_of_le ht₀ hu.1).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont_log (fun u hu ↦ ?_)
      ((hcd.continuousOn.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)
        ).intervalIntegrable)]
    · ring
    · rw [min_eq_left ht] at hu
      have hd := ((Real.hasDerivAt_log (lt_of_lt_of_le ht₀ hu.1.le).ne').const_mul α).congr_deriv
        (by rw [← div_eq_mul_inv])
      exact hd.hasDerivWithinAt
  have hdiv : Tendsto (fun t ↦ ∫ u in t₀..t, α / u) atTop atTop := by
    have hev : (fun t ↦ ∫ u in t₀..t, α / u) =ᶠ[atTop]
        fun t ↦ α * (Real.log t - Real.log t₀) := by
      filter_upwards [eventually_ge_atTop t₀] with t ht using hint_eq t ht
    rw [tendsto_congr' hev]
    exact (Real.tendsto_log_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hα
  have hγ_eq : ∀ t ≥ t₀, tikhonovGamma t₀ (fun u ↦ α / u) t = (t / t₀) ^ α := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
    rw [tikhonovGamma_apply, hint_eq t ht, ← Real.log_div ht_pos.ne' ht₀.ne', mul_comm,
      Real.rpow_def_of_pos (div_pos ht_pos ht₀)]
  have hratio : ∀ t ≥ t₀,
      -derivWithin (fun u ↦ α / u) (Set.Ici t₀) t / (α / t) ^ 2 = 1 / α := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
    have hd : HasDerivWithinAt (fun u ↦ α / u) (-α / t ^ 2) (Set.Ici t₀) t :=
      (((hasDerivAt_const t α).div (hasDerivAt_id t) ht_pos.ne').congr_deriv
        (by simp)).hasDerivWithinAt
    rw [hd.derivWithin (uniqueDiffOn_Ici t₀ t ht)]
    field_simp [hα.ne', ht_pos.ne']
  obtain ⟨hinf, hsup⟩ := sInf_eq_coe_and_sSup_eq_coe_Ici_iff.mpr hratio
  exact ⟨isTikhonovReg_iff.mpr ⟨hcd, hpos, hzero, hdiv⟩, hγ_eq,
    by simpa only [epsInfIndex_def] using hinf,
    by simpa only [epsSupIndex_def] using hsup⟩

/-- Corollary `thm:Tikh:q=1`: for $\varepsilon(t) = \alpha / t$ with $\alpha > 0$ and $t_0 > 0$,
$\|\dot{x}(t)\| = O(t^{-\min(\alpha, 1)})$, $\|M(x(t))\| = O(t^{-\min(\alpha, 1)})$, and
$x(t) \to \pi_{\mathrm{zer}\,M}(0)$ strongly as $t \to +\infty$. -/
theorem tikhonov_alpha_div_t_rates_and_tendsto
    {M : H → H} {t₀ α : ℝ} {x₀ : H} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hα : 0 < α) (hM : IsMonotoneOperator M) (hcont : Continuous M)
    (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hx : IsTikhonovFlowSol M (fun t ↦ α / t) t₀ x₀ x) :
    (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) =O[atTop] (fun t ↦ 1 / t ^ min α 1) ∧
      (fun t ↦ ‖M (x t)‖) =O[atTop] (fun t ↦ 1 / t ^ min α 1) ∧
      Tendsto x atTop (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M) 0)) := by
  obtain ⟨hreg, hγ_eq, hinf, hsup⟩ := isTikhonovReg_alpha_div_t ht₀ hα
  have hidx : (1 : EReal) < epsInfIndex t₀ (fun t ↦ α / t) ∨
      ((-1 : EReal) < epsInfIndex t₀ (fun t ↦ α / t) ∧
        epsSupIndex t₀ (fun t ↦ α / t) < (1 : EReal)) ∨
      (epsInfIndex t₀ (fun t ↦ α / t) = (1 : EReal) ∧
        epsSupIndex t₀ (fun t ↦ α / t) = (1 : EReal)) := by
    rcases lt_trichotomy α 1 with hlt | rfl | hgt
    · refine Or.inl ?_
      rw [hinf, ← EReal.coe_one, EReal.coe_lt_coe_iff, lt_div_iff₀ hα, one_mul]
      exact hlt
    · refine Or.inr (Or.inr ?_)
      rw [hinf, hsup, one_div_one, EReal.coe_one]
      exact ⟨rfl, rfl⟩
    · refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · rw [hinf, show (-1 : EReal) = ((-1 : ℝ) : EReal) by rfl, EReal.coe_lt_coe_iff]
        linarith [div_pos one_pos hα]
      · rw [hsup, ← EReal.coe_one, EReal.coe_lt_coe_iff, div_lt_one hα]
        exact hgt
  obtain ⟨h1, h2, htend⟩ := tikhonov_rates_and_tendsto_of_epsIndex hM hcont hne hreg hx hidx
  have hγ_inv_eq : (fun t ↦ (tikhonovGamma t₀ (fun u ↦ α / u) t)⁻¹) =ᶠ[atTop]
      fun t ↦ t₀ ^ α * (1 / t ^ α) := by
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [hγ_eq t ht, Real.div_rpow (lt_of_lt_of_le ht₀ ht).le ht₀.le, inv_div]
    ring
  rcases le_or_gt α 1 with hle | hgt
  · have hmin : min α 1 = α := min_eq_left hle
    simp_rw [hmin]
    rcases hle.eq_or_lt with rfl | hlt
    · obtain ⟨hv, hm⟩ := h1 (Or.inr ⟨by rw [hinf, one_div_one, EReal.coe_one],
        by rw [hsup, one_div_one, EReal.coe_one]⟩)
      have hrate : (fun t ↦ (tikhonovGamma t₀ (fun u ↦ 1 / u) t)⁻¹) =O[atTop]
          fun t ↦ 1 / t ^ (1 : ℝ) := by
        refine (IsBigO.of_bound t₀ ?_).congr' hγ_inv_eq.symm EventuallyEq.rfl
        filter_upwards [eventually_ge_atTop t₀] with t ht
        have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
        have h1_eq : ∀ y : ℝ, y ^ (1 : ℝ) = y := Real.rpow_one
        simp_rw [h1_eq]
        rw [Real.norm_of_nonneg (mul_nonneg ht₀.le (div_nonneg zero_le_one ht_pos.le)),
          Real.norm_of_nonneg (div_nonneg zero_le_one ht_pos.le)]
      exact ⟨hv.trans hrate, hm.trans hrate, htend⟩
    · obtain ⟨hv, hm⟩ := h1 (Or.inl (by
        rw [hinf, ← EReal.coe_one, EReal.coe_lt_coe_iff, lt_div_iff₀ hα, one_mul]; exact hlt))
      have hrate : (fun t ↦ (tikhonovGamma t₀ (fun u ↦ α / u) t)⁻¹) =O[atTop]
          fun t ↦ 1 / t ^ α := by
        refine (IsBigO.of_bound (t₀ ^ α) ?_).congr' hγ_inv_eq.symm EventuallyEq.rfl
        filter_upwards [eventually_ge_atTop t₀] with t ht
        have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht₀.le _)
            (div_nonneg zero_le_one (Real.rpow_nonneg ht_pos.le _))),
          Real.norm_of_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg ht_pos.le _))]
      exact ⟨hv.trans hrate, hm.trans hrate, htend⟩
  · have hmin : min α 1 = 1 := min_eq_right hgt.le
    simp_rw [hmin]
    obtain ⟨hv, hm⟩ := h2 ⟨by
        rw [hinf, show (-1 : EReal) = ((-1 : ℝ) : EReal) by rfl, EReal.coe_lt_coe_iff]
        linarith [div_pos one_pos hα],
      by rw [hsup, ← EReal.coe_one, EReal.coe_lt_coe_iff, div_lt_one hα]; exact hgt⟩
    have hα_O : (fun t ↦ α / t) =O[atTop] fun t ↦ 1 / t ^ (1 : ℝ) := by
      refine IsBigO.of_bound α ?_
      filter_upwards [eventually_ge_atTop t₀] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
      rw [Real.rpow_one, Real.norm_of_nonneg (div_nonneg hα.le ht_pos.le),
        Real.norm_of_nonneg (div_nonneg zero_le_one ht_pos.le)]
      exact le_of_eq (by ring)
    exact ⟨hv.trans hα_O, hm.trans hα_O, htend⟩

/-- Verification of `IsTikhonovReg t₀ (fun t ↦ α / t ^ q)`, exact formula for `tikhonovGamma`,
nonnegative lower index $0 \le \varepsilon_i$, and upper index
$\varepsilon_s = q / (\alpha t_0^{1-q})$ for $t_0 > 0$, $0 < q < 1$, $\alpha > 0$. -/
theorem isTikhonovReg_alpha_div_rpow {t₀ α q : ℝ} (ht₀ : 0 < t₀) (hα : 0 < α)
    (hq0 : 0 < q) (hq1 : q < 1) :
    IsTikhonovReg t₀ (fun t ↦ α / t ^ q) ∧
      (∀ t ≥ t₀, tikhonovGamma t₀ (fun u ↦ α / u ^ q) t =
        Real.exp (α / (1 - q) * (t ^ (1 - q) - t₀ ^ (1 - q)))) ∧
      (0 : EReal) ≤ epsInfIndex t₀ (fun t ↦ α / t ^ q) ∧
      epsSupIndex t₀ (fun t ↦ α / t ^ q) = ((q / (α * t₀ ^ (1 - q)) : ℝ) : EReal) := by
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hpos : ∀ t ≥ t₀, 0 < α / t ^ q := fun t ht ↦
    div_pos hα (Real.rpow_pos_of_pos (lt_of_lt_of_le ht₀ ht) q)
  have hcd : ContDiffOn ℝ 1 (fun t ↦ α / t ^ q) (Set.Ici t₀) := by
    refine contDiffOn_const.div ?_ fun t ht ↦
      (Real.rpow_pos_of_pos (lt_of_lt_of_le ht₀ ht) q).ne'
    exact contDiffOn_id.rpow_const_of_ne fun t ht ↦ (lt_of_lt_of_le ht₀ ht).ne'
  have hzero : Tendsto (fun t ↦ α / t ^ q) atTop (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ ↦ t ^ (-q)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hq0
    have hmul : Tendsto (fun t : ℝ ↦ α * t ^ (-q)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hpow.const_mul α
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [Real.rpow_neg (lt_of_lt_of_le ht₀ ht).le, div_eq_mul_inv]
  have hint_eq : ∀ t ≥ t₀,
      ∫ u in t₀..t, α / u ^ q = α / (1 - q) * (t ^ (1 - q) - t₀ ^ (1 - q)) := by
    intro t ht
    have hcont_pow : ContinuousOn (fun u ↦ α / (1 - q) * u ^ (1 - q)) (uIcc t₀ t) := by
      rw [uIcc_of_le ht]
      refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ ?_)
      exact Or.inl (lt_of_lt_of_le ht₀ hu.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont_pow (fun u hu ↦ ?_)
      ((hcd.continuousOn.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)
        ).intervalIntegrable)]
    · ring
    · rw [min_eq_left ht] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le ht₀ hu.1.le
      have hd0 : HasDerivAt (fun r : ℝ ↦ r ^ (1 - q)) ((1 - q) * u ^ (1 - q - 1)) u :=
        Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')
      have hd1 : HasDerivAt (fun r : ℝ ↦ α / (1 - q) * r ^ (1 - q)) (α / u ^ q) u :=
        (hd0.const_mul (α / (1 - q))).congr_deriv (by
          have hsub : 1 - q - 1 = -q := by ring
          rw [hsub, Real.rpow_neg hu_pos.le]
          have hpow_ne : u ^ q ≠ 0 := (Real.rpow_pos_of_pos hu_pos q).ne'
          field_simp [h1q_pos.ne', hpow_ne])
      exact hd1.hasDerivWithinAt
  have hdiv : Tendsto (fun t ↦ ∫ u in t₀..t, α / u ^ q) atTop atTop := by
    have hev : (fun t ↦ ∫ u in t₀..t, α / u ^ q) =ᶠ[atTop]
        fun t ↦ α / (1 - q) * (t ^ (1 - q) - t₀ ^ (1 - q)) := by
      filter_upwards [eventually_ge_atTop t₀] with t ht using hint_eq t ht
    rw [tendsto_congr' hev]
    exact ((tendsto_rpow_atTop h1q_pos).atTop_add tendsto_const_nhds).const_mul_atTop
      (div_pos hα h1q_pos)
  have hγ_eq : ∀ t ≥ t₀,
      tikhonovGamma t₀ (fun u ↦ α / u ^ q) t =
        Real.exp (α / (1 - q) * (t ^ (1 - q) - t₀ ^ (1 - q))) := fun t ht ↦ by
    rw [tikhonovGamma_apply, hint_eq t ht]
  have hratio : ∀ t ≥ t₀,
      -derivWithin (fun u ↦ α / u ^ q) (Set.Ici t₀) t / (α / t ^ q) ^ 2 =
        q / (α * t ^ (1 - q)) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
    have hpow_pos : 0 < t ^ q := Real.rpow_pos_of_pos ht_pos q
    have hd_rpow : HasDerivAt (fun u ↦ u ^ q) (q * t ^ (q - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
    have hd : HasDerivWithinAt (fun u ↦ α / u ^ q)
        (-(α * (q * t ^ (q - 1))) / (t ^ q) ^ 2) (Set.Ici t₀) t :=
      (((hasDerivAt_const t α).div hd_rpow hpow_pos.ne').congr_deriv (by ring)).hasDerivWithinAt
    rw [hd.derivWithin (uniqueDiffOn_Ici t₀ t ht)]
    have hsub1 : t ^ (q - 1) = t ^ q / t := by rw [Real.rpow_sub ht_pos, Real.rpow_one]
    have hsub2 : t ^ (1 - q) = t / t ^ q := by rw [Real.rpow_sub ht_pos, Real.rpow_one]
    rw [hsub1, hsub2]
    field_simp [hα.ne', hpow_pos.ne', ht_pos.ne']
  have hinf_nn : (0 : EReal) ≤ epsInfIndex t₀ (fun t ↦ α / t ^ q) := by
    rw [epsInfIndex_def]
    refine le_sInf ?_
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    rw [hratio t ht, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact div_nonneg hq0.le (mul_nonneg hα.le (Real.rpow_nonneg (lt_of_lt_of_le ht₀ ht).le _))
  have hsup_eq : epsSupIndex t₀ (fun t ↦ α / t ^ q) = ((q / (α * t₀ ^ (1 - q)) : ℝ) : EReal) := by
    rw [epsSupIndex_def]
    refine le_antisymm ?_ ?_
    · refine sSup_le ?_
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [hratio t ht, EReal.coe_le_coe_iff]
      have hpow_le : t₀ ^ (1 - q) ≤ t ^ (1 - q) :=
        Real.rpow_le_rpow ht₀.le ht h1q_pos.le
      exact div_le_div_of_nonneg_left hq0.le
        (mul_pos hα (Real.rpow_pos_of_pos ht₀ (1 - q)))
        (mul_le_mul_of_nonneg_left hpow_le hα.le)
    · refine le_sSup ⟨t₀, le_rfl, ?_⟩
      dsimp only; rw [hratio t₀ le_rfl]
  exact ⟨isTikhonovReg_iff.mpr ⟨hcd, hpos, hzero, hdiv⟩, hγ_eq, hinf_nn, hsup_eq⟩

/-- Corollary `thm:Tikh:0<q<1`: for $\varepsilon(t) = \alpha / t^q$ with $t_0 > 0$, $0 < q < 1$,
$\alpha > 0$, and $q < \alpha t_0^{1-q}$, $\|\dot{x}(t)\| = O(t^{-q})$,
$\|M(x(t))\| = O(t^{-q})$, and $x(t) \to \pi_{\mathrm{zer}\,M}(0)$ strongly as $t \to +\infty$. -/
theorem tikhonov_alpha_div_rpow_rates_and_tendsto
    {M : H → H} {t₀ α q : ℝ} {x₀ : H} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < α) (hcond : q < α * t₀ ^ (1 - q))
    (hM : IsMonotoneOperator M) (hcont : Continuous M)
    (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hx : IsTikhonovFlowSol M (fun t ↦ α / t ^ q) t₀ x₀ x) :
    (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) =O[atTop] (fun t ↦ 1 / t ^ q) ∧
      (fun t ↦ ‖M (x t)‖) =O[atTop] (fun t ↦ 1 / t ^ q) ∧
      Tendsto x atTop (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M) 0)) := by
  obtain ⟨hreg, _, hinf_nn, hsup_eq⟩ := isTikhonovReg_alpha_div_rpow ht₀ hα hq0 hq1
  have hinf_gt : (-1 : EReal) < epsInfIndex t₀ (fun t ↦ α / t ^ q) :=
    lt_of_lt_of_le (by
      rw [show (-1 : EReal) = ((-1 : ℝ) : EReal) by rfl, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
      norm_num) hinf_nn
  have hsup_lt : epsSupIndex t₀ (fun t ↦ α / t ^ q) < (1 : EReal) := by
    rw [hsup_eq, ← EReal.coe_one, EReal.coe_lt_coe_iff]
    exact (div_lt_one (mul_pos hα (Real.rpow_pos_of_pos ht₀ (1 - q)))).mpr hcond
  obtain ⟨_, h2, htend⟩ := tikhonov_rates_and_tendsto_of_epsIndex hM hcont hne hreg hx
    (Or.inr (Or.inl ⟨hinf_gt, hsup_lt⟩))
  obtain ⟨hv, hm⟩ := h2 ⟨hinf_gt, hsup_lt⟩
  have hε_O : (fun t ↦ α / t ^ q) =O[atTop] fun t ↦ 1 / t ^ q := by
    refine IsBigO.of_bound α ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have hpow_pos : 0 < t ^ q := Real.rpow_pos_of_pos (lt_of_lt_of_le ht₀ ht) q
    rw [Real.norm_of_nonneg (div_pos hα hpow_pos).le,
      Real.norm_of_nonneg (div_pos one_pos hpow_pos).le]
    exact le_of_eq (by ring)
  exact ⟨hv.trans hε_O, hm.trans hε_O, htend⟩

/-- Verification of `IsTikhonovReg t₀ (fun t ↦ 1 / (t * Real.log t))`, exact formula
`γ_ε(t) = log t / log t₀`, and strict supercritical lower index
`1 < log t₀ + 1 ≤ ε_i` for $t_0 > 1$. -/
theorem isTikhonovReg_inv_t_mul_log {t₀ : ℝ} (ht₀ : 1 < t₀) :
    IsTikhonovReg t₀ (fun t ↦ 1 / (t * Real.log t)) ∧
      (∀ t ≥ t₀, tikhonovGamma t₀ (fun u ↦ 1 / (u * Real.log u)) t = Real.log t / Real.log t₀) ∧
      (1 : EReal) < epsInfIndex t₀ (fun t ↦ 1 / (t * Real.log t)) := by
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans ht₀
  have hlog_t₀ : 0 < Real.log t₀ := Real.log_pos ht₀
  have hden_pos : ∀ t ≥ t₀, 0 < t * Real.log t := fun t ht ↦
    mul_pos (lt_of_lt_of_le ht₀_pos ht) (Real.log_pos (lt_of_lt_of_le ht₀ ht))
  have hcd : ContDiffOn ℝ 1 (fun t ↦ 1 / (t * Real.log t)) (Set.Ici t₀) := by
    refine contDiffOn_const.div (contDiffOn_id.mul ?_) fun t ht ↦ (hden_pos t ht).ne'
    exact Real.contDiffOn_log.mono fun t ht ↦ (lt_of_lt_of_le ht₀_pos ht).ne'
  have hzero : Tendsto (fun t ↦ 1 / (t * Real.log t)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t ↦ t * Real.log t) atTop atTop :=
      tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop
    exact hmul.inv_tendsto_atTop.congr fun t ↦ (one_div (t * Real.log t)).symm
  have hint_eq : ∀ t ≥ t₀,
      ∫ u in t₀..t, 1 / (u * Real.log u) = Real.log (Real.log t) - Real.log (Real.log t₀) := by
    intro t ht
    have hcont_ll : ContinuousOn (fun u ↦ Real.log (Real.log u)) (uIcc t₀ t) := by
      rw [uIcc_of_le ht]
      exact Real.continuousOn_log.comp
        (Real.continuousOn_log.mono fun u hu ↦ (lt_of_lt_of_le ht₀_pos hu.1).ne')
        fun u hu ↦ (Real.log_pos (lt_of_lt_of_le ht₀ hu.1)).ne'
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont_ll (fun u hu ↦ ?_)
      ((hcd.continuousOn.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)
        ).intervalIntegrable)
    rw [min_eq_left ht] at hu
    have hu_gt : 1 < u := lt_of_lt_of_le ht₀ hu.1.le
    have hu_pos : 0 < u := zero_lt_one.trans hu_gt
    have hd_log : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu_pos.ne'
    have hd_ll : HasDerivAt (fun r ↦ Real.log (Real.log r)) (1 / (u * Real.log u)) u :=
      (hd_log.log (Real.log_pos hu_gt).ne').congr_deriv (by
        have hlog_ne : Real.log u ≠ 0 := (Real.log_pos hu_gt).ne'
        field_simp [hu_pos.ne', hlog_ne])
    exact hd_ll.hasDerivWithinAt
  have hdiv : Tendsto (fun t ↦ ∫ u in t₀..t, 1 / (u * Real.log u)) atTop atTop := by
    have hev : (fun t ↦ ∫ u in t₀..t, 1 / (u * Real.log u)) =ᶠ[atTop]
        fun t ↦ Real.log (Real.log t) - Real.log (Real.log t₀) := by
      filter_upwards [eventually_ge_atTop t₀] with t ht using hint_eq t ht
    rw [tendsto_congr' hev]
    exact (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).atTop_add tendsto_const_nhds
  have hγ_eq : ∀ t ≥ t₀,
      tikhonovGamma t₀ (fun u ↦ 1 / (u * Real.log u)) t = Real.log t / Real.log t₀ := by
    intro t ht
    have hlt : 1 < t := lt_of_lt_of_le ht₀ ht
    rw [tikhonovGamma_apply, hint_eq t ht, Real.exp_sub, Real.exp_log (Real.log_pos hlt),
      Real.exp_log hlog_t₀]
  have hratio : ∀ t ≥ t₀,
      -derivWithin (fun u ↦ 1 / (u * Real.log u)) (Set.Ici t₀) t / (1 / (t * Real.log t)) ^ 2 =
        Real.log t + 1 := by
    intro t ht
    have ht_gt : 1 < t := lt_of_lt_of_le ht₀ ht
    have ht_pos : 0 < t := zero_lt_one.trans ht_gt
    have hd_den : HasDerivAt (fun u ↦ u * Real.log u) (Real.log t + 1) t := by
      have hd := (hasDerivAt_id t).mul (Real.hasDerivAt_log ht_pos.ne')
      exact hd.congr_deriv (by
        dsimp only [id_eq]
        rw [one_mul, mul_inv_cancel₀ ht_pos.ne', add_comm])
    have hd_inv : HasDerivWithinAt (fun u ↦ 1 / (u * Real.log u))
        (-(Real.log t + 1) / (t * Real.log t) ^ 2) (Set.Ici t₀) t :=
      (((hasDerivAt_const t (1 : ℝ)).div hd_den (hden_pos t ht).ne').congr_deriv
        (by ring)).hasDerivWithinAt
    rw [hd_inv.derivWithin (uniqueDiffOn_Ici t₀ t ht)]
    have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht_gt).ne'
    have hden_ne : (t * Real.log t) ^ 2 ≠ 0 := pow_ne_zero 2 (hden_pos t ht).ne'
    field_simp [ht_pos.ne', hlog_ne, hden_ne]
  have hinf_gt : (1 : EReal) < epsInfIndex t₀ (fun t ↦ 1 / (t * Real.log t)) := by
    have hlt_coe : (1 : EReal) < ((Real.log t₀ + 1 : ℝ) : EReal) := by
      rw [← EReal.coe_one, EReal.coe_lt_coe_iff]; linarith
    refine lt_of_lt_of_le hlt_coe ?_
    rw [epsInfIndex_def]
    refine le_sInf ?_
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    rw [hratio t ht, EReal.coe_le_coe_iff]
    linarith [Real.log_le_log ht₀_pos ht]
  exact ⟨isTikhonovReg_iff.mpr ⟨hcd, fun t ht ↦ one_div_pos.mpr (hden_pos t ht), hzero, hdiv⟩,
    hγ_eq, hinf_gt⟩

/-- Corollary `thm:Tikh:loglog`: for $\varepsilon(t) = \frac{1}{t \log t}$ ($t_0 > 1$),
$\|\dot{x}(t)\| = O(\frac{1}{\log t})$, $\|M(x(t))\| = O(\frac{1}{\log t})$, and
$x(t) \to \pi_{\mathrm{zer}\,M}(0)$ strongly as $t \to +\infty$. -/
theorem tikhonov_inv_t_mul_log_rates_and_tendsto
    {M : H → H} {t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (ht₀ : 1 < t₀) (hM : IsMonotoneOperator M) (hcont : Continuous M)
    (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hx : IsTikhonovFlowSol M (fun t ↦ 1 / (t * Real.log t)) t₀ x₀ x) :
    (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) =O[atTop] (fun t ↦ 1 / Real.log t) ∧
      (fun t ↦ ‖M (x t)‖) =O[atTop] (fun t ↦ 1 / Real.log t) ∧
      Tendsto x atTop (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M) 0)) := by
  obtain ⟨hreg, hγ_eq, hinf_gt⟩ := isTikhonovReg_inv_t_mul_log ht₀
  obtain ⟨h1, _, htend⟩ := tikhonov_rates_and_tendsto_of_epsIndex hM hcont hne hreg hx
    (Or.inl hinf_gt)
  obtain ⟨hv, hm⟩ := h1 (Or.inl hinf_gt)
  have hγ_O : (fun t ↦ (tikhonovGamma t₀ (fun u ↦ 1 / (u * Real.log u)) t)⁻¹) =O[atTop]
      fun t ↦ 1 / Real.log t := by
    refine IsBigO.of_bound (Real.log t₀) ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [hγ_eq t ht, inv_div]
    have hlog_t₀ : 0 < Real.log t₀ := Real.log_pos ht₀
    have hlog_t : 0 < Real.log t := Real.log_pos (lt_of_lt_of_le ht₀ ht)
    rw [Real.norm_of_nonneg (div_nonneg hlog_t₀.le hlog_t.le),
      Real.norm_of_nonneg (div_nonneg zero_le_one hlog_t.le)]
    exact le_of_eq (by ring)
  exact ⟨hv.trans hγ_O, hm.trans hγ_O, htend⟩

end PowerLawAndLogSchedules

/-! ### Section 7: Infinite-Dimensional `ℓ²(ℕ)` Non-Vacuity Witness -/

section InfiniteDimensionalWitness

private def pairSwap : Equiv.Perm ℕ where
  toFun n := if n % 2 = 0 then n + 1 else n - 1
  invFun n := if n % 2 = 0 then n + 1 else n - 1
  left_inv n := by
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have hn : 1 ≤ n := by omega
      have h1 : (n - 1) % 2 = 0 := by omega
      simp [h, h1]; omega
  right_inv n := by
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have hn : 1 ≤ n := by omega
      have h1 : (n - 1) % 2 = 0 := by omega
      simp [h, h1]; omega

/-- Block-$2\times 2$ skew-symmetric rotation operator on $\ell^2(\mathbb{N})$: acts on pairs
$(x_{2k}, x_{2k+1})$ by $(x_{2k}, x_{2k+1}) \mapsto (-x_{2k+1}, x_{2k})$. It is linear,
isometric, $1$-Lipschitz, skew-adjoint ($\langle Tx, x \rangle = 0$), and monotone. -/
noncomputable def skewPairLp (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ if n % 2 = 0 then -(x : ℕ → ℝ) (n + 1) else (x : ℕ → ℝ) (n - 1), by
    refine memℓp_gen ?_
    have hx_sum : Summable fun n : ℕ ↦ ‖(x : ℕ → ℝ) n‖ ^ (2 : ℝ) := by
      simpa using (lp.memℓp x).summable (by norm_num)
    have hcomp : Summable fun n : ℕ ↦ ‖(x : ℕ → ℝ) (pairSwap n)‖ ^ (2 : ℝ) :=
      pairSwap.summable_iff.mpr hx_sum
    refine hcomp.congr fun n ↦ ?_
    dsimp only [pairSwap, Equiv.coe_fn_mk]
    simpa only [ENNReal.toReal_ofNat] using by
      split_ifs <;> simp [norm_neg]⟩

@[simp, grind =]
theorem skewPairLp_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    (skewPairLp x : ℕ → ℝ) n =
      if n % 2 = 0 then -(x : ℕ → ℝ) (n + 1) else (x : ℕ → ℝ) (n - 1) := rfl

theorem skewPairLp_add (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    skewPairLp (x + y) = skewPairLp x + skewPairLp y := by
  ext n
  simp only [skewPairLp_apply, lp.coeFn_add, Pi.add_apply]
  split_ifs <;> ring

theorem skewPairLp_sub (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    skewPairLp (x - y) = skewPairLp x - skewPairLp y := by
  ext n
  simp only [skewPairLp_apply, lp.coeFn_sub, Pi.sub_apply]
  split_ifs <;> ring

theorem inner_skewPairLp_self (x : lp (fun _ : ℕ ↦ ℝ) 2) : ⟪skewPairLp x, x⟫_ℝ = 0 := by
  rw [lp.inner_eq_tsum]
  let f : ℕ → ℝ := fun n ↦ ⟪(skewPairLp x : ℕ → ℝ) n, (x : ℕ → ℝ) n⟫_ℝ
  have hsum : Summable f := lp.summable_inner (skewPairLp x) x
  have heven : Summable fun k : ℕ ↦ f (2 * k) :=
    hsum.comp_injective (mul_right_injective₀ two_ne_zero)
  have hodd : Summable fun k : ℕ ↦ f (2 * k + 1) :=
    hsum.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))
  have hsplit : ∑' n : ℕ, f n = (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) :=
    (heven.hasSum.even_add_odd hodd.hasSum).tsum_eq
  change ∑' n : ℕ, f n = 0
  rw [hsplit, ← heven.tsum_add hodd]
  have hpair : ∀ k : ℕ, f (2 * k) + f (2 * k + 1) = 0 := fun k ↦ by
    have he0 : (2 * k) % 2 = 0 := by omega
    have ho0 : (2 * k + 1) % 2 ≠ 0 := by omega
    dsimp only [f]
    simp only [RCLike.inner_apply, conj_trivial, skewPairLp_apply, he0, ↓reduceIte, ho0,
      Nat.add_sub_cancel]
    ring
  have hfun : (fun k : ℕ ↦ f (2 * k) + f (2 * k + 1)) = fun _ ↦ 0 := funext hpair
  rw [hfun, tsum_zero]

theorem norm_skewPairLp (x : lp (fun _ : ℕ ↦ ℝ) 2) : ‖skewPairLp x‖ = ‖x‖ := by
  have hsq : ‖skewPairLp x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      lp.inner_eq_tsum, lp.inner_eq_tsum, ← pairSwap.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    dsimp only [pairSwap, Equiv.coe_fn_mk]
    simp only [skewPairLp_apply, RCLike.inner_apply, conj_trivial]
    by_cases hn : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [hn, h1]
    · have h1n : 1 ≤ n := by omega
      have h1 : (n - 1) % 2 = 0 := by omega
      have h2 : n - 1 + 1 = n := by omega
      simp [hn, h1, h2]
  nlinarith [norm_nonneg (skewPairLp x), norm_nonneg x]

theorem lipschitzWith_skewPairLp : LipschitzWith 1 skewPairLp := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← skewPairLp_sub, norm_skewPairLp]

theorem isMonotoneOperator_skewPairLp : IsMonotoneOperator skewPairLp :=
  isMonotoneOperator_iff.mpr fun x y ↦ by
    rw [← skewPairLp_sub, inner_skewPairLp_self]

/-- Shifted block-rotation operator $M(x) = J(x - a)$ on $\ell^2(\mathbb{N})$, where $J$ is
`skewPairLp` and $a \in \ell^2(\mathbb{N})$ is a prescribed zero point. -/
noncomputable def skewShiftedLp (a x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  skewPairLp (x - a)

@[simp, grind =]
theorem skewShiftedLp_apply (a x : lp (fun _ : ℕ ↦ ℝ) 2) :
    skewShiftedLp a x = skewPairLp (x - a) := rfl

theorem isMonotoneOperator_skewShiftedLp (a : lp (fun _ : ℕ ↦ ℝ) 2) :
    IsMonotoneOperator (skewShiftedLp a) :=
  isMonotoneOperator_iff.mpr fun x y ↦ by
    simp only [skewShiftedLp_apply]
    have hsub : x - a - (y - a) = x - y := by abel
    rw [← skewPairLp_sub, hsub, inner_skewPairLp_self]

theorem lipschitzWith_skewShiftedLp (a : lp (fun _ : ℕ ↦ ℝ) 2) :
    LipschitzWith 1 (skewShiftedLp a) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa only [skewShiftedLp_apply, dist_sub_right] using
    lipschitzWith_skewPairLp.dist_le_mul (x - a) (y - a)

theorem zeroSet_skewShiftedLp (a : lp (fun _ : ℕ ↦ ℝ) 2) :
    MonotoneEquation.zeroSet (skewShiftedLp a) = {a} := by
  ext x
  rw [MonotoneEquation.mem_zeroSet_iff, Set.mem_singleton_iff, skewShiftedLp_apply]
  constructor
  · intro hx
    have hnorm : ‖x - a‖ = 0 := by
      rw [← norm_skewPairLp (x - a), hx, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rintro rfl
    rw [sub_self]
    ext n
    simp [skewPairLp_apply]

/-- Non-vacuity witness on the genuinely infinite-dimensional real Hilbert space
`lp (fun _ : ℕ ↦ ℝ) 2`: the shifted $2\times 2$ block rotation `M = skewShiftedLp a` (with
$a = e_0 \ne 0$, monotone and $1$-Lipschitz, hence non-potential and non-cocoercive) and the
schedule $\varepsilon(t) = 1 / t$ on $[1, +\infty)$ jointly satisfy every hypothesis of
`tikhonov_alpha_div_t_rates_and_tendsto` and `tikhonov_rates_and_tendsto_of_epsIndex`, yielding a
nontrivial trajectory $x$ with $x_0 = 0 \ne a$, $x(t) \to a = \pi_{\mathrm{zer}\,M}(0)$, and
$\|\dot{x}(t)\| = O(1/t)$, $\|M(x(t))\| = O(1/t)$. -/
theorem tikhonov_lp_nat_two_nonvacuity_witness :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ (a : lp (fun _ : ℕ ↦ ℝ) 2) (x : ℝ → lp (fun _ : ℕ ↦ ℝ) 2),
        a ≠ 0 ∧
        IsMonotoneOperator (skewShiftedLp a) ∧
        Continuous (skewShiftedLp a) ∧
        MonotoneEquation.zeroSet (skewShiftedLp a) = {a} ∧
        Metric.nearestPointProj (MonotoneEquation.zeroSet (skewShiftedLp a)) 0 = a ∧
        IsTikhonovFlowSol (skewShiftedLp a) (fun t ↦ 1 / t) 1 0 x ∧
        (fun t ↦ ‖derivWithin x (Set.Ici 1) t‖) =O[atTop] (fun t ↦ 1 / t) ∧
        (fun t ↦ ‖skewShiftedLp a (x t)‖) =O[atTop] (fun t ↦ 1 / t) ∧
        Tendsto x atTop (𝓝 a) := by
  refine ⟨MonotoneEquation.not_finiteDimensional_lp_nat_two, ?_⟩
  let a : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have ha_ne : a ≠ 0 := fun h0 ↦ by
    have hcoord : (a : ℕ → ℝ) 0 = 1 := by simp [a, lp.single_apply]
    have hcoord0 : (0 : lp (fun _ : ℕ ↦ ℝ) 2) 0 = 0 := rfl
    rw [h0] at hcoord; linarith
  have hM : IsMonotoneOperator (skewShiftedLp a) := isMonotoneOperator_skewShiftedLp a
  have hlip : LipschitzWith 1 (skewShiftedLp a) := lipschitzWith_skewShiftedLp a
  have hcont : Continuous (skewShiftedLp a) := hlip.continuous
  have hzero_set : MonotoneEquation.zeroSet (skewShiftedLp a) = {a} := zeroSet_skewShiftedLp a
  have hne : (MonotoneEquation.zeroSet (skewShiftedLp a)).Nonempty :=
    ⟨a, hzero_set ▸ Set.mem_singleton a⟩
  have hproj : Metric.nearestPointProj (MonotoneEquation.zeroSet (skewShiftedLp a)) 0 = a := by
    have hmem := nearestPointProj_zeroSet_mem hM hcont hne 0
    have hmem' :
        Metric.nearestPointProj (MonotoneEquation.zeroSet (skewShiftedLp a)) 0 ∈ ({a} : Set _) := by
      simpa only [hzero_set] using hmem
    exact Set.mem_singleton_iff.mp hmem'
  have hε_cont : ContinuousOn (fun t : ℝ ↦ 1 / t) (Set.Ici 1) :=
    continuousOn_const.div continuousOn_id fun t ht ↦ (lt_of_lt_of_le zero_lt_one ht).ne'
  obtain ⟨x, hx, -⟩ := existsUnique_isTikhonovFlowSol_of_lipschitzWith hlip hε_cont (0 : lp _ 2)
  have hrates := tikhonov_alpha_div_t_rates_and_tendsto (M := skewShiftedLp a) zero_lt_one
    zero_lt_one hM hcont hne (by simpa only [one_div] using hx)
  have hmin : min (1 : ℝ) 1 = 1 := min_self 1
  simp only [hmin, Real.rpow_one, one_div, hproj] at hrates
  exact ⟨a, x, ha_ne, hM, hcont, hzero_set, hproj, hx,
    by simpa only [one_div] using hrates.1,
    by simpa only [one_div] using hrates.2.1, hrates.2.2⟩

end InfiniteDimensionalWitness

end Papers.arxiv_2406_00852
