module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeksha Tomer, Bankim Chandra Mandal,
   "Dirichlet-Neumann and Neumann-Neumann Waveform Relaxation Methods for PDEs with Time Delay",
   arXiv:2408.11171 (v1), https://arxiv.org/abs/2408.11171v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See Papers/arxiv_2408_11171/README.md. -/

public import Papers.arxiv_2408_11171.WaveDefs
public import Papers.arxiv_2408_11171.LaplaceBVP

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parabolic Reaction-Diffusion PDE with Time Delay: DNWR and NNWR Convergence

Half-line Dirichlet-Neumann (DNWR) and Neumann-Neumann (NNWR) waveform relaxation for the parabolic
reaction-diffusion equation with constant time delay from `arXiv:2408.11171v1`, proved
unconditionally in Lean with standard axioms:
1. **Unconditional classical uniqueness (`0 < τ`)**: step-by-step damped parabolic maximum-principle
   uniqueness on `[L, ∞) × [-τ, T)`, `(-∞, L] × [-τ, T)`, and `ℝ × [-τ, T)`.
2. **DNWR and NNWR convergence**: exact subdomain reflection formulas, interface recurrences
   `h^k(t) = (1 - 2θ)^k h^0(t)` and `h^k(t) = (1 - 4θ)^k h^0(t)`, linear rates, two-iteration
   convergence at `θ = 1/2` and `θ = 1/4` irrespective of `T`, and inhomogeneous corollaries.
3. **Bromwich classical existence, benchmarks, and literal-sign counterexample**: explicit Bromwich
   half-line Dirichlet solution, non-trivial DNWR/NNWR trajectories, benchmark instantiations, and
   stationary non-convergence under the literal unoriented NNWR sign.

## Main declarations
* `parabolic_dirichlet_right_unique`, `parabolic_neumann_right_unique`,
  `parabolic_dirichlet_left_unique`, `parabolic_neumann_left_unique`, `parabolic_delay_model_unique`
* `parabolic_dnwr_step`, `parabolic_dnwr_interface_eq`, `parabolic_dnwr_linear_convergence`,
  `parabolic_dnwr_subdomain_linear_convergence`, `parabolic_dnwr_two_iter_convergence`,
  `parabolic_dnwr_inhomogeneous_error`, `parabolic_nnwr_step`, `parabolic_nnwr_interface_eq`,
  `parabolic_nnwr_linear_convergence`, `parabolic_nnwr_subdomain_linear_convergence`,
  `parabolic_nnwr_two_iter_convergence`, `parabolic_nnwr_inhomogeneous_error`
* `parabolicCanonicalAbscissa`, `parabolicCanonicalDirichletLeft`,
  `isParabolicDirichletLeftSol_canonical`, `exists_nontrivial_parabolic_dnwr_seq`,
  `exists_nontrivial_parabolic_nnwr_seq`, `parabolic_nnwr_literal_stationary`,
  `parabolic_nnwr_literal_not_convergent`

## Source correspondence
* `templateArxiv.tex`: `\label{eq_1}`–`\label{eq_33}`, and Section 5.1 (Cases 1 and 2).

## Formalization notes
* Section 2.2 prints `∂_x φ_i^k = ∂_x e_1^k - ∂_x e_2^k` for `i = 1, 2`, whereas the proof's
  Laplace system uses `-∂_x φ_2^k = ∂_x e_1^k - ∂_x e_2^k` on `Ω_2`. Under the literal sign
  (`IsParabolicNNWRLiteralSeq`), `h^k(t) = h^0(t)` for all `k` (`parabolic_nnwr_literal_stationary`,
  `parabolic_nnwr_literal_not_convergent`). See `Papers/arxiv_2408_11171/README.md`
  (`## Formalization Notes`). -/

public section

namespace Papers.arxiv_2408_11171

open Complex Filter MeasureTheory Set Topology

/-! ### 1. Unconditional Half-Line Classical Uniqueness (`0 < τ`) -/

private lemma hasDerivWithinAt_nonpos_of_isMaxOn_Ici {g : ℝ → ℝ} {L R d : ℝ} (hLR : L < R)
    (hmax : ∀ y ∈ Icc L R, g y ≤ g L) (hd : HasDerivWithinAt g d (Ici L) L) : d ≤ 0 := by
  have htend := (hasDerivWithinAt_iff_tendsto_slope' (show L ∉ Ioi L from lt_irrefl L)).mp
    (hd.mono Ioi_subset_Ici_self)
  refine le_of_tendsto htend ?_
  filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hLR))] with y hy
  rw [slope_def_field]; exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hmax y ⟨hy.1.le, hy.2.le⟩)) (sub_pos.mpr hy.1).le
private lemma hasDerivAt_time_nonneg_of_isMaxOn_Icc {f : ℝ → ℝ} {t₀ t_star d : ℝ} (ht : t₀ < t_star)
    (hmax : ∀ s ∈ Icc t₀ t_star, f s ≤ f t_star) (hd : HasDerivAt f d t_star) : 0 ≤ d := by
  have htend := (hasDerivWithinAt_iff_tendsto_slope' (show t_star ∉ Iio t_star from lt_irrefl _)).mp
    (hd.hasDerivWithinAt (s := Iio t_star))
  refine ge_of_tendsto htend ?_
  filter_upwards [inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds ht)) self_mem_nhdsWithin] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax s ⟨hs.1.le, hs.2.le⟩)) (sub_neg.mpr hs.2).le
private lemma deriv_deriv_nonpos_of_isMaxOn_Icc {g : ℝ → ℝ} {L R x_star d2 : ℝ} (hxL : L < x_star)
    (hxR : x_star < R) (hmax : ∀ y ∈ Icc L R, g y ≤ g x_star)
    (hdiff1 : ∀ y > L, DifferentiableAt ℝ g y) (hdiff2 : HasDerivAt (deriv g) d2 x_star) :
    d2 ≤ 0 := by
  have hloc : IsLocalMax g x_star :=
    Eventually.mono (Icc_mem_nhds hxL hxR) fun y hy ↦ hmax y hy
  have hg'0 : deriv g x_star = 0 := hloc.deriv_eq_zero
  by_contra hd2_pos; push Not at hd2_pos
  have htend := (hasDerivWithinAt_iff_tendsto_slope' (show x_star ∉ Ioi x_star from lt_irrefl _)).mp
    (hdiff2.hasDerivWithinAt (s := Ioi x_star))
  obtain ⟨U, hU_nhds, hU_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (htend.eventually (Ioi_mem_nhds hd2_pos))
  obtain ⟨r, hr_pos, hrU⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let y : ℝ := min ((x_star + R) / 2) (x_star + r / 2)
  have hxy : x_star < y := lt_min (by linarith) (by linarith)
  have hyR : y < R := (min_le_left _ _).trans_lt (by linarith)
  have hyr : y < x_star + r := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope g hxy
    (fun u hu ↦ (hdiff1 u (hxL.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hdiff1 u (hxL.trans hu.1)).differentiableWithinAt)
  have hξ_le : deriv g ξ ≤ 0 := hξ_eq ▸ div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hmax y ⟨(hxL.trans hxy).le, hyR.le⟩)) (sub_pos.mpr hxy).le
  have hξ_ball : ξ ∈ Metric.ball x_star r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]; linarith [hξ.2]
  have hslope_pos : 0 < slope (deriv g) x_star ξ := hU_sub ⟨hrU hξ_ball, hξ.1⟩
  rw [slope_def_field, hg'0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hξ.1)] at hslope_pos
  linarith
private lemma parabolic_right_nonpos_step {υ a₁ τ L T t₀ t₁ x₀ : ℝ} {w : ℝ → ℝ → ℝ}
    (hτ : 0 < τ) (ht₀_nn : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁T : t₁ < T) (hx₀ : L ≤ x₀)
    (hc : ContinuousOn (Function.uncurry w) (Ici L ×ˢ Ico (-τ) T))
    (ht : ∀ x > L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ w x s) t)
    (hx : ∀ x > L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun y ↦ w y t) x)
    (hxx : ∀ x > L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ w y t)) x)
    (hp : ∀ x > L, ∀ t ∈ Ioc t₀ t₁, timeDeriv w x t - υ ^ 2 * spatialDeriv2 w x t + a₁ * w x t = 0)
    (hinit : ∀ x ≥ L, w x t₀ = 0) (htop : TendstoUniformlyOn (fun x t ↦ w x t) 0 atTop (Icc 0 t₁))
    (hbc : ∀ t ∈ Ioc t₀ t₁, w L t ≤ 0 ∨ HasDerivWithinAt (fun y ↦ w y t) 0 (Ici L) L) :
    w x₀ t₁ ≤ 0 := by
  let K : ℝ := |a₁| + 1; have hKa : 1 ≤ K + a₁ := by dsimp [K]; linarith [neg_abs_le a₁]
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let E : ℝ → ℝ := fun t ↦ Real.exp (-K * (t - t₀)); let v : ℝ → ℝ → ℝ := fun x t ↦ E t * w x t
  suffices hv : v x₀ t₁ ≤ 0 by
    by_contra hw_pos; push Not at hw_pos; linarith [mul_pos (Real.exp_pos (-K * (t₁ - t₀))) hw_pos]
  by_contra hv_pos; push Not at hv_pos
  let P : ℝ → ℝ → ℝ := fun x t ↦ (x - L - 1) ^ 2 + (2 * υ ^ 2 + 1) * (t - t₀)
  have hP_pos : 0 < P x₀ t₁ :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by positivity) (sub_pos.mpr ht₀₁))
  let ε : ℝ := v x₀ t₁ / (2 * P x₀ t₁); have hε : 0 < ε := div_pos hv_pos (by positivity)
  let Ψ : ℝ → ℝ → ℝ := fun x t ↦ v x t - ε * P x t
  have hΨ_x₀ : 0 < Ψ x₀ t₁ := by
    have heq : Ψ x₀ t₁ = v x₀ t₁ / 2 := by dsimp [Ψ, ε]; field_simp [hP_pos.ne']; ring
    linarith
  obtain ⟨B, hB⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp htop ε hε)
  let R : ℝ := max B (max (x₀ + 1) (L + 3)); have hRB : B ≤ R := le_max_left _ _
  have hx₀R : x₀ < R := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
  have hRL3 : L + 3 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hLR : L < R := by linarith
  have hΨ_R : ∀ t ∈ Icc t₀ t₁, Ψ R t < 0 := by
    intro t ht_mem
    have hw_lt : |w R t| < ε :=
      by simpa [Real.dist_eq] using hB R hRB t ⟨ht₀_nn.trans ht_mem.1, ht_mem.2⟩
    have hE_le : E t ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr ht_mem.1))
    have hv_lt : v R t < ε := by
      rcases le_or_gt (w R t) 0 with hw_np | hw_p
      · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hw_np).trans_lt hε
      · exact (mul_le_mul_of_nonneg_right hE_le hw_p.le).trans_lt
          ((one_mul _).trans_le (le_abs_self _) |>.trans_lt hw_lt)
    have hsq : 4 ≤ (R - L - 1) ^ 2 := by nlinarith
    have hlin : 0 ≤ (2 * υ ^ 2 + 1) * (t - t₀) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr ht_mem.1)
    dsimp [Ψ, P]; nlinarith
  let S : Set (ℝ × ℝ) := Icc L R ×ˢ Icc t₀ t₁
  have hS_sub : S ⊆ Ici L ×ˢ Ico (-τ) T := fun p hp ↦
    ⟨hp.1.1, ⟨by linarith [hp.2.1], hp.2.2.trans_lt ht₁T⟩⟩
  have hΨ_cont : ContinuousOn (Function.uncurry Ψ) S :=
    (((Real.continuous_exp.comp (continuous_const.mul (continuous_snd.sub continuous_const)))
      |>.continuousOn).mul (hc.mono hS_sub)).sub (by dsimp [P]; fun_prop)
  obtain ⟨⟨x_star, t_star⟩, hstar_mem, hstar_max⟩ := (isCompact_Icc.prod isCompact_Icc)
    |>.exists_isMaxOn ⟨(x₀, t₁), ⟨⟨hx₀, hx₀R.le⟩, ⟨ht₀₁.le, le_rfl⟩⟩⟩ hΨ_cont
  have hmax : ∀ x ∈ Icc L R, ∀ t ∈ Icc t₀ t₁, Ψ x t ≤ Ψ x_star t_star :=
    fun x hx_m t ht_m ↦ isMaxOn_iff.mp hstar_max (x, t) ⟨hx_m, ht_m⟩
  have hΨ_star_pos : 0 < Ψ x_star t_star :=
    hΨ_x₀.trans_le (hmax x₀ ⟨hx₀, hx₀R.le⟩ t₁ ⟨ht₀₁.le, le_rfl⟩)
  have hP_star_nn : 0 ≤ P x_star t_star :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr hstar_mem.2.1))
  have hv_star_pos : 0 < v x_star t_star := by dsimp [Ψ] at hΨ_star_pos; nlinarith
  have ht_gt : t₀ < t_star := by
    rcases hstar_mem.2.1.eq_or_lt with hEq | hgt
    · exfalso; change t₀ = t_star at hEq; dsimp [v] at hv_star_pos
      rw [← hEq, hinit x_star hstar_mem.1.1, mul_zero] at hv_star_pos; linarith
    · exact hgt
  have ht_Ioc : t_star ∈ Ioc t₀ t₁ := ⟨ht_gt, hstar_mem.2.2⟩
  have ht_Ioo : t_star ∈ Ioo 0 T := ⟨ht₀_nn.trans_lt ht_gt, hstar_mem.2.2.trans_lt ht₁T⟩
  have hx_lt_R : x_star < R :=
    hstar_mem.1.2.eq_or_lt.resolve_left fun hEq ↦ by linarith [hEq ▸ hΨ_R t_star hstar_mem.2]
  have hx_gt_L : L < x_star := by
    rcases hstar_mem.1.1.eq_or_lt with hEq | hgt
    · exfalso; subst hEq
      rcases hbc t_star ht_Ioc with hw_np | hd_zero
      · linarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-K * (t_star - t₀))).le hw_np]
      · have hd_v : HasDerivWithinAt (fun y ↦ v y t_star) 0 (Ici L) L :=
          (hd_zero.const_mul (E t_star)).congr_deriv (mul_zero _)
        have h1 : HasDerivAt (fun y : ℝ ↦ (y - L - 1) ^ 2) (-2) L :=
          ((((hasDerivAt_id' L).sub_const L).sub_const 1).pow 2).congr_deriv (by ring)
        have hd_P : HasDerivWithinAt (fun y ↦ ε * P y t_star) (-2 * ε) (Ici L) L :=
          (((h1.add_const ((2 * υ ^ 2 + 1) * (t_star - t₀))).const_mul ε).congr_deriv
            (by ring)).hasDerivWithinAt
        have hd_Ψ : HasDerivWithinAt (fun y ↦ Ψ y t_star) (2 * ε) (Ici L) L :=
          (hd_v.sub hd_P).congr_deriv (by ring)
        linarith [hasDerivWithinAt_nonpos_of_isMaxOn_Ici hLR
          (fun y hy ↦ hmax y hy t_star hstar_mem.2) hd_Ψ]
    · exact hgt
  have hdE : HasDerivAt E (-K * E t_star) t_star := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -K * (s - t₀)) (-K) t_star :=
      (((hasDerivAt_id' t_star).sub_const t₀).const_mul (-K)).congr_deriv (by ring)
    exact (Real.hasDerivAt_exp _).scomp t_star hlin |>.congr_deriv (by ring)
  have hdv_t : HasDerivAt (fun s ↦ v x_star s)
      (-K * v x_star t_star + E t_star * timeDeriv w x_star t_star) t_star := by
    have hdw_t : HasDerivAt (fun s ↦ w x_star s) (timeDeriv w x_star t_star) t_star := by
      rw [timeDeriv_apply]; exact (ht x_star hx_gt_L t_star ht_Ioo).hasDerivAt
    exact (hdE.mul hdw_t).congr_deriv (by dsimp [v]; ring)
  have hdP_t : HasDerivAt (fun s ↦ ε * P x_star s) (ε * (2 * υ ^ 2 + 1)) t_star := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (2 * υ ^ 2 + 1) * (s - t₀)) (2 * υ ^ 2 + 1) t_star :=
      (((hasDerivAt_id' t_star).sub_const t₀).const_mul (2 * υ ^ 2 + 1)).congr_deriv (by ring)
    exact ((h1.const_add ((x_star - L - 1) ^ 2)).const_mul ε).congr_deriv (by ring)
  have hdΨ_t_nonneg := hasDerivAt_time_nonneg_of_isMaxOn_Icc ht_gt
    (fun s hs ↦ hmax x_star hstar_mem.1 s ⟨hs.1, hs.2.trans hstar_mem.2.2⟩) (hdv_t.sub hdP_t)
  have hΨ_diff1 : ∀ y > L, HasDerivAt (fun u ↦ Ψ u t_star)
      (E t_star * deriv (fun z ↦ w z t_star) y - 2 * ε * (y - L - 1)) y := fun y hy ↦ by
    have hp1 : HasDerivAt (fun u : ℝ ↦ (u - L - 1) ^ 2) (2 * (y - L - 1)) y :=
      ((((hasDerivAt_id' y).sub_const L).sub_const 1).pow 2).congr_deriv (by ring)
    exact ((hx y hy t_star ht_Ioo).hasDerivAt.const_mul (E t_star)).sub
      (((hp1.add_const _).const_mul ε).congr_deriv (by ring))
  have hd2_Ψ : HasDerivAt (deriv (fun u ↦ Ψ u t_star))
      (E t_star * spatialDeriv2 w x_star t_star - 2 * ε) x_star := by
    have h1 : HasDerivAt (fun y ↦ E t_star * deriv (fun z ↦ w z t_star) y)
        (E t_star * spatialDeriv2 w x_star t_star) x_star := by
      rw [spatialDeriv2_apply]; exact (hxx x_star hx_gt_L t_star ht_Ioo).hasDerivAt.const_mul _
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * ε * (y - L - 1)) (2 * ε) x_star :=
      ((((hasDerivAt_id' x_star).sub_const L).sub_const 1).const_mul (2 * ε)).congr_deriv (by ring)
    exact (h1.sub h2).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hx_gt_L) fun y hy ↦ (hΨ_diff1 y hy).deriv)
  have hd2_nonpos := deriv_deriv_nonpos_of_isMaxOn_Icc hx_gt_L hx_lt_R
    (fun y hy ↦ hmax y hy t_star hstar_mem.2) (fun y hy ↦ (hΨ_diff1 y hy).differentiableAt) hd2_Ψ
  have hv_pde : (-K * v x_star t_star + E t_star * timeDeriv w x_star t_star) -
      υ ^ 2 * (E t_star * spatialDeriv2 w x_star t_star) + (K + a₁) * v x_star t_star = 0 := by
    dsimp [v]; linear_combination E t_star * hp x_star hx_gt_L t_star ht_Ioc
  have hdiff2_bound := mul_le_mul_of_nonneg_left
    (by linarith : E t_star * spatialDeriv2 w x_star t_star ≤ 2 * ε) (sq_nonneg υ)
  linarith [mul_pos (by linarith : 0 < K + a₁) hv_star_pos]
private lemma parabolic_right_zero_of_homogeneous {υ a₁ a₂ τ L T : ℝ} {w : ℝ → ℝ → ℝ} (hτ : 0 < τ)
    (hc : ContinuousOn (Function.uncurry w) (Ici L ×ˢ Ico (-τ) T))
    (ht : ∀ x > L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ w x s) t)
    (hx : ∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ w y t) (Ioi L))
    (hxx : ∀ x > L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ w y t)) x)
    (hpde : ∀ x > L, ∀ t ∈ Ioo 0 T, parabolicDelayOp υ a₁ a₂ τ w x t = 0)
    (hhist : ∀ x ≥ L, ∀ t ∈ Icc (-τ) 0, w x t = 0)
    (htop : ∀ t₁ ∈ Ioo 0 T, TendstoUniformlyOn (fun x t ↦ w x t) 0 atTop (Icc 0 t₁))
    (hbc : ∀ t ∈ Ioo 0 T, w L t = 0 ∨ HasDerivWithinAt (fun y ↦ w y t) 0 (Ici L) L) :
    ∀ x ≥ L, ∀ t ∈ Ico (-τ) T, w x t = 0 := by
  rcases le_or_gt T 0 with hT | hT
  · exact fun x hx_ge t ht_mem ↦ hhist x hx_ge t ⟨ht_mem.1, ht_mem.2.le.trans hT⟩
  have hx_at : ∀ x > L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun y ↦ w y t) x :=
    fun x hx_gt t ht_m ↦ (hx t ht_m).differentiableAt (Ioi_mem_nhds hx_gt)
  have hstep : ∀ n : ℕ, ∀ x ≥ L, ∀ t ∈ Ico (-τ) T, t ≤ (n : ℝ) * τ → w x t = 0 := by
    intro n; induction n with
    | zero => exact fun x hx_ge t ht_mem ht_le ↦ hhist x hx_ge t ⟨ht_mem.1, by simpa using ht_le⟩
    | succ n ih =>
      intro x₀ hx₀ t₁ ht₁_mem ht₁_le
      let t₀ : ℝ := (n : ℝ) * τ; have ht₀_nn : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg n) hτ.le
      rcases le_or_gt t₁ t₀ with hle | ht₀₁
      · exact ih x₀ hx₀ t₁ ht₁_mem hle
      have hpde_red : ∀ x > L, ∀ t ∈ Ioc t₀ t₁,
          timeDeriv w x t - υ ^ 2 * spatialDeriv2 w x t + a₁ * w x t = 0 := by
        intro x hx_gt t ht_ioc
        have ht_ioo : t ∈ Ioo 0 T := ⟨ht₀_nn.trans_lt ht_ioc.1, ht_ioc.2.trans_lt ht₁_mem.2⟩
        have hdelay_zero : w x (t - τ) = 0 := ih x hx_gt.le (t - τ)
          ⟨by linarith [ht_ioc.1], by linarith [ht_ioo.2]⟩
          (by push_cast at ht₁_le; linarith [ht_ioc.2])
        have h0 := hpde x hx_gt t ht_ioo
        rwa [parabolicDelayOp_apply, hdelay_zero, mul_zero, add_zero] at h0
      have ht₁_ioo : t₁ ∈ Ioo 0 T := ⟨ht₀_nn.trans_lt ht₀₁, ht₁_mem.2⟩
      have hinit : ∀ x ≥ L, w x t₀ = 0 :=
        fun x hx_ge ↦ ih x hx_ge t₀ ⟨by linarith, ht₀₁.trans ht₁_mem.2⟩ le_rfl
      have hle_pos := parabolic_right_nonpos_step hτ ht₀_nn ht₀₁ ht₁_mem.2 hx₀ hc ht hx_at hxx
        hpde_red hinit (htop t₁ ht₁_ioo)
        (fun t ht_m ↦ (hbc t ⟨ht₀_nn.trans_lt ht_m.1, ht_m.2.trans_lt ht₁_mem.2⟩).imp le_of_eq id)
      have hnw_top : TendstoUniformlyOn (fun x t ↦ -w x t) 0 atTop (Icc 0 t₁) := by
        rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp (htop t₁ ht₁_ioo) ε hε] with x hx_b t ht_b
        simpa [Real.dist_eq] using hx_b t ht_b
      have hle_neg := parabolic_right_nonpos_step (υ := υ) (a₁ := a₁) (w := fun x t ↦ -w x t)
        hτ ht₀_nn ht₀₁ ht₁_mem.2 hx₀ hc.neg (fun x hx_gt t ht_m ↦ (ht x hx_gt t ht_m).neg)
        (fun x hx_gt t ht_m ↦ (hx_at x hx_gt t ht_m).neg)
        (fun x hx_gt t ht_m ↦ by
          rw [show (deriv fun y ↦ -w y t) = fun y ↦ -deriv (fun z ↦ w z t) y from
            funext fun _ ↦ deriv.neg]
          exact (hxx x hx_gt t ht_m).neg)
        (fun x hx_gt t ht_m ↦ by
          rw [timeDeriv_neg, spatialDeriv2_neg]; linear_combination -hpde_red x hx_gt t ht_m)
        (fun x hx_ge ↦ by simp [hinit x hx_ge]) hnw_top
        (fun t ht_m ↦ (hbc t ⟨ht₀_nn.trans_lt ht_m.1, ht_m.2.trans_lt ht₁_mem.2⟩).imp
          (fun h0 ↦ by simp [h0]) (fun hd ↦ hd.neg.congr_deriv neg_zero))
      linarith
  intro x hx_ge t ht_mem
  refine hstep (Nat.ceil (max 0 t / τ)) x hx_ge t ht_mem ?_
  calc t ≤ max 0 t := le_max_right 0 t
    _ = (max 0 t / τ) * τ := (div_mul_cancel₀ _ hτ.ne').symm
    _ ≤ (Nat.ceil (max 0 t / τ) : ℝ) * τ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hτ.le
private lemma parabolic_right_sub_eq_zero {υ a₁ a₂ τ L T : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ} (hτ : 0 < τ)
    (hc₁ : ContinuousOn (Function.uncurry u₁) (Ici L ×ˢ Ico (-τ) T))
    (hc₂ : ContinuousOn (Function.uncurry u₂) (Ici L ×ˢ Ico (-τ) T))
    (ht₁ : ∀ x > L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ u₁ x s) t)
    (ht₂ : ∀ x > L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ u₂ x s) t)
    (hx₁ : ∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ u₁ y t) (Ioi L))
    (hx₂ : ∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ u₂ y t) (Ioi L))
    (hxx₁ : ∀ x > L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ u₁ y t)) x)
    (hxx₂ : ∀ x > L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ u₂ y t)) x)
    (hpde₁ : ∀ x > L, ∀ t ∈ Ioo 0 T, parabolicDelayOp υ a₁ a₂ τ u₁ x t = 0)
    (hpde₂ : ∀ x > L, ∀ t ∈ Ioo 0 T, parabolicDelayOp υ a₁ a₂ τ u₂ x t = 0)
    (hhist₁ : ∀ x ≥ L, ∀ t ∈ Icc (-τ) 0, u₁ x t = 0)
    (hhist₂ : ∀ x ≥ L, ∀ t ∈ Icc (-τ) 0, u₂ x t = 0)
    (htop₁ : ∀ t₁ ∈ Ioo 0 T, TendstoUniformlyOn (fun x t ↦ u₁ x t) 0 atTop (Icc 0 t₁))
    (htop₂ : ∀ t₁ ∈ Ioo 0 T, TendstoUniformlyOn (fun x t ↦ u₂ x t) 0 atTop (Icc 0 t₁))
    (hbc : ∀ t ∈ Ioo 0 T, u₁ L t - u₂ L t = 0 ∨
      HasDerivWithinAt (fun y ↦ u₁ y t - u₂ y t) 0 (Ici L) L) :
    ∀ x ≥ L, ∀ t ∈ Ico (-τ) T, u₁ x t = u₂ x t := by
  have hzero := parabolic_right_zero_of_homogeneous (w := fun x t ↦ u₁ x t - u₂ x t) hτ
    (hc₁.sub hc₂) (fun x hx_gt t ht_m ↦ (ht₁ x hx_gt t ht_m).sub (ht₂ x hx_gt t ht_m))
    (fun t ht_m ↦ (hx₁ t ht_m).sub (hx₂ t ht_m))
    (fun x hx_gt t ht_m ↦ by
      have hev : deriv (fun y ↦ u₁ y t - u₂ y t) =ᶠ[𝓝 x]
          fun y ↦ deriv (fun z ↦ u₁ z t) y - deriv (fun z ↦ u₂ z t) y :=
        Eventually.mono (Ioi_mem_nhds hx_gt) fun y hy ↦
          (((hx₁ t ht_m).differentiableAt (Ioi_mem_nhds hy)).hasDerivAt.sub
            ((hx₂ t ht_m).differentiableAt (Ioi_mem_nhds hy)).hasDerivAt).deriv
      change DifferentiableAt ℝ (deriv fun y ↦ u₁ y t - u₂ y t) x
      exact ((hxx₁ x hx_gt t ht_m).sub (hxx₂ x hx_gt t ht_m)).congr_of_eventuallyEq hev)
    (fun x hx_gt t ht_m ↦ by
      have hux₁ := Eventually.mono (Ioi_mem_nhds hx_gt)
        fun y hy ↦ (hx₁ t ht_m).differentiableAt (Ioi_mem_nhds hy)
      have hvx₁ := Eventually.mono (Ioi_mem_nhds hx_gt)
        fun y hy ↦ (hx₂ t ht_m).differentiableAt (Ioi_mem_nhds hy)
      rw [parabolicDelayOp_sub (ht₁ x hx_gt t ht_m) (ht₂ x hx_gt t ht_m) hux₁ hvx₁
        (hxx₁ x hx_gt t ht_m) (hxx₂ x hx_gt t ht_m), hpde₁ x hx_gt t ht_m, hpde₂ x hx_gt t ht_m,
        sub_self])
    (fun x hx_ge t ht_m ↦ by simp [hhist₁ x hx_ge t ht_m, hhist₂ x hx_ge t ht_m])
    (fun t₁ ht₁_m ↦ by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (htop₁ t₁ ht₁_m) (ε / 2) (half_pos hε),
        Metric.tendstoUniformlyOn_iff.mp (htop₂ t₁ ht₁_m) (ε / 2) (half_pos hε)]
        with x hd₁ hd₂ t ht_b
      have b₁ := hd₁ t ht_b; have b₂ := hd₂ t ht_b
      simp only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg] at b₁ b₂ ⊢
      linarith [abs_sub (u₁ x t) (u₂ x t)]) hbc
  exact fun x hx_ge t ht_mem ↦ sub_eq_zero.mp (hzero x hx_ge t ht_mem)

/-- Unconditional classical uniqueness on `[L, ∞) × [-τ, T)` for right parabolic Dirichlet. -/
theorem parabolic_dirichlet_right_unique {υ a₁ a₂ τ L T : ℝ} {h_int : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hτ : 0 < τ) (hu₁ : IsParabolicDirichletRightSol υ a₁ a₂ τ L T h_int u₁)
    (hu₂ : IsParabolicDirichletRightSol υ a₁ a₂ τ L T h_int u₂) :
    ∀ x ≥ L, ∀ t ∈ Ico (-τ) T, u₁ x t = u₂ x t := by
  rw [isParabolicDirichletRightSol_iff] at hu₁ hu₂
  rcases hu₁ with ⟨hc₁, ht₁, hx₁, hxx₁, _, hpde₁, hhist₁, htop₁, hint₁⟩
  rcases hu₂ with ⟨hc₂, ht₂, hx₂, hxx₂, _, hpde₂, hhist₂, htop₂, hint₂⟩
  exact parabolic_right_sub_eq_zero hτ hc₁ hc₂ ht₁ ht₂ hx₁ hx₂ hxx₁ hxx₂ hpde₁ hpde₂
    hhist₁ hhist₂ htop₁ htop₂ (fun t ht_m ↦ Or.inl (by simp [hint₁ t ht_m, hint₂ t ht_m]))

/-- Unconditional classical uniqueness on `[L, ∞) × [-τ, T)` for right parabolic Neumann. -/
theorem parabolic_neumann_right_unique {υ a₁ a₂ τ L T : ℝ} {flux : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hτ : 0 < τ) (hu₁ : IsParabolicNeumannRightSol υ a₁ a₂ τ L T flux u₁)
    (hu₂ : IsParabolicNeumannRightSol υ a₁ a₂ τ L T flux u₂) :
    ∀ x ≥ L, ∀ t ∈ Ico (-τ) T, u₁ x t = u₂ x t := by
  rw [isParabolicNeumannRightSol_iff] at hu₁ hu₂
  rcases hu₁ with ⟨hc₁, ht₁, hx₁, hxx₁, hbd₁, hpde₁, hhist₁, htop₁, hfl₁⟩
  rcases hu₂ with ⟨hc₂, ht₂, hx₂, hxx₂, hbd₂, hpde₂, hhist₂, htop₂, hfl₂⟩
  refine parabolic_right_sub_eq_zero hτ hc₁ hc₂ ht₁ ht₂ hx₁ hx₂ hxx₁ hxx₂ hpde₁ hpde₂
    hhist₁ hhist₂ htop₁ htop₂ (fun t ht_m ↦ Or.inr ?_)
  have hd₁ := (hbd₁ t ht_m).hasDerivWithinAt; have hd₂ := (hbd₂ t ht_m).hasDerivWithinAt
  have heq₁ := hfl₁ t ht_m; have heq₂ := hfl₂ t ht_m
  rw [boundarySpatialDeriv_apply] at heq₁ heq₂; rw [heq₁] at hd₁; rw [heq₂] at hd₂
  exact (hd₁.sub hd₂).congr_deriv (sub_self _)

/-- Unconditional classical uniqueness on `(-∞, L] × [-τ, T)` for left parabolic Dirichlet. -/
theorem parabolic_dirichlet_left_unique {υ a₁ a₂ τ L T : ℝ} {h_int : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hτ : 0 < τ) (hu₁ : IsParabolicDirichletLeftSol υ a₁ a₂ τ L T h_int u₁)
    (hu₂ : IsParabolicDirichletLeftSol υ a₁ a₂ τ L T h_int u₂) :
    ∀ x ≤ L, ∀ t ∈ Ico (-τ) T, u₁ x t = u₂ x t := fun x hx_le t ht_mem ↦ by
  simpa [reflectAt_apply, show 2 * L - (2 * L - x) = x by ring] using
    parabolic_dirichlet_right_unique hτ (isParabolicDirichletRightSol_reflectAt hu₁)
      (isParabolicDirichletRightSol_reflectAt hu₂) (2 * L - x) (by linarith) t ht_mem

/-- Unconditional classical uniqueness on `(-∞, L] × [-τ, T)` for left parabolic Neumann. -/
theorem parabolic_neumann_left_unique {υ a₁ a₂ τ L T : ℝ} {flux : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hτ : 0 < τ) (hu₁ : IsParabolicNeumannLeftSol υ a₁ a₂ τ L T flux u₁)
    (hu₂ : IsParabolicNeumannLeftSol υ a₁ a₂ τ L T flux u₂) :
    ∀ x ≤ L, ∀ t ∈ Ico (-τ) T, u₁ x t = u₂ x t := fun x hx_le t ht_mem ↦ by
  simpa [reflectAt_apply, show 2 * L - (2 * L - x) = x by ring] using
    parabolic_neumann_right_unique hτ (isParabolicNeumannRightSol_reflectAt hu₁)
      (isParabolicNeumannRightSol_reflectAt hu₂) (2 * L - x) (by linarith) t ht_mem

/-- Restricting a homogeneous full-line parabolic delay solution across `x = L` produces left
Dirichlet, right Dirichlet, and matching-flux right Neumann subdomain solutions. -/
theorem isParabolicDelayModelSol_restrict_subdomains {υ a₁ a₂ τ T : ℝ} {e : ℝ → ℝ → ℝ}
    (L : ℝ) (he : IsParabolicDelayModelSol υ a₁ a₂ τ T 0 0 e) :
    IsParabolicDirichletLeftSol υ a₁ a₂ τ L T (fun t ↦ e L t) e ∧
    IsParabolicDirichletRightSol υ a₁ a₂ τ L T (fun t ↦ e L t) e ∧
    IsParabolicNeumannRightSol υ a₁ a₂ τ L T (fun t ↦ boundarySpatialDeriv e (Iic L) L t) e := by
  rw [isParabolicDelayModelSol_iff] at he
  rcases he with ⟨hc, ht, hx, hxx, hpde, hhist, hbot, htop⟩
  rw [isParabolicDirichletLeftSol_iff, isParabolicDirichletRightSol_iff,
    isParabolicNeumannRightSol_iff]
  have hc_sub : ∀ s : Set ℝ, ContinuousOn (Function.uncurry e) (s ×ˢ Ico (-τ) T) :=
    fun _ ↦ hc.mono (prod_mono (subset_univ _) Subset.rfl)
  refine ⟨⟨hc_sub _, fun x _ ↦ ht x, fun t ht_m y _ ↦ (hx y t ht_m).differentiableWithinAt,
      fun x _ ↦ hxx x, fun t ht_m ↦ (hx L t ht_m).differentiableWithinAt,
      fun x _ ↦ hpde x, fun x _ ↦ hhist x, hbot, fun _ _ ↦ rfl⟩,
    ⟨hc_sub _, fun x _ ↦ ht x, fun t ht_m y _ ↦ (hx y t ht_m).differentiableWithinAt,
      fun x _ ↦ hxx x, fun t ht_m ↦ (hx L t ht_m).differentiableWithinAt,
      fun x _ ↦ hpde x, fun x _ ↦ hhist x, htop, fun _ _ ↦ rfl⟩,
    ⟨hc_sub _, fun x _ ↦ ht x, fun t ht_m y _ ↦ (hx y t ht_m).differentiableWithinAt,
      fun x _ ↦ hxx x, fun t ht_m ↦ (hx L t ht_m).differentiableWithinAt,
      fun x _ ↦ hpde x, fun x _ ↦ hhist x, htop, fun t ht_m ↦ ?_⟩⟩
  rw [boundarySpatialDeriv_apply, boundarySpatialDeriv_apply,
    (hx L t ht_m).derivWithin (uniqueDiffWithinAt_Ici L),
    (hx L t ht_m).derivWithin (uniqueDiffWithinAt_Iic L)]

/-- Unconditional classical uniqueness on `ℝ × [-τ, T)` for the inhomogeneous full-line parabolic
delay model problem whenever `0 < τ`. -/
theorem parabolic_delay_model_unique {υ a₁ a₂ τ T : ℝ} {f u₀ u₁ u₂ : ℝ → ℝ → ℝ} (hτ : 0 < τ)
    (hu₁ : IsParabolicDelayModelSol υ a₁ a₂ τ T f u₀ u₁)
    (hu₂ : IsParabolicDelayModelSol υ a₁ a₂ τ T f u₀ u₂) :
    ∀ x : ℝ, ∀ t ∈ Ico (-τ) T, u₁ x t = u₂ x t := by
  intro x t ht_mem
  obtain ⟨hleft, _, hneum⟩ := isParabolicDelayModelSol_restrict_subdomains x
    (isParabolicDelayModelSol_sub hu₁ hu₂)
  have huniq := parabolic_neumann_right_unique hτ hneum
    (isParabolicNeumannRightSol_neg_reflectAt_of_dirichletLeft hleft).1 x le_rfl t ht_mem
  simp only [reflectAt_apply, show 2 * x - x = x by ring] at huniq; linarith

/-! ### 2. DNWR Convergence: Exact Recurrence, Linear Rate, and Two-Iteration Termination -/

private lemma isParabolicDirichletLeftSol_congr_trace {υ a₁ a₂ τ L T : ℝ} {h₁ h₂ : ℝ → ℝ}
    {e : ℝ → ℝ → ℝ} (he : IsParabolicDirichletLeftSol υ a₁ a₂ τ L T h₁ e)
    (hh : ∀ t ∈ Ioo 0 T, h₁ t = h₂ t) : IsParabolicDirichletLeftSol υ a₁ a₂ τ L T h₂ e := by
  rw [isParabolicDirichletLeftSol_iff] at he ⊢
  exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1,
    he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.1, fun t ht ↦ (he.2.2.2.2.2.2.2.2 t ht).trans (hh t ht)⟩
private lemma isParabolicNeumannLeftSol_congr_flux {υ a₁ a₂ τ L T : ℝ} {f₁ f₂ : ℝ → ℝ}
    {φ : ℝ → ℝ → ℝ} (hφ : IsParabolicNeumannLeftSol υ a₁ a₂ τ L T f₁ φ)
    (hf : ∀ t ∈ Ioo 0 T, f₁ t = f₂ t) : IsParabolicNeumannLeftSol υ a₁ a₂ τ L T f₂ φ := by
  rw [isParabolicNeumannLeftSol_iff] at hφ ⊢
  exact ⟨hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2.1, hφ.2.2.2.2.1, hφ.2.2.2.2.2.1,
    hφ.2.2.2.2.2.2.1, hφ.2.2.2.2.2.2.2.1, fun t ht ↦ (hφ.2.2.2.2.2.2.2.2 t ht).trans (hf t ht)⟩

/-- Single-step DNWR symmetry and contraction `h (k + 1) t = (1 - 2θ) h k t` on `(0, T)`. -/
theorem parabolic_dnwr_step {υ a₁ a₂ τ L T θ : ℝ} {h : ℕ → ℝ → ℝ} {e₁ e₂ : ℕ → ℝ → ℝ → ℝ}
    (hτ : 0 < τ) (hseq : IsParabolicDNWRSeq υ a₁ a₂ τ L T θ h e₁ e₂) (k : ℕ) :
    (∀ x ≥ L, ∀ t ∈ Ico (-τ) T, e₂ (k + 1) x t = -reflectAt L (e₁ (k + 1)) x t) ∧
    (∀ t ∈ Ioo 0 T, e₂ (k + 1) L t = -h k t) ∧
    (∀ t ∈ Ioo 0 T, h (k + 1) t = (1 - 2 * θ) * h k t) := by
  rw [isParabolicDNWRSeq_iff] at hseq; obtain ⟨he₁, he₂, hupd⟩ := hseq k
  obtain ⟨hrefl_sol, hrefl_trace⟩ := isParabolicNeumannRightSol_neg_reflectAt_of_dirichletLeft he₁
  have huniq := parabolic_neumann_right_unique hτ he₂ hrefl_sol
  have htrace : ∀ t ∈ Ioo 0 T, e₂ (k + 1) L t = -h k t := fun t ht ↦
    (huniq L le_rfl t ⟨by linarith [ht.1], ht.2⟩).trans (hrefl_trace t ht)
  exact ⟨huniq, htrace, fun t ht ↦ (hupd t ht).trans
    (dnwrUpdate_of_neg θ (h k) (fun s ↦ e₂ (k + 1) L s) (htrace t ht))⟩

/-- Exact closed-form interface formula `h k t = (1 - 2θ)^k h 0 t` on `(0, T)` for DNWR. -/
theorem parabolic_dnwr_interface_eq {υ a₁ a₂ τ L T θ : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ : ℕ → ℝ → ℝ → ℝ} (hτ : 0 < τ) (hseq : IsParabolicDNWRSeq υ a₁ a₂ τ L T θ h e₁ e₂)
    (k : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 T) : h k t = (1 - 2 * θ) ^ k * h 0 t :=
  iter_eq_pow_mul (fun j s hs ↦ (parabolic_dnwr_step hτ hseq j).2.2 s hs) k t ht

/-- Linear convergence of parabolic DNWR for `0 < θ < 1` with `θ ≠ 1/2`. -/
theorem parabolic_dnwr_linear_convergence {υ a₁ a₂ τ L T θ : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ : ℕ → ℝ → ℝ → ℝ} (hτ : 0 < τ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hθ_ne : θ ≠ 1 / 2)
    (hseq : IsParabolicDNWRSeq υ a₁ a₂ τ L T θ h e₁ e₂) :
    (0 < |1 - 2 * θ| ∧ |1 - 2 * θ| < 1) ∧
    (∀ k : ℕ, ∀ t ∈ Ioo 0 T, |h k t| = |1 - 2 * θ| ^ k * |h 0 t|) ∧
    (∀ t ∈ Ioo 0 T, Tendsto (fun k ↦ h k t) atTop (𝓝 0)) := by
  have hstep : ∀ j : ℕ, ∀ s ∈ Ioo 0 T, h (j + 1) s = (1 - 2 * θ) * h j s :=
    fun j s hs ↦ (parabolic_dnwr_step hτ hseq j).2.2 s hs
  have hlt := abs_one_sub_two_mul_lt_one hθ₀ hθ₁
  exact ⟨⟨abs_one_sub_two_mul_pos hθ_ne, hlt⟩, fun k t ht ↦ abs_succ_of_geometric_iter hstep k ht,
    fun t ht ↦ tendsto_geometric_of_iter hlt hstep ht⟩

/-- Subdomain linear convergence of parabolic DNWR: for `0 < θ < 1`, both subdomain errors
`e₁ k x t` (`x ≤ L`) and `e₂ k x t` (`x ≥ L`) converge to `0` for all `t ∈ [-τ, T)`. -/
theorem parabolic_dnwr_subdomain_linear_convergence {υ a₁ a₂ τ L T θ : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ : ℕ → ℝ → ℝ → ℝ} (hτ : 0 < τ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hseq : IsParabolicDNWRSeq υ a₁ a₂ τ L T θ h e₁ e₂) :
    (∀ x ≤ L, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ e₁ k x t) atTop (𝓝 0)) ∧
    (∀ x ≥ L, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ e₂ k x t) atTop (𝓝 0)) := by
  have hlt := abs_one_sub_two_mul_lt_one hθ₀ hθ₁
  have he₁_scale : ∀ k : ℕ, ∀ x ≤ L, ∀ t ∈ Ico (-τ) T,
      e₁ (k + 1) x t = (1 - 2 * θ) ^ k * e₁ 1 x t := by
    intro k x hx t ht
    obtain ⟨he₁_0, _, _⟩ := (isParabolicDNWRSeq_iff υ a₁ a₂ τ L T θ h e₁ e₂).mp hseq 0
    obtain ⟨he₁_k, _, _⟩ := (isParabolicDNWRSeq_iff υ a₁ a₂ τ L T θ h e₁ e₂).mp hseq k
    have htrace : ∀ s ∈ Ioo 0 T, (1 - 2 * θ) ^ k * h 0 s = h k s :=
      fun s hs ↦ (parabolic_dnwr_interface_eq hτ hseq k hs).symm
    exact parabolic_dirichlet_left_unique hτ he₁_k
      (isParabolicDirichletLeftSol_congr_trace
        (isParabolicDirichletLeftSol_const_mul ((1 - 2 * θ) ^ k) he₁_0) htrace) x hx t ht
  have hlim {g : ℕ → ℝ} (hg : ∀ k, g (k + 1) = (1 - 2 * θ) ^ k * g 1) :
      Tendsto g atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1, funext hg]
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).mul_const (g 1)
  refine ⟨fun x hx t ht ↦ hlim fun k ↦ he₁_scale k x hx t ht, fun x hx t ht ↦ hlim fun k ↦ ?_⟩
  rw [(parabolic_dnwr_step hτ hseq k).1 x hx t ht, (parabolic_dnwr_step hτ hseq 0).1 x hx t ht,
    reflectAt_apply, reflectAt_apply, he₁_scale k (2 * L - x) (by linarith) t ht]
  ring

/-- Finite two-iteration convergence of parabolic DNWR at `θ = 1/2`, irrespective of `T`. -/
theorem parabolic_dnwr_two_iter_convergence {υ a₁ a₂ τ L T θ : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ : ℕ → ℝ → ℝ → ℝ} (hτ : 0 < τ) (hθ : θ = 1 / 2)
    (hseq : IsParabolicDNWRSeq υ a₁ a₂ τ L T θ h e₁ e₂) :
    (∀ k ≥ 1, ∀ t ∈ Ioo 0 T, h k t = 0) ∧ (∀ k ≥ 2, ∀ x ≤ L, ∀ t ∈ Ico (-τ) T, e₁ k x t = 0) ∧
    (∀ k ≥ 2, ∀ x ≥ L, ∀ t ∈ Ico (-τ) T, e₂ k x t = 0) := by
  have hh_zero : ∀ k ≥ 1, ∀ t ∈ Ioo 0 T, h k t = 0 := by
    intro k hk t ht; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [parabolic_dnwr_interface_eq hτ hseq (m + 1) ht, hθ, one_sub_two_mul_half,
      zero_pow (Nat.succ_ne_zero m), zero_mul]
  have hseq_unfold := hseq; rw [isParabolicDNWRSeq_iff] at hseq_unfold
  have he₁_zero : ∀ k ≥ 2, ∀ x ≤ L, ∀ t ∈ Ico (-τ) T, e₁ k x t = 0 := by
    intro k hk x hx_le t ht_mem; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨he₁_sol, _, _⟩ := hseq_unfold (m + 1)
    exact parabolic_dirichlet_left_unique hτ
      (isParabolicDirichletLeftSol_congr_trace he₁_sol (fun s hs ↦ hh_zero (m + 1) (by omega) s hs))
      (isParabolicDirichletLeftSol_zero υ a₁ a₂ τ L T) x hx_le t ht_mem
  refine ⟨hh_zero, he₁_zero, fun k hk x hx_ge t ht_mem ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [(parabolic_dnwr_step hτ hseq (m + 1)).1 x hx_ge t ht_mem, reflectAt_apply,
    he₁_zero (m + 2) (by omega) (2 * L - x) (by linarith) t ht_mem, neg_zero]

/-- Inhomogeneous full-domain DNWR error corollary connecting `IsParabolicDelayModelSol`. -/
theorem parabolic_dnwr_inhomogeneous_error {υ a₁ a₂ τ L T θ : ℝ} {f u₀ u : ℝ → ℝ → ℝ}
    {h_u : ℕ → ℝ → ℝ} {u₁ u₂ : ℕ → ℝ → ℝ → ℝ} (hτ : 0 < τ)
    (hu : IsParabolicDelayModelSol υ a₁ a₂ τ T f u₀ u)
    (herr : IsParabolicDNWRSeq υ a₁ a₂ τ L T θ (fun k t ↦ h_u k t - u L t)
      (fun k x t ↦ u₁ k x t - u x t) (fun k x t ↦ u₂ k x t - u x t)) :
    (∀ u' : ℝ → ℝ → ℝ, IsParabolicDelayModelSol υ a₁ a₂ τ T f u₀ u' →
      ∀ x : ℝ, ∀ t ∈ Ico (-τ) T, u' x t = u x t) ∧
    (0 < θ → θ < 1 → θ ≠ 1 / 2 → ∀ t ∈ Ioo 0 T, Tendsto (fun k ↦ h_u k t) atTop (𝓝 (u L t))) ∧
    (θ = 1 / 2 → (∀ k ≥ 2, ∀ x ≤ L, ∀ t ∈ Ico (-τ) T, u₁ k x t = u x t) ∧
      (∀ k ≥ 2, ∀ x ≥ L, ∀ t ∈ Ico (-τ) T, u₂ k x t = u x t)) := by
  refine ⟨fun u' hu' x t ht ↦ parabolic_delay_model_unique hτ hu' hu x t ht,
    fun hθ₀ hθ₁ hθ_ne t ht ↦ ?_, fun hθ ↦ ?_⟩
  · simpa using ((parabolic_dnwr_linear_convergence hτ hθ₀ hθ₁ hθ_ne herr).2.2 t ht).add_const
      (u L t)
  · obtain ⟨_, he₁, he₂⟩ := parabolic_dnwr_two_iter_convergence hτ hθ herr
    exact ⟨fun k hk x hx t ht ↦ sub_eq_zero.mp (he₁ k hk x hx t ht),
      fun k hk x hx t ht ↦ sub_eq_zero.mp (he₂ k hk x hx t ht)⟩

/-! ### 3. NNWR Convergence: Exact Recurrence, Linear Rate, and Two-Iteration Termination -/

private lemma isParabolicNeumannLeftSol_of_dirichletLeft {υ a₁ a₂ τ L T : ℝ} {h_int : ℝ → ℝ}
    {e₁ : ℝ → ℝ → ℝ} (he₁ : IsParabolicDirichletLeftSol υ a₁ a₂ τ L T h_int e₁) :
    IsParabolicNeumannLeftSol υ a₁ a₂ τ L T (fun t ↦ boundarySpatialDeriv e₁ (Iic L) L t) e₁ := by
  rw [isParabolicDirichletLeftSol_iff] at he₁; rw [isParabolicNeumannLeftSol_iff]
  exact ⟨he₁.1, he₁.2.1, he₁.2.2.1, he₁.2.2.2.1, he₁.2.2.2.2.1, he₁.2.2.2.2.2.1,
    he₁.2.2.2.2.2.2.1, he₁.2.2.2.2.2.2.2.1, fun _ _ ↦ rfl⟩
private lemma isParabolicNeumannLeftSol_two_mul_jump {υ a₁ a₂ τ L T : ℝ} {h_int : ℝ → ℝ}
    {e₁ : ℝ → ℝ → ℝ} (he₁ : IsParabolicDirichletLeftSol υ a₁ a₂ τ L T h_int e₁) :
    IsParabolicNeumannLeftSol υ a₁ a₂ τ L T
      (fun t ↦ boundarySpatialDeriv e₁ (Iic L) L t -
        boundarySpatialDeriv (reflectAt L e₁) (Ici L) L t) (fun x t ↦ 2 * e₁ x t) :=
  isParabolicNeumannLeftSol_congr_flux
    (isParabolicNeumannLeftSol_const_mul 2 (isParabolicNeumannLeftSol_of_dirichletLeft he₁))
    fun _ _ ↦ by rw [boundarySpatialDeriv_Ici_reflectAt]; ring

/-- Single-step NNWR symmetry and contraction `h (k + 1) t = (1 - 4θ) h k t` on `(0, T)`. -/
theorem parabolic_nnwr_step {υ a₁ a₂ τ L T θ : ℝ} {h : ℕ → ℝ → ℝ} {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ}
    (hτ : 0 < τ) (hseq : IsParabolicNNWRSeq υ a₁ a₂ τ L T θ h e₁ e₂ φ₁ φ₂) (k : ℕ) :
    (∀ x ≥ L, ∀ t ∈ Ico (-τ) T, e₂ (k + 1) x t = reflectAt L (e₁ (k + 1)) x t) ∧
    (∀ x ≤ L, ∀ t ∈ Ico (-τ) T, φ₁ (k + 1) x t = 2 * e₁ (k + 1) x t) ∧
    (∀ x ≥ L, ∀ t ∈ Ico (-τ) T, φ₂ (k + 1) x t = reflectAt L (φ₁ (k + 1)) x t) ∧
    (∀ t ∈ Ioo 0 T, φ₁ (k + 1) L t = 2 * h k t ∧ φ₂ (k + 1) L t = 2 * h k t) ∧
    (∀ t ∈ Ioo 0 T, h (k + 1) t = (1 - 4 * θ) * h k t) := by
  rw [isParabolicNNWRSeq_iff] at hseq; obtain ⟨he₁, he₂, hφ₁, hφ₂, hupd⟩ := hseq k
  have he₂_eq :=
    parabolic_dirichlet_right_unique hτ he₂ (isParabolicDirichletRightSol_reflectAt he₁)
  have hflux_eq : ∀ t ∈ Ioo 0 T, boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
      boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t =
      2 * boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t := by
    intro t ht; have ht_ico : t ∈ Ico (-τ) T := ⟨by linarith [ht.1], ht.2⟩
    have hcongr := derivWithin_congr (s := Ici L) (x := L)
      (fun y hy ↦ he₂_eq y hy t ht_ico) (he₂_eq L le_rfl t ht_ico)
    rw [boundarySpatialDeriv_apply (e₂ (k + 1)), hcongr, ← boundarySpatialDeriv_apply,
      boundarySpatialDeriv_Ici_reflectAt]; ring
  have hφ₁_eq := parabolic_neumann_left_unique hτ
    (isParabolicNeumannLeftSol_congr_flux hφ₁ hflux_eq)
    (isParabolicNeumannLeftSol_const_mul 2 (isParabolicNeumannLeftSol_of_dirichletLeft he₁))
  have hφ₂_eq := parabolic_neumann_right_unique hτ hφ₂ (isParabolicNeumannRightSol_reflectAt hφ₁)
  have he₁_unfold := he₁; rw [isParabolicDirichletLeftSol_iff] at he₁_unfold
  have htraces : ∀ t ∈ Ioo 0 T, φ₁ (k + 1) L t = 2 * h k t ∧ φ₂ (k + 1) L t = 2 * h k t := by
    intro t ht; have ht_ico : t ∈ Ico (-τ) T := ⟨by linarith [ht.1], ht.2⟩
    have htr₁ : φ₁ (k + 1) L t = 2 * h k t :=
      (hφ₁_eq L le_rfl t ht_ico).trans (by rw [he₁_unfold.2.2.2.2.2.2.2.2 t ht])
    refine ⟨htr₁, ?_⟩
    rw [hφ₂_eq L le_rfl t ht_ico, reflectAt_apply, show 2 * L - L = L by ring, htr₁]
  exact ⟨he₂_eq, hφ₁_eq, hφ₂_eq, htraces, fun t ht ↦ (hupd t ht).trans
    (nnwrUpdate_of_two_add_two θ (h k) (fun s ↦ φ₁ (k + 1) L s) (fun s ↦ φ₂ (k + 1) L s)
      (htraces t ht).1 (htraces t ht).2)⟩

/-- Exact closed-form interface formula `h k t = (1 - 4θ)^k h 0 t` on `(0, T)` for NNWR. -/
theorem parabolic_nnwr_interface_eq {υ a₁ a₂ τ L T θ : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ} (hτ : 0 < τ)
    (hseq : IsParabolicNNWRSeq υ a₁ a₂ τ L T θ h e₁ e₂ φ₁ φ₂) (k : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    h k t = (1 - 4 * θ) ^ k * h 0 t :=
  iter_eq_pow_mul (fun j s hs ↦ (parabolic_nnwr_step hτ hseq j).2.2.2.2 s hs) k t ht

/-- Linear convergence of parabolic NNWR for `0 < θ < 1/2` with `θ ≠ 1/4`. -/
theorem parabolic_nnwr_linear_convergence {υ a₁ a₂ τ L T θ : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ} (hτ : 0 < τ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1 / 2)
    (hθ_ne : θ ≠ 1 / 4) (hseq : IsParabolicNNWRSeq υ a₁ a₂ τ L T θ h e₁ e₂ φ₁ φ₂) :
    (0 < |1 - 4 * θ| ∧ |1 - 4 * θ| < 1) ∧
    (∀ k : ℕ, ∀ t ∈ Ioo 0 T, |h k t| = |1 - 4 * θ| ^ k * |h 0 t|) ∧
    (∀ t ∈ Ioo 0 T, Tendsto (fun k ↦ h k t) atTop (𝓝 0)) := by
  have hstep : ∀ j : ℕ, ∀ s ∈ Ioo 0 T, h (j + 1) s = (1 - 4 * θ) * h j s :=
    fun j s hs ↦ (parabolic_nnwr_step hτ hseq j).2.2.2.2 s hs
  have hlt := abs_one_sub_four_mul_lt_one hθ₀ hθ₁
  exact ⟨⟨abs_one_sub_four_mul_pos hθ_ne, hlt⟩, fun k t ht ↦ abs_succ_of_geometric_iter hstep k ht,
    fun t ht ↦ tendsto_geometric_of_iter hlt hstep ht⟩

/-- Subdomain linear convergence of parabolic NNWR: for `0 < θ < 1/2`, all four subdomain fields
`e₁`, `φ₁` (`x ≤ L`) and `e₂`, `φ₂` (`x ≥ L`) converge to `0` for all `t ∈ [-τ, T)`. -/
theorem parabolic_nnwr_subdomain_linear_convergence {υ a₁ a₂ τ L T θ : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ} (hτ : 0 < τ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1 / 2)
    (hseq : IsParabolicNNWRSeq υ a₁ a₂ τ L T θ h e₁ e₂ φ₁ φ₂) :
    (∀ x ≤ L, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ e₁ k x t) atTop (𝓝 0)) ∧
    (∀ x ≥ L, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ e₂ k x t) atTop (𝓝 0)) ∧
    (∀ x ≤ L, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ φ₁ k x t) atTop (𝓝 0)) ∧
    (∀ x ≥ L, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ φ₂ k x t) atTop (𝓝 0)) := by
  have hlt := abs_one_sub_four_mul_lt_one hθ₀ hθ₁
  have he₁_scale : ∀ k : ℕ, ∀ x ≤ L, ∀ t ∈ Ico (-τ) T,
      e₁ (k + 1) x t = (1 - 4 * θ) ^ k * e₁ 1 x t := by
    intro k x hx t ht
    obtain ⟨he₁_0, _⟩ := (isParabolicNNWRSeq_iff υ a₁ a₂ τ L T θ h e₁ e₂ φ₁ φ₂).mp hseq 0
    obtain ⟨he₁_k, _⟩ := (isParabolicNNWRSeq_iff υ a₁ a₂ τ L T θ h e₁ e₂ φ₁ φ₂).mp hseq k
    have htrace : ∀ s ∈ Ioo 0 T, (1 - 4 * θ) ^ k * h 0 s = h k s :=
      fun s hs ↦ (parabolic_nnwr_interface_eq hτ hseq k hs).symm
    exact parabolic_dirichlet_left_unique hτ he₁_k
      (isParabolicDirichletLeftSol_congr_trace
        (isParabolicDirichletLeftSol_const_mul ((1 - 4 * θ) ^ k) he₁_0) htrace) x hx t ht
  have hlim {g : ℕ → ℝ} (hg : ∀ k, g (k + 1) = (1 - 4 * θ) ^ k * g 1) :
      Tendsto g atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1, funext hg]
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).mul_const (g 1)
  refine ⟨fun x hx t ht ↦ hlim fun k ↦ he₁_scale k x hx t ht,
    fun x hx t ht ↦ hlim fun k ↦ ?_,
    fun x hx t ht ↦ hlim fun k ↦ ?_,
    fun x hx t ht ↦ hlim fun k ↦ ?_⟩
  · rw [(parabolic_nnwr_step hτ hseq k).1 x hx t ht, (parabolic_nnwr_step hτ hseq 0).1 x hx t ht,
      reflectAt_apply, reflectAt_apply, he₁_scale k (2 * L - x) (by linarith) t ht]
  · rw [(parabolic_nnwr_step hτ hseq k).2.1 x hx t ht,
      (parabolic_nnwr_step hτ hseq 0).2.1 x hx t ht, he₁_scale k x hx t ht]
    ring
  · rw [(parabolic_nnwr_step hτ hseq k).2.2.1 x hx t ht,
      (parabolic_nnwr_step hτ hseq 0).2.2.1 x hx t ht, reflectAt_apply, reflectAt_apply,
      (parabolic_nnwr_step hτ hseq k).2.1 (2 * L - x) (by linarith) t ht,
      (parabolic_nnwr_step hτ hseq 0).2.1 (2 * L - x) (by linarith) t ht,
      he₁_scale k (2 * L - x) (by linarith) t ht]
    ring

/-- Finite two-iteration convergence of parabolic NNWR at `θ = 1/4`, irrespective of `T`. -/
theorem parabolic_nnwr_two_iter_convergence {υ a₁ a₂ τ L T θ : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ} (hτ : 0 < τ) (hθ : θ = 1 / 4)
    (hseq : IsParabolicNNWRSeq υ a₁ a₂ τ L T θ h e₁ e₂ φ₁ φ₂) :
    (∀ k ≥ 1, ∀ t ∈ Ioo 0 T, h k t = 0) ∧ (∀ k ≥ 2, ∀ x ≤ L, ∀ t ∈ Ico (-τ) T, e₁ k x t = 0) ∧
    (∀ k ≥ 2, ∀ x ≥ L, ∀ t ∈ Ico (-τ) T, e₂ k x t = 0) ∧
    (∀ k ≥ 2, ∀ x ≤ L, ∀ t ∈ Ico (-τ) T, φ₁ k x t = 0) ∧
    (∀ k ≥ 2, ∀ x ≥ L, ∀ t ∈ Ico (-τ) T, φ₂ k x t = 0) := by
  have hh_zero : ∀ k ≥ 1, ∀ t ∈ Ioo 0 T, h k t = 0 := by
    intro k hk t ht; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [parabolic_nnwr_interface_eq hτ hseq (m + 1) ht, hθ, one_sub_four_mul_quarter,
      zero_pow (Nat.succ_ne_zero m), zero_mul]
  have hseq_unfold := hseq; rw [isParabolicNNWRSeq_iff] at hseq_unfold
  have he₁_zero : ∀ k ≥ 2, ∀ x ≤ L, ∀ t ∈ Ico (-τ) T, e₁ k x t = 0 := by
    intro k hk x hx_le t ht_mem; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨he₁_sol, _, _, _, _⟩ := hseq_unfold (m + 1)
    exact parabolic_dirichlet_left_unique hτ
      (isParabolicDirichletLeftSol_congr_trace he₁_sol (fun s hs ↦ hh_zero (m + 1) (by omega) s hs))
      (isParabolicDirichletLeftSol_zero υ a₁ a₂ τ L T) x hx_le t ht_mem
  have he₂_zero : ∀ k ≥ 2, ∀ x ≥ L, ∀ t ∈ Ico (-τ) T, e₂ k x t = 0 := by
    intro k hk x hx_ge t ht_mem; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [(parabolic_nnwr_step hτ hseq (m + 1)).1 x hx_ge t ht_mem, reflectAt_apply,
      he₁_zero (m + 2) (by omega) (2 * L - x) (by linarith) t ht_mem]
  have hφ₁_zero : ∀ k ≥ 2, ∀ x ≤ L, ∀ t ∈ Ico (-τ) T, φ₁ k x t = 0 := by
    intro k hk x hx_le t ht_mem; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [(parabolic_nnwr_step hτ hseq (m + 1)).2.1 x hx_le t ht_mem,
      he₁_zero (m + 2) (by omega) x hx_le t ht_mem, mul_zero]
  refine ⟨hh_zero, he₁_zero, he₂_zero, hφ₁_zero, fun k hk x hx_ge t ht_mem ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [(parabolic_nnwr_step hτ hseq (m + 1)).2.2.1 x hx_ge t ht_mem, reflectAt_apply,
    hφ₁_zero (m + 2) (by omega) (2 * L - x) (by linarith) t ht_mem]

/-- Inhomogeneous full-domain NNWR error corollary connecting `IsParabolicDelayModelSol`. -/
theorem parabolic_nnwr_inhomogeneous_error {υ a₁ a₂ τ L T θ : ℝ} {f u₀ u : ℝ → ℝ → ℝ}
    {g_u : ℕ → ℝ → ℝ} {u₁ u₂ ψ₁ ψ₂ : ℕ → ℝ → ℝ → ℝ} (hτ : 0 < τ)
    (hu : IsParabolicDelayModelSol υ a₁ a₂ τ T f u₀ u)
    (herr : IsParabolicNNWRSeq υ a₁ a₂ τ L T θ (fun k t ↦ g_u k t - u L t)
      (fun k x t ↦ u₁ k x t - u x t) (fun k x t ↦ u₂ k x t - u x t) ψ₁ ψ₂) :
    (∀ u' : ℝ → ℝ → ℝ, IsParabolicDelayModelSol υ a₁ a₂ τ T f u₀ u' →
      ∀ x : ℝ, ∀ t ∈ Ico (-τ) T, u' x t = u x t) ∧
    (0 < θ → θ < 1 / 2 → θ ≠ 1 / 4 →
      ∀ t ∈ Ioo 0 T, Tendsto (fun k ↦ g_u k t) atTop (𝓝 (u L t))) ∧
    (θ = 1 / 4 → (∀ k ≥ 2, ∀ x ≤ L, ∀ t ∈ Ico (-τ) T, u₁ k x t = u x t) ∧
      (∀ k ≥ 2, ∀ x ≥ L, ∀ t ∈ Ico (-τ) T, u₂ k x t = u x t)) := by
  refine ⟨fun u' hu' x t ht ↦ parabolic_delay_model_unique hτ hu' hu x t ht,
    fun hθ₀ hθ₁ hθ_ne t ht ↦ ?_, fun hθ ↦ ?_⟩
  · simpa using ((parabolic_nnwr_linear_convergence hτ hθ₀ hθ₁ hθ_ne herr).2.2 t ht).add_const
      (u L t)
  · obtain ⟨_, he₁, he₂, _, _⟩ := parabolic_nnwr_two_iter_convergence hτ hθ herr
    exact ⟨fun k hk x hx t ht ↦ sub_eq_zero.mp (he₁ k hk x hx t ht),
      fun k hk x hx t ht ↦ sub_eq_zero.mp (he₂ k hk x hx t ht)⟩

/-! ### 4. Classical Existence via Bromwich Inversion, Non-Vacuity, and Benchmarks -/

/-- Canonical Bromwich contour abscissa `max 1 (|a₁| + |a₂| + 2)`. -/
noncomputable def parabolicCanonicalAbscissa (a₁ a₂ : ℝ) : ℝ := max 1 (|a₁| + |a₂| + 2)
/-- Function-level unfolding of `parabolicCanonicalAbscissa`. -/
theorem parabolicCanonicalAbscissa_def (a₁ a₂ : ℝ) :
    parabolicCanonicalAbscissa a₁ a₂ = max 1 (|a₁| + |a₂| + 2) := by rfl
/-- Evaluates `parabolicCanonicalAbscissa` at `(a₁, a₂)`. -/
@[simp, grind =]
theorem parabolicCanonicalAbscissa_apply (a₁ a₂ : ℝ) :
    parabolicCanonicalAbscissa a₁ a₂ = max 1 (|a₁| + |a₂| + 2) := by rfl

private noncomputable def parabolicAbscissaBase (a₁ a₂ : ℝ) : ℝ := max 0 (|a₁| + |a₂| + 1)
private noncomputable def parabolicBromwichIntegrand (υ a₁ a₂ τ L : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ z) (bromwichOrder7Hat 0 z) x

/-- Canonical smooth left half-line parabolic Dirichlet solution via real Bromwich inversion. -/
noncomputable def parabolicCanonicalDirichletLeft (υ a₁ a₂ τ L : ℝ) (x t : ℝ) : ℝ :=
  bromwichHalfPlaneReal (parabolicCanonicalAbscissa a₁ a₂)
    (fun z ↦ halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ z)
      (bromwichOrder7Hat 0 z) x) t
/-- Function-level unfolding of `parabolicCanonicalDirichletLeft`. -/
theorem parabolicCanonicalDirichletLeft_def (υ a₁ a₂ τ L : ℝ) :
    parabolicCanonicalDirichletLeft υ a₁ a₂ τ L = fun x t ↦
      bromwichHalfPlaneReal (parabolicCanonicalAbscissa a₁ a₂)
        (fun z ↦ halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ z)
          (bromwichOrder7Hat 0 z) x) t := by rfl
/-- Evaluates `parabolicCanonicalDirichletLeft` at `(x, t)`. -/
@[simp, grind =]
theorem parabolicCanonicalDirichletLeft_apply (υ a₁ a₂ τ L x t : ℝ) :
    parabolicCanonicalDirichletLeft υ a₁ a₂ τ L x t =
      bromwichHalfPlaneReal (parabolicCanonicalAbscissa a₁ a₂)
        (fun z ↦ halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ z)
          (bromwichOrder7Hat 0 z) x) t := by rfl

private lemma neg_half_le_abscissaBase (a₁ a₂ : ℝ) :
    -(0 + 1 / 2 : ℝ) ≤ parabolicAbscissaBase a₁ a₂ :=
  (by norm_num : -(0 + 1 / 2 : ℝ) ≤ 0).trans (le_max_left 0 _)
private lemma re_vertical_line (s y : ℝ) : ((s : ℂ) + (y : ℂ) * Complex.I).re = s := by simp
private lemma parabolicAbscissa_lt (a₁ a₂ : ℝ) :
    parabolicAbscissaBase a₁ a₂ < parabolicCanonicalAbscissa a₁ a₂ := by
  dsimp [parabolicAbscissaBase, parabolicCanonicalAbscissa]
  rcases max_cases (0 : ℝ) (|a₁| + |a₂| + 1) with ⟨h0, _⟩ | ⟨h1, _⟩
  · rw [h0]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  · rw [h1]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
private lemma one_add_im_sq_le_pow (z : ℂ) {m : ℕ} (hm : 2 ≤ m) :
    1 + z.im ^ 2 ≤ (1 + ‖z‖) ^ m := by
  have him : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have h2 : 1 + z.im ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
    calc 1 + z.im ^ 2 = 1 + |z.im| ^ 2 := by rw [sq_abs]
      _ ≤ (1 + |z.im|) ^ 2 := by nlinarith [abs_nonneg z.im]
      _ ≤ (1 + ‖z‖) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  exact h2.trans (pow_le_pow_right₀ (by linarith [norm_nonneg z]) hm)
private lemma parabolicDispersion_arg_re_ge_one {a₁ a₂ τ : ℝ} {z : ℂ}
    (hτ : 0 < τ) (hz : parabolicAbscissaBase a₁ a₂ ≤ z.re) :
    1 ≤ (z + (a₁ : ℂ) + (a₂ : ℂ) * Complex.exp (-(τ : ℂ) * z)).re ∧
    z + (a₁ : ℂ) + (a₂ : ℂ) * Complex.exp (-(τ : ℂ) * z) ∈ Complex.slitPlane ∧
    ‖(a₂ : ℂ) * Complex.exp (-(τ : ℂ) * z)‖ ≤ |a₂| := by
  have hz_nn : 0 ≤ z.re := (le_max_left 0 _).trans hz
  have hz_lb : |a₁| + |a₂| + 1 ≤ z.re := (le_max_right 0 _).trans hz
  have hexp_le : ‖Complex.exp (-(τ : ℂ) * z)‖ ≤ 1 := by
    rw [Complex.norm_exp, _root_.neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    exact Real.exp_le_one_iff.mpr (by nlinarith [hτ.le])
  have ha₂_norm : ‖(a₂ : ℂ) * Complex.exp (-(τ : ℂ) * z)‖ ≤ |a₂| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg a₂)).trans_eq (mul_one _)
  have h1 := (Complex.abs_re_le_norm ((a₂ : ℂ) * Complex.exp (-(τ : ℂ) * z))).trans ha₂_norm
  have hre : 1 ≤ (z + (a₁ : ℂ) + (a₂ : ℂ) * Complex.exp (-(τ : ℂ) * z)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith [neg_abs_le a₁, neg_abs_le ((a₂ : ℂ) * Complex.exp (-(τ : ℂ) * z)).re]
  exact ⟨hre, Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith)), ha₂_norm⟩
private lemma parabolicDispersion_re_and_norm_bounds {υ a₁ a₂ τ : ℝ} {z : ℂ}
    (hυ : 0 < υ) (hτ : 0 < τ) (hz : parabolicAbscissaBase a₁ a₂ ≤ z.re) :
    1 / υ ≤ (parabolicDispersion υ a₁ a₂ τ z).re ∧
    ‖parabolicDispersion υ a₁ a₂ τ z‖ ≤ ((2 + |a₁| + |a₂|) / υ) * (1 + ‖z‖) := by
  obtain ⟨hre_one, hslit, h2⟩ := parabolicDispersion_arg_re_ge_one hτ hz
  set W : ℂ := z + (a₁ : ℂ) + (a₂ : ℂ) * Complex.exp (-(τ : ℂ) * z)
  have hW_norm_ge : 1 ≤ ‖W‖ := hre_one.trans ((le_abs_self W.re).trans (Complex.abs_re_le_norm W))
  have hre_disp : 1 / υ ≤ (parabolicDispersion υ a₁ a₂ τ z).re := by
    rw [parabolicDispersion_apply, Complex.div_ofReal_re]
    exact div_le_div_of_nonneg_right (by
      rw [Complex.re_cpow_half_eq_sqrt hslit]
      exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))) hυ.le
  have h1 : ‖z + (a₁ : ℂ)‖ ≤ ‖z‖ + |a₁| := by simpa [Complex.norm_real] using norm_add_le z (a₁ : ℂ)
  have h3 : ‖W‖ ≤ ‖z‖ + |a₁| + |a₂| := (norm_add_le _ _).trans (by linarith)
  have hW_ub : ‖W‖ ≤ (1 + |a₁| + |a₂|) * (1 + ‖z‖) := by
    nlinarith [norm_nonneg z, abs_nonneg a₁, abs_nonneg a₂]
  have hsqrt_ub : Real.sqrt ‖W‖ ≤ (2 + |a₁| + |a₂|) * (1 + ‖z‖) := by
    nlinarith [Real.sq_sqrt (norm_nonneg W), Real.sqrt_nonneg ‖W‖, norm_nonneg W, norm_nonneg z]
  refine ⟨hre_disp, ?_⟩
  rw [parabolicDispersion_apply, norm_div, Complex.norm_cpow_half, Complex.norm_real,
    Real.norm_of_nonneg hυ.le, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hsqrt_ub hυ.le
private lemma norm_cexp_parabolicDispersion_le {υ a₁ a₂ τ L x : ℝ} {z : ℂ}
    (hυ : 0 < υ) (hτ : 0 < τ) (hx : x ≤ L) (hz : parabolicAbscissaBase a₁ a₂ ≤ z.re) :
    ‖Complex.exp (parabolicDispersion υ a₁ a₂ τ z * ((x : ℂ) - (L : ℂ)))‖ ≤
      Real.exp ((1 / υ) * (x - L)) ∧ Real.exp ((1 / υ) * (x - L)) ≤ 1 := by
  obtain ⟨hre, _⟩ := parabolicDispersion_re_and_norm_bounds hυ hτ hz
  refine ⟨?_, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr hx))⟩
  rw [Complex.norm_exp, ← Complex.ofReal_sub, Complex.re_mul_ofReal]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hre (sub_nonpos.mpr hx))
private lemma continuous_parabolicDispersion_vertical (υ a₁ a₂ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (fun y : ℝ ↦ parabolicDispersion υ a₁ a₂ τ
      ((parabolicCanonicalAbscissa a₁ a₂ : ℂ) + (y : ℂ) * Complex.I)) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    ((differentiableAt_parabolicDispersion υ a₁ a₂ τ
      (parabolicDispersion_arg_re_ge_one hτ
        (by rw [re_vertical_line]; exact (parabolicAbscissa_lt a₁ a₂).le)).2.1).continuousAt).comp
      (by fun_prop)
private lemma continuous_bromwichOrder7Hat_vertical (a₁ a₂ : ℝ) :
    Continuous (fun y : ℝ ↦ bromwichOrder7Hat 0
      ((parabolicCanonicalAbscissa a₁ a₂ : ℂ) + (y : ℂ) * Complex.I)) := by
  have hhat : HasHalfPlaneDecay (parabolicAbscissaBase a₁ a₂) 5 (bromwichOrder7Hat 0) :=
    (hasHalfPlaneDecay_bromwichOrder7Hat 0).mono_abscissa (neg_half_le_abscissaBase a₁ a₂)
  refine (hasHalfPlaneDecay_iff.mp hhat).1.continuousOn.comp_continuous (by fun_prop) fun y ↦ ?_
  change parabolicAbscissaBase a₁ a₂ < ((parabolicCanonicalAbscissa a₁ a₂ : ℂ) + (y : ℂ) * I).re
  rw [re_vertical_line]; exact parabolicAbscissa_lt a₁ a₂
private lemma hasHalfPlaneDecay_parabolicBromwichIntegrand (a₁ a₂ L x : ℝ) {υ τ : ℝ}
    (hυ : 0 < υ) (hτ : 0 < τ) (hx : x ≤ L) :
    HasHalfPlaneDecay (parabolicAbscissaBase a₁ a₂) 5
      (fun z ↦ parabolicBromwichIntegrand υ a₁ a₂ τ L z x) ∧
    HasHalfPlaneDecay (parabolicAbscissaBase a₁ a₂) 3
      (fun z ↦ parabolicDispersion υ a₁ a₂ τ z ^ 2 *
        parabolicBromwichIntegrand υ a₁ a₂ τ L z x) := by
  let σ₀ := parabolicAbscissaBase a₁ a₂
  have hhat : HasHalfPlaneDecay σ₀ 5 (bromwichOrder7Hat 0) :=
    (hasHalfPlaneDecay_bromwichOrder7Hat 0).mono_abscissa (neg_half_le_abscissaBase a₁ a₂)
  have hdiff_disp : DifferentiableOn ℂ (parabolicDispersion υ a₁ a₂ τ) {z : ℂ | σ₀ < z.re} :=
    fun z hz ↦ (differentiableAt_parabolicDispersion υ a₁ a₂ τ
      (parabolicDispersion_arg_re_ge_one hτ
        (Set.mem_ofPred_eq.mp hz).le).2.1).differentiableWithinAt
  have hdiff_F : DifferentiableOn ℂ (fun z ↦ parabolicBromwichIntegrand υ a₁ a₂ τ L z x)
      {z : ℂ | σ₀ < z.re} := by
    have heq : (fun z ↦ parabolicBromwichIntegrand υ a₁ a₂ τ L z x) = fun z ↦
        bromwichOrder7Hat 0 z * Complex.exp (parabolicDispersion υ a₁ a₂ τ z * (x - L)) := by
      ext z; dsimp [parabolicBromwichIntegrand]; rw [halfLineDirichletLeft_apply]
    rw [heq]; exact (hasHalfPlaneDecay_iff.mp hhat).1.mul ((hdiff_disp.mul_const _).cexp)
  have hF_decay : HasHalfPlaneDecay σ₀ 5 (fun z ↦ parabolicBromwichIntegrand υ a₁ a₂ τ L z x) := by
    rw [hasHalfPlaneDecay_iff]; refine ⟨hdiff_F, fun σ₁ hσ₁ ↦ ?_⟩
    obtain ⟨Ch, hCh, hbh⟩ := (hasHalfPlaneDecay_iff.mp hhat).2 σ₁ hσ₁
    refine ⟨Ch, hCh, fun z hz ↦ ?_⟩
    obtain ⟨h1, h2⟩ := norm_cexp_parabolicDispersion_le hυ hτ hx (hσ₁.le.trans hz)
    dsimp [parabolicBromwichIntegrand]; rw [halfLineDirichletLeft_apply, norm_mul]
    exact (mul_le_mul (hbh z hz) (h1.trans h2) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  refine ⟨hF_decay, ?_⟩; rw [hasHalfPlaneDecay_iff]
  refine ⟨(hdiff_disp.pow 2).mul hdiff_F, fun σ₁ hσ₁ ↦ ?_⟩
  obtain ⟨Ch, hCh, hbh⟩ := (hasHalfPlaneDecay_iff.mp hF_decay).2 σ₁ hσ₁
  let Cω : ℝ := (2 + |a₁| + |a₂|) / υ; have hCω : 0 < Cω := by dsimp [Cω]; positivity
  refine ⟨Cω ^ 2 * Ch, by positivity, fun z hz ↦ ?_⟩
  obtain ⟨_, hnorm_disp⟩ := parabolicDispersion_re_and_norm_bounds hυ hτ (hσ₁.le.trans hz)
  have h1z : 0 < 1 + ‖z‖ := by positivity
  rw [norm_mul, norm_pow]
  calc ‖parabolicDispersion υ a₁ a₂ τ z‖ ^ 2 * ‖parabolicBromwichIntegrand υ a₁ a₂ τ L z x‖
      ≤ (Cω * (1 + ‖z‖)) ^ 2 * (Ch / (1 + ‖z‖) ^ (5 + 2)) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm_disp 2) (hbh z hz)
          (norm_nonneg _) (by positivity)
    _ = (Cω ^ 2 * Ch) / (1 + ‖z‖) ^ (3 + 2) := by
        rw [show (1 + ‖z‖) ^ (5 + 2) = (1 + ‖z‖) ^ 2 * (1 + ‖z‖) ^ (3 + 2) by ring]
        field_simp [h1z.ne']
private lemma norm_hat_mul_disp_le {υ a₁ a₂ τ Ch : ℝ} {z : ℂ} (hυ : 0 < υ) (hτ : 0 < τ)
    (hCh : 0 ≤ Ch) (hz : parabolicAbscissaBase a₁ a₂ ≤ z.re)
    (hhat : ‖bromwichOrder7Hat 0 z‖ ≤ Ch / (1 + ‖z‖) ^ 7) :
    ‖bromwichOrder7Hat 0 z * parabolicDispersion υ a₁ a₂ τ z‖ ≤
      (Ch * ((2 + |a₁| + |a₂|) / υ)) / (1 + ‖z‖) ^ 6 := by
  obtain ⟨_, hnorm_disp⟩ := parabolicDispersion_re_and_norm_bounds hυ hτ hz
  have h1z_pos : 0 < 1 + ‖z‖ := by positivity
  rw [norm_mul]
  calc ‖bromwichOrder7Hat 0 z‖ * ‖parabolicDispersion υ a₁ a₂ τ z‖
      ≤ (Ch / (1 + ‖z‖) ^ 7) * (((2 + |a₁| + |a₂|) / υ) * (1 + ‖z‖)) :=
        mul_le_mul hhat hnorm_disp (norm_nonneg _) (by positivity)
    _ = (Ch * ((2 + |a₁| + |a₂|) / υ)) / (1 + ‖z‖) ^ 6 := by
        rw [show (1 + ‖z‖) ^ 7 = (1 + ‖z‖) * (1 + ‖z‖) ^ 6 by ring]; field_simp [h1z_pos.ne']
private lemma exists_bromwichOrder7Hat_canonical_bound (a₁ a₂ : ℝ) :
    ∃ Ch ≥ 0, ∀ z : ℂ, parabolicCanonicalAbscissa a₁ a₂ ≤ z.re →
      ‖bromwichOrder7Hat 0 z‖ ≤ Ch / (1 + ‖z‖) ^ 7 :=
  (hasHalfPlaneDecay_iff.mp ((hasHalfPlaneDecay_bromwichOrder7Hat 0).mono_abscissa
    (neg_half_le_abscissaBase a₁ a₂))).2 _ (parabolicAbscissa_lt a₁ a₂)
private lemma hasParamVerticalDecay_parabolicBromwichIntegrand (a₁ a₂ L : ℝ) {υ τ : ℝ}
    (hυ : 0 < υ) (hτ : 0 < τ) :
    HasParamVerticalDecay (parabolicCanonicalAbscissa a₁ a₂) (Iio L) 2
      (parabolicBromwichIntegrand υ a₁ a₂ τ L) := by
  let σ₀ := parabolicAbscissaBase a₁ a₂; let σ := parabolicCanonicalAbscissa a₁ a₂
  have hσ : σ₀ < σ := parabolicAbscissa_lt a₁ a₂
  obtain ⟨Ch, hCh, hbh⟩ := exists_bromwichOrder7Hat_canonical_bound a₁ a₂
  let Cω : ℝ := (2 + |a₁| + |a₂|) / υ; have hCω : 0 < Cω := by dsimp [Cω]; positivity
  rw [hasParamVerticalDecay_iff]
  refine ⟨fun y ↦ ?_, fun x _ ↦ ?_, fun x₀ hx₀ ↦ ⟨Iio L, Iio_mem_nhds hx₀, Subset.rfl, ?_⟩⟩
  · set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hlin : ContDiff ℝ 2 (fun u : ℝ ↦
        parabolicDispersion υ a₁ a₂ τ z * (Complex.ofRealCLM u - (L : ℂ))) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.sub contDiff_const)
    exact (contDiff_const.mul hlin.cexp).contDiffOn.congr fun u _ ↦ by
      dsimp [parabolicBromwichIntegrand]; rw [halfLineDirichletLeft_apply]
  · have hcont : Continuous (fun y : ℝ ↦ bromwichOrder7Hat 0 ((σ : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (parabolicDispersion υ a₁ a₂ τ ((σ : ℂ) + (y : ℂ) * Complex.I) * (x - L))) :=
      (continuous_bromwichOrder7Hat_vertical a₁ a₂).mul (Complex.continuous_exp.comp
        ((continuous_parabolicDispersion_vertical υ a₁ a₂ hτ).mul continuous_const))
    exact hcont.aestronglyMeasurable.congr (Eventually.of_forall fun y ↦ by
      dsimp [parabolicBromwichIntegrand]; rw [halfLineDirichletLeft_apply])
  · intro j k hjk; let Ck : ℝ := Ch * (1 + Cω + Cω ^ 2)
    refine ⟨Ck, by positivity, fun y x hx ↦ ?_⟩
    set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hz_re : z.re = σ := re_vertical_line σ y; have hz_ge : σ₀ ≤ z.re := hz_re ▸ hσ.le
    obtain ⟨_, hnorm_disp⟩ := parabolicDispersion_re_and_norm_bounds hυ hτ hz_ge
    obtain ⟨hexp1, hexp2⟩ := norm_cexp_parabolicDispersion_le hυ hτ (mem_Iio.mp hx).le hz_ge
    have hexp_le := hexp1.trans hexp2
    have hhat_le : ‖bromwichOrder7Hat 0 z‖ ≤ Ch / (1 + ‖z‖) ^ 7 := hbh z hz_re.symm.le
    have h1z_pos : 0 < 1 + ‖z‖ := by positivity
    have hit_bound : ‖iteratedDeriv k (parabolicBromwichIntegrand υ a₁ a₂ τ L z) x‖ ≤
        Ck / (1 + ‖z‖) ^ (7 - k) := by
      rcases k with _ | _ | k
      · simp only [iteratedDeriv_zero, Nat.sub_zero, parabolicBromwichIntegrand,
          halfLineDirichletLeft_apply, norm_mul]
        exact (mul_le_mul hhat_le hexp_le (norm_nonneg _) (by positivity)).trans
          ((mul_one _).trans_le (div_le_div_of_nonneg_right
            (by dsimp [Ck]; nlinarith [hCh, hCω]) (by positivity)))
      · rw [iteratedDeriv_one]
        change ‖deriv (halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ z)
          (bromwichOrder7Hat 0 z)) x‖ ≤ Ck / (1 + ‖z‖) ^ 6
        rw [deriv_halfLineDirichletLeft, norm_mul]
        exact (mul_le_mul (norm_hat_mul_disp_le hυ hτ hCh hz_ge hhat_le) hexp_le
          (norm_nonneg _) (by positivity)).trans ((mul_one _).trans_le
          (div_le_div_of_nonneg_right (by dsimp [Ck, Cω]; nlinarith [hCh, sq_nonneg Cω])
            (by positivity)))
      · obtain rfl : k = 0 := by omega
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        change ‖deriv (deriv (halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ z)
          (bromwichOrder7Hat 0 z))) x‖ ≤ Ck / (1 + ‖z‖) ^ 5
        rw [deriv_deriv_halfLineDirichletLeft, halfLineDirichletLeft_apply, norm_mul, norm_pow,
          norm_mul]
        calc ‖parabolicDispersion υ a₁ a₂ τ z‖ ^ 2 * _
            ≤ (Cω * (1 + ‖z‖)) ^ 2 * ((Ch / (1 + ‖z‖) ^ 7) * 1) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm_disp 2)
                (mul_le_mul hhat_le hexp_le (norm_nonneg _) (by positivity))
                (by positivity) (by positivity)
          _ = (Ch * Cω ^ 2) / (1 + ‖z‖) ^ 5 := by
              rw [show (1 + ‖z‖) ^ 7 = (1 + ‖z‖) ^ 2 * (1 + ‖z‖) ^ 5 by ring]
              field_simp [h1z_pos.ne']
          _ ≤ Ck / (1 + ‖z‖) ^ 5 :=
              div_le_div_of_nonneg_right (by dsimp [Ck]; nlinarith [hCh, hCω]) (by positivity)
    have hzj : ‖z ^ j‖ ≤ (1 + ‖z‖) ^ j :=
      (norm_pow z j).le.trans (pow_le_pow_left₀ (norm_nonneg z) (by linarith) j)
    have hy_le : 1 + y ^ 2 ≤ (1 + ‖z‖) ^ (7 - k - j) := by
      simpa [z] using one_add_im_sq_le_pow z (m := 7 - k - j) (by omega)
    rw [norm_mul]
    calc ‖z ^ j‖ * ‖iteratedDeriv k (parabolicBromwichIntegrand υ a₁ a₂ τ L z) x‖
        ≤ (1 + ‖z‖) ^ j * (Ck / (1 + ‖z‖) ^ (7 - k)) :=
          mul_le_mul hzj hit_bound (norm_nonneg _) (by positivity)
      _ = Ck / (1 + ‖z‖) ^ (7 - k - j) := by
          rw [show (1 + ‖z‖) ^ (7 - k) = (1 + ‖z‖) ^ j * (1 + ‖z‖) ^ (7 - k - j) by
            rw [← pow_add]; congr 1; omega]
          field_simp [h1z_pos.ne']
      _ ≤ Ck / (1 + y ^ 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hy_le
private lemma continuous_bromwichReal_clamped (a₁ a₂ L : ℝ) {υ τ C : ℝ} {A : ℂ → ℂ}
    (hυ : 0 < υ) (hτ : 0 < τ)
    (hA_cont : Continuous (fun y : ℝ ↦
      A ((parabolicCanonicalAbscissa a₁ a₂ : ℂ) + (y : ℂ) * Complex.I)))
    (hA_bd : ∀ y : ℝ,
      ‖A ((parabolicCanonicalAbscissa a₁ a₂ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * (1 + y ^ 2)⁻¹) :
    Continuous (fun p : ℝ × ℝ ↦ bromwichHalfPlaneReal (parabolicCanonicalAbscissa a₁ a₂)
      (fun z ↦ A z * Complex.exp (parabolicDispersion υ a₁ a₂ τ z *
        (Complex.ofReal (min p.1 L) - (L : ℂ)))) p.2) := by
  let σ := parabolicCanonicalAbscissa a₁ a₂
  have hσ_ge : parabolicAbscissaBase a₁ a₂ ≤ σ := (parabolicAbscissa_lt a₁ a₂).le
  have hdisp_cont := continuous_parabolicDispersion_vertical υ a₁ a₂ hτ
  have hcont_c : Continuous (fun p : ℝ × ℝ ↦ ∫ y : ℝ,
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * p.2) * (A ((σ : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (parabolicDispersion υ a₁ a₂ τ ((σ : ℂ) + (y : ℂ) * Complex.I) *
          (Complex.ofReal (min p.1 L) - (L : ℂ))))) := by
    refine continuous_iff_continuousAt.mpr fun ⟨x₀, t₀⟩ ↦ continuousAt_of_dominated
      (bound := fun y : ℝ ↦ (Real.exp (|σ| * (|t₀| + 1)) * C) * (1 + y ^ 2)⁻¹) ?_ ?_
      (integrable_inv_one_add_sq.const_mul _) ?_
    · exact Eventually.of_forall fun p ↦ (((by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * p.2))).mul
        (hA_cont.mul (Complex.continuous_exp.comp
          (hdisp_cont.mul continuous_const)))).aestronglyMeasurable
    · filter_upwards [prod_mem_nhds univ_mem (Metric.ball_mem_nhds t₀ one_pos)] with p hp
      refine Eventually.of_forall fun y ↦ ?_
      set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
      have htb : |p.2| ≤ |t₀| + 1 := by
        have hd : |p.2 - t₀| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hp.2
        linarith [abs_sub_abs_le_abs_sub p.2 t₀]
      have hexp_t : ‖Complex.exp (z * p.2)‖ ≤ Real.exp (|σ| * (|t₀| + 1)) := by
        rw [Complex.norm_exp, Complex.re_mul_ofReal, re_vertical_line]
        exact Real.exp_le_exp.mpr ((le_abs_self (σ * p.2)).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left htb (abs_nonneg σ)))
      obtain ⟨h1, h2⟩ := norm_cexp_parabolicDispersion_le (a₁ := a₁) (a₂ := a₂) (z := z) hυ hτ
        (min_le_right p.1 L) (by rw [re_vertical_line]; exact hσ_ge)
      rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul hexp_t ((mul_le_mul (hA_bd y) (h1.trans h2) (norm_nonneg _)
        ((norm_nonneg _).trans (hA_bd y))).trans_eq (mul_one _)) (by positivity) (Real.exp_pos _).le
    · refine Eventually.of_forall fun y ↦ Continuous.continuousAt ?_
      have hmin_c : Continuous (fun p : ℝ × ℝ ↦ Complex.ofReal (min p.1 L) - (L : ℂ)) :=
        (Complex.continuous_ofReal.comp (continuous_fst.min continuous_const)).sub continuous_const
      exact ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * p.2))).mul
        (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul hmin_c)))
  simp_rw [bromwichHalfPlaneReal_def, bromwichHalfPlane_def, verticalLineIntegral_def]
  exact Complex.continuous_re.comp (continuous_const.mul hcont_c)
private lemma continuous_clamped_parabolicCanonical (a₁ a₂ L : ℝ) {υ τ : ℝ}
    (hυ : 0 < υ) (hτ : 0 < τ) :
    Continuous (fun p : ℝ × ℝ ↦ parabolicCanonicalDirichletLeft υ a₁ a₂ τ L (min p.1 L) p.2) := by
  let σ := parabolicCanonicalAbscissa a₁ a₂
  obtain ⟨Ch, hCh, hbh⟩ := exists_bromwichOrder7Hat_canonical_bound a₁ a₂
  have hc := continuous_bromwichReal_clamped a₁ a₂ L hυ hτ
    (A := bromwichOrder7Hat 0) (C := Ch) (continuous_bromwichOrder7Hat_vertical a₁ a₂)
    (fun y ↦ by
      set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
      have hy_le : 1 + y ^ 2 ≤ (1 + ‖z‖) ^ 7 := by
        simpa [z] using one_add_im_sq_le_pow z (m := 7) (by omega)
      exact (hbh z (by rw [re_vertical_line])).trans
        ((div_le_div_of_nonneg_left hCh (by positivity) hy_le).trans_eq (div_eq_mul_inv _ _)))
  exact hc.congr fun p ↦ congrArg (fun H ↦ bromwichHalfPlaneReal σ H p.2)
    (funext fun _ ↦ (halfLineDirichletLeft_apply L _ _ _).symm)
private lemma differentiableWithinAt_Iic_parabolicCanonical (a₁ a₂ L : ℝ) {υ τ : ℝ}
    (hυ : 0 < υ) (hτ : 0 < τ) (t : ℝ)
    (hparam : HasParamVerticalDecay (parabolicCanonicalAbscissa a₁ a₂) (Iio L) 2
      (parabolicBromwichIntegrand υ a₁ a₂ τ L))
    (hcd_x : ContDiffOn ℝ 2 (fun y ↦ parabolicCanonicalDirichletLeft υ a₁ a₂ τ L y t) (Iio L)) :
    DifferentiableWithinAt ℝ
      (fun y ↦ parabolicCanonicalDirichletLeft υ a₁ a₂ τ L y t) (Iic L) L := by
  let σ₀ := parabolicAbscissaBase a₁ a₂; let σ := parabolicCanonicalAbscissa a₁ a₂
  have hσ : σ₀ < σ := parabolicAbscissa_lt a₁ a₂
  obtain ⟨Ch, hCh, hbh⟩ := exists_bromwichOrder7Hat_canonical_bound a₁ a₂
  let Cω : ℝ := (2 + |a₁| + |a₂|) / υ; have hCω : 0 < Cω := by dsimp [Cω]; positivity
  let G : ℝ → ℝ := fun u ↦ bromwichHalfPlaneReal σ
    (fun z ↦ deriv (parabolicBromwichIntegrand υ a₁ a₂ τ L z) (min u L)) t
  have hG_cont : Continuous G := by
    have hc := continuous_bromwichReal_clamped a₁ a₂ L hυ hτ
      (A := fun z ↦ bromwichOrder7Hat 0 z * parabolicDispersion υ a₁ a₂ τ z) (C := Ch * Cω)
      ((continuous_bromwichOrder7Hat_vertical a₁ a₂).mul
        (continuous_parabolicDispersion_vertical υ a₁ a₂ hτ))
      (fun y ↦ by
        set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
        have hy_le : 1 + y ^ 2 ≤ (1 + ‖z‖) ^ 6 := by
          simpa [z] using one_add_im_sq_le_pow z (m := 6) (by omega)
        exact (norm_hat_mul_disp_le hυ hτ hCh (by rw [re_vertical_line]; exact hσ.le)
          (hbh z (by rw [re_vertical_line]))).trans
          ((div_le_div_of_nonneg_left (by positivity) (by positivity) hy_le).trans_eq
            (div_eq_mul_inv _ _)))
    exact (hc.comp (continuous_id.prodMk (continuous_const (y := t)))).congr fun u ↦
      congrArg (fun H ↦ bromwichHalfPlaneReal σ H t) (funext fun z ↦
        (deriv_halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ z)
          (bromwichOrder7Hat 0 z) (min u L)).symm)
  have hdiff_lt : ∀ᶠ u in 𝓝[<] L,
      DifferentiableAt ℝ (fun y ↦ parabolicCanonicalDirichletLeft υ a₁ a₂ τ L y t) u :=
    Eventually.mono self_mem_nhdsWithin fun u hu ↦
      (hcd_x.differentiableOn (by norm_num)).differentiableAt (Iio_mem_nhds hu)
  have hderiv_eq :
      deriv (fun y ↦ parabolicCanonicalDirichletLeft υ a₁ a₂ τ L y t) =ᶠ[𝓝[<] L] G := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hit := iteratedDeriv_bromwichHalfPlaneReal_param isOpen_Iio hparam (k := 1)
      (by omega) (t := t) hu
    rw [iteratedDeriv_one] at hit; dsimp [G]; rw [min_eq_left (mem_Iio.mp hu).le]
    exact hit.trans (congrArg (fun H ↦ bromwichHalfPlaneReal σ H t)
      (funext fun _ ↦ congrFun iteratedDeriv_one u))
  have hcont_within : ContinuousWithinAt
      (fun y ↦ parabolicCanonicalDirichletLeft υ a₁ a₂ τ L y t) (Iic L) L :=
    ((continuous_clamped_parabolicCanonical a₁ a₂ L hυ hτ).comp
      (continuous_id.prodMk (continuous_const (y := t)))).continuousWithinAt.congr
      (fun u hu ↦ by
        change parabolicCanonicalDirichletLeft υ a₁ a₂ τ L u t =
          parabolicCanonicalDirichletLeft υ a₁ a₂ τ L (min u L) t
        rw [min_eq_left (mem_Iic.mp hu)])
      (by
        change parabolicCanonicalDirichletLeft υ a₁ a₂ τ L L t =
          parabolicCanonicalDirichletLeft υ a₁ a₂ τ L (min L L) t
        rw [min_self])
  have htend := (hG_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hderiv_eq.symm
  exact (hasDerivWithinAt_Iic_of_tendsto_deriv hcont_within hdiff_lt htend).differentiableWithinAt

/-- Non-vacuous classical existence for the left half-line parabolic Dirichlet problem via Bromwich
Laplace inversion for any `0 < υ` and `0 < τ`. -/
theorem isParabolicDirichletLeftSol_canonical {υ a₁ a₂ τ L T : ℝ} (hυ : 0 < υ) (hτ : 0 < τ) :
    IsParabolicDirichletLeftSol υ a₁ a₂ τ L T
      (bromwichOrder7Waveform 0 (parabolicCanonicalAbscissa a₁ a₂))
      (parabolicCanonicalDirichletLeft υ a₁ a₂ τ L) := by
  let σ₀ := parabolicAbscissaBase a₁ a₂; let σ := parabolicCanonicalAbscissa a₁ a₂
  have hσ : σ₀ < σ := parabolicAbscissa_lt a₁ a₂
  have hparam := hasParamVerticalDecay_parabolicBromwichIntegrand a₁ a₂ L hυ hτ
  have hcd_joint := contDiffOn_bromwichHalfPlaneReal_param isOpen_Iio hparam
  have hcd_space : ∀ t : ℝ,
      ContDiffOn ℝ 2 (fun y ↦ parabolicCanonicalDirichletLeft υ a₁ a₂ τ L y t) (Iio L) := fun t ↦
    (hcd_joint.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy ↦ ⟨mem_univ t, hy⟩)).congr
      (fun _ _ ↦ rfl)
  rw [isParabolicDirichletLeftSol_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (continuous_clamped_parabolicCanonical a₁ a₂ L hυ hτ).continuousOn.congr fun p hp ↦ ?_
    change parabolicCanonicalDirichletLeft υ a₁ a₂ τ L p.1 p.2 =
      parabolicCanonicalDirichletLeft υ a₁ a₂ τ L (min p.1 L) p.2
    rw [min_eq_left hp.1]
  · intro x hx t _
    have hdec := (hasHalfPlaneDecay_parabolicBromwichIntegrand a₁ a₂ L x hυ hτ hx.le).1.mono_order
      (by omega : 1 ≤ 5)
    exact ((contDiff_bromwichHalfPlaneReal hdec hσ).differentiable (by norm_num)).differentiableAt
  · exact fun t _ ↦ (hcd_space t).differentiableOn (by norm_num)
  · exact fun x hx t _ ↦
      (((hcd_space t).deriv_of_isOpen isOpen_Iio (m := 1) (by norm_num)).differentiableOn
        (by norm_num)).differentiableAt (Iio_mem_nhds hx)
  · exact fun t _ ↦ differentiableWithinAt_Iic_parabolicCanonical a₁ a₂ L hυ hτ t hparam
      (hcd_space t)
  · intro x hx t _
    obtain ⟨hdec_F, hdec_ω2⟩ := hasHalfPlaneDecay_parabolicBromwichIntegrand a₁ a₂ L x hυ hτ hx.le
    have hF0 := hdec_F.mono_order (Nat.zero_le 5)
    have hzF0 := (hdec_F.mono_order (by omega : 1 ≤ 5)).mul_id
    have hω2_0 := (hdec_ω2.mono_order (Nat.zero_le 3)).const_mul ((υ ^ 2 : ℝ) : ℂ)
    have ha₁_0 := hF0.const_mul (a₁ : ℂ)
    have ha₂_0 := (hF0.cexp_neg_mul hτ.le).const_mul (a₂ : ℂ)
    have htime_eq : timeDeriv (parabolicCanonicalDirichletLeft υ a₁ a₂ τ L) x t =
        bromwichHalfPlaneReal σ (fun z ↦ z * parabolicBromwichIntegrand υ a₁ a₂ τ L z x) t := by
      have hit := iteratedDeriv_bromwichHalfPlaneReal
        (hdec_F.mono_order (by omega : 1 ≤ 5)) hσ le_rfl t
      rw [iteratedDeriv_one] at hit; simp only [pow_one] at hit; rw [timeDeriv_apply]; exact hit
    have hspace2_eq : spatialDeriv2 (parabolicCanonicalDirichletLeft υ a₁ a₂ τ L) x t =
        bromwichHalfPlaneReal σ (fun z ↦ parabolicDispersion υ a₁ a₂ τ z ^ 2 *
          parabolicBromwichIntegrand υ a₁ a₂ τ L z x) t := by
      have hit := iteratedDeriv_bromwichHalfPlaneReal_param isOpen_Iio hparam (k := 2)
        le_rfl (t := t) hx
      rw [iteratedDeriv_succ, iteratedDeriv_one] at hit; rw [spatialDeriv2_apply]
      exact hit.trans (congrArg (fun H ↦ bromwichHalfPlaneReal σ H t) (funext fun z ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact deriv_deriv_halfLineDirichletLeft L _ _ x))
    have hcur_eq : parabolicCanonicalDirichletLeft υ a₁ a₂ τ L x t =
        bromwichHalfPlaneReal σ (fun z ↦ parabolicBromwichIntegrand υ a₁ a₂ τ L z x) t := rfl
    rw [parabolicDelayOp_apply, htime_eq, hspace2_eq,
      show parabolicCanonicalDirichletLeft υ a₁ a₂ τ L x (t - τ) = bromwichHalfPlaneReal σ
        (fun z ↦ Complex.exp (-z * (τ : ℂ)) * parabolicBromwichIntegrand υ a₁ a₂ τ L z x) t from
        (bromwichHalfPlaneReal_sub_delay hF0 hσ hτ.le t).symm,
      hcur_eq, ← bromwichHalfPlaneReal_ofReal_mul σ (υ ^ 2),
      ← bromwichHalfPlaneReal_ofReal_mul σ a₁, ← bromwichHalfPlaneReal_ofReal_mul σ a₂,
      ← bromwichHalfPlaneReal_sub t hzF0 hω2_0 hσ,
      ← bromwichHalfPlaneReal_add t (hzF0.sub hω2_0) ha₁_0 hσ,
      ← bromwichHalfPlaneReal_add t ((hzF0.sub hω2_0).add ha₁_0) ha₂_0 hσ]
    refine (congrArg (fun H ↦ bromwichHalfPlaneReal σ H t) (funext fun z ↦ ?_)).trans
      (bromwichHalfPlaneReal_zero σ t)
    push_cast
    rw [show Complex.exp (-z * (τ : ℂ)) = Complex.exp (-(τ : ℂ) * z) from
      congrArg Complex.exp (by ring)]
    linear_combination -parabolicBromwichIntegrand υ a₁ a₂ τ L z x *
      parabolicDispersion_sq hυ.ne' a₁ a₂ τ z
  · intro x hx t ht_mem
    exact bromwichHalfPlaneReal_eq_zero_of_nonpos
      ((hasHalfPlaneDecay_parabolicBromwichIntegrand a₁ a₂ L x hυ hτ hx).1.mono_order
        (Nat.zero_le 5)) hσ ht_mem.2
  · intro t₁ _
    have hhat : HasHalfPlaneDecay σ₀ 0 (bromwichOrder7Hat 0) :=
      ((hasHalfPlaneDecay_bromwichOrder7Hat 0).mono_abscissa
        (neg_half_le_abscissaBase a₁ a₂)).mono_order (Nat.zero_le 5)
    obtain ⟨Ch, hCh, hbh⟩ := (hasHalfPlaneDecay_iff.mp hhat).2 σ hσ
    have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let K₁ : ℝ := Real.exp (σ * t₁) * Ch / 2; have hK₁_nn : 0 ≤ K₁ := by dsimp [K₁]; positivity
    have htend_bot : Tendsto (fun x : ℝ ↦ (K₁ + 1) * Real.exp ((1 / υ) * (x - L))) atBot (𝓝 0) :=
      ((by simpa using (Real.tendsto_exp_atBot.comp
        ((tendsto_id.atBot_add (tendsto_const_nhds (x := -L))).const_mul_atBot
          (inv_pos.mpr hυ))).const_mul (K₁ + 1) :
        Tendsto (fun x : ℝ ↦ (K₁ + 1) * Real.exp (υ⁻¹ * (x + -L))) atBot (𝓝 0))).congr
        fun x ↦ congrArg (fun u ↦ (K₁ + 1) * Real.exp u) (by ring)
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [eventually_le_atBot L,
      htend_bot.eventually (Metric.ball_mem_nhds 0 hε)] with x hx_le hx_ball t ht_m
    have hF0 := (hasHalfPlaneDecay_parabolicBromwichIntegrand a₁ a₂ L x hυ hτ hx_le).1.mono_order
      (Nat.zero_le 5)
    have hbd_z : ∀ z : ℂ, σ ≤ z.re → ‖parabolicBromwichIntegrand υ a₁ a₂ τ L z x‖ ≤
          (Ch * Real.exp ((1 / υ) * (x - L))) / (1 + ‖z‖) ^ 2 := fun z hz ↦ by
      obtain ⟨h1, _⟩ := norm_cexp_parabolicDispersion_le hυ hτ hx_le (hσ.le.trans hz)
      rw [parabolicBromwichIntegrand, halfLineDirichletLeft_apply, norm_mul, mul_div_right_comm]
      exact mul_le_mul (hbh z hz) h1 (norm_nonneg _) (by positivity)
    have hnorm_le := (Complex.abs_re_le_norm _).trans
      (norm_bromwichHalfPlane_le hF0 hσ hσ (by positivity) hbd_z t)
    have hexp_t : Real.exp (σ * t) ≤ Real.exp (σ * t₁) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_m.2 hσ_pos.le)
    have hbound_x : |parabolicCanonicalDirichletLeft υ a₁ a₂ τ L x t| ≤
        K₁ * Real.exp ((1 / υ) * (x - L)) := by
      rw [parabolicCanonicalDirichletLeft_apply, bromwichHalfPlaneReal_def]
      exact hnorm_le.trans ((mul_le_mul_of_nonneg_left hexp_t (by positivity)).trans_eq
        (by dsimp [K₁]; ring))
    have hlt_ε : (K₁ + 1) * Real.exp ((1 / υ) * (x - L)) < ε :=
      (le_abs_self _).trans_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hx_ball)
    simp only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg]
    exact hbound_x.trans_lt ((mul_le_mul_of_nonneg_right (by linarith : K₁ ≤ K₁ + 1)
      (Real.exp_pos _).le).trans_lt hlt_ε)
  · intro t _
    rw [parabolicCanonicalDirichletLeft_apply]
    simp only [halfLineDirichletLeft_eval_interface]
    rfl

/-- Non-vacuity of `IsParabolicDNWRSeq`: smooth classical trajectory with `0 < h 0 (T / 2)`. -/
theorem exists_nontrivial_parabolic_dnwr_seq {υ a₁ a₂ τ L T θ : ℝ}
    (hυ : 0 < υ) (hτ : 0 < τ) (hT : 0 < T) :
    ∃ (h : ℕ → ℝ → ℝ) (e₁ e₂ : ℕ → ℝ → ℝ → ℝ),
      IsParabolicDNWRSeq υ a₁ a₂ τ L T θ h e₁ e₂ ∧ 0 < h 0 (T / 2) := by
  let σ := parabolicCanonicalAbscissa a₁ a₂; let h₀ := bromwichOrder7Waveform 0 σ
  let E₁ := parabolicCanonicalDirichletLeft υ a₁ a₂ τ L
  have hE₁ : IsParabolicDirichletLeftSol υ a₁ a₂ τ L T h₀ E₁ :=
    isParabolicDirichletLeftSol_canonical hυ hτ
  let ρ : ℝ := 1 - 2 * θ; let h : ℕ → ℝ → ℝ := fun k t ↦ ρ ^ k * h₀ t
  let e₁ : ℕ → ℝ → ℝ → ℝ := fun | 0, _, _ => 0 | m + 1, x, t => ρ ^ m * E₁ x t
  let e₂ : ℕ → ℝ → ℝ → ℝ := fun | 0, _, _ => 0 | m + 1, x, t => -reflectAt L (e₁ (m + 1)) x t
  refine ⟨h, e₁, e₂, ?_, ?_⟩
  · rw [isParabolicDNWRSeq_iff]; intro k
    have he₁_k : IsParabolicDirichletLeftSol υ a₁ a₂ τ L T (h k) (e₁ (k + 1)) :=
      isParabolicDirichletLeftSol_const_mul (ρ ^ k) hE₁
    obtain ⟨he₂_k, htr_k⟩ := isParabolicNeumannRightSol_neg_reflectAt_of_dirichletLeft he₁_k
    refine ⟨he₁_k, he₂_k, fun t ht ↦ ?_⟩
    change ρ ^ (k + 1) * h₀ t = dnwrUpdate θ (h k) (fun s ↦ -reflectAt L (e₁ (k + 1)) L s) t
    rw [dnwrUpdate_of_neg θ (h k) _ (htr_k t ht)]; dsimp [h, ρ]; ring
  · have hσ : -(0 + 1 / 2 : ℝ) < σ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    dsimp [h, h₀]; rw [pow_zero, one_mul]; exact bromwichOrder7Waveform_pos hσ (half_pos hT)

/-- Non-vacuity of `IsParabolicNNWRSeq`: smooth classical trajectory with `0 < h 0 (T / 2)`. -/
theorem exists_nontrivial_parabolic_nnwr_seq {υ a₁ a₂ τ L T θ : ℝ}
    (hυ : 0 < υ) (hτ : 0 < τ) (hT : 0 < T) :
    ∃ (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ),
      IsParabolicNNWRSeq υ a₁ a₂ τ L T θ h e₁ e₂ φ₁ φ₂ ∧ 0 < h 0 (T / 2) := by
  let σ := parabolicCanonicalAbscissa a₁ a₂; let h₀ := bromwichOrder7Waveform 0 σ
  let E₁ := parabolicCanonicalDirichletLeft υ a₁ a₂ τ L
  have hE₁ : IsParabolicDirichletLeftSol υ a₁ a₂ τ L T h₀ E₁ :=
    isParabolicDirichletLeftSol_canonical hυ hτ
  let ρ : ℝ := 1 - 4 * θ; let h : ℕ → ℝ → ℝ := fun k t ↦ ρ ^ k * h₀ t
  let e₁ : ℕ → ℝ → ℝ → ℝ := fun | 0, _, _ => 0 | m + 1, x, t => ρ ^ m * E₁ x t
  let e₂ : ℕ → ℝ → ℝ → ℝ := fun | 0, _, _ => 0 | m + 1, x, t => reflectAt L (e₁ (m + 1)) x t
  let φ₁ : ℕ → ℝ → ℝ → ℝ := fun | 0, _, _ => 0 | m + 1, x, t => 2 * e₁ (m + 1) x t
  let φ₂ : ℕ → ℝ → ℝ → ℝ := fun | 0, _, _ => 0 | m + 1, x, t => reflectAt L (φ₁ (m + 1)) x t
  refine ⟨h, e₁, e₂, φ₁, φ₂, ?_, ?_⟩
  · rw [isParabolicNNWRSeq_iff]; intro k
    have he₁_k : IsParabolicDirichletLeftSol υ a₁ a₂ τ L T (h k) (e₁ (k + 1)) :=
      isParabolicDirichletLeftSol_const_mul (ρ ^ k) hE₁
    have hφ₁_k := isParabolicNeumannLeftSol_two_mul_jump he₁_k
    refine ⟨he₁_k, isParabolicDirichletRightSol_reflectAt he₁_k, hφ₁_k,
      isParabolicNeumannRightSol_reflectAt hφ₁_k, fun t ht ↦ ?_⟩
    have he₁_unfold := he₁_k; rw [isParabolicDirichletLeftSol_iff] at he₁_unfold
    have htr₁ : φ₁ (k + 1) L t = 2 * h k t := by
      change 2 * e₁ (k + 1) L t = _; rw [he₁_unfold.2.2.2.2.2.2.2.2 t ht]
    have htr₂ : φ₂ (k + 1) L t = 2 * h k t := by
      change reflectAt L (φ₁ (k + 1)) L t = _
      rw [reflectAt_apply, show 2 * L - L = L by ring, htr₁]
    rw [nnwrUpdate_of_two_add_two θ (h k) _ _ htr₁ htr₂]; dsimp [h, ρ]; ring
  · have hσ : -(0 + 1 / 2 : ℝ) < σ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    dsimp [h, h₀]; rw [pow_zero, one_mul]; exact bromwichOrder7Waveform_pos hσ (half_pos hT)

private lemma benchmark_dnwr_T6 {a₁ a₂ τ : ℝ} (L θ : ℝ) (hτ : 0 < τ) :
    ∃ (h : ℕ → ℝ → ℝ) (e₁ e₂ : ℕ → ℝ → ℝ → ℝ),
      IsParabolicDNWRSeq 1 a₁ a₂ τ L 6 θ h e₁ e₂ ∧ 0 < h 0 3 ∧
      (0 < θ → θ < 1 → θ ≠ 1 / 2 → Tendsto (fun k ↦ h k 3) atTop (𝓝 0)) ∧
      (θ = 1 / 2 → (∀ x ≤ L, ∀ t ∈ Ico (-τ) 6, e₁ 2 x t = 0) ∧
        (∀ x ≥ L, ∀ t ∈ Ico (-τ) 6, e₂ 2 x t = 0)) := by
  obtain ⟨h, e₁, e₂, hseq, hpos⟩ := exists_nontrivial_parabolic_dnwr_seq
    (υ := 1) (a₁ := a₁) (a₂ := a₂) (τ := τ) (L := L) (T := 6) (θ := θ) zero_lt_one hτ (by norm_num)
  refine ⟨h, e₁, e₂, hseq, by simpa only [show (6 : ℝ) / 2 = 3 by norm_num] using hpos,
    fun hθ₀ hθ₁ hθ_ne ↦ (parabolic_dnwr_linear_convergence hτ hθ₀ hθ₁ hθ_ne hseq).2.2 3
      (by norm_num), fun hθ ↦ ?_⟩
  obtain ⟨_, he₁, he₂⟩ := parabolic_dnwr_two_iter_convergence hτ hθ hseq
  exact ⟨he₁ 2 le_rfl, he₂ 2 le_rfl⟩
private lemma benchmark_nnwr_T6 {a₁ a₂ τ : ℝ} (L θ : ℝ) (hτ : 0 < τ) :
    ∃ (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ),
      IsParabolicNNWRSeq 1 a₁ a₂ τ L 6 θ h e₁ e₂ φ₁ φ₂ ∧ 0 < h 0 3 ∧
      (0 < θ → θ < 1 / 2 → θ ≠ 1 / 4 → Tendsto (fun k ↦ h k 3) atTop (𝓝 0)) ∧
      (θ = 1 / 4 → (∀ x ≤ L, ∀ t ∈ Ico (-τ) 6, e₁ 2 x t = 0) ∧
        (∀ x ≥ L, ∀ t ∈ Ico (-τ) 6, e₂ 2 x t = 0)) := by
  obtain ⟨h, e₁, e₂, φ₁, φ₂, hseq, hpos⟩ := exists_nontrivial_parabolic_nnwr_seq
    (υ := 1) (a₁ := a₁) (a₂ := a₂) (τ := τ) (L := L) (T := 6) (θ := θ) zero_lt_one hτ (by norm_num)
  refine ⟨h, e₁, e₂, φ₁, φ₂, hseq, by simpa only [show (6 : ℝ) / 2 = 3 by norm_num] using hpos,
    fun hθ₀ hθ₁ hθ_ne ↦ (parabolic_nnwr_linear_convergence hτ hθ₀ hθ₁ hθ_ne hseq).2.2 3
      (by norm_num), fun hθ ↦ ?_⟩
  obtain ⟨_, he₁, he₂, _, _⟩ := parabolic_nnwr_two_iter_convergence hτ hθ hseq
  exact ⟨he₁ 2 le_rfl, he₂ 2 le_rfl⟩

/-- Concrete benchmark instantiation (`υ = 1, a₁ = 1, a₂ = 23/10, τ = 3/2, T = 6`) for DNWR. -/
theorem parabolic_benchmark_case1_dnwr (L θ : ℝ) :
    ∃ (h : ℕ → ℝ → ℝ) (e₁ e₂ : ℕ → ℝ → ℝ → ℝ),
      IsParabolicDNWRSeq 1 1 (23 / 10) (3 / 2) L 6 θ h e₁ e₂ ∧ 0 < h 0 3 ∧
      (0 < θ → θ < 1 → θ ≠ 1 / 2 → Tendsto (fun k ↦ h k 3) atTop (𝓝 0)) ∧
      (θ = 1 / 2 → (∀ x ≤ L, ∀ t ∈ Ico (-(3 / 2 : ℝ)) 6, e₁ 2 x t = 0) ∧
        (∀ x ≥ L, ∀ t ∈ Ico (-(3 / 2 : ℝ)) 6, e₂ 2 x t = 0)) :=
  benchmark_dnwr_T6 L θ (by norm_num)

/-- Concrete benchmark instantiation (`υ = 1, a₁ = 1, a₂ = 23/10, τ = 3/2, T = 6`) for NNWR. -/
theorem parabolic_benchmark_case1_nnwr (L θ : ℝ) :
    ∃ (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ),
      IsParabolicNNWRSeq 1 1 (23 / 10) (3 / 2) L 6 θ h e₁ e₂ φ₁ φ₂ ∧ 0 < h 0 3 ∧
      (0 < θ → θ < 1 / 2 → θ ≠ 1 / 4 → Tendsto (fun k ↦ h k 3) atTop (𝓝 0)) ∧
      (θ = 1 / 4 → (∀ x ≤ L, ∀ t ∈ Ico (-(3 / 2 : ℝ)) 6, e₁ 2 x t = 0) ∧
        (∀ x ≥ L, ∀ t ∈ Ico (-(3 / 2 : ℝ)) 6, e₂ 2 x t = 0)) :=
  benchmark_nnwr_T6 L θ (by norm_num)

/-- Concrete benchmark instantiation (`υ = 1, a₁ = 0, a₂ = 28/1000, τ = 3, T = 6`) for DNWR. -/
theorem parabolic_benchmark_case2_dnwr (L θ : ℝ) :
    ∃ (h : ℕ → ℝ → ℝ) (e₁ e₂ : ℕ → ℝ → ℝ → ℝ),
      IsParabolicDNWRSeq 1 0 (28 / 1000) 3 L 6 θ h e₁ e₂ ∧ 0 < h 0 3 ∧
      (0 < θ → θ < 1 → θ ≠ 1 / 2 → Tendsto (fun k ↦ h k 3) atTop (𝓝 0)) ∧
      (θ = 1 / 2 → (∀ x ≤ L, ∀ t ∈ Ico (-3 : ℝ) 6, e₁ 2 x t = 0) ∧
        (∀ x ≥ L, ∀ t ∈ Ico (-3 : ℝ) 6, e₂ 2 x t = 0)) :=
  benchmark_dnwr_T6 L θ (by norm_num)

/-- Concrete benchmark instantiation (`υ = 1, a₁ = 0, a₂ = 28/1000, τ = 3, T = 6`) for NNWR. -/
theorem parabolic_benchmark_case2_nnwr (L θ : ℝ) :
    ∃ (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ),
      IsParabolicNNWRSeq 1 0 (28 / 1000) 3 L 6 θ h e₁ e₂ φ₁ φ₂ ∧ 0 < h 0 3 ∧
      (0 < θ → θ < 1 / 2 → θ ≠ 1 / 4 → Tendsto (fun k ↦ h k 3) atTop (𝓝 0)) ∧
      (θ = 1 / 4 → (∀ x ≤ L, ∀ t ∈ Ico (-3 : ℝ) 6, e₁ 2 x t = 0) ∧
        (∀ x ≥ L, ∀ t ∈ Ico (-3 : ℝ) 6, e₂ 2 x t = 0)) :=
  benchmark_nnwr_T6 L θ (by norm_num)

/-! ### 5. Literal Printed Unoriented NNWR Sign: Stationary Trace and Counterexample -/

/-- Under the literal unoriented Neumann boundary sign (`IsParabolicNNWRLiteralSeq`), odd
reflection forces `φ₂ (k + 1) L t = -φ₁ (k + 1) L t`, so `h k t = h 0 t` for all `k` and `θ`. -/
theorem parabolic_nnwr_literal_stationary {υ a₁ a₂ τ L T θ : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ} (hτ : 0 < τ)
    (hseq : IsParabolicNNWRLiteralSeq υ a₁ a₂ τ L T θ h e₁ e₂ φ₁ φ₂) :
    ∀ k : ℕ, ∀ t ∈ Ioo 0 T, h k t = h 0 t := by
  rw [isParabolicNNWRLiteralSeq_iff] at hseq
  have hstep : ∀ k : ℕ, ∀ t ∈ Ioo 0 T, h (k + 1) t = 1 * h k t := by
    intro k t ht; obtain ⟨_, _, hφ₁, hφ₂, hupd⟩ := hseq k
    have hφ₂_eq := parabolic_neumann_right_unique hτ hφ₂
      (isParabolicNeumannRightSol_neg_reflectAt hφ₁)
    have hcancel : φ₂ (k + 1) L t = -φ₁ (k + 1) L t := by
      simpa [reflectAt_apply, show 2 * L - L = L by ring] using
        hφ₂_eq L le_rfl t ⟨by linarith [ht.1], ht.2⟩
    rw [hupd t ht, nnwrUpdate_of_neg_cancel θ (h k) _ _ hcancel, one_mul]
  exact fun k t ht ↦ by simpa using iter_eq_pow_mul hstep k t ht

/-- General non-convergence under the literal unoriented NNWR boundary sign (`0 < υ, τ, T`). -/
theorem exists_parabolic_nnwr_literal_not_convergent {υ a₁ a₂ τ L T : ℝ} (θ : ℝ)
    (hυ : 0 < υ) (hτ : 0 < τ) (hT : 0 < T) :
    ∃ (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ),
      IsParabolicNNWRLiteralSeq υ a₁ a₂ τ L T θ h e₁ e₂ φ₁ φ₂ ∧ 0 < h 0 (T / 2) ∧
      (∀ k : ℕ, h k (T / 2) = h 0 (T / 2)) ∧ ¬ Tendsto (fun k ↦ h k (T / 2)) atTop (𝓝 0) := by
  let σ := parabolicCanonicalAbscissa a₁ a₂; let h₀ := bromwichOrder7Waveform 0 σ
  let E₁ := parabolicCanonicalDirichletLeft υ a₁ a₂ τ L
  have hE₁ : IsParabolicDirichletLeftSol υ a₁ a₂ τ L T h₀ E₁ :=
    isParabolicDirichletLeftSol_canonical hυ hτ
  let h : ℕ → ℝ → ℝ := fun _ t ↦ h₀ t
  let e₁ : ℕ → ℝ → ℝ → ℝ := fun | 0, _, _ => 0 | _ + 1, x, t => E₁ x t
  let e₂ : ℕ → ℝ → ℝ → ℝ := fun | 0, _, _ => 0 | _ + 1, x, t => reflectAt L E₁ x t
  let φ₁ : ℕ → ℝ → ℝ → ℝ := fun | 0, _, _ => 0 | _ + 1, x, t => 2 * E₁ x t
  let φ₂ : ℕ → ℝ → ℝ → ℝ := fun | 0, _, _ => 0 | m + 1, x, t => -reflectAt L (φ₁ (m + 1)) x t
  have hφ₁_sol := isParabolicNeumannLeftSol_two_mul_jump hE₁
  have hseq : IsParabolicNNWRLiteralSeq υ a₁ a₂ τ L T θ h e₁ e₂ φ₁ φ₂ := by
    rw [isParabolicNNWRLiteralSeq_iff]; intro k
    refine ⟨hE₁, isParabolicDirichletRightSol_reflectAt hE₁, hφ₁_sol,
      isParabolicNeumannRightSol_neg_reflectAt hφ₁_sol, fun t _ ↦ ?_⟩
    have hcancel : φ₂ (k + 1) L t = -φ₁ (k + 1) L t := by
      change -reflectAt L (φ₁ (k + 1)) L t = -φ₁ (k + 1) L t
      rw [reflectAt_apply, show 2 * L - L = L by ring]
    exact (nnwrUpdate_of_neg_cancel θ (h k) _ _ hcancel).symm
  have hσ : -(0 + 1 / 2 : ℝ) < σ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hmid_mem : T / 2 ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  have hmid_pos : 0 < h₀ (T / 2) := bromwichOrder7Waveform_pos hσ (half_pos hT)
  have hstat : ∀ k : ℕ, h k (T / 2) = h 0 (T / 2) :=
    fun k ↦ parabolic_nnwr_literal_stationary hτ hseq k (T / 2) hmid_mem
  refine ⟨h, e₁, e₂, φ₁, φ₂, hseq, hmid_pos, hstat, fun htend ↦ ?_⟩
  linarith [tendsto_nhds_unique htend (tendsto_const_nhds.congr fun k ↦ (hstat k).symm)]

/-- Concrete non-convergent counterexample on benchmark parameters `υ = 1, a₁ = 1, a₂ = 23/10,
τ = 3/2, L = 0, T = 6` for every relaxation parameter `θ` under `IsParabolicNNWRLiteralSeq`. -/
theorem parabolic_nnwr_literal_not_convergent (θ : ℝ) :
    ∃ (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ),
      IsParabolicNNWRLiteralSeq 1 1 (23 / 10) (3 / 2) 0 6 θ h e₁ e₂ φ₁ φ₂ ∧ 0 < h 0 3 ∧
      (∀ k : ℕ, h k 3 = h 0 3) ∧ ¬ Tendsto (fun k ↦ h k 3) atTop (𝓝 0) := by
  obtain ⟨h, e₁, e₂, φ₁, φ₂, hseq, hpos, hstat, hnot⟩ :=
    exists_parabolic_nnwr_literal_not_convergent (υ := 1) (a₁ := 1) (a₂ := 23 / 10)
      (τ := 3 / 2) (L := 0) (T := 6) θ zero_lt_one (by norm_num) (by norm_num)
  have hhalf : (6 : ℝ) / 2 = 3 := by norm_num
  rw [hhalf] at hpos hstat hnot
  exact ⟨h, e₁, e₂, φ₁, φ₂, hseq, hpos, hstat, hnot⟩

end Papers.arxiv_2408_11171
