module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.BirkhoffAsymptotics

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Birkhoff Sector Fundamental Systems of Solutions on `[0, b]` and `[b, T]`

This module proves continuous and holomorphic spectral dependence of `birkhoffBaseY` and
`birkhoffBaseY'`, constructs two-element Birkhoff fundamental systems of solutions on both
half-planes and all four spectral sectors $S_1, \dots, S_4$, proves their Cramer representation
theorem for Carathéodory ODE solutions, and exports the canonical sector FSS
$\{e_k(x, \rho)\}_{k=1,2}$ on $[0, b]$ and $\{E_k(x, \rho)\}_{k=1,2}$ on $[b, T]$, following
V. A. Yurko, *"Global Solution of the Inverse Spectral Problem for Differential Operators on a
Finite Interval with Complex Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* `continuousOn_birkhoffFactorUMap`, `continuousOn_birkhoffBaseY_prod`,
  `continuousOn_birkhoffBaseY'_prod`: joint continuity on `birkhoffUpperDomain ×ˢ Icc c d`.
* `differentiableOn_birkhoffFactorU`, `differentiableOn_birkhoffBaseY`,
  `differentiableOn_birkhoffBaseY'`: holomorphicity in `ρ` on `birkhoffUpperOpenDomain`.
* `birkhoffPairY`, `birkhoffPairY'`, `birkhoffPairY_isIntervalODESol`,
  `birkhoffPairY_asymptotics`, `wronskian_birkhoffPairY_ne_zero`,
  `intervalODESol_eq_linear_comb_of_wronskian_ne_zero`: half-plane Birkhoff pair and Cramer FSS
  expansion.
* `sectorRhoMin`, `sectorELeft`, `sectorEDerivLeft`, `sectorERight`, `sectorEDerivRight`:
  the sector FSS $\{e_k\}$ on $[0, b]$ and $\{E_k\}$ on $[b, T]$ on $\overline{S_j}$.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 147–162: Birkhoff-type
  fundamental systems $\{e_k(x, \rho)\}$ on $[0, b]$ and $\{E_k(x, \rho)\}$ on $[b, T]$,
  regularity on $S_j \cap \{|\rho| > \rho^*\}$, continuity on
  $\overline{S_j} \cap \{|\rho| \ge \rho^*\}$, and uniform $[1] = 1 + O(1/\rho)$ asymptotics.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Interval NNReal

namespace Papers.arxiv_2402_05697

/-! ### Part 1: Joint Continuity of `birkhoffFactorU`, `birkhoffBaseY`, and `birkhoffBaseY'` -/

private lemma norm_cexp_two_I_mul_le_one' {a ρ : ℂ} {t x : ℝ}
    (him : 0 ≤ (ρ * a).im) (htx : x ≤ t) :
    ‖Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have hre : (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)).re =
      -2 * (ρ * a).im * (t - x) := by
    have h1 : 2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ) =
        2 * (Complex.I * (ρ * a)) * ((t - x : ℝ) : ℂ) := by ring
    rw [h1]
    simp [Complex.mul_re]
    ring
  rw [hre]
  have hsub : 0 ≤ t - x := sub_nonneg.mpr htx
  nlinarith

private lemma re_two_I_mul_mul_nonpos {a ρ : ℂ} {u : ℝ}
    (him : 0 ≤ (ρ * a).im) (hu : 0 ≤ u) :
    (2 * Complex.I * ρ * a * (u : ℂ)).re ≤ 0 := by
  have hre : (2 * Complex.I * ρ * a * (u : ℂ)).re = -2 * (ρ * a).im * u := by
    have h1 : 2 * Complex.I * ρ * a * (u : ℂ) = 2 * (Complex.I * (ρ * a)) * (u : ℂ) := by ring
    rw [h1]
    simp [Complex.mul_re]
    ring
  rw [hre]
  nlinarith

private lemma birkhoffFactorU_eq_map {q : ℝ → ℂ} {a : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) {ρ : ℂ}
    (hρ : ρ ∈ birkhoffUpperDomain q a c d) (t : ℝ) :
    birkhoffFactorU q a c d ρ t = birkhoffFactorUMap q a hcd hq ρ (Set.projIcc c d hcd t) := by
  have hall : c ≤ d ∧ IntervalIntegrable q volume c d ∧ a ≠ 0 ∧
      ρ ∈ birkhoffUpperDomain q a c d := ⟨hcd, hq, ha, hρ⟩
  change @dite _ (c ≤ d ∧ IntervalIntegrable q volume c d ∧ a ≠ 0 ∧
      ρ ∈ birkhoffUpperDomain q a c d) (Classical.propDecidable _) _ _ = _
  exact dite_eq_left hall

private lemma birkhoffFactorU_eq_map_mem {q : ℝ → ℂ} {a : ℂ} {c d x : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) {ρ : ℂ}
    (hρ : ρ ∈ birkhoffUpperDomain q a c d) (hx : x ∈ Icc c d) :
    birkhoffFactorU q a c d ρ x = birkhoffFactorUMap q a hcd hq ρ ⟨x, hx⟩ := by
  rw [birkhoffFactorU_eq_map hcd hq ha hρ x, Set.projIcc_of_mem hcd hx]

private lemma intervalIntegrable_split_cx_xd {q : ℝ → ℂ} {c d x : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (hx : x ∈ Icc c d) :
    IntervalIntegrable q volume c x ∧ IntervalIntegrable q volume x d :=
  ⟨hq.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le hcd]; exact Icc_subset_Icc le_rfl hx.2),
   hq.mono_set (by rw [uIcc_of_le hx.2, uIcc_of_le hcd]; exact Icc_subset_Icc hx.1 le_rfl)⟩

private lemma dist_birkhoffFactorUMap_le {q : ℝ → ℂ} {a : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0)
    {ρ ρ₀ : ℂ} (hρ : ρ ∈ birkhoffUpperDomain q a c d)
    (hρ₀ : ρ₀ ∈ birkhoffUpperDomain q a c d) :
    dist (birkhoffFactorUMap q a hcd hq ρ) (birkhoffFactorUMap q a hcd hq ρ₀) ≤
      ((16 / 9 : ℝ) * (∫ t in c..d, ‖q t‖) *
        (1 / (2 * ‖a‖) + (d - c))) * ‖ρ - ρ₀‖ := by
  have : Nonempty (Icc c d) := ⟨⟨c, left_mem_Icc.mpr hcd⟩⟩
  obtain ⟨hρ_ne, hfac_ne, hq_bound⟩ := birkhoff_param_bounds hcd ha hρ
  obtain ⟨hρ₀_ne, hfac₀_ne, _⟩ := birkhoff_param_bounds hcd ha hρ₀
  have hρ_ge1 : 1 ≤ ‖ρ‖ := (birkhoffRhoMin_ge_one q a hcd).trans hρ.2
  have hρ₀_ge1 : 1 ≤ ‖ρ₀‖ := (birkhoffRhoMin_ge_one q a hcd).trans hρ₀.2
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hq_int_nonneg : 0 ≤ ∫ t in c..d, ‖q t‖ :=
    intervalIntegral.integral_nonneg hcd fun _ _ ↦ norm_nonneg _
  have hdc : 0 ≤ d - c := sub_nonneg.mpr hcd
  set uMap := birkhoffFactorUMap q a hcd hq ρ
  set u₀Map := birkhoffFactorUMap q a hcd hq ρ₀
  set D : ℝ := dist uMap u₀Map
  have hD_nonneg : 0 ≤ D := dist_nonneg
  have hu_cont : Continuous (birkhoffFactorU q a c d ρ) := birkhoffFactorU_continuous q a c d ρ
  have hu₀_cont : Continuous (birkhoffFactorU q a c d ρ₀) :=
    birkhoffFactorU_continuous q a c d ρ₀
  have hpt : ∀ x : Icc c d, ‖uMap x - u₀Map x‖ ≤
      (4 / 3 : ℝ) * (∫ t in c..d, ‖q t‖) *
        ((1 / (2 * ‖a‖) + (d - c)) * ‖ρ - ρ₀‖) + (1 / 4) * D := by
    intro ⟨x, hx⟩
    have hu_eq : uMap ⟨x, hx⟩ = birkhoffFactorU q a c d ρ x :=
      (birkhoffFactorU_eq_map_mem hcd hq ha hρ hx).symm
    have hu₀_eq : u₀Map ⟨x, hx⟩ = birkhoffFactorU q a c d ρ₀ x :=
      (birkhoffFactorU_eq_map_mem hcd hq ha hρ₀ hx).symm
    rw [hu_eq, hu₀_eq, birkhoffFactorU_eq hcd hq ha hρ hx,
      birkhoffFactorU_eq hcd hq ha hρ₀ hx]
    have hsub_cx : Icc c x ⊆ Icc c d := Icc_subset_Icc le_rfl hx.2
    have hsub_xd : Icc x d ⊆ Icc c d := Icc_subset_Icc hx.1 le_rfl
    obtain ⟨hq_cx, hq_xd⟩ := intervalIntegrable_split_cx_xd hcd hq hx
    have hexp_cont (w : ℂ) : Continuous
        (fun t : ℝ ↦ Complex.exp (2 * Complex.I * w * a * ((t - x : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
    let u := birkhoffFactorU q a c d ρ
    let u₀ := birkhoffFactorU q a c d ρ₀
    let I_ρ := (∫ t in c..x, q t * u t) +
      ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t * u t
    let I_ρ₀ := (∫ t in c..x, q t * u₀ t) +
      ∫ t in x..d, Complex.exp (2 * Complex.I * ρ₀ * a * ((t - x : ℝ) : ℂ)) * q t * u₀ t
    let α := (2 * Complex.I * ρ * a)⁻¹
    let α₀ := (2 * Complex.I * ρ₀ * a)⁻¹
    have hsplit : (1 + α * I_ρ) - (1 + α₀ * I_ρ₀) =
        (α - α₀) * I_ρ₀ + α * (I_ρ - I_ρ₀) := by ring
    have hI₀_le : ‖I_ρ₀‖ ≤ (4 / 3 : ℝ) * ∫ t in c..d, ‖q t‖ := by
      have h1 : ‖∫ t in c..x, q t * u₀ t‖ ≤ (4 / 3 : ℝ) * ∫ t in c..x, ‖q t‖ := by
        calc ‖∫ t in c..x, q t * u₀ t‖
          ≤ ∫ t in c..x, ‖q t * u₀ t‖ := intervalIntegral.norm_integral_le_integral_norm hx.1
          _ ≤ ∫ t in c..x, (4 / 3 : ℝ) * ‖q t‖ :=
              intervalIntegral.integral_mono_on hx.1
                (hq_cx.mul_continuousOn hu₀_cont.continuousOn).norm (hq_cx.norm.const_mul _)
                fun t ht ↦ by
                  rw [norm_mul, mul_comm]
                  exact mul_le_mul_of_nonneg_right
                    (norm_birkhoffFactorU_sub_one_le hcd hq ha hρ₀ (hsub_cx ht)).2
                    (norm_nonneg _)
          _ = (4 / 3 : ℝ) * ∫ t in c..x, ‖q t‖ := intervalIntegral.integral_const_mul _ _
      have h2 : ‖∫ t in x..d, Complex.exp (2 * Complex.I * ρ₀ * a * ((t - x : ℝ) : ℂ)) *
          q t * u₀ t‖ ≤ (4 / 3 : ℝ) * ∫ t in x..d, ‖q t‖ := by
        calc ‖∫ t in x..d, Complex.exp (2 * Complex.I * ρ₀ * a * ((t - x : ℝ) : ℂ)) *
            q t * u₀ t‖
          ≤ ∫ t in x..d, ‖Complex.exp (2 * Complex.I * ρ₀ * a * ((t - x : ℝ) : ℂ)) *
              q t * u₀ t‖ := intervalIntegral.norm_integral_le_integral_norm hx.2
          _ ≤ ∫ t in x..d, (4 / 3 : ℝ) * ‖q t‖ :=
              intervalIntegral.integral_mono_on hx.2
                ((hq_xd.continuousOn_mul (hexp_cont ρ₀).continuousOn).mul_continuousOn
                  hu₀_cont.continuousOn).norm
                (hq_xd.norm.const_mul _) fun t ht ↦ by
                  rw [norm_mul, norm_mul]
                  have he := norm_cexp_two_I_mul_le_one' hρ₀.1 ht.1
                  have hu := (norm_birkhoffFactorU_sub_one_le hcd hq ha hρ₀ (hsub_xd ht)).2
                  calc ‖Complex.exp (2 * Complex.I * ρ₀ * a * ((t - x : ℝ) : ℂ))‖ * ‖q t‖ *
                      ‖u₀ t‖
                    ≤ 1 * ‖q t‖ * (4 / 3 : ℝ) := by gcongr
                    _ = (4 / 3 : ℝ) * ‖q t‖ := by ring
          _ = (4 / 3 : ℝ) * ∫ t in x..d, ‖q t‖ := intervalIntegral.integral_const_mul _ _
      have hadj := intervalIntegral.integral_add_adjacent_intervals hq_cx.norm hq_xd.norm
      calc ‖I_ρ₀‖ ≤ ‖∫ t in c..x, q t * u₀ t‖ +
          ‖∫ t in x..d, Complex.exp (2 * Complex.I * ρ₀ * a * ((t - x : ℝ) : ℂ)) * q t * u₀ t‖ :=
          norm_add_le _ _
        _ ≤ (4 / 3 : ℝ) * (∫ t in c..x, ‖q t‖) + (4 / 3 : ℝ) * (∫ t in x..d, ‖q t‖) :=
          add_le_add h1 h2
        _ = (4 / 3 : ℝ) * ∫ t in c..d, ‖q t‖ := by rw [← mul_add, hadj]
    have hα_diff : ‖α - α₀‖ ≤ (1 / (2 * ‖a‖)) * ‖ρ - ρ₀‖ := by
      have heq : α - α₀ = (ρ₀ - ρ) * (2 * Complex.I * a * ρ * ρ₀)⁻¹ := by
        dsimp only [α, α₀]
        field_simp [hfac_ne, hfac₀_ne, hρ_ne, hρ₀_ne, ha]
      rw [heq, norm_mul, norm_inv, norm_sub_rev]
      have hden : ‖2 * Complex.I * a * ρ * ρ₀‖ = 2 * ‖a‖ * (‖ρ‖ * ‖ρ₀‖) := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
        ring
      rw [hden]
      have h1 : 1 ≤ ‖ρ‖ * ‖ρ₀‖ := one_le_mul_of_one_le_of_one_le hρ_ge1 hρ₀_ge1
      have h2a_le : 2 * ‖a‖ ≤ 2 * ‖a‖ * (‖ρ‖ * ‖ρ₀‖) := by nlinarith
      have hinv_le : (2 * ‖a‖ * (‖ρ‖ * ‖ρ₀‖))⁻¹ ≤ (2 * ‖a‖)⁻¹ :=
        inv_anti₀ (by positivity) h2a_le
      rw [one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
    have hIdiff_eq : I_ρ - I_ρ₀ =
        ((∫ t in c..x, q t * (u t - u₀ t)) +
          ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
            (u t - u₀ t)) +
        ∫ t in x..d, (Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) -
          Complex.exp (2 * Complex.I * ρ₀ * a * ((t - x : ℝ) : ℂ))) * q t * u₀ t := by
      have h1 : (∫ t in c..x, q t * u t) - ∫ t in c..x, q t * u₀ t =
          ∫ t in c..x, q t * (u t - u₀ t) := by
        rw [← intervalIntegral.integral_sub (hq_cx.mul_continuousOn hu_cont.continuousOn)
          (hq_cx.mul_continuousOn hu₀_cont.continuousOn)]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      have hint_ρ : IntervalIntegrable
          (fun t ↦ Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t * u t)
          volume x d :=
        (hq_xd.continuousOn_mul (hexp_cont ρ).continuousOn).mul_continuousOn hu_cont.continuousOn
      have hint_ρ₀ : IntervalIntegrable
          (fun t ↦ Complex.exp (2 * Complex.I * ρ₀ * a * ((t - x : ℝ) : ℂ)) * q t * u₀ t)
          volume x d :=
        (hq_xd.continuousOn_mul (hexp_cont ρ₀).continuousOn).mul_continuousOn hu₀_cont.continuousOn
      have hint_mid : IntervalIntegrable
          (fun t ↦ Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t * u₀ t)
          volume x d :=
        (hq_xd.continuousOn_mul (hexp_cont ρ).continuousOn).mul_continuousOn hu₀_cont.continuousOn
      have h2a : (∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) *
            q t * u t) -
          (∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) *
            q t * u₀ t) =
          ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) *
            q t * (u t - u₀ t) := by
        rw [← intervalIntegral.integral_sub hint_ρ hint_mid]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      have h2b : (∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) *
            q t * u₀ t) -
          (∫ t in x..d, Complex.exp (2 * Complex.I * ρ₀ * a * ((t - x : ℝ) : ℂ)) *
            q t * u₀ t) =
          ∫ t in x..d, (Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) -
            Complex.exp (2 * Complex.I * ρ₀ * a * ((t - x : ℝ) : ℂ))) * q t * u₀ t := by
        rw [← intervalIntegral.integral_sub hint_mid hint_ρ₀]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      dsimp only [I_ρ, I_ρ₀]
      linear_combination h1 + h2a + h2b
    have hu_diff_le : ∀ t ∈ Icc c d, ‖u t - u₀ t‖ ≤ D := by
      intro t ht
      have he₁ : u t = uMap ⟨t, ht⟩ := birkhoffFactorU_eq_map_mem hcd hq ha hρ ht
      have he₀ : u₀ t = u₀Map ⟨t, ht⟩ := birkhoffFactorU_eq_map_mem hcd hq ha hρ₀ ht
      rw [he₁, he₀, ← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist (⟨t, ht⟩ : Icc c d)
    have hT1 : ‖(∫ t in c..x, q t * (u t - u₀ t)) +
        ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
          (u t - u₀ t)‖ ≤ (∫ t in c..d, ‖q t‖) * D := by
      have ha_le : ‖∫ t in c..x, q t * (u t - u₀ t)‖ ≤ (∫ t in c..x, ‖q t‖) * D := by
        calc ‖∫ t in c..x, q t * (u t - u₀ t)‖
          ≤ ∫ t in c..x, ‖q t * (u t - u₀ t)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx.1
          _ ≤ ∫ t in c..x, ‖q t‖ * D :=
              intervalIntegral.integral_mono_on hx.1
                (hq_cx.mul_continuousOn (hu_cont.sub hu₀_cont).continuousOn).norm
                (hq_cx.norm.mul_const D) fun t ht ↦ by
                  rw [norm_mul]
                  exact mul_le_mul_of_nonneg_left (hu_diff_le t (hsub_cx ht)) (norm_nonneg _)
          _ = (∫ t in c..x, ‖q t‖) * D := intervalIntegral.integral_mul_const _ _
      have hb_le : ‖∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) *
          q t * (u t - u₀ t)‖ ≤ (∫ t in x..d, ‖q t‖) * D := by
        calc ‖∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) *
            q t * (u t - u₀ t)‖
          ≤ ∫ t in x..d, ‖Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) *
              q t * (u t - u₀ t)‖ := intervalIntegral.norm_integral_le_integral_norm hx.2
          _ ≤ ∫ t in x..d, ‖q t‖ * D :=
              intervalIntegral.integral_mono_on hx.2
                ((hq_xd.continuousOn_mul (hexp_cont ρ).continuousOn).mul_continuousOn
                  (hu_cont.sub hu₀_cont).continuousOn).norm
                (hq_xd.norm.mul_const D) fun t ht ↦ by
                  rw [norm_mul, norm_mul]
                  have he := norm_cexp_two_I_mul_le_one' hρ.1 ht.1
                  have hd := hu_diff_le t (hsub_xd ht)
                  calc ‖Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ))‖ * ‖q t‖ *
                      ‖u t - u₀ t‖
                    ≤ 1 * ‖q t‖ * D := by gcongr
                    _ = ‖q t‖ * D := by rw [one_mul]
          _ = (∫ t in x..d, ‖q t‖) * D := intervalIntegral.integral_mul_const _ _
      have hadj := intervalIntegral.integral_add_adjacent_intervals hq_cx.norm hq_xd.norm
      calc _ ≤ ‖∫ t in c..x, q t * (u t - u₀ t)‖ +
          ‖∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
            (u t - u₀ t)‖ := norm_add_le _ _
        _ ≤ (∫ t in c..x, ‖q t‖) * D + (∫ t in x..d, ‖q t‖) * D := add_le_add ha_le hb_le
        _ = (∫ t in c..d, ‖q t‖) * D := by rw [← add_mul, hadj]
    have hT2 : ‖∫ t in x..d, (Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) -
        Complex.exp (2 * Complex.I * ρ₀ * a * ((t - x : ℝ) : ℂ))) * q t * u₀ t‖ ≤
        (2 * ‖a‖ * (d - c) * ‖ρ - ρ₀‖ * (4 / 3 : ℝ)) * ∫ t in c..d, ‖q t‖ := by
      have hint_d : IntervalIntegrable
          (fun t ↦ (Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) -
            Complex.exp (2 * Complex.I * ρ₀ * a * ((t - x : ℝ) : ℂ))) * q t * u₀ t) volume x d :=
        (hq_xd.continuousOn_mul ((hexp_cont ρ).sub (hexp_cont ρ₀)).continuousOn).mul_continuousOn
          hu₀_cont.continuousOn
      have h_sub_le : ∫ t in x..d, ‖q t‖ ≤ ∫ t in c..d, ‖q t‖ := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals hq_cx.norm hq_xd.norm
        have h0 : 0 ≤ ∫ t in c..x, ‖q t‖ :=
          intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ norm_nonneg _
        linarith
      have h_pt_bound : ∀ t ∈ Icc x d,
          ‖(Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) -
            Complex.exp (2 * Complex.I * ρ₀ * a * ((t - x : ℝ) : ℂ))) * q t * u₀ t‖ ≤
            (2 * ‖a‖ * (d - c) * ‖ρ - ρ₀‖ * (4 / 3 : ℝ)) * ‖q t‖ := by
        intro t ht
        rw [norm_mul, norm_mul]
        have htx : 0 ≤ t - x := sub_nonneg.mpr ht.1
        have he_lip := norm_cexp_sub_cexp_le_of_re_nonpos
          (re_two_I_mul_mul_nonpos hρ.1 htx) (re_two_I_mul_mul_nonpos hρ₀.1 htx)
        have hdiff_z : ‖2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ) -
            2 * Complex.I * ρ₀ * a * ((t - x : ℝ) : ℂ)‖ ≤ 2 * ‖a‖ * (d - c) * ‖ρ - ρ₀‖ := by
          have hfac : 2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ) -
              2 * Complex.I * ρ₀ * a * ((t - x : ℝ) : ℂ) =
              2 * Complex.I * a * ((t - x : ℝ) : ℂ) * (ρ - ρ₀) := by ring
          rw [hfac, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
            mul_one, Complex.norm_real, Real.norm_of_nonneg htx]
          have htx_le : t - x ≤ d - c := by linarith [ht.2, hx.1]
          gcongr
        have hu₀_le := (norm_birkhoffFactorU_sub_one_le hcd hq ha hρ₀ (hsub_xd ht)).2
        have h_m1 : ‖Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) -
            Complex.exp (2 * Complex.I * ρ₀ * a * ((t - x : ℝ) : ℂ))‖ * ‖q t‖ ≤
            (2 * ‖a‖ * (d - c) * ‖ρ - ρ₀‖) * ‖q t‖ :=
          mul_le_mul_of_nonneg_right (he_lip.trans hdiff_z) (norm_nonneg _)
        have h_m2 : ‖Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) -
            Complex.exp (2 * Complex.I * ρ₀ * a * ((t - x : ℝ) : ℂ))‖ * ‖q t‖ * ‖u₀ t‖ ≤
            (2 * ‖a‖ * (d - c) * ‖ρ - ρ₀‖) * ‖q t‖ * (4 / 3 : ℝ) :=
          mul_le_mul h_m1 hu₀_le (norm_nonneg _) (by positivity)
        linarith
      calc ‖∫ t in x..d, (Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) -
          Complex.exp (2 * Complex.I * ρ₀ * a * ((t - x : ℝ) : ℂ))) * q t * u₀ t‖
        ≤ ∫ t in x..d, ‖(Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) -
            Complex.exp (2 * Complex.I * ρ₀ * a * ((t - x : ℝ) : ℂ))) * q t * u₀ t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hx.2
        _ ≤ ∫ t in x..d, (2 * ‖a‖ * (d - c) * ‖ρ - ρ₀‖ * (4 / 3 : ℝ)) * ‖q t‖ :=
            intervalIntegral.integral_mono_on hx.2 hint_d.norm (hq_xd.norm.const_mul _) h_pt_bound
        _ = (2 * ‖a‖ * (d - c) * ‖ρ - ρ₀‖ * (4 / 3 : ℝ)) * ∫ t in x..d, ‖q t‖ :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (2 * ‖a‖ * (d - c) * ‖ρ - ρ₀‖ * (4 / 3 : ℝ)) * ∫ t in c..d, ‖q t‖ := by gcongr
    have hα_norm : ‖α‖ ≤ (2 * ‖a‖)⁻¹ := by
      dsimp only [α]
      rw [norm_inv, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      have h2a_le : 2 * ‖a‖ ≤ 2 * ‖ρ‖ * ‖a‖ := by nlinarith
      exact inv_anti₀ (by positivity) h2a_le
    have hterm1 : ‖(α - α₀) * I_ρ₀‖ ≤
        (1 / (2 * ‖a‖) * ‖ρ - ρ₀‖) * ((4 / 3 : ℝ) * ∫ t in c..d, ‖q t‖) := by
      rw [norm_mul]
      exact mul_le_mul hα_diff hI₀_le (norm_nonneg _) (by positivity)
    have hterm2a : ‖α‖ * ((∫ t in c..d, ‖q t‖) * D) ≤ (1 / 4 : ℝ) * D := by
      have hfac_eq : ‖α‖ = ‖2 * Complex.I * ρ * a‖⁻¹ := by rw [norm_inv]
      calc ‖α‖ * ((∫ t in c..d, ‖q t‖) * D)
        = ((∫ t in c..d, ‖q t‖) / ‖2 * Complex.I * ρ * a‖) * D := by
            rw [hfac_eq, div_eq_mul_inv]; ring
        _ ≤ (1 / 4 : ℝ) * D := mul_le_mul_of_nonneg_right hq_bound hD_nonneg
    have hterm2b : ‖α‖ * ((2 * ‖a‖ * (d - c) * ‖ρ - ρ₀‖ * (4 / 3 : ℝ)) * ∫ t in c..d, ‖q t‖) ≤
        ((4 / 3 : ℝ) * (∫ t in c..d, ‖q t‖) * (d - c) * ‖ρ - ρ₀‖) := by
      have hle : ‖α‖ * ((2 * ‖a‖ * (d - c) * ‖ρ - ρ₀‖ * (4 / 3 : ℝ)) * ∫ t in c..d, ‖q t‖) ≤
          (2 * ‖a‖)⁻¹ * ((2 * ‖a‖ * (d - c) * ‖ρ - ρ₀‖ * (4 / 3 : ℝ)) * ∫ t in c..d, ‖q t‖) :=
        mul_le_mul_of_nonneg_right hα_norm (by positivity)
      have heq : (2 * ‖a‖)⁻¹ * ((2 * ‖a‖ * (d - c) * ‖ρ - ρ₀‖ * (4 / 3 : ℝ)) *
          ∫ t in c..d, ‖q t‖) =
          (4 / 3 : ℝ) * (∫ t in c..d, ‖q t‖) * (d - c) * ‖ρ - ρ₀‖ := by
        field_simp [ha_pos.ne']
      linarith
    have hterm2 : ‖α * (I_ρ - I_ρ₀)‖ ≤
        (1 / 4 : ℝ) * D + (4 / 3 : ℝ) * (∫ t in c..d, ‖q t‖) * (d - c) * ‖ρ - ρ₀‖ := by
      have hI_tri : ‖I_ρ - I_ρ₀‖ ≤
          ‖(∫ t in c..x, q t * (u t - u₀ t)) +
            ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
              (u t - u₀ t)‖ +
          ‖∫ t in x..d, (Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) -
            Complex.exp (2 * Complex.I * ρ₀ * a * ((t - x : ℝ) : ℂ))) * q t * u₀ t‖ := by
        rw [hIdiff_eq]; exact norm_add_le _ _
      have hsum := add_le_add hT1 hT2
      calc ‖α * (I_ρ - I_ρ₀)‖
        = ‖α‖ * ‖I_ρ - I_ρ₀‖ := norm_mul _ _
        _ ≤ ‖α‖ * ((∫ t in c..d, ‖q t‖) * D +
            (2 * ‖a‖ * (d - c) * ‖ρ - ρ₀‖ * (4 / 3 : ℝ)) * ∫ t in c..d, ‖q t‖) :=
            mul_le_mul_of_nonneg_left (hI_tri.trans hsum) (norm_nonneg α)
        _ = ‖α‖ * ((∫ t in c..d, ‖q t‖) * D) +
            ‖α‖ * ((2 * ‖a‖ * (d - c) * ‖ρ - ρ₀‖ * (4 / 3 : ℝ)) * ∫ t in c..d, ‖q t‖) := by ring
        _ ≤ (1 / 4 : ℝ) * D + (4 / 3 : ℝ) * (∫ t in c..d, ‖q t‖) * (d - c) * ‖ρ - ρ₀‖ :=
            add_le_add hterm2a hterm2b
    have htri := norm_add_le ((α - α₀) * I_ρ₀) (α * (I_ρ - I_ρ₀))
    have halg : (1 / (2 * ‖a‖) * ‖ρ - ρ₀‖) * ((4 / 3 : ℝ) * ∫ t in c..d, ‖q t‖) +
        ((1 / 4 : ℝ) * D + (4 / 3 : ℝ) * (∫ t in c..d, ‖q t‖) * (d - c) * ‖ρ - ρ₀‖) =
        (4 / 3 : ℝ) * (∫ t in c..d, ‖q t‖) *
          ((1 / (2 * ‖a‖) + (d - c)) * ‖ρ - ρ₀‖) + (1 / 4) * D := by ring
    rw [hsplit]
    linarith [hterm1, hterm2, htri, halg]
  have hD_le : D ≤
      (4 / 3 : ℝ) * (∫ t in c..d, ‖q t‖) * ((1 / (2 * ‖a‖) + (d - c)) * ‖ρ - ρ₀‖) +
        (1 / 4) * D := by
    rw [ContinuousMap.dist_le (by positivity)]
    intro x
    rw [dist_eq_norm]
    exact hpt x
  have h_eq_rhs :
      (4 / 3 : ℝ) * ((4 / 3 : ℝ) * (∫ t in c..d, ‖q t‖) * ((1 / (2 * ‖a‖) + (d - c)) * ‖ρ - ρ₀‖)) =
        ((16 / 9 : ℝ) * (∫ t in c..d, ‖q t‖) * (1 / (2 * ‖a‖) + (d - c))) * ‖ρ - ρ₀‖ := by ring
  linarith

/-- Continuity of `birkhoffFactorUMap q a hcd hq` as a map into `C(Icc c d, ℂ)` on
`birkhoffUpperDomain q a c d`. -/
theorem continuousOn_birkhoffFactorUMap {q : ℝ → ℂ} {a : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) :
    ContinuousOn (birkhoffFactorUMap q a hcd hq) (birkhoffUpperDomain q a c d) := by
  intro ρ₀ hρ₀
  set K : ℝ := (16 / 9 : ℝ) * (∫ t in c..d, ‖q t‖) * (1 / (2 * ‖a‖) + (d - c))
  have hK_nonneg : 0 ≤ K := by
    have : 0 ≤ ∫ t in c..d, ‖q t‖ := intervalIntegral.integral_nonneg hcd fun _ _ ↦ norm_nonneg _
    have : 0 ≤ d - c := sub_nonneg.mpr hcd
    positivity
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε / (K + 1), by positivity, fun ρ hρ hdist ↦ ?_⟩
  have hle : dist (birkhoffFactorUMap q a hcd hq ρ) (birkhoffFactorUMap q a hcd hq ρ₀) ≤
      K * ‖ρ - ρ₀‖ := dist_birkhoffFactorUMap_le hcd hq ha hρ hρ₀
  rw [dist_eq_norm] at hdist
  rcases eq_or_lt_of_le hK_nonneg with hK0 | hKpos
  · have hD0 : dist (birkhoffFactorUMap q a hcd hq ρ) (birkhoffFactorUMap q a hcd hq ρ₀) ≤ 0 := by
      simpa [← hK0] using hle
    linarith [dist_nonneg (x := birkhoffFactorUMap q a hcd hq ρ)
      (y := birkhoffFactorUMap q a hcd hq ρ₀)]
  · have h1 : K * ‖ρ - ρ₀‖ < K * (ε / (K + 1)) := mul_lt_mul_of_pos_left hdist hKpos
    have h2 : K * (ε / (K + 1)) ≤ ε := by
      have hK1 : 0 < K + 1 := by linarith
      rw [mul_div_assoc', div_le_iff₀ hK1]
      nlinarith
    exact hle.trans_lt (h1.trans_le h2)

/-- Joint continuity of `(ρ, x) ↦ birkhoffFactorU q a c d ρ x` on
`birkhoffUpperDomain q a c d ×ˢ Icc c d`. -/
theorem continuousOn_birkhoffFactorU_prod {q : ℝ → ℂ} {a : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) :
    ContinuousOn (fun p : ℂ × ℝ ↦ birkhoffFactorU q a c d p.1 p.2)
      (birkhoffUpperDomain q a c d ×ˢ Icc c d) := by
  have heq : EqOn (fun p : ℂ × ℝ ↦ birkhoffFactorU q a c d p.1 p.2)
      (fun p : ℂ × ℝ ↦ birkhoffFactorUMap q a hcd hq p.1 (Set.projIcc c d hcd p.2))
      (birkhoffUpperDomain q a c d ×ˢ Icc c d) := by
    rintro ⟨ρ, x⟩ ⟨hρ, _⟩
    exact birkhoffFactorU_eq_map hcd hq ha hρ x
  refine ContinuousOn.congr ?_ heq
  have h_pair : ContinuousOn (fun p : ℂ × ℝ ↦
      (birkhoffFactorUMap q a hcd hq p.1, Set.projIcc c d hcd p.2))
      (birkhoffUpperDomain q a c d ×ˢ Icc c d) :=
    ((continuousOn_birkhoffFactorUMap hcd hq ha).comp continuous_fst.continuousOn
        mapsTo_fst_prod).prodMk
      (continuous_projIcc.comp continuous_snd).continuousOn
  exact continuous_eval.comp_continuousOn h_pair

/-- Joint continuity of `(ρ, x) ↦ birkhoffBaseY q a c d ρ x` on
`birkhoffUpperDomain q a c d ×ˢ Icc c d`. -/
theorem continuousOn_birkhoffBaseY_prod {q : ℝ → ℂ} {a : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) :
    ContinuousOn (fun p : ℂ × ℝ ↦ birkhoffBaseY q a c d p.1 p.2)
      (birkhoffUpperDomain q a c d ×ˢ Icc c d) := by
  have heq : (fun p : ℂ × ℝ ↦ birkhoffBaseY q a c d p.1 p.2) =
      fun p ↦ Complex.exp (Complex.I * p.1 * a * ((p.2 - c : ℝ) : ℂ)) *
        birkhoffFactorU q a c d p.1 p.2 := by
    ext p; exact birkhoffBaseY_def q a c d p.1 p.2
  rw [heq]
  have hexp : Continuous (fun p : ℂ × ℝ ↦
      Complex.exp (Complex.I * p.1 * a * ((p.2 - c : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp (((continuous_const.mul continuous_fst).mul continuous_const).mul
      (Complex.continuous_ofReal.comp (continuous_snd.sub continuous_const)))
  exact hexp.continuousOn.mul (continuousOn_birkhoffFactorU_prod hcd hq ha)

private lemma continuousOn_birkhoffKernelInt {q : ℝ → ℂ} {a w : ℂ} {c d : ℝ}
    (hcd : c ≤ d) (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0)
    (hw_re : ∀ ρ ∈ birkhoffUpperDomain q a c d, ∀ t ∈ Icc c d,
      (w * ρ * a * ((t - c : ℝ) : ℂ)).re ≤ 0) :
    ContinuousOn
      (fun p : ℂ × ℝ ↦ ∫ t in c..p.2,
        Complex.exp (w * p.1 * a * ((t - c : ℝ) : ℂ)) * q t * birkhoffFactorU q a c d p.1 t)
      (birkhoffUpperDomain q a c d ×ˢ Icc c d) := by
  have hprim_cont : ContinuousOn (fun x : ℝ ↦ ∫ t in c..x, ‖q t‖) (Icc c d) := by
    have := intervalIntegral.continuousOn_primitive_interval' hq.norm left_mem_uIcc
    rwa [uIcc_of_le hcd] at this
  have hq_nonneg : 0 ≤ ∫ t in c..d, ‖q t‖ :=
    intervalIntegral.integral_nonneg hcd fun _ _ ↦ norm_nonneg _
  have hdc : 0 ≤ d - c := sub_nonneg.mpr hcd
  set Q : ℝ := (∫ t in c..d, ‖q t‖) + 1
  set K : ℝ := (d - c) * ‖w‖ * ‖a‖ * (4 / 3 : ℝ) * Q + 1
  have hQ_pos : 0 < Q := by positivity
  have hK_pos : 0 < K := by positivity
  rintro ⟨ρ₀, x₀⟩ ⟨hρ₀, hx₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hx_ctrl⟩ := Metric.continuousWithinAt_iff.mp (hprim_cont x₀ hx₀)
    (ε / 4) (by positivity)
  obtain ⟨δ₂, hδ₂, hρ_ctrl⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_birkhoffFactorUMap hcd hq ha ρ₀ hρ₀) (ε / (4 * Q)) (by positivity)
  refine ⟨min δ₁ (min δ₂ (ε / (4 * K))), lt_min hδ₁ (lt_min hδ₂ (by positivity)), ?_⟩
  rintro ⟨ρ, x⟩ ⟨hρ, hx⟩ hdist
  have hmax_lt : max (dist ρ ρ₀) (dist x x₀) < min δ₁ (min δ₂ (ε / (4 * K))) := by
    simpa [Prod.dist_eq] using hdist
  have hdist_x : dist x x₀ < δ₁ :=
    (le_max_right (dist ρ ρ₀) (dist x x₀)).trans_lt (hmax_lt.trans_le (min_le_left _ _))
  have hdist_ρ : dist ρ ρ₀ < δ₂ :=
    (le_max_left (dist ρ ρ₀) (dist x x₀)).trans_lt
      (hmax_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hdist_ρ_K : ‖ρ - ρ₀‖ < ε / (4 * K) := by
    rw [← dist_eq_norm]
    exact (le_max_left (dist ρ ρ₀) (dist x x₀)).trans_lt
      (hmax_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hU_dist : dist (birkhoffFactorUMap q a hcd hq ρ) (birkhoffFactorUMap q a hcd hq ρ₀) <
      ε / (4 * Q) := hρ_ctrl hρ hdist_ρ
  let G : ℂ → ℝ → ℂ := fun z t ↦
    Complex.exp (w * z * a * ((t - c : ℝ) : ℂ)) * q t * birkhoffFactorU q a c d z t
  have hexp_cont (z : ℂ) : Continuous
      (fun t : ℝ ↦ Complex.exp (w * z * a * ((t - c : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
  have h_int_G (z : ℂ) (a' b' : ℝ) (ha' : a' ∈ Icc c d) (hb' : b' ∈ Icc c d) :
      IntervalIntegrable (G z) volume a' b' :=
    ((hq.mono_set (by rw [uIcc_of_le hcd]; exact uIcc_subset_Icc ha' hb')).continuousOn_mul
      (hexp_cont z).continuousOn).mul_continuousOn
        (birkhoffFactorU_continuous q a c d z).continuousOn
  have hsub_cx : Icc c x ⊆ Icc c d := Icc_subset_Icc le_rfl hx.2
  have hq_cx : IntervalIntegrable q volume c x :=
    hq.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le hcd]; exact hsub_cx)
  have h_adj := intervalIntegral.integral_add_adjacent_intervals
    (h_int_G ρ₀ c x₀ (left_mem_Icc.mpr hcd) hx₀) (h_int_G ρ₀ x₀ x hx₀ hx)
  have hA : ‖(∫ t in c..x, G ρ t) - ∫ t in c..x, G ρ₀ t‖ < ε / 2 := by
    have h_int_mid : IntervalIntegrable
        (fun t ↦ Complex.exp (w * ρ * a * ((t - c : ℝ) : ℂ)) * q t *
          birkhoffFactorU q a c d ρ₀ t) volume c x :=
      (hq_cx.continuousOn_mul (hexp_cont ρ).continuousOn).mul_continuousOn
        (birkhoffFactorU_continuous q a c d ρ₀).continuousOn
    have h_split : (∫ t in c..x, G ρ t) - ∫ t in c..x, G ρ₀ t =
        (∫ t in c..x, Complex.exp (w * ρ * a * ((t - c : ℝ) : ℂ)) * q t *
          (birkhoffFactorU q a c d ρ t - birkhoffFactorU q a c d ρ₀ t)) +
        ∫ t in c..x, (Complex.exp (w * ρ * a * ((t - c : ℝ) : ℂ)) -
          Complex.exp (w * ρ₀ * a * ((t - c : ℝ) : ℂ))) * q t *
            birkhoffFactorU q a c d ρ₀ t := by
      have hc1 : (∫ t in c..x, G ρ t) -
          (∫ t in c..x, Complex.exp (w * ρ * a * ((t - c : ℝ) : ℂ)) * q t *
            birkhoffFactorU q a c d ρ₀ t) =
          ∫ t in c..x, Complex.exp (w * ρ * a * ((t - c : ℝ) : ℂ)) * q t *
            (birkhoffFactorU q a c d ρ t - birkhoffFactorU q a c d ρ₀ t) := by
        rw [← intervalIntegral.integral_sub (h_int_G ρ c x (left_mem_Icc.mpr hcd) hx) h_int_mid]
        exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [G]; ring
      have hc2 : (∫ t in c..x, Complex.exp (w * ρ * a * ((t - c : ℝ) : ℂ)) * q t *
            birkhoffFactorU q a c d ρ₀ t) - (∫ t in c..x, G ρ₀ t) =
          ∫ t in c..x, (Complex.exp (w * ρ * a * ((t - c : ℝ) : ℂ)) -
            Complex.exp (w * ρ₀ * a * ((t - c : ℝ) : ℂ))) * q t *
              birkhoffFactorU q a c d ρ₀ t := by
        rw [← intervalIntegral.integral_sub h_int_mid (h_int_G ρ₀ c x (left_mem_Icc.mpr hcd) hx)]
        exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [G]; ring
      linear_combination hc1 + hc2
    have hq_cx_le : ∫ t in c..x, ‖q t‖ ≤ ∫ t in c..d, ‖q t‖ := by
      have hq_xd : IntervalIntegrable (fun t ↦ ‖q t‖) volume x d :=
        (hq.mono_set (by
          rw [uIcc_of_le hx.2, uIcc_of_le hcd]; exact Icc_subset_Icc hx.1 le_rfl)).norm
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals hq_cx.norm hq_xd
      have h0 : 0 ≤ ∫ t in x..d, ‖q t‖ :=
        intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ norm_nonneg _
      linarith
    have h1 : ‖∫ t in c..x, Complex.exp (w * ρ * a * ((t - c : ℝ) : ℂ)) * q t *
        (birkhoffFactorU q a c d ρ t - birkhoffFactorU q a c d ρ₀ t)‖ < ε / 4 := by
      have hint1 : IntervalIntegrable
          (fun t ↦ Complex.exp (w * ρ * a * ((t - c : ℝ) : ℂ)) * q t *
            (birkhoffFactorU q a c d ρ t - birkhoffFactorU q a c d ρ₀ t)) volume c x :=
        (hq_cx.continuousOn_mul (hexp_cont ρ).continuousOn).mul_continuousOn
          ((birkhoffFactorU_continuous q a c d ρ).sub
            (birkhoffFactorU_continuous q a c d ρ₀)).continuousOn
      have hle : ‖∫ t in c..x, Complex.exp (w * ρ * a * ((t - c : ℝ) : ℂ)) * q t *
          (birkhoffFactorU q a c d ρ t - birkhoffFactorU q a c d ρ₀ t)‖ ≤
          (∫ t in c..x, ‖q t‖) *
            dist (birkhoffFactorUMap q a hcd hq ρ) (birkhoffFactorUMap q a hcd hq ρ₀) := by
        calc _ ≤ ∫ t in c..x,
            ‖Complex.exp (w * ρ * a * ((t - c : ℝ) : ℂ)) * q t *
              (birkhoffFactorU q a c d ρ t - birkhoffFactorU q a c d ρ₀ t)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx.1
          _ ≤ ∫ t in c..x, ‖q t‖ *
              dist (birkhoffFactorUMap q a hcd hq ρ) (birkhoffFactorUMap q a hcd hq ρ₀) :=
              intervalIntegral.integral_mono_on hx.1 hint1.norm (hq_cx.norm.mul_const _)
                fun t ht ↦ by
                  have ht_cd := hsub_cx ht
                  have he : ‖Complex.exp (w * ρ * a * ((t - c : ℝ) : ℂ))‖ ≤ 1 := by
                    rw [Complex.norm_exp, Real.exp_le_one_iff]; exact hw_re ρ hρ t ht_cd
                  have hd : ‖birkhoffFactorU q a c d ρ t - birkhoffFactorU q a c d ρ₀ t‖ ≤
                      dist (birkhoffFactorUMap q a hcd hq ρ)
                        (birkhoffFactorUMap q a hcd hq ρ₀) := by
                    rw [birkhoffFactorU_eq_map_mem hcd hq ha hρ ht_cd,
                      birkhoffFactorU_eq_map_mem hcd hq ha hρ₀ ht_cd, ← dist_eq_norm]
                    exact ContinuousMap.dist_apply_le_dist (⟨t, ht_cd⟩ : Icc c d)
                  rw [norm_mul, norm_mul]
                  calc ‖Complex.exp (w * ρ * a * ((t - c : ℝ) : ℂ))‖ * ‖q t‖ *
                        ‖birkhoffFactorU q a c d ρ t - birkhoffFactorU q a c d ρ₀ t‖
                    ≤ 1 * ‖q t‖ *
                        dist (birkhoffFactorUMap q a hcd hq ρ)
                          (birkhoffFactorUMap q a hcd hq ρ₀) := by gcongr
                    _ = ‖q t‖ *
                        dist (birkhoffFactorUMap q a hcd hq ρ)
                          (birkhoffFactorUMap q a hcd hq ρ₀) := by ring
          _ = (∫ t in c..x, ‖q t‖) *
              dist (birkhoffFactorUMap q a hcd hq ρ) (birkhoffFactorUMap q a hcd hq ρ₀) :=
              intervalIntegral.integral_mul_const _ _
      calc _ ≤ Q * dist (birkhoffFactorUMap q a hcd hq ρ) (birkhoffFactorUMap q a hcd hq ρ₀) :=
            hle.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
        _ < Q * (ε / (4 * Q)) := mul_lt_mul_of_pos_left hU_dist hQ_pos
        _ = ε / 4 := by field_simp [hQ_pos.ne']
    have h2 : ‖∫ t in c..x, (Complex.exp (w * ρ * a * ((t - c : ℝ) : ℂ)) -
        Complex.exp (w * ρ₀ * a * ((t - c : ℝ) : ℂ))) * q t *
          birkhoffFactorU q a c d ρ₀ t‖ < ε / 4 := by
      have hint2 : IntervalIntegrable
          (fun t ↦ (Complex.exp (w * ρ * a * ((t - c : ℝ) : ℂ)) -
            Complex.exp (w * ρ₀ * a * ((t - c : ℝ) : ℂ))) * q t *
              birkhoffFactorU q a c d ρ₀ t) volume c x :=
        (hq_cx.continuousOn_mul ((hexp_cont ρ).sub (hexp_cont ρ₀)).continuousOn).mul_continuousOn
          (birkhoffFactorU_continuous q a c d ρ₀).continuousOn
      have h_le : ‖∫ t in c..x, (Complex.exp (w * ρ * a * ((t - c : ℝ) : ℂ)) -
          Complex.exp (w * ρ₀ * a * ((t - c : ℝ) : ℂ))) * q t *
            birkhoffFactorU q a c d ρ₀ t‖ ≤
          ((d - c) * ‖w‖ * ‖a‖ * (4 / 3 : ℝ) * (∫ t in c..d, ‖q t‖)) * ‖ρ - ρ₀‖ := by
        calc _ ≤ ∫ t in c..x, ‖(Complex.exp (w * ρ * a * ((t - c : ℝ) : ℂ)) -
              Complex.exp (w * ρ₀ * a * ((t - c : ℝ) : ℂ))) * q t *
                birkhoffFactorU q a c d ρ₀ t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx.1
          _ ≤ ∫ t in c..x, ((d - c) * ‖w‖ * ‖a‖ * (4 / 3 : ℝ) * ‖ρ - ρ₀‖) * ‖q t‖ :=
              intervalIntegral.integral_mono_on hx.1 hint2.norm (hq_cx.norm.const_mul _)
                fun t ht ↦ by
                  have ht_cd := hsub_cx ht
                  have he := norm_cexp_sub_cexp_le_of_re_nonpos
                    (hw_re ρ hρ t ht_cd) (hw_re ρ₀ hρ₀ t ht_cd)
                  have hdz : ‖w * ρ * a * ((t - c : ℝ) : ℂ) - w * ρ₀ * a * ((t - c : ℝ) : ℂ)‖ ≤
                      (d - c) * ‖w‖ * ‖a‖ * ‖ρ - ρ₀‖ := by
                    have hfac : w * ρ * a * ((t - c : ℝ) : ℂ) -
                        w * ρ₀ * a * ((t - c : ℝ) : ℂ) =
                        w * a * ((t - c : ℝ) : ℂ) * (ρ - ρ₀) := by ring
                    rw [hfac, norm_mul, norm_mul, norm_mul, Complex.norm_real,
                      Real.norm_of_nonneg (sub_nonneg.mpr ht_cd.1)]
                    have htc : t - c ≤ d - c := by linarith [ht_cd.2]
                    calc ‖w‖ * ‖a‖ * (t - c) * ‖ρ - ρ₀‖
                      ≤ ‖w‖ * ‖a‖ * (d - c) * ‖ρ - ρ₀‖ := by gcongr
                      _ = _ := by ring
                  have hu := (norm_birkhoffFactorU_sub_one_le hcd hq ha hρ₀ ht_cd).2
                  rw [norm_mul, norm_mul]
                  have h_m1 : ‖Complex.exp (w * ρ * a * ((t - c : ℝ) : ℂ)) -
                      Complex.exp (w * ρ₀ * a * ((t - c : ℝ) : ℂ))‖ * ‖q t‖ ≤
                      ((d - c) * ‖w‖ * ‖a‖ * ‖ρ - ρ₀‖) * ‖q t‖ :=
                    mul_le_mul_of_nonneg_right (he.trans hdz) (norm_nonneg _)
                  have h_m2 : ‖Complex.exp (w * ρ * a * ((t - c : ℝ) : ℂ)) -
                      Complex.exp (w * ρ₀ * a * ((t - c : ℝ) : ℂ))‖ * ‖q t‖ *
                        ‖birkhoffFactorU q a c d ρ₀ t‖ ≤
                      ((d - c) * ‖w‖ * ‖a‖ * ‖ρ - ρ₀‖) * ‖q t‖ * (4 / 3 : ℝ) :=
                    mul_le_mul h_m1 hu (norm_nonneg _) (by positivity)
                  linarith
          _ = ((d - c) * ‖w‖ * ‖a‖ * (4 / 3 : ℝ) * ‖ρ - ρ₀‖) * ∫ t in c..x, ‖q t‖ :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ ((d - c) * ‖w‖ * ‖a‖ * (4 / 3 : ℝ) * (∫ t in c..d, ‖q t‖)) * ‖ρ - ρ₀‖ := by
              calc ((d - c) * ‖w‖ * ‖a‖ * (4 / 3 : ℝ) * ‖ρ - ρ₀‖) * ∫ t in c..x, ‖q t‖
                = ((d - c) * ‖w‖ * ‖a‖ * (4 / 3 : ℝ) * ∫ t in c..x, ‖q t‖) * ‖ρ - ρ₀‖ := by ring
                _ ≤ ((d - c) * ‖w‖ * ‖a‖ * (4 / 3 : ℝ) * ∫ t in c..d, ‖q t‖) * ‖ρ - ρ₀‖ := by
                    gcongr
      have hK_ge : (d - c) * ‖w‖ * ‖a‖ * (4 / 3 : ℝ) * (∫ t in c..d, ‖q t‖) ≤ K := by
        dsimp only [K, Q]; nlinarith [mul_nonneg (mul_nonneg hdc (norm_nonneg w)) (norm_nonneg a)]
      calc _ ≤ K * ‖ρ - ρ₀‖ := h_le.trans (mul_le_mul_of_nonneg_right hK_ge (norm_nonneg _))
        _ < K * (ε / (4 * K)) := mul_lt_mul_of_pos_left hdist_ρ_K hK_pos
        _ = ε / 4 := by field_simp [hK_pos.ne']
    rw [h_split]
    calc _ ≤ ‖∫ t in c..x, Complex.exp (w * ρ * a * ((t - c : ℝ) : ℂ)) * q t *
          (birkhoffFactorU q a c d ρ t - birkhoffFactorU q a c d ρ₀ t)‖ +
        ‖∫ t in c..x, (Complex.exp (w * ρ * a * ((t - c : ℝ) : ℂ)) -
          Complex.exp (w * ρ₀ * a * ((t - c : ℝ) : ℂ))) * q t *
            birkhoffFactorU q a c d ρ₀ t‖ := norm_add_le _ _
      _ < ε / 4 + ε / 4 := add_lt_add h1 h2
      _ = ε / 2 := by ring
  have hB : ‖(∫ t in c..x, G ρ₀ t) - ∫ t in c..x₀, G ρ₀ t‖ < ε / 2 := by
    have heq : (∫ t in c..x, G ρ₀ t) - ∫ t in c..x₀, G ρ₀ t = ∫ t in x₀..x, G ρ₀ t := by
      linear_combination -h_adj
    rw [heq]
    have hq_norm_sub : (∫ t in c..x, ‖q t‖) - ∫ t in c..x₀, ‖q t‖ = ∫ t in x₀..x, ‖q t‖ := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hq.norm.mono_set (by
          rw [uIcc_of_le hx₀.1, uIcc_of_le hcd]; exact Icc_subset_Icc le_rfl hx₀.2))
        (hq.norm.mono_set (by rw [uIcc_of_le hcd]; exact uIcc_subset_Icc hx₀ hx))
      linarith
    have h_norm_le_mono : ∀ {u v : ℝ}, u ∈ Icc c d → v ∈ Icc c d → u ≤ v →
        |∫ t in u..v, ‖G ρ₀ t‖| ≤ (4 / 3 : ℝ) * |∫ t in u..v, ‖q t‖| := by
      intro u v hu hv huv
      have hsub_uv : Icc u v ⊆ Icc c d := Icc_subset_Icc hu.1 hv.2
      have hq_uv := hq.mono_set (by rw [uIcc_of_le huv, uIcc_of_le hcd]; exact hsub_uv)
      have h0_G : 0 ≤ ∫ t in u..v, ‖G ρ₀ t‖ :=
        intervalIntegral.integral_nonneg huv fun _ _ ↦ norm_nonneg _
      have h0_q : 0 ≤ ∫ t in u..v, ‖q t‖ :=
        intervalIntegral.integral_nonneg huv fun _ _ ↦ norm_nonneg _
      rw [abs_of_nonneg h0_G, abs_of_nonneg h0_q]
      calc ∫ t in u..v, ‖G ρ₀ t‖
        ≤ ∫ t in u..v, (4 / 3 : ℝ) * ‖q t‖ :=
            intervalIntegral.integral_mono_on huv (h_int_G ρ₀ u v hu hv).norm
              (hq_uv.norm.const_mul _) fun t ht ↦ by
                have ht_cd := hsub_uv ht
                have he : ‖Complex.exp (w * ρ₀ * a * ((t - c : ℝ) : ℂ))‖ ≤ 1 := by
                  rw [Complex.norm_exp, Real.exp_le_one_iff]; exact hw_re ρ₀ hρ₀ t ht_cd
                have hu_b := (norm_birkhoffFactorU_sub_one_le hcd hq ha hρ₀ ht_cd).2
                dsimp only [G]
                rw [norm_mul, norm_mul]
                calc _ ≤ 1 * ‖q t‖ * (4 / 3 : ℝ) := by gcongr
                  _ = _ := by ring
        _ = (4 / 3 : ℝ) * ∫ t in u..v, ‖q t‖ := intervalIntegral.integral_const_mul _ _
    have h_abs_le : |∫ t in x₀..x, ‖G ρ₀ t‖| ≤ (4 / 3 : ℝ) * |∫ t in x₀..x, ‖q t‖| := by
      rcases le_total x₀ x with hle | hle
      · exact h_norm_le_mono hx₀ hx hle
      · rw [intervalIntegral.integral_symm x x₀,
          intervalIntegral.integral_symm x x₀ (f := fun t ↦ ‖q t‖), abs_neg, abs_neg]
        exact h_norm_le_mono hx hx₀ hle
    have h_lt := hx_ctrl hx hdist_x
    rw [Real.dist_eq, hq_norm_sub] at h_lt
    calc ‖∫ t in x₀..x, G ρ₀ t‖
      ≤ |∫ t in x₀..x, ‖G ρ₀ t‖| := intervalIntegral.norm_integral_le_abs_integral_norm
      _ ≤ (4 / 3 : ℝ) * |∫ t in x₀..x, ‖q t‖| := h_abs_le
      _ < (4 / 3 : ℝ) * (ε / 4) := by gcongr
      _ < ε / 2 := by linarith
  rw [dist_eq_norm]
  calc ‖(∫ t in c..x, G ρ t) - ∫ t in c..x₀, G ρ₀ t‖
    = ‖((∫ t in c..x, G ρ t) - ∫ t in c..x, G ρ₀ t) +
        ((∫ t in c..x, G ρ₀ t) - ∫ t in c..x₀, G ρ₀ t)‖ := by ring_nf
    _ ≤ ‖(∫ t in c..x, G ρ t) - ∫ t in c..x, G ρ₀ t‖ +
        ‖(∫ t in c..x, G ρ₀ t) - ∫ t in c..x₀, G ρ₀ t‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hA hB
    _ = ε := add_halves ε

/-- Joint continuity of `(ρ, x) ↦ birkhoffBaseY' q a c d ρ x` on
`birkhoffUpperDomain q a c d ×ˢ Icc c d`. -/
theorem continuousOn_birkhoffBaseY'_prod {q : ℝ → ℂ} {a : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) :
    ContinuousOn (fun p : ℂ × ℝ ↦ birkhoffBaseY' q a c d p.1 p.2)
      (birkhoffUpperDomain q a c d ×ˢ Icc c d) := by
  have heq : EqOn (fun p : ℂ × ℝ ↦ birkhoffBaseY' q a c d p.1 p.2) (fun p ↦
      Complex.I * p.1 * a * Complex.exp (Complex.I * p.1 * a * ((p.2 - c : ℝ) : ℂ)) *
        (1 + (2 * Complex.I * p.1 * a)⁻¹ *
          ((∫ t in c..p.2,
              Complex.exp ((0 : ℂ) * p.1 * a * ((t - c : ℝ) : ℂ)) * q t *
                birkhoffFactorU q a c d p.1 t) -
            Complex.exp (-2 * Complex.I * p.1 * a * ((p.2 - c : ℝ) : ℂ)) *
              ((∫ t in c..d,
                  Complex.exp (2 * Complex.I * p.1 * a * ((t - c : ℝ) : ℂ)) * q t *
                    birkhoffFactorU q a c d p.1 t) -
                ∫ t in c..p.2,
                  Complex.exp (2 * Complex.I * p.1 * a * ((t - c : ℝ) : ℂ)) * q t *
                    birkhoffFactorU q a c d p.1 t))))
      (birkhoffUpperDomain q a c d ×ˢ Icc c d) := by
    rintro ⟨ρ, x⟩ ⟨hρ, hx⟩
    dsimp only
    rw [birkhoffBaseY'_def]
    have h_fint : IntervalIntegrable
        (fun t ↦ Complex.exp (2 * Complex.I * ρ * a * ((t - c : ℝ) : ℂ)) * q t *
          birkhoffFactorU q a c d ρ t) volume c d :=
      (hq.continuousOn_mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.sub continuous_const)))).continuousOn).mul_continuousOn
        (birkhoffFactorU_continuous q a c d ρ).continuousOn
    have h_adj := intervalIntegral.integral_add_adjacent_intervals
      (h_fint.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le hcd]; exact Icc_subset_Icc le_rfl hx.2))
      (h_fint.mono_set (by rw [uIcc_of_le hx.2, uIcc_of_le hcd]; exact Icc_subset_Icc hx.1 le_rfl))
    have h_pull : (∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
          birkhoffFactorU q a c d ρ t) =
        Complex.exp (-2 * Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) *
          ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - c : ℝ) : ℂ)) * q t *
            birkhoffFactorU q a c d ρ t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hexp : Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) =
          Complex.exp (-2 * Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) *
            Complex.exp (2 * Complex.I * ρ * a * ((t - c : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    have h_simp1 : (∫ t in c..x,
        Complex.exp ((0 : ℂ) * ρ * a * ((t - c : ℝ) : ℂ)) * q t *
          birkhoffFactorU q a c d ρ t) =
        ∫ t in c..x, q t * birkhoffFactorU q a c d ρ t := by
      refine intervalIntegral.integral_congr fun t _ ↦ by simp
    rw [h_simp1, h_pull, ← h_adj]
    ring
  refine ContinuousOn.congr ?_ heq
  have hρ_ne : ∀ p ∈ birkhoffUpperDomain q a c d ×ˢ Icc c d, 2 * Complex.I * p.1 * a ≠ 0 :=
    fun p hp ↦ (birkhoff_param_bounds hcd ha hp.1).2.1
  have h_fac_cont : ContinuousOn
      (fun p : ℂ × ℝ ↦ Complex.I * p.1 * a *
        Complex.exp (Complex.I * p.1 * a * ((p.2 - c : ℝ) : ℂ)))
      (birkhoffUpperDomain q a c d ×ˢ Icc c d) :=
    ((continuous_const.mul continuous_fst).mul continuous_const).continuousOn.mul
      (Complex.continuous_exp.comp
        (((continuous_const.mul continuous_fst).mul continuous_const).mul
          (Complex.continuous_ofReal.comp (continuous_snd.sub continuous_const)))).continuousOn
  have h_inv_cont : ContinuousOn (fun p : ℂ × ℝ ↦ (2 * Complex.I * p.1 * a)⁻¹)
      (birkhoffUpperDomain q a c d ×ˢ Icc c d) :=
    (((continuous_const.mul continuous_fst).mul continuous_const).continuousOn).inv₀ hρ_ne
  have hI₁_cont := continuousOn_birkhoffKernelInt (w := 0) hcd hq ha fun _ _ _ _ ↦ by simp
  have hI₂_cx := continuousOn_birkhoffKernelInt (w := 2 * Complex.I) hcd hq ha
    fun ρ hρ t ht ↦ re_two_I_mul_mul_nonpos hρ.1 (sub_nonneg.mpr ht.1)
  have hI₂_cd : ContinuousOn
      (fun p : ℂ × ℝ ↦ ∫ t in c..d,
        Complex.exp (2 * Complex.I * p.1 * a * ((t - c : ℝ) : ℂ)) * q t *
          birkhoffFactorU q a c d p.1 t)
      (birkhoffUpperDomain q a c d ×ˢ Icc c d) :=
    hI₂_cx.comp
      (continuous_fst.prodMk continuous_const).continuousOn
      fun p hp ↦ ⟨hp.1, right_mem_Icc.mpr hcd⟩
  have hexp_neg : ContinuousOn
      (fun p : ℂ × ℝ ↦ Complex.exp (-2 * Complex.I * p.1 * a * ((p.2 - c : ℝ) : ℂ)))
      (birkhoffUpperDomain q a c d ×ˢ Icc c d) :=
    (Complex.continuous_exp.comp
      (((continuous_const.mul continuous_fst).mul continuous_const).mul
        (Complex.continuous_ofReal.comp (continuous_snd.sub continuous_const)))).continuousOn
  exact h_fac_cont.mul
    (continuousOn_const.add (h_inv_cont.mul (hI₁_cont.sub (hexp_neg.mul (hI₂_cd.sub hI₂_cx)))))

/-! ### Part 2: Holomorphicity on `birkhoffUpperOpenDomain` -/

private lemma differentiableOn_intervalIntegral_of_dominated {U : Set ℂ} (hU : IsOpen U)
    {a' b' : ℝ} {G : ℂ → ℝ → ℂ}
    (hG_int : ∀ ρ ∈ U, IntervalIntegrable (G ρ) volume a' b')
    (hG_diff : ∀ t ∈ uIcc a' b', DifferentiableOn ℂ (fun ρ ↦ G ρ t) U)
    (hG_dom : ∀ ρ₀ ∈ U, ∃ r > 0, closedBall ρ₀ r ⊆ U ∧
      ∃ g : ℝ → ℝ, IntervalIntegrable g volume a' b' ∧
        ∀ ρ ∈ closedBall ρ₀ r, ∀ t ∈ uIcc a' b', ‖G ρ t‖ ≤ g t) :
    DifferentiableOn ℂ (fun ρ ↦ ∫ t in a'..b', G ρ t) U := by
  intro ρ₀ hρ₀
  obtain ⟨r, hr, hsubU, g, hg_int, hg_bound⟩ := hG_dom ρ₀ hρ₀
  set R : ℝ := r / 2
  have hR_pos : 0 < R := by positivity
  have h_ball_sub_U : ball ρ₀ R ⊆ U :=
    ball_subset_closedBall.trans (fun z hz ↦ hsubU (mem_closedBall.mpr (by
      rw [mem_closedBall] at hz; dsimp only [R] at *; linarith)))
  have h_cball_sub : ∀ ρ ∈ ball ρ₀ R, closedBall ρ R ⊆ closedBall ρ₀ r := by
    intro ρ hρ z hz
    rw [mem_closedBall] at hz ⊢
    rw [mem_ball] at hρ
    have htri := dist_triangle z ρ ρ₀
    dsimp only [R] at *
    linarith
  have hδ_tendsto : Tendsto (fun k : ℕ ↦ ((R / 2 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hreal : Tendsto (fun k : ℕ ↦ (R / 2) * ((k : ℝ) + 1)⁻¹) atTop (𝓝 ((R / 2) * 0)) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul (R / 2)
    rw [mul_zero] at hreal
    refine hreal.congr fun k ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  have hδ_ne : ∀ᶠ k : ℕ in atTop, ((R / 2 / ((k : ℝ) + 1) : ℝ) : ℂ) ≠ 0 :=
    Eventually.of_forall fun k ↦ Complex.ofReal_ne_zero.mpr (by positivity)
  have hδ_mem : ∀ k : ℕ, ρ₀ + ((R / 2 / ((k : ℝ) + 1) : ℝ) : ℂ) ∈ U := by
    intro k
    refine hsubU (mem_closedBall.mpr ?_)
    rw [dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc R / 2 / ((k : ℝ) + 1) ≤ R / 2 / 1 := by gcongr
      _ = r / 4 := by dsimp only [R]; ring
      _ ≤ r := by linarith
  have h_dom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun t ↦ g t / R)
    (F := G) (F' := fun ρ t ↦ deriv (fun z ↦ G z t) ρ)
    (x₀ := ρ₀) (s := ball ρ₀ R) (ball_mem_nhds ρ₀ hR_pos)
    (Filter.eventually_of_mem (ball_mem_nhds ρ₀ hR_pos) fun ρ hρ ↦
      (intervalIntegrable_iff.mp (hG_int ρ (h_ball_sub_U hρ))).1)
    (hG_int ρ₀ hρ₀)
    (by
      refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
        (f := fun k : ℕ ↦ fun t ↦
          (((R / 2 / ((k : ℝ) + 1) : ℝ) : ℂ))⁻¹ *
            (G (ρ₀ + ((R / 2 / ((k : ℝ) + 1) : ℝ) : ℂ)) t - G ρ₀ t))
        (fun k ↦ ((intervalIntegrable_iff.mp (hG_int _ (hδ_mem k))).1.sub
          (intervalIntegrable_iff.mp (hG_int ρ₀ hρ₀)).1).const_mul _) ?_
      filter_upwards [ae_restrict_mem (measurableSet_uIoc (a := a') (b := b'))] with t ht
      have ht_u : t ∈ uIcc a' b' := Ioc_subset_Icc_self ht
      have hsl := ((hG_diff t ht_u).differentiableAt
          (hU.mem_nhds hρ₀)).hasDerivAt.tendsto_slope_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_tendsto hδ_ne)
      simpa only [Function.comp_def, smul_eq_mul] using hsl)
    (Eventually.of_forall fun t ht ρ hρ ↦ by
      have ht_u : t ∈ uIcc a' b' := Ioc_subset_Icc_self ht
      have hcball_U : closedBall ρ R ⊆ U := (h_cball_sub ρ hρ).trans hsubU
      have hdiff_on_cball : DifferentiableOn ℂ (fun z ↦ G z t) (closedBall ρ R) :=
        (hG_diff t ht_u).mono hcball_U
      have h_sph : ∀ z ∈ sphere ρ R, ‖G z t‖ ≤ g t := fun z hz ↦
        hg_bound z (h_cball_sub ρ hρ (sphere_subset_closedBall hz)) t ht_u
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        hR_pos (hdiff_on_cball.mono closure_ball_subset_closedBall).diffContOnCl h_sph)
    (hg_int.div_const R)
    (Eventually.of_forall fun t ht ρ hρ ↦
      ((hG_diff t (Ioc_subset_Icc_self ht)).differentiableAt
        (hU.mem_nhds (h_ball_sub_U hρ))).hasDerivAt)
  exact h_dom.2.differentiableAt.differentiableWithinAt

private noncomputable def birkhoffOpFun (q : ℝ → ℂ) (a : ℂ) {c d : ℝ} (hcd : c ≤ d)
    (ρ : ℂ) (u : C(Icc c d, ℂ)) (x : ℝ) : ℂ :=
  let uExt : ℝ → ℂ := fun t ↦ u (Set.projIcc c d hcd t)
  1 + (2 * Complex.I * ρ * a)⁻¹ *
    ((∫ t in c..x, q t * uExt t) +
      ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t * uExt t)

private lemma birkhoffOpFun_continuousOn {q : ℝ → ℂ} {a : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ρ : ℂ) (u : C(Icc c d, ℂ)) :
    ContinuousOn (birkhoffOpFun q a hcd ρ u) (Icc c d) := by
  set uExt : ℝ → ℂ := fun t ↦ u (Set.projIcc c d hcd t)
  have hu_cont : Continuous uExt := u.continuous.comp continuous_projIcc
  have hexp_cont : Continuous (fun t : ℝ ↦ Complex.exp (2 * Complex.I * ρ * a * (t : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hf_int : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (2 * Complex.I * ρ * a * (t : ℂ)) * q t * uExt t) volume c d :=
    (hq.continuousOn_mul hexp_cont.continuousOn).mul_continuousOn hu_cont.continuousOn
  have heq : EqOn (birkhoffOpFun q a hcd ρ u) (fun x : ℝ ↦
      1 + (2 * Complex.I * ρ * a)⁻¹ *
        ((∫ t in c..x, q t * uExt t) +
          Complex.exp (-2 * Complex.I * ρ * a * (x : ℂ)) *
            ((∫ t in c..d, Complex.exp (2 * Complex.I * ρ * a * (t : ℂ)) * q t * uExt t) -
              ∫ t in c..x, Complex.exp (2 * Complex.I * ρ * a * (t : ℂ)) * q t * uExt t)))
      (Icc c d) := by
    intro x hx
    dsimp only [birkhoffOpFun]
    have h_adj := intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set (by
        rw [uIcc_of_le hx.1, uIcc_of_le hcd]; exact Icc_subset_Icc le_rfl hx.2))
      (hf_int.mono_set (by
        rw [uIcc_of_le hx.2, uIcc_of_le hcd]; exact Icc_subset_Icc hx.1 le_rfl))
    have hpull : (∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) *
          q t * uExt t) =
        Complex.exp (-2 * Complex.I * ρ * a * (x : ℂ)) *
          ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * (t : ℂ)) * q t * uExt t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hexp : Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) =
          Complex.exp (-2 * Complex.I * ρ * a * (x : ℂ)) *
            Complex.exp (2 * Complex.I * ρ * a * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    rw [hpull, ← h_adj]
    ring
  refine ContinuousOn.congr ?_ heq
  have hp1 : ContinuousOn (fun x ↦ ∫ t in c..x, q t * uExt t) (Icc c d) := by
    have := intervalIntegral.continuousOn_primitive_interval'
      (hq.mul_continuousOn hu_cont.continuousOn) left_mem_uIcc
    rwa [uIcc_of_le hcd] at this
  have hp2 : ContinuousOn
      (fun x ↦ ∫ t in c..x, Complex.exp (2 * Complex.I * ρ * a * (t : ℂ)) * q t * uExt t)
      (Icc c d) := by
    have := intervalIntegral.continuousOn_primitive_interval' hf_int left_mem_uIcc
    rwa [uIcc_of_le hcd] at this
  have hexp_neg : ContinuousOn (fun x : ℝ ↦ Complex.exp (-2 * Complex.I * ρ * a * (x : ℂ)))
      (Icc c d) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  exact continuousOn_const.add
    (continuousOn_const.mul (hp1.add (hexp_neg.mul (continuousOn_const.sub hp2))))

private noncomputable def birkhoffOp (q : ℝ → ℂ) (a : ℂ) {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ρ : ℂ) (u : C(Icc c d, ℂ)) : C(Icc c d, ℂ) where
  toFun x := birkhoffOpFun q a hcd ρ u x.1
  continuous_toFun :=
    continuousOn_iff_continuous_domRestrict.mp (birkhoffOpFun_continuousOn hcd hq ρ u)

private lemma birkhoffOp_dist_le {q : ℝ → ℂ} {a : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) {ρ : ℂ}
    (hρ : ρ ∈ birkhoffUpperDomain q a c d) (u v : C(Icc c d, ℂ)) :
    dist (birkhoffOp q a hcd hq ρ u) (birkhoffOp q a hcd hq ρ v) ≤ (1 / 4 : ℝ) * dist u v := by
  have : Nonempty (Icc c d) := ⟨⟨c, left_mem_Icc.mpr hcd⟩⟩
  rw [ContinuousMap.dist_le (by positivity)]
  intro ⟨x, hx⟩
  rw [dist_eq_norm]
  obtain ⟨_, _, hq_bound⟩ := birkhoff_param_bounds hcd ha hρ
  set uExt : ℝ → ℂ := fun t ↦ u (Set.projIcc c d hcd t)
  set vExt : ℝ → ℂ := fun t ↦ v (Set.projIcc c d hcd t)
  have hu_cont : Continuous uExt := u.continuous.comp continuous_projIcc
  have hv_cont : Continuous vExt := v.continuous.comp continuous_projIcc
  obtain ⟨hq_cx, hq_xd⟩ := intervalIntegrable_split_cx_xd hcd hq hx
  have hexp_cont : Continuous
      (fun t : ℝ ↦ Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
  have hdiff : birkhoffOp q a hcd hq ρ u ⟨x, hx⟩ - birkhoffOp q a hcd hq ρ v ⟨x, hx⟩ =
      (2 * Complex.I * ρ * a)⁻¹ *
        ((∫ t in c..x, q t * (uExt t - vExt t)) +
          ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
            (uExt t - vExt t)) := by
    simp only [birkhoffOp, ContinuousMap.coe_mk, birkhoffOpFun]
    rw [add_sub_add_left_eq_sub, ← mul_sub]
    congr 1
    have hsub1 : (∫ t in c..x, q t * (uExt t - vExt t)) =
        (∫ t in c..x, q t * uExt t) - ∫ t in c..x, q t * vExt t := by
      rw [← intervalIntegral.integral_sub (hq_cx.mul_continuousOn hu_cont.continuousOn)
        (hq_cx.mul_continuousOn hv_cont.continuousOn)]
      refine intervalIntegral.integral_congr fun t _ ↦ by dsimp only [uExt, vExt]; ring
    have hsub2 :
        (∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
          (uExt t - vExt t)) =
        (∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t * uExt t) -
          ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t * vExt t := by
      rw [← intervalIntegral.integral_sub
        ((hq_xd.continuousOn_mul hexp_cont.continuousOn).mul_continuousOn hu_cont.continuousOn)
        ((hq_xd.continuousOn_mul hexp_cont.continuousOn).mul_continuousOn hv_cont.continuousOn)]
      refine intervalIntegral.integral_congr fun t _ ↦ by dsimp only [uExt, vExt]; ring
    rw [hsub1, hsub2]
    ring
  have h1 : ‖∫ t in c..x, q t * (uExt t - vExt t)‖ ≤ (∫ t in c..x, ‖q t‖) * dist u v := by
    calc ‖∫ t in c..x, q t * (uExt t - vExt t)‖
      ≤ ∫ t in c..x, ‖q t * (uExt t - vExt t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx.1
      _ ≤ ∫ t in c..x, ‖q t‖ * dist u v :=
          intervalIntegral.integral_mono_on hx.1
            (hq_cx.mul_continuousOn (hu_cont.sub hv_cont).continuousOn).norm
            (hq_cx.norm.mul_const _) fun t _ ↦ by
              rw [norm_mul, ← dist_eq_norm]
              exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) (norm_nonneg _)
      _ = (∫ t in c..x, ‖q t‖) * dist u v := intervalIntegral.integral_mul_const _ _
  have h2 : ‖∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
      (uExt t - vExt t)‖ ≤ (∫ t in x..d, ‖q t‖) * dist u v := by
    calc ‖∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
          (uExt t - vExt t)‖
      ≤ ∫ t in x..d, ‖Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
          (uExt t - vExt t)‖ := intervalIntegral.norm_integral_le_integral_norm hx.2
      _ ≤ ∫ t in x..d, ‖q t‖ * dist u v :=
          intervalIntegral.integral_mono_on hx.2
            ((hq_xd.continuousOn_mul hexp_cont.continuousOn).mul_continuousOn
              (hu_cont.sub hv_cont).continuousOn).norm
            (hq_xd.norm.mul_const _) fun t ht ↦ by
              rw [norm_mul, norm_mul, ← dist_eq_norm]
              have hexp1 := norm_cexp_two_I_mul_le_one' hρ.1 ht.1
              have hd := ContinuousMap.dist_apply_le_dist (f := u) (g := v) (Set.projIcc c d hcd t)
              calc ‖Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ))‖ * ‖q t‖ *
                    dist (uExt t) (vExt t)
                ≤ 1 * ‖q t‖ * dist u v := by gcongr
                _ = ‖q t‖ * dist u v := by rw [one_mul]
      _ = (∫ t in x..d, ‖q t‖) * dist u v := intervalIntegral.integral_mul_const _ _
  have h_adj : (∫ t in c..x, ‖q t‖) + (∫ t in x..d, ‖q t‖) = ∫ t in c..d, ‖q t‖ :=
    intervalIntegral.integral_add_adjacent_intervals hq_cx.norm hq_xd.norm
  have hsum_le : ‖(∫ t in c..x, q t * (uExt t - vExt t)) +
      ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
        (uExt t - vExt t)‖ ≤ (∫ t in c..d, ‖q t‖) * dist u v := by
    have htri := norm_add_le (∫ t in c..x, q t * (uExt t - vExt t))
      (∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
        (uExt t - vExt t))
    have hadj_mul : (∫ t in c..x, ‖q t‖) * dist u v + (∫ t in x..d, ‖q t‖) * dist u v =
        (∫ t in c..d, ‖q t‖) * dist u v := by rw [← add_mul, h_adj]
    linarith [htri, h1, h2, hadj_mul]
  rw [hdiff, norm_mul, norm_inv]
  calc ‖2 * Complex.I * ρ * a‖⁻¹ *
        ‖(∫ t in c..x, q t * (uExt t - vExt t)) +
          ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
            (uExt t - vExt t)‖
    ≤ ‖2 * Complex.I * ρ * a‖⁻¹ * ((∫ t in c..d, ‖q t‖) * dist u v) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (norm_nonneg _))
    _ = ((∫ t in c..d, ‖q t‖) / ‖2 * Complex.I * ρ * a‖) * dist u v := by
        rw [div_eq_inv_mul]; ring
    _ ≤ (1 / 4 : ℝ) * dist u v := mul_le_mul_of_nonneg_right hq_bound dist_nonneg

private lemma birkhoffOp_isFixedPt {q : ℝ → ℂ} {a : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) {ρ : ℂ}
    (hρ : ρ ∈ birkhoffUpperDomain q a c d) :
    birkhoffOp q a hcd hq ρ (birkhoffFactorUMap q a hcd hq ρ) =
      birkhoffFactorUMap q a hcd hq ρ := by
  ext ⟨x, hx⟩
  simp only [birkhoffOp, ContinuousMap.coe_mk, birkhoffOpFun]
  simp_rw [fun t ↦ (birkhoffFactorU_eq_map hcd hq ha hρ t).symm]
  rw [← birkhoffFactorU_eq hcd hq ha hρ hx, birkhoffFactorU_eq_map_mem hcd hq ha hρ hx]

private lemma birkhoffOp_iterate_dist_le {q : ℝ → ℂ} {a : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) {ρ : ℂ}
    (hρ : ρ ∈ birkhoffUpperDomain q a c d) (u : C(Icc c d, ℂ)) (n : ℕ) :
    dist ((birkhoffOp q a hcd hq ρ)^[n] u) (birkhoffFactorUMap q a hcd hq ρ) ≤
      (1 / 4 : ℝ) ^ n * (4 / 3 : ℝ) * dist u (birkhoffOp q a hcd hq ρ u) := by
  have hfix := birkhoffOp_isFixedPt hcd hq ha hρ
  have hiter_dist : ∀ m : ℕ, ∀ v w : C(Icc c d, ℂ),
      dist ((birkhoffOp q a hcd hq ρ)^[m] v) ((birkhoffOp q a hcd hq ρ)^[m] w) ≤
        (1 / 4 : ℝ) ^ m * dist v w := by
    intro m
    induction m with
    | zero => intro v w; simp
    | succ m ih =>
      intro v w
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (birkhoffOp_dist_le hcd hq ha hρ _ _).trans
        (by rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left (ih v w) (by positivity))
  have hfix_n : (birkhoffOp q a hcd hq ρ)^[n] (birkhoffFactorUMap q a hcd hq ρ) =
      birkhoffFactorUMap q a hcd hq ρ :=
    Function.IsFixedPt.iterate hfix n
  have h1 : dist ((birkhoffOp q a hcd hq ρ)^[n] u) (birkhoffFactorUMap q a hcd hq ρ) ≤
      (1 / 4 : ℝ) ^ n * dist u (birkhoffFactorUMap q a hcd hq ρ) := by
    calc dist ((birkhoffOp q a hcd hq ρ)^[n] u) (birkhoffFactorUMap q a hcd hq ρ)
      = dist ((birkhoffOp q a hcd hq ρ)^[n] u)
          ((birkhoffOp q a hcd hq ρ)^[n] (birkhoffFactorUMap q a hcd hq ρ)) := by rw [hfix_n]
      _ ≤ (1 / 4 : ℝ) ^ n * dist u (birkhoffFactorUMap q a hcd hq ρ) := hiter_dist n _ _
  have h2 : dist u (birkhoffFactorUMap q a hcd hq ρ) ≤
      (4 / 3 : ℝ) * dist u (birkhoffOp q a hcd hq ρ u) := by
    have htri := dist_triangle u (birkhoffOp q a hcd hq ρ u) (birkhoffFactorUMap q a hcd hq ρ)
    have hstep1 : dist (birkhoffOp q a hcd hq ρ u) (birkhoffFactorUMap q a hcd hq ρ) ≤
        (1 / 4 : ℝ) * dist u (birkhoffFactorUMap q a hcd hq ρ) := by
      calc dist (birkhoffOp q a hcd hq ρ u) (birkhoffFactorUMap q a hcd hq ρ)
        = dist (birkhoffOp q a hcd hq ρ u)
            (birkhoffOp q a hcd hq ρ (birkhoffFactorUMap q a hcd hq ρ)) := by rw [hfix]
        _ ≤ (1 / 4 : ℝ) * dist u (birkhoffFactorUMap q a hcd hq ρ) :=
            birkhoffOp_dist_le hcd hq ha hρ _ _
    linarith
  have hpow_nonneg : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
  calc dist ((birkhoffOp q a hcd hq ρ)^[n] u) (birkhoffFactorUMap q a hcd hq ρ)
    ≤ (1 / 4 : ℝ) ^ n * dist u (birkhoffFactorUMap q a hcd hq ρ) := h1
    _ ≤ (1 / 4 : ℝ) ^ n * ((4 / 3 : ℝ) * dist u (birkhoffOp q a hcd hq ρ u)) :=
        mul_le_mul_of_nonneg_left h2 hpow_nonneg
    _ = (1 / 4 : ℝ) ^ n * (4 / 3 : ℝ) * dist u (birkhoffOp q a hcd hq ρ u) := by ring

private lemma birkhoffOp_norm_le {q : ℝ → ℂ} {a : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) {ρ : ℂ}
    (hρ : ρ ∈ birkhoffUpperDomain q a c d) {v : C(Icc c d, ℂ)}
    (hv : ∀ y : Icc c d, ‖v y‖ ≤ 4 / 3) (x : Icc c d) :
    ‖birkhoffOp q a hcd hq ρ v x‖ ≤ 4 / 3 := by
  obtain ⟨_, _, hq_bound⟩ := birkhoff_param_bounds hcd ha hρ
  rcases x with ⟨x, hx⟩
  simp only [birkhoffOp, ContinuousMap.coe_mk, birkhoffOpFun]
  set vExt : ℝ → ℂ := fun t ↦ v (Set.projIcc c d hcd t)
  have hvExt_cont : Continuous vExt := v.continuous.comp continuous_projIcc
  have hvExt_le : ∀ t : ℝ, ‖vExt t‖ ≤ 4 / 3 := fun t ↦ hv (Set.projIcc c d hcd t)
  obtain ⟨hq_cx, hq_xd⟩ := intervalIntegrable_split_cx_xd hcd hq hx
  have hexp_cont : Continuous
      (fun t : ℝ ↦ Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
  have h1 : ‖∫ t in c..x, q t * vExt t‖ ≤ (∫ t in c..x, ‖q t‖) * (4 / 3 : ℝ) := by
    calc ‖∫ t in c..x, q t * vExt t‖
      ≤ ∫ t in c..x, ‖q t * vExt t‖ := intervalIntegral.norm_integral_le_integral_norm hx.1
      _ ≤ ∫ t in c..x, ‖q t‖ * (4 / 3 : ℝ) :=
          intervalIntegral.integral_mono_on hx.1
            (hq_cx.mul_continuousOn hvExt_cont.continuousOn).norm (hq_cx.norm.mul_const _)
            fun t _ ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hvExt_le t) (norm_nonneg _)
      _ = (∫ t in c..x, ‖q t‖) * (4 / 3 : ℝ) := intervalIntegral.integral_mul_const _ _
  have h2 : ‖∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) *
      q t * vExt t‖ ≤ (∫ t in x..d, ‖q t‖) * (4 / 3 : ℝ) := by
    calc ‖∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t * vExt t‖
      ≤ ∫ t in x..d, ‖Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t * vExt t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hx.2
      _ ≤ ∫ t in x..d, ‖q t‖ * (4 / 3 : ℝ) :=
          intervalIntegral.integral_mono_on hx.2
            ((hq_xd.continuousOn_mul hexp_cont.continuousOn).mul_continuousOn
              hvExt_cont.continuousOn).norm (hq_xd.norm.mul_const _) fun t ht ↦ by
            rw [norm_mul, norm_mul]
            have hexp1 := norm_cexp_two_I_mul_le_one' hρ.1 ht.1
            have hv43 := hvExt_le t
            calc ‖Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ))‖ * ‖q t‖ * ‖vExt t‖
              ≤ 1 * ‖q t‖ * (4 / 3 : ℝ) := by gcongr
              _ = ‖q t‖ * (4 / 3 : ℝ) := by rw [one_mul]
      _ = (∫ t in x..d, ‖q t‖) * (4 / 3 : ℝ) := intervalIntegral.integral_mul_const _ _
  have h_adj : (∫ t in c..x, ‖q t‖) + (∫ t in x..d, ‖q t‖) = ∫ t in c..d, ‖q t‖ :=
    intervalIntegral.integral_add_adjacent_intervals hq_cx.norm hq_xd.norm
  have hsum_le : ‖(∫ t in c..x, q t * vExt t) +
      ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t * vExt t‖ ≤
      (∫ t in c..d, ‖q t‖) * (4 / 3 : ℝ) := by
    have htri := norm_add_le (∫ t in c..x, q t * vExt t)
      (∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t * vExt t)
    have hadj_mul : (∫ t in c..x, ‖q t‖) * (4 / 3 : ℝ) + (∫ t in x..d, ‖q t‖) * (4 / 3 : ℝ) =
        (∫ t in c..d, ‖q t‖) * (4 / 3 : ℝ) := by rw [← add_mul, h_adj]
    linarith [htri, h1, h2, hadj_mul]
  have hprod_le : ‖(2 * Complex.I * ρ * a)⁻¹ *
      ((∫ t in c..x, q t * vExt t) +
        ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t * vExt t)‖ ≤
      1 / 3 := by
    rw [norm_mul, norm_inv]
    have h1 : ‖2 * Complex.I * ρ * a‖⁻¹ *
          ‖(∫ t in c..x, q t * vExt t) +
            ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t * vExt t‖ ≤
        ((∫ t in c..d, ‖q t‖) / ‖2 * Complex.I * ρ * a‖) * (4 / 3 : ℝ) := by
      rw [div_eq_inv_mul]
      exact (mul_le_mul_of_nonneg_left hsum_le
        (inv_nonneg.mpr (norm_nonneg (2 * Complex.I * ρ * a)))).trans_eq
        (mul_assoc _ _ _).symm
    linarith [mul_le_mul_of_nonneg_right hq_bound (by norm_num : (0 : ℝ) ≤ 4 / 3)]
  have htri1 := norm_add_le (1 : ℂ) ((2 * Complex.I * ρ * a)⁻¹ *
    ((∫ t in c..x, q t * vExt t) +
      ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t * vExt t))
  rw [norm_one] at htri1
  linarith [htri1, hprod_le]

private lemma birkhoffOp_differentiableOn {q : ℝ → ℂ} {a : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0)
    {u : ℂ → C(Icc c d, ℂ)}
    (hu_diff : ∀ x : Icc c d, DifferentiableOn ℂ (fun ρ ↦ u ρ x) (birkhoffUpperOpenDomain q a c d))
    (hu_bound : ∀ ρ ∈ birkhoffUpperOpenDomain q a c d, ∀ x : Icc c d, ‖u ρ x‖ ≤ 4 / 3) :
    ∀ x : Icc c d, DifferentiableOn ℂ (fun ρ ↦ birkhoffOp q a hcd hq ρ (u ρ) x)
      (birkhoffUpperOpenDomain q a c d) := by
  intro ⟨x, hx⟩
  set U := birkhoffUpperOpenDomain q a c d
  have hU_open : IsOpen U := isOpen_birkhoffUpperOpenDomain q a c d
  have hU_sub : U ⊆ birkhoffUpperDomain q a c d := birkhoffUpperOpenDomain_subset q a c d
  have huExt_diff : ∀ t : ℝ, DifferentiableOn ℂ (fun ρ ↦ u ρ (Set.projIcc c d hcd t)) U :=
    fun t ↦ hu_diff (Set.projIcc c d hcd t)
  obtain ⟨hq_cx, hq_xd⟩ := intervalIntegrable_split_cx_xd hcd hq hx
  have hexp_cont (z : ℂ) : Continuous
      (fun t : ℝ ↦ Complex.exp (2 * Complex.I * z * a * ((t - x : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
  have hI₁_diff : DifferentiableOn ℂ
      (fun ρ ↦ ∫ t in c..x, q t * u ρ (Set.projIcc c d hcd t)) U := by
    refine differentiableOn_intervalIntegral_of_dominated hU_open
      (fun ρ _ ↦ hq_cx.mul_continuousOn ((u ρ).continuous.comp continuous_projIcc).continuousOn)
      (fun t _ ↦ (huExt_diff t).const_mul (q t))
      fun ρ₀ hρ₀ ↦ ?_
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open ρ₀ hρ₀
    have hsub_cball : closedBall ρ₀ (δ / 2) ⊆ U :=
      (closedBall_subset_ball (by linarith)).trans hδ_sub
    refine ⟨δ / 2, by positivity, hsub_cball, fun t ↦ (4 / 3 : ℝ) * ‖q t‖,
      hq_cx.norm.const_mul _, fun ρ hρ t _ ↦ ?_⟩
    rw [norm_mul, mul_comm ‖q t‖]
    exact mul_le_mul_of_nonneg_right (hu_bound ρ (hsub_cball hρ) _) (norm_nonneg _)
  have hI₂_diff : DifferentiableOn ℂ
      (fun ρ ↦ ∫ t in x..d,
        Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
          u ρ (Set.projIcc c d hcd t)) U := by
    refine differentiableOn_intervalIntegral_of_dominated hU_open
      (fun ρ _ ↦ (hq_xd.continuousOn_mul (hexp_cont ρ).continuousOn).mul_continuousOn
        ((u ρ).continuous.comp continuous_projIcc).continuousOn)
      (fun t _ ↦ ?_)
      fun ρ₀ hρ₀ ↦ ?_
    · have hexp_diff : Differentiable ℂ
          (fun ρ ↦ Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ))) :=
        (((differentiable_id.const_mul (2 * Complex.I)).mul_const a).mul_const
          ((t - x : ℝ) : ℂ)).cexp
      exact (hexp_diff.differentiableOn.mul_const (q t)).mul (huExt_diff t)
    · obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open ρ₀ hρ₀
      have hsub_cball : closedBall ρ₀ (δ / 2) ⊆ U :=
        (closedBall_subset_ball (by linarith)).trans hδ_sub
      refine ⟨δ / 2, by positivity, hsub_cball, fun t ↦ (4 / 3 : ℝ) * ‖q t‖,
        hq_xd.norm.const_mul _, fun ρ hρ t ht ↦ ?_⟩
      rw [uIcc_of_le hx.2] at ht
      have hρ_U : ρ ∈ U := hsub_cball hρ
      have hexp_le : ‖Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ))‖ ≤ 1 :=
        norm_cexp_two_I_mul_le_one' (hU_sub hρ_U).1 ht.1
      have hu_le : ‖u ρ (Set.projIcc c d hcd t)‖ ≤ 4 / 3 := hu_bound ρ hρ_U _
      rw [norm_mul, norm_mul]
      calc ‖Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ))‖ * ‖q t‖ *
            ‖u ρ (Set.projIcc c d hcd t)‖
        ≤ 1 * ‖q t‖ * (4 / 3 : ℝ) := by gcongr
        _ = (4 / 3 : ℝ) * ‖q t‖ := by ring
  have hinv_diff : DifferentiableOn ℂ (fun ρ ↦ (2 * Complex.I * ρ * a)⁻¹) U := by
    refine ((differentiable_id.const_mul (2 * Complex.I)).mul_const a).differentiableOn.inv
      fun ρ hρ ↦ (birkhoff_param_bounds hcd ha (hU_sub hρ)).2.1
  have heq : (fun ρ ↦ birkhoffOp q a hcd hq ρ (u ρ) ⟨x, hx⟩) =
      fun ρ ↦ 1 + (2 * Complex.I * ρ * a)⁻¹ *
        ((∫ t in c..x, q t * u ρ (Set.projIcc c d hcd t)) +
          ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
            u ρ (Set.projIcc c d hcd t)) := rfl
  rw [heq]
  exact (differentiableOn_const 1).add (hinv_diff.mul (hI₁_diff.add hI₂_diff))

private lemma birkhoffOp_iterate_eq_fixedPoint {q : ℝ → ℂ} {a : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) :
    TendstoLocallyUniformlyOn
      (fun n : ℕ ↦ fun ρ : ℂ ↦ (birkhoffOp q a hcd hq ρ)^[n] (1 : C(Icc c d, ℂ)))
      (birkhoffFactorUMap q a hcd hq) atTop (birkhoffUpperOpenDomain q a c d) := by
  have : Nonempty (Icc c d) := ⟨⟨c, left_mem_Icc.mpr hcd⟩⟩
  set U := birkhoffUpperOpenDomain q a c d
  have hU_sub : U ⊆ birkhoffUpperDomain q a c d := birkhoffUpperOpenDomain_subset q a c d
  have hint_nonneg : 0 ≤ ∫ t in c..d, ‖q t‖ :=
    intervalIntegral.integral_nonneg hcd fun _ _ ↦ norm_nonneg _
  have h2a_pos : 0 < 2 * ‖a‖ := mul_pos two_pos (norm_pos_iff.mpr ha)
  set M : ℝ := (4 / 3 : ℝ) * ((∫ t in c..d, ‖q t‖) / (2 * ‖a‖))
  have hM_nonneg : 0 ≤ M := by positivity
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_birkhoffUpperOpenDomain q a c d)]
  intro K hKU _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h_tend : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n * M) atTop (𝓝 (0 * M)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const M
  rw [zero_mul] at h_tend
  filter_upwards [h_tend.eventually (gt_mem_nhds hε)] with n hn ρ hρK
  have hρ : ρ ∈ birkhoffUpperDomain q a c d := hU_sub (hKU hρK)
  have hapriori := birkhoffOp_iterate_dist_le hcd hq ha hρ (1 : C(Icc c d, ℂ)) n
  have h1_le : dist (1 : C(Icc c d, ℂ)) (birkhoffOp q a hcd hq ρ 1) ≤
      (∫ t in c..d, ‖q t‖) / (2 * ‖a‖) := by
    rw [ContinuousMap.dist_le (by positivity)]
    intro ⟨y, hy⟩
    rw [dist_eq_norm, norm_sub_rev]
    simp only [birkhoffOp, ContinuousMap.coe_mk, birkhoffOpFun, ContinuousMap.one_apply,
      mul_one, add_sub_cancel_left, norm_mul, norm_inv]
    obtain ⟨hq_cy, hq_yd⟩ := intervalIntegrable_split_cx_xd hcd hq hy
    have hexp_cont : Continuous
        (fun t : ℝ ↦ Complex.exp (2 * Complex.I * ρ * a * ((t - y : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
    have h1 : ‖∫ t in c..y, q t‖ ≤ ∫ t in c..y, ‖q t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hy.1
    have h2 : ‖∫ t in y..d, Complex.exp (2 * Complex.I * ρ * a * ((t - y : ℝ) : ℂ)) * q t‖ ≤
        ∫ t in y..d, ‖q t‖ := by
      refine (intervalIntegral.norm_integral_le_integral_norm hy.2).trans
        (intervalIntegral.integral_mono_on hy.2
          (hq_yd.continuousOn_mul hexp_cont.continuousOn).norm hq_yd.norm fun t ht ↦ ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_cexp_two_I_mul_le_one' hρ.1 ht.1)
    have h_adj := intervalIntegral.integral_add_adjacent_intervals hq_cy.norm hq_yd.norm
    have hρ_ge1 : 1 ≤ ‖ρ‖ := (birkhoffRhoMin_ge_one q a hcd).trans hρ.2
    have hfac_ge : 2 * ‖a‖ ≤ ‖2 * Complex.I * ρ * a‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      nlinarith [norm_nonneg a]
    have hinv_le : ‖2 * Complex.I * ρ * a‖⁻¹ ≤ (2 * ‖a‖)⁻¹ := inv_anti₀ h2a_pos hfac_ge
    have htri := norm_add_le (∫ t in c..y, q t)
      (∫ t in y..d, Complex.exp (2 * Complex.I * ρ * a * ((t - y : ℝ) : ℂ)) * q t)
    have hsum : ‖(∫ t in c..y, q t) +
        ∫ t in y..d, Complex.exp (2 * Complex.I * ρ * a * ((t - y : ℝ) : ℂ)) * q t‖ ≤
        ∫ t in c..d, ‖q t‖ := htri.trans (by linarith [h1, h2, h_adj])
    have hnorm_eq : ‖(2 : ℂ)‖ * ‖Complex.I‖ * ‖ρ‖ * ‖a‖ = ‖2 * Complex.I * ρ * a‖ := by
      rw [norm_mul, norm_mul, norm_mul]
    rw [hnorm_eq, div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_right hinv_le hint_nonneg)
  rw [dist_comm]
  have hM_le : (4 / 3 : ℝ) * dist 1 (birkhoffOp q a hcd hq ρ 1) ≤ M :=
    mul_le_mul_of_nonneg_left h1_le (by positivity)
  calc dist ((birkhoffOp q a hcd hq ρ)^[n] 1) (birkhoffFactorUMap q a hcd hq ρ)
    ≤ (1 / 4 : ℝ) ^ n * (4 / 3 : ℝ) * dist 1 (birkhoffOp q a hcd hq ρ 1) := hapriori
    _ = (1 / 4 : ℝ) ^ n * ((4 / 3 : ℝ) * dist 1 (birkhoffOp q a hcd hq ρ 1)) := by ring
    _ ≤ (1 / 4 : ℝ) ^ n * M := mul_le_mul_of_nonneg_left hM_le (by positivity)
    _ < ε := hn

private lemma birkhoffOp_iterate_diff_and_bound {q : ℝ → ℂ} {a : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) :
    ∀ n : ℕ,
      (∀ x : Icc c d, DifferentiableOn ℂ
        (fun ρ ↦ (birkhoffOp q a hcd hq ρ)^[n] (1 : C(Icc c d, ℂ)) x)
        (birkhoffUpperOpenDomain q a c d)) ∧
      (∀ ρ ∈ birkhoffUpperOpenDomain q a c d, ∀ x : Icc c d,
        ‖(birkhoffOp q a hcd hq ρ)^[n] (1 : C(Icc c d, ℂ)) x‖ ≤ 4 / 3)
  | 0 => ⟨fun _ ↦ differentiableOn_const 1, fun _ _ _ ↦ by simp; norm_num⟩
  | n + 1 => by
    obtain ⟨ih_diff, ih_bound⟩ := birkhoffOp_iterate_diff_and_bound hcd hq ha n
    have hstep_eq : ∀ ρ : ℂ,
        (birkhoffOp q a hcd hq ρ)^[n + 1] (1 : C(Icc c d, ℂ)) =
        birkhoffOp q a hcd hq ρ ((birkhoffOp q a hcd hq ρ)^[n] (1 : C(Icc c d, ℂ))) :=
      fun ρ ↦ Function.iterate_succ_apply' (birkhoffOp q a hcd hq ρ) n 1
    simp_rw [hstep_eq]
    exact ⟨birkhoffOp_differentiableOn hcd hq ha ih_diff ih_bound,
      fun ρ hρ x ↦ birkhoffOp_norm_le hcd hq ha
        (birkhoffUpperOpenDomain_subset q a c d hρ) (ih_bound ρ hρ) x⟩

/-- Holomorphicity of `ρ ↦ birkhoffFactorU q a c d ρ x` on `birkhoffUpperOpenDomain q a c d`. -/
theorem differentiableOn_birkhoffFactorU {q : ℝ → ℂ} {a : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) (x : ℝ) :
    DifferentiableOn ℂ (fun ρ ↦ birkhoffFactorU q a c d ρ x)
      (birkhoffUpperOpenDomain q a c d) := by
  set U := birkhoffUpperOpenDomain q a c d
  have hU_open : IsOpen U := isOpen_birkhoffUpperOpenDomain q a c d
  have hU_sub : U ⊆ birkhoffUpperDomain q a c d := birkhoffUpperOpenDomain_subset q a c d
  let y : Icc c d := Set.projIcc c d hcd x
  have h_unif_map := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU_open).mp
    (birkhoffOp_iterate_eq_fixedPoint hcd hq ha)
  have h_unif_pt : TendstoLocallyUniformlyOn
      (fun n : ℕ ↦ fun ρ : ℂ ↦ (birkhoffOp q a hcd hq ρ)^[n] (1 : C(Icc c d, ℂ)) y)
      (fun ρ : ℂ ↦ birkhoffFactorUMap q a hcd hq ρ y) atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU_open]
    intro K hKc hKU
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h_unif_map K hKc hKU) ε hε] with n hn ρ hρK
    exact (ContinuousMap.dist_apply_le_dist y).trans_lt (hn ρ hρK)
  have h_diff_map : DifferentiableOn ℂ (fun ρ : ℂ ↦ birkhoffFactorUMap q a hcd hq ρ y) U :=
    h_unif_pt.differentiableOn
      (Eventually.of_forall fun n ↦ (birkhoffOp_iterate_diff_and_bound hcd hq ha n).1 y) hU_open
  refine h_diff_map.congr fun ρ hρ ↦ ?_
  exact birkhoffFactorU_eq_map hcd hq ha (hU_sub hρ) x

/-- Holomorphicity of `ρ ↦ birkhoffBaseY q a c d ρ x` on `birkhoffUpperOpenDomain q a c d`. -/
theorem differentiableOn_birkhoffBaseY {q : ℝ → ℂ} {a : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) (x : ℝ) :
    DifferentiableOn ℂ (fun ρ ↦ birkhoffBaseY q a c d ρ x)
      (birkhoffUpperOpenDomain q a c d) := by
  have heq : (fun ρ ↦ birkhoffBaseY q a c d ρ x) =
      fun ρ ↦ Complex.exp (Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) *
        birkhoffFactorU q a c d ρ x := by
    ext ρ; exact birkhoffBaseY_def q a c d ρ x
  rw [heq]
  exact (((differentiable_id.const_mul Complex.I).mul_const a).mul_const
    ((x - c : ℝ) : ℂ)).cexp.differentiableOn.mul (differentiableOn_birkhoffFactorU hcd hq ha x)

/-- Holomorphicity of `ρ ↦ birkhoffBaseY' q a c d ρ x` on `birkhoffUpperOpenDomain q a c d` for
`x ∈ Icc c d`. -/
theorem differentiableOn_birkhoffBaseY' {q : ℝ → ℂ} {a : ℂ} {c d x : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) (hx : x ∈ Icc c d) :
    DifferentiableOn ℂ (fun ρ ↦ birkhoffBaseY' q a c d ρ x)
      (birkhoffUpperOpenDomain q a c d) := by
  set U := birkhoffUpperOpenDomain q a c d
  have hU_open : IsOpen U := isOpen_birkhoffUpperOpenDomain q a c d
  have hU_sub : U ⊆ birkhoffUpperDomain q a c d := birkhoffUpperOpenDomain_subset q a c d
  have hsub_cx : Icc c x ⊆ Icc c d := Icc_subset_Icc le_rfl hx.2
  have hsub_xd : Icc x d ⊆ Icc c d := Icc_subset_Icc hx.1 le_rfl
  obtain ⟨hq_cx, hq_xd⟩ := intervalIntegrable_split_cx_xd hcd hq hx
  have hexp_cont (z : ℂ) : Continuous
      (fun t : ℝ ↦ Complex.exp (2 * Complex.I * z * a * ((t - x : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
  have hI₁_diff : DifferentiableOn ℂ
      (fun ρ ↦ ∫ t in c..x, q t * birkhoffFactorU q a c d ρ t) U := by
    refine differentiableOn_intervalIntegral_of_dominated hU_open
      (fun ρ _ ↦ hq_cx.mul_continuousOn (birkhoffFactorU_continuous q a c d ρ).continuousOn)
      (fun t _ ↦ (differentiableOn_birkhoffFactorU hcd hq ha t).const_mul (q t))
      fun ρ₀ hρ₀ ↦ ?_
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open ρ₀ hρ₀
    have hsub_cball : closedBall ρ₀ (δ / 2) ⊆ U :=
      (closedBall_subset_ball (by linarith)).trans hδ_sub
    refine ⟨δ / 2, by positivity, hsub_cball, fun t ↦ (4 / 3 : ℝ) * ‖q t‖,
      hq_cx.norm.const_mul _, fun ρ hρ t ht ↦ ?_⟩
    rw [uIcc_of_le hx.1] at ht
    rw [norm_mul, mul_comm ‖q t‖]
    exact mul_le_mul_of_nonneg_right
      (norm_birkhoffFactorU_sub_one_le hcd hq ha (hU_sub (hsub_cball hρ)) (hsub_cx ht)).2
      (norm_nonneg _)
  have hI₂_diff : DifferentiableOn ℂ
      (fun ρ ↦ ∫ t in x..d,
        Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
          birkhoffFactorU q a c d ρ t) U := by
    refine differentiableOn_intervalIntegral_of_dominated hU_open
      (fun ρ _ ↦ (hq_xd.continuousOn_mul (hexp_cont ρ).continuousOn).mul_continuousOn
        (birkhoffFactorU_continuous q a c d ρ).continuousOn)
      (fun t _ ↦ ((((differentiable_id.const_mul (2 * Complex.I)).mul_const a).mul_const
        ((t - x : ℝ) : ℂ)).cexp.differentiableOn.mul_const (q t)).mul
          (differentiableOn_birkhoffFactorU hcd hq ha t))
      fun ρ₀ hρ₀ ↦ ?_
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open ρ₀ hρ₀
    have hsub_cball : closedBall ρ₀ (δ / 2) ⊆ U :=
      (closedBall_subset_ball (by linarith)).trans hδ_sub
    refine ⟨δ / 2, by positivity, hsub_cball, fun t ↦ (4 / 3 : ℝ) * ‖q t‖,
      hq_xd.norm.const_mul _, fun ρ hρ t ht ↦ ?_⟩
    rw [uIcc_of_le hx.2] at ht
    have hρ_U : ρ ∈ U := hsub_cball hρ
    have hexp_le : ‖Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ))‖ ≤ 1 :=
      norm_cexp_two_I_mul_le_one' (hU_sub hρ_U).1 ht.1
    have hu_le := (norm_birkhoffFactorU_sub_one_le hcd hq ha (hU_sub hρ_U) (hsub_xd ht)).2
    rw [norm_mul, norm_mul]
    calc ‖Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ))‖ * ‖q t‖ *
          ‖birkhoffFactorU q a c d ρ t‖
      ≤ 1 * ‖q t‖ * (4 / 3 : ℝ) := by gcongr
      _ = (4 / 3 : ℝ) * ‖q t‖ := by ring
  have hfac_diff : Differentiable ℂ
      (fun ρ ↦ Complex.I * ρ * a *
        Complex.exp (Complex.I * ρ * a * ((x - c : ℝ) : ℂ))) :=
    ((differentiable_id.const_mul Complex.I).mul_const a).mul
      ((((differentiable_id.const_mul Complex.I).mul_const a).mul_const ((x - c : ℝ) : ℂ)).cexp)
  have hinv_diff : DifferentiableOn ℂ (fun ρ ↦ (2 * Complex.I * ρ * a)⁻¹) U :=
    ((differentiable_id.const_mul (2 * Complex.I)).mul_const a).differentiableOn.inv
      fun ρ hρ ↦ (birkhoff_param_bounds hcd ha (hU_sub hρ)).2.1
  have heq : (fun ρ ↦ birkhoffBaseY' q a c d ρ x) =
      fun ρ ↦ Complex.I * ρ * a * Complex.exp (Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) *
        (1 + (2 * Complex.I * ρ * a)⁻¹ *
          ((∫ t in c..x, q t * birkhoffFactorU q a c d ρ t) -
            ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
              birkhoffFactorU q a c d ρ t)) := by
    ext ρ; exact birkhoffBaseY'_def q a c d ρ x
  rw [heq]
  exact hfac_diff.differentiableOn.mul
    ((differentiableOn_const 1).add (hinv_diff.mul (hI₁_diff.sub hI₂_diff)))

end Papers.arxiv_2402_05697
