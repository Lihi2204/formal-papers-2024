module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnord Maypaokha, Nabil Bedjaoui, Joaquim M.
   C. Correia, Michael Grinfeld, "Travelling waves in a dispersion-saturating diffusion
   equation", arXiv:2408.14631, https://arxiv.org/abs/2408.14631. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14631.SmallAlpha

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rigorous `\delta \to 0^+` Limit at Critical Saturation `\alpha = 1/2`

Appendix `\ref{three}` of `MBCG.tex` (`MBCG.tex:1596-1709`):

- Leading-order inner approximation `Z_0(v)` (`sideApproxZ0`, `MBCG.tex:1658`) and its
  well-definedness equivalence (`sideApproxZ0_nonneg_radicand_iff`, `MBCG.tex:1664-1673`);
- General `\alpha = 1/2` small-`\delta` limit
  `\lim_{\delta \to 0^+} \epsilon_{\min}(1/2, \delta) = \sup_{v \in (u_+, u_-]}
  (v - u_+)^{-1} \int_{u_+}^v |g|` (`tendsto_epsMin_half_at_zero`, `MBCG.tex:1596-1709`) via
  matched outer/inner barrier trapping;
- Quadratic flux specialization `\lim_{\delta \to 0^+} \epsilon_{\min}(1/2, \delta) = 3/8` for
  `f(v) = v^2 / 2`, `u_+ = 0`, `u_- = 2` (`tendsto_epsMin_half_quadratic`,
  `MBCG.tex:1600-1603, 1676-1679`).

## Main declarations

- `sideApproxZ0`, `sideApproxZ0_def`, `sideApproxZ0_apply`
- `sideApproxZ0_nonneg_radicand_iff`
- `tendsto_epsMin_half_at_zero`, `tendsto_epsMin_half_quadratic`

## Source correspondence

- `MBCG.tex`, Appendix `\ref{three}` (`arXiv:2408.14631`):
  - `MBCG.tex:1658`: `sideApproxZ0`.
  - `MBCG.tex:1664-1673`: `sideApproxZ0_nonneg_radicand_iff`.
  - `MBCG.tex:1596-1709`: `tendsto_epsMin_half_at_zero`.
  - `MBCG.tex:1600-1603, 1676-1679`: `tendsto_epsMin_half_quadratic`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2408_14631

section SideApproxRadicand

/-- Leading-order inner approximation
`Z_0(v) = \sqrt{2} \sqrt{\int_{u_+}^v g(s)\,ds + \epsilon (v - u_+)}` for `\alpha = 1/2`
(`MBCG.tex:1658`). -/
noncomputable def sideApproxZ0 (f : ℝ → ℝ) (uPlus uMinus ε v : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sqrt ((∫ s in uPlus..v, reactionG f uPlus uMinus s) + ε * (v - uPlus))

theorem sideApproxZ0_def (f : ℝ → ℝ) (uPlus uMinus ε : ℝ) :
    sideApproxZ0 f uPlus uMinus ε = fun v ↦
      Real.sqrt 2 *
        Real.sqrt ((∫ s in uPlus..v, reactionG f uPlus uMinus s) + ε * (v - uPlus)) := by
  unfold sideApproxZ0; rfl

@[simp, grind =]
theorem sideApproxZ0_apply (f : ℝ → ℝ) (uPlus uMinus ε v : ℝ) :
    sideApproxZ0 f uPlus uMinus ε v =
      Real.sqrt 2 *
        Real.sqrt ((∫ s in uPlus..v, reactionG f uPlus uMinus s) + ε * (v - uPlus)) := by
  unfold sideApproxZ0; rfl

private lemma integral_reactionG_eq_neg_integral_abs {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus v : ℝ} (hu : uPlus < uMinus)
    (hv : v ∈ Icc uPlus uMinus) :
    ∫ s in uPlus..v, reactionG f uPlus uMinus s =
      -∫ s in uPlus..v, |reactionG f uPlus uMinus s| := by
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hv.1] at hs
  have hs_le : reactionG f uPlus uMinus s ≤ 0 := by
    rcases eq_or_lt_of_le hs.1 with hs_eq | hs1
    · rw [← hs_eq, reactionG_uPlus hu.ne]
    · rcases eq_or_lt_of_le (hs.2.trans hv.2) with hs_eq | hs2
      · rw [hs_eq, reactionG_uMinus f uPlus uMinus]
      · exact (reactionG_neg_on_Ioo hf hf_pos hu ⟨hs1, hs2⟩).le
  rw [abs_of_nonpos hs_le, neg_neg]

/-- Well-definedness criterion for `Z_0` on `[u_+, u_-]` (`MBCG.tex:1664-1673`): the radicand
`\int_{u_+}^v g(s)\,ds + \epsilon (v - u_+)` is nonnegative throughout `[u_+, u_-]` if and only
if `sideApproxMaxIntegral f uPlus uMinus ≤ \epsilon`. -/
theorem sideApproxZ0_nonneg_radicand_iff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus ε : ℝ} (hu : uPlus < uMinus) :
    (∀ v ∈ Icc uPlus uMinus,
      0 ≤ (∫ s in uPlus..v, reactionG f uPlus uMinus s) + ε * (v - uPlus)) ↔
      sideApproxMaxIntegral f uPlus uMinus ≤ ε := by
  constructor
  · intro hrad
    rw [sideApproxMaxIntegral_def]
    refine csSup_le ⟨_, ⟨uMinus, ⟨hu, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv_cc : v ∈ Icc uPlus uMinus := ⟨hv.1.le, hv.2⟩
    have h0 := hrad v hv_cc
    rw [integral_reactionG_eq_neg_integral_abs hf hf_pos hu hv_cc] at h0
    have hdv : 0 < v - uPlus := sub_pos.mpr hv.1
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      ∫ s in uPlus..v, |reactionG f uPlus uMinus s| ≤ ε * (v - uPlus)) (one_div_nonneg.mpr hdv.le)
    have heq : (1 / (v - uPlus)) * (ε * (v - uPlus)) = ε := by field_simp [hdv.ne']
    linarith
  · intro hle v hv
    rcases eq_or_lt_of_le hv.1 with rfl | hv_gt
    · simp
    · have hmem : (1 / (v - uPlus)) * ∫ s in uPlus..v, |reactionG f uPlus uMinus s| ∈
          (fun w ↦ (1 / (w - uPlus)) * ∫ s in uPlus..w, |reactionG f uPlus uMinus s|) ''
            Ioc uPlus uMinus :=
        ⟨v, ⟨hv_gt, hv.2⟩, rfl⟩
      have hsup : (1 / (v - uPlus)) * ∫ s in uPlus..v, |reactionG f uPlus uMinus s| ≤
          sideApproxMaxIntegral f uPlus uMinus := by
        rw [sideApproxMaxIntegral_def]
        exact le_csSup (sideApproxMaxIntegral_bddAbove hf hu) hmem
      have hdv : 0 < v - uPlus := sub_pos.mpr hv_gt
      have hmul := mul_le_mul_of_nonneg_left (hsup.trans hle) hdv.le
      have heq : (v - uPlus) * ((1 / (v - uPlus)) *
          ∫ s in uPlus..v, |reactionG f uPlus uMinus s|) =
          ∫ s in uPlus..v, |reactionG f uPlus uMinus s| := by field_simp [hdv.ne']
      rw [heq] at hmul
      rw [integral_reactionG_eq_neg_integral_abs hf hf_pos hu hv]
      linarith

end SideApproxRadicand

section HalfAlphaBarriers

private lemma half_alpha_outer_barrier {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus r κ δ : ℝ} (hu : uPlus < uMinus)
    (hr : 0 < r) (hδ : 0 < δ)
    (hκ : let S := sideApproxMaxIntegral f uPlus uMinus
      let ε := S + r
      let ε₂ := S + r / 2
      ε₂ ^ 2 / (ε ^ 2 - ε₂ ^ 2) + 1 ≤ (r / 2) * κ) :
    let S := sideApproxMaxIntegral f uPlus uMinus
    let ε := S + r
    let ε₂ := S + r / 2
    let h_out : ℝ → ℝ := fun x ↦
      Real.sqrt (2 * ((∫ s in uPlus..x, reactionG f uPlus uMinus s) + ε₂ * (x - uPlus)) / δ)
    let h_out' : ℝ → ℝ := fun x ↦ (reactionG f uPlus uMinus x + ε₂) / (δ * h_out x)
    0 < κ ∧
    Continuous h_out ∧
    (∀ x ∈ Icc (uPlus + (κ / 2) * δ) uMinus, 1 ≤ h_out x) ∧
    (∀ x ∈ Ioo (uPlus + (κ / 2) * δ) uMinus, HasDerivAt h_out (h_out' x) x) ∧
    (∃ M_out > 0, ∀ x ∈ Ioo (uPlus + (κ / 2) * δ) uMinus, |h_out' x| ≤ M_out) ∧
    (∀ x ∈ Ioo (uPlus + (κ / 2) * δ) uMinus,
      δ * h_out' x * h_out x - reactionG f uPlus uMinus x ≤
        ε * rosenauFlux (1 / 2) (h_out x)) := by
  dsimp only
  set S : ℝ := sideApproxMaxIntegral f uPlus uMinus
  set ε : ℝ := S + r
  set ε₂ : ℝ := S + r / 2
  have hS_pos : 0 < S := sideApproxMaxIntegral_pos hf hf_pos hu
  have hε₂_pos : 0 < ε₂ := by positivity
  have hε_pos : 0 < ε := by positivity
  have hε_diff : 0 < ε ^ 2 - ε₂ ^ 2 := by
    have : ε₂ < ε := by dsimp only [ε, ε₂]; linarith
    nlinarith
  have hκ_pos : 0 < κ := by
    have hnn : 0 ≤ ε₂ ^ 2 / (ε ^ 2 - ε₂ ^ 2) := div_nonneg (sq_nonneg _) hε_diff.le
    have h1 : 1 ≤ (r / 2) * κ := by linarith
    nlinarith
  let h_out : ℝ → ℝ := fun x ↦
    Real.sqrt (2 * ((∫ s in uPlus..x, reactionG f uPlus uMinus s) + ε₂ * (x - uPlus)) / δ)
  let h_out' : ℝ → ℝ := fun x ↦ (reactionG f uPlus uMinus x + ε₂) / (δ * h_out x)
  have hg_cont : Continuous (reactionG f uPlus uMinus) :=
    (contDiff_reactionG hf uPlus uMinus).continuous
  have h_out_cont : Continuous h_out := by
    refine Real.continuous_sqrt.comp ?_
    refine ((continuous_const.mul ?_).div_const δ)
    refine (intervalIntegral.continuous_primitive
      (fun a b ↦ hg_cont.intervalIntegrable a b) uPlus).add ?_
    exact continuous_const.mul (continuous_id.sub continuous_const)
  have hrad_ge : ∀ x ∈ Icc (uPlus + (κ / 2) * δ) uMinus,
      (r / 2) * κ ≤ 2 * ((∫ s in uPlus..x, reactionG f uPlus uMinus s) + ε₂ * (x - uPlus)) / δ :=
    fun x hx ↦ by
      have hx_cc : x ∈ Icc uPlus uMinus := ⟨by nlinarith [hx.1], hx.2⟩
      have hnonneg := (sideApproxZ0_nonneg_radicand_iff hf hf_pos hu (ε := S)).mpr le_rfl x hx_cc
      have hq_ge : (r / 2) * ((κ / 2) * δ) ≤
          (∫ s in uPlus..x, reactionG f uPlus uMinus s) + ε₂ * (x - uPlus) := by
        have hdx : (κ / 2) * δ ≤ x - uPlus := by linarith [hx.1]
        have hmul : (r / 2) * ((κ / 2) * δ) ≤ (r / 2) * (x - uPlus) :=
          mul_le_mul_of_nonneg_left hdx (by positivity)
        have heq : (∫ s in uPlus..x, reactionG f uPlus uMinus s) + ε₂ * (x - uPlus) =
            ((∫ s in uPlus..x, reactionG f uPlus uMinus s) + S * (x - uPlus)) +
              (r / 2) * (x - uPlus) := by
          dsimp only [ε₂]; ring
        linarith
      have hdiv := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq_ge (by norm_num : (0 : ℝ) ≤ 2)) hδ.le
      have heq : 2 * ((r / 2) * ((κ / 2) * δ)) / δ = (r / 2) * κ := by
        field_simp [hδ.ne']
      linarith
  have hh_ge1 : ∀ x ∈ Icc (uPlus + (κ / 2) * δ) uMinus, 1 ≤ h_out x := fun x hx ↦ by
    have hnn : 0 ≤ ε₂ ^ 2 / (ε ^ 2 - ε₂ ^ 2) := div_nonneg (sq_nonneg _) hε_diff.le
    have h1 : (1 : ℝ) ^ 2 ≤ 2 * ((∫ s in uPlus..x, reactionG f uPlus uMinus s) +
        ε₂ * (x - uPlus)) / δ := by
      linarith [hrad_ge x hx]
    exact Real.le_sqrt_of_sq_le h1
  have hh_deriv : ∀ x ∈ Ioo (uPlus + (κ / 2) * δ) uMinus, HasDerivAt h_out (h_out' x) x :=
    fun x hx ↦ by
      have hx_cc : x ∈ Icc (uPlus + (κ / 2) * δ) uMinus := ⟨hx.1.le, hx.2.le⟩
      have hh_pos : 0 < h_out x := lt_of_lt_of_le zero_lt_one (hh_ge1 x hx_cc)
      have hrad_pos : 0 < 2 * ((∫ s in uPlus..x, reactionG f uPlus uMinus s) +
          ε₂ * (x - uPlus)) / δ := by
        have hnn : 0 ≤ ε₂ ^ 2 / (ε ^ 2 - ε₂ ^ 2) := div_nonneg (sq_nonneg _) hε_diff.le
        linarith [hrad_ge x hx_cc]
      have hd_int : HasDerivAt (fun t ↦ ∫ s in uPlus..t, reactionG f uPlus uMinus s)
          (reactionG f uPlus uMinus x) x :=
        (hg_cont.integral_hasStrictDerivAt uPlus x).hasDerivAt
      have hd_lin : HasDerivAt (fun t ↦ ε₂ * (t - uPlus)) ε₂ x := by
        simpa using ((hasDerivAt_id x).sub_const uPlus).const_mul ε₂
      have hd_rad : HasDerivAt (fun t ↦ 2 * ((∫ s in uPlus..t, reactionG f uPlus uMinus s) +
            ε₂ * (t - uPlus)) / δ)
          (2 * (reactionG f uPlus uMinus x + ε₂) / δ) x :=
        (((hd_int.add hd_lin).const_mul 2).div_const δ)
      refine (hd_rad.sqrt hrad_pos.ne').congr_deriv ?_
      dsimp only [h_out', h_out]
      field_simp [hδ.ne', hh_pos.ne']
  obtain ⟨M_g, hMg⟩ := isCompact_Icc.bddAbove_image hg_cont.abs.continuousOn
  have hM_out : ∃ M_out > 0, ∀ x ∈ Ioo (uPlus + (κ / 2) * δ) uMinus, |h_out' x| ≤ M_out := by
    refine ⟨(max M_g 0 + ε₂) / δ + 1, by positivity, fun x hx ↦ ?_⟩
    have hx_cc : x ∈ Icc (uPlus + (κ / 2) * δ) uMinus := ⟨hx.1.le, hx.2.le⟩
    have hx_u : x ∈ Icc uPlus uMinus := ⟨by nlinarith [hx.1], hx.2.le⟩
    have hh1 : 1 ≤ h_out x := hh_ge1 x hx_cc
    have hg_le : |reactionG f uPlus uMinus x| ≤ max M_g 0 :=
      (hMg ⟨x, hx_u, rfl⟩).trans (le_max_left _ _)
    have hnum_le : |reactionG f uPlus uMinus x + ε₂| ≤ max M_g 0 + ε₂ := by
      calc |reactionG f uPlus uMinus x + ε₂|
          ≤ |reactionG f uPlus uMinus x| + |ε₂| := abs_add_le _ _
        _ = |reactionG f uPlus uMinus x| + ε₂ := by rw [abs_of_pos hε₂_pos]
        _ ≤ max M_g 0 + ε₂ := by linarith
    have hden_ge : δ ≤ δ * h_out x := by nlinarith
    have hden_pos : 0 < δ * h_out x := mul_pos hδ (by linarith)
    dsimp only [h_out']
    rw [abs_div, abs_of_pos hden_pos]
    calc |reactionG f uPlus uMinus x + ε₂| / (δ * h_out x)
        ≤ (max M_g 0 + ε₂) / (δ * h_out x) := div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ ≤ (max M_g 0 + ε₂) / δ := div_le_div_of_nonneg_left (by positivity) hδ hden_ge
      _ ≤ (max M_g 0 + ε₂) / δ + 1 := by linarith
  refine ⟨hκ_pos, h_out_cont, hh_ge1, hh_deriv, hM_out, fun x hx ↦ ?_⟩
  have hx_cc : x ∈ Icc (uPlus + (κ / 2) * δ) uMinus := ⟨hx.1.le, hx.2.le⟩
  have hh_pos : 0 < h_out x := lt_of_lt_of_le zero_lt_one (hh_ge1 x hx_cc)
  have hrad_nn : 0 ≤ 2 * ((∫ s in uPlus..x, reactionG f uPlus uMinus s) +
      ε₂ * (x - uPlus)) / δ := by
    have hnn : 0 ≤ ε₂ ^ 2 / (ε ^ 2 - ε₂ ^ 2) := div_nonneg (sq_nonneg _) hε_diff.le
    linarith [hrad_ge x hx_cc]
  have hsq : h_out x ^ 2 = 2 * ((∫ s in uPlus..x, reactionG f uPlus uMinus s) +
      ε₂ * (x - uPlus)) / δ := Real.sq_sqrt hrad_nn
  have hlhs : δ * h_out' x * h_out x - reactionG f uPlus uMinus x = ε₂ := by
    dsimp only [h_out']
    field_simp [hδ.ne', hh_pos.ne']
    ring
  rw [hlhs, rosenauFlux_apply, ← Real.sqrt_eq_rpow]
  have hsq_ge : ε₂ ^ 2 / (ε ^ 2 - ε₂ ^ 2) ≤ h_out x ^ 2 := by linarith [hrad_ge x hx_cc]
  have hmul : ε₂ ^ 2 ≤ (ε ^ 2 - ε₂ ^ 2) * h_out x ^ 2 := by
    linarith [(div_le_iff₀ hε_diff).mp hsq_ge]
  have hsq_ineq : ε₂ ^ 2 * (1 + h_out x ^ 2) ≤ ε ^ 2 * h_out x ^ 2 := by linarith
  have hrt_le : Real.sqrt (ε₂ ^ 2 * (1 + h_out x ^ 2)) ≤ Real.sqrt (ε ^ 2 * h_out x ^ 2) :=
    Real.sqrt_le_sqrt hsq_ineq
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε₂_pos.le,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε_pos.le, Real.sqrt_sq hh_pos.le] at hrt_le
  have hden_pos : 0 < Real.sqrt (1 + h_out x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hdiv : ε₂ ≤ ε * h_out x / Real.sqrt (1 + h_out x ^ 2) := (le_div_iff₀ hden_pos).mpr hrt_le
  linarith [show ε * (h_out x / Real.sqrt (1 + h_out x ^ 2)) =
    ε * h_out x / Real.sqrt (1 + h_out x ^ 2) by ring]

private lemma half_alpha_inner_barrier {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus r κ δ M_g' : ℝ}
    (hu : uPlus < uMinus) (hr : 0 < r) (hκ : 0 < κ) (hδ : 0 < δ) (hMg'_pos : 0 < M_g')
    (hMg' : ∀ x ∈ Icc uPlus uMinus, |deriv (reactionG f uPlus uMinus) x| ≤ M_g')
    (hδ_u : uPlus + 2 * κ * δ < uMinus)
    (hδ_bd : let S := sideApproxMaxIntegral f uPlus uMinus
      let ε := S + r
      let ε₁ := S + 3 * r / 4
      let U_max := 1 + 4 * ε₁ * κ
      let C_u := Real.sqrt U_max * (Real.sqrt U_max + 1)
      δ ≤ 2 * (ε - ε₁) * ε₁ / (C_u * M_g')) :
    let S := sideApproxMaxIntegral f uPlus uMinus
    let ε := S + r
    let ε₁ := S + 3 * r / 4
    let h_in : ℝ → ℝ := fun x ↦ Real.sqrt (1 + 2 * ε₁ * (x - uPlus) / δ) - 1
    let h_in' : ℝ → ℝ := fun x ↦ ε₁ / (δ * Real.sqrt (1 + 2 * ε₁ * (x - uPlus) / δ))
    h_in uPlus = 0 ∧
    Continuous h_in ∧
    (∀ x ∈ Ioo uPlus (uPlus + 2 * κ * δ), HasDerivAt h_in (h_in' x) x) ∧
    (∀ x ∈ Ioo uPlus (uPlus + 2 * κ * δ), |h_in' x| ≤ ε₁ / δ) ∧
    (∀ x ∈ Ioo uPlus (uPlus + 2 * κ * δ),
      δ * h_in' x * h_in x - reactionG f uPlus uMinus x ≤
        ε * rosenauFlux (1 / 2) (h_in x)) := by
  dsimp only
  set S : ℝ := sideApproxMaxIntegral f uPlus uMinus
  set ε : ℝ := S + r
  set ε₁ : ℝ := S + 3 * r / 4
  set U_max : ℝ := 1 + 4 * ε₁ * κ
  set C_u : ℝ := Real.sqrt U_max * (Real.sqrt U_max + 1)
  have hS_pos : 0 < S := sideApproxMaxIntegral_pos hf hf_pos hu
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε_diff : 0 < ε - ε₁ := by dsimp only [ε, ε₁]; linarith
  have hU_pos : 0 < U_max := by positivity
  have hCu_pos : 0 < C_u := by positivity
  let R : ℝ → ℝ := fun x ↦ 1 + 2 * ε₁ * (x - uPlus) / δ
  let h_in : ℝ → ℝ := fun x ↦ Real.sqrt (R x) - 1
  let h_in' : ℝ → ℝ := fun x ↦ ε₁ / (δ * Real.sqrt (R x))
  have hh0 : h_in uPlus = 0 := by simp [h_in, R]
  have hh_cont : Continuous h_in :=
    (Real.continuous_sqrt.comp
      (continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).div_const
        δ))).sub continuous_const
  have hh_deriv : ∀ x ∈ Ioo uPlus (uPlus + 2 * κ * δ), HasDerivAt h_in (h_in' x) x :=
    fun x hx ↦ by
      have hR_gt : 1 < R x := by
        have : 0 < 2 * ε₁ * (x - uPlus) / δ :=
          div_pos (mul_pos (by positivity) (sub_pos.mpr hx.1)) hδ
        dsimp only [R]; linarith
      have hd_R : HasDerivAt R (2 * ε₁ / δ) x := by
        simpa [R] using
          ((((hasDerivAt_id x).sub_const uPlus).const_mul (2 * ε₁)).div_const δ).const_add (1 : ℝ)
      refine ((hd_R.sqrt (by linarith)).sub_const 1).congr_deriv ?_
      have hrt_ne : Real.sqrt (R x) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      dsimp only [h_in']
      field_simp [hδ.ne', hrt_ne]
  have hh_bd : ∀ x ∈ Ioo uPlus (uPlus + 2 * κ * δ), |h_in' x| ≤ ε₁ / δ := fun x hx ↦ by
    have hR_ge1 : 1 ≤ R x := by
      have : 0 ≤ 2 * ε₁ * (x - uPlus) / δ :=
        div_nonneg (mul_nonneg (by positivity) (sub_pos.mpr hx.1).le) hδ.le
      dsimp only [R]; linarith
    have hrt_ge1 : 1 ≤ Real.sqrt (R x) := Real.le_sqrt_of_sq_le (by linarith)
    have hden_ge : δ ≤ δ * Real.sqrt (R x) := by nlinarith
    have hden_pos : 0 < δ * Real.sqrt (R x) := mul_pos hδ (by linarith)
    dsimp only [h_in']
    rw [abs_of_pos (div_pos hε₁_pos hden_pos)]
    exact div_le_div_of_nonneg_left hε₁_pos.le hδ hden_ge
  refine ⟨hh0, hh_cont, hh_deriv, hh_bd, fun x hx ↦ ?_⟩
  have hR_gt1 : 1 < R x := by
    have : 0 < 2 * ε₁ * (x - uPlus) / δ := div_pos (mul_pos (by positivity) (sub_pos.mpr hx.1)) hδ
    dsimp only [R]; linarith
  have hR_le_U : R x ≤ U_max := by
    have hdx : x - uPlus ≤ 2 * κ * δ := by linarith [hx.2]
    have h1 : 2 * ε₁ * (x - uPlus) / δ ≤ 2 * ε₁ * (2 * κ * δ) / δ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdx (by positivity)) hδ.le
    have h2 : 2 * ε₁ * (2 * κ * δ) / δ = 4 * ε₁ * κ := by field_simp [hδ.ne']; ring
    dsimp only [R, U_max]; linarith
  have hrt_gt1 : 1 < Real.sqrt (R x) := (Real.sqrt_lt_sqrt zero_le_one hR_gt1).trans_eq' (by simp)
  have hrt_le_U : Real.sqrt (R x) ≤ Real.sqrt U_max := Real.sqrt_le_sqrt hR_le_U
  have hh_pos : 0 < h_in x := by dsimp only [h_in]; linarith
  have hsq_R : Real.sqrt (R x) ^ 2 = R x := Real.sq_sqrt (by linarith)
  have h1h_le_R : 1 + h_in x ^ 2 ≤ R x := by
    dsimp only [h_in]
    nlinarith [hrt_gt1, hsq_R]
  have hrt_1h_le : Real.sqrt (1 + h_in x ^ 2) ≤ Real.sqrt (R x) := Real.sqrt_le_sqrt h1h_le_R
  have hrt_1h_pos : 0 < Real.sqrt (1 + h_in x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hflux_ge : h_in x / Real.sqrt (R x) ≤ rosenauFlux (1 / 2) (h_in x) := by
    rw [rosenauFlux_apply, ← Real.sqrt_eq_rpow]
    exact div_le_div_of_nonneg_left hh_pos.le hrt_1h_pos hrt_1h_le
  have hderiv_mul : δ * h_in' x * h_in x = ε₁ * (h_in x / Real.sqrt (R x)) := by
    dsimp only [h_in']
    have hrt_ne : Real.sqrt (R x) ≠ 0 := (by linarith : 0 < Real.sqrt (R x)).ne'
    field_simp [hδ.ne', hrt_ne]
  have hconj : h_in x * (Real.sqrt (R x) + 1) = 2 * ε₁ * (x - uPlus) / δ := by
    have h1 : (Real.sqrt (R x) - 1) * (Real.sqrt (R x) + 1) = R x - 1 := by linarith [hsq_R]
    dsimp only [h_in, R] at h1 ⊢
    linarith
  have hden_Cu : Real.sqrt (R x) * (Real.sqrt (R x) + 1) ≤ C_u := by
    dsimp only [C_u]
    nlinarith [hrt_le_U, hrt_gt1]
  have hden_pos : 0 < Real.sqrt (R x) * (Real.sqrt (R x) + 1) := by positivity
  have hfrac_ge : (2 * ε₁ / (δ * C_u)) * (x - uPlus) ≤ h_in x / Real.sqrt (R x) := by
    have heq1 : h_in x / Real.sqrt (R x) =
        (2 * ε₁ * (x - uPlus) / δ) / (Real.sqrt (R x) * (Real.sqrt (R x) + 1)) := by
      have hrt_ne : Real.sqrt (R x) ≠ 0 := (by linarith : 0 < Real.sqrt (R x)).ne'
      have hrt1_ne : Real.sqrt (R x) + 1 ≠ 0 := by linarith
      rw [← hconj]
      field_simp [hrt_ne, hrt1_ne]
    have heq2 : (2 * ε₁ / (δ * C_u)) * (x - uPlus) = (2 * ε₁ * (x - uPlus) / δ) / C_u := by
      field_simp [hδ.ne', hCu_pos.ne']
    rw [heq1, heq2]
    exact div_le_div_of_nonneg_left (by positivity [sub_pos.mpr hx.1]) hden_pos hden_Cu
  have hg_lower : -M_g' * (x - uPlus) ≤ reactionG f uPlus uMinus x := by
    have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
    have hg_cont : Continuous (reactionG f uPlus uMinus) :=
      (contDiff_reactionG hf uPlus uMinus).continuous
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (reactionG f uPlus uMinus)
      (deriv (reactionG f uPlus uMinus)) hx.1 hg_cont.continuousOn fun y _ ↦ by
        rw [deriv_reactionG hf1]; exact hasDerivAt_reactionG hf1 uPlus uMinus y
    have hξ_cc : ξ ∈ Icc uPlus uMinus := ⟨hξ_mem.1.le, (hξ_mem.2.trans hx.2).le.trans hδ_u.le⟩
    have hder_ge : -M_g' ≤ deriv (reactionG f uPlus uMinus) ξ := (abs_le.mp (hMg' ξ hξ_cc)).1
    have hdx_pos : 0 < x - uPlus := sub_pos.mpr hx.1
    have hmul : -M_g' * (x - uPlus) ≤
        ((reactionG f uPlus uMinus x - reactionG f uPlus uMinus uPlus) / (x - uPlus)) *
          (x - uPlus) :=
      mul_le_mul_of_nonneg_right (by linarith) hdx_pos.le
    rw [div_mul_cancel₀ _ hdx_pos.ne', reactionG_uPlus hu.ne, sub_zero] at hmul
    exact hmul
  have hconst_ge : M_g' ≤ (ε - ε₁) * (2 * ε₁ / (δ * C_u)) := by
    have h1 : δ * (C_u * M_g') ≤ 2 * (ε - ε₁) * ε₁ := (le_div_iff₀ (by positivity)).mp hδ_bd
    have h2 : M_g' * (δ * C_u) ≤ (ε - ε₁) * (2 * ε₁) := by linarith
    have h3 : M_g' ≤ ((ε - ε₁) * (2 * ε₁)) / (δ * C_u) := (le_div_iff₀ (by positivity)).mpr h2
    linarith [show (ε - ε₁) * (2 * ε₁ / (δ * C_u)) = ((ε - ε₁) * (2 * ε₁)) / (δ * C_u) by ring]
  have hdiff_ge : M_g' * (x - uPlus) ≤ (ε - ε₁) * (h_in x / Real.sqrt (R x)) := by
    have hdx_nn : 0 ≤ x - uPlus := (sub_pos.mpr hx.1).le
    calc M_g' * (x - uPlus)
        ≤ (ε - ε₁) * (2 * ε₁ / (δ * C_u)) * (x - uPlus) :=
          mul_le_mul_of_nonneg_right hconst_ge hdx_nn
      _ = (ε - ε₁) * ((2 * ε₁ / (δ * C_u)) * (x - uPlus)) := by ring
      _ ≤ (ε - ε₁) * (h_in x / Real.sqrt (R x)) :=
          mul_le_mul_of_nonneg_left hfrac_ge hε_diff.le
  have hε_pos : 0 < ε := by positivity
  have hflux_diff : (ε - ε₁) * (h_in x / Real.sqrt (R x)) ≤
      ε * rosenauFlux (1 / 2) (h_in x) - δ * h_in' x * h_in x := by
    have hm := mul_le_mul_of_nonneg_left hflux_ge hε_pos.le
    linarith [hderiv_mul]
  linarith

private lemma exists_monotoneTW_half_of_add {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus r : ℝ} (hu : uPlus < uMinus)
    (hr : 0 < r) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      IsMonotoneTravellingWave f uPlus uMinus (1 / 2) δ
        (sideApproxMaxIntegral f uPlus uMinus + r) := by
  set S : ℝ := sideApproxMaxIntegral f uPlus uMinus
  set ε : ℝ := S + r
  set ε₂ : ℝ := S + r / 2
  set ε₁ : ℝ := S + 3 * r / 4
  have hS_pos : 0 < S := sideApproxMaxIntegral_pos hf hf_pos hu
  have hε₂_pos : 0 < ε₂ := by positivity
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε_pos : 0 < ε := by positivity
  have hε_diff2 : 0 < ε ^ 2 - ε₂ ^ 2 := by
    have : ε₂ < ε := by dsimp only [ε, ε₂]; linarith
    nlinarith
  have hε₁₂ : 0 < ε₁ - ε₂ := by dsimp only [ε₁, ε₂]; linarith
  have hε_1 : 0 < ε - ε₁ := by dsimp only [ε, ε₁]; linarith
  set κ : ℝ := max (2 * (ε₂ ^ 2 / (ε ^ 2 - ε₂ ^ 2) + 1) / r) (2 * ε₂ / (ε₁ - ε₂) ^ 2 + 1)
  have hκ_out : ε₂ ^ 2 / (ε ^ 2 - ε₂ ^ 2) + 1 ≤ (r / 2) * κ := by
    have hle : 2 * (ε₂ ^ 2 / (ε ^ 2 - ε₂ ^ 2) + 1) / r ≤ κ := le_max_left _ _
    have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ r / 2)
    have heq : (r / 2) * (2 * (ε₂ ^ 2 / (ε ^ 2 - ε₂ ^ 2) + 1) / r) =
        ε₂ ^ 2 / (ε ^ 2 - ε₂ ^ 2) + 1 := by field_simp [hr.ne']
    linarith
  have hκ_match : 2 * ε₂ / (ε₁ - ε₂) ^ 2 + 1 ≤ κ := le_max_right _ _
  have hκ_pos : 0 < κ := by
    have : 0 < 2 * ε₂ / (ε₁ - ε₂) ^ 2 + 1 := by positivity
    linarith
  set U_max : ℝ := 1 + 4 * ε₁ * κ
  set C_u : ℝ := Real.sqrt U_max * (Real.sqrt U_max + 1)
  have hg'_cont : Continuous (fun x ↦ |deriv (reactionG f uPlus uMinus) x|) :=
    ((contDiff_reactionG hf uPlus uMinus).continuous_deriv (by norm_num)).abs
  obtain ⟨M_raw, hM_raw⟩ := isCompact_Icc.bddAbove_image hg'_cont.continuousOn
  set M_g' : ℝ := max M_raw 1
  have hMg'_pos : 0 < M_g' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMg'_bd : ∀ x ∈ Icc uPlus uMinus, |deriv (reactionG f uPlus uMinus) x| ≤ M_g' :=
    fun x hx ↦ (hM_raw ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  set δ₀ : ℝ := min ((uMinus - uPlus) / (2 * κ)) (2 * (ε - ε₁) * ε₁ / (C_u * M_g'))
  have hU_pos : 0 < U_max := by positivity
  have hCu_pos : 0 < C_u := by positivity
  have hδ₀_pos : 0 < δ₀ :=
    lt_min (div_pos (sub_pos.mpr hu) (by positivity)) (div_pos (by positivity) (by positivity))
  refine ⟨δ₀, hδ₀_pos, fun δ hδ_mem ↦ ?_⟩
  have hδ : 0 < δ := hδ_mem.1
  have hδ_u : uPlus + 2 * κ * δ < uMinus := by
    have h1 : δ < (uMinus - uPlus) / (2 * κ) := hδ_mem.2.trans_le (min_le_left _ _)
    have h2 : 2 * κ * δ < uMinus - uPlus := by
      have hm := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 * κ)
      rwa [mul_div_cancel₀ _ (by positivity)] at hm
    linarith
  have hδ_u_half : uPlus + (κ / 2) * δ < uMinus := by nlinarith
  have hδ_bd : δ ≤ 2 * (ε - ε₁) * ε₁ / (C_u * M_g') :=
    (hδ_mem.2.trans_le (min_le_right _ _)).le
  obtain ⟨_, hout_cont, hout_ge1, hout_deriv, ⟨M_out, _, hout_bd⟩, hout_bar⟩ :=
    half_alpha_outer_barrier hf hf_pos hu hr hδ hκ_out
  obtain ⟨hin_0, hin_cont, hin_deriv, hin_bd, hin_bar⟩ :=
    half_alpha_inner_barrier hf hf_pos hu hr hκ_pos hδ hMg'_pos hMg'_bd hδ_u hδ_bd
  let h_out : ℝ → ℝ := fun x ↦
    Real.sqrt (2 * ((∫ s in uPlus..x, reactionG f uPlus uMinus s) + ε₂ * (x - uPlus)) / δ)
  let h_in : ℝ → ℝ := fun x ↦ Real.sqrt (1 + 2 * ε₁ * (x - uPlus) / δ) - 1
  set v_m : ℝ := uPlus + κ * δ
  have hv_m_lo : uPlus + (κ / 2) * δ < v_m := by nlinarith
  have hv_m_hi : v_m < uPlus + 2 * κ * δ := by nlinarith
  have hv_m_gt : uPlus < v_m := by nlinarith
  have hv_m_lt : v_m < uMinus := hv_m_hi.trans hδ_u
  have hmatch : h_out v_m ≤ h_in v_m := by
    have hint_le : ∫ s in uPlus..v_m, reactionG f uPlus uMinus s ≤ 0 := by
      rw [integral_reactionG_eq_neg_integral_abs hf hf_pos hu ⟨hv_m_gt.le, hv_m_lt.le⟩]
      have hnn : 0 ≤ ∫ s in uPlus..v_m, |reactionG f uPlus uMinus s| :=
        intervalIntegral.integral_nonneg hv_m_gt.le fun _ _ ↦ abs_nonneg _
      linarith
    have hout_rad_le :
        2 * ((∫ s in uPlus..v_m, reactionG f uPlus uMinus s) + ε₂ * (v_m - uPlus)) / δ ≤
          2 * ε₂ * κ := by
      have hsub : v_m - uPlus = κ * δ := by dsimp only [v_m]; ring
      have h1 : 2 * ((∫ s in uPlus..v_m, reactionG f uPlus uMinus s) + ε₂ * (v_m - uPlus)) ≤
          2 * (ε₂ * (κ * δ)) := by linarith
      have h2 := div_le_div_of_nonneg_right h1 hδ.le
      have heq : 2 * (ε₂ * (κ * δ)) / δ = 2 * ε₂ * κ := by field_simp [hδ.ne']
      linarith
    have hout_le : h_out v_m ≤ Real.sqrt (2 * ε₂ * κ) := Real.sqrt_le_sqrt hout_rad_le
    have hin_eq : h_in v_m = Real.sqrt (1 + 2 * ε₁ * κ) - 1 := by
      have heq : 1 + 2 * ε₁ * (v_m - uPlus) / δ = 1 + 2 * ε₁ * κ := by
        dsimp only [v_m]; field_simp [hδ.ne']; ring
      dsimp only [h_in]; rw [heq]
    have hκ_sq : 2 * ε₂ * κ ≤ ((ε₁ - ε₂) * κ) ^ 2 := by
      have h1 : 2 * ε₂ / (ε₁ - ε₂) ^ 2 ≤ κ := by linarith
      have h2 : 2 * ε₂ ≤ (ε₁ - ε₂) ^ 2 * κ := by
        linarith [(div_le_iff₀ (sq_pos_of_pos hε₁₂)).mp h1]
      have h3 := mul_le_mul_of_nonneg_right h2 hκ_pos.le
      linarith
    have hrt_le : Real.sqrt (2 * ε₂ * κ) ≤ (ε₁ - ε₂) * κ := by
      calc Real.sqrt (2 * ε₂ * κ) ≤ Real.sqrt (((ε₁ - ε₂) * κ) ^ 2) := Real.sqrt_le_sqrt hκ_sq
        _ = (ε₁ - ε₂) * κ := Real.sqrt_sq (mul_nonneg hε₁₂.le hκ_pos.le)
    have hsq_match : (1 + Real.sqrt (2 * ε₂ * κ)) ^ 2 ≤ 1 + 2 * ε₁ * κ := by
      have hr2 : Real.sqrt (2 * ε₂ * κ) ^ 2 = 2 * ε₂ * κ :=
        Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε₂_pos.le) hκ_pos.le)
      nlinarith
    have hrt_match : 1 + Real.sqrt (2 * ε₂ * κ) ≤ Real.sqrt (1 + 2 * ε₁ * κ) := by
      calc 1 + Real.sqrt (2 * ε₂ * κ)
          = Real.sqrt ((1 + Real.sqrt (2 * ε₂ * κ)) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (1 + 2 * ε₁ * κ) := Real.sqrt_le_sqrt hsq_match
    linarith
  obtain ⟨γ₀, hγ₀_d, hγ₀_lim, hγ₀_mem, _⟩ :=
    exists_unstableTail_uMinus hf hf_pos hu (α := 1 / 2) (by norm_num) hδ hε_pos.le
  have hout_um : 1 ≤ h_out uMinus := hout_ge1 uMinus ⟨hδ_u_half.le, le_rfl⟩
  have hlim_out : Tendsto (fun t ↦ -h_out (γ₀ t).1) atBot (𝓝 (-h_out uMinus)) :=
    (hout_cont.continuousAt.neg).tendsto.comp (continuous_fst.continuousAt.tendsto.comp hγ₀_lim)
  have hev_init : ∀ᶠ t in atBot,
      v_m < (γ₀ t).1 ∧ -h_out (γ₀ t).1 < -1 / 2 ∧ -1 / 2 < (γ₀ t).2 :=
    ((continuous_fst.continuousAt.tendsto.comp hγ₀_lim).eventually (Ioi_mem_nhds hv_m_lt)).and
      ((hlim_out.eventually (Iio_mem_nhds (by linarith : -h_out uMinus < -1 / 2))).and
        ((continuous_snd.continuousAt.tendsto.comp hγ₀_lim).eventually
          (Ioi_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0))))
  obtain ⟨T_s, hT_s⟩ := (hev_init.and (eventually_le_atBot 0)).exists
  obtain ⟨hγ_tail_d, hγ_tail_lim, hγ_tail_mem⟩ :=
    unstableTail_shift hT_s.2 hγ₀_d hγ₀_lim hγ₀_mem
  let γ_tail : ℝ → ℝ × ℝ := fun t ↦ γ₀ (t + T_s)
  have htail_v0 : v_m < (γ_tail 0).1 := by simpa [γ_tail] using hT_s.1.1
  have htail_w0 : -h_out (γ_tail 0).1 ≤ (γ_tail 0).2 := by
    dsimp only [γ_tail]; rw [zero_add]; linarith [hT_s.1.2.1, hT_s.1.2.2]
  refine exists_monotoneTW_of_compact_trapping hf hf_pos hu (by norm_num) hδ hε_pos.le
    hγ_tail_d hγ_tail_lim hγ_tail_mem ?_
  intro T γ hT hγ_0 hγ_d hγ_mem hlim1
  have hγ_cont : ContinuousOn γ (Ico 0 T) := fun t ht ↦
    ((hγ_d t ht).continuousWithinAt).mono fun s hs ↦ hs.1
  have hanti_γ : StrictAntiOn (fun t ↦ (γ t).1) (Ico 0 T) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 T)
      (continuous_fst.comp_continuousOn hγ_cont) fun t ht ↦ ?_
    rw [interior_Ico] at ht
    have hd_at := (hγ_d t ⟨ht.1.le, ht.2⟩).hasDerivAt (Ici_mem_nhds ht.1)
    have hd1 : HasDerivAt (fun s ↦ (γ s).1) (γ t).2 t := by
      have hc := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t hd_at
      change HasDerivAt (fun s ↦ (γ s).1) (twSysField f uPlus uMinus (1 / 2) δ ε (γ t)).1 t at hc
      simpa only [twSysField_apply] using hc
    rw [hd1.deriv]
    exact (hγ_mem t ⟨ht.1.le, ht.2⟩).2
  obtain ⟨t_near, ht_near, ht_near_lt⟩ :=
    ((hlim1.eventually (Iio_mem_nhds hv_m_gt)).and (Ioo_mem_nhdsLT hT)).exists
  have h0_le : v_m ≤ (Prod.fst ∘ γ) 0 := by
    dsimp only [Function.comp_apply]
    rw [hγ_0]
    exact (show v_m ≤ (γ_tail 0).1 from htail_v0.le)
  obtain ⟨t_m, ht_m_mem, ht_m_eq⟩ := intermediate_value_Icc' ht_near_lt.1.le
    (continuous_fst.comp_continuousOn (hγ_cont.mono (Icc_subset_Ico_right ht_near_lt.2)))
    ⟨ht_near.le, h0_le⟩
  change (γ t_m).1 = v_m at ht_m_eq
  have ht_m_pos : 0 < t_m := lt_of_le_of_ne ht_m_mem.1 fun heq ↦ by
    rw [← heq, hγ_0] at ht_m_eq
    dsimp only [γ_tail] at htail_v0
    linarith [htail_v0]
  have ht_m_lt : t_m < T := ht_m_mem.2.trans_lt ht_near_lt.2
  have hv_mem_left : ∀ t ∈ Ico 0 t_m, (γ t).1 ∈ Ioo (uPlus + (κ / 2) * δ) uMinus :=
    fun t ht ↦ by
      have hlt := hanti_γ ⟨ht.1, ht.2.trans ht_m_lt⟩ ⟨ht_m_pos.le, ht_m_lt⟩ ht.2
      dsimp only at hlt; rw [ht_m_eq] at hlt
      exact ⟨hv_m_lo.trans hlt, (hγ_mem t ⟨ht.1, ht.2.trans ht_m_lt⟩).1.2⟩
  have htrap_1 := trap_above_barrier (by norm_num) hδ hε_pos.le ht_m_pos hout_deriv hout_bd
    hout_bar (fun t ht ↦ hγ_d t ⟨ht.1, ht.2.trans ht_m_lt⟩) hv_mem_left
    (by simpa [hγ_0, γ_tail, h_out] using htail_w0)
  have ht_m_out : -h_out v_m ≤ (γ t_m).2 := by
    have hcont1 :=
      (continuous_fst.comp_continuousOn (hγ_cont.mono (Icc_subset_Ico_right ht_m_lt)))
        t_m ⟨ht_m_pos.le, le_rfl⟩
    have hcont2 :=
      (continuous_snd.comp_continuousOn (hγ_cont.mono (Icc_subset_Ico_right ht_m_lt)))
        t_m ⟨ht_m_pos.le, le_rfl⟩
    have hnhds_sub : 𝓝[<] t_m ≤ 𝓝[Icc 0 t_m] t_m :=
      nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT ht_m_pos)
        fun s hs ↦ ⟨hs.1.le, hs.2.le⟩)
    have hlim_out_tm : Tendsto (fun t ↦ -h_out (γ t).1) (𝓝[<] t_m) (𝓝 (-h_out v_m)) := by
      have h1 : Tendsto (fun t ↦ (γ t).1) (𝓝[<] t_m) (𝓝 v_m) := by
        rw [← ht_m_eq]; exact hcont1.tendsto.mono_left hnhds_sub
      exact (hout_cont.continuousAt.neg).tendsto.comp h1
    have hlim_snd_tm : Tendsto (fun t ↦ (γ t).2) (𝓝[<] t_m) (𝓝 (γ t_m).2) :=
      hcont2.tendsto.mono_left hnhds_sub
    exact le_of_tendsto_of_tendsto hlim_out_tm hlim_snd_tm
      (eventually_of_mem (Ioo_mem_nhdsLT ht_m_pos) fun t ht ↦ htrap_1 t ⟨ht.1.le, ht.2⟩)
  have ht_m_in : -h_in v_m ≤ (γ t_m).2 := by linarith [hmatch]
  set T_rem : ℝ := T - t_m
  have hT_rem : 0 < T_rem := sub_pos.mpr ht_m_lt
  let γ_rem : ℝ → ℝ × ℝ := fun s ↦ γ (t_m + s)
  have hγ_rem_d : ∀ s ∈ Ico 0 T_rem,
      HasDerivWithinAt γ_rem (twSysField f uPlus uMinus (1 / 2) δ ε (γ_rem s)) (Ici 0) s :=
    fun s hs ↦ by
      have hsub : MapsTo (fun r : ℝ ↦ t_m + r) (Ici 0) (Ici 0) := fun r hr ↦ by
        have : 0 ≤ r := hr; exact add_nonneg ht_m_pos.le this
      have hlin : HasDerivWithinAt (fun r : ℝ ↦ t_m + r) 1 (Ici 0) s := by
        simpa using ((hasDerivAt_id s).const_add t_m).hasDerivWithinAt
      have hd := (hγ_d (t_m + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).scomp s hlin hsub
      simpa [γ_rem, Function.comp_def, one_smul] using hd
  have hγ_rem_mem : ∀ s ∈ Ico 0 T_rem, (γ_rem s).1 ∈ Ioo uPlus (uPlus + 2 * κ * δ) :=
    fun s hs ↦ by
      have hlo := (hγ_mem (t_m + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1.1
      have hhi : (γ (t_m + s)).1 ≤ v_m := by
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · rw [add_zero, ht_m_eq]
        · have hlt := hanti_γ (a := t_m) (b := t_m + s) ⟨ht_m_pos.le, ht_m_lt⟩
            ⟨by linarith [hs.1, ht_m_pos], by dsimp only [T_rem] at hs; linarith [hs.2]⟩
            (by linarith [hs_pos])
          linarith [ht_m_eq]
      exact ⟨hlo, hhi.trans_lt hv_m_hi⟩
  have htrap_2 := trap_above_barrier (by norm_num) hδ hε_pos.le hT_rem hin_deriv hin_bd hin_bar
    hγ_rem_d hγ_rem_mem (by simpa [γ_rem, ht_m_eq, h_in] using ht_m_in)
  have hlow_lim : Tendsto (fun t ↦ -h_in (γ t).1) (𝓝[<] T) (𝓝 0) := by
    have h0 : -h_in uPlus = 0 := by rw [show h_in uPlus = 0 from hin_0, neg_zero]
    rw [← h0]
    exact (hin_cont.continuousAt.neg).tendsto.comp hlim1
  have hev_sand : ∀ᶠ t in 𝓝[<] T, -h_in (γ t).1 ≤ (γ t).2 ∧ (γ t).2 ≤ 0 := by
    refine eventually_of_mem (Ioo_mem_nhdsLT ht_m_lt) fun t ht ↦ ?_
    have hs_mem : t - t_m ∈ Ico 0 T_rem :=
      ⟨by linarith [ht.1], by dsimp only [T_rem]; linarith [ht.2]⟩
    have h2 := htrap_2 (t - t_m) hs_mem
    have heq : t_m + (t - t_m) = t := by ring
    dsimp only [γ_rem] at h2
    rw [heq] at h2
    exact ⟨h2, (hγ_mem t ⟨(ht_m_pos.trans ht.1).le, ht.2⟩).2.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds
    (hev_sand.mono fun _ h ↦ h.1) (hev_sand.mono fun _ h ↦ h.2)

/-- Appendix `\ref{three}` (`MBCG.tex:1596-1709`): at critical saturation `\alpha = 1/2`,
`\lim_{\delta \to 0^+} \epsilon_{\min}(1/2, \delta) = \sup_{v \in (u_+, u_-]}
(v - u_+)^{-1} \int_{u_+}^v |g(s)|\,ds`. -/
theorem tendsto_epsMin_half_at_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus : ℝ} (hu : uPlus < uMinus) :
    Tendsto (fun δ ↦ epsMin f uPlus uMinus (1 / 2) δ) (𝓝[>] 0)
      (𝓝 (sideApproxMaxIntegral f uPlus uMinus)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro r hr
  obtain ⟨δ₀, hδ₀_pos, htw⟩ := exists_monotoneTW_half_of_add hf hf_pos hu (half_pos hr)
  refine ⟨δ₀, hδ₀_pos, fun δ hδ_pos hδ_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (mem_Ioi.mp hδ_pos)] at hδ_dist
  have hδ_mem : δ ∈ Ioo 0 δ₀ := ⟨mem_Ioi.mp hδ_pos, hδ_dist⟩
  have hS_pos : 0 < sideApproxMaxIntegral f uPlus uMinus :=
    sideApproxMaxIntegral_pos hf hf_pos hu
  have hge := epsMin_half_ge_sideApproxMaxIntegral hf hf_pos hu hδ_mem.1
  have hle := (isMonotoneTravellingWave_iff_epsMin_le hf hf_pos hu (by norm_num) hδ_mem.1
    (by positivity)).mp (htw δ hδ_mem)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith

end HalfAlphaBarriers

section QuadraticHalfAlphaLimit

/-- Quadratic flux specialization (`MBCG.tex:1600-1603, 1676-1679`): for `f(v) = v^2 / 2`,
`u_+ = 0`, `u_- = 2`, `\lim_{\delta \to 0^+} \epsilon_{\min}(1/2, \delta) = 3/8`. -/
theorem tendsto_epsMin_half_quadratic :
    Tendsto (fun δ ↦ epsMin (fun v : ℝ ↦ v ^ 2 / 2) 0 2 (1 / 2) δ) (𝓝[>] 0) (𝓝 (3 / 8)) := by
  let f : ℝ → ℝ := fun v ↦ v ^ 2 / 2
  have hf_cd : ContDiff ℝ 2 f := (contDiff_id.pow 2).div_const 2
  have hderiv1 : deriv f = id := by
    ext x
    have hd : HasDerivAt f x x := by
      convert ((hasDerivAt_pow 2 x).div_const (2 : ℝ)) using 1
      ring
    exact hd.deriv
  have hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u := fun u ↦ by
    rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one, hderiv1]
    simp
  have hlim := tendsto_epsMin_half_at_zero hf_cd hf_pos (by norm_num : (0 : ℝ) < 2)
  rwa [sideApproxMaxIntegral_quadratic.1] at hlim

end QuadraticHalfAlphaLimit

end Papers.arxiv_2408_14631

end
