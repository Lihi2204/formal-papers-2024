module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergő Nemes, "Asymptotic expansions for the
   generalised trigonometric integral and its zeros", arXiv:2412.19174,
   https://arxiv.org/abs/2412.19174, DOI: https://doi.org/10.1016/j.jmaa.2025.129463. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.WatsonGammaRatio
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2412_19174.Defs
public import Papers.arxiv_2412_19174.TerminantBounds

import PaperLib.Analysis.SpecialFunctions.ComplexIncompleteGammaExt
import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Appendix B: Optimality, Hypergeometric, and Monodromy Terminant Bounds (Propositions B.3–B.5)

This module formalizes the Proposition B.3 optimality remark (`paper.tex:727`), Proposition B.4
(`paper.tex:729-743`), Proposition B.5 (`\label{eq105}`, `paper.tex:745-752`), its `|z|`-free
corollary (`paper.tex:754`), and Watson's two-sided inequality bridge (`paper.tex:756-760`) from
Appendix B of Gergő Nemes, *Asymptotic expansions for the generalised
trigonometric integral and its zeros*, `arXiv:2412.19174`, under standard Lean axioms.

## Main declarations

- `optimalRayFactor_lt_of_ne`, `optimalRayFactor_le`, `optimalRayBound_lt_of_ne`,
  `optimalRayBound_le`: Proposition B.3 optimality remark (`paper.tex:727`).
- `norm_basicTerminant_le_hypergeom_add_half_of_pos_arg`,
  `norm_basicTerminant_le_watsonChi_add_half_of_pos_arg`,
  `norm_basicTerminant_le_hypergeom_add_half_gamma_of_pos_arg`,
  `norm_basicTerminant_le_watsonChi_add_half_gamma_of_pos_arg`,
  `norm_basicTerminant_le_hypergeom_add_half_of_neg_arg`,
  `norm_basicTerminant_le_watsonChi_add_half_of_neg_arg`,
  `norm_basicTerminant_le_hypergeom_add_half_gamma_of_neg_arg`,
  `norm_basicTerminant_le_watsonChi_add_half_gamma_of_neg_arg`: Proposition B.4
  (`paper.tex:729-743`).
- `basicTerminantSheet_sub_sub_pi_I`, `basicTerminantSheet_add_pi_I_sub`: exact logarithmic-sheet
  monodromy formulas for `basicTerminantSheet`.
- `norm_basicTerminant_le_sqrt_two_pi_add_of_pos_arg`,
  `norm_basicTerminant_le_watsonChi_add_of_pos_arg`,
  `norm_basicTerminant_le_sqrt_two_pi_add_of_neg_arg`,
  `norm_basicTerminant_le_watsonChi_add_of_neg_arg`: Proposition B.5 (`\label{eq105}`,
  `paper.tex:745-752`).
- `norm_basicTerminant_le_sqrt_two_pi_add_sector_of_pos_arg`,
  `norm_basicTerminant_le_watsonChi_add_sector_of_pos_arg`,
  `norm_basicTerminant_le_sqrt_two_pi_add_sector_of_neg_arg`,
  `norm_basicTerminant_le_watsonChi_add_sector_of_neg_arg`: `|z|`-free Proposition B.5
  corollaries (`paper.tex:754`).
- `watsonChi_bounds_of_pos`: Watson's two-sided inequality bridge (`paper.tex:756-760`).
-/

public section

namespace Papers.arxiv_2412_19174

open Complex Filter MeasureTheory Set Topology
open scoped Interval Real

/-! ### 1. Proposition B.3 optimality remark (`paper.tex:727`) -/

section PropositionB3Optimality

private lemma optimalRayEquation_sub_eq {p ψ θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin (2 * (ψ - θ)) ≠ 0) :
    ((p + 2) * Real.cos (2 * ψ - 3 * θ) - (p - 2) * Real.cos (2 * ψ - θ)) /
        (2 * Real.cos θ * Real.sin (2 * (ψ - θ))) =
      p * Real.tan θ - 2 * Real.tan (2 * (ψ - θ) - Real.pi / 2) := by
  let α : ℝ := 2 * (ψ - θ)
  have hsin_s : Real.sin (α - Real.pi / 2) = -Real.cos α := by
    rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have hcos_s : Real.cos (α - Real.pi / 2) = Real.sin α := by
    rw [Real.cos_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have hlhs : (p + 2) * Real.cos (2 * ψ - 3 * θ) - (p - 2) * Real.cos (2 * ψ - θ) =
      2 * p * Real.sin α * Real.sin θ + 4 * Real.cos α * Real.cos θ := by
    rw [show 2 * ψ - 3 * θ = α - θ by dsimp only [α]; ring,
      show 2 * ψ - θ = α + θ by dsimp only [α]; ring, Real.cos_sub, Real.cos_add]; ring
  rw [hlhs, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, hsin_s, hcos_s]
  dsimp only [α]
  have hsin' : Real.sin (2 * (ψ - θ)) ≠ 0 := hsin
  field_simp [hcos, hsin']; ring

private lemma optimalRayFactor_pos_lt_of_ne {p ψ θ₀ θ : ℝ} (hp : 0 < p)
    (hψ1 : Real.pi / 4 < ψ) (hψ2 : ψ < Real.pi)
    (hmem₀ : terminantOptimalAngleMem ψ θ₀)
    (heq₀ : (p + 2) * Real.cos (2 * ψ - 3 * θ₀) = (p - 2) * Real.cos (2 * ψ - θ₀))
    (hmem : terminantOptimalAngleMem ψ θ) (hne : θ ≠ θ₀) :
    |Real.sin (2 * (ψ - θ₀))|⁻¹ / Real.cos θ₀ ^ p <
      |Real.sin (2 * (ψ - θ))|⁻¹ / Real.cos θ ^ p := by
  let a : ℝ := max 0 (ψ - Real.pi / 2)
  let b : ℝ := min (ψ - Real.pi / 4) (Real.pi / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have ha_psi : ψ - Real.pi / 2 ≤ a := le_max_right _ _
  have hb_psi : b ≤ ψ - Real.pi / 4 := min_le_left _ _
  have hbpi : b ≤ Real.pi / 2 := min_le_right _ _
  have hθ₀_ab : θ₀ ∈ Ioo a b := (terminantOptimalAngleMem_pos_iff hψ1 hψ2).1 hmem₀
  have hθ_ab : θ ∈ Ioo a b := (terminantOptimalAngleMem_pos_iff hψ1 hψ2).1 hmem
  have hθ_in : ∀ {x : ℝ}, x ∈ Ioo a b → x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun hx ↦
    ⟨by linarith [hx.1, ha0, Real.pi_pos], hx.2.trans_le hbpi⟩
  have hα_in : ∀ {x : ℝ}, x ∈ Ioo a b →
      2 * (ψ - x) - Real.pi / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun hx ↦
    ⟨by linarith [hx.2.trans_le hb_psi, Real.pi_pos], by linarith [ha_psi.trans_lt hx.1]⟩
  have hcos_pos : ∀ {x : ℝ}, x ∈ Ioo a b → 0 < Real.cos x :=
    fun hx ↦ Real.cos_pos_of_mem_Ioo (hθ_in hx)
  have hsin_pos : ∀ {x : ℝ}, x ∈ Ioo a b → 0 < Real.sin (2 * (ψ - x)) := fun hx ↦
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.2.trans_le hb_psi])
      (by linarith [ha_psi.trans_lt hx.1])
  let K : ℝ → ℝ := fun x ↦ p * Real.tan x - 2 * Real.tan (2 * (ψ - x) - Real.pi / 2)
  have hK_mono : StrictMonoOn K (Ioo a b) := fun x₁ h₁ x₂ h₂ hlt ↦ by
    have h1 := Real.strictMonoOn_tan (hθ_in h₁) (hθ_in h₂) hlt
    have h2 := Real.strictMonoOn_tan (hα_in h₂) (hα_in h₁) (by linarith)
    dsimp only [K]; nlinarith
  have hK₀ : K θ₀ = 0 := by
    have heq := optimalRayEquation_sub_eq (hcos_pos hθ₀_ab).ne' (hsin_pos hθ₀_ab).ne' (p := p)
    rw [heq₀, sub_self, zero_div] at heq; exact heq.symm
  let L : ℝ → ℝ := fun x ↦ Real.log (Real.sin (2 * (ψ - x))) + p * Real.log (Real.cos x)
  have hL_cont : ContinuousOn L (Ioo a b) :=
    (ContinuousOn.log (Continuous.continuousOn (by fun_prop))
      fun _ hx ↦ (hsin_pos hx).ne').add
      (continuousOn_const.mul (ContinuousOn.log (Continuous.continuousOn (by fun_prop))
        fun _ hx ↦ (hcos_pos hx).ne'))
  have hL_deriv : ∀ x ∈ Ioo a b, HasDerivAt L (-K x) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.sin (2 * (ψ - y)))
        (-2 * Real.cos (2 * (ψ - x))) x := by
      have hy : HasDerivAt (fun y : ℝ ↦ 2 * (ψ - y)) (2 * (0 - 1)) x :=
        ((hasDerivAt_const x ψ).sub (hasDerivAt_id x)).const_mul 2
      refine ((Real.hasDerivAt_sin (2 * (ψ - x))).comp x hy).congr_deriv ?_; ring
    have h2 := (h1.log (hsin_pos hx).ne').add
      (((Real.hasDerivAt_cos x).log (hcos_pos hx).ne').const_mul p)
    refine h2.congr_deriv ?_
    have hsin_s : Real.sin (2 * (ψ - x) - Real.pi / 2) = -Real.cos (2 * (ψ - x)) := by
      rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
    have hcos_s : Real.cos (2 * (ψ - x) - Real.pi / 2) = Real.sin (2 * (ψ - x)) := by
      rw [Real.cos_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
    dsimp only [K]
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, hsin_s, hcos_s]
    field_simp [(hcos_pos hx).ne', (hsin_pos hx).ne']; ring
  have hL_lt : L θ < L θ₀ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono : StrictMonoOn L (Ioc a θ₀) := strictMonoOn_of_deriv_pos (convex_Ioc a θ₀)
        (hL_cont.mono fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hθ₀_ab.2⟩) fun x hx ↦ by
          rw [interior_Ioc] at hx
          have hx_ab : x ∈ Ioo a b := ⟨hx.1, hx.2.trans hθ₀_ab.2⟩
          rw [(hL_deriv x hx_ab).deriv, neg_pos, ← hK₀]
          exact hK_mono hx_ab hθ₀_ab hx.2
      exact hmono ⟨hθ_ab.1, hlt.le⟩ ⟨hθ₀_ab.1, le_rfl⟩ hlt
    · have hanti : StrictAntiOn L (Ico θ₀ b) := strictAntiOn_of_deriv_neg (convex_Ico θ₀ b)
        (hL_cont.mono fun _ hx ↦ ⟨hθ₀_ab.1.trans_le hx.1, hx.2⟩) fun x hx ↦ by
          rw [interior_Ico] at hx
          have hx_ab : x ∈ Ioo a b := ⟨hθ₀_ab.1.trans hx.1, hx.2⟩
          rw [(hL_deriv x hx_ab).deriv, neg_neg_iff_pos, ← hK₀]
          exact hK_mono hθ₀_ab hx_ab hx.1
      exact hanti ⟨le_rfl, hθ₀_ab.2⟩ ⟨hgt.le, hθ_ab.2⟩ hgt
  have hprod_lt : Real.sin (2 * (ψ - θ)) * Real.cos θ ^ p <
      Real.sin (2 * (ψ - θ₀)) * Real.cos θ₀ ^ p := by
    have hexp := Real.exp_lt_exp.2 hL_lt
    have heq : ∀ {x : ℝ}, x ∈ Ioo a b →
        Real.exp (L x) = Real.sin (2 * (ψ - x)) * Real.cos x ^ p := fun hx ↦ by
      dsimp only [L]
      rw [Real.exp_add, Real.exp_log (hsin_pos hx), mul_comm p,
        ← Real.rpow_def_of_pos (hcos_pos hx)]
    rwa [heq hθ_ab, heq hθ₀_ab] at hexp
  have hpos₀ : 0 < Real.sin (2 * (ψ - θ₀)) * Real.cos θ₀ ^ p :=
    mul_pos (hsin_pos hθ₀_ab) (Real.rpow_pos_of_pos (hcos_pos hθ₀_ab) p)
  have hpos : 0 < Real.sin (2 * (ψ - θ)) * Real.cos θ ^ p :=
    mul_pos (hsin_pos hθ_ab) (Real.rpow_pos_of_pos (hcos_pos hθ_ab) p)
  have hinv := (inv_lt_inv₀ hpos₀ hpos).2 hprod_lt
  rw [abs_of_pos (hsin_pos hθ₀_ab), abs_of_pos (hsin_pos hθ_ab)]
  simpa only [mul_inv, div_eq_mul_inv] using hinv

/-- **Proposition B.3 optimality remark** (`paper.tex:727`, strict inequality): for `0 < p` and
`π / 4 < |φ| < π`, the unique solution `θ₀` to the implicit equation in
`terminantOptimalAngleMem φ` strictly minimizes `|sin (2 * (φ - θ))|⁻¹ / cos θ ^ p` over all
admissible `θ`. -/
theorem optimalRayFactor_lt_of_ne {p φ θ₀ θ : ℝ} (hp : 0 < p) (hφ1 : Real.pi / 4 < |φ|)
    (hφ2 : |φ| < Real.pi) (hmem₀ : terminantOptimalAngleMem φ θ₀)
    (heq₀ : (p + 2) * Real.cos (2 * φ - 3 * θ₀) = (p - 2) * Real.cos (2 * φ - θ₀))
    (hmem : terminantOptimalAngleMem φ θ) (hne : θ ≠ θ₀) :
    |Real.sin (2 * (φ - θ₀))|⁻¹ / Real.cos θ₀ ^ p <
      |Real.sin (2 * (φ - θ))|⁻¹ / Real.cos θ ^ p := by
  rcases le_or_gt 0 φ with hφ0 | hφ0
  · rw [abs_of_nonneg hφ0] at hφ1 hφ2
    exact optimalRayFactor_pos_lt_of_ne hp hφ1 hφ2 hmem₀ heq₀ hmem hne
  · rw [abs_of_neg hφ0] at hφ1 hφ2
    have heq' : (p + 2) * Real.cos (2 * (-φ) - 3 * (-θ₀)) =
        (p - 2) * Real.cos (2 * (-φ) - (-θ₀)) := by
      rw [show 2 * (-φ) - 3 * (-θ₀) = -(2 * φ - 3 * θ₀) by ring,
        show 2 * (-φ) - (-θ₀) = -(2 * φ - θ₀) by ring, Real.cos_neg, Real.cos_neg]; exact heq₀
    have hlt := optimalRayFactor_pos_lt_of_ne hp hφ1 hφ2
      ((terminantOptimalAngleMem_neg_iff _ _).2 hmem₀) heq'
      ((terminantOptimalAngleMem_neg_iff _ _).2 hmem) (neg_inj.ne.2 hne)
    simpa only [show 2 * (-φ - -θ₀) = -(2 * (φ - θ₀)) by ring,
      show 2 * (-φ - -θ) = -(2 * (φ - θ)) by ring, Real.sin_neg, abs_neg, Real.cos_neg]
      using hlt

/-- **Proposition B.3 optimality remark** (`paper.tex:727`, non-strict inequality): for `0 < p`
and `π / 4 < |φ| < π`, the unique solution `θ₀` minimizes `|sin (2 * (φ - θ))|⁻¹ / cos θ ^ p`
over all `θ` satisfying `terminantOptimalAngleMem φ θ`. -/
theorem optimalRayFactor_le {p φ θ₀ θ : ℝ} (hp : 0 < p) (hφ1 : Real.pi / 4 < |φ|)
    (hφ2 : |φ| < Real.pi) (hmem₀ : terminantOptimalAngleMem φ θ₀)
    (heq₀ : (p + 2) * Real.cos (2 * φ - 3 * θ₀) = (p - 2) * Real.cos (2 * φ - θ₀))
    (hmem : terminantOptimalAngleMem φ θ) :
    |Real.sin (2 * (φ - θ₀))|⁻¹ / Real.cos θ₀ ^ p ≤
      |Real.sin (2 * (φ - θ))|⁻¹ / Real.cos θ ^ p := by
  by_cases hne : θ = θ₀
  · subst hne; exact le_rfl
  · exact (optimalRayFactor_lt_of_ne hp hφ1 hφ2 hmem₀ heq₀ hmem hne).le

/-- **Proposition B.3 optimality remark** (`paper.tex:727`, strict complex-argument form): for
`0 < p` and `π / 4 < |z.arg| < π`, any `θ ≠ θ₀` in `terminantOptimalAngleMem z.arg` yields a
strictly larger right-hand side in `\eqref{eq86}`. -/
theorem optimalRayBound_lt_of_ne {p : ℝ} (hp : 0 < p) {z : ℂ} (hz1 : Real.pi / 4 < |z.arg|)
    (hz2 : |z.arg| < Real.pi) {θ₀ θ : ℝ} (hmem₀ : terminantOptimalAngleMem z.arg θ₀)
    (heq₀ : (p + 2) * Real.cos (2 * z.arg - 3 * θ₀) = (p - 2) * Real.cos (2 * z.arg - θ₀))
    (hmem : terminantOptimalAngleMem z.arg θ) (hne : θ ≠ θ₀) :
    |Real.sin (2 * (z.arg - θ₀))|⁻¹ / Real.cos θ₀ ^ p <
      |Real.sin (2 * (z.arg - θ))|⁻¹ / Real.cos θ ^ p :=
  optimalRayFactor_lt_of_ne hp hz1 hz2 hmem₀ heq₀ hmem hne

/-- **Proposition B.3 optimality remark** (`paper.tex:727`, complex-argument form): the unique
solution `θ₀` minimizes the right-hand side of `\eqref{eq86}` over
`terminantOptimalAngleMem z.arg`. -/
theorem optimalRayBound_le {p : ℝ} (hp : 0 < p) {z : ℂ} (hz1 : Real.pi / 4 < |z.arg|)
    (hz2 : |z.arg| < Real.pi) {θ₀ θ : ℝ} (hmem₀ : terminantOptimalAngleMem z.arg θ₀)
    (heq₀ : (p + 2) * Real.cos (2 * z.arg - 3 * θ₀) = (p - 2) * Real.cos (2 * z.arg - θ₀))
    (hmem : terminantOptimalAngleMem z.arg θ) :
    |Real.sin (2 * (z.arg - θ₀))|⁻¹ / Real.cos θ₀ ^ p ≤
      |Real.sin (2 * (z.arg - θ))|⁻¹ / Real.cos θ ^ p :=
  optimalRayFactor_le hp hz1 hz2 hmem₀ heq₀ hmem

end PropositionB3Optimality

/-! ### 2. Proposition B.4 (`paper.tex:729-743`) -/

section PropositionB4

private lemma exp_mul_sub_le_max_exp {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (c : ℝ) :
    Real.exp (c * b) ≤ max 1 (Real.exp (c * a)) := by
  have h1 : c * b ≤ max 0 (c * a) := by
    rcases le_or_gt 0 c with hc | hc
    · exact (mul_le_mul_of_nonneg_left hba hc).trans (le_max_right 0 _)
    · exact (mul_nonpos_of_nonpos_of_nonneg hc.le hb0).trans (le_max_left _ (c * a))
  refine (Real.exp_le_exp.2 h1).trans ?_
  rcases le_total 0 (c * a) with hca | hca
  · rw [max_eq_right hca, max_eq_right (Real.one_le_exp hca)]
  · rw [max_eq_left hca, Real.exp_zero, max_eq_left (Real.exp_le_one_iff.2 hca)]

private lemma tendsto_intervalIntegral_sin_rpow_right {q φ : ℝ} (hq : 0 < q)
    (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2) :
    Tendsto (fun ε : ℝ ↦ ∫ β in ε..φ, Real.sin β ^ (q - 1))
      (𝓝[>] 0) (𝓝 (∫ β in (0 : ℝ)..φ, Real.sin β ^ (q - 1))) := by
  have hint_full : IntervalIntegrable (fun β : ℝ ↦ Real.sin β ^ (q - 1)) volume 0 φ :=
    Real.intervalIntegrable_sin_rpow_of_pos hq hφ0.le hφpi
  have h_on : IntegrableOn (fun β : ℝ ↦ Real.sin β ^ (q - 1)) (uIcc 0 φ) volume := by
    rw [uIcc_of_le hφ0.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hφ0.le).1 hint_full
  have hcont : ContinuousOn (fun x : ℝ ↦ ∫ β in (0 : ℝ)..x, Real.sin β ^ (q - 1)) (Icc 0 φ) := by
    rw [← uIcc_of_le hφ0.le]
    exact intervalIntegral.continuousOn_primitive_interval h_on
  have htend0 : Tendsto (fun ε : ℝ ↦ ∫ β in (0 : ℝ)..ε, Real.sin β ^ (q - 1))
      (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    have h0 := (hcont.continuousWithinAt ⟨le_rfl, hφ0.le⟩).tendsto.mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩ :
        𝓝[Ioo 0 φ] 0 ≤ 𝓝[Icc 0 φ] 0)
    rw [nhdsWithin_Ioo_eq_nhdsGT hφ0, intervalIntegral.integral_same] at h0
    exact h0
  have hsub := tendsto_const_nhds (x := ∫ β in (0 : ℝ)..φ, Real.sin β ^ (q - 1)) |>.sub htend0
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hφ0] with ε hε
  exact intervalIntegral.integral_interval_sub_left hint_full
    (hint_full.mono_set (uIcc_subset_uIcc_left
      (by rw [uIcc_of_le hφ0.le]; exact ⟨hε.1.le, hε.2.le⟩)))

private lemma propB4_upper_term_le {p : ℂ} (hp : 0 < p.re) {r φ : ℝ} (hr : 0 < r)
    (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 2) :
    let u₂ : ℂ := (Real.log r : ℂ) + ((φ + Real.pi / 2 : ℝ) : ℂ) * Complex.I
    ‖Complex.exp (p * u₂ + Complex.exp u₂) * Complex.upperGammaSheet (1 - p) u₂‖ ≤
      1 + (‖p‖ / p.re) *
        ((p.re / Real.sin φ ^ p.re) * ∫ β in (0 : ℝ)..φ, Real.sin β ^ (p.re - 1)) *
        max 1 (Real.exp (-p.im * φ)) := by
  intro u₂
  have hadd := Complex.upperGammaSheet_add_one (-p) u₂
  rw [show (-p : ℂ) + 1 = 1 - p by ring] at hadd
  have hsplit : Complex.exp (p * u₂ + Complex.exp u₂) * Complex.upperGammaSheet (1 - p) u₂ =
      1 - p * (Complex.exp (p * u₂ + Complex.exp u₂) * Complex.upperGammaSheet (-p) u₂) := by
    rw [hadd, mul_add, neg_mul, mul_neg, ← mul_assoc, mul_comm (Complex.exp _) p, mul_assoc p,
      ← Complex.exp_add, show p * u₂ + Complex.exp u₂ + (-p * u₂ - Complex.exp u₂) = 0 by ring,
      Complex.exp_zero]
    ring
  have hsinφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  let w : ℝ → ℂ := fun β ↦
    (Real.log (r * Real.sin φ / Real.sin β) : ℂ) + ((β + Real.pi / 2 : ℝ) : ℂ) * Complex.I
  let w' : ℝ → ℂ := fun β ↦ -((Real.cos β / Real.sin β : ℝ) : ℂ) + Complex.I
  have hw_phi : w φ = u₂ := by
    dsimp only [w, u₂]; rw [mul_div_cancel_right₀ _ hsinφ.ne']
  have hexp_w : ∀ {β : ℝ}, 0 < β → β < Real.pi / 2 →
      Complex.exp (w β) = -((r * Real.sin φ : ℝ) : ℂ) +
        ((r * Real.sin φ * Real.cos β / Real.sin β : ℝ) : ℂ) * Complex.I := fun {β} hβ0 _ ↦ by
    have hsinβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith [Real.pi_pos])
    have harg : 0 < r * Real.sin φ / Real.sin β := div_pos (mul_pos hr hsinφ) hsinβ
    dsimp only [w]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log harg, Complex.exp_ofReal_mul_I,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
        mul_neg]
      field_simp [hsinβ.ne']
    · simp only [Complex.add_im, Complex.mul_im, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
        add_zero, zero_add, mul_one, neg_zero]
      ring
  have hexp_re_zero : ∀ {β : ℝ}, 0 < β → β < Real.pi / 2 →
      (Complex.exp u₂ - Complex.exp (w β)).re = 0 := fun {β} hβ0 hβpi ↦ by
    rw [← hw_phi, Complex.sub_re, hexp_w hφ0 hφpi, hexp_w hβ0 hβpi]
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, sub_self]
  have hw_deriv : ∀ {β : ℝ}, 0 < β → β < Real.pi / 2 → HasDerivAt w (w' β) β :=
    fun {β} hβ0 _ ↦ by
      have hsinβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith [Real.pi_pos])
      have harg_ne : r * Real.sin φ / Real.sin β ≠ 0 :=
        (div_pos (mul_pos hr hsinφ) hsinβ).ne'
      have hratio : HasDerivAt (fun t : ℝ ↦ r * Real.sin φ / Real.sin t)
          (-(r * Real.sin φ) * Real.cos β / Real.sin β ^ 2) β := by
        refine (((Real.hasDerivAt_sin β).inv hsinβ.ne').const_mul (r * Real.sin φ)).congr_deriv ?_
        field_simp [hsinβ.ne']
      have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (r * Real.sin φ / Real.sin t))
          (-(Real.cos β / Real.sin β)) β := by
        refine (hratio.log harg_ne).congr_deriv ?_
        field_simp [hr.ne', hsinφ.ne', hsinβ.ne']
      have him : HasDerivAt (fun t : ℝ ↦ ((t + Real.pi / 2 : ℝ) : ℂ) * Complex.I)
          Complex.I β := by
        simpa using (((hasDerivAt_id β).add_const (Real.pi / 2)).ofReal_comp).mul_const Complex.I
      refine (((hlog.ofReal_comp).add him).congr_deriv ?_).congr_of_eventuallyEq ?_
      · dsimp only [w']; simp
      · exact Eventually.of_forall fun t ↦ by dsimp only [w]; simp
  have hw'_norm : ∀ {β : ℝ}, 0 < β → β < Real.pi / 2 → ‖w' β‖ = (Real.sin β)⁻¹ :=
    fun {β} hβ0 _ ↦ by
      have hsinβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith [Real.pi_pos])
      refine (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.2 hsinβ.le)).mp ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp only [w']
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.I_re, add_zero,
        Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.I_im, zero_add,
        mul_one]
      have hcs := Real.cos_sq_add_sin_sq β
      field_simp [hsinβ.ne']; nlinarith
  let F : ℝ → ℂ := fun β ↦
    Complex.exp (p * u₂ + Complex.exp u₂) * Complex.upperGammaSheet (-p) (w β)
  let F' : ℝ → ℂ := fun β ↦
    -(Complex.exp (p * (u₂ - w β) + (Complex.exp u₂ - Complex.exp (w β))) * w' β)
  have hF_deriv : ∀ {β : ℝ}, 0 < β → β < Real.pi / 2 → HasDerivAt F (F' β) β :=
    fun {β} hβ0 hβpi ↦ by
      have hc := ((Complex.hasDerivAt_upperGammaSheet (-p) (w β)).comp β
        (hw_deriv hβ0 hβpi)).const_mul (Complex.exp (p * u₂ + Complex.exp u₂))
      refine hc.congr_deriv ?_
      dsimp only [F']
      calc Complex.exp (p * u₂ + Complex.exp u₂) *
            (-Complex.exp (-p * w β - Complex.exp (w β)) * w' β)
          = -(Complex.exp (p * u₂ + Complex.exp u₂) *
              Complex.exp (-p * w β - Complex.exp (w β)) * w' β) := by ring
        _ = -(Complex.exp (p * (u₂ - w β) + (Complex.exp u₂ - Complex.exp (w β))) * w' β) := by
              rw [← Complex.exp_add]; congr 3; ring
  have hF'_norm : ∀ {β : ℝ}, 0 < β → β ≤ φ →
      ‖F' β‖ ≤ Real.sin φ ^ (-p.re) * max 1 (Real.exp (-p.im * φ)) * Real.sin β ^ (p.re - 1) :=
    fun {β} hβ0 hβφ ↦ by
      have hβpi : β < Real.pi / 2 := hβφ.trans_lt hφpi
      have hsinβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith [Real.pi_pos])
      have hre_sub : (u₂ - w β).re = Real.log (Real.sin β / Real.sin φ) := by
        dsimp only [u₂, w]
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        rw [← Real.log_div hr.ne' (div_pos (mul_pos hr hsinφ) hsinβ).ne']
        congr 1; field_simp [hr.ne', hsinφ.ne', hsinβ.ne']
      have him_sub : (u₂ - w β).im = φ - β := by
        dsimp only [u₂, w]; simp
      have hre_exp : (p * (u₂ - w β) + (Complex.exp u₂ - Complex.exp (w β))).re =
          p.re * Real.log (Real.sin β / Real.sin φ) - p.im * (φ - β) := by
        rw [Complex.add_re, Complex.mul_re, hre_sub, him_sub, hexp_re_zero hβ0 hβpi, add_zero]
      dsimp only [F']
      rw [norm_neg, norm_mul, Complex.norm_exp, hre_exp, hw'_norm hβ0 hβpi, Real.exp_sub,
        mul_comm p.re, ← Real.rpow_def_of_pos (div_pos hsinβ hsinφ),
        Real.div_rpow hsinβ.le hsinφ.le, div_eq_mul_inv (Real.sin β ^ p.re),
        ← Real.rpow_neg hsinφ.le]
      have hpow_sin : Real.sin β ^ p.re * (Real.sin β)⁻¹ = Real.sin β ^ (p.re - 1) := by
        rw [Real.rpow_sub hsinβ, Real.rpow_one, div_eq_mul_inv]
      have hexp_le : Real.exp (-p.im * (φ - β)) ≤ max 1 (Real.exp (-p.im * φ)) := by
        simpa [neg_mul] using exp_mul_sub_le_max_exp (sub_nonneg.2 hβφ) (sub_le_self φ hβ0.le)
          (-p.im)
      calc (Real.sin β ^ p.re * Real.sin φ ^ (-p.re)) / Real.exp (p.im * (φ - β)) *
            (Real.sin β)⁻¹
          = Real.sin φ ^ (-p.re) * Real.exp (-(p.im * (φ - β))) *
              (Real.sin β ^ p.re * (Real.sin β)⁻¹) := by
            rw [div_eq_mul_inv, ← Real.exp_neg]; ring
        _ = Real.sin φ ^ (-p.re) * Real.exp (-p.im * (φ - β)) * Real.sin β ^ (p.re - 1) := by
            rw [hpow_sin, neg_mul]
        _ ≤ Real.sin φ ^ (-p.re) * max 1 (Real.exp (-p.im * φ)) * Real.sin β ^ (p.re - 1) := by
            gcongr
  have hF_bd_eps : ∀ {ε : ℝ}, 0 < ε → ε < φ →
      ‖F φ - F ε‖ ≤ Real.sin φ ^ (-p.re) * max 1 (Real.exp (-p.im * φ)) *
        ∫ β in ε..φ, Real.sin β ^ (p.re - 1) := fun {ε} hε0 hεφ ↦ by
    have hsin_ne : ∀ β ∈ Icc ε φ, Real.sin β ≠ 0 := fun β hβ ↦
      (Real.sin_pos_of_pos_of_lt_pi (hε0.trans_le hβ.1)
        (hβ.2.trans_lt (by linarith [Real.pi_pos]))).ne'
    have hcont_w : ContinuousOn w (Icc ε φ) := by
      have hpos : ∀ β ∈ Icc ε φ, r * Real.sin φ / Real.sin β ≠ 0 := fun β hβ ↦
        div_ne_zero (mul_pos hr hsinφ).ne' (hsin_ne β hβ)
      exact (Complex.continuous_ofReal.continuousOn.comp
        ((continuousOn_const.div Real.continuous_sin.continuousOn hsin_ne).log hpos)
          fun _ _ ↦ Set.mem_univ _).add
        ((Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).mul
          continuous_const).continuousOn
    have hcont_w' : ContinuousOn w' (Icc ε φ) :=
      ((Complex.continuous_ofReal.continuousOn.comp
        (Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn hsin_ne)
          fun _ _ ↦ Set.mem_univ _).neg).add continuousOn_const
    have hcont_F' : ContinuousOn F' (Icc ε φ) :=
      ((Complex.continuous_exp.continuousOn.comp
        ((continuousOn_const.mul (continuousOn_const.sub hcont_w)).add
          (continuousOn_const.sub (Complex.continuous_exp.continuousOn.comp hcont_w
            fun _ _ ↦ Set.mem_univ _)))
        fun _ _ ↦ Set.mem_univ _).mul hcont_w').neg
    have hint_F' : IntervalIntegrable F' volume ε φ :=
      (hcont_F'.mono (uIcc_of_le hεφ.le).subset).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun β hβ ↦ by
        rw [uIcc_of_le hεφ.le] at hβ
        exact hF_deriv (hε0.trans_le hβ.1) (hβ.2.trans_lt hφpi)) hint_F'
    have hcont_sin : ContinuousOn (fun β : ℝ ↦ Real.sin β ^ (p.re - 1)) (Icc ε φ) :=
      Real.continuous_sin.continuousOn.rpow_const fun β hβ ↦ Or.inl (hsin_ne β hβ)
    have hint_sin : IntervalIntegrable (fun β : ℝ ↦ Real.sin β ^ (p.re - 1)) volume ε φ :=
      (hcont_sin.mono (uIcc_of_le hεφ.le).subset).intervalIntegrable
    let C : ℝ := Real.sin φ ^ (-p.re) * max 1 (Real.exp (-p.im * φ))
    rw [← hftc]
    refine (intervalIntegral.norm_integral_le_integral_norm hεφ.le).trans ?_
    refine (intervalIntegral.integral_mono_on hεφ.le hint_F'.norm (hint_sin.const_mul C)
      fun β hβ ↦ ?_).trans_eq (intervalIntegral.integral_const_mul C _)
    exact hF'_norm (hε0.trans_le hβ.1) hβ.2
  have hF_tend0 : Tendsto F (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
    let B : ℝ → ℝ := fun ε ↦
      Real.sin ε ^ (p.re + 1) / (r * Real.sin φ ^ (p.re + 1)) * Real.exp (-p.im * (φ - ε)) *
        ((Real.cos ε)⁻¹ ^ (p.re + 1) * max 1 (Real.exp (-p.im * (ε + Real.pi / 2))))
    have hp1 : 0 < p.re + 1 := by linarith
    have hB_tend : Tendsto B (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ ↦ Real.sin ε ^ (p.re + 1)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun ε : ℝ ↦ Real.sin ε ^ (p.re + 1)) :=
          Real.continuous_sin.rpow_const fun _ ↦ Or.inr hp1.le
        have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
        rwa [Real.sin_zero, Real.zero_rpow hp1.ne'] at ht
      have h2 : Tendsto (fun ε : ℝ ↦
          (r * Real.sin φ ^ (p.re + 1))⁻¹ * Real.exp (-p.im * (φ - ε)) *
            ((Real.cos ε)⁻¹ ^ (p.re + 1) * max 1 (Real.exp (-p.im * (ε + Real.pi / 2)))))
          (𝓝[>] 0) (𝓝 ((r * Real.sin φ ^ (p.re + 1))⁻¹ * Real.exp (-p.im * φ) *
            (1 * max 1 (Real.exp (-p.im * (Real.pi / 2)))))) := by
        have hcos0 : ContinuousAt (fun ε : ℝ ↦ (Real.cos ε)⁻¹ ^ (p.re + 1)) 0 :=
          ((Real.continuous_cos.continuousAt (x := (0 : ℝ))).inv₀ (by simp)).rpow_const
            (Or.inl (by simp))
        have hcont : ContinuousAt (fun ε : ℝ ↦
            (r * Real.sin φ ^ (p.re + 1))⁻¹ * Real.exp (-p.im * (φ - ε)) *
              ((Real.cos ε)⁻¹ ^ (p.re + 1) * max 1 (Real.exp (-p.im * (ε + Real.pi / 2))))) 0 :=
          ((continuousAt_const.mul
            ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
              continuous_id))).continuousAt)).mul
            (hcos0.mul (continuousAt_const.max
              (Real.continuous_exp.comp (continuous_const.mul (continuous_id.add
                continuous_const))).continuousAt)))
        simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have hmul := h1.mul h2
      rw [zero_mul] at hmul
      refine hmul.congr fun ε ↦ ?_
      dsimp only [B]; rw [div_eq_mul_inv]; ring
    refine squeeze_zero_norm' ?_ hB_tend
    filter_upwards [Ioo_mem_nhdsGT hφ0] with ε hε
    have hε0 : 0 < ε := hε.1
    have hεφ : ε < φ := hε.2
    have hεpi : ε < Real.pi / 2 := hεφ.trans hφpi
    have hsinε : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])
    have hk := norm_exp_mul_upperGammaSheet_le_kummer_upper (p := p + 1) (u := w ε)
      (by simp; linarith) (by dsimp only [w]; simp; linarith)
      (by dsimp only [w]; simp; linarith)
    have hsin_w : Real.sin (w ε).im = Real.cos ε := by
      dsimp only [w]; simp [Real.sin_add_pi_div_two]
    have him_w : -(p + 1).im * (w ε).im = -p.im * (ε + Real.pi / 2) := by
      dsimp only [w]; simp
    have h1p : 1 - (p + 1) = -p := by ring
    rw [hsin_w, him_w, h1p] at hk
    have hfac : F ε =
        Complex.exp (p * u₂ - (p + 1) * w ε + (Complex.exp u₂ - Complex.exp (w ε))) *
          (Complex.exp ((p + 1) * w ε + Complex.exp (w ε)) *
            Complex.upperGammaSheet (-p) (w ε)) := by
      dsimp only [F]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
    have hre_p : (p * u₂ - (p + 1) * w ε + (Complex.exp u₂ - Complex.exp (w ε))).re =
        (p.re + 1) * Real.log (Real.sin ε) - (p.re + 1) * Real.log (Real.sin φ) - Real.log r -
          p.im * (φ - ε) := by
      have hre_u₂ : u₂.re = Real.log r := by dsimp only [u₂]; simp
      have him_u₂ : u₂.im = φ + Real.pi / 2 := by dsimp only [u₂]; simp
      have hre_w : (w ε).re = Real.log (r * Real.sin φ / Real.sin ε) := by
        dsimp only [w]; simp
      have him_w' : (w ε).im = ε + Real.pi / 2 := by dsimp only [w]; simp
      rw [Complex.add_re, hexp_re_zero hε0 hεpi, add_zero, Complex.sub_re, Complex.mul_re,
        Complex.mul_re, hre_u₂, him_u₂, hre_w, him_w']
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
      rw [Real.log_div (mul_pos hr hsinφ).ne' hsinε.ne', Real.log_mul hr.ne' hsinφ.ne']
      ring
    have hnorm_pref : ‖Complex.exp (p * u₂ - (p + 1) * w ε +
        (Complex.exp u₂ - Complex.exp (w ε)))‖ =
        Real.sin ε ^ (p.re + 1) / (r * Real.sin φ ^ (p.re + 1)) *
          Real.exp (-p.im * (φ - ε)) := by
      rw [Complex.norm_exp, hre_p, sub_eq_add_neg _ (p.im * _), Real.exp_add,
        sub_eq_add_neg _ (Real.log r), Real.exp_add, Real.exp_neg, Real.exp_log hr,
        sub_eq_add_neg, Real.exp_add, Real.exp_neg, mul_comm (p.re + 1),
        ← Real.rpow_def_of_pos hsinε, mul_comm (p.re + 1), ← Real.rpow_def_of_pos hsinφ,
        ← neg_mul]
      ring
    rw [hfac, norm_mul, hnorm_pref]
    exact mul_le_mul_of_nonneg_left hk (by positivity)
  have hF_norm_lim : Tendsto (fun ε : ℝ ↦ ‖F φ - F ε‖) (𝓝[>] 0) (𝓝 ‖F φ‖) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := F φ)).sub hF_tend0).norm
  have hrhs_lim := (tendsto_const_nhds (x :=
      Real.sin φ ^ (-p.re) * max 1 (Real.exp (-p.im * φ)))).mul
    (tendsto_intervalIntegral_sin_rpow_right hp hφ0 hφpi.le)
  have hF_phi_bd : ‖F φ‖ ≤ Real.sin φ ^ (-p.re) * max 1 (Real.exp (-p.im * φ)) *
      ∫ β in (0 : ℝ)..φ, Real.sin β ^ (p.re - 1) :=
    le_of_tendsto_of_tendsto hF_norm_lim hrhs_lim (by
      filter_upwards [Ioo_mem_nhdsGT hφ0] with ε hε; exact hF_bd_eps hε.1 hε.2)
  dsimp only [F] at hF_phi_bd
  rw [hw_phi] at hF_phi_bd
  have h1 : ‖Complex.exp (p * u₂ + Complex.exp u₂) * Complex.upperGammaSheet (1 - p) u₂‖ ≤
      1 + ‖p‖ * ‖Complex.exp (p * u₂ + Complex.exp u₂) * Complex.upperGammaSheet (-p) u₂‖ := by
    rw [hsplit]
    exact (norm_sub_le _ _).trans (by rw [norm_one, norm_mul])
  refine h1.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hF_phi_bd
    (norm_nonneg p)).trans_eq ?_))
  rw [Real.rpow_neg hsinφ.le, div_eq_mul_inv]; field_simp [hp.ne']

private lemma tendsto_normalized_sin_rpow_integral {q : ℝ} (hq : 0 < q) :
    Tendsto (fun ψ : ℝ ↦ (q / Real.sin ψ ^ q) * ∫ β in (0 : ℝ)..ψ, Real.sin β ^ (q - 1))
      (𝓝[<] (Real.pi / 2))
      (𝓝 ((q / Real.sin (Real.pi / 2) ^ q) *
        ∫ β in (0 : ℝ)..(Real.pi / 2), Real.sin β ^ (q - 1))) := by
  have hint_full : IntervalIntegrable (fun β : ℝ ↦ Real.sin β ^ (q - 1)) volume 0
      (Real.pi / 2) :=
    Real.intervalIntegrable_sin_rpow_of_pos hq (half_pos Real.pi_pos).le le_rfl
  have h_on : IntegrableOn (fun β : ℝ ↦ Real.sin β ^ (q - 1)) (uIcc 0 (Real.pi / 2)) volume := by
    rw [uIcc_of_le (half_pos Real.pi_pos).le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (half_pos Real.pi_pos).le).1 hint_full
  have hcont_int : ContinuousOn (fun ψ : ℝ ↦ ∫ β in (0 : ℝ)..ψ, Real.sin β ^ (q - 1))
      (Icc 0 (Real.pi / 2)) := by
    rw [← uIcc_of_le (half_pos Real.pi_pos).le]
    exact intervalIntegral.continuousOn_primitive_interval h_on
  have htend_int : Tendsto (fun ψ : ℝ ↦ ∫ β in (0 : ℝ)..ψ, Real.sin β ^ (q - 1))
      (𝓝[<] (Real.pi / 2)) (𝓝 (∫ β in (0 : ℝ)..(Real.pi / 2), Real.sin β ^ (q - 1))) :=
    ((hcont_int.continuousWithinAt ⟨(half_pos Real.pi_pos).le, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_mono (Real.pi / 2) fun _ h ↦ ⟨h.1.le, h.2.le⟩ :
        𝓝[Ioo 0 (Real.pi / 2)] (Real.pi / 2) ≤ 𝓝[Icc 0 (Real.pi / 2)] (Real.pi / 2))).mono_left
      (nhdsWithin_Ioo_eq_nhdsLT (half_pos Real.pi_pos)).ge
  have htend_sin : Tendsto (fun ψ : ℝ ↦ q / Real.sin ψ ^ q) (𝓝[<] (Real.pi / 2))
      (𝓝 (q / Real.sin (Real.pi / 2) ^ q)) := by
    have hc : ContinuousAt (fun ψ : ℝ ↦ q / Real.sin ψ ^ q) (Real.pi / 2) :=
      continuousAt_const.div ((Real.continuousAt_rpow_const (Real.sin (Real.pi / 2)) q
        (Or.inl (by simp))).comp (Real.continuous_sin.continuousAt (x := Real.pi / 2)))
        (by simp)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  exact htend_sin.mul htend_int

private lemma norm_basicTerminantSheet_le_sin_rpow_integral_kummer {p : ℂ} (hp : 0 < p.re)
    {r φ : ℝ} (hr : 0 < r) (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2) :
    ‖basicTerminantSheet p ((Real.log r : ℂ) + (φ : ℂ) * Complex.I)‖ ≤
      1 / 2 + ‖p‖ / (2 * p.re) *
          ((p.re / Real.sin φ ^ p.re) * ∫ β in (0 : ℝ)..φ, Real.sin β ^ (p.re - 1)) *
          max 1 (Real.exp (-p.im * φ)) +
        1 / 2 * max 1 (Real.exp (p.im * (Real.pi / 2 - φ))) := by
  have hopen : ∀ {ψ : ℝ}, 0 < ψ → ψ < Real.pi / 2 →
      ‖basicTerminantSheet p ((Real.log r : ℂ) + (ψ : ℂ) * Complex.I)‖ ≤
        1 / 2 + ‖p‖ / (2 * p.re) *
            ((p.re / Real.sin ψ ^ p.re) * ∫ β in (0 : ℝ)..ψ, Real.sin β ^ (p.re - 1)) *
            max 1 (Real.exp (-p.im * ψ)) +
          1 / 2 * max 1 (Real.exp (p.im * (Real.pi / 2 - ψ))) := fun {ψ} hψ0 hψpi ↦ by
    let w : ℂ := (Real.log r : ℂ) + (ψ : ℂ) * Complex.I
    let u₁ : ℂ := w - Real.pi / 2 * Complex.I
    let u₂ : ℂ := w + Real.pi / 2 * Complex.I
    have hu₁_im : u₁.im = ψ - Real.pi / 2 := by dsimp only [u₁, w]; simp
    have hu₂_eq : u₂ = (Real.log r : ℂ) + ((ψ + Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      dsimp only [u₂, w]; push_cast; ring
    have h1 := norm_exp_mul_upperGammaSheet_le_kummer hp (u := u₁)
      (by rw [hu₁_im]; exact abs_le.2 ⟨by linarith, by linarith⟩)
    rw [hu₁_im, show -p.im * (ψ - Real.pi / 2) = p.im * (Real.pi / 2 - ψ) by ring] at h1
    have h2 := propB4_upper_term_le hp hr hψ0 hψpi
    rw [← hu₂_eq] at h2
    rw [basicTerminantSheet_eq_midpoint, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    refine (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add h1 h2))
      zero_le_two).trans_eq ?_
    ring
  rcases hφpi.eq_or_lt with rfl | hφlt
  · have hlhs : Tendsto (fun ψ : ℝ ↦
        ‖basicTerminantSheet p ((Real.log r : ℂ) + (ψ : ℂ) * Complex.I)‖)
        (𝓝[<] (Real.pi / 2))
        (𝓝 ‖basicTerminantSheet p ((Real.log r : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)‖) :=
      (((differentiable_basicTerminantSheet_right p).continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).norm
        ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have htend_m1 : Tendsto (fun ψ : ℝ ↦ max 1 (Real.exp (-p.im * ψ))) (𝓝[<] (Real.pi / 2))
        (𝓝 (max 1 (Real.exp (-p.im * (Real.pi / 2))))) := by
      have hc : ContinuousAt (fun ψ : ℝ ↦ max 1 (Real.exp (-p.im * ψ))) (Real.pi / 2) := by
        fun_prop
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have htend_m2 : Tendsto (fun ψ : ℝ ↦ max 1 (Real.exp (p.im * (Real.pi / 2 - ψ))))
        (𝓝[<] (Real.pi / 2)) (𝓝 (max 1 (Real.exp (p.im * (Real.pi / 2 - Real.pi / 2))))) := by
      have hc : ContinuousAt (fun ψ : ℝ ↦ max 1 (Real.exp (p.im * (Real.pi / 2 - ψ))))
          (Real.pi / 2) := by fun_prop
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hrhs := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).add
      (((tendsto_const_nhds (x := ‖p‖ / (2 * p.re))).mul
        (tendsto_normalized_sin_rpow_integral hp)).mul htend_m1)).add
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul htend_m2)
    exact le_of_tendsto_of_tendsto hlhs hrhs (by
      filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with ψ hψ
      exact hopen hψ.1 hψ.2)
  · exact hopen hφ0 hφlt

private lemma norm_basicTerminantSheet_le_sin_rpow_integral_stieltjes {p : ℂ} (hp : 0 < p.re)
    {r φ : ℝ} (hr : 0 < r) (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2) :
    ‖basicTerminantSheet p ((Real.log r : ℂ) + (φ : ℂ) * Complex.I)‖ ≤
      1 / 2 + ‖p‖ / (2 * p.re) *
          ((p.re / Real.sin φ ^ p.re) * ∫ β in (0 : ℝ)..φ, Real.sin β ^ (p.re - 1)) *
          max 1 (Real.exp (-p.im * φ)) +
        Real.Gamma p.re / (2 * ‖Complex.Gamma p‖) := by
  have hopen : ∀ {ψ : ℝ}, 0 < ψ → ψ < Real.pi / 2 →
      ‖basicTerminantSheet p ((Real.log r : ℂ) + (ψ : ℂ) * Complex.I)‖ ≤
        1 / 2 + ‖p‖ / (2 * p.re) *
            ((p.re / Real.sin ψ ^ p.re) * ∫ β in (0 : ℝ)..ψ, Real.sin β ^ (p.re - 1)) *
            max 1 (Real.exp (-p.im * ψ)) +
          Real.Gamma p.re / (2 * ‖Complex.Gamma p‖) := fun {ψ} hψ0 hψpi ↦ by
    let w : ℂ := (Real.log r : ℂ) + (ψ : ℂ) * Complex.I
    let u₁ : ℂ := w - Real.pi / 2 * Complex.I
    let u₂ : ℂ := w + Real.pi / 2 * Complex.I
    have hu₁_im : u₁.im = ψ - Real.pi / 2 := by dsimp only [u₁, w]; simp
    have hu₂_eq : u₂ = (Real.log r : ℂ) + ((ψ + Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      dsimp only [u₂, w]; push_cast; ring
    have h1 := norm_exp_mul_upperGammaSheet_le_stieltjes hp (u := u₁)
      (by rw [hu₁_im]; exact abs_le.2 ⟨by linarith, by linarith⟩)
    have h2 := propB4_upper_term_le hp hr hψ0 hψpi
    rw [← hu₂_eq] at h2
    rw [basicTerminantSheet_eq_midpoint, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    refine (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add h1 h2))
      zero_le_two).trans_eq ?_
    ring
  rcases hφpi.eq_or_lt with rfl | hφlt
  · have hlhs : Tendsto (fun ψ : ℝ ↦
        ‖basicTerminantSheet p ((Real.log r : ℂ) + (ψ : ℂ) * Complex.I)‖)
        (𝓝[<] (Real.pi / 2))
        (𝓝 ‖basicTerminantSheet p ((Real.log r : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)‖) :=
      (((differentiable_basicTerminantSheet_right p).continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).norm
        ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have htend_m1 : Tendsto (fun ψ : ℝ ↦ max 1 (Real.exp (-p.im * ψ))) (𝓝[<] (Real.pi / 2))
        (𝓝 (max 1 (Real.exp (-p.im * (Real.pi / 2))))) := by
      have hc : ContinuousAt (fun ψ : ℝ ↦ max 1 (Real.exp (-p.im * ψ))) (Real.pi / 2) := by
        fun_prop
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hrhs := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).add
      (((tendsto_const_nhds (x := ‖p‖ / (2 * p.re))).mul
        (tendsto_normalized_sin_rpow_integral hp)).mul htend_m1)).add
      (tendsto_const_nhds (x := Real.Gamma p.re / (2 * ‖Complex.Gamma p‖)))
    exact le_of_tendsto_of_tendsto hlhs hrhs (by
      filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with ψ hψ
      exact hopen hψ.1 hψ.2)
  · exact hopen hφ0 hφlt

private lemma propB4_log_eq {z : ℂ} (hz1 : Real.pi / 4 < z.arg) :
    z ≠ 0 ∧ Complex.log z = (Real.log ‖z‖ : ℂ) + (z.arg : ℂ) * Complex.I := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, Complex.arg_zero] at hz1; linarith [Real.pi_pos]
  exact ⟨hz0, by apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]⟩

/-- **Proposition B.4**, first hypergeometric bound (`paper.tex:731`, upper sign): for `0 < p.re`
and `π / 4 < z.arg ≤ π / 2`. -/
theorem norm_basicTerminant_le_hypergeom_add_half_of_pos_arg {p z : ℂ} (hp : 0 < p.re)
    (hz1 : Real.pi / 4 < z.arg) (hz2 : z.arg ≤ Real.pi / 2) :
    ‖basicTerminant p z‖ ≤
      1 / 2 + ‖p‖ / (2 * p.re) * Real.Gamma (p.re / 2 + 1) *
          (Complex.regularizedGaussHGFun (1 / 2) (p.re / 2 : ℂ) (p.re / 2 + 1 : ℂ)
            ((Real.sin z.arg ^ 2 : ℝ) : ℂ)).re *
          max 1 (Real.exp (-p.im * z.arg)) +
        1 / 2 * max 1 (Real.exp (p.im * (Real.pi / 2 - z.arg))) := by
  obtain ⟨hz0, hlog⟩ := propB4_log_eq hz1
  have hzpos : 0 < z.arg := lt_trans (by positivity) hz1
  have hbd := norm_basicTerminantSheet_le_sin_rpow_integral_kummer hp (norm_pos_iff.2 hz0)
    hzpos hz2
  rw [← hlog, ← basicTerminant_of_ne_zero p hz0] at hbd
  rw [Real.integral_sin_pow_div_sin_rpow_eq_regularizedGaussHGFun hp hzpos hz2] at hbd
  exact hbd.trans_eq (by ring)

/-- **Proposition B.4**, first `watsonChi` bound (`paper.tex:732`, upper sign): for `0 < p.re`
and `π / 4 < z.arg ≤ π / 2`. -/
theorem norm_basicTerminant_le_watsonChi_add_half_of_pos_arg {p z : ℂ} (hp : 0 < p.re)
    (hz1 : Real.pi / 4 < z.arg) (hz2 : z.arg ≤ Real.pi / 2) :
    ‖basicTerminant p z‖ ≤
      1 / 2 + ‖p‖ / (2 * p.re) * Real.watsonChi p.re * max 1 (Real.exp (-p.im * z.arg)) +
        1 / 2 * max 1 (Real.exp (p.im * (Real.pi / 2 - z.arg))) := by
  refine (norm_basicTerminant_le_hypergeom_add_half_of_pos_arg hp hz1 hz2).trans ?_
  have hchi := Real.gamma_mul_re_regularizedGaussHGFun_le_watsonChi hp (sq_nonneg _)
    (Real.sin_sq_le_one z.arg)
  have hfac : ‖p‖ / (2 * p.re) * Real.Gamma (p.re / 2 + 1) *
      (Complex.regularizedGaussHGFun (1 / 2) (p.re / 2 : ℂ) (p.re / 2 + 1 : ℂ)
        ((Real.sin z.arg ^ 2 : ℝ) : ℂ)).re =
      ‖p‖ / (2 * p.re) * (Real.Gamma (p.re / 2 + 1) *
        (Complex.regularizedGaussHGFun (1 / 2) (p.re / 2 : ℂ) (p.re / 2 + 1 : ℂ)
          ((Real.sin z.arg ^ 2 : ℝ) : ℂ)).re) := by ring
  rw [hfac]
  gcongr

/-- **Proposition B.4**, second hypergeometric bound (`paper.tex:736`, upper sign): for
`0 < p.re` and `π / 4 < z.arg ≤ π / 2`. -/
theorem norm_basicTerminant_le_hypergeom_add_half_gamma_of_pos_arg {p z : ℂ} (hp : 0 < p.re)
    (hz1 : Real.pi / 4 < z.arg) (hz2 : z.arg ≤ Real.pi / 2) :
    ‖basicTerminant p z‖ ≤
      1 / 2 + ‖p‖ / (2 * p.re) * Real.Gamma (p.re / 2 + 1) *
          (Complex.regularizedGaussHGFun (1 / 2) (p.re / 2 : ℂ) (p.re / 2 + 1 : ℂ)
            ((Real.sin z.arg ^ 2 : ℝ) : ℂ)).re *
          max 1 (Real.exp (-p.im * z.arg)) +
        Real.Gamma p.re / (2 * ‖Complex.Gamma p‖) := by
  obtain ⟨hz0, hlog⟩ := propB4_log_eq hz1
  have hzpos : 0 < z.arg := lt_trans (by positivity) hz1
  have hbd := norm_basicTerminantSheet_le_sin_rpow_integral_stieltjes hp (norm_pos_iff.2 hz0)
    hzpos hz2
  rw [← hlog, ← basicTerminant_of_ne_zero p hz0] at hbd
  rw [Real.integral_sin_pow_div_sin_rpow_eq_regularizedGaussHGFun hp hzpos hz2] at hbd
  exact hbd.trans_eq (by ring)

/-- **Proposition B.4**, second `watsonChi` bound (`paper.tex:737`, upper sign): for `0 < p.re`
and `π / 4 < z.arg ≤ π / 2`. -/
theorem norm_basicTerminant_le_watsonChi_add_half_gamma_of_pos_arg {p z : ℂ} (hp : 0 < p.re)
    (hz1 : Real.pi / 4 < z.arg) (hz2 : z.arg ≤ Real.pi / 2) :
    ‖basicTerminant p z‖ ≤
      1 / 2 + ‖p‖ / (2 * p.re) * Real.watsonChi p.re * max 1 (Real.exp (-p.im * z.arg)) +
        Real.Gamma p.re / (2 * ‖Complex.Gamma p‖) := by
  refine (norm_basicTerminant_le_hypergeom_add_half_gamma_of_pos_arg hp hz1 hz2).trans ?_
  have hchi := Real.gamma_mul_re_regularizedGaussHGFun_le_watsonChi hp (sq_nonneg _)
    (Real.sin_sq_le_one z.arg)
  have hfac : ‖p‖ / (2 * p.re) * Real.Gamma (p.re / 2 + 1) *
      (Complex.regularizedGaussHGFun (1 / 2) (p.re / 2 : ℂ) (p.re / 2 + 1 : ℂ)
        ((Real.sin z.arg ^ 2 : ℝ) : ℂ)).re =
      ‖p‖ / (2 * p.re) * (Real.Gamma (p.re / 2 + 1) *
        (Complex.regularizedGaussHGFun (1 / 2) (p.re / 2 : ℂ) (p.re / 2 + 1 : ℂ)
          ((Real.sin z.arg ^ 2 : ℝ) : ℂ)).re) := by ring
  rw [hfac]
  gcongr

private lemma propB4_conj (p : ℂ) {z : ℂ} (hz1 : -(Real.pi / 2) ≤ z.arg)
    (hz2 : z.arg < -(Real.pi / 4)) :
    ‖basicTerminant p z‖ = ‖basicTerminant (starRingEnd ℂ p) (starRingEnd ℂ z)‖ ∧
      (starRingEnd ℂ z).arg = -z.arg ∧
      Real.pi / 4 < (starRingEnd ℂ z).arg ∧ (starRingEnd ℂ z).arg ≤ Real.pi / 2 := by
  have hz_pi : z.arg ≠ Real.pi := by linarith [Real.pi_pos]
  have harg : (starRingEnd ℂ z).arg = -z.arg := by
    rw [Complex.arg_conj, ite_eq_right_iff.mpr fun h ↦ absurd h hz_pi]
  exact ⟨by rw [basicTerminant_conj p hz_pi, Complex.norm_conj], harg, by linarith, by linarith⟩

/-- **Proposition B.4**, first hypergeometric bound (`paper.tex:731`, lower sign): for `0 < p.re`
and `-π / 2 ≤ z.arg < -π / 4`. -/
theorem norm_basicTerminant_le_hypergeom_add_half_of_neg_arg {p z : ℂ} (hp : 0 < p.re)
    (hz1 : -(Real.pi / 2) ≤ z.arg) (hz2 : z.arg < -(Real.pi / 4)) :
    ‖basicTerminant p z‖ ≤
      1 / 2 + ‖p‖ / (2 * p.re) * Real.Gamma (p.re / 2 + 1) *
          (Complex.regularizedGaussHGFun (1 / 2) (p.re / 2 : ℂ) (p.re / 2 + 1 : ℂ)
            ((Real.sin z.arg ^ 2 : ℝ) : ℂ)).re *
          max 1 (Real.exp (-p.im * z.arg)) +
        1 / 2 * max 1 (Real.exp (p.im * (-(Real.pi / 2) - z.arg))) := by
  obtain ⟨hc, harg, h1, h2⟩ := propB4_conj p hz1 hz2
  rw [hc]
  simpa only [harg, Real.sin_neg, neg_sq, Complex.conj_re, Complex.conj_im, Complex.norm_conj,
    show -(-p.im) * -z.arg = -p.im * z.arg by ring,
    show (-p.im) * (Real.pi / 2 - -z.arg) = p.im * (-(Real.pi / 2) - z.arg) by ring] using
    norm_basicTerminant_le_hypergeom_add_half_of_pos_arg (p := starRingEnd ℂ p)
      (z := starRingEnd ℂ z) (by simpa using hp) h1 h2

/-- **Proposition B.4**, first `watsonChi` bound (`paper.tex:732`, lower sign): for `0 < p.re`
and `-π / 2 ≤ z.arg < -π / 4`. -/
theorem norm_basicTerminant_le_watsonChi_add_half_of_neg_arg {p z : ℂ} (hp : 0 < p.re)
    (hz1 : -(Real.pi / 2) ≤ z.arg) (hz2 : z.arg < -(Real.pi / 4)) :
    ‖basicTerminant p z‖ ≤
      1 / 2 + ‖p‖ / (2 * p.re) * Real.watsonChi p.re * max 1 (Real.exp (-p.im * z.arg)) +
        1 / 2 * max 1 (Real.exp (p.im * (-(Real.pi / 2) - z.arg))) := by
  obtain ⟨hc, harg, h1, h2⟩ := propB4_conj p hz1 hz2
  rw [hc]
  simpa only [harg, Complex.conj_re, Complex.conj_im, Complex.norm_conj,
    show -(-p.im) * -z.arg = -p.im * z.arg by ring,
    show (-p.im) * (Real.pi / 2 - -z.arg) = p.im * (-(Real.pi / 2) - z.arg) by ring] using
    norm_basicTerminant_le_watsonChi_add_half_of_pos_arg (p := starRingEnd ℂ p)
      (z := starRingEnd ℂ z) (by simpa using hp) h1 h2

/-- **Proposition B.4**, second hypergeometric bound (`paper.tex:736`, lower sign): for
`0 < p.re` and `-π / 2 ≤ z.arg < -π / 4`. -/
theorem norm_basicTerminant_le_hypergeom_add_half_gamma_of_neg_arg {p z : ℂ} (hp : 0 < p.re)
    (hz1 : -(Real.pi / 2) ≤ z.arg) (hz2 : z.arg < -(Real.pi / 4)) :
    ‖basicTerminant p z‖ ≤
      1 / 2 + ‖p‖ / (2 * p.re) * Real.Gamma (p.re / 2 + 1) *
          (Complex.regularizedGaussHGFun (1 / 2) (p.re / 2 : ℂ) (p.re / 2 + 1 : ℂ)
            ((Real.sin z.arg ^ 2 : ℝ) : ℂ)).re *
          max 1 (Real.exp (-p.im * z.arg)) +
        Real.Gamma p.re / (2 * ‖Complex.Gamma p‖) := by
  obtain ⟨hc, harg, h1, h2⟩ := propB4_conj p hz1 hz2
  rw [hc]
  simpa only [harg, Real.sin_neg, neg_sq, Complex.conj_re, Complex.conj_im, Complex.norm_conj,
    Complex.Gamma_conj, show -(-p.im) * -z.arg = -p.im * z.arg by ring] using
    norm_basicTerminant_le_hypergeom_add_half_gamma_of_pos_arg (p := starRingEnd ℂ p)
      (z := starRingEnd ℂ z) (by simpa using hp) h1 h2

/-- **Proposition B.4**, second `watsonChi` bound (`paper.tex:737`, lower sign): for `0 < p.re`
and `-π / 2 ≤ z.arg < -π / 4`. -/
theorem norm_basicTerminant_le_watsonChi_add_half_gamma_of_neg_arg {p z : ℂ} (hp : 0 < p.re)
    (hz1 : -(Real.pi / 2) ≤ z.arg) (hz2 : z.arg < -(Real.pi / 4)) :
    ‖basicTerminant p z‖ ≤
      1 / 2 + ‖p‖ / (2 * p.re) * Real.watsonChi p.re * max 1 (Real.exp (-p.im * z.arg)) +
        Real.Gamma p.re / (2 * ‖Complex.Gamma p‖) := by
  obtain ⟨hc, harg, h1, h2⟩ := propB4_conj p hz1 hz2
  rw [hc]
  simpa only [harg, Complex.conj_re, Complex.conj_im, Complex.norm_conj, Complex.Gamma_conj,
    show -(-p.im) * -z.arg = -p.im * z.arg by ring] using
    norm_basicTerminant_le_watsonChi_add_half_gamma_of_pos_arg (p := starRingEnd ℂ p)
      (z := starRingEnd ℂ z) (by simpa using hp) h1 h2

end PropositionB4

/-! ### 3. Proposition B.5 (`\label{eq105}`, `paper.tex:745-760`) -/

section PropositionB5

/-- Exact monodromy identity for `basicTerminantSheet` across `w ↦ w - π * I` (`paper.tex:748`
sheet step): for all `p ∉ -ℕ` and `w : ℂ`,
`Π_p(e^w) - Π_p(e^{w - πi}) = (iπ / Γ(p)) exp(p(w - πi/2) + i e^w)`. -/
theorem basicTerminantSheet_sub_sub_pi_I {p : ℂ} (hp : ∀ n : ℕ, p ≠ -(n : ℂ)) (w : ℂ) :
    basicTerminantSheet p w - basicTerminantSheet p (w - Real.pi * Complex.I) =
      Complex.I * Real.pi / Complex.Gamma p *
        Complex.exp (p * (w - Real.pi / 2 * Complex.I) + Complex.I * Complex.exp w) := by
  have h_nonint : ∀ {q : ℂ}, (∀ m : ℤ, q ≠ (m : ℂ)) →
      basicTerminantSheet q w - basicTerminantSheet q (w - Real.pi * Complex.I) =
        Complex.I * Real.pi / Complex.Gamma q *
          Complex.exp (q * (w - Real.pi / 2 * Complex.I) + Complex.I * Complex.exp w) := by
    intro q hq
    have hq_nat : ∀ n : ℕ, q ≠ -(n : ℂ) := fun n h ↦
      hq (-(n : ℤ)) (by rw [Int.cast_neg, Int.cast_natCast]; exact h)
    have h1q_nat : ∀ n : ℕ, 1 - q ≠ -(n : ℂ) := fun n h ↦
      hq (1 + (n : ℤ)) (by push_cast; linear_combination -h)
    let u₀ : ℂ := w - Real.pi / 2 * Complex.I
    let u₁ : ℂ := w + Real.pi / 2 * Complex.I
    let u₂ : ℂ := w - 3 * Real.pi / 2 * Complex.I
    have hu₁_eq : u₁ = u₂ + 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) := by
      dsimp only [u₁, u₂]; push_cast; ring
    have hu₂_shift : (w - Real.pi * Complex.I) - Real.pi / 2 * Complex.I = u₂ := by
      dsimp only [u₂]; ring
    have hu₀_shift : (w - Real.pi * Complex.I) + Real.pi / 2 * Complex.I = u₀ := by
      dsimp only [u₀]; ring
    have hexp_pi2 : Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) = Complex.I := by
      rw [show (Real.pi / 2 : ℂ) * Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
          push_cast; rfl, Complex.exp_ofReal_mul_I]
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hexp_u₁ : Complex.exp u₁ = Complex.I * Complex.exp w := by
      dsimp only [u₁]
      rw [Complex.exp_add, hexp_pi2, mul_comm]
    have hexp_u₁_u₂ : Complex.exp u₁ = Complex.exp u₂ := by
      rw [hu₁_eq, Complex.exp_add, Int.cast_one, mul_one, Complex.exp_two_pi_mul_I, mul_one]
    have hmono := Complex.upperGammaSheet_add_two_pi_I_mul_int h1q_nat u₂ 1
    rw [← hu₁_eq, Int.cast_one, mul_one] at hmono
    have hdiff_mid : basicTerminantSheet q w - basicTerminantSheet q (w - Real.pi * Complex.I) =
        (Complex.exp (q * u₁ + Complex.exp u₁) * Complex.upperGammaSheet (1 - q) u₁ -
         Complex.exp (q * u₂ + Complex.exp u₂) * Complex.upperGammaSheet (1 - q) u₂) / 2 := by
      rw [basicTerminantSheet_eq_midpoint, basicTerminantSheet_eq_midpoint, hu₂_shift, hu₀_shift]
      change (Complex.exp (q * u₀ + Complex.exp u₀) * Complex.upperGammaSheet (1 - q) u₀ +
        Complex.exp (q * u₁ + Complex.exp u₁) * Complex.upperGammaSheet (1 - q) u₁) / 2 -
        (Complex.exp (q * u₂ + Complex.exp u₂) * Complex.upperGammaSheet (1 - q) u₂ +
        Complex.exp (q * u₀ + Complex.exp u₀) * Complex.upperGammaSheet (1 - q) u₀) / 2 = _
      ring
    have hcancel : Complex.exp (q * u₁ + Complex.exp u₁) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 - q)) =
        Complex.exp (q * u₂ + Complex.exp u₂) := by
      rw [← Complex.exp_add, ← hexp_u₁_u₂]
      nth_rw 1 [hu₁_eq]
      rw [Int.cast_one, mul_one,
        show q * (u₂ + 2 * (Real.pi : ℂ) * Complex.I) + Complex.exp u₁ +
          2 * (Real.pi : ℂ) * Complex.I * (1 - q) =
          (q * u₂ + Complex.exp u₁) + 2 * (Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hsin_eq : Complex.exp (q * u₁) *
        (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 - q))) =
        Complex.exp (q * u₀) * (2 * Complex.I * Complex.sin ((Real.pi : ℂ) * q)) := by
      have h2pi : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 - q)) =
          Complex.exp (-((2 * (Real.pi : ℂ) * Complex.I) * q)) := by
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 - q) =
            2 * (Real.pi : ℂ) * Complex.I + -(2 * (Real.pi : ℂ) * Complex.I * q) by ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
      have hu₁₀ : u₁ = u₀ + (Real.pi : ℂ) * Complex.I := by dsimp only [u₁, u₀]; ring
      have hsub : Complex.exp (q * ((Real.pi : ℂ) * Complex.I)) *
          (1 - Complex.exp (-((2 * (Real.pi : ℂ) * Complex.I) * q))) =
          2 * Complex.I * Complex.sin ((Real.pi : ℂ) * q) := by
        rw [mul_sub, mul_one, ← Complex.exp_add, Complex.sin]
        have he1 : Complex.exp (q * ((Real.pi : ℂ) * Complex.I)) =
            Complex.exp ((Real.pi : ℂ) * q * Complex.I) := by congr 1; ring
        have he2 : Complex.exp (q * ((Real.pi : ℂ) * Complex.I) +
            -((2 * (Real.pi : ℂ) * Complex.I) * q)) =
            Complex.exp (-((Real.pi : ℂ) * q) * Complex.I) := by congr 1; ring
        rw [he1, he2]
        calc Complex.exp ((Real.pi : ℂ) * q * Complex.I) -
              Complex.exp (-((Real.pi : ℂ) * q) * Complex.I)
            = Complex.I ^ 2 * (Complex.exp (-((Real.pi : ℂ) * q) * Complex.I) -
                Complex.exp ((Real.pi : ℂ) * q * Complex.I)) := by
              rw [Complex.I_sq]; ring
          _ = 2 * Complex.I * ((Complex.exp (-((Real.pi : ℂ) * q) * Complex.I) -
                Complex.exp ((Real.pi : ℂ) * q * Complex.I)) * Complex.I / 2) := by ring
      rw [h2pi, hu₁₀, mul_add, Complex.exp_add, mul_assoc, hsub]
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * q) ≠ 0 := by
      intro h0
      obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h0
      have hq_k : q = (k : ℂ) := by
        apply mul_right_injective₀ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
        dsimp only; rw [hk, mul_comm]
      exact hq k hq_k
    have hrefl : Complex.sin ((Real.pi : ℂ) * q) * Complex.Gamma (1 - q) =
        (Real.pi : ℂ) / Complex.Gamma q := by
      have hG := Complex.Gamma_mul_Gamma_one_sub q
      have hGq : Complex.Gamma q ≠ 0 := Complex.Gamma_ne_zero hq_nat
      rw [eq_div_iff hGq]
      calc Complex.sin ((Real.pi : ℂ) * q) * Complex.Gamma (1 - q) * Complex.Gamma q
          = Complex.sin ((Real.pi : ℂ) * q) * (Complex.Gamma q * Complex.Gamma (1 - q)) := by ring
        _ = Complex.sin ((Real.pi : ℂ) * q) * ((Real.pi : ℂ) /
              Complex.sin ((Real.pi : ℂ) * q)) := by rw [hG]
        _ = (Real.pi : ℂ) := mul_div_cancel₀ _ hsin_ne
    rw [hdiff_mid, hmono, mul_add, ← mul_assoc, hcancel, add_sub_cancel_left]
    rw [Complex.exp_add (q * u₁), hexp_u₁]
    calc (Complex.exp (q * u₁) * Complex.exp (Complex.I * Complex.exp w) *
            ((1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 - q))) *
              Complex.Gamma (1 - q))) / 2
        = (Complex.exp (q * u₁) * (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 - q))) *
            Complex.Gamma (1 - q) * Complex.exp (Complex.I * Complex.exp w)) / 2 := by ring
      _ = (Complex.exp (q * u₀) * (2 * Complex.I * Complex.sin ((Real.pi : ℂ) * q)) *
            Complex.Gamma (1 - q) * Complex.exp (Complex.I * Complex.exp w)) / 2 := by
          rw [hsin_eq]
      _ = Complex.I * (Complex.sin ((Real.pi : ℂ) * q) * Complex.Gamma (1 - q)) *
            (Complex.exp (q * u₀) * Complex.exp (Complex.I * Complex.exp w)) := by ring
      _ = Complex.I * Real.pi / Complex.Gamma q *
            Complex.exp (q * u₀ + Complex.I * Complex.exp w) := by
          rw [hrefl, ← Complex.exp_add]; ring
  have h_avoid : ∃ δ > (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) δ, ∀ m : ℤ, p + (t : ℂ) ≠ (m : ℂ) := by
    by_cases him : p.im = 0
    · let k : ℤ := ⌊p.re⌋
      refine ⟨(k : ℝ) + 1 - p.re, sub_pos.2 (Int.lt_floor_add_one p.re), fun t ht m hm ↦ ?_⟩
      have hre : p.re + t = (m : ℝ) := by
        simpa using congrArg Complex.re hm
      have hkm1 : (k : ℝ) < (m : ℝ) := lt_of_le_of_lt (Int.floor_le p.re) (by linarith [ht.1])
      have hkm2 : (m : ℝ) < (k : ℝ) + 1 := by linarith [ht.2]
      have hk1 : k < m := by exact_mod_cast hkm1
      have hk2 : m < k + 1 := by exact_mod_cast hkm2
      omega
    · refine ⟨1, zero_lt_one, fun t _ m hm ↦ him ?_⟩
      simpa using congrArg Complex.im hm
  obtain ⟨δ, hδ, havoid⟩ := h_avoid
  let L : ℝ → ℂ := fun t ↦
    basicTerminantSheet (p + (t : ℂ)) w -
      basicTerminantSheet (p + (t : ℂ)) (w - Real.pi * Complex.I)
  let R : ℝ → ℂ := fun t ↦
    Complex.I * Real.pi / Complex.Gamma (p + (t : ℂ)) *
      Complex.exp ((p + (t : ℂ)) * (w - Real.pi / 2 * Complex.I) + Complex.I * Complex.exp w)
  have hL_cont : ContinuousAt L 0 := by
    have hc1 : ContinuousAt (fun t : ℝ ↦ basicTerminantSheet (p + (t : ℂ)) w) 0 :=
      ((differentiable_basicTerminantSheet_left w).continuous.comp
        ((continuous_const : Continuous fun _ : ℝ ↦ p).add
          Complex.continuous_ofReal)).continuousAt
    have hc2 : ContinuousAt
        (fun t : ℝ ↦ basicTerminantSheet (p + (t : ℂ)) (w - Real.pi * Complex.I)) 0 :=
      ((differentiable_basicTerminantSheet_left (w - Real.pi * Complex.I)).continuous.comp
        ((continuous_const : Continuous fun _ : ℝ ↦ p).add
          Complex.continuous_ofReal)).continuousAt
    exact hc1.sub hc2
  have hR_cont : ContinuousAt R 0 := by
    have hadd : ContinuousAt (fun t : ℝ ↦ p + (t : ℂ)) 0 :=
      (continuous_const.add Complex.continuous_ofReal).continuousAt
    have hG : ContinuousAt (fun t : ℝ ↦ Complex.Gamma (p + (t : ℂ))) 0 :=
      (Complex.differentiableAt_Gamma p hp).continuousAt.comp_of_eq hadd (by simp)
    have hexp : ContinuousAt (fun t : ℝ ↦
        Complex.exp ((p + (t : ℂ)) * (w - Real.pi / 2 * Complex.I) + Complex.I * Complex.exp w))
        0 := by fun_prop
    exact (continuousAt_const.div hG (by simpa using Complex.Gamma_ne_zero hp)).mul hexp
  have heq_ev : L =ᶠ[𝓝[>] (0 : ℝ)] R := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    exact h_nonint (havoid t ht)
  have hL_lim : Tendsto L (𝓝[>] (0 : ℝ)) (𝓝 (L 0)) :=
    hL_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hR_lim : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 (R 0)) :=
    hR_cont.tendsto.mono_left nhdsWithin_le_nhds
  have h0 := tendsto_nhds_unique hL_lim (hR_lim.congr' heq_ev.symm)
  simpa [L, R] using h0

/-- Exact monodromy identity for `basicTerminantSheet` across `w ↦ w + π * I`:
`Π_p(e^{w + πi}) - Π_p(e^w) = (iπ / Γ(p)) exp(p(w + πi/2) - i e^w)`. -/
theorem basicTerminantSheet_add_pi_I_sub {p : ℂ} (hp : ∀ n : ℕ, p ≠ -(n : ℂ)) (w : ℂ) :
    basicTerminantSheet p (w + Real.pi * Complex.I) - basicTerminantSheet p w =
      Complex.I * Real.pi / Complex.Gamma p *
        Complex.exp (p * (w + Real.pi / 2 * Complex.I) - Complex.I * Complex.exp w) := by
  have h := basicTerminantSheet_sub_sub_pi_I hp (w + Real.pi * Complex.I)
  rw [add_sub_cancel_right] at h
  refine h.trans ?_
  have hexp : Complex.exp (w + Real.pi * Complex.I) = -Complex.exp w := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  rw [hexp]
  congr 2; ring

private lemma rpow_mul_exp_neg_le {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    x ^ q * Real.exp (-x) ≤ q ^ q * Real.exp (-q) := by
  have hexp := Real.add_one_le_exp (x / q - 1)
  rw [sub_add_cancel] at hexp
  have hpow := Real.rpow_le_rpow (div_pos hx hq).le hexp hq.le
  have hexp_mul : (x / q - 1) * q = x - q := by field_simp [hq.ne']
  rw [Real.div_rpow hx.le hq.le, ← Real.exp_mul, hexp_mul] at hpow
  have hle := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (Real.rpow_pos_of_pos hq q).le) (Real.exp_pos (-x)).le
  rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hq q).ne', mul_assoc, ← Real.exp_add,
    show x - q + -x = -q by ring] at hle
  exact hle

private lemma pi_mul_rpow_mul_exp_neg_lt {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    Real.pi * (x ^ q * Real.exp (-x)) < Real.Gamma q * Real.sqrt (2 * Real.pi * q) / 2 := by
  have hst := Real.sqrt_two_pi_mul_rpow_lt_Gamma hq
  have hpos : 0 < Real.sqrt (2 * Real.pi * q) / 2 := by positivity
  have hmul := mul_lt_mul_of_pos_right hst hpos
  have hsqrt : Real.sqrt (2 * Real.pi * q) = Real.sqrt (2 * Real.pi) * q ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow q]
  have hlhs : (Real.sqrt (2 * Real.pi) * q ^ (q - 1 / 2) * Real.exp (-q)) *
      (Real.sqrt (2 * Real.pi * q) / 2) = Real.pi * (q ^ q * Real.exp (-q)) := by
    rw [hsqrt]
    calc (Real.sqrt (2 * Real.pi) * q ^ (q - 1 / 2) * Real.exp (-q)) *
          (Real.sqrt (2 * Real.pi) * q ^ (1 / 2 : ℝ) / 2)
        = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) / 2 *
            (q ^ (q - 1 / 2) * q ^ (1 / 2 : ℝ)) * Real.exp (-q) := by ring
      _ = (2 * Real.pi) / 2 * q ^ ((q - 1 / 2) + 1 / 2) * Real.exp (-q) := by
          rw [Real.mul_self_sqrt (by positivity), ← Real.rpow_add hq]
      _ = Real.pi * (q ^ q * Real.exp (-q)) := by rw [sub_add_cancel]; ring
  rw [hlhs, mul_div_assoc'] at hmul
  exact (mul_le_mul_of_nonneg_left (rpow_mul_exp_neg_le hq hx) Real.pi_pos.le).trans_lt hmul

private lemma propB5_exp_neg_pi_I_parts {z : ℂ} (hz1 : Real.pi / 2 < z.arg)
    (hz2 : z.arg < Real.pi) :
    let z' : ℂ := z * Complex.exp (-(Real.pi * Complex.I))
    z ≠ 0 ∧ z' ≠ 0 ∧ z'.arg = z.arg - Real.pi ∧
      Complex.log z' = Complex.log z - Real.pi * Complex.I := by
  intro z'
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, Complex.arg_zero] at hz1; linarith [Real.pi_pos]
  have hz'0 : z' ≠ 0 := mul_ne_zero hz0 (Complex.exp_ne_zero _)
  have hprod : z' = (‖z‖ : ℂ) * Complex.exp (((z.arg - Real.pi : ℝ) : ℂ) * Complex.I) := by
    dsimp only [z']
    conv_lhs => lhs; rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have harg : z'.arg = z.arg - Real.pi := by
    rw [hprod, Complex.arg_real_mul _ (norm_pos_iff.mpr hz0), Complex.arg_exp_mul_I,
      (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith, by linarith⟩]
  have hnorm : ‖z'‖ = ‖z‖ := by
    dsimp only [z']
    rw [norm_mul, show -(Real.pi * Complex.I) = ((-Real.pi : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hlog : Complex.log z' = Complex.log z - Real.pi * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re, hnorm]
    · simp [Complex.log_im, harg]
  exact ⟨hz0, hz'0, harg, hlog⟩

/-- **Proposition B.5**, first estimate (`\label{eq105}`, `paper.tex:748`, upper sign): for
`0 < p.re` and `π / 2 < z.arg < π`. -/
theorem norm_basicTerminant_le_sqrt_two_pi_add_of_pos_arg {p z : ℂ} (hp : 0 < p.re)
    (hz1 : Real.pi / 2 < z.arg) (hz2 : z.arg < Real.pi) :
    ‖basicTerminant p z‖ ≤
      Real.exp (p.im * (Real.pi / 2 - z.arg)) * (Real.Gamma p.re / ‖Complex.Gamma p‖) *
          (Real.sqrt (2 * Real.pi * p.re) / (2 * |Real.sin z.arg| ^ p.re)) +
        ‖basicTerminant p (z * Complex.exp (-(Real.pi * Complex.I)))‖ := by
  obtain ⟨hz0, hz'0, _, hlog⟩ := propB5_exp_neg_pi_I_parts hz1 hz2
  have hp_nat : ∀ n : ℕ, p ≠ -(n : ℂ) := fun n h ↦ by
    have hre := congrArg Complex.re h
    rw [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hmono := basicTerminantSheet_sub_sub_pi_I hp_nat (Complex.log z)
  rw [← basicTerminant_of_ne_zero p hz0, ← hlog, ← basicTerminant_of_ne_zero p hz'0,
    Complex.exp_log hz0] at hmono
  have htri : ‖basicTerminant p z‖ ≤
      ‖basicTerminant p z - basicTerminant p (z * Complex.exp (-(Real.pi * Complex.I)))‖ +
        ‖basicTerminant p (z * Complex.exp (-(Real.pi * Complex.I)))‖ := by
    simpa [sub_add_cancel] using norm_add_le
      (basicTerminant p z - basicTerminant p (z * Complex.exp (-(Real.pi * Complex.I))))
      (basicTerminant p (z * Complex.exp (-(Real.pi * Complex.I))))
  refine htri.trans (add_le_add ?_ le_rfl)
  rw [hmono]
  have hsin_pos : 0 < Real.sin z.arg := Real.sin_pos_of_pos_of_lt_pi (by linarith) hz2
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  let x : ℝ := ‖z‖ * Real.sin z.arg
  have hx_pos : 0 < x := mul_pos hnorm_pos hsin_pos
  have hz_im : z.im = x := by
    dsimp only [x]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hre : (p * (Complex.log z - Real.pi / 2 * Complex.I) + Complex.I * z).re =
      p.re * Real.log ‖z‖ + p.im * (Real.pi / 2 - z.arg) - x := by
    rw [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.log_re,
      Complex.log_im]
    simp [hz_im]; ring
  have hexp_norm : ‖Complex.exp (p * (Complex.log z - Real.pi / 2 * Complex.I) +
      Complex.I * z)‖ =
      Real.exp (p.im * (Real.pi / 2 - z.arg)) * (x ^ p.re * Real.exp (-x)) /
        |Real.sin z.arg| ^ p.re := by
    rw [Complex.norm_exp, hre, sub_eq_add_neg, Real.exp_add, Real.exp_add,
      mul_comm p.re, ← Real.rpow_def_of_pos hnorm_pos,
      show ‖z‖ = x / Real.sin z.arg by dsimp only [x]; field_simp [hsin_pos.ne'],
      Real.div_rpow hx_pos.le hsin_pos.le, abs_of_pos hsin_pos]
    ring
  have hpref_norm : ‖Complex.I * Real.pi / Complex.Gamma p‖ = Real.pi / ‖Complex.Gamma p‖ := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hG_pos : 0 < ‖Complex.Gamma p‖ := norm_pos_iff.2 (Complex.Gamma_ne_zero hp_nat)
  have hlt := pi_mul_rpow_mul_exp_neg_lt hp hx_pos
  rw [norm_mul, hpref_norm, hexp_norm]
  calc Real.pi / ‖Complex.Gamma p‖ *
        (Real.exp (p.im * (Real.pi / 2 - z.arg)) * (x ^ p.re * Real.exp (-x)) /
          |Real.sin z.arg| ^ p.re)
      = Real.exp (p.im * (Real.pi / 2 - z.arg)) / (‖Complex.Gamma p‖ * |Real.sin z.arg| ^ p.re) *
          (Real.pi * (x ^ p.re * Real.exp (-x))) := by ring
    _ ≤ Real.exp (p.im * (Real.pi / 2 - z.arg)) / (‖Complex.Gamma p‖ * |Real.sin z.arg| ^ p.re) *
          (Real.Gamma p.re * Real.sqrt (2 * Real.pi * p.re) / 2) := by
        gcongr
    _ = Real.exp (p.im * (Real.pi / 2 - z.arg)) * (Real.Gamma p.re / ‖Complex.Gamma p‖) *
          (Real.sqrt (2 * Real.pi * p.re) / (2 * |Real.sin z.arg| ^ p.re)) := by ring

/-- **Proposition B.5**, second estimate (`\label{eq105}`, `paper.tex:748`, upper sign): for
`0 < p.re` and `π / 2 < z.arg < π`. -/
theorem norm_basicTerminant_le_watsonChi_add_of_pos_arg {p z : ℂ} (hp : 0 < p.re)
    (hz1 : Real.pi / 2 < z.arg) (hz2 : z.arg < Real.pi) :
    ‖basicTerminant p z‖ ≤
      Real.exp (p.im * (Real.pi / 2 - z.arg)) * (Real.Gamma p.re / ‖Complex.Gamma p‖) *
          (Real.watsonChi p.re / |Real.sin z.arg| ^ p.re) +
        ‖basicTerminant p (z * Complex.exp (-(Real.pi * Complex.I)))‖ := by
  refine (norm_basicTerminant_le_sqrt_two_pi_add_of_pos_arg hp hz1 hz2).trans ?_
  have hchi := (Real.sqrt_two_mul_pi_div_two_lt_watsonChi hp).le
  have hsin_pos : 0 < |Real.sin z.arg| := abs_pos.2
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) hz2).ne'
  have hdiv : Real.sqrt (2 * Real.pi * p.re) / (2 * |Real.sin z.arg| ^ p.re) ≤
      Real.watsonChi p.re / |Real.sin z.arg| ^ p.re := by
    rw [show Real.sqrt (2 * Real.pi * p.re) / (2 * |Real.sin z.arg| ^ p.re) =
        (Real.sqrt (2 * Real.pi * p.re) / 2) / |Real.sin z.arg| ^ p.re by ring]
    exact div_le_div_of_nonneg_right hchi (Real.rpow_nonneg (abs_nonneg _) _)
  have hGp := (Real.Gamma_pos_of_pos hp).le
  gcongr

private lemma propB5_conj (p : ℂ) {z : ℂ} (hz1 : -Real.pi < z.arg)
    (hz2 : z.arg < -(Real.pi / 2)) :
    ‖basicTerminant p z‖ = ‖basicTerminant (starRingEnd ℂ p) (starRingEnd ℂ z)‖ ∧
      ‖basicTerminant p (z * Complex.exp (Real.pi * Complex.I))‖ =
        ‖basicTerminant (starRingEnd ℂ p)
          (starRingEnd ℂ z * Complex.exp (-(Real.pi * Complex.I)))‖ ∧
      (starRingEnd ℂ z).arg = -z.arg ∧
      Real.pi / 2 < (starRingEnd ℂ z).arg ∧ (starRingEnd ℂ z).arg < Real.pi := by
  have hz_pi : z.arg ≠ Real.pi := by linarith [Real.pi_pos]
  have harg : (starRingEnd ℂ z).arg = -z.arg := by
    rw [Complex.arg_conj, ite_eq_right_iff.mpr fun h ↦ absurd h hz_pi]
  have h1 : Real.pi / 2 < (starRingEnd ℂ z).arg := by linarith
  have h2 : (starRingEnd ℂ z).arg < Real.pi := by linarith
  obtain ⟨_, _, harg_neg, _⟩ := propB5_exp_neg_pi_I_parts h1 h2
  have hw_pi : (starRingEnd ℂ z * Complex.exp (-(Real.pi * Complex.I))).arg ≠ Real.pi := by
    rw [harg_neg]; linarith
  have hw_conj : starRingEnd ℂ (starRingEnd ℂ z * Complex.exp (-(Real.pi * Complex.I))) =
      z * Complex.exp (Real.pi * Complex.I) := by
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, ← Complex.exp_conj, map_neg,
      map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
  have hc2 := basicTerminant_conj (starRingEnd ℂ p) hw_pi
  rw [RingHomCompTriple.comp_apply, RingHom.id_apply, hw_conj] at hc2
  exact ⟨by rw [basicTerminant_conj p hz_pi, Complex.norm_conj],
    by rw [hc2, Complex.norm_conj], harg, h1, h2⟩

/-- **Proposition B.5**, first estimate (`\label{eq105}`, `paper.tex:748`, lower sign): for
`0 < p.re` and `-π < z.arg < -π / 2`. -/
theorem norm_basicTerminant_le_sqrt_two_pi_add_of_neg_arg {p z : ℂ} (hp : 0 < p.re)
    (hz1 : -Real.pi < z.arg) (hz2 : z.arg < -(Real.pi / 2)) :
    ‖basicTerminant p z‖ ≤
      Real.exp (p.im * (-(Real.pi / 2) - z.arg)) * (Real.Gamma p.re / ‖Complex.Gamma p‖) *
          (Real.sqrt (2 * Real.pi * p.re) / (2 * |Real.sin z.arg| ^ p.re)) +
        ‖basicTerminant p (z * Complex.exp (Real.pi * Complex.I))‖ := by
  obtain ⟨hc1, hc2, harg, h1, h2⟩ := propB5_conj p hz1 hz2
  rw [hc1, hc2]
  simpa only [harg, Real.sin_neg, abs_neg, Complex.conj_re, Complex.conj_im, Complex.Gamma_conj,
    Complex.norm_conj,
    show (-p.im) * (Real.pi / 2 - -z.arg) = p.im * (-(Real.pi / 2) - z.arg) by ring] using
    norm_basicTerminant_le_sqrt_two_pi_add_of_pos_arg (p := starRingEnd ℂ p)
      (z := starRingEnd ℂ z) (by simpa using hp) h1 h2

/-- **Proposition B.5**, second estimate (`\label{eq105}`, `paper.tex:748`, lower sign): for
`0 < p.re` and `-π < z.arg < -π / 2`. -/
theorem norm_basicTerminant_le_watsonChi_add_of_neg_arg {p z : ℂ} (hp : 0 < p.re)
    (hz1 : -Real.pi < z.arg) (hz2 : z.arg < -(Real.pi / 2)) :
    ‖basicTerminant p z‖ ≤
      Real.exp (p.im * (-(Real.pi / 2) - z.arg)) * (Real.Gamma p.re / ‖Complex.Gamma p‖) *
          (Real.watsonChi p.re / |Real.sin z.arg| ^ p.re) +
        ‖basicTerminant p (z * Complex.exp (Real.pi * Complex.I))‖ := by
  obtain ⟨hc1, hc2, harg, h1, h2⟩ := propB5_conj p hz1 hz2
  rw [hc1, hc2]
  simpa only [harg, Real.sin_neg, abs_neg, Complex.conj_re, Complex.conj_im, Complex.Gamma_conj,
    Complex.norm_conj,
    show (-p.im) * (Real.pi / 2 - -z.arg) = p.im * (-(Real.pi / 2) - z.arg) by ring] using
    norm_basicTerminant_le_watsonChi_add_of_pos_arg (p := starRingEnd ℂ p)
      (z := starRingEnd ℂ z) (by simpa using hp) h1 h2

private lemma sectorFactor_mul_exp_neg_pi_I {z : ℂ} (hz1 : Real.pi / 2 < z.arg)
    (hz2 : z.arg < Real.pi) :
    |(z * Complex.exp (-(Real.pi * Complex.I))).arg| < Real.pi / 2 ∧
      sectorFactor (z * Complex.exp (-(Real.pi * Complex.I))) =
        if 3 * Real.pi / 4 ≤ z.arg then 1 else |Real.sin (2 * z.arg)|⁻¹ := by
  obtain ⟨_, _, harg, _⟩ := propB5_exp_neg_pi_I_parts hz1 hz2
  have habs : |(z * Complex.exp (-(Real.pi * Complex.I))).arg| = Real.pi - z.arg := by
    rw [harg, abs_of_neg (by linarith)]; ring
  have hlt : |(z * Complex.exp (-(Real.pi * Complex.I))).arg| < Real.pi / 2 := by
    rw [habs]; linarith
  refine ⟨hlt, ?_⟩
  rw [sectorFactor_def, habs, harg]
  have hiff : Real.pi - z.arg ≤ Real.pi / 4 ↔ 3 * Real.pi / 4 ≤ z.arg := by
    constructor <;> intro h <;> linarith
  have hsin : Real.sin (2 * (z.arg - Real.pi)) = Real.sin (2 * z.arg) := by
    rw [show 2 * (z.arg - Real.pi) = 2 * z.arg - 2 * Real.pi by ring, Real.sin_sub_two_pi]
  simp only [hiff, hsin]

/-- **Proposition B.5 `|z|`-free corollary** (`paper.tex:754`, first estimate, upper sign): for
`0 < p.re` and `π / 2 < z.arg < π`, combining Proposition B.5 with Proposition B.1. -/
theorem norm_basicTerminant_le_sqrt_two_pi_add_sector_of_pos_arg {p z : ℂ} (hp : 0 < p.re)
    (hz1 : Real.pi / 2 < z.arg) (hz2 : z.arg < Real.pi) :
    ‖basicTerminant p z‖ ≤
      Real.exp (p.im * (Real.pi / 2 - z.arg)) * (Real.Gamma p.re / ‖Complex.Gamma p‖) *
          (Real.sqrt (2 * Real.pi * p.re) / (2 * |Real.sin z.arg| ^ p.re)) +
        Real.Gamma p.re / ‖Complex.Gamma p‖ *
          (if 3 * Real.pi / 4 ≤ z.arg then 1 else |Real.sin (2 * z.arg)|⁻¹) := by
  obtain ⟨hlt, hsec⟩ := sectorFactor_mul_exp_neg_pi_I hz1 hz2
  refine (norm_basicTerminant_le_sqrt_two_pi_add_of_pos_arg hp hz1 hz2).trans ?_
  have hb1 := norm_basicTerminant_le_sectorFactor hp hlt
  rw [hsec] at hb1
  gcongr

/-- **Proposition B.5 `|z|`-free corollary** (`paper.tex:754`, second estimate, upper sign): for
`0 < p.re` and `π / 2 < z.arg < π`, combining Proposition B.5 with Proposition B.1. -/
theorem norm_basicTerminant_le_watsonChi_add_sector_of_pos_arg {p z : ℂ} (hp : 0 < p.re)
    (hz1 : Real.pi / 2 < z.arg) (hz2 : z.arg < Real.pi) :
    ‖basicTerminant p z‖ ≤
      Real.exp (p.im * (Real.pi / 2 - z.arg)) * (Real.Gamma p.re / ‖Complex.Gamma p‖) *
          (Real.watsonChi p.re / |Real.sin z.arg| ^ p.re) +
        Real.Gamma p.re / ‖Complex.Gamma p‖ *
          (if 3 * Real.pi / 4 ≤ z.arg then 1 else |Real.sin (2 * z.arg)|⁻¹) := by
  obtain ⟨hlt, hsec⟩ := sectorFactor_mul_exp_neg_pi_I hz1 hz2
  refine (norm_basicTerminant_le_watsonChi_add_of_pos_arg hp hz1 hz2).trans ?_
  have hb1 := norm_basicTerminant_le_sectorFactor hp hlt
  rw [hsec] at hb1
  gcongr

/-- **Proposition B.5 `|z|`-free corollary** (`paper.tex:754`, first estimate, lower sign): for
`0 < p.re` and `-π < z.arg < -π / 2`, combining Proposition B.5 with Proposition B.1. -/
theorem norm_basicTerminant_le_sqrt_two_pi_add_sector_of_neg_arg {p z : ℂ} (hp : 0 < p.re)
    (hz1 : -Real.pi < z.arg) (hz2 : z.arg < -(Real.pi / 2)) :
    ‖basicTerminant p z‖ ≤
      Real.exp (p.im * (-(Real.pi / 2) - z.arg)) * (Real.Gamma p.re / ‖Complex.Gamma p‖) *
          (Real.sqrt (2 * Real.pi * p.re) / (2 * |Real.sin z.arg| ^ p.re)) +
        Real.Gamma p.re / ‖Complex.Gamma p‖ *
          (if z.arg ≤ -(3 * Real.pi / 4) then 1 else |Real.sin (2 * z.arg)|⁻¹) := by
  obtain ⟨hc1, _, harg, h1, h2⟩ := propB5_conj p hz1 hz2
  rw [hc1]
  simpa only [harg, Real.sin_neg, abs_neg, mul_neg, Complex.conj_re, Complex.conj_im,
    Complex.Gamma_conj, Complex.norm_conj,
    show 3 * Real.pi / 4 ≤ -z.arg ↔ z.arg ≤ -(3 * Real.pi / 4) by constructor <;> intro h <;>
      linarith,
    show (-p.im) * (Real.pi / 2 - -z.arg) = p.im * (-(Real.pi / 2) - z.arg) by ring] using
    norm_basicTerminant_le_sqrt_two_pi_add_sector_of_pos_arg (p := starRingEnd ℂ p)
      (z := starRingEnd ℂ z) (by simpa using hp) h1 h2

/-- **Proposition B.5 `|z|`-free corollary** (`paper.tex:754`, second estimate, lower sign): for
`0 < p.re` and `-π < z.arg < -π / 2`, combining Proposition B.5 with Proposition B.1. -/
theorem norm_basicTerminant_le_watsonChi_add_sector_of_neg_arg {p z : ℂ} (hp : 0 < p.re)
    (hz1 : -Real.pi < z.arg) (hz2 : z.arg < -(Real.pi / 2)) :
    ‖basicTerminant p z‖ ≤
      Real.exp (p.im * (-(Real.pi / 2) - z.arg)) * (Real.Gamma p.re / ‖Complex.Gamma p‖) *
          (Real.watsonChi p.re / |Real.sin z.arg| ^ p.re) +
        Real.Gamma p.re / ‖Complex.Gamma p‖ *
          (if z.arg ≤ -(3 * Real.pi / 4) then 1 else |Real.sin (2 * z.arg)|⁻¹) := by
  obtain ⟨hc1, _, harg, h1, h2⟩ := propB5_conj p hz1 hz2
  rw [hc1]
  simpa only [harg, Real.sin_neg, abs_neg, mul_neg, Complex.conj_re, Complex.conj_im,
    Complex.Gamma_conj, Complex.norm_conj,
    show 3 * Real.pi / 4 ≤ -z.arg ↔ z.arg ≤ -(3 * Real.pi / 4) by constructor <;> intro h <;>
      linarith,
    show (-p.im) * (Real.pi / 2 - -z.arg) = p.im * (-(Real.pi / 2) - z.arg) by ring] using
    norm_basicTerminant_le_watsonChi_add_sector_of_pos_arg (p := starRingEnd ℂ p)
      (z := starRingEnd ℂ z) (by simpa using hp) h1 h2

/-- **Watson's two-sided inequality** (`paper.tex:758`): for positive real `p`,
`√(π / 2 * (p + 1 / 2)) < χ(p) < √(π / 2 * (p + 2 / π))`. -/
theorem watsonChi_bounds_of_pos {p : ℝ} (hp : 0 < p) :
    Real.sqrt (Real.pi / 2 * (p + 1 / 2)) < Real.watsonChi p ∧
      Real.watsonChi p < Real.sqrt (Real.pi / 2 * (p + 2 / Real.pi)) :=
  ⟨Real.sqrt_pi_div_two_mul_lt_watsonChi hp, Real.watsonChi_lt_sqrt_pi_div_two_mul hp⟩

end PropositionB5

end Papers.arxiv_2412_19174
