module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nozomi Nakatsuyama, Masatomo Takahashi, "Bertrand types of regular curves and Bertrand framed
curves in the Euclidean 3-space", arXiv:2403.19138 (v1), https://arxiv.org/abs/2403.19138v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2403_19138.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characterizations and Mate Curvatures of $(\mu, \overline{w})$-Bertrand Framed Curves

Formalization of the classification theorems, mate curvature formulas, and structural remarks for
$(\mu, \overline{\mu})$-, $(\mu, \overline{\nu}_1)$-, and $(\mu, \overline{\nu}_2)$-Bertrand
framed curves in Section 4 of Nakatsuyama and Takahashi, *Bertrand types of regular curves and
Bertrand framed curves in the Euclidean 3-space* (`arXiv:2403.19138v1`), stated on canonical
Euclidean 3-space and interval framed-curve carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_19138.isFramedBertrandTypeOn_mu_mu_iff`,
  `Papers.arxiv_2403_19138.framedMu_const_and_line_of_mu_mu`,
  `Papers.arxiv_2403_19138.framedBertrandTypeMate_mu_mu_curvatures`
- `Papers.arxiv_2403_19138.isFramedBertrandTypeOn_mu_nu1_iff`,
  `Papers.arxiv_2403_19138.isFramedBertrandTypeOn_mu_nu1_iff_angle`,
  `Papers.arxiv_2403_19138.mu_nu1_mate_eq_framed_involute`,
  `Papers.arxiv_2403_19138.framedBertrandTypeMate_mu_nu1_curvatures`,
  `Papers.arxiv_2403_19138.isFramedBertrandTypeOn_mu_nu2_iff`,
  `Papers.arxiv_2403_19138.areFramedBertrandTypeMatesOn_mu_nu1_swap_curvatures`

## Source correspondence

Corresponds to the $(\mu, \overline{\mu})$, $(\mu, \overline{\nu}_1)$, and
$(\mu, \overline{\nu}_2)$ results of Section 4 of `arXiv:2403.19138v1`:
- `\label{mu-mu}`: `isFramedBertrandTypeOn_mu_mu_iff`, `framedMu_const_and_line_of_mu_mu`
- `\label{mu-mu_curvature}`: `framedBertrandTypeMate_mu_mu_curvatures`
- `\label{mu-nu1}` + Remark (`main.tex` lines 1441–1444): `isFramedBertrandTypeOn_mu_nu1_iff`,
  `isFramedBertrandTypeOn_mu_nu1_iff_angle`, `mu_nu1_mate_eq_framed_involute`
- `\label{mu-nu1_curvature}`: `framedBertrandTypeMate_mu_nu1_curvatures`
- `\label{mu-nu2}`, `\label{mu-nu1_mu-nu2}`: `isFramedBertrandTypeOn_mu_nu2_iff`,
  `areFramedBertrandTypeMatesOn_mu_nu1_swap_curvatures`

## Formalization Notes

- **Statement discrepancy in `\label{mu-nu1_curvature}` (`arXiv:2403.19138v1`, `main.tex` line
  1455)**: For $(\mu, \overline{\nu}_1)$-mates written as
  $\overline{\gamma}(t) = \gamma(t) - \left(\int \alpha(t)\,dt\right)\mu(t)$, the printed speed
  invariant formula $\overline{\alpha}(t) = -\left(\int \alpha(t)\,dt\right)(m(t)\sin\theta(t) +
  n(t)\cos\theta(t))$ retains an extra minus sign from substituting
  $\lambda(t) = -\int\alpha(t)\,dt$ into
  $\overline{\alpha}(t) = -\lambda(t)(m(t)\sin\theta(t) + n(t)\cos\theta(t))$. The corrected
  identity $\overline{\alpha}(t) = \left(\int \alpha(t)\,dt\right)(m(t)\sin\theta(t) +
  n(t)\cos\theta(t))$ is proved in `framedBertrandTypeMate_mu_nu1_curvatures`, and a concrete
  framed curve pair refuting the printed sign is proved in
  `Papers.arxiv_2403_19138.FramedBertrandTypesWitnesses`.
-/

public section
noncomputable section

namespace Papers.arxiv_2403_19138

open Filter InnerProductGeometry Set Topology
open scoped ContDiff Interval RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private Calculus and Frame Helpers -/

private lemma isRightHandedFrame3_rot1 {t n b : ℝ³} (h : IsRightHandedFrame3 t n b) :
    IsRightHandedFrame3 n b t :=
  (isRightHandedFrame3_iff _ _ _).mpr ⟨h.norm_n, h.norm_b, h.inner_n_b, h.cross3_n_b.symm⟩

private lemma hasDerivWithinAt_base_add_smul_mu {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ γbar : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂) {lam : ℝ → ℝ} {dlam t : ℝ}
    (ht : t ∈ I) (hlam : HasDerivWithinAt lam dlam I t)
    (hEq : ∀ s ∈ I, γbar s = γ s + lam s • framedMu ν₁ ν₂ s) :
    HasDerivWithinAt γbar
      ((framedAlpha γ ν₁ ν₂ I t + dlam) • framedMu ν₁ ν₂ t -
        (lam t * framedM ν₁ ν₂ I t) • ν₁ t - (lam t * framedN ν₁ ν₂ I t) • ν₂ t) I t := by
  have hd := (hasDerivWithinAt_eq_framedAlpha_smul_framedMu hγ ht).add
    (hlam.smul (hasDerivWithinAt_framedMu hγ hI ht))
  refine (hd.congr hEq (hEq t ht)).congr_deriv ?_
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-! ### 1. `(μ, μ̄)`-Bertrand Framed Curves -/

section MuMu
variable {I : Set ℝ} (hI : IsNontrivialInterval I) {γ ν₁ ν₂ : ℝ → ℝ³}
  (hγ : IsFramedCurveOn I γ ν₁ ν₂)

include hI hγ in
/-- A framed curve `(γ, ν₁, ν₂)` on a nontrivial interval `I` is a `(μ, μ̄)`-Bertrand framed curve
if and only if `m(t) = 0` and `n(t) = 0` for all `t ∈ I`. -/
theorem isFramedBertrandTypeOn_mu_mu_iff :
    IsFramedBertrandTypeOn I .mu .mu γ ν₁ ν₂ ↔
      ∀ t ∈ I, framedM ν₁ ν₂ I t = 0 ∧ framedN ν₁ ν₂ I t = 0 := by
  constructor
  · rintro ⟨γbar, ν₁bar, ν₂bar, hm⟩
    rw [areFramedBertrandTypeMatesOn_iff] at hm
    obtain ⟨_, hγbar, lam, hlam_cd, hdnz, hEq, hμEq⟩ := hm
    simp only [framedAxisVec_mu] at hEq hμEq
    have hmul_m : ∀ t ∈ I, lam t * framedM ν₁ ν₂ I t = 0 := fun t ht ↦ by
      have hf := isRightHandedFrame3_framed hγ ht
      have hlam_d := ((hlam_cd.differentiableOn (by simp)) t ht).hasDerivWithinAt
      have hd := (hasDerivWithinAt_base_add_smul_mu hI hγ ht hlam_d hEq).derivWithin
        (hI.uniqueDiffOn t ht)
      have hbar := derivWithin_eq_framedAlpha_smul_framedMu hγbar ht
      rw [← hμEq t ht, hd] at hbar
      have hin := congrArg (fun v ↦ ⟪v, ν₁ t⟫) hbar
      simp only [inner_sub_left, real_inner_smul_left, hf.inner_b_t, hf.inner_t_t, hf.inner_n_t,
        mul_zero, mul_one, zero_sub, sub_zero] at hin
      linarith
    have hmul_n : ∀ t ∈ I, lam t * framedN ν₁ ν₂ I t = 0 := fun t ht ↦ by
      have hf := isRightHandedFrame3_framed hγ ht
      have hlam_d := ((hlam_cd.differentiableOn (by simp)) t ht).hasDerivWithinAt
      have hd := (hasDerivWithinAt_base_add_smul_mu hI hγ ht hlam_d hEq).derivWithin
        (hI.uniqueDiffOn t ht)
      have hbar := derivWithin_eq_framedAlpha_smul_framedMu hγbar ht
      rw [← hμEq t ht, hd] at hbar
      have hin := congrArg (fun v ↦ ⟪v, ν₂ t⟫) hbar
      simp only [inner_sub_left, real_inner_smul_left, hf.inner_b_n, hf.inner_t_n, hf.inner_n_n,
        mul_zero, mul_one, sub_zero, zero_sub] at hin
      linarith
    have hm0 := eq_zero_of_mul_eq_zero_of_denseNonzeroOn
      (contDiffOn_framedM hγ hI).continuousOn hdnz hmul_m
    have hn0 := eq_zero_of_mul_eq_zero_of_denseNonzeroOn
      (contDiffOn_framedN hγ hI).continuousOn hdnz hmul_n
    exact fun t ht ↦ ⟨hm0 t ht, hn0 t ht⟩
  · intro hmn
    let γbar : ℝ → ℝ³ := fun t ↦ γ t + (1 : ℝ) • framedMu ν₁ ν₂ t
    have hγbar : IsFramedCurveOn I γbar ν₁ ν₂ := by
      have hcd_bar : ContDiffOn ℝ ∞ γbar I := by
        simpa [γbar] using hγ.contDiffOn_base.add (contDiffOn_framedMu hγ)
      refine ⟨hcd_bar, hγ.contDiffOn_nu1, hγ.contDiffOn_nu2,
        fun t ht ↦ ⟨hγ.norm_nu1 ht, hγ.norm_nu2 ht, hγ.inner_nu1_nu2 ht⟩, fun t ht ↦ ?_⟩
      have hf := isRightHandedFrame3_framed hγ ht
      have hd := (hasDerivWithinAt_base_add_smul_mu hI hγ ht (hasDerivWithinAt_const t I (1 : ℝ))
        (fun _ _ ↦ rfl)).derivWithin (hI.uniqueDiffOn t ht)
      rw [hd, (hmn t ht).1, (hmn t ht).2]
      simp [real_inner_smul_left, hf.inner_b_t, hf.inner_b_n]
    refine ⟨γbar, ν₁, ν₂, hγ, hγbar, fun _ ↦ 1, contDiffOn_const,
      (DenseNonzeroOn.const_iff hI.nonempty 1).mpr one_ne_zero, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

include hI hγ in
/-- If `(γ, ν₁, ν₂)` is a `(μ, μ̄)`-Bertrand framed curve on `I` and `t₀ ∈ I`, then `μ` is constant
on `I` and `γ` parametrizes part of a line through `γ(t₀)` in the direction `μ(t₀)`. -/
theorem framedMu_const_and_line_of_mu_mu
    (hB : IsFramedBertrandTypeOn I .mu .mu γ ν₁ ν₂) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    (∀ t ∈ I, framedMu ν₁ ν₂ t = framedMu ν₁ ν₂ t₀) ∧
      ∀ t ∈ I, γ t = (∫ s in t₀..t, framedAlpha γ ν₁ ν₂ I s) • framedMu ν₁ ν₂ t₀ + γ t₀ := by
  have hmn := (isFramedBertrandTypeOn_mu_mu_iff hI hγ).mp hB
  have hμ_const : ∀ t ∈ I, framedMu ν₁ ν₂ t = framedMu ν₁ ν₂ t₀ := fun t ht ↦ by
    refine eq_const_of_derivWithin_eq_zero hI ((contDiffOn_framedMu hγ).differentiableOn (by simp))
      (fun s hs ↦ ?_) ht ht₀
    rw [derivWithin_framedMu hγ hI hs, (hmn s hs).1, (hmn s hs).2]; simp
  refine ⟨hμ_const, fun t ht ↦ ?_⟩
  let g : ℝ → ℝ³ := fun r ↦
    γ r - ((∫ s in t₀..r, framedAlpha γ ν₁ ν₂ I s) • framedMu ν₁ ν₂ t₀ + γ t₀)
  have hg0 : ∀ r ∈ I, HasDerivWithinAt g 0 I r := fun r hr ↦ by
    have hα_cont := (contDiffOn_framedAlpha hγ hI).continuousOn
    have hint := (hasDerivWithinAt_intervalIntegral hI hα_cont ht₀ hr).smul_const
      (framedMu ν₁ ν₂ t₀)
    have hγr := hasDerivWithinAt_eq_framedAlpha_smul_framedMu hγ hr
    rw [hμ_const r hr] at hγr
    exact (hγr.sub (hint.add_const (γ t₀))).congr_deriv (sub_self _)
  have hgt : g t = g t₀ := eq_const_of_hasDerivWithinAt_zero hI hg0 ht ht₀
  have hgt0 : g t₀ = 0 := by simp [g]
  exact sub_eq_zero.mp (hgt.trans hgt0)

include hI in
/-- Curvature invariants `(ℓ̄, m̄, n̄, ᾱ)` of a `(μ, μ̄)`-mate `(γ̄, ν̄₁, ν̄₂)` given by
`γ̄ = γ + λ • μ` and `SO(2)` rotation `(ν̄₁, ν̄₂)` of `(ν₁, ν₂)` by smooth angle `θ` on `I`. -/
theorem framedBertrandTypeMate_mu_mu_curvatures {γbar ν₁bar ν₂bar : ℝ → ℝ³}
    (hmates : AreFramedBertrandTypeMatesOn I .mu .mu γ ν₁ ν₂ γbar ν₁bar ν₂bar)
    {lam θ : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I) (hθ : ContDiffOn ℝ ∞ θ I)
    (hγbar : ∀ t ∈ I, γbar t = γ t + lam t • framedMu ν₁ ν₂ t)
    (hν₁bar : ∀ t ∈ I, ν₁bar t = Real.cos (θ t) • ν₁ t - Real.sin (θ t) • ν₂ t)
    (hν₂bar : ∀ t ∈ I, ν₂bar t = Real.sin (θ t) • ν₁ t + Real.cos (θ t) • ν₂ t)
    {t : ℝ} (ht : t ∈ I) :
    framedEll ν₁bar ν₂bar I t = framedEll ν₁ ν₂ I t - derivWithin θ I t ∧
      framedM ν₁bar ν₂bar I t = 0 ∧
      framedN ν₁bar ν₂bar I t = 0 ∧
      framedAlpha γbar ν₁bar ν₂bar I t = framedAlpha γ ν₁ ν₂ I t + derivWithin lam I t := by
  have hγ_fc := hmates.1
  have hmn := (isFramedBertrandTypeOn_mu_mu_iff hI hγ_fc).mp ⟨γbar, ν₁bar, ν₂bar, hmates⟩ t ht
  have hEq1 : EqOn ν₁bar (rotatedNu1 θ ν₁ ν₂) I := fun s hs ↦ by
    rw [hν₁bar s hs, rotatedNu1_def]
  have hEq2 : EqOn ν₂bar (rotatedNu2 θ ν₁ ν₂) I := fun s hs ↦ by
    rw [hν₂bar s hs, rotatedNu2_def]
  have hμ_eq : framedMu ν₁bar ν₂bar t = framedMu ν₁ ν₂ t := by
    rw [framedMu_def, hEq1 ht, hEq2 ht, ← framedMu_def, framedMu_rotated]
  have hℓ : framedEll ν₁bar ν₂bar I t = framedEll ν₁ ν₂ I t - derivWithin θ I t := by
    rw [framedEll_def, derivWithin_congr hEq1 (hEq1 ht), hEq2 ht, ← framedEll_def,
      framedEll_rotated hI hγ_fc hθ ht]
  have hm : framedM ν₁bar ν₂bar I t = 0 := by
    rw [framedM_def, derivWithin_congr hEq1 (hEq1 ht), hμ_eq, ← framedMu_rotated θ ν₁ ν₂ t,
      ← framedM_def, framedM_rotated hI hγ_fc hθ ht, hmn.1, hmn.2]; ring
  have hn : framedN ν₁bar ν₂bar I t = 0 := by
    rw [framedN_def, derivWithin_congr hEq2 (hEq2 ht), hμ_eq, ← framedMu_rotated θ ν₁ ν₂ t,
      ← framedN_def, framedN_rotated hI hγ_fc hθ ht, hmn.1, hmn.2]; ring
  have hα : framedAlpha γbar ν₁bar ν₂bar I t = framedAlpha γ ν₁ ν₂ I t + derivWithin lam I t := by
    have hf := isRightHandedFrame3_framed hγ_fc ht
    have hlam_d : HasDerivWithinAt lam (derivWithin lam I t) I t :=
      ((hlam.differentiableOn (by simp)) t ht).hasDerivWithinAt
    have hd := (hasDerivWithinAt_base_add_smul_mu hI hγ_fc ht hlam_d hγbar).derivWithin
      (hI.uniqueDiffOn t ht)
    rw [framedAlpha_def, hd, hμ_eq, hmn.1, hmn.2]
    simp only [mul_zero, zero_smul, sub_zero, real_inner_smul_left, hf.inner_b_b, mul_one]
  exact ⟨hℓ, hm, hn, hα⟩

end MuMu

/-! ### 2. `(μ, ν̄₁)`- and `(μ, ν̄₂)`-Bertrand Framed Curves -/

section MuNu
variable {I : Set ℝ} (hI : IsNontrivialInterval I) {γ ν₁ ν₂ : ℝ → ℝ³}
  (hγ : IsFramedCurveOn I γ ν₁ ν₂)

include hI hγ in
/-- A framed curve `(γ, ν₁, ν₂)` on a nontrivial interval `I` is a `(μ, ν̄₁)`-Bertrand framed curve
if and only if there exist a smooth angle `θ` on `I` with `m(t) cos θ(t) - n(t) sin θ(t) = 0` on
`I` and a smooth densely nonzero primitive `A` of `α` on `I`. -/
theorem isFramedBertrandTypeOn_mu_nu1_iff :
    IsFramedBertrandTypeOn I .mu .nu1 γ ν₁ ν₂ ↔
      (∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ I ∧
        ∀ t ∈ I, framedM ν₁ ν₂ I t * Real.cos (θ t) - framedN ν₁ ν₂ I t * Real.sin (θ t) = 0) ∧
      (∃ A : ℝ → ℝ, ContDiffOn ℝ ∞ A I ∧
        (∀ t ∈ I, HasDerivWithinAt A (framedAlpha γ ν₁ ν₂ I t) I t) ∧ DenseNonzeroOn I A) := by
  constructor
  · rintro ⟨γbar, ν₁bar, ν₂bar, hm⟩
    rw [areFramedBertrandTypeMatesOn_iff] at hm
    obtain ⟨_, hγbar, lam, hlam_cd, hdnz, hEq, hAxis⟩ := hm
    simp only [framedAxisVec_mu, framedAxisVec_nu1] at hEq hAxis
    obtain ⟨θ, hθ_cd, hθ_rot⟩ := exists_smooth_frame_rotation_on_interval hI
      hγ.contDiffOn_nu1 hγ.contDiffOn_nu2 hγbar.contDiffOn_nu2
      (fun t ht ↦ isRightHandedFrame3_framed hγ ht)
      (fun t ht ↦ isRightHandedFrame3_rot1 (isRightHandedFrame3_framed hγbar ht))
      hAxis
    have hd_all : ∀ t ∈ I,
        derivWithin γbar I t =
          (framedAlpha γ ν₁ ν₂ I t + derivWithin lam I t) • framedMu ν₁ ν₂ t -
            (lam t * framedM ν₁ ν₂ I t) • ν₁ t - (lam t * framedN ν₁ ν₂ I t) • ν₂ t :=
      fun t ht ↦ (hasDerivWithinAt_base_add_smul_mu hI hγ ht
        (((hlam_cd.differentiableOn (by simp)) t ht).hasDerivWithinAt) hEq).derivWithin
        (hI.uniqueDiffOn t ht)
    have hα_lam : ∀ t ∈ I, framedAlpha γ ν₁ ν₂ I t + derivWithin lam I t = 0 := fun t ht ↦ by
      have hf := isRightHandedFrame3_framed hγ ht
      have hin := hγbar.inner_derivWithin_nu1 ht
      rw [← hAxis t ht, hd_all t ht] at hin
      simp only [inner_sub_left, real_inner_smul_left, hf.inner_b_b, hf.inner_t_b, hf.inner_n_b,
        mul_one, mul_zero, sub_zero] at hin
      exact hin
    have hmul : ∀ t ∈ I,
        lam t * (framedM ν₁ ν₂ I t * Real.cos (θ t) - framedN ν₁ ν₂ I t * Real.sin (θ t)) = 0 :=
      fun t ht ↦ by
        have hf := isRightHandedFrame3_framed hγ ht
        have hin := hγbar.inner_derivWithin_nu2 ht
        rw [(hθ_rot t ht).1, hd_all t ht] at hin
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          hf.inner_b_t, hf.inner_b_n, hf.inner_t_t, hf.inner_t_n, hf.inner_n_t, hf.inner_n_n,
          mul_zero, mul_one, sub_zero, zero_sub] at hin
        linarith
    have hcont : ContinuousOn (fun t ↦
        framedM ν₁ ν₂ I t * Real.cos (θ t) - framedN ν₁ ν₂ I t * Real.sin (θ t)) I :=
      ((contDiffOn_framedM hγ hI).continuousOn.mul (Real.continuous_cos.comp_continuousOn
        hθ_cd.continuousOn)).sub ((contDiffOn_framedN hγ hI).continuousOn.mul
          (Real.continuous_sin.comp_continuousOn hθ_cd.continuousOn))
    refine ⟨⟨θ, hθ_cd, eq_zero_of_mul_eq_zero_of_denseNonzeroOn hcont hdnz hmul⟩,
      ⟨-lam, hlam_cd.neg, fun t ht ↦ ?_, hdnz.neg⟩⟩
    have hd := (((hlam_cd.differentiableOn (by simp)) t ht).hasDerivWithinAt).neg
    exact hd.congr_deriv (by linarith [hα_lam t ht])
  · rintro ⟨⟨θ, hθ_cd, hθ_eq⟩, ⟨A, hA_cd, hA_deriv, hA_dnz⟩⟩
    let γbar : ℝ → ℝ³ := fun t ↦ γ t + (-A) t • framedMu ν₁ ν₂ t
    let ν₁bar : ℝ → ℝ³ := framedMu ν₁ ν₂
    let ν₂bar : ℝ → ℝ³ := rotatedNu1 θ ν₁ ν₂
    have hrot := isFramedCurveOn_rotated hγ hθ_cd
    have hγbar : IsFramedCurveOn I γbar ν₁bar ν₂bar := by
      refine ⟨hγ.contDiffOn_base.add (hA_cd.neg.smul (contDiffOn_framedMu hγ)),
        contDiffOn_framedMu hγ, hrot.contDiffOn_nu1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · have hf := isRightHandedFrame3_framed hγ ht
        have hrf := isRightHandedFrame3_framed hrot ht
        refine ⟨hf.norm_b, hrf.norm_t, ?_⟩
        dsimp only [ν₁bar, ν₂bar]
        rw [← framedMu_rotated θ ν₁ ν₂ t]; exact hrf.inner_b_t
      · have hf := isRightHandedFrame3_framed hγ ht
        have hd : derivWithin γbar I t =
            (framedAlpha γ ν₁ ν₂ I t + -framedAlpha γ ν₁ ν₂ I t) • framedMu ν₁ ν₂ t -
              ((-A) t * framedM ν₁ ν₂ I t) • ν₁ t - ((-A) t * framedN ν₁ ν₂ I t) • ν₂ t :=
          (hasDerivWithinAt_base_add_smul_mu hI hγ ht (hA_deriv t ht).neg
            (fun _ _ ↦ rfl)).derivWithin (hI.uniqueDiffOn t ht)
        rw [hd, add_neg_cancel, zero_smul]
        constructor
        · dsimp only [ν₁bar]
          simp only [zero_sub, inner_sub_left, inner_neg_left, real_inner_smul_left,
            hf.inner_t_b, hf.inner_n_b, mul_zero, neg_zero, sub_zero]
        · dsimp only [ν₂bar]
          rw [rotatedNu1_def]
          simp only [Pi.neg_apply, zero_sub, inner_sub_left, inner_sub_right, inner_neg_left,
            real_inner_smul_left, real_inner_smul_right, hf.inner_t_t, hf.inner_t_n,
            hf.inner_n_t, hf.inner_n_n]
          linear_combination A t * hθ_eq t ht
    exact ⟨γbar, ν₁bar, ν₂bar, hγ, hγbar, -A, hA_cd.neg, hA_dnz.neg, fun _ _ ↦ rfl,
      fun _ _ ↦ rfl⟩

include hI hγ in
/-- On any nontrivial interval `I`, every smooth function admits a smooth densely nonzero primitive,
so `(γ, ν₁, ν₂)` is a `(μ, ν̄₁)`-Bertrand framed curve if and only if there exists a smooth angle
`θ` on `I` with `m(t) cos θ(t) - n(t) sin θ(t) = 0` on `I`. -/
theorem isFramedBertrandTypeOn_mu_nu1_iff_angle :
    IsFramedBertrandTypeOn I .mu .nu1 γ ν₁ ν₂ ↔
      ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ I ∧
        ∀ t ∈ I, framedM ν₁ ν₂ I t * Real.cos (θ t) - framedN ν₁ ν₂ I t * Real.sin (θ t) = 0 := by
  rw [isFramedBertrandTypeOn_mu_nu1_iff hI hγ]
  exact ⟨fun h ↦ h.1,
    fun h ↦ ⟨h, exists_contDiffOn_primitive_denseNonzeroOn hI (contDiffOn_framedAlpha hγ hI)⟩⟩

include hI in
/-- If `(γ, ν₁, ν₂)` and `(γ̄, ν̄₁, ν̄₂)` are `(μ, ν̄₁)`-mates on a nontrivial interval `I` and
`t₀ ∈ I`, then `γ̄` is an involute of `(γ, ν₁, ν₂)` along `μ`: there exists a constant `c : ℝ`
such that `γ̄(t) = γ(t) - ((∫ s in t₀..t, α(s)) - c) • μ(t)` for all `t ∈ I`. -/
theorem mu_nu1_mate_eq_framed_involute {γbar ν₁bar ν₂bar : ℝ → ℝ³}
    (hmates : AreFramedBertrandTypeMatesOn I .mu .nu1 γ ν₁ ν₂ γbar ν₁bar ν₂bar)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    ∃ c : ℝ, ∀ t ∈ I,
      γbar t = γ t - ((∫ s in t₀..t, framedAlpha γ ν₁ ν₂ I s) - c) • framedMu ν₁ ν₂ t := by
  obtain ⟨hγ_fc, hγbar_fc, lam, hlam_cd, _, hEq, hAxis⟩ := areFramedBertrandTypeMatesOn_iff.mp
    hmates
  simp only [framedAxisVec_mu, framedAxisVec_nu1] at hEq hAxis
  let g : ℝ → ℝ := fun r ↦ lam r + ∫ s in t₀..r, framedAlpha γ ν₁ ν₂ I s
  have hg0 : ∀ r ∈ I, HasDerivWithinAt g 0 I r := fun r hr ↦ by
    have hf := isRightHandedFrame3_framed hγ_fc hr
    have hlam_d : HasDerivWithinAt lam (derivWithin lam I r) I r :=
      ((hlam_cd.differentiableOn (by simp)) r hr).hasDerivWithinAt
    have hd := (hasDerivWithinAt_base_add_smul_mu hI hγ_fc hr hlam_d hEq).derivWithin
      (hI.uniqueDiffOn r hr)
    have hin := hγbar_fc.inner_derivWithin_nu1 hr
    rw [← hAxis r hr, hd] at hin
    simp only [inner_sub_left, real_inner_smul_left, hf.inner_b_b, hf.inner_t_b, hf.inner_n_b,
      mul_one, mul_zero, sub_zero] at hin
    have hint := hasDerivWithinAt_intervalIntegral hI (contDiffOn_framedAlpha hγ_fc hI).continuousOn
      ht₀ hr
    exact (hlam_d.add hint).congr_deriv (by linarith)
  refine ⟨lam t₀, fun t ht ↦ ?_⟩
  have hgt : g t = g t₀ := eq_const_of_hasDerivWithinAt_zero hI hg0 ht ht₀
  have hgt0 : g t₀ = lam t₀ := by simp [g]
  have hlam_eq : lam t = -((∫ s in t₀..t, framedAlpha γ ν₁ ν₂ I s) - lam t₀) := by
    have hc := hgt.trans hgt0; dsimp only [g] at hc; linarith
  rw [hEq t ht, hlam_eq, neg_smul, ← sub_eq_add_neg]

include hI in
/-- Curvature invariants `(ℓ̄, m̄, n̄, ᾱ)` of a `(μ, ν̄₁)`-mate `(γ̄, ν̄₁, ν̄₂)` given by
`γ̄ = γ - A • μ` with `A'_I = α` and `ν̄₂ = cos θ • ν₁ - sin θ • ν₂` on `I`. Here
`ᾱ(t) = A(t) (m(t) sin θ(t) + n(t) cos θ(t))`, repairing the sign in the printed formula. -/
theorem framedBertrandTypeMate_mu_nu1_curvatures {γbar ν₁bar ν₂bar : ℝ → ℝ³}
    (hmates : AreFramedBertrandTypeMatesOn I .mu .nu1 γ ν₁ ν₂ γbar ν₁bar ν₂bar)
    {A θ : ℝ → ℝ} (hA : ∀ t ∈ I, HasDerivWithinAt A (framedAlpha γ ν₁ ν₂ I t) I t)
    (hθ : ContDiffOn ℝ ∞ θ I)
    (hγbar : ∀ t ∈ I, γbar t = γ t - A t • framedMu ν₁ ν₂ t)
    (hν₂bar : ∀ t ∈ I, ν₂bar t = Real.cos (θ t) • ν₁ t - Real.sin (θ t) • ν₂ t)
    {t : ℝ} (ht : t ∈ I) :
    framedEll ν₁bar ν₂bar I t =
        -framedM ν₁ ν₂ I t * Real.cos (θ t) + framedN ν₁ ν₂ I t * Real.sin (θ t) ∧
      framedEll ν₁bar ν₂bar I t = 0 ∧
      framedM ν₁bar ν₂bar I t =
        -framedM ν₁ ν₂ I t * Real.sin (θ t) - framedN ν₁ ν₂ I t * Real.cos (θ t) ∧
      framedN ν₁bar ν₂bar I t = framedEll ν₁ ν₂ I t - derivWithin θ I t ∧
      framedAlpha γbar ν₁bar ν₂bar I t =
        A t * (framedM ν₁ ν₂ I t * Real.sin (θ t) + framedN ν₁ ν₂ I t * Real.cos (θ t)) := by
  have hm_copy := hmates
  rw [areFramedBertrandTypeMatesOn_iff] at hm_copy
  obtain ⟨hγ_fc, hγbar_fc, lam, _, hlam_dnz, hEq_lam, hAxis⟩ := hm_copy
  simp only [framedAxisVec_mu, framedAxisVec_nu1] at hEq_lam hAxis
  have hν₁_eq : EqOn ν₁bar (framedMu ν₁ ν₂) I := fun s hs ↦ (hAxis s hs).symm
  have hν₂_eq : EqOn ν₂bar (rotatedNu1 θ ν₁ ν₂) I := fun s hs ↦ by
    rw [hν₂bar s hs, rotatedNu1_def]
  have hμbar_eq : ∀ s ∈ I, framedMu ν₁bar ν₂bar s = rotatedNu2 θ ν₁ ν₂ s := fun s hs ↦ by
    have hf := isRightHandedFrame3_framed hγ_fc hs
    rw [framedMu_def, hν₁_eq hs, hν₂bar s hs, rotatedNu2_def, cross3_sub_right,
      cross3_smul_right, cross3_smul_right, hf.cross3_b_t, hf.cross3_b_n, smul_neg,
      sub_neg_eq_add, add_comm]
  have hd_ν₁bar : derivWithin ν₁bar I t =
      (-framedM ν₁ ν₂ I t) • ν₁ t + (-framedN ν₁ ν₂ I t) • ν₂ t := by
    rw [derivWithin_congr hν₁_eq (hν₁_eq ht), derivWithin_framedMu hγ_fc hI ht]
  have hf := isRightHandedFrame3_framed hγ_fc ht
  have hℓ_form : framedEll ν₁bar ν₂bar I t =
      -framedM ν₁ ν₂ I t * Real.cos (θ t) + framedN ν₁ ν₂ I t * Real.sin (θ t) := by
    rw [framedEll_def, hd_ν₁bar, hν₂bar t ht]
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hf.inner_t_t, hf.inner_t_n, hf.inner_n_t, hf.inner_n_n]; ring
  have hm_form : framedM ν₁bar ν₂bar I t =
      -framedM ν₁ ν₂ I t * Real.sin (θ t) - framedN ν₁ ν₂ I t * Real.cos (θ t) := by
    rw [framedM_def, hd_ν₁bar, hμbar_eq t ht, rotatedNu2_def]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hf.inner_t_t, hf.inner_t_n, hf.inner_n_t, hf.inner_n_n]; ring
  have hn_form : framedN ν₁bar ν₂bar I t = framedEll ν₁ ν₂ I t - derivWithin θ I t := by
    rw [framedN_def, derivWithin_congr hν₂_eq (hν₂_eq ht), hμbar_eq t ht, ← framedEll_def,
      framedEll_rotated hI hγ_fc hθ ht]
  have hA_eq_neg_lam : ∀ s ∈ I, A s = -lam s := fun s hs ↦ by
    have hfs := isRightHandedFrame3_framed hγ_fc hs
    have h1 := hEq_lam s hs; rw [hγbar s hs] at h1
    have h2 : (-A s - lam s) • framedMu ν₁ ν₂ s = 0 := by
      ext i; have hi := congrArg (fun v ↦ v.ofLp i) h1
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul] at hi ⊢
      linarith
    rcases smul_eq_zero.mp h2 with h0 | hμ0
    · linarith
    · have hn1 := hfs.norm_b; rw [hμ0, norm_zero] at hn1; norm_num at hn1
  have hA_dnz : DenseNonzeroOn I A := by
    rw [denseNonzeroOn_iff]
    have hset : {s ∈ I | A s ≠ 0} = {s ∈ I | (-lam) s ≠ 0} := by
      ext s; simp only [mem_sep_iff, Pi.neg_apply]
      exact and_congr_right fun hs ↦ by rw [hA_eq_neg_lam s hs]
    rw [hset]; exact hlam_dnz.neg
  have hd_γbar : ∀ s ∈ I, derivWithin γbar I s =
      (A s * framedM ν₁ ν₂ I s) • ν₁ s + (A s * framedN ν₁ ν₂ I s) • ν₂ s := fun s hs ↦ by
    have hEq' : ∀ r ∈ I, γbar r = γ r + (-A) r • framedMu ν₁ ν₂ r := fun r hr ↦ by
      rw [hγbar r hr, Pi.neg_apply, neg_smul, sub_eq_add_neg]
    have hd := (hasDerivWithinAt_base_add_smul_mu hI hγ_fc hs (hA s hs).neg hEq').derivWithin
      (hI.uniqueDiffOn s hs)
    rw [hd, add_neg_cancel, zero_smul]
    ext i; simp only [Pi.neg_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.zero_apply, smul_eq_mul]; ring
  have hmul0 : ∀ s ∈ I,
      A s * (framedM ν₁ ν₂ I s * Real.cos (θ s) - framedN ν₁ ν₂ I s * Real.sin (θ s)) = 0 :=
    fun s hs ↦ by
      have hfs := isRightHandedFrame3_framed hγ_fc hs
      have hin := hγbar_fc.inner_derivWithin_nu2 hs
      rw [hd_γbar s hs, hν₂bar s hs] at hin
      simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hfs.inner_t_t, hfs.inner_t_n, hfs.inner_n_t, hfs.inner_n_n] at hin
      linarith
  have hcont : ContinuousOn (fun s ↦
      framedM ν₁ ν₂ I s * Real.cos (θ s) - framedN ν₁ ν₂ I s * Real.sin (θ s)) I :=
    ((contDiffOn_framedM hγ_fc hI).continuousOn.mul (Real.continuous_cos.comp_continuousOn
      hθ.continuousOn)).sub ((contDiffOn_framedN hγ_fc hI).continuousOn.mul
        (Real.continuous_sin.comp_continuousOn hθ.continuousOn))
  have hmn0 := eq_zero_of_mul_eq_zero_of_denseNonzeroOn hcont hA_dnz hmul0 t ht
  have hℓ_zero : framedEll ν₁bar ν₂bar I t = 0 := by linarith [hℓ_form, hmn0]
  have hα_form : framedAlpha γbar ν₁bar ν₂bar I t =
      A t * (framedM ν₁ ν₂ I t * Real.sin (θ t) + framedN ν₁ ν₂ I t * Real.cos (θ t)) := by
    rw [framedAlpha_def, hd_γbar t ht, hμbar_eq t ht, rotatedNu2_def]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hf.inner_t_t, hf.inner_t_n, hf.inner_n_t, hf.inner_n_n]; ring
  exact ⟨hℓ_form, hℓ_zero, hm_form, hn_form, hα_form⟩

/-- A framed curve `(γ, ν₁, ν₂)` is a `(μ, ν̄₂)`-Bertrand framed curve on `I` if and only if it is
a `(μ, ν̄₁)`-Bertrand framed curve on `I`. -/
theorem isFramedBertrandTypeOn_mu_nu2_iff :
    IsFramedBertrandTypeOn I .mu .nu2 γ ν₁ ν₂ ↔
      IsFramedBertrandTypeOn I .mu .nu1 γ ν₁ ν₂ := by
  constructor <;> rintro ⟨γbar, ν₁bar, ν₂bar, hγ_fc, hγbar_fc, lam, hlam, hdnz, hEq, hAxis⟩ <;>
    exact ⟨γbar, ν₂bar, ν₁bar, hγ_fc, isFramedCurveOn_swap hγbar_fc, lam, hlam, hdnz, hEq, hAxis⟩

include hI in
/-- Swapping the normal fields of `(μ, ν̄₁)`-mates `(γ, ν₁, ν₂)` and `(γ̄, ν̄₁, ν̄₂)` on `I` yields
`(μ, ν̄₂)`-mates `(γ, ν₁, ν₂)` and `(γ̄, ν̄₂, ν̄₁)` with curvature invariants
`(0, -n̄(t), -m̄(t), -ᾱ(t))`. -/
theorem areFramedBertrandTypeMatesOn_mu_nu1_swap_curvatures {γbar ν₁bar ν₂bar : ℝ → ℝ³}
    (hmates : AreFramedBertrandTypeMatesOn I .mu .nu1 γ ν₁ ν₂ γbar ν₁bar ν₂bar) :
    AreFramedBertrandTypeMatesOn I .mu .nu2 γ ν₁ ν₂ γbar ν₂bar ν₁bar ∧
      ∀ t ∈ I, framedEll ν₂bar ν₁bar I t = 0 ∧
        framedM ν₂bar ν₁bar I t = -framedN ν₁bar ν₂bar I t ∧
        framedN ν₂bar ν₁bar I t = -framedM ν₁bar ν₂bar I t ∧
        framedAlpha γbar ν₂bar ν₁bar I t = -framedAlpha γbar ν₁bar ν₂bar I t := by
  have hm_copy := hmates
  rw [areFramedBertrandTypeMatesOn_iff] at hm_copy
  obtain ⟨hγ_fc, hγbar_fc, lam, hlam_cd, hdnz, hEq, hAxis⟩ := hm_copy
  refine ⟨⟨hγ_fc, isFramedCurveOn_swap hγbar_fc, lam, hlam_cd, hdnz, hEq, hAxis⟩, fun t ht ↦ ?_⟩
  simp only [framedAxisVec_mu, framedAxisVec_nu1] at hEq hAxis
  obtain ⟨θ, hθ_cd, hθ_rot⟩ := exists_smooth_frame_rotation_on_interval hI
    hγ_fc.contDiffOn_nu1 hγ_fc.contDiffOn_nu2 hγbar_fc.contDiffOn_nu2
    (fun s hs ↦ isRightHandedFrame3_framed hγ_fc hs)
    (fun s hs ↦ isRightHandedFrame3_rot1 (isRightHandedFrame3_framed hγbar_fc hs))
    hAxis
  have hA_deriv : ∀ s ∈ I, HasDerivWithinAt (-lam) (framedAlpha γ ν₁ ν₂ I s) I s := fun s hs ↦ by
    have hfs := isRightHandedFrame3_framed hγ_fc hs
    have hlam_d := ((hlam_cd.differentiableOn (by simp)) s hs).hasDerivWithinAt
    have hd := (hasDerivWithinAt_base_add_smul_mu hI hγ_fc hs hlam_d hEq).derivWithin
      (hI.uniqueDiffOn s hs)
    have hin := hγbar_fc.inner_derivWithin_nu1 hs
    rw [← hAxis s hs, hd] at hin
    simp only [inner_sub_left, real_inner_smul_left, hfs.inner_b_b, hfs.inner_t_b, hfs.inner_n_b,
      mul_one, mul_zero, sub_zero] at hin
    exact hlam_d.neg.congr_deriv (by linarith)
  have hγbar_sub : ∀ s ∈ I, γbar s = γ s - (-lam) s • framedMu ν₁ ν₂ s := fun s hs ↦ by
    rw [hEq s hs, Pi.neg_apply, neg_smul, sub_neg_eq_add]
  have hcurv := framedBertrandTypeMate_mu_nu1_curvatures hI hmates hA_deriv hθ_cd hγbar_sub
    (fun s hs ↦ (hθ_rot s hs).1) ht
  refine ⟨?_, framedM_swap ν₁bar ν₂bar I t, framedN_swap ν₁bar ν₂bar I t,
    framedAlpha_swap γbar ν₁bar ν₂bar I t⟩
  rw [framedEll_swap hγbar_fc hI ht, hcurv.2.1, neg_zero]

end MuNu

end Papers.arxiv_2403_19138
