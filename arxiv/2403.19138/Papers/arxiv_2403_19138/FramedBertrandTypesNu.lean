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

/-!
# Normal-Axis Bertrand Framed Curves (`(ν₁, μ̄)`, `(ν₂, ν̄₁)`, `(ν₂, ν̄₂)`, `(ν₂, μ̄)`)

Formalization of the classification theorems, mate curvature formulas, circular evolute
identifications, and adapted-frame corollaries for $(\nu_1, \overline{\mu})$-,
$(\nu_2, \overline{\nu}_1)$-, $(\nu_2, \overline{\nu}_2)$-, and
$(\nu_2, \overline{\mu})$-Bertrand framed curves in Section 4 of Nakatsuyama and Takahashi,
*Bertrand types of regular curves and Bertrand framed curves in the Euclidean 3-space*
(`arXiv:2403.19138v1`), stated on canonical Euclidean 3-space and interval framed-curve carriers
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_19138.isFramedBertrandTypeOn_nu1_mu_iff`,
  `Papers.arxiv_2403_19138.nu1_mu_mate_eq_circular_evolute_of_framedM_ne_zero`,
  `Papers.arxiv_2403_19138.framedBertrandTypeMate_nu1_mu_curvatures`
- `Papers.arxiv_2403_19138.isFramedBertrandTypeOn_nu2_nu1_iff`,
  `Papers.arxiv_2403_19138.framedBertrandTypeMate_nu2_nu1_curvatures`,
  `Papers.arxiv_2403_19138.isFramedBertrandTypeOn_nu2_nu2_iff`,
  `Papers.arxiv_2403_19138.areFramedBertrandTypeMatesOn_nu2_nu1_swap_curvatures`,
  `Papers.arxiv_2403_19138.isFramedBertrandTypeOn_nu2_of_adapted`,
  `Papers.arxiv_2403_19138.isFramedBertrandTypeOn_nu1_of_adapted`
- `Papers.arxiv_2403_19138.isFramedBertrandTypeOn_nu2_mu_iff`,
  `Papers.arxiv_2403_19138.nu2_mu_mate_eq_circular_evolute_of_framedN_ne_zero`,
  `Papers.arxiv_2403_19138.framedBertrandTypeMate_nu2_mu_curvatures`

## Source correspondence

Corresponds to the normal-axis cases in Section 4 (`main.tex`) of `arXiv:2403.19138v1`:
- `\label{nu1-mu}`: `isFramedBertrandTypeOn_nu1_mu_iff`,
  `nu1_mu_mate_eq_circular_evolute_of_framedM_ne_zero`
- `\label{nu1-mu_curvature}`: `framedBertrandTypeMate_nu1_mu_curvatures`
- `\label{nu2-nu1}`: `isFramedBertrandTypeOn_nu2_nu1_iff`
- `\label{nu2-nu1_curvature}`: `framedBertrandTypeMate_nu2_nu1_curvatures`
- `\label{nu2-nu2}`: `isFramedBertrandTypeOn_nu2_nu2_iff`,
  `areFramedBertrandTypeMatesOn_nu2_nu1_swap_curvatures`,
  `isFramedBertrandTypeOn_nu2_of_adapted`, `isFramedBertrandTypeOn_nu1_of_adapted`
- `\label{nu2-mu}`: `isFramedBertrandTypeOn_nu2_mu_iff`,
  `nu2_mu_mate_eq_circular_evolute_of_framedN_ne_zero`
- `\label{nu2-mu_curvature}`: `framedBertrandTypeMate_nu2_mu_curvatures`
-/

public section
noncomputable section

namespace Papers.arxiv_2403_19138

open Filter InnerProductGeometry Set Topology WithLp
open scoped ContDiff Interval RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private Calculus and Frame Helpers -/

private lemma isRightHandedFrame3_rot1 {t n b : ℝ³} (h : IsRightHandedFrame3 t n b) :
    IsRightHandedFrame3 n b t :=
  (isRightHandedFrame3_iff _ _ _).mpr ⟨h.norm_n, h.norm_b, h.inner_n_b, h.cross3_n_b.symm⟩

private lemma isRightHandedFrame3_rot2 {t n b : ℝ³} (h : IsRightHandedFrame3 t n b) :
    IsRightHandedFrame3 b t n :=
  (isRightHandedFrame3_iff _ _ _).mpr ⟨h.norm_b, h.norm_t, h.inner_b_t, h.cross3_b_t.symm⟩

private lemma hasDerivWithinAt_base_add_smul_nu1 {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ γbar : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂) {lam : ℝ → ℝ} {dlam t : ℝ}
    (ht : t ∈ I) (hlam : HasDerivWithinAt lam dlam I t)
    (hEq : ∀ s ∈ I, γbar s = γ s + lam s • ν₁ s) :
    HasDerivWithinAt γbar
      ((framedAlpha γ ν₁ ν₂ I t + lam t * framedM ν₁ ν₂ I t) • framedMu ν₁ ν₂ t +
        dlam • ν₁ t + (lam t * framedEll ν₁ ν₂ I t) • ν₂ t) I t := by
  have hd := (hasDerivWithinAt_eq_framedAlpha_smul_framedMu hγ ht).add
    (hlam.smul (hasDerivWithinAt_framedNu1 hγ hI ht))
  refine (hd.congr hEq (hEq t ht)).congr_deriv ?_
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma hasDerivWithinAt_base_add_smul_nu2 {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ γbar : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂) {lam : ℝ → ℝ} {dlam t : ℝ}
    (ht : t ∈ I) (hlam : HasDerivWithinAt lam dlam I t)
    (hEq : ∀ s ∈ I, γbar s = γ s + lam s • ν₂ s) :
    HasDerivWithinAt γbar
      ((framedAlpha γ ν₁ ν₂ I t + lam t * framedN ν₁ ν₂ I t) • framedMu ν₁ ν₂ t -
        (lam t * framedEll ν₁ ν₂ I t) • ν₁ t + dlam • ν₂ t) I t := by
  have hd := (hasDerivWithinAt_eq_framedAlpha_smul_framedMu hγ ht).add
    (hlam.smul (hasDerivWithinAt_framedNu2 hγ hI ht))
  refine (hd.congr hEq (hEq t ht)).congr_deriv ?_
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma derivWithin_cos_smul_sub_sin_smul {I : Set ℝ} (hI : IsNontrivialInterval I)
    {θ : ℝ → ℝ} (hθ : ContDiffOn ℝ ∞ θ I) {e₁ e₂ w : ℝ → ℝ³} {de₁ de₂ : ℝ³} {t : ℝ}
    (ht : t ∈ I) (he₁ : HasDerivWithinAt e₁ de₁ I t) (he₂ : HasDerivWithinAt e₂ de₂ I t)
    (hw : ∀ s ∈ I, w s = Real.cos (θ s) • e₁ s - Real.sin (θ s) • e₂ s) :
    derivWithin w I t =
      (-derivWithin θ I t) • (Real.sin (θ t) • e₁ t + Real.cos (θ t) • e₂ t) +
        Real.cos (θ t) • de₁ - Real.sin (θ t) • de₂ := by
  have hθd : HasDerivWithinAt θ (derivWithin θ I t) I t :=
    ((hθ.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have hcos : HasDerivWithinAt (fun s ↦ Real.cos (θ s))
      (-Real.sin (θ t) * derivWithin θ I t) I t :=
    (Real.hasDerivAt_cos (θ t)).comp_hasDerivWithinAt t hθd
  have hsin : HasDerivWithinAt (fun s ↦ Real.sin (θ s))
      (Real.cos (θ t) * derivWithin θ I t) I t :=
    (Real.hasDerivAt_sin (θ t)).comp_hasDerivWithinAt t hθd
  have hd := ((hcos.smul he₁).sub (hsin.smul he₂)).congr hw (hw t ht)
  rw [hd.derivWithin (hI.uniqueDiffOn t ht)]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma derivWithin_sin_smul_add_cos_smul {I : Set ℝ} (hI : IsNontrivialInterval I)
    {θ : ℝ → ℝ} (hθ : ContDiffOn ℝ ∞ θ I) {e₁ e₂ w : ℝ → ℝ³} {de₁ de₂ : ℝ³} {t : ℝ}
    (ht : t ∈ I) (he₁ : HasDerivWithinAt e₁ de₁ I t) (he₂ : HasDerivWithinAt e₂ de₂ I t)
    (hw : ∀ s ∈ I, w s = Real.sin (θ s) • e₁ s + Real.cos (θ s) • e₂ s) :
    derivWithin w I t =
      derivWithin θ I t • (Real.cos (θ t) • e₁ t - Real.sin (θ t) • e₂ t) +
        Real.sin (θ t) • de₁ + Real.cos (θ t) • de₂ := by
  have hθd : HasDerivWithinAt θ (derivWithin θ I t) I t :=
    ((hθ.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have hsin : HasDerivWithinAt (fun s ↦ Real.sin (θ s))
      (Real.cos (θ t) * derivWithin θ I t) I t :=
    (Real.hasDerivAt_sin (θ t)).comp_hasDerivWithinAt t hθd
  have hcos : HasDerivWithinAt (fun s ↦ Real.cos (θ s))
      (-Real.sin (θ t) * derivWithin θ I t) I t :=
    (Real.hasDerivAt_cos (θ t)).comp_hasDerivWithinAt t hθd
  have hd := ((hsin.smul he₁).add (hcos.smul he₂)).congr hw (hw t ht)
  rw [hd.derivWithin (hI.uniqueDiffOn t ht)]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-! ### 1. `(ν₁, μ̄)`-Bertrand Framed Curves -/

section Nu1Mu
variable {I : Set ℝ} (hI : IsNontrivialInterval I) {γ ν₁ ν₂ : ℝ → ℝ³}
  (hγ : IsFramedCurveOn I γ ν₁ ν₂)

include hI hγ in
/-- A framed curve `(γ, ν₁, ν₂)` on a nontrivial interval `I` is a `(ν₁, μ̄)`-Bertrand framed curve
if and only if `ℓ(t) = 0` on `I` and there exists a smooth densely nonzero function `λ` on `I`
such that `α(t) + λ(t) m(t) = 0` on `I`. -/
theorem isFramedBertrandTypeOn_nu1_mu_iff :
    IsFramedBertrandTypeOn I .nu1 .mu γ ν₁ ν₂ ↔
      (∀ t ∈ I, framedEll ν₁ ν₂ I t = 0) ∧
      ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ DenseNonzeroOn I lam ∧
        ∀ t ∈ I, framedAlpha γ ν₁ ν₂ I t + lam t * framedM ν₁ ν₂ I t = 0 := by
  constructor
  · rintro ⟨γbar, ν₁bar, ν₂bar, hm⟩
    rw [areFramedBertrandTypeMatesOn_iff] at hm
    obtain ⟨_, hγbar, lam, hlam_cd, hdnz, hEq, hAxis⟩ := hm
    simp only [framedAxisVec_nu1, framedAxisVec_mu] at hEq hAxis
    have hd_all : ∀ t ∈ I,
        derivWithin γbar I t =
          (framedAlpha γ ν₁ ν₂ I t + lam t * framedM ν₁ ν₂ I t) • framedMu ν₁ ν₂ t +
            derivWithin lam I t • ν₁ t + (lam t * framedEll ν₁ ν₂ I t) • ν₂ t :=
      fun t ht ↦ (hasDerivWithinAt_base_add_smul_nu1 hI hγ ht
        (((hlam_cd.differentiableOn (by simp)) t ht).hasDerivWithinAt) hEq).derivWithin
        (hI.uniqueDiffOn t ht)
    have hmul_ℓ : ∀ t ∈ I, lam t * framedEll ν₁ ν₂ I t = 0 := fun t ht ↦ by
      have hf := isRightHandedFrame3_framed hγ ht
      have hbar := derivWithin_eq_framedAlpha_smul_framedMu hγbar ht
      rw [← hAxis t ht, hd_all t ht] at hbar
      have hin := congrArg (fun v ↦ ⟪v, ν₂ t⟫) hbar
      simp only [inner_add_left, real_inner_smul_left, hf.inner_b_n, hf.inner_t_n, hf.inner_n_n,
        mul_zero, mul_one, add_zero, zero_add] at hin
      exact hin
    have hα_m : ∀ t ∈ I, framedAlpha γ ν₁ ν₂ I t + lam t * framedM ν₁ ν₂ I t = 0 := fun t ht ↦ by
      have hf := isRightHandedFrame3_framed hγ ht
      have hbar := derivWithin_eq_framedAlpha_smul_framedMu hγbar ht
      rw [← hAxis t ht, hd_all t ht] at hbar
      have hin := congrArg (fun v ↦ ⟪v, framedMu ν₁ ν₂ t⟫) hbar
      simp only [inner_add_left, real_inner_smul_left, hf.inner_b_b, hf.inner_t_b, hf.inner_n_b,
        mul_one, mul_zero, add_zero] at hin
      exact hin
    exact ⟨eq_zero_of_mul_eq_zero_of_denseNonzeroOn (contDiffOn_framedEll hγ hI).continuousOn
      hdnz hmul_ℓ, ⟨lam, hlam_cd, hdnz, hα_m⟩⟩
  · rintro ⟨hℓ, lam, hlam_cd, hdnz, hα_m⟩
    let γbar : ℝ → ℝ³ := fun t ↦ γ t + lam t • ν₁ t
    have hγbar : IsFramedCurveOn I γbar ν₂ (framedMu ν₁ ν₂) := by
      refine ⟨hγ.contDiffOn_base.add (hlam_cd.smul hγ.contDiffOn_nu1), hγ.contDiffOn_nu2,
        contDiffOn_framedMu hγ, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · have hf := isRightHandedFrame3_framed hγ ht
        exact ⟨hf.norm_n, hf.norm_b, hf.inner_n_b⟩
      · have hf := isRightHandedFrame3_framed hγ ht
        have hlam_d := ((hlam_cd.differentiableOn (by simp)) t ht).hasDerivWithinAt
        have hd : derivWithin γbar I t =
            (framedAlpha γ ν₁ ν₂ I t + lam t * framedM ν₁ ν₂ I t) • framedMu ν₁ ν₂ t +
              derivWithin lam I t • ν₁ t + (lam t * framedEll ν₁ ν₂ I t) • ν₂ t :=
          (hasDerivWithinAt_base_add_smul_nu1 hI hγ ht hlam_d (fun _ _ ↦ rfl)).derivWithin
            (hI.uniqueDiffOn t ht)
        rw [hd, hα_m t ht, hℓ t ht]
        simp [real_inner_smul_left, hf.inner_t_n, hf.inner_t_b]
    refine ⟨γbar, ν₂, framedMu ν₁ ν₂, hγ, hγbar, lam, hlam_cd, hdnz, fun _ _ ↦ rfl,
      fun t ht ↦ ?_⟩
    simp only [framedAxisVec_nu1, framedAxisVec_mu, framedMu_def]
    exact (isRightHandedFrame3_framed hγ ht).cross3_n_b.symm

include hI in
/-- If `(γ, ν₁, ν₂)` and `(γ̄, ν̄₁, ν̄₂)` are `(ν₁, μ̄)`-mates on `I` and `m(t) ≠ 0` on `I`,
then `γ̄` coincides with the circular evolute `γ(t) - (α(t) / m(t)) • ν₁(t)` on `I`. -/
theorem nu1_mu_mate_eq_circular_evolute_of_framedM_ne_zero {γbar ν₁bar ν₂bar : ℝ → ℝ³}
    (hmates : AreFramedBertrandTypeMatesOn I .nu1 .mu γ ν₁ ν₂ γbar ν₁bar ν₂bar)
    (hm_ne : ∀ t ∈ I, framedM ν₁ ν₂ I t ≠ 0) {t : ℝ} (ht : t ∈ I) :
    γbar t = γ t - (framedAlpha γ ν₁ ν₂ I t / framedM ν₁ ν₂ I t) • ν₁ t := by
  rw [areFramedBertrandTypeMatesOn_iff] at hmates
  obtain ⟨hγ_fc, hγbar_fc, lam, hlam_cd, _, hEq, hAxis⟩ := hmates
  simp only [framedAxisVec_nu1, framedAxisVec_mu] at hEq hAxis
  have hf := isRightHandedFrame3_framed hγ_fc ht
  have hlam_d := ((hlam_cd.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have hd := (hasDerivWithinAt_base_add_smul_nu1 hI hγ_fc ht hlam_d hEq).derivWithin
    (hI.uniqueDiffOn t ht)
  have hbar := derivWithin_eq_framedAlpha_smul_framedMu hγbar_fc ht
  rw [← hAxis t ht, hd] at hbar
  have hin := congrArg (fun v ↦ ⟪v, framedMu ν₁ ν₂ t⟫) hbar
  simp only [inner_add_left, real_inner_smul_left, hf.inner_b_b, hf.inner_t_b, hf.inner_n_b,
    mul_one, mul_zero, add_zero] at hin
  have hlam_eq : lam t = -(framedAlpha γ ν₁ ν₂ I t / framedM ν₁ ν₂ I t) := by
    have hm0 := hm_ne t ht; field_simp [hm0]; linarith
  rw [hEq t ht, hlam_eq, neg_smul, sub_eq_add_neg]

include hI in
/-- Curvature invariants `(ℓ̄, m̄, n̄, ᾱ)` of a `(ν₁, μ̄)`-mate `(γ̄, ν̄₁, ν̄₂)` given by
`γ̄ = γ + λ • ν₁`, `ν̄₁ = cos θ • ν₂ - sin θ • μ`, and `ν̄₂ = sin θ • ν₂ + cos θ • μ` on `I`. -/
theorem framedBertrandTypeMate_nu1_mu_curvatures {γbar ν₁bar ν₂bar : ℝ → ℝ³}
    (hmates : AreFramedBertrandTypeMatesOn I .nu1 .mu γ ν₁ ν₂ γbar ν₁bar ν₂bar)
    {lam θ : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I) (hθ : ContDiffOn ℝ ∞ θ I)
    (hγbar : ∀ t ∈ I, γbar t = γ t + lam t • ν₁ t)
    (hν₁bar : ∀ t ∈ I, ν₁bar t = Real.cos (θ t) • ν₂ t - Real.sin (θ t) • framedMu ν₁ ν₂ t)
    (hν₂bar : ∀ t ∈ I, ν₂bar t = Real.sin (θ t) • ν₂ t + Real.cos (θ t) • framedMu ν₁ ν₂ t)
    {t : ℝ} (ht : t ∈ I) :
    framedEll ν₁bar ν₂bar I t = framedN ν₁ ν₂ I t - derivWithin θ I t ∧
      framedM ν₁bar ν₂bar I t = framedM ν₁ ν₂ I t * Real.sin (θ t) ∧
      framedN ν₁bar ν₂bar I t = -framedM ν₁ ν₂ I t * Real.cos (θ t) ∧
      framedAlpha γbar ν₁bar ν₂bar I t = derivWithin lam I t := by
  have hm_copy := hmates
  rw [areFramedBertrandTypeMatesOn_iff] at hm_copy
  obtain ⟨hγ_fc, hγbar_fc, _, _, _, _, hAxis⟩ := hm_copy
  simp only [framedAxisVec_nu1, framedAxisVec_mu] at hAxis
  have hℓ0 := ((isFramedBertrandTypeOn_nu1_mu_iff hI hγ_fc).mp ⟨γbar, ν₁bar, ν₂bar, hmates⟩).1 t ht
  have hf := isRightHandedFrame3_framed hγ_fc ht
  have hfbar := isRightHandedFrame3_framed hγbar_fc ht
  have hd_ν₂ := hasDerivWithinAt_framedNu2 hγ_fc hI ht
  rw [hℓ0, neg_zero, zero_smul, zero_add] at hd_ν₂
  have hd_μ := hasDerivWithinAt_framedMu hγ_fc hI ht
  have hd1 := derivWithin_cos_smul_sub_sin_smul hI hθ ht hd_ν₂ hd_μ hν₁bar
  rw [← hν₂bar t ht] at hd1
  have hd1_simp : derivWithin ν₁bar I t =
      (framedN ν₁ ν₂ I t - derivWithin θ I t) • ν₂bar t +
        (framedM ν₁ ν₂ I t * Real.sin (θ t)) • ν₁ t := by
    rw [hd1, hν₂bar t ht]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hd2 := derivWithin_sin_smul_add_cos_smul hI hθ ht hd_ν₂ hd_μ hν₂bar
  rw [← hν₁bar t ht] at hd2
  have hd2_simp : derivWithin ν₂bar I t =
      (derivWithin θ I t - framedN ν₁ ν₂ I t) • ν₁bar t -
        (framedM ν₁ ν₂ I t * Real.cos (θ t)) • ν₁ t := by
    rw [hd2, hν₁bar t ht]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hℓbar : framedEll ν₁bar ν₂bar I t = framedN ν₁ ν₂ I t - derivWithin θ I t := by
    rw [framedEll_def, hd1_simp, hAxis t ht]
    simp only [inner_add_left, real_inner_smul_left, hfbar.inner_n_n, hfbar.inner_b_n]; ring
  have hmbar : framedM ν₁bar ν₂bar I t = framedM ν₁ ν₂ I t * Real.sin (θ t) := by
    rw [framedM_def, hd1_simp, ← hAxis t ht, hAxis t ht]
    simp only [inner_add_left, real_inner_smul_left, hfbar.inner_n_b, hfbar.inner_b_b]; ring
  have hnbar : framedN ν₁bar ν₂bar I t = -framedM ν₁ ν₂ I t * Real.cos (θ t) := by
    rw [framedN_def, hd2_simp, ← hAxis t ht, hAxis t ht]
    simp only [inner_sub_left, real_inner_smul_left, hfbar.inner_t_b, hfbar.inner_b_b]; ring
  have hαbar : framedAlpha γbar ν₁bar ν₂bar I t = derivWithin lam I t := by
    have hlam_d := ((hlam.differentiableOn (by simp)) t ht).hasDerivWithinAt
    have hdγ := (hasDerivWithinAt_base_add_smul_nu1 hI hγ_fc ht hlam_d hγbar).derivWithin
      (hI.uniqueDiffOn t ht)
    rw [framedAlpha_def, hdγ, ← hAxis t ht]
    simp only [inner_add_left, real_inner_smul_left, hf.inner_b_t, hf.inner_t_t, hf.inner_n_t]
    ring
  exact ⟨hℓbar, hmbar, hnbar, hαbar⟩

end Nu1Mu

/-! ### 2. `(ν₂, ν̄₁)`- and `(ν₂, ν̄₂)`-Bertrand Framed Curves and Adapted Frames -/

section Nu2Nu
variable {I : Set ℝ} (hI : IsNontrivialInterval I) {γ ν₁ ν₂ : ℝ → ℝ³}
  (hγ : IsFramedCurveOn I γ ν₁ ν₂)

include hI hγ in
/-- A framed curve `(γ, ν₁, ν₂)` on a nontrivial interval `I` is a `(ν₂, ν̄₁)`-Bertrand framed curve
if and only if there exist a nonzero constant `λ : ℝ` and a smooth angle `θ` on `I` such that
`λ ℓ(t) sin θ(t) + (α(t) + λ n(t)) cos θ(t) = 0` on `I`. -/
theorem isFramedBertrandTypeOn_nu2_nu1_iff :
    IsFramedBertrandTypeOn I .nu2 .nu1 γ ν₁ ν₂ ↔
      ∃ lam : ℝ, lam ≠ 0 ∧ ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ I ∧
        ∀ t ∈ I, lam * framedEll ν₁ ν₂ I t * Real.sin (θ t) +
          (framedAlpha γ ν₁ ν₂ I t + lam * framedN ν₁ ν₂ I t) * Real.cos (θ t) = 0 := by
  constructor
  · rintro ⟨γbar, ν₁bar, ν₂bar, hm⟩
    rw [areFramedBertrandTypeMatesOn_iff] at hm
    obtain ⟨_, hγbar, lam_fn, hlam_cd, hdnz, hEq, hAxis⟩ := hm
    simp only [framedAxisVec_nu2, framedAxisVec_nu1] at hEq hAxis
    have hd_all : ∀ t ∈ I,
        derivWithin γbar I t =
          (framedAlpha γ ν₁ ν₂ I t + lam_fn t * framedN ν₁ ν₂ I t) • framedMu ν₁ ν₂ t -
            (lam_fn t * framedEll ν₁ ν₂ I t) • ν₁ t + derivWithin lam_fn I t • ν₂ t :=
      fun t ht ↦ (hasDerivWithinAt_base_add_smul_nu2 hI hγ ht
        (((hlam_cd.differentiableOn (by simp)) t ht).hasDerivWithinAt) hEq).derivWithin
        (hI.uniqueDiffOn t ht)
    have hlam_deriv0 : ∀ t ∈ I, derivWithin lam_fn I t = 0 := fun t ht ↦ by
      have hf := isRightHandedFrame3_framed hγ ht
      have hin := hγbar.inner_derivWithin_nu1 ht
      rw [← hAxis t ht, hd_all t ht] at hin
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hf.inner_b_n, hf.inner_t_n,
        hf.inner_n_n, mul_zero, mul_one, sub_zero, zero_add] at hin
      exact hin
    obtain ⟨t₀, ht₀⟩ := hI.nonempty
    have hlam_const : ∀ t ∈ I, lam_fn t = lam_fn t₀ := fun t ht ↦
      eq_const_of_derivWithin_eq_zero hI (hlam_cd.differentiableOn (by simp)) hlam_deriv0 ht ht₀
    have hc_ne : lam_fn t₀ ≠ 0 := by
      intro hc0
      have hemp : {t ∈ I | lam_fn t ≠ 0} = ∅ := by
        ext t; simp only [mem_sep_iff, mem_empty_iff_false, iff_false, not_and]
        intro ht; rw [hlam_const t ht, hc0]; exact not_not.mpr rfl
      have hmem := hdnz ht₀; rw [hemp, closure_empty] at hmem; exact hmem
    obtain ⟨θ, hθ_cd, hθ_rot⟩ := exists_smooth_frame_rotation_on_interval hI
      (contDiffOn_framedMu hγ) hγ.contDiffOn_nu1 hγbar.contDiffOn_nu2
      (fun t ht ↦ isRightHandedFrame3_rot2 (isRightHandedFrame3_framed hγ ht))
      (fun t ht ↦ isRightHandedFrame3_rot1 (isRightHandedFrame3_framed hγbar ht))
      hAxis
    refine ⟨lam_fn t₀, hc_ne, θ, hθ_cd, fun t ht ↦ ?_⟩
    have hf := isRightHandedFrame3_framed hγ ht
    have hin := hγbar.inner_derivWithin_nu2 ht
    rw [(hθ_rot t ht).1, hd_all t ht, hlam_deriv0 t ht, hlam_const t ht] at hin
    simp only [zero_smul, add_zero, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hf.inner_b_b, hf.inner_b_t, hf.inner_t_b, hf.inner_t_t] at hin
    linarith
  · rintro ⟨c, hc_ne, θ, hθ_cd, hθ_eq⟩
    let γbar : ℝ → ℝ³ := fun t ↦ γ t + c • ν₂ t
    let ν₂bar : ℝ → ℝ³ := fun t ↦ Real.cos (θ t) • framedMu ν₁ ν₂ t - Real.sin (θ t) • ν₁ t
    have hν₂bar_cd : ContDiffOn ℝ ∞ ν₂bar I :=
      ((Real.contDiff_cos.comp_contDiffOn hθ_cd).smul (contDiffOn_framedMu hγ)).sub
        ((Real.contDiff_sin.comp_contDiffOn hθ_cd).smul hγ.contDiffOn_nu1)
    have hγbar : IsFramedCurveOn I γbar ν₂ ν₂bar := by
      refine ⟨hγ.contDiffOn_base.add ((contDiffOn_const (c := c)).smul hγ.contDiffOn_nu2),
        hγ.contDiffOn_nu2, hν₂bar_cd, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · have hf := isRightHandedFrame3_framed hγ ht
        refine ⟨hf.norm_n, ?_, ?_⟩
        · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
          rw [one_pow, ← real_inner_self_eq_norm_sq]
          dsimp only [ν₂bar]
          simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
            hf.inner_b_b, hf.inner_b_t, hf.inner_t_b, hf.inner_t_t]
          linear_combination Real.cos_sq_add_sin_sq (θ t)
        · dsimp only [ν₂bar]
          simp [inner_sub_right, real_inner_smul_right, hf.inner_n_b, hf.inner_n_t]
      · have hf := isRightHandedFrame3_framed hγ ht
        have hd : derivWithin γbar I t =
            (framedAlpha γ ν₁ ν₂ I t + c * framedN ν₁ ν₂ I t) • framedMu ν₁ ν₂ t -
              (c * framedEll ν₁ ν₂ I t) • ν₁ t + (0 : ℝ) • ν₂ t :=
          (hasDerivWithinAt_base_add_smul_nu2 hI hγ ht (hasDerivWithinAt_const t I c)
            (fun _ _ ↦ rfl)).derivWithin (hI.uniqueDiffOn t ht)
        rw [hd, zero_smul, add_zero]
        constructor
        · simp [inner_sub_left, real_inner_smul_left, hf.inner_b_n, hf.inner_t_n]
        · dsimp only [ν₂bar]
          simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
            hf.inner_b_b, hf.inner_b_t, hf.inner_t_b, hf.inner_t_t]
          linear_combination hθ_eq t ht
    exact ⟨γbar, ν₂, ν₂bar, hγ, hγbar, fun _ ↦ c, contDiffOn_const,
      (DenseNonzeroOn.const_iff hI.nonempty c).mpr hc_ne, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

include hI in
/-- Curvature invariants `(ℓ̄, m̄, n̄, ᾱ)` of a `(ν₂, ν̄₁)`-mate `(γ̄, ν̄₁, ν̄₂)` given by
`γ̄ = γ + λ • ν₂` (`λ : ℝ`) and `ν̄₂ = cos θ • μ - sin θ • ν₁` on `I`. -/
theorem framedBertrandTypeMate_nu2_nu1_curvatures {γbar ν₁bar ν₂bar : ℝ → ℝ³}
    (hmates : AreFramedBertrandTypeMatesOn I .nu2 .nu1 γ ν₁ ν₂ γbar ν₁bar ν₂bar)
    {lam : ℝ} {θ : ℝ → ℝ} (hθ : ContDiffOn ℝ ∞ θ I)
    (hγbar : ∀ t ∈ I, γbar t = γ t + lam • ν₂ t)
    (hν₂bar : ∀ t ∈ I, ν₂bar t = Real.cos (θ t) • framedMu ν₁ ν₂ t - Real.sin (θ t) • ν₁ t)
    {t : ℝ} (ht : t ∈ I) :
    framedEll ν₁bar ν₂bar I t =
        framedEll ν₁ ν₂ I t * Real.sin (θ t) + framedN ν₁ ν₂ I t * Real.cos (θ t) ∧
      framedM ν₁bar ν₂bar I t =
        -framedEll ν₁ ν₂ I t * Real.cos (θ t) + framedN ν₁ ν₂ I t * Real.sin (θ t) ∧
      framedN ν₁bar ν₂bar I t = -derivWithin θ I t - framedM ν₁ ν₂ I t ∧
      framedAlpha γbar ν₁bar ν₂bar I t =
        (framedAlpha γ ν₁ ν₂ I t + lam * framedN ν₁ ν₂ I t) * Real.sin (θ t) -
          lam * framedEll ν₁ ν₂ I t * Real.cos (θ t) := by
  rw [areFramedBertrandTypeMatesOn_iff] at hmates
  obtain ⟨hγ_fc, hγbar_fc, _, _, _, _, hAxis⟩ := hmates
  simp only [framedAxisVec_nu2, framedAxisVec_nu1] at hAxis
  have hν₁_eq : EqOn ν₁bar ν₂ I := fun s hs ↦ (hAxis s hs).symm
  have hf := isRightHandedFrame3_framed hγ_fc ht
  have hfbar := isRightHandedFrame3_framed hγbar_fc ht
  have hμbar_eq : framedMu ν₁bar ν₂bar t =
      Real.sin (θ t) • framedMu ν₁ ν₂ t + Real.cos (θ t) • ν₁ t := by
    rw [framedMu_def, hν₁_eq ht, hν₂bar t ht, cross3_sub_right, cross3_smul_right,
      cross3_smul_right, hf.cross3_n_b, hf.cross3_n_t, smul_neg, sub_neg_eq_add, add_comm]
  have hd_ν₁bar : derivWithin ν₁bar I t =
      (-framedEll ν₁ ν₂ I t) • ν₁ t + framedN ν₁ ν₂ I t • framedMu ν₁ ν₂ t := by
    rw [derivWithin_congr hν₁_eq (hν₁_eq ht), derivWithin_framedNu2 hγ_fc hI ht]
  have hℓbar : framedEll ν₁bar ν₂bar I t =
      framedEll ν₁ ν₂ I t * Real.sin (θ t) + framedN ν₁ ν₂ I t * Real.cos (θ t) := by
    rw [framedEll_def, hd_ν₁bar, hν₂bar t ht]
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hf.inner_t_b, hf.inner_t_t, hf.inner_b_b, hf.inner_b_t]; ring
  have hmbar : framedM ν₁bar ν₂bar I t =
      -framedEll ν₁ ν₂ I t * Real.cos (θ t) + framedN ν₁ ν₂ I t * Real.sin (θ t) := by
    rw [framedM_def, hd_ν₁bar, hμbar_eq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hf.inner_t_b, hf.inner_t_t, hf.inner_b_b, hf.inner_b_t]; ring
  have hnbar : framedN ν₁bar ν₂bar I t = -derivWithin θ I t - framedM ν₁ ν₂ I t := by
    have hd_ν₂bar := derivWithin_cos_smul_sub_sin_smul hI hθ ht
      (hasDerivWithinAt_framedMu hγ_fc hI ht) (hasDerivWithinAt_framedNu1 hγ_fc hI ht) hν₂bar
    rw [← hμbar_eq] at hd_ν₂bar
    rw [framedN_def, hd_ν₂bar]
    have hin1 : ⟪framedMu ν₁bar ν₂bar t, framedMu ν₁bar ν₂bar t⟫ = 1 := hfbar.inner_b_b
    rw [hμbar_eq] at hin1 ⊢
    simp only [inner_sub_left, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hf.inner_t_b, hf.inner_t_t, hf.inner_n_b, hf.inner_n_t,
      hf.inner_b_b, hf.inner_b_t] at hin1 ⊢
    linear_combination -derivWithin θ I t * hin1 -
      framedM ν₁ ν₂ I t * Real.cos_sq_add_sin_sq (θ t)
  have hαbar : framedAlpha γbar ν₁bar ν₂bar I t =
      (framedAlpha γ ν₁ ν₂ I t + lam * framedN ν₁ ν₂ I t) * Real.sin (θ t) -
        lam * framedEll ν₁ ν₂ I t * Real.cos (θ t) := by
    have hdγ := (hasDerivWithinAt_base_add_smul_nu2 hI hγ_fc ht (hasDerivWithinAt_const t I lam)
      hγbar).derivWithin (hI.uniqueDiffOn t ht)
    rw [framedAlpha_def, hdγ, zero_smul, add_zero, hμbar_eq]
    simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hf.inner_b_b, hf.inner_b_t, hf.inner_t_b, hf.inner_t_t]; ring
  exact ⟨hℓbar, hmbar, hnbar, hαbar⟩

/-- A framed curve `(γ, ν₁, ν₂)` is a `(ν₂, ν̄₂)`-Bertrand framed curve on `I` if and only if it is
a `(ν₂, ν̄₁)`-Bertrand framed curve on `I`. -/
theorem isFramedBertrandTypeOn_nu2_nu2_iff :
    IsFramedBertrandTypeOn I .nu2 .nu2 γ ν₁ ν₂ ↔
      IsFramedBertrandTypeOn I .nu2 .nu1 γ ν₁ ν₂ := by
  constructor <;> rintro ⟨γbar, ν₁bar, ν₂bar, hγ_fc, hγbar_fc, lam, hlam, hdnz, hEq, hAxis⟩ <;>
    exact ⟨γbar, ν₂bar, ν₁bar, hγ_fc, isFramedCurveOn_swap hγbar_fc, lam, hlam, hdnz, hEq, hAxis⟩

include hI in
/-- Swapping the normal fields of `(ν₂, ν̄₁)`-mates `(γ, ν₁, ν₂)` and `(γ̄, ν̄₁, ν̄₂)` on `I` yields
`(ν₂, ν̄₂)`-mates `(γ, ν₁, ν₂)` and `(γ̄, ν̄₂, ν̄₁)` with curvature invariants
`(-ℓ̄(t), -n̄(t), -m̄(t), -ᾱ(t))`. -/
theorem areFramedBertrandTypeMatesOn_nu2_nu1_swap_curvatures {γbar ν₁bar ν₂bar : ℝ → ℝ³}
    (hmates : AreFramedBertrandTypeMatesOn I .nu2 .nu1 γ ν₁ ν₂ γbar ν₁bar ν₂bar) :
    AreFramedBertrandTypeMatesOn I .nu2 .nu2 γ ν₁ ν₂ γbar ν₂bar ν₁bar ∧
      ∀ t ∈ I, framedEll ν₂bar ν₁bar I t = -framedEll ν₁bar ν₂bar I t ∧
        framedM ν₂bar ν₁bar I t = -framedN ν₁bar ν₂bar I t ∧
        framedN ν₂bar ν₁bar I t = -framedM ν₁bar ν₂bar I t ∧
        framedAlpha γbar ν₂bar ν₁bar I t = -framedAlpha γbar ν₁bar ν₂bar I t := by
  rw [areFramedBertrandTypeMatesOn_iff] at hmates
  obtain ⟨hγ_fc, hγbar_fc, lam, hlam, hdnz, hEq, hAxis⟩ := hmates
  exact ⟨⟨hγ_fc, isFramedCurveOn_swap hγbar_fc, lam, hlam, hdnz, hEq, hAxis⟩,
    fun t ht ↦ ⟨framedEll_swap hγbar_fc hI ht, framedM_swap ν₁bar ν₂bar I t,
      framedN_swap ν₁bar ν₂bar I t, framedAlpha_swap γbar ν₁bar ν₂bar I t⟩⟩

include hI hγ in
/-- Every framed curve `(γ, ν₁, ν₂)` with an adapted frame (`ℓ ≡ 0` on `I`) is automatically both
a `(ν₂, ν̄₁)`-Bertrand framed curve and a `(ν₂, ν̄₂)`-Bertrand framed curve on `I`. -/
theorem isFramedBertrandTypeOn_nu2_of_adapted (hℓ : ∀ t ∈ I, framedEll ν₁ ν₂ I t = 0) :
    IsFramedBertrandTypeOn I .nu2 .nu1 γ ν₁ ν₂ ∧
      IsFramedBertrandTypeOn I .nu2 .nu2 γ ν₁ ν₂ := by
  have h1 : IsFramedBertrandTypeOn I .nu2 .nu1 γ ν₁ ν₂ := by
    rw [isFramedBertrandTypeOn_nu2_nu1_iff hI hγ]
    refine ⟨1, one_ne_zero, fun _ ↦ Real.pi / 2, contDiffOn_const, fun t ht ↦ ?_⟩
    rw [hℓ t ht, Real.cos_pi_div_two]; ring
  exact ⟨h1, (isFramedBertrandTypeOn_nu2_nu2_iff).mpr h1⟩

include hI hγ in
/-- Every framed curve `(γ, ν₁, ν₂)` with an adapted frame (`ℓ ≡ 0` on `I`) is automatically both
a `(ν₁, ν̄₁)`-Bertrand framed curve and a `(ν₁, ν̄₂)`-Bertrand framed curve (as well as classical
Bertrand and Mannheim framed curves) on `I`. -/
theorem isFramedBertrandTypeOn_nu1_of_adapted (hℓ : ∀ t ∈ I, framedEll ν₁ ν₂ I t = 0) :
    IsFramedBertrandTypeOn I .nu1 .nu1 γ ν₁ ν₂ ∧
      IsFramedBertrandTypeOn I .nu1 .nu2 γ ν₁ ν₂ ∧
      IsFramedBertrandCurveOn I γ ν₁ ν₂ ∧
      IsFramedMannheimCurveOn I γ ν₁ ν₂ := by
  let γbar : ℝ → ℝ³ := fun t ↦ γ t + (1 : ℝ) • ν₁ t
  have hγbar : IsFramedCurveOn I γbar ν₁ ν₂ := by
    have hcd : ContDiffOn ℝ ∞ γbar I := by
      simpa [γbar] using hγ.contDiffOn_base.add hγ.contDiffOn_nu1
    refine ⟨hcd, hγ.contDiffOn_nu1, hγ.contDiffOn_nu2,
      fun t ht ↦ ⟨hγ.norm_nu1 ht, hγ.norm_nu2 ht, hγ.inner_nu1_nu2 ht⟩, fun t ht ↦ ?_⟩
    have hf := isRightHandedFrame3_framed hγ ht
    have hd : derivWithin γbar I t =
        (framedAlpha γ ν₁ ν₂ I t + (1 : ℝ) * framedM ν₁ ν₂ I t) • framedMu ν₁ ν₂ t +
          (0 : ℝ) • ν₁ t + ((1 : ℝ) * framedEll ν₁ ν₂ I t) • ν₂ t :=
      (hasDerivWithinAt_base_add_smul_nu1 hI hγ ht (hasDerivWithinAt_const t I (1 : ℝ))
        (fun _ _ ↦ rfl)).derivWithin (hI.uniqueDiffOn t ht)
    rw [hd, hℓ t ht]
    simp [real_inner_smul_left, hf.inner_b_t, hf.inner_b_n]
  have hm1 : AreFramedBertrandTypeMatesOn I .nu1 .nu1 γ ν₁ ν₂ γbar ν₁ ν₂ :=
    ⟨hγ, hγbar, fun _ ↦ 1, contDiffOn_const,
      (DenseNonzeroOn.const_iff hI.nonempty 1).mpr one_ne_zero, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hm2 : AreFramedBertrandTypeMatesOn I .nu1 .nu2 γ ν₁ ν₂ γbar ν₂ ν₁ :=
    ⟨hγ, isFramedCurveOn_swap hγbar, fun _ ↦ 1, contDiffOn_const,
      (DenseNonzeroOn.const_iff hI.nonempty 1).mpr one_ne_zero, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hne := hm1.exists_base_ne hI.nonempty
  exact ⟨⟨γbar, ν₁, ν₂, hm1⟩, ⟨γbar, ν₂, ν₁, hm2⟩,
    ⟨γbar, ν₁, ν₂, hne, hγ, hγbar, fun _ ↦ 1, contDiffOn_const, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    ⟨γbar, ν₂, ν₁, hne, hγ, isFramedCurveOn_swap hγbar, fun _ ↦ 1, contDiffOn_const,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

end Nu2Nu

/-! ### 3. `(ν₂, μ̄)`-Bertrand Framed Curves -/

section Nu2Mu
variable {I : Set ℝ} (hI : IsNontrivialInterval I) {γ ν₁ ν₂ : ℝ → ℝ³}
  (hγ : IsFramedCurveOn I γ ν₁ ν₂)

include hI hγ in
/-- A framed curve `(γ, ν₁, ν₂)` on a nontrivial interval `I` is a `(ν₂, μ̄)`-Bertrand framed curve
if and only if `ℓ(t) = 0` on `I` and there exists a smooth densely nonzero function `λ` on `I`
such that `α(t) + λ(t) n(t) = 0` on `I`. -/
theorem isFramedBertrandTypeOn_nu2_mu_iff :
    IsFramedBertrandTypeOn I .nu2 .mu γ ν₁ ν₂ ↔
      (∀ t ∈ I, framedEll ν₁ ν₂ I t = 0) ∧
      ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ DenseNonzeroOn I lam ∧
        ∀ t ∈ I, framedAlpha γ ν₁ ν₂ I t + lam t * framedN ν₁ ν₂ I t = 0 := by
  constructor
  · rintro ⟨γbar, ν₁bar, ν₂bar, hm⟩
    rw [areFramedBertrandTypeMatesOn_iff] at hm
    obtain ⟨_, hγbar, lam, hlam_cd, hdnz, hEq, hAxis⟩ := hm
    simp only [framedAxisVec_nu2, framedAxisVec_mu] at hEq hAxis
    have hd_all : ∀ t ∈ I,
        derivWithin γbar I t =
          (framedAlpha γ ν₁ ν₂ I t + lam t * framedN ν₁ ν₂ I t) • framedMu ν₁ ν₂ t -
            (lam t * framedEll ν₁ ν₂ I t) • ν₁ t + derivWithin lam I t • ν₂ t :=
      fun t ht ↦ (hasDerivWithinAt_base_add_smul_nu2 hI hγ ht
        (((hlam_cd.differentiableOn (by simp)) t ht).hasDerivWithinAt) hEq).derivWithin
        (hI.uniqueDiffOn t ht)
    have hmul_ℓ : ∀ t ∈ I, lam t * framedEll ν₁ ν₂ I t = 0 := fun t ht ↦ by
      have hf := isRightHandedFrame3_framed hγ ht
      have hbar := derivWithin_eq_framedAlpha_smul_framedMu hγbar ht
      rw [← hAxis t ht, hd_all t ht] at hbar
      have hin := congrArg (fun v ↦ ⟪v, ν₁ t⟫) hbar
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hf.inner_b_t, hf.inner_t_t,
        hf.inner_n_t, mul_zero, mul_one, zero_sub, add_zero] at hin
      linarith
    have hα_n : ∀ t ∈ I, framedAlpha γ ν₁ ν₂ I t + lam t * framedN ν₁ ν₂ I t = 0 := fun t ht ↦ by
      have hf := isRightHandedFrame3_framed hγ ht
      have hbar := derivWithin_eq_framedAlpha_smul_framedMu hγbar ht
      rw [← hAxis t ht, hd_all t ht] at hbar
      have hin := congrArg (fun v ↦ ⟪v, framedMu ν₁ ν₂ t⟫) hbar
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hf.inner_b_b, hf.inner_t_b,
        hf.inner_n_b, mul_one, mul_zero, sub_zero, add_zero] at hin
      exact hin
    exact ⟨eq_zero_of_mul_eq_zero_of_denseNonzeroOn (contDiffOn_framedEll hγ hI).continuousOn
      hdnz hmul_ℓ, ⟨lam, hlam_cd, hdnz, hα_n⟩⟩
  · rintro ⟨hℓ, lam, hlam_cd, hdnz, hα_n⟩
    let γbar : ℝ → ℝ³ := fun t ↦ γ t + lam t • ν₂ t
    have hγbar : IsFramedCurveOn I γbar (framedMu ν₁ ν₂) ν₁ := by
      refine ⟨hγ.contDiffOn_base.add (hlam_cd.smul hγ.contDiffOn_nu2), contDiffOn_framedMu hγ,
        hγ.contDiffOn_nu1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · have hf := isRightHandedFrame3_framed hγ ht
        exact ⟨hf.norm_b, hf.norm_t, hf.inner_b_t⟩
      · have hf := isRightHandedFrame3_framed hγ ht
        have hlam_d := ((hlam_cd.differentiableOn (by simp)) t ht).hasDerivWithinAt
        have hd : derivWithin γbar I t =
            (framedAlpha γ ν₁ ν₂ I t + lam t * framedN ν₁ ν₂ I t) • framedMu ν₁ ν₂ t -
              (lam t * framedEll ν₁ ν₂ I t) • ν₁ t + derivWithin lam I t • ν₂ t :=
          (hasDerivWithinAt_base_add_smul_nu2 hI hγ ht hlam_d (fun _ _ ↦ rfl)).derivWithin
            (hI.uniqueDiffOn t ht)
        rw [hd, hα_n t ht, hℓ t ht]
        simp [real_inner_smul_left, hf.inner_n_b, hf.inner_n_t]
    refine ⟨γbar, framedMu ν₁ ν₂, ν₁, hγ, hγbar, lam, hlam_cd, hdnz, fun _ _ ↦ rfl,
      fun t ht ↦ ?_⟩
    simp only [framedAxisVec_nu2, framedAxisVec_mu, framedMu_def]
    exact (isRightHandedFrame3_framed hγ ht).cross3_b_t.symm

include hI in
/-- If `(γ, ν₁, ν₂)` and `(γ̄, ν̄₁, ν̄₂)` are `(ν₂, μ̄)`-mates on `I` and `n(t) ≠ 0` on `I`,
then `γ̄` coincides with the circular evolute `γ(t) - (α(t) / n(t)) • ν₂(t)` on `I`. -/
theorem nu2_mu_mate_eq_circular_evolute_of_framedN_ne_zero {γbar ν₁bar ν₂bar : ℝ → ℝ³}
    (hmates : AreFramedBertrandTypeMatesOn I .nu2 .mu γ ν₁ ν₂ γbar ν₁bar ν₂bar)
    (hn_ne : ∀ t ∈ I, framedN ν₁ ν₂ I t ≠ 0) {t : ℝ} (ht : t ∈ I) :
    γbar t = γ t - (framedAlpha γ ν₁ ν₂ I t / framedN ν₁ ν₂ I t) • ν₂ t := by
  rw [areFramedBertrandTypeMatesOn_iff] at hmates
  obtain ⟨hγ_fc, hγbar_fc, lam, hlam_cd, _, hEq, hAxis⟩ := hmates
  simp only [framedAxisVec_nu2, framedAxisVec_mu] at hEq hAxis
  have hf := isRightHandedFrame3_framed hγ_fc ht
  have hlam_d := ((hlam_cd.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have hd := (hasDerivWithinAt_base_add_smul_nu2 hI hγ_fc ht hlam_d hEq).derivWithin
    (hI.uniqueDiffOn t ht)
  have hbar := derivWithin_eq_framedAlpha_smul_framedMu hγbar_fc ht
  rw [← hAxis t ht, hd] at hbar
  have hin := congrArg (fun v ↦ ⟪v, framedMu ν₁ ν₂ t⟫) hbar
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hf.inner_b_b, hf.inner_t_b,
    hf.inner_n_b, mul_one, mul_zero, sub_zero, add_zero] at hin
  have hlam_eq : lam t = -(framedAlpha γ ν₁ ν₂ I t / framedN ν₁ ν₂ I t) := by
    have hn0 := hn_ne t ht; field_simp [hn0]; linarith
  rw [hEq t ht, hlam_eq, neg_smul, sub_eq_add_neg]

include hI in
/-- Curvature invariants `(ℓ̄, m̄, n̄, ᾱ)` of a `(ν₂, μ̄)`-mate `(γ̄, ν̄₁, ν̄₂)` given by
`γ̄ = γ + λ • ν₂`, `ν̄₁ = cos θ • μ - sin θ • ν₁`, and `ν̄₂ = sin θ • μ + cos θ • ν₁` on `I`. -/
theorem framedBertrandTypeMate_nu2_mu_curvatures {γbar ν₁bar ν₂bar : ℝ → ℝ³}
    (hmates : AreFramedBertrandTypeMatesOn I .nu2 .mu γ ν₁ ν₂ γbar ν₁bar ν₂bar)
    {lam θ : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I) (hθ : ContDiffOn ℝ ∞ θ I)
    (hγbar : ∀ t ∈ I, γbar t = γ t + lam t • ν₂ t)
    (hν₁bar : ∀ t ∈ I, ν₁bar t = Real.cos (θ t) • framedMu ν₁ ν₂ t - Real.sin (θ t) • ν₁ t)
    (hν₂bar : ∀ t ∈ I, ν₂bar t = Real.sin (θ t) • framedMu ν₁ ν₂ t + Real.cos (θ t) • ν₁ t)
    {t : ℝ} (ht : t ∈ I) :
    framedEll ν₁bar ν₂bar I t = -derivWithin θ I t - framedM ν₁ ν₂ I t ∧
      framedM ν₁bar ν₂bar I t = -framedN ν₁ ν₂ I t * Real.cos (θ t) ∧
      framedN ν₁bar ν₂bar I t = -framedN ν₁ ν₂ I t * Real.sin (θ t) ∧
      framedAlpha γbar ν₁bar ν₂bar I t = derivWithin lam I t := by
  have hm_copy := hmates
  rw [areFramedBertrandTypeMatesOn_iff] at hm_copy
  obtain ⟨hγ_fc, hγbar_fc, _, _, _, _, hAxis⟩ := hm_copy
  simp only [framedAxisVec_nu2, framedAxisVec_mu] at hAxis
  have hℓ0 := ((isFramedBertrandTypeOn_nu2_mu_iff hI hγ_fc).mp ⟨γbar, ν₁bar, ν₂bar, hmates⟩).1 t ht
  have hf := isRightHandedFrame3_framed hγ_fc ht
  have hfbar := isRightHandedFrame3_framed hγbar_fc ht
  have hd_μ := hasDerivWithinAt_framedMu hγ_fc hI ht
  have hd_ν₁ := hasDerivWithinAt_framedNu1 hγ_fc hI ht
  rw [hℓ0, zero_smul, zero_add] at hd_ν₁
  have hd1 := derivWithin_cos_smul_sub_sin_smul hI hθ ht hd_μ hd_ν₁ hν₁bar
  rw [← hν₂bar t ht] at hd1
  have hd1_simp : derivWithin ν₁bar I t =
      (-derivWithin θ I t - framedM ν₁ ν₂ I t) • ν₂bar t -
        (framedN ν₁ ν₂ I t * Real.cos (θ t)) • ν₂ t := by
    rw [hd1, hν₂bar t ht]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hd2 := derivWithin_sin_smul_add_cos_smul hI hθ ht hd_μ hd_ν₁ hν₂bar
  rw [← hν₁bar t ht] at hd2
  have hd2_simp : derivWithin ν₂bar I t =
      (derivWithin θ I t + framedM ν₁ ν₂ I t) • ν₁bar t -
        (framedN ν₁ ν₂ I t * Real.sin (θ t)) • ν₂ t := by
    rw [hd2, hν₁bar t ht]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hℓbar : framedEll ν₁bar ν₂bar I t = -derivWithin θ I t - framedM ν₁ ν₂ I t := by
    rw [framedEll_def, hd1_simp, hAxis t ht]
    simp only [inner_sub_left, real_inner_smul_left, hfbar.inner_n_n, hfbar.inner_b_n]; ring
  have hmbar : framedM ν₁bar ν₂bar I t = -framedN ν₁ ν₂ I t * Real.cos (θ t) := by
    rw [framedM_def, hd1_simp, ← hAxis t ht, hAxis t ht]
    simp only [inner_sub_left, real_inner_smul_left, hfbar.inner_n_b, hfbar.inner_b_b]; ring
  have hnbar : framedN ν₁bar ν₂bar I t = -framedN ν₁ ν₂ I t * Real.sin (θ t) := by
    rw [framedN_def, hd2_simp, ← hAxis t ht, hAxis t ht]
    simp only [inner_sub_left, real_inner_smul_left, hfbar.inner_t_b, hfbar.inner_b_b]; ring
  have hαbar : framedAlpha γbar ν₁bar ν₂bar I t = derivWithin lam I t := by
    have hlam_d := ((hlam.differentiableOn (by simp)) t ht).hasDerivWithinAt
    have hdγ := (hasDerivWithinAt_base_add_smul_nu2 hI hγ_fc ht hlam_d hγbar).derivWithin
      (hI.uniqueDiffOn t ht)
    rw [framedAlpha_def, hdγ, ← hAxis t ht]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hf.inner_b_n, hf.inner_t_n,
      hf.inner_n_n]; ring
  exact ⟨hℓbar, hmbar, hnbar, hαbar⟩

end Nu2Mu

end Papers.arxiv_2403_19138
