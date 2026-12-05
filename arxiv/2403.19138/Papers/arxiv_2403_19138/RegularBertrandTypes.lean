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
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tangent and Principal-Normal Bertrand Types of Non-Degenerate Space Curves

Formalization of the tangent and principal-normal $(\mathbf{v}, \overline{\mathbf{w}})$-Bertrand
types in Section 3 of Nakatsuyama and Takahashi (`arXiv:2403.19138v1`) under standard Lean axioms:
non-existence of $(\mathbf{t}, \overline{\mathbf{t}})$-, $(\mathbf{t}, \overline{\mathbf{b}})$-,
and $(\mathbf{b}, \overline{\mathbf{t}})$-Bertrand type curves, planar involute characterization
for $(\mathbf{t}, \overline{\mathbf{n}})$, planar evolute characterization for
$(\mathbf{n}, \overline{\mathbf{t}})$, mate curvature/torsion formulas, and circle and
logarithmic-spiral witnesses.

## Main declarations

- `Papers.arxiv_2403_19138.not_isRegularBertrandTypeOn_tangent_tangent`,
  `Papers.arxiv_2403_19138.not_isRegularBertrandTypeOn_tangent_binormal`,
  `Papers.arxiv_2403_19138.not_isRegularBertrandTypeOn_binormal_tangent`
- `Papers.arxiv_2403_19138.isRegularBertrandTypeOn_tangent_principalNormal_iff`,
  `Papers.arxiv_2403_19138.frenetCurvature_torsion_of_tangent_principalNormal_mates`
- `Papers.arxiv_2403_19138.isRegularBertrandTypeOn_principalNormal_tangent_iff`,
  `Papers.arxiv_2403_19138.frenetCurvature_torsion_of_principalNormal_tangent_mates`
- `isRegularBertrandTypeOn_principalNormal_principalNormal_iff_isBertrandCurveOn`,
  `isRegularBertrandTypeOn_principalNormal_binormal_iff_isMannheimCurveOn`
- `Papers.arxiv_2403_19138.isRegularBertrandTypeOn_tangent_principalNormal_circle`,
  `Papers.arxiv_2403_19138.not_isRegularBertrandTypeOn_principalNormal_tangent_circle`,
  `Papers.arxiv_2403_19138.unitSpeedLogSpiral`,
  `Papers.arxiv_2403_19138.isRegularBertrandTypeOn_principalNormal_tangent_unitSpeedLogSpiral`

## Source correspondence

Corresponds to `main.tex`, Section 3 (`arXiv:2403.19138v1`):
- `\label{tt-Bertrand-type}`, `\label{bt-Bertrand-type}`:
  `not_isRegularBertrandTypeOn_tangent_tangent`, `not_isRegularBertrandTypeOn_tangent_binormal`,
  `not_isRegularBertrandTypeOn_binormal_tangent`
- `\label{tn-Bertrand-type}` + Remark (`main.tex`, lines 964–967):
  `isRegularBertrandTypeOn_tangent_principalNormal_iff`,
  `frenetCurvature_torsion_of_tangent_principalNormal_mates`
- `\label{nt-Bertrand-type}` + Remark (`main.tex`, lines 1062–1066):
  `isRegularBertrandTypeOn_principalNormal_tangent_iff`,
  `frenetCurvature_torsion_of_principalNormal_tangent_mates`
- `\label{Bertrand-type-regular}`, `\label{regular-Mannheim}`:
  `isRegularBertrandTypeOn_principalNormal_principalNormal_iff_isBertrandCurveOn`,
  `isRegularBertrandTypeOn_principalNormal_binormal_iff_isMannheimCurveOn`

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2403_19138

open Filter InnerProductGeometry Set Topology WithLp
open scoped ContDiff RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Shared Interval Calculus Helpers -/

section SharedHelpers

private lemma eq_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f₁ f₂ : E} {I : Set ℝ} {t : ℝ} (hu : UniqueDiffWithinAt ℝ I t)
    (h₁ : HasDerivWithinAt f f₁ I t) (h₂ : HasDerivWithinAt f f₂ I t) : f₁ = f₂ :=
  (h₁.derivWithin hu).symm.trans (h₂.derivWithin hu)
private lemma hasDerivWithinAt_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} {f : ℝ → E} (hf : ContDiffOn ℝ ∞ f I) {s : ℝ} (hs : s ∈ I) :
    HasDerivWithinAt f (derivWithin f I s) I s :=
  ((hf.differentiableOn (by simp)) s hs).hasDerivWithinAt
private lemma frenetAxisVec_ne_zero (a : FrenetAxis) {I : Set ℝ} {γ : ℝ → ℝ³}
    (hγ : IsNonDegenerateCurveOn I γ) {t : ℝ} (ht : t ∈ I) : frenetAxisVec a γ I t ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_frenetAxisVec a hγ ht]; exact one_ne_zero)
private lemma derivWithin_mate_shift {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ γbar u : ℝ → ℝ³} {lam : ℝ → ℝ} (hγ : IsNonDegenerateCurveOn I γ)
    (hunit : IsUnitSpeedOn I γ) (hlam : ContDiffOn ℝ ∞ lam I) (hu : ContDiffOn ℝ ∞ u I)
    (hγbar_eq : ∀ s ∈ I, γbar s = γ s + lam s • u s) {s : ℝ} (hs : s ∈ I) :
    derivWithin γbar I s =
      curveTangentWithin γ I s + derivWithin lam I s • u s + lam s • derivWithin u I s := by
  have hγ_d : HasDerivWithinAt γ (curveTangentWithin γ I s) I s := by
    have hd := hasDerivWithinAt_of_contDiffOn hγ.1 hs; rwa [curveTangentWithin_of_isUnitSpeedOn
      hunit hs]
  have hsum := hγ_d.add ((hasDerivWithinAt_of_contDiffOn hlam hs).smul
    (hasDerivWithinAt_of_contDiffOn hu hs))
  rw [(hsum.congr hγbar_eq (hγbar_eq s hs)).derivWithin (hI.uniqueDiffOn s hs)]; module
private lemma inner_derivWithin_eq_zero {I : Set ℝ} {γ : ℝ → ℝ³} {u : ℝ³}
    (hγ : IsNonDegenerateCurveOn I γ) {s : ℝ} (hs : s ∈ I)
    (hperp : ⟪curveTangentWithin γ I s, u⟫ = 0) : ⟪derivWithin γ I s, u⟫ = 0 := by
  rw [curveTangentWithin_def, real_inner_smul_left, mul_eq_zero] at hperp
  exact hperp.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (hγ.isRegularCurveWithin.2 s hs)))

private lemma derivWithin2_eq_tan_add_normal {I : Set ℝ} {γ : ℝ → ℝ³}
    (hγ : IsNonDegenerateCurveOn I γ) {s : ℝ} (hs : s ∈ I) :
    derivWithin (derivWithin γ I) I s =
      ⟪derivWithin (derivWithin γ I) I s, curveTangentWithin γ I s⟫ • curveTangentWithin γ I s +
        (‖derivWithin γ I s‖ ^ 2 * frenetCurvatureWithin γ I s) •
          principalNormalWithin γ I s := by
  have hn0 := norm_ne_zero_iff.mpr (hγ.isRegularCurveWithin.2 s hs)
  have ha0 : ‖curveNormalAccelWithin γ I s‖ ≠ 0 := fun h0 ↦ by
    have hcr := norm_cross3_derivWithin_eq_mul_norm_curveNormalAccelWithin γ I s
    rw [h0, mul_zero, norm_eq_zero] at hcr; exact hγ.2 s hs hcr
  have htan : (‖derivWithin γ I s‖ ^ 2)⁻¹ • ⟪derivWithin (derivWithin γ I) I s,
      derivWithin γ I s⟫ • derivWithin γ I s = ⟪derivWithin (derivWithin γ I) I s,
        curveTangentWithin γ I s⟫ • curveTangentWithin γ I s := by
    rw [curveTangentWithin_def, real_inner_smul_right, smul_smul, smul_smul]
    congr 1; field_simp [hn0]
  have hacc : curveNormalAccelWithin γ I s =
      (‖derivWithin γ I s‖ ^ 2 * frenetCurvatureWithin γ I s) • principalNormalWithin γ I s := by
    rw [frenetCurvatureWithin_def, principalNormalWithin_def, smul_smul,
      show ‖derivWithin γ I s‖ ^ 2 * ((‖derivWithin γ I s‖ ^ 2)⁻¹ *
        ‖curveNormalAccelWithin γ I s‖) * ‖curveNormalAccelWithin γ I s‖⁻¹ = 1 by
          field_simp [hn0, ha0], one_smul]
  nth_rw 1 [← sub_add_cancel (derivWithin (derivWithin γ I) I s) ((‖derivWithin γ I s‖ ^ 2)⁻¹ •
    ⟪derivWithin (derivWithin γ I) I s, derivWithin γ I s⟫ • derivWithin γ I s)]
  rw [← curveNormalAccelWithin_def, hacc, htan, add_comm]

private lemma const_nonzero_of_derivWithin_eq_zero {I : Set ℝ} (hI : IsNontrivialInterval I)
    {lam : ℝ → ℝ} (hlam_cd : ContDiffOn ℝ ∞ lam I) (hlam_dnz : DenseNonzeroOn I lam)
    (hderiv : ∀ s ∈ I, derivWithin lam I s = 0) : ∃ A : ℝ, A ≠ 0 ∧ ∀ s ∈ I, lam s = A := by
  obtain ⟨t₀, ht₀⟩ := hI.nonempty
  have hconst : ∀ s ∈ I, lam s = lam t₀ := fun s hs ↦
    eq_const_of_derivWithin_eq_zero hI (hlam_cd.differentiableOn (by simp)) hderiv hs ht₀
  refine ⟨lam t₀, fun h0 ↦ ?_, hconst⟩
  have hempty : {t ∈ I | lam t ≠ 0} = ∅ := by
    ext t; simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    exact fun ht ↦ (hconst t ht).trans h0
  have hsub := hlam_dnz ht₀; rw [hempty, closure_empty] at hsub; exact hsub

private lemma eq_neg_or_pos_of_pm {u v : ℝ³} (h : u = v ∨ u = -v) : v = u ∨ v = -u := by
  rcases h with rfl | rfl; · exact Or.inl rfl
  · exact Or.inr (neg_neg _).symm

private lemma unit_vec_eq_pm_of_eq_smul {u v : ℝ³} {c : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (heq : u = c • v) : u = v ∨ u = -v := by
  have hnorm := congrArg norm heq
  rw [hu, norm_smul, hv, mul_one, Real.norm_eq_abs, eq_comm, abs_eq zero_le_one] at hnorm
  rcases hnorm with rfl | rfl <;> [left; right] <;> simpa using heq

private lemma isNonDegenerateCurveOn_of_cross3_eq_smul_binormal {I : Set ℝ} {γ γbar : ℝ → ℝ³}
    (hγ : IsNonDegenerateCurveOn I γ) (hγbar_cd : ContDiffOn ℝ ∞ γbar I) {c : ℝ → ℝ}
    (hc_ne : ∀ s ∈ I, c s ≠ 0) (hcross : ∀ s ∈ I, cross3 (derivWithin γbar I s)
      (derivWithin (derivWithin γbar I) I s) = c s • curveBinormalWithin γ I s) :
    IsNonDegenerateCurveOn I γbar := by
  refine ⟨hγbar_cd, fun s hs h0 ↦ ?_⟩; rw [hcross s hs] at h0
  exact hc_ne s hs ((smul_eq_zero.mp h0).resolve_right (frenetAxisVec_ne_zero .binormal hγ hs))

private lemma frenetTorsionWithin_eq_zero_of_binormal_eq {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ γbar : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) (hunit : IsUnitSpeedOn I γ)
    (hγbar : IsNonDegenerateCurveOn I γbar)
    (hB_eq : ∀ t ∈ I, curveBinormalWithin γbar I t = curveBinormalWithin γ I t)
    (hτ : ∀ t ∈ I, frenetTorsionWithin γ I t = 0) {s : ℝ} (hs : s ∈ I) :
    frenetTorsionWithin γbar I s = 0 := by
  have hd_B := eq_of_hasDerivWithinAt (hI.uniqueDiffOn s hs)
    (hasDerivWithinAt_curveBinormalWithin hI hγbar hs)
    ((hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn hI hγ hunit hs).2.2.congr
      hB_eq (hB_eq s hs))
  rw [hτ s hs, neg_zero, zero_smul] at hd_B
  have hnorm := congrArg norm hd_B
  rw [norm_smul, (isRightHandedFrame3_frenetWithin hγbar hs).norm_n, mul_one, norm_zero,
    Real.norm_eq_abs, abs_neg, abs_mul, abs_norm, mul_eq_zero, norm_eq_zero] at hnorm
  exact abs_eq_zero.mp (hnorm.resolve_left (hγbar.isRegularCurveWithin.2 s hs))

private lemma frenetInvariants_congr {I : Set ℝ} (hI : IsNontrivialInterval I) {γ₁ γ₂ : ℝ → ℝ³}
    (h₁ : IsNonDegenerateCurveOn I γ₁) (h₂ : IsNonDegenerateCurveOn I γ₂) (heq : EqOn γ₁ γ₂ I)
    {s : ℝ} (hs : s ∈ I) : frenetCurvatureWithin γ₁ I s = frenetCurvatureWithin γ₂ I s ∧
      frenetTorsionWithin γ₁ I s = frenetTorsionWithin γ₂ I s := by
  have hc1 : EqOn (derivWithin γ₁ I) (derivWithin γ₂ I) I :=
    fun _ _ ↦ derivWithin_congr heq (heq ‹_›)
  have hc2 : EqOn (derivWithin (derivWithin γ₁ I) I) (derivWithin (derivWithin γ₂ I) I) I :=
    fun _ _ ↦ derivWithin_congr hc1 (hc1 ‹_›)
  exact ⟨by rw [frenetCurvatureWithin_eq_norm_cross3_div, frenetCurvatureWithin_eq_norm_cross3_div,
    hc1 hs, hc2 hs], by rw [frenetTorsionWithin_eq_tripleProduct3_div hI h₁ hs,
    frenetTorsionWithin_eq_tripleProduct3_div hI h₂ hs, hc1 hs, hc2 hs,
    derivWithin_congr hc2 (hc2 hs)]⟩


end SharedHelpers

/-! ### 2. Tangent and Principal-Normal Bertrand-Type Characterizations -/

section Characterizations

variable {I : Set ℝ} (hI : IsNontrivialInterval I)
  {γ : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) (hunit : IsUnitSpeedOn I γ)
include hI hγ hunit

/-- **Proposition**: No non-degenerate unit-speed curve on a
nontrivial interval `I` is a `(tangent, tangent)`-Bertrand type curve on `I`. -/
theorem not_isRegularBertrandTypeOn_tangent_tangent :
    ¬ IsRegularBertrandTypeOn I .tangent .tangent γ := by
  rintro ⟨γbar, ⟨t₀, ht₀, hne⟩, _, hγbar, lam, hlam_cd, _, hγbar_eq, haxis⟩
  have hlam0 : ∀ s ∈ I, lam s = 0 := fun s hs ↦ by
    have hd := derivWithin_mate_shift hI hγ hunit hlam_cd (contDiffOn_curveTangentWithin hI hγ)
      (fun t ht ↦ by simpa [frenetAxisVec_tangent] using hγbar_eq t ht) hs
    rw [(frenet_serret_within_equations_of_isUnitSpeedOn hI hγ hunit hs).1] at hd
    have hf := isRightHandedFrame3_frenetWithin hγ hs
    have hperp : ⟪curveTangentWithin γbar I s, principalNormalWithin γ I s⟫ = 0 := by
      rcases eq_neg_or_pos_of_pm (haxis s hs) with h | h <;>
        simp only [frenetAxisVec_tangent] at h <;> rw [h]
      · exact hf.inner_t_n
      · rw [inner_neg_left, hf.inner_t_n, neg_zero]
    have hN := inner_derivWithin_eq_zero hγbar hs hperp
    simp only [hd, inner_add_left, real_inner_smul_left, hf.inner_t_n, hf.inner_n_n,
      mul_zero, mul_one, zero_add] at hN
    exact (mul_eq_zero.mp hN).resolve_right (frenetCurvatureWithin_pos hγ hs).ne'
  have h0 := hγbar_eq t₀ ht₀; rw [hlam0 t₀ ht₀, frenetAxisVec_tangent, zero_smul, add_zero] at h0
  exact hne h0

private lemma tangent_mate_tbar_const {γbar : ℝ → ℝ³} {lam : ℝ → ℝ}
    (hγbar : IsNonDegenerateCurveOn I γbar) (hlam_cd : ContDiffOn ℝ ∞ lam I)
    (hγbar_eq : ∀ s ∈ I, γbar s = γ s + lam s • curveTangentWithin γ I s)
    (hperp : ∀ s ∈ I, ⟪curveTangentWithin γbar I s, curveTangentWithin γ I s⟫ = 0) :
    (∀ s ∈ I, derivWithin lam I s = -1) ∧
      (∀ s ∈ I, derivWithin γbar I s =
        (lam s * frenetCurvatureWithin γ I s) • principalNormalWithin γ I s) ∧
      ((∀ t ∈ I, curveTangentWithin γbar I t = principalNormalWithin γ I t) ∨
        ∀ t ∈ I, curveTangentWithin γbar I t = -principalNormalWithin γ I t) := by
  have hd_eq : ∀ s ∈ I, derivWithin γbar I s = (1 + derivWithin lam I s) •
      curveTangentWithin γ I s +
      (lam s * frenetCurvatureWithin γ I s) • principalNormalWithin γ I s := fun s hs ↦ by
    have hd := derivWithin_mate_shift hI hγ hunit hlam_cd (contDiffOn_curveTangentWithin hI hγ)
      hγbar_eq hs
    rw [(frenet_serret_within_equations_of_isUnitSpeedOn hI hγ hunit hs).1] at hd; rw [hd]; module
  have hlam' : ∀ s ∈ I, derivWithin lam I s = -1 := fun s hs ↦ by
    have hf := isRightHandedFrame3_frenetWithin hγ hs
    have hT0 := inner_derivWithin_eq_zero hγbar hs (hperp s hs)
    simp only [hd_eq s hs, inner_add_left, real_inner_smul_left, hf.inner_t_t, hf.inner_n_t,
      mul_one, mul_zero, add_zero] at hT0; linarith
  have hd_simp : ∀ s ∈ I, derivWithin γbar I s =
      (lam s * frenetCurvatureWithin γ I s) • principalNormalWithin γ I s := fun s hs ↦ by
    rw [hd_eq s hs, hlam' s hs, add_neg_cancel, zero_smul, zero_add]
  refine ⟨hlam', hd_simp, eq_or_neg_const_on_interval hI.isConnected
    (contDiffOn_curveTangentWithin hI hγbar).continuousOn
    (contDiffOn_principalNormalWithin hI hγ).continuousOn
    (fun s hs ↦ (isRightHandedFrame3_frenetWithin hγbar hs).norm_t)
    (fun s hs ↦ unit_vec_eq_pm_of_eq_smul (isRightHandedFrame3_frenetWithin hγbar hs).norm_t
      (isRightHandedFrame3_frenetWithin hγ hs).norm_n
      (by rw [curveTangentWithin_def, hd_simp s hs, smul_smul]))⟩

private lemma tangent_principalNormal_frame_step {γbar : ℝ → ℝ³}
    (hγbar : IsNonDegenerateCurveOn I γbar) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hTbar_eq : ∀ t ∈ I, curveTangentWithin γbar I t = ε • principalNormalWithin γ I t)
    {s : ℝ} (hs : s ∈ I) (hτ0 : frenetTorsionWithin γ I s = 0) :
    ‖derivWithin γbar I s‖ * frenetCurvatureWithin γbar I s = frenetCurvatureWithin γ I s ∧
      principalNormalWithin γbar I s = (-ε) • curveTangentWithin γ I s ∧
      curveBinormalWithin γbar I s = curveBinormalWithin γ I s := by
  have hf := isRightHandedFrame3_frenetWithin hγ hs
  have hκ_pos := frenetCurvatureWithin_pos hγ hs
  have hvκ_pos : 0 < ‖derivWithin γbar I s‖ * frenetCurvatureWithin γbar I s :=
    mul_pos (norm_pos_iff.mpr (hγbar.isRegularCurveWithin.2 s hs))
      (frenetCurvatureWithin_pos hγbar hs)
  have hN_d := (hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn hI hγ hunit hs).2.1
  rw [hτ0, zero_smul, add_zero] at hN_d
  have hd_Tbar := eq_of_hasDerivWithinAt (hI.uniqueDiffOn s hs)
    (hasDerivWithinAt_curveTangentWithin hI hγbar hs)
    ((hN_d.const_smul ε).congr hTbar_eq (hTbar_eq s hs))
  have hnorm := congrArg norm hd_Tbar
  have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [norm_smul, (isRightHandedFrame3_frenetWithin hγbar hs).norm_n, mul_one, Real.norm_eq_abs,
    abs_of_pos hvκ_pos, norm_smul, norm_smul, hf.norm_t, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_neg, abs_of_pos hκ_pos, hε_abs, one_mul] at hnorm
  have hNbar_eq : principalNormalWithin γbar I s = (-ε) • curveTangentWithin γ I s := by
    have h1 := congrArg (fun v ↦ (frenetCurvatureWithin γ I s)⁻¹ • v) hd_Tbar
    rw [hnorm, smul_smul, inv_mul_cancel₀ hκ_pos.ne', one_smul, smul_smul, smul_smul] at h1
    rw [h1]; congr 1; field_simp [hκ_pos.ne']
  refine ⟨hnorm, hNbar_eq, ?_⟩
  rw [curveBinormalWithin_def, hTbar_eq s hs, hNbar_eq, cross3_smul_left, cross3_smul_right,
    hf.cross3_n_t]; simp only [smul_neg, smul_smul]; rcases hε with rfl | rfl <;> simp

private lemma involute_shift_calc (hτ : ∀ s ∈ I, frenetTorsionWithin γ I s = 0)
    {c : ℝ} (hc : ∀ s ∈ I, -s + c ≠ 0) :
    let γbar : ℝ → ℝ³ := fun s ↦ γ s + (-s + c) • curveTangentWithin γ I s
    IsNonDegenerateCurveOn I γbar ∧
      (∀ s ∈ I, curveTangentWithin γ I s = principalNormalWithin γbar I s ∨
        curveTangentWithin γ I s = -principalNormalWithin γbar I s) ∧
      (∀ s ∈ I, frenetCurvatureWithin γbar I s = 1 / |-s + c| ∧
        frenetTorsionWithin γbar I s = 0) := by
  intro γbar
  have hlam_cd : ContDiffOn ℝ ∞ (fun s ↦ -s + c) I := contDiffOn_id.neg.add contDiffOn_const
  have hγbar_cd : ContDiffOn ℝ ∞ γbar I :=
    hγ.1.add (hlam_cd.smul (contDiffOn_curveTangentWithin hI hγ))
  have hd1 : ∀ s ∈ I, derivWithin γbar I s =
      ((-s + c) * frenetCurvatureWithin γ I s) • principalNormalWithin γ I s := fun s hs ↦ by
    have hd := derivWithin_mate_shift hI hγ hunit hlam_cd (contDiffOn_curveTangentWithin hI hγ)
      (fun _ _ ↦ rfl) hs
    have hd_lam : derivWithin (fun t ↦ -t + c) I s = -1 :=
      ((hasDerivWithinAt_id s I).neg.add_const c).derivWithin (hI.uniqueDiffOn s hs)
    rw [(frenet_serret_within_equations_of_isUnitSpeedOn hI hγ hunit hs).1, hd_lam] at hd
    rw [hd]; module
  let g : ℝ → ℝ := fun s ↦ (-s + c) * frenetCurvatureWithin γ I s
  have hd2 : ∀ s ∈ I, derivWithin (derivWithin γbar I) I s = derivWithin g I s •
      principalNormalWithin γ I s + (-(g s * frenetCurvatureWithin γ I s)) •
        curveTangentWithin γ I s := fun s hs ↦ by
    have hN_d := (hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn hI hγ hunit hs).2.1
    rw [hτ s hs, zero_smul, add_zero] at hN_d
    rw [((hasDerivWithinAt_of_contDiffOn (hlam_cd.mul (contDiffOn_frenetCurvatureWithin hI hγ))
      hs).smul hN_d).congr hd1 (hd1 s hs) |>.derivWithin (hI.uniqueDiffOn s hs)]; module
  have hcross : ∀ s ∈ I, cross3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s) =
      ((-s + c) ^ 2 * frenetCurvatureWithin γ I s ^ 3) • curveBinormalWithin γ I s := fun s hs ↦ by
    rw [hd1 s hs, hd2 s hs, cross3_add_right, cross3_smul_left, cross3_smul_right, cross3_self,
      smul_zero, smul_zero, zero_add, cross3_smul_left, cross3_smul_right,
      (isRightHandedFrame3_frenetWithin hγ hs).cross3_n_t]
    dsimp only [g]; module
  have hγbar_nd := isNonDegenerateCurveOn_of_cross3_eq_smul_binormal hγ hγbar_cd
    (fun s hs ↦ mul_ne_zero (pow_ne_zero 2 (hc s hs))
      (pow_ne_zero 3 (frenetCurvatureWithin_pos hγ hs).ne')) hcross
  have hTbar_const := eq_or_neg_const_on_interval hI.isConnected
    (contDiffOn_curveTangentWithin hI hγbar_nd).continuousOn
    (contDiffOn_principalNormalWithin hI hγ).continuousOn
    (fun s hs ↦ (isRightHandedFrame3_frenetWithin hγbar_nd hs).norm_t)
    (fun s hs ↦ unit_vec_eq_pm_of_eq_smul (isRightHandedFrame3_frenetWithin hγbar_nd hs).norm_t
      (isRightHandedFrame3_frenetWithin hγ hs).norm_n
      (by rw [curveTangentWithin_def, hd1 s hs, smul_smul]))
  have hstep : ∀ s ∈ I, (curveTangentWithin γ I s = principalNormalWithin γbar I s ∨
      curveTangentWithin γ I s = -principalNormalWithin γbar I s) ∧
      ‖derivWithin γbar I s‖ * frenetCurvatureWithin γbar I s = frenetCurvatureWithin γ I s ∧
      curveBinormalWithin γbar I s = curveBinormalWithin γ I s := fun s hs ↦ by
    rcases hTbar_const with h | h
    · have hf := tangent_principalNormal_frame_step hI hγ hunit hγbar_nd 1 (Or.inl rfl)
        (fun t ht ↦ by simpa using h t ht) hs (hτ s hs)
      exact ⟨Or.inr (by simp [hf.2.1]), hf.1, hf.2.2⟩
    · have hf := tangent_principalNormal_frame_step hI hγ hunit hγbar_nd (-1) (Or.inr rfl)
        (fun t ht ↦ by simpa using h t ht) hs (hτ s hs)
      exact ⟨Or.inl (by simp [hf.2.1]), hf.1, hf.2.2⟩
  refine ⟨hγbar_nd, fun s hs ↦ (hstep s hs).1, fun s hs ↦ ⟨?_,
    frenetTorsionWithin_eq_zero_of_binormal_eq hI hγ hunit hγbar_nd
      (fun t ht ↦ (hstep t ht).2.2) hτ hs⟩⟩
  have hκ_pos := frenetCurvatureWithin_pos hγ hs
  have hv_eq : ‖derivWithin γbar I s‖ = |-s + c| * frenetCurvatureWithin γ I s := by
    rw [hd1 s hs, norm_smul, (isRightHandedFrame3_frenetWithin hγ hs).norm_n, mul_one,
      Real.norm_eq_abs, abs_mul, abs_of_pos hκ_pos]
  have hmul := (hstep s hs).2.1; rw [hv_eq] at hmul
  exact (eq_div_iff (abs_ne_zero.mpr (hc s hs))).mpr
    (mul_right_cancel₀ hκ_pos.ne' (by linear_combination hmul))

private lemma tangent_principalNormal_forward {γbar : ℝ → ℝ³}
    (hγbar : IsNonDegenerateCurveOn I γbar)
    (hmate : AreRegularBertrandTypeMatesOn I .tangent .principalNormal γ γbar) :
    ∃ c : ℝ, (∀ s ∈ I, -s + c ≠ 0) ∧
      (∀ s ∈ I, γbar s = γ s + (-s + c) • curveTangentWithin γ I s) ∧
      (∀ s ∈ I, frenetCurvatureWithin γbar I s = 1 / |-s + c| ∧
        frenetTorsionWithin γbar I s = 0 ∧ frenetTorsionWithin γ I s = 0) := by
  obtain ⟨_, _, lam, hlam_cd, _, hγbar_eq, haxis⟩ := hmate
  have hγbar_eq' : ∀ s ∈ I, γbar s = γ s + lam s • curveTangentWithin γ I s :=
    fun s hs ↦ by simpa [frenetAxisVec_tangent] using hγbar_eq s hs
  have hperp : ∀ s ∈ I, ⟪curveTangentWithin γbar I s, curveTangentWithin γ I s⟫ = 0 :=
    fun s hs ↦ by
      have hfbar := isRightHandedFrame3_frenetWithin hγbar hs
      rcases haxis s hs with h | h <;>
        simp only [frenetAxisVec_tangent, frenetAxisVec_principalNormal] at h <;> rw [h]
      · exact hfbar.inner_t_n
      · rw [inner_neg_right, hfbar.inner_t_n, neg_zero]
  obtain ⟨hlam'_eq, hd_simp, hTbar_const⟩ :=
    tangent_mate_tbar_const hI hγ hunit hγbar hlam_cd hγbar_eq' hperp
  obtain ⟨t₀, ht₀⟩ := hI.nonempty
  have hadd_const : ∀ s ∈ I, lam s + s = lam t₀ + t₀ := fun s hs ↦ by
    refine eq_const_of_derivWithin_eq_zero hI (f := fun t ↦ lam t + t)
      (fun t ht ↦ (hlam_cd.differentiableOn (by simp) t ht).add (differentiableOn_id t ht))
      (fun u hu ↦ ?_) hs ht₀
    have hsum : HasDerivWithinAt (fun t ↦ lam t + t) (derivWithin lam I u + 1) I u :=
      (hasDerivWithinAt_of_contDiffOn hlam_cd hu).add (hasDerivWithinAt_id u I)
    rw [hsum.derivWithin (hI.uniqueDiffOn u hu), hlam'_eq u hu, neg_add_cancel]
  let c : ℝ := lam t₀ + t₀
  have hlam_eq : ∀ s ∈ I, lam s = -s + c := fun s hs ↦ by linarith [hadd_const s hs]
  have hc_ne : ∀ s ∈ I, -s + c ≠ 0 := fun s hs h0 ↦ by
    have hd0 := hd_simp s hs; rw [hlam_eq s hs, h0, zero_mul, zero_smul] at hd0
    exact hγbar.isRegularCurveWithin.2 s hs hd0
  have hNbar_B : ∀ s ∈ I, ⟪principalNormalWithin γbar I s, curveBinormalWithin γ I s⟫ = 0 :=
    fun s hs ↦ by
      have hf := isRightHandedFrame3_frenetWithin hγ hs
      rcases eq_neg_or_pos_of_pm (haxis s hs) with h | h <;>
        simp only [frenetAxisVec_tangent, frenetAxisVec_principalNormal] at h <;> rw [h]
      · exact hf.inner_t_b
      · rw [inner_neg_left, hf.inner_t_b, neg_zero]
  have hτ0 : ∀ s ∈ I, frenetTorsionWithin γ I s = 0 := fun s hs ↦ by
    have hf := isRightHandedFrame3_frenetWithin hγ hs
    have hstep : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → (∀ t ∈ I, curveTangentWithin γbar I t =
        ε • principalNormalWithin γ I t) → frenetTorsionWithin γ I s = 0 :=
      fun ε hε hTbar_eq ↦ by
        have hd_Tbar := eq_of_hasDerivWithinAt (hI.uniqueDiffOn s hs)
          (hasDerivWithinAt_curveTangentWithin hI hγbar hs)
          (((hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn
            hI hγ hunit hs).2.1.const_smul ε).congr hTbar_eq (hTbar_eq s hs))
        have hB := congrArg (fun v ↦ ⟪v, curveBinormalWithin γ I s⟫) hd_Tbar
        simp only [real_inner_smul_left, hNbar_B s hs, mul_zero, inner_add_left, hf.inner_t_b,
          hf.inner_b_b, mul_one] at hB
        rcases hε with rfl | rfl <;> linarith
    rcases hTbar_const with h | h
    · exact hstep 1 (Or.inl rfl) (fun t ht ↦ by simpa using h t ht)
    · exact hstep (-1) (Or.inr rfl) (fun t ht ↦ by simpa using h t ht)
  obtain ⟨hγbar₀, _, hcalc⟩ := involute_shift_calc hI hγ hunit hτ0 hc_ne
  have hγbar_ev : ∀ s ∈ I, γbar s = γ s + (-s + c) • curveTangentWithin γ I s :=
    fun s hs ↦ by simpa [hlam_eq s hs] using hγbar_eq' s hs
  refine ⟨c, hc_ne, hγbar_ev, fun s hs ↦ ?_⟩
  obtain ⟨hκ_eq, hτ_eq⟩ := frenetInvariants_congr hI hγbar hγbar₀ hγbar_ev hs
  rw [hκ_eq, hτ_eq]; exact ⟨(hcalc s hs).1, (hcalc s hs).2, hτ0 s hs⟩

/-- **Theorem**: A non-degenerate unit-speed curve `γ` on a
nontrivial interval `I` is a `(tangent, principalNormal)`-Bertrand type curve on `I` iff its
torsion vanishes identically on `I` and there exists `c : ℝ` with `-s + c ≠ 0` for all `s ∈ I`. -/
theorem isRegularBertrandTypeOn_tangent_principalNormal_iff :
    IsRegularBertrandTypeOn I .tangent .principalNormal γ ↔
      (∀ s ∈ I, frenetTorsionWithin γ I s = 0) ∧ ∃ c : ℝ, ∀ s ∈ I, -s + c ≠ 0 := by
  constructor
  · rintro ⟨γbar, _, hmate⟩
    obtain ⟨c, hc, _, hinv⟩ := tangent_principalNormal_forward hI hγ hunit hmate.2.1 hmate
    exact ⟨fun s hs ↦ (hinv s hs).2.2, c, hc⟩
  · rintro ⟨hτ, c, hc⟩
    let lam : ℝ → ℝ := fun s ↦ -s + c
    let γbar : ℝ → ℝ³ := fun s ↦ γ s + lam s • curveTangentWithin γ I s
    obtain ⟨hγbar_nd, haxis, _⟩ := involute_shift_calc hI hγ hunit hτ hc
    obtain ⟨t₀, ht₀⟩ := hI.nonempty
    refine ⟨γbar, ⟨t₀, ht₀, fun heq ↦ ?_⟩, hγ, hγbar_nd, lam,
      contDiffOn_id.neg.add contDiffOn_const, fun t ht ↦ subset_closure ⟨ht, hc t ht⟩,
      fun _ _ ↦ rfl, haxis⟩
    have h0 : lam t₀ • curveTangentWithin γ I t₀ = 0 := by
      simpa [γbar] using congrArg (fun v ↦ v - γ t₀) heq
    exact (smul_eq_zero.mp h0).elim (hc t₀ ht₀) (frenetAxisVec_ne_zero .tangent hγ ht₀)

/-- **Remark (involute curvature and torsion)**: for `(tangent, principalNormal)`-mates `γ` and
`γbar` on `I`, there exists `c : ℝ` with `-s + c ≠ 0` on `I`, `γbar s = γ s + (-s + c) • T s`,
`κbar s = 1 / |-s + c|`, and `τbar s = τ s = 0` for all `s ∈ I`. -/
theorem frenetCurvature_torsion_of_tangent_principalNormal_mates {γbar : ℝ → ℝ³}
    (hγbar : IsNonDegenerateCurveOn I γbar)
    (hmate : AreRegularBertrandTypeMatesOn I .tangent .principalNormal γ γbar) :
    ∃ c : ℝ, (∀ s ∈ I, -s + c ≠ 0) ∧
      (∀ s ∈ I, γbar s = γ s + (-s + c) • curveTangentWithin γ I s) ∧
      (∀ s ∈ I, frenetCurvatureWithin γbar I s = 1 / |-s + c| ∧
        frenetTorsionWithin γbar I s = 0 ∧ frenetTorsionWithin γ I s = 0) :=
  tangent_principalNormal_forward hI hγ hunit hγbar hmate

/-- **Proposition**: No non-degenerate unit-speed curve on a
nontrivial interval `I` is a `(tangent, binormal)`-Bertrand type curve on `I`. -/
theorem not_isRegularBertrandTypeOn_tangent_binormal :
    ¬ IsRegularBertrandTypeOn I .tangent .binormal γ := by
  rintro ⟨γbar, _, _, hγbar, lam, hlam_cd, _, hγbar_eq, haxis⟩
  have hperp : ∀ s ∈ I, ⟪curveTangentWithin γbar I s, curveTangentWithin γ I s⟫ = 0 :=
    fun s hs ↦ by
      have hfbar := isRightHandedFrame3_frenetWithin hγbar hs
      rcases haxis s hs with h | h <;>
        simp only [frenetAxisVec_tangent, frenetAxisVec_binormal] at h <;> rw [h]
      · exact hfbar.inner_t_b
      · rw [inner_neg_right, hfbar.inner_t_b, neg_zero]
  obtain ⟨_, _, hTbar_const⟩ := tangent_mate_tbar_const hI hγ hunit hγbar hlam_cd
    (fun s hs ↦ by simpa [frenetAxisVec_tangent] using hγbar_eq s hs) hperp
  obtain ⟨s, hs⟩ := hI.nonempty
  have hf := isRightHandedFrame3_frenetWithin hγ hs
  have hfbar := isRightHandedFrame3_frenetWithin hγbar hs
  have hNbar_T : ⟪principalNormalWithin γbar I s, curveTangentWithin γ I s⟫ = 0 := by
    rcases haxis s hs with h | h <;>
      simp only [frenetAxisVec_tangent, frenetAxisVec_binormal] at h <;> rw [h]
    · exact hfbar.inner_n_b
    · rw [inner_neg_right, hfbar.inner_n_b, neg_zero]
  have hcontra : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → (∀ t ∈ I, curveTangentWithin γbar I t =
      ε • principalNormalWithin γ I t) → False := fun ε hε hTbar_eq ↦ by
    have hd_Tbar := eq_of_hasDerivWithinAt (hI.uniqueDiffOn s hs)
      (hasDerivWithinAt_curveTangentWithin hI hγbar hs)
      (((hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn
        hI hγ hunit hs).2.1.const_smul ε).congr hTbar_eq (hTbar_eq s hs))
    have hT := congrArg (fun v ↦ ⟪v, curveTangentWithin γ I s⟫) hd_Tbar
    simp only [real_inner_smul_left, hNbar_T, mul_zero, inner_add_left, hf.inner_t_t,
      hf.inner_b_t, mul_one] at hT
    exact (frenetCurvatureWithin_pos hγ hs).ne' (by rcases hε with rfl | rfl <;> linarith)
  rcases hTbar_const with h | h
  · exact hcontra 1 (Or.inl rfl) (fun t ht ↦ by simpa using h t ht)
  · exact hcontra (-1) (Or.inr rfl) (fun t ht ↦ by simpa using h t ht)

private lemma evolute_shift_calc (hτ : ∀ s ∈ I, frenetTorsionWithin γ I s = 0)
    (hκ' : ∀ s ∈ I, derivWithin (frenetCurvatureWithin γ I) I s ≠ 0) :
    let γbar : ℝ → ℝ³ :=
      fun s ↦ γ s + (frenetCurvatureWithin γ I s)⁻¹ • principalNormalWithin γ I s
    IsNonDegenerateCurveOn I γbar ∧
      (∀ s ∈ I, derivWithin γbar I s =
        (-derivWithin (frenetCurvatureWithin γ I) I s / frenetCurvatureWithin γ I s ^ 2) •
          principalNormalWithin γ I s) ∧
      (∀ s ∈ I, frenetCurvatureWithin γbar I s =
        frenetCurvatureWithin γ I s ^ 3 / |derivWithin (frenetCurvatureWithin γ I) I s| ∧
        frenetTorsionWithin γbar I s = 0) := by
  intro γbar
  have hκ_cd := contDiffOn_frenetCurvatureWithin hI hγ
  have hlam_cd : ContDiffOn ℝ ∞ (fun s ↦ (frenetCurvatureWithin γ I s)⁻¹) I :=
    hκ_cd.inv fun s hs ↦ (frenetCurvatureWithin_pos hγ hs).ne'
  have hγbar_cd : ContDiffOn ℝ ∞ γbar I :=
    hγ.1.add (hlam_cd.smul (contDiffOn_principalNormalWithin hI hγ))
  have hd1 : ∀ s ∈ I, derivWithin γbar I s =
      (-derivWithin (frenetCurvatureWithin γ I) I s / frenetCurvatureWithin γ I s ^ 2) •
        principalNormalWithin γ I s := fun s hs ↦ by
    have hd := derivWithin_mate_shift hI hγ hunit hlam_cd (contDiffOn_principalNormalWithin hI hγ)
      (fun _ _ ↦ rfl) hs
    have hlam' : derivWithin (fun t ↦ (frenetCurvatureWithin γ I t)⁻¹) I s =
        -derivWithin (frenetCurvatureWithin γ I) I s / frenetCurvatureWithin γ I s ^ 2 :=
      ((hasDerivWithinAt_of_contDiffOn hκ_cd hs).inv
        (frenetCurvatureWithin_pos hγ hs).ne').derivWithin (hI.uniqueDiffOn s hs)
    rw [(frenet_serret_within_equations_of_isUnitSpeedOn hI hγ hunit hs).2.1, hτ s hs,
      zero_smul, add_zero, smul_smul, hlam'] at hd
    rw [hd]; simp only [mul_neg, inv_mul_cancel₀ (frenetCurvatureWithin_pos hγ hs).ne', neg_smul]
    module
  let g : ℝ → ℝ :=
    fun s ↦ -derivWithin (frenetCurvatureWithin γ I) I s / frenetCurvatureWithin γ I s ^ 2
  have hg_cd : ContDiffOn ℝ ∞ g I :=
    (hκ_cd.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)).neg.div (hκ_cd.pow 2)
      fun s hs ↦ pow_ne_zero 2 (frenetCurvatureWithin_pos hγ hs).ne'
  have hd2 : ∀ s ∈ I, derivWithin (derivWithin γbar I) I s =
      derivWithin g I s • principalNormalWithin γ I s +
        (derivWithin (frenetCurvatureWithin γ I) I s / frenetCurvatureWithin γ I s) •
          curveTangentWithin γ I s := fun s hs ↦ by
    have hN_d := (hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn hI hγ hunit hs).2.1
    rw [hτ s hs, zero_smul, add_zero] at hN_d
    rw [((hasDerivWithinAt_of_contDiffOn hg_cd hs).smul hN_d).congr hd1 (hd1 s hs) |>.derivWithin
      (hI.uniqueDiffOn s hs), add_comm]; congr 1
    dsimp only [g]; rw [smul_smul]; congr 1; field_simp [(frenetCurvatureWithin_pos hγ hs).ne']
  have hcross : ∀ s ∈ I, cross3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s) =
      (derivWithin (frenetCurvatureWithin γ I) I s ^ 2 / frenetCurvatureWithin γ I s ^ 3) •
        curveBinormalWithin γ I s := fun s hs ↦ by
    rw [hd1 s hs, hd2 s hs, cross3_add_right, cross3_smul_left, cross3_smul_right, cross3_self,
      smul_zero, smul_zero, zero_add, cross3_smul_left, cross3_smul_right,
      (isRightHandedFrame3_frenetWithin hγ hs).cross3_n_t, neg_div, neg_smul, smul_neg, smul_neg,
      neg_neg, smul_smul]; congr 1; field_simp [(frenetCurvatureWithin_pos hγ hs).ne']
  have hc_pos : ∀ s ∈ I, 0 < derivWithin (frenetCurvatureWithin γ I) I s ^ 2 /
      frenetCurvatureWithin γ I s ^ 3 := fun s hs ↦
    div_pos (sq_pos_of_ne_zero (hκ' s hs)) (pow_pos (frenetCurvatureWithin_pos hγ hs) 3)
  have hγbar_nd := isNonDegenerateCurveOn_of_cross3_eq_smul_binormal hγ hγbar_cd
    (fun s hs ↦ (hc_pos s hs).ne') hcross
  have hB_eq : ∀ s ∈ I, curveBinormalWithin γbar I s = curveBinormalWithin γ I s := fun s hs ↦ by
    rw [curveBinormalWithin_eq_cross3_deriv, hcross s hs, norm_smul,
      (isRightHandedFrame3_frenetWithin hγ hs).norm_b, mul_one, Real.norm_eq_abs,
      abs_of_pos (hc_pos s hs), smul_smul, inv_mul_cancel₀ (hc_pos s hs).ne', one_smul]
  refine ⟨hγbar_nd, hd1, fun s hs ↦ ⟨?_,
    frenetTorsionWithin_eq_zero_of_binormal_eq hI hγ hunit hγbar_nd hB_eq hτ hs⟩⟩
  have hκ_pos := frenetCurvatureWithin_pos hγ hs
  have hv_eq : ‖derivWithin γbar I s‖ =
      |derivWithin (frenetCurvatureWithin γ I) I s| / frenetCurvatureWithin γ I s ^ 2 := by
    rw [hd1 s hs, norm_smul, (isRightHandedFrame3_frenetWithin hγ hs).norm_n, mul_one,
      Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (sq_pos_of_ne_zero hκ_pos.ne')]
  rw [frenetCurvatureWithin_eq_norm_cross3_div, hcross s hs, norm_smul,
    (isRightHandedFrame3_frenetWithin hγ hs).norm_b, mul_one, Real.norm_eq_abs,
    abs_of_pos (hc_pos s hs), hv_eq, div_pow, div_div_div_eq,
    show (frenetCurvatureWithin γ I s ^ 2) ^ 3 = frenetCurvatureWithin γ I s ^ 6 by ring]
  field_simp [hκ_pos.ne', abs_ne_zero.mpr (hκ' s hs)]
  nlinarith [sq_abs (derivWithin (frenetCurvatureWithin γ I) I s)]

private lemma principalNormal_tangent_forward {γbar : ℝ → ℝ³}
    (hγbar : IsNonDegenerateCurveOn I γbar)
    (hmate : AreRegularBertrandTypeMatesOn I .principalNormal .tangent γ γbar) :
    (∀ s ∈ I, γbar s = γ s + (frenetCurvatureWithin γ I s)⁻¹ • principalNormalWithin γ I s) ∧
      (∀ s ∈ I, frenetTorsionWithin γ I s = 0 ∧
        derivWithin (frenetCurvatureWithin γ I) I s ≠ 0) ∧
      (∀ s ∈ I, frenetCurvatureWithin γbar I s =
        frenetCurvatureWithin γ I s ^ 3 / |derivWithin (frenetCurvatureWithin γ I) I s| ∧
        frenetTorsionWithin γbar I s = 0) := by
  obtain ⟨_, _, lam, hlam_cd, _, hγbar_eq, haxis⟩ := hmate
  have hγbar_eq' : ∀ s ∈ I, γbar s = γ s + lam s • principalNormalWithin γ I s :=
    fun s hs ↦ by simpa [frenetAxisVec_principalNormal] using hγbar_eq s hs
  have hd_eq : ∀ s ∈ I, derivWithin γbar I s =
      (1 - lam s * frenetCurvatureWithin γ I s) • curveTangentWithin γ I s +
        derivWithin lam I s • principalNormalWithin γ I s +
        (lam s * frenetTorsionWithin γ I s) • curveBinormalWithin γ I s := fun s hs ↦ by
    have hd := derivWithin_mate_shift hI hγ hunit hlam_cd
      (contDiffOn_principalNormalWithin hI hγ) hγbar_eq' hs
    rw [(frenet_serret_within_equations_of_isUnitSpeedOn hI hγ hunit hs).2.1] at hd; rw [hd]; module
  have hTbar_N : ∀ s ∈ I, ⟪curveTangentWithin γbar I s, curveTangentWithin γ I s⟫ = 0 ∧
      ⟪curveTangentWithin γbar I s, curveBinormalWithin γ I s⟫ = 0 := fun s hs ↦ by
    have hf := isRightHandedFrame3_frenetWithin hγ hs
    rcases eq_neg_or_pos_of_pm (haxis s hs) with h | h <;>
      simp only [frenetAxisVec_principalNormal, frenetAxisVec_tangent] at h <;> rw [h]
    · exact ⟨hf.inner_n_t, hf.inner_n_b⟩
    · simp only [inner_neg_left, hf.inner_n_t, hf.inner_n_b, neg_zero, and_self]
  have hlam_eq : ∀ s ∈ I, lam s = (frenetCurvatureWithin γ I s)⁻¹ := fun s hs ↦ by
    have hf := isRightHandedFrame3_frenetWithin hγ hs
    have hT0 := inner_derivWithin_eq_zero hγbar hs (hTbar_N s hs).1
    simp only [hd_eq s hs, inner_add_left, real_inner_smul_left, hf.inner_t_t, hf.inner_n_t,
      hf.inner_b_t, mul_one, mul_zero, add_zero] at hT0
    exact eq_inv_of_mul_eq_one_left (by linarith)
  have hτ0 : ∀ s ∈ I, frenetTorsionWithin γ I s = 0 := fun s hs ↦ by
    have hf := isRightHandedFrame3_frenetWithin hγ hs
    have hB0 := inner_derivWithin_eq_zero hγbar hs (hTbar_N s hs).2
    simp only [hd_eq s hs, inner_add_left, real_inner_smul_left, hf.inner_t_b, hf.inner_n_b,
      hf.inner_b_b, mul_zero, mul_one, zero_add] at hB0
    exact (mul_eq_zero.mp hB0).resolve_left
      (by rw [hlam_eq s hs]; exact inv_ne_zero (frenetCurvatureWithin_pos hγ hs).ne')
  have hγbar_ev : ∀ s ∈ I,
      γbar s = γ s + (frenetCurvatureWithin γ I s)⁻¹ • principalNormalWithin γ I s :=
    fun s hs ↦ by simpa [hlam_eq s hs] using hγbar_eq' s hs
  have hκ' : ∀ s ∈ I, derivWithin (frenetCurvatureWithin γ I) I s ≠ 0 := fun s hs h0 ↦ by
    have hinv := (hasDerivWithinAt_of_contDiffOn (contDiffOn_frenetCurvatureWithin hI hγ) hs).inv
      (frenetCurvatureWithin_pos hγ hs).ne'
    have hlam' : derivWithin lam I s = 0 := by
      rw [(hinv.congr hlam_eq (hlam_eq s hs)).derivWithin (hI.uniqueDiffOn s hs), h0, neg_zero,
        zero_div]
    have hd0 := hd_eq s hs
    rw [hlam_eq s hs, inv_mul_cancel₀ (frenetCurvatureWithin_pos hγ hs).ne', sub_self, zero_smul,
      zero_add, hlam', zero_smul, zero_add, hτ0 s hs, mul_zero, zero_smul] at hd0
    exact hγbar.isRegularCurveWithin.2 s hs hd0
  obtain ⟨hγbar₀, _, hcalc⟩ := evolute_shift_calc hI hγ hunit hτ0 hκ'
  refine ⟨hγbar_ev, fun s hs ↦ ⟨hτ0 s hs, hκ' s hs⟩, fun s hs ↦ ?_⟩
  obtain ⟨hκ_eq, hτ_eq⟩ := frenetInvariants_congr hI hγbar hγbar₀ hγbar_ev hs
  rw [hκ_eq, hτ_eq]; exact hcalc s hs

/-- **Theorem**: A non-degenerate unit-speed curve `γ` on a
nontrivial interval `I` is a `(principalNormal, tangent)`-Bertrand type curve on `I` iff its
torsion vanishes identically and the derivative of its curvature is nonzero everywhere on `I`. -/
theorem isRegularBertrandTypeOn_principalNormal_tangent_iff :
    IsRegularBertrandTypeOn I .principalNormal .tangent γ ↔
      ∀ s ∈ I, frenetTorsionWithin γ I s = 0 ∧ derivWithin (frenetCurvatureWithin γ I) I s ≠ 0 := by
  constructor
  · rintro ⟨γbar, _, hmate⟩
    exact (principalNormal_tangent_forward hI hγ hunit hmate.2.1 hmate).2.1
  · intro hcond
    let lam : ℝ → ℝ := fun s ↦ (frenetCurvatureWithin γ I s)⁻¹
    let γbar : ℝ → ℝ³ := fun s ↦ γ s + lam s • principalNormalWithin γ I s
    obtain ⟨hγbar_nd, hd1, _⟩ :=
      evolute_shift_calc hI hγ hunit (fun s hs ↦ (hcond s hs).1) (fun s hs ↦ (hcond s hs).2)
    have hlam_cd : ContDiffOn ℝ ∞ lam I :=
      (contDiffOn_frenetCurvatureWithin hI hγ).inv fun s hs ↦ (frenetCurvatureWithin_pos hγ hs).ne'
    have haxis : ∀ s ∈ I, principalNormalWithin γ I s = curveTangentWithin γbar I s ∨
        principalNormalWithin γ I s = -curveTangentWithin γbar I s := fun s hs ↦
      eq_neg_or_pos_of_pm (unit_vec_eq_pm_of_eq_smul (isRightHandedFrame3_frenetWithin
        hγbar_nd hs).norm_t (isRightHandedFrame3_frenetWithin hγ hs).norm_n
        (by rw [curveTangentWithin_def, hd1 s hs, smul_smul]))
    obtain ⟨t₀, ht₀⟩ := hI.nonempty
    refine ⟨γbar, ⟨t₀, ht₀, fun heq ↦ ?_⟩, hγ, hγbar_nd, lam, hlam_cd,
      fun t ht ↦ subset_closure ⟨ht, inv_ne_zero (frenetCurvatureWithin_pos hγ ht).ne'⟩,
      fun _ _ ↦ rfl, haxis⟩
    have h0 : lam t₀ • principalNormalWithin γ I t₀ = 0 := by
      simpa [γbar] using congrArg (fun v ↦ v - γ t₀) heq
    exact (smul_eq_zero.mp h0).elim (inv_ne_zero (frenetCurvatureWithin_pos hγ ht₀).ne')
      (frenetAxisVec_ne_zero .principalNormal hγ ht₀)

/-- **Remark (evolute curvature and torsion)**: for `(principalNormal, tangent)`-mates `γ` and
`γbar` on `I`, `γbar s = γ s + κ(s)⁻¹ • N(s)`, `κbar(s) = κ(s) ^ 3 / |κ'(s)|`, and
`τbar(s) = τ(s) = 0` for all `s ∈ I`. -/
theorem frenetCurvature_torsion_of_principalNormal_tangent_mates {γbar : ℝ → ℝ³}
    (hγbar : IsNonDegenerateCurveOn I γbar)
    (hmate : AreRegularBertrandTypeMatesOn I .principalNormal .tangent γ γbar) :
    ∀ s ∈ I, γbar s = γ s + (frenetCurvatureWithin γ I s)⁻¹ • principalNormalWithin γ I s ∧
      frenetCurvatureWithin γbar I s =
        frenetCurvatureWithin γ I s ^ 3 / |derivWithin (frenetCurvatureWithin γ I) I s| ∧
      frenetTorsionWithin γbar I s = 0 ∧ frenetTorsionWithin γ I s = 0 := by
  have h := principalNormal_tangent_forward hI hγ hunit hγbar hmate
  exact fun s hs ↦ ⟨h.1 s hs, (h.2.2 s hs).1, (h.2.2 s hs).2, (h.2.1 s hs).1⟩

/-- **Proposition**: No non-degenerate unit-speed curve on a
nontrivial interval `I` is a `(binormal, tangent)`-Bertrand type curve on `I`. -/
theorem not_isRegularBertrandTypeOn_binormal_tangent :
    ¬ IsRegularBertrandTypeOn I .binormal .tangent γ := by
  rintro ⟨γbar, _, _, hγbar, lam, hlam_cd, _, hγbar_eq, haxis⟩; obtain ⟨s, hs⟩ := hI.nonempty
  have hd := derivWithin_mate_shift hI hγ hunit hlam_cd (contDiffOn_curveBinormalWithin hI hγ)
    (fun t ht ↦ by simpa [frenetAxisVec_binormal] using hγbar_eq t ht) hs
  rw [(frenet_serret_within_equations_of_isUnitSpeedOn hI hγ hunit hs).2.2] at hd
  have hf := isRightHandedFrame3_frenetWithin hγ hs
  have hperp : ⟪curveTangentWithin γbar I s, curveTangentWithin γ I s⟫ = 0 := by
    rcases eq_neg_or_pos_of_pm (haxis s hs) with h | h <;>
      simp only [frenetAxisVec_binormal, frenetAxisVec_tangent] at h <;> rw [h]
    · exact hf.inner_b_t
    · rw [inner_neg_left, hf.inner_b_t, neg_zero]
  have hT0 := inner_derivWithin_eq_zero hγbar hs hperp
  simp only [hd, inner_add_left, real_inner_smul_left, hf.inner_t_t, hf.inner_b_t, hf.inner_n_t,
    mul_zero, add_zero] at hT0; linarith

private lemma denseNonzeroOn_of_principalNormal_shift {γbar : ℝ → ℝ³} {lam : ℝ → ℝ}
    (hγbar : IsNonDegenerateCurveOn I γbar) (hne : ∃ t ∈ I, γbar t ≠ γ t)
    (hlam_cd : ContDiffOn ℝ ∞ lam I)
    (hγbar_eq : ∀ t ∈ I, γbar t = γ t + lam t • principalNormalWithin γ I t)
    (hperp : ∀ t ∈ I, ⟪curveTangentWithin γbar I t, principalNormalWithin γ I t⟫ = 0) :
    DenseNonzeroOn I lam := by
  have hderiv : ∀ s ∈ I, derivWithin lam I s = 0 := fun s hs ↦ by
    have hd := derivWithin_mate_shift hI hγ hunit hlam_cd
      (contDiffOn_principalNormalWithin hI hγ) hγbar_eq hs
    rw [(frenet_serret_within_equations_of_isUnitSpeedOn hI hγ hunit hs).2.1] at hd
    have hf := isRightHandedFrame3_frenetWithin hγ hs
    have hN0 := inner_derivWithin_eq_zero hγbar hs (hperp s hs)
    simp only [hd, inner_add_left, real_inner_smul_left, hf.inner_t_n, hf.inner_n_n,
      hf.inner_b_n, mul_zero, mul_one, zero_add, add_zero] at hN0
    exact hN0
  obtain ⟨t₀, ht₀, hne₀⟩ := hne
  have hconst : ∀ s ∈ I, lam s = lam t₀ := fun s hs ↦
    eq_const_of_derivWithin_eq_zero hI (hlam_cd.differentiableOn (by simp)) hderiv hs ht₀
  have hlam₀ : lam t₀ ≠ 0 := fun h0 ↦ hne₀ (by simp [hγbar_eq t₀ ht₀, h0])
  exact fun t ht ↦ subset_closure ⟨ht, fun h0 ↦ hlam₀ ((hconst t ht).symm.trans h0)⟩

end Characterizations

section Bridges

variable {I : Set ℝ} (hI : IsNontrivialInterval I) {γ : ℝ → ℝ³} (hunit : IsUnitSpeedOn I γ)
include hI hunit

/-- **Bridge**: A non-degenerate
unit-speed curve `γ` on a nontrivial interval `I` is a
`(principalNormal, principalNormal)`-Bertrand type curve on `I` iff it is a classical
Bertrand curve on `I`. -/
theorem isRegularBertrandTypeOn_principalNormal_principalNormal_iff_isBertrandCurveOn :
    IsRegularBertrandTypeOn I .principalNormal .principalNormal γ ↔ IsBertrandCurveOn I γ := by
  constructor
  · rintro ⟨γbar, hne, hγ, hγbar, lam, hlam_cd, _, hγbar_eq, haxis⟩
    refine ⟨γbar, hne, hγ, hγbar, lam, hlam_cd, ?_, ?_⟩
    · intro t ht; simpa only [frenetAxisVec_principalNormal] using hγbar_eq t ht
    · intro t ht; simpa only [frenetAxisVec_principalNormal] using haxis t ht
  · rintro ⟨γbar, hne, hγ, hγbar, lam, hlam_cd, hγbar_eq, haxis⟩
    have hperp : ∀ t ∈ I, ⟪curveTangentWithin γbar I t, principalNormalWithin γ I t⟫ = 0 :=
      fun t ht ↦ by
        have hfbar := isRightHandedFrame3_frenetWithin hγbar ht
        rcases haxis t ht with h | h <;> rw [h]
        · exact hfbar.inner_t_n
        · rw [inner_neg_right, hfbar.inner_t_n, neg_zero]
    refine ⟨γbar, hne, hγ, hγbar, lam, hlam_cd,
      denseNonzeroOn_of_principalNormal_shift hI hγ hunit hγbar hne hlam_cd hγbar_eq hperp,
      ?_, ?_⟩
    · intro t ht; simpa only [frenetAxisVec_principalNormal] using hγbar_eq t ht
    · intro t ht; simpa only [frenetAxisVec_principalNormal] using haxis t ht

/-- **Bridge**: A non-degenerate
unit-speed curve `γ` on a nontrivial interval `I` is a
`(principalNormal, binormal)`-Bertrand type curve on `I` iff it is a classical
Mannheim curve on `I`. -/
theorem isRegularBertrandTypeOn_principalNormal_binormal_iff_isMannheimCurveOn :
    IsRegularBertrandTypeOn I .principalNormal .binormal γ ↔ IsMannheimCurveOn I γ := by
  constructor
  · rintro ⟨γbar, hne, hγ, hγbar, lam, hlam_cd, _, hγbar_eq, haxis⟩
    refine ⟨γbar, hne, hγ, hγbar, lam, hlam_cd, ?_, ?_⟩
    · intro t ht; simpa only [frenetAxisVec_principalNormal] using hγbar_eq t ht
    · intro t ht
      simpa only [frenetAxisVec_principalNormal, frenetAxisVec_binormal] using haxis t ht
  · rintro ⟨γbar, hne, hγ, hγbar, lam, hlam_cd, hγbar_eq, haxis⟩
    have hperp : ∀ t ∈ I, ⟪curveTangentWithin γbar I t, principalNormalWithin γ I t⟫ = 0 :=
      fun t ht ↦ by
        have hfbar := isRightHandedFrame3_frenetWithin hγbar ht
        rcases haxis t ht with h | h <;> rw [h]
        · exact hfbar.inner_t_b
        · rw [inner_neg_right, hfbar.inner_t_b, neg_zero]
    refine ⟨γbar, hne, hγ, hγbar, lam, hlam_cd,
      denseNonzeroOn_of_principalNormal_shift hI hγ hunit hγbar hne hlam_cd hγbar_eq hperp,
      ?_, ?_⟩
    · intro t ht; simpa only [frenetAxisVec_principalNormal] using hγbar_eq t ht
    · intro t ht
      simpa only [frenetAxisVec_principalNormal, frenetAxisVec_binormal] using haxis t ht

end Bridges

/-! ### 3. Circle and Logarithmic-Spiral Witnesses -/

section Witnesses

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> assumption

private lemma norm_sq_toLp_vec3 (a₀ a₁ a₂ : ℝ) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    ofLp_toLp, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]; ring

private lemma isNonDegenerateCurveOn_Ioo {a b : ℝ} {γ : ℝ → ℝ³}
    (hγ : IsNonDegenerateCurveOn univ γ) : IsNonDegenerateCurveOn (Ioo a b) γ := by
  refine ⟨hγ.1.mono (subset_univ _), fun s hs ↦ ?_⟩
  have hev : derivWithin γ (Ioo a b) =ᶠ[𝓝 s] derivWithin γ univ :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦ by
      rw [derivWithin_of_isOpen isOpen_Ioo ht, derivWithin_univ]
  rw [derivWithin_of_isOpen isOpen_Ioo hs, ← derivWithin_univ (f := γ),
    derivWithin_of_isOpen isOpen_Ioo hs, hev.deriv_eq, ← derivWithin_univ (f := derivWithin γ univ)]
  exact hγ.2 s (mem_univ s)

private lemma isUnitSpeedOn_circle_Ioo_zero_pi :
    IsUnitSpeedOn (Ioo 0 Real.pi) (circularHelix 1 0) := fun s hs ↦ by
  have hd : HasDerivAt (circularHelix 1 0) (toLp 2 ![-Real.sin s, Real.cos s, 0]) s := by
    rw [show circularHelix 1 0 = fun t ↦ (toLp 2 ![Real.cos t, Real.sin t, (0 : ℝ)] : ℝ³) from
      funext fun t ↦ by ext i; fin_cases i <;> simp [circularHelix_def]]
    exact hasDerivAt_vec3 (Real.hasDerivAt_cos s) (Real.hasDerivAt_sin s) (hasDerivAt_const s 0)
  rw [derivWithin_of_isOpen isOpen_Ioo hs, hd.deriv]; refine (sq_eq_sq₀ (norm_nonneg _)
    zero_le_one).mp ?_
  rw [norm_sq_toLp_vec3, one_pow]; linear_combination Real.sin_sq_add_cos_sq s

/-- Positive witness: `circularHelix 1 0` on `(0, π)` is `(tangent, principalNormal)`-Bertrand type.
-/
theorem isRegularBertrandTypeOn_tangent_principalNormal_circle :
    IsRegularBertrandTypeOn (Ioo 0 Real.pi) .tangent .principalNormal (circularHelix 1 0) := by
  have hI := isNontrivialInterval_Ioo Real.pi_pos
  have hγ := isNonDegenerateCurveOn_Ioo (a := 0) (b := Real.pi)
    (isNonDegenerateCurveOn_circularHelix zero_lt_one 0)
  rw [isRegularBertrandTypeOn_tangent_principalNormal_iff hI hγ isUnitSpeedOn_circle_Ioo_zero_pi]
  refine ⟨fun s hs ↦ ?_, -1, fun s hs ↦ by linarith [hs.1]⟩
  rw [frenetTorsionWithin_eq_frenetTorsion_of_isOpen (circularHelix 1 0) isOpen_Ioo hs,
    frenetTorsion_circularHelix zero_lt_one, zero_div]

/-- Negative witness: `circularHelix 1 0` on `(0, π)` has constant curvature `1`, so it is not
`(principalNormal, tangent)`-Bertrand type. -/
theorem not_isRegularBertrandTypeOn_principalNormal_tangent_circle :
    ¬ IsRegularBertrandTypeOn (Ioo 0 Real.pi) .principalNormal .tangent (circularHelix 1 0) := by
  have hI := isNontrivialInterval_Ioo Real.pi_pos
  have hγ := isNonDegenerateCurveOn_Ioo (a := 0) (b := Real.pi)
    (isNonDegenerateCurveOn_circularHelix zero_lt_one 0)
  rw [isRegularBertrandTypeOn_principalNormal_tangent_iff hI hγ isUnitSpeedOn_circle_Ioo_zero_pi]
  intro h; have hs0 : (Real.pi / 2) ∈ Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hκ_const : EqOn (frenetCurvatureWithin (circularHelix 1 0) (Ioo 0 Real.pi))
      (fun _ ↦ 1) (Ioo 0 Real.pi) := fun s hs ↦ by
    rw [frenetCurvatureWithin_eq_frenetCurvature_of_isOpen (circularHelix 1 0) isOpen_Ioo hs,
      frenetCurvature_circularHelix zero_lt_one]; norm_num
  have hd0 : derivWithin (frenetCurvatureWithin (circularHelix 1 0) (Ioo 0 Real.pi))
      (Ioo 0 Real.pi) (Real.pi / 2) = 0 := by
    rw [derivWithin_congr hκ_const (hκ_const hs0), (hasDerivWithinAt_const (Real.pi / 2)
      (Ioo 0 Real.pi) (1 : ℝ)).derivWithin (hI.uniqueDiffOn _ hs0)]
  exact (h (Real.pi / 2) hs0).2 hd0

/-- Unit-speed planar logarithmic spiral on `(1, 2)`. -/
def unitSpeedLogSpiral (s : ℝ) : ℝ³ :=
  toLp 2 ![s / √2 * Real.cos (Real.log s), s / √2 * Real.sin (Real.log s), 0]
/-- Definitional unfolding of `Papers.arxiv_2403_19138.unitSpeedLogSpiral`. -/
lemma unitSpeedLogSpiral_def (s : ℝ) : unitSpeedLogSpiral s =
    toLp 2 ![s / √2 * Real.cos (Real.log s), s / √2 * Real.sin (Real.log s), 0] := by rfl
private lemma hasDerivAt_unitSpeedLogSpiral {s : ℝ} (hs : s ∈ Ioo 1 2) :
    HasDerivAt unitSpeedLogSpiral
      (toLp 2 ![(Real.cos (Real.log s) - Real.sin (Real.log s)) / √2,
        (Real.sin (Real.log s) + Real.cos (Real.log s)) / √2, 0]) s := by
  have hs0 : s ≠ 0 := ne_of_gt (lt_trans zero_lt_one hs.1)
  have hcos := (Real.hasDerivAt_cos (Real.log s)).comp s (Real.hasDerivAt_log hs0)
  have hsin := (Real.hasDerivAt_sin (Real.log s)).comp s (Real.hasDerivAt_log hs0)
  have hlin := (hasDerivAt_id' s).div_const √2
  have hx : HasDerivAt (fun t ↦ t / √2 * Real.cos (Real.log t))
      ((Real.cos (Real.log s) - Real.sin (Real.log s)) / √2) s := by
    refine (hlin.mul hcos).congr_deriv ?_; dsimp [Function.comp_def]; field_simp [hs0]; ring
  have hy : HasDerivAt (fun t ↦ t / √2 * Real.sin (Real.log t))
      ((Real.sin (Real.log s) + Real.cos (Real.log s)) / √2) s := by
    refine (hlin.mul hsin).congr_deriv ?_; dsimp [Function.comp_def]; field_simp [hs0]
  rw [funext unitSpeedLogSpiral_def]; exact hasDerivAt_vec3 hx hy (hasDerivAt_const s 0)
private lemma hasDerivAt_deriv_unitSpeedLogSpiral {s : ℝ} (hs : s ∈ Ioo 1 2) :
    HasDerivAt (deriv unitSpeedLogSpiral)
      (toLp 2 ![-(Real.sin (Real.log s) + Real.cos (Real.log s)) / (√2 * s),
        (Real.cos (Real.log s) - Real.sin (Real.log s)) / (√2 * s), 0]) s := by
  have hs0 : s ≠ 0 := ne_of_gt (lt_trans zero_lt_one hs.1)
  have hcos := (Real.hasDerivAt_cos (Real.log s)).comp s (Real.hasDerivAt_log hs0)
  have hsin := (Real.hasDerivAt_sin (Real.log s)).comp s (Real.hasDerivAt_log hs0)
  have hx : HasDerivAt (fun t ↦ (Real.cos (Real.log t) - Real.sin (Real.log t)) / √2)
      (-(Real.sin (Real.log s) + Real.cos (Real.log s)) / (√2 * s)) s := by
    refine ((hcos.sub hsin).div_const √2).congr_deriv ?_; field_simp [hs0]; ring
  have hy : HasDerivAt (fun t ↦ (Real.sin (Real.log t) + Real.cos (Real.log t)) / √2)
      ((Real.cos (Real.log s) - Real.sin (Real.log s)) / (√2 * s)) s := by
    refine ((hsin.add hcos).div_const √2).congr_deriv ?_; field_simp [hs0]; ring
  exact (hasDerivAt_vec3 hx hy (hasDerivAt_const s 0)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦
      (hasDerivAt_unitSpeedLogSpiral ht).deriv)

/-- Positive witness for `(principalNormal, tangent)`: `unitSpeedLogSpiral` on `(1, 2)` is
non-degenerate, unit-speed, and `(principalNormal, tangent)`-Bertrand type. -/
theorem isRegularBertrandTypeOn_principalNormal_tangent_unitSpeedLogSpiral :
    IsNonDegenerateCurveOn (Ioo 1 2) unitSpeedLogSpiral ∧
      IsUnitSpeedOn (Ioo 1 2) unitSpeedLogSpiral ∧
      IsRegularBertrandTypeOn (Ioo 1 2) .principalNormal .tangent unitSpeedLogSpiral := by
  have hI := isNontrivialInterval_Ioo (by norm_num : (1 : ℝ) < 2)
  have hcd : ContDiffOn ℝ ∞ unitSpeedLogSpiral (Ioo 1 2) := by
    rw [funext unitSpeedLogSpiral_def]; refine contDiffOn_euclidean.mpr fun i ↦ ?_
    have hlog := (Real.contDiffOn_log (n := ∞)).mono fun s (hs : s ∈ Ioo 1 2) ↦
      ne_of_gt (lt_trans zero_lt_one hs.1)
    fin_cases i
    · exact (contDiffOn_id.div_const √2).mul (Real.contDiff_cos.comp_contDiffOn hlog)
    · exact (contDiffOn_id.div_const √2).mul (Real.contDiff_sin.comp_contDiffOn hlog)
    · exact contDiffOn_const
  have hd1 : ∀ s ∈ Ioo 1 2, derivWithin unitSpeedLogSpiral (Ioo 1 2) s =
      toLp 2 ![(Real.cos (Real.log s) - Real.sin (Real.log s)) / √2,
        (Real.sin (Real.log s) + Real.cos (Real.log s)) / √2, 0] := fun s hs ↦ by
    rw [derivWithin_of_isOpen isOpen_Ioo hs, (hasDerivAt_unitSpeedLogSpiral hs).deriv]
  have hd2 : ∀ s ∈ Ioo 1 2, derivWithin (derivWithin unitSpeedLogSpiral (Ioo 1 2)) (Ioo 1 2) s =
      toLp 2 ![-(Real.sin (Real.log s) + Real.cos (Real.log s)) / (√2 * s),
        (Real.cos (Real.log s) - Real.sin (Real.log s)) / (√2 * s), 0] := fun s hs ↦ by
    have hev : derivWithin unitSpeedLogSpiral (Ioo 1 2) =ᶠ[𝓝 s] deriv unitSpeedLogSpiral :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦ derivWithin_of_isOpen
        isOpen_Ioo ht
    rw [derivWithin_of_isOpen isOpen_Ioo hs, hev.deriv_eq, (hasDerivAt_deriv_unitSpeedLogSpiral
      hs).deriv]
  have hcross : ∀ s ∈ Ioo 1 2, cross3 (derivWithin unitSpeedLogSpiral (Ioo 1 2) s)
      (derivWithin (derivWithin unitSpeedLogSpiral (Ioo 1 2)) (Ioo 1 2) s) =
      toLp 2 ![0, 0, s⁻¹] := fun s hs ↦ by
    have hs0 : s ≠ 0 := ne_of_gt (lt_trans zero_lt_one hs.1); rw [hd1 s hs, hd2 s hs]
    ext i; fin_cases i
    · simp [cross3_apply_zero]
    · simp [cross3_apply_one]
    · simp only [Fin.reduceFinMk, Fin.isValue, cross3_apply_two, Matrix.cons_val]
      field_simp [hs0, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
      rw [Real.sq_sqrt (by norm_num)]; linear_combination 2 * Real.cos_sq_add_sin_sq (Real.log s)
  have hunit : IsUnitSpeedOn (Ioo 1 2) unitSpeedLogSpiral := fun s hs ↦ by
    rw [hd1 s hs]; refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_sq_toLp_vec3, one_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num)]
    linear_combination Real.cos_sq_add_sin_sq (Real.log s)
  have hnd : IsNonDegenerateCurveOn (Ioo 1 2) unitSpeedLogSpiral := ⟨hcd, fun s hs h0 ↦ by
    rw [hcross s hs] at h0; have h2 := congrArg (fun v : ℝ³ ↦ v.ofLp 2) h0
    simp only [Matrix.cons_val, PiLp.zero_apply] at h2
    exact inv_ne_zero (ne_of_gt (lt_trans zero_lt_one hs.1)) h2⟩
  refine ⟨hnd, hunit, ?_⟩; rw [isRegularBertrandTypeOn_principalNormal_tangent_iff hI hnd hunit]
  have hnorm_cross : ∀ s ∈ Ioo 1 2, ‖(toLp 2 ![0, 0, s⁻¹] : ℝ³)‖ = s⁻¹ := fun s hs ↦
    (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr (lt_trans zero_lt_one hs.1).le)).mp
      (by rw [norm_sq_toLp_vec3]; ring)
  have hB : ∀ s ∈ Ioo 1 2, curveBinormalWithin unitSpeedLogSpiral (Ioo 1 2) s =
      toLp 2 ![0, 0, (1 : ℝ)] := fun s hs ↦ by
    rw [curveBinormalWithin_eq_cross3_deriv, hcross s hs, hnorm_cross s hs]
    ext i; fin_cases i <;> simp [inv_inv, (lt_trans zero_lt_one hs.1).ne']
  have hκ_eq : EqOn (frenetCurvatureWithin unitSpeedLogSpiral (Ioo 1 2)) (fun s ↦ s⁻¹)
      (Ioo 1 2) := fun s hs ↦ by rw [frenetCurvatureWithin_eq_norm_cross3_div, hcross s hs,
        hnorm_cross s hs, hunit s hs, one_pow, div_one]
  intro s hs; have hs_pos : 0 < s := lt_trans zero_lt_one hs.1
  refine ⟨?_, ?_⟩
  · have hB' : derivWithin (curveBinormalWithin unitSpeedLogSpiral (Ioo 1 2)) (Ioo 1 2) s = 0 := by
      rw [derivWithin_congr hB (hB s hs), (hasDerivWithinAt_const s (Ioo 1 2)
        (toLp 2 ![0, 0, (1 : ℝ)] : ℝ³)).derivWithin (hI.uniqueDiffOn s hs)]
    rw [frenetTorsionWithin_def, hB', inner_zero_left, mul_zero]
  · rw [((((hasDerivAt_id' s).inv hs_pos.ne').hasDerivWithinAt (s := Ioo 1 2)).congr hκ_eq
      (hκ_eq hs)).derivWithin (hI.uniqueDiffOn s hs)]
    exact div_ne_zero (by norm_num) (pow_ne_zero 2 hs_pos.ne')


end Witnesses

end Papers.arxiv_2403_19138
