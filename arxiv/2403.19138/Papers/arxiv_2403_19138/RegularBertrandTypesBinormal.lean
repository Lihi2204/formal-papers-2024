module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nozomi Nakatsuyama, Masatomo Takahashi, "Bertrand types of regular curves and Bertrand framed
curves in the Euclidean 3-space", arXiv:2403.19138 (v2), https://arxiv.org/abs/2403.19138v2.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2403_19138.Defs

import PaperLib.Geometry.DifferentialGeometry.FramedCurve.Rigidity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Binormal Bertrand Types of Non-Degenerate Space Curves

Formalization of the binormal $(\mathbf{b}, \overline{\mathbf{n}})$- and
$(\mathbf{b}, \overline{\mathbf{b}})$-Bertrand types in Section 3 of Nakatsuyama and Takahashi
(`arXiv:2403.19138v2`) under standard Lean axioms: characterization of
$(\mathbf{b}, \overline{\mathbf{n}})$-Bertrand type curves via
$A\tau'(s) = \kappa(s)(A^2\tau(s)^2 + 1)$ with $\tau(s) \neq 0$, curvature and torsion formulas
for $(\mathbf{b}, \overline{\mathbf{n}})$-mates, characterization of
$(\mathbf{b}, \overline{\mathbf{b}})$-Bertrand type curves via $\tau(s) = 0$ (parallel
translations), and positive and negative witnesses.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2403_19138`:
- `isRegularBertrandTypeOn_binormal_principalNormal_iff`,
  `frenetCurvature_torsion_of_binormal_principalNormal_mates`
- `isRegularBertrandTypeOn_binormal_binormal_iff`,
  `frenetCurvature_torsion_of_binormal_binormal_mates`
- `exists_unitSpeed_isRegularBertrandTypeOn_binormal_principalNormal`,
  `isRegularBertrandTypeOn_binormal_binormal_circle`, `unitSpeedCircularHelix`,
  `not_isRegularBertrandTypeOn_binormal_binormal_unitSpeedCircularHelix`,
  `not_isRegularBertrandTypeOn_binormal_principalNormal_unitSpeedCircularHelix`

## Source correspondence

Corresponds to `main.tex`, Section 3 (`arXiv:2403.19138v2`):
- `\label{bn-Bertrand-type}` + unlabelled Proposition (`main.tex`, lines 1194–1199):
  `isRegularBertrandTypeOn_binormal_principalNormal_iff`,
  `frenetCurvature_torsion_of_binormal_principalNormal_mates`
- `\label{bb-Bertrand-type}` + Remark (`main.tex`, lines 1314–1317):
  `isRegularBertrandTypeOn_binormal_binormal_iff`,
  `frenetCurvature_torsion_of_binormal_binormal_mates`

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

private lemma derivWithin_binormal_mate_const {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ γbar : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) (hunit : IsUnitSpeedOn I γ)
    (hγbar : IsNonDegenerateCurveOn I γbar) {lam : ℝ → ℝ} (hlam_cd : ContDiffOn ℝ ∞ lam I)
    (hlam_dnz : DenseNonzeroOn I lam) (hγbar_eq : ∀ s ∈ I, γbar s = γ s + lam s •
      curveBinormalWithin γ I s) (hperp : ∀ s ∈ I, ⟪curveTangentWithin γbar I s,
        curveBinormalWithin γ I s⟫ = 0) :
    ∃ A : ℝ, A ≠ 0 ∧ (∀ s ∈ I, lam s = A) ∧ ∀ s ∈ I, derivWithin γbar I s =
      curveTangentWithin γ I s - (A * frenetTorsionWithin γ I s) • principalNormalWithin γ I s := by
  have hB_cd := contDiffOn_curveBinormalWithin hI hγ
  have hlam' : ∀ s ∈ I, derivWithin lam I s = 0 := fun s hs ↦ by
    have hd := derivWithin_mate_shift hI hγ hunit hlam_cd hB_cd hγbar_eq hs
    rw [(frenet_serret_within_equations_of_isUnitSpeedOn hI hγ hunit hs).2.2] at hd
    have hB := inner_derivWithin_eq_zero hγbar hs (hperp s hs)
    have hf := isRightHandedFrame3_frenetWithin hγ hs
    simp only [hd, inner_add_left, real_inner_smul_left, hf.inner_t_b, hf.inner_b_b,
      hf.inner_n_b] at hB; linarith
  obtain ⟨A, hA, hlam_eq⟩ := const_nonzero_of_derivWithin_eq_zero hI hlam_cd hlam_dnz hlam'
  refine ⟨A, hA, hlam_eq, fun s hs ↦ ?_⟩
  have hd := derivWithin_mate_shift hI hγ hunit hlam_cd hB_cd hγbar_eq hs
  rw [(frenet_serret_within_equations_of_isUnitSpeedOn hI hγ hunit hs).2.2,
    hlam' s hs, hlam_eq s hs] at hd; rw [hd]; module


end SharedHelpers

/-! ### 2. Binormal Bertrand-Type Characterizations and Mate Invariants -/

section Characterizations

variable {I : Set ℝ} (hI : IsNontrivialInterval I)
  {γ : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) (hunit : IsUnitSpeedOn I γ)
include hI hγ hunit


private lemma binormal_shift_deriv1_deriv2 {A : ℝ} {γbar : ℝ → ℝ³}
    (hγbar_eq : ∀ s ∈ I, γbar s = γ s + A • curveBinormalWithin γ I s) :
    (∀ s ∈ I, derivWithin γbar I s =
      curveTangentWithin γ I s - (A * frenetTorsionWithin γ I s) • principalNormalWithin γ I s) ∧
    (∀ s ∈ I, ‖derivWithin γbar I s‖ ^ 2 = 1 + A ^ 2 * frenetTorsionWithin γ I s ^ 2) ∧
    (∀ s ∈ I, derivWithin (derivWithin γbar I) I s =
      (A * frenetCurvatureWithin γ I s * frenetTorsionWithin γ I s) • curveTangentWithin γ I s +
        (frenetCurvatureWithin γ I s - A * derivWithin (frenetTorsionWithin γ I) I s) •
          principalNormalWithin γ I s -
        (A * frenetTorsionWithin γ I s ^ 2) • curveBinormalWithin γ I s) := by
  have hd1 : ∀ s ∈ I, derivWithin γbar I s = curveTangentWithin γ I s -
      (A * frenetTorsionWithin γ I s) • principalNormalWithin γ I s := fun s hs ↦ by
    have hd := derivWithin_mate_shift hI hγ hunit contDiffOn_const
      (contDiffOn_curveBinormalWithin hI hγ) hγbar_eq hs
    rw [(frenet_serret_within_equations_of_isUnitSpeedOn hI hγ hunit hs).2.2,
      (hasDerivWithinAt_const s I A).derivWithin (hI.uniqueDiffOn s hs)] at hd; rw [hd]; module
  have hnorm : ∀ s ∈ I, ‖derivWithin γbar I s‖ ^ 2 =
      1 + A ^ 2 * frenetTorsionWithin γ I s ^ 2 := fun s hs ↦ by
    have hf := isRightHandedFrame3_frenetWithin hγ hs
    simp only [← real_inner_self_eq_norm_sq, hd1 s hs, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hf.inner_t_t, hf.inner_t_n, hf.inner_n_t,
      hf.inner_n_n]; ring
  have hd2 : ∀ s ∈ I, derivWithin (derivWithin γbar I) I s =
      (A * frenetCurvatureWithin γ I s * frenetTorsionWithin γ I s) • curveTangentWithin γ I s +
        (frenetCurvatureWithin γ I s - A * derivWithin (frenetTorsionWithin γ I) I s) •
          principalNormalWithin γ I s -
        (A * frenetTorsionWithin γ I s ^ 2) • curveBinormalWithin γ I s := fun s hs ↦ by
    have hfs := hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn hI hγ hunit hs
    have hτ_d := hasDerivWithinAt_of_contDiffOn (contDiffOn_frenetTorsionWithin hI hγ) hs
    rw [(hfs.1.sub ((hτ_d.const_mul A).smul hfs.2.1)).congr hd1 (hd1 s hs) |>.derivWithin
      (hI.uniqueDiffOn s hs)]; module
  exact ⟨hd1, hnorm, hd2⟩

private lemma binormal_principalNormal_cross {A : ℝ} (hA : A ≠ 0)
    (hτ : ∀ s ∈ I, frenetTorsionWithin γ I s ≠ 0)
    (hode : ∀ s ∈ I, A * derivWithin (frenetTorsionWithin γ I) I s =
      frenetCurvatureWithin γ I s * (A ^ 2 * frenetTorsionWithin γ I s ^ 2 + 1)) :
    let γbar : ℝ → ℝ³ := fun s ↦ γ s + A • curveBinormalWithin γ I s
    IsNonDegenerateCurveOn I γbar ∧
      (∀ s ∈ I, curveBinormalWithin γ I s = principalNormalWithin γbar I s ∨
        curveBinormalWithin γ I s = -principalNormalWithin γbar I s) ∧
      (∀ s ∈ I, derivWithin (derivWithin γbar I) I s =
        (A * frenetCurvatureWithin γ I s * frenetTorsionWithin γ I s) • curveTangentWithin γ I s -
          (A ^ 2 * frenetCurvatureWithin γ I s * frenetTorsionWithin γ I s ^ 2) •
            principalNormalWithin γ I s -
          (A * frenetTorsionWithin γ I s ^ 2) • curveBinormalWithin γ I s) ∧
      (∀ s ∈ I, cross3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s) =
        (A ^ 2 * frenetTorsionWithin γ I s ^ 3) • curveTangentWithin γ I s +
          (A * frenetTorsionWithin γ I s ^ 2) • principalNormalWithin γ I s) ∧
      (∀ s ∈ I, ‖cross3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s)‖ ^ 2 =
        A ^ 2 * frenetTorsionWithin γ I s ^ 4 * (1 + A ^ 2 * frenetTorsionWithin γ I s ^ 2)) ∧
      (∀ s ∈ I, frenetCurvatureWithin γbar I s =
        |A| * frenetTorsionWithin γ I s ^ 2 / (1 + A ^ 2 * frenetTorsionWithin γ I s ^ 2)) := by
  intro γbar
  have hγbar_cd : ContDiffOn ℝ ∞ γbar I :=
    hγ.1.add ((contDiffOn_curveBinormalWithin hI hγ).const_smul A)
  obtain ⟨hd1, hnorm1, hd2⟩ :=
    binormal_shift_deriv1_deriv2 hI hγ hunit (γbar := γbar) (fun _ _ ↦ rfl)
  have hd2_simp : ∀ s ∈ I, derivWithin (derivWithin γbar I) I s =
      (A * frenetCurvatureWithin γ I s * frenetTorsionWithin γ I s) • curveTangentWithin γ I s -
        (A ^ 2 * frenetCurvatureWithin γ I s * frenetTorsionWithin γ I s ^ 2) •
          principalNormalWithin γ I s -
        (A * frenetTorsionWithin γ I s ^ 2) • curveBinormalWithin γ I s := fun s hs ↦ by
    rw [hd2 s hs, hode s hs]
    have hc : frenetCurvatureWithin γ I s -
        frenetCurvatureWithin γ I s * (A ^ 2 * frenetTorsionWithin γ I s ^ 2 + 1) =
        -(A ^ 2 * frenetCurvatureWithin γ I s * frenetTorsionWithin γ I s ^ 2) := by ring
    rw [hc]; module
  have hcross : ∀ s ∈ I, cross3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s) =
      (A ^ 2 * frenetTorsionWithin γ I s ^ 3) • curveTangentWithin γ I s +
        (A * frenetTorsionWithin γ I s ^ 2) • principalNormalWithin γ I s := fun s hs ↦ by
    have hf := isRightHandedFrame3_frenetWithin hγ hs
    rw [hd1 s hs, hd2_simp s hs]
    simp only [cross3_sub_left, cross3_sub_right, cross3_smul_left, cross3_smul_right,
      cross3_self, smul_zero, hf.cross3_t_n, hf.cross3_t_b, hf.cross3_n_t, hf.cross3_n_b]; module
  have hcross_norm_sq : ∀ s ∈ I,
      ‖cross3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s)‖ ^ 2 =
        A ^ 2 * frenetTorsionWithin γ I s ^ 4 * (1 + A ^ 2 * frenetTorsionWithin γ I s ^ 2) :=
    fun s hs ↦ by
      have hf := isRightHandedFrame3_frenetWithin hγ hs
      simp only [← real_inner_self_eq_norm_sq, hcross s hs, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hf.inner_t_t, hf.inner_t_n, hf.inner_n_t,
        hf.inner_n_n]; ring
  have hγbar_nd : IsNonDegenerateCurveOn I γbar := by
    refine ⟨hγbar_cd, fun s hs h0 ↦ ?_⟩
    have hsq := hcross_norm_sq s hs; rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    have hτs := hτ s hs
    have h4 : 0 < frenetTorsionWithin γ I s ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; positivity
    have hpos : 0 < A ^ 2 * frenetTorsionWithin γ I s ^ 4 *
        (1 + A ^ 2 * frenetTorsionWithin γ I s ^ 2) := by positivity
    linarith
  have hcross_norm : ∀ s ∈ I,
      ‖cross3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s)‖ =
        |A| * frenetTorsionWithin γ I s ^ 2 * √(1 + A ^ 2 * frenetTorsionWithin γ I s ^ 2) :=
    fun s hs ↦ (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
      (by rw [hcross_norm_sq s hs, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]; ring)
  have hnorm_v : ∀ s ∈ I,
      ‖derivWithin γbar I s‖ = √(1 + A ^ 2 * frenetTorsionWithin γ I s ^ 2) := fun s hs ↦
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (by rw [hnorm1 s hs, Real.sq_sqrt (by positivity)])
  have haxis : ∀ s ∈ I, curveBinormalWithin γ I s = principalNormalWithin γbar I s ∨
      curveBinormalWithin γ I s = -principalNormalWithin γbar I s := fun s hs ↦ by
    have hf := isRightHandedFrame3_frenetWithin hγ hs
    have hNbar : principalNormalWithin γbar I s = (-A / |A|) • curveBinormalWithin γ I s := by
      rw [← (isRightHandedFrame3_frenetWithin hγbar_nd hs).cross3_b_t,
        curveBinormalWithin_eq_cross3_deriv, curveTangentWithin_def, hcross_norm s hs, hnorm_v s hs,
        hcross s hs, hd1 s hs, cross3_smul_left, cross3_smul_right]
      have hcr : cross3 ((A ^ 2 * frenetTorsionWithin γ I s ^ 3) • curveTangentWithin γ I s +
          (A * frenetTorsionWithin γ I s ^ 2) • principalNormalWithin γ I s)
          (curveTangentWithin γ I s - (A * frenetTorsionWithin γ I s) •
            principalNormalWithin γ I s) = (-A * frenetTorsionWithin γ I s ^ 2 *
            (1 + A ^ 2 * frenetTorsionWithin γ I s ^ 2)) • curveBinormalWithin γ I s := by
        simp only [cross3_add_left, cross3_sub_right, cross3_smul_left, cross3_smul_right,
          cross3_self, smul_zero, hf.cross3_t_n, hf.cross3_n_t]; module
      rw [hcr, smul_smul, smul_smul]; congr 1
      field_simp [abs_ne_zero.mpr hA, hτ s hs,
        (Real.sqrt_pos.mpr (by positivity : 0 < 1 + A ^ 2 * frenetTorsionWithin γ I s ^ 2)).ne']
      rw [Real.sq_sqrt (by positivity)]
    apply eq_neg_or_pos_of_pm; rcases lt_or_gt_of_ne hA with hlt | hgt
    · left; rw [hNbar, abs_of_neg hlt, neg_div_neg_eq, div_self hlt.ne, one_smul]
    · right; rw [hNbar, abs_of_pos hgt, neg_div, div_self hgt.ne', neg_one_smul]
  refine ⟨hγbar_nd, haxis, hd2_simp, hcross, hcross_norm_sq, fun s hs ↦ ?_⟩
  rw [frenetCurvatureWithin_eq_norm_cross3_div, hcross_norm s hs, hnorm_v s hs]
  rw [show √(1 + A ^ 2 * frenetTorsionWithin γ I s ^ 2) ^ 3 = (1 + A ^ 2 *
    frenetTorsionWithin γ I s ^ 2) * √(1 + A ^ 2 * frenetTorsionWithin γ I s ^ 2) by
      rw [pow_succ, Real.sq_sqrt (by positivity)]]
  field_simp [show 1 + A ^ 2 * frenetTorsionWithin γ I s ^ 2 ≠ 0 by positivity,
    (Real.sqrt_pos.mpr (by positivity : 0 < 1 + A ^ 2 * frenetTorsionWithin γ I s ^ 2)).ne']

private lemma binormal_principalNormal_torsion {A : ℝ} (hA : A ≠ 0)
    (hτ : ∀ s ∈ I, frenetTorsionWithin γ I s ≠ 0)
    (hode : ∀ s ∈ I, A * derivWithin (frenetTorsionWithin γ I) I s =
      frenetCurvatureWithin γ I s * (A ^ 2 * frenetTorsionWithin γ I s ^ 2 + 1)) :
    let γbar : ℝ → ℝ³ := fun s ↦ γ s + A • curveBinormalWithin γ I s
    ∀ s ∈ I, frenetTorsionWithin γbar I s =
      frenetTorsionWithin γ I s / (1 + A ^ 2 * frenetTorsionWithin γ I s ^ 2) := by
  intro γbar s hs
  obtain ⟨hγbar_nd, _, hd2_simp, hcross, hcross_norm_sq, _⟩ :=
    binormal_principalNormal_cross hI hγ hunit hA hτ hode
  have hκ_cd := contDiffOn_frenetCurvatureWithin hI hγ
  have hτ_cd := contDiffOn_frenetTorsionWithin hI hγ
  let cT : ℝ → ℝ := fun t ↦ A * frenetCurvatureWithin γ I t * frenetTorsionWithin γ I t
  let cN : ℝ → ℝ := fun t ↦ -A ^ 2 * (frenetCurvatureWithin γ I t * frenetTorsionWithin γ I t ^ 2)
  let cB : ℝ → ℝ := fun t ↦ -(A * frenetTorsionWithin γ I t ^ 2)
  have hcT_d : HasDerivWithinAt cT (A * (derivWithin (frenetCurvatureWithin γ I) I s *
      frenetTorsionWithin γ I s + frenetCurvatureWithin γ I s *
        derivWithin (frenetTorsionWithin γ I) I s)) I s := by
    refine (((hasDerivWithinAt_of_contDiffOn hκ_cd hs).const_mul A).mul
      (hasDerivWithinAt_of_contDiffOn hτ_cd hs)).congr_deriv ?_; ring
  have hcN_d : HasDerivWithinAt cN (-A ^ 2 * (derivWithin (frenetCurvatureWithin γ I) I s *
      frenetTorsionWithin γ I s ^ 2 + frenetCurvatureWithin γ I s *
        (2 * frenetTorsionWithin γ I s * derivWithin (frenetTorsionWithin γ I) I s))) I s := by
    have hτ2 := (hasDerivWithinAt_of_contDiffOn hτ_cd hs).pow 2
    refine (((hasDerivWithinAt_of_contDiffOn hκ_cd hs).mul hτ2).const_mul (-A ^ 2)).congr_deriv ?_
    dsimp [Pi.mul_apply, Pi.pow_apply]; ring
  have hcB_cd : ContDiffOn ℝ ∞ cB I := (contDiffOn_const.mul (hτ_cd.pow 2)).neg
  have hfs := hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn hI hγ hunit hs
  have hd3_raw := ((hcT_d.smul hfs.1).add (hcN_d.smul hfs.2.1)).add
    ((hasDerivWithinAt_of_contDiffOn hcB_cd hs).smul hfs.2.2)
  have hd2_eq : ∀ t ∈ I, derivWithin (derivWithin γbar I) I t =
      cT t • curveTangentWithin γ I t + cN t • principalNormalWithin γ I t +
        cB t • curveBinormalWithin γ I t := fun t ht ↦ by
    rw [hd2_simp t ht]; dsimp only [cT, cN, cB]; module
  have hd3 := (hd3_raw.congr hd2_eq (hd2_eq s hs)).derivWithin (hI.uniqueDiffOn s hs)
  have hf := isRightHandedFrame3_frenetWithin hγ hs
  have htp : tripleProduct3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s)
      (derivWithin (derivWithin (derivWithin γbar I) I) I s) =
      A ^ 2 * frenetTorsionWithin γ I s ^ 5 := by
    rw [tripleProduct3_eq_inner_cross3_left, hcross s hs, hd3]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hf.inner_t_t, hf.inner_t_n, hf.inner_t_b, hf.inner_n_t, hf.inner_n_n, hf.inner_n_b]
    dsimp only [cT, cN, cB]
    linear_combination -(A ^ 2 * frenetCurvatureWithin γ I s * frenetTorsionWithin γ I s ^ 3) *
      hode s hs
  rw [frenetTorsionWithin_eq_tripleProduct3_div hI hγbar_nd hs, htp, hcross_norm_sq s hs]
  field_simp [hA, hτ s hs, show 1 + A ^ 2 * frenetTorsionWithin γ I s ^ 2 ≠ 0 by positivity]

private lemma binormal_principalNormal_forward {γbar : ℝ → ℝ³}
    (hγbar : IsNonDegenerateCurveOn I γbar)
    (hmate : AreRegularBertrandTypeMatesOn I .binormal .principalNormal γ γbar) :
    (∀ s ∈ I, frenetTorsionWithin γ I s ≠ 0) ∧
      ∃ A : ℝ, A ≠ 0 ∧ (∀ s ∈ I, γbar s = γ s + A • curveBinormalWithin γ I s) ∧
        ∀ s ∈ I, A * derivWithin (frenetTorsionWithin γ I) I s =
          frenetCurvatureWithin γ I s * (A ^ 2 * frenetTorsionWithin γ I s ^ 2 + 1) := by
  obtain ⟨_, _, lam, hlam_cd, hlam_dnz, hγbar_eq, haxis⟩ := hmate
  have hperp : ∀ s ∈ I, ⟪curveTangentWithin γbar I s, curveBinormalWithin γ I s⟫ = 0 :=
    fun s hs ↦ by
      have hfbar := isRightHandedFrame3_frenetWithin hγbar hs
      rcases haxis s hs with h | h <;>
        simp only [frenetAxisVec_binormal, frenetAxisVec_principalNormal] at h <;> rw [h]
      · exact hfbar.inner_t_n
      · rw [inner_neg_right, hfbar.inner_t_n, neg_zero]
  obtain ⟨A, hA, hlam_eq, hd1⟩ := derivWithin_binormal_mate_const hI hγ hunit hγbar hlam_cd
    hlam_dnz (fun s hs ↦ by simpa [frenetAxisVec_binormal] using hγbar_eq s hs) hperp
  have hγbar_A : ∀ s ∈ I, γbar s = γ s + A • curveBinormalWithin γ I s :=
    fun s hs ↦ by simpa [frenetAxisVec_binormal, hlam_eq s hs] using hγbar_eq s hs
  obtain ⟨_, _, hd2⟩ := binormal_shift_deriv1_deriv2 hI hγ hunit hγbar_A
  have hτ : ∀ s ∈ I, frenetTorsionWithin γ I s ≠ 0 := fun s hs hτ0 ↦ by
    have hf := isRightHandedFrame3_frenetWithin hγ hs
    have hNbar_B := eq_neg_or_pos_of_pm
      (by simpa [frenetAxisVec_binormal, frenetAxisVec_principalNormal] using haxis s hs)
    have hlhs : ⟪derivWithin (derivWithin γbar I) I s, curveBinormalWithin γ I s⟫ ≠ 0 := by
      rw [derivWithin2_eq_tan_add_normal hγbar hs, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, hperp s hs, mul_zero, zero_add]
      have hpos : 0 < ‖derivWithin γbar I s‖ ^ 2 * frenetCurvatureWithin γbar I s :=
        mul_pos (pow_pos (norm_pos_iff.mpr (hγbar.isRegularCurveWithin.2 s hs)) 2)
          (frenetCurvatureWithin_pos hγbar hs)
      rcases hNbar_B with h | h
      · rw [h, hf.inner_b_b, mul_one]; exact hpos.ne'
      · rw [h, inner_neg_left, hf.inner_b_b, mul_neg_one, neg_ne_zero]; exact hpos.ne'
    have hrhs : ⟪derivWithin (derivWithin γbar I) I s, curveBinormalWithin γ I s⟫ =
        -(A * frenetTorsionWithin γ I s ^ 2) := by
      simp only [hd2 s hs, inner_sub_left, inner_add_left, real_inner_smul_left, hf.inner_t_b,
        hf.inner_n_b, hf.inner_b_b]; ring
    rw [hrhs, hτ0, zero_pow two_ne_zero, mul_zero, neg_zero] at hlhs; exact hlhs rfl
  refine ⟨hτ, A, hA, hγbar_A, fun s hs ↦ ?_⟩
  have hf := isRightHandedFrame3_frenetWithin hγ hs
  let U : ℝ³ := (A * frenetTorsionWithin γ I s) • curveTangentWithin γ I s +
    principalNormalWithin γ I s
  have hTbar_U : ⟪curveTangentWithin γbar I s, U⟫ = 0 := by
    rw [curveTangentWithin_def, hd1 s hs]; dsimp only [U]
    simp only [real_inner_smul_left, inner_sub_left, inner_add_right, real_inner_smul_right,
      hf.inner_t_t, hf.inner_t_n, hf.inner_n_t, hf.inner_n_n]; ring
  have hNbar_U : ⟪principalNormalWithin γbar I s, U⟫ = 0 := by
    have h1 : ⟪curveBinormalWithin γ I s, U⟫ = 0 := by
      dsimp only [U]; simp only [inner_add_right, real_inner_smul_right, hf.inner_b_t, hf.inner_b_n,
        mul_zero, zero_add]
    rcases eq_neg_or_pos_of_pm (haxis s hs) with h | h <;>
      simp only [frenetAxisVec_binormal, frenetAxisVec_principalNormal] at h <;> rw [h]
    · exact h1
    · rw [inner_neg_left, h1, neg_zero]
  have hU0 : ⟪derivWithin (derivWithin γbar I) I s, U⟫ = 0 := by
    rw [derivWithin2_eq_tan_add_normal hγbar hs, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hTbar_U, hNbar_U, mul_zero, mul_zero, add_zero]
  dsimp only [U] at hU0
  simp only [hd2 s hs, inner_sub_left, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hf.inner_t_t, hf.inner_t_n, hf.inner_n_t, hf.inner_n_n, hf.inner_b_t,
    hf.inner_b_n] at hU0; linarith

/-- **Theorem**: A non-degenerate unit-speed curve `γ` on a
nontrivial interval `I` is a `(binormal, principalNormal)`-Bertrand type curve on `I` iff `τ(s) ≠ 0`
and `A * τ'(s) = κ(s) * (A ^ 2 * τ(s) ^ 2 + 1)` on `I` for some `A ≠ 0`. -/
theorem isRegularBertrandTypeOn_binormal_principalNormal_iff :
    IsRegularBertrandTypeOn I .binormal .principalNormal γ ↔
      (∀ s ∈ I, frenetTorsionWithin γ I s ≠ 0) ∧
        ∃ A : ℝ, A ≠ 0 ∧ ∀ s ∈ I, A * derivWithin (frenetTorsionWithin γ I) I s =
          frenetCurvatureWithin γ I s * (A ^ 2 * frenetTorsionWithin γ I s ^ 2 + 1) := by
  constructor
  · rintro ⟨γbar, _, hmate⟩
    obtain ⟨hτ, A, hA, _, hode⟩ := binormal_principalNormal_forward hI hγ hunit hmate.2.1 hmate
    exact ⟨hτ, A, hA, hode⟩
  · rintro ⟨hτ, A, hA, hode⟩
    let γbar : ℝ → ℝ³ := fun s ↦ γ s + A • curveBinormalWithin γ I s
    obtain ⟨hγbar_nd, haxis, _⟩ := binormal_principalNormal_cross hI hγ hunit hA hτ hode
    obtain ⟨t₀, ht₀⟩ := hI.nonempty
    refine ⟨γbar, ⟨t₀, ht₀, fun heq ↦ ?_⟩, hγ, hγbar_nd, fun _ ↦ A, contDiffOn_const,
      (DenseNonzeroOn.const_iff hI.nonempty A).mpr hA, fun _ _ ↦ rfl, haxis⟩
    exact (smul_eq_zero.mp (by simpa [γbar] using congrArg (fun v ↦ v - γ t₀) heq)).elim hA
      (frenetAxisVec_ne_zero .binormal hγ ht₀)

/-- **Proposition (curvature and torsion of `(binormal, principalNormal)`-mates)**: for
`(binormal, principalNormal)`-mates `γ` and `γbar` on `I` with `γbar = γ + A • B` and `A ≠ 0`,
`κbar = |A| * τ^2 / (1 + A^2 * τ^2)` and `τbar = τ / (1 + A^2 * τ^2)` on `I`. -/
theorem frenetCurvature_torsion_of_binormal_principalNormal_mates {γbar : ℝ → ℝ³}
    (hγbar : IsNonDegenerateCurveOn I γbar)
    (hmate : AreRegularBertrandTypeMatesOn I .binormal .principalNormal γ γbar)
    {A : ℝ} (hA : A ≠ 0) (hγbar_eq : ∀ s ∈ I, γbar s = γ s + A • curveBinormalWithin γ I s) :
    ∀ s ∈ I,
      frenetCurvatureWithin γbar I s =
        |A| * frenetTorsionWithin γ I s ^ 2 / (1 + A ^ 2 * frenetTorsionWithin γ I s ^ 2) ∧
      frenetTorsionWithin γbar I s =
        frenetTorsionWithin γ I s / (1 + A ^ 2 * frenetTorsionWithin γ I s ^ 2) := by
  obtain ⟨hτ, A', _, hγbar_A', hode'⟩ :=
    binormal_principalNormal_forward hI hγ hunit hγbar hmate
  have hAA' : A = A' := by
    obtain ⟨t₀, ht₀⟩ := hI.nonempty
    have h2 : (A - A') • curveBinormalWithin γ I t₀ = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel ((hγbar_eq t₀ ht₀).symm.trans (hγbar_A' t₀ ht₀))
    exact sub_eq_zero.mp
      ((smul_eq_zero.mp h2).resolve_right (frenetAxisVec_ne_zero .binormal hγ ht₀))
  subst hAA'
  obtain ⟨hγbar₀, _, _, _, _, hκ⟩ := binormal_principalNormal_cross hI hγ hunit hA hτ hode'
  have hτbar := binormal_principalNormal_torsion hI hγ hunit hA hτ hode'
  intro s hs
  obtain ⟨hκ_eq, hτ_eq⟩ := frenetInvariants_congr hI hγbar hγbar₀ hγbar_eq hs
  rw [hκ_eq, hτ_eq]; exact ⟨hκ s hs, hτbar s hs⟩

private lemma binormal_binormal_forward {γbar : ℝ → ℝ³}
    (hγbar : IsNonDegenerateCurveOn I γbar)
    (hmate : AreRegularBertrandTypeMatesOn I .binormal .binormal γ γbar) :
    (∃ A : ℝ, A ≠ 0 ∧ ∀ s ∈ I, γbar s = γ s + A • curveBinormalWithin γ I s) ∧
      (∀ s ∈ I, frenetTorsionWithin γ I s = 0) := by
  obtain ⟨_, _, lam, hlam_cd, hlam_dnz, hγbar_eq, haxis⟩ := hmate
  have hperp : ∀ s ∈ I, ⟪curveTangentWithin γbar I s, curveBinormalWithin γ I s⟫ = 0 :=
    fun s hs ↦ by
      have hfbar := isRightHandedFrame3_frenetWithin hγbar hs
      rcases haxis s hs with h | h <;> simp only [frenetAxisVec_binormal] at h <;> rw [h]
      · exact hfbar.inner_t_b
      · rw [inner_neg_right, hfbar.inner_t_b, neg_zero]
  obtain ⟨A, hA, hlam_eq, hd1⟩ := derivWithin_binormal_mate_const hI hγ hunit hγbar hlam_cd
    hlam_dnz (fun s hs ↦ by simpa [frenetAxisVec_binormal] using hγbar_eq s hs) hperp
  have hBbar_const := eq_or_neg_const_on_interval hI.isConnected
    (contDiffOn_curveBinormalWithin hI hγbar).continuousOn
    (contDiffOn_curveBinormalWithin hI hγ).continuousOn
    (fun s hs ↦ (isRightHandedFrame3_frenetWithin hγbar hs).norm_b)
    (fun s hs ↦ eq_neg_or_pos_of_pm (by simpa [frenetAxisVec_binormal] using haxis s hs))
  have hτ0 : ∀ s ∈ I, frenetTorsionWithin γ I s = 0 := fun s hs ↦ by
    by_contra hτ_ne
    have hf := isRightHandedFrame3_frenetWithin hγ hs
    have hfbar := isRightHandedFrame3_frenetWithin hγbar hs
    have hcase : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
        (∀ t ∈ I, curveBinormalWithin γbar I t = ε • curveBinormalWithin γ I t) → False :=
      fun ε hε hBbar_eq ↦ by
        have hd_B := eq_of_hasDerivWithinAt (hI.uniqueDiffOn s hs)
          (hasDerivWithinAt_curveBinormalWithin hI hγbar hs)
          (((hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn
            hI hγ hunit hs).2.2.const_smul ε).congr hBbar_eq (hBbar_eq s hs))
        have hNbar : principalNormalWithin γbar I s = (ε * ‖derivWithin γbar I s‖⁻¹) •
            (principalNormalWithin γ I s + (A * frenetTorsionWithin γ I s) •
              curveTangentWithin γ I s) := by
          rw [← hfbar.cross3_b_t, hBbar_eq s hs, curveTangentWithin_def, hd1 s hs,
            cross3_smul_left, cross3_smul_right, cross3_sub_right, cross3_smul_right,
            hf.cross3_b_t, hf.cross3_b_n, smul_neg, sub_neg_eq_add, smul_smul]
        have hinner_T := congrArg (fun v ↦ ⟪v, curveTangentWithin γ I s⟫) hd_B
        simp only [hNbar, real_inner_smul_left, inner_add_left, hf.inner_n_t, hf.inner_t_t,
          zero_add, mul_one] at hinner_T
        have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
        field_simp [norm_ne_zero_iff.mpr (hγbar.isRegularCurveWithin.2 s hs), hε0, hA, hτ_ne]
          at hinner_T
        have hτbar0 : frenetTorsionWithin γbar I s = 0 :=
          (mul_eq_zero.mp (by linarith : frenetTorsionWithin γbar I s * A = 0)).resolve_right hA
        rw [hτbar0, mul_zero, neg_zero, zero_smul] at hd_B
        have hnorm := congrArg norm hd_B.symm
        rw [norm_smul, norm_smul, hf.norm_n, mul_one, norm_zero, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_neg, mul_eq_zero, abs_eq_zero, abs_eq_zero] at hnorm
        exact hτ_ne (hnorm.resolve_left hε0)
    rcases hBbar_const with h | h
    · exact hcase 1 (Or.inl rfl) (fun t ht ↦ by simpa using h t ht)
    · exact hcase (-1) (Or.inr rfl) (fun t ht ↦ by simpa using h t ht)
  exact ⟨⟨A, hA, fun s hs ↦ by simpa [frenetAxisVec_binormal, hlam_eq s hs] using hγbar_eq s hs⟩,
    hτ0⟩

private lemma binormal_planar_shift_calc (hτ : ∀ s ∈ I, frenetTorsionWithin γ I s = 0) (A : ℝ) :
    let γbar : ℝ → ℝ³ := fun s ↦ γ s + A • curveBinormalWithin γ I s
    IsNonDegenerateCurveOn I γbar ∧
      (∀ s ∈ I, curveBinormalWithin γbar I s = curveBinormalWithin γ I s) ∧
      (∀ s ∈ I, frenetCurvatureWithin γbar I s = frenetCurvatureWithin γ I s ∧
        frenetTorsionWithin γbar I s = 0) := by
  intro γbar
  have hγbar_cd : ContDiffOn ℝ ∞ γbar I :=
    hγ.1.add ((contDiffOn_curveBinormalWithin hI hγ).const_smul A)
  have hd1 : ∀ s ∈ I, derivWithin γbar I s = curveTangentWithin γ I s := fun s hs ↦ by
    have hd := (binormal_shift_deriv1_deriv2 hI hγ hunit (A := A) (γbar := γbar)
      (fun _ _ ↦ rfl)).1 s hs
    rw [hτ s hs, mul_zero, zero_smul, sub_zero] at hd; exact hd
  have hd2 : ∀ s ∈ I, derivWithin (derivWithin γbar I) I s =
      frenetCurvatureWithin γ I s • principalNormalWithin γ I s := fun s hs ↦ by
    have hTd := (hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn hI hγ hunit hs).1
    rw [(hTd.congr hd1 (hd1 s hs)).derivWithin (hI.uniqueDiffOn s hs)]
  have hcross : ∀ s ∈ I, cross3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s) =
      frenetCurvatureWithin γ I s • curveBinormalWithin γ I s := fun s hs ↦ by
    rw [hd1 s hs, hd2 s hs, cross3_smul_right, (isRightHandedFrame3_frenetWithin hγ hs).cross3_t_n]
  have hγbar_nd := isNonDegenerateCurveOn_of_cross3_eq_smul_binormal hγ hγbar_cd
    (fun s hs ↦ (frenetCurvatureWithin_pos hγ hs).ne') hcross
  have hB_eq : ∀ s ∈ I, curveBinormalWithin γbar I s = curveBinormalWithin γ I s := fun s hs ↦ by
    have hκ_pos := frenetCurvatureWithin_pos hγ hs
    rw [curveBinormalWithin_eq_cross3_deriv, hcross s hs, norm_smul,
      (isRightHandedFrame3_frenetWithin hγ hs).norm_b, mul_one, Real.norm_eq_abs,
      abs_of_pos hκ_pos, smul_smul, inv_mul_cancel₀ hκ_pos.ne', one_smul]
  refine ⟨hγbar_nd, hB_eq, fun s hs ↦ ⟨?_,
    frenetTorsionWithin_eq_zero_of_binormal_eq hI hγ hunit hγbar_nd hB_eq hτ hs⟩⟩
  have hf := isRightHandedFrame3_frenetWithin hγ hs
  rw [frenetCurvatureWithin_eq_norm_cross3_div, hcross s hs, hd1 s hs, norm_smul, hf.norm_b,
    hf.norm_t, one_pow, div_one, mul_one, Real.norm_eq_abs,
    abs_of_pos (frenetCurvatureWithin_pos hγ hs)]

/-- **Theorem**: A non-degenerate unit-speed curve `γ` on a
nontrivial interval `I` is a `(binormal, binormal)`-Bertrand type curve on `I` iff its torsion
vanishes identically on `I`. -/
theorem isRegularBertrandTypeOn_binormal_binormal_iff :
    IsRegularBertrandTypeOn I .binormal .binormal γ ↔ ∀ s ∈ I, frenetTorsionWithin γ I s = 0 := by
  constructor
  · rintro ⟨γbar, _, hmate⟩
    exact (binormal_binormal_forward hI hγ hunit hmate.2.1 hmate).2
  · intro hτ
    let γbar : ℝ → ℝ³ := fun s ↦ γ s + (1 : ℝ) • curveBinormalWithin γ I s
    obtain ⟨hγbar_nd, hB_eq, _⟩ := binormal_planar_shift_calc hI hγ hunit hτ 1
    obtain ⟨t₀, ht₀⟩ := hI.nonempty
    refine ⟨γbar, ⟨t₀, ht₀, fun heq ↦ ?_⟩, hγ, hγbar_nd, fun _ ↦ 1, contDiffOn_const,
      (DenseNonzeroOn.const_iff hI.nonempty 1).mpr one_ne_zero, fun _ _ ↦ rfl,
      fun s hs ↦ Or.inl (hB_eq s hs).symm⟩
    have h0 : (1 : ℝ) • curveBinormalWithin γ I t₀ = 0 := by
      simpa [γbar] using congrArg (fun v ↦ v - γ t₀) heq
    rw [one_smul] at h0; exact frenetAxisVec_ne_zero .binormal hγ ht₀ h0

/-- **Remark (parallel translation curvature and torsion)**: for `(binormal, binormal)`-mates
`γ` and `γbar` on `I`, `γbar` is a nontrivial parallel translation of `γ`, `κbar(s) = κ(s)`, and
`τbar(s) = τ(s) = 0` for all `s ∈ I`. -/
theorem frenetCurvature_torsion_of_binormal_binormal_mates {γbar : ℝ → ℝ³}
    (hγbar : IsNonDegenerateCurveOn I γbar)
    (hmate : AreRegularBertrandTypeMatesOn I .binormal .binormal γ γbar) :
    (∃ v : ℝ³, v ≠ 0 ∧ ∀ s ∈ I, γbar s = γ s + v) ∧
      (∀ s ∈ I, frenetCurvatureWithin γbar I s = frenetCurvatureWithin γ I s ∧
        frenetTorsionWithin γbar I s = 0 ∧ frenetTorsionWithin γ I s = 0) := by
  obtain ⟨⟨A, hA, hγbar_A⟩, hτ0⟩ := binormal_binormal_forward hI hγ hunit hγbar hmate
  obtain ⟨t₀, ht₀⟩ := hI.nonempty
  have hB_const : ∀ s ∈ I, curveBinormalWithin γ I s = curveBinormalWithin γ I t₀ := fun s hs ↦
    eq_const_of_derivWithin_eq_zero hI ((contDiffOn_curveBinormalWithin hI hγ).differentiableOn
      (by simp)) (fun u hu ↦ by
        rw [(frenet_serret_within_equations_of_isUnitSpeedOn hI hγ hunit hu).2.2, hτ0 u hu,
          neg_zero, zero_smul]) hs ht₀
  have hv_ne : A • curveBinormalWithin γ I t₀ ≠ 0 :=
    fun h0 ↦ (smul_eq_zero.mp h0).elim hA (frenetAxisVec_ne_zero .binormal hγ ht₀)
  obtain ⟨hγbar₀, _, hcalc⟩ := binormal_planar_shift_calc hI hγ hunit hτ0 A
  refine ⟨⟨A • curveBinormalWithin γ I t₀, hv_ne, fun s hs ↦ by rw [hγbar_A s hs, hB_const s hs]⟩,
    fun s hs ↦ ?_⟩
  obtain ⟨hκ_eq, hτ_eq⟩ := frenetInvariants_congr hI hγbar hγbar₀ hγbar_A hs
  rw [hκ_eq, hτ_eq]; exact ⟨(hcalc s hs).1, (hcalc s hs).2, hτ0 s hs⟩


end Characterizations

/-! ### 3. Circle and Circular-Helix Witnesses -/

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


/-- Positive witness: the smooth curvature-torsion pair
`κ(s) = exp(s) / (exp(s)² + 1), τ(s) = exp(s)` on `ℝ` realizes a unit-speed non-degenerate
`(binormal, principalNormal)`-Bertrand type curve on `ℝ` with offset constant `A = 1`. -/
theorem exists_unitSpeed_isRegularBertrandTypeOn_binormal_principalNormal :
    ∃ γ : ℝ → ℝ³, IsNonDegenerateCurveOn univ γ ∧
      IsUnitSpeedOn univ γ ∧
      IsRegularBertrandTypeOn univ .binormal .principalNormal γ := by
  let κ : ℝ → ℝ := fun s ↦ Real.exp s / (Real.exp s ^ 2 + 1)
  let τ : ℝ → ℝ := Real.exp
  have hκ_cd : ContDiffOn ℝ ∞ κ univ :=
    (Real.contDiff_exp.div ((Real.contDiff_exp.pow 2).add contDiff_const)
      (fun s ↦ by positivity)).contDiffOn
  have hτ_cd : ContDiffOn ℝ ∞ τ univ := Real.contDiff_exp.contDiffOn
  have hκ_pos : ∀ s ∈ (univ : Set ℝ), 0 < κ s := fun s _ ↦ div_pos (Real.exp_pos s) (by positivity)
  obtain ⟨γ, hnd, hunit, hcurv⟩ := exists_unitSpeed_nonDegenerateCurveOn_of_curvature_torsion
    isNontrivialInterval_univ hκ_cd hτ_cd hκ_pos
  refine ⟨γ, hnd, hunit, (isRegularBertrandTypeOn_binormal_principalNormal_iff
    isNontrivialInterval_univ hnd hunit).mpr ⟨fun s hs ↦ ?_, 1, one_ne_zero, fun s hs ↦ ?_⟩⟩
  · rw [(hcurv s hs).2]; exact (Real.exp_pos s).ne'
  · have hτ_fun : frenetTorsionWithin γ univ = Real.exp := funext fun r ↦ (hcurv r (mem_univ r)).2
    rw [hτ_fun, derivWithin_univ, Real.deriv_exp, (hcurv s hs).1]
    dsimp only [κ]
    have hden : Real.exp s ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hden]

/-- Positive witness: `circularHelix 1 0` on `(0, π)` is `(binormal, binormal)`-Bertrand type. -/
theorem isRegularBertrandTypeOn_binormal_binormal_circle :
    IsRegularBertrandTypeOn (Ioo 0 Real.pi) .binormal .binormal (circularHelix 1 0) := by
  have hI := isNontrivialInterval_Ioo Real.pi_pos
  have hγ := isNonDegenerateCurveOn_Ioo (a := 0) (b := Real.pi)
    (isNonDegenerateCurveOn_circularHelix zero_lt_one 0)
  rw [isRegularBertrandTypeOn_binormal_binormal_iff hI hγ isUnitSpeedOn_circle_Ioo_zero_pi]
  intro s hs; rw [frenetTorsionWithin_eq_frenetTorsion_of_isOpen (circularHelix 1 0) isOpen_Ioo hs,
    frenetTorsion_circularHelix zero_lt_one, zero_div]


/-- Unit-speed circular helix `circularHelix 1 1 (s / √2)` on `ℝ`. -/
def unitSpeedCircularHelix (s : ℝ) : ℝ³ := circularHelix 1 1 (s / √2)

/-- Definitional unfolding of `Papers.arxiv_2403_19138.unitSpeedCircularHelix`. -/
lemma unitSpeedCircularHelix_def (s : ℝ) :
    unitSpeedCircularHelix s = circularHelix 1 1 (s / √2) := by rfl
private lemma hasDerivAt_cos_div (c s : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (t / c)) (-Real.sin (s / c) / c) s := by
  refine ((Real.hasDerivAt_cos (s / c)).comp s ((hasDerivAt_id' s).div_const c)).congr_deriv ?_
  ring
private lemma hasDerivAt_sin_div (c s : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (t / c)) (Real.cos (s / c) / c) s := by
  refine ((Real.hasDerivAt_sin (s / c)).comp s ((hasDerivAt_id' s).div_const c)).congr_deriv ?_
  ring
private lemma unitSpeedCircularHelix_props :
    IsNonDegenerateCurveOn univ unitSpeedCircularHelix ∧
      IsUnitSpeedOn univ unitSpeedCircularHelix ∧
      ∀ s : ℝ, frenetTorsionWithin unitSpeedCircularHelix univ s = 1 / 2 ∧
        derivWithin (frenetTorsionWithin unitSpeedCircularHelix univ) univ s = 0 := by
  have hcd : ContDiffOn ℝ ∞ unitSpeedCircularHelix univ := by
    rw [funext unitSpeedCircularHelix_def]
    exact ((contDiff_circularHelix 1 1).comp (contDiff_id.div_const √2)).contDiffOn
  have hd1 : ∀ s : ℝ, HasDerivAt unitSpeedCircularHelix
      (toLp 2 ![-Real.sin (s / √2) / √2, Real.cos (s / √2) / √2, 1 / √2]) s := fun s ↦ by
    rw [show unitSpeedCircularHelix = fun t ↦ (toLp 2 ![Real.cos (t / √2), Real.sin (t / √2),
      t / √2] : ℝ³) from funext fun t ↦ by ext i; fin_cases i <;>
        simp [unitSpeedCircularHelix_def, circularHelix_def]]
    exact hasDerivAt_vec3 (hasDerivAt_cos_div √2 s) (hasDerivAt_sin_div √2 s)
      ((hasDerivAt_id' s).div_const √2)
  have hd2 : ∀ s : ℝ, HasDerivAt (deriv unitSpeedCircularHelix)
      (toLp 2 ![-Real.cos (s / √2) / 2, -Real.sin (s / √2) / 2, 0]) s := fun s ↦ by
    rw [show deriv unitSpeedCircularHelix = fun t ↦ (toLp 2 ![-Real.sin (t / √2) / √2,
      Real.cos (t / √2) / √2, 1 / √2] : ℝ³) from funext fun t ↦ (hd1 t).deriv]
    have hsq0 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    exact hasDerivAt_vec3 (((hasDerivAt_sin_div √2 s).neg.div_const √2).congr_deriv (by
      field_simp [hsq0]; rw [Real.sq_sqrt (by norm_num)]; ring))
      (((hasDerivAt_cos_div √2 s).div_const √2).congr_deriv (by
      field_simp [hsq0]; rw [Real.sq_sqrt (by norm_num)]; ring)) (hasDerivAt_const s (1 / √2))
  have hd3 : ∀ s : ℝ, HasDerivAt (deriv (deriv unitSpeedCircularHelix))
      (toLp 2 ![Real.sin (s / √2) / (2 * √2), -Real.cos (s / √2) / (2 * √2), 0]) s := fun s ↦ by
    rw [show deriv (deriv unitSpeedCircularHelix) = fun t ↦ (toLp 2 ![-Real.cos (t / √2) / 2,
      -Real.sin (t / √2) / 2, 0] : ℝ³) from funext fun t ↦ (hd2 t).deriv]
    exact hasDerivAt_vec3 (((hasDerivAt_cos_div √2 s).neg.div_const 2).congr_deriv (by ring))
      (((hasDerivAt_sin_div √2 s).neg.div_const 2).congr_deriv (by ring)) (hasDerivAt_const s 0)
  have hunit : IsUnitSpeedOn univ unitSpeedCircularHelix := fun s _ ↦ by
    rw [derivWithin_univ, (hd1 s).deriv]; refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_sq_toLp_vec3, one_pow, div_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num)]
    linear_combination 1 / 2 * Real.sin_sq_add_cos_sq (s / √2)
  have hcross : ∀ s : ℝ, cross3 (derivWithin unitSpeedCircularHelix univ s)
      (derivWithin (derivWithin unitSpeedCircularHelix univ) univ s) =
      toLp 2 ![Real.sin (s / √2) / (2 * √2), -Real.cos (s / √2) / (2 * √2), 1 / (2 * √2)] :=
    fun s ↦ by
      simp only [derivWithin_univ, (hd1 s).deriv, (hd2 s).deriv]; ext i; fin_cases i
      · simp [cross3_apply_zero]; ring
      · simp [cross3_apply_one]; ring
      · simp only [Fin.reduceFinMk, Fin.isValue, cross3_apply_two, Matrix.cons_val]
        field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
        linear_combination Real.sin_sq_add_cos_sq (s / √2)
  have hcross_norm_sq : ∀ s : ℝ, ‖cross3 (derivWithin unitSpeedCircularHelix univ s)
      (derivWithin (derivWithin unitSpeedCircularHelix univ) univ s)‖ ^ 2 = 1 / 4 := fun s ↦ by
    rw [hcross s, norm_sq_toLp_vec3, div_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    linear_combination 1 / 8 * Real.sin_sq_add_cos_sq (s / √2)
  have hnd : IsNonDegenerateCurveOn univ unitSpeedCircularHelix := ⟨hcd, fun s _ h0 ↦ by
    have hsq := hcross_norm_sq s; rw [h0, norm_zero, zero_pow two_ne_zero] at hsq; norm_num at hsq⟩
  have hτ_eq : ∀ s : ℝ, frenetTorsionWithin unitSpeedCircularHelix univ s = 1 / 2 := fun s ↦ by
    rw [frenetTorsionWithin_eq_tripleProduct3_div isNontrivialInterval_univ hnd (mem_univ s),
      tripleProduct3_eq_inner_cross3_left, hcross_norm_sq s, hcross s,
      show derivWithin (derivWithin (derivWithin unitSpeedCircularHelix univ) univ) univ s =
        deriv (deriv (deriv unitSpeedCircularHelix)) s by simp only [derivWithin_univ],
      (hd3 s).deriv, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      ofLp_toLp, ofLp_toLp, Matrix.vec3_dotProduct]
    dsimp only [Matrix.cons_val]
    have hsq : (2 * √2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hnum : Real.sin (s / √2) / (2 * √2) * (Real.sin (s / √2) / (2 * √2)) +
        -Real.cos (s / √2) / (2 * √2) * (-Real.cos (s / √2) / (2 * √2)) +
        1 / (2 * √2) * 0 = (Real.sin (s / √2) ^ 2 + Real.cos (s / √2) ^ 2) / 8 := by
      rw [← hsq]; ring
    rw [hnum, Real.sin_sq_add_cos_sq]; norm_num
  refine ⟨hnd, hunit, fun s ↦ ⟨hτ_eq s, ?_⟩⟩
  rw [show frenetTorsionWithin unitSpeedCircularHelix univ = fun _ ↦ (1 / 2 : ℝ) from
    funext hτ_eq, derivWithin_univ]; simp
/-- Negative witness: `unitSpeedCircularHelix` on `ℝ` has nonzero torsion `1 / 2`, so it is not
`(binormal, binormal)`-Bertrand type. -/
theorem not_isRegularBertrandTypeOn_binormal_binormal_unitSpeedCircularHelix :
    ¬ IsRegularBertrandTypeOn univ .binormal .binormal unitSpeedCircularHelix := by
  obtain ⟨hnd, hunit, hprop⟩ := unitSpeedCircularHelix_props
  rw [isRegularBertrandTypeOn_binormal_binormal_iff isNontrivialInterval_univ hnd hunit]
  intro h; have h0 := h 0 (mem_univ 0); rw [(hprop 0).1] at h0; norm_num at h0
/-- Negative witness: `unitSpeedCircularHelix` on `ℝ` has constant torsion `1 / 2`, so it is not
`(binormal, principalNormal)`-Bertrand type. -/
theorem not_isRegularBertrandTypeOn_binormal_principalNormal_unitSpeedCircularHelix :
    ¬ IsRegularBertrandTypeOn univ .binormal .principalNormal unitSpeedCircularHelix := by
  obtain ⟨hnd, hunit, hprop⟩ := unitSpeedCircularHelix_props
  rw [isRegularBertrandTypeOn_binormal_principalNormal_iff isNontrivialInterval_univ hnd hunit]
  rintro ⟨_, A, _, hode⟩; have h0 := hode 0 (mem_univ 0); rw [(hprop 0).2, mul_zero] at h0
  have hpos : 0 < frenetCurvatureWithin unitSpeedCircularHelix univ 0 *
      (A ^ 2 * frenetTorsionWithin unitSpeedCircularHelix univ 0 ^ 2 + 1) :=
    mul_pos (frenetCurvatureWithin_pos hnd (mem_univ 0)) (by positivity)
  linarith
end Witnesses

end Papers.arxiv_2403_19138
