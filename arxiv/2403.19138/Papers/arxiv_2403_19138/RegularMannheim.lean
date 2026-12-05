module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nozomi Nakatsuyama, Masatomo Takahashi, "Bertrand types of regular curves and Bertrand framed
curves in the Euclidean 3-space", arXiv:2403.19138 (v1), https://arxiv.org/abs/2403.19138v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2403_19138.RegularBertrand

import PaperLib.Geometry.DifferentialGeometry.FramedCurve.Rigidity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Mannheim Non-Degenerate Space Curves

Formalization of the Mannheim curve portion of Section 2.2 of Nakatsuyama and Takahashi,
*Bertrand types of regular curves and Bertrand framed curves in the Euclidean 3-space*
(`arXiv:2403.19138v1`), characterizing Mannheim mates among non-degenerate unit-speed space curves
on nontrivial intervals $I \subseteq \mathbb{R}$ without assuming nonvanishing torsion a priori,
and computing the curvature and torsion of Mannheim mates under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_19138.mannheim_iff_relation`
- `Papers.arxiv_2403_19138.mannheimMate_curvature_torsion`
- `Papers.arxiv_2403_19138.exists_unitSpeed_isMannheimCurveOn_Ioo`,
  `Papers.arxiv_2403_19138.not_isMannheimCurveOn_circularHelix_one_zero`,
  `Papers.arxiv_2403_19138.not_isMannheimCurveOn_circularHelix_three_fifths_four_fifths`,
  `Papers.arxiv_2403_19138.not_isMannheimCurveOn_const`

## Source correspondence

Corresponds to `main.tex`, Section 2.2 (`arXiv:2403.19138v1`):
- `\label{regular-Mannheim}`: `AreMannheimMatesOn`, `IsMannheimCurveOn` (in `Defs.lean`).
- `\label{regular-Mannheim-equivalent}`: `mannheim_iff_relation`.
- Unlabelled Proposition (`main.tex`, lines 595–600): `mannheimMate_curvature_torsion`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2403_19138

open Filter InnerProductGeometry Set WithLp
open scoped ContDiff RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Shared Calculus and Moving-Frame Helpers -/

section Helpers

private lemma hasDerivWithinAt_add' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {f' g' : E} {I : Set ℝ} {s : ℝ}
    (hf : HasDerivWithinAt f f' I s) (hg : HasDerivWithinAt g g' I s) :
    HasDerivWithinAt (fun r ↦ f r + g r) (f' + g') I s := hf.add hg

private lemma hasDerivWithinAt_sub' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {f' g' : E} {I : Set ℝ} {s : ℝ}
    (hf : HasDerivWithinAt f f' I s) (hg : HasDerivWithinAt g g' I s) :
    HasDerivWithinAt (fun r ↦ f r - g r) (f' - g') I s := hf.sub hg

private lemma hasDerivWithinAt_mul' {f g : ℝ → ℝ} {f' g' : ℝ} {I : Set ℝ} {s : ℝ}
    (hf : HasDerivWithinAt f f' I s) (hg : HasDerivWithinAt g g' I s) :
    HasDerivWithinAt (fun r ↦ f r * g r) (f' * g s + f s * g') I s := hf.mul hg

private lemma hasDerivWithinAt_smul' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ → ℝ} {c' : ℝ} {f : ℝ → E} {f' : E} {I : Set ℝ} {s : ℝ}
    (hc : HasDerivWithinAt c c' I s) (hf : HasDerivWithinAt f f' I s) :
    HasDerivWithinAt (fun r ↦ c r • f r) (c' • f s + c s • f') I s :=
  (hc.smul hf).congr_deriv (add_comm _ _)

private lemma hasDerivWithinAt_const_smul' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {f : ℝ → E} {f' : E} {I : Set ℝ} {s : ℝ} (hf : HasDerivWithinAt f f' I s) :
    HasDerivWithinAt (fun r ↦ c • f r) (c • f') I s := hf.const_smul c

private lemma hasDerivWithinAt_unitSpeed_gamma {I : Set ℝ} {γ : ℝ → ℝ³}
    (hγ : IsNonDegenerateCurveOn I γ) (hunit : IsUnitSpeedOn I γ) {s : ℝ} (hs : s ∈ I) :
    HasDerivWithinAt γ (curveTangentWithin γ I s) I s := by
  rw [curveTangentWithin_of_isUnitSpeedOn hunit hs]
  exact ((hγ.1.differentiableOn (by simp)) s hs).hasDerivWithinAt

private lemma derivWithin_normal_mate {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ γbar : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) (hunit : IsUnitSpeedOn I γ)
    {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I)
    (hγbar_eq : ∀ s ∈ I, γbar s = γ s + lam s • principalNormalWithin γ I s)
    {s : ℝ} (hs : s ∈ I) :
    derivWithin γbar I s =
      (1 - lam s * frenetCurvatureWithin γ I s) • curveTangentWithin γ I s +
        derivWithin lam I s • principalNormalWithin γ I s +
        (lam s * frenetTorsionWithin γ I s) • curveBinormalWithin γ I s := by
  have hfs := hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn hI hγ hunit hs
  have hlam_d := ((hlam.differentiableOn (by simp)) s hs).hasDerivWithinAt
  have hraw := hasDerivWithinAt_add' (hasDerivWithinAt_unitSpeed_gamma hγ hunit hs)
    (hasDerivWithinAt_smul' hlam_d hfs.2.1)
  have hd : HasDerivWithinAt γbar
      ((1 - lam s * frenetCurvatureWithin γ I s) • curveTangentWithin γ I s +
        derivWithin lam I s • principalNormalWithin γ I s +
        (lam s * frenetTorsionWithin γ I s) • curveBinormalWithin γ I s) I s :=
    (hraw.congr (fun r hr ↦ hγbar_eq r hr) (hγbar_eq s hs)).congr_deriv (by
      rw [sub_smul, one_smul, smul_add, smul_smul, mul_neg, neg_smul, smul_smul, sub_eq_add_neg]
      abel)
  exact hd.derivWithin (hI.uniqueDiffOn s hs)

private lemma derivWithin_const_normal_mate {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ γbar : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) (hunit : IsUnitSpeedOn I γ) {A : ℝ}
    (hγbar_eq : ∀ s ∈ I, γbar s = γ s + A • principalNormalWithin γ I s)
    {s : ℝ} (hs : s ∈ I) :
    derivWithin γbar I s =
      (1 - A * frenetCurvatureWithin γ I s) • curveTangentWithin γ I s +
        (A * frenetTorsionWithin γ I s) • curveBinormalWithin γ I s := by
  have hd := derivWithin_normal_mate hI hγ hunit contDiffOn_const hγbar_eq hs
  have h0 : derivWithin (fun _ : ℝ ↦ A) I s = 0 := by simp
  rw [h0, zero_smul, add_zero] at hd; exact hd

private lemma derivWithin_eq_norm_smul_curveTangentWithin {I : Set ℝ} {γbar : ℝ → ℝ³}
    (hγbar : IsNonDegenerateCurveOn I γbar) {s : ℝ} (hs : s ∈ I) :
    derivWithin γbar I s = ‖derivWithin γbar I s‖ • curveTangentWithin γbar I s := by
  rw [curveTangentWithin_def, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hγbar.isRegularCurveWithin.2 s hs)), one_smul]

private lemma lam_const_of_normal_mate {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ γbar : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) (hunit : IsUnitSpeedOn I γ)
    (hne : ∃ t ∈ I, γbar t ≠ γ t) {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I)
    (hγbar_eq : ∀ s ∈ I, γbar s = γ s + lam s • principalNormalWithin γ I s)
    (horth : ∀ s ∈ I, ⟪derivWithin γbar I s, principalNormalWithin γ I s⟫ = 0) :
    ∃ A : ℝ, A ≠ 0 ∧ ∀ s ∈ I, lam s = A := by
  have hlam' : ∀ s ∈ I, derivWithin lam I s = 0 := fun s hs ↦ by
    have hf := isRightHandedFrame3_frenetWithin hγ hs
    have hd := derivWithin_normal_mate hI hγ hunit hlam hγbar_eq hs
    have hin := horth s hs
    rw [hd, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hf.inner_t_n, hf.inner_n_n, hf.inner_b_n] at hin
    linarith
  obtain ⟨t₀, ht₀, hne₀⟩ := hne
  have hconst : ∀ s ∈ I, lam s = lam t₀ := fun s hs ↦
    eq_const_of_derivWithin_eq_zero hI (hlam.differentiableOn (by simp)) hlam' hs ht₀
  refine ⟨lam t₀, fun h0 ↦ hne₀ ?_, hconst⟩
  rw [hγbar_eq t₀ ht₀, h0, zero_smul, add_zero]

private lemma inv_norm_smul_smul_eq_or_neg {v : ℝ³} (hv : ‖v‖ = 1) {c : ℝ} (hc : c ≠ 0) :
    ‖c • v‖⁻¹ • (c • v) = v ∨ ‖c • v‖⁻¹ • (c • v) = -v := by
  rw [norm_smul, hv, mul_one, Real.norm_eq_abs, smul_smul]
  rcases lt_or_gt_of_ne hc with hlt | hgt
  · right; rw [abs_of_neg hlt, inv_neg, neg_mul, inv_mul_cancel₀ hc, neg_one_smul]
  · left; rw [abs_of_pos hgt, inv_mul_cancel₀ hc, one_smul]

private lemma principalNormalWithin_eq_or_neg_of_decomp {I : Set ℝ} {γbar : ℝ → ℝ³} {s : ℝ}
    (hreg : derivWithin γbar I s ≠ 0) {n : ℝ³} (hn : ‖n‖ = 1)
    (horth : ⟪n, derivWithin γbar I s⟫ = 0) {α β : ℝ} (hβ : β ≠ 0)
    (h2 : derivWithin (derivWithin γbar I) I s = α • derivWithin γbar I s + β • n) :
    n = principalNormalWithin γbar I s ∨ n = -principalNormalWithin γbar I s := by
  have hn0 : ‖derivWithin γbar I s‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hreg)
  have hacc : curveNormalAccelWithin γbar I s = β • n := by
    rw [curveNormalAccelWithin_def, h2, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, horth, real_inner_self_eq_norm_sq, mul_zero, add_zero, smul_smul,
      show (‖derivWithin γbar I s‖ ^ 2)⁻¹ * (α * ‖derivWithin γbar I s‖ ^ 2) = α by
        field_simp [hn0],
      add_sub_cancel_left]
  rw [principalNormalWithin_def, hacc]
  rcases inv_norm_smul_smul_eq_or_neg hn hβ with h | h
  · exact Or.inl h.symm
  · exact Or.inr (neg_eq_iff_eq_neg.mp h.symm)

private lemma hasDerivWithinAt_derivWithin_congr {I : Set ℝ} (hI : IsNontrivialInterval I)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E} {g' : E} {s : ℝ}
    (hs : s ∈ I) (heq : EqOn (derivWithin f I) g I) (hg : HasDerivWithinAt g g' I s) :
    derivWithin (derivWithin f I) I s = g' :=
  (hg.congr heq (heq hs)).derivWithin (hI.uniqueDiffOn s hs)

private lemma hasDerivWithinAt_cos_sin_theta {I : Set ℝ} {θ : ℝ → ℝ} {θ' : ℝ} {s : ℝ}
    (hθ : HasDerivWithinAt θ θ' I s) :
    HasDerivWithinAt (fun r ↦ Real.cos (θ r)) (-Real.sin (θ s) * θ') I s ∧
      HasDerivWithinAt (fun r ↦ Real.sin (θ r)) (Real.cos (θ s) * θ') I s :=
  ⟨(Real.hasDerivAt_cos (θ s)).comp_hasDerivWithinAt s hθ,
   (Real.hasDerivAt_sin (θ s)).comp_hasDerivWithinAt s hθ⟩

private lemma orthonorm_pair_inner {u v : ℝ³} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    (a b c d : ℝ) : ⟪a • u + b • v, c • u + d • v⟫ = a * c + b * d := by
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, huu,
    hvv, huv, hvu]
  ring

private lemma add_smul_principalNormalWithin_ne {I : Set ℝ} {γ : ℝ → ℝ³}
    (hγ : IsNonDegenerateCurveOn I γ) {s : ℝ} (hs : s ∈ I) {A : ℝ} (hA : A ≠ 0) :
    γ s + A • principalNormalWithin γ I s ≠ γ s := fun heq ↦ by
  have h0 : A • principalNormalWithin γ I s = 0 := by
    have hsub := congrArg (fun v ↦ v - γ s) heq
    simpa only [add_sub_cancel_left, sub_self] using hsub
  have hN0 := (isRightHandedFrame3_frenetWithin hγ hs).norm_n
  rcases smul_eq_zero.mp h0 with hA0 | hN
  · exact hA hA0
  · rw [hN, norm_zero] at hN0; norm_num at hN0

private lemma isRightHandedFrame3_B_T_N {I : Set ℝ} {γ : ℝ → ℝ³}
    (hγ : IsNonDegenerateCurveOn I γ) {s : ℝ} (hs : s ∈ I) :
    IsRightHandedFrame3 (curveBinormalWithin γ I s) (curveTangentWithin γ I s)
      (principalNormalWithin γ I s) :=
  have hf := isRightHandedFrame3_frenetWithin hγ hs
  (isRightHandedFrame3_iff _ _ _).mpr ⟨hf.norm_b, hf.norm_t, hf.inner_b_t, hf.cross3_b_t.symm⟩

private lemma isRightHandedFrame3_T_B_negN {I : Set ℝ} {γ : ℝ → ℝ³}
    (hγ : IsNonDegenerateCurveOn I γ) {s : ℝ} (hs : s ∈ I) :
    IsRightHandedFrame3 (curveTangentWithin γ I s) (curveBinormalWithin γ I s)
      (-principalNormalWithin γ I s) :=
  have hf := isRightHandedFrame3_frenetWithin hγ hs
  (isRightHandedFrame3_iff _ _ _).mpr ⟨hf.norm_t, hf.norm_b, hf.inner_t_b, hf.cross3_t_b.symm⟩

private lemma hasDerivWithinAt_binormal_unitSpeed {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) (hunit : IsUnitSpeedOn I γ) {s : ℝ}
    (hs : s ∈ I) :
    HasDerivWithinAt (curveBinormalWithin γ I)
      ((-frenetTorsionWithin γ I s) • principalNormalWithin γ I s) I s :=
  (hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn hI hγ hunit hs).2.2


end Helpers

/-! ### 2. Mannheim Curves Characterization and Mate Invariants -/

section MannheimCurves

private lemma mannheim_forward_frame_lemma {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ γbar : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) (hγbar : IsNonDegenerateCurveOn I γbar)
    {e₁ e₂ : ℝ → ℝ³} {c₁ c₂ d₁ d₂ θ : ℝ → ℝ} (hθ_cd : ContDiffOn ℝ ∞ θ I)
    (horth : ∀ s ∈ I, ‖e₁ s‖ = 1 ∧ ‖e₂ s‖ = 1 ∧ ⟪e₁ s, e₂ s⟫ = 0 ∧
      ⟪e₁ s, principalNormalWithin γ I s⟫ = 0 ∧ ⟪e₂ s, principalNormalWithin γ I s⟫ = 0)
    (he₁_d : ∀ s ∈ I, HasDerivWithinAt e₁ (c₁ s • principalNormalWithin γ I s) I s)
    (he₂_d : ∀ s ∈ I, HasDerivWithinAt e₂ (c₂ s • principalNormalWithin γ I s) I s)
    (hdγbar : ∀ s ∈ I, derivWithin γbar I s = d₁ s • e₁ s + d₂ s • e₂ s)
    (hTbar : ∀ s ∈ I,
      curveTangentWithin γbar I s = Real.cos (θ s) • e₁ s - Real.sin (θ s) • e₂ s)
    (hNbar : ∀ s ∈ I,
      principalNormalWithin γbar I s = Real.sin (θ s) • e₁ s + Real.cos (θ s) • e₂ s) :
    ∀ s ∈ I, ‖derivWithin γbar I s‖ * Real.cos (θ s) = d₁ s ∧
        -‖derivWithin γbar I s‖ * Real.sin (θ s) = d₂ s ∧
        d₁ s * Real.sin (θ s) + d₂ s * Real.cos (θ s) = 0 ∧
        Real.cos (θ s) * c₁ s - Real.sin (θ s) * c₂ s = 0 ∧
        derivWithin θ I s ≠ 0 := by
  intro s hs
  have ⟨hn1, hn2, h12, h1N, h2N⟩ := horth s hs
  have h21 : ⟪e₂ s, e₁ s⟫ = 0 := by rw [real_inner_comm, h12]
  have hv_eq : ‖derivWithin γbar I s‖ • (Real.cos (θ s) • e₁ s - Real.sin (θ s) • e₂ s) =
      d₁ s • e₁ s + d₂ s • e₂ s := by
    rw [← hTbar s hs, ← derivWithin_eq_norm_smul_curveTangentWithin hγbar hs, hdγbar s hs]
  have hs1 : ‖derivWithin γbar I s‖ * Real.cos (θ s) = d₁ s := by
    have hin := congrArg (fun v : ℝ³ ↦ ⟪v, e₁ s⟫) hv_eq
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hn1, h21] at hin
    linarith
  have hs2 : -‖derivWithin γbar I s‖ * Real.sin (θ s) = d₂ s := by
    have hin := congrArg (fun v : ℝ³ ↦ ⟪v, e₂ s⟫) hv_eq
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hn2, h12] at hin
    linarith
  have hcs := hasDerivWithinAt_cos_sin_theta
    ((hθ_cd.differentiableOn (by simp)) s hs).hasDerivWithinAt
  have hTbar_d1 := (hasDerivWithinAt_sub' (hasDerivWithinAt_smul' hcs.1 (he₁_d s hs))
    (hasDerivWithinAt_smul' hcs.2 (he₂_d s hs))).congr (fun r hr ↦ hTbar r hr) (hTbar s hs)
  have huniq := (hTbar_d1.derivWithin (hI.uniqueDiffOn s hs)).symm.trans
    ((hasDerivWithinAt_curveTangentWithin hI hγbar hs).derivWithin (hI.uniqueDiffOn s hs))
  rw [hNbar s hs] at huniq
  have hN_in := congrArg (fun v : ℝ³ ↦ ⟪v, principalNormalWithin γ I s⟫) huniq
  have h1_in := congrArg (fun v : ℝ³ ↦ ⟪v, e₁ s⟫) huniq
  have h2_in := congrArg (fun v : ℝ³ ↦ ⟪v, e₂ s⟫) huniq
  have hN1 : ⟪principalNormalWithin γ I s, e₁ s⟫ = 0 := by rw [real_inner_comm, h1N]
  have hN2 : ⟪principalNormalWithin γ I s, e₂ s⟫ = 0 := by rw [real_inner_comm, h2N]
  have hN_norm := (isRightHandedFrame3_frenetWithin hγ hs).inner_n_n
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, h1N, h2N, hN_norm] at hN_in
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hn1, hn2, h12, h21, hN1, hN2, one_pow, mul_one, mul_zero, sub_zero, add_zero,
    zero_add] at h1_in h2_in
  have hθ'_eq : -derivWithin θ I s = ‖derivWithin γbar I s‖ * frenetCurvatureWithin γbar I s := by
    have hsq := Real.sin_sq_add_cos_sq (θ s)
    linear_combination Real.sin (θ s) * h1_in + Real.cos (θ s) * h2_in +
      (derivWithin θ I s + ‖derivWithin γbar I s‖ * frenetCurvatureWithin γbar I s) * hsq
  have hθ'_ne : derivWithin θ I s ≠ 0 := fun h0 ↦ by
    rw [h0, neg_zero] at hθ'_eq
    exact (mul_ne_zero (norm_ne_zero_iff.mpr (hγbar.isRegularCurveWithin.2 s hs))
      (frenetCurvatureWithin_pos hγbar hs).ne') hθ'_eq.symm
  exact ⟨hs1, hs2, by linear_combination -(Real.sin (θ s) * hs1 + Real.cos (θ s) * hs2),
    by linarith, hθ'_ne⟩

private lemma mannheim_forward_params {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ γbar : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) (hunit : IsUnitSpeedOn I γ)
    (hγbar : IsNonDegenerateCurveOn I γbar) (hne : ∃ t ∈ I, γbar t ≠ γ t)
    (hmates : AreMannheimMatesOn I γ γbar) :
    ∃ A : ℝ, A ≠ 0 ∧ ∀ s ∈ I,
      γbar s = γ s + A • principalNormalWithin γ I s ∧
      A * (frenetCurvatureWithin γ I s ^ 2 + frenetTorsionWithin γ I s ^ 2) =
        frenetCurvatureWithin γ I s ∧
      frenetTorsionWithin γ I s *
        (frenetCurvatureWithin γ I s * derivWithin (frenetTorsionWithin γ I) I s -
          derivWithin (frenetCurvatureWithin γ I) I s * frenetTorsionWithin γ I s) ≠ 0 := by
  let κ := frenetCurvatureWithin γ I; let τ := frenetTorsionWithin γ I
  obtain ⟨_, _, lam, hlam, hγbar_eq, hNB_pm⟩ := hmates
  have horth : ∀ s ∈ I, ⟪derivWithin γbar I s, principalNormalWithin γ I s⟫ = 0 := fun s hs ↦ by
    rw [derivWithin_eq_norm_smul_curveTangentWithin hγbar hs, real_inner_smul_left]
    rcases hNB_pm s hs with h | h <;> simp [h]
  obtain ⟨A, hA, hlam_eq⟩ := lam_const_of_normal_mate hI hγ hunit hne hlam hγbar_eq horth
  have hγbar_A : ∀ s ∈ I, γbar s = γ s + A • principalNormalWithin γ I s := fun s hs ↦ by
    rw [hγbar_eq s hs, hlam_eq s hs]
  have hdγbar : ∀ s ∈ I, derivWithin γbar I s =
      (1 - A * κ s) • curveTangentWithin γ I s + (A * τ s) • curveBinormalWithin γ I s :=
    fun s hs ↦ derivWithin_const_normal_mate hI hγ hunit hγbar_A hs
  have hNB_rig := eq_or_neg_const_on_interval hI.isConnected
    (contDiffOn_principalNormalWithin hI hγ).continuousOn
    (contDiffOn_curveBinormalWithin hI hγbar).continuousOn
    (fun s hs ↦ (isRightHandedFrame3_frenetWithin hγ hs).norm_n) hNB_pm
  have hT_cd := contDiffOn_curveTangentWithin hI hγ
  have hB_cd := contDiffOn_curveBinormalWithin hI hγ
  have hTbar_cd := contDiffOn_curveTangentWithin hI hγbar
  have hκ_cd := contDiffOn_frenetCurvatureWithin hI hγ
  have hτ_cd := contDiffOn_frenetTorsionWithin hI hγ
  have htrig : ∃ θ p q : ℝ → ℝ, ∃ σ : ℝ, σ ≠ 0 ∧ ∀ s ∈ I, p s ^ 2 + q s ^ 2 = 1 ∧
      ‖derivWithin γbar I s‖ * p s = -σ * (A * τ s) ∧
      A * τ s * q s + (1 - A * κ s) * p s = 0 ∧ τ s * p s + κ s * q s = 0 ∧
      HasDerivWithinAt p (σ * derivWithin θ I s * q s) I s ∧
      HasDerivWithinAt q (-σ * derivWithin θ I s * p s) I s ∧ derivWithin θ I s ≠ 0 := by
    rcases hNB_rig with hNB_eq | hNB_neg
    · obtain ⟨θ, hθ_cd, hrot⟩ := exists_smooth_frame_rotation_on_interval hI hB_cd hT_cd hTbar_cd
        (fun s hs ↦ isRightHandedFrame3_B_T_N hγ hs)
        (fun s hs ↦ isRightHandedFrame3_frenetWithin hγbar hs) hNB_eq
      have hmf := mannheim_forward_frame_lemma hI hγ hγbar hθ_cd
        (fun r hr ↦ have hf := isRightHandedFrame3_frenetWithin hγ hr
          ⟨hf.norm_b, hf.norm_t, hf.inner_b_t, hf.inner_b_n, hf.inner_t_n⟩)
        (c₁ := fun r ↦ -τ r) (c₂ := κ)
        (fun _ hr ↦ hasDerivWithinAt_binormal_unitSpeed hI hγ hunit hr)
        (fun _ hr ↦ (hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn hI hγ hunit hr).1)
        (fun r hr ↦ by rw [hdγbar r hr, add_comm])
        (fun r hr ↦ (hrot r hr).1) (fun r hr ↦ (hrot r hr).2)
      refine ⟨θ, fun r ↦ Real.cos (θ r), fun r ↦ Real.sin (θ r), -1, by norm_num, fun s hs ↦ ?_⟩
      obtain ⟨h1, _, h3, h4, h5⟩ := hmf s hs
      have hcs := hasDerivWithinAt_cos_sin_theta
        ((hθ_cd.differentiableOn (by simp)) s hs).hasDerivWithinAt
      exact ⟨Real.cos_sq_add_sin_sq (θ s), by linarith, h3, by linarith,
        hcs.1.congr_deriv (by ring), hcs.2.congr_deriv (by ring), h5⟩
    · obtain ⟨θ, hθ_cd, hrot⟩ := exists_smooth_frame_rotation_on_interval hI hT_cd hB_cd hTbar_cd
        (fun s hs ↦ isRightHandedFrame3_T_B_negN hγ hs)
        (fun s hs ↦ isRightHandedFrame3_frenetWithin hγbar hs)
        (fun s hs ↦ by rw [hNB_neg s hs, neg_neg])
      have hmf := mannheim_forward_frame_lemma hI hγ hγbar hθ_cd
        (fun r hr ↦ have hf := isRightHandedFrame3_frenetWithin hγ hr
          ⟨hf.norm_t, hf.norm_b, hf.inner_t_b, hf.inner_t_n, hf.inner_b_n⟩)
        (c₁ := κ) (c₂ := fun r ↦ -τ r)
        (fun _ hr ↦ (hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn hI hγ hunit hr).1)
        (fun _ hr ↦ hasDerivWithinAt_binormal_unitSpeed hI hγ hunit hr)
        hdγbar (fun r hr ↦ (hrot r hr).1) (fun r hr ↦ (hrot r hr).2)
      refine ⟨θ, fun r ↦ Real.sin (θ r), fun r ↦ Real.cos (θ r), 1, one_ne_zero, fun s hs ↦ ?_⟩
      obtain ⟨_, h2, h3, h4, h5⟩ := hmf s hs
      have hcs := hasDerivWithinAt_cos_sin_theta
        ((hθ_cd.differentiableOn (by simp)) s hs).hasDerivWithinAt
      exact ⟨Real.sin_sq_add_cos_sq (θ s), by linarith, by linarith, by linarith,
        hcs.2.congr_deriv (by ring), hcs.1.congr_deriv (by ring), h5⟩
  obtain ⟨θ, p, q, σ, hσ, hdata⟩ := htrig
  refine ⟨A, hA, fun s hs ↦ ⟨hγbar_A s hs, ?_⟩⟩
  have hκ_pos := frenetCurvatureWithin_pos hγ hs
  obtain ⟨hpq1, hp_eq, hrel, hdet, hp_d, hq_d, hθ'⟩ := hdata s hs
  have hpq_ne : p s ≠ 0 ∨ q s ≠ 0 := by by_contra h; push Not at h; nlinarith [hpq1, h.1, h.2]
  have hτs : τ s ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, mul_zero] at hp_eq; rw [h0, zero_mul, zero_add] at hdet
    have hp0 : p s = 0 := (mul_eq_zero.mp hp_eq).resolve_left
      (norm_ne_zero_iff.mpr (hγbar.isRegularCurveWithin.2 s hs))
    have hq0 : q s = 0 := (mul_eq_zero.mp hdet).resolve_left hκ_pos.ne'
    nlinarith [hpq1]
  have hAB : A * (κ s ^ 2 + τ s ^ 2) = κ s := by
    have hp_lin : (A * (κ s ^ 2 + τ s ^ 2) - κ s) * p s = 0 := by
      linear_combination -(κ s * hrel) + A * τ s * hdet
    have hq_lin : (A * (κ s ^ 2 + τ s ^ 2) - κ s) * q s = 0 := by
      linear_combination τ s * hrel - (1 - A * κ s) * hdet
    rcases hpq_ne with hp0 | hq0
    · linarith [(mul_eq_zero.mp hp_lin).resolve_right hp0]
    · linarith [(mul_eq_zero.mp hq_lin).resolve_right hq0]
  have hdiff_zero : ∀ r ∈ I, τ r * p r + κ r * q r = 0 := fun r hr ↦ (hdata r hr).2.2.2.1
  have hκ_d := ((hκ_cd.differentiableOn (by simp)) s hs).hasDerivWithinAt
  have hτ_d := ((hτ_cd.differentiableOn (by simp)) s hs).hasDerivWithinAt
  have hd_sum : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ))
      ((derivWithin τ I s * p s + τ s * (σ * derivWithin θ I s * q s)) +
        (derivWithin κ I s * q s + κ s * (-σ * derivWithin θ I s * p s))) I s :=
    (hasDerivWithinAt_add' (hasDerivWithinAt_mul' hτ_d hp_d)
      (hasDerivWithinAt_mul' hκ_d hq_d)).congr
      (fun r hr ↦ (hdiff_zero r hr).symm) (hdiff_zero s hs).symm
  have h0 : (derivWithin τ I s * p s + τ s * (σ * derivWithin θ I s * q s)) +
      (derivWithin κ I s * q s + κ s * (-σ * derivWithin θ I s * p s)) = 0 := by
    have h := hd_sum.derivWithin (hI.uniqueDiffOn s hs); simp at h; linarith
  have hkt_eq : κ s * derivWithin τ I s - derivWithin κ I s * τ s =
      σ * derivWithin θ I s * (κ s ^ 2 + τ s ^ 2) := by
    have hp_e : (κ s * derivWithin τ I s - derivWithin κ I s * τ s -
        σ * derivWithin θ I s * (κ s ^ 2 + τ s ^ 2)) * p s = 0 := by
      linear_combination κ s * h0 - (derivWithin κ I s + σ * derivWithin θ I s * τ s) * hdet
    have hq_e : (κ s * derivWithin τ I s - derivWithin κ I s * τ s -
        σ * derivWithin θ I s * (κ s ^ 2 + τ s ^ 2)) * q s = 0 := by
      linear_combination -τ s * h0 + (derivWithin τ I s - σ * derivWithin θ I s * κ s) * hdet
    rcases hpq_ne with hp0 | hq0
    · linarith [(mul_eq_zero.mp hp_e).resolve_right hp0]
    · linarith [(mul_eq_zero.mp hq_e).resolve_right hq0]
  have hkt_ne : κ s * derivWithin τ I s - derivWithin κ I s * τ s ≠ 0 := by
    rw [hkt_eq]
    exact mul_ne_zero (mul_ne_zero hσ hθ') (by positivity [sq_pos_iff.mpr hκ_pos.ne'])
  exact ⟨hAB, mul_ne_zero hτs hkt_ne⟩

private lemma mannheim_mate_derivatives {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ γbar : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) (hunit : IsUnitSpeedOn I γ)
    {A : ℝ} (hγbar_eq : ∀ s ∈ I, γbar s = γ s + A • principalNormalWithin γ I s)
    (hAB : ∀ s ∈ I, A * (frenetCurvatureWithin γ I s ^ 2 + frenetTorsionWithin γ I s ^ 2) =
      frenetCurvatureWithin γ I s) {s : ℝ} (hs : s ∈ I) :
    let T := curveTangentWithin γ I; let N := principalNormalWithin γ I
    let Bn := curveBinormalWithin γ I; let κ := frenetCurvatureWithin γ I
    let τ := frenetTorsionWithin γ I; let r := fun u ↦ A * (τ u / κ u)
    let w := fun u ↦ τ u • T u + κ u • Bn u
    let D := fun u ↦ κ u * derivWithin τ I u - derivWithin κ I u * τ u
    derivWithin γbar I s = r s • w s ∧
      cross3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s) =
        (r s ^ 2 * D s) • N s ∧
      tripleProduct3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s)
          (derivWithin (derivWithin (derivWithin γbar I) I) I s) = r s ^ 3 * D s ^ 2 := by
  intro T N Bn κ τ r w D
  have hκ_cd := contDiffOn_frenetCurvatureWithin hI hγ
  have hτ_cd := contDiffOn_frenetTorsionWithin hI hγ
  have hr_cd : ContDiffOn ℝ ∞ r I := contDiffOn_const.mul
    (hτ_cd.div hκ_cd fun u hu ↦ (frenetCurvatureWithin_pos hγ hu).ne')
  have hw_d : ∀ u ∈ I, HasDerivWithinAt w
      (derivWithin τ I u • T u + derivWithin κ I u • Bn u) I u := fun u hu ↦ by
    have hτu := ((hτ_cd.differentiableOn (by simp)) u hu).hasDerivWithinAt
    have hκu := ((hκ_cd.differentiableOn (by simp)) u hu).hasDerivWithinAt
    have hfs := hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn hI hγ hunit hu
    refine ((hasDerivWithinAt_smul' hτu hfs.1).add (hasDerivWithinAt_smul' hκu hfs.2.2)).congr_deriv
      ?_
    simp only [smul_smul]; module
  have hd1_eq : ∀ u ∈ I, derivWithin γbar I u = r u • w u := fun u hu ↦ by
    have hd := derivWithin_const_normal_mate hI hγ hunit hγbar_eq hu
    have hκu : κ u ≠ 0 := (frenetCurvatureWithin_pos hγ hu).ne'
    have h1A : 1 - A * κ u = A * (τ u / κ u) * τ u := by
      have h := hAB u hu; field_simp [hκu]; linarith
    have hAτ : A * τ u = A * (τ u / κ u) * κ u := by field_simp [hκu]
    rw [hd]; dsimp only [r, w]; rw [h1A, hAτ]; simp only [T, Bn, τ, κ, smul_add, smul_smul]
  have hd2_eq : ∀ u ∈ I, derivWithin (derivWithin γbar I) I u =
      derivWithin r I u • w u +
        r u • (derivWithin τ I u • T u + derivWithin κ I u • Bn u) := fun u hu ↦
    hasDerivWithinAt_derivWithin_congr hI hu hd1_eq
      (hasDerivWithinAt_smul' ((hr_cd.differentiableOn (by simp)) u hu).hasDerivWithinAt
        (hw_d u hu))
  have hf := isRightHandedFrame3_frenetWithin hγ hs
  have hcross : cross3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s) =
      (r s ^ 2 * D s) • N s := by
    rw [hd1_eq s hs, hd2_eq s hs, cross3_add_right, cross3_smul_left, cross3_smul_right,
      cross3_self, smul_zero, smul_zero, zero_add, cross3_smul_left, cross3_smul_right]
    dsimp only [w, D]
    rw [cross3_add_left, cross3_add_right, cross3_add_right, cross3_smul_left, cross3_smul_right,
      cross3_smul_left, cross3_smul_right, cross3_smul_left, cross3_smul_right, cross3_smul_left,
      cross3_smul_right, cross3_self, cross3_self, hf.cross3_t_b, hf.cross3_b_t]
    dsimp only [N]; module
  have hτ'_d := (((hτ_cd.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)).differentiableOn
    (by simp)) s hs).hasDerivWithinAt
  have hκ'_d := (((hκ_cd.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)).differentiableOn
    (by simp)) s hs).hasDerivWithinAt
  have hfs := hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn hI hγ hunit hs
  have hw''_d : HasDerivWithinAt (fun u ↦ derivWithin τ I u • T u + derivWithin κ I u • Bn u)
      (derivWithin (derivWithin τ I) I s • T s + derivWithin (derivWithin κ I) I s • Bn s +
        D s • N s) I s := by
    refine (hasDerivWithinAt_add' (hasDerivWithinAt_smul' hτ'_d hfs.1)
      (hasDerivWithinAt_smul' hκ'_d hfs.2.2)).congr_deriv ?_
    dsimp only [D]; simp only [smul_smul]; module
  have hd3s : derivWithin (derivWithin (derivWithin γbar I) I) I s =
      derivWithin (derivWithin r I) I s • w s +
        (2 * derivWithin r I s) • (derivWithin τ I s • T s + derivWithin κ I s • Bn s) +
        r s • (derivWithin (derivWithin τ I) I s • T s +
          derivWithin (derivWithin κ I) I s • Bn s + D s • N s) := by
    refine hasDerivWithinAt_derivWithin_congr hI hs hd2_eq ?_
    have hr'' := (((hr_cd.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)).differentiableOn
      (by simp)) s hs).hasDerivWithinAt
    have hr' := ((hr_cd.differentiableOn (by simp)) s hs).hasDerivWithinAt
    refine (hasDerivWithinAt_add' (hasDerivWithinAt_smul' hr'' (hw_d s hs))
      (hasDerivWithinAt_smul' hr' hw''_d)).congr_deriv ?_
    simp only [smul_add, smul_smul]; module
  have htriple : tripleProduct3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s)
      (derivWithin (derivWithin (derivWithin γbar I) I) I s) = r s ^ 3 * D s ^ 2 := by
    rw [tripleProduct3_eq_inner_cross3_left, hcross, hd3s, real_inner_smul_left, inner_add_right,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    have hwN : ⟪N s, w s⟫ = 0 := by
      dsimp only [w]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hf.inner_n_t, hf.inner_n_b]; ring
    have hw'N : ⟪N s, derivWithin τ I s • T s + derivWithin κ I s • Bn s⟫ = 0 := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hf.inner_n_t,
        hf.inner_n_b]; ring
    have hw''N : ⟪N s, derivWithin (derivWithin τ I) I s • T s +
        derivWithin (derivWithin κ I) I s • Bn s + D s • N s⟫ = D s := by
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, hf.inner_n_t, hf.inner_n_b, hf.inner_n_n]; ring
    rw [hwN, hw'N, hw''N]; ring
  exact ⟨hd1_eq s hs, hcross, htriple⟩

/-- **Characterization of Mannheim curves**: a non-degenerate unit-speed curve `γ` on a
nontrivial interval `I` is a Mannheim curve on `I` if and only if there exists a nonzero constant
`A` such that `A * (κ(s) ^ 2 + τ(s) ^ 2) = κ(s)` and `τ(s) * (κ(s) * τ'(s) - κ'(s) * τ(s)) ≠ 0`
for all `s ∈ I`. -/
theorem mannheim_iff_relation {I : Set ℝ} (hI : IsNontrivialInterval I) {γ : ℝ → ℝ³}
    (hγ : IsNonDegenerateCurveOn I γ) (hunit : IsUnitSpeedOn I γ) :
    IsMannheimCurveOn I γ ↔
      ∃ A ≠ 0, ∀ s ∈ I,
        A * (frenetCurvatureWithin γ I s ^ 2 + frenetTorsionWithin γ I s ^ 2) =
            frenetCurvatureWithin γ I s ∧
          frenetTorsionWithin γ I s *
            (frenetCurvatureWithin γ I s * derivWithin (frenetTorsionWithin γ I) I s -
              derivWithin (frenetCurvatureWithin γ I) I s * frenetTorsionWithin γ I s) ≠ 0 := by
  constructor
  · rintro ⟨γbar, hne, hmates⟩
    obtain ⟨A, hA, hprops⟩ := mannheim_forward_params hI hγ hunit hmates.2.1 hne hmates
    exact ⟨A, hA, fun s hs ↦ (hprops s hs).2⟩
  · rintro ⟨A, hA, hrel⟩
    let γbar : ℝ → ℝ³ := fun s ↦ γ s + A • principalNormalWithin γ I s
    have hγbar_cd : ContDiffOn ℝ ∞ γbar I :=
      hγ.1.add ((contDiffOn_const (c := A)).smul (contDiffOn_principalNormalWithin hI hγ))
    have hγbar_eq : ∀ s ∈ I, γbar s = γ s + A • principalNormalWithin γ I s := fun _ _ ↦ rfl
    have hAB : ∀ s ∈ I, A * (frenetCurvatureWithin γ I s ^ 2 + frenetTorsionWithin γ I s ^ 2) =
        frenetCurvatureWithin γ I s := fun s hs ↦ (hrel s hs).1
    have hγbar_nd : IsNonDegenerateCurveOn I γbar := ⟨hγbar_cd, fun s hs ↦ by
      have ⟨_, hcross, _⟩ := mannheim_mate_derivatives hI hγ hunit hγbar_eq hAB hs
      rw [hcross]
      obtain ⟨hτs, hDs⟩ := mul_ne_zero_iff.mp (hrel s hs).2
      have hr_ne : A * (frenetTorsionWithin γ I s / frenetCurvatureWithin γ I s) ≠ 0 :=
        mul_ne_zero hA (div_ne_zero hτs (frenetCurvatureWithin_pos hγ hs).ne')
      have hN_ne : principalNormalWithin γ I s ≠ 0 := fun h0 ↦ by
        have hn := (isRightHandedFrame3_frenetWithin hγ hs).norm_n
        rw [h0, norm_zero] at hn; norm_num at hn
      exact smul_ne_zero (mul_ne_zero (pow_ne_zero 2 hr_ne) hDs) hN_ne⟩
    obtain ⟨s₀, hs₀⟩ := hI.nonempty
    refine ⟨γbar, ⟨s₀, hs₀, add_smul_principalNormalWithin_ne hγ hs₀ hA⟩, hγ, hγbar_nd,
      fun _ ↦ A, contDiffOn_const, hγbar_eq, fun s hs ↦ ?_⟩
    have ⟨_, hcross, _⟩ := mannheim_mate_derivatives hI hγ hunit hγbar_eq hAB hs
    obtain ⟨hτs, hDs⟩ := mul_ne_zero_iff.mp (hrel s hs).2
    have hc_ne : (A * (frenetTorsionWithin γ I s / frenetCurvatureWithin γ I s)) ^ 2 *
        (frenetCurvatureWithin γ I s * derivWithin (frenetTorsionWithin γ I) I s -
          derivWithin (frenetCurvatureWithin γ I) I s * frenetTorsionWithin γ I s) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hA (div_ne_zero hτs
        (frenetCurvatureWithin_pos hγ hs).ne'))) hDs
    rw [curveBinormalWithin_eq_cross3_deriv, hcross]
    rcases inv_norm_smul_smul_eq_or_neg (isRightHandedFrame3_frenetWithin hγ hs).norm_n hc_ne with
      h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h, neg_neg])

/-- **Curvature and torsion of Mannheim mates**: if `γ, γbar` are non-degenerate Mannheim mates on
`I` with `γ` unit-speed and `γbar(s) = γ(s) + A • N(s)` (`A ≠ 0`), then for all `s ∈ I`,
`κbar(s) = κ(s) * |κ(s) * τ'(s) - κ'(s) * τ(s)| / (|A * τ(s)| * (τ(s) ^ 2 + κ(s) ^ 2) ^ (3 / 2))`
and `τbar(s) = (κ(s) ^ 2 + τ(s) ^ 2) / τ(s)`. -/
theorem mannheimMate_curvature_torsion {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ γbar : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) (hunit : IsUnitSpeedOn I γ)
    (hγbar : IsNonDegenerateCurveOn I γbar) (hmates : AreMannheimMatesOn I γ γbar)
    {A : ℝ} (hA : A ≠ 0) (hγbar_eq : ∀ s ∈ I, γbar s = γ s + A • principalNormalWithin γ I s) :
    ∀ s ∈ I,
      frenetCurvatureWithin γbar I s =
          frenetCurvatureWithin γ I s *
            |frenetCurvatureWithin γ I s * derivWithin (frenetTorsionWithin γ I) I s -
              derivWithin (frenetCurvatureWithin γ I) I s * frenetTorsionWithin γ I s| /
            (|A * frenetTorsionWithin γ I s| *
              (frenetTorsionWithin γ I s ^ 2 + frenetCurvatureWithin γ I s ^ 2) ^
                ((3 : ℝ) / 2)) ∧
        frenetTorsionWithin γbar I s =
          (frenetCurvatureWithin γ I s ^ 2 + frenetTorsionWithin γ I s ^ 2) /
            frenetTorsionWithin γ I s := by
  obtain ⟨s₀, hs₀⟩ := hI.nonempty
  have hne : ∃ t ∈ I, γbar t ≠ γ t := ⟨s₀, hs₀, by
    rw [hγbar_eq s₀ hs₀]; exact add_smul_principalNormalWithin_ne hγ hs₀ hA⟩
  obtain ⟨A', _, hprops⟩ := mannheim_forward_params hI hγ hunit hγbar hne hmates
  have hAA' : A = A' := by
    have heq := (hγbar_eq s₀ hs₀).symm.trans (hprops s₀ hs₀).1
    have h0 : (A - A') • principalNormalWithin γ I s₀ = 0 := by
      have hsub := congrArg (fun v ↦ v - γ s₀) heq
      simpa only [add_sub_cancel_left, sub_smul] using sub_eq_zero.mpr hsub
    have hN0 := (isRightHandedFrame3_frenetWithin hγ hs₀).norm_n
    rcases smul_eq_zero.mp h0 with h | hN
    · linarith
    · rw [hN, norm_zero] at hN0; norm_num at hN0
  subst hAA'
  have hAB : ∀ s ∈ I, A * (frenetCurvatureWithin γ I s ^ 2 + frenetTorsionWithin γ I s ^ 2) =
      frenetCurvatureWithin γ I s := fun s hs ↦ (hprops s hs).2.1
  intro s hs
  obtain ⟨hd1, hcross, htriple⟩ := mannheim_mate_derivatives hI hγ hunit hγbar_eq hAB hs
  obtain ⟨hτs, hDs⟩ := mul_ne_zero_iff.mp (hprops s hs).2.2
  have hκ_pos := frenetCurvatureWithin_pos hγ hs
  have hf := isRightHandedFrame3_frenetWithin hγ hs
  let κs := frenetCurvatureWithin γ I s; let τs := frenetTorsionWithin γ I s
  let Ds := κs * derivWithin (frenetTorsionWithin γ I) I s -
    derivWithin (frenetCurvatureWithin γ I) I s * τs
  let rs := A * (τs / κs)
  have hS_pos : 0 < τs ^ 2 + κs ^ 2 := by positivity [sq_pos_iff.mpr hκ_pos.ne']
  have hsq_pos : 0 < √(τs ^ 2 + κs ^ 2) := Real.sqrt_pos.mpr hS_pos
  have hw_norm : ‖τs • curveTangentWithin γ I s + κs • curveBinormalWithin γ I s‖ =
      √(τs ^ 2 + κs ^ 2) := by
    refine (sq_eq_sq₀ (norm_nonneg _) hsq_pos.le).mp ?_
    rw [Real.sq_sqrt hS_pos.le, ← real_inner_self_eq_norm_sq,
      orthonorm_pair_inner hf.norm_t hf.norm_b hf.inner_t_b τs κs τs κs]; ring
  have hv_bar : ‖derivWithin γbar I s‖ = (|A * τs| / κs) * √(τs ^ 2 + κs ^ 2) := by
    dsimp only at hd1
    rw [hd1, norm_smul, Real.norm_eq_abs, hw_norm, show A * (τs / κs) = A * τs / κs by ring,
      abs_div, abs_of_pos hκ_pos]
  have hw_bar : ‖cross3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s)‖ =
      rs ^ 2 * |Ds| := by
    dsimp only at hcross
    rw [hcross, norm_smul, hf.norm_n, mul_one, Real.norm_eq_abs, abs_mul, abs_sq]
  have hrpow : (τs ^ 2 + κs ^ 2) ^ ((3 : ℝ) / 2) = √(τs ^ 2 + κs ^ 2) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hS_pos.le]; norm_num
  have hκ_bar : frenetCurvatureWithin γbar I s =
      κs * |Ds| / (|A * τs| * (τs ^ 2 + κs ^ 2) ^ ((3 : ℝ) / 2)) := by
    rw [frenetCurvatureWithin_eq_norm_cross3_div, hw_bar, hv_bar, hrpow, mul_pow, div_pow,
      show A ^ 2 * (τs ^ 2 / κs ^ 2) = (A * τs) ^ 2 / κs ^ 2 by ring, ← sq_abs (A * τs)]
    field_simp [hκ_pos.ne', abs_ne_zero.mpr (mul_ne_zero hA hτs), hsq_pos.ne']
  have hr_ne : rs ≠ 0 := mul_ne_zero hA (div_ne_zero hτs hκ_pos.ne')
  have hτ_bar : frenetTorsionWithin γbar I s = (κs ^ 2 + τs ^ 2) / τs := by
    dsimp only at htriple
    have hden : (rs ^ 2 * |Ds|) ^ 2 = rs ^ 4 * Ds ^ 2 := by rw [mul_pow, sq_abs]; ring
    rw [frenetTorsionWithin_eq_tripleProduct3_div hI hγbar hs, htriple, hw_bar, hden]
    change rs ^ 3 * Ds ^ 2 / (rs ^ 4 * Ds ^ 2) = _
    have h1r : rs ^ 3 * Ds ^ 2 / (rs ^ 4 * Ds ^ 2) = 1 / rs := by
      field_simp [hr_ne, hDs]; exact div_self hDs
    rw [h1r]; have hrel := hAB s hs; dsimp only [rs, κs, τs] at hrel ⊢
    field_simp [hA, hτs, hκ_pos.ne']; linarith
  exact ⟨hκ_bar, hτ_bar⟩


end MannheimCurves

/-! ### 3. Mannheim Witnesses -/

section Witnesses

/-- Positive Mannheim witness: the smooth curvature-torsion pair
`κ(s) = cos²(s), τ(s) = cos(s) sin(s)` on `(0, π / 2)` realizes a unit-speed non-degenerate
Mannheim curve on `(0, π / 2)` with offset constant `A = 1`. -/
theorem exists_unitSpeed_isMannheimCurveOn_Ioo :
    ∃ γ : ℝ → ℝ³, IsNonDegenerateCurveOn (Ioo 0 (Real.pi / 2)) γ ∧
      IsUnitSpeedOn (Ioo 0 (Real.pi / 2)) γ ∧
      IsMannheimCurveOn (Ioo 0 (Real.pi / 2)) γ := by
  let I : Set ℝ := Ioo 0 (Real.pi / 2)
  have hI : IsNontrivialInterval I := isNontrivialInterval_Ioo (by positivity)
  let κ : ℝ → ℝ := fun s ↦ Real.cos s ^ 2
  let τ : ℝ → ℝ := fun s ↦ Real.cos s * Real.sin s
  have hκ_cd : ContDiffOn ℝ ∞ κ I := (Real.contDiff_cos.pow 2).contDiffOn
  have hτ_cd : ContDiffOn ℝ ∞ τ I := (Real.contDiff_cos.mul Real.contDiff_sin).contDiffOn
  have hcos_pos : ∀ s ∈ I, 0 < Real.cos s := fun s hs ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
  have hsin_pos : ∀ s ∈ I, 0 < Real.sin s := fun s hs ↦
    Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, Real.pi_pos])
  have hκ_pos : ∀ s ∈ I, 0 < κ s := fun s hs ↦ sq_pos_of_pos (hcos_pos s hs)
  obtain ⟨γ, hnd, hunit, hcurv⟩ :=
    exists_unitSpeed_nonDegenerateCurveOn_of_curvature_torsion hI hκ_cd hτ_cd hκ_pos
  refine ⟨γ, hnd, hunit, (mannheim_iff_relation hI hnd hunit).mpr ⟨1, one_ne_zero, fun s hs ↦ ?_⟩⟩
  have hκ_eq : EqOn (frenetCurvatureWithin γ I) κ I := fun r hr ↦ (hcurv r hr).1
  have hτ_eq : EqOn (frenetTorsionWithin γ I) τ I := fun r hr ↦ (hcurv r hr).2
  have hκ' : derivWithin (frenetCurvatureWithin γ I) I s = -2 * Real.cos s * Real.sin s := by
    have hd : HasDerivAt κ (-2 * Real.cos s * Real.sin s) s :=
      ((Real.hasDerivAt_cos s).pow 2).congr_deriv (by ring)
    exact (hd.hasDerivWithinAt.congr hκ_eq (hκ_eq hs)).derivWithin (hI.uniqueDiffOn s hs)
  have hτ' : derivWithin (frenetTorsionWithin γ I) I s = Real.cos s ^ 2 - Real.sin s ^ 2 := by
    have hd : HasDerivAt τ (Real.cos s ^ 2 - Real.sin s ^ 2) s :=
      ((Real.hasDerivAt_cos s).mul (Real.hasDerivAt_sin s)).congr_deriv (by ring)
    exact (hd.hasDerivWithinAt.congr hτ_eq (hτ_eq hs)).derivWithin (hI.uniqueDiffOn s hs)
  rw [(hcurv s hs).1, (hcurv s hs).2, hκ', hτ']
  refine ⟨?_, ?_⟩
  · dsimp only [κ, τ]; linear_combination Real.cos s ^ 2 * Real.cos_sq_add_sin_sq s
  · have hw : κ s * (Real.cos s ^ 2 - Real.sin s ^ 2) - (-2 * Real.cos s * Real.sin s) * τ s =
        Real.cos s ^ 2 := by
      dsimp only [κ, τ]; linear_combination Real.cos s ^ 2 * Real.cos_sq_add_sin_sq s
    rw [hw]
    exact mul_ne_zero (mul_pos (hcos_pos s hs) (hsin_pos s hs)).ne' (hκ_pos s hs).ne'

/-- Negative Mannheim witness (`τ = 0`): the unit circle `circularHelix 1 0` is not a Mannheim
curve on `Set.univ`. -/
theorem not_isMannheimCurveOn_circularHelix_one_zero :
    ¬ IsMannheimCurveOn univ (circularHelix 1 0) := by
  intro hm
  obtain ⟨A, _, hrel⟩ := (mannheim_iff_relation isNontrivialInterval_univ
    (isNonDegenerateCurveOn_circularHelix zero_lt_one 0)
    (isUnitSpeedOn_circularHelix (r := 1) (h := 0) (by norm_num))).mp hm
  have h0 := (hrel 0 (mem_univ _)).2
  rw [frenetTorsionWithin_univ, frenetTorsion_circularHelix zero_lt_one] at h0; simp at h0

/-- Negative Mannheim witness (`τ ≠ 0` with constant curvature and torsion): the unit-speed
circular helix `circularHelix (3 / 5) (4 / 5)` is not a Mannheim curve on `Set.univ`. -/
theorem not_isMannheimCurveOn_circularHelix_three_fifths_four_fifths :
    ¬ IsMannheimCurveOn univ (circularHelix (3 / 5) (4 / 5)) := by
  intro hm
  obtain ⟨A, _, hrel⟩ := (mannheim_iff_relation isNontrivialInterval_univ
    (isNonDegenerateCurveOn_circularHelix (by norm_num : (0 : ℝ) < 3 / 5) (4 / 5))
    (isUnitSpeedOn_circularHelix (r := 3 / 5) (h := 4 / 5) (by norm_num))).mp hm
  have hκ' : derivWithin (frenetCurvatureWithin (circularHelix (3 / 5) (4 / 5)) univ) univ 0 =
      0 := by
    have hconst : EqOn (frenetCurvatureWithin (circularHelix (3 / 5) (4 / 5)) univ)
        (fun _ ↦ (3 / 5 : ℝ)) univ := fun s _ ↦ by
      rw [frenetCurvatureWithin_univ, frenetCurvature_circularHelix (by norm_num)]; norm_num
    simpa using ((hasDerivWithinAt_const (0 : ℝ) univ (3 / 5 : ℝ)).congr hconst
      (hconst (mem_univ _))).derivWithin (isNontrivialInterval_univ.uniqueDiffOn 0 (mem_univ _))
  have hτ' : derivWithin (frenetTorsionWithin (circularHelix (3 / 5) (4 / 5)) univ) univ 0 = 0 := by
    have hconst : EqOn (frenetTorsionWithin (circularHelix (3 / 5) (4 / 5)) univ)
        (fun _ ↦ (4 / 5 : ℝ)) univ := fun s _ ↦ by
      rw [frenetTorsionWithin_univ, frenetTorsion_circularHelix (by norm_num)]; norm_num
    simpa using ((hasDerivWithinAt_const (0 : ℝ) univ (4 / 5 : ℝ)).congr hconst
      (hconst (mem_univ _))).derivWithin (isNontrivialInterval_univ.uniqueDiffOn 0 (mem_univ _))
  have h0 := (hrel 0 (mem_univ _)).2; rw [hκ', hτ'] at h0; simp at h0


/-- Negative witness: no constant curve on `I` is a Mannheim curve on `I`. -/
theorem not_isMannheimCurveOn_const {I : Set ℝ} (x : ℝ³) :
    ¬ IsMannheimCurveOn I (fun _ ↦ x) := by
  rintro ⟨γbar, ⟨t, ht, hne⟩, _, _, lam, _, hγbar_eq, _⟩
  apply hne; rw [hγbar_eq t ht, principalNormalWithin_const, smul_zero, add_zero]


end Witnesses

end Papers.arxiv_2403_19138
