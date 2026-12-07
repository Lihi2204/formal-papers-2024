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

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bertrand Non-Degenerate Space Curves

Formalization of the Bertrand curve portion of Section 2.2 of Nakatsuyama and Takahashi,
*Bertrand types of regular curves and Bertrand framed curves in the Euclidean 3-space*
(`arXiv:2403.19138v2`), characterizing Bertrand mates among non-degenerate unit-speed space curves
on nontrivial intervals $I \subseteq \mathbb{R}$ without assuming nonvanishing torsion, and
computing the curvature and torsion of Bertrand mates under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_19138.bertrand_iff_linear_relation_of_torsion_ne_zero`,
  `Papers.arxiv_2403_19138.isBertrandCurveOn_of_torsion_eq_zero`,
  `Papers.arxiv_2403_19138.regular_bertrand_equivalent`
- `Papers.arxiv_2403_19138.bertrandMate_curvature_torsion_of_torsion_ne_zero`,
  `Papers.arxiv_2403_19138.bertrandMate_curvature_torsion_of_torsion_eq_zero`,
  `Papers.arxiv_2403_19138.regular_bertrandMate_curvature_torsion`
- `Papers.arxiv_2403_19138.isUnitSpeedOn_circularHelix`,
  `Papers.arxiv_2403_19138.isBertrandCurveOn_circularHelix_three_fifths_four_fifths`,
  `Papers.arxiv_2403_19138.isBertrandCurveOn_circularHelix_one_zero`,
  `Papers.arxiv_2403_19138.isBertrandCurveOn_unitCircle`,
  `Papers.arxiv_2403_19138.not_isBertrandCurveOn_const`

## Source correspondence

Corresponds to `main.tex`, Section 2.2 (`arXiv:2403.19138v2`):
- `\label{regular-Bertrand}`: `AreBertrandMatesOn`, `IsBertrandCurveOn` (in `Defs.lean`).
- `\label{regular-Bertrand-equivalent}`: `regular_bertrand_equivalent`,
  `bertrand_iff_linear_relation_of_torsion_ne_zero`, `isBertrandCurveOn_of_torsion_eq_zero`.
- Unlabelled Proposition (`main.tex`, lines 384–396): `regular_bertrandMate_curvature_torsion`,
  `bertrandMate_curvature_torsion_of_torsion_ne_zero`,
  `bertrandMate_curvature_torsion_of_torsion_eq_zero`.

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

/-! ### 2. Bertrand Curves Characterization and Mate Invariants -/

section BertrandCurves

private lemma bertrand_forward_frame_lemma {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ γbar : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) (hγbar : IsNonDegenerateCurveOn I γbar)
    {e₁ e₂ : ℝ → ℝ³} {c₁ c₂ d₁ d₂ θ : ℝ → ℝ} {sgn : ℝ} (hsgn : sgn ≠ 0)
    (hθ_cd : ContDiffOn ℝ ∞ θ I)
    (horth : ∀ s ∈ I, ‖e₁ s‖ = 1 ∧ ‖e₂ s‖ = 1 ∧ ⟪e₁ s, e₂ s⟫ = 0 ∧
      ⟪e₁ s, principalNormalWithin γ I s⟫ = 0 ∧ ⟪e₂ s, principalNormalWithin γ I s⟫ = 0)
    (he₁_d : ∀ s ∈ I, HasDerivWithinAt e₁ (c₁ s • principalNormalWithin γ I s) I s)
    (he₂_d : ∀ s ∈ I, HasDerivWithinAt e₂ (c₂ s • principalNormalWithin γ I s) I s)
    (hdγbar : ∀ s ∈ I, derivWithin γbar I s = d₁ s • e₁ s + d₂ s • e₂ s)
    (hTbar : ∀ s ∈ I,
      curveTangentWithin γbar I s = Real.sin (θ s) • e₁ s + Real.cos (θ s) • e₂ s)
    (hNbar : ∀ s ∈ I, principalNormalWithin γbar I s = sgn • principalNormalWithin γ I s) :
    ∃ θ₀ : ℝ, ∀ s ∈ I,
      ‖derivWithin γbar I s‖ * Real.sin θ₀ = d₁ s ∧
        ‖derivWithin γbar I s‖ * Real.cos θ₀ = d₂ s ∧
        -d₁ s * Real.cos θ₀ + d₂ s * Real.sin θ₀ = 0 ∧
        Real.sin θ₀ * c₁ s + Real.cos θ₀ * c₂ s ≠ 0 := by
  have hθ_d : ∀ s ∈ I, derivWithin θ I s = 0 := fun s hs ↦ by
    have hcs := hasDerivWithinAt_cos_sin_theta
      ((hθ_cd.differentiableOn (by simp)) s hs).hasDerivWithinAt
    have hTbar_d1 := (hasDerivWithinAt_add' (hasDerivWithinAt_smul' hcs.2 (he₁_d s hs))
      (hasDerivWithinAt_smul' hcs.1 (he₂_d s hs))).congr (fun r hr ↦ hTbar r hr) (hTbar s hs)
    have huniq := (hTbar_d1.derivWithin (hI.uniqueDiffOn s hs)).symm.trans
      ((hasDerivWithinAt_curveTangentWithin hI hγbar hs).derivWithin (hI.uniqueDiffOn s hs))
    rw [hNbar s hs] at huniq
    have ⟨hn1, hn2, h12, h1N, h2N⟩ := horth s hs
    have h21 : ⟪e₂ s, e₁ s⟫ = 0 := by rw [real_inner_comm, h12]
    have hN1 : ⟪principalNormalWithin γ I s, e₁ s⟫ = 0 := by rw [real_inner_comm, h1N]
    have hN2 : ⟪principalNormalWithin γ I s, e₂ s⟫ = 0 := by rw [real_inner_comm, h2N]
    have h1 := congrArg (fun v : ℝ³ ↦ ⟪v, e₁ s⟫) huniq
    have h2 := congrArg (fun v : ℝ³ ↦ ⟪v, e₂ s⟫) huniq
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn1, hn2, h12,
      h21, hN1, hN2, one_pow, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    have hsq := Real.sin_sq_add_cos_sq (θ s)
    linear_combination Real.cos (θ s) * h1 - Real.sin (θ s) * h2 - derivWithin θ I s * hsq
  obtain ⟨s₀, hs₀⟩ := hI.nonempty
  have hθ_const : ∀ s ∈ I, θ s = θ s₀ := fun s hs ↦
    eq_const_of_derivWithin_eq_zero hI (hθ_cd.differentiableOn (by simp)) hθ_d hs hs₀
  refine ⟨θ s₀, fun s hs ↦ ?_⟩
  have ⟨hn1, hn2, h12, h1N, h2N⟩ := horth s hs
  have hv_eq : ‖derivWithin γbar I s‖ • (Real.sin (θ s₀) • e₁ s + Real.cos (θ s₀) • e₂ s) =
      d₁ s • e₁ s + d₂ s • e₂ s := by
    rw [← hθ_const s hs, ← hTbar s hs, ← derivWithin_eq_norm_smul_curveTangentWithin hγbar hs,
      hdγbar s hs]
  have h21 : ⟪e₂ s, e₁ s⟫ = 0 := by rw [real_inner_comm, h12]
  have hs1 : ‖derivWithin γbar I s‖ * Real.sin (θ s₀) = d₁ s := by
    have hin := congrArg (fun v : ℝ³ ↦ ⟪v, e₁ s⟫) hv_eq
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn1, h21] at hin
    linarith
  have hs2 : ‖derivWithin γbar I s‖ * Real.cos (θ s₀) = d₂ s := by
    have hin := congrArg (fun v : ℝ³ ↦ ⟪v, e₂ s⟫) hv_eq
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn2, h12] at hin
    linarith
  refine ⟨hs1, hs2, by linear_combination Real.cos (θ s₀) * hs1 - Real.sin (θ s₀) * hs2, ?_⟩
  have hcs := hasDerivWithinAt_cos_sin_theta
    ((hθ_cd.differentiableOn (by simp)) s hs).hasDerivWithinAt
  have hTbar_d1 := (hasDerivWithinAt_add' (hasDerivWithinAt_smul' hcs.2 (he₁_d s hs))
    (hasDerivWithinAt_smul' hcs.1 (he₂_d s hs))).congr (fun r hr ↦ hTbar r hr) (hTbar s hs)
  have huniq := (hTbar_d1.derivWithin (hI.uniqueDiffOn s hs)).symm.trans
    ((hasDerivWithinAt_curveTangentWithin hI hγbar hs).derivWithin (hI.uniqueDiffOn s hs))
  rw [hNbar s hs, hθ_const s hs, hθ_d s hs] at huniq
  have hN_in := congrArg (fun v : ℝ³ ↦ ⟪v, principalNormalWithin γ I s⟫) huniq
  have hN_norm := (isRightHandedFrame3_frenetWithin hγ hs).inner_n_n
  simp only [inner_add_left, real_inner_smul_left, h1N, h2N, hN_norm] at hN_in
  have hne0 : ‖derivWithin γbar I s‖ * frenetCurvatureWithin γbar I s * sgn ≠ 0 :=
    mul_ne_zero (mul_ne_zero (norm_ne_zero_iff.mpr (hγbar.isRegularCurveWithin.2 s hs))
      (frenetCurvatureWithin_pos hγbar hs).ne') hsgn
  intro h0; apply hne0; linarith

private lemma cross3_bertrand_frame {I : Set ℝ} {γ : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ)
    {s : ℝ} (hs : s ∈ I) (a b : ℝ) :
    cross3 (b • curveTangentWithin γ I s + a • curveBinormalWithin γ I s)
        (principalNormalWithin γ I s) =
      b • curveBinormalWithin γ I s - a • curveTangentWithin γ I s ∧
    ‖b • curveTangentWithin γ I s + a • curveBinormalWithin γ I s‖ ^ 2 = a ^ 2 + b ^ 2 ∧
    ‖b • curveBinormalWithin γ I s - a • curveTangentWithin γ I s‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hf := isRightHandedFrame3_frenetWithin hγ hs
  refine ⟨?_, ?_, ?_⟩
  · rw [cross3_add_left, cross3_smul_left, cross3_smul_left, hf.cross3_t_n, hf.cross3_b_n,
      smul_neg, ← sub_eq_add_neg]
  · rw [← real_inner_self_eq_norm_sq,
      orthonorm_pair_inner hf.norm_t hf.norm_b hf.inner_t_b b a b a]; ring
  · rw [← real_inner_self_eq_norm_sq, sub_eq_add_neg, ← neg_smul,
      orthonorm_pair_inner hf.norm_b hf.norm_t hf.inner_b_t b (-a) b (-a)]; ring

private lemma bertrand_mate_derivatives {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ γbar : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) (hunit : IsUnitSpeedOn I γ)
    {A B : ℝ} (hγbar_eq : ∀ s ∈ I, γbar s = γ s + A • principalNormalWithin γ I s)
    (hAB : ∀ s ∈ I, A * frenetCurvatureWithin γ I s + B * frenetTorsionWithin γ I s = 1)
    {s : ℝ} (hs : s ∈ I) :
    let T := curveTangentWithin γ I; let N := principalNormalWithin γ I
    let Bn := curveBinormalWithin γ I; let κ := frenetCurvatureWithin γ I
    let τ := frenetTorsionWithin γ I; let U := fun r ↦ B • T r + A • Bn r
    let C := fun r ↦ B * κ r - A * τ r
    derivWithin γbar I s = τ s • U s ∧
      derivWithin (derivWithin γbar I) I s = derivWithin τ I s • U s + (τ s * C s) • N s ∧
      cross3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s) =
        (τ s ^ 2 * C s) • (B • Bn s - A • T s) ∧
      tripleProduct3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s)
          (derivWithin (derivWithin (derivWithin γbar I) I) I s) = τ s ^ 3 * C s ^ 2 := by
  intro T N Bn κ τ U C
  have hκ_cd := contDiffOn_frenetCurvatureWithin hI hγ
  have hτ_cd := contDiffOn_frenetTorsionWithin hI hγ
  have hC_cd : ContDiffOn ℝ ∞ C I := (contDiffOn_const.mul hκ_cd).sub (contDiffOn_const.mul hτ_cd)
  have hd1_eq : ∀ r ∈ I, derivWithin γbar I r = τ r • U r := fun r hr ↦ by
    have hd := derivWithin_const_normal_mate hI hγ hunit hγbar_eq hr
    have h1A : 1 - A * κ r = B * τ r := by linarith [hAB r hr]
    rw [h1A] at hd; rw [hd]; dsimp only [U]; simp only [smul_add, smul_smul]; module
  have hU_d : ∀ r ∈ I, HasDerivWithinAt U (C r • N r) I r := fun r hr ↦ by
    have hfs := hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn hI hγ hunit hr
    refine ((hasDerivWithinAt_const_smul' B hfs.1).add
      (hasDerivWithinAt_const_smul' A hfs.2.2)).congr_deriv ?_
    dsimp only [C]; simp only [smul_smul]; module
  have hd2_eq : ∀ r ∈ I, derivWithin (derivWithin γbar I) I r =
      derivWithin τ I r • U r + (τ r * C r) • N r := fun r hr ↦ by
    have hτ_d := ((hτ_cd.differentiableOn (by simp)) r hr).hasDerivWithinAt
    refine hasDerivWithinAt_derivWithin_congr hI hr hd1_eq ?_
    simpa only [smul_smul] using hasDerivWithinAt_smul' hτ_d (hU_d r hr)
  have hd1s := hd1_eq s hs; have hd2s := hd2_eq s hs
  have hcross : cross3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s) =
      (τ s ^ 2 * C s) • (B • Bn s - A • T s) := by
    rw [hd1s, hd2s, cross3_add_right, cross3_smul_left, cross3_smul_right, cross3_self,
      smul_zero, smul_zero, zero_add, cross3_smul_left, cross3_smul_right,
      (cross3_bertrand_frame hγ hs A B).1, smul_smul]
    congr 1; ring
  have hτ' : ContDiffOn ℝ ∞ (derivWithin τ I) I := hτ_cd.derivWithin hI.uniqueDiffOn (by simp)
  have hτ'' := ((hτ'.differentiableOn (by simp)) s hs).hasDerivWithinAt
  have hτC_d := hasDerivWithinAt_mul' ((hτ_cd.differentiableOn (by simp)) s hs).hasDerivWithinAt
    ((hC_cd.differentiableOn (by simp)) s hs).hasDerivWithinAt
  have hfs := hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn hI hγ hunit hs
  have hd3s : derivWithin (derivWithin (derivWithin γbar I) I) I s =
      (derivWithin (derivWithin τ I) I s) • U s +
        (2 * derivWithin τ I s * C s + τ s * derivWithin C I s) • N s +
        (τ s * C s) • (-κ s • T s + τ s • Bn s) := by
    refine hasDerivWithinAt_derivWithin_congr hI hs hd2_eq ?_
    refine (hasDerivWithinAt_add' (hasDerivWithinAt_smul' hτ'' (hU_d s hs))
      (hasDerivWithinAt_smul' hτC_d hfs.2.1)).congr_deriv ?_
    dsimp only [T, Bn, N, κ, τ, C]; simp only [smul_add, smul_smul]; module
  have htriple : tripleProduct3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s)
      (derivWithin (derivWithin (derivWithin γbar I) I) I s) = τ s ^ 3 * C s ^ 2 := by
    have hf := isRightHandedFrame3_frenetWithin hγ hs
    rw [tripleProduct3_eq_inner_cross3_left, hcross, hd3s, real_inner_smul_left, inner_add_right,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    have hU : ⟪B • Bn s - A • T s, U s⟫ = 0 := by
      dsimp only [U]
      rw [sub_eq_add_neg, ← neg_smul, add_comm (B • T s),
        orthonorm_pair_inner hf.norm_b hf.norm_t hf.inner_b_t B (-A) A B]; ring
    have hN : ⟪B • Bn s - A • T s, N s⟫ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hf.inner_b_n, hf.inner_t_n]
      ring
    have hKN : ⟪B • Bn s - A • T s, -κ s • T s + τ s • Bn s⟫ = 1 := by
      rw [sub_eq_add_neg, ← neg_smul, add_comm (-κ s • T s),
        orthonorm_pair_inner hf.norm_b hf.norm_t hf.inner_b_t B (-A) (τ s) (-κ s)]
      linear_combination hAB s hs
    rw [hU, hN, hKN]; ring
  exact ⟨hd1s, hd2s, hcross, htriple⟩

private lemma bertrand_torsion_zero_mate_derivatives {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ γbar : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) (hunit : IsUnitSpeedOn I γ)
    (hτ : ∀ s ∈ I, frenetTorsionWithin γ I s = 0) {A : ℝ}
    (hγbar_eq : ∀ s ∈ I, γbar s = γ s + A • principalNormalWithin γ I s) {s : ℝ} (hs : s ∈ I) :
    let T := curveTangentWithin γ I; let N := principalNormalWithin γ I
    let Bn := curveBinormalWithin γ I; let κ := frenetCurvatureWithin γ I
    derivWithin γbar I s = (1 - A * κ s) • T s ∧
      derivWithin (derivWithin γbar I) I s =
        (-A * derivWithin κ I s) • T s + ((1 - A * κ s) * κ s) • N s ∧
      cross3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s) =
        ((1 - A * κ s) ^ 2 * κ s) • Bn s ∧
      tripleProduct3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s)
          (derivWithin (derivWithin (derivWithin γbar I) I) I s) = 0 := by
  intro T N Bn κ
  have hκ_cd := contDiffOn_frenetCurvatureWithin hI hγ
  have hκ'_cd : ContDiffOn ℝ ∞ (derivWithin κ I) I := hκ_cd.derivWithin hI.uniqueDiffOn (by simp)
  have hd1_eq : ∀ r ∈ I, derivWithin γbar I r = (1 - A * κ r) • T r := fun r hr ↦ by
    have hd := derivWithin_const_normal_mate hI hγ hunit hγbar_eq hr
    rw [hτ r hr, mul_zero, zero_smul, add_zero] at hd; exact hd
  have hd2_eq : ∀ r ∈ I, derivWithin (derivWithin γbar I) I r =
      (-A * derivWithin κ I r) • T r + ((1 - A * κ r) * κ r) • N r := fun r hr ↦ by
    have hκ_d := ((hκ_cd.differentiableOn (by simp)) r hr).hasDerivWithinAt
    have hfs := hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn hI hγ hunit hr
    refine hasDerivWithinAt_derivWithin_congr hI hr hd1_eq ?_
    refine (hasDerivWithinAt_smul' (hasDerivWithinAt_sub' (hasDerivWithinAt_const r I 1)
      (hκ_d.const_mul A)) hfs.1).congr_deriv ?_
    simp only [zero_sub, smul_smul]; module
  have hd1s := hd1_eq s hs; have hd2s := hd2_eq s hs
  have hf := isRightHandedFrame3_frenetWithin hγ hs
  have hcross : cross3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s) =
      ((1 - A * κ s) ^ 2 * κ s) • Bn s := by
    rw [hd1s, hd2s, cross3_add_right, cross3_smul_left, cross3_smul_right, cross3_self,
      smul_zero, smul_zero, zero_add, cross3_smul_left, cross3_smul_right, hf.cross3_t_n,
      smul_smul]
    congr 1; ring
  have hc1_cd : ContDiffOn ℝ ∞ (fun r ↦ -A * derivWithin κ I r) I := contDiffOn_const.mul hκ'_cd
  have hc2_cd : ContDiffOn ℝ ∞ (fun r ↦ (1 - A * κ r) * κ r) I :=
    (contDiffOn_const.sub (contDiffOn_const.mul hκ_cd)).mul hκ_cd
  have hfs := hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn hI hγ hunit hs
  have hd3s : derivWithin (derivWithin (derivWithin γbar I) I) I s =
      (derivWithin (fun r ↦ -A * derivWithin κ I r) I s -
        ((1 - A * κ s) * κ s) * κ s) • T s +
      ((-A * derivWithin κ I s) * κ s + derivWithin (fun r ↦ (1 - A * κ r) * κ r) I s) • N s := by
    refine hasDerivWithinAt_derivWithin_congr hI hs hd2_eq ?_
    have hc1_d := ((hc1_cd.differentiableOn (by simp)) s hs).hasDerivWithinAt
    have hc2_d := ((hc2_cd.differentiableOn (by simp)) s hs).hasDerivWithinAt
    have hNs : HasDerivWithinAt N (-κ s • T s) I s := by
      have h2 := hfs.2.1; rw [hτ s hs, zero_smul, add_zero] at h2; exact h2
    refine (hasDerivWithinAt_add' (hasDerivWithinAt_smul' hc1_d hfs.1)
      (hasDerivWithinAt_smul' hc2_d hNs)).congr_deriv ?_
    simp only [smul_neg, neg_smul, smul_smul]; module
  have htriple : tripleProduct3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s)
      (derivWithin (derivWithin (derivWithin γbar I) I) I s) = 0 := by
    rw [tripleProduct3_eq_inner_cross3_left, hcross, hd3s, real_inner_smul_left, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, hf.inner_b_t, hf.inner_b_n]; ring
  exact ⟨hd1s, hd2s, hcross, htriple⟩

/-- **Characterization of Bertrand curves with nonvanishing torsion**: for a non-degenerate
unit-speed curve `γ` on a nontrivial interval `I` such that `frenetTorsionWithin γ I s₀ ≠ 0` at
some `s₀ ∈ I`, `γ` is a Bertrand curve on `I` if and only if there exist constants `A ≠ 0` and
`B` such that `A * κ(s) + B * τ(s) = 1` and `τ(s) * (B * κ(s) - A * τ(s)) ≠ 0` for all
`s ∈ I`. -/
theorem bertrand_iff_linear_relation_of_torsion_ne_zero {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) (hunit : IsUnitSpeedOn I γ)
    (hτ₀ : ∃ s₀ ∈ I, frenetTorsionWithin γ I s₀ ≠ 0) :
    IsBertrandCurveOn I γ ↔
      ∃ A ≠ 0, ∃ B : ℝ, ∀ s ∈ I,
        A * frenetCurvatureWithin γ I s + B * frenetTorsionWithin γ I s = 1 ∧
          frenetTorsionWithin γ I s *
            (B * frenetCurvatureWithin γ I s - A * frenetTorsionWithin γ I s) ≠ 0 := by
  let κ := frenetCurvatureWithin γ I; let τ := frenetTorsionWithin γ I
  constructor
  · rintro ⟨γbar, hne, _, hγbar, lam, hlam, hγbar_eq, hN_pm⟩
    have horth : ∀ s ∈ I, ⟪derivWithin γbar I s, principalNormalWithin γ I s⟫ = 0 := fun s hs ↦ by
      rw [derivWithin_eq_norm_smul_curveTangentWithin hγbar hs, real_inner_smul_left]
      rcases hN_pm s hs with h | h <;> simp [h]
    obtain ⟨A, hA, hlam_eq⟩ := lam_const_of_normal_mate hI hγ hunit hne hlam hγbar_eq horth
    have hγbar_A : ∀ s ∈ I, γbar s = γ s + A • principalNormalWithin γ I s := fun s hs ↦ by
      rw [hγbar_eq s hs, hlam_eq s hs]
    have hdγbar : ∀ s ∈ I, derivWithin γbar I s =
        (1 - A * κ s) • curveTangentWithin γ I s + (A * τ s) • curveBinormalWithin γ I s :=
      fun s hs ↦ derivWithin_const_normal_mate hI hγ hunit hγbar_A hs
    have hN_rig := eq_or_neg_const_on_interval hI.isConnected
      (contDiffOn_principalNormalWithin hI hγ).continuousOn
      (contDiffOn_principalNormalWithin hI hγbar).continuousOn
      (fun s hs ↦ (isRightHandedFrame3_frenetWithin hγ hs).norm_n) hN_pm
    obtain ⟨s₀, hs₀, hτs₀⟩ := hτ₀
    have hT_cd := contDiffOn_curveTangentWithin hI hγ
    have hB_cd := contDiffOn_curveBinormalWithin hI hγ
    have hBbar_cd := contDiffOn_curveBinormalWithin hI hγbar
    have hpair : ∃ p q : ℝ, ∀ s ∈ I, ‖derivWithin γbar I s‖ * p = A * τ s ∧
        -(A * τ s) * q + (1 - A * κ s) * p = 0 ∧ q * κ s - p * τ s ≠ 0 := by
      rcases hN_rig with hN_eq | hN_neg
      · obtain ⟨θ, hθ_cd, hrot⟩ := exists_smooth_frame_rotation_on_interval hI hB_cd hT_cd hBbar_cd
          (fun s hs ↦ isRightHandedFrame3_B_T_N hγ hs)
          (fun s hs ↦ isRightHandedFrame3_B_T_N hγbar hs) hN_eq
        obtain ⟨θ₀, hθ₀⟩ := bertrand_forward_frame_lemma hI hγ hγbar (sgn := 1) one_ne_zero
          hθ_cd (fun s hs ↦ have hf := isRightHandedFrame3_frenetWithin hγ hs
            ⟨hf.norm_b, hf.norm_t, hf.inner_b_t, hf.inner_b_n, hf.inner_t_n⟩)
          (c₁ := fun r ↦ -τ r) (c₂ := κ)
          (fun _ hs ↦ hasDerivWithinAt_binormal_unitSpeed hI hγ hunit hs)
          (fun _ hs ↦ (hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn hI hγ hunit hs).1)
          (fun s hs ↦ by rw [hdγbar s hs, add_comm])
          (fun s hs ↦ (hrot s hs).2) (fun s hs ↦ by rw [one_smul, hN_eq s hs])
        exact ⟨Real.sin θ₀, Real.cos θ₀, fun s hs ↦
          let ⟨h1, _, h3, h4⟩ := hθ₀ s hs; ⟨h1, h3, by convert h4 using 1; ring⟩⟩
      · obtain ⟨θ, hθ_cd, hrot⟩ := exists_smooth_frame_rotation_on_interval hI hT_cd hB_cd hBbar_cd
          (fun s hs ↦ isRightHandedFrame3_T_B_negN hγ hs)
          (fun s hs ↦ isRightHandedFrame3_B_T_N hγbar hs)
          (fun s hs ↦ by rw [hN_neg s hs, neg_neg])
        obtain ⟨θ₀, hθ₀⟩ := bertrand_forward_frame_lemma hI hγ hγbar (sgn := -1) (by norm_num)
          hθ_cd (fun s hs ↦ have hf := isRightHandedFrame3_frenetWithin hγ hs
            ⟨hf.norm_t, hf.norm_b, hf.inner_t_b, hf.inner_t_n, hf.inner_b_n⟩)
          (c₁ := κ) (c₂ := fun r ↦ -τ r)
          (fun _ hs ↦ (hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn hI hγ hunit hs).1)
          (fun _ hs ↦ hasDerivWithinAt_binormal_unitSpeed hI hγ hunit hs)
          hdγbar (fun s hs ↦ (hrot s hs).2)
          (fun s hs ↦ by rw [hN_neg s hs, neg_one_smul, neg_neg])
        exact ⟨Real.cos θ₀, Real.sin θ₀, fun s hs ↦
          let ⟨_, h2, h3, h4⟩ := hθ₀ s hs; ⟨h2, by linarith, by convert h4 using 1; ring⟩⟩
    obtain ⟨p, q, hpq⟩ := hpair
    have hp0 : p ≠ 0 := fun hp ↦ by
      have h := (hpq s₀ hs₀).1; rw [hp, mul_zero] at h
      exact hτs₀ ((mul_eq_zero.mp h.symm).resolve_left hA)
    refine ⟨A, hA, A * q / p, fun s hs ↦ ?_⟩
    obtain ⟨hp_s, hrel, hne_s⟩ := hpq s hs
    have hAB : A * κ s + (A * q / p) * τ s = 1 := by field_simp [hp0]; linarith
    have hτs : τ s ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hp_s
      exact (mul_ne_zero (norm_ne_zero_iff.mpr (hγbar.isRegularCurveWithin.2 s hs)) hp0) hp_s
    have hdiff : A * q / p * κ s - A * τ s ≠ 0 := fun h0 ↦ by
      apply hne_s
      have hlin : q * κ s - p * τ s = p / A * (A * q / p * κ s - A * τ s) := by
        field_simp [hA, hp0]
      rw [hlin, h0, mul_zero]
    exact ⟨hAB, mul_ne_zero hτs hdiff⟩
  · rintro ⟨A, hA, B, hrel⟩
    let γbar : ℝ → ℝ³ := fun s ↦ γ s + A • principalNormalWithin γ I s
    have hγbar_cd : ContDiffOn ℝ ∞ γbar I :=
      hγ.1.add ((contDiffOn_const (c := A)).smul (contDiffOn_principalNormalWithin hI hγ))
    have hγbar_eq : ∀ s ∈ I, γbar s = γ s + A • principalNormalWithin γ I s := fun _ _ ↦ rfl
    have hAB : ∀ s ∈ I, A * κ s + B * τ s = 1 := fun s hs ↦ (hrel s hs).1
    have hγbar_nd : IsNonDegenerateCurveOn I γbar := ⟨hγbar_cd, fun s hs ↦ by
      have ⟨_, _, hcross, _⟩ := bertrand_mate_derivatives hI hγ hunit hγbar_eq hAB hs
      rw [hcross]
      obtain ⟨hτs, hCs⟩ := mul_ne_zero_iff.mp (hrel s hs).2
      have hvec : B • curveBinormalWithin γ I s - A • curveTangentWithin γ I s ≠ 0 := fun h0 ↦ by
        have hn := (cross3_bertrand_frame hγ hs A B).2.2
        rw [h0, norm_zero, zero_pow two_ne_zero] at hn
        nlinarith [sq_pos_iff.mpr hA, sq_nonneg B]
      exact smul_ne_zero (mul_ne_zero (pow_ne_zero 2 hτs) hCs) hvec⟩
    obtain ⟨s₀, hs₀⟩ := hI.nonempty
    refine ⟨γbar, ⟨s₀, hs₀, add_smul_principalNormalWithin_ne hγ hs₀ hA⟩, hγ, hγbar_nd,
      fun _ ↦ A, contDiffOn_const, hγbar_eq, fun s hs ↦ ?_⟩
    obtain ⟨hd1, hd2, _, _⟩ := bertrand_mate_derivatives hI hγ hunit hγbar_eq hAB hs
    obtain ⟨hτs, _⟩ := mul_ne_zero_iff.mp (hrel s hs).2
    have hf := isRightHandedFrame3_frenetWithin hγ hs
    have horth : ⟪principalNormalWithin γ I s, derivWithin γbar I s⟫ = 0 := by
      rw [hd1, real_inner_smul_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, hf.inner_n_t, hf.inner_n_b]; ring
    have h2 : derivWithin (derivWithin γbar I) I s =
        (derivWithin τ I s / τ s) • derivWithin γbar I s +
          (τ s * (B * κ s - A * τ s)) • principalNormalWithin γ I s := by
      rw [hd1, hd2, smul_smul, div_mul_cancel₀ _ hτs]
    exact principalNormalWithin_eq_or_neg_of_decomp (hγbar_nd.isRegularCurveWithin.2 s hs)
      hf.norm_n horth (hrel s hs).2 h2

/-- **Bertrand curves with identically vanishing torsion**: every non-degenerate unit-speed curve
on a nontrivial interval `I` whose torsion vanishes identically on `I` is a Bertrand curve on `I`.
-/
theorem isBertrandCurveOn_of_torsion_eq_zero {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) (hunit : IsUnitSpeedOn I γ)
    (hτ : ∀ s ∈ I, frenetTorsionWithin γ I s = 0) :
    IsBertrandCurveOn I γ := by
  let γbar : ℝ → ℝ³ := fun s ↦ γ s + (-1 : ℝ) • principalNormalWithin γ I s
  have hγbar_cd : ContDiffOn ℝ ∞ γbar I :=
    hγ.1.add ((contDiffOn_const (c := (-1 : ℝ))).smul (contDiffOn_principalNormalWithin hI hγ))
  have hγbar_eq : ∀ s ∈ I, γbar s = γ s + (-1 : ℝ) • principalNormalWithin γ I s := fun _ _ ↦ rfl
  have h1κ : ∀ s ∈ I, 1 - (-1 : ℝ) * frenetCurvatureWithin γ I s ≠ 0 := fun s hs ↦ by
    linarith [frenetCurvatureWithin_pos hγ hs]
  have hγbar_nd : IsNonDegenerateCurveOn I γbar := ⟨hγbar_cd, fun s hs ↦ by
    have ⟨_, _, hcross, _⟩ := bertrand_torsion_zero_mate_derivatives hI hγ hunit hτ hγbar_eq hs
    rw [hcross]
    have hB0 : curveBinormalWithin γ I s ≠ 0 := fun h0 ↦ by
      have hn := (isRightHandedFrame3_frenetWithin hγ hs).norm_b
      rw [h0, norm_zero] at hn; norm_num at hn
    exact smul_ne_zero (mul_ne_zero (pow_ne_zero 2 (h1κ s hs))
      (frenetCurvatureWithin_pos hγ hs).ne') hB0⟩
  obtain ⟨s₀, hs₀⟩ := hI.nonempty
  refine ⟨γbar, ⟨s₀, hs₀, add_smul_principalNormalWithin_ne hγ hs₀ (by norm_num)⟩, hγ, hγbar_nd,
    fun _ ↦ -1, contDiffOn_const, hγbar_eq, fun s hs ↦ ?_⟩
  obtain ⟨hd1, hd2, _, _⟩ := bertrand_torsion_zero_mate_derivatives hI hγ hunit hτ hγbar_eq hs
  have hf := isRightHandedFrame3_frenetWithin hγ hs
  have horth : ⟪principalNormalWithin γ I s, derivWithin γbar I s⟫ = 0 := by
    rw [hd1, real_inner_smul_right, hf.inner_n_t, mul_zero]
  have h2 : derivWithin (derivWithin γbar I) I s =
      (-((-1 : ℝ) * derivWithin (frenetCurvatureWithin γ I) I s) /
        (1 - (-1 : ℝ) * frenetCurvatureWithin γ I s)) • derivWithin γbar I s +
      ((1 - (-1 : ℝ) * frenetCurvatureWithin γ I s) * frenetCurvatureWithin γ I s) •
        principalNormalWithin γ I s := by
    rw [hd1, hd2, smul_smul, div_mul_cancel₀ _ (h1κ s hs)]
    congr 2; ring
  exact principalNormalWithin_eq_or_neg_of_decomp (hγbar_nd.isRegularCurveWithin.2 s hs)
    hf.norm_n horth (mul_ne_zero (h1κ s hs) (frenetCurvatureWithin_pos hγ hs).ne') h2

/-- **Characterization of regular Bertrand curves**: for a non-degenerate unit-speed curve `γ` on
a nontrivial interval `I`, (1) if `frenetTorsionWithin γ I s₀ ≠ 0` at some `s₀ ∈ I`, then `γ` is
a Bertrand curve on `I` iff there exist `A ≠ 0` and `B` with `A * κ + B * τ = 1` and
`τ * (B * κ - A * τ) ≠ 0` on `I`; (2) if `τ = 0` identically on `I`, then `γ` is a Bertrand curve
on `I`. -/
theorem regular_bertrand_equivalent {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) (hunit : IsUnitSpeedOn I γ) :
    ((∃ s₀ ∈ I, frenetTorsionWithin γ I s₀ ≠ 0) →
      (IsBertrandCurveOn I γ ↔
        ∃ A ≠ 0, ∃ B : ℝ, ∀ s ∈ I,
          A * frenetCurvatureWithin γ I s + B * frenetTorsionWithin γ I s = 1 ∧
            frenetTorsionWithin γ I s *
              (B * frenetCurvatureWithin γ I s - A * frenetTorsionWithin γ I s) ≠ 0)) ∧
    ((∀ s ∈ I, frenetTorsionWithin γ I s = 0) → IsBertrandCurveOn I γ) :=
  ⟨bertrand_iff_linear_relation_of_torsion_ne_zero hI hγ hunit,
   isBertrandCurveOn_of_torsion_eq_zero hI hγ hunit⟩

/-- **Curvature and torsion of Bertrand mates (nonvanishing torsion)**: if `γ, γbar` are
non-degenerate on `I` with `γ` unit-speed, `γbar(s) = γ(s) + A • N(s)`, and
`A * κ(s) + B * τ(s) = 1` on `I` with `A ≠ 0`, then on `I`
`κbar(s) = |B * κ(s) - A * τ(s)| / ((A ^ 2 + B ^ 2) * |τ(s)|)` and
`τbar(s) = 1 / ((A ^ 2 + B ^ 2) * τ(s))`. -/
theorem bertrandMate_curvature_torsion_of_torsion_ne_zero {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ γbar : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) (hunit : IsUnitSpeedOn I γ)
    (hγbar : IsNonDegenerateCurveOn I γbar) {A B : ℝ} (hA : A ≠ 0)
    (hγbar_eq : ∀ s ∈ I, γbar s = γ s + A • principalNormalWithin γ I s)
    (hAB : ∀ s ∈ I, A * frenetCurvatureWithin γ I s + B * frenetTorsionWithin γ I s = 1) :
    ∀ s ∈ I,
      frenetCurvatureWithin γbar I s =
          |B * frenetCurvatureWithin γ I s - A * frenetTorsionWithin γ I s| /
            ((A ^ 2 + B ^ 2) * |frenetTorsionWithin γ I s|) ∧
        frenetTorsionWithin γbar I s =
          1 / ((A ^ 2 + B ^ 2) * frenetTorsionWithin γ I s) := by
  intro s hs
  let κs := frenetCurvatureWithin γ I s; let τs := frenetTorsionWithin γ I s
  obtain ⟨hd1, _, hcross, htriple⟩ := bertrand_mate_derivatives hI hγ hunit hγbar_eq hAB hs
  have hτs : τs ≠ 0 := fun h0 ↦ hγbar.isRegularCurveWithin.2 s hs (by
    change frenetTorsionWithin γ I s = 0 at h0; rw [hd1, h0, zero_smul])
  have hCs : B * κs - A * τs ≠ 0 := fun h0 ↦
    hγbar.2 s hs (by dsimp only at hcross; rw [hcross, h0, mul_zero, zero_smul])
  have hAB_pos : 0 < A ^ 2 + B ^ 2 := by positivity [sq_pos_iff.mpr hA]
  have hsq_pos : 0 < √(A ^ 2 + B ^ 2) := Real.sqrt_pos.mpr hAB_pos
  have ⟨_, hnormU, hnormV⟩ := cross3_bertrand_frame hγ hs A B
  have hv_bar : ‖derivWithin γbar I s‖ = |τs| * √(A ^ 2 + B ^ 2) := by
    rw [hd1, norm_smul, Real.norm_eq_abs]; congr 1
    exact (sq_eq_sq₀ (norm_nonneg _) hsq_pos.le).mp (by rw [Real.sq_sqrt hAB_pos.le, hnormU])
  have hw_bar : ‖cross3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s)‖ =
      τs ^ 2 * |B * κs - A * τs| * √(A ^ 2 + B ^ 2) := by
    rw [hcross, norm_smul, Real.norm_eq_abs, abs_mul, abs_sq]; congr 1
    exact (sq_eq_sq₀ (norm_nonneg _) hsq_pos.le).mp (by rw [Real.sq_sqrt hAB_pos.le, hnormV])
  have hsq3 : √(A ^ 2 + B ^ 2) ^ 3 = (A ^ 2 + B ^ 2) * √(A ^ 2 + B ^ 2) := by
    rw [pow_succ, Real.sq_sqrt hAB_pos.le]
  have hκ_bar : frenetCurvatureWithin γbar I s = |B * κs - A * τs| / ((A ^ 2 + B ^ 2) * |τs|) := by
    rw [frenetCurvatureWithin_eq_norm_cross3_div, hw_bar, hv_bar, mul_pow, hsq3]
    field_simp [abs_ne_zero.mpr hτs, hsq_pos.ne', hAB_pos.ne']
    rw [sq_abs]; ring
  have hτ_bar : frenetTorsionWithin γbar I s = 1 / ((A ^ 2 + B ^ 2) * τs) := by
    have hw_sq : (τs ^ 2 * |B * κs - A * τs| * √(A ^ 2 + B ^ 2)) ^ 2 =
        τs ^ 4 * (B * κs - A * τs) ^ 2 * (A ^ 2 + B ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hAB_pos.le, sq_abs]; ring
    rw [frenetTorsionWithin_eq_tripleProduct3_div hI hγbar hs, htriple, hw_bar, hw_sq]
    field_simp [hτs, hCs, hAB_pos.ne']
    dsimp only [κs, τs]; ring
  exact ⟨hκ_bar, hτ_bar⟩

/-- **Curvature and torsion of Bertrand mates (vanishing torsion)**: if `γ, γbar` are
non-degenerate on `I` with `γ` unit-speed, `τ(s) = 0` on `I`, and `γbar(s) = γ(s) + A • N(s)` on
`I`, then on `I` `κbar(s) = κ(s) / |1 - A * κ(s)|` and `τbar(s) = 0`. -/
theorem bertrandMate_curvature_torsion_of_torsion_eq_zero {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ γbar : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) (hunit : IsUnitSpeedOn I γ)
    (hγbar : IsNonDegenerateCurveOn I γbar) (hτ : ∀ s ∈ I, frenetTorsionWithin γ I s = 0)
    {A : ℝ} (hγbar_eq : ∀ s ∈ I, γbar s = γ s + A • principalNormalWithin γ I s) :
    ∀ s ∈ I,
      frenetCurvatureWithin γbar I s =
          frenetCurvatureWithin γ I s / |1 - A * frenetCurvatureWithin γ I s| ∧
        frenetTorsionWithin γbar I s = 0 := by
  intro s hs
  obtain ⟨hd1, _, hcross, htriple⟩ :=
    bertrand_torsion_zero_mate_derivatives hI hγ hunit hτ hγbar_eq hs
  have hf := isRightHandedFrame3_frenetWithin hγ hs
  have h1A : 1 - A * frenetCurvatureWithin γ I s ≠ 0 := fun h0 ↦
    hγbar.isRegularCurveWithin.2 s hs (by rw [hd1, h0, zero_smul])
  have hκ_pos := frenetCurvatureWithin_pos hγ hs
  have hv_bar : ‖derivWithin γbar I s‖ = |1 - A * frenetCurvatureWithin γ I s| := by
    rw [hd1, norm_smul, hf.norm_t, mul_one, Real.norm_eq_abs]
  have hw_bar : ‖cross3 (derivWithin γbar I s) (derivWithin (derivWithin γbar I) I s)‖ =
      (1 - A * frenetCurvatureWithin γ I s) ^ 2 * frenetCurvatureWithin γ I s := by
    rw [hcross, norm_smul, hf.norm_b, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) hκ_pos.le)]
  have hκ_bar : frenetCurvatureWithin γbar I s =
      frenetCurvatureWithin γ I s / |1 - A * frenetCurvatureWithin γ I s| := by
    rw [frenetCurvatureWithin_eq_norm_cross3_div, hw_bar, hv_bar,
      ← sq_abs (1 - A * frenetCurvatureWithin γ I s)]
    field_simp [abs_ne_zero.mpr h1A]
  have hτ_bar : frenetTorsionWithin γbar I s = 0 := by
    rw [frenetTorsionWithin_eq_tripleProduct3_div hI hγbar hs, htriple, zero_div]
  exact ⟨hκ_bar, hτ_bar⟩

/-- **Curvature and torsion of Bertrand mates**: if `γ, γbar` are non-degenerate on `I` with `γ`
unit-speed, then (1) when `τ(s₀) ≠ 0` at some `s₀ ∈ I` and `γ, γbar` are Bertrand mates with
`γbar(s) = γ(s) + A • N(s)` (`A ≠ 0`) and `A * κ(s) + B * τ(s) = 1` on `I`,
`κbar(s) = |B * κ(s) - A * τ(s)| / ((A ^ 2 + B ^ 2) * |τ(s)|)` and
`τbar(s) = 1 / ((A ^ 2 + B ^ 2) * τ(s))`; (2) when `τ(s) = 0` on `I` and `γ, γbar` are Bertrand
mates with `γbar(s) = γ(s) + A • N(s)` (`A ≠ 0`) and `1 - A * κ(s) ≠ 0` on `I`,
`κbar(s) = κ(s) / |1 - A * κ(s)|` and `τbar(s) = 0`. -/
theorem regular_bertrandMate_curvature_torsion {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ γbar : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) (hunit : IsUnitSpeedOn I γ)
    (hγbar : IsNonDegenerateCurveOn I γbar) :
    ((∃ s₀ ∈ I, frenetTorsionWithin γ I s₀ ≠ 0) →
      ∀ {A B : ℝ}, A ≠ 0 →
        AreBertrandMatesOn I γ γbar →
        (∀ s ∈ I, γbar s = γ s + A • principalNormalWithin γ I s) →
        (∀ s ∈ I, A * frenetCurvatureWithin γ I s + B * frenetTorsionWithin γ I s = 1) →
        ∀ s ∈ I,
          frenetCurvatureWithin γbar I s =
              |B * frenetCurvatureWithin γ I s - A * frenetTorsionWithin γ I s| /
                ((A ^ 2 + B ^ 2) * |frenetTorsionWithin γ I s|) ∧
            frenetTorsionWithin γbar I s =
              1 / ((A ^ 2 + B ^ 2) * frenetTorsionWithin γ I s)) ∧
    ((∀ s ∈ I, frenetTorsionWithin γ I s = 0) →
      ∀ {A : ℝ}, A ≠ 0 →
        AreBertrandMatesOn I γ γbar →
        (∀ s ∈ I, γbar s = γ s + A • principalNormalWithin γ I s) →
        (∀ s ∈ I, 1 - A * frenetCurvatureWithin γ I s ≠ 0) →
        ∀ s ∈ I,
          frenetCurvatureWithin γbar I s =
              frenetCurvatureWithin γ I s / |1 - A * frenetCurvatureWithin γ I s| ∧
            frenetTorsionWithin γbar I s = 0) :=
  ⟨fun _ _ _ hA _ hγbar_eq hAB ↦
    bertrandMate_curvature_torsion_of_torsion_ne_zero hI hγ hunit hγbar hA hγbar_eq hAB,
   fun hτ _ _ _ hγbar_eq _ ↦
    bertrandMate_curvature_torsion_of_torsion_eq_zero hI hγ hunit hγbar hτ hγbar_eq⟩

end BertrandCurves

/-! ### 3. Bertrand Intended-Domain Witnesses -/

section Witnesses

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> [exact h₀; exact h₁; exact h₂]

/-- A circular helix `circularHelix r h` with `r ^ 2 + h ^ 2 = 1` has unit speed on `Set.univ`. -/
theorem isUnitSpeedOn_circularHelix {r h : ℝ} (hrh : r ^ 2 + h ^ 2 = 1) :
    IsUnitSpeedOn univ (circularHelix r h) := fun s _ ↦ by
  have hd : derivWithin (circularHelix r h) univ s =
      toLp 2 ![-r * Real.sin s, r * Real.cos s, h] := by
    rw [derivWithin_univ, show circularHelix r h = _ from funext (circularHelix_def r h)]
    exact (hasDerivAt_vec3 (((Real.hasDerivAt_cos s).const_mul r).congr_deriv (by ring))
      (((Real.hasDerivAt_sin s).const_mul r).congr_deriv (by ring))
      (((hasDerivAt_id' s).const_mul h).congr_deriv (by ring))).deriv
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, ← real_inner_self_eq_norm_sq, hd, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_comm, ofLp_toLp, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq s + hrh

/-- Positive `τ ≠ 0` witness: the unit-speed circular helix `circularHelix (3 / 5) (4 / 5)` is a
non-degenerate Bertrand curve on `Set.univ` with nonvanishing torsion `4 / 5`. -/
theorem isBertrandCurveOn_circularHelix_three_fifths_four_fifths :
    IsBertrandCurveOn univ (circularHelix (3 / 5) (4 / 5)) := by
  have hnd := isNonDegenerateCurveOn_circularHelix (by norm_num : (0 : ℝ) < 3 / 5) (4 / 5)
  have hunit := isUnitSpeedOn_circularHelix (r := 3 / 5) (h := 4 / 5) (by norm_num)
  have hκ : ∀ s ∈ (univ : Set ℝ),
      frenetCurvatureWithin (circularHelix (3 / 5) (4 / 5)) univ s = 3 / 5 := fun s _ ↦ by
    rw [frenetCurvatureWithin_univ, frenetCurvature_circularHelix (by norm_num)]; norm_num
  have hτ : ∀ s ∈ (univ : Set ℝ),
      frenetTorsionWithin (circularHelix (3 / 5) (4 / 5)) univ s = 4 / 5 := fun s _ ↦ by
    rw [frenetTorsionWithin_univ, frenetTorsion_circularHelix (by norm_num)]; norm_num
  refine (bertrand_iff_linear_relation_of_torsion_ne_zero isNontrivialInterval_univ hnd hunit
    ⟨0, mem_univ _, by rw [hτ 0 (mem_univ _)]; norm_num⟩).mpr ?_
  refine ⟨1, one_ne_zero, 1 / 2, fun s hs ↦ ?_⟩
  rw [hκ s hs, hτ s hs]; constructor <;> norm_num

/-- Positive `τ = 0` witness: the unit circle `circularHelix 1 0` is a non-degenerate Bertrand
curve on `Set.univ` with identically vanishing torsion. -/
theorem isBertrandCurveOn_circularHelix_one_zero :
    IsBertrandCurveOn univ (circularHelix 1 0) :=
  isBertrandCurveOn_of_torsion_eq_zero isNontrivialInterval_univ
    (isNonDegenerateCurveOn_circularHelix zero_lt_one 0)
    (isUnitSpeedOn_circularHelix (r := 1) (h := 0) (by norm_num))
    fun s _ ↦ by rw [frenetTorsionWithin_univ, frenetTorsion_circularHelix zero_lt_one]; norm_num

/-- Positive `τ = 0` witness on `(cos s, sin s, 0)`: the unit circle in the `xy`-plane is a
Bertrand curve on `Set.univ`. -/
theorem isBertrandCurveOn_unitCircle :
    IsBertrandCurveOn univ (fun s ↦ (toLp 2 ![Real.cos s, Real.sin s, 0] : ℝ³)) := by
  have heq : (fun s ↦ (toLp 2 ![Real.cos s, Real.sin s, 0] : ℝ³)) = circularHelix 1 0 :=
    funext fun s ↦ by simp [circularHelix_def]
  rw [heq]; exact isBertrandCurveOn_circularHelix_one_zero


/-- Negative witness: no constant curve on `I` is a Bertrand curve on `I`. -/
theorem not_isBertrandCurveOn_const {I : Set ℝ} (x : ℝ³) :
    ¬ IsBertrandCurveOn I (fun _ ↦ x) := by
  rintro ⟨γbar, ⟨t, ht, hne⟩, _, _, lam, _, hγbar_eq, _⟩
  apply hne; rw [hγbar_eq t ht, principalNormalWithin_const, smul_zero, add_zero]


end Witnesses

end Papers.arxiv_2403_19138
