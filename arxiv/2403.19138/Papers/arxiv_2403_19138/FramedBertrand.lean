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
# Framed Curves, Adapted Frames, and Bertrand / Mannheim Framed Curves

Sections 2.3 and 2.4 of Nakatsuyama and Takahashi, *Bertrand types of regular curves and Bertrand
framed curves in the Euclidean 3-space* (`arXiv:2403.19138v2`), formalized on canonical Euclidean
3-space (`EuclideanSpace ℝ (Fin 3)`) and `InnerProductGeometry.IsFramedCurveOn` carriers under
standard Lean axioms:

- **Section 2.3**: framed base curves from non-degenerate regular
  curves and singular framed curves, existence and congruence uniqueness for framed curves,
  normal-plane rotations and Bishop-type adapted frame existence, Frenet equations, and curvatures,
  and curvature transformation under normal-frame swap `(ν₁, ν₂) ↦ (ν₂, ν₁)`.
- **Section 2.4**:
  curvature characterizations of Bertrand and Mannheim framed curves, curvature formulas for a
  framed Bertrand mate, equivalence between Bertrand and Mannheim framed curves via normal-frame
  swap, bridges to `(ν₁, ν₁bar)` and `(ν₁, ν₂bar)` Bertrand framed types, and non-vacuity
  witnesses.

## Main declarations

- `Papers.arxiv_2403_19138.isFramedCurveOn_frenetWithin`,
  `Papers.arxiv_2403_19138.isFramedBaseCurveOn_of_isNonDegenerateCurveOn`,
  `Papers.arxiv_2403_19138.isFramedBaseCurveOn_singularFramedBase`,
  `Papers.arxiv_2403_19138.exists_framedCurve_of_curvatures`,
  `Papers.arxiv_2403_19138.isFramedCongruentOn_iff_curvatures_eq`
- `Papers.arxiv_2403_19138.exists_adaptedFramedCurve_of_isFramedCurveOn`,
  `Papers.arxiv_2403_19138.rotatedFrame_derivWithin`,
  `Papers.arxiv_2403_19138.adaptedFrame_frenet_and_curvatures`,
  `Papers.arxiv_2403_19138.framedCurve_swap_curvatures`
- `Papers.arxiv_2403_19138.isFramedBertrandCurveOn_iff_curvature_relation`,
  `Papers.arxiv_2403_19138.framedBertrandMate_curvatures`,
  `Papers.arxiv_2403_19138.exists_framedBertrandMatesOn_helix`,
  `Papers.arxiv_2403_19138.not_areFramedBertrandMatesOn_of_nu2bar_eq_nu1`,
  `Papers.arxiv_2403_19138.exists_mannheim_frame_refuting_printed_bertrand_curvature`
- `Papers.arxiv_2403_19138.isFramedMannheimCurveOn_iff_curvature_relation`,
  `Papers.arxiv_2403_19138.areFramedBertrandMatesOn_iff_areFramedMannheimMatesOn_swap`,
  `Papers.arxiv_2403_19138.isFramedBertrandCurveOn_iff_isFramedMannheimCurveOn`,
  `Papers.arxiv_2403_19138.isFramedBertrandTypeOn_nu1_nu1_iff_isFramedBertrandCurveOn`,
  `Papers.arxiv_2403_19138.isFramedBertrandTypeOn_nu1_nu2_iff_isFramedMannheimCurveOn`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.19138v2`):
- `\label{framed.curve}`: `isFramedCurveOn_frenetWithin`,
  `isFramedBaseCurveOn_of_isNonDegenerateCurveOn`, `isFramedBaseCurveOn_singularFramedBase`
- `\label{existence.framed}`: `exists_framedCurve_of_curvatures` (recalling
  `InnerProductGeometry.exists_isFramedCurveOn_of_curvatures`)
- `\label{uniqueness.framed}`: `isFramedCongruentOn_iff_curvatures_eq` (recalling
  `InnerProductGeometry.isFramedCongruentOn_iff_curvatures_eq`)
- `\label{adapted-frame}`: `exists_adaptedFramedCurve_of_isFramedCurveOn` (recalling
  `InnerProductGeometry.exists_adaptedFramedCurve`), `rotatedFrame_derivWithin`,
  `adaptedFrame_frenet_and_curvatures`
- `\label{change-frame}`: `framedCurve_swap_curvatures`
- `\label{framed-Bertrand-equivalent}`: `isFramedBertrandCurveOn_iff_curvature_relation`
- `\label{framed-Bertrand_curvature}`: `framedBertrandMate_curvatures`,
  `exists_framedBertrandMatesOn_helix`, `not_areFramedBertrandMatesOn_of_nu2bar_eq_nu1`,
  `exists_mannheim_frame_refuting_printed_bertrand_curvature`
- `\label{framed-Mannheim-equivalent}`: `isFramedMannheimCurveOn_iff_curvature_relation`
- `\label{relation}`, `\label{relation-remark}`:
  `areFramedBertrandMatesOn_iff_areFramedMannheimMatesOn_swap`,
  `isFramedBertrandCurveOn_iff_isFramedMannheimCurveOn`

## Formalization Notes

- Statement discrepancy in `\label{framed-Bertrand_curvature}` (`main.tex` lines 783–791,
  `arXiv:2403.19138v2`): the hypothesis writes `ν₁bar(t) = sin θ(t) ν₂(t) + cos θ(t) μ(t)` and
  `ν₂bar(t) = ν₁(t)` while simultaneously assuming that `(γ, ν₁, ν₂)` and `(γbar, ν₁bar, ν₂bar)`
  are Bertrand mates (`ν₁(t) = ν₁bar(t)`). On any nonempty domain `I`, `ν₁bar = ν₁ = ν₂bar`
  contradicts the orthonormality `⟪ν₁bar(t), ν₂bar(t)⟫ = 0` of a framed curve
  (`not_areFramedBertrandMatesOn_of_nu2bar_eq_nu1`), and even if `(γbar, ν₁bar, ν₂bar)` is
  interpreted as the Mannheim mate with the printed frame, the printed formula for `ℓbar(t)` does
  not hold (`exists_mannheim_frame_refuting_printed_bertrand_curvature`). For a Bertrand mate,
  `ν₁bar(t) = ν₁(t)` and the remaining right-handed frame vectors satisfy
  `ν₂bar(t) = cos θ(t) ν₂(t) - sin θ(t) μ(t)` and
  `μbar(t) = sin θ(t) ν₂(t) + cos θ(t) μ(t)`, under which all four displayed curvature formulas
  hold (`framedBertrandMate_curvatures`, instantiated concretely in
  `exists_framedBertrandMatesOn_helix`).
-/

public section
noncomputable section

namespace Papers.arxiv_2403_19138

open Filter InnerProductGeometry Set Topology WithLp
open scoped ContDiff RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Framed Base Curves, Adapted Frames, and Frame Swap (Section 2.3) -/

private lemma inner_toLp_vec3_fb (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), toLp 2 ![b₀, b₁, b₂]⟫ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLp,
    ofLp_toLp, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]

private lemma norm_eq_one_of_sq_fb {a₀ a₁ a₂ : ℝ} (h : a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 = 1) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, ← real_inner_self_eq_norm_sq, inner_toLp_vec3_fb]
  linarith

private lemma hasDerivAt_vec3_fb {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> [exact h₀; exact h₁; exact h₂]

/-- Every non-degenerate curve `γ` on a nontrivial interval `I` forms a framed curve
`(γ, principalNormalWithin γ I, curveBinormalWithin γ I)` with generalized tangent
`framedMu = curveTangentWithin γ I` and curvatures `(‖γ'‖ τ, -‖γ'‖ κ, 0, ‖γ'‖)` on `I`. -/
theorem isFramedCurveOn_frenetWithin {I : Set ℝ} (hI : IsNontrivialInterval I) {γ : ℝ → ℝ³}
    (hγ : IsNonDegenerateCurveOn I γ) :
    IsFramedCurveOn I γ (principalNormalWithin γ I) (curveBinormalWithin γ I) ∧
      (∀ t ∈ I, framedMu (principalNormalWithin γ I) (curveBinormalWithin γ I) t =
        curveTangentWithin γ I t) ∧
      (∀ t ∈ I, framedEll (principalNormalWithin γ I) (curveBinormalWithin γ I) I t =
        ‖derivWithin γ I t‖ * frenetTorsionWithin γ I t) ∧
      (∀ t ∈ I, framedM (principalNormalWithin γ I) (curveBinormalWithin γ I) I t =
        -(‖derivWithin γ I t‖ * frenetCurvatureWithin γ I t)) ∧
      (∀ t ∈ I, framedN (principalNormalWithin γ I) (curveBinormalWithin γ I) I t = 0) ∧
      (∀ t ∈ I, framedAlpha γ (principalNormalWithin γ I) (curveBinormalWithin γ I) I t =
        ‖derivWithin γ I t‖) := by
  have hμ : ∀ t ∈ I, framedMu (principalNormalWithin γ I) (curveBinormalWithin γ I) t =
      curveTangentWithin γ I t := fun t ht ↦ by
    rw [framedMu_def]
    exact (isRightHandedFrame3_frenetWithin hγ ht).cross3_n_b
  have hvel : ∀ t ∈ I, derivWithin γ I t = ‖derivWithin γ I t‖ • curveTangentWithin γ I t :=
    fun t ht ↦ by
      rw [curveTangentWithin_def, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hγ.isRegularCurveWithin.2 t ht)), one_smul]
  have hfc : IsFramedCurveOn I γ (principalNormalWithin γ I) (curveBinormalWithin γ I) := by
    refine ⟨hγ.1, contDiffOn_principalNormalWithin hI hγ, contDiffOn_curveBinormalWithin hI hγ,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hf := isRightHandedFrame3_frenetWithin hγ ht
      exact ⟨hf.norm_n, hf.norm_b, hf.inner_n_b⟩
    · rw [hvel t ht]
      exact ⟨by rw [real_inner_smul_left, inner_curveTangentWithin_principalNormalWithin,
          mul_zero],
        by rw [real_inner_smul_left, inner_curveTangentWithin_curveBinormalWithin, mul_zero]⟩
  refine ⟨hfc, hμ, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hf := isRightHandedFrame3_frenetWithin hγ ht
    rw [framedEll_def, derivWithin_principalNormalWithin hI hγ ht, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, hf.inner_t_b, hf.inner_b_b, mul_zero, mul_one,
      zero_add]
  · have hf := isRightHandedFrame3_frenetWithin hγ ht
    rw [framedM_def, hμ t ht, derivWithin_principalNormalWithin hI hγ ht, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, hf.inner_t_t, hf.inner_b_t, mul_one, mul_zero,
      add_zero]
  · have hf := isRightHandedFrame3_frenetWithin hγ ht
    rw [framedN_def, hμ t ht, derivWithin_curveBinormalWithin hI hγ ht, real_inner_smul_left,
      hf.inner_n_t, mul_zero]
  · have hf := isRightHandedFrame3_frenetWithin hγ ht
    have hvd := hvel t ht
    rw [framedAlpha_def, hμ t ht, hvd, real_inner_smul_left, hf.inner_t_t, mul_one, ← hvd]

/-- Every non-degenerate curve on a nontrivial interval `I` is a framed base curve on `I`. -/
theorem isFramedBaseCurveOn_of_isNonDegenerateCurveOn {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) : IsFramedBaseCurveOn I γ :=
  ⟨principalNormalWithin γ I, curveBinormalWithin γ I, (isFramedCurveOn_frenetWithin hI hγ).1⟩

/-- The singular space curve `singularFramedBase` is a framed base curve on `Set.univ` even though
its velocity vanishes at `t = 0`. -/
theorem isFramedBaseCurveOn_singularFramedBase :
    IsFramedBaseCurveOn univ singularFramedBase ∧ deriv singularFramedBase 0 = 0 := by
  refine ⟨⟨singularFramedNu1, singularFramedNu2, isFramedCurveOn_singularFramed⟩, ?_⟩
  have h0 : HasDerivAt (fun s ↦ (s * Real.sin s + Real.cos s - 1) / √2) 0 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).mul (Real.hasDerivAt_sin 0)).add
      (Real.hasDerivAt_cos 0)).sub_const 1 |>.div_const √2).congr_deriv (by simp)
  have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) 0 := (hasDerivAt_id' 0).neg
  have h1 : HasDerivAt (fun s ↦ (-s * Real.cos s + Real.sin s) / √2) 0 0 :=
    (((hneg.mul (Real.hasDerivAt_cos 0)).add
      (Real.hasDerivAt_sin 0)).div_const √2).congr_deriv (by simp)
  have h2 : HasDerivAt (fun s ↦ (s ^ 2 / 2) / √2) 0 0 :=
    (((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).div_const √2).congr_deriv (by ring)
  have hd : HasDerivAt singularFramedBase (toLp 2 ![0, 0, 0]) 0 := hasDerivAt_vec3_fb h0 h1 h2
  rw [hd.deriv]
  ext i; fin_cases i <;> simp

/-- **Existence theorem for framed curves**: every smooth quadruple
`(ℓ, m, n, α)` on a nontrivial interval `I` is realized as the curvature of a framed curve on
`I`. -/
theorem exists_framedCurve_of_curvatures {I : Set ℝ} (hI : IsNontrivialInterval I)
    {ℓ m n α : ℝ → ℝ} (hℓ : ContDiffOn ℝ ∞ ℓ I) (hm : ContDiffOn ℝ ∞ m I)
    (hn : ContDiffOn ℝ ∞ n I) (hα : ContDiffOn ℝ ∞ α I) :
    ∃ γ ν₁ ν₂ : ℝ → ℝ³, IsFramedCurveOn I γ ν₁ ν₂ ∧
      ∀ t ∈ I, framedEll ν₁ ν₂ I t = ℓ t ∧ framedM ν₁ ν₂ I t = m t ∧
        framedN ν₁ ν₂ I t = n t ∧ framedAlpha γ ν₁ ν₂ I t = α t :=
  InnerProductGeometry.exists_isFramedCurveOn_of_curvatures hI hℓ hm hn hα

/-- **Uniqueness theorem for framed curves**: two framed curves on
a nontrivial interval `I` are congruent via `SO(3) ⋉ ℝ³` if and only if their four curvatures
`(ℓ, m, n, α)` coincide on `I`. -/
theorem isFramedCongruentOn_iff_curvatures_eq {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ γ' ν₁' ν₂' : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂)
    (hγ' : IsFramedCurveOn I γ' ν₁' ν₂') :
    IsFramedCongruentOn I γ ν₁ ν₂ γ' ν₁' ν₂' ↔
      ∀ t ∈ I, framedEll ν₁ ν₂ I t = framedEll ν₁' ν₂' I t ∧
        framedM ν₁ ν₂ I t = framedM ν₁' ν₂' I t ∧
        framedN ν₁ ν₂ I t = framedN ν₁' ν₂' I t ∧
        framedAlpha γ ν₁ ν₂ I t = framedAlpha γ' ν₁' ν₂' I t :=
  InnerProductGeometry.isFramedCongruentOn_iff_curvatures_eq hI hγ hγ'

/-- **Existence of adapted normal frames** (`main.tex` line 714): every framed curve `(γ, ν₁, ν₂)`
on a nontrivial interval `I` admits an adapted frame `(ν₁', ν₂')` on `I` with `μ' = μ`, `ℓ' = 0`,
and `α' = α`. -/
theorem exists_adaptedFramedCurve_of_isFramedCurveOn {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂) :
    ∃ ν₁' ν₂' : ℝ → ℝ³, IsFramedCurveOn I γ ν₁' ν₂' ∧
      (∀ t ∈ I, framedMu ν₁' ν₂' t = framedMu ν₁ ν₂ t) ∧
      (∀ t ∈ I, framedEll ν₁' ν₂' I t = 0) ∧
      (∀ t ∈ I, framedAlpha γ ν₁' ν₂' I t = framedAlpha γ ν₁ ν₂ I t) :=
  InnerProductGeometry.exists_adaptedFramedCurve hI hγ

/-- Direct derivative expansion of a normal-plane rotated frame `(rotatedNu1 θ ν₁ ν₂,
rotatedNu2 θ ν₁ ν₂)` in terms of the original frame `(ν₁, ν₂, μ)` on `I`. -/
theorem rotatedFrame_derivWithin {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂) {θ : ℝ → ℝ} (hθ : ContDiffOn ℝ ∞ θ I)
    {t : ℝ} (ht : t ∈ I) :
    derivWithin (rotatedNu1 θ ν₁ ν₂) I t =
        ((framedEll ν₁ ν₂ I t - derivWithin θ I t) * Real.sin (θ t)) • ν₁ t +
          ((framedEll ν₁ ν₂ I t - derivWithin θ I t) * Real.cos (θ t)) • ν₂ t +
          (framedM ν₁ ν₂ I t * Real.cos (θ t) - framedN ν₁ ν₂ I t * Real.sin (θ t)) •
            framedMu ν₁ ν₂ t ∧
      derivWithin (rotatedNu2 θ ν₁ ν₂) I t =
        (-(framedEll ν₁ ν₂ I t - derivWithin θ I t) * Real.cos (θ t)) • ν₁ t +
          ((framedEll ν₁ ν₂ I t - derivWithin θ I t) * Real.sin (θ t)) • ν₂ t +
          (framedM ν₁ ν₂ I t * Real.sin (θ t) + framedN ν₁ ν₂ I t * Real.cos (θ t)) •
            framedMu ν₁ ν₂ t := by
  have hrot := isFramedCurveOn_rotated hγ hθ
  have hfe := framed_frenet_equations hrot hI ht
  rw [framedEll_rotated hI hγ hθ ht, framedM_rotated hI hγ hθ ht, framedN_rotated hI hγ hθ ht,
    framedMu_rotated] at hfe
  rcases hfe with ⟨h1, h2, _⟩
  refine ⟨?_, ?_⟩
  · rw [h1, rotatedNu2_def, smul_add, smul_smul, smul_smul, add_assoc]
  · rw [h2, rotatedNu1_def]
    module

/-- **Adapted frame Frenet equations and curvatures**: if `(γ, ν₁, ν₂)` is a framed curve on a
nontrivial interval `I` and `θ : ℝ → ℝ` is smooth on `I` with `derivWithin θ I t = ℓ(t)` on `I`,
then `(γ, rotatedNu1 θ ν₁ ν₂, rotatedNu2 θ ν₁ ν₂)` is an adapted framed curve on `I` with
`μ̃ = μ`, curvature `(0, m cos θ - n sin θ, m sin θ + n cos θ, α)`, and simplified Frenet-type
equations `(ν̃₁)'_I = m̃ • μ`, `(ν̃₂)'_I = ñ • μ`, and `μ'_I = -m̃ • ν̃₁ - ñ • ν̃₂`. -/
theorem adaptedFrame_frenet_and_curvatures {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂) {θ : ℝ → ℝ} (hθ : ContDiffOn ℝ ∞ θ I)
    (hθ' : ∀ t ∈ I, derivWithin θ I t = framedEll ν₁ ν₂ I t) :
    IsFramedCurveOn I γ (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) ∧
      (∀ t ∈ I, framedMu (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) t = framedMu ν₁ ν₂ t) ∧
      (∀ t ∈ I, framedEll (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) I t = 0) ∧
      (∀ t ∈ I, framedM (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) I t =
        framedM ν₁ ν₂ I t * Real.cos (θ t) - framedN ν₁ ν₂ I t * Real.sin (θ t)) ∧
      (∀ t ∈ I, framedN (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) I t =
        framedM ν₁ ν₂ I t * Real.sin (θ t) + framedN ν₁ ν₂ I t * Real.cos (θ t)) ∧
      (∀ t ∈ I, framedAlpha γ (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) I t =
        framedAlpha γ ν₁ ν₂ I t) ∧
      (∀ t ∈ I,
        derivWithin (rotatedNu1 θ ν₁ ν₂) I t =
          framedM (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) I t • framedMu ν₁ ν₂ t ∧
        derivWithin (rotatedNu2 θ ν₁ ν₂) I t =
          framedN (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) I t • framedMu ν₁ ν₂ t ∧
        derivWithin (framedMu ν₁ ν₂) I t =
          (-framedM (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) I t) • rotatedNu1 θ ν₁ ν₂ t +
            (-framedN (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) I t) • rotatedNu2 θ ν₁ ν₂ t) := by
  have hrot := isFramedCurveOn_rotated hγ hθ
  have hℓ0 : ∀ t ∈ I, framedEll (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) I t = 0 := fun t ht ↦ by
    rw [framedEll_rotated hI hγ hθ ht, hθ' t ht, sub_self]
  refine ⟨hrot, fun t _ ↦ framedMu_rotated θ ν₁ ν₂ t, hℓ0,
    fun t ht ↦ framedM_rotated hI hγ hθ ht, fun t ht ↦ framedN_rotated hI hγ hθ ht,
    fun t _ ↦ framedAlpha_rotated γ θ ν₁ ν₂ I t, fun t ht ↦ ?_⟩
  have hfe := framed_frenet_equations hrot hI ht
  have hμ_eq : framedMu (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) = framedMu ν₁ ν₂ :=
    funext (framedMu_rotated θ ν₁ ν₂)
  rw [hℓ0 t ht, hμ_eq] at hfe
  rcases hfe with ⟨h1, h2, h3⟩
  exact ⟨by simpa using h1, by simpa using h2, h3⟩

/-- **Curvature under normal-frame swap**: if `(γ, ν₁, ν₂)` is a framed curve on a nontrivial
interval `I` with curvature `(ℓ, m, n, α)`, then `(γ, ν₂, ν₁)` is also a framed curve on `I` with
curvature `(-ℓ, -n, -m, -α)`. -/
theorem framedCurve_swap_curvatures {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂) :
    IsFramedCurveOn I γ ν₂ ν₁ ∧
      (∀ t ∈ I, framedMu ν₂ ν₁ t = -framedMu ν₁ ν₂ t) ∧
      (∀ t ∈ I, framedEll ν₂ ν₁ I t = -framedEll ν₁ ν₂ I t) ∧
      (∀ t ∈ I, framedM ν₂ ν₁ I t = -framedN ν₁ ν₂ I t) ∧
      (∀ t ∈ I, framedN ν₂ ν₁ I t = -framedM ν₁ ν₂ I t) ∧
      (∀ t ∈ I, framedAlpha γ ν₂ ν₁ I t = -framedAlpha γ ν₁ ν₂ I t) :=
  ⟨isFramedCurveOn_swap hγ, fun t _ ↦ framedMu_swap ν₁ ν₂ t,
    fun _ ht ↦ framedEll_swap hγ hI ht, fun t _ ↦ framedM_swap ν₁ ν₂ I t,
    fun t _ ↦ framedN_swap ν₁ ν₂ I t, fun t _ ↦ framedAlpha_swap γ ν₁ ν₂ I t⟩

/-! ### 2. Framed Bertrand Curves and Mate Curvatures (Section 2.4) -/

/-- Derivative formula along `I` for a normal-offset curve `γbar(t) = γ(t) + lam(t) • ν₁(t)`. -/
private lemma hasDerivWithinAt_offset_nu1 {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ γbar : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂)
    {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I)
    (hγbar_eq : ∀ t ∈ I, γbar t = γ t + lam t • ν₁ t) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt γbar
      (derivWithin lam I t • ν₁ t + (lam t * framedEll ν₁ ν₂ I t) • ν₂ t +
        (framedAlpha γ ν₁ ν₂ I t + lam t * framedM ν₁ ν₂ I t) • framedMu ν₁ ν₂ t) I t := by
  have hlamd := ((hlam.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have hsum := (hasDerivWithinAt_eq_framedAlpha_smul_framedMu hγ ht).add
    (hlamd.smul (hasDerivWithinAt_framedNu1 hγ hI ht))
  refine (hsum.congr hγbar_eq (hγbar_eq t ht)).congr_deriv ?_
  simp only [smul_add, smul_smul]
  module

/-- Derivative (`derivWithin` form) for `γbar(t) = γ(t) + lam(t) • ν₁(t)` on `I`. -/
private lemma derivWithin_offset_nu1 {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ γbar : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂)
    {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I)
    (hγbar_eq : ∀ t ∈ I, γbar t = γ t + lam t • ν₁ t) {t : ℝ} (ht : t ∈ I) :
    derivWithin γbar I t =
      derivWithin lam I t • ν₁ t + (lam t * framedEll ν₁ ν₂ I t) • ν₂ t +
        (framedAlpha γ ν₁ ν₂ I t + lam t * framedM ν₁ ν₂ I t) • framedMu ν₁ ν₂ t :=
  (hasDerivWithinAt_offset_nu1 hI hγ hlam hγbar_eq ht).derivWithin (hI.uniqueDiffOn t ht)

/-- For framed Bertrand mates `(γ, ν₁, ν₂)` and `(γbar, ν₁bar, ν₂bar)` on a nontrivial interval
`I` with `γbar = γ + lam • ν₁`, the offset function `lam` has vanishing derivative on `I` and is
therefore constant on `I`. -/
theorem framedBertrandMatesOn_offset_const {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ γbar ν₁bar ν₂bar : ℝ → ℝ³} {lam : ℝ → ℝ}
    (hγ : IsFramedCurveOn I γ ν₁ ν₂) (hγbar : IsFramedCurveOn I γbar ν₁bar ν₂bar)
    (hlam : ContDiffOn ℝ ∞ lam I) (hγbar_eq : ∀ t ∈ I, γbar t = γ t + lam t • ν₁ t)
    (hν₁_eq : ∀ t ∈ I, ν₁ t = ν₁bar t) :
    (∀ t ∈ I, derivWithin lam I t = 0) ∧ ∃ c : ℝ, ∀ t ∈ I, lam t = c := by
  have hd0 : ∀ t ∈ I, derivWithin lam I t = 0 := fun t ht ↦ by
    have hf := isRightHandedFrame3_framed hγ ht
    have horth := hγbar.inner_derivWithin_nu1 ht
    rw [← hν₁_eq t ht, derivWithin_offset_nu1 hI hγ hlam hγbar_eq ht, inner_add_left,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      hf.inner_t_t, hf.inner_n_t, hf.inner_b_t, mul_one, mul_zero, mul_zero, add_zero,
      add_zero] at horth
    exact horth
  obtain ⟨t₀, ht₀⟩ := hI.nonempty
  exact ⟨hd0, lam t₀, fun t ht ↦
    eq_const_of_derivWithin_eq_zero hI (hlam.differentiableOn (by simp)) hd0 ht ht₀⟩

/-- **Curvature characterization of Bertrand framed curves**: a framed curve `(γ, ν₁, ν₂)` on a
nontrivial interval `I` is a Bertrand framed curve if and only if there exist a nonzero constant
`lam : ℝ` and a smooth function `θ : ℝ → ℝ` on `I` such that
`lam * ℓ(t) * cos θ(t) - (α(t) + lam * m(t)) * sin θ(t) = 0` for all `t ∈ I`. -/
theorem isFramedBertrandCurveOn_iff_curvature_relation {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂) :
    IsFramedBertrandCurveOn I γ ν₁ ν₂ ↔
      ∃ lam : ℝ, lam ≠ 0 ∧ ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ I ∧
        ∀ t ∈ I, lam * framedEll ν₁ ν₂ I t * Real.cos (θ t) -
          (framedAlpha γ ν₁ ν₂ I t + lam * framedM ν₁ ν₂ I t) * Real.sin (θ t) = 0 := by
  constructor
  · rintro ⟨γbar, ν₁bar, ν₂bar, ⟨t₀, ht₀, hne⟩, -, hγbar, lamf, hlamf, hγbar_eq, hν₁_eq⟩
    obtain ⟨_, c, hc⟩ := framedBertrandMatesOn_offset_const hI hγ hγbar hlamf hγbar_eq hν₁_eq
    have hc_ne : c ≠ 0 := fun hc0 ↦ hne (by rw [hγbar_eq t₀ ht₀, hc t₀ ht₀, hc0, zero_smul,
      add_zero])
    have he : ∀ t ∈ I, IsRightHandedFrame3 (ν₂ t) (framedMu ν₁ ν₂ t) (ν₁ t) := fun t ht ↦ by
      have hf := isRightHandedFrame3_framed hγ ht
      exact (isRightHandedFrame3_iff _ _ _).mpr
        ⟨hf.norm_n, hf.norm_b, hf.inner_n_b, hf.cross3_n_b.symm⟩
    have hf_bar : ∀ t ∈ I,
        IsRightHandedFrame3 (ν₂bar t) (framedMu ν₁bar ν₂bar t) (ν₁bar t) := fun t ht ↦ by
      have hf := isRightHandedFrame3_framed hγbar ht
      exact (isRightHandedFrame3_iff _ _ _).mpr
        ⟨hf.norm_n, hf.norm_b, hf.inner_n_b, hf.cross3_n_b.symm⟩
    obtain ⟨θ, hθ, hrot⟩ := exists_smooth_frame_rotation_on_interval hI hγ.contDiffOn_nu2
      (contDiffOn_framedMu hγ) hγbar.contDiffOn_nu2 he hf_bar hν₁_eq
    refine ⟨c, hc_ne, θ, hθ, fun t ht ↦ ?_⟩
    have hγbar_c : ∀ s ∈ I, γbar s = γ s + (fun _ ↦ c) s • ν₁ s := fun s hs ↦ by
      rw [hγbar_eq s hs, hc s hs]
    have hd := derivWithin_offset_nu1 hI hγ contDiffOn_const hγbar_c ht
    have hc' : derivWithin (fun _ : ℝ ↦ c) I t = 0 := by simp
    rw [hc', zero_smul, zero_add] at hd
    have horth := hγbar.inner_derivWithin_nu2 ht
    rw [hd, (hrot t ht).1] at horth
    have hf := isRightHandedFrame3_framed hγ ht
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hf.inner_n_n, hf.inner_n_b, hf.inner_b_n, hf.inner_b_b, mul_one, mul_zero, add_zero,
      zero_add] at horth
    linarith [horth]
  · rintro ⟨c, hc_ne, θ, hθ, hrel⟩
    let γbar : ℝ → ℝ³ := fun t ↦ γ t + c • ν₁ t
    let ν₁bar : ℝ → ℝ³ := ν₁
    let ν₂bar : ℝ → ℝ³ := fun t ↦ Real.cos (θ t) • ν₂ t - Real.sin (θ t) • framedMu ν₁ ν₂ t
    have hcos := Real.contDiff_cos.comp_contDiffOn hθ
    have hsin := Real.contDiff_sin.comp_contDiffOn hθ
    have hγbar_cd : ContDiffOn ℝ ∞ γbar I :=
      hγ.contDiffOn_base.add (hγ.contDiffOn_nu1.const_smul c)
    have hν₂bar_cd : ContDiffOn ℝ ∞ ν₂bar I :=
      (hcos.smul hγ.contDiffOn_nu2).sub (hsin.smul (contDiffOn_framedMu hγ))
    have hγbar_fc : IsFramedCurveOn I γbar ν₁bar ν₂bar := by
      refine ⟨hγbar_cd, hγ.contDiffOn_nu1, hν₂bar_cd, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · have hf := isRightHandedFrame3_framed hγ ht
        refine ⟨hf.norm_t, (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_, ?_⟩
        · rw [one_pow, ← real_inner_self_eq_norm_sq]
          dsimp only [ν₂bar]
          simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
            hf.inner_n_n, hf.inner_b_b, hf.inner_n_b, hf.inner_b_n]
          linear_combination Real.cos_sq_add_sin_sq (θ t)
        · dsimp only [ν₁bar, ν₂bar]
          simp only [inner_sub_right, real_inner_smul_right, hf.inner_t_n, hf.inner_t_b,
            mul_zero, sub_self]
      · have hf := isRightHandedFrame3_framed hγ ht
        have hd := derivWithin_offset_nu1 hI hγ contDiffOn_const (γbar := γbar)
          (lam := fun _ ↦ c) (fun _ _ ↦ rfl) ht
        have hc' : derivWithin (fun _ : ℝ ↦ c) I t = 0 := by simp
        rw [hc', zero_smul, zero_add] at hd
        rw [hd]
        dsimp only [ν₁bar, ν₂bar]
        refine ⟨?_, ?_⟩
        · simp only [inner_add_left, real_inner_smul_left, hf.inner_n_t, hf.inner_b_t, mul_zero,
            add_zero]
        · simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
            hf.inner_n_n, hf.inner_n_b, hf.inner_b_n, hf.inner_b_b, mul_one, mul_zero, add_zero,
            zero_add]
          linarith [hrel t ht]
    obtain ⟨t₀, ht₀⟩ := hI.nonempty
    have hne : γbar t₀ ≠ γ t₀ := fun heq ↦ by
      have h0 : c • ν₁ t₀ = 0 := by
        have hsub := congrArg (fun u ↦ u - γ t₀) heq
        simpa [γbar] using hsub
      rcases smul_eq_zero.mp h0 with hc0 | hv0
      · exact hc_ne hc0
      · have hn := hγ.norm_nu1 ht₀
        rw [hv0, norm_zero] at hn; norm_num at hn
    exact ⟨γbar, ν₁bar, ν₂bar, ⟨t₀, ht₀, hne⟩, hγ, hγbar_fc, fun _ ↦ c, contDiffOn_const,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- **Curvature of a framed Bertrand mate**: suppose `(γ, ν₁, ν₂)` and `(γbar, ν₁bar, ν₂bar)` are
Bertrand mates on a nontrivial interval `I` with `γbar(t) = γ(t) + lam • ν₁(t)`,
`ν₁bar(t) = ν₁(t)`, and `ν₂bar(t) = cos θ(t) • ν₂(t) - sin θ(t) • μ(t)` for a smooth angle
`θ : ℝ → ℝ` on `I`. Then `μbar(t) = sin θ(t) • ν₂(t) + cos θ(t) • μ(t)` and the curvature
`(ℓbar, mbar, nbar, αbar)` on `I` is given by:
- `ℓbar(t) = ℓ(t) cos θ(t) - m(t) sin θ(t)`,
- `mbar(t) = ℓ(t) sin θ(t) + m(t) cos θ(t)`,
- `nbar(t) = n(t) - θ'_I(t)`,
- `αbar(t) = lam * ℓ(t) sin θ(t) + (α(t) + lam * m(t)) cos θ(t)`. -/
theorem framedBertrandMate_curvatures {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ γbar ν₁bar ν₂bar : ℝ → ℝ³} {lam : ℝ} {θ : ℝ → ℝ}
    (hmates : AreFramedBertrandMatesOn I γ ν₁ ν₂ γbar ν₁bar ν₂bar)
    (hγbar_eq : ∀ t ∈ I, γbar t = γ t + lam • ν₁ t)
    (hν₁bar_eq : ∀ t ∈ I, ν₁bar t = ν₁ t)
    (hν₂bar_eq : ∀ t ∈ I, ν₂bar t = Real.cos (θ t) • ν₂ t - Real.sin (θ t) • framedMu ν₁ ν₂ t)
    (hθ : ContDiffOn ℝ ∞ θ I) :
    (∀ t ∈ I, framedMu ν₁bar ν₂bar t =
      Real.sin (θ t) • ν₂ t + Real.cos (θ t) • framedMu ν₁ ν₂ t) ∧
    (∀ t ∈ I, framedEll ν₁bar ν₂bar I t =
      framedEll ν₁ ν₂ I t * Real.cos (θ t) - framedM ν₁ ν₂ I t * Real.sin (θ t)) ∧
    (∀ t ∈ I, framedM ν₁bar ν₂bar I t =
      framedEll ν₁ ν₂ I t * Real.sin (θ t) + framedM ν₁ ν₂ I t * Real.cos (θ t)) ∧
    (∀ t ∈ I, framedN ν₁bar ν₂bar I t = framedN ν₁ ν₂ I t - derivWithin θ I t) ∧
    (∀ t ∈ I, framedAlpha γbar ν₁bar ν₂bar I t =
      lam * framedEll ν₁ ν₂ I t * Real.sin (θ t) +
        (framedAlpha γ ν₁ ν₂ I t + lam * framedM ν₁ ν₂ I t) * Real.cos (θ t)) := by
  have hγ := hmates.1
  have hμbar : ∀ t ∈ I, framedMu ν₁bar ν₂bar t =
      Real.sin (θ t) • ν₂ t + Real.cos (θ t) • framedMu ν₁ ν₂ t := fun t ht ↦ by
    have hf := isRightHandedFrame3_framed hγ ht
    rw [framedMu_def, hν₁bar_eq t ht, hν₂bar_eq t ht, cross3_sub_right, cross3_smul_right,
      cross3_smul_right, hf.cross3_t_n, hf.cross3_t_b, smul_neg, sub_neg_eq_add, add_comm]
  have hdν₁bar : ∀ t ∈ I, derivWithin ν₁bar I t = derivWithin ν₁ I t := fun t ht ↦
    derivWithin_congr hν₁bar_eq (hν₁bar_eq t ht)
  refine ⟨hμbar, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hf := isRightHandedFrame3_framed hγ ht
    rw [framedEll_def, hdν₁bar t ht, derivWithin_framedNu1 hγ hI ht, hν₂bar_eq t ht]
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hf.inner_n_n, hf.inner_n_b, hf.inner_b_n, hf.inner_b_b, mul_one, mul_zero]
    ring
  · have hf := isRightHandedFrame3_framed hγ ht
    rw [framedM_def, hdν₁bar t ht, derivWithin_framedNu1 hγ hI ht, hμbar t ht]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hf.inner_n_n, hf.inner_n_b, hf.inner_b_n, hf.inner_b_b, mul_one, mul_zero]
    ring
  · have hf := isRightHandedFrame3_framed hγ ht
    have hθd := ((hθ.differentiableOn (by simp)) t ht).hasDerivWithinAt
    have hraw := (((Real.hasDerivAt_cos (θ t)).comp_hasDerivWithinAt t hθd).smul
      (hasDerivWithinAt_framedNu2 hγ hI ht)).sub
      (((Real.hasDerivAt_sin (θ t)).comp_hasDerivWithinAt t hθd).smul
        (hasDerivWithinAt_framedMu hγ hI ht))
    have hdν₂bar := (hraw.congr hν₂bar_eq (hν₂bar_eq t ht)).derivWithin (hI.uniqueDiffOn t ht)
    rw [framedN_def, hdν₂bar, hμbar t ht]
    simp only [Function.comp_apply, smul_add, smul_smul, neg_smul, sub_eq_add_neg,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_neg_left, hf.inner_t_n, hf.inner_t_b, hf.inner_n_n, hf.inner_n_b, hf.inner_b_n,
      hf.inner_b_b, mul_zero, mul_one]
    linear_combination (framedN ν₁ ν₂ I t - derivWithin θ I t) * Real.cos_sq_add_sin_sq (θ t)
  · have hf := isRightHandedFrame3_framed hγ ht
    have hd := derivWithin_offset_nu1 hI hγ contDiffOn_const (lam := fun _ ↦ lam) hγbar_eq ht
    have hc' : derivWithin (fun _ : ℝ ↦ lam) I t = 0 := by simp
    rw [hc', zero_smul, zero_add] at hd
    rw [framedAlpha_def, hd, hμbar t ht]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hf.inner_n_n, hf.inner_n_b, hf.inner_b_n, hf.inner_b_b, mul_one, mul_zero]
    ring

/-- **Non-vacuity witness for framed Bertrand mates (`framedBertrandMate_curvatures`)**: on
`Set.univ`, the unit-speed-rescaled circular helix `γ = circularHelix 1 1` with its Frenet normal
frame `ν₁ = principalNormalWithin γ univ`, `ν₂ = curveBinormalWithin γ univ`, offset `lam = 2`,
and rotation angle `θ(t) = π / 2` admits a genuine framed Bertrand mate `(γbar, ν₁bar, ν₂bar)` on
`Set.univ` with `γbar t = γ t + lam • ν₁ t`, `ν₁bar t = ν₁ t`,
`ν₂bar t = cos θ(t) • ν₂ t - sin θ(t) • μ t`, and distinct base curves (`∃ t ∈ univ, γbar t ≠ γ t`),
satisfying all hypotheses and curvature conclusions of `framedBertrandMate_curvatures`. -/
theorem exists_framedBertrandMatesOn_helix :
    let γ : ℝ → ℝ³ := circularHelix 1 1
    let ν₁ : ℝ → ℝ³ := principalNormalWithin γ univ
    let ν₂ : ℝ → ℝ³ := curveBinormalWithin γ univ
    let lam : ℝ := 2
    let θ : ℝ → ℝ := fun _ ↦ Real.pi / 2
    let γbar : ℝ → ℝ³ := fun t ↦ γ t + lam • ν₁ t
    let ν₁bar : ℝ → ℝ³ := ν₁
    let ν₂bar : ℝ → ℝ³ := fun t ↦ Real.cos (θ t) • ν₂ t - Real.sin (θ t) • framedMu ν₁ ν₂ t
    AreFramedBertrandMatesOn univ γ ν₁ ν₂ γbar ν₁bar ν₂bar ∧
      (∃ t ∈ (univ : Set ℝ), γbar t ≠ γ t) ∧
      (∀ t ∈ (univ : Set ℝ), γbar t = γ t + lam • ν₁ t) ∧
      (∀ t ∈ (univ : Set ℝ), ν₁bar t = ν₁ t) ∧
      (∀ t ∈ (univ : Set ℝ),
        ν₂bar t = Real.cos (θ t) • ν₂ t - Real.sin (θ t) • framedMu ν₁ ν₂ t) ∧
      ContDiffOn ℝ ∞ θ univ := by
  intro γ ν₁ ν₂ lam θ γbar ν₁bar ν₂bar
  have hI := isNontrivialInterval_univ
  have hnd := isNonDegenerateCurveOn_circularHelix_one_one
  have hγ : IsFramedCurveOn univ γ ν₁ ν₂ :=
    InnerProductGeometry.isFramedCurveOn_frenetWithin hI hnd
  have hcurv : ∀ t ∈ (univ : Set ℝ),
      framedEll ν₁ ν₂ univ t = (√2)⁻¹ ∧ framedM ν₁ ν₂ univ t = -1 / √2 ∧
        framedN ν₁ ν₂ univ t = 0 ∧ framedAlpha γ ν₁ ν₂ univ t = √2 := fun t ht ↦ by
    have hraw := InnerProductGeometry.framedCurvatures_circularHelix hI zero_lt_one 1 ht
    norm_num at hraw
    exact hraw
  have hrel : ∀ t ∈ (univ : Set ℝ),
      lam * framedEll ν₁ ν₂ univ t * Real.cos (θ t) -
        (framedAlpha γ ν₁ ν₂ univ t + lam * framedM ν₁ ν₂ univ t) * Real.sin (θ t) = 0 :=
    fun t ht ↦ by
      obtain ⟨hℓ, hm, _, hα⟩ := hcurv t ht
      dsimp only [lam, θ]
      rw [hℓ, hm, hα, Real.cos_pi_div_two, Real.sin_pi_div_two]
      have hsqrt : (√2 : ℝ) ≠ 0 := by positivity
      field_simp [hsqrt]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hθ_cd : ContDiffOn ℝ ∞ θ univ := contDiffOn_const
  have hcos := Real.contDiff_cos.comp_contDiffOn hθ_cd
  have hsin := Real.contDiff_sin.comp_contDiffOn hθ_cd
  have hγbar_cd : ContDiffOn ℝ ∞ γbar univ :=
    hγ.contDiffOn_base.add (hγ.contDiffOn_nu1.const_smul lam)
  have hν₂bar_cd : ContDiffOn ℝ ∞ ν₂bar univ :=
    (hcos.smul hγ.contDiffOn_nu2).sub (hsin.smul (contDiffOn_framedMu hγ))
  have hγbar_fc : IsFramedCurveOn univ γbar ν₁bar ν₂bar := by
    refine ⟨hγbar_cd, hγ.contDiffOn_nu1, hν₂bar_cd, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hf := isRightHandedFrame3_framed hγ ht
      refine ⟨hf.norm_t, (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_, ?_⟩
      · rw [one_pow, ← real_inner_self_eq_norm_sq]
        dsimp only [ν₂bar]
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          hf.inner_n_n, hf.inner_b_b, hf.inner_n_b, hf.inner_b_n]
        linear_combination Real.cos_sq_add_sin_sq (θ t)
      · dsimp only [ν₁bar, ν₂bar]
        simp only [inner_sub_right, real_inner_smul_right, hf.inner_t_n, hf.inner_t_b,
          mul_zero, sub_self]
    · have hf := isRightHandedFrame3_framed hγ ht
      have hd := derivWithin_offset_nu1 hI hγ contDiffOn_const (γbar := γbar)
        (lam := fun _ ↦ lam) (fun _ _ ↦ rfl) ht
      have hc' : derivWithin (fun _ : ℝ ↦ lam) univ t = 0 := by simp
      rw [hc', zero_smul, zero_add] at hd
      rw [hd]
      dsimp only [ν₁bar, ν₂bar]
      refine ⟨?_, ?_⟩
      · simp only [inner_add_left, real_inner_smul_left, hf.inner_n_t, hf.inner_b_t, mul_zero,
          add_zero]
      · simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          hf.inner_n_n, hf.inner_n_b, hf.inner_b_n, hf.inner_b_b, mul_one, mul_zero, add_zero,
          zero_add]
        linarith [hrel t ht]
  have hne : γbar 0 ≠ γ 0 := fun heq ↦ by
    have h0 : lam • ν₁ 0 = 0 := by
      have hsub := congrArg (fun u ↦ u - γ 0) heq
      simpa [γbar] using hsub
    rcases smul_eq_zero.mp h0 with hlam0 | hv0
    · norm_num [lam] at hlam0
    · have hn := hγ.norm_nu1 (mem_univ 0)
      rw [hv0, norm_zero] at hn
      norm_num at hn
  exact ⟨⟨hγ, hγbar_fc, fun _ ↦ lam, contDiffOn_const, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    ⟨0, mem_univ 0, hne⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hθ_cd⟩

/-! ### 3. Counterexamples for Orthonormality and Mannheim Frame Curvature -/

/-- **Incompatibility of Bertrand mates with `ν₂bar = ν₁`**: on any nonempty domain `I`, no pair
of framed curves `(γ, ν₁, ν₂)` and `(γbar, ν₁bar, ν₂bar)` can simultaneously be Bertrand mates
(`ν₁ = ν₁bar`) and satisfy `ν₂bar = ν₁`, since `ν₁bar = ν₂bar` violates `⟪ν₁bar t, ν₂bar t⟫ = 0`
for unit vectors. -/
theorem not_areFramedBertrandMatesOn_of_nu2bar_eq_nu1 {I : Set ℝ} (hI : I.Nonempty)
    {γ ν₁ ν₂ γbar ν₁bar ν₂bar : ℝ → ℝ³}
    (hmates : AreFramedBertrandMatesOn I γ ν₁ ν₂ γbar ν₁bar ν₂bar)
    (hν₂bar : ∀ t ∈ I, ν₂bar t = ν₁ t) : False := by
  obtain ⟨t, ht⟩ := hI
  obtain ⟨hγ, hγbar, _, _, _, hν₁_eq⟩ := hmates
  have horth := hγbar.inner_nu1_nu2 ht
  rw [← hν₁_eq t ht, hν₂bar t ht, real_inner_self_eq_norm_sq, hγ.norm_nu1 ht, one_pow] at horth
  exact one_ne_zero horth

/-- **Counterexample for the Mannheim frame `ν₁bar = sin θ • ν₂ + cos θ • μ, ν₂bar = ν₁`**: on
`Set.univ`, there exist a unit-speed non-degenerate framed curve `(γ, ν₁, ν₂)` (the unit circle in
the `xy`-plane with inward principal normal `ν₁` and constant binormal `ν₂ = e₃`), a nonzero
constant `lam = 1`, and a smooth angle `θ(t) = π / 2` such that `(γbar, ν₁bar, ν₂bar)` defined by
`γbar(t) = γ(t) + lam • ν₁(t)`, `ν₁bar(t) = sin θ(t) • ν₂(t) + cos θ(t) • μ(t)`, and
`ν₂bar(t) = ν₁(t)` forms valid Mannheim mates on `Set.univ` with distinct base curves, yet
`framedEll ν₁bar ν₂bar univ 0 ≠ ℓ(0) * cos θ(0) - m(0) * sin θ(0)`. -/
theorem exists_mannheim_frame_refuting_printed_bertrand_curvature :
    ∃ (γ ν₁ ν₂ γbar ν₁bar ν₂bar : ℝ → ℝ³) (lam : ℝ) (θ : ℝ → ℝ),
      IsNonDegenerateCurveOn univ γ ∧
      IsFramedCurveOn univ γ ν₁ ν₂ ∧
      AreFramedMannheimMatesOn univ γ ν₁ ν₂ γbar ν₁bar ν₂bar ∧
      (∃ t ∈ (univ : Set ℝ), γbar t ≠ γ t) ∧
      lam ≠ 0 ∧ ContDiffOn ℝ ∞ θ univ ∧
      (∀ t, γbar t = γ t + lam • ν₁ t) ∧
      (∀ t, ν₁bar t = Real.sin (θ t) • ν₂ t + Real.cos (θ t) • framedMu ν₁ ν₂ t) ∧
      (∀ t, ν₂bar t = ν₁ t) ∧
      framedEll ν₁bar ν₂bar univ 0 ≠
        framedEll ν₁ ν₂ univ 0 * Real.cos (θ 0) - framedM ν₁ ν₂ univ 0 * Real.sin (θ 0) := by
  let γ : ℝ → ℝ³ := fun t ↦ toLp 2 ![Real.cos t, Real.sin t, 0]
  let ν₁ : ℝ → ℝ³ := fun t ↦ toLp 2 ![-Real.cos t, -Real.sin t, 0]
  let ν₂ : ℝ → ℝ³ := fun _ ↦ toLp 2 ![0, 0, 1]
  let γbar : ℝ → ℝ³ := fun t ↦ γ t + (1 : ℝ) • ν₁ t
  let θ : ℝ → ℝ := fun _ ↦ Real.pi / 2
  let ν₁bar : ℝ → ℝ³ := fun t ↦ Real.sin (θ t) • ν₂ t + Real.cos (θ t) • framedMu ν₁ ν₂ t
  let ν₂bar : ℝ → ℝ³ := ν₁
  have hdγ : ∀ t, deriv γ t = toLp 2 ![-Real.sin t, Real.cos t, 0] := fun t ↦
    (hasDerivAt_vec3_fb (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)
      (hasDerivAt_const t (0 : ℝ))).deriv
  have hddγ : ∀ t, deriv (deriv γ) t = toLp 2 ![-Real.cos t, -Real.sin t, 0] := fun t ↦ by
    rw [funext hdγ]
    exact (hasDerivAt_vec3_fb (Real.hasDerivAt_sin t).neg (Real.hasDerivAt_cos t)
      (hasDerivAt_const t (0 : ℝ))).deriv
  have hdν₁ : ∀ t, deriv ν₁ t = toLp 2 ![Real.sin t, -Real.cos t, 0] := fun t ↦
    (hasDerivAt_vec3_fb ((Real.hasDerivAt_cos t).neg.congr_deriv (by ring))
      (Real.hasDerivAt_sin t).neg (hasDerivAt_const t (0 : ℝ))).deriv
  have hγ_cd : ContDiff ℝ ∞ γ := contDiff_euclidean.mpr fun i ↦ by
    fin_cases i <;> [exact Real.contDiff_cos; exact Real.contDiff_sin; exact contDiff_const]
  have hν₁_cd : ContDiff ℝ ∞ ν₁ := contDiff_euclidean.mpr fun i ↦ by
    fin_cases i <;>
      [exact Real.contDiff_cos.neg; exact Real.contDiff_sin.neg; exact contDiff_const]
  have hnd : IsNonDegenerateCurveOn univ γ := by
    refine ⟨hγ_cd.contDiffOn, fun t _ hc ↦ ?_⟩
    rw [derivWithin_univ, derivWithin_univ, hdγ t, hddγ t] at hc
    have h2 := congrArg (fun v : ℝ³ ↦ v.ofLp 2) hc
    rw [cross3_apply_two] at h2
    dsimp only [ofLp_toLp, Matrix.cons_val, PiLp.zero_apply] at h2
    have h1 : (-Real.sin t) * (-Real.sin t) - Real.cos t * (-Real.cos t) = 1 := by
      linear_combination Real.sin_sq_add_cos_sq t
    linarith
  have hfc : IsFramedCurveOn univ γ ν₁ ν₂ := by
    refine ⟨hγ_cd.contDiffOn, hν₁_cd.contDiffOn, contDiffOn_const, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · refine ⟨norm_eq_one_of_sq_fb (by linear_combination Real.cos_sq_add_sin_sq t),
        norm_eq_one_of_sq_fb (by norm_num), ?_⟩
      dsimp only [ν₁, ν₂]; rw [inner_toLp_vec3_fb]; ring
    · rw [derivWithin_univ, hdγ t]
      dsimp only [ν₁, ν₂]
      exact ⟨by rw [inner_toLp_vec3_fb]; ring, by rw [inner_toLp_vec3_fb]; ring⟩
  have hγbar_zero : ∀ t, γbar t = 0 := fun t ↦ by
    ext i; fin_cases i <;> simp [γbar, γ, ν₁]
  have hν₁bar_eq : ν₁bar = ν₂ := by
    ext t i; dsimp only [ν₁bar, θ]; rw [Real.sin_pi_div_two, Real.cos_pi_div_two, one_smul,
      zero_smul, add_zero]
  have hfc_bar : IsFramedCurveOn univ γbar ν₁bar ν₂bar := by
    refine ⟨contDiffOn_const.congr (fun t _ ↦ hγbar_zero t),
      hν₁bar_eq ▸ contDiffOn_const, hν₁_cd.contDiffOn, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · rw [hν₁bar_eq]
      refine ⟨hfc.norm_nu2 (mem_univ t), hfc.norm_nu1 (mem_univ t), ?_⟩
      dsimp only [ν₂bar]; rw [real_inner_comm]; exact hfc.inner_nu1_nu2 (mem_univ t)
    · have hd0 : derivWithin γbar univ t = 0 := by
        rw [funext hγbar_zero]; simp
      rw [hd0]; simp
  have hμ_eq : ∀ t, framedMu ν₁ ν₂ t = toLp 2 ![-Real.sin t, Real.cos t, 0] := fun t ↦ by
    ext i; fin_cases i <;> simp [framedMu_def, cross3_apply_zero, cross3_apply_one,
      cross3_apply_two, ν₁, ν₂]
  have hℓbar0 : framedEll ν₁bar ν₂bar univ 0 = 0 := by
    rw [hν₁bar_eq]; exact framedEll_const_left _ _ _ _
  have hℓ0 : framedEll ν₁ ν₂ univ 0 = 0 := by
    rw [framedEll_def, derivWithin_univ, hdν₁ 0]
    dsimp only [ν₂]; rw [inner_toLp_vec3_fb]; norm_num
  have hm0 : framedM ν₁ ν₂ univ 0 = -1 := by
    rw [framedM_def, derivWithin_univ, hdν₁ 0, hμ_eq 0, inner_toLp_vec3_fb]
    norm_num
  have hne_base : γbar 0 ≠ γ 0 := by
    intro heq
    have h0 := congrArg (fun v : ℝ³ ↦ v.ofLp 0) heq
    rw [hγbar_zero 0] at h0
    dsimp only [γ, ofLp_toLp, Matrix.cons_val, PiLp.zero_apply] at h0
    norm_num at h0
  refine ⟨γ, ν₁, ν₂, γbar, ν₁bar, ν₂bar, 1, θ, hnd, hfc,
    ⟨hfc, hfc_bar, fun _ ↦ 1, contDiffOn_const, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    ⟨0, mem_univ 0, hne_base⟩, one_ne_zero, contDiffOn_const, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, ?_⟩
  rw [hℓbar0, hℓ0, hm0]
  dsimp only [θ]
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

/-! ### 4. Framed Mannheim Curves and Bertrand–Mannheim Equivalence (Section 2.4) -/

/-- Two framed curves `(γ, ν₁, ν₂)` and `(γbar, ν₁bar, ν₂bar)` are Bertrand mates on `I` if and
only if `(γ, ν₁, ν₂)` and `(γbar, ν₂bar, ν₁bar)` are Mannheim mates on `I`. -/
theorem areFramedBertrandMatesOn_iff_areFramedMannheimMatesOn_swap {I : Set ℝ}
    {γ ν₁ ν₂ γbar ν₁bar ν₂bar : ℝ → ℝ³} :
    AreFramedBertrandMatesOn I γ ν₁ ν₂ γbar ν₁bar ν₂bar ↔
      AreFramedMannheimMatesOn I γ ν₁ ν₂ γbar ν₂bar ν₁bar := by
  constructor
  · rintro ⟨hγ, hγbar, lam, hlam, hγbar_eq, hν₁_eq⟩
    exact ⟨hγ, isFramedCurveOn_swap hγbar, lam, hlam, hγbar_eq, hν₁_eq⟩
  · rintro ⟨hγ, hγbar_swap, lam, hlam, hγbar_eq, hν₁_eq⟩
    exact ⟨hγ, isFramedCurveOn_swap hγbar_swap, lam, hlam, hγbar_eq, hν₁_eq⟩

/-- **Equivalence of Bertrand and Mannheim framed curves**: a framed curve `(γ, ν₁, ν₂)` on `I` is
a Bertrand framed curve if and only if it is a Mannheim framed curve on `I`. -/
theorem isFramedBertrandCurveOn_iff_isFramedMannheimCurveOn {I : Set ℝ} {γ ν₁ ν₂ : ℝ → ℝ³} :
    IsFramedBertrandCurveOn I γ ν₁ ν₂ ↔ IsFramedMannheimCurveOn I γ ν₁ ν₂ := by
  constructor
  · rintro ⟨γbar, ν₁bar, ν₂bar, hne, hmates⟩
    exact ⟨γbar, ν₂bar, ν₁bar, hne,
      areFramedBertrandMatesOn_iff_areFramedMannheimMatesOn_swap.mp hmates⟩
  · rintro ⟨γbar, ν₁bar, ν₂bar, hne, hmates⟩
    exact ⟨γbar, ν₂bar, ν₁bar, hne,
      areFramedBertrandMatesOn_iff_areFramedMannheimMatesOn_swap.mpr hmates⟩

/-- **Curvature characterization of Mannheim framed curves**: a framed curve `(γ, ν₁, ν₂)` on a
nontrivial interval `I` is a Mannheim framed curve if and only if there exist a nonzero constant
`lam : ℝ` and a smooth function `θ : ℝ → ℝ` on `I` such that
`lam * ℓ(t) * sin θ(t) + (α(t) + lam * m(t)) * cos θ(t) = 0` for all `t ∈ I`. -/
theorem isFramedMannheimCurveOn_iff_curvature_relation {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂) :
    IsFramedMannheimCurveOn I γ ν₁ ν₂ ↔
      ∃ lam : ℝ, lam ≠ 0 ∧ ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ I ∧
        ∀ t ∈ I, lam * framedEll ν₁ ν₂ I t * Real.sin (θ t) +
          (framedAlpha γ ν₁ ν₂ I t + lam * framedM ν₁ ν₂ I t) * Real.cos (θ t) = 0 := by
  rw [← isFramedBertrandCurveOn_iff_isFramedMannheimCurveOn,
    isFramedBertrandCurveOn_iff_curvature_relation hI hγ]
  constructor
  · rintro ⟨lam, hlam, θ, hθ, hrel⟩
    refine ⟨lam, hlam, fun t ↦ θ t + Real.pi / 2, hθ.add contDiffOn_const, fun t ht ↦ ?_⟩
    rw [Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
    linarith [hrel t ht]
  · rintro ⟨lam, hlam, θ, hθ, hrel⟩
    refine ⟨lam, hlam, fun t ↦ θ t - Real.pi / 2, hθ.sub contDiffOn_const, fun t ht ↦ ?_⟩
    rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    linarith [hrel t ht]

/-! ### 5. Bridges to `(v, w)`-Bertrand Framed Types and Non-Vacuity Witnesses -/

/-- On a nontrivial interval `I`, a framed curve `(γ, ν₁, ν₂)` is a `(ν₁, ν₁bar)`-Bertrand framed
curve (`IsFramedBertrandTypeOn I .nu1 .nu1 γ ν₁ ν₂`, with densely nonzero offset `lam`) if and
only if it is a Bertrand framed curve (`IsFramedBertrandCurveOn I γ ν₁ ν₂`, with distinct base
curve). -/
theorem isFramedBertrandTypeOn_nu1_nu1_iff_isFramedBertrandCurveOn {I : Set ℝ}
    (hI : IsNontrivialInterval I) {γ ν₁ ν₂ : ℝ → ℝ³} :
    IsFramedBertrandTypeOn I .nu1 .nu1 γ ν₁ ν₂ ↔ IsFramedBertrandCurveOn I γ ν₁ ν₂ := by
  constructor
  · rintro ⟨γbar, ν₁bar, ν₂bar, hm⟩
    have hne := hm.exists_base_ne hI.nonempty
    obtain ⟨hγ, hγbar, lam, hlam, _, hγbar_eq, hν₁_eq⟩ := hm
    exact ⟨γbar, ν₁bar, ν₂bar, hne, hγ, hγbar, lam, hlam, hγbar_eq, hν₁_eq⟩
  · rintro ⟨γbar, ν₁bar, ν₂bar, ⟨t₀, ht₀, hne⟩, hγ, hγbar, lam, hlam, hγbar_eq, hν₁_eq⟩
    obtain ⟨_, c, hc⟩ := framedBertrandMatesOn_offset_const hI hγ hγbar hlam hγbar_eq hν₁_eq
    have hc_ne : c ≠ 0 := fun hc0 ↦ hne (by rw [hγbar_eq t₀ ht₀, hc t₀ ht₀, hc0, zero_smul,
      add_zero])
    refine ⟨γbar, ν₁bar, ν₂bar, hγ, hγbar, fun _ ↦ c, contDiffOn_const,
      (DenseNonzeroOn.const_iff hI.nonempty c).mpr hc_ne, fun t ht ↦ ?_, hν₁_eq⟩
    simpa [hc t ht] using hγbar_eq t ht

/-- On a nontrivial interval `I`, a framed curve `(γ, ν₁, ν₂)` is a `(ν₁, ν₂bar)`-Bertrand framed
curve (`IsFramedBertrandTypeOn I .nu1 .nu2 γ ν₁ ν₂`, with densely nonzero offset `lam`) if and
only if it is a Mannheim framed curve (`IsFramedMannheimCurveOn I γ ν₁ ν₂`, with distinct base
curve). -/
theorem isFramedBertrandTypeOn_nu1_nu2_iff_isFramedMannheimCurveOn {I : Set ℝ}
    (hI : IsNontrivialInterval I) {γ ν₁ ν₂ : ℝ → ℝ³} :
    IsFramedBertrandTypeOn I .nu1 .nu2 γ ν₁ ν₂ ↔ IsFramedMannheimCurveOn I γ ν₁ ν₂ := by
  constructor
  · rintro ⟨γbar, ν₁bar, ν₂bar, hm⟩
    have hne := hm.exists_base_ne hI.nonempty
    obtain ⟨hγ, hγbar, lam, hlam, _, hγbar_eq, hν₁_eq⟩ := hm
    exact ⟨γbar, ν₁bar, ν₂bar, hne, hγ, hγbar, lam, hlam, hγbar_eq, hν₁_eq⟩
  · rintro ⟨γbar, ν₁bar, ν₂bar, hne, hmates⟩
    have hm_bert := areFramedBertrandMatesOn_iff_areFramedMannheimMatesOn_swap.mpr hmates
    have hbert : IsFramedBertrandCurveOn I γ ν₁ ν₂ := ⟨γbar, ν₂bar, ν₁bar, hne, hm_bert⟩
    obtain ⟨γbar', ν₁bar', ν₂bar', hm_type⟩ :=
      (isFramedBertrandTypeOn_nu1_nu1_iff_isFramedBertrandCurveOn hI).mpr hbert
    obtain ⟨hγ, hγbar', lam, hlam, hdnz, hγbar'_eq, hν₁'_eq⟩ := hm_type
    exact ⟨γbar', ν₂bar', ν₁bar', hγ, isFramedCurveOn_swap hγbar', lam, hlam, hdnz, hγbar'_eq,
      hν₁'_eq⟩

/-- Every adapted framed curve (`ℓ ≡ 0`) on a nontrivial interval `I` is automatically both a
Bertrand framed curve and a Mannheim framed curve on `I` (taking `θ ≡ 0` and `θ ≡ π / 2`). -/
theorem isFramedBertrandAndMannheim_of_adapted {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂)
    (hℓ : ∀ t ∈ I, framedEll ν₁ ν₂ I t = 0) :
    IsFramedBertrandCurveOn I γ ν₁ ν₂ ∧ IsFramedMannheimCurveOn I γ ν₁ ν₂ := by
  have hb : IsFramedBertrandCurveOn I γ ν₁ ν₂ := by
    rw [isFramedBertrandCurveOn_iff_curvature_relation hI hγ]
    refine ⟨1, one_ne_zero, fun _ ↦ 0, contDiffOn_const, fun t ht ↦ ?_⟩
    rw [hℓ t ht, Real.sin_zero]; ring
  exact ⟨hb, isFramedBertrandCurveOn_iff_isFramedMannheimCurveOn.mp hb⟩

/-- Positive non-vacuity witness: `circularHelix 1 1` with its Frenet normal frame is both a
Bertrand framed curve and a Mannheim framed curve on `Set.univ`. -/
theorem exists_isFramedBertrandCurveOn_helix :
    IsFramedBertrandCurveOn univ (circularHelix 1 1)
      (principalNormalWithin (circularHelix 1 1) univ)
      (curveBinormalWithin (circularHelix 1 1) univ) ∧
    IsFramedMannheimCurveOn univ (circularHelix 1 1)
      (principalNormalWithin (circularHelix 1 1) univ)
      (curveBinormalWithin (circularHelix 1 1) univ) := by
  have hnd := isNonDegenerateCurveOn_circularHelix_one_one
  obtain ⟨hfc, _, _, hm, _, hα⟩ := isFramedCurveOn_frenetWithin isNontrivialInterval_univ hnd
  have hb : IsFramedBertrandCurveOn univ (circularHelix 1 1)
      (principalNormalWithin (circularHelix 1 1) univ)
      (curveBinormalWithin (circularHelix 1 1) univ) := by
    rw [isFramedBertrandCurveOn_iff_curvature_relation isNontrivialInterval_univ hfc]
    refine ⟨1 / frenetCurvature (circularHelix 1 1) 0, ?_, fun _ ↦ Real.pi / 2, contDiffOn_const,
      fun t ht ↦ ?_⟩
    · have hκ0 : 0 < frenetCurvature (circularHelix 1 1) 0 := by
        rw [← frenetCurvatureWithin_univ]
        exact frenetCurvatureWithin_pos hnd (mem_univ 0)
      exact one_div_ne_zero hκ0.ne'
    · rw [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_sub, mul_one, neg_eq_zero,
        hm t ht, hα t ht, frenetCurvatureWithin_univ, frenetCurvature_circularHelix zero_lt_one,
        frenetCurvature_circularHelix zero_lt_one]
      have hκ_pos : (1 : ℝ) / (1 ^ 2 + 1 ^ 2) ≠ 0 := by norm_num
      field_simp [hκ_pos]
      ring
  exact ⟨hb, isFramedBertrandCurveOn_iff_isFramedMannheimCurveOn.mp hb⟩

/-- Negative witness: the zero triple on any nonempty set `I` is neither a Bertrand framed curve
nor a Mannheim framed curve. -/
theorem not_isFramedBertrandCurveOn_zero {I : Set ℝ} (hI : I.Nonempty) :
    ¬ IsFramedBertrandCurveOn I (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      ¬ IsFramedMannheimCurveOn I (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨fun ⟨_, _, _, _, hfc, _⟩ ↦ not_isFramedCurveOn_zero hI hfc,
    fun ⟨_, _, _, _, hfc, _⟩ ↦ not_isFramedCurveOn_zero hI hfc⟩

end Papers.arxiv_2403_19138
