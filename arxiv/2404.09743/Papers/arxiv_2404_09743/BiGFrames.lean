module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelilah Karara, Mohamed Rossafi,
   "Continuous bi-g-frames for operators in Hilbert spaces", arXiv:2404.09743v1,
   https://arxiv.org/abs/2404.09743. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09743.Preliminaries

/-!
# Continuous bi-g-Frames, Frame Operator, and Stability

Formalization of Sections 3, 4, and 5 of *Continuous bi-g-frames for operators in Hilbert spaces*
(`arXiv:2404.09743v1`).

## Main declarations

- `Papers.arxiv_2404_09743.isContinuousGFrame_of_isContinuousBiGFrame_self`,
  `Papers.arxiv_2404_09743.isControlledContinuousGFrame_of_isContinuousBiGFrame`,
  `Papers.arxiv_2404_09743.isBiControlledContinuousGFrame_of_isContinuousBiGFrame`:
  specializations of continuous bi-`g`-frames to continuous `g`-frames and controlled
  continuous `g`-frames (Remark 3.2).
- `Papers.arxiv_2404_09743.IsContinuousScalarBiframe`,
  `Papers.arxiv_2404_09743.functionalFrameOp`,
  `Papers.arxiv_2404_09743.isContinuousBiGFrame_functional_of_scalarBiframe`: rank-one
  functional continuous bi-`g`-frame induced by a continuous scalar biframe (Example 3.3).
- `Papers.arxiv_2404_09743.IsContinuousBiGFrame.symm`,
  `Papers.arxiv_2404_09743.IsContinuousBiGFrame.symm_iff`: symmetry of continuous bi-`g`-frames
  (Theorem 3.4).
- `Papers.arxiv_2404_09743.isSelfAdjoint_biGFrameOp`,
  `Papers.arxiv_2404_09743.opNorm_biGFrameOp_le`,
  `Papers.arxiv_2404_09743.biGFrameOp_nonneg`,
  `Papers.arxiv_2404_09743.isStrictlyPositive_biGFrameOp`,
  `Papers.arxiv_2404_09743.isUnit_biGFrameOp`,
  `Papers.arxiv_2404_09743.opNorm_inv_biGFrameOp_le`: self-adjointness, positivity,
  invertibility, and inverse norm bound `‖S_{Φ,Ψ}⁻¹‖ ≤ A⁻¹` of the continuous bi-`g`-frame
  operator (Proposition 4.1).
- `Papers.arxiv_2404_09743.canonicalDualLeft`,
  `Papers.arxiv_2404_09743.canonicalDualRight`,
  `Papers.arxiv_2404_09743.reconstruction_left`,
  `Papers.arxiv_2404_09743.reconstruction_right`,
  `Papers.arxiv_2404_09743.canonicalDual_isContinuousBiGBessel`: canonical dual families,
  reconstruction formulas (Theorem 4.2), and dual bi-`g`-Bessel bound `A⁻¹` (Lemma 4.3).
- `Papers.arxiv_2404_09743.norm_integral_inner_le_sqrt_mul`,
  `Papers.arxiv_2404_09743.norm_integral_adjoint_le_sqrt_mul`,
  `Papers.arxiv_2404_09743.bessel_stability_general`,
  `Papers.arxiv_2404_09743.bessel_stability_additive`,
  `Papers.arxiv_2404_09743.bessel_stability_weighted`: Cauchy–Schwarz estimates for
  continuous `g`-Bessel sequences and stability theorems for continuous bi-`g`-Bessel sequences
  (Theorem 5.1, Corollary 5.2, and Theorem 5.3).

## Source correspondence

- `main.tex`, Section 3 (`main.tex:140-200`), Section 4
  (`main.tex:201-279`), and Section 5 (`main.tex:281-364`).
- In Corollary 5.2 (`main.tex:334,342`), the perturbation hypothesis prints
  `‖∫_Ω (Ψ_ω^* Φ_ω - Ψ_ω^* Φ_ω) f‖ ≤ D ‖f‖` instead of `‖∫_Ω (Ψ_ω^* Φ_ω - Γ_ω^* Λ_ω) f‖ ≤ D ‖f‖`;
  `bessel_stability_additive` formalizes the intended perturbation hypothesis.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_09743

open MeasureTheory Filter Topology
open scoped InnerProductSpace InnerProduct

/-! ### Section 3: Properties, Functional Example, and Symmetry of Continuous bi-g-Frames -/

section FunctionalFrameOp

variable {𝕜 Ω H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Rank-one bounded linear functional `f ↦ ⟪v ω, f⟫_𝕜` induced by a vector family `v : Ω → H`
(Example 3.3). -/
def functionalFrameOp (v : Ω → H) (ω : Ω) : H →L[𝕜] 𝕜 :=
  innerSL 𝕜 (v ω)

/-- Definitional equation for `functionalFrameOp`. -/
theorem functionalFrameOp_def (v : Ω → H) (ω : Ω) :
    functionalFrameOp v ω = innerSL 𝕜 (v ω) := by
  unfold functionalFrameOp
  rfl

/-- Evaluation of `functionalFrameOp`. -/
@[simp, grind =]
theorem functionalFrameOp_apply (v : Ω → H) (ω : Ω) (f : H) :
    functionalFrameOp v ω f = ⟪v ω, f⟫_𝕜 := by
  unfold functionalFrameOp
  rfl

end FunctionalFrameOp

section Section3Intro

variable {𝕜 Ω H : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {K : Ω → Type*} [∀ ω, NormedAddCommGroup (K ω)]
  [∀ ω, InnerProductSpace 𝕜 (K ω)] [∀ ω, CompleteSpace (K ω)]

/-- **Remark 3.2(1) (`main.tex:159`).** If `(Φ, Φ)` is a continuous bi-`g`-frame for `H` with
bounds `A, B`, then `Φ` is a continuous `g`-frame for `H` with bounds `A, B`. -/
theorem isContinuousGFrame_of_isContinuousBiGFrame_self
    {μ : Measure Ω} {Φ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Φ A B) :
    IsContinuousGFrame μ Φ A B := by
  rcases isContinuousBiGFrame_iff.mp h with ⟨hA, hAB, hf⟩
  rw [isContinuousGFrame_iff]
  refine ⟨hA, hAB, fun f ↦ ?_⟩
  rcases hf f with ⟨hint, _, hlo, hhi⟩
  have hint_inner : Integrable (fun ω ↦ ⟪Φ ω f, Φ ω f⟫_𝕜) μ := integrable_inner_pair hint f
  have hint_norm : Integrable (fun ω ↦ ‖Φ ω f‖ ^ 2) μ := by
    refine (RCLike.reCLM.integrable_comp hint_inner).congr (.of_forall fun ω ↦ ?_)
    exact inner_self_eq_norm_sq (Φ ω f)
  have hre_eq : RCLike.re (∫ ω, ⟪Φ ω f, Φ ω f⟫_𝕜 ∂μ) = ∫ ω, ‖Φ ω f‖ ^ 2 ∂μ := by
    rw [← integral_re hint_inner]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    exact inner_self_eq_norm_sq (Φ ω f)
  rw [hre_eq] at hlo hhi
  exact ⟨hint_norm, hlo, hhi⟩

/-- **Remark 3.2(2) (`main.tex:160`).** If `(Φ, Φ ∘ C)` is a continuous bi-`g`-frame for `H` with
`C : H ≃L[𝕜] H`, then `Φ` is a continuous `C`-controlled `g`-frame for `H`. -/
theorem isControlledContinuousGFrame_of_isContinuousBiGFrame
    {μ : Measure Ω} {C : H ≃L[𝕜] H} {Φ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ (fun ω ↦ (Φ ω).comp (C : H →L[𝕜] H)) A B) :
    IsControlledContinuousGFrame μ C Φ A B :=
  isControlledContinuousGFrame_iff.mpr h

/-- **Remark 3.2(3) (`main.tex:161`).** If `(Φ ∘ C₁, Φ ∘ C₂)` is a continuous bi-`g`-frame for `H`
with `C₁, C₂ : H ≃L[𝕜] H`, then `Φ` is a continuous `(C₁, C₂)`-controlled `g`-frame for `H`. -/
theorem isBiControlledContinuousGFrame_of_isContinuousBiGFrame
    {μ : Measure Ω} {C₁ C₂ : H ≃L[𝕜] H} {Φ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ (fun ω ↦ (Φ ω).comp (C₁ : H →L[𝕜] H))
      (fun ω ↦ (Φ ω).comp (C₂ : H →L[𝕜] H)) A B) :
    IsBiControlledContinuousGFrame μ C₁ C₂ Φ A B :=
  isBiControlledContinuousGFrame_iff.mpr h

end Section3Intro

section ScalarBiframe

variable {𝕜 Ω H : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A pair `(α, β)` of measurable families `Ω → H` is a continuous scalar biframe for `H` with
bounds `0 < A ≤ B` if `ω ↦ ⟪α ω, f⟫_𝕜 • β ω` is Bochner-integrable and
`∫ ω, ⟪f, α ω⟫_𝕜 * ⟪β ω, f⟫_𝕜 ∂μ` is real and lies in `[A * ‖f‖ ^ 2, B * ‖f‖ ^ 2]` for every
`f ∈ H` (Example 3.3). -/
def IsContinuousScalarBiframe
    (μ : Measure Ω) (α β : Ω → H) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ f : H,
    Integrable (fun ω ↦ ⟪α ω, f⟫_𝕜 • β ω) μ ∧
      RCLike.im (∫ ω, ⟪f, α ω⟫_𝕜 * ⟪β ω, f⟫_𝕜 ∂μ) = 0 ∧
      A * ‖f‖ ^ 2 ≤ RCLike.re (∫ ω, ⟪f, α ω⟫_𝕜 * ⟪β ω, f⟫_𝕜 ∂μ) ∧
      RCLike.re (∫ ω, ⟪f, α ω⟫_𝕜 * ⟪β ω, f⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2

/-- Characterization of `IsContinuousScalarBiframe`. -/
theorem isContinuousScalarBiframe_iff
    {μ : Measure Ω} {α β : Ω → H} {A B : ℝ} :
    IsContinuousScalarBiframe (𝕜 := 𝕜) μ α β A B ↔
      0 < A ∧ A ≤ B ∧ ∀ f : H,
        Integrable (fun ω ↦ ⟪α ω, f⟫_𝕜 • β ω) μ ∧
          RCLike.im (∫ ω, ⟪f, α ω⟫_𝕜 * ⟪β ω, f⟫_𝕜 ∂μ) = 0 ∧
          A * ‖f‖ ^ 2 ≤ RCLike.re (∫ ω, ⟪f, α ω⟫_𝕜 * ⟪β ω, f⟫_𝕜 ∂μ) ∧
          RCLike.re (∫ ω, ⟪f, α ω⟫_𝕜 * ⟪β ω, f⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2 :=
  Iff.rfl

omit [MeasurableSpace Ω] in
private lemma adjoint_functionalFrameOp_apply [CompleteSpace H] (v : Ω → H) (ω : Ω) (c : 𝕜) :
    (functionalFrameOp v ω).adjoint c = c • v ω := by
  apply ext_inner_left 𝕜
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right, functionalFrameOp_apply, inner_smul_right,
    RCLike.inner_apply, inner_conj_symm, mul_comm]

/-- **Example 3.3 (`main.tex:164-177`).** If `(α, β)` is a continuous scalar biframe for `H`
with bounds `A, B`, then the induced rank-one functional families
`(functionalFrameOp α, functionalFrameOp β)` form a continuous bi-`g`-frame for `H` with respect
to `{𝕜}_{ω ∈ Ω}` with bounds `A, B`. -/
theorem isContinuousBiGFrame_functional_of_scalarBiframe [CompleteSpace H]
    {μ : Measure Ω} {α β : Ω → H} {A B : ℝ}
    (h : IsContinuousScalarBiframe (𝕜 := 𝕜) μ α β A B) :
    IsContinuousBiGFrame (K := fun _ ↦ 𝕜) μ
      (functionalFrameOp α) (functionalFrameOp β) A B := by
  rcases isContinuousScalarBiframe_iff.mp h with ⟨hA, hAB, hf⟩
  rw [isContinuousBiGFrame_iff]
  refine ⟨hA, hAB, fun f ↦ ?_⟩
  rcases hf f with ⟨hint, him, hlo, hhi⟩
  have hint' : Integrable
      (fun ω ↦ (functionalFrameOp (𝕜 := 𝕜) β ω).adjoint
        (functionalFrameOp (𝕜 := 𝕜) α ω f)) μ := by
    refine hint.congr (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [functionalFrameOp_apply (𝕜 := 𝕜), adjoint_functionalFrameOp_apply]
  have hinner_eq : ∫ ω, ⟪functionalFrameOp (𝕜 := 𝕜) α ω f,
      functionalFrameOp (𝕜 := 𝕜) β ω f⟫_𝕜 ∂μ =
      ∫ ω, ⟪f, α ω⟫_𝕜 * ⟪β ω, f⟫_𝕜 ∂μ := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [functionalFrameOp_apply, functionalFrameOp_apply, RCLike.inner_apply, mul_comm,
      inner_conj_symm]
  rw [hinner_eq]
  exact ⟨hint', him, hlo, hhi⟩

end ScalarBiframe

section Section3Symm

variable {𝕜 Ω H : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {K : Ω → Type*} [∀ ω, NormedAddCommGroup (K ω)]
  [∀ ω, InnerProductSpace 𝕜 (K ω)] [∀ ω, CompleteSpace (K ω)]

/-- **Theorem 3.4, forward direction (`main.tex:178-200`).** If `(Φ, Ψ)` is a continuous
bi-`g`-frame with bounds `A, B` and `ω ↦ Φ_ω^* Ψ_ω f` is Bochner-integrable for every `f ∈ H`,
then `(Ψ, Φ)` is also a continuous bi-`g`-frame with bounds `A, B`. -/
theorem IsContinuousBiGFrame.symm {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B)
    (hint_symm : ∀ f : H, Integrable (fun ω ↦ (Φ ω).adjoint (Ψ ω f)) μ) :
    IsContinuousBiGFrame μ Ψ Φ A B := by
  rcases isContinuousBiGFrame_iff.mp h with ⟨hA, hAB, hf⟩
  rw [isContinuousBiGFrame_iff]
  refine ⟨hA, hAB, fun f ↦ ?_⟩
  rcases hf f with ⟨hint, him, hlo, hhi⟩
  have hconj_eq : ∫ ω, ⟪Ψ ω f, Φ ω f⟫_𝕜 ∂μ = starRingEnd 𝕜 (∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ) := by
    have h1 : ∫ ω, ⟪Ψ ω f, Φ ω f⟫_𝕜 ∂μ =
        ∫ ω, (RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜) ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ := by
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      exact (inner_conj_symm _ _).symm
    rw [h1, (RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜).integral_comp_comm (fun ω ↦ ⟪Φ ω f, Ψ ω f⟫_𝕜)]
    rfl
  refine ⟨hint_symm f, ?_, ?_, ?_⟩
  · rw [hconj_eq, RCLike.conj_im, him, neg_zero]
  · rw [hconj_eq, RCLike.conj_re]
    exact hlo
  · rw [hconj_eq, RCLike.conj_re]
    exact hhi

/-- **Theorem 3.4 (`main.tex:178-200`).** When both `ω ↦ Ψ_ω^* Φ_ω f` and `ω ↦ Φ_ω^* Ψ_ω f`
are Bochner-integrable for all `f ∈ H`, `(Φ, Ψ)` is a continuous bi-`g`-frame with bounds `A, B`
if and only if `(Ψ, Φ)` is a continuous bi-`g`-frame with bounds `A, B`. -/
theorem IsContinuousBiGFrame.symm_iff {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ}
    (hint₁ : ∀ f : H, Integrable (fun ω ↦ (Ψ ω).adjoint (Φ ω f)) μ)
    (hint₂ : ∀ f : H, Integrable (fun ω ↦ (Φ ω).adjoint (Ψ ω f)) μ) :
    IsContinuousBiGFrame μ Φ Ψ A B ↔ IsContinuousBiGFrame μ Ψ Φ A B :=
  ⟨fun h ↦ h.symm hint₂, fun h ↦ h.symm hint₁⟩

end Section3Symm

/-! ### Section 4: Continuous bi-g-Frame Operator, Reconstruction, and Canonical Duals -/

section Section4

variable {Ω H : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Ω → Type*} [∀ ω, NormedAddCommGroup (K ω)]
  [∀ ω, InnerProductSpace ℂ (K ω)] [∀ ω, CompleteSpace (K ω)]

private lemma isSelfAdjoint_of_im_inner_self_eq_zero (S : H →L[ℂ] H)
    (him : ∀ x : H, RCLike.im ⟪S x, x⟫_ℂ = 0) : IsSelfAdjoint S := by
  have hconj : ∀ z : H, starRingEnd ℂ ⟪S z, z⟫_ℂ = ⟪S z, z⟫_ℂ :=
    fun z ↦ Complex.conj_eq_iff_im.mpr (him z)
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  have hpol_uv := inner_map_polarization (S : H →ₗ[ℂ] H) u v
  have hpol_vu := inner_map_polarization (S : H →ₗ[ℂ] H) v u
  have hneg : ⟪S (u - v), u - v⟫_ℂ = ⟪S (v - u), v - u⟫_ℂ := by
    have huv : u - v = -(v - u) := by abel
    rw [huv, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hi_plus : ⟪S (u + Complex.I • v), u + Complex.I • v⟫_ℂ =
      ⟪S (v - Complex.I • u), v - Complex.I • u⟫_ℂ := by
    have huv : u + Complex.I • v = Complex.I • (v - Complex.I • u) := by
      rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
    rw [huv, map_smul, inner_smul_left, inner_smul_right, Complex.conj_I,
      ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hi_minus : ⟪S (u - Complex.I • v), u - Complex.I • v⟫_ℂ =
      ⟪S (v + Complex.I • u), v + Complex.I • u⟫_ℂ := by
    have huv : u - Complex.I • v = (-Complex.I) • (v + Complex.I • u) := by
      rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg]
      module
    rw [huv, map_smul, inner_smul_left, inner_smul_right, map_neg, Complex.conj_I, neg_neg,
      ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have hconj_pol : starRingEnd ℂ ((4 : ℂ) * ⟪S u, v⟫_ℂ) = (4 : ℂ) * ⟪S v, u⟫_ℂ := by
    change starRingEnd ℂ ((4 : ℂ) * ⟪(S : H →ₗ[ℂ] H) u, v⟫_ℂ) =
      (4 : ℂ) * ⟪(S : H →ₗ[ℂ] H) v, u⟫_ℂ
    rw [hpol_vu, mul_div_cancel₀ _ h4, hpol_uv, mul_div_cancel₀ _ h4]
    simp only [map_sub, map_add, map_mul, Complex.conj_I]
    simp only [← map_add (S : H →ₗ[ℂ] H), ← map_sub (S : H →ₗ[ℂ] H)]
    change starRingEnd ℂ ⟪S (v + u), v + u⟫_ℂ - starRingEnd ℂ ⟪S (v - u), v - u⟫_ℂ +
        (-Complex.I) * starRingEnd ℂ ⟪S (v + Complex.I • u), v + Complex.I • u⟫_ℂ -
        (-Complex.I) * starRingEnd ℂ ⟪S (v - Complex.I • u), v - Complex.I • u⟫_ℂ =
      ⟪S (u + v), u + v⟫_ℂ - ⟪S (u - v), u - v⟫_ℂ +
        Complex.I * ⟪S (u + Complex.I • v), u + Complex.I • v⟫_ℂ -
        Complex.I * ⟪S (u - Complex.I • v), u - Complex.I • v⟫_ℂ
    rw [hconj, hconj, hconj, hconj, add_comm v u, hneg, hi_plus, hi_minus]
    ring
  have hscale : (4 : ℂ) * ⟪S u, v⟫_ℂ = (4 : ℂ) * ⟪u, S v⟫_ℂ := by
    calc (4 : ℂ) * ⟪S u, v⟫_ℂ
        = starRingEnd ℂ (starRingEnd ℂ ((4 : ℂ) * ⟪S u, v⟫_ℂ)) :=
            (starRingEnd_self_apply _).symm
      _ = starRingEnd ℂ ((4 : ℂ) * ⟪S v, u⟫_ℂ) := by rw [hconj_pol]
      _ = (4 : ℂ) * ⟪u, S v⟫_ℂ := by
            rw [map_mul, ← inner_conj_symm, starRingEnd_self_apply, map_ofNat]
  exact mul_left_cancel₀ h4 hscale

/-- **Proposition 4.1(1) (`main.tex:207,210-218`).** The continuous bi-`g`-frame operator
`S_{Φ,Ψ} = biGFrameOp h` is self-adjoint. -/
theorem isSelfAdjoint_biGFrameOp
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) :
    IsSelfAdjoint (biGFrameOp h) := by
  refine isSelfAdjoint_of_im_inner_self_eq_zero (biGFrameOp h) fun x ↦ ?_
  rw [inner_biGFrameOp_self]
  exact ((isContinuousBiGFrame_iff.mp h).2.2 x).2.1

/-- **Proposition 4.1(3), lower Loewner bound (`main.tex:231-233`).** `A • 1 ≤ biGFrameOp h`. -/
theorem smul_one_le_biGFrameOp
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) :
    A • (1 : H →L[ℂ] H) ≤ biGFrameOp h := by
  rw [ContinuousLinearMap.smul_one_le_iff_lowerFormBoundOn (isSelfAdjoint_biGFrameOp h),
    ContinuousLinearMap.lowerFormBoundOn_iff]
  intro x _
  rw [inner_biGFrameOp_self]
  exact ((isContinuousBiGFrame_iff.mp h).2.2 x).2.2.1

/-- **Proposition 4.1(3), upper Loewner bound (`main.tex:231-233`).** `biGFrameOp h ≤ B • 1`. -/
theorem biGFrameOp_le_smul_one
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) :
    biGFrameOp h ≤ B • (1 : H →L[ℂ] H) := by
  rw [ContinuousLinearMap.le_smul_one_iff_upperFormBoundOn (isSelfAdjoint_biGFrameOp h),
    ContinuousLinearMap.upperFormBoundOn_iff]
  intro x _
  rw [inner_biGFrameOp_self]
  exact ((isContinuousBiGFrame_iff.mp h).2.2 x).2.2.2

/-- **Proposition 4.1(2) (`main.tex:225-228`).** The continuous bi-`g`-frame operator satisfies
`‖biGFrameOp h‖ ≤ B`. -/
theorem opNorm_biGFrameOp_le
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) :
    ‖biGFrameOp h‖ ≤ B := by
  have hspec := isContinuousBiGFrame_iff.mp h
  exact (isSelfAdjoint_biGFrameOp h).opNorm_le_of_bounds hspec.1.le hspec.2.1
    (smul_one_le_biGFrameOp h) (biGFrameOp_le_smul_one h)

/-- **Proposition 4.1(3) (`main.tex:233`).** The continuous bi-`g`-frame operator is positive
(`0 ≤ biGFrameOp h`). -/
theorem biGFrameOp_nonneg
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) :
    0 ≤ biGFrameOp h := by
  have hspec := isContinuousBiGFrame_iff.mp h
  rw [ContinuousLinearMap.le_def, sub_zero, ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_biGFrameOp h, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_biGFrameOp_self]
  exact (mul_nonneg hspec.1.le (sq_nonneg ‖x‖)).trans (hspec.2.2 x).2.2.1

/-- The continuous bi-`g`-frame operator is strictly positive
(`IsStrictlyPositive (biGFrameOp h)`). -/
theorem isStrictlyPositive_biGFrameOp
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) :
    IsStrictlyPositive (biGFrameOp h) :=
  ContinuousLinearMap.isStrictlyPositive_of_smul_one_le (isSelfAdjoint_biGFrameOp h)
    (isContinuousBiGFrame_iff.mp h).1 (smul_one_le_biGFrameOp h)

/-- **Proposition 4.1(4) (`main.tex:234`).** The continuous bi-`g`-frame operator is invertible
(`IsUnit (biGFrameOp h)`). -/
theorem isUnit_biGFrameOp
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) :
    IsUnit (biGFrameOp h) :=
  (isStrictlyPositive_biGFrameOp h).isUnit

/-- Right inverse identity `biGFrameOp h ∘L Ring.inverse (biGFrameOp h) = 1`. -/
theorem biGFrameOp_comp_inv
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) :
    biGFrameOp h ∘L Ring.inverse (biGFrameOp h) = 1 :=
  Ring.mul_inverse_cancel (biGFrameOp h) (isUnit_biGFrameOp h)

/-- Left inverse identity `Ring.inverse (biGFrameOp h) ∘L biGFrameOp h = 1`. -/
theorem inv_comp_biGFrameOp
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) :
    Ring.inverse (biGFrameOp h) ∘L biGFrameOp h = 1 :=
  Ring.inverse_mul_cancel (biGFrameOp h) (isUnit_biGFrameOp h)

/-- Pointwise right inverse identity `biGFrameOp h (Ring.inverse (biGFrameOp h) f) = f`. -/
theorem biGFrameOp_apply_inv
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) (f : H) :
    biGFrameOp h (Ring.inverse (biGFrameOp h) f) = f :=
  DFunLike.congr_fun (biGFrameOp_comp_inv h) f

/-- Pointwise left inverse identity `Ring.inverse (biGFrameOp h) (biGFrameOp h f) = f`. -/
theorem inv_apply_biGFrameOp
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) (f : H) :
    Ring.inverse (biGFrameOp h) (biGFrameOp h f) = f :=
  DFunLike.congr_fun (inv_comp_biGFrameOp h) f

/-- The inverse `Ring.inverse (biGFrameOp h)` of the continuous bi-`g`-frame operator is
self-adjoint. -/
theorem isSelfAdjoint_inv_biGFrameOp
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) :
    IsSelfAdjoint (Ring.inverse (biGFrameOp h)) := by
  have hsa : (biGFrameOp h).adjoint = biGFrameOp h :=
    (isSelfAdjoint_biGFrameOp h).adjoint_eq
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  have h1 : (Ring.inverse (biGFrameOp h)).adjoint ∘L biGFrameOp h = 1 := by
    calc (Ring.inverse (biGFrameOp h)).adjoint ∘L biGFrameOp h
        = (Ring.inverse (biGFrameOp h)).adjoint ∘L (biGFrameOp h).adjoint := by rw [hsa]
      _ = (biGFrameOp h ∘L Ring.inverse (biGFrameOp h)).adjoint :=
          (ContinuousLinearMap.adjoint_comp _ _).symm
      _ = (1 : H →L[ℂ] H).adjoint := by rw [biGFrameOp_comp_inv h]
      _ = 1 := ContinuousLinearMap.adjoint_one
  calc (Ring.inverse (biGFrameOp h)).adjoint
      = (Ring.inverse (biGFrameOp h)).adjoint ∘L
          (biGFrameOp h ∘L Ring.inverse (biGFrameOp h)) := by
          rw [biGFrameOp_comp_inv h]
          ext x
          simp
    _ = ((Ring.inverse (biGFrameOp h)).adjoint ∘L biGFrameOp h) ∘L
          Ring.inverse (biGFrameOp h) :=
          (ContinuousLinearMap.comp_assoc _ _ _).symm
    _ = Ring.inverse (biGFrameOp h) := by
          rw [h1]
          ext x
          simp

/-- **Proposition 4.1(5) (`main.tex:207,235-242`).** The inverse of the continuous bi-`g`-frame
operator satisfies `‖Ring.inverse (biGFrameOp h)‖ ≤ A⁻¹`. -/
theorem opNorm_inv_biGFrameOp_le
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) :
    ‖Ring.inverse (biGFrameOp h)‖ ≤ A⁻¹ := by
  have hspec := isContinuousBiGFrame_iff.mp h
  have hcoercive : ∀ g : H, A * ‖g‖ ≤ ‖biGFrameOp h g‖ := by
    intro g
    by_cases hg : g = 0
    · simp [hg]
    · have hquad : A * ‖g‖ ^ 2 ≤ ‖biGFrameOp h g‖ * ‖g‖ := by
        calc A * ‖g‖ ^ 2 ≤ RCLike.re (∫ ω, ⟪Φ ω g, Ψ ω g⟫_ℂ ∂μ) := (hspec.2.2 g).2.2.1
          _ = RCLike.re ⟪biGFrameOp h g, g⟫_ℂ := by rw [inner_biGFrameOp_self]
          _ ≤ ‖⟪biGFrameOp h g, g⟫_ℂ‖ := RCLike.re_le_norm _
          _ ≤ ‖biGFrameOp h g‖ * ‖g‖ := norm_inner_le_norm _ _
      have hmul : (A * ‖g‖) * ‖g‖ ≤ ‖biGFrameOp h g‖ * ‖g‖ := by
        calc (A * ‖g‖) * ‖g‖ = A * ‖g‖ ^ 2 := by ring
          _ ≤ ‖biGFrameOp h g‖ * ‖g‖ := hquad
      exact le_of_mul_le_mul_right hmul (norm_pos_iff.mpr hg)
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hspec.1.le) fun f ↦ ?_
  have h1 := hcoercive (Ring.inverse (biGFrameOp h) f)
  rw [biGFrameOp_apply_inv] at h1
  rw [inv_mul_eq_div, le_div_iff₀' hspec.1]
  exact h1

/-- Canonical left dual family `Φ̃_ω = Φ_ω ∘ S_{Φ,Ψ}⁻¹` (`main.tex:258`). -/
def canonicalDualLeft
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) (ω : Ω) : H →L[ℂ] K ω :=
  (Φ ω).comp (Ring.inverse (biGFrameOp h))

/-- Definitional equation for `canonicalDualLeft`. -/
theorem canonicalDualLeft_def
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) (ω : Ω) :
    canonicalDualLeft h ω = (Φ ω).comp (Ring.inverse (biGFrameOp h)) := by
  unfold canonicalDualLeft
  rfl

/-- Evaluation of `canonicalDualLeft`. -/
@[simp, grind =]
theorem canonicalDualLeft_apply
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) (ω : Ω) (f : H) :
    canonicalDualLeft h ω f = Φ ω (Ring.inverse (biGFrameOp h) f) := by
  unfold canonicalDualLeft
  rfl

/-- Canonical right dual family `Ψ̃_ω = Ψ_ω ∘ S_{Φ,Ψ}⁻¹` (`main.tex:258`). -/
def canonicalDualRight
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) (ω : Ω) : H →L[ℂ] K ω :=
  (Ψ ω).comp (Ring.inverse (biGFrameOp h))

/-- Definitional equation for `canonicalDualRight`. -/
theorem canonicalDualRight_def
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) (ω : Ω) :
    canonicalDualRight h ω = (Ψ ω).comp (Ring.inverse (biGFrameOp h)) := by
  unfold canonicalDualRight
  rfl

/-- Evaluation of `canonicalDualRight`. -/
@[simp, grind =]
theorem canonicalDualRight_apply
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) (ω : Ω) (f : H) :
    canonicalDualRight h ω f = Ψ ω (Ring.inverse (biGFrameOp h) f) := by
  unfold canonicalDualRight
  rfl

/-- **Theorem 4.2(1) (`main.tex:245-254,260`).** Left reconstruction formula:
`f = ∫ ω, Ψ_ω^* Φ̃_ω f ∂μ` for every `f ∈ H`. -/
theorem reconstruction_left
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) (f : H) :
    ∫ ω, (Ψ ω).adjoint (canonicalDualLeft h ω f) ∂μ = f := by
  calc ∫ ω, (Ψ ω).adjoint (canonicalDualLeft h ω f) ∂μ
      = ∫ ω, (Ψ ω).adjoint (Φ ω (Ring.inverse (biGFrameOp h) f)) ∂μ := by
          simp only [canonicalDualLeft_apply]
    _ = biGFrameOp h (Ring.inverse (biGFrameOp h) f) := (biGFrameOp_apply h _).symm
    _ = f := biGFrameOp_apply_inv h f

/-- **Theorem 4.2(2) (`main.tex:245-256,263`).** Right reconstruction formula:
`f = ∫ ω, (Ψ̃_ω)^* Φ_ω f ∂μ` for every `f ∈ H`. -/
theorem reconstruction_right
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) (f : H) :
    ∫ ω, (canonicalDualRight h ω).adjoint (Φ ω f) ∂μ = f := by
  have hint_f := ((isContinuousBiGFrame_iff.mp h).2.2 f).1
  have hadj : ∀ ω : Ω, (canonicalDualRight h ω).adjoint (Φ ω f) =
      Ring.inverse (biGFrameOp h) ((Ψ ω).adjoint (Φ ω f)) := by
    intro ω
    rw [canonicalDualRight_def, ContinuousLinearMap.adjoint_comp,
      (isSelfAdjoint_inv_biGFrameOp h).adjoint_eq, ContinuousLinearMap.comp_apply]
  calc ∫ ω, (canonicalDualRight h ω).adjoint (Φ ω f) ∂μ
      = ∫ ω, Ring.inverse (biGFrameOp h) ((Ψ ω).adjoint (Φ ω f)) ∂μ :=
          integral_congr_ae (.of_forall hadj)
    _ = Ring.inverse (biGFrameOp h) (∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ) :=
          (Ring.inverse (biGFrameOp h)).integral_comp_comm hint_f
    _ = Ring.inverse (biGFrameOp h) (biGFrameOp h f) := by rw [← biGFrameOp_apply h f]
    _ = f := inv_apply_biGFrameOp h f

/-- **Lemma 4.3 (`main.tex:265-279`).** The canonical dual pair `(Φ̃, Ψ̃)` is a continuous
bi-`g`-Bessel sequence for `H` with bound `A⁻¹`. -/
theorem canonicalDual_isContinuousBiGBessel
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) :
    IsContinuousBiGBessel μ (canonicalDualLeft h) (canonicalDualRight h) A⁻¹ := by
  have hspec := isContinuousBiGFrame_iff.mp h
  rw [isContinuousBiGBessel_iff]
  refine ⟨inv_pos.mpr hspec.1, fun f ↦ ?_⟩
  set g : H := Ring.inverse (biGFrameOp h) f
  have hint : Integrable
      (fun ω ↦ (canonicalDualRight h ω).adjoint (canonicalDualLeft h ω f)) μ := by
    have hfun : (fun ω ↦ (canonicalDualRight h ω).adjoint (canonicalDualLeft h ω f)) =
        fun ω ↦ Ring.inverse (biGFrameOp h) ((Ψ ω).adjoint (Φ ω g)) := by
      ext ω
      rw [canonicalDualRight_def, ContinuousLinearMap.adjoint_comp,
        (isSelfAdjoint_inv_biGFrameOp h).adjoint_eq, ContinuousLinearMap.comp_apply,
        canonicalDualLeft_apply]
    rw [hfun]
    exact (Ring.inverse (biGFrameOp h)).integrable_comp (hspec.2.2 g).1
  have hinner_eq : ∫ ω, ⟪canonicalDualLeft h ω f, canonicalDualRight h ω f⟫_ℂ ∂μ =
      ⟪f, Ring.inverse (biGFrameOp h) f⟫_ℂ := by
    calc ∫ ω, ⟪canonicalDualLeft h ω f, canonicalDualRight h ω f⟫_ℂ ∂μ
        = ∫ ω, ⟪Φ ω g, Ψ ω g⟫_ℂ ∂μ := by
            simp only [canonicalDualLeft_apply, canonicalDualRight_apply, g]
      _ = ⟪biGFrameOp h g, g⟫_ℂ := (inner_biGFrameOp_self h g).symm
      _ = ⟪f, Ring.inverse (biGFrameOp h) f⟫_ℂ := by rw [biGFrameOp_apply_inv]
  have hbound : ‖∫ ω, ⟪canonicalDualLeft h ω f, canonicalDualRight h ω f⟫_ℂ ∂μ‖ ≤
      A⁻¹ * ‖f‖ ^ 2 := by
    rw [hinner_eq]
    calc ‖⟪f, Ring.inverse (biGFrameOp h) f⟫_ℂ‖
        ≤ ‖f‖ * ‖Ring.inverse (biGFrameOp h) f‖ := norm_inner_le_norm _ _
      _ ≤ ‖f‖ * (‖Ring.inverse (biGFrameOp h)‖ * ‖f‖) := by
          gcongr
          exact (Ring.inverse (biGFrameOp h)).le_opNorm f
      _ ≤ ‖f‖ * (A⁻¹ * ‖f‖) := by
          gcongr
          exact opNorm_inv_biGFrameOp_le h
      _ = A⁻¹ * ‖f‖ ^ 2 := by ring
  exact ⟨hint, hbound⟩

end Section4

/-! ### Section 5: Cauchy–Schwarz for g-Bessel Sequences and Stability Theorems -/

section Section5

variable {𝕜 Ω H : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [NormedSpace ℝ H]
  {K : Ω → Type*} [∀ ω, NormedAddCommGroup (K ω)]
  [∀ ω, InnerProductSpace 𝕜 (K ω)] [∀ ω, CompleteSpace (K ω)]

omit [CompleteSpace H] [NormedSpace ℝ H] [∀ ω, CompleteSpace (K ω)] in
private lemma integral_norm_mul_le_sqrt_mul_sqrt
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {B_Φ B_Ψ : ℝ}
    (hΦ : IsContinuousGBessel μ Φ B_Φ) (hΨ : IsContinuousGBessel μ Ψ B_Ψ)
    (f g : H) :
    Integrable (fun ω ↦ ‖Φ ω f‖ * ‖Ψ ω g‖) μ ∧
      ∫ ω, ‖Φ ω f‖ * ‖Ψ ω g‖ ∂μ ≤ Real.sqrt (B_Φ * B_Ψ) * (‖f‖ * ‖g‖) := by
  have hΦ_spec := isContinuousGBessel_iff.mp hΦ
  have hΨ_spec := isContinuousGBessel_iff.mp hΨ
  have hint_f : Integrable (fun ω ↦ ‖Φ ω f‖ ^ 2) μ := (hΦ_spec.2 f).1
  have hint_g : Integrable (fun ω ↦ ‖Ψ ω g‖ ^ 2) μ := (hΨ_spec.2 g).1
  have hmeas_f : AEStronglyMeasurable (fun ω ↦ ‖Φ ω f‖) μ := by
    have hfun : (fun ω ↦ ‖Φ ω f‖) = fun ω ↦ Real.sqrt (‖Φ ω f‖ ^ 2) := by
      ext ω
      exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [hfun]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hint_f.aestronglyMeasurable
  have hmeas_g : AEStronglyMeasurable (fun ω ↦ ‖Ψ ω g‖) μ := by
    have hfun : (fun ω ↦ ‖Ψ ω g‖) = fun ω ↦ Real.sqrt (‖Ψ ω g‖ ^ 2) := by
      ext ω
      exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [hfun]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hint_g.aestronglyMeasurable
  have hint_prod : Integrable (fun ω ↦ ‖Φ ω f‖ * ‖Ψ ω g‖) μ := by
    refine Integrable.mono' ((hint_f.add hint_g).div_const 2) (hmeas_f.mul hmeas_g)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    simp only [Pi.add_apply]
    have hsq : 0 ≤ (‖Φ ω f‖ - ‖Ψ ω g‖) ^ 2 := sq_nonneg _
    linarith [show (‖Φ ω f‖ - ‖Ψ ω g‖) ^ 2 =
      ‖Φ ω f‖ ^ 2 - 2 * (‖Φ ω f‖ * ‖Ψ ω g‖) + ‖Ψ ω g‖ ^ 2 by ring]
  set I_f : ℝ := ∫ ω, ‖Φ ω f‖ ^ 2 ∂μ
  set I_g : ℝ := ∫ ω, ‖Ψ ω g‖ ^ 2 ∂μ
  have hIf_nonneg : 0 ≤ I_f := integral_nonneg fun _ ↦ sq_nonneg _
  have hIg_nonneg : 0 ≤ I_g := integral_nonneg fun _ ↦ sq_nonneg _
  have hcs : ∫ ω, ‖Φ ω f‖ * ‖Ψ ω g‖ ∂μ ≤ Real.sqrt I_f * Real.sqrt I_g := by
    rcases eq_or_lt_of_le hIf_nonneg with hIf0 | hIf_pos
    · have hae : (fun ω ↦ ‖Φ ω f‖ ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_f).mp hIf0.symm
      have hprod_ae : (fun ω ↦ ‖Φ ω f‖ * ‖Ψ ω g‖) =ᵐ[μ] 0 := by
        filter_upwards [hae] with ω hω
        have h0 : ‖Φ ω f‖ = 0 := sq_eq_zero_iff.mp hω
        simp [h0]
      rw [integral_congr_ae hprod_ae, Pi.zero_def, integral_zero]
      positivity
    · rcases eq_or_lt_of_le hIg_nonneg with hIg0 | hIg_pos
      · have hae : (fun ω ↦ ‖Ψ ω g‖ ^ 2) =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_g).mp hIg0.symm
        have hprod_ae : (fun ω ↦ ‖Φ ω f‖ * ‖Ψ ω g‖) =ᵐ[μ] 0 := by
          filter_upwards [hae] with ω hω
          have h0 : ‖Ψ ω g‖ = 0 := sq_eq_zero_iff.mp hω
          simp [h0]
        rw [integral_congr_ae hprod_ae, Pi.zero_def, integral_zero]
        positivity
      · set a : ℝ := Real.sqrt I_g
        set b : ℝ := Real.sqrt I_f
        have ha : 0 < a := Real.sqrt_pos.mpr hIg_pos
        have hb : 0 < b := Real.sqrt_pos.mpr hIf_pos
        have hpt : ∀ ω : Ω, 2 * a * b * (‖Φ ω f‖ * ‖Ψ ω g‖) ≤
            a ^ 2 * ‖Φ ω f‖ ^ 2 + b ^ 2 * ‖Ψ ω g‖ ^ 2 := by
          intro ω
          have hsq : 0 ≤ (a * ‖Φ ω f‖ - b * ‖Ψ ω g‖) ^ 2 := sq_nonneg _
          linarith [show (a * ‖Φ ω f‖ - b * ‖Ψ ω g‖) ^ 2 =
            a ^ 2 * ‖Φ ω f‖ ^ 2 + b ^ 2 * ‖Ψ ω g‖ ^ 2 -
              2 * a * b * (‖Φ ω f‖ * ‖Ψ ω g‖) by ring]
        have hint_lhs : Integrable (fun ω ↦ 2 * a * b * (‖Φ ω f‖ * ‖Ψ ω g‖)) μ :=
          hint_prod.const_mul _
        have hint_rhs : Integrable (fun ω ↦ a ^ 2 * ‖Φ ω f‖ ^ 2 + b ^ 2 * ‖Ψ ω g‖ ^ 2) μ :=
          (hint_f.const_mul _).add (hint_g.const_mul _)
        have hmono := integral_mono hint_lhs hint_rhs hpt
        rw [integral_const_mul, integral_add (hint_f.const_mul _) (hint_g.const_mul _),
          integral_const_mul, integral_const_mul] at hmono
        have ha2 : a ^ 2 = I_g := Real.sq_sqrt hIg_nonneg
        have hb2 : b ^ 2 = I_f := Real.sq_sqrt hIf_nonneg
        rw [ha2, hb2] at hmono
        have hmul_le : (2 * a * b) * (∫ ω, ‖Φ ω f‖ * ‖Ψ ω g‖ ∂μ) ≤ (2 * a * b) * (b * a) := by
          have hrhs : I_g * I_f + I_f * I_g = (2 * a * b) * (b * a) := by
            calc I_g * I_f + I_f * I_g = 2 * I_g * I_f := by ring
              _ = 2 * a ^ 2 * b ^ 2 := by rw [ha2, hb2]
              _ = (2 * a * b) * (b * a) := by ring
          linarith
        exact le_of_mul_le_mul_left hmul_le (by positivity)
  refine ⟨hint_prod, ?_⟩
  calc ∫ ω, ‖Φ ω f‖ * ‖Ψ ω g‖ ∂μ
      ≤ Real.sqrt I_f * Real.sqrt I_g := hcs
    _ ≤ Real.sqrt (B_Φ * ‖f‖ ^ 2) * Real.sqrt (B_Ψ * ‖g‖ ^ 2) := by
        gcongr
        · exact (hΦ_spec.2 f).2
        · exact (hΨ_spec.2 g).2
    _ = (Real.sqrt B_Φ * ‖f‖) * (Real.sqrt B_Ψ * ‖g‖) := by
        rw [Real.sqrt_mul hΦ_spec.1.le, Real.sqrt_sq (norm_nonneg f),
          Real.sqrt_mul hΨ_spec.1.le, Real.sqrt_sq (norm_nonneg g)]
    _ = Real.sqrt (B_Φ * B_Ψ) * (‖f‖ * ‖g‖) := by
        rw [Real.sqrt_mul hΦ_spec.1.le]
        ring

omit [CompleteSpace H] [NormedSpace ℝ H] [∀ ω, CompleteSpace (K ω)] in
/-- **Cauchy–Schwarz inner-product estimate for continuous `g`-Bessel sequences
(`main.tex:312-314`).** If `Φ` and `Ψ` are continuous `g`-Bessel sequences with bounds `B_Φ` and
`B_Ψ`, and `ω ↦ ⟪Φ_ω f, Ψ_ω g⟫_𝕜` is integrable, then
`‖∫ ω, ⟪Φ_ω f, Ψ_ω g⟫_𝕜 ∂μ‖ ≤ √(B_Φ * B_Ψ) * (‖f‖ * ‖g‖)`. -/
theorem norm_integral_inner_le_sqrt_mul
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {B_Φ B_Ψ : ℝ}
    (hΦ : IsContinuousGBessel μ Φ B_Φ) (hΨ : IsContinuousGBessel μ Ψ B_Ψ)
    {f g : H} (hint : Integrable (fun ω ↦ ⟪Φ ω f, Ψ ω g⟫_𝕜) μ) :
    ‖∫ ω, ⟪Φ ω f, Ψ ω g⟫_𝕜 ∂μ‖ ≤ Real.sqrt (B_Φ * B_Ψ) * (‖f‖ * ‖g‖) := by
  obtain ⟨hint_prod, hbound⟩ := integral_norm_mul_le_sqrt_mul_sqrt hΦ hΨ f g
  calc ‖∫ ω, ⟪Φ ω f, Ψ ω g⟫_𝕜 ∂μ‖
      ≤ ∫ ω, ‖⟪Φ ω f, Ψ ω g⟫_𝕜‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖Φ ω f‖ * ‖Ψ ω g‖ ∂μ :=
        integral_mono hint.norm hint_prod fun ω ↦ norm_inner_le_norm _ _
    _ ≤ Real.sqrt (B_Φ * B_Ψ) * (‖f‖ * ‖g‖) := hbound

/-- **Cauchy–Schwarz operator-integral estimate for continuous `g`-Bessel sequences
(`main.tex:309-315`).** If `Φ` and `Ψ` are continuous `g`-Bessel sequences with bounds `B_Φ` and
`B_Ψ`, and `ω ↦ Ψ_ω^* Φ_ω f` is Bochner-integrable, then
`‖∫ ω, Ψ_ω^* Φ_ω f ∂μ‖ ≤ √(B_Φ * B_Ψ) * ‖f‖`. -/
theorem norm_integral_adjoint_le_sqrt_mul
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {B_Φ B_Ψ : ℝ}
    (hΦ : IsContinuousGBessel μ Φ B_Φ) (hΨ : IsContinuousGBessel μ Ψ B_Ψ)
    {f : H} (hint : Integrable (fun ω ↦ (Ψ ω).adjoint (Φ ω f)) μ) :
    ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ‖ ≤ Real.sqrt (B_Φ * B_Ψ) * ‖f‖ := by
  set I : H := ∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ
  by_cases hI : I = 0
  · rw [hI, norm_zero]
    positivity
  · have hquad : ‖I‖ * ‖I‖ ≤ (Real.sqrt (B_Φ * B_Ψ) * ‖f‖) * ‖I‖ := by
      calc ‖I‖ * ‖I‖ = ‖I‖ ^ 2 := (sq ‖I‖).symm
        _ = RCLike.re ⟪I, I⟫_𝕜 := (inner_self_eq_norm_sq I).symm
        _ ≤ ‖⟪I, I⟫_𝕜‖ := RCLike.re_le_norm _
        _ = ‖∫ ω, ⟪Φ ω f, Ψ ω I⟫_𝕜 ∂μ‖ := by rw [inner_integral_adjoint_left hint I]
        _ ≤ Real.sqrt (B_Φ * B_Ψ) * (‖f‖ * ‖I‖) :=
            norm_integral_inner_le_sqrt_mul hΦ hΨ (integrable_inner_pair hint I)
        _ = (Real.sqrt (B_Φ * B_Ψ) * ‖f‖) * ‖I‖ := by ring
    exact le_of_mul_le_mul_right hquad (norm_pos_iff.mpr hI)

omit [NormedSpace ℝ H] in
private lemma norm_le_sqrt_div_mul_norm_of_isContinuousBiGFrame
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ}
    (hframe : IsContinuousBiGFrame μ Φ Ψ A B) (f : H) :
    ‖f‖ ≤ Real.sqrt (B / A) * ‖f‖ := by
  have hspec := isContinuousBiGFrame_iff.mp hframe
  have h1 : (1 : ℝ) ≤ B / A := (one_le_div hspec.1).mpr hspec.2.1
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (B / A) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h1
  calc ‖f‖ = 1 * ‖f‖ := (one_mul _).symm
    _ ≤ Real.sqrt (B / A) * ‖f‖ := mul_le_mul_of_nonneg_right hsqrt (norm_nonneg f)

private lemma bessel_stability_raw
    {μ : Measure Ω} {Φ Ψ Λ Γ : ∀ ω : Ω, H →L[𝕜] K ω} {B_Φ B_Ψ A B α β γ' : ℝ}
    (hΦ : IsContinuousGBessel μ Φ B_Φ) (hΨ : IsContinuousGBessel μ Ψ B_Ψ)
    (hframe : IsContinuousBiGFrame μ Φ Ψ A B)
    (hint_pert : ∀ f : H, Integrable (fun ω ↦ (Γ ω).adjoint (Λ ω f)) μ)
    (hα0 : 0 ≤ α) (_hβ0 : 0 ≤ β) (hβ1 : β < 1) (hγ0 : 0 ≤ γ')
    (hpert : ∀ f : H,
      ‖∫ ω, ((Ψ ω).adjoint (Φ ω f) - (Γ ω).adjoint (Λ ω f)) ∂μ‖ ≤
        α * ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ‖ +
        β * ‖∫ ω, (Γ ω).adjoint (Λ ω f) ∂μ‖ + γ' * ‖f‖) :
    IsContinuousBiGBessel μ Λ Γ (((1 + α) * Real.sqrt (B_Φ * B_Ψ) + γ') / (1 - β)) := by
  have hΦ_spec := isContinuousGBessel_iff.mp hΦ
  have hΨ_spec := isContinuousGBessel_iff.mp hΨ
  have hframe_spec := isContinuousBiGFrame_iff.mp hframe
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hsqrt_pos : 0 < Real.sqrt (B_Φ * B_Ψ) :=
    Real.sqrt_pos.mpr (mul_pos hΦ_spec.1 hΨ_spec.1)
  have hbound_pos : 0 < ((1 + α) * Real.sqrt (B_Φ * B_Ψ) + γ') / (1 - β) := by
    have hnum : 0 < (1 + α) * Real.sqrt (B_Φ * B_Ψ) + γ' := by positivity
    exact div_pos hnum h1β
  rw [isContinuousBiGBessel_iff]
  refine ⟨hbound_pos, fun f ↦ ?_⟩
  have hsub_int : ∫ ω, ((Ψ ω).adjoint (Φ ω f) - (Γ ω).adjoint (Λ ω f)) ∂μ =
      (∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ) - (∫ ω, (Γ ω).adjoint (Λ ω f) ∂μ) :=
    integral_sub (hframe_spec.2.2 f).1 (hint_pert f)
  have htri : ‖∫ ω, (Γ ω).adjoint (Λ ω f) ∂μ‖ - ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ‖ ≤
      ‖∫ ω, ((Ψ ω).adjoint (Φ ω f) - (Γ ω).adjoint (Λ ω f)) ∂μ‖ := by
    rw [hsub_int, norm_sub_rev]
    exact norm_sub_norm_le _ _
  have hstep1 : (1 - β) * ‖∫ ω, (Γ ω).adjoint (Λ ω f) ∂μ‖ ≤
      (1 + α) * ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ‖ + γ' * ‖f‖ := by
    linarith [hpert f]
  have hcs := norm_integral_adjoint_le_sqrt_mul hΦ hΨ (hframe_spec.2.2 f).1
  have hstep2 : (1 + α) * ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ‖ ≤
      (1 + α) * (Real.sqrt (B_Φ * B_Ψ) * ‖f‖) :=
    mul_le_mul_of_nonneg_left hcs (by linarith)
  have hop_bound : ‖∫ ω, (Γ ω).adjoint (Λ ω f) ∂μ‖ ≤
      (((1 + α) * Real.sqrt (B_Φ * B_Ψ) + γ') / (1 - β)) * ‖f‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀' h1β]
    linarith
  refine ⟨hint_pert f, ?_⟩
  rw [← inner_integral_adjoint_left (hint_pert f) f]
  calc ‖⟪∫ ω, (Γ ω).adjoint (Λ ω f) ∂μ, f⟫_𝕜‖
      ≤ ‖∫ ω, (Γ ω).adjoint (Λ ω f) ∂μ‖ * ‖f‖ := norm_inner_le_norm _ _
    _ ≤ ((((1 + α) * Real.sqrt (B_Φ * B_Ψ) + γ') / (1 - β)) * ‖f‖) * ‖f‖ :=
        mul_le_mul_of_nonneg_right hop_bound (norm_nonneg f)
    _ = (((1 + α) * Real.sqrt (B_Φ * B_Ψ) + γ') / (1 - β)) * ‖f‖ ^ 2 := by ring

/-- **Theorem 5.1 (`main.tex:282-330`).** General operator-perturbation stability for continuous
bi-`g`-Bessel sequences. -/
theorem bessel_stability_general
    {μ : Measure Ω} {Φ Ψ Λ Γ : ∀ ω : Ω, H →L[𝕜] K ω} {B_Φ B_Ψ A B α β γ : ℝ}
    (hΦ : IsContinuousGBessel μ Φ B_Φ) (hΨ : IsContinuousGBessel μ Ψ B_Ψ)
    (hframe : IsContinuousBiGFrame μ Φ Ψ A B)
    (hint_pert : ∀ f : H, Integrable (fun ω ↦ (Γ ω).adjoint (Λ ω f)) μ)
    (hα0 : 0 ≤ α) (_hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hγ0 : 0 ≤ γ) (_hγ1 : γ < 1) (_hmax : max (α + γ) β < 1)
    (hpert : ∀ f : H,
      ‖∫ ω, ((Ψ ω).adjoint (Φ ω f) - (Γ ω).adjoint (Λ ω f)) ∂μ‖ ≤
        α * ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ‖ +
        β * ‖∫ ω, (Γ ω).adjoint (Λ ω f) ∂μ‖ + γ * ‖f‖) :
    IsContinuousBiGBessel μ Λ Γ (((1 + α) * Real.sqrt (B_Φ * B_Ψ) + γ) / (1 - β)) :=
  bessel_stability_raw hΦ hΨ hframe hint_pert hα0 hβ0 hβ1 hγ0 hpert

/-- **Corollary 5.2 (`main.tex:331-348`).** Additive perturbation stability for continuous
bi-`g`-Bessel sequences. -/
theorem bessel_stability_additive
    {μ : Measure Ω} {Φ Ψ Λ Γ : ∀ ω : Ω, H →L[𝕜] K ω} {B_Φ B_Ψ A B D : ℝ}
    (hΦ : IsContinuousGBessel μ Φ B_Φ) (hΨ : IsContinuousGBessel μ Ψ B_Ψ)
    (hframe : IsContinuousBiGFrame μ Φ Ψ A B)
    (hint_pert : ∀ f : H, Integrable (fun ω ↦ (Γ ω).adjoint (Λ ω f)) μ)
    (hD0 : 0 < D) (_hDA : D < A)
    (hpert : ∀ f : H,
      ‖∫ ω, ((Ψ ω).adjoint (Φ ω f) - (Γ ω).adjoint (Λ ω f)) ∂μ‖ ≤ D * ‖f‖) :
    IsContinuousBiGBessel μ Λ Γ (Real.sqrt (B_Φ * B_Ψ) + D * Real.sqrt (B / A)) := by
  have hraw := bessel_stability_raw hΦ hΨ hframe hint_pert
    (α := 0) (β := 0) (γ' := D * Real.sqrt (B / A))
    le_rfl le_rfl zero_lt_one (mul_nonneg hD0.le (Real.sqrt_nonneg _)) fun f ↦ by
      simp only [zero_mul, zero_add]
      calc ‖∫ ω, ((Ψ ω).adjoint (Φ ω f) - (Γ ω).adjoint (Λ ω f)) ∂μ‖
          ≤ D * ‖f‖ := hpert f
        _ ≤ D * (Real.sqrt (B / A) * ‖f‖) :=
            mul_le_mul_of_nonneg_left
              (norm_le_sqrt_div_mul_norm_of_isContinuousBiGFrame hframe f) hD0.le
        _ = D * Real.sqrt (B / A) * ‖f‖ := by ring
  simpa using hraw

/-- **Theorem 5.3 (`main.tex:349-364`).** Weighted operator-perturbation stability for continuous
bi-`g`-Bessel sequences. -/
theorem bessel_stability_weighted
    {μ : Measure Ω} {Φ Ψ Λ Γ : ∀ ω : Ω, H →L[𝕜] K ω} {B_Φ B_Ψ A B α β γ : ℝ}
    (hΦ : IsContinuousGBessel μ Φ B_Φ) (hΨ : IsContinuousGBessel μ Ψ B_Ψ)
    (hframe : IsContinuousBiGFrame μ Φ Ψ A B)
    (hint_pert : ∀ f : H, Integrable (fun ω ↦ (Γ ω).adjoint (Λ ω f)) μ)
    (hα0 : 0 ≤ α) (_hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hγ0 : 0 ≤ γ) (_hγ1 : γ < 1) (_hmax : max (α + γ * Real.sqrt (B / A)) β < 1)
    (hpert : ∀ f : H,
      ‖∫ ω, ((Ψ ω).adjoint (Φ ω f) - (Γ ω).adjoint (Λ ω f)) ∂μ‖ ≤
        α * ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ‖ +
        β * ‖∫ ω, (Γ ω).adjoint (Λ ω f) ∂μ‖ + γ * ‖f‖) :
    IsContinuousBiGBessel μ Λ Γ
      (((1 + α) * Real.sqrt (B_Φ * B_Ψ) + γ * Real.sqrt (B / A)) / (1 - β)) :=
  bessel_stability_raw hΦ hΨ hframe hint_pert hα0 hβ0 hβ1
    (mul_nonneg hγ0 (Real.sqrt_nonneg _)) fun f ↦ by
      calc ‖∫ ω, ((Ψ ω).adjoint (Φ ω f) - (Γ ω).adjoint (Λ ω f)) ∂μ‖
          ≤ α * ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ‖ +
              β * ‖∫ ω, (Γ ω).adjoint (Λ ω f) ∂μ‖ + γ * ‖f‖ := hpert f
        _ ≤ α * ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ‖ +
              β * ‖∫ ω, (Γ ω).adjoint (Λ ω f) ∂μ‖ +
              γ * (Real.sqrt (B / A) * ‖f‖) := by
            gcongr
            exact norm_le_sqrt_div_mul_norm_of_isContinuousBiGFrame hframe f
        _ = α * ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ‖ +
              β * ‖∫ ω, (Γ ω).adjoint (Λ ω f) ∂μ‖ +
              (γ * Real.sqrt (B / A)) * ‖f‖ := by ring

end Section5

end Papers.arxiv_2404_09743
