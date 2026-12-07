module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Michal Yemini, Hoi-To Wai,
"Clipped SGD Algorithms for Performative Prediction: Tight Bounds for Clipping Bias and Remedies",
arXiv:2404.10995 (v2), https://arxiv.org/abs/2404.10995. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.DifferentialPrivacy.RenyiMoments
public import Papers.arxiv_2404_10995.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Section 3.1 Non-Gradient Drift Proposition and Appendix A Foundations

Formalizes the Section 3.1 non-gradient performative drift proposition (`main_arxiv.tex` line 273),
uniqueness of performatively stable solutions (`main_arxiv.tex` line 220), the derived quadratic
gradient second-moment bound (`eq:gb_bound`, lines 659–667), and Appendix A auxiliary lemmas
(`lem:aux` and `lem:continuity`, lines 820–838) together with the counterexample refuting the
literal exponentiation typo in `lem:aux`.

## Main declarations

- **Section 3.1 non-gradient performative drift (`main_arxiv.tex` line 273)**:
  `linearShiftGaussianLaw`, `quadTrackingLoss`, `quadTrackingGrad`,
  `hasFDerivAt_quadTrackingLoss`, `expectedGrad_linearShiftGaussianLaw`,
  `hasFDerivAt_expectedGrad_linearShiftGaussianLaw`,
  `jacobian_expectedGrad_linearShiftGaussianLaw_symm_iff`,
  `not_exists_potential_expectedGrad_linearShiftGaussianLaw`.
- **Appendix A Lemma 2 (`lem:continuity`), uniqueness, and growth (`eq:gb_bound`)**:
  `norm_expectedGrad_sub_le_of_assumptions`, `unique_isPerformativeStable`,
  `integral_norm_sq_grad_le_of_affineGradVariance_lipschitz`.
- **Appendix A Lemma 1 (`lem:aux`) and literal-statement counterexample**:
  `sum_step_pow_mul_prod_le`, `exists_lem_aux_literal_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2404_10995

open Filter InformationTheory MeasureTheory Performative ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### Section 3.1 non-gradient performative drift (`main_arxiv.tex` line 273) -/

section NonGradientDrift

/-- Gaussian linear-shift performative distribution `D(θ) := N(A θ, I)` on
`EuclideanSpace ℝ (Fin d)` (`main_arxiv.tex` line 273). -/
noncomputable def linearShiftGaussianLaw {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian (A θ) (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Quadratic tracking loss `ℓ(θ; z) := (1 / 2) * ‖θ - z‖ ^ 2` (`main_arxiv.tex` line 273). -/
noncomputable def quadTrackingLoss {E : Type*} [NormedAddCommGroup E] (θ z : E) : ℝ :=
  (1 / 2 : ℝ) * ‖θ - z‖ ^ 2

/-- Sample gradient `∇_θ ℓ(θ; z) = θ - z` of `quadTrackingLoss` (`main_arxiv.tex` line 273). -/
def quadTrackingGrad {E : Type*} [AddCommGroup E] (θ z : E) : E :=
  θ - z

/-- `quadTrackingLoss · z` has Fréchet gradient `quadTrackingGrad θ z = θ - z` at every `θ`. -/
theorem hasFDerivAt_quadTrackingLoss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ z : E) :
    HasFDerivAt (fun x ↦ quadTrackingLoss x z) (innerSL ℝ (quadTrackingGrad θ z)) θ := by
  have hsub : HasFDerivAt (fun x : E ↦ x - z) (ContinuousLinearMap.id ℝ E) θ :=
    (hasFDerivAt_id θ).sub_const z
  have hcomp := (hsub.norm_sq).const_mul (1 / 2 : ℝ)
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [quadTrackingGrad, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    smul_eq_mul]
  ring

/-- **Section 3.1 unclipped performative drift formula (`main_arxiv.tex` line 273)**: for
`ℓ(θ; z) = (1 / 2) ‖θ - z‖²` and `Z ~ N(A θ, I)`, the expected stochastic gradient is
`𝔼_{Z ~ D(θ)} [∇ℓ(θ; Z)] = (I - A) θ`. -/
theorem expectedGrad_linearShiftGaussianLaw {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    expectedGrad (linearShiftGaussianLaw A) quadTrackingGrad θ θ =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - A) θ := by
  rw [expectedGrad_apply, linearShiftGaussianLaw]
  have hid : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z)
      (multivariateGaussian (A θ) (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    IsGaussian.integrable_fun_id
  have hsub : ∫ z, quadTrackingGrad θ z
      ∂multivariateGaussian (A θ) (1 : Matrix (Fin d) (Fin d) ℝ) =
      (∫ _z, θ ∂multivariateGaussian (A θ) (1 : Matrix (Fin d) (Fin d) ℝ)) -
        ∫ z, z ∂multivariateGaussian (A θ) (1 : Matrix (Fin d) (Fin d) ℝ) :=
    integral_sub (integrable_const θ) hid
  rw [hsub, integral_const, probReal_univ, one_smul, integral_id_multivariateGaussian]
  simp

/-- The performative drift `θ ↦ 𝔼_{Z ~ N(A θ, I)} [∇ℓ(θ; Z)]` has constant Fréchet Jacobian
`I - A` at every `θ` (`main_arxiv.tex` line 273). -/
theorem hasFDerivAt_expectedGrad_linearShiftGaussianLaw {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x ↦ expectedGrad (linearShiftGaussianLaw A) quadTrackingGrad x x)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - A) θ := by
  have heq : (fun x ↦ expectedGrad (linearShiftGaussianLaw A) quadTrackingGrad x x) =
      fun x ↦ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - A) x :=
    funext fun x ↦ expectedGrad_linearShiftGaussianLaw A x
  rw [heq]
  exact (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - A).hasFDerivAt

/-- **Jacobian asymmetry equivalence (`main_arxiv.tex` line 273)**: the Jacobian `I - A` of the
performative drift is symmetric (`⟪(I - A) u, v⟫ = ⟪u, (I - A) v⟫` for all `u, v`) if and only if
`A` is symmetric (`⟪A u, v⟫ = ⟪u, A v⟫` for all `u, v`). -/
theorem jacobian_expectedGrad_linearShiftGaussianLaw_symm_iff {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (∀ u v, ⟪(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - A) u, v⟫_ℝ =
      ⟪u, (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - A) v⟫_ℝ) ↔
      ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ := by
  constructor <;> intro h u v
  · have huv := h u v
    simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
      inner_sub_left, inner_sub_right] at huv
    linarith
  · simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
      inner_sub_left, inner_sub_right, h u v]

/-- **Section 3.1 non-gradient dynamics theorem (`main_arxiv.tex` line 273)**: whenever `A` is
asymmetric (`∃ u v, ⟪A u, v⟫_ℝ ≠ ⟪u, A v⟫_ℝ`), the expected unclipped stochastic gradient
`θ ↦ 𝔼_{Z ~ N(A θ, I)} [∇ℓ(θ; Z)]` is **not** the Fréchet gradient of any scalar potential
`Φ : EuclideanSpace ℝ (Fin d) → ℝ`. -/
theorem not_exists_potential_expectedGrad_linearShiftGaussianLaw {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hasym : ∃ u v : EuclideanSpace ℝ (Fin d), ⟪A u, v⟫_ℝ ≠ ⟪u, A v⟫_ℝ) :
    ¬ ∃ Φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ∀ θ, HasFDerivAt Φ
        (innerSL ℝ (expectedGrad (linearShiftGaussianLaw A) quadTrackingGrad θ θ)) θ := by
  rcases hasym with ⟨u, v, huv⟩
  rintro ⟨Φ, hΦ⟩
  let B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - A
  have hline : ∀ θ₀ w : EuclideanSpace ℝ (Fin d),
      Φ (θ₀ + w) - Φ θ₀ = ⟪B θ₀, w⟫_ℝ + (1 / 2 : ℝ) * ⟪B w, w⟫_ℝ := by
    intro θ₀ w
    let ψ : ℝ → ℝ := fun t ↦
      Φ (θ₀ + t • w) - t * ⟪B θ₀, w⟫_ℝ - (t ^ 2 / 2) * ⟪B w, w⟫_ℝ
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ 0 t := by
      intro t
      have hpath : HasDerivAt (fun s : ℝ ↦ θ₀ + s • w) w t := by
        simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const w).const_add θ₀
      have hcomp : HasDerivAt (fun s : ℝ ↦ Φ (θ₀ + s • w))
          (innerSL ℝ (expectedGrad (linearShiftGaussianLaw A) quadTrackingGrad (θ₀ + t • w)
            (θ₀ + t • w)) w) t :=
        (hΦ (θ₀ + t • w)).comp_hasDerivAt t hpath
      rw [expectedGrad_linearShiftGaussianLaw, innerSL_apply_apply] at hcomp
      have hlin : ⟪B (θ₀ + t • w), w⟫_ℝ = ⟪B θ₀, w⟫_ℝ + t * ⟪B w, w⟫_ℝ := by
        rw [map_add, map_smul, inner_add_left, real_inner_smul_left]
      rw [hlin] at hcomp
      have ht1 : HasDerivAt (fun s : ℝ ↦ s * ⟪B θ₀, w⟫_ℝ) (1 * ⟪B θ₀, w⟫_ℝ) t :=
        (hasDerivAt_id t).mul_const _
      have ht2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * ⟪B w, w⟫_ℝ)
          (((2 * t ^ (2 - 1)) / 2) * ⟪B w, w⟫_ℝ) t :=
        ((hasDerivAt_pow 2 t).div_const 2).mul_const _
      have htot := (hcomp.sub ht1).sub ht2
      refine htot.congr_deriv ?_
      ring
    have hmvt := exists_hasDerivAt_eq_slope ψ (fun _ ↦ (0 : ℝ)) (by norm_num : (0 : ℝ) < 1)
      (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hψ_deriv t)
    rcases hmvt with ⟨c, _, hc⟩
    have h01 : ψ 1 = ψ 0 := by linarith
    dsimp only [ψ] at h01
    simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero] at h01
    linarith
  have p1 := hline 0 u
  have p2 := hline u v
  have q1 := hline 0 v
  have q2 := hline v u
  rw [zero_add, map_zero, inner_zero_left, zero_add] at p1 q1
  have hsum1 : Φ (u + v) - Φ 0 =
      (1 / 2 : ℝ) * ⟪B u, u⟫_ℝ + ⟪B u, v⟫_ℝ + (1 / 2 : ℝ) * ⟪B v, v⟫_ℝ := by
    linarith [p1, p2]
  have hsum2 : Φ (u + v) - Φ 0 =
      (1 / 2 : ℝ) * ⟪B v, v⟫_ℝ + ⟪B v, u⟫_ℝ + (1 / 2 : ℝ) * ⟪B u, u⟫_ℝ := by
    rw [add_comm u v]
    linarith [q1, q2]
  have hcomm_vu : ⟪B v, u⟫_ℝ = ⟪u, B v⟫_ℝ := real_inner_comm u (B v)
  have hBsymm : ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ := by
    linarith [hsum1, hsum2, hcomm_vu]
  dsimp only [B] at hBsymm
  simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
    inner_sub_left, inner_sub_right] at hBsymm
  exact huv (by linarith)

end NonGradientDrift

/-! ### Appendix A continuity (`lem:continuity`), uniqueness, and growth (`eq:gb_bound`) -/

section ContinuityAndGrowth

/-- **Lemma 2 (`lem:continuity`, lines 832–838)**: under A2 and A5,
`‖expectedGrad D g θ₀ θ - expectedGrad D g θ₁ θ'‖ ≤ L * ‖θ₀ - θ₁‖ + L * β * ‖θ - θ'‖` for all
`θ₀, θ₁, θ, θ' ∈ X`. -/
theorem norm_expectedGrad_sub_le_of_assumptions {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Z] [PseudoMetricSpace Z] {X : Set E}
    {D : E → Measure Z} {ℓ : E → Z → ℝ} {g : E → Z → E} {L ℓ_star β : ℝ}
    (hLip : HasLipschitzLossGrad X ℓ g L ℓ_star) (hW1 : IsW1SensitiveOn X D β)
    [∀ θ, IsProbabilityMeasure (D θ)] (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    {θ₀ θ₁ θ θ' : E} (hθ₀ : θ₀ ∈ X) (hθ₁ : θ₁ ∈ X) (hθ : θ ∈ X) (hθ' : θ' ∈ X)
    (h₀ : Integrable (g θ₀) (D θ)) (h₁ : Integrable (g θ₁) (D θ))
    (h₁' : Integrable (g θ₁) (D θ')) :
    ‖expectedGrad D g θ₀ θ - expectedGrad D g θ₁ θ'‖ ≤
      L * ‖θ₀ - θ₁‖ + L * β * ‖θ - θ'‖ := by
  rw [expectedGrad_apply, expectedGrad_apply]
  have hsplit : (∫ z, g θ₀ z ∂(D θ)) - ∫ z, g θ₁ z ∂(D θ') =
      ((∫ z, g θ₀ z ∂(D θ)) - ∫ z, g θ₁ z ∂(D θ)) +
        ((∫ z, g θ₁ z ∂(D θ)) - ∫ z, g θ₁ z ∂(D θ')) := by
    abel
  have hparam : ‖(∫ z, g θ₀ z ∂(D θ)) - ∫ z, g θ₁ z ∂(D θ)‖ ≤ L * ‖θ₀ - θ₁‖ :=
    norm_integral_sub_integral_le_of_pointwise
      (fun z ↦ by simpa only [dist_self, add_zero] using hLip.grad_sub_le hθ₀ hθ₁ z z) h₀ h₁
  have hdist : ‖(∫ z, g θ₁ z ∂(D θ)) - ∫ z, g θ₁ z ∂(D θ')‖ ≤ L * β * ‖θ - θ'‖ := by
    have h := norm_integral_sub_integral_le_of_wassersteinEDist_le hLip.nonneg
      (mul_nonneg hW1.1 (norm_nonneg _))
      (fun z₁ z₂ ↦ by
        simpa only [sub_self, norm_zero, zero_add] using hLip.grad_sub_le hθ₁ hθ₁ z₁ z₂)
      h₁ h₁' hd (hW1.2 θ hθ θ' hθ')
    linarith
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hparam hdist)

/-- **Uniqueness of performatively stable solutions** (`main_arxiv.tex` line 220) under A1, A2,
and A5 whenever `L * β < μ`. -/
theorem unique_isPerformativeStable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Z] [PseudoMetricSpace Z] {X : Set E} {D : E → Measure Z} {ℓ : E → Z → ℝ}
    {g : E → Z → E} {μ L ℓ_star β : ℝ} (hμ : IsExpectedStronglyConvex X D ℓ g μ)
    (hLip : HasLipschitzLossGrad X ℓ g L ℓ_star) (hW1 : IsW1SensitiveOn X D β)
    (hβL : L * β < μ) [∀ θ, IsProbabilityMeasure (D θ)]
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2) {θ₁ θ₂ : E}
    (h₁ : IsPerformativeStableOn X D ℓ θ₁) (h₂ : IsPerformativeStableOn X D ℓ θ₂)
    (hint₁ : Integrable (g θ₂) (D θ₁)) (hint₂ : Integrable (g θ₂) (D θ₂)) :
    θ₁ = θ₂ := by
  have h₁' := (isPerformativeStable_iff_expectedLoss X D ℓ θ₁).mp h₁
  have h₂' := (isPerformativeStable_iff_expectedLoss X D ℓ θ₂).mp h₂
  have hopt₁ : IsFirstOrderOptimalOn X (fun x ↦ expectedGrad D g x θ₁) θ₁ :=
    isFirstOrderOptimalOn_of_isMinOn hμ.convex h₁'.1 h₁'.2
      (hμ.hasFDerivAt h₁'.1 h₁'.1)
  have hopt₂ : IsFirstOrderOptimalOn X (fun x ↦ expectedGrad D g x θ₂) θ₂ :=
    isFirstOrderOptimalOn_of_isMinOn hμ.convex h₂'.1 h₂'.2
      (hμ.hasFDerivAt h₂'.1 h₂'.1)
  have hgrad := norm_expectedGrad_sub_le_of_assumptions hLip hW1 hd h₂'.1 h₂'.1 h₁'.1 h₂'.1
    hint₁ hint₁ hint₂
  simp only [sub_self, norm_zero, mul_zero, zero_add] at hgrad
  have hf₁ : HasFDerivAt (fun θ ↦ expectedLoss D ℓ θ θ₁)
      (innerSL ℝ (expectedGrad D g θ₁ θ₁)) θ₁ :=
    hμ.hasFDerivAt h₁'.1 h₁'.1
  have hf₂ : HasFDerivAt (fun θ ↦ expectedLoss D ℓ θ θ₁)
      (innerSL ℝ (expectedGrad D g θ₂ θ₁)) θ₂ :=
    hμ.hasFDerivAt h₁'.1 h₂'.1
  have hsens := norm_sub_le_of_isFirstOrderOptimalOn_strongConvex
    (g₁ := fun x ↦ expectedGrad D g x θ₁) (g₂ := fun x ↦ expectedGrad D g x θ₂)
    hμ.pos (hμ.strongConvexOn h₁'.1) hf₁ hf₂ hopt₁ hopt₂ hgrad
  have hlt1 : L * β / μ < 1 := (div_lt_one hμ.pos).mpr hβL
  have hmul : (1 - L * β / μ) * ‖θ₁ - θ₂‖ ≤ 0 := by
    have : L * β * ‖θ₁ - θ₂‖ / μ = (L * β / μ) * ‖θ₁ - θ₂‖ := by ring
    linarith
  have hnn : ‖θ₁ - θ₂‖ ≤ 0 := nonpos_of_mul_nonpos_right hmul (sub_pos.mpr hlt1)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnn (norm_nonneg _)))

/-- Derived quadratic second-moment bound (`eq:gb_bound`, lines 659–667) from A2, A4, and A5 on
`Set.univ`: for any stationary performative stable point `θ_PS`,
`∫ z, ‖g θ z‖² ∂(D θ) ≤ σ₀² + (√(1 + σ₁²) * L * (1 + β))² * ‖θ - θ_PS‖²`. -/
theorem integral_norm_sq_grad_le_of_affineGradVariance_lipschitz {E Z : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Z]
    [PseudoMetricSpace Z] {D : E → Measure Z} {ℓ : E → Z → ℝ} {g : E → Z → E}
    {L ℓ_star σ₀ σ₁ β : ℝ} (hLip : HasLipschitzLossGrad Set.univ ℓ g L ℓ_star)
    (hvar : HasAffineGradVariance Set.univ D g σ₀ σ₁) (hW1 : IsW1SensitiveOn Set.univ D β)
    [∀ θ, IsProbabilityMeasure (D θ)] (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    {θ_PS : E} (hsps : IsStationaryPerformativeStable Set.univ D g θ_PS)
    (hint : ∀ θ : E, Integrable (g θ) (D θ)) (hint_cross : ∀ θ : E, Integrable (g θ_PS) (D θ))
    (θ : E) :
    ∫ z, ‖g θ z‖ ^ 2 ∂(D θ) ≤
      σ₀ ^ 2 + (Real.sqrt (1 + σ₁ ^ 2) * L * (1 + β)) ^ 2 * ‖θ - θ_PS‖ ^ 2 := by
  have hsps_zero : expectedGrad D g θ_PS θ_PS = 0 :=
    ((isStationaryPerformativeStable_iff_expectedGrad Set.univ D g θ_PS).mp hsps).2
  have h2 := (integral_norm_sq_grad_le_of_hasAffineGradVariance hvar (mem_univ θ) (mem_univ θ)
    (hint θ)).2
  have hcont := norm_expectedGrad_sub_le_of_assumptions hLip hW1 hd (mem_univ θ) (mem_univ θ_PS)
    (mem_univ θ) (mem_univ θ_PS) (hint θ) (hint_cross θ) (hint_cross θ_PS)
  rw [hsps_zero, sub_zero] at hcont
  have hnorm_le : ‖expectedGrad D g θ θ‖ ≤ L * (1 + β) * ‖θ - θ_PS‖ := by linarith
  have hsq_le : ‖expectedGrad D g θ θ‖ ^ 2 ≤ (L * (1 + β)) ^ 2 * ‖θ - θ_PS‖ ^ 2 := by
    calc
      ‖expectedGrad D g θ θ‖ ^ 2 ≤ (L * (1 + β) * ‖θ - θ_PS‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = (L * (1 + β)) ^ 2 * ‖θ - θ_PS‖ ^ 2 := by ring
  have hsqrt : (Real.sqrt (1 + σ₁ ^ 2) * L * (1 + β)) ^ 2 =
      (1 + σ₁ ^ 2) * (L * (1 + β)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hsqrt]
  have hmul : (1 + σ₁ ^ 2) * ‖expectedGrad D g θ θ‖ ^ 2 ≤
      (1 + σ₁ ^ 2) * ((L * (1 + β)) ^ 2 * ‖θ - θ_PS‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hsq_le (by positivity)
  linarith

end ContinuityAndGrowth

/-! ### Appendix A step-size contraction bound (`lem:aux`) and literal-statement disproof -/

section StepSizeLemmas

/-- **Repaired Appendix A Lemma 1 (`lem:aux`, lines 820–827)**: for `a > 0`, `p : ℕ`, `t ≥ 1`,
step sizes `0 ≤ γ j ≤ 1 / a` (or `0 ≤ γ j ≤ 2 / a` when `p = 0`) on `Finset.Icc 1 t`, and ratio
bound `γ j ^ p ≤ (1 + (a / 2) * γ (j + 1)) * γ (j + 1) ^ p` for `j ∈ Finset.Icc 1 (t - 1)`,
`∑ j ∈ Finset.Icc 1 t, γ j ^ (p + 1) * ∏ l ∈ Finset.Icc (j + 1) t, (1 - a * γ l) ≤
(2 / a) * γ t ^ p`. -/
theorem sum_step_pow_mul_prod_le {a : ℝ} {γ : ℕ → ℝ} {p t : ℕ} (ha : 0 < a) (ht : 1 ≤ t)
    (hnn : ∀ j ∈ Finset.Icc 1 t, 0 ≤ γ j)
    (hle : ∀ j ∈ Finset.Icc 1 t, γ j ≤ (if p = 0 then 2 / a else 1 / a))
    (hratio : ∀ j ∈ Finset.Icc 1 (t - 1),
      γ j ^ p ≤ (1 + (a / 2) * γ (j + 1)) * γ (j + 1) ^ p) :
    ∑ j ∈ Finset.Icc 1 t, γ j ^ (p + 1) * ∏ l ∈ Finset.Icc (j + 1) t, (1 - a * γ l) ≤
      (2 / a) * γ t ^ p := by
  cases p with
  | zero =>
    simpa only [zero_add, pow_one, pow_zero, mul_one, ite_true] using
      sum_mul_prod_one_sub_le ha hnn fun j hj ↦ by simpa using hle j hj
  | succ p =>
    exact sum_pow_mul_prod_one_sub_le ha ht hnn
      (fun j hj ↦ by simpa [Nat.succ_ne_zero] using hle j hj) hratio

/-- **Counterexample to the literal statement of Appendix A Lemma 1 (`lem:aux`, lines 820–827)**:
with `a = 1 / 100`, `p = 2`, `t = 2`, and the non-increasing positive sequence
`γ 1 = 99`, `γ j = 40` for `j ≥ 2`, every literal hypothesis of `lem:aux` holds for all
`j ≥ 1` (`0 < γ j`, `γ (j + 1) ≤ γ j`, `γ 1 < 2 / a`, and
`(γ j / γ (j + 1)) ^ p ≤ 1 + (a / 2) * γ (j + 1) ^ p`), yet the inequality
`∑ j ∈ Finset.Icc 1 2, γ j ^ 3 * ∏ l ∈ Finset.Icc (j + 1) 2, (1 - a * γ l) ≤ (2 / a) * γ 2 ^ 2`
fails strictly. -/
theorem exists_lem_aux_literal_counterexample :
    ∃ (a : ℝ) (γ : ℕ → ℝ) (p t : ℕ),
      0 < a ∧ 0 < p ∧ 1 ≤ t ∧
      (∀ j ≥ 1, 0 < γ j) ∧
      (∀ j ≥ 1, γ (j + 1) ≤ γ j) ∧
      γ 1 < 2 / a ∧
      (∀ j ≥ 1, (γ j / γ (j + 1)) ^ p ≤ 1 + (a / 2) * γ (j + 1) ^ p) ∧
      (2 / a) * γ t ^ p <
        ∑ j ∈ Finset.Icc 1 t, γ j ^ (p + 1) * ∏ l ∈ Finset.Icc (j + 1) t, (1 - a * γ l) := by
  refine ⟨1 / 100, fun j ↦ if j ≤ 1 then 99 else 40, 2, 2, by norm_num, by norm_num,
    by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro j _
    dsimp only
    split_ifs <;> norm_num
  · intro j hj
    rcases eq_or_lt_of_le hj with rfl | hgt
    · norm_num
    · have h1 : ¬ (j ≤ 1) := by omega
      have h2 : ¬ (j + 1 ≤ 1) := by omega
      simp [h1, h2]
  · norm_num
  · intro j hj
    rcases eq_or_lt_of_le hj with rfl | hgt
    · norm_num
    · have h1 : ¬ (j ≤ 1) := by omega
      have h2 : ¬ (j + 1 ≤ 1) := by omega
      simp only [h1, h2, ite_false]
      norm_num
  · have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    have h22 : Finset.Icc 2 2 = {2} := by decide
    have h32 : Finset.Icc 3 2 = ∅ := by decide
    rw [hIcc, Finset.sum_pair (by norm_num), h22, h32]
    norm_num

end StepSizeLemmas

end Papers.arxiv_2404_10995
