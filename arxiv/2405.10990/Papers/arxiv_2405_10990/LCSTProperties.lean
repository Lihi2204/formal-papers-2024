module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Qiao Xu, Bing-Zhao Li, "Linear canonical
   space-time transform and convolution theorems", arXiv:2405.10990 (v1),
   https://arxiv.org/abs/2405.10990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10990.TransformDefs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Fundamental Properties of the Linear Canonical Space-Time Transform

This module formalizes the SFT, FrSFT, and LCST inversion formulas (`\ref{eq22}`, repaired
`\ref{eq25}`, `\ref{thm3}`) and the core operational properties of the one-sided linear canonical
space-time transform (LCST) from Section 3.2 of `arXiv:2405.10990v1`: right/left linearity,
modulation covariance, repaired translation covariance, and reflection symmetry (`\ref{thm4}`).
Plancherel and Parseval identities (`\ref{thm5}`, `\ref{thm6}`) live in `LCSTPlancherel.lean`.

## Main results

* `Papers.arxiv_2405_10990.sft_inversion`: SFT inversion (`\ref{eq22}`).
* `Papers.arxiv_2405_10990.frsft_eq_sft_chirp` and `frsft_inversion`: FrSFT chirp reduction
  and repaired FrSFT inversion (`\ref{eq25}`).
* `Papers.arxiv_2405_10990.lcst_inversion`: LCST inversion (Theorem `\ref{thm3}`, eq.
  `\ref{eq28}`).
* `Papers.arxiv_2405_10990.lcst_linearity`, `lcst_linearity_of_b_ne_zero`,
  `lcst_linearity_of_b_eq_zero`, `lcst_linearity_expansion`, `lcst_modulation`,
  `lcst_translation`, `lcst_translation_eq_neg_c`, `lcst_reflection`: Theorem `\ref{thm4}`(1)–(4).

## Source correspondence

* Section 2.2: equations (`\ref{eq22}`) and (`\ref{eq25}`).
* Section 3.2: Theorems `\ref{thm3}` and `\ref{thm4}` (equation `\ref{eq28}`).
-/

public section

namespace Papers.arxiv_2405_10990

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace FourierTransform MatrixGroups

/-! ### Section 1: SFT Inversion (`\ref{eq22}`) -/

private theorem splitPlus_eₜ_mul (h : STA) : splitPlus (eₜ * h) = eₜ * splitPlus h := by
  simp only [splitPlus_apply, Algebra.mul_smul_comm, mul_add]
  congr 1
  calc eₜ * h + eₜ * (eₜ * h) * i₃
      = eₜ * h + (eₜ * eₜ) * h * i₃ := by noncomm_ring
    _ = eₜ * h + eₜ * (eₜ * h * i₃) := by noncomm_ring

private theorem splitMinus_eₜ_mul (h : STA) : splitMinus (eₜ * h) = eₜ * splitMinus h := by
  simp only [splitMinus_apply, Algebra.mul_smul_comm, mul_sub]
  congr 1
  calc eₜ * h - eₜ * (eₜ * h) * i₃
      = eₜ * h - (eₜ * eₜ) * h * i₃ := by noncomm_ring
    _ = eₜ * h - eₜ * (eₜ * h * i₃) := by noncomm_ring

private theorem splitPlus_complexSMul (z : ℂ) (h : STA) :
    splitPlus (z • h) = z • splitPlus h := by
  rw [complexSMul_apply, complexSMul_apply, map_add, map_smul, map_smul, splitPlus_eₜ_mul]

private theorem splitMinus_complexSMul (z : ℂ) (h : STA) :
    splitMinus (z • h) = z • splitMinus h := by
  rw [complexSMul_apply, complexSMul_apply, map_add, map_smul, map_smul, splitMinus_eₜ_mul]

private theorem splitPlus_splitPlus (h : STA) : splitPlus (splitPlus h) = splitPlus h := by
  rw [splitPlus_apply, eₜ_mul_splitPlus_mul_i₃, ← two_smul ℝ, smul_smul]
  norm_num

private theorem splitMinus_splitMinus (h : STA) : splitMinus (splitMinus h) = splitMinus h := by
  rw [splitMinus_apply, eₜ_mul_splitMinus_mul_i₃, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

private theorem splitPlus_splitMinus (h : STA) : splitPlus (splitMinus h) = 0 := by
  rw [splitPlus_apply, eₜ_mul_splitMinus_mul_i₃, add_neg_cancel, smul_zero]

private theorem splitMinus_splitPlus (h : STA) : splitMinus (splitPlus h) = 0 := by
  rw [splitMinus_apply, eₜ_mul_splitPlus_mul_i₃, sub_self, smul_zero]

private noncomputable def splitPlusCLM : STA →L[ℝ] STA :=
  splitPlus.toContinuousLinearMap

private noncomputable def splitMinusCLM : STA →L[ℝ] STA :=
  splitMinus.toContinuousLinearMap

private theorem complexToReal_eq_staNormedSpace :
    (NormedSpace.complexToReal : NormedSpace ℝ STA) =
      instInnerProductSpaceSTA.toNormedSpace := by
  ext r x
  exact IsScalarTower.algebraMap_smul ℂ r x

private noncomputable instance instContinuousMulSTA : ContinuousMul STA where
  continuous_mul := by
    let b := Module.finBasis ℝ STA
    have hcoord : ∀ i, Continuous (fun x : STA ↦ b.repr x i) := fun i ↦
      (b.coord i).continuous_of_finiteDimensional
    have hsum : ∀ (s : Finset (Fin (Module.finrank ℝ STA))) (g : _ → STA × STA → STA),
        (∀ i ∈ s, Continuous (g i)) → Continuous (fun p ↦ ∑ i ∈ s, g i p) := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hg a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have hrew : (fun p : STA × STA ↦ p.1 * p.2) =
        fun p : STA × STA ↦ ∑ i, ∑ j, (b.repr p.1 i * b.repr p.2 j) • (b i * b j) := by
      funext p
      conv_lhs => rw [← b.sum_repr p.1, ← b.sum_repr p.2]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, mul_comm]
    rw [hrew]
    refine hsum _ _ fun i _ ↦ hsum _ _ fun j _ ↦ ?_
    exact (((hcoord i).comp continuous_fst).mul ((hcoord j).comp continuous_snd)).smul
      continuous_const

private noncomputable def mulLeftSTA (M : STA) : STA →L[ℝ] STA :=
  (LinearMap.mulLeft ℝ M).toContinuousLinearMap

private noncomputable def mulRightSTA (N : STA) : STA →L[ℝ] STA :=
  (LinearMap.mulRight ℝ N).toContinuousLinearMap

private theorem continuous_mul_expI3 {α : Type*} [TopologicalSpace α] {f : α → STA} {θ : α → ℝ}
    (hf : Continuous f) (hθ : Continuous θ) :
    Continuous (fun a ↦ f a * expI3 (θ a)) := by
  have hrew : (fun a ↦ f a * expI3 (θ a)) =
      fun a ↦ Real.cos (θ a) • f a + Real.sin (θ a) • mulRightSTA i₃ (f a) := by
    funext a
    simp only [expI3_def, mul_add, mul_smul_comm, mul_one, mulRightSTA,
      LinearMap.coe_toContinuousLinearMap', LinearMap.mulRight_apply]
  rw [hrew]
  exact ((Real.continuous_cos.comp hθ).smul hf).add
    ((Real.continuous_sin.comp hθ).smul ((mulRightSTA i₃).continuous.comp hf))

private noncomputable def mulLeftExpEtEquiv (α : ℝ) : STA ≃L[ℝ] STA :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun h ↦ expEt α * h
      invFun := fun h ↦ expEt (-α) * h
      left_inv := fun h ↦ by simp [← mul_assoc]
      right_inv := fun h ↦ by simp [← mul_assoc]
      map_add' := fun x y ↦ mul_add _ _ _
      map_smul' := fun r x ↦ Algebra.mul_smul_comm r _ _ }

private noncomputable def mulRightExpI3Equiv (α' : ℝ) : STA ≃L[ℝ] STA :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun h ↦ h * expI3 α'
      invFun := fun h ↦ h * expI3 (-α')
      left_inv := fun h ↦ by simp [mul_assoc]
      right_inv := fun h ↦ by simp [mul_assoc]
      map_add' := fun x y ↦ add_mul _ _ _
      map_smul' := fun r x ↦ Algebra.smul_mul_assoc r _ _ }

private theorem splitPlus_fourier_splitPlus (g : SpaceTimeL2 → STA) (ξ : SpaceTimeL2) :
    splitPlus (𝓕 (fun p ↦ splitPlus (g p)) ξ) = 𝓕 (fun p ↦ splitPlus (g p)) ξ := by
  by_cases hint : Integrable (fun p : SpaceTimeL2 ↦ (𝐞 (-⟪p, ξ⟫) : ℂ) • splitPlus (g p))
  · conv_lhs => rw [Real.fourier_eq, complexToReal_eq_staNormedSpace]
    change splitPlusCLM (∫ p : SpaceTimeL2, (𝐞 (-⟪p, ξ⟫) : ℂ) • splitPlus (g p)) = _
    rw [← splitPlusCLM.integral_comp_comm hint]
    conv_rhs => rw [Real.fourier_eq, complexToReal_eq_staNormedSpace]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    change splitPlus ((𝐞 (-⟪p, ξ⟫) : ℂ) • splitPlus (g p)) =
      (𝐞 (-⟪p, ξ⟫) : ℂ) • splitPlus (g p)
    rw [splitPlus_complexSMul, splitPlus_splitPlus]
  · have hint' : ¬Integrable (fun p : SpaceTimeL2 ↦ 𝐞 (-⟪p, ξ⟫) • splitPlus (g p)) := hint
    rw [Real.fourier_eq, complexToReal_eq_staNormedSpace, integral_undef hint', map_zero]

private theorem splitMinus_fourier_splitPlus (g : SpaceTimeL2 → STA) (ξ : SpaceTimeL2) :
    splitMinus (𝓕 (fun p ↦ splitPlus (g p)) ξ) = 0 := by
  by_cases hint : Integrable (fun p : SpaceTimeL2 ↦ (𝐞 (-⟪p, ξ⟫) : ℂ) • splitPlus (g p))
  · rw [Real.fourier_eq, complexToReal_eq_staNormedSpace]
    change splitMinusCLM (∫ p : SpaceTimeL2, (𝐞 (-⟪p, ξ⟫) : ℂ) • splitPlus (g p)) = 0
    rw [← splitMinusCLM.integral_comp_comm hint]
    simp [splitMinusCLM, splitMinus_complexSMul, splitMinus_splitPlus]
  · have hint' : ¬Integrable (fun p : SpaceTimeL2 ↦ 𝐞 (-⟪p, ξ⟫) • splitPlus (g p)) := hint
    rw [Real.fourier_eq, complexToReal_eq_staNormedSpace, integral_undef hint', map_zero]

private theorem splitMinus_fourier_splitMinus (g : SpaceTimeL2 → STA) (ξ : SpaceTimeL2) :
    splitMinus (𝓕 (fun p ↦ splitMinus (g p)) ξ) = 𝓕 (fun p ↦ splitMinus (g p)) ξ := by
  by_cases hint : Integrable (fun p : SpaceTimeL2 ↦ (𝐞 (-⟪p, ξ⟫) : ℂ) • splitMinus (g p))
  · conv_lhs => rw [Real.fourier_eq, complexToReal_eq_staNormedSpace]
    change splitMinusCLM (∫ p : SpaceTimeL2, (𝐞 (-⟪p, ξ⟫) : ℂ) • splitMinus (g p)) = _
    rw [← splitMinusCLM.integral_comp_comm hint]
    conv_rhs => rw [Real.fourier_eq, complexToReal_eq_staNormedSpace]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    change splitMinus ((𝐞 (-⟪p, ξ⟫) : ℂ) • splitMinus (g p)) =
      (𝐞 (-⟪p, ξ⟫) : ℂ) • splitMinus (g p)
    rw [splitMinus_complexSMul, splitMinus_splitMinus]
  · have hint' : ¬Integrable (fun p : SpaceTimeL2 ↦ 𝐞 (-⟪p, ξ⟫) • splitMinus (g p)) := hint
    rw [Real.fourier_eq, complexToReal_eq_staNormedSpace, integral_undef hint', map_zero]

private theorem splitPlus_fourier_splitMinus (g : SpaceTimeL2 → STA) (ξ : SpaceTimeL2) :
    splitPlus (𝓕 (fun p ↦ splitMinus (g p)) ξ) = 0 := by
  by_cases hint : Integrable (fun p : SpaceTimeL2 ↦ (𝐞 (-⟪p, ξ⟫) : ℂ) • splitMinus (g p))
  · rw [Real.fourier_eq, complexToReal_eq_staNormedSpace]
    change splitPlusCLM (∫ p : SpaceTimeL2, (𝐞 (-⟪p, ξ⟫) : ℂ) • splitMinus (g p)) = 0
    rw [← splitPlusCLM.integral_comp_comm hint]
    simp [splitPlusCLM, splitPlus_complexSMul, splitPlus_splitMinus]
  · have hint' : ¬Integrable (fun p : SpaceTimeL2 ↦ 𝐞 (-⟪p, ξ⟫) • splitMinus (g p)) := hint
    rw [Real.fourier_eq, complexToReal_eq_staNormedSpace, integral_undef hint', map_zero]

private theorem invSft_integrand_splitPlus (F : SpaceTime → STA) (x w : SpaceTime) :
    expEt (w.1 * x.1) * splitPlus (F w) * expI3 (⟪x.2, w.2⟫) =
      𝐞 (⟪WithLp.toLp 2 (w.1 / (2 * Real.pi), -(1 / (2 * Real.pi)) • w.2),
        WithLp.toLp 2 x⟫) • splitPlus (F w) := by
  have h1 := expEt_mul_splitPlus_mul_expI3 (w.1 * x.1) (⟪x.2, w.2⟫) (F w)
  rw [h1.1.trans h1.2, expEt_mul_eq_cexp_smul, Circle.smul_def, Real.fourierChar_apply]
  congr 2
  rw [WithLp.prod_inner_apply, real_inner_smul_left, real_inner_comm]
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring

private theorem invSft_integrand_splitMinus (F : SpaceTime → STA) (x w : SpaceTime) :
    expEt (w.1 * x.1) * splitMinus (F w) * expI3 (⟪x.2, w.2⟫) =
      𝐞 (⟪WithLp.toLp 2 (w.1 / (2 * Real.pi), (1 / (2 * Real.pi)) • w.2),
        WithLp.toLp 2 x⟫) • splitMinus (F w) := by
  have h1 := expEt_mul_splitMinus_mul_expI3 (w.1 * x.1) (⟪x.2, w.2⟫) (F w)
  rw [h1.1.trans h1.2, expEt_mul_eq_cexp_smul, Circle.smul_def, Real.fourierChar_apply]
  congr 2
  rw [WithLp.prod_inner_apply, real_inner_smul_left, real_inner_comm]
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

private theorem integrable_comp_toLp_iff {F : Type*} [NormedAddCommGroup F]
    (g : SpaceTimeL2 → F) :
    Integrable (fun w : SpaceTime ↦ g (WithLp.toLp 2 w)) ↔ Integrable g := by
  have hmp : MeasurePreserving (@WithLp.toLp 2 SpaceTime) := WithLp.volume_preserving_toLp _ _
  exact hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 SpaceTime).measurableEmbedding

private theorem integral_comp_toLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : SpaceTimeL2 → E) :
    ∫ w : SpaceTime, g (WithLp.toLp 2 w) = ∫ p : SpaceTimeL2, g p := by
  have hmp : MeasurePreserving (@WithLp.toLp 2 SpaceTime) := WithLp.volume_preserving_toLp _ _
  exact hmp.integral_comp (MeasurableEquiv.toLp 2 SpaceTime).measurableEmbedding g

private theorem integral_comp_toLp_complexToReal (g : SpaceTimeL2 → STA) :
    @integral SpaceTime STA _ NormedSpace.complexToReal _ volume (fun w ↦ g (WithLp.toLp 2 w)) =
      @integral SpaceTimeL2 STA _ NormedSpace.complexToReal _ volume g := by
  rw [complexToReal_eq_staNormedSpace]
  exact integral_comp_toLp g

private noncomputable def prodScaleEquiv {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    SpaceTime ≃ᵐ SpaceTime :=
  (Homeomorph.smul (Units.mk0 c₁ hc₁)).toMeasurableEquiv.prodCongr
    (Homeomorph.smul (Units.mk0 c₂ hc₂)).toMeasurableEquiv

private theorem map_volume_prodScaleEquiv {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    Measure.map (prodScaleEquiv hc₁ hc₂) (volume : Measure SpaceTime) =
      ENNReal.ofReal (|c₁⁻¹| * |(c₂ ^ (3 : ℕ))⁻¹|) • (volume : Measure SpaceTime) := by
  have h1 : (prodScaleEquiv hc₁ hc₂ : SpaceTime → SpaceTime) =
      Prod.map (fun t : ℝ ↦ c₁ • t) (fun y : EuclideanSpace ℝ (Fin 3) ↦ c₂ • y) := rfl
  rw [Measure.volume_eq_prod, h1,
    ← Measure.map_prod_map volume volume (measurable_const_smul c₁) (measurable_const_smul c₂),
    Measure.map_addHaar_smul volume hc₁, Measure.map_addHaar_smul volume hc₂,
    Module.finrank_self, pow_one, finrank_euclideanSpace_fin,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (abs_nonneg _)]

private theorem integrable_comp_prod_smul_iff {F : Type*} [NormedAddCommGroup F]
    (g : SpaceTime → F) {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    Integrable (fun w : SpaceTime ↦ g (c₁ • w.1, c₂ • w.2)) ↔ Integrable g := by
  have hpos : 0 < |c₁⁻¹| * |(c₂ ^ (3 : ℕ))⁻¹| := by positivity
  have hne_zero : ENNReal.ofReal (|c₁⁻¹| * |(c₂ ^ (3 : ℕ))⁻¹|) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpos).ne'
  have hne_top : ENNReal.ofReal (|c₁⁻¹| * |(c₂ ^ (3 : ℕ))⁻¹|) ≠ ⊤ := ENNReal.ofReal_ne_top
  change Integrable (g ∘ prodScaleEquiv hc₁ hc₂) volume ↔ Integrable g volume
  rw [← integrable_map_equiv (prodScaleEquiv hc₁ hc₂) g, map_volume_prodScaleEquiv hc₁ hc₂,
    integrable_smul_measure hne_zero hne_top]

private theorem integral_comp_prod_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : SpaceTime → F) {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    ∫ w : SpaceTime, g (c₁ • w.1, c₂ • w.2) =
      (|c₁⁻¹| * |(c₂ ^ (3 : ℕ))⁻¹|) • ∫ u : SpaceTime, g u := by
  calc ∫ w : SpaceTime, g (c₁ • w.1, c₂ • w.2)
      = ∫ w : SpaceTime, g (prodScaleEquiv hc₁ hc₂ w) := rfl
    _ = ∫ u : SpaceTime, g u ∂(Measure.map (prodScaleEquiv hc₁ hc₂) volume) :=
          (integral_map_equiv (prodScaleEquiv hc₁ hc₂) g).symm
    _ = (|c₁⁻¹| * |(c₂ ^ (3 : ℕ))⁻¹|) • ∫ u : SpaceTime, g u := by
          rw [map_volume_prodScaleEquiv hc₁ hc₂, integral_smul_measure,
            ENNReal.toReal_ofReal (by positivity)]

/-- Inversion formula for the space-time Fourier transform (eq. `\ref{eq22}`):
for continuous $f \in L^1(\mathbb{R}^{3,1}, C\ell_{3,1})$ with
$\mathcal{F}_{\mathrm{SFT}}[f] \in L^1(\mathbb{R}^{3,1}, C\ell_{3,1})$,
$\mathcal{F}_{\mathrm{SFT}}^{-1}[\mathcal{F}_{\mathrm{SFT}}[f]](\boldsymbol{x}) =
f(\boldsymbol{x})$. -/
theorem sft_inversion {f : SpaceTime → STA} (hf_cont : Continuous f)
    (hf : Integrable f) (hsft : Integrable (sft f)) (x : SpaceTime) :
    invSft (sft f) x = f x := by
  have hmp_of : MeasurePreserving (@WithLp.ofLp 2 SpaceTime) := WithLp.volume_preserving_ofLp _ _
  have hcont_of : Continuous (@WithLp.ofLp 2 SpaceTime) :=
    (WithLp.linearEquiv 2 ℝ SpaceTime).toLinearMap.continuous_of_finiteDimensional
  let fPlus : SpaceTimeL2 → STA := fun p ↦ splitPlus (f (WithLp.ofLp p))
  let fMinus : SpaceTimeL2 → STA := fun p ↦ splitMinus (f (WithLp.ofLp p))
  have hfPlus_cont : Continuous fPlus := splitPlusCLM.continuous.comp (hf_cont.comp hcont_of)
  have hfMinus_cont : Continuous fMinus := splitMinusCLM.continuous.comp (hf_cont.comp hcont_of)
  have hfPlus_int : Integrable fPlus :=
    hmp_of.integrable_comp_of_integrable (splitPlusCLM.integrable_comp hf)
  have hfMinus_int : Integrable fMinus :=
    hmp_of.integrable_comp_of_integrable (splitMinusCLM.integrable_comp hf)
  let c₁ : ℝ := 1 / (2 * Real.pi)
  let c₂ : ℝ := -(1 / (2 * Real.pi))
  have hc₁ : c₁ ≠ 0 := by positivity
  have hc₂ : c₂ ≠ 0 := by
    have : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
    linarith
  have hsft_plus : ∀ w : SpaceTime,
      splitPlus (sft f w) = (𝓕 fPlus) (WithLp.toLp 2 (c₁ • w.1, c₂ • w.2)) := by
    intro w
    rw [sft_eq_fourier_split hf w, map_add, splitPlus_fourier_splitPlus,
      splitPlus_fourier_splitMinus, add_zero]
    refine congrArg (𝓕 fPlus) (congrArg (WithLp.toLp 2) ?_)
    apply Prod.ext <;> simp [c₁, c₂, smul_eq_mul, div_eq_inv_mul, mul_comm]
  have hsft_minus : ∀ w : SpaceTime,
      splitMinus (sft f w) = (𝓕 fMinus) (WithLp.toLp 2 (c₁ • w.1, c₁ • w.2)) := by
    intro w
    rw [sft_eq_fourier_split hf w, map_add, splitMinus_fourier_splitPlus,
      splitMinus_fourier_splitMinus, zero_add]
    refine congrArg (𝓕 fMinus) (congrArg (WithLp.toLp 2) ?_)
    apply Prod.ext <;> simp [c₁, smul_eq_mul, div_eq_inv_mul, mul_comm]
  have hcompPlus_int :
      Integrable (fun w : SpaceTime ↦ (𝓕 fPlus) (WithLp.toLp 2 (c₁ • w.1, c₂ • w.2))) :=
    (splitPlusCLM.integrable_comp hsft).congr (.of_forall hsft_plus)
  have hcompMinus_int :
      Integrable (fun w : SpaceTime ↦ (𝓕 fMinus) (WithLp.toLp 2 (c₁ • w.1, c₁ • w.2))) :=
    (splitMinusCLM.integrable_comp hsft).congr (.of_forall hsft_minus)
  have hFPlus_int : Integrable (𝓕 fPlus) :=
    (integrable_comp_toLp_iff (𝓕 fPlus)).mp
      ((integrable_comp_prod_smul_iff
        (fun u : SpaceTime ↦ (𝓕 fPlus) (WithLp.toLp 2 u)) hc₁ hc₂).mp hcompPlus_int)
  have hFMinus_int : Integrable (𝓕 fMinus) :=
    (integrable_comp_toLp_iff (𝓕 fMinus)).mp
      ((integrable_comp_prod_smul_iff
        (fun u : SpaceTime ↦ (𝓕 fMinus) (WithLp.toLp 2 u)) hc₁ hc₁).mp hcompMinus_int)
  have hconvPlus : Integrable (fun p : SpaceTimeL2 ↦ 𝐞 (⟪p, WithLp.toLp 2 x⟫) • (𝓕 fPlus) p) := by
    have h0 := (Real.fourierIntegral_convergent_iff (-WithLp.toLp 2 x)).mpr hFPlus_int
    simpa only [inner_neg_right, neg_neg] using h0
  have hconvMinus : Integrable (fun p : SpaceTimeL2 ↦ 𝐞 (⟪p, WithLp.toLp 2 x⟫) • (𝓕 fMinus) p) := by
    have h0 := (Real.fourierIntegral_convergent_iff (-WithLp.toLp 2 x)).mpr hFMinus_int
    simpa only [inner_neg_right, neg_neg] using h0
  have h1 : Integrable (fun w : SpaceTime ↦
      expEt (w.1 * x.1) * splitPlus (sft f w) * expI3 (⟪x.2, w.2⟫)) := by
    simp_rw [invSft_integrand_splitPlus, hsft_plus]
    have hbase : Integrable (fun u : SpaceTime ↦
        𝐞 (⟪WithLp.toLp 2 u, WithLp.toLp 2 x⟫) • (𝓕 fPlus) (WithLp.toLp 2 u)) :=
      (integrable_comp_toLp_iff
        (fun p : SpaceTimeL2 ↦ 𝐞 (⟪p, WithLp.toLp 2 x⟫) • (𝓕 fPlus) p)).mpr hconvPlus
    have hscaled := (integrable_comp_prod_smul_iff
      (fun u : SpaceTime ↦ 𝐞 (⟪WithLp.toLp 2 u, WithLp.toLp 2 x⟫) • (𝓕 fPlus) (WithLp.toLp 2 u))
      hc₁ hc₂).mpr hbase
    refine hscaled.congr (.of_forall fun w ↦ ?_)
    dsimp only
    congr 4
    apply Prod.ext <;> simp [c₁, c₂, smul_eq_mul, div_eq_inv_mul, mul_comm]
  have h2 : Integrable (fun w : SpaceTime ↦
      expEt (w.1 * x.1) * splitMinus (sft f w) * expI3 (⟪x.2, w.2⟫)) := by
    simp_rw [invSft_integrand_splitMinus, hsft_minus]
    have hbase : Integrable (fun u : SpaceTime ↦
        𝐞 (⟪WithLp.toLp 2 u, WithLp.toLp 2 x⟫) • (𝓕 fMinus) (WithLp.toLp 2 u)) :=
      (integrable_comp_toLp_iff
        (fun p : SpaceTimeL2 ↦ 𝐞 (⟪p, WithLp.toLp 2 x⟫) • (𝓕 fMinus) p)).mpr hconvMinus
    have hscaled := (integrable_comp_prod_smul_iff
      (fun u : SpaceTime ↦ 𝐞 (⟪WithLp.toLp 2 u, WithLp.toLp 2 x⟫) • (𝓕 fMinus) (WithLp.toLp 2 u))
      hc₁ hc₁).mpr hbase
    refine hscaled.congr (.of_forall fun w ↦ ?_)
    dsimp only
    congr 4
    apply Prod.ext <;> simp [c₁, smul_eq_mul, div_eq_inv_mul, mul_comm]
  have hsplit : (fun w : SpaceTime ↦ expEt (w.1 * x.1) * sft f w * expI3 (⟪x.2, w.2⟫)) =
      (fun w : SpaceTime ↦
        expEt (w.1 * x.1) * splitPlus (sft f w) * expI3 (⟪x.2, w.2⟫) +
        expEt (w.1 * x.1) * splitMinus (sft f w) * expI3 (⟪x.2, w.2⟫)) := by
    funext w
    conv_lhs => rw [← splitPlus_add_splitMinus (sft f w)]
    noncomm_ring
  have hcoeff : ((1 / (2 * Real.pi)) ^ (4 : ℕ)) * (|c₁⁻¹| * |(c₂ ^ (3 : ℕ))⁻¹|) = 1 := by
    have hc₁_pos : 0 < c₁ := by positivity
    have hc₂_abs : |c₂| = c₁ := by simp [c₁, c₂]
    rw [abs_inv, abs_inv, abs_pow, abs_of_pos hc₁_pos, hc₂_abs]
    simp only [c₁]
    field_simp
  have hcoeff' : ((1 / (2 * Real.pi)) ^ (4 : ℕ)) * (|c₁⁻¹| * |(c₁ ^ (3 : ℕ))⁻¹|) = 1 := by
    have hc₁_pos : 0 < c₁ := by positivity
    rw [abs_inv, abs_inv, abs_pow, abs_of_pos hc₁_pos]
    simp only [c₁]
    field_simp
  have hintPlus : ((1 / (2 * Real.pi)) ^ (4 : ℕ)) •
      ∫ w : SpaceTime, expEt (w.1 * x.1) * splitPlus (sft f w) * expI3 (⟪x.2, w.2⟫) =
        splitPlus (f x) := by
    simp_rw [invSft_integrand_splitPlus, hsft_plus]
    have hrew : (fun w : SpaceTime ↦
          𝐞 (⟪WithLp.toLp 2 (w.1 / (2 * Real.pi), -(1 / (2 * Real.pi)) • w.2),
            WithLp.toLp 2 x⟫) •
          (𝓕 fPlus) (WithLp.toLp 2 (c₁ • w.1, c₂ • w.2))) =
        (fun w : SpaceTime ↦
          𝐞 (⟪WithLp.toLp 2 (c₁ • w.1, c₂ • w.2), WithLp.toLp 2 x⟫) •
          (𝓕 fPlus) (WithLp.toLp 2 (c₁ • w.1, c₂ • w.2))) := by
      funext w
      congr 4
      apply Prod.ext <;> simp [c₁, c₂, smul_eq_mul, div_eq_inv_mul, mul_comm]
    have hchg := integral_comp_prod_smul
      (fun u : SpaceTime ↦
        𝐞 (⟪WithLp.toLp 2 u, WithLp.toLp 2 x⟫) • (𝓕 fPlus) (WithLp.toLp 2 u)) hc₁ hc₂
    rw [hrew, hchg, smul_smul, hcoeff, one_smul]
    have hfourier : ∫ u : SpaceTime,
          𝐞 (⟪WithLp.toLp 2 u, WithLp.toLp 2 x⟫) • (𝓕 fPlus) (WithLp.toLp 2 u) =
        𝓕⁻ (𝓕 fPlus) (WithLp.toLp 2 x) := by
      rw [Real.fourierInv_eq, ← integral_comp_toLp_complexToReal, complexToReal_eq_staNormedSpace]
    rw [hfourier, hfPlus_int.fourierInv_fourier_eq hFPlus_int hfPlus_cont.continuousAt]
  have hintMinus : ((1 / (2 * Real.pi)) ^ (4 : ℕ)) •
      ∫ w : SpaceTime, expEt (w.1 * x.1) * splitMinus (sft f w) * expI3 (⟪x.2, w.2⟫) =
        splitMinus (f x) := by
    simp_rw [invSft_integrand_splitMinus, hsft_minus]
    have hrew : (fun w : SpaceTime ↦
          𝐞 (⟪WithLp.toLp 2 (w.1 / (2 * Real.pi), (1 / (2 * Real.pi)) • w.2),
            WithLp.toLp 2 x⟫) •
          (𝓕 fMinus) (WithLp.toLp 2 (c₁ • w.1, c₁ • w.2))) =
        (fun w : SpaceTime ↦
          𝐞 (⟪WithLp.toLp 2 (c₁ • w.1, c₁ • w.2), WithLp.toLp 2 x⟫) •
          (𝓕 fMinus) (WithLp.toLp 2 (c₁ • w.1, c₁ • w.2))) := by
      funext w
      congr 4
      apply Prod.ext <;> simp [c₁, smul_eq_mul, div_eq_inv_mul, mul_comm]
    have hchg := integral_comp_prod_smul
      (fun u : SpaceTime ↦
        𝐞 (⟪WithLp.toLp 2 u, WithLp.toLp 2 x⟫) • (𝓕 fMinus) (WithLp.toLp 2 u)) hc₁ hc₁
    rw [hrew, hchg, smul_smul, hcoeff', one_smul]
    have hfourier : ∫ u : SpaceTime,
          𝐞 (⟪WithLp.toLp 2 u, WithLp.toLp 2 x⟫) • (𝓕 fMinus) (WithLp.toLp 2 u) =
        𝓕⁻ (𝓕 fMinus) (WithLp.toLp 2 x) := by
      rw [Real.fourierInv_eq, ← integral_comp_toLp_complexToReal, complexToReal_eq_staNormedSpace]
    rw [hfourier, hfMinus_int.fourierInv_fourier_eq hFMinus_int hfMinus_cont.continuousAt]
  rw [invSft_apply, hsplit, integral_add h1 h2, smul_add, hintPlus, hintMinus,
    splitPlus_add_splitMinus]

/-! ### Section 2: LCST Chirp-SFT Reduction and Inversion (Theorem `\ref{thm3}`) -/

/-- Chirp-SFT representation of the LCST for $b \neq 0$ (`\ref{eq4.5}`):
$\mathcal{L}_{A}[f](\boldsymbol{w}) = (2\pi |b|)^{-3/2}
\mathcal{F}_{\mathrm{SFT}}[f(\boldsymbol{y})\exp(i_3 \frac{a}{2b}\underline{y}^2)]
(w_t, \underline{w}/b)\exp(i_3 \frac{d}{2b}\underline{w}^2)$. -/
private theorem lcst_eq_sft_chirp {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (f : SpaceTime → STA)
    (w : SpaceTime) :
    lcst A f w =
      lcstScale (A 0 1) •
        (sft (fun y ↦ f y * expI3 (A 0 0 / (2 * A 0 1) * ‖y.2‖ ^ 2)) (w.1, (1 / A 0 1) • w.2) *
          expI3 (A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2)) := by
  rw [lcst_apply_of_b_ne_zero hb, sft_apply]
  change _ = lcstScale (A 0 1) •
    (mulRightExpI3Equiv (A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2)
      (∫ y : SpaceTime,
        expEt (-(w.1, (1 / A 0 1) • w.2).1 * y.1) *
          (f y * expI3 (A 0 0 / (2 * A 0 1) * ‖y.2‖ ^ 2)) *
          expI3 (-⟪y.2, (w.1, (1 / A 0 1) • w.2).2⟫)))
  rw [← (mulRightExpI3Equiv (A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2)).integral_comp_comm, ← integral_smul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  change expEt (-w.1 * y.1) * f y * lcstKernel A y.2 w.2 =
    lcstScale (A 0 1) •
      ((expEt (-w.1 * y.1) * (f y * expI3 (A 0 0 / (2 * A 0 1) * ‖y.2‖ ^ 2)) *
        expI3 (-⟪y.2, (1 / A 0 1) • w.2⟫)) *
        expI3 (A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2))
  simp only [lcstKernel_apply, Algebra.mul_smul_comm]
  congr 1
  simp only [mul_assoc, ← expI3_add]
  congr 2
  rw [real_inner_smul_right]
  field_simp [hb]
  ring_nf

/-- Inversion theorem for the LCST (Theorem `\ref{thm3}`, eq. `\ref{eq28}`):
for $b \neq 0$ and continuous $f \in L^1(\mathbb{R}^{3,1}, C\ell_{3,1})$ with
$\mathcal{L}_{A}[f] \in L^1(\mathbb{R}^{3,1}, C\ell_{3,1})$,
$\mathcal{L}_{A}^{-1}[\mathcal{L}_{A}[f]](\boldsymbol{x}) =
f(\boldsymbol{x})$. -/
theorem lcst_inversion {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {f : SpaceTime → STA}
    (hf_cont : Continuous f) (hf : Integrable f) (hlcst : Integrable (lcst A f))
    (x : SpaceTime) :
    invLcst A (lcst A f) x = f x := by
  let g : SpaceTime → STA := fun y ↦ f y * expI3 (A 0 0 / (2 * A 0 1) * ‖y.2‖ ^ 2)
  have hg_cont : Continuous g :=
    continuous_mul_expI3 hf_cont (by fun_prop)
  have hg_int : Integrable g := by
    refine Integrable.mono' hf.norm hg_cont.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    have hnorm := staNorm_expEt_mul_mul_expI3 0 (A 0 0 / (2 * A 0 1) * ‖y.2‖ ^ 2) (f y)
    simpa [g, norm_eq_staNorm] using le_of_eq hnorm
  have hsft_scaled : Integrable (fun w : SpaceTime ↦ sft g (w.1, (1 / A 0 1) • w.2)) := by
    have hmul : Integrable (fun w : SpaceTime ↦
        (lcstScale (A 0 1))⁻¹ • (lcst A f w * expI3 (-(A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2)))) := by
      refine Integrable.mono' (hlcst.norm.const_mul |(lcstScale (A 0 1))⁻¹|) ?_
        (.of_forall fun w ↦ ?_)
      · have hasm : AEStronglyMeasurable
            (fun w : SpaceTime ↦
              lcst A f w * expI3 (-(A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2))) volume := by
          have hrew : (fun w : SpaceTime ↦
              lcst A f w * expI3 (-(A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2))) =
              fun w ↦ Real.cos (-(A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2)) • lcst A f w +
                Real.sin (-(A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2)) • mulRightSTA i₃ (lcst A f w) := by
            funext w
            simp only [expI3_def, mul_add, mul_smul_comm, mul_one, mulRightSTA,
              LinearMap.coe_toContinuousLinearMap', LinearMap.mulRight_apply]
          rw [hrew]
          exact ((Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable.smul
              hlcst.aestronglyMeasurable).add
            ((Real.continuous_sin.comp (by fun_prop)).aestronglyMeasurable.smul
              ((mulRightSTA i₃).integrable_comp hlcst).aestronglyMeasurable)
        exact hasm.const_smul (lcstScale (A 0 1))⁻¹
      · rw [norm_smul, Real.norm_eq_abs, norm_eq_staNorm, norm_eq_staNorm]
        have hnorm :=
          staNorm_expEt_mul_mul_expI3 0 (-(A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2)) (lcst A f w)
        simp only [expEt_zero, one_mul] at hnorm
        rw [hnorm]
    refine hmul.congr (.of_forall fun w ↦ ?_)
    dsimp only [g]
    rw [lcst_eq_sft_chirp hb f w, smul_mul_assoc, smul_smul,
      inv_mul_cancel₀ (lcstScale_pos hb).ne', one_smul, mul_assoc, ← expI3_add,
      add_neg_cancel, expI3_zero, mul_one]
  have hsft_g : Integrable (sft g) := by
    have h1 : Integrable (fun w : SpaceTime ↦ sft g ((1 : ℝ) • w.1, (1 / A 0 1) • w.2)) := by
      simpa only [one_smul] using hsft_scaled
    exact (integrable_comp_prod_smul_iff (sft g) one_ne_zero (one_div_ne_zero hb)).mp h1
  rw [invLcst_apply]
  have hint_rew : (fun w : SpaceTime ↦
        expEt (w.1 * x.1) * lcst A f w * lcstKernelNeg A x.2 w.2) =
      (fun w : SpaceTime ↦
        ((lcstScale (A 0 1)) ^ (2 : ℕ)) •
          ((expEt (w.1 * x.1) * sft g (w.1, (1 / A 0 1) • w.2) * expI3 (⟪x.2, (1 / A 0 1) • w.2⟫)) *
            expI3 (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)))) := by
    funext w
    dsimp only [g]
    rw [lcst_eq_sft_chirp hb f w, lcstKernelNeg_apply]
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, ← sq]
    congr 1
    simp only [mul_assoc, ← expI3_add]
    congr 2
    rw [real_inner_smul_right]
    field_simp [hb]
    ring_nf
  rw [hint_rew, integral_smul]
  change (1 / (2 * Real.pi)) • ((lcstScale (A 0 1)) ^ (2 : ℕ)) •
    (∫ w : SpaceTime,
      mulRightExpI3Equiv (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2))
        (expEt (w.1 * x.1) * sft g (w.1, (1 / A 0 1) • w.2) * expI3 (⟪x.2, (1 / A 0 1) • w.2⟫))) =
    f x
  rw [(mulRightExpI3Equiv (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2))).integral_comp_comm]
  change (1 / (2 * Real.pi)) • ((lcstScale (A 0 1)) ^ (2 : ℕ)) •
    ((∫ w : SpaceTime,
      expEt (w.1 * x.1) * sft g (w.1, (1 / A 0 1) • w.2) * expI3 (⟪x.2, (1 / A 0 1) • w.2⟫)) *
      expI3 (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2))) = f x
  rw [smul_smul]
  have hchg := integral_comp_prod_smul
    (fun u : SpaceTime ↦ expEt (u.1 * x.1) * sft g u * expI3 (⟪x.2, u.2⟫))
    one_ne_zero (one_div_ne_zero hb)
  have hchg' : ∫ w : SpaceTime,
        expEt (w.1 * x.1) * sft g (w.1, (1 / A 0 1) • w.2) * expI3 (⟪x.2, (1 / A 0 1) • w.2⟫) =
      (|(1 : ℝ)⁻¹| * |((1 / A 0 1) ^ (3 : ℕ))⁻¹|) •
        ∫ u : SpaceTime, expEt (u.1 * x.1) * sft g u * expI3 (⟪x.2, u.2⟫) := by
    simpa only [one_smul] using hchg
  rw [hchg', Algebra.smul_mul_assoc, smul_smul]
  have hcoeff : (1 / (2 * Real.pi)) * ((lcstScale (A 0 1)) ^ (2 : ℕ)) *
      (|(1 : ℝ)⁻¹| * |((1 / A 0 1) ^ (3 : ℕ))⁻¹|) = (1 / (2 * Real.pi)) ^ (4 : ℕ) := by
    have hpos : 0 < 2 * Real.pi * |A 0 1| := mul_pos Real.two_pi_pos (abs_pos.mpr hb)
    have hscale_sq : (lcstScale (A 0 1)) ^ (2 : ℕ) = ((2 * Real.pi * |A 0 1|) ^ (3 : ℕ))⁻¹ := by
      rw [lcstScale_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]
      have hexp : -(3 / 2 : ℝ) * (2 : ℕ) = -((3 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg hpos.le, Real.rpow_natCast]
    simp only [hscale_sq, one_div, inv_one, abs_one, one_mul, inv_pow, inv_inv, abs_pow]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have habs_ne : |A 0 1| ≠ 0 := abs_ne_zero.mpr hb
    field_simp [hpi_ne, habs_ne]
  rw [hcoeff, ← Algebra.smul_mul_assoc, ← invSft_apply, sft_inversion hg_cont hg_int hsft_g x]
  dsimp only [g]
  rw [mul_assoc, ← expI3_add, add_neg_cancel, expI3_zero, mul_one]

/-- Chirp-SFT representation of the fractional space-time Fourier transform for
$\sin\alpha \neq 0$. -/
theorem frsft_eq_sft_chirp {α : ℝ} (hsin : Real.sin α ≠ 0) (f : SpaceTime → STA)
    (w : SpaceTime) :
    frsft α f w =
      (|(Real.sin α)⁻¹| ^ (3 / 2 : ℝ)) •
        (sft (fun y ↦ f y * expI3 (‖y.2‖ ^ 2 * ((Real.cos α / Real.sin α) / 2)))
            (w.1, (Real.sin α)⁻¹ • w.2) *
          expI3 (‖w.2‖ ^ 2 * ((Real.cos α / Real.sin α) / 2) + (2 * α - Real.pi) / 4)) := by
  rw [frsft_apply, sft_apply]
  change _ = (|(Real.sin α)⁻¹| ^ (3 / 2 : ℝ)) •
    (mulRightExpI3Equiv (‖w.2‖ ^ 2 * ((Real.cos α / Real.sin α) / 2) + (2 * α - Real.pi) / 4)
      (∫ y : SpaceTime,
        expEt (-(w.1, (Real.sin α)⁻¹ • w.2).1 * y.1) *
          (f y * expI3 (‖y.2‖ ^ 2 * ((Real.cos α / Real.sin α) / 2))) *
          expI3 (-⟪y.2, (w.1, (Real.sin α)⁻¹ • w.2).2⟫)))
  rw [← (mulRightExpI3Equiv
    (‖w.2‖ ^ 2 * ((Real.cos α / Real.sin α) / 2) + (2 * α - Real.pi) / 4)).integral_comp_comm,
    ← integral_smul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  change expEt (-w.1 * y.1) * f y * frKernel α y.2 w.2 =
    (|(Real.sin α)⁻¹| ^ (3 / 2 : ℝ)) •
      ((expEt (-w.1 * y.1) * (f y * expI3 (‖y.2‖ ^ 2 * ((Real.cos α / Real.sin α) / 2))) *
        expI3 (-⟪y.2, (Real.sin α)⁻¹ • w.2⟫)) *
        expI3 (‖w.2‖ ^ 2 * ((Real.cos α / Real.sin α) / 2) + (2 * α - Real.pi) / 4))
  simp only [frKernel_apply, Algebra.mul_smul_comm]
  congr 1
  simp only [mul_assoc, ← expI3_add]
  congr 2
  rw [real_inner_smul_right]
  field_simp [hsin]
  ring

/-- Repaired FrSFT inversion theorem (eq. `\ref{eq25}` without the redundant outer
$(\csc\alpha)^{3/2}$ factor): for $\sin\alpha \neq 0$ and continuous
$f \in L^1(\mathbb{R}^{3,1}, C\ell_{3,1})$ with
$\mathcal{F}_{\mathrm{rSFT}}^{\alpha}[f] \in L^1(\mathbb{R}^{3,1}, C\ell_{3,1})$,
$\mathcal{F}_{\mathrm{rSFT}}^{-1,\alpha}[\mathcal{F}_{\mathrm{rSFT}}^{\alpha}[f]](\boldsymbol{x})
= f(\boldsymbol{x})$. -/
theorem frsft_inversion {α : ℝ} (hsin : Real.sin α ≠ 0) {f : SpaceTime → STA}
    (hf_cont : Continuous f) (hf : Integrable f) (hfrsft : Integrable (frsft α f))
    (x : SpaceTime) :
    invFrsft α (frsft α f) x = f x := by
  let g : SpaceTime → STA :=
    fun y ↦ f y * expI3 (‖y.2‖ ^ 2 * ((Real.cos α / Real.sin α) / 2))
  have hg_cont : Continuous g := continuous_mul_expI3 hf_cont (by fun_prop)
  have hg_int : Integrable g := by
    refine Integrable.mono' hf.norm hg_cont.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    have hnorm :=
      staNorm_expEt_mul_mul_expI3 0 (‖y.2‖ ^ 2 * ((Real.cos α / Real.sin α) / 2)) (f y)
    simpa [g, norm_eq_staNorm] using le_of_eq hnorm
  let c : ℝ := |(Real.sin α)⁻¹| ^ (3 / 2 : ℝ)
  have hc_pos : 0 < c := by positivity
  have hsft_scaled : Integrable (fun w : SpaceTime ↦ sft g (w.1, (Real.sin α)⁻¹ • w.2)) := by
    have hmul : Integrable (fun w : SpaceTime ↦
        c⁻¹ • (frsft α f w *
          expI3 (-(‖w.2‖ ^ 2 * ((Real.cos α / Real.sin α) / 2) + (2 * α - Real.pi) / 4)))) := by
      refine Integrable.mono' (hfrsft.norm.const_mul |c⁻¹|) ?_ (.of_forall fun w ↦ ?_)
      · have hasm : AEStronglyMeasurable (fun w : SpaceTime ↦ frsft α f w *
            expI3 (-(‖w.2‖ ^ 2 * ((Real.cos α / Real.sin α) / 2) +
              (2 * α - Real.pi) / 4))) volume := by
          have hrew : (fun w : SpaceTime ↦ frsft α f w *
                expI3 (-(‖w.2‖ ^ 2 * ((Real.cos α / Real.sin α) / 2) +
                  (2 * α - Real.pi) / 4))) =
              fun w ↦ Real.cos (-(‖w.2‖ ^ 2 * ((Real.cos α / Real.sin α) / 2) +
                  (2 * α - Real.pi) / 4)) • frsft α f w +
                Real.sin (-(‖w.2‖ ^ 2 * ((Real.cos α / Real.sin α) / 2) +
                  (2 * α - Real.pi) / 4)) • mulRightSTA i₃ (frsft α f w) := by
            funext w
            simp only [expI3_def, mul_add, mul_smul_comm, mul_one, mulRightSTA,
              LinearMap.coe_toContinuousLinearMap', LinearMap.mulRight_apply]
          rw [hrew]
          exact ((Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable.smul
              hfrsft.aestronglyMeasurable).add
            ((Real.continuous_sin.comp (by fun_prop)).aestronglyMeasurable.smul
              ((mulRightSTA i₃).integrable_comp hfrsft).aestronglyMeasurable)
        exact hasm.const_smul c⁻¹
      · rw [norm_smul, Real.norm_eq_abs, norm_eq_staNorm, norm_eq_staNorm]
        have hnorm := staNorm_expEt_mul_mul_expI3 0
          (-(‖w.2‖ ^ 2 * ((Real.cos α / Real.sin α) / 2) + (2 * α - Real.pi) / 4)) (frsft α f w)
        simp only [expEt_zero, one_mul] at hnorm
        rw [hnorm]
    refine hmul.congr (.of_forall fun w ↦ ?_)
    dsimp only [g]
    rw [frsft_eq_sft_chirp hsin f w]
    change c⁻¹ • (c • (sft _ (w.1, (Real.sin α)⁻¹ • w.2) * expI3 _) * expI3 _) = _
    rw [smul_mul_assoc, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul, mul_assoc, ← expI3_add,
      add_neg_cancel, expI3_zero, mul_one]
  have hsft_g : Integrable (sft g) := by
    have h1 : Integrable (fun w : SpaceTime ↦ sft g ((1 : ℝ) • w.1, (Real.sin α)⁻¹ • w.2)) := by
      simpa only [one_smul] using hsft_scaled
    exact (integrable_comp_prod_smul_iff (sft g) one_ne_zero (inv_ne_zero hsin)).mp h1
  rw [invFrsft_apply]
  have hint_rew : (fun w : SpaceTime ↦ expEt (w.1 * x.1) * frsft α f w * frKernelNeg α x.2 w.2) =
      fun w : SpaceTime ↦ (c * c) • ((expEt (w.1 * x.1) *
          sft g (w.1, (Real.sin α)⁻¹ • w.2) * expI3 (⟪x.2, (Real.sin α)⁻¹ • w.2⟫)) *
        expI3 (-(‖x.2‖ ^ 2 * ((Real.cos α / Real.sin α) / 2)))) := by
    funext w
    dsimp only [g]
    rw [frsft_eq_sft_chirp hsin f w, frKernelNeg_apply]
    change expEt (w.1 * x.1) * (c • _) * (c • _) = _
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
    congr 1
    simp only [mul_assoc, ← expI3_add]
    congr 2
    rw [real_inner_smul_right]
    field_simp [hsin]
    ring
  rw [hint_rew, integral_smul]
  change ((1 / (2 * Real.pi)) ^ (4 : ℕ)) • (c * c) •
    (∫ w : SpaceTime,
      mulRightExpI3Equiv (-(‖x.2‖ ^ 2 * ((Real.cos α / Real.sin α) / 2)))
        (expEt (w.1 * x.1) * sft g (w.1, (Real.sin α)⁻¹ • w.2) *
          expI3 (⟪x.2, (Real.sin α)⁻¹ • w.2⟫))) = f x
  rw [(mulRightExpI3Equiv
    (-(‖x.2‖ ^ 2 * ((Real.cos α / Real.sin α) / 2)))).integral_comp_comm]
  change ((1 / (2 * Real.pi)) ^ (4 : ℕ)) • (c * c) •
    ((∫ w : SpaceTime, expEt (w.1 * x.1) * sft g (w.1, (Real.sin α)⁻¹ • w.2) *
        expI3 (⟪x.2, (Real.sin α)⁻¹ • w.2⟫)) *
      expI3 (-(‖x.2‖ ^ 2 * ((Real.cos α / Real.sin α) / 2)))) = f x
  rw [smul_smul]
  have hchg := integral_comp_prod_smul
    (fun u : SpaceTime ↦ expEt (u.1 * x.1) * sft g u * expI3 (⟪x.2, u.2⟫))
    one_ne_zero (inv_ne_zero hsin)
  have hchg' : ∫ w : SpaceTime,
        expEt (w.1 * x.1) * sft g (w.1, (Real.sin α)⁻¹ • w.2) *
          expI3 (⟪x.2, (Real.sin α)⁻¹ • w.2⟫) =
      (|(1 : ℝ)⁻¹| * |(((Real.sin α)⁻¹) ^ (3 : ℕ))⁻¹|) •
        ∫ u : SpaceTime, expEt (u.1 * x.1) * sft g u * expI3 (⟪x.2, u.2⟫) := by
    simpa only [one_smul] using hchg
  rw [hchg', Algebra.smul_mul_assoc, smul_smul]
  have hscale : (c * c) * (|(1 : ℝ)⁻¹| * |(((Real.sin α)⁻¹) ^ (3 : ℕ))⁻¹|) = 1 := by
    have hcc : c * c = |(Real.sin α)⁻¹| ^ (3 : ℕ) := by
      dsimp only [c]
      rw [← Real.rpow_add (abs_pos.mpr (inv_ne_zero hsin))]
      norm_num
    rw [hcc]
    simp only [inv_one, abs_one, one_mul, inv_pow, inv_inv, abs_inv, abs_pow]
    rw [inv_mul_cancel₀ (pow_ne_zero 3 (abs_ne_zero.mpr hsin))]
  have hcoeff : ((1 / (2 * Real.pi)) ^ (4 : ℕ)) * (c * c) *
      (|(1 : ℝ)⁻¹| * |(((Real.sin α)⁻¹) ^ (3 : ℕ))⁻¹|) = (1 / (2 * Real.pi)) ^ (4 : ℕ) := by
    rw [mul_assoc, hscale, mul_one]
  rw [hcoeff, ← Algebra.smul_mul_assoc, ← invSft_apply, sft_inversion hg_cont hg_int hsft_g x]
  dsimp only [g]
  rw [mul_assoc, ← expI3_add, add_neg_cancel, expI3_zero, mul_one]

/-! ### Section 3: Linearity, Modulation, Translation, and Reflection (Theorem `\ref{thm4}`) -/

/-- Right-hand and left-hand linearity of the LCST for $b \neq 0$ (Theorem `\ref{thm4}`(1)). -/
theorem lcst_linearity_of_b_ne_zero {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {f g : SpaceTime → STA}
    {M N : STA} (hf : Integrable f) (hg : Integrable g)
    (hM : Commute M eₜ) (hN : Commute N i₃) (w : SpaceTime) :
    lcst A (fun x ↦ M * f x + g x * N) w = M * lcst A f w + lcst A g w * N := by
  rw [lcst_apply_of_b_ne_zero hb, lcst_apply_of_b_ne_zero hb, lcst_apply_of_b_ne_zero hb]
  have h1 : Integrable (fun x : SpaceTime ↦ expEt (-w.1 * x.1) * f x * lcstKernel A x.2 w.2) := by
    refine Integrable.mono' (hf.norm.const_mul (lcstScale (A 0 1))) ?_ (.of_forall fun x ↦ ?_)
    · have hcontL : Continuous (fun x : SpaceTime ↦ expEt (-w.1 * x.1)) := by
        simp only [expEt_def]; fun_prop
      have hcontR : Continuous (fun x : SpaceTime ↦ lcstKernel A x.2 w.2) := by
        simp only [lcstKernel_apply, expI3_def]; fun_prop
      exact (hcontL.aestronglyMeasurable.mul hf.aestronglyMeasurable).mul
        hcontR.aestronglyMeasurable
    · rw [lcstKernel_apply, Algebra.mul_smul_comm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (lcstScale_pos hb), norm_eq_staNorm, norm_eq_staNorm,
        staNorm_expEt_mul_mul_expI3]
  have h2 : Integrable (fun x : SpaceTime ↦ expEt (-w.1 * x.1) * g x * lcstKernel A x.2 w.2) := by
    refine Integrable.mono' (hg.norm.const_mul (lcstScale (A 0 1))) ?_ (.of_forall fun x ↦ ?_)
    · have hcontL : Continuous (fun x : SpaceTime ↦ expEt (-w.1 * x.1)) := by
        simp only [expEt_def]; fun_prop
      have hcontR : Continuous (fun x : SpaceTime ↦ lcstKernel A x.2 w.2) := by
        simp only [lcstKernel_apply, expI3_def]; fun_prop
      exact (hcontL.aestronglyMeasurable.mul hg.aestronglyMeasurable).mul
        hcontR.aestronglyMeasurable
    · rw [lcstKernel_apply, Algebra.mul_smul_comm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (lcstScale_pos hb), norm_eq_staNorm, norm_eq_staNorm,
        staNorm_expEt_mul_mul_expI3]
  have h1M : Integrable (fun x : SpaceTime ↦
      M * (expEt (-w.1 * x.1) * f x * lcstKernel A x.2 w.2)) :=
    (mulLeftSTA M).integrable_comp h1
  have h2N : Integrable (fun x : SpaceTime ↦
      (expEt (-w.1 * x.1) * g x * lcstKernel A x.2 w.2) * N) :=
    (mulRightSTA N).integrable_comp h2
  have hsplit : (fun x : SpaceTime ↦
        expEt (-w.1 * x.1) * (M * f x + g x * N) * lcstKernel A x.2 w.2) =
      (fun x : SpaceTime ↦
        M * (expEt (-w.1 * x.1) * f x * lcstKernel A x.2 w.2) +
        (expEt (-w.1 * x.1) * g x * lcstKernel A x.2 w.2) * N) := by
    funext x
    have hcEt : expEt (-w.1 * x.1) * M = M * expEt (-w.1 * x.1) :=
      (commute_expEt_of_commute_eₜ hM (-w.1 * x.1)).symm.eq
    have hcI3 : lcstKernel A x.2 w.2 * N = N * lcstKernel A x.2 w.2 := by
      rw [lcstKernel_apply, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      congr 1
      exact (commute_expI3_of_commute_i₃ hN _).symm.eq
    calc expEt (-w.1 * x.1) * (M * f x + g x * N) * lcstKernel A x.2 w.2
        = (expEt (-w.1 * x.1) * M) * f x * lcstKernel A x.2 w.2 +
          expEt (-w.1 * x.1) * g x * (N * lcstKernel A x.2 w.2) := by noncomm_ring
      _ = M * (expEt (-w.1 * x.1) * f x * lcstKernel A x.2 w.2) +
          (expEt (-w.1 * x.1) * g x * lcstKernel A x.2 w.2) * N := by
          rw [hcEt, ← hcI3]; noncomm_ring
  rw [hsplit, integral_add h1M h2N]
  have hcomm1 : (∫ x : SpaceTime, M * (expEt (-w.1 * x.1) * f x * lcstKernel A x.2 w.2)) =
      M * ∫ x : SpaceTime, expEt (-w.1 * x.1) * f x * lcstKernel A x.2 w.2 :=
    (mulLeftSTA M).integral_comp_comm h1
  have hcomm2 : (∫ x : SpaceTime, (expEt (-w.1 * x.1) * g x * lcstKernel A x.2 w.2) * N) =
      (∫ x : SpaceTime, expEt (-w.1 * x.1) * g x * lcstKernel A x.2 w.2) * N :=
    (mulRightSTA N).integral_comp_comm h2
  rw [hcomm1, hcomm2]

/-- Right-hand and left-hand linearity of the LCST for $b = 0$ (Theorem `\ref{thm4}`(1)). -/
theorem lcst_linearity_of_b_eq_zero {A : SL(2, ℝ)} (hb : A 0 1 = 0) {f g : SpaceTime → STA}
    {M N : STA} (w : SpaceTime) (hf : Integrable (fun t ↦ f (t, A 1 1 • w.2)))
    (hg : Integrable (fun t ↦ g (t, A 1 1 • w.2)))
    (hM : Commute M eₜ) (hN : Commute N i₃) :
    lcst A (fun x ↦ M * f x + g x * N) w = M * lcst A f w + lcst A g w * N := by
  rw [lcst_apply_of_b_eq_zero hb, lcst_apply_of_b_eq_zero hb, lcst_apply_of_b_eq_zero hb]
  have h1 : Integrable (fun t : ℝ ↦
      expEt (-w.1 * t) * f (t, A 1 1 • w.2) * expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2)) := by
    refine Integrable.mono' hf.norm ?_ (.of_forall fun t ↦ ?_)
    · have hcontL : Continuous (fun t : ℝ ↦ expEt (-w.1 * t)) := by
        simp only [expEt_def]; fun_prop
      exact (hcontL.aestronglyMeasurable.mul hf.aestronglyMeasurable).mul_const _
    · rw [norm_eq_staNorm, norm_eq_staNorm, staNorm_expEt_mul_mul_expI3]
  have h2 : Integrable (fun t : ℝ ↦
      expEt (-w.1 * t) * g (t, A 1 1 • w.2) * expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2)) := by
    refine Integrable.mono' hg.norm ?_ (.of_forall fun t ↦ ?_)
    · have hcontL : Continuous (fun t : ℝ ↦ expEt (-w.1 * t)) := by
        simp only [expEt_def]; fun_prop
      exact (hcontL.aestronglyMeasurable.mul hg.aestronglyMeasurable).mul_const _
    · rw [norm_eq_staNorm, norm_eq_staNorm, staNorm_expEt_mul_mul_expI3]
  have h1M : Integrable (fun t : ℝ ↦
      M * (expEt (-w.1 * t) * f (t, A 1 1 • w.2) * expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2))) :=
    (mulLeftSTA M).integrable_comp h1
  have h2N : Integrable (fun t : ℝ ↦
      (expEt (-w.1 * t) * g (t, A 1 1 • w.2) * expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2)) * N) :=
    (mulRightSTA N).integrable_comp h2
  have hsplit : (fun t : ℝ ↦
        expEt (-w.1 * t) * (M * f (t, A 1 1 • w.2) + g (t, A 1 1 • w.2) * N) *
          expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2)) =
      (fun t : ℝ ↦
        M * (expEt (-w.1 * t) * f (t, A 1 1 • w.2) * expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2)) +
        (expEt (-w.1 * t) * g (t, A 1 1 • w.2) * expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2)) * N) := by
    funext t
    have hcEt : expEt (-w.1 * t) * M = M * expEt (-w.1 * t) :=
      (commute_expEt_of_commute_eₜ hM (-w.1 * t)).symm.eq
    have hcI3 : expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2) * N =
        N * expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2) :=
      (commute_expI3_of_commute_i₃ hN _).symm.eq
    calc expEt (-w.1 * t) * (M * f (t, A 1 1 • w.2) + g (t, A 1 1 • w.2) * N) *
            expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2)
        = (expEt (-w.1 * t) * M) * f (t, A 1 1 • w.2) * expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2) +
          expEt (-w.1 * t) * g (t, A 1 1 • w.2) * (N * expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2)) := by
          noncomm_ring
      _ = M * (expEt (-w.1 * t) * f (t, A 1 1 • w.2) * expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2)) +
          (expEt (-w.1 * t) * g (t, A 1 1 • w.2) * expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2)) * N := by
          rw [hcEt, ← hcI3]; noncomm_ring
  rw [hsplit, integral_add h1M h2N]
  have hcomm1 : (∫ t : ℝ, M * (expEt (-w.1 * t) * f (t, A 1 1 • w.2) *
        expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2))) =
      M * ∫ t : ℝ, expEt (-w.1 * t) * f (t, A 1 1 • w.2) * expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2) :=
    (mulLeftSTA M).integral_comp_comm h1
  have hcomm2 : (∫ t : ℝ, (expEt (-w.1 * t) * g (t, A 1 1 • w.2) *
        expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2)) * N) =
      (∫ t : ℝ, expEt (-w.1 * t) * g (t, A 1 1 • w.2) *
        expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2)) * N :=
    (mulRightSTA N).integral_comp_comm h2
  rw [hcomm1, hcomm2, smul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- General right-hand and left-hand linearity of the LCST for all $A \in SL(2, \mathbb{R})$
(Theorem `\ref{thm4}`(1)). -/
theorem lcst_linearity (A : SL(2, ℝ)) {f g : SpaceTime → STA} {M N : STA} (w : SpaceTime)
    (hf : Integrable f) (hg : Integrable g)
    (hf₀ : A 0 1 = 0 → Integrable (fun t ↦ f (t, A 1 1 • w.2)))
    (hg₀ : A 0 1 = 0 → Integrable (fun t ↦ g (t, A 1 1 • w.2)))
    (hM : Commute M eₜ) (hN : Commute N i₃) :
    lcst A (fun x ↦ M * f x + g x * N) w = M * lcst A f w + lcst A g w * N := by
  by_cases hb : A 0 1 = 0
  · exact lcst_linearity_of_b_eq_zero hb w (hf₀ hb) (hg₀ hb) hM hN
  · exact lcst_linearity_of_b_ne_zero hb hf hg hM hN w

/-- Corollary of Theorem `\ref{thm4}`(1) for the explicit 8-term expansions of $M$ and $N$
commuting with $e_t$ and $i_3$ respectively. -/
theorem lcst_linearity_expansion (A : SL(2, ℝ)) {f g : SpaceTime → STA}
    (M₀ Mₜ M₁₂ M₂₃ M₁₃ Mₜ₁₂ Mₜ₂₃ Mₜ₁₃ N₀ N₁ N₂ N₃ N₁₂ N₂₃ N₁₃ N₁₂₃ : ℝ)
    (w : SpaceTime) (hf : Integrable f) (hg : Integrable g)
    (hf₀ : A 0 1 = 0 → Integrable (fun t ↦ f (t, A 1 1 • w.2)))
    (hg₀ : A 0 1 = 0 → Integrable (fun t ↦ g (t, A 1 1 • w.2))) :
    let M : STA := M₀ • 1 + Mₜ • eₜ + M₁₂ • e₁₂ + M₂₃ • e₂₃ + M₁₃ • e₁₃ +
      Mₜ₁₂ • eₜ₁₂ + Mₜ₂₃ • eₜ₂₃ + Mₜ₁₃ • eₜ₁₃
    let N : STA := N₀ • 1 + N₁ • e₁ + N₂ • e₂ + N₃ • e₃ +
      N₁₂ • e₁₂ + N₂₃ • e₂₃ + N₁₃ • e₁₃ + N₁₂₃ • i₃
    lcst A (fun x ↦ M * f x + g x * N) w = M * lcst A f w + lcst A g w * N :=
  lcst_linearity A w hf hg hf₀ hg₀
    (commute_eₜ_of_expansion M₀ Mₜ M₁₂ M₂₃ M₁₃ Mₜ₁₂ Mₜ₂₃ Mₜ₁₃)
    (commute_i₃_of_expansion N₀ N₁ N₂ N₃ N₁₂ N₂₃ N₁₃ N₁₂₃)

/-- Modulation covariance of the LCST for all $A \in SL(2, \mathbb{R})$
(Theorem `\ref{thm4}`(2)). -/
theorem lcst_modulation (A : SL(2, ℝ)) (f : SpaceTime → STA) (u w : SpaceTime) :
    lcst A (fun x ↦ expEt (-u.1 * x.1) * f x * expI3 (-⟪x.2, u.2⟫)) w =
      lcst A f (w.1 + u.1, w.2 + A 0 1 • u.2) *
        expI3 (-(A 1 1 / 2) * (A 0 1 * ‖u.2‖ ^ 2 + 2 * ⟪w.2, u.2⟫)) := by
  by_cases hb : A 0 1 = 0
  · rw [lcst_apply_of_b_eq_zero hb, lcst_apply_of_b_eq_zero hb, hb, zero_smul, add_zero, zero_mul,
      zero_add, Algebra.smul_mul_assoc]
    congr 1
    change _ = mulRightExpI3Equiv (-(A 1 1 / 2) * (2 * ⟪w.2, u.2⟫))
      (∫ t : ℝ, expEt (-(w.1 + u.1) * t) * f (t, A 1 1 • w.2) *
        expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2))
    rw [← (mulRightExpI3Equiv (-(A 1 1 / 2) * (2 * ⟪w.2, u.2⟫))).integral_comp_comm]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    change expEt (-w.1 * t) * (expEt (-u.1 * t) * f (t, A 1 1 • w.2) *
          expI3 (-⟪A 1 1 • w.2, u.2⟫)) * expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2) =
      (expEt (-(w.1 + u.1) * t) * f (t, A 1 1 • w.2) * expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2)) *
        expI3 (-(A 1 1 / 2) * (2 * ⟪w.2, u.2⟫))
    have hL : expEt (-w.1 * t) * expEt (-u.1 * t) = expEt (-(w.1 + u.1) * t) := by
      rw [← expEt_add]; congr 1; ring
    have hR : expI3 (-⟪A 1 1 • w.2, u.2⟫) * expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2) =
        expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2) * expI3 (-(A 1 1 / 2) * (2 * ⟪w.2, u.2⟫)) := by
      rw [← expI3_add, ← expI3_add, real_inner_smul_left]
      congr 1
      ring
    calc expEt (-w.1 * t) * (expEt (-u.1 * t) * f (t, A 1 1 • w.2) *
          expI3 (-⟪A 1 1 • w.2, u.2⟫)) * expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2)
        = (expEt (-w.1 * t) * expEt (-u.1 * t)) * f (t, A 1 1 • w.2) *
            (expI3 (-⟪A 1 1 • w.2, u.2⟫) * expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2)) := by
            noncomm_ring
      _ = expEt (-(w.1 + u.1) * t) * f (t, A 1 1 • w.2) *
            (expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2) *
              expI3 (-(A 1 1 / 2) * (2 * ⟪w.2, u.2⟫))) := by rw [hL, hR]
      _ = (expEt (-(w.1 + u.1) * t) * f (t, A 1 1 • w.2) *
            expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2)) *
            expI3 (-(A 1 1 / 2) * (2 * ⟪w.2, u.2⟫)) := by noncomm_ring
  · rw [lcst_apply_of_b_ne_zero hb, lcst_apply_of_b_ne_zero hb]
    change _ = mulRightExpI3Equiv (-(A 1 1 / 2) * (A 0 1 * ‖u.2‖ ^ 2 + 2 * ⟪w.2, u.2⟫))
      (∫ x : SpaceTime,
        expEt (-(w.1 + u.1, w.2 + A 0 1 • u.2).1 * x.1) * f x *
          lcstKernel A x.2 (w.1 + u.1, w.2 + A 0 1 • u.2).2)
    rw [← (mulRightExpI3Equiv
      (-(A 1 1 / 2) * (A 0 1 * ‖u.2‖ ^ 2 + 2 * ⟪w.2, u.2⟫))).integral_comp_comm]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change expEt (-w.1 * x.1) * (expEt (-u.1 * x.1) * f x * expI3 (-⟪x.2, u.2⟫)) *
        lcstKernel A x.2 w.2 =
      (expEt (-(w.1 + u.1) * x.1) * f x * lcstKernel A x.2 (w.2 + A 0 1 • u.2)) *
        expI3 (-(A 1 1 / 2) * (A 0 1 * ‖u.2‖ ^ 2 + 2 * ⟪w.2, u.2⟫))
    rw [lcstKernel_apply, lcstKernel_apply, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc]
    congr 1
    have hL : expEt (-w.1 * x.1) * expEt (-u.1 * x.1) = expEt (-(w.1 + u.1) * x.1) := by
      rw [← expEt_add]
      congr 1
      ring
    calc expEt (-w.1 * x.1) * (expEt (-u.1 * x.1) * f x * expI3 (-⟪x.2, u.2⟫)) *
            expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2 + A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2 -
              ⟪x.2, w.2⟫ / A 0 1)
        = (expEt (-w.1 * x.1) * expEt (-u.1 * x.1)) * f x *
            (expI3 (-⟪x.2, u.2⟫) *
              expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2 + A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2 -
                ⟪x.2, w.2⟫ / A 0 1)) := by noncomm_ring
      _ = expEt (-(w.1 + u.1) * x.1) * f x *
            (expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2 +
                A 1 1 / (2 * A 0 1) * ‖w.2 + A 0 1 • u.2‖ ^ 2 -
                ⟪x.2, w.2 + A 0 1 • u.2⟫ / A 0 1) *
              expI3 (-(A 1 1 / 2) * (A 0 1 * ‖u.2‖ ^ 2 + 2 * ⟪w.2, u.2⟫))) := by
          rw [hL, ← expI3_add, ← expI3_add]
          congr 2
          rw [norm_add_sq_real, inner_add_right, real_inner_smul_right, real_inner_smul_right,
            norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          field_simp [hb]
          ring
      _ = expEt (-(w.1 + u.1) * x.1) * f x *
            expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2 +
              A 1 1 / (2 * A 0 1) * ‖w.2 + A 0 1 • u.2‖ ^ 2 -
              ⟪x.2, w.2 + A 0 1 • u.2⟫ / A 0 1) *
            expI3 (-(A 1 1 / 2) * (A 0 1 * ‖u.2‖ ^ 2 + 2 * ⟪w.2, u.2⟫)) := by noncomm_ring

/-- Translation covariance of the LCST with the repaired chirp coefficient $(1 - ad)/b$
(Theorem `\ref{thm4}`(3)). -/
theorem lcst_translation {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (f : SpaceTime → STA)
    (y w : SpaceTime) :
    lcst A (fun x ↦ f (x - y)) w =
      expEt (-y.1 * w.1) * lcst A f (w.1, w.2 - A 0 0 • y.2) *
        expI3 (((1 - A 0 0 * A 1 1) / A 0 1) * (A 0 0 * ‖y.2‖ ^ 2 / 2 - ⟪y.2, w.2⟫)) := by
  have hinv : Measure.IsAddRightInvariant (volume : Measure SpaceTime) := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [lcst_apply_of_b_ne_zero hb, lcst_apply_of_b_ne_zero hb,
    ← integral_add_right_eq_self
      (fun x : SpaceTime ↦ expEt (-w.1 * x.1) * f (x - y) * lcstKernel A x.2 w.2) y]
  change _ = mulRightExpI3Equiv
      (((1 - A 0 0 * A 1 1) / A 0 1) * (A 0 0 * ‖y.2‖ ^ 2 / 2 - ⟪y.2, w.2⟫))
    (mulLeftExpEtEquiv (-y.1 * w.1)
      (∫ x : SpaceTime,
        expEt (-(w.1, w.2 - A 0 0 • y.2).1 * x.1) * f x *
          lcstKernel A x.2 (w.1, w.2 - A 0 0 • y.2).2))
  rw [← (mulLeftExpEtEquiv (-y.1 * w.1)).integral_comp_comm,
    ← (mulRightExpI3Equiv
      (((1 - A 0 0 * A 1 1) / A 0 1) * (A 0 0 * ‖y.2‖ ^ 2 / 2 - ⟪y.2, w.2⟫))).integral_comp_comm]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  change expEt (-w.1 * (z + y).1) * f (z + y - y) * lcstKernel A (z + y).2 w.2 =
    expEt (-y.1 * w.1) * (expEt (-w.1 * z.1) * f z * lcstKernel A z.2 (w.2 - A 0 0 • y.2)) *
      expI3 (((1 - A 0 0 * A 1 1) / A 0 1) * (A 0 0 * ‖y.2‖ ^ 2 / 2 - ⟪y.2, w.2⟫))
  rw [add_sub_cancel_right, Prod.fst_add, Prod.snd_add]
  simp only [lcstKernel_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  congr 1
  have hL : expEt (-w.1 * (z.1 + y.1)) = expEt (-y.1 * w.1) * expEt (-w.1 * z.1) := by
    rw [← expEt_add]
    congr 1
    ring
  calc expEt (-w.1 * (z.1 + y.1)) * f z *
          expI3 (A 0 0 / (2 * A 0 1) * ‖z.2 + y.2‖ ^ 2 + A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2 -
            ⟪z.2 + y.2, w.2⟫ / A 0 1)
      = expEt (-y.1 * w.1) * (expEt (-w.1 * z.1) * f z *
          (expI3 (A 0 0 / (2 * A 0 1) * ‖z.2‖ ^ 2 + A 1 1 / (2 * A 0 1) * ‖w.2 - A 0 0 • y.2‖ ^ 2 -
              ⟪z.2, w.2 - A 0 0 • y.2⟫ / A 0 1) *
            expI3 (((1 - A 0 0 * A 1 1) / A 0 1) * (A 0 0 * ‖y.2‖ ^ 2 / 2 - ⟪y.2, w.2⟫)))) := by
        rw [hL]
        simp only [mul_assoc, ← expI3_add]
        congr 4
        rw [norm_add_sq_real, norm_sub_sq_real, inner_add_left, inner_sub_right,
          real_inner_smul_right, real_inner_smul_right, real_inner_comm w.2 y.2,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        field_simp [hb]
        ring
    _ = expEt (-y.1 * w.1) * (expEt (-w.1 * z.1) * f z *
          expI3 (A 0 0 / (2 * A 0 1) * ‖z.2‖ ^ 2 + A 1 1 / (2 * A 0 1) * ‖w.2 - A 0 0 • y.2‖ ^ 2 -
            ⟪z.2, w.2 - A 0 0 • y.2⟫ / A 0 1)) *
          expI3 (((1 - A 0 0 * A 1 1) / A 0 1) * (A 0 0 * ‖y.2‖ ^ 2 / 2 - ⟪y.2, w.2⟫)) := by
        noncomm_ring

/-- Equivalent form of Theorem `\ref{thm4}`(3) using $(1 - ad)/b = -c$ from $ad - bc = 1$. -/
theorem lcst_translation_eq_neg_c {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (f : SpaceTime → STA)
    (y w : SpaceTime) :
    lcst A (fun x ↦ f (x - y)) w =
      expEt (-y.1 * w.1) * lcst A f (w.1, w.2 - A 0 0 • y.2) *
        expI3 ((-A 1 0) * (A 0 0 * ‖y.2‖ ^ 2 / 2 - ⟪y.2, w.2⟫)) := by
  rw [lcst_translation hb f y w]
  have hc : (1 - A 0 0 * A 1 1) / A 0 1 = -A 1 0 := by
    have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one A
    field_simp [hb]
    linarith
  rw [hc]

/-- Reflection symmetry of the LCST for all $A \in SL(2, \mathbb{R})$ (Theorem `\ref{thm4}`(4)). -/
theorem lcst_reflection (A : SL(2, ℝ)) (f : SpaceTime → STA) (w : SpaceTime) :
    lcst A (fun x ↦ f (-x)) w = lcst A f (-w) := by
  by_cases hb : A 0 1 = 0
  · rw [lcst_apply_of_b_eq_zero hb, lcst_apply_of_b_eq_zero hb]
    congr 1
    rw [← integral_neg_eq_self
      (fun t : ℝ ↦
        expEt (-w.1 * t) * f (-(t, A 1 1 • w.2)) * expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2))]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    have h1 : -w.1 * -t = -(-w).1 * t := by
      change -w.1 * -t = -(-w.1) * t
      ring
    have h2 : (-t, A 1 1 • w.2) = -(t, A 1 1 • (-w).2) := by
      apply Prod.ext
      · rfl
      · change A 1 1 • w.2 = -(A 1 1 • (-w.2))
        rw [smul_neg, neg_neg]
    have h3 : ‖w.2‖ ^ 2 = ‖(-w).2‖ ^ 2 := by
      change ‖w.2‖ ^ 2 = ‖-w.2‖ ^ 2
      rw [norm_neg]
    rw [h1, h2, neg_neg, h3]
  · have hneg : (-1 : ℝ) ≠ 0 := by norm_num
    have hchg := integral_comp_prod_smul
      (fun x : SpaceTime ↦ expEt (-w.1 * x.1) * f (-x) * lcstKernel A x.2 w.2) hneg hneg
    have hcoeff : |(-1 : ℝ)⁻¹| * |((-1 : ℝ) ^ (3 : ℕ))⁻¹| = 1 := by norm_num
    rw [hcoeff, one_smul] at hchg
    rw [lcst_apply_of_b_ne_zero hb, lcst_apply_of_b_ne_zero hb, ← hchg]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hnegx : ((-1 : ℝ) • x.1, (-1 : ℝ) • x.2) = -x := by
      apply Prod.ext
      · change (-1 : ℝ) * x.1 = -x.1; ring
      · change (-1 : ℝ) • x.2 = -x.2; rw [neg_one_smul]
    dsimp only
    rw [hnegx, neg_neg]
    have h1 : -w.1 * ((-1 : ℝ) • x.1) = -(-w).1 * x.1 := by
      change -w.1 * ((-1 : ℝ) * x.1) = -(-w.1) * x.1
      ring
    have h2 : lcstKernel A ((-1 : ℝ) • x.2) w.2 = lcstKernel A x.2 (-w).2 := by
      change lcstKernel A ((-1 : ℝ) • x.2) w.2 = lcstKernel A x.2 (-w.2)
      simp only [lcstKernel_apply, neg_one_smul, norm_neg, inner_neg_left, inner_neg_right]
    rw [h1, h2]
end Papers.arxiv_2405_10990
