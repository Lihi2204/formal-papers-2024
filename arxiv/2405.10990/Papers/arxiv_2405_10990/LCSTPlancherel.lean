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
import PaperLib.Analysis.Fourier.BochnerPlancherel
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Papers.arxiv_2405_10990.ConvolutionTheorems
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Plancherel and Parseval Theorems for the One-Sided LCST

This module formalizes the Plancherel inner-product theorem (`\ref{thm5}`, eq. `\ref{eq30}`) and
Parseval norm identity (`\ref{thm6}`, eq. `\ref{eq31}`) for the one-sided linear canonical
space-time transform (LCST) across all parameter matrices $A \in SL(2, \mathbb{R})$ (both $b \neq 0$
and $b = 0$ under the unitary 3D scaling $|d|^{3/2}$ in eq. `\ref{eq27}`).

## Main results

* `Papers.arxiv_2405_10990.lcst_plancherel`: Plancherel identity
  $\langle \mathcal{L}_A[f_1], \mathcal{L}_A[f_2] \rangle_{L^2} =
  2\pi \langle f_1, f_2 \rangle_{L^2}$ for all $A \in SL(2, \mathbb{R})$ (`\ref{thm5}`).
* `Papers.arxiv_2405_10990.lcst_parseval`, `lcst_parseval_sqrt`: Parseval identity
  $\|\mathcal{L}_A[f]\|_{L^2}^2 = 2\pi \|f\|_{L^2}^2$ and unsquared $L^2$-norm identity
  $\|\mathcal{L}_A[f]\|_2 = \sqrt{2\pi}\|f\|_2$ for all $A \in SL(2, \mathbb{R})$ (`\ref{thm6}`).

## Source correspondence

* Section 3.2: Theorems `\ref{thm5}` and `\ref{thm6}` (eqs. `\ref{eq30}`–
  `\ref{eq31}`).
-/

public section

namespace Papers.arxiv_2405_10990

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace FourierTransform MatrixGroups

/-! ### Private Algebraic, Continuity, and Scaling Helpers -/

private noncomputable def splitPlusCLM : STA →L[ℝ] STA :=
  splitPlus.toContinuousLinearMap

private noncomputable def splitMinusCLM : STA →L[ℝ] STA :=
  splitMinus.toContinuousLinearMap

private noncomputable def mulRightSTA (N : STA) : STA →L[ℝ] STA :=
  (LinearMap.mulRight ℝ N).toContinuousLinearMap

private theorem continuous_staInner : Continuous (fun p : STA × STA ↦ staInner p.1 p.2) := by
  have heq : (fun p : STA × STA ↦ staInner p.1 p.2) = fun p ↦ @inner ℝ STA _ p.1 p.2 := by
    funext p; exact (inner_eq_staInner p.1 p.2).symm
  rw [heq]
  exact continuous_inner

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

private theorem complexToReal_eq_staNormedSpace :
    (NormedSpace.complexToReal : NormedSpace ℝ STA) =
      instInnerProductSpaceSTA.toNormedSpace := by
  ext r x
  exact IsScalarTower.algebraMap_smul ℂ r x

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

private theorem integral_comp_toLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : SpaceTimeL2 → E) :
    ∫ w : SpaceTime, g (WithLp.toLp 2 w) = ∫ p : SpaceTimeL2, g p := by
  have hmp : MeasurePreserving (@WithLp.toLp 2 SpaceTime) := WithLp.volume_preserving_toLp _ _
  exact hmp.integral_comp (MeasurableEquiv.toLp 2 SpaceTime).measurableEmbedding g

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

private theorem ae_comp_prod_smul {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    {P : SpaceTime → Prop} (hP : ∀ᵐ x : SpaceTime, P x) :
    ∀ᵐ x : SpaceTime, P (c₁ • x.1, c₂ • x.2) := by
  rw [ae_iff] at hP ⊢
  obtain ⟨S, hsub, hS_meas, hS_zero⟩ := exists_measurable_superset_of_null hP
  have hpre : {x : SpaceTime | ¬ P (c₁ • x.1, c₂ • x.2)} ⊆ (prodScaleEquiv hc₁ hc₂) ⁻¹' S :=
    fun x hx ↦ hsub hx
  refine measure_mono_null hpre ?_
  rw [← Measure.map_apply (prodScaleEquiv hc₁ hc₂).measurable hS_meas,
    map_volume_prodScaleEquiv hc₁ hc₂]
  simp [hS_zero]

/-! ### Complex Inner Product Space on `STA` and Orthogonal Trace Identities -/

private theorem staInner_eₜ_mul_symm (x y : STA) :
    staInner (eₜ * y) x = -staInner (eₜ * x) y := by
  have h1 : staInner (eₜ * y) x = -staInner y (eₜ * x) := by
    simp only [staInner_def, principalReverse_mul, principalReverse_eₜ]
    calc staTrace (eₜ * y * principalReverse x)
        = staTrace (eₜ * (y * principalReverse x)) := by noncomm_ring
      _ = staTrace (y * principalReverse x * eₜ) :=
            staTrace_mul_comm eₜ (y * principalReverse x)
      _ = -staTrace (y * (principalReverse x * -eₜ)) := by
            rw [← map_neg]; congr 1; noncomm_ring
  rw [h1, ← inner_eq_staInner y, ← inner_eq_staInner (eₜ * x), real_inner_comm]

@[instance_reducible]
private noncomputable def instInnerComplexSTA : Inner ℂ STA where
  inner x y := (staInner x y : ℂ) + (staInner (eₜ * x) y : ℂ) * Complex.I

@[instance_reducible]
private noncomputable def instInnerProductSpaceComplexSTA : InnerProductSpace ℂ STA where
  toInner := instInnerComplexSTA
  toNormedSpace := instNormedSpaceComplexSTA
  norm_sq_eq_re_inner x := by
    rw [norm_eq_staNorm, staNorm_sq, staNormSq_def]
    simp [inner]
  conj_inner_symm x y := by
    change starRingEnd ℂ ((staInner y x : ℂ) + (staInner (eₜ * y) x : ℂ) * Complex.I) =
      (staInner x y : ℂ) + (staInner (eₜ * x) y : ℂ) * Complex.I
    apply Complex.ext
    · simp only [Complex.conj_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_self, add_zero]
      rw [← inner_eq_staInner, ← inner_eq_staInner, real_inner_comm]
    · simp only [Complex.conj_im, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero,
        add_zero, zero_add]
      rw [staInner_eₜ_mul_symm]
      ring
  add_left x y z := by
    change ((staInner (x + y) z : ℂ) + (staInner (eₜ * (x + y)) z : ℂ) * Complex.I) =
      ((staInner x z : ℂ) + (staInner (eₜ * x) z : ℂ) * Complex.I) +
        ((staInner y z : ℂ) + (staInner (eₜ * y) z : ℂ) * Complex.I)
    have h1 : staInner (x + y) z = staInner x z + staInner y z := by
      rw [← inner_eq_staInner, ← inner_eq_staInner, ← inner_eq_staInner, inner_add_left]
    have h2 : staInner (eₜ * (x + y)) z = staInner (eₜ * x) z + staInner (eₜ * y) z := by
      rw [mul_add, ← inner_eq_staInner, ← inner_eq_staInner, ← inner_eq_staInner, inner_add_left]
    rw [h1, h2]
    push_cast
    ring
  smul_left x y c := by
    change ((staInner (c • x) y : ℂ) + (staInner (eₜ * (c • x)) y : ℂ) * Complex.I) =
      starRingEnd ℂ c * ((staInner x y : ℂ) + (staInner (eₜ * x) y : ℂ) * Complex.I)
    have hcx : c • x = c.re • x + c.im • (eₜ * x) := rfl
    have hecx : eₜ * (c • x) = c.re • (eₜ * x) + (-c.im) • x := by
      rw [hcx, mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm, ← mul_assoc,
        eₜ_mul_eₜ, neg_one_mul, smul_neg, neg_smul]
    have h1 : staInner (c • x) y = c.re * staInner x y + c.im * staInner (eₜ * x) y := by
      rw [hcx, ← inner_eq_staInner, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, inner_eq_staInner, inner_eq_staInner]
    have h2 : staInner (eₜ * (c • x)) y =
        c.re * staInner (eₜ * x) y + (-c.im) * staInner x y := by
      rw [hecx, ← inner_eq_staInner, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, inner_eq_staInner, inner_eq_staInner]
    rw [h1, h2]
    apply Complex.ext <;> simp

private theorem staInner_splitPlus_splitMinus (a b : STA) :
    staInner (splitPlus a) (splitMinus b) = 0 := by
  calc staInner (splitPlus a) (splitMinus b)
      = staTrace (splitPlus a * principalReverse (splitMinus b)) := staInner_def _ _
    _ = staTrace (principalReverse (splitPlus a * principalReverse (splitMinus b))) :=
          (staTrace_principalReverse _).symm
    _ = staTrace (splitMinus b * principalReverse (splitPlus a)) := by
          rw [principalReverse_mul, principalReverse_involutive]
    _ = staTrace (principalReverse (splitPlus a) * splitMinus b) :=
          staTrace_mul_comm (splitMinus b) (principalReverse (splitPlus a))
    _ = 0 := by
          simpa using staTrace_expI3_mul_principalReverse_splitPlus_mul_splitMinus 0 a b

private theorem staInner_splitMinus_splitPlus (a b : STA) :
    staInner (splitMinus a) (splitPlus b) = 0 := by
  rw [← inner_eq_staInner, real_inner_comm, inner_eq_staInner]
  exact staInner_splitPlus_splitMinus b a

private theorem staInner_eq_splitPlus_add_splitMinus (a b : STA) :
    staInner a b =
      staInner (splitPlus a) (splitPlus b) + staInner (splitMinus a) (splitMinus b) := by
  have ha : a = splitPlus a + splitMinus a := (splitPlus_add_splitMinus a).symm
  have hb : b = splitPlus b + splitMinus b := (splitPlus_add_splitMinus b).symm
  conv_lhs => rw [ha, hb, ← inner_eq_staInner, inner_add_left, inner_add_right, inner_add_right,
    inner_eq_staInner, inner_eq_staInner, inner_eq_staInner, inner_eq_staInner]
  rw [staInner_splitPlus_splitMinus, staInner_splitMinus_splitPlus]
  ring

private theorem staInner_mul_expI3_right (a b : STA) (α : ℝ) :
    staInner (a * expI3 α) (b * expI3 α) = staInner a b := by
  simp only [staInner_def, principalReverse_mul, principalReverse_expI3]
  calc staTrace (a * expI3 α * (expI3 (-α) * principalReverse b))
      = staTrace (a * (expI3 α * expI3 (-α)) * principalReverse b) := by noncomm_ring
    _ = staTrace (a * principalReverse b) := by rw [expI3_mul_neg, mul_one]

private theorem finrank_spaceTimeL2 : Module.finrank ℝ SpaceTimeL2 = 4 := by
  rw [(WithLp.linearEquiv 2 ℝ SpaceTime).finrank_eq, Module.finrank_prod, Module.finrank_self,
    finrank_euclideanSpace_fin]

private theorem memLp_two_mul_expI3 {f : SpaceTime → STA} (hf₂ : MemLp f 2)
    {θ : SpaceTime → ℝ} (hθ : Continuous θ) :
    MemLp (fun y ↦ f y * expI3 (θ y)) 2 := by
  have hasm : AEStronglyMeasurable (fun y ↦ f y * expI3 (θ y)) volume := by
    have hrew : (fun y ↦ f y * expI3 (θ y)) =
        fun y ↦ Real.cos (θ y) • f y + Real.sin (θ y) • mulRightSTA i₃ (f y) := by
      funext y
      simp only [expI3_def, mul_add, mul_smul_comm, mul_one, mulRightSTA,
        LinearMap.coe_toContinuousLinearMap', LinearMap.mulRight_apply]
    rw [hrew]
    exact ((Real.continuous_cos.comp hθ).aestronglyMeasurable.smul hf₂.aestronglyMeasurable).add
      ((Real.continuous_sin.comp hθ).aestronglyMeasurable.smul
        ((mulRightSTA i₃).continuous.comp_aestronglyMeasurable hf₂.aestronglyMeasurable))
  refine hf₂.mono hasm (.of_forall fun y ↦ ?_)
  rw [norm_eq_staNorm, norm_eq_staNorm]
  have hnorm := staNorm_expEt_mul_mul_expI3 0 (θ y) (f y)
  simp only [expEt_zero, one_mul] at hnorm
  exact le_of_eq hnorm

private theorem integrable_staInner_of_memLp {α : Type*} [MeasureSpace α]
    {u v : α → STA} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun x ↦ staInner (u x) (v x)) volume := by
  have h1 : Integrable (fun x ↦ inner ℝ ((hu.toLp u) x) ((hv.toLp v) x)) volume :=
    L2.integrable_inner (hu.toLp u) (hv.toLp v)
  refine h1.congr ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx1 hx2
  rw [hx1, hx2, inner_eq_staInner]

private theorem bochnerFourier_spaceTimeL2_apply (F : SpaceTimeL2 → STA) (ξ : SpaceTimeL2) :
    bochnerFourier F ξ = ((2 * Real.pi)⁻¹ ^ (2 : ℕ)) • 𝓕 F ((2 * Real.pi)⁻¹ • ξ) := by
  rw [bochnerFourier_eq_smul_fourier, complexToReal_eq_staNormedSpace]
  have hfin : (Module.finrank ℝ SpaceTimeL2 : ℝ) = 4 := by exact_mod_cast finrank_spaceTimeL2
  have hcoeff : (2 * Real.pi) ^ (-(Module.finrank ℝ SpaceTimeL2 : ℝ) / 2) =
      (2 * Real.pi)⁻¹ ^ (2 : ℕ) := by
    rw [hfin]
    have hexp : -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg Real.two_pi_pos.le, Real.rpow_natCast, inv_pow]
  rw [hcoeff]

private theorem smul_distrib_eq_smul (r : ℝ) (x : STA) :
    @HSMul.hSMul ℝ STA STA (@instHSMul ℝ STA DistribMulAction.toDistribSMul.toSMul) r x =
      r • x := by
  have h1 : @HSMul.hSMul ℝ STA STA (@instHSMul ℝ STA DistribMulAction.toDistribSMul.toSMul) r x =
      @HSMul.hSMul ℝ STA STA (@instHSMul ℝ STA
        (@Algebra.toModule ℝ STA _ _
          (CliffordAlgebra.instAlgebra _)).toDistribMulAction.toDistribSMul.toSMul)
        r x := rfl
  rw [h1, Algebra.smul_def, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

private theorem staInner_bochnerFourier_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F₁ F₂ : E → STA} (hF₁ : Integrable F₁) (hF₁₂ : MemLp F₁ 2)
    (hF₂ : Integrable F₂) (hF₂₂ : MemLp F₂ 2) :
    ∫ ξ : E, staInner (bochnerFourier F₁ ξ) (bochnerFourier F₂ ξ) =
      ∫ p : E, staInner (F₁ p) (F₂ p) := by
  let _ : InnerProductSpace ℂ STA := instInnerProductSpaceComplexSTA
  let _ : CompleteSpace STA := FiniteDimensional.completeSpace ℝ STA
  have hB₁ : MemLp (bochnerFourier F₁) 2 := hF₁.memLp_bochnerFourier_two hF₁₂
  have hB₂ : MemLp (bochnerFourier F₂) 2 := hF₂.memLp_bochnerFourier_two hF₂₂
  have hbp := hF₁.integral_inner_bochnerFourier_eq hF₁₂ hF₂ hF₂₂
  have hre : RCLike.re
      (∫ ξ : E, @inner ℂ STA instInnerComplexSTA
        (bochnerFourier F₁ ξ) (bochnerFourier F₂ ξ)) =
      RCLike.re (∫ p : E, @inner ℂ STA instInnerComplexSTA (F₁ p) (F₂ p)) :=
    congrArg Complex.re hbp
  have hB_int : Integrable
      (fun ξ : E ↦ @inner ℂ STA instInnerComplexSTA
        (bochnerFourier F₁ ξ) (bochnerFourier F₂ ξ)) := by
    have h1 := L2.integrable_inner (𝕜 := ℂ) (hB₁.toLp (bochnerFourier F₁))
      (hB₂.toLp (bochnerFourier F₂))
    refine h1.congr ?_
    filter_upwards [hB₁.coeFn_toLp, hB₂.coeFn_toLp] with ξ hξ1 hξ2
    rw [hξ1, hξ2]
  have hF_int : Integrable
      (fun p : E ↦ @inner ℂ STA instInnerComplexSTA (F₁ p) (F₂ p)) := by
    have h1 := L2.integrable_inner (𝕜 := ℂ) (hF₁₂.toLp F₁) (hF₂₂.toLp F₂)
    refine h1.congr ?_
    filter_upwards [hF₁₂.coeFn_toLp, hF₂₂.coeFn_toLp] with p hp1 hp2
    rw [hp1, hp2]
  rw [← integral_re hB_int, ← integral_re hF_int] at hre
  have hre_inner : ∀ a b : STA, (@inner ℂ STA instInnerComplexSTA a b).re = staInner a b :=
    fun _ _ ↦ by simp [Inner.inner]
  simpa only [RCLike.re_to_complex, hre_inner] using hre

private theorem fourier_staInner_parseval {F₁ F₂ : SpaceTimeL2 → STA}
    (hF₁ : Integrable F₁) (hF₁₂ : MemLp F₁ 2) (hF₂ : Integrable F₂) (hF₂₂ : MemLp F₂ 2) :
    MemLp (𝓕 F₁) 2 ∧ MemLp (𝓕 F₂) 2 ∧
      ∫ η : SpaceTimeL2, staInner (𝓕 F₁ η) (𝓕 F₂ η) =
        ∫ p : SpaceTimeL2, staInner (F₁ p) (F₂ p) := by
  let _ : InnerProductSpace ℂ STA := instInnerProductSpaceComplexSTA
  let _ : CompleteSpace STA := FiniteDimensional.completeSpace ℝ STA
  refine ⟨hF₁.memLp_fourier_two hF₁₂, hF₂.memLp_fourier_two hF₂₂, ?_⟩
  have hpi2_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hpi2_ne : (2 * Real.pi : ℝ) ≠ 0 := hpi2_pos.ne'
  have hinv_ne : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0 := inv_ne_zero hpi2_ne
  let c : ℝ := (2 * Real.pi)⁻¹ ^ (2 : ℕ)
  rw [← staInner_bochnerFourier_eq hF₁ hF₁₂ hF₂ hF₂₂]
  have hbf_eq :
      (fun ξ : SpaceTimeL2 ↦ staInner (bochnerFourier F₁ ξ) (bochnerFourier F₂ ξ)) =
      fun ξ : SpaceTimeL2 ↦
        staInner (c • 𝓕 F₁ ((2 * Real.pi)⁻¹ • ξ)) (c • 𝓕 F₂ ((2 * Real.pi)⁻¹ • ξ)) := by
    funext ξ
    rw [bochnerFourier_spaceTimeL2_apply, bochnerFourier_spaceTimeL2_apply]
  rw [hbf_eq]
  have hpull : (fun ξ : SpaceTimeL2 ↦
        staInner (c • 𝓕 F₁ ((2 * Real.pi)⁻¹ • ξ)) (c • 𝓕 F₂ ((2 * Real.pi)⁻¹ • ξ))) =
      fun ξ : SpaceTimeL2 ↦
        (c * c) • staInner (𝓕 F₁ ((2 * Real.pi)⁻¹ • ξ)) (𝓕 F₂ ((2 * Real.pi)⁻¹ • ξ)) := by
    funext ξ
    rw [← smul_distrib_eq_smul, ← smul_distrib_eq_smul, ← inner_eq_staInner,
      real_inner_smul_left, real_inner_smul_right, inner_eq_staInner, smul_eq_mul, mul_assoc]
  rw [hpull, integral_smul]
  have hchg : ∫ ξ : SpaceTimeL2,
        staInner (𝓕 F₁ ((2 * Real.pi)⁻¹ • ξ)) (𝓕 F₂ ((2 * Real.pi)⁻¹ • ξ)) =
      ((2 * Real.pi) ^ (4 : ℕ)) •
        ∫ η : SpaceTimeL2, staInner (𝓕 F₁ η) (𝓕 F₂ η) := by
    rw [← integral_comp_toLp
        (fun ξ : SpaceTimeL2 ↦ staInner (𝓕 F₁ ((2 * Real.pi)⁻¹ • ξ)) (𝓕 F₂ ((2 * Real.pi)⁻¹ • ξ))),
      ← integral_comp_toLp (fun η : SpaceTimeL2 ↦ staInner (𝓕 F₁ η) (𝓕 F₂ η))]
    have hprod_eq : (fun u : SpaceTime ↦
          staInner (𝓕 F₁ ((2 * Real.pi)⁻¹ • WithLp.toLp 2 u))
            (𝓕 F₂ ((2 * Real.pi)⁻¹ • WithLp.toLp 2 u))) =
        fun u : SpaceTime ↦
          staInner (𝓕 F₁ (WithLp.toLp 2 ((2 * Real.pi)⁻¹ • u.1, (2 * Real.pi)⁻¹ • u.2)))
            (𝓕 F₂ (WithLp.toLp 2 ((2 * Real.pi)⁻¹ • u.1, (2 * Real.pi)⁻¹ • u.2))) := rfl
    rw [hprod_eq, integral_comp_prod_smul
      (fun u : SpaceTime ↦ staInner (𝓕 F₁ (WithLp.toLp 2 u)) (𝓕 F₂ (WithLp.toLp 2 u)))
      hinv_ne hinv_ne]
    congr 1
    rw [abs_inv, abs_inv, abs_inv, abs_pow, abs_inv, abs_of_pos hpi2_pos]
    field_simp [hpi2_ne]
  rw [hchg, smul_smul]
  have hcoeff : (c * c) * ((2 * Real.pi) ^ (4 : ℕ)) = 1 := by
    dsimp only [c]
    field_simp [hpi2_ne]
  rw [hcoeff, one_smul]

/-! ### Plancherel Proof for $b \neq 0$ and $b = 0$ -/

private theorem lcst_plancherel_of_b_ne_zero {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    {f₁ f₂ : SpaceTime → STA} (hf₁ : Integrable f₁) (hf₁₂ : MemLp f₁ 2)
    (hf₂ : Integrable f₂) (hf₂₂ : MemLp f₂ 2) :
    ∫ w : SpaceTime, staInner (lcst A f₁ w) (lcst A f₂ w) =
      2 * Real.pi * ∫ x : SpaceTime, staInner (f₁ x) (f₂ x) := by
  let θ : SpaceTime → ℝ := fun y ↦ A 0 0 / (2 * A 0 1) * ‖y.2‖ ^ 2
  have hθ_cont : Continuous θ := by dsimp only [θ]; fun_prop
  let g₁ : SpaceTime → STA := fun y ↦ f₁ y * expI3 (θ y)
  let g₂ : SpaceTime → STA := fun y ↦ f₂ y * expI3 (θ y)
  have hg₁_int : Integrable g₁ := by
    refine Integrable.mono' hf₁.norm
      (memLp_two_mul_expI3 hf₁₂ hθ_cont).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [norm_eq_staNorm, norm_eq_staNorm]
    have hnorm := staNorm_expEt_mul_mul_expI3 0 (θ y) (f₁ y)
    simp only [expEt_zero, one_mul] at hnorm
    exact le_of_eq hnorm
  have hg₂_int : Integrable g₂ := by
    refine Integrable.mono' hf₂.norm
      (memLp_two_mul_expI3 hf₂₂ hθ_cont).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [norm_eq_staNorm, norm_eq_staNorm]
    have hnorm := staNorm_expEt_mul_mul_expI3 0 (θ y) (f₂ y)
    simp only [expEt_zero, one_mul] at hnorm
    exact le_of_eq hnorm
  have hg₁₂ : MemLp g₁ 2 := memLp_two_mul_expI3 hf₁₂ hθ_cont
  have hg₂₂ : MemLp g₂ 2 := memLp_two_mul_expI3 hf₂₂ hθ_cont
  have hmp_of : MeasurePreserving (@WithLp.ofLp 2 SpaceTime) :=
    WithLp.volume_preserving_ofLp _ _
  have hmp_to : MeasurePreserving (@WithLp.toLp 2 SpaceTime) :=
    WithLp.volume_preserving_toLp _ _
  let G₁Plus : SpaceTimeL2 → STA := fun p ↦ splitPlus (g₁ (WithLp.ofLp p))
  let G₁Minus : SpaceTimeL2 → STA := fun p ↦ splitMinus (g₁ (WithLp.ofLp p))
  let G₂Plus : SpaceTimeL2 → STA := fun p ↦ splitPlus (g₂ (WithLp.ofLp p))
  let G₂Minus : SpaceTimeL2 → STA := fun p ↦ splitMinus (g₂ (WithLp.ofLp p))
  have hG₁Plus_int : Integrable G₁Plus :=
    hmp_of.integrable_comp_of_integrable (splitPlusCLM.integrable_comp hg₁_int)
  have hG₁Minus_int : Integrable G₁Minus :=
    hmp_of.integrable_comp_of_integrable (splitMinusCLM.integrable_comp hg₁_int)
  have hG₂Plus_int : Integrable G₂Plus :=
    hmp_of.integrable_comp_of_integrable (splitPlusCLM.integrable_comp hg₂_int)
  have hG₂Minus_int : Integrable G₂Minus :=
    hmp_of.integrable_comp_of_integrable (splitMinusCLM.integrable_comp hg₂_int)
  have hG₁Plus₂ : MemLp G₁Plus 2 :=
    (splitPlusCLM.comp_memLp' hg₁₂).comp_measurePreserving hmp_of
  have hG₁Minus₂ : MemLp G₁Minus 2 :=
    (splitMinusCLM.comp_memLp' hg₁₂).comp_measurePreserving hmp_of
  have hG₂Plus₂ : MemLp G₂Plus 2 :=
    (splitPlusCLM.comp_memLp' hg₂₂).comp_measurePreserving hmp_of
  have hG₂Minus₂ : MemLp G₂Minus 2 :=
    (splitMinusCLM.comp_memLp' hg₂₂).comp_measurePreserving hmp_of
  obtain ⟨h𝓕₁Plus₂, h𝓕₂Plus₂, hparsevalPlus⟩ :=
    fourier_staInner_parseval hG₁Plus_int hG₁Plus₂ hG₂Plus_int hG₂Plus₂
  obtain ⟨h𝓕₁Minus₂, h𝓕₂Minus₂, hparsevalMinus⟩ :=
    fourier_staInner_parseval hG₁Minus_int hG₁Minus₂ hG₂Minus_int hG₂Minus₂
  let c₁ : ℝ := 1 / (2 * Real.pi)
  let c₂ : ℝ := -(1 / (2 * Real.pi))
  have hc₁ : c₁ ≠ 0 := by positivity
  have hc₂ : c₂ ≠ 0 := by
    have : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
    linarith
  have hsft_inner_split : ∀ u : SpaceTime,
      staInner (sft g₁ u) (sft g₂ u) =
        staInner (𝓕 G₁Plus (WithLp.toLp 2 (c₁ • u.1, c₂ • u.2)))
          (𝓕 G₂Plus (WithLp.toLp 2 (c₁ • u.1, c₂ • u.2))) +
        staInner (𝓕 G₁Minus (WithLp.toLp 2 (c₁ • u.1, c₁ • u.2)))
          (𝓕 G₂Minus (WithLp.toLp 2 (c₁ • u.1, c₁ • u.2))) := by
    intro u
    let ξPlus : SpaceTimeL2 := WithLp.toLp 2 (c₁ • u.1, c₂ • u.2)
    let ξMinus : SpaceTimeL2 := WithLp.toLp 2 (c₁ • u.1, c₁ • u.2)
    have hs₁ : sft g₁ u = 𝓕 G₁Plus ξPlus + 𝓕 G₁Minus ξMinus := by
      rw [sft_eq_fourier_split hg₁_int u]
      congr 1
      · refine congrArg (𝓕 G₁Plus) (congrArg (WithLp.toLp 2) ?_)
        apply Prod.ext <;> simp [c₁, c₂, smul_eq_mul, div_eq_inv_mul, mul_comm]
      · refine congrArg (𝓕 G₁Minus) (congrArg (WithLp.toLp 2) ?_)
        apply Prod.ext <;> simp [c₁, smul_eq_mul, div_eq_inv_mul, mul_comm]
    have hs₂ : sft g₂ u = 𝓕 G₂Plus ξPlus + 𝓕 G₂Minus ξMinus := by
      rw [sft_eq_fourier_split hg₂_int u]
      congr 1
      · refine congrArg (𝓕 G₂Plus) (congrArg (WithLp.toLp 2) ?_)
        apply Prod.ext <;> simp [c₁, c₂, smul_eq_mul, div_eq_inv_mul, mul_comm]
      · refine congrArg (𝓕 G₂Minus) (congrArg (WithLp.toLp 2) ?_)
        apply Prod.ext <;> simp [c₁, smul_eq_mul, div_eq_inv_mul, mul_comm]
    have horth12 : staInner (𝓕 G₁Plus ξPlus) (𝓕 G₂Minus ξMinus) = 0 := by
      rw [← splitPlus_fourier_splitPlus (fun p ↦ g₁ (WithLp.ofLp p)) ξPlus,
        ← splitMinus_fourier_splitMinus (fun p ↦ g₂ (WithLp.ofLp p)) ξMinus]
      exact staInner_splitPlus_splitMinus _ _
    have horth21 : staInner (𝓕 G₁Minus ξMinus) (𝓕 G₂Plus ξPlus) = 0 := by
      rw [← splitMinus_fourier_splitMinus (fun p ↦ g₁ (WithLp.ofLp p)) ξMinus,
        ← splitPlus_fourier_splitPlus (fun p ↦ g₂ (WithLp.ofLp p)) ξPlus]
      exact staInner_splitMinus_splitPlus _ _
    rw [hs₁, hs₂, ← inner_eq_staInner, inner_add_left, inner_add_right, inner_add_right,
      inner_eq_staInner, inner_eq_staInner, inner_eq_staInner, inner_eq_staInner,
      horth12, horth21]
    ring
  have hbasePlus_int : Integrable (fun u : SpaceTime ↦
      staInner (𝓕 G₁Plus (WithLp.toLp 2 u)) (𝓕 G₂Plus (WithLp.toLp 2 u))) :=
    integrable_staInner_of_memLp
      (h𝓕₁Plus₂.comp_measurePreserving hmp_to) (h𝓕₂Plus₂.comp_measurePreserving hmp_to)
  have hbaseMinus_int : Integrable (fun u : SpaceTime ↦
      staInner (𝓕 G₁Minus (WithLp.toLp 2 u)) (𝓕 G₂Minus (WithLp.toLp 2 u))) :=
    integrable_staInner_of_memLp
      (h𝓕₁Minus₂.comp_measurePreserving hmp_to) (h𝓕₂Minus₂.comp_measurePreserving hmp_to)
  have htermPlus_int : Integrable (fun u : SpaceTime ↦
      staInner (𝓕 G₁Plus (WithLp.toLp 2 (c₁ • u.1, c₂ • u.2)))
        (𝓕 G₂Plus (WithLp.toLp 2 (c₁ • u.1, c₂ • u.2)))) :=
    (integrable_comp_prod_smul_iff
      (fun u : SpaceTime ↦ staInner (𝓕 G₁Plus (WithLp.toLp 2 u)) (𝓕 G₂Plus (WithLp.toLp 2 u)))
      hc₁ hc₂).mpr hbasePlus_int
  have htermMinus_int : Integrable (fun u : SpaceTime ↦
      staInner (𝓕 G₁Minus (WithLp.toLp 2 (c₁ • u.1, c₁ • u.2)))
        (𝓕 G₂Minus (WithLp.toLp 2 (c₁ • u.1, c₁ • u.2)))) :=
    (integrable_comp_prod_smul_iff
      (fun u : SpaceTime ↦ staInner (𝓕 G₁Minus (WithLp.toLp 2 u)) (𝓕 G₂Minus (WithLp.toLp 2 u)))
      hc₁ hc₁).mpr hbaseMinus_int
  have hcoeffPlus : |c₁⁻¹| * |(c₂ ^ (3 : ℕ))⁻¹| = (2 * Real.pi) ^ (4 : ℕ) := by
    have hc₁_pos : 0 < c₁ := by positivity
    have hc₂_abs : |c₂| = c₁ := by simp [c₁, c₂]
    rw [abs_inv, abs_inv, abs_pow, abs_of_pos hc₁_pos, hc₂_abs]
    simp only [c₁, one_div, inv_inv]
    field_simp [Real.pi_ne_zero]
  have hcoeffMinus : |c₁⁻¹| * |(c₁ ^ (3 : ℕ))⁻¹| = (2 * Real.pi) ^ (4 : ℕ) := by
    have hc₁_pos : 0 < c₁ := by positivity
    rw [abs_inv, abs_inv, abs_pow, abs_of_pos hc₁_pos]
    simp only [c₁, one_div, inv_inv]
    field_simp [Real.pi_ne_zero]
  have hsft_parseval : ∫ u : SpaceTime, staInner (sft g₁ u) (sft g₂ u) =
      (2 * Real.pi) ^ (4 : ℕ) * ∫ x : SpaceTime, staInner (f₁ x) (f₂ x) := by
    simp_rw [hsft_inner_split]
    rw [integral_add htermPlus_int htermMinus_int]
    have hchgPlus := integral_comp_prod_smul
      (fun u : SpaceTime ↦ staInner (𝓕 G₁Plus (WithLp.toLp 2 u)) (𝓕 G₂Plus (WithLp.toLp 2 u)))
      hc₁ hc₂
    have hchgMinus := integral_comp_prod_smul
      (fun u : SpaceTime ↦ staInner (𝓕 G₁Minus (WithLp.toLp 2 u)) (𝓕 G₂Minus (WithLp.toLp 2 u)))
      hc₁ hc₁
    rw [hchgPlus, hchgMinus, hcoeffPlus, hcoeffMinus,
      integral_comp_toLp (fun p : SpaceTimeL2 ↦ staInner (𝓕 G₁Plus p) (𝓕 G₂Plus p)),
      integral_comp_toLp (fun p : SpaceTimeL2 ↦ staInner (𝓕 G₁Minus p) (𝓕 G₂Minus p)),
      hparsevalPlus, hparsevalMinus,
      ← integral_comp_toLp (fun p : SpaceTimeL2 ↦ staInner (G₁Plus p) (G₂Plus p)),
      ← integral_comp_toLp (fun p : SpaceTimeL2 ↦ staInner (G₁Minus p) (G₂Minus p)),
      smul_eq_mul, smul_eq_mul, ← mul_add]
    have hG₁Plus_int' : Integrable
        (fun x : SpaceTime ↦ staInner (splitPlus (g₁ x)) (splitPlus (g₂ x))) :=
      integrable_staInner_of_memLp (splitPlusCLM.comp_memLp' hg₁₂) (splitPlusCLM.comp_memLp' hg₂₂)
    have hG₁Minus_int' : Integrable
        (fun x : SpaceTime ↦ staInner (splitMinus (g₁ x)) (splitMinus (g₂ x))) :=
      integrable_staInner_of_memLp
        (splitMinusCLM.comp_memLp' hg₁₂) (splitMinusCLM.comp_memLp' hg₂₂)
    dsimp only [G₁Plus, G₂Plus, G₁Minus, G₂Minus]
    rw [← integral_add hG₁Plus_int' hG₁Minus_int']
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [g₁, g₂]
    rw [← staInner_eq_splitPlus_add_splitMinus, staInner_mul_expI3_right]
  have hlcst_rew : (fun w : SpaceTime ↦ staInner (lcst A f₁ w) (lcst A f₂ w)) =
      fun w : SpaceTime ↦ ((lcstScale (A 0 1)) ^ (2 : ℕ)) *
        staInner (sft g₁ ((1 : ℝ) • w.1, (1 / A 0 1) • w.2))
          (sft g₂ ((1 : ℝ) • w.1, (1 / A 0 1) • w.2)) := by
    funext w
    rw [lcst_eq_sft_chirp hb f₁ w, lcst_eq_sft_chirp hb f₂ w, ← inner_eq_staInner,
      real_inner_smul_left, real_inner_smul_right, inner_eq_staInner, staInner_mul_expI3_right,
      one_smul]
    dsimp only [g₁, g₂, θ]
    ring
  rw [hlcst_rew, integral_const_mul]
  have hchg := integral_comp_prod_smul
    (fun u : SpaceTime ↦ staInner (sft g₁ u) (sft g₂ u)) one_ne_zero (one_div_ne_zero hb)
  rw [hchg, smul_eq_mul, ← mul_assoc, hsft_parseval, ← mul_assoc]
  congr 1
  have hpos : 0 < 2 * Real.pi * |A 0 1| := mul_pos Real.two_pi_pos (abs_pos.mpr hb)
  have hscale_sq : (lcstScale (A 0 1)) ^ (2 : ℕ) = ((2 * Real.pi * |A 0 1|) ^ (3 : ℕ))⁻¹ := by
    rw [lcstScale_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]
    have hexp : -(3 / 2 : ℝ) * (2 : ℕ) = -((3 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hpos.le, Real.rpow_natCast]
  simp only [hscale_sq, one_div, inv_one, abs_one, one_mul, inv_pow, inv_inv, abs_pow]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have habs_ne : |A 0 1| ≠ 0 := abs_ne_zero.mpr hb
  field_simp [hpi_ne, habs_ne]

private theorem stronglyMeasurable_lcst_b_eq_zero (A : SL(2, ℝ))
    {g : SpaceTime → STA} (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun w : SpaceTime ↦ (|A 1 1| ^ (3 / 2 : ℝ)) •
      ∫ t : ℝ, expEt (-w.1 * t) * g (t, A 1 1 • w.2) *
        expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2)) := by
  let Φ : SpaceTime × ℝ → STA := fun p ↦
    expEt (-p.1.1 * p.2) * g (p.2, A 1 1 • p.1.2) * expI3 (A 1 0 * A 1 1 / 2 * ‖p.1.2‖ ^ 2)
  have h1 : StronglyMeasurable (fun p : SpaceTime × ℝ ↦ expEt (-p.1.1 * p.2)) := by
    have hc : Continuous (fun p : SpaceTime × ℝ ↦ expEt (-p.1.1 * p.2)) := by
      simp only [expEt_def]; fun_prop
    exact hc.stronglyMeasurable
  have h2 : StronglyMeasurable (fun p : SpaceTime × ℝ ↦ g (p.2, A 1 1 • p.1.2)) := by
    have hm : Measurable (fun p : SpaceTime × ℝ ↦ (p.2, A 1 1 • p.1.2)) :=
      measurable_snd.prodMk
        ((measurable_const_smul (A 1 1)).comp (measurable_snd.comp measurable_fst))
    exact hg.comp_measurable hm
  have h3 : StronglyMeasurable
      (fun p : SpaceTime × ℝ ↦ expI3 (A 1 0 * A 1 1 / 2 * ‖p.1.2‖ ^ 2)) := by
    have hc : Continuous (fun p : SpaceTime × ℝ ↦ expI3 (A 1 0 * A 1 1 / 2 * ‖p.1.2‖ ^ 2)) := by
      simp only [expI3_def]; fun_prop
    exact hc.stronglyMeasurable
  have h12 : StronglyMeasurable
      (fun p : SpaceTime × ℝ ↦ expEt (-p.1.1 * p.2) * g (p.2, A 1 1 • p.1.2)) :=
    continuous_mul.comp_stronglyMeasurable (h1.prodMk h2)
  have hΦ : StronglyMeasurable Φ :=
    continuous_mul.comp_stronglyMeasurable (h12.prodMk h3)
  exact hΦ.integral_prod_right.const_smul (|A 1 1| ^ (3 / 2 : ℝ))

private theorem lcst_plancherel_of_b_eq_zero {A : SL(2, ℝ)} (hb : A 0 1 = 0)
    {f₁ f₂ : SpaceTime → STA} (hf₁ : Integrable f₁) (hf₁₂ : MemLp f₁ 2)
    (hf₂ : Integrable f₂) (hf₂₂ : MemLp f₂ 2) :
    ∫ w : SpaceTime, staInner (lcst A f₁ w) (lcst A f₂ w) =
      2 * Real.pi * ∫ x : SpaceTime, staInner (f₁ x) (f₂ x) := by
  let _ : InnerProductSpace ℂ STA := instInnerProductSpaceComplexSTA
  let _ : CompleteSpace STA := FiniteDimensional.completeSpace ℝ STA
  have hd : A 1 1 ≠ 0 := by
    have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one A
    intro h
    simp [hb, h] at hdet
  have hbf_real : ∀ (φ : ℝ → STA) (wₜ : ℝ),
      bochnerFourier φ wₜ =
        ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) • ∫ t : ℝ, expEt (-wₜ * t) * φ t := by
    intro φ wₜ
    rw [bochnerFourier_def, Module.finrank_self, Nat.cast_one, complexToReal_eq_staNormedSpace]
    have hexp : (-1 : ℝ) / 2 = -(1 / 2 : ℝ) := by ring
    have hint_eq : (∫ x : ℝ, Complex.exp (-↑⟪x, wₜ⟫ * Complex.I) • φ x) =
        ∫ t : ℝ, expEt (-wₜ * t) * φ t := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [expEt_mul_eq_cexp_smul]
      congr 1
      congr 1
      simp only [RCLike.inner_apply, conj_trivial]
      push_cast
      ring
    rw [hexp, hint_eq]
  have hslice_eq : ∀ {f : SpaceTime → STA} (w : SpaceTime),
      Integrable (fun t : ℝ ↦ f (t, A 1 1 • w.2)) →
      lcst A f w = (|A 1 1| ^ (3 / 2 : ℝ) * Real.sqrt (2 * Real.pi)) •
        (bochnerFourier (fun t : ℝ ↦ f (t, A 1 1 • w.2)) w.1 *
          expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2)) := by
    intro f w hslice
    rw [lcst_apply_of_b_eq_zero hb, hbf_real]
    have hexp_int : Integrable (fun t : ℝ ↦ expEt (-w.1 * t) * f (t, A 1 1 • w.2)) := by
      refine Integrable.mono' hslice.norm ?_ (.of_forall fun t ↦ ?_)
      · have hc : Continuous (fun t : ℝ ↦ expEt (-w.1 * t)) := by
          simp only [expEt_def]; fun_prop
        exact hc.aestronglyMeasurable.mul hslice.aestronglyMeasurable
      · rw [norm_eq_staNorm, norm_eq_staNorm]
        have hnorm := staNorm_expEt_mul_mul_expI3 (-w.1 * t) 0 (f (t, A 1 1 • w.2))
        simp only [expI3_zero, mul_one] at hnorm
        exact le_of_eq hnorm
    have hcomm :=
      (mulRightSTA (expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2))).integral_comp_comm hexp_int
    simp only [mulRightSTA, LinearMap.coe_toContinuousLinearMap',
      LinearMap.mulRight_apply] at hcomm
    rw [hcomm, smul_mul_assoc, smul_smul]
    congr 1
    have hsqrt : Real.sqrt (2 * Real.pi) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.two_pi_pos]
      norm_num
    rw [mul_assoc, hsqrt, mul_one]
  have hf₁s : Integrable (fun x : SpaceTime ↦ f₁ (x.1, A 1 1 • x.2)) := by
    simpa only [one_smul] using (integrable_comp_prod_smul_iff f₁ one_ne_zero hd).mpr hf₁
  have hf₂s : Integrable (fun x : SpaceTime ↦ f₂ (x.1, A 1 1 • x.2)) := by
    simpa only [one_smul] using (integrable_comp_prod_smul_iff f₂ one_ne_zero hd).mpr hf₂
  have hf₁n : Integrable (fun x : SpaceTime ↦ ‖f₁ (x.1, A 1 1 • x.2)‖ ^ 2) := by
    simpa only [one_smul] using
      (integrable_comp_prod_smul_iff (fun x ↦ ‖f₁ x‖ ^ 2) one_ne_zero hd).mpr
        ((memLp_two_iff_integrable_sq_norm hf₁.aestronglyMeasurable).mp hf₁₂)
  have hf₂n : Integrable (fun x : SpaceTime ↦ ‖f₂ (x.1, A 1 1 • x.2)‖ ^ 2) := by
    simpa only [one_smul] using
      (integrable_comp_prod_smul_iff (fun x ↦ ‖f₂ x‖ ^ 2) one_ne_zero hd).mpr
        ((memLp_two_iff_integrable_sq_norm hf₂.aestronglyMeasurable).mp hf₂₂)
  let g₁ := hf₁.aestronglyMeasurable.mk f₁
  let g₂ := hf₂.aestronglyMeasurable.mk f₂
  have hae₁ : ∀ᵐ x : SpaceTime, f₁ (x.1, A 1 1 • x.2) = g₁ (x.1, A 1 1 • x.2) := by
    simpa only [one_smul] using
      ae_comp_prod_smul one_ne_zero hd hf₁.aestronglyMeasurable.ae_eq_mk
  have hae₂ : ∀ᵐ x : SpaceTime, f₂ (x.1, A 1 1 • x.2) = g₂ (x.1, A 1 1 • x.2) := by
    simpa only [one_smul] using
      ae_comp_prod_smul one_ne_zero hd hf₂.aestronglyMeasurable.ae_eq_mk
  have hae₁_slice : ∀ᵐ w₂ : EuclideanSpace ℝ (Fin 3),
      ∀ᵐ t : ℝ, f₁ (t, A 1 1 • w₂) = g₁ (t, A 1 1 • w₂) := by
    have hae₁' : ∀ᵐ x ∂((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 3)))),
        f₁ (x.1, A 1 1 • x.2) = g₁ (x.1, A 1 1 • x.2) := by
      simpa only [← Measure.volume_eq_prod] using hae₁
    have hsw : ∀ᵐ q : EuclideanSpace ℝ (Fin 3) × ℝ,
        f₁ (q.2, A 1 1 • q.1) = g₁ (q.2, A 1 1 • q.1) := by
      rw [Measure.volume_eq_prod]
      exact (Measure.measurePreserving_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
        (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hae₁'
    rw [Measure.volume_eq_prod] at hsw
    exact Measure.ae_ae_of_ae_prod hsw
  have hae₂_slice : ∀ᵐ w₂ : EuclideanSpace ℝ (Fin 3),
      ∀ᵐ t : ℝ, f₂ (t, A 1 1 • w₂) = g₂ (t, A 1 1 • w₂) := by
    have hae₂' : ∀ᵐ x ∂((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 3)))),
        f₂ (x.1, A 1 1 • x.2) = g₂ (x.1, A 1 1 • x.2) := by
      simpa only [← Measure.volume_eq_prod] using hae₂
    have hsw : ∀ᵐ q : EuclideanSpace ℝ (Fin 3) × ℝ,
        f₂ (q.2, A 1 1 • q.1) = g₂ (q.2, A 1 1 • q.1) := by
      rw [Measure.volume_eq_prod]
      exact (Measure.measurePreserving_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
        (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hae₂'
    rw [Measure.volume_eq_prod] at hsw
    exact Measure.ae_ae_of_ae_prod hsw
  have hgood_w₂ : ∀ᵐ w₂ : EuclideanSpace ℝ (Fin 3),
      Integrable (fun t : ℝ ↦ f₁ (t, A 1 1 • w₂)) ∧
      Integrable (fun t : ℝ ↦ f₂ (t, A 1 1 • w₂)) ∧
      MemLp (fun t : ℝ ↦ f₁ (t, A 1 1 • w₂)) 2 ∧
      MemLp (fun t : ℝ ↦ f₂ (t, A 1 1 • w₂)) 2 := by
    have hs₁ := hf₁s.prod_left_ae
    have hs₂ := hf₂s.prod_left_ae
    have hn₁ := hf₁n.prod_left_ae
    have hn₂ := hf₂n.prod_left_ae
    filter_upwards [hs₁, hs₂, hn₁, hn₂] with w₂ h₁ h₂ h1n h2n
    refine ⟨h₁, h₂, (memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable).mpr h1n,
      (memLp_two_iff_integrable_sq_norm h₂.aestronglyMeasurable).mpr h2n⟩
  let lcstMk : (SpaceTime → STA) → SpaceTime → STA := fun g w ↦
    (|A 1 1| ^ (3 / 2 : ℝ)) • ∫ t : ℝ, expEt (-w.1 * t) * g (t, A 1 1 • w.2) *
      expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2)
  have hasm_mk :
      AEStronglyMeasurable (fun w : SpaceTime ↦ staInner (lcstMk g₁ w) (lcstMk g₂ w)) :=
    (continuous_staInner.comp_stronglyMeasurable
      ((stronglyMeasurable_lcst_b_eq_zero A hf₁.aestronglyMeasurable.stronglyMeasurable_mk).prodMk
        (stronglyMeasurable_lcst_b_eq_zero A
          hf₂.aestronglyMeasurable.stronglyMeasurable_mk))).aestronglyMeasurable
  have hasm_inner :
      AEStronglyMeasurable (fun w : SpaceTime ↦ staInner (lcst A f₁ w) (lcst A f₂ w)) := by
    refine hasm_mk.congr ?_
    have hbad : ∀ᵐ w₂ : EuclideanSpace ℝ (Fin 3),
        (∀ᵐ t : ℝ, f₁ (t, A 1 1 • w₂) = g₁ (t, A 1 1 • w₂)) ∧
        (∀ᵐ t : ℝ, f₂ (t, A 1 1 • w₂) = g₂ (t, A 1 1 • w₂)) :=
      hae₁_slice.and hae₂_slice
    have hprod_eq : ∀ᵐ w : SpaceTime,
        staInner (lcstMk g₁ w) (lcstMk g₂ w) = staInner (lcst A f₁ w) (lcst A f₂ w) := by
      rw [ae_iff] at hbad ⊢
      obtain ⟨S, hsub, _, hS_zero⟩ := exists_measurable_superset_of_null hbad
      refine measure_mono_null (t := Set.univ ×ˢ S) (fun w hw ↦ ?_) ?_
      · refine ⟨Set.mem_univ _, hsub ?_⟩
        intro ⟨h1, h2⟩
        apply hw
        dsimp only [lcstMk]
        rw [lcst_apply_of_b_eq_zero hb, lcst_apply_of_b_eq_zero hb]
        have hi₁ : ∫ t : ℝ, expEt (-w.1 * t) * g₁ (t, A 1 1 • w.2) *
              expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2) =
            ∫ t : ℝ, expEt (-w.1 * t) * f₁ (t, A 1 1 • w.2) *
              expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2) :=
          integral_congr_ae (h1.mono fun t ht ↦ by simp only [ht])
        have hi₂ : ∫ t : ℝ, expEt (-w.1 * t) * g₂ (t, A 1 1 • w.2) *
              expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2) =
            ∫ t : ℝ, expEt (-w.1 * t) * f₂ (t, A 1 1 • w.2) *
              expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2) :=
          integral_congr_ae (h2.mono fun t ht ↦ by simp only [ht])
        rw [hi₁, hi₂]
      · rw [Measure.volume_eq_prod, Measure.prod_prod, hS_zero, mul_zero]
    exact hprod_eq
  let c : ℝ := |A 1 1| ^ (3 / 2 : ℝ) * Real.sqrt (2 * Real.pi)
  have hc_sq : c * c = |A 1 1| ^ (3 : ℕ) * (2 * Real.pi) := by
    dsimp only [c]
    have hpow : (|A 1 1| ^ (3 / 2 : ℝ)) * (|A 1 1| ^ (3 / 2 : ℝ)) = |A 1 1| ^ (3 : ℕ) := by
      rw [← Real.rpow_add (abs_pos.mpr hd)]
      norm_num
    calc (|A 1 1| ^ (3 / 2 : ℝ) * Real.sqrt (2 * Real.pi)) *
          (|A 1 1| ^ (3 / 2 : ℝ) * Real.sqrt (2 * Real.pi))
        = (|A 1 1| ^ (3 / 2 : ℝ) * |A 1 1| ^ (3 / 2 : ℝ)) *
            (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) := by ring
      _ = |A 1 1| ^ (3 : ℕ) * (2 * Real.pi) := by
            rw [hpow, Real.mul_self_sqrt Real.two_pi_pos.le]
  have hae_line_eq : ∀ᵐ w₂ : EuclideanSpace ℝ (Fin 3),
      ∀ wₜ : ℝ, staInner (lcst A f₁ (wₜ, w₂)) (lcst A f₂ (wₜ, w₂)) =
        (c * c) * staInner (bochnerFourier (fun t : ℝ ↦ f₁ (t, A 1 1 • w₂)) wₜ)
          (bochnerFourier (fun t : ℝ ↦ f₂ (t, A 1 1 • w₂)) wₜ) := by
    filter_upwards [hgood_w₂] with w₂ ⟨h₁, h₂, _, _⟩ wₜ
    rw [hslice_eq (wₜ, w₂) h₁, hslice_eq (wₜ, w₂) h₂]
    change staInner (c • (bochnerFourier (fun t ↦ f₁ (t, A 1 1 • w₂)) wₜ *
          expI3 (A 1 0 * A 1 1 / 2 * ‖w₂‖ ^ 2)))
        (c • (bochnerFourier (fun t ↦ f₂ (t, A 1 1 • w₂)) wₜ *
          expI3 (A 1 0 * A 1 1 / 2 * ‖w₂‖ ^ 2))) = _
    rw [← smul_distrib_eq_smul, ← smul_distrib_eq_smul, ← inner_eq_staInner,
      real_inner_smul_left, real_inner_smul_right, inner_eq_staInner, staInner_mul_expI3_right]
    ring
  have hint_prod : Integrable (fun w : SpaceTime ↦ staInner (lcst A f₁ w) (lcst A f₂ w)) := by
    rw [Measure.volume_eq_prod, integrable_prod_iff' hasm_inner]
    refine ⟨?_, ?_⟩
    · filter_upwards [hgood_w₂, hae_line_eq] with w₂ ⟨h₁, h₂, h1m, h2m⟩ hline
      have hbf_int : Integrable (fun wₜ : ℝ ↦
          staInner (bochnerFourier (fun t ↦ f₁ (t, A 1 1 • w₂)) wₜ)
            (bochnerFourier (fun t ↦ f₂ (t, A 1 1 • w₂)) wₜ)) :=
        integrable_staInner_of_memLp (h₁.memLp_bochnerFourier_two h1m)
          (h₂.memLp_bochnerFourier_two h2m)
      refine (hbf_int.const_mul (c * c)).congr (.of_forall fun wₜ ↦ ?_)
      exact (hline wₜ).symm
    · have hdom_norm : ∀ᵐ w₂ : EuclideanSpace ℝ (Fin 3),
          ∫ wₜ : ℝ, ‖staInner (lcst A f₁ (wₜ, w₂)) (lcst A f₂ (wₜ, w₂))‖ ≤
            ((c * c) / 2) * ((∫ t : ℝ, ‖f₁ (t, A 1 1 • w₂)‖ ^ 2) +
              (∫ t : ℝ, ‖f₂ (t, A 1 1 • w₂)‖ ^ 2)) := by
        filter_upwards [hgood_w₂, hae_line_eq] with w₂ ⟨h₁, h₂, h1m, h2m⟩ hline
        let φ₁ := fun t : ℝ ↦ f₁ (t, A 1 1 • w₂)
        let φ₂ := fun t : ℝ ↦ f₂ (t, A 1 1 • w₂)
        have hB₁_int : Integrable (fun wₜ : ℝ ↦ ‖bochnerFourier φ₁ wₜ‖ ^ 2) :=
          (memLp_two_iff_integrable_sq_norm
            (h₁.memLp_bochnerFourier_two h1m).aestronglyMeasurable).mp
            (h₁.memLp_bochnerFourier_two h1m)
        have hB₂_int : Integrable (fun wₜ : ℝ ↦ ‖bochnerFourier φ₂ wₜ‖ ^ 2) :=
          (memLp_two_iff_integrable_sq_norm
            (h₂.memLp_bochnerFourier_two h2m).aestronglyMeasurable).mp
            (h₂.memLp_bochnerFourier_two h2m)
        have hle_pt : ∀ wₜ : ℝ, ‖staInner (lcst A f₁ (wₜ, w₂)) (lcst A f₂ (wₜ, w₂))‖ ≤
            ((c * c) / 2) * (‖bochnerFourier φ₁ wₜ‖ ^ 2 + ‖bochnerFourier φ₂ wₜ‖ ^ 2) := by
          intro wₜ
          rw [hline wₜ, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_self_nonneg c)]
          have hcs : |staInner (bochnerFourier φ₁ wₜ) (bochnerFourier φ₂ wₜ)| ≤
              ‖bochnerFourier φ₁ wₜ‖ * ‖bochnerFourier φ₂ wₜ‖ := by
            rw [← inner_eq_staInner]
            exact abs_real_inner_le_norm _ _
          have ham : ‖bochnerFourier φ₁ wₜ‖ * ‖bochnerFourier φ₂ wₜ‖ ≤
              (‖bochnerFourier φ₁ wₜ‖ ^ 2 + ‖bochnerFourier φ₂ wₜ‖ ^ 2) / 2 := by
            nlinarith [sq_nonneg (‖bochnerFourier φ₁ wₜ‖ - ‖bochnerFourier φ₂ wₜ‖)]
          calc (c * c) * |staInner (bochnerFourier φ₁ wₜ) (bochnerFourier φ₂ wₜ)|
              ≤ (c * c) * ((‖bochnerFourier φ₁ wₜ‖ ^ 2 + ‖bochnerFourier φ₂ wₜ‖ ^ 2) / 2) :=
                mul_le_mul_of_nonneg_left (hcs.trans ham) (mul_self_nonneg c)
            _ = ((c * c) / 2) * (‖bochnerFourier φ₁ wₜ‖ ^ 2 + ‖bochnerFourier φ₂ wₜ‖ ^ 2) := by
                ring
        have hbf_int : Integrable (fun wₜ : ℝ ↦
            staInner (bochnerFourier φ₁ wₜ) (bochnerFourier φ₂ wₜ)) :=
          integrable_staInner_of_memLp (h₁.memLp_bochnerFourier_two h1m)
            (h₂.memLp_bochnerFourier_two h2m)
        have hint_lhs : Integrable
            (fun wₜ : ℝ ↦ ‖staInner (lcst A f₁ (wₜ, w₂)) (lcst A f₂ (wₜ, w₂))‖) :=
          ((hbf_int.const_mul (c * c)).congr (.of_forall fun wₜ ↦ (hline wₜ).symm)).norm
        have hint_rhs : Integrable (fun wₜ : ℝ ↦
            ((c * c) / 2) * (‖bochnerFourier φ₁ wₜ‖ ^ 2 + ‖bochnerFourier φ₂ wₜ‖ ^ 2)) :=
          (hB₁_int.add hB₂_int).const_mul ((c * c) / 2)
        have hm := integral_mono hint_lhs hint_rhs hle_pt
        rw [integral_const_mul, integral_add hB₁_int hB₂_int,
          h₁.integral_norm_sq_bochnerFourier_eq h1m,
          h₂.integral_norm_sq_bochnerFourier_eq h2m] at hm
        exact hm
      have hbound_int : Integrable (fun w₂ : EuclideanSpace ℝ (Fin 3) ↦
          ((c * c) / 2) * ((∫ t : ℝ, ‖f₁ (t, A 1 1 • w₂)‖ ^ 2) +
            (∫ t : ℝ, ‖f₂ (t, A 1 1 • w₂)‖ ^ 2))) :=
        ((hf₁n.integral_prod_right).add (hf₂n.integral_prod_right)).const_mul ((c * c) / 2)
      refine Integrable.mono' hbound_int ?_ ?_
      · exact (hasm_inner.norm.comp_quasiMeasurePreserving
          Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right'
      · filter_upwards [hdom_norm] with w₂ hw₂
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact hw₂
  have hae_eval : ∀ᵐ w₂ : EuclideanSpace ℝ (Fin 3),
      (∫ wₜ : ℝ, staInner (lcst A f₁ (wₜ, w₂)) (lcst A f₂ (wₜ, w₂))) =
        (c * c) * ∫ t : ℝ, staInner (f₁ (t, A 1 1 • w₂)) (f₂ (t, A 1 1 • w₂)) := by
    filter_upwards [hgood_w₂, hae_line_eq] with w₂ ⟨h₁, h₂, h1m, h2m⟩ hline
    have heq : (fun wₜ : ℝ ↦ staInner (lcst A f₁ (wₜ, w₂)) (lcst A f₂ (wₜ, w₂))) =
        fun wₜ ↦ (c * c) * staInner (bochnerFourier (fun t ↦ f₁ (t, A 1 1 • w₂)) wₜ)
          (bochnerFourier (fun t ↦ f₂ (t, A 1 1 • w₂)) wₜ) := funext hline
    rw [heq, integral_const_mul, staInner_bochnerFourier_eq h₁ h1m h₂ h2m]
  have hs_inner : Integrable (fun x : SpaceTime ↦ staInner (f₁ (x.1, A 1 1 • x.2))
      (f₂ (x.1, A 1 1 • x.2))) := by
    refine ((hf₁n.add hf₂n).const_mul (1 / 2 : ℝ)).mono' ?_ (.of_forall fun x ↦ ?_)
    · exact continuous_staInner.comp_aestronglyMeasurable
        (hf₁s.aestronglyMeasurable.prodMk hf₂s.aestronglyMeasurable)
    · rw [Real.norm_eq_abs, ← inner_eq_staInner]
      have hcs : |@inner ℝ STA _ (f₁ (x.1, A 1 1 • x.2)) (f₂ (x.1, A 1 1 • x.2))| ≤
          ‖f₁ (x.1, A 1 1 • x.2)‖ * ‖f₂ (x.1, A 1 1 • x.2)‖ := abs_real_inner_le_norm _ _
      have ham : ‖f₁ (x.1, A 1 1 • x.2)‖ * ‖f₂ (x.1, A 1 1 • x.2)‖ ≤
          (1 / 2 : ℝ) * (‖f₁ (x.1, A 1 1 • x.2)‖ ^ 2 + ‖f₂ (x.1, A 1 1 • x.2)‖ ^ 2) := by
        nlinarith [sq_nonneg (‖f₁ (x.1, A 1 1 • x.2)‖ - ‖f₂ (x.1, A 1 1 • x.2)‖)]
      exact hcs.trans ham
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint_prod, integral_congr_ae hae_eval,
    integral_const_mul, ← integral_prod_symm _ hs_inner, ← Measure.volume_eq_prod]
  have hchg := integral_comp_prod_smul (fun x : SpaceTime ↦ staInner (f₁ x) (f₂ x)) one_ne_zero hd
  have hchg' : ∫ x : SpaceTime, staInner (f₁ (x.1, A 1 1 • x.2)) (f₂ (x.1, A 1 1 • x.2)) =
      |(A 1 1 ^ (3 : ℕ))⁻¹| * ∫ x : SpaceTime, staInner (f₁ x) (f₂ x) := by
    simpa only [one_smul, inv_one, abs_one, one_mul, smul_eq_mul] using hchg
  rw [hchg', ← mul_assoc, hc_sq]
  congr 1
  rw [abs_inv, abs_pow, mul_assoc, mul_comm (2 * Real.pi), ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 3 (abs_ne_zero.mpr hd)), one_mul]

/-! ### Public Plancherel and Parseval Theorems (`\ref{thm5}`, `\ref{thm6}`) -/

/-- Plancherel inner-product identity for the LCST across all $A \in SL(2, \mathbb{R})$
(Theorem `\ref{thm5}`, eq. `\ref{eq30}`): for
$f_1, f_2 \in L^1(\mathbb{R}^{3,1}, C\ell_{3,1}) \cap L^2(\mathbb{R}^{3,1}, C\ell_{3,1})$,
$\langle \mathcal{L}_{A}[f_1], \mathcal{L}_{A}[f_2] \rangle_{L^2} =
2\pi \langle f_1, f_2 \rangle_{L^2}$. -/
theorem lcst_plancherel (A : SL(2, ℝ)) {f₁ f₂ : SpaceTime → STA}
    (hf₁ : Integrable f₁) (hf₁₂ : MemLp f₁ 2) (hf₂ : Integrable f₂) (hf₂₂ : MemLp f₂ 2) :
    ∫ w : SpaceTime, staInner (lcst A f₁ w) (lcst A f₂ w) =
      2 * Real.pi * ∫ x : SpaceTime, staInner (f₁ x) (f₂ x) := by
  by_cases hb : A 0 1 = 0
  · exact lcst_plancherel_of_b_eq_zero hb hf₁ hf₁₂ hf₂ hf₂₂
  · exact lcst_plancherel_of_b_ne_zero hb hf₁ hf₁₂ hf₂ hf₂₂

/-- Parseval identity for the LCST across all $A \in SL(2, \mathbb{R})$
(Theorem `\ref{thm6}`, eq. `\ref{eq31}`): for
$f \in L^1(\mathbb{R}^{3,1}, C\ell_{3,1}) \cap L^2(\mathbb{R}^{3,1}, C\ell_{3,1})$,
$\|\mathcal{L}_{A}[f]\|_{L^2}^2 = 2\pi \|f\|_{L^2}^2$. -/
theorem lcst_parseval (A : SL(2, ℝ)) {f : SpaceTime → STA}
    (hf : Integrable f) (hf₂ : MemLp f 2) :
    ∫ w : SpaceTime, staNorm (lcst A f w) ^ 2 =
      2 * Real.pi * ∫ x : SpaceTime, staNorm (f x) ^ 2 := by
  have h := lcst_plancherel A hf hf₂ hf hf₂
  simpa only [staNorm_sq, staNormSq_def] using h

/-- Unsquared $L^2$-norm Parseval identity for the LCST across all $A \in SL(2, \mathbb{R})$
(Theorem `\ref{thm6}`, eq. `\ref{eq31}`):
$\|\mathcal{L}_{A}[f]\|_2 = \sqrt{2\pi}\|f\|_2$. -/
theorem lcst_parseval_sqrt (A : SL(2, ℝ)) {f : SpaceTime → STA}
    (hf : Integrable f) (hf₂ : MemLp f 2) :
    Real.sqrt (∫ w : SpaceTime, staNorm (lcst A f w) ^ 2) =
      Real.sqrt (2 * Real.pi) * Real.sqrt (∫ x : SpaceTime, staNorm (f x) ^ 2) := by
  rw [lcst_parseval A hf hf₂, Real.sqrt_mul Real.two_pi_pos.le]

end Papers.arxiv_2405_10990
