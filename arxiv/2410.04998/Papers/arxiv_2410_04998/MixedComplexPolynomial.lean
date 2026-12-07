module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas DeFilippis, Shari Moskow, John C
   Schotland, "Nonlinearity helps the convergence of the inverse Born series", arXiv:2410.04998v1,
   https://arxiv.org/abs/2410.04998v1, DOI: https://doi.org/10.1088/1361-6420/ad92a1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Fintype.Sets
public import Papers.arxiv_2410_04998.GeneralPolynomial

import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Mixed Complex Polynomial Nonlinearities (`arXiv:2410.04998` §5 Remark)

This module formalizes the remark on mixed `(u, \overline{u})` complex polynomial nonlinearities
from Section 5 (`nonlninearonly.tex`, lines 265–266) of DeFilippis–Moskow–Schotland
(`arXiv:2410.04998`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Complex function spaces and integral operator**: `ComplexLInfty`, the real-bilinear complex
   integral operator `bornBilinearComplexOp` with kernel bound `kernelMu Ω k G * ‖v‖ * ‖β‖`,
   boundary restriction `boundaryRestrictComplexCLM`, and isometric complex conjugation
   `conjContinuousMapCLM`.
2. **Mixed `(u, \overline{u})` forward operators**: `MixedPolySusceptibility`,
   `mixedConjugateMask`, `monomialConjugateMask`, `mixedPolyBornBilinearOp`,
   `mixedPolyBornInteriorOp`, and `mixedPolyBornBoundaryOp`.
3. **Weighted majorant bounds and same-constants case**: proves
   `norm_mixedPolyBornBoundaryOp_le_weightedPolySeq`, defines `weightedPolyNu` and
   `weightedPolyK`, proves `same_constants_of_multiplicity_le_one` (recovering the exact real
   `polyNu` and `polyK` whenever at most one monomial appears per degree), and proves general
   forward convergence and integral-equation agreement.
4. **Mixed complex Inverse Born Series**: defines `mixedPolyIbsC`, `mixedPolyIbsRadius`, and
   `mixedPolyIbsErrorRadius`, proves `mixedPoly_inverseBornSeries_summable`,
   `mixedPoly_inverseBornSeries_error_bound`, and the small-data scaling limit
   `mixedPoly_tendsto_ibsRadius_atTop`.

## Source correspondence

* `nonlninearonly.tex` (`arXiv:2410.04998`, Section 5,
  remark at lines 265–266).
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2410_04998

noncomputable section

section ComplexDomainAndOperators

variable {d : ℕ}

/-- The Banach space `L^∞(Ω; ℂ)` of essentially bounded complex-valued measurable functions on
`Ω ⊆ ℝ^d` with respect to Lebesgue measure restricted to `Ω`. -/
abbrev ComplexLInfty (Ω : Set (EuclideanSpace ℝ (Fin d))) : Type :=
  MeasureTheory.Lp ℂ ⊤ (MeasureTheory.volume.restrict Ω)

/-- An element `β : ComplexLInfty Ω` satisfies `‖β y‖ ≤ ‖β‖` almost everywhere on `Ω`. -/
theorem ae_norm_le_norm_ComplexLInfty {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (β : ComplexLInfty Ω) : ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), ‖β y‖ ≤ ‖β‖ := by
  have h := MeasureTheory.eNorm_ae_le_eLpNormEssSup
    (β : EuclideanSpace ℝ (Fin d) → ℂ) (MeasureTheory.volume.restrict Ω)
  have hnorm : ‖β‖ = (eLpNorm (β : EuclideanSpace ℝ (Fin d) → ℂ) ⊤
      (MeasureTheory.volume.restrict Ω)).toReal := Lp.norm_def β
  have hlt : eLpNorm (β : EuclideanSpace ℝ (Fin d) → ℂ) ⊤
      (MeasureTheory.volume.restrict Ω) < ⊤ := Lp.eLpNorm_lt_top β
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable β)] at hlt hnorm
  filter_upwards [h] with y hy
  have hy_toReal : ‖β y‖ ≤ (eLpNormEssSup (β : EuclideanSpace ℝ (Fin d) → ℂ)
      (MeasureTheory.volume.restrict Ω)).toReal := ENNReal.toReal_mono hlt.ne hy
  linarith

private noncomputable def extClosureC (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : C(closure Ω, ℂ)) (y : EuclideanSpace ℝ (Fin d)) : ℂ :=
  by classical exact if hy : y ∈ closure Ω then v ⟨y, hy⟩ else 0

private lemma aestronglyMeasurable_extClosureC {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (v : C(closure Ω, ℂ)) :
    AEStronglyMeasurable (extClosureC Ω v) (MeasureTheory.volume.restrict Ω) := by
  have hcont : ContinuousOn (extClosureC Ω v) (closure Ω) :=
    continuousOn_iff_continuous_domRestrict.mpr (by
      have hfun : (closure Ω).domRestrict (extClosureC Ω v) = v := by
        ext y; simp [Set.domRestrict, extClosureC, y.2]
      rw [hfun]; exact v.continuous)
  exact (hcont.aestronglyMeasurable isClosed_closure.measurableSet).mono_set subset_closure

private lemma norm_extClosureC_le {Ω : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Ω)]
    (v : C(closure Ω, ℂ)) (y : EuclideanSpace ℝ (Fin d)) : ‖extClosureC Ω v y‖ ≤ ‖v‖ := by
  classical
  by_cases hy : y ∈ closure Ω
  · simp only [extClosureC, hy, ↓reduceDIte]; exact ContinuousMap.norm_coe_le_norm v ⟨y, hy⟩
  · simp [extClosureC, hy, norm_nonneg]

private lemma integrable_kernel_mul_complex {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IntegrableOn g Ω MeasureTheory.volume) (β : ComplexLInfty Ω)
    (v : C(closure Ω, ℂ)) :
    Integrable (fun y ↦ ((g y : ℝ) : ℂ) * β y * extClosureC Ω v y)
      (MeasureTheory.volume.restrict Ω) := by
  have hprod : AEStronglyMeasurable (fun y ↦ β y * extClosureC Ω v y)
      (MeasureTheory.volume.restrict Ω) :=
    (Lp.aestronglyMeasurable β).mul (aestronglyMeasurable_extClosureC v)
  have hbound : ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω),
      ‖β y * extClosureC Ω v y‖ ≤ ‖β‖ * ‖v‖ := by
    filter_upwards [ae_norm_le_norm_ComplexLInfty β] with y hyβ
    rw [norm_mul]
    exact mul_le_mul hyβ (norm_extClosureC_le v y) (norm_nonneg _) (norm_nonneg β)
  exact ((Complex.ofRealCLM.integrable_comp hg).bdd_mul hprod hbound).congr
    (Eventually.of_forall fun y ↦ by
      change (β y * extClosureC Ω v y) * ((g y : ℝ) : ℂ) =
        ((g y : ℝ) : ℂ) * β y * extClosureC Ω v y
      ring)

private lemma norm_integral_kernel_mul_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IntegrableOn g Ω MeasureTheory.volume) (β : ComplexLInfty Ω)
    (v : C(closure Ω, ℂ)) :
    ‖∫ y in Ω, ((g y : ℝ) : ℂ) * β y * extClosureC Ω v y‖ ≤
      (‖β‖ * ‖v‖) * ∫ y in Ω, |g y| := by
  have hint := integrable_kernel_mul_complex hg β v
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hint.norm
    (hg.norm.const_mul _) ?_).trans_eq (integral_const_mul _ _))
  filter_upwards [ae_norm_le_norm_ComplexLInfty β] with y hyβ
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |g y| * ‖β y‖ * ‖extClosureC Ω v y‖
      ≤ |g y| * ‖β‖ * ‖v‖ := mul_le_mul (mul_le_mul_of_nonneg_left hyβ (abs_nonneg _))
        (norm_extClosureC_le v y) (norm_nonneg _) (by positivity)
    _ = (‖β‖ * ‖v‖) * |g y| := by ring

private lemma continuous_integral_kernel_mul_complex {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (β : ComplexLInfty Ω) (v : C(closure Ω, ℂ)) :
    Continuous (fun x : closure Ω ↦
      ∫ y in Ω, ((G x.1 y : ℝ) : ℂ) * β y * extClosureC Ω v y) := by
  rw [continuous_iff_continuousAt]; intro x₀; rw [Metric.continuousAt_iff]; intro ε hε
  have hε' : 0 < ε / (‖β‖ * ‖v‖ + 1) := div_pos hε (by positivity)
  rcases (Metric.tendsto_nhdsWithin_nhds.mp (hG.tendsto_l1 x₀.2)) _ hε' with ⟨δ, hδ, hmem⟩
  refine ⟨δ, hδ, fun x hx_dist ↦ ?_⟩
  have hdiff_eq :
      (∫ y in Ω, ((G x.1 y : ℝ) : ℂ) * β y * extClosureC Ω v y) -
          (∫ y in Ω, ((G x₀.1 y : ℝ) : ℂ) * β y * extClosureC Ω v y) =
        ∫ y in Ω, (((G x.1 y - G x₀.1 y : ℝ) : ℂ)) * β y * extClosureC Ω v y := by
    rw [← integral_sub (integrable_kernel_mul_complex (hG.integrableOn x.2) β v)
      (integrable_kernel_mul_complex (hG.integrableOn x₀.2) β v)]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by push_cast; ring)
  have h_bound := norm_integral_kernel_mul_le ((hG.integrableOn x.2).sub (hG.integrableOn x₀.2)) β v
  have hlt := hmem x.2 (by simpa [Subtype.dist_eq] using hx_dist)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hlt
  have h_nn : 0 ≤ ∫ y in Ω, |G x.1 y - G x₀.1 y| := integral_nonneg fun _ ↦ abs_nonneg _
  rw [dist_eq_norm, hdiff_eq]
  calc
    ‖∫ y in Ω, (((G x.1 y - G x₀.1 y : ℝ) : ℂ)) * β y * extClosureC Ω v y‖
        ≤ (‖β‖ * ‖v‖) * ∫ y in Ω, |G x.1 y - G x₀.1 y| := h_bound
    _ ≤ (‖β‖ * ‖v‖ + 1) * ∫ y in Ω, |G x.1 y - G x₀.1 y| :=
          mul_le_mul_of_nonneg_right (by linarith) h_nn
    _ < (‖β‖ * ‖v‖ + 1) * (ε / (‖β‖ * ‖v‖ + 1)) := mul_lt_mul_of_pos_left hlt (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

private noncomputable def bornBilinearComplexSingleLinearMap
    {Ω : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G) :
    C(closure Ω, ℂ) →ₗ[ℝ] ComplexLInfty Ω →ₗ[ℝ] C(closure Ω, ℂ) where
  toFun v :=
    { toFun := fun β ↦
        ⟨fun x ↦ -((k : ℂ) ^ 2) * ∫ y in Ω, ((G x.1 y : ℝ) : ℂ) * β y * extClosureC Ω v y,
          continuous_const.mul (continuous_integral_kernel_mul_complex hG β v)⟩
      map_add' := fun β₁ β₂ ↦ by
        ext x
        have hae : (fun y ↦ ((G x.1 y : ℝ) : ℂ) * (β₁ + β₂ : ComplexLInfty Ω) y *
            extClosureC Ω v y) =ᵐ[MeasureTheory.volume.restrict Ω] fun y ↦
              ((G x.1 y : ℝ) : ℂ) * β₁ y * extClosureC Ω v y +
              ((G x.1 y : ℝ) : ℂ) * β₂ y * extClosureC Ω v y := by
          filter_upwards [Lp.coeFn_add β₁ β₂] with y hy
          simp only [Pi.add_apply] at hy; rw [hy]; ring
        dsimp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        rw [integral_congr_ae hae, integral_add (integrable_kernel_mul_complex (hG.integrableOn x.2)
          β₁ v) (integrable_kernel_mul_complex (hG.integrableOn x.2) β₂ v), mul_add]
      map_smul' := fun r β ↦ by
        ext x
        have hae : (fun y ↦ ((G x.1 y : ℝ) : ℂ) * (r • β : ComplexLInfty Ω) y *
            extClosureC Ω v y) =ᵐ[MeasureTheory.volume.restrict Ω] fun y ↦
              r • (((G x.1 y : ℝ) : ℂ) * β y * extClosureC Ω v y) := by
          filter_upwards [Lp.coeFn_smul r β] with y hy
          simp only [Pi.smul_apply] at hy; rw [hy, Complex.real_smul, Complex.real_smul]; ring
        dsimp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply]
        rw [integral_congr_ae hae, integral_smul, Complex.real_smul, Complex.real_smul]; ring }
  map_add' v₁ v₂ := by
    ext β x
    have hae : (fun y ↦ ((G x.1 y : ℝ) : ℂ) * β y * extClosureC Ω (v₁ + v₂) y) =ᵐ[
        MeasureTheory.volume.restrict Ω] fun y ↦ ((G x.1 y : ℝ) : ℂ) * β y * extClosureC Ω v₁ y +
          ((G x.1 y : ℝ) : ℂ) * β y * extClosureC Ω v₂ y := Eventually.of_forall fun y ↦ by
      classical by_cases hy : y ∈ closure Ω <;> simp [extClosureC, hy]; ring
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, ContinuousMap.add_apply,
      LinearMap.add_apply]
    rw [integral_congr_ae hae, integral_add (integrable_kernel_mul_complex (hG.integrableOn x.2)
      β v₁) (integrable_kernel_mul_complex (hG.integrableOn x.2) β v₂), mul_add]
  map_smul' r v := by
    ext β x
    have hae : (fun y ↦ ((G x.1 y : ℝ) : ℂ) * β y * extClosureC Ω (r • v) y) =ᵐ[
        MeasureTheory.volume.restrict Ω] fun y ↦
          r • (((G x.1 y : ℝ) : ℂ) * β y * extClosureC Ω v y) :=
      Eventually.of_forall fun y ↦ by
        classical by_cases hy : y ∈ closure Ω <;>
          simp [extClosureC, hy, Complex.real_smul]; ring
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
      LinearMap.smul_apply, RingHom.id_apply]
    rw [integral_congr_ae hae, integral_smul, Complex.real_smul, Complex.real_smul]; ring

private lemma norm_bornBilinearComplexSingleLinearMap_le
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (v : C(closure Ω, ℂ)) (β : ComplexLInfty Ω) :
    ‖bornBilinearComplexSingleLinearMap k hG v β‖ ≤ kernelMu Ω k G * ‖v‖ * ‖β‖ := by
  rw [ContinuousMap.norm_le _
    (mul_nonneg (mul_nonneg (kernelMu_nonneg Ω k G) (norm_nonneg v)) (norm_nonneg β))]
  intro x
  dsimp only [bornBilinearComplexSingleLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousMap.coe_mk]
  rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc
    k ^ 2 * ‖∫ y in Ω, ((G x.1 y : ℝ) : ℂ) * β y * extClosureC Ω v y‖
        ≤ k ^ 2 * ((‖β‖ * ‖v‖) * ∫ y in Ω, |G x.1 y|) :=
          mul_le_mul_of_nonneg_left (norm_integral_kernel_mul_le (hG.integrableOn x.2) β v)
            (sq_nonneg k)
    _ = (k ^ 2 * ∫ y in Ω, |G x.1 y|) * ‖v‖ * ‖β‖ := by ring
    _ ≤ kernelMu Ω k G * ‖v‖ * ‖β‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_integral_abs_le_kernelMu hΩ k hG x.2) (norm_nonneg v))
          (norm_nonneg β)

private def fiberSliceC {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (v : C(closure Ω × frontier Ω, ℂ)) (z : frontier Ω) : C(closure Ω, ℂ) :=
  ⟨fun x ↦ v (x, z), v.continuous.comp (continuous_id.prodMk continuous_const)⟩

private lemma continuous_fiberSliceC {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (v : C(closure Ω × frontier Ω, ℂ)) : Continuous (fiberSliceC v) := by
  let w : C(frontier Ω × closure Ω, ℂ) := v.comp ⟨Prod.swap, continuous_swap⟩
  exact (show fiberSliceC v = w.curry from by ext z x; rfl) ▸ w.curry.continuous

private noncomputable def bornBilinearComplexProdLinearMap
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G) :
    C(closure Ω × frontier Ω, ℂ) →ₗ[ℝ] ComplexLInfty Ω →ₗ[ℝ] C(closure Ω × frontier Ω, ℂ) where
  toFun v :=
    { toFun := fun β ↦
        let clm := LinearMap.mkContinuous₂ (bornBilinearComplexSingleLinearMap k hG)
          (kernelMu Ω k G) (norm_bornBilinearComplexSingleLinearMap_le hΩ k hG)
        let S : C(frontier Ω, C(closure Ω, ℂ)) := ⟨fiberSliceC v, continuous_fiberSliceC v⟩
        let mapZ : frontier Ω → C(closure Ω, ℂ) := fun z ↦ clm (S z) β
        have hmapZ : Continuous mapZ := (clm.flip β).continuous.comp S.continuous
        ⟨fun p ↦ mapZ p.2 p.1,
          continuous_eval.comp ((hmapZ.comp continuous_snd).prodMk continuous_fst)⟩
      map_add' := fun β₁ β₂ ↦ by
        ext p; dsimp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        simp only [LinearMap.mkContinuous₂_apply, map_add, ContinuousMap.add_apply]
      map_smul' := fun r β ↦ by
        ext p; dsimp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply]
        simp only [LinearMap.mkContinuous₂_apply, map_smul, ContinuousMap.smul_apply] }
  map_add' v₁ v₂ := by
    ext β p
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, LinearMap.add_apply,
      ContinuousMap.add_apply]
    simp only [LinearMap.mkContinuous₂_apply]
    have hS : fiberSliceC (v₁ + v₂) p.2 = fiberSliceC v₁ p.2 + fiberSliceC v₂ p.2 := by ext x; rfl
    rw [hS, map_add, LinearMap.add_apply, ContinuousMap.add_apply]
  map_smul' r v := by
    ext β p
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, LinearMap.smul_apply,
      ContinuousMap.smul_apply, RingHom.id_apply]
    simp only [LinearMap.mkContinuous₂_apply]
    have hS : fiberSliceC (r • v) p.2 = r • fiberSliceC v p.2 := by ext x; rfl
    rw [hS, map_smul, LinearMap.smul_apply, ContinuousMap.smul_apply]

private lemma norm_bornBilinearComplexProdLinearMap_le
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (v : C(closure Ω × frontier Ω, ℂ)) (β : ComplexLInfty Ω) :
    ‖bornBilinearComplexProdLinearMap hΩ k hG v β‖ ≤ kernelMu Ω k G * ‖v‖ * ‖β‖ := by
  rw [ContinuousMap.norm_le _
    (mul_nonneg (mul_nonneg (kernelMu_nonneg Ω k G) (norm_nonneg v)) (norm_nonneg β))]
  intro p
  have hS_le : ‖fiberSliceC v p.2‖ ≤ ‖v‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg v)).mpr fun x ↦ ContinuousMap.norm_coe_le_norm v (x, p.2)
  dsimp only [bornBilinearComplexProdLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousMap.coe_mk]
  rw [LinearMap.mkContinuous₂_apply]
  exact (ContinuousMap.norm_coe_le_norm _ p.1).trans
    ((norm_bornBilinearComplexSingleLinearMap_le hΩ k hG (fiberSliceC v p.2) β).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hS_le (kernelMu_nonneg Ω k G)) (norm_nonneg β)))

/-- The real-bilinear continuous integral operator `b : C(Ω̄ × ∂Ω, ℂ) × L^∞(Ω; ℂ) → C(Ω̄ × ∂Ω, ℂ)`
used in mixed `(u, \overline{u})` complex polynomial nonlinearities (`arXiv:2410.04998`,
Section 5 remark, lines 265–266). -/
def bornBilinearComplexOp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G) :
    C(closure Ω × frontier Ω, ℂ) →L[ℝ] ComplexLInfty Ω →L[ℝ] C(closure Ω × frontier Ω, ℂ) :=
  LinearMap.mkContinuous₂ (bornBilinearComplexProdLinearMap hΩ k hG) (kernelMu Ω k G)
    (norm_bornBilinearComplexProdLinearMap_le hΩ k hG)

@[simp]
theorem bornBilinearComplexOp_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    (v : C(closure Ω × frontier Ω, ℂ)) (β : ComplexLInfty Ω) (p : closure Ω × frontier Ω) :
    bornBilinearComplexOp hΩ k hG v β p =
      -((k : ℂ) ^ 2) * ∫ y in Ω, ((G p.1.1 y : ℝ) : ℂ) * β y *
        (by classical exact if hy : y ∈ closure Ω then v (⟨y, hy⟩, p.2) else 0) := by
  rw [bornBilinearComplexOp, LinearMap.mkContinuous₂_apply]
  dsimp only [bornBilinearComplexProdLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousMap.coe_mk]
  rw [LinearMap.mkContinuous₂_apply]
  simp [bornBilinearComplexSingleLinearMap, fiberSliceC, extClosureC]

theorem norm_bornBilinearComplexOp_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G) :
    ‖bornBilinearComplexOp hΩ k hG‖ ≤ kernelMu Ω k G := by
  rw [bornBilinearComplexOp]; exact LinearMap.mkContinuous₂_norm_le _ (kernelMu_nonneg Ω k G) _

theorem norm_bornBilinearComplexOp_apply_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    (v : C(closure Ω × frontier Ω, ℂ)) (β : ComplexLInfty Ω) :
    ‖bornBilinearComplexOp hΩ k hG v β‖ ≤ kernelMu Ω k G * ‖v‖ * ‖β‖ :=
  norm_bornBilinearComplexProdLinearMap_le hΩ k hG v β

/-- Restriction from `C(closure Ω × frontier Ω, ℂ)` to `C(frontier Ω × frontier Ω, ℂ)`. -/
def boundaryRestrictComplexCLM (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] :
    C(closure Ω × frontier Ω, ℂ) →L[ℝ] C(frontier Ω × frontier Ω, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ⟨fun p ↦ v (⟨p.1.1, frontier_subset_closure p.1.2⟩, p.2),
          v.continuous.comp ((continuous_subtype_val.subtype_mk
            (fun x : frontier Ω ↦ frontier_subset_closure x.2)).prodMap continuous_id)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun v ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg v)]
      intro p; exact ContinuousMap.norm_coe_le_norm v (⟨p.1.1, frontier_subset_closure p.1.2⟩, p.2))

@[simp]
theorem boundaryRestrictComplexCLM_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (v : C(closure Ω × frontier Ω, ℂ)) (p : frontier Ω × frontier Ω) :
    boundaryRestrictComplexCLM Ω v p = v (⟨p.1.1, frontier_subset_closure p.1.2⟩, p.2) := by
  rw [boundaryRestrictComplexCLM, LinearMap.mkContinuous_apply]; rfl

theorem norm_boundaryRestrictComplexCLM_le (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] :
    ‖boundaryRestrictComplexCLM Ω‖ ≤ 1 := by
  rw [boundaryRestrictComplexCLM]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Isometric `ℝ`-linear pointwise complex conjugation on `C(closure Ω × frontier Ω, ℂ)`. -/
def conjContinuousMapCLM (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] :
    C(closure Ω × frontier Ω, ℂ) →L[ℝ] C(closure Ω × frontier Ω, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ⟨fun p ↦ (starRingEnd ℂ) (v p), Complex.conjCLE.continuous.comp v.continuous⟩
      map_add' := fun v₁ v₂ ↦ by
        ext p
        change (starRingEnd ℂ) ((v₁ + v₂) p) = (starRingEnd ℂ) (v₁ p) + (starRingEnd ℂ) (v₂ p)
        rw [ContinuousMap.add_apply, map_add]
      map_smul' := fun r v ↦ by
        ext p
        change (starRingEnd ℂ) ((r • v) p) = r • (starRingEnd ℂ) (v p)
        rw [ContinuousMap.smul_apply, Complex.real_smul, Complex.real_smul, map_mul,
          Complex.conj_ofReal] }
    1
    (fun v ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg v)]
      intro p; change ‖(starRingEnd ℂ) (v p)‖ ≤ ‖v‖
      rw [Complex.norm_conj]; exact ContinuousMap.norm_coe_le_norm v p)

@[simp]
theorem conjContinuousMapCLM_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (v : C(closure Ω × frontier Ω, ℂ)) (p : closure Ω × frontier Ω) :
    conjContinuousMapCLM Ω v p = (starRingEnd ℂ) (v p) := by
  rw [conjContinuousMapCLM, LinearMap.mkContinuous_apply]; rfl

theorem norm_conjContinuousMapCLM_le (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] : ‖conjContinuousMapCLM Ω‖ ≤ 1 := by
  rw [conjContinuousMapCLM]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_conjContinuousMapCLM_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (v : C(closure Ω × frontier Ω, ℂ)) : ‖conjContinuousMapCLM Ω v‖ = ‖v‖ := by
  refine le_antisymm (((conjContinuousMapCLM Ω).le_opNorm v).trans
    ((mul_le_mul_of_nonneg_right (norm_conjContinuousMapCLM_le Ω) (norm_nonneg v)).trans_eq
      (one_mul _))) ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun p ↦ ?_)
  simpa [conjContinuousMapCLM_apply, Complex.norm_conj] using
    ContinuousMap.norm_coe_le_norm (conjContinuousMapCLM Ω v) p

end ComplexDomainAndOperators

section MixedSusceptibilityAndOperators

variable {d : ℕ}

/-- Product susceptibility space `∏_{l=2}^L (L^∞(Ω; ℂ))^{m(l)}` for mixed `(u, \overline{u})`
polynomial nonlinearities of degree `[2, L]` with multiplicity `m l` at degree `l`. -/
abbrev MixedPolySusceptibility (Ω : Set (EuclideanSpace ℝ (Fin d))) (L : ℕ) (m : ℕ → ℕ) : Type :=
  (l : {l : ℕ // l ∈ Finset.Icc 2 L}) → Fin (m l.1) → ComplexLInfty Ω

/-- Each monomial susceptibility entry `β l r` has `L^∞` norm bounded by `‖β‖`. -/
theorem norm_mixedPolySusceptibility_coord_le {Ω : Set (EuclideanSpace ℝ (Fin d))} {L : ℕ}
    {m : ℕ → ℕ} (β : MixedPolySusceptibility Ω L m) (l : {l : ℕ // l ∈ Finset.Icc 2 L})
    (r : Fin (m l.1)) : ‖β l r‖ ≤ ‖β‖ :=
  (norm_le_pi_norm (β l) r).trans (norm_le_pi_norm β l)

/-- Factor conjugation selector: applies `conjContinuousMapCLM Ω` when `c = true`, and the
identity on `C(closure Ω × frontier Ω, ℂ)` when `c = false`. -/
def mixedConjugateMask (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (c : Bool) :
    C(closure Ω × frontier Ω, ℂ) →L[ℝ] C(closure Ω × frontier Ω, ℂ) :=
  if c then conjContinuousMapCLM Ω else ContinuousLinearMap.id ℝ _

theorem mixedConjugateMask_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (c : Bool) :
    mixedConjugateMask Ω c = if c then conjContinuousMapCLM Ω else ContinuousLinearMap.id ℝ _ := by
  rw [mixedConjugateMask]

@[simp]
theorem mixedConjugateMask_false (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] :
    mixedConjugateMask Ω false = ContinuousLinearMap.id ℝ _ := by rw [mixedConjugateMask_def]; simp

@[simp]
theorem mixedConjugateMask_true (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] :
    mixedConjugateMask Ω true = conjContinuousMapCLM Ω := by rw [mixedConjugateMask_def]; simp

theorem norm_mixedConjugateMask_le (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (c : Bool) :
    ‖mixedConjugateMask Ω c‖ ≤ 1 := by
  cases c
  · rw [mixedConjugateMask_false]; exact ContinuousLinearMap.norm_id_le
  · rw [mixedConjugateMask_true]; exact norm_conjContinuousMapCLM_le Ω

theorem norm_mixedConjugateMask_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (c : Bool)
    (v : C(closure Ω × frontier Ω, ℂ)) : ‖mixedConjugateMask Ω c v‖ = ‖v‖ := by
  cases c <;> simp [norm_conjContinuousMapCLM_apply]

/-- Canonical Boolean mask on `Fin l` representing the monomial `u^p * \overline{u}^{l - p}`
(first `p` factors unconjugated, remaining `l - p` factors conjugated). -/
def monomialConjugateMask (p l : ℕ) : Fin l → Bool := fun j ↦ decide (p ≤ j.1)

theorem monomialConjugateMask_def (p l : ℕ) :
    monomialConjugateMask p l = fun j : Fin l ↦ decide (p ≤ j.1) := by
  funext j; rw [monomialConjugateMask]

@[simp]
theorem monomialConjugateMask_apply (p l : ℕ) (j : Fin l) :
    monomialConjugateMask p l j = decide (p ≤ j.1) := by rw [monomialConjugateMask]

/-- Evaluating the product over `monomialConjugateMask p l` yields `u ^ p * (conj u) ^ (l - p)`
whenever `p ≤ l`. -/
theorem prod_monomialConjugateMask {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] {p l : ℕ} (hp : p ≤ l)
    (u : C(closure Ω × frontier Ω, ℂ)) :
    (∏ j : Fin l, mixedConjugateMask Ω (monomialConjugateMask p l j) u) =
      u ^ p * (conjContinuousMapCLM Ω u) ^ (l - p) := by
  have hite :
      (∏ j : Fin l, mixedConjugateMask Ω (monomialConjugateMask p l j) u) =
        (∏ j : Fin l, if j.1 < p then u else conjContinuousMapCLM Ω u) :=
    Finset.prod_congr rfl fun j _ ↦ by
      by_cases hjp : j.1 < p
      · simp [monomialConjugateMask_apply, hjp, show ¬ p ≤ j.1 from by omega]
      · simp [monomialConjugateMask_apply, hjp, show p ≤ j.1 from by omega]
  rw [hite, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard_lt : (Finset.univ.filter fun j : Fin l ↦ j.1 < p).card = p := by
    refine (Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ ?_).trans (Finset.card_range p)
    have hkp := Finset.mem_range.mp hk
    exact ⟨⟨k, hkp.trans_le hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkp⟩, rfl⟩
  have hcard_ge : (Finset.univ.filter fun j : Fin l ↦ ¬ j.1 < p).card = l - p := by
    refine (Finset.card_bij (fun j _ ↦ j.1 - p) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      fun k hk ↦ ?_).trans (Finset.card_range (l - p))
    · have := (Finset.mem_filter.mp hj).2; exact Finset.mem_range.mpr (by omega)
    · have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
      exact Fin.ext (by omega)
    · have hkl : k < l - p := Finset.mem_range.mp hk
      exact ⟨⟨p + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        by dsimp; omega⟩
  rw [hcard_lt, hcard_ge]

/-- Coordinate-extraction bilinear operator `b^{(l, r)}(v, β⃗) = b(v, β^{(l, r)})` for
monomial `(l, r)` in the mixed complex polynomial nonlinearity (`0` if `l ∉ [2, L]`). -/
def mixedPolyBornBilinearOp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    (L : ℕ) (m : ℕ → ℕ) (l : ℕ) (r : Fin (m l)) :
    C(closure Ω × frontier Ω, ℂ) →L[ℝ]
      MixedPolySusceptibility Ω L m →L[ℝ] C(closure Ω × frontier Ω, ℂ) :=
  if hl : l ∈ Finset.Icc 2 L then
    let pOuter : MixedPolySusceptibility Ω L m →L[ℝ] Fin (m l) → ComplexLInfty Ω :=
      ContinuousLinearMap.proj (R := ℝ)
        (φ := fun x : {x : ℕ // x ∈ Finset.Icc 2 L} ↦ Fin (m x.1) → ComplexLInfty Ω) ⟨l, hl⟩
    let pInner : (Fin (m l) → ComplexLInfty Ω) →L[ℝ] ComplexLInfty Ω :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m l) ↦ ComplexLInfty Ω) r
    ((ContinuousLinearMap.compL ℝ (MixedPolySusceptibility Ω L m) (ComplexLInfty Ω)
      (C(closure Ω × frontier Ω, ℂ))).flip (pInner.comp pOuter)).comp
      (bornBilinearComplexOp hΩ k hG)
  else 0

@[simp]
theorem mixedPolyBornBilinearOp_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    (L : ℕ) (m : ℕ → ℕ) (l : ℕ) (r : Fin (m l))
    (v : C(closure Ω × frontier Ω, ℂ)) (β : MixedPolySusceptibility Ω L m) :
    mixedPolyBornBilinearOp hΩ k hG L m l r v β =
      if hl : l ∈ Finset.Icc 2 L then bornBilinearComplexOp hΩ k hG v (β ⟨l, hl⟩ r) else 0 := by
  rw [mixedPolyBornBilinearOp]; split_ifs with hl <;> rfl

theorem mixedPolyBornBilinearOp_apply_of_mem {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    {L : ℕ} (m : ℕ → ℕ) {l : ℕ} (hl : l ∈ Finset.Icc 2 L) (r : Fin (m l))
    (v : C(closure Ω × frontier Ω, ℂ)) (β : MixedPolySusceptibility Ω L m) :
    mixedPolyBornBilinearOp hΩ k hG L m l r v β =
      bornBilinearComplexOp hΩ k hG v (β ⟨l, hl⟩ r) := by simp [hl]

theorem norm_mixedPolyBornBilinearOp_apply_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    (L : ℕ) (m : ℕ → ℕ) (l : ℕ) (r : Fin (m l))
    (v : C(closure Ω × frontier Ω, ℂ)) (β : MixedPolySusceptibility Ω L m) :
    ‖mixedPolyBornBilinearOp hΩ k hG L m l r v β‖ ≤ kernelMu Ω k G * ‖β‖ * ‖v‖ := by
  rw [mixedPolyBornBilinearOp_apply]; split_ifs with hl
  · exact ((norm_bornBilinearComplexOp_apply_le hΩ k hG v _).trans (mul_le_mul_of_nonneg_left
      (norm_mixedPolySusceptibility_coord_le β ⟨l, hl⟩ r)
      (mul_nonneg (kernelMu_nonneg Ω k G) (norm_nonneg v)))).trans_eq (by ring)
  · rw [norm_zero]
    exact mul_nonneg (mul_nonneg (kernelMu_nonneg Ω k G) (norm_nonneg β)) (norm_nonneg v)

/-- Recursive `ℝ`-multilinear forward operators `K_n` for mixed `(u, \overline{u})` complex
polynomial nonlinearities (`arXiv:2410.04998`, Section 5 remark, lines 265–266). -/
def mixedPolyBornInteriorOp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    (L : ℕ) (m : ℕ → ℕ) (σ : (l : ℕ) → Fin (m l) → Fin l → Bool)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) :
    (n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ MixedPolySusceptibility Ω L m)
      (C(closure Ω × frontier Ω, ℂ))
  | 0 => multilinearZero u₀
  | n + 1 =>
    ∑ l ∈ Finset.Icc 2 L, ∑ r : Fin (m l),
      extendLast (mixedPolyBornBilinearOp hΩ k hG L m l r)
        (∑ i ∈ (polyCompositions l n).attach,
          (multilinearProd fun j : Fin l ↦
            (mixedConjugateMask Ω (σ l r j)).compContinuousMultilinearMap
              (mixedPolyBornInteriorOp hΩ k hG L m σ u₀ (i.1 j))).domDomCongr
            (finCongr (mem_polyCompositions.mp i.2)))
termination_by n => n
decreasing_by
  exact Nat.lt_succ_of_le (le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ j)) (mem_polyCompositions.mp i.2).le)

@[simp]
theorem mixedPolyBornInteriorOp_zero {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    (L : ℕ) (m : ℕ → ℕ) (σ : (l : ℕ) → Fin (m l) → Fin l → Bool)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) :
    mixedPolyBornInteriorOp hΩ k hG L m σ u₀ 0 = multilinearZero u₀ := by
  rw [mixedPolyBornInteriorOp.eq_1]

theorem mixedPolyBornInteriorOp_succ {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    (L : ℕ) (m : ℕ → ℕ) (σ : (l : ℕ) → Fin (m l) → Fin l → Bool)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) (n : ℕ) :
    mixedPolyBornInteriorOp hΩ k hG L m σ u₀ (n + 1) =
      ∑ l ∈ Finset.Icc 2 L, ∑ r : Fin (m l),
        extendLast (mixedPolyBornBilinearOp hΩ k hG L m l r)
          (∑ i ∈ polyCompositions l n,
            if hi : ∑ j, i j = n then
              (multilinearProd fun j : Fin l ↦
                (mixedConjugateMask Ω (σ l r j)).compContinuousMultilinearMap
                  (mixedPolyBornInteriorOp hΩ k hG L m σ u₀ (i j))).domDomCongr
                (finCongr hi)
            else 0) := by
  conv_lhs => rw [mixedPolyBornInteriorOp.eq_2]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦
    congrArg (extendLast (mixedPolyBornBilinearOp hΩ k hG L m l r)) ?_
  rw [← Finset.sum_attach (polyCompositions l n)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [mem_polyCompositions.mp i.2, ↓reduceDIte]

@[simp]
theorem mixedPolyBornInteriorOp_one_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    (L : ℕ) (m : ℕ → ℕ) (σ : (l : ℕ) → Fin (m l) → Fin l → Bool)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) (v : Fin 1 → MixedPolySusceptibility Ω L m) :
    mixedPolyBornInteriorOp hΩ k hG L m σ u₀ 1 v =
      ∑ l ∈ (Finset.Icc 2 L).attach, ∑ r : Fin (m l.1), bornBilinearComplexOp hΩ k hG
        (∏ j : Fin l.1, mixedConjugateMask Ω (σ l.1 r j) u₀) (v 0 l r) := by
  rw [mixedPolyBornInteriorOp_succ, sum_apply, ← Finset.sum_attach (Finset.Icc 2 L)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [sum_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcomp : polyCompositions l.1 0 = {fun _ ↦ 0} := by
    ext i; simp [mem_polyCompositions, funext_iff]
  rw [extendLast_apply, hcomp, Finset.sum_singleton]
  simp only [show ∑ _j : Fin l.1, (0 : ℕ) = 0 from by simp, ↓reduceDIte,
    ContinuousMultilinearMap.domDomCongr_apply, multilinearProd_apply]
  change mixedPolyBornBilinearOp hΩ k hG L m l.1 r
      (∏ j : Fin l.1, mixedConjugateMask Ω (σ l.1 r j)
        (mixedPolyBornInteriorOp hΩ k hG L m σ u₀ 0 _)) (v 0) = _
  simp only [mixedPolyBornInteriorOp_zero, multilinearZero_apply]
  exact mixedPolyBornBilinearOp_apply_of_mem hΩ k hG m l.2 r _ (v 0)

theorem mixedPolyBornInteriorOp_succ_diag {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    (L : ℕ) (m : ℕ → ℕ) (σ : (l : ℕ) → Fin (m l) → Fin l → Bool)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) (n : ℕ) (β : MixedPolySusceptibility Ω L m) :
    mixedPolyBornInteriorOp hΩ k hG L m σ u₀ (n + 1) (fun _ ↦ β) =
      ∑ l ∈ Finset.Icc 2 L, ∑ r : Fin (m l), ∑ i ∈ polyCompositions l n,
        mixedPolyBornBilinearOp hΩ k hG L m l r
          (∏ j : Fin l, mixedConjugateMask Ω (σ l r j)
            (mixedPolyBornInteriorOp hΩ k hG L m σ u₀ (i j) (fun _ ↦ β))) β := by
  rw [mixedPolyBornInteriorOp_succ, sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [sum_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [extendLast_diag, sum_apply, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [mem_polyCompositions.mp hi, ↓reduceDIte, ContinuousMultilinearMap.domDomCongr_apply,
    multilinearProd_diag]
  rfl

/-- Boundary-restricted forward mixed complex Born operator on `frontier Ω × frontier Ω`. -/
def mixedPolyBornBoundaryOp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    (L : ℕ) (m : ℕ → ℕ) (σ : (l : ℕ) → Fin (m l) → Fin l → Bool)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ MixedPolySusceptibility Ω L m)
      (C(frontier Ω × frontier Ω, ℂ)) :=
  (boundaryRestrictComplexCLM Ω).compContinuousMultilinearMap
    (mixedPolyBornInteriorOp hΩ k hG L m σ u₀ n)

theorem mixedPolyBornBoundaryOp_def {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    (L : ℕ) (m : ℕ → ℕ) (σ : (l : ℕ) → Fin (m l) → Fin l → Bool)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) (n : ℕ) :
    mixedPolyBornBoundaryOp hΩ k hG L m σ u₀ n =
      (boundaryRestrictComplexCLM Ω).compContinuousMultilinearMap
        (mixedPolyBornInteriorOp hΩ k hG L m σ u₀ n) := by rw [mixedPolyBornBoundaryOp]

@[simp]
theorem mixedPolyBornBoundaryOp_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    (L : ℕ) (m : ℕ → ℕ) (σ : (l : ℕ) → Fin (m l) → Fin l → Bool)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) (n : ℕ) (v : Fin n → MixedPolySusceptibility Ω L m) :
    mixedPolyBornBoundaryOp hΩ k hG L m σ u₀ n v =
      boundaryRestrictComplexCLM Ω (mixedPolyBornInteriorOp hΩ k hG L m σ u₀ n v) := by
  rw [mixedPolyBornBoundaryOp_def]; rfl

end MixedSusceptibilityAndOperators

section MixedBoundsAndSameConstants

variable {d : ℕ}

private lemma sub_one_pos' {L : ℕ} (hL : 2 ≤ L) : (0 : ℝ) < (L : ℝ) - 1 :=
  sub_pos.mpr (by exact_mod_cast (by omega : 1 < L))

private lemma div_sub_one_pos' {L : ℕ} (hL : 2 ≤ L) : (0 : ℝ) < (L : ℝ) / ((L : ℝ) - 1) :=
  div_pos (Nat.cast_pos.mpr (by omega)) (sub_one_pos' hL)

private lemma norm_sum_cmm_le {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {n : ℕ}
    (f : ι → ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) F) :
    ‖∑ x ∈ s, f x‖ ≤ ∑ x ∈ s, ‖f x‖ := norm_sum_le s f

private lemma norm_boundaryRestrictComplexCLM_comp_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] {n : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) (C(closure Ω × frontier Ω, ℂ))) :
    ‖(boundaryRestrictComplexCLM Ω).compContinuousMultilinearMap f‖ ≤ ‖f‖ :=
  ((boundaryRestrictComplexCLM Ω).norm_compContinuousMultilinearMap_le f).trans
    ((mul_le_mul_of_nonneg_right (norm_boundaryRestrictComplexCLM_le Ω) (norm_nonneg f)).trans_eq
      (one_mul _))

/-- Forward interior operator bound `‖K_n‖ ≤ ν_n μ^n` via the weighted majorant sequence
`weightedPolySeq (fun l ↦ (m l : ℝ))` (`arXiv:2410.04998`, Section 5 remark, lines 265–266). -/
theorem norm_mixedPolyBornInteriorOp_le_weightedPolySeq
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    (L : ℕ) (m : ℕ → ℕ) (σ : (l : ℕ) → Fin (m l) → Fin l → Bool)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) (n : ℕ) :
    ‖mixedPolyBornInteriorOp hΩ k hG L m σ u₀ n‖ ≤
      weightedPolySeq (fun l ↦ (m l : ℝ)) L ‖u₀‖ n * (kernelMu Ω k G) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [mixedPolyBornInteriorOp_zero, norm_multilinearZero, weightedPolySeq_zero, pow_zero,
        mul_one]
    | succ q =>
      rw [mixedPolyBornInteriorOp_succ, weightedPolySeq_succ, Finset.sum_mul]
      refine (norm_sum_cmm_le _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_)
      have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
      refine (norm_sum_cmm_le _ _).trans ?_
      have h_each_r : ∀ r : Fin (m l),
          ‖extendLast (mixedPolyBornBilinearOp hΩ k hG L m l r)
            (∑ i ∈ polyCompositions l q,
              if hi : ∑ j, i j = q then
                (multilinearProd fun j : Fin l ↦
                  (mixedConjugateMask Ω (σ l r j)).compContinuousMultilinearMap
                    (mixedPolyBornInteriorOp hΩ k hG L m σ u₀ (i j))).domDomCongr
                  (finCongr hi)
              else 0)‖ ≤
            (∑ i ∈ polyCompositions l q,
              ∏ j : Fin l, weightedPolySeq (fun l ↦ (m l : ℝ)) L ‖u₀‖ (i j)) *
              (kernelMu Ω k G) ^ (q + 1) := by
        intro r
        refine ((norm_extendLast_le_of_bound (mixedPolyBornBilinearOp hΩ k hG L m l r) _
          (kernelMu_nonneg Ω k G)
          (norm_mixedPolyBornBilinearOp_apply_le hΩ k hG L m l r)).trans
          (mul_le_mul_of_nonneg_left (norm_sum_cmm_le _ _) (kernelMu_nonneg Ω k G))).trans ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hsum : ∑ j : Fin l, i j = q := mem_polyCompositions.mp hi
        simp only [hsum, ↓reduceDIte, ContinuousMultilinearMap.norm_domDomCongr]
        have h_prod :
            ‖multilinearProd fun j : Fin l ↦
              (mixedConjugateMask Ω (σ l r j)).compContinuousMultilinearMap
                (mixedPolyBornInteriorOp hΩ k hG L m σ u₀ (i j))‖ ≤
              (∏ j : Fin l, weightedPolySeq (fun l ↦ (m l : ℝ)) L ‖u₀‖ (i j)) *
                (kernelMu Ω k G) ^ q := by
          refine (norm_multilinearProd_le (by omega : 0 < l) _).trans ?_
          calc
            ∏ j : Fin l, ‖(mixedConjugateMask Ω (σ l r j)).compContinuousMultilinearMap
                (mixedPolyBornInteriorOp hΩ k hG L m σ u₀ (i j))‖
                ≤ ∏ j : Fin l, ‖mixedPolyBornInteriorOp hΩ k hG L m σ u₀ (i j)‖ :=
                  Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦
                    ((mixedConjugateMask Ω (σ l r j)).norm_compContinuousMultilinearMap_le _).trans
                      ((mul_le_mul_of_nonneg_right (norm_mixedConjugateMask_le Ω (σ l r j))
                        (norm_nonneg _)).trans_eq (one_mul _))
            _ ≤ ∏ j : Fin l, (weightedPolySeq (fun l ↦ (m l : ℝ)) L ‖u₀‖ (i j) *
                  (kernelMu Ω k G) ^ (i j)) :=
                Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦
                  ih (i j) (Nat.lt_succ_of_le (le_trans (Finset.single_le_sum
                    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)) hsum.le))
            _ = (∏ j : Fin l, weightedPolySeq (fun l ↦ (m l : ℝ)) L ‖u₀‖ (i j)) *
                  (kernelMu Ω k G) ^ q := by
                rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
        exact (mul_le_mul_of_nonneg_left h_prod (kernelMu_nonneg Ω k G)).trans_eq
          (by rw [pow_succ']; ring)
      exact (Finset.sum_le_sum fun r _ ↦ h_each_r r).trans_eq (by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc])

/-- Forward boundary operator bound `‖K_n‖ ≤ ν_n μ^n` via the weighted majorant sequence
(`arXiv:2410.04998`, Section 5 remark, lines 265–266). -/
theorem norm_mixedPolyBornBoundaryOp_le_weightedPolySeq
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    (L : ℕ) (m : ℕ → ℕ) (σ : (l : ℕ) → Fin (m l) → Fin l → Bool)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) (n : ℕ) :
    ‖mixedPolyBornBoundaryOp hΩ k hG L m σ u₀ n‖ ≤
      weightedPolySeq (fun l ↦ (m l : ℝ)) L ‖u₀‖ n * (kernelMu Ω k G) ^ n := by
  rw [mixedPolyBornBoundaryOp_def]
  exact (norm_boundaryRestrictComplexCLM_comp_le Ω _).trans
    (norm_mixedPolyBornInteriorOp_le_weightedPolySeq hΩ k hG L m σ u₀ n)

/-- Weighted polynomial majorant prefactor `ν = (L / (L - 1)) * ‖u₀‖`. -/
def weightedPolyNu (L : ℕ) {A : Type*} [NormedAddCommGroup A] (u₀ : A) : ℝ :=
  ((L : ℝ) / ((L : ℝ) - 1)) * ‖u₀‖

theorem weightedPolyNu_def (L : ℕ) {A : Type*} [NormedAddCommGroup A] (u₀ : A) :
    weightedPolyNu L u₀ = ((L : ℝ) / ((L : ℝ) - 1)) * ‖u₀‖ := by rw [weightedPolyNu]

theorem weightedPolyNu_eq_polyNu (L : ℕ) {A : Type*} [NormedAddCommGroup A] (u₀ : A) :
    weightedPolyNu L u₀ = polyNu L u₀ := by rw [weightedPolyNu_def, polyNu_def]

theorem weightedPolyNu_nonneg {L : ℕ} (hL : 2 ≤ L) {A : Type*} [NormedAddCommGroup A] (u₀ : A) :
    0 ≤ weightedPolyNu L u₀ := by
  rw [weightedPolyNu_def]; exact mul_nonneg (div_sub_one_pos' hL).le (norm_nonneg u₀)

theorem weightedPolyNu_pos {L : ℕ} (hL : 2 ≤ L) {A : Type*} [NormedAddCommGroup A] {u₀ : A}
    (hu₀ : u₀ ≠ 0) : 0 < weightedPolyNu L u₀ := by
  rw [weightedPolyNu_def]; exact mul_pos (div_sub_one_pos' hL) (norm_pos_iff.mpr hu₀)

/-- Weighted polynomial majorant growth factor
`K_w = (L - 1) * weightedPolyQ w L ((L / (L - 1)) * ‖u₀‖) / ‖u₀‖`. -/
def weightedPolyK (w : ℕ → ℝ) (L : ℕ) {A : Type*} [NormedAddCommGroup A] (u₀ : A) : ℝ :=
  ((L : ℝ) - 1) * weightedPolyQ w L (((L : ℝ) / ((L : ℝ) - 1)) * ‖u₀‖) / ‖u₀‖

theorem weightedPolyK_def (w : ℕ → ℝ) (L : ℕ) {A : Type*} [NormedAddCommGroup A] (u₀ : A) :
    weightedPolyK w L u₀ =
      ((L : ℝ) - 1) * weightedPolyQ w L (((L : ℝ) / ((L : ℝ) - 1)) * ‖u₀‖) / ‖u₀‖ := by
  rw [weightedPolyK]

theorem weightedPolyK_nonneg {w : ℕ → ℝ} {L : ℕ} (hL : 2 ≤ L)
    (hw : ∀ l ∈ Finset.Icc 2 L, 0 ≤ w l) {A : Type*} [NormedAddCommGroup A] (u₀ : A) :
    0 ≤ weightedPolyK w L u₀ := by
  rw [weightedPolyK_def]
  exact div_nonneg (mul_nonneg (sub_one_pos' hL).le
    (weightedPolyQ_nonneg hw (mul_nonneg (div_sub_one_pos' hL).le (norm_nonneg u₀))))
    (norm_nonneg u₀)

theorem weightedPolyK_pos {w : ℕ → ℝ} {L : ℕ} (hL : 2 ≤ L)
    (hw : ∀ l ∈ Finset.Icc 2 L, 0 ≤ w l) (hw_pos : ∃ l ∈ Finset.Icc 2 L, 0 < w l)
    {A : Type*} [NormedAddCommGroup A] {u₀ : A} (hu₀ : u₀ ≠ 0) : 0 < weightedPolyK w L u₀ := by
  obtain ⟨l₀, hl₀, hwl₀⟩ := hw_pos
  have hu : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
  have hM : 0 < (L : ℝ) / ((L : ℝ) - 1) * ‖u₀‖ := mul_pos (div_sub_one_pos' hL) hu
  have hQ : 0 < weightedPolyQ w L (((L : ℝ) / ((L : ℝ) - 1)) * ‖u₀‖) := by
    rw [weightedPolyQ_def]
    exact Finset.sum_pos' (fun l hl ↦ mul_nonneg (hw l hl) (pow_nonneg hM.le l))
      ⟨l₀, hl₀, mul_pos hwl₀ (pow_pos hM l₀)⟩
  rw [weightedPolyK_def]; exact div_pos (mul_pos (sub_one_pos' hL) hQ) hu

theorem weightedPolyNu_mul_weightedPolyK_eq (w : ℕ → ℝ) {L : ℕ} (hL : 2 ≤ L)
    {A : Type*} [NormedAddCommGroup A] (u₀ : A) :
    weightedPolyNu L u₀ * weightedPolyK w L u₀ =
      (L : ℝ) * weightedPolyQ w L (((L : ℝ) / ((L : ℝ) - 1)) * ‖u₀‖) := by
  rw [weightedPolyNu_def, weightedPolyK_def]
  by_cases hu : ‖u₀‖ = 0
  · simp only [hu, mul_zero, div_zero, weightedPolyQ_def]
    rw [Finset.sum_eq_zero fun l hl ↦ by
      rw [zero_pow (by have := (Finset.mem_Icc.mp hl).1; omega), mul_zero], mul_zero]
  · field_simp [(sub_one_pos' hL).ne', hu]

theorem weightedPolyK_eq_sum (w : ℕ → ℝ) {L : ℕ} (hL : 2 ≤ L)
    {A : Type*} [NormedAddCommGroup A] (u₀ : A) :
    weightedPolyK w L u₀ =
      ∑ l ∈ Finset.Icc 2 L, w l * ((L : ℝ) ^ l / ((L : ℝ) - 1) ^ (l - 1)) * ‖u₀‖ ^ (l - 1) := by
  rw [weightedPolyK_def, weightedPolyQ_def, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
  by_cases hu : ‖u₀‖ = 0
  · simp [hu, show l - 1 ≠ 0 from by omega, show l ≠ 0 from by omega]
  · have hpowL : ((L : ℝ) - 1) ^ l = ((L : ℝ) - 1) ^ (l - 1) * ((L : ℝ) - 1) := by
      rw [← pow_succ, show (l - 1) + 1 = l from by omega]
    have hpowu : ‖u₀‖ ^ l = ‖u₀‖ ^ (l - 1) * ‖u₀‖ := by
      rw [← pow_succ, show (l - 1) + 1 = l from by omega]
    rw [mul_pow, div_pow, hpowL, hpowu]; field_simp [(sub_one_pos' hL).ne', hu]

/-- Explicit linear bound `K_w ≤ C * ‖u₀‖` on `‖u₀‖ ≤ B`, showing `K_w` scales at least linearly
with `‖u₀‖` (`arXiv:2410.04998`, Section 5 remark, line 266). -/
theorem weightedPolyK_le_mul_norm {w : ℕ → ℝ} {L : ℕ} (hL : 2 ≤ L)
    (hw : ∀ l ∈ Finset.Icc 2 L, 0 ≤ w l) {B : ℝ} {A : Type*} [NormedAddCommGroup A]
    {u₀ : A} (hu₀ : ‖u₀‖ ≤ B) :
    weightedPolyK w L u₀ ≤
      (∑ l ∈ Finset.Icc 2 L, w l * ((L : ℝ) ^ l / ((L : ℝ) - 1) ^ (l - 1)) * B ^ (l - 2)) *
        ‖u₀‖ := by
  rw [weightedPolyK_eq_sum w hL u₀, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
  have hc : 0 ≤ w l * ((L : ℝ) ^ l / ((L : ℝ) - 1) ^ (l - 1)) := mul_nonneg (hw l hl)
    (div_nonneg (pow_nonneg (Nat.cast_nonneg L) l) (pow_nonneg (sub_one_pos' hL).le _))
  rw [show ‖u₀‖ ^ (l - 1) = ‖u₀‖ ^ (l - 2) * ‖u₀‖ from by
    rw [← pow_succ, show (l - 2) + 1 = l - 1 from by omega], ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u₀) hu₀ (l - 2)) hc) (norm_nonneg u₀)

/-- Monotonicity of `weightedPolySeq` with respect to nonnegative degree weights on `[2, L]`. -/
theorem weightedPolySeq_mono {w₁ w₂ : ℕ → ℝ} {L : ℕ} {ν₀ : ℝ} (hν : 0 ≤ ν₀)
    (hw₁ : ∀ l ∈ Finset.Icc 2 L, 0 ≤ w₁ l) (hle : ∀ l ∈ Finset.Icc 2 L, w₁ l ≤ w₂ l) (n : ℕ) :
    weightedPolySeq w₁ L ν₀ n ≤ weightedPolySeq w₂ L ν₀ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ q =>
      rw [weightedPolySeq_succ, weightedPolySeq_succ]
      refine Finset.sum_le_sum fun l hl ↦ mul_le_mul (hle l hl) (Finset.sum_le_sum fun i hi ↦
        Finset.prod_le_prod₀ (fun j _ ↦ weightedPolySeq_nonneg hw₁ hν (i j)) fun j _ ↦
          ih (i j) (Nat.lt_succ_of_le (le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ j)) (mem_polyCompositions.mp hi).le)))
        (Finset.sum_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦
          weightedPolySeq_nonneg hw₁ hν (i j)) ((hw₁ l hl).trans (hle l hl))

/-- Same-constants theorem (`arXiv:2410.04998`, Section 5 remark, lines 265–266): if there is at
most one monomial term per degree (`∀ l ∈ [2, L], m l ≤ 1`), the exact same real constants `polyNu`
and `polyK` bound both `mixedPolyBornInteriorOp` and `mixedPolyBornBoundaryOp`. -/
theorem same_constants_of_multiplicity_le_one
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    {L : ℕ} (hL : 2 ≤ L) {m : ℕ → ℕ} (hm : ∀ l ∈ Finset.Icc 2 L, m l ≤ 1)
    (σ : (l : ℕ) → Fin (m l) → Fin l → Bool) (u₀ : C(closure Ω × frontier Ω, ℂ)) (n : ℕ) :
    ‖mixedPolyBornInteriorOp hΩ k hG L m σ u₀ n‖ ≤
        polyNu L u₀ * (polyK L u₀ * kernelMu Ω k G) ^ n ∧
      ‖mixedPolyBornBoundaryOp hΩ k hG L m σ u₀ n‖ ≤
        polyNu L u₀ * (polyK L u₀ * kernelMu Ω k G) ^ n := by
  have hmono : weightedPolySeq (fun l ↦ (m l : ℝ)) L ‖u₀‖ n ≤ polySeq L ‖u₀‖ n := by
    rw [polySeq_def]
    exact weightedPolySeq_mono (norm_nonneg u₀) (fun l _ ↦ Nat.cast_nonneg (m l))
      (fun l hl ↦ by exact_mod_cast hm l hl) n
  have hpoly : polySeq L ‖u₀‖ n ≤ polyNu L u₀ * (polyK L u₀) ^ n := by
    rw [polyNu_def, polyK_def]; exact polySeq_le hL (norm_nonneg u₀) n
  have hint : ‖mixedPolyBornInteriorOp hΩ k hG L m σ u₀ n‖ ≤
      polyNu L u₀ * (polyK L u₀ * kernelMu Ω k G) ^ n :=
    ((norm_mixedPolyBornInteriorOp_le_weightedPolySeq hΩ k hG L m σ u₀ n).trans
      (mul_le_mul_of_nonneg_right (hmono.trans hpoly)
        (pow_nonneg (kernelMu_nonneg Ω k G) n))).trans_eq
      (by rw [mul_assoc, ← mul_pow])
  exact ⟨hint, by
    rw [mixedPolyBornBoundaryOp_def]
    exact (norm_boundaryRestrictComplexCLM_comp_le Ω _).trans hint⟩

/-- General mixed complex interior operator bound `‖K_n‖ ≤ ν_w (K_w μ)^n`. -/
theorem norm_mixedPolyBornInteriorOp_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    {L : ℕ} (hL : 2 ≤ L) (m : ℕ → ℕ) (σ : (l : ℕ) → Fin (m l) → Fin l → Bool)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) (n : ℕ) :
    ‖mixedPolyBornInteriorOp hΩ k hG L m σ u₀ n‖ ≤
      weightedPolyNu L u₀ * (weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G) ^ n := by
  refine ((norm_mixedPolyBornInteriorOp_le_weightedPolySeq hΩ k hG L m σ u₀ n).trans
    (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (kernelMu_nonneg Ω k G) n))).trans_eq
    (by rw [mul_assoc, ← mul_pow])
  rw [weightedPolyNu_def, weightedPolyK_def]
  exact weightedPolySeq_le hL (norm_nonneg u₀) (fun l _ ↦ Nat.cast_nonneg (m l)) n

/-- General mixed complex boundary operator bound `‖K_n‖ ≤ ν_w (K_w μ)^n`. -/
theorem norm_mixedPolyBornBoundaryOp_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    {L : ℕ} (hL : 2 ≤ L) (m : ℕ → ℕ) (σ : (l : ℕ) → Fin (m l) → Fin l → Bool)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) (n : ℕ) :
    ‖mixedPolyBornBoundaryOp hΩ k hG L m σ u₀ n‖ ≤
      weightedPolyNu L u₀ * (weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G) ^ n := by
  rw [mixedPolyBornBoundaryOp_def]
  exact (norm_boundaryRestrictComplexCLM_comp_le Ω _).trans
    (norm_mixedPolyBornInteriorOp_le hΩ k hG hL m σ u₀ n)

/-- Forward mixed complex Born series convergence when `K_w μ ‖β⃗‖ < 1`. -/
theorem mixedPolyBornSeries_summable {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    {L : ℕ} (hL : 2 ≤ L) (m : ℕ → ℕ) (σ : (l : ℕ) → Fin (m l) → Fin l → Bool)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) (β : MixedPolySusceptibility Ω L m)
    (hβ : weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G * ‖β‖ < 1) :
    Summable (fun n ↦ mixedPolyBornInteriorOp hΩ k hG L m σ u₀ n (fun _ ↦ β)) ∧
      Summable (fun n ↦ ‖mixedPolyBornInteriorOp hΩ k hG L m σ u₀ n (fun _ ↦ β)‖) ∧
      Summable (fun n ↦ mixedPolyBornBoundaryOp hΩ k hG L m σ u₀ n (fun _ ↦ β)) ∧
      Summable (fun n ↦ ‖mixedPolyBornBoundaryOp hΩ k hG L m σ u₀ n (fun _ ↦ β)‖) := by
  let q : ℝ := weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G * ‖β‖
  have hq0 : 0 ≤ q := mul_nonneg (mul_nonneg (weightedPolyK_nonneg hL
    (fun l _ ↦ Nat.cast_nonneg (m l)) u₀) (kernelMu_nonneg Ω k G)) (norm_nonneg β)
  have hmaj : Summable fun n : ℕ ↦ weightedPolyNu L u₀ * q ^ n :=
    (summable_geometric_of_lt_one hq0 hβ).mul_left (weightedPolyNu L u₀)
  have h_int_norm : Summable
      (fun n ↦ ‖mixedPolyBornInteriorOp hΩ k hG L m σ u₀ n (fun _ ↦ β)‖) := by
    refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    calc
      ‖mixedPolyBornInteriorOp hΩ k hG L m σ u₀ n (fun _ ↦ β)‖
          ≤ ‖mixedPolyBornInteriorOp hΩ k hG L m σ u₀ n‖ * ∏ _j : Fin n, ‖β‖ :=
            (mixedPolyBornInteriorOp hΩ k hG L m σ u₀ n).le_opNorm _
      _ ≤ (weightedPolyNu L u₀ *
            (weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G) ^ n) * ‖β‖ ^ n := by
          rw [Finset.prod_const, Finset.card_fin]
          exact mul_le_mul_of_nonneg_right
            (norm_mixedPolyBornInteriorOp_le hΩ k hG hL m σ u₀ n) (pow_nonneg (norm_nonneg β) n)
      _ = weightedPolyNu L u₀ * q ^ n := by dsimp [q]; rw [mul_assoc, ← mul_pow]
  have h_bd_norm : Summable
      (fun n ↦ ‖mixedPolyBornBoundaryOp hΩ k hG L m σ u₀ n (fun _ ↦ β)‖) :=
    h_int_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [mixedPolyBornBoundaryOp_apply]
      exact ((boundaryRestrictComplexCLM Ω).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right (norm_boundaryRestrictComplexCLM_le Ω)
          (norm_nonneg _)).trans_eq (one_mul _))
  exact ⟨h_int_norm.of_norm, h_int_norm, h_bd_norm.of_norm, h_bd_norm⟩

/-- Under `m l ≤ 1` for all `l ∈ [2, L]`, forward convergence holds under the exact real
condition `polyK L u₀ * kernelMu Ω k G * ‖β‖ < 1`. -/
theorem mixedPolyBornSeries_same_constants_summable
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    {L : ℕ} (hL : 2 ≤ L) {m : ℕ → ℕ} (hm : ∀ l ∈ Finset.Icc 2 L, m l ≤ 1)
    (σ : (l : ℕ) → Fin (m l) → Fin l → Bool) (u₀ : C(closure Ω × frontier Ω, ℂ))
    (β : MixedPolySusceptibility Ω L m) (hβ : polyK L u₀ * kernelMu Ω k G * ‖β‖ < 1) :
    Summable (fun n ↦ mixedPolyBornInteriorOp hΩ k hG L m σ u₀ n (fun _ ↦ β)) ∧
      Summable (fun n ↦ mixedPolyBornBoundaryOp hΩ k hG L m σ u₀ n (fun _ ↦ β)) := by
  have hK_le : weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ ≤ polyK L u₀ := by
    rw [weightedPolyK_eq_sum _ hL u₀, polyK_eq_sum hL u₀]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm l hl) (mul_nonneg (div_nonneg
      (pow_nonneg (Nat.cast_nonneg L) l) (pow_nonneg (sub_one_pos' hL).le _))
      (pow_nonneg (norm_nonneg u₀) _))).trans_eq (one_mul _)
  have hlt : weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G * ‖β‖ < 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_le (kernelMu_nonneg Ω k G))
      (norm_nonneg β)).trans_lt hβ
  obtain ⟨h1, _, h3, _⟩ := mixedPolyBornSeries_summable hΩ k hG hL m σ u₀ β hlt
  exact ⟨h1, h3⟩

private lemma summable_norm_pi_prod_dep {A : Type*} [NormedCommRing A]
    {l : ℕ} {a : Fin l → ℕ → A} (ha : ∀ j : Fin l, Summable fun n ↦ ‖a j n‖) :
    Summable fun i : Fin l → ℕ ↦ ‖∏ j : Fin l, a j (i j)‖ := by
  have h_scal : Summable fun i : Fin l → ℕ ↦ ∏ j : Fin l, ‖a j (i j)‖ := by
    induction l with
    | zero => exact (hasSum_fintype _).summable
    | succ l ih =>
      let e : (Fin (l + 1) → ℕ) ≃ ℕ × (Fin l → ℕ) :=
        ⟨fun i ↦ (i 0, Fin.tail i), fun p ↦ Fin.cons p.1 p.2, Fin.cons_self_tail, fun ⟨_, _⟩ ↦ rfl⟩
      refine (e.summable_iff.mpr ((ha 0).mul_of_nonneg (ih (fun j ↦ ha j.succ))
        (fun _ ↦ norm_nonneg _) (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))).congr
        fun i ↦ ?_
      change ‖a 0 (i 0)‖ * ∏ j : Fin l, ‖a j.succ (Fin.tail i j)‖ = ∏ j : Fin (l + 1), ‖a j (i j)‖
      rw [Fin.prod_univ_succ]; rfl
  rcases l with _ | l
  · exact (hasSum_fintype _).summable
  · exact h_scal.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦
      Finset.norm_prod_le' Finset.univ Finset.univ_nonempty _

private lemma prod_tsum_eq_tsum_sum_polyCompositions {A : Type*} [NormedCommRing A]
    [CompleteSpace A] {l : ℕ} {a : Fin l → ℕ → A}
    (ha : ∀ j : Fin l, Summable fun n ↦ ‖a j n‖) :
    Summable (fun n ↦ ∑ i ∈ polyCompositions l n, ∏ j : Fin l, a j (i j)) ∧
      (∏ j : Fin l, ∑' n, a j n) = ∑' n, ∑ i ∈ polyCompositions l n, ∏ j : Fin l, a j (i j) := by
  have hp : (∏ j : Fin l, ∑' n, a j n) = ∑' i : Fin l → ℕ, ∏ j : Fin l, a j (i j) := by
    induction l with
    | zero => simp
    | succ l ih =>
      let e : (Fin (l + 1) → ℕ) ≃ ℕ × (Fin l → ℕ) :=
        ⟨fun i ↦ (i 0, Fin.tail i), fun p ↦ Fin.cons p.1 p.2, Fin.cons_self_tail, fun ⟨_, _⟩ ↦ rfl⟩
      rw [Fin.prod_univ_succ, ih (fun j ↦ ha j.succ), tsum_mul_tsum_of_summable_norm (f := a 0)
        (g := fun i : Fin l → ℕ ↦ ∏ j : Fin l, a j.succ (i j)) (ha 0)
        (summable_norm_pi_prod_dep (fun j ↦ ha j.succ))]
      refine (e.tsum_eq (fun p ↦ a 0 p.1 * ∏ j : Fin l, a j.succ (p.2 j))).symm.trans
        (tsum_congr fun i ↦ ?_)
      change a 0 (i 0) * ∏ j : Fin l, a j.succ (Fin.tail i j) = ∏ j : Fin (l + 1), a j (i j)
      rw [Fin.prod_univ_succ]; rfl
  let equiv : (Σ n : ℕ, polyCompositions l n) ≃ (Fin l → ℕ) :=
    ⟨fun p ↦ p.2.1, fun i ↦ ⟨∑ j, i j, ⟨i, mem_polyCompositions.mpr rfl⟩⟩,
      fun ⟨n, ⟨i, hi⟩⟩ ↦ by have hn := mem_polyCompositions.mp hi; subst hn; rfl, fun _ ↦ rfl⟩
  have hsum_sig :
      Summable (fun p : Σ n : ℕ, polyCompositions l n ↦ ∏ j : Fin l, a j (p.2.1 j)) :=
    equiv.summable_iff.mpr (summable_norm_pi_prod_dep ha).of_norm
  have hfib : ∀ n : ℕ, (∑' i : polyCompositions l n, ∏ j : Fin l, a j (i.1 j)) =
      ∑ i ∈ polyCompositions l n, ∏ j : Fin l, a j (i j) := fun n ↦ by
    rw [tsum_fintype, Finset.univ_eq_attach]
    exact Finset.sum_attach (polyCompositions l n) (fun i ↦ ∏ j : Fin l, a j (i j))
  refine ⟨(hsum_sig.sigma' fun _ ↦ (hasSum_fintype _).summable).congr hfib, ?_⟩
  rw [hp, ← equiv.tsum_eq (fun i ↦ ∏ j : Fin l, a j (i j))]
  change (∑' p : Σ n : ℕ, polyCompositions l n, ∏ j : Fin l, a j (p.2.1 j)) = _
  rw [Summable.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable) hsum_sig]; exact tsum_congr hfib

/-- The convergent mixed complex Born series sum `u` solves the mixed `(u, \overline{u})`
polynomial integral equation (`arXiv:2410.04998`, Section 5 remark, lines 265–266). -/
theorem mixedPolyBornSeries_eq_integralEquation
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    {L : ℕ} (hL : 2 ≤ L) (m : ℕ → ℕ) (σ : (l : ℕ) → Fin (m l) → Fin l → Bool)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) (β : MixedPolySusceptibility Ω L m)
    (hβ : weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G * ‖β‖ < 1) :
    let u := ∑' n, mixedPolyBornInteriorOp hΩ k hG L m σ u₀ n (fun _ ↦ β)
    u = u₀ + ∑ l ∈ (Finset.Icc 2 L).attach, ∑ r : Fin (m l.1), bornBilinearComplexOp hΩ k hG
      (∏ j : Fin l.1, mixedConjugateMask Ω (σ l.1 r j) u) (β l r) := by
  intro u
  let a : ℕ → C(closure Ω × frontier Ω, ℂ) :=
    fun n ↦ mixedPolyBornInteriorOp hΩ k hG L m σ u₀ n (fun _ ↦ β)
  obtain ⟨ha, ha_norm, _, _⟩ := mixedPolyBornSeries_summable hΩ k hG hL m σ u₀ β hβ
  have hmask_norm : ∀ c, Summable fun n ↦ ‖mixedConjugateMask Ω c (a n)‖ := fun c ↦
    ha_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by rw [norm_mixedConjugateMask_apply]
  have hmask_tsum : ∀ c, mixedConjugateMask Ω c u = ∑' n, mixedConjugateMask Ω c (a n) :=
    fun c ↦ (mixedConjugateMask Ω c).map_tsum ha
  have hterm_summ : ∀ l ∈ Finset.Icc 2 L, ∀ r : Fin (m l), Summable fun n ↦
      (mixedPolyBornBilinearOp hΩ k hG L m l r).flip β (∑ i ∈ polyCompositions l n,
        ∏ j : Fin l, mixedConjugateMask Ω (σ l r j) (a (i j))) := fun l _ r ↦
    (prod_tsum_eq_tsum_sum_polyCompositions (fun j ↦ hmask_norm (σ l r j))).1.mapL
      ((mixedPolyBornBilinearOp hΩ k hG L m l r).flip β)
  have h_sum_bl :
      ∑ l ∈ Finset.Icc 2 L, ∑ r : Fin (m l), mixedPolyBornBilinearOp hΩ k hG L m l r
          (∏ j : Fin l, mixedConjugateMask Ω (σ l r j) u) β = ∑' n, a (n + 1) := by
    calc
      ∑ l ∈ Finset.Icc 2 L, ∑ r : Fin (m l), mixedPolyBornBilinearOp hΩ k hG L m l r
          (∏ j : Fin l, mixedConjugateMask Ω (σ l r j) u) β
          = ∑ l ∈ Finset.Icc 2 L, ∑ r : Fin (m l), ∑' n,
              (mixedPolyBornBilinearOp hΩ k hG L m l r).flip β (∑ i ∈ polyCompositions l n,
                ∏ j : Fin l, mixedConjugateMask Ω (σ l r j) (a (i j))) :=
            Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ by
              change (mixedPolyBornBilinearOp hΩ k hG L m l r).flip β
                (∏ j : Fin l, mixedConjugateMask Ω (σ l r j) u) = _
              simp_rw [hmask_tsum]
              rw [(prod_tsum_eq_tsum_sum_polyCompositions (fun j ↦ hmask_norm (σ l r j))).2]
              exact ((mixedPolyBornBilinearOp hΩ k hG L m l r).flip β).map_tsum
                (prod_tsum_eq_tsum_sum_polyCompositions (fun j ↦ hmask_norm (σ l r j))).1
      _ = ∑ l ∈ Finset.Icc 2 L, ∑' n, ∑ r : Fin (m l),
              (mixedPolyBornBilinearOp hΩ k hG L m l r).flip β (∑ i ∈ polyCompositions l n,
                ∏ j : Fin l, mixedConjugateMask Ω (σ l r j) (a (i j))) :=
            Finset.sum_congr rfl fun l hl ↦
              (Summable.tsum_finsetSum fun r _ ↦ hterm_summ l hl r).symm
      _ = ∑' n, ∑ l ∈ Finset.Icc 2 L, ∑ r : Fin (m l),
              (mixedPolyBornBilinearOp hΩ k hG L m l r).flip β (∑ i ∈ polyCompositions l n,
                ∏ j : Fin l, mixedConjugateMask Ω (σ l r j) (a (i j))) :=
            (Summable.tsum_finsetSum fun l hl ↦ summable_sum fun r _ ↦ hterm_summ l hl r).symm
      _ = ∑' n, a (n + 1) := tsum_congr fun n ↦ by
            dsimp only [a]; rw [mixedPolyBornInteriorOp_succ_diag]
            exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ by
              rw [map_sum]; rfl
  have h_attach :
      ∑ l ∈ (Finset.Icc 2 L).attach, ∑ r : Fin (m l.1), bornBilinearComplexOp hΩ k hG
          (∏ j : Fin l.1, mixedConjugateMask Ω (σ l.1 r j) u) (β l r) =
        ∑ l ∈ Finset.Icc 2 L, ∑ r : Fin (m l), mixedPolyBornBilinearOp hΩ k hG L m l r
          (∏ j : Fin l, mixedConjugateMask Ω (σ l r j) u) β := by
    rw [← Finset.sum_attach (Finset.Icc 2 L) fun l ↦ ∑ r : Fin (m l),
      mixedPolyBornBilinearOp hΩ k hG L m l r (∏ j : Fin l, mixedConjugateMask Ω (σ l r j) u) β]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦
      (mixedPolyBornBilinearOp_apply_of_mem hΩ k hG m l.2 r _ β).symm
  have h_split : u = u₀ + ∑' n, a (n + 1) := by
    change ∑' n, a n = u₀ + ∑' n, a (n + 1); rw [ha.tsum_eq_zero_add]; simp [a]
  rw [h_attach, h_sum_bl, ← h_split]

end MixedBoundsAndSameConstants

section MixedComplexIBS

variable {d : ℕ}

/-- Auxiliary constant `C` for the mixed complex polynomial inverse Born series. -/
def mixedPolyIbsC (Ω : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) (m : ℕ → ℕ)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℂ) →L[ℝ] MixedPolySusceptibility Ω L m)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) : ℝ :=
  ibsC ‖𝒦₁‖ (weightedPolyNu L u₀ * weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G)

theorem mixedPolyIbsC_def (Ω : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) (m : ℕ → ℕ)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℂ) →L[ℝ] MixedPolySusceptibility Ω L m)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) :
    mixedPolyIbsC Ω k G L m 𝒦₁ u₀ =
      ibsC ‖𝒦₁‖ (weightedPolyNu L u₀ * weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ *
        kernelMu Ω k G) := by rw [mixedPolyIbsC]

theorem mixedPolyIbsC_eq (Ω : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) {L : ℕ} (hL : 2 ≤ L)
    (m : ℕ → ℕ) (𝒦₁ : C(frontier Ω × frontier Ω, ℂ) →L[ℝ] MixedPolySusceptibility Ω L m)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) :
    mixedPolyIbsC Ω k G L m 𝒦₁ u₀ =
      max 2 (‖𝒦₁‖ * ((L : ℝ) *
        weightedPolyQ (fun l ↦ (m l : ℝ)) L (((L : ℝ) / ((L : ℝ) - 1)) * ‖u₀‖) *
        kernelMu Ω k G)) := by
  rw [mixedPolyIbsC_def, ibsC_def, weightedPolyNu_mul_weightedPolyK_eq _ hL]

/-- Convergence radius `r` for the mixed complex polynomial inverse Born series
(`arXiv:2410.04998`, Section 5 remark, lines 265–266). -/
def mixedPolyIbsRadius (Ω : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) (m : ℕ → ℕ)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℂ) →L[ℝ] MixedPolySusceptibility Ω L m)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) : ℝ :=
  (1 / (2 * weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G)) *
    (Real.sqrt (16 * (mixedPolyIbsC Ω k G L m 𝒦₁ u₀) ^ 2 + 1) -
      4 * mixedPolyIbsC Ω k G L m 𝒦₁ u₀)

theorem mixedPolyIbsRadius_def (Ω : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) (m : ℕ → ℕ)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℂ) →L[ℝ] MixedPolySusceptibility Ω L m)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) :
    mixedPolyIbsRadius Ω k G L m 𝒦₁ u₀ =
      (1 / (2 * weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G)) *
        (Real.sqrt (16 * (mixedPolyIbsC Ω k G L m 𝒦₁ u₀) ^ 2 + 1) -
          4 * mixedPolyIbsC Ω k G L m 𝒦₁ u₀) := by rw [mixedPolyIbsRadius]

theorem mixedPolyIbsRadius_eq_ibsRadius (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) (m : ℕ → ℕ)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℂ) →L[ℝ] MixedPolySusceptibility Ω L m)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) :
    mixedPolyIbsRadius Ω k G L m 𝒦₁ u₀ =
      ibsRadius ‖𝒦₁‖
        (weightedPolyNu L u₀ * weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G)
        (weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G) := by
  rw [mixedPolyIbsRadius_def, ibsRadius_def, mixedPolyIbsC_def, mul_assoc 2]

/-- Approximation error radius for the mixed complex polynomial inverse Born series. -/
def mixedPolyIbsErrorRadius (Ω : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) (m : ℕ → ℕ)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℂ) →L[ℝ] MixedPolySusceptibility Ω L m)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) : ℝ :=
  ibsErrorRadius ‖𝒦₁‖
    (weightedPolyNu L u₀ * weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G)
    (weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G)

theorem mixedPolyIbsErrorRadius_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) (m : ℕ → ℕ)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℂ) →L[ℝ] MixedPolySusceptibility Ω L m)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) :
    mixedPolyIbsErrorRadius Ω k G L m 𝒦₁ u₀ =
      ibsErrorRadius ‖𝒦₁‖
        (weightedPolyNu L u₀ * weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G)
        (weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G) := by
  rw [mixedPolyIbsErrorRadius]

private lemma pos_of_lt_mixedPolyIbsRadius {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] {k : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℕ} (hL : 2 ≤ L)
    {m : ℕ → ℕ} {𝒦₁ : C(frontier Ω × frontier Ω, ℂ) →L[ℝ] MixedPolySusceptibility Ω L m}
    {u₀ : C(closure Ω × frontier Ω, ℂ)} {φ : C(frontier Ω × frontier Ω, ℂ)}
    (hφ : ‖𝒦₁ φ‖ < mixedPolyIbsRadius Ω k G L m 𝒦₁ u₀) :
    0 < weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G := by
  rcases eq_or_lt_of_le (mul_nonneg (weightedPolyK_nonneg hL (fun l _ ↦ Nat.cast_nonneg (m l)) u₀)
      (kernelMu_nonneg Ω k G)) with h0 | hpos
  · have hr0 : mixedPolyIbsRadius Ω k G L m 𝒦₁ u₀ = 0 := by
      rw [mixedPolyIbsRadius_def, mul_assoc 2, ← h0, mul_zero, div_zero, zero_mul]
    rw [hr0] at hφ; linarith [norm_nonneg (𝒦₁ φ)]
  · exact hpos

private lemma weightedPoly_nu_mu_nonneg {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) {L : ℕ} (hL : 2 ≤ L)
    (m : ℕ → ℕ) (u₀ : C(closure Ω × frontier Ω, ℂ)) :
    0 ≤ weightedPolyNu L u₀ * weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G :=
  mul_nonneg (mul_nonneg (weightedPolyNu_nonneg hL u₀)
    (weightedPolyK_nonneg hL (fun l _ ↦ Nat.cast_nonneg (m l)) u₀)) (kernelMu_nonneg Ω k G)

private lemma mixedPolyBornBoundaryOp_opNorm_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    {L : ℕ} (hL : 2 ≤ L) (m : ℕ → ℕ) (σ : (l : ℕ) → Fin (m l) → Fin l → Bool)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) {n : ℕ} (hn : 1 ≤ n) :
    ‖mixedPolyBornBoundaryOp hΩ k hG L m σ u₀ n‖ ≤
      (weightedPolyNu L u₀ * weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G) *
        (weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G) ^ (n - 1) := by
  refine (norm_mixedPolyBornBoundaryOp_le hΩ k hG hL m σ u₀ n).trans_eq ?_
  rw [show (weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G) ^ n =
    (weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G) *
      (weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G) ^ (n - 1) from by
    rw [← pow_succ', Nat.sub_add_cancel hn]]
  ring

/-- Convergence of the inverse Born series for mixed `(u, \overline{u})` complex polynomial
nonlinearities (`arXiv:2410.04998`, Section 5 remark, lines 265–266). -/
theorem mixedPoly_inverseBornSeries_summable {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    {L : ℕ} (hL : 2 ≤ L) (m : ℕ → ℕ) (σ : (l : ℕ) → Fin (m l) → Fin l → Bool)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℂ) →L[ℝ] MixedPolySusceptibility Ω L m)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) (φ : C(frontier Ω × frontier Ω, ℂ))
    (hφ : ‖𝒦₁ φ‖ < mixedPolyIbsRadius Ω k G L m 𝒦₁ u₀) :
    Summable (fun j ↦
        inverseBornTerm (mixedPolyBornBoundaryOp hΩ k hG L m σ u₀) 𝒦₁ (j + 1) φ) ∧
      Summable (fun j ↦
        ‖inverseBornTerm (mixedPolyBornBoundaryOp hΩ k hG L m σ u₀) 𝒦₁ (j + 1) φ‖) ∧
      ∑' j, ‖inverseBornTerm (mixedPolyBornBoundaryOp hΩ k hG L m σ u₀) 𝒦₁ (j + 1) φ‖ <
        mixedPolyIbsErrorRadius Ω k G L m 𝒦₁ u₀ := by
  have hμ := pos_of_lt_mixedPolyIbsRadius hL hφ
  rw [mixedPolyIbsRadius_eq_ibsRadius] at hφ; rw [mixedPolyIbsErrorRadius_def]
  exact inverseBornSeries_summable (weightedPoly_nu_mu_nonneg k G hL m u₀) hμ
    (fun n hn ↦ mixedPolyBornBoundaryOp_opNorm_le hΩ k hG hL m σ u₀ hn) hφ

/-- Approximation error bound for the mixed `(u, \overline{u})` complex polynomial inverse Born
series (`arXiv:2410.04998`, Section 5 remark, lines 265–266). -/
theorem mixedPoly_inverseBornSeries_error_bound {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    {L : ℕ} (hL : 2 ≤ L) (m : ℕ → ℕ) (σ : (l : ℕ) → Fin (m l) → Fin l → Bool)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℂ) →L[ℝ] MixedPolySusceptibility Ω L m)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) (φ : C(frontier Ω × frontier Ω, ℂ))
    (hφ : ‖𝒦₁ φ‖ < mixedPolyIbsRadius Ω k G L m 𝒦₁ u₀)
    {β βtilde : MixedPolySusceptibility Ω L m}
    (hβ : HasSum (fun n ↦ mixedPolyBornBoundaryOp hΩ k hG L m σ u₀ (n + 1) (fun _ ↦ β)) φ)
    (hβtilde : βtilde = ∑' j,
      inverseBornTerm (mixedPolyBornBoundaryOp hΩ k hG L m σ u₀) 𝒦₁ (j + 1) φ)
    (hM : max ‖β‖ ‖βtilde‖ < mixedPolyIbsErrorRadius Ω k G L m 𝒦₁ u₀) :
    ‖β - βtilde‖ ≤
      (1 - (‖𝒦₁‖ * (weightedPolyNu L u₀ * weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ *
          kernelMu Ω k G)) /
        (1 - (weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ * kernelMu Ω k G) *
          max ‖β‖ ‖βtilde‖) ^ 2 +
        ‖𝒦₁‖ * (weightedPolyNu L u₀ * weightedPolyK (fun l ↦ (m l : ℝ)) L u₀ *
          kernelMu Ω k G))⁻¹ *
        ‖β - 𝒦₁ (mixedPolyBornBoundaryOp hΩ k hG L m σ u₀ 1 (fun _ ↦ β))‖ := by
  have hμ := pos_of_lt_mixedPolyIbsRadius hL hφ
  rw [mixedPolyIbsRadius_eq_ibsRadius] at hφ; rw [mixedPolyIbsErrorRadius_def] at hM
  exact inverseBornSeries_error_bound (weightedPoly_nu_mu_nonneg k G hL m u₀) hμ
    (fun n hn ↦ mixedPolyBornBoundaryOp_opNorm_le hΩ k hG hL m σ u₀ hn) hφ hβ hβtilde hM

/-- When `∀ l ∈ [2, L], m l ≤ 1`, the inverse Born series converges on the exact same real-case
radius `ibsRadius ‖𝒦₁‖ (polyNu L u₀ * polyK L u₀ * kernelMu Ω k G) (polyK L u₀ * kernelMu Ω k G)`
(`arXiv:2410.04998`, Section 5 remark, lines 265–266). -/
theorem mixedPoly_same_constants_inverseBornSeries_summable
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsL1ContinuousKernel Ω G)
    {L : ℕ} (hL : 2 ≤ L) {m : ℕ → ℕ} (hm : ∀ l ∈ Finset.Icc 2 L, m l ≤ 1)
    (σ : (l : ℕ) → Fin (m l) → Fin l → Bool)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℂ) →L[ℝ] MixedPolySusceptibility Ω L m)
    (u₀ : C(closure Ω × frontier Ω, ℂ)) (φ : C(frontier Ω × frontier Ω, ℂ))
    (hφ : ‖𝒦₁ φ‖ < ibsRadius ‖𝒦₁‖ (polyNu L u₀ * polyK L u₀ * kernelMu Ω k G)
      (polyK L u₀ * kernelMu Ω k G)) :
    Summable (fun j ↦
        inverseBornTerm (mixedPolyBornBoundaryOp hΩ k hG L m σ u₀) 𝒦₁ (j + 1) φ) ∧
      Summable (fun j ↦
        ‖inverseBornTerm (mixedPolyBornBoundaryOp hΩ k hG L m σ u₀) 𝒦₁ (j + 1) φ‖) ∧
      ∑' j, ‖inverseBornTerm (mixedPolyBornBoundaryOp hΩ k hG L m σ u₀) 𝒦₁ (j + 1) φ‖ <
        ibsErrorRadius ‖𝒦₁‖ (polyNu L u₀ * polyK L u₀ * kernelMu Ω k G)
          (polyK L u₀ * kernelMu Ω k G) := by
  have hμ : 0 < polyK L u₀ * kernelMu Ω k G := by
    rcases eq_or_lt_of_le (mul_nonneg (polyK_nonneg hL u₀) (kernelMu_nonneg Ω k G)) with h0 | hpos
    · have hr0 : ibsRadius ‖𝒦₁‖ (polyNu L u₀ * polyK L u₀ * kernelMu Ω k G)
          (polyK L u₀ * kernelMu Ω k G) = 0 := by
        rw [ibsRadius_def, ← h0, mul_zero, div_zero, zero_mul]
      rw [hr0] at hφ; linarith [norm_nonneg (𝒦₁ φ)]
    · exact hpos
  have hν : 0 ≤ polyNu L u₀ * polyK L u₀ * kernelMu Ω k G :=
    mul_nonneg (mul_nonneg (polyNu_nonneg hL u₀) (polyK_nonneg hL u₀)) (kernelMu_nonneg Ω k G)
  refine inverseBornSeries_summable hν hμ (fun n hn ↦
    (same_constants_of_multiplicity_le_one hΩ k hG hL hm σ u₀ n).2.trans_eq ?_) hφ
  rw [show (polyK L u₀ * kernelMu Ω k G) ^ n =
    (polyK L u₀ * kernelMu Ω k G) * (polyK L u₀ * kernelMu Ω k G) ^ (n - 1) from by
    rw [← pow_succ', Nat.sub_add_cancel hn]]
  ring

/-- Small-data scaling limit for mixed `(u, \overline{u})` complex polynomial nonlinearities
(`arXiv:2410.04998`, Section 5 remark, line 266): when at least one monomial term is present and
`‖𝒦₁ γ‖ * weightedPolyQ ...` remains bounded, `mixedPolyIbsRadius` tends to `+∞` as `γ → 0⁺`. -/
theorem mixedPoly_tendsto_ibsRadius_atTop
    {Ω : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (k : ℝ) (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {L : ℕ} (hL : 2 ≤ L) {m : ℕ → ℕ} (hm_pos : ∃ l ∈ Finset.Icc 2 L, 0 < m l)
    (hμ : 0 < kernelMu Ω k G) {u₀ : C(closure Ω × frontier Ω, ℂ)} (hu₀ : u₀ ≠ 0) (M_bound : ℝ)
    (𝒦₁ : ℝ → C(frontier Ω × frontier Ω, ℂ) →L[ℝ] MixedPolySusceptibility Ω L m)
    (hbound : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ‖𝒦₁ γ‖ * weightedPolyQ (fun l ↦ (m l : ℝ)) L
      (((L : ℝ) / ((L : ℝ) - 1)) * (γ * ‖u₀‖)) ≤ M_bound) :
    Tendsto (fun γ ↦ mixedPolyIbsRadius Ω k G L m (𝒦₁ γ) (γ • u₀)) (𝓝[>] 0) atTop := by
  let C_max : ℝ := max 2 ((L : ℝ) * kernelMu Ω k G * M_bound)
  let δ₀ : ℝ := (1 / 2 : ℝ) * (Real.sqrt (16 * C_max ^ 2 + 1) - 4 * C_max)
  have hδ₀ : 0 < δ₀ := mul_pos (by norm_num) (sub_pos.mpr
    (Real.lt_sqrt_of_sq_lt (by nlinarith [le_max_left 2 ((L : ℝ) * kernelMu Ω k G * M_bound)])))
  let C_K : ℝ := (∑ l ∈ Finset.Icc 2 L,
    (m l : ℝ) * ((L : ℝ) ^ l / ((L : ℝ) - 1) ^ (l - 1)) * ‖u₀‖ ^ (l - 2)) * ‖u₀‖
  have hCK_pos : 0 < C_K := by
    obtain ⟨l₀, hl₀, hml₀⟩ := hm_pos
    exact mul_pos (Finset.sum_pos' (fun l _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg (m l))
      (div_nonneg (pow_nonneg (Nat.cast_nonneg L) l) (pow_nonneg (sub_one_pos' hL).le _)))
      (pow_nonneg (norm_nonneg u₀) _)) ⟨l₀, hl₀, mul_pos (mul_pos (Nat.cast_pos.mpr hml₀)
      (div_pos (pow_pos (Nat.cast_pos.mpr (by omega)) l₀) (pow_pos (sub_one_pos' hL) _)))
      (pow_pos (norm_pos_iff.mpr hu₀) _)⟩) (norm_pos_iff.mpr hu₀)
  rw [Filter.tendsto_atTop]; intro R
  let R' : ℝ := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le one_pos (le_max_right R 1)
  have hγ_max : 0 < min 1 (δ₀ / (R' * C_K * kernelMu Ω k G)) :=
    lt_min one_pos (div_pos hδ₀ (mul_pos (mul_pos hR' hCK_pos) hμ))
  filter_upwards [Ioo_mem_nhdsGT hγ_max, hbound] with γ hγ_Ioo hγ_bd
  have hγ0 : 0 < γ := hγ_Ioo.1
  have hγ1 : γ ≤ 1 := (le_of_lt hγ_Ioo.2).trans (min_le_left _ _)
  have hγ_R' : γ ≤ δ₀ / (R' * C_K * kernelMu Ω k G) :=
    (le_of_lt hγ_Ioo.2).trans (min_le_right _ _)
  have hnorm_γ : ‖γ • u₀‖ = γ * ‖u₀‖ := by rw [norm_smul, Real.norm_of_nonneg hγ0.le]
  have hCγ_le : mixedPolyIbsC Ω k G L m (𝒦₁ γ) (γ • u₀) ≤ C_max := by
    rw [mixedPolyIbsC_eq Ω k G hL, hnorm_γ]
    refine max_le (le_max_left 2 _) (le_trans ?_ (le_max_right 2 _))
    calc ‖𝒦₁ γ‖ * ((L : ℝ) * weightedPolyQ (fun l ↦ (m l : ℝ)) L
          (((L : ℝ) / ((L : ℝ) - 1)) * (γ * ‖u₀‖)) * kernelMu Ω k G)
        = (L : ℝ) * kernelMu Ω k G * (‖𝒦₁ γ‖ * weightedPolyQ (fun l ↦ (m l : ℝ)) L
            (((L : ℝ) / ((L : ℝ) - 1)) * (γ * ‖u₀‖))) := by ring
      _ ≤ (L : ℝ) * kernelMu Ω k G * M_bound :=
          mul_le_mul_of_nonneg_left hγ_bd (mul_nonneg (Nat.cast_nonneg L) hμ.le)
  have hCγ_nn : 0 ≤ mixedPolyIbsC Ω k G L m (𝒦₁ γ) (γ • u₀) := by
    rw [mixedPolyIbsC_def, ibsC_def]; exact le_trans (by norm_num) (le_max_left 2 _)
  have hnum_ge : 2 * δ₀ ≤ Real.sqrt (16 * (mixedPolyIbsC Ω k G L m (𝒦₁ γ) (γ • u₀)) ^ 2 + 1) -
      4 * mixedPolyIbsC Ω k G L m (𝒦₁ γ) (γ • u₀) := by
    set Cγ := mixedPolyIbsC Ω k G L m (𝒦₁ γ) (γ • u₀)
    have hidγ : (Real.sqrt (16 * Cγ ^ 2 + 1) - 4 * Cγ) *
        (Real.sqrt (16 * Cγ ^ 2 + 1) + 4 * Cγ) = 1 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ 16 * Cγ ^ 2 + 1); nlinarith
    have hidm : (Real.sqrt (16 * C_max ^ 2 + 1) - 4 * C_max) *
        (Real.sqrt (16 * C_max ^ 2 + 1) + 4 * C_max) = 1 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ 16 * C_max ^ 2 + 1); nlinarith
    have h_inv_le := one_div_le_one_div_of_le
      (by positivity : 0 < Real.sqrt (16 * Cγ ^ 2 + 1) + 4 * Cγ)
      (add_le_add (Real.sqrt_le_sqrt (by nlinarith : 16 * Cγ ^ 2 + 1 ≤ 16 * C_max ^ 2 + 1))
        (by linarith : 4 * Cγ ≤ 4 * C_max))
    rw [← eq_one_div_of_mul_eq_one_left hidm, ← eq_one_div_of_mul_eq_one_left hidγ] at h_inv_le
    dsimp only [δ₀]; linarith
  have hK_le : weightedPolyK (fun l ↦ (m l : ℝ)) L (γ • u₀) ≤ C_K * γ := by
    have h_norm_le : ‖γ • u₀‖ ≤ ‖u₀‖ := by
      rw [hnorm_γ]; exact (mul_le_mul_of_nonneg_right hγ1 (norm_nonneg u₀)).trans_eq (one_mul _)
    exact (weightedPolyK_le_mul_norm hL (fun l _ ↦ Nat.cast_nonneg (m l)) h_norm_le).trans_eq
      (by rw [hnorm_γ]; dsimp only [C_K]; ring)
  have hK_pos : 0 < weightedPolyK (fun l ↦ (m l : ℝ)) L (γ • u₀) :=
    weightedPolyK_pos hL (fun l _ ↦ Nat.cast_nonneg (m l))
      (by obtain ⟨l₀, hl₀, hml₀⟩ := hm_pos; exact ⟨l₀, hl₀, Nat.cast_pos.mpr hml₀⟩)
      (smul_ne_zero hγ0.ne' hu₀)
  have h_recip : 1 / (2 * (C_K * γ * kernelMu Ω k G)) ≤
      1 / (2 * weightedPolyK (fun l ↦ (m l : ℝ)) L (γ • u₀) * kernelMu Ω k G) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [hK_le, hμ])
  have hR'_le : R ≤ δ₀ / (γ * C_K * kernelMu Ω k G) := by
    have h1 := (le_div_iff₀ (mul_pos (mul_pos hR' hCK_pos) hμ)).mp hγ_R'
    exact (le_max_left R 1).trans ((le_div_iff₀ (mul_pos (mul_pos hγ0 hCK_pos) hμ)).mpr
      (by linarith))
  calc R ≤ δ₀ / (γ * C_K * kernelMu Ω k G) := hR'_le
    _ = (1 / (2 * (C_K * γ * kernelMu Ω k G))) * (2 * δ₀) := by
          field_simp [hγ0.ne', hCK_pos.ne', hμ.ne']
    _ ≤ (1 / (2 * weightedPolyK (fun l ↦ (m l : ℝ)) L (γ • u₀) * kernelMu Ω k G)) *
          (Real.sqrt (16 * (mixedPolyIbsC Ω k G L m (𝒦₁ γ) (γ • u₀)) ^ 2 + 1) -
            4 * mixedPolyIbsC Ω k G L m (𝒦₁ γ) (γ • u₀)) :=
          mul_le_mul h_recip hnum_ge (by positivity) (by positivity)
    _ = mixedPolyIbsRadius Ω k G L m (𝒦₁ γ) (γ • u₀) :=
          (mixedPolyIbsRadius_def Ω k G L m (𝒦₁ γ) (γ • u₀)).symm

end MixedComplexIBS

end

end Papers.arxiv_2410_04998
