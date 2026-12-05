module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungcheol Shin, Myungjoo Kang,
   "Decomposition of one-layer neural networks via the infinite sum of reproducing kernel Banach
   spaces", arXiv:2409.18132, https://arxiv.org/abs/2409.18132. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.MutuallySingularFamily
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2409_18132.Compatibility
public import Papers.arxiv_2409_18132.IntegralRKBS

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.TietzeExtension

/-!
# Infinite-Sum Decomposition of the Integral RKBS and Inclusion Relations

This module formalizes under standard Lean axioms the main decomposition theorem for the integral
reproducing kernel Banach space $\mathcal{F}_\sigma(\mathcal{X}, \Omega)$ of one-layer neural
networks and its inclusion relations with finite-sum reproducing kernel Hilbert and Banach spaces
from Seungcheol Shin and Myungjoo Kang, *Decomposition of one-layer neural networks via the
infinite sum of reproducing kernel Banach spaces* (`arXiv:2409.18132`, §4.2 and §5.1):

1. **Main decomposition theorem**: uniform $\ell^\infty$ evaluation bounds
   `memℓp_pNormRKBSOne_evalCLM_top`, pullback triple `overlineTriple`, coordinate identification
   `overlineTriple_coordTriple`, quotient Banach isomorphisms `integralRKBSQuotientDirectSumEquiv`
   and `overlineQuotientSumRKBSOneEquiv`, identity decomposition
   `integralRKBS_eq_sumRKBSOne_pNormRKBSOne`, and Zorn existence of decompositions into separable
   $1$-norm RKBSs (`exists_maximalSingular_sumRKBSOne_eq_integralRKBS`).
2. **Finite-sum RKHS and multiple-kernel inclusion**: `memℓp_evalCLM_of_finite`, Hilbert structure
   on `finiteSumPNormRKBSTwo` via $(\ker \mathcal{S})^\perp$ with `sumPNormKernel`,
   `sumPNormKernelSection`, and `inner_sumPNormKernelSection`, Zorn-extension proof of
   `finiteSumPNormRKBSTwo_toSubmodule_le_integralRKBS_of_mutuallySingular` with $\sqrt{n}$ norm
   bound, and general $1 \le p < \infty$ finite-sum inclusions.
3. **Parameter-space extension via Tietze extension**: grid nodes `gridPointUnitInterval`,
   continuous extension `extendedActivation` (`extendedActivation_apply_gridPoint`), slice measures
   `paramSliceMeasure` ($\pi \otimes \delta_r$) and `isMutuallySingularIndexed_paramSliceMeasure`,
   contractive slice embeddings, and `sumRKBS_pNormRKBSTwo_le_integralRKBS_extendedActivation`.
4. **Union characterization and ReLU benchmark**: the Spek et al. union identity
   `coe_integralRKBS_toSubmodule_eq_iUnion_pNormRKBS` ($1 \le p < \infty$), and a concrete
   benchmark decomposing the ReLU integral RKBS on `unitInterval` into uncountably many separable
   $1$-norm RKBS summands containing distinct diffuse Lebesgue and atomic Dirac components.

## Main declarations

- `Papers.arxiv_2409_18132.memℓp_pNormRKBSOne_evalCLM_top`,
  `Papers.arxiv_2409_18132.overlineTriple`,
  `Papers.arxiv_2409_18132.overlineTriple_coordTriple`,
  `Papers.arxiv_2409_18132.integralRKBSQuotientDirectSumEquiv`,
  `Papers.arxiv_2409_18132.overlineQuotientSumRKBSOneEquiv`,
  `Papers.arxiv_2409_18132.integralRKBS_eq_sumRKBSOne_pNormRKBSOne`,
  `Papers.arxiv_2409_18132.integralRKBS_identical_sumRKBSOne_pNormRKBSOne`,
  `Papers.arxiv_2409_18132.integralRKBS_eq_sumRKBSOne_of_isMaximalMutuallySingularProbFamily`,
  `Papers.arxiv_2409_18132.exists_maximalSingular_sumRKBSOne_eq_integralRKBS`
- `Papers.arxiv_2409_18132.memℓp_evalCLM_of_finite`,
  `Papers.arxiv_2409_18132.finiteSumPNormRKBSTwo`,
  `Papers.arxiv_2409_18132.instInnerProductSpaceFiniteSumPNormRKBSTwo`,
  `Papers.arxiv_2409_18132.sumPNormKernel`, `Papers.arxiv_2409_18132.sumPNormKernelSection`,
  `Papers.arxiv_2409_18132.inner_sumPNormKernelSection`,
  `Papers.arxiv_2409_18132.finiteSumPNormRKBSTwo_toSubmodule_le_integralRKBS_of_mutuallySingular`,
  `Papers.arxiv_2409_18132.sumRKBS_pNormRKBS_toSubmodule_le_integralRKBS`
- `Papers.arxiv_2409_18132.gridPointUnitInterval`,
  `Papers.arxiv_2409_18132.gridPointUnitInterval_injective`,
  `Papers.arxiv_2409_18132.extendedActivation`,
  `Papers.arxiv_2409_18132.extendedActivation_apply_gridPoint`,
  `Papers.arxiv_2409_18132.paramSliceMeasure`,
  `Papers.arxiv_2409_18132.isMutuallySingularIndexed_paramSliceMeasure`,
  `Papers.arxiv_2409_18132.pNormRKBS_toSubmodule_le_paramSliceMeasure_of_extends`,
  `Papers.arxiv_2409_18132.sumRKBS_pNormRKBSTwo_le_integralRKBS_of_extends`,
  `Papers.arxiv_2409_18132.sumRKBS_pNormRKBSTwo_le_integralRKBS_extendedActivation`
- `Papers.arxiv_2409_18132.coe_integralRKBS_toSubmodule_eq_iUnion_pNormRKBS`,
  `Papers.arxiv_2409_18132.exists_relu_unitInterval_maximalSingular_decomposition`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.18132`):
- §4.2, `\label{remark.RKBS set equality}`
  (lines 669–736): `memℓp_pNormRKBSOne_evalCLM_top`, `overlineTriple`, `overlineTriple_coordTriple`,
  `integralRKBSQuotientDirectSumEquiv`, `overlineQuotientSumRKBSOneEquiv`,
  `integralRKBS_eq_sumRKBSOne_pNormRKBSOne`, `exists_maximalSingular_sumRKBSOne_eq_integralRKBS`.
- §5.1, `\label{prop. multiple kernel method contained in integral RKBS}` (lines 739–793):
  `memℓp_evalCLM_of_finite`, `finiteSumPNormRKBSTwo`, `sumPNormKernel`, `sumPNormKernelSection`,
  `inner_sumPNormKernelSection`,
  `finiteSumPNormRKBSTwo_toSubmodule_le_integralRKBS_of_mutuallySingular`.
- §5.1, `\label{prop. parameter space extension can be embedded in integral RKBS}` and Remark 5.3
  (lines 795–869): `gridPointUnitInterval`, `extendedActivation`, `paramSliceMeasure`,
  `isMutuallySingularIndexed_paramSliceMeasure`,
  `sumRKBS_pNormRKBSTwo_le_integralRKBS_extendedActivation`,
  `coe_integralRKBS_toSubmodule_eq_iUnion_pNormRKBS`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2409_18132

/-! ### 1. Decomposition of the Integral RKBS into `1`-Norm RKBSs -/

section MainDecomposition

variable {X Ω : Type*} [MetricSpace X]
  [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

/-- Under any Borel probability measure `π` on compact metric `Ω`, `continuousToLp` is contractive.
-/
theorem norm_continuousToLp_le {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (π : ProbabilityMeasure Ω) (g : C(Ω, ℝ)) :
    ‖continuousToLp (ν := (π : Measure Ω)) (q := q) g‖ ≤ ‖g‖ := by
  rw [continuousToLp_def]
  have huniv : measureUnivNNReal (π : Measure Ω) = 1 := by ext; simp [measureUnivNNReal]
  calc ‖ContinuousMap.toLp q (π : Measure Ω) ℝ g‖
      ≤ ‖(ContinuousMap.toLp q (π : Measure Ω) ℝ : C(Ω, ℝ) →L[ℝ] Lp ℝ q (π : Measure Ω))‖ *
          ‖g‖ := (ContinuousMap.toLp q (π : Measure Ω) ℝ).le_opNorm g
    _ ≤ (measureUnivNNReal (π : Measure Ω) ^ q.toReal⁻¹ : ℝ≥0) * ‖g‖ :=
        mul_le_mul_of_nonneg_right (ContinuousMap.toLp_norm_le (π : Measure Ω)) (norm_nonneg g)
    _ = ‖g‖ := by rw [huniv, NNReal.one_rpow, NNReal.coe_one, one_mul]

/-- Dual-norm bound $\lVert \psi(x) \rVert_{(L^p(\pi))^*} \le \lVert \sigma(x, \cdot) \rVert$
(`1 ≤ p < ∞`). -/
theorem norm_pNormFeatureMap_le_curry (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) (x : X) :
    ‖pNormFeatureMap σ π p q hp x‖ ≤ ‖σ.curry x‖ := by
  rw [pNormFeatureMap_def, LinearIsometryEquiv.norm_map]; exact norm_continuousToLp_le π (σ.curry x)

/-- Evaluation-functional norm bound
$\lVert \mathrm{ev}_x \rVert_{(\mathcal{L}_\sigma^p(\pi))^*} \le \lVert \sigma(x, \cdot) \rVert$
(`1 ≤ p < ∞`). -/
theorem norm_pNormRKBS_evalCLM_le_curry (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) (x : X) :
    ‖(pNormRKBS σ π p q hp).evalCLM x‖ ≤ ‖σ.curry x‖ := by
  rw [pNormRKBS_def]
  exact ((pNormRKBSTriple σ π p q hp).norm_evalCLM_le x).trans
    (by rw [pNormRKBSTriple_featureMap]; exact norm_pNormFeatureMap_le_curry σ π p q hp x)

/-- Evaluation-functional norm bound on $\mathcal{L}_\sigma^1(\pi)$. -/
theorem norm_pNormRKBSOne_evalCLM_le_curry (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (x : X) :
    ‖(pNormRKBSOne σ π).evalCLM x‖ ≤ ‖σ.curry x‖ := by
  rw [pNormRKBSOne_def]; exact norm_pNormRKBS_evalCLM_le_curry σ π 1 ∞ ENNReal.one_ne_top x

/-- Uniform $\ell^\infty$-boundedness of pointwise evaluation functionals across any indexed family
of $1$-norm RKBSs $\{\mathcal{L}_\sigma^1(\mu_i)\}_{i \in I}$ at every `x : X`. -/
theorem memℓp_pNormRKBSOne_evalCLM_top {ι : Type*} (σ : C(X × Ω, ℝ))
    (μ : ι → ProbabilityMeasure Ω) (x : X) :
    Memℓp (fun i ↦ (pNormRKBSOne σ (μ i)).evalCLM x) ∞ :=
  memℓp_infty ⟨‖σ.curry x‖, by
    rintro _ ⟨i, rfl⟩; exact norm_pNormRKBSOne_evalCLM_le_curry σ (μ i) x⟩

section CompactInputUniformBound

variable [CompactSpace X]

/-- Uniform evaluation bound $\lVert \mathrm{ev}_x \rVert_{(\mathcal{L}_\sigma^p(\pi))^*} \le
\lVert \sigma \rVert$ over compact input space `X` (`1 ≤ p < ∞`). -/
theorem norm_pNormRKBS_evalCLM_le (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) (x : X) :
    ‖(pNormRKBS σ π p q hp).evalCLM x‖ ≤ ‖σ‖ :=
  (norm_pNormRKBS_evalCLM_le_curry σ π p q hp x).trans <|
    ContinuousMap.norm_le _ (norm_nonneg σ) |>.mpr fun w ↦ by
      simpa only [ContinuousMap.curry_apply] using σ.norm_coe_le_norm (x, w)

/-- Uniform evaluation bound $\lVert \mathrm{ev}_x \rVert_{(\mathcal{L}_\sigma^1(\pi))^*} \le
\lVert \sigma \rVert$ over compact input space `X`. -/
theorem norm_pNormRKBSOne_evalCLM_le (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (x : X) :
    ‖(pNormRKBSOne σ π).evalCLM x‖ ≤ ‖σ‖ := by
  rw [pNormRKBSOne_def]; exact norm_pNormRKBS_evalCLM_le σ π 1 ∞ ENNReal.one_ne_top x

end CompactInputUniformBound

/-- Direct-sum RKBS triple
$\overline{\mathcal{B}} = (\bigoplus_{i \in I}^1 L^1(\mu_i), \overline{\psi}, \overline{A})$
pulled back from `integralRKBSTriple σ` along `MeasureTheory.radonL1DirectSumEquiv μ hμ`. -/
@[expose]
def overlineTriple {ι : Type*} (σ : C(X × Ω, ℝ)) (μ : ι → ProbabilityMeasure Ω)
    (hμ : IsMaximalMutuallySingularIndexed μ) :
    RKBSTriple X (lp (fun i ↦ Lp ℝ 1 (μ i : Measure Ω)) 1) :=
  (integralRKBSTriple σ).pullbackIso (radonL1DirectSumEquiv μ hμ)

theorem overlineTriple_def {ι : Type*} (σ : C(X × Ω, ℝ)) (μ : ι → ProbabilityMeasure Ω)
    (hμ : IsMaximalMutuallySingularIndexed μ) :
    overlineTriple σ μ hμ =
      (integralRKBSTriple σ).pullbackIso (radonL1DirectSumEquiv μ hμ) := by rfl

@[simp, grind =]
theorem overlineTriple_featureMap_apply {ι : Type*} (σ : C(X × Ω, ℝ))
    (μ : ι → ProbabilityMeasure Ω) (hμ : IsMaximalMutuallySingularIndexed μ)
    (x : X) (f : lp (fun i ↦ Lp ℝ 1 (μ i : Measure Ω)) 1) :
    (overlineTriple σ μ hμ).featureMap x f =
      signedRieszMarkovEquiv.symm (radonL1DirectSumEquiv μ hμ f) (σ.curry x) := by
  rw [overlineTriple_def, RKBSTriple.pullbackIso_featureMap_apply,
    integralRKBSTriple_featureMap, integralFeatureMap_apply]

@[grind =]
theorem overlineTriple_rkbsMap_apply {ι : Type*} (σ : C(X × Ω, ℝ))
    (μ : ι → ProbabilityMeasure Ω) (hμ : IsMaximalMutuallySingularIndexed μ)
    (f : lp (fun i ↦ Lp ℝ 1 (μ i : Measure Ω)) 1) (x : X) :
    (overlineTriple σ μ hμ).rkbsMap f x =
      signedRieszMarkovEquiv.symm (radonL1DirectSumEquiv μ hμ f) (σ.curry x) := by
  rw [RKBSTriple.rkbsMap_apply, overlineTriple_featureMap_apply]

/-- Series representation
$\overline{\psi}(x)((f_i)_{i \in I}) = \sum_{i \in I} \int_\Omega \sigma(x, w) f_i(w)\,d\mu_i(w)$.
-/
theorem overlineTriple_featureMap_eq_tsum {ι : Type*} (σ : C(X × Ω, ℝ))
    (μ : ι → ProbabilityMeasure Ω) (hμ : IsMaximalMutuallySingularIndexed μ)
    (x : X) (f : lp (fun i ↦ Lp ℝ 1 (μ i : Measure Ω)) 1) :
    (overlineTriple σ μ hμ).featureMap x f =
      ∑' i, ∫ w, σ (x, w) * f i w ∂(μ i : Measure Ω) := by
  rw [overlineTriple_featureMap_apply, signedRieszMarkovEquiv_symm_radonL1DirectSumEquiv_apply]; rfl

/-- **Exact coordinate identification**: for each `i : ι`, `(overlineTriple σ μ hμ).coordTriple i`
equals `pNormRKBSTripleOne σ (μ i)`. -/
@[simp, grind =]
theorem overlineTriple_coordTriple {ι : Type*} (σ : C(X × Ω, ℝ))
    (μ : ι → ProbabilityMeasure Ω) (hμ : IsMaximalMutuallySingularIndexed μ) (i : ι) :
    (overlineTriple σ μ hμ).coordTriple i = pNormRKBSTripleOne σ (μ i) := by
  classical
  ext x h
  rw [RKBSTriple.coordTriple_featureMap_apply, overlineTriple_featureMap_apply,
    radonL1DirectSumEquiv_single, signedRieszMarkovEquiv_symm_iotaLp,
    pNormRKBSTripleOne_def, pNormRKBSTriple_featureMap, pNormFeatureMap_apply]; rfl

/-- Quotient Banach isometric isomorphism
$\mathcal{F}_\sigma(\mathcal{X}, \Omega) \simeq_{\ell i} \mathcal{M}(\Omega) / \ker A$. -/
def integralRKBSQuotientEquiv (σ : C(X × Ω, ℝ)) :
    integralRKBS σ ≃ₗᵢ[ℝ]
      (RadonSignedMeasure Ω ⧸ LinearMap.ker (integralRKBSTriple σ).rkbsMap) :=
  ((integralRKBS σ).isoOfEq (integralRKBS_def σ)).trans (integralRKBSTriple σ).quotientEquiv.symm

@[simp, grind =]
theorem coe_integralRKBSQuotientEquiv_symm_mk (σ : C(X × Ω, ℝ)) (ν : RadonSignedMeasure Ω) :
    ((integralRKBSQuotientEquiv σ).symm (Submodule.Quotient.mk ν) : X → ℝ) =
      (integralRKBSTriple σ).rkbsMap ν := by rfl

/-- Quotient Banach isometric isomorphism $\mathcal{M}(\Omega) / \ker A \simeq_{\ell i}
(\bigoplus_{i \in I}^1 L^1(\mu_i)) / \ker \overline{A}$. -/
def radonQuotientOverlineQuotientEquiv {ι : Type*} (σ : C(X × Ω, ℝ))
    (μ : ι → ProbabilityMeasure Ω) (hμ : IsMaximalMutuallySingularIndexed μ) :
    (RadonSignedMeasure Ω ⧸ LinearMap.ker (integralRKBSTriple σ).rkbsMap) ≃ₗᵢ[ℝ]
      (lp (fun i ↦ Lp ℝ 1 (μ i : Measure Ω)) 1 ⧸
        LinearMap.ker (overlineTriple σ μ hμ).rkbsMap) :=
  ((integralRKBSTriple σ).pullbackQuotientEquiv (radonL1DirectSumEquiv μ hμ)).symm

@[simp, grind =]
theorem radonQuotientOverlineQuotientEquiv_mk {ι : Type*} (σ : C(X × Ω, ℝ))
    (μ : ι → ProbabilityMeasure Ω) (hμ : IsMaximalMutuallySingularIndexed μ)
    (ν : RadonSignedMeasure Ω) :
    radonQuotientOverlineQuotientEquiv σ μ hμ (Submodule.Quotient.mk ν) =
      Submodule.Quotient.mk ((radonL1DirectSumEquiv μ hμ).symm ν) :=
  (integralRKBSTriple σ).pullbackQuotientEquiv_symm_mk (radonL1DirectSumEquiv μ hμ) ν

/-- Composed quotient Banach isometric isomorphism
$\mathcal{F}_\sigma(\mathcal{X}, \Omega) \simeq_{\ell i}
(\bigoplus_{i \in I}^1 L^1(\mu_i)) / \ker \overline{A}$. -/
def integralRKBSQuotientDirectSumEquiv {ι : Type*} (σ : C(X × Ω, ℝ))
    (μ : ι → ProbabilityMeasure Ω) (hμ : IsMaximalMutuallySingularIndexed μ) :
    integralRKBS σ ≃ₗᵢ[ℝ]
      (lp (fun i ↦ Lp ℝ 1 (μ i : Measure Ω)) 1 ⧸
        LinearMap.ker (overlineTriple σ μ hμ).rkbsMap) :=
  (integralRKBSQuotientEquiv σ).trans (radonQuotientOverlineQuotientEquiv σ μ hμ)

@[simp, grind =]
theorem coe_integralRKBSQuotientDirectSumEquiv_symm_mk {ι : Type*} (σ : C(X × Ω, ℝ))
    (μ : ι → ProbabilityMeasure Ω) (hμ : IsMaximalMutuallySingularIndexed μ)
    (f : lp (fun i ↦ Lp ℝ 1 (μ i : Measure Ω)) 1) :
    ((integralRKBSQuotientDirectSumEquiv σ μ hμ).symm (Submodule.Quotient.mk f) : X → ℝ) =
      (overlineTriple σ μ hμ).rkbsMap f := by
  change ((integralRKBSQuotientEquiv σ).symm
    ((radonQuotientOverlineQuotientEquiv σ μ hμ).symm (Submodule.Quotient.mk f)) : X → ℝ) = _
  have hsymm : (radonQuotientOverlineQuotientEquiv σ μ hμ).symm (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (radonL1DirectSumEquiv μ hμ f) :=
    (integralRKBSTriple σ).pullbackQuotientEquiv_mk (radonL1DirectSumEquiv μ hμ) f
  rw [hsymm, coe_integralRKBSQuotientEquiv_symm_mk]; rfl

/-- Quotient Banach isometric isomorphism $(\bigoplus_{i \in I}^1 L^1(\mu_i)) / \ker \overline{A}
\simeq_{\ell i} \sum_{i \in I} \mathcal{L}_\sigma^1(\mu_i)$. -/
def overlineQuotientSumRKBSOneEquiv {ι : Type*} (σ : C(X × Ω, ℝ))
    (μ : ι → ProbabilityMeasure Ω) (hμ : IsMaximalMutuallySingularIndexed μ) :
    (lp (fun i ↦ Lp ℝ 1 (μ i : Measure Ω)) 1 ⧸
      LinearMap.ker (overlineTriple σ μ hμ).rkbsMap) ≃ₗᵢ[ℝ]
      sumRKBSOne (fun i ↦ pNormRKBSOne σ (μ i)) (memℓp_pNormRKBSOne_evalCLM_top σ μ) :=
  (overlineTriple σ μ hμ).quotientSumRKBSOneEquiv.trans <|
    RKBS.isoOfEq <| sumRKBSOne_congr _ _ fun i ↦ by
      rw [overlineTriple_coordTriple, pNormRKBSOne_def, pNormRKBSTripleOne_def, pNormRKBS_def]

@[simp, grind =]
theorem coe_overlineQuotientSumRKBSOneEquiv_mk {ι : Type*} (σ : C(X × Ω, ℝ))
    (μ : ι → ProbabilityMeasure Ω) (hμ : IsMaximalMutuallySingularIndexed μ)
    (f : lp (fun i ↦ Lp ℝ 1 (μ i : Measure Ω)) 1) :
    (overlineQuotientSumRKBSOneEquiv σ μ hμ (Submodule.Quotient.mk f) : X → ℝ) =
      (overlineTriple σ μ hμ).rkbsMap f := by rfl

/-- **Main Decomposition of the Integral RKBS (exact equality)**: for any maximal mutually singular
indexed family `μ : ι → ProbabilityMeasure Ω`, `integralRKBS σ` equals
$\sum_{i \in I} \mathcal{L}_\sigma^1(\mu_i)$ in both function space and norm. -/
theorem integralRKBS_eq_sumRKBSOne_pNormRKBSOne {ι : Type*} (σ : C(X × Ω, ℝ))
    (μ : ι → ProbabilityMeasure Ω) (hμ : IsMaximalMutuallySingularIndexed μ) :
    integralRKBS σ =
      sumRKBSOne (fun i ↦ pNormRKBSOne σ (μ i)) (memℓp_pNormRKBSOne_evalCLM_top σ μ) := by
  calc integralRKBS σ
      = (integralRKBSTriple σ).toRKBS := integralRKBS_def σ
    _ = (overlineTriple σ μ hμ).toRKBS := by
          rw [overlineTriple_def, RKBSTriple.pullbackIso_toRKBS]
    _ = sumRKBSOne (fun i ↦ ((overlineTriple σ μ hμ).coordTriple i).toRKBS)
          ((overlineTriple σ μ hμ).memℓp_coordTriple_evalCLM ∞ ENNReal.one_ne_top) :=
          (overlineTriple σ μ hμ).toRKBS_eq_sumRKBSOne_coordTriple
    _ = sumRKBSOne (fun i ↦ pNormRKBSOne σ (μ i)) (memℓp_pNormRKBSOne_evalCLM_top σ μ) :=
          sumRKBSOne_congr _ _ fun i ↦ by
            rw [overlineTriple_coordTriple, pNormRKBSOne_def, pNormRKBSTripleOne_def, pNormRKBS_def]

/-- **Main Decomposition of the Integral RKBS (`RKBS.Identical` form)**:
$\mathcal{F}_\sigma(\mathcal{X}, \Omega) \underset{\mathcal{B}}{\equiv}
\sum_{i \in I} \mathcal{L}_\sigma^1(\mu_i)$. -/
theorem integralRKBS_identical_sumRKBSOne_pNormRKBSOne {ι : Type*} (σ : C(X × Ω, ℝ))
    (μ : ι → ProbabilityMeasure Ω) (hμ : IsMaximalMutuallySingularIndexed μ) :
    (integralRKBS σ).Identical
      (sumRKBSOne (fun i ↦ pNormRKBSOne σ (μ i)) (memℓp_pNormRKBSOne_evalCLM_top σ μ)) :=
  RKBS.identical_iff_eq.mpr (integralRKBS_eq_sumRKBSOne_pNormRKBSOne σ μ hμ)

/-- Identity-on-functions linear isometric isomorphism between `integralRKBS σ` and
`sumRKBSOne (fun i ↦ pNormRKBSOne σ (μ i)) _`. -/
def integralRKBSIsoSumRKBSOne {ι : Type*} (σ : C(X × Ω, ℝ))
    (μ : ι → ProbabilityMeasure Ω) (hμ : IsMaximalMutuallySingularIndexed μ) :
    integralRKBS σ ≃ₗᵢ[ℝ]
      sumRKBSOne (fun i ↦ pNormRKBSOne σ (μ i)) (memℓp_pNormRKBSOne_evalCLM_top σ μ) :=
  (integralRKBS σ).isoOfEq (integralRKBS_eq_sumRKBSOne_pNormRKBSOne σ μ hμ)

@[simp, grind =]
theorem coe_integralRKBSIsoSumRKBSOne {ι : Type*} (σ : C(X × Ω, ℝ))
    (μ : ι → ProbabilityMeasure Ω) (hμ : IsMaximalMutuallySingularIndexed μ)
    (f : integralRKBS σ) :
    (integralRKBSIsoSumRKBSOne σ μ hμ f : X → ℝ) = (f : X → ℝ) := by rfl

/-- Set-indexed specialization of the integral RKBS decomposition for any maximal mutually singular
set `F : Set (ProbabilityMeasure Ω)`. -/
theorem integralRKBS_eq_sumRKBSOne_of_isMaximalMutuallySingularProbFamily (σ : C(X × Ω, ℝ))
    (F : Set (ProbabilityMeasure Ω)) (hF : IsMaximalMutuallySingularProbFamily F) :
    integralRKBS σ =
      sumRKBSOne (fun μ : F ↦ pNormRKBSOne σ μ.1)
        (memℓp_pNormRKBSOne_evalCLM_top σ (Subtype.val : F → ProbabilityMeasure Ω)) :=
  integralRKBS_eq_sumRKBSOne_pNormRKBSOne σ (Subtype.val : F → ProbabilityMeasure Ω)
    (isMaximalMutuallySingularIndexed_subtypeVal_iff.mpr hF)

/-- `RKBS.Identical` form of `integralRKBS_eq_sumRKBSOne_of_isMaximalMutuallySingularProbFamily`. -/
theorem integralRKBS_identical_sumRKBSOne_of_isMaximalMutuallySingularProbFamily (σ : C(X × Ω, ℝ))
    (F : Set (ProbabilityMeasure Ω)) (hF : IsMaximalMutuallySingularProbFamily F) :
    (integralRKBS σ).Identical
      (sumRKBSOne (fun μ : F ↦ pNormRKBSOne σ μ.1)
        (memℓp_pNormRKBSOne_evalCLM_top σ (Subtype.val : F → ProbabilityMeasure Ω))) :=
  RKBS.identical_iff_eq.mpr
    (integralRKBS_eq_sumRKBSOne_of_isMaximalMutuallySingularProbFamily σ F hF)

/-- **Unconditional Zorn decomposition of the integral RKBS into separable $1$-norm RKBSs**. -/
theorem exists_maximalSingular_sumRKBSOne_eq_integralRKBS (σ : C(X × Ω, ℝ)) :
    ∃ F : Set (ProbabilityMeasure Ω),
      IsMaximalMutuallySingularProbFamily F ∧
      (∀ μ : F, TopologicalSpace.SeparableSpace (pNormRKBSOne σ μ.1)) ∧
      integralRKBS σ =
        sumRKBSOne (fun μ : F ↦ pNormRKBSOne σ μ.1)
          (memℓp_pNormRKBSOne_evalCLM_top σ (Subtype.val : F → ProbabilityMeasure Ω)) := by
  obtain ⟨F, hF⟩ := exists_isMaximalMutuallySingularProbFamily Ω
  exact ⟨F, hF, fun μ ↦ separableSpace_pNormRKBSOne σ μ.1,
    integralRKBS_eq_sumRKBSOne_of_isMaximalMutuallySingularProbFamily σ F hF⟩

/-- When `Ω` is uncountable, every maximal mutually singular decomposition of `integralRKBS σ`
consists of uncountably (hence infinitely) many separable $1$-norm RKBS summands. -/
theorem exists_uncountable_maximalSingular_sumRKBSOne_eq_integralRKBS
    (huniv : ¬ (Set.univ : Set Ω).Countable) (σ : C(X × Ω, ℝ)) :
    ∃ F : Set (ProbabilityMeasure Ω),
      IsMaximalMutuallySingularProbFamily F ∧ ¬ F.Countable ∧
      (∀ μ : F, TopologicalSpace.SeparableSpace (pNormRKBSOne σ μ.1)) ∧
      integralRKBS σ =
        sumRKBSOne (fun μ : F ↦ pNormRKBSOne σ μ.1)
          (memℓp_pNormRKBSOne_evalCLM_top σ (Subtype.val : F → ProbabilityMeasure Ω)) := by
  obtain ⟨F, hF, hsep, heq⟩ := exists_maximalSingular_sumRKBSOne_eq_integralRKBS σ
  exact ⟨F, hF, fun hFc ↦ not_isMaximalMutuallySingularProbFamily_of_countable huniv hFc hF,
    hsep, heq⟩

end MainDecomposition

/-! ### 2. Finite-Sum RKHS Structure, Sum Kernel, and Inclusion into the Integral RKBS -/

section FiniteSumRKHSAndInclusion

/-- On any finite index type `ι`, `i ↦ (B i).evalCLM x` belongs to $\ell^q(\iota)$ for every `q`. -/
theorem memℓp_evalCLM_of_finite {X ι : Type*} [Finite ι] (B : ι → RKBS X) (q : ℝ≥0∞) (x : X) :
    Memℓp (fun i ↦ (B i).evalCLM x) q :=
  Memℓp.all _

/-- Coordinatewise inclusion of finite $\ell^p$-sums of RKBSs (`1 ≤ p < ∞`). -/
theorem sumRKBS_toSubmodule_le_of_forall_le {X ι : Type*} [Finite ι]
    {B₁ B₂ : ι → RKBS X} (hle : ∀ i, (B₁ i).toSubmodule ≤ (B₂ i).toSubmodule)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    (sumRKBS B₁ p q hp (memℓp_evalCLM_of_finite B₁ q)).toSubmodule ≤
      (sumRKBS B₂ p q hp (memℓp_evalCLM_of_finite B₂ q)).toSubmodule := by
  intro f hf
  rw [mem_sumRKBS_toSubmodule_iff_tsum] at hf ⊢
  obtain ⟨g, hg⟩ := hf
  exact ⟨⟨fun i ↦ ⟨(g i : X → ℝ), hle i (g i).mem_toSubmodule⟩, Memℓp.all _⟩, hg⟩

/-- Contractive norm bound for coordinatewise contractive inclusions of finite $\ell^p$-sums. -/
theorem norm_sumRKBS_le_of_forall_norm_le {X ι : Type*} [Finite ι]
    {B₁ B₂ : ι → RKBS X} (hle : ∀ i, (B₁ i).toSubmodule ≤ (B₂ i).toSubmodule)
    (hnorm : ∀ (i : ι) (g : B₁ i),
      ‖(⟨(g : X → ℝ), hle i g.mem_toSubmodule⟩ : B₂ i)‖ ≤ ‖g‖)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (f : sumRKBS B₁ p q hp (memℓp_evalCLM_of_finite B₁ q)) :
    ‖(⟨(f : X → ℝ),
        sumRKBS_toSubmodule_le_of_forall_le hle p q hp f.mem_toSubmodule⟩ :
        sumRKBS B₂ p q hp (memℓp_evalCLM_of_finite B₂ q))‖ ≤ ‖f‖ := by
  have hp₀ : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨g, hg_eq, hg_lt⟩ :=
    (sumRKBSTriple B₁ p q hp (memℓp_evalCLM_of_finite B₁ q)).exists_rkbsMap_eq_and_norm_lt f hε
  let g₂ : lp (fun i ↦ B₂ i) p :=
    ⟨fun i ↦ ⟨(g i : X → ℝ), hle i (g i).mem_toSubmodule⟩, Memℓp.all _⟩
  have hg₂_eq : (sumRKBSTriple B₂ p q hp (memℓp_evalCLM_of_finite B₂ q)).applyCLM g₂ =
      ⟨(f : X → ℝ), sumRKBS_toSubmodule_le_of_forall_le hle p q hp f.mem_toSubmodule⟩ := by
    apply RKBS.coe_ext; intro x
    have hfx : f x = (sumRKBSTriple B₁ p q hp (memℓp_evalCLM_of_finite B₁ q)).rkbsMap g x :=
      (congrFun hg_eq x).symm
    change (sumRKBSTriple B₂ p q hp (memℓp_evalCLM_of_finite B₂ q)).rkbsMap g₂ x = f x
    rw [hfx, sumRKBSTriple_rkbsMap_apply, sumRKBSTriple_rkbsMap_apply]; rfl
  have hg₂_norm : ‖g₂‖ ≤ ‖g‖ := by
    rw [← Real.rpow_le_rpow_iff (norm_nonneg g₂) (norm_nonneg g) hp₀,
      lp.norm_rpow_eq_tsum hp₀ g₂, lp.norm_rpow_eq_tsum hp₀ g]
    cases nonempty_fintype ι
    rw [tsum_fintype, tsum_fintype]
    exact Finset.sum_le_sum fun i _ ↦
      Real.rpow_le_rpow (norm_nonneg (g₂ i)) (hnorm i (g i)) hp₀.le
  calc ‖(⟨(f : X → ℝ),
          sumRKBS_toSubmodule_le_of_forall_le hle p q hp f.mem_toSubmodule⟩ :
          sumRKBS B₂ p q hp (memℓp_evalCLM_of_finite B₂ q))‖
      = ‖(sumRKBSTriple B₂ p q hp (memℓp_evalCLM_of_finite B₂ q)).applyCLM g₂‖ :=
          congrArg norm hg₂_eq.symm
    _ ≤ ‖g₂‖ :=
          (sumRKBSTriple B₂ p q hp (memℓp_evalCLM_of_finite B₂ q)).norm_applyCLM_apply_le g₂
    _ ≤ ‖g‖ := hg₂_norm
    _ < ‖f‖ + ε := hg_lt

section FiniteSumRKHS

variable {X Ω : Type*} [MetricSpace X]
  [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

/-- RKBS triple $(\bigoplus_{i \in [n]}^2 \mathcal{L}_\sigma^2(\mu_i), \mathbf{s}, \mathcal{S})$. -/
@[expose]
def finiteSumPNormRKBSTripleTwo {n : ℕ} (σ : C(X × Ω, ℝ)) (μ : Fin n → ProbabilityMeasure Ω) :
    RKBSTriple X (lp (fun i ↦ pNormRKBSTwo σ (μ i)) 2) :=
  sumRKBSTriple (fun i ↦ pNormRKBSTwo σ (μ i)) 2 2 ENNReal.ofNat_ne_top
    (memℓp_evalCLM_of_finite (fun i ↦ pNormRKBSTwo σ (μ i)) 2)

theorem finiteSumPNormRKBSTripleTwo_def {n : ℕ} (σ : C(X × Ω, ℝ))
    (μ : Fin n → ProbabilityMeasure Ω) :
    finiteSumPNormRKBSTripleTwo σ μ =
      sumRKBSTriple (fun i ↦ pNormRKBSTwo σ (μ i)) 2 2 ENNReal.ofNat_ne_top
        (memℓp_evalCLM_of_finite (fun i ↦ pNormRKBSTwo σ (μ i)) 2) := by rfl

/-- Finite $\ell^2$-sum reproducing kernel Hilbert space
$\sum_{i \in [n]}^2 \mathcal{L}_\sigma^2(\mu_i)$. -/
@[expose]
def finiteSumPNormRKBSTwo {n : ℕ} (σ : C(X × Ω, ℝ)) (μ : Fin n → ProbabilityMeasure Ω) : RKBS X :=
  sumRKBS (fun i ↦ pNormRKBSTwo σ (μ i)) 2 2 ENNReal.ofNat_ne_top
    (memℓp_evalCLM_of_finite (fun i ↦ pNormRKBSTwo σ (μ i)) 2)

theorem finiteSumPNormRKBSTwo_def {n : ℕ} (σ : C(X × Ω, ℝ)) (μ : Fin n → ProbabilityMeasure Ω) :
    finiteSumPNormRKBSTwo σ μ =
      sumRKBS (fun i ↦ pNormRKBSTwo σ (μ i)) 2 2 ENNReal.ofNat_ne_top
        (memℓp_evalCLM_of_finite (fun i ↦ pNormRKBSTwo σ (μ i)) 2) := by rfl

@[simp, grind =]
theorem finiteSumPNormRKBSTwo_toSubmodule {n : ℕ} (σ : C(X × Ω, ℝ))
    (μ : Fin n → ProbabilityMeasure Ω) :
    (finiteSumPNormRKBSTwo σ μ).toSubmodule =
      LinearMap.range (finiteSumPNormRKBSTripleTwo σ μ).rkbsMap := by rfl

private def hilbertQuotientOrthogonalEquiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (K : Submodule ℝ H) [IsClosed (K : Set H)] :
    (H ⧸ K) ≃ₗᵢ[ℝ] Kᗮ :=
  have : K.HasOrthogonalProjection := inferInstance
  have : Kᗮ.HasOrthogonalProjection := inferInstance
  ({ toLinearEquiv := (K.quotientEquivOfIsCompl Kᗮ K.isCompl_orthogonal).symm
     norm_map' := fun u ↦ by
       change ‖(Submodule.Quotient.mk (u : H) : H ⧸ K)‖ = ‖u‖
       refine le_antisymm (Submodule.Quotient.norm_mk_le K (u : H))
         (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
       obtain ⟨w, hw_mk, hw_lt⟩ :=
         Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk (u : H) : H ⧸ K) hε
       have hproj : Kᗮ.starProjection w = (u : H) := by
         rw [show w = (u : H) + (w - (u : H)) from (add_sub_cancel _ _).symm, map_add,
           Submodule.starProjection_eq_self_iff.mpr u.2,
           Submodule.starProjection_orthogonal_apply_eq_zero ((Submodule.Quotient.eq K).mp hw_mk),
           add_zero]
       exact ((hproj ▸ Kᗮ.starProjection.le_opNorm w).trans
         (mul_le_of_le_one_left (norm_nonneg w) Kᗮ.starProjection_norm_le)).trans_lt hw_lt } :
    Kᗮ ≃ₗᵢ[ℝ] (H ⧸ K)).symm

private theorem coe_hilbertQuotientOrthogonalEquiv_mk {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (K : Submodule ℝ H) [IsClosed (K : Set H)] (h : H) :
    ((hilbertQuotientOrthogonalEquiv K (Submodule.Quotient.mk h) : Kᗮ) : H) =
      Kᗮ.starProjection h := by
  have : K.HasOrthogonalProjection := inferInstance
  have : Kᗮ.HasOrthogonalProjection := inferInstance
  have hdecomp : (Submodule.Quotient.mk h : H ⧸ K) =
      Submodule.Quotient.mk (Kᗮ.starProjection h) := by
    rw [Submodule.Quotient.eq,
      (eq_sub_of_add_eq (K.starProjection_add_starProjection_orthogonal h)).symm]
    exact Submodule.starProjection_apply_mem K h
  rw [hdecomp]
  let u : Kᗮ := ⟨Kᗮ.starProjection h, Submodule.starProjection_apply_mem Kᗮ h⟩
  change ((hilbertQuotientOrthogonalEquiv K
    ((hilbertQuotientOrthogonalEquiv K).symm u) : Kᗮ) : H) = (u : H)
  rw [LinearIsometryEquiv.apply_symm_apply]

/-- Canonical linear isometric isomorphism from `finiteSumPNormRKBSTwo σ μ` onto
`(LinearMap.ker (finiteSumPNormRKBSTripleTwo σ μ).rkbsMap)ᗮ` in the $\ell^2$-Hilbert sum. -/
def finiteSumPNormRKBSTwoOrthogonalEquiv {n : ℕ} (σ : C(X × Ω, ℝ))
    (μ : Fin n → ProbabilityMeasure Ω) :
    finiteSumPNormRKBSTwo σ μ ≃ₗᵢ[ℝ]
      (LinearMap.ker (finiteSumPNormRKBSTripleTwo σ μ).rkbsMap)ᗮ :=
  (finiteSumPNormRKBSTripleTwo σ μ).quotientEquiv.symm.trans
    (hilbertQuotientOrthogonalEquiv (LinearMap.ker (finiteSumPNormRKBSTripleTwo σ μ).rkbsMap))

@[simp]
theorem coe_finiteSumPNormRKBSTwoOrthogonalEquiv_applyCLM {n : ℕ} (σ : C(X × Ω, ℝ))
    (μ : Fin n → ProbabilityMeasure Ω) (g : lp (fun i ↦ pNormRKBSTwo σ (μ i)) 2) :
    ((finiteSumPNormRKBSTwoOrthogonalEquiv σ μ
        ((finiteSumPNormRKBSTripleTwo σ μ).applyCLM g) :
      (LinearMap.ker (finiteSumPNormRKBSTripleTwo σ μ).rkbsMap)ᗮ) :
        lp (fun i ↦ pNormRKBSTwo σ (μ i)) 2) =
      (LinearMap.ker (finiteSumPNormRKBSTripleTwo σ μ).rkbsMap)ᗮ.starProjection g := by
  change ((hilbertQuotientOrthogonalEquiv _
    ((finiteSumPNormRKBSTripleTwo σ μ).quotientEquiv.symm
      ((finiteSumPNormRKBSTripleTwo σ μ).applyCLM g)) : _) :
      lp (fun i ↦ pNormRKBSTwo σ (μ i)) 2) = _
  rw [RKBSTriple.quotientEquiv_symm_applyCLM, coe_hilbertQuotientOrthogonalEquiv_mk]

/-- Hilbert-space `InnerProductSpace ℝ` structure on `finiteSumPNormRKBSTwo σ μ`
($\sum_{i \in [n]}^2 \mathcal{L}_\sigma^2(\mu_i)$) compatible with its `RKBS` norm. -/
instance instInnerProductSpaceFiniteSumPNormRKBSTwo {n : ℕ} (σ : C(X × Ω, ℝ))
    (μ : Fin n → ProbabilityMeasure Ω) :
    InnerProductSpace ℝ (finiteSumPNormRKBSTwo σ μ) where
  inner f g :=
    inner ℝ (finiteSumPNormRKBSTwoOrthogonalEquiv σ μ f)
      (finiteSumPNormRKBSTwoOrthogonalEquiv σ μ g)
  norm_sq_eq_re_inner f := by
    rw [← (finiteSumPNormRKBSTwoOrthogonalEquiv σ μ).norm_map f]
    exact InnerProductSpace.norm_sq_eq_re_inner (finiteSumPNormRKBSTwoOrthogonalEquiv σ μ f)
  conj_inner_symm f g :=
    InnerProductSpace.conj_inner_symm
      (finiteSumPNormRKBSTwoOrthogonalEquiv σ μ f) (finiteSumPNormRKBSTwoOrthogonalEquiv σ μ g)
  add_left f₁ f₂ g := by
    change inner ℝ (finiteSumPNormRKBSTwoOrthogonalEquiv σ μ (f₁ + f₂)) _ = _
    rw [map_add]; exact InnerProductSpace.add_left _ _ _
  smul_left f g r := by
    change inner ℝ (finiteSumPNormRKBSTwoOrthogonalEquiv σ μ (r • f)) _ = _
    rw [map_smul]; exact InnerProductSpace.smul_left _ _ _

theorem inner_finiteSumPNormRKBSTwo_def {n : ℕ} (σ : C(X × Ω, ℝ))
    (μ : Fin n → ProbabilityMeasure Ω) (f g : finiteSumPNormRKBSTwo σ μ) :
    inner ℝ f g =
      inner ℝ (finiteSumPNormRKBSTwoOrthogonalEquiv σ μ f)
        (finiteSumPNormRKBSTwoOrthogonalEquiv σ μ g) := by rfl

/-- Sum reproducing kernel $k(x, y) = \sum_{i=1}^n \int_\Omega \sigma(x, w)\sigma(y, w)\,d\mu_i(w)$.
-/
def sumPNormKernel {n : ℕ} (σ : C(X × Ω, ℝ)) (μ : Fin n → ProbabilityMeasure Ω) (x y : X) : ℝ :=
  ∑ i : Fin n, pNormKernel σ (μ i) x y

omit [CompactSpace Ω] [BorelSpace Ω] in
theorem sumPNormKernel_def {n : ℕ} (σ : C(X × Ω, ℝ)) (μ : Fin n → ProbabilityMeasure Ω)
    (x y : X) : sumPNormKernel σ μ x y = ∑ i : Fin n, pNormKernel σ (μ i) x y := by rfl

omit [CompactSpace Ω] [BorelSpace Ω] in
theorem sumPNormKernel_symm {n : ℕ} (σ : C(X × Ω, ℝ)) (μ : Fin n → ProbabilityMeasure Ω)
    (x y : X) : sumPNormKernel σ μ x y = sumPNormKernel σ μ y x := by
  simp_rw [sumPNormKernel_def, pNormKernel_symm]

/-- Sum kernel section $k(\cdot, y) \in \sum_{i \in [n]}^2 \mathcal{L}_\sigma^2(\mu_i)$ representing
pointwise evaluation at `y : X`. -/
def sumPNormKernelSection {n : ℕ} (σ : C(X × Ω, ℝ)) (μ : Fin n → ProbabilityMeasure Ω) (y : X) :
    finiteSumPNormRKBSTwo σ μ :=
  (finiteSumPNormRKBSTripleTwo σ μ).applyCLM
    ⟨fun i ↦ pNormKernelSection σ (μ i) y, Memℓp.all _⟩

theorem sumPNormKernelSection_def {n : ℕ} (σ : C(X × Ω, ℝ)) (μ : Fin n → ProbabilityMeasure Ω)
    (y : X) :
    sumPNormKernelSection σ μ y =
      (finiteSumPNormRKBSTripleTwo σ μ).applyCLM
        ⟨fun i ↦ pNormKernelSection σ (μ i) y, Memℓp.all _⟩ := by rfl

@[simp, grind =]
theorem sumPNormKernelSection_apply {n : ℕ} (σ : C(X × Ω, ℝ)) (μ : Fin n → ProbabilityMeasure Ω)
    (y x : X) : sumPNormKernelSection σ μ y x = sumPNormKernel σ μ x y := by
  change (finiteSumPNormRKBSTripleTwo σ μ).applyCLM
    ⟨fun i ↦ pNormKernelSection σ (μ i) y, Memℓp.all _⟩ x = _
  rw [RKBSTriple.applyCLM_apply, finiteSumPNormRKBSTripleTwo_def, sumRKBSTriple_featureMap,
    sumFeatureMap_apply, tsum_fintype, sumPNormKernel_def]
  exact Finset.sum_congr rfl fun i _ ↦ pNormKernelSection_apply σ (μ i) y x

/-- **Reproducing property of `finiteSumPNormRKBSTwo`**:
$\langle f, k(\cdot, y) \rangle_{\sum^2 \mathcal{L}_\sigma^2(\mu_i)} = f(y)$. -/
@[simp]
theorem inner_sumPNormKernelSection {n : ℕ} (σ : C(X × Ω, ℝ)) (μ : Fin n → ProbabilityMeasure Ω)
    (f : finiteSumPNormRKBSTwo σ μ) (y : X) :
    inner ℝ f (sumPNormKernelSection σ μ y) = f y := by
  let K := LinearMap.ker (finiteSumPNormRKBSTripleTwo σ μ).rkbsMap
  have : K.HasOrthogonalProjection := inferInstance
  have : Kᗮ.HasOrthogonalProjection := inferInstance
  let u : Kᗮ := finiteSumPNormRKBSTwoOrthogonalEquiv σ μ f
  have hf_eq : (finiteSumPNormRKBSTripleTwo σ μ).applyCLM
      (u : lp (fun i ↦ pNormRKBSTwo σ (μ i)) 2) = f := by
    apply (finiteSumPNormRKBSTwoOrthogonalEquiv σ μ).injective; apply Subtype.ext
    rw [coe_finiteSumPNormRKBSTwoOrthogonalEquiv_applyCLM,
      Submodule.starProjection_eq_self_iff.mpr u.2]
  have hfy : f y =
      (finiteSumPNormRKBSTripleTwo σ μ).applyCLM (u : lp (fun i ↦ pNormRKBSTwo σ (μ i)) 2) y :=
    congrArg (fun g : finiteSumPNormRKBSTwo σ μ ↦ g y) hf_eq.symm
  rw [inner_finiteSumPNormRKBSTwo_def, sumPNormKernelSection_def, Submodule.coe_inner,
    coe_finiteSumPNormRKBSTwoOrthogonalEquiv_applyCLM,
    ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr u.2, lp.inner_eq_tsum, hfy,
    RKBSTriple.applyCLM_apply, finiteSumPNormRKBSTripleTwo_def, sumRKBSTriple_featureMap,
    sumFeatureMap_apply]
  exact tsum_congr fun i ↦
    inner_pNormKernelSection σ (μ i) ((u : lp (fun j ↦ pNormRKBSTwo σ (μ j)) 2) i) y

/-! #### Contractive Single-Measure and Finite-Sum Inclusions into the Integral RKBS -/

/-- Every $1$-norm RKBS $\mathcal{L}_\sigma^1(\pi)$ is a linear subspace of `integralRKBS σ`. -/
theorem pNormRKBSOne_toSubmodule_le_integralRKBS (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) :
    (pNormRKBSOne σ π).toSubmodule ≤ (integralRKBS σ).toSubmodule := by
  intro f hf
  rw [pNormRKBSOne_def, mem_pNormRKBS_toSubmodule_iff] at hf
  obtain ⟨h, hh⟩ := hf
  rw [mem_integralRKBS_toSubmodule_iff]
  exact ⟨RadonSignedMeasure.iotaLp (π : Measure Ω) h, fun x ↦ by
    rw [signedRieszMarkovEquiv_symm_iotaLp]; exact hh x⟩

/-- Contractive norm inequality $\lVert f \rVert_{\mathcal{F}_\sigma} \le
\lVert f \rVert_{\mathcal{L}_\sigma^1(\pi)}$ for all $f \in \mathcal{L}_\sigma^1(\pi)$. -/
theorem norm_integralRKBS_le_norm_pNormRKBSOne (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω)
    (f : pNormRKBSOne σ π) :
    ‖(⟨(f : X → ℝ), pNormRKBSOne_toSubmodule_le_integralRKBS σ π f.mem_toSubmodule⟩ :
        integralRKBS σ)‖ ≤ ‖f‖ := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨h, hh_eq, hh_lt⟩ := (pNormRKBSTripleOne σ π).exists_rkbsMap_eq_and_norm_lt f hε
  let ν : RadonSignedMeasure Ω := RadonSignedMeasure.iotaLp (π : Measure Ω) h
  have hrkbs : (integralRKBSTriple σ).applyCLM ν =
      ⟨(f : X → ℝ), pNormRKBSOne_toSubmodule_le_integralRKBS σ π f.mem_toSubmodule⟩ := by
    apply RKBS.coe_ext; intro x
    have hfx : f x = (pNormRKBSTripleOne σ π).rkbsMap h x := (congrFun hh_eq x).symm
    change (integralRKBSTriple σ).applyCLM ν x = f x
    rw [RKBSTriple.applyCLM_apply, integralRKBSTriple_featureMap, integralFeatureMap_apply,
      signedRieszMarkovEquiv_symm_iotaLp, hfx, pNormRKBSTripleOne_def,
      pNormRKBSTriple_rkbsMap_apply]; rfl
  calc ‖(⟨(f : X → ℝ), pNormRKBSOne_toSubmodule_le_integralRKBS σ π f.mem_toSubmodule⟩ :
          integralRKBS σ)‖
      = ‖(integralRKBSTriple σ).applyCLM ν‖ := congrArg norm hrkbs.symm
    _ ≤ ‖ν‖ := (integralRKBSTriple σ).norm_applyCLM_apply_le ν
    _ = ‖h‖ := (RadonSignedMeasure.iotaLp (π : Measure Ω)).norm_map h
    _ < ‖f‖ + ε := hh_lt

/-- Every $p$-norm RKBS $\mathcal{L}_\sigma^p(\pi)$ (`1 ≤ p < ∞`) is a linear subspace of
`integralRKBS σ`. -/
theorem pNormRKBS_toSubmodule_le_integralRKBS (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    (pNormRKBS σ π p q hp).toSubmodule ≤ (integralRKBS σ).toSubmodule :=
  (pNormRKBS_toSubmodule_le_of_le σ π ENNReal.one_ne_top hp (Fact.out : 1 ≤ p)).trans <| by
    rw [← pNormRKBSOne_def]; exact pNormRKBSOne_toSubmodule_le_integralRKBS σ π

/-- Contractive norm inequality $\lVert f \rVert_{\mathcal{F}_\sigma} \le
\lVert f \rVert_{\mathcal{L}_\sigma^p(\pi)}$ (`1 ≤ p < ∞`). -/
theorem norm_integralRKBS_le_norm_pNormRKBS (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (f : pNormRKBS σ π p q hp) :
    ‖(⟨(f : X → ℝ), pNormRKBS_toSubmodule_le_integralRKBS σ π p q hp f.mem_toSubmodule⟩ :
        integralRKBS σ)‖ ≤ ‖f‖ := by
  let f₁ : pNormRKBSOne σ π := ⟨(f : X → ℝ), by
    rw [pNormRKBSOne_def]
    exact pNormRKBS_toSubmodule_le_of_le σ π ENNReal.one_ne_top hp
      (Fact.out : 1 ≤ p) f.mem_toSubmodule⟩
  exact (norm_integralRKBS_le_norm_pNormRKBSOne σ π f₁).trans
    (norm_pNormRKBS_le_of_le σ π ENNReal.one_ne_top hp (Fact.out : 1 ≤ p) f)

private theorem sum_norm_le_sqrt_mul_lp_two {n : ℕ} {E : Fin n → Type*}
    [∀ i, NormedAddCommGroup (E i)] (x : lp E 2) :
    ∑ i : Fin n, ‖x i‖ ≤ Real.sqrt n * ‖x‖ := by
  have hnn_lhs : 0 ≤ ∑ i : Fin n, ‖x i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hnn_rhs : 0 ≤ Real.sqrt n * ‖x‖ := mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg x)
  rw [← sq_le_sq₀ hnn_lhs hnn_rhs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ ‖x i‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin n, ‖x i‖ ^ 2 := by
    have hrpow := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
    rw [tsum_fintype] at hrpow; norm_num at hrpow
    simpa only [Real.rpow_two] using hrpow
  rwa [hnorm_sq]

private def finiteToMaximalDirectSumLinear {n : ℕ} (σ : C(X × Ω, ℝ))
    (μ : Fin n → ProbabilityMeasure Ω) {F : Set (ProbabilityMeasure Ω)} [DecidableEq F]
    (hsub : Set.range μ ⊆ F) :
    lp (fun i ↦ pNormRKBSTwo σ (μ i)) 2 →ₗ[ℝ] lp (fun ν : F ↦ pNormRKBSOne σ ν.1) 1 where
  toFun g := ∑ i : Fin n, lp.single 1 (⟨μ i, hsub ⟨i, rfl⟩⟩ : F)
    ⟨(g i : X → ℝ), pNormRKBSTwo_toSubmodule_le_pNormRKBSOne σ (μ i) (g i).mem_toSubmodule⟩
  map_add' g₁ g₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let u₁ : pNormRKBSOne σ (⟨μ i, hsub ⟨i, rfl⟩⟩ : F).1 :=
      ⟨(g₁ i : X → ℝ), pNormRKBSTwo_toSubmodule_le_pNormRKBSOne σ (μ i) (g₁ i).mem_toSubmodule⟩
    let u₂ : pNormRKBSOne σ (⟨μ i, hsub ⟨i, rfl⟩⟩ : F).1 :=
      ⟨(g₂ i : X → ℝ), pNormRKBSTwo_toSubmodule_le_pNormRKBSOne σ (μ i) (g₂ i).mem_toSubmodule⟩
    have hadd : (⟨(((g₁ + g₂) i : pNormRKBSTwo σ (μ i)) : X → ℝ),
        pNormRKBSTwo_toSubmodule_le_pNormRKBSOne σ (μ i) ((g₁ + g₂) i).mem_toSubmodule⟩ :
        pNormRKBSOne σ (⟨μ i, hsub ⟨i, rfl⟩⟩ : F).1) = u₁ + u₂ := by ext x; rfl
    rw [hadd]
    exact (lp.singleContinuousLinearMap ℝ (fun ν : F ↦ pNormRKBSOne σ ν.1) 1
      ⟨μ i, hsub ⟨i, rfl⟩⟩).map_add u₁ u₂
  map_smul' c g := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let u : pNormRKBSOne σ (⟨μ i, hsub ⟨i, rfl⟩⟩ : F).1 :=
      ⟨(g i : X → ℝ), pNormRKBSTwo_toSubmodule_le_pNormRKBSOne σ (μ i) (g i).mem_toSubmodule⟩
    have hsmul : (⟨(((c • g) i : pNormRKBSTwo σ (μ i)) : X → ℝ),
        pNormRKBSTwo_toSubmodule_le_pNormRKBSOne σ (μ i) ((c • g) i).mem_toSubmodule⟩ :
        pNormRKBSOne σ (⟨μ i, hsub ⟨i, rfl⟩⟩ : F).1) = c • u := by ext x; rfl
    rw [hsmul]
    exact (lp.singleContinuousLinearMap ℝ (fun ν : F ↦ pNormRKBSOne σ ν.1) 1
      ⟨μ i, hsub ⟨i, rfl⟩⟩).map_smul c u

private theorem rkbsMap_comp_finiteToMaximalDirectSumLinear {n : ℕ} (σ : C(X × Ω, ℝ))
    (μ : Fin n → ProbabilityMeasure Ω) {F : Set (ProbabilityMeasure Ω)} [DecidableEq F]
    (hsub : Set.range μ ⊆ F) (g : lp (fun i ↦ pNormRKBSTwo σ (μ i)) 2) :
    (sumRKBSTripleOne (fun ν : F ↦ pNormRKBSOne σ ν.1)
        (memℓp_pNormRKBSOne_evalCLM_top σ Subtype.val)).rkbsMap
      (finiteToMaximalDirectSumLinear σ μ hsub g) =
      (finiteSumPNormRKBSTripleTwo σ μ).rkbsMap g := by
  let S₁ := sumRKBSTripleOne (fun ν : F ↦ pNormRKBSOne σ ν.1)
    (memℓp_pNormRKBSOne_evalCLM_top σ Subtype.val)
  change S₁.rkbsMap (∑ i : Fin n, lp.single 1 (⟨μ i, hsub ⟨i, rfl⟩⟩ : F) _) = _
  rw [map_sum]; ext x
  rw [Finset.sum_apply, finiteSumPNormRKBSTripleTwo_def, sumRKBSTriple_rkbsMap_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (sumRKBSTriple (fun ν : F ↦ pNormRKBSOne σ ν.1) 1 ∞ ENNReal.one_ne_top _).rkbsMap
    (lp.single 1 ⟨μ i, hsub ⟨i, rfl⟩⟩ _) x = (g i : X → ℝ) x
  rw [sumRKBSTriple_rkbsMap_single]; rfl

private theorem preimage_ker_finiteToMaximalDirectSumLinear {n : ℕ} (σ : C(X × Ω, ℝ))
    (μ : Fin n → ProbabilityMeasure Ω) {F : Set (ProbabilityMeasure Ω)} [DecidableEq F]
    (hsub : Set.range μ ⊆ F) :
    (LinearMap.ker
      (sumRKBSTripleOne (fun ν : F ↦ pNormRKBSOne σ ν.1)
        (memℓp_pNormRKBSOne_evalCLM_top σ Subtype.val)).rkbsMap).comap
        (finiteToMaximalDirectSumLinear σ μ hsub) =
      LinearMap.ker (finiteSumPNormRKBSTripleTwo σ μ).rkbsMap := by
  ext g
  simp only [Submodule.mem_comap, LinearMap.mem_ker, rkbsMap_comp_finiteToMaximalDirectSumLinear]

private theorem norm_finiteToMaximalDirectSumLinear_le {n : ℕ} (σ : C(X × Ω, ℝ))
    (μ : Fin n → ProbabilityMeasure Ω) {F : Set (ProbabilityMeasure Ω)} [DecidableEq F]
    (hsub : Set.range μ ⊆ F) (g : lp (fun i ↦ pNormRKBSTwo σ (μ i)) 2) :
    ‖finiteToMaximalDirectSumLinear σ μ hsub g‖ ≤ Real.sqrt n * ‖g‖ := by
  refine (norm_sum_le Finset.univ _).trans
    ((Finset.sum_le_sum fun i _ ↦ ?_).trans (sum_norm_le_sqrt_mul_lp_two g))
  rw [lp.norm_single (E := fun ν : F ↦ pNormRKBSOne σ ν.1) zero_lt_one]
  exact norm_pNormRKBSOne_le_norm_pNormRKBSTwo σ (μ i) (g i)

private theorem injective_mapQ_finiteToMaximalDirectSumLinear {n : ℕ} (σ : C(X × Ω, ℝ))
    (μ : Fin n → ProbabilityMeasure Ω) {F : Set (ProbabilityMeasure Ω)} [DecidableEq F]
    (hsub : Set.range μ ⊆ F) :
    Function.Injective ((LinearMap.ker (finiteSumPNormRKBSTripleTwo σ μ).rkbsMap).mapQ
      (LinearMap.ker (sumRKBSTripleOne (fun ν : F ↦ pNormRKBSOne σ ν.1)
        (memℓp_pNormRKBSOne_evalCLM_top σ Subtype.val)).rkbsMap)
      (finiteToMaximalDirectSumLinear σ μ hsub)
      (preimage_ker_finiteToMaximalDirectSumLinear σ μ hsub).ge) := fun q₁ q₂ hq ↦ by
  obtain ⟨g₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
  obtain ⟨g₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
  rw [Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.Quotient.eq, ← map_sub] at hq
  rw [Submodule.Quotient.eq]
  exact (preimage_ker_finiteToMaximalDirectSumLinear σ μ hsub).le hq

/-- **Multiple-kernel RKHS inclusion into the integral RKBS**: for any finite mutually singular
family `μ : Fin n → ProbabilityMeasure Ω`,
$\sum_{i \in [n]}^2 \mathcal{L}_\sigma^2(\mu_i) \subseteq \mathcal{F}_\sigma(\mathcal{X}, \Omega)$
via Zorn extension to a maximal mutually singular family and the main decomposition theorem. -/
theorem finiteSumPNormRKBSTwo_toSubmodule_le_integralRKBS_of_mutuallySingular {n : ℕ}
    (σ : C(X × Ω, ℝ)) {μ : Fin n → ProbabilityMeasure Ω} (hμ : IsMutuallySingularIndexed μ) :
    (finiteSumPNormRKBSTwo σ μ).toSubmodule ≤ (integralRKBS σ).toSubmodule := by
  classical
  obtain ⟨F, hsub, hF⟩ := hμ.exists_isMaximalMutuallySingularProbFamily_range_subset
  rw [integralRKBS_eq_sumRKBSOne_of_isMaximalMutuallySingularProbFamily σ F hF]
  rintro f ⟨g, rfl⟩
  exact ⟨finiteToMaximalDirectSumLinear σ μ hsub g,
    rkbsMap_comp_finiteToMaximalDirectSumLinear σ μ hsub g⟩

/-- Explicit $\sqrt{n}$ norm bound $\lVert f \rVert_{\mathcal{F}_\sigma} \le
\sqrt{n}\,\lVert f \rVert_{\sum^2 \mathcal{L}_\sigma^2(\mu_i)}$. -/
theorem norm_integralRKBS_le_sqrt_mul_finiteSumPNormRKBSTwo_of_mutuallySingular {n : ℕ}
    (σ : C(X × Ω, ℝ)) {μ : Fin n → ProbabilityMeasure Ω} (hμ : IsMutuallySingularIndexed μ)
    (f : finiteSumPNormRKBSTwo σ μ) :
    ‖(⟨(f : X → ℝ),
        finiteSumPNormRKBSTwo_toSubmodule_le_integralRKBS_of_mutuallySingular σ hμ
          f.mem_toSubmodule⟩ : integralRKBS σ)‖ ≤
      Real.sqrt n * ‖f‖ := by
  classical
  obtain ⟨F, hsub, hF⟩ := hμ.exists_isMaximalMutuallySingularProbFamily_range_subset
  have heq := integralRKBS_eq_sumRKBSOne_of_isMaximalMutuallySingularProbFamily σ F hF
  let S₁ := sumRKBSTripleOne (fun ν : F ↦ pNormRKBSOne σ ν.1)
    (memℓp_pNormRKBSOne_evalCLM_top σ Subtype.val)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hδ : 0 < ε / (Real.sqrt n + 1) := div_pos hε (by positivity)
  obtain ⟨g, hg_eq, hg_lt⟩ := (finiteSumPNormRKBSTripleTwo σ μ).exists_rkbsMap_eq_and_norm_lt f hδ
  let y := finiteToMaximalDirectSumLinear σ μ hsub g
  have hy_eq : S₁.rkbsMap y = (f : X → ℝ) :=
    (rkbsMap_comp_finiteToMaximalDirectSumLinear σ μ hsub g).trans hg_eq
  have hnorm_eq :
      ‖(⟨(f : X → ℝ),
          finiteSumPNormRKBSTwo_toSubmodule_le_integralRKBS_of_mutuallySingular σ hμ
            f.mem_toSubmodule⟩ : integralRKBS σ)‖ = ‖S₁.applyCLM y‖ := by
    let iso := (integralRKBS σ).isoOfEq heq
    have hiso : iso ⟨(f : X → ℝ),
        finiteSumPNormRKBSTwo_toSubmodule_le_integralRKBS_of_mutuallySingular σ hμ
          f.mem_toSubmodule⟩ = S₁.applyCLM y := RKBS.coe_injective _ hy_eq.symm
    exact (iso.norm_map _).symm.trans (congrArg norm hiso)
  calc ‖(⟨(f : X → ℝ),
          finiteSumPNormRKBSTwo_toSubmodule_le_integralRKBS_of_mutuallySingular σ hμ
            f.mem_toSubmodule⟩ : integralRKBS σ)‖
      = ‖S₁.applyCLM y‖ := hnorm_eq
    _ ≤ ‖y‖ := S₁.norm_applyCLM_apply_le y
    _ ≤ Real.sqrt n * ‖g‖ := norm_finiteToMaximalDirectSumLinear_le σ μ hsub g
    _ ≤ Real.sqrt n * (‖f‖ + ε / (Real.sqrt n + 1)) :=
        mul_le_mul_of_nonneg_left hg_lt.le (Real.sqrt_nonneg n)
    _ = Real.sqrt n * ‖f‖ + (Real.sqrt n / (Real.sqrt n + 1)) * ε := by ring
    _ < Real.sqrt n * ‖f‖ + 1 * ε := by
        have hlt1 : Real.sqrt n / (Real.sqrt n + 1) < 1 :=
          (div_lt_one (by positivity)).mpr (lt_add_one _)
        linarith [mul_lt_mul_of_pos_right hlt1 hε]
    _ = Real.sqrt n * ‖f‖ + ε := by ring

/-- **General finite-sum $p$-norm RKBS inclusion (`1 ≤ p < ∞`, without mutual singularity)**. -/
theorem sumRKBS_pNormRKBS_toSubmodule_le_integralRKBS {n : ℕ} (σ : C(X × Ω, ℝ))
    (μ : Fin n → ProbabilityMeasure Ω) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    (sumRKBS (fun i ↦ pNormRKBS σ (μ i) p q hp) p q hp
      (memℓp_evalCLM_of_finite (fun i ↦ pNormRKBS σ (μ i) p q hp) q)).toSubmodule ≤
      (integralRKBS σ).toSubmodule := by
  intro f hf
  rw [mem_sumRKBS_toSubmodule_iff_tsum] at hf
  obtain ⟨g, hg⟩ := hf
  have hf_sum : f = ∑ i : Fin n, (g i : X → ℝ) := by
    ext x; rw [hg x, tsum_fintype, Finset.sum_apply]
  rw [hf_sum]
  exact Submodule.sum_mem (integralRKBS σ).toSubmodule fun i _ ↦
    pNormRKBS_toSubmodule_le_integralRKBS σ (μ i) p q hp (g i).mem_toSubmodule

/-- Specialization of `sumRKBS_pNormRKBS_toSubmodule_le_integralRKBS` to `p = 2` for an arbitrary
finite family `μ : Fin n → ProbabilityMeasure Ω`. -/
theorem finiteSumPNormRKBSTwo_toSubmodule_le_integralRKBS {n : ℕ} (σ : C(X × Ω, ℝ))
    (μ : Fin n → ProbabilityMeasure Ω) :
    (finiteSumPNormRKBSTwo σ μ).toSubmodule ≤ (integralRKBS σ).toSubmodule :=
  sumRKBS_pNormRKBS_toSubmodule_le_integralRKBS σ μ 2 2 ENNReal.ofNat_ne_top

end FiniteSumRKHS

end FiniteSumRKHSAndInclusion

/-! ### 3. Parameter-Space Extension, Tietze Extension, and Multi-Activation Inclusion -/

section ParameterSpaceExtension

/-- Equidistant grid node $(i + 1) / n \in [0, 1]$ (`unitInterval`) for `i : Fin n`. -/
def gridPointUnitInterval {n : ℕ} (i : Fin n) : unitInterval :=
  ⟨((i : ℕ) + 1 : ℝ) / (n : ℝ),
    ⟨div_nonneg (by positivity) (Nat.cast_nonneg n),
      div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt i.isLt) (Nat.cast_nonneg n)⟩⟩

theorem gridPointUnitInterval_def {n : ℕ} (i : Fin n) :
    (gridPointUnitInterval i : ℝ) = ((i : ℕ) + 1 : ℝ) / (n : ℝ) := by rfl

@[simp, grind =]
theorem coe_gridPointUnitInterval {n : ℕ} (i : Fin n) :
    (gridPointUnitInterval i : ℝ) = ((i : ℕ) + 1 : ℝ) / (n : ℝ) := by rfl

/-- `gridPointUnitInterval` is injective on `Fin n`. -/
theorem gridPointUnitInterval_injective {n : ℕ} :
    Function.Injective (gridPointUnitInterval (n := n)) := by
  intro i j hij
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have hval : ((i : ℕ) + 1 : ℝ) / (n : ℝ) = ((j : ℕ) + 1 : ℝ) / (n : ℝ) :=
    congrArg Subtype.val hij
  rw [div_left_inj₀ hn_pos.ne', add_left_inj] at hval
  exact Fin.ext (Nat.cast_injective hval)

section TietzeActivationExtension

variable {X Ω : Type*} [MetricSpace X] [MetricSpace Ω]

private def gridSliceSet (n : ℕ) : Set (X × (Ω × unitInterval)) :=
  Set.univ ×ˢ (Set.univ ×ˢ Set.range (gridPointUnitInterval (n := n)))

private theorem isClosed_gridSliceSet (n : ℕ) : IsClosed (gridSliceSet (X := X) (Ω := Ω) n) :=
  isClosed_univ.prod (isClosed_univ.prod (Set.finite_range _).isClosed)

private def gridSliceRestrictedMap {n : ℕ} (σFam : Fin n → C(X × Ω, ℝ)) :
    C(gridSliceSet (X := X) (Ω := Ω) n, ℝ) :=
  let e : Fin n ≃ Set.range (gridPointUnitInterval (n := n)) :=
    Equiv.ofInjective (gridPointUnitInterval (n := n)) gridPointUnitInterval_injective
  let idx : gridSliceSet (X := X) (Ω := Ω) n → Fin n := fun p ↦ e.symm ⟨p.1.2.2, p.2.2.2⟩
  have h_idx : Continuous idx :=
    continuous_of_discreteTopology.comp
      (Continuous.subtype_mk (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)) _)
  ⟨fun p ↦ σFam (idx p) (p.1.1, p.1.2.1), by
    refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
    have h_cont : ContinuousAt
        (fun p : gridSliceSet (X := X) (Ω := Ω) n ↦ σFam (idx p₀) (p.1.1, p.1.2.1)) p₀ :=
      ((σFam (idx p₀)).continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))).continuousAt
    refine h_cont.congr ?_
    filter_upwards [((isOpen_discrete {idx p₀}).preimage h_idx).mem_nhds rfl] with p hp
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hp; rw [hp]⟩

/-- Continuous extension $\sigma : \mathcal{X} \times (\Omega \times [0, 1]) \to \mathbb{R}$ of
`σFam : Fin n → C(X × Ω, ℝ)` constructed via the pasting lemma and the Tietze extension theorem. -/
def extendedActivation {n : ℕ} (σFam : Fin n → C(X × Ω, ℝ)) : C(X × (Ω × unitInterval), ℝ) :=
  if n = 0 then 0
  else (ContinuousMap.exists_restrict_eq (isClosed_gridSliceSet n)
    (gridSliceRestrictedMap σFam)).choose

@[simp]
theorem extendedActivation_zero (σFam : Fin 0 → C(X × Ω, ℝ)) : extendedActivation σFam = 0 := by
  rw [extendedActivation, ite_eq_left rfl]

/-- On the $i$-th slice $r = (i + 1) / n$, `extendedActivation σFam` equals `σFam i (x, w)`. -/
@[simp, grind =]
theorem extendedActivation_apply_gridPoint {n : ℕ} (σFam : Fin n → C(X × Ω, ℝ))
    (i : Fin n) (x : X) (w : Ω) :
    extendedActivation σFam (x, (w, gridPointUnitInterval i)) = σFam i (x, w) := by
  have hn : n ≠ 0 := (Fin.pos i).ne'
  rw [extendedActivation, ite_eq_right hn]
  let hm : (x, (w, gridPointUnitInterval i)) ∈ gridSliceSet (X := X) (Ω := Ω) n :=
    ⟨trivial, trivial, ⟨i, rfl⟩⟩
  have hspec := (ContinuousMap.exists_restrict_eq (isClosed_gridSliceSet n)
    (gridSliceRestrictedMap σFam)).choose_spec
  have hval := congrArg (fun g : C(gridSliceSet (X := X) (Ω := Ω) n, ℝ) ↦
    g ⟨(x, (w, gridPointUnitInterval i)), hm⟩) hspec
  change ((ContinuousMap.exists_restrict_eq (isClosed_gridSliceSet n)
      (gridSliceRestrictedMap σFam)).choose) (x, (w, gridPointUnitInterval i)) =
    gridSliceRestrictedMap σFam ⟨(x, (w, gridPointUnitInterval i)), hm⟩ at hval
  rw [hval]
  let e : Fin n ≃ Set.range (gridPointUnitInterval (n := n)) :=
    Equiv.ofInjective (gridPointUnitInterval (n := n)) gridPointUnitInterval_injective
  have he : e.symm ⟨gridPointUnitInterval i, ⟨i, rfl⟩⟩ = i := e.symm_apply_apply i
  change σFam (e.symm ⟨gridPointUnitInterval i, ⟨i, rfl⟩⟩) (x, w) = σFam i (x, w)
  rw [he]

end TietzeActivationExtension

section SliceMeasureAndInclusion

/-- Slice product probability measure $\pi \otimes \delta_r \in P(\Omega \times [0, 1])$. -/
@[expose]
def paramSliceMeasure {Ω : Type*} [MeasurableSpace Ω] (π : ProbabilityMeasure Ω)
    (r : unitInterval) : ProbabilityMeasure (Ω × unitInterval) :=
  ⟨(π : Measure Ω).prod (Measure.dirac r), inferInstance⟩

theorem paramSliceMeasure_def {Ω : Type*} [MeasurableSpace Ω] (π : ProbabilityMeasure Ω)
    (r : unitInterval) :
    paramSliceMeasure π r = ⟨(π : Measure Ω).prod (Measure.dirac r), inferInstance⟩ := by rfl

@[simp, grind =]
theorem coe_paramSliceMeasure {Ω : Type*} [MeasurableSpace Ω] (π : ProbabilityMeasure Ω)
    (r : unitInterval) :
    (paramSliceMeasure π r : Measure (Ω × unitInterval)) =
      (π : Measure Ω).prod (Measure.dirac r) := by rfl

/-- Slice product measures at distinct points $r_1 \ne r_2$ are mutually singular. -/
theorem paramSliceMeasure_mutuallySingular_of_ne {Ω : Type*} [MeasurableSpace Ω]
    (π₁ π₂ : ProbabilityMeasure Ω) {r₁ r₂ : unitInterval} (hr : r₁ ≠ r₂) :
    (paramSliceMeasure π₁ r₁ : Measure (Ω × unitInterval)) ⟂ₘ
      (paramSliceMeasure π₂ r₂ : Measure (Ω × unitInterval)) := by
  refine ⟨Set.univ ×ˢ ({r₁}ᶜ : Set unitInterval),
    MeasurableSet.univ.prod (measurableSet_singleton r₁).compl, ?_, ?_⟩
  · rw [coe_paramSliceMeasure, Measure.prod_prod,
      Measure.dirac_apply' r₁ (measurableSet_singleton r₁).compl,
      indicator_of_notMem (by simp), mul_zero]
  · have hcompl : (Set.univ ×ˢ ({r₁}ᶜ : Set unitInterval))ᶜ =
        (Set.univ : Set Ω) ×ˢ ({r₁} : Set unitInterval) := by ext ⟨w, t⟩; simp
    rw [hcompl, coe_paramSliceMeasure, Measure.prod_prod,
      Measure.dirac_apply' r₂ (measurableSet_singleton r₁),
      indicator_of_notMem (Set.mem_singleton_iff.not.mpr hr.symm), mul_zero]

/-- Pairwise mutual singularity of `i ↦ paramSliceMeasure (π i) (gridPointUnitInterval i)`. -/
theorem isMutuallySingularIndexed_paramSliceMeasure {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (π : Fin n → ProbabilityMeasure Ω) :
    IsMutuallySingularIndexed (fun i ↦ paramSliceMeasure (π i) (gridPointUnitInterval i)) :=
  isMutuallySingularIndexed_iff.mpr fun _ _ hij ↦
    paramSliceMeasure_mutuallySingular_of_ne _ _ (gridPointUnitInterval_injective.ne hij)

/-- Canonical linear isometric lift $\iota : L^p(\Omega, \pi_0) \to_{\ell i}
L^p(\Omega \times [0, 1], \pi_0 \otimes \delta_r)$ (`1 ≤ p ≤ ∞`). -/
def paramSliceLiftLp {Ω : Type*} [MeasurableSpace Ω] (π₀ : ProbabilityMeasure Ω)
    (r : unitInterval) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (π₀ : Measure Ω) →ₗᵢ[ℝ]
      Lp ℝ p (paramSliceMeasure π₀ r : Measure (Ω × unitInterval)) :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst measurePreserving_fst

theorem paramSliceLiftLp_def {Ω : Type*} [MeasurableSpace Ω] (π₀ : ProbabilityMeasure Ω)
    (r : unitInterval) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    paramSliceLiftLp π₀ r p = Lp.compMeasurePreservingₗᵢ ℝ Prod.fst measurePreserving_fst := by rfl

theorem coeFn_paramSliceLiftLp_ae_eq {Ω : Type*} [MeasurableSpace Ω] (π₀ : ProbabilityMeasure Ω)
    (r : unitInterval) (p : ℝ≥0∞) [Fact (1 ≤ p)] (h : Lp ℝ p (π₀ : Measure Ω)) :
    (paramSliceLiftLp π₀ r p h : Ω × unitInterval → ℝ) =ᵐ[(paramSliceMeasure π₀ r : Measure _)]
      fun z ↦ h z.1 :=
  Lp.coeFn_compMeasurePreserving h measurePreserving_fst

/-- $(\pi_0 \otimes \delta_r)$-a.e. agreement of `paramSliceLiftLp` with
$(w, s) \mapsto \mathbf{1}_{\{r\}}(s)\,h(w)$. -/
theorem coeFn_paramSliceLiftLp_ae_eq_ite {Ω : Type*} [MeasurableSpace Ω]
    (π₀ : ProbabilityMeasure Ω) (r : unitInterval) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (h : Lp ℝ p (π₀ : Measure Ω)) :
    (paramSliceLiftLp π₀ r p h : Ω × unitInterval → ℝ) =ᵐ[(paramSliceMeasure π₀ r : Measure _)]
      fun z ↦ if z.2 = r then h z.1 else 0 := by
  have hnull : (paramSliceMeasure π₀ r : Measure (Ω × unitInterval))
      (Set.univ ×ˢ ({r}ᶜ : Set unitInterval)) = 0 := by
    rw [coe_paramSliceMeasure, Measure.prod_prod,
      Measure.dirac_apply' r (measurableSet_singleton r).compl,
      indicator_of_notMem (by simp), mul_zero]
  have hae_eq_r : ∀ᵐ z ∂(paramSliceMeasure π₀ r : Measure (Ω × unitInterval)), z.2 = r := by
    rw [eventually_iff, mem_ae_iff]; convert hnull using 2; ext ⟨w, t⟩; simp
  filter_upwards [coeFn_paramSliceLiftLp_ae_eq π₀ r p h, hae_eq_r] with z hz hzr
  rw [hz, ite_eq_left hzr]

section ParameterLift

variable {X Ω : Type*} [MetricSpace X]
  [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

/-- Exact intertwining $B(\iota(h)) = A(h)$ when `σExt` extends `σ₀` on slice `r`. -/
theorem pNormRKBSTriple_rkbsMap_paramSliceLiftLp (σ₀ : C(X × Ω, ℝ))
    (σExt : C(X × (Ω × unitInterval), ℝ)) (π₀ : ProbabilityMeasure Ω) (r : unitInterval)
    (hext : ∀ (x : X) (w : Ω), σExt (x, (w, r)) = σ₀ (x, w))
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (h : Lp ℝ p (π₀ : Measure Ω)) :
    (pNormRKBSTriple σExt (paramSliceMeasure π₀ r) p q hp).rkbsMap
        (paramSliceLiftLp π₀ r p h) =
      (pNormRKBSTriple σ₀ π₀ p q hp).rkbsMap h := by
  ext x
  rw [pNormRKBSTriple_rkbsMap_apply, pNormRKBSTriple_rkbsMap_apply]
  have hcongr : ∫ z, σExt (x, z) * paramSliceLiftLp π₀ r p h z
      ∂(paramSliceMeasure π₀ r : Measure (Ω × unitInterval)) =
      ∫ z, σExt (x, z) * h z.1 ∂(paramSliceMeasure π₀ r : Measure (Ω × unitInterval)) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_paramSliceLiftLp_ae_eq π₀ r p h] with z hz; rw [hz]
  have hfm : AEStronglyMeasurable (fun z : Ω × unitInterval ↦ σExt (x, z) * h z.1)
      (Measure.map (fun w : Ω ↦ (w, r)) (π₀ : Measure Ω)) := by
    rw [← Measure.prod_dirac r, ← coe_paramSliceMeasure]
    exact (σExt.curry x).continuous.aestronglyMeasurable.mul <|
      (Lp.aestronglyMeasurable (paramSliceLiftLp π₀ r p h)).congr
        (coeFn_paramSliceLiftLp_ae_eq π₀ r p h)
  rw [hcongr, coe_paramSliceMeasure, Measure.prod_dirac r,
    integral_map measurable_prodMk_right.aemeasurable hfm]
  exact integral_congr_ae (.of_forall fun w ↦ by dsimp; rw [hext x w])

/-- Exact kernel pullback identity $\iota^{-1}(\ker B) = \ker A$ for `paramSliceLiftLp`. -/
theorem preimage_ker_paramSliceLiftLp_eq_ker (σ₀ : C(X × Ω, ℝ))
    (σExt : C(X × (Ω × unitInterval), ℝ)) (π₀ : ProbabilityMeasure Ω) (r : unitInterval)
    (hext : ∀ (x : X) (w : Ω), σExt (x, (w, r)) = σ₀ (x, w))
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    (LinearMap.ker (pNormRKBSTriple σExt (paramSliceMeasure π₀ r) p q hp).rkbsMap).comap
        (paramSliceLiftLp π₀ r p).toLinearMap =
      LinearMap.ker (pNormRKBSTriple σ₀ π₀ p q hp).rkbsMap := by
  ext h
  simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearIsometry.coe_toLinearMap,
    pNormRKBSTriple_rkbsMap_paramSliceLiftLp σ₀ σExt π₀ r hext p q hp h]

/-- **Parameter-extension $p$-norm RKBS inclusion (`1 ≤ p < ∞`)**: if `σExt` extends `σ₀` at `r`,
$\mathcal{L}_{\sigma_0}^p(\Omega, \pi_0) \subseteq
\mathcal{L}_{\sigma_{\mathrm{ext}}}^p(\Omega \times [0, 1], \pi_0 \otimes \delta_r)$. -/
theorem pNormRKBS_toSubmodule_le_paramSliceMeasure_of_extends (σ₀ : C(X × Ω, ℝ))
    (σExt : C(X × (Ω × unitInterval), ℝ)) (π₀ : ProbabilityMeasure Ω) (r : unitInterval)
    (hext : ∀ (x : X) (w : Ω), σExt (x, (w, r)) = σ₀ (x, w))
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    (pNormRKBS σ₀ π₀ p q hp).toSubmodule ≤
      (pNormRKBS σExt (paramSliceMeasure π₀ r) p q hp).toSubmodule := by
  rintro f ⟨h, rfl⟩
  exact ⟨paramSliceLiftLp π₀ r p h,
    pNormRKBSTriple_rkbsMap_paramSliceLiftLp σ₀ σExt π₀ r hext p q hp h⟩

/-- **Contractive norm bound for parameter-space extension (`1 ≤ p < ∞`)**. -/
theorem norm_pNormRKBS_paramSliceMeasure_le_of_extends (σ₀ : C(X × Ω, ℝ))
    (σExt : C(X × (Ω × unitInterval), ℝ)) (π₀ : ProbabilityMeasure Ω) (r : unitInterval)
    (hext : ∀ (x : X) (w : Ω), σExt (x, (w, r)) = σ₀ (x, w))
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (f : pNormRKBS σ₀ π₀ p q hp) :
    ‖(⟨(f : X → ℝ),
        pNormRKBS_toSubmodule_le_paramSliceMeasure_of_extends σ₀ σExt π₀ r hext p q hp
          f.mem_toSubmodule⟩ :
        pNormRKBS σExt (paramSliceMeasure π₀ r) p q hp)‖ ≤ ‖f‖ := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨h, hh_eq, hh_lt⟩ := (pNormRKBSTriple σ₀ π₀ p q hp).exists_rkbsMap_eq_and_norm_lt f hε
  let hTil := paramSliceLiftLp π₀ r p h
  have hrkbs : (pNormRKBSTriple σExt (paramSliceMeasure π₀ r) p q hp).applyCLM hTil =
      ⟨(f : X → ℝ),
        pNormRKBS_toSubmodule_le_paramSliceMeasure_of_extends σ₀ σExt π₀ r hext p q hp
          f.mem_toSubmodule⟩ :=
    RKBS.coe_injective _ <|
      (pNormRKBSTriple_rkbsMap_paramSliceLiftLp σ₀ σExt π₀ r hext p q hp h).trans hh_eq
  calc ‖(⟨(f : X → ℝ),
          pNormRKBS_toSubmodule_le_paramSliceMeasure_of_extends σ₀ σExt π₀ r hext p q hp
            f.mem_toSubmodule⟩ :
          pNormRKBS σExt (paramSliceMeasure π₀ r) p q hp)‖
      = ‖(pNormRKBSTriple σExt (paramSliceMeasure π₀ r) p q hp).applyCLM hTil‖ :=
          congrArg norm hrkbs.symm
    _ ≤ ‖hTil‖ := (pNormRKBSTriple σExt (paramSliceMeasure π₀ r) p q hp).norm_applyCLM_apply_le hTil
    _ = ‖h‖ := (paramSliceLiftLp π₀ r p).norm_map h
    _ < ‖f‖ + ε := hh_lt

/-- Specialization of `pNormRKBS_toSubmodule_le_paramSliceMeasure_of_extends` to `p = 2`. -/
theorem pNormRKBSTwo_toSubmodule_le_paramSliceMeasure_of_extends (σ₀ : C(X × Ω, ℝ))
    (σExt : C(X × (Ω × unitInterval), ℝ)) (π₀ : ProbabilityMeasure Ω) (r : unitInterval)
    (hext : ∀ (x : X) (w : Ω), σExt (x, (w, r)) = σ₀ (x, w)) :
    (pNormRKBSTwo σ₀ π₀).toSubmodule ≤
      (pNormRKBSTwo σExt (paramSliceMeasure π₀ r)).toSubmodule := by
  rw [pNormRKBSTwo_def, pNormRKBSTwo_def]
  exact pNormRKBS_toSubmodule_le_paramSliceMeasure_of_extends σ₀ σExt π₀ r hext
    2 2 ENNReal.ofNat_ne_top

/-- Specialization of `norm_pNormRKBS_paramSliceMeasure_le_of_extends` to `p = 2`. -/
theorem norm_pNormRKBSTwo_paramSliceMeasure_le_of_extends (σ₀ : C(X × Ω, ℝ))
    (σExt : C(X × (Ω × unitInterval), ℝ)) (π₀ : ProbabilityMeasure Ω) (r : unitInterval)
    (hext : ∀ (x : X) (w : Ω), σExt (x, (w, r)) = σ₀ (x, w))
    (f : pNormRKBSTwo σ₀ π₀) :
    ‖(⟨(f : X → ℝ),
        pNormRKBSTwo_toSubmodule_le_paramSliceMeasure_of_extends σ₀ σExt π₀ r hext
          f.mem_toSubmodule⟩ :
        pNormRKBSTwo σExt (paramSliceMeasure π₀ r))‖ ≤ ‖f‖ :=
  norm_pNormRKBS_paramSliceMeasure_le_of_extends σ₀ σExt π₀ r hext 2 2 ENNReal.ofNat_ne_top f

/-- **Multi-activation finite-sum $p$-norm RKBS inclusion (`1 ≤ p < ∞`, general extension)**. -/
theorem sumRKBS_pNormRKBS_le_integralRKBS_of_extends {n : ℕ}
    (σFam : Fin n → C(X × Ω, ℝ)) (π : Fin n → ProbabilityMeasure Ω)
    (σExt : C(X × (Ω × unitInterval), ℝ))
    (hext : ∀ (i : Fin n) (x : X) (w : Ω),
      σExt (x, (w, gridPointUnitInterval i)) = σFam i (x, w))
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    (sumRKBS (fun i ↦ pNormRKBS (σFam i) (π i) p q hp) p q hp
      (memℓp_evalCLM_of_finite (fun i ↦ pNormRKBS (σFam i) (π i) p q hp) q)).toSubmodule ≤
      (integralRKBS σExt).toSubmodule :=
  (sumRKBS_toSubmodule_le_of_forall_le
    (B₂ := fun i ↦ pNormRKBS σExt (paramSliceMeasure (π i) (gridPointUnitInterval i)) p q hp)
    (fun i ↦ pNormRKBS_toSubmodule_le_paramSliceMeasure_of_extends
      (σFam i) σExt (π i) (gridPointUnitInterval i) (hext i) p q hp) p q hp).trans <|
    sumRKBS_pNormRKBS_toSubmodule_le_integralRKBS σExt
      (fun i ↦ paramSliceMeasure (π i) (gridPointUnitInterval i)) p q hp

/-- **Multi-activation finite-sum $p$-norm RKBS inclusion (`1 ≤ p < ∞`, `extendedActivation`)**. -/
theorem sumRKBS_pNormRKBS_le_integralRKBS_extendedActivation {n : ℕ}
    (σFam : Fin n → C(X × Ω, ℝ)) (π : Fin n → ProbabilityMeasure Ω)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    (sumRKBS (fun i ↦ pNormRKBS (σFam i) (π i) p q hp) p q hp
      (memℓp_evalCLM_of_finite (fun i ↦ pNormRKBS (σFam i) (π i) p q hp) q)).toSubmodule ≤
      (integralRKBS (extendedActivation σFam)).toSubmodule :=
  sumRKBS_pNormRKBS_le_integralRKBS_of_extends σFam π (extendedActivation σFam)
    (extendedActivation_apply_gridPoint σFam) p q hp

/-- **Multi-activation finite-sum RKHS inclusion (`p = 2`, general extension)**:
$\sum_{i \in [n]}^2 \mathcal{L}_{\sigma_i}^2(\Omega, \pi_i) \subseteq
\mathcal{F}_{\sigma_{\mathrm{ext}}}(\mathcal{X}, \Omega \times [0, 1])$. -/
theorem sumRKBS_pNormRKBSTwo_le_integralRKBS_of_extends {n : ℕ}
    (σFam : Fin n → C(X × Ω, ℝ)) (π : Fin n → ProbabilityMeasure Ω)
    (σExt : C(X × (Ω × unitInterval), ℝ))
    (hext : ∀ (i : Fin n) (x : X) (w : Ω),
      σExt (x, (w, gridPointUnitInterval i)) = σFam i (x, w)) :
    (sumRKBS (fun i ↦ pNormRKBSTwo (σFam i) (π i)) 2 2 ENNReal.ofNat_ne_top
      (memℓp_evalCLM_of_finite (fun i ↦ pNormRKBSTwo (σFam i) (π i)) 2)).toSubmodule ≤
      (integralRKBS σExt).toSubmodule :=
  (sumRKBS_toSubmodule_le_of_forall_le
    (B₂ := fun i ↦ pNormRKBSTwo σExt (paramSliceMeasure (π i) (gridPointUnitInterval i)))
    (fun i ↦ pNormRKBSTwo_toSubmodule_le_paramSliceMeasure_of_extends
      (σFam i) σExt (π i) (gridPointUnitInterval i) (hext i))
    2 2 ENNReal.ofNat_ne_top).trans <|
    finiteSumPNormRKBSTwo_toSubmodule_le_integralRKBS_of_mutuallySingular σExt
      (isMutuallySingularIndexed_paramSliceMeasure π)

/-- **Multi-activation finite-sum RKHS inclusion (`p = 2`, Tietze `extendedActivation` form)**:
for any `σFam : Fin n → C(X × Ω, ℝ)` and `π : Fin n → ProbabilityMeasure Ω`,
$\sum_{i \in [n]}^2 \mathcal{L}_{\sigma_i}^2(\Omega, \pi_i) \subseteq
\mathcal{F}_\sigma(\mathcal{X}, \Omega \times [0, 1])$ for $\sigma =$ `extendedActivation σFam`. -/
theorem sumRKBS_pNormRKBSTwo_le_integralRKBS_extendedActivation {n : ℕ}
    (σFam : Fin n → C(X × Ω, ℝ)) (π : Fin n → ProbabilityMeasure Ω) :
    (sumRKBS (fun i ↦ pNormRKBSTwo (σFam i) (π i)) 2 2 ENNReal.ofNat_ne_top
      (memℓp_evalCLM_of_finite (fun i ↦ pNormRKBSTwo (σFam i) (π i)) 2)).toSubmodule ≤
      (integralRKBS (extendedActivation σFam)).toSubmodule :=
  sumRKBS_pNormRKBSTwo_le_integralRKBS_of_extends σFam π (extendedActivation σFam)
    (extendedActivation_apply_gridPoint σFam)

/-- Explicit $\sqrt{n}$ norm bound accompanying
`sumRKBS_pNormRKBSTwo_le_integralRKBS_extendedActivation`. -/
theorem norm_integralRKBS_extendedActivation_le_sqrt_mul {n : ℕ}
    (σFam : Fin n → C(X × Ω, ℝ)) (π : Fin n → ProbabilityMeasure Ω)
    (f : sumRKBS (fun i ↦ pNormRKBSTwo (σFam i) (π i)) 2 2 ENNReal.ofNat_ne_top
      (memℓp_evalCLM_of_finite (fun i ↦ pNormRKBSTwo (σFam i) (π i)) 2)) :
    ‖(⟨(f : X → ℝ),
        sumRKBS_pNormRKBSTwo_le_integralRKBS_extendedActivation σFam π f.mem_toSubmodule⟩ :
        integralRKBS (extendedActivation σFam))‖ ≤
      Real.sqrt n * ‖f‖ := by
  let fExt : finiteSumPNormRKBSTwo (extendedActivation σFam)
      (fun i ↦ paramSliceMeasure (π i) (gridPointUnitInterval i)) :=
    ⟨(f : X → ℝ), sumRKBS_toSubmodule_le_of_forall_le
      (fun i ↦ pNormRKBSTwo_toSubmodule_le_paramSliceMeasure_of_extends
        (σFam i) (extendedActivation σFam) (π i) (gridPointUnitInterval i)
        (extendedActivation_apply_gridPoint σFam i)) 2 2 ENNReal.ofNat_ne_top f.mem_toSubmodule⟩
  have h1 := norm_integralRKBS_le_sqrt_mul_finiteSumPNormRKBSTwo_of_mutuallySingular
    (extendedActivation σFam) (isMutuallySingularIndexed_paramSliceMeasure π) fExt
  have h2 : ‖fExt‖ ≤ ‖f‖ := norm_sumRKBS_le_of_forall_norm_le
    (fun i ↦ pNormRKBSTwo_toSubmodule_le_paramSliceMeasure_of_extends
      (σFam i) (extendedActivation σFam) (π i) (gridPointUnitInterval i)
      (extendedActivation_apply_gridPoint σFam i))
    (fun i g ↦ norm_pNormRKBSTwo_paramSliceMeasure_le_of_extends
      (σFam i) (extendedActivation σFam) (π i) (gridPointUnitInterval i)
      (extendedActivation_apply_gridPoint σFam i) g) 2 2 ENNReal.ofNat_ne_top f
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg n))

end ParameterLift

end SliceMeasureAndInclusion

end ParameterSpaceExtension

/-! ### 4. Union Characterization of the Integral RKBS -/

section UnionCharacterization

private theorem integral_rnDeriv_scaled_eq {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    {ν π : Measure Ω} [IsFiniteMeasure ν] [IsProbabilityMeasure π] {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc_top : c ≠ ⊤) (hle : c⁻¹ • ν ≤ π) (g : C(Ω, ℝ)) :
    c.toReal * ∫ w, g w * ((c⁻¹ • ν).rnDeriv π w).toReal ∂π = ∫ w, g w ∂ν := by
  have hac : c⁻¹ • ν ≪ π := Measure.absolutelyContinuous_of_le hle
  have hwd : π.withDensity ((c⁻¹ • ν).rnDeriv π) = c⁻¹ • ν :=
    Measure.withDensity_rnDeriv_eq (c⁻¹ • ν) π hac
  have hmeas : Measurable ((c⁻¹ • ν).rnDeriv π) := Measure.measurable_rnDeriv (c⁻¹ • ν) π
  have hlt_top : ∀ᵐ w ∂π, (c⁻¹ • ν).rnDeriv π w < ⊤ :=
    (Measure.rnDeriv_le_one_of_le hle).mono fun _ hw ↦ hw.trans_lt ENNReal.one_lt_top
  have hwd_int := integral_withDensity_eq_integral_toReal_smul hmeas hlt_top (g : Ω → ℝ)
  simp only [smul_eq_mul] at hwd_int
  have hcomm : ∫ w, ((c⁻¹ • ν).rnDeriv π w).toReal * g w ∂π =
      ∫ w, g w * ((c⁻¹ • ν).rnDeriv π w).toReal ∂π :=
    integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  rw [← hcomm, ← hwd_int, hwd, integral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.toReal_mul, ENNReal.mul_inv_cancel hc0 hc_top, ENNReal.toReal_one, one_mul]

variable {X Ω : Type*} [MetricSpace X]
  [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

/-- Every element `f` of `integralRKBS σ` on a nonempty parameter space `Ω` belongs to
`pNormRKBS σ π p q hp` for an explicit total-variation probability measure `π` (`1 ≤ p < ∞`). -/
theorem exists_probabilityMeasure_pNormRKBS_of_mem_integralRKBS [Nonempty Ω] (σ : C(X × Ω, ℝ))
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    {f : X → ℝ} (hf : f ∈ (integralRKBS σ).toSubmodule) :
    ∃ π : ProbabilityMeasure Ω, f ∈ (pNormRKBS σ π p q hp).toSubmodule := by
  rw [mem_integralRKBS_toSubmodule_iff] at hf
  obtain ⟨μ, hμ⟩ := hf
  set μPos : Measure Ω := μ.toSignedMeasure.toJordanDecomposition.posPart
  set μNeg : Measure Ω := μ.toSignedMeasure.toJordanDecomposition.negPart
  set tv : Measure Ω := μPos + μNeg
  by_cases hc0 : tv Set.univ = 0
  · have htv_add : μPos Set.univ + μNeg Set.univ = 0 := hc0
    have hpos0 : μPos = 0 := Measure.measure_univ_eq_zero.mp (add_eq_zero.mp htv_add).1
    have hneg0 : μNeg = 0 := Measure.measure_univ_eq_zero.mp (add_eq_zero.mp htv_add).2
    have hf0 : f = 0 := by
      ext x
      rw [hμ x, signedRieszMarkovEquiv_symm_apply_apply,
        show μ.toSignedMeasure.toJordanDecomposition.posPart = μPos from rfl,
        show μ.toSignedMeasure.toJordanDecomposition.negPart = μNeg from rfl,
        hpos0, hneg0, integral_zero_measure, sub_zero, Pi.zero_apply]
    rw [hf0]
    exact ⟨diracProba (Classical.arbitrary Ω), Submodule.zero_mem _⟩
  · set c : ℝ≥0∞ := tv Set.univ
    have hc_top : c ≠ ⊤ := measure_ne_top tv Set.univ
    let π : ProbabilityMeasure Ω :=
      ⟨c⁻¹ • tv, ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hc0 hc_top]⟩⟩
    have hle_pos : c⁻¹ • μPos ≤ (π : Measure Ω) := fun s ↦ by
      change c⁻¹ * μPos s ≤ c⁻¹ * (μPos s + μNeg s)
      exact mul_le_mul_of_nonneg_left le_self_add zero_le
    have hle_neg : c⁻¹ • μNeg ≤ (π : Measure Ω) := fun s ↦ by
      change c⁻¹ * μNeg s ≤ c⁻¹ * (μPos s + μNeg s)
      exact mul_le_mul_of_nonneg_left le_add_self zero_le
    let dPos : Ω → ℝ := fun w ↦ ((c⁻¹ • μPos).rnDeriv (π : Measure Ω) w).toReal
    let dNeg : Ω → ℝ := fun w ↦ ((c⁻¹ • μNeg).rnDeriv (π : Measure Ω) w).toReal
    let d : Ω → ℝ := fun w ↦ c.toReal * (dPos w - dNeg w)
    have hd_meas : Measurable d :=
      (((Measure.measurable_rnDeriv _ _).ennreal_toReal).sub
        ((Measure.measurable_rnDeriv _ _).ennreal_toReal)).const_mul c.toReal
    have hd_bdd : ∀ᵐ w ∂(π : Measure Ω), ‖d w‖ ≤ 2 * c.toReal := by
      filter_upwards [Measure.rnDeriv_le_one_of_le hle_pos,
        Measure.rnDeriv_le_one_of_le hle_neg] with w hw_pos hw_neg
      have h1 : dPos w ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hw_pos)
      have h2 : dNeg w ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hw_neg)
      have h1_nn : 0 ≤ dPos w := ENNReal.toReal_nonneg
      have h2_nn : 0 ≤ dNeg w := ENNReal.toReal_nonneg
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      have habs : |dPos w - dNeg w| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact (mul_le_mul_of_nonneg_left habs ENNReal.toReal_nonneg).trans_eq (mul_comm _ _)
    have hd_lp : MemLp d p (π : Measure Ω) :=
      (memLp_top_of_bound hd_meas.aestronglyMeasurable (2 * c.toReal) hd_bdd).mono_exponent le_top
    have hint_part (ν : Measure Ω) (hle : c⁻¹ • ν ≤ (π : Measure Ω)) (x : X) :
        Integrable (fun w ↦ (σ.curry x) w * ((c⁻¹ • ν).rnDeriv (π : Measure Ω) w).toReal)
          (π : Measure Ω) := by
      refine Integrable.of_bound (((σ.curry x).continuous.aestronglyMeasurable).mul
        ((Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable)) ‖σ.curry x‖ ?_
      filter_upwards [Measure.rnDeriv_le_one_of_le hle] with w hw
      have h1 : ((c⁻¹ • ν).rnDeriv (π : Measure Ω) w).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hw)
      rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans ((σ.curry x).norm_coe_le_norm w)
    refine ⟨π, mem_pNormRKBS_toSubmodule_iff σ π p q hp f |>.mpr ⟨hd_lp.toLp d, fun x ↦ ?_⟩⟩
    have hcongr : ∫ w, σ (x, w) * (hd_lp.toLp d) w ∂(π : Measure Ω) =
        ∫ w, σ (x, w) * d w ∂(π : Measure Ω) := by
      refine integral_congr_ae ?_
      filter_upwards [hd_lp.coeFn_toLp] with w hw; rw [hw]
    have hsplit : (fun w ↦ σ (x, w) * d w) =
        fun w ↦ c.toReal * ((σ.curry x) w * dPos w - (σ.curry x) w * dNeg w) := by
      ext w; dsimp [d]; ring
    rw [hcongr, hsplit, integral_const_mul,
      integral_sub (hint_part μPos hle_pos x) (hint_part μNeg hle_neg x), mul_sub,
      integral_rnDeriv_scaled_eq hc0 hc_top hle_pos (σ.curry x),
      integral_rnDeriv_scaled_eq hc0 hc_top hle_neg (σ.curry x),
      hμ x, signedRieszMarkovEquiv_symm_apply_apply]

/-- **Union characterization of the integral RKBS** (`1 ≤ p < ∞`, `[Nonempty Ω]`):
$\mathcal{F}_\sigma(\mathcal{X}, \Omega) = \bigcup_{\pi \in P(\Omega)} \mathcal{L}_\sigma^p(\pi)$
as subsets of `X → ℝ` (Spek et al. union identity). -/
theorem coe_integralRKBS_toSubmodule_eq_iUnion_pNormRKBS [Nonempty Ω] (σ : C(X × Ω, ℝ))
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    ((integralRKBS σ).toSubmodule : Set (X → ℝ)) =
      ⋃ π : ProbabilityMeasure Ω, ((pNormRKBS σ π p q hp).toSubmodule : Set (X → ℝ)) := by
  ext f; simp only [SetLike.mem_coe, Set.mem_iUnion]
  exact ⟨exists_probabilityMeasure_pNormRKBS_of_mem_integralRKBS σ p q hp,
    fun ⟨π, hπ⟩ ↦ pNormRKBS_toSubmodule_le_integralRKBS σ π p q hp hπ⟩

/-- Specialization of `coe_integralRKBS_toSubmodule_eq_iUnion_pNormRKBS` to $p = 1$. -/
theorem coe_integralRKBS_toSubmodule_eq_iUnion_pNormRKBSOne [Nonempty Ω] (σ : C(X × Ω, ℝ)) :
    ((integralRKBS σ).toSubmodule : Set (X → ℝ)) =
      ⋃ π : ProbabilityMeasure Ω, ((pNormRKBSOne σ π).toSubmodule : Set (X → ℝ)) := by
  simp_rw [pNormRKBSOne_def]
  exact coe_integralRKBS_toSubmodule_eq_iUnion_pNormRKBS σ 1 ∞ ENNReal.one_ne_top

/-- Specialization of `coe_integralRKBS_toSubmodule_eq_iUnion_pNormRKBS` to $p = 2$. -/
theorem coe_integralRKBS_toSubmodule_eq_iUnion_pNormRKBSTwo [Nonempty Ω] (σ : C(X × Ω, ℝ)) :
    ((integralRKBS σ).toSubmodule : Set (X → ℝ)) =
      ⋃ π : ProbabilityMeasure Ω, ((pNormRKBSTwo σ π).toSubmodule : Set (X → ℝ)) := by
  simp_rw [pNormRKBSTwo_def]
  exact coe_integralRKBS_toSubmodule_eq_iUnion_pNormRKBS σ 2 2 ENNReal.ofNat_ne_top

end UnionCharacterization

/-! ### 5. Non-Degenerate ReLU Integral RKBS Decomposition Benchmark on `[0, 1]` -/

section ReLUBenchmark

/-- Continuous ReLU activation $\sigma(x, w) = \max(0, x - w)$ on `unitInterval × unitInterval`. -/
def reluUnitActivation : C(unitInterval × unitInterval, ℝ) :=
  ⟨fun p ↦ max 0 ((p.1 : ℝ) - (p.2 : ℝ)),
    continuous_const.max
      ((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd))⟩

@[simp, grind =]
theorem reluUnitActivation_apply (x w : unitInterval) :
    reluUnitActivation (x, w) = max 0 ((x : ℝ) - (w : ℝ)) := by rfl

/-- Midpoint `1 / 2` in `unitInterval`. -/
def halfUnitInterval : unitInterval := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩

@[simp]
theorem coe_halfUnitInterval : (halfUnitInterval : ℝ) = 1 / 2 := by rfl

/-- Concrete non-degenerate instantiation on `unitInterval = [0, 1]` decomposing the ReLU integral
RKBS `integralRKBS reluUnitActivation` into an uncountable maximal mutually singular `sumRKBSOne`
of separable `pNormRKBSOne` summands containing both the diffuse Lebesgue summand and the atomic
Dirac summand centered at `1 / 2`, with explicit nonzero functions in each summand. -/
theorem exists_relu_unitInterval_maximalSingular_decomposition :
    let volProb : ProbabilityMeasure unitInterval :=
      (volume : Measure unitInterval).toProbabilityMeasure
    let diracHalf : ProbabilityMeasure unitInterval := diracProba halfUnitInterval
    ∃ F : Set (ProbabilityMeasure unitInterval),
      IsMaximalMutuallySingularProbFamily F ∧ ¬ F.Countable ∧
      volProb ∈ F ∧ diracHalf ∈ F ∧ volProb ≠ diracHalf ∧
      (∀ μ : F, TopologicalSpace.SeparableSpace (pNormRKBSOne reluUnitActivation μ.1)) ∧
      integralRKBS reluUnitActivation =
        sumRKBSOne (fun μ : F ↦ pNormRKBSOne reluUnitActivation μ.1)
          (memℓp_pNormRKBSOne_evalCLM_top reluUnitActivation
            (Subtype.val : F → ProbabilityMeasure unitInterval)) ∧
      (fun x : unitInterval ↦ max 0 ((x : ℝ) - 1 / 2)) ∈
        (pNormRKBSOne reluUnitActivation diracHalf).toSubmodule ∧
      (fun x : unitInterval ↦ ∫ w : unitInterval, max 0 ((x : ℝ) - (w : ℝ)) ∂volume) ∈
        (pNormRKBSOne reluUnitActivation volProb).toSubmodule ∧
      (fun x : unitInterval ↦ max 0 ((x : ℝ) - 1 / 2)) ≠ 0 := by
  intro volProb diracHalf
  have hsing : (volProb : Measure unitInterval) ⟂ₘ (diracHalf : Measure unitInterval) :=
    mutuallySingular_volume_diracProba_unitInterval halfUnitInterval
  have hne : volProb ≠ diracHalf := fun heq ↦
    diracHalf.not_mutuallySingular_self (heq ▸ hsing)
  have hpair : IsMutuallySingularProbFamily
      ({volProb, diracHalf} : Set (ProbabilityMeasure unitInterval)) := by
    rw [isMutuallySingularProbFamily_insert_iff]
    refine ⟨isMutuallySingularProbFamily_singleton diracHalf, fun μ hμ _ ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hμ; subst hμ; exact hsing.symm
  obtain ⟨F, hsub, hF⟩ := exists_isMaximalMutuallySingularProbFamily_superset hpair
  have hconst_mem (π : ProbabilityMeasure unitInterval) :
      (fun x : unitInterval ↦ ∫ w, reluUnitActivation (x, w) ∂(π : Measure unitInterval)) ∈
        (pNormRKBSOne reluUnitActivation π).toSubmodule := by
    rw [pNormRKBSOne_def, mem_pNormRKBS_toSubmodule_iff]
    refine ⟨continuousToLp (ν := (π : Measure unitInterval)) (q := 1)
      (ContinuousMap.const _ 1), fun x ↦ ?_⟩
    refine (integral_congr_ae ?_).symm
    filter_upwards [coeFn_continuousToLp (ν := (π : Measure unitInterval)) (q := 1)
      (ContinuousMap.const _ 1)] with w hw
    rw [hw, ContinuousMap.const_apply, mul_one]
  have hdirac_coe : (diracHalf : Measure unitInterval) = Measure.dirac halfUnitInterval := by
    ext A hA
    exact (diracProba_toMeasure_apply' halfUnitInterval hA).trans
      (Measure.dirac_apply' halfUnitInterval hA).symm
  have hkink_mem : (fun x : unitInterval ↦ max 0 ((x : ℝ) - 1 / 2)) ∈
      (pNormRKBSOne reluUnitActivation diracHalf).toSubmodule := by
    convert hconst_mem diracHalf using 1
    ext x; rw [hdirac_coe, integral_dirac, reluUnitActivation_apply, coe_halfUnitInterval]
  have hdiff_mem :
      (fun x : unitInterval ↦ ∫ w : unitInterval, max 0 ((x : ℝ) - (w : ℝ)) ∂volume) ∈
        (pNormRKBSOne reluUnitActivation volProb).toSubmodule := by
    convert hconst_mem volProb using 1
    ext x; simp [volProb, Measure.coe_toProbabilityMeasure]
  have hkink_ne : (fun x : unitInterval ↦ max 0 ((x : ℝ) - 1 / 2)) ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 1
    simp only [Pi.zero_apply, Set.Icc.coe_one] at hval; norm_num at hval
  exact ⟨F, hF,
    fun hFc ↦ not_isMaximalMutuallySingularProbFamily_of_countable_unitInterval hFc hF,
    hsub (Set.mem_insert _ _), hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _)), hne,
    fun μ ↦ separableSpace_pNormRKBSOne reluUnitActivation μ.1,
    integralRKBS_eq_sumRKBSOne_of_isMaximalMutuallySingularProbFamily reluUnitActivation F hF,
    hkink_mem, hdiff_mem, hkink_ne⟩

end ReLUBenchmark

end Papers.arxiv_2409_18132

end
