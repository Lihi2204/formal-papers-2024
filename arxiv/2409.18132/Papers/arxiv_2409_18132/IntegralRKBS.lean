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

public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.CompactOpen
public import Papers.arxiv_2409_18132.RKBS
public import Papers.arxiv_2409_18132.Risk
public import TauCeti.MeasureTheory.Function.L1Space.Dual
public import TauCeti.MeasureTheory.Function.Lp.Dual

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Integral RKBS, $p$-Norm RKBS, Predual Duality, and General Solutions for One-Layer Networks

This module formalizes under standard Lean axioms the hypothesis spaces of one-layer neural
networks, integral reproducing kernel Banach spaces $\mathcal{F}_\sigma(\mathcal{X}, \Omega)$,
$p$-norm reproducing kernel Banach spaces $\mathcal{L}_\sigma^p(\pi)$, predual weak* duality, and
existence of global regularized risk minimizers from Seungcheol Shin and Myungjoo Kang,
*Decomposition of one-layer neural networks via the infinite sum of reproducing kernel Banach
spaces* (`arXiv:2409.18132`, §3.3, §3.4, §4.2 separability remark, and §5.2):

1. **Integral RKBS and compactness of the integral operator**: `integralFeatureMap`,
   `integralRKBSTriple`, `integralRKBS`, `integralOperatorCLM` ($A : \mathcal{M}(\Omega) \to
   C(\mathcal{X})$), continuity of every element of $\mathcal{F}_\sigma(\mathcal{X}, \Omega)$,
   compactness of $A$ (`isCompactOperator_integralOperatorCLM`), finite-dimensionality when
   $\mathrm{im}(A)$ is closed (`finiteDimensional_range_integralOperatorCLM_of_isClosed`), and
   strict inclusion $\mathcal{F}_\sigma(\mathcal{X}, \Omega) \subsetneq C(\mathcal{X})$ on infinite
   compact metric spaces (`range_integralOperatorCLM_ssubset_univ`,
   `exists_continuousMap_not_mem_integralRKBS`).
2. **One-layer neural networks**: `ridgeActivation`, `oneLayerNet`, finite Dirac linear-combination
   representation with $\ell^1$ weight norm bound, and weak* convergence of empirical Dirac
   combinations to signed Radon measures.
3. **$p$-norm RKBS, $p = 2$ RKHS structure, contractive inclusions, and separability**:
   `lpMeasureDualEquiv` unifying $p = 1$ and $1 < p < \infty$, `continuousToLp`,
   `pNormFeatureMap`, `pNormRKBSTriple`, `pNormRKBS` (plus $p = 1$ and $p = 2$ specializations),
   continuity of elements, the Hilbert-space inner product on `pNormRKBSTwo` transported from
   $(\ker A)^\perp$ together with `pNormKernel`, `pNormKernelSection`, and reproducing property
   `inner_pNormKernelSection`, contractive $p$-norm inclusions, and separability.
4. **Predual of the integral RKBS and existence of general solutions**:
   `adjointIntegralOperatorCLM`, `integralRKBSPredual`, `integralRKBSPredualEquiv` with the
   product-measure pairing formula, weak* continuity of evaluations, finiteness of the $L$-risk,
   and `exists_general_solution_integralRKBS` (`sInf`, pointwise, and `⨅` forms).

## Main declarations

- `Papers.arxiv_2409_18132.integralFeatureMap`, `Papers.arxiv_2409_18132.integralRKBSTriple`,
  `Papers.arxiv_2409_18132.integralRKBS`, `Papers.arxiv_2409_18132.integralOperatorCLM`,
  `Papers.arxiv_2409_18132.continuous_coe_integralRKBS`,
  `Papers.arxiv_2409_18132.isCompactOperator_integralOperatorCLM`,
  `Papers.arxiv_2409_18132.finiteDimensional_range_integralOperatorCLM_of_isClosed`,
  `Papers.arxiv_2409_18132.range_integralOperatorCLM_ssubset_univ`,
  `Papers.arxiv_2409_18132.exists_continuousMap_not_mem_integralRKBS`
- `Papers.arxiv_2409_18132.ridgeActivation`, `Papers.arxiv_2409_18132.oneLayerNet`,
  `Papers.arxiv_2409_18132.oneLayerNet_eq_signedRieszMarkov_sum_dirac`,
  `Papers.arxiv_2409_18132.oneLayerNet_mem_integralRKBS`,
  `Papers.arxiv_2409_18132.norm_oneLayerNet_integralRKBS_le`,
  `Papers.arxiv_2409_18132.tendsto_sum_dirac_pairing_of_weakDual`
- `Papers.arxiv_2409_18132.lpMeasureDualEquiv`, `Papers.arxiv_2409_18132.continuousToLp`,
  `Papers.arxiv_2409_18132.pNormFeatureMap`, `Papers.arxiv_2409_18132.pNormRKBSTriple`,
  `Papers.arxiv_2409_18132.pNormRKBS`, `Papers.arxiv_2409_18132.pNormRKBSOne`,
  `Papers.arxiv_2409_18132.pNormRKBSTwo`, `Papers.arxiv_2409_18132.pNormKernel`,
  `Papers.arxiv_2409_18132.pNormKernelSection`,
  `Papers.arxiv_2409_18132.inner_pNormKernelSection`,
  `Papers.arxiv_2409_18132.pNormRKBS_toSubmodule_le_of_le`,
  `Papers.arxiv_2409_18132.norm_pNormRKBSOne_le_norm_pNormRKBSTwo`,
  `Papers.arxiv_2409_18132.separableSpace_pNormRKBS`,
  `Papers.arxiv_2409_18132.separableSpace_pNormRKBSOne`
- `Papers.arxiv_2409_18132.adjointIntegralOperatorCLM`,
  `Papers.arxiv_2409_18132.integralRKBSPredual`,
  `Papers.arxiv_2409_18132.integralRKBSPredualEquiv`,
  `Papers.arxiv_2409_18132.integralRKBSPredualEquiv_apply_eq_radonSignedMeasureProd`,
  `Papers.arxiv_2409_18132.predualDiracFeature`,
  `Papers.arxiv_2409_18132.continuous_weakDual_eval_integralRKBS`,
  `Papers.arxiv_2409_18132.lRisk_lt_top_integralRKBS`,
  `Papers.arxiv_2409_18132.exists_general_solution_integralRKBS`,
  `Papers.arxiv_2409_18132.exists_general_solution_integralRKBS_iInf`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.18132`):
- §3.3, `\label{eq. one-layer nn}` (lines 274–287): `ridgeActivation`, `oneLayerNet`,
  `oneLayerNet_eq_signedRieszMarkov_sum_dirac`, `oneLayerNet_mem_integralRKBS`,
  `norm_oneLayerNet_integralRKBS_le`, `tendsto_sum_dirac_pairing_of_weakDual`.
- §3.4, `\label{prop. A is compact operator}` (lines 288–336):
  `integralFeatureMap`, `integralRKBSTriple`, `integralRKBS`, `integralOperatorCLM`,
  `continuous_coe_integralRKBS`, `isCompactOperator_integralOperatorCLM`,
  `finiteDimensional_range_integralOperatorCLM_of_isClosed`,
  `range_integralOperatorCLM_ssubset_univ`, `exists_continuousMap_not_mem_integralRKBS`.
- §3.4, `\label{def. p-norm RKBS}` (lines 337–354) & §4.2, `\label{remark.RKBS set equality}`
  (lines 734–736): `lpMeasureDualEquiv`, `continuousToLp`, `pNormFeatureMap`, `pNormRKBSTriple`,
  `pNormRKBS`, `pNormRKBSOne`, `pNormRKBSTwo`, `instInnerProductSpacePNormRKBSTwo`, `pNormKernel`,
  `pNormKernelSection`, `inner_pNormKernelSection`, `pNormRKBS_toSubmodule_le_of_le`,
  `norm_pNormRKBSOne_le_norm_pNormRKBSTwo`, `separableSpace_pNormRKBS`,
  `separableSpace_pNormRKBSOne`.
- §5.2, `\label{thm. general solution one-layer nn}`
  (lines 915–975): `adjointIntegralOperatorCLM`, `integralRKBSPredual`, `integralRKBSPredualEquiv`,
  `integralRKBSPredualEquiv_apply_eq_radonSignedMeasureProd`, `predualDiracFeature`,
  `continuous_weakDual_eval_integralRKBS`, `lRisk_lt_top_integralRKBS`,
  `exists_general_solution_integralRKBS`, `exists_general_solution_integralRKBS_iInf`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2409_18132

/-! ### 1. Integral RKBS and Compactness of the Integral Operator -/

section IntegralRKBS

section FeatureAndSpace

variable {X Ω : Type*} [MetricSpace X]
  [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

/-- Feature map $\psi : \mathcal{X} \to \mathcal{M}(\Omega)^*$ of the integral RKBS associated
with `σ : C(X × Ω, ℝ)`, defined as $\Lambda^*(\iota(\sigma(x, \cdot)))$. -/
@[expose]
def integralFeatureMap (σ : C(X × Ω, ℝ)) (x : X) : StrongDual ℝ (RadonSignedMeasure Ω) :=
  (NormedSpace.inclusionInDoubleDual ℝ C(Ω, ℝ) (σ.curry x)).comp
    (signedRieszMarkovEquiv (K := Ω)).symm.toLinearIsometry.toContinuousLinearMap

theorem integralFeatureMap_def (σ : C(X × Ω, ℝ)) (x : X) :
    integralFeatureMap σ x =
      (NormedSpace.inclusionInDoubleDual ℝ C(Ω, ℝ) (σ.curry x)).comp
        (signedRieszMarkovEquiv (K := Ω)).symm.toLinearIsometry.toContinuousLinearMap := by rfl

@[simp, grind =]
theorem integralFeatureMap_apply (σ : C(X × Ω, ℝ)) (x : X) (μ : RadonSignedMeasure Ω) :
    integralFeatureMap σ x μ = signedRieszMarkovEquiv.symm μ (σ.curry x) := by rfl

/-- Exact dual-norm identity $\lVert \psi(x) \rVert_{\mathcal{M}(\Omega)^*} =
\lVert \sigma(x, \cdot) \rVert_{C(\Omega)}$. -/
@[simp]
theorem norm_integralFeatureMap (σ : C(X × Ω, ℝ)) (x : X) :
    ‖integralFeatureMap σ x‖ = ‖σ.curry x‖ := by
  change ‖(NormedSpace.inclusionInDoubleDual ℝ C(Ω, ℝ) (σ.curry x)).comp
    (signedRieszMarkovEquiv (K := Ω)).symm.toContinuousLinearEquiv.toContinuousLinearMap‖ =
    ‖σ.curry x‖
  rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
  exact (NormedSpace.inclusionInDoubleDualLi (E := C(Ω, ℝ)) ℝ).norm_map (σ.curry x)

/-- RKBS triple $(\mathcal{M}(\Omega), \psi, A)$ associated with `σ : C(X × Ω, ℝ)`. -/
@[expose]
def integralRKBSTriple (σ : C(X × Ω, ℝ)) : RKBSTriple X (RadonSignedMeasure Ω) :=
  RKBSTriple.ofFeatureMap (integralFeatureMap σ)

theorem integralRKBSTriple_def (σ : C(X × Ω, ℝ)) :
    integralRKBSTriple σ = RKBSTriple.ofFeatureMap (integralFeatureMap σ) := by rfl

@[simp, grind =]
theorem integralRKBSTriple_featureMap (σ : C(X × Ω, ℝ)) :
    (integralRKBSTriple σ).featureMap = integralFeatureMap σ := by rfl

@[grind =]
theorem integralRKBSTriple_rkbsMap_apply (σ : C(X × Ω, ℝ)) (μ : RadonSignedMeasure Ω) (x : X) :
    (integralRKBSTriple σ).rkbsMap μ x = signedRieszMarkovEquiv.symm μ (σ.curry x) := by rfl

/-- Integral reproducing kernel Banach space $\mathcal{F}_\sigma(\mathcal{X}, \Omega)$ associated
with `σ : C(X × Ω, ℝ)`. -/
@[expose]
def integralRKBS (σ : C(X × Ω, ℝ)) : RKBS X :=
  (integralRKBSTriple σ).toRKBS

theorem integralRKBS_def (σ : C(X × Ω, ℝ)) :
    integralRKBS σ = (integralRKBSTriple σ).toRKBS := by rfl

@[simp, grind =]
theorem integralRKBS_toSubmodule (σ : C(X × Ω, ℝ)) :
    (integralRKBS σ).toSubmodule = LinearMap.range (integralRKBSTriple σ).rkbsMap := by rfl

/-- Membership characterization for $\mathcal{F}_\sigma(\mathcal{X}, \Omega)$. -/
theorem mem_integralRKBS_toSubmodule_iff (σ : C(X × Ω, ℝ)) (f : X → ℝ) :
    f ∈ (integralRKBS σ).toSubmodule ↔
      ∃ μ : RadonSignedMeasure Ω, ∀ x : X, f x = signedRieszMarkovEquiv.symm μ (σ.curry x) := by
  rw [integralRKBS_toSubmodule, LinearMap.mem_range]
  exact exists_congr fun μ ↦ by
    rw [funext_iff]; exact forall_congr' fun x ↦ by rw [integralRKBSTriple_rkbsMap_apply, eq_comm]

/-- Fiber-infimum norm formula on $\mathcal{F}_\sigma(\mathcal{X}, \Omega)$. -/
theorem norm_integralRKBS_eq_sInf (σ : C(X × Ω, ℝ)) (f : integralRKBS σ) :
    ‖f‖ = sInf (norm '' {μ : RadonSignedMeasure Ω |
      ∀ x : X, f x = signedRieszMarkovEquiv.symm μ (σ.curry x)}) := by
  have hset : (integralRKBSTriple σ).rkbsMap ⁻¹' {(f : X → ℝ)} =
      {μ : RadonSignedMeasure Ω |
        ∀ x : X, f x = signedRieszMarkovEquiv.symm μ (σ.curry x)} := by
    ext μ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff,
      integralRKBSTriple_rkbsMap_apply, eq_comm]
  exact ((integralRKBSTriple σ).norm_eq_sInf f).trans (congrArg (fun S ↦ sInf (norm '' S)) hset)

/-- Every function `f` in `integralRKBS σ` is continuous on `X`. -/
theorem continuous_coe_integralRKBS (σ : C(X × Ω, ℝ)) (f : integralRKBS σ) :
    Continuous (f : X → ℝ) := by
  obtain ⟨μ, hμ⟩ := (integralRKBSTriple σ).mem_toRKBS_toSubmodule_iff (f : X → ℝ) |>.mp
    f.mem_toSubmodule
  have hfun : (f : X → ℝ) = fun x ↦ signedRieszMarkovEquiv.symm μ (σ.curry x) := hμ.symm
  rw [hfun]
  exact (signedRieszMarkovEquiv.symm μ).continuous.comp σ.curry.continuous

end FeatureAndSpace

section CompactInputOperator

variable {X Ω : Type*} [MetricSpace X] [CompactSpace X]
  [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

omit [MeasurableSpace Ω] [BorelSpace Ω] in
private theorem norm_curry_le_norm (σ : C(X × Ω, ℝ)) (x : X) : ‖σ.curry x‖ ≤ ‖σ‖ :=
  ContinuousMap.norm_le _ (norm_nonneg σ) |>.mpr fun w ↦ by
    simpa only [ContinuousMap.curry_apply] using σ.norm_coe_le_norm (x, w)

/-- Uniform bound $\lVert \psi(x) \rVert_{\mathcal{M}(\Omega)^*} \le \lVert \sigma \rVert$. -/
theorem norm_integralFeatureMap_le (σ : C(X × Ω, ℝ)) (x : X) :
    ‖integralFeatureMap σ x‖ ≤ ‖σ‖ := by
  rw [norm_integralFeatureMap]; exact norm_curry_le_norm σ x

/-- Pointwise evaluation bound $|f(x)| \le \lVert \sigma \rVert \cdot \lVert f \rVert$. -/
theorem abs_apply_integralRKBS_le (σ : C(X × Ω, ℝ)) (f : integralRKBS σ) (x : X) :
    |f x| ≤ ‖σ‖ * ‖f‖ :=
  ((integralRKBSTriple σ).abs_apply_le f x).trans
    (mul_le_mul_of_nonneg_right (norm_integralFeatureMap_le σ x) (norm_nonneg f))

/-- Bounded continuous-function integral operator $A : \mathcal{M}(\Omega) \to C(\mathcal{X})$
sending $\mu$ to $x \mapsto \int_\Omega \sigma(x, w)\,d\mu(w)$. -/
def integralOperatorCLM (σ : C(X × Ω, ℝ)) : RadonSignedMeasure Ω →L[ℝ] C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun μ ↦
        ⟨fun x ↦ signedRieszMarkovEquiv.symm μ (σ.curry x),
          (signedRieszMarkovEquiv.symm μ).continuous.comp σ.curry.continuous⟩
      map_add' := fun μ ν ↦ by ext x; simp [map_add]
      map_smul' := fun c μ ↦ by ext x; simp [map_smul] }
    ‖σ‖
    (fun μ ↦ ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg σ) (norm_nonneg μ)) |>.mpr fun x ↦ by
      calc ‖signedRieszMarkovEquiv.symm μ (σ.curry x)‖
          ≤ ‖signedRieszMarkovEquiv.symm μ‖ * ‖σ.curry x‖ :=
            (signedRieszMarkovEquiv.symm μ).le_opNorm (σ.curry x)
        _ = ‖μ‖ * ‖σ.curry x‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ ‖σ‖ * ‖μ‖ := by
            rw [mul_comm ‖σ‖ ‖μ‖]
            exact mul_le_mul_of_nonneg_left (norm_curry_le_norm σ x) (norm_nonneg μ))

@[simp, grind =]
theorem integralOperatorCLM_apply (σ : C(X × Ω, ℝ)) (μ : RadonSignedMeasure Ω) (x : X) :
    integralOperatorCLM σ μ x = signedRieszMarkovEquiv.symm μ (σ.curry x) := by rfl

@[simp, grind =]
theorem coe_integralOperatorCLM (σ : C(X × Ω, ℝ)) (μ : RadonSignedMeasure Ω) :
    (integralOperatorCLM σ μ : X → ℝ) = (integralRKBSTriple σ).rkbsMap μ := by rfl

/-- Pointwise operator-norm bound $\lVert A\mu \rVert_{C(\mathcal{X})} \le
\lVert \sigma \rVert \lVert \mu \rVert_{\mathcal{M}(\Omega)}$. -/
theorem norm_integralOperatorCLM_apply_le (σ : C(X × Ω, ℝ)) (μ : RadonSignedMeasure Ω) :
    ‖integralOperatorCLM σ μ‖ ≤ ‖σ‖ * ‖μ‖ :=
  ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg σ) (norm_nonneg μ)) |>.mpr fun x ↦ by
    rw [integralOperatorCLM_apply]
    calc ‖signedRieszMarkovEquiv.symm μ (σ.curry x)‖
        ≤ ‖signedRieszMarkovEquiv.symm μ‖ * ‖σ.curry x‖ :=
          (signedRieszMarkovEquiv.symm μ).le_opNorm (σ.curry x)
      _ = ‖μ‖ * ‖σ.curry x‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖σ‖ * ‖μ‖ := by
          rw [mul_comm ‖σ‖ ‖μ‖]
          exact mul_le_mul_of_nonneg_left (norm_curry_le_norm σ x) (norm_nonneg μ)

/-- Operator-norm bound $\lVert A \rVert \le \lVert \sigma \rVert_{C(\mathcal{X} \times \Omega)}$.
-/
theorem norm_integralOperatorCLM_le (σ : C(X × Ω, ℝ)) :
    ‖integralOperatorCLM σ‖ ≤ ‖σ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg σ) (norm_integralOperatorCLM_apply_le σ)

/-- **Compactness of the integral operator**: $A : \mathcal{M}(\Omega) \to C(\mathcal{X})$ is a
compact operator. -/
theorem isCompactOperator_integralOperatorCLM (σ : C(X × Ω, ℝ)) :
    IsCompactOperator (integralOperatorCLM σ) := by
  change IsCompactOperator (integralOperatorCLM σ).toLinearMap
  rw [isCompactOperator_iff_image_closedBall_subset_compact (integralOperatorCLM σ).toLinearMap
    zero_lt_one]
  let iso : C(X, ℝ) ≃ₗᵢ[ℝ] BoundedContinuousFunction X ℝ :=
    ContinuousMap.linearIsometryBoundedOfCompact X ℝ ℝ
  let B : Set (RadonSignedMeasure Ω) := Metric.closedBall 0 1
  let A_set : Set (BoundedContinuousFunction X ℝ) :=
    (fun μ ↦ iso (integralOperatorCLM σ μ)) '' B
  have h_in : ∀ (f : BoundedContinuousFunction X ℝ) (x : X),
      f ∈ A_set → f x ∈ Metric.closedBall (0 : ℝ) ‖σ‖ := by
    rintro _ x ⟨μ, hμ, rfl⟩
    have hμ1 : ‖μ‖ ≤ 1 := by simpa only [B, mem_closedBall_zero_iff] using hμ
    rw [mem_closedBall_zero_iff]
    calc ‖(iso (integralOperatorCLM σ μ)) x‖
        = ‖integralOperatorCLM σ μ x‖ := rfl
      _ ≤ ‖integralOperatorCLM σ μ‖ := (integralOperatorCLM σ μ).norm_coe_le_norm x
      _ ≤ ‖σ‖ * ‖μ‖ := norm_integralOperatorCLM_apply_le σ μ
      _ ≤ ‖σ‖ * 1 := mul_le_mul_of_nonneg_left hμ1 (norm_nonneg σ)
      _ = ‖σ‖ := mul_one _
  have h_equi : Equicontinuous ((↑) : A_set → X → ℝ) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    refine ((σ.curry.continuous.tendsto x₀).eventually (Metric.ball_mem_nhds _ hε)).mono ?_
    rintro x hx ⟨_, ⟨μ, hμ, rfl⟩⟩
    have hμ1 : ‖μ‖ ≤ 1 := by simpa only [B, mem_closedBall_zero_iff] using hμ
    change dist (integralOperatorCLM σ μ x₀) (integralOperatorCLM σ μ x) < ε
    rw [dist_comm]
    calc dist (integralOperatorCLM σ μ x) (integralOperatorCLM σ μ x₀)
        = ‖signedRieszMarkovEquiv.symm μ (σ.curry x - σ.curry x₀)‖ := by
          rw [dist_eq_norm, integralOperatorCLM_apply, integralOperatorCLM_apply, ← map_sub]
      _ ≤ ‖signedRieszMarkovEquiv.symm μ‖ * ‖σ.curry x - σ.curry x₀‖ :=
          (signedRieszMarkovEquiv.symm μ).le_opNorm _
      _ = ‖μ‖ * dist (σ.curry x) (σ.curry x₀) := by
          rw [LinearIsometryEquiv.norm_map, dist_eq_norm]
      _ ≤ 1 * dist (σ.curry x) (σ.curry x₀) := mul_le_mul_of_nonneg_right hμ1 dist_nonneg
      _ < ε := by simpa only [one_mul] using hx
  have hK_bcf : IsCompact (closure A_set) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 ‖σ‖)
      (isCompact_closedBall 0 ‖σ‖) A_set h_in h_equi
  refine ⟨iso.symm '' closure A_set, hK_bcf.image iso.symm.continuous, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact ⟨iso (integralOperatorCLM σ μ), subset_closure ⟨μ, hμ, rfl⟩, iso.symm_apply_apply _⟩

/-- If the range of `integralOperatorCLM σ` is closed in `C(X, ℝ)`, then it is finite-dimensional
over `ℝ`. -/
theorem finiteDimensional_range_integralOperatorCLM_of_isClosed (σ : C(X × Ω, ℝ))
    (hclosed : IsClosed (Set.range (integralOperatorCLM σ))) :
    FiniteDimensional ℝ (LinearMap.range (integralOperatorCLM σ).toLinearMap) := by
  let R : Submodule ℝ C(X, ℝ) := LinearMap.range (integralOperatorCLM σ).toLinearMap
  have hR_closed : IsClosed (R : Set C(X, ℝ)) := hclosed
  have : CompleteSpace R := hR_closed.completeSpace_coe
  let T₀ : RadonSignedMeasure Ω →L[ℝ] R :=
    (integralOperatorCLM σ).codRestrict R (fun μ ↦ LinearMap.mem_range_self _ μ)
  have hT₀_surj : Function.Surjective T₀ := fun ⟨_, μ, hμ⟩ ↦ ⟨μ, Subtype.ext hμ⟩
  obtain ⟨C, hC_pos, hC⟩ := T₀.exists_preimage_norm_le hT₀_surj
  have hK_op : IsCompactOperator (integralOperatorCLM σ).toLinearMap :=
    isCompactOperator_integralOperatorCLM σ
  obtain ⟨K, hK_compact, hK_sub⟩ := hK_op.image_closedBall_subset_compact C
  have hball_compact : IsCompact (Metric.closedBall (0 : R) 1) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    refine hK_compact.of_isClosed_subset
      (hR_closed.isClosedEmbedding_subtypeVal.isClosedMap _ Metric.isClosed_closedBall) ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff] at hy
    obtain ⟨μ, hμ_eq, hμ_norm⟩ := hC y
    have hμC : μ ∈ Metric.closedBall (0 : RadonSignedMeasure Ω) C := by
      rw [mem_closedBall_zero_iff]
      exact hμ_norm.trans (mul_le_of_le_one_right hC_pos.le hy)
    have hval : (y : C(X, ℝ)) = integralOperatorCLM σ μ := congrArg Subtype.val hμ_eq.symm
    exact hval ▸ hK_sub ⟨μ, hμC, rfl⟩
  exact FiniteDimensional.of_isCompact_closedBall ℝ zero_lt_one hball_compact

/-- When `X` is an infinite compact metric space, the range of `integralOperatorCLM σ` is a strict
subset of `C(X, ℝ)`. -/
theorem range_integralOperatorCLM_ssubset_univ [Infinite X] (σ : C(X × Ω, ℝ)) :
    Set.range (integralOperatorCLM σ) ⊂ Set.univ := by
  rw [ssubset_univ_iff]
  intro huniv
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have hfin_range : FiniteDimensional ℝ (LinearMap.range (integralOperatorCLM σ).toLinearMap) :=
    finiteDimensional_range_integralOperatorCLM_of_isClosed σ (huniv ▸ isClosed_univ)
  have htop : LinearMap.range (integralOperatorCLM σ).toLinearMap = ⊤ := SetLike.ext' huniv
  rw [htop] at hfin_range
  have : FiniteDimensional ℝ C(X, ℝ) :=
    Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule ℝ C(X, ℝ)) ≃ₗ[ℝ] C(X, ℝ))
  exact MeasureTheory.not_surjective_inclusionInDoubleDual_continuousMap (K := X)
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional

/-- When `X` is an infinite compact metric space, $\mathcal{F}_\sigma(\mathcal{X}, \Omega)
\subsetneq C(\mathcal{X})$: there exists `g : C(X, ℝ)` not in `(integralRKBS σ).toSubmodule`. -/
theorem exists_continuousMap_not_mem_integralRKBS [Infinite X] (σ : C(X × Ω, ℝ)) :
    ∃ g : C(X, ℝ), (g : X → ℝ) ∉ (integralRKBS σ).toSubmodule := by
  obtain ⟨g, -, hg⟩ := Set.exists_of_ssubset (range_integralOperatorCLM_ssubset_univ σ)
  refine ⟨g, fun hmem ↦ hg ?_⟩
  obtain ⟨μ, hμ⟩ := (integralRKBSTriple σ).mem_toRKBS_toSubmodule_iff (g : X → ℝ) |>.mp hmem
  exact ⟨μ, DFunLike.coe_injective ((coe_integralOperatorCLM σ μ).trans hμ)⟩

end CompactInputOperator

end IntegralRKBS

/-! ### 2. One-Layer Neural Networks and Empirical Dirac Representations -/

section OneLayerNeuralNetworks

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
  {Ω₁ : Set (EuclideanSpace ℝ (Fin d))} {Ω₂ : Set ℝ}

/-- Continuous ridge activation $\sigma(x, (\theta, b)) = g(\langle x, \theta \rangle - b)$
associated with `g : C(ℝ, ℝ)` over $X \subseteq \mathbb{R}^d$ and $\Omega_1 \times \Omega_2$. -/
def ridgeActivation (g : C(ℝ, ℝ)) : C(X × (Ω₁ × Ω₂), ℝ) :=
  ⟨fun p ↦ g (inner ℝ p.1.1 p.2.1.1 - p.2.2.1),
    g.continuous.comp
      (((continuous_subtype_val.comp continuous_fst).inner
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).sub
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))⟩

theorem ridgeActivation_def (g : C(ℝ, ℝ)) :
    (ridgeActivation g : X × (Ω₁ × Ω₂) → ℝ) = fun p ↦ g (inner ℝ p.1.1 p.2.1.1 - p.2.2.1) := by
  rfl

@[simp, grind =]
theorem ridgeActivation_apply (g : C(ℝ, ℝ)) (x : X) (θ : Ω₁) (b : Ω₂) :
    ridgeActivation (X := X) (Ω₁ := Ω₁) (Ω₂ := Ω₂) g (x, (θ, b)) =
      g (inner ℝ x.1 θ.1 - b.1) := by rfl

/-- Finite-width one-layer neural network predictor
$f(x) = \sum_{i=1}^m \eta_i g(\langle x, \theta_i \rangle - b_i)$ on `X`. -/
def oneLayerNet {m : ℕ} (g : C(ℝ, ℝ)) (η : Fin m → ℝ) (θ : Fin m → Ω₁) (b : Fin m → Ω₂)
    (x : X) : ℝ :=
  ∑ i : Fin m, η i * g (inner ℝ x.1 (θ i).1 - (b i).1)

theorem oneLayerNet_def {m : ℕ} (g : C(ℝ, ℝ)) (η : Fin m → ℝ) (θ : Fin m → Ω₁) (b : Fin m → Ω₂) :
    oneLayerNet (X := X) g η θ b =
      fun x : X ↦ ∑ i : Fin m, η i * g (inner ℝ x.1 (θ i).1 - (b i).1) := by rfl

@[simp, grind =]
theorem oneLayerNet_apply {m : ℕ} (g : C(ℝ, ℝ)) (η : Fin m → ℝ) (θ : Fin m → Ω₁)
    (b : Fin m → Ω₂) (x : X) :
    oneLayerNet (X := X) g η θ b x = ∑ i : Fin m, η i * g (inner ℝ x.1 (θ i).1 - (b i).1) := by
  rfl

section CompactDomains

variable [CompactSpace Ω₁] [CompactSpace Ω₂]

/-- Integral representation of a finite-width one-layer neural network via a linear combination of
Dirac measures $\sum_{i=1}^m \eta_i \delta_{(\theta_i, b_i)}$. -/
theorem oneLayerNet_eq_signedRieszMarkov_sum_dirac {m : ℕ} (g : C(ℝ, ℝ)) (η : Fin m → ℝ)
    (θ : Fin m → Ω₁) (b : Fin m → Ω₂) (x : X) :
    (∑ i : Fin m, η i * g (inner ℝ x.1 (θ i).1 - (b i).1)) =
      signedRieszMarkovEquiv.symm
        (∑ i : Fin m, η i • RadonSignedMeasure.dirac (θ i, b i))
        ((ridgeActivation (X := X) (Ω₁ := Ω₁) (Ω₂ := Ω₂) g).curry x) := by
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul, signedRieszMarkovEquiv_symm_dirac,
    ContinuousMap.curry_apply, ridgeActivation_apply]

/-- Every finite-width one-layer neural network belongs to
`(integralRKBS (ridgeActivation g)).toSubmodule`. -/
theorem oneLayerNet_mem_integralRKBS {m : ℕ} (g : C(ℝ, ℝ)) (η : Fin m → ℝ)
    (θ : Fin m → Ω₁) (b : Fin m → Ω₂) :
    oneLayerNet (X := X) g η θ b ∈
      (integralRKBS (ridgeActivation (X := X) (Ω₁ := Ω₁) (Ω₂ := Ω₂) g)).toSubmodule := by
  rw [mem_integralRKBS_toSubmodule_iff]
  exact ⟨∑ i : Fin m, η i • RadonSignedMeasure.dirac (θ i, b i), fun x ↦
    oneLayerNet_eq_signedRieszMarkov_sum_dirac g η θ b x⟩

/-- The integral RKBS norm of a finite-width one-layer neural network is bounded above by
$\sum_{i=1}^m |\eta_i|$. -/
theorem norm_oneLayerNet_integralRKBS_le {m : ℕ} (g : C(ℝ, ℝ)) (η : Fin m → ℝ)
    (θ : Fin m → Ω₁) (b : Fin m → Ω₂) :
    ‖(⟨oneLayerNet (X := X) g η θ b, oneLayerNet_mem_integralRKBS (X := X) g η θ b⟩ :
        integralRKBS (ridgeActivation (X := X) (Ω₁ := Ω₁) (Ω₂ := Ω₂) g))‖ ≤
      ∑ i : Fin m, |η i| := by
  let μ : RadonSignedMeasure (Ω₁ × Ω₂) :=
    ∑ i : Fin m, η i • RadonSignedMeasure.dirac (θ i, b i)
  have happ :
      (integralRKBSTriple (ridgeActivation (X := X) (Ω₁ := Ω₁) (Ω₂ := Ω₂) g)).applyCLM μ =
        ⟨oneLayerNet (X := X) g η θ b, oneLayerNet_mem_integralRKBS (X := X) g η θ b⟩ := by
    ext x; exact (oneLayerNet_eq_signedRieszMarkov_sum_dirac g η θ b x).symm
  calc ‖(⟨oneLayerNet (X := X) g η θ b, oneLayerNet_mem_integralRKBS (X := X) g η θ b⟩ :
          integralRKBS (ridgeActivation (X := X) (Ω₁ := Ω₁) (Ω₂ := Ω₂) g))‖
      = ‖(integralRKBSTriple
          (ridgeActivation (X := X) (Ω₁ := Ω₁) (Ω₂ := Ω₂) g)).applyCLM μ‖ :=
        congrArg norm happ.symm
    _ ≤ ‖μ‖ := (integralRKBSTriple _).norm_applyCLM_apply_le μ
    _ ≤ ∑ i : Fin m, ‖η i • RadonSignedMeasure.dirac (θ i, b i)‖ := norm_sum_le Finset.univ _
    _ = ∑ i : Fin m, |η i| := Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, RadonSignedMeasure.norm_dirac, mul_one]

end CompactDomains

/-- Weak* convergence of finite Dirac combinations to $\Lambda(\mu) \in C(\Omega)^*$ implies
pointwise convergence of the corresponding finite network sums to
$\int_\Omega \sigma(x, w)\,d\mu(w)$. -/
theorem tendsto_sum_dirac_pairing_of_weakDual {X₀ Ω₀ ι : Type*} [TopologicalSpace X₀]
    [MetricSpace Ω₀] [CompactSpace Ω₀] [MeasurableSpace Ω₀] [BorelSpace Ω₀]
    (σ : C(X₀ × Ω₀, ℝ)) {l : Filter ι} {m : ι → ℕ} (η : ∀ a, Fin (m a) → ℝ)
    (w : ∀ a, Fin (m a) → Ω₀) (μ : RadonSignedMeasure Ω₀)
    (hw : Tendsto (fun a ↦ StrongDual.toWeakDual
      (signedRieszMarkovEquiv.symm (∑ i : Fin (m a), η a i • RadonSignedMeasure.dirac (w a i))))
      l (𝓝 (StrongDual.toWeakDual (signedRieszMarkovEquiv.symm μ)))) (x : X₀) :
    Tendsto (fun a ↦ ∑ i : Fin (m a), η a i * σ (x, w a i)) l
      (𝓝 (signedRieszMarkovEquiv.symm μ (σ.curry x))) := by
  have heval := ((WeakDual.eval_continuous (σ.curry x)).tendsto _).comp hw
  have hfun : (fun a ↦ (StrongDual.toWeakDual
      (signedRieszMarkovEquiv.symm
        (∑ i : Fin (m a), η a i • RadonSignedMeasure.dirac (w a i)))) (σ.curry x)) =
      fun a ↦ ∑ i : Fin (m a), η a i * σ (x, w a i) := by
    ext a
    change signedRieszMarkovEquiv.symm
      (∑ i : Fin (m a), η a i • RadonSignedMeasure.dirac (w a i)) (σ.curry x) = _
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul, signedRieszMarkovEquiv_symm_dirac,
      ContinuousMap.curry_apply]
  exact hfun ▸ heval

end OneLayerNeuralNetworks

/-! ### 3. $p$-Norm RKBS, $p = 2$ RKHS Structure, Contractive Inclusion, and Separability -/

section PNormRKBS

/-- Unified finite-measure $L^q(\nu) \simeq_{\ell i} (L^p(\nu))^*$ integral-pairing isometric
isomorphism across all conjugate exponents $1 \le p < \infty$ (`hp : p ≠ ∞`), combining
`MeasureTheory.Lp.dualOneEquiv` ($p = 1$) and `MeasureTheory.Lp.dualEquiv` ($1 < p < \infty$). -/
def lpMeasureDualEquiv {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    Lp ℝ q ν ≃ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ p ν) :=
  let : q.HolderConjugate p := ENNReal.HolderConjugate.symm (p := p) (q := q)
  LinearIsometryEquiv.ofSurjective (Lp.toDual ℝ ν q p) (by
    rcases (Fact.out : 1 ≤ p).eq_or_lt with hp1 | hp_gt
    · subst hp1
      have hq_top : q = ∞ :=
        (ENNReal.HolderConjugate.symm (p := 1) (q := q)).eq_top_iff_eq_one.mpr rfl
      subst hq_top
      exact fun φ ↦ Lp.exists_toDual_eq φ
    · exact Lp.toDual_surjective hp_gt hp)

@[simp]
theorem coe_lpMeasureDualEquiv {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    let : q.HolderConjugate p := ENNReal.HolderConjugate.symm (p := p) (q := q)
    ⇑(lpMeasureDualEquiv ν p q hp) = Lp.toDual ℝ ν q p := by rfl

@[grind =]
theorem lpMeasureDualEquiv_apply {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : p ≠ ∞) (g : Lp ℝ q ν) (h : Lp ℝ p ν) :
    lpMeasureDualEquiv ν p q hp g h = ∫ w, g w * h w ∂ν := by
  let : q.HolderConjugate p := ENNReal.HolderConjugate.symm (p := p) (q := q)
  exact Lp.toDual_apply g h

@[simp]
theorem integral_lpMeasureDualEquiv_symm_mul {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : p ≠ ∞) (Λ : StrongDual ℝ (Lp ℝ p ν)) (h : Lp ℝ p ν) :
    ∫ w, (lpMeasureDualEquiv ν p q hp).symm Λ w * h w ∂ν = Λ h := by
  rw [← lpMeasureDualEquiv_apply ν p q hp, LinearIsometryEquiv.apply_symm_apply]

section CompactDomainPNorm

variable {X Ω : Type*} [MetricSpace X]
  [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

/-- Canonical $L^q(\nu)$ equivalence class `[g]_{L^q(\nu)}` of `g : C(Ω, ℝ)` on a compact metric
Borel space `Ω` with finite measure `ν`. -/
def continuousToLp {ν : Measure Ω} [IsFiniteMeasure ν] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (g : C(Ω, ℝ)) : Lp ℝ q ν :=
  ContinuousMap.toLp q ν ℝ g

theorem continuousToLp_def {ν : Measure Ω} [IsFiniteMeasure ν] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (g : C(Ω, ℝ)) : continuousToLp (ν := ν) (q := q) g = ContinuousMap.toLp q ν ℝ g := by rfl

theorem coeFn_continuousToLp {ν : Measure Ω} [IsFiniteMeasure ν] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (g : C(Ω, ℝ)) : (continuousToLp (ν := ν) (q := q) g : Ω → ℝ) =ᵐ[ν] g :=
  ContinuousMap.coeFn_toLp (p := q) ν g

/-- Feature map $\psi(x) = \Xi([\sigma(x, \cdot)]_{L^q(\pi)})$ of $\mathcal{L}_\sigma^p(\pi)$. -/
@[expose]
def pNormFeatureMap (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) (x : X) :
    StrongDual ℝ (Lp ℝ p (π : Measure Ω)) :=
  lpMeasureDualEquiv (π : Measure Ω) p q hp (continuousToLp (σ.curry x))

theorem pNormFeatureMap_def (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) (x : X) :
    pNormFeatureMap σ π p q hp x =
      lpMeasureDualEquiv (π : Measure Ω) p q hp (continuousToLp (σ.curry x)) := by rfl

@[simp, grind =]
theorem pNormFeatureMap_apply (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) (x : X)
    (h : Lp ℝ p (π : Measure Ω)) :
    pNormFeatureMap σ π p q hp x h = ∫ w, σ (x, w) * h w ∂(π : Measure Ω) := by
  rw [pNormFeatureMap_def, lpMeasureDualEquiv_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_continuousToLp (ν := (π : Measure Ω)) (q := q) (σ.curry x)] with w hw
  rw [hw, ContinuousMap.curry_apply]

/-- RKBS triple $(L^p(\pi), \psi, A)$ of the $p$-norm RKBS associated with `σ` and `π`. -/
@[expose]
def pNormRKBSTriple (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    RKBSTriple X (Lp ℝ p (π : Measure Ω)) :=
  RKBSTriple.ofFeatureMap (pNormFeatureMap σ π p q hp)

theorem pNormRKBSTriple_def (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    pNormRKBSTriple σ π p q hp = RKBSTriple.ofFeatureMap (pNormFeatureMap σ π p q hp) := by rfl

@[simp, grind =]
theorem pNormRKBSTriple_featureMap (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    (pNormRKBSTriple σ π p q hp).featureMap = pNormFeatureMap σ π p q hp := by rfl

@[grind =]
theorem pNormRKBSTriple_rkbsMap_apply (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (h : Lp ℝ p (π : Measure Ω)) (x : X) :
    (pNormRKBSTriple σ π p q hp).rkbsMap h x = ∫ w, σ (x, w) * h w ∂(π : Measure Ω) := by
  rw [pNormRKBSTriple_def, RKBSTriple.ofFeatureMap_rkbsMap_apply, pNormFeatureMap_apply]

/-- **$p$-norm reproducing kernel Banach space $\mathcal{L}_\sigma^p(\pi)$** (`1 ≤ p < ∞`). -/
@[expose]
def pNormRKBS (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) : RKBS X :=
  (pNormRKBSTriple σ π p q hp).toRKBS

theorem pNormRKBS_def (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    pNormRKBS σ π p q hp = (pNormRKBSTriple σ π p q hp).toRKBS := by rfl

@[simp, grind =]
theorem pNormRKBS_toSubmodule (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    (pNormRKBS σ π p q hp).toSubmodule =
      LinearMap.range (pNormRKBSTriple σ π p q hp).rkbsMap := by rfl

/-- Membership characterization for $\mathcal{L}_\sigma^p(\pi)$. -/
theorem mem_pNormRKBS_toSubmodule_iff (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) (f : X → ℝ) :
    f ∈ (pNormRKBS σ π p q hp).toSubmodule ↔
      ∃ h : Lp ℝ p (π : Measure Ω), ∀ x : X, f x = ∫ w, σ (x, w) * h w ∂(π : Measure Ω) := by
  rw [pNormRKBS_toSubmodule, LinearMap.mem_range]
  exact exists_congr fun h ↦ by
    rw [funext_iff]; exact forall_congr' fun x ↦ by rw [pNormRKBSTriple_rkbsMap_apply, eq_comm]

/-- Fiber-infimum norm formula on $\mathcal{L}_\sigma^p(\pi)$. -/
theorem norm_pNormRKBS_eq_sInf (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (f : pNormRKBS σ π p q hp) :
    ‖f‖ = sInf (norm '' {h : Lp ℝ p (π : Measure Ω) |
      ∀ x : X, f x = ∫ w, σ (x, w) * h w ∂(π : Measure Ω)}) := by
  have hset : (pNormRKBSTriple σ π p q hp).rkbsMap ⁻¹' {(f : X → ℝ)} =
      {h : Lp ℝ p (π : Measure Ω) |
        ∀ x : X, f x = ∫ w, σ (x, w) * h w ∂(π : Measure Ω)} := by
    ext h
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff,
      pNormRKBSTriple_rkbsMap_apply, eq_comm]
  exact ((pNormRKBSTriple σ π p q hp).norm_eq_sInf f).trans
    (congrArg (fun S ↦ sInf (norm '' S)) hset)

/-- Continuity of `x ↦ pNormFeatureMap σ π p q hp x` into `StrongDual ℝ (Lp ℝ p π)`. -/
theorem continuous_pNormFeatureMap (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    Continuous (pNormFeatureMap σ π p q hp) :=
  (lpMeasureDualEquiv (π : Measure Ω) p q hp).continuous.comp
    ((ContinuousMap.toLp q (π : Measure Ω) ℝ).continuous.comp σ.curry.continuous)

/-- Every function `f` in `pNormRKBS σ π p q hp` is continuous on `X`. -/
theorem continuous_coe_pNormRKBS (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (f : pNormRKBS σ π p q hp) : Continuous (f : X → ℝ) := by
  obtain ⟨h, hh⟩ := (pNormRKBSTriple σ π p q hp).mem_toRKBS_toSubmodule_iff (f : X → ℝ) |>.mp
    f.mem_toSubmodule
  have hfun : (f : X → ℝ) = fun x ↦ (ContinuousLinearMap.apply ℝ ℝ h)
      (pNormFeatureMap σ π p q hp x) := by ext x; rw [← hh]; rfl
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ ℝ h).continuous.comp (continuous_pNormFeatureMap σ π p q hp)

/-- Specialization of `pNormRKBSTriple` to $p = 1, q = \infty$. -/
@[expose]
def pNormRKBSTripleOne (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) :
    RKBSTriple X (Lp ℝ 1 (π : Measure Ω)) :=
  pNormRKBSTriple σ π 1 ∞ ENNReal.one_ne_top

theorem pNormRKBSTripleOne_def (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) :
    pNormRKBSTripleOne σ π = pNormRKBSTriple σ π 1 ∞ ENNReal.one_ne_top := by rfl

/-- Specialization of `pNormRKBS` to $p = 1, q = \infty$ ($\mathcal{L}_\sigma^1(\pi)$). -/
@[expose]
def pNormRKBSOne (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) : RKBS X :=
  (pNormRKBSTripleOne σ π).toRKBS

theorem pNormRKBSOne_def (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) :
    pNormRKBSOne σ π = pNormRKBS σ π 1 ∞ ENNReal.one_ne_top := by rfl

/-- Specialization of `pNormRKBSTriple` to $p = 2, q = 2$. -/
@[expose]
def pNormRKBSTripleTwo (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) :
    RKBSTriple X (Lp ℝ 2 (π : Measure Ω)) :=
  pNormRKBSTriple σ π 2 2 ENNReal.ofNat_ne_top

theorem pNormRKBSTripleTwo_def (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) :
    pNormRKBSTripleTwo σ π = pNormRKBSTriple σ π 2 2 ENNReal.ofNat_ne_top := by rfl

/-- Specialization of `pNormRKBS` to $p = 2, q = 2$ (the RKHS $\mathcal{L}_\sigma^2(\pi)$). -/
@[expose]
def pNormRKBSTwo (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) : RKBS X :=
  (pNormRKBSTripleTwo σ π).toRKBS

theorem pNormRKBSTwo_def (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) :
    pNormRKBSTwo σ π = pNormRKBS σ π 2 2 ENNReal.ofNat_ne_top := by rfl

/-! #### Hilbert-space structure and reproducing kernel on $\mathcal{L}_\sigma^2(\pi)$ -/

private def quotientEquivOrthogonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (K : Submodule ℝ H) [IsClosed (K : Set H)] :
    (H ⧸ K) ≃ₗᵢ[ℝ] Kᗮ :=
  have : K.HasOrthogonalProjection := inferInstance
  have : Kᗮ.HasOrthogonalProjection := inferInstance
  ({ toLinearEquiv := (K.quotientEquivOfIsCompl Kᗮ K.isCompl_orthogonal).symm
     norm_map' := fun u ↦ by
       change ‖(Submodule.Quotient.mk (u : H) : H ⧸ K)‖ = ‖u‖
       refine le_antisymm (Submodule.Quotient.norm_mk_le K (u : H)) ?_
       refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
       obtain ⟨w, hw_mk, hw_lt⟩ :=
         Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk (u : H) : H ⧸ K) hε
       have hsub : w - (u : H) ∈ K := (Submodule.Quotient.eq K).mp hw_mk
       have hproj : Kᗮ.starProjection w = (u : H) := by
         have hw_split : w = (u : H) + (w - (u : H)) := (add_sub_cancel (u : H) w).symm
         rw [hw_split, map_add, Submodule.starProjection_eq_self_iff.mpr u.2,
           Submodule.starProjection_orthogonal_apply_eq_zero hsub, add_zero]
       have hu_le_w : ‖(u : H)‖ ≤ ‖w‖ := by
         rw [← hproj]
         exact (Kᗮ.starProjection.le_opNorm w).trans
           (mul_le_of_le_one_left (norm_nonneg w) Kᗮ.starProjection_norm_le)
       exact hu_le_w.trans_lt hw_lt } : Kᗮ ≃ₗᵢ[ℝ] (H ⧸ K)).symm

private theorem coe_quotientEquivOrthogonal_mk {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (K : Submodule ℝ H) [IsClosed (K : Set H)] (h : H) :
    ((quotientEquivOrthogonal K (Submodule.Quotient.mk h) : Kᗮ) : H) = Kᗮ.starProjection h := by
  have : K.HasOrthogonalProjection := inferInstance
  have : Kᗮ.HasOrthogonalProjection := inferInstance
  have hdecomp : (Submodule.Quotient.mk h : H ⧸ K) =
      Submodule.Quotient.mk (Kᗮ.starProjection h) := by
    rw [Submodule.Quotient.eq,
      (eq_sub_of_add_eq (K.starProjection_add_starProjection_orthogonal h)).symm]
    exact Submodule.starProjection_apply_mem K h
  rw [hdecomp]
  let u : Kᗮ := ⟨Kᗮ.starProjection h, Submodule.starProjection_apply_mem Kᗮ h⟩
  change ((quotientEquivOrthogonal K ((quotientEquivOrthogonal K).symm u) : Kᗮ) : H) = (u : H)
  rw [LinearIsometryEquiv.apply_symm_apply]

/-- Canonical linear isometric isomorphism from `pNormRKBSTwo σ π` onto
`(LinearMap.ker (pNormRKBSTripleTwo σ π).rkbsMap)ᗮ` in $L^2(\pi)$. -/
def pNormRKBSTwoOrthogonalEquiv (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) :
    pNormRKBSTwo σ π ≃ₗᵢ[ℝ] (LinearMap.ker (pNormRKBSTripleTwo σ π).rkbsMap)ᗮ :=
  (pNormRKBSTripleTwo σ π).quotientEquiv.symm.trans
    (quotientEquivOrthogonal (LinearMap.ker (pNormRKBSTripleTwo σ π).rkbsMap))

@[simp]
theorem coe_pNormRKBSTwoOrthogonalEquiv_applyCLM (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω)
    (h : Lp ℝ 2 (π : Measure Ω)) :
    ((pNormRKBSTwoOrthogonalEquiv σ π ((pNormRKBSTripleTwo σ π).applyCLM h) :
      (LinearMap.ker (pNormRKBSTripleTwo σ π).rkbsMap)ᗮ) : Lp ℝ 2 (π : Measure Ω)) =
      (LinearMap.ker (pNormRKBSTripleTwo σ π).rkbsMap)ᗮ.starProjection h := by
  change ((quotientEquivOrthogonal _
    ((pNormRKBSTripleTwo σ π).quotientEquiv.symm ((pNormRKBSTripleTwo σ π).applyCLM h)) : _) :
    Lp ℝ 2 (π : Measure Ω)) = _
  rw [RKBSTriple.quotientEquiv_symm_applyCLM, coe_quotientEquivOrthogonal_mk]

/-- Hilbert-space `InnerProductSpace ℝ` structure on `pNormRKBSTwo σ π`
($\mathcal{L}_\sigma^2(\pi)$) compatible with its `RKBS` norm. -/
instance instInnerProductSpacePNormRKBSTwo (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) :
    InnerProductSpace ℝ (pNormRKBSTwo σ π) where
  inner f g := inner ℝ (pNormRKBSTwoOrthogonalEquiv σ π f) (pNormRKBSTwoOrthogonalEquiv σ π g)
  norm_sq_eq_re_inner f := by
    rw [← (pNormRKBSTwoOrthogonalEquiv σ π).norm_map f]
    exact InnerProductSpace.norm_sq_eq_re_inner (pNormRKBSTwoOrthogonalEquiv σ π f)
  conj_inner_symm f g :=
    InnerProductSpace.conj_inner_symm
      (pNormRKBSTwoOrthogonalEquiv σ π f) (pNormRKBSTwoOrthogonalEquiv σ π g)
  add_left f₁ f₂ g := by
    change inner ℝ (pNormRKBSTwoOrthogonalEquiv σ π (f₁ + f₂)) _ = _
    rw [map_add]; exact InnerProductSpace.add_left _ _ _
  smul_left f g r := by
    change inner ℝ (pNormRKBSTwoOrthogonalEquiv σ π (r • f)) _ = _
    rw [map_smul]; exact InnerProductSpace.smul_left _ _ _

theorem inner_pNormRKBSTwo_def (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω)
    (f g : pNormRKBSTwo σ π) :
    inner ℝ f g =
      inner ℝ (pNormRKBSTwoOrthogonalEquiv σ π f) (pNormRKBSTwoOrthogonalEquiv σ π g) := by rfl

/-- Reproducing kernel $k(x, y) = \int_\Omega \sigma(x, w)\sigma(y, w)\,d\pi(w)$ of
$\mathcal{L}_\sigma^2(\pi)$. -/
def pNormKernel (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (x y : X) : ℝ :=
  ∫ w, σ (x, w) * σ (y, w) ∂(π : Measure Ω)

omit [CompactSpace Ω] [BorelSpace Ω] in
theorem pNormKernel_def (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (x y : X) :
    pNormKernel σ π x y = ∫ w, σ (x, w) * σ (y, w) ∂(π : Measure Ω) := by rfl

omit [CompactSpace Ω] [BorelSpace Ω] in
theorem pNormKernel_symm (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (x y : X) :
    pNormKernel σ π x y = pNormKernel σ π y x := by simp only [pNormKernel_def, mul_comm]

/-- Kernel section $k(\cdot, y) \in \mathcal{L}_\sigma^2(\pi)$ representing evaluation at `y : X`.
-/
def pNormKernelSection (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (y : X) : pNormRKBSTwo σ π :=
  (pNormRKBSTripleTwo σ π).applyCLM (continuousToLp (σ.curry y))

theorem pNormKernelSection_def (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (y : X) :
    pNormKernelSection σ π y =
      (pNormRKBSTripleTwo σ π).applyCLM (continuousToLp (σ.curry y)) := by rfl

@[simp, grind =]
theorem pNormKernelSection_apply (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (y x : X) :
    pNormKernelSection σ π y x = pNormKernel σ π x y := by
  change (pNormRKBSTripleTwo σ π).applyCLM (continuousToLp (σ.curry y)) x = _
  rw [RKBSTriple.applyCLM_apply, pNormRKBSTripleTwo_def, pNormRKBSTriple_featureMap,
    pNormFeatureMap_apply, pNormKernel_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_continuousToLp (ν := (π : Measure Ω)) (q := 2) (σ.curry y)] with w hw
  rw [hw, ContinuousMap.curry_apply]

/-- **Reproducing property of $\mathcal{L}_\sigma^2(\pi)$**: for every `f : pNormRKBSTwo σ π` and
`y : X`, $\langle f, k(\cdot, y) \rangle_{\mathcal{L}_\sigma^2(\pi)} = f(y)$. -/
@[simp]
theorem inner_pNormKernelSection (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω)
    (f : pNormRKBSTwo σ π) (y : X) :
    inner ℝ f (pNormKernelSection σ π y) = f y := by
  let K := LinearMap.ker (pNormRKBSTripleTwo σ π).rkbsMap
  have : K.HasOrthogonalProjection := inferInstance
  have : Kᗮ.HasOrthogonalProjection := inferInstance
  let u : Kᗮ := pNormRKBSTwoOrthogonalEquiv σ π f
  have hf_eq : (pNormRKBSTripleTwo σ π).applyCLM (u : Lp ℝ 2 (π : Measure Ω)) = f := by
    apply (pNormRKBSTwoOrthogonalEquiv σ π).injective
    apply Subtype.ext
    rw [coe_pNormRKBSTwoOrthogonalEquiv_applyCLM, Submodule.starProjection_eq_self_iff.mpr u.2]
  have hfy : f y = (pNormRKBSTripleTwo σ π).applyCLM (u : Lp ℝ 2 (π : Measure Ω)) y :=
    congrArg (fun g : pNormRKBSTwo σ π ↦ g y) hf_eq.symm
  rw [inner_pNormRKBSTwo_def, pNormKernelSection_def, Submodule.coe_inner,
    coe_pNormRKBSTwoOrthogonalEquiv_applyCLM, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr u.2, MeasureTheory.L2.inner_def, hfy,
    RKBSTriple.applyCLM_apply, pNormRKBSTripleTwo_def, pNormRKBSTriple_featureMap,
    pNormFeatureMap_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_continuousToLp (Ω := Ω) (ν := (π : Measure Ω)) (q := 2) (σ.curry y)]
    with w hw
  rw [Real.inner_apply, hw, ContinuousMap.curry_apply, mul_comm]

/-! #### Contractive $p$-norm inclusions and separability -/

/-- Monotonicity of $p$-norm RKBS subspaces: for $1 \le p_1 \le p_2 < \infty$ on $(\Omega, \pi)$,
$\mathcal{L}_\sigma^{p_2}(\pi) \subseteq \mathcal{L}_\sigma^{p_1}(\pi)$. -/
theorem pNormRKBS_toSubmodule_le_of_le (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω)
    {p₁ q₁ p₂ q₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ q₁)] [p₁.HolderConjugate q₁]
    [Fact (1 ≤ p₂)] [Fact (1 ≤ q₂)] [p₂.HolderConjugate q₂]
    (hp₁ : p₁ ≠ ∞) (hp₂ : p₂ ≠ ∞) (hp₁₂ : p₁ ≤ p₂) :
    (pNormRKBS σ π p₂ q₂ hp₂).toSubmodule ≤ (pNormRKBS σ π p₁ q₁ hp₁).toSubmodule := by
  intro f hf
  rw [mem_pNormRKBS_toSubmodule_iff] at hf ⊢
  obtain ⟨h, hh⟩ := hf
  have hh₁ : MemLp h p₁ (π : Measure Ω) := (Lp.memLp h).mono_exponent hp₁₂
  refine ⟨hh₁.toLp h, fun x ↦ ?_⟩
  rw [hh x]
  refine integral_congr_ae ?_
  filter_upwards [hh₁.coeFn_toLp] with w hw
  rw [hw]

/-- Contractive norm inequality $\lVert f \rVert_{\mathcal{L}_\sigma^{p_1}(\pi)} \le
\lVert f \rVert_{\mathcal{L}_\sigma^{p_2}(\pi)}$ for $1 \le p_1 \le p_2 < \infty$. -/
theorem norm_pNormRKBS_le_of_le (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω)
    {p₁ q₁ p₂ q₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ q₁)] [p₁.HolderConjugate q₁]
    [Fact (1 ≤ p₂)] [Fact (1 ≤ q₂)] [p₂.HolderConjugate q₂]
    (hp₁ : p₁ ≠ ∞) (hp₂ : p₂ ≠ ∞) (hp₁₂ : p₁ ≤ p₂) (f : pNormRKBS σ π p₂ q₂ hp₂) :
    ‖(⟨(f : X → ℝ), pNormRKBS_toSubmodule_le_of_le σ π hp₁ hp₂ hp₁₂ f.mem_toSubmodule⟩ :
        pNormRKBS σ π p₁ q₁ hp₁)‖ ≤ ‖f‖ := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨h, hh_eq, hh_lt⟩ := (pNormRKBSTriple σ π p₂ q₂ hp₂).exists_rkbsMap_eq_and_norm_lt f hε
  have hh₁ : MemLp h p₁ (π : Measure Ω) := (Lp.memLp h).mono_exponent hp₁₂
  let h' : Lp ℝ p₁ (π : Measure Ω) := hh₁.toLp h
  have hrkbs : (pNormRKBSTriple σ π p₁ q₁ hp₁).applyCLM h' =
      ⟨(f : X → ℝ), pNormRKBS_toSubmodule_le_of_le σ π hp₁ hp₂ hp₁₂ f.mem_toSubmodule⟩ := by
    apply RKBS.coe_ext
    intro x
    change (pNormRKBSTriple σ π p₁ q₁ hp₁).applyCLM h' x = f x
    have hfx : f x = (pNormRKBSTriple σ π p₂ q₂ hp₂).rkbsMap h x := (congrFun hh_eq x).symm
    rw [RKBSTriple.applyCLM_apply, pNormRKBSTriple_featureMap, pNormFeatureMap_apply,
      hfx, pNormRKBSTriple_rkbsMap_apply]
    refine integral_congr_ae ?_
    filter_upwards [hh₁.coeFn_toLp] with w hw
    rw [hw]
  have hnorm_lp : ‖h'‖ ≤ ‖h‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hh₁.coeFn_toLp]
    exact ENNReal.toReal_mono (Lp.memLp h).eLpNorm_lt_top.ne
      (eLpNorm_le_eLpNorm_of_exponent_le hp₁₂)
  calc ‖(⟨(f : X → ℝ), pNormRKBS_toSubmodule_le_of_le σ π hp₁ hp₂ hp₁₂ f.mem_toSubmodule⟩ :
          pNormRKBS σ π p₁ q₁ hp₁)‖
      = ‖(pNormRKBSTriple σ π p₁ q₁ hp₁).applyCLM h'‖ := congrArg norm hrkbs.symm
    _ ≤ ‖h'‖ := (pNormRKBSTriple σ π p₁ q₁ hp₁).norm_applyCLM_apply_le h'
    _ ≤ ‖h‖ := hnorm_lp
    _ < ‖f‖ + ε := hh_lt

/-- Explicit subspace inclusion $\mathcal{L}_\sigma^2(\pi) \subseteq \mathcal{L}_\sigma^1(\pi)$. -/
theorem pNormRKBSTwo_toSubmodule_le_pNormRKBSOne (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) :
    (pNormRKBSTwo σ π).toSubmodule ≤ (pNormRKBSOne σ π).toSubmodule :=
  pNormRKBS_toSubmodule_le_of_le σ π ENNReal.one_ne_top ENNReal.ofNat_ne_top one_le_two

/-- Explicit contractive norm inequality $\lVert f \rVert_{\mathcal{L}_\sigma^1(\pi)} \le
\lVert f \rVert_{\mathcal{L}_\sigma^2(\pi)}$ for all $f \in \mathcal{L}_\sigma^2(\pi)$. -/
theorem norm_pNormRKBSOne_le_norm_pNormRKBSTwo (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω)
    (f : pNormRKBSTwo σ π) :
    ‖(⟨(f : X → ℝ), pNormRKBSTwo_toSubmodule_le_pNormRKBSOne σ π f.mem_toSubmodule⟩ :
        pNormRKBSOne σ π)‖ ≤ ‖f‖ :=
  norm_pNormRKBS_le_of_le σ π ENNReal.one_ne_top ENNReal.ofNat_ne_top one_le_two f

/-- Every $p$-norm RKBS $\mathcal{L}_\sigma^p(\pi)$ (`1 ≤ p < ∞`) on a compact metric Borel
parameter space `Ω` is separable. -/
theorem separableSpace_pNormRKBS (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    TopologicalSpace.SeparableSpace (pNormRKBS σ π p q hp) := by
  have : TopologicalSpace.SeparableSpace (Lp ℝ p (π : Measure Ω)) :=
    (ContinuousMap.toLp_denseRange (α := Ω) (E := ℝ) (p := p) (μ := (π : Measure Ω)) (𝕜 := ℝ)
      hp).separableSpace (ContinuousMap.toLp p (π : Measure Ω) ℝ).continuous
  exact (pNormRKBSTriple σ π p q hp).surjective_applyCLM.denseRange.separableSpace
    (pNormRKBSTriple σ π p q hp).applyCLM.continuous

instance instSeparableSpacePNormRKBS (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    TopologicalSpace.SeparableSpace (pNormRKBS σ π p q hp) :=
  separableSpace_pNormRKBS σ π p q hp

/-- The $1$-norm RKBS $\mathcal{L}_\sigma^1(\pi)$ on compact metric Borel `Ω` is separable. -/
theorem separableSpace_pNormRKBSOne (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) :
    TopologicalSpace.SeparableSpace (pNormRKBSOne σ π) :=
  separableSpace_pNormRKBS σ π 1 ∞ ENNReal.one_ne_top

instance instSeparableSpacePNormRKBSOne (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) :
    TopologicalSpace.SeparableSpace (pNormRKBSOne σ π) :=
  separableSpace_pNormRKBSOne σ π

instance instSeparableSpacePNormRKBSTwo (σ : C(X × Ω, ℝ)) (π : ProbabilityMeasure Ω) :
    TopologicalSpace.SeparableSpace (pNormRKBSTwo σ π) :=
  separableSpace_pNormRKBS σ π 2 2 ENNReal.ofNat_ne_top

end CompactDomainPNorm

end PNormRKBS

/-! ### 4. Predual of the Integral RKBS and Existence of General Solutions -/

section PredualAndGeneralSolutions

section AdjointAndPredualCarrier

variable {X Ω : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Ω] [CompactSpace Ω]

private def swapContinuousMap (σ : C(X × Ω, ℝ)) : C(Ω × X, ℝ) :=
  ⟨fun p ↦ σ (p.2, p.1), σ.continuous.comp continuous_swap⟩

/-- Adjoint integral operator $A^* : \mathcal{M}(\mathcal{X}) \to C(\Omega)$ sending
$\rho \in \mathcal{M}(\mathcal{X})$ to $w \mapsto \int_{\mathcal{X}} \sigma(x, w)\,d\rho(x)$. -/
def adjointIntegralOperatorCLM (σ : C(X × Ω, ℝ)) : RadonSignedMeasure X →L[ℝ] C(Ω, ℝ) :=
  integralOperatorCLM (swapContinuousMap σ)

theorem adjointIntegralOperatorCLM_def (σ : C(X × Ω, ℝ)) :
    adjointIntegralOperatorCLM σ =
      integralOperatorCLM ⟨fun p : Ω × X ↦ σ (p.2, p.1), σ.continuous.comp continuous_swap⟩ := by
  rfl

@[simp, grind =]
theorem adjointIntegralOperatorCLM_apply (σ : C(X × Ω, ℝ)) (ρ : RadonSignedMeasure X) (w : Ω) :
    adjointIntegralOperatorCLM σ ρ w =
      signedRieszMarkovEquiv.symm ρ
        ⟨fun x ↦ σ (x, w), σ.continuous.comp (continuous_id.prodMk continuous_const)⟩ := by
  change signedRieszMarkovEquiv.symm ρ ((swapContinuousMap σ).curry w) = _; congr 1

/-- Compactness of $A^* : \mathcal{M}(\mathcal{X}) \to C(\Omega)$. -/
theorem isCompactOperator_adjointIntegralOperatorCLM (σ : C(X × Ω, ℝ)) :
    IsCompactOperator (adjointIntegralOperatorCLM σ) :=
  isCompactOperator_integralOperatorCLM (swapContinuousMap σ)

/-- Predual normed subspace $\mathcal{G}_\sigma(\Omega, \mathcal{X}) = \mathrm{im}(A^*) \le
C(\Omega, \mathbb{R})$ of $\mathcal{F}_\sigma(\mathcal{X}, \Omega)$. -/
@[expose]
def integralRKBSPredual (σ : C(X × Ω, ℝ)) : Submodule ℝ C(Ω, ℝ) :=
  LinearMap.range (adjointIntegralOperatorCLM σ).toLinearMap

theorem integralRKBSPredual_def (σ : C(X × Ω, ℝ)) :
    integralRKBSPredual σ = LinearMap.range (adjointIntegralOperatorCLM σ).toLinearMap := by rfl

@[simp]
theorem mem_integralRKBSPredual_iff (σ : C(X × Ω, ℝ)) (g : C(Ω, ℝ)) :
    g ∈ integralRKBSPredual σ ↔
      ∃ ρ : RadonSignedMeasure X, adjointIntegralOperatorCLM σ ρ = g :=
  LinearMap.mem_range

/-- Predual Dirac feature $g_{x_0} = A^*(\delta_{x_0}) \in \mathcal{G}_\sigma(\Omega, \mathcal{X})$
representing evaluation at `x₀ : X`. -/
def predualDiracFeature (σ : C(X × Ω, ℝ)) (x₀ : X) : integralRKBSPredual σ :=
  ⟨adjointIntegralOperatorCLM σ (RadonSignedMeasure.dirac x₀),
    ⟨RadonSignedMeasure.dirac x₀, rfl⟩⟩

theorem predualDiracFeature_def (σ : C(X × Ω, ℝ)) (x₀ : X) :
    predualDiracFeature σ x₀ =
      ⟨adjointIntegralOperatorCLM σ (RadonSignedMeasure.dirac x₀),
        ⟨RadonSignedMeasure.dirac x₀, rfl⟩⟩ := by rfl

@[simp, grind =]
theorem coe_predualDiracFeature (σ : C(X × Ω, ℝ)) (x₀ : X) :
    (predualDiracFeature σ x₀ : C(Ω, ℝ)) = σ.curry x₀ := by
  ext w
  change adjointIntegralOperatorCLM σ (RadonSignedMeasure.dirac x₀) w = σ (x₀, w)
  rw [adjointIntegralOperatorCLM_apply, signedRieszMarkovEquiv_symm_dirac]
  rfl

/-- Separability of the predual normed subspace `integralRKBSPredual σ ≤ C(Ω, ℝ)`. -/
instance instSeparableSpaceIntegralRKBSPredual (σ : C(X × Ω, ℝ)) :
    TopologicalSpace.SeparableSpace (integralRKBSPredual σ) :=
  inferInstance

/-- Shortcut normed additive commutative group instance on `integralRKBSPredual σ ≤ C(Ω, ℝ)`. -/
instance instNormedAddCommGroupIntegralRKBSPredual (σ : C(X × Ω, ℝ)) :
    NormedAddCommGroup (integralRKBSPredual σ) :=
  (integralRKBSPredual σ).normedAddCommGroup

/-- Shortcut real normed-space instance on `integralRKBSPredual σ ≤ C(Ω, ℝ)`. -/
instance instNormedSpaceIntegralRKBSPredual (σ : C(X × Ω, ℝ)) :
    NormedSpace ℝ (integralRKBSPredual σ) :=
  (integralRKBSPredual σ).normedSpace

end AdjointAndPredualCarrier

section DualityAndGeneralSolution

variable {X Ω : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

/-- Symmetric Fubini duality identity between `adjointIntegralOperatorCLM σ` and
`radonSignedMeasureProd`. -/
theorem signedRieszMarkov_adjointIntegralOperatorCLM_eq (σ : C(X × Ω, ℝ))
    (ρ : RadonSignedMeasure X) (μ : RadonSignedMeasure Ω) :
    signedRieszMarkovEquiv.symm μ (adjointIntegralOperatorCLM σ ρ) =
      signedRieszMarkovEquiv.symm (radonSignedMeasureProd ρ μ) σ := by
  rw [signedRieszMarkovEquiv_symm_radonSignedMeasureProd_right]
  congr 1

theorem signedRieszMarkov_integralOperatorCLM_eq (σ : C(X × Ω, ℝ))
    (ρ : RadonSignedMeasure X) (μ : RadonSignedMeasure Ω) :
    signedRieszMarkovEquiv.symm ρ (integralOperatorCLM σ μ) =
      signedRieszMarkovEquiv.symm (radonSignedMeasureProd ρ μ) σ := by
  rw [signedRieszMarkovEquiv_symm_radonSignedMeasureProd_left]
  congr 1

private def predualRestrictionCLM (σ : C(X × Ω, ℝ)) :
    RadonSignedMeasure Ω →L[ℝ] StrongDual ℝ (integralRKBSPredual σ) :=
  LinearMap.mkContinuous
    { toFun := fun μ ↦ (signedRieszMarkovEquiv.symm μ).comp (integralRKBSPredual σ).subtypeL
      map_add' := fun μ ν ↦ by ext g; simp [map_add]
      map_smul' := fun c μ ↦ by ext g; simp [map_smul] }
    1
    (fun μ ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg μ) fun g ↦ ?_
      exact ((signedRieszMarkovEquiv.symm μ).le_opNorm g.1).trans_eq
        (by rw [LinearIsometryEquiv.norm_map]; rfl))

private theorem predualRestrictionCLM_apply (σ : C(X × Ω, ℝ)) (μ : RadonSignedMeasure Ω)
    (g : integralRKBSPredual σ) :
    predualRestrictionCLM σ μ g = signedRieszMarkovEquiv.symm μ g.1 := by rfl

private theorem ker_predualRestrictionCLM_eq (σ : C(X × Ω, ℝ)) :
    LinearMap.ker (predualRestrictionCLM σ).toLinearMap =
      LinearMap.ker (integralRKBSTriple σ).rkbsMap := by
  ext μ
  rw [LinearMap.mem_ker, RKBSTriple.mem_ker_rkbsMap_iff]
  refine ⟨fun h0 x ↦ ?_, fun h0 ↦ ?_⟩
  · have hg : predualRestrictionCLM σ μ (predualDiracFeature σ x) = 0 := by
      rw [show predualRestrictionCLM σ μ = 0 from h0]; rfl
    rwa [predualRestrictionCLM_apply, coe_predualDiracFeature, ← integralFeatureMap_apply] at hg
  · change predualRestrictionCLM σ μ = 0
    ext ⟨_, ρ, rfl⟩
    change predualRestrictionCLM σ μ ⟨adjointIntegralOperatorCLM σ ρ, ⟨ρ, rfl⟩⟩ = 0
    rw [predualRestrictionCLM_apply, signedRieszMarkov_adjointIntegralOperatorCLM_eq,
      ← signedRieszMarkov_integralOperatorCLM_eq]
    have hA0 : integralOperatorCLM σ μ = 0 := by ext x; exact h0 x
    rw [hA0, map_zero]

private theorem exists_predualRestrictionCLM_eq_and_norm_eq (σ : C(X × Ω, ℝ))
    (φ : StrongDual ℝ (integralRKBSPredual σ)) :
    ∃ μ : RadonSignedMeasure Ω, predualRestrictionCLM σ μ = φ ∧ ‖μ‖ = ‖φ‖ := by
  obtain ⟨Φ, hΦ_ext, hΦ_norm⟩ := exists_extension_norm_eq (integralRKBSPredual σ) φ
  refine ⟨signedRieszMarkovEquiv Φ, ?_, by rw [LinearIsometryEquiv.norm_map, hΦ_norm]⟩
  ext g
  rw [predualRestrictionCLM_apply, LinearIsometryEquiv.symm_apply_apply]
  exact hΦ_ext g

private def quotientPredualEquiv (σ : C(X × Ω, ℝ)) :
    (RadonSignedMeasure Ω ⧸ LinearMap.ker (integralRKBSTriple σ).rkbsMap) ≃ₗᵢ[ℝ]
      StrongDual ℝ (integralRKBSPredual σ) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        (LinearMap.ker (integralRKBSTriple σ).rkbsMap).liftQ
          (predualRestrictionCLM σ).toLinearMap (ker_predualRestrictionCLM_eq σ).ge
      norm_map' := fun q ↦ by
        obtain ⟨μ, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change ‖predualRestrictionCLM σ μ‖ = ‖(Submodule.Quotient.mk μ :
          RadonSignedMeasure Ω ⧸ LinearMap.ker (integralRKBSTriple σ).rkbsMap)‖
        refine le_antisymm ?_ ?_
        · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
          obtain ⟨ν, hν_mk, hν_lt⟩ := Submodule.Quotient.norm_mk_lt
            (Submodule.Quotient.mk μ :
              RadonSignedMeasure Ω ⧸ LinearMap.ker (integralRKBSTriple σ).rkbsMap) hε
          have hsub : predualRestrictionCLM σ (ν - μ) = 0 := by
            change ν - μ ∈ LinearMap.ker (predualRestrictionCLM σ).toLinearMap
            rw [ker_predualRestrictionCLM_eq]
            exact (Submodule.Quotient.eq _).mp hν_mk
          have heq : predualRestrictionCLM σ μ = predualRestrictionCLM σ ν :=
            (sub_eq_zero.mp (by rwa [map_sub] at hsub)).symm
          rw [heq]
          have hle : ‖predualRestrictionCLM σ ν‖ ≤ ‖ν‖ :=
            ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ν) fun g ↦
              ((signedRieszMarkovEquiv.symm ν).le_opNorm g.1).trans_eq
                (by rw [LinearIsometryEquiv.norm_map]; rfl)
          exact hle.trans_lt hν_lt
        · obtain ⟨μ₀, hμ₀_eq, hμ₀_norm⟩ :=
            exists_predualRestrictionCLM_eq_and_norm_eq σ (predualRestrictionCLM σ μ)
          have hsub : μ₀ - μ ∈ LinearMap.ker (integralRKBSTriple σ).rkbsMap := by
            rw [← ker_predualRestrictionCLM_eq, LinearMap.mem_ker]
            change predualRestrictionCLM σ (μ₀ - μ) = 0
            rw [map_sub, hμ₀_eq, sub_self]
          have hmk : (Submodule.Quotient.mk μ₀ :
              RadonSignedMeasure Ω ⧸ LinearMap.ker (integralRKBSTriple σ).rkbsMap) =
              Submodule.Quotient.mk μ := (Submodule.Quotient.eq _).mpr hsub
          rw [← hmk, ← hμ₀_norm]
          exact Submodule.Quotient.norm_mk_le _ μ₀ }
    (fun φ ↦ by
      obtain ⟨μ₀, hμ₀_eq, -⟩ := exists_predualRestrictionCLM_eq_and_norm_eq σ φ
      exact ⟨Submodule.Quotient.mk μ₀, hμ₀_eq⟩)

/-- **Predual isometric isomorphism for the integral RKBS**:
`integralRKBS σ ≃ₗᵢ[ℝ] StrongDual ℝ (integralRKBSPredual σ)`. -/
def integralRKBSPredualEquiv (σ : C(X × Ω, ℝ)) :
    integralRKBS σ ≃ₗᵢ[ℝ] StrongDual ℝ (integralRKBSPredual σ) :=
  (integralRKBSTriple σ).quotientEquiv.symm.trans (quotientPredualEquiv σ)

theorem integralRKBSPredualEquiv_apply_of_rkbsMap_eq (σ : C(X × Ω, ℝ))
    {f : integralRKBS σ} {μ : RadonSignedMeasure Ω}
    (hμ : (integralRKBSTriple σ).rkbsMap μ = (f : X → ℝ)) (g : integralRKBSPredual σ) :
    integralRKBSPredualEquiv σ f g = signedRieszMarkovEquiv.symm μ g.1 := by
  let f' : (integralRKBSTriple σ).toRKBS := f
  have happ : (integralRKBSTriple σ).applyCLM μ = f' := RKBS.coe_injective _ hμ
  change quotientPredualEquiv σ ((integralRKBSTriple σ).quotientEquiv.symm f') g = _
  rw [← happ, RKBSTriple.quotientEquiv_symm_applyCLM]
  rfl

/-- **Product-measure duality pairing formula**:
$\langle f, g \rangle = \int_{\mathcal{X} \times \Omega} \sigma(x, w)\,d(\rho \otimes \mu)$ for
$\rho \in (A^*)^{-1}(g)$ and $\mu \in A^{-1}(f)$. -/
theorem integralRKBSPredualEquiv_apply_eq_radonSignedMeasureProd (σ : C(X × Ω, ℝ))
    (f : integralRKBS σ) (g : integralRKBSPredual σ)
    {ρ : RadonSignedMeasure X} (hρ : adjointIntegralOperatorCLM σ ρ = g.1)
    {μ : RadonSignedMeasure Ω} (hμ : (integralRKBSTriple σ).rkbsMap μ = (f : X → ℝ)) :
    integralRKBSPredualEquiv σ f g =
      signedRieszMarkovEquiv.symm (radonSignedMeasureProd ρ μ) σ := by
  rw [integralRKBSPredualEquiv_apply_of_rkbsMap_eq σ hμ g, ← hρ,
    signedRieszMarkov_adjointIntegralOperatorCLM_eq]

/-- Pairing `integralRKBSPredualEquiv σ f` against `predualDiracFeature σ x₀` yields `f x₀`. -/
@[simp, grind =]
theorem integralRKBSPredualEquiv_apply_predualDiracFeature (σ : C(X × Ω, ℝ))
    (f : integralRKBS σ) (x₀ : X) :
    integralRKBSPredualEquiv σ f (predualDiracFeature σ x₀) = f x₀ := by
  obtain ⟨μ, hμ⟩ := (integralRKBSTriple σ).mem_toRKBS_toSubmodule_iff (f : X → ℝ) |>.mp
    f.mem_toSubmodule
  rw [integralRKBSPredualEquiv_apply_of_rkbsMap_eq σ hμ, coe_predualDiracFeature, ← hμ,
    integralRKBSTriple_rkbsMap_apply]

/-- Weak* embedding `f ↦ StrongDual.toWeakDual (integralRKBSPredualEquiv σ f)`. -/
def integralRKBSToWeakDual (σ : C(X × Ω, ℝ)) (f : integralRKBS σ) :
    WeakDual ℝ (integralRKBSPredual σ) :=
  StrongDual.toWeakDual (integralRKBSPredualEquiv σ f)

theorem integralRKBSToWeakDual_def (σ : C(X × Ω, ℝ)) (f : integralRKBS σ) :
    integralRKBSToWeakDual σ f = StrongDual.toWeakDual (integralRKBSPredualEquiv σ f) := by rfl

@[simp, grind =]
theorem integralRKBSToWeakDual_predualDiracFeature (σ : C(X × Ω, ℝ)) (f : integralRKBS σ)
    (x₀ : X) : integralRKBSToWeakDual σ f (predualDiracFeature σ x₀) = f x₀ :=
  integralRKBSPredualEquiv_apply_predualDiracFeature σ f x₀

/-- **Weak* continuity of evaluation functionals**: on `WeakDual ℝ (integralRKBSPredual σ)`,
pointwise evaluation at `x₀ : X` equals pairing against `predualDiracFeature σ x₀` and is weak*
continuous. -/
theorem continuous_weakDual_eval_integralRKBS (σ : C(X × Ω, ℝ)) (x₀ : X) :
    Continuous (fun w : WeakDual ℝ (integralRKBSPredual σ) ↦
      (integralRKBSPredualEquiv σ).symm (WeakDual.toStrongDual w) x₀) := by
  have heq : (fun w : WeakDual ℝ (integralRKBSPredual σ) ↦
      (integralRKBSPredualEquiv σ).symm (WeakDual.toStrongDual w) x₀) =
      fun w : WeakDual ℝ (integralRKBSPredual σ) ↦ w (predualDiracFeature σ x₀) := by
    ext w
    rw [← integralRKBSPredualEquiv_apply_predualDiracFeature σ
      ((integralRKBSPredualEquiv σ).symm (WeakDual.toStrongDual w)) x₀,
      LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [heq]
  exact WeakDual.eval_continuous (predualDiracFeature σ x₀)

/-- Filter / net form of weak* evaluation continuity. -/
theorem tendsto_eval_of_tendsto_integralRKBSToWeakDual {ι : Type*} (σ : C(X × Ω, ℝ))
    {l : Filter ι} {fa : ι → integralRKBS σ} {f : integralRKBS σ}
    (hw : Tendsto (fun a ↦ integralRKBSToWeakDual σ (fa a)) l
      (𝓝 (integralRKBSToWeakDual σ f))) (x₀ : X) :
    Tendsto (fun a ↦ fa a x₀) l (𝓝 (f x₀)) := by
  have h1 := ((WeakDual.eval_continuous (predualDiracFeature σ x₀)).tendsto _).comp hw
  simpa only [Function.comp_def, integralRKBSToWeakDual_predualDiracFeature] using h1

/-! #### Finiteness of $L$-risk and existence of general solutions -/

section GeneralSolution

variable {Y : Type*} [MeasurableSpace Y]

omit [CompactSpace X] in
/-- Every element `f : integralRKBS σ` is Borel measurable on `X`. -/
theorem measurable_coe_integralRKBS (σ : C(X × Ω, ℝ)) (f : integralRKBS σ) :
    Measurable (f : X → ℝ) :=
  (continuous_coe_integralRKBS σ f).measurable

/-- Every element `f : integralRKBS σ` belongs to $L^\infty(\nu)$ for any measure `ν` on `X`. -/
theorem memLp_top_coe_integralRKBS (σ : C(X × Ω, ℝ)) (f : integralRKBS σ) (ν : Measure X) :
    MemLp (f : X → ℝ) ∞ ν :=
  memLp_top_of_bound (measurable_coe_integralRKBS σ f).aestronglyMeasurable (‖σ‖ * ‖f‖)
    (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using abs_apply_integralRKBS_le σ f x)

/-- Under a `P`-integrable Nemitski loss `L`, every `f : integralRKBS σ` has `P`-integrable loss.
-/
theorem integrable_loss_integralRKBS (σ : C(X × Ω, ℝ)) {L : X × Y × ℝ → ℝ}
    {P : ProbabilityMeasure (X × Y)} (hNem : IsNemitskiLoss L P) (f : integralRKBS σ) :
    Integrable (fun z : X × Y ↦ L (z.1, z.2, f z.1)) (P : Measure (X × Y)) :=
  integrable_loss_of_memLp_top hNem (measurable_coe_integralRKBS σ f)
    (memLp_top_coe_integralRKBS σ f ((P : Measure (X × Y)).map Prod.fst))

/-- Under a `P`-integrable Nemitski loss `L`, every `f : integralRKBS σ` has finite `L`-risk
`lRisk L P (f : X → ℝ) < ⊤`. -/
theorem lRisk_lt_top_integralRKBS (σ : C(X × Ω, ℝ)) {L : X × Y × ℝ → ℝ}
    {P : ProbabilityMeasure (X × Y)} (hNem : IsNemitskiLoss L P) (f : integralRKBS σ) :
    lRisk L P (f : X → ℝ) < ⊤ :=
  lRisk_lt_top_of_memLp_top hNem (measurable_coe_integralRKBS σ f)
    (memLp_top_coe_integralRKBS σ f ((P : Measure (X × Y)).map Prod.fst))

/-- Conversion `lRisk L P (f : X → ℝ) = ENNReal.ofReal (realLRisk L P (f : X → ℝ))` on
`integralRKBS σ`. -/
theorem lRisk_eq_ofReal_realLRisk_integralRKBS (σ : C(X × Ω, ℝ)) {L : X × Y × ℝ → ℝ}
    {P : ProbabilityMeasure (X × Y)} (hNem : IsNemitskiLoss L P) (f : integralRKBS σ) :
    lRisk L P (f : X → ℝ) = ENNReal.ofReal (realLRisk L P (f : X → ℝ)) :=
  lRisk_eq_ofReal_realLRisk hNem.isLossFunction P (measurable_coe_integralRKBS σ f)
    (lRisk_lt_top_integralRKBS σ hNem f).ne

/-- **Existence of general solutions in the integral RKBS**: for any compact metric Borel spaces
`X` and `Ω`, `σ : C(X × Ω, ℝ)`, continuous loss `L`, distribution `P` on `X × Y` such that `L` is
a `P`-integrable Nemitski loss, and `lam > 0`, there exists `fOpt : integralRKBS σ` minimizing
`f ↦ lam * ‖f‖ + realLRisk L P f`. -/
theorem exists_general_solution_integralRKBS (σ : C(X × Ω, ℝ))
    {L : X × Y × ℝ → ℝ} (hL : IsContinuousLossFunction L)
    (P : ProbabilityMeasure (X × Y)) (hNem : IsNemitskiLoss L P)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ fOpt : integralRKBS σ,
      lam * ‖fOpt‖ + realLRisk L P (fOpt : X → ℝ) =
        sInf (Set.range fun f : integralRKBS σ ↦ lam * ‖f‖ + realLRisk L P (f : X → ℝ)) ∧
      ∀ f : integralRKBS σ,
        lam * ‖fOpt‖ + realLRisk L P (fOpt : X → ℝ) ≤
          lam * ‖f‖ + realLRisk L P (f : X → ℝ) := by
  let J : integralRKBS σ → ℝ := fun f ↦ lam * ‖f‖ + realLRisk L P (f : X → ℝ)
  have hJ_nonneg : ∀ f : integralRKBS σ, 0 ≤ J f := fun f ↦
    add_nonneg (mul_nonneg hlam.le (norm_nonneg f))
      (realLRisk_nonneg hL.isLossFunction.nonneg P (f : X → ℝ))
  have hJ_bdd : BddBelow (Set.range J) := ⟨0, by rintro _ ⟨f, rfl⟩; exact hJ_nonneg f⟩
  have hJ_ne : (Set.range J).Nonempty := ⟨J 0, 0, rfl⟩
  let I : ℝ := sInf (Set.range J)
  have hex_seq : ∀ n : ℕ, ∃ f : integralRKBS σ, J f < I + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨f, rfl⟩, hf⟩ := exists_lt_of_csInf_lt hJ_ne (lt_add_of_pos_right I hpos)
    exact ⟨f, hf⟩
  choose u hu_lt using hex_seq
  have hu_ge : ∀ n : ℕ, I ≤ J (u n) := fun n ↦ csInf_le hJ_bdd ⟨u n, rfl⟩
  have hu_tendsto : Tendsto (fun n ↦ J (u n)) atTop (𝓝 I) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hu_ge
      (fun n ↦ (hu_lt n).le)
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let R : ℝ := (I + 1) / lam
  have hu_norm : ∀ n : ℕ, ‖u n‖ ≤ R := fun n ↦ by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hJn : J (u n) ≤ I + 1 := by linarith [hu_lt n, h1]
    have hrisk0 : 0 ≤ realLRisk L P (u n : X → ℝ) :=
      realLRisk_nonneg hL.isLossFunction.nonneg P (u n : X → ℝ)
    exact (le_div_iff₀' hlam).mpr (by dsimp [J] at hJn; linarith)
  let e := integralRKBSPredualEquiv σ
  let wseq : ℕ → WeakDual ℝ (integralRKBSPredual σ) := fun n ↦ integralRKBSToWeakDual σ (u n)
  have hwseq_mem : ∀ n : ℕ, wseq n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ (integralRKBSPredual σ)) R := fun n ↦ by
    rw [mem_preimage, mem_closedBall_zero_iff]
    change ‖e (u n)‖ ≤ R
    rw [e.norm_map]; exact hu_norm n
  obtain ⟨wOpt, -, φ, hφ_mono, hw_conv⟩ :=
    (WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := integralRKBSPredual σ) 0 R) hwseq_mem
  let fOpt : integralRKBS σ := e.symm (WeakDual.toStrongDual wOpt)
  have hfOpt_w : integralRKBSToWeakDual σ fOpt = wOpt := by
    rw [integralRKBSToWeakDual_def]
    change StrongDual.toWeakDual (e (e.symm (WeakDual.toStrongDual wOpt))) = wOpt
    rw [e.apply_symm_apply]; rfl
  have hnorm_seq_mem : ∀ k : ℕ, lam * ‖u (φ k)‖ ∈ Set.Icc (0 : ℝ) (lam * R) := fun k ↦
    ⟨mul_nonneg hlam.le (norm_nonneg _), mul_le_mul_of_nonneg_left (hu_norm (φ k)) hlam.le⟩
  obtain ⟨A, -, ψ, hψ_mono, hA_conv⟩ := isCompact_Icc.isSeqCompact hnorm_seq_mem
  let θ : ℕ → ℕ := φ ∘ ψ
  have hwθ : Tendsto (fun j ↦ integralRKBSToWeakDual σ (u (θ j))) atTop
      (𝓝 (integralRKBSToWeakDual σ fOpt)) := by
    rw [hfOpt_w]; exact hw_conv.comp hψ_mono.tendsto_atTop
  have hJθ : Tendsto (fun j ↦ J (u (θ j))) atTop (𝓝 I) :=
    hu_tendsto.comp (hφ_mono.comp hψ_mono).tendsto_atTop
  have hrisk_conv : Tendsto (fun j ↦ realLRisk L P (u (θ j) : X → ℝ)) atTop (𝓝 (I - A)) := by
    refine (hJθ.sub hA_conv).congr fun j ↦ ?_
    dsimp [J, θ, Function.comp_def]; ring
  have hnorm_fOpt : lam * ‖fOpt‖ ≤ A := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ j in atTop, wseq (θ j) ∈ WeakDual.toStrongDual ⁻¹'
        Metric.closedBall (0 : StrongDual ℝ (integralRKBSPredual σ)) ((A + ε) / lam) := by
      refine (hA_conv.eventually (gt_mem_nhds (lt_add_of_pos_right A hε))).mono fun j hj ↦ ?_
      rw [mem_preimage, mem_closedBall_zero_iff]
      change ‖e (u (θ j))‖ ≤ (A + ε) / lam
      rw [e.norm_map, le_div_iff₀' hlam]; exact hj.le
    have hw_in : wOpt ∈ WeakDual.toStrongDual ⁻¹'
        Metric.closedBall (0 : StrongDual ℝ (integralRKBSPredual σ)) ((A + ε) / lam) :=
      (WeakDual.isClosed_closedBall 0 ((A + ε) / lam)).mem_of_tendsto
        (hw_conv.comp hψ_mono.tendsto_atTop) hev
    rw [mem_preimage, mem_closedBall_zero_iff] at hw_in
    have hf_le : ‖fOpt‖ ≤ (A + ε) / lam := by simpa only [fOpt, e.symm.norm_map] using hw_in
    exact (le_div_iff₀' hlam).mp hf_le
  have hrisk_fOpt : realLRisk L P (fOpt : X → ℝ) ≤ I - A := by
    have hIA_nonneg : 0 ≤ I - A :=
      ge_of_tendsto' hrisk_conv fun j ↦
        realLRisk_nonneg hL.isLossFunction.nonneg P (u (θ j) : X → ℝ)
    have hpt : ∀ z : X × Y,
        ENNReal.ofReal (L (z.1, z.2, fOpt z.1)) =
          liminf (fun j ↦ ENNReal.ofReal (L (z.1, z.2, u (θ j) z.1))) atTop := fun z ↦ by
      have hx := tendsto_eval_of_tendsto_integralRKBSToWeakDual σ hwθ z.1
      have hLz := ((hL.continuous_prediction z.1 z.2).tendsto (fOpt z.1)).comp hx
      exact (ENNReal.continuous_ofReal.tendsto _ |>.comp hLz).liminf_eq.symm
    have hmeas : ∀ j : ℕ,
        Measurable fun z : X × Y ↦ ENNReal.ofReal (L (z.1, z.2, u (θ j) z.1)) := fun j ↦
      (hL.isLossFunction.measurable_eval (measurable_coe_integralRKBS σ (u (θ j)))).ennreal_ofReal
    have hfatou : lRisk L P (fOpt : X → ℝ) ≤ ENNReal.ofReal (I - A) := by
      calc lRisk L P (fOpt : X → ℝ)
          = ∫⁻ z : X × Y, liminf (fun j ↦ ENNReal.ofReal (L (z.1, z.2, u (θ j) z.1))) atTop
              ∂(P : Measure (X × Y)) := by rw [lRisk_def]; exact lintegral_congr hpt
        _ ≤ liminf (fun j ↦ lRisk L P (u (θ j) : X → ℝ)) atTop := by
            simpa only [lRisk_def] using lintegral_liminf_le hmeas
        _ = ENNReal.ofReal (I - A) := by
            have hl : (fun j ↦ lRisk L P (u (θ j) : X → ℝ)) =
                fun j ↦ ENNReal.ofReal (realLRisk L P (u (θ j) : X → ℝ)) :=
              funext fun j ↦ lRisk_eq_ofReal_realLRisk_integralRKBS σ hNem (u (θ j))
            rw [hl]; exact (ENNReal.continuous_ofReal.tendsto _ |>.comp hrisk_conv).liminf_eq
    rw [lRisk_eq_ofReal_realLRisk_integralRKBS σ hNem fOpt] at hfatou
    exact (ENNReal.ofReal_le_ofReal_iff hIA_nonneg).mp hfatou
  have hJ_le_I : J fOpt ≤ I :=
    (add_le_add hnorm_fOpt hrisk_fOpt).trans_eq (add_sub_cancel _ _)
  have hJ_eq_I : J fOpt = I := le_antisymm hJ_le_I (csInf_le hJ_bdd ⟨fOpt, rfl⟩)
  exact ⟨fOpt, hJ_eq_I, fun f ↦ hJ_eq_I.trans_le (csInf_le hJ_bdd ⟨f, rfl⟩)⟩

/-- Extended `ℝ≥0∞` infimum formulation of the existence of general solutions in `integralRKBS σ`.
-/
theorem exists_general_solution_integralRKBS_iInf (σ : C(X × Ω, ℝ))
    {L : X × Y × ℝ → ℝ} (hL : IsContinuousLossFunction L)
    (P : ProbabilityMeasure (X × Y)) (hNem : IsNemitskiLoss L P)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ fOpt : integralRKBS σ,
      ENNReal.ofReal (lam * ‖fOpt‖) + lRisk L P (fOpt : X → ℝ) =
        ⨅ f : integralRKBS σ, (ENNReal.ofReal (lam * ‖f‖) + lRisk L P (f : X → ℝ)) := by
  obtain ⟨fOpt, -, hmin⟩ := exists_general_solution_integralRKBS σ hL P hNem hlam
  refine ⟨fOpt, le_antisymm (le_iInf fun f ↦ ?_) (iInf_le _ fOpt)⟩
  rw [lRisk_eq_ofReal_realLRisk_integralRKBS σ hNem fOpt,
    lRisk_eq_ofReal_realLRisk_integralRKBS σ hNem f,
    ← ENNReal.ofReal_add (mul_nonneg hlam.le (norm_nonneg fOpt))
      (realLRisk_nonneg hL.isLossFunction.nonneg P (fOpt : X → ℝ)),
    ← ENNReal.ofReal_add (mul_nonneg hlam.le (norm_nonneg f))
      (realLRisk_nonneg hL.isLossFunction.nonneg P (f : X → ℝ))]
  exact ENNReal.ofReal_le_ofReal (hmin f)

end GeneralSolution

end DualityAndGeneralSolution

end PredualAndGeneralSolutions

/-! ### 5. Concrete Non-Degenerate Benchmark Instantiation -/

section BenchmarkSanity

/-- Concrete non-degenerate instantiation on the closed unit ball in `EuclideanSpace ℝ (Fin 1)`
with ReLU ridge activation `t ↦ max 0 t` and squared loss `(x, y, t) ↦ (y - t) ^ 2`, verifying
joint satisfiability of the hypotheses of `exists_general_solution_integralRKBS` and
`exists_continuousMap_not_mem_integralRKBS`. -/
theorem exists_relu_squared_loss_general_solution_unitBall :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let Ω₁ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let Ω₂ : Set ℝ := Set.Icc (-1) 1
    let relu : C(ℝ, ℝ) := ⟨fun t ↦ max 0 t, continuous_const.max continuous_id⟩
    let σ : C(X × (Ω₁ × Ω₂), ℝ) := ridgeActivation (X := X) (Ω₁ := Ω₁) (Ω₂ := Ω₂) relu
    let sqLoss : X × ℝ × ℝ → ℝ := fun z ↦ (z.2.1 - z.2.2) ^ 2
    let x₀ : X := ⟨0, mem_closedBall_self zero_le_one⟩
    let P : ProbabilityMeasure (X × ℝ) := ⟨Measure.dirac (x₀, (1 : ℝ)), inferInstance⟩
    have : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    have : CompactSpace Ω₁ := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    have : CompactSpace Ω₂ := isCompact_iff_compactSpace.mp isCompact_Icc
    (∃ g : C(X, ℝ), (g : X → ℝ) ∉ (integralRKBS σ).toSubmodule) ∧
      ∃ fOpt : integralRKBS σ,
        ∀ f : integralRKBS σ,
          (1 : ℝ) * ‖fOpt‖ + realLRisk sqLoss P (fOpt : X → ℝ) ≤
            (1 : ℝ) * ‖f‖ + realLRisk sqLoss P (f : X → ℝ) := by
  intro X Ω₁ Ω₂ relu σ sqLoss x₀ P
  have : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have : CompactSpace Ω₁ := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have : CompactSpace Ω₂ := isCompact_iff_compactSpace.mp isCompact_Icc
  have hX_inf : Infinite X := by
    let emb : unitInterval → X := fun t ↦
      ⟨EuclideanSpace.single 0 (t : ℝ), by
        rw [mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg t.2.1]
        exact t.2.2⟩
    have hinj : Function.Injective emb := fun s t hst ↦ by
      ext
      have h0 := congrArg (fun v : X ↦ (v : EuclideanSpace ℝ (Fin 1)) 0) hst
      simpa [emb] using h0
    have : Infinite unitInterval := Set.infinite_coe_iff.mpr (Set.Icc_infinite zero_lt_one)
    exact Infinite.of_injective emb hinj
  have hLoss : IsContinuousLossFunction sqLoss := by
    rw [isContinuousLossFunction_iff, isLossFunction_iff]
    refine ⟨⟨?_, fun _ ↦ sq_nonneg _⟩, fun _ _ ↦ (continuous_const.sub continuous_id).pow 2⟩
    exact ((measurable_fst.comp measurable_snd).sub
      (measurable_snd.comp measurable_snd)).pow_const 2
  have hNem : IsNemitskiLoss sqLoss P := by
    rw [isNemitskiLoss_iff]
    refine ⟨hLoss.isLossFunction, fun z ↦ 2 * z.2 ^ 2, fun r ↦ 2 * r ^ 2, ?_,
      fun _ ↦ by positivity, integrable_dirac (by simp), ?_, fun _ _ ↦ by positivity, ?_⟩
    · exact measurable_const.mul (measurable_snd.pow_const 2)
    · intro r hr s _ hrs
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs 2) (by norm_num)
    · intro x y t
      have h1 : (y - t) ^ 2 ≤ 2 * y ^ 2 + 2 * t ^ 2 := by nlinarith [sq_nonneg (y + t)]
      simpa only [sq_abs] using h1
  obtain ⟨fOpt, -, hmin⟩ := exists_general_solution_integralRKBS σ hLoss P hNem zero_lt_one
  exact ⟨exists_continuousMap_not_mem_integralRKBS σ, fOpt, hmin⟩

end BenchmarkSanity

end Papers.arxiv_2409_18132

end
