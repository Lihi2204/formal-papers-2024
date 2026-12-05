module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier and Nicolas Gast,
"Accuracy of the Graphon Mean Field Approximation for Interacting Particle Systems",
arXiv:2405.08623 (v1), https://arxiv.org/abs/2405.08623v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2405_08623/README.md.
-/

public import PaperLib.Analysis.IntegralOperator.RegularKernel
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2405_08623.Defs
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kernel Integral Operators and `L²((0, 1])` Operator Norm

Bounded measurable kernels, graphons, and bounded `L²((0, 1])` integral operator norms for
Allmeier and Gast (`arXiv:2405.08623v1`).

## Main declarations

- `IsBoundedKernelOnIoc`, `IsGraphon`, `IsWeightGraphon`, `IsSymmKernelOnIoc`,
  `isWeightGraphon_of_denseGraphon`, `isSymmKernelOnIoc_of_denseGraphon`.
- `kernelIntegralCLM`, `kernelL2OpNorm`, `kernelL2OpNorm_le_sqrt_integral_sq`,
  `kernelL2OpNorm_le_mul_of_nonneg`, `kernelL2OpNorm_matrixStepKernel`.

## Source correspondence

- `arXiv:2405.08623v1`, Section 3.1: `IsGraphon`, `IsWeightGraphon`,
  `IsSymmKernelOnIoc`.
- `arXiv:2405.08623v1`, Section 3.3: `kernelIntegralCLM`,
  `kernelL2OpNorm`, `kernelL2OpNorm_matrixStepKernel`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_08623

open Finset Function MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator NNReal

/-! ### 3. Kernel Integral Operators and `L²((0, 1])` Operator Norm -/

/-- A kernel `K : ℝ → ℝ → ℝ` is bounded and measurable on `(0, 1]²` with respect to
`unitIocMeasure.prod unitIocMeasure`. -/
def IsBoundedKernelOnIoc (K : ℝ → ℝ → ℝ) : Prop :=
  AEStronglyMeasurable (Function.uncurry K) (unitIocMeasure.prod unitIocMeasure) ∧
    ∃ C ≥ 0, ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |K u v| ≤ C

/-- Definitional unfolding of `IsBoundedKernelOnIoc`. -/
lemma isBoundedKernelOnIoc_def (K : ℝ → ℝ → ℝ) :
    IsBoundedKernelOnIoc K ↔
      AEStronglyMeasurable (Function.uncurry K) (unitIocMeasure.prod unitIocMeasure) ∧
        ∃ C ≥ 0, ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |K u v| ≤ C := Iff.rfl

/-- Measurable graphon taking values in `(0, 1]` on `(0, 1]²`. -/
def IsGraphon (G : ℝ → ℝ → ℝ) : Prop :=
  AEStronglyMeasurable (Function.uncurry G) (unitIocMeasure.prod unitIocMeasure) ∧
    ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, G u v ∈ Set.Ioc (0 : ℝ) 1

/-- Definitional unfolding of `IsGraphon`. -/
lemma isGraphon_def (G : ℝ → ℝ → ℝ) :
    IsGraphon G ↔
      AEStronglyMeasurable (Function.uncurry G) (unitIocMeasure.prod unitIocMeasure) ∧
        ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, G u v ∈ Set.Ioc (0 : ℝ) 1 := Iff.rfl

/-- Measurable weight graphon taking values in `[0, 1]` on `(0, 1]²`. -/
def IsWeightGraphon (G : ℝ → ℝ → ℝ) : Prop :=
  AEStronglyMeasurable (Function.uncurry G) (unitIocMeasure.prod unitIocMeasure) ∧
    ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, G u v ∈ Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `IsWeightGraphon`. -/
lemma isWeightGraphon_def (G : ℝ → ℝ → ℝ) :
    IsWeightGraphon G ↔
      AEStronglyMeasurable (Function.uncurry G) (unitIocMeasure.prod unitIocMeasure) ∧
        ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, G u v ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Symmetry of a kernel `G` on `(0, 1]²`. -/
def IsSymmKernelOnIoc (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, G u v = G v u

/-- Definitional unfolding of `IsSymmKernelOnIoc`. -/
lemma isSymmKernelOnIoc_def (G : ℝ → ℝ → ℝ) :
    IsSymmKernelOnIoc G ↔ ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, G u v = G v u := Iff.rfl

lemma IsGraphon.isWeightGraphon {G : ℝ → ℝ → ℝ} (hG : IsGraphon G) : IsWeightGraphon G :=
  ⟨hG.1, fun u hu v hv ↦ Set.Ioc_subset_Icc_self (hG.2 u hu v hv)⟩

lemma IsWeightGraphon.isBoundedKernelOnIoc {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G) :
    IsBoundedKernelOnIoc G :=
  ⟨hG.1, 1, zero_le_one, fun u hu v hv ↦
    abs_le.mpr ⟨by linarith [(hG.2 u hu v hv).1], (hG.2 u hu v hv).2⟩⟩

lemma IsGraphon.isBoundedKernelOnIoc {G : ℝ → ℝ → ℝ} (hG : IsGraphon G) :
    IsBoundedKernelOnIoc G := hG.isWeightGraphon.isBoundedKernelOnIoc

lemma isBoundedKernelOnIoc_zero : IsBoundedKernelOnIoc (fun _ _ : ℝ ↦ (0 : ℝ)) :=
  ⟨aestronglyMeasurable_const, 0, le_rfl, fun _ _ _ _ ↦ by simp⟩

lemma IsBoundedKernelOnIoc.add {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁ : IsBoundedKernelOnIoc K₁) (hK₂ : IsBoundedKernelOnIoc K₂) :
    IsBoundedKernelOnIoc (fun u v ↦ K₁ u v + K₂ u v) := by
  rcases hK₁ with ⟨hm₁, C₁, hC₁, hb₁⟩; rcases hK₂ with ⟨hm₂, C₂, hC₂, hb₂⟩
  exact ⟨hm₁.add hm₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun u hu v hv ↦
    (abs_add_le _ _).trans (add_le_add (hb₁ u hu v hv) (hb₂ u hu v hv))⟩

lemma IsBoundedKernelOnIoc.neg {K : ℝ → ℝ → ℝ} (hK : IsBoundedKernelOnIoc K) :
    IsBoundedKernelOnIoc (fun u v ↦ -K u v) := by
  rcases hK with ⟨hm, C, hC, hb⟩
  exact ⟨hm.neg, C, hC, fun u hu v hv ↦ by simpa only [abs_neg] using hb u hu v hv⟩

lemma IsBoundedKernelOnIoc.sub {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁ : IsBoundedKernelOnIoc K₁) (hK₂ : IsBoundedKernelOnIoc K₂) :
    IsBoundedKernelOnIoc (fun u v ↦ K₁ u v - K₂ u v) := by
  simpa only [sub_eq_add_neg] using hK₁.add hK₂.neg

lemma IsBoundedKernelOnIoc.smul {K : ℝ → ℝ → ℝ} (c : ℝ) (hK : IsBoundedKernelOnIoc K) :
    IsBoundedKernelOnIoc (fun u v ↦ c * K u v) := by
  rcases hK with ⟨hm, C, hC, hb⟩
  exact ⟨hm.const_mul c, |c| * C, mul_nonneg (abs_nonneg c) hC, fun u hu v hv ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb u hu v hv) (abs_nonneg c)⟩

lemma isBoundedKernelOnIoc_matrixStepKernel {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    IsBoundedKernelOnIoc (matrixStepKernel M) :=
  ⟨(measurable_uncurry_matrixStepKernel M).aestronglyMeasurable,
    ∑ k : Fin N, ∑ l : Fin N, |M k l|,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
    fun u _ v _ ↦ abs_matrixStepKernel_le M u v⟩

lemma IsBoundedKernelOnIoc.ae_mem_prod {K : ℝ → ℝ → ℝ} (hK : IsBoundedKernelOnIoc K) :
    ∃ C ≥ 0, ∀ᵐ z ∂(unitIocMeasure.prod unitIocMeasure), |K z.1 z.2| ≤ C := by
  rcases hK with ⟨_, C, hC, hb⟩
  have hprod : ∀ᵐ z ∂(unitIocMeasure.prod unitIocMeasure),
      z.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ z.2 ∈ Set.Ioc (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
      (ae_mem_Ioc_unitIocMeasure.mono fun u hu ↦
        ae_mem_Ioc_unitIocMeasure.mono fun v hv ↦ ⟨hu, hv⟩)
  exact ⟨C, hC, hprod.mono fun z hz ↦ hb z.1 hz.1 z.2 hz.2⟩

/-- Extract a nonnegative `ℝ≥0` uniform bound from `IsBoundedKernelOnIoc K`. -/
def kernelBoundNN (K : ℝ → ℝ → ℝ) (hK : IsBoundedKernelOnIoc K) : ℝ≥0 :=
  ⟨Classical.choose hK.2, (Classical.choose_spec hK.2).1⟩

lemma kernelBoundNN_row_ae {K : ℝ → ℝ → ℝ} (hK : IsBoundedKernelOnIoc K) :
    ∀ᵐ u ∂unitIocMeasure, ∫⁻ v, ‖K u v‖ₑ ∂unitIocMeasure ≤ kernelBoundNN K hK := by
  have hspec := Classical.choose_spec hK.2
  refine ae_unitIocMeasure_of_forall_mem_Ioc fun u hu ↦ ?_
  calc ∫⁻ v, ‖K u v‖ₑ ∂unitIocMeasure
      ≤ ∫⁻ _, (kernelBoundNN K hK : ℝ≥0∞) ∂unitIocMeasure := by
        refine lintegral_mono_ae (ae_unitIocMeasure_of_forall_mem_Ioc fun v hv ↦ ?_)
        rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (hspec.2 u hu v hv)
    _ = kernelBoundNN K hK := by simp

lemma kernelBoundNN_col_ae {K : ℝ → ℝ → ℝ} (hK : IsBoundedKernelOnIoc K) :
    ∀ᵐ v ∂unitIocMeasure, ∫⁻ u, ‖K u v‖ₑ ∂unitIocMeasure ≤ kernelBoundNN K hK := by
  have hspec := Classical.choose_spec hK.2
  refine ae_unitIocMeasure_of_forall_mem_Ioc fun v hv ↦ ?_
  calc ∫⁻ u, ‖K u v‖ₑ ∂unitIocMeasure
      ≤ ∫⁻ _, (kernelBoundNN K hK : ℝ≥0∞) ∂unitIocMeasure := by
        refine lintegral_mono_ae (ae_unitIocMeasure_of_forall_mem_Ioc fun u hu ↦ ?_)
        rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (hspec.2 u hu v hv)
    _ = kernelBoundNN K hK := by simp

/-- The continuous linear integral operator `f ↦ (u ↦ ∫ v, K u v * f v ∂unitIocMeasure)` on
`UnitIocL2` associated with a bounded measurable kernel `K` on `(0, 1]²`. -/
def kernelIntegralCLM (K : ℝ → ℝ → ℝ) (hK : IsBoundedKernelOnIoc K) : UnitIocL2 →L[ℝ] UnitIocL2 :=
  MeasureTheory.scalarKernelCLM K 2 hK.1 (kernelBoundNN_row_ae hK) (kernelBoundNN_col_ae hK)

/-- Definitional unfolding of `kernelIntegralCLM`. -/
lemma kernelIntegralCLM_def (K : ℝ → ℝ → ℝ) (hK : IsBoundedKernelOnIoc K) :
    kernelIntegralCLM K hK =
      MeasureTheory.scalarKernelCLM K 2 hK.1 (kernelBoundNN_row_ae hK) (kernelBoundNN_col_ae hK) :=
  rfl

/-- Almost everywhere pointwise action of `kernelIntegralCLM K hK` on `f : UnitIocL2`. -/
theorem coeFn_kernelIntegralCLM (K : ℝ → ℝ → ℝ) (hK : IsBoundedKernelOnIoc K) (f : UnitIocL2) :
    (kernelIntegralCLM K hK f : ℝ → ℝ) =ᵐ[unitIocMeasure]
      fun u ↦ ∫ v, K u v * f v ∂unitIocMeasure := by
  rw [kernelIntegralCLM_def]; exact MeasureTheory.coeFn_scalarKernelCLM f

lemma ae_integrable_kernel_mul (K : ℝ → ℝ → ℝ) (hK : IsBoundedKernelOnIoc K) (f : UnitIocL2) :
    ∀ᵐ u ∂unitIocMeasure, Integrable (fun v ↦ K u v * f v) unitIocMeasure :=
  MeasureTheory.ae_integrable_scalarKernel_mul hK.1
    (kernelBoundNN_row_ae hK) (kernelBoundNN_col_ae hK) f

lemma kernelIntegralCLM_eq_iff (K : ℝ → ℝ → ℝ) (hK : IsBoundedKernelOnIoc K) {f g : UnitIocL2} :
    kernelIntegralCLM K hK f = g ↔
      (fun u ↦ ∫ v, K u v * f v ∂unitIocMeasure) =ᵐ[unitIocMeasure] g := by
  rw [kernelIntegralCLM_def]; exact MeasureTheory.scalarKernelCLM_eq_iff

lemma kernelIntegralCLM_congr_proof (K : ℝ → ℝ → ℝ) (hK₁ hK₂ : IsBoundedKernelOnIoc K) :
    kernelIntegralCLM K hK₁ = kernelIntegralCLM K hK₂ := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [kernelIntegralCLM_eq_iff]; exact (coeFn_kernelIntegralCLM K hK₂ f).symm

lemma kernelIntegralCLM_zero (h0 : IsBoundedKernelOnIoc (fun _ _ : ℝ ↦ (0 : ℝ))) :
    kernelIntegralCLM (fun _ _ : ℝ ↦ (0 : ℝ)) h0 = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [zero_apply, kernelIntegralCLM_eq_iff]
  have hzero : (fun u ↦ ∫ v, (0 : ℝ) * f v ∂unitIocMeasure) =ᵐ[unitIocMeasure]
      fun _ ↦ (0 : ℝ) := Filter.Eventually.of_forall fun _ ↦ by simp
  exact hzero.trans (Lp.coeFn_zero ℝ 2 unitIocMeasure).symm

lemma kernelIntegralCLM_add {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁ : IsBoundedKernelOnIoc K₁) (hK₂ : IsBoundedKernelOnIoc K₂) :
    kernelIntegralCLM (fun u v ↦ K₁ u v + K₂ u v) (hK₁.add hK₂) =
      kernelIntegralCLM K₁ hK₁ + kernelIntegralCLM K₂ hK₂ := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [add_apply, kernelIntegralCLM_eq_iff]
  filter_upwards [ae_integrable_kernel_mul K₁ hK₁ f, ae_integrable_kernel_mul K₂ hK₂ f,
    coeFn_kernelIntegralCLM K₁ hK₁ f, coeFn_kernelIntegralCLM K₂ hK₂ f,
    Lp.coeFn_add (kernelIntegralCLM K₁ hK₁ f)
      (kernelIntegralCLM K₂ hK₂ f)] with u hi₁ hi₂ h1 h2 ha
  simp_rw [add_mul, integral_add hi₁ hi₂, ha, Pi.add_apply, h1, h2]

lemma kernelIntegralCLM_neg {K : ℝ → ℝ → ℝ} (hK : IsBoundedKernelOnIoc K) :
    kernelIntegralCLM (fun u v ↦ -K u v) hK.neg = -kernelIntegralCLM K hK := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [neg_apply, kernelIntegralCLM_eq_iff]
  filter_upwards [coeFn_kernelIntegralCLM K hK f,
    Lp.coeFn_neg (kernelIntegralCLM K hK f)] with u h1 hn
  simp_rw [neg_mul, integral_neg, hn, Pi.neg_apply, h1]

lemma kernelIntegralCLM_sub {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁ : IsBoundedKernelOnIoc K₁) (hK₂ : IsBoundedKernelOnIoc K₂) :
    kernelIntegralCLM (fun u v ↦ K₁ u v - K₂ u v) (hK₁.sub hK₂) =
      kernelIntegralCLM K₁ hK₁ - kernelIntegralCLM K₂ hK₂ := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [sub_apply, kernelIntegralCLM_eq_iff]
  filter_upwards [ae_integrable_kernel_mul K₁ hK₁ f, ae_integrable_kernel_mul K₂ hK₂ f,
    coeFn_kernelIntegralCLM K₁ hK₁ f, coeFn_kernelIntegralCLM K₂ hK₂ f,
    Lp.coeFn_sub (kernelIntegralCLM K₁ hK₁ f)
      (kernelIntegralCLM K₂ hK₂ f)] with u hi₁ hi₂ h1 h2 hs
  simp_rw [sub_mul, integral_sub hi₁ hi₂, hs, Pi.sub_apply, h1, h2]

lemma kernelIntegralCLM_smul {K : ℝ → ℝ → ℝ} (c : ℝ) (hK : IsBoundedKernelOnIoc K) :
    kernelIntegralCLM (fun u v ↦ c * K u v) (hK.smul c) = c • kernelIntegralCLM K hK := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [smul_apply, kernelIntegralCLM_eq_iff]
  filter_upwards [coeFn_kernelIntegralCLM K hK f,
    Lp.coeFn_smul c (kernelIntegralCLM K hK f)] with u h1 hs
  simp_rw [mul_assoc, integral_const_mul, hs, Pi.smul_apply, smul_eq_mul, h1]

/-- The `L²((0, 1])` operator norm `‖|K‖|` of a kernel `K : ℝ → ℝ → ℝ` (defaulting to `0` when
`K` is not bounded and measurable on `(0, 1]²`). -/
def kernelL2OpNorm (K : ℝ → ℝ → ℝ) : ℝ :=
  @dite ℝ (IsBoundedKernelOnIoc K) (Classical.propDecidable _)
    (fun hK ↦ ‖kernelIntegralCLM K hK‖) (fun _ ↦ 0)

/-- Definitional unfolding of `kernelL2OpNorm`. -/
lemma kernelL2OpNorm_def (K : ℝ → ℝ → ℝ) [Decidable (IsBoundedKernelOnIoc K)] :
    kernelL2OpNorm K = if hK : IsBoundedKernelOnIoc K then ‖kernelIntegralCLM K hK‖ else 0 := by
  unfold kernelL2OpNorm; split_ifs <;> rfl

@[simp, grind =]
theorem kernelL2OpNorm_eq_opNorm {K : ℝ → ℝ → ℝ} (hK : IsBoundedKernelOnIoc K) :
    kernelL2OpNorm K = ‖kernelIntegralCLM K hK‖ := by
  classical
  rw [kernelL2OpNorm_def]
  split_ifs
  rfl

lemma kernelL2OpNorm_of_not_isBoundedKernelOnIoc {K : ℝ → ℝ → ℝ}
    (hK : ¬ IsBoundedKernelOnIoc K) : kernelL2OpNorm K = 0 := by
  classical
  rw [kernelL2OpNorm_def]
  split_ifs
  rfl

@[simp]
theorem kernelL2OpNorm_nonneg (K : ℝ → ℝ → ℝ) : 0 ≤ kernelL2OpNorm K := by
  by_cases hK : IsBoundedKernelOnIoc K
  · rw [kernelL2OpNorm_eq_opNorm hK]; exact norm_nonneg _
  · rw [kernelL2OpNorm_of_not_isBoundedKernelOnIoc hK]

/-- Operator-norm application inequality `‖kernelIntegralCLM K hK f‖ ≤ kernelL2OpNorm K * ‖f‖`. -/
theorem norm_kernelIntegralCLM_apply_le {K : ℝ → ℝ → ℝ} (hK : IsBoundedKernelOnIoc K)
    (f : UnitIocL2) : ‖kernelIntegralCLM K hK f‖ ≤ kernelL2OpNorm K * ‖f‖ := by
  rw [kernelL2OpNorm_eq_opNorm hK]; exact (kernelIntegralCLM K hK).le_opNorm f

lemma kernelL2OpNorm_le_of_bound {K : ℝ → ℝ → ℝ} (hK : IsBoundedKernelOnIoc K) {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ f : UnitIocL2, ‖kernelIntegralCLM K hK f‖ ≤ C * ‖f‖) :
    kernelL2OpNorm K ≤ C := by
  rw [kernelL2OpNorm_eq_opNorm hK]; exact ContinuousLinearMap.opNorm_le_bound _ hC hbound

@[simp]
theorem kernelL2OpNorm_zero : kernelL2OpNorm (fun _ _ : ℝ ↦ (0 : ℝ)) = 0 := by
  rw [kernelL2OpNorm_eq_opNorm isBoundedKernelOnIoc_zero, kernelIntegralCLM_zero, norm_zero]

@[simp]
theorem kernelL2OpNorm_neg (K : ℝ → ℝ → ℝ) :
    kernelL2OpNorm (fun u v ↦ -K u v) = kernelL2OpNorm K := by
  by_cases hK : IsBoundedKernelOnIoc K
  · rw [kernelL2OpNorm_eq_opNorm hK.neg, kernelL2OpNorm_eq_opNorm hK, kernelIntegralCLM_neg,
      norm_neg]
  · have hKn : ¬ IsBoundedKernelOnIoc (fun u v ↦ -K u v) := fun h ↦
      hK (by simpa only [neg_neg] using h.neg)
    rw [kernelL2OpNorm_of_not_isBoundedKernelOnIoc hKn,
      kernelL2OpNorm_of_not_isBoundedKernelOnIoc hK]

@[simp]
theorem kernelL2OpNorm_smul (c : ℝ) (K : ℝ → ℝ → ℝ) :
    kernelL2OpNorm (fun u v ↦ c * K u v) = |c| * kernelL2OpNorm K := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [kernelL2OpNorm_zero]
  by_cases hK : IsBoundedKernelOnIoc K
  · rw [kernelL2OpNorm_eq_opNorm (hK.smul c), kernelL2OpNorm_eq_opNorm hK,
      kernelIntegralCLM_smul, norm_smul, Real.norm_eq_abs]
  · have hKc : ¬ IsBoundedKernelOnIoc (fun u v ↦ c * K u v) := fun h ↦ by
      have h'' : IsBoundedKernelOnIoc (fun u v ↦ K u v) := by
        simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using h.smul c⁻¹
      exact hK h''
    rw [kernelL2OpNorm_of_not_isBoundedKernelOnIoc hKc,
      kernelL2OpNorm_of_not_isBoundedKernelOnIoc hK, mul_zero]

theorem kernelL2OpNorm_add_le {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁ : IsBoundedKernelOnIoc K₁) (hK₂ : IsBoundedKernelOnIoc K₂) :
    kernelL2OpNorm (fun u v ↦ K₁ u v + K₂ u v) ≤ kernelL2OpNorm K₁ + kernelL2OpNorm K₂ := by
  rw [kernelL2OpNorm_eq_opNorm (hK₁.add hK₂), kernelL2OpNorm_eq_opNorm hK₁,
    kernelL2OpNorm_eq_opNorm hK₂, kernelIntegralCLM_add]
  exact norm_add_le _ _

theorem kernelL2OpNorm_sub_le {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁ : IsBoundedKernelOnIoc K₁) (hK₂ : IsBoundedKernelOnIoc K₂) :
    kernelL2OpNorm (fun u v ↦ K₁ u v - K₂ u v) ≤ kernelL2OpNorm K₁ + kernelL2OpNorm K₂ := by
  rw [kernelL2OpNorm_eq_opNorm (hK₁.sub hK₂), kernelL2OpNorm_eq_opNorm hK₁,
    kernelL2OpNorm_eq_opNorm hK₂, kernelIntegralCLM_sub]
  exact norm_sub_le _ _

lemma integrable_sq_prod_of_isBoundedKernelOnIoc {K : ℝ → ℝ → ℝ} (hK : IsBoundedKernelOnIoc K) :
    Integrable (fun z : ℝ × ℝ ↦ (K z.1 z.2) ^ 2) (unitIocMeasure.prod unitIocMeasure) := by
  rcases hK.ae_mem_prod with ⟨C, _, hbdd⟩
  refine Integrable.of_bound (hK.1.pow 2) (C ^ 2) (hbdd.mono fun z hz ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2

/-- **Hilbert–Schmidt upper bound**: `‖|K‖| ≤ √(∫∫ K(u, v)² dv du)` for every bounded measurable
kernel `K` on `(0, 1]²`. -/
theorem kernelL2OpNorm_le_sqrt_integral_sq {K : ℝ → ℝ → ℝ} (hK : IsBoundedKernelOnIoc K) :
    kernelL2OpNorm K ≤ Real.sqrt (∫ u, ∫ v, (K u v) ^ 2 ∂unitIocMeasure ∂unitIocMeasure) := by
  have hint_sq := integrable_sq_prod_of_isBoundedKernelOnIoc hK
  have hint_outer := hint_sq.integral_prod_left
  have hint_ae := hint_sq.prod_right_ae
  have hhs_nonneg : 0 ≤ ∫ u, ∫ v, (K u v) ^ 2 ∂unitIocMeasure ∂unitIocMeasure :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  refine kernelL2OpNorm_le_of_bound hK (Real.sqrt_nonneg _) fun f ↦ ?_
  have hsq_bound : ‖kernelIntegralCLM K hK f‖ ^ 2 ≤
      (∫ u, ∫ v, (K u v) ^ 2 ∂unitIocMeasure ∂unitIocMeasure) * ‖f‖ ^ 2 := by
    rw [norm_sq_unitIocL2]
    have hpt : ∀ᵐ u ∂unitIocMeasure,
        (kernelIntegralCLM K hK f u) ^ 2 ≤ (∫ v, (K u v) ^ 2 ∂unitIocMeasure) * ‖f‖ ^ 2 := by
      filter_upwards [coeFn_kernelIntegralCLM K hK f, ae_integrable_kernel_mul K hK f,
        hint_ae] with u hTf _ hKu_sq
      rw [hTf]
      have hmeas_Ku : AEStronglyMeasurable (fun v ↦ |K u v|) unitIocMeasure := by
        simpa only [Real.sqrt_sq_eq_abs] using
          Real.continuous_sqrt.comp_aestronglyMeasurable hKu_sq.aestronglyMeasurable
      have hmem_K : MemLp (fun v ↦ |K u v|) (ENNReal.ofReal 2) unitIocMeasure := by
        rw [ENNReal.ofReal_ofNat]
        exact (memLp_two_iff_integrable_sq hmeas_Ku).mpr (by simpa only [sq_abs] using hKu_sq)
      have hmem_f : MemLp (fun v ↦ |f v|) (ENNReal.ofReal 2) unitIocMeasure := by
        rw [ENNReal.ofReal_ofNat]; exact (Lp.memLp f).abs
      have hcs : ∫ v, |K u v| * |f v| ∂unitIocMeasure ≤
          (∫ v, |K u v| ^ 2 ∂unitIocMeasure) ^ (1 / 2 : ℝ) *
            (∫ v, |f v| ^ 2 ∂unitIocMeasure) ^ (1 / 2 : ℝ) := by
        simpa only [Real.rpow_two] using integral_mul_le_Lp_mul_Lq_of_nonneg
          Real.HolderConjugate.two_two (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hmem_K hmem_f
      have hle_abs : |∫ v, K u v * f v ∂unitIocMeasure| ≤
          ∫ v, |K u v| * |f v| ∂unitIocMeasure :=
        abs_integral_le_integral_abs.trans_eq
          (integral_congr_ae (Filter.Eventually.of_forall fun v ↦ abs_mul _ _))
      have hr1 : ((∫ v, |K u v| ^ 2 ∂unitIocMeasure) ^ (1 / 2 : ℝ)) ^ 2 =
          ∫ v, (K u v) ^ 2 ∂unitIocMeasure := by
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]; simp [sq_abs]
      have hr2 : ((∫ v, |f v| ^ 2 ∂unitIocMeasure) ^ (1 / 2 : ℝ)) ^ 2 = ‖f‖ ^ 2 := by
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
          norm_sq_unitIocL2]
        simp only [sq_abs]
      calc (∫ v, K u v * f v ∂unitIocMeasure) ^ 2
          = |∫ v, K u v * f v ∂unitIocMeasure| ^ 2 := (sq_abs _).symm
        _ ≤ (∫ v, |K u v| * |f v| ∂unitIocMeasure) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle_abs 2
        _ ≤ ((∫ v, |K u v| ^ 2 ∂unitIocMeasure) ^ (1 / 2 : ℝ) *
              (∫ v, |f v| ^ 2 ∂unitIocMeasure) ^ (1 / 2 : ℝ)) ^ 2 :=
            pow_le_pow_left₀
              (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) hcs 2
        _ = ((∫ v, |K u v| ^ 2 ∂unitIocMeasure) ^ (1 / 2 : ℝ)) ^ 2 *
              ((∫ v, |f v| ^ 2 ∂unitIocMeasure) ^ (1 / 2 : ℝ)) ^ 2 := by ring
        _ = (∫ v, (K u v) ^ 2 ∂unitIocMeasure) * ‖f‖ ^ 2 := by rw [hr1, hr2]
    calc ∫ u, (kernelIntegralCLM K hK f u) ^ 2 ∂unitIocMeasure
        ≤ ∫ u, (∫ v, (K u v) ^ 2 ∂unitIocMeasure) * ‖f‖ ^ 2 ∂unitIocMeasure :=
          integral_mono_ae ((Lp.memLp _).integrable_sq) (hint_outer.mul_const _) hpt
      _ = (∫ u, ∫ v, (K u v) ^ 2 ∂unitIocMeasure ∂unitIocMeasure) * ‖f‖ ^ 2 :=
          integral_mul_const _ _
  have hrhs : (Real.sqrt (∫ u, ∫ v, (K u v) ^ 2 ∂unitIocMeasure ∂unitIocMeasure) * ‖f‖) ^ 2 =
      (∫ u, ∫ v, (K u v) ^ 2 ∂unitIocMeasure ∂unitIocMeasure) * ‖f‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hhs_nonneg]
  exact le_of_sq_le_sq (hsq_bound.trans_eq hrhs.symm)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))

/-- **Nonnegative kernel domination**: if `0 ≤ G u v` and `|K u v| ≤ M * G u v` on `(0, 1]²` with
`0 ≤ M`, then `kernelL2OpNorm K ≤ M * kernelL2OpNorm G`. -/
theorem kernelL2OpNorm_le_mul_of_nonneg {K G : ℝ → ℝ → ℝ}
    (hK : IsBoundedKernelOnIoc K) (hG : IsBoundedKernelOnIoc G)
    (_hG_nonneg : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ G u v)
    {M : ℝ} (hM : 0 ≤ M)
    (hdom : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |K u v| ≤ M * G u v) :
    kernelL2OpNorm K ≤ M * kernelL2OpNorm G := by
  refine kernelL2OpNorm_le_of_bound hK (mul_nonneg hM (kernelL2OpNorm_nonneg G)) fun f ↦ ?_
  let absf : UnitIocL2 := (Lp.memLp f).abs.toLp (fun v ↦ |f v|)
  have habsf_coe : (absf : ℝ → ℝ) =ᵐ[unitIocMeasure] fun v ↦ |f v| := (Lp.memLp f).abs.coeFn_toLp
  have habsf_norm : ‖absf‖ = ‖f‖ := by
    have hsq : ‖absf‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [norm_sq_unitIocL2, norm_sq_unitIocL2]
      refine integral_congr_ae (habsf_coe.mono fun v hv ↦ ?_)
      change (absf v) ^ 2 = (f v) ^ 2; have hv' : absf v = |f v| := hv; rw [hv', sq_abs]
    nlinarith [norm_nonneg absf, norm_nonneg f]
  have hsq : ‖kernelIntegralCLM K hK f‖ ^ 2 ≤ (M * kernelL2OpNorm G * ‖f‖) ^ 2 := by
    have hpt : ∀ᵐ u ∂unitIocMeasure,
        (kernelIntegralCLM K hK f u) ^ 2 ≤ (M * kernelIntegralCLM G hG absf u) ^ 2 := by
      filter_upwards [ae_mem_Ioc_unitIocMeasure, coeFn_kernelIntegralCLM K hK f,
        coeFn_kernelIntegralCLM G hG absf, ae_integrable_kernel_mul K hK f,
        ae_integrable_kernel_mul G hG absf] with u hu hKf hGf hKf_int hGf_int
      rw [hKf, hGf]
      have habs : |∫ v, K u v * f v ∂unitIocMeasure| ≤
          M * ∫ v, G u v * absf v ∂unitIocMeasure := by
        have h2 : ∫ v, |K u v * f v| ∂unitIocMeasure ≤
            ∫ v, (M * G u v) * absf v ∂unitIocMeasure := by
          refine integral_mono_ae hKf_int.abs ((hGf_int.const_mul M).congr
            (Filter.Eventually.of_forall fun _ ↦ by ring)) ?_
          filter_upwards [ae_mem_Ioc_unitIocMeasure, habsf_coe] with v hv hfv
          have hfv' : absf v = |f v| := hfv
          rw [abs_mul, hfv']; exact mul_le_mul_of_nonneg_right (hdom u hu v hv) (abs_nonneg _)
        calc |∫ v, K u v * f v ∂unitIocMeasure|
            ≤ ∫ v, |K u v * f v| ∂unitIocMeasure := abs_integral_le_integral_abs
          _ ≤ ∫ v, (M * G u v) * absf v ∂unitIocMeasure := h2
          _ = M * ∫ v, G u v * absf v ∂unitIocMeasure := by
              simp_rw [mul_assoc]; exact integral_const_mul M _
      rw [← sq_abs (∫ v, K u v * f v ∂unitIocMeasure)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hnorm_G : ‖kernelIntegralCLM G hG absf‖ ≤ kernelL2OpNorm G * ‖f‖ := by
      simpa only [habsf_norm] using norm_kernelIntegralCLM_apply_le hG absf
    calc ‖kernelIntegralCLM K hK f‖ ^ 2
        = ∫ u, (kernelIntegralCLM K hK f u) ^ 2 ∂unitIocMeasure := norm_sq_unitIocL2 _
      _ ≤ ∫ u, (M * kernelIntegralCLM G hG absf u) ^ 2 ∂unitIocMeasure :=
          integral_mono_ae ((Lp.memLp _).integrable_sq)
            (((Lp.memLp _).integrable_sq).const_mul (M ^ 2) |>.congr
              (Filter.Eventually.of_forall fun _ ↦ by ring)) hpt
      _ = M ^ 2 * ‖kernelIntegralCLM G hG absf‖ ^ 2 := by
          simp_rw [mul_pow, integral_const_mul, ← norm_sq_unitIocL2]
      _ ≤ M ^ 2 * (kernelL2OpNorm G * ‖f‖) ^ 2 := by gcongr
      _ = (M * kernelL2OpNorm G * ‖f‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg hM (kernelL2OpNorm_nonneg G)) (norm_nonneg f))

lemma kernelIntegralCLM_matrixStepKernel_vecStepL2 {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (v : Fin N → ℝ) :
    kernelIntegralCLM (matrixStepKernel M) (isBoundedKernelOnIoc_matrixStepKernel M) (vecStepL2 v) =
      vecStepL2 ((N : ℝ)⁻¹ • (M.mulVec v)) := by
  by_cases hN : N = 0
  · subst hN; have hv0 : v = 0 := Subsingleton.elim v 0; subst hv0
    have hzero : ((0 : ℕ) : ℝ)⁻¹ • (M.mulVec (0 : Fin 0 → ℝ)) = (0 : Fin 0 → ℝ) :=
      Subsingleton.elim _ _
    rw [hzero, vecStepL2_zero, kernelIntegralCLM_eq_iff]
    have hzero_int : (fun u ↦ ∫ v_1, matrixStepKernel M u v_1 * (0 : UnitIocL2) v_1
        ∂unitIocMeasure) =ᵐ[unitIocMeasure] fun _ ↦ (0 : ℝ) :=
      Filter.Eventually.of_forall fun u ↦ by simp [matrixStepKernel_def]
    exact hzero_int.trans (Lp.coeFn_zero ℝ 2 unitIocMeasure).symm
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  rw [kernelIntegralCLM_eq_iff]
  have hstep : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      ∫ y, matrixStepKernel M u y * vecStepFun v y ∂unitIocMeasure =
        vecStepFun ((N : ℝ)⁻¹ • (M.mulVec v)) u := by
    intro u hu; rcases exists_mem_iocCell hNpos hu with ⟨k, hk⟩
    have hmul : (fun y ↦ matrixStepKernel M u y * vecStepFun v y) =
        vecStepFun (fun l ↦ M k l * v l) := by
      ext y
      by_cases hy : ∃ l : Fin N, y ∈ iocCell N l
      · rcases hy with ⟨l, hl⟩
        rw [matrixStepKernel_apply_of_mem M hk hl, vecStepFun_apply_of_mem v hl,
          vecStepFun_apply_of_mem _ hl]
      · push Not at hy
        have hM0 : matrixStepKernel M u y = 0 := by
          rw [matrixStepKernel_def]
          refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
          have hyl : y ∉ iocCell N l := hy l
          by_cases huk' : u ∈ iocCell N k' <;> simp [huk', hyl]
        have hv0 : vecStepFun v y = 0 := Finset.sum_eq_zero fun l _ ↦ by simp [hy l]
        have hkl0 : vecStepFun (fun l ↦ M k l * v l) y = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by simp [hy l]
        rw [hM0, hv0, mul_zero, hkl0]
    rw [hmul, integral_unitIocMeasure_vecStepFun, vecStepFun_apply_of_mem _ hk]
    simp [Matrix.mulVec, dotProduct]
  filter_upwards [ae_mem_Ioc_unitIocMeasure,
    coeFn_vecStepL2 ((N : ℝ)⁻¹ • (M.mulVec v))] with u hu hres
  have hcongr : (fun y ↦ matrixStepKernel M u y * (vecStepL2 v : ℝ → ℝ) y) =ᵐ[unitIocMeasure]
      fun y ↦ matrixStepKernel M u y * vecStepFun v y :=
    (coeFn_vecStepL2 v).mono fun y hy ↦ by dsimp only; rw [hy]
  rw [integral_congr_ae hcongr, hstep u hu, ← hres]

private noncomputable def cellAvgVec {N : ℕ} (f : UnitIocL2) : Fin N → ℝ :=
  fun l ↦ (N : ℝ) * ∫ v in iocCell N l, f v ∂unitIocMeasure

private lemma norm_vecStepL2_cellAvgVec_le {N : ℕ} (hN : 0 < N) (f : UnitIocL2) :
    ‖vecStepL2 (cellAvgVec (N := N) f)‖ ≤ ‖f‖ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsq : ‖vecStepL2 (cellAvgVec (N := N) f)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [norm_sq_vecStepL2]
    have hcell (l : Fin N) : (N : ℝ)⁻¹ * (cellAvgVec (N := N) f l) ^ 2 ≤
        ∫ v in iocCell N l, (f v) ^ 2 ∂unitIocMeasure := by
      have hcs' : ∫ v in iocCell N l, |f v| * 1 ∂unitIocMeasure ≤
          (∫ v in iocCell N l, |f v| ^ 2 ∂unitIocMeasure) ^ (1 / 2 : ℝ) *
            (∫ v in iocCell N l, (1 : ℝ) ^ 2 ∂unitIocMeasure) ^ (1 / 2 : ℝ) := by
        simpa only [Real.rpow_two] using integral_mul_le_Lp_mul_Lq_of_nonneg
          Real.HolderConjugate.two_two (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
          (by rw [ENNReal.ofReal_ofNat]; exact ((Lp.memLp f).restrict (iocCell N l)).abs)
          (by rw [ENNReal.ofReal_ofNat]; exact memLp_const 1)
      have h1 : |∫ v in iocCell N l, f v ∂unitIocMeasure| ≤
          ∫ v in iocCell N l, |f v| * 1 ∂unitIocMeasure := by
        simpa only [mul_one] using abs_integral_le_integral_abs (f := fun v ↦ f v)
          (μ := unitIocMeasure.restrict (iocCell N l))
      have h2 : (∫ v in iocCell N l, (1 : ℝ) ^ 2 ∂unitIocMeasure) = (N : ℝ)⁻¹ := by
        simp [measureReal_iocCell]
      have h3 : (∫ v in iocCell N l, |f v| * 1 ∂unitIocMeasure) ^ 2 ≤
          (∫ v in iocCell N l, |f v| ^ 2 ∂unitIocMeasure) * (N : ℝ)⁻¹ := by
        have hpow := pow_le_pow_left₀
          (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) zero_le_one) hcs' 2
        rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), h2] at hpow
        exact hpow
      have hcs2 : (∫ v in iocCell N l, f v ∂unitIocMeasure) ^ 2 ≤
          (N : ℝ)⁻¹ * ∫ v in iocCell N l, (f v) ^ 2 ∂unitIocMeasure := by
        calc (∫ v in iocCell N l, f v ∂unitIocMeasure) ^ 2
            = |∫ v in iocCell N l, f v ∂unitIocMeasure| ^ 2 := (sq_abs _).symm
          _ ≤ (∫ v in iocCell N l, |f v| * 1 ∂unitIocMeasure) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ ≤ (∫ v in iocCell N l, |f v| ^ 2 ∂unitIocMeasure) * (N : ℝ)⁻¹ := h3
          _ = (N : ℝ)⁻¹ * ∫ v in iocCell N l, (f v) ^ 2 ∂unitIocMeasure := by
              simp only [sq_abs, mul_comm]
      have havg : (N : ℝ)⁻¹ * (cellAvgVec (N := N) f l) ^ 2 =
          (N : ℝ) * (∫ v in iocCell N l, f v ∂unitIocMeasure) ^ 2 := by
        simp only [cellAvgVec]; field_simp [hNpos.ne']
      rw [havg]
      calc (N : ℝ) * (∫ v in iocCell N l, f v ∂unitIocMeasure) ^ 2
          ≤ (N : ℝ) * ((N : ℝ)⁻¹ * ∫ v in iocCell N l, (f v) ^ 2 ∂unitIocMeasure) :=
            mul_le_mul_of_nonneg_left hcs2 hNpos.le
        _ = ∫ v in iocCell N l, (f v) ^ 2 ∂unitIocMeasure := by field_simp [hNpos.ne']
    calc (N : ℝ)⁻¹ * ∑ l : Fin N, (cellAvgVec (N := N) f l) ^ 2
        = ∑ l : Fin N, (N : ℝ)⁻¹ * (cellAvgVec (N := N) f l) ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ l : Fin N, ∫ v in iocCell N l, (f v) ^ 2 ∂unitIocMeasure :=
          Finset.sum_le_sum fun l _ ↦ hcell l
      _ = ∫ v in ⋃ l : Fin N, iocCell N l, (f v) ^ 2 ∂unitIocMeasure := by
          rw [integral_iUnion_fintype (fun l ↦ measurableSet_iocCell N l)
            (fun _ _ h ↦ disjoint_iocCell h) (fun _ ↦ ((Lp.memLp f).integrable_sq).integrableOn)]
      _ = ∫ v, (f v) ^ 2 ∂unitIocMeasure := by
          rw [iUnion_iocCell hN, Measure.restrict_eq_self_of_ae_mem ae_mem_Ioc_unitIocMeasure]
      _ = ‖f‖ ^ 2 := (norm_sq_unitIocL2 f).symm
  exact le_of_sq_le_sq hsq (norm_nonneg f)

/-- Exact `L²((0, 1])` operator norm of a step-matrix kernel: for `0 < N` and
`M : Matrix (Fin N) (Fin N) ℝ`, `kernelL2OpNorm (matrixStepKernel M) = (N : ℝ)⁻¹ * ‖M‖`. -/
theorem kernelL2OpNorm_matrixStepKernel {N : ℕ} (hN : 0 < N) (M : Matrix (Fin N) (Fin N) ℝ) :
    kernelL2OpNorm (matrixStepKernel M) = (N : ℝ)⁻¹ * ‖M‖ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hK := isBoundedKernelOnIoc_matrixStepKernel M
  refine le_antisymm ?_ ?_
  · refine kernelL2OpNorm_le_of_bound hK (mul_nonneg (inv_nonneg.mpr hNpos.le) (norm_nonneg M))
      fun f ↦ ?_
    have hact : kernelIntegralCLM (matrixStepKernel M) hK f =
        vecStepL2 ((N : ℝ)⁻¹ • (M.mulVec (cellAvgVec (N := N) f))) := by
      rw [kernelIntegralCLM_eq_iff]
      have hstep : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
          ∫ y, matrixStepKernel M u y * f y ∂unitIocMeasure =
            vecStepFun ((N : ℝ)⁻¹ • (M.mulVec (cellAvgVec (N := N) f))) u := by
        intro u hu; rcases exists_mem_iocCell hN hu with ⟨k, hk⟩
        have hint_all : Integrable (fun y ↦ matrixStepKernel M u y * f y) unitIocMeasure := by
          have hmeas : AEStronglyMeasurable (fun y ↦ matrixStepKernel M u y) unitIocMeasure :=
            ((measurable_uncurry_matrixStepKernel M).comp
              measurable_prodMk_left).aestronglyMeasurable
          exact (integrable_unitIocL2 f).bdd_mul hmeas (Filter.Eventually.of_forall fun y ↦ by
            simpa only [Real.norm_eq_abs] using abs_matrixStepKernel_le M u y)
        have hres : ∫ y, matrixStepKernel M u y * f y ∂unitIocMeasure =
            ∫ y in ⋃ l : Fin N, iocCell N l, matrixStepKernel M u y * f y ∂unitIocMeasure := by
          rw [iUnion_iocCell hN, Measure.restrict_eq_self_of_ae_mem ae_mem_Ioc_unitIocMeasure]
        rw [hres, integral_iUnion_fintype (fun l ↦ measurableSet_iocCell N l)
          (fun _ _ h ↦ disjoint_iocCell h) (fun _ ↦ hint_all.integrableOn)]
        have hsum_eq :
            ∑ l : Fin N, ∫ y in iocCell N l, matrixStepKernel M u y * f y ∂unitIocMeasure =
              ∑ l : Fin N, ∫ y in iocCell N l, M k l * f y ∂unitIocMeasure :=
          Finset.sum_congr rfl fun l _ ↦ setIntegral_congr_fun (measurableSet_iocCell N l)
            fun y hy ↦ by rw [matrixStepKernel_apply_of_mem M hk hy]
        rw [hsum_eq, vecStepFun_apply_of_mem _ hk]
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, cellAvgVec,
          integral_const_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_; field_simp [hNpos.ne']
      filter_upwards [ae_mem_Ioc_unitIocMeasure,
        coeFn_vecStepL2 ((N : ℝ)⁻¹ • (M.mulVec (cellAvgVec (N := N) f)))] with u hu hres
      rw [hstep u hu, ← hres]
    rw [hact]
    let x : EuclideanSpace ℝ (Fin N) :=
      (EuclideanSpace.equiv (Fin N) ℝ).symm (cellAvgVec (N := N) f)
    have hx_norm : ‖x‖ ^ 2 = (N : ℝ) * ‖vecStepL2 (cellAvgVec (N := N) f)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, norm_sq_vecStepL2]; field_simp [hNpos.ne']; simp [x]
    have hy_norm : ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (M.mulVec x)‖ ^ 2 =
        (N : ℝ) ^ 3 * ‖vecStepL2 ((N : ℝ)⁻¹ • (M.mulVec (cellAvgVec (N := N) f)))‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, vecStepL2_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hNpos.le), mul_pow, norm_sq_vecStepL2]
      field_simp [hNpos.ne']; simp [x]
    have hop_sq :
        ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (M.mulVec x)‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖x‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec x) 2
    rw [hy_norm, hx_norm] at hop_sq
    have hnorm_sq : ‖vecStepL2 ((N : ℝ)⁻¹ • (M.mulVec (cellAvgVec (N := N) f)))‖ ^ 2 ≤
        ((N : ℝ)⁻¹ * ‖M‖ * ‖vecStepL2 (cellAvgVec (N := N) f)‖) ^ 2 := by
      calc ‖vecStepL2 ((N : ℝ)⁻¹ • (M.mulVec (cellAvgVec (N := N) f)))‖ ^ 2
          ≤ (‖M‖ ^ 2 * ((N : ℝ) * ‖vecStepL2 (cellAvgVec (N := N) f)‖ ^ 2)) / (N : ℝ) ^ 3 :=
            (le_div_iff₀ (pow_pos hNpos 3)).mpr (by linarith)
        _ = ((N : ℝ)⁻¹ * ‖M‖ * ‖vecStepL2 (cellAvgVec (N := N) f)‖) ^ 2 := by
            field_simp [hNpos.ne']
    have hnorm1 := le_of_sq_le_sq hnorm_sq
      (mul_nonneg (mul_nonneg (inv_nonneg.mpr hNpos.le) (norm_nonneg M)) (norm_nonneg _))
    exact hnorm1.trans (mul_le_mul_of_nonneg_left (norm_vecStepL2_cellAvgVec_le hN f)
      (mul_nonneg (inv_nonneg.mpr hNpos.le) (norm_nonneg M)))
  · have hop_bound : ‖M‖ ≤ (N : ℝ) * kernelL2OpNorm (matrixStepKernel M) := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg hNpos.le (kernelL2OpNorm_nonneg _)) fun x ↦ ?_
      let v : Fin N → ℝ := x
      have hv_norm : ‖vecStepL2 v‖ ^ 2 = (N : ℝ)⁻¹ * ‖x‖ ^ 2 := by
        rw [norm_sq_vecStepL2, PiLp.norm_sq_eq_of_L2]; simp [v]
      have hMx : Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) M x =
          (EuclideanSpace.equiv (Fin N) ℝ).symm (M.mulVec v) := rfl
      rw [hMx]
      have hMx_norm : ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (M.mulVec v)‖ ^ 2 =
          (N : ℝ) ^ 3 * ‖vecStepL2 ((N : ℝ)⁻¹ • (M.mulVec v))‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, vecStepL2_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hNpos.le), mul_pow, norm_sq_vecStepL2]
        field_simp [hNpos.ne']; simp [v]
      have hker := norm_kernelIntegralCLM_apply_le hK (vecStepL2 v)
      rw [kernelIntegralCLM_matrixStepKernel_vecStepL2] at hker
      have hsq : ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (M.mulVec v)‖ ^ 2 ≤
          ((N : ℝ) * kernelL2OpNorm (matrixStepKernel M) * ‖x‖) ^ 2 := by
        rw [hMx_norm]
        calc (N : ℝ) ^ 3 * ‖vecStepL2 ((N : ℝ)⁻¹ • (M.mulVec v))‖ ^ 2
            ≤ (N : ℝ) ^ 3 * (kernelL2OpNorm (matrixStepKernel M) * ‖vecStepL2 v‖) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hker 2)
                (pow_nonneg hNpos.le 3)
          _ = (N : ℝ) ^ 3 * (kernelL2OpNorm (matrixStepKernel M) ^ 2 * ((N : ℝ)⁻¹ * ‖x‖ ^ 2)) := by
              rw [mul_pow, hv_norm]
          _ = ((N : ℝ) * kernelL2OpNorm (matrixStepKernel M) * ‖x‖) ^ 2 := by
              field_simp [hNpos.ne']
      exact le_of_sq_le_sq hsq
        (mul_nonneg (mul_nonneg hNpos.le (kernelL2OpNorm_nonneg _)) (norm_nonneg x))
    rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hNpos]; linarith


/-- Every symmetric `[0, 1]`-valued `TauCeti.DenseGraphLimits.Graphon` on `unitIocMeasure`
satisfies `IsWeightGraphon`. -/
lemma isWeightGraphon_of_denseGraphon
    (W : TauCeti.DenseGraphLimits.Graphon ℝ unitIocMeasure) :
    IsWeightGraphon (fun u v ↦ W u v) :=
  ⟨W.measurable.aestronglyMeasurable, fun u _ v _ ↦ W.mem_Icc u v⟩

/-- Every `TauCeti.DenseGraphLimits.Graphon` on `unitIocMeasure` satisfies `IsSymmKernelOnIoc`. -/
lemma isSymmKernelOnIoc_of_denseGraphon
    (W : TauCeti.DenseGraphLimits.Graphon ℝ unitIocMeasure) :
    IsSymmKernelOnIoc (fun u v ↦ W u v) :=
  fun u _ v _ ↦ W.symm u v

end Papers.arxiv_2405_08623
