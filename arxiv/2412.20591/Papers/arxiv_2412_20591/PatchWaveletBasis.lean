module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, "Local ultrametric
   approximation of graph distance based Laplacian diffusion", arXiv:2412.20591,
   https://arxiv.org/abs/2412.20591. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.MichonTree.Wavelet
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Sum
public import Papers.arxiv_2412_20591.VietorisRipsPartition

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disjoint-Union Patch Wavelet Hilbert Basis and Unified Locally Ultrametric Operator

This module constructs the shared disjoint-union ultrametric tree-boundary Hilbert space
`MeasureTheory.Lp ℂ 2 (clusterExtensionMeasure m μ)` over Vietoris–Rips clusters and the unified
locally ultrametric integral operator `locallyUltrametricOp` used for both the hierarchical Parisi
operator and the locally ultrametric Laplacian in Patrick Erik Bradley, *Local ultrametric
approximation of graph distance based Laplacian diffusion* (`arXiv:2412.20591v1`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2412_20591.clusterExtensionMeasure`: disjoint-union weighted measure
  `∑ C, m C • (μ C).map (Sigma.mk C)` on `Σ C : VrCluster G w ε, Z C`, together with finiteness,
  almost-everywhere, integrability, `MemLp`, and integral-splitting formulas.
- `Papers.arxiv_2412_20591.locallyUltrametricExtensionDist`,
  `Papers.arxiv_2412_20591.locallyUltrametricOp`: patchwise ultrametric extension distance and
  unified distance-power integral operator on `Σ C : VrCluster G w ε, Z C`.
- `Papers.arxiv_2412_20591.patchClusterEmbed`,
  `Papers.arxiv_2412_20591.patchClusterSubspace`: weighted isometric embedding of
  cluster-constant functions into `Lp ℂ 2 (clusterExtensionMeasure m μ)`.
- `Papers.arxiv_2412_20591.patchWaveletFun`, `Papers.arxiv_2412_20591.patchWaveletLp`,
  `Papers.arxiv_2412_20591.orthonormal_patchWaveletLp`,
  `Papers.arxiv_2412_20591.patchWaveletLp_mem_orthogonal_patchClusterSubspace`:
  intra-cluster scaled Michon/Kozyrev wavelets, their orthonormality, and orthogonality to the
  cluster-constant subspace.
- `Papers.arxiv_2412_20591.hilbertBasis_of_patchCluster_orthonormal`: complete `HilbertBasis`
  gluing any orthonormal basis of `patchClusterSubspace m μ` with the intra-cluster patch wavelets.
- `Papers.arxiv_2412_20591.locallyUltrametricOp_clusterConst_eq`,
  `Papers.arxiv_2412_20591.locallyUltrametricOp_patchWavelet_eq`,
  `Papers.arxiv_2412_20591.locallyUltrametricOp_patchWavelet_eq_of_equity`:
  exact evaluation of `locallyUltrametricOp` on cluster-constant functions and intra-cluster
  wavelets.

## Source correspondence

Corresponds to `locUltraGraphs.tex`, Subsection 3.2 (lines 968–1048):
- Locally ultrametric Radon measure extension and integral operator (Theorem 3.7, lines 985–1012).
- Locally ultrametric Laplacian spectrum (Corollary 3.8, lines 1014–1048).
-/

public section

namespace Papers.arxiv_2412_20591

open scoped InnerProductSpace PaperLib.MeasureTheory.IsEquityMeasure
open MeasureTheory PaperLib PaperLib.MeasureTheory

/-! ### Disjoint-union cluster extension measure -/

section ClusterExtensionMeasure

variable {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ} {ε : ℝ}
variable {Z : VrCluster G w ε → Type*}

private lemma preimage_sigmaMk_image_ne {C C' : VrCluster G w ε} (hne : C' ≠ C)
    (s : Set (Z C)) : Sigma.mk C' ⁻¹' (Sigma.mk C '' s) = ∅ := by
  ext x
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  exact fun _ _ hxy ↦ hne (congrArg Sigma.fst hxy).symm

variable [∀ C, MeasurableSpace (Z C)]

/-- The canonical injection `Sigma.mk C` is a measurable embedding into `Σ C', Z C'`. -/
theorem measurableEmbedding_sigmaMk (C : VrCluster G w ε) :
    MeasurableEmbedding (Sigma.mk C : Z C → Σ C', Z C') where
  injective := sigma_mk_injective
  measurable := fun _ hs ↦ (MeasurableSpace.measurableSet_iInf.mp hs) C
  measurableSet_image' s hs := by
    rw [MeasurableSpace.measurableSet_iInf]
    intro C'
    change MeasurableSet (Sigma.mk C' ⁻¹' (Sigma.mk C '' s))
    by_cases h : C' = C
    · subst h; simpa only [Set.preimage_image_eq _ sigma_mk_injective] using hs
    · rw [preimage_sigmaMk_image_ne h s]; exact MeasurableSet.empty

private lemma measurable_from_sigma_mk {α : Type*} [MeasurableSpace α]
    {f : (Σ C, Z C) → α} (hf : ∀ C, Measurable (fun x : Z C ↦ f ⟨C, x⟩)) : Measurable f :=
  fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mpr fun C ↦ hf C hs

private lemma ae_smul_measure_iff_of_ne_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : ENNReal} (hc : c ≠ 0) {P : α → Prop} : (∀ᵐ x ∂(c • μ), P x) ↔ ∀ᵐ x ∂μ, P x := by
  simp only [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or]

private lemma aestronglyMeasurable_smul_measure_iff_of_ne_zero {α E : Type*}
    [MeasurableSpace α] [TopologicalSpace E] {μ : Measure α} {c : ENNReal} (hc : c ≠ 0)
    {f : α → E} : AEStronglyMeasurable f (c • μ) ↔ AEStronglyMeasurable f μ :=
  ⟨fun ⟨g, hg, hfg⟩ ↦ ⟨g, hg, (ae_smul_measure_iff_of_ne_zero hc).mp hfg⟩,
   fun ⟨g, hg, hfg⟩ ↦ ⟨g, hg, (ae_smul_measure_iff_of_ne_zero hc).mpr hfg⟩⟩

/-- Disjoint-union weighted measure `ν = ∑ C, m C • (μ C).map (Sigma.mk C)` on
`Σ C : VrCluster G w ε, Z C`. -/
noncomputable def clusterExtensionMeasure (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C)) :
    Measure (Σ C : VrCluster G w ε, Z C) :=
  Measure.sum fun C ↦ (ENNReal.ofReal (m C) • μ C).map (Sigma.mk C)

/-- Explicit equational unfolding of `clusterExtensionMeasure`. -/
theorem clusterExtensionMeasure_def (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C)) :
    clusterExtensionMeasure m μ =
      Measure.sum fun C ↦ (ENNReal.ofReal (m C) • μ C).map (Sigma.mk C) := by rfl

/-- Measure of a measurable set under `clusterExtensionMeasure`. -/
theorem clusterExtensionMeasure_apply [Fintype (VrCluster G w ε)]
    (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    {s : Set (Σ C, Z C)} (hs : MeasurableSet s) :
    clusterExtensionMeasure m μ s =
      ∑ C : VrCluster G w ε, ENNReal.ofReal (m C) * μ C (Sigma.mk C ⁻¹' s) := by
  rw [clusterExtensionMeasure_def, Measure.sum_apply _ hs, tsum_fintype]
  exact Finset.sum_congr rfl fun C _ ↦ by
    rw [(measurableEmbedding_sigmaMk C).map_apply, smul_apply, smul_eq_mul]

/-- `clusterExtensionMeasure m μ` is a finite measure whenever each patch measure `μ C` is
finite. -/
instance instIsFiniteMeasureClusterExtensionMeasure [Finite (VrCluster G w ε)]
    (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C)) [∀ C, IsFiniteMeasure (μ C)] :
    IsFiniteMeasure (clusterExtensionMeasure m μ) :=
  ⟨by
    let _ := Fintype.ofFinite (VrCluster G w ε)
    rw [clusterExtensionMeasure_apply m μ MeasurableSet.univ]
    exact ENNReal.sum_lt_top.mpr fun C _ ↦
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (μ C) _)⟩

/-- Measure of an embedded patch subset `Sigma.mk C '' s` under `clusterExtensionMeasure`. -/
theorem clusterExtensionMeasure_image_sigmaMk [Finite (VrCluster G w ε)]
    (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    (C : VrCluster G w ε) {s : Set (Z C)} (hs : MeasurableSet s) :
    clusterExtensionMeasure m μ (Sigma.mk C '' s) = ENNReal.ofReal (m C) * μ C s := by
  classical
  let _ := Fintype.ofFinite (VrCluster G w ε)
  rw [clusterExtensionMeasure_apply m μ
      ((measurableEmbedding_sigmaMk C).measurableSet_image.mpr hs),
    Finset.sum_eq_single C]
  · simp [Set.preimage_image_eq _ sigma_mk_injective]
  · intro C' _ hne; simp [preimage_sigmaMk_image_ne hne s]
  · intro hC; exact absurd (Finset.mem_univ C) hC

/-- Real measure of an embedded patch subset `Sigma.mk C '' s` under `clusterExtensionMeasure`. -/
theorem clusterExtensionMeasure_real_image_sigmaMk [Finite (VrCluster G w ε)]
    (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C)) (C : VrCluster G w ε) (hmC : 0 ≤ m C)
    {s : Set (Z C)} (hs : MeasurableSet s) :
    (clusterExtensionMeasure m μ).real (Sigma.mk C '' s) = m C * (μ C).real s := by
  rw [measureReal_def, clusterExtensionMeasure_image_sigmaMk m μ C hs,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hmC, measureReal_def]

/-- Real measure of an entire cluster patch `Set.range (Sigma.mk C)` under
`clusterExtensionMeasure`. -/
theorem clusterExtensionMeasure_real_range_sigmaMk [Finite (VrCluster G w ε)]
    (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C)) [∀ C, IsProbabilityMeasure (μ C)]
    (C : VrCluster G w ε) (hmC : 0 ≤ m C) :
    (clusterExtensionMeasure m μ).real (Set.range (Sigma.mk C : Z C → Σ C', Z C')) = m C := by
  rw [← Set.image_univ, clusterExtensionMeasure_real_image_sigmaMk m μ C hmC MeasurableSet.univ,
    probReal_univ, mul_one]

/-- Almost-everywhere characterization for `clusterExtensionMeasure` with positive weights. -/
theorem ae_clusterExtensionMeasure_iff [Countable (VrCluster G w ε)]
    (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    (hm : ∀ C, 0 < m C) {P : (Σ C, Z C) → Prop} :
    (∀ᵐ p ∂clusterExtensionMeasure m μ, P p) ↔ ∀ C, ∀ᵐ x ∂μ C, P ⟨C, x⟩ := by
  rw [clusterExtensionMeasure_def, Measure.ae_sum_iff]
  exact forall_congr' fun C ↦ by
    rw [(measurableEmbedding_sigmaMk C).ae_map_iff,
      ae_smul_measure_iff_of_ne_zero (ENNReal.ofReal_pos.mpr (hm C)).ne']

/-- Integrability characterization for `clusterExtensionMeasure` with positive weights. -/
theorem integrable_clusterExtensionMeasure_iff [Finite (VrCluster G w ε)]
    (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    (hm : ∀ C, 0 < m C) {E : Type*} [NormedAddCommGroup E] {f : (Σ C, Z C) → E} :
    Integrable f (clusterExtensionMeasure m μ) ↔ ∀ C, Integrable (fun x ↦ f ⟨C, x⟩) (μ C) := by
  let _ := Fintype.ofFinite (VrCluster G w ε)
  rw [clusterExtensionMeasure_def, integrable_sum_measure_iff]
  have hterm : ∀ C, Integrable f ((ENNReal.ofReal (m C) • μ C).map (Sigma.mk C)) ↔
      Integrable (fun x ↦ f ⟨C, x⟩) (μ C) := fun C ↦ by
    rw [(measurableEmbedding_sigmaMk C).integrable_map_iff]
    exact integrable_smul_measure (ENNReal.ofReal_pos.mpr (hm C)).ne' ENNReal.ofReal_ne_top
  exact ⟨fun h C ↦ (hterm C).mp (h.1 C),
    fun h ↦ ⟨fun C ↦ (hterm C).mpr (h C), (hasSum_fintype _).summable⟩⟩

/-- `MemLp` characterization for `clusterExtensionMeasure` with positive weights at exponent `2`.
-/
theorem memLp_clusterExtensionMeasure_iff [Finite (VrCluster G w ε)]
    (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    (hm : ∀ C, 0 < m C) {E : Type*} [NormedAddCommGroup E] {f : (Σ C, Z C) → E} :
    MemLp f 2 (clusterExtensionMeasure m μ) ↔ ∀ C, MemLp (fun x ↦ f ⟨C, x⟩) 2 (μ C) := by
  have haesm : AEStronglyMeasurable f (clusterExtensionMeasure m μ) ↔
      ∀ C, AEStronglyMeasurable (fun x ↦ f ⟨C, x⟩) (μ C) := by
    rw [clusterExtensionMeasure_def, aestronglyMeasurable_sum_measure_iff]
    exact forall_congr' fun C ↦ by
      rw [(measurableEmbedding_sigmaMk C).aestronglyMeasurable_map_iff]
      exact aestronglyMeasurable_smul_measure_iff_of_ne_zero (ENNReal.ofReal_pos.mpr (hm C)).ne'
  refine ⟨fun hf C ↦ (memLp_two_iff_integrable_sq_norm ((haesm.mp hf.aestronglyMeasurable) C)).mpr
      ((integrable_clusterExtensionMeasure_iff m μ hm).mp hf.norm.integrable_sq C),
    fun hf ↦ (memLp_two_iff_integrable_sq_norm
      (haesm.mpr fun C ↦ (hf C).aestronglyMeasurable)).mpr
      ((integrable_clusterExtensionMeasure_iff m μ hm).mpr fun C ↦ (hf C).norm.integrable_sq)⟩

/-- Bochner integral over `clusterExtensionMeasure` splits as a weighted finite sum of patch
integrals. -/
theorem integral_clusterExtensionMeasure [Fintype (VrCluster G w ε)]
    (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    (hm : ∀ C, 0 ≤ m C) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Σ C, Z C) → E} (hf : ∀ C, Integrable (fun x ↦ f ⟨C, x⟩) (μ C)) :
    ∫ p, f p ∂clusterExtensionMeasure m μ =
      ∑ C : VrCluster G w ε, m C • ∫ x, f ⟨C, x⟩ ∂μ C := by
  have hint : Integrable f (clusterExtensionMeasure m μ) := by
    rw [clusterExtensionMeasure_def, integrable_sum_measure_iff]
    exact ⟨fun C ↦ by
      rw [(measurableEmbedding_sigmaMk C).integrable_map_iff]
      exact (hf C).smul_measure ENNReal.ofReal_ne_top, (hasSum_fintype _).summable⟩
  rw [clusterExtensionMeasure_def, integral_sum_measure hint, tsum_fintype]
  exact Finset.sum_congr rfl fun C _ ↦ by
    rw [(measurableEmbedding_sigmaMk C).integral_map, integral_smul_measure,
      ENNReal.toReal_ofReal (hm C)]

/-- Bochner integral of a function supported on a single cluster patch `C₀`. -/
theorem integral_clusterExtensionMeasure_eq_single [Finite (VrCluster G w ε)]
    (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C)) (hm : ∀ C, 0 ≤ m C) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C₀ : VrCluster G w ε) {f : (Σ C, Z C) → E}
    (hf₀ : Integrable (fun x ↦ f ⟨C₀, x⟩) (μ C₀))
    (hzero : ∀ C, C ≠ C₀ → ∀ x, f ⟨C, x⟩ = 0) :
    ∫ p, f p ∂clusterExtensionMeasure m μ = m C₀ • ∫ x, f ⟨C₀, x⟩ ∂μ C₀ := by
  classical
  let _ := Fintype.ofFinite (VrCluster G w ε)
  have hint : ∀ C, Integrable (fun x ↦ f ⟨C, x⟩) (μ C) := fun C ↦ by
    by_cases h : C = C₀
    · rcases h.symm with rfl; exact hf₀
    · rw [funext (hzero C h)]; exact integrable_zero (Z C) E (μ C)
  rw [integral_clusterExtensionMeasure m μ hm hint, Finset.sum_eq_single C₀]
  · intro C _ hne; simp only [funext (hzero C hne), integral_zero, smul_zero]
  · intro hmem; exact absurd (Finset.mem_univ C₀) hmem

/-- Set Bochner integral over `clusterExtensionMeasure` splits as a weighted finite sum of patch
set integrals. -/
theorem setIntegral_clusterExtensionMeasure [Fintype (VrCluster G w ε)]
    (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    (hm : ∀ C, 0 ≤ m C) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set (Σ C, Z C)} (hs : MeasurableSet s) {f : (Σ C, Z C) → E}
    (hf : ∀ C, IntegrableOn (fun x ↦ f ⟨C, x⟩) (Sigma.mk C ⁻¹' s) (μ C)) :
    ∫ p in s, f p ∂clusterExtensionMeasure m μ =
      ∑ C : VrCluster G w ε, m C • ∫ x in Sigma.mk C ⁻¹' s, f ⟨C, x⟩ ∂μ C := by
  rw [← integral_indicator hs, integral_clusterExtensionMeasure m μ hm]
  · refine Finset.sum_congr rfl fun C _ ↦ ?_
    congr 1; rw [← integral_indicator ((measurableEmbedding_sigmaMk C).measurable hs)]; rfl
  · exact fun C ↦ (integrable_indicator_iff ((measurableEmbedding_sigmaMk C).measurable hs)).mpr
      (hf C)

end ClusterExtensionMeasure

/-! ### Locally ultrametric extension distance and unified integral operator -/

section LocallyUltrametricOperator

variable {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ} {ε : ℝ}
variable {Z : VrCluster G w ε → Type*} [DecidableEq (VrCluster G w ε)]

/-- Patchwise ultrametric extension distance on `Σ C : VrCluster G w ε, Z C`: coincides with the
intra-cluster ultrametric `dist` inside each cluster `C`, and with `dClust C₁ C₂` between distinct
clusters `C₁ ≠ C₂`. -/
noncomputable def locallyUltrametricExtensionDist [∀ C, Dist (Z C)]
    (dClust : VrCluster G w ε → VrCluster G w ε → ℝ) (p q : Σ C : VrCluster G w ε, Z C) : ℝ :=
  if h : p.1 = q.1 then dist (h ▸ p.2) q.2 else dClust p.1 q.1

/-- Explicit equational unfolding of `locallyUltrametricExtensionDist`. -/
theorem locallyUltrametricExtensionDist_def [∀ C, Dist (Z C)]
    (dClust : VrCluster G w ε → VrCluster G w ε → ℝ) (p q : Σ C : VrCluster G w ε, Z C) :
    locallyUltrametricExtensionDist dClust p q =
      if h : p.1 = q.1 then dist (h ▸ p.2) q.2 else dClust p.1 q.1 := by rfl

/-- Evaluation of `locallyUltrametricExtensionDist` on two points in the same cluster. -/
@[simp]
theorem locallyUltrametricExtensionDist_same [∀ C, Dist (Z C)]
    (dClust : VrCluster G w ε → VrCluster G w ε → ℝ) (C : VrCluster G w ε) (x y : Z C) :
    locallyUltrametricExtensionDist dClust ⟨C, x⟩ ⟨C, y⟩ = dist x y := by
  simp [locallyUltrametricExtensionDist]

/-- Evaluation of `locallyUltrametricExtensionDist` on two points in distinct clusters. -/
@[simp]
theorem locallyUltrametricExtensionDist_ne [∀ C, Dist (Z C)]
    (dClust : VrCluster G w ε → VrCluster G w ε → ℝ) {C₁ C₂ : VrCluster G w ε} (h : C₁ ≠ C₂)
    (x : Z C₁) (y : Z C₂) :
    locallyUltrametricExtensionDist dClust ⟨C₁, x⟩ ⟨C₂, y⟩ = dClust C₁ C₂ := by
  simp [locallyUltrametricExtensionDist, h]

/-- Symmetry of `locallyUltrametricExtensionDist` when `dClust` is symmetric. -/
theorem locallyUltrametricExtensionDist_symm [∀ C, PseudoMetricSpace (Z C)]
    {dClust : VrCluster G w ε → VrCluster G w ε → ℝ}
    (hdClust : ∀ C₁ C₂, dClust C₁ C₂ = dClust C₂ C₁) (p q : Σ C : VrCluster G w ε, Z C) :
    locallyUltrametricExtensionDist dClust p q = locallyUltrametricExtensionDist dClust q p := by
  rcases p with ⟨C₁, x⟩; rcases q with ⟨C₂, y⟩
  by_cases h : C₁ = C₂
  · subst h; simp [dist_comm]
  · simp [h, Ne.symm h, hdClust C₁ C₂]

/-- Unified distance-power integral operator on `Σ C : VrCluster G w ε, Z C` induced by
`locallyUltrametricExtensionDist dClust`, exponent `α`, and measure `ν`. -/
noncomputable def locallyUltrametricOp [∀ C, Dist (Z C)] [∀ C, MeasurableSpace (Z C)]
    (dClust : VrCluster G w ε → VrCluster G w ε → ℝ) (α : ℝ)
    (ν : Measure (Σ C : VrCluster G w ε, Z C)) (f : (Σ C : VrCluster G w ε, Z C) → ℂ)
    (p : Σ C : VrCluster G w ε, Z C) : ℂ :=
  ∫ q : Σ C : VrCluster G w ε, Z C,
    distPowerKernel (locallyUltrametricExtensionDist dClust) α p q • (f p - f q) ∂ν

/-- Explicit equational unfolding of `locallyUltrametricOp`. -/
theorem locallyUltrametricOp_def [∀ C, Dist (Z C)] [∀ C, MeasurableSpace (Z C)]
    (dClust : VrCluster G w ε → VrCluster G w ε → ℝ) (α : ℝ)
    (ν : Measure (Σ C : VrCluster G w ε, Z C)) (f : (Σ C : VrCluster G w ε, Z C) → ℂ)
    (p : Σ C : VrCluster G w ε, Z C) :
    locallyUltrametricOp dClust α ν f p =
      ∫ q : Σ C : VrCluster G w ε, Z C,
        distPowerKernel (locallyUltrametricExtensionDist dClust) α p q • (f p - f q) ∂ν := by rfl

end LocallyUltrametricOperator

/-! ### Cluster-constant subspace of `Lp ℂ 2 (clusterExtensionMeasure m μ)` -/

section PatchClusterSubspace

variable {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ} {ε : ℝ}
variable {Z : VrCluster G w ε → Type*} [Fintype (VrCluster G w ε)] [∀ C, MeasurableSpace (Z C)]

omit [Fintype (VrCluster G w ε)] in
private lemma memLp_patchClusterConst [Finite (VrCluster G w ε)]
    (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    [∀ C, IsFiniteMeasure (μ C)] (g : VrCluster G w ε → ℂ) :
    MemLp (fun p : Σ C : VrCluster G w ε, Z C ↦ g p.1) 2 (clusterExtensionMeasure m μ) := by
  let _ := Fintype.ofFinite (VrCluster G w ε)
  exact MemLp.of_bound (measurable_from_sigma_mk fun _ ↦ by simp).aestronglyMeasurable
    (∑ C : VrCluster G w ε, ‖g C‖)
    (Filter.Eventually.of_forall fun p ↦
      Finset.single_le_sum (fun C _ ↦ norm_nonneg (g C)) (Finset.mem_univ p.1))

/-- Linear embedding of cluster-valued functions `g : VrCluster G w ε → ℂ` as patchwise-constant
functions in `Lp ℂ 2 (clusterExtensionMeasure m μ)`. -/
noncomputable def patchClusterEmbed (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    [∀ C, IsFiniteMeasure (μ C)] :
    (VrCluster G w ε → ℂ) →ₗ[ℂ] Lp ℂ 2 (clusterExtensionMeasure m μ) where
  toFun g := (memLp_patchClusterConst m μ g).toLp (fun p ↦ g p.1)
  map_add' g₁ g₂ := by
    apply Lp.ext
    filter_upwards [(memLp_patchClusterConst m μ (g₁ + g₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_patchClusterConst m μ g₁).toLp (fun p ↦ g₁ p.1))
        ((memLp_patchClusterConst m μ g₂).toLp (fun p ↦ g₂ p.1)),
      (memLp_patchClusterConst m μ g₁).coeFn_toLp,
      (memLp_patchClusterConst m μ g₂).coeFn_toLp] with p hp hadd h₁ h₂
    change ((memLp_patchClusterConst m μ (g₁ + g₂)).toLp (fun q ↦ (g₁ + g₂) q.1) : _ → ℂ) p = _
    rw [hp, hadd, Pi.add_apply, Pi.add_apply, h₁, h₂]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [(memLp_patchClusterConst m μ (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_patchClusterConst m μ g).toLp (fun p ↦ g p.1)),
      (memLp_patchClusterConst m μ g).coeFn_toLp] with p hp hsmul h₁
    change ((memLp_patchClusterConst m μ (c • g)).toLp (fun q ↦ (c • g) q.1) : _ → ℂ) p = _
    rw [hp, RingHom.id_apply, hsmul, Pi.smul_apply, Pi.smul_apply, h₁]

/-- Almost-everywhere pointwise representative of `patchClusterEmbed m μ g`. -/
theorem coeFn_patchClusterEmbed (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    [∀ C, IsFiniteMeasure (μ C)] (g : VrCluster G w ε → ℂ) :
    (patchClusterEmbed m μ g : (Σ C, Z C) → ℂ) =ᵐ[clusterExtensionMeasure m μ]
      fun p ↦ g p.1 :=
  (memLp_patchClusterConst m μ g).coeFn_toLp

/-- Weighted inner-product identity on the cluster-constant subspace. -/
theorem inner_patchClusterEmbed_eq (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    [∀ C, IsProbabilityMeasure (μ C)] (hm : ∀ C, 0 ≤ m C)
    (g₁ g₂ : VrCluster G w ε → ℂ) :
    ⟪patchClusterEmbed m μ g₁, patchClusterEmbed m μ g₂⟫_ℂ =
      ∑ C : VrCluster G w ε, (m C : ℂ) * star (g₁ C) * g₂ C := by
  rw [L2.inner_def]
  have hae : (fun p : Σ C, Z C ↦
      ⟪(patchClusterEmbed m μ g₁ : (Σ C, Z C) → ℂ) p,
        (patchClusterEmbed m μ g₂ : (Σ C, Z C) → ℂ) p⟫_ℂ) =ᵐ[clusterExtensionMeasure m μ]
      fun p ↦ star (g₁ p.1) * g₂ p.1 := by
    filter_upwards [coeFn_patchClusterEmbed m μ g₁, coeFn_patchClusterEmbed m μ g₂] with p h₁ h₂
    simp [h₁, h₂, mul_comm]
  rw [integral_congr_ae hae, integral_clusterExtensionMeasure m μ hm
    (fun C ↦ by simpa using integrable_const (star (g₁ C) * g₂ C))]
  exact Finset.sum_congr rfl fun C _ ↦ by
    simp only [integral_const, probReal_univ, one_smul, Complex.real_smul, mul_assoc]

/-- The cluster-constant subspace of `Lp ℂ 2 (clusterExtensionMeasure m μ)`. -/
noncomputable def patchClusterSubspace (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    [∀ C, IsFiniteMeasure (μ C)] :
    Submodule ℂ (Lp ℂ 2 (clusterExtensionMeasure m μ)) :=
  LinearMap.range (patchClusterEmbed m μ)

/-- Explicit equational unfolding of `patchClusterSubspace`. -/
theorem patchClusterSubspace_def (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    [∀ C, IsFiniteMeasure (μ C)] :
    patchClusterSubspace m μ = LinearMap.range (patchClusterEmbed m μ) := by rfl

/-- Membership characterization for `patchClusterSubspace`. -/
@[simp]
theorem mem_patchClusterSubspace_iff (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    [∀ C, IsFiniteMeasure (μ C)] (f : Lp ℂ 2 (clusterExtensionMeasure m μ)) :
    f ∈ patchClusterSubspace m μ ↔ ∃ g : VrCluster G w ε → ℂ, patchClusterEmbed m μ g = f :=
  Iff.rfl

end PatchClusterSubspace

/-! ### Intra-cluster scaled Michon/Kozyrev wavelets -/

section PatchWavelets

variable {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ} {ε : ℝ}
variable {Z : VrCluster G w ε → Type*} [DecidableEq (VrCluster G w ε)]
variable [∀ C, MetricSpace (Z C)] [∀ C, IsUltrametricDist (Z C)]
variable [∀ C, CompactSpace (Z C)] [∀ C, PerfectSpace (Z C)] [∀ C, MeasurableSpace (Z C)]

/-- Pointwise intra-cluster scaled Michon/Kozyrev wavelet supported on cluster `C₀`. -/
noncomputable def patchWaveletFun (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    (C₀ : VrCluster G w ε) (v : MichonVertex (Z C₀)) (j : Fin (v.branching - 1))
    (p : Σ C : VrCluster G w ε, Z C) : ℂ :=
  if h : p.1 = C₀ then
    ((Real.sqrt (m C₀) : ℝ) : ℂ)⁻¹ * michonWavelet (μ C₀) v j (h ▸ p.2)
  else 0

/-- Explicit equational unfolding of `patchWaveletFun`. -/
theorem patchWaveletFun_def (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    (C₀ : VrCluster G w ε) (v : MichonVertex (Z C₀)) (j : Fin (v.branching - 1))
    (p : Σ C : VrCluster G w ε, Z C) :
    patchWaveletFun m μ C₀ v j p =
      if h : p.1 = C₀ then
        ((Real.sqrt (m C₀) : ℝ) : ℂ)⁻¹ * michonWavelet (μ C₀) v j (h ▸ p.2)
      else 0 := by rfl

/-- Evaluation of `patchWaveletFun` inside its supporting cluster `C₀`. -/
@[simp]
theorem patchWaveletFun_same (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    (C₀ : VrCluster G w ε) (v : MichonVertex (Z C₀)) (j : Fin (v.branching - 1)) (x : Z C₀) :
    patchWaveletFun m μ C₀ v j ⟨C₀, x⟩ =
      ((Real.sqrt (m C₀) : ℝ) : ℂ)⁻¹ * michonWavelet (μ C₀) v j x := by
  simp [patchWaveletFun]

/-- Evaluation of `patchWaveletFun` outside its supporting cluster `C₀`. -/
@[simp]
theorem patchWaveletFun_ne (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    {C C₀ : VrCluster G w ε} (h : C ≠ C₀) (v : MichonVertex (Z C₀))
    (j : Fin (v.branching - 1)) (x : Z C) :
    patchWaveletFun m μ C₀ v j ⟨C, x⟩ = 0 := by
  simp [patchWaveletFun, h]

variable [∀ C, BorelSpace (Z C)]

private lemma measurable_patchWaveletFun (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    (C₀ : VrCluster G w ε) (v : MichonVertex (Z C₀)) (j : Fin (v.branching - 1)) :
    Measurable (patchWaveletFun m μ C₀ v j) := by
  refine measurable_from_sigma_mk fun C ↦ ?_
  by_cases h : C = C₀
  · rcases h.symm with rfl
    have hfun : (fun x : Z C₀ ↦ patchWaveletFun m μ C₀ v j ⟨C₀, x⟩) =
        fun x ↦ ((Real.sqrt (m C₀) : ℝ) : ℂ)⁻¹ * (michonWaveletLC (μ C₀) v j) x := by
      ext x; rw [patchWaveletFun_same, coe_michonWaveletLC]
    rw [hfun]; exact measurable_const.mul (michonWaveletLC (μ C₀) v j).continuous.measurable
  · rw [show (fun x : Z C ↦ patchWaveletFun m μ C₀ v j ⟨C, x⟩) = fun _ ↦ 0 from
      funext (patchWaveletFun_ne m μ h v j)]
    exact measurable_const

variable [Fintype (VrCluster G w ε)]

omit [Fintype (VrCluster G w ε)] in
private lemma memLp_patchWaveletFun [Finite (VrCluster G w ε)]
    (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    [∀ C, IsFiniteMeasure (μ C)] (C₀ : VrCluster G w ε) (v : MichonVertex (Z C₀))
    (j : Fin (v.branching - 1)) :
    MemLp (patchWaveletFun m μ C₀ v j) 2 (clusterExtensionMeasure m μ) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((continuous_const.mul (michonWaveletLC (μ C₀) v j).continuous).norm).continuousOn
  refine MemLp.of_bound (measurable_patchWaveletFun m μ C₀ v j).aestronglyMeasurable (max M 0)
    (Filter.Eventually.of_forall fun ⟨C, x⟩ ↦ ?_)
  by_cases h : C = C₀
  · rcases h.symm with rfl
    rw [patchWaveletFun_same, ← coe_michonWaveletLC]
    have hx := hM x (Set.mem_univ x)
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hx
    exact hx.trans (le_max_left M 0)
  · rw [patchWaveletFun_ne m μ h v j x, norm_zero]; exact le_max_right M 0

/-- Intra-cluster scaled Michon/Kozyrev wavelet as an element of
`Lp ℂ 2 (clusterExtensionMeasure m μ)`. -/
noncomputable def patchWaveletLp (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    [∀ C, IsFiniteMeasure (μ C)] (C₀ : VrCluster G w ε) (v : MichonVertex (Z C₀))
    (j : Fin (v.branching - 1)) : Lp ℂ 2 (clusterExtensionMeasure m μ) :=
  (memLp_patchWaveletFun m μ C₀ v j).toLp (patchWaveletFun m μ C₀ v j)

/-- Almost-everywhere pointwise representative of `patchWaveletLp`. -/
theorem coeFn_patchWaveletLp (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    [∀ C, IsFiniteMeasure (μ C)] (C₀ : VrCluster G w ε) (v : MichonVertex (Z C₀))
    (j : Fin (v.branching - 1)) :
    (patchWaveletLp m μ C₀ v j : (Σ C, Z C) → ℂ) =ᵐ[clusterExtensionMeasure m μ]
      patchWaveletFun m μ C₀ v j :=
  (memLp_patchWaveletFun m μ C₀ v j).coeFn_toLp

omit [∀ C, BorelSpace (Z C)] [Fintype (VrCluster G w ε)] in
private lemma inner_patchWaveletFun_same (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    (C : VrCluster G w ε) (hmC : 0 < m C) (v₁ v₂ : MichonVertex (Z C))
    (j₁ : Fin (v₁.branching - 1)) (j₂ : Fin (v₂.branching - 1)) (x : Z C) :
    ⟪patchWaveletFun m μ C v₁ j₁ ⟨C, x⟩, patchWaveletFun m μ C v₂ j₂ ⟨C, x⟩⟫_ℂ =
      ((m C : ℝ) : ℂ)⁻¹ * ⟪michonWavelet (μ C) v₁ j₁ x, michonWavelet (μ C) v₂ j₂ x⟫_ℂ := by
  rw [patchWaveletFun_same, patchWaveletFun_same]
  have hsq : ((Real.sqrt (m C) : ℝ) : ℂ) * ((Real.sqrt (m C) : ℝ) : ℂ) = (m C : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hmC.le
  change (((Real.sqrt (m C) : ℝ) : ℂ)⁻¹ * michonWavelet (μ C) v₂ j₂ x) *
      starRingEnd ℂ (((Real.sqrt (m C) : ℝ) : ℂ)⁻¹ * michonWavelet (μ C) v₁ j₁ x) =
    ((m C : ℝ) : ℂ)⁻¹ * (michonWavelet (μ C) v₂ j₂ x * starRingEnd ℂ (michonWavelet (μ C) v₁ j₁ x))
  simp only [map_mul, map_inv₀, Complex.conj_ofReal]
  calc (((Real.sqrt (m C) : ℝ) : ℂ)⁻¹ * michonWavelet (μ C) v₂ j₂ x) *
        (((Real.sqrt (m C) : ℝ) : ℂ)⁻¹ * starRingEnd ℂ (michonWavelet (μ C) v₁ j₁ x))
      = (((Real.sqrt (m C) : ℝ) : ℂ) * ((Real.sqrt (m C) : ℝ) : ℂ))⁻¹ *
          (michonWavelet (μ C) v₂ j₂ x * starRingEnd ℂ (michonWavelet (μ C) v₁ j₁ x)) := by
        rw [mul_inv]; ring
    _ = ((m C : ℝ) : ℂ)⁻¹ *
          (michonWavelet (μ C) v₂ j₂ x * starRingEnd ℂ (michonWavelet (μ C) v₁ j₁ x)) := by
        rw [hsq]

variable [∀ C, Nonempty (Z C)]

/-- The family of all intra-cluster scaled Michon/Kozyrev wavelets across all clusters is
orthonormal in `Lp ℂ 2 (clusterExtensionMeasure m μ)`. -/
theorem orthonormal_patchWaveletLp (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    [∀ C, IsEquityMeasure (μ C)] (hm : ∀ C, 0 < m C) :
    Orthonormal ℂ
      (fun idx : Σ (C : VrCluster G w ε) (v : MichonVertex (Z C)), Fin (v.branching - 1) ↦
        patchWaveletLp m μ idx.1 idx.2.1 idx.2.2) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨C₁, v₁, j₁⟩ ⟨C₂, v₂, j₂⟩
  rw [L2.inner_def]
  have hae : (fun p : Σ C, Z C ↦
      ⟪(patchWaveletLp m μ C₁ v₁ j₁ : (Σ C, Z C) → ℂ) p,
        (patchWaveletLp m μ C₂ v₂ j₂ : (Σ C, Z C) → ℂ) p⟫_ℂ) =ᵐ[clusterExtensionMeasure m μ]
      fun p ↦ ⟪patchWaveletFun m μ C₁ v₁ j₁ p, patchWaveletFun m μ C₂ v₂ j₂ p⟫_ℂ := by
    filter_upwards [coeFn_patchWaveletLp m μ C₁ v₁ j₁, coeFn_patchWaveletLp m μ C₂ v₂ j₂]
      with p h₁ h₂
    rw [h₁, h₂]
  rw [integral_congr_ae hae]
  by_cases hC : C₁ = C₂
  · subst hC
    have hfun := funext (inner_patchWaveletFun_same m μ C₁ (hm C₁) v₁ v₂ j₁ j₂)
    have hint₀ : Integrable (fun x : Z C₁ ↦
        ⟪patchWaveletFun m μ C₁ v₁ j₁ ⟨C₁, x⟩, patchWaveletFun m μ C₁ v₂ j₂ ⟨C₁, x⟩⟫_ℂ) (μ C₁) := by
      rw [hfun]
      have hcont : Continuous (fun x : Z C₁ ↦
          ⟪(michonWaveletLC (μ C₁) v₁ j₁) x, (michonWaveletLC (μ C₁) v₂ j₂) x⟫_ℂ) :=
        (michonWaveletLC (μ C₁) v₁ j₁).continuous.inner (michonWaveletLC (μ C₁) v₂ j₂).continuous
      have hprod : Integrable (fun x : Z C₁ ↦
          ⟪michonWavelet (μ C₁) v₁ j₁ x, michonWavelet (μ C₁) v₂ j₂ x⟫_ℂ) (μ C₁) := by
        simpa only [coe_michonWaveletLC] using
          hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact hprod.const_mul _
    rw [integral_clusterExtensionMeasure_eq_single m μ (fun C ↦ (hm C).le) C₁ hint₀
        (fun C hne x ↦ by simp [hne]),
      hfun, integral_const_mul, Complex.real_smul, ← mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast (hm C₁).ne'), one_mul]
    have hlp : ∫ x, ⟪michonWavelet (μ C₁) v₁ j₁ x, michonWavelet (μ C₁) v₂ j₂ x⟫_ℂ ∂μ C₁ =
        ⟪michonWaveletSystem (μ C₁) (some ⟨v₁, j₁⟩),
          michonWaveletSystem (μ C₁) (some ⟨v₂, j₂⟩)⟫_ℂ := by
      rw [michonWaveletSystem_some, michonWaveletSystem_some, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_michonWaveletLp (μ C₁) v₁ j₁,
        coeFn_michonWaveletLp (μ C₁) v₂ j₂] with x h₁ h₂
      rw [h₁, h₂]
    rw [hlp, (orthonormal_iff_ite.mp (orthonormal_michonWavelet (μ C₁)))
      (some ⟨v₁, j₁⟩) (some ⟨v₂, j₂⟩)]
    have heq_iff : (some (⟨v₁, j₁⟩ : Σ v : MichonVertex (Z C₁), Fin (v.branching - 1)) =
        some ⟨v₂, j₂⟩) ↔
        ((⟨C₁, v₁, j₁⟩ : Σ (C : VrCluster G w ε) (v : MichonVertex (Z C)),
          Fin (v.branching - 1)) = ⟨C₁, v₂, j₂⟩) := by simp
    by_cases h12 : (⟨C₁, v₁, j₁⟩ : Σ (C : VrCluster G w ε) (v : MichonVertex (Z C)),
        Fin (v.branching - 1)) = ⟨C₁, v₂, j₂⟩
    · simp [heq_iff.mpr h12, h12]
    · simp [mt heq_iff.mp h12, h12]
  · have hzero : (fun p : Σ C, Z C ↦
        ⟪patchWaveletFun m μ C₁ v₁ j₁ p, patchWaveletFun m μ C₂ v₂ j₂ p⟫_ℂ) = fun _ ↦ 0 := by
      ext ⟨C, x⟩; by_cases h1 : C = C₁
      · subst h1; simp [hC]
      · simp [h1]
    have hne_idx : (⟨C₁, v₁, j₁⟩ : Σ (C : VrCluster G w ε) (v : MichonVertex (Z C)),
        Fin (v.branching - 1)) ≠ ⟨C₂, v₂, j₂⟩ := fun h ↦ hC (congrArg Sigma.fst h)
    rw [hzero, integral_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hne_idx]

/-- Every intra-cluster scaled wavelet is orthogonal to `patchClusterSubspace m μ`. -/
theorem patchWaveletLp_mem_orthogonal_patchClusterSubspace (m : VrCluster G w ε → ℝ)
    (μ : ∀ C, Measure (Z C)) [∀ C, IsEquityMeasure (μ C)] (hm : ∀ C, 0 ≤ m C)
    (C₀ : VrCluster G w ε) (v : MichonVertex (Z C₀)) (j : Fin (v.branching - 1)) :
    patchWaveletLp m μ C₀ v j ∈ (patchClusterSubspace m μ)ᗮ := by
  rw [Submodule.mem_orthogonal]
  rintro u ⟨g, rfl⟩
  rw [L2.inner_def]
  have hae : (fun p : Σ C, Z C ↦
      ⟪(patchClusterEmbed m μ g : (Σ C, Z C) → ℂ) p,
        (patchWaveletLp m μ C₀ v j : (Σ C, Z C) → ℂ) p⟫_ℂ) =ᵐ[clusterExtensionMeasure m μ]
      fun p ↦ ⟪g p.1, patchWaveletFun m μ C₀ v j p⟫_ℂ := by
    filter_upwards [coeFn_patchClusterEmbed m μ g, coeFn_patchWaveletLp m μ C₀ v j] with p h₁ h₂
    rw [h₁, h₂]
  have hfun₀ : (fun x : Z C₀ ↦ ⟪g C₀, patchWaveletFun m μ C₀ v j ⟨C₀, x⟩⟫_ℂ) =
      fun x ↦ (star (g C₀) * ((Real.sqrt (m C₀) : ℝ) : ℂ)⁻¹) * michonWavelet (μ C₀) v j x := by
    ext x; rw [patchWaveletFun_same]; simp; ring
  have hint₀ : Integrable (fun x : Z C₀ ↦ ⟪g C₀, patchWaveletFun m μ C₀ v j ⟨C₀, x⟩⟫_ℂ) (μ C₀) := by
    rw [hfun₀]
    simpa only [coe_michonWaveletLC] using
      ((michonWaveletLC (μ C₀) v j).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _
  rw [integral_congr_ae hae,
    integral_clusterExtensionMeasure_eq_single m μ hm C₀ hint₀ (fun C hne x ↦ by simp [hne]),
    hfun₀, integral_const_mul, integral_michonWavelet (μ C₀) v j, mul_zero, smul_zero]

end PatchWavelets

/-! ### Complete Hilbert basis gluing theorem -/

section HilbertBasisGluing

variable {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ} {ε : ℝ}
variable {Z : VrCluster G w ε → Type*} [Fintype (VrCluster G w ε)] [DecidableEq (VrCluster G w ε)]
variable [∀ C, MetricSpace (Z C)] [∀ C, IsUltrametricDist (Z C)]
variable [∀ C, Nonempty (Z C)] [∀ C, CompactSpace (Z C)] [∀ C, PerfectSpace (Z C)]
variable [∀ C, MeasurableSpace (Z C)] [∀ C, BorelSpace (Z C)]

/-- Gluing any orthonormal basis `e` of `patchClusterSubspace m μ` with the intra-cluster scaled
Michon/Kozyrev wavelets produces a complete `HilbertBasis` of
`Lp ℂ 2 (clusterExtensionMeasure m μ)`. -/
noncomputable def hilbertBasis_of_patchCluster_orthonormal (m : VrCluster G w ε → ℝ)
    (μ : ∀ C, Measure (Z C)) [∀ C, IsEquityMeasure (μ C)] (hm : ∀ C, 0 < m C) {ι : Type*}
    (e : ι → Lp ℂ 2 (clusterExtensionMeasure m μ)) (he_orth : Orthonormal ℂ e)
    (he_span : Submodule.span ℂ (Set.range e) = patchClusterSubspace m μ) :
    HilbertBasis
      (ι ⊕ Σ (C : VrCluster G w ε) (v : MichonVertex (Z C)), Fin (v.branching - 1)) ℂ
      (Lp ℂ 2 (clusterExtensionMeasure m μ)) := by
  classical
  let ψ : (Σ (C : VrCluster G w ε) (v : MichonVertex (Z C)), Fin (v.branching - 1)) →
      Lp ℂ 2 (clusterExtensionMeasure m μ) :=
    fun idx ↦ patchWaveletLp m μ idx.1 idx.2.1 idx.2.2
  have hψ_orth : Orthonormal ℂ ψ := orthonormal_patchWaveletLp m μ hm
  have hcomb_orth : Orthonormal ℂ (Sum.elim e ψ) := by
    rw [orthonormal_iff_ite]
    rintro (i₁ | idx₁) (i₂ | idx₂)
    · simp only [Sum.elim_inl, Sum.inl.injEq]; convert (orthonormal_iff_ite.mp he_orth) i₁ i₂
    · simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact (Submodule.mem_orthogonal _ _).mp
        (patchWaveletLp_mem_orthogonal_patchClusterSubspace m μ (fun C ↦ (hm C).le)
          idx₂.1 idx₂.2.1 idx₂.2.2) (e i₁) (he_span ▸ Submodule.subset_span ⟨i₁, rfl⟩)
    · simp only [Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      have h0 := (Submodule.mem_orthogonal _ _).mp
        (patchWaveletLp_mem_orthogonal_patchClusterSubspace m μ (fun C ↦ (hm C).le)
          idx₁.1 idx₁.2.1 idx₁.2.2) (e i₂) (he_span ▸ Submodule.subset_span ⟨i₂, rfl⟩)
      rw [← inner_conj_symm, h0, map_zero]
    · simp only [Sum.elim_inr, Sum.inr.injEq]; convert (orthonormal_iff_ite.mp hψ_orth) idx₁ idx₂
  have hbot : (Submodule.span ℂ (Set.range (Sum.elim e ψ)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have hf_clust : ∀ g : VrCluster G w ε → ℂ, ⟪patchClusterEmbed m μ g, f⟫_ℂ = 0 := fun g ↦ by
      have hsub : Set.range e ⊆ Set.range (Sum.elim e ψ) := by
        rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩
      exact (Submodule.mem_orthogonal _ _).mp hf _
        (Submodule.span_mono hsub (by rw [he_span]; exact ⟨g, rfl⟩))
    have hf_wav : ∀ (C : VrCluster G w ε) (v : MichonVertex (Z C)) (j : Fin (v.branching - 1)),
        ⟪patchWaveletLp m μ C v j, f⟫_ℂ = 0 := fun C v j ↦
      (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨Sum.inr ⟨C, v, j⟩, rfl⟩)
    have hf_memLp : ∀ C : VrCluster G w ε, MemLp (fun x : Z C ↦ (f : (Σ C, Z C) → ℂ) ⟨C, x⟩)
        2 (μ C) := (memLp_clusterExtensionMeasure_iff m μ hm).mp (Lp.memLp f)
    have hzero_patch : ∀ C : VrCluster G w ε,
        ∀ᵐ x ∂μ C, (f : (Σ C, Z C) → ℂ) ⟨C, x⟩ = 0 := fun C ↦ by
      let fC : Lp ℂ 2 (μ C) := (hf_memLp C).toLp (fun x ↦ (f : (Σ C, Z C) → ℂ) ⟨C, x⟩)
      have hfC_coe : (fC : Z C → ℂ) =ᵐ[μ C] fun x ↦ (f : (Σ C, Z C) → ℂ) ⟨C, x⟩ :=
        (hf_memLp C).coeFn_toLp
      have hfC_eq_zero : fC = 0 := by
        apply (michonWaveletHilbertBasis (μ C)).repr.injective
        rw [map_zero]; ext idx
        rw [HilbertBasis.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply]
        rcases idx with _ | ⟨v, j⟩
        · rw [coe_michonWaveletHilbertBasis, michonWaveletSystem_none]
          let gC : VrCluster G w ε → ℂ := Pi.single C (1 : ℂ)
          have h0 := hf_clust gC
          rw [L2.inner_def] at h0
          have hae : (fun p : Σ C', Z C' ↦
              ⟪(patchClusterEmbed m μ gC : (Σ C', Z C') → ℂ) p,
                (f : (Σ C', Z C') → ℂ) p⟫_ℂ) =ᵐ[clusterExtensionMeasure m μ]
              fun p ↦ ⟪gC p.1, (f : (Σ C', Z C') → ℂ) p⟫_ℂ := by
            filter_upwards [coeFn_patchClusterEmbed m μ gC] with p hp; rw [hp]
          have hint₀ : Integrable (fun x : Z C ↦
              ⟪gC C, (f : (Σ C', Z C') → ℂ) ⟨C, x⟩⟫_ℂ) (μ C) := by
            simpa [gC, Pi.single_eq_same] using (hf_memLp C).integrable one_le_two
          rw [integral_congr_ae hae, integral_clusterExtensionMeasure_eq_single m μ
              (fun C' ↦ (hm C').le) C hint₀
              (fun C' hne x ↦ by simp [gC, Pi.single_eq_of_ne hne])] at h0
          simp only [gC, Pi.single_eq_same, Complex.real_smul] at h0
          have hint0 : ∫ x, ⟪(1 : ℂ), (f : (Σ C', Z C') → ℂ) ⟨C, x⟩⟫_ℂ ∂μ C = 0 :=
            (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast (hm C).ne')
          rw [L2.inner_def]
          have haeC : (fun x : Z C ↦ ⟪(Lp.const 2 (μ C) (1 : ℂ) : Z C → ℂ) x,
              (fC : Z C → ℂ) x⟫_ℂ) =ᵐ[μ C]
              fun x ↦ ⟪(1 : ℂ), (f : (Σ C', Z C') → ℂ) ⟨C, x⟩⟫_ℂ := by
            filter_upwards [Lp.coeFn_const 2 (μ C) (1 : ℂ), hfC_coe] with x h1 h2
            rw [h1, h2]; rfl
          rw [integral_congr_ae haeC, hint0]
        · rw [coe_michonWaveletHilbertBasis, michonWaveletSystem_some]
          have h0 := hf_wav C v j
          rw [L2.inner_def] at h0
          have hae : (fun p : Σ C', Z C' ↦
              ⟪(patchWaveletLp m μ C v j : (Σ C', Z C') → ℂ) p,
                (f : (Σ C', Z C') → ℂ) p⟫_ℂ) =ᵐ[clusterExtensionMeasure m μ]
              fun p ↦ ⟪patchWaveletFun m μ C v j p, (f : (Σ C', Z C') → ℂ) p⟫_ℂ := by
            filter_upwards [coeFn_patchWaveletLp m μ C v j] with p hp; rw [hp]
          have haeC : (fun x : Z C ↦ ⟪patchWaveletFun m μ C v j ⟨C, x⟩,
              (f : (Σ C', Z C') → ℂ) ⟨C, x⟩⟫_ℂ) =ᵐ[μ C]
              fun x ↦ ((Real.sqrt (m C) : ℝ) : ℂ)⁻¹ *
                ⟪(michonWaveletLp (μ C) v j : Z C → ℂ) x, (fC : Z C → ℂ) x⟫_ℂ := by
            filter_upwards [coeFn_michonWaveletLp (μ C) v j, hfC_coe] with x h1 h2
            rw [patchWaveletFun_same, h1, h2]
            change (f ⟨C, x⟩) * starRingEnd ℂ
                (((Real.sqrt (m C) : ℝ) : ℂ)⁻¹ * michonWavelet (μ C) v j x) =
              ((Real.sqrt (m C) : ℝ) : ℂ)⁻¹ *
                (f ⟨C, x⟩ * starRingEnd ℂ (michonWavelet (μ C) v j x))
            simp only [map_mul, map_inv₀, Complex.conj_ofReal]; ring
          have hint₀ : Integrable (fun x : Z C ↦
              ⟪patchWaveletFun m μ C v j ⟨C, x⟩, (f : (Σ C', Z C') → ℂ) ⟨C, x⟩⟫_ℂ) (μ C) :=
            ((L2.integrable_inner (michonWaveletLp (μ C) v j) fC).const_mul _).congr haeC.symm
          rw [integral_congr_ae hae, integral_clusterExtensionMeasure_eq_single m μ
              (fun C' ↦ (hm C').le) C hint₀ (fun C' hne x ↦ by simp [hne]),
            integral_congr_ae haeC, integral_const_mul, Complex.real_smul, ← mul_assoc] at h0
          rw [L2.inner_def]
          exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by exact_mod_cast (hm C).ne')
            (inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (hm C)).ne')))
      filter_upwards [hfC_coe, Lp.coeFn_zero ℂ 2 (μ C)] with x hx h0
      rw [← hx, hfC_eq_zero, h0]; rfl
    apply Lp.ext
    filter_upwards [(ae_clusterExtensionMeasure_iff m μ hm
        (P := fun p ↦ (f : (Σ C, Z C) → ℂ) p = 0)).mpr hzero_patch,
      Lp.coeFn_zero ℂ 2 (clusterExtensionMeasure m μ)] with p hp h0
    rw [hp, h0]; rfl
  exact HilbertBasis.mkOfOrthogonalEqBot hcomb_orth hbot

/-- Left-summand evaluation of `hilbertBasis_of_patchCluster_orthonormal`. -/
@[simp]
theorem hilbertBasis_of_patchCluster_orthonormal_inl (m : VrCluster G w ε → ℝ)
    (μ : ∀ C, Measure (Z C)) [∀ C, IsEquityMeasure (μ C)] (hm : ∀ C, 0 < m C) {ι : Type*}
    (e : ι → Lp ℂ 2 (clusterExtensionMeasure m μ)) (he_orth : Orthonormal ℂ e)
    (he_span : Submodule.span ℂ (Set.range e) = patchClusterSubspace m μ) (i : ι) :
    hilbertBasis_of_patchCluster_orthonormal m μ hm e he_orth he_span (Sum.inl i) = e i := by
  simp [hilbertBasis_of_patchCluster_orthonormal]

/-- Right-summand evaluation of `hilbertBasis_of_patchCluster_orthonormal`. -/
@[simp]
theorem hilbertBasis_of_patchCluster_orthonormal_inr (m : VrCluster G w ε → ℝ)
    (μ : ∀ C, Measure (Z C)) [∀ C, IsEquityMeasure (μ C)] (hm : ∀ C, 0 < m C) {ι : Type*}
    (e : ι → Lp ℂ 2 (clusterExtensionMeasure m μ)) (he_orth : Orthonormal ℂ e)
    (he_span : Submodule.span ℂ (Set.range e) = patchClusterSubspace m μ)
    (C : VrCluster G w ε) (v : MichonVertex (Z C)) (j : Fin (v.branching - 1)) :
    hilbertBasis_of_patchCluster_orthonormal m μ hm e he_orth he_span (Sum.inr ⟨C, v, j⟩) =
      patchWaveletLp m μ C v j := by
  simp [hilbertBasis_of_patchCluster_orthonormal]

end HilbertBasisGluing

/-! ### Unified operator action on cluster-constant functions and patch wavelets -/

section OperatorAction

variable {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ} {ε : ℝ}
variable {Z : VrCluster G w ε → Type*} [Fintype (VrCluster G w ε)] [DecidableEq (VrCluster G w ε)]

/-- Action of `locallyUltrametricOp` on any cluster-constant function `f ⟨C, _⟩ = g C`. -/
theorem locallyUltrametricOp_clusterConst_eq [∀ C, Dist (Z C)] [∀ C, MeasurableSpace (Z C)]
    (dClust : VrCluster G w ε → VrCluster G w ε → ℝ) (α : ℝ)
    (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C)) [∀ C, IsProbabilityMeasure (μ C)]
    (hm : ∀ C, 0 ≤ m C) {f : (Σ C, Z C) → ℂ} {g : VrCluster G w ε → ℂ}
    (hf : ∀ C x, f ⟨C, x⟩ = g C) (C : VrCluster G w ε) (x : Z C) :
    locallyUltrametricOp dClust α (clusterExtensionMeasure m μ) f ⟨C, x⟩ =
      ∑ C' ∈ Finset.univ.erase C,
        ((m C' * (dClust C C') ^ (-α) : ℝ) : ℂ) * (g C - g C') := by
  have hfun_ne : ∀ {C' : VrCluster G w ε}, C ≠ C' → (fun y : Z C' ↦
      distPowerKernel (locallyUltrametricExtensionDist dClust) α ⟨C, x⟩ ⟨C', y⟩ •
        (f ⟨C, x⟩ - f ⟨C', y⟩)) = fun _ ↦ ((dClust C C') ^ (-α) : ℝ) • (g C - g C') :=
    fun {C'} hneC ↦ funext fun y ↦ by
      have hne : (⟨C, x⟩ : Σ C'', Z C'') ≠ ⟨C', y⟩ := fun heq ↦ hneC (congrArg Sigma.fst heq)
      rw [distPowerKernel_of_ne _ α hne, locallyUltrametricExtensionDist_ne dClust hneC,
        hf C x, hf C' y]
  have hint : ∀ C' : VrCluster G w ε, Integrable (fun y : Z C' ↦
      distPowerKernel (locallyUltrametricExtensionDist dClust) α ⟨C, x⟩ ⟨C', y⟩ •
        (f ⟨C, x⟩ - f ⟨C', y⟩)) (μ C') := fun C' ↦ by
    by_cases h : C = C'
    · subst h; simp [hf]
    · rw [hfun_ne h]; exact integrable_const _
  rw [locallyUltrametricOp_def, integral_clusterExtensionMeasure m μ hm hint,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ C)]
  have hdiag : m C • ∫ y : Z C,
      distPowerKernel (locallyUltrametricExtensionDist dClust) α ⟨C, x⟩ ⟨C, y⟩ •
        (f ⟨C, x⟩ - f ⟨C, y⟩) ∂μ C = 0 := by simp [hf]
  rw [hdiag, zero_add]
  refine Finset.sum_congr rfl fun C' hC' ↦ ?_
  rw [hfun_ne (Finset.ne_of_mem_erase hC').symm, integral_const, probReal_univ, one_smul,
    Complex.real_smul, Complex.real_smul]
  push_cast; ring

private lemma continuousOn_dist_rpow_compl {X : Type*} [MetricSpace X]
    (u : MichonVertex X) {x : X} (hx : x ∈ u.disc) (α : ℝ) :
    ContinuousOn (fun y : X ↦ (dist x y) ^ (-α)) u.discᶜ := by
  intro y hy
  have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
  exact ((continuous_const.dist continuous_id).continuousAt.rpow continuousAt_const
    (Or.inl (dist_pos.mpr hxy).ne')).continuousWithinAt

private lemma integrableOn_dist_rpow_compl {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (u : MichonVertex X) {x : X} (hx : x ∈ u.disc) (α : ℝ) :
    IntegrableOn (fun y : X ↦ (dist x y) ^ (-α)) u.discᶜ μ :=
  (continuousOn_dist_rpow_compl u hx α).integrableOn_compact
    u.isClopen_disc.isOpen.isClosed_compl.isCompact

private lemma integrable_intra_patch_wavelet_integrand {X : Type*} [MetricSpace X]
    [IsUltrametricDist X] [Nonempty X] [CompactSpace X] [PerfectSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (α : ℝ) (v : MichonVertex X) (j : Fin (v.branching - 1)) (x : X) :
    Integrable (fun y : X ↦
      distPowerKernel (dist : X → X → ℝ) α x y •
        (michonWavelet μ v j x - michonWavelet μ v j y)) μ := by
  obtain ⟨A, hA, hfA⟩ := MichonVertex.IsFiniteCut.exists_of_locallyConstant (michonWaveletLC μ v j)
  obtain ⟨u, huA, hxu⟩ := Set.mem_iUnion₂.mp (by rw [hA.2]; trivial : x ∈ _)
  rw [← integrableOn_univ, ← Set.union_compl_self u.disc]
  refine IntegrableOn.union ?_ ?_
  · have hcongr : Set.EqOn (fun y : X ↦ distPowerKernel (dist : X → X → ℝ) α x y •
        (michonWavelet μ v j x - michonWavelet μ v j y)) (fun _ ↦ 0) u.disc := fun y hyu ↦ by
      dsimp only
      have heq := hfA u huA x hxu y hyu
      simp only [coe_michonWaveletLC] at heq
      rw [heq, sub_self, smul_zero]
    exact (integrableOn_zero (μ := μ) (s := u.disc)).congr_fun hcongr.symm
      u.isClopen_disc.isOpen.measurableSet
  · have hcongr : Set.EqOn (fun y : X ↦ distPowerKernel (dist : X → X → ℝ) α x y •
        (michonWavelet μ v j x - michonWavelet μ v j y))
        (fun y : X ↦ ((dist x y) ^ (-α) : ℝ) •
          ((michonWaveletLC μ v j) x - (michonWaveletLC μ v j) y)) u.discᶜ := fun y hyu ↦ by
      dsimp only
      have hxy : x ≠ y := fun h ↦ hyu (h ▸ hxu)
      rw [distPowerKernel_of_ne _ α hxy, coe_michonWaveletLC]
    have hcont : ContinuousOn (fun y : X ↦ ((dist x y) ^ (-α) : ℝ) •
        ((michonWaveletLC μ v j) x - (michonWaveletLC μ v j) y)) u.discᶜ :=
      (continuousOn_dist_rpow_compl u hxu α).smul
        (continuous_const.sub (michonWaveletLC μ v j).continuous).continuousOn
    exact (hcont.integrableOn_compact u.isClopen_disc.isOpen.isClosed_compl.isCompact).congr_fun
      hcongr.symm u.isClopen_disc.isClosed.isOpen_compl.measurableSet

variable [∀ C, MetricSpace (Z C)] [∀ C, IsUltrametricDist (Z C)]
variable [∀ C, Nonempty (Z C)] [∀ C, CompactSpace (Z C)] [∀ C, PerfectSpace (Z C)]
variable [∀ C, MeasurableSpace (Z C)] [∀ C, BorelSpace (Z C)]

omit [Fintype (VrCluster G w ε)] in
/-- Every intra-cluster scaled Michon/Kozyrev wavelet `patchWaveletFun m μ C₀ v j` is an
eigenfunction of the unified operator `locallyUltrametricOp dClust α ν` with explicit
eigenvalue `(∫ y in Bᶜ, (d ⟨C₀, x₀⟩ y) ^ (-α) ∂ν) + ν.real B * v.diam ^ (-α)`. -/
theorem locallyUltrametricOp_patchWavelet_eq [Finite (VrCluster G w ε)]
    (dClust : VrCluster G w ε → VrCluster G w ε → ℝ)
    (α : ℝ) (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C)) [∀ C, IsEquityMeasure (μ C)]
    (hm : ∀ C, 0 < m C) (C₀ : VrCluster G w ε) (v : MichonVertex (Z C₀))
    (j : Fin (v.branching - 1)) (p : Σ C : VrCluster G w ε, Z C) :
    let ν := clusterExtensionMeasure m μ
    let B : Set (Σ C, Z C) := Sigma.mk C₀ '' v.disc
    let x₀ : Z C₀ := Classical.choose v.disc_nonempty
    locallyUltrametricOp dClust α ν (patchWaveletFun m μ C₀ v j) p =
      (((∫ y in Bᶜ, (locallyUltrametricExtensionDist dClust ⟨C₀, x₀⟩ y) ^ (-α) ∂ν) +
          ν.real B * v.diam ^ (-α) : ℝ) : ℂ) * patchWaveletFun m μ C₀ v j p := by
  let _ := Fintype.ofFinite (VrCluster G w ε)
  dsimp only
  set ν := clusterExtensionMeasure m μ
  set B : Set (Σ C, Z C) := Sigma.mk C₀ '' v.disc
  set x₀ : Z C₀ := Classical.choose v.disc_nonempty
  have hx₀ : x₀ ∈ v.disc := Classical.choose_spec v.disc_nonempty
  rcases p with ⟨C₁, x⟩
  by_cases hC : C₁ = C₀
  · rcases hC.symm with rfl
    have hfun_ne : ∀ {C' : VrCluster G w ε}, C₀ ≠ C' → (fun y : Z C' ↦
        distPowerKernel (locallyUltrametricExtensionDist dClust) α ⟨C₀, x⟩ ⟨C', y⟩ •
          (patchWaveletFun m μ C₀ v j ⟨C₀, x⟩ - patchWaveletFun m μ C₀ v j ⟨C', y⟩)) =
        fun _ ↦ ((dClust C₀ C') ^ (-α) : ℝ) • patchWaveletFun m μ C₀ v j ⟨C₀, x⟩ :=
      fun {C'} hneC ↦ funext fun y ↦ by
        have hne : (⟨C₀, x⟩ : Σ C, Z C) ≠ ⟨C', y⟩ := fun heq ↦ hneC (congrArg Sigma.fst heq)
        rw [distPowerKernel_of_ne _ α hne, locallyUltrametricExtensionDist_ne dClust hneC,
          patchWaveletFun_ne m μ hneC.symm v j y, sub_zero]
    have hint : ∀ C' : VrCluster G w ε, Integrable (fun y : Z C' ↦
        distPowerKernel (locallyUltrametricExtensionDist dClust) α ⟨C₀, x⟩ ⟨C', y⟩ •
          (patchWaveletFun m μ C₀ v j ⟨C₀, x⟩ - patchWaveletFun m μ C₀ v j ⟨C', y⟩)) (μ C') :=
      fun C' ↦ by
        by_cases h : C' = C₀
        · rcases h.symm with rfl
          have hfun : (fun y : Z C₀ ↦
              distPowerKernel (locallyUltrametricExtensionDist dClust) α ⟨C₀, x⟩ ⟨C₀, y⟩ •
                (patchWaveletFun m μ C₀ v j ⟨C₀, x⟩ - patchWaveletFun m μ C₀ v j ⟨C₀, y⟩)) =
              fun y ↦ ((Real.sqrt (m C₀) : ℝ) : ℂ)⁻¹ *
                (distPowerKernel (dist : Z C₀ → Z C₀ → ℝ) α x y •
                  (michonWavelet (μ C₀) v j x - michonWavelet (μ C₀) v j y)) := by
            ext y; rw [patchWaveletFun_same, patchWaveletFun_same]
            by_cases hxy : x = y
            · subst hxy; simp
            · have hne : (⟨C₀, x⟩ : Σ C, Z C) ≠ ⟨C₀, y⟩ := fun heq ↦
                hxy (eq_of_heq (Sigma.mk.inj heq).2)
              rw [distPowerKernel_of_ne _ α hne, distPowerKernel_of_ne _ α hxy,
                locallyUltrametricExtensionDist_same]; simp only [Complex.real_smul]; ring
          rw [hfun]; exact (integrable_intra_patch_wavelet_integrand (μ C₀) α v j x).const_mul _
        · rw [hfun_ne (Ne.symm h)]; exact integrable_const _
    rw [locallyUltrametricOp_def, integral_clusterExtensionMeasure m μ (fun C ↦ (hm C).le) hint,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ C₀)]
    let J : MichonVertex (Z C₀) → ℂ := fun u ↦ ((u.diam ^ (-α) : ℝ) : ℂ)
    have hdiag : m C₀ • ∫ y : Z C₀,
        distPowerKernel (locallyUltrametricExtensionDist dClust) α ⟨C₀, x⟩ ⟨C₀, y⟩ •
          (patchWaveletFun m μ C₀ v j ⟨C₀, x⟩ - patchWaveletFun m μ C₀ v j ⟨C₀, y⟩) ∂μ C₀ =
        ((m C₀ : ℂ) * michonJoinEigenvalue (μ C₀) J v) * patchWaveletFun m μ C₀ v j ⟨C₀, x⟩ := by
      have hfun : (fun y : Z C₀ ↦
          distPowerKernel (locallyUltrametricExtensionDist dClust) α ⟨C₀, x⟩ ⟨C₀, y⟩ •
            (patchWaveletFun m μ C₀ v j ⟨C₀, x⟩ - patchWaveletFun m μ C₀ v j ⟨C₀, y⟩)) =
          fun y ↦ ((Real.sqrt (m C₀) : ℝ) : ℂ)⁻¹ *
            ((@dite _ (x = y) (Classical.propDecidable _)
              (fun _ ↦ (0 : ℂ)) (fun h ↦ J (MichonVertex.join x y h))) *
              ((michonWaveletLC (μ C₀) v j) x - (michonWaveletLC (μ C₀) v j) y)) := by
        ext y; rw [patchWaveletFun_same, patchWaveletFun_same, coe_michonWaveletLC]
        by_cases hxy : x = y
        · subst hxy; simp
        · have hne : (⟨C₀, x⟩ : Σ C, Z C) ≠ ⟨C₀, y⟩ := fun heq ↦
            hxy (eq_of_heq (Sigma.mk.inj heq).2)
          rw [distPowerKernel_of_ne _ α hne, locallyUltrametricExtensionDist_same,
            dite_eq_right hxy]
          simp only [J, MichonVertex.join_diam x y hxy, Complex.real_smul]; ring
      rw [hfun, integral_const_mul, ← michonJoinIntegralOp_apply (μ C₀) J
        (michonWaveletLC (μ C₀) v j) x, michonJoinIntegralOp_wavelet (μ C₀) J v j]
      simp only [LocallyConstant.coe_smul, Pi.smul_apply, smul_eq_mul, coe_michonWaveletLC,
        Complex.real_smul, patchWaveletFun_same]; ring
    have hoff : ∑ C' ∈ Finset.univ.erase C₀, m C' • ∫ y : Z C',
        distPowerKernel (locallyUltrametricExtensionDist dClust) α ⟨C₀, x⟩ ⟨C', y⟩ •
          (patchWaveletFun m μ C₀ v j ⟨C₀, x⟩ - patchWaveletFun m μ C₀ v j ⟨C', y⟩) ∂μ C' =
        (∑ C' ∈ Finset.univ.erase C₀, ((m C' * (dClust C₀ C') ^ (-α) : ℝ) : ℂ)) *
          patchWaveletFun m μ C₀ v j ⟨C₀, x⟩ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun C' hC' ↦ ?_
      rw [hfun_ne (Finset.ne_of_mem_erase hC').symm, integral_const, probReal_univ, one_smul,
        Complex.real_smul, Complex.real_smul]; push_cast; ring
    have hB_meas : MeasurableSet B :=
      (measurableEmbedding_sigmaMk C₀).measurableSet_image.mpr v.isClopen_disc.isOpen.measurableSet
    have hpre_same : Sigma.mk C₀ ⁻¹' Bᶜ = v.discᶜ := by
      ext y; simp [B, Set.preimage_image_eq _ sigma_mk_injective]
    have hpre_ne : ∀ C' : VrCluster G w ε, C' ≠ C₀ → Sigma.mk C' ⁻¹' Bᶜ = Set.univ :=
      fun C' hne ↦ by rw [Set.preimage_compl, preimage_sigmaMk_image_ne hne v.disc, Set.compl_empty]
    have hint_ext : ∀ C' : VrCluster G w ε,
        IntegrableOn (fun y : Z C' ↦
          (locallyUltrametricExtensionDist dClust ⟨C₀, x₀⟩ ⟨C', y⟩) ^ (-α))
          (Sigma.mk C' ⁻¹' Bᶜ) (μ C') := fun C' ↦ by
      by_cases h : C' = C₀
      · rcases h.symm with rfl; rw [hpre_same]
        simpa only [locallyUltrametricExtensionDist_same] using
          integrableOn_dist_rpow_compl (μ C₀) v hx₀ α
      · rw [hpre_ne C' h]
        simpa only [locallyUltrametricExtensionDist_ne dClust (Ne.symm h)] using
          (integrableOn_const (μ := μ C') (s := Set.univ) (C := (dClust C₀ C') ^ (-α)))
    have hext : ∫ y in Bᶜ, (locallyUltrametricExtensionDist dClust ⟨C₀, x₀⟩ y) ^ (-α) ∂ν =
        m C₀ * (∫ y in v.discᶜ, (dist x₀ y) ^ (-α) ∂μ C₀) +
          ∑ C' ∈ Finset.univ.erase C₀, m C' * (dClust C₀ C') ^ (-α) := by
      rw [setIntegral_clusterExtensionMeasure m μ (fun C ↦ (hm C).le) hB_meas.compl hint_ext,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ C₀)]
      congr 1
      · rw [hpre_same, smul_eq_mul]; simp only [locallyUltrametricExtensionDist_same]
      · refine Finset.sum_congr rfl fun C' hC' ↦ ?_
        have hneC : C₀ ≠ C' := (Finset.ne_of_mem_erase hC').symm
        rw [hpre_ne C' hneC.symm, Measure.restrict_univ, smul_eq_mul]
        simp only [locallyUltrametricExtensionDist_ne dClust hneC, integral_const, probReal_univ,
          smul_eq_mul, one_mul]
    have hjoin_eig : michonJoinEigenvalue (μ C₀) J v =
        (((μ C₀).real v.disc * v.diam ^ (-α) +
          ∫ y in v.discᶜ, (dist x₀ y) ^ (-α) ∂μ C₀ : ℝ) : ℂ) := by
      rw [michonJoinEigenvalue_def]
      have hcongr : Set.EqOn
          (fun y : Z C₀ ↦ @dite _ (Classical.choose v.disc_nonempty = y)
            (Classical.propDecidable _) (fun _ ↦ (0 : ℂ))
            (fun h ↦ J (MichonVertex.join (Classical.choose v.disc_nonempty) y h)))
          (fun y : Z C₀ ↦ (((dist x₀ y) ^ (-α) : ℝ) : ℂ)) v.discᶜ := fun y hy ↦ by
        have hne : x₀ ≠ y := fun h ↦ hy (h ▸ hx₀)
        change @dite _ (x₀ = y) (Classical.propDecidable _) (fun _ ↦ (0 : ℂ))
          (fun h ↦ J (MichonVertex.join x₀ y h)) = _
        rw [dite_eq_right hne]; simp only [J, MichonVertex.join_diam x₀ y hne]
      have hofReal : ∫ y in v.discᶜ, (((dist x₀ y) ^ (-α) : ℝ) : ℂ) ∂μ C₀ =
          ((∫ y in v.discᶜ, (dist x₀ y) ^ (-α) ∂μ C₀ : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm (integrableOn_dist_rpow_compl (μ C₀) v hx₀ α)
      rw [setIntegral_congr_fun v.isClopen_disc.isClosed.isOpen_compl.measurableSet hcongr,
        hofReal]
      simp only [J]; push_cast; ring
    have hνB : ν.real B = m C₀ * (μ C₀).real v.disc :=
      clusterExtensionMeasure_real_image_sigmaMk m μ C₀ (hm C₀).le
        v.isClopen_disc.isOpen.measurableSet
    rw [hdiag, hoff, ← add_mul, hjoin_eig, hext, hνB]; congr 1; push_cast; ring
  · rw [patchWaveletFun_ne m μ hC v j x, mul_zero, locallyUltrametricOp_def]
    have hfun_C₀ : (fun y : Z C₀ ↦
        distPowerKernel (locallyUltrametricExtensionDist dClust) α ⟨C₁, x⟩ ⟨C₀, y⟩ •
          (patchWaveletFun m μ C₀ v j ⟨C₁, x⟩ - patchWaveletFun m μ C₀ v j ⟨C₀, y⟩)) =
        fun y ↦ (-(((dClust C₁ C₀) ^ (-α) : ℝ) : ℂ) * ((Real.sqrt (m C₀) : ℝ) : ℂ)⁻¹) *
          michonWavelet (μ C₀) v j y := by
      ext y
      have hne : (⟨C₁, x⟩ : Σ C, Z C) ≠ ⟨C₀, y⟩ := fun heq ↦ hC (congrArg Sigma.fst heq)
      rw [distPowerKernel_of_ne _ α hne, locallyUltrametricExtensionDist_ne dClust hC,
        patchWaveletFun_ne m μ hC v j x, patchWaveletFun_same, zero_sub, Complex.real_smul]; ring
    have hint₀ : Integrable (fun y : Z C₀ ↦
        distPowerKernel (locallyUltrametricExtensionDist dClust) α ⟨C₁, x⟩ ⟨C₀, y⟩ •
          (patchWaveletFun m μ C₀ v j ⟨C₁, x⟩ - patchWaveletFun m μ C₀ v j ⟨C₀, y⟩)) (μ C₀) := by
      rw [hfun_C₀]
      simpa only [coe_michonWaveletLC] using
        ((michonWaveletLC (μ C₀) v j).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).const_mul _
    rw [integral_clusterExtensionMeasure_eq_single m μ (fun C ↦ (hm C).le) C₀ hint₀
        (fun C' hne y ↦ by rw [patchWaveletFun_ne m μ hC v j x, patchWaveletFun_ne m μ hne v j y,
          sub_self, smul_zero]),
      hfun_C₀, integral_const_mul, integral_michonWavelet (μ C₀) v j, mul_zero, smul_zero]

omit [Fintype (VrCluster G w ε)] in
/-- Under the equity-radius compatibility condition `v.diam = m C₀ * (μ C₀).real v.disc`, the
intra-disc eigenvalue contribution `ν.real B * v.diam ^ (-α)` simplifies to `(ν.real B) ^ (1 - α)`.
-/
theorem locallyUltrametricOp_patchWavelet_eq_of_equity [Finite (VrCluster G w ε)]
    (dClust : VrCluster G w ε → VrCluster G w ε → ℝ) (α : ℝ)
    (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C)) [∀ C, IsEquityMeasure (μ C)]
    (hm : ∀ C, 0 < m C) (C₀ : VrCluster G w ε) (v : MichonVertex (Z C₀))
    (hcompat : v.diam = m C₀ * (μ C₀).real v.disc)
    (j : Fin (v.branching - 1)) (p : Σ C : VrCluster G w ε, Z C) :
    let ν := clusterExtensionMeasure m μ
    let B : Set (Σ C, Z C) := Sigma.mk C₀ '' v.disc
    let x₀ : Z C₀ := Classical.choose v.disc_nonempty
    locallyUltrametricOp dClust α ν (patchWaveletFun m μ C₀ v j) p =
      (((∫ y in Bᶜ, (locallyUltrametricExtensionDist dClust ⟨C₀, x₀⟩ y) ^ (-α) ∂ν) +
          (ν.real B) ^ (1 - α) : ℝ) : ℂ) * patchWaveletFun m μ C₀ v j p := by
  dsimp only
  rw [locallyUltrametricOp_patchWavelet_eq dClust α m μ hm C₀ v j p]
  have hνB : (clusterExtensionMeasure m μ).real (Sigma.mk C₀ '' v.disc) =
      m C₀ * (μ C₀).real v.disc :=
    clusterExtensionMeasure_real_image_sigmaMk m μ C₀ (hm C₀).le
      v.isClopen_disc.isOpen.measurableSet
  have hpos : 0 < (clusterExtensionMeasure m μ).real (Sigma.mk C₀ '' v.disc) := by
    rw [hνB]; exact mul_pos (hm C₀) (IsEquityMeasure.measure_disc_pos v)
  rw [show (clusterExtensionMeasure m μ).real (Sigma.mk C₀ '' v.disc) * v.diam ^ (-α) =
      ((clusterExtensionMeasure m μ).real (Sigma.mk C₀ '' v.disc)) ^ (1 - α) by
    rw [hcompat, ← hνB, sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_one]]

end OperatorAction

end Papers.arxiv_2412_20591
