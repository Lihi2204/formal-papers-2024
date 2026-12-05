module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meshal Abuqrais, Davide Pigoli, "A
   Riemannian covariance for manifold-valued data", arXiv:2410.06164v1 (arXiv:2410.06164),
   https://arxiv.org/abs/2410.06164. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06164.Consistency
public import Papers.arxiv_2410_06164.Properties
public import TauCeti.MeasureTheory.Measure.FrechetMean.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import TauCeti.MeasureTheory.Measure.FrechetMean.Empirical
import TauCeti.MeasureTheory.Measure.FrechetMean.Stability
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Empirical
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Strong Consistency under Volume Densities and Pooled Sample Fréchet Means

This module formalizes the volume-density specializations of Corollary 4.4 and Proposition 4.5
from Section 4 (lines 592–614, together with Section 3.3, lines 432–440) of Meshal Abuqrais and
Davide Pigoli, *"A Riemannian covariance for manifold-valued data"* (`arXiv:2410.06164v1`), under
standard Lean axioms:

* **Section 1 (Corollary 4.4 under `HasRiemannianDensity`)**: discharges strict positivity of
  population self-covariances in positive dimension `0 < Module.finrank ℝ E`.
* **Section 2 (Empirical Fréchet mean and base-shift consistency)**: establishes almost-sure
  convergence of empirical quadratic Fréchet barycenters, paired marginal barycenters, and
  empirical quadratic Fréchet total variance, shared with `MidpointSampleMeans` and
  `WeightedSampleMeans`.
* **Section 3 (Proposition 4.5 — pooled sample Fréchet mean)**: when `X` and `Y` share a unique
  quadratic Fréchet barycenter `μ`, any pooled empirical barycenter `μHat n` of
  `pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ Y k a) n` (averaging over `Finset.range (n + 1)`)
  converges a.s. to `μ`, and estimators at sample size `n + 1` and `μHat n a` are strongly
  consistent (including $\mathrm{Rcov}_\mu(X, Y) = E[\langle \log_\mu X, \log_\mu Y \rangle]$).

## Source correspondence

From `Riemannian_covariance.tex` (`arXiv:2410.06164v1`):
Corollary 4.4 (lines 592–599; §2.2, lines 255–257; §3, line 310) and Proposition 4.5 (lines
602–614; §3.3, lines 436–440).

## Formalization notes

See `Papers/arxiv_2410_06164/README.md` (`## Formalization Notes`).
-/

public section

open Bundle Filter Finset Function Manifold MeasureTheory Metric ProbabilityTheory
open RiemannianGeometry Set TauCeti TauCeti.Manifold TauCeti.Probability
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2410_06164

/-! ### 1. Standing Volume-Density Wrappers for Corollary 4.4 -/

section VolumeDensityCorrelation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

private theorem rcov_self_pos_pair_of_hasRiemannianDensity {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] (hdim : 0 < Module.finrank ℝ E) {p : M} {r : ℝ}
    {X Y : ℕ → α → M}
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) p r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) p r)
    (hdensX : HasRiemannianDensity I M P (X 0)) (hdensY : HasRiemannianDensity I M P (Y 0)) :
    0 < rcov I M P (X 0) (X 0) p ∧ 0 < rcov I M P (Y 0) (Y 0) p := by
  have hX0 : AEMeasurable (X 0) P := measurable_fst.comp_aemeasurable (hident 0).aemeasurable_fst
  have hY0 : AEMeasurable (Y 0) P := measurable_snd.comp_aemeasurable (hident 0).aemeasurable_fst
  exact ⟨rcov_self_pos_of_hasRiemannianDensity hdim hdensX
      (hsuppX.mem_selfComparisonDomain hX0) hX0,
    rcov_self_pos_of_hasRiemannianDensity hdim hdensY
      (hsuppY.mem_selfComparisonDomain hY0) hY0⟩

/-- **Corollary 4.4 (Smooth local orthonormal frame form under `HasRiemannianDensity`,
lines 592–595 & §2.2/§3)**: strong consistency of `sampleCrossCorrMatrix` in a smooth local
orthonormal frame `e` under `HasRiemannianDensity` in positive manifold dimension
`0 < Module.finrank ℝ E`. -/
theorem ae_tendsto_sampleCrossCorrMatrix_of_hasRiemannianDensity
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] {P : Measure α} [IsProbabilityMeasure P]
    (hdim : 0 < Module.finrank ℝ E) {e : (x : M) → OrthonormalBasis ι ℝ (TangentSpace I x)}
    {V : Set M} (hV : IsOpen V) (he : IsLocalFrameOn I E ∞ (fun i x ↦ e x i) V) {p : M}
    (hpV : p ∈ V) {r : ℝ} {X Y : ℕ → α → M}
    (hindep : Pairwise fun k₁ k₂ ↦
      IndepFun (fun a ↦ (X k₁ a, Y k₁ a)) (fun a ↦ (X k₂ a, Y k₂ a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) p r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) p r)
    (hdensX : HasRiemannianDensity I M P (X 0)) (hdensY : HasRiemannianDensity I M P (Y 0))
    {pSeq : ℕ → α → M} (hp_seq : ∀ᵐ a ∂P, Tendsto (fun N ↦ pSeq N a) atTop (𝓝 p)) :
    ∀ᵐ a ∂P, Tendsto
      (fun N ↦ sampleCrossCorrMatrix I M (fun k ↦ X k a) (fun k ↦ Y k a) N (pSeq N a)
        (e (pSeq N a)))
      atTop (𝓝 (riemannianCrossCorrMatrix I M P (X 0) (Y 0) p (e p))) := by
  obtain ⟨hposX, hposY⟩ :=
    rcov_self_pos_pair_of_hasRiemannianDensity hdim hident hsuppX hsuppY hdensX hdensY
  exact ae_tendsto_sampleCrossCorrMatrix hV he hpV hindep hident hsuppX hsuppY hposX hposY hp_seq

/-- **Corollary 4.4 (Normal orthonormal frame form under `HasRiemannianDensity`, lines 592–595)**:
normal-orthonormal-frame specialization of `sampleCrossCorrMatrix` strong consistency under
`HasRiemannianDensity` in positive manifold dimension `0 < Module.finrank ℝ E`. -/
theorem ae_tendsto_sampleCrossCorrMatrix_normalOrthonormalBasis_of_hasRiemannianDensity
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {P : Measure α} [IsProbabilityMeasure P] (hdim : 0 < Module.finrank ℝ E)
    {p : M} (b : OrthonormalBasis ι ℝ (TangentSpace I p)) {r : ℝ} {X Y : ℕ → α → M}
    (hindep : Pairwise fun k₁ k₂ ↦
      IndepFun (fun a ↦ (X k₁ a, Y k₁ a)) (fun a ↦ (X k₂ a, Y k₂ a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) p r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) p r)
    (hdensX : HasRiemannianDensity I M P (X 0)) (hdensY : HasRiemannianDensity I M P (Y 0))
    {pSeq : ℕ → α → M} (hp_seq : ∀ᵐ a ∂P, Tendsto (fun N ↦ pSeq N a) atTop (𝓝 p)) :
    ∀ᵐ a ∂P, Tendsto
      (fun N ↦ sampleCrossCorrMatrix I M (fun k ↦ X k a) (fun k ↦ Y k a) N (pSeq N a)
        ((isNormalDomain_injectivityBall p).normalOrthonormalBasis b (pSeq N a)))
      atTop (𝓝 (riemannianCrossCorrMatrix I M P (X 0) (Y 0) p b)) := by
  obtain ⟨hposX, hposY⟩ :=
    rcov_self_pos_pair_of_hasRiemannianDensity hdim hident hsuppX hsuppY hdensX hdensY
  exact ae_tendsto_sampleCrossCorrMatrix_normalOrthonormalBasis b
    hindep hident hsuppX hsuppY hposX hposY hp_seq

/-- **Corollary 4.4 (Coordinate-free strong consistency of `sampleRcorr` under
`HasRiemannianDensity`, lines 592–595 & §2.2/§3)**: in positive manifold dimension
`0 < Module.finrank ℝ E`, `sampleRcorr` converges almost surely to `rcorr`. -/
theorem ae_tendsto_sampleRcorr_of_hasRiemannianDensity
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    (hdim : 0 < Module.finrank ℝ E) {p : M} {r : ℝ} {X Y : ℕ → α → M}
    (hindep : Pairwise fun k₁ k₂ ↦
      IndepFun (fun a ↦ (X k₁ a, Y k₁ a)) (fun a ↦ (X k₂ a, Y k₂ a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) p r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) p r)
    (hdensX : HasRiemannianDensity I M P (X 0)) (hdensY : HasRiemannianDensity I M P (Y 0))
    {pSeq : ℕ → α → M} (hp_seq : ∀ᵐ a ∂P, Tendsto (fun N ↦ pSeq N a) atTop (𝓝 p)) :
    ∀ᵐ a ∂P, Tendsto (fun N ↦ sampleRcorr I M (fun k ↦ X k a) (fun k ↦ Y k a) N (pSeq N a))
      atTop (𝓝 (rcorr I M P (X 0) (Y 0) p)) := by
  obtain ⟨hposX, hposY⟩ :=
    rcov_self_pos_pair_of_hasRiemannianDensity hdim hident hsuppX hsuppY hdensX hdensY
  exact ae_tendsto_sampleRcorr hindep hident hsuppX hsuppY hposX hposY hp_seq

end VolumeDensityCorrelation

/-! ### 2. Sample-Size Index Shift and Empirical Fréchet Consistency Helpers -/

section EmpiricalFrechetHelpers

/-- Index-shifted base-point sequence sending `0 ↦ p` and `n + 1 ↦ pSeq n a`, aligning
`empiricalMeasure · n` (averaging over `Finset.range (n + 1)`) with `sampleRcov · (n + 1)`. -/
@[expose]
def shiftBaseSeq {α M : Type*} (p : M) (pSeq : ℕ → α → M) : ℕ → α → M
  | 0, _ => p
  | n + 1, a => pSeq n a

/-- Almost-sure convergence of `shiftBaseSeq p pSeq N a` from that of `pSeq n a`. -/
theorem ae_tendsto_shiftBaseSeq {α M : Type*} [TopologicalSpace M]
    [MeasurableSpace α] {P : Measure α} {p : M} {pSeq : ℕ → α → M}
    (hp_seq : ∀ᵐ a ∂P, Tendsto (fun n ↦ pSeq n a) atTop (𝓝 p)) :
    ∀ᵐ a ∂P, Tendsto (fun N ↦ shiftBaseSeq p pSeq N a) atTop (𝓝 p) :=
  hp_seq.mono fun _ ha ↦ (tendsto_add_atTop_iff_nat 1).mp ha

/-- On a compact space equipped with a finite measure, `frechetRadius 2 Q z` is finite. -/
theorem frechetRadius_two_ne_top {M : Type*} [PseudoMetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {Q : Measure M} [IsFiniteMeasure Q] (z : M) :
    frechetRadius 2 Q z ≠ ⊤ := fun htop ↦ by
  have hm : AEMeasurable (fun y ↦ edist z y) Q :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hpow :=
    frechetRadius_rpow_eq_frechetPower (p := 2) (by norm_num) ENNReal.ofNat_ne_top hm
  simp only [ENNReal.toReal_ofNat] at hpow
  rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hpow
  exact frechetPower_two_ne_top z hpow.symm

/-- **Existence of quadratic Fréchet barycenters on compact spaces** (§2.2, lines 278–280 &
295–302): on any compact metric space `M`, every probability measure `Q` has a nonempty quadratic
Fréchet mean set `frechetBarycenters 2 Q`. -/
theorem nonempty_frechetBarycenters_two {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] (Q : Measure M) [IsProbabilityMeasure Q] :
    (frechetBarycenters 2 Q).Nonempty := by
  obtain ⟨x₀⟩ := Measure.nonempty_of_neZero Q
  obtain ⟨c, hc⟩ := exists_isFrechetBarycenter one_le_two Q (frechetRadius_two_ne_top x₀)
  exact ⟨c, mem_frechetBarycenters.mpr hc⟩

/-- **Existence of single-sample empirical quadratic Fréchet sample means** (§2.2, Equation (1),
lines 295–298): for any sample sequence `Z : ℕ → M` on a compact metric space,
`empiricalMeasure Z n` admits a quadratic Fréchet barycenter for every `n : ℕ`. -/
theorem exists_isFrechetBarycenter_empiricalMeasure_two {M : Type*} [MetricSpace M]
    [CompactSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] (Z : ℕ → M) (n : ℕ) :
    ∃ μHat : M, IsFrechetBarycenter 2 (empiricalMeasure Z n : Measure M) μHat := by
  obtain ⟨c, hc⟩ := nonempty_frechetBarycenters_two (empiricalMeasure Z n : Measure M)
  exact ⟨c, mem_frechetBarycenters.mp hc⟩

/-- **Existence of pooled two-sample empirical quadratic Fréchet sample means** (§3.3,
lines 436–440; Proposition 4.5, lines 602–610): for any paired sample `X, Y : ℕ → M` on a compact
metric space, `pooledEmpiricalMeasure X Y n` admits a quadratic Fréchet barycenter for every
`n : ℕ`. -/
theorem exists_isFrechetBarycenter_pooledEmpiricalMeasure_two {M : Type*} [MetricSpace M]
    [CompactSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] (X Y : ℕ → M) (n : ℕ) :
    ∃ μHat : M, IsFrechetBarycenter 2 (pooledEmpiricalMeasure X Y n) μHat := by
  obtain ⟨c, hc⟩ := nonempty_frechetBarycenters_two (pooledEmpiricalMeasure X Y n)
  exact ⟨c, mem_frechetBarycenters.mp hc⟩

/-- Almost-sure convergence of empirical quadratic Fréchet barycenters `μHat n a` to a unique
population quadratic Fréchet barycenter `μ` on a compact metric space. -/
theorem ae_tendsto_empiricalFrechetBarycenter
    {M α : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P] {Z : ℕ → α → M}
    (hindepZ : iIndepFun Z P) (hidentZ : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hmeasZ : ∀ k, Measurable (Z k)) {μ : M}
    (huniqZ : frechetBarycenters 2 (P.map (Z 0)) = {μ}) {μHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Z k a) n : Measure M) (μHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ μHat n a) atTop (𝓝 μ) := by
  have : Nonempty M := (Measure.nonempty_of_neZero P).map (Z 0)
  let ν : ProbabilityMeasure M :=
    ⟨P.map (Z 0), (Measure.isProbabilityMeasure_map_iff (hmeasZ 0).aemeasurable).mpr inferInstance⟩
  have hmom : HasFiniteMoment 2 (ν : Measure M) := hasFiniteMoment_of_boundedSpace _
  have hLaw : ∀ k, HasLaw (Z k) (ν : Measure M) P := fun k ↦
    { aemeasurable := (hmeasZ k).aemeasurable, map_eq := (hidentZ k).map_eq }
  have hc : IsFrechetBarycenter 2 (ν : Measure M) μ :=
    mem_frechetBarycenters.mp (huniqZ ▸ Set.mem_singleton μ)
  have hu : (frechetBarycenters 2 (ν : Measure M)).Subsingleton :=
    huniqZ ▸ Set.subsingleton_singleton
  have h_ae := tendsto_of_isFrechetBarycenter_empiricalMeasure_ae one_le_two ENNReal.ofNat_ne_top
    hmom hindepZ hLaw hc hu
  filter_upwards [h_ae, hμHat] with a ha_t ha_b
  exact ha_t (μHat · a) ha_b

/-- Marginal empirical Fréchet barycenter consistency for an i.i.d. paired process `(X k, Y k)`. -/
theorem ae_tendsto_empiricalFrechetBarycenter_pair
    {M α : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P] {X Y : ℕ → α → M}
    (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k)) {μ ν : M}
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν}) {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) :
    (∀ᵐ a ∂P, Tendsto (fun n ↦ μHat n a) atTop (𝓝 μ)) ∧
      (∀ᵐ a ∂P, Tendsto (fun n ↦ νHat n a) atTop (𝓝 ν)) :=
  ⟨ae_tendsto_empiricalFrechetBarycenter (hindep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst))
      (fun k ↦ (hident k).comp measurable_fst) hmeasX huniqX hμHat,
    ae_tendsto_empiricalFrechetBarycenter (hindep.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd))
      (fun k ↦ (hident k).comp measurable_snd) hmeasY huniqY hνHat⟩

/-- Almost-sure convergence of empirical quadratic Fréchet total variance at `μHat n a` to the
population infimal Fréchet power `(⨅ p : M, frechetPower 2 (P.map (Z 0)) p).toReal`. -/
theorem ae_tendsto_empiricalFrechetPower_two
    {M α : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P] {Z : ℕ → α → M}
    (hindepZ : iIndepFun Z P) (hidentZ : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hmeasZ : ∀ k, Measurable (Z k)) {μHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Z k a) n : Measure M) (μHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦
        (frechetPower 2 (empiricalMeasure (fun k ↦ Z k a) n : Measure M) (μHat n a)).toReal)
      atTop (𝓝 (⨅ p : M, frechetPower 2 (P.map (Z 0)) p).toReal) := by
  have : Nonempty M := (Measure.nonempty_of_neZero P).map (Z 0)
  let x₀ : M := Classical.arbitrary M
  let ν : ProbabilityMeasure M :=
    ⟨P.map (Z 0), (Measure.isProbabilityMeasure_map_iff (hmeasZ 0).aemeasurable).mpr inferInstance⟩
  have hmom : HasFiniteMoment 2 (ν : Measure M) := hasFiniteMoment_of_boundedSpace _
  have hLaw : ∀ k, HasLaw (Z k) (ν : Measure M) P := fun k ↦
    { aemeasurable := (hmeasZ k).aemeasurable, map_eq := (hidentZ k).map_eq }
  have hmν : ∀ z : M, AEMeasurable (fun y ↦ edist z y) (ν : Measure M) := fun z ↦
    (continuous_const.edist continuous_id).measurable.aemeasurable
  obtain ⟨c, hc⟩ := exists_isFrechetBarycenter one_le_two (ν : Measure M)
    (frechetRadius_two_ne_top x₀)
  have hc_rad :
      (⨅ x : M, frechetRadius 2 (ν : Measure M) x) = frechetRadius 2 (ν : Measure M) c :=
    le_antisymm (iInf_le _ c)
      (le_iInf (isFrechetMinimizer_iff.mp (isFrechetBarycenter_iff.mp hc).2))
  have hc_pow :
      frechetPower 2 (ν : Measure M) c = ⨅ p : M, frechetPower 2 (ν : Measure M) p := by
    have hmin := ((isFrechetBarycenter_iff_forall_frechetPower_le
      (by norm_num) ENNReal.ofNat_ne_top hmν).mp hc).2
    exact le_antisymm (le_iInf hmin) (iInf_le _ c)
  have hrad_sq :
      (⨅ x : M, frechetRadius 2 (ν : Measure M) x) *
        (⨅ x : M, frechetRadius 2 (ν : Measure M) x) =
      ⨅ p : M, frechetPower 2 (ν : Measure M) p := by
    rw [hc_rad, ← hc_pow,
      ← frechetRadius_rpow_eq_frechetPower (p := 2) (by norm_num) ENNReal.ofNat_ne_top (hmν c)]
    simp [sq]
  have hlim_ne_top : (⨅ p : M, frechetPower 2 (ν : Measure M) p) ≠ ⊤ := by
    rw [← hc_pow]
    exact frechetPower_two_ne_top c
  have h_ae := tendsto_iInf_frechetRadius_empiricalMeasure_ae one_le_two ENNReal.ofNat_ne_top
    hmom hindepZ hLaw
  filter_upwards [h_ae, hμHat] with a ha_inf ha_b
  have h_mul : Tendsto
      (fun n ↦
        (⨅ x : M, frechetRadius 2 (empiricalMeasure (fun k ↦ Z k a) n : Measure M) x) *
          (⨅ x : M, frechetRadius 2 (empiricalMeasure (fun k ↦ Z k a) n : Measure M) x))
      atTop (𝓝 (⨅ p : M, frechetPower 2 (ν : Measure M) p)) := by
    rw [← hrad_sq]
    have hne_rad : (⨅ x : M, frechetRadius 2 (ν : Measure M) x) ≠ ⊤ :=
      hc_rad ▸ (isFrechetBarycenter_iff.mp hc).1
    exact ENNReal.Tendsto.mul ha_inf (Or.inr hne_rad) ha_inf (Or.inr hne_rad)
  refine ((ENNReal.tendsto_toReal hlim_ne_top).comp h_mul).congr' ?_
  filter_upwards [ha_b] with n hn
  have hrad_eq :
      (⨅ x : M, frechetRadius 2 (empiricalMeasure (fun k ↦ Z k a) n : Measure M) x) =
        frechetRadius 2 (empiricalMeasure (fun k ↦ Z k a) n : Measure M) (μHat n a) :=
    le_antisymm (iInf_le _ (μHat n a))
      (le_iInf (isFrechetMinimizer_iff.mp (isFrechetBarycenter_iff.mp hn).2))
  have hm_emp : AEMeasurable (fun y ↦ edist (μHat n a) y)
      (empiricalMeasure (fun k ↦ Z k a) n : Measure M) :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hpow_emp :=
    frechetRadius_rpow_eq_frechetPower (p := 2) (by norm_num) ENNReal.ofNat_ne_top hm_emp
  simp only [Function.comp_def]
  rw [hrad_eq, ← hpow_emp]
  simp [sq]

/-- Continuous-mapping transfer on an open product domain `C ×ˢ C`: if `μHat n → μ ∈ C` and
`νHat n → ν ∈ C` a.s., then eventually `μHat n, νHat n ∈ C` and `f (μHat n) (νHat n) → f μ ν`
almost surely. -/
theorem ae_eventually_mem_and_tendsto_comp_two
    {α M Z : Type*} [MeasurableSpace α] [TopologicalSpace M] [TopologicalSpace Z]
    {P : Measure α} {C : Set M} (hC : IsOpen C) {μ ν : M} (hμC : μ ∈ C) (hνC : ν ∈ C)
    {f : M → M → Z} (hf : ContinuousOn (fun z : M × M ↦ f z.1 z.2) (C ×ˢ C))
    {μHat νHat : ℕ → α → M}
    (htendX : ∀ᵐ a ∂P, Tendsto (fun n ↦ μHat n a) atTop (𝓝 μ))
    (htendY : ∀ᵐ a ∂P, Tendsto (fun n ↦ νHat n a) atTop (𝓝 ν)) :
    ∀ᵐ a ∂P, (∀ᶠ n in atTop, μHat n a ∈ C ∧ νHat n a ∈ C) ∧
      Tendsto (fun n ↦ f (μHat n a) (νHat n a)) atTop (𝓝 (f μ ν)) := by
  have hcont : ContinuousAt (fun z : M × M ↦ f z.1 z.2) (μ, ν) :=
    hf.continuousAt ((hC.prod hC).mem_nhds ⟨hμC, hνC⟩)
  filter_upwards [htendX, htendY] with a haX haY
  exact ⟨(haX.eventually (hC.mem_nhds hμC)).and (haY.eventually (hC.mem_nhds hνC)),
    hcont.tendsto.comp (haX.prodMk_nhds haY)⟩

end EmpiricalFrechetHelpers

/-! ### 3. Proposition 4.5: Common Unique Fréchet Mean and Pooled Sample Fréchet Mean -/

section PooledFrechetMeanMetric

/-- **Proposition 4.5 (Pooled empirical Fréchet barycenter strong consistency, lines 602–614)**: on
a compact metric space `M`, if `(X k, Y k)` is an i.i.d. paired sample sharing a common unique
quadratic Fréchet barycenter `μ`, then any pooled empirical barycenter `μHat n` of
`pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ Y k a) n` converges a.s. to `μ`. -/
theorem ae_tendsto_pooledFrechetBarycenter_paired
    {M α : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P] {X Y : ℕ → α → M}
    (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k)) {μ : M}
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {μ}) {μHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2
        (pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ Y k a) n) (μHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ μHat n a) atTop (𝓝 μ) := by
  have : Nonempty M := (Measure.nonempty_of_neZero P).map (X 0)
  let νX : ProbabilityMeasure M :=
    ⟨P.map (X 0), (Measure.isProbabilityMeasure_map_iff (hmeasX 0).aemeasurable).mpr inferInstance⟩
  let νY : ProbabilityMeasure M :=
    ⟨P.map (Y 0), (Measure.isProbabilityMeasure_map_iff (hmeasY 0).aemeasurable).mpr inferInstance⟩
  have hLawX : ∀ k, HasLaw (X k) (νX : Measure M) P := fun k ↦
    { aemeasurable := (hmeasX k).aemeasurable, map_eq := ((hident k).comp measurable_fst).map_eq }
  have hLawY : ∀ k, HasLaw (Y k) (νY : Measure M) P := fun k ↦
    { aemeasurable := (hmeasY k).aemeasurable, map_eq := ((hident k).comp measurable_snd).map_eq }
  have hWX := tendsto_wassersteinEDist_empiricalMeasure_ae (p := 2) (by norm_num)
    ENNReal.ofNat_ne_top (hasFiniteMoment_of_boundedSpace (νX : Measure M))
    (hindep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)) hLawX
  have hWY := tendsto_wassersteinEDist_empiricalMeasure_ae (p := 2) (by norm_num)
    ENNReal.ofNat_ne_top (hasFiniteMoment_of_boundedSpace (νY : Measure M))
    (hindep.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)) hLawY
  let Q_mix : Measure M := (2⁻¹ : ℝ≥0∞) • (νX : Measure M) + (2⁻¹ : ℝ≥0∞) • (νY : Measure M)
  have hQ_prob : IsProbabilityMeasure Q_mix := ⟨by
    simp [Q_mix, measure_univ, ENNReal.inv_two_add_inv_two]⟩
  have hpow_mix (z : M) : frechetPower 2 Q_mix z =
      (2⁻¹ : ℝ≥0∞) * frechetPower 2 (νX : Measure M) z +
        (2⁻¹ : ℝ≥0∞) * frechetPower 2 (νY : Measure M) z := by
    rw [frechetPower_def, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      ← frechetPower_def, ← frechetPower_def, smul_eq_mul, smul_eq_mul]
  have hm : ∀ (μ₀ : Measure M) (z : M), AEMeasurable (fun y ↦ edist z y) μ₀ := fun _ _ ↦
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hbX : IsFrechetBarycenter 2 (νX : Measure M) μ :=
    mem_frechetBarycenters.mp (huniqX ▸ Set.mem_singleton μ)
  have hbY : IsFrechetBarycenter 2 (νY : Measure M) μ :=
    mem_frechetBarycenters.mp (huniqY ▸ Set.mem_singleton μ)
  have hminX := ((isFrechetBarycenter_iff_forall_frechetPower_le
    (by norm_num) ENNReal.ofNat_ne_top (hm (νX : Measure M))).mp hbX).2
  have hminY := ((isFrechetBarycenter_iff_forall_frechetPower_le
    (by norm_num) ENNReal.ofNat_ne_top (hm (νY : Measure M))).mp hbY).2
  have hbQ : IsFrechetBarycenter 2 Q_mix μ :=
    (isFrechetBarycenter_iff_forall_frechetPower_le
      (by norm_num) ENNReal.ofNat_ne_top (hm Q_mix)).mpr
      ⟨frechetRadius_two_ne_top μ, fun z ↦ by
        rw [hpow_mix, hpow_mix]
        exact add_le_add (mul_le_mul_right (hminX z) _) (mul_le_mul_right (hminY z) _)⟩
  have hsubQ : (frechetBarycenters 2 Q_mix).Subsingleton := by
    have h_eq_mu : ∀ z ∈ frechetBarycenters 2 Q_mix, z = μ := fun z hz ↦ by
      have hle_mix : frechetPower 2 Q_mix z ≤ frechetPower 2 Q_mix μ :=
        ((isFrechetBarycenter_iff_forall_frechetPower_le
          (by norm_num) ENNReal.ofNat_ne_top (hm Q_mix)).mp (mem_frechetBarycenters.mp hz)).2 μ
      rw [hpow_mix, hpow_mix] at hle_mix
      have hleX : frechetPower 2 (νX : Measure M) z ≤ frechetPower 2 (νX : Measure M) μ := by
        by_contra hltX
        rw [not_le] at hltX
        have hlt₁ := ENNReal.mul_lt_mul_right (a := (2⁻¹ : ℝ≥0∞))
          (by norm_num) (by norm_num) hltX
        have hle₂ := mul_le_mul_right (hminY z) (2⁻¹ : ℝ≥0∞)
        exact not_le_of_gt (ENNReal.add_lt_add_of_lt_of_le
          (ENNReal.mul_ne_top (by norm_num) (frechetPower_two_ne_top μ)) hlt₁ hle₂) hle_mix
      have hbzX : IsFrechetBarycenter 2 (νX : Measure M) z :=
        (isFrechetBarycenter_iff_forall_frechetPower_le
          (by norm_num) ENNReal.ofNat_ne_top (hm (νX : Measure M))).mpr
          ⟨frechetRadius_two_ne_top z, fun w ↦ hleX.trans (hminX w)⟩
      exact Set.mem_singleton_iff.mp (huniqX ▸ mem_frechetBarycenters.mpr hbzX)
    exact fun z₁ hz₁ z₂ hz₂ ↦ (h_eq_mu z₁ hz₁).trans (h_eq_mu z₂ hz₂).symm
  filter_upwards [hWX, hWY, hμHat] with a haX haY ha_b
  have hterm {Z : ℕ → M} {ν : Measure M}
      (hZ : Tendsto (fun n ↦ wassersteinEDist 2 (empiricalMeasure Z n : Measure M) ν) atTop
        (𝓝 0)) :
      Tendsto (fun n ↦ (2⁻¹ : ℝ≥0∞) *
        wassersteinEDist 2 (empiricalMeasure Z n : Measure M) ν ^ (2 : ℝ)) atTop (𝓝 0) := by
    have h0 := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h0
    have hr : Tendsto (fun n ↦
        wassersteinEDist 2 (empiricalMeasure Z n : Measure M) ν ^ (2 : ℝ)) atTop (𝓝 0) :=
      (h0.comp hZ).congr fun _ ↦ rfl
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hr (Or.inr (by norm_num))
  have hsq : Tendsto (fun n ↦ wassersteinEDist 2
      (pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ Y k a) n) Q_mix ^ (2 : ℝ))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using (hterm haX).add (hterm haY)) (fun _ ↦ zero_le) fun n ↦ ?_
    let μs : Bool → Measure M := fun b ↦
      if b then (empiricalMeasure (fun k ↦ X k a) n : Measure M)
      else (empiricalMeasure (fun k ↦ Y k a) n : Measure M)
    let νs : Bool → Measure M := fun b ↦ if b then (νX : Measure M) else (νY : Measure M)
    have hmix := wassersteinEDist_finset_sum_smul_rpow_le (X := M)
      (p := (2 : ℝ≥0∞)) measurable_edist (by norm_num) ENNReal.ofNat_ne_top Finset.univ
      (a := fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞)) (fun _ _ ↦ by simp) μs νs
    have hpool : (∑ b : Bool, (2⁻¹ : ℝ≥0∞) • μs b) =
        pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ Y k a) n := by
      rw [Fintype.sum_bool, pooledEmpiricalMeasure_def]; rfl
    have hQ : (∑ b : Bool, (2⁻¹ : ℝ≥0∞) • νs b) = Q_mix := by rw [Fintype.sum_bool]; rfl
    rwa [hpool, hQ, Fintype.sum_bool, ENNReal.toReal_ofNat] at hmix
  have hW_mix : Tendsto (fun n ↦ wassersteinEDist 2
      (pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ Y k a) n) Q_mix) atTop (𝓝 0) := by
    have h0 := (ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).tendsto 0
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h0
    exact (h0.comp hsq).congr fun n ↦ ENNReal.rpow_rpow_inv (by norm_num : (2 : ℝ) ≠ 0) _
  exact tendsto_of_isFrechetBarycenter one_le_two hW_mix ha_b hbQ hsubQ

end PooledFrechetMeanMetric

section CommonFrechetMeanConsistency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [OpensMeasurableSpace M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- **Proposition 4.5 (Matrix cross-covariance consistency at pooled sample Fréchet mean,
lines 602–610)**: strong consistency of `sampleCrossCovMatrix` in a local orthonormal frame `e`
around a common unique quadratic Fréchet barycenter `μ` at the pooled empirical barycenter
`μHat n`. -/
theorem ae_tendsto_sampleCrossCovMatrix_pooledFrechetMean {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] {P : Measure α} [IsProbabilityMeasure P]
    {e : (x : M) → OrthonormalBasis ι ℝ (TangentSpace I x)} {V : Set M} (hV : IsOpen V)
    (he : IsLocalFrameOn I E ∞ (fun i x ↦ e x i) V) {μ : M} (hμV : μ ∈ V) {r : ℝ}
    {X Y : ℕ → α → M} (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {μ})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) μ r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) μ r) {μHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop, IsFrechetBarycenter 2
      (pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ Y k a) n) (μHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleCrossCovMatrix I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
        (μHat n a) (e (μHat n a)))
      atTop (𝓝 (riemannianCrossCovMatrix I M P (X 0) (Y 0) μ (e μ))) :=
  (ae_tendsto_sampleCrossCovMatrix hV he hμV (fun _ _ hne ↦ hindep.indepFun hne) hident hsuppX
      hsuppY (ae_tendsto_shiftBaseSeq (ae_tendsto_pooledFrechetBarycenter_paired
        hindep hident hmeasX hmeasY huniqX huniqY hμHat))).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

/-- Normal-orthonormal-frame specialization of `sampleCrossCovMatrix` strong consistency at the
pooled empirical Fréchet barycenter `μHat n` around a common unique barycenter `μ`. -/
theorem ae_tendsto_sampleCrossCovMatrix_normalOrthonormalBasis_pooledFrechetMean
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {P : Measure α} [IsProbabilityMeasure P] {μ : M} (b : OrthonormalBasis ι ℝ (TangentSpace I μ))
    {r : ℝ} {X Y : ℕ → α → M} (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {μ})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) μ r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) μ r) {μHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop, IsFrechetBarycenter 2
      (pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ Y k a) n) (μHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleCrossCovMatrix I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
        (μHat n a) ((isNormalDomain_injectivityBall μ).normalOrthonormalBasis b (μHat n a)))
      atTop (𝓝 (riemannianCrossCovMatrix I M P (X 0) (Y 0) μ b)) :=
  (ae_tendsto_sampleCrossCovMatrix_normalOrthonormalBasis b (fun _ _ hne ↦ hindep.indepFun hne)
      hident hsuppX hsuppY (ae_tendsto_shiftBaseSeq (ae_tendsto_pooledFrechetBarycenter_paired
        hindep hident hmeasX hmeasY huniqX huniqY hμHat))).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

/-- **Proposition 4.5 (Coordinate-free `sampleRcov` consistency at pooled sample Fréchet mean,
lines 602–610)**: coordinate-free strong consistency of `sampleRcov` at the pooled empirical
Fréchet barycenter `μHat n` around a common unique population quadratic Fréchet barycenter `μ`. -/
theorem ae_tendsto_sampleRcov_pooledFrechetMean {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {μ : M} {r : ℝ} {X Y : ℕ → α → M}
    (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {μ})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) μ r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) μ r) {μHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop, IsFrechetBarycenter 2
      (pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ Y k a) n) (μHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleRcov I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1) (μHat n a))
      atTop (𝓝 (rcov I M P (X 0) (Y 0) μ)) :=
  (ae_tendsto_sampleRcov (fun _ _ hne ↦ hindep.indepFun hne) hident hsuppX hsuppY
      (ae_tendsto_shiftBaseSeq (ae_tendsto_pooledFrechetBarycenter_paired
        hindep hident hmeasX hmeasY huniqX huniqY hμHat))).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

/-- At a common unique Fréchet barycenter `μ`, `sampleRcov` at the pooled empirical barycenter
`μHat n` converges a.s. to `∫ a', ⟪riemannianBallLog I M μ (X 0 a'), ...⟫_ℝ ∂P`. -/
theorem ae_tendsto_sampleRcov_integral_inner_pooledFrechetMean {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {μ : M} {r : ℝ} {X Y : ℕ → α → M}
    (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {μ})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) μ r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) μ r) {μHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop, IsFrechetBarycenter 2
      (pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ Y k a) n) (μHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleRcov I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1) (μHat n a))
      atTop (𝓝 (∫ a',
        ⟪riemannianBallLog I M μ (X 0 a'), riemannianBallLog I M μ (Y 0 a')⟫_ℝ ∂P)) := by
  have hbX : IsFrechetBarycenter 2 (P.map (X 0)) μ :=
    mem_frechetBarycenters.mp (huniqX ▸ Set.mem_singleton μ)
  have hμ_dom : μ ∈ comparisonDomain I M P (X 0) (Y 0) :=
    mem_comparisonDomain_of_isCompactlySupportedInBall hsuppX (hmeasX 0).aemeasurable
      hsuppY (hmeasY 0).aemeasurable
  rw [← rcov_eq_integral_inner_of_isFrechetBarycenter (Y 0) (hmeasX 0).aemeasurable hμ_dom hbX]
  exact ae_tendsto_sampleRcov_pooledFrechetMean
    hindep hident hmeasX hmeasY huniqX huniqY hsuppX hsuppY hμHat

/-- Strong consistency of `sampleCrossCorrMatrix` in a local orthonormal frame `e` at the pooled
empirical Fréchet barycenter `μHat n` under positive self-covariances at `μ`. -/
theorem ae_tendsto_sampleCrossCorrMatrix_pooledFrechetMean {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] {P : Measure α} [IsProbabilityMeasure P]
    {e : (x : M) → OrthonormalBasis ι ℝ (TangentSpace I x)} {V : Set M} (hV : IsOpen V)
    (he : IsLocalFrameOn I E ∞ (fun i x ↦ e x i) V) {μ : M} (hμV : μ ∈ V) {r : ℝ}
    {X Y : ℕ → α → M} (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {μ})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) μ r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) μ r)
    (hposX : 0 < rcov I M P (X 0) (X 0) μ) (hposY : 0 < rcov I M P (Y 0) (Y 0) μ)
    {μHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop, IsFrechetBarycenter 2
      (pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ Y k a) n) (μHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleCrossCorrMatrix I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
        (μHat n a) (e (μHat n a)))
      atTop (𝓝 (riemannianCrossCorrMatrix I M P (X 0) (Y 0) μ (e μ))) :=
  (ae_tendsto_sampleCrossCorrMatrix hV he hμV (fun _ _ hne ↦ hindep.indepFun hne) hident
      hsuppX hsuppY hposX hposY (ae_tendsto_shiftBaseSeq (ae_tendsto_pooledFrechetBarycenter_paired
        hindep hident hmeasX hmeasY huniqX huniqY hμHat))).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

/-- Normal-orthonormal-frame specialization of `sampleCrossCorrMatrix` strong consistency at the
pooled empirical Fréchet barycenter `μHat n` under positive self-covariances at `μ`. -/
theorem ae_tendsto_sampleCrossCorrMatrix_normalOrthonormalBasis_pooledFrechetMean
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {P : Measure α} [IsProbabilityMeasure P] {μ : M} (b : OrthonormalBasis ι ℝ (TangentSpace I μ))
    {r : ℝ} {X Y : ℕ → α → M} (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {μ})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) μ r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) μ r)
    (hposX : 0 < rcov I M P (X 0) (X 0) μ) (hposY : 0 < rcov I M P (Y 0) (Y 0) μ)
    {μHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop, IsFrechetBarycenter 2
      (pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ Y k a) n) (μHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleCrossCorrMatrix I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
        (μHat n a) ((isNormalDomain_injectivityBall μ).normalOrthonormalBasis b (μHat n a)))
      atTop (𝓝 (riemannianCrossCorrMatrix I M P (X 0) (Y 0) μ b)) :=
  (ae_tendsto_sampleCrossCorrMatrix_normalOrthonormalBasis b (fun _ _ hne ↦ hindep.indepFun hne)
      hident hsuppX hsuppY hposX hposY (ae_tendsto_shiftBaseSeq
        (ae_tendsto_pooledFrechetBarycenter_paired
          hindep hident hmeasX hmeasY huniqX huniqY hμHat))).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

/-- Coordinate-free strong consistency of `sampleRcorr` at the pooled empirical Fréchet barycenter
`μHat n` under positive population self-covariances at `μ`. -/
theorem ae_tendsto_sampleRcorr_pooledFrechetMean {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {μ : M} {r : ℝ} {X Y : ℕ → α → M}
    (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {μ})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) μ r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) μ r)
    (hposX : 0 < rcov I M P (X 0) (X 0) μ) (hposY : 0 < rcov I M P (Y 0) (Y 0) μ)
    {μHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop, IsFrechetBarycenter 2
      (pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ Y k a) n) (μHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleRcorr I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1) (μHat n a))
      atTop (𝓝 (rcorr I M P (X 0) (Y 0) μ)) :=
  (ae_tendsto_sampleRcorr (fun _ _ hne ↦ hindep.indepFun hne) hident hsuppX hsuppY hposX hposY
      (ae_tendsto_shiftBaseSeq (ae_tendsto_pooledFrechetBarycenter_paired
        hindep hident hmeasX hmeasY huniqX huniqY hμHat))).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

end CommonFrechetMeanConsistency

section CommonFrechetMeanVolumeDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- **Proposition 4.5 (Matrix cross-correlation consistency under `HasRiemannianDensity`,
lines 602–610)**: strong consistency of `sampleCrossCorrMatrix` at the pooled empirical Fréchet
barycenter `μHat n` around a common unique barycenter `μ` under `HasRiemannianDensity`. -/
theorem ae_tendsto_sampleCrossCorrMatrix_pooledFrechetMean_of_hasRiemannianDensity {α ι : Type*}
    [MeasurableSpace α] [Fintype ι] {P : Measure α} [IsProbabilityMeasure P]
    (hdim : 0 < Module.finrank ℝ E) {e : (x : M) → OrthonormalBasis ι ℝ (TangentSpace I x)}
    {V : Set M} (hV : IsOpen V) (he : IsLocalFrameOn I E ∞ (fun i x ↦ e x i) V) {μ : M}
    (hμV : μ ∈ V) {r : ℝ} {X Y : ℕ → α → M}
    (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {μ})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) μ r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) μ r)
    (hdensX : HasRiemannianDensity I M P (X 0)) (hdensY : HasRiemannianDensity I M P (Y 0))
    {μHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop, IsFrechetBarycenter 2
      (pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ Y k a) n) (μHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleCrossCorrMatrix I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
        (μHat n a) (e (μHat n a)))
      atTop (𝓝 (riemannianCrossCorrMatrix I M P (X 0) (Y 0) μ (e μ))) :=
  (ae_tendsto_sampleCrossCorrMatrix_of_hasRiemannianDensity hdim hV he hμV
      (fun _ _ hne ↦ hindep.indepFun hne) hident hsuppX hsuppY hdensX hdensY
      (ae_tendsto_shiftBaseSeq (ae_tendsto_pooledFrechetBarycenter_paired
        hindep hident hmeasX hmeasY huniqX huniqY hμHat))).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

/-- **Proposition 4.5 (Coordinate-free `sampleRcorr` consistency under `HasRiemannianDensity`,
lines 602–610)**: coordinate-free strong consistency of `sampleRcorr` at the pooled empirical
Fréchet barycenter `μHat n` around a common unique barycenter `μ` under `HasRiemannianDensity`. -/
theorem ae_tendsto_sampleRcorr_pooledFrechetMean_of_hasRiemannianDensity {α : Type*}
    [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P] (hdim : 0 < Module.finrank ℝ E)
    {μ : M} {r : ℝ} {X Y : ℕ → α → M} (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {μ})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) μ r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) μ r)
    (hdensX : HasRiemannianDensity I M P (X 0)) (hdensY : HasRiemannianDensity I M P (Y 0))
    {μHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop, IsFrechetBarycenter 2
      (pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ Y k a) n) (μHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleRcorr I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1) (μHat n a))
      atTop (𝓝 (rcorr I M P (X 0) (Y 0) μ)) :=
  (ae_tendsto_sampleRcorr_of_hasRiemannianDensity hdim
      (fun _ _ hne ↦ hindep.indepFun hne) hident hsuppX hsuppY hdensX hdensY
      (ae_tendsto_shiftBaseSeq (ae_tendsto_pooledFrechetBarycenter_paired
        hindep hident hmeasX hmeasY huniqX huniqY hμHat))).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

/-- **Proposition 4.5 (Single-sample marginal empirical Fréchet barycenter variant,
lines 602–610)**: when `X` has unique Fréchet barycenter `μ` (in particular when `X` and `Y` share
`μ`) and `μHat n` is a marginal empirical Fréchet barycenter of `X_0, …, X_n`, both `sampleRcov`
and `sampleRcorr` at `μHat n a` converge almost surely to `rcov` and `rcorr` at `μ`. -/
theorem ae_tendsto_sampleRcov_and_sampleRcorr_marginalFrechetMean_of_hasRiemannianDensity
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    (hdim : 0 < Module.finrank ℝ E) {μ : M} {r : ℝ} {X Y : ℕ → α → M}
    (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) μ r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) μ r)
    (hdensX : HasRiemannianDensity I M P (X 0)) (hdensY : HasRiemannianDensity I M P (Y 0))
    {μHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a)) :
    (∀ᵐ a ∂P,
        Tendsto (fun n ↦ sampleRcov I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1) (μHat n a))
          atTop (𝓝 (rcov I M P (X 0) (Y 0) μ))) ∧
      (∀ᵐ a ∂P,
        Tendsto (fun n ↦ sampleRcorr I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1) (μHat n a))
          atTop (𝓝 (rcorr I M P (X 0) (Y 0) μ))) := by
  have htend : ∀ᵐ a ∂P, Tendsto (fun N ↦ shiftBaseSeq μ μHat N a) atTop (𝓝 μ) :=
    ae_tendsto_shiftBaseSeq (ae_tendsto_empiricalFrechetBarycenter
      (hindep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst))
      (fun k ↦ (hident k).comp measurable_fst) hmeasX huniqX hμHat)
  have hpw : Pairwise fun k₁ k₂ ↦
      IndepFun (fun a ↦ (X k₁ a, Y k₁ a)) (fun a ↦ (X k₂ a, Y k₂ a)) P :=
    fun _ _ hne ↦ hindep.indepFun hne
  exact ⟨(ae_tendsto_sampleRcov hpw hident hsuppX hsuppY htend).mono
      fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1),
    (ae_tendsto_sampleRcorr_of_hasRiemannianDensity hdim hpw hident hsuppX hsuppY hdensX hdensY
      htend).mono fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)⟩

end CommonFrechetMeanVolumeDensity

end Papers.arxiv_2410_06164

end
