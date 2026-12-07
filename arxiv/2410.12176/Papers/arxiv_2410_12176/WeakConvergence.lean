module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinran Liu, Rocío Díaz Martín, Yikun Bai,
   Ashkan Shahbazi, Matthew Thorpe, Akram Aldroubi, Soheil Kolouri, "Expected Sliced Transport
   Plans", arXiv:2410.12176 (v2), https://arxiv.org/abs/2410.12176. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12176.ExpectedPlan

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Equivalence of Expected Sliced Transport Discrepancy with Weak* Convergence

Formalizes weak* continuity and metrization of weak* convergence by the Expected Sliced Transport
(EST) discrepancy on compactly supported countably discrete probability measures from Liu et al.,
*Expected Sliced Transport Plans* (`arXiv:2410.12176v2`):

1. **Weak\* continuity of 1D projections and 1D optimal plans**:
   `thetaSliceProb`, `thetaSliceProb_compl_image_eq_zero`, `tendsto_thetaSliceProb_of_tendsto`,
   `oneDimOptProbPlan`, and `tendsto_oneDimOptProbPlan_of_tendsto`.
2. **Subsequential convergence of lifted plans and weak\* continuity of EST**:
   `sliceProjProd`, `liftedCouplingSet`, `liftedProbPlan`,
   `exists_subseq_tendsto_liftedProbPlan_mem_liftedCouplingSet`, `uniqueLiftSet`,
   `compl_uniqueLiftSet_subset_overlapSet_union`, `measure_uniqueLiftSet_eq_one`,
   `tendsto_liftedProbPlan_of_mem_uniqueLiftSet`, `ae_tendsto_sliceEstDist_of_tendsto`, and
   `tendsto_estDist_of_tendsto_weakStar`.
3. **Equivalence with weak\* convergence and countably-infinite-support witness**:
   `tendsto_estDist_zero_iff_tendsto_weakStar` and
   `tendsto_countableGeomTruncProb_and_estDist_zero`.

## Main declarations

- `Papers.arxiv_2410_12176.tendsto_thetaSliceProb_of_tendsto`,
  `Papers.arxiv_2410_12176.tendsto_oneDimOptProbPlan_of_tendsto`.
- `Papers.arxiv_2410_12176.liftedCouplingSet`,
  `Papers.arxiv_2410_12176.exists_subseq_tendsto_liftedProbPlan_mem_liftedCouplingSet`,
  `Papers.arxiv_2410_12176.uniqueLiftSet`,
  `Papers.arxiv_2410_12176.compl_uniqueLiftSet_subset_overlapSet_union`,
  `Papers.arxiv_2410_12176.measure_uniqueLiftSet_eq_one`,
  `Papers.arxiv_2410_12176.ae_tendsto_sliceEstDist_of_tendsto`,
  `Papers.arxiv_2410_12176.tendsto_estDist_of_tendsto_weakStar`.
- `Papers.arxiv_2410_12176.tendsto_estDist_zero_iff_tendsto_weakStar`,
  `Papers.arxiv_2410_12176.tendsto_countableGeomTruncProb_and_estDist_zero`.

## Source correspondence

- `ExpST.tex` (`arXiv:2410.12176v2`):
  - Appendix B Lemma B.1 (`\label{lem: weak con for projection}`, `lines 1091–1101`) & Lemma B.2
    (`\label{lem: lambda theta weak conv}`, `lines 1103–1121`, Eq. (26) `\label{eq: not conv2}`,
    with the ambient domain written as $\Omega \subset \mathbb{R}^d$ matching the proof integral on
    `line 1098`): `thetaSliceProb`, `thetaSliceProb_compl_image_eq_zero`,
    `tendsto_thetaSliceProb_of_tendsto`, `oneDimOptProbPlan`,
    `tendsto_oneDimOptProbPlan_of_tendsto`.
  - Appendix B Lemma B.3 (`\label{lem:B(gamma)_converge}`, `lines 1147–1175`): `sliceProjProd`,
    `liftedCouplingSet`, `liftedProbPlan`,
    `exists_subseq_tendsto_liftedProbPlan_mem_liftedCouplingSet`.
  - Appendix B Theorem B.4 (`\label{prop:B_SlicedDtoD}`, `lines 1176–1226`): `uniqueLiftSet`,
    `compl_uniqueLiftSet_subset_overlapSet_union`, `measure_uniqueLiftSet_eq_one`,
    `tendsto_liftedProbPlan_of_mem_uniqueLiftSet`, `ae_tendsto_sliceEstDist_of_tendsto`,
    `tendsto_estDist_of_tendsto_weakStar`.
  - Section 3.4 (`lines 529–531`) & Appendix B Corollary B.5 (`lines 1229–1239`):
    `tendsto_estDist_zero_iff_tendsto_weakStar`, `tendsto_countableGeomTruncProb_and_estDist_zero`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2410_12176

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Compact-support moment and coupling helpers -/

private lemma hasFiniteMoment_of_isCompact {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {Ω : Set X} (hΩ : IsCompact Ω) (p : ℝ≥0∞) {μ : Measure X}
    [IsProbabilityMeasure μ] (hsupp : μ Ωᶜ = 0) : TauCeti.HasFiniteMoment p μ := by
  obtain ⟨x⟩ : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨r, hr⟩ := hΩ.isBounded.subset_closedBall x
  have hae : ∀ᵐ y ∂μ, y ∈ Ω := mem_ae_iff.2 hsupp
  exact TauCeti.hasFiniteMoment_def.2 ⟨x, MemLp.of_eNorm_bound (C := ENNReal.ofReal r)
    measurable_edist_right.aestronglyMeasurable ENNReal.ofReal_ne_top
    (hae.mono fun y hy ↦ by
      rw [eNorm_eq_self, edist_comm, edist_dist]
      exact ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.1 (hr hy)))⟩

private lemma isCoupling_compl_prod_eq_zero {X : Type*} [MeasurableSpace X] {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {γ : Measure (X × X)} {μ₁ μ₂ : Measure X}
    (hcoup : TauCeti.IsCoupling γ μ₁ μ₂) (h₁ : μ₁ Aᶜ = 0) (h₂ : μ₂ Bᶜ = 0) :
    γ (A ×ˢ B)ᶜ = 0 := by
  have hm₁ : γ (Prod.fst ⁻¹' Aᶜ) = 0 := by rw [← Measure.fst_apply hA.compl, hcoup.fst_eq, h₁]
  have hm₂ : γ (Prod.snd ⁻¹' Bᶜ) = 0 := by rw [← Measure.snd_apply hB.compl, hcoup.snd_eq, h₂]
  refine measure_mono_null (fun ⟨_, _⟩ hxy ↦ ?_) (measure_union_null hm₁ hm₂)
  rwa [mem_compl_iff, mem_prod, not_and_or] at hxy

private lemma measure_eq_of_countable_compl_null {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {S : Set α} (hS : S.Countable) {m₁ m₂ : Measure α}
    (hm₁ : m₁ Sᶜ = 0) (hm₂ : m₂ Sᶜ = 0) (hsing : ∀ z ∈ S, m₁ {z} = m₂ {z}) : m₁ = m₂ := by
  classical
  have : Countable ↥S := hS.to_subtype
  have hsplit : ∀ m : Measure α, m Sᶜ = 0 → ∀ B : Set α, MeasurableSet B →
      m B = ∑' z : ↥S, if z.1 ∈ B then m {z.1} else 0 := fun m hm B hB ↦ by
    conv_lhs => rw [← inter_union_sdiff B S]
    rw [measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
      (hB.diff hS.measurableSet), measure_mono_null (sdiff_subset_compl B S) hm, add_zero]
    have hcov : B ∩ S = ⋃ z : ↥S, B ∩ {z.1} := by
      ext w; simp only [mem_inter_iff, mem_iUnion, Subtype.exists, mem_singleton_iff]
      exact ⟨fun ⟨hwB, hwS⟩ ↦ ⟨w, hwS, hwB, rfl⟩, fun ⟨z, hzS, hwB, hzw⟩ ↦ ⟨hwB, hzw ▸ hzS⟩⟩
    rw [hcov, measure_iUnion]
    · refine tsum_congr fun z ↦ ?_
      split_ifs with hzB
      · rw [inter_eq_right.2 (singleton_subset_iff.2 hzB)]
      · rw [eq_empty_iff_forall_notMem.2 (fun _ hw ↦ hzB (hw.2 ▸ hw.1) : ∀ w, w ∉ B ∩ {z.1}),
          measure_empty]
    · exact fun i j hij ↦ Set.disjoint_left.2 fun _ hi hj ↦ hij (Subtype.ext (hi.2.symm.trans hj.2))
    · exact fun z ↦ hB.inter (measurableSet_singleton z.1)
  ext B hB; rw [hsplit m₁ hm₁ B hB, hsplit m₂ hm₂ B hB]
  exact tsum_congr fun z ↦ by split_ifs with hzB; exacts [hsing z.1 z.2, rfl]

private lemma tendsto_of_tendsto_rpow {f : ℕ → ℝ} {L p : ℝ} (hp : 0 < p) (hf : ∀ n, 0 ≤ f n)
    (hL : 0 ≤ L) (ht : Tendsto (fun n ↦ f n ^ p) atTop (𝓝 (L ^ p))) : Tendsto f atTop (𝓝 L) := by
  have hcancel : ∀ x : ℝ, 0 ≤ x → (x ^ p) ^ (1 / p) = x := fun x hx ↦ by
    rw [← Real.rpow_mul hx, mul_one_div_cancel hp.ne', Real.rpow_one]
  simpa only [Function.comp_def, hcancel _ (hf _), hcancel L hL] using
    ((Real.continuous_rpow_const (one_div_nonneg.2 hp.le)).tendsto (L ^ p)).comp ht

/-! ### 2. Weak* continuity of 1D projections and 1D optimal plans -/

/-- Bundled `ProbabilityMeasure` slice $\theta_\# \mu$ along $\theta \in \mathbb{S}^{d-1}$. -/
def thetaSliceProb {d : ℕ} (θ : UnitSphere d) (μ : ProbabilityMeasure (EuclideanVec d)) :
    ProbabilityMeasure ℝ := μ.map (sliceProj θ)

theorem thetaSliceProb_def {d : ℕ} (θ : UnitSphere d) (μ : ProbabilityMeasure (EuclideanVec d)) :
    thetaSliceProb θ μ = μ.map (sliceProj θ) := by rw [thetaSliceProb]

@[simp] theorem thetaSliceProb_toMeasure {d : ℕ} (θ : UnitSphere d)
    (μ : ProbabilityMeasure (EuclideanVec d)) :
    (thetaSliceProb θ μ : Measure ℝ) = thetaSlice θ μ.toMeasure := by
  rw [thetaSliceProb, ProbabilityMeasure.toMeasure_map, thetaSlice_def]

/-- If $\mu$ vanishes outside compact $\Omega \subseteq \mathbb{R}^d$, then $\theta_\# \mu$
vanishes outside the compact image $\theta \cdot \Omega \subseteq \mathbb{R}$. -/
theorem thetaSliceProb_compl_image_eq_zero {d : ℕ} {Ω : Set (EuclideanVec d)} (hΩ : IsCompact Ω)
    (θ : UnitSphere d) {μ : ProbabilityMeasure (EuclideanVec d)} (hsupp : μ.toMeasure Ωᶜ = 0) :
    (thetaSliceProb θ μ).toMeasure (sliceProj θ '' Ω)ᶜ = 0 := by
  have hsub : sliceProj θ ⁻¹' (sliceProj θ '' Ω)ᶜ ⊆ Ωᶜ := fun _ hx hxΩ ↦ hx (mem_image_of_mem _ hxΩ)
  rw [thetaSliceProb_toMeasure,
    thetaSlice_apply θ _ (hΩ.image (continuous_sliceProj θ)).isClosed.measurableSet.compl]
  exact measure_mono_null hsub hsupp

/-- Weak* convergence $\mu_n \rightharpoonup^* \mu$ on $\mathbb{R}^d$ implies weak* convergence
$\theta_\# \mu_n \rightharpoonup^* \theta_\# \mu$ on $\mathbb{R}$ for every
$\theta \in \mathbb{S}^{d-1}$. -/
theorem tendsto_thetaSliceProb_of_tendsto {d : ℕ} (θ : UnitSphere d)
    {μs : ℕ → ProbabilityMeasure (EuclideanVec d)} {μ : ProbabilityMeasure (EuclideanVec d)}
    (hconv : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun n ↦ thetaSliceProb θ (μs n)) atTop (𝓝 (thetaSliceProb θ μ)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ hconv (continuous_sliceProj θ)

/-- Bundled `ProbabilityMeasure` 1D optimal plan $\Lambda_\theta^{\mu^1, \mu^2}$. -/
def oneDimOptProbPlan {d : ℕ} (θ : UnitSphere d)
    (μ₁ μ₂ : ProbabilityMeasure (EuclideanVec d)) : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨oneDimOptPlan θ μ₁.toMeasure μ₂.toMeasure, isProbabilityMeasure_oneDimOptPlan θ _ _⟩

theorem oneDimOptProbPlan_def {d : ℕ} (θ : UnitSphere d)
    (μ₁ μ₂ : ProbabilityMeasure (EuclideanVec d)) : oneDimOptProbPlan θ μ₁ μ₂ =
      ⟨oneDimOptPlan θ μ₁.toMeasure μ₂.toMeasure, isProbabilityMeasure_oneDimOptPlan θ _ _⟩ := by
  rw [oneDimOptProbPlan]

@[simp] theorem oneDimOptProbPlan_toMeasure {d : ℕ} (θ : UnitSphere d)
    (μ₁ μ₂ : ProbabilityMeasure (EuclideanVec d)) :
    (oneDimOptProbPlan θ μ₁ μ₂ : Measure (ℝ × ℝ)) = oneDimOptPlan θ μ₁.toMeasure μ₂.toMeasure := by
  rw [oneDimOptProbPlan, ProbabilityMeasure.coe_mk]

/-- For probability measures $\mu_n^i \rightharpoonup^* \mu^i$ ($i = 1, 2$) concentrated on a
common compact set $\Omega \subseteq \mathbb{R}^d$ and any $\theta \in \mathbb{S}^{d-1}$, the
one-dimensional optimal plans satisfy $\Lambda_\theta^{\mu_n^1, \mu_n^2} \rightharpoonup^*
\Lambda_\theta^{\mu^1, \mu^2}$. -/
theorem tendsto_oneDimOptProbPlan_of_tendsto {d : ℕ} {Ω : Set (EuclideanVec d)} (hΩ : IsCompact Ω)
    (θ : UnitSphere d) {μ₁s μ₂s : ℕ → ProbabilityMeasure (EuclideanVec d)}
    {μ₁ μ₂ : ProbabilityMeasure (EuclideanVec d)}
    (hconv₁ : Tendsto μ₁s atTop (𝓝 μ₁)) (hconv₂ : Tendsto μ₂s atTop (𝓝 μ₂))
    (hsupp₁_s : ∀ n, (μ₁s n).toMeasure Ωᶜ = 0) (hsupp₂_s : ∀ n, (μ₂s n).toMeasure Ωᶜ = 0)
    (hsupp₁ : μ₁.toMeasure Ωᶜ = 0) (hsupp₂ : μ₂.toMeasure Ωᶜ = 0) :
    Tendsto (fun n ↦ oneDimOptProbPlan θ (μ₁s n) (μ₂s n))
      atTop (𝓝 (oneDimOptProbPlan θ μ₁ μ₂)) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hopt_k : ∀ k, TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))
      (oneDimOptProbPlan θ (μ₁s (ns k)) (μ₂s (ns k))).toMeasure
      (thetaSliceProb θ (μ₁s (ns k))).toMeasure (thetaSliceProb θ (μ₂s (ns k))).toMeasure := by
    intro k; rw [oneDimOptProbPlan_toMeasure, thetaSliceProb_toMeasure, thetaSliceProb_toMeasure,
      oneDimOptPlan_def]
    exact Measure.isOptimalCoupling_quantileCoupling _ _ (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨γ, φ, _, hγ_conv, hγ_opt, -⟩ :=
    exists_subseq_tendsto_isOptimalCoupling_of_isCompact (hΩ.image (continuous_sliceProj θ))
      (by norm_num : (1 : ℝ) ≤ 2) ((tendsto_thetaSliceProb_of_tendsto θ hconv₁).comp hns)
      ((tendsto_thetaSliceProb_of_tendsto θ hconv₂).comp hns)
      (fun k ↦ thetaSliceProb_compl_image_eq_zero hΩ θ (hsupp₁_s (ns k)))
      (fun k ↦ thetaSliceProb_compl_image_eq_zero hΩ θ (hsupp₂_s (ns k)))
      (thetaSliceProb_compl_image_eq_zero hΩ θ hsupp₁)
      (thetaSliceProb_compl_image_eq_zero hΩ θ hsupp₂) hopt_k
  have hγ_eq : γ.toMeasure = oneDimOptPlan θ μ₁.toMeasure μ₂.toMeasure :=
    (existsUnique_isOptimalCoupling_thetaSlice θ (by norm_num : (1 : ℝ) < 2) _ _
      (hasFiniteMoment_of_isCompact hΩ (ENNReal.ofReal (2 : ℝ)) hsupp₁)
      (hasFiniteMoment_of_isCompact hΩ (ENNReal.ofReal (2 : ℝ)) hsupp₂)).2 γ.toMeasure
      (by simpa only [thetaSliceProb_toMeasure] using hγ_opt)
  exact ⟨φ, (ProbabilityMeasure.toMeasure_injective
    (hγ_eq.trans (oneDimOptProbPlan_toMeasure _ _ _).symm)) ▸ hγ_conv⟩

/-! ### 3. Subsequential weak* convergence of lifted plans -/

/-- Paired projection $(\theta \times \theta)(x, y) := (\theta \cdot x, \theta \cdot y)$. -/
def sliceProjProd {d : ℕ} (θ : UnitSphere d) (z : EuclideanVec d × EuclideanVec d) : ℝ × ℝ :=
  (sliceProj θ z.1, sliceProj θ z.2)

theorem sliceProjProd_def {d : ℕ} (θ : UnitSphere d) (z : EuclideanVec d × EuclideanVec d) :
    sliceProjProd θ z = (sliceProj θ z.1, sliceProj θ z.2) := by rw [sliceProjProd]

private lemma sliceProjProd_eq_prodMap {d : ℕ} (θ : UnitSphere d) :
    sliceProjProd θ = Prod.map (sliceProj θ) (sliceProj θ) := by
  ext ⟨x, y⟩ <;> rw [sliceProjProd] <;> rfl

theorem continuous_sliceProjProd {d : ℕ} (θ : UnitSphere d) : Continuous (sliceProjProd θ) :=
  ((continuous_sliceProj θ).comp continuous_fst).prodMk
    ((continuous_sliceProj θ).comp continuous_snd)

@[fun_prop] theorem measurable_sliceProjProd {d : ℕ} (θ : UnitSphere d) :
    Measurable (sliceProjProd θ) := (continuous_sliceProjProd θ).measurable

/-- Coupling fiber $\Gamma(\mu^1, \mu^2; \Lambda_\theta^{\mu^1, \mu^2}) :=
\{\gamma \in \Gamma(\mu^1, \mu^2) : (\theta \times \theta)_\# \gamma =
\Lambda_\theta^{\mu^1, \mu^2}\}$. -/
def liftedCouplingSet {d : ℕ} (θ : UnitSphere d) (μ₁ μ₂ : Measure (EuclideanVec d)) :
    Set (Measure (EuclideanVec d × EuclideanVec d)) :=
  {γ | TauCeti.IsCoupling γ μ₁ μ₂ ∧ γ.map (sliceProjProd θ) = oneDimOptPlan θ μ₁ μ₂}

theorem liftedCouplingSet_def {d : ℕ} (θ : UnitSphere d) (μ₁ μ₂ : Measure (EuclideanVec d)) :
    liftedCouplingSet θ μ₁ μ₂ =
      {γ | TauCeti.IsCoupling γ μ₁ μ₂ ∧ γ.map (sliceProjProd θ) = oneDimOptPlan θ μ₁ μ₂} := by
  rw [liftedCouplingSet]

@[simp] theorem mem_liftedCouplingSet_iff {d : ℕ} {θ : UnitSphere d}
    {μ₁ μ₂ : Measure (EuclideanVec d)} {γ : Measure (EuclideanVec d × EuclideanVec d)} :
    γ ∈ liftedCouplingSet θ μ₁ μ₂ ↔
      TauCeti.IsCoupling γ μ₁ μ₂ ∧ γ.map (sliceProjProd θ) = oneDimOptPlan θ μ₁ μ₂ := by
  rw [liftedCouplingSet, Set.mem_ofPred_eq]

/-- Every lifted plan $\gamma_\theta^{\mu^1, \mu^2}$ between discrete probability measures lies in
`liftedCouplingSet θ μ₁ μ₂`. -/
theorem liftedPlan_mem_liftedCouplingSet {d : ℕ} (θ : UnitSphere d)
    {μ₁ μ₂ : Measure (EuclideanVec d)} (hμ₁ : IsDiscreteProbMeasure μ₁)
    (hμ₂ : IsDiscreteProbMeasure μ₂) : liftedPlan θ μ₁ μ₂ ∈ liftedCouplingSet θ μ₁ μ₂ := by
  rw [mem_liftedCouplingSet_iff, sliceProjProd_eq_prodMap]
  exact ⟨isCoupling_liftedPlan θ hμ₁ hμ₂, map_sliceProj_prod_liftedPlan θ hμ₁ hμ₂⟩

/-- Bundled `ProbabilityMeasure` lifted plan $\gamma_\theta^{\mu^1, \mu^2}$. -/
def liftedProbPlan {d : ℕ} (θ : UnitSphere d) {μ₁ μ₂ : Measure (EuclideanVec d)}
    (hμ₁ : IsDiscreteProbMeasure μ₁) (hμ₂ : IsDiscreteProbMeasure μ₂) :
    ProbabilityMeasure (EuclideanVec d × EuclideanVec d) :=
  let := hμ₁.isProbabilityMeasure
  ⟨liftedPlan θ μ₁ μ₂, (isCoupling_liftedPlan θ hμ₁ hμ₂).isProbabilityMeasure⟩

@[simp] theorem liftedProbPlan_toMeasure {d : ℕ} (θ : UnitSphere d)
    {μ₁ μ₂ : Measure (EuclideanVec d)} (hμ₁ : IsDiscreteProbMeasure μ₁)
    (hμ₂ : IsDiscreteProbMeasure μ₂) :
    (liftedProbPlan θ hμ₁ hμ₂ : Measure (EuclideanVec d × EuclideanVec d)) =
      liftedPlan θ μ₁ μ₂ := by rw [liftedProbPlan, ProbabilityMeasure.coe_mk]

/-- For discrete probability measures $\mu_n^1 \rightharpoonup^* \mu^1$ and
$\mu_n^2 \rightharpoonup^* \mu^2$ concentrated on compact $\Omega \subseteq \mathbb{R}^d$, the
lifted plans $(\gamma_\theta^{\mu_n^1, \mu_n^2})_{n \in \mathbb{N}}$ admit a weakly convergent
subsequence whose limit lies in $\Gamma(\mu^1, \mu^2; \Lambda_\theta^{\mu^1, \mu^2})$ and is
concentrated on $\Omega \times \Omega$. -/
theorem exists_subseq_tendsto_liftedProbPlan_mem_liftedCouplingSet
    {d : ℕ} {Ω : Set (EuclideanVec d)} (hΩ : IsCompact Ω) (θ : UnitSphere d)
    {μ₁s μ₂s : ℕ → ProbabilityMeasure (EuclideanVec d)}
    {μ₁ μ₂ : ProbabilityMeasure (EuclideanVec d)}
    (hμ₁s : ∀ n, IsDiscreteProbMeasure (μ₁s n).toMeasure)
    (hμ₂s : ∀ n, IsDiscreteProbMeasure (μ₂s n).toMeasure)
    (hconv₁ : Tendsto μ₁s atTop (𝓝 μ₁)) (hconv₂ : Tendsto μ₂s atTop (𝓝 μ₂))
    (hsupp₁_s : ∀ n, (μ₁s n).toMeasure Ωᶜ = 0) (hsupp₂_s : ∀ n, (μ₂s n).toMeasure Ωᶜ = 0)
    (hsupp₁ : μ₁.toMeasure Ωᶜ = 0) (hsupp₂ : μ₂.toMeasure Ωᶜ = 0) :
    ∃ (γ : ProbabilityMeasure (EuclideanVec d × EuclideanVec d)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ liftedProbPlan θ (hμ₁s (φ k)) (hμ₂s (φ k))) atTop (𝓝 γ) ∧
      γ.toMeasure ∈ liftedCouplingSet θ μ₁.toMeasure μ₂.toMeasure ∧ γ.toMeasure (Ω ×ˢ Ω)ᶜ = 0 := by
  let πs : ℕ → ProbabilityMeasure _ := fun n ↦ liftedProbPlan θ (hμ₁s n) (hμ₂s n)
  have ht₁ : ∃ s ∈ (atTop : Filter ℕ), IsTightMeasureSet ((fun n ↦ (μ₁s n).toMeasure) '' s) :=
    ⟨univ, univ_mem, (TauCeti.isTightMeasureSet_range_of_tendsto hconv₁).subset
      (by rintro - ⟨n, -, rfl⟩; exact ⟨n, rfl⟩)⟩
  have ht₂ : ∃ s ∈ (atTop : Filter ℕ), IsTightMeasureSet ((fun n ↦ (μ₂s n).toMeasure) '' s) :=
    ⟨univ, univ_mem, (TauCeti.isTightMeasureSet_range_of_tendsto hconv₂).subset
      (by rintro - ⟨n, -, rfl⟩; exact ⟨n, rfl⟩)⟩
  obtain ⟨_, γ, hne, hle, hUtend, hγ_coup⟩ :=
    TauCeti.exists_isCoupling_tendsto_of_isTightMeasureSet (πs := πs) ht₁ ht₂ hconv₁ hconv₂
      (Eventually.of_forall fun n ↦ isCoupling_liftedPlan θ (hμ₁s n) (hμ₂s n))
  have := hne
  obtain ⟨φ, hφ, hφ_conv⟩ := (hUtend.mapClusterPt.mono hle).tendsto_subseq
  have hmap₁ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hφ_conv
    (continuous_sliceProjProd θ)
  have hmap_eq : ∀ k, (πs (φ k)).map (sliceProjProd θ) =
      oneDimOptProbPlan θ (μ₁s (φ k)) (μ₂s (φ k)) := fun k ↦
    ProbabilityMeasure.toMeasure_injective <| by
      rw [ProbabilityMeasure.toMeasure_map, liftedProbPlan_toMeasure, sliceProjProd_eq_prodMap,
        map_sliceProj_prod_liftedPlan θ (hμ₁s (φ k)) (hμ₂s (φ k)), oneDimOptProbPlan_toMeasure]
  have hlim_eq : γ.map (sliceProjProd θ) = oneDimOptProbPlan θ μ₁ μ₂ := tendsto_nhds_unique hmap₁ <|
    by simpa only [Function.comp_def, hmap_eq] using (tendsto_oneDimOptProbPlan_of_tendsto hΩ θ
      hconv₁ hconv₂ hsupp₁_s hsupp₂_s hsupp₁ hsupp₂).comp hφ.tendsto_atTop
  have hγ_map : γ.toMeasure.map (sliceProjProd θ) = oneDimOptPlan θ μ₁.toMeasure μ₂.toMeasure := by
    simpa only [ProbabilityMeasure.toMeasure_map, oneDimOptProbPlan_toMeasure] using
      congrArg ProbabilityMeasure.toMeasure hlim_eq
  exact ⟨γ, φ, hφ, hφ_conv, ⟨hγ_coup, hγ_map⟩, isCoupling_compl_prod_eq_zero
    hΩ.isClosed.measurableSet hΩ.isClosed.measurableSet hγ_coup hsupp₁ hsupp₂⟩

/-! ### 4. Almost-sure lift uniqueness and weak* continuity of EST -/

/-- Set $S(\mu^1, \mu^2) := \{\theta \in \mathbb{S}^{d-1} :
\Gamma(\mu^1, \mu^2; \Lambda_\theta^{\mu^1, \mu^2}) = \{\gamma_\theta^{\mu^1, \mu^2}\}\}$ of
directions along which $\Lambda_\theta^{\mu^1, \mu^2}$ admits a unique lift in
$\Gamma(\mu^1, \mu^2)$. -/
def uniqueLiftSet {d : ℕ} (μ₁ μ₂ : Measure (EuclideanVec d)) : Set (UnitSphere d) :=
  {θ | liftedCouplingSet θ μ₁ μ₂ = {liftedPlan θ μ₁ μ₂}}

theorem uniqueLiftSet_def {d : ℕ} (μ₁ μ₂ : Measure (EuclideanVec d)) :
    uniqueLiftSet μ₁ μ₂ = {θ | liftedCouplingSet θ μ₁ μ₂ = {liftedPlan θ μ₁ μ₂}} := by
  rw [uniqueLiftSet]

@[simp] theorem mem_uniqueLiftSet_iff {d : ℕ} {μ₁ μ₂ : Measure (EuclideanVec d)}
    {θ : UnitSphere d} :
    θ ∈ uniqueLiftSet μ₁ μ₂ ↔ liftedCouplingSet θ μ₁ μ₂ = {liftedPlan θ μ₁ μ₂} := by
  rw [uniqueLiftSet, Set.mem_ofPred_eq]

/-- For discrete probability measures $\mu^1, \mu^2$, every direction outside $S(\mu^1, \mu^2)$
belongs to $S_{\mu^1} \cup S_{\mu^2}$. -/
theorem compl_uniqueLiftSet_subset_overlapSet_union {d : ℕ} {μ₁ μ₂ : Measure (EuclideanVec d)}
    (hμ₁ : IsDiscreteProbMeasure μ₁) (hμ₂ : IsDiscreteProbMeasure μ₂) :
    (uniqueLiftSet μ₁ μ₂)ᶜ ⊆ overlapSet μ₁ ∪ overlapSet μ₂ := by
  have := hμ₁.isProbabilityMeasure; have := hμ₂.isProbabilityMeasure
  intro θ hθ_not_uniq; by_contra hθ_no_ov
  have hθ₁ : θ ∉ overlapSet μ₁ := fun h ↦ hθ_no_ov (Or.inl h)
  have hθ₂ : θ ∉ overlapSet μ₂ := fun h ↦ hθ_no_ov (Or.inr h)
  apply hθ_not_uniq; rw [mem_uniqueLiftSet_iff]
  refine Subset.antisymm (fun γ hγ ↦ mem_singleton_iff.2 ?_)
    (singleton_subset_iff.2 (liftedPlan_mem_liftedCouplingSet θ hμ₁ hμ₂))
  rcases mem_liftedCouplingSet_iff.1 hγ with ⟨hcoup, hmap⟩
  let S : Set (EuclideanVec d × EuclideanVec d) := atomSupport μ₁ ×ˢ atomSupport μ₂
  have hS_cnt : S.Countable := hμ₁.countable_atomSupport.prod hμ₂.countable_atomSupport
  have hγ_null : γ Sᶜ = 0 := isCoupling_compl_prod_eq_zero hμ₁.countable_atomSupport.measurableSet
    hμ₂.countable_atomSupport.measurableSet hcoup
    hμ₁.measure_compl_atomSupport hμ₂.measure_compl_atomSupport
  have hlift_null : liftedPlan θ μ₁ μ₂ Sᶜ = 0 := isCoupling_compl_prod_eq_zero
    hμ₁.countable_atomSupport.measurableSet hμ₂.countable_atomSupport.measurableSet
    (isCoupling_liftedPlan θ hμ₁ hμ₂) hμ₁.measure_compl_atomSupport hμ₂.measure_compl_atomSupport
  refine measure_eq_of_countable_compl_null hS_cnt hγ_null hlift_null ?_
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  let P := sliceProjProd θ ⁻¹' {(sliceProj θ a, sliceProj θ b)}
  have hPS : P ∩ S = {(a, b)} := by
    ext ⟨x, y⟩; simp only [P, S, mem_inter_iff, mem_preimage, sliceProjProd_def, mem_singleton_iff,
      Prod.mk.injEq, mem_prod]
    refine ⟨fun ⟨⟨hx_p, hy_p⟩, hxS, hyS⟩ ↦ ⟨?_, ?_⟩,
      fun ⟨hxa, hyb⟩ ↦ ⟨⟨hxa ▸ rfl, hyb ▸ rfl⟩, hxa ▸ ha, hyb ▸ hb⟩⟩
    · by_contra hxa; exact hθ₁ (mem_overlapSet_iff.2 ⟨x, hxS, a, ha, hxa, hx_p⟩)
    · by_contra hyb; exact hθ₂ (mem_overlapSet_iff.2 ⟨y, hyS, b, hb, hyb, hy_p⟩)
  have hγP : γ P = γ {(a, b)} := by
    conv_lhs => rw [← inter_union_sdiff P S]
    rw [measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
      (((measurableSet_singleton _).preimage (measurable_sliceProjProd θ)).diff
        hS_cnt.measurableSet), measure_mono_null (sdiff_subset_compl P S) hγ_null, add_zero, hPS]
  have ha_ne : atomMass μ₁ a ≠ 0 := mem_atomSupport_iff.1 ha
  have hb_ne : atomMass μ₂ b ≠ 0 := mem_atomSupport_iff.1 hb
  have hlw : liftedWeight θ μ₁ μ₂ a b =
      (oneDimOptPlan θ μ₁ μ₂).real {(sliceProj θ a, sliceProj θ b)} := by
    rw [liftedWeight_def]; split_ifs with hab
    · rw [fiberMass_eq_atomMass_of_notMem_overlapSet hμ₁ hθ₁ ha,
        fiberMass_eq_atomMass_of_notMem_overlapSet hμ₂ hθ₂ hb,
        div_self (mul_ne_zero ha_ne hb_ne), one_mul]
    · exact False.elim (hab ⟨ha_ne, hb_ne⟩)
  rw [← hγP, ← Measure.map_apply (measurable_sliceProjProd θ) (measurableSet_singleton _), hmap,
    liftedPlan_singleton, hlw, ofReal_measureReal]

theorem measure_uniqueLiftSet_compl_eq_zero {d : ℕ} {μ₁ μ₂ : Measure (EuclideanVec d)}
    (hμ₁ : IsDiscreteProbMeasure μ₁) (hμ₂ : IsDiscreteProbMeasure μ₂) {σ : Measure (UnitSphere d)}
    (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d)) :
    σ (uniqueLiftSet μ₁ μ₂)ᶜ = 0 :=
  measure_mono_null (compl_uniqueLiftSet_subset_overlapSet_union hμ₁ hμ₂)
    (measure_union_null (measure_overlapSet_eq_zero hμ₁ hσ) (measure_overlapSet_eq_zero hμ₂ hσ))

/-- For any probability measure $\sigma \in \mathcal{P}(\mathbb{S}^{d-1})$ with
$\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$ and discrete probability measures $\mu^1, \mu^2$,
$\sigma(S(\mu^1, \mu^2)) = 1$. -/
theorem measure_uniqueLiftSet_eq_one {d : ℕ} {μ₁ μ₂ : Measure (EuclideanVec d)}
    (hμ₁ : IsDiscreteProbMeasure μ₁) (hμ₂ : IsDiscreteProbMeasure μ₂) {σ : Measure (UnitSphere d)}
    [IsProbabilityMeasure σ] (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d)) :
    σ (uniqueLiftSet μ₁ μ₂) = 1 := by
  refine le_antisymm prob_le_one <| calc
    (1 : ℝ≥0∞) = σ (uniqueLiftSet μ₁ μ₂ ∪ (uniqueLiftSet μ₁ μ₂)ᶜ) := by
      rw [union_compl_self, measure_univ]
    _ ≤ σ (uniqueLiftSet μ₁ μ₂) + σ (uniqueLiftSet μ₁ μ₂)ᶜ := measure_union_le _ _
    _ = σ (uniqueLiftSet μ₁ μ₂) := by rw [measure_uniqueLiftSet_compl_eq_zero hμ₁ hμ₂ hσ, add_zero]

private lemma exists_clamped_dist_bcf {d : ℕ} {Ω : Set (EuclideanVec d)} (hΩ : IsCompact Ω)
    {p : ℝ} (hp : 0 < p) :
    ∃ (M : ℝ) (g : BoundedContinuousFunction (EuclideanVec d × EuclideanVec d) ℝ),
      ∀ (θ : UnitSphere d) {ν₁ ν₂ : Measure (EuclideanVec d)},
        IsDiscreteProbMeasure ν₁ → IsDiscreteProbMeasure ν₂ → ν₁ Ωᶜ = 0 → ν₂ Ωᶜ = 0 →
          sliceEstDist p θ ν₁ ν₂ ^ p = ∫ z, g z ∂(liftedPlan θ ν₁ ν₂) ∧
          sliceEstDist p θ ν₁ ν₂ ^ p ≤ M := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 hΩ.isBounded
  let M : ℝ := max C 0 ^ p
  have hM0 : 0 ≤ M := Real.rpow_nonneg (le_max_right C 0) p
  have hcont : Continuous (fun z : EuclideanVec d × EuclideanVec d ↦ min (dist z.1 z.2 ^ p) M) :=
    ((continuous_fst.dist continuous_snd).rpow_const fun _ ↦ Or.inr hp.le).min continuous_const
  let g : BoundedContinuousFunction (EuclideanVec d × EuclideanVec d) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ min (dist z.1 z.2 ^ p) M) hcont M
      fun _ ↦ by
        rw [Real.norm_of_nonneg (le_min (Real.rpow_nonneg dist_nonneg p) hM0)]
        exact min_le_right _ _
  refine ⟨M, g, fun θ {ν₁ ν₂} hν₁ hν₂ h₁ h₂ ↦ ?_⟩
  have := hν₁.isProbabilityMeasure; have := (isCoupling_liftedPlan θ hν₁ hν₂).isProbabilityMeasure
  have hg_nn : ∀ z, 0 ≤ g z := fun _ ↦ le_min (Real.rpow_nonneg dist_nonneg p) hM0
  have hae_eq : ∀ᵐ z ∂(liftedPlan θ ν₁ ν₂), edist z.1 z.2 ^ p = ENNReal.ofReal (g z) := by
    filter_upwards [mem_ae_iff.2 (isCoupling_compl_prod_eq_zero hΩ.isClosed.measurableSet
      hΩ.isClosed.measurableSet (isCoupling_liftedPlan θ hν₁ hν₂) h₁ h₂)] with z hz
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le]
    exact congrArg ENNReal.ofReal (min_eq_left
      (Real.rpow_le_rpow dist_nonneg ((hC hz.1 hz.2).trans (le_max_left C 0)) hp.le)).symm
  have hval : sliceEstDist p θ ν₁ ν₂ ^ p = ∫ z, g z ∂(liftedPlan θ ν₁ ν₂) := by
    rw [sliceEstDist_def, ENNReal.toReal_rpow, sliceEstEDist_rpow hp, lintegral_congr_ae hae_eq,
      ← ofReal_integral_eq_lintegral_ofReal (g.integrable _) (Eventually.of_forall hg_nn),
      ENNReal.toReal_ofReal (integral_nonneg hg_nn)]
  exact ⟨hval, hval.trans_le <| (integral_mono (g.integrable _) (integrable_const M)
    fun _ ↦ min_le_right _ _).trans_eq (by simp)⟩

/-- Full-sequence weak* convergence $\gamma_\theta^{\mu_n^1, \mu_n^2} \rightharpoonup^*
\gamma_\theta^{\mu^1, \mu^2}$ along any direction $\theta \in S(\mu^1, \mu^2)$ of unique lift. -/
theorem tendsto_liftedProbPlan_of_mem_uniqueLiftSet {d : ℕ} {Ω : Set (EuclideanVec d)}
    (hΩ : IsCompact Ω) {μ₁s μ₂s : ℕ → ProbabilityMeasure (EuclideanVec d)}
    {μ₁ μ₂ : ProbabilityMeasure (EuclideanVec d)}
    (hμ₁s : ∀ n, IsDiscreteProbMeasure (μ₁s n).toMeasure)
    (hμ₂s : ∀ n, IsDiscreteProbMeasure (μ₂s n).toMeasure)
    (hμ₁ : IsDiscreteProbMeasure μ₁.toMeasure) (hμ₂ : IsDiscreteProbMeasure μ₂.toMeasure)
    (hconv₁ : Tendsto μ₁s atTop (𝓝 μ₁)) (hconv₂ : Tendsto μ₂s atTop (𝓝 μ₂))
    (hsupp₁_s : ∀ n, (μ₁s n).toMeasure Ωᶜ = 0) (hsupp₂_s : ∀ n, (μ₂s n).toMeasure Ωᶜ = 0)
    (hsupp₁ : μ₁.toMeasure Ωᶜ = 0) (hsupp₂ : μ₂.toMeasure Ωᶜ = 0)
    {θ : UnitSphere d} (hθ : θ ∈ uniqueLiftSet μ₁.toMeasure μ₂.toMeasure) :
    Tendsto (fun n ↦ liftedProbPlan θ (hμ₁s n) (hμ₂s n))
      atTop (𝓝 (liftedProbPlan θ hμ₁ hμ₂)) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨γ, φ, _, hγ_conv, hγ_mem, -⟩ :=
    exists_subseq_tendsto_liftedProbPlan_mem_liftedCouplingSet hΩ θ
      (fun k ↦ hμ₁s (ns k)) (fun k ↦ hμ₂s (ns k)) (hconv₁.comp hns) (hconv₂.comp hns)
      (fun k ↦ hsupp₁_s (ns k)) (fun k ↦ hsupp₂_s (ns k)) hsupp₁ hsupp₂
  rw [mem_uniqueLiftSet_iff] at hθ
  exact ⟨φ, (ProbabilityMeasure.toMeasure_injective
    ((mem_singleton_iff.1 (hθ ▸ hγ_mem)).trans (liftedProbPlan_toMeasure _ _ _).symm)) ▸ hγ_conv⟩

/-- For $0 < p < \infty$, $\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$, and discrete probability
measures $\mu_n^1 \rightharpoonup^* \mu^1$ and $\mu_n^2 \rightharpoonup^* \mu^2$ concentrated on
compact $\Omega \subseteq \mathbb{R}^d$, the directional costs satisfy
$\mathcal{D}_p(\mu_n^1, \mu_n^2; \theta) \to \mathcal{D}_p(\mu^1, \mu^2; \theta)$ for
$\sigma$-almost every $\theta \in \mathbb{S}^{d-1}$. -/
theorem ae_tendsto_sliceEstDist_of_tendsto {d : ℕ} {Ω : Set (EuclideanVec d)} (hΩ : IsCompact Ω)
    {p : ℝ} (hp : 0 < p) {σ : Measure (UnitSphere d)}
    (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d))
    {μ₁s μ₂s : ℕ → ProbabilityMeasure (EuclideanVec d)}
    {μ₁ μ₂ : ProbabilityMeasure (EuclideanVec d)}
    (hμ₁s : ∀ n, IsDiscreteProbMeasure (μ₁s n).toMeasure)
    (hμ₂s : ∀ n, IsDiscreteProbMeasure (μ₂s n).toMeasure)
    (hμ₁ : IsDiscreteProbMeasure μ₁.toMeasure) (hμ₂ : IsDiscreteProbMeasure μ₂.toMeasure)
    (hconv₁ : Tendsto μ₁s atTop (𝓝 μ₁)) (hconv₂ : Tendsto μ₂s atTop (𝓝 μ₂))
    (hsupp₁_s : ∀ n, (μ₁s n).toMeasure Ωᶜ = 0) (hsupp₂_s : ∀ n, (μ₂s n).toMeasure Ωᶜ = 0)
    (hsupp₁ : μ₁.toMeasure Ωᶜ = 0) (hsupp₂ : μ₂.toMeasure Ωᶜ = 0) :
    ∀ᵐ θ ∂σ, Tendsto (fun n ↦ sliceEstDist p θ (μ₁s n).toMeasure (μ₂s n).toMeasure)
      atTop (𝓝 (sliceEstDist p θ μ₁.toMeasure μ₂.toMeasure)) := by
  obtain ⟨_, g, hg⟩ := exists_clamped_dist_bcf hΩ hp
  filter_upwards [mem_ae_iff.2 (measure_uniqueLiftSet_compl_eq_zero hμ₁ hμ₂ hσ)] with θ hθ
  have hplan := tendsto_liftedProbPlan_of_mem_uniqueLiftSet hΩ hμ₁s hμ₂s hμ₁ hμ₂
    hconv₁ hconv₂ hsupp₁_s hsupp₂_s hsupp₁ hsupp₂ hθ
  refine tendsto_of_tendsto_rpow hp (fun _ ↦ sliceEstDist_nonneg p θ _ _)
    (sliceEstDist_nonneg p θ _ _) ?_
  simpa only [liftedProbPlan_toMeasure, ← (hg θ (hμ₁s _) (hμ₂s _) (hsupp₁_s _) (hsupp₂_s _)).1,
    ← (hg θ hμ₁ hμ₂ hsupp₁ hsupp₂).1] using
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hplan) g

/-- For $0 < p < \infty$, any probability measure $\sigma \in \mathcal{P}(\mathbb{S}^{d-1})$ with
$\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$, and discrete probability measures
$\mu_n^1 \rightharpoonup^* \mu^1$ and $\mu_n^2 \rightharpoonup^* \mu^2$ concentrated on compact
$\Omega \subseteq \mathbb{R}^d$, $\mathcal{D}_p(\mu_n^1, \mu_n^2) \to \mathcal{D}_p(\mu^1, \mu^2)$
as $n \to \infty$. -/
theorem tendsto_estDist_of_tendsto_weakStar {d : ℕ} {Ω : Set (EuclideanVec d)} (hΩ : IsCompact Ω)
    {p : ℝ} (hp : 0 < p) {σ : Measure (UnitSphere d)} [IsProbabilityMeasure σ]
    (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d))
    {μ₁s μ₂s : ℕ → ProbabilityMeasure (EuclideanVec d)}
    {μ₁ μ₂ : ProbabilityMeasure (EuclideanVec d)}
    (hμ₁s : ∀ n, IsDiscreteProbMeasure (μ₁s n).toMeasure)
    (hμ₂s : ∀ n, IsDiscreteProbMeasure (μ₂s n).toMeasure)
    (hμ₁ : IsDiscreteProbMeasure μ₁.toMeasure) (hμ₂ : IsDiscreteProbMeasure μ₂.toMeasure)
    (hconv₁ : Tendsto μ₁s atTop (𝓝 μ₁)) (hconv₂ : Tendsto μ₂s atTop (𝓝 μ₂))
    (hsupp₁_s : ∀ n, (μ₁s n).toMeasure Ωᶜ = 0) (hsupp₂_s : ∀ n, (μ₂s n).toMeasure Ωᶜ = 0)
    (hsupp₁ : μ₁.toMeasure Ωᶜ = 0) (hsupp₂ : μ₂.toMeasure Ωᶜ = 0) :
    Tendsto (fun n ↦ estDist p σ (μ₁s n).toMeasure (μ₂s n).toMeasure)
      atTop (𝓝 (estDist p σ μ₁.toMeasure μ₂.toMeasure)) := by
  obtain ⟨M, _, hg⟩ := exists_clamped_dist_bcf hΩ hp
  have hae := (ae_tendsto_sliceEstDist_of_tendsto hΩ hp hσ hμ₁s hμ₂s hμ₁ hμ₂
    hconv₁ hconv₂ hsupp₁_s hsupp₂_s hsupp₁ hsupp₂).mono fun θ hθ ↦
    ((Real.continuous_rpow_const hp.le).tendsto _).comp hθ
  have hdom : ∀ n, ∀ᵐ θ ∂σ,
      ‖sliceEstDist p θ (μ₁s n).toMeasure (μ₂s n).toMeasure ^ p‖ ≤ M := fun n ↦
    Eventually.of_forall fun θ ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (sliceEstDist_nonneg p θ _ _) p)]
      exact (hg θ (hμ₁s n) (hμ₂s n) (hsupp₁_s n) (hsupp₂_s n)).2
  have hint_tend := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun n ↦ ((measurable_sliceEstDist p (hμ₁s n) (hμ₂s n)).pow_const p).aestronglyMeasurable)
    (integrable_const M) hdom hae
  have heq_n : ∀ n, estDist p σ (μ₁s n).toMeasure (μ₂s n).toMeasure ^ p =
      ∫ θ, sliceEstDist p θ (μ₁s n).toMeasure (μ₂s n).toMeasure ^ p ∂σ := fun n ↦
    estDist_rpow_eq_integral_sliceEstDist hp σ (hμ₁s n) (hμ₂s n)
      (hasFiniteMoment_of_isCompact hΩ _ (hsupp₁_s n))
      (hasFiniteMoment_of_isCompact hΩ _ (hsupp₂_s n))
  have heq_lim := estDist_rpow_eq_integral_sliceEstDist hp σ hμ₁ hμ₂
    (hasFiniteMoment_of_isCompact hΩ _ hsupp₁) (hasFiniteMoment_of_isCompact hΩ _ hsupp₂)
  refine tendsto_of_tendsto_rpow hp (fun _ ↦ estDist_nonneg p σ _ _) (estDist_nonneg p σ _ _) ?_
  simpa only [heq_n, heq_lim] using hint_tend

/-! ### 5. Equivalence of EST discrepancy convergence with weak* convergence -/

private lemma estDist_self_eq_zero_aux {d : ℕ} {p : ℝ} (hp : 0 < p) {σ : Measure (UnitSphere d)}
    (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d)) [IsFiniteMeasure σ]
    {μ : Measure (EuclideanVec d)} (hμ : IsDiscreteProbMeasure μ) : estDist p σ μ μ = 0 := by
  have := hμ.isProbabilityMeasure
  have hae_zero : ∀ᵐ θ ∂σ, sliceEstEDist p θ μ μ ^ p = 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_overlapSet_eq_zero hμ hσ)] with θ hθ
    rw [sliceEstEDist_rpow hp, lintegral_liftedPlan_eq_tsum_atomSupport θ hμ hμ]
    refine tsum_eq_zero_iff.2 fun ⟨⟨x, y⟩, hx, hy⟩ ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp [ENNReal.zero_rpow_of_pos hp]
    · have hplan_zero : oneDimOptPlan θ μ μ {(sliceProj θ x, sliceProj θ y)} = 0 := by
        rw [oneDimOptPlan_def, Measure.quantileCoupling_singleton]
        refine ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 ?_)
        rcases lt_or_gt_of_ne (fun heq ↦ hθ (mem_overlapSet_iff.2 ⟨x, hx, y, hy, hxy, heq⟩))
          with hlt | hgt
        · exact ((min_le_left _ _).trans_eq (cdf_eq_real _ _)).trans
            ((measureReal_mono (Iic_subset_Iio.2 hlt)).trans (le_max_right _ _))
        · exact ((min_le_right _ _).trans_eq (cdf_eq_real _ _)).trans
            ((measureReal_mono (Iic_subset_Iio.2 hgt)).trans (le_max_left _ _))
      have hlw_zero : liftedWeight θ μ μ x y = 0 := by
        rw [liftedWeight_eq_uncond, Measure.real, hplan_zero, ENNReal.toReal_zero, mul_zero]
      simp [hlw_zero]
  have hrpow_zero : estEDist p σ μ μ ^ p = 0 :=
    (estEDist_rpow_eq_lintegral_sliceEstEDist hp σ hμ hμ).trans
      ((lintegral_eq_zero_iff ((measurable_sliceEstEDist p hμ hμ).pow_const p)).2 hae_zero)
  have hedist_zero : estEDist p σ μ μ = 0 := by
    rw [← ENNReal.rpow_one (estEDist p σ μ μ), ← mul_one_div_cancel hp.ne', ENNReal.rpow_mul,
      hrpow_zero, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp)]
  rw [estDist_def, hedist_zero, ENNReal.toReal_zero]

/-- Let $\Omega \subseteq \mathbb{R}^d$ be compact, $1 \le p < \infty$, and
$\sigma \in \mathcal{P}(\mathbb{S}^{d-1})$ with $\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$. For
discrete probability measures $\mu, \mu_n$ concentrated on $\Omega$ (with finite or countably
infinite support), $\mathcal{D}_p(\mu_n, \mu) \to 0$ if and only if $\mu_n \rightharpoonup^* \mu$.
-/
theorem tendsto_estDist_zero_iff_tendsto_weakStar {d : ℕ} {Ω : Set (EuclideanVec d)}
    (hΩ : IsCompact Ω) {p : ℝ} (hp : 1 ≤ p) {σ : Measure (UnitSphere d)} [IsProbabilityMeasure σ]
    (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d))
    {μs : ℕ → ProbabilityMeasure (EuclideanVec d)} {μ : ProbabilityMeasure (EuclideanVec d)}
    (hμs : ∀ n, IsDiscreteProbMeasure (μs n).toMeasure) (hμ : IsDiscreteProbMeasure μ.toMeasure)
    (hsupp_s : ∀ n, (μs n).toMeasure Ωᶜ = 0) (hsupp : μ.toMeasure Ωᶜ = 0) :
    Tendsto (fun n ↦ estDist p σ (μs n).toMeasure μ.toMeasure) atTop (𝓝 0) ↔
      Tendsto μs atTop (𝓝 μ) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine ⟨fun hest ↦ ?_, fun hweak ↦ ?_⟩
  · have hfin : ∀ n, estEDist p σ (μs n).toMeasure μ.toMeasure ≠ ∞ := fun n ↦
      estEDist_ne_top_of_hasFiniteMoment hp_pos σ (hμs n) hμ
        (hasFiniteMoment_of_isCompact hΩ _ (hsupp_s n)) (hasFiniteMoment_of_isCompact hΩ _ hsupp)
    have hf : Tendsto (fun n ↦ LevyProkhorov.ofMeasure (μs n)) atTop
        (𝓝 (LevyProkhorov.ofMeasure μ)) := Metric.tendsto_atTop.2 fun ε hε ↦ by
      have hδ_pos : 0 < (ε / 2) ^ 2 := sq_pos_of_pos (half_pos hε)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hest) ((ε / 2) ^ 2) hδ_pos
      refine ⟨N, fun n hn ↦ ?_⟩
      have hW : TauCeti.wassersteinEDist (ENNReal.ofReal p) (μs n).toMeasure μ.toMeasure <
          ENNReal.ofReal (ε / 2) * ENNReal.ofReal (ε / 2) := calc
        TauCeti.wassersteinEDist (ENNReal.ofReal p) (μs n).toMeasure μ.toMeasure
            ≤ estEDist p σ (μs n).toMeasure μ.toMeasure :=
              wassersteinEDist_le_estEDist hp_pos σ (hμs n) hμ
        _ = ENNReal.ofReal (estDist p σ (μs n).toMeasure μ.toMeasure) := by
              rw [estDist_def, ENNReal.ofReal_toReal (hfin n)]
        _ < ENNReal.ofReal ((ε / 2) ^ 2) := (ENNReal.ofReal_lt_ofReal_iff hδ_pos).2
              (by simpa [Real.dist_eq, abs_of_nonneg (estDist_nonneg p σ _ _)] using hN n hn)
        _ = ENNReal.ofReal (ε / 2) * ENNReal.ofReal (ε / 2) := by
              rw [sq, ENNReal.ofReal_mul (half_pos hε).le]
      rw [LevyProkhorov.dist_probabilityMeasure_def, levyProkhorovDist]
      exact (ENNReal.toReal_mono (by finiteness)
        (TauCeti.levyProkhorovEDist_le_of_wassersteinEDist_lt_mul_self measurable_edist
          (ENNReal.one_le_ofReal.2 hp) hW)).trans_lt <| by
        simpa only [ENNReal.toReal_ofReal (half_pos hε).le] using half_lt_self hε
    exact (LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto _).comp hf
  · simpa only [estDist_self_eq_zero_aux hp_pos hσ hμ] using
      tendsto_estDist_of_tendsto_weakStar hΩ hp_pos hσ hμs (fun _ ↦ hμ) hμ hμ
        hweak tendsto_const_nhds hsupp_s (fun _ ↦ hsupp) hsupp hsupp

/-! ### 6. Genuine countably-infinite-support non-vacuity witness -/

/-- Geometric point sequence $x_k = 2^{-k} e_0 \in \overline{B}(0, 1) \subseteq \mathbb{R}^d$. -/
def countableGeomPt (d : ℕ) [NeZero d] (k : ℕ) : EuclideanVec d :=
  ((1 / 2 : ℝ) ^ k) • EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ)

/-- Countably-infinite-support discrete geometric probability measure
$\mu = \sum_{k=0}^\infty 2^{-(k+1)} \delta_{2^{-k} e_0}$ on $\overline{B}(0, 1) \subseteq
\mathbb{R}^d$. -/
def countableGeomMeasure (d : ℕ) [NeZero d] : Measure (EuclideanVec d) :=
  Measure.sum fun k : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (k + 1)) • Measure.dirac (countableGeomPt d k)

/-- Normalized finite-prefix discrete probability measure $\mu_n$ approximating
`countableGeomMeasure d`. -/
def countableGeomTrunc (d : ℕ) [NeZero d] (n : ℕ) : Measure (EuclideanVec d) :=
  finiteProbMeasure (fun i : Fin (n + 1) ↦ countableGeomPt d i) fun i : Fin (n + 1) ↦
    ((1 / 2 : ℝ) ^ ((i : ℕ) + 1)) / ∑ j : Fin (n + 1), (1 / 2 : ℝ) ^ ((j : ℕ) + 1)

private lemma norm_countableGeomPt (d : ℕ) [NeZero d] (k : ℕ) :
    ‖countableGeomPt d k‖ = (1 / 2 : ℝ) ^ k := by
  have he0 : ‖EuclideanSpace.single (⟨0, NeZero.pos d⟩ : Fin d) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, NeZero.pos d⟩
  rw [countableGeomPt, norm_smul, Real.norm_of_nonneg (by positivity), he0, mul_one]

private lemma countableGeomPt_mem_closedBall (d : ℕ) [NeZero d] (k : ℕ) :
    countableGeomPt d k ∈ Metric.closedBall (0 : EuclideanVec d) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_countableGeomPt]
  exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma injective_countableGeomPt (d : ℕ) [NeZero d] :
    Function.Injective (countableGeomPt d) := fun _ _ hjk ↦
  (pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).injective <| by
    simpa only [norm_countableGeomPt] using congrArg norm hjk

private lemma tsum_half_pow_succ_ennreal : (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1)) = 1 := by
  have h12 : (1 / 2 : ℝ≥0∞) = 2⁻¹ := by rw [one_div]
  simp_rw [h12, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- `countableGeomMeasure d` is a probability measure on $\mathbb{R}^d$ for $d \ge 1$. -/
instance isProbabilityMeasure_countableGeomMeasure (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (countableGeomMeasure d) :=
  ⟨by simpa [countableGeomMeasure, Measure.sum_apply _ MeasurableSet.univ] using
    tsum_half_pow_succ_ennreal⟩

private lemma countableGeomMeasure_compl_eq_zero {d : ℕ} [NeZero d] {s : Set (EuclideanVec d)}
    (hs : MeasurableSet s) (hmem : ∀ k, countableGeomPt d k ∈ s) :
    countableGeomMeasure d sᶜ = 0 := by
  rw [countableGeomMeasure, Measure.sum_apply _ hs.compl]
  exact tsum_eq_zero_iff.2 fun k ↦ by
    rw [smul_apply, Measure.dirac_apply' _ hs.compl, indicator_of_notMem (not_not.2 (hmem k)),
      smul_zero]

theorem isDiscreteProbMeasure_countableGeomMeasure (d : ℕ) [NeZero d] :
    IsDiscreteProbMeasure (countableGeomMeasure d) :=
  (isDiscreteProbMeasure_iff _).2 ⟨inferInstance, range (countableGeomPt d), countable_range _,
    countableGeomMeasure_compl_eq_zero (countable_range _).measurableSet mem_range_self⟩

theorem countableGeomMeasure_compl_closedBall_eq_zero (d : ℕ) [NeZero d] :
    countableGeomMeasure d (Metric.closedBall (0 : EuclideanVec d) 1)ᶜ = 0 :=
  countableGeomMeasure_compl_eq_zero Metric.isClosed_closedBall.measurableSet
    (countableGeomPt_mem_closedBall d)

theorem infinite_atomSupport_countableGeomMeasure (d : ℕ) [NeZero d] :
    (atomSupport (countableGeomMeasure d)).Infinite := by
  refine (infinite_range_of_injective (injective_countableGeomPt d)).mono ?_
  rintro - ⟨k, rfl⟩
  rw [mem_atomSupport_measure_iff, countableGeomMeasure,
    Measure.sum_apply _ (measurableSet_singleton _),
    tsum_eq_single k (fun j hjk ↦ by simp [((injective_countableGeomPt d).ne hjk).symm])]
  simp

theorem not_isFiniteDiscreteProbMeasure_countableGeomMeasure (d : ℕ) [NeZero d] :
    ¬ IsFiniteDiscreteProbMeasure (countableGeomMeasure d) := by
  rw [isFiniteDiscreteProbMeasure_iff]; rintro ⟨_, s, hs⟩
  refine infinite_atomSupport_countableGeomMeasure d (s.finite_toSet.subset fun x hx ↦ ?_)
  by_contra hxs
  exact mem_atomSupport_measure_iff.1 hx (measure_mono_null (singleton_subset_iff.2 hxs) hs)

private lemma isWeightVec_countableGeomTruncWeight (n : ℕ) :
    IsWeightVec fun i : Fin (n + 1) ↦
      ((1 / 2 : ℝ) ^ ((i : ℕ) + 1)) / ∑ j : Fin (n + 1), (1 / 2 : ℝ) ^ ((j : ℕ) + 1) := by
  have hZ : 0 < ∑ j : Fin (n + 1), (1 / 2 : ℝ) ^ ((j : ℕ) + 1) :=
    Finset.sum_pos (fun _ _ ↦ by positivity) Finset.univ_nonempty
  refine ⟨fun _ ↦ div_nonneg (by positivity) hZ.le, ?_⟩
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ hZ.ne'

theorem isFiniteDiscreteProbMeasure_countableGeomTrunc (d : ℕ) [NeZero d] (n : ℕ) :
    IsFiniteDiscreteProbMeasure (countableGeomTrunc d n) :=
  isFiniteDiscreteProbMeasure_finiteProbMeasure _ (isWeightVec_countableGeomTruncWeight n)

/-- Each normalized geometric prefix truncation `countableGeomTrunc d n` is a probability measure.
-/
instance isProbabilityMeasure_countableGeomTrunc (d : ℕ) [NeZero d] (n : ℕ) :
    IsProbabilityMeasure (countableGeomTrunc d n) :=
  (isFiniteDiscreteProbMeasure_countableGeomTrunc d n).isProbabilityMeasure

theorem countableGeomTrunc_compl_closedBall_eq_zero (d : ℕ) [NeZero d] (n : ℕ) :
    countableGeomTrunc d n (Metric.closedBall (0 : EuclideanVec d) 1)ᶜ = 0 := by
  rw [countableGeomTrunc,
    finiteProbMeasure_apply _ _ Metric.isClosed_closedBall.measurableSet.compl]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [indicator_of_notMem (not_not.2 (countableGeomPt_mem_closedBall d i)), mul_zero]

/-- Bundled `ProbabilityMeasure` of `countableGeomMeasure d`. -/
def countableGeomProbMeasure (d : ℕ) [NeZero d] : ProbabilityMeasure (EuclideanVec d) :=
  ⟨countableGeomMeasure d, inferInstance⟩

/-- Bundled `ProbabilityMeasure` of `countableGeomTrunc d n`. -/
def countableGeomTruncProb (d : ℕ) [NeZero d] (n : ℕ) : ProbabilityMeasure (EuclideanVec d) :=
  ⟨countableGeomTrunc d n, inferInstance⟩

@[simp] theorem countableGeomProbMeasure_toMeasure (d : ℕ) [NeZero d] :
    (countableGeomProbMeasure d : Measure (EuclideanVec d)) = countableGeomMeasure d := by
  rw [countableGeomProbMeasure, ProbabilityMeasure.coe_mk]

@[simp] theorem countableGeomTruncProb_toMeasure (d : ℕ) [NeZero d] (n : ℕ) :
    (countableGeomTruncProb d n : Measure (EuclideanVec d)) = countableGeomTrunc d n := by
  rw [countableGeomTruncProb, ProbabilityMeasure.coe_mk]

/-- Countably-infinite-support witness on $\overline{B}(0, 1) \subseteq \mathbb{R}^d$ ($d \ge 1$):
`countableGeomMeasure d` is a discrete probability measure with countably infinite support (not
finitely supported), its normalized finite-prefix truncations converge weakly to it, and
$\mathcal{D}_2(\mu_n, \mu) \to 0$ under the uniform sphere measure. -/
theorem tendsto_countableGeomTruncProb_and_estDist_zero (d : ℕ) [NeZero d] :
    IsDiscreteProbMeasure (countableGeomMeasure d) ∧
      (atomSupport (countableGeomMeasure d)).Infinite ∧
      ¬ IsFiniteDiscreteProbMeasure (countableGeomMeasure d) ∧
      countableGeomMeasure d (Metric.closedBall (0 : EuclideanVec d) 1)ᶜ = 0 ∧
      Tendsto (countableGeomTruncProb d) atTop (𝓝 (countableGeomProbMeasure d)) ∧
      Tendsto (fun n ↦ estDist 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanVec d))
        (countableGeomTrunc d n) (countableGeomMeasure d)) atTop (𝓝 0) := by
  have : Nontrivial (EuclideanVec d) := let : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩; inferInstance
  have hweak : Tendsto (countableGeomTruncProb d) atTop (𝓝 (countableGeomProbMeasure d)) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]; intro g
    let a : ℕ → ℝ≥0∞ := fun k ↦ (1 / 2 : ℝ≥0∞) ^ (k + 1)
    have ha : ∀ k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) = a k := fun k ↦ by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos zero_lt_two,
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    have hZ_inv : Tendsto (fun n ↦ (∑ k ∈ Finset.range (n + 1), a k)⁻¹) atTop (𝓝 1) := by
      simpa only [Function.comp_def, a, tsum_half_pow_succ_ennreal, inv_one] using
        (continuous_inv.tendsto (∑' k, a k)).comp
          ((ENNReal.tendsto_nat_tsum a).comp (tendsto_add_atTop_nat 1))
    have hnum : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), a k * (g (countableGeomPt d k) : ℝ≥0∞))
        atTop (𝓝 (∑' k : ℕ, a k * (g (countableGeomPt d k) : ℝ≥0∞))) := by
      simpa only [Function.comp_def] using
        (ENNReal.tendsto_nat_tsum fun k ↦ a k * (g (countableGeomPt d k) : ℝ≥0∞)).comp
          (tendsto_add_atTop_nat 1)
    have htrunc : ∀ n : ℕ, ∫⁻ x, (g x : ℝ≥0∞) ∂(countableGeomTruncProb d n).toMeasure =
        (∑ k ∈ Finset.range (n + 1), a k)⁻¹ *
          ∑ k ∈ Finset.range (n + 1), a k * (g (countableGeomPt d k) : ℝ≥0∞) := fun n ↦ by
      have hZ : 0 < ∑ j : Fin (n + 1), (1 / 2 : ℝ) ^ ((j : ℕ) + 1) :=
        Finset.sum_pos (fun _ _ ↦ by positivity) Finset.univ_nonempty
      have hZe : ENNReal.ofReal (∑ j : Fin (n + 1), (1 / 2 : ℝ) ^ ((j : ℕ) + 1)) =
          ∑ k ∈ Finset.range (n + 1), a k := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ ↦ ha j
      rw [countableGeomTruncProb_toMeasure, countableGeomTrunc, lintegral_finiteProbMeasure,
        ← Fin.sum_univ_eq_sum_range (fun k ↦ a k * (g (countableGeomPt d k) : ℝ≥0∞)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ENNReal.ofReal_div_of_pos hZ, ha j, hZe, div_eq_mul_inv]; ring
    have hmeas : ∫⁻ x, (g x : ℝ≥0∞) ∂(countableGeomProbMeasure d).toMeasure =
        ∑' k : ℕ, a k * (g (countableGeomPt d k) : ℝ≥0∞) := by
      rw [countableGeomProbMeasure_toMeasure, countableGeomMeasure, lintegral_sum_measure]
      exact tsum_congr fun k ↦ by rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    simpa only [htrunc, hmeas, one_mul] using
      ENNReal.Tendsto.mul hZ_inv (Or.inl one_ne_zero) hnum (Or.inr ENNReal.one_ne_top)
  have hest := (tendsto_estDist_zero_iff_tendsto_weakStar
    (μs := countableGeomTruncProb d) (μ := countableGeomProbMeasure d)
    (isCompact_closedBall (0 : EuclideanVec d) 1) (by norm_num : (1 : ℝ) ≤ 2)
    Measure.AbsolutelyContinuous.rfl
    (fun n ↦ (isFiniteDiscreteProbMeasure_countableGeomTrunc d n).isDiscreteProbMeasure)
    (isDiscreteProbMeasure_countableGeomMeasure d) (countableGeomTrunc_compl_closedBall_eq_zero d)
    (countableGeomMeasure_compl_closedBall_eq_zero d)).2 hweak
  simpa only [countableGeomTruncProb_toMeasure, countableGeomProbMeasure_toMeasure] using
    ⟨isDiscreteProbMeasure_countableGeomMeasure d, infinite_atomSupport_countableGeomMeasure d,
      not_isFiniteDiscreteProbMeasure_countableGeomMeasure d,
      countableGeomMeasure_compl_closedBall_eq_zero d, hweak, hest⟩

end Papers.arxiv_2410_12176
