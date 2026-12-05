module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinran Liu, Rocío Díaz Martín, Yikun Bai,
   Ashkan Shahbazi, Matthew Thorpe, Akram Aldroubi, Soheil Kolouri, "Expected Sliced Transport
   Plans", arXiv:2410.12176 (v1), https://arxiv.org/abs/2410.12176. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.MeasureTheory.OptimalTransport.OneDimUniqueness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Sliced Projections, Discrete Probability Measures, and Hyperplane Fibers

Formalizes the sliced optimal-transport preliminaries and the discrete-measure / hyperplane-quotient
foundations of Liu et al., *Expected Sliced Transport Plans* (`arXiv:2410.12176v1`):

1. **Directional projections, projected slices, and 1D optimal plans**:
   `sliceProj`, `thetaSlice`, `oneDimOptPlan`, and existence and uniqueness for $1 < p < \infty$
   (`existsUnique_isOptimalCoupling_thetaSlice`).
2. **General discrete probability measures and hyperplane quotients**:
   `atomMass`, `atomSupport`, `IsDiscreteProbMeasure`, `IsFiniteDiscreteProbMeasure`,
   `IsDiscreteProbMeasure.eq_sum_dirac`, `thetaRel`, `thetaSetoid`, `thetaFiber`,
   `quotientThetaEquiv`, `fiberMass`, and `IsDiscreteProbMeasure.fiberMass_eq_zero_iff`.

## Main declarations

- `Papers.arxiv_2410_12176.sliceProj`, `Papers.arxiv_2410_12176.thetaSlice`,
  `Papers.arxiv_2410_12176.oneDimOptPlan`,
  `Papers.arxiv_2410_12176.existsUnique_isOptimalCoupling_thetaSlice`.
- `Papers.arxiv_2410_12176.atomMass`, `Papers.arxiv_2410_12176.atomSupport`,
  `Papers.arxiv_2410_12176.IsDiscreteProbMeasure`,
  `Papers.arxiv_2410_12176.IsFiniteDiscreteProbMeasure`.
- `Papers.arxiv_2410_12176.thetaRel`, `Papers.arxiv_2410_12176.thetaSetoid`,
  `Papers.arxiv_2410_12176.thetaFiber`, `Papers.arxiv_2410_12176.quotientThetaEquiv`,
  `Papers.arxiv_2410_12176.fiberMass`,
  `Papers.arxiv_2410_12176.IsDiscreteProbMeasure.fiberMass_eq_zero_iff`.

## Source correspondence

- `ExpST.tex` (`arXiv:2410.12176v1`):
  - Section 2.1 (`lines 183–201`, Eq. (2)): `sliceProj`, `thetaSlice`,
    `oneDimOptPlan`, `existsUnique_isOptimalCoupling_thetaSlice`.
  - Section 2.2.2 (`lines 256–268`, Remark 2.1 at `lines 266–268`): `atomMass`, `atomSupport`,
    `IsDiscreteProbMeasure`, `IsDiscreteProbMeasure.eq_sum_dirac`, `thetaRel`, `thetaSetoid`,
    `thetaFiber`, `quotientThetaEquiv`, `fiberMass`,
    `IsDiscreteProbMeasure.fiberMass_eq_thetaSlice_real`,
    `IsDiscreteProbMeasure.fiberMass_eq_zero_iff`,
    `IsDiscreteProbMeasure.fiberMass_pos_of_atomMass_ne_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_12176

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Directional projections, $\theta$-slices, and 1D optimal plans -/

/-- Standard Euclidean space $\mathbb{R}^d$ modeled canonically as `EuclideanSpace ℝ (Fin d)`. -/
abbrev EuclideanVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The unit sphere $\mathbb{S}^{d-1} \subset \mathbb{R}^d$. -/
abbrev UnitSphere (d : ℕ) := sphere (0 : EuclideanVec d) 1

/-- Directional inner-product projection $x \mapsto \langle \theta, x \rangle$ onto $\mathbb{R}$
for $\theta \in \mathbb{S}^{d-1}$. -/
def sliceProj {d : ℕ} (θ : UnitSphere d) (x : EuclideanVec d) : ℝ :=
  ⟪(θ : EuclideanVec d), x⟫

@[simp]
theorem sliceProj_apply {d : ℕ} (θ : UnitSphere d) (x : EuclideanVec d) :
    sliceProj θ x = ⟪(θ : EuclideanVec d), x⟫ := by
  rw [sliceProj]

theorem continuous_sliceProj {d : ℕ} (θ : UnitSphere d) : Continuous (sliceProj θ) :=
  continuous_const.inner continuous_id

@[fun_prop]
theorem measurable_sliceProj {d : ℕ} (θ : UnitSphere d) : Measurable (sliceProj θ) :=
  (continuous_sliceProj θ).measurable

theorem continuous_sliceProj_left {d : ℕ} (x : EuclideanVec d) :
    Continuous (fun θ : UnitSphere d ↦ sliceProj θ x) :=
  continuous_subtype_val.inner continuous_const

@[fun_prop]
theorem measurable_sliceProj_left {d : ℕ} (x : EuclideanVec d) :
    Measurable (fun θ : UnitSphere d ↦ sliceProj θ x) :=
  (continuous_sliceProj_left x).measurable

theorem lipschitzWith_one_sliceProj {d : ℕ} (θ : UnitSphere d) :
    LipschitzWith 1 (sliceProj θ) := by
  have hnorm : ‖(θ : EuclideanVec d)‖ = 1 := by simp
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, sliceProj, sliceProj, ← inner_sub_right]
  calc |⟪(θ : EuclideanVec d), x - y⟫|
      ≤ ‖(θ : EuclideanVec d)‖ * ‖x - y‖ := abs_real_inner_le_norm _ _
    _ = dist x y := by rw [hnorm, one_mul, dist_eq_norm]

/-- The $\theta$-slice $\theta_\# \mu := \langle \theta, \cdot \rangle_\# \mu$ of a measure $\mu$
on $\mathbb{R}^d$ along $\theta \in \mathbb{S}^{d-1}$. -/
def thetaSlice {d : ℕ} (θ : UnitSphere d) (μ : Measure (EuclideanVec d)) : Measure ℝ :=
  μ.map (sliceProj θ)

theorem thetaSlice_def {d : ℕ} (θ : UnitSphere d) (μ : Measure (EuclideanVec d)) :
    thetaSlice θ μ = μ.map (sliceProj θ) := by
  rw [thetaSlice]

/-- Pushforward of a probability measure along `sliceProj θ` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_thetaSlice {d : ℕ} (θ : UnitSphere d)
    (μ : Measure (EuclideanVec d)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (thetaSlice θ μ) :=
  ⟨by rw [thetaSlice, Measure.map_apply (measurable_sliceProj θ) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

theorem thetaSlice_apply {d : ℕ} (θ : UnitSphere d) (μ : Measure (EuclideanVec d))
    {s : Set ℝ} (hs : MeasurableSet s) :
    thetaSlice θ μ s = μ (sliceProj θ ⁻¹' s) :=
  Measure.map_apply (measurable_sliceProj θ) hs

theorem hasFiniteMoment_thetaSlice {d : ℕ} (θ : UnitSphere d) {p : ℝ≥0∞}
    {μ : Measure (EuclideanVec d)} (hμ : TauCeti.HasFiniteMoment p μ) :
    TauCeti.HasFiniteMoment p (thetaSlice θ μ) :=
  hμ.map (fun _ ↦ measurable_edist_right) (measurable_sliceProj θ) (lipschitzWith_one_sliceProj θ)

/-- The one-dimensional monotone optimal transport plan
$\Lambda_\theta^{\mu^1, \mu^2} \in \Gamma(\theta_\# \mu^1, \theta_\# \mu^2)$ between the
$\theta$-slices $\theta_\# \mu^1$ and $\theta_\# \mu^2$. -/
def oneDimOptPlan {d : ℕ} (θ : UnitSphere d)
    (μ₁ μ₂ : Measure (EuclideanVec d)) : Measure (ℝ × ℝ) :=
  (thetaSlice θ μ₁).quantileCoupling (thetaSlice θ μ₂)

theorem oneDimOptPlan_def {d : ℕ} (θ : UnitSphere d)
    (μ₁ μ₂ : Measure (EuclideanVec d)) :
    oneDimOptPlan θ μ₁ μ₂ = (thetaSlice θ μ₁).quantileCoupling (thetaSlice θ μ₂) := by
  rw [oneDimOptPlan]

theorem isCoupling_oneDimOptPlan {d : ℕ} (θ : UnitSphere d)
    (μ₁ μ₂ : Measure (EuclideanVec d)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    TauCeti.IsCoupling (oneDimOptPlan θ μ₁ μ₂) (thetaSlice θ μ₁) (thetaSlice θ μ₂) :=
  Measure.isCoupling_quantileCoupling (thetaSlice θ μ₁) (thetaSlice θ μ₂)

/-- The one-dimensional sliced optimal transport plan between two probability measures is a
probability measure on `ℝ × ℝ`. -/
instance isProbabilityMeasure_oneDimOptPlan {d : ℕ} (θ : UnitSphere d)
    (μ₁ μ₂ : Measure (EuclideanVec d)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IsProbabilityMeasure (oneDimOptPlan θ μ₁ μ₂) :=
  (isCoupling_oneDimOptPlan θ μ₁ μ₂).isProbabilityMeasure

theorem map_swap_oneDimOptPlan {d : ℕ} (θ : UnitSphere d)
    (μ₁ μ₂ : Measure (EuclideanVec d)) :
    (oneDimOptPlan θ μ₁ μ₂).map Prod.swap = oneDimOptPlan θ μ₂ μ₁ :=
  Measure.map_swap_quantileCoupling (thetaSlice θ μ₁) (thetaSlice θ μ₂)

/-- Existence and uniqueness of the one-dimensional sliced optimal transport plan: for $1 < p <
\infty$ and probability measures $\mu^1, \mu^2$ on $\mathbb{R}^d$ with finite $p$-moments,
`oneDimOptPlan θ μ₁ μ₂` is the unique optimal coupling between $\theta_\# \mu^1$ and
$\theta_\# \mu^2$ for the power cost $|u - v|^p$. -/
theorem existsUnique_isOptimalCoupling_thetaSlice {d : ℕ} (θ : UnitSphere d) {p : ℝ} (hp : 1 < p)
    (μ₁ μ₂ : Measure (EuclideanVec d)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ₁)
    (hμ₂ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ₂) :
    TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ p)
        (oneDimOptPlan θ μ₁ μ₂) (thetaSlice θ μ₁) (thetaSlice θ μ₂) ∧
      ∀ π : Measure (ℝ × ℝ),
        TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ p)
          π (thetaSlice θ μ₁) (thetaSlice θ μ₂) → π = oneDimOptPlan θ μ₁ μ₂ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ofReal_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hp_ofReal_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hm₁ := hasFiniteMoment_thetaSlice θ hμ₁
  have hm₂ := hasFiniteMoment_thetaSlice θ hμ₂
  have hw_ne_top : TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (thetaSlice θ μ₁) (thetaSlice θ μ₂) ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hm₁).1 hm₂
  have htc_ne_top :
      TauCeti.transportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ p)
        (thetaSlice θ μ₁) (thetaSlice θ μ₂) ≠ ∞ := by
    have heq := TauCeti.wassersteinEDist_rpow_eq_transportCost (X := ℝ)
      measurable_edist hp_ofReal_ne_zero hp_ofReal_ne_top (thetaSlice θ μ₁) (thetaSlice θ μ₂)
    rw [ENNReal.toReal_ofReal hp0.le] at heq
    rw [← heq]
    exact ENNReal.rpow_ne_top_of_nonneg hp0.le hw_ne_top
  exact ⟨Measure.isOptimalCoupling_quantileCoupling _ _ hp.le,
    fun _ hπ ↦ Measure.eq_quantileCoupling_of_isOptimalCoupling_edist_rpow hp hπ htc_ne_top⟩

/-! ### 2. Discrete probability measures, fibers $\bar x^\theta$, and fiber-mass positivity -/

/-- Atom mass $p(x) := \mu(\{x\}) \in [0, 1]$ of a measure $\mu$ at $x \in \mathbb{R}^d$. -/
def atomMass {d : ℕ} (μ : Measure (EuclideanVec d)) (x : EuclideanVec d) : ℝ :=
  μ.real {x}

theorem atomMass_def {d : ℕ} (μ : Measure (EuclideanVec d)) (x : EuclideanVec d) :
    atomMass μ x = μ.real {x} := by
  rw [atomMass]

/-- Countable atom set $\{x \in \mathbb{R}^d : \mu(\{x\}) \neq 0\}$ of a measure $\mu$. -/
def atomSupport {d : ℕ} (μ : Measure (EuclideanVec d)) : Set (EuclideanVec d) :=
  {x | μ {x} ≠ 0}

theorem atomMass_nonneg {d : ℕ} (μ : Measure (EuclideanVec d)) (x : EuclideanVec d) :
    0 ≤ atomMass μ x :=
  measureReal_nonneg

theorem atomMass_le_one {d : ℕ} (μ : Measure (EuclideanVec d)) [IsProbabilityMeasure μ]
    (x : EuclideanVec d) :
    atomMass μ x ≤ 1 := by
  simp [atomMass]

theorem ofReal_atomMass {d : ℕ} (μ : Measure (EuclideanVec d)) [IsFiniteMeasure μ]
    (x : EuclideanVec d) :
    ENNReal.ofReal (atomMass μ x) = μ {x} :=
  ofReal_measureReal

theorem mem_atomSupport_measure_iff {d : ℕ} {μ : Measure (EuclideanVec d)}
    {x : EuclideanVec d} :
    x ∈ atomSupport μ ↔ μ {x} ≠ 0 := by
  rw [atomSupport, Set.mem_ofPred_eq]

theorem mem_atomSupport_iff {d : ℕ} {μ : Measure (EuclideanVec d)} [IsFiniteMeasure μ]
    {x : EuclideanVec d} :
    x ∈ atomSupport μ ↔ atomMass μ x ≠ 0 := by
  rw [mem_atomSupport_measure_iff, atomMass, measureReal_def, ENNReal.toReal_ne_zero]
  exact ⟨fun h ↦ ⟨h, measure_ne_top μ {x}⟩, And.left⟩

/-- A general discrete probability measure on $\mathbb{R}^d$: a Borel probability measure
concentrated on a countable subset of $\mathbb{R}^d$. -/
def IsDiscreteProbMeasure {d : ℕ} (μ : Measure (EuclideanVec d)) : Prop :=
  IsProbabilityMeasure μ ∧ ∃ s : Set (EuclideanVec d), s.Countable ∧ μ sᶜ = 0

@[simp]
theorem isDiscreteProbMeasure_iff {d : ℕ} (μ : Measure (EuclideanVec d)) :
    IsDiscreteProbMeasure μ ↔
      IsProbabilityMeasure μ ∧ ∃ s : Set (EuclideanVec d), s.Countable ∧ μ sᶜ = 0 := by
  rw [IsDiscreteProbMeasure]

/-- A finite discrete probability measure on $\mathbb{R}^d$: a Borel probability measure
concentrated on a finite subset of $\mathbb{R}^d$. -/
def IsFiniteDiscreteProbMeasure {d : ℕ} (μ : Measure (EuclideanVec d)) : Prop :=
  IsProbabilityMeasure μ ∧ ∃ s : Finset (EuclideanVec d), μ (s : Set (EuclideanVec d))ᶜ = 0

@[simp]
theorem isFiniteDiscreteProbMeasure_iff {d : ℕ} (μ : Measure (EuclideanVec d)) :
    IsFiniteDiscreteProbMeasure μ ↔
      IsProbabilityMeasure μ ∧
        ∃ s : Finset (EuclideanVec d), μ (s : Set (EuclideanVec d))ᶜ = 0 := by
  rw [IsFiniteDiscreteProbMeasure]

theorem IsDiscreteProbMeasure.isProbabilityMeasure {d : ℕ} {μ : Measure (EuclideanVec d)}
    (hμ : IsDiscreteProbMeasure μ) : IsProbabilityMeasure μ :=
  hμ.1

theorem IsFiniteDiscreteProbMeasure.isProbabilityMeasure {d : ℕ} {μ : Measure (EuclideanVec d)}
    (hμ : IsFiniteDiscreteProbMeasure μ) : IsProbabilityMeasure μ :=
  hμ.1

theorem IsFiniteDiscreteProbMeasure.isDiscreteProbMeasure {d : ℕ} {μ : Measure (EuclideanVec d)}
    (hμ : IsFiniteDiscreteProbMeasure μ) : IsDiscreteProbMeasure μ :=
  ⟨hμ.1, let ⟨s, hs⟩ := hμ.2; ⟨s, s.countable_toSet, hs⟩⟩

theorem isFiniteDiscreteProbMeasure_finiteProbMeasure {d : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanVec d) {w : ι → ℝ} (hw : IsWeightVec w) :
    IsFiniteDiscreteProbMeasure (finiteProbMeasure x w) := by
  classical
  refine ⟨isProbabilityMeasure_finiteProbMeasure x hw, ⟨Finset.univ.image x, ?_⟩⟩
  rw [finiteProbMeasure_apply x w (Finset.measurableSet _).compl]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp

theorem isFiniteDiscreteProbMeasure_uniformProbMeasure {d : ℕ} {ι : Type*} [Fintype ι]
    [Nonempty ι] (x : ι → EuclideanVec d) :
    IsFiniteDiscreteProbMeasure (uniformProbMeasure x) :=
  isFiniteDiscreteProbMeasure_finiteProbMeasure x isWeightVec_uniform

theorem IsDiscreteProbMeasure.countable_atomSupport {d : ℕ} {μ : Measure (EuclideanVec d)}
    (hμ : IsDiscreteProbMeasure μ) :
    (atomSupport μ).Countable := by
  obtain ⟨_, s, hs_cnt, hs_null⟩ := hμ
  refine hs_cnt.mono fun x hx ↦ ?_
  by_contra hxs
  exact hx (measure_mono_null (singleton_subset_iff.2 hxs) hs_null)

theorem IsDiscreteProbMeasure.measure_compl_atomSupport {d : ℕ} {μ : Measure (EuclideanVec d)}
    (hμ : IsDiscreteProbMeasure μ) :
    μ (atomSupport μ)ᶜ = 0 := by
  obtain ⟨_, s, hs_cnt, hs_null⟩ := hμ
  have hsub : (atomSupport μ)ᶜ ⊆ sᶜ ∪ (s \ atomSupport μ) := by
    intro x hx
    by_cases hxs : x ∈ s
    · exact Or.inr ⟨hxs, hx⟩
    · exact Or.inl hxs
  refine measure_mono_null hsub (measure_union_null hs_null ?_)
  have hcnt : (s \ atomSupport μ).Countable := hs_cnt.mono sdiff_subset
  rw [← biUnion_of_singleton (s \ atomSupport μ)]
  exact (measure_biUnion_null_iff hcnt).2 fun x hx ↦ by simpa [atomSupport] using hx.2

/-- Every discrete probability measure $\mu$ on $\mathbb{R}^d$ decomposes as the countable Dirac
sum $\mu = \sum_{x \in \mathbb{R}^d} p(x) \delta_x$ with $p(x) = \mu.real \{x\}$. -/
theorem IsDiscreteProbMeasure.eq_sum_dirac {d : ℕ} {μ : Measure (EuclideanVec d)}
    (hμ : IsDiscreteProbMeasure μ) :
    μ = Measure.sum fun x : EuclideanVec d ↦ ENNReal.ofReal (atomMass μ x) • Measure.dirac x := by
  have := hμ.isProbabilityMeasure
  have : Countable (atomSupport μ) := hμ.countable_atomSupport.to_subtype
  ext B hB
  rw [Measure.sum_apply _ hB]
  have hcompl : Measure.sum (fun x : ↥(atomSupport μ)ᶜ ↦
      ENNReal.ofReal (atomMass μ x.1) • Measure.dirac x.1) B = 0 := by
    rw [Measure.sum_apply _ hB]
    refine tsum_eq_zero_iff.2 fun ⟨x, hx⟩ ↦ ?_
    have hx0 : μ {x} = 0 := by simpa [atomSupport] using hx
    simp [ofReal_atomMass, hx0]
  have hsum_split : (∑' x : EuclideanVec d,
      (ENNReal.ofReal (atomMass μ x) • Measure.dirac x) B) =
      ∑' x : atomSupport μ, (μ {x.1} • Measure.dirac x.1) B := by
    rw [← Measure.sum_apply _ hB, ← Measure.sum_add_sum_compl (atomSupport μ),
      add_apply, hcompl, add_zero, Measure.sum_apply _ hB]
    refine tsum_congr fun x ↦ ?_
    rw [ofReal_atomMass]
  rw [hsum_split]
  have hB_split : μ B = μ (B ∩ atomSupport μ) := by
    conv_lhs => rw [← inter_union_sdiff B (atomSupport μ)]
    have hnull : μ (B \ atomSupport μ) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) hμ.measure_compl_atomSupport
    have hmeas_as : MeasurableSet (atomSupport μ) := hμ.countable_atomSupport.measurableSet
    rw [measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
      (hB.diff hmeas_as), hnull, add_zero]
  rw [hB_split]
  have hcov : B ∩ atomSupport μ = ⋃ x : atomSupport μ, B ∩ {x.1} := by
    ext z
    simp only [mem_inter_iff, mem_iUnion, Subtype.exists, mem_singleton_iff]
    exact ⟨fun ⟨hzB, hzA⟩ ↦ ⟨z, hzA, hzB, rfl⟩, fun ⟨w, hwA, hzB, hzw⟩ ↦ ⟨hzB, hzw ▸ hwA⟩⟩
  rw [hcov, measure_iUnion]
  · refine tsum_congr fun x ↦ ?_
    by_cases hxB : x.1 ∈ B
    · have heq : B ∩ {x.1} = {x.1} := inter_eq_right.2 (singleton_subset_iff.2 hxB)
      rw [heq]
      simp [hB, hxB]
    · have heq : B ∩ {x.1} = ∅ :=
        eq_empty_iff_forall_notMem.2 fun z ⟨hzB, hzx⟩ ↦ hxB (hzx ▸ hzB)
      rw [heq, measure_empty]
      simp [hB, hxB]
  · intro i j hij
    refine Set.disjoint_left.2 fun z hzi hzj ↦ hij (Subtype.ext ?_)
    exact hzi.2.symm.trans hzj.2
  · intro x
    exact hB.inter (measurableSet_singleton x.1)

theorem IsDiscreteProbMeasure.summable_atomMass_subtype {d : ℕ} {μ : Measure (EuclideanVec d)}
    (hμ : IsDiscreteProbMeasure μ) (s : Set (EuclideanVec d)) :
    Summable (fun x : s ↦ atomMass μ x.1) := by
  have := hμ.isProbabilityMeasure
  refine summable_of_sum_le (c := 1) (fun x ↦ atomMass_nonneg μ x.1) fun F ↦ ?_
  let Fm := F.map ⟨Subtype.val, Subtype.val_injective⟩
  calc ∑ x ∈ F, atomMass μ x.1
      = ∑ x ∈ Fm, μ.real {x} := by rw [Finset.sum_map]; rfl
    _ = μ.real (⋃ x ∈ Fm, ({x} : Set (EuclideanVec d))) := by
        rw [measureReal_biUnion_finset]
        · intro x _ y _ hxy
          exact disjoint_singleton.2 hxy
        · intro x _
          exact measurableSet_singleton x
    _ ≤ μ.real univ := measureReal_mono (subset_univ _)
    _ = 1 := by simp

theorem IsDiscreteProbMeasure.hasSum_atomMass {d : ℕ} {μ : Measure (EuclideanVec d)}
    (hμ : IsDiscreteProbMeasure μ) :
    HasSum (atomMass μ) 1 := by
  have := hμ.isProbabilityMeasure
  have h1 : (∑' x : EuclideanVec d, ENNReal.ofReal (atomMass μ x)) = 1 := by
    have h := congrArg (fun m : Measure (EuclideanVec d) ↦ m univ) hμ.eq_sum_dirac
    simpa [Measure.sum_apply _ MeasurableSet.univ] using h.symm
  have hsum : Summable (atomMass μ) := by
    have hs := hμ.summable_atomMass_subtype univ
    exact (Equiv.Set.univ (EuclideanVec d)).summable_iff.1 hs
  rw [← ENNReal.ofReal_tsum_of_nonneg (atomMass_nonneg μ) hsum] at h1
  have htsum : ∑' x, atomMass μ x = 1 := by simp [ENNReal.ofReal_eq_one.1 h1]
  exact htsum ▸ hsum.hasSum

/-- Hyperplane equivalence relation $x \sim_\theta x' \iff \theta \cdot x = \theta \cdot x'$. -/
def thetaRel {d : ℕ} (θ : UnitSphere d) (x x' : EuclideanVec d) : Prop :=
  sliceProj θ x = sliceProj θ x'

theorem thetaRel_iff {d : ℕ} {θ : UnitSphere d} {x x' : EuclideanVec d} :
    thetaRel θ x x' ↔ sliceProj θ x = sliceProj θ x' := by
  rw [thetaRel]

/-- Setoid of $\sim_\theta$ on $\mathbb{R}^d$, whose quotient is $\mathbb{R}^d / {\sim_\theta}$. -/
def thetaSetoid {d : ℕ} (θ : UnitSphere d) : Setoid (EuclideanVec d) where
  r := thetaRel θ
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The affine hyperplane fiber $\bar x^\theta = \{x' \in \mathbb{R}^d : \theta \cdot x =
\theta \cdot x'\}$ orthogonal to $\theta$ passing through $x$. -/
def thetaFiber {d : ℕ} (θ : UnitSphere d) (x : EuclideanVec d) : Set (EuclideanVec d) :=
  {x' | thetaRel θ x x'}

theorem mem_thetaFiber_iff {d : ℕ} {θ : UnitSphere d} {x x' : EuclideanVec d} :
    x' ∈ thetaFiber θ x ↔ sliceProj θ x = sliceProj θ x' := by
  rw [thetaFiber, Set.mem_ofPred_eq, thetaRel]

theorem self_mem_thetaFiber {d : ℕ} (θ : UnitSphere d) (x : EuclideanVec d) :
    x ∈ thetaFiber θ x := by
  rw [mem_thetaFiber_iff]

theorem thetaFiber_eq_preimage {d : ℕ} (θ : UnitSphere d) (x : EuclideanVec d) :
    thetaFiber θ x = sliceProj θ ⁻¹' {sliceProj θ x} := by
  ext x'
  rw [mem_thetaFiber_iff, mem_preimage, mem_singleton_iff, eq_comm]

theorem measurableSet_thetaFiber {d : ℕ} (θ : UnitSphere d) (x : EuclideanVec d) :
    MeasurableSet (thetaFiber θ x) := by
  rw [thetaFiber_eq_preimage]
  exact (measurableSet_singleton _).preimage (measurable_sliceProj θ)

/-- Canonical bijection $\mathbb{R}^d / {\sim_\theta} \simeq \mathbb{R}$ induced by
$[x]_\theta \mapsto \theta \cdot x$ with inverse $t \mapsto [t \theta]_\theta$. -/
def quotientThetaEquiv {d : ℕ} (θ : UnitSphere d) :
    Quotient (thetaSetoid θ) ≃ ℝ where
  toFun := Quotient.lift (sliceProj θ) fun _ _ h ↦ h
  invFun t := Quotient.mk (thetaSetoid θ) (t • (θ : EuclideanVec d))
  left_inv q := Quotient.inductionOn q fun x ↦ Quotient.sound <| by
    have hnorm : ‖(θ : EuclideanVec d)‖ = 1 := by simp
    change sliceProj θ (sliceProj θ x • (θ : EuclideanVec d)) = sliceProj θ x
    rw [sliceProj, inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]
  right_inv t := by
    have hnorm : ‖(θ : EuclideanVec d)‖ = 1 := by simp
    change sliceProj θ (t • (θ : EuclideanVec d)) = t
    rw [sliceProj, inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]

@[simp]
theorem quotientThetaEquiv_apply {d : ℕ} (θ : UnitSphere d) (x : EuclideanVec d) :
    quotientThetaEquiv θ (Quotient.mk (thetaSetoid θ) x) = sliceProj θ x := by
  rw [quotientThetaEquiv]
  rfl

@[simp]
theorem quotientThetaEquiv_symm_apply {d : ℕ} (θ : UnitSphere d) (t : ℝ) :
    (quotientThetaEquiv θ).symm t =
      Quotient.mk (thetaSetoid θ) (t • (θ : EuclideanVec d)) := by
  rw [quotientThetaEquiv]
  rfl

/-- Fiber mass $P(\bar x^\theta) := \sum_{x' \in \bar x^\theta} p(x')$ of a measure $\mu$ on the
hyperplane $\bar x^\theta$. -/
def fiberMass {d : ℕ} (θ : UnitSphere d) (μ : Measure (EuclideanVec d))
    (x : EuclideanVec d) : ℝ :=
  ∑' x' : thetaFiber θ x, atomMass μ x'.1

theorem fiberMass_def {d : ℕ} (θ : UnitSphere d) (μ : Measure (EuclideanVec d))
    (x : EuclideanVec d) :
    fiberMass θ μ x = ∑' x' : thetaFiber θ x, atomMass μ x'.1 := by
  rw [fiberMass]

theorem fiberMass_nonneg {d : ℕ} (θ : UnitSphere d) (μ : Measure (EuclideanVec d))
    (x : EuclideanVec d) :
    0 ≤ fiberMass θ μ x :=
  tsum_nonneg fun x' ↦ atomMass_nonneg μ x'.1

theorem fiberMass_congr {d : ℕ} (θ : UnitSphere d) (μ : Measure (EuclideanVec d))
    {x x' : EuclideanVec d} (h : thetaRel θ x x') :
    fiberMass θ μ x = fiberMass θ μ x' := by
  have heq : thetaFiber θ x = thetaFiber θ x' := by
    ext z
    rw [mem_thetaFiber_iff, mem_thetaFiber_iff, h]
  rw [fiberMass, fiberMass, heq]

/-- For a discrete probability measure $\mu$, the fiber mass $P(\bar x^\theta)$ equals the
projected atom mass $(\theta_\# \mu)(\{\theta \cdot x\})$. -/
theorem IsDiscreteProbMeasure.fiberMass_eq_thetaSlice_real {d : ℕ} (θ : UnitSphere d)
    {μ : Measure (EuclideanVec d)} (hμ : IsDiscreteProbMeasure μ) (x : EuclideanVec d) :
    fiberMass θ μ x = (thetaSlice θ μ).real {sliceProj θ x} := by
  have := hμ.isProbabilityMeasure
  rw [thetaSlice_def, map_measureReal_apply (measurable_sliceProj θ) (measurableSet_singleton _),
    ← thetaFiber_eq_preimage]
  let f : thetaFiber θ x → ℝ := fun x' ↦ atomMass μ x'.1
  have hsum : Summable f := hμ.summable_atomMass_subtype (thetaFiber θ x)
  have hofReal : (∑' x' : thetaFiber θ x, ENNReal.ofReal (f x')) =
      ENNReal.ofReal (∑' x' : thetaFiber θ x, f x') :=
    (ENNReal.ofReal_tsum_of_nonneg (f := f) (fun x' ↦ atomMass_nonneg μ x'.1) hsum).symm
  have henn : ENNReal.ofReal (fiberMass θ μ x) =
      ENNReal.ofReal (μ.real (thetaFiber θ x)) := by
    rw [ofReal_measureReal, fiberMass, ← hofReal]
    conv_rhs => rw [hμ.eq_sum_dirac]
    rw [Measure.sum_apply _ (measurableSet_thetaFiber θ x)]
    have hcompl : (∑' x' : ↥(thetaFiber θ x)ᶜ,
        (ENNReal.ofReal (atomMass μ x'.1) • Measure.dirac x'.1) (thetaFiber θ x)) = 0 := by
      refine tsum_eq_zero_iff.2 fun ⟨z, hz⟩ ↦ ?_
      rw [smul_apply, Measure.dirac_apply' _ (measurableSet_thetaFiber θ x),
        indicator_of_notMem hz, smul_zero]
    rw [← CompleteLattice.summable.tsum_add_tsum_compl (s := thetaFiber θ x)
      CompleteLattice.summable, hcompl, add_zero]
    refine tsum_congr fun x' ↦ ?_
    simp [f, measurableSet_thetaFiber θ x, x'.2]
  exact (ENNReal.ofReal_eq_ofReal_iff (fiberMass_nonneg θ μ x) measureReal_nonneg).1 henn

theorem IsDiscreteProbMeasure.atomMass_le_fiberMass {d : ℕ} (θ : UnitSphere d)
    {μ : Measure (EuclideanVec d)} (hμ : IsDiscreteProbMeasure μ) (x : EuclideanVec d) :
    atomMass μ x ≤ fiberMass θ μ x :=
  (hμ.summable_atomMass_subtype (thetaFiber θ x)).le_tsum ⟨x, self_mem_thetaFiber θ x⟩
    fun z _ ↦ atomMass_nonneg μ z.1

/-- For a discrete probability measure $\mu$, the fiber mass $P(\bar x^\theta)$ vanishes if and
only if $p(x') = 0$ for every $x' \in \bar x^\theta$. -/
theorem IsDiscreteProbMeasure.fiberMass_eq_zero_iff {d : ℕ} (θ : UnitSphere d)
    {μ : Measure (EuclideanVec d)} (hμ : IsDiscreteProbMeasure μ) (x : EuclideanVec d) :
    fiberMass θ μ x = 0 ↔ ∀ x' ∈ thetaFiber θ x, atomMass μ x' = 0 := by
  refine ⟨fun h0 x' hx' ↦ le_antisymm ?_ (atomMass_nonneg μ x'), fun hall ↦ ?_⟩
  · have hle := (hμ.summable_atomMass_subtype (thetaFiber θ x)).le_tsum ⟨x', hx'⟩
      fun z _ ↦ atomMass_nonneg μ z.1
    exact hle.trans_eq h0
  · have hfun : (fun x' : thetaFiber θ x ↦ atomMass μ x'.1) = fun _ ↦ 0 :=
      funext fun x' ↦ hall x'.1 x'.2
    rw [fiberMass, hfun, tsum_zero]

/-- Whenever $p(x) \neq 0$ for a discrete probability measure $\mu$, the fiber mass
$P(\bar x^\theta)$ is strictly positive. -/
theorem IsDiscreteProbMeasure.fiberMass_pos_of_atomMass_ne_zero {d : ℕ} (θ : UnitSphere d)
    {μ : Measure (EuclideanVec d)} (hμ : IsDiscreteProbMeasure μ) {x : EuclideanVec d}
    (hx : atomMass μ x ≠ 0) :
    0 < fiberMass θ μ x :=
  lt_of_lt_of_le (lt_of_le_of_ne (atomMass_nonneg μ x) hx.symm)
    (hμ.atomMass_le_fiberMass θ x)

end Papers.arxiv_2410_12176
