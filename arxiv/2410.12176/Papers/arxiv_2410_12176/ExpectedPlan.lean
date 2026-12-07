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

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2410_12176.LiftedPlan

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.MeasureTheory.OptimalTransport.Stability
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# Expected Sliced Transport Plans, EST Discrepancy, Temperature Slicing, and Plan Stability

Formalizes Expected Sliced Transport (EST) plans and discrepancies, the Gibbs temperature slicing
measure, and compact-support optimal plan stability from Liu et al., *Expected Sliced Transport
Plans* (`arXiv:2410.12176v2`):

1. **Expected Sliced Transport plans and coupling marginals**:
   `estWeight`, `estWeight_eq_ite_integral`, `estPlan`, `estPlan_real_singleton`, `estPlan_apply`,
   `lintegral_estPlan`, `isCoupling_estPlan`, `integral_fst_estPlan`, and `integral_snd_estPlan`.
2. **Expected Sliced Transport discrepancy, directional slice cost, and Wasserstein lower bound**:
   `sliceEstEDist`, `sliceEstDist`, `estEDist`, `estDist`, `estEDist_rpow_eq_tsum`,
   `sliceEstEDist_rpow_eq_tsum`, `estEDist_rpow_eq_lintegral_sliceEstEDist`,
   `estDist_rpow_eq_integral_sliceEstDist`, `wassersteinEDist_le_estEDist`, and
   `wassersteinDist_le_estDist`.
3. **Gibbs temperature slicing measure**:
   `tempGibbsWeight`, `tempSlicingMeasure`, `tempSlicingMeasure_zero`,
   `absolutelyContinuous_tempSlicingMeasure`, and `isProbabilityMeasure_tempSlicingMeasure`.
4. **Compact-support optimal plan stability**:
   `tendsto_wassersteinEDist_zero_of_isCompact`, `tendsto_wassersteinEDist_of_isCompact`, and
   `exists_subseq_tendsto_isOptimalCoupling_of_isCompact`.

## Main declarations

- `Papers.arxiv_2410_12176.estWeight`, `Papers.arxiv_2410_12176.estPlan`,
  `Papers.arxiv_2410_12176.isCoupling_estPlan`.
- `Papers.arxiv_2410_12176.sliceEstEDist`, `Papers.arxiv_2410_12176.sliceEstDist`,
  `Papers.arxiv_2410_12176.estEDist`, `Papers.arxiv_2410_12176.estDist`,
  `Papers.arxiv_2410_12176.estDist_rpow_eq_integral_sliceEstDist`,
  `Papers.arxiv_2410_12176.wassersteinDist_le_estDist`.
- `Papers.arxiv_2410_12176.tempSlicingMeasure`,
  `Papers.arxiv_2410_12176.isProbabilityMeasure_tempSlicingMeasure`,
  `Papers.arxiv_2410_12176.absolutelyContinuous_tempSlicingMeasure`.
- `Papers.arxiv_2410_12176.tendsto_wassersteinEDist_of_isCompact`,
  `Papers.arxiv_2410_12176.exists_subseq_tendsto_isOptimalCoupling_of_isCompact`.

## Source correspondence

- `ExpST.tex` (`arXiv:2410.12176v2`):
  - Section 2.3 Definition 2.4 (`lines 308–328`, Eq. (10) `\label{eq: bar gamma 2}`), Remark 2.5
    (`lines 330–332`), & Appendix A.1 Lemma A.5 (`\label{lem:barGammaMarginals}`, `lines 678–690`):
    `integrable_liftedWeight`, `estWeight`, `estWeight_eq_ite_integral`, `estPlan`,
    `estPlan_real_singleton`, `estPlan_apply`, `isCoupling_estPlan`, `integral_fst_estPlan`,
    `integral_snd_estPlan`.
  - Section 2.3 Definition 2.6 (`lines 334–342`, Eq. (11) `\label{eq:est 2}`), Remark 2.7
    (`lines 346–354`, Eq. (12) `\label{eq:D_theta}`), & Remark 2.8 (`\label{remark: W<D}`,
    `lines 356–358`): `sliceEstEDist`, `sliceEstDist`, `estEDist`, `estDist`,
    `estEDist_rpow_eq_tsum`, `sliceEstEDist_rpow_eq_tsum`,
    `estEDist_rpow_eq_lintegral_sliceEstEDist`, `estDist_rpow_eq_integral_sliceEstDist`,
    `wassersteinEDist_le_estEDist`, `wassersteinDist_le_estDist`.
  - Section 3.2 (`lines 472–480`, Eq. (14) `\label{eq:temp}`): `tempGibbsWeight`,
    `tempSlicingMeasure`, `tempSlicingMeasure_zero`, `absolutelyContinuous_tempSlicingMeasure`,
    `isProbabilityMeasure_tempSlicingMeasure`.
  - Appendix A.2 Proposition A.6 (`\label{prop: convergence of plan}`, `lines 764–799`, Eqs. (18)–
    (19) `\label{aux: >=}`): `tendsto_wassersteinEDist_zero_of_isCompact`,
    `tendsto_wassersteinEDist_of_isCompact`,
    `exists_subseq_tendsto_isOptimalCoupling_of_isCompact`.

## Formalization Notes

None (Definition 2.6 and Remark 2.7 are formalized without needing $\mathrm{supp}(\sigma) =
\mathbb{S}^{d-1}$; see `README.md#formalization-notes` for self-indiscernibility in
Theorem 2.10).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_12176

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Expected sliced transport weights, plans, and coupling marginals -/

theorem integrable_liftedWeight {d : ℕ} (σ : Measure (UnitSphere d)) [IsFiniteMeasure σ]
    {μ₁ μ₂ : Measure (EuclideanVec d)} (hμ₁ : IsDiscreteProbMeasure μ₁)
    (hμ₂ : IsDiscreteProbMeasure μ₂) (x y : EuclideanVec d) :
    Integrable (fun θ : UnitSphere d ↦ liftedWeight θ μ₁ μ₂ x y) σ :=
  Integrable.of_bound (measurable_liftedWeight hμ₁ hμ₂ x y).aestronglyMeasurable 1
    (Eventually.of_forall fun θ ↦ by
      rw [Real.norm_of_nonneg (liftedWeight_nonneg θ μ₁ μ₂ x y)]
      exact hμ₁.liftedWeight_le_one θ hμ₂ x y)

/-- Expected sliced transport weight $U^{\mu^1, \mu^2}(x, y) :=
\int_{\mathbb{S}^{d-1}} u_\theta^{\mu^1, \mu^2}(x, y) \, d\sigma(\theta)$. -/
def estWeight {d : ℕ} (σ : Measure (UnitSphere d))
    (μ₁ μ₂ : Measure (EuclideanVec d)) (x y : EuclideanVec d) : ℝ :=
  ∫ θ, liftedWeight θ μ₁ μ₂ x y ∂σ

theorem estWeight_def {d : ℕ} (σ : Measure (UnitSphere d))
    (μ₁ μ₂ : Measure (EuclideanVec d)) (x y : EuclideanVec d) :
    estWeight σ μ₁ μ₂ x y = ∫ θ, liftedWeight θ μ₁ μ₂ x y ∂σ := by
  rw [estWeight]

/-- Explicit case-split formula factoring $p(x) q(y)$ out of the spherical integral for
$U^{\mu^1, \mu^2}(x, y)$. -/
theorem estWeight_eq_ite_integral {d : ℕ} (σ : Measure (UnitSphere d))
    (μ₁ μ₂ : Measure (EuclideanVec d)) (x y : EuclideanVec d) :
    estWeight σ μ₁ μ₂ x y =
      if atomMass μ₁ x ≠ 0 ∧ atomMass μ₂ y ≠ 0 then
        atomMass μ₁ x * atomMass μ₂ y *
          ∫ θ, (oneDimOptPlan θ μ₁ μ₂).real {(sliceProj θ x, sliceProj θ y)} /
            (fiberMass θ μ₁ x * fiberMass θ μ₂ y) ∂σ
      else 0 := by
  rw [estWeight]
  split_ifs with hxy
  · rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    have hlw : liftedWeight θ μ₁ μ₂ x y =
        (atomMass μ₁ x * atomMass μ₂ y) / (fiberMass θ μ₁ x * fiberMass θ μ₂ y) *
          (oneDimOptPlan θ μ₁ μ₂).real {(sliceProj θ x, sliceProj θ y)} := by
      simp [liftedWeight_def, hxy.1, hxy.2]
    rw [hlw]
    ring
  · have hzero : (fun θ : UnitSphere d ↦ liftedWeight θ μ₁ μ₂ x y) = fun _ ↦ 0 := by
      ext θ
      simp [liftedWeight_def, hxy]
    rw [hzero, integral_zero]

theorem estWeight_nonneg {d : ℕ} (σ : Measure (UnitSphere d))
    (μ₁ μ₂ : Measure (EuclideanVec d)) (x y : EuclideanVec d) :
    0 ≤ estWeight σ μ₁ μ₂ x y :=
  integral_nonneg fun θ ↦ liftedWeight_nonneg θ μ₁ μ₂ x y

theorem estWeight_swap {d : ℕ} (σ : Measure (UnitSphere d))
    (μ₁ μ₂ : Measure (EuclideanVec d)) (x y : EuclideanVec d) :
    estWeight σ μ₁ μ₂ x y = estWeight σ μ₂ μ₁ y x := by
  rw [estWeight, estWeight]
  exact integral_congr_ae (Eventually.of_forall fun θ ↦ liftedWeight_swap θ μ₁ μ₂ x y)

theorem ofReal_estWeight {d : ℕ} (σ : Measure (UnitSphere d)) [IsFiniteMeasure σ]
    {μ₁ μ₂ : Measure (EuclideanVec d)} (hμ₁ : IsDiscreteProbMeasure μ₁)
    (hμ₂ : IsDiscreteProbMeasure μ₂) (x y : EuclideanVec d) :
    ENNReal.ofReal (estWeight σ μ₁ μ₂ x y) =
      ∫⁻ θ, ENNReal.ofReal (liftedWeight θ μ₁ μ₂ x y) ∂σ :=
  ofReal_integral_eq_lintegral_ofReal (integrable_liftedWeight σ hμ₁ hμ₂ x y)
    (Eventually.of_forall fun θ ↦ liftedWeight_nonneg θ μ₁ μ₂ x y)

/-- The Expected Sliced Transport (EST) plan
$\bar\gamma^{\mu^1, \mu^2} = \mathbb{E}_{\theta \sim \sigma}[\gamma_\theta^{\mu^1, \mu^2}] =
\sum_{x \in \mathbb{R}^d} \sum_{y \in \mathbb{R}^d} U^{\mu^1, \mu^2}(x, y) \delta_{(x, y)}$. -/
def estPlan {d : ℕ} (σ : Measure (UnitSphere d))
    (μ₁ μ₂ : Measure (EuclideanVec d)) :
    Measure (EuclideanVec d × EuclideanVec d) :=
  Measure.sum fun x ↦ Measure.sum fun y ↦
    ENNReal.ofReal (estWeight σ μ₁ μ₂ x y) • Measure.dirac (x, y)

theorem estPlan_eq_sum_prod {d : ℕ} (σ : Measure (UnitSphere d))
    (μ₁ μ₂ : Measure (EuclideanVec d)) :
    estPlan σ μ₁ μ₂ = Measure.sum fun z : EuclideanVec d × EuclideanVec d ↦
      ENNReal.ofReal (estWeight σ μ₁ μ₂ z.1 z.2) • Measure.dirac z :=
  Measure.sum_sum _

@[simp]
theorem estPlan_singleton {d : ℕ} (σ : Measure (UnitSphere d))
    (μ₁ μ₂ : Measure (EuclideanVec d)) (x y : EuclideanVec d) :
    estPlan σ μ₁ μ₂ {(x, y)} = ENNReal.ofReal (estWeight σ μ₁ μ₂ x y) := by
  rw [estPlan_eq_sum_prod, Measure.sum_apply _ (measurableSet_singleton (x, y)),
    tsum_eq_single (x, y)]
  · simp
  · intro z hz
    simp [hz]

@[simp]
theorem estPlan_real_singleton {d : ℕ} (σ : Measure (UnitSphere d))
    (μ₁ μ₂ : Measure (EuclideanVec d)) (x y : EuclideanVec d) :
    (estPlan σ μ₁ μ₂).real {(x, y)} = ∫ θ, (liftedPlan θ μ₁ μ₂).real {(x, y)} ∂σ := by
  rw [Measure.real, estPlan_singleton,
    ENNReal.toReal_ofReal (estWeight_nonneg σ μ₁ μ₂ x y), estWeight_def]
  simp_rw [liftedPlan_real_singleton]

theorem map_swap_estPlan {d : ℕ} (σ : Measure (UnitSphere d))
    (μ₁ μ₂ : Measure (EuclideanVec d)) :
    (estPlan σ μ₁ μ₂).map Prod.swap = estPlan σ μ₂ μ₁ := by
  ext B hB
  rw [Measure.map_apply measurable_swap hB, estPlan_eq_sum_prod, estPlan_eq_sum_prod,
    Measure.sum_apply _ (hB.preimage measurable_swap), Measure.sum_apply _ hB,
    ← Equiv.tsum_eq (Equiv.prodComm (EuclideanVec d) (EuclideanVec d))]
  refine tsum_congr fun ⟨y, x⟩ ↦ ?_
  have hB' : MeasurableSet (Prod.swap ⁻¹' B) := hB.preimage measurable_swap
  rw [Equiv.prodComm_apply, Prod.swap_prod_mk, smul_apply, smul_apply,
    Measure.dirac_apply' _ hB', Measure.dirac_apply' _ hB, smul_eq_mul, smul_eq_mul,
    estWeight_swap σ μ₁ μ₂ x y]
  rfl

/-- Lebesgue integral against $\gamma_\theta^{\mu^1, \mu^2}$ reduces to a countable sum over
$\mathrm{atomSupport}(\mu^1) \times \mathrm{atomSupport}(\mu^2)$, hence is Borel-measurable in
$\theta$. -/
theorem lintegral_liftedPlan_eq_tsum_atomSupport {d : ℕ} (θ : UnitSphere d)
    {μ₁ μ₂ : Measure (EuclideanVec d)} (hμ₁ : IsDiscreteProbMeasure μ₁)
    (hμ₂ : IsDiscreteProbMeasure μ₂) (f : EuclideanVec d × EuclideanVec d → ℝ≥0∞) :
    ∫⁻ z, f z ∂(liftedPlan θ μ₁ μ₂) =
      ∑' z : ↥(atomSupport μ₁ ×ˢ atomSupport μ₂),
        ENNReal.ofReal (liftedWeight θ μ₁ μ₂ z.1.1 z.1.2) * f z.1 := by
  have := hμ₁.isProbabilityMeasure
  have := hμ₂.isProbabilityMeasure
  rw [liftedPlan_eq_sum_prod, lintegral_sum_measure]
  have hcompl : (∑' z : ↥(atomSupport μ₁ ×ˢ atomSupport μ₂)ᶜ,
      ∫⁻ w, f w ∂(ENNReal.ofReal (liftedWeight θ μ₁ μ₂ z.1.1 z.1.2) • Measure.dirac z.1)) = 0 := by
    refine tsum_eq_zero_iff.2 fun ⟨z, hz⟩ ↦ ?_
    have hl0 : liftedWeight θ μ₁ μ₂ z.1 z.2 = 0 := by
      have hnot : ¬(atomMass μ₁ z.1 ≠ 0 ∧ atomMass μ₂ z.2 ≠ 0) := fun h ↦
        hz ⟨mem_atomSupport_iff.2 h.1, mem_atomSupport_iff.2 h.2⟩
      simp [liftedWeight_def, hnot]
    simp [hl0]
  rw [← CompleteLattice.summable.tsum_add_tsum_compl
    (s := atomSupport μ₁ ×ˢ atomSupport μ₂) CompleteLattice.summable, hcompl, add_zero]
  refine tsum_congr fun z ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- Tonelli expectation identity $\int^- f \, d\bar\gamma^{\mu^1, \mu^2} =
\int_{\mathbb{S}^{d-1}} \int^- f \, d\gamma_\theta^{\mu^1, \mu^2} \, d\sigma(\theta)$ for any
nonnegative function $f$ on $\mathbb{R}^d \times \mathbb{R}^d$. -/
theorem lintegral_estPlan {d : ℕ} (σ : Measure (UnitSphere d)) [IsFiniteMeasure σ]
    {μ₁ μ₂ : Measure (EuclideanVec d)} (hμ₁ : IsDiscreteProbMeasure μ₁)
    (hμ₂ : IsDiscreteProbMeasure μ₂) (f : EuclideanVec d × EuclideanVec d → ℝ≥0∞) :
    ∫⁻ z, f z ∂(estPlan σ μ₁ μ₂) =
      ∫⁻ θ, ∫⁻ z, f z ∂(liftedPlan θ μ₁ μ₂) ∂σ := by
  have := hμ₁.isProbabilityMeasure
  have := hμ₂.isProbabilityMeasure
  have hS_cnt : (atomSupport μ₁ ×ˢ atomSupport μ₂).Countable :=
    hμ₁.countable_atomSupport.prod hμ₂.countable_atomSupport
  have : Countable ↥(atomSupport μ₁ ×ˢ atomSupport μ₂) := hS_cnt.to_subtype
  rw [estPlan_eq_sum_prod, lintegral_sum_measure]
  have hcompl : (∑' z : ↥(atomSupport μ₁ ×ˢ atomSupport μ₂)ᶜ,
      ∫⁻ w, f w ∂(ENNReal.ofReal (estWeight σ μ₁ μ₂ z.1.1 z.1.2) • Measure.dirac z.1)) = 0 := by
    refine tsum_eq_zero_iff.2 fun ⟨z, hz⟩ ↦ ?_
    have he0 : estWeight σ μ₁ μ₂ z.1 z.2 = 0 := by
      have hnot : ¬(atomMass μ₁ z.1 ≠ 0 ∧ atomMass μ₂ z.2 ≠ 0) := fun h ↦
        hz ⟨mem_atomSupport_iff.2 h.1, mem_atomSupport_iff.2 h.2⟩
      simp [estWeight_eq_ite_integral, hnot]
    simp [he0]
  rw [← CompleteLattice.summable.tsum_add_tsum_compl
    (s := atomSupport μ₁ ×ˢ atomSupport μ₂) CompleteLattice.summable, hcompl, add_zero]
  simp_rw [lintegral_liftedPlan_eq_tsum_atomSupport _ hμ₁ hμ₂ f]
  rw [lintegral_tsum (fun z : ↥(atomSupport μ₁ ×ˢ atomSupport μ₂) ↦
    ((measurable_liftedWeight hμ₁ hμ₂ z.1.1 z.1.2).ennreal_ofReal.mul_const (f z.1)).aemeasurable)]
  refine tsum_congr fun z ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, lintegral_mul_const _
    (measurable_liftedWeight hμ₁ hμ₂ z.1.1 z.1.2).ennreal_ofReal,
    ofReal_estWeight σ hμ₁ hμ₂ z.1.1 z.1.2]

/-- Measurable-set expectation formula $\bar\gamma^{\mu^1, \mu^2}(B) =
\int_{\mathbb{S}^{d-1}} \gamma_\theta^{\mu^1, \mu^2}(B) \, d\sigma(\theta)$ for finite $\sigma$. -/
theorem estPlan_apply {d : ℕ} (σ : Measure (UnitSphere d)) [IsFiniteMeasure σ]
    {μ₁ μ₂ : Measure (EuclideanVec d)} (hμ₁ : IsDiscreteProbMeasure μ₁)
    (hμ₂ : IsDiscreteProbMeasure μ₂) {B : Set (EuclideanVec d × EuclideanVec d)}
    (hB : MeasurableSet B) :
    estPlan σ μ₁ μ₂ B = ∫⁻ θ, liftedPlan θ μ₁ μ₂ B ∂σ := by
  rw [← lintegral_indicator_one hB, lintegral_estPlan σ hμ₁ hμ₂]
  refine lintegral_congr fun θ ↦ lintegral_indicator_one hB

/-- For any probability measure $\sigma \in \mathcal{P}(\mathbb{S}^{d-1})$ and discrete probability
measures $\mu^1, \mu^2$ on $\mathbb{R}^d$, the EST plan $\bar\gamma^{\mu^1, \mu^2}$ belongs to
$\Gamma(\mu^1, \mu^2)$. -/
theorem isCoupling_estPlan {d : ℕ} (σ : Measure (UnitSphere d)) [IsProbabilityMeasure σ]
    {μ₁ μ₂ : Measure (EuclideanVec d)} (hμ₁ : IsDiscreteProbMeasure μ₁)
    (hμ₂ : IsDiscreteProbMeasure μ₂) :
    TauCeti.IsCoupling (estPlan σ μ₁ μ₂) μ₁ μ₂ := by
  refine ⟨?_, ?_⟩
  · ext B hB
    rw [Measure.fst_apply hB, estPlan_apply σ hμ₁ hμ₂ (hB.preimage measurable_fst)]
    have hconst : ∀ θ : UnitSphere d,
        liftedPlan θ μ₁ μ₂ (Prod.fst ⁻¹' B) = μ₁ B := fun θ ↦ by
      rw [← Measure.fst_apply hB, (isCoupling_liftedPlan θ hμ₁ hμ₂).fst_eq]
    simp_rw [hconst, lintegral_const, measure_univ, mul_one]
  · ext B hB
    rw [Measure.snd_apply hB, estPlan_apply σ hμ₁ hμ₂ (hB.preimage measurable_snd)]
    have hconst : ∀ θ : UnitSphere d,
        liftedPlan θ μ₁ μ₂ (Prod.snd ⁻¹' B) = μ₂ B := fun θ ↦ by
      rw [← Measure.snd_apply hB, (isCoupling_liftedPlan θ hμ₁ hμ₂).snd_eq]
    simp_rw [hconst, lintegral_const, measure_univ, mul_one]

/-- First-marginal Bochner integral identity $\int \varphi(x) \, d\bar\gamma^{\mu^1, \mu^2}(x, y)
= \int \varphi(x) \, d\mu^1(x)$ for a.e.-strongly-measurable $\varphi$. -/
theorem integral_fst_estPlan {d : ℕ} (σ : Measure (UnitSphere d)) [IsProbabilityMeasure σ]
    {μ₁ μ₂ : Measure (EuclideanVec d)} (hμ₁ : IsDiscreteProbMeasure μ₁)
    (hμ₂ : IsDiscreteProbMeasure μ₂) {φ : EuclideanVec d → ℝ}
    (hφ : AEStronglyMeasurable φ μ₁) :
    ∫ z, φ z.1 ∂(estPlan σ μ₁ μ₂) = ∫ x, φ x ∂μ₁ := by
  have hfst : (estPlan σ μ₁ μ₂).map Prod.fst = μ₁ := (isCoupling_estPlan σ hμ₁ hμ₂).fst_eq
  conv_rhs => rw [← hfst]
  exact (integral_map measurable_fst.aemeasurable (by rwa [hfst])).symm

/-- Second-marginal Bochner integral identity $\int \psi(y) \, d\bar\gamma^{\mu^1, \mu^2}(x, y)
= \int \psi(y) \, d\mu^2(y)$ for a.e.-strongly-measurable $\psi$. -/
theorem integral_snd_estPlan {d : ℕ} (σ : Measure (UnitSphere d)) [IsProbabilityMeasure σ]
    {μ₁ μ₂ : Measure (EuclideanVec d)} (hμ₁ : IsDiscreteProbMeasure μ₁)
    (hμ₂ : IsDiscreteProbMeasure μ₂) {ψ : EuclideanVec d → ℝ}
    (hψ : AEStronglyMeasurable ψ μ₂) :
    ∫ z, ψ z.2 ∂(estPlan σ μ₁ μ₂) = ∫ y, ψ y ∂μ₂ := by
  have hsnd : (estPlan σ μ₁ μ₂).map Prod.snd = μ₂ := (isCoupling_estPlan σ hμ₁ hμ₂).snd_eq
  conv_rhs => rw [← hsnd]
  exact (integral_map measurable_snd.aemeasurable (by rwa [hsnd])).symm

/-! ### 2. EST discrepancy, directional slice cost, and Wasserstein lower bound -/

/-- Extended-real directional sliced transport cost $\mathcal{D}_p(\mu^1, \mu^2; \theta)$ induced
by the lifted plan $\gamma_\theta^{\mu^1, \mu^2}$. -/
def sliceEstEDist {d : ℕ} (p : ℝ) (θ : UnitSphere d)
    (μ₁ μ₂ : Measure (EuclideanVec d)) : ℝ≥0∞ :=
  (∫⁻ z, edist z.1 z.2 ^ p ∂(liftedPlan θ μ₁ μ₂)) ^ (1 / p)

/-- Real-valued directional sliced transport cost $\mathcal{D}_p(\mu^1, \mu^2; \theta)$. -/
def sliceEstDist {d : ℕ} (p : ℝ) (θ : UnitSphere d)
    (μ₁ μ₂ : Measure (EuclideanVec d)) : ℝ :=
  (sliceEstEDist p θ μ₁ μ₂).toReal

/-- Extended-real Expected Sliced Transport (EST) discrepancy $\mathcal{D}_p(\mu^1, \mu^2)$
induced by $\bar\gamma^{\mu^1, \mu^2}$. -/
def estEDist {d : ℕ} (p : ℝ) (σ : Measure (UnitSphere d))
    (μ₁ μ₂ : Measure (EuclideanVec d)) : ℝ≥0∞ :=
  (∫⁻ z, edist z.1 z.2 ^ p ∂(estPlan σ μ₁ μ₂)) ^ (1 / p)

/-- Real-valued Expected Sliced Transport (EST) discrepancy $\mathcal{D}_p(\mu^1, \mu^2)$. -/
def estDist {d : ℕ} (p : ℝ) (σ : Measure (UnitSphere d))
    (μ₁ μ₂ : Measure (EuclideanVec d)) : ℝ :=
  (estEDist p σ μ₁ μ₂).toReal

theorem sliceEstEDist_def {d : ℕ} (p : ℝ) (θ : UnitSphere d)
    (μ₁ μ₂ : Measure (EuclideanVec d)) :
    sliceEstEDist p θ μ₁ μ₂ = (∫⁻ z, edist z.1 z.2 ^ p ∂(liftedPlan θ μ₁ μ₂)) ^ (1 / p) := by
  rw [sliceEstEDist]

theorem sliceEstDist_def {d : ℕ} (p : ℝ) (θ : UnitSphere d)
    (μ₁ μ₂ : Measure (EuclideanVec d)) :
    sliceEstDist p θ μ₁ μ₂ = (sliceEstEDist p θ μ₁ μ₂).toReal := by
  rw [sliceEstDist]

theorem estEDist_def {d : ℕ} (p : ℝ) (σ : Measure (UnitSphere d))
    (μ₁ μ₂ : Measure (EuclideanVec d)) :
    estEDist p σ μ₁ μ₂ = (∫⁻ z, edist z.1 z.2 ^ p ∂(estPlan σ μ₁ μ₂)) ^ (1 / p) := by
  rw [estEDist]

theorem estDist_def {d : ℕ} (p : ℝ) (σ : Measure (UnitSphere d))
    (μ₁ μ₂ : Measure (EuclideanVec d)) :
    estDist p σ μ₁ μ₂ = (estEDist p σ μ₁ μ₂).toReal := by
  rw [estDist]

theorem sliceEstDist_nonneg {d : ℕ} (p : ℝ) (θ : UnitSphere d)
    (μ₁ μ₂ : Measure (EuclideanVec d)) :
    0 ≤ sliceEstDist p θ μ₁ μ₂ :=
  ENNReal.toReal_nonneg

theorem estDist_nonneg {d : ℕ} (p : ℝ) (σ : Measure (UnitSphere d))
    (μ₁ μ₂ : Measure (EuclideanVec d)) :
    0 ≤ estDist p σ μ₁ μ₂ :=
  ENNReal.toReal_nonneg

theorem sliceEstEDist_rpow {d : ℕ} {p : ℝ} (hp : 0 < p) (θ : UnitSphere d)
    (μ₁ μ₂ : Measure (EuclideanVec d)) :
    sliceEstEDist p θ μ₁ μ₂ ^ p = ∫⁻ z, edist z.1 z.2 ^ p ∂(liftedPlan θ μ₁ μ₂) := by
  rw [sliceEstEDist, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

theorem estEDist_rpow {d : ℕ} {p : ℝ} (hp : 0 < p) (σ : Measure (UnitSphere d))
    (μ₁ μ₂ : Measure (EuclideanVec d)) :
    estEDist p σ μ₁ μ₂ ^ p = ∫⁻ z, edist z.1 z.2 ^ p ∂(estPlan σ μ₁ μ₂) := by
  rw [estEDist, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- Iterated double-sum representation of $\mathcal{D}_p(\mu^1, \mu^2)^p$ over
$\mathbb{R}^d \times \mathbb{R}^d$ for $p > 0$. -/
theorem estEDist_rpow_eq_tsum {d : ℕ} {p : ℝ} (hp : 0 < p) (σ : Measure (UnitSphere d))
    (μ₁ μ₂ : Measure (EuclideanVec d)) :
    estEDist p σ μ₁ μ₂ ^ p =
      ∑' x : EuclideanVec d, ∑' y : EuclideanVec d,
        edist x y ^ p * estPlan σ μ₁ μ₂ {(x, y)} := by
  simp_rw [estPlan_singleton]
  rw [estEDist_rpow hp, estPlan, lintegral_sum_measure]
  refine tsum_congr fun x ↦ ?_
  rw [lintegral_sum_measure]
  refine tsum_congr fun y ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]

/-- Iterated double-sum representation of $\mathcal{D}_p(\mu^1, \mu^2; \theta)^p$ over
$\mathbb{R}^d \times \mathbb{R}^d$ for $p > 0$. -/
theorem sliceEstEDist_rpow_eq_tsum {d : ℕ} {p : ℝ} (hp : 0 < p) (θ : UnitSphere d)
    (μ₁ μ₂ : Measure (EuclideanVec d)) :
    sliceEstEDist p θ μ₁ μ₂ ^ p =
      ∑' x : EuclideanVec d, ∑' y : EuclideanVec d,
        edist x y ^ p * liftedPlan θ μ₁ μ₂ {(x, y)} := by
  simp_rw [liftedPlan_singleton]
  rw [sliceEstEDist_rpow hp, liftedPlan_eq_sum_prod, lintegral_sum_measure, tsum_prod']
  refine tsum_congr fun x ↦ tsum_congr fun y ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]

theorem estEDist_comm {d : ℕ} (p : ℝ) (σ : Measure (UnitSphere d))
    (μ₁ μ₂ : Measure (EuclideanVec d)) :
    estEDist p σ μ₁ μ₂ = estEDist p σ μ₂ μ₁ := by
  rw [estEDist, estEDist, ← map_swap_estPlan σ μ₁ μ₂,
    lintegral_map (measurable_edist.pow_const p) measurable_swap]
  congr 2
  ext ⟨x, y⟩
  simp [edist_comm]

theorem estDist_comm {d : ℕ} (p : ℝ) (σ : Measure (UnitSphere d))
    (μ₁ μ₂ : Measure (EuclideanVec d)) :
    estDist p σ μ₁ μ₂ = estDist p σ μ₂ μ₁ := by
  rw [estDist, estDist, estEDist_comm]

theorem measurable_sliceEstEDist {d : ℕ} (p : ℝ)
    {μ₁ μ₂ : Measure (EuclideanVec d)} (hμ₁ : IsDiscreteProbMeasure μ₁)
    (hμ₂ : IsDiscreteProbMeasure μ₂) :
    Measurable (fun θ : UnitSphere d ↦ sliceEstEDist p θ μ₁ μ₂) := by
  let S := atomSupport μ₁ ×ˢ atomSupport μ₂
  have hS_cnt : S.Countable := hμ₁.countable_atomSupport.prod hμ₂.countable_atomSupport
  have : Countable ↥S := hS_cnt.to_subtype
  have heq : (fun θ : UnitSphere d ↦ ∫⁻ z, edist z.1 z.2 ^ p ∂(liftedPlan θ μ₁ μ₂)) =
      fun θ ↦ ∑' z : ↥S, ENNReal.ofReal (liftedWeight θ μ₁ μ₂ z.1.1 z.1.2) *
        edist z.1.1 z.1.2 ^ p :=
    funext fun θ ↦ lintegral_liftedPlan_eq_tsum_atomSupport θ hμ₁ hμ₂ _
  have hmeas_int : Measurable (fun θ : UnitSphere d ↦
      ∫⁻ z, edist z.1 z.2 ^ p ∂(liftedPlan θ μ₁ μ₂)) := by
    rw [heq]
    exact Measurable.tsum fun z ↦
      (measurable_liftedWeight hμ₁ hμ₂ z.1.1 z.1.2).ennreal_ofReal.mul_const _
  exact hmeas_int.pow_const (1 / p)

theorem measurable_sliceEstDist {d : ℕ} (p : ℝ)
    {μ₁ μ₂ : Measure (EuclideanVec d)} (hμ₁ : IsDiscreteProbMeasure μ₁)
    (hμ₂ : IsDiscreteProbMeasure μ₂) :
    Measurable (fun θ : UnitSphere d ↦ sliceEstDist p θ μ₁ μ₂) :=
  (measurable_sliceEstEDist p hμ₁ hμ₂).ennreal_toReal

/-- Extended-real slice-expectation identity
$\mathcal{D}_p(\mu^1, \mu^2)^p = \int_{\mathbb{S}^{d-1}} \mathcal{D}_p(\mu^1, \mu^2; \theta)^p \,
d\sigma(\theta)$ for $p > 0$ and finite $\sigma$. -/
theorem estEDist_rpow_eq_lintegral_sliceEstEDist {d : ℕ} {p : ℝ} (hp : 0 < p)
    (σ : Measure (UnitSphere d)) [IsFiniteMeasure σ]
    {μ₁ μ₂ : Measure (EuclideanVec d)} (hμ₁ : IsDiscreteProbMeasure μ₁)
    (hμ₂ : IsDiscreteProbMeasure μ₂) :
    estEDist p σ μ₁ μ₂ ^ p = ∫⁻ θ, sliceEstEDist p θ μ₁ μ₂ ^ p ∂σ := by
  rw [estEDist_rpow hp, lintegral_estPlan σ hμ₁ hμ₂]
  refine lintegral_congr fun θ ↦ (sliceEstEDist_rpow hp θ μ₁ μ₂).symm

/-- Finiteness of $\mathcal{D}_p(\mu^1, \mu^2)$ whenever $\mu^1, \mu^2$ have finite $p$-moments
($p > 0$). -/
theorem estEDist_ne_top_of_hasFiniteMoment {d : ℕ} {p : ℝ} (hp : 0 < p)
    (σ : Measure (UnitSphere d)) [IsProbabilityMeasure σ]
    {μ₁ μ₂ : Measure (EuclideanVec d)} (hμ₁ : IsDiscreteProbMeasure μ₁)
    (hμ₂ : IsDiscreteProbMeasure μ₂)
    (hm₁ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ₁)
    (hm₂ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ₂) :
    estEDist p σ μ₁ μ₂ ≠ ∞ := by
  have := hμ₁.isProbabilityMeasure
  have := hμ₂.isProbabilityMeasure
  have hcoup := isCoupling_estPlan σ hμ₁ hμ₂
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.mp hm₁
  have hmem : MemLp (fun z : EuclideanVec d × EuclideanVec d ↦ edist z.1 z.2)
      (ENNReal.ofReal p) (estPlan σ μ₁ μ₂) :=
    (TauCeti.memLp_edist_iff_hasFiniteMoment_of_isCoupling measurable_edist hcoup hx₀).2 hm₂
  have hlp_lt : eLpNorm (fun z : EuclideanVec d × EuclideanVec d ↦ edist z.1 z.2)
      (ENNReal.ofReal p) (estPlan σ μ₁ μ₂) < ∞ := hmem.eLpNorm_lt_top
  have hrpow_eq := TauCeti.eLpNorm_rpow_eq_lintegral (μ := estPlan σ μ₁ μ₂)
    hp_ne_zero hp_ne_top measurable_edist.aemeasurable
  rw [ENNReal.toReal_ofReal hp.le] at hrpow_eq
  have hint_ne_top : ∫⁻ z, edist z.1 z.2 ^ p ∂(estPlan σ μ₁ μ₂) ≠ ∞ := by
    rw [← hrpow_eq]
    exact ENNReal.rpow_ne_top_of_nonneg hp.le hlp_lt.ne
  rw [estEDist]
  exact ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hp.le) hint_ne_top

theorem sliceEstEDist_ne_top_of_hasFiniteMoment {d : ℕ} {p : ℝ} (hp : 0 < p)
    (θ : UnitSphere d) {μ₁ μ₂ : Measure (EuclideanVec d)}
    (hμ₁ : IsDiscreteProbMeasure μ₁) (hμ₂ : IsDiscreteProbMeasure μ₂)
    (hm₁ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ₁)
    (hm₂ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ₂) :
    sliceEstEDist p θ μ₁ μ₂ ≠ ∞ := by
  have := hμ₁.isProbabilityMeasure
  have := hμ₂.isProbabilityMeasure
  have hcoup := isCoupling_liftedPlan θ hμ₁ hμ₂
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.mp hm₁
  have hmem : MemLp (fun z : EuclideanVec d × EuclideanVec d ↦ edist z.1 z.2)
      (ENNReal.ofReal p) (liftedPlan θ μ₁ μ₂) :=
    (TauCeti.memLp_edist_iff_hasFiniteMoment_of_isCoupling measurable_edist hcoup hx₀).2 hm₂
  have hrpow_eq := TauCeti.eLpNorm_rpow_eq_lintegral (μ := liftedPlan θ μ₁ μ₂)
    hp_ne_zero hp_ne_top measurable_edist.aemeasurable
  rw [ENNReal.toReal_ofReal hp.le] at hrpow_eq
  have hint_ne_top : ∫⁻ z, edist z.1 z.2 ^ p ∂(liftedPlan θ μ₁ μ₂) ≠ ∞ := by
    rw [← hrpow_eq]
    exact ENNReal.rpow_ne_top_of_nonneg hp.le hmem.eLpNorm_lt_top.ne
  rw [sliceEstEDist]
  exact ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hp.le) hint_ne_top

/-- Real-valued slice-expectation identity
$\mathcal{D}_p(\mu^1, \mu^2)^p = \int_{\mathbb{S}^{d-1}} \mathcal{D}_p(\mu^1, \mu^2; \theta)^p \,
d\sigma(\theta)$ whenever $p > 0$, $\sigma \in \mathcal{P}(\mathbb{S}^{d-1})$, and $\mu^1, \mu^2$
are discrete probability measures with finite $p$-moments. -/
theorem estDist_rpow_eq_integral_sliceEstDist {d : ℕ} {p : ℝ} (hp : 0 < p)
    (σ : Measure (UnitSphere d)) [IsProbabilityMeasure σ]
    {μ₁ μ₂ : Measure (EuclideanVec d)} (hμ₁ : IsDiscreteProbMeasure μ₁)
    (hμ₂ : IsDiscreteProbMeasure μ₂)
    (hm₁ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ₁)
    (hm₂ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ₂) :
    estDist p σ μ₁ μ₂ ^ p = ∫ θ, sliceEstDist p θ μ₁ μ₂ ^ p ∂σ := by
  have hest_fin := estEDist_ne_top_of_hasFiniteMoment hp σ hμ₁ hμ₂ hm₁ hm₂
  have hslice_fin : ∀ θ, sliceEstEDist p θ μ₁ μ₂ ≠ ∞ :=
    fun θ ↦ sliceEstEDist_ne_top_of_hasFiniteMoment hp θ hμ₁ hμ₂ hm₁ hm₂
  have hint_lt : ∫⁻ θ, sliceEstEDist p θ μ₁ μ₂ ^ p ∂σ < ∞ := by
    rw [← estEDist_rpow_eq_lintegral_sliceEstEDist hp σ hμ₁ hμ₂]
    exact (ENNReal.rpow_ne_top_of_nonneg hp.le hest_fin).lt_top
  have hofReal : ∀ θ : UnitSphere d,
      ENNReal.ofReal (sliceEstDist p θ μ₁ μ₂ ^ p) = sliceEstEDist p θ μ₁ μ₂ ^ p := fun θ ↦ by
    rw [sliceEstDist, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
      ENNReal.ofReal_toReal (hslice_fin θ)]
  have hint : Integrable (fun θ : UnitSphere d ↦ sliceEstDist p θ μ₁ μ₂ ^ p) σ := by
    refine ⟨((measurable_sliceEstDist p hμ₁ hμ₂).pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun θ ↦
      Real.rpow_nonneg (sliceEstDist_nonneg p θ μ₁ μ₂) p)]
    simpa [hofReal] using hint_lt
  rw [estDist, ENNReal.toReal_rpow, estEDist_rpow_eq_lintegral_sliceEstEDist hp σ hμ₁ hμ₂,
    ← lintegral_congr hofReal,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun θ ↦
      Real.rpow_nonneg (sliceEstDist_nonneg p θ μ₁ μ₂) p),
    ENNReal.toReal_ofReal (integral_nonneg fun θ ↦
      Real.rpow_nonneg (sliceEstDist_nonneg p θ μ₁ μ₂) p)]

/-- Extended-real Wasserstein lower bound $W_p(\mu^1, \mu^2) \le \mathcal{D}_p(\mu^1, \mu^2)$ for
$p > 0$, $\sigma \in \mathcal{P}(\mathbb{S}^{d-1})$, and discrete probability measures
$\mu^1, \mu^2$. -/
theorem wassersteinEDist_le_estEDist {d : ℕ} {p : ℝ} (hp : 0 < p)
    (σ : Measure (UnitSphere d)) [IsProbabilityMeasure σ]
    {μ₁ μ₂ : Measure (EuclideanVec d)} (hμ₁ : IsDiscreteProbMeasure μ₁)
    (hμ₂ : IsDiscreteProbMeasure μ₂) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ₁ μ₂ ≤ estEDist p σ μ₁ μ₂ := by
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  calc TauCeti.wassersteinEDist (ENNReal.ofReal p) μ₁ μ₂
      = TauCeti.transportCost
          (fun z : EuclideanVec d × EuclideanVec d ↦ edist z.1 z.2 ^ (ENNReal.ofReal p).toReal)
          μ₁ μ₂ ^ (1 / (ENNReal.ofReal p).toReal) :=
        TauCeti.wassersteinEDist_eq_transportCost_rpow measurable_edist hp_ne_zero hp_ne_top μ₁ μ₂
    _ = TauCeti.transportCost
          (fun z : EuclideanVec d × EuclideanVec d ↦ edist z.1 z.2 ^ p) μ₁ μ₂ ^ (1 / p) := by
        rw [ENNReal.toReal_ofReal hp.le]
    _ ≤ (∫⁻ z, edist z.1 z.2 ^ p ∂(estPlan σ μ₁ μ₂)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow
          (TauCeti.transportCost_le_lintegral (isCoupling_estPlan σ hμ₁ hμ₂) _)
          (one_div_nonneg.2 hp.le)
    _ = estEDist p σ μ₁ μ₂ := rfl

/-- Real-valued Wasserstein lower bound $W_p(\mu^1, \mu^2) \le \mathcal{D}_p(\mu^1, \mu^2)$ when
$p > 0$ and $\mathcal{D}_p(\mu^1, \mu^2) < \infty$. -/
theorem wassersteinDist_le_estDist {d : ℕ} {p : ℝ} (hp : 0 < p)
    (σ : Measure (UnitSphere d)) [IsProbabilityMeasure σ]
    {μ₁ μ₂ : Measure (EuclideanVec d)} (hμ₁ : IsDiscreteProbMeasure μ₁)
    (hμ₂ : IsDiscreteProbMeasure μ₂) (hfin : estEDist p σ μ₁ μ₂ ≠ ∞) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ₁ μ₂).toReal ≤ estDist p σ μ₁ μ₂ :=
  ENNReal.toReal_mono hfin (wassersteinEDist_le_estEDist hp σ hμ₁ hμ₂)

/-! ### 3. Gibbs temperature slicing measure $\sigma_\tau$ -/

/-- Unnormalized Gibbs density $w_\tau(\theta) = \exp(-\tau \mathcal{D}_p(\mu^1, \mu^2; \theta)^p)$
on $\mathbb{S}^{d-1}$. -/
def tempGibbsWeight {d : ℕ} (p τ : ℝ) (μ₁ μ₂ : Measure (EuclideanVec d))
    (θ : UnitSphere d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-τ * sliceEstDist p θ μ₁ μ₂ ^ p))

/-- The Gibbs temperature-weighted averaging measure
$d\sigma_\tau(\theta) = \frac{e^{-\tau \mathcal{D}_p^p(\mu^1, \mu^2; \theta)}}
{\int_{\mathbb{S}^{d-1}} e^{-\tau \mathcal{D}_p^p(\mu^1, \mu^2; \theta')} d\theta'} d\theta$ on
$\mathbb{S}^{d-1}$. -/
def tempSlicingMeasure {d : ℕ} (p τ : ℝ) (μ₁ μ₂ : Measure (EuclideanVec d)) :
    Measure (UnitSphere d) :=
  let U := TauCeti.Probability.uniformSphereMeasure (EuclideanVec d)
  let Z := ∫⁻ θ, tempGibbsWeight p τ μ₁ μ₂ θ ∂U
  Z⁻¹ • U.withDensity (tempGibbsWeight p τ μ₁ μ₂)

/-- At $\tau = 0$ and $d \ge 1$, the temperature slicing measure reduces to the uniform sphere
measure $\sigma_0 = \mathcal{U}(\mathbb{S}^{d-1})$. -/
theorem tempSlicingMeasure_zero {d : ℕ} [NeZero d] (p : ℝ)
    (μ₁ μ₂ : Measure (EuclideanVec d)) :
    tempSlicingMeasure p 0 μ₁ μ₂ =
      TauCeti.Probability.uniformSphereMeasure (EuclideanVec d) := by
  have : Nontrivial (EuclideanVec d) := by
    have hd : 0 < d := NeZero.pos d
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hw : tempGibbsWeight p 0 μ₁ μ₂ = 1 := by
    ext θ
    simp [tempGibbsWeight]
  simp [tempSlicingMeasure, hw]

/-- For every $\tau \in \mathbb{R}$, $\sigma_\tau \ll \mathcal{U}(\mathbb{S}^{d-1})$. -/
theorem absolutelyContinuous_tempSlicingMeasure {d : ℕ} (p τ : ℝ)
    (μ₁ μ₂ : Measure (EuclideanVec d)) :
    tempSlicingMeasure p τ μ₁ μ₂ ≪
      TauCeti.Probability.uniformSphereMeasure (EuclideanVec d) :=
  (withDensity_absolutelyContinuous _ _).smul_left _

/-- For $d \ge 1$, $\tau \ge 0$, and discrete probability measures $\mu^1, \mu^2$,
$\sigma_\tau \in \mathcal{P}(\mathbb{S}^{d-1})$ is a probability measure on $\mathbb{S}^{d-1}$. -/
theorem isProbabilityMeasure_tempSlicingMeasure {d : ℕ} [NeZero d] (p : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) {μ₁ μ₂ : Measure (EuclideanVec d)}
    (hμ₁ : IsDiscreteProbMeasure μ₁) (hμ₂ : IsDiscreteProbMeasure μ₂) :
    IsProbabilityMeasure (tempSlicingMeasure p τ μ₁ μ₂) := by
  have : Nontrivial (EuclideanVec d) := by
    have hd : 0 < d := NeZero.pos d
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  let U := TauCeti.Probability.uniformSphereMeasure (EuclideanVec d)
  have hmeas_w : Measurable (tempGibbsWeight p τ μ₁ μ₂) := by
    unfold tempGibbsWeight
    exact (((measurable_sliceEstDist p hμ₁ hμ₂).pow_const p).const_mul (-τ)).exp.ennreal_ofReal
  have hw_le_one : ∀ θ : UnitSphere d, tempGibbsWeight p τ μ₁ μ₂ θ ≤ 1 := fun θ ↦ by
    unfold tempGibbsWeight
    have hnonpos : -τ * sliceEstDist p θ μ₁ μ₂ ^ p ≤ 0 := by
      have hr : 0 ≤ sliceEstDist p θ μ₁ μ₂ ^ p :=
        Real.rpow_nonneg (sliceEstDist_nonneg p θ μ₁ μ₂) p
      nlinarith
    exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 hnonpos)
  have hZ_ne_zero : ∫⁻ θ, tempGibbsWeight p τ μ₁ μ₂ θ ∂U ≠ 0 := by
    intro h0
    have hae := (lintegral_eq_zero_iff hmeas_w).1 h0
    have hexp_pos : ∀ θ : UnitSphere d, tempGibbsWeight p τ μ₁ μ₂ θ ≠ 0 := fun θ ↦
      (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    have huniv : U {θ : UnitSphere d | tempGibbsWeight p τ μ₁ μ₂ θ = 0}ᶜ = 0 := hae
    have hset : {θ : UnitSphere d | tempGibbsWeight p τ μ₁ μ₂ θ = 0}ᶜ = univ :=
      eq_univ_iff_forall.2 hexp_pos
    rw [hset, measure_univ] at huniv
    exact one_ne_zero huniv
  have hZ_ne_top : ∫⁻ θ, tempGibbsWeight p τ μ₁ μ₂ θ ∂U ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∫⁻ θ, tempGibbsWeight p τ μ₁ μ₂ θ ∂U
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂U := lintegral_mono hw_le_one
      _ = 1 := by simp [U]
  refine ⟨?_⟩
  rw [tempSlicingMeasure, smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hZ_ne_zero hZ_ne_top

/-! ### 4. Stability of optimal transport plans on compact sets -/

/-- For Borel probability measures on a separable metric space $X$ concentrated on a common compact
subset $\Omega \subseteq X$, weak* convergence $\mu_n \rightharpoonup^* \mu$ implies
$W_p(\mu_n, \mu) \to 0$ for every $0 < p < \infty$. -/
theorem tendsto_wassersteinEDist_zero_of_isCompact
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.SeparableSpace X]
    {Ω : Set X} (hΩ : IsCompact Ω) {p : ℝ} (hp : 0 < p)
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hconv : Tendsto μs atTop (𝓝 μ))
    (hsupp_s : ∀ n, (μs n : Measure X) Ωᶜ = 0) (hsupp : (μ : Measure X) Ωᶜ = 0) :
    Tendsto (fun n ↦ TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (μs n : Measure X) (μ : Measure X)) atTop (𝓝 0) := by
  obtain ⟨x₀⟩ : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  obtain ⟨R, hR⟩ := hΩ.isBounded.subset_closedBall x₀
  let r : ℝ≥0 := Real.toNNReal (max R 0)
  have hsub_compl : {y : X | r < nndist x₀ y} ⊆ Ωᶜ := fun y hy hyΩ ↦
    (not_lt_of_ge <| NNReal.coe_le_coe.1 <| by
      rw [coe_nndist, dist_comm]
      exact (Metric.mem_closedBall.1 (hR hyΩ)).trans
        ((le_max_left R 0).trans (Real.le_coe_toNNReal _))) hy
  have htail_zero : ∀ (ν : Measure X), ν Ωᶜ = 0 →
      ∫⁻ y in {y : X | r < nndist x₀ y}, edist x₀ y ^ p ∂ν = 0 := fun ν hν ↦ by
    rw [Measure.restrict_eq_zero.2 (measure_mono_null hsub_compl hν), lintegral_zero_measure]
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hμ_fin : ∫⁻ y, edist x₀ y ^ (ENNReal.ofReal p).toReal ∂(μ : Measure X) ≠ ∞ := by
    rw [htoReal]
    refine ne_top_of_le_ne_top ?_
      (TauCeti.lintegral_edist_rpow_le_add hp.le (μ : Measure X) x₀ r)
    rw [htail_zero (μ : Measure X) hsupp, add_zero]
    exact ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.coe_ne_top
  have hmom : Tendsto
      (fun n ↦ ∫⁻ y, edist x₀ y ^ (ENNReal.ofReal p).toReal ∂(μs n : Measure X))
      atTop (𝓝 (∫⁻ y, edist x₀ y ^ (ENNReal.ofReal p).toReal ∂(μ : Measure X))) := by
    rw [htoReal]
    exact TauCeti.tendsto_lintegral_edist_rpow hp hconv x₀ fun _ _ ↦
      ⟨r, Eventually.of_forall fun n ↦ by rw [htail_zero _ (hsupp_s n)]; exact zero_le⟩
  exact TauCeti.tendsto_wassersteinEDist_of_tendsto_probabilityMeasure_of_tendsto_lintegral
    hp0 hp_top hconv x₀ hμ_fin hmom

private theorem transportCost_edist_rpow_eq_wassersteinEDist_rpow
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {p : ℝ} (hp : 0 < p) (ν₁ ν₂ : Measure X) :
    TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p) ν₁ ν₂ =
      TauCeti.wassersteinEDist (ENNReal.ofReal p) ν₁ ν₂ ^ p := by
  simpa [ENNReal.toReal_ofReal hp.le] using
    (TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist
      (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top ν₁ ν₂).symm

/-- Joint weak* continuity $W_p(\mu_n^1, \mu_n^2) \to W_p(\mu^1, \mu^2)$ for $1 \le p < \infty$ on
a Polish metric space $X$ when all probability measures are concentrated on a compact subset
$\Omega \subseteq X$. -/
theorem tendsto_wassersteinEDist_of_isCompact
    {X : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {Ω : Set X} (hΩ : IsCompact Ω) {p : ℝ} (hp : 1 ≤ p)
    {μ₁s μ₂s : ℕ → ProbabilityMeasure X} {μ₁ μ₂ : ProbabilityMeasure X}
    (hconv₁ : Tendsto μ₁s atTop (𝓝 μ₁)) (hconv₂ : Tendsto μ₂s atTop (𝓝 μ₂))
    (hsupp₁_s : ∀ n, (μ₁s n : Measure X) Ωᶜ = 0) (hsupp₂_s : ∀ n, (μ₂s n : Measure X) Ωᶜ = 0)
    (hsupp₁ : (μ₁ : Measure X) Ωᶜ = 0) (hsupp₂ : (μ₂ : Measure X) Ωᶜ = 0) :
    Tendsto (fun n ↦ TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (μ₁s n : Measure X) (μ₂s n : Measure X))
      atTop (𝓝 (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (μ₁ : Measure X) (μ₂ : Measure X))) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_ge_one : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have h₁ := tendsto_wassersteinEDist_zero_of_isCompact hΩ hp_pos hconv₁ hsupp₁_s hsupp₁
  have h₂ : Tendsto (fun n ↦ TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (μ₂ : Measure X) (μ₂s n : Measure X)) atTop (𝓝 0) := by
    simpa [TauCeti.wassersteinEDist_comm measurable_edist] using
      tendsto_wassersteinEDist_zero_of_isCompact hΩ hp_pos hconv₂ hsupp₂_s hsupp₂
  have hub_fn : ∀ n, TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (μ₁s n : Measure X) (μ₂s n : Measure X) ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ₁s n : Measure X) (μ₁ : Measure X) +
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ₁ : Measure X) (μ₂ : Measure X) +
          TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ₂ : Measure X) (μ₂s n : Measure X)) :=
    fun n ↦ (TauCeti.wassersteinEDist_triangle measurable_edist
      hp_ge_one _ (μ₁ : Measure X) _).trans
      (add_le_add le_rfl
        (TauCeti.wassersteinEDist_triangle measurable_edist hp_ge_one _ (μ₂ : Measure X) _))
  have hub_tend : Tendsto (fun n ↦
      TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ₁s n : Measure X) (μ₁ : Measure X) +
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ₁ : Measure X) (μ₂ : Measure X) +
          TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ₂ : Measure X) (μ₂s n : Measure X)))
      atTop (𝓝 (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (μ₁ : Measure X) (μ₂ : Measure X))) := by
    simpa using h₁.add (tendsto_const_nhds.add h₂)
  have hlimsup : limsup (fun n ↦ TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (μ₁s n : Measure X) (μ₂s n : Measure X)) atTop ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ₁ : Measure X) (μ₂ : Measure X) :=
    (limsup_le_limsup (Eventually.of_forall hub_fn)).trans (le_of_eq hub_tend.limsup_eq)
  have hc_cont : Continuous (fun z : X × X ↦ edist z.1 z.2 ^ p) :=
    ENNReal.continuous_rpow_const.comp (continuous_fst.edist continuous_snd)
  have hliminf_cost := TauCeti.transportCost_le_liminf_transportCost_of_lowerSemicontinuous
    hc_cont.lowerSemicontinuous hconv₁ hconv₂
  have hliminf : TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ₁ : Measure X) (μ₂ : Measure X) ≤
      liminf (fun n ↦ TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (μ₁s n : Measure X) (μ₂s n : Measure X)) atTop := by
    by_contra hlt
    obtain ⟨a, ha₁, ha₂⟩ := exists_between (not_le.1 hlt)
    have hle_ap : liminf (fun n ↦ TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p)
        (μ₁s n : Measure X) (μ₂s n : Measure X)) atTop ≤ a ^ p :=
      liminf_le_of_frequently_le' ((frequently_lt_of_liminf_lt (h := ha₁)).mono fun n hn ↦ by
        rw [transportCost_edist_rpow_eq_wassersteinEDist_rpow hp_pos]
        exact ENNReal.rpow_le_rpow hn.le hp_pos.le)
    rw [transportCost_edist_rpow_eq_wassersteinEDist_rpow hp_pos] at hliminf_cost
    exact (ENNReal.rpow_lt_rpow ha₂ hp_pos).not_ge (hliminf_cost.trans hle_ap)
  exact tendsto_of_le_liminf_of_limsup_le hliminf hlimsup

/-- Let $\Omega \subseteq X$ be compact on a Polish metric space $X$, let $1 \le p < \infty$, and
let $\mu_n^i \rightharpoonup^* \mu^i$ ($i = 1, 2$) be sequences of probability measures
concentrated on $\Omega$. For any sequence of optimal transport plans $\gamma_n \in
\Gamma^*(\mu_n^1, \mu_n^2)$ for the cost $d(x, y)^p$, there exist a strictly increasing
subsequence $(n_k)$ and an optimal transport plan $\gamma \in \Gamma^*(\mu^1, \mu^2)$ concentrated
on $\Omega \times \Omega$ such that $\gamma_{n_k} \rightharpoonup^* \gamma$. -/
theorem exists_subseq_tendsto_isOptimalCoupling_of_isCompact
    {X : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {Ω : Set X} (hΩ : IsCompact Ω) {p : ℝ} (hp : 1 ≤ p)
    {μ₁s μ₂s : ℕ → ProbabilityMeasure X} {μ₁ μ₂ : ProbabilityMeasure X}
    (hconv₁ : Tendsto μ₁s atTop (𝓝 μ₁)) (hconv₂ : Tendsto μ₂s atTop (𝓝 μ₂))
    (hsupp₁_s : ∀ n, (μ₁s n : Measure X) Ωᶜ = 0) (hsupp₂_s : ∀ n, (μ₂s n : Measure X) Ωᶜ = 0)
    (hsupp₁ : (μ₁ : Measure X) Ωᶜ = 0) (hsupp₂ : (μ₂ : Measure X) Ωᶜ = 0)
    {γs : ℕ → ProbabilityMeasure (X × X)}
    (hopt : ∀ n, TauCeti.IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2 ^ p)
      (γs n).toMeasure (μ₁s n).toMeasure (μ₂s n).toMeasure) :
    ∃ (γ : ProbabilityMeasure (X × X)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (γs ∘ φ) atTop (𝓝 γ) ∧
        TauCeti.IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2 ^ p)
          γ.toMeasure μ₁.toMeasure μ₂.toMeasure ∧
        (γ : Measure (X × X)) (Ω ×ˢ Ω)ᶜ = 0 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hW := tendsto_wassersteinEDist_of_isCompact hΩ hp hconv₁ hconv₂
    hsupp₁_s hsupp₂_s hsupp₁ hsupp₂
  have hcost_tend : Tendsto (fun n ↦
      TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p)
        (μ₁s n).toMeasure (μ₂s n).toMeasure)
      atTop (𝓝 (TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p)
        μ₁.toMeasure μ₂.toMeasure)) := by
    simp_rw [transportCost_edist_rpow_eq_wassersteinEDist_rpow hp_pos]
    exact (ENNReal.continuous_rpow_const.tendsto _).comp hW
  have hc_cont : Continuous (fun z : X × X ↦ edist z.1 z.2 ^ p) :=
    ENNReal.continuous_rpow_const.comp (continuous_fst.edist continuous_snd)
  obtain ⟨γ, φ, hφ, hγconv, hγopt⟩ :=
    TauCeti.exists_isOptimalCoupling_tendsto_of_polishSpace
      (TauCeti.isCostLiminfStable_const hc_cont.lowerSemicontinuous)
      (le_of_eq hcost_tend.limsup_eq) hconv₁ hconv₂ (Eventually.of_forall hopt)
  refine ⟨γ, φ, hφ, hγconv, hγopt, ?_⟩
  have hsub : (Ω ×ˢ Ω)ᶜ ⊆ Prod.fst ⁻¹' Ωᶜ ∪ Prod.snd ⁻¹' Ωᶜ := by
    rintro ⟨x, y⟩ hxy
    rwa [mem_compl_iff, mem_prod, not_and_or] at hxy
  have hm₁ : (γ : Measure (X × X)) (Prod.fst ⁻¹' Ωᶜ) = 0 := by
    rw [← Measure.map_apply measurable_fst hΩ.isClosed.measurableSet.compl,
      hγopt.toIsCoupling.measurePreserving_fst.map_eq]
    exact hsupp₁
  have hm₂ : (γ : Measure (X × X)) (Prod.snd ⁻¹' Ωᶜ) = 0 := by
    rw [← Measure.map_apply measurable_snd hΩ.isClosed.measurableSet.compl,
      hγopt.toIsCoupling.measurePreserving_snd.map_eq]
    exact hsupp₂
  exact measure_mono_null hsub (measure_union_null hm₁ hm₂)

end Papers.arxiv_2410_12176
