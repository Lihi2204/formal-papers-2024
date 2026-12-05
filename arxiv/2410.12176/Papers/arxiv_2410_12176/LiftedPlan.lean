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

public import Papers.arxiv_2410_12176.Defs

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Lifted Transport Plans, Coupling Marginals, and Countable Non-Overlap

Formalizes the lifted transport plan construction, its marginal and pushforward identities, and the
countable non-overlap and Borel measurability results of Liu et al., *Expected Sliced Transport
Plans* (`arXiv:2410.12176v1`):

1. **Lifted weights and lifted plans**:
   `liftedWeight`, `liftedPlan`, coupling marginals `isCoupling_liftedPlan`, pushforward
   compatibility `map_sliceProj_prod_liftedPlan`, and swap symmetry `map_swap_liftedPlan`.
2. **Countable-support non-overlap and Borel measurability**:
   `pairOverlapSet`, `overlapSet`, nullity `measure_overlapSet_eq_zero`, Borel measurability
   `measurable_liftedWeight`, and almost-everywhere non-overlap `ae_liftedWeight_eq_oneDimOptPlan`.

## Main declarations

- `Papers.arxiv_2410_12176.liftedWeight`, `Papers.arxiv_2410_12176.liftedPlan`,
  `Papers.arxiv_2410_12176.isCoupling_liftedPlan`,
  `Papers.arxiv_2410_12176.map_sliceProj_prod_liftedPlan`.
- `Papers.arxiv_2410_12176.pairOverlapSet`, `Papers.arxiv_2410_12176.overlapSet`,
  `Papers.arxiv_2410_12176.measure_overlapSet_eq_zero`,
  `Papers.arxiv_2410_12176.measurable_liftedWeight`,
  `Papers.arxiv_2410_12176.ae_liftedWeight_eq_oneDimOptPlan`.

## Source correspondence

- `ExpST.tex` (`arXiv:2410.12176v1`):
  - Section 2.2.2 (`lines 271–295`, unnumbered display at `lines 273–278`, Eq. (9)
    `\label{eq: gamma theta for general discrete}`, and Lemma 2.3
    `\label{lem: gamma_theta discrete}`) & Appendix A.1 (`lines 616–630`): `liftedWeight`,
    `liftedPlan`, `isCoupling_liftedPlan`, `map_sliceProj_prod_liftedPlan`.
  - Appendix A.1 Remarks A.3–A.4 (`lines 656–675`) & Appendix A.5 (`lines 1033–1081`, Lemma A.13
    `\label{lem:no_overlap}`, Eqs. (24)–(25) `\label{pf:simga_ S_ij}`, and Remark A.14
    `\label{rem: well defined countable support}`): `pairOverlapSet`, `overlapSet`,
    `uniformSphereMeasure_pairOverlapSet_eq_zero`, `measure_overlapSet_eq_zero`,
    `fiberMass_eq_atomMass_of_notMem_overlapSet`, `measurable_liftedWeight`,
    `ae_liftedWeight_eq_oneDimOptPlan`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_12176

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Lifted weights, lifted plans, and coupling marginals -/

/-- Lifted transport weight $u_\theta^{\mu^1, \mu^2}(x, y)$ on $\mathbb{R}^d \times \mathbb{R}^d$:
equal to $\frac{p(x) q(y)}{P(\bar x^\theta) Q(\bar y^\theta)}
\Lambda_\theta^{\mu^1, \mu^2}(\{(\theta \cdot x, \theta \cdot y)\})$ when $p(x) \neq 0$ and
$q(y) \neq 0$, and $0$ otherwise. -/
def liftedWeight {d : ℕ} (θ : UnitSphere d) (μ₁ μ₂ : Measure (EuclideanVec d))
    (x y : EuclideanVec d) : ℝ :=
  if atomMass μ₁ x ≠ 0 ∧ atomMass μ₂ y ≠ 0 then
    (atomMass μ₁ x * atomMass μ₂ y) / (fiberMass θ μ₁ x * fiberMass θ μ₂ y) *
      (oneDimOptPlan θ μ₁ μ₂).real {(sliceProj θ x, sliceProj θ y)}
  else 0

theorem liftedWeight_def {d : ℕ} (θ : UnitSphere d) (μ₁ μ₂ : Measure (EuclideanVec d))
    (x y : EuclideanVec d) :
    liftedWeight θ μ₁ μ₂ x y =
      if atomMass μ₁ x ≠ 0 ∧ atomMass μ₂ y ≠ 0 then
        (atomMass μ₁ x * atomMass μ₂ y) / (fiberMass θ μ₁ x * fiberMass θ μ₂ y) *
          (oneDimOptPlan θ μ₁ μ₂).real {(sliceProj θ x, sliceProj θ y)}
      else 0 := by
  rw [liftedWeight]

theorem liftedWeight_nonneg {d : ℕ} (θ : UnitSphere d) (μ₁ μ₂ : Measure (EuclideanVec d))
    (x y : EuclideanVec d) :
    0 ≤ liftedWeight θ μ₁ μ₂ x y := by
  unfold liftedWeight
  split_ifs
  · exact mul_nonneg (div_nonneg (mul_nonneg (atomMass_nonneg μ₁ x) (atomMass_nonneg μ₂ y))
      (mul_nonneg (fiberMass_nonneg θ μ₁ x) (fiberMass_nonneg θ μ₂ y))) measureReal_nonneg
  · exact le_rfl

theorem IsDiscreteProbMeasure.liftedWeight_le_one {d : ℕ} (θ : UnitSphere d)
    {μ₁ μ₂ : Measure (EuclideanVec d)} (hμ₁ : IsDiscreteProbMeasure μ₁)
    (hμ₂ : IsDiscreteProbMeasure μ₂) (x y : EuclideanVec d) :
    liftedWeight θ μ₁ μ₂ x y ≤ 1 := by
  have := hμ₁.isProbabilityMeasure
  have := hμ₂.isProbabilityMeasure
  unfold liftedWeight
  split_ifs with h
  · have hP := hμ₁.fiberMass_pos_of_atomMass_ne_zero θ h.1
    have hQ := hμ₂.fiberMass_pos_of_atomMass_ne_zero θ h.2
    have hfrac : (atomMass μ₁ x * atomMass μ₂ y) / (fiberMass θ μ₁ x * fiberMass θ μ₂ y) ≤ 1 := by
      rw [div_le_one (mul_pos hP hQ)]
      exact mul_le_mul (hμ₁.atomMass_le_fiberMass θ x) (hμ₂.atomMass_le_fiberMass θ y)
        (atomMass_nonneg μ₂ y) hP.le
    have hplan : (oneDimOptPlan θ μ₁ μ₂).real {(sliceProj θ x, sliceProj θ y)} ≤ 1 := by simp
    calc (atomMass μ₁ x * atomMass μ₂ y) / (fiberMass θ μ₁ x * fiberMass θ μ₂ y) *
          (oneDimOptPlan θ μ₁ μ₂).real {(sliceProj θ x, sliceProj θ y)}
        ≤ 1 * 1 := mul_le_mul hfrac hplan measureReal_nonneg zero_le_one
      _ = 1 := one_mul 1
  · exact zero_le_one

theorem liftedWeight_eq_uncond {d : ℕ} (θ : UnitSphere d)
    (μ₁ μ₂ : Measure (EuclideanVec d)) (x y : EuclideanVec d) :
    liftedWeight θ μ₁ μ₂ x y =
      (atomMass μ₁ x / fiberMass θ μ₁ x) * (atomMass μ₂ y / fiberMass θ μ₂ y) *
        (oneDimOptPlan θ μ₁ μ₂).real {(sliceProj θ x, sliceProj θ y)} := by
  unfold liftedWeight
  split_ifs with h
  · rw [div_mul_div_comm]
  · rcases not_and_or.1 h with hx | hy
    · push Not at hx
      simp [hx]
    · push Not at hy
      simp [hy]

/-- The lifted transport plan $\gamma_\theta^{\mu^1, \mu^2} = \sum_{x \in \mathbb{R}^d}
\sum_{y \in \mathbb{R}^d} u_\theta^{\mu^1, \mu^2}(x, y) \delta_{(x, y)}$. -/
def liftedPlan {d : ℕ} (θ : UnitSphere d) (μ₁ μ₂ : Measure (EuclideanVec d)) :
    Measure (EuclideanVec d × EuclideanVec d) :=
  Measure.sum fun x ↦ Measure.sum fun y ↦
    ENNReal.ofReal (liftedWeight θ μ₁ μ₂ x y) • Measure.dirac (x, y)

theorem liftedPlan_eq_sum_prod {d : ℕ} (θ : UnitSphere d)
    (μ₁ μ₂ : Measure (EuclideanVec d)) :
    liftedPlan θ μ₁ μ₂ = Measure.sum fun z : EuclideanVec d × EuclideanVec d ↦
      ENNReal.ofReal (liftedWeight θ μ₁ μ₂ z.1 z.2) • Measure.dirac z :=
  Measure.sum_sum _

@[simp]
theorem liftedPlan_singleton {d : ℕ} (θ : UnitSphere d) (μ₁ μ₂ : Measure (EuclideanVec d))
    (x y : EuclideanVec d) :
    liftedPlan θ μ₁ μ₂ {(x, y)} = ENNReal.ofReal (liftedWeight θ μ₁ μ₂ x y) := by
  rw [liftedPlan_eq_sum_prod, Measure.sum_apply _ (measurableSet_singleton (x, y)),
    tsum_eq_single (x, y)]
  · simp
  · intro z hz
    simp [hz]

@[simp]
theorem liftedPlan_real_singleton {d : ℕ} (θ : UnitSphere d) (μ₁ μ₂ : Measure (EuclideanVec d))
    (x y : EuclideanVec d) :
    (liftedPlan θ μ₁ μ₂).real {(x, y)} = liftedWeight θ μ₁ μ₂ x y := by
  rw [Measure.real, liftedPlan_singleton,
    ENNReal.toReal_ofReal (liftedWeight_nonneg θ μ₁ μ₂ x y)]

theorem liftedWeight_swap {d : ℕ} (θ : UnitSphere d) (μ₁ μ₂ : Measure (EuclideanVec d))
    (x y : EuclideanVec d) :
    liftedWeight θ μ₁ μ₂ x y = liftedWeight θ μ₂ μ₁ y x := by
  rw [liftedWeight_eq_uncond, liftedWeight_eq_uncond,
    mul_comm (atomMass μ₁ x / fiberMass θ μ₁ x)]
  congr 1
  rw [← map_swap_oneDimOptPlan θ μ₁ μ₂,
    map_measureReal_apply measurable_swap (measurableSet_singleton _)]
  have hpre : Prod.swap ⁻¹' {(sliceProj θ y, sliceProj θ x)} =
      {(sliceProj θ x, sliceProj θ y)} := by
    ext ⟨u, v⟩
    simp [and_comm]
  rw [hpre]

theorem map_swap_liftedPlan {d : ℕ} (θ : UnitSphere d) (μ₁ μ₂ : Measure (EuclideanVec d)) :
    (liftedPlan θ μ₁ μ₂).map Prod.swap = liftedPlan θ μ₂ μ₁ := by
  ext B hB
  rw [Measure.map_apply measurable_swap hB, liftedPlan_eq_sum_prod, liftedPlan_eq_sum_prod,
    Measure.sum_apply _ (hB.preimage measurable_swap), Measure.sum_apply _ hB]
  rw [← Equiv.tsum_eq (Equiv.prodComm (EuclideanVec d) (EuclideanVec d))]
  refine tsum_congr fun ⟨y, x⟩ ↦ ?_
  have hB' : MeasurableSet (Prod.swap ⁻¹' B) := hB.preimage measurable_swap
  rw [Equiv.prodComm_apply, Prod.swap_prod_mk, smul_apply, smul_apply,
    Measure.dirac_apply' _ hB', Measure.dirac_apply' _ hB, smul_eq_mul, smul_eq_mul,
    liftedWeight_swap θ μ₁ μ₂ x y]
  rfl

private lemma tsum_fiber_atomMass_div_fiberMass {d : ℕ} (θ : UnitSphere d)
    {μ : Measure (EuclideanVec d)} (hμ : IsDiscreteProbMeasure μ) {y₀ : EuclideanVec d}
    (hQ : 0 < fiberMass θ μ y₀) :
    (∑' y : thetaFiber θ y₀, ENNReal.ofReal (atomMass μ y.1 / fiberMass θ μ y₀)) = 1 := by
  let f : thetaFiber θ y₀ → ℝ := fun y ↦ atomMass μ y.1
  have hsum : Summable f := hμ.summable_atomMass_subtype (thetaFiber θ y₀)
  have hofReal : (∑' y : thetaFiber θ y₀, ENNReal.ofReal (f y)) =
      ENNReal.ofReal (∑' y : thetaFiber θ y₀, f y) :=
    (ENNReal.ofReal_tsum_of_nonneg (f := f) (fun y ↦ atomMass_nonneg μ y.1) hsum).symm
  have hterm : ∀ y : thetaFiber θ y₀,
      ENNReal.ofReal (atomMass μ y.1 / fiberMass θ μ y₀) =
        ENNReal.ofReal (f y) * (ENNReal.ofReal (fiberMass θ μ y₀))⁻¹ := fun y ↦ by
    rw [ENNReal.ofReal_div_of_pos hQ, div_eq_mul_inv]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, hofReal, ← fiberMass_def]
  exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hQ).ne' ENNReal.ofReal_ne_top

/-- For any two discrete probability measures $\mu^1, \mu^2$ on $\mathbb{R}^d$ and any
$\theta \in \mathbb{S}^{d-1}$, the lifted plan $\gamma_\theta^{\mu^1, \mu^2}$ has marginals
$\mu^1$ and $\mu^2$, i.e., $\gamma_\theta^{\mu^1, \mu^2} \in \Gamma(\mu^1, \mu^2)$. -/
theorem isCoupling_liftedPlan {d : ℕ} (θ : UnitSphere d)
    {μ₁ μ₂ : Measure (EuclideanVec d)} (hμ₁ : IsDiscreteProbMeasure μ₁)
    (hμ₂ : IsDiscreteProbMeasure μ₂) :
    TauCeti.IsCoupling (liftedPlan θ μ₁ μ₂) μ₁ μ₂ := by
  have hfst_aux : ∀ {ν₁ ν₂ : Measure (EuclideanVec d)},
      IsDiscreteProbMeasure ν₁ → IsDiscreteProbMeasure ν₂ →
        (liftedPlan θ ν₁ ν₂).fst = ν₁ := by
    intro ν₁ ν₂ hν₁ hν₂
    have := hν₁.isProbabilityMeasure
    have := hν₂.isProbabilityMeasure
    ext B hB
    have hB_fst : MeasurableSet (Prod.fst ⁻¹' B : Set (EuclideanVec d × EuclideanVec d)) :=
      hB.preimage measurable_fst
    rw [Measure.fst_apply hB, liftedPlan, Measure.sum_apply _ hB_fst]
    conv_rhs => rw [hν₁.eq_sum_dirac, Measure.sum_apply _ hB]
    refine tsum_congr fun x ↦ ?_
    rw [Measure.sum_apply _ hB_fst]
    by_cases hxB : x ∈ B
    · have hdirac : ∀ y : EuclideanVec d,
          (ENNReal.ofReal (liftedWeight θ ν₁ ν₂ x y) • Measure.dirac (x, y)) (Prod.fst ⁻¹' B) =
            ENNReal.ofReal (liftedWeight θ ν₁ ν₂ x y) := fun y ↦ by
        simp [hB_fst, hxB]
      simp_rw [hdirac]
      have hrhs : (ENNReal.ofReal (atomMass ν₁ x) • Measure.dirac x) B =
          ENNReal.ofReal (atomMass ν₁ x) := by simp [hB, hxB]
      rw [hrhs]
      by_cases hpx : atomMass ν₁ x = 0
      · simp [liftedWeight, hpx]
      · have hP_pos := hν₁.fiberMass_pos_of_atomMass_ne_zero θ hpx
        let U₂ := sliceProj θ '' atomSupport ν₂
        have hU₂_cnt : U₂.Countable := hν₂.countable_atomSupport.image _
        have hU₂_null : thetaSlice θ ν₂ U₂ᶜ = 0 := by
          rw [thetaSlice_apply θ ν₂ hU₂_cnt.measurableSet.compl]
          have hsub : sliceProj θ ⁻¹' U₂ᶜ ⊆ (atomSupport ν₂)ᶜ :=
            fun y hy hyA ↦ hy ⟨y, hyA, rfl⟩
          exact measure_mono_null hsub hν₂.measure_compl_atomSupport
        have : Countable U₂ := hU₂_cnt.to_subtype
        have hsupp : ∀ y : EuclideanVec d, sliceProj θ y ∉ U₂ →
            liftedWeight θ ν₁ ν₂ x y = 0 := by
          intro y hyU
          have hy0 : atomMass ν₂ y = 0 := by
            by_contra hy_ne
            exact hyU ⟨y, mem_atomSupport_iff.2 hy_ne, rfl⟩
          simp [liftedWeight, hy0]
        have hcompl_y : (∑' y : ↥(sliceProj θ ⁻¹' U₂)ᶜ,
            ENNReal.ofReal (liftedWeight θ ν₁ ν₂ x y.1)) = 0 :=
          tsum_eq_zero_iff.2 fun ⟨y, hy⟩ ↦ by simp [hsupp y hy]
        rw [← CompleteLattice.summable.tsum_add_tsum_compl (s := sliceProj θ ⁻¹' U₂)
          CompleteLattice.summable, hcompl_y, add_zero]
        let fibEquiv : (Σ v : U₂, {y : EuclideanVec d // sliceProj θ y = v.1}) ≃
            ↥(sliceProj θ ⁻¹' U₂) :=
          { toFun := fun ⟨v, y⟩ ↦ ⟨y.1, by rw [mem_preimage, y.2]; exact v.2⟩
            invFun := fun y ↦ ⟨⟨sliceProj θ y.1, y.2⟩, ⟨y.1, rfl⟩⟩
            left_inv := fun ⟨⟨v, hv⟩, ⟨y, hy⟩⟩ ↦ by dsimp only at hy; subst hy; rfl
            right_inv := fun ⟨y, _⟩ ↦ rfl }
        rw [← Equiv.tsum_eq fibEquiv, tsum_sigma']
        have hinner : ∀ v : U₂,
            (∑' y : {y : EuclideanVec d // sliceProj θ y = v.1},
              ENNReal.ofReal (liftedWeight θ ν₁ ν₂ x (fibEquiv ⟨v, y⟩).1)) =
              ENNReal.ofReal (atomMass ν₁ x / fiberMass θ ν₁ x) *
                oneDimOptPlan θ ν₁ ν₂ {(sliceProj θ x, v.1)} := by
          intro v
          have hfe : ∀ y : {y : EuclideanVec d // sliceProj θ y = v.1},
              (fibEquiv ⟨v, y⟩).1 = y.1 := fun _ ↦ rfl
          simp_rw [hfe]
          rcases v with ⟨v, y₀, hy₀A, rfl⟩
          have hy₀_ne : atomMass ν₂ y₀ ≠ 0 := mem_atomSupport_iff.1 hy₀A
          have hQ_pos := hν₂.fiberMass_pos_of_atomMass_ne_zero θ hy₀_ne
          have hset_eq : {y : EuclideanVec d | sliceProj θ y = sliceProj θ y₀} =
              thetaFiber θ y₀ := by
            ext z
            rw [Set.mem_ofPred_eq, mem_thetaFiber_iff, eq_comm]
          change (∑' y : ↥{y : EuclideanVec d | sliceProj θ y = sliceProj θ y₀},
            ENNReal.ofReal (liftedWeight θ ν₁ ν₂ x y.1)) = _
          rw [hset_eq]
          have hterm : ∀ y : thetaFiber θ y₀,
              ENNReal.ofReal (liftedWeight θ ν₁ ν₂ x y.1) =
                ENNReal.ofReal (atomMass ν₁ x / fiberMass θ ν₁ x) *
                  oneDimOptPlan θ ν₁ ν₂ {(sliceProj θ x, sliceProj θ y₀)} *
                  ENNReal.ofReal (atomMass ν₂ y.1 / fiberMass θ ν₂ y₀) := by
            intro y
            have hy_proj : sliceProj θ y.1 = sliceProj θ y₀ := (mem_thetaFiber_iff.1 y.2).symm
            have hQ_eq : fiberMass θ ν₂ y.1 = fiberMass θ ν₂ y₀ :=
              fiberMass_congr θ ν₂ (thetaRel_iff.2 hy_proj)
            rw [liftedWeight_eq_uncond θ ν₁ ν₂ x y.1, hy_proj, hQ_eq,
              ENNReal.ofReal_mul (mul_nonneg
                (div_nonneg (atomMass_nonneg ν₁ x) hP_pos.le)
                (div_nonneg (atomMass_nonneg ν₂ y.1) hQ_pos.le)),
              ENNReal.ofReal_mul (div_nonneg (atomMass_nonneg ν₁ x) hP_pos.le),
              ofReal_measureReal]
            ring
          simp_rw [hterm, ENNReal.tsum_mul_left,
            tsum_fiber_atomMass_div_fiberMass θ hν₂ hQ_pos, mul_one]
        rw [tsum_congr hinner, ENNReal.tsum_mul_left]
        have hslice_marg : (∑' v : U₂, oneDimOptPlan θ ν₁ ν₂ {(sliceProj θ x, v.1)}) =
            thetaSlice θ ν₁ {sliceProj θ x} := by
          have hcoup := isCoupling_oneDimOptPlan θ ν₁ ν₂
          rw [← hcoup.measure_prod_univ (measurableSet_singleton (sliceProj θ x))]
          have hstrip_null : oneDimOptPlan θ ν₁ ν₂ ({sliceProj θ x} ×ˢ U₂ᶜ) = 0 := by
            refine measure_mono_null (Set.prod_mono (subset_univ _) Subset.rfl) ?_
            rw [hcoup.measure_univ_prod hU₂_cnt.measurableSet.compl]
            exact hU₂_null
          have hstrip_eq : oneDimOptPlan θ ν₁ ν₂ ({sliceProj θ x} ×ˢ univ) =
              oneDimOptPlan θ ν₁ ν₂ ({sliceProj θ x} ×ˢ U₂) := by
            conv_lhs => rw [← inter_union_sdiff ({sliceProj θ x} ×ˢ univ) (univ ×ˢ U₂)]
            have hinter : ({sliceProj θ x} ×ˢ univ) ∩ (univ ×ˢ U₂) = {sliceProj θ x} ×ˢ U₂ := by
              ext ⟨a, b⟩; simp
            have hdiff : ({sliceProj θ x} ×ˢ univ) \ (univ ×ˢ U₂) = {sliceProj θ x} ×ˢ U₂ᶜ := by
              ext ⟨a, b⟩; simp
            have hdisj : Disjoint ({sliceProj θ x} ×ˢ U₂) ({sliceProj θ x} ×ˢ U₂ᶜ) :=
              Set.disjoint_left.2 fun _ hz₁ hz₂ ↦ hz₂.2 hz₁.2
            rw [hinter, hdiff, measure_union hdisj
              ((measurableSet_singleton _).prod hU₂_cnt.measurableSet.compl),
              hstrip_null, add_zero]
          rw [hstrip_eq]
          have hunion : ({sliceProj θ x} ×ˢ U₂ : Set (ℝ × ℝ)) =
              ⋃ v : U₂, {(sliceProj θ x, v.1)} := by
            ext ⟨a, b⟩
            simp only [mem_prod, mem_singleton_iff, mem_iUnion, Subtype.exists, Prod.mk.injEq]
            exact ⟨fun ⟨ha, hb⟩ ↦ ⟨b, hb, ha, rfl⟩,
              fun ⟨w, hw, ha, hb⟩ ↦ ⟨ha, hb ▸ hw⟩⟩
          rw [hunion, measure_iUnion]
          · intro i j hij
            refine Set.disjoint_left.2 fun z hzi hzj ↦ hij (Subtype.ext ?_)
            exact (Prod.mk.inj (hzi.symm.trans hzj)).2
          · intro v
            exact measurableSet_singleton _
        rw [hslice_marg, ← ofReal_measureReal, ← hν₁.fiberMass_eq_thetaSlice_real θ x,
          ← ENNReal.ofReal_mul (div_nonneg (atomMass_nonneg ν₁ x) hP_pos.le),
          div_mul_cancel₀ _ hP_pos.ne']
    · have hdirac : ∀ y : EuclideanVec d,
          (ENNReal.ofReal (liftedWeight θ ν₁ ν₂ x y) • Measure.dirac (x, y)) (Prod.fst ⁻¹' B) =
            0 := fun y ↦ by
        simp [hB_fst, hxB]
      simp [hdirac, hB, hxB]
  refine ⟨hfst_aux hμ₁ hμ₂, ?_⟩
  calc (liftedPlan θ μ₁ μ₂).snd
      = ((liftedPlan θ μ₁ μ₂).map Prod.swap).fst := by rw [Measure.fst_map_swap]
    _ = (liftedPlan θ μ₂ μ₁).fst := by rw [map_swap_liftedPlan]
    _ = μ₂ := hfst_aux hμ₂ hμ₁

/-- Pushforward compatibility $(\theta \times \theta)_\# \gamma_\theta^{\mu^1, \mu^2} =
\Lambda_\theta^{\mu^1, \mu^2}$ for discrete probability measures $\mu^1, \mu^2$. -/
theorem map_sliceProj_prod_liftedPlan {d : ℕ} (θ : UnitSphere d)
    {μ₁ μ₂ : Measure (EuclideanVec d)} (hμ₁ : IsDiscreteProbMeasure μ₁)
    (hμ₂ : IsDiscreteProbMeasure μ₂) :
    (liftedPlan θ μ₁ μ₂).map (Prod.map (sliceProj θ) (sliceProj θ)) =
      oneDimOptPlan θ μ₁ μ₂ := by
  classical
  have := hμ₁.isProbabilityMeasure
  have := hμ₂.isProbabilityMeasure
  let Φ : EuclideanVec d × EuclideanVec d → ℝ × ℝ := Prod.map (sliceProj θ) (sliceProj θ)
  have hΦ : Measurable Φ := (measurable_sliceProj θ).prodMap (measurable_sliceProj θ)
  let U₁ := sliceProj θ '' atomSupport μ₁
  let U₂ := sliceProj θ '' atomSupport μ₂
  have hU₁_cnt : U₁.Countable := hμ₁.countable_atomSupport.image _
  have hU₂_cnt : U₂.Countable := hμ₂.countable_atomSupport.image _
  have hU_cnt : (U₁ ×ˢ U₂).Countable := hU₁_cnt.prod hU₂_cnt
  have hU₁_null : thetaSlice θ μ₁ U₁ᶜ = 0 := by
    rw [thetaSlice_apply θ μ₁ hU₁_cnt.measurableSet.compl]
    have hsub : sliceProj θ ⁻¹' U₁ᶜ ⊆ (atomSupport μ₁)ᶜ := fun x hx hxA ↦ hx ⟨x, hxA, rfl⟩
    exact measure_mono_null hsub hμ₁.measure_compl_atomSupport
  have hU₂_null : thetaSlice θ μ₂ U₂ᶜ = 0 := by
    rw [thetaSlice_apply θ μ₂ hU₂_cnt.measurableSet.compl]
    have hsub : sliceProj θ ⁻¹' U₂ᶜ ⊆ (atomSupport μ₂)ᶜ := fun y hy hyA ↦ hy ⟨y, hyA, rfl⟩
    exact measure_mono_null hsub hμ₂.measure_compl_atomSupport
  have hnull_rhs : oneDimOptPlan θ μ₁ μ₂ (U₁ ×ˢ U₂)ᶜ = 0 := by
    have hcoup := isCoupling_oneDimOptPlan θ μ₁ μ₂
    have hsub : (U₁ ×ˢ U₂)ᶜ ⊆ U₁ᶜ ×ˢ univ ∪ univ ×ˢ U₂ᶜ := by
      intro ⟨u, v⟩ huv
      by_cases hu : u ∈ U₁
      · exact Or.inr ⟨trivial, fun hv ↦ huv ⟨hu, hv⟩⟩
      · exact Or.inl ⟨hu, trivial⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [hcoup.measure_prod_univ hU₁_cnt.measurableSet.compl]; exact hU₁_null
    · rw [hcoup.measure_univ_prod hU₂_cnt.measurableSet.compl]; exact hU₂_null
  have hnull_lhs : ((liftedPlan θ μ₁ μ₂).map Φ) (U₁ ×ˢ U₂)ᶜ = 0 := by
    have hcoup := isCoupling_liftedPlan θ hμ₁ hμ₂
    rw [Measure.map_apply hΦ (hU₁_cnt.measurableSet.prod hU₂_cnt.measurableSet).compl]
    have hsub : Φ ⁻¹' (U₁ ×ˢ U₂)ᶜ ⊆ (atomSupport μ₁)ᶜ ×ˢ univ ∪ univ ×ˢ (atomSupport μ₂)ᶜ := by
      intro ⟨x, y⟩ hxy
      by_cases hx : x ∈ atomSupport μ₁
      · refine Or.inr ⟨trivial, fun hy ↦ hxy ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩⟩
      · exact Or.inl ⟨hx, trivial⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [hcoup.measure_prod_univ hμ₁.countable_atomSupport.measurableSet.compl]
      exact hμ₁.measure_compl_atomSupport
    · rw [hcoup.measure_univ_prod hμ₂.countable_atomSupport.measurableSet.compl]
      exact hμ₂.measure_compl_atomSupport
  have hsing : ∀ z ∈ U₁ ×ˢ U₂,
      ((liftedPlan θ μ₁ μ₂).map Φ) {z} = oneDimOptPlan θ μ₁ μ₂ {z} := by
    rintro ⟨u, v⟩ ⟨⟨x₀, hx₀A, rfl⟩, ⟨y₀, hy₀A, rfl⟩⟩
    have hx₀_ne : atomMass μ₁ x₀ ≠ 0 := mem_atomSupport_iff.1 hx₀A
    have hy₀_ne : atomMass μ₂ y₀ ≠ 0 := mem_atomSupport_iff.1 hy₀A
    have hP_pos := hμ₁.fiberMass_pos_of_atomMass_ne_zero θ hx₀_ne
    have hQ_pos := hμ₂.fiberMass_pos_of_atomMass_ne_zero θ hy₀_ne
    rw [Measure.map_apply hΦ (measurableSet_singleton _), liftedPlan_eq_sum_prod,
      Measure.sum_apply _ ((measurableSet_singleton _).preimage hΦ)]
    have hpre : Φ ⁻¹' {(sliceProj θ x₀, sliceProj θ y₀)} =
        thetaFiber θ x₀ ×ˢ thetaFiber θ y₀ := by
      ext ⟨x, y⟩
      simp [Φ, mem_thetaFiber_iff, eq_comm]
    rw [hpre]
    have hmeas_prod := (measurableSet_thetaFiber θ x₀).prod (measurableSet_thetaFiber θ y₀)
    have hcompl : (∑' z : ↥(thetaFiber θ x₀ ×ˢ thetaFiber θ y₀)ᶜ,
        (ENNReal.ofReal (liftedWeight θ μ₁ μ₂ z.1.1 z.1.2) • Measure.dirac z.1)
          (thetaFiber θ x₀ ×ˢ thetaFiber θ y₀)) = 0 := by
      refine tsum_eq_zero_iff.2 fun ⟨z, hz⟩ ↦ ?_
      rw [smul_apply, Measure.dirac_apply' _ hmeas_prod, indicator_of_notMem hz, smul_zero]
    let prodEquiv : ↥(thetaFiber θ x₀) × ↥(thetaFiber θ y₀) ≃
        ↥(thetaFiber θ x₀ ×ˢ thetaFiber θ y₀) :=
      (Equiv.Set.prod (thetaFiber θ x₀) (thetaFiber θ y₀)).symm
    rw [← CompleteLattice.summable.tsum_add_tsum_compl
      (s := thetaFiber θ x₀ ×ˢ thetaFiber θ y₀) CompleteLattice.summable,
      hcompl, add_zero, ← prodEquiv.tsum_eq, tsum_prod']
    have hterm : ∀ (x : thetaFiber θ x₀) (y : thetaFiber θ y₀),
        (ENNReal.ofReal (liftedWeight θ μ₁ μ₂ (prodEquiv (x, y)).1.1 (prodEquiv (x, y)).1.2) •
            Measure.dirac (prodEquiv (x, y)).1)
            (thetaFiber θ x₀ ×ˢ thetaFiber θ y₀) =
          oneDimOptPlan θ μ₁ μ₂ {(sliceProj θ x₀, sliceProj θ y₀)} *
            ENNReal.ofReal (atomMass μ₁ x.1 / fiberMass θ μ₁ x₀) *
            ENNReal.ofReal (atomMass μ₂ y.1 / fiberMass θ μ₂ y₀) := by
      intro x y
      have hpe : (prodEquiv (x, y)).1 = (x.1, y.1) := rfl
      rw [hpe]
      have hmem : (x.1, y.1) ∈ thetaFiber θ x₀ ×ˢ thetaFiber θ y₀ := ⟨x.2, y.2⟩
      have hx_proj : sliceProj θ x.1 = sliceProj θ x₀ := (mem_thetaFiber_iff.1 x.2).symm
      have hy_proj : sliceProj θ y.1 = sliceProj θ y₀ := (mem_thetaFiber_iff.1 y.2).symm
      rw [smul_apply, Measure.dirac_apply' _ hmeas_prod,
        indicator_of_mem hmem, Pi.one_apply, smul_eq_mul, mul_one,
        liftedWeight_eq_uncond θ μ₁ μ₂ x.1 y.1,
        hx_proj, hy_proj,
        fiberMass_congr θ μ₁ (thetaRel_iff.2 hx_proj),
        fiberMass_congr θ μ₂ (thetaRel_iff.2 hy_proj),
        ENNReal.ofReal_mul (mul_nonneg (div_nonneg (atomMass_nonneg μ₁ x.1) hP_pos.le)
          (div_nonneg (atomMass_nonneg μ₂ y.1) hQ_pos.le)),
        ENNReal.ofReal_mul (div_nonneg (atomMass_nonneg μ₁ x.1) hP_pos.le),
        ofReal_measureReal]
      ring
    simp_rw [hterm, ENNReal.tsum_mul_left,
      tsum_fiber_atomMass_div_fiberMass θ hμ₂ hQ_pos, mul_one,
      ENNReal.tsum_mul_left, tsum_fiber_atomMass_div_fiberMass θ hμ₁ hP_pos, mul_one]
  have : Countable ↥(U₁ ×ˢ U₂) := hU_cnt.to_subtype
  ext B hB
  have hsplit : ∀ m : Measure (ℝ × ℝ), m (U₁ ×ˢ U₂)ᶜ = 0 →
      m B = ∑' z : ↥(U₁ ×ˢ U₂), if z.1 ∈ B then m {z.1} else 0 := by
    intro m hm
    conv_lhs => rw [← inter_union_sdiff B (U₁ ×ˢ U₂)]
    rw [measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
      (hB.diff hU_cnt.measurableSet),
      measure_mono_null (sdiff_subset_compl B (U₁ ×ˢ U₂)) hm, add_zero]
    have hcov : B ∩ (U₁ ×ˢ U₂) = ⋃ z : ↥(U₁ ×ˢ U₂), B ∩ {z.1} := by
      ext w
      simp only [mem_inter_iff, mem_iUnion, Subtype.exists, mem_singleton_iff]
      exact ⟨fun ⟨hwB, hwU⟩ ↦ ⟨w, hwU, hwB, rfl⟩, fun ⟨z, hzU, hwB, hzw⟩ ↦ ⟨hwB, hzw ▸ hzU⟩⟩
    rw [hcov, measure_iUnion]
    · refine tsum_congr fun z ↦ ?_
      split_ifs with hzB
      · rw [inter_eq_right.2 (singleton_subset_iff.2 hzB)]
      · have hemp : B ∩ {z.1} = ∅ :=
          eq_empty_iff_forall_notMem.2 fun w hw ↦ hzB (hw.2 ▸ hw.1)
        rw [hemp, measure_empty]
    · intro i j hij
      exact Set.disjoint_left.2 fun w hwi hwj ↦ hij (Subtype.ext (hwi.2.symm.trans hwj.2))
    · intro z
      exact hB.inter (measurableSet_singleton z.1)
  rw [hsplit _ hnull_lhs, hsplit _ hnull_rhs]
  refine tsum_congr fun z ↦ ?_
  split_ifs with hzB
  · exact hsing z.1 z.2
  · rfl

/-! ### 2. Non-overlapping directions and Borel measurability -/

/-- Great-subsphere set $S(x, x') = \{\theta \in \mathbb{S}^{d-1} : \theta \cdot x =
\theta \cdot x'\}$ where two points have equal directional projection. -/
def pairOverlapSet {d : ℕ} (x x' : EuclideanVec d) : Set (UnitSphere d) :=
  {θ | sliceProj θ x = sliceProj θ x'}

/-- Overlap set $S_\mu$ of directions $\theta \in \mathbb{S}^{d-1}$ for which two distinct atoms
of $\mu$ have equal projection $\theta \cdot x = \theta \cdot x'$. -/
def overlapSet {d : ℕ} (μ : Measure (EuclideanVec d)) : Set (UnitSphere d) :=
  {θ | ∃ x ∈ atomSupport μ, ∃ x' ∈ atomSupport μ, x ≠ x' ∧ sliceProj θ x = sliceProj θ x'}

theorem mem_overlapSet_iff {d : ℕ} {μ : Measure (EuclideanVec d)} {θ : UnitSphere d} :
    θ ∈ overlapSet μ ↔
      ∃ x ∈ atomSupport μ, ∃ x' ∈ atomSupport μ, x ≠ x' ∧ sliceProj θ x = sliceProj θ x' := by
  rw [overlapSet, Set.mem_ofPred_eq]

theorem measurableSet_pairOverlapSet {d : ℕ} (x x' : EuclideanVec d) :
    MeasurableSet (pairOverlapSet x x') :=
  (isClosed_eq (continuous_sliceProj_left x) (continuous_sliceProj_left x')).measurableSet

theorem uniformSphereMeasure_pairOverlapSet_eq_zero {d : ℕ} {x x' : EuclideanVec d}
    (hne : x ≠ x') :
    TauCeti.Probability.uniformSphereMeasure (EuclideanVec d) (pairOverlapSet x x') = 0 := by
  set v : EuclideanVec d := x - x'
  have hv_ne : v ≠ 0 := sub_ne_zero.2 hne
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv_ne
  rcases lt_trichotomy d 1 with hd0 | rfl | hd2
  · have hd_zero : d = 0 := Nat.lt_one_iff.1 hd0
    subst hd_zero
    exact False.elim (hv_ne (Subsingleton.elim _ _))
  · have hempty : pairOverlapSet x x' = ∅ := by
      ext θ
      simp only [pairOverlapSet, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro heq
      have hinner : ⟪v, (θ : EuclideanVec 1)⟫ = 0 := by
        rw [real_inner_comm, sliceProj_apply, sliceProj_apply] at *
        rw [inner_sub_right, sub_eq_zero]
        exact heq
      have hθ_norm : ‖(θ : EuclideanVec 1)‖ = 1 := by simp
      have hθ_ne : (θ : EuclideanVec 1) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hθ_norm; exact zero_ne_one hθ_norm
      have hv0 : v 0 ≠ 0 := fun h0 ↦ hv_ne (by ext i; fin_cases i; exact h0)
      have hθ0 : (θ : EuclideanVec 1) 0 ≠ 0 := fun h0 ↦ hθ_ne (by ext i; fin_cases i; exact h0)
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
      simp only [dotProduct, Fin.sum_univ_one, star_trivial, mul_eq_zero] at hinner
      exact hinner.elim hθ0 hv0
    rw [hempty, measure_empty]
  · have hfin : 2 ≤ Module.finrank ℝ (EuclideanVec d) := by
      rw [finrank_euclideanSpace_fin]
      exact hd2
    have hpre : pairOverlapSet x x' =
        (fun θ : UnitSphere d ↦ ⟪v, (θ : EuclideanVec d)⟫) ⁻¹' {0} := by
      ext θ
      simp [pairOverlapSet, sliceProj_apply, v, inner_sub_left, real_inner_comm, sub_eq_zero]
    rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
      TauCeti.Probability.map_inner_uniformSphereMeasure hfin v,
      Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
    have hsingleton : (fun t : ℝ ↦ ‖v‖ * (-1 + 2 * t)) ⁻¹' {(0 : ℝ)} = {1 / 2} := by
      ext t
      simp only [mem_preimage, mem_singleton_iff, mul_eq_zero, hv_norm, false_or]
      constructor <;> intro ht <;> linarith
    rw [hsingleton, betaMeasure, withDensity_apply _ (measurableSet_singleton _)]
    simp

/-- For any discrete probability measure $\mu$ with countable support and any measure
$\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$, the set $S_\mu$ of directions where distinct support
points overlap satisfies $\sigma(S_\mu) = 0$. -/
theorem measure_overlapSet_eq_zero {d : ℕ} {μ : Measure (EuclideanVec d)}
    (hμ : IsDiscreteProbMeasure μ) {σ : Measure (UnitSphere d)}
    (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d)) :
    σ (overlapSet μ) = 0 := by
  let M : Set (EuclideanVec d × EuclideanVec d) :=
    {z ∈ atomSupport μ ×ˢ atomSupport μ | z.1 ≠ z.2}
  have hM_cnt : M.Countable :=
    (hμ.countable_atomSupport.prod hμ.countable_atomSupport).mono (sep_subset _ _)
  have hcov : overlapSet μ = ⋃ z ∈ M, pairOverlapSet z.1 z.2 := by
    ext θ
    simp only [overlapSet, Set.mem_ofPred_eq, mem_iUnion, Prod.exists, M, mem_prod, pairOverlapSet]
    exact ⟨fun ⟨x, hx, x', hx', hne, heq⟩ ↦ ⟨x, x', ⟨⟨hx, hx'⟩, hne⟩, heq⟩,
      fun ⟨x, x', ⟨⟨hx, hx'⟩, hne⟩, heq⟩ ↦ ⟨x, hx, x', hx', hne, heq⟩⟩
  rw [hcov]
  exact (measure_biUnion_null_iff hM_cnt).2 fun z hz ↦
    hσ (uniformSphereMeasure_pairOverlapSet_eq_zero hz.2)

theorem measurableSet_overlapSet {d : ℕ} {μ : Measure (EuclideanVec d)}
    (hμ : IsDiscreteProbMeasure μ) :
    MeasurableSet (overlapSet μ) := by
  let M : Set (EuclideanVec d × EuclideanVec d) :=
    {z ∈ atomSupport μ ×ˢ atomSupport μ | z.1 ≠ z.2}
  have hM_cnt : M.Countable :=
    (hμ.countable_atomSupport.prod hμ.countable_atomSupport).mono (sep_subset _ _)
  have hcov : overlapSet μ = ⋃ z ∈ M, pairOverlapSet z.1 z.2 := by
    ext θ
    simp only [overlapSet, Set.mem_ofPred_eq, mem_iUnion, Prod.exists, M, mem_prod, pairOverlapSet]
    exact ⟨fun ⟨x, hx, x', hx', hne, heq⟩ ↦ ⟨x, x', ⟨⟨hx, hx'⟩, hne⟩, heq⟩,
      fun ⟨x, x', ⟨⟨hx, hx'⟩, hne⟩, heq⟩ ↦ ⟨x, hx, x', hx', hne, heq⟩⟩
  rw [hcov]
  exact MeasurableSet.biUnion hM_cnt fun z _ ↦ measurableSet_pairOverlapSet z.1 z.2

/-- Outside $S_\mu$, no distinct atom of $\mu$ collides with $x$, so $P(\bar x^\theta) = p(x)$
for every $x \in \mathrm{atomSupport}(\mu)$. -/
theorem fiberMass_eq_atomMass_of_notMem_overlapSet {d : ℕ} {μ : Measure (EuclideanVec d)}
    (hμ : IsDiscreteProbMeasure μ) {θ : UnitSphere d} (hθ : θ ∉ overlapSet μ)
    {x : EuclideanVec d} (hx : x ∈ atomSupport μ) :
    fiberMass θ μ x = atomMass μ x := by
  have := hμ.isProbabilityMeasure
  rw [fiberMass_def, tsum_eq_single ⟨x, self_mem_thetaFiber θ x⟩]
  intro ⟨x', hx'⟩ hne
  have hxx' : x ≠ x' := fun heq ↦ hne (Subtype.ext heq.symm)
  by_contra hx'_mass
  exact hθ ⟨x, hx, x', mem_atomSupport_iff.2 hx'_mass, hxx', mem_thetaFiber_iff.1 hx'⟩

private lemma measurable_thetaSlice_real_moving {d : ℕ} {ν : Measure (EuclideanVec d)}
    (hν : IsDiscreteProbMeasure ν) (w : EuclideanVec d) (S : ℝ → Set ℝ)
    (hS : ∀ c, MeasurableSet (S c))
    (hθS : ∀ z : EuclideanVec d,
      MeasurableSet {θ : UnitSphere d | sliceProj θ z ∈ S (sliceProj θ w)}) :
    Measurable (fun θ : UnitSphere d ↦ (thetaSlice θ ν).real (S (sliceProj θ w))) := by
  have := hν.isProbabilityMeasure
  have : Countable (atomSupport ν) := hν.countable_atomSupport.to_subtype
  have heq : (fun θ : UnitSphere d ↦ thetaSlice θ ν (S (sliceProj θ w))) =
      fun θ ↦ ∑' z : atomSupport ν,
        ({θ' : UnitSphere d | sliceProj θ' z.1 ∈ S (sliceProj θ' w)}).indicator
          (fun _ ↦ ν {z.1}) θ := by
    ext θ
    have hpre_meas : MeasurableSet (sliceProj θ ⁻¹' S (sliceProj θ w)) :=
      (hS _).preimage (measurable_sliceProj θ)
    rw [thetaSlice_apply θ ν (hS _)]
    conv_lhs => rw [hν.eq_sum_dirac]
    rw [Measure.sum_apply _ hpre_meas]
    have hcompl : (∑' z : ↥(atomSupport ν)ᶜ,
        (ENNReal.ofReal (atomMass ν z.1) • Measure.dirac z.1)
          (sliceProj θ ⁻¹' S (sliceProj θ w))) = 0 := by
      refine tsum_eq_zero_iff.2 fun ⟨z, hz⟩ ↦ ?_
      have hz0 : ν {z} = 0 := not_ne_iff.1 (mt mem_atomSupport_measure_iff.2 hz)
      simp [ofReal_atomMass, hz0]
    rw [← CompleteLattice.summable.tsum_add_tsum_compl (s := atomSupport ν)
      CompleteLattice.summable, hcompl, add_zero]
    refine tsum_congr fun z ↦ ?_
    rw [ofReal_atomMass, smul_apply, Measure.dirac_apply' _ hpre_meas, smul_eq_mul]
    by_cases hmem : sliceProj θ z.1 ∈ S (sliceProj θ w)
    · have h1 : z.1 ∈ sliceProj θ ⁻¹' S (sliceProj θ w) := hmem
      have h2 : θ ∈ {θ' : UnitSphere d | sliceProj θ' z.1 ∈ S (sliceProj θ' w)} := hmem
      rw [indicator_of_mem h1, indicator_of_mem h2, Pi.one_apply, mul_one]
    · have h1 : z.1 ∉ sliceProj θ ⁻¹' S (sliceProj θ w) := hmem
      have h2 : θ ∉ {θ' : UnitSphere d | sliceProj θ' z.1 ∈ S (sliceProj θ' w)} := hmem
      rw [indicator_of_notMem h1, indicator_of_notMem h2, mul_zero]
  have hmeas_ennreal : Measurable (fun θ : UnitSphere d ↦
      thetaSlice θ ν (S (sliceProj θ w))) := by
    rw [heq]
    exact Measurable.tsum fun z ↦ measurable_const.indicator (hθS z.1)
  exact hmeas_ennreal.ennreal_toReal

/-- For any discrete probability measures $\mu^1, \mu^2$ and any $x, y \in \mathbb{R}^d$, the map
$\theta \mapsto u_\theta^{\mu^1, \mu^2}(x, y)$ on $\mathbb{S}^{d-1}$ is Borel-measurable. -/
theorem measurable_liftedWeight {d : ℕ} {μ₁ μ₂ : Measure (EuclideanVec d)}
    (hμ₁ : IsDiscreteProbMeasure μ₁) (hμ₂ : IsDiscreteProbMeasure μ₂)
    (x y : EuclideanVec d) :
    Measurable (fun θ : UnitSphere d ↦ liftedWeight θ μ₁ μ₂ x y) := by
  have := hμ₁.isProbabilityMeasure
  have := hμ₂.isProbabilityMeasure
  by_cases hxy : atomMass μ₁ x ≠ 0 ∧ atomMass μ₂ y ≠ 0
  · have hfib₁ : Measurable (fun θ : UnitSphere d ↦ fiberMass θ μ₁ x) := by
      have heq : (fun θ : UnitSphere d ↦ fiberMass θ μ₁ x) =
          fun θ ↦ (thetaSlice θ μ₁).real {sliceProj θ x} :=
        funext fun θ ↦ hμ₁.fiberMass_eq_thetaSlice_real θ x
      rw [heq]
      exact measurable_thetaSlice_real_moving hμ₁ x (fun c ↦ {c})
        (fun c ↦ measurableSet_singleton c) fun z ↦
        (isClosed_eq (continuous_sliceProj_left z) (continuous_sliceProj_left x)).measurableSet
    have hfib₂ : Measurable (fun θ : UnitSphere d ↦ fiberMass θ μ₂ y) := by
      have heq : (fun θ : UnitSphere d ↦ fiberMass θ μ₂ y) =
          fun θ ↦ (thetaSlice θ μ₂).real {sliceProj θ y} :=
        funext fun θ ↦ hμ₂.fiberMass_eq_thetaSlice_real θ y
      rw [heq]
      exact measurable_thetaSlice_real_moving hμ₂ y (fun c ↦ {c})
        (fun c ↦ measurableSet_singleton c) fun z ↦
        (isClosed_eq (continuous_sliceProj_left z) (continuous_sliceProj_left y)).measurableSet
    have hcdf₁ : Measurable (fun θ : UnitSphere d ↦ cdf (thetaSlice θ μ₁) (sliceProj θ x)) := by
      have heq : (fun θ : UnitSphere d ↦ cdf (thetaSlice θ μ₁) (sliceProj θ x)) =
          fun θ ↦ (thetaSlice θ μ₁).real (Iic (sliceProj θ x)) :=
        funext fun θ ↦ cdf_eq_real (thetaSlice θ μ₁) (sliceProj θ x)
      rw [heq]
      exact measurable_thetaSlice_real_moving hμ₁ x Iic (fun _ ↦ measurableSet_Iic) fun z ↦
        (isClosed_le (continuous_sliceProj_left z) (continuous_sliceProj_left x)).measurableSet
    have hcdf₂ : Measurable (fun θ : UnitSphere d ↦ cdf (thetaSlice θ μ₂) (sliceProj θ y)) := by
      have heq : (fun θ : UnitSphere d ↦ cdf (thetaSlice θ μ₂) (sliceProj θ y)) =
          fun θ ↦ (thetaSlice θ μ₂).real (Iic (sliceProj θ y)) :=
        funext fun θ ↦ cdf_eq_real (thetaSlice θ μ₂) (sliceProj θ y)
      rw [heq]
      exact measurable_thetaSlice_real_moving hμ₂ y Iic (fun _ ↦ measurableSet_Iic) fun z ↦
        (isClosed_le (continuous_sliceProj_left z) (continuous_sliceProj_left y)).measurableSet
    have hiio₁ : Measurable (fun θ : UnitSphere d ↦
        (thetaSlice θ μ₁).real (Iio (sliceProj θ x))) :=
      measurable_thetaSlice_real_moving hμ₁ x Iio (fun _ ↦ measurableSet_Iio) fun z ↦
        (isOpen_lt (continuous_sliceProj_left z) (continuous_sliceProj_left x)).measurableSet
    have hiio₂ : Measurable (fun θ : UnitSphere d ↦
        (thetaSlice θ μ₂).real (Iio (sliceProj θ y))) :=
      measurable_thetaSlice_real_moving hμ₂ y Iio (fun _ ↦ measurableSet_Iio) fun z ↦
        (isOpen_lt (continuous_sliceProj_left z) (continuous_sliceProj_left y)).measurableSet
    have hplan : Measurable (fun θ : UnitSphere d ↦
        (oneDimOptPlan θ μ₁ μ₂).real {(sliceProj θ x, sliceProj θ y)}) := by
      have heq : (fun θ : UnitSphere d ↦
          (oneDimOptPlan θ μ₁ μ₂).real {(sliceProj θ x, sliceProj θ y)}) =
          fun θ ↦ (ENNReal.ofReal
            (min (cdf (thetaSlice θ μ₁) (sliceProj θ x)) (cdf (thetaSlice θ μ₂) (sliceProj θ y)) -
              max ((thetaSlice θ μ₁).real (Iio (sliceProj θ x)))
                ((thetaSlice θ μ₂).real (Iio (sliceProj θ y))))).toReal := by
        ext θ
        rw [Measure.real, oneDimOptPlan_def, Measure.quantileCoupling_singleton]
      rw [heq]
      exact ((hcdf₁.min hcdf₂).sub (hiio₁.max hiio₂)).ennreal_ofReal.ennreal_toReal
    have heq_lw : (fun θ : UnitSphere d ↦ liftedWeight θ μ₁ μ₂ x y) =
        fun θ ↦ (atomMass μ₁ x * atomMass μ₂ y) / (fiberMass θ μ₁ x * fiberMass θ μ₂ y) *
          (oneDimOptPlan θ μ₁ μ₂).real {(sliceProj θ x, sliceProj θ y)} := by
      ext θ
      simp [liftedWeight_def, hxy.1, hxy.2]
    rw [heq_lw]
    exact (measurable_const.div (hfib₁.mul hfib₂)).mul hplan
  · have hzero : (fun θ : UnitSphere d ↦ liftedWeight θ μ₁ μ₂ x y) = fun _ ↦ 0 := by
      ext θ
      simp [liftedWeight_def, hxy]
    rw [hzero]
    exact measurable_const

/-- When $\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$, for any $x \in \mathrm{atomSupport}(\mu^1)$
and $y \in \mathrm{atomSupport}(\mu^2)$, the lifted weight satisfies
$u_\theta^{\mu^1, \mu^2}(x, y) = \Lambda_\theta^{\mu^1, \mu^2}(\{(\theta \cdot x,
\theta \cdot y)\})$ for $\sigma$-almost every $\theta \in \mathbb{S}^{d-1}$. -/
theorem ae_liftedWeight_eq_oneDimOptPlan {d : ℕ} {μ₁ μ₂ : Measure (EuclideanVec d)}
    (hμ₁ : IsDiscreteProbMeasure μ₁) (hμ₂ : IsDiscreteProbMeasure μ₂)
    {σ : Measure (UnitSphere d)}
    (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d))
    {x y : EuclideanVec d} (hx : x ∈ atomSupport μ₁) (hy : y ∈ atomSupport μ₂) :
    ∀ᵐ θ ∂σ, liftedWeight θ μ₁ μ₂ x y =
      (oneDimOptPlan θ μ₁ μ₂).real {(sliceProj θ x, sliceProj θ y)} := by
  have := hμ₁.isProbabilityMeasure
  have := hμ₂.isProbabilityMeasure
  have hnull : σ (overlapSet μ₁ ∪ overlapSet μ₂) = 0 :=
    measure_union_null (measure_overlapSet_eq_zero hμ₁ hσ) (measure_overlapSet_eq_zero hμ₂ hσ)
  filter_upwards [compl_mem_ae_iff.2 hnull] with θ hθ
  have hθ₁ : θ ∉ overlapSet μ₁ := fun h ↦ hθ (Or.inl h)
  have hθ₂ : θ ∉ overlapSet μ₂ := fun h ↦ hθ (Or.inr h)
  have hx_ne : atomMass μ₁ x ≠ 0 := mem_atomSupport_iff.1 hx
  have hy_ne : atomMass μ₂ y ≠ 0 := mem_atomSupport_iff.1 hy
  have hxy : atomMass μ₁ x ≠ 0 ∧ atomMass μ₂ y ≠ 0 := ⟨hx_ne, hy_ne⟩
  rw [liftedWeight_def]
  split_ifs
  rw [fiberMass_eq_atomMass_of_notMem_overlapSet hμ₁ hθ₁ hx,
    fiberMass_eq_atomMass_of_notMem_overlapSet hμ₂ hθ₂ hy,
    div_self (mul_ne_zero hx_ne hy_ne), one_mul]

end Papers.arxiv_2410_12176
