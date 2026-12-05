/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Aldous, Madelyn Cruz, Shi Feng,
   "Markov chains and mappings of distributions on compact spaces II: Numerics and Conjectures",
   arXiv:2403.18153, https://arxiv.org/abs/2403.18153. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2403_18153.Feller

/-!
# 10-Dimensional Weighted Hypercube Example

Formalizes the 10-dimensional weighted-hypercube state space $[0, 1]^{10}$ with non-Euclidean
weighted $\ell^1$ metric $d(x, y) = \sum_{i=1}^{10} \beta^i |x_i - y_i|$ ($0 < \beta < 1$) and the
Gibbs-type initial probability distribution with density proportional to
$\exp(-\alpha \sum_{i=1}^{10} x_i^2)$ ($\alpha > 0$) for the $j$-th nearest sample Markov kernel
`Papers.arxiv_2403_18153.nearestKernel` and stationary map
`Papers.arxiv_2403_18153.nearestStationary`. All results in this module are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_18153.WeightedHypercube`,
  `Papers.arxiv_2403_18153.WeightedHypercube.weightedDist`,
  `Papers.arxiv_2403_18153.WeightedHypercube.homeomorph`,
  `Papers.arxiv_2403_18153.WeightedHypercube.measurableEquiv`: the 10-dimensional hypercube
  $[0, 1]^{10}$ equipped with the weighted $\ell^1$ metric
  $d(x, y) = \sum_{i=1}^{10} \beta^i |x_i - y_i|$ for $0 < \beta < 1$, carrying genuine
  `MetricSpace`, `CompactSpace`, `SecondCountableTopology`, `MeasurableSpace`, and `BorelSpace`
  instances.
* `Papers.arxiv_2403_18153.highDimWeight`, `Papers.arxiv_2403_18153.highDimZ`,
  `Papers.arxiv_2403_18153.highDimZ_pos`, `Papers.arxiv_2403_18153.highDimZ_lt_top`,
  `Papers.arxiv_2403_18153.highDimDensityProb`: the Gibbs-type initial distribution with density
  proportional to $\exp(-\alpha \sum_{i=1}^{10} x_i^2)$ on `WeightedHypercube`.
* `Papers.arxiv_2403_18153.support_highDimDensityProb`,
  `Papers.arxiv_2403_18153.support_nearestStationary_highDimDensityProb`,
  `Papers.arxiv_2403_18153.nearestStationary_highDimDensityProb_invariant`: full topological
  support of `highDimDensityProb` and `nearestStationary`, and invariance under `nearestKernel`.
* `Papers.arxiv_2403_18153.highDimDensityProb_sphere_eq_zero`,
  `Papers.arxiv_2403_18153.highDimDensityProb_dist_tie_eq_zero`,
  `Papers.arxiv_2403_18153.hasNoDistTiesAt_highDimDensityProb`,
  `Papers.arxiv_2403_18153.hasNonatomicDist_highDimDensityProb`,
  `Papers.arxiv_2403_18153.hasAEDistTiesFree_highDimDensityProb`,
  `Papers.arxiv_2403_18153.isFellerKernel_nearestKernel_highDimDensityProb`: zero mass of metric
  spheres, tie-free distance laws, and the Feller property of `nearestKernel` for
  `highDimDensityProb`.

## Source correspondence

* `mappings_long.tex` (`arXiv:2403.18153`), Section 9
  (`\label{sec:highdim}`, lines 1269–1312), eq. `\label{10-dim}`, connected to Section 2.1.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18153

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

section WeightedHypercube

/-- The 10-dimensional unit hypercube `[0, 1]¹⁰` equipped with the weighted `ℓ¹` metric
`d(x, y) = ∑ i : Fin 10, β ^ (i.1 + 1) * |(x.toFun i : ℝ) - (y.toFun i : ℝ)|` for `0 < β < 1`. -/
@[ext]
structure WeightedHypercube (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) where
  /-- The underlying coordinate vector in `[0, 1]¹⁰`. -/
  toFun : Fin 10 → unitInterval

namespace WeightedHypercube

variable {β : ℝ} {hβ0 : 0 < β} {hβ1 : β < 1}

/-- The weighted `ℓ¹` distance function on `WeightedHypercube β hβ0 hβ1`. -/
def weightedDist (x y : WeightedHypercube β hβ0 hβ1) : ℝ :=
  ∑ i : Fin 10, β ^ (i.1 + 1) * |((x.toFun i : ℝ) - (y.toFun i : ℝ))|

/-- Definitional unfolding of `weightedDist`. -/
theorem weightedDist_def (x y : WeightedHypercube β hβ0 hβ1) :
    weightedDist x y = ∑ i : Fin 10, β ^ (i.1 + 1) * |((x.toFun i : ℝ) - (y.toFun i : ℝ))| := by
  rfl

/-- `simp` / `grind` evaluation of `weightedDist`. -/
@[simp, grind =]
theorem weightedDist_apply (x y : WeightedHypercube β hβ0 hβ1) :
    weightedDist x y = ∑ i : Fin 10, β ^ (i.1 + 1) * |((x.toFun i : ℝ) - (y.toFun i : ℝ))| := by
  rfl

/-- `weightedDist x x = 0` for all `x`. -/
theorem weightedDist_self (x : WeightedHypercube β hβ0 hβ1) : weightedDist x x = 0 := by
  simp

/-- Symmetry of `weightedDist`. -/
theorem weightedDist_comm (x y : WeightedHypercube β hβ0 hβ1) :
    weightedDist x y = weightedDist y x := by
  simp only [weightedDist_def, abs_sub_comm]

/-- Triangle inequality for `weightedDist`. -/
theorem weightedDist_triangle (x y z : WeightedHypercube β hβ0 hβ1) :
    weightedDist x z ≤ weightedDist x y + weightedDist y z := by
  simp only [weightedDist_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (pow_nonneg hβ0.le _)

/-- Nondegeneracy of `weightedDist`: `weightedDist x y = 0` implies `x = y`. -/
theorem eq_of_weightedDist_eq_zero {x y : WeightedHypercube β hβ0 hβ1}
    (h : weightedDist x y = 0) : x = y := by
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin 10)),
      0 ≤ β ^ (i.1 + 1) * |((x.toFun i : ℝ) - (y.toFun i : ℝ))| := fun i _ ↦
    mul_nonneg (pow_nonneg hβ0.le _) (abs_nonneg _)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h
  ext1
  funext i
  have hi := mul_eq_zero.mp (hzero i (Finset.mem_univ i))
  have hpow : β ^ (i.1 + 1) ≠ 0 := (pow_pos hβ0 _).ne'
  have habs : |((x.toFun i : ℝ) - (y.toFun i : ℝ))| = 0 := hi.resolve_left hpow
  exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp habs))

/-- The underlying equivalence between `WeightedHypercube β hβ0 hβ1` and
`Fin 10 → unitInterval`. -/
def equiv : WeightedHypercube β hβ0 hβ1 ≃ (Fin 10 → unitInterval) where
  toFun := toFun
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward application of `WeightedHypercube.equiv`. -/
@[simp]
theorem equiv_apply (x : WeightedHypercube β hβ0 hβ1) : equiv x = x.toFun := by rfl

/-- Inverse application of `WeightedHypercube.equiv`. -/
@[simp]
theorem equiv_symm_apply (u : Fin 10 → unitInterval) :
    (equiv (β := β) (hβ0 := hβ0) (hβ1 := hβ1)).symm u = ⟨u⟩ := by rfl

/-- The genuine `MetricSpace` structure on `WeightedHypercube β hβ0 hβ1` with distance
`d(x, y) = ∑ i : Fin 10, β ^ (i.1 + 1) * |(x.toFun i : ℝ) - (y.toFun i : ℝ)|`, inducing the
product topology via `toFun`. -/
instance instMetricSpace : MetricSpace (WeightedHypercube β hβ0 hβ1) :=
  @MetricSpace.ofDistTopology (WeightedHypercube β hβ0 hβ1)
    (TopologicalSpace.induced toFun inferInstance)
    weightedDist weightedDist_self weightedDist_comm weightedDist_triangle
    (fun s ↦ by
      rw [@isOpen_induced_iff _ _ inferInstance s toFun]
      constructor
      · rintro ⟨U, hU_open, rfl⟩ x hx
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open x.toFun hx
        refine ⟨β ^ 10 * δ, mul_pos (pow_pos hβ0 10) hδ, fun y hy ↦ hball ?_⟩
        rw [Metric.mem_ball, dist_pi_lt_iff hδ]
        intro i
        have hpow_le : β ^ 10 ≤ β ^ (i.1 + 1) :=
          pow_le_pow_of_le_one hβ0.le hβ1.le (by omega)
        have hcoord : β ^ 10 * dist (y.toFun i) (x.toFun i) ≤ weightedDist x y := by
          calc
            β ^ 10 * dist (y.toFun i) (x.toFun i)
              ≤ β ^ (i.1 + 1) * |((x.toFun i : ℝ) - (y.toFun i : ℝ))| := by
                rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
                exact mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
            _ ≤ weightedDist x y :=
                Finset.single_le_sum
                  (f := fun j : Fin 10 ↦ β ^ (j.1 + 1) * |((x.toFun j : ℝ) - (y.toFun j : ℝ))|)
                  (fun j _ ↦ mul_nonneg (pow_nonneg hβ0.le _) (abs_nonneg _))
                  (Finset.mem_univ i)
        have hlt : β ^ 10 * dist (y.toFun i) (x.toFun i) < β ^ 10 * δ := hcoord.trans_lt hy
        exact (mul_lt_mul_iff_right₀ (pow_pos hβ0 10)).mp hlt
      · intro hs
        refine ⟨mk ⁻¹' s, Metric.isOpen_iff.mpr fun u hu ↦ ?_, rfl⟩
        obtain ⟨ε, hε, hball⟩ := hs ⟨u⟩ hu
        let W : ℝ := ∑ i : Fin 10, β ^ (i.1 + 1)
        have hW : 0 < W :=
          Finset.sum_pos (fun i _ ↦ pow_pos hβ0 _) ⟨0, Finset.mem_univ 0⟩
        refine ⟨ε / W, div_pos hε hW, fun v hv ↦ hball ⟨v⟩ ?_⟩
        rw [Metric.mem_ball] at hv
        have hdist_le :
            weightedDist (⟨u⟩ : WeightedHypercube β hβ0 hβ1) ⟨v⟩ ≤ W * dist v u := by
          calc
            weightedDist (⟨u⟩ : WeightedHypercube β hβ0 hβ1) ⟨v⟩
              = ∑ i : Fin 10, β ^ (i.1 + 1) * dist (v i) (u i) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
            _ ≤ ∑ i : Fin 10, β ^ (i.1 + 1) * dist v u :=
                Finset.sum_le_sum fun i _ ↦
                  mul_le_mul_of_nonneg_left (dist_le_pi_dist v u i) (pow_nonneg hβ0.le _)
            _ = W * dist v u := by rw [← Finset.sum_mul]
        calc
          weightedDist (⟨u⟩ : WeightedHypercube β hβ0 hβ1) ⟨v⟩ ≤ W * dist v u := hdist_le
          _ < W * (ε / W) := mul_lt_mul_of_pos_left hv hW
          _ = ε := mul_div_cancel₀ ε hW.ne')
    (fun _ _ ↦ eq_of_weightedDist_eq_zero)

/-- Formula for the metric distance `dist x y` on `WeightedHypercube β hβ0 hβ1`. -/
@[simp, grind =]
theorem dist_eq (x y : WeightedHypercube β hβ0 hβ1) :
    dist x y = ∑ i : Fin 10, β ^ (i.1 + 1) * |((x.toFun i : ℝ) - (y.toFun i : ℝ))| := by rfl

/-- The metric topology on `WeightedHypercube β hβ0 hβ1` coincides with the topology induced by
`toFun : WeightedHypercube β hβ0 hβ1 → (Fin 10 → unitInterval)`. -/
theorem topologicalSpace_eq_induced :
    (inferInstance : TopologicalSpace (WeightedHypercube β hβ0 hβ1)) =
      TopologicalSpace.induced toFun inferInstance := by rfl

/-- The canonical homeomorphism `WeightedHypercube β hβ0 hβ1 ≃ₜ (Fin 10 → unitInterval)`. -/
def homeomorph : WeightedHypercube β hβ0 hβ1 ≃ₜ (Fin 10 → unitInterval) where
  toEquiv := equiv
  continuous_toFun := by exact continuous_induced_dom
  continuous_invFun := by exact continuous_induced_rng.2 continuous_id

/-- Forward application of `WeightedHypercube.homeomorph`. -/
@[simp]
theorem homeomorph_apply (x : WeightedHypercube β hβ0 hβ1) : homeomorph x = x.toFun := by rfl

/-- Inverse application of `WeightedHypercube.homeomorph`. -/
@[simp]
theorem homeomorph_symm_apply (u : Fin 10 → unitInterval) :
    (homeomorph (β := β) (hβ0 := hβ0) (hβ1 := hβ1)).symm u = ⟨u⟩ := by rfl

/-- `WeightedHypercube β hβ0 hβ1` is compact. -/
instance instCompactSpace : CompactSpace (WeightedHypercube β hβ0 hβ1) :=
  (homeomorph (β := β) (hβ0 := hβ0) (hβ1 := hβ1)).symm.compactSpace

/-- `WeightedHypercube β hβ0 hβ1` is second countable. -/
instance instSecondCountableTopology : SecondCountableTopology (WeightedHypercube β hβ0 hβ1) :=
  (homeomorph (β := β) (hβ0 := hβ0) (hβ1 := hβ1)).secondCountableTopology

/-- The Borel measurable space on `WeightedHypercube β hβ0 hβ1`. -/
instance instMeasurableSpace : MeasurableSpace (WeightedHypercube β hβ0 hβ1) :=
  borel (WeightedHypercube β hβ0 hβ1)

/-- `WeightedHypercube β hβ0 hβ1` carries the Borel σ-algebra of its topology. -/
instance instBorelSpace : BorelSpace (WeightedHypercube β hβ0 hβ1) := ⟨rfl⟩

/-- The measurable equivalence `WeightedHypercube β hβ0 hβ1 ≃ᵐ (Fin 10 → unitInterval)`. -/
def measurableEquiv : WeightedHypercube β hβ0 hβ1 ≃ᵐ (Fin 10 → unitInterval) :=
  (homeomorph (β := β) (hβ0 := hβ0) (hβ1 := hβ1)).toMeasurableEquiv

/-- Forward application of `WeightedHypercube.measurableEquiv`. -/
@[simp]
theorem measurableEquiv_apply (x : WeightedHypercube β hβ0 hβ1) :
    measurableEquiv x = x.toFun := by rfl

/-- Inverse application of `WeightedHypercube.measurableEquiv`. -/
@[simp]
theorem measurableEquiv_symm_apply (u : Fin 10 → unitInterval) :
    (measurableEquiv (β := β) (hβ0 := hβ0) (hβ1 := hβ1)).symm u = ⟨u⟩ := by rfl

end WeightedHypercube

end WeightedHypercube

section HighDimDensity

/-- The unnormalized Gibbs-type weight `exp (-α * ∑ i, (u i : ℝ) ^ 2)` on
`Fin 10 → unitInterval`. -/
def highDimWeight (α : ℝ) (u : Fin 10 → unitInterval) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-α * ∑ i : Fin 10, (u i : ℝ) ^ 2))

/-- Definitional unfolding of `highDimWeight`. -/
theorem highDimWeight_def (α : ℝ) (u : Fin 10 → unitInterval) :
    highDimWeight α u = ENNReal.ofReal (Real.exp (-α * ∑ i : Fin 10, (u i : ℝ) ^ 2)) := by rfl

/-- `simp` / `grind` evaluation of `highDimWeight`. -/
@[simp, grind =]
theorem highDimWeight_apply (α : ℝ) (u : Fin 10 → unitInterval) :
    highDimWeight α u = ENNReal.ofReal (Real.exp (-α * ∑ i : Fin 10, (u i : ℝ) ^ 2)) := by rfl

private lemma measurable_highDimWeight (α : ℝ) : Measurable (highDimWeight α) := by
  have hcont : Continuous fun u : Fin 10 → unitInterval ↦
      Real.exp (-α * ∑ i : Fin 10, (u i : ℝ) ^ 2) := by
    fun_prop
  exact hcont.measurable.ennreal_ofReal

private lemma highDimWeight_lower (α : ℝ) (hα : 0 < α) (u : Fin 10 → unitInterval) :
    ENNReal.ofReal (Real.exp (-10 * α)) ≤ highDimWeight α u := by
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hsum : ∑ i : Fin 10, (u i : ℝ) ^ 2 ≤ 10 := by
    calc
      ∑ i : Fin 10, (u i : ℝ) ^ 2 ≤ ∑ _i : Fin 10, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h0 : 0 ≤ (u i : ℝ) := unitInterval.nonneg _
        have h1 : (u i : ℝ) ≤ 1 := unitInterval.le_one _
        nlinarith
      _ = 10 := by norm_num
  nlinarith

private lemma highDimWeight_le_one (α : ℝ) (hα : 0 < α) (u : Fin 10 → unitInterval) :
    highDimWeight α u ≤ 1 := by
  rw [highDimWeight_def, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_one_iff]
  have hsum : 0 ≤ ∑ i : Fin 10, (u i : ℝ) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  nlinarith

/-- The normalizing constant `Z = ∫ u, exp (-α * ∑ i, u i ^ 2)` over `Fin 10 → unitInterval`. -/
def highDimZ (α : ℝ) : ℝ≥0∞ :=
  ∫⁻ u : Fin 10 → unitInterval, highDimWeight α u ∂volume

/-- Definitional unfolding of `highDimZ`. -/
theorem highDimZ_def (α : ℝ) :
    highDimZ α = ∫⁻ u : Fin 10 → unitInterval, highDimWeight α u ∂volume := by rfl

/-- Positivity of the normalizing constant `highDimZ α` for `0 < α`. -/
theorem highDimZ_pos (α : ℝ) (hα : 0 < α) : 0 < highDimZ α := by
  have hpos : 0 < ENNReal.ofReal (Real.exp (-10 * α)) :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hle : ENNReal.ofReal (Real.exp (-10 * α)) ≤ highDimZ α := by
    calc
      ENNReal.ofReal (Real.exp (-10 * α))
        = ∫⁻ _ : Fin 10 → unitInterval, ENNReal.ofReal (Real.exp (-10 * α)) ∂volume := by
          simp
      _ ≤ ∫⁻ u : Fin 10 → unitInterval, highDimWeight α u ∂volume :=
          lintegral_mono (highDimWeight_lower α hα)
  exact hpos.trans_le hle

/-- Finiteness of the normalizing constant `highDimZ α` for `0 < α`. -/
theorem highDimZ_lt_top (α : ℝ) (hα : 0 < α) : highDimZ α < ∞ := by
  have hle : highDimZ α ≤ 1 := by
    calc
      highDimZ α
        ≤ ∫⁻ _ : Fin 10 → unitInterval, (1 : ℝ≥0∞) ∂volume :=
          lintegral_mono (highDimWeight_le_one α hα)
      _ = 1 := by simp
  exact hle.trans_lt ENNReal.one_lt_top

/-- The Gibbs-type weighted measure on `Fin 10 → unitInterval` with density
`Z⁻¹ * exp (-α * ∑ i, u i ^ 2)` is a probability measure for `0 < α`. -/
theorem isProbabilityMeasure_highDimIntervalMeasure (α : ℝ) (hα : 0 < α) :
    IsProbabilityMeasure
      ((volume : Measure (Fin 10 → unitInterval)).withDensity
        fun u ↦ (highDimZ α)⁻¹ * highDimWeight α u) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_const_mul _ (measurable_highDimWeight α), ← highDimZ_def]
  exact ENNReal.inv_mul_cancel (highDimZ_pos α hα).ne' (highDimZ_lt_top α hα).ne⟩

/-- Pushing forward the Gibbs-type probability measure on `Fin 10 → unitInterval` to
`WeightedHypercube β hβ0 hβ1` yields a probability measure. -/
theorem isProbabilityMeasure_highDimDensityProb (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (α : ℝ) (hα : 0 < α) :
    IsProbabilityMeasure
      (((volume : Measure (Fin 10 → unitInterval)).withDensity
          fun u ↦ (highDimZ α)⁻¹ * highDimWeight α u).map
        (WeightedHypercube.mk (β := β) (hβ0 := hβ0) (hβ1 := hβ1))) := by
  have : IsProbabilityMeasure
      ((volume : Measure (Fin 10 → unitInterval)).withDensity
        fun u ↦ (highDimZ α)⁻¹ * highDimWeight α u) :=
    isProbabilityMeasure_highDimIntervalMeasure α hα
  exact (Measure.isProbabilityMeasure_map_iff
    ((WeightedHypercube.homeomorph (β := β) (hβ0 := hβ0)
      (hβ1 := hβ1)).symm.continuous.measurable.aemeasurable)).mpr this

/-- The Gibbs-type initial distribution with density proportional to
`exp (-α * ∑ i, x_i ^ 2)` on `WeightedHypercube β hβ0 hβ1`. -/
def highDimDensityProb (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (α : ℝ) (hα : 0 < α) :
    ProbabilityMeasure (WeightedHypercube β hβ0 hβ1) :=
  ⟨((volume : Measure (Fin 10 → unitInterval)).withDensity
        fun u ↦ (highDimZ α)⁻¹ * highDimWeight α u).map
      (WeightedHypercube.mk (β := β) (hβ0 := hβ0) (hβ1 := hβ1)),
    isProbabilityMeasure_highDimDensityProb β hβ0 hβ1 α hα⟩

/-- Definitional unfolding of `highDimDensityProb`. -/
theorem highDimDensityProb_def (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (α : ℝ) (hα : 0 < α) :
    highDimDensityProb β hβ0 hβ1 α hα =
      ⟨((volume : Measure (Fin 10 → unitInterval)).withDensity
            fun u ↦ (highDimZ α)⁻¹ * highDimWeight α u).map
          (WeightedHypercube.mk (β := β) (hβ0 := hβ0) (hβ1 := hβ1)),
        isProbabilityMeasure_highDimDensityProb β hβ0 hβ1 α hα⟩ := by rfl

/-- Coercion of `highDimDensityProb` to its underlying `Measure`. -/
@[simp]
theorem coe_highDimDensityProb (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (α : ℝ) (hα : 0 < α) :
    (highDimDensityProb β hβ0 hβ1 α hα : Measure (WeightedHypercube β hβ0 hβ1)) =
      ((volume : Measure (Fin 10 → unitInterval)).withDensity
          fun u ↦ (highDimZ α)⁻¹ * highDimWeight α u).map
        (WeightedHypercube.mk (β := β) (hβ0 := hβ0) (hβ1 := hβ1)) := by rfl

private lemma unitInterval_ball_pos (a : unitInterval) {r : ℝ} (hr : 0 < r) :
    0 < (volume : Measure unitInterval) (Metric.ball a r) := by
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  by_cases ha : (a : ℝ) ≤ 1 / 2
  · let b : unitInterval := ⟨(a : ℝ) + δ,
      ⟨by linarith [unitInterval.nonneg a], by linarith⟩⟩
    have hsub : Set.Icc a b ⊆ Metric.ball a r := by
      intro y hy
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have hy1 : (a : ℝ) ≤ y := hy.1
      have hy2 : (y : ℝ) ≤ (a : ℝ) + δ := hy.2
      constructor <;> linarith
    have hpos : 0 < (volume : Measure unitInterval) (Set.Icc a b) := by
      rw [unitInterval.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (by simp [b, hδ])
    exact hpos.trans_le (measure_mono hsub)
  · let b : unitInterval := ⟨(a : ℝ) - δ,
      ⟨by linarith [not_le.mp ha], by linarith [unitInterval.le_one a]⟩⟩
    have hsub : Set.Icc b a ⊆ Metric.ball a r := by
      intro y hy
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have hy1 : (a : ℝ) - δ ≤ y := hy.1
      have hy2 : (y : ℝ) ≤ a := hy.2
      constructor <;> linarith
    have hpos : 0 < (volume : Measure unitInterval) (Set.Icc b a) := by
      rw [unitInterval.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (by simp [b, hδ])
    exact hpos.trans_le (measure_mono hsub)

/-- `highDimDensityProb` has full topological support `Set.univ` on
`WeightedHypercube β hβ0 hβ1`. -/
theorem support_highDimDensityProb (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (α : ℝ) (hα : 0 < α) :
    Measure.support (highDimDensityProb β hβ0 hβ1 α hα : Measure (WeightedHypercube β hβ0 hβ1)) =
      Set.univ := by
  let μ := (highDimDensityProb β hβ0 hβ1 α hα : Measure (WeightedHypercube β hβ0 hβ1))
  have hop : Measure.IsOpenPosMeasure μ := by
    refine ⟨fun U hU hUne ↦ ?_⟩
    obtain ⟨x, hxU⟩ := hUne
    let V : Set (Fin 10 → unitInterval) :=
      (WeightedHypercube.mk (β := β) (hβ0 := hβ0) (hβ1 := hβ1)) ⁻¹' U
    have hV_open : IsOpen V :=
      hU.preimage
        (WeightedHypercube.homeomorph (β := β) (hβ0 := hβ0) (hβ1 := hβ1)).symm.continuous
    have hxV : x.toFun ∈ V := hxU
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_open x.toFun hxV
    have hball_pos : 0 < (volume : Measure (Fin 10 → unitInterval)) (Metric.ball x.toFun r) := by
      rw [MeasureTheory.volume_pi_ball x.toFun hr, pos_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (unitInterval_ball_pos (x.toFun i) hr).ne'
    have hV_pos : 0 < (volume : Measure (Fin 10 → unitInterval)) V :=
      hball_pos.trans_le (measure_mono hball)
    let c : ℝ≥0∞ := (highDimZ α)⁻¹ * ENNReal.ofReal (Real.exp (-10 * α))
    have hc_pos : 0 < c :=
      ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (highDimZ_lt_top α hα).ne)
        (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hmk_meas : Measurable (WeightedHypercube.mk (β := β) (hβ0 := hβ0) (hβ1 := hβ1)) :=
      (WeightedHypercube.homeomorph (β := β) (hβ0 := hβ0) (hβ1 := hβ1)).symm.continuous.measurable
    have hμU_ge : c * (volume : Measure (Fin 10 → unitInterval)) V ≤ μ U := by
      change _ ≤ (((volume : Measure (Fin 10 → unitInterval)).withDensity
        fun u ↦ (highDimZ α)⁻¹ * highDimWeight α u).map WeightedHypercube.mk) U
      rw [Measure.map_apply hmk_meas hU.measurableSet,
        withDensity_apply _ (hmk_meas hU.measurableSet)]
      calc
        c * (volume : Measure (Fin 10 → unitInterval)) V
          = ∫⁻ _ in V, c ∂volume := (setLIntegral_const V c).symm
        _ ≤ ∫⁻ u in V, (highDimZ α)⁻¹ * highDimWeight α u ∂volume := by
            refine setLIntegral_mono' hV_open.measurableSet fun u _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (highDimWeight_lower α hα u) bot_le
    exact (ENNReal.mul_pos hc_pos.ne' hV_pos.ne').trans_le hμU_ge |>.ne'
  exact Measure.support_eq_univ

/-- The stationary distribution `nearestStationary (highDimDensityProb β hβ0 hβ1 α hα) j k` has
full topological support `Set.univ`. -/
theorem support_nearestStationary_highDimDensityProb (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (α : ℝ) (hα : 0 < α) (j k : ℕ) :
    Measure.support
        (nearestStationary (highDimDensityProb β hβ0 hβ1 α hα) j k :
          Measure (WeightedHypercube β hβ0 hβ1)) =
      Set.univ := by
  rw [support_nearestStationary, support_highDimDensityProb]

/-- `nearestStationary (highDimDensityProb β hβ0 hβ1 α hα) j k` is invariant for
`nearestKernel (highDimDensityProb β hβ0 hβ1 α hα) j k` when `1 ≤ j ≤ k` and `2 ≤ k`. -/
theorem nearestStationary_highDimDensityProb_invariant (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (α : ℝ) (hα : 0 < α) {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k) :
    (nearestKernel (highDimDensityProb β hβ0 hβ1 α hα) j k).Invariant
      (nearestStationary (highDimDensityProb β hβ0 hβ1 α hα) j k :
        Measure (WeightedHypercube β hβ0 hβ1)) :=
  nearestStationary_invariant (highDimDensityProb β hβ0 hβ1 α hα) hj1 hjk hk

/-- Every metric sphere `Metric.sphere s r` in `WeightedHypercube β hβ0 hβ1` has
`highDimDensityProb` measure zero, i.e., `dist s Y` has a non-atomic distribution for every
`s`. -/
theorem highDimDensityProb_sphere_eq_zero (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (α : ℝ) (hα : 0 < α) (s : WeightedHypercube β hβ0 hβ1) (r : ℝ) :
    (highDimDensityProb β hβ0 hβ1 α hα : Measure (WeightedHypercube β hβ0 hβ1))
      (Metric.sphere s r) = 0 := by
  let S : Set (Fin 10 → unitInterval) :=
    (WeightedHypercube.mk (β := β) (hβ0 := hβ0) (hβ1 := hβ1)) ⁻¹' (Metric.sphere s r)
  have hS_meas : MeasurableSet S :=
    Metric.isClosed_sphere.measurableSet.preimage
      (WeightedHypercube.homeomorph (β := β) (hβ0 := hβ0) (hβ1 := hβ1)).symm.continuous.measurable
  have hvol_S : (volume : Measure (Fin 10 → unitInterval)) S = 0 := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 10 ↦ unitInterval) 0
    have hmp : MeasurePreserving e (volume : Measure (Fin 10 → unitInterval))
        ((volume : Measure unitInterval).prod (volume : Measure (Fin 9 → unitInterval))) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 10 ↦ unitInterval) 0
    have he_S : (volume : Measure (Fin 10 → unitInterval)) S =
        ((volume : Measure unitInterval).prod (volume : Measure (Fin 9 → unitInterval)))
          (e.symm ⁻¹' S) :=
      (hmp.symm.measure_preimage hS_meas.nullMeasurableSet).symm
    rw [he_S, Measure.prod_apply_symm (e.symm.measurable hS_meas)]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun v ↦ ?_)
    let C : ℝ := ∑ j : Fin 9, β ^ (j.1 + 2) * |((s.toFun j.succ : ℝ) - (v j : ℝ))|
    let d : ℝ := (r - C) / β
    let t₁ : Set unitInterval := {t : unitInterval | (t : ℝ) = (s.toFun 0 : ℝ) - d}
    let t₂ : Set unitInterval := {t : unitInterval | (t : ℝ) = (s.toFun 0 : ℝ) + d}
    have ht₁_null : (volume : Measure unitInterval) t₁ = 0 := by
      by_cases hmem : (s.toFun 0 : ℝ) - d ∈ unitInterval
      · have heq : t₁ = {⟨(s.toFun 0 : ℝ) - d, hmem⟩} := by
          ext t; simp [t₁, Subtype.ext_iff]
        rw [heq, measure_singleton]
      · have heq : t₁ = ∅ := by
          ext t; simp only [t₁, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro ht; exact hmem (ht ▸ t.2)
        rw [heq, measure_empty]
    have ht₂_null : (volume : Measure unitInterval) t₂ = 0 := by
      by_cases hmem : (s.toFun 0 : ℝ) + d ∈ unitInterval
      · have heq : t₂ = {⟨(s.toFun 0 : ℝ) + d, hmem⟩} := by
          ext t; simp [t₂, Subtype.ext_iff]
        rw [heq, measure_singleton]
      · have heq : t₂ = ∅ := by
          ext t; simp only [t₂, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro ht; exact hmem (ht ▸ t.2)
        rw [heq, measure_empty]
    have hsub : {t : unitInterval | (t, v) ∈ e.symm ⁻¹' S} ⊆ t₁ ∪ t₂ := by
      intro t ht
      rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_preimage, Metric.mem_sphere, dist_comm,
        WeightedHypercube.dist_eq, Fin.sum_univ_succ] at ht
      have h0 : (e.symm (t, v)) 0 = t := by simp [e]
      have hsucc : ∀ j : Fin 9, (e.symm (t, v)) j.succ = v j := fun j ↦ by simp [e]
      simp only [h0, hsucc, Fin.val_zero, zero_add, pow_one, Fin.val_succ] at ht
      have hC_eq : β * |((s.toFun 0 : ℝ) - (t : ℝ))| = r - C := by linarith
      have habs : |((s.toFun 0 : ℝ) - (t : ℝ))| = d := by
        dsimp [d]
        rw [← hC_eq, mul_div_cancel_left₀ _ hβ0.ne']
      rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
      · exact Or.inl (show (t : ℝ) = (s.toFun 0 : ℝ) - d by linarith)
      · exact Or.inr (show (t : ℝ) = (s.toFun 0 : ℝ) + d by linarith)
    exact measure_mono_null hsub (measure_union_null ht₁_null ht₂_null)
  have hmk_meas : Measurable (WeightedHypercube.mk (β := β) (hβ0 := hβ0) (hβ1 := hβ1)) :=
    (WeightedHypercube.homeomorph (β := β) (hβ0 := hβ0) (hβ1 := hβ1)).symm.continuous.measurable
  rw [coe_highDimDensityProb, Measure.map_apply hmk_meas Metric.isClosed_sphere.measurableSet,
    withDensity_apply _ hS_meas]
  exact setLIntegral_measure_zero S _ hvol_S

/-- From any point `s : WeightedHypercube β hβ0 hβ1`, two independent samples from
`highDimDensityProb` have distinct distances to `s` almost surely. -/
theorem highDimDensityProb_dist_tie_eq_zero (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (α : ℝ) (hα : 0 < α) (s : WeightedHypercube β hβ0 hβ1) :
    ((highDimDensityProb β hβ0 hβ1 α hα : Measure (WeightedHypercube β hβ0 hβ1)).prod
        (highDimDensityProb β hβ0 hβ1 α hα : Measure (WeightedHypercube β hβ0 hβ1)))
      {p | dist s p.1 = dist s p.2} = 0 := by
  let μ := (highDimDensityProb β hβ0 hβ1 α hα : Measure (WeightedHypercube β hβ0 hβ1))
  have hset : MeasurableSet {p : WeightedHypercube β hβ0 hβ1 × WeightedHypercube β hβ0 hβ1 |
      dist s p.1 = dist s p.2} :=
    (isClosed_eq (continuous_const.dist continuous_fst)
      (continuous_const.dist continuous_snd)).measurableSet
  rw [Measure.prod_apply hset]
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun y₁ ↦ ?_)
  have hfib : {y₂ : WeightedHypercube β hβ0 hβ1 | dist s y₁ = dist s y₂} =
      Metric.sphere s (dist s y₁) := by
    ext y₂
    simp [Metric.mem_sphere, dist_comm, eq_comm]
  change μ {y₂ : WeightedHypercube β hβ0 hβ1 | dist s y₁ = dist s y₂} = 0
  rw [hfib]
  exact highDimDensityProb_sphere_eq_zero β hβ0 hβ1 α hα s (dist s y₁)

/-- `HasNoDistTiesAt` holds at every point `s : WeightedHypercube β hβ0 hβ1` for
`highDimDensityProb`. -/
theorem hasNoDistTiesAt_highDimDensityProb (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (α : ℝ) (hα : 0 < α) (s : WeightedHypercube β hβ0 hβ1) :
    HasNoDistTiesAt (highDimDensityProb β hβ0 hβ1 α hα) s := by
  rw [hasNoDistTiesAt_iff]
  exact highDimDensityProb_dist_tie_eq_zero β hβ0 hβ1 α hα s

/-- `HasNonatomicDist` holds at every point `s : WeightedHypercube β hβ0 hβ1` for
`highDimDensityProb`. -/
theorem hasNonatomicDist_highDimDensityProb (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (α : ℝ) (hα : 0 < α) (s : WeightedHypercube β hβ0 hβ1) :
    HasNonatomicDist (highDimDensityProb β hβ0 hβ1 α hα) s :=
  (hasNonatomicDist_iff_hasNoDistTiesAt (highDimDensityProb β hβ0 hβ1 α hα) s).mpr
    (hasNoDistTiesAt_highDimDensityProb β hβ0 hβ1 α hα s)

/-- `highDimDensityProb` satisfies the almost-everywhere tie-free distance condition
`HasAEDistTiesFree`. -/
theorem hasAEDistTiesFree_highDimDensityProb (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (α : ℝ) (hα : 0 < α) :
    HasAEDistTiesFree (highDimDensityProb β hβ0 hβ1 α hα) := by
  rw [hasAEDistTiesFree_iff]
  exact Filter.Eventually.of_forall (hasNonatomicDist_highDimDensityProb β hβ0 hβ1 α hα)

/-- For every `j, k : ℕ`, the $j$-th nearest sample Markov kernel
`nearestKernel (highDimDensityProb β hβ0 hβ1 α hα) j k` is a Feller transition kernel on
`WeightedHypercube β hβ0 hβ1`. -/
theorem isFellerKernel_nearestKernel_highDimDensityProb (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (α : ℝ) (hα : 0 < α) (j k : ℕ) :
    IsFellerKernel (nearestKernel (highDimDensityProb β hβ0 hβ1 α hα) j k) :=
  isFellerKernel_nearestKernel_of_forall (hasNoDistTiesAt_highDimDensityProb β hβ0 hβ1 α hα) j k

end HighDimDensity

end Papers.arxiv_2403_18153
