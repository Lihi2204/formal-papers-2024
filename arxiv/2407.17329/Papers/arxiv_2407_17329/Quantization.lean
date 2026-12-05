module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erell Gachon, Jérémie Bigot, Elsa Cazelles,
   Audrey Bidet, Jean-Philippe Vial, Pierre-Yves Dumas, Aguirre Mimoun, "Low dimensional
   representation of multi-patient flow cytometry datasets using optimal transport for minimal
   residual disease detection in leukemia", arXiv:2407.17329 (v1),
   https://arxiv.org/abs/2407.17329. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17329.Defs

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Mean Measure Quantization and Varying-Weight Wasserstein Barycenters (`arXiv:2407.17329v1`)

This module formalizes Section 2.4.2 and Proposition 1 of E. Gachon, J. Bigot, E. Cazelles, A.
Bidet, J.-P. Vial, P.-Y. Dumas, and
A. Mimoun, *Low dimensional representation of multi-patient flow cytometry datasets using optimal
transport for minimal residual disease detection in leukemia* (`arXiv:2407.17329v1`).

## Main declarations

- `Papers.arxiv_2407_17329.voronoiQuantizationWeights`,
  `Papers.arxiv_2407_17329.voronoiQuantizationWeights_apply`,
  `Papers.arxiv_2407_17329.discreteSimplexMeasure_voronoiQuantizationWeights_eq`:
  Voronoi cell probability weights $a_k = \mu(V_{x_k})$ in `Convexity.StdSimplex ℝ (Fin K)` and
  identification of `discreteSimplexMeasure` with `MeasureTheory.voronoiQuantizedMeasure`.
- `Papers.arxiv_2407_17329.prop1_inner_min_le`,
  `Papers.arxiv_2407_17329.prop1_inner_min_eq`:
  inner minimization over simplex weights $a \in (\Sigma_K)^N$ for fixed centers $x$.
- `Papers.arxiv_2407_17329.prop1_min_eq`:
  equivalence of the varying-weight $K$-support Wasserstein barycenter problem, injective
  $K$-means quantization of the mean measure $\overline{\mu}$, and the squared $K$-point
  $2$-Wasserstein quantization error of $\overline{\mu}$.
- `Papers.arxiv_2407_17329.prop1_solution_injective`,
  `Papers.arxiv_2407_17329.prop1_solution_weights`:
  distinctness of optimal support points $x_1, \dots, x_K$ and characterization
  $a^i_k = \mu^i(V_{x_k})$ for any global minimizer $(a, x)$.
- `Papers.arxiv_2407_17329.prop1_nonvacuity_witness`:
  concrete two-dimensional witness with two distinct Lebesgue-absolutely-continuous probability
  measures exhibiting joint satisfiability and an explicit global minimizer.

## Verification

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

noncomputable section

open Convexity MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2407_17329

section PrivateHelpers

private lemma finset_sum_measure_apply {α X : Type*} [MeasurableSpace X] (s : Finset α)
    (ν : α → Measure X) (t : Set X) :
    (∑ i ∈ s, ν i) t = ∑ i ∈ s, ν i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a b ha ih => simp [Finset.sum_insert ha, ih]

private lemma measure_voronoiCell_eq_disjoint {d K : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ ≪ volume)
    (x : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    μ (voronoiCell x k) =
      μ (disjointVoronoiCellIn Set.univ (Finset.univ.image x) (x k)) := by
  rw [voronoiCell_eq_voronoiCellIn]
  refine measure_voronoiCellIn_eq_disjointVoronoiCellIn fun w _ hwx ↦ ?_
  exact hμ (measure_mono_null (fun _ hz ↦ hz.2) (volume_bisector_euclidean_eq_zero hwx.symm))

private lemma sum_voronoiCell_dirac_eq_voronoiQuantizedMeasure {d K : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ ≪ volume)
    {x : Fin K → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    (∑ k : Fin K, μ (voronoiCell x k) • Measure.dirac (x k)) =
      voronoiQuantizedMeasure Set.univ (Finset.univ.image x) μ := by
  rw [voronoiQuantizedMeasure_def, Finset.sum_image hx.injOn]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [measure_voronoiCell_eq_disjoint hμ x k]

private lemma sum_voronoiCell_measure_eq_one {d K : ℕ} (hK : 1 ≤ K)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    {x : Fin K → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    ∑ k : Fin K, μ (voronoiCell x k) = 1 := by
  have hS : (Finset.univ.image x).Nonempty := by
    have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
    exact Finset.univ_nonempty.image x
  have hsum :
      ∑ k : Fin K, μ (voronoiCell x k) =
        ∑ z ∈ Finset.univ.image x,
          μ (disjointVoronoiCellIn Set.univ (Finset.univ.image x) z) := by
    rw [Finset.sum_image hx.injOn]
    exact Finset.sum_congr rfl fun k _ ↦ measure_voronoiCell_eq_disjoint hμ x k
  rw [hsum, ← measure_biUnion_finset
      (pairwiseDisjoint_disjointVoronoiCellIn Set.univ (Finset.univ.image x))
      (fun z _ ↦ measurableSet_disjointVoronoiCellIn MeasurableSet.univ _ z),
    biUnion_disjointVoronoiCellIn Set.univ hS, measure_univ]

private lemma wasserstein2Sq_voronoiQuantizedMeasure_eq_kMeans {d N K : ℕ}
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))} (hμ : ∀ i, μ i ≪ volume)
    {x : Fin K → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    wasserstein2Sq
        (voronoiQuantizedMeasure Set.univ (Finset.univ.image x) (meanMeasure μ))
        (meanMeasure μ) =
      kMeansQuantizationObj μ x := by
  rw [kMeansQuantizationObj_def,
    sum_voronoiCell_dirac_eq_voronoiQuantizedMeasure (meanMeasure_absolutelyContinuous hμ) hx]

private lemma wasserstein2Sq_voronoiQuantizedMeasure_le_of_supported {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : S.Nonempty)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (hνS : ν (S : Set _)ᶜ = 0) :
    wasserstein2Sq (voronoiQuantizedMeasure Set.univ S μ) μ ≤ wasserstein2Sq ν μ := by
  rw [wasserstein2Sq_comm, wasserstein2Sq_comm ν μ, wasserstein2Sq_def, wasserstein2Sq_def]
  have hle : TauCeti.wassersteinEDist 2 μ (voronoiQuantizedMeasure Set.univ S μ) ≤
      TauCeti.wassersteinEDist 2 μ ν :=
    wassersteinEDist_voronoiQuantizedMeasure_le two_ne_zero ENNReal.ofNat_ne_top
      MeasurableSet.univ hS (by simp) hνS
  have hfin : TauCeti.wassersteinEDist 2 μ ν ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hμ).1 hν
  exact (sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).2 (ENNReal.toReal_mono hfin hle)

private lemma quantizationError_sq_le_voronoiQuantizedMeasure {d K : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : S.Nonempty) (hSK : S.card ≤ K)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    (TauCeti.wassersteinQuantizationError 2 K μ).toReal ^ 2 ≤
      wasserstein2Sq (voronoiQuantizedMeasure Set.univ S μ) μ := by
  have hprob : IsProbabilityMeasure (voronoiQuantizedMeasure Set.univ S μ) :=
    isProbabilityMeasure_voronoiQuantizedMeasure MeasurableSet.univ hS (by simp)
  have hsupp : voronoiQuantizedMeasure Set.univ S μ (S : Set _)ᶜ = 0 :=
    voronoiQuantizedMeasure_compl_eq_zero Set.univ S μ
  obtain ⟨z₀, _⟩ := hS
  have hmom : TauCeti.HasFiniteMoment 2 (voronoiQuantizedMeasure Set.univ S μ) :=
    TauCeti.hasFiniteMoment_of_ae_mem_finset (s := S) z₀ (mem_ae_iff.2 hsupp)
  have hfin : TauCeti.wassersteinEDist 2 μ (voronoiQuantizedMeasure Set.univ S μ) ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hμ).1 hmom
  have hle : TauCeti.wassersteinQuantizationError 2 K μ ≤
      TauCeti.wassersteinEDist 2 μ (voronoiQuantizedMeasure Set.univ S μ) :=
    TauCeti.wassersteinQuantizationError_le hprob ⟨S, hSK, hsupp⟩
  rw [wasserstein2Sq_comm, wasserstein2Sq_def]
  exact (sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).2 (ENNReal.toReal_mono hfin hle)

private lemma volume_singleton_euclidean_eq_zero {d : ℕ} (hd : 1 ≤ d)
    (z : EuclideanSpace ℝ (Fin d)) :
    volume ({z} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := AffineSubspace.mk' z ⊥
  have hAtop : A ≠ ⊤ := by
    intro htop
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have hmem : z + e₀ ∈ A := htop ▸ AffineSubspace.mem_top ℝ _ _
    rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left, Submodule.mem_bot] at hmem
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, by omega⟩) hmem
    simp [e₀] at h0
  have hAset : (A : Set (EuclideanSpace ℝ (Fin d))) = {z} := by
    ext y
    simp [A, AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_zero]
  rw [← hAset]
  exact Measure.addHaar_affineSubspace volume A hAtop

private lemma integrable_finset_sum_measure {d N : ℕ} (s : Finset (Fin N))
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsFiniteMeasure (μ i)]
    (hmom : ∀ i, TauCeti.HasFiniteMoment 2 (μ i)) (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ dist y z ^ 2) (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a b ha ih =>
    rw [Finset.sum_insert ha]
    refine Integrable.add_measure ?_ ih
    simpa only [Real.rpow_two] using
      integrable_dist_rpow_of_hasFiniteMoment (hmom a) zero_le_two (by simp) z

private lemma integrable_finset_inf'_dist_sq {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : S.Nonempty)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hmom : TauCeti.HasFiniteMoment 2 μ) :
    Integrable (fun y ↦ (S.inf' hS fun z ↦ dist y z) ^ 2) μ := by
  have ⟨z₀, hz₀⟩ := hS
  have hmeas : AEStronglyMeasurable (fun y ↦ (S.inf' hS fun z ↦ dist y z) ^ 2) μ := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
        Metric.infEDist y (S : Set (EuclideanSpace ℝ (Fin d)))) :=
      Metric.continuous_infEDist
    refine ((hcont.measurable.ennreal_toReal.pow_const (2 : ℝ)).aestronglyMeasurable.congr
      (ae_of_all _ fun y ↦ ?_))
    obtain ⟨z₁, hz₁, hmin_y⟩ := S.exists_min_image (fun z ↦ dist y z) hS
    have hinf : S.inf' hS (fun z ↦ dist y z) = dist y z₁ :=
      le_antisymm (Finset.inf'_le (fun z ↦ dist y z) hz₁) (Finset.le_inf' hS _ hmin_y)
    have hed : Metric.infEDist y (S : Set _) = ENNReal.ofReal (S.inf' hS fun z ↦ dist y z) := by
      rw [hinf, ← edist_dist]
      refine le_antisymm (Metric.infEDist_le_edist_of_mem hz₁) (Metric.le_infEDist.2 fun z hz ↦ ?_)
      rw [edist_dist, edist_dist]
      exact ENNReal.ofReal_le_ofReal (hmin_y z hz)
    simp [hed, ENNReal.toReal_ofReal (Finset.le_inf' hS _ fun _ _ ↦ dist_nonneg)]
  refine (integrable_dist_rpow_of_hasFiniteMoment hmom zero_le_two (by simp) z₀).mono' hmeas
    (ae_of_all _ fun y ↦ ?_)
  have hnn : 0 ≤ S.inf' hS fun z ↦ dist y z :=
    Finset.le_inf' hS _ fun _ _ ↦ dist_nonneg
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_two]
  exact (sq_le_sq₀ hnn dist_nonneg).2 (Finset.inf'_le (fun z ↦ dist y z) hz₀)

end PrivateHelpers

section VoronoiWeights

/-- Optimal simplex weight vector $a_k = \mu(V_{x_k})$ on `Fin K` associated with an absolutely
continuous probability measure $\mu$ on $\mathbb{R}^d$ and distinct centers
$x : \mathrm{Fin}\,K \to \mathbb{R}^d$ (`1 ≤ K`). -/
def voronoiQuantizationWeights {d K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : Fin K → EuclideanSpace ℝ (Fin d))
    (hK : 1 ≤ K) [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    (hx : Function.Injective x) :
    StdSimplex ℝ (Fin K) where
  weights := Finsupp.equivFunOnFinite.symm fun k ↦ (μ (voronoiCell x k)).toReal
  nonneg k := by
    change 0 ≤ (Finsupp.equivFunOnFinite.symm fun k ↦ (μ (voronoiCell x k)).toReal) k
    rw [Finsupp.equivFunOnFinite_symm_apply_apply]
    exact ENNReal.toReal_nonneg
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [← ENNReal.toReal_sum (fun k _ ↦ measure_ne_top μ _),
      sum_voronoiCell_measure_eq_one hK hμ hx, ENNReal.toReal_one]

/-- Coordinate evaluation of `voronoiQuantizationWeights`. -/
@[simp]
theorem voronoiQuantizationWeights_apply {d K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : Fin K → EuclideanSpace ℝ (Fin d))
    (hK : 1 ≤ K) [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    (hx : Function.Injective x) (k : Fin K) :
    (voronoiQuantizationWeights μ x hK hμ hx).weights k = (μ (voronoiCell x k)).toReal :=
  Finsupp.equivFunOnFinite_symm_apply_apply (fun k ↦ (μ (voronoiCell x k)).toReal) k

/-- Pushing `voronoiQuantizationWeights` through `discreteSimplexMeasure` yields
`MeasureTheory.voronoiQuantizedMeasure` on `Finset.univ.image x`. -/
theorem discreteSimplexMeasure_voronoiQuantizationWeights_eq {d K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : Fin K → EuclideanSpace ℝ (Fin d))
    (hK : 1 ≤ K) [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    (hx : Function.Injective x) :
    discreteSimplexMeasure (voronoiQuantizationWeights μ x hK hμ hx) x =
      voronoiQuantizedMeasure Set.univ (Finset.univ.image x) μ := by
  rw [discreteSimplexMeasure_def, ← sum_voronoiCell_dirac_eq_voronoiQuantizedMeasure hμ hx]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [voronoiQuantizationWeights_apply, ENNReal.ofReal_toReal (measure_ne_top μ _)]

end VoronoiWeights

section InnerMinimization

/-- For fixed centers $x$, the quadratic Wasserstein quantization error of the mean measure
$\overline{\mu}$ on the image of $x$ lower-bounds the varying-weight barycenter objective for
every choice of simplex weights $a$. -/
theorem prop1_inner_min_le {d N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hmom : ∀ i, TauCeti.HasFiniteMoment 2 (μ i))
    (a : Fin N → StdSimplex ℝ (Fin K)) (x : Fin K → EuclideanSpace ℝ (Fin d)) :
    wasserstein2Sq
        (voronoiQuantizedMeasure Set.univ (Finset.univ.image x) (meanMeasure μ))
        (meanMeasure μ) ≤
      varyingWeightBarycenterObj μ a x := by
  have hNne : N ≠ 0 := by omega
  let S : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image x
  have hS : S.Nonempty := by
    have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
    exact Finset.univ_nonempty.image x
  let νAvg : Measure (EuclideanSpace ℝ (Fin d)) :=
    ((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N, discreteSimplexMeasure (a i) x
  have hνAvg_prob : IsProbabilityMeasure νAvg := by
    refine ⟨?_⟩
    have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hNne
    have hNtop : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top N
    have hinst : ∀ i : Fin N, IsProbabilityMeasure (discreteSimplexMeasure (a i) x) :=
      fun i ↦ isProbabilityMeasure_discreteSimplexMeasure (a i) x
    dsimp only [νAvg]
    rw [smul_apply, finset_sum_measure_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hN0 hNtop
  have hνAvg_supp : νAvg (S : Set _)ᶜ = 0 := by
    dsimp only [νAvg]
    rw [smul_apply, finset_sum_measure_apply]
    have hsum : ∑ i : Fin N, discreteSimplexMeasure (a i) x (S : Set _)ᶜ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ discreteSimplexMeasure_compl_range_eq_zero (a i) x
    rw [hsum, smul_eq_mul, mul_zero]
  have ⟨z₀, _⟩ := hS
  have hνAvg_mom : TauCeti.HasFiniteMoment 2 νAvg :=
    TauCeti.hasFiniteMoment_of_ae_mem_finset (s := S) z₀ (mem_ae_iff.2 hνAvg_supp)
  have hmean_prob : IsProbabilityMeasure (meanMeasure μ) := isProbabilityMeasure_meanMeasure hN μ
  have hmean_mom : TauCeti.HasFiniteMoment 2 (meanMeasure μ) := hasFiniteMoment_meanMeasure hN hmom
  have hstep1 :
      wasserstein2Sq (voronoiQuantizedMeasure Set.univ S (meanMeasure μ)) (meanMeasure μ) ≤
        wasserstein2Sq νAvg (meanMeasure μ) :=
    wasserstein2Sq_voronoiQuantizedMeasure_le_of_supported hS hmean_mom hνAvg_mom hνAvg_supp
  have hmix :
      TauCeti.wassersteinEDist 2 νAvg (meanMeasure μ) ^ (2 : ℝ≥0∞).toReal ≤
        ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) *
          TauCeti.wassersteinEDist 2 (discreteSimplexMeasure (a i) x) (μ i) ^
            (2 : ℝ≥0∞).toReal := by
    dsimp only [νAvg]
    rw [meanMeasure_def, Finset.smul_sum, Finset.smul_sum]
    exact TauCeti.wassersteinEDist_finset_sum_smul_rpow_le measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top Finset.univ
      (fun _ _ ↦ ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hNne))
      (fun i ↦ discreteSimplexMeasure (a i) x) μ
  simp only [ENNReal.toReal_ofNat] at hmix
  have hterm_ne_top : ∀ i : Fin N,
      TauCeti.wassersteinEDist 2 (discreteSimplexMeasure (a i) x) (μ i) ≠ ∞ := fun i ↦ by
    have hp1 := isProbabilityMeasure_discreteSimplexMeasure (a i) x
    have hm1 := hasFiniteMoment_discreteSimplexMeasure hK (a i) x
    exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hm1).1 (hmom i)
  have hsum_ne_top :
      (∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) *
        TauCeti.wassersteinEDist 2 (discreteSimplexMeasure (a i) x) (μ i) ^ (2 : ℝ)) ≠ ∞ := by
    refine ENNReal.sum_ne_top.2 fun i _ ↦ ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hNne)) ?_
    exact ENNReal.rpow_ne_top_of_nonneg zero_le_two (hterm_ne_top i)
  have hreal := ENNReal.toReal_mono hsum_ne_top hmix
  rw [ENNReal.rpow_two, ENNReal.toReal_pow, ENNReal.toReal_sum fun i _ ↦
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hNne))
      (ENNReal.rpow_ne_top_of_nonneg zero_le_two (hterm_ne_top i))] at hreal
  have hstep2 : wasserstein2Sq νAvg (meanMeasure μ) ≤ varyingWeightBarycenterObj μ a x := by
    rw [wasserstein2Sq_def, varyingWeightBarycenterObj_def, Finset.mul_sum]
    refine hreal.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.rpow_two,
      ENNReal.toReal_pow, wasserstein2Sq_def]
  exact hstep1.trans hstep2

/-- For injective centers $x$ and Lebesgue-absolutely-continuous probability measures $\mu^i$
with finite second moments, `kMeansQuantizationObj μ x` is the minimum over simplex weights
$a \in (\Sigma_K)^N$ of `varyingWeightBarycenterObj μ a x`, attained at the Voronoi weights
$a^i_k = \mu^i(V_{x_k})$. -/
theorem prop1_inner_min_eq {d N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, μ i ≪ volume) (hmom : ∀ i, TauCeti.HasFiniteMoment 2 (μ i))
    {x : Fin K → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    (∀ a : Fin N → StdSimplex ℝ (Fin K),
      kMeansQuantizationObj μ x ≤ varyingWeightBarycenterObj μ a x) ∧
    varyingWeightBarycenterObj μ
      (fun i ↦ voronoiQuantizationWeights (μ i) x hK (hμ i) hx) x =
      kMeansQuantizationObj μ x ∧
    sInf {v | ∃ a : Fin N → StdSimplex ℝ (Fin K),
      v = varyingWeightBarycenterObj μ a x} = kMeansQuantizationObj μ x := by
  let S : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image x
  have hS : S.Nonempty := by
    have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
    exact Finset.univ_nonempty.image x
  have hle : ∀ a : Fin N → StdSimplex ℝ (Fin K),
      kMeansQuantizationObj μ x ≤ varyingWeightBarycenterObj μ a x := fun a ↦ by
    rw [← wasserstein2Sq_voronoiQuantizedMeasure_eq_kMeans hμ hx]
    exact prop1_inner_min_le hN hK hmom a x
  let a₀ : Fin N → StdSimplex ℝ (Fin K) :=
    fun i ↦ voronoiQuantizationWeights (μ i) x hK (hμ i) hx
  have hbis_i : ∀ (i : Fin N) (z : EuclideanSpace ℝ (Fin d)) (_ : z ∈ S)
      (w : EuclideanSpace ℝ (Fin d)) (_ : w ∈ S),
      w ≠ z → μ i {y ∈ Set.univ | dist y z = dist y w} = 0 := fun i z _ w _ hwz ↦
    hμ i (measure_mono_null (fun _ hz ↦ hz.2) (volume_bisector_euclidean_eq_zero hwz.symm))
  have hbis_mean : ∀ (z : EuclideanSpace ℝ (Fin d)) (_ : z ∈ S)
      (w : EuclideanSpace ℝ (Fin d)) (_ : w ∈ S),
      w ≠ z → meanMeasure μ {y ∈ Set.univ | dist y z = dist y w} = 0 := fun z _ w _ hwz ↦
    meanMeasure_absolutelyContinuous hμ
      (measure_mono_null (fun _ hz ↦ hz.2) (volume_bisector_euclidean_eq_zero hwz.symm))
  have hterm : ∀ i : Fin N,
      wasserstein2Sq (discreteSimplexMeasure (a₀ i) x) (μ i) =
        ∑ k : Fin K, ∫ y in voronoiCell x k, dist y (x k) ^ 2 ∂(μ i) := by
    intro i
    rw [discreteSimplexMeasure_voronoiQuantizationWeights_eq (μ i) x hK (hμ i) hx,
      wasserstein2Sq_comm, wasserstein2Sq_def,
      show (TauCeti.wassersteinEDist 2 (μ i)
          (voronoiQuantizedMeasure Set.univ S (μ i))).toReal ^ 2 =
        (TauCeti.wassersteinEDist (ENNReal.ofReal 2) (μ i)
          (voronoiQuantizedMeasure Set.univ S (μ i))).toReal ^ (2 : ℝ) by norm_num,
      wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_sum_voronoiCellIn
        (by norm_num : (1 : ℝ) ≤ 2) MeasurableSet.univ hS
        (by simpa using hmom i) (by simp) (hbis_i i),
      Finset.sum_image hx.injOn]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← voronoiCell_eq_voronoiCellIn]
    simp only [Real.rpow_two]
  have hint_mean : ∀ k : Fin K,
      ((N : ℝ)⁻¹) * ∑ i : Fin N, ∫ y in voronoiCell x k, dist y (x k) ^ 2 ∂(μ i) =
        ∫ y in voronoiCell x k, dist y (x k) ^ 2 ∂(meanMeasure μ) := by
    intro k
    have hsum_int :
        ∑ i : Fin N, ∫ y in voronoiCell x k, dist y (x k) ^ 2 ∂(μ i) =
          ∫ y in voronoiCell x k, dist y (x k) ^ 2 ∂(∑ i : Fin N, μ i) := by
      induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
      | empty => simp
      | @insert a b ha ih =>
        have hint_a : IntegrableOn (fun y ↦ dist y (x k) ^ 2) (voronoiCell x k) (μ a) := by
          simpa only [Real.rpow_two] using
            (integrable_dist_rpow_of_hasFiniteMoment (hmom a) zero_le_two
              (by simp) (x k)).integrableOn
        have hint_b : IntegrableOn (fun y ↦ dist y (x k) ^ 2) (voronoiCell x k) (∑ i ∈ b, μ i) :=
          (integrable_finset_sum_measure b hmom (x k)).integrableOn
        rw [Finset.sum_insert ha, ih, Finset.sum_insert ha, Measure.restrict_add,
          integral_add_measure hint_a hint_b, add_comm]
    rw [meanMeasure_def, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, smul_eq_mul, hsum_int]
  have hmean_prob : IsProbabilityMeasure (meanMeasure μ) := isProbabilityMeasure_meanMeasure hN μ
  have hmean_mom : TauCeti.HasFiniteMoment 2 (meanMeasure μ) := hasFiniteMoment_meanMeasure hN hmom
  have hatt : varyingWeightBarycenterObj μ a₀ x = kMeansQuantizationObj μ x := by
    rw [varyingWeightBarycenterObj_def]
    simp_rw [hterm]
    rw [Finset.sum_comm, Finset.mul_sum]
    simp_rw [hint_mean]
    rw [← wasserstein2Sq_voronoiQuantizedMeasure_eq_kMeans hμ hx, wasserstein2Sq_comm,
      wasserstein2Sq_def,
      show (TauCeti.wassersteinEDist 2 (meanMeasure μ)
          (voronoiQuantizedMeasure Set.univ S (meanMeasure μ))).toReal ^ 2 =
        (TauCeti.wassersteinEDist (ENNReal.ofReal 2) (meanMeasure μ)
          (voronoiQuantizedMeasure Set.univ S (meanMeasure μ))).toReal ^ (2 : ℝ) by norm_num,
      wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_sum_voronoiCellIn
        (by norm_num : (1 : ℝ) ≤ 2) MeasurableSet.univ hS
        (by simpa using hmean_mom) (by simp) hbis_mean,
      Finset.sum_image hx.injOn]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← voronoiCell_eq_voronoiCellIn]
    simp only [Real.rpow_two]
  have hmem : kMeansQuantizationObj μ x ∈
      {v | ∃ a : Fin N → StdSimplex ℝ (Fin K), v = varyingWeightBarycenterObj μ a x} :=
    ⟨a₀, hatt.symm⟩
  refine ⟨hle, hatt, le_antisymm ?_ ?_⟩
  · exact csInf_le ⟨0, fun _ ⟨a, hv⟩ ↦ hv ▸ (wasserstein2Sq_nonneg _ _).trans (hle a)⟩ hmem
  · refine le_csInf ⟨kMeansQuantizationObj μ x, hmem⟩ ?_
    rintro _ ⟨a, rfl⟩
    exact hle a

end InnerMinimization

section GlobalEquivalenceAndOptimality

/-- Equivalence between the varying-weight $K$-support Wasserstein barycenter problem, injective
$K$-means quantization of the mean measure $\overline{\mu}$, and the squared $K$-point
$2$-Wasserstein quantization error of $\overline{\mu}$. -/
theorem prop1_min_eq {d N K : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) (hK : 1 ≤ K)
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, μ i ≪ volume) (hmom : ∀ i, TauCeti.HasFiniteMoment 2 (μ i)) :
    sInf {v | ∃ (a : Fin N → StdSimplex ℝ (Fin K))
        (x : Fin K → EuclideanSpace ℝ (Fin d)), v = varyingWeightBarycenterObj μ a x} =
      sInf {v | ∃ x : Fin K → EuclideanSpace ℝ (Fin d),
        Function.Injective x ∧ v = kMeansQuantizationObj μ x} ∧
    sInf {v | ∃ (a : Fin N → StdSimplex ℝ (Fin K))
        (x : Fin K → EuclideanSpace ℝ (Fin d)), v = varyingWeightBarycenterObj μ a x} =
      (TauCeti.wassersteinQuantizationError 2 K (meanMeasure μ)).toReal ^ 2 := by
  let Vbary : Set ℝ := {v | ∃ (a : Fin N → StdSimplex ℝ (Fin K))
      (x : Fin K → EuclideanSpace ℝ (Fin d)), v = varyingWeightBarycenterObj μ a x}
  let Vinj : Set ℝ := {v | ∃ x : Fin K → EuclideanSpace ℝ (Fin d),
      Function.Injective x ∧ v = kMeansQuantizationObj μ x}
  let Q : ℝ := (TauCeti.wassersteinQuantizationError 2 K (meanMeasure μ)).toReal ^ 2
  have hmean_prob : IsProbabilityMeasure (meanMeasure μ) := isProbabilityMeasure_meanMeasure hN μ
  have hmean_mom : TauCeti.HasFiniteMoment 2 (meanMeasure μ) := hasFiniteMoment_meanMeasure hN hmom
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, by omega⟩) h
    simp [e₀] at h0
  let x₀ : Fin K → EuclideanSpace ℝ (Fin d) := fun k ↦ (k : ℝ) • e₀
  have hx₀ : Function.Injective x₀ := fun i j hij ↦
    Fin.ext (Nat.cast_injective (smul_left_injective ℝ he₀ hij))
  have hVinj_ne : Vinj.Nonempty := ⟨kMeansQuantizationObj μ x₀, x₀, hx₀, rfl⟩
  have hVbary_bdd : BddBelow Vbary := ⟨0, fun _ ⟨a, x, hv⟩ ↦ by
    rw [hv, varyingWeightBarycenterObj_def]
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ wasserstein2Sq_nonneg _ _)⟩
  have hVinj_sub : Vinj ⊆ Vbary := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨fun i ↦ voronoiQuantizationWeights (μ i) x hK (hμ i) hx, x,
      (prop1_inner_min_eq hN hK hμ hmom hx).2.1.symm⟩
  have hVbary_le_Vinj : sInf Vbary ≤ sInf Vinj := csInf_le_csInf hVbary_bdd hVinj_ne hVinj_sub
  have hQ_le_Vbary : Q ≤ sInf Vbary := by
    refine le_csInf (hVinj_ne.mono hVinj_sub) ?_
    rintro _ ⟨a, x, rfl⟩
    have hS : (Finset.univ.image x).Nonempty := by
      have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
      exact Finset.univ_nonempty.image x
    have hcard : (Finset.univ.image x).card ≤ K :=
      Finset.card_image_le.trans (by simp)
    exact (quantizationError_sq_le_voronoiQuantizedMeasure hS hcard hmean_mom).trans
      (prop1_inner_min_le hN hK hmom a x)
  have hQ_eq := wassersteinQuantizationError_toReal_rpow_eq_iInf_card_eq_univ
    (by norm_num : (1 : ℝ) ≤ 2) hK
    ⟨Finset.univ.image x₀, by rw [Finset.card_image_of_injective _ hx₀, Finset.card_fin]⟩
    (by simpa using hmean_mom)
  simp only [ENNReal.ofReal_ofNat, Real.rpow_two] at hQ_eq
  have hVinj_le_Q : sInf Vinj ≤ Q := by
    dsimp only [Q]
    rw [hQ_eq]
    refine csInf_le_csInf (hVbary_bdd.mono hVinj_sub)
      ⟨_, Finset.univ.image x₀, by rw [Finset.card_image_of_injective _ hx₀, Finset.card_fin],
        rfl⟩ ?_
    rintro _ ⟨S, hScard, rfl⟩
    let eqv : Fin K ≃ S := (finCongr hScard.symm).trans S.equivFin.symm
    let x : Fin K → EuclideanSpace ℝ (Fin d) := fun k ↦ (eqv k).1
    have hx : Function.Injective x := fun i j hij ↦ eqv.injective (Subtype.ext hij)
    have himg : Finset.univ.image x = S := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, x]
      refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ (eqv k).2, fun hz ↦ ?_⟩
      exact ⟨eqv.symm ⟨z, hz⟩, by simp⟩
    have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    refine ⟨x, hx, ?_⟩
    rw [← wasserstein2Sq_voronoiQuantizedMeasure_eq_kMeans hμ hx, himg, wasserstein2Sq_comm,
      wasserstein2Sq_def,
      show (TauCeti.wassersteinEDist 2 (meanMeasure μ)
          (voronoiQuantizedMeasure Set.univ S (meanMeasure μ))).toReal ^ 2 =
        (TauCeti.wassersteinEDist (ENNReal.ofReal 2) (meanMeasure μ)
          (voronoiQuantizedMeasure Set.univ S (meanMeasure μ))).toReal ^ (2 : ℝ) by norm_num,
      wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_sum_disjointVoronoiCellIn
        (by norm_num : (1 : ℝ) ≤ 2) MeasurableSet.univ hSne
        (by simpa using hmean_mom) (by simp)]
    simp only [Real.rpow_two]
  have h1 : sInf Vbary = sInf Vinj := le_antisymm hVbary_le_Vinj (hVinj_le_Q.trans hQ_le_Vbary)
  exact ⟨h1, h1.trans (le_antisymm hVinj_le_Q (hQ_le_Vbary.trans hVbary_le_Vinj))⟩

/-- Any global minimizer $(a, x)$ of `varyingWeightBarycenterObj μ` over
$(\Sigma_K)^N \times (\mathbb{R}^d)^K$ has pairwise distinct support points $x_1, \dots, x_K$. -/
theorem prop1_solution_injective {d N K : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) (hK : 1 ≤ K)
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, μ i ≪ volume) (hmom : ∀ i, TauCeti.HasFiniteMoment 2 (μ i))
    {a : Fin N → StdSimplex ℝ (Fin K)} {x : Fin K → EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ (a' : Fin N → StdSimplex ℝ (Fin K))
      (x' : Fin K → EuclideanSpace ℝ (Fin d)),
      varyingWeightBarycenterObj μ a x ≤ varyingWeightBarycenterObj μ a' x') :
    Function.Injective x := by
  by_contra hnot_inj
  let S : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image x
  have hS : S.Nonempty := by
    have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
    exact Finset.univ_nonempty.image x
  have hScard_lt : S.card < K := by
    have hle : S.card ≤ K := Finset.card_image_le.trans (by simp)
    refine lt_of_le_of_ne hle fun heq ↦ hnot_inj ?_
    have hinj := Finset.card_image_iff.1 (heq.trans (Fintype.card_fin K).symm)
    exact fun i j hij ↦ hinj (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hmean_prob : IsProbabilityMeasure (meanMeasure μ) := isProbabilityMeasure_meanMeasure hN μ
  have hmean_ac : meanMeasure μ ≪ volume := meanMeasure_absolutelyContinuous hμ
  have hmean_mom : TauCeti.HasFiniteMoment 2 (meanMeasure μ) := hasFiniteMoment_meanMeasure hN hmom
  have hVbary_eq_Q := (prop1_min_eq hd hN hK hμ hmom).2
  have hmem_ax : varyingWeightBarycenterObj μ a x ∈
      {v | ∃ (a' : Fin N → StdSimplex ℝ (Fin K))
        (x' : Fin K → EuclideanSpace ℝ (Fin d)), v = varyingWeightBarycenterObj μ a' x'} :=
    ⟨a, x, rfl⟩
  have hobj_eq_Q : varyingWeightBarycenterObj μ a x =
      (TauCeti.wassersteinQuantizationError 2 K (meanMeasure μ)).toReal ^ 2 := by
    rw [← hVbary_eq_Q]
    refine le_antisymm (le_csInf ⟨_, hmem_ax⟩ fun _ ⟨a', x', hv⟩ ↦ hv ▸ hmin a' x') ?_
    exact csInf_le ⟨0, fun _ ⟨a', x', hv⟩ ↦ by
      rw [hv, varyingWeightBarycenterObj_def]
      exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun i _ ↦ wasserstein2Sq_nonneg _ _)⟩ hmem_ax
  have hS_opt :
      wasserstein2Sq (voronoiQuantizedMeasure Set.univ S (meanMeasure μ)) (meanMeasure μ) =
        (TauCeti.wassersteinQuantizationError 2 K (meanMeasure μ)).toReal ^ 2 :=
    le_antisymm
      ((prop1_inner_min_le hN hK hmom a x).trans_eq hobj_eq_Q)
      (quantizationError_sq_le_voronoiQuantizedMeasure hS hScard_lt.le hmean_mom)
  have hS_null : meanMeasure μ (S : Set _) = 0 := by
    have hunion : (S : Set (EuclideanSpace ℝ (Fin d))) = ⋃ z ∈ S, ({z} : Set _) := by
      ext y; simp
    rw [hunion]
    refine le_antisymm ((measure_biUnion_finset_le S fun z ↦ ({z} : Set _)).trans ?_) zero_le
    exact le_of_eq (Finset.sum_eq_zero fun z _ ↦
      hmean_ac (volume_singleton_euclidean_eq_zero hd z))
  have hSc_prob : meanMeasure μ (S : Set _)ᶜ = 1 :=
    (prob_compl_eq_zero_iff S.measurableSet.compl).1 (by simpa using hS_null)
  let rad : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (S.inf' hS fun z ↦ dist y z) / 3
  have hrad_pos : ∀ y ∈ (S : Set _)ᶜ, 0 < rad y := by
    intro y hy
    have hinf_pos : 0 < S.inf' hS fun z ↦ dist y z := by
      rw [Finset.lt_inf'_iff]
      intro z hz
      exact dist_pos.2 fun hyz ↦ hy (hyz ▸ hz)
    dsimp only [rad]
    linarith
  have hcover : (S : Set _)ᶜ = ⋃ y : {y // y ∈ (S : Set _)ᶜ}, Metric.ball y.1 (rad y.1) := by
    ext y
    simp only [mem_compl_iff, Finset.mem_coe, mem_iUnion, Subtype.exists]
    refine ⟨fun hy ↦ ⟨y, hy, Metric.mem_ball_self (hrad_pos y hy)⟩,
      fun ⟨y', hy', hyball⟩ hyS ↦ ?_⟩
    have hle : 3 * rad y' ≤ dist y' y := by
      dsimp only [rad]
      linarith [Finset.inf'_le (fun z ↦ dist y' z) hyS]
    rw [Metric.mem_ball, dist_comm] at hyball
    linarith [hrad_pos y' hy']
  obtain ⟨C, hC_count, hC_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable
      (fun y : {y // y ∈ (S : Set _)ᶜ} ↦ Metric.ball y.1 (rad y.1))
      (fun _ ↦ Metric.isOpen_ball)
  have hex_pos : ∃ y₀ ∈ C, 0 < meanMeasure μ (Metric.ball y₀.1 (rad y₀.1)) := by
    by_contra hnone
    push Not at hnone
    have hnull : meanMeasure μ (⋃ y ∈ C, Metric.ball y.1 (rad y.1)) = 0 :=
      (measure_biUnion_null_iff hC_count).2 fun y hy ↦ nonpos_iff_eq_zero.1 (hnone y hy)
    rw [hC_cov, ← hcover, hSc_prob] at hnull
    exact one_ne_zero hnull
  obtain ⟨y₀, _, hy₀_pos⟩ := hex_pos
  let δ : ℝ := rad y₀.1
  have hδ_pos : 0 < δ := hrad_pos y₀.1 y₀.2
  let S' : Finset (EuclideanSpace ℝ (Fin d)) := insert y₀.1 S
  have hS' : S'.Nonempty := Finset.insert_nonempty _ _
  have hS'card : S'.card ≤ K := (Finset.card_insert_le _ _).trans (Nat.succ_le_of_lt hScard_lt)
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y₀.1 δ
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hf_int : Integrable (fun w ↦ (S.inf' hS fun z ↦ dist w z) ^ 2) (meanMeasure μ) :=
    integrable_finset_inf'_dist_sq hS hmean_mom
  have hg_int : Integrable (fun w ↦ (S'.inf' hS' fun z ↦ dist w z) ^ 2) (meanMeasure μ) :=
    integrable_finset_inf'_dist_sq hS' hmean_mom
  have hdiff_nonneg : ∀ w, 0 ≤
      (S.inf' hS fun z ↦ dist w z) ^ 2 - (S'.inf' hS' fun z ↦ dist w z) ^ 2 := by
    intro w
    have hnn' : 0 ≤ S'.inf' hS' fun z ↦ dist w z :=
      Finset.le_inf' hS' _ fun _ _ ↦ dist_nonneg
    have hnn : 0 ≤ S.inf' hS fun z ↦ dist w z :=
      Finset.le_inf' hS _ fun _ _ ↦ dist_nonneg
    linarith [(sq_le_sq₀ hnn' hnn).2
      (Finset.le_inf' hS _ fun z hz ↦
        Finset.inf'_le (fun u ↦ dist w u) (Finset.mem_insert_of_mem hz))]
  have hdiff_ball : ∀ w ∈ B, 3 * δ ^ 2 ≤
      (S.inf' hS fun z ↦ dist w z) ^ 2 - (S'.inf' hS' fun z ↦ dist w z) ^ 2 := by
    intro w hw
    rw [Metric.mem_ball] at hw
    have hle1 : S'.inf' hS' (fun z ↦ dist w z) ≤ δ :=
      (Finset.inf'_le (fun z ↦ dist w z) (Finset.mem_insert_self y₀.1 S)).trans hw.le
    have hnn' : 0 ≤ S'.inf' hS' fun z ↦ dist w z :=
      Finset.le_inf' hS' _ fun _ _ ↦ dist_nonneg
    have hge2 : 2 * δ ≤ S.inf' hS fun z ↦ dist w z := by
      refine Finset.le_inf' hS _ fun z hz ↦ ?_
      have h3 : 3 * δ ≤ dist y₀.1 z := by
        dsimp only [δ, rad]
        linarith [Finset.inf'_le (fun u ↦ dist y₀.1 u) hz]
      have htri : dist y₀.1 z ≤ dist y₀.1 w + dist w z := dist_triangle y₀.1 w z
      rw [dist_comm] at hw
      linarith
    have hsq1 : (S'.inf' hS' fun z ↦ dist w z) ^ 2 ≤ δ ^ 2 :=
      (sq_le_sq₀ hnn' hδ_pos.le).2 hle1
    have hsq2 : (2 * δ) ^ 2 ≤ (S.inf' hS fun z ↦ dist w z) ^ 2 :=
      (sq_le_sq₀ (mul_nonneg zero_le_two hδ_pos.le)
        (Finset.le_inf' hS _ fun _ _ ↦ dist_nonneg)).2 hge2
    linarith
  have hB_toReal_pos : 0 < (meanMeasure μ B).toReal :=
    ENNReal.toReal_pos hy₀_pos.ne' (measure_ne_top _ _)
  have hint_pos : 0 <
      ∫ w, ((S.inf' hS fun z ↦ dist w z) ^ 2 - (S'.inf' hS' fun z ↦ dist w z) ^ 2)
        ∂(meanMeasure μ) := by
    calc
      0 < (meanMeasure μ B).toReal * (3 * δ ^ 2) :=
          mul_pos hB_toReal_pos (mul_pos (by norm_num) (sq_pos_of_pos hδ_pos))
      _ = ∫ _ in B, (3 * δ ^ 2) ∂(meanMeasure μ) := by simp [Measure.real_def]
      _ ≤ ∫ w in B, ((S.inf' hS fun z ↦ dist w z) ^ 2 - (S'.inf' hS' fun z ↦ dist w z) ^ 2)
            ∂(meanMeasure μ) :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
            (hf_int.sub hg_int).integrableOn hB_meas hdiff_ball
      _ ≤ ∫ w, ((S.inf' hS fun z ↦ dist w z) ^ 2 - (S'.inf' hS' fun z ↦ dist w z) ^ 2)
            ∂(meanMeasure μ) :=
          setIntegral_le_integral (hf_int.sub hg_int) (ae_of_all _ hdiff_nonneg)
  rw [integral_sub hf_int hg_int, sub_pos] at hint_pos
  have hS'_lt :
      wasserstein2Sq (voronoiQuantizedMeasure Set.univ S' (meanMeasure μ)) (meanMeasure μ) <
        wasserstein2Sq (voronoiQuantizedMeasure Set.univ S (meanMeasure μ)) (meanMeasure μ) := by
    rw [wasserstein2Sq_comm, wasserstein2Sq_comm (voronoiQuantizedMeasure Set.univ S _),
      wasserstein2Sq_def, wasserstein2Sq_def,
      show (TauCeti.wassersteinEDist 2 (meanMeasure μ)
          (voronoiQuantizedMeasure Set.univ S' (meanMeasure μ))).toReal ^ 2 =
        (TauCeti.wassersteinEDist (ENNReal.ofReal 2) (meanMeasure μ)
          (voronoiQuantizedMeasure Set.univ S' (meanMeasure μ))).toReal ^ (2 : ℝ) by norm_num,
      show (TauCeti.wassersteinEDist 2 (meanMeasure μ)
          (voronoiQuantizedMeasure Set.univ S (meanMeasure μ))).toReal ^ 2 =
        (TauCeti.wassersteinEDist (ENNReal.ofReal 2) (meanMeasure μ)
          (voronoiQuantizedMeasure Set.univ S (meanMeasure μ))).toReal ^ (2 : ℝ) by norm_num,
      wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_setIntegral_inf'
        (by norm_num : (1 : ℝ) ≤ 2) MeasurableSet.univ hS'
        (by simpa using hmean_mom) (by simp),
      wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_setIntegral_inf'
        (by norm_num : (1 : ℝ) ≤ 2) MeasurableSet.univ hS
        (by simpa using hmean_mom) (by simp),
      Measure.restrict_univ]
    simpa only [Real.rpow_two] using hint_pos
  have hcontra :=
    (quantizationError_sq_le_voronoiQuantizedMeasure hS' hS'card hmean_mom).trans_lt
      (hS'_lt.trans_eq hS_opt)
  exact lt_irrefl _ hcontra

/-- For any global minimizer $(a, x)$ of `varyingWeightBarycenterObj μ` over
$(\Sigma_K)^N \times (\mathbb{R}^d)^K$, the optimal weights satisfy
$a^i_k = \mu^i(V_{x_k})$ for all $i \in \mathrm{Fin}\,N$ and $k \in \mathrm{Fin}\,K$. -/
theorem prop1_solution_weights {d N K : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) (hK : 1 ≤ K)
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, μ i ≪ volume) (hmom : ∀ i, TauCeti.HasFiniteMoment 2 (μ i))
    {a : Fin N → StdSimplex ℝ (Fin K)} {x : Fin K → EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ (a' : Fin N → StdSimplex ℝ (Fin K))
      (x' : Fin K → EuclideanSpace ℝ (Fin d)),
      varyingWeightBarycenterObj μ a x ≤ varyingWeightBarycenterObj μ a' x')
    (i : Fin N) (k : Fin K) :
    (a i).weights k = (μ i (voronoiCell x k)).toReal := by
  have hx : Function.Injective x := prop1_solution_injective hd hN hK hμ hmom hmin
  let S : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image x
  have hS : S.Nonempty := by
    have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
    exact Finset.univ_nonempty.image x
  let a₀ : Fin N → StdSimplex ℝ (Fin K) :=
    fun j ↦ voronoiQuantizationWeights (μ j) x hK (hμ j) hx
  have hterm_le : ∀ j : Fin N,
      wasserstein2Sq (discreteSimplexMeasure (a₀ j) x) (μ j) ≤
        wasserstein2Sq (discreteSimplexMeasure (a j) x) (μ j) := by
    intro j
    rw [discreteSimplexMeasure_voronoiQuantizationWeights_eq (μ j) x hK (hμ j) hx]
    have hp := isProbabilityMeasure_discreteSimplexMeasure (a j) x
    have hm := hasFiniteMoment_discreteSimplexMeasure hK (a j) x
    exact wasserstein2Sq_voronoiQuantizedMeasure_le_of_supported hS (hmom j) hm
      (discreteSimplexMeasure_compl_range_eq_zero (a j) x)
  have hobj_eq : varyingWeightBarycenterObj μ a x = varyingWeightBarycenterObj μ a₀ x :=
    le_antisymm (hmin a₀ x)
      ((prop1_inner_min_eq hN hK hμ hmom hx).2.1.symm ▸
        (prop1_inner_min_eq hN hK hμ hmom hx).1 a)
  rw [varyingWeightBarycenterObj_def, varyingWeightBarycenterObj_def] at hobj_eq
  have hNpos : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (by omega))
  have hsum_eq :
      ∑ j : Fin N, wasserstein2Sq (discreteSimplexMeasure (a₀ j) x) (μ j) =
        ∑ j : Fin N, wasserstein2Sq (discreteSimplexMeasure (a j) x) (μ j) :=
    (mul_left_cancel₀ hNpos hobj_eq).symm
  have hi_sq_eq :
      wasserstein2Sq (discreteSimplexMeasure (a i) x) (μ i) =
        wasserstein2Sq (voronoiQuantizedMeasure Set.univ S (μ i)) (μ i) := by
    rw [← discreteSimplexMeasure_voronoiQuantizationWeights_eq (μ i) x hK (hμ i) hx]
    exact ((Finset.sum_eq_sum_iff_of_le fun j _ ↦ hterm_le j).1 hsum_eq i (Finset.mem_univ i)).symm
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := discreteSimplexMeasure (a i) x
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_discreteSimplexMeasure (a i) x
  have hν_mom : TauCeti.HasFiniteMoment 2 ν := hasFiniteMoment_discreteSimplexMeasure hK (a i) x
  have hq_prob : IsProbabilityMeasure (voronoiQuantizedMeasure Set.univ S (μ i)) :=
    isProbabilityMeasure_voronoiQuantizedMeasure MeasurableSet.univ hS (by simp)
  have hq_mom : TauCeti.HasFiniteMoment 2 (voronoiQuantizedMeasure Set.univ S (μ i)) := by
    have ⟨z₀, _⟩ := hS
    exact TauCeti.hasFiniteMoment_of_ae_mem_finset (s := S) z₀
      (mem_ae_iff.2 (voronoiQuantizedMeasure_compl_eq_zero Set.univ S (μ i)))
  have hW_ne_top : TauCeti.wassersteinEDist 2 (μ i) ν ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (hmom i)).1 hν_mom
  have hWq_ne_top :
      TauCeti.wassersteinEDist 2 (μ i) (voronoiQuantizedMeasure Set.univ S (μ i)) ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (hmom i)).1 hq_mom
  have hW_eq :
      TauCeti.wassersteinEDist 2 (μ i) ν =
        TauCeti.wassersteinEDist 2 (μ i) (voronoiQuantizedMeasure Set.univ S (μ i)) := by
    rw [wasserstein2Sq_comm, wasserstein2Sq_comm _ (μ i), wasserstein2Sq_def,
      wasserstein2Sq_def] at hi_sq_eq
    have htoReal :
        (TauCeti.wassersteinEDist 2 (μ i) ν).toReal =
          (TauCeti.wassersteinEDist 2 (μ i) (voronoiQuantizedMeasure Set.univ S (μ i))).toReal :=
      (sq_eq_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).1 hi_sq_eq
    exact (ENNReal.toReal_eq_toReal_iff' hW_ne_top hWq_ne_top).1 htoReal
  obtain ⟨π, hπ, hπ_opt⟩ :=
    TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist two_ne_zero ENNReal.ofNat_ne_top (μ i) ν
      ⟨(μ i).prod ν, TauCeti.isCoupling_prod (μ i) ν⟩
  have hπ_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hπ_fst : π.fst = μ i := hπ.fst_eq
  have hπ_snd : π.snd = ν := hπ.snd_eq
  have hp_fst : MeasurePreserving Prod.fst π (μ i) := hπ.measurePreserving_fst
  have hp_snd : MeasurePreserving Prod.snd π ν := hπ.measurePreserving_snd
  have hπ_dist_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      dist z.1 z.2 ^ 2) π := by
    simpa only [dist_eq_norm] using
      TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment (hπ_fst ▸ hmom i) (hπ_snd ▸ hν_mom)
  have hπ_dist_eq :
      ∫ z, dist z.1 z.2 ^ 2 ∂π =
        ∫ y, (S.inf' hS fun w ↦ dist y w) ^ 2 ∂(μ i) := by
    have hlin : ENNReal.ofReal (∫ z, dist z.1 z.2 ^ 2 ∂π) =
        TauCeti.wassersteinEDist 2 (μ i) (voronoiQuantizedMeasure Set.univ S (μ i)) ^ (2 : ℝ) := by
      calc
        ENNReal.ofReal (∫ z, dist z.1 z.2 ^ 2 ∂π)
            = ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π := by
              simpa only [dist_eq_norm, ENNReal.rpow_two] using
                (TauCeti.lintegral_edist_sq_eq_ofReal_integral
                  (by simpa only [dist_eq_norm] using hπ_dist_int)).symm
        _ = eLpNorm (fun z ↦ edist z.1 z.2) 2 π ^ (2 : ℝ) :=
              (TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
                measurable_edist.aemeasurable).symm
        _ = TauCeti.wassersteinEDist 2 (μ i)
              (voronoiQuantizedMeasure Set.univ S (μ i)) ^ (2 : ℝ) := by
              rw [hπ_opt, hW_eq]
    have hto := congrArg ENNReal.toReal hlin
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      ← ENNReal.toReal_rpow,
      show (TauCeti.wassersteinEDist 2 (μ i)
          (voronoiQuantizedMeasure Set.univ S (μ i))).toReal ^ (2 : ℝ) =
        (TauCeti.wassersteinEDist (ENNReal.ofReal 2) (μ i)
          (voronoiQuantizedMeasure Set.univ S (μ i))).toReal ^ (2 : ℝ) by norm_num,
      wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_setIntegral_inf'
        (by norm_num : (1 : ℝ) ≤ 2) MeasurableSet.univ hS
        (by simpa using hmom i) (by simp),
      Measure.restrict_univ] at hto
    simpa only [Real.rpow_two] using hto
  have hinf_int_μ : Integrable (fun y ↦ (S.inf' hS fun w ↦ dist y w) ^ 2) (μ i) :=
    integrable_finset_inf'_dist_sq hS (hmom i)
  have hinf_int_μ_map :
      Integrable (fun y ↦ (S.inf' hS fun w ↦ dist y w) ^ 2) (Measure.map Prod.fst π) :=
    hp_fst.map_eq.symm ▸ hinf_int_μ
  have hinf_int_π : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (S.inf' hS fun w ↦ dist z.1 w) ^ 2) π :=
    (integrable_map_measure hinf_int_μ_map.aestronglyMeasurable measurable_fst.aemeasurable).1
      hinf_int_μ_map
  have hinf_eq_π : ∫ z, (S.inf' hS fun w ↦ dist z.1 w) ^ 2 ∂π =
      ∫ y, (S.inf' hS fun w ↦ dist y w) ^ 2 ∂(μ i) := by
    rw [← hp_fst.map_eq,
      integral_map measurable_fst.aemeasurable hinf_int_μ_map.aestronglyMeasurable]
  have hae_supp : ∀ᵐ z ∂π, z.2 ∈ S :=
    hp_snd.quasiMeasurePreserving.ae
      (mem_ae_iff.2 (discreteSimplexMeasure_compl_range_eq_zero (a i) x))
  have hae_diff_nonneg : (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[π]
      fun z ↦ dist z.1 z.2 ^ 2 - (S.inf' hS fun w ↦ dist z.1 w) ^ 2 := by
    filter_upwards [hae_supp] with z hz
    simp only [Pi.zero_apply, sub_nonneg]
    have hnn : 0 ≤ S.inf' hS fun w ↦ dist z.1 w :=
      Finset.le_inf' hS _ fun _ _ ↦ dist_nonneg
    exact (sq_le_sq₀ hnn dist_nonneg).2 (Finset.inf'_le (fun w ↦ dist z.1 w) hz)
  have hae_eq_inf : ∀ᵐ z ∂π, dist z.1 z.2 = S.inf' hS fun w ↦ dist z.1 w := by
    have hzero :
        ∫ z, (dist z.1 z.2 ^ 2 - (S.inf' hS fun w ↦ dist z.1 w) ^ 2) ∂π = 0 := by
      rw [integral_sub hπ_dist_int hinf_int_π, hπ_dist_eq, hinf_eq_π, sub_self]
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hae_diff_nonneg
      (hπ_dist_int.sub hinf_int_π)).1 hzero
    filter_upwards [hae0] with z hz
    have hsq : dist z.1 z.2 ^ 2 = (S.inf' hS fun w ↦ dist z.1 w) ^ 2 := sub_eq_zero.1 hz
    have hnn : 0 ≤ S.inf' hS fun w ↦ dist z.1 w :=
      Finset.le_inf' hS _ fun _ _ ↦ dist_nonneg
    exact (sq_eq_sq₀ dist_nonneg hnn).1 hsq
  have hae_nobis : ∀ᵐ z ∂π, ∀ k' : Fin K, k' ≠ k → dist z.1 (x k) ≠ dist z.1 (x k') := by
    rw [ae_all_iff]
    intro k'
    by_cases hkk' : k' = k
    · exact ae_of_all _ fun _ h ↦ absurd hkk' h
    · refine ae_iff.2 ?_
      have hbis0 : μ i {y | dist y (x k) = dist y (x k')} = 0 :=
        hμ i (volume_bisector_euclidean_eq_zero fun h ↦ hkk' (hx h.symm))
      have hmeas :
          MeasurableSet ({y : EuclideanSpace ℝ (Fin d) | dist y (x k) = dist y (x k')}) :=
        (isClosed_eq (continuous_id.dist continuous_const)
          (continuous_id.dist continuous_const)).measurableSet
      have hpre : {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          ¬(k' ≠ k → dist z.1 (x k) ≠ dist z.1 (x k'))} =
          Prod.fst ⁻¹' {y | dist y (x k) = dist y (x k')} := by
        ext z
        simp [hkk']
      rw [hpre, ← Measure.map_apply measurable_fst hmeas, hp_fst.map_eq, hbis0]
  have hae_iff : ∀ᵐ z ∂π, z.2 = x k ↔ z.1 ∈ voronoiCell x k := by
    filter_upwards [hae_supp, hae_eq_inf, hae_nobis] with z hzS hzinf hznobis
    refine ⟨fun hzk ↦ ?_, fun hzV ↦ ?_⟩
    · rw [mem_voronoiCell_iff]
      intro k'
      have hle : dist z.1 (x k) ≤ dist z.1 (x k') := by
        rw [← hzk, hzinf]
        exact Finset.inf'_le (fun w ↦ dist z.1 w) (Finset.mem_image_of_mem x (Finset.mem_univ k'))
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact (sq_le_sq₀ dist_nonneg dist_nonneg).2 hle
    · rcases Finset.mem_image.1 hzS with ⟨k', _, hzk'⟩
      have hle1 : dist z.1 (x k) ≤ dist z.1 (x k') := by
        rw [dist_eq_norm, dist_eq_norm]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (mem_voronoiCell_iff.1 hzV k')
      have hle2 : dist z.1 (x k') ≤ dist z.1 (x k) := by
        rw [hzk', hzinf]
        exact Finset.inf'_le (fun w ↦ dist z.1 w) (Finset.mem_image_of_mem x (Finset.mem_univ k))
      have hkk' : k' = k := by
        by_contra hne
        exact hznobis k' hne (le_antisymm hle1 hle2)
      rw [← hzk', hkk']
  have hset_ae :
      ({z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | z.2 = x k}) =ᵐ[π]
        {z | z.1 ∈ voronoiCell x k} :=
    ae_iff.2 <| by
      refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.1 hae_iff)
      simp only [mem_ofPred_eq] at hz ⊢
      tauto
  have hmeas_eq :
      π {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | z.2 = x k} =
        π {z | z.1 ∈ voronoiCell x k} :=
    measure_congr hset_ae
  have hlhs :
      π {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | z.2 = x k} =
        ENNReal.ofReal ((a i).weights k) := by
    have hpre : {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | z.2 = x k} =
        Prod.snd ⁻¹' {x k} := rfl
    rw [hpre, ← Measure.map_apply measurable_snd (measurableSet_singleton (x k)), hp_snd.map_eq]
    dsimp only [ν]
    rw [discreteSimplexMeasure_def, finset_sum_measure_apply,
      Finset.sum_eq_single k (fun k' _ hne ↦ by
        rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
          indicator_of_notMem (by simp [hx.ne hne]), smul_eq_mul, mul_zero])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp
  have hrhs :
      π {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | z.1 ∈ voronoiCell x k} =
        μ i (voronoiCell x k) := by
    have hpre : {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | z.1 ∈ voronoiCell x k} =
        Prod.fst ⁻¹' voronoiCell x k := rfl
    have hmeasV : MeasurableSet (voronoiCell x k) := by
      rw [voronoiCell_eq_voronoiCellIn]
      exact measurableSet_voronoiCellIn MeasurableSet.univ _ _
    rw [hpre, ← Measure.map_apply measurable_fst hmeasV, hp_fst.map_eq]
  rw [hlhs, hrhs] at hmeas_eq
  have hto := congrArg ENNReal.toReal hmeas_eq
  rwa [ENNReal.toReal_ofReal ((a i).weights_nonneg k)] at hto

end GlobalEquivalenceAndOptimality

section NonVacuityWitness

private def halfBallMeasure (c : EuclideanSpace ℝ (Fin 2)) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume (Metric.ball c (1 / 2 : ℝ)))⁻¹ • volume.restrict (Metric.ball c (1 / 2 : ℝ))

private lemma isProbabilityMeasure_halfBallMeasure (c : EuclideanSpace ℝ (Fin 2)) :
    IsProbabilityMeasure (halfBallMeasure c) := by
  refine ⟨?_⟩
  have hpos : volume (Metric.ball c (1 / 2 : ℝ)) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 (by norm_num))).ne'
  have htop : volume (Metric.ball c (1 / 2 : ℝ)) ≠ ∞ := measure_ball_lt_top.ne
  simp only [halfBallMeasure, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hpos htop

private lemma halfBallMeasure_absolutelyContinuous (c : EuclideanSpace ℝ (Fin 2)) :
    halfBallMeasure c ≪ volume := by
  intro s hs
  simp only [halfBallMeasure, smul_apply, smul_eq_mul]
  have hres0 : (volume.restrict (Metric.ball c (1 / 2 : ℝ))) s = 0 :=
    le_antisymm ((Measure.restrict_apply_le (Metric.ball c (1 / 2 : ℝ)) s).trans (le_of_eq hs))
      zero_le
  rw [hres0, mul_zero]

private lemma halfBallMeasure_compl_ball_eq_zero (c : EuclideanSpace ℝ (Fin 2)) :
    halfBallMeasure c (Metric.ball c (1 / 2 : ℝ))ᶜ = 0 := by
  simp [halfBallMeasure, Measure.restrict_apply Metric.isOpen_ball.measurableSet.compl]

private lemma hasFiniteMoment_halfBallMeasure (c : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.HasFiniteMoment 2 (halfBallMeasure c) := by
  have hprob := isProbabilityMeasure_halfBallMeasure c
  exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded c Metric.isBounded_ball
    (mem_ae_iff.2 (halfBallMeasure_compl_ball_eq_zero c))

private lemma integral_sq_halfBallMeasure_le (c : EuclideanSpace ℝ (Fin 2)) :
    ∫ y, dist y c ^ 2 ∂(halfBallMeasure c) ≤ 1 / 4 := by
  have hprob := isProbabilityMeasure_halfBallMeasure c
  have hmom := hasFiniteMoment_halfBallMeasure c
  have hint : Integrable (fun y ↦ dist y c ^ 2) (halfBallMeasure c) := by
    simpa only [Real.rpow_two] using
      integrable_dist_rpow_of_hasFiniteMoment hmom zero_le_two (by simp) c
  have hae : ∀ᵐ y ∂(halfBallMeasure c), dist y c ^ 2 ≤ 1 / 4 := by
    filter_upwards [mem_ae_iff.2 (halfBallMeasure_compl_ball_eq_zero c)] with y hy
    rw [Metric.mem_ball] at hy
    have h1 : dist y c ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      (sq_le_sq₀ dist_nonneg (by norm_num)).2 hy.le
    linarith
  calc
    ∫ y, dist y c ^ 2 ∂(halfBallMeasure c)
        ≤ ∫ _ : EuclideanSpace ℝ (Fin 2), (1 / 4 : ℝ) ∂(halfBallMeasure c) :=
          integral_mono_ae hint (integrable_const _) hae
    _ = 1 / 4 := by simp

private lemma map_add_halfBallMeasure_zero (c : EuclideanSpace ℝ (Fin 2)) :
    (halfBallMeasure 0).map (fun y ↦ y + c) = halfBallMeasure c := by
  have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin 2) ↦ y + c) volume volume :=
    measurePreserving_add_right volume c
  have hvol :
      volume (Metric.ball c (1 / 2 : ℝ)) =
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2 : ℝ)) := by
    have hpre : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y + c) ⁻¹' Metric.ball c (1 / 2 : ℝ) =
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2 : ℝ) := by
      ext y; simp [Metric.mem_ball, dist_eq_norm]
    rw [← hpre, hmp.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet]
  have hmeas_add : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ y + c) :=
    measurable_add_const c
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hmeas_add hs]
  simp only [halfBallMeasure, smul_apply, smul_eq_mul,
    Measure.restrict_apply (hmeas_add hs), Measure.restrict_apply hs, hvol]
  congr 1
  have hpre : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y + c) ⁻¹' s ∩
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2 : ℝ) =
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ y + c) ⁻¹' (s ∩ Metric.ball c (1 / 2 : ℝ)) := by
    ext y; simp [Metric.mem_ball, dist_eq_norm]
  rw [hpre, hmp.measure_preimage (hs.inter Metric.isOpen_ball.measurableSet).nullMeasurableSet]

private lemma integral_sq_halfBallMeasure_eq_zero_center (c : EuclideanSpace ℝ (Fin 2)) :
    ∫ y, dist y c ^ 2 ∂(halfBallMeasure c) =
      ∫ y, dist y (0 : EuclideanSpace ℝ (Fin 2)) ^ 2 ∂(halfBallMeasure 0) := by
  have hmeas_add : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ y + c) :=
    measurable_add_const c
  have hmap :
      ∫ y, dist y c ^ 2 ∂((halfBallMeasure 0).map (fun y ↦ y + c)) =
        ∫ y, dist (y + c) c ^ 2 ∂(halfBallMeasure 0) :=
    integral_map hmeas_add.aemeasurable
      ((continuous_id.dist continuous_const).pow 2).aestronglyMeasurable
  rw [← map_add_halfBallMeasure_zero c, hmap]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp [dist_eq_norm]

private lemma integral_sq_halfBallMeasure_ge_center (c z : EuclideanSpace ℝ (Fin 2)) :
    ∫ y, dist y c ^ 2 ∂(halfBallMeasure c) ≤ ∫ y, dist y z ^ 2 ∂(halfBallMeasure c) := by
  have h0_ge : ∀ w : EuclideanSpace ℝ (Fin 2),
      ∫ y, dist y (0 : EuclideanSpace ℝ (Fin 2)) ^ 2 ∂(halfBallMeasure 0) ≤
        ∫ y, dist y w ^ 2 ∂(halfBallMeasure 0) := by
    intro w
    have hprob0 := isProbabilityMeasure_halfBallMeasure 0
    have hmom0 := hasFiniteMoment_halfBallMeasure 0
    have hneg_map : (halfBallMeasure 0).map (Neg.neg : EuclideanSpace ℝ (Fin 2) → _) =
        halfBallMeasure 0 := by
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.map_apply measurable_neg hs]
      simp only [halfBallMeasure, smul_apply, smul_eq_mul,
        Measure.restrict_apply (measurable_neg hs), Measure.restrict_apply hs]
      congr 1
      have hpre : (Neg.neg : EuclideanSpace ℝ (Fin 2) → _) ⁻¹' s ∩
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2 : ℝ) =
          (-1 : ℝ) • (s ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2 : ℝ)) := by
        ext y; simp [Metric.mem_ball, dist_eq_norm]
      rw [hpre, Measure.addHaar_smul]
      simp
    have hint_id :
        Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪y, w⟫_ℝ) (halfBallMeasure 0) := by
      have hid : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ y) (halfBallMeasure 0) :=
        hmom0.memLp_id.integrable one_le_two
      simpa [innerSL_apply_apply, real_inner_comm] using (innerSL ℝ w).integrable_comp hid
    have hinner0 : ∫ y, ⟪y, w⟫_ℝ ∂(halfBallMeasure 0) = 0 := by
      have h1 : ∫ y, ⟪y, w⟫_ℝ ∂(halfBallMeasure 0) =
          ∫ y, ⟪-y, w⟫_ℝ ∂(halfBallMeasure 0) := by
        conv_lhs => rw [← hneg_map]
        rw [integral_map measurable_neg.aemeasurable
          (continuous_id.inner continuous_const).aestronglyMeasurable]
      simp only [inner_neg_left, integral_neg] at h1
      linarith
    have hint0 : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) (halfBallMeasure 0) := by
      simpa only [dist_zero_right, Real.rpow_two] using
        integrable_dist_rpow_of_hasFiniteMoment hmom0 zero_le_two (by simp) 0
    have hint_inner2 : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * ⟪y, w⟫_ℝ)
        (halfBallMeasure 0) := hint_id.const_mul 2
    have hint_sub : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 - 2 * ⟪y, w⟫_ℝ)
        (halfBallMeasure 0) := hint0.sub hint_inner2
    have hexpand : ∀ y : EuclideanSpace ℝ (Fin 2),
        dist y w ^ 2 = (‖y‖ ^ 2 - 2 * ⟪y, w⟫_ℝ) + ‖w‖ ^ 2 := fun y ↦ by
      rw [dist_eq_norm, norm_sub_sq_real]
    simp_rw [hexpand]
    rw [integral_add hint_sub (integrable_const _),
      integral_sub hint0 hint_inner2, integral_const_mul, hinner0, mul_zero, sub_zero]
    simp only [dist_zero_right, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, one_mul]
    linarith [sq_nonneg ‖w‖]
  have hmeas_add : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ y + c) :=
    measurable_add_const c
  have hmap :
      ∫ y, dist y z ^ 2 ∂((halfBallMeasure 0).map (fun y ↦ y + c)) =
        ∫ y, dist (y + c) z ^ 2 ∂(halfBallMeasure 0) :=
    integral_map hmeas_add.aemeasurable
      ((continuous_id.dist continuous_const).pow 2).aestronglyMeasurable
  rw [integral_sq_halfBallMeasure_eq_zero_center, ← map_add_halfBallMeasure_zero c, hmap]
  refine (h0_ge (z - c)).trans_eq (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  simp [dist_eq_norm, sub_sub_eq_add_sub, add_sub_right_comm]

/-- Non-degenerate intended-domain witness in $\mathbb{R}^2$ ($d = 2, N = 2, K = 2$) with two
distinct Lebesgue-absolutely-continuous probability measures of finite second moment and an
explicit global minimizer $(a, x)$ of `varyingWeightBarycenterObj`. -/
theorem prop1_nonvacuity_witness :
    ∃ (μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 2)))
      (a : Fin 2 → StdSimplex ℝ (Fin 2))
      (x : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ i, IsProbabilityMeasure (μ i)) ∧
      (∀ i, μ i ≪ volume) ∧
      (∀ i, TauCeti.HasFiniteMoment 2 (μ i)) ∧
      μ 0 ≠ μ 1 ∧
      Function.Injective x ∧
      (∀ (a' : Fin 2 → StdSimplex ℝ (Fin 2))
        (x' : Fin 2 → EuclideanSpace ℝ (Fin 2)),
        varyingWeightBarycenterObj μ a x ≤ varyingWeightBarycenterObj μ a' x') ∧
      (∀ i k, (a i).weights k = (μ i (voronoiCell x k)).toReal) := by
  let c₀ : EuclideanSpace ℝ (Fin 2) := 0
  let c₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 7
  have hprob0 : IsProbabilityMeasure (halfBallMeasure c₀) :=
    isProbabilityMeasure_halfBallMeasure c₀
  have hprob1 : IsProbabilityMeasure (halfBallMeasure c₁) :=
    isProbabilityMeasure_halfBallMeasure c₁
  let μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ if i = 0 then halfBallMeasure c₀ else halfBallMeasure c₁
  have hprob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ by
    fin_cases i <;> simp [μ, hprob0, hprob1]
  have hμ : ∀ i, μ i ≪ volume := fun i ↦ by
    fin_cases i <;> simp [μ, halfBallMeasure_absolutelyContinuous]
  have hmom : ∀ i, TauCeti.HasFiniteMoment 2 (μ i) := fun i ↦ by
    fin_cases i <;> simp [μ, hasFiniteMoment_halfBallMeasure]
  have hdist01 : dist c₀ c₁ = 7 := by
    simp [c₀, c₁, dist_eq_norm, PiLp.norm_single]
  have hne : μ 0 ≠ μ 1 := by
    intro heq
    have h0 : μ 0 (Metric.ball c₀ (1 / 2 : ℝ)) = 1 := by
      simp only [μ, ↓reduceIte]
      exact (prob_compl_eq_zero_iff Metric.isOpen_ball.measurableSet).1
        (halfBallMeasure_compl_ball_eq_zero c₀)
    have hdisj : Disjoint (Metric.ball c₀ (1 / 2 : ℝ)) (Metric.ball c₁ (1 / 2 : ℝ)) := by
      refine Set.disjoint_left.2 fun y hy0 hy1 ↦ ?_
      rw [Metric.mem_ball] at hy0 hy1
      have htri : dist c₀ c₁ ≤ dist c₀ y + dist y c₁ := dist_triangle c₀ y c₁
      rw [dist_comm c₀ y] at htri
      linarith
    have h1 : μ 1 (Metric.ball c₀ (1 / 2 : ℝ)) = 0 := by
      simp only [μ, one_ne_zero, ↓reduceIte]
      exact measure_mono_null (fun _ hy ↦ Set.disjoint_left.1 hdisj hy)
        (halfBallMeasure_compl_ball_eq_zero c₁)
    rw [heq, h1] at h0
    exact zero_ne_one h0
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then c₀ else c₁
  have hx : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have hc : c₀ = c₁ := hij
      exact absurd (congrArg (dist c₀) hc) (by simp [hdist01])
    · have hc : c₁ = c₀ := hij
      exact absurd (congrArg (dist c₀) hc.symm) (by simp [hdist01])
    · rfl
  let a : Fin 2 → StdSimplex ℝ (Fin 2) :=
    fun i ↦ voronoiQuantizationWeights (μ i) x (by omega) (hμ i) hx
  have hx0 : x 0 = c₀ := by simp [x]
  have hx1 : x 1 = c₁ := by
    change (if (1 : Fin 2) = 0 then c₀ else c₁) = c₁
    simp
  have hball0_sub : Metric.ball c₀ (1 / 2 : ℝ) ⊆ voronoiCell x 0 := by
    intro y hy
    rw [Metric.mem_ball] at hy
    rw [mem_voronoiCell_iff]
    intro k'
    fin_cases k'
    · exact le_rfl
    · change ‖y - x 0‖ ^ 2 ≤ ‖y - x 1‖ ^ 2
      rw [hx0, hx1, ← dist_eq_norm, ← dist_eq_norm]
      have htri : dist c₀ c₁ ≤ dist c₀ y + dist y c₁ := dist_triangle c₀ y c₁
      rw [dist_comm c₀ y] at htri
      exact (sq_le_sq₀ dist_nonneg dist_nonneg).2 (by linarith)
  have hball1_sub : Metric.ball c₁ (1 / 2 : ℝ) ⊆ voronoiCell x 1 := by
    intro y hy
    rw [Metric.mem_ball] at hy
    rw [mem_voronoiCell_iff]
    intro k'
    fin_cases k'
    · change ‖y - x 1‖ ^ 2 ≤ ‖y - x 0‖ ^ 2
      rw [hx0, hx1, ← dist_eq_norm, ← dist_eq_norm]
      have htri : dist c₀ c₁ ≤ dist c₀ y + dist y c₁ := dist_triangle c₀ y c₁
      rw [dist_comm c₀ y] at htri
      exact (sq_le_sq₀ dist_nonneg dist_nonneg).2 (by linarith)
    · exact le_rfl
  have hm00 : μ 0 (voronoiCell x 0) = 1 :=
    le_antisymm prob_le_one <| by
      have hb : μ 0 (Metric.ball c₀ (1 / 2 : ℝ)) = 1 := by
        simp only [μ, ↓reduceIte]
        exact (prob_compl_eq_zero_iff Metric.isOpen_ball.measurableSet).1
          (halfBallMeasure_compl_ball_eq_zero c₀)
      exact hb.symm.trans_le (measure_mono hball0_sub)
  have hm01 : μ 0 (voronoiCell x 1) = 0 := by
    have hsum := sum_voronoiCell_measure_eq_one (by omega : 1 ≤ 2) (hμ 0) hx
    rw [Fin.sum_univ_two, hm00] at hsum
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 (hsum.trans (add_zero 1).symm)
  have hm11 : μ 1 (voronoiCell x 1) = 1 :=
    le_antisymm prob_le_one <| by
      have hb : μ 1 (Metric.ball c₁ (1 / 2 : ℝ)) = 1 := by
        simp only [μ, one_ne_zero, ↓reduceIte]
        exact (prob_compl_eq_zero_iff Metric.isOpen_ball.measurableSet).1
          (halfBallMeasure_compl_ball_eq_zero c₁)
      exact hb.symm.trans_le (measure_mono hball1_sub)
  have hm10 : μ 1 (voronoiCell x 0) = 0 := by
    have hsum := sum_voronoiCell_measure_eq_one (by omega : 1 ≤ 2) (hμ 1) hx
    rw [Fin.sum_univ_two, hm11, add_comm] at hsum
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 (hsum.trans (add_zero 1).symm)
  have hopt_val : varyingWeightBarycenterObj μ a x =
      (2 : ℝ)⁻¹ * (∫ y, dist y c₀ ^ 2 ∂(halfBallMeasure c₀) +
        ∫ y, dist y c₁ ^ 2 ∂(halfBallMeasure c₁)) := by
    rw [(prop1_inner_min_eq (by omega) (by omega) hμ hmom hx).2.1,
      ← wasserstein2Sq_voronoiQuantizedMeasure_eq_kMeans hμ hx,
      wasserstein2Sq_comm, wasserstein2Sq_def]
    let S : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image x
    have hS : S.Nonempty := Finset.univ_nonempty.image x
    have hmean_prob : IsProbabilityMeasure (meanMeasure μ) :=
      isProbabilityMeasure_meanMeasure (by omega) μ
    have hmean_mom : TauCeti.HasFiniteMoment 2 (meanMeasure μ) :=
      hasFiniteMoment_meanMeasure (by omega) hmom
    have hbis : ∀ z ∈ S, ∀ w ∈ S, w ≠ z → meanMeasure μ {y ∈ Set.univ | dist y z = dist y w} = 0 :=
      fun z _ w _ hwz ↦ meanMeasure_absolutelyContinuous hμ
        (measure_mono_null (fun _ hz ↦ hz.2) (volume_bisector_euclidean_eq_zero hwz.symm))
    rw [show (TauCeti.wassersteinEDist 2 (meanMeasure μ)
          (voronoiQuantizedMeasure Set.univ S (meanMeasure μ))).toReal ^ 2 =
        (TauCeti.wassersteinEDist (ENNReal.ofReal 2) (meanMeasure μ)
          (voronoiQuantizedMeasure Set.univ S (meanMeasure μ))).toReal ^ (2 : ℝ) by norm_num,
      wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_sum_voronoiCellIn
        (by norm_num : (1 : ℝ) ≤ 2) MeasurableSet.univ hS
        (by simpa using hmean_mom) (by simp) hbis,
      Finset.sum_image hx.injOn, Fin.sum_univ_two]
    dsimp only [S]
    simp_rw [← voronoiCell_eq_voronoiCellIn]
    simp only [Real.rpow_two, meanMeasure_def, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_inv, Nat.cast_two, ENNReal.toReal_ofNat, smul_eq_mul, Fin.sum_univ_two]
    have hμ0 : μ 0 = halfBallMeasure c₀ := rfl
    have hμ1 : μ 1 = halfBallMeasure c₁ := by
      dsimp only [μ]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
    rw [hμ0, hμ1, hx0, hx1]
    have hadd : ∀ (k : Fin 2) (z : EuclideanSpace ℝ (Fin 2)),
        ∫ y in voronoiCell x k, dist y z ^ 2 ∂(halfBallMeasure c₀ + halfBallMeasure c₁) =
          ∫ y in voronoiCell x k, dist y z ^ 2 ∂(halfBallMeasure c₀) +
            ∫ y in voronoiCell x k, dist y z ^ 2 ∂(halfBallMeasure c₁) := by
      intro k z
      rw [Measure.restrict_add]
      refine integral_add_measure ?_ ?_
      · have hint_rpow :=
          integrable_dist_rpow_of_hasFiniteMoment (hasFiniteMoment_halfBallMeasure c₀) zero_le_two
            (by simp) z
        simp only [Real.rpow_two] at hint_rpow
        exact hint_rpow.integrableOn
      · have hint_rpow :=
          integrable_dist_rpow_of_hasFiniteMoment (hasFiniteMoment_halfBallMeasure c₁) zero_le_two
            (by simp) z
        simp only [Real.rpow_two] at hint_rpow
        exact hint_rpow.integrableOn
    rw [hadd 0 c₀, hadd 1 c₁]
    have h0_zero : ∫ y in voronoiCell x 1, dist y c₁ ^ 2 ∂(halfBallMeasure c₀) = 0 :=
      setIntegral_measure_zero _ (hμ0 ▸ hm01)
    have h1_zero : ∫ y in voronoiCell x 0, dist y c₀ ^ 2 ∂(halfBallMeasure c₁) = 0 :=
      setIntegral_measure_zero _ (hμ1 ▸ hm10)
    have hmeasV : ∀ k : Fin 2, MeasurableSet (voronoiCell x k) := fun k ↦ by
      rw [voronoiCell_eq_voronoiCellIn]
      exact measurableSet_voronoiCellIn MeasurableSet.univ _ _
    have h0_full : ∫ y in voronoiCell x 0, dist y c₀ ^ 2 ∂(halfBallMeasure c₀) =
        ∫ y, dist y c₀ ^ 2 ∂(halfBallMeasure c₀) := by
      have hae0 : ∀ᵐ y ∂(halfBallMeasure c₀), y ∈ voronoiCell x 0 :=
        mem_ae_iff.2 ((prob_compl_eq_zero_iff (hmeasV 0)).2 (hμ0 ▸ hm00))
      exact setIntegral_eq_integral_of_ae_compl_eq_zero
        (hae0.mono fun _ hy hnot ↦ absurd hy hnot)
    have h1_full : ∫ y in voronoiCell x 1, dist y c₁ ^ 2 ∂(halfBallMeasure c₁) =
        ∫ y, dist y c₁ ^ 2 ∂(halfBallMeasure c₁) := by
      have hae1 : ∀ᵐ y ∂(halfBallMeasure c₁), y ∈ voronoiCell x 1 :=
        mem_ae_iff.2 ((prob_compl_eq_zero_iff (hmeasV 1)).2 (hμ1 ▸ hm11))
      exact setIntegral_eq_integral_of_ae_compl_eq_zero
        (hae1.mono fun _ hy hnot ↦ absurd hy hnot)
    rw [h0_zero, h1_zero, h0_full, h1_full]
    ring
  refine ⟨μ, a, x, hprob, hμ, hmom, hne, hx, fun a' x' ↦ ?_, fun i k ↦ ?_⟩
  · let S' : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image x'
    have hS' : S'.Nonempty := Finset.univ_nonempty.image x'
    have hmean_prob : IsProbabilityMeasure (meanMeasure μ) :=
      isProbabilityMeasure_meanMeasure (by omega) μ
    have hmean_mom : TauCeti.HasFiniteMoment 2 (meanMeasure μ) :=
      hasFiniteMoment_meanMeasure (by omega) hmom
    have hint0 :
        Integrable (fun y ↦ (S'.inf' hS' fun z ↦ dist y z) ^ 2) (halfBallMeasure c₀) :=
      integrable_finset_inf'_dist_sq hS' (hasFiniteMoment_halfBallMeasure c₀)
    have hint1 :
        Integrable (fun y ↦ (S'.inf' hS' fun z ↦ dist y z) ^ 2) (halfBallMeasure c₁) :=
      integrable_finset_inf'_dist_sq hS' (hasFiniteMoment_halfBallMeasure c₁)
    have hlow : (2 : ℝ)⁻¹ * (∫ y, (S'.inf' hS' fun z ↦ dist y z) ^ 2 ∂(halfBallMeasure c₀) +
        ∫ y, (S'.inf' hS' fun z ↦ dist y z) ^ 2 ∂(halfBallMeasure c₁)) ≤
        varyingWeightBarycenterObj μ a' x' := by
      refine le_trans ?_ (prop1_inner_min_le (by omega) (by omega) hmom a' x')
      rw [wasserstein2Sq_comm, wasserstein2Sq_def,
        show (TauCeti.wassersteinEDist 2 (meanMeasure μ)
            (voronoiQuantizedMeasure Set.univ S' (meanMeasure μ))).toReal ^ 2 =
          (TauCeti.wassersteinEDist (ENNReal.ofReal 2) (meanMeasure μ)
            (voronoiQuantizedMeasure Set.univ S' (meanMeasure μ))).toReal ^ (2 : ℝ) by norm_num,
        wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_setIntegral_inf'
          (by norm_num : (1 : ℝ) ≤ 2) MeasurableSet.univ hS'
          (by simpa using hmean_mom) (by simp),
        Measure.restrict_univ, meanMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
        Nat.cast_two, ENNReal.toReal_ofNat, smul_eq_mul, Fin.sum_univ_two]
      have hμ0 : μ 0 = halfBallMeasure c₀ := rfl
      have hμ1 : μ 1 = halfBallMeasure c₁ := by
        dsimp only [μ]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
      simp only [Real.rpow_two, hμ0, hμ1]
      rw [integral_add_measure hint0 hint1]
    rw [hopt_val]
    refine le_trans ?_ hlow
    have hI0_le := integral_sq_halfBallMeasure_le c₀
    have hI1_le := integral_sq_halfBallMeasure_le c₁
    by_cases hfar0 : ∀ z ∈ S', 2 ≤ dist z c₀
    · have hge1 : 1 ≤ ∫ y, (S'.inf' hS' fun z ↦ dist y z) ^ 2 ∂(halfBallMeasure c₀) := by
        have hae :
            ∀ᵐ y ∂(halfBallMeasure c₀), (1 : ℝ) ≤ (S'.inf' hS' fun z ↦ dist y z) ^ 2 := by
          filter_upwards [mem_ae_iff.2 (halfBallMeasure_compl_ball_eq_zero c₀)] with y hy
          rw [Metric.mem_ball] at hy
          have h1 : 1 ≤ S'.inf' hS' fun z ↦ dist y z := by
            refine Finset.le_inf' hS' _ fun z hz ↦ ?_
            have := hfar0 z hz
            have htri : dist z c₀ ≤ dist z y + dist y c₀ := dist_triangle z y c₀
            rw [dist_comm z y] at htri
            linarith
          have h2 : (1 : ℝ) ^ 2 ≤ (S'.inf' hS' fun z ↦ dist y z) ^ 2 :=
            (sq_le_sq₀ zero_le_one (zero_le_one.trans h1)).2 h1
          linarith
        calc
          (1 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin 2), (1 : ℝ) ∂(halfBallMeasure c₀) := by simp
          _ ≤ ∫ y, (S'.inf' hS' fun z ↦ dist y z) ^ 2 ∂(halfBallMeasure c₀) :=
              integral_mono_ae (integrable_const _) hint0 hae
      have hnonneg : 0 ≤ ∫ y, (S'.inf' hS' fun z ↦ dist y z) ^ 2 ∂(halfBallMeasure c₁) :=
        integral_nonneg fun _ ↦ sq_nonneg _
      exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    · by_cases hfar1 : ∀ z ∈ S', 2 ≤ dist z c₁
      · have hge1 : 1 ≤ ∫ y, (S'.inf' hS' fun z ↦ dist y z) ^ 2 ∂(halfBallMeasure c₁) := by
          have hae :
              ∀ᵐ y ∂(halfBallMeasure c₁), (1 : ℝ) ≤ (S'.inf' hS' fun z ↦ dist y z) ^ 2 := by
            filter_upwards [mem_ae_iff.2 (halfBallMeasure_compl_ball_eq_zero c₁)] with y hy
            rw [Metric.mem_ball] at hy
            have h1 : 1 ≤ S'.inf' hS' fun z ↦ dist y z := by
              refine Finset.le_inf' hS' _ fun z hz ↦ ?_
              have := hfar1 z hz
              have htri : dist z c₁ ≤ dist z y + dist y c₁ := dist_triangle z y c₁
              rw [dist_comm z y] at htri
              linarith
            have h2 : (1 : ℝ) ^ 2 ≤ (S'.inf' hS' fun z ↦ dist y z) ^ 2 :=
              (sq_le_sq₀ zero_le_one (zero_le_one.trans h1)).2 h1
            linarith
          calc
            (1 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin 2), (1 : ℝ) ∂(halfBallMeasure c₁) := by simp
            _ ≤ ∫ y, (S'.inf' hS' fun z ↦ dist y z) ^ 2 ∂(halfBallMeasure c₁) :=
                integral_mono_ae (integrable_const _) hint1 hae
        have hnonneg : 0 ≤ ∫ y, (S'.inf' hS' fun z ↦ dist y z) ^ 2 ∂(halfBallMeasure c₀) :=
          integral_nonneg fun _ ↦ sq_nonneg _
        exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      · push Not at hfar0 hfar1
        obtain ⟨z₀, hz₀, hz₀_lt⟩ := hfar0
        obtain ⟨z₁, hz₁, hz₁_lt⟩ := hfar1
        have hz01 : z₀ ≠ z₁ := by
          intro heq
          rw [heq] at hz₀_lt
          have htri : dist c₀ c₁ ≤ dist c₀ z₁ + dist z₁ c₁ := dist_triangle c₀ z₁ c₁
          rw [dist_comm c₀ z₁] at htri
          linarith
        have hS'_eq : S' = {z₀, z₁} := by
          symm
          refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz_eq | hz_eq <;> rw [hz_eq]
            · exact hz₀
            · exact hz₁
          · rw [Finset.card_pair hz01]
            exact Finset.card_image_le.trans (by simp)
        have hbound0 : ∫ y, dist y c₀ ^ 2 ∂(halfBallMeasure c₀) ≤
            ∫ y, (S'.inf' hS' fun z ↦ dist y z) ^ 2 ∂(halfBallMeasure c₀) := by
          refine (integral_sq_halfBallMeasure_ge_center c₀ z₀).trans_eq ?_
          refine integral_congr_ae ?_
          filter_upwards [mem_ae_iff.2 (halfBallMeasure_compl_ball_eq_zero c₀)] with y hy
          rw [Metric.mem_ball] at hy
          have hinf_eq : S'.inf' hS' (fun z ↦ dist y z) = dist y z₀ := by
            refine le_antisymm (Finset.inf'_le (fun z ↦ dist y z) hz₀)
              (Finset.le_inf' hS' _ fun z hz ↦ ?_)
            rw [hS'_eq] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz_eq | hz_eq <;> rw [hz_eq]
            have h1 : dist y z₀ ≤ dist y c₀ + dist c₀ z₀ := dist_triangle y c₀ z₀
            rw [dist_comm c₀ z₀] at h1
            have h2 : dist c₀ c₁ ≤ dist c₀ y + dist y z₁ + dist z₁ c₁ :=
              (dist_triangle c₀ z₁ c₁).trans (add_le_add_left (dist_triangle c₀ y z₁) _)
            rw [dist_comm c₀ y] at h2
            linarith
          rw [hinf_eq]
        have hbound1 : ∫ y, dist y c₁ ^ 2 ∂(halfBallMeasure c₁) ≤
            ∫ y, (S'.inf' hS' fun z ↦ dist y z) ^ 2 ∂(halfBallMeasure c₁) := by
          refine (integral_sq_halfBallMeasure_ge_center c₁ z₁).trans_eq ?_
          refine integral_congr_ae ?_
          filter_upwards [mem_ae_iff.2 (halfBallMeasure_compl_ball_eq_zero c₁)] with y hy
          rw [Metric.mem_ball] at hy
          have hinf_eq : S'.inf' hS' (fun z ↦ dist y z) = dist y z₁ := by
            refine le_antisymm (Finset.inf'_le (fun z ↦ dist y z) hz₁)
              (Finset.le_inf' hS' _ fun z hz ↦ ?_)
            rw [hS'_eq] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz_eq | hz_eq <;> rw [hz_eq]
            have h1 : dist y z₁ ≤ dist y c₁ + dist c₁ z₁ := dist_triangle y c₁ z₁
            rw [dist_comm c₁ z₁] at h1
            have h2 : dist c₀ c₁ ≤ dist c₀ z₀ + dist z₀ y + dist y c₁ :=
              (dist_triangle c₀ y c₁).trans (add_le_add_left (dist_triangle c₀ z₀ y) _)
            rw [dist_comm c₀ z₀, dist_comm z₀ y] at h2
            linarith
          rw [hinf_eq]
        exact mul_le_mul_of_nonneg_left (add_le_add hbound0 hbound1) (by norm_num)
  · exact voronoiQuantizationWeights_apply (μ i) x (by omega) (hμ i) hx k

end NonVacuityWitness

end Papers.arxiv_2407_17329
