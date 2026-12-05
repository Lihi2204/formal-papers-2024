module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David J. Aldous and Shi Feng,
"Markov chains and mappings of distributions on compact spaces", arXiv:2404.01348 (v1),
https://arxiv.org/abs/2404.01348v1. Original paper copyright (c) 2024 David J. Aldous and Shi Feng,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Measure.Support
public import PaperLib.Probability.Coupling.PseudoMinorization
public import Papers.arxiv_2404_01348.Kernel

/-!
# Existence, Uniqueness, and Properties of the Stationary Distribution $\pi_{j,k}(\theta)$

This module formalizes Section 2 (Theorem `\ref{T:1}`) of David J. Aldous and Shi Feng, *Markov
chains and mappings of distributions on compact spaces* (`arXiv:2404.01348v1`).

## Main declarations

- `Papers.arxiv_2404_01348.sum_measure_pow_ge_inv`: Equation `\eqref{kk}`
  ($\sum_i \theta(B_i)^k \ge k^{-(k-1)}$ for any measurable partition $(B_i)$).
- `Papers.arxiv_2404_01348.commonFutureDist`: normalized coupling target measure on $S$.
- `Papers.arxiv_2404_01348.nearestOrderKernel_isPseudoMinorized_sq`: two-step pairwise
  pseudo-minorization of `(nearestOrderKernel θ j) ^ 2` with constant $k^{-(k-1)}$.
- `Papers.arxiv_2404_01348.existsUnique_invariant_nearestOrderKernel`: existence and uniqueness
  of the stationary distribution $\pi_{j,k}(\theta)$ for $k \ge 2$ and $1 \le j \le k$.
- `Papers.arxiv_2404_01348.nearestOrderStatDist`: the unique stationary distribution
  $\pi_{j,k}(\theta)$ as a map $\mathcal{P}(S) \to \mathcal{P}(S)$.
- `Papers.arxiv_2404_01348.tvDist_div_two_pow_comp_nearestOrderStatDist_le`: geometric
  convergence in total variation distance, Eq. `\eqref{VD}` ($D(2t) \le (1 - k^{-(k-1)})^t$).
- `Papers.arxiv_2404_01348.pow_le_nearestOrderStatDist`,
  `Papers.arxiv_2404_01348.nearestOrderStatDist_le_mul`: two-sided set bounds `\eqref{tkA}`
  ($\theta(A)^k \le \pi(A) \le k \theta(A)$) for measurable sets $A$, together with mutual
  absolute continuity (`nearestOrderStatDist_absolutelyContinuous`,
  `absolutelyContinuous_nearestOrderStatDist`) and equal support
  (`support_nearestOrderStatDist_eq`).

## Source correspondence

`main.tex` (Section 2):
- Lines 230–310 (, Eq. `\eqref{kk}`, Eq. `\eqref{VD}`, Eq. `\eqref{tkA}`).

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter TauCeti ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Function

namespace Papers.arxiv_2404_01348

section Stationarity

variable {S : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]

omit [MetricSpace S] [CompactSpace S] [BorelSpace S] in
/-- **Convexity lower bound (Equation `\eqref{kk}`, Section 2)**: for any measurable `k`-partition
`(B : Fin k → Set S)` of `S` and probability measure `θ` (`k ≥ 1`),
`∑ i, (θ.real (B i)) ^ k ≥ 1 / (k : ℝ) ^ (k - 1)`. -/
theorem sum_measure_pow_ge_inv (θ : Measure S) [IsProbabilityMeasure θ] {k : ℕ} (hk : 1 ≤ k)
    (B : Fin k → Set S) (hBm : ∀ i, MeasurableSet (B i)) (hBd : Pairwise (Disjoint on B))
    (hBu : (⋃ i, B i) = Set.univ) :
    (1 : ℝ) / (k : ℝ) ^ (k - 1) ≤ ∑ i : Fin k, (θ.real (B i)) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).Pairwise (Disjoint on B) :=
    fun i _ j _ hij ↦ hBd hij
  have hsum_one : ∑ i : Fin k, θ.real (B i) = 1 := by
    have h1 : θ (⋃ i ∈ (Finset.univ : Finset (Fin k)), B i) =
        ∑ i : Fin k, θ (B i) :=
      measure_biUnion_finset hdisj fun i _ ↦ hBm i
    have h2 : (⋃ i ∈ (Finset.univ : Finset (Fin k)), B i) = Set.univ := by
      simpa using hBu
    rw [h2, measure_univ] at h1
    have htr := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun i _ ↦ measure_ne_top θ (B i))] at htr
    simpa [Measure.real] using htr.symm
  have hjensen := Real.pow_arith_mean_le_arith_mean_pow (s := (Finset.univ : Finset (Fin k)))
    (w := fun _ ↦ (1 : ℝ) / k) (z := fun i ↦ θ.real (B i))
    (fun _ _ ↦ by positivity)
    (by simp [hk_pos.ne'])
    (fun _ _ ↦ measureReal_nonneg)
    k
  have hmean : (∑ i : Fin k, (1 : ℝ) / k * θ.real (B i)) = 1 / k := by
    rw [← Finset.mul_sum, hsum_one, mul_one]
  rw [hmean, ← Finset.mul_sum] at hjensen
  have hkpow : (1 / (k : ℝ)) ^ k = ((1 : ℝ) / k) * (1 / (k : ℝ) ^ (k - 1)) := by
    simp only [one_div, inv_pow, ← mul_inv, ← pow_succ']
    exact congrArg (fun n : ℕ ↦ ((k : ℝ) ^ n)⁻¹) (Nat.sub_add_cancel hk).symm
  rw [hkpow] at hjensen
  exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 1 / k)).mp hjensen

private noncomputable def partitionCell {k : ℕ} (j : Fin k)
    (y : Fin k → S) (i : Fin k) : Set S :=
  {s : S | nthNearestIdx j s y = i}

private lemma measurableSet_partitionCell {k : ℕ} (j : Fin k) (y : Fin k → S) (i : Fin k) :
    MeasurableSet (partitionCell j y i) := by
  let f : S × (Fin k → S) → Fin k := fun p ↦ nthNearestIdx j p.1 p.2
  have hf : Measurable f := measurable_nthNearestIdx j
  have hpre : partitionCell j y i = (fun s : S ↦ (s, y)) ⁻¹' (f ⁻¹' {i}) := rfl
  rw [hpre]
  exact (hf (measurableSet_singleton i)).preimage (measurable_id.prodMk measurable_const)

omit [CompactSpace S] [MeasurableSpace S] [BorelSpace S] in
private lemma pairwise_disjoint_partitionCell {k : ℕ} (j : Fin k) (y : Fin k → S) :
    Pairwise (Disjoint on partitionCell j y) := fun _ _ hne ↦
  Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)

omit [CompactSpace S] [MeasurableSpace S] [BorelSpace S] in
private lemma iUnion_partitionCell {k : ℕ} (j : Fin k) (y : Fin k → S) :
    (⋃ i, partitionCell j y i) = Set.univ := by
  ext s
  simp [partitionCell]

private lemma measurable_partitionCell_apply (θ : Measure S) [IsProbabilityMeasure θ] {k : ℕ}
    (j : Fin k) (i : Fin k) :
    Measurable (fun y : Fin k → S ↦ θ (partitionCell j y i)) := by
  have hm_set : MeasurableSet {q : (Fin k → S) × S | nthNearestIdx j q.2 q.1 = i} :=
    ((measurable_nthNearestIdx j).comp (measurable_snd.prodMk measurable_fst))
      (measurableSet_singleton i)
  simpa [partitionCell, Set.preimage] using measurable_measure_prodMk_left hm_set

private noncomputable def commonCellWeight (θ : Measure S) {k : ℕ} (j : Fin k)
    (y : Fin k → S) : ℝ≥0∞ :=
  ∑ i : Fin k, (θ (partitionCell j y i)) ^ k

private lemma commonCellWeight_ge (θ : Measure S) [IsProbabilityMeasure θ] {k : ℕ} (hk : 1 ≤ k)
    (j : Fin k) (y : Fin k → S) :
    ENNReal.ofReal ((1 : ℝ) / (k : ℝ) ^ (k - 1)) ≤ commonCellWeight θ j y := by
  have hreal := sum_measure_pow_ge_inv θ hk (partitionCell j y)
    (measurableSet_partitionCell j y) (pairwise_disjoint_partitionCell j y)
    (iUnion_partitionCell j y)
  have hof := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ pow_nonneg measureReal_nonneg k)] at hof
  refine hof.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [measureReal_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

private noncomputable def couplingCellKernel (θ : Measure S) {k : ℕ}
    (j : Fin k) (y : Fin k → S) : Measure S :=
  ∑ i : Fin k, (θ (partitionCell j y i)) ^ k • Measure.dirac (y i)

omit [CompactSpace S] [BorelSpace S] in
private lemma couplingCellKernel_apply (θ : Measure S) {k : ℕ}
    (j : Fin k) (y : Fin k → S) {B : Set S} (hB : MeasurableSet B) :
    couplingCellKernel θ j y B =
      ∑ i : Fin k, (θ (partitionCell j y i)) ^ k * B.indicator 1 (y i) := by
  simp [couplingCellKernel, Measure.dirac_apply' _ hB]

private lemma measurable_couplingCellKernel_apply (θ : Measure S) [IsProbabilityMeasure θ]
    {k : ℕ} (j : Fin k) {B : Set S} (hB : MeasurableSet B) :
    Measurable (fun y : Fin k → S ↦ couplingCellKernel θ j y B) := by
  simp_rw [couplingCellKernel_apply θ j _ hB]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  refine (measurable_partitionCell_apply θ j i |>.pow_const k).mul ?_
  exact (measurable_one.indicator hB).comp (measurable_pi_apply i)

omit [CompactSpace S] [BorelSpace S] in
private lemma couplingCellKernel_univ (θ : Measure S) {k : ℕ}
    (j : Fin k) (y : Fin k → S) :
    couplingCellKernel θ j y Set.univ = commonCellWeight θ j y := by
  rw [couplingCellKernel_apply θ j y .univ]
  simp [commonCellWeight]

/-- Unnormalized two-step coupling sub-probability measure on `S`. -/
noncomputable def commonFutureRaw (θ : Measure S) [IsProbabilityMeasure θ] {k : ℕ}
    (j : Fin k) : Measure S :=
  Measure.ofMeasurable (fun B _ ↦ ∫⁻ y, couplingCellKernel θ j y B ∂(Measure.pi fun _ : Fin k ↦ θ))
    (by simp)
    (fun f hf hdisj ↦ by
      have hm : ∀ i, Measurable (fun y : Fin k → S ↦ couplingCellKernel θ j y (f i)) :=
        fun i ↦ measurable_couplingCellKernel_apply θ j (hf i)
      have heq : (fun y : Fin k → S ↦ couplingCellKernel θ j y (⋃ i, f i)) =
          fun y ↦ ∑' i, couplingCellKernel θ j y (f i) := by
        ext y
        exact measure_iUnion hdisj hf
      simp_rw [heq]
      exact lintegral_tsum fun i ↦ (hm i).aemeasurable)

private lemma commonFutureRaw_apply (θ : Measure S) [IsProbabilityMeasure θ] {k : ℕ}
    (j : Fin k) {B : Set S} (hB : MeasurableSet B) :
    commonFutureRaw θ j B = ∫⁻ y, couplingCellKernel θ j y B ∂(Measure.pi fun _ : Fin k ↦ θ) :=
  Measure.ofMeasurable_apply B hB

/-- Normalized coupling target probability measure used in the two-step Doeblin minorization of
`nearestOrderKernel θ j`. -/
noncomputable def commonFutureDist (θ : Measure S) [IsProbabilityMeasure θ] {k : ℕ}
    (j : Fin k) : Measure S :=
  (commonFutureRaw θ j Set.univ)⁻¹ • commonFutureRaw θ j

/-- Definitional unfolding of `commonFutureDist`. -/
theorem commonFutureDist_def (θ : Measure S) [IsProbabilityMeasure θ] {k : ℕ} (j : Fin k) :
    commonFutureDist θ j = (commonFutureRaw θ j Set.univ)⁻¹ • commonFutureRaw θ j := by
  unfold commonFutureDist
  rfl

private lemma commonFutureRaw_univ_ge (θ : Measure S) [IsProbabilityMeasure θ] {k : ℕ}
    (hk : 1 ≤ k) (j : Fin k) :
    ENNReal.ofReal ((1 : ℝ) / (k : ℝ) ^ (k - 1)) ≤ commonFutureRaw θ j Set.univ := by
  rw [commonFutureRaw_apply θ j .univ]
  simp_rw [couplingCellKernel_univ]
  calc
    ENNReal.ofReal ((1 : ℝ) / (k : ℝ) ^ (k - 1))
      = ∫⁻ _y, ENNReal.ofReal ((1 : ℝ) / (k : ℝ) ^ (k - 1)) ∂(Measure.pi fun _ : Fin k ↦ θ) := by
          simp
    _ ≤ ∫⁻ y, commonCellWeight θ j y ∂(Measure.pi fun _ : Fin k ↦ θ) :=
          lintegral_mono fun y ↦ commonCellWeight_ge θ hk j y

private lemma commonFutureRaw_univ_le_one (θ : Measure S) [IsProbabilityMeasure θ] {k : ℕ}
    (j : Fin k) : commonFutureRaw θ j Set.univ ≤ 1 := by
  rw [commonFutureRaw_apply θ j .univ]
  simp_rw [couplingCellKernel_univ]
  have hle : ∀ y : Fin k → S, commonCellWeight θ j y ≤ 1 := by
    intro y
    rw [commonCellWeight]
    have hle1 : ∀ i : Fin k, (θ (partitionCell j y i)) ^ k ≤ θ (partitionCell j y i) := by
      intro i
      by_cases hk0 : k = 0
      · subst hk0
        exact Fin.elim0 i
      · exact pow_le_of_le_one zero_le prob_le_one hk0
    have hsum1 : ∑ i : Fin k, θ (partitionCell j y i) = 1 := by
      have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).Pairwise
          (Disjoint on partitionCell j y) :=
        fun _ _ _ _ hij ↦ pairwise_disjoint_partitionCell j y hij
      have hu := measure_biUnion_finset (μ := θ) hdisj
        (fun i _ ↦ measurableSet_partitionCell j y i)
      have hun : (⋃ i ∈ (Finset.univ : Finset (Fin k)), partitionCell j y i) = Set.univ := by
        simpa using iUnion_partitionCell j y
      rw [hun, measure_univ] at hu
      exact hu.symm
    exact (Finset.sum_le_sum fun i _ ↦ hle1 i).trans_eq hsum1
  exact (lintegral_mono hle).trans_eq (by simp)

private lemma isProbabilityMeasure_commonFutureDist (θ : Measure S) [IsProbabilityMeasure θ]
    {k : ℕ} (hk : 1 ≤ k) (j : Fin k) :
    IsProbabilityMeasure (commonFutureDist θ j) := by
  refine ⟨?_⟩
  have hpos : 0 < commonFutureRaw θ j Set.univ :=
    (ENNReal.ofReal_pos.mpr (by positivity)).trans_le (commonFutureRaw_univ_ge θ hk j)
  have hne : commonFutureRaw θ j Set.univ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (commonFutureRaw_univ_le_one θ j)
  rw [commonFutureDist, _root_.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel hpos.ne' hne]

private lemma pi_const_in_cell (θ : Measure S) [IsProbabilityMeasure θ] {k : ℕ}
    (j : Fin k) (y : Fin k → S) (i : Fin k) :
    (Measure.pi fun _ : Fin k ↦ θ) {x : Fin k → S | ∀ u : Fin k, x u ∈ partitionCell j y i} =
      (θ (partitionCell j y i)) ^ k := by
  have hpi_eq : {x : Fin k → S | ∀ u : Fin k, x u ∈ partitionCell j y i} =
      Set.univ.pi (fun _ : Fin k ↦ partitionCell j y i) := by
    ext x
    simp
  rw [hpi_eq, Measure.pi_pi]
  simp

private lemma twoStep_lower_bound (θ : Measure S) [IsProbabilityMeasure θ] {k : ℕ}
    (hk : 1 ≤ k) (j : Fin k) (s : S) {B : Set S} (hB : MeasurableSet B) :
    ENNReal.ofReal ((1 : ℝ) / (k : ℝ) ^ (k - 1)) * commonFutureDist θ j B ≤
      ((nearestOrderKernel θ j ^ 2 : Kernel S S)) s B := by
  classical
  have hε_le : ENNReal.ofReal ((1 : ℝ) / (k : ℝ) ^ (k - 1)) ≤ commonFutureRaw θ j Set.univ :=
    commonFutureRaw_univ_ge θ hk j
  have hleft : ENNReal.ofReal ((1 : ℝ) / (k : ℝ) ^ (k - 1)) * commonFutureDist θ j B ≤
      commonFutureRaw θ j B := by
    rw [commonFutureDist, _root_.smul_apply, smul_eq_mul, ← mul_assoc]
    calc
      ENNReal.ofReal ((1 : ℝ) / (k : ℝ) ^ (k - 1)) * (commonFutureRaw θ j Set.univ)⁻¹ *
          commonFutureRaw θ j B
        ≤ 1 * commonFutureRaw θ j B := by
            refine mul_le_mul_left ?_ _
            rw [mul_comm, ← ENNReal.div_eq_inv_mul]
            exact ENNReal.div_le_of_le_mul (by simpa only [one_mul] using hε_le)
      _ = commonFutureRaw θ j B := one_mul _
  refine hleft.trans ?_
  have hpow2 : (nearestOrderKernel θ j ^ 2 : Kernel S S) =
      nearestOrderKernel θ j ∘ₖ nearestOrderKernel θ j := by
    rw [sq]
    rfl
  rw [hpow2, Kernel.comp_apply' _ _ _ hB, nearestOrderKernel_apply,
    lintegral_map ((nearestOrderKernel θ j).measurable_coe hB) (measurable_nthNearest_apply j s),
    commonFutureRaw_apply θ j hB]
  simp_rw [nearestOrderKernel_apply_measurable θ j _ hB]
  let μπ := Measure.pi fun _ : Fin k ↦ θ
  have hm_prod : Measurable (fun p : (Fin k → S) × (Fin k → S) ↦
      if nthNearest j (nthNearest j s p.1) p.2 ∈ B then (1 : ℝ≥0∞) else 0) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    have hcmp : Measurable (fun p : (Fin k → S) × (Fin k → S) ↦
        nthNearest j (nthNearest j s p.1) p.2) :=
      (measurable_nthNearest j).comp
        (((measurable_nthNearest_apply j s).comp measurable_fst).prodMk measurable_snd)
    exact hcmp hB
  have hstep1 :
      ∫⁻ x, μπ (nthNearest j (nthNearest j s x) ⁻¹' B) ∂μπ =
        ∫⁻ p : (Fin k → S) × (Fin k → S),
          (if nthNearest j (nthNearest j s p.1) p.2 ∈ B then (1 : ℝ≥0∞) else 0)
          ∂(μπ.prod μπ) := by
    rw [lintegral_prod _ hm_prod.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    have hm_sub : MeasurableSet (nthNearest j (nthNearest j s x) ⁻¹' B) :=
      (measurable_nthNearest_apply j _) hB
    rw [← lintegral_indicator_one hm_sub]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : nthNearest j (nthNearest j s x) y ∈ B <;> simp [hy]
  have hstep2 :
      ∫⁻ p : (Fin k → S) × (Fin k → S),
          (if nthNearest j (nthNearest j s p.1) p.2 ∈ B then (1 : ℝ≥0∞) else 0)
          ∂(μπ.prod μπ) =
        ∫⁻ y, ∫⁻ x,
          (if nthNearest j (nthNearest j s x) y ∈ B then (1 : ℝ≥0∞) else 0) ∂μπ ∂μπ :=
    lintegral_prod_symm _ hm_prod.aemeasurable
  rw [hstep1, hstep2]
  refine lintegral_mono fun y ↦ ?_
  rw [couplingCellKernel_apply θ j y hB]
  have hm_sub : ∀ i : Fin k,
      MeasurableSet {x : Fin k → S | ∀ u : Fin k, x u ∈ partitionCell j y i} := by
    intro i
    have hset : {x : Fin k → S | ∀ u : Fin k, x u ∈ partitionCell j y i} =
        ⋂ u : Fin k, (fun f : Fin k → S ↦ f u) ⁻¹' partitionCell j y i := by
      ext x
      simp
    rw [hset]
    exact MeasurableSet.iInter fun u ↦ (measurable_pi_apply u) (measurableSet_partitionCell j y i)
  have hdisj_sub : Pairwise (Disjoint on fun i : Fin k ↦
      {x : Fin k → S | ∀ u : Fin k, x u ∈ partitionCell j y i}) := by
    intro i₁ i₂ hne
    refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    have hk0 : (0 : ℕ) < k := hk
    have h1 := hx1 ⟨0, hk0⟩
    have h2 := hx2 ⟨0, hk0⟩
    exact (pairwise_disjoint_partitionCell j y hne).le_bot ⟨h1, h2⟩
  have hmono_x : ∀ x : Fin k → S,
      (∑ i : Fin k,
        (if y i ∈ B then (1 : ℝ≥0∞) else 0) *
          ({x' : Fin k → S | ∀ u : Fin k, x' u ∈ partitionCell j y i}).indicator 1 x) ≤
        if nthNearest j (nthNearest j s x) y ∈ B then (1 : ℝ≥0∞) else 0 := by
    intro x
    by_cases hex : ∃ i₀ : Fin k, ∀ u : Fin k, x u ∈ partitionCell j y i₀
    · obtain ⟨i₀, hi₀⟩ := hex
      have huniq : ∀ i : Fin k, i ≠ i₀ →
          x ∉ {x' : Fin k → S | ∀ u : Fin k, x' u ∈ partitionCell j y i} := by
        intro i hne hi
        exact (hdisj_sub hne).le_bot ⟨hi, hi₀⟩
      rw [Finset.sum_eq_single i₀
        (fun i _ hne ↦ by simp [Set.indicator_of_notMem (huniq i hne)])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      rw [Set.indicator_of_mem hi₀, Pi.one_apply, mul_one]
      have hcell : nthNearest j s x ∈ partitionCell j y i₀ := by
        rw [nthNearest_def]
        exact hi₀ (nthNearestIdx j s x)
      have hidx : nthNearestIdx j (nthNearest j s x) y = i₀ := hcell
      have hpt : nthNearest j (nthNearest j s x) y = y i₀ := by
        rw [nthNearest_def, hidx]
      rw [hpt]
    · push Not at hex
      have h0 : ∑ i : Fin k,
          (if y i ∈ B then (1 : ℝ≥0∞) else 0) *
            ({x' : Fin k → S | ∀ u : Fin k, x' u ∈ partitionCell j y i}).indicator 1 x = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hnot : x ∉ {x' : Fin k → S | ∀ u : Fin k, x' u ∈ partitionCell j y i} := by
            simpa using hex i
          simp [Set.indicator_of_notMem hnot]
      rw [h0]
      exact zero_le
  have hsum_lint :
      ∑ i : Fin k,
        ∫⁻ x, (if y i ∈ B then (1 : ℝ≥0∞) else 0) *
          ({x' : Fin k → S | ∀ u : Fin k, x' u ∈ partitionCell j y i}).indicator 1 x ∂μπ =
      ∫⁻ x, ∑ i : Fin k,
        (if y i ∈ B then (1 : ℝ≥0∞) else 0) *
          ({x' : Fin k → S | ∀ u : Fin k, x' u ∈ partitionCell j y i}).indicator 1 x ∂μπ := by
    refine Finset.induction_on (Finset.univ : Finset (Fin k)) (by simp) fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    rw [ih]
    exact (lintegral_add_left
      (f := fun x : Fin k → S ↦ (if y a ∈ B then (1 : ℝ≥0∞) else 0) *
        ({x' : Fin k → S | ∀ u : Fin k, x' u ∈ partitionCell j y a}).indicator 1 x)
      (measurable_const.mul (measurable_one.indicator (hm_sub a))) _).symm
  calc
    ∑ i : Fin k, (θ (partitionCell j y i)) ^ k * B.indicator 1 (y i)
      = ∑ i : Fin k,
          (if y i ∈ B then (1 : ℝ≥0∞) else 0) *
            μπ {x : Fin k → S | ∀ u : Fin k, x u ∈ partitionCell j y i} := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pi_const_in_cell, mul_comm]
          by_cases hyi : y i ∈ B <;> simp [hyi]
    _ = ∑ i : Fin k,
          ∫⁻ x, (if y i ∈ B then (1 : ℝ≥0∞) else 0) *
            ({x' : Fin k → S | ∀ u : Fin k, x' u ∈ partitionCell j y i}).indicator 1 x ∂μπ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [lintegral_const_mul _ (measurable_one.indicator (hm_sub i)),
            lintegral_indicator_one (hm_sub i)]
    _ = ∫⁻ x, ∑ i : Fin k,
          (if y i ∈ B then (1 : ℝ≥0∞) else 0) *
            ({x' : Fin k → S | ∀ u : Fin k, x' u ∈ partitionCell j y i}).indicator 1 x ∂μπ :=
          hsum_lint
    _ ≤ ∫⁻ x, (if nthNearest j (nthNearest j s x) y ∈ B then (1 : ℝ≥0∞) else 0) ∂μπ :=
          lintegral_mono hmono_x

/-- **Two-step Doeblin minorization of `nearestOrderKernel θ j`** (`k ≥ 1`):
`(nearestOrderKernel θ j) ^ 2` satisfies global Doeblin minorization with constant `1 / k ^ (k - 1)`
and common probability measure `commonFutureDist θ j`, hence pairwise pseudo-minorization as well.
-/
theorem nearestOrderKernel_isPseudoMinorized_sq (θ : Measure S) [IsProbabilityMeasure θ]
    {k : ℕ} (hk : 1 ≤ k) (j : Fin k) :
    IsPseudoMinorized ((nearestOrderKernel θ j ^ 2 : Kernel S S))
      ((1 : ℝ) / (k : ℝ) ^ (k - 1)) (fun _ _ ↦ commonFutureDist θ j) :=
  isPseudoMinorized_iff.mpr
    ⟨by positivity, fun _ _ ↦ isProbabilityMeasure_commonFutureDist θ hk j,
      fun x y _ hB ↦ ⟨twoStep_lower_bound θ hk j x hB, twoStep_lower_bound θ hk j y hB⟩⟩

/-- **Theorem (`\ref{T:1}`, Section 2 — Existence and uniqueness)**: for any compact metric space
`S`, probability distribution `θ`, `k ≥ 2`, and `j : Fin k`, `nearestOrderKernel θ j` has a unique
stationary probability distribution. -/
theorem existsUnique_invariant_nearestOrderKernel (θ : Measure S) [IsProbabilityMeasure θ]
    {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    ∃! π : Measure S, IsProbabilityMeasure π ∧ (nearestOrderKernel θ j).Invariant π := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure θ
  have hk1 : 1 ≤ k := by omega
  have hε : (0 : ℝ) < 1 / (k : ℝ) ^ (k - 1) := by positivity
  exact (nearestOrderKernel_isPseudoMinorized_sq θ hk1 j).existsUnique_invariant_pow
    (by decide : 0 < 2) hε

/-- **The mapping `π_{j,k} : \mathcal{P}(S) → \mathcal{P}(S)` (Theorem `\ref{T:1}`, Section 1–2)**:
given `θ` and `1 ≤ j ≤ k` with `k ≥ 2`, `nearestOrderStatDist θ hk j` is the unique invariant
probability measure of `nearestOrderKernel θ j`. -/
noncomputable def nearestOrderStatDist (θ : Measure S) [IsProbabilityMeasure θ]
    {k : ℕ} (hk : 2 ≤ k) (j : Fin k) : Measure S :=
  (existsUnique_invariant_nearestOrderKernel θ hk j).choose

/-- `nearestOrderStatDist θ hk j` is a probability measure. -/
instance instIsProbabilityMeasureNearestOrderStatDist (θ : Measure S) [IsProbabilityMeasure θ]
    {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    IsProbabilityMeasure (nearestOrderStatDist θ hk j) :=
  (existsUnique_invariant_nearestOrderKernel θ hk j).choose_spec.1.1

/-- `nearestOrderStatDist θ hk j` is invariant under `nearestOrderKernel θ j`. -/
theorem nearestOrderStatDist_invariant (θ : Measure S) [IsProbabilityMeasure θ]
    {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    (nearestOrderKernel θ j).Invariant (nearestOrderStatDist θ hk j) :=
  (existsUnique_invariant_nearestOrderKernel θ hk j).choose_spec.1.2

/-- Uniqueness characterization of `nearestOrderStatDist θ hk j`. -/
theorem nearestOrderStatDist_eq_of_invariant (θ π : Measure S) [IsProbabilityMeasure θ]
    [IsProbabilityMeasure π] {k : ℕ} (hk : 2 ≤ k) (j : Fin k)
    (hπ : (nearestOrderKernel θ j).Invariant π) :
    π = nearestOrderStatDist θ hk j :=
  (existsUnique_invariant_nearestOrderKernel θ hk j).choose_spec.2 π ⟨inferInstance, hπ⟩

/-- **Equation `\eqref{VD}` (Theorem `\ref{T:1}`, Section 2)**: from any initial distribution
`μ` (including `Measure.dirac s`), the `2t`-step distribution converges to
`nearestOrderStatDist θ hk j` in probability-scale variation distance `tvDist / 2` with
`tvDist (((nearestOrderKernel θ j) ^ (2 * t)) ∘ₘ μ) (nearestOrderStatDist θ hk j) / 2 ≤
(1 - 1 / k ^ (k - 1)) ^ t` for all `t`. -/
theorem tvDist_div_two_pow_comp_nearestOrderStatDist_le (θ μ : Measure S)
    [IsProbabilityMeasure θ] [IsProbabilityMeasure μ] {k : ℕ} (hk : 2 ≤ k) (j : Fin k) (t : ℕ) :
    tvDist (((nearestOrderKernel θ j ^ (2 * t) : Kernel S S)) ∘ₘ μ)
        (nearestOrderStatDist θ hk j) / 2 ≤
      (1 - (1 : ℝ) / (k : ℝ) ^ (k - 1)) ^ t := by
  have hk1 : 1 ≤ k := by omega
  have h := (nearestOrderKernel_isPseudoMinorized_sq θ hk1 j)
      |>.tvDist_div_two_pow_comp_invariant_le_of_pow
      (μ := μ) (π := nearestOrderStatDist θ hk j) (nearestOrderStatDist_invariant θ hk j) (2 * t)
  simpa [Nat.mul_div_right _ (by decide : 0 < 2)] using h

/-- **Equation `\eqref{tkA}` lower bound (Theorem `\ref{T:1}`, Section 2)**: for every measurable
set `A`, `(θ A) ^ k ≤ nearestOrderStatDist θ hk j A`. -/
theorem pow_le_nearestOrderStatDist (θ : Measure S) [IsProbabilityMeasure θ]
    {k : ℕ} (hk : 2 ≤ k) (j : Fin k) {A : Set S} (hA : MeasurableSet A) :
    (θ A) ^ k ≤ nearestOrderStatDist θ hk j A := by
  have hinv := (nearestOrderStatDist_invariant θ hk j).def
  have heval := congrArg (fun ν : Measure S ↦ ν A) hinv
  rw [comp_nearestOrderKernel_apply θ _ j hA] at heval
  rw [← heval]
  calc
    (θ A) ^ k
      = ∫⁻ _s, (θ A) ^ k ∂(nearestOrderStatDist θ hk j) := by simp
    _ ≤ ∫⁻ s, (Measure.pi fun _ : Fin k ↦ θ) {y : Fin k → S | nthNearest j s y ∈ A}
          ∂(nearestOrderStatDist θ hk j) := by
          refine lintegral_mono fun s ↦ ?_
          have hsub : Set.univ.pi (fun _ : Fin k ↦ A) ⊆
              {y : Fin k → S | nthNearest j s y ∈ A} := by
            intro y hy
            rw [Set.mem_univ_pi] at hy
            exact hy (nthNearestIdx j s y)
          calc
            (θ A) ^ k = (Measure.pi fun _ : Fin k ↦ θ) (Set.univ.pi fun _ : Fin k ↦ A) := by
              rw [Measure.pi_pi]
              simp
            _ ≤ (Measure.pi fun _ : Fin k ↦ θ) {y : Fin k → S | nthNearest j s y ∈ A} :=
              measure_mono hsub

/-- **Equation `\eqref{tkA}` upper bound (Theorem `\ref{T:1}`, Section 2)**: for every measurable
set `A`, `nearestOrderStatDist θ hk j A ≤ k * θ A`. -/
theorem nearestOrderStatDist_le_mul (θ : Measure S) [IsProbabilityMeasure θ]
    {k : ℕ} (hk : 2 ≤ k) (j : Fin k) {A : Set S} (hA : MeasurableSet A) :
    nearestOrderStatDist θ hk j A ≤ k * θ A := by
  have hinv := (nearestOrderStatDist_invariant θ hk j).def
  have heval := congrArg (fun ν : Measure S ↦ ν A) hinv
  rw [comp_nearestOrderKernel_apply θ _ j hA] at heval
  rw [← heval]
  calc
    ∫⁻ s, (Measure.pi fun _ : Fin k ↦ θ) {y : Fin k → S | nthNearest j s y ∈ A}
        ∂(nearestOrderStatDist θ hk j)
      ≤ ∫⁻ _s, (k : ℝ≥0∞) * θ A ∂(nearestOrderStatDist θ hk j) := by
          refine lintegral_mono fun s ↦ ?_
          have hsub : {y : Fin k → S | nthNearest j s y ∈ A} ⊆
              ⋃ i : Fin k, (fun y : Fin k → S ↦ y i) ⁻¹' A := by
            intro y hy
            exact Set.mem_iUnion.mpr ⟨nthNearestIdx j s y, hy⟩
          calc
            (Measure.pi fun _ : Fin k ↦ θ) {y : Fin k → S | nthNearest j s y ∈ A}
              ≤ (Measure.pi fun _ : Fin k ↦ θ) (⋃ i : Fin k, (fun y : Fin k → S ↦ y i) ⁻¹' A) :=
                measure_mono hsub
            _ ≤ ∑ i : Fin k,
                  (Measure.pi fun _ : Fin k ↦ θ) ((fun y : Fin k → S ↦ y i) ⁻¹' A) :=
                measure_iUnion_fintype_le _ _
            _ = ∑ _i : Fin k, θ A := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hmp := measurePreserving_eval (fun _ : Fin k ↦ θ) i
                exact hmp.measure_preimage hA.nullMeasurableSet
            _ = (k : ℝ≥0∞) * θ A := by simp
    _ = (k : ℝ≥0∞) * θ A := by simp

/-- **Mutual absolute continuity (`\ref{T:1}`, Section 2)**: `nearestOrderStatDist θ hk j ≪ θ`.
-/
theorem nearestOrderStatDist_absolutelyContinuous (θ : Measure S) [IsProbabilityMeasure θ]
    {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    nearestOrderStatDist θ hk j ≪ θ := by
  intro A h0
  have htm := measurableSet_toMeasurable θ A
  have hle : nearestOrderStatDist θ hk j (toMeasurable θ A) ≤ k * θ (toMeasurable θ A) :=
    nearestOrderStatDist_le_mul θ hk j htm
  rw [measure_toMeasurable] at hle
  rw [h0, mul_zero] at hle
  exact measure_mono_null (subset_toMeasurable θ A) (le_antisymm hle zero_le)

/-- **Mutual absolute continuity (`\ref{T:1}`, Section 2)**: `θ ≪ nearestOrderStatDist θ hk j`.
-/
theorem absolutelyContinuous_nearestOrderStatDist (θ : Measure S) [IsProbabilityMeasure θ]
    {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    θ ≪ nearestOrderStatDist θ hk j := by
  intro A h0
  have htm := measurableSet_toMeasurable (nearestOrderStatDist θ hk j) A
  have hle : (θ (toMeasurable (nearestOrderStatDist θ hk j) A)) ^ k ≤
      nearestOrderStatDist θ hk j (toMeasurable (nearestOrderStatDist θ hk j) A) :=
    pow_le_nearestOrderStatDist θ hk j htm
  rw [measure_toMeasurable, h0] at hle
  have hk_ne : k ≠ 0 := by omega
  have hpow0 : θ (toMeasurable (nearestOrderStatDist θ hk j) A) = 0 := by
    by_contra hne
    exact (ENNReal.pow_pos (pos_iff_ne_zero.mpr hne) k).ne' (le_antisymm hle zero_le)
  exact measure_mono_null (subset_toMeasurable _ A) hpow0

omit [CompactSpace S] [BorelSpace S] in
private lemma support_subset_of_absolutelyContinuous {μ ν : Measure S} (h : μ ≪ ν) :
    μ.support ⊆ ν.support := by
  intro x hx
  by_contra hxν
  rw [Measure.notMem_support_iff] at hxν
  exact absurd (Measure.notMem_support_iff.mpr (hxν.mono fun _ hU ↦ h hU)) (not_not.mpr hx)

/-- **Equal support (Section 1 & Theorem `\ref{T:1}`)**: `nearestOrderStatDist θ hk j` and `θ` have
the same topological support. -/
theorem support_nearestOrderStatDist_eq (θ : Measure S) [IsProbabilityMeasure θ]
    {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    (nearestOrderStatDist θ hk j).support = θ.support :=
  le_antisymm
    (support_subset_of_absolutelyContinuous (nearestOrderStatDist_absolutelyContinuous θ hk j))
    (support_subset_of_absolutelyContinuous (absolutelyContinuous_nearestOrderStatDist θ hk j))

end Stationarity

end Papers.arxiv_2404_01348
