module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erell Gachon, Jérémie Bigot, Elsa Cazelles,
   Audrey Bidet, Jean-Philippe Vial, Pierre-Yves Dumas, Aguirre Mimoun, "Low dimensional
   representation of multi-patient flow cytometry datasets using optimal transport for minimal
   residual disease detection in leukemia", arXiv:2407.17329 (v3),
   https://arxiv.org/abs/2407.17329. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.SemiDiscreteVoronoi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Core Definitions for Optimal Transport Flow Cytometry Quantization (`arXiv:2407.17329v3`)

This module formalizes the foundational mathematical objects and objective functionals of
E. Gachon, J. Bigot, E. Cazelles, A. Bidet, J.-P. Vial, P.-Y. Dumas, and A. Mimoun,
*Low dimensional representation of multi-patient flow cytometry datasets using optimal transport
for minimal residual disease detection in leukemia* (`arXiv:2407.17329v3`, Section 2), stated
directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin d)`,
`Convexity.StdSimplex ℝ (Fin K)`, `MeasureTheory.Measure`, `TauCeti.wassersteinEDist`, and
`MeasureTheory.voronoiCellIn`).

## Main declarations

- `Papers.arxiv_2407_17329.empiricalCloudMeasure`: empirical probability measure
  $\mu^i = \frac{1}{m_i} \sum_{j=1}^{m_i} \delta_{X_j^i}$ of a point cloud in $\mathbb{R}^d$.
- `Papers.arxiv_2407_17329.discreteSimplexMeasure`: discrete probability measure
  $\sum_{k=1}^K a_k \delta_{x_k}$ supported on centers $x \in (\mathbb{R}^d)^K$ with weights
  $a \in \Sigma_K$.
- `Papers.arxiv_2407_17329.wasserstein2Dist`, `Papers.arxiv_2407_17329.wasserstein2Sq`,
  `Papers.arxiv_2407_17329.wasserstein2ESq`:
  real-valued and extended-real-valued (`ℝ≥0∞`) $2$-Wasserstein distance and squared
  $2$-Wasserstein cost on $\mathbb{R}^d$.
- `Papers.arxiv_2407_17329.mongeTransportSqCost`,
  `Papers.arxiv_2407_17329.IsDiscreteCouplingMatrix`,
  `Papers.arxiv_2407_17329.kantorovichCouplingObj`: discrete Monge and Kantorovich optimal
  transport objectives.
- `Papers.arxiv_2407_17329.wassersteinBarycenterObj`,
  `Papers.arxiv_2407_17329.varyingWeightBarycenterObj`,
  `Papers.arxiv_2407_17329.varyingWeightBarycenterEObj`: fixed-weight and varying-weight
  $K$-support Wasserstein barycenter objectives.
- `Papers.arxiv_2407_17329.meanMeasure`: average probability measure
  $\overline{\mu} = \frac{1}{N} \sum_{i=1}^N \mu^i$.
- `Papers.arxiv_2407_17329.voronoiCell`, `Papers.arxiv_2407_17329.laguerreCell`: closed
  Voronoi cell $V_{x_k}$ and Laguerre cell $L_{x_k}(\phi)$ in $\mathbb{R}^d$.
- `Papers.arxiv_2407_17329.kMeansQuantizationObj`,
  `Papers.arxiv_2407_17329.kMeansQuantizationEObj`: $K$-means quantization distortion of the
  mean measure $\overline{\mu}$ over Voronoi cells.

## Source correspondence (`main.tex`, `arXiv:2407.17329v3`)

- Section 2.1: `empiricalCloudMeasure`.
- Section 2.4.1, Eq. (1): `mongeTransportSqCost`.
- Section 2.4.1, Eq. (2): `IsDiscreteCouplingMatrix`, `kantorovichCouplingObj`.
- Section 2.4.1, Eq. (3): `wasserstein2Dist`, `wasserstein2Sq`,
  `wasserstein2ESq`.
- Section 2.4.1, Eq. (4): `wassersteinBarycenterObj`.
- Section 2.4.2, Eqs. (5)–(6): `discreteSimplexMeasure`,
  `varyingWeightBarycenterObj`, `varyingWeightBarycenterEObj`, `meanMeasure`.
- Section 2.4.2, Eq. (7) & Proof of Proposition 1: `voronoiCell`, `laguerreCell`,
  `kMeansQuantizationObj`, `kMeansQuantizationEObj`.
-/

public section

noncomputable section

open Convexity MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2407_17329

private lemma finset_sum_measure_apply {α X : Type*} [MeasurableSpace X] (s : Finset α)
    (ν : α → Measure X) (t : Set X) :
    (∑ i ∈ s, ν i) t = ∑ i ∈ s, ν i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a b ha ih => simp [Finset.sum_insert ha, ih]

section PointCloudMeasures

/-- Empirical discrete probability measure $\frac{1}{m} \sum_{j=1}^m \delta_{X_j}$ associated
with a point cloud $X = (X_1, \dots, X_m) \in (\mathbb{R}^d)^m$ (`1 ≤ m`). -/
def empiricalCloudMeasure {d m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ((m : ℝ≥0∞)⁻¹) • ∑ j : Fin m, Measure.dirac (X j)

/-- Definitional unfolding of `empiricalCloudMeasure`. -/
theorem empiricalCloudMeasure_def {d m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    empiricalCloudMeasure X = ((m : ℝ≥0∞)⁻¹) • ∑ j : Fin m, Measure.dirac (X j) := by
  rfl

/-- For `1 ≤ m`, `empiricalCloudMeasure X` is a probability measure on `ℝ^d`. -/
theorem isProbabilityMeasure_empiricalCloudMeasure {d m : ℕ} (hm : 1 ≤ m)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (empiricalCloudMeasure X) := by
  refine ⟨?_⟩
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hmtop : (m : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top m
  rw [empiricalCloudMeasure_def, smul_apply, finset_sum_measure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hm0 hmtop

/-- Every empirical point-cloud measure has finite second moment. -/
theorem hasFiniteMoment_empiricalCloudMeasure {d m : ℕ} (hm : 1 ≤ m)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasFiniteMoment 2 (empiricalCloudMeasure X) := by
  have hprob := isProbabilityMeasure_empiricalCloudMeasure hm X
  let S : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image X
  have hS : S.Nonempty := by
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    exact Finset.univ_nonempty.image X
  obtain ⟨x₀, _⟩ := hS
  refine TauCeti.hasFiniteMoment_of_ae_mem_finset (s := S) x₀ (mem_ae_iff.2 ?_)
  rw [empiricalCloudMeasure_def, smul_apply, finset_sum_measure_apply]
  have hzero : ∑ j : Fin m, Measure.dirac (X j) (S : Set _)ᶜ = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Measure.dirac_apply' _ S.measurableSet.compl, indicator_of_notMem (by simp [S])]
  change ((m : ℝ≥0∞)⁻¹) • ∑ j : Fin m, Measure.dirac (X j) (S : Set _)ᶜ = 0
  rw [hzero, smul_eq_mul, mul_zero]

/-- Discrete measure $\sum_{k=1}^K a_k \delta_{x_k}$ supported on centers
$x = (x_1, \dots, x_K) \in (\mathbb{R}^d)^K$ with simplex weights $a \in \Sigma_K$. -/
def discreteSimplexMeasure {d K : ℕ} (a : StdSimplex ℝ (Fin K))
    (x : Fin K → EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ k : Fin K, ENNReal.ofReal (a.weights k) • Measure.dirac (x k)

/-- Definitional unfolding of `discreteSimplexMeasure`. -/
theorem discreteSimplexMeasure_def {d K : ℕ} (a : StdSimplex ℝ (Fin K))
    (x : Fin K → EuclideanSpace ℝ (Fin d)) :
    discreteSimplexMeasure a x =
      ∑ k : Fin K, ENNReal.ofReal (a.weights k) • Measure.dirac (x k) := by
  rfl

/-- `discreteSimplexMeasure a x` is always a probability measure on `ℝ^d`. -/
theorem isProbabilityMeasure_discreteSimplexMeasure {d K : ℕ} (a : StdSimplex ℝ (Fin K))
    (x : Fin K → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (discreteSimplexMeasure a x) := by
  refine ⟨?_⟩
  rw [discreteSimplexMeasure_def, finset_sum_measure_apply]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ a.weights_nonneg k), a.total_of_fintype,
    ENNReal.ofReal_one]

/-- `discreteSimplexMeasure a x` is concentrated on the finite image `Finset.univ.image x`. -/
theorem discreteSimplexMeasure_compl_range_eq_zero {d K : ℕ} (a : StdSimplex ℝ (Fin K))
    (x : Fin K → EuclideanSpace ℝ (Fin d)) :
    discreteSimplexMeasure a x ((Finset.univ.image x : Finset _) : Set _)ᶜ = 0 := by
  rw [discreteSimplexMeasure_def, finset_sum_measure_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ (Finset.univ.image x).measurableSet.compl,
    indicator_of_notMem (by simp), smul_eq_mul, mul_zero]

/-- `discreteSimplexMeasure a x` has finite second moment. -/
theorem hasFiniteMoment_discreteSimplexMeasure {d K : ℕ} (hK : 1 ≤ K)
    (a : StdSimplex ℝ (Fin K)) (x : Fin K → EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasFiniteMoment 2 (discreteSimplexMeasure a x) := by
  have hprob := isProbabilityMeasure_discreteSimplexMeasure a x
  let k₀ : Fin K := ⟨0, by omega⟩
  exact TauCeti.hasFiniteMoment_of_ae_mem_finset (s := Finset.univ.image x) (x k₀)
    (mem_ae_iff.2 (discreteSimplexMeasure_compl_range_eq_zero a x))

end PointCloudMeasures

section WassersteinAndMongeKantorovich

/-- Real-valued $2$-Wasserstein distance $W_2(\mu, \nu)$ on $\mathbb{R}^d$
(Eq. (3)). -/
def wasserstein2Dist {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (TauCeti.wassersteinEDist 2 μ ν).toReal

/-- Definitional unfolding of `wasserstein2Dist`. -/
theorem wasserstein2Dist_def {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    wasserstein2Dist μ ν = (TauCeti.wassersteinEDist 2 μ ν).toReal := by
  rfl

/-- Nonnegativity of `wasserstein2Dist`. -/
theorem wasserstein2Dist_nonneg {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ wasserstein2Dist μ ν :=
  ENNReal.toReal_nonneg

/-- Symmetry of `wasserstein2Dist`. -/
theorem wasserstein2Dist_comm {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    wasserstein2Dist μ ν = wasserstein2Dist ν μ := by
  simp only [wasserstein2Dist_def, TauCeti.wassersteinEDist_comm measurable_edist]

/-- Squared $2$-Wasserstein distance $W_2^2(\mu, \nu)$ on $\mathbb{R}^d$. -/
def wasserstein2Sq {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  wasserstein2Dist μ ν ^ 2

/-- Definitional unfolding of `wasserstein2Sq`. -/
theorem wasserstein2Sq_def {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    wasserstein2Sq μ ν = (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 := by
  rfl

/-- Nonnegativity of `wasserstein2Sq`. -/
theorem wasserstein2Sq_nonneg {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ wasserstein2Sq μ ν :=
  sq_nonneg _

/-- Symmetry of `wasserstein2Sq`. -/
theorem wasserstein2Sq_comm {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    wasserstein2Sq μ ν = wasserstein2Sq ν μ := by
  simp only [wasserstein2Sq_def, TauCeti.wassersteinEDist_comm measurable_edist]

/-- Extended-real squared $2$-Wasserstein cost $W_2^2(\mu, \nu) \in [0, \infty]$ on $\mathbb{R}^d$,
taking the value `∞` when $\mu$ and $\nu$ admit no coupling (in particular, when their total
masses differ). -/
def wasserstein2ESq {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist 2 μ ν ^ 2

/-- Definitional unfolding of `wasserstein2ESq`. -/
theorem wasserstein2ESq_def {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    wasserstein2ESq μ ν = TauCeti.wassersteinEDist 2 μ ν ^ 2 := by
  rfl

/-- Symmetry of `wasserstein2ESq`. -/
theorem wasserstein2ESq_comm {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    wasserstein2ESq μ ν = wasserstein2ESq ν μ := by
  simp only [wasserstein2ESq_def, TauCeti.wassersteinEDist_comm measurable_edist]

/-- Discrete Monge transport cost $\sum_{i=1}^n a_i \|x_i - T(x_i)\|^2$ (Eq. (1)). -/
def mongeTransportSqCost {d n : ℕ} (a : StdSimplex ℝ (Fin n))
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin n, a.weights i * ‖x i - T (x i)‖ ^ 2

/-- Definitional unfolding of `mongeTransportSqCost`. -/
theorem mongeTransportSqCost_def {d n : ℕ} (a : StdSimplex ℝ (Fin n))
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    mongeTransportSqCost a x T = ∑ i : Fin n, a.weights i * ‖x i - T (x i)‖ ^ 2 := by
  rfl

/-- Predicate that a matrix $P \in \mathbb{R}^{n \times m}$ is a valid discrete Kantorovich
transport plan between simplex weight vectors $a \in \Sigma_n$ and $b \in \Sigma_m$
(Eq. (2)). -/
def IsDiscreteCouplingMatrix {n m : ℕ} (P : Matrix (Fin n) (Fin m) ℝ)
    (a : StdSimplex ℝ (Fin n)) (b : StdSimplex ℝ (Fin m)) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j : Fin m, P i j = a.weights i) ∧
    (∀ j, ∑ i : Fin n, P i j = b.weights j)

/-- Unfolding characterization of `IsDiscreteCouplingMatrix`. -/
@[simp, grind =]
theorem isDiscreteCouplingMatrix_iff {n m : ℕ} (P : Matrix (Fin n) (Fin m) ℝ)
    (a : StdSimplex ℝ (Fin n)) (b : StdSimplex ℝ (Fin m)) :
    IsDiscreteCouplingMatrix P a b ↔
      (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j : Fin m, P i j = a.weights i) ∧
        (∀ j, ∑ i : Fin n, P i j = b.weights j) :=
  Iff.rfl

/-- Discrete Kantorovich quadratic transport objective $\sum_{i,j} P_{ij} \|x_i - y_j\|^2$
(Eq. (2)). -/
def kantorovichCouplingObj {d n m : ℕ} (P : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, P i j * ‖x i - y j‖ ^ 2

/-- Definitional unfolding of `kantorovichCouplingObj`. -/
theorem kantorovichCouplingObj_def {d n m : ℕ} (P : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    kantorovichCouplingObj P x y = ∑ i : Fin n, ∑ j : Fin m, P i j * ‖x i - y j‖ ^ 2 := by
  rfl

end WassersteinAndMongeKantorovich

section BarycenterAndVoronoi

/-- Fixed-weight $K$-support Wasserstein barycenter objective
$\frac{1}{N} \sum_{i=1}^N W_2^2(\sum_{k=1}^K b_k \delta_{x_k}, \mu^i)$ (Eq. (4)). -/
def wassersteinBarycenterObj {d N K : ℕ}
    (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    (b : StdSimplex ℝ (Fin K)) (x : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ i : Fin N, wasserstein2Sq (discreteSimplexMeasure b x) (μ i)

/-- Definitional unfolding of `wassersteinBarycenterObj`. -/
theorem wassersteinBarycenterObj_def {d N K : ℕ}
    (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    (b : StdSimplex ℝ (Fin K)) (x : Fin K → EuclideanSpace ℝ (Fin d)) :
    wassersteinBarycenterObj μ b x =
      ((N : ℝ)⁻¹) * ∑ i : Fin N, wasserstein2Sq (discreteSimplexMeasure b x) (μ i) := by
  rfl

/-- Varying-weight $K$-support Wasserstein barycenter objective
$F(a, x) = \frac{1}{N} \sum_{i=1}^N W_2^2(\sum_{k=1}^K a^i_k \delta_{x_k}, \mu^i)$
(Eq. (5)). -/
def varyingWeightBarycenterObj {d N K : ℕ}
    (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    (a : Fin N → StdSimplex ℝ (Fin K)) (x : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ i : Fin N, wasserstein2Sq (discreteSimplexMeasure (a i) x) (μ i)

/-- Definitional unfolding of `varyingWeightBarycenterObj`. -/
theorem varyingWeightBarycenterObj_def {d N K : ℕ}
    (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    (a : Fin N → StdSimplex ℝ (Fin K)) (x : Fin K → EuclideanSpace ℝ (Fin d)) :
    varyingWeightBarycenterObj μ a x =
      ((N : ℝ)⁻¹) * ∑ i : Fin N, wasserstein2Sq (discreteSimplexMeasure (a i) x) (μ i) := by
  rfl

/-- Extended-real varying-weight $K$-support Wasserstein barycenter objective
$F(a, x) = \frac{1}{N} \sum_{i=1}^N W_2^2(\sum_{k=1}^K a^i_k \delta_{x_k}, \mu^i) \in [0, \infty]$
(Eq. (5)). -/
def varyingWeightBarycenterEObj {d N K : ℕ}
    (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    (a : Fin N → StdSimplex ℝ (Fin K)) (x : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ((N : ℝ≥0∞)⁻¹) * ∑ i : Fin N, wasserstein2ESq (discreteSimplexMeasure (a i) x) (μ i)

/-- Definitional unfolding of `varyingWeightBarycenterEObj`. -/
theorem varyingWeightBarycenterEObj_def {d N K : ℕ}
    (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    (a : Fin N → StdSimplex ℝ (Fin K)) (x : Fin K → EuclideanSpace ℝ (Fin d)) :
    varyingWeightBarycenterEObj μ a x =
      ((N : ℝ≥0∞)⁻¹) * ∑ i : Fin N, wasserstein2ESq (discreteSimplexMeasure (a i) x) (μ i) := by
  rfl

/-- Mean (barycentric mixture) measure $\overline{\mu} = \frac{1}{N} \sum_{i=1}^N \mu^i$. -/
def meanMeasure {d N : ℕ} (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N, μ i

/-- Definitional unfolding of `meanMeasure`. -/
theorem meanMeasure_def {d N : ℕ} (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))) :
    meanMeasure μ = ((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N, μ i := by
  rfl

/-- For `1 ≤ N`, the mean measure of probability measures is a probability measure. -/
theorem isProbabilityMeasure_meanMeasure {d N : ℕ} (hN : 1 ≤ N)
    (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (meanMeasure μ) := by
  refine ⟨?_⟩
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hNtop : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top N
  rw [meanMeasure_def, smul_apply, finset_sum_measure_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hN0 hNtop

/-- If every $\mu^i$ is absolutely continuous with respect to Lebesgue volume, so is
`meanMeasure μ`. -/
theorem meanMeasure_absolutelyContinuous {d N : ℕ}
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))} (hμ : ∀ i, μ i ≪ volume) :
    meanMeasure μ ≪ volume := by
  intro s hs
  rw [meanMeasure_def, smul_apply, finset_sum_measure_apply]
  have hsum : ∑ i : Fin N, μ i s = 0 := Finset.sum_eq_zero fun i _ ↦ hμ i hs
  rw [hsum, smul_eq_mul, mul_zero]

/-- If `1 ≤ N` and each $\mu^i$ has finite second moment, then `meanMeasure μ` has finite
second moment. -/
theorem hasFiniteMoment_meanMeasure {d N : ℕ} (hN : 1 ≤ N)
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hmom : ∀ i, TauCeti.HasFiniteMoment 2 (μ i)) :
    TauCeti.HasFiniteMoment 2 (meanMeasure μ) := by
  have hprob := isProbabilityMeasure_meanMeasure hN μ
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num) (by norm_num)
    (0 : EuclideanSpace ℝ (Fin d)) (meanMeasure μ)]
  have hsum_lint :
      ∫⁻ y, edist (0 : EuclideanSpace ℝ (Fin d)) y ^ (2 : ℝ≥0∞).toReal ∂(∑ i : Fin N, μ i) =
        ∑ i : Fin N, ∫⁻ y, edist (0 : EuclideanSpace ℝ (Fin d)) y ^ (2 : ℝ≥0∞).toReal ∂(μ i) := by
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simp
    | @insert a b ha ih =>
      rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]
  rw [meanMeasure_def, lintegral_smul_measure, hsum_lint, ENNReal.toReal_ofNat]
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (by omega))) ?_
  refine ENNReal.sum_ne_top.2 fun i _ ↦ ?_
  exact (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num) (by norm_num)
    (0 : EuclideanSpace ℝ (Fin d)) (μ i)).1 (hmom i)

/-- Closed Voronoi cell $V_{x_k} = \{z \in \mathbb{R}^d : \|z - x_k\|^2 \le \|z - x_{k'}\|^2,\
\forall k'\}$ centered at $x_k$ relative to $x = (x_1, \dots, x_K)$ (Eq. (7)). -/
def voronoiCell {d K : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {z | ∀ k' : Fin K, ‖z - x k‖ ^ 2 ≤ ‖z - x k'‖ ^ 2}

/-- Definitional unfolding of `voronoiCell`. -/
theorem voronoiCell_def {d K : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    voronoiCell x k = {z | ∀ k' : Fin K, ‖z - x k‖ ^ 2 ≤ ‖z - x k'‖ ^ 2} := by
  rfl

/-- Membership characterization for `voronoiCell`. -/
@[simp, grind =]
theorem mem_voronoiCell_iff {d K : ℕ} {x : Fin K → EuclideanSpace ℝ (Fin d)} {k : Fin K}
    {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ voronoiCell x k ↔ ∀ k' : Fin K, ‖z - x k‖ ^ 2 ≤ ‖z - x k'‖ ^ 2 :=
  Iff.rfl

/-- Bridges `voronoiCell x k` to
`MeasureTheory.voronoiCellIn Set.univ (Finset.univ.image x) (x k)`. -/
theorem voronoiCell_eq_voronoiCellIn {d K : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin d))
    (k : Fin K) :
    voronoiCell x k = MeasureTheory.voronoiCellIn Set.univ (Finset.univ.image x) (x k) := by
  ext z
  simp only [mem_voronoiCell_iff, MeasureTheory.mem_voronoiCellIn_iff, mem_univ, true_and,
    Finset.mem_image, Finset.mem_univ, forall_exists_index, dist_eq_norm]
  refine ⟨fun h w k' hw ↦ ?_, fun h k' ↦ ?_⟩
  · rw [← hw]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h k')
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (h (x k') k' rfl)

/-- Laguerre cell $L_{x_k}(\phi) = \{z \in \mathbb{R}^d : \|z - x_k\|^2 - \phi_k \le
\|z - x_{k'}\|^2 - \phi_{k'},\ \forall k'\}$ for Kantorovich potential $\phi \in \mathbb{R}^K$
(Proof of Proposition 1). -/
def laguerreCell {d K : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin d)) (φ : Fin K → ℝ) (k : Fin K) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {z | ∀ k' : Fin K, ‖z - x k‖ ^ 2 - φ k ≤ ‖z - x k'‖ ^ 2 - φ k'}

/-- Definitional unfolding of `laguerreCell`. -/
theorem laguerreCell_def {d K : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin d)) (φ : Fin K → ℝ)
    (k : Fin K) :
    laguerreCell x φ k = {z | ∀ k' : Fin K, ‖z - x k‖ ^ 2 - φ k ≤ ‖z - x k'‖ ^ 2 - φ k'} := by
  rfl

/-- At zero potential $\phi = 0$, the Laguerre cell $L_{x_k}(0)$ coincides with the Voronoi cell
$V_{x_k}$. -/
@[simp]
theorem laguerreCell_zero {d K : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    laguerreCell x 0 k = voronoiCell x k := by
  ext z
  simp [laguerreCell_def, voronoiCell_def]

/-- $K$-means quantization distortion
$W_2^2(\sum_{k=1}^K \overline{\mu}(V_{x_k}) \delta_{x_k}, \overline{\mu})$ of the mean measure
$\overline{\mu}$ at centers $x \in (\mathbb{R}^d)^K$ (RHS of Proposition 1). -/
def kMeansQuantizationObj {d N K : ℕ}
    (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    (x : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  wasserstein2Sq
    (∑ k : Fin K, meanMeasure μ (voronoiCell x k) • Measure.dirac (x k))
    (meanMeasure μ)

/-- Definitional unfolding of `kMeansQuantizationObj`. -/
theorem kMeansQuantizationObj_def {d N K : ℕ}
    (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    (x : Fin K → EuclideanSpace ℝ (Fin d)) :
    kMeansQuantizationObj μ x =
      wasserstein2Sq
        (∑ k : Fin K, meanMeasure μ (voronoiCell x k) • Measure.dirac (x k))
        (meanMeasure μ) := by
  rfl

/-- Extended-real $K$-means quantization distortion
$W_2^2(\sum_{k=1}^K \overline{\mu}(V_{x_k}) \delta_{x_k}, \overline{\mu}) \in [0, \infty]$
of the mean measure $\overline{\mu}$ at centers $x \in (\mathbb{R}^d)^K$ (RHS of Proposition 1).
When duplicate centers overlap on cells of positive $\overline{\mu}$-measure, closed Voronoi
cells give total mass $> 1$, so the extended $2$-Wasserstein cost is `∞` rather than collapsing
to `0`. -/
def kMeansQuantizationEObj {d N K : ℕ}
    (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    (x : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  wasserstein2ESq
    (∑ k : Fin K, meanMeasure μ (voronoiCell x k) • Measure.dirac (x k))
    (meanMeasure μ)

/-- Definitional unfolding of `kMeansQuantizationEObj`. -/
theorem kMeansQuantizationEObj_def {d N K : ℕ}
    (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    (x : Fin K → EuclideanSpace ℝ (Fin d)) :
    kMeansQuantizationEObj μ x =
      wasserstein2ESq
        (∑ k : Fin K, meanMeasure μ (voronoiCell x k) • Measure.dirac (x k))
        (meanMeasure μ) := by
  rfl

end BarycenterAndVoronoi

end Papers.arxiv_2407_17329
