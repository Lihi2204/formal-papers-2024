module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alix Jeannerot, Malcolm Egan, and Jean-Marie Gorce, "Exploiting Device Heterogeneity in Grant-Free
Random Access: A Data-Driven Approach", arXiv:2407.18806 (v1), https://arxiv.org/abs/2407.18806v1
(IEEE Transactions on Vehicular Technology, 2024, DOI: 10.1109/TVT.2024.3396825). Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2407_18806/README.md. -/

public import Papers.arxiv_2407_18806.ProjectedInclusion
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import PaperLib.Geometry.RealAlgebraic.VariationalSard
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Semialgebraicity and Finiteness Properties of the Stationary Allocation Set

This module establishes the real-algebraic and topological properties of the stationary allocation
set $\mathcal{S}(P)$ (`stationaryAllocSetDist P`) needed to remove all auxiliary critical-value
assumptions from Theorem 1 (`\label{thrm:convergence}`, Appendix A of `arXiv:2407.18806v1`) and
upgrade convergence on Example 1 to full almost-sure pointwise convergence:

1. **Row-wise Variational Inequality & Semialgebraicity**: Characterizes
   `IsStationaryAllocDist P A` on $\mathcal{H}$ by the finite system of polynomial inequalities
   $\nabla T(\mathbf{A}; P)_{i,k} \le \sum_{k'} A_{i,k'} \nabla T(\mathbf{A}; P)_{i,k'}$
   (`isStationaryAllocDist_iff_row_le`), proving that the coordinate preimage of
   `stationaryAllocSetDist P` in $\mathbb{R}^{N K}$ is semialgebraic
   (`isSemialgebraic_preimage_stationaryAllocSetDist`).
2. **Unconditional Finiteness of Stationary Throughput Values**: Applies
   `RealAlgebraic.finite_image_of_isSemialgebraic_preimage_of_inner_gradient_sub_nonpos` to prove
   unconditionally for every $N, K \in \mathbb{N}$ and every activity distribution $P$ that
   $T(\cdot; P)$ takes only finitely many values on $\mathcal{S}(P)$
   (`finite_expectedThroughputDist_image_stationaryAllocSetDist`).
3. **Pointwise Convergence on Finite Stationary Sets**: Proves that any sequence with vanishing
   step size and vanishing distance to a nonempty finite set $S$ converges pointwise to a single
   element of $S$ (`exists_mem_tendsto_of_finite_of_tendsto_infDist_of_step_zero`).
4. **Finiteness of Example 1's Stationary Set**: Proves that the stationary allocation set
   $\mathcal{S}(\mathbf{p})$ for Example 1 ($N = 3, K = 2$, $\mathbf{p} = [0.3, 0.4, 0.9]$) is
   finite (`finite_stationaryAllocSet_example1`).

## Main declarations

* `Papers.arxiv_2407_18806.allocCoordEquiv`: Continuous linear equivalence between
  $\mathbb{R}^{N K}$ and `AllocMatrix N K`.
* `Papers.arxiv_2407_18806.isStationaryAllocDist_iff_row_le`: Finite row-wise polynomial
  inequality characterization of `IsStationaryAllocDist P A`.
* `Papers.arxiv_2407_18806.isSemialgebraic_preimage_stationaryAllocSetDist`: Semialgebraicity
  of `stationaryAllocSetDist P` in coordinate space $\mathbb{R}^{N K}$.
* `Papers.arxiv_2407_18806.finite_expectedThroughputDist_image_stationaryAllocSetDist`:
  Unconditional finiteness of `expectedThroughputDist P '' stationaryAllocSetDist P`.
* `Papers.arxiv_2407_18806.exists_mem_tendsto_of_finite_of_tendsto_infDist_of_step_zero`:
  Pointwise convergence from vanishing step sizes and vanishing distance to a nonempty finite set.
* `Papers.arxiv_2407_18806.finite_stationaryAllocSet_example1`: Finiteness of the stationary
  allocation set $\mathcal{S}(\mathbf{p})$ for Example 1.

## Source correspondence

* Section IV.C, Theorem 1 and Appendix A:
  `Papers.arxiv_2407_18806.finite_expectedThroughputDist_image_stationaryAllocSetDist`,
  `Papers.arxiv_2407_18806.exists_mem_tendsto_of_finite_of_tendsto_infDist_of_step_zero`.
* Section IV.A, Example 1:
  `Papers.arxiv_2407_18806.finite_stationaryAllocSet_example1`.

## Formalization Notes

None.
-/

public section

open Filter Finset Metric Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2407_18806

/-! ### Coordinate equivalence and polynomial representation of the expected gradient -/

/-- Coordinate linear equivalence from $\mathbb{R}^{N K}$ to `AllocMatrix N K`. -/
private noncomputable def allocCoordLinearEquiv (N K : ℕ) :
    (Fin (N * K) → ℝ) ≃ₗ[ℝ] AllocMatrix N K where
  toFun u := WithLp.toLp 2 fun p : Fin N × Fin K ↦ u (finProdFinEquiv p)
  invFun A m := A (finProdFinEquiv.symm m)
  left_inv u := by
    ext m
    exact congrArg u (finProdFinEquiv.apply_symm_apply m)
  right_inv A := by
    ext p
    exact congrArg A.ofLp (finProdFinEquiv.symm_apply_apply p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Continuous linear equivalence between $\mathbb{R}^{N K}$ and `AllocMatrix N K`. -/
noncomputable def allocCoordEquiv (N K : ℕ) :
    (Fin (N * K) → ℝ) ≃L[ℝ] AllocMatrix N K :=
  (allocCoordLinearEquiv N K).toContinuousLinearEquiv

@[simp]
lemma allocCoordEquiv_apply {N K : ℕ} (u : Fin (N * K) → ℝ) (i : Fin N) (k : Fin K) :
    allocCoordEquiv N K u (i, k) = u (finProdFinEquiv (i, k)) := by
  unfold allocCoordEquiv allocCoordLinearEquiv
  rfl

private noncomputable def otherNoSelectPoly {N K : ℕ} (X : ActivityProfile N)
    (i : Fin N) (k : Fin K) : MvPolynomial (Fin (N * K)) ℝ :=
  ∏ j ∈ Finset.univ.erase i,
    if X j then 1 - MvPolynomial.X (finProdFinEquiv (j, k)) else 1

private lemma eval_otherNoSelectPoly {N K : ℕ} (X : ActivityProfile N) (i : Fin N) (k : Fin K)
    (u : Fin (N * K) → ℝ) :
    MvPolynomial.eval u (otherNoSelectPoly (K := K) X i k) =
      otherNoSelectProb (allocCoordEquiv N K u) X i k := by
  unfold otherNoSelectPoly
  rw [otherNoSelectProb_eq_prod_sub_mul, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  cases h : X j <;> simp [activityIndicator_true, activityIndicator_false, h]

private noncomputable def otherTwoNoSelectPoly {N K : ℕ} (X : ActivityProfile N)
    (n q : Fin N) (k : Fin K) : MvPolynomial (Fin (N * K)) ℝ :=
  ∏ m ∈ (Finset.univ.erase n).erase q,
    if X m then 1 - MvPolynomial.X (finProdFinEquiv (m, k)) else 1

private lemma eval_otherTwoNoSelectPoly {N K : ℕ} (X : ActivityProfile N) (n q : Fin N) (k : Fin K)
    (u : Fin (N * K) → ℝ) :
    MvPolynomial.eval u (otherTwoNoSelectPoly (K := K) X n q k) =
      otherTwoNoSelectProb (allocCoordEquiv N K u) X n q k := by
  unfold otherTwoNoSelectPoly
  rw [otherTwoNoSelectProb_eq_prod_sub_mul, map_prod]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  cases h : X m <;> simp [activityIndicator_true, activityIndicator_false, h]

private noncomputable def deviceGradEstPoly {N K : ℕ} (X : ActivityProfile N)
    (n q : Fin N) (l : Fin K) : MvPolynomial (Fin (N * K)) ℝ :=
  if q = n then
    MvPolynomial.C (activityIndicator X n) * otherNoSelectPoly (K := K) X n l
  else
    -MvPolynomial.C (activityIndicator X n) * MvPolynomial.C (activityIndicator X q) *
      MvPolynomial.X (finProdFinEquiv (n, l)) * otherTwoNoSelectPoly (K := K) X n q l

private lemma eval_deviceGradEstPoly {N K : ℕ} (X : ActivityProfile N) (n q : Fin N) (l : Fin K)
    (u : Fin (N * K) → ℝ) :
    MvPolynomial.eval u (deviceGradEstPoly (K := K) X n q l) =
      deviceGradEst (allocCoordEquiv N K u) X n (q, l) := by
  unfold deviceGradEstPoly
  rw [deviceGradEst_apply]
  split_ifs with h
  · subst h
    simp [eval_otherNoSelectPoly]
  · simp only [map_mul, map_neg, MvPolynomial.eval_C, MvPolynomial.eval_X,
      eval_otherTwoNoSelectPoly, allocCoordEquiv_apply]
    ring

private noncomputable def expectedGradientDistPoly {N K : ℕ} (P : ActivityProfile N → ℝ)
    (q : Fin N) (l : Fin K) : MvPolynomial (Fin (N * K)) ℝ :=
  ∑ X : ActivityProfile N, MvPolynomial.C (P X) * ∑ n : Fin N, deviceGradEstPoly (K := K) X n q l

private lemma eval_expectedGradientDistPoly {N K : ℕ} (P : ActivityProfile N → ℝ)
    (q : Fin N) (l : Fin K) (u : Fin (N * K) → ℝ) :
    MvPolynomial.eval u (expectedGradientDistPoly (K := K) P q l) =
      expectedGradientDist P (allocCoordEquiv N K u) (q, l) := by
  unfold expectedGradientDistPoly
  simp only [expectedGradientDist_def, stochGradEst_def, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul, map_sum, map_mul, MvPolynomial.eval_C, eval_deviceGradEstPoly]

/-! ### Row-wise variational inequality, semialgebraicity, and finite critical values -/

/-- **Row-wise variational inequality characterization of stationarity**: a feasible allocation
$\mathbf{A} \in \mathcal{H}$ is stationary (`IsStationaryAllocDist P A`) if and only if for every
device $i$ and slot $k$, $\nabla T(\mathbf{A}; P)_{i,k} \le \sum_{k'} A_{i,k'}
\nabla T(\mathbf{A}; P)_{i,k'}$. -/
theorem isStationaryAllocDist_iff_row_le {N K : ℕ} (P : ActivityProfile N → ℝ)
    {A : AllocMatrix N K} (hA : A ∈ allocSimplex N K) :
    IsStationaryAllocDist P A ↔
      ∀ i : Fin N, ∀ k : Fin K,
        expectedGradientDist P A (i, k) ≤
          ∑ k' : Fin K, A (i, k') * expectedGradientDist P A (i, k') := by
  rw [isStationaryAllocDist_iff_variational]
  constructor
  · rintro ⟨_, hvi⟩ i k
    let B : AllocMatrix N K :=
      WithLp.toLp 2 fun p : Fin N × Fin K ↦
        if p.1 = i then (if p.2 = k then (1 : ℝ) else 0) else A p
    have hB : B ∈ allocSimplex N K := by
      rw [mem_allocSimplex_iff]
      refine ⟨fun j l ↦ ?_, fun j ↦ ?_⟩
      · change (if j = i then (if l = k then (1 : ℝ) else 0) else A (j, l)) ≥ 0
        split_ifs
        · exact zero_le_one
        · exact le_rfl
        · exact entry_nonneg_of_mem_allocSimplex hA j l
      · change (∑ l : Fin K, if j = i then (if l = k then (1 : ℝ) else 0) else A (j, l)) = 1
        by_cases hji : j = i
        · simp [hji]
        · simp [hji, sum_row_eq_one_of_mem_allocSimplex hA j]
    have hle := hvi B hB
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type] at hle
    have hsum :
        (∑ j : Fin N, ∑ l : Fin K, (B - A) (j, l) * expectedGradientDist P A (j, l)) =
          expectedGradientDist P A (i, k) -
            ∑ l : Fin K, A (i, l) * expectedGradientDist P A (i, l) := by
      rw [Finset.sum_eq_single i]
      · simp only [PiLp.sub_apply]
        have hrow :
            (∑ l : Fin K, (B (i, l) - A (i, l)) * expectedGradientDist P A (i, l)) =
              (∑ l : Fin K, B (i, l) * expectedGradientDist P A (i, l)) -
                ∑ l : Fin K, A (i, l) * expectedGradientDist P A (i, l) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        rw [hrow]
        congr 1
        have hBi : ∀ l : Fin K, B (i, l) = if l = k then (1 : ℝ) else 0 := fun l ↦ by
          change (if i = i then (if l = k then (1 : ℝ) else 0) else A (i, l)) = _
          simp
        simp [hBi]
      · intro j _ hji
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hBj : B (j, l) = A (j, l) := by change (if j = i then _ else A (j, l)) = _; simp [hji]
        simp [PiLp.sub_apply, hBj]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    change (∑ j : Fin N, ∑ l : Fin K, (B - A) (j, l) * expectedGradientDist P A (j, l)) ≤ 0 at hle
    rw [hsum] at hle
    linarith
  · intro hrow
    refine ⟨hA, fun B hB ↦ ?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
    change (∑ i : Fin N, ∑ k : Fin K, (B - A) (i, k) * expectedGradientDist P A (i, k)) ≤ 0
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hsplit :
        (∑ k : Fin K, (B - A) (i, k) * expectedGradientDist P A (i, k)) =
          (∑ k : Fin K, B (i, k) * expectedGradientDist P A (i, k)) -
            ∑ k : Fin K, A (i, k) * expectedGradientDist P A (i, k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by simp [PiLp.sub_apply]; ring
    rw [hsplit]
    have hle :
        (∑ k : Fin K, B (i, k) * expectedGradientDist P A (i, k)) ≤
          ∑ k : Fin K, B (i, k) * (∑ k' : Fin K, A (i, k') * expectedGradientDist P A (i, k')) :=
      Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hrow i k) (entry_nonneg_of_mem_allocSimplex hB i k)
    rw [← Finset.sum_mul, sum_row_eq_one_of_mem_allocSimplex hB i, one_mul] at hle
    linarith

/-- The coordinate preimage of `stationaryAllocSetDist P` under `allocCoordEquiv N K` is a
semialgebraic subset of $\mathbb{R}^{N K}$. -/
theorem isSemialgebraic_preimage_stationaryAllocSetDist (N K : ℕ)
    (P : ActivityProfile N → ℝ) :
    TauCeti.IsSemialgebraic
      (allocCoordEquiv N K ⁻¹' stationaryAllocSetDist (K := K) P) := by
  have heq :
      allocCoordEquiv N K ⁻¹' stationaryAllocSetDist (K := K) P =
        ((⋂ p : Fin N × Fin K,
            {u : Fin (N * K) → ℝ |
              0 ≤ MvPolynomial.eval u (MvPolynomial.X (finProdFinEquiv p))}) ∩
          (⋂ i : Fin N,
            {u : Fin (N * K) → ℝ |
              MvPolynomial.eval u
                (∑ k : Fin K, MvPolynomial.X (finProdFinEquiv (i, k))) =
                MvPolynomial.eval u 1})) ∩
        (⋂ i : Fin N, ⋂ k : Fin K,
          {u : Fin (N * K) → ℝ |
            0 ≤ MvPolynomial.eval u
              ((∑ k' : Fin K,
                  MvPolynomial.X (finProdFinEquiv (i, k')) * expectedGradientDistPoly P i k') -
                expectedGradientDistPoly P i k)}) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      mem_stationaryAllocSetDist_iff, map_sub, map_sum, map_mul, map_one, MvPolynomial.eval_X,
      eval_expectedGradientDistPoly]
    constructor
    · rintro ⟨hA, hstat⟩
      have hrow := (isStationaryAllocDist_iff_row_le P hA).mp hstat
      rw [mem_allocSimplex_iff] at hA
      refine ⟨⟨fun p ↦ hA.1 p.1 p.2, fun i ↦ hA.2 i⟩,
        fun i k ↦ sub_nonneg.mpr (hrow i k)⟩
    · rintro ⟨⟨hnn, hsum⟩, hrow⟩
      have hA : allocCoordEquiv N K u ∈ allocSimplex N K := by
        rw [mem_allocSimplex_iff]
        exact ⟨fun i k ↦ hnn (i, k), fun i ↦ hsum i⟩
      exact ⟨hA, (isStationaryAllocDist_iff_row_le P hA).mpr fun i k ↦ sub_nonneg.mp (hrow i k)⟩
  rw [heq]
  refine ((TauCeti.IsSemialgebraic.iInter fun p ↦ TauCeti.isSemialgebraic_eval_nonneg _).inter
    (TauCeti.IsSemialgebraic.iInter fun i ↦ TauCeti.isSemialgebraic_eval_eq _ 1)).inter
    (TauCeti.IsSemialgebraic.iInter fun i ↦ TauCeti.IsSemialgebraic.iInter fun k ↦
      TauCeti.isSemialgebraic_eval_nonneg _)

/-- **Unconditional finiteness of stationary throughput values**: for every $N, K \in \mathbb{N}$
and every activity distribution $P \colon \{0, 1\}^N \to \mathbb{R}$, the expected throughput
$T(\cdot; P)$ takes only finitely many values on the stationary allocation set
$\mathcal{S}(P)$. -/
theorem finite_expectedThroughputDist_image_stationaryAllocSetDist (N K : ℕ)
    (P : ActivityProfile N → ℝ) :
    (expectedThroughputDist P '' stationaryAllocSetDist (K := K) P).Finite := by
  refine RealAlgebraic.finite_image_of_isSemialgebraic_preimage_of_inner_gradient_sub_nonpos
    (allocCoordEquiv N K) (isSemialgebraic_preimage_stationaryAllocSetDist N K P)
    (fun A _ ↦ hasGradientAt_expectedThroughputDist P A) (fun A hA B hB ↦ ?_)
  exact ((isStationaryAllocDist_iff_variational P A).mp hA.2).2 B hB.1

/-! ### Pointwise convergence to a finite stationary set -/

/-- If $S$ is a nonempty finite subset of a metric space and a sequence $\{x_t\}$ satisfies
$\mathrm{dist}(x_t, S) \to 0$ and $\mathrm{dist}(x_{t+1}, x_t) \to 0$, then $\{x_t\}$ converges
pointwise to some $a \in S$. -/
theorem exists_mem_tendsto_of_finite_of_tendsto_infDist_of_step_zero
    {E : Type*} [PseudoMetricSpace E] {S : Set E} (hS_ne : S.Nonempty) (hS_fin : S.Finite)
    {x : ℕ → E} (hdist : Tendsto (fun t ↦ Metric.infDist (x t) S) atTop (𝓝 0))
    (hstep : Tendsto (fun t ↦ dist (x (t + 1)) (x t)) atTop (𝓝 0)) :
    ∃ a ∈ S, Tendsto x atTop (𝓝 a) := by
  classical
  let F : Finset E := hS_fin.toFinset
  have hF_ne : F.Nonempty := by
    obtain ⟨a, ha⟩ := hS_ne
    exact ⟨a, hS_fin.mem_toFinset.mpr ha⟩
  let pairs : Finset (E × E) := (F ×ˢ F).filter (fun p ↦ 0 < dist p.1 p.2)
  let δ : ℝ := if hp : pairs.Nonempty then (pairs.image fun p ↦ dist p.1 p.2).min' (hp.image _)
    else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hp
    · rw [Finset.lt_min'_iff]
      intro d hd
      obtain ⟨p, hp_mem, rfl⟩ := Finset.mem_image.mp hd
      exact (Finset.mem_filter.mp hp_mem).2
    · exact zero_lt_one
  have hδ_le : ∀ a ∈ F, ∀ b ∈ F, 0 < dist a b → δ ≤ dist a b := by
    intro a ha b hb hpos
    have hmem : (a, b) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hpos⟩
    have hne : pairs.Nonempty := ⟨(a, b), hmem⟩
    have himg : dist a b ∈ pairs.image (fun p ↦ dist p.1 p.2) :=
      Finset.mem_image.mpr ⟨(a, b), hmem, rfl⟩
    simpa only [δ, hne, ↓reduceDIte] using Finset.min'_le _ _ himg
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hdist (δ / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hstep (δ / 3) (by positivity)
  let N₀ : ℕ := max N₁ N₂
  have hinf_lt : ∀ t ≥ N₀, Metric.infDist (x t) S < δ / 3 := fun t ht ↦ by
    have h := hN₁ t ((le_max_left N₁ N₂).trans ht)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at h
  have hstep_lt : ∀ t ≥ N₀, dist (x (t + 1)) (x t) < δ / 3 := fun t ht ↦ by
    have h := hN₂ t ((le_max_right N₁ N₂).trans ht)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h
  have : Nonempty ↑S := hS_ne.to_subtype
  have hex_near : ∀ t ≥ N₀, ∃ a ∈ F, dist (x t) a = Metric.infDist (x t) S := fun t _ ↦ by
    obtain ⟨a, haF, hmin⟩ := Finset.exists_min_image F (fun a ↦ dist (x t) a) hF_ne
    refine ⟨a, haF, le_antisymm ?_ (Metric.infDist_le_dist_of_mem (hS_fin.mem_toFinset.mp haF))⟩
    rw [Metric.infDist_eq_iInf]
    refine le_ciInf fun b ↦ ?_
    exact hmin b.1 (hS_fin.mem_toFinset.mpr b.2)
  obtain ⟨a₀, ha₀F, ha₀_eq⟩ := hex_near N₀ le_rfl
  have hstay : ∀ k : ℕ, dist (x (N₀ + k)) a₀ < δ / 3 := by
    intro k
    induction k with
    | zero =>
      simp only [add_zero]
      rw [ha₀_eq]
      exact hinf_lt N₀ le_rfl
    | succ k ih =>
      obtain ⟨a₁, ha₁F, ha₁_eq⟩ := hex_near (N₀ + (k + 1)) (Nat.le_add_right N₀ _)
      have ha₁_lt : dist (x (N₀ + (k + 1))) a₁ < δ / 3 := by
        rw [ha₁_eq]
        exact hinf_lt _ (Nat.le_add_right N₀ _)
      have hst : dist (x (N₀ + (k + 1))) (x (N₀ + k)) < δ / 3 := by
        simpa [Nat.add_assoc] using hstep_lt (N₀ + k) (Nat.le_add_right N₀ k)
      have hdist_aa : dist a₀ a₁ < δ := by
        calc
          dist a₀ a₁ ≤ dist a₀ (x (N₀ + k)) + dist (x (N₀ + k)) a₁ := dist_triangle _ _ _
          _ ≤ dist a₀ (x (N₀ + k)) +
                (dist (x (N₀ + k)) (x (N₀ + (k + 1))) + dist (x (N₀ + (k + 1))) a₁) := by
              gcongr; exact dist_triangle _ _ _
          _ < δ / 3 + (δ / 3 + δ / 3) := by
              rw [dist_comm a₀ (x (N₀ + k)), dist_comm (x (N₀ + k)) (x (N₀ + (k + 1)))]
              linarith
          _ = δ := by ring
      have hzero : dist a₀ a₁ = 0 := by
        by_contra hne
        have hpos : 0 < dist a₀ a₁ := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
        linarith [hδ_le a₀ ha₀F a₁ ha₁F hpos]
      calc
        dist (x (N₀ + (k + 1))) a₀ ≤ dist (x (N₀ + (k + 1))) a₁ + dist a₁ a₀ :=
          dist_triangle _ _ _
        _ = dist (x (N₀ + (k + 1))) a₁ := by rw [dist_comm a₁ a₀, hzero, add_zero]
        _ < δ / 3 := ha₁_lt
  refine ⟨a₀, hS_fin.mem_toFinset.mp ha₀F, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine hdist.congr' ?_
  filter_upwards [eventually_ge_atTop N₀] with t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨a₁, ha₁F, ha₁_eq⟩ := hex_near (N₀ + k) ht
  have ha₁_lt : dist (x (N₀ + k)) a₁ < δ / 3 := ha₁_eq ▸ hinf_lt _ ht
  have hdist_aa : dist a₀ a₁ < δ := by
    calc
      dist a₀ a₁ ≤ dist a₀ (x (N₀ + k)) + dist (x (N₀ + k)) a₁ := dist_triangle _ _ _
      _ < δ / 3 + δ / 3 := by rw [dist_comm a₀]; linarith [hstay k]
      _ < δ := by linarith
  have hzero : dist a₀ a₁ = 0 := by
    by_contra hne
    have hpos : 0 < dist a₀ a₁ := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
    linarith [hδ_le a₀ ha₀F a₁ ha₁F hpos]
  have heq_dist : dist (x (N₀ + k)) a₀ = dist (x (N₀ + k)) a₁ := by
    apply le_antisymm
    · calc
        dist (x (N₀ + k)) a₀ ≤ dist (x (N₀ + k)) a₁ + dist a₁ a₀ := dist_triangle _ _ _
        _ = dist (x (N₀ + k)) a₁ := by rw [dist_comm a₁ a₀, hzero, add_zero]
    · calc
        dist (x (N₀ + k)) a₁ ≤ dist (x (N₀ + k)) a₀ + dist a₀ a₁ := dist_triangle _ _ _
        _ = dist (x (N₀ + k)) a₀ := by rw [hzero, add_zero]
  rw [heq_dist, ha₁_eq]

/-! ### Finiteness of the stationary set of Example 1 -/

private lemma example1_grad_diff_zero (A : AllocMatrix 3 2) (hA : A ∈ allocSimplex 3 2) :
    expectedGradient example1TrueProb A (0, 0) - expectedGradient example1TrueProb A (0, 1) =
      -(39 * (2 * A (1, 0) - 1) + 189 * (2 * A (2, 0) - 1)) / 500 := by
  have hr1 : A (1, 1) = 1 - A (1, 0) := by
    linarith [show A (1, 0) + A (1, 1) = 1 by
      simpa [Fin.sum_univ_two] using sum_row_eq_one_of_mem_allocSimplex hA 1]
  have hr2 : A (2, 1) = 1 - A (2, 0) := by
    linarith [show A (2, 0) + A (2, 1) = 1 by
      simpa [Fin.sum_univ_two] using sum_row_eq_one_of_mem_allocSimplex hA 2]
  rw [expectedGradient_eq_closedFormGradient, closedFormGradient_apply, closedFormGradient_apply]
  have he0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have he10 : (Finset.univ.erase (1 : Fin 3)).erase 0 = {2} := by decide
  have he20 : (Finset.univ.erase (2 : Fin 3)).erase 0 = {1} := by decide
  simp only [he0, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), he10, he20, Finset.prod_singleton,
    example1TrueProb_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, hr1, hr2]
  ring

private lemma example1_grad_diff_one (A : AllocMatrix 3 2) (hA : A ∈ allocSimplex 3 2) :
    expectedGradient example1TrueProb A (1, 0) - expectedGradient example1TrueProb A (1, 1) =
      -(39 * (2 * A (0, 0) - 1) + 279 * (2 * A (2, 0) - 1)) / 500 := by
  have hr0 : A (0, 1) = 1 - A (0, 0) := by
    linarith [show A (0, 0) + A (0, 1) = 1 by
      simpa [Fin.sum_univ_two] using sum_row_eq_one_of_mem_allocSimplex hA 0]
  have hr2 : A (2, 1) = 1 - A (2, 0) := by
    linarith [show A (2, 0) + A (2, 1) = 1 by
      simpa [Fin.sum_univ_two] using sum_row_eq_one_of_mem_allocSimplex hA 2]
  rw [expectedGradient_eq_closedFormGradient, closedFormGradient_apply, closedFormGradient_apply]
  have he1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have he01 : (Finset.univ.erase (0 : Fin 3)).erase 1 = {2} := by decide
  have he21 : (Finset.univ.erase (2 : Fin 3)).erase 1 = {0} := by decide
  simp only [he1, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), he01, he21, Finset.prod_singleton,
    example1TrueProb_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, hr0, hr2]
  ring

private lemma example1_grad_diff_two (A : AllocMatrix 3 2) (hA : A ∈ allocSimplex 3 2) :
    expectedGradient example1TrueProb A (2, 0) - expectedGradient example1TrueProb A (2, 1) =
      -(189 * (2 * A (0, 0) - 1) + 279 * (2 * A (1, 0) - 1)) / 500 := by
  have hr0 : A (0, 1) = 1 - A (0, 0) := by
    linarith [show A (0, 0) + A (0, 1) = 1 by
      simpa [Fin.sum_univ_two] using sum_row_eq_one_of_mem_allocSimplex hA 0]
  have hr1 : A (1, 1) = 1 - A (1, 0) := by
    linarith [show A (1, 0) + A (1, 1) = 1 by
      simpa [Fin.sum_univ_two] using sum_row_eq_one_of_mem_allocSimplex hA 1]
  rw [expectedGradient_eq_closedFormGradient, closedFormGradient_apply, closedFormGradient_apply]
  have he2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  have he02 : (Finset.univ.erase (0 : Fin 3)).erase 2 = {1} := by decide
  have he12 : (Finset.univ.erase (1 : Fin 3)).erase 2 = {0} := by decide
  simp only [he2, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), he02, he12, Finset.prod_singleton,
    example1TrueProb_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, hr0, hr1]
  ring

private lemma row_stationary_dichotomy {N : ℕ} {P : ActivityProfile N → ℝ}
    {A : AllocMatrix N 2} (hA : A ∈ allocSimplex N 2) (hstat : IsStationaryAllocDist P A)
    (i : Fin N) :
    2 * A (i, 0) - 1 = 1 ∨ 2 * A (i, 0) - 1 = -1 ∨
      expectedGradientDist P A (i, 0) - expectedGradientDist P A (i, 1) = 0 := by
  have hrow := (isStationaryAllocDist_iff_row_le P hA).mp hstat i
  have hr0 := hrow 0
  have hr1 := hrow 1
  rw [Fin.sum_univ_two] at hr0 hr1
  have hsum : A (i, 0) + A (i, 1) = 1 := by
    simpa [Fin.sum_univ_two] using sum_row_eq_one_of_mem_allocSimplex hA i
  have h0_nn : 0 ≤ A (i, 0) := entry_nonneg_of_mem_allocSimplex hA i 0
  have h1_nn : 0 ≤ A (i, 1) := entry_nonneg_of_mem_allocSimplex hA i 1
  by_cases h1 : A (i, 1) = 0
  · left; linarith
  · by_cases h0 : A (i, 0) = 0
    · right; left; linarith
    · right; right
      have h0_pos : 0 < A (i, 0) := lt_of_le_of_ne h0_nn (Ne.symm h0)
      have h1_pos : 0 < A (i, 1) := lt_of_le_of_ne h1_nn (Ne.symm h1)
      have hmul0 : A (i, 1) * (expectedGradientDist P A (i, 0) -
          expectedGradientDist P A (i, 1)) ≤ 0 := by
        have hsub : A (i, 0) = 1 - A (i, 1) := by linarith
        rw [hsub] at hr0
        linarith
      have hmul1 : A (i, 0) * (expectedGradientDist P A (i, 1) -
          expectedGradientDist P A (i, 0)) ≤ 0 := by
        have hsub : A (i, 1) = 1 - A (i, 0) := by linarith
        rw [hsub] at hr1
        linarith
      have hle : expectedGradientDist P A (i, 0) - expectedGradientDist P A (i, 1) ≤ 0 :=
        nonpos_of_mul_nonpos_right hmul0 h1_pos
      have hge : 0 ≤ expectedGradientDist P A (i, 0) - expectedGradientDist P A (i, 1) := by
        have := nonpos_of_mul_nonpos_right hmul1 h0_pos
        linarith
      exact le_antisymm hle hge

/-- **Finiteness of the stationary set in Example 1**: for the $N = 3, K = 2$ heterogeneous network
$\mathbf{p} = [0.3, 0.4, 0.9]$ of Example 1, the first-order
stationary set `stationaryAllocSet (K := 2) example1TrueProb` is finite. -/
theorem finite_stationaryAllocSet_example1 :
    (stationaryAllocSet (K := 2) example1TrueProb).Finite := by
  let toTriple : AllocMatrix 3 2 → ℝ × ℝ × ℝ :=
    fun A ↦ (2 * A (0, 0) - 1, 2 * A (1, 0) - 1, 2 * A (2, 0) - 1)
  have hinj : Set.InjOn toTriple (stationaryAllocSet (K := 2) example1TrueProb) := by
    intro A hA B hB hEq
    have h0 : A (0, 0) = B (0, 0) := by
      have := congrArg Prod.fst hEq; dsimp [toTriple] at this; linarith
    have h1 : A (1, 0) = B (1, 0) := by
      have := congrArg (fun p ↦ p.2.1) hEq; dsimp [toTriple] at this; linarith
    have h2 : A (2, 0) = B (2, 0) := by
      have := congrArg (fun p ↦ p.2.2) hEq; dsimp [toTriple] at this; linarith
    ext ⟨i, k⟩
    have hAi := sum_row_eq_one_of_mem_allocSimplex hA.1 i
    have hBi := sum_row_eq_one_of_mem_allocSimplex hB.1 i
    rw [Fin.sum_univ_two] at hAi hBi
    fin_cases i <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hAi hBi ⊢ <;>
      linarith
  let C : Set (ℝ × ℝ × ℝ) :=
    {(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1),
     (-1, 1, 1), (-1, 1, -1), (-1, -1, 1), (-1, -1, -1),
     (0, 0, 0), (1, -21 / 31, -13 / 93), (-1, 21 / 31, 13 / 93)}
  have hC_fin : C.Finite := by
    simp only [C]
    repeat (first | exact Set.finite_singleton _ | apply Set.Finite.insert)
  refine Set.Finite.of_finite_image (hC_fin.subset ?_) hinj
  rintro _ ⟨A, ⟨hA, hstat⟩, rfl⟩
  have hu0_lo : -1 ≤ 2 * A (0, 0) - 1 := by linarith [entry_nonneg_of_mem_allocSimplex hA 0 0]
  have hu0_hi : 2 * A (0, 0) - 1 ≤ 1 := by linarith [entry_le_one_of_mem_allocSimplex hA 0 0]
  have hu1_lo : -1 ≤ 2 * A (1, 0) - 1 := by linarith [entry_nonneg_of_mem_allocSimplex hA 1 0]
  have hu1_hi : 2 * A (1, 0) - 1 ≤ 1 := by linarith [entry_le_one_of_mem_allocSimplex hA 1 0]
  have hu2_lo : -1 ≤ 2 * A (2, 0) - 1 := by linarith [entry_nonneg_of_mem_allocSimplex hA 2 0]
  have hu2_hi : 2 * A (2, 0) - 1 ≤ 1 := by linarith [entry_le_one_of_mem_allocSimplex hA 2 0]
  have hd0 := row_stationary_dichotomy hA hstat 0
  have hd1 := row_stationary_dichotomy hA hstat 1
  have hd2 := row_stationary_dichotomy hA hstat 2
  change _ ∨ _ ∨ expectedGradient example1TrueProb A (0, 0) -
    expectedGradient example1TrueProb A (0, 1) = 0 at hd0
  change _ ∨ _ ∨ expectedGradient example1TrueProb A (1, 0) -
    expectedGradient example1TrueProb A (1, 1) = 0 at hd1
  change _ ∨ _ ∨ expectedGradient example1TrueProb A (2, 0) -
    expectedGradient example1TrueProb A (2, 1) = 0 at hd2
  rw [example1_grad_diff_zero A hA] at hd0
  rw [example1_grad_diff_one A hA] at hd1
  rw [example1_grad_diff_two A hA] at hd2
  set u0 : ℝ := 2 * A (0, 0) - 1
  set u1 : ℝ := 2 * A (1, 0) - 1
  set u2 : ℝ := 2 * A (2, 0) - 1
  change (u0, u1, u2) ∈ C
  simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  rcases hd0 with h0 | h0 | h0 <;> rcases hd1 with h1 | h1 | h1 <;> rcases hd2 with h2 | h2 | h2
  all_goals first
    | (exfalso; linarith)
    | (left; refine ⟨by linarith, by linarith, by linarith⟩)
    | (right; left; refine ⟨by linarith, by linarith, by linarith⟩)
    | (right; right; left; refine ⟨by linarith, by linarith, by linarith⟩)
    | (right; right; right; left; refine ⟨by linarith, by linarith, by linarith⟩)
    | (right; right; right; right; left; refine ⟨by linarith, by linarith, by linarith⟩)
    | (right; right; right; right; right; left; refine ⟨by linarith, by linarith, by linarith⟩)
    | (right; right; right; right; right; right; left;
        refine ⟨by linarith, by linarith, by linarith⟩)
    | (right; right; right; right; right; right; right; left;
        refine ⟨by linarith, by linarith, by linarith⟩)
    | (right; right; right; right; right; right; right; right; left;
        refine ⟨by linarith, by linarith, by linarith⟩)
    | (right; right; right; right; right; right; right; right; right; left;
        refine ⟨by linarith, by linarith, by linarith⟩)
    | (right; right; right; right; right; right; right; right; right; right;
        refine ⟨by linarith, by linarith, by linarith⟩)

end Papers.arxiv_2407_18806
