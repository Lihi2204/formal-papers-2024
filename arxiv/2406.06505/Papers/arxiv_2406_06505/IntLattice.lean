/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Biagi, Fabio Punzo,
   "Phragm\`en-Lindel\"of type theorems for elliptic equations on infinite graphs",
   arXiv:2406.06505, https://arxiv.org/abs/2406.06505, DOI:
   https://doi.org/10.1007/s11118-025-10259-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06505.PhragmenLindelof
public import Papers.arxiv_2406_06505.Nonuniqueness
public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Phragmèn–Lindelöf Principles, Uniqueness, and Non-Uniqueness on the Integer Lattice $\mathbb{Z}^n$

Formalization of Section 3.3 and Section 6 of arXiv:2406.06505 (*Phragmèn-Lindelöf type theorems
for elliptic equations on infinite graphs* by Stefano Biagi and Fabio Punzo) under standard Lean
axioms:
- **Integer lattice graph & Euclidean norm/metric** (Section 3.3, lines 648–659):
  `SimpleGraph.intLatticeGraph`, `latticeWeight`, `latticeMeasure`, `latticeNorm`,
  `latticeEuclideanMetric`, local finiteness, connectedness, `infinite_intLattice`, and
  `weightedGraphLaplacian_lattice`.
- **Weak spherical symmetry dichotomy** (Remark 3.9, line 661):
  `isWeaklySymmetric_lattice_one_singleton_zero`, `not_isWeaklySymmetric_lattice_one_pair`, and
  `not_isWeaklySymmetric_lattice`.
- **Euclidean subsolution/supersolution barriers** (Section 6.1, Lemmas `\ref{lem1z}`–
  `\ref{lem3z}`): `lattice_power_subsol`, `lattice_log_subsol`, and `lattice_inv_power_supersol`.
- **Main lattice theorems & corollary** (Section 3.3 Theorems `\ref{teo1z}`, `\ref{teo2z}`,
  Corollary `\ref{cor4}`, proved in Section 6.2): `latticeZRadial`, `phragmen_lindelof_lattice`,
  `uniqueness_lattice`, `optimality_lattice`, and intended-domain non-vacuity witnesses.

## References

- Stefano Biagi and Fabio Punzo, *Phragmèn-Lindelöf type theorems for elliptic equations on
  infinite graphs*, arXiv:2406.06505 (2024).
-/

public section

namespace Papers.arxiv_2406_06505

open WeightedGraph
open Combinatorics.Grid

section LatticeGraphAndMetric

/-- Unit nearest-neighbor edge weight on $\mathbb{Z}^n$ induced by `SimpleGraph.intLatticeGraph`. -/
@[expose] noncomputable def latticeWeight (n : ℕ) : (Fin n → ℤ) → (Fin n → ℤ) → ℝ :=
  simpleGraphWeight (SimpleGraph.intLatticeGraph n)

/-- Definitional unfolding of `latticeWeight`. -/
lemma latticeWeight_def (n : ℕ) :
    latticeWeight n = simpleGraphWeight (SimpleGraph.intLatticeGraph n) := rfl

/-- Constant vertex degree measure $\mu(x) = 2n$ on $\mathbb{Z}^n$. -/
@[expose] def latticeMeasure (n : ℕ) : (Fin n → ℤ) → ℝ := fun _ ↦ (2 * n : ℝ)

/-- Definitional unfolding of `latticeMeasure`. -/
lemma latticeMeasure_def (n : ℕ) (x : Fin n → ℤ) : latticeMeasure n x = (2 * n : ℝ) := rfl

/-- Pointwise evaluation of `latticeMeasure`. -/
@[simp] lemma latticeMeasure_apply (n : ℕ) (x : Fin n → ℤ) : latticeMeasure n x = (2 * n : ℝ) := rfl

/-- Canonical embedding of $\mathbb{Z}^n$ into `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def latticeToEuclidean (n : ℕ) (x : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k ↦ (x k : ℝ))

/-- Injectivity of `latticeToEuclidean`. -/
theorem latticeToEuclidean_injective (n : ℕ) : Function.Injective (latticeToEuclidean n) :=
  fun _ _ h ↦ funext fun k ↦ Int.cast_inj.mp (congr_fun (congr_arg WithLp.ofLp h) k)

/-- Euclidean metric space structure on $\mathbb{Z}^n$ induced from `EuclideanSpace ℝ (Fin n)`. -/
@[instance_reducible] noncomputable def latticeEuclideanMetric (n : ℕ) : MetricSpace (Fin n → ℤ) :=
  MetricSpace.induced (latticeToEuclidean n) (latticeToEuclidean_injective n) inferInstance

/-- Explicit Euclidean norm $|x| = \|x\|_2$ on $\mathbb{Z}^n$ via `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def latticeNorm (n : ℕ) (x : Fin n → ℤ) : ℝ := ‖latticeToEuclidean n x‖

/-- Definitional unfolding of `latticeNorm`. -/
lemma latticeNorm_def (n : ℕ) (x : Fin n → ℤ) : latticeNorm n x = ‖latticeToEuclidean n x‖ := rfl

/-- Nonnegativity of `latticeNorm`. -/
lemma latticeNorm_nonneg (n : ℕ) (x : Fin n → ℤ) : 0 ≤ latticeNorm n x := norm_nonneg _

/-- `latticeNorm` vanishes at `0`. -/
@[simp] lemma latticeNorm_zero (n : ℕ) : latticeNorm n 0 = 0 := by
  have h0 : latticeToEuclidean n 0 = 0 := by ext; simp [latticeToEuclidean]
  rw [latticeNorm_def, h0, norm_zero]

/-- `latticeNorm n x` equals the distance from `x` to `0` in `latticeEuclideanMetric n`. -/
lemma latticeNorm_eq_dist (n : ℕ) (x : Fin n → ℤ) :
    latticeNorm n x = (latticeEuclideanMetric n).dist x 0 := by
  change ‖latticeToEuclidean n x‖ = dist (latticeToEuclidean n x) (latticeToEuclidean n 0)
  have h0 : latticeToEuclidean n 0 = 0 := by ext; simp [latticeToEuclidean]
  rw [h0, dist_zero_right]

/-- Euclidean distance formula on $\mathbb{Z}^n$:
$|x - y| = \left(\sum_{k=1}^n |x_k - y_k|^2\right)^{1/2}$. -/
theorem dist_latticeEuclideanMetric (n : ℕ) (x y : Fin n → ℤ) :
    (latticeEuclideanMetric n).dist x y = Real.sqrt (∑ k : Fin n, ((x k : ℝ) - (y k : ℝ)) ^ 2) := by
  change dist (latticeToEuclidean n x) (latticeToEuclidean n y) = _
  rw [EuclideanSpace.dist_eq]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [latticeToEuclidean, Real.dist_eq]

/-- Squared Euclidean norm on $\mathbb{Z}^n$: $|x|^2 = \sum_{k=1}^n x_k^2$. -/
theorem latticeNorm_sq_eq_sum (n : ℕ) (x : Fin n → ℤ) :
    latticeNorm n x ^ 2 = ∑ k : Fin n, (x k : ℝ) ^ 2 := by
  rw [latticeNorm_eq_dist, dist_latticeEuclideanMetric,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Squared Euclidean distance from the origin on $\mathbb{Z}^n$:
$|x|^2 = \sum_{k=1}^n x_k^2$. -/
theorem dist_zero_sq_latticeEuclideanMetric (n : ℕ) (x : Fin n → ℤ) :
    (latticeEuclideanMetric n).dist x 0 ^ 2 = ∑ k : Fin n, (x k : ℝ) ^ 2 := by
  rw [← latticeNorm_eq_dist, latticeNorm_sq_eq_sum]

/-- Every Euclidean open ball in $\mathbb{Z}^n$ is finite. -/
theorem finite_ball_latticeEuclideanMetric (n : ℕ) (x₀ : Fin n → ℤ) (R : ℝ) :
    (@Metric.ball (Fin n → ℤ) (latticeEuclideanMetric n).toPseudoMetricSpace x₀ R).Finite := by
  let M : ℤ := ⌈max R 0⌉₊
  let box : Finset (Fin n → ℤ) := Fintype.piFinset fun k ↦ Finset.Icc (x₀ k - M) (x₀ k + M)
  refine box.finite_toSet.subset fun x hx ↦ ?_
  rw [@Metric.mem_ball (Fin n → ℤ) (latticeEuclideanMetric n).toPseudoMetricSpace] at hx
  rw [Finset.mem_coe, Fintype.mem_piFinset]; intro k; rw [Finset.mem_Icc]
  have hsq : ((x k : ℝ) - (x₀ k : ℝ)) ^ 2 ≤ (latticeEuclideanMetric n).dist x x₀ ^ 2 := by
    rw [dist_latticeEuclideanMetric, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.single_le_sum (f := fun i : Fin n ↦ ((x i : ℝ) - (x₀ i : ℝ)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have hdist_nn : 0 ≤ (latticeEuclideanMetric n).dist x x₀ :=
    @dist_nonneg (Fin n → ℤ) (latticeEuclideanMetric n).toPseudoMetricSpace _ _
  have habs : |(x k : ℝ) - (x₀ k : ℝ)| ≤ (M : ℝ) := by
    have h1 : |(x k : ℝ) - (x₀ k : ℝ)| ≤ (latticeEuclideanMetric n).dist x x₀ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hdist_nn]; exact Real.sqrt_le_sqrt hsq
    have h2 : max R 0 ≤ (M : ℝ) := by dsimp only [M]; exact_mod_cast Nat.le_ceil (max R 0)
    have h3 : (latticeEuclideanMetric n).dist x x₀ ≤ max R 0 := le_max_of_le_left hx.le
    linarith
  rcases abs_le.mp habs with ⟨hlo, hhi⟩
  exact ⟨by exact_mod_cast show (x₀ k : ℝ) - (M : ℝ) ≤ (x k : ℝ) by linarith,
    by exact_mod_cast show (x k : ℝ) ≤ (x₀ k : ℝ) + (M : ℝ) by linarith⟩

/-- `latticeWeight n` satisfies `IsGraphWeight`. -/
theorem isGraphWeight_latticeWeight (n : ℕ) : IsGraphWeight (latticeWeight n) :=
  isGraphWeight_simpleGraphWeight (SimpleGraph.intLatticeGraph n)

/-- `latticeWeight n` is locally finite at every vertex. -/
theorem locallyFinite_latticeWeight (n : ℕ) (x : Fin n → ℤ) :
    {y | 0 < latticeWeight n x y}.Finite := by
  refine ((SimpleGraph.intLatticeGraph n).neighborFinset x).finite_toSet.subset fun y hy ↦ ?_
  rw [Set.mem_ofPred_eq] at hy; by_contra hnot
  rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hnot
  rw [latticeWeight_def, simpleGraphWeight_of_not_adj hnot] at hy; exact lt_irrefl 0 hy

/-- The support graph of `latticeWeight n` is connected for all `n : ℕ`. -/
theorem connected_supportGraph_latticeWeight (n : ℕ) :
    (supportGraph (latticeWeight n) (isGraphWeight_latticeWeight n)).Connected :=
  (supportGraph_simpleGraphWeight (SimpleGraph.intLatticeGraph n)).symm ▸
    SimpleGraph.connected_intLatticeGraph n

/-- Strict positivity of `latticeMeasure n` for `1 ≤ n`. -/
theorem pos_latticeMeasure {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℤ) : 0 < latticeMeasure n x := by
  rw [latticeMeasure_apply]; have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); linarith

/-- `Fin n → ℤ` is infinite for `1 ≤ n`. -/
theorem infinite_intLattice {n : ℕ} (hn : 1 ≤ n) : Infinite (Fin n → ℤ) :=
  Infinite.of_injective (fun m : ℤ ↦ fun _ : Fin n ↦ m) fun _ _ h ↦ congr_fun h ⟨0, by omega⟩

private lemma add_intAxisPoint_one_eq_update {n : ℕ} (x : Fin n → ℤ) (k : Fin n) :
    x + intAxisPoint n k 1 = Function.update x k (x k + 1) := by
  ext i; by_cases hik : i = k <;> simp [hik]

private lemma sub_intAxisPoint_one_eq_update {n : ℕ} (x : Fin n → ℤ) (k : Fin n) :
    x - intAxisPoint n k 1 = Function.update x k (x k - 1) := by
  ext i; by_cases hik : i = k <;> simp [hik]

private lemma intLatticeGraph_adj_update_add_one {n : ℕ} (x : Fin n → ℤ) (k : Fin n) :
    (SimpleGraph.intLatticeGraph n).Adj x (Function.update x k (x k + 1)) := by
  rw [← add_intAxisPoint_one_eq_update, ← SimpleGraph.mem_intLatticeNeighbors,
    SimpleGraph.intLatticeNeighbors_def]
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

private lemma intLatticeGraph_adj_update_sub_one {n : ℕ} (x : Fin n → ℤ) (k : Fin n) :
    (SimpleGraph.intLatticeGraph n).Adj x (Function.update x k (x k - 1)) := by
  rw [← sub_intAxisPoint_one_eq_update, ← SimpleGraph.mem_intLatticeNeighbors,
    SimpleGraph.intLatticeNeighbors_def]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

private lemma lattice_neighbor_sum {n : ℕ} (x : Fin n → ℤ) (g : (Fin n → ℤ) → ℝ) :
    ∑ y ∈ SimpleGraph.intLatticeNeighbors x, g y =
      ∑ k : Fin n, (g (Function.update x k (x k + 1)) + g (Function.update x k (x k - 1))) := by
  let sPlus : Finset (Fin n → ℤ) :=
    Finset.univ.image fun k : Fin n ↦ Function.update x k (x k + 1)
  let sMinus : Finset (Fin n → ℤ) :=
    Finset.univ.image fun k : Fin n ↦ Function.update x k (x k - 1)
  have hset : SimpleGraph.intLatticeNeighbors x = sPlus ∪ sMinus := by
    rw [SimpleGraph.intLatticeNeighbors_def]
    simp only [add_intAxisPoint_one_eq_update, sub_intAxisPoint_one_eq_update, sPlus, sMinus]
  have hdisj : Disjoint sPlus sMinus := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    rcases Finset.mem_image.mp hy1 with ⟨k, _, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨j, _, hj⟩
    by_cases hkj : k = j
    · subst hkj; have hv := congr_fun hj k; simp only [Function.update_self] at hv; omega
    · have hv := congr_fun hj k
      simp only [Function.update_self, Function.update_of_ne hkj] at hv; omega
  have hinj : ∀ s : ℤ, s ≠ 0 → Set.InjOn (fun k : Fin n ↦ Function.update x k (x k + s))
      (Finset.univ : Finset (Fin n)) := fun s hs k _ j _ hkj ↦ by
    by_contra hne; have hv := congr_fun hkj k
    simp only [Function.update_self, Function.update_of_ne hne] at hv; omega
  rw [hset, Finset.sum_union hdisj, Finset.sum_image (hinj 1 (by omega)),
    Finset.sum_image (by simpa [sub_eq_add_neg] using hinj (-1) (by omega)),
    ← Finset.sum_add_distrib]

/-- Coordinate-difference expansion of the graph Laplacian on $\mathbb{Z}^n$:
$\Delta f(x) = \frac{1}{2n} \sum_{k=1}^n \big([f(x + e_k) - f(x)] + [f(x - e_k) - f(x)]\big)$. -/
theorem weightedGraphLaplacian_lattice {n : ℕ} (_hn : 1 ≤ n) (f : (Fin n → ℤ) → ℝ)
    (x : Fin n → ℤ) :
    weightedGraphLaplacian (latticeWeight n) (latticeMeasure n) f x =
      (1 / (2 * n : ℝ)) *
        ∑ k : Fin n, ((f (Function.update x k (x k + 1)) - f x) +
          (f (Function.update x k (x k - 1)) - f x)) := by
  rw [weightedGraphLaplacian_eq_neighborFinset_sum (isGraphWeight_latticeWeight n)
    (supportGraph_simpleGraphWeight (SimpleGraph.intLatticeGraph n)).symm,
    SimpleGraph.intLatticeGraph_neighborFinset, latticeMeasure_apply, one_div]
  congr 1
  have hterm : ∑ y ∈ SimpleGraph.intLatticeNeighbors x, latticeWeight n x y * (f y - f x) =
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, (f y - f x) := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [latticeWeight_def, simpleGraphWeight_of_adj (SimpleGraph.mem_intLatticeNeighbors.mp hy),
      one_mul]
  rw [hterm, lattice_neighbor_sum]

end LatticeGraphAndMetric

section WeakSymmetry

/-- Combinatorial distance on `SimpleGraph.intLatticeGraph n` from `0` equals the $\ell^1$ norm
`Combinatorics.Grid.intL1Norm x`. -/
theorem distToSet_latticeWeight_singleton_zero (n : ℕ) (x : Fin n → ℤ) :
    distToSet (latticeWeight n) (isGraphWeight_latticeWeight n) x {0} =
      intL1Norm x := by
  have hconn := connected_supportGraph_latticeWeight n
  have hsupp : supportGraph (latticeWeight n) (isGraphWeight_latticeWeight n) =
      SimpleGraph.intLatticeGraph n :=
    supportGraph_simpleGraphWeight (SimpleGraph.intLatticeGraph n)
  obtain ⟨y, hy, heq⟩ := exists_mem_combDist_eq_distToSet hconn (Set.singleton_nonempty 0) x
  rw [Set.mem_singleton_iff] at hy; subst hy; rw [← heq, combDist_def, hsupp,
    SimpleGraph.intLatticeGraph_dist_eq_intL1Dist, intL1Dist_zero_right]

private lemma intL1Norm_update {n : ℕ} (z : Fin n → ℤ) (k : Fin n) (c : ℤ) :
    intL1Norm (Function.update z k c) = intL1Norm z - (z k).natAbs + c.natAbs := by
  simp only [intL1Norm_def]
  have h1 := Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ (z i).natAbs) (Finset.mem_univ k)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun i : Fin n ↦ (Function.update z k c i).natAbs) (Finset.mem_univ k)
  have herase : ∑ i ∈ Finset.univ.erase k, (Function.update z k c i).natAbs =
      ∑ i ∈ Finset.univ.erase k, (z i).natAbs :=
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [Function.update_self] at h2; omega

private lemma distToSet_lattice_update (n : ℕ) (z : Fin n → ℤ) (k : Fin n) (c : ℤ) :
    distToSet (latticeWeight n) (isGraphWeight_latticeWeight n) (Function.update z k c) {0} =
      distToSet (latticeWeight n) (isGraphWeight_latticeWeight n) z {0} -
        (z k).natAbs + c.natAbs := by
  rw [distToSet_latticeWeight_singleton_zero, intL1Norm_update,
    ← distToSet_latticeWeight_singleton_zero]

private lemma lattice_sphere_indicator_sum (n : ℕ) (Ω : Set (Fin n → ℤ)) (z : Fin n → ℤ) (r : ℕ) :
    (∑' w, (combSphere (latticeWeight n) (isGraphWeight_latticeWeight n) Ω r).indicator
        (latticeWeight n z) w) =
      ∑ k : Fin n,
        ((if distToSet (latticeWeight n) (isGraphWeight_latticeWeight n)
              (Function.update z k (z k + 1)) Ω = r then (1 : ℝ) else 0) +
         (if distToSet (latticeWeight n) (isGraphWeight_latticeWeight n)
              (Function.update z k (z k - 1)) Ω = r then (1 : ℝ) else 0)) := by
  let hω := isGraphWeight_latticeWeight n
  let S := combSphere (latticeWeight n) hω Ω r
  rw [tsum_eq_sum (s := SimpleGraph.intLatticeNeighbors z) (fun w hw ↦ by
    by_cases hwS : w ∈ S
    · rw [Set.indicator_of_mem hwS, latticeWeight_def, simpleGraphWeight_of_not_adj]
      exact fun hadj ↦ hw (SimpleGraph.mem_intLatticeNeighbors.mpr hadj)
    · rw [Set.indicator_of_notMem hwS]), lattice_neighbor_sum]
  have hind : ∀ w : Fin n → ℤ, latticeWeight n z w = 1 →
      S.indicator (latticeWeight n z) w =
        if distToSet (latticeWeight n) hω w Ω = r then (1 : ℝ) else 0 := fun w hw ↦ by
    by_cases hm : w ∈ S
    · rw [Set.indicator_of_mem hm, hw]; simp only [mem_combSphere_iff.mp hm, reduceIte]
    · have hnot : ¬ (distToSet (latticeWeight n) hω w Ω = r) :=
        fun h ↦ hm (mem_combSphere_iff.mpr h)
      rw [Set.indicator_of_notMem hm]; simp only [hnot, reduceIte]
  refine Finset.sum_congr rfl fun k _ ↦ by
    rw [hind _ (simpleGraphWeight_of_adj (intLatticeGraph_adj_update_add_one z k)),
      hind _ (simpleGraphWeight_of_adj (intLatticeGraph_adj_update_sub_one z k))]

private lemma outerDegree_lattice_eq (n : ℕ) (Ω : Set (Fin n → ℤ)) (z : Fin n → ℤ) :
    outerDegree (latticeWeight n) (isGraphWeight_latticeWeight n) (latticeMeasure n) Ω z =
      (1 / (2 * n : ℝ)) * ∑ k : Fin n,
        ((if distToSet (latticeWeight n) (isGraphWeight_latticeWeight n)
              (Function.update z k (z k + 1)) Ω =
            distToSet (latticeWeight n) (isGraphWeight_latticeWeight n) z Ω + 1
          then (1 : ℝ) else 0) +
         (if distToSet (latticeWeight n) (isGraphWeight_latticeWeight n)
              (Function.update z k (z k - 1)) Ω =
            distToSet (latticeWeight n) (isGraphWeight_latticeWeight n) z Ω + 1
          then (1 : ℝ) else 0)) := by
  rw [outerDegree_def, latticeMeasure_apply, one_div, lattice_sphere_indicator_sum]

private lemma innerDegree_lattice_eq (n : ℕ) (Ω : Set (Fin n → ℤ)) {z : Fin n → ℤ}
    (hz : 1 ≤ distToSet (latticeWeight n) (isGraphWeight_latticeWeight n) z Ω) :
    innerDegree (latticeWeight n) (isGraphWeight_latticeWeight n) (latticeMeasure n) Ω z =
      (1 / (2 * n : ℝ)) * ∑ k : Fin n,
        ((if distToSet (latticeWeight n) (isGraphWeight_latticeWeight n)
              (Function.update z k (z k + 1)) Ω =
            distToSet (latticeWeight n) (isGraphWeight_latticeWeight n) z Ω - 1
          then (1 : ℝ) else 0) +
         (if distToSet (latticeWeight n) (isGraphWeight_latticeWeight n)
              (Function.update z k (z k - 1)) Ω =
            distToSet (latticeWeight n) (isGraphWeight_latticeWeight n) z Ω - 1
          then (1 : ℝ) else 0)) := by
  rw [innerDegree_of_one_le_distToSet hz, latticeMeasure_apply, one_div,
    lattice_sphere_indicator_sum]

/-- For $n = 1$, $(\mathbb{Z}^1, \omega, \mu)$ is weakly spherically symmetric with respect to
$\{0\}$: every vertex $x \ne 0$ has outer degree $1/2$ and inner degree $1/2$. -/
theorem isWeaklySymmetric_lattice_one_singleton_zero :
    IsWeaklySymmetric (latticeWeight 1) (isGraphWeight_latticeWeight 1)
      (latticeMeasure 1) {0} := by
  have houter : ∀ z : Fin 1 → ℤ,
      1 ≤ distToSet (latticeWeight 1) (isGraphWeight_latticeWeight 1) z {0} →
      outerDegree (latticeWeight 1) (isGraphWeight_latticeWeight 1)
        (latticeMeasure 1) {0} z = 1 / 2 := by
    intro z hz
    rw [outerDegree_lattice_eq, Fin.sum_univ_one]
    simp only [distToSet_latticeWeight_singleton_zero, intL1Norm_def, Fin.sum_univ_one,
      Function.update_self] at hz ⊢
    by_cases hneg : z 0 < 0
    · have hp : (z 0 + 1).natAbs ≠ (z 0).natAbs + 1 := by omega
      have hm : (z 0 - 1).natAbs = (z 0).natAbs + 1 := by omega
      simp only [hp, hm, reduceIte]; norm_num
    · have hp : (z 0 + 1).natAbs = (z 0).natAbs + 1 := by omega
      have hm : (z 0 - 1).natAbs ≠ (z 0).natAbs + 1 := by omega
      simp only [hp, hm, reduceIte]; norm_num
  have hinner : ∀ z : Fin 1 → ℤ,
      1 ≤ distToSet (latticeWeight 1) (isGraphWeight_latticeWeight 1) z {0} →
      innerDegree (latticeWeight 1) (isGraphWeight_latticeWeight 1)
        (latticeMeasure 1) {0} z = 1 / 2 := by
    intro z hz
    rw [innerDegree_lattice_eq 1 {0} hz, Fin.sum_univ_one]
    simp only [distToSet_latticeWeight_singleton_zero, intL1Norm_def, Fin.sum_univ_one,
      Function.update_self] at hz ⊢
    by_cases hneg : z 0 < 0
    · have hp : (z 0 + 1).natAbs = (z 0).natAbs - 1 := by omega
      have hm : (z 0 - 1).natAbs ≠ (z 0).natAbs - 1 := by omega
      simp only [hp, hm, reduceIte]; norm_num
    · have hp : (z 0 + 1).natAbs ≠ (z 0).natAbs - 1 := by omega
      have hm : (z 0 - 1).natAbs = (z 0).natAbs - 1 := by omega
      simp only [hp, hm, reduceIte]; norm_num
  exact ⟨fun x y hx1 hxy ↦ (houter x hx1).trans (houter y (hxy ▸ hx1)).symm,
    fun x y hx1 hxy ↦ (hinner x hx1).trans (hinner y (hxy ▸ hx1)).symm⟩

private lemma distToSet_lattice_one_pair (z : Fin 1 → ℤ) :
    distToSet (latticeWeight 1) (isGraphWeight_latticeWeight 1) z
      ({0, fun _ ↦ 2} : Set (Fin 1 → ℤ)) = min (z 0).natAbs (z 0 - 2).natAbs := by
  have hconn := connected_supportGraph_latticeWeight 1
  have hsupp : supportGraph (latticeWeight 1) (isGraphWeight_latticeWeight 1) =
      SimpleGraph.intLatticeGraph 1 :=
    supportGraph_simpleGraphWeight (SimpleGraph.intLatticeGraph 1)
  have hcomb0 : combDist (latticeWeight 1) (isGraphWeight_latticeWeight 1) z 0 = (z 0).natAbs := by
    rw [combDist_def, hsupp, SimpleGraph.intLatticeGraph_dist_eq_intL1Dist,
      intL1Dist_zero_right, intL1Norm_def, Fin.sum_univ_one]
  have hcomb2 : combDist (latticeWeight 1) (isGraphWeight_latticeWeight 1) z (fun _ ↦ 2) =
      (z 0 - 2).natAbs := by
    rw [combDist_def, hsupp, SimpleGraph.intLatticeGraph_dist_eq_intL1Dist,
      intL1Dist_def, intL1Norm_def, Fin.sum_univ_one]; rfl
  refine le_antisymm ?_ ?_
  · rw [← hcomb0, ← hcomb2]
    exact le_min (distToSet_le_combDist hconn (Set.mem_insert 0 _))
      (distToSet_le_combDist hconn (Set.mem_insert_of_mem 0 rfl))
  · obtain ⟨w, hw, heq⟩ := exists_mem_combDist_eq_distToSet hconn ⟨0, Set.mem_insert 0 _⟩ z
    rw [← heq]; rcases hw with rfl | rfl
    · rw [hcomb0]; exact min_le_left _ _
    · rw [hcomb2]; exact min_le_right _ _

/-- For $n = 1$, $(\mathbb{Z}^1, \omega, \mu)$ is not weakly spherically symmetric with respect
to the two-point reference set $\{0, 2\}$: the equidistant vertices $1, -1 \in S_1(\{0, 2\})$
have outer degrees $0$ and $1/2$ (and inner degrees $1$ and $1/2$), respectively. -/
theorem not_isWeaklySymmetric_lattice_one_pair :
    ¬ IsWeaklySymmetric (latticeWeight 1) (isGraphWeight_latticeWeight 1)
      (latticeMeasure 1) ({0, fun _ ↦ 2} : Set (Fin 1 → ℤ)) := by
  intro hws
  let Ω : Set (Fin 1 → ℤ) := {0, fun _ ↦ 2}
  let x : Fin 1 → ℤ := fun _ ↦ 1
  let y : Fin 1 → ℤ := fun _ ↦ -1
  have hdx : distToSet (latticeWeight 1) (isGraphWeight_latticeWeight 1) x Ω = 1 := by
    dsimp only [Ω, x]; rw [distToSet_lattice_one_pair]; decide
  have hdy : distToSet (latticeWeight 1) (isGraphWeight_latticeWeight 1) y Ω = 1 := by
    dsimp only [Ω, y]; rw [distToSet_lattice_one_pair]; decide
  have hx_outer :
      outerDegree (latticeWeight 1) (isGraphWeight_latticeWeight 1) (latticeMeasure 1) Ω x = 0 := by
    rw [outerDegree_lattice_eq, Fin.sum_univ_one, hdx]
    dsimp only [Ω, x]; simp only [distToSet_lattice_one_pair, Function.update_self]; norm_num
  have hy_outer :
      outerDegree (latticeWeight 1) (isGraphWeight_latticeWeight 1) (latticeMeasure 1) Ω y =
        1 / 2 := by
    rw [outerDegree_lattice_eq, Fin.sum_univ_one, hdy]
    dsimp only [Ω, y]; simp only [distToSet_lattice_one_pair, Function.update_self]; norm_num
  have houter_eq := hws.1 x y hdx.ge (hdx.trans hdy.symm)
  rw [hx_outer, hy_outer] at houter_eq
  norm_num at houter_eq

/-- For $n \ge 2$, $(\mathbb{Z}^n, \omega, \mu)$ is not weakly spherically symmetric with respect
to $\{0\}$: on the sphere $S_2(\{0\})$, the vertex $x = (2, 0, \dots, 0)$ has $2n - 1$ neighbors
in $S_3(\{0\})$, whereas $y = (1, 1, 0, \dots, 0)$ has $2n - 2$ neighbors in $S_3(\{0\})$. -/
theorem not_isWeaklySymmetric_lattice {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsWeaklySymmetric (latticeWeight n) (isGraphWeight_latticeWeight n)
      (latticeMeasure n) {0} := by
  intro hws
  let hω := isGraphWeight_latticeWeight n
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by
    have hv := congr_arg Fin.val h; dsimp only [i₀, i₁] at hv; omega
  let x : Fin n → ℤ := Function.update 0 i₀ 2
  let y : Fin n → ℤ := Function.update (Function.update 0 i₀ 1) i₁ 1
  have hdx : distToSet (latticeWeight n) hω x {0} = 2 := by
    rw [distToSet_latticeWeight_singleton_zero]; dsimp only [x]; rw [intL1Norm_update]; simp
  have hdy : distToSet (latticeWeight n) hω y {0} = 2 := by
    rw [distToSet_latticeWeight_singleton_zero]; dsimp only [y]
    rw [intL1Norm_update, intL1Norm_update]; simp [hi₀₁.symm]
  have houter_eq := hws.1 x y (by omega) (hdx.trans hdy.symm)
  have hx_sum : outerDegree (latticeWeight n) hω (latticeMeasure n) {0} x =
      (1 / (2 * n : ℝ)) * (2 * (n : ℝ) - 1) := by
    rw [outerDegree_lattice_eq, hdx]; congr 1
    have hterm : ∀ k : Fin n,
        ((if distToSet (latticeWeight n) hω (Function.update x k (x k + 1)) {0} = 2 + 1
          then (1 : ℝ) else 0) +
        (if distToSet (latticeWeight n) hω (Function.update x k (x k - 1)) {0} = 2 + 1
          then (1 : ℝ) else 0)) = 2 - if k = i₀ then (1 : ℝ) else 0 := fun k ↦ by
      simp only [distToSet_lattice_update, hdx]
      by_cases hk : k = i₀
      · subst hk; simp [x]; norm_num
      · simp [x, hk]; norm_num
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]; ring
  have hy_sum : outerDegree (latticeWeight n) hω (latticeMeasure n) {0} y =
      (1 / (2 * n : ℝ)) * (2 * (n : ℝ) - 2) := by
    rw [outerDegree_lattice_eq, hdy]; congr 1
    have hterm : ∀ k : Fin n,
        ((if distToSet (latticeWeight n) hω (Function.update y k (y k + 1)) {0} = 2 + 1
          then (1 : ℝ) else 0) +
        (if distToSet (latticeWeight n) hω (Function.update y k (y k - 1)) {0} = 2 + 1
          then (1 : ℝ) else 0)) =
        2 - (if k = i₀ then (1 : ℝ) else 0) - (if k = i₁ then (1 : ℝ) else 0) := fun k ↦ by
      simp only [distToSet_lattice_update, hdy]
      by_cases hk1 : k = i₁
      · subst hk1; simp [y, hi₀₁.symm]; norm_num
      · by_cases hk0 : k = i₀
        · subst hk0; simp [y, hi₀₁]; norm_num
        · simp [y, hk0, hk1]; norm_num
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]; ring
  rw [hx_sum, hy_sum] at houter_eq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff : (2 * (n : ℝ) - 1) = (2 * (n : ℝ) - 2) :=
    mul_left_cancel₀ (one_div_ne_zero (by linarith : (2 * (n : ℝ)) ≠ 0)) houter_eq
  linarith

end WeakSymmetry

section LatticeBarriers

private lemma sum_const_fin (n : ℕ) (c : ℝ) : ∑ _ : Fin n, c = (n : ℝ) * c := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma rpow_mul_rpow_neg_self {a : ℝ} (ha : 0 < a) (p : ℝ) : a ^ p * a ^ (-p) = 1 := by
  rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero]

private lemma dist_euclidean_of_adj {n : ℕ} {x y : Fin n → ℤ}
    (hadj : (SimpleGraph.intLatticeGraph n).Adj x y) :
    dist (latticeToEuclidean n x) (latticeToEuclidean n y) = 1 := by
  rcases SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord.mp hadj with ⟨k, hrest, hk⟩
  change (latticeEuclideanMetric n).dist x y = 1
  rw [dist_latticeEuclideanMetric]
  have hsum : ∑ i : Fin n, ((x i : ℝ) - (y i : ℝ)) ^ 2 = 1 := by
    rw [Finset.sum_eq_single k]
    · have hcases : x k - y k = 1 ∨ x k - y k = -1 := by
        simp only [← Int.natCast_natAbs] at hk; omega
      rcases hcases with h | h
      · have hr : (x k : ℝ) - (y k : ℝ) = 1 := by exact_mod_cast h
        rw [hr]; ring
      · have hr : (x k : ℝ) - (y k : ℝ) = -1 := by exact_mod_cast h
        rw [hr]; ring
    · intro i _ hik; rw [hrest i hik, sub_self, sq, mul_zero]
    · intro hk_notMem; exact absurd (Finset.mem_univ k) hk_notMem
  rw [hsum, Real.sqrt_one]

private lemma latticeNorm_of_adj_zero {n : ℕ} {y : Fin n → ℤ}
    (hadj : (SimpleGraph.intLatticeGraph n).Adj 0 y) : latticeNorm n y = 1 := by
  have h0 : latticeToEuclidean n 0 = 0 := by ext; simp [latticeToEuclidean]
  have h1 := dist_euclidean_of_adj hadj
  rwa [h0, dist_zero_left] at h1

private lemma laplacian_lattice_rad_zero {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) :
    weightedGraphLaplacian (latticeWeight n) (latticeMeasure n)
      (fun y ↦ g (latticeNorm n y)) 0 = g 1 - g 0 := by
  rw [weightedGraphLaplacian_lattice hn]
  have hnb : ∀ k : Fin n,
      g (latticeNorm n (Function.update (0 : Fin n → ℤ) k ((0 : Fin n → ℤ) k + 1))) = g 1 ∧
        g (latticeNorm n (Function.update (0 : Fin n → ℤ) k ((0 : Fin n → ℤ) k - 1))) = g 1 :=
    fun k ↦ ⟨by rw [latticeNorm_of_adj_zero (intLatticeGraph_adj_update_add_one (0 : Fin n → ℤ) k)],
      by rw [latticeNorm_of_adj_zero (intLatticeGraph_adj_update_sub_one (0 : Fin n → ℤ) k)]⟩
  simp_rw [hnb, latticeNorm_zero, sum_const_fin]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  field_simp [hn_pos.ne']; ring

private lemma taylor_three_of_contDiffOn {f f₁ f₂ f₃ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 3 f U) (hf₁ : ∀ x ∈ U, HasDerivAt f (f₁ x) x)
    (hf₂ : ∀ x ∈ U, HasDerivAt f₁ (f₂ x) x) (hf₃ : ∀ x ∈ U, HasDerivAt f₂ (f₃ x) x)
    {r t : ℝ} (hr : r ∈ U) (hsub : Set.uIcc r t ⊆ U) (hrt : r ≠ t) :
    ∃ η ∈ Set.uIoo r t,
      f t - f r = f₁ r * (t - r) + f₂ r * (t - r) ^ 2 / 2 + f₃ η * (t - r) ^ 3 / 6 := by
  have hd1 : ∀ x ∈ U, iteratedDeriv 1 f x = f₁ x := fun x hx ↦ by
    rw [iteratedDeriv_one]; exact (hf₁ x hx).deriv
  have hd2 : ∀ x ∈ U, iteratedDeriv 2 f x = f₂ x := fun x hx ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦ (hf₁ y hy).deriv).deriv_eq]
    exact (hf₂ x hx).deriv
  have hd3 : ∀ x ∈ U, iteratedDeriv 3 f x = f₃ x := fun x hx ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have heq₁ : deriv f =ᶠ[nhds x] f₁ :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦ (hf₁ y hy).deriv
    rw [((Filter.EventuallyEq.deriv heq₁).trans
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦ (hf₂ y hy).deriv)).deriv_eq]
    exact (hf₃ x hx).deriv
  obtain ⟨η, hη, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hrt (hf.mono hsub)
  have hu : UniqueDiffOn ℝ (Set.uIcc r t) := uniqueDiffOn_uIcc hrt
  have hfr : ContDiffAt ℝ 3 f r := hf.contDiffAt (hU.mem_nhds hr)
  have hwithin : ∀ k ≤ 3, iteratedDerivWithin k f (Set.uIcc r t) r = iteratedDeriv k f r :=
    fun k hk ↦ iteratedDerivWithin_eq_iteratedDeriv hu (hfr.of_le (by exact_mod_cast hk))
      Set.left_mem_uIcc
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hwithin 0 (by omega), hwithin 1 (by omega), hwithin 2 (by omega),
    iteratedDeriv_zero, hd1 r hr, hd2 r hr, hd3 η (hsub (Set.Ioo_subset_Icc_self hη))] at hrem
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, smul_eq_mul,
    pow_one, Nat.factorial_succ] at hrem
  exact ⟨η, hη, by linarith⟩

private noncomputable def sqNorm (n : ℕ) (x : Fin n → ℤ) : ℝ := latticeNorm n x ^ 2
private lemma sqNorm_nonneg (n : ℕ) (x : Fin n → ℤ) : 0 ≤ sqNorm n x := sq_nonneg _
private lemma sqNorm_eq_sum (n : ℕ) (x : Fin n → ℤ) :
    sqNorm n x = ∑ k : Fin n, (x k : ℝ) ^ 2 := latticeNorm_sq_eq_sum n x

private lemma eq_zero_of_latticeNorm_lt_one {n : ℕ} {x : Fin n → ℤ}
    (h : latticeNorm n x < 1) : x = 0 := by
  have hlt1 : latticeNorm n x ^ 2 < 1 := by nlinarith [latticeNorm_nonneg n x]
  rw [latticeNorm_sq_eq_sum] at hlt1
  have hint_lt : (∑ k : Fin n, (x k : ℤ) ^ 2 : ℤ) < 1 := by exact_mod_cast hlt1
  have hint_nn : (0 : ℤ) ≤ ∑ k : Fin n, (x k : ℤ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum0 : ∑ k : Fin n, (x k : ℝ) ^ 2 = 0 := by
    exact_mod_cast (by omega : ∑ k, (x k : ℤ) ^ 2 = 0)
  ext k
  have hk0 : (x k : ℝ) ^ 2 = 0 := le_antisymm
    (hsum0 ▸ Finset.single_le_sum (f := fun i : Fin n ↦ (x i : ℝ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)) (sq_nonneg _)
  exact Int.cast_eq_zero.mp (sq_eq_zero_iff.mp hk0)

private lemma sqNorm_update_sub (n : ℕ) (x : Fin n → ℤ) (k : Fin n) (c : ℤ) :
    sqNorm n (Function.update x k c) - sqNorm n x = (c : ℝ) ^ 2 - (x k : ℝ) ^ 2 := by
  rw [sqNorm_eq_sum, sqNorm_eq_sum]
  have h1 := Finset.add_sum_erase Finset.univ
    (fun i : Fin n ↦ (Function.update x k c i : ℝ) ^ 2) (Finset.mem_univ k)
  have h2 := Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ (x i : ℝ) ^ 2) (Finset.mem_univ k)
  have herase : ∑ i ∈ Finset.univ.erase k, (Function.update x k c i : ℝ) ^ 2 =
      ∑ i ∈ Finset.univ.erase k, (x i : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [Function.update_self] at h1; linarith

private lemma sqNorm_update_add_one (n : ℕ) (x : Fin n → ℤ) (k : Fin n) :
    sqNorm n (Function.update x k (x k + 1)) - sqNorm n x = 2 * (x k : ℝ) + 1 := by
  rw [sqNorm_update_sub]; push_cast; ring

private lemma sqNorm_update_sub_one (n : ℕ) (x : Fin n → ℤ) (k : Fin n) :
    sqNorm n (Function.update x k (x k - 1)) - sqNorm n x = -2 * (x k : ℝ) + 1 := by
  rw [sqNorm_update_sub]; push_cast; ring

private lemma sum_sqNorm_neighbor_diff (n : ℕ) (x : Fin n → ℤ) :
    ∑ k : Fin n, ((sqNorm n (Function.update x k (x k + 1)) - sqNorm n x) +
      (sqNorm n (Function.update x k (x k - 1)) - sqNorm n x)) = 2 * (n : ℝ) := by
  simp_rw [sqNorm_update_add_one, sqNorm_update_sub_one,
    show ∀ a : ℝ, (2 * a + 1) + (-2 * a + 1) = 2 from fun _ ↦ by ring, sum_const_fin]; ring

private lemma sum_sqNorm_neighbor_diff_sq (n : ℕ) (x : Fin n → ℤ) :
    ∑ k : Fin n, ((sqNorm n (Function.update x k (x k + 1)) - sqNorm n x) ^ 2 +
      (sqNorm n (Function.update x k (x k - 1)) - sqNorm n x) ^ 2) =
      8 * sqNorm n x + 2 * (n : ℝ) := by
  simp_rw [sqNorm_update_add_one, sqNorm_update_sub_one,
    show ∀ a : ℝ, (2 * a + 1) ^ 2 + (-2 * a + 1) ^ 2 = 8 * a ^ 2 + 2 from fun _ ↦ by ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← sqNorm_eq_sum, sum_const_fin]; ring

private lemma latticeNorm_neighbor_bounds {n : ℕ} {x y : Fin n → ℤ}
    (hadj : (SimpleGraph.intLatticeGraph n).Adj x y) :
    latticeNorm n x - 1 ≤ latticeNorm n y ∧ latticeNorm n y ≤ latticeNorm n x + 1 := by
  have hxy : dist (latticeToEuclidean n x) (latticeToEuclidean n y) = 1 :=
    dist_euclidean_of_adj hadj
  have h1 : ‖latticeToEuclidean n x‖ - ‖latticeToEuclidean n y‖ ≤
      dist (latticeToEuclidean n x) (latticeToEuclidean n y) := by
    rw [dist_eq_norm]; exact norm_sub_norm_le _ _
  have h2 : ‖latticeToEuclidean n y‖ - ‖latticeToEuclidean n x‖ ≤
      dist (latticeToEuclidean n y) (latticeToEuclidean n x) := by
    rw [dist_eq_norm]; exact norm_sub_norm_le _ _
  rw [dist_comm, hxy] at h2; rw [hxy] at h1; simp only [latticeNorm_def]
  exact ⟨by linarith, by linarith⟩

private lemma eta_ge_latticeNorm_sub_one_sq {n : ℕ} {x y : Fin n → ℤ}
    (hadj : (SimpleGraph.intLatticeGraph n).Adj x y)
    (hx1 : 1 ≤ latticeNorm n x) {η : ℝ} (hη : η ∈ Set.uIoo (sqNorm n x) (sqNorm n y)) :
    (latticeNorm n x - 1) ^ 2 ≤ η := by
  have hy_ge := (latticeNorm_neighbor_bounds hadj).1
  have ht_ge : (latticeNorm n x - 1) ^ 2 ≤ sqNorm n y := by dsimp only [sqNorm]; nlinarith
  have hr_ge : (latticeNorm n x - 1) ^ 2 ≤ sqNorm n x := by dsimp only [sqNorm]; nlinarith
  rcases Set.mem_uIcc.mp (Set.Ioo_subset_Icc_self hη) with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hr_ge.trans h1
  · exact ht_ge.trans h1

private lemma abs_sqNorm_neighbor_diff_cube_bound {n : ℕ} {x y : Fin n → ℤ}
    (hadj : (SimpleGraph.intLatticeGraph n).Adj x y) (hx1 : 1 ≤ latticeNorm n x) {A C : ℝ}
    (hA0 : 0 ≤ A) (hAC : A ≤ C) :
    -(C * (27 * latticeNorm n x ^ 3)) ≤ A * (sqNorm n y - sqNorm n x) ^ 3 ∧
      A * (sqNorm n y - sqNorm n x) ^ 3 ≤ C * (27 * latticeNorm n x ^ 3) := by
  have hdiff_abs : |sqNorm n y - sqNorm n x| ≤ 3 * latticeNorm n x := by
    have hcoord : ∀ k : Fin n, |(x k : ℝ)| ≤ latticeNorm n x := fun k ↦ by
      have hsq : (x k : ℝ) ^ 2 ≤ latticeNorm n x ^ 2 := by
        rw [latticeNorm_sq_eq_sum]
        exact Finset.single_le_sum (f := fun i : Fin n ↦ (x i : ℝ) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (latticeNorm_nonneg n x)]
      exact Real.sqrt_le_sqrt hsq
    have hmem := SimpleGraph.mem_intLatticeNeighbors.mpr hadj
    rw [SimpleGraph.intLatticeNeighbors_def] at hmem
    rcases Finset.mem_union.mp hmem with hk | hk
    · rcases Finset.mem_image.mp hk with ⟨k, _, rfl⟩
      rw [add_intAxisPoint_one_eq_update, sqNorm_update_add_one]
      have habs : |2 * (x k : ℝ) + 1| ≤ 2 * |(x k : ℝ)| + 1 :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos (by norm_num), abs_one])
      linarith [hcoord k]
    · rcases Finset.mem_image.mp hk with ⟨k, _, rfl⟩
      rw [sub_intAxisPoint_one_eq_update, sqNorm_update_sub_one]
      have habs : |-2 * (x k : ℝ) + 1| ≤ 2 * |(x k : ℝ)| + 1 :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_neg (by norm_num), abs_one]; ring)
      linarith [hcoord k]
  have hcube_abs : |(sqNorm n y - sqNorm n x) ^ 3| ≤ 27 * latticeNorm n x ^ 3 := by
    rw [abs_pow]; have := pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 3
    linarith [show (3 * latticeNorm n x) ^ 3 = 27 * latticeNorm n x ^ 3 by ring]
  exact abs_le.mp ((abs_mul A _).trans_le (by
    rw [abs_of_nonneg hA0]; exact mul_le_mul hAC hcube_abs (abs_nonneg _) (hA0.trans hAC)))

private lemma sqNorm_neighbor_ne {n : ℕ} (x : Fin n → ℤ) (k : Fin n) :
    sqNorm n x ≠ sqNorm n (Function.update x k (x k + 1)) ∧
      sqNorm n x ≠ sqNorm n (Function.update x k (x k - 1)) := by
  have h1 := sqNorm_update_add_one n x k; have h2 := sqNorm_update_sub_one n x k
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have : 2 * x k + 1 = 0 := by exact_mod_cast (show 2 * (x k : ℝ) + 1 = 0 by linarith)
    omega
  · have : -2 * x k + 1 = 0 := by exact_mod_cast (show -2 * (x k : ℝ) + 1 = 0 by linarith)
    omega

private lemma rpow_neg_contDiffOn_Ioi (β : ℝ) :
    ContDiffOn ℝ 3 (fun t : ℝ ↦ -t ^ β) (Set.Ioi 0) :=
  (contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt hx).neg

private lemma rpow_neg_deriv1 {β t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ -s ^ β) (-β * t ^ (β - 1)) t := by
  convert (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).neg using 1; ring

private lemma rpow_neg_deriv2 {β t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ -β * s ^ (β - 1)) (β * (1 - β) * t ^ (β - 2)) t := by
  convert ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul (-β)) using 1
  rw [show β - 1 - 1 = β - 2 by ring]; ring

private lemma rpow_neg_deriv3 {β t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ β * (1 - β) * s ^ (β - 2))
      (-β * (1 - β) * (2 - β) * t ^ (β - 3)) t := by
  convert ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul (β * (1 - β))) using 1
  rw [show β - 2 - 1 = β - 3 by ring]; ring

private theorem lattice_power_subsol_critical {n : ℕ} (hn : 1 ≤ n) {α c₀ : ℝ} (hα0 : 0 ≤ α)
    (hα2 : α < 2) (hc₀ : 0 < c₀) {V : (Fin n → ℤ) → ℝ}
    (hV : ∀ x, c₀ * (1 + latticeNorm n x) ^ (-α) ≤ V x) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, -V x ≤ weightedGraphLaplacian (latticeWeight n) (latticeMeasure n)
      (fun y ↦ -K * latticeNorm n y ^ (2 - α) - 1) x := by
  let β : ℝ := (2 - α) / 2
  have hβ0 : 0 < β := by dsimp only [β]; linarith
  have hβ1 : β ≤ 1 := by dsimp only [β]; linarith
  have h2β : 2 * β = 2 - α := by dsimp only [β]; ring
  let Z₀ : (Fin n → ℤ) → ℝ := fun y ↦ -(latticeNorm n y ^ (2 * β))
  have hZ₀_eq : ∀ y : Fin n → ℤ, Z₀ y = -((sqNorm n y) ^ β) := fun y ↦ by
    dsimp only [Z₀, sqNorm]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (latticeNorm_nonneg n y)]; norm_num
  let C₃ : ℝ := β * (1 - β) * (2 - β) / 6 * (4 : ℝ) ^ (3 - β) * 27
  have hC₃_nn : 0 ≤ C₃ := by
    have : 0 ≤ 1 - β := by linarith
    have : 0 ≤ 2 - β := by linarith
    positivity
  let C_tot : ℝ := max 1 (max ((3 : ℝ) ^ α * (9 : ℝ) ^ β) ((2 : ℝ) ^ α * (β + C₃)))
  have hC_tot_pos : 0 < C_tot := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K : ℝ := c₀ / C_tot
  have hK_pos : 0 < K := div_pos hc₀ hC_tot_pos
  have hZ₀_lap : ∀ x : Fin n → ℤ, -C_tot * (1 + latticeNorm n x) ^ (-α) ≤
      weightedGraphLaplacian (latticeWeight n) (latticeMeasure n) Z₀ x := by
    intro x; set d := latticeNorm n x
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases hd1 : d < 1
    · obtain rfl := eq_zero_of_latticeNorm_lt_one hd1; have hd0 : d = 0 := latticeNorm_zero n
      have hlap := laplacian_lattice_rad_zero hn (fun r ↦ -(r ^ (2 * β)))
      have hlap_eq : weightedGraphLaplacian (latticeWeight n) (latticeMeasure n) Z₀ 0 = -1 := by
        simpa [Z₀, Real.zero_rpow (by positivity : 2 * β ≠ 0)] using hlap
      rw [hlap_eq, hd0, add_zero, Real.one_rpow, mul_one]
      linarith [show (1 : ℝ) ≤ C_tot from le_max_left _ _]
    · push Not at hd1
      by_cases hd2 : d < 2
      · rw [weightedGraphLaplacian_lattice hn]
        have hnb_ge : ∀ y : Fin n → ℤ, (SimpleGraph.intLatticeGraph n).Adj x y →
            -(9 : ℝ) ^ β ≤ Z₀ y - Z₀ x := fun y hadj ↦ by
          have hy_le : latticeNorm n y ≤ 3 := by linarith [(latticeNorm_neighbor_bounds hadj).2]
          have hsq_le : sqNorm n y ≤ 9 := by dsimp only [sqNorm]; nlinarith [latticeNorm_nonneg n y]
          have hrpow_le := Real.rpow_le_rpow (sqNorm_nonneg n y) hsq_le hβ0.le
          have hx_nn : 0 ≤ sqNorm n x ^ β := Real.rpow_nonneg (sqNorm_nonneg n x) _
          rw [hZ₀_eq y, hZ₀_eq x]; linarith
        have hsum_ge : -(2 * (n : ℝ) * (9 : ℝ) ^ β) ≤ ∑ k : Fin n,
            ((Z₀ (Function.update x k (x k + 1)) - Z₀ x) +
              (Z₀ (Function.update x k (x k - 1)) - Z₀ x)) := by
          have hlow := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦
            add_le_add (hnb_ge _ (intLatticeGraph_adj_update_add_one x k))
              (hnb_ge _ (intLatticeGraph_adj_update_sub_one x k))
          rw [sum_const_fin] at hlow; linarith
        have hlap_ge : -(9 : ℝ) ^ β ≤ (1 / (2 * (n : ℝ))) * ∑ k : Fin n,
            ((Z₀ (Function.update x k (x k + 1)) - Z₀ x) +
              (Z₀ (Function.update x k (x k - 1)) - Z₀ x)) := by
          have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ 1 / (2 * (n : ℝ)))
          rwa [show 1 / (2 * (n : ℝ)) * -(2 * (n : ℝ) * (9 : ℝ) ^ β) = -(9 : ℝ) ^ β by
            field_simp [hn_pos.ne']] at hmul
        have h1d_pos : 0 < 1 + d := by positivity
        have hpow_inv : 1 ≤ (3 : ℝ) ^ α * (1 + d) ^ (-α) := by
          have hmul := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) (by linarith : 1 + d ≤ 3) hα0)
            (Real.rpow_nonneg h1d_pos.le (-α))
          rwa [rpow_mul_rpow_neg_self h1d_pos] at hmul
        have hC_ge : (3 : ℝ) ^ α * (9 : ℝ) ^ β ≤ C_tot := (le_max_left _ _).trans (le_max_right _ _)
        have h1 : (9 : ℝ) ^ β ≤ (3 : ℝ) ^ α * (9 : ℝ) ^ β * (1 + d) ^ (-α) := by
          nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 9) β]
        have h2 := mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg h1d_pos.le (-α)); linarith
      · push Not at hd2
        rw [weightedGraphLaplacian_lattice hn]
        have hr_pos : 0 < sqNorm n x := by dsimp only [sqNorm]; positivity
        have hd_pos : 0 < d := by linarith
        have htaylor_nb : ∀ y : Fin n → ℤ,
            (SimpleGraph.intLatticeGraph n).Adj x y → sqNorm n x ≠ sqNorm n y →
            -β * sqNorm n x ^ (β - 1) * (sqNorm n y - sqNorm n x) -
              C₃ * d ^ (2 * β - 3) ≤ Z₀ y - Z₀ x := by
          intro y hadj hne
          have hy_ge1 : 1 ≤ latticeNorm n y := by linarith [(latticeNorm_neighbor_bounds hadj).1]
          have ht_pos : 0 < sqNorm n y := by dsimp only [sqNorm]; positivity
          have hsub : Set.uIcc (sqNorm n x) (sqNorm n y) ⊆ Set.Ioi 0 := fun z hz ↦ by
            rw [Set.mem_Ioi]; rcases Set.mem_uIcc.mp hz with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact lt_of_lt_of_le hr_pos h1
            · exact lt_of_lt_of_le ht_pos h1
          obtain ⟨η, hη, hexp⟩ := taylor_three_of_contDiffOn isOpen_Ioi
            (rpow_neg_contDiffOn_Ioi β) (fun _ hz ↦ rpow_neg_deriv1 (β := β) hz)
            (fun _ hz ↦ rpow_neg_deriv2 (β := β) hz) (fun _ hz ↦ rpow_neg_deriv3 (β := β) hz)
            hr_pos hsub hne
          have hη_ge : d ^ 2 / 4 ≤ η := by
            have h1 := eta_ge_latticeNorm_sub_one_sq hadj hd1 hη; dsimp only [d] at h1 ⊢; nlinarith
          have hη_pos : 0 < η := lt_of_lt_of_le (div_pos (sq_pos_of_pos hd_pos) (by norm_num)) hη_ge
          have hquad_nn : 0 ≤ β * (1 - β) * sqNorm n x ^ (β - 2) *
              (sqNorm n y - sqNorm n x) ^ 2 / 2 := by
            have : 0 ≤ 1 - β := by linarith
            have : 0 ≤ sqNorm n x ^ (β - 2) := Real.rpow_nonneg hr_pos.le _
            positivity
          have hη_rpow : η ^ (β - 3) ≤ (4 : ℝ) ^ (3 - β) * d ^ (2 * β - 6) := by
            have h1 := Real.rpow_le_rpow_of_nonpos
              (div_pos (sq_pos_of_pos hd_pos) (by norm_num)) hη_ge (by linarith : β - 3 ≤ 0)
            have h2 : (d ^ 2 / 4) ^ (β - 3) = (4 : ℝ) ^ (3 - β) * d ^ (2 * β - 6) := by
              rw [div_eq_mul_inv, Real.mul_rpow (sq_nonneg d) (by norm_num),
                Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
                ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le,
                show -(β - 3) = 3 - β by ring,
                show (2 : ℕ) * (β - 3) = 2 * β - 6 by push_cast; ring, mul_comm]
            exact h1.trans_eq h2
          have hc_nn : 0 ≤ β * (1 - β) * (2 - β) / 6 := by
            have : 0 ≤ 1 - β := by linarith
            have : 0 ≤ 2 - β := by linarith
            positivity
          have hcube := (abs_sqNorm_neighbor_diff_cube_bound hadj hd1
            (Real.rpow_nonneg hη_pos.le (β - 3)) hη_rpow).2
          have hcombine : ((4 : ℝ) ^ (3 - β) * d ^ (2 * β - 6)) * (27 * d ^ 3) =
              (4 : ℝ) ^ (3 - β) * 27 * d ^ (2 * β - 3) := by
            rw [← Real.rpow_natCast d 3, mul_assoc ((4 : ℝ) ^ _), mul_left_comm (d ^ _),
              ← mul_assoc ((4 : ℝ) ^ _), ← Real.rpow_add hd_pos]; congr 2; ring
          have hrem_ge : -C₃ * d ^ (2 * β - 3) ≤
              -β * (1 - β) * (2 - β) * η ^ (β - 3) * (sqNorm n y - sqNorm n x) ^ 3 / 6 := by
            have hmul := mul_le_mul_of_nonneg_left (hcube.trans_eq hcombine) hc_nn
            dsimp only [C₃, d] at hmul ⊢; linarith
          rw [hZ₀_eq y, hZ₀_eq x, hexp]; linarith
        have hsum_ge :
            -β * sqNorm n x ^ (β - 1) * (2 * (n : ℝ)) - 2 * (n : ℝ) * (C₃ * d ^ (2 * β - 3)) ≤
              ∑ k : Fin n, ((Z₀ (Function.update x k (x k + 1)) - Z₀ x) +
                (Z₀ (Function.update x k (x k - 1)) - Z₀ x)) := by
          have hlow : ∑ k : Fin n, (-β * sqNorm n x ^ (β - 1) *
              ((sqNorm n (Function.update x k (x k + 1)) - sqNorm n x) +
                (sqNorm n (Function.update x k (x k - 1)) - sqNorm n x)) -
              2 * (C₃ * d ^ (2 * β - 3))) ≤ ∑ k : Fin n,
              ((Z₀ (Function.update x k (x k + 1)) - Z₀ x) +
                (Z₀ (Function.update x k (x k - 1)) - Z₀ x)) :=
            Finset.sum_le_sum fun (k : Fin n) _ ↦ by
              have hk1 := htaylor_nb _ (intLatticeGraph_adj_update_add_one x k)
                (sqNorm_neighbor_ne x k).1
              have hk2 := htaylor_nb _ (intLatticeGraph_adj_update_sub_one x k)
                (sqNorm_neighbor_ne x k).2
              rw [mul_add]; linarith
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sqNorm_neighbor_diff,
            sum_const_fin] at hlow
          linarith
        have hsq_rpow : sqNorm n x ^ (β - 1) = d ^ (2 * β - 2) := by
          dsimp only [sqNorm]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; congr 1; ring
        have hd3_le := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ d)
          (by linarith : 2 * β - 3 ≤ 2 * β - 2)
        have hlap_ge : -(β + C₃) * d ^ (2 * β - 2) ≤ (1 / (2 * (n : ℝ))) * ∑ k : Fin n,
            ((Z₀ (Function.update x k (x k + 1)) - Z₀ x) +
              (Z₀ (Function.update x k (x k - 1)) - Z₀ x)) := by
          have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ 1 / (2 * (n : ℝ)))
          have hcancel : 1 / (2 * (n : ℝ)) *
              (-β * sqNorm n x ^ (β - 1) * (2 * (n : ℝ)) -
                2 * (n : ℝ) * (C₃ * d ^ (2 * β - 3))) =
              -(β * d ^ (2 * β - 2) + C₃ * d ^ (2 * β - 3)) := by
            rw [hsq_rpow]; field_simp [hn_pos.ne']; ring
          nlinarith
        have h1d_le : (1 + d) ^ α ≤ (2 : ℝ) ^ α * d ^ α :=
          (Real.rpow_le_rpow (by positivity) (by linarith) hα0).trans_eq
            (Real.mul_rpow (by norm_num) hd_pos.le)
        have hpow_prod : d ^ (2 * β - 2) * (1 + d) ^ α ≤ (2 : ℝ) ^ α := by
          rw [show 2 * β - 2 = -α by dsimp only [β]; ring]
          have h1 := mul_le_mul_of_nonneg_left h1d_le (Real.rpow_nonneg hd_pos.le (-α))
          calc d ^ (-α) * (1 + d) ^ α ≤ d ^ (-α) * ((2 : ℝ) ^ α * d ^ α) := h1
            _ = (2 : ℝ) ^ α * (d ^ α * d ^ (-α)) := by ring
            _ = (2 : ℝ) ^ α := by rw [rpow_mul_rpow_neg_self hd_pos α, mul_one]
        have h1d_pos : 0 < 1 + d := by positivity
        have hC_ge : (2 : ℝ) ^ α * (β + C₃) ≤ C_tot :=
          (le_max_right _ _).trans (le_max_right _ _)
        have h1 : (β + C₃) * d ^ (2 * β - 2) =
            ((β + C₃) * (d ^ (2 * β - 2) * (1 + d) ^ α)) * (1 + d) ^ (-α) := by
          rw [mul_assoc, mul_assoc, rpow_mul_rpow_neg_self h1d_pos α, mul_one]
        have h2 : (β + C₃) * (d ^ (2 * β - 2) * (1 + d) ^ α) ≤ C_tot := by
          nlinarith [show 0 ≤ β + C₃ by linarith]
        have := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg h1d_pos.le (-α)); linarith
  refine ⟨K, hK_pos, fun x ↦ ?_⟩
  have hfn : (fun y ↦ -K * latticeNorm n y ^ (2 - α) - 1) = fun y ↦ (K • Z₀) y + (-1) := by
    ext y; dsimp only [Z₀, Pi.smul_apply, smul_eq_mul]; rw [h2β]; ring
  rw [hfn, weightedGraphLaplacian_add_const, weightedGraphLaplacian_smul]
  have hmul := mul_le_mul_of_nonneg_left (hZ₀_lap x) hK_pos.le
  have hKC : K * (-C_tot * (1 + latticeNorm n x) ^ (-α)) =
      -(c₀ * (1 + latticeNorm n x) ^ (-α)) := by
    dsimp only [K]; field_simp [hC_tot_pos.ne']
  linarith [hV x]

/-- For $\alpha \in [0, 2)$ and $V(x) \ge c_0 (1 + |x|)^{-\alpha}$ on $\mathbb{Z}^n$ ($n \ge 1$),
there exist $\beta > 0$ and $K > 0$ such that $Z(x) := -K |x|^{2\beta} - 1$ satisfies
$\Delta Z(x) \ge -V(x)$ for all $x \in \mathbb{Z}^n$. -/
theorem lattice_power_subsol {n : ℕ} (hn : 1 ≤ n) {α c₀ : ℝ} (hα0 : 0 ≤ α) (hα2 : α < 2)
    (hc₀ : 0 < c₀) {V : (Fin n → ℤ) → ℝ} (hV : ∀ x, c₀ * (1 + latticeNorm n x) ^ (-α) ≤ V x) :
    ∃ β : ℝ, 0 < β ∧ ∃ K : ℝ, 0 < K ∧
      ∀ x, -V x ≤ weightedGraphLaplacian (latticeWeight n) (latticeMeasure n)
        (fun y ↦ -K * latticeNorm n y ^ (2 * β) - 1) x := by
  obtain ⟨K, hK, hlap⟩ := lattice_power_subsol_critical hn hα0 hα2 hc₀ hV
  refine ⟨(2 - α) / 2, by linarith, K, hK, fun x ↦ ?_⟩
  have h2 : 2 * ((2 - α) / 2) = 2 - α := by ring
  simpa only [h2] using hlap x

private lemma neg_log_add_two_contDiffOn :
    ContDiffOn ℝ 3 (fun t : ℝ ↦ -Real.log (t + 2)) (Set.Ioi (-2)) :=
  (Real.contDiffOn_log.comp (contDiffOn_id.add contDiffOn_const)
    fun _ hx ↦ ne_of_gt (by simp only [id]; linarith [Set.mem_Ioi.mp hx])).neg

private lemma neg_log_add_two_deriv1 {t : ℝ} (ht : -2 < t) :
    HasDerivAt (fun s : ℝ ↦ -Real.log (s + 2)) (-((t + 2)⁻¹)) t := by
  convert (((hasDerivAt_id' t).add_const (2 : ℝ)).log (by linarith)).neg using 1; simp

private lemma neg_log_add_two_deriv2 {t : ℝ} (ht : -2 < t) :
    HasDerivAt (fun s : ℝ ↦ -((s + 2)⁻¹)) (((t + 2) ^ 2)⁻¹) t := by
  convert (((hasDerivAt_id' t).add_const (2 : ℝ)).inv (by linarith)).neg using 1; field_simp

private lemma neg_log_add_two_deriv3 {t : ℝ} (ht : -2 < t) :
    HasDerivAt (fun s : ℝ ↦ ((s + 2) ^ 2)⁻¹) (-2 * ((t + 2) ^ 3)⁻¹) t := by
  have hpow : HasDerivAt (fun s : ℝ ↦ (s + 2) ^ 2) (2 * (t + 2)) t := by
    convert ((hasDerivAt_id' t).add_const (2 : ℝ)).pow 2 using 1; norm_num
  convert hpow.inv (pow_ne_zero 2 (by linarith : t + 2 ≠ 0)) using 1; field_simp

/-- For $\alpha \in [0, 2]$ and $V(x) \ge c_0 (1 + |x|)^{-\alpha}$ on $\mathbb{Z}^n$ ($n \ge 1$),
there exists $K > 0$ such that $Z(x) := -K \log(|x|^2 + 2)$ satisfies $\Delta Z(x) \ge -V(x)$
for all $x \in \mathbb{Z}^n$. -/
theorem lattice_log_subsol {n : ℕ} (hn : 1 ≤ n) {α c₀ : ℝ} (_hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    (hc₀ : 0 < c₀) {V : (Fin n → ℤ) → ℝ} (hV : ∀ x, c₀ * (1 + latticeNorm n x) ^ (-α) ≤ V x) :
    ∃ K : ℝ, 0 < K ∧
      ∀ x, -V x ≤ weightedGraphLaplacian (latticeWeight n) (latticeMeasure n)
        (fun y ↦ -K * Real.log (latticeNorm n y ^ 2 + 2)) x := by
  let Z₀ : (Fin n → ℤ) → ℝ := fun y ↦ -Real.log (sqNorm n y + 2)
  let K : ℝ := c₀ / 146
  have hK_pos : 0 < K := div_pos hc₀ (by norm_num)
  have hZ₀_lap : ∀ x : Fin n → ℤ, -146 * (1 + latticeNorm n x) ^ (-α) ≤
      weightedGraphLaplacian (latticeWeight n) (latticeMeasure n) Z₀ x := by
    intro x; set d := latticeNorm n x
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases hd1 : d < 1
    · obtain rfl := eq_zero_of_latticeNorm_lt_one hd1
      have hd0 : d = 0 := latticeNorm_zero n
      have hlap := laplacian_lattice_rad_zero hn (fun r ↦ -Real.log (r ^ 2 + 2))
      have hlap_eq : weightedGraphLaplacian (latticeWeight n) (latticeMeasure n) Z₀ 0 =
          -(Real.log 3 - Real.log 2) := by
        change weightedGraphLaplacian (latticeWeight n) (latticeMeasure n)
          (fun y ↦ -Real.log (latticeNorm n y ^ 2 + 2)) 0 = _
        rw [hlap]; norm_num; ring
      have hlog_le : Real.log 3 - Real.log 2 ≤ 1 := by
        rw [← Real.log_div (by norm_num) (by norm_num)]
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      rw [hlap_eq, hd0, add_zero, Real.one_rpow, mul_one]; linarith
    · push Not at hd1
      rw [weightedGraphLaplacian_lattice hn]
      have hsub : ∀ y : Fin n → ℤ, Set.uIcc (sqNorm n x) (sqNorm n y) ⊆ Set.Ioi (-2) :=
        fun y z hz ↦ by
          rw [Set.mem_Ioi]; have := sqNorm_nonneg n x; have := sqNorm_nonneg n y
          rcases Set.mem_uIcc.mp hz with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have htaylor_nb : ∀ y : Fin n → ℤ,
          (SimpleGraph.intLatticeGraph n).Adj x y → sqNorm n x ≠ sqNorm n y →
          -((sqNorm n x + 2)⁻¹) * (sqNorm n y - sqNorm n x) - 72 * (sqNorm n x + 2)⁻¹ ≤
            Z₀ y - Z₀ x := by
        intro y hadj hne
        have hr_mem : sqNorm n x ∈ Set.Ioi (-2 : ℝ) := by
          rw [Set.mem_Ioi]; linarith [sqNorm_nonneg n x]
        obtain ⟨η, hη, hexp⟩ := taylor_three_of_contDiffOn isOpen_Ioi
          neg_log_add_two_contDiffOn (fun _ hz ↦ neg_log_add_two_deriv1 hz)
          (fun _ hz ↦ neg_log_add_two_deriv2 hz) (fun _ hz ↦ neg_log_add_two_deriv3 hz)
          hr_mem (hsub y) hne
        have hη_ge := eta_ge_latticeNorm_sub_one_sq hadj hd1 hη
        have hη2_ge : (sqNorm n x + 2) / 2 ≤ η + 2 := by
          have hsq_id : sqNorm n x = d ^ 2 := rfl; nlinarith [sq_nonneg (d - 2)]
        have hA_pos : 0 < sqNorm n x + 2 := by linarith [sqNorm_nonneg n x]
        have hquad_nn : 0 ≤ ((sqNorm n x + 2) ^ 2)⁻¹ * (sqNorm n y - sqNorm n x) ^ 2 / 2 := by
          positivity
        have hη_inv3 : ((η + 2) ^ 3)⁻¹ ≤ 8 * ((sqNorm n x + 2) ^ 3)⁻¹ :=
          (inv_anti₀ (by positivity : 0 < ((sqNorm n x + 2) / 2) ^ 3)
            (pow_le_pow_left₀ (by positivity) hη2_ge 3)).trans_eq
            (by field_simp [hA_pos.ne']; ring)
        have hcube := (abs_sqNorm_neighbor_diff_cube_bound hadj hd1
          (inv_nonneg.mpr (pow_nonneg (by linarith) 3)) hη_inv3).2
        have hd3_le : d ^ 3 ≤ (sqNorm n x + 2) ^ 2 := by
          have hsq_id : sqNorm n x = d ^ 2 := rfl; nlinarith
        have hsimp : (8 * ((sqNorm n x + 2) ^ 3)⁻¹) * (27 * d ^ 3) ≤ 216 * (sqNorm n x + 2)⁻¹ := by
          have h1 := mul_le_mul_of_nonneg_left hd3_le (inv_nonneg.mpr (pow_nonneg hA_pos.le 3))
          have h2 : ((sqNorm n x + 2) ^ 3)⁻¹ * (sqNorm n x + 2) ^ 2 = (sqNorm n x + 2)⁻¹ := by
            field_simp [hA_pos.ne']
          linarith
        have hrem_ge : -72 * (sqNorm n x + 2)⁻¹ ≤
            -2 * ((η + 2) ^ 3)⁻¹ * (sqNorm n y - sqNorm n x) ^ 3 / 6 := by
          dsimp only [d] at hcube hsimp; linarith
        dsimp only [Z₀]; rw [hexp]; linarith
      have hsum_ge : -146 * (n : ℝ) * (sqNorm n x + 2)⁻¹ ≤ ∑ k : Fin n,
          ((Z₀ (Function.update x k (x k + 1)) - Z₀ x) +
            (Z₀ (Function.update x k (x k - 1)) - Z₀ x)) := by
        have hlow : ∑ _ : Fin n, (-((sqNorm n x + 2)⁻¹) * (2 : ℝ) - 144 * (sqNorm n x + 2)⁻¹) ≤
            ∑ k : Fin n, ((Z₀ (Function.update x k (x k + 1)) - Z₀ x) +
              (Z₀ (Function.update x k (x k - 1)) - Z₀ x)) :=
          Finset.sum_le_sum fun (k : Fin n) _ ↦ by
            have hk1 := htaylor_nb _ (intLatticeGraph_adj_update_add_one x k)
              (sqNorm_neighbor_ne x k).1
            have hk2 := htaylor_nb _ (intLatticeGraph_adj_update_sub_one x k)
              (sqNorm_neighbor_ne x k).2
            rw [sqNorm_update_add_one] at hk1; rw [sqNorm_update_sub_one] at hk2; linarith
        rw [sum_const_fin] at hlow; linarith
      have hlap_ge : -73 * (sqNorm n x + 2)⁻¹ ≤ (1 / (2 * (n : ℝ))) * ∑ k : Fin n,
          ((Z₀ (Function.update x k (x k + 1)) - Z₀ x) +
            (Z₀ (Function.update x k (x k - 1)) - Z₀ x)) := by
        have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ 1 / (2 * (n : ℝ)))
        rwa [show 1 / (2 * (n : ℝ)) * (-146 * (n : ℝ) * (sqNorm n x + 2)⁻¹) =
          -73 * (sqNorm n x + 2)⁻¹ by field_simp [hn_pos.ne']; ring] at hmul
      have h1d_pos : 0 < 1 + d := by positivity
      have h1d_le : (1 + d) ^ α ≤ 2 * (sqNorm n x + 2) := by
        have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + d) hα2
        norm_num at h1; have hsq_id : sqNorm n x = d ^ 2 := rfl; nlinarith
      have h1 : (1 + d) ^ α * (sqNorm n x + 2)⁻¹ ≤ 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by linarith [sqNorm_nonneg n x])]; exact h1d_le
      have h2 : (sqNorm n x + 2)⁻¹ ≤ 2 * (1 + d) ^ (-α) := by
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h1d_pos.le (-α))
        rwa [mul_comm ((1 + d) ^ α), mul_assoc, rpow_mul_rpow_neg_self h1d_pos α, mul_one] at hmul
      linarith
  refine ⟨K, hK_pos, fun x ↦ ?_⟩
  have hfn : (fun y ↦ -K * Real.log (latticeNorm n y ^ 2 + 2)) = K • Z₀ := by
    ext y; dsimp only [Z₀, sqNorm, Pi.smul_apply, smul_eq_mul]; ring
  rw [hfn, weightedGraphLaplacian_smul]
  have hmul := mul_le_mul_of_nonneg_left (hZ₀_lap x) hK_pos.le
  have hKC : K * (-146 * (1 + latticeNorm n x) ^ (-α)) = -(c₀ * (1 + latticeNorm n x) ^ (-α)) := by
    dsimp only [K]; norm_num; ring
  linarith [hV x]

private lemma shift_rpow_neg_contDiffOn {K γ : ℝ} :
    ContDiffOn ℝ 3 (fun t : ℝ ↦ (K + t) ^ (-γ)) (Set.Ioi (-K)) :=
  (contDiffOn_const.add contDiffOn_id).rpow_const_of_ne
    fun _ hx ↦ ne_of_gt (by simp only [id]; linarith [Set.mem_Ioi.mp hx])

private lemma shift_rpow_neg_deriv1 {K γ t : ℝ} (ht : -K < t) :
    HasDerivAt (fun s : ℝ ↦ (K + s) ^ (-γ)) (-γ * (K + t) ^ (-γ - 1)) t := by
  simpa [Function.comp_def, mul_one] using
    (Real.hasDerivAt_rpow_const (p := -γ) (Or.inl (by linarith : K + t ≠ 0))).comp t
      ((hasDerivAt_id t).const_add K)

private lemma shift_rpow_neg_deriv2 {K γ t : ℝ} (ht : -K < t) :
    HasDerivAt (fun s : ℝ ↦ -γ * (K + s) ^ (-γ - 1)) (γ * (γ + 1) * (K + t) ^ (-γ - 2)) t := by
  exact (((Real.hasDerivAt_rpow_const (p := -γ - 1) (Or.inl (by linarith : K + t ≠ 0))).comp t
    ((hasDerivAt_id t).const_add K)).const_mul (-γ)).congr_deriv (by
      simp only [mul_one, show -γ - 1 - 1 = -γ - 2 by ring]; ring)

private lemma shift_rpow_neg_deriv3 {K γ t : ℝ} (ht : -K < t) :
    HasDerivAt (fun s : ℝ ↦ γ * (γ + 1) * (K + s) ^ (-γ - 2))
      (-γ * (γ + 1) * (γ + 2) * (K + t) ^ (-γ - 3)) t := by
  exact (((Real.hasDerivAt_rpow_const (p := -γ - 2) (Or.inl (by linarith : K + t ≠ 0))).comp t
    ((hasDerivAt_id t).const_add K)).const_mul (γ * (γ + 1))).congr_deriv (by
      simp only [mul_one, show -γ - 2 - 1 = -γ - 3 by ring]; ring)

/-- For $n \ge 3$, $\alpha > 2$, and $0 < V(x) \le c_0 (1 + |x|)^{-\alpha}$ on $\mathbb{Z}^n$,
there exist $\sigma > 0$, $K > 0$, and $\gamma > 0$ such that
$h(x) := \sigma / (K + |x|^2)^\gamma$ satisfies $\Delta h(x) \le -V(x)$ for every
$x \in \mathbb{Z}^n$ with $|x| \ge 1$. -/
theorem lattice_inv_power_supersol {n : ℕ} (hn : 3 ≤ n) {α c₀ : ℝ} (hα2 : 2 < α) (hc₀ : 0 < c₀)
    {V : (Fin n → ℤ) → ℝ} (hV : ∀ x, 0 < V x ∧ V x ≤ c₀ * (1 + latticeNorm n x) ^ (-α)) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ K : ℝ, 0 < K ∧ ∃ γ : ℝ, 0 < γ ∧
      ∀ x, 1 ≤ latticeNorm n x →
        weightedGraphLaplacian (latticeWeight n) (latticeMeasure n)
          (fun y ↦ σ / (K + latticeNorm n y ^ 2) ^ γ) x ≤ -V x := by
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let γ : ℝ := min (((n : ℝ) - 2) / 4) ((α - 2) / 4)
  have hγ_pos : 0 < γ := lt_min (by linarith) (by linarith)
  have hγ_n : 2 * (γ + 1) < (n : ℝ) := by have : γ ≤ ((n : ℝ) - 2) / 4 := min_le_left _ _; linarith
  have hγ_α : 2 * γ + 2 ≤ α := by have : γ ≤ (α - 2) / 4 := min_le_right _ _; linarith
  let δ₀ : ℝ := γ - 2 * γ * (γ + 1) / (n : ℝ)
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; rw [sub_pos, div_lt_iff₀ hn_pos]; nlinarith
  let C₃ : ℝ := γ * (γ + 1) * (γ + 2) / 6 * (4 : ℝ) ^ (γ + 3) * 27
  have hC₃_pos : 0 < C₃ := by positivity
  let K : ℝ := max 1 ((γ + 1) / 2 + C₃ ^ 2 / (2 * δ₀ * γ) + 1)
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  have hK_quad : C₃ ^ 2 / (2 * δ₀) ≤ γ * K - γ * (γ + 1) / 2 := by
    have h2 := mul_le_mul_of_nonneg_left (le_max_right 1 ((γ + 1) / 2 + C₃ ^ 2 / (2 * δ₀ * γ) + 1) :
      (γ + 1) / 2 + C₃ ^ 2 / (2 * δ₀ * γ) + 1 ≤ K) hγ_pos.le
    rw [show γ * ((γ + 1) / 2 + C₃ ^ 2 / (2 * δ₀ * γ) + 1) =
      γ * (γ + 1) / 2 + C₃ ^ 2 / (2 * δ₀) + γ by field_simp [hδ₀_pos.ne', hγ_pos.ne']] at h2
    linarith
  let c_eff : ℝ := (δ₀ / 8) * (K + 1) ^ (-γ - 2)
  have hc_eff_pos : 0 < c_eff := mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
  let σ : ℝ := c₀ / c_eff + 1; have hσ_pos : 0 < σ := by positivity
  have hσ_ge : c₀ ≤ σ * c_eff := by
    have h2 := mul_le_mul_of_nonneg_right (by dsimp only [σ]; linarith : c₀ / c_eff ≤ σ)
      hc_eff_pos.le
    rwa [div_mul_cancel₀ c₀ hc_eff_pos.ne'] at h2
  refine ⟨σ, hσ_pos, K, hK_pos, γ, hγ_pos, fun x hx1 ↦ ?_⟩
  set d := latticeNorm n x
  let h₀ : (Fin n → ℤ) → ℝ := fun y ↦ (K + sqNorm n y) ^ (-γ)
  have hh_eq : (fun y ↦ σ / (K + latticeNorm n y ^ 2) ^ γ) = σ • h₀ := by
    ext y; dsimp only [h₀, sqNorm, Pi.smul_apply, smul_eq_mul]
    rw [div_eq_mul_inv, ← Real.rpow_neg (by linarith [sq_nonneg (latticeNorm n y)])]
  rw [hh_eq, weightedGraphLaplacian_smul, weightedGraphLaplacian_lattice (by omega)]
  have hsub : ∀ y : Fin n → ℤ, Set.uIcc (sqNorm n x) (sqNorm n y) ⊆ Set.Ioi (-K) := fun y z hz ↦ by
    rw [Set.mem_Ioi]; have := sqNorm_nonneg n x; have := sqNorm_nonneg n y
    rcases Set.mem_uIcc.mp hz with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hbase_pos : 0 < K + sqNorm n x := by linarith [sqNorm_nonneg n x]
  have htaylor_nb : ∀ y : Fin n → ℤ,
      (SimpleGraph.intLatticeGraph n).Adj x y → sqNorm n x ≠ sqNorm n y →
      h₀ y - h₀ x ≤ -γ * (K + sqNorm n x) ^ (-γ - 1) * (sqNorm n y - sqNorm n x) +
        γ * (γ + 1) * (K + sqNorm n x) ^ (-γ - 2) * (sqNorm n y - sqNorm n x) ^ 2 / 2 +
        C₃ * d * (K + sqNorm n x) ^ (-γ - 2) := by
    intro y hadj hne
    obtain ⟨η, hη, hexp⟩ := taylor_three_of_contDiffOn isOpen_Ioi
      (shift_rpow_neg_contDiffOn (K := K) (γ := γ))
      (fun _ hz ↦ shift_rpow_neg_deriv1 (K := K) (γ := γ) hz)
      (fun _ hz ↦ shift_rpow_neg_deriv2 (K := K) (γ := γ) hz)
      (fun _ hz ↦ shift_rpow_neg_deriv3 (K := K) (γ := γ) hz)
      (Set.mem_Ioi.mpr (by linarith : -K < sqNorm n x)) (hsub y) hne
    have hη_ge := eta_ge_latticeNorm_sub_one_sq hadj hx1 hη
    have hKη_ge : (K + sqNorm n x) / 4 ≤ K + η := by
      have hsq_id : sqNorm n x = d ^ 2 := rfl; nlinarith [sq_nonneg (3 * d - 4)]
    have hη_rpow : (K + η) ^ (-γ - 3) ≤ (4 : ℝ) ^ (γ + 3) * (K + sqNorm n x) ^ (-γ - 3) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hKη_ge (by linarith : -γ - 3 ≤ 0)
      have h2 : ((K + sqNorm n x) / 4) ^ (-γ - 3) =
          (4 : ℝ) ^ (γ + 3) * (K + sqNorm n x) ^ (-γ - 3) := by
        rw [div_eq_mul_inv, Real.mul_rpow hbase_pos.le (by norm_num),
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
          show -(-γ - 3) = γ + 3 by ring, mul_comm]
      exact h1.trans_eq h2
    have hcube := (abs_sqNorm_neighbor_diff_cube_bound hadj hx1
      (Real.rpow_nonneg (by linarith : 0 ≤ K + η) (-γ - 3)) hη_rpow).1
    have hsplit : (K + sqNorm n x) ^ (-γ - 3) =
        (K + sqNorm n x)⁻¹ * (K + sqNorm n x) ^ (-γ - 2) := by
      rw [show -γ - 3 = -1 + (-γ - 2) by ring, Real.rpow_add hbase_pos, Real.rpow_neg_one]
    have hd2_le : d ^ 2 ≤ K + sqNorm n x := by have hsq_id : sqNorm n x = d ^ 2 := rfl; linarith
    have hinv_d3 : (K + sqNorm n x)⁻¹ * d ^ 3 ≤ d := by
      rw [← div_eq_inv_mul, div_le_iff₀ hbase_pos]; nlinarith [show d ^ 3 = d * d ^ 2 by ring]
    have hsimp : ((4 : ℝ) ^ (γ + 3) * (K + sqNorm n x) ^ (-γ - 3)) * (27 * d ^ 3) ≤
        (4 : ℝ) ^ (γ + 3) * 27 * d * (K + sqNorm n x) ^ (-γ - 2) := by
      rw [hsplit, show (4 : ℝ) ^ (γ + 3) * ((K + sqNorm n x)⁻¹ * (K + sqNorm n x) ^ (-γ - 2)) *
        (27 * d ^ 3) = ((4 : ℝ) ^ (γ + 3) * 27) * ((K + sqNorm n x)⁻¹ * d ^ 3) *
          (K + sqNorm n x) ^ (-γ - 2) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_d3 (by positivity))
        (Real.rpow_nonneg hbase_pos.le _)
    have hlow : -((4 : ℝ) ^ (γ + 3) * 27 * d * (K + sqNorm n x) ^ (-γ - 2)) ≤
        (K + η) ^ (-γ - 3) * (sqNorm n y - sqNorm n x) ^ 3 := by
      dsimp only [d] at hcube hsimp; linarith
    have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ γ * (γ + 1) * (γ + 2) / 6)
    have hrem_le : -γ * (γ + 1) * (γ + 2) * (K + η) ^ (-γ - 3) *
        (sqNorm n y - sqNorm n x) ^ 3 / 6 ≤ C₃ * d * (K + sqNorm n x) ^ (-γ - 2) := by
      dsimp only [C₃, d] at hmul ⊢; linarith
    dsimp only [h₀]; rw [hexp]; linarith
  have hsum_le : ∑ k : Fin n, ((h₀ (Function.update x k (x k + 1)) - h₀ x) +
      (h₀ (Function.update x k (x k - 1)) - h₀ x)) ≤
      -γ * (K + sqNorm n x) ^ (-γ - 1) * (2 * (n : ℝ)) +
        γ * (γ + 1) * (K + sqNorm n x) ^ (-γ - 2) * (8 * sqNorm n x + 2 * (n : ℝ)) / 2 +
        2 * (n : ℝ) * (C₃ * d * (K + sqNorm n x) ^ (-γ - 2)) := by
    let term (k : Fin n) : ℝ :=
      -γ * (K + sqNorm n x) ^ (-γ - 1) * ((sqNorm n (Function.update x k (x k + 1)) - sqNorm n x) +
        (sqNorm n (Function.update x k (x k - 1)) - sqNorm n x)) +
        γ * (γ + 1) * (K + sqNorm n x) ^ (-γ - 2) *
          ((sqNorm n (Function.update x k (x k + 1)) - sqNorm n x) ^ 2 +
            (sqNorm n (Function.update x k (x k - 1)) - sqNorm n x) ^ 2) / 2 +
        2 * (C₃ * d * (K + sqNorm n x) ^ (-γ - 2))
    have hup : ∑ k : Fin n, ((h₀ (Function.update x k (x k + 1)) - h₀ x) +
        (h₀ (Function.update x k (x k - 1)) - h₀ x)) ≤ ∑ k : Fin n, term k :=
      Finset.sum_le_sum fun (k : Fin n) _ ↦ by
        have hk1 := htaylor_nb _ (intLatticeGraph_adj_update_add_one x k) (sqNorm_neighbor_ne x k).1
        have hk2 := htaylor_nb _ (intLatticeGraph_adj_update_sub_one x k) (sqNorm_neighbor_ne x k).2
        dsimp only [term]; rw [mul_add, mul_add, add_div]; linarith
    have hrhs_eq : ∑ k : Fin n, term k = -γ * (K + sqNorm n x) ^ (-γ - 1) * (2 * (n : ℝ)) +
        γ * (γ + 1) * (K + sqNorm n x) ^ (-γ - 2) * (8 * sqNorm n x + 2 * (n : ℝ)) / 2 +
        2 * (n : ℝ) * (C₃ * d * (K + sqNorm n x) ^ (-γ - 2)) := by
      dsimp only [term]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        ← Finset.mul_sum, sum_sqNorm_neighbor_diff, sum_sqNorm_neighbor_diff_sq, sum_const_fin]
      ring
    exact hup.trans_eq hrhs_eq
  have hsplit1 : (K + sqNorm n x) ^ (-γ - 1) = (K + sqNorm n x) * (K + sqNorm n x) ^ (-γ - 2) := by
    rw [show -γ - 1 = 1 + (-γ - 2) by ring, Real.rpow_add hbase_pos, Real.rpow_one]
  have hA_nn : 0 ≤ (K + sqNorm n x) ^ (-γ - 2) := Real.rpow_nonneg hbase_pos.le _
  have havg_le : (1 / (2 * (n : ℝ))) * ∑ k : Fin n,
      ((h₀ (Function.update x k (x k + 1)) - h₀ x) + (h₀ (Function.update x k (x k - 1)) - h₀ x)) ≤
      -(δ₀ / 2) * d ^ 2 * (K + sqNorm n x) ^ (-γ - 2) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (2 * (n : ℝ)))
    have hrew : (1 / (2 * (n : ℝ))) * (-γ * (K + sqNorm n x) ^ (-γ - 1) * (2 * (n : ℝ)) +
        γ * (γ + 1) * (K + sqNorm n x) ^ (-γ - 2) * (8 * sqNorm n x + 2 * (n : ℝ)) / 2 +
        2 * (n : ℝ) * (C₃ * d * (K + sqNorm n x) ^ (-γ - 2))) =
        (-δ₀ * d ^ 2 - (γ * K - γ * (γ + 1) / 2) + C₃ * d) * (K + sqNorm n x) ^ (-γ - 2) := by
      rw [hsplit1]; have hsq_id : sqNorm n x = d ^ 2 := rfl
      dsimp only [δ₀]; rw [hsq_id]; field_simp [hn_pos.ne']; ring
    rw [hrew] at hmul
    have hquad_d : -δ₀ * d ^ 2 - (γ * K - γ * (γ + 1) / 2) + C₃ * d ≤ -(δ₀ / 2) * d ^ 2 := by
      have hsq_nn : 0 ≤ (δ₀ / 2) * (d - C₃ / δ₀) ^ 2 := by positivity
      have hid : -δ₀ * d ^ 2 - (γ * K - γ * (γ + 1) / 2) + C₃ * d =
          -(δ₀ / 2) * d ^ 2 - (δ₀ / 2) * (d - C₃ / δ₀) ^ 2 -
            ((γ * K - γ * (γ + 1) / 2) - C₃ ^ 2 / (2 * δ₀)) := by field_simp [hδ₀_pos.ne']; ring
      rw [hid]; exact (sub_le_self _ (sub_nonneg.mpr hK_quad)).trans (sub_le_self _ hsq_nn)
    exact hmul.trans (mul_le_mul_of_nonneg_right hquad_d hA_nn)
  have h1d_pos : 0 < 1 + d := by positivity
  have h1d_ge1 : 1 ≤ 1 + d := le_add_of_nonneg_right (latticeNorm_nonneg n x)
  have hdecay : c_eff * (1 + d) ^ (-α) ≤ (δ₀ / 2) * d ^ 2 * (K + sqNorm n x) ^ (-γ - 2) := by
    have hKsq_le : K + sqNorm n x ≤ (K + 1) * (1 + d) ^ 2 := by
      have hsq_le := pow_le_pow_left₀ (latticeNorm_nonneg n x)
        (le_add_of_nonneg_left zero_le_one : d ≤ 1 + d) 2
      rw [add_mul, one_mul]
      exact add_le_add (le_mul_of_one_le_right hK_pos.le (one_le_pow₀ h1d_ge1)) hsq_le
    have hA_ge := Real.rpow_le_rpow_of_nonpos hbase_pos hKsq_le (by linarith : -γ - 2 ≤ 0)
    have hprod_rpow : ((K + 1) * (1 + d) ^ 2) ^ (-γ - 2) =
        (K + 1) ^ (-γ - 2) * (1 + d) ^ (-2 * γ - 4) := by
      rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast,
        ← Real.rpow_mul h1d_pos.le]
      congr 2; push_cast; ring
    have hd2_ge : (1 + d) ^ 2 / 4 ≤ d ^ 2 := by nlinarith
    have hmul1 : ((δ₀ / 2) * ((1 + d) ^ 2 / 4)) * ((K + 1) ^ (-γ - 2) * (1 + d) ^ (-2 * γ - 4)) ≤
        (δ₀ / 2) * d ^ 2 * (K + sqNorm n x) ^ (-γ - 2) := by
      rw [← hprod_rpow]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hd2_ge (by positivity))
        hA_ge (Real.rpow_nonneg (by positivity) _) (by positivity)
    have hrew2 : ((δ₀ / 2) * ((1 + d) ^ 2 / 4)) * ((K + 1) ^ (-γ - 2) * (1 + d) ^ (-2 * γ - 4)) =
        c_eff * (1 + d) ^ (-2 * γ - 2) := by
      have hp : (1 + d) ^ (2 : ℝ) * (1 + d) ^ (-2 * γ - 4) = (1 + d) ^ (-2 * γ - 2) := by
        rw [← Real.rpow_add h1d_pos]; congr 1; ring
      have hc : (δ₀ / 2) * ((1 + d) ^ 2 / 4) = (δ₀ / 8) * (1 + d) ^ (2 : ℝ) := by
        rw [← Real.rpow_natCast (1 + d) 2]; norm_num; ring
      rw [hc, mul_assoc (δ₀ / 8), ← mul_assoc ((1 + d) ^ (2 : ℝ)),
        mul_comm ((1 + d) ^ (2 : ℝ)) ((K + 1) ^ (-γ - 2)), mul_assoc ((K + 1) ^ (-γ - 2)),
        hp, ← mul_assoc]
    have hmul2 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1d_ge1
      (by linarith : -α ≤ -2 * γ - 2)) hc_eff_pos.le
    rw [hrew2] at hmul1; exact hmul2.trans hmul1
  have hdec_neg : -(δ₀ / 2) * d ^ 2 * (K + sqNorm n x) ^ (-γ - 2) ≤ -(c_eff * (1 + d) ^ (-α)) := by
    have := neg_le_neg hdecay; rwa [← neg_mul, ← neg_mul] at this
  have h1 := (mul_le_mul_of_nonneg_left (havg_le.trans hdec_neg) hσ_pos.le).trans_eq (mul_neg _ _)
  have h2 := neg_le_neg ((mul_le_mul_of_nonneg_right hσ_ge
    (Real.rpow_nonneg h1d_pos.le (-α))).trans_eq (mul_assoc σ c_eff _))
  exact h1.trans (h2.trans (neg_le_neg (hV x).2))

end LatticeBarriers

section LatticeMainTheorems

/-- Radial growth-scale function $Z(x)$ on $\mathbb{Z}^n$:
$-|x|^{2 - \alpha}$ for $\alpha < 2$, and $-\log |x|$ for $\alpha \ge 2$. -/
@[expose] noncomputable def latticeZRadial (n : ℕ) (α : ℝ) (x : Fin n → ℤ) : ℝ :=
  if α < 2 then -(latticeNorm n x) ^ (2 - α) else -Real.log (latticeNorm n x)

/-- Definitional unfolding of `latticeZRadial`. -/
lemma latticeZRadial_def (n : ℕ) (α : ℝ) (x : Fin n → ℤ) : latticeZRadial n α x =
    if α < 2 then -(latticeNorm n x) ^ (2 - α) else -Real.log (latticeNorm n x) := rfl

/-- Pointwise evaluation of `latticeZRadial`. -/
@[simp] lemma latticeZRadial_apply (n : ℕ) (α : ℝ) (x : Fin n → ℤ) : latticeZRadial n α x =
    if α < 2 then -(latticeNorm n x) ^ (2 - α) else -Real.log (latticeNorm n x) := rfl

private lemma limsup_le_zero_of_eventually_lt_lattice {α : Type*} {F : Filter α} {g : α → ℝ}
    (h : ∀ y : ℝ, 0 < y → ∀ᶠ x in F, g x < y) : Filter.limsup g F ≤ 0 := by
  by_cases hbdd : BddBelow {a : ℝ | ∀ᶠ x in F, g x ≤ a}
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]; exact csInf_le hbdd ((h ε hε).mono fun _ hx ↦ hx.le)
  · rw [Filter.limsup_eq, Real.sInf_of_not_bddBelow hbdd]

private lemma limsup_le_zero_of_scale_dom_lattice {α : Type*} {F : Filter α} {u Z Ztilde : α → ℝ}
    {M : ℝ} (hM : 0 < M) (hdom : ∀ᶠ x in F, M * |Ztilde x| ≤ |Z x| ∧ 0 < |Ztilde x|)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) F (fun x ↦ u x / |Ztilde x|))
    (hlim : Filter.limsup (fun x ↦ u x / |Ztilde x|) F ≤ 0) :
    Filter.IsBoundedUnder (· ≤ ·) F (fun x ↦ u x / |Z x|) ∧
      Filter.limsup (fun x ↦ u x / |Z x|) F ≤ 0 := by
  have hpt : ∀ᶠ x in F, u x / |Z x| ≤ max (M⁻¹ * (u x / |Ztilde x|)) 0 :=
    hdom.mono fun x ⟨hMZ, hZt_pos⟩ ↦ by
      have hZ_pos : 0 < |Z x| := lt_of_lt_of_le (mul_pos hM hZt_pos) hMZ
      by_cases hu : u x ≤ 0
      · exact le_max_of_le_right (div_nonpos_of_nonpos_of_nonneg hu hZ_pos.le)
      · push Not at hu
        have h1 := div_le_div_of_nonneg_left hu.le (mul_pos hM hZt_pos) hMZ
        rw [show u x / (M * |Ztilde x|) = M⁻¹ * (u x / |Ztilde x|) by
          field_simp [hM.ne', hZt_pos.ne']] at h1
        exact le_max_of_le_left h1
  refine ⟨?_, limsup_le_zero_of_eventually_lt_lattice fun b hb ↦ ?_⟩
  · obtain ⟨B, hB⟩ := hbdd; refine ⟨max (M⁻¹ * B) 0, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hpt, Filter.eventually_map.mp hB] with x hx1 hx2
    exact hx1.trans (max_le_max (mul_le_mul_of_nonneg_left hx2 (inv_nonneg.mpr hM.le)) le_rfl)
  · have hev := Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim (mul_pos hM hb)) hbdd
    filter_upwards [hpt, hev] with x hx_pt hx_lt
    have hmul := mul_lt_mul_of_pos_left hx_lt (inv_pos.mpr hM)
    rw [inv_mul_cancel_left₀ hM.ne'] at hmul; exact lt_of_le_of_lt hx_pt (max_lt hmul hb)

private lemma isBoundedUnder_and_limsup_le_zero_of_tendsto_lattice {α : Type*} {F : Filter α}
    {w Z : α → ℝ} (hlim : Filter.Tendsto (fun x ↦ w x / Z x) F (nhds 0)) :
    Filter.IsBoundedUnder (· ≤ ·) F (fun x ↦ w x / |Z x|) ∧
      Filter.limsup (fun x ↦ w x / |Z x|) F ≤ 0 := by
  have habs : Filter.Tendsto (fun x ↦ |w x| / |Z x|) F (nhds 0) := by
    have h1 := hlim.abs; rw [abs_zero] at h1; exact h1.congr fun x ↦ abs_div (w x) (Z x)
  have hpt : ∀ x : α, w x / |Z x| ≤ |w x| / |Z x| :=
    fun x ↦ div_le_div_of_nonneg_right (le_abs_self (w x)) (abs_nonneg (Z x))
  obtain ⟨B, hB⟩ := habs.isBoundedUnder_le
  exact ⟨⟨B, Filter.eventually_map.mpr ((Filter.eventually_map.mp hB).mono fun _ hx ↦
    (hpt _).trans hx)⟩, limsup_le_zero_of_eventually_lt_lattice fun _ hε ↦
    (habs.eventually (gt_mem_nhds hε)).mono fun _ hx ↦ lt_of_le_of_lt (hpt _) hx⟩

private theorem phragmen_lindelof_lattice_of_barrier {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    {V u Z : (Fin n → ℤ) → ℝ} (hV_nn : ∀ x, 0 ≤ V x) (hZ_bdd : BddAbove (Set.range Z))
    (hZ_lap : ∀ x, -V x ≤ weightedGraphLaplacian (latticeWeight n) (latticeMeasure n) Z x)
    (hZ_lim : Filter.Tendsto Z (Filter.atTop.comap (latticeNorm n)) Filter.atBot)
    {M : ℝ} (hM : 0 < M)
    (hdom : ∀ᶠ y in Filter.atTop.comap (latticeNorm n),
      M * |latticeZRadial n α y| ≤ |Z y| ∧ 0 < |latticeZRadial n α y|)
    (hu_sub : IsSubsol (latticeWeight n) (latticeMeasure n) V Set.univ 0 u)
    (hu_bdd : Filter.IsBoundedUnder (· ≤ ·) (Filter.atTop.comap (latticeNorm n))
      (fun x ↦ u x / |latticeZRadial n α x|))
    (hu_growth : Filter.limsup (fun x ↦ u x / |latticeZRadial n α x|)
      (Filter.atTop.comap (latticeNorm n)) ≤ 0) : ∀ x : Fin n → ℤ, u x ≤ 0 := by
  have _ : Infinite (Fin n → ℤ) := infinite_intLattice hn
  let _ : PseudoMetricSpace (Fin n → ℤ) := (latticeEuclideanMetric n).toPseudoMetricSpace
  have hdist0 (y : Fin n → ℤ) : dist y 0 = latticeNorm n y := (latticeNorm_eq_dist n y).symm
  obtain ⟨hbdd_Z, hlim_Z⟩ := limsup_le_zero_of_scale_dom_lattice hM hdom hu_bdd hu_growth
  exact phragmen_lindelof_general (isGraphWeight_latticeWeight n) (locallyFinite_latticeWeight n)
    (connected_supportGraph_latticeWeight n) (pos_latticeMeasure hn) hV_nn 0
    (finite_ball_latticeEuclideanMetric n 0) hZ_bdd hZ_lap (by simpa only [hdist0] using hZ_lim)
    hu_sub (by simpa only [hdist0] using hbdd_Z) (by simpa only [hdist0] using hlim_Z)

/-- On $\mathbb{Z}^n$ ($n \ge 1$) with Euclidean norm, if $V(x) \ge c_0 (1 + |x|)^{-\alpha}$ for
some $\alpha \in [0, 2]$ and $c_0 > 0$, and $u$ is a global subsolution of $\Delta u - V u = 0$
whose ratio $u(x) / |Z(x)|$ is bounded above at infinity and satisfies
$\limsup_{|x| \to \infty} u(x) / |Z(x)| \le 0$, then $u(x) \le 0$ for all $x \in \mathbb{Z}^n$. -/
theorem phragmen_lindelof_lattice {n : ℕ} (hn : 1 ≤ n) {α c₀ : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    (hc₀ : 0 < c₀) {V : (Fin n → ℤ) → ℝ} (hV : ∀ x, c₀ * (1 + latticeNorm n x) ^ (-α) ≤ V x)
    {u : (Fin n → ℤ) → ℝ} (hu_sub : IsSubsol (latticeWeight n) (latticeMeasure n) V Set.univ 0 u)
    (hu_bdd : Filter.IsBoundedUnder (· ≤ ·) (Filter.atTop.comap (latticeNorm n))
      (fun x ↦ u x / |latticeZRadial n α x|))
    (hu_growth : Filter.limsup (fun x ↦ u x / |latticeZRadial n α x|)
      (Filter.atTop.comap (latticeNorm n)) ≤ 0) :
    ∀ x : Fin n → ℤ, u x ≤ 0 := by
  have hV_nn : ∀ x : Fin n → ℤ, 0 ≤ V x := fun x ↦
    (mul_nonneg hc₀.le (Real.rpow_nonneg (by linarith [latticeNorm_nonneg n x]) _)).trans (hV x)
  by_cases hα_lt : α < 2
  · obtain ⟨K, hK0, hZ_lap⟩ := lattice_power_subsol_critical hn hα0 hα_lt hc₀ hV
    let Z : (Fin n → ℤ) → ℝ := fun y ↦ -K * latticeNorm n y ^ (2 - α) - 1
    have hZ_bdd : BddAbove (Set.range Z) := ⟨-1, by
      rintro _ ⟨y, rfl⟩
      have := Real.rpow_nonneg (latticeNorm_nonneg n y) (2 - α); dsimp only [Z]; nlinarith⟩
    have hZ_lim : Filter.Tendsto Z (Filter.atTop.comap (latticeNorm n)) Filter.atBot := by
      have hrad : Filter.Tendsto (fun r : ℝ ↦ -K * r ^ (2 - α) - 1) Filter.atTop Filter.atBot :=
        (Filter.tendsto_atBot_add_const_right Filter.atTop (-1) (Filter.tendsto_neg_atTop_atBot.comp
          ((tendsto_rpow_atTop (by linarith : 0 < 2 - α)).const_mul_atTop hK0))).congr
            fun r ↦ by simp; ring
      exact hrad.comp Filter.tendsto_comap
    have hdom : ∀ᶠ y in Filter.atTop.comap (latticeNorm n),
        K * |latticeZRadial n α y| ≤ |Z y| ∧ 0 < |latticeZRadial n α y| := by
      rw [Filter.eventually_comap]
      refine Filter.Eventually.mono (Filter.eventually_ge_atTop (3 : ℝ)) fun r hr y hry ↦ ?_
      have hzt_pos : 0 < latticeNorm n y ^ (2 - α) := Real.rpow_pos_of_pos (by linarith) _
      have hzt : |latticeZRadial n α y| = latticeNorm n y ^ (2 - α) := by
        simp only [latticeZRadial_apply, hα_lt, reduceIte, abs_neg, abs_of_pos hzt_pos]
      have hz : |Z y| = K * latticeNorm n y ^ (2 - α) + 1 := by
        rw [abs_of_neg (by dsimp only [Z]; nlinarith)]; dsimp only [Z]; ring
      rw [hzt, hz]; exact ⟨by nlinarith, hzt_pos⟩
    exact phragmen_lindelof_lattice_of_barrier hn hV_nn hZ_bdd hZ_lap hZ_lim hK0 hdom
      hu_sub hu_bdd hu_growth
  · have hα_eq : α = 2 := le_antisymm hα2 (not_lt.mp hα_lt); subst hα_eq
    obtain ⟨K, hK0, hZ_lap⟩ := lattice_log_subsol hn hα0 le_rfl hc₀ hV
    let Z : (Fin n → ℤ) → ℝ := fun y ↦ -K * Real.log (latticeNorm n y ^ 2 + 2)
    have hZ_bdd : BddAbove (Set.range Z) := ⟨0, by
      rintro _ ⟨y, rfl⟩
      have := Real.log_nonneg (by linarith [sq_nonneg (latticeNorm n y)] :
        1 ≤ latticeNorm n y ^ 2 + 2)
      dsimp only [Z]; nlinarith⟩
    have hZ_lim : Filter.Tendsto Z (Filter.atTop.comap (latticeNorm n)) Filter.atBot := by
      have hsq : Filter.Tendsto (fun r : ℝ ↦ r ^ 2 + 2) Filter.atTop Filter.atTop :=
        (Filter.tendsto_atTop_add_const_right Filter.atTop 2
          (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2))).congr fun r ↦ by norm_num
      have hrad : Filter.Tendsto (fun r : ℝ ↦ -K * Real.log (r ^ 2 + 2))
          Filter.atTop Filter.atBot :=
        (Filter.tendsto_neg_atTop_atBot.comp
          ((Real.tendsto_log_atTop.comp hsq).const_mul_atTop hK0)).congr fun r ↦ by simp
      exact hrad.comp Filter.tendsto_comap
    have hdom : ∀ᶠ y in Filter.atTop.comap (latticeNorm n),
        K * |latticeZRadial n 2 y| ≤ |Z y| ∧ 0 < |latticeZRadial n 2 y| := by
      rw [Filter.eventually_comap]
      refine Filter.Eventually.mono (Filter.eventually_ge_atTop (3 : ℝ)) fun r hr y hry ↦ ?_
      have hlog_pos : 0 < Real.log (latticeNorm n y) := Real.log_pos (by linarith)
      have hlog_le : Real.log (latticeNorm n y) ≤ Real.log (latticeNorm n y ^ 2 + 2) :=
        Real.log_le_log (by linarith) (by nlinarith)
      have hzt : |latticeZRadial n 2 y| = Real.log (latticeNorm n y) := by
        simp only [latticeZRadial_apply, lt_irrefl, reduceIte, abs_neg, abs_of_pos hlog_pos]
      have hz : |Z y| = K * Real.log (latticeNorm n y ^ 2 + 2) := by
        rw [abs_of_neg (by dsimp only [Z]; nlinarith [hlog_pos.trans_le hlog_le])]
        dsimp only [Z]; ring
      rw [hzt, hz]; exact ⟨mul_le_mul_of_nonneg_left hlog_le hK0.le, hlog_pos⟩
    exact phragmen_lindelof_lattice_of_barrier hn hV_nn hZ_bdd hZ_lap hZ_lim hK0 hdom
      hu_sub hu_bdd hu_growth

/-- Under the hypotheses of `phragmen_lindelof_lattice`, there exists at most one global
solution $u$ of $\Delta u - V u = f$ on $\mathbb{Z}^n$ ($n \ge 1$) satisfying
$\lim_{|x| \to +\infty} u(x) / Z(x) = 0$. -/
theorem uniqueness_lattice {n : ℕ} (hn : 1 ≤ n) {α c₀ : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    (hc₀ : 0 < c₀) {V f : (Fin n → ℤ) → ℝ} (hV : ∀ x, c₀ * (1 + latticeNorm n x) ^ (-α) ≤ V x)
    {u₁ u₂ : (Fin n → ℤ) → ℝ}
    (hu₁ : IsSol (latticeWeight n) (latticeMeasure n) V Set.univ f u₁)
    (hu₂ : IsSol (latticeWeight n) (latticeMeasure n) V Set.univ f u₂)
    (hu₁_lim : Filter.Tendsto (fun x ↦ u₁ x / latticeZRadial n α x)
      (Filter.atTop.comap (latticeNorm n)) (nhds 0))
    (hu₂_lim : Filter.Tendsto (fun x ↦ u₂ x / latticeZRadial n α x)
      (Filter.atTop.comap (latticeNorm n)) (nhds 0)) : u₁ = u₂ := by
  have hdiff : ∀ (w₁ w₂ : (Fin n → ℤ) → ℝ),
      IsSol (latticeWeight n) (latticeMeasure n) V Set.univ f w₁ →
      IsSol (latticeWeight n) (latticeMeasure n) V Set.univ f w₂ →
      Filter.Tendsto (fun x ↦ w₁ x / latticeZRadial n α x)
        (Filter.atTop.comap (latticeNorm n)) (nhds 0) →
      Filter.Tendsto (fun x ↦ w₂ x / latticeZRadial n α x)
        (Filter.atTop.comap (latticeNorm n)) (nhds 0) →
      ∀ x, w₁ x - w₂ x ≤ 0 := fun w₁ w₂ hw₁ hw₂ hl₁ hl₂ ↦ by
    have hsub : IsSubsol (latticeWeight n) (latticeMeasure n) V Set.univ 0 (w₁ - w₂) := by
      simpa only [sub_self] using isSubsol_sub (isGraphWeight_latticeWeight n)
        (locallyFinite_latticeWeight n) hw₁.1 hw₂.2
    have hlim : Filter.Tendsto (fun x ↦ (w₁ - w₂) x / latticeZRadial n α x)
        (Filter.atTop.comap (latticeNorm n)) (nhds 0) :=
      (sub_self (0 : ℝ)) ▸ ((hl₁.sub hl₂).congr fun x ↦ (sub_div (w₁ x) (w₂ x) _).symm)
    obtain ⟨hbdd, hsup⟩ := isBoundedUnder_and_limsup_le_zero_of_tendsto_lattice hlim
    exact phragmen_lindelof_lattice hn hα0 hα2 hc₀ hV hsub hbdd hsup
  ext x
  linarith [hdiff u₁ u₂ hu₁ hu₂ hu₁_lim hu₂_lim x, hdiff u₂ u₁ hu₂ hu₁ hu₂_lim hu₁_lim x]

/-- For $n \ge 3$ and $0 < V(x) \le c_0 (1 + |x|)^{-\alpha}$ with $\alpha > 2$ and $c_0 > 0$ on
$\mathbb{Z}^n$, there exist infinitely many bounded global solutions of $\Delta u - V u = 0$, and
for every $\gamma \in \mathbb{R}$ (positive, zero, or negative) there exists a bounded global
solution $u_\gamma$ satisfying $\lim_{|x| \to +\infty} u_\gamma(x) = \gamma$. -/
theorem optimality_lattice {n : ℕ} (hn : 3 ≤ n) {α c₀ : ℝ} (hα2 : 2 < α) (hc₀ : 0 < c₀)
    {V : (Fin n → ℤ) → ℝ} (hV : ∀ x, 0 < V x ∧ V x ≤ c₀ * (1 + latticeNorm n x) ^ (-α)) :
    {u : (Fin n → ℤ) → ℝ | IsSol (latticeWeight n) (latticeMeasure n) V Set.univ 0 u ∧
        BddAbove (Set.range (fun x ↦ |u x|))}.Infinite ∧
      ∀ γ : ℝ, ∃ u : (Fin n → ℤ) → ℝ, IsSol (latticeWeight n) (latticeMeasure n) V Set.univ 0 u ∧
        BddAbove (Set.range (fun x ↦ |u x|)) ∧
        Filter.Tendsto u (Filter.atTop.comap (latticeNorm n)) (nhds γ) := by
  have _ : Infinite (Fin n → ℤ) := infinite_intLattice (by omega)
  let _ : PseudoMetricSpace (Fin n → ℤ) := (latticeEuclideanMetric n).toPseudoMetricSpace
  have hdist0 (y : Fin n → ℤ) : dist y 0 = latticeNorm n y := (latticeNorm_eq_dist n y).symm
  obtain ⟨σ, hσ, K, hK, γ₀, hγ₀, hlap⟩ := lattice_inv_power_supersol hn hα2 hc₀ hV
  let h : (Fin n → ℤ) → ℝ := fun y ↦ σ / (K + latticeNorm n y ^ 2) ^ γ₀
  have hh_sup : IsSupersol (latticeWeight n) (latticeMeasure n) (fun _ ↦ 0)
      (Metric.ball (0 : Fin n → ℤ) 1)ᶜ (-V) h := fun x hx ↦ by
    rw [Set.mem_compl_iff, Metric.mem_ball, hdist0, not_lt] at hx
    simp only [zero_mul, sub_zero, Pi.neg_apply]; exact hlap x hx
  have hh_pos : ∀ x ∈ (Metric.ball (0 : Fin n → ℤ) 1)ᶜ, 0 < h x := fun x _ ↦
    div_pos hσ (Real.rpow_pos_of_pos (by linarith [sq_nonneg (latticeNorm n x)]) _)
  have hh_lim : Filter.Tendsto h (Filter.atTop.comap (fun x ↦ dist x 0)) (nhds 0) := by
    have h1 : Filter.Tendsto (fun r : ℝ ↦ K + r ^ 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_atTop_add_const_left Filter.atTop K
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2))).congr fun r ↦ by norm_num
    have h2 : Filter.Tendsto (fun r : ℝ ↦ σ / (K + r ^ 2) ^ γ₀) Filter.atTop (nhds 0) :=
      (mul_zero σ) ▸ ((tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hγ₀).comp h1)).const_mul
        σ).congr fun r ↦ by simp [Function.comp_def, div_eq_mul_inv]
    have hcomap : Filter.Tendsto h (Filter.atTop.comap (latticeNorm n)) (nhds 0) :=
      h2.comp Filter.tendsto_comap
    simpa only [hdist0] using hcomap
  have hex_pos : ∀ c : ℝ, 0 < c → ∃ u : (Fin n → ℤ) → ℝ,
      IsSol (latticeWeight n) (latticeMeasure n) V Set.univ 0 u ∧
        BddAbove (Set.range (fun x ↦ |u x|)) ∧
        Filter.Tendsto u (Filter.atTop.comap (latticeNorm n)) (nhds c) := fun c hc ↦ by
    obtain ⟨u, hu_sol, hu_bdd, hu_lim⟩ := exists_bounded_sol_tendsto_of_supersol
      (isGraphWeight_latticeWeight n) (locallyFinite_latticeWeight n)
      (connected_supportGraph_latticeWeight n) (pos_latticeMeasure (by omega))
      (fun x ↦ (hV x).1) 0 (finite_ball_latticeEuclideanMetric n 0) hh_sup hh_pos hh_lim hc
    exact ⟨u, hu_sol, ⟨c, (by
      rintro _ ⟨x, rfl⟩; dsimp only; rw [abs_of_nonneg (hu_bdd x).1]; exact (hu_bdd x).2)⟩,
      by simpa only [hdist0] using hu_lim⟩
  refine ⟨infinite_bounded_sol_of_supersol (isGraphWeight_latticeWeight n)
      (locallyFinite_latticeWeight n) (connected_supportGraph_latticeWeight n)
      (pos_latticeMeasure (by omega)) (fun x ↦ (hV x).1) 0
      (finite_ball_latticeEuclideanMetric n 0) hh_sup hh_pos hh_lim, fun γ ↦ ?_⟩
  rcases lt_trichotomy γ 0 with hneg | rfl | hpos
  · obtain ⟨v, hv_sol, ⟨B, hB⟩, hv_lim⟩ := hex_pos (-γ) (neg_pos.mpr hneg)
    exact ⟨-v, by simpa only [neg_zero] using isSol_neg hv_sol,
      ⟨B, (by rintro _ ⟨x, rfl⟩; simp only [Pi.neg_apply, abs_neg]; exact hB ⟨x, rfl⟩)⟩,
      (neg_neg γ).symm ▸ hv_lim.neg⟩
  · exact ⟨0, by rw [isSol_iff_eq]; intro x _; simp [weightedGraphLaplacian_zero],
      ⟨0, (by rintro _ ⟨x, rfl⟩; simp)⟩, tendsto_const_nhds⟩
  · exact hex_pos γ hpos

/-- Joint intended-domain non-vacuity witness for `phragmen_lindelof_lattice` on $\mathbb{Z}^1$
with $\alpha = 1$, $c_0 = 1$, potential $V(x) = (1 + |x|)^{-1}$, and subsolution $u(x) = -1$. -/
theorem exists_phragmen_lindelof_lattice_witness :
    ∃ (n : ℕ) (α c₀ : ℝ) (V u : (Fin n → ℤ) → ℝ),
      1 ≤ n ∧ 0 ≤ α ∧ α ≤ 2 ∧ 0 < c₀ ∧ (∀ x, c₀ * (1 + latticeNorm n x) ^ (-α) ≤ V x) ∧
        IsSubsol (latticeWeight n) (latticeMeasure n) V Set.univ 0 u ∧
        Filter.IsBoundedUnder (· ≤ ·) (Filter.atTop.comap (latticeNorm n))
          (fun x ↦ u x / |latticeZRadial n α x|) ∧
        Filter.limsup (fun x ↦ u x / |latticeZRadial n α x|)
          (Filter.atTop.comap (latticeNorm n)) ≤ 0 := by
  let V : (Fin 1 → ℤ) → ℝ := fun x ↦ (1 + latticeNorm 1 x) ^ (-(1 : ℝ))
  let u : (Fin 1 → ℤ) → ℝ := fun _ ↦ -1
  have hnonpos : ∀ x : Fin 1 → ℤ, u x / |latticeZRadial 1 1 x| ≤ 0 := fun x ↦
    div_nonpos_of_nonpos_of_nonneg (by norm_num [u]) (abs_nonneg _)
  refine ⟨1, 1, 1, V, u, le_rfl, zero_le_one, by norm_num, one_pos,
    fun x ↦ (one_mul _).le, fun x _ ↦ ?_,
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall hnonpos)⟩,
    limsup_le_zero_of_eventually_lt_lattice fun ε hε ↦
      Filter.Eventually.of_forall fun x : Fin 1 → ℤ ↦ (hnonpos x).trans_lt hε⟩
  simp only [u, weightedGraphLaplacian_const, Pi.zero_apply, zero_sub, mul_neg_one, neg_neg]
  exact Real.rpow_nonneg (by linarith [latticeNorm_nonneg 1 x]) _

/-- Joint intended-domain non-vacuity witness for `optimality_lattice` on $\mathbb{Z}^3$ with
$\alpha = 3$, $c_0 = 1$, and potential $V(x) = (1 + |x|)^{-3}$. -/
theorem exists_optimality_lattice_witness :
    ∃ (n : ℕ) (α c₀ : ℝ) (V : (Fin n → ℤ) → ℝ),
      3 ≤ n ∧ 2 < α ∧ 0 < c₀ ∧ ∀ x, 0 < V x ∧ V x ≤ c₀ * (1 + latticeNorm n x) ^ (-α) :=
  ⟨3, 3, 1, fun x ↦ (1 + latticeNorm 3 x) ^ (-(3 : ℝ)), le_rfl, by norm_num, one_pos,
    fun x ↦ ⟨Real.rpow_pos_of_pos (by linarith [latticeNorm_nonneg 3 x]) _, (one_mul _).ge⟩⟩

end LatticeMainTheorems

end Papers.arxiv_2406_06505
