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

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Combinatorics.WeightedGraph.FormalOperator
public import PaperLib.Combinatorics.WeightedGraph.Metric

/-!
# Weighted Graph Framework, Combinatorial Spheres, Radial Laplacians, and Weak Maximum Principle

This module establishes the foundational weighted-graph PDE framework for arXiv:2406.06505
(*Phragmèn-Lindelöf type theorems for elliptic equations on infinite graphs* by Stefano Biagi and
Fabio Punzo): the normalized weighted degree, the $\mu$-weighted graph Laplacian $\Delta$,
combinatorial distance $\rho(x, y)$, distance $\rho(x, \Omega)$ to a nonempty set $\Omega$,
combinatorial spheres $S_r(\Omega)$, outer and inner degrees $\mathfrak{D}_+, \mathfrak{D}_-$,
spherically symmetric functions and weakly symmetric graphs, the radial Laplacian formula on
spheres, elliptic and Dirichlet subsolutions and supersolutions and solutions, and the weak
maximum principle on finite subsets of infinite connected locally finite graphs, together with
positive intended-domain witnesses on `SimpleGraph.natRayGraph` and sharpness/erratum
counterexamples.

## Main declarations

- **Weighted degree and Laplacian**: `weightedDegreeNorm`, `weightedDegreeNorm_nonneg`,
  `weightedGraphLaplacian`, `weightedGraphLaplacian_eq_sum_of_finite`,
  `weightedGraphLaplacian_eq_neighborFinset_sum`,
  `weightedGraphLaplacian_eq_neg_formalLaplacian_div`.
- **Combinatorial distance and spheres**: `combDist`, `combMetricSpace`, `distToSet`,
  `combSphere`, `finite_combDist_le`, `finite_distToSet_le`, `finite_combSphere`,
  `combSphere_nonempty`, `mem_combSphere_of_pos_weight`.
- **Outer/inner degrees, spherical symmetry, and radial Laplacian**: `outerDegree`,
  `innerDegree`, `outerDegree_add_innerDegree_le`, `IsSphericallySymmetric`, `radialVal`,
  `IsWeaklySymmetric`, `weightedGraphLaplacian_of_isSphericallySymmetric`.
- **Subsolutions, supersolutions, and weak maximum principle**: `IsSubsol`, `IsSupersol`,
  `IsSol`, `IsDirichletSubsol`, `IsDirichletSupersol`, `IsDirichletSol`,
  `weak_maximum_principle`, `weak_maximum_principle_le`.
- **Witnesses**: `combDist_natRayGraph`, `distToSet_natRayGraph_singleton_zero`,
  `isWeaklySymmetric_natRayGraph_singleton_zero`,
  `exists_weak_maximum_principle_witness_natRayGraph`, `exists_pos_weight_same_combSphere`,
  `exists_combDist_eq_zero_of_not_connected`, `exists_not_weak_maximum_principle_of_finite`,
  `exists_not_weak_maximum_principle_of_neg_potential`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.1 (`\label{def01}`, `\eqref{omega}`, `\eqref{e7f}`): `WeightedGraph.IsGraphWeight`,
  `WeightedGraph.supportGraph`, `WeightedGraph.weightedDegree`, `weightedDegreeNorm`,
  `locallyFiniteSupportGraph`.
- Section 2.2 (`\label{def1}`, `\eqref{e2f}`): `weightedGraphLaplacian`.
- Section 2.3 (`\label{rem:omegaxySr}`, `\eqref{eq:omegaSr}`): `combDist`, `distToSet`,
  `combSphere`, `outerDegree`, `innerDegree`, `IsSphericallySymmetric`, `radialVal`,
  `IsWeaklySymmetric`, `mem_combSphere_of_pos_weight`.
- Section 3 (`\label{defsol}`, `\eqref{sol}`, `\eqref{eq:pbDir}`): `IsSubsol`, `IsSupersol`,
  `IsSol`, `IsDirichletSubsol`, `IsDirichletSupersol`, `IsDirichletSol`.
- Section 4 (unnumbered Lemma `\eqref{e13p}`, Lemma `\label{lem:WMP}`, `\eqref{eq:PBWMP}`):
  `weightedGraphLaplacian_of_isSphericallySymmetric`, `weak_maximum_principle`.

## Formalization Notes

- **Remark `\ref{rem:omegaxySr}` (`\eqref{eq:omegaSr}`, lines 446–453)**: claims that for
  $x \in S_r(\Omega)$ ($r \ge 1$) and $\omega(x, y) > 0$, one has
  $y \in S_{r-1}(\Omega) \cup S_{r+1}(\Omega)$. This fails whenever two vertices in the same
  sphere $S_r(\Omega)$ are adjacent (witnessed in `exists_pos_weight_same_combSphere`); the true
  inclusion is $y \in S_{r-1}(\Omega) \cup S_r(\Omega) \cup S_{r+1}(\Omega)$
  (`mem_combSphere_of_pos_weight`). Section 4 Lemma `\eqref{e13p}`
  (`weightedGraphLaplacian_of_isSphericallySymmetric`) remains true because spherical symmetry
  forces $f(y) - f(x) = 0$ on $S_r(\Omega)$.
- **Section 2.3 distance to $\Omega$**: $\rho(x, \Omega) = \min_{y \in \Omega} \rho(x, y)$ requires
  $\Omega$ to be nonempty; finiteness of spheres and balls around $\Omega$ requires `Ω.Nonempty`
  under totalized `ENat.toNat` (since `distToSet x ∅ = 0`).

## References

- Stefano Biagi and Fabio Punzo, *Phragmèn-Lindelöf type theorems for elliptic equations on
  infinite graphs*, arXiv:2406.06505 (2024).
-/

@[expose] public section

namespace Papers.arxiv_2406_06505

open WeightedGraph

section Operators

variable {G : Type*}

/-- Construct a `SimpleGraph.LocallyFinite` instance on `supportGraph ω hω` from the local
finiteness hypothesis `∀ x, {y | 0 < ω x y}.Finite`. -/
@[instance_reducible]
noncomputable def locallyFiniteSupportGraph {ω : G → G → ℝ} (hω : IsGraphWeight ω)
    (hfin : ∀ x, {y | 0 < ω x y}.Finite) : (supportGraph ω hω).LocallyFinite := by
  classical
  intro x
  refine Fintype.ofFinset (hfin x).toFinset fun y ↦ ?_
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, SimpleGraph.mem_neighborSet,
    supportGraph_adj]

/-- Summability of `y ↦ (f y - f x) * ω x y` under local finiteness of `ω`. -/
lemma summable_diff_mul_weight {ω : G → G → ℝ} (hω : IsGraphWeight ω)
    (hfin : ∀ x, {y | 0 < ω x y}.Finite) (f : G → ℝ) (x : G) :
    Summable (fun y ↦ (f y - f x) * ω x y) := by
  refine summable_of_ne_finset_zero (s := (hfin x).toFinset) fun y hy ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hy
  have hzero : ω x y = 0 := le_antisymm (not_lt.mp hy) (hω.nonneg x y)
  simp [hzero]

/-- The normalized weighted degree $\mathrm{Deg}(x) := \frac{1}{\mu(x)} \sum_{y \in G} \omega(x, y)$
of a vertex $x \in G$. -/
noncomputable def weightedDegreeNorm (ω : G → G → ℝ) (μ : G → ℝ) (x : G) : ℝ :=
  weightedDegree ω x / μ x

/-- Definitional unfolding of `WeightedGraph.weightedDegreeNorm`. -/
lemma weightedDegreeNorm_def (ω : G → G → ℝ) (μ : G → ℝ) (x : G) :
    weightedDegreeNorm ω μ x = weightedDegree ω x / μ x := rfl

/-- Nonnegativity of `WeightedGraph.weightedDegreeNorm` when `ω` is a graph weight and `0 ≤ μ x`. -/
theorem weightedDegreeNorm_nonneg {ω : G → G → ℝ} (hω : IsGraphWeight ω) {μ : G → ℝ} {x : G}
    (hμ : 0 ≤ μ x) : 0 ≤ weightedDegreeNorm ω μ x :=
  div_nonneg (weightedDegree_nonneg hω x) hμ

/-- The $\mu$-weighted graph Laplacian
$(\Delta f)(x) := \frac{1}{\mu(x)} \sum_{y \in G} [f(y) - f(x)]\,\omega(x, y)$. -/
noncomputable def weightedGraphLaplacian (ω : G → G → ℝ) (μ : G → ℝ) (f : G → ℝ) (x : G) : ℝ :=
  (μ x)⁻¹ * ∑' y, (f y - f x) * ω x y

/-- Definitional unfolding of `WeightedGraph.weightedGraphLaplacian`. -/
lemma weightedGraphLaplacian_def (ω : G → G → ℝ) (μ : G → ℝ) (f : G → ℝ) (x : G) :
    weightedGraphLaplacian ω μ f x = (μ x)⁻¹ * ∑' y, (f y - f x) * ω x y := rfl

/-- `WeightedGraph.weightedGraphLaplacian` vanishes on the zero function. -/
@[simp, grind =]
lemma weightedGraphLaplacian_zero (ω : G → G → ℝ) (μ : G → ℝ) (x : G) :
    weightedGraphLaplacian ω μ 0 x = 0 := by
  simp [weightedGraphLaplacian_def]

/-- `WeightedGraph.weightedGraphLaplacian` annihilates constant functions. -/
@[simp]
lemma weightedGraphLaplacian_const (ω : G → G → ℝ) (μ : G → ℝ) (c : ℝ) (x : G) :
    weightedGraphLaplacian ω μ (fun _ ↦ c) x = 0 := by
  simp [weightedGraphLaplacian_def]

/-- Additivity of `WeightedGraph.weightedGraphLaplacian` on locally finite weighted graphs. -/
theorem weightedGraphLaplacian_add {ω : G → G → ℝ} (hω : IsGraphWeight ω)
    (hfin : ∀ x, {y | 0 < ω x y}.Finite) (μ f g : G → ℝ) (x : G) :
    weightedGraphLaplacian ω μ (f + g) x =
      weightedGraphLaplacian ω μ f x + weightedGraphLaplacian ω μ g x := by
  rw [weightedGraphLaplacian_def, weightedGraphLaplacian_def, weightedGraphLaplacian_def,
    ← mul_add, ← (summable_diff_mul_weight hω hfin f x).tsum_add
      (summable_diff_mul_weight hω hfin g x)]
  congr 1
  refine tsum_congr fun y ↦ ?_
  simp only [Pi.add_apply]
  ring

/-- Negation equivariance of `WeightedGraph.weightedGraphLaplacian`. -/
lemma weightedGraphLaplacian_neg (ω : G → G → ℝ) (μ f : G → ℝ) (x : G) :
    weightedGraphLaplacian ω μ (-f) x = -weightedGraphLaplacian ω μ f x := by
  rw [weightedGraphLaplacian_def, weightedGraphLaplacian_def, ← mul_neg, ← tsum_neg]
  congr 1
  refine tsum_congr fun y ↦ ?_
  simp only [Pi.neg_apply]
  ring

/-- Subtraction equivariance of `WeightedGraph.weightedGraphLaplacian` on locally finite graphs. -/
theorem weightedGraphLaplacian_sub {ω : G → G → ℝ} (hω : IsGraphWeight ω)
    (hfin : ∀ x, {y | 0 < ω x y}.Finite) (μ f g : G → ℝ) (x : G) :
    weightedGraphLaplacian ω μ (f - g) x =
      weightedGraphLaplacian ω μ f x - weightedGraphLaplacian ω μ g x := by
  rw [sub_eq_add_neg, weightedGraphLaplacian_add hω hfin, weightedGraphLaplacian_neg,
    ← sub_eq_add_neg]

/-- Scalar multiplication equivariance of `WeightedGraph.weightedGraphLaplacian`. -/
lemma weightedGraphLaplacian_smul (ω : G → G → ℝ) (μ : G → ℝ) (c : ℝ) (f : G → ℝ) (x : G) :
    weightedGraphLaplacian ω μ (c • f) x = c * weightedGraphLaplacian ω μ f x := by
  rw [weightedGraphLaplacian_def, weightedGraphLaplacian_def]
  have hterm : (fun y ↦ ((c • f) y - (c • f) x) * ω x y) =
      fun y ↦ c * ((f y - f x) * ω x y) := by
    ext y
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hterm, tsum_mul_left]
  ring

/-- Constant-shift invariance of `WeightedGraph.weightedGraphLaplacian`. -/
lemma weightedGraphLaplacian_add_const (ω : G → G → ℝ) (μ f : G → ℝ) (c : ℝ) (x : G) :
    weightedGraphLaplacian ω μ (fun y ↦ f y + c) x = weightedGraphLaplacian ω μ f x := by
  rw [weightedGraphLaplacian_def, weightedGraphLaplacian_def]
  congr 1
  refine tsum_congr fun y ↦ ?_
  ring

/-- Locality of `WeightedGraph.weightedGraphLaplacian`: it depends only on the values of `f` at
`x` and its positive-weight neighbors. -/
theorem weightedGraphLaplacian_congr {ω : G → G → ℝ} (hω : IsGraphWeight ω) {μ f₁ f₂ : G → ℝ}
    {x : G} (hx : f₁ x = f₂ x) (hnb : ∀ y, 0 < ω x y → f₁ y = f₂ y) :
    weightedGraphLaplacian ω μ f₁ x = weightedGraphLaplacian ω μ f₂ x := by
  rw [weightedGraphLaplacian_def, weightedGraphLaplacian_def]
  congr 1
  refine tsum_congr fun y ↦ ?_
  by_cases hy : 0 < ω x y
  · rw [hx, hnb y hy]
  · have hzero : ω x y = 0 := le_antisymm (not_lt.mp hy) (hω.nonneg x y)
    simp [hzero]

/-- Finite-sum formula for `WeightedGraph.weightedGraphLaplacian` over any finset containing all
positive-weight neighbors of `x`. -/
theorem weightedGraphLaplacian_eq_sum_of_subset {ω : G → G → ℝ} (hω : IsGraphWeight ω)
    {x : G} {s : Finset G} (hs : ∀ y, 0 < ω x y → y ∈ s) (μ f : G → ℝ) :
    weightedGraphLaplacian ω μ f x = (μ x)⁻¹ * ∑ y ∈ s, (f y - f x) * ω x y := by
  rw [weightedGraphLaplacian_def, tsum_eq_sum]
  intro y hy
  have hnot : ¬ 0 < ω x y := fun hpos ↦ hy (hs y hpos)
  have hzero : ω x y = 0 := le_antisymm (not_lt.mp hnot) (hω.nonneg x y)
  simp [hzero]

/-- Finite-sum formula for `WeightedGraph.weightedGraphLaplacian` on locally finite graphs. -/
theorem weightedGraphLaplacian_eq_sum_of_finite {ω : G → G → ℝ} (hω : IsGraphWeight ω)
    (hfin : ∀ x, {y | 0 < ω x y}.Finite) (μ f : G → ℝ) (x : G) :
    weightedGraphLaplacian ω μ f x =
      (μ x)⁻¹ * ∑ y ∈ (hfin x).toFinset, (f y - f x) * ω x y :=
  weightedGraphLaplacian_eq_sum_of_subset hω
    (fun _ hy ↦ (hfin x).mem_toFinset.mpr (Set.mem_ofPred_eq.mpr hy)) μ f

/-- Neighbor-finset sum representation of `WeightedGraph.weightedGraphLaplacian` whenever
`S = supportGraph ω hω` is locally finite. -/
theorem weightedGraphLaplacian_eq_neighborFinset_sum {ω : G → G → ℝ} (hω : IsGraphWeight ω)
    {S : SimpleGraph G} [S.LocallyFinite] (hS : S = supportGraph ω hω)
    (μ f : G → ℝ) (x : G) :
    weightedGraphLaplacian ω μ f x =
      (μ x)⁻¹ * ∑ y ∈ S.neighborFinset x, ω x y * (f y - f x) := by
  rw [weightedGraphLaplacian_eq_sum_of_subset hω
    (s := S.neighborFinset x) (fun _ hy ↦ by
      rw [SimpleGraph.mem_neighborFinset, hS, supportGraph_adj]
      exact hy)]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Bridge between `WeightedGraph.weightedGraphLaplacian` and `WeightedGraph.formalLaplacian`:
$\Delta f(x) = -L_\omega f(x) / \mu(x)$. -/
theorem weightedGraphLaplacian_eq_neg_formalLaplacian_div (ω : G → G → ℝ) (μ f : G → ℝ) (x : G) :
    weightedGraphLaplacian ω μ f x = -formalLaplacian ω f x / μ x := by
  rw [weightedGraphLaplacian_def, formalLaplacian_def, div_eq_inv_mul, mul_comm (μ x)⁻¹,
    ← tsum_neg, ← div_eq_inv_mul]
  congr 1
  refine tsum_congr fun y ↦ ?_
  ring

end Operators

section CombDistanceAndSpheres

variable {G : Type*}

/-- Combinatorial graph distance $\rho(x, y)$ on `G` with respect to the support graph of `ω`. -/
noncomputable def combDist (ω : G → G → ℝ) (hω : IsGraphWeight ω) (x y : G) : ℕ :=
  (supportGraph ω hω).dist x y

/-- Definitional unfolding of `WeightedGraph.combDist`. -/
lemma combDist_def (ω : G → G → ℝ) (hω : IsGraphWeight ω) (x y : G) :
    combDist ω hω x y = (supportGraph ω hω).dist x y := rfl

/-- Reflexivity of `WeightedGraph.combDist`. -/
@[simp, grind =]
lemma combDist_self (ω : G → G → ℝ) (hω : IsGraphWeight ω) (x : G) :
    combDist ω hω x x = 0 :=
  SimpleGraph.dist_self

/-- Symmetry of `WeightedGraph.combDist`. -/
lemma combDist_comm (ω : G → G → ℝ) (hω : IsGraphWeight ω) (x y : G) :
    combDist ω hω x y = combDist ω hω y x :=
  SimpleGraph.dist_comm

/-- Triangle inequality for `WeightedGraph.combDist` on connected graphs. -/
theorem combDist_triangle {ω : G → G → ℝ} {hω : IsGraphWeight ω}
    (hconn : (supportGraph ω hω).Connected) (x y z : G) :
    combDist ω hω x z ≤ combDist ω hω x y + combDist ω hω y z :=
  hconn.dist_triangle

/-- Adjacent vertices (`0 < ω x y`) are at combinatorial distance `1`. -/
theorem combDist_eq_one_of_pos {ω : G → G → ℝ} {hω : IsGraphWeight ω} {x y : G}
    (hxy : 0 < ω x y) : combDist ω hω x y = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr ((supportGraph_adj ω hω x y).mpr hxy)

/-- Along an edge `0 < ω x y`, combinatorial distances to any vertex `z` differ by at most `1`. -/
theorem abs_combDist_sub_le_one_of_pos {ω : G → G → ℝ} {hω : IsGraphWeight ω}
    (hconn : (supportGraph ω hω).Connected) {x y : G} (hxy : 0 < ω x y) (z : G) :
    |(combDist ω hω x z : ℤ) - combDist ω hω y z| ≤ 1 := by
  have h1 := combDist_triangle hconn x y z
  have h2 := combDist_triangle hconn y x z
  have hxy1 : combDist ω hω x y = 1 := combDist_eq_one_of_pos hxy
  have hyx1 : combDist ω hω y x = 1 := (combDist_comm ω hω y x).trans hxy1
  rw [hxy1] at h1
  rw [hyx1] at h2
  exact abs_sub_le_iff.mpr ⟨by omega, by omega⟩

/-- On a connected weighted graph, `combDist ω hω x y = 0` if and only if `x = y`. -/
theorem combDist_eq_zero_iff {ω : G → G → ℝ} {hω : IsGraphWeight ω}
    (hconn : (supportGraph ω hω).Connected) {x y : G} :
    combDist ω hω x y = 0 ↔ x = y :=
  hconn.dist_eq_zero_iff

/-- In a connected locally finite weighted graph, every closed combinatorial ball is finite. -/
theorem finite_combDist_le {ω : G → G → ℝ} {hω : IsGraphWeight ω}
    (hfin : ∀ x, {y | 0 < ω x y}.Finite) (hconn : (supportGraph ω hω).Connected)
    (x : G) (r : ℕ) : {y : G | combDist ω hω x y ≤ r}.Finite := by
  let _ : (supportGraph ω hω).LocallyFinite := locallyFiniteSupportGraph hω hfin
  refine ((supportGraph ω hω).finite_metricBall x r).subset fun y hy ↦ ?_
  rw [SimpleGraph.mem_metricBall_iff, ← (hconn x y).coe_dist_eq_edist]
  exact Nat.cast_le.mpr hy

/-- Explicit `MetricSpace` structure on `G` induced by `combDist` on a connected weighted graph. -/
@[instance_reducible]
noncomputable def combMetricSpace (ω : G → G → ℝ) (hω : IsGraphWeight ω)
    (hconn : (supportGraph ω hω).Connected) : MetricSpace G where
  dist x y := combDist ω hω x y
  dist_self x := by simp
  dist_comm x y := by rw [combDist_comm]
  dist_triangle x y z := by exact_mod_cast combDist_triangle hconn x y z
  eq_of_dist_eq_zero {x y} h := by
    have h0 : combDist ω hω x y = 0 := by exact_mod_cast h
    exact (combDist_eq_zero_iff hconn).mp h0

/-- Distance evaluation for `WeightedGraph.combMetricSpace`. -/
lemma combMetricSpace_dist (ω : G → G → ℝ) (hω : IsGraphWeight ω)
    (hconn : (supportGraph ω hω).Connected) (x y : G) :
    (combMetricSpace ω hω hconn).dist x y = (combDist ω hω x y : ℝ) := rfl

/-- Combinatorial distance $\rho(x, \Omega)$ from a vertex `x` to a subset `Ω : Set G`. -/
noncomputable def distToSet (ω : G → G → ℝ) (hω : IsGraphWeight ω) (x : G) (Ω : Set G) : ℕ :=
  ((supportGraph ω hω).edistToSet x Ω).toNat

/-- Definitional unfolding of `WeightedGraph.distToSet`. -/
lemma distToSet_def (ω : G → G → ℝ) (hω : IsGraphWeight ω) (x : G) (Ω : Set G) :
    distToSet ω hω x Ω = ((supportGraph ω hω).edistToSet x Ω).toNat := rfl

/-- Every vertex in `Ω` has distance `0` to `Ω`. -/
lemma distToSet_eq_zero_of_mem {ω : G → G → ℝ} {hω : IsGraphWeight ω} {x : G} {Ω : Set G}
    (hx : x ∈ Ω) : distToSet ω hω x Ω = 0 := by
  have hle : (supportGraph ω hω).edistToSet x Ω ≤ (supportGraph ω hω).edist x x :=
    SimpleGraph.edistToSet_le_of_mem hx
  rw [SimpleGraph.edist_self] at hle
  rw [distToSet_def, nonpos_iff_eq_zero.mp hle, ENat.toNat_zero]

private lemma edistToSet_eq_coe_sInf {ω : G → G → ℝ} {hω : IsGraphWeight ω}
    (hconn : (supportGraph ω hω).Connected) {Ω : Set G} (hΩ : Ω.Nonempty) (x : G) :
    (supportGraph ω hω).edistToSet x Ω = ((sInf (combDist ω hω x '' Ω) : ℕ) : ℕ∞) := by
  have himg : (combDist ω hω x '' Ω).Nonempty := hΩ.image (combDist ω hω x)
  obtain ⟨y, hyΩ, hymin⟩ := Nat.sInf_mem himg
  refine le_antisymm ?_ ?_
  · calc (supportGraph ω hω).edistToSet x Ω
        ≤ (supportGraph ω hω).edist x y := SimpleGraph.edistToSet_le_of_mem hyΩ
      _ = (combDist ω hω x y : ℕ∞) := (hconn x y).coe_dist_eq_edist.symm
      _ = ((sInf (combDist ω hω x '' Ω) : ℕ) : ℕ∞) := by rw [hymin]
  · rw [SimpleGraph.le_edistToSet_iff]
    intro z hz
    rw [← (hconn x z).coe_dist_eq_edist, Nat.cast_le]
    exact Nat.sInf_le ⟨z, hz, rfl⟩

/-- On a connected weighted graph, `distToSet ω hω x Ω` is attained at some vertex `y ∈ Ω`. -/
theorem exists_mem_combDist_eq_distToSet {ω : G → G → ℝ} {hω : IsGraphWeight ω}
    (hconn : (supportGraph ω hω).Connected) {Ω : Set G} (hΩ : Ω.Nonempty) (x : G) :
    ∃ y ∈ Ω, combDist ω hω x y = distToSet ω hω x Ω := by
  have heq : distToSet ω hω x Ω = sInf (combDist ω hω x '' Ω) := by
    rw [distToSet_def, edistToSet_eq_coe_sInf hconn hΩ x, ENat.toNat_natCast]
  rw [heq]
  exact Nat.sInf_mem (hΩ.image (combDist ω hω x))

/-- On a connected weighted graph, `distToSet ω hω x Ω ≤ combDist ω hω x y` for every `y ∈ Ω`. -/
theorem distToSet_le_combDist {ω : G → G → ℝ} {hω : IsGraphWeight ω}
    (hconn : (supportGraph ω hω).Connected) {x y : G} {Ω : Set G} (hy : y ∈ Ω) :
    distToSet ω hω x Ω ≤ combDist ω hω x y := by
  rw [distToSet_def]
  have hle : (supportGraph ω hω).edistToSet x Ω ≤ (combDist ω hω x y : ℕ∞) := by
    rw [combDist_def, (hconn x y).coe_dist_eq_edist]
    exact SimpleGraph.edistToSet_le_of_mem hy
  exact ENat.toNat_le_of_le_natCast hle

/-- On a connected weighted graph with nonempty `Ω`, `distToSet ω hω x Ω = 0 ↔ x ∈ Ω`. -/
theorem distToSet_eq_zero_iff {ω : G → G → ℝ} {hω : IsGraphWeight ω}
    (hconn : (supportGraph ω hω).Connected) {Ω : Set G} (hΩ : Ω.Nonempty) {x : G} :
    distToSet ω hω x Ω = 0 ↔ x ∈ Ω := by
  refine ⟨fun h ↦ ?_, distToSet_eq_zero_of_mem⟩
  obtain ⟨y, hyΩ, hy⟩ := exists_mem_combDist_eq_distToSet hconn hΩ x
  rw [h, combDist_eq_zero_iff hconn] at hy
  exact hy ▸ hyΩ

/-- Lower-bound characterization of `WeightedGraph.distToSet`. -/
theorem le_distToSet_iff {ω : G → G → ℝ} {hω : IsGraphWeight ω}
    (hconn : (supportGraph ω hω).Connected) {Ω : Set G} (hΩ : Ω.Nonempty) {x : G} {r : ℕ} :
    r ≤ distToSet ω hω x Ω ↔ ∀ y ∈ Ω, r ≤ combDist ω hω x y := by
  refine ⟨fun hr y hy ↦ hr.trans (distToSet_le_combDist hconn hy), fun h ↦ ?_⟩
  obtain ⟨y, hyΩ, hy⟩ := exists_mem_combDist_eq_distToSet hconn hΩ x
  exact hy ▸ h y hyΩ

/-- Triangle inequality between `distToSet` and `combDist`. -/
theorem distToSet_le_add_combDist {ω : G → G → ℝ} {hω : IsGraphWeight ω}
    (hconn : (supportGraph ω hω).Connected) {Ω : Set G} (hΩ : Ω.Nonempty) (x y : G) :
    distToSet ω hω x Ω ≤ distToSet ω hω y Ω + combDist ω hω x y := by
  obtain ⟨z, hzΩ, hz⟩ := exists_mem_combDist_eq_distToSet hconn hΩ y
  calc distToSet ω hω x Ω
      ≤ combDist ω hω x z := distToSet_le_combDist hconn hzΩ
    _ ≤ combDist ω hω x y + combDist ω hω y z := combDist_triangle hconn x y z
    _ = distToSet ω hω y Ω + combDist ω hω x y := by rw [hz, add_comm]

/-- Along an edge `0 < ω x y`, distances to a nonempty set `Ω` differ by at most `1`. -/
theorem abs_distToSet_sub_le_one_of_pos {ω : G → G → ℝ} {hω : IsGraphWeight ω}
    (hconn : (supportGraph ω hω).Connected) {Ω : Set G} (hΩ : Ω.Nonempty) {x y : G}
    (hxy : 0 < ω x y) :
    |(distToSet ω hω x Ω : ℤ) - distToSet ω hω y Ω| ≤ 1 := by
  have h1 := distToSet_le_add_combDist hconn hΩ x y
  have h2 := distToSet_le_add_combDist hconn hΩ y x
  have hxy1 : combDist ω hω x y = 1 := combDist_eq_one_of_pos hxy
  have hyx1 : combDist ω hω y x = 1 := (combDist_comm ω hω y x).trans hxy1
  rw [hxy1] at h1
  rw [hyx1] at h2
  exact abs_sub_le_iff.mpr ⟨by omega, by omega⟩

/-- On a connected locally finite graph, sublevel sets of `distToSet` from a finite nonempty
subset `Ω` are finite. -/
theorem finite_distToSet_le {ω : G → G → ℝ} {hω : IsGraphWeight ω}
    (hfin : ∀ x, {y | 0 < ω x y}.Finite) (hconn : (supportGraph ω hω).Connected)
    {Ω : Set G} (hΩ : Ω.Finite) (hΩne : Ω.Nonempty) (r : ℕ) :
    {x : G | distToSet ω hω x Ω ≤ r}.Finite := by
  refine (hΩ.biUnion fun y _ ↦ finite_combDist_le hfin hconn y r).subset fun x hx ↦ ?_
  obtain ⟨y, hyΩ, hy⟩ := exists_mem_combDist_eq_distToSet hconn hΩne x
  refine Set.mem_iUnion₂.mpr ⟨y, hyΩ, ?_⟩
  rw [Set.mem_ofPred_eq, combDist_comm, hy]
  exact hx

/-- The combinatorial sphere $S_r(\Omega) := \{x \in G \mid \rho(x, \Omega) = r\}$ of radius $r$
around `Ω`. -/
def combSphere (ω : G → G → ℝ) (hω : IsGraphWeight ω) (Ω : Set G) (r : ℕ) : Set G :=
  {x : G | distToSet ω hω x Ω = r}

/-- Definitional unfolding of `WeightedGraph.combSphere`. -/
lemma combSphere_def (ω : G → G → ℝ) (hω : IsGraphWeight ω) (Ω : Set G) (r : ℕ) :
    combSphere ω hω Ω r = {x : G | distToSet ω hω x Ω = r} := rfl

/-- Membership characterization of `WeightedGraph.combSphere`. -/
@[simp, grind =]
lemma mem_combSphere_iff {ω : G → G → ℝ} {hω : IsGraphWeight ω} {Ω : Set G} {r : ℕ} {x : G} :
    x ∈ combSphere ω hω Ω r ↔ distToSet ω hω x Ω = r := Iff.rfl

/-- The `0`-sphere around a nonempty subset `Ω` in a connected graph is `Ω` itself. -/
@[simp]
theorem combSphere_zero {ω : G → G → ℝ} {hω : IsGraphWeight ω}
    (hconn : (supportGraph ω hω).Connected) {Ω : Set G} (hΩ : Ω.Nonempty) :
    combSphere ω hω Ω 0 = Ω := by
  ext x
  exact distToSet_eq_zero_iff hconn hΩ

/-- On a connected locally finite graph, every combinatorial sphere around a finite nonempty
subset `Ω` is finite. -/
theorem finite_combSphere {ω : G → G → ℝ} {hω : IsGraphWeight ω}
    (hfin : ∀ x, {y | 0 < ω x y}.Finite) (hconn : (supportGraph ω hω).Connected)
    {Ω : Set G} (hΩ : Ω.Finite) (hΩne : Ω.Nonempty) (r : ℕ) :
    (combSphere ω hω Ω r).Finite :=
  (finite_distToSet_le hfin hconn hΩ hΩne r).subset fun _ hx ↦ le_of_eq hx

private lemma exists_distToSet_eq_of_walk {ω : G → G → ℝ} {hω : IsGraphWeight ω}
    (hconn : (supportGraph ω hω).Connected) {Ω : Set G} (hΩ : Ω.Nonempty) {r : ℕ}
    {z y : G} (p : (supportGraph ω hω).Walk z y) (hy : y ∈ Ω) (hz : r ≤ distToSet ω hω z Ω) :
    ∃ v : G, distToSet ω hω v Ω = r := by
  induction p with
  | nil =>
    have h0 : distToSet ω hω _ Ω = 0 := distToSet_eq_zero_of_mem hy
    have hr0 : r = 0 := by omega
    exact ⟨_, hr0 ▸ h0⟩
  | @cons u w _ hadj q ih =>
    by_cases hu : distToSet ω hω u Ω = r
    · exact ⟨u, hu⟩
    · have hlt : r < distToSet ω hω u Ω := lt_of_le_of_ne hz (Ne.symm hu)
      have huw : 0 < ω u w := (supportGraph_adj ω hω u w).mp hadj
      have hstep : distToSet ω hω u Ω ≤ distToSet ω hω w Ω + 1 := by
        simpa [combDist_eq_one_of_pos huw] using distToSet_le_add_combDist hconn hΩ u w
      exact ih hy (by omega)

/-- Every combinatorial sphere around a finite nonempty subset `Ω` in an infinite connected locally
finite weighted graph is nonempty. -/
theorem combSphere_nonempty {ω : G → G → ℝ} {hω : IsGraphWeight ω}
    (hfin : ∀ x, {y | 0 < ω x y}.Finite) (hconn : (supportGraph ω hω).Connected)
    {Ω : Set G} (hΩ : Ω.Finite) (hΩne : Ω.Nonempty) [Infinite G] (r : ℕ) :
    (combSphere ω hω Ω r).Nonempty := by
  have hB : {x : G | distToSet ω hω x Ω ≤ r}.Finite := finite_distToSet_le hfin hconn hΩ hΩne r
  obtain ⟨z, _, hz⟩ := Set.infinite_univ.exists_notMem_finite hB
  rw [Set.mem_ofPred_eq, not_le] at hz
  obtain ⟨y, hyΩ, _⟩ := exists_mem_combDist_eq_distToSet hconn hΩne z
  obtain ⟨p⟩ := hconn z y
  exact exists_distToSet_eq_of_walk hconn hΩne p hyΩ hz.le

/-- Sphere adjacency bound: if $x \in S_r(\Omega)$ and $\omega(x, y) > 0$, then
$y \in S_{r-1}(\Omega) \cup S_r(\Omega) \cup S_{r+1}(\Omega)$ (equality $y \in S_r(\Omega)$ can
occur on non-bipartite graphs). -/
theorem mem_combSphere_of_pos_weight {ω : G → G → ℝ} {hω : IsGraphWeight ω}
    (hconn : (supportGraph ω hω).Connected) {Ω : Set G} (hΩ : Ω.Nonempty) {x y : G} {r : ℕ}
    (hx : x ∈ combSphere ω hω Ω r) (hxy : 0 < ω x y) :
    y ∈ combSphere ω hω Ω (r - 1) ∪ combSphere ω hω Ω r ∪ combSphere ω hω Ω (r + 1) := by
  have habs := abs_distToSet_sub_le_one_of_pos hconn hΩ hxy
  rw [mem_combSphere_iff.mp hx] at habs
  have hle : |(distToSet ω hω y Ω : ℤ) - (r : ℤ)| ≤ 1 := by
    rw [← abs_neg, neg_sub]
    exact habs
  rcases abs_sub_le_iff.mp hle with ⟨h1, h2⟩
  have hcases : distToSet ω hω y Ω = r - 1 ∨ distToSet ω hω y Ω = r ∨
      distToSet ω hω y Ω = r + 1 := by omega
  rcases hcases with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

private lemma indicator_weight_nonneg {ω : G → G → ℝ} (hω : IsGraphWeight ω) (S : Set G)
    (x y : G) : 0 ≤ S.indicator (ω x) y := by
  by_cases hy : y ∈ S <;> simp [hy, hω.nonneg]

private lemma indicator_weight_le {ω : G → G → ℝ} (hω : IsGraphWeight ω) (S : Set G)
    (x y : G) : S.indicator (ω x) y ≤ ω x y := by
  by_cases hy : y ∈ S <;> simp [hy, hω.nonneg]

/-- The outer degree
$\mathfrak{D}_+(x) := \frac{1}{\mu(x)} \sum_{y \in S_{r+1}(\Omega)} \omega(x, y)$
with respect to `Ω`, where $r = \rho(x, \Omega)$. -/
noncomputable def outerDegree (ω : G → G → ℝ) (hω : IsGraphWeight ω) (μ : G → ℝ) (Ω : Set G)
    (x : G) : ℝ :=
  (μ x)⁻¹ * ∑' y, Set.indicator (combSphere ω hω Ω (distToSet ω hω x Ω + 1)) (ω x) y

/-- Definitional unfolding of `WeightedGraph.outerDegree`. -/
lemma outerDegree_def (ω : G → G → ℝ) (hω : IsGraphWeight ω) (μ : G → ℝ) (Ω : Set G) (x : G) :
    outerDegree ω hω μ Ω x =
      (μ x)⁻¹ * ∑' y, Set.indicator (combSphere ω hω Ω (distToSet ω hω x Ω + 1)) (ω x) y := rfl

/-- Nonnegativity of `WeightedGraph.outerDegree` when `0 ≤ μ x`. -/
theorem outerDegree_nonneg {ω : G → G → ℝ} (hω : IsGraphWeight ω) {μ : G → ℝ} {x : G}
    (hμ : 0 ≤ μ x) (Ω : Set G) : 0 ≤ outerDegree ω hω μ Ω x :=
  mul_nonneg (inv_nonneg.mpr hμ) (tsum_nonneg (indicator_weight_nonneg hω _ x))

/-- The inner degree
$\mathfrak{D}_-(x) := \frac{1}{\mu(x)} \sum_{y \in S_{r-1}(\Omega)} \omega(x, y)$
with respect to `Ω` when $r = \rho(x, \Omega) \ge 1$ (and $0$ when $r = 0$). -/
noncomputable def innerDegree (ω : G → G → ℝ) (hω : IsGraphWeight ω) (μ : G → ℝ) (Ω : Set G)
    (x : G) : ℝ :=
  if 1 ≤ distToSet ω hω x Ω then
    (μ x)⁻¹ * ∑' y, Set.indicator (combSphere ω hω Ω (distToSet ω hω x Ω - 1)) (ω x) y
  else 0

/-- Definitional unfolding of `innerDegree`. -/
lemma innerDegree_def (ω : G → G → ℝ) (hω : IsGraphWeight ω) (μ : G → ℝ) (Ω : Set G) (x : G) :
    innerDegree ω hω μ Ω x =
      if 1 ≤ distToSet ω hω x Ω then
        (μ x)⁻¹ * ∑' y, Set.indicator (combSphere ω hω Ω (distToSet ω hω x Ω - 1)) (ω x) y
      else 0 := rfl

/-- `innerDegree` vanishes at vertices in `Ω` (`distToSet ω hω x Ω = 0`). -/
@[simp]
lemma innerDegree_of_distToSet_eq_zero (ω : G → G → ℝ) (hω : IsGraphWeight ω) (μ : G → ℝ)
    (Ω : Set G) {x : G} (hx : distToSet ω hω x Ω = 0) :
    innerDegree ω hω μ Ω x = 0 := by
  simp [innerDegree_def, hx]

/-- Simplification of `innerDegree` when `1 ≤ distToSet ω hω x Ω`. -/
lemma innerDegree_of_one_le_distToSet {ω : G → G → ℝ} {hω : IsGraphWeight ω} {μ : G → ℝ}
    {Ω : Set G} {x : G} (hx : 1 ≤ distToSet ω hω x Ω) :
    innerDegree ω hω μ Ω x =
      (μ x)⁻¹ * ∑' y, Set.indicator (combSphere ω hω Ω (distToSet ω hω x Ω - 1)) (ω x) y := by
  simp [innerDegree_def, hx]

/-- Nonnegativity of `innerDegree` when `0 ≤ μ x`. -/
theorem innerDegree_nonneg {ω : G → G → ℝ} (hω : IsGraphWeight ω) {μ : G → ℝ} {x : G}
    (hμ : 0 ≤ μ x) (Ω : Set G) : 0 ≤ innerDegree ω hω μ Ω x := by
  rw [innerDegree_def]
  split_ifs
  · exact mul_nonneg (inv_nonneg.mpr hμ) (tsum_nonneg (indicator_weight_nonneg hω _ x))
  · exact le_rfl

/-- The sum of outer and inner degrees at `x` is bounded above by the normalized weighted degree
`weightedDegreeNorm ω μ x` whenever `0 ≤ μ x`. -/
theorem outerDegree_add_innerDegree_le {ω : G → G → ℝ} (hω : IsGraphWeight ω) {μ : G → ℝ} {x : G}
    (hμ : 0 ≤ μ x) (Ω : Set G) :
    outerDegree ω hω μ Ω x + innerDegree ω hω μ Ω x ≤ weightedDegreeNorm ω μ x := by
  rw [innerDegree_def]
  split_ifs with hr
  · let S₁ := combSphere ω hω Ω (distToSet ω hω x Ω + 1)
    let S₂ := combSphere ω hω Ω (distToSet ω hω x Ω - 1)
    have hsum1 : Summable (S₁.indicator (ω x)) :=
      (hω.summable x).of_nonneg_of_le (indicator_weight_nonneg hω S₁ x)
        (indicator_weight_le hω S₁ x)
    have hsum2 : Summable (S₂.indicator (ω x)) :=
      (hω.summable x).of_nonneg_of_le (indicator_weight_nonneg hω S₂ x)
        (indicator_weight_le hω S₂ x)
    have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
      have heq1 : distToSet ω hω y Ω = distToSet ω hω x Ω + 1 := hy1
      have heq2 : distToSet ω hω y Ω = distToSet ω hω x Ω - 1 := hy2
      omega
    have htsum_le : (∑' y, S₁.indicator (ω x) y) + ∑' y, S₂.indicator (ω x) y ≤
        weightedDegree ω x := by
      rw [← hsum1.tsum_add hsum2, weightedDegree_def]
      refine (hsum1.add hsum2).tsum_le_tsum (fun y ↦ ?_) (hω.summable x)
      by_cases h1 : y ∈ S₁ <;> by_cases h2 : y ∈ S₂
      · exact absurd h2 (Set.disjoint_left.mp hdisj h1)
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2, hω.nonneg]
    rw [outerDegree_def, weightedDegreeNorm_def, div_eq_inv_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left htsum_le (inv_nonneg.mpr hμ)
  · rw [add_zero, outerDegree_def, weightedDegreeNorm_def, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hμ)
    let S₁ := combSphere ω hω Ω (distToSet ω hω x Ω + 1)
    have hsum1 : Summable (S₁.indicator (ω x)) :=
      (hω.summable x).of_nonneg_of_le (indicator_weight_nonneg hω S₁ x)
        (indicator_weight_le hω S₁ x)
    rw [weightedDegree_def]
    exact hsum1.tsum_le_tsum (indicator_weight_le hω S₁ x) (hω.summable x)

/-- A function $f : G \to \mathbb{R}$ is spherically symmetric with respect to `Ω` if `f x = f y`
whenever `distToSet ω hω x Ω = distToSet ω hω y Ω`. -/
def IsSphericallySymmetric (ω : G → G → ℝ) (hω : IsGraphWeight ω) (Ω : Set G) (f : G → ℝ) :
    Prop :=
  ∀ x y, distToSet ω hω x Ω = distToSet ω hω y Ω → f x = f y

/-- Definitional unfolding of `IsSphericallySymmetric`. -/
lemma isSphericallySymmetric_def (ω : G → G → ℝ) (hω : IsGraphWeight ω) (Ω : Set G)
    (f : G → ℝ) :
    IsSphericallySymmetric ω hω Ω f =
      ∀ x y, distToSet ω hω x Ω = distToSet ω hω y Ω → f x = f y := rfl

/-- Logical characterization of `IsSphericallySymmetric`. -/
@[simp, grind =]
lemma isSphericallySymmetric_iff (ω : G → G → ℝ) (hω : IsGraphWeight ω) (Ω : Set G)
    (f : G → ℝ) :
    IsSphericallySymmetric ω hω Ω f ↔
      ∀ x y, distToSet ω hω x Ω = distToSet ω hω y Ω → f x = f y := Iff.rfl

/-- Canonical radial profile value $f(r)$ on $S_r(\Omega)$ (returning $0$ if $S_r(\Omega)$ is
empty). -/
noncomputable def radialVal (ω : G → G → ℝ) (hω : IsGraphWeight ω) (Ω : Set G) (f : G → ℝ)
    (r : ℕ) : ℝ := by
  classical
  exact if h : (combSphere ω hω Ω r).Nonempty then f h.choose else 0

/-- Definitional unfolding of `radialVal`. -/
lemma radialVal_def (ω : G → G → ℝ) (hω : IsGraphWeight ω) (Ω : Set G) (f : G → ℝ) (r : ℕ) :
    radialVal ω hω Ω f r = by
      classical
      exact if h : (combSphere ω hω Ω r).Nonempty then f h.choose else 0 := rfl

/-- On any vertex `x ∈ combSphere ω hω Ω r`, a spherically symmetric function agrees with
`radialVal ω hω Ω f r`. -/
theorem radialVal_eq_of_mem {ω : G → G → ℝ} {hω : IsGraphWeight ω} {Ω : Set G} {f : G → ℝ}
    (hf : IsSphericallySymmetric ω hω Ω f) {x : G} {r : ℕ} (hx : x ∈ combSphere ω hω Ω r) :
    radialVal ω hω Ω f r = f x := by
  classical
  rw [radialVal_def]
  have hne : (combSphere ω hω Ω r).Nonempty := ⟨x, hx⟩
  simp only [hne, ↓reduceDIte]
  exact hf _ _ ((mem_combSphere_iff.mp hne.choose_spec).trans (mem_combSphere_iff.mp hx).symm)

/-- A spherically symmetric function `f` satisfies `radialVal ω hω Ω f (distToSet ω hω x Ω) = f x`
at every vertex `x`. -/
@[grind =]
theorem radialVal_distToSet {ω : G → G → ℝ} {hω : IsGraphWeight ω} {Ω : Set G} {f : G → ℝ}
    (hf : IsSphericallySymmetric ω hω Ω f) (x : G) :
    radialVal ω hω Ω f (distToSet ω hω x Ω) = f x :=
  radialVal_eq_of_mem hf rfl

/-- A weighted graph `(G, ω, μ)` is weakly spherically symmetric with respect to `Ω` if its
outer degree $\mathfrak{D}_+$ and inner degree $\mathfrak{D}_-$ depend only on the combinatorial
distance $r = \rho(x, \Omega)$ for all $x \in G$ with $\rho(x, \Omega) \ge 1$. -/
def IsWeaklySymmetric (ω : G → G → ℝ) (hω : IsGraphWeight ω) (μ : G → ℝ) (Ω : Set G) : Prop :=
  (∀ x y, 1 ≤ distToSet ω hω x Ω → distToSet ω hω x Ω = distToSet ω hω y Ω →
    outerDegree ω hω μ Ω x = outerDegree ω hω μ Ω y) ∧
  (∀ x y, 1 ≤ distToSet ω hω x Ω → distToSet ω hω x Ω = distToSet ω hω y Ω →
    innerDegree ω hω μ Ω x = innerDegree ω hω μ Ω y)

/-- Definitional unfolding of `IsWeaklySymmetric`. -/
lemma isWeaklySymmetric_def (ω : G → G → ℝ) (hω : IsGraphWeight ω) (μ : G → ℝ) (Ω : Set G) :
    IsWeaklySymmetric ω hω μ Ω =
      ((∀ x y, 1 ≤ distToSet ω hω x Ω → distToSet ω hω x Ω = distToSet ω hω y Ω →
          outerDegree ω hω μ Ω x = outerDegree ω hω μ Ω y) ∧
       (∀ x y, 1 ≤ distToSet ω hω x Ω → distToSet ω hω x Ω = distToSet ω hω y Ω →
          innerDegree ω hω μ Ω x = innerDegree ω hω μ Ω y)) := rfl

/-- Logical characterization of `IsWeaklySymmetric`. -/
@[simp, grind =]
lemma isWeaklySymmetric_iff (ω : G → G → ℝ) (hω : IsGraphWeight ω) (μ : G → ℝ) (Ω : Set G) :
    IsWeaklySymmetric ω hω μ Ω ↔
      (∀ x y, 1 ≤ distToSet ω hω x Ω → distToSet ω hω x Ω = distToSet ω hω y Ω →
        outerDegree ω hω μ Ω x = outerDegree ω hω μ Ω y) ∧
      (∀ x y, 1 ≤ distToSet ω hω x Ω → distToSet ω hω x Ω = distToSet ω hω y Ω →
        innerDegree ω hω μ Ω x = innerDegree ω hω μ Ω y) := Iff.rfl

/-- Radial Laplacian formula: for a spherically symmetric function `f` with respect to nonempty
`Ω` and any vertex `x` at distance `r ≥ 1` from `Ω`,
$\Delta f(x) = \mathfrak{D}_+(x)[f(r+1) - f(r)] + \mathfrak{D}_-(x)[f(r-1) - f(r)]$.
(Same-sphere edges $y \in S_r(\Omega)$ contribute zero since $f(y) = f(x)$.) -/
theorem weightedGraphLaplacian_of_isSphericallySymmetric {ω : G → G → ℝ} (hω : IsGraphWeight ω)
    (hfin : ∀ x, {y | 0 < ω x y}.Finite) (hconn : (supportGraph ω hω).Connected)
    {Ω : Set G} (hΩne : Ω.Nonempty) (μ : G → ℝ) {f : G → ℝ}
    (hf : IsSphericallySymmetric ω hω Ω f) (x : G) (hr : 1 ≤ distToSet ω hω x Ω) :
    weightedGraphLaplacian ω μ f x =
      outerDegree ω hω μ Ω x *
          (radialVal ω hω Ω f (distToSet ω hω x Ω + 1) -
            radialVal ω hω Ω f (distToSet ω hω x Ω)) +
        innerDegree ω hω μ Ω x *
          (radialVal ω hω Ω f (distToSet ω hω x Ω - 1) -
            radialVal ω hω Ω f (distToSet ω hω x Ω)) := by
  classical
  set r := distToSet ω hω x Ω
  let S_p := combSphere ω hω Ω (r + 1)
  let S_0 := combSphere ω hω Ω r
  let S_m := combSphere ω hω Ω (r - 1)
  let g : G → ℝ := fun y ↦ (f y - f x) * ω x y
  have hdisj_pm : Disjoint S_p S_m := Set.disjoint_left.mpr fun y h1 h2 ↦ by
    have e1 : distToSet ω hω y Ω = r + 1 := h1
    have e2 : distToSet ω hω y Ω = r - 1 := h2
    omega
  have hdisj_p0 : Disjoint S_p S_0 := Set.disjoint_left.mpr fun y h1 h2 ↦ by
    have e1 : distToSet ω hω y Ω = r + 1 := h1
    have e2 : distToSet ω hω y Ω = r := h2
    omega
  have hdisj_m0 : Disjoint S_m S_0 := Set.disjoint_left.mpr fun y h1 h2 ↦ by
    have e1 : distToSet ω hω y Ω = r - 1 := h1
    have e2 : distToSet ω hω y Ω = r := h2
    omega
  have hdecomp : ∀ y : G, g y = S_p.indicator g y + S_m.indicator g y := by
    intro y
    by_cases hpos : 0 < ω x y
    · have hmem := mem_combSphere_of_pos_weight hconn hΩne (mem_combSphere_iff.mpr rfl) hpos
      rcases hmem with (hym | hy0) | hyp
      · rw [Set.indicator_of_notMem (Set.disjoint_right.mp hdisj_pm hym),
          Set.indicator_of_mem hym, zero_add]
      · have hfx : f y = f x := hf y x (mem_combSphere_iff.mp hy0)
        rw [Set.indicator_of_notMem (Set.disjoint_right.mp hdisj_p0 hy0),
          Set.indicator_of_notMem (Set.disjoint_right.mp hdisj_m0 hy0), add_zero]
        simp [g, hfx]
      · rw [Set.indicator_of_mem hyp,
          Set.indicator_of_notMem (Set.disjoint_left.mp hdisj_pm hyp), add_zero]
    · have hzero : ω x y = 0 := le_antisymm (not_lt.mp hpos) (hω.nonneg x y)
      simp [Set.indicator_apply, g, hzero]
  have hsumm : ∀ (S : Set G), Summable (S.indicator g) := fun S ↦ by
    refine summable_of_ne_finset_zero (s := (hfin x).toFinset) fun y hy ↦ ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hy
    have hzero : ω x y = 0 := le_antisymm (not_lt.mp hy) (hω.nonneg x y)
    simp [Set.indicator_apply, g, hzero]
  have hp_ind : (fun y ↦ S_p.indicator g y) =
      fun y ↦ (radialVal ω hω Ω f (r + 1) - radialVal ω hω Ω f r) * S_p.indicator (ω x) y := by
    ext y
    by_cases hy : y ∈ S_p
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      dsimp only [g]
      rw [radialVal_eq_of_mem hf hy, radialVal_distToSet hf x]
    · simp [Set.indicator_of_notMem hy]
  have hm_ind : (fun y ↦ S_m.indicator g y) =
      fun y ↦ (radialVal ω hω Ω f (r - 1) - radialVal ω hω Ω f r) * S_m.indicator (ω x) y := by
    ext y
    by_cases hy : y ∈ S_m
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      dsimp only [g]
      rw [radialVal_eq_of_mem hf hy, radialVal_distToSet hf x]
    · simp [Set.indicator_of_notMem hy]
  rw [weightedGraphLaplacian_def]
  have htsum : (∑' y, g y) =
      (∑' y, S_p.indicator g y) + ∑' y, S_m.indicator g y := by
    calc ∑' y, g y
        = ∑' y, (S_p.indicator g y + S_m.indicator g y) := tsum_congr hdecomp
      _ = (∑' y, S_p.indicator g y) + ∑' y, S_m.indicator g y :=
        (hsumm S_p).tsum_add (hsumm S_m)
  rw [htsum, hp_ind, hm_ind, tsum_mul_left, tsum_mul_left, outerDegree_def,
    innerDegree_of_one_le_distToSet hr]
  ring

end CombDistanceAndSpheres

section SolutionsAndWMP

variable {G : Type*}

/-- Subsolution of $\Delta u - V u = f$ in $\mathcal{O} \subseteq G$:
$\Delta u(x) - V(x) u(x) \ge f(x)$ for all $x \in \mathcal{O}$. -/
def IsSubsol (ω : G → G → ℝ) (μ V : G → ℝ) (O : Set G) (f u : G → ℝ) : Prop :=
  ∀ x ∈ O, f x ≤ weightedGraphLaplacian ω μ u x - V x * u x

/-- Definitional unfolding of `IsSubsol`. -/
lemma isSubsol_def (ω : G → G → ℝ) (μ V : G → ℝ) (O : Set G) (f u : G → ℝ) :
    IsSubsol ω μ V O f u = ∀ x ∈ O, f x ≤ weightedGraphLaplacian ω μ u x - V x * u x := rfl

/-- Logical characterization of `IsSubsol`. -/
@[simp, grind =]
lemma isSubsol_iff (ω : G → G → ℝ) (μ V : G → ℝ) (O : Set G) (f u : G → ℝ) :
    IsSubsol ω μ V O f u ↔ ∀ x ∈ O, f x ≤ weightedGraphLaplacian ω μ u x - V x * u x := Iff.rfl

/-- Supersolution of $\Delta u - V u = f$ in $\mathcal{O} \subseteq G$:
$\Delta u(x) - V(x) u(x) \le f(x)$ for all $x \in \mathcal{O}$. -/
def IsSupersol (ω : G → G → ℝ) (μ V : G → ℝ) (O : Set G) (f u : G → ℝ) : Prop :=
  ∀ x ∈ O, weightedGraphLaplacian ω μ u x - V x * u x ≤ f x

/-- Definitional unfolding of `IsSupersol`. -/
lemma isSupersol_def (ω : G → G → ℝ) (μ V : G → ℝ) (O : Set G) (f u : G → ℝ) :
    IsSupersol ω μ V O f u = ∀ x ∈ O, weightedGraphLaplacian ω μ u x - V x * u x ≤ f x := rfl

/-- Logical characterization of `IsSupersol`. -/
@[simp, grind =]
lemma isSupersol_iff (ω : G → G → ℝ) (μ V : G → ℝ) (O : Set G) (f u : G → ℝ) :
    IsSupersol ω μ V O f u ↔ ∀ x ∈ O, weightedGraphLaplacian ω μ u x - V x * u x ≤ f x := Iff.rfl

/-- Solution of $\Delta u - V u = f$ in $\mathcal{O} \subseteq G$. -/
def IsSol (ω : G → G → ℝ) (μ V : G → ℝ) (O : Set G) (f u : G → ℝ) : Prop :=
  IsSubsol ω μ V O f u ∧ IsSupersol ω μ V O f u

/-- Definitional unfolding of `IsSol`. -/
lemma isSol_def (ω : G → G → ℝ) (μ V : G → ℝ) (O : Set G) (f u : G → ℝ) :
    IsSol ω μ V O f u = (IsSubsol ω μ V O f u ∧ IsSupersol ω μ V O f u) := rfl

/-- Logical characterization of `IsSol`. -/
@[simp, grind =]
lemma isSol_iff (ω : G → G → ℝ) (μ V : G → ℝ) (O : Set G) (f u : G → ℝ) :
    IsSol ω μ V O f u ↔ IsSubsol ω μ V O f u ∧ IsSupersol ω μ V O f u := Iff.rfl

/-- Equivalence between `IsSol` and pointwise equality
$\Delta u(x) - V(x) u(x) = f(x)$ on $\mathcal{O}$. -/
theorem isSol_iff_eq (ω : G → G → ℝ) (μ V : G → ℝ) (O : Set G) (f u : G → ℝ) :
    IsSol ω μ V O f u ↔ ∀ x ∈ O, weightedGraphLaplacian ω μ u x - V x * u x = f x :=
  ⟨fun ⟨hsub, hsup⟩ x hx ↦ le_antisymm (hsup x hx) (hsub x hx),
    fun heq ↦ ⟨fun x hx ↦ (heq x hx).ge, fun x hx ↦ (heq x hx).le⟩⟩

/-- Subsolution of the Dirichlet problem $\Delta u - V u = f$ in $\mathcal{O}$, $u = g$ in
$G \setminus \mathcal{O}$. -/
def IsDirichletSubsol (ω : G → G → ℝ) (μ V : G → ℝ) (O : Set G) (f g u : G → ℝ) : Prop :=
  IsSubsol ω μ V O f u ∧ ∀ x ∈ Oᶜ, u x ≤ g x

/-- Definitional unfolding of `IsDirichletSubsol`. -/
lemma isDirichletSubsol_def (ω : G → G → ℝ) (μ V : G → ℝ) (O : Set G) (f g u : G → ℝ) :
    IsDirichletSubsol ω μ V O f g u =
      (IsSubsol ω μ V O f u ∧ ∀ x ∈ Oᶜ, u x ≤ g x) := rfl

/-- Logical characterization of `IsDirichletSubsol`. -/
@[simp, grind =]
lemma isDirichletSubsol_iff (ω : G → G → ℝ) (μ V : G → ℝ) (O : Set G) (f g u : G → ℝ) :
    IsDirichletSubsol ω μ V O f g u ↔
      IsSubsol ω μ V O f u ∧ ∀ x ∈ Oᶜ, u x ≤ g x := Iff.rfl

/-- Supersolution of the Dirichlet problem $\Delta u - V u = f$ in $\mathcal{O}$, $u = g$ in
$G \setminus \mathcal{O}$. -/
def IsDirichletSupersol (ω : G → G → ℝ) (μ V : G → ℝ) (O : Set G) (f g u : G → ℝ) : Prop :=
  IsSupersol ω μ V O f u ∧ ∀ x ∈ Oᶜ, g x ≤ u x

/-- Definitional unfolding of `IsDirichletSupersol`. -/
lemma isDirichletSupersol_def (ω : G → G → ℝ) (μ V : G → ℝ) (O : Set G) (f g u : G → ℝ) :
    IsDirichletSupersol ω μ V O f g u =
      (IsSupersol ω μ V O f u ∧ ∀ x ∈ Oᶜ, g x ≤ u x) := rfl

/-- Logical characterization of `IsDirichletSupersol`. -/
@[simp, grind =]
lemma isDirichletSupersol_iff (ω : G → G → ℝ) (μ V : G → ℝ) (O : Set G) (f g u : G → ℝ) :
    IsDirichletSupersol ω μ V O f g u ↔
      IsSupersol ω μ V O f u ∧ ∀ x ∈ Oᶜ, g x ≤ u x := Iff.rfl

/-- Solution of the Dirichlet problem $\Delta u - V u = f$ in $\mathcal{O}$, $u = g$ in
$G \setminus \mathcal{O}$. -/
def IsDirichletSol (ω : G → G → ℝ) (μ V : G → ℝ) (O : Set G) (f g u : G → ℝ) : Prop :=
  IsDirichletSubsol ω μ V O f g u ∧ IsDirichletSupersol ω μ V O f g u

/-- Definitional unfolding of `WeightedGraph.IsDirichletSol`. -/
lemma isDirichletSol_def (ω : G → G → ℝ) (μ V : G → ℝ) (O : Set G) (f g u : G → ℝ) :
    IsDirichletSol ω μ V O f g u =
      (IsDirichletSubsol ω μ V O f g u ∧ IsDirichletSupersol ω μ V O f g u) := rfl

/-- Logical characterization of `WeightedGraph.IsDirichletSol`. -/
@[simp, grind =]
lemma isDirichletSol_iff (ω : G → G → ℝ) (μ V : G → ℝ) (O : Set G) (f g u : G → ℝ) :
    IsDirichletSol ω μ V O f g u ↔
      IsDirichletSubsol ω μ V O f g u ∧ IsDirichletSupersol ω μ V O f g u := Iff.rfl

/-- Equivalence between `WeightedGraph.IsDirichletSol` and pointwise PDE equality on `O` together
with boundary equality on `Oᶜ`. -/
theorem isDirichletSol_iff_eq (ω : G → G → ℝ) (μ V : G → ℝ) (O : Set G) (f g u : G → ℝ) :
    IsDirichletSol ω μ V O f g u ↔
      (∀ x ∈ O, weightedGraphLaplacian ω μ u x - V x * u x = f x) ∧
        ∀ x ∈ Oᶜ, u x = g x := by
  refine ⟨fun ⟨⟨hsub, hle⟩, ⟨hsup, hge⟩⟩ ↦ ⟨?_, fun x hx ↦ le_antisymm (hle x hx) (hge x hx)⟩,
    fun ⟨heq, hbd⟩ ↦ ?_⟩
  · exact (isSol_iff_eq ω μ V O f u).mp ⟨hsub, hsup⟩
  · exact ⟨⟨fun x hx ↦ (heq x hx).ge, fun x hx ↦ (hbd x hx).le⟩,
      ⟨fun x hx ↦ (heq x hx).le, fun x hx ↦ (hbd x hx).ge⟩⟩

section Linearity

lemma isSubsol_mono_set {ω : G → G → ℝ} {μ V : G → ℝ} {O O' : Set G} (hOO' : O' ⊆ O)
    {f u : G → ℝ} (hu : IsSubsol ω μ V O f u) : IsSubsol ω μ V O' f u :=
  fun x hx ↦ hu x (hOO' hx)

lemma isSupersol_mono_set {ω : G → G → ℝ} {μ V : G → ℝ} {O O' : Set G} (hOO' : O' ⊆ O)
    {f u : G → ℝ} (hu : IsSupersol ω μ V O f u) : IsSupersol ω μ V O' f u :=
  fun x hx ↦ hu x (hOO' hx)

lemma isSol_mono_set {ω : G → G → ℝ} {μ V : G → ℝ} {O O' : Set G} (hOO' : O' ⊆ O)
    {f u : G → ℝ} (hu : IsSol ω μ V O f u) : IsSol ω μ V O' f u :=
  ⟨isSubsol_mono_set hOO' hu.1, isSupersol_mono_set hOO' hu.2⟩

lemma isSupersol_neg_of_isSubsol {ω : G → G → ℝ} {μ V : G → ℝ} {O : Set G} {f u : G → ℝ}
    (hu : IsSubsol ω μ V O f u) : IsSupersol ω μ V O (-f) (-u) := by
  intro x hx
  rw [weightedGraphLaplacian_neg, Pi.neg_apply, Pi.neg_apply]
  linarith [hu x hx]

lemma isSubsol_neg_of_isSupersol {ω : G → G → ℝ} {μ V : G → ℝ} {O : Set G} {f u : G → ℝ}
    (hu : IsSupersol ω μ V O f u) : IsSubsol ω μ V O (-f) (-u) := by
  intro x hx
  rw [weightedGraphLaplacian_neg, Pi.neg_apply, Pi.neg_apply]
  linarith [hu x hx]

lemma isSol_neg {ω : G → G → ℝ} {μ V : G → ℝ} {O : Set G} {f u : G → ℝ}
    (hu : IsSol ω μ V O f u) : IsSol ω μ V O (-f) (-u) :=
  ⟨isSubsol_neg_of_isSupersol hu.2, isSupersol_neg_of_isSubsol hu.1⟩

lemma isSubsol_smul_nonneg {ω : G → G → ℝ} {μ V : G → ℝ} {O : Set G} {c : ℝ} (hc : 0 ≤ c)
    {f u : G → ℝ} (hu : IsSubsol ω μ V O f u) : IsSubsol ω μ V O (c • f) (c • u) := by
  intro x hx
  rw [weightedGraphLaplacian_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left (hu x hx) hc
  linarith

lemma isSupersol_smul_nonneg {ω : G → G → ℝ} {μ V : G → ℝ} {O : Set G} {c : ℝ} (hc : 0 ≤ c)
    {f u : G → ℝ} (hu : IsSupersol ω μ V O f u) : IsSupersol ω μ V O (c • f) (c • u) := by
  intro x hx
  rw [weightedGraphLaplacian_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left (hu x hx) hc
  linarith

lemma isSol_smul {ω : G → G → ℝ} {μ V : G → ℝ} {O : Set G} (c : ℝ) {f u : G → ℝ}
    (hu : IsSol ω μ V O f u) : IsSol ω μ V O (c • f) (c • u) := by
  rw [isSol_iff_eq] at hu ⊢
  intro x hx
  rw [weightedGraphLaplacian_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ← hu x hx]
  ring

theorem isSubsol_add {ω : G → G → ℝ} (hω : IsGraphWeight ω)
    (hfin : ∀ x, {y | 0 < ω x y}.Finite) {μ V : G → ℝ} {O : Set G} {f₁ f₂ u₁ u₂ : G → ℝ}
    (h1 : IsSubsol ω μ V O f₁ u₁) (h2 : IsSubsol ω μ V O f₂ u₂) :
    IsSubsol ω μ V O (f₁ + f₂) (u₁ + u₂) := by
  intro x hx
  rw [weightedGraphLaplacian_add hω hfin, Pi.add_apply, Pi.add_apply]
  linarith [h1 x hx, h2 x hx]

theorem isSupersol_add {ω : G → G → ℝ} (hω : IsGraphWeight ω)
    (hfin : ∀ x, {y | 0 < ω x y}.Finite) {μ V : G → ℝ} {O : Set G} {f₁ f₂ u₁ u₂ : G → ℝ}
    (h1 : IsSupersol ω μ V O f₁ u₁) (h2 : IsSupersol ω μ V O f₂ u₂) :
    IsSupersol ω μ V O (f₁ + f₂) (u₁ + u₂) := by
  intro x hx
  rw [weightedGraphLaplacian_add hω hfin, Pi.add_apply, Pi.add_apply]
  linarith [h1 x hx, h2 x hx]

theorem isSol_add {ω : G → G → ℝ} (hω : IsGraphWeight ω)
    (hfin : ∀ x, {y | 0 < ω x y}.Finite) {μ V : G → ℝ} {O : Set G} {f₁ f₂ u₁ u₂ : G → ℝ}
    (h1 : IsSol ω μ V O f₁ u₁) (h2 : IsSol ω μ V O f₂ u₂) :
    IsSol ω μ V O (f₁ + f₂) (u₁ + u₂) :=
  ⟨isSubsol_add hω hfin h1.1 h2.1, isSupersol_add hω hfin h1.2 h2.2⟩

theorem isSubsol_sub {ω : G → G → ℝ} (hω : IsGraphWeight ω)
    (hfin : ∀ x, {y | 0 < ω x y}.Finite) {μ V : G → ℝ} {O : Set G} {f₁ f₂ u₁ u₂ : G → ℝ}
    (h1 : IsSubsol ω μ V O f₁ u₁) (h2 : IsSupersol ω μ V O f₂ u₂) :
    IsSubsol ω μ V O (f₁ - f₂) (u₁ - u₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact isSubsol_add hω hfin h1 (isSubsol_neg_of_isSupersol h2)

theorem isSupersol_sub {ω : G → G → ℝ} (hω : IsGraphWeight ω)
    (hfin : ∀ x, {y | 0 < ω x y}.Finite) {μ V : G → ℝ} {O : Set G} {f₁ f₂ u₁ u₂ : G → ℝ}
    (h1 : IsSupersol ω μ V O f₁ u₁) (h2 : IsSubsol ω μ V O f₂ u₂) :
    IsSupersol ω μ V O (f₁ - f₂) (u₁ - u₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact isSupersol_add hω hfin h1 (isSupersol_neg_of_isSubsol h2)

theorem isSol_sub {ω : G → G → ℝ} (hω : IsGraphWeight ω)
    (hfin : ∀ x, {y | 0 < ω x y}.Finite) {μ V : G → ℝ} {O : Set G} {f₁ f₂ u₁ u₂ : G → ℝ}
    (h1 : IsSol ω μ V O f₁ u₁) (h2 : IsSol ω μ V O f₂ u₂) :
    IsSol ω μ V O (f₁ - f₂) (u₁ - u₂) :=
  ⟨isSubsol_sub hω hfin h1.1 h2.2, isSupersol_sub hω hfin h1.2 h2.1⟩

end Linearity

private lemma walk_eq_min_of_isDirichletSupersol {ω : G → G → ℝ} (hω : IsGraphWeight ω)
    (hfin : ∀ x, {y | 0 < ω x y}.Finite) {μ V : G → ℝ} (hμ : ∀ x, 0 < μ x)
    (hV : ∀ x, 0 ≤ V x) {Ω : Set G} {u : G → ℝ} (hu : IsDirichletSupersol ω μ V Ω 0 0 u)
    {m : ℝ} (hm_neg : m < 0) (hm_le : ∀ y : G, m ≤ u y) {a b : G}
    (p : (supportGraph ω hω).Walk a b) (ha : u a = m) : u b = m := by
  induction p with
  | nil => exact ha
  | @cons x y _ hadj q ih =>
    have hx_mem : x ∈ Ω := by
      by_contra hnot
      have hge : 0 ≤ u x := hu.2 x hnot
      linarith
    have hpde := hu.1 x hx_mem
    simp only [Pi.zero_apply] at hpde
    have hVux : V x * u x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hV x) (ha ▸ hm_neg.le)
    have hlap : weightedGraphLaplacian ω μ u x ≤ 0 := by linarith
    rw [weightedGraphLaplacian_eq_sum_of_finite hω hfin] at hlap
    have hinv : 0 < (μ x)⁻¹ := inv_pos.mpr (hμ x)
    have hsum_le : ∑ z ∈ (hfin x).toFinset, (u z - u x) * ω x z ≤ 0 := by nlinarith
    have hterm_nn : ∀ z ∈ (hfin x).toFinset, 0 ≤ (u z - u x) * ω x z := fun z _ ↦
      mul_nonneg (sub_nonneg.mpr (ha ▸ hm_le z)) (hω.nonneg x z)
    have hsum_ge : 0 ≤ ∑ z ∈ (hfin x).toFinset, (u z - u x) * ω x z :=
      Finset.sum_nonneg hterm_nn
    have hsum_zero : ∑ z ∈ (hfin x).toFinset, (u z - u x) * ω x z = 0 :=
      le_antisymm hsum_le hsum_ge
    have hxy_pos : 0 < ω x y := (supportGraph_adj ω hω x y).mp hadj
    have hy_mem : y ∈ (hfin x).toFinset := (hfin x).mem_toFinset.mpr (Set.mem_ofPred_eq.mpr hxy_pos)
    have hterm_zero : (u y - u x) * ω x y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero y hy_mem
    have huy : u y = m := by
      rcases mul_eq_zero.mp hterm_zero with hdiff | h0
      · linarith
      · exact absurd h0 hxy_pos.ne'
    exact ih huy

/-- **Weak Maximum Principle**: on an infinite connected locally finite
weighted graph with `0 < μ` and `0 ≤ V`, if `Ω` is finite and `u` is a Dirichlet supersolution of
$\Delta u - V u = 0$ in `Ω` with $u \ge 0$ in `G \ Ω`, then $u \ge 0$ in `Ω`. -/
theorem weak_maximum_principle [Infinite G] {ω : G → G → ℝ} (hω : IsGraphWeight ω)
    (hfin : ∀ x, {y | 0 < ω x y}.Finite) (hconn : (supportGraph ω hω).Connected)
    {μ V : G → ℝ} (hμ : ∀ x, 0 < μ x) (hV : ∀ x, 0 ≤ V x) {Ω : Set G} (hΩ : Ω.Finite)
    {u : G → ℝ} (hu : IsDirichletSupersol ω μ V Ω 0 0 u) :
    ∀ x ∈ Ω, 0 ≤ u x := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨x₁, hx₁, hx₁_neg⟩ := hnot
  have hΩ_ne : hΩ.toFinset.Nonempty := ⟨x₁, hΩ.mem_toFinset.mpr hx₁⟩
  obtain ⟨x₀, _, hx₀_min⟩ := hΩ.toFinset.exists_min_image u hΩ_ne
  have hx₀_neg : u x₀ < 0 := (hx₀_min x₁ (hΩ.mem_toFinset.mpr hx₁)).trans_lt hx₁_neg
  have hm_le : ∀ y : G, u x₀ ≤ u y := by
    intro y
    by_cases hy : y ∈ Ω
    · exact hx₀_min y (hΩ.mem_toFinset.mpr hy)
    · exact hx₀_neg.le.trans (hu.2 y hy)
  obtain ⟨y₀, _, hy₀_not⟩ := Set.infinite_univ.exists_notMem_finite hΩ
  obtain ⟨p⟩ := hconn x₀ y₀
  have hy₀_eq := walk_eq_min_of_isDirichletSupersol hω hfin hμ hV hu hx₀_neg hm_le p rfl
  have hy₀_ge : 0 ≤ u y₀ := hu.2 y₀ hy₀_not
  linarith

/-- Comparison principle corollary of `WeightedGraph.weak_maximum_principle`: on a finite subset
`Ω` of an infinite connected locally finite weighted graph, any Dirichlet subsolution `u` lies
below any Dirichlet supersolution `v` with the same source and boundary data. -/
theorem weak_maximum_principle_le [Infinite G] {ω : G → G → ℝ} (hω : IsGraphWeight ω)
    (hfin : ∀ x, {y | 0 < ω x y}.Finite) (hconn : (supportGraph ω hω).Connected)
    {μ V : G → ℝ} (hμ : ∀ x, 0 < μ x) (hV : ∀ x, 0 ≤ V x) {Ω : Set G} (hΩ : Ω.Finite)
    {f g u v : G → ℝ}
    (hu : IsDirichletSubsol ω μ V Ω f g u) (hv : IsDirichletSupersol ω μ V Ω f g v) :
    ∀ x ∈ Ω, u x ≤ v x := by
  have hdiff : IsDirichletSupersol ω μ V Ω 0 0 (v - u) := by
    refine ⟨?_, fun x hx ↦ ?_⟩
    · simpa only [sub_self] using isSupersol_sub hω hfin hv.1 hu.1
    · simp only [Pi.zero_apply, Pi.sub_apply, sub_nonneg]
      exact (hu.2 x hx).trans (hv.2 x hx)
  intro x hx
  have hge := weak_maximum_principle hω hfin hconn hμ hV hΩ hdiff x hx
  simp only [Pi.sub_apply, sub_nonneg] at hge
  exact hge

end SolutionsAndWMP

section Witnesses

/-- Edge weight induced by `SimpleGraph.natRayGraph` satisfies `IsGraphWeight`. -/
theorem isGraphWeight_simpleGraphWeight_natRayGraph :
    IsGraphWeight (simpleGraphWeight SimpleGraph.natRayGraph) :=
  isGraphWeight_simpleGraphWeight SimpleGraph.natRayGraph

/-- `simpleGraphWeight SimpleGraph.natRayGraph` is locally finite. -/
theorem locallyFinite_simpleGraphWeight_natRayGraph :
    ∀ x : ℕ, {y : ℕ | 0 < simpleGraphWeight SimpleGraph.natRayGraph x y}.Finite := by
  intro x
  refine (SimpleGraph.natRayGraph.neighborFinset x).finite_toSet.subset fun y hy ↦ ?_
  rw [Set.mem_ofPred_eq] at hy
  by_contra hnot
  rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hnot
  rw [simpleGraphWeight_of_not_adj hnot] at hy
  exact lt_irrefl 0 hy

/-- `supportGraph` of `simpleGraphWeight SimpleGraph.natRayGraph` is connected. -/
theorem connected_supportGraph_natRayGraph :
    (supportGraph (simpleGraphWeight SimpleGraph.natRayGraph)
      isGraphWeight_simpleGraphWeight_natRayGraph).Connected := by
  rw [supportGraph_simpleGraphWeight]
  exact SimpleGraph.natRayGraph_connected

private def natRayWalkAux (m : ℕ) : ∀ d : ℕ, SimpleGraph.natRayGraph.Walk m (m + d)
  | 0 => SimpleGraph.Walk.nil
  | d + 1 =>
    (natRayWalkAux m d).concat
      ((SimpleGraph.natRayGraph_adj (m + d) (m + (d + 1))).mpr (Or.inl rfl))

private lemma natRayWalkAux_length (m d : ℕ) : (natRayWalkAux m d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [natRayWalkAux, SimpleGraph.Walk.length_concat, ih]

private lemma abs_sub_le_walk_length_natRayGraph {m n : ℕ}
    (p : SimpleGraph.natRayGraph.Walk m n) : |(n : ℤ) - m| ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v z hadj q ih =>
    rw [SimpleGraph.Walk.length_cons]
    rcases abs_le.mp ih with ⟨hlo, hhi⟩
    rw [abs_le]
    rcases (SimpleGraph.natRayGraph_adj u v).mp hadj with rfl | rfl
    · push_cast at hlo hhi ⊢
      constructor <;> omega
    · push_cast at hlo hhi ⊢
      constructor <;> omega

/-- Exact combinatorial distance on `SimpleGraph.natRayGraph`: $|m - n|$. -/
theorem combDist_natRayGraph (m n : ℕ) :
    combDist (simpleGraphWeight SimpleGraph.natRayGraph)
      isGraphWeight_simpleGraphWeight_natRayGraph m n = if m ≤ n then n - m else m - n := by
  rw [combDist_def, supportGraph_simpleGraphWeight]
  suffices h : ∀ a b : ℕ, a ≤ b → SimpleGraph.natRayGraph.dist a b = b - a by
    split_ifs with hmn
    · exact h m n hmn
    · rw [SimpleGraph.dist_comm]
      exact h n m (Nat.le_of_not_ge hmn)
  intro a b hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  refine le_antisymm ?_ ?_
  · have hle := SimpleGraph.dist_le (natRayWalkAux a d)
    rw [natRayWalkAux_length] at hle
    omega
  · obtain ⟨p, hp⟩ := SimpleGraph.natRayGraph_connected.exists_walk_length_eq_dist a (a + d)
    have hpot := abs_sub_le_walk_length_natRayGraph p
    rw [hp] at hpot
    rcases abs_le.mp hpot with ⟨_, hhi⟩
    push_cast at hhi
    have hle_dist : d ≤ SimpleGraph.natRayGraph.dist a (a + d) := by omega
    omega

/-- Distance to `{0}` on `SimpleGraph.natRayGraph` equals `n`. -/
@[simp]
theorem distToSet_natRayGraph_singleton_zero (n : ℕ) :
    distToSet (simpleGraphWeight SimpleGraph.natRayGraph)
      isGraphWeight_simpleGraphWeight_natRayGraph n {0} = n := by
  obtain ⟨y, hy, heq⟩ := exists_mem_combDist_eq_distToSet connected_supportGraph_natRayGraph
    (Set.singleton_nonempty 0) n
  rw [Set.mem_singleton_iff] at hy
  subst hy
  rw [← heq, combDist_natRayGraph]
  split_ifs <;> omega

/-- The sphere of radius `r` around `{0}` in `SimpleGraph.natRayGraph` is `{r}`. -/
@[simp]
theorem combSphere_natRayGraph_singleton_zero (r : ℕ) :
    combSphere (simpleGraphWeight SimpleGraph.natRayGraph)
      isGraphWeight_simpleGraphWeight_natRayGraph {0} r = {r} := by
  ext n
  simp

/-- Outer degree around `{0}` on `SimpleGraph.natRayGraph` with unit measure is `1`. -/
theorem outerDegree_natRayGraph_singleton_zero (n : ℕ) :
    outerDegree (simpleGraphWeight SimpleGraph.natRayGraph)
      isGraphWeight_simpleGraphWeight_natRayGraph (fun _ ↦ 1) {0} n = 1 := by
  rw [outerDegree_def, distToSet_natRayGraph_singleton_zero, combSphere_natRayGraph_singleton_zero,
    inv_one, one_mul, tsum_eq_single (n + 1) (fun y hy ↦ by simp [hy])]
  have hadj : SimpleGraph.natRayGraph.Adj n (n + 1) :=
    (SimpleGraph.natRayGraph_adj n (n + 1)).mpr (Or.inl rfl)
  rw [Set.indicator_of_mem (Set.mem_singleton (n + 1)), simpleGraphWeight_of_adj hadj]

/-- Inner degree around `{0}` on `SimpleGraph.natRayGraph` with unit measure is `1` for `n ≥ 1`. -/
theorem innerDegree_natRayGraph_singleton_zero {n : ℕ} (hn : 1 ≤ n) :
    innerDegree (simpleGraphWeight SimpleGraph.natRayGraph)
      isGraphWeight_simpleGraphWeight_natRayGraph (fun _ ↦ 1) {0} n = 1 := by
  have hr : 1 ≤ distToSet (simpleGraphWeight SimpleGraph.natRayGraph)
      isGraphWeight_simpleGraphWeight_natRayGraph n {0} := by
    simpa [distToSet_natRayGraph_singleton_zero] using hn
  rw [innerDegree_of_one_le_distToSet hr, distToSet_natRayGraph_singleton_zero,
    combSphere_natRayGraph_singleton_zero, inv_one, one_mul,
    tsum_eq_single (n - 1) (fun y hy ↦ by simp [hy])]
  have hadj : SimpleGraph.natRayGraph.Adj n (n - 1) := by
    rw [SimpleGraph.natRayGraph_adj]
    right
    omega
  rw [Set.indicator_of_mem (Set.mem_singleton (n - 1)), simpleGraphWeight_of_adj hadj]

/-- Positive intended-domain witness: `(SimpleGraph.natRayGraph, 1)` is weakly symmetric with
respect to `{0}`. -/
theorem isWeaklySymmetric_natRayGraph_singleton_zero :
    IsWeaklySymmetric (simpleGraphWeight SimpleGraph.natRayGraph)
      isGraphWeight_simpleGraphWeight_natRayGraph (fun _ ↦ 1) {0} := by
  refine ⟨fun x y _ _ ↦ ?_, fun x y _ hxy ↦ ?_⟩
  · rw [outerDegree_natRayGraph_singleton_zero, outerDegree_natRayGraph_singleton_zero]
  · simp only [distToSet_natRayGraph_singleton_zero] at hxy
    subst hxy
    rfl

/-- Concrete nontrivial evaluation witness for `WeightedGraph.weightedGraphLaplacian` on
`SimpleGraph.natRayGraph`: $\Delta(n \mapsto n^2)(1) = 2$. -/
theorem weightedGraphLaplacian_natRayGraph_sq_one :
    weightedGraphLaplacian (simpleGraphWeight SimpleGraph.natRayGraph) (fun _ ↦ 1)
      (fun n : ℕ ↦ (n : ℝ) ^ 2) 1 = 2 := by
  rw [weightedGraphLaplacian_eq_sum_of_subset isGraphWeight_simpleGraphWeight_natRayGraph
    (s := SimpleGraph.natRayGraph.neighborFinset 1)
    (fun y hy ↦ by
      rw [SimpleGraph.mem_neighborFinset]
      by_contra hnot
      rw [simpleGraphWeight_of_not_adj hnot] at hy
      exact lt_irrefl 0 hy)]
  rw [SimpleGraph.natRayGraph_neighborFinset_succ, Finset.sum_pair (by omega)]
  have h10 : SimpleGraph.natRayGraph.Adj 1 0 := (SimpleGraph.natRayGraph_adj 1 0).mpr (Or.inr rfl)
  have h12 : SimpleGraph.natRayGraph.Adj 1 2 := (SimpleGraph.natRayGraph_adj 1 2).mpr (Or.inl rfl)
  rw [simpleGraphWeight_of_adj h10, simpleGraphWeight_of_adj h12]
  norm_num

/-- Joint intended-domain non-vacuity witness for `WeightedGraph.weak_maximum_principle` on the
infinite connected locally finite weighted graph `SimpleGraph.natRayGraph` with non-constant
positive Dirichlet supersolution `u` on `Ω = {0, 1}` and `V = 2`. -/
theorem exists_weak_maximum_principle_witness_natRayGraph :
    ∃ (ω : ℕ → ℕ → ℝ) (hω : IsGraphWeight ω) (_ : ∀ x, {y | 0 < ω x y}.Finite)
      (_ : (supportGraph ω hω).Connected) (μ V : ℕ → ℝ) (Ω : Set ℕ) (u : ℕ → ℝ),
      (∀ x, 0 < μ x) ∧ (∀ x, 0 ≤ V x) ∧ Ω.Finite ∧ Ω.Nonempty ∧
        IsDirichletSupersol ω μ V Ω 0 0 u ∧ u 0 ≠ u 1 ∧ ∀ x ∈ Ω, 0 ≤ u x := by
  let ω := simpleGraphWeight SimpleGraph.natRayGraph
  have hω := isGraphWeight_simpleGraphWeight_natRayGraph
  have hfin := locallyFinite_simpleGraphWeight_natRayGraph
  have hconn := connected_supportGraph_natRayGraph
  let μ : ℕ → ℝ := fun _ ↦ 1
  let V : ℕ → ℝ := fun _ ↦ 2
  let Ω : Set ℕ := {0, 1}
  let u : ℕ → ℝ := fun n ↦ if n = 0 then 1 else if n = 1 then 2 else 3
  have hΩ : Ω.Finite := (Set.finite_singleton 0).union (Set.finite_singleton 1)
  have hμ : ∀ x, 0 < μ x := fun _ ↦ one_pos
  have hV : ∀ x, 0 ≤ V x := fun _ ↦ by norm_num
  have hlap : ∀ x : ℕ, weightedGraphLaplacian ω μ u x =
      ∑ y ∈ SimpleGraph.natRayGraph.neighborFinset x, (u y - u x) := fun x ↦ by
    rw [weightedGraphLaplacian_eq_sum_of_subset hω (s := SimpleGraph.natRayGraph.neighborFinset x)
      (fun y hy ↦ by
        rw [SimpleGraph.mem_neighborFinset]
        by_contra hnot
        rw [simpleGraphWeight_of_not_adj hnot] at hy
        exact lt_irrefl 0 hy)]
    rw [show μ x = 1 from rfl, inv_one, one_mul]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [SimpleGraph.mem_neighborFinset] at hy
    rw [simpleGraphWeight_of_adj hy, mul_one]
  have hu : IsDirichletSupersol ω μ V Ω 0 0 u := by
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rcases hx with rfl | rfl
      · rw [hlap 0, SimpleGraph.natRayGraph_neighborFinset_zero, Finset.sum_singleton]
        norm_num [u, V]
      · rw [hlap 1, SimpleGraph.natRayGraph_neighborFinset_succ, Finset.sum_pair (by omega)]
        norm_num [u, V]
    · have h0 : x ≠ 0 := fun h ↦ hx (Or.inl h)
      have h1 : x ≠ 1 := fun h ↦ hx (Or.inr h)
      simp [u, h0, h1]
  exact ⟨ω, hω, hfin, hconn, μ, V, Ω, u, hμ, hV, hΩ, ⟨0, Or.inl rfl⟩, hu,
    by norm_num [u], weak_maximum_principle hω hfin hconn hμ hV hΩ hu⟩

private def triRayGraph : SimpleGraph ℕ where
  Adj m n := SimpleGraph.natRayGraph.Adj m n ∨ (m = 0 ∧ n = 2) ∨ (m = 2 ∧ n = 0)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with h | ⟨rfl, h2⟩ | ⟨h2, rfl⟩
    · exact SimpleGraph.natRayGraph.loopless.irrefl _ h
    · exact absurd h2 (by omega)
    · exact absurd h2 (by omega)⟩

private instance instLocallyFiniteTriRayGraph : triRayGraph.LocallyFinite := by
  classical
  intro x
  let s : Finset ℕ :=
    if x = 0 then insert 2 (SimpleGraph.natRayGraph.neighborFinset 0)
    else if x = 2 then insert 0 (SimpleGraph.natRayGraph.neighborFinset 2)
    else SimpleGraph.natRayGraph.neighborFinset x
  refine Fintype.ofFinset s fun y ↦ ?_
  rw [SimpleGraph.mem_neighborSet]
  change y ∈ s ↔ SimpleGraph.natRayGraph.Adj x y ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0)
  by_cases hx0 : x = 0
  · subst hx0
    simp [s]
    tauto
  · by_cases hx2 : x = 2
    · subst hx2
      simp [s]
      tauto
    · simp [s, hx0, hx2, SimpleGraph.mem_neighborFinset]

/-- **Same-sphere positive-weight counterexample**: on a connected locally finite infinite
weighted graph (adding the chord `(0, 2)` to `SimpleGraph.natRayGraph`) with `Ω = {0}`, both `1`
and `2` lie in `combSphere ω hω {0} 1` and `0 < ω 1 2`, disproving the naive claim
`y ∈ combSphere ω hω Ω 0 ∪ combSphere ω hω Ω 2`. -/
theorem exists_pos_weight_same_combSphere :
    ∃ (ω : ℕ → ℕ → ℝ) (hω : IsGraphWeight ω) (_ : ∀ x, {y | 0 < ω x y}.Finite)
      (_ : (supportGraph ω hω).Connected) (Ω : Set ℕ) (x y : ℕ) (r : ℕ),
      Ω.Finite ∧ Ω.Nonempty ∧ 1 ≤ r ∧ x ∈ combSphere ω hω Ω r ∧ 0 < ω x y ∧
        y ∉ combSphere ω hω Ω (r - 1) ∪ combSphere ω hω Ω (r + 1) := by
  let ω := simpleGraphWeight triRayGraph
  have hω : IsGraphWeight ω := isGraphWeight_simpleGraphWeight triRayGraph
  have hfin : ∀ x : ℕ, {y : ℕ | 0 < ω x y}.Finite := fun x ↦
    (triRayGraph.neighborFinset x).finite_toSet.subset fun y hy ↦ by
      rw [Set.mem_ofPred_eq] at hy
      by_contra hnot
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hnot
      have h0 : ω x y = 0 := simpleGraphWeight_of_not_adj hnot
      rw [h0] at hy
      exact lt_irrefl 0 hy
  have hconn : (supportGraph ω hω).Connected := by
    rw [supportGraph_simpleGraphWeight]
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    obtain ⟨p⟩ := SimpleGraph.natRayGraph_connected u v
    exact ⟨p.map ⟨id, fun h ↦ Or.inl h⟩⟩
  have h01 : 0 < ω 0 1 := by
    have hadj : triRayGraph.Adj 0 1 := Or.inl ((SimpleGraph.natRayGraph_adj 0 1).mpr (Or.inl rfl))
    rw [show ω 0 1 = 1 from simpleGraphWeight_of_adj hadj]
    exact one_pos
  have h02 : 0 < ω 0 2 := by
    have hadj : triRayGraph.Adj 0 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
    rw [show ω 0 2 = 1 from simpleGraphWeight_of_adj hadj]
    exact one_pos
  have h12 : 0 < ω 1 2 := by
    have hadj : triRayGraph.Adj 1 2 := Or.inl ((SimpleGraph.natRayGraph_adj 1 2).mpr (Or.inl rfl))
    rw [show ω 1 2 = 1 from simpleGraphWeight_of_adj hadj]
    exact one_pos
  have hd1 : distToSet ω hω 1 {0} = 1 := by
    have hle : distToSet ω hω 1 {0} ≤ 1 := by
      simpa [combDist_eq_one_of_pos h01, combDist_comm] using
        distToSet_le_combDist (x := 1) hconn (Set.mem_singleton 0)
    have hne0 : distToSet ω hω 1 {0} ≠ 0 := by
      rw [ne_eq, distToSet_eq_zero_iff hconn (Set.singleton_nonempty 0), Set.mem_singleton_iff]
      omega
    omega
  have hd2 : distToSet ω hω 2 {0} = 1 := by
    have hle : distToSet ω hω 2 {0} ≤ 1 := by
      simpa [combDist_eq_one_of_pos h02, combDist_comm] using
        distToSet_le_combDist (x := 2) hconn (Set.mem_singleton 0)
    have hne0 : distToSet ω hω 2 {0} ≠ 0 := by
      rw [ne_eq, distToSet_eq_zero_iff hconn (Set.singleton_nonempty 0), Set.mem_singleton_iff]
      omega
    omega
  refine ⟨ω, hω, hfin, hconn, {0}, 1, 2, 1, Set.finite_singleton 0, Set.singleton_nonempty 0,
    le_rfl, hd1, h12, ?_⟩
  simp [hd2]

/-- Sharpness witness for connectedness in `combDist_eq_zero_iff`: on the zero-weight
(disconnected) graph on `ℕ`, `combDist ω hω 0 1 = 0` even though `0 ≠ 1`. -/
theorem exists_combDist_eq_zero_of_not_connected :
    ∃ (ω : ℕ → ℕ → ℝ) (hω : IsGraphWeight ω) (x y : ℕ),
      ¬ (supportGraph ω hω).Connected ∧ x ≠ y ∧ combDist ω hω x y = 0 := by
  let ω : ℕ → ℕ → ℝ := fun _ _ ↦ 0
  have hω : IsGraphWeight ω := ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ summable_zero⟩
  have hnot : ¬ (supportGraph ω hω).Connected := fun hc ↦ by
    obtain ⟨p⟩ := hc 0 1
    cases p with
    | @cons _ v _ hadj _ =>
      have hpos : (0 : ℝ) < 0 := (supportGraph_adj ω hω 0 v).mp hadj
      exact lt_irrefl 0 hpos
  have hd : combDist ω hω 0 1 = 0 := by
    rw [combDist_def]
    refine SimpleGraph.dist_eq_zero_of_not_reachable fun hr ↦ ?_
    obtain ⟨p⟩ := hr
    cases p with
    | @cons _ v _ hadj _ =>
      have hpos : (0 : ℝ) < 0 := (supportGraph_adj ω hω 0 v).mp hadj
      exact lt_irrefl 0 hpos
  exact ⟨ω, hω, 0, 1, hnot, by omega, hd⟩

/-- Sharpness witness for `[Infinite G]` in `WeightedGraph.weak_maximum_principle`: on the finite
graph `K₂` (`Fin 2`), `u ≡ -1` is a Dirichlet supersolution of $\Delta u = 0$ on `Ω = Set.univ`
that is strictly negative on `Ω`. -/
theorem exists_not_weak_maximum_principle_of_finite :
    ∃ (ω : Fin 2 → Fin 2 → ℝ) (hω : IsGraphWeight ω) (_ : ∀ x, {y | 0 < ω x y}.Finite)
      (_ : (supportGraph ω hω).Connected) (μ V : Fin 2 → ℝ) (Ω : Set (Fin 2))
      (u : Fin 2 → ℝ),
      (∀ x, 0 < μ x) ∧ (∀ x, 0 ≤ V x) ∧ Ω.Finite ∧
        IsDirichletSupersol ω μ V Ω 0 0 u ∧ ∃ x ∈ Ω, u x < 0 := by
  let ω := simpleGraphWeight (⊤ : SimpleGraph (Fin 2))
  have hω : IsGraphWeight ω := isGraphWeight_simpleGraphWeight (⊤ : SimpleGraph (Fin 2))
  have hfin : ∀ x : Fin 2, {y | 0 < ω x y}.Finite := fun _ ↦ Set.toFinite _
  have hconn : (supportGraph ω hω).Connected := by
    rw [supportGraph_simpleGraphWeight]
    exact SimpleGraph.connected_top
  refine ⟨ω, hω, hfin, hconn, fun _ ↦ 1, fun _ ↦ 0, Set.univ, fun _ ↦ -1,
    fun _ ↦ one_pos, fun _ ↦ le_rfl, Set.finite_univ, ⟨fun x _ ↦ ?_, fun x hx ↦ ?_⟩,
    0, Set.mem_univ 0, by norm_num⟩
  · simp [weightedGraphLaplacian_const]
  · exact absurd (Set.mem_univ x) hx

/-- Sharpness witness for `0 ≤ V` in `WeightedGraph.weak_maximum_principle`: on
`SimpleGraph.natRayGraph` with `Ω = {0}` and `V 0 = -2 < 0`, `u(0) = -1, u(n+1) = 0` is a
Dirichlet supersolution that fails nonnegativity at `0 ∈ Ω`. -/
theorem exists_not_weak_maximum_principle_of_neg_potential :
    ∃ (ω : ℕ → ℕ → ℝ) (hω : IsGraphWeight ω) (_ : ∀ x, {y | 0 < ω x y}.Finite)
      (_ : (supportGraph ω hω).Connected) (μ V : ℕ → ℝ) (Ω : Set ℕ) (u : ℕ → ℝ),
      (∀ x, 0 < μ x) ∧ Ω.Finite ∧ IsDirichletSupersol ω μ V Ω 0 0 u ∧ ∃ x ∈ Ω, u x < 0 := by
  let ω := simpleGraphWeight SimpleGraph.natRayGraph
  have hω := isGraphWeight_simpleGraphWeight_natRayGraph
  have hfin := locallyFinite_simpleGraphWeight_natRayGraph
  have hconn := connected_supportGraph_natRayGraph
  let μ : ℕ → ℝ := fun _ ↦ 1
  let V : ℕ → ℝ := fun _ ↦ -2
  let Ω : Set ℕ := {0}
  let u : ℕ → ℝ := fun n ↦ if n = 0 then -1 else 0
  have hu : IsDirichletSupersol ω μ V Ω 0 0 u := by
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [weightedGraphLaplacian_eq_sum_of_subset hω
        (s := SimpleGraph.natRayGraph.neighborFinset 0) (fun y hy ↦ by
          rw [SimpleGraph.mem_neighborFinset]
          by_contra hnot
          rw [simpleGraphWeight_of_not_adj hnot] at hy
          exact lt_irrefl 0 hy),
        SimpleGraph.natRayGraph_neighborFinset_zero, Finset.sum_singleton]
      simp [μ, V, u]
    · have h0 : x ≠ 0 := hx
      simp [u, h0]
  exact ⟨ω, hω, hfin, hconn, μ, V, Ω, u, fun _ ↦ one_pos, Set.finite_singleton 0, hu,
    0, Set.mem_singleton 0, by norm_num [u]⟩

end Witnesses

end Papers.arxiv_2406_06505
