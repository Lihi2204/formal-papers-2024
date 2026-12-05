module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen Bagdasaryan, Antonios Kalampakas,
   Mansoor Saburov, "The Price of Cognition and Replicator Equations in Parallel Neural
   Networks", arXiv:2406.06726 (v1), https://arxiv.org/abs/2406.06726. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Order.Basic
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Parallel Neural Networks and Replicator Dynamics

Core definitions and foundational simplex, synaptic damage, and discrete-time replicator
operations for Bagdasaryan, Kalampakas, and Saburov,
*The Price of Cognition and Replicator Equations in Parallel Neural Networks*
(`arXiv:2406.06726v1`).

## Main declarations

- `simplexSet`, `simplexInterior`: the standard simplex $\mathbb{S}^{m-1}$ (realized as the
  weight-function image of `Convexity.StdSimplex ℝ (Fin m)`) and its relative interior
  $\mathrm{int}\mathbb{S}^{m-1}$.
- `supportFinset`: the active link support $\mathrm{supp}(\mathbf{x}) \subseteq \mathbf{I}_m$.
- `faceWeightSum`, `faceDistribution`: the face normalizer $s_\alpha(\mathbf{p})$ and face
  equilibrium point $\mathbf{p}_\alpha$.
- `minWeight`, `maxInvWeight`: $\min_i p_i$ and $\bar{p} = (\min_i p_i)^{-1}$.
- `IsSynapticDamageFnOn`, `IsParallelDamageNetwork`: convexity, strict monotonicity, continuous
  differentiability, and zero-at-zero conditions on synaptic damage functions.
- `damageVector`, `cumulativeDamage`, `IsNeuropeptideEquilibrium`, `IsSynapsesOptimum`,
  `IsNeurotransmittersSynapsesOptimum`: Wardrop equilibria and cumulative damage on parallel
  neural networks.
- `scaledDamageNetwork`, `polyDamageNetwork`: homogeneous-profile and polynomial-degree parallel
  network families achieving unit price of cognition.
- `replicatorStep`, `replicatorOrbit`, `maxMarginalDamage`: discrete-time replicator map
  $\mathcal{R}$, its iterates, and the upper marginal bound $\mu$.
- `IsReplicatorNashEquilibrium`, `IsStrictReplicatorNashEquilibrium`, `IsLyapunovFnOn`,
  `IsDecreasingLyapunovFnOn`, `lyapunovRatioDiff`, `faceLyapunovRatioDiff`,
  `IsStableFixedPoint`, `IsAttractingFixedPoint`, `IsAsymptoticallyStableFixedPoint`, `l1Dist`:
  game-theoretic and dynamical notions on $\mathbb{S}^{m-1}$.

## Source correspondence

- Section 2 (`sec2`, lines 238–318): `simplexSet`, `simplexInterior`, `supportFinset`,
  `IsSynapticDamageFnOn`, `IsParallelDamageNetwork`, `damageVector`, `cumulativeDamage`,
  `IsNeuropeptideEquilibrium`, `IsSynapsesOptimum`, `IsNeurotransmittersSynapsesOptimum`,
  `scaledDamageNetwork`, `polyDamageNetwork`.
- Section 3 (`REdefinedbyRM`, `NE`, lines 336–352): `replicatorStep`, `replicatorOrbit`,
  `maxMarginalDamage`, `faceWeightSum`, `faceDistribution`, `IsReplicatorNashEquilibrium`,
  `IsStrictReplicatorNashEquilibrium`.
- Subsection 3.1 (`LF`, lines 371–382): `IsLyapunovFnOn`, `IsDecreasingLyapunovFnOn`,
  `lyapunovRatioDiff`, `faceLyapunovRatioDiff`.
- Subsection 3.2 (lines 427–429, 488): `IsStableFixedPoint`, `IsAttractingFixedPoint`,
  `IsAsymptoticallyStableFixedPoint`, `l1Dist`.
-/

public section

namespace Papers.arxiv_2406_06726

open scoped BigOperators
open Filter Topology

/-! ### Standard Simplex, Interior, Support, and Faces -/

/-- The standard simplex $\mathbb{S}^{m-1} \subset \mathbb{R}^m$ realized as the weight-vector
image of `Convexity.StdSimplex ℝ (Fin m)`. -/
def simplexSet (m : ℕ) : Set (Fin m → ℝ) :=
  Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights)

/-- Unfolding lemma for `simplexSet`. -/
theorem simplexSet_def (m : ℕ) :
    simplexSet m = Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights) := by
  unfold simplexSet; rfl

/-- Membership characterization for `simplexSet m`. -/
@[simp, grind =]
theorem mem_simplexSet_iff {m : ℕ} {x : Fin m → ℝ} :
    x ∈ simplexSet m ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by
  unfold simplexSet
  exact Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

/-- Convexity of `simplexSet m`. -/
theorem convex_simplexSet (m : ℕ) : Convex ℝ (simplexSet m) := by
  unfold simplexSet
  exact Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin m)

/-- Compactness of `simplexSet m`. -/
theorem isCompact_simplexSet (m : ℕ) : IsCompact (simplexSet m) := by
  have hclosed : IsClosed (simplexSet m) := by
    have heq : simplexSet m = (⋂ i : Fin m, {x : Fin m → ℝ | 0 ≤ x i}) ∩
        {x : Fin m → ℝ | ∑ i : Fin m, x i = 1} := by
      ext x
      simp
    rw [heq]
    exact IsClosed.inter
      (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
      (isClosed_eq (by fun_prop) continuous_const)
  have hbdd : Bornology.IsBounded (simplexSet m) := by
    unfold simplexSet
    exact Convexity.StdSimplex.isBounded_range_toFun_comp_weights (Fin m)
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- Closedness of `simplexSet m`. -/
theorem isClosed_simplexSet (m : ℕ) : IsClosed (simplexSet m) :=
  (isCompact_simplexSet m).isClosed

/-- Coordinates of a simplex distribution are bounded above by `1`. -/
theorem coord_le_one_of_mem_simplexSet {m : ℕ} {x : Fin m → ℝ}
    (hx : x ∈ simplexSet m) (i : Fin m) : x i ≤ 1 := by
  obtain ⟨h0, hsum⟩ := mem_simplexSet_iff.mp hx
  have hle : x i ≤ ∑ j, x j :=
    Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)
  linarith

/-- The relative interior $\mathrm{int}\mathbb{S}^{m-1}$ of the standard simplex, consisting of
probability distributions on `Fin m` with strictly positive coordinates. -/
def simplexInterior (m : ℕ) : Set (Fin m → ℝ) :=
  {x ∈ simplexSet m | ∀ i, 0 < x i}

/-- Unfolding lemma for `simplexInterior`. -/
theorem simplexInterior_def (m : ℕ) :
    simplexInterior m = {x ∈ simplexSet m | ∀ i, 0 < x i} := by
  unfold simplexInterior; rfl

/-- Membership characterization for `simplexInterior`. -/
@[simp, grind =]
theorem mem_simplexInterior_iff {m : ℕ} {x : Fin m → ℝ} :
    x ∈ simplexInterior m ↔ (∀ i, 0 < x i) ∧ ∑ i, x i = 1 := by
  unfold simplexInterior
  rw [Set.mem_ofPred_eq, mem_simplexSet_iff]
  exact ⟨fun ⟨⟨_, hsum⟩, hpos⟩ ↦ ⟨hpos, hsum⟩,
    fun ⟨hpos, hsum⟩ ↦ ⟨⟨fun i ↦ (hpos i).le, hsum⟩, hpos⟩⟩

/-- Every point of `simplexInterior m` lies in `simplexSet m`. -/
theorem simplexInterior_subset_simplexSet (m : ℕ) :
    simplexInterior m ⊆ simplexSet m := by
  unfold simplexInterior
  exact fun _ hx ↦ hx.1

/-- Coordinates of an interior simplex distribution are strictly less than `1` when `2 ≤ m`. -/
theorem coord_lt_one_of_mem_simplexInterior {m : ℕ} [Nontrivial (Fin m)] {x : Fin m → ℝ}
    (hx : x ∈ simplexInterior m) (i : Fin m) : x i < 1 := by
  obtain ⟨hpos, hsum⟩ := mem_simplexInterior_iff.mp hx
  obtain ⟨j, hij⟩ := exists_ne i
  have hle : x i + x j ≤ ∑ k, x k :=
    Finset.add_le_sum (fun k _ ↦ (hpos k).le) (Finset.mem_univ i) (Finset.mem_univ j) hij.symm
  linarith [hpos j]

/-- For `NeZero m`, the barycenter lies in `simplexInterior m`. -/
theorem barycenter_mem_simplexInterior (m : ℕ) [NeZero m] :
    (fun _ : Fin m ↦ (m : ℝ)⁻¹) ∈ simplexInterior m := by
  rw [mem_simplexInterior_iff]
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  refine ⟨fun _ ↦ inv_pos.mpr hm, ?_⟩
  simp [mul_inv_cancel₀ hm.ne']

/-- For `NeZero m`, `simplexInterior m` is nonempty. -/
theorem simplexInterior_nonempty (m : ℕ) [NeZero m] : (simplexInterior m).Nonempty :=
  ⟨_, barycenter_mem_simplexInterior m⟩

/-- For `NeZero m`, `simplexSet m` is nonempty. -/
theorem simplexSet_nonempty (m : ℕ) [NeZero m] : (simplexSet m).Nonempty :=
  ⟨_, simplexInterior_subset_simplexSet m (barycenter_mem_simplexInterior m)⟩

/-- The support $\mathrm{supp}(\mathbf{x}) = \{i \in \mathbf{I}_m : x_i \neq 0\}$. -/
noncomputable def supportFinset {m : ℕ} (x : Fin m → ℝ) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i ↦ x i ≠ 0)

/-- Membership in `supportFinset x`. -/
@[simp, grind =]
theorem mem_supportFinset_iff {m : ℕ} {x : Fin m → ℝ} {i : Fin m} :
    i ∈ supportFinset x ↔ x i ≠ 0 := by
  classical
  simp [supportFinset]

/-- Positive coordinates on `simplexSet` coincide with membership in `supportFinset`. -/
theorem pos_iff_mem_supportFinset_of_mem_simplexSet {m : ℕ} {x : Fin m → ℝ}
    (hx : x ∈ simplexSet m) {i : Fin m} :
    0 < x i ↔ i ∈ supportFinset x := by
  rw [mem_supportFinset_iff]
  have h0 : 0 ≤ x i := (mem_simplexSet_iff.mp hx).1 i
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne h0 h.symm⟩

/-- A point of `simplexSet m` lies in `simplexInterior m` iff its support is `univ`. -/
theorem mem_simplexInterior_iff_supportFinset_eq_univ {m : ℕ} {x : Fin m → ℝ}
    (hx : x ∈ simplexSet m) :
    x ∈ simplexInterior m ↔ supportFinset x = Finset.univ := by
  rw [mem_simplexInterior_iff]
  have hsum : ∑ i, x i = 1 := (mem_simplexSet_iff.mp hx).2
  refine ⟨fun ⟨hpos, _⟩ ↦ ?_, fun hsupp ↦ ⟨fun i ↦ ?_, hsum⟩⟩
  · ext i
    simp [(hpos i).ne']
  · rw [pos_iff_mem_supportFinset_of_mem_simplexSet hx, hsupp]
    exact Finset.mem_univ i

/-- Every point in `simplexSet m` has nonempty support. -/
theorem supportFinset_nonempty_of_mem_simplexSet {m : ℕ} {x : Fin m → ℝ}
    (hx : x ∈ simplexSet m) : (supportFinset x).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hzero : ∀ i, x i = 0 := by
    intro i
    by_contra hne
    have : i ∈ supportFinset x := mem_supportFinset_iff.mpr hne
    rw [hempty] at this
    exact Finset.notMem_empty i this
  have hsum : ∑ i, x i = 1 := (mem_simplexSet_iff.mp hx).2
  simp [hzero] at hsum

/-- The sum $s_\alpha(\mathbf{p}) = \sum_{i \in \alpha} p_i$ of reference weights on a subset
$\alpha \subseteq \mathbf{I}_m$. -/
def faceWeightSum {m : ℕ} (p : Fin m → ℝ) (α : Finset (Fin m)) : ℝ :=
  ∑ i ∈ α, p i

/-- Unfolding lemma for `faceWeightSum`. -/
theorem faceWeightSum_def {m : ℕ} (p : Fin m → ℝ) (α : Finset (Fin m)) :
    faceWeightSum p α = ∑ i ∈ α, p i := by
  unfold faceWeightSum; rfl

/-- Positivity of $s_\alpha(\mathbf{p})$ for $\mathbf{p} \in \mathrm{int}\mathbb{S}^{m-1}$ and
nonempty $\alpha$. -/
theorem faceWeightSum_pos {m : ℕ} {p : Fin m → ℝ} (hp : p ∈ simplexInterior m)
    {α : Finset (Fin m)} (hα : α.Nonempty) : 0 < faceWeightSum p α := by
  rw [faceWeightSum_def]
  exact Finset.sum_pos (fun i _ ↦ (mem_simplexInterior_iff.mp hp).1 i) hα

/-- For $\alpha = \mathrm{univ}$, $s_{\mathbf{I}_m}(\mathbf{p}) = 1$. -/
@[simp]
theorem faceWeightSum_univ {m : ℕ} {p : Fin m → ℝ} (hp : p ∈ simplexSet m) :
    faceWeightSum p Finset.univ = 1 := by
  rw [faceWeightSum_def]
  exact (mem_simplexSet_iff.mp hp).2

/-- The face equilibrium distribution $\mathbf{p}_\alpha = \frac{1}{s_\alpha(\mathbf{p})}
\sum_{i \in \alpha} p_i \mathbf{e}_i$. -/
noncomputable def faceDistribution {m : ℕ} (p : Fin m → ℝ) (α : Finset (Fin m)) : Fin m → ℝ := by
  classical
  exact fun i ↦ if i ∈ α then p i / faceWeightSum p α else 0

/-- Evaluation of `faceDistribution` on coordinates in `α`. -/
@[simp]
theorem faceDistribution_apply_of_mem {m : ℕ} (p : Fin m → ℝ) {α : Finset (Fin m)} {i : Fin m}
    (hi : i ∈ α) : faceDistribution p α i = p i / faceWeightSum p α := by
  classical
  simp [faceDistribution, hi]

/-- Evaluation of `faceDistribution` on coordinates outside `α`. -/
@[simp]
theorem faceDistribution_apply_of_notMem {m : ℕ} (p : Fin m → ℝ) {α : Finset (Fin m)} {i : Fin m}
    (hi : i ∉ α) : faceDistribution p α i = 0 := by
  classical
  simp [faceDistribution, hi]

/-- `faceDistribution p Finset.univ` equals `p` for any `p ∈ simplexSet m`. -/
@[simp]
theorem faceDistribution_univ {m : ℕ} {p : Fin m → ℝ} (hp : p ∈ simplexSet m) :
    faceDistribution p Finset.univ = p := by
  ext i
  simp [faceWeightSum_univ hp]

/-- For $\mathbf{p} \in \mathrm{int}\mathbb{S}^{m-1}$ and nonempty $\alpha$, $\mathbf{p}_\alpha$
lies in $\mathbb{S}^{m-1}$. -/
theorem faceDistribution_mem_simplexSet {m : ℕ} {p : Fin m → ℝ} (hp : p ∈ simplexInterior m)
    {α : Finset (Fin m)} (hα : α.Nonempty) :
    faceDistribution p α ∈ simplexSet m := by
  classical
  rw [mem_simplexSet_iff]
  have hs : 0 < faceWeightSum p α := faceWeightSum_pos hp hα
  have hp0 : ∀ i, 0 < p i := (mem_simplexInterior_iff.mp hp).1
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases hi : i ∈ α
    · simp [hi, div_nonneg (hp0 i).le hs.le]
    · simp [hi]
  · simp only [faceDistribution, Finset.sum_ite_mem, Finset.univ_inter, div_eq_mul_inv,
      ← Finset.sum_mul, ← faceWeightSum_def]
    exact mul_inv_cancel₀ hs.ne'

/-- The support of $\mathbf{p}_\alpha$ equals $\alpha$ when
$\mathbf{p} \in \mathrm{int}\mathbb{S}^{m-1}$ and $\alpha$ is nonempty. -/
@[simp]
theorem supportFinset_faceDistribution {m : ℕ} {p : Fin m → ℝ} (hp : p ∈ simplexInterior m)
    {α : Finset (Fin m)} (hα : α.Nonempty) :
    supportFinset (faceDistribution p α) = α := by
  ext i
  rw [mem_supportFinset_iff]
  have hs : 0 < faceWeightSum p α := faceWeightSum_pos hp hα
  have hp0 : 0 < p i := (mem_simplexInterior_iff.mp hp).1 i
  by_cases hi : i ∈ α <;> simp [hi, div_ne_zero hp0.ne' hs.ne']

/-- Distinct nonempty subsets produce distinct face distributions $\mathbf{p}_\alpha$. -/
theorem faceDistribution_injOn {m : ℕ} {p : Fin m → ℝ} (hp : p ∈ simplexInterior m) :
    Set.InjOn (faceDistribution p) {α : Finset (Fin m) | α.Nonempty} := by
  intro α hα β hβ h_eq
  have h1 := supportFinset_faceDistribution hp hα
  have h2 := supportFinset_faceDistribution hp hβ
  rw [h_eq] at h1
  exact h1.symm.trans h2

/-- Minimum weight $\min_{i \in \mathbf{I}_m} p_i$. -/
def minWeight {m : ℕ} [NeZero m] (p : Fin m → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty p

/-- Unfolding lemma for `minWeight`. -/
theorem minWeight_def {m : ℕ} [NeZero m] (p : Fin m → ℝ) :
    minWeight p = Finset.univ.inf' Finset.univ_nonempty p := by
  unfold minWeight; rfl

/-- `minWeight p ≤ p i` for every index `i`. -/
theorem minWeight_le {m : ℕ} [NeZero m] (p : Fin m → ℝ) (i : Fin m) : minWeight p ≤ p i := by
  rw [minWeight_def]
  exact Finset.inf'_le p (Finset.mem_univ i)

/-- Positivity of `minWeight p` for $\mathbf{p} \in \mathrm{int}\mathbb{S}^{m-1}$. -/
theorem minWeight_pos {m : ℕ} [NeZero m] {p : Fin m → ℝ} (hp : p ∈ simplexInterior m) :
    0 < minWeight p := by
  rw [minWeight_def, Finset.lt_inf'_iff]
  exact fun i _ ↦ (mem_simplexInterior_iff.mp hp).1 i

/-- `minWeight p ≤ 1` for $\mathbf{p} \in \mathrm{int}\mathbb{S}^{m-1}$. -/
theorem minWeight_le_one {m : ℕ} [NeZero m] {p : Fin m → ℝ} (hp : p ∈ simplexInterior m) :
    minWeight p ≤ 1 := by
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin m))
  exact (minWeight_le p i).trans
    (coord_le_one_of_mem_simplexSet (simplexInterior_subset_simplexSet m hp) i)

/-- Upper concentration bound $\bar{p} := (\min_{i \in \mathbf{I}_m} p_i)^{-1}$. -/
noncomputable def maxInvWeight {m : ℕ} [NeZero m] (p : Fin m → ℝ) : ℝ :=
  (minWeight p)⁻¹

/-- Unfolding lemma for `maxInvWeight`. -/
theorem maxInvWeight_def {m : ℕ} [NeZero m] (p : Fin m → ℝ) :
    maxInvWeight p = (minWeight p)⁻¹ := by
  unfold maxInvWeight; rfl

/-- $1 \le \bar{p}$ for every $\mathbf{p} \in \mathrm{int}\mathbb{S}^{m-1}$. -/
theorem one_le_maxInvWeight {m : ℕ} [NeZero m] {p : Fin m → ℝ} (hp : p ∈ simplexInterior m) :
    1 ≤ maxInvWeight p := by
  rw [maxInvWeight_def]
  exact (one_le_inv₀ (minWeight_pos hp)).mpr (minWeight_le_one hp)

/-- $0 < \bar{p}$ for every $\mathbf{p} \in \mathrm{int}\mathbb{S}^{m-1}$. -/
theorem maxInvWeight_pos {m : ℕ} [NeZero m] {p : Fin m → ℝ} (hp : p ∈ simplexInterior m) :
    0 < maxInvWeight p :=
  lt_of_lt_of_le zero_lt_one (one_le_maxInvWeight hp)

/-- For $\mathbf{x} \in \mathbb{S}^{m-1}$ and $\mathbf{p} \in \mathrm{int}\mathbb{S}^{m-1}$, each
concentration ratio $x_k / p_k$ lies in $[0, \bar{p}]$. -/
theorem div_weight_mem_Icc {m : ℕ} [NeZero m] {p x : Fin m → ℝ}
    (hp : p ∈ simplexInterior m) (hx : x ∈ simplexSet m) (k : Fin m) :
    x k / p k ∈ Set.Icc 0 (maxInvWeight p) := by
  have hx0 : 0 ≤ x k := (mem_simplexSet_iff.mp hx).1 k
  have hx1 : x k ≤ 1 := coord_le_one_of_mem_simplexSet hx k
  have hpk : 0 < p k := (mem_simplexInterior_iff.mp hp).1 k
  have hm : 0 < minWeight p := minWeight_pos hp
  refine ⟨div_nonneg hx0 hpk.le, ?_⟩
  rw [maxInvWeight_def, inv_eq_one_div]
  exact div_le_div₀ zero_le_one hx1 hm (minWeight_le p k)

/-! ### Synaptic Damage Functions and Parallel Neural Networks -/

/-- A function $\ell : \mathbb{R} \to \mathbb{R}$ is a synaptic damage function on an interval
$s \subseteq [0, \infty)$ (containing $0$) if it is convex on $s$, strictly increasing on $s$,
continuously differentiable (`ContDiffOn ℝ 1`) on $s$, and satisfies $\ell(0) = 0$. -/
def IsSynapticDamageFnOn (s : Set ℝ) (ℓ : ℝ → ℝ) : Prop :=
  ConvexOn ℝ s ℓ ∧ StrictMonoOn ℓ s ∧ ContDiffOn ℝ 1 ℓ s ∧ ℓ 0 = 0

/-- Unfolding lemma for `IsSynapticDamageFnOn`. -/
theorem isSynapticDamageFnOn_iff {s : Set ℝ} {ℓ : ℝ → ℝ} :
    IsSynapticDamageFnOn s ℓ ↔
      ConvexOn ℝ s ℓ ∧ StrictMonoOn ℓ s ∧ ContDiffOn ℝ 1 ℓ s ∧ ℓ 0 = 0 := by
  unfold IsSynapticDamageFnOn; rfl

/-- Restricting a synaptic damage function from $[0, \infty)$ to $[0, b]$ preserves
`IsSynapticDamageFnOn`. -/
theorem IsSynapticDamageFnOn.mono_Icc {ℓ : ℝ → ℝ} (hℓ : IsSynapticDamageFnOn (Set.Ici 0) ℓ)
    {b : ℝ} : IsSynapticDamageFnOn (Set.Icc 0 b) ℓ := by
  have hsub : Set.Icc 0 b ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
  exact ⟨hℓ.1.subset hsub (convex_Icc 0 b), hℓ.2.1.mono hsub, hℓ.2.2.1.mono hsub, hℓ.2.2.2⟩

/-- A parallel neural network $\mathbf{L}_m = (\ell_1, \dots, \ell_m)$ where every synaptic link
has a synaptic damage function on $[0, \infty)$. -/
def IsParallelDamageNetwork {m : ℕ} (L : Fin m → ℝ → ℝ) : Prop :=
  ∀ k, IsSynapticDamageFnOn (Set.Ici 0) (L k)

/-- Unfolding lemma for `IsParallelDamageNetwork`. -/
theorem isParallelDamageNetwork_iff {m : ℕ} {L : Fin m → ℝ → ℝ} :
    IsParallelDamageNetwork L ↔ ∀ k, IsSynapticDamageFnOn (Set.Ici 0) (L k) := by
  unfold IsParallelDamageNetwork; rfl

/-- The synaptic damage vector $\mathbf{L}_m(\mathbf{x}) = (\ell_1(x_1), \dots, \ell_m(x_m))$. -/
def damageVector {m : ℕ} (L : Fin m → ℝ → ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun k ↦ L k (x k)

/-- Coordinate evaluation of `damageVector`. -/
@[simp]
theorem damageVector_apply {m : ℕ} (L : Fin m → ℝ → ℝ) (x : Fin m → ℝ) (k : Fin m) :
    damageVector L x k = L k (x k) := by
  unfold damageVector; rfl

/-- Cumulative damage $\mathbf{CD}(\mathbf{x}) = \sum_{i=1}^m x_i \ell_i(x_i)$ experienced by all
synapses at distribution $\mathbf{x}$. -/
def cumulativeDamage {m : ℕ} (L : Fin m → ℝ → ℝ) (x : Fin m → ℝ) : ℝ :=
  ∑ i, x i * L i (x i)

/-- Unfolding lemma for `cumulativeDamage`. -/
theorem cumulativeDamage_def {m : ℕ} (L : Fin m → ℝ → ℝ) (x : Fin m → ℝ) :
    cumulativeDamage L x = ∑ i, x i * L i (x i) := by
  unfold cumulativeDamage; rfl

/-- Wardrop's first principle: $\mathbf{x} \in \mathbb{S}^{m-1}$ is a *neuropeptide/neurotransmitter
equilibrium* if $\ell_i(x_i) = \ell_j(x_j)$ for all $i, j \in \mathbf{I}_m$. -/
def IsNeuropeptideEquilibrium {m : ℕ} (L : Fin m → ℝ → ℝ) (x : Fin m → ℝ) : Prop :=
  x ∈ simplexSet m ∧ ∀ i j, L i (x i) = L j (x j)

/-- Unfolding lemma for `IsNeuropeptideEquilibrium`. -/
theorem isNeuropeptideEquilibrium_iff {m : ℕ} {L : Fin m → ℝ → ℝ} {x : Fin m → ℝ} :
    IsNeuropeptideEquilibrium L x ↔ x ∈ simplexSet m ∧ ∀ i j, L i (x i) = L j (x j) := by
  unfold IsNeuropeptideEquilibrium; rfl

/-- Wardrop's second principle: $\mathbf{x} \in \mathbb{S}^{m-1}$ is a *synapses optimum* if it
minimizes cumulative damage $\mathbf{CD}$ over $\mathbb{S}^{m-1}$. -/
def IsSynapsesOptimum {m : ℕ} (L : Fin m → ℝ → ℝ) (x : Fin m → ℝ) : Prop :=
  x ∈ simplexSet m ∧ ∀ y ∈ simplexSet m, cumulativeDamage L x ≤ cumulativeDamage L y

/-- Unfolding lemma for `IsSynapsesOptimum`. -/
theorem isSynapsesOptimum_iff {m : ℕ} {L : Fin m → ℝ → ℝ} {x : Fin m → ℝ} :
    IsSynapsesOptimum L x ↔
      x ∈ simplexSet m ∧ ∀ y ∈ simplexSet m, cumulativeDamage L x ≤ cumulativeDamage L y := by
  unfold IsSynapsesOptimum; rfl

/-- A distribution $\mathbf{x} \in \mathbb{S}^{m-1}$ is a *neurotransmitters-synapses optimum*
when it is simultaneously a neuropeptide equilibrium and a synapses optimum. -/
def IsNeurotransmittersSynapsesOptimum {m : ℕ} (L : Fin m → ℝ → ℝ) (x : Fin m → ℝ) : Prop :=
  IsNeuropeptideEquilibrium L x ∧ IsSynapsesOptimum L x

/-- Unfolding lemma for `IsNeurotransmittersSynapsesOptimum`. -/
theorem isNeurotransmittersSynapsesOptimum_iff {m : ℕ} {L : Fin m → ℝ → ℝ} {x : Fin m → ℝ} :
    IsNeurotransmittersSynapsesOptimum L x ↔
      IsNeuropeptideEquilibrium L x ∧ IsSynapsesOptimum L x := by
  unfold IsNeurotransmittersSynapsesOptimum; rfl

/-- Scaled homogeneous damage network $\mathbf{\Phi}_m(\mathbf{x}) = (\ell(x_1/p_1), \dots,
\ell(x_m/p_m))$ associated with reference distribution
$\mathbf{p} \in \mathrm{int}\mathbb{S}^{m-1}$. -/
noncomputable def scaledDamageNetwork {m : ℕ} (ℓ : ℝ → ℝ) (p : Fin m → ℝ) : Fin m → ℝ → ℝ :=
  fun k z ↦ ℓ (z / p k)

/-- Evaluation of `scaledDamageNetwork`. -/
@[simp]
theorem scaledDamageNetwork_apply {m : ℕ} (ℓ : ℝ → ℝ) (p : Fin m → ℝ) (k : Fin m) (z : ℝ) :
    scaledDamageNetwork ℓ p k z = ℓ (z / p k) := by
  unfold scaledDamageNetwork; rfl

/-- Heterogeneous polynomial damage family from Section 2: for link $i \in \mathrm{Fin}\ m$
(corresponding to $1$-based index $i + 1$),
$\ell_i(x_i) = \sum_{k=1}^{i+1} \frac{a_{i,k}}{k} (x_i / p_i)^k +
\sum_{k=2}^{i+1} \frac{k-1}{k} a_{i,k}$. -/
noncomputable def polyDamageNetwork {m : ℕ} (p : Fin m → ℝ) (a : Fin m → ℕ → ℝ) :
    Fin m → ℝ → ℝ :=
  fun i z ↦
    (∑ k ∈ Finset.Icc 1 (i.val + 1), (a i k / (k : ℝ)) * (z / p i) ^ k) +
      ∑ k ∈ Finset.Icc 2 (i.val + 1), (((k : ℝ) - 1) / (k : ℝ)) * a i k

/-- Evaluation of `polyDamageNetwork`. -/
theorem polyDamageNetwork_apply {m : ℕ} (p : Fin m → ℝ) (a : Fin m → ℕ → ℝ)
    (i : Fin m) (z : ℝ) :
    polyDamageNetwork p a i z =
      (∑ k ∈ Finset.Icc 1 (i.val + 1), (a i k / (k : ℝ)) * (z / p i) ^ k) +
        ∑ k ∈ Finset.Icc 2 (i.val + 1), (((k : ℝ) - 1) / (k : ℝ)) * a i k := by
  unfold polyDamageNetwork; rfl

/-! ### Discrete-Time Replicator Dynamics, Nash Equilibria, Lyapunov Functions, and Stability -/

/-- Discrete-time replicator operator $\mathcal{R} : \mathbb{S}^{m-1} \to \mathbb{S}^{m-1}$:
$(\mathcal{R}(\mathbf{x}))_k = x_k \left[1 + \varepsilon\left(\ell(x_k/p_k) -
\sum_{i=1}^m x_i \ell(x_i/p_i)\right)\right]$. -/
noncomputable def replicatorStep {m : ℕ} (ℓ : ℝ → ℝ) (p : Fin m → ℝ) (ε : ℝ)
    (x : Fin m → ℝ) : Fin m → ℝ :=
  fun k ↦ x k * (1 + ε * (ℓ (x k / p k) - ∑ i, x i * ℓ (x i / p i)))

/-- Coordinate evaluation of `replicatorStep`. -/
@[simp]
theorem replicatorStep_apply {m : ℕ} (ℓ : ℝ → ℝ) (p : Fin m → ℝ) (ε : ℝ)
    (x : Fin m → ℝ) (k : Fin m) :
    replicatorStep ℓ p ε x k =
      x k * (1 + ε * (ℓ (x k / p k) - ∑ i, x i * ℓ (x i / p i))) := by
  unfold replicatorStep; rfl

/-- The $n$-th discrete-time iterate $\mathcal{R}^{(n)}(\mathbf{x})$. -/
noncomputable def replicatorOrbit {m : ℕ} (ℓ : ℝ → ℝ) (p : Fin m → ℝ) (ε : ℝ)
    (x : Fin m → ℝ) (n : ℕ) : Fin m → ℝ :=
  (replicatorStep ℓ p ε)^[n] x

/-- Unfolding lemma for `replicatorOrbit`. -/
theorem replicatorOrbit_def {m : ℕ} (ℓ : ℝ → ℝ) (p : Fin m → ℝ) (ε : ℝ)
    (x : Fin m → ℝ) (n : ℕ) :
    replicatorOrbit ℓ p ε x n = (replicatorStep ℓ p ε)^[n] x := by
  unfold replicatorOrbit; rfl

/-- Zero-step evaluation of `replicatorOrbit`. -/
@[simp]
theorem replicatorOrbit_zero {m : ℕ} (ℓ : ℝ → ℝ) (p : Fin m → ℝ) (ε : ℝ) (x : Fin m → ℝ) :
    replicatorOrbit ℓ p ε x 0 = x := by
  unfold replicatorOrbit; rfl

/-- Successor-step evaluation of `replicatorOrbit`. -/
@[simp]
theorem replicatorOrbit_succ {m : ℕ} (ℓ : ℝ → ℝ) (p : Fin m → ℝ) (ε : ℝ)
    (x : Fin m → ℝ) (n : ℕ) :
    replicatorOrbit ℓ p ε x (n + 1) = replicatorStep ℓ p ε (replicatorOrbit ℓ p ε x n) := by
  unfold replicatorOrbit
  exact Function.iterate_succ_apply' _ _ _

/-- The marginal cumulative damage derivative $\frac{d}{dz}(z \ell(z))$. -/
noncomputable def derivProductDamage (ℓ : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (fun t ↦ t * ℓ t) z

/-- Unfolding lemma for `derivProductDamage`. -/
theorem derivProductDamage_def (ℓ : ℝ → ℝ) (z : ℝ) :
    derivProductDamage ℓ z = deriv (fun t ↦ t * ℓ t) z := by
  unfold derivProductDamage; rfl

/-- The maximum marginal damage $\mu := \max_{z \in [0, \bar{p}]} \frac{d}{dz}(z \ell(z))$. -/
noncomputable def maxMarginalDamage {m : ℕ} [NeZero m] (ℓ : ℝ → ℝ) (p : Fin m → ℝ) : ℝ :=
  sSup (derivProductDamage ℓ '' Set.Icc 0 (maxInvWeight p))

/-- Unfolding lemma for `maxMarginalDamage`. -/
theorem maxMarginalDamage_def {m : ℕ} [NeZero m] (ℓ : ℝ → ℝ) (p : Fin m → ℝ) :
    maxMarginalDamage ℓ p = sSup (derivProductDamage ℓ '' Set.Icc 0 (maxInvWeight p)) := by
  unfold maxMarginalDamage; rfl

/-- A distribution $\mathbf{x} \in \mathbb{S}^{m-1}$ is a *Nash equilibrium* of the replicator
equation if $\langle \mathbf{y}, \varepsilon \mathbf{\Phi}_m(\mathbf{x}/\mathbf{p})\rangle \le
\langle \mathbf{x}, \varepsilon \mathbf{\Phi}_m(\mathbf{x}/\mathbf{p})\rangle$ for every
$\mathbf{y} \in \mathbb{S}^{m-1}$. -/
def IsReplicatorNashEquilibrium {m : ℕ} (ℓ : ℝ → ℝ) (p : Fin m → ℝ) (ε : ℝ)
    (x : Fin m → ℝ) : Prop :=
  x ∈ simplexSet m ∧
    ∀ y ∈ simplexSet m,
      ∑ i, y i * (ε * ℓ (x i / p i)) ≤ ∑ i, x i * (ε * ℓ (x i / p i))

/-- Unfolding lemma for `IsReplicatorNashEquilibrium`. -/
theorem isReplicatorNashEquilibrium_iff {m : ℕ} {ℓ : ℝ → ℝ} {p : Fin m → ℝ} {ε : ℝ}
    {x : Fin m → ℝ} :
    IsReplicatorNashEquilibrium ℓ p ε x ↔
      x ∈ simplexSet m ∧
        ∀ y ∈ simplexSet m,
          ∑ i, y i * (ε * ℓ (x i / p i)) ≤ ∑ i, x i * (ε * ℓ (x i / p i)) := by
  unfold IsReplicatorNashEquilibrium; rfl

/-- A distribution $\mathbf{x} \in \mathbb{S}^{m-1}$ is a *strict Nash equilibrium* of the
replicator equation if
$\langle \mathbf{y}, \varepsilon \mathbf{\Phi}_m(\mathbf{x}/\mathbf{p})\rangle <
\langle \mathbf{x}, \varepsilon \mathbf{\Phi}_m(\mathbf{x}/\mathbf{p})\rangle$ for every
$\mathbf{y} \in \mathbb{S}^{m-1}$ with $\mathbf{y} \neq \mathbf{x}$. -/
def IsStrictReplicatorNashEquilibrium {m : ℕ} (ℓ : ℝ → ℝ) (p : Fin m → ℝ) (ε : ℝ)
    (x : Fin m → ℝ) : Prop :=
  x ∈ simplexSet m ∧
    ∀ y ∈ simplexSet m, y ≠ x →
      ∑ i, y i * (ε * ℓ (x i / p i)) < ∑ i, x i * (ε * ℓ (x i / p i))

/-- Unfolding lemma for `IsStrictReplicatorNashEquilibrium`. -/
theorem isStrictReplicatorNashEquilibrium_iff {m : ℕ} {ℓ : ℝ → ℝ} {p : Fin m → ℝ} {ε : ℝ}
    {x : Fin m → ℝ} :
    IsStrictReplicatorNashEquilibrium ℓ p ε x ↔
      x ∈ simplexSet m ∧
        ∀ y ∈ simplexSet m, y ≠ x →
          ∑ i, y i * (ε * ℓ (x i / p i)) < ∑ i, x i * (ε * ℓ (x i / p i)) := by
  unfold IsStrictReplicatorNashEquilibrium; rfl

/-- A continuous function $\varphi : S \to \mathbb{R}$ is a *Lyapunov function* for a discrete
dynamical system $T$ on $S$ if $\{\varphi(T^{(n)}(x))\}_{n \ge 0}$ is bounded and monotone
(nondecreasing or nonincreasing) for every $x \in S$. -/
def IsLyapunovFnOn {α : Type*} [TopologicalSpace α] (T : α → α) (S : Set α)
    (φ : α → ℝ) : Prop :=
  ContinuousOn φ S ∧
    ∀ x ∈ S,
      BddBelow (Set.range fun n ↦ φ (T^[n] x)) ∧
      BddAbove (Set.range fun n ↦ φ (T^[n] x)) ∧
      (Monotone (fun n ↦ φ (T^[n] x)) ∨ Antitone (fun n ↦ φ (T^[n] x)))

/-- Unfolding lemma for `IsLyapunovFnOn`. -/
theorem isLyapunovFnOn_iff {α : Type*} [TopologicalSpace α] {T : α → α} {S : Set α}
    {φ : α → ℝ} :
    IsLyapunovFnOn T S φ ↔
      ContinuousOn φ S ∧
        ∀ x ∈ S,
          BddBelow (Set.range fun n ↦ φ (T^[n] x)) ∧
          BddAbove (Set.range fun n ↦ φ (T^[n] x)) ∧
          (Monotone (fun n ↦ φ (T^[n] x)) ∨ Antitone (fun n ↦ φ (T^[n] x))) := by
  unfold IsLyapunovFnOn; rfl

/-- A continuous function $\varphi : S \to \mathbb{R}$ is a *decreasing Lyapunov function* for
$T$ on $S$ if $\{\varphi(T^{(n)}(x))\}_{n \ge 0}$ is bounded below and nonincreasing for every
$x \in S$. -/
def IsDecreasingLyapunovFnOn {α : Type*} [TopologicalSpace α] (T : α → α) (S : Set α)
    (φ : α → ℝ) : Prop :=
  ContinuousOn φ S ∧
    ∀ x ∈ S,
      BddBelow (Set.range fun n ↦ φ (T^[n] x)) ∧
      Antitone (fun n ↦ φ (T^[n] x))

/-- Unfolding lemma for `IsDecreasingLyapunovFnOn`. -/
theorem isDecreasingLyapunovFnOn_iff {α : Type*} [TopologicalSpace α] {T : α → α} {S : Set α}
    {φ : α → ℝ} :
    IsDecreasingLyapunovFnOn T S φ ↔
      ContinuousOn φ S ∧
        ∀ x ∈ S,
          BddBelow (Set.range fun n ↦ φ (T^[n] x)) ∧
          Antitone (fun n ↦ φ (T^[n] x)) := by
  unfold IsDecreasingLyapunovFnOn; rfl

/-- Every decreasing Lyapunov function on `S` is a Lyapunov function on `S`. -/
theorem IsDecreasingLyapunovFnOn.isLyapunovFnOn {α : Type*} [TopologicalSpace α]
    {T : α → α} {S : Set α} {φ : α → ℝ} (h : IsDecreasingLyapunovFnOn T S φ) :
    IsLyapunovFnOn T S φ := by
  refine ⟨h.1, fun x hx ↦ ?_⟩
  obtain ⟨hbdd, hant⟩ := h.2 x hx
  exact ⟨hbdd, ⟨φ x, by rintro _ ⟨n, rfl⟩; exact hant (Nat.zero_le n)⟩, Or.inr hant⟩

/-- The Lyapunov ratio-gap function $\mathcal{M}_{\mathbf{p}:k}(\mathbf{x}) :=
\max_{i \in \mathbf{I}_m} \frac{x_i}{p_i} - \frac{x_k}{p_k}$. -/
noncomputable def lyapunovRatioDiff {m : ℕ} [NeZero m] (p : Fin m → ℝ) (k : Fin m)
    (x : Fin m → ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i / p i) - x k / p k

/-- Evaluation of `lyapunovRatioDiff`. -/
theorem lyapunovRatioDiff_apply {m : ℕ} [NeZero m] (p : Fin m → ℝ) (k : Fin m) (x : Fin m → ℝ) :
    lyapunovRatioDiff p k x =
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i / p i) - x k / p k := by
  unfold lyapunovRatioDiff; rfl

/-- Nonnegativity of `lyapunovRatioDiff`. -/
theorem lyapunovRatioDiff_nonneg {m : ℕ} [NeZero m] (p : Fin m → ℝ) (k : Fin m) (x : Fin m → ℝ) :
    0 ≤ lyapunovRatioDiff p k x := by
  rw [lyapunovRatioDiff_apply]
  exact sub_nonneg.mpr (Finset.le_sup' (fun i ↦ x i / p i) (Finset.mem_univ k))

private lemma continuous_finset_sup'_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hstep : (fun x ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun i ↦ f i x)) =
        fun x ↦ f a x ⊔ s.sup' hs (fun i ↦ f i x) := by
      ext x
      exact Finset.sup'_cons hs (fun i ↦ f i x)
    rw [hstep]
    exact (hf a (Finset.mem_cons_self a s)).sup
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Continuity of `lyapunovRatioDiff p k` on `Fin m → ℝ`. -/
theorem continuous_lyapunovRatioDiff {m : ℕ} [NeZero m] (p : Fin m → ℝ) (k : Fin m) :
    Continuous (lyapunovRatioDiff p k) := by
  unfold lyapunovRatioDiff
  refine Continuous.sub ?_ (by fun_prop)
  exact continuous_finset_sup'_real Finset.univ Finset.univ_nonempty _ fun i _ ↦ by fun_prop

/-- The face Lyapunov ratio-gap function $\mathcal{M}_{\mathbf{p}_\alpha:k}(\mathbf{x}) :=
\max_{i \in \alpha} \frac{x_i}{p_i} - \frac{x_k}{p_k}$ for nonempty
$\alpha \subseteq \mathbf{I}_m$. -/
noncomputable def faceLyapunovRatioDiff {m : ℕ} (p : Fin m → ℝ) (α : Finset (Fin m))
    (hα : α.Nonempty) (k : Fin m) (x : Fin m → ℝ) : ℝ :=
  (α.sup' hα fun i ↦ x i / p i) - x k / p k

/-- Evaluation of `faceLyapunovRatioDiff`. -/
theorem faceLyapunovRatioDiff_apply {m : ℕ} (p : Fin m → ℝ) (α : Finset (Fin m)) (hα : α.Nonempty)
    (k : Fin m) (x : Fin m → ℝ) :
    faceLyapunovRatioDiff p α hα k x = (α.sup' hα fun i ↦ x i / p i) - x k / p k := by
  unfold faceLyapunovRatioDiff; rfl

/-- Nonnegativity of `faceLyapunovRatioDiff` when `k ∈ α`. -/
theorem faceLyapunovRatioDiff_nonneg {m : ℕ} (p : Fin m → ℝ) {α : Finset (Fin m)}
    (hα : α.Nonempty) {k : Fin m} (hk : k ∈ α) (x : Fin m → ℝ) :
    0 ≤ faceLyapunovRatioDiff p α hα k x := by
  rw [faceLyapunovRatioDiff_apply]
  exact sub_nonneg.mpr (Finset.le_sup' (fun i ↦ x i / p i) hk)

/-- Continuity of `faceLyapunovRatioDiff p α hα k` on `Fin m → ℝ`. -/
theorem continuous_faceLyapunovRatioDiff {m : ℕ} (p : Fin m → ℝ) (α : Finset (Fin m))
    (hα : α.Nonempty) (k : Fin m) :
    Continuous (faceLyapunovRatioDiff p α hα k) := by
  unfold faceLyapunovRatioDiff
  refine Continuous.sub ?_ (by fun_prop)
  exact continuous_finset_sup'_real α hα _ fun i _ ↦ by fun_prop

/-- A fixed point $\mathbf{y} \in \mathbb{S}^{m-1}$ is *stable* for $T$ on $\mathbb{S}^{m-1}$
if every neighborhood $U$ of $\mathbf{y}$ contains a neighborhood $V$ of $\mathbf{y}$ whose
simplex points have entire forward orbits in $U$. -/
def IsStableFixedPoint {m : ℕ} (T : (Fin m → ℝ) → (Fin m → ℝ)) (y : Fin m → ℝ) : Prop :=
  y ∈ simplexSet m ∧ T y = y ∧
    ∀ U ∈ nhds y, ∃ V ∈ nhds y,
      ∀ x ∈ V ∩ simplexSet m, ∀ n : ℕ, T^[n] x ∈ U ∩ simplexSet m

/-- Unfolding lemma for `IsStableFixedPoint`. -/
theorem isStableFixedPoint_iff {m : ℕ} {T : (Fin m → ℝ) → (Fin m → ℝ)} {y : Fin m → ℝ} :
    IsStableFixedPoint T y ↔
      y ∈ simplexSet m ∧ T y = y ∧
        ∀ U ∈ nhds y, ∃ V ∈ nhds y,
          ∀ x ∈ V ∩ simplexSet m, ∀ n : ℕ, T^[n] x ∈ U ∩ simplexSet m := by
  unfold IsStableFixedPoint; rfl

/-- A fixed point $\mathbf{y} \in \mathbb{S}^{m-1}$ is *attracting* for $T$ on $\mathbb{S}^{m-1}$
if there exists a neighborhood $V$ of $\mathbf{y}$ such that every orbit starting in
$V \cap \mathbb{S}^{m-1}$ converges to $\mathbf{y}$. -/
def IsAttractingFixedPoint {m : ℕ} (T : (Fin m → ℝ) → (Fin m → ℝ)) (y : Fin m → ℝ) : Prop :=
  y ∈ simplexSet m ∧ T y = y ∧
    ∃ V ∈ nhds y, ∀ x ∈ V ∩ simplexSet m, Tendsto (fun n ↦ T^[n] x) atTop (nhds y)

/-- Unfolding lemma for `IsAttractingFixedPoint`. -/
theorem isAttractingFixedPoint_iff {m : ℕ} {T : (Fin m → ℝ) → (Fin m → ℝ)} {y : Fin m → ℝ} :
    IsAttractingFixedPoint T y ↔
      y ∈ simplexSet m ∧ T y = y ∧
        ∃ V ∈ nhds y, ∀ x ∈ V ∩ simplexSet m, Tendsto (fun n ↦ T^[n] x) atTop (nhds y) := by
  unfold IsAttractingFixedPoint; rfl

/-- A fixed point $\mathbf{y} \in \mathbb{S}^{m-1}$ is *asymptotically stable* if it is both
stable and attracting. -/
def IsAsymptoticallyStableFixedPoint {m : ℕ} (T : (Fin m → ℝ) → (Fin m → ℝ))
    (y : Fin m → ℝ) : Prop :=
  IsStableFixedPoint T y ∧ IsAttractingFixedPoint T y

/-- Unfolding lemma for `IsAsymptoticallyStableFixedPoint`. -/
theorem isAsymptoticallyStableFixedPoint_iff {m : ℕ} {T : (Fin m → ℝ) → (Fin m → ℝ)}
    {y : Fin m → ℝ} :
    IsAsymptoticallyStableFixedPoint T y ↔
      IsStableFixedPoint T y ∧ IsAttractingFixedPoint T y := by
  unfold IsAsymptoticallyStableFixedPoint; rfl

/-- The $\ell^1$-distance $\|\mathbf{x} - \mathbf{y}\|_1 := \sum_{k=1}^m |x_k - y_k|$. -/
def l1Dist {m : ℕ} (x y : Fin m → ℝ) : ℝ :=
  ∑ k, |x k - y k|

/-- Unfolding lemma for `l1Dist`. -/
theorem l1Dist_def {m : ℕ} (x y : Fin m → ℝ) :
    l1Dist x y = ∑ k, |x k - y k| := by
  unfold l1Dist; rfl

end Papers.arxiv_2406_06726
