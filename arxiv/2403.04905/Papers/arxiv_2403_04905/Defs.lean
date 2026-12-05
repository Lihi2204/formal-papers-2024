module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Mark de Berg, Leonidas
   Theocharous, "A Clique-Based Separator for Intersection Graphs of Geodesic Disks in
   $\mathbb{R}^2$", arXiv:2403.04905, https://arxiv.org/abs/2403.04905. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# Core Definitions for Geodesic Disks, Clique-Based Separators, and Well-Behaved Metrics

Defines the core mathematical objects of Aronov, de Berg, and Theocharous (arXiv:2403.04905):
shortest-path metrics on closed path-connected subsets $F \subseteq \mathbb{R}^2$, geodesic disks
and their intersection graphs $\mathcal{G}^\times(\mathcal{D})$, point and collection ply, balanced
separators and balanced clique-based separators (with the equivalent two-part balanced partition),
well-behaved shortest-path metrics, good topological drawings and proper path sets, and region
intersection graphs.

## Main definitions

- `Plane`, `planeToComplex`: ambient Euclidean plane $\mathbb{R}^2$ and its canonical isometry to
  $\mathbb{C}$.
- `ShortestPathMetric`, `ShortestPathMetric.IsShortestPath`: continuous metric $d$ on a closed
  path-connected $F \subseteq \mathbb{R}^2$ and injective geodesic segments along which $d$ is
  additive.
- `GeodesicDisk`, `diskIntersectionGraph`: geodesic disks $D_i = \{q \in F : d(q, p_i) \le r_i\}$
  and their intersection graph $\mathcal{G}^\times(\mathcal{D})$.
- `disksAt`, `pointPly`, `diskPly`: ply of a point and maximum ply of a disk collection.
- `IsBalancedSeparator`, `IsBalancedCliqueSeparator`, `IsBalancedTwoSplit`: `2/3`-balanced vertex
  and clique-based separators and their equivalent two-part balanced split.
- `WellBehavedShortestPathSystem`, `IsWellBehavedMetric`: finite plane-graph decomposition
  $\mathcal{G}^+ = (P^+, E^+)$ with ball and exterior separation radii $\delta_1, \delta_2 > 0$.
- `IsGoodDrawing`, `EdgePairCrosses`, `pairCrossingCount`, `IsProperPathSet`: topological drawings
  and proper path sets in $\mathbb{C} \simeq \mathbb{R}^2$.
- `IsRegionIntersectionGraph`: representation of a graph as intersections of connected subgraphs
  in a host graph $G_0$.

## References

- B. Aronov, M. de Berg, L. Theocharous, *A Clique-Based Separator for Intersection Graphs of
  Geodesic Disks in $\mathbb{R}^2$*, SoCG 2024, arXiv:2403.04905.
-/

public section

namespace Papers.arxiv_2403_04905

open SimpleGraph Set Filter
open scoped unitInterval BigOperators

/-- Ambient Euclidean plane $\mathbb{R}^2$. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Canonical `ℝ`-linear isometry equivalence between `Plane` (`EuclideanSpace ℝ (Fin 2)`) and
`ℂ`, sending `(x, y)` to `x + y * I`. -/
noncomputable def planeToComplex : Plane ≃ₗᵢ[ℝ] ℂ :=
  { toFun := fun p ↦ ⟨p 0, p 1⟩
    invFun := fun z ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.re, z.im]
    map_add' := fun p q ↦ Complex.ext rfl rfl
    map_smul' := fun r p ↦ Complex.ext (by simp) (by simp)
    left_inv := fun p ↦ by
      ext i
      fin_cases i <;> rfl
    right_inv := fun z ↦ Complex.ext rfl rfl
    norm_map' := fun p ↦ by
      rw [Complex.norm_def, EuclideanSpace.norm_eq]
      congr 1
      simp [Complex.normSq_apply, Fin.sum_univ_two, sq] }

/-- Explicit real part of `planeToComplex`. -/
@[simp]
theorem planeToComplex_re (p : Plane) : (planeToComplex p).re = p 0 := by
  simp [planeToComplex]

/-- Explicit imaginary part of `planeToComplex`. -/
@[simp]
theorem planeToComplex_im (p : Plane) : (planeToComplex p).im = p 1 := by
  simp [planeToComplex]

/-! ### 1. Shortest-Path Metrics and Geodesic Disks -/

/-- A continuous metric `dist` on a closed, path-connected subset `F ⊆ ℝ²`. -/
@[ext]
structure ShortestPathMetric (F : Set Plane) where
  /-- The domain `F` is closed in `ℝ²`. -/
  isClosed : IsClosed F
  /-- The domain `F` is path-connected in `ℝ²`. -/
  isPathConnected : IsPathConnected F
  /-- The distance function `d : F × F → ℝ`. -/
  dist : F → F → ℝ
  /-- Distance from a point to itself is zero. -/
  dist_self : ∀ x : F, dist x x = 0
  /-- Symmetry of distance. -/
  dist_comm : ∀ x y : F, dist x y = dist y x
  /-- Triangle inequality. -/
  dist_triangle : ∀ x y z : F, dist x z ≤ dist x y + dist y z
  /-- Distinct points have nonzero distance. -/
  eq_of_dist_eq_zero : ∀ {x y : F}, dist x y = 0 → x = y
  /-- Continuity of `dist` with respect to the subspace topology on `F ⊆ ℝ²`. -/
  continuous_dist : Continuous (fun p : F × F ↦ dist p.1 p.2)

namespace ShortestPathMetric

variable {F : Set Plane} (M : ShortestPathMetric F)

/-- Distances in a `ShortestPathMetric` are nonnegative. -/
theorem dist_nonneg (x y : F) : 0 ≤ M.dist x y := by
  have h := M.dist_triangle x y x
  rw [M.dist_self, M.dist_comm y x] at h
  linarith

/-- Positive distance between distinct points. -/
theorem dist_pos_of_ne {x y : F} (hne : x ≠ y) : 0 < M.dist x y :=
  lt_of_le_of_ne (M.dist_nonneg x y) fun h0 ↦ hne (M.eq_of_dist_eq_zero h0.symm)

/-- A continuous path `γ` in `F` is a **shortest path** (geodesic segment) in `M` if it is
injective whenever its endpoints differ and `M.dist` is additive along `γ`. -/
@[expose] def IsShortestPath {x y : F} (γ : _root_.Path x y) : Prop :=
  (x ≠ y → Function.Injective γ) ∧
    ∀ s t u : I, s ≤ t → t ≤ u →
      M.dist (γ s) (γ t) + M.dist (γ t) (γ u) = M.dist (γ s) (γ u)

/-- Additivity of `M.dist` between endpoints and any point on a shortest path. -/
theorem IsShortestPath.dist_add_dist_eq {x y : F} {γ : _root_.Path x y}
    (hγ : M.IsShortestPath γ) (t : I) :
    M.dist x (γ t) + M.dist (γ t) y = M.dist x y := by
  have h := hγ.2 0 t 1 t.2.1 t.2.2
  simpa only [γ.source, γ.target] using h

/-- Reversal of a shortest path is a shortest path. -/
theorem IsShortestPath.symm {x y : F} {γ : _root_.Path x y}
    (hγ : M.IsShortestPath γ) : M.IsShortestPath γ.symm := by
  refine ⟨fun hne s t hst ↦ ?_, fun s t u hst htu ↦ ?_⟩
  · have h := hγ.1 hne.symm hst
    exact unitInterval.symm_involutive.injective h
  · have h1 : unitInterval.symm u ≤ unitInterval.symm t := by
      change (1 - (u : ℝ)) ≤ 1 - (t : ℝ)
      have htu' : (t : ℝ) ≤ u := htu
      linarith
    have h2 : unitInterval.symm t ≤ unitInterval.symm s := by
      change (1 - (t : ℝ)) ≤ 1 - (s : ℝ)
      have hst' : (s : ℝ) ≤ t := hst
      linarith
    have h := hγ.2 (unitInterval.symm u) (unitInterval.symm t) (unitInterval.symm s) h1 h2
    simp only [_root_.Path.symm_apply, Function.comp_apply]
    rw [M.dist_comm (γ (unitInterval.symm s)) (γ (unitInterval.symm t)),
      M.dist_comm (γ (unitInterval.symm t)) (γ (unitInterval.symm u)),
      M.dist_comm (γ (unitInterval.symm s)) (γ (unitInterval.symm u))]
    linarith

/-- Every constant path is a shortest path. -/
theorem isShortestPath_refl (x : F) : M.IsShortestPath (_root_.Path.refl x) :=
  ⟨fun hne ↦ (hne rfl).elim, fun _ _ _ _ _ ↦ by simp [M.dist_self]⟩

/-- Metric length of a walk in a graph whose vertices lie in `F`. -/
def walkMetricLength {V : Finset F} {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ w => M.dist u.1 v.1 + walkMetricLength w

/-- Metric length of the empty walk is zero. -/
@[simp]
theorem walkMetricLength_nil {V : Finset F} {G : SimpleGraph V} (u : V) :
    M.walkMetricLength (SimpleGraph.Walk.nil : G.Walk u u) = 0 := by
  simp [walkMetricLength]

/-- Metric length splits across `cons`. -/
@[simp]
theorem walkMetricLength_cons {V : Finset F} {G : SimpleGraph V} {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) :
    M.walkMetricLength (SimpleGraph.Walk.cons h p) = M.dist u.1 v.1 + M.walkMetricLength p := by
  simp [walkMetricLength]

/-- Metric length is additive under walk concatenation. -/
theorem walkMetricLength_append {V : Finset F} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    M.walkMetricLength (p.append q) = M.walkMetricLength p + M.walkMetricLength q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_assoc]

/-- Metric length is invariant under walk reversal. -/
theorem walkMetricLength_reverse {V : Finset F} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) :
    M.walkMetricLength p.reverse = M.walkMetricLength p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, M.walkMetricLength_append, ih]
    simp [M.dist_comm, add_comm]

/-- Metric length of any walk is nonnegative. -/
theorem walkMetricLength_nonneg {V : Finset F} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : 0 ≤ M.walkMetricLength p := by
  induction p with
  | nil => exact le_rfl
  | cons h p ih => exact add_nonneg (M.dist_nonneg _ _) ih

/-- Triangle inequality for walks: `M.dist u v ≤ M.walkMetricLength p`. -/
theorem dist_le_walkMetricLength {V : Finset F} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : M.dist u.1 v.1 ≤ M.walkMetricLength p := by
  induction p with
  | nil => simp [M.dist_self]
  | @cons u v w h p ih =>
    rw [M.walkMetricLength_cons]
    have htri := M.dist_triangle u.1 v.1 w.1
    linarith

/-- Any subpath of a shortest walk in `G` is also a shortest walk. -/
theorem walkMetricLength_eq_of_append_eq {V : Finset F} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w)
    (h : M.walkMetricLength (p.append q) = M.dist u.1 w.1) :
    M.walkMetricLength p = M.dist u.1 v.1 ∧ M.walkMetricLength q = M.dist v.1 w.1 := by
  have hp := M.dist_le_walkMetricLength p
  have hq := M.dist_le_walkMetricLength q
  have htri := M.dist_triangle u.1 v.1 w.1
  rw [M.walkMetricLength_append] at h
  exact ⟨by linarith, by linarith⟩

end ShortestPathMetric

/-- A **geodesic disk** $D = \{q \in F : d(q, p) \le r\}$ with center $p \in F$ and radius
$r \ge 0$ in a shortest-path metric space `(F, M)`. -/
@[ext]
structure GeodesicDisk {F : Set Plane} (M : ShortestPathMetric F) where
  /-- Center point $p \in F$. -/
  center : F
  /-- Nonnegative radius $r \ge 0$. -/
  radius : ℝ
  /-- Nonnegativity of the radius. -/
  radius_nonneg : 0 ≤ radius

namespace GeodesicDisk

variable {F : Set Plane} {M : ShortestPathMetric F}

/-- The point set $\{q \in F : d(q, p) \le r\}$ covered by a geodesic disk. -/
def carrier (D : GeodesicDisk M) : Set F :=
  {q : F | M.dist q D.center ≤ D.radius}

/-- Membership in a geodesic disk. -/
@[simp]
theorem mem_carrier_iff {D : GeodesicDisk M} {q : F} :
    q ∈ D.carrier ↔ M.dist q D.center ≤ D.radius := Iff.rfl

/-- Every geodesic disk contains its own center. -/
theorem center_mem_carrier (D : GeodesicDisk M) : D.center ∈ D.carrier := by
  rw [mem_carrier_iff, M.dist_self]
  exact D.radius_nonneg

/-- If two geodesic disks intersect, the distance between their centers is at most the sum of their
radii. -/
theorem dist_centers_le_of_inter_nonempty {D₁ D₂ : GeodesicDisk M}
    (h : (D₁.carrier ∩ D₂.carrier).Nonempty) :
    M.dist D₁.center D₂.center ≤ D₁.radius + D₂.radius := by
  obtain ⟨q, hq₁, hq₂⟩ := h
  have h1 : M.dist D₁.center q ≤ D₁.radius := by rwa [M.dist_comm]
  exact (M.dist_triangle D₁.center q D₂.center).trans (add_le_add h1 hq₂)

/-- Intermediate-value split point: if two geodesic disks `D₁, D₂` intersect, then every shortest
path `γ` between their centers contains a point `γ t ∈ D₁ ∩ D₂`. -/
theorem exists_split_point_on_shortestPath {D₁ D₂ : GeodesicDisk M}
    (hinter : (D₁.carrier ∩ D₂.carrier).Nonempty)
    {γ : _root_.Path D₁.center D₂.center} (hγ : M.IsShortestPath γ) :
    ∃ t : I, γ t ∈ D₁.carrier ∧ γ t ∈ D₂.carrier := by
  have hdist := dist_centers_le_of_inter_nonempty hinter
  by_cases hle : M.dist D₁.center D₂.center ≤ D₁.radius
  · refine ⟨1, ?_, ?_⟩
    · rw [γ.target, mem_carrier_iff, M.dist_comm]; exact hle
    · rw [γ.target]; exact D₂.center_mem_carrier
  · push Not at hle
    let f : I → ℝ := fun t ↦ M.dist D₁.center (γ t)
    have hf_cont : Continuous f :=
      M.continuous_dist.comp (continuous_const.prodMk γ.continuous)
    have hf0 : f 0 = 0 := by simp [f, γ.source, M.dist_self]
    have hf1 : f 1 = M.dist D₁.center D₂.center := by simp [f, γ.target]
    have hr_mem : D₁.radius ∈ Icc (f 0) (f 1) := ⟨by rw [hf0]; exact D₁.radius_nonneg, by
      rw [hf1]; exact hle.le⟩
    have hconn : IsPreconnected (Set.univ : Set I) := isPreconnected_univ
    have hsub : Icc (f 0) (f 1) ⊆ f '' Set.univ :=
      hconn.intermediate_value (Set.mem_univ 0) (Set.mem_univ 1) hf_cont.continuousOn
    obtain ⟨t, -, ht⟩ := hsub hr_mem
    refine ⟨t, ?_, ?_⟩
    · rw [mem_carrier_iff, M.dist_comm]; exact ht.le
    · rw [mem_carrier_iff]
      have hadd := ShortestPathMetric.IsShortestPath.dist_add_dist_eq M hγ t
      have ht' : M.dist D₁.center (γ t) = D₁.radius := ht
      linarith

end GeodesicDisk

/-! ### 2. Intersection Graph, Ply, and Balanced Clique-Based Separators -/

/-- The **intersection graph** $\mathcal{G}^\times(\mathcal{D})$ of an indexed family of geodesic
disks: distinct disks are adjacent iff their carriers intersect. -/
def diskIntersectionGraph {F : Set Plane} {M : ShortestPathMetric F} {ι : Type*}
    (D : ι → GeodesicDisk M) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ((D i).carrier ∩ (D j).carrier).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Set.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Characterization of adjacency in `diskIntersectionGraph`. -/
theorem diskIntersectionGraph_adj {F : Set Plane} {M : ShortestPathMetric F} {ι : Type*}
    {D : ι → GeodesicDisk M} {i j : ι} :
    (diskIntersectionGraph D).Adj i j ↔ i ≠ j ∧ ((D i).carrier ∩ (D j).carrier).Nonempty := by
  rfl

/-- The subset of disks in `D` containing a point `p : F`. -/
noncomputable def disksAt {F : Set Plane} {M : ShortestPathMetric F} {ι : Type*} [Fintype ι]
    (D : ι → GeodesicDisk M) (p : F) : Finset ι :=
  @Finset.filter ι (fun i ↦ p ∈ (D i).carrier) (Classical.decPred _) Finset.univ

/-- Membership in `disksAt`. -/
@[simp]
theorem mem_disksAt_iff {F : Set Plane} {M : ShortestPathMetric F} {ι : Type*} [Fintype ι]
    {D : ι → GeodesicDisk M} {p : F} {i : ι} :
    i ∈ disksAt D p ↔ p ∈ (D i).carrier := by
  simp [disksAt]

/-- Every set `disksAt D p` forms a clique in `diskIntersectionGraph D`. -/
theorem isClique_disksAt {F : Set Plane} {M : ShortestPathMetric F} {ι : Type*} [Fintype ι]
    (D : ι → GeodesicDisk M) (p : F) :
    (diskIntersectionGraph D).IsClique (disksAt D p : Set ι) := by
  intro i hi j hj hij
  rw [Finset.mem_coe, mem_disksAt_iff] at hi hj
  exact ⟨hij, ⟨p, hi, hj⟩⟩

/-- The **ply** of a point `p : F` with respect to `D`: the number of disks containing `p`. -/
@[expose] noncomputable def pointPly {F : Set Plane} {M : ShortestPathMetric F} {ι : Type*}
    [Fintype ι] (D : ι → GeodesicDisk M) (p : F) : ℕ :=
  (disksAt D p).card

/-- Point ply equals the cardinality of the set of disks containing `p`. -/
theorem pointPly_eq_card_disksAt {F : Set Plane} {M : ShortestPathMetric F} {ι : Type*}
    [Fintype ι] (D : ι → GeodesicDisk M) (p : F) :
    pointPly D p = (disksAt D p).card := rfl

/-- Point ply is bounded by the total number of disks. -/
theorem pointPly_le_card {F : Set Plane} {M : ShortestPathMetric F} {ι : Type*} [Fintype ι]
    (D : ι → GeodesicDisk M) (p : F) :
    pointPly D p ≤ Fintype.card ι :=
  (Finset.card_le_univ _).trans_eq Finset.card_univ

/-- The **ply** of a finite disk collection `D`: the maximum of `pointPly D p` over all `p : F`. -/
noncomputable def diskPly {F : Set Plane} {M : ShortestPathMetric F} {ι : Type*} [Fintype ι]
    (D : ι → GeodesicDisk M) : ℕ :=
  sSup (Set.range (pointPly D))

/-- Point ply is at most `diskPly`. -/
theorem pointPly_le_diskPly {F : Set Plane} {M : ShortestPathMetric F} {ι : Type*} [Fintype ι]
    (D : ι → GeodesicDisk M) (p : F) :
    pointPly D p ≤ diskPly D :=
  le_csSup ⟨Fintype.card ι, by rintro _ ⟨q, rfl⟩; exact pointPly_le_card D q⟩ ⟨p, rfl⟩

/-- `diskPly D` is bounded by `k` whenever every point has ply `≤ k`. -/
theorem diskPly_le_iff {F : Set Plane} {M : ShortestPathMetric F} {ι : Type*} [Fintype ι]
    (D : ι → GeodesicDisk M) (k : ℕ) :
    diskPly D ≤ k ↔ ∀ p : F, pointPly D p ≤ k := by
  refine ⟨fun h p ↦ (pointPly_le_diskPly D p).trans h, fun h ↦ ?_⟩
  rcases Set.eq_empty_or_nonempty (Set.range (pointPly D)) with hempty | hne
  · simp [diskPly, hempty]
  · exact csSup_le hne (by rintro _ ⟨p, rfl⟩; exact h p)

/-- `diskPly D < t` (in `ℝ`) iff every point has `(pointPly D p : ℝ) < t` (when `0 < t`). -/
theorem diskPly_lt_iff_of_pos {F : Set Plane} {M : ShortestPathMetric F} {ι : Type*} [Fintype ι]
    (D : ι → GeodesicDisk M) {t : ℝ} (ht : 0 < t) :
    (diskPly D : ℝ) < t ↔ ∀ p : F, (pointPly D p : ℝ) < t := by
  refine ⟨fun h p ↦ lt_of_le_of_lt (Nat.cast_le.mpr (pointPly_le_diskPly D p)) h, fun h ↦ ?_⟩
  rcases Set.eq_empty_or_nonempty (Set.range (pointPly D)) with hempty | hne
  · simp [diskPly, hempty, ht]
  · have hbdd : BddAbove (Set.range (pointPly D)) :=
      ⟨Fintype.card ι, by rintro _ ⟨q, rfl⟩; exact pointPly_le_card D q⟩
    have hmem : diskPly D ∈ Set.range (pointPly D) := Nat.sSup_mem hne hbdd
    obtain ⟨p, hp⟩ := hmem
    rw [← hp]
    exact h p

/-- A vertex subset `S ⊆ V` is a **balanced separator** of a simple graph `G` if every connected
component of `G.induce Sᶜ` has at most `2 * |V| / 3` vertices. -/
@[expose] def IsBalancedSeparator {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ C : (G.induce Sᶜ).ConnectedComponent,
    ((Subtype.val '' C.supp).ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3

/-- The full vertex set `Set.univ` is always a balanced separator. -/
theorem isBalancedSeparator_univ {V : Type*} (G : SimpleGraph V) :
    IsBalancedSeparator G Set.univ := fun C ↦ by
  obtain ⟨⟨_, hv⟩, _⟩ := C.nonempty_supp
  exact (hv (Set.mem_univ _)).elim

/-- Monotonicity of balanced separators under supersets. -/
theorem IsBalancedSeparator.mono {V : Type*} [Finite V] {G : SimpleGraph V} {S T : Set V}
    (hS : IsBalancedSeparator G S) (hST : S ⊆ T) : IsBalancedSeparator G T := by
  intro C
  obtain ⟨⟨v₀, hv₀T⟩, hv₀C⟩ := C.nonempty_supp
  have hv₀S : v₀ ∉ S := fun h ↦ hv₀T (hST h)
  let C₀ := (G.induce Sᶜ).connectedComponentMk ⟨v₀, hv₀S⟩
  have hsub : Subtype.val '' C.supp ⊆ Subtype.val '' C₀.supp := by
    rintro v ⟨⟨w, hwT⟩, hwC, rfl⟩
    have hreach : (G.induce Tᶜ).Reachable ⟨v₀, hv₀T⟩ ⟨w, hwT⟩ :=
      ConnectedComponent.exact (hv₀C.trans hwC.symm)
    obtain ⟨p⟩ := hreach
    have hwS : w ∉ S := fun h ↦ hwT (hST h)
    refine ⟨⟨w, hwS⟩, ?_, rfl⟩
    change (G.induce Sᶜ).connectedComponentMk ⟨w, hwS⟩ = C₀
    let f : G.induce Tᶜ →g G.induce Sᶜ :=
      { toFun := fun x ↦ ⟨x.1, fun h ↦ x.2 (hST h)⟩
        map_rel' := fun h ↦ h }
    exact ConnectedComponent.eq.mpr ⟨(p.map f).reverse⟩
  exact (Nat.cast_le.mpr (Set.ncard_le_ncard hsub (Set.toFinite _))).trans (hS C₀)

/-- A **balanced clique-based separator** of a finite simple graph `G` is a finite collection `S`
of cliques in `G` whose vertex union `S.biUnion id` is a `2/3`-balanced separator of `G`. -/
@[expose] def IsBalancedCliqueSeparator {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset (Finset V)) : Prop :=
  (∀ C ∈ S, G.IsClique (C : Set V)) ∧
    IsBalancedSeparator G (S.biUnion id : Set V)

/-- A **two-part balanced partition** associated with a separator `S`: disjoint sets `A, B` covering
`V \ S` with no edges between `A` and `B`, each of size `≤ 2 * |V| / 3`. -/
@[expose] def IsBalancedTwoSplit {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S A B : Finset V) : Prop :=
  Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧ A ∪ B ∪ S = Finset.univ ∧
    (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∧
    (A.card : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 3 ∧
    (B.card : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 3

private lemma exists_balanced_partition_of_finset_weights {ι : Type*} [DecidableEq ι]
    (J₀ : Finset ι)
    (w : ι → ℕ) (n : ℕ) (hsum : ∑ i ∈ J₀, w i ≤ n) (hmax : ∀ i ∈ J₀, 3 * w i ≤ 2 * n) :
    ∃ L R : Finset ι, Disjoint L R ∧ L ∪ R = J₀ ∧
      3 * (∑ i ∈ L, w i) ≤ 2 * n ∧ 3 * (∑ i ∈ R, w i) ≤ 2 * n := by
  classical
  by_cases hbig : ∃ i ∈ J₀, n ≤ 3 * w i
  · obtain ⟨i₀, hi₀I, hi₀⟩ := hbig
    refine ⟨{i₀}, J₀.erase i₀, Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _),
      Finset.insert_erase hi₀I, ?_, ?_⟩
    · simpa using hmax i₀ hi₀I
    · have hadd : w i₀ + ∑ i ∈ J₀.erase i₀, w i = ∑ i ∈ J₀, w i :=
        Finset.add_sum_erase J₀ w hi₀I
      omega
  · push Not at hbig
    suffices h : ∀ (J : Finset ι), J ⊆ J₀ →
        ∃ L R : Finset ι, Disjoint L R ∧ L ∪ R = J ∧
          3 * (∑ i ∈ L, w i) ≤ 2 * n ∧ 3 * (∑ i ∈ R, w i) ≤ 2 * n by
      exact h J₀ Subset.rfl
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨∅, ∅, Finset.disjoint_empty_left _, rfl, by simp, by simp⟩
    | @insert a s ha ih =>
      intro hsub
      obtain ⟨L, R, hdisj, hunion, hL, hR⟩ := ih ((Finset.subset_insert a s).trans hsub)
      have haI : a ∈ J₀ := hsub (Finset.mem_insert_self a s)
      have ha_small : 3 * w a < n := hbig a haI
      have haL : a ∉ L := fun h ↦ ha (hunion ▸ Finset.mem_union_left R h)
      have haR : a ∉ R := fun h ↦ ha (hunion ▸ Finset.mem_union_right L h)
      have htot : ∑ i ∈ L, w i + ∑ i ∈ R, w i + w a ≤ n := by
        have h1 : ∑ i ∈ L, w i + ∑ i ∈ R, w i = ∑ i ∈ s, w i := by
          rw [← Finset.sum_union hdisj, hunion]
        have h2 : ∑ i ∈ insert a s, w i ≤ ∑ i ∈ J₀, w i :=
          Finset.sum_le_sum_of_subset hsub
        rw [Finset.sum_insert ha] at h2
        omega
      by_cases hcmp : ∑ i ∈ L, w i ≤ ∑ i ∈ R, w i
      · refine ⟨insert a L, R, Finset.disjoint_insert_left.mpr ⟨haR, hdisj⟩,
          by rw [Finset.insert_union, hunion], ?_, hR⟩
        rw [Finset.sum_insert haL]
        omega
      · refine ⟨L, insert a R, Finset.disjoint_insert_right.mpr ⟨haL, hdisj⟩,
          by rw [Finset.union_insert, hunion], hL, ?_⟩
        rw [Finset.sum_insert haR]
        omega

/-- Every balanced separator `S` of a finite graph `G` yields a two-part balanced split `(A, B)`
of `V \ S` with no edges between `A` and `B` and `|A|, |B| ≤ 2|V|/3`. -/
theorem exists_isBalancedTwoSplit_of_isBalancedSeparator {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : IsBalancedSeparator G (S : Set V)) :
    ∃ A B : Finset V, IsBalancedTwoSplit G S A B := by
  classical
  let H := G.induce ((S : Set V)ᶜ)
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let compSet : H.ConnectedComponent → Finset V :=
    fun C ↦ Finset.univ.filter fun v ↦ ∃ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = C
  have hcomp_card : ∀ C : H.ConnectedComponent,
      (compSet C).card = (Subtype.val '' C.supp).ncard := by
    intro C
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp only [Finset.mem_coe, compSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_image, ConnectedComponent.mem_supp_iff, Subtype.exists]
    constructor
    · rintro ⟨hv, hC⟩; exact ⟨v, hv, hC, rfl⟩
    · rintro ⟨_, hv, hC, rfl⟩; exact ⟨hv, hC⟩
  have hdisj_comp : Pairwise fun C₁ C₂ : H.ConnectedComponent ↦
      Disjoint (compSet C₁) (compSet C₂) := by
    intro C₁ C₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨_, h1⟩ := (Finset.mem_filter.mp hv₁).2
    obtain ⟨_, h2⟩ := (Finset.mem_filter.mp hv₂).2
    exact hne (h1.symm.trans h2)
  have hbiUnion_all : Finset.univ.biUnion compSet = Finset.univ \ S := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compSet, Finset.mem_filter,
      Finset.mem_sdiff]
    exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨H.connectedComponentMk ⟨v, hv⟩, hv, rfl⟩⟩
  have hsum : ∑ C : H.ConnectedComponent, (compSet C).card ≤ Fintype.card V := by
    rw [← Finset.card_biUnion (fun C₁ _ C₂ _ hne ↦ hdisj_comp hne), hbiUnion_all]
    exact (Finset.card_le_univ _).trans_eq Finset.card_univ
  have hmax : ∀ C ∈ (Finset.univ : Finset H.ConnectedComponent),
      3 * (compSet C).card ≤ 2 * Fintype.card V := by
    intro C _
    have hC := hS C
    rw [Nat.card_eq_fintype_card, ← hcomp_card C] at hC
    have h3 : (3 * (compSet C).card : ℝ) ≤ (2 * Fintype.card V : ℝ) := by linarith
    exact_mod_cast h3
  obtain ⟨L, R, hLR_disj, hLR_union, hL_le, hR_le⟩ :=
    exists_balanced_partition_of_finset_weights Finset.univ (fun C ↦ (compSet C).card)
      (Fintype.card V) hsum hmax
  let A : Finset V := L.biUnion compSet
  let B : Finset V := R.biUnion compSet
  have hA_card : A.card = ∑ C ∈ L, (compSet C).card :=
    Finset.card_biUnion fun C₁ _ C₂ _ hne ↦ hdisj_comp hne
  have hB_card : B.card = ∑ C ∈ R, (compSet C).card :=
    Finset.card_biUnion fun C₁ _ C₂ _ hne ↦ hdisj_comp hne
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hvA hvB
    obtain ⟨C₁, hC₁L, hv₁⟩ := Finset.mem_biUnion.mp hvA
    obtain ⟨C₂, hC₂R, hv₂⟩ := Finset.mem_biUnion.mp hvB
    have hne : C₁ ≠ C₂ := fun heq ↦ Finset.disjoint_left.mp hLR_disj hC₁L (heq ▸ hC₂R)
    exact Finset.disjoint_left.mp (hdisj_comp hne) hv₁ hv₂
  · rw [Finset.disjoint_left]
    intro v hvA hvS
    obtain ⟨_, _, hv⟩ := Finset.mem_biUnion.mp hvA
    exact (Finset.mem_filter.mp hv).2.1 hvS
  · rw [Finset.disjoint_left]
    intro v hvB hvS
    obtain ⟨_, _, hv⟩ := Finset.mem_biUnion.mp hvB
    exact (Finset.mem_filter.mp hv).2.1 hvS
  · dsimp only [A, B]
    rw [← Finset.union_biUnion, hLR_union, hbiUnion_all, Finset.sdiff_union_of_subset
      (Finset.subset_univ S)]
  · intro a ha b hb hadj
    obtain ⟨C₁, hC₁L, ha₁⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨C₂, hC₂R, hb₂⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨haS, hCa⟩ := (Finset.mem_filter.mp ha₁).2
    obtain ⟨hbS, hCb⟩ := (Finset.mem_filter.mp hb₂).2
    have hHadj : H.Adj ⟨a, haS⟩ ⟨b, hbS⟩ := hadj
    have hCeq : C₁ = C₂ := by
      rw [← hCa, ← hCb]
      exact ConnectedComponent.eq.mpr hHadj.reachable
    exact Finset.disjoint_left.mp hLR_disj hC₁L (hCeq ▸ hC₂R)
  · rw [hA_card]
    have h3 : (3 * (∑ C ∈ L, (compSet C).card) : ℝ) ≤ (2 * Fintype.card V : ℝ) := by
      exact_mod_cast hL_le
    linarith
  · rw [hB_card]
    have h3 : (3 * (∑ C ∈ R, (compSet C).card) : ℝ) ≤ (2 * Fintype.card V : ℝ) := by
      exact_mod_cast hR_le
    linarith

/-- Conversely, every two-part balanced split `(A, B)` witnesses `IsBalancedSeparator`. -/
theorem isBalancedSeparator_of_isBalancedTwoSplit {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A B : Finset V} (h : IsBalancedTwoSplit G S A B) :
    IsBalancedSeparator G (S : Set V) := by
  classical
  rcases h with ⟨hAB, hAS, hBS, hcov, hnoedge, hA, hB⟩
  intro C
  rw [Nat.card_eq_fintype_card]
  obtain ⟨⟨v₀, hv₀S⟩, hv₀C⟩ := C.nonempty_supp
  have hv₀_in : v₀ ∈ A ∪ B := by
    have hmem : v₀ ∈ A ∪ B ∪ S := hcov ▸ Finset.mem_univ v₀
    rcases Finset.mem_union.mp hmem with hABm | hSm
    · exact hABm
    · exact (hv₀S hSm).elim
  have hstay : ∀ (T₁ T₂ : Finset V), Disjoint T₁ T₂ → T₁ ∪ T₂ ∪ S = Finset.univ →
      (∀ a ∈ T₁, ∀ b ∈ T₂, ¬ G.Adj a b) →
      v₀ ∈ T₁ → Subtype.val '' C.supp ⊆ (T₁ : Set V) := by
    intro T₁ T₂ _ hcov' hno' hv₀T₁
    rintro v ⟨⟨w, hwS⟩, hwC, rfl⟩
    have hreach : (G.induce (S : Set V)ᶜ).Reachable ⟨v₀, hv₀S⟩ ⟨w, hwS⟩ :=
      ConnectedComponent.exact (hv₀C.trans hwC.symm)
    obtain ⟨p⟩ := hreach
    have hwalk : ∀ {x y : {z : V // z ∉ (S : Set V)}}
        (q : (G.induce (S : Set V)ᶜ).Walk x y), x.1 ∈ T₁ → y.1 ∈ T₁ := by
      intro x y q
      induction q with
      | nil => exact id
      | @cons x₁ x₂ x₃ hadj q ih =>
        intro hx₁
        have hx₂_in : x₂.1 ∈ T₁ ∪ T₂ := by
          have hm : x₂.1 ∈ T₁ ∪ T₂ ∪ S := hcov' ▸ Finset.mem_univ x₂.1
          exact (Finset.mem_union.mp hm).resolve_right x₂.2
        rcases Finset.mem_union.mp hx₂_in with hx₂ | hx₂
        · exact ih hx₂
        · exact (hno' x₁.1 hx₁ x₂.1 hx₂ hadj).elim
    exact hwalk p hv₀T₁
  rcases Finset.mem_union.mp hv₀_in with hv₀A | hv₀B
  · have hsub := hstay A B hAB hcov hnoedge hv₀A
    have hle : (Subtype.val '' C.supp).ncard ≤ A.card := by
      simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub (Set.toFinite _)
    exact (Nat.cast_le.mpr hle).trans hA
  · have hsub := hstay B A hAB.symm (by rwa [Finset.union_comm B A])
      (fun b hb a ha hadj ↦ hnoedge a ha b hb hadj.symm) hv₀B
    have hle : (Subtype.val '' C.supp).ncard ≤ B.card := by
      simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub (Set.toFinite _)
    exact (Nat.cast_le.mpr hle).trans hB

/-! ### 3. Well-Behaved Shortest-Path Metrics, Good Drawings, and Proper Path Sets -/

/-- A **well-behaved shortest-path system** for a finite point set `P ⊆ F` (Section 2.3 of
arXiv:2403.04905): a finite plane graph `G⁺ = (P⁺, E⁺)` with `P ⊆ P⁺` embedded in `F ⊆ ℝ²` via
shortest-path edge curves forming a topological planar drawing, together with shortest walks in
`G⁺` realizing `M.dist u v` for all `u, v ∈ P`, and ball/exterior separation radii `δ₁, δ₂ > 0`. -/
structure WellBehavedShortestPathSystem {F : Set Plane} (M : ShortestPathMetric F)
    (P : Finset F) where
  /-- Extended finite vertex set `P⁺ ⊇ P`. -/
  V : Finset F
  /-- `P` is contained in `P⁺`. -/
  subset_V : P ⊆ V
  /-- The underlying finite plane graph `G⁺ = (P⁺, E⁺)`. -/
  graph : SimpleGraph V
  /-- Each edge of `G⁺` is realized by a continuous shortest path in `F`. -/
  edgePath : ∀ ⦃u v : V⦄, graph.Adj u v → _root_.Path u.1 v.1
  /-- Every edge realization is a shortest path in `M`. -/
  edgePath_isShortest : ∀ ⦃u v : V⦄ (h : graph.Adj u v), M.IsShortestPath (edgePath h)
  /-- The planar projections of `V` and `edgePath` form a topological planar drawing of `G⁺`. -/
  isPlanarDrawing : graph.IsPlanarDrawing
    (fun v : V ↦ planeToComplex v.1.1)
    (fun _ _ h ↦ (edgePath h).map (planeToComplex.continuous.comp continuous_subtype_val))
  /-- For every pair of points in `P`, a walk in `G⁺` connecting them. -/
  shortestWalk : ∀ u v : P, graph.Walk ⟨u.1, subset_V u.2⟩ ⟨v.1, subset_V v.2⟩
  /-- Each `shortestWalk u v` achieves the exact metric distance `M.dist u v`. -/
  shortestWalk_length : ∀ u v : P, M.walkMetricLength (shortestWalk u v) = M.dist u.1 v.1
  /-- Radius `δ₁ > 0` of pairwise disjoint thick-vertex balls around `P⁺`. -/
  δ₁ : ℝ
  /-- Minimum separation `δ₂ > 0` between distinct edge curves outside the `δ₁`-balls. -/
  δ₂ : ℝ
  /-- Positivity of `δ₁`. -/
  δ₁_pos : 0 < δ₁
  /-- Positivity of `δ₂`. -/
  δ₂_pos : 0 < δ₂
  /-- The open balls `B(v, δ₁)` for `v ∈ P⁺` are pairwise disjoint in `ℝ²`. -/
  balls_disjoint : ∀ u v : V, u ≠ v →
    Disjoint (Metric.ball u.1.1 δ₁) (Metric.ball v.1.1 δ₁)
  /-- Each ball `B(w, δ₁)` avoids every edge not incident to `w`. -/
  ball_avoids_nonincident : ∀ ⦃u v : V⦄ (h : graph.Adj u v) (w : V), w ≠ u → w ≠ v →
    Disjoint (Set.range (fun t : I ↦ ((edgePath h) t).1)) (Metric.ball w.1.1 δ₁)
  /-- Outside all `B(w, δ₁)`, distinct edges are at Euclidean distance at least `δ₂`. -/
  exterior_sep : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : graph.Adj u₁ v₁) (h₂ : graph.Adj u₂ v₂),
    s(u₁, v₁) ≠ s(u₂, v₂) → ∀ t₁ t₂ : I,
      (∀ w : V, ((edgePath h₁) t₁).1 ∉ Metric.ball w.1.1 δ₁) →
      (∀ w : V, ((edgePath h₂) t₂).1 ∉ Metric.ball w.1.1 δ₁) →
      δ₂ ≤ dist ((edgePath h₁) t₁).1 ((edgePath h₂) t₂).1

/-- A shortest-path metric `M` on `F ⊆ ℝ²` is **well-behaved** if every finite subset `P ⊆ F`
admits a `WellBehavedShortestPathSystem M P`. -/
@[expose] def IsWellBehavedMetric {F : Set Plane} (M : ShortestPathMetric F) : Prop :=
  ∀ P : Finset F, Nonempty (WellBehavedShortestPathSystem M P)

/-- A **good topological drawing** of `G` in `ℂ`: injective vertex placement, injective
reversal-symmetric edge arcs, interiors avoiding vertices, and disjoint interiors for distinct
incident edges. -/
@[expose] def IsGoodDrawing {V : Type*} (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  Function.Injective ν ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), Function.Injective (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), Set.range (γ h.symm) = Set.range (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), ν w ∉ γ h '' Ioo (0 : I) 1) ∧
    ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
      s(u, v) ≠ s(u', v') → (∃ w : V, w ∈ s(u, v) ∧ w ∈ s(u', v')) →
        Disjoint (γ h '' Ioo (0 : I) 1) (γ h' '' Ioo (0 : I) 1)

/-- An unordered pair of distinct edges crosses in `(ν, γ)` when their open interiors intersect. -/
@[expose] def EdgePairCrosses {V : Type*} (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (p : Sym2 (Sym2 V)) : Prop :=
  ∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
    p = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
      ((γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)).Nonempty

/-- Number of crossing edge-pairs in a drawing `(ν, γ)`. -/
@[expose] noncomputable def pairCrossingCount {V : Type*} (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : ℕ :=
  {p : Sym2 (Sym2 V) | EdgePairCrosses G ν γ p}.ncard

/-- `pairCrossingCount` equals the cardinality of the set of crossing edge-pairs. -/
theorem pairCrossingCount_eq_ncard {V : Type*} (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    pairCrossingCount G ν γ = {p : Sym2 (Sym2 V) | EdgePairCrosses G ν γ p}.ncard := rfl

/-- A **proper path set** for a finite simple graph `G` in `ℂ ≃ ℝ²` (Section 2.1 of
arXiv:2403.04905): a good drawing in which any two distinct edges intersect in at most two interior
points (at most one in our extremal chord construction) and no three distinct edges share a common
interior crossing point. -/
@[expose] def IsProperPathSet {V : Type*} (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  IsGoodDrawing G ν γ ∧
    (∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) →
      ((γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1)).ncard ≤ 2) ∧
    (∀ ⦃u₁ v₁ u₂ v₂ u₃ v₃ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (h₃ : G.Adj u₃ v₃),
      s(u₁, v₁) ≠ s(u₂, v₂) → s(u₁, v₁) ≠ s(u₃, v₃) → s(u₂, v₂) ≠ s(u₃, v₃) →
      (γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1) ∩ (γ h₃ '' Ioo (0 : I) 1) = ∅)

/-! ### 4. Region Intersection Graphs -/

/-- A simple graph `G` on `V` is a **region intersection graph** over a finite host graph `G₀` on
`V₀` with regions `R : V → Finset V₀` if every region `R u` is nonempty and induces a connected
subgraph of `G₀`, and distinct vertices `u ≠ v` are adjacent in `G` iff `R u ∩ R v` is nonempty. -/
@[expose] def IsRegionIntersectionGraph {V V₀ : Type*} [DecidableEq V₀]
    (G : SimpleGraph V) (G₀ : SimpleGraph V₀) (R : V → Finset V₀) : Prop :=
  (∀ u : V, (R u).Nonempty) ∧
    (∀ u : V, (G₀.induce (R u : Set V₀)).Connected) ∧
    (∀ u v : V, G.Adj u v ↔ u ≠ v ∧ (R u ∩ R v).Nonempty)

/-- Region-intersection representations are inherited by induced subgraphs. -/
theorem IsRegionIntersectionGraph.induce {V V₀ : Type*} [DecidableEq V₀]
    {G : SimpleGraph V} {G₀ : SimpleGraph V₀} {R : V → Finset V₀}
    (hR : IsRegionIntersectionGraph G G₀ R) (U : Set V) :
    IsRegionIntersectionGraph (G.induce U) G₀ (fun u : U ↦ R u.1) :=
  ⟨fun u ↦ hR.1 u.1, fun u ↦ hR.2.1 u.1, fun u v ↦ by
    change G.Adj u.1 v.1 ↔ u ≠ v ∧ (R u.1 ∩ R v.1).Nonempty
    rw [hR.2.2 u.1 v.1]
    simp [Subtype.ext_iff]⟩

/-- Region-intersection representations are preserved by graph isomorphisms. -/
theorem IsRegionIntersectionGraph.comap_equiv {V W V₀ : Type*} [DecidableEq V₀]
    {G : SimpleGraph V} {G₀ : SimpleGraph V₀} {R : V → Finset V₀}
    (hR : IsRegionIntersectionGraph G G₀ R) (e : W ≃ V) :
    IsRegionIntersectionGraph (G.comap e) G₀ (R ∘ e) :=
  ⟨fun w ↦ hR.1 (e w), fun w ↦ hR.2.1 (e w), fun w₁ w₂ ↦ by
    change G.Adj (e w₁) (e w₂) ↔ w₁ ≠ w₂ ∧ (R (e w₁) ∩ R (e w₂)).Nonempty
    rw [hR.2.2 (e w₁) (e w₂), e.injective.ne_iff]⟩

/-- The union of regions along a walk in a region intersection graph induces a connected subgraph
of the host graph `G₀`. -/
theorem IsRegionIntersectionGraph.connected_biUnion_support {V V₀ : Type*}
    [DecidableEq V] [DecidableEq V₀]
    {G : SimpleGraph V} {G₀ : SimpleGraph V₀} {R : V → Finset V₀}
    (hR : IsRegionIntersectionGraph G G₀ R) {u v : V} (p : G.Walk u v) :
    (G₀.induce ((p.support.toFinset.biUnion R : Finset V₀) : Set V₀)).Connected := by
  have hconn_union : ∀ (A B : Finset V₀),
      (G₀.induce (A : Set V₀)).Connected → (G₀.induce (B : Set V₀)).Connected →
      (A ∩ B).Nonempty → (G₀.induce ((A ∪ B : Finset V₀) : Set V₀)).Connected := by
    intro A B hA hB ⟨z, hz⟩
    have hzA : z ∈ A := (Finset.mem_inter.mp hz).1
    have hzB : z ∈ B := (Finset.mem_inter.mp hz).2
    let fA : G₀.induce (A : Set V₀) →g G₀.induce ((A ∪ B : Finset V₀) : Set V₀) :=
      { toFun := fun x ↦ ⟨x.1, Finset.mem_union_left B x.2⟩
        map_rel' := fun h ↦ h }
    let fB : G₀.induce (B : Set V₀) →g G₀.induce ((A ∪ B : Finset V₀) : Set V₀) :=
      { toFun := fun x ↦ ⟨x.1, Finset.mem_union_right A x.2⟩
        map_rel' := fun h ↦ h }
    have hliftA : ∀ a (ha : a ∈ A), (G₀.induce ((A ∪ B : Finset V₀) : Set V₀)).Reachable
        ⟨a, Finset.mem_union_left B ha⟩ ⟨z, Finset.mem_union_left B hzA⟩ := by
      intro a ha
      obtain ⟨w⟩ := hA.preconnected ⟨a, ha⟩ ⟨z, hzA⟩
      exact ⟨w.map fA⟩
    have hliftB : ∀ b (hb : b ∈ B), (G₀.induce ((A ∪ B : Finset V₀) : Set V₀)).Reachable
        ⟨b, Finset.mem_union_right A hb⟩ ⟨z, Finset.mem_union_right A hzB⟩ := by
      intro b hb
      obtain ⟨w⟩ := hB.preconnected ⟨b, hb⟩ ⟨z, hzB⟩
      exact ⟨w.map fB⟩
    have hpre : (G₀.induce ((A ∪ B : Finset V₀) : Set V₀)).Preconnected := by
      intro x y
      have hx : (G₀.induce ((A ∪ B : Finset V₀) : Set V₀)).Reachable x
          ⟨z, Finset.mem_union_left B hzA⟩ := by
        rcases Finset.mem_union.mp x.2 with hxA | hxB
        · exact hliftA x.1 hxA
        · exact hliftB x.1 hxB
      have hy : (G₀.induce ((A ∪ B : Finset V₀) : Set V₀)).Reachable y
          ⟨z, Finset.mem_union_left B hzA⟩ := by
        rcases Finset.mem_union.mp y.2 with hyA | hyB
        · exact hliftA y.1 hyA
        · exact hliftB y.1 hyB
      exact hx.trans hy.symm
    exact @SimpleGraph.Connected.mk _ _ hpre ⟨⟨z, Finset.mem_union_left B hzA⟩⟩
  induction p with
  | nil =>
    rename_i u
    have heq : (SimpleGraph.Walk.nil (G := G) (u := u)).support.toFinset.biUnion R = R u := by
      ext x; simp
    rw [heq]
    exact hR.2.1 u
  | @cons u v w hadj p ih =>
    have heq : (SimpleGraph.Walk.cons hadj p).support.toFinset.biUnion R =
        R u ∪ p.support.toFinset.biUnion R := by
      ext x; simp
    rw [heq]
    obtain ⟨z, hz⟩ := ((hR.2.2 u v).mp hadj).2
    have hzv : z ∈ p.support.toFinset.biUnion R :=
      Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr p.start_mem_support,
        (Finset.mem_inter.mp hz).2⟩
    exact hconn_union (R u) (p.support.toFinset.biUnion R) (hR.2.1 u) ih
      ⟨z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, hzv⟩⟩

end Papers.arxiv_2403_04905

end
