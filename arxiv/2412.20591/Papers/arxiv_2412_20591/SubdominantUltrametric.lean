module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, "Local ultrametric
   approximation of graph distance based Laplacian diffusion", arXiv:2412.20591,
   https://arxiv.org/abs/2412.20591. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedGraph.Metric
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Subdominant Ultrametrics, Minimum Spanning Trees, and Laplacian Spectral Intervals

This module formalizes the subdominant ultrametric construction on finite metric spaces and
positively weighted connected simple graphs, the minimum spanning tree (MST) bottleneck and shared
MST theorems, the dominant augmentation factor, and the Courant–Fischer spectral error intervals
for distance-power graph Laplacians under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_20591.IsFiniteMetricOn`, `Papers.arxiv_2412_20591.IsUltrametricOn`:
  metric and ultrametric predicates on `X → X → ℝ`, bridged to `MetricSpace`, `IsUltrametricDist`,
  and `SimpleGraph.weightedDist` (`isFiniteMetricOn_weightedDist`).
- `Papers.arxiv_2412_20591.walkMaxEdge`, `Papers.arxiv_2412_20591.subdominantUltrametric`,
  `Papers.arxiv_2412_20591.SubdominantSpace`,
  `Papers.arxiv_2412_20591.graphSubdominantUltrametric`: minimax walk edge weights, the
  subdominant ultrametric `δ` with its greatest-subdominant universal property
  (`le_subdominantUltrametric_of_ultrametric`) and ultrametric space wrapper, and coincidence of
  the graph minimax distance with `subdominantUltrametric` of `G.weightedDist w`
  (`graphSubdominantUltrametric_eq_subdominantUltrametric_weightedDist`).
- `Papers.arxiv_2412_20591.IsSpanningTree`, `Papers.arxiv_2412_20591.graphTotalWeight`,
  `Papers.arxiv_2412_20591.IsMinSpanningTree`: minimum spanning trees
  (`exists_isMinSpanningTree`), the MST bottleneck theorem (`mst_isPath_walkMaxEdge_eq`), edgewise
  agreement `w x y = d_G(x, y) = δ(x, y)` (`weight_eq_subdominantUltrametric_of_mst_adj`,
  `weightedDist_eq_subdominantUltrametric_of_mst_adj`), and the shared MST theorem
  (`isMinSpanningTree_subdominantUltrametric_of_isMinSpanningTree`,
  `exists_shared_mst_weightedDist`).
- `Papers.arxiv_2412_20591.dominantAugmentationFactor`: dominant augmentation factor `τ`, lower
  bound `1 ≤ τ`, upper domination `d ≤ τ • δ`, and ultrametricity equivalence `τ = 1`.
- `Papers.arxiv_2412_20591.kernelLaplacian`, `Papers.arxiv_2412_20591.distPowerLaplacian`,
  `Papers.arxiv_2412_20591.ultrametricPowerLaplacian`,
  `Papers.arxiv_2412_20591.rescaledUltrametricLaplacian`,
  `Papers.arxiv_2412_20591.ascEigenvalues`: symmetric kernel Laplacians, Dirichlet quadratic form,
  Courant–Fischer PSD monotonicity, and spectral error intervals
  (`distPowerLaplacian_ascEigenvalues_mem_Icc`, `graphDistLaplacian_ascEigenvalues_mem_Icc`), plus a
  3-vertex weighted triangle benchmark (`triangleDistLaplacian_ascEigenvalues_strict`).

## Source correspondence

Corresponds to `locUltraGraphs.tex`:
- Introduction (lines 200–212): decomposition `d = δ + ε`, shared minimum spanning tree `T` of `A_d`
  and `A_δ`, and edgewise equality `d(x, y) = δ(x, y)` along `T`.
- Subsection 2.2 (lines 795–826) and Subsection 3.1 (lines 848–850): Courant–Fischer eigenvalue
  monotonicity under positive-semidefinite perturbations, distance-power Laplacians `L₀`, `L`, `L'`,
  dominant augmentation factor `τ`, and the eigenvalue enclosure `\label{interval}`.

## Formalization Notes

In Subsection 2.2 (line 809), `(L' f)(v)` is printed with an extraneous outer summation
`\sum_{w \in V} \tau^{-\alpha} (L f)(v)` whose summand is independent of `w`; the spectral
enclosure `\label{interval}` (`[\tau^{-\alpha} \lambda(1), \lambda(1)]` on line 823) uses the
unsummed scalar multiple `L' = \tau^{-\alpha} L` (`rescaledUltrametricLaplacian`).
-/

@[expose] public section

namespace Papers.arxiv_2412_20591

open scoped Matrix

/-! ### Metrics, ultrametrics, and minimax walk edge weights -/

section MetricsAndWalkMaxEdge

variable {X V : Type*}

/-- A distance kernel `d : X → X → ℝ` is a metric on `X` if it vanishes on the diagonal, is
strictly positive off the diagonal, is symmetric, and satisfies the triangle inequality. -/
def IsFiniteMetricOn (d : X → X → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ ⦃x y⦄, x ≠ y → 0 < d x y) ∧
    (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z)

lemma isFiniteMetricOn_def (d : X → X → ℝ) :
    IsFiniteMetricOn d = ((∀ x, d x x = 0) ∧ (∀ ⦃x y⦄, x ≠ y → 0 < d x y) ∧
      (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z)) := rfl

lemma isFiniteMetricOn_iff (d : X → X → ℝ) :
    IsFiniteMetricOn d ↔ (∀ x, d x x = 0) ∧ (∀ ⦃x y⦄, x ≠ y → 0 < d x y) ∧
      (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z) := Iff.rfl

lemma IsFiniteMetricOn.self {d : X → X → ℝ} (hd : IsFiniteMetricOn d) (x : X) : d x x = 0 := hd.1 x
lemma IsFiniteMetricOn.pos_of_ne {d : X → X → ℝ} (hd : IsFiniteMetricOn d) {x y : X}
    (hxy : x ≠ y) : 0 < d x y := hd.2.1 hxy
lemma IsFiniteMetricOn.symm {d : X → X → ℝ} (hd : IsFiniteMetricOn d) (x y : X) :
    d x y = d y x := hd.2.2.1 x y
lemma IsFiniteMetricOn.triangle {d : X → X → ℝ} (hd : IsFiniteMetricOn d) (x y z : X) :
    d x z ≤ d x y + d y z := hd.2.2.2 x y z
lemma IsFiniteMetricOn.nonneg {d : X → X → ℝ} (hd : IsFiniteMetricOn d) (x y : X) : 0 ≤ d x y := by
  by_cases hxy : x = y; · exact hxy ▸ (hd.self x).ge
  · exact (hd.pos_of_ne hxy).le
lemma IsFiniteMetricOn.eq_zero_iff {d : X → X → ℝ} (hd : IsFiniteMetricOn d) {x y : X} :
    d x y = 0 ↔ x = y :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (hd.pos_of_ne hne).ne' h0, fun h ↦ h ▸ hd.self x⟩

/-- A distance kernel `δ : X → X → ℝ` is an ultrametric on `X` if it is a metric satisfying the
strong triangle inequality `δ x z ≤ max (δ x y) (δ y z)`. -/
def IsUltrametricOn (δ : X → X → ℝ) : Prop :=
  IsFiniteMetricOn δ ∧ ∀ x y z, δ x z ≤ max (δ x y) (δ y z)

lemma isUltrametricOn_def (δ : X → X → ℝ) :
    IsUltrametricOn δ = (IsFiniteMetricOn δ ∧ ∀ x y z, δ x z ≤ max (δ x y) (δ y z)) := rfl
lemma isUltrametricOn_iff (δ : X → X → ℝ) :
    IsUltrametricOn δ ↔ IsFiniteMetricOn δ ∧ ∀ x y z, δ x z ≤ max (δ x y) (δ y z) := Iff.rfl
lemma IsUltrametricOn.isFiniteMetricOn {δ : X → X → ℝ} (hδ : IsUltrametricOn δ) :
    IsFiniteMetricOn δ := hδ.1
lemma IsUltrametricOn.triangle_max {δ : X → X → ℝ} (hδ : IsUltrametricOn δ) (x y z : X) :
    δ x z ≤ max (δ x y) (δ y z) := hδ.2 x y z

/-- Criterion building `IsUltrametricOn δ` from diagonal vanishing, positivity, symmetry, and the
ultrametric inequality. -/
theorem isUltrametricOn_of_triangle_max {δ : X → X → ℝ}
    (hself : ∀ x, δ x x = 0) (hpos : ∀ ⦃x y⦄, x ≠ y → 0 < δ x y)
    (hsymm : ∀ x y, δ x y = δ y x) (hmax : ∀ x y z, δ x z ≤ max (δ x y) (δ y z)) :
    IsUltrametricOn δ := by
  have hnn : ∀ a b, 0 ≤ δ a b := fun a b ↦ by
    by_cases h : a = b; · exact h ▸ (hself a).ge
    · exact (hpos h).le
  exact ⟨⟨hself, hpos, hsymm, fun x y z ↦ (hmax x y z).trans
    (max_le (le_add_of_nonneg_right (hnn y z)) (le_add_of_nonneg_left (hnn x y)))⟩, hmax⟩

/-- The canonical distance function of any `MetricSpace` satisfies `IsFiniteMetricOn`. -/
theorem isFiniteMetricOn_dist [MetricSpace X] : IsFiniteMetricOn (dist : X → X → ℝ) :=
  ⟨dist_self, fun _ _ h ↦ dist_pos.mpr h, dist_comm, dist_triangle⟩

/-- On a `MetricSpace`, `IsUltrametricOn dist` is equivalent to `IsUltrametricDist X`. -/
theorem isUltrametricOn_dist_iff [MetricSpace X] :
    IsUltrametricOn (dist : X → X → ℝ) ↔ IsUltrametricDist X :=
  ⟨fun h ↦ ⟨h.triangle_max⟩, fun h ↦ ⟨isFiniteMetricOn_dist, h.dist_triangle_max⟩⟩

/-- On a finite connected simple graph with positive symmetric edge weights, `G.weightedDist w`
satisfies `IsFiniteMetricOn`. -/
theorem isFiniteMetricOn_weightedDist [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) : IsFiniteMetricOn (G.weightedDist w) := by
  let _ : G.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  exact ⟨SimpleGraph.weightedDist_self fun _ _ h ↦ hw.nonneg h,
    fun _ _ hne ↦ SimpleGraph.weightedDist_pos_of_ne hconn (fun _ _ h ↦ hw.pos h) hne,
    SimpleGraph.weightedDist_symm hw.symm,
    fun x y z ↦ SimpleGraph.weightedDist_triangle hconn (fun _ _ h ↦ hw.nonneg h) x y z⟩

/-- Any `IsFiniteMetricOn` kernel is a positive symmetric edge weight on `(⊤ : SimpleGraph X)`. -/
theorem isPosEdgeWeight_top_of_isFiniteMetricOn {d : X → X → ℝ} (hd : IsFiniteMetricOn d) :
    (⊤ : SimpleGraph X).IsPosEdgeWeight d :=
  ⟨fun x y hadj ↦ hd.pos_of_ne ((SimpleGraph.top_adj x y).mp hadj), hd.symm⟩

/-- Bottleneck edge weight along a walk `p : G.Walk u v`, equal to `0` on `.nil`. -/
def walkMaxEdge {G : SimpleGraph V} (w : V → V → ℝ) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => max (w u v) (walkMaxEdge w p)

@[simp, grind =] lemma walkMaxEdge_nil {G : SimpleGraph V} (w : V → V → ℝ) (u : V) :
    walkMaxEdge w (SimpleGraph.Walk.nil : G.Walk u u) = 0 := rfl
@[simp, grind =] lemma walkMaxEdge_cons {G : SimpleGraph V} (w : V → V → ℝ) {u v z : V}
    (h : G.Adj u v) (p : G.Walk v z) : walkMaxEdge w (.cons h p) = max (w u v) (walkMaxEdge w p) :=
  rfl

/-- `walkMaxEdge` is always nonnegative because the empty walk tail contributes `0`. -/
theorem walkMaxEdge_nonneg {G : SimpleGraph V} (w : V → V → ℝ) {u v : V} (p : G.Walk u v) :
    0 ≤ walkMaxEdge w p := by
  induction p with | nil => simp | cons _ _ ih => exact le_max_of_le_right ih

@[simp, grind =] lemma walkMaxEdge_append {G : SimpleGraph V} (w : V → V → ℝ) {u v z : V}
    (p : G.Walk u v) (q : G.Walk v z) :
    walkMaxEdge w (p.append q) = max (walkMaxEdge w p) (walkMaxEdge w q) := by
  induction p with
  | nil => exact (max_eq_right (walkMaxEdge_nonneg w q)).symm
  | cons _ _ ih =>
    rw [SimpleGraph.Walk.cons_append, walkMaxEdge_cons, ih, walkMaxEdge_cons, max_assoc]

@[simp] lemma walkMaxEdge_reverse {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ x y, w x y = w y x) {u v : V} (p : G.Walk u v) :
    walkMaxEdge w p.reverse = walkMaxEdge w p := by
  induction p with
  | nil => simp
  | cons _ p ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkMaxEdge_append, ih, walkMaxEdge_cons, walkMaxEdge_nil,
      walkMaxEdge_cons, hw]
    rcases le_total 0 (w _ _) with hw0 | hw0
    · rw [max_eq_left hw0, max_comm]
    · rw [max_eq_right hw0, max_eq_left (walkMaxEdge_nonneg w p),
        max_eq_right (hw0.trans (walkMaxEdge_nonneg w p))]

@[simp, grind =] lemma walkMaxEdge_mapLe {G H : SimpleGraph V} (hle : G ≤ H) (w : V → V → ℝ)
    {u v : V} (p : G.Walk u v) : walkMaxEdge w (p.mapLe hle) = walkMaxEdge w p := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih]

@[simp, grind =] lemma walkMaxEdge_copy {G : SimpleGraph V} (w : V → V → ℝ) {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    walkMaxEdge w (p.copy hu hv) = walkMaxEdge w p := by subst hu hv; rfl

/-- `walkMaxEdge` is bounded above by walk total weight under nonnegative edge weights. -/
theorem walkMaxEdge_le_weight {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {u v : V} (p : G.Walk u v) :
    walkMaxEdge w p ≤ p.weight w := by
  induction p with
  | nil => simp
  | cons h p ih =>
    exact max_le (le_add_of_nonneg_right (p.weight_nonneg hw))
      (ih.trans (le_add_of_nonneg_left (hw h)))

/-- Every dart of a walk has weight at most `walkMaxEdge w p`. -/
theorem le_walkMaxEdge_of_mem_darts {G : SimpleGraph V} (w : V → V → ℝ) {u v : V}
    {p : G.Walk u v} {d : G.Dart} (hd : d ∈ p.darts) : w d.fst d.snd ≤ walkMaxEdge w p := by
  induction p with
  | nil => simp at hd
  | cons _ _ ih =>
    exact (List.mem_cons.mp hd).elim (fun h ↦ h ▸ le_max_left _ _)
      fun h ↦ (ih h).trans (le_max_right _ _)

/-- Every non-nil walk under nonnegative edge weights attains its `walkMaxEdge` at some dart. -/
theorem exists_mem_darts_walkMaxEdge_eq {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {u v : V} {p : G.Walk u v} (hp : ¬ p.Nil) :
    ∃ d ∈ p.darts, w d.fst d.snd = walkMaxEdge w p := by
  induction p with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil hp
  | @cons a b c hadj q ih =>
    cases q with
    | nil => exact ⟨⟨(a, b), hadj⟩, List.mem_cons_self .., (max_eq_left (hw hadj)).symm⟩
    | cons hadj2 q' =>
      obtain ⟨d₀, hd₀, heq⟩ := ih SimpleGraph.Walk.not_nil_cons
      rcases le_total (w a b) (walkMaxEdge w (.cons hadj2 q')) with hle | hle
      · exact ⟨d₀, List.mem_cons_of_mem _ hd₀, by rw [walkMaxEdge_cons, max_eq_right hle, heq]⟩
      · exact ⟨⟨(a, b), hadj⟩, List.mem_cons_self .., by rw [walkMaxEdge_cons, max_eq_left hle]⟩

private lemma walkMaxEdge_dropUntil_le [DecidableEq V] {G : SimpleGraph V} (w : V → V → ℝ)
    {u v z : V} (p : G.Walk u v) (hz : z ∈ p.support) :
    walkMaxEdge w (p.dropUntil z hz) ≤ walkMaxEdge w p := by
  have hsplit := congrArg (walkMaxEdge w) (p.take_spec hz)
  rw [walkMaxEdge_append] at hsplit; exact (le_max_right _ _).trans_eq hsplit

/-- Removing cycles via `SimpleGraph.Walk.bypass` never increases `walkMaxEdge`. -/
theorem walkMaxEdge_bypass_le [DecidableEq V] {G : SimpleGraph V} (w : V → V → ℝ)
    {u v : V} (p : G.Walk u v) : walkMaxEdge w p.bypass ≤ walkMaxEdge w p := by
  induction p with
  | nil => simp [SimpleGraph.Walk.bypass]
  | cons _ p ih =>
    simp only [SimpleGraph.Walk.bypass]; split_ifs with hs
    · exact ((walkMaxEdge_dropUntil_le w p.bypass hs).trans ih).trans (le_max_right _ _)
    · exact max_le_max le_rfl ih

end MetricsAndWalkMaxEdge

/-! ### Subdominant ultrametric on finite metric spaces and weighted graphs -/

section SubdominantUltrametric

variable {X V : Type*}

private lemma exists_isPath_walkMaxEdge_eq_sInf [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (w : V → V → ℝ) (u v : V) :
    ∃ p : G.Walk u v, p.IsPath ∧
      walkMaxEdge w p = sInf {r : ℝ | ∃ q : G.Walk u v, walkMaxEdge w q = r} := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let p₀ : G.Walk u v := ((hconn u v).some).bypass
  have hlists_fin : {l : List V | l.Nodup}.Finite :=
    (Set.finite_univ : (Set.univ : Set {l : List V // l.Nodup}).Finite).image Subtype.val
      |>.subset fun l hl ↦ ⟨⟨l, hl⟩, Set.mem_univ _, rfl⟩
  have hP_fin : {p : G.Walk u v | p.IsPath}.Finite :=
    (hlists_fin.preimage SimpleGraph.Walk.support_injective.injOn).subset
      fun _ hp ↦ hp.support_nodup
  let W_fin : Finset ℝ := (hP_fin.image (walkMaxEdge w)).toFinset
  have hW_ne : W_fin.Nonempty := ⟨walkMaxEdge w p₀,
    (hP_fin.image _).mem_toFinset.mpr ⟨p₀, SimpleGraph.Walk.bypass_isPath _, rfl⟩⟩
  obtain ⟨p_min, hp_min, hp_min_eq⟩ :=
    (hP_fin.image (walkMaxEdge w)).mem_toFinset.mp (W_fin.min'_mem hW_ne)
  have hbdd : BddBelow {r : ℝ | ∃ q : G.Walk u v, walkMaxEdge w q = r} :=
    ⟨0, by rintro _ ⟨q, rfl⟩; exact walkMaxEdge_nonneg w q⟩
  refine ⟨p_min, hp_min, le_antisymm ?_ (csInf_le hbdd ⟨p_min, rfl⟩)⟩
  refine le_csInf ⟨walkMaxEdge w p₀, p₀, rfl⟩ fun _ ⟨q, hq⟩ ↦ hq ▸ ?_
  have hmem := (hP_fin.image (walkMaxEdge w)).mem_toFinset.mpr ⟨q.bypass, q.bypass_isPath, rfl⟩
  exact (hp_min_eq ▸ W_fin.min'_le _ hmem).trans (walkMaxEdge_bypass_le w q)

/-- The subdominant ultrametric `δ(x, y)` associated to a kernel `d : X → X → ℝ`, defined as the
minimax edge weight over all chains (walks in `⊤`) from `x` to `y`. -/
noncomputable def subdominantUltrametric (d : X → X → ℝ) (x y : X) : ℝ :=
  sInf {r : ℝ | ∃ p : (⊤ : SimpleGraph X).Walk x y, walkMaxEdge d p = r}

lemma subdominantUltrametric_def (d : X → X → ℝ) (x y : X) :
    subdominantUltrametric d x y =
      sInf {r : ℝ | ∃ p : (⊤ : SimpleGraph X).Walk x y, walkMaxEdge d p = r} := rfl

private lemma bddBelow_topWalkMaxEdge_set (d : X → X → ℝ) (x y : X) :
    BddBelow {r : ℝ | ∃ p : (⊤ : SimpleGraph X).Walk x y, walkMaxEdge d p = r} :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact walkMaxEdge_nonneg d p⟩

/-- `subdominantUltrametric d x y` is bounded above by `walkMaxEdge d p` for every chain `p`. -/
theorem subdominantUltrametric_le_walkMaxEdge (d : X → X → ℝ) {x y : X}
    (p : (⊤ : SimpleGraph X).Walk x y) : subdominantUltrametric d x y ≤ walkMaxEdge d p :=
  csInf_le (bddBelow_topWalkMaxEdge_set d x y) ⟨p, rfl⟩

/-- Attainment of `subdominantUltrametric d x y` by a simple path in `(⊤ : SimpleGraph X)`. -/
theorem exists_isPath_walkMaxEdge_eq_subdominantUltrametric [Finite X] (d : X → X → ℝ) (x y : X) :
    ∃ p : (⊤ : SimpleGraph X).Walk x y, p.IsPath ∧
      walkMaxEdge d p = subdominantUltrametric d x y :=
  have : Nonempty X := ⟨x⟩; exists_isPath_walkMaxEdge_eq_sInf SimpleGraph.connected_top d x y

/-- `subdominantUltrametric` is nonnegative. -/
theorem subdominantUltrametric_nonneg (d : X → X → ℝ) (x y : X) :
    0 ≤ subdominantUltrametric d x y :=
  Real.sInf_nonneg fun _ ⟨p, hp⟩ ↦ hp ▸ walkMaxEdge_nonneg d p

@[simp, grind =]
theorem subdominantUltrametric_self (d : X → X → ℝ) (x : X) : subdominantUltrametric d x x = 0 :=
  le_antisymm ((subdominantUltrametric_le_walkMaxEdge d .nil).trans_eq (walkMaxEdge_nil d x))
    (subdominantUltrametric_nonneg d x x)

/-- `subdominantUltrametric d` is symmetric whenever `d` is symmetric. -/
theorem subdominantUltrametric_symm {d : X → X → ℝ} (hd : ∀ x y, d x y = d y x) (x y : X) :
    subdominantUltrametric d x y = subdominantUltrametric d y x := by
  rw [subdominantUltrametric_def, subdominantUltrametric_def]; congr 1; ext r
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.reverse, hp ▸ walkMaxEdge_reverse hd p⟩,
    fun ⟨p, hp⟩ ↦ ⟨p.reverse, hp ▸ walkMaxEdge_reverse hd p⟩⟩

/-- Strong triangle inequality for `subdominantUltrametric` on a finite space. -/
theorem subdominantUltrametric_triangle_max [Finite X] (d : X → X → ℝ) (x y z : X) :
    subdominantUltrametric d x z ≤
      max (subdominantUltrametric d x y) (subdominantUltrametric d y z) := by
  obtain ⟨p, -, hp⟩ := exists_isPath_walkMaxEdge_eq_subdominantUltrametric d x y
  obtain ⟨q, -, hq⟩ := exists_isPath_walkMaxEdge_eq_subdominantUltrametric d y z
  exact (subdominantUltrametric_le_walkMaxEdge d (p.append q)).trans_eq
    (by rw [walkMaxEdge_append, hp, hq])

/-- `subdominantUltrametric d` is strictly positive off the diagonal on a finite metric space. -/
theorem subdominantUltrametric_pos_of_ne [Finite X] {d : X → X → ℝ} (hd : IsFiniteMetricOn d)
    {x y : X} (hxy : x ≠ y) : 0 < subdominantUltrametric d x y := by
  obtain ⟨p, -, hp⟩ := exists_isPath_walkMaxEdge_eq_subdominantUltrametric d x y
  rw [← hp]
  cases p with
  | nil => exact absurd rfl hxy
  | @cons _ z _ hadj _ =>
    exact (hd.pos_of_ne ((SimpleGraph.top_adj x z).mp hadj)).trans_le (le_max_left _ _)

/-- Pointwise subdominance: `subdominantUltrametric d x y ≤ d x y` for any metric `d`. -/
theorem subdominantUltrametric_le {d : X → X → ℝ} (hd : IsFiniteMetricOn d) (x y : X) :
    subdominantUltrametric d x y ≤ d x y := by
  by_cases hxy : x = y; · subst hxy; simp [hd.self]
  · exact (subdominantUltrametric_le_walkMaxEdge d
      (.cons ((SimpleGraph.top_adj x y).mpr hxy) .nil)).trans_eq (max_eq_left (hd.nonneg x y))

/-- `subdominantUltrametric d` is an ultrametric on `X` when `X` is finite and
`IsFiniteMetricOn d`. -/
theorem isUltrametricOn_subdominantUltrametric [Finite X] {d : X → X → ℝ}
    (hd : IsFiniteMetricOn d) : IsUltrametricOn (subdominantUltrametric d) :=
  isUltrametricOn_of_triangle_max (subdominantUltrametric_self d)
    (fun _ _ hne ↦ subdominantUltrametric_pos_of_ne hd hne)
    (subdominantUltrametric_symm hd.symm) (subdominantUltrametric_triangle_max d)

/-- **Greatest-Subdominant-Ultrametric Universal Property**: any function `δ : X → X → ℝ` vanishing
on the diagonal, satisfying the ultrametric inequality, and bounded above by `d` is bounded above
by `subdominantUltrametric d`. -/
theorem le_subdominantUltrametric_of_ultrametric {d δ : X → X → ℝ}
    (hδ_self : ∀ x, δ x x = 0) (hδ_max : ∀ x y z, δ x z ≤ max (δ x y) (δ y z))
    (hδ_le : ∀ x y, δ x y ≤ d x y) (x y : X) : δ x y ≤ subdominantUltrametric d x y := by
  have hwalk : ∀ {a b : X} (p : (⊤ : SimpleGraph X).Walk a b), δ a b ≤ walkMaxEdge d p := by
    intro a b p; induction p with
    | nil => simp [hδ_self]
    | cons _ _ ih => exact (hδ_max _ _ _).trans (max_le_max (hδ_le _ _) ih)
  let _ : Nonempty X := ⟨x⟩
  exact le_csInf (let ⟨p⟩ := SimpleGraph.connected_top x y; ⟨walkMaxEdge d p, p, rfl⟩)
    fun _ ⟨p, hp⟩ ↦ hp ▸ hwalk p

/-- A finite metric coincides with its subdominant ultrametric iff it is already an ultrametric. -/
theorem subdominantUltrametric_eq_self_iff_isUltrametricOn [Finite X] {d : X → X → ℝ}
    (hd : IsFiniteMetricOn d) : subdominantUltrametric d = d ↔ IsUltrametricOn d :=
  ⟨fun heq ↦ heq ▸ isUltrametricOn_subdominantUltrametric hd, fun hultra ↦ funext fun x ↦
    funext fun y ↦ le_antisymm (subdominantUltrametric_le hd x y)
      (le_subdominantUltrametric_of_ultrametric hd.self hultra.triangle_max (fun _ _ ↦ le_rfl) x y)⟩

/-- Type wrapper equipping a finite type `X` with `subdominantUltrametric d` as a genuine
`MetricSpace` and `IsUltrametricDist` instance. -/
@[ext] structure SubdominantSpace (X : Type*) (d : X → X → ℝ) where
  /-- The underlying point of `X`. -/
  val : X

/-- Canonical equivalence between `X` and `SubdominantSpace X d`. -/
def toSubdominantSpace (X : Type*) (d : X → X → ℝ) : X ≃ SubdominantSpace X d :=
  ⟨SubdominantSpace.mk, SubdominantSpace.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma toSubdominantSpace_def (X : Type*) (d : X → X → ℝ) (x : X) :
    toSubdominantSpace X d x = ⟨x⟩ := rfl
@[simp, grind =] lemma toSubdominantSpace_val (X : Type*) (d : X → X → ℝ) (x : X) :
    (toSubdominantSpace X d x).val = x := rfl
@[simp, grind =] lemma toSubdominantSpace_symm_apply (X : Type*) (d : X → X → ℝ)
    (x : SubdominantSpace X d) : (toSubdominantSpace X d).symm x = x.val := rfl

instance instFintypeSubdominantSpace [Fintype X] (d : X → X → ℝ) :
    Fintype (SubdominantSpace X d) := Fintype.ofEquiv X (toSubdominantSpace X d)

noncomputable instance instMetricSpaceSubdominantSpace [Finite X] (d : X → X → ℝ)
    [hd : Fact (IsFiniteMetricOn d)] : MetricSpace (SubdominantSpace X d) where
  dist x y := subdominantUltrametric d x.val y.val
  dist_self x := subdominantUltrametric_self d x.val
  dist_comm x y := subdominantUltrametric_symm hd.out.symm x.val y.val
  dist_triangle x y z :=
    (isUltrametricOn_subdominantUltrametric hd.out).isFiniteMetricOn.triangle x.val y.val z.val
  eq_of_dist_eq_zero h := SubdominantSpace.ext
    (((isUltrametricOn_subdominantUltrametric hd.out).isFiniteMetricOn.eq_zero_iff).mp h)

@[simp, grind =]
lemma dist_toSubdominantSpace [Finite X] (d : X → X → ℝ) [Fact (IsFiniteMetricOn d)] (x y : X) :
    dist (toSubdominantSpace X d x) (toSubdominantSpace X d y) = subdominantUltrametric d x y := rfl

instance instIsUltrametricDistSubdominantSpace [Finite X] (d : X → X → ℝ)
    [Fact (IsFiniteMetricOn d)] : IsUltrametricDist (SubdominantSpace X d) where
  dist_triangle_max x y z := subdominantUltrametric_triangle_max d x.val y.val z.val

/-- Intrinsic minimax walk distance on a graph `G` with edge weight `w`. -/
noncomputable def graphSubdominantUltrametric (G : SimpleGraph V) (w : V → V → ℝ) (u v : V) : ℝ :=
  sInf {r : ℝ | ∃ p : G.Walk u v, walkMaxEdge w p = r}

lemma graphSubdominantUltrametric_def (G : SimpleGraph V) (w : V → V → ℝ) (u v : V) :
    graphSubdominantUltrametric G w u v =
      sInf {r : ℝ | ∃ p : G.Walk u v, walkMaxEdge w p = r} := rfl

/-- Attainment of `graphSubdominantUltrametric G w u v` by a simple path in `G`. -/
theorem exists_isPath_walkMaxEdge_eq_graphSubdominantUltrametric [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (w : V → V → ℝ) (u v : V) :
    ∃ p : G.Walk u v, p.IsPath ∧ walkMaxEdge w p = graphSubdominantUltrametric G w u v :=
  exists_isPath_walkMaxEdge_eq_sInf hconn w u v

/-- On a finite connected positively weighted graph, the intrinsic minimax edge distance over
walks in `G` coincides identically with the subdominant ultrametric of `G.weightedDist w`. -/
theorem graphSubdominantUltrametric_eq_subdominantUltrametric_weightedDist [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (u v : V) :
    graphSubdominantUltrametric G w u v = subdominantUltrametric (G.weightedDist w) u v := by
  have hbdd : ∀ a b, BddBelow {r : ℝ | ∃ p : G.Walk a b, walkMaxEdge w p = r} :=
    fun _ _ ↦ ⟨0, by rintro _ ⟨p, rfl⟩; exact walkMaxEdge_nonneg w p⟩
  refine le_antisymm ?_ ?_
  · have hself : ∀ x, graphSubdominantUltrametric G w x x = 0 := fun x ↦
      le_antisymm ((csInf_le (hbdd x x) ⟨.nil, rfl⟩).trans_eq (walkMaxEdge_nil w x))
        (Real.sInf_nonneg fun _ ⟨p, hp⟩ ↦ hp ▸ walkMaxEdge_nonneg w p)
    have hmax : ∀ x y z, graphSubdominantUltrametric G w x z ≤
        max (graphSubdominantUltrametric G w x y) (graphSubdominantUltrametric G w y z) := by
      intro x y z
      obtain ⟨p, -, hp⟩ := exists_isPath_walkMaxEdge_eq_graphSubdominantUltrametric hconn w x y
      obtain ⟨q, -, hq⟩ := exists_isPath_walkMaxEdge_eq_graphSubdominantUltrametric hconn w y z
      exact (csInf_le (hbdd x z) ⟨p.append q, rfl⟩).trans_eq (by rw [walkMaxEdge_append, hp, hq])
    have hle_dist : ∀ x y, graphSubdominantUltrametric G w x y ≤ G.weightedDist w x y := fun x y ↦
      le_csInf (let ⟨p⟩ := hconn x y; ⟨p.weight w, p, rfl⟩) fun _ ⟨p, hp⟩ ↦ hp ▸
        (csInf_le (hbdd x y) ⟨p, rfl⟩).trans (walkMaxEdge_le_weight (fun _ _ h ↦ hw.nonneg h) p)
    exact le_subdominantUltrametric_of_ultrametric hself hmax hle_dist u v
  · obtain ⟨p, -, hp⟩ := exists_isPath_walkMaxEdge_eq_graphSubdominantUltrametric hconn w u v
    rw [← hp]
    have hmap_le : ∀ {a b : V} (q : G.Walk a b),
        walkMaxEdge (G.weightedDist w) (q.mapLe le_top) ≤ walkMaxEdge w q := by
      intro a b q; induction q with
      | nil => simp
      | cons hadj _ ih =>
        exact max_le_max (SimpleGraph.weightedDist_adj_le (fun _ _ h ↦ hw.nonneg h) hadj) ih
    exact (subdominantUltrametric_le_walkMaxEdge (G.weightedDist w) (p.mapLe le_top)).trans
      (hmap_le p)

/-- On `(⊤ : SimpleGraph X)` equipped with a metric `d`, `weightedDist` equals `d`. -/
@[simp]
theorem top_weightedDist_eq_of_isFiniteMetricOn {d : X → X → ℝ}
    (hd : IsFiniteMetricOn d) (x y : X) : (⊤ : SimpleGraph X).weightedDist d x y = d x y := by
  let _ : Nonempty X := ⟨x⟩
  have hnn : ∀ ⦃a b : X⦄, (⊤ : SimpleGraph X).Adj a b → 0 ≤ d a b := fun a b _ ↦ hd.nonneg a b
  have hwalk : ∀ {a b : X} (p : (⊤ : SimpleGraph X).Walk a b), d a b ≤ p.weight d := by
    intro a b p; induction p with
    | nil => simp [hd.self]
    | cons _ _ ih => exact (hd.triangle _ _ _).trans (add_le_add le_rfl ih)
  refine le_antisymm ?_ ?_
  · by_cases hxy : x = y; · subst hxy; rw [SimpleGraph.weightedDist_self hnn x, hd.self x]
    · exact SimpleGraph.weightedDist_adj_le hnn ((SimpleGraph.top_adj x y).mpr hxy)
  · exact le_csInf (let ⟨p⟩ := SimpleGraph.connected_top x y; ⟨p.weight d, p, rfl⟩)
      fun _ ⟨p, hp⟩ ↦ hp ▸ hwalk p

end SubdominantUltrametric

/-! ### Minimum spanning trees and the shared MST bottleneck theorem -/

section MinimumSpanningTrees

variable {V : Type*}

/-- `T` is a spanning tree of `G` if `T ≤ G` and `T` is a tree. -/
def IsSpanningTree (G T : SimpleGraph V) : Prop := T ≤ G ∧ T.IsTree
lemma isSpanningTree_def (G T : SimpleGraph V) : IsSpanningTree G T = (T ≤ G ∧ T.IsTree) := rfl
lemma isSpanningTree_iff (G T : SimpleGraph V) : IsSpanningTree G T ↔ T ≤ G ∧ T.IsTree := Iff.rfl

/-- Total edge weight of a finite simple graph `H` under weight function `w : V → V → ℝ`, defined
without leaking `[DecidableRel H.Adj]` into public signatures. -/
noncomputable def graphTotalWeight [Fintype V] (H : SimpleGraph V) (w : V → V → ℝ) : ℝ := by
  classical
  exact (∑ u : V, ∑ v : V, if H.Adj u v then w u v else 0) / 2

lemma graphTotalWeight_eq [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (w : V → V → ℝ) :
    graphTotalWeight H w = (∑ u : V, ∑ v : V, if H.Adj u v then w u v else 0) / 2 := by
  classical
  unfold graphTotalWeight; congr 2; ext u; congr 1; ext v; split_ifs <;> rfl

/-- `T` is a minimum spanning tree (MST) of `(G, w)` if it is a spanning tree of `G` minimizing
`graphTotalWeight` among all spanning trees of `G`. -/
def IsMinSpanningTree [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (T : SimpleGraph V) : Prop :=
  IsSpanningTree G T ∧ ∀ T' : SimpleGraph V, IsSpanningTree G T' →
    graphTotalWeight T w ≤ graphTotalWeight T' w

lemma isMinSpanningTree_def [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (T : SimpleGraph V) :
    IsMinSpanningTree G w T = (IsSpanningTree G T ∧ ∀ T' : SimpleGraph V, IsSpanningTree G T' →
      graphTotalWeight T w ≤ graphTotalWeight T' w) := rfl
lemma isMinSpanningTree_iff [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (T : SimpleGraph V) :
    IsMinSpanningTree G w T ↔ IsSpanningTree G T ∧ ∀ T' : SimpleGraph V, IsSpanningTree G T' →
      graphTotalWeight T w ≤ graphTotalWeight T' w := Iff.rfl

private lemma finite_simpleGraph [Finite V] : Finite (SimpleGraph V) :=
  Finite.of_injective (fun H : SimpleGraph V ↦ H.Adj) fun _ _ h ↦ SimpleGraph.ext h

/-- Every finite connected simple graph has a minimum spanning tree for any edge weight `w`. -/
theorem exists_isMinSpanningTree [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (w : V → V → ℝ) : ∃ T : SimpleGraph V, IsMinSpanningTree G w T := by
  classical
  let _ : Finite (SimpleGraph V) := finite_simpleGraph
  let _ : Fintype (SimpleGraph V) := Fintype.ofFinite (SimpleGraph V)
  obtain ⟨T₀, hT₀_le, hT₀_tree⟩ := hconn.exists_isTree_le
  let S : Finset (SimpleGraph V) := Finset.univ.filter (IsSpanningTree G)
  obtain ⟨T, hT_mem, hT_min⟩ := S.exists_min_image (fun H ↦ graphTotalWeight H w)
    ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₀_le, hT₀_tree⟩⟩
  exact ⟨T, (Finset.mem_filter.mp hT_mem).2,
    fun T' hT' ↦ hT_min T' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'⟩)⟩

private lemma graphTotalWeight_deleteEdges_singleton [Fintype V] {H : SimpleGraph V}
    {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) {x y : V} (hadj : H.Adj x y) :
    graphTotalWeight (H.deleteEdges {s(x, y)}) w = graphTotalWeight H w - w x y := by
  classical
  have hne : x ≠ y := hadj.ne
  rw [graphTotalWeight_eq, graphTotalWeight_eq]
  have hdiff : (∑ u : V, ∑ v : V, if H.Adj u v then w u v else 0) -
      (∑ u : V, ∑ v : V, if (H.deleteEdges {s(x, y)}).Adj u v then w u v else 0) = 2 * w x y := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ u v : V, (if H.Adj u v then w u v else 0) -
        (if (H.deleteEdges {s(x, y)}).Adj u v then w u v else 0) =
        if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then w u v else 0 := fun u v ↦ by
      simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      by_cases hp : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
      · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hadj, hadj.symm]
      · simp [hp]
    simp_rw [← Finset.sum_sub_distrib, hterm]
    have hrow : ∀ u : V, (∑ v : V, if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then w u v else 0) =
        (if u = x then w x y else 0) + (if u = y then w y x else 0) := fun u ↦ by
      by_cases hux : u = x; · subst hux; simp [hne]
      · by_cases huy : u = y; · subst huy; simp [hne.symm]
        · simp [hux, huy]
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hw y x]
    ring
  linarith

private lemma graphTotalWeight_sup_edge [Fintype V] {H : SimpleGraph V}
    {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) {a b : V} (hab : a ≠ b) (hnadj : ¬ H.Adj a b) :
    graphTotalWeight (H ⊔ SimpleGraph.edge a b) w = graphTotalWeight H w + w a b := by
  have hadj_sup : (H ⊔ SimpleGraph.edge a b).Adj a b :=
    Or.inr ((SimpleGraph.edge_adj a b a b).mpr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩)
  have hdel : (H ⊔ SimpleGraph.edge a b).deleteEdges {s(a, b)} = H := by
    ext u v
    simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
      Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨?_, fun hH ↦ ⟨Or.inl hH, ?_⟩⟩
    · rintro ⟨hH | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩, hne⟩
      · exact hH
      · exact absurd (Or.inl ⟨rfl, rfl⟩) hne
      · exact absurd (Or.inr ⟨rfl, rfl⟩) hne
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); · exact hnadj hH
      · exact hnadj hH.symm
  have h := graphTotalWeight_deleteEdges_singleton hw hadj_sup; rw [hdel] at h; linarith

private lemma isSpanningTree_exchange [Finite V] {G T : SimpleGraph V}
    (hT : IsSpanningTree G T) {x y a b : V} (hxy : T.Adj x y) (hab : G.Adj a b)
    (hnreach : ¬ (T.deleteEdges {s(x, y)}).Reachable a b) :
    IsSpanningTree G (T.deleteEdges {s(x, y)} ⊔ SimpleGraph.edge a b) := by
  let T' := T.deleteEdges {s(x, y)}
  have hT₂_le : T' ⊔ SimpleGraph.edge a b ≤ G := sup_le (SimpleGraph.deleteEdges_le _ |>.trans hT.1)
    ((SimpleGraph.edge_le_iff (G := G)).mpr (Or.inr hab))
  have hT₂_acyc : (T' ⊔ SimpleGraph.edge a b).IsAcyclic :=
    (hT.2.isAcyclic.anti (SimpleGraph.deleteEdges_le _)).sup_edge_of_not_reachable hnreach
  have hncard_T' : T'.edgeSet.ncard + 1 = T.edgeSet.ncard := by
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact Set.ncard_sdiff_singleton_add_one ((SimpleGraph.mem_edgeSet (G := T)).mpr hxy)
      (Set.toFinite _)
  have hnmem_T' : s(a, b) ∉ T'.edgeSet := fun h ↦
    hnreach ((SimpleGraph.mem_edgeSet (G := T')).mp h).reachable
  have hncard_T₂ : (T' ⊔ SimpleGraph.edge a b).edgeSet.ncard = T'.edgeSet.ncard + 1 := by
    rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge_of_ne hab.ne, Set.union_singleton,
      Set.ncard_insert_of_notMem hnmem_T' (Set.toFinite _)]
  exact ⟨hT₂_le, SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mpr
    ⟨hT₂_acyc, by linarith [hT.2.ncard_edgeSet_add_one]⟩⟩

/-- **MST Fundamental Cut Optimality**: if `T` is a minimum spanning tree of `(G, w)` under a
symmetric weight `w`, then every edge `{x, y}` of `T` has weight at most any edge `{a, b}` of `G`
joining distinct components of `T \ {x, y}`. -/
theorem mst_cut_le [Fintype V] {G T : SimpleGraph V} {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hMST : IsMinSpanningTree G w T)
    {x y a b : V} (hxy : T.Adj x y) (hab : G.Adj a b)
    (hnreach : ¬ (T.deleteEdges {s(x, y)}).Reachable a b) : w x y ≤ w a b := by
  have hle := hMST.2 _ (isSpanningTree_exchange hMST.1 hxy hab hnreach)
  rw [graphTotalWeight_sup_edge hw_symm hab.ne fun h ↦ hnreach h.reachable,
    graphTotalWeight_deleteEdges_singleton hw_symm hxy] at hle
  linarith

private lemma not_reachable_deleteEdges_of_mem_darts_isTree {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath) {d : T.Dart} (hd : d ∈ p.darts) :
    ¬ (T.deleteEdges {s(d.fst, d.snd)}).Reachable u v := by
  classical
  rw [SimpleGraph.reachable_deleteEdges_iff_exists_walk]
  rintro ⟨q, hq_not_mem⟩
  have hp_eq_q : q.bypass = p := (hT.existsUnique_path u v).unique q.bypass_isPath hp
  have hd_edge : s(d.fst, d.snd) ∈ p.edges := List.mem_map_of_mem (f := SimpleGraph.Dart.edge) hd
  exact hq_not_mem (q.edges_bypass_subset_edges (hp_eq_q.symm ▸ hd_edge))

/-- **MST Bottleneck Theorem**: on a finite connected positively weighted simple graph `G`, the
maximum edge weight along the unique simple path in any minimum spanning tree `T` between `u` and
`v` equals `subdominantUltrametric (G.weightedDist w) u v`. -/
theorem mst_isPath_walkMaxEdge_eq [Fintype V] {G T : SimpleGraph V}
    (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (hMST : IsMinSpanningTree G w T) {u v : V} {p : T.Walk u v} (hp : p.IsPath) :
    walkMaxEdge w (p.mapLe hMST.1.1) = subdominantUltrametric (G.weightedDist w) u v := by
  rw [walkMaxEdge_mapLe,
    ← graphSubdominantUltrametric_eq_subdominantUltrametric_weightedDist hconn hw]
  have hbdd : BddBelow {r : ℝ | ∃ q : G.Walk u v, walkMaxEdge w q = r} :=
    ⟨0, by rintro _ ⟨q, rfl⟩; exact walkMaxEdge_nonneg w q⟩
  refine le_antisymm ?_ (csInf_le hbdd ⟨p.mapLe hMST.1.1, walkMaxEdge_mapLe hMST.1.1 w p⟩)
  by_cases huv : u = v
  · subst huv; rw [(SimpleGraph.Walk.isPath_iff_nil.mp hp).eq_nil, walkMaxEdge_nil]
    exact Real.sInf_nonneg fun _ ⟨q, hq⟩ ↦ hq ▸ walkMaxEdge_nonneg w q
  · obtain ⟨d, hd_mem, hd_eq⟩ := exists_mem_darts_walkMaxEdge_eq
      (fun _ _ h ↦ hw.nonneg (hMST.1.1 h)) (fun hnil ↦ huv (hp.nil_iff_eq.mp hnil))
    rw [← hd_eq]
    have hnreach := not_reachable_deleteEdges_of_mem_darts_isTree hMST.1.2 hp hd_mem
    refine le_csInf (let ⟨q⟩ := hconn u v; ⟨walkMaxEdge w q, q, rfl⟩) fun _ ⟨q, hq⟩ ↦ hq ▸ ?_
    obtain ⟨d', hd'_mem, hd'_fst, hd'_snd⟩ :=
      q.exists_boundary_dart {z : V | (T.deleteEdges {s(d.fst, d.snd)}).Reachable u z}
        SimpleGraph.Reachable.rfl hnreach
    exact (mst_cut_le hw.symm hMST d.adj d'.adj fun hr ↦ hd'_snd (hd'_fst.trans hr)).trans
      (le_walkMaxEdge_of_mem_darts w hd'_mem)

/-- Every edge `{x, y}` of any minimum spanning tree `T` of `(G, w)` satisfies
`w x y = subdominantUltrametric (G.weightedDist w) x y`. -/
theorem weight_eq_subdominantUltrametric_of_mst_adj [Fintype V] {G T : SimpleGraph V}
    (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (hMST : IsMinSpanningTree G w T) {x y : V} (hadj : T.Adj x y) :
    w x y = subdominantUltrametric (G.weightedDist w) x y := by
  have hp : (SimpleGraph.Walk.cons hadj .nil).IsPath :=
    SimpleGraph.Walk.IsPath.cons .nil (by simpa using hadj.ne)
  have h := mst_isPath_walkMaxEdge_eq hconn hw hMST hp
  rwa [walkMaxEdge_mapLe, walkMaxEdge_cons, walkMaxEdge_nil,
    max_eq_left (hw.nonneg (hMST.1.1 hadj))] at h

/-- Every edge `{x, y}` of any minimum spanning tree `T` of `(G, w)` satisfies
`G.weightedDist w x y = subdominantUltrametric (G.weightedDist w) x y`. -/
theorem weightedDist_eq_subdominantUltrametric_of_mst_adj [Fintype V] {G T : SimpleGraph V}
    (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (hMST : IsMinSpanningTree G w T) {x y : V} (hadj : T.Adj x y) :
    G.weightedDist w x y = subdominantUltrametric (G.weightedDist w) x y :=
  le_antisymm
    ((SimpleGraph.weightedDist_adj_le (fun _ _ h ↦ hw.nonneg h) (hMST.1.1 hadj)).trans_eq
      (weight_eq_subdominantUltrametric_of_mst_adj hconn hw hMST hadj))
    (subdominantUltrametric_le (isFiniteMetricOn_weightedDist hconn hw) x y)

/-- Sufficient cut-optimality criterion for `IsMinSpanningTree`: a spanning tree `T` of `G` is a
minimum spanning tree whenever every edge of `T` has weight at most every edge of `G` crossing its
fundamental cut. -/
theorem isMinSpanningTree_of_cut_le [Fintype V] {G T : SimpleGraph V}
    (hconn : G.Connected) {w : V → V → ℝ} (hw_symm : ∀ x y, w x y = w y x)
    (hT : IsSpanningTree G T)
    (hcut : ∀ ⦃x y a b : V⦄, T.Adj x y → G.Adj a b →
      ¬ (T.deleteEdges {s(x, y)}).Reachable a b → w x y ≤ w a b) :
    IsMinSpanningTree G w T := by
  classical
  let _ : Finite (SimpleGraph V) := finite_simpleGraph
  let _ : Fintype (SimpleGraph V) := Fintype.ofFinite (SimpleGraph V)
  obtain ⟨M₀, hM₀⟩ := exists_isMinSpanningTree hconn w
  let MSet : Finset (SimpleGraph V) := Finset.univ.filter (IsMinSpanningTree G w)
  obtain ⟨T₁, hT₁_mem, hT₁_min⟩ := MSet.exists_min_image (fun H ↦ (T.edgeSet \ H.edgeSet).ncard)
    ⟨M₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM₀⟩⟩
  have hT₁_mst : IsMinSpanningTree G w T₁ := (Finset.mem_filter.mp hT₁_mem).2
  by_cases hsub : T.edgeSet ⊆ T₁.edgeSet
  · have hcard_eq : T.edgeSet.ncard = T₁.edgeSet.ncard := by
      linarith [hT.2.ncard_edgeSet_add_one, hT₁_mst.1.2.ncard_edgeSet_add_one]
    exact (SimpleGraph.edgeSet_inj.mp
      (Set.eq_of_subset_of_ncard_le hsub hcard_eq.ge (Set.toFinite _))) ▸ hT₁_mst
  · exfalso
    obtain ⟨e, heT, heT₁⟩ := Set.not_subset.mp hsub
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : T.Adj x y := (SimpleGraph.mem_edgeSet (G := T)).mp heT
      let T_del := T.deleteEdges {s(x, y)}
      have hbridge_T : ¬ T_del.Reachable x y := SimpleGraph.isBridge_iff.mp
        (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.2.isAcyclic hxy)
      obtain ⟨q, hq_path⟩ := hT₁_mst.1.2.connected.exists_isPath x y
      obtain ⟨d, hd_mem, hd_fst, hd_snd⟩ :=
        q.exists_boundary_dart {z : V | T_del.Reachable x z} SimpleGraph.Reachable.rfl hbridge_T
      have hnreach_T : ¬ T_del.Reachable d.fst d.snd := fun hr ↦ hd_snd (hd_fst.trans hr)
      have hnreach_T₁_xy : ¬ (T₁.deleteEdges {s(d.fst, d.snd)}).Reachable x y :=
        not_reachable_deleteEdges_of_mem_darts_isTree hT₁_mst.1.2 hq_path hd_mem
      have hT₂_span := isSpanningTree_exchange hT₁_mst.1 d.adj (hT.1 hxy) hnreach_T₁_xy
      have hnadj_xy : ¬ (T₁.deleteEdges {s(d.fst, d.snd)}).Adj x y :=
        fun h ↦ hnreach_T₁_xy h.reachable
      have hw_le : w d.fst d.snd ≤ w x y := by
        have hT₁_opt := hT₁_mst.2 _ hT₂_span
        rw [graphTotalWeight_sup_edge hw_symm hxy.ne hnadj_xy,
          graphTotalWeight_deleteEdges_singleton hw_symm d.adj] at hT₁_opt
        linarith
      have hw_eq : w x y = w d.fst d.snd :=
        le_antisymm (hcut hxy (hT₁_mst.1.1 d.adj) hnreach_T) hw_le
      let T₂ := T₁.deleteEdges {s(d.fst, d.snd)} ⊔ SimpleGraph.edge x y
      have hT₂_wt : graphTotalWeight T₂ w = graphTotalWeight T₁ w := by
        change graphTotalWeight (T₁.deleteEdges {s(d.fst, d.snd)} ⊔ SimpleGraph.edge x y) w = _
        rw [graphTotalWeight_sup_edge hw_symm hxy.ne hnadj_xy,
          graphTotalWeight_deleteEdges_singleton hw_symm d.adj, hw_eq]
        ring
      have hT₂_mst : IsMinSpanningTree G w T₂ :=
        ⟨hT₂_span, fun T' hT' ↦ hT₂_wt.le.trans (hT₁_mst.2 T' hT')⟩
      have hd_not_T : s(d.fst, d.snd) ∉ T.edgeSet := fun hdT ↦ by
        have hadjT : T.Adj d.fst d.snd := (SimpleGraph.mem_edgeSet (G := T)).mp hdT
        have hne_edge : s(d.fst, d.snd) ≠ s(x, y) := fun heq ↦
          heT₁ (heq ▸ (SimpleGraph.mem_edgeSet (G := T₁)).mpr d.adj)
        exact hnreach_T (SimpleGraph.deleteEdges_adj.mpr ⟨hadjT, hne_edge⟩).reachable
      have hssub : T.edgeSet \ T₂.edgeSet ⊂ T.edgeSet \ T₁.edgeSet := by
        refine ⟨fun e' ⟨he'T, he'T₂⟩ ↦ ⟨he'T, fun he'T₁ ↦ he'T₂ ?_⟩, fun hinc ↦ ?_⟩
        · change e' ∈ (T₁.deleteEdges {s(d.fst, d.snd)} ⊔ SimpleGraph.edge x y).edgeSet
          rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_deleteEdges]
          exact Or.inl ⟨he'T₁, fun heq ↦ hd_not_T (Set.mem_singleton_iff.mp heq ▸ he'T)⟩
        · have hxy_T₂ : s(x, y) ∈ T₂.edgeSet := by
            change s(x, y) ∈ (T₁.deleteEdges {s(d.fst, d.snd)} ⊔ SimpleGraph.edge x y).edgeSet
            rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge_of_ne hxy.ne]
            exact Or.inr (Set.mem_singleton _)
          exact (hinc ⟨heT, heT₁⟩).2 hxy_T₂
      have hlt := Set.ncard_lt_ncard hssub (Set.toFinite _)
      have hge := hT₁_min T₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₂_mst⟩)
      omega

/-- **Shared Minimum Spanning Tree Theorem**: every minimum spanning tree `T` of a finite metric
space `(V, d)` on `(⊤ : SimpleGraph V)` is also a minimum spanning tree for
`subdominantUltrametric d`, and satisfies `d x y = subdominantUltrametric d x y` on every edge. -/
theorem isMinSpanningTree_subdominantUltrametric_of_isMinSpanningTree [Fintype V]
    {d : V → V → ℝ} (hd : IsFiniteMetricOn d) {T : SimpleGraph V}
    (hMST : IsMinSpanningTree (⊤ : SimpleGraph V) d T) :
    IsMinSpanningTree (⊤ : SimpleGraph V) (subdominantUltrametric d) T ∧
      ∀ x y, T.Adj x y → d x y = subdominantUltrametric d x y := by
  let _ : Nonempty V := hMST.1.2.connected.nonempty
  have hconn_top : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  have hw_top : (⊤ : SimpleGraph V).IsPosEdgeWeight d := isPosEdgeWeight_top_of_isFiniteMetricOn hd
  have hwd_eq : (⊤ : SimpleGraph V).weightedDist d = d := by
    ext a b; exact top_weightedDist_eq_of_isFiniteMetricOn hd a b
  have hedge_eq : ∀ x y, T.Adj x y → d x y = subdominantUltrametric d x y := fun x y hxy ↦ by
    have h := weight_eq_subdominantUltrametric_of_mst_adj hconn_top hw_top hMST hxy
    rwa [hwd_eq] at h
  refine ⟨isMinSpanningTree_of_cut_le hconn_top (subdominantUltrametric_symm hd.symm) hMST.1 ?_,
    hedge_eq⟩
  intro x y a b hxy _ hnreach
  rw [← hedge_eq x y hxy]
  obtain ⟨q, -, hq⟩ := exists_isPath_walkMaxEdge_eq_subdominantUltrametric d a b
  rw [← hq]
  obtain ⟨d', hd'_mem, hd'_fst, hd'_snd⟩ :=
    q.exists_boundary_dart {z : V | (T.deleteEdges {s(x, y)}).Reachable a z}
      SimpleGraph.Reachable.rfl hnreach
  exact (mst_cut_le hd.symm hMST hxy d'.adj fun hr ↦ hd'_snd (hd'_fst.trans hr)).trans
    (le_walkMaxEdge_of_mem_darts d hd'_mem)

/-- Existence of a common minimum spanning tree `T` shared by `G.weightedDist w` and its
subdominant ultrametric on `(⊤ : SimpleGraph V)` on which both metrics agree edgewise. -/
theorem exists_shared_mst_weightedDist [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) :
    ∃ T : SimpleGraph V,
      IsMinSpanningTree (⊤ : SimpleGraph V) (G.weightedDist w) T ∧
      IsMinSpanningTree (⊤ : SimpleGraph V) (subdominantUltrametric (G.weightedDist w)) T ∧
      ∀ x y, T.Adj x y →
        G.weightedDist w x y = subdominantUltrametric (G.weightedDist w) x y := by
  let _ : Nonempty V := hconn.nonempty
  obtain ⟨T, hMST⟩ := exists_isMinSpanningTree SimpleGraph.connected_top (G.weightedDist w)
  obtain ⟨hMST_ultra, hedge⟩ := isMinSpanningTree_subdominantUltrametric_of_isMinSpanningTree
    (isFiniteMetricOn_weightedDist hconn hw) hMST
  exact ⟨T, hMST, hMST_ultra, hedge⟩

end MinimumSpanningTrees

/-! ### Dominant augmentation factor -/

section DominantAugmentationFactor

variable {X : Type*} [Fintype X]

/-- The dominant augmentation factor `τ(d)` of a finite metric kernel `d : X → X → ℝ`:
`max { d(x, y) / δ(x, y) | x ≠ y }` when `X` has at least two points, and `0` otherwise. -/
noncomputable def dominantAugmentationFactor (d : X → X → ℝ) : ℝ := by
  classical
  exact if h : ∃ x y : X, x ≠ y then
    (Finset.univ.filter fun p : X × X ↦ p.1 ≠ p.2).sup'
      (let ⟨x, y, hxy⟩ := h; ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩)
      (fun p ↦ d p.1 p.2 / subdominantUltrametric d p.1 p.2)
  else 0

/-- On a subsingleton (empty or one-point) space, `dominantAugmentationFactor d = 0`. -/
@[simp] theorem dominantAugmentationFactor_of_subsingleton [Subsingleton X] (d : X → X → ℝ) :
    dominantAugmentationFactor d = 0 := by
  classical
  unfold dominantAugmentationFactor; split_ifs with h
  · rcases h with ⟨x, y, hxy⟩; exact absurd (Subsingleton.elim x y) hxy
  · rfl

/-- Every off-diagonal ratio `d x y / subdominantUltrametric d x y` is bounded above by
`dominantAugmentationFactor d`. -/
theorem le_dominantAugmentationFactor_of_ne (d : X → X → ℝ) {x y : X} (hxy : x ≠ y) :
    d x y / subdominantUltrametric d x y ≤ dominantAugmentationFactor d := by
  classical
  unfold dominantAugmentationFactor; split_ifs with h
  · exact Finset.le_sup' (f := fun p : X × X ↦ d p.1 p.2 / subdominantUltrametric d p.1 p.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (x, y), hxy⟩)
  · exact absurd ⟨x, y, hxy⟩ h

/-- Upper bound criterion for `dominantAugmentationFactor d` on a nontrivial space. -/
theorem dominantAugmentationFactor_le [Nontrivial X] (d : X → X → ℝ) {c : ℝ}
    (hc : ∀ ⦃x y : X⦄, x ≠ y → d x y / subdominantUltrametric d x y ≤ c) :
    dominantAugmentationFactor d ≤ c := by
  classical
  unfold dominantAugmentationFactor; split_ifs with h
  · exact Finset.sup'_le _ _ fun p hp ↦ hc (Finset.mem_filter.mp hp).2
  · exact absurd (exists_pair_ne X) h

/-- On a nontrivial finite metric space, `1 ≤ dominantAugmentationFactor d`. -/
theorem one_le_dominantAugmentationFactor [Nontrivial X] {d : X → X → ℝ}
    (hd : IsFiniteMetricOn d) : 1 ≤ dominantAugmentationFactor d := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hpos : 0 < subdominantUltrametric d x y := subdominantUltrametric_pos_of_ne hd hxy
  exact ((div_self hpos.ne').symm.trans_le
    (div_le_div_of_nonneg_right (subdominantUltrametric_le hd x y) hpos.le)).trans
    (le_dominantAugmentationFactor_of_ne d hxy)

/-- Pointwise upper bound `d x y ≤ dominantAugmentationFactor d * subdominantUltrametric d x y`. -/
theorem dist_le_dominantAugmentationFactor_mul {d : X → X → ℝ} (hd : IsFiniteMetricOn d)
    (x y : X) : d x y ≤ dominantAugmentationFactor d * subdominantUltrametric d x y := by
  by_cases hxy : x = y; · subst hxy; simp [hd.self]
  · exact (div_le_iff₀ (subdominantUltrametric_pos_of_ne hd hxy)).mp
      (le_dominantAugmentationFactor_of_ne d hxy)

/-- On a nontrivial finite metric space, `dominantAugmentationFactor d = 1` iff `d` is an
ultrametric. -/
theorem dominantAugmentationFactor_eq_one_iff [Nontrivial X] {d : X → X → ℝ}
    (hd : IsFiniteMetricOn d) : dominantAugmentationFactor d = 1 ↔ IsUltrametricOn d := by
  refine ⟨fun h1 ↦ ?_, fun hultra ↦ ?_⟩
  · rw [← subdominantUltrametric_eq_self_iff_isUltrametricOn hd]; ext x y
    exact le_antisymm (subdominantUltrametric_le hd x y)
      (by simpa [h1] using dist_le_dominantAugmentationFactor_mul hd x y)
  · have heq := (subdominantUltrametric_eq_self_iff_isUltrametricOn hd).mpr hultra
    refine le_antisymm (dominantAugmentationFactor_le d fun x y hxy ↦ ?_)
      (one_le_dominantAugmentationFactor hd)
    rw [heq, div_self (hd.pos_of_ne hxy).ne']

end DominantAugmentationFactor

/-! ### Kernel Laplacians, Courant–Fischer PSD monotonicity, and spectral error intervals -/

section SpectralIntervals

/-- Inverse-power distance kernel `K(v, w) = d(v, w)^{-α}` for `v ≠ w` and `0` on the diagonal. -/
noncomputable def distPowerKernel {V : Type*} (d : V → V → ℝ) (α : ℝ) (v w : V) : ℝ := by
  classical
  exact if v = w then 0 else (d v w) ^ (-α)

@[simp, grind =] lemma distPowerKernel_diag {V : Type*} (d : V → V → ℝ) (α : ℝ) (v : V) :
    distPowerKernel d α v v = 0 := by simp [distPowerKernel]
@[simp, grind =] lemma distPowerKernel_of_ne {V : Type*} (d : V → V → ℝ) (α : ℝ) {v w : V}
    (hvw : v ≠ w) : distPowerKernel d α v w = (d v w) ^ (-α) := by simp [distPowerKernel, hvw]
lemma distPowerKernel_symm {V : Type*} {d : V → V → ℝ} (hd : ∀ v w, d v w = d w v) (α : ℝ)
    (v w : V) : distPowerKernel d α v w = distPowerKernel d α w v := by
  by_cases hvw : v = w; · subst hvw; rfl
  · rw [distPowerKernel_of_ne d α hvw, distPowerKernel_of_ne d α (Ne.symm hvw), hd v w]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unnormalized graph Laplacian matrix associated to an interaction kernel `K : V → V → ℝ`:
`(kernelLaplacian K) v v = ∑ u ≠ v, K v u` and `(kernelLaplacian K) v w = -K v w` for `v ≠ w`. -/
def kernelLaplacian (K : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun v w ↦ if v = w then ∑ u ∈ Finset.univ.erase v, K v u else -K v w

lemma kernelLaplacian_def (K : V → V → ℝ) : kernelLaplacian K =
    Matrix.of fun v w ↦ if v = w then ∑ u ∈ Finset.univ.erase v, K v u else -K v w := rfl
@[simp, grind =] lemma kernelLaplacian_apply_diag (K : V → V → ℝ) (v : V) :
    kernelLaplacian K v v = ∑ u ∈ Finset.univ.erase v, K v u := by simp [kernelLaplacian]
@[simp, grind =] lemma kernelLaplacian_apply_of_ne (K : V → V → ℝ) {v w : V} (hvw : v ≠ w) :
    kernelLaplacian K v w = -K v w := by simp [kernelLaplacian, hvw]

/-- Pointwise operator formula `(kernelLaplacian K *ᵥ f) v = ∑ w, K v w * (f v - f w)`. -/
@[simp, grind =] theorem kernelLaplacian_mulVec (K : V → V → ℝ) (f : V → ℝ) (v : V) :
    (kernelLaplacian K *ᵥ f) v = ∑ w : V, K v w * (f v - f w) := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    kernelLaplacian_apply_diag, Finset.sum_mul]
  have hoff : ∑ w ∈ Finset.univ.erase v, kernelLaplacian K v w * f w =
      ∑ w ∈ Finset.univ.erase v, -(K v w * f w) :=
    Finset.sum_congr rfl fun w hw ↦ by
      rw [kernelLaplacian_apply_of_ne K (Finset.ne_of_mem_erase hw).symm, neg_mul]
  rw [hoff, ← Finset.sum_add_distrib, show ∑ w ∈ Finset.univ.erase v,
      (K v w * f v + -(K v w * f w)) = ∑ w ∈ Finset.univ.erase v, K v w * (f v - f w) from
    Finset.sum_congr rfl fun _ _ ↦ by ring]
  symm; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), sub_self, mul_zero, zero_add]

/-- Constant functions belong to the kernel of `kernelLaplacian K`. -/
@[simp] theorem kernelLaplacian_mulVec_const_eq_zero (K : V → V → ℝ) (c : ℝ) :
    kernelLaplacian K *ᵥ Function.const V c = 0 := by ext v; simp

/-- Dirichlet quadratic form identity: for symmetric `K`,
`f ⬝ᵥ (kernelLaplacian K *ᵥ f) = (1 / 2) * ∑ v, ∑ w, K v w * (f v - f w) ^ 2`. -/
theorem dotProduct_kernelLaplacian_mulVec {K : V → V → ℝ} (hK : ∀ v w, K v w = K w v)
    (f : V → ℝ) : dotProduct f (kernelLaplacian K *ᵥ f) =
      (1 / 2 : ℝ) * ∑ v : V, ∑ w : V, K v w * (f v - f w) ^ 2 := by
  have h1 : dotProduct f (kernelLaplacian K *ᵥ f) =
      ∑ v : V, ∑ w : V, f v * K v w * (f v - f w) := by
    simp only [dotProduct, kernelLaplacian_mulVec, Finset.mul_sum, mul_assoc]
  have h2 : dotProduct f (kernelLaplacian K *ᵥ f) =
      ∑ v : V, ∑ w : V, f w * K v w * (f w - f v) := by
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ by rw [hK w v]
  have hsum : (∑ v : V, ∑ w : V, f v * K v w * (f v - f w)) +
      (∑ v : V, ∑ w : V, f w * K v w * (f w - f v)) =
      ∑ v : V, ∑ w : V, K v w * (f v - f w) ^ 2 := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- `kernelLaplacian K` is symmetric whenever `K` is symmetric. -/
theorem isSymm_kernelLaplacian {K : V → V → ℝ} (hK : ∀ v w, K v w = K w v) :
    (kernelLaplacian K).IsSymm := by
  ext v w; rw [Matrix.transpose_apply]
  by_cases hvw : v = w; · subst hvw; rfl
  · rw [kernelLaplacian_apply_of_ne K hvw, kernelLaplacian_apply_of_ne K (Ne.symm hvw), hK w v]

/-- `kernelLaplacian K` is Hermitian whenever `K` is symmetric. -/
theorem isHermitian_kernelLaplacian {K : V → V → ℝ} (hK : ∀ v w, K v w = K w v) :
    (kernelLaplacian K).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_kernelLaplacian hK)

/-- `kernelLaplacian K` is positive semidefinite when `K` is symmetric and nonnegative off the
diagonal. -/
theorem posSemidef_kernelLaplacian {K : V → V → ℝ} (hK_symm : ∀ v w, K v w = K w v)
    (hK_nonneg : ∀ ⦃v w⦄, v ≠ w → 0 ≤ K v w) : (kernelLaplacian K).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_kernelLaplacian hK_symm)
    fun f ↦ ?_
  change 0 ≤ dotProduct f (kernelLaplacian K *ᵥ f)
  rw [dotProduct_kernelLaplacian_mulVec hK_symm f]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun w _ ↦ ?_)
  by_cases hvw : v = w; · subst hvw; simp
  · exact mul_nonneg (hK_nonneg hvw) (sq_nonneg _)

/-- Linearity of `kernelLaplacian` under subtraction of kernels. -/
theorem kernelLaplacian_sub (K₁ K₂ : V → V → ℝ) :
    kernelLaplacian K₂ - kernelLaplacian K₁ = kernelLaplacian (fun v w ↦ K₂ v w - K₁ v w) := by
  ext v w; by_cases hvw : v = w
  · subst hvw; simp only [Matrix.sub_apply, kernelLaplacian_apply_diag, ← Finset.sum_sub_distrib]
  · simp only [Matrix.sub_apply, kernelLaplacian_apply_of_ne _ hvw]; ring

/-- Linearity of `kernelLaplacian` under scalar multiplication. -/
theorem kernelLaplacian_smul (c : ℝ) (K : V → V → ℝ) :
    c • kernelLaplacian K = kernelLaplacian (fun v w ↦ c * K v w) := by
  ext v w; by_cases hvw : v = w
  · subst hvw
    simp only [Matrix.smul_apply, smul_eq_mul, kernelLaplacian_apply_diag, Finset.mul_sum]
  · simp only [Matrix.smul_apply, smul_eq_mul, kernelLaplacian_apply_of_ne _ hvw]; ring

/-- Entrywise off-diagonal domination `K₁ ≤ K₂` between symmetric kernels implies that
`kernelLaplacian K₂ - kernelLaplacian K₁` is positive semidefinite. -/
theorem posSemidef_kernelLaplacian_sub {K₁ K₂ : V → V → ℝ}
    (hK₁ : ∀ v w, K₁ v w = K₁ w v) (hK₂ : ∀ v w, K₂ v w = K₂ w v)
    (hle : ∀ ⦃v w⦄, v ≠ w → K₁ v w ≤ K₂ v w) :
    (kernelLaplacian K₂ - kernelLaplacian K₁).PosSemidef := by
  rw [kernelLaplacian_sub]
  exact posSemidef_kernelLaplacian (fun v w ↦ by rw [hK₂ v w, hK₁ v w])
    (fun _ _ hne ↦ sub_nonneg.mpr (hle hne))

/-- Distance-power Laplacian `L₀ = kernelLaplacian (distPowerKernel d α)`. -/
noncomputable def distPowerLaplacian (d : V → V → ℝ) (α : ℝ) : Matrix V V ℝ :=
  kernelLaplacian (distPowerKernel d α)
/-- Ultrametric distance-power Laplacian `L = distPowerLaplacian (subdominantUltrametric d) α`. -/
noncomputable def ultrametricPowerLaplacian (d : V → V → ℝ) (α : ℝ) : Matrix V V ℝ :=
  distPowerLaplacian (subdominantUltrametric d) α
/-- Rescaled ultrametric Laplacian `L' = τ(d)^{-α} • ultrametricPowerLaplacian d α`. -/
noncomputable def rescaledUltrametricLaplacian (d : V → V → ℝ) (α : ℝ) : Matrix V V ℝ :=
  (dominantAugmentationFactor d) ^ (-α) • ultrametricPowerLaplacian d α

theorem isHermitian_distPowerLaplacian {d : V → V → ℝ} (hd : IsFiniteMetricOn d) (α : ℝ) :
    (distPowerLaplacian d α).IsHermitian :=
  isHermitian_kernelLaplacian (distPowerKernel_symm hd.symm α)
theorem posSemidef_distPowerLaplacian {d : V → V → ℝ} (hd : IsFiniteMetricOn d) (α : ℝ) :
    (distPowerLaplacian d α).PosSemidef :=
  posSemidef_kernelLaplacian (distPowerKernel_symm hd.symm α) fun _ _ hne ↦ by
    rw [distPowerKernel_of_ne d α hne]; exact Real.rpow_nonneg (hd.nonneg _ _) _
theorem isHermitian_ultrametricPowerLaplacian {d : V → V → ℝ} (hd : IsFiniteMetricOn d) (α : ℝ) :
    (ultrametricPowerLaplacian d α).IsHermitian :=
  isHermitian_distPowerLaplacian (isUltrametricOn_subdominantUltrametric hd).isFiniteMetricOn α
theorem posSemidef_ultrametricPowerLaplacian {d : V → V → ℝ} (hd : IsFiniteMetricOn d) (α : ℝ) :
    (ultrametricPowerLaplacian d α).PosSemidef :=
  posSemidef_distPowerLaplacian (isUltrametricOn_subdominantUltrametric hd).isFiniteMetricOn α
theorem isHermitian_rescaledUltrametricLaplacian {d : V → V → ℝ} (hd : IsFiniteMetricOn d)
    (α : ℝ) : (rescaledUltrametricLaplacian d α).IsHermitian :=
  (isHermitian_ultrametricPowerLaplacian hd α).smul (IsSelfAdjoint.all _)

/-- Positive-semidefinite domination
`(ultrametricPowerLaplacian d α - distPowerLaplacian d α).PosSemidef` for `0 ≤ α`. -/
theorem posSemidef_ultrametric_sub_distPowerLaplacian {d : V → V → ℝ} (hd : IsFiniteMetricOn d)
    {α : ℝ} (hα : 0 ≤ α) :
    (ultrametricPowerLaplacian d α - distPowerLaplacian d α).PosSemidef := by
  refine posSemidef_kernelLaplacian_sub (distPowerKernel_symm hd.symm α)
    (distPowerKernel_symm (subdominantUltrametric_symm hd.symm) α) fun v w hvw ↦ ?_
  rw [distPowerKernel_of_ne _ _ hvw, distPowerKernel_of_ne _ _ hvw,
    Real.rpow_neg (hd.nonneg v w), Real.rpow_neg (subdominantUltrametric_nonneg d v w)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (subdominantUltrametric_pos_of_ne hd hvw) α)
    (Real.rpow_le_rpow (subdominantUltrametric_nonneg d v w) (subdominantUltrametric_le hd v w) hα)

/-- Positive-semidefinite domination
`(distPowerLaplacian d α - rescaledUltrametricLaplacian d α).PosSemidef` on a nontrivial finite
metric space for `0 ≤ α`. -/
theorem posSemidef_dist_sub_rescaledUltrametricLaplacian [Nontrivial V] {d : V → V → ℝ}
    (hd : IsFiniteMetricOn d) {α : ℝ} (hα : 0 ≤ α) :
    (distPowerLaplacian d α - rescaledUltrametricLaplacian d α).PosSemidef := by
  unfold rescaledUltrametricLaplacian ultrametricPowerLaplacian distPowerLaplacian
  rw [kernelLaplacian_smul]
  have hτ : 0 < dominantAugmentationFactor d :=
    one_pos.trans_le (one_le_dominantAugmentationFactor hd)
  refine posSemidef_kernelLaplacian_sub
    (fun v w ↦ by rw [distPowerKernel_symm (subdominantUltrametric_symm hd.symm) α v w])
    (distPowerKernel_symm hd.symm α) fun v w hvw ↦ ?_
  rw [distPowerKernel_of_ne _ _ hvw, distPowerKernel_of_ne _ _ hvw]
  have hδ : 0 < subdominantUltrametric d v w := subdominantUltrametric_pos_of_ne hd hvw
  rw [← Real.mul_rpow hτ.le hδ.le, Real.rpow_neg (mul_nonneg hτ.le hδ.le),
    Real.rpow_neg (hd.nonneg v w)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (hd.pos_of_ne hvw) α)
    (Real.rpow_le_rpow (hd.nonneg v w) (dist_le_dominantAugmentationFactor_mul hd v w) hα)

/-- Eigenvalues of a real Hermitian matrix enumerated in ascending order
`λ_0 ≤ λ_1 ≤ ⋯ ≤ λ_{|V|-1}` by reversing Mathlib's antitone `eigenvalues₀`. -/
noncomputable def ascEigenvalues {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (k : Fin (Fintype.card n)) : ℝ := hA.eigenvalues₀ k.rev

lemma ascEigenvalues_def {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (k : Fin (Fintype.card n)) :
    ascEigenvalues hA k = hA.eigenvalues₀ k.rev := rfl

/-- `ascEigenvalues hA` is monotone in `k`. -/
theorem monotone_ascEigenvalues {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) : Monotone (ascEigenvalues hA) :=
  fun _ _ h ↦ hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr h)

/-- Every `ascEigenvalues hA k` belongs to the real spectrum `spectrum ℝ A`. -/
theorem ascEigenvalues_mem_spectrum_real {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (k : Fin (Fintype.card n)) :
    ascEigenvalues hA k ∈ spectrum ℝ A := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [ascEigenvalues_def, ← hA.eigenvalues_apply_equivOfCardEq k.rev]
  exact hA.eigenvalues_mem_spectrum_real (e k.rev)

/-- Every ascending eigenvalue of a positive-semidefinite matrix is nonnegative. -/
theorem ascEigenvalues_nonneg_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (k : Fin (Fintype.card n)) :
    0 ≤ ascEigenvalues hA.isHermitian k := hA.eigenvalues₀_nonneg k.rev

/-- **Courant–Fischer PSD Monotonicity**: if `(B - A).PosSemidef`, then every ascending eigenvalue
of `A` is bounded above by the corresponding ascending eigenvalue of `B`. -/
theorem ascEigenvalues_mono_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hBA : (B - A).PosSemidef) (k : Fin (Fintype.card n)) :
    ascEigenvalues hA k ≤ ascEigenvalues hB k := by
  simp only [ascEigenvalues_def, Matrix.IsHermitian.eigenvalues₀]
  refine LinearMap.IsSymmetric.eigenvalue_mono
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB) finrank_euclideanSpace (fun x ↦ ?_) k.rev
  have hdiff : RCLike.re (inner ℝ (Matrix.toEuclideanLin B x) x) -
      RCLike.re (inner ℝ (Matrix.toEuclideanLin A x) x) =
      dotProduct x.ofLp ((B - A) *ᵥ x.ofLp) := by
    simp only [RCLike.re_to_real, Matrix.toLpLin_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.sub_mulVec, dotProduct_sub]
  linarith [show 0 ≤ dotProduct x.ofLp ((B - A) *ᵥ x.ofLp) by
    simpa using hBA.dotProduct_mulVec_nonneg x.ofLp]

/-- Perturbing a Hermitian matrix `A` by a positive-semidefinite matrix `B` increases every
ascending eigenvalue: `λ_{A, k} ≤ λ_{A + B, k}`. -/
theorem ascEigenvalues_le_add_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.PosSemidef)
    (k : Fin (Fintype.card n)) :
    ascEigenvalues hA k ≤ ascEigenvalues (hA.add hB.isHermitian) k :=
  ascEigenvalues_mono_of_posSemidef hA (hA.add hB.isHermitian) (by simpa using hB) k

/-- Scaling a Hermitian matrix by a nonnegative real scalar `c` scales every ascending eigenvalue
by `c` while preserving ascending order. -/
theorem ascEigenvalues_smul_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (k : Fin (Fintype.card n)) :
    ascEigenvalues (hA.smul (IsSelfAdjoint.all c)) k = c * ascEigenvalues hA k := by
  simp only [ascEigenvalues_def, Matrix.IsHermitian.eigenvalues₀]
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.smul (IsSelfAdjoint.all c))
  have hlin : Matrix.toEuclideanLin (c • A) = c • Matrix.toEuclideanLin A := map_smul _ _ _
  have hSc : (c • Matrix.toEuclideanLin A).IsSymmetric := hlin ▸ hS
  rw [LinearMap.IsSymmetric.eigenvalues_congr hlin hS hSc]
  have hanti : Antitone (fun i ↦ c * hT.eigenvalues finrank_euclideanSpace i) :=
    fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hT.eigenvalues_antitone finrank_euclideanSpace hij) hc
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis hSc finrank_euclideanSpace
    (hT.eigenvectorBasis finrank_euclideanSpace) hanti fun i ↦ by
      simp [LinearMap.smul_apply, hT.apply_eigenvectorBasis finrank_euclideanSpace i, smul_smul]
  exact congrFun heq k.rev

/-- Affine perturbation family `L(t) = L₀ + t • (L - L₀)` interpolating between
`distPowerLaplacian d α` at `t = 0` and `ultrametricPowerLaplacian d α` at `t = 1`. -/
noncomputable def affineLaplacianPerturbation (d : V → V → ℝ) (α t : ℝ) : Matrix V V ℝ :=
  distPowerLaplacian d α + t • (ultrametricPowerLaplacian d α - distPowerLaplacian d α)

@[simp] lemma affineLaplacianPerturbation_zero (d : V → V → ℝ) (α : ℝ) :
    affineLaplacianPerturbation d α 0 = distPowerLaplacian d α := by
  simp [affineLaplacianPerturbation]
@[simp] lemma affineLaplacianPerturbation_one (d : V → V → ℝ) (α : ℝ) :
    affineLaplacianPerturbation d α 1 = ultrametricPowerLaplacian d α := by
  simp [affineLaplacianPerturbation]

/-- **Spectral Error Interval**: on any nontrivial finite metric space `(V, d)` and any `α > 0`,
every ascending eigenvalue `λ_k(L₀)` of `distPowerLaplacian d α` lies in
`[τ(d)^{-α} λ_k(L), λ_k(L)]`. -/
theorem distPowerLaplacian_ascEigenvalues_mem_Icc [Nontrivial V] {d : V → V → ℝ}
    (hd : IsFiniteMetricOn d) {α : ℝ} (hα : 0 < α) (k : Fin (Fintype.card V)) :
    ascEigenvalues (isHermitian_distPowerLaplacian hd α) k ∈
      Set.Icc
        ((dominantAugmentationFactor d) ^ (-α) *
          ascEigenvalues (isHermitian_ultrametricPowerLaplacian hd α) k)
        (ascEigenvalues (isHermitian_ultrametricPowerLaplacian hd α) k) := by
  have hτ_nonneg : 0 ≤ (dominantAugmentationFactor d) ^ (-α) :=
    Real.rpow_nonneg (one_pos.trans_le (one_le_dominantAugmentationFactor hd)).le (-α)
  refine ⟨?_, ascEigenvalues_mono_of_posSemidef (isHermitian_distPowerLaplacian hd α)
    (isHermitian_ultrametricPowerLaplacian hd α)
    (posSemidef_ultrametric_sub_distPowerLaplacian hd hα.le) k⟩
  have hlow := ascEigenvalues_mono_of_posSemidef (isHermitian_rescaledUltrametricLaplacian hd α)
    (isHermitian_distPowerLaplacian hd α)
    (posSemidef_dist_sub_rescaledUltrametricLaplacian hd hα.le) k
  exact (ascEigenvalues_smul_nonneg (isHermitian_ultrametricPowerLaplacian hd α) hτ_nonneg k) ▸ hlow

/-- **Graph-Distance Laplacian Spectral Error Interval**: for any nontrivial finite connected
simple graph `G` with positive symmetric edge weight `w` and `α > 0`, every ascending eigenvalue
of `distPowerLaplacian (G.weightedDist w) α` lies in `[τ^{-α} λ_k(L), λ_k(L)]`. -/
theorem graphDistLaplacian_ascEigenvalues_mem_Icc [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ} (hα : 0 < α)
    (k : Fin (Fintype.card V)) :
    let hd := isFiniteMetricOn_weightedDist hconn hw
    ascEigenvalues (isHermitian_distPowerLaplacian hd α) k ∈
      Set.Icc
        ((dominantAugmentationFactor (G.weightedDist w)) ^ (-α) *
          ascEigenvalues (isHermitian_ultrametricPowerLaplacian hd α) k)
        (ascEigenvalues (isHermitian_ultrametricPowerLaplacian hd α) k) :=
  distPowerLaplacian_ascEigenvalues_mem_Icc (isFiniteMetricOn_weightedDist hconn hw) hα k

end SpectralIntervals

/-! ### Non-ultrametric 3-vertex weighted triangle benchmark -/

section TriangleBenchmark

/-- Symmetric positive edge weights `(1, 1, 2)` on `(⊤ : SimpleGraph (Fin 3))`. -/
def triangleWeight (u v : Fin 3) : ℝ :=
  if u = v then 0 else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 2 else 1

theorem isPosEdgeWeight_triangleWeight :
    (⊤ : SimpleGraph (Fin 3)).IsPosEdgeWeight triangleWeight := by
  refine ⟨fun u v hadj ↦ ?_, fun u v ↦ ?_⟩
  · have huv : u ≠ v := (SimpleGraph.top_adj u v).mp hadj
    fin_cases u <;> fin_cases v <;> simp_all [triangleWeight]
  · fin_cases u <;> fin_cases v <;> simp [triangleWeight]

theorem isFiniteMetricOn_triangleWeight : IsFiniteMetricOn triangleWeight :=
  ⟨fun x ↦ by fin_cases x <;> simp [triangleWeight],
    fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all [triangleWeight],
    fun x y ↦ by fin_cases x <;> fin_cases y <;> simp [triangleWeight],
    fun x y z ↦ by fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [triangleWeight]⟩

instance instFactIsFiniteMetricOnTriangleWeight : Fact (IsFiniteMetricOn triangleWeight) :=
  ⟨isFiniteMetricOn_triangleWeight⟩

/-- Concrete non-degenerate instantiation of `SubdominantSpace` on `Fin 3` with `triangleWeight`. -/
theorem subdominantSpace_triangle_ultrametric :
    IsUltrametricDist (SubdominantSpace (Fin 3) triangleWeight) := inferInstance

/-- `triangleWeight` is not an ultrametric since `d(0, 2) = 2 > 1 = max(d(0, 1), d(1, 2))`. -/
theorem not_isUltrametricOn_triangleWeight : ¬ IsUltrametricOn triangleWeight := fun h ↦ by
  have hmax := h.triangle_max 0 1 2; norm_num [triangleWeight] at hmax

/-- Every pair of distinct vertices in the `(1, 1, 2)` triangle has subdominant ultrametric
distance `1` via the length-2 chain `0 - 1 - 2`. -/
theorem subdominantUltrametric_triangleWeight {u v : Fin 3} (huv : u ≠ v) :
    subdominantUltrametric triangleWeight u v = 1 := by
  refine le_antisymm ?_ ?_
  · have hchain02 : subdominantUltrametric triangleWeight 0 2 ≤ 1 :=
      (subdominantUltrametric_le_walkMaxEdge _
        (.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
          (.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2) .nil))).trans_eq
        (by norm_num [triangleWeight])
    have hle1 : ∀ a b : Fin 3, triangleWeight a b = 1 →
        subdominantUltrametric triangleWeight a b ≤ 1 :=
      fun a b h ↦ (subdominantUltrametric_le isFiniteMetricOn_triangleWeight a b).trans_eq h
    have h20 : subdominantUltrametric triangleWeight 2 0 ≤ 1 :=
      (subdominantUltrametric_symm isFiniteMetricOn_triangleWeight.symm 2 0).trans_le hchain02
    fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · exact hle1 0 1 (by norm_num [triangleWeight])
    · exact hchain02
    · exact hle1 1 0 (by norm_num [triangleWeight])
    · exact absurd rfl huv
    · exact hle1 1 2 (by norm_num [triangleWeight])
    · exact h20
    · exact hle1 2 1 (by norm_num [triangleWeight])
    · exact absurd rfl huv
  · obtain ⟨p, -, hp⟩ := exists_isPath_walkMaxEdge_eq_subdominantUltrametric triangleWeight u v
    rw [← hp]; cases p with
    | nil => exact absurd rfl huv
    | @cons _ z _ hadj _ =>
      have huz : u ≠ z := (SimpleGraph.top_adj u z).mp hadj
      exact (show 1 ≤ triangleWeight u z by
        fin_cases u <;> fin_cases z <;> simp_all [triangleWeight]).trans (le_max_left _ _)

/-- The dominant augmentation factor of `triangleWeight` is `2`. -/
theorem dominantAugmentationFactor_triangleWeight :
    dominantAugmentationFactor triangleWeight = 2 := by
  refine le_antisymm (dominantAugmentationFactor_le triangleWeight fun u v huv ↦ ?_) ?_
  · rw [subdominantUltrametric_triangleWeight huv, div_one]
    fin_cases u <;> fin_cases v <;> simp_all [triangleWeight]
  · have h02 : (0 : Fin 3) ≠ 2 := by decide
    have hle := le_dominantAugmentationFactor_of_ne triangleWeight h02
    rw [subdominantUltrametric_triangleWeight h02] at hle
    norm_num [triangleWeight] at hle; exact hle

private lemma ascEigenvalues_fin3_of_orthonormal_eigenbasis
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) (hv : Orthonormal ℝ v)
    (μ : Fin 3 → ℝ) (hμ : Antitone μ)
    (heig : ∀ i, A *ᵥ (v i).ofLp = μ i • (v i).ofLp) (k : Fin (Fintype.card (Fin 3))) :
    ascEigenvalues hA k = μ (finCongr (Fintype.card_fin 3) k.rev) := by
  simp only [ascEigenvalues_def, Matrix.IsHermitian.eigenvalues₀]
  let eqv : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := (finCongr (Fintype.card_fin 3)).symm
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace]
  let b : OrthonormalBasis (Fin (Fintype.card (Fin 3))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ((basisOfOrthonormalOfCardEqFinrank hv hcard).toOrthonormalBasis
      (by simpa using hv)).reindex eqv
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hμ' : Antitone (fun i : Fin (Fintype.card (Fin 3)) ↦ μ (eqv.symm i)) :=
    fun i j hij ↦ hμ (by simpa [eqv] using hij)
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis hT finrank_euclideanSpace b hμ'
    fun i ↦ by
      have hb_apply : b i = v (eqv.symm i) := by simp [b, OrthonormalBasis.reindex_apply]
      rw [hb_apply]; ext j
      simpa [Matrix.toLpLin_apply] using congrFun (heig (eqv.symm i)) j
  simpa [eqv] using congrFun heq k.rev

/-- Strict interior containment in the spectral error interval on the `(1, 1, 2)` weighted triangle
at `α = 1` and spectral index `k = 1`: `τ^{-1} λ_1(L) = 3 / 2 < λ_1(L₀) = 2 < λ_1(L) = 3`. -/
theorem triangleDistLaplacian_ascEigenvalues_strict :
    let hd := isFiniteMetricOn_triangleWeight
    let k : Fin (Fintype.card (Fin 3)) := ⟨1, by decide⟩
    (dominantAugmentationFactor triangleWeight) ^ (-1 : ℝ) *
        ascEigenvalues (isHermitian_ultrametricPowerLaplacian hd 1) k = 3 / 2 ∧
      ascEigenvalues (isHermitian_distPowerLaplacian hd 1) k = 2 ∧
      ascEigenvalues (isHermitian_ultrametricPowerLaplacian hd 1) k = 3 := by
  intro hd k
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦
    match i with
    | 0 => WithLp.toLp 2 ![1 / Real.sqrt 6, -2 / Real.sqrt 6, 1 / Real.sqrt 6]
    | 1 => WithLp.toLp 2 ![1 / Real.sqrt 2, 0, -1 / Real.sqrt 2]
    | 2 => WithLp.toLp 2 ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]
  have hon : Orthonormal ℝ e := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [EuclideanSpace.norm_eq]
      fin_cases i <;>
        simp only [e, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Real.norm_eq_abs, sq_abs] <;>
        ring_nf <;> norm_num
    · fin_cases i <;> fin_cases j <;> simp_all [e, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_three] <;> ring_nf
  have hL0_eig : ∀ i : Fin 3,
      distPowerLaplacian triangleWeight 1 *ᵥ (e i).ofLp =
        ((![3, 2, 0] : Fin 3 → ℝ) i) • (e i).ofLp := by
    intro i; ext j
    fin_cases i <;> fin_cases j <;>
      simp [distPowerLaplacian, kernelLaplacian_mulVec, Fin.sum_univ_three,
        distPowerKernel, triangleWeight, e] <;> ring
  have hδ_eq : distPowerKernel (subdominantUltrametric triangleWeight) 1 =
      fun u v : Fin 3 ↦ if u = v then 0 else 1 := by
    ext u v; by_cases huv : u = v; · subst huv; simp
    · simp [huv, subdominantUltrametric_triangleWeight huv]
  have hL_eig : ∀ i : Fin 3,
      ultrametricPowerLaplacian triangleWeight 1 *ᵥ (e i).ofLp =
        ((![3, 3, 0] : Fin 3 → ℝ) i) • (e i).ofLp := by
    intro i; ext j; rw [ultrametricPowerLaplacian, distPowerLaplacian, hδ_eq]
    fin_cases i <;> fin_cases j <;> simp [kernelLaplacian_mulVec, Fin.sum_univ_three, e] <;> ring
  have hμ0 : Antitone (![3, 2, 0] : Fin 3 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all; norm_num
  have hμ1 : Antitone (![3, 3, 0] : Fin 3 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hk_idx : finCongr (Fintype.card_fin 3) k.rev = 1 := by ext; simp [k]
  have hev0 : ascEigenvalues (isHermitian_distPowerLaplacian hd 1) k = 2 := by
    rw [ascEigenvalues_fin3_of_orthonormal_eigenbasis (isHermitian_distPowerLaplacian hd 1)
      e hon ![3, 2, 0] hμ0 hL0_eig k, hk_idx]; norm_num
  have hev1 : ascEigenvalues (isHermitian_ultrametricPowerLaplacian hd 1) k = 3 := by
    rw [ascEigenvalues_fin3_of_orthonormal_eigenbasis (isHermitian_ultrametricPowerLaplacian hd 1)
      e hon ![3, 3, 0] hμ1 hL_eig k, hk_idx]; norm_num
  refine ⟨?_, hev0, hev1⟩
  rw [dominantAugmentationFactor_triangleWeight, hev1]; norm_num

end TriangleBenchmark

end Papers.arxiv_2412_20591
