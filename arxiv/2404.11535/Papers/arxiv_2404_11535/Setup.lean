module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "Constructing heat kernels on infinite graphs", arXiv:2404.11535,
   https://arxiv.org/abs/2404.11535. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, and Lejla
Smajlović, "Constructing heat kernels on infinite graphs", arXiv:2404.11535 (v1),
https://arxiv.org/abs/2404.11535. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2404.11535/README.md.
-/

public import PaperLib.Combinatorics.WeightedGraph.FormalOperator
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Infinite Weighted Graphs, Conditions `(G1)`–`(G3')`, and Weighted $L^p(\theta)$ Spaces

This module formalizes the foundational graph setup, structural conditions `(G1)`, `(G2)`, `(G3)`,
and `(G3')`, vertex-weighted $L^p(\theta)$ spaces, Hölder bounds, and real/complex $L^2(\theta)$
inner products on countably infinite weighted graphs.

## Main declarations

- **Graph setup and structural conditions**: `IsInfiniteWeightedGraph`, `laplacianSupRatio`,
  `IsLaplacianBounded` `(G1)`, `HasVertexWeightLowerBound` `(G2)`,
  `IsCombinatorialLocallyFinite` `(G3)`, `IsBoundedCombinatorialDegree` `(G3')`, together with
  `laplacianSupRatio_pos`, `inv_θ_le`, `supportGraph_neighborFinset_eq`, and
  `two_le_of_isBoundedCombinatorialDegree`.
- **Vertex measure and $L^p(\theta)$ spaces**: `thetaMeasure`, `InLpTheta`, `lpThetaNorm`, exact
  $L^1(\theta)$, $L^2(\theta)$, and $L^\infty(\theta)$ characterizations, and Hölder inequalities
  (`lpTheta_holder`, `summable_mul_theta_of_holder`, `tsum_abs_mul_theta_le`).
- **Inner products**: `thetaInner` (real) and `thetaInnerC` (complex), with linearity,
  symmetry / conjugate symmetry, and Cauchy–Schwarz bounds.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.11535v1`):
- Section 2 (`\label{ref our setup}`): infinite weighted graph setup, `(G1)`
  (`\label{eq:A_definition}`), `(G2)`, $L^p(\theta)$ spaces, and
  $\langle \cdot, \cdot \rangle_\theta$.
- Section 5 (`\label{sec. Dirac delta param}`): `(G3)` (combinatorial local finiteness).
- Section 6 (`\label{sec. further ex}`): `(G3')` (uniformly bounded combinatorial vertex degree).
-/

@[expose] public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2404_11535

open WeightedGraph

/-! ### 1. Infinite Weighted Graphs and Conditions `(G1)`, `(G2)`, `(G3)`, `(G3')` -/

section SetupPredicates

/-- A countably infinite, connected, undirected weighted graph $(V, w, \theta)$ with strictly
positive vertex weights $\theta(x) > 0$, symmetric nonnegative loopless edge weights
`IsGraphWeight w`, and connected support graph. -/
class IsInfiniteWeightedGraph (V : Type*) (w : V → V → ℝ) (θ : V → ℝ) : Prop where
  /-- The vertex set $V$ is countable. -/
  countable : Countable V
  /-- The vertex set $V$ is infinite. -/
  infinite : Infinite V
  /-- Every vertex weight $\theta(x)$ is strictly positive. -/
  weight_pos : ∀ x : V, 0 < θ x
  /-- Edge weights $w$ are nonnegative, symmetric, loopless, and locally summable. -/
  graphWeight : IsGraphWeight w
  /-- The support graph of $w$ is connected. -/
  connected : (supportGraph w graphWeight).Connected

lemma isInfiniteWeightedGraph_iff {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) :
    IsInfiniteWeightedGraph V w θ ↔
      Countable V ∧ Infinite V ∧ (∀ x : V, 0 < θ x) ∧
        ∃ hw : IsGraphWeight w, (supportGraph w hw).Connected :=
  ⟨fun h ↦ ⟨h.countable, h.infinite, h.weight_pos, h.graphWeight, h.connected⟩,
    fun ⟨hc, hi, hθ, hw, hconn⟩ ↦ ⟨hc, hi, hθ, hw, hconn⟩⟩

lemma IsInfiniteWeightedGraph.nonempty {V : Type*} {w : V → V → ℝ} {θ : V → ℝ}
    [hG : IsInfiniteWeightedGraph V w θ] : Nonempty V :=
  @Infinite.nonempty V hG.infinite

lemma IsInfiniteWeightedGraph.weight_ne_zero {V : Type*} {w : V → V → ℝ} {θ : V → ℝ}
    [hG : IsInfiniteWeightedGraph V w θ] (x : V) : θ x ≠ 0 :=
  (hG.weight_pos x).ne'

lemma IsInfiniteWeightedGraph.weight_nonneg {V : Type*} {w : V → V → ℝ} {θ : V → ℝ}
    [hG : IsInfiniteWeightedGraph V w θ] (x : V) : 0 ≤ θ x :=
  (hG.weight_pos x).le

/-- The supremum ratio $A(G, w, \theta) = \sup_{x \in V} \mu(x) / \theta(x)$ measuring the
relative weighted degree. -/
noncomputable def laplacianSupRatio {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) : ℝ :=
  sSup (Set.range fun x : V ↦ weightedDegree w x / θ x)

lemma laplacianSupRatio_def {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) :
    laplacianSupRatio w θ = sSup (Set.range fun x : V ↦ weightedDegree w x / θ x) := rfl

/-- Condition `(G1)`: uniform upper bound $M > 0$ on $\mu(x) / \theta(x)$ across all vertices. -/
class IsLaplacianBounded {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) (M : ℝ) : Prop where
  /-- Positivity of the uniform bound $M$. -/
  bound_pos : 0 < M
  /-- Uniform bound $\deg_w(x) / \theta(x) \le M$ at every vertex $x \in V$. -/
  ratio_le : ∀ x : V, weightedDegree w x / θ x ≤ M

lemma laplacianSupRatio_le {V : Type*} {w : V → V → ℝ} {θ : V → ℝ} {M : ℝ}
    [hbd : IsLaplacianBounded w θ M] : laplacianSupRatio w θ ≤ M := by
  rw [laplacianSupRatio_def]
  refine Real.sSup_le ?_ hbd.bound_pos.le
  rintro _ ⟨x, rfl⟩
  exact hbd.ratio_le x

lemma ratio_le_laplacianSupRatio {V : Type*} {w : V → V → ℝ} {θ : V → ℝ} (M : ℝ)
    [hbd : IsLaplacianBounded w θ M] (x : V) :
    weightedDegree w x / θ x ≤ laplacianSupRatio w θ := by
  rw [laplacianSupRatio_def]
  refine le_csSup ⟨M, ?_⟩ ⟨x, rfl⟩
  rintro _ ⟨y, rfl⟩
  exact hbd.ratio_le y

private lemma weightedDegree_pos_of_isInfiniteWeightedGraph {V : Type*} {w : V → V → ℝ}
    (θ : V → ℝ) [hG : IsInfiniteWeightedGraph V w θ] (x : V) : 0 < weightedDegree w x := by
  have hinf : Infinite V := hG.infinite
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨p⟩ := hG.connected x y
  cases p with
  | nil => exact absurd rfl hy
  | @cons _ z _ hadj _ =>
    have hpos : 0 < w x z := (supportGraph_adj w hG.graphWeight x z).mp hadj
    have hle : w x z ≤ weightedDegree w x := by
      rw [weightedDegree_def]
      exact (hG.graphWeight.summable x).le_tsum z fun u _ ↦ hG.graphWeight.nonneg x u
    exact hpos.trans_le hle

/-- On an infinite connected weighted graph satisfying `(G1)`, $A(G, w, \theta) > 0$. -/
theorem laplacianSupRatio_pos {V : Type*} {w : V → V → ℝ} {θ : V → ℝ} (M : ℝ)
    [hG : IsInfiniteWeightedGraph V w θ] [IsLaplacianBounded w θ M] :
    0 < laplacianSupRatio w θ := by
  obtain ⟨x⟩ := hG.nonempty
  have hrat : 0 < weightedDegree w x / θ x :=
    div_pos (weightedDegree_pos_of_isInfiniteWeightedGraph θ x) (hG.weight_pos x)
  exact hrat.trans_le (ratio_le_laplacianSupRatio M x)

lemma weightedDegree_le_mul_theta {V : Type*} {w : V → V → ℝ} {θ : V → ℝ} (M : ℝ)
    [hbd : IsLaplacianBounded w θ M] (hθ : ∀ x, 0 < θ x) (x : V) :
    weightedDegree w x ≤ M * θ x :=
  (div_le_iff₀ (hθ x)).mp (hbd.ratio_le x)

/-- Condition `(G2)`: strict uniform positive lower bound $\eta < \inf_{x \in V} \theta(x)$ on
the vertex weights. -/
class HasVertexWeightLowerBound {V : Type*} (θ : V → ℝ) (η : ℝ) : Prop where
  /-- Strict positivity of the lower bound $\eta$. -/
  lower_pos : 0 < η
  /-- Strict inequality $\eta < \inf_{x \in V} \theta(x)$. -/
  lt_sInf : η < sInf (Set.range θ)

lemma HasVertexWeightLowerBound.lt_apply {V : Type*} {θ : V → ℝ} {η : ℝ}
    [hη : HasVertexWeightLowerBound θ η] (x : V) : η < θ x := by
  have hbdd : BddBelow (Set.range θ) := by
    by_contra hnot
    have h0 : sInf (Set.range θ) = 0 := Real.sInf_of_not_bddBelow hnot
    linarith [hη.lower_pos, hη.lt_sInf]
  exact hη.lt_sInf.trans_le (csInf_le hbdd ⟨x, rfl⟩)

lemma inv_θ_le {V : Type*} {θ : V → ℝ} {η : ℝ}
    [hη : HasVertexWeightLowerBound θ η] (x : V) : (θ x)⁻¹ ≤ η⁻¹ :=
  (inv_le_inv₀ (hη.lower_pos.trans (hη.lt_apply x)) hη.lower_pos).mpr (hη.lt_apply x).le

/-- Condition `(G3)`: combinatorial local finiteness, meaning each vertex $x \in V$ has only
finitely many nonzero incident edge weights $w(x, y) \ne 0$. -/
class IsCombinatorialLocallyFinite {V : Type*} (w : V → V → ℝ) : Prop where
  /-- Finiteness of the set of neighbors $\{y \in V \mid w(x, y) \ne 0\}$ at every $x \in V$. -/
  finite_neighbors : ∀ x : V, {y : V | w x y ≠ 0}.Finite

/-- Induced `SimpleGraph.LocallyFinite` instance on `supportGraph w hw` from `(G3)`. -/
noncomputable instance IsCombinatorialLocallyFinite.instLocallyFiniteSupportGraph
    {V : Type*} (w : V → V → ℝ) [hfin : IsCombinatorialLocallyFinite w] (hw : IsGraphWeight w) :
    (supportGraph w hw).LocallyFinite := fun x ↦
  ((hfin.finite_neighbors x).subset fun y hy ↦ by
    rw [SimpleGraph.mem_neighborSet, supportGraph_adj] at hy
    exact hy.ne').fintype

/-- Membership characterization for `(supportGraph w hw).neighborFinset x`. -/
theorem mem_supportGraph_neighborFinset {V : Type*} {w : V → V → ℝ} (hw : IsGraphWeight w)
    [(supportGraph w hw).LocallyFinite] (x y : V) :
    y ∈ (supportGraph w hw).neighborFinset x ↔ w x y ≠ 0 := by
  rw [SimpleGraph.mem_neighborFinset, supportGraph_adj]
  exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (hw.nonneg x y) h.symm⟩

/-- Under `(G3)`, `(supportGraph w hw).neighborFinset x` coincides with
`(finite_neighbors x).toFinset`. -/
theorem supportGraph_neighborFinset_eq {V : Type*} (w : V → V → ℝ)
    [hfin : IsCombinatorialLocallyFinite w] (hw : IsGraphWeight w)
    [(supportGraph w hw).LocallyFinite] (x : V) :
    (supportGraph w hw).neighborFinset x = (hfin.finite_neighbors x).toFinset := by
  ext y
  rw [mem_supportGraph_neighborFinset hw, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- Condition `(G3')`: uniform upper bound $N \in \mathbb{N}_{> 0}$ on the combinatorial vertex
degree $|\{y \in V \mid w(x, y) \ne 0\}| \le N$. -/
class IsBoundedCombinatorialDegree {V : Type*} (w : V → V → ℝ) (N : ℕ) : Prop where
  /-- Strict positivity of the combinatorial degree bound $N$. -/
  deg_bound_pos : 0 < N
  /-- Finiteness of the set of neighbors $\{y \in V \mid w(x, y) \ne 0\}$ at every $x \in V$. -/
  finite_neighbors : ∀ x : V, {y : V | w x y ≠ 0}.Finite
  /-- Uniform bound $|\{y \in V \mid w(x, y) \ne 0\}| \le N$ at every vertex $x \in V$. -/
  card_le : ∀ x : V, (finite_neighbors x).toFinset.card ≤ N

lemma IsBoundedCombinatorialDegree.toLocallyFinite {V : Type*} (w : V → V → ℝ) (N : ℕ)
    [hdeg : IsBoundedCombinatorialDegree w N] : IsCombinatorialLocallyFinite w :=
  ⟨hdeg.finite_neighbors⟩

/-- Under `(G3')`, the combinatorial degree of `supportGraph w hw` at every vertex is at most
$N$. -/
theorem degree_supportGraph_le {V : Type*} (w : V → V → ℝ) (N : ℕ)
    [hdeg : IsBoundedCombinatorialDegree w N] (hw : IsGraphWeight w)
    [(supportGraph w hw).LocallyFinite] (x : V) :
    (supportGraph w hw).degree x ≤ N := by
  have hfin : IsCombinatorialLocallyFinite w := hdeg.toLocallyFinite
  rw [← SimpleGraph.card_neighborFinset_eq_degree, supportGraph_neighborFinset_eq w hw]
  simpa using hdeg.card_le x

private lemma walk_mem_pair_of_deg_le_one {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {x₀ x₁ : V} (hx₀ : G.neighborFinset x₀ ⊆ {x₁}) (hx₁ : G.neighborFinset x₁ ⊆ {x₀}) :
    ∀ {a z : V}, G.Walk a z → (a = x₀ ∨ a = x₁) → z = x₀ ∨ z = x₁
  | _, _, .nil, ha => ha
  | _, _, .cons hadj q, ha => by
    apply walk_mem_pair_of_deg_le_one hx₀ hx₁ q
    rcases ha with rfl | rfl
    · exact Or.inr (Finset.mem_singleton.mp (hx₀ ((G.mem_neighborFinset _ _).mpr hadj)))
    · exact Or.inl (Finset.mem_singleton.mp (hx₁ ((G.mem_neighborFinset _ _).mpr hadj)))

private lemma neighborFinset_subset_singleton {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {u v : V} (hcard : (G.neighborFinset u).card ≤ 1) (hmem : v ∈ G.neighborFinset u) :
    G.neighborFinset u ⊆ {v} := by
  have h1 : (G.neighborFinset u).card = 1 := le_antisymm hcard (Finset.card_pos.mpr ⟨v, hmem⟩)
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
  rw [ha] at hmem ⊢
  rw [Finset.mem_singleton] at hmem
  subst hmem
  exact Finset.Subset.rfl

/-- On an infinite connected weighted graph satisfying `(G3')`, the combinatorial degree bound
satisfies $N \ge 2$. -/
theorem two_le_of_isBoundedCombinatorialDegree {V : Type*} (w : V → V → ℝ) {θ : V → ℝ} (N : ℕ)
    [hG : IsInfiniteWeightedGraph V w θ] [hdeg : IsBoundedCombinatorialDegree w N] :
    2 ≤ N := by
  have hfin : IsCombinatorialLocallyFinite w := hdeg.toLocallyFinite
  let _ := hfin.instLocallyFiniteSupportGraph w hG.graphWeight
  let G := supportGraph w hG.graphWeight
  classical
  by_contra hlt
  have hle1 : N ≤ 1 := by omega
  obtain ⟨x₀⟩ := hG.nonempty
  have hinf : Infinite V := hG.infinite
  have hcard0 : (G.neighborFinset x₀).card ≤ 1 := by
    rw [G.card_neighborFinset_eq_degree]
    exact (degree_supportGraph_le w N hG.graphWeight x₀).trans hle1
  rcases (G.neighborFinset x₀).eq_empty_or_nonempty with hemp | ⟨x₁, hx₁⟩
  · obtain ⟨y, hy⟩ := exists_ne x₀
    obtain ⟨p⟩ := hG.connected x₀ y
    cases p with
    | nil => exact absurd rfl hy
    | @cons _ z _ hadj _ =>
      have hz := (G.mem_neighborFinset x₀ z).mpr hadj
      rw [hemp] at hz
      exact (Finset.notMem_empty z hz).elim
  · have hsub0 := neighborFinset_subset_singleton hcard0 hx₁
    have hcard1 : (G.neighborFinset x₁).card ≤ 1 := by
      rw [G.card_neighborFinset_eq_degree]
      exact (degree_supportGraph_le w N hG.graphWeight x₁).trans hle1
    have hx₀_mem : x₀ ∈ G.neighborFinset x₁ := by
      rw [G.mem_neighborFinset, SimpleGraph.adj_comm]
      exact (G.mem_neighborFinset x₀ x₁).mp hx₁
    have hsub1 := neighborFinset_subset_singleton hcard1 hx₀_mem
    have hfin_set : (Set.univ : Set V).Finite :=
      ({x₀, x₁} : Finset V).finite_toSet.subset fun z _ ↦ by
        obtain ⟨p⟩ := hG.connected x₀ z
        simpa [Finset.mem_insert, Finset.mem_singleton] using
          walk_mem_pair_of_deg_le_one hsub0 hsub1 p (Or.inl rfl)
    have hfinV : Finite V := Set.finite_univ_iff.mp hfin_set
    exact hG.infinite.false

end SetupPredicates

/-! ### 2. The Measure $\theta$, $L^p(\theta)$ Spaces, Inner Products, and Hölder's Inequality -/

section LpTheta

/-- The discrete vertex measure $\theta$ on $V$, defined as counting measure with density
$x \mapsto \mathrm{ofReal}(\theta(x))$ over the discrete $\sigma$-algebra `⊤` on $V$. -/
noncomputable def thetaMeasure {V : Type*} (θ : V → ℝ) : @MeasureTheory.Measure V ⊤ :=
  let _ : MeasurableSpace V := ⊤
  let _ := @DiscreteMeasurableSpace.toMeasurableSingletonClass V ⊤ inferInstance
  MeasureTheory.Measure.count.withDensity fun x ↦ ENNReal.ofReal (θ x)

lemma thetaMeasure_def {V : Type*} (θ : V → ℝ) :
    thetaMeasure θ =
      @MeasureTheory.Measure.withDensity V ⊤ (@MeasureTheory.Measure.count V ⊤)
        fun x ↦ ENNReal.ofReal (θ x) := rfl

private lemma lintegral_thetaMeasure {V : Type*} (θ : V → ℝ) (g : V → ℝ≥0∞) :
    @MeasureTheory.lintegral V ⊤ (thetaMeasure θ) g = ∑' x : V, ENNReal.ofReal (θ x) * g x := by
  let _ : MeasurableSpace V := ⊤
  have hms : MeasurableSingletonClass V :=
    @DiscreteMeasurableSpace.toMeasurableSingletonClass V ⊤ inferInstance
  rw [thetaMeasure_def, MeasureTheory.lintegral_withDensity_eq_lintegral_mul _
    Measurable.of_discrete Measurable.of_discrete, MeasureTheory.lintegral_count]
  rfl

lemma thetaMeasure_singleton {V : Type*} (θ : V → ℝ) (x : V) :
    thetaMeasure θ {x} = ENNReal.ofReal (θ x) := by
  let _ : MeasurableSpace V := ⊤
  have hms : MeasurableSingletonClass V :=
    @DiscreteMeasurableSpace.toMeasurableSingletonClass V ⊤ inferInstance
  rw [thetaMeasure_def, MeasureTheory.withDensity_apply _ (MeasurableSet.singleton x),
    ← MeasureTheory.lintegral_indicator (MeasurableSet.singleton x), MeasureTheory.lintegral_count]
  rw [tsum_eq_single x]
  · simp
  · intro y hy; simp [hy]

lemma thetaMeasure_singleton_ne_zero {V : Type*} {θ : V → ℝ} (hθ : ∀ x, 0 < θ x) (x : V) :
    thetaMeasure θ {x} ≠ 0 := by
  rw [thetaMeasure_singleton]
  exact (ENNReal.ofReal_pos.mpr (hθ x)).ne'

/-- Membership of $f : V \to E$ in the vertex-weighted space $L^p(\theta)$. -/
def InLpTheta {V E : Type*} [NormedAddCommGroup E] (θ : V → ℝ) (p : ℝ≥0∞) (f : V → E) : Prop :=
  let _ : MeasurableSpace V := ⊤
  let _ := @DiscreteMeasurableSpace.toMeasurableSingletonClass V ⊤ inferInstance
  MeasureTheory.MemLp f p (thetaMeasure θ)

lemma inLpTheta_def {V E : Type*} [NormedAddCommGroup E] (θ : V → ℝ) (p : ℝ≥0∞) (f : V → E) :
    InLpTheta θ p f =
      let _ : MeasurableSpace V := ⊤
      MeasureTheory.MemLp f p (thetaMeasure θ) := rfl

/-- The $L^p(\theta)$ norm $\|f\|_{p, \theta}$ of $f : V \to E$. -/
noncomputable def lpThetaNorm {V E : Type*} [NormedAddCommGroup E]
    (θ : V → ℝ) (p : ℝ≥0∞) (f : V → E) : ℝ :=
  let _ : MeasurableSpace V := ⊤
  let _ := @DiscreteMeasurableSpace.toMeasurableSingletonClass V ⊤ inferInstance
  MeasureTheory.lpNorm f p (thetaMeasure θ)

lemma lpThetaNorm_def {V E : Type*} [NormedAddCommGroup E] (θ : V → ℝ) (p : ℝ≥0∞) (f : V → E) :
    lpThetaNorm θ p f =
      let _ : MeasurableSpace V := ⊤
      MeasureTheory.lpNorm f p (thetaMeasure θ) := rfl

section BasicLp

variable {V E : Type*} [NormedAddCommGroup E] {θ : V → ℝ} {p : ℝ≥0∞} {f g : V → E}

@[simp]
lemma lpThetaNorm_nonneg (θ : V → ℝ) (p : ℝ≥0∞) (f : V → E) : 0 ≤ lpThetaNorm θ p f := by
  let _ : MeasurableSpace V := ⊤
  rw [lpThetaNorm_def]; dsimp only
  exact MeasureTheory.lpNorm_nonneg

@[simp]
lemma inLpTheta_zero (θ : V → ℝ) (p : ℝ≥0∞) : InLpTheta θ p (0 : V → E) := by
  let _ : MeasurableSpace V := ⊤
  rw [inLpTheta_def]; dsimp only
  exact MeasureTheory.MemLp.zero

@[simp, grind =]
lemma lpThetaNorm_zero (θ : V → ℝ) (p : ℝ≥0∞) : lpThetaNorm θ p (0 : V → E) = 0 := by
  let _ : MeasurableSpace V := ⊤
  rw [lpThetaNorm_def]; dsimp only
  exact MeasureTheory.lpNorm_zero p (thetaMeasure θ)

lemma inLpTheta_neg (hf : InLpTheta θ p f) : InLpTheta θ p (-f) := by
  let _ : MeasurableSpace V := ⊤
  rw [inLpTheta_def] at hf ⊢; dsimp only at hf ⊢
  exact hf.neg

@[simp, grind =]
lemma lpThetaNorm_neg (θ : V → ℝ) (p : ℝ≥0∞) (f : V → E) :
    lpThetaNorm θ p (-f) = lpThetaNorm θ p f := by
  let _ : MeasurableSpace V := ⊤
  rw [lpThetaNorm_def, lpThetaNorm_def]; dsimp only
  exact MeasureTheory.lpNorm_neg f p (thetaMeasure θ)

lemma inLpTheta_add (hf : InLpTheta θ p f) (hg : InLpTheta θ p g) : InLpTheta θ p (f + g) := by
  let _ : MeasurableSpace V := ⊤
  rw [inLpTheta_def] at hf hg ⊢; dsimp only at hf hg ⊢
  exact hf.add hg

lemma inLpTheta_sub (hf : InLpTheta θ p f) (hg : InLpTheta θ p g) : InLpTheta θ p (f - g) := by
  let _ : MeasurableSpace V := ⊤
  rw [inLpTheta_def] at hf hg ⊢; dsimp only at hf hg ⊢
  exact hf.sub hg

lemma inLpTheta_const_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (c : 𝕜) (hf : InLpTheta θ p f) : InLpTheta θ p (c • f) := by
  let _ : MeasurableSpace V := ⊤
  rw [inLpTheta_def] at hf ⊢; dsimp only at hf ⊢
  exact hf.const_smul c

lemma lpThetaNorm_const_smul {𝕜 : Type*} [NormedField 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (θ : V → ℝ) (p : ℝ≥0∞) (c : 𝕜) (f : V → E) :
    lpThetaNorm θ p (c • f) = ‖c‖ * lpThetaNorm θ p f := by
  let _ : MeasurableSpace V := ⊤
  rw [lpThetaNorm_def, lpThetaNorm_def]; dsimp only
  rw [MeasureTheory.lpNorm_const_smul]
  rfl

lemma lpThetaNorm_add_le (hp : 1 ≤ p) (hf : InLpTheta θ p f) :
    lpThetaNorm θ p (f + g) ≤ lpThetaNorm θ p f + lpThetaNorm θ p g := by
  let _ : MeasurableSpace V := ⊤
  rw [inLpTheta_def] at hf; dsimp only at hf
  rw [lpThetaNorm_def, lpThetaNorm_def, lpThetaNorm_def]; dsimp only
  exact MeasureTheory.lpNorm_add_le hf hp

lemma lpThetaNorm_sub_le (hp : 1 ≤ p) (hf : InLpTheta θ p f) :
    lpThetaNorm θ p (f - g) ≤ lpThetaNorm θ p f + lpThetaNorm θ p g := by
  let _ : MeasurableSpace V := ⊤
  rw [inLpTheta_def] at hf; dsimp only at hf
  rw [lpThetaNorm_def, lpThetaNorm_def, lpThetaNorm_def]; dsimp only
  exact MeasureTheory.lpNorm_sub_le hf hp

lemma inLpTheta_mono_real [Countable V] {g : V → ℝ} (hg : InLpTheta θ p g)
    (h : ∀ x, ‖f x‖ ≤ g x) : InLpTheta θ p f := by
  let _ : MeasurableSpace V := ⊤
  have hms : MeasurableSingletonClass V :=
    @DiscreteMeasurableSpace.toMeasurableSingletonClass V ⊤ inferInstance
  rw [inLpTheta_def] at hg ⊢; dsimp only at hg ⊢
  exact hg.of_le MeasureTheory.AEStronglyMeasurable.of_discrete
    (Filter.Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using (h x).trans (le_abs_self (g x)))

lemma lpThetaNorm_mono_real {g : V → ℝ} (hg : InLpTheta θ p g)
    (h : ∀ x, ‖f x‖ ≤ g x) : lpThetaNorm θ p f ≤ lpThetaNorm θ p g := by
  let _ : MeasurableSpace V := ⊤
  rw [inLpTheta_def] at hg; dsimp only at hg
  rw [lpThetaNorm_def, lpThetaNorm_def]; dsimp only
  exact MeasureTheory.lpNorm_mono_real hg h

end BasicLp

private lemma summable_nonneg_iff_tsum_ofReal_ne_top {V : Type*} {a : V → ℝ}
    (ha : ∀ x, 0 ≤ a x) : Summable a ↔ (∑' x : V, ENNReal.ofReal (a x)) ≠ ⊤ := by
  let b : V → ℝ≥0 := fun x ↦ ⟨a x, ha x⟩
  have hb_ofReal : (fun x ↦ ENNReal.ofReal (a x)) = fun x ↦ (b x : ℝ≥0∞) :=
    funext fun x ↦ by rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rw [hb_ofReal, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  exact Iff.rfl

section LpCharacterizations

variable {V E : Type*} [Countable V] [NormedAddCommGroup E]

private lemma eLpNorm_thetaMeasure_eq_tsum {θ : V → ℝ} (hθ : ∀ x, 0 ≤ θ x) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (f : V → E) :
    (let _ : MeasurableSpace V := ⊤; MeasureTheory.eLpNorm f p (thetaMeasure θ)) =
      (∑' x : V, ENNReal.ofReal (‖f x‖ ^ p.toReal * θ x)) ^ (1 / p.toReal) := by
  let _ : MeasurableSpace V := ⊤
  have hms : MeasurableSingletonClass V :=
    @DiscreteMeasurableSpace.toMeasurableSingletonClass V ⊤ inferInstance
  have hmeas : MeasureTheory.AEStronglyMeasurable f (thetaMeasure θ) :=
    MeasureTheory.AEStronglyMeasurable.of_discrete
  dsimp only
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas, lintegral_thetaMeasure]
  congr 1
  refine tsum_congr fun x ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (hθ x), mul_comm (θ x)]

/-- Characterization of $L^p(\theta)$ membership for $0 < p < \infty$ via summability of
$\|f(x)\|^p \theta(x)$. -/
theorem inLpTheta_iff_summable {θ : V → ℝ} (hθ : ∀ x, 0 ≤ θ x) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (f : V → E) :
    InLpTheta θ p f ↔ Summable (fun x : V ↦ ‖f x‖ ^ p.toReal * θ x) := by
  let _ : MeasurableSpace V := ⊤
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [inLpTheta_def]; dsimp only
  rw [MeasureTheory.memLp_iff, eLpNorm_thetaMeasure_eq_tsum hθ hp0 hp_top,
    ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp_pos), lt_top_iff_ne_top,
    ← summable_nonneg_iff_tsum_ofReal_ne_top fun x ↦ mul_nonneg (by positivity) (hθ x)]

/-- Series formula for $\|f\|_{p, \theta}$ when $0 < p < \infty$. -/
theorem lpThetaNorm_eq_tsum_rpow {θ : V → ℝ} (hθ : ∀ x, 0 ≤ θ x) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (f : V → E) :
    lpThetaNorm θ p f = (∑' x : V, ‖f x‖ ^ p.toReal * θ x) ^ (1 / p.toReal) := by
  let _ : MeasurableSpace V := ⊤
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [lpThetaNorm_def]; dsimp only
  rw [MeasureTheory.lpNorm, eLpNorm_thetaMeasure_eq_tsum hθ hp0 hp_top, ← ENNReal.toReal_rpow]
  by_cases hs : Summable (fun x : V ↦ ‖f x‖ ^ p.toReal * θ x)
  · have hnn : ∀ x : V, 0 ≤ ‖f x‖ ^ p.toReal * θ x := fun x ↦ mul_nonneg (by positivity) (hθ x)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs, ENNReal.toReal_ofReal (tsum_nonneg hnn)]
  · have htop : (∑' x : V, ENNReal.ofReal (‖f x‖ ^ p.toReal * θ x)) = ⊤ := by
      by_contra hne
      exact hs ((summable_nonneg_iff_tsum_ofReal_ne_top
        fun x ↦ mul_nonneg (by positivity) (hθ x)).mpr hne)
    rw [htop, tsum_eq_zero_of_not_summable hs, ENNReal.toReal_top,
      Real.zero_rpow (one_div_pos.mpr hp_pos).ne']

/-- Membership in $L^1(\theta)$ is equivalent to summability of $\|f(x)\|\,\theta(x)$. -/
theorem inLpTheta_one_iff {θ : V → ℝ} (hθ : ∀ x, 0 ≤ θ x) (f : V → E) :
    InLpTheta θ 1 f ↔ Summable (fun x : V ↦ ‖f x‖ * θ x) := by
  simpa using inLpTheta_iff_summable hθ one_ne_zero ENNReal.one_ne_top f

/-- The $L^1(\theta)$ norm equals $\sum_{x \in V} \|f(x)\|\,\theta(x)$. -/
theorem lpThetaNorm_one_eq_tsum {θ : V → ℝ} (hθ : ∀ x, 0 ≤ θ x) (f : V → E) :
    lpThetaNorm θ 1 f = ∑' x : V, ‖f x‖ * θ x := by
  simpa using lpThetaNorm_eq_tsum_rpow hθ one_ne_zero ENNReal.one_ne_top f

/-- Membership in $L^2(\theta)$ is equivalent to summability of $\|f(x)\|^2 \theta(x)$. -/
theorem inLpTheta_two_iff {θ : V → ℝ} (hθ : ∀ x, 0 ≤ θ x) (f : V → E) :
    InLpTheta θ 2 f ↔ Summable (fun x : V ↦ ‖f x‖ ^ 2 * θ x) := by
  simpa using inLpTheta_iff_summable (p := 2) hθ (by norm_num) (by simp) f

/-- The squared $L^2(\theta)$ norm equals $\sum_{x \in V} \|f(x)\|^2 \theta(x)$. -/
theorem lpThetaNorm_two_sq_eq_tsum {θ : V → ℝ} (hθ : ∀ x, 0 ≤ θ x) (f : V → E) :
    lpThetaNorm θ 2 f ^ 2 = ∑' x : V, ‖f x‖ ^ 2 * θ x := by
  have h := lpThetaNorm_eq_tsum_rpow (p := 2) hθ (by norm_num) (by simp) f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div] at h
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hθ x))]
  norm_num

private lemma eLpNorm_top_thetaMeasure_eq_iSup {θ : V → ℝ} (hθ : ∀ x, 0 < θ x) (f : V → E) :
    (let _ : MeasurableSpace V := ⊤; MeasureTheory.eLpNorm f ∞ (thetaMeasure θ)) =
      ⨆ x : V, ENNReal.ofReal ‖f x‖ := by
  let _ : MeasurableSpace V := ⊤
  have hms : MeasurableSingletonClass V :=
    @DiscreteMeasurableSpace.toMeasurableSingletonClass V ⊤ inferInstance
  have hmeas : MeasureTheory.AEStronglyMeasurable f (thetaMeasure θ) :=
    MeasureTheory.AEStronglyMeasurable.of_discrete
  dsimp only
  rw [MeasureTheory.eLpNorm_exponent_top hmeas,
    MeasureTheory.eLpNormEssSup_eq_iSup (thetaMeasure_singleton_ne_zero hθ)]
  simp only [ofReal_norm]

/-- Membership in $L^\infty(\theta)$ (for $\theta > 0$) is equivalent to uniform boundedness of
$x \mapsto \|f(x)\|$. -/
theorem inLpTheta_top_iff {θ : V → ℝ} (hθ : ∀ x, 0 < θ x) (f : V → E) :
    InLpTheta θ ∞ f ↔ BddAbove (Set.range fun x : V ↦ ‖f x‖) := by
  let _ : MeasurableSpace V := ⊤
  rw [inLpTheta_def]; dsimp only
  rw [MeasureTheory.memLp_iff, eLpNorm_top_thetaMeasure_eq_iSup hθ]
  constructor
  · intro hlt
    refine ⟨(⨆ x : V, ENNReal.ofReal ‖f x‖).toReal, ?_⟩
    rintro _ ⟨x, rfl⟩
    calc ‖f x‖ = (ENNReal.ofReal ‖f x‖).toReal := (ENNReal.toReal_ofReal (norm_nonneg _)).symm
      _ ≤ (⨆ y : V, ENNReal.ofReal ‖f y‖).toReal :=
        ENNReal.toReal_mono hlt.ne (le_iSup (fun y : V ↦ ENNReal.ofReal ‖f y‖) x)
  · rintro ⟨C, hC⟩
    exact (iSup_le fun x ↦ ENNReal.ofReal_le_ofReal (hC ⟨x, rfl⟩)).trans_lt ENNReal.ofReal_lt_top

/-- The $L^\infty(\theta)$ norm equals $\sup_{x \in V} \|f(x)\|$ when $\theta > 0$. -/
theorem lpThetaNorm_top_eq_sSup {θ : V → ℝ} (hθ : ∀ x, 0 < θ x) (f : V → E) :
    lpThetaNorm θ ∞ f = sSup (Set.range fun x : V ↦ ‖f x‖) := by
  let _ : MeasurableSpace V := ⊤
  rw [lpThetaNorm_def]; dsimp only
  rw [MeasureTheory.lpNorm, eLpNorm_top_thetaMeasure_eq_iSup hθ]
  by_cases hbdd : BddAbove (Set.range fun x : V ↦ ‖f x‖)
  · rcases isEmpty_or_nonempty V with hV | hV
    · rw [Set.range_eq_empty, Real.sSup_empty]; simp
    · have hne : (Set.range fun x : V ↦ ‖f x‖).Nonempty := Set.range_nonempty _
      have hs_nn : 0 ≤ sSup (Set.range fun x : V ↦ ‖f x‖) :=
        (norm_nonneg (f hV.some)).trans (le_csSup hbdd ⟨hV.some, rfl⟩)
      have h_eq : (⨆ x : V, ENNReal.ofReal ‖f x‖) =
          ENNReal.ofReal (sSup (Set.range fun x : V ↦ ‖f x‖)) := by
        refine le_antisymm (iSup_le fun x ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨x, rfl⟩)) ?_
        obtain ⟨C, hC⟩ := hbdd
        have hlt : (⨆ x : V, ENNReal.ofReal ‖f x‖) < ⊤ :=
          (iSup_le fun x ↦ ENNReal.ofReal_le_ofReal (hC ⟨x, rfl⟩)).trans_lt ENNReal.ofReal_lt_top
        rw [← ENNReal.ofReal_toReal hlt.ne]
        refine ENNReal.ofReal_le_ofReal (csSup_le hne ?_)
        rintro _ ⟨x, rfl⟩
        exact (ENNReal.toReal_ofReal (norm_nonneg _)).symm.trans_le
          (ENNReal.toReal_mono hlt.ne (le_iSup (fun y : V ↦ ENNReal.ofReal ‖f y‖) x))
      rw [h_eq, ENNReal.toReal_ofReal hs_nn]
  · have htop : (⨆ x : V, ENNReal.ofReal ‖f x‖) = ⊤ := by
      by_contra hne
      exact hbdd ⟨(⨆ x : V, ENNReal.ofReal ‖f x‖).toReal, by
        rintro _ ⟨x, rfl⟩
        exact (ENNReal.toReal_ofReal (norm_nonneg _)).symm.trans_le
          (ENNReal.toReal_mono hne (le_iSup (fun y : V ↦ ENNReal.ofReal ‖f y‖) x))⟩
    rw [htop, ENNReal.toReal_top, Real.sSup_of_not_bddAbove hbdd]

/-- If $\|f(x)\| \le C$ for all $x \in V$ with $0 \le C$, then $\|f\|_{\infty, \theta} \le C$. -/
theorem lpThetaNorm_top_le {θ : V → ℝ} (hθ : ∀ x, 0 < θ x) {f : V → E} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : V, ‖f x‖ ≤ C) : lpThetaNorm θ ∞ f ≤ C := by
  rw [lpThetaNorm_top_eq_sSup hθ]
  refine Real.sSup_le ?_ hC
  rintro _ ⟨x, rfl⟩
  exact hf x

/-- Every $f \in L^\infty(\theta)$ satisfies $\|f(x)\| \le \|f\|_{\infty, \theta}$ pointwise. -/
theorem norm_apply_le_lpThetaNorm_top {θ : V → ℝ} (hθ : ∀ x, 0 < θ x) {f : V → E}
    (hf : InLpTheta θ ∞ f) (x : V) : ‖f x‖ ≤ lpThetaNorm θ ∞ f := by
  rw [lpThetaNorm_top_eq_sSup hθ]
  exact le_csSup ((inLpTheta_top_iff hθ f).mp hf) ⟨x, rfl⟩

/-- Any uniformly bounded function $f : V \to E$ belongs to $L^\infty(\theta)$ when
$\theta > 0$. -/
theorem inLpTheta_top_of_bdd {θ : V → ℝ} (hθ : ∀ x, 0 < θ x) {f : V → E} {B : ℝ}
    (hf : ∀ x : V, ‖f x‖ ≤ B) : InLpTheta θ ∞ f :=
  (inLpTheta_top_iff hθ f).mpr ⟨B, by rintro _ ⟨x, rfl⟩; exact hf x⟩

end LpCharacterizations

section Holder

/-- Hölder's inequality in $L^p(\theta)$: for conjugate exponents $p, q \in [1, \infty]$, if
$f \in L^p(\theta)$ and $g \in L^q(\theta)$, then $x \mapsto \|f(x)\|\,\|g(x)\|$ lies in
$L^1(\theta)$ with $\|(\|f\|\,\|g\|)\|_{1, \theta} \le \|f\|_{p, \theta}\,\|g\|_{q, \theta}$. -/
theorem lpTheta_holder {V E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {θ : V → ℝ} {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] {f : V → E} {g : V → F}
    (hf : InLpTheta θ p f) (hg : InLpTheta θ q g) :
    InLpTheta θ 1 (fun x ↦ ‖f x‖ * ‖g x‖) ∧
      lpThetaNorm θ 1 (fun x ↦ ‖f x‖ * ‖g x‖) ≤ lpThetaNorm θ p f * lpThetaNorm θ q g := by
  let _ : MeasurableSpace V := ⊤
  rw [inLpTheta_def] at hf hg ⊢; dsimp only at hf hg ⊢
  rw [lpThetaNorm_def, lpThetaNorm_def, lpThetaNorm_def]; dsimp only
  have hf_norm : MeasureTheory.MemLp (fun x ↦ ‖f x‖) p (thetaMeasure θ) := hf.norm
  have hg_norm : MeasureTheory.MemLp (fun x ↦ ‖g x‖) q (thetaMeasure θ) := hg.norm
  refine ⟨hf_norm.mul hg_norm, ?_⟩
  simp only [MeasureTheory.lpNorm, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) ?_
  have hmul :
      MeasureTheory.eLpNorm (fun x ↦ ‖f x‖ * ‖g x‖) 1 (thetaMeasure θ) ≤
        MeasureTheory.eLpNorm (fun x ↦ ‖f x‖) p (thetaMeasure θ) *
          MeasureTheory.eLpNorm (fun x ↦ ‖g x‖) q (thetaMeasure θ) :=
    MeasureTheory.eLpNorm_smul_le_mul_eLpNorm hf_norm.aestronglyMeasurable
      hg_norm.aestronglyMeasurable
  refine hmul.trans_eq ?_
  congr 1 <;> [exact MeasureTheory.eLpNorm_norm f hf.aestronglyMeasurable;
    exact MeasureTheory.eLpNorm_norm g hg.aestronglyMeasurable]

variable {V : Type*} [Countable V] {θ : V → ℝ} {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]

/-- Summability of $x \mapsto \|f(x)\|\,\|g(x)\|\,\theta(x)$ for $f \in L^p(\theta)$ and
$g \in L^q(\theta)$. -/
theorem summable_norm_mul_theta_of_holder {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (hθ : ∀ x, 0 ≤ θ x) {f : V → E} {g : V → F}
    (hf : InLpTheta θ p f) (hg : InLpTheta θ q g) :
    Summable (fun x : V ↦ ‖f x‖ * ‖g x‖ * θ x) := by
  have h1 := (inLpTheta_one_iff hθ (fun x ↦ ‖f x‖ * ‖g x‖)).mp (lpTheta_holder hf hg).1
  refine h1.congr fun x ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

/-- Hölder series bound $\sum_{x \in V} \|f(x)\|\,\|g(x)\|\,\theta(x) \le
\|f\|_{p, \theta}\,\|g\|_{q, \theta}$. -/
theorem tsum_norm_mul_theta_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (hθ : ∀ x, 0 ≤ θ x) {f : V → E} {g : V → F}
    (hf : InLpTheta θ p f) (hg : InLpTheta θ q g) :
    (∑' x : V, ‖f x‖ * ‖g x‖ * θ x) ≤ lpThetaNorm θ p f * lpThetaNorm θ q g := by
  have hle := (lpTheta_holder hf hg).2
  rw [lpThetaNorm_one_eq_tsum hθ] at hle
  refine (tsum_congr fun x ↦ ?_).symm.trans_le hle
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

/-- Summability of $x \mapsto f(x)\,g(x)\,\theta(x)$ for real-valued $f \in L^p(\theta)$ and
$g \in L^q(\theta)$. -/
theorem summable_mul_theta_of_holder (hθ : ∀ x, 0 ≤ θ x) {f g : V → ℝ}
    (hf : InLpTheta θ p f) (hg : InLpTheta θ q g) :
    Summable (fun x : V ↦ f x * g x * θ x) := by
  refine Summable.of_norm ((summable_norm_mul_theta_of_holder hθ hf hg).congr fun x ↦ ?_)
  simp [Real.norm_eq_abs, abs_of_nonneg (hθ x)]

/-- Hölder bound $\sum_{x \in V} |f(x)\,g(x)|\,\theta(x) \le
\|f\|_{p, \theta}\,\|g\|_{q, \theta}$ for real-valued functions. -/
theorem tsum_abs_mul_theta_le (hθ : ∀ x, 0 ≤ θ x) {f g : V → ℝ}
    (hf : InLpTheta θ p f) (hg : InLpTheta θ q g) :
    (∑' x : V, |f x * g x| * θ x) ≤ lpThetaNorm θ p f * lpThetaNorm θ q g := by
  refine (tsum_congr fun x ↦ ?_).symm.trans_le (tsum_norm_mul_theta_le hθ hf hg)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]

/-- Absolute value bound $|\sum_{x \in V} f(x)\,g(x)\,\theta(x)| \le
\|f\|_{p, \theta}\,\|g\|_{q, \theta}$ for real-valued functions. -/
theorem abs_tsum_mul_theta_le (hθ : ∀ x, 0 ≤ θ x) {f g : V → ℝ}
    (hf : InLpTheta θ p f) (hg : InLpTheta θ q g) :
    |∑' x : V, f x * g x * θ x| ≤ lpThetaNorm θ p f * lpThetaNorm θ q g := by
  have hsum : Summable (fun x : V ↦ ‖f x * g x * θ x‖) :=
    (summable_norm_mul_theta_of_holder hθ hf hg).congr fun x ↦ by
      simp [Real.norm_eq_abs, abs_of_nonneg (hθ x)]
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  calc ∑' x : V, ‖f x * g x * θ x‖ = ∑' x : V, |f x * g x| * θ x :=
        tsum_congr fun x ↦ by simp [Real.norm_eq_abs, abs_of_nonneg (hθ x)]
    _ ≤ lpThetaNorm θ p f * lpThetaNorm θ q g := tsum_abs_mul_theta_le hθ hf hg

end Holder

/-! ### Real and Complex $L^2(\theta)$ Inner Products -/

section RealInner

variable {V : Type*} (θ : V → ℝ)

/-- The real $L^2(\theta)$ inner product $\langle f, g \rangle_\theta =
\sum_{x \in V} f(x)\,g(x)\,\theta(x)$. -/
noncomputable def thetaInner (f g : V → ℝ) : ℝ := ∑' x : V, f x * g x * θ x

lemma thetaInner_def (f g : V → ℝ) : thetaInner θ f g = ∑' x : V, f x * g x * θ x := rfl

@[simp, grind =]
lemma thetaInner_zero_left (g : V → ℝ) : thetaInner θ 0 g = 0 := by simp [thetaInner_def]

@[simp, grind =]
lemma thetaInner_zero_right (f : V → ℝ) : thetaInner θ f 0 = 0 := by simp [thetaInner_def]

lemma thetaInner_comm (f g : V → ℝ) : thetaInner θ f g = thetaInner θ g f := by
  rw [thetaInner_def, thetaInner_def]; exact tsum_congr fun _ ↦ by ring

lemma thetaInner_neg_left (f g : V → ℝ) : thetaInner θ (-f) g = -thetaInner θ f g := by
  rw [thetaInner_def, thetaInner_def, ← tsum_neg]
  exact tsum_congr fun _ ↦ by simp only [Pi.neg_apply]; ring

lemma thetaInner_neg_right (f g : V → ℝ) : thetaInner θ f (-g) = -thetaInner θ f g := by
  rw [thetaInner_comm, thetaInner_neg_left, thetaInner_comm]

lemma thetaInner_smul_left (c : ℝ) (f g : V → ℝ) :
    thetaInner θ (c • f) g = c * thetaInner θ f g := by
  rw [thetaInner_def, thetaInner_def, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma thetaInner_smul_right (c : ℝ) (f g : V → ℝ) :
    thetaInner θ f (c • g) = c * thetaInner θ f g := by
  rw [thetaInner_comm, thetaInner_smul_left, thetaInner_comm]

variable {θ}

lemma thetaInner_add_left [Countable V] (hθ : ∀ x, 0 ≤ θ x) {f₁ f₂ g : V → ℝ}
    (hf₁ : InLpTheta θ 2 f₁) (hf₂ : InLpTheta θ 2 f₂) (hg : InLpTheta θ 2 g) :
    thetaInner θ (f₁ + f₂) g = thetaInner θ f₁ g + thetaInner θ f₂ g := by
  rw [thetaInner_def, thetaInner_def, thetaInner_def,
    ← (summable_mul_theta_of_holder hθ hf₁ hg).tsum_add (summable_mul_theta_of_holder hθ hf₂ hg)]
  exact tsum_congr fun _ ↦ by simp only [Pi.add_apply]; ring

lemma thetaInner_add_right [Countable V] (hθ : ∀ x, 0 ≤ θ x) {f g₁ g₂ : V → ℝ}
    (hf : InLpTheta θ 2 f) (hg₁ : InLpTheta θ 2 g₁) (hg₂ : InLpTheta θ 2 g₂) :
    thetaInner θ f (g₁ + g₂) = thetaInner θ f g₁ + thetaInner θ f g₂ := by
  rw [thetaInner_comm, thetaInner_add_left hθ hg₁ hg₂ hf, thetaInner_comm θ g₁,
    thetaInner_comm θ g₂]

lemma thetaInner_sub_left [Countable V] (hθ : ∀ x, 0 ≤ θ x) {f₁ f₂ g : V → ℝ}
    (hf₁ : InLpTheta θ 2 f₁) (hf₂ : InLpTheta θ 2 f₂) (hg : InLpTheta θ 2 g) :
    thetaInner θ (f₁ - f₂) g = thetaInner θ f₁ g - thetaInner θ f₂ g := by
  rw [sub_eq_add_neg, thetaInner_add_left hθ hf₁ (inLpTheta_neg hf₂) hg, thetaInner_neg_left,
    sub_eq_add_neg]

lemma thetaInner_sub_right [Countable V] (hθ : ∀ x, 0 ≤ θ x) {f g₁ g₂ : V → ℝ}
    (hf : InLpTheta θ 2 f) (hg₁ : InLpTheta θ 2 g₁) (hg₂ : InLpTheta θ 2 g₂) :
    thetaInner θ f (g₁ - g₂) = thetaInner θ f g₁ - thetaInner θ f g₂ := by
  rw [thetaInner_comm, thetaInner_sub_left hθ hg₁ hg₂ hf, thetaInner_comm θ g₁,
    thetaInner_comm θ g₂]

lemma thetaInner_self_nonneg (hθ : ∀ x, 0 ≤ θ x) (f : V → ℝ) : 0 ≤ thetaInner θ f f := by
  rw [thetaInner_def]; exact tsum_nonneg fun x ↦ mul_nonneg (mul_self_nonneg (f x)) (hθ x)

lemma thetaInner_self_eq_lpThetaNorm_sq [Countable V] (hθ : ∀ x, 0 ≤ θ x) (f : V → ℝ) :
    thetaInner θ f f = lpThetaNorm θ 2 f ^ 2 := by
  rw [thetaInner_def, lpThetaNorm_two_sq_eq_tsum hθ]
  exact tsum_congr fun x ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

/-- Cauchy–Schwarz inequality for the real $L^2(\theta)$ inner product. -/
theorem abs_thetaInner_le [Countable V] (hθ : ∀ x, 0 ≤ θ x) {f g : V → ℝ}
    (hf : InLpTheta θ 2 f) (hg : InLpTheta θ 2 g) :
    |thetaInner θ f g| ≤ lpThetaNorm θ 2 f * lpThetaNorm θ 2 g := by
  rw [thetaInner_def]; exact abs_tsum_mul_theta_le hθ hf hg

end RealInner

section ComplexInner

variable {V : Type*} (θ : V → ℝ)

/-- The complex $L^2(\theta)$ inner product $\langle f, g \rangle_\theta =
\sum_{x \in V} f(x)\,\overline{g(x)}\,\theta(x)$. -/
noncomputable def thetaInnerC (f g : V → ℂ) : ℂ :=
  ∑' x : V, f x * starRingEnd ℂ (g x) * (θ x : ℂ)

lemma thetaInnerC_def (f g : V → ℂ) :
    thetaInnerC θ f g = ∑' x : V, f x * starRingEnd ℂ (g x) * (θ x : ℂ) := rfl

@[simp, grind =]
lemma thetaInnerC_zero_left (g : V → ℂ) : thetaInnerC θ 0 g = 0 := by simp [thetaInnerC_def]

@[simp, grind =]
lemma thetaInnerC_zero_right (f : V → ℂ) : thetaInnerC θ f 0 = 0 := by simp [thetaInnerC_def]

lemma thetaInnerC_conj_symm (f g : V → ℂ) :
    starRingEnd ℂ (thetaInnerC θ f g) = thetaInnerC θ g f := by
  rw [thetaInnerC_def, thetaInnerC_def, Complex.conj_tsum]
  refine tsum_congr fun x ↦ ?_
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
  ring

lemma thetaInnerC_neg_left (f g : V → ℂ) : thetaInnerC θ (-f) g = -thetaInnerC θ f g := by
  rw [thetaInnerC_def, thetaInnerC_def, ← tsum_neg]
  exact tsum_congr fun _ ↦ by simp only [Pi.neg_apply]; ring

lemma thetaInnerC_neg_right (f g : V → ℂ) : thetaInnerC θ f (-g) = -thetaInnerC θ f g := by
  rw [thetaInnerC_def, thetaInnerC_def, ← tsum_neg]
  exact tsum_congr fun _ ↦ by simp only [Pi.neg_apply, map_neg]; ring

lemma thetaInnerC_smul_left (c : ℂ) (f g : V → ℂ) :
    thetaInnerC θ (c • f) g = c * thetaInnerC θ f g := by
  rw [thetaInnerC_def, thetaInnerC_def, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma thetaInnerC_smul_right (c : ℂ) (f g : V → ℂ) :
    thetaInnerC θ f (c • g) = starRingEnd ℂ c * thetaInnerC θ f g := by
  rw [thetaInnerC_def, thetaInnerC_def, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring

variable {θ}

private lemma summable_complex_theta_inner [Countable V] (hθ : ∀ x, 0 ≤ θ x) {f g : V → ℂ}
    (hf : InLpTheta θ 2 f) (hg : InLpTheta θ 2 g) :
    Summable (fun x : V ↦ f x * starRingEnd ℂ (g x) * (θ x : ℂ)) := by
  refine Summable.of_norm ((summable_norm_mul_theta_of_holder hθ hf hg).congr fun x ↦ ?_)
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hθ x)]

lemma thetaInnerC_add_left [Countable V] (hθ : ∀ x, 0 ≤ θ x) {f₁ f₂ g : V → ℂ}
    (hf₁ : InLpTheta θ 2 f₁) (hf₂ : InLpTheta θ 2 f₂) (hg : InLpTheta θ 2 g) :
    thetaInnerC θ (f₁ + f₂) g = thetaInnerC θ f₁ g + thetaInnerC θ f₂ g := by
  rw [thetaInnerC_def, thetaInnerC_def, thetaInnerC_def,
    ← (summable_complex_theta_inner hθ hf₁ hg).tsum_add
      (summable_complex_theta_inner hθ hf₂ hg)]
  exact tsum_congr fun _ ↦ by simp only [Pi.add_apply]; ring

lemma thetaInnerC_add_right [Countable V] (hθ : ∀ x, 0 ≤ θ x) {f g₁ g₂ : V → ℂ}
    (hf : InLpTheta θ 2 f) (hg₁ : InLpTheta θ 2 g₁) (hg₂ : InLpTheta θ 2 g₂) :
    thetaInnerC θ f (g₁ + g₂) = thetaInnerC θ f g₁ + thetaInnerC θ f g₂ := by
  rw [thetaInnerC_def, thetaInnerC_def, thetaInnerC_def,
    ← (summable_complex_theta_inner hθ hf hg₁).tsum_add
      (summable_complex_theta_inner hθ hf hg₂)]
  exact tsum_congr fun _ ↦ by simp only [Pi.add_apply, map_add]; ring

lemma thetaInnerC_sub_left [Countable V] (hθ : ∀ x, 0 ≤ θ x) {f₁ f₂ g : V → ℂ}
    (hf₁ : InLpTheta θ 2 f₁) (hf₂ : InLpTheta θ 2 f₂) (hg : InLpTheta θ 2 g) :
    thetaInnerC θ (f₁ - f₂) g = thetaInnerC θ f₁ g - thetaInnerC θ f₂ g := by
  rw [sub_eq_add_neg, thetaInnerC_add_left hθ hf₁ (inLpTheta_neg hf₂) hg, thetaInnerC_neg_left,
    sub_eq_add_neg]

lemma thetaInnerC_sub_right [Countable V] (hθ : ∀ x, 0 ≤ θ x) {f g₁ g₂ : V → ℂ}
    (hf : InLpTheta θ 2 f) (hg₁ : InLpTheta θ 2 g₁) (hg₂ : InLpTheta θ 2 g₂) :
    thetaInnerC θ f (g₁ - g₂) = thetaInnerC θ f g₁ - thetaInnerC θ f g₂ := by
  rw [sub_eq_add_neg, thetaInnerC_add_right hθ hf hg₁ (inLpTheta_neg hg₂), thetaInnerC_neg_right,
    sub_eq_add_neg]

lemma thetaInnerC_self_eq_lpThetaNorm_sq [Countable V] (hθ : ∀ x, 0 ≤ θ x) (f : V → ℂ) :
    thetaInnerC θ f f = ((lpThetaNorm θ 2 f ^ 2 : ℝ) : ℂ) := by
  rw [thetaInnerC_def, lpThetaNorm_two_sq_eq_tsum hθ]
  have heq : (fun x : V ↦ f x * starRingEnd ℂ (f x) * (θ x : ℂ)) =
      fun x : V ↦ ((‖f x‖ ^ 2 * θ x : ℝ) : ℂ) := by
    ext x; rw [Complex.mul_conj']; push_cast; rfl
  rw [heq, Complex.ofReal_tsum]

/-- Cauchy–Schwarz inequality for the complex $L^2(\theta)$ inner product. -/
theorem norm_thetaInnerC_le [Countable V] (hθ : ∀ x, 0 ≤ θ x) {f g : V → ℂ}
    (hf : InLpTheta θ 2 f) (hg : InLpTheta θ 2 g) :
    ‖thetaInnerC θ f g‖ ≤ lpThetaNorm θ 2 f * lpThetaNorm θ 2 g := by
  rw [thetaInnerC_def]
  have hsum : Summable (fun x : V ↦ ‖f x * starRingEnd ℂ (g x) * (θ x : ℂ)‖) := by
    refine (summable_norm_mul_theta_of_holder hθ hf hg).congr fun x ↦ ?_
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hθ x)]
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  calc ∑' x : V, ‖f x * starRingEnd ℂ (g x) * (θ x : ℂ)‖
      = ∑' x : V, ‖f x‖ * ‖g x‖ * θ x := tsum_congr fun x ↦ by
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hθ x)]
    _ ≤ lpThetaNorm θ 2 f * lpThetaNorm θ 2 g := tsum_norm_mul_theta_le hθ hf hg

end ComplexInner

end LpTheta

end Papers.arxiv_2404_11535
