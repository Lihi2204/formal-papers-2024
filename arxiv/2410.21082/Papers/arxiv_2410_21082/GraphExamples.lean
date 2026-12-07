module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Arnau, E. A. Sánchez Pérez, S. Sanjuan,
   "Eccentric $p-$summing Lipschitz operators and integral inequalities on metric spaces and
   graphs", arXiv:2410.21082, https://arxiv.org/abs/2410.21082. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21082.MetricGraphs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
import Papers.arxiv_2410_21082.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Concrete Metric Graph Examples and Integral Domination in Section 4

Formalization of the three concrete graph examples and TikZ figures in Section 4 of
R. Arnau, E. A. Sánchez Pérez, and S. Sanjuan,
*Eccentric $p$-summing Lipschitz operators and integral inequalities on metric spaces and graphs*,
`arXiv:2410.21082v1`.

## Main declarations

* `Papers.arxiv_2410_21082.ConvergentSeqVertex`,
  `Papers.arxiv_2410_21082.convergentSeqGraph`,
  `Papers.arxiv_2410_21082.weightedPShortestPathDist_convergentSeqGraph_eq`, and
  `Papers.arxiv_2410_21082.compactSpace_convergentSeqVertex`: Example `exfin1` / Figure
  `fig:grfini1` (`arXiv:2410.21082v1`, lines 536–563), the convergent sequence $(1 - 1/2^i)_i$
  with limit vertex $s = 1$, proving $q_1(u, v) = |u - v|$ and compactness.
* `Papers.arxiv_2410_21082.TwoWingVertex`, `Papers.arxiv_2410_21082.twoWingGraph`,
  `Papers.arxiv_2410_21082.twoWingSwap`,
  `Papers.arxiv_2410_21082.twoWing_isMetricallySymmetricOn_spine`, and
  `Papers.arxiv_2410_21082.twoWing_symmetric_functional_eq`: Example and Figure `fig:grfini2`
  (`arXiv:2410.21082v1`, lines 689–737), the two-wing graph with spine $(0, 1 - 1/2^{k+1})$ and
  limit $(0, 1)$, proving metric symmetry of $v_1 = (-1, 0)$ and $v_2 = (1, 0)$ relative to the
  spine and $f(v_1) = f(v_2)$ under spine-supported integral domination.
* `Papers.arxiv_2410_21082.CircleCenterVertex`, `Papers.arxiv_2410_21082.circleCenterGraph`,
  `Papers.arxiv_2410_21082.weightedPShortestPathDist_circleCenterGraph_eq`, and
  `Papers.arxiv_2410_21082.circleCenter_dirac_center_domination`: Example and Figure
  `fig:circlegraph` (`arXiv:2410.21082v1`, lines 740–792), the uncountable unit circle with
  center $v_0$, proving exact shortest-path distances $q_1(\theta_1, \theta_2) =
  \min(d_{\mathbb{S}^1}(\theta_1, \theta_2), 2)$ and $q_1(v_0, \theta) = 1$ (agreeing with the
  arc length whenever the arc length is at most $2$, and taking the $2$-edge shortcut through $v_0$
  otherwise), and proving constancy on the circle plus $|f(v_0) - Q| \le K$ under domination by
  $\delta_{v_0}$.
-/

public section

open scoped ENNReal NNReal
open MeasureTheory

namespace Papers.arxiv_2410_21082

section ConvergentSequenceExample

/-- Vertex set of Example `exfin1` / Figure `fig:grfini1`: `Sum.inl i` represents
$v_i = 1 - 1/2^i$ for $i \in \mathbb{N}$ and `Sum.inr ()` represents the limit vertex $s = 1$. -/
abbrev ConvergentSeqVertex : Type := ℕ ⊕ Unit

/-- Real-line embedding of `ConvergentSeqVertex` sending `Sum.inl i ↦ 1 - (1 / 2)^i` and
`Sum.inr () ↦ 1`. -/
@[expose]
noncomputable def convergentSeqCoord : ConvergentSeqVertex → ℝ
  | Sum.inl i => 1 - (1 / 2 : ℝ) ^ i
  | Sum.inr () => 1

lemma convergentSeqCoord_def (u : ConvergentSeqVertex) :
    convergentSeqCoord u = match u with
      | Sum.inl i => 1 - (1 / 2 : ℝ) ^ i
      | Sum.inr () => 1 := rfl

@[simp, grind =]
lemma convergentSeqCoord_inl (i : ℕ) :
    convergentSeqCoord (Sum.inl i) = 1 - (1 / 2 : ℝ) ^ i := rfl

@[simp, grind =]
lemma convergentSeqCoord_inr :
    convergentSeqCoord (Sum.inr ()) = 1 := rfl

lemma convergentSeqCoord_injective : Function.Injective convergentSeqCoord := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hlt1 : (1 / 2 : ℝ) < 1 := by norm_num
  rintro (i | u) (j | v) h
  · simp only [convergentSeqCoord_inl, sub_right_inj] at h
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd h (pow_lt_pow_right_of_lt_one₀ hhalf hlt1 hij).ne'
    · rfl
    · exact absurd h (pow_lt_pow_right_of_lt_one₀ hhalf hlt1 hji).ne
  · cases v
    exfalso
    simp only [convergentSeqCoord_inl, convergentSeqCoord_inr, sub_eq_self] at h
    exact (pow_pos hhalf i).ne' h
  · cases u
    exfalso
    simp only [convergentSeqCoord_inr, convergentSeqCoord_inl] at h
    linarith [pow_pos hhalf j]
  · cases u; cases v; rfl

/-- Adjacency relation for `convergentSeqGraph`: consecutive sequence vertices `v_i, v_{i+1}` are
adjacent, and the limit vertex `s = Sum.inr ()` is adjacent to every `v_i`. -/
@[expose]
def convergentSeqAdj : ConvergentSeqVertex → ConvergentSeqVertex → Prop
  | Sum.inl i, Sum.inl j => i + 1 = j ∨ j + 1 = i
  | Sum.inl _, Sum.inr () => True
  | Sum.inr (), Sum.inl _ => True
  | Sum.inr (), Sum.inr () => False

/-- The graph of Example `exfin1` / Figure `fig:grfini1`. -/
@[expose]
def convergentSeqGraph : SimpleGraph ConvergentSeqVertex where
  Adj := convergentSeqAdj
  symm := ⟨by
    rintro (i | u) (j | v) <;> simp [convergentSeqAdj]
    omega⟩
  loopless := ⟨by
    rintro (i | u) <;> simp [convergentSeqAdj]⟩

lemma convergentSeqGraph_adj_inl_succ (i : ℕ) :
    convergentSeqGraph.Adj (Sum.inl i) (Sum.inl (i + 1)) :=
  Or.inl rfl

lemma convergentSeqGraph_adj_inl_inr (i : ℕ) :
    convergentSeqGraph.Adj (Sum.inl i) (Sum.inr ()) :=
  trivial

/-- Connectedness of `convergentSeqGraph` (lines 537–539). -/
theorem convergentSeqGraph_connected : convergentSeqGraph.Connected := by
  have hreach : ∀ u : ConvergentSeqVertex, convergentSeqGraph.Reachable (Sum.inr ()) u := by
    rintro (i | u)
    · exact (convergentSeqGraph.adj_symm (convergentSeqGraph_adj_inl_inr i)).reachable
    · cases u; exact SimpleGraph.Reachable.rfl
  exact {
    preconnected := fun u v ↦ (hreach u).symm.trans (hreach v)
    nonempty := ⟨Sum.inr ()⟩
  }

/-- Edge weight `w(u, v) = |convergentSeqCoord u - convergentSeqCoord v|` on
`convergentSeqGraph`. -/
@[expose]
noncomputable def convergentSeqWeight (u v : ConvergentSeqVertex) : ℝ :=
  |convergentSeqCoord u - convergentSeqCoord v|

lemma convergentSeqWeight_def (u v : ConvergentSeqVertex) :
    convergentSeqWeight u v = |convergentSeqCoord u - convergentSeqCoord v| := rfl

lemma convergentSeqWeight_nonneg (u v : ConvergentSeqVertex) : 0 ≤ convergentSeqWeight u v :=
  abs_nonneg _

lemma convergentSeqWeight_symm (u v : ConvergentSeqVertex) :
    convergentSeqWeight u v = convergentSeqWeight v u :=
  abs_sub_comm _ _

private lemma convergentSeq_abs_sub_le_walkLpCost {u v : ConvergentSeqVertex}
    (γ : convergentSeqGraph.Walk u v) :
    |convergentSeqCoord u - convergentSeqCoord v| ≤
      walkLpCost convergentSeqGraph convergentSeqWeight 1 γ := by
  rw [walkLpCost_def, div_one, Real.rpow_one]
  induction γ with
  | nil => simp
  | cons _ q ih =>
    simp only [walkSumPow_cons, Real.rpow_one, convergentSeqWeight_def]
    exact (abs_sub_le _ _ _).trans (add_le_add le_rfl ih)

private lemma convergentSeq_dist_inl_add (i k : ℕ) :
    weightedPShortestPathDist convergentSeqGraph convergentSeqWeight 1
      (Sum.inl i) (Sum.inl (i + k)) ≤ (1 / 2 : ℝ) ^ i - (1 / 2 : ℝ) ^ (i + k) := by
  induction k with
  | zero =>
    rw [add_zero, weightedPShortestPathDist_self convergentSeqGraph convergentSeqWeight_nonneg
      zero_lt_one, sub_self]
  | succ k ih =>
    have hstep : weightedPShortestPathDist convergentSeqGraph convergentSeqWeight 1
        (Sum.inl (i + k)) (Sum.inl (i + (k + 1))) ≤
          (1 / 2 : ℝ) ^ (i + k) - (1 / 2 : ℝ) ^ (i + (k + 1)) := by
      have hadj : convergentSeqGraph.Adj (Sum.inl (i + k)) (Sum.inl (i + (k + 1))) := by
        rw [← add_assoc]
        exact convergentSeqGraph_adj_inl_succ (i + k)
      refine (weightedPShortestPathDist_adj_le convergentSeqGraph convergentSeqWeight_nonneg
        zero_lt_one hadj).trans ?_
      have hle : (1 / 2 : ℝ) ^ (i + (k + 1)) ≤ (1 / 2 : ℝ) ^ (i + k) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      simp only [convergentSeqWeight_def, convergentSeqCoord_inl, sub_sub_sub_cancel_left]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    calc
      weightedPShortestPathDist convergentSeqGraph convergentSeqWeight 1
          (Sum.inl i) (Sum.inl (i + (k + 1)))
          ≤ weightedPShortestPathDist convergentSeqGraph convergentSeqWeight 1
              (Sum.inl i) (Sum.inl (i + k)) +
            weightedPShortestPathDist convergentSeqGraph convergentSeqWeight 1
              (Sum.inl (i + k)) (Sum.inl (i + (k + 1))) :=
        weightedPShortestPathDist_triangle convergentSeqGraph convergentSeqGraph_connected
          convergentSeqWeight_nonneg le_rfl _ _ _
      _ ≤ ((1 / 2 : ℝ) ^ i - (1 / 2 : ℝ) ^ (i + k)) +
            ((1 / 2 : ℝ) ^ (i + k) - (1 / 2 : ℝ) ^ (i + (k + 1))) :=
        add_le_add ih hstep
      _ = (1 / 2 : ℝ) ^ i - (1 / 2 : ℝ) ^ (i + (k + 1)) := by ring

/-- Shortest-path identity for `convergentSeqGraph` (Example `exfin1`, line 539):
$q_1(u, v) = |\mathrm{coord}(u) - \mathrm{coord}(v)|$ for all vertices $u, v$. -/
theorem weightedPShortestPathDist_convergentSeqGraph_eq (u v : ConvergentSeqVertex) :
    weightedPShortestPathDist convergentSeqGraph convergentSeqWeight 1 u v =
      |convergentSeqCoord u - convergentSeqCoord v| := by
  apply le_antisymm
  · rcases u with i | a <;> rcases v with j | b
    · rcases le_total i j with hij | hji
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
        have hle : (1 / 2 : ℝ) ^ (i + k) ≤ (1 / 2 : ℝ) ^ i :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right i k)
        refine (convergentSeq_dist_inl_add i k).trans ?_
        simp only [convergentSeqCoord_inl, sub_sub_sub_cancel_left]
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hji
        have hle : (1 / 2 : ℝ) ^ (j + k) ≤ (1 / 2 : ℝ) ^ j :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right j k)
        rw [weightedPShortestPathDist_comm convergentSeqGraph convergentSeqWeight_symm]
        refine (convergentSeq_dist_inl_add j k).trans ?_
        simp only [convergentSeqCoord_inl, sub_sub_sub_cancel_left]
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    · cases b
      exact weightedPShortestPathDist_adj_le convergentSeqGraph convergentSeqWeight_nonneg
        zero_lt_one (convergentSeqGraph_adj_inl_inr i)
    · cases a
      exact weightedPShortestPathDist_adj_le convergentSeqGraph convergentSeqWeight_nonneg
        zero_lt_one (convergentSeqGraph.adj_symm (convergentSeqGraph_adj_inl_inr j))
    · cases a; cases b
      rw [weightedPShortestPathDist_self convergentSeqGraph convergentSeqWeight_nonneg
        zero_lt_one, sub_self, abs_zero]
  · have hne : Nonempty (convergentSeqGraph.Walk u v) := convergentSeqGraph_connected u v
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨γ, rfl⟩
    exact convergentSeq_abs_sub_le_walkLpCost γ

/-- `MetricSpace` structure on `ConvergentSeqVertex` induced by `convergentSeqCoord`. -/
@[expose, instance_reducible]
noncomputable def convergentSeqMetricSpace : MetricSpace ConvergentSeqVertex :=
  MetricSpace.induced convergentSeqCoord convergentSeqCoord_injective inferInstance

/-- Under `convergentSeqMetricSpace`, `dist u v` coincides with the `1`-shortest-path distance
`q_1(u, v)` on `convergentSeqGraph`. -/
theorem convergentSeqMetricSpace_dist_eq (u v : ConvergentSeqVertex) :
    @dist ConvergentSeqVertex convergentSeqMetricSpace.toDist u v =
      weightedPShortestPathDist convergentSeqGraph convergentSeqWeight 1 u v := by
  rw [weightedPShortestPathDist_convergentSeqGraph_eq]
  rfl

private lemma isBounded_range_convergentSeqCoord :
    Bornology.IsBounded (Set.range convergentSeqCoord) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := 1)).subset ?_
  rintro _ ⟨i | u, rfl⟩
  · simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, convergentSeqCoord_inl]
    have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ i := by positivity
    have h1 : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [abs_of_nonneg (by linarith)]
    linarith
  · cases u; simp [Metric.mem_closedBall]

private lemma isClosed_range_convergentSeqCoord :
    IsClosed (Set.range convergentSeqCoord) := by
  refine isSeqClosed_iff_isClosed.mp fun x L hx hL ↦ ?_
  by_cases hL1 : L = 1
  · exact ⟨Sum.inr (), hL1.symm⟩
  · have hpos : 0 < |L - 1| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hL1))
    have htend : Filter.Tendsto (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (|L - 1| / 2) hpos
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hL (|L - 1| / 2) hpos
    let F : Set ℝ := (Finset.range N).image (fun i ↦ 1 - (1 / 2 : ℝ) ^ i)
    have hF_closed : IsClosed F := (Finset.finite_toSet _).isClosed
    have hsub : ∀ n ≥ M, x n ∈ F := by
      intro n hn
      obtain ⟨u, hu⟩ := hx n
      rcases u with i | a
      · have hdist : |x n - L| < |L - 1| / 2 := by
          simpa [Real.dist_eq] using hM n hn
        have hi_lt : i < N := by
          by_contra hi_ge
          push Not at hi_ge
          have hpow : (1 / 2 : ℝ) ^ i < |L - 1| / 2 := by
            have hNi := hN i hi_ge
            rw [Real.dist_eq, sub_zero,
              abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) i)] at hNi
            exact hNi
          have htri : |L - 1| ≤ |x n - L| + |x n - 1| := by
            have heq : L - 1 = -(x n - L) + (x n - 1) := by ring
            rw [heq]
            exact (abs_add_le _ _).trans (by rw [abs_neg])
          have hxn1 : |x n - 1| = (1 / 2 : ℝ) ^ i := by
            rw [← hu, convergentSeqCoord_inl]
            simp
          linarith
        simp only [F, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
        exact ⟨i, hi_lt, by simpa [convergentSeqCoord_inl] using hu⟩
      · cases a
        exfalso
        have hdist : |1 - L| < |L - 1| / 2 := by
          have h := hM n hn
          rw [← hu, convergentSeqCoord_inr, Real.dist_eq] at h
          exact h
        rw [abs_sub_comm] at hdist
        linarith
    have hL_in_F : L ∈ F :=
      hF_closed.mem_of_tendsto hL (Filter.eventually_atTop.mpr ⟨M, hsub⟩)
    simp only [F, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hL_in_F
    obtain ⟨i, _, hi⟩ := hL_in_F
    exact ⟨Sum.inl i, hi⟩

/-- Compactness of `ConvergentSeqVertex` under `convergentSeqMetricSpace` (Example `exfin1`,
line 539). -/
theorem compactSpace_convergentSeqVertex :
    @CompactSpace ConvergentSeqVertex
      convergentSeqMetricSpace.toUniformSpace.toTopologicalSpace := by
  let inst : MetricSpace ConvergentSeqVertex := convergentSeqMetricSpace
  have hcomp_range : IsCompact (Set.range convergentSeqCoord) :=
    Metric.isCompact_of_isClosed_isBounded
      isClosed_range_convergentSeqCoord isBounded_range_convergentSeqCoord
  have hind : @Topology.IsInducing ConvergentSeqVertex ℝ
      inst.toUniformSpace.toTopologicalSpace inferInstance convergentSeqCoord :=
    @Topology.IsInducing.induced ConvergentSeqVertex ℝ inferInstance convergentSeqCoord
  refine @CompactSpace.mk ConvergentSeqVertex inst.toUniformSpace.toTopologicalSpace ?_
  rw [@Topology.IsInducing.isCompact_iff ConvergentSeqVertex ℝ
    inst.toUniformSpace.toTopologicalSpace inferInstance Set.univ convergentSeqCoord hind,
    Set.image_univ]
  exact hcomp_range

end ConvergentSequenceExample

section TwoWingExample

/-- Vertex set of Example `fig:grfini2` (`arXiv:2410.21082v1`, lines 689–724):
`Sum.inl false` is $v_1 = (-1, 0)$, `Sum.inl true` is $v_2 = (1, 0)$,
`Sum.inr (Sum.inl k)` is $a_k = (0, 1 - 1/2^{k+1})$ ($k \in \mathbb{N}$), and
`Sum.inr (Sum.inr ())` is the limit vertex $s = (0, 1)$ in $\mathbb{R}^2$. -/
abbrev TwoWingVertex : Type := Bool ⊕ (ℕ ⊕ Unit)

/-- Planar coordinates in $\mathbb{R} \times \mathbb{R}$ for `TwoWingVertex`. -/
@[expose]
noncomputable def twoWingCoord : TwoWingVertex → ℝ × ℝ
  | Sum.inl false => (-1, 0)
  | Sum.inl true => (1, 0)
  | Sum.inr (Sum.inl k) => (0, 1 - (1 / 2 : ℝ) ^ (k + 1))
  | Sum.inr (Sum.inr ()) => (0, 1)

@[simp, grind =]
lemma twoWingCoord_left : twoWingCoord (Sum.inl false) = (-1, 0) := rfl

@[simp, grind =]
lemma twoWingCoord_right : twoWingCoord (Sum.inl true) = (1, 0) := rfl

@[simp, grind =]
lemma twoWingCoord_spine_inl (k : ℕ) :
    twoWingCoord (Sum.inr (Sum.inl k)) = (0, 1 - (1 / 2 : ℝ) ^ (k + 1)) := rfl

@[simp, grind =]
lemma twoWingCoord_spine_inr :
    twoWingCoord (Sum.inr (Sum.inr ())) = (0, 1) := rfl

/-- Adjacency relation for `twoWingGraph`: the spine `ℕ ⊕ Unit` carries `convergentSeqGraph`,
and each wing `Sum.inl b` is adjacent to every spine vertex `Sum.inr x` (with `v₁` and `v₂`
not directly adjacent). -/
@[expose]
def twoWingAdj : TwoWingVertex → TwoWingVertex → Prop
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => True
  | Sum.inr x, Sum.inr y => convergentSeqGraph.Adj x y
  | Sum.inl _, Sum.inl _ => False

/-- The two-wing graph of Example `fig:grfini2`. -/
@[expose]
def twoWingGraph : SimpleGraph TwoWingVertex where
  Adj := twoWingAdj
  symm := ⟨by
    intro u v
    rcases u with b | x <;> rcases v with b' | y
    · simp [twoWingAdj]
    · simp [twoWingAdj]
    · simp [twoWingAdj]
    · exact fun h ↦ convergentSeqGraph.adj_symm h⟩
  loopless := ⟨by
    rintro (b | x) <;> simp only [twoWingAdj, not_false_eq_true]
    exact convergentSeqGraph.loopless.irrefl x⟩

lemma twoWingGraph_adj_wing_spine (b : Bool) (x : ℕ ⊕ Unit) :
    twoWingGraph.Adj (Sum.inl b) (Sum.inr x) :=
  trivial

lemma twoWingGraph_adj_spine {x y : ℕ ⊕ Unit} (h : convergentSeqGraph.Adj x y) :
    twoWingGraph.Adj (Sum.inr x) (Sum.inr y) :=
  h

/-- Connectedness of `twoWingGraph`. -/
theorem twoWingGraph_connected : twoWingGraph.Connected := by
  have hreach : ∀ u : TwoWingVertex, twoWingGraph.Reachable (Sum.inr (Sum.inr ())) u := by
    rintro (b | x)
    · exact (twoWingGraph.adj_symm (twoWingGraph_adj_wing_spine b (Sum.inr ()))).reachable
    · obtain ⟨γ⟩ := convergentSeqGraph_connected (Sum.inr ()) x
      exact ⟨γ.map { toFun := Sum.inr, map_rel' := twoWingGraph_adj_spine }⟩
  exact {
    preconnected := fun u v ↦ (hreach u).symm.trans (hreach v)
    nonempty := ⟨Sum.inr (Sum.inr ())⟩
  }

/-- Euclidean edge weight
$w(u, v) = \sqrt{(x_u - x_v)^2 + (y_u - y_v)^2}$ on `twoWingGraph`. -/
@[expose]
noncomputable def twoWingWeight (u v : TwoWingVertex) : ℝ :=
  Real.sqrt (((twoWingCoord u).1 - (twoWingCoord v).1) ^ 2 +
    ((twoWingCoord u).2 - (twoWingCoord v).2) ^ 2)

lemma twoWingWeight_def (u v : TwoWingVertex) :
    twoWingWeight u v = Real.sqrt (((twoWingCoord u).1 - (twoWingCoord v).1) ^ 2 +
      ((twoWingCoord u).2 - (twoWingCoord v).2) ^ 2) := rfl

lemma twoWingWeight_nonneg (u v : TwoWingVertex) : 0 ≤ twoWingWeight u v :=
  Real.sqrt_nonneg _

lemma twoWingWeight_symm (u v : TwoWingVertex) : twoWingWeight u v = twoWingWeight v u := by
  simp only [twoWingWeight]
  congr 1
  ring

/-- Reflection automorphism of `TwoWingVertex` swapping `v₁ = Sum.inl false` and
`v₂ = Sum.inl true` while fixing every spine vertex `Sum.inr x`. -/
@[expose]
def twoWingSwap : TwoWingVertex ≃ TwoWingVertex where
  toFun
    | Sum.inl b => Sum.inl (!b)
    | Sum.inr x => Sum.inr x
  invFun
    | Sum.inl b => Sum.inl (!b)
    | Sum.inr x => Sum.inr x
  left_inv := by rintro (b | x) <;> simp
  right_inv := by rintro (b | x) <;> simp

@[simp, grind =]
lemma twoWingSwap_inl (b : Bool) : twoWingSwap (Sum.inl b) = Sum.inl (!b) := rfl

@[simp, grind =]
lemma twoWingSwap_inr (x : ℕ ⊕ Unit) : twoWingSwap (Sum.inr x) = Sum.inr x := rfl

/-- `twoWingSwap` is a graph automorphism of `twoWingGraph`. -/
theorem twoWingSwap_adj (u v : TwoWingVertex) :
    twoWingGraph.Adj (twoWingSwap u) (twoWingSwap v) ↔ twoWingGraph.Adj u v := by
  rcases u with b | x <;> rcases v with b' | y <;> rfl

private def reflectX (p : ℝ × ℝ) : ℝ × ℝ := (-p.1, p.2)

private lemma twoWingCoord_twoWingSwap (u : TwoWingVertex) :
    twoWingCoord (twoWingSwap u) = reflectX (twoWingCoord u) := by
  rcases u with (_ | _) | (k | a)
  · simp [reflectX]
  · simp [reflectX]
  · simp [reflectX]
  · cases a; simp [reflectX]

/-- `twoWingSwap` preserves the edge weights `twoWingWeight`. -/
theorem twoWingSwap_weight (u v : TwoWingVertex) :
    twoWingWeight (twoWingSwap u) (twoWingSwap v) = twoWingWeight u v := by
  simp only [twoWingWeight_def, twoWingCoord_twoWingSwap, reflectX]
  congr 1
  ring

private lemma twoWingSwap_involutive (u : TwoWingVertex) : twoWingSwap (twoWingSwap u) = u := by
  rcases u with b | x <;> simp

private def twoWingSwapHom : twoWingGraph →g twoWingGraph where
  toFun := twoWingSwap
  map_rel' h := (twoWingSwap_adj _ _).mpr h

private def twoWingSwapWalk {u v : TwoWingVertex} (γ : twoWingGraph.Walk u v) :
    twoWingGraph.Walk (twoWingSwap u) (twoWingSwap v) :=
  γ.map twoWingSwapHom

private lemma walkLpCost_twoWingSwapWalk (p : ℝ) {u v : TwoWingVertex}
    (γ : twoWingGraph.Walk u v) :
    walkLpCost twoWingGraph twoWingWeight p (twoWingSwapWalk γ) =
      walkLpCost twoWingGraph twoWingWeight p γ := by
  rw [walkLpCost_def, walkLpCost_def]
  congr 1
  induction γ with
  | nil => rfl
  | cons _ q ih =>
    simp only [twoWingSwapWalk, SimpleGraph.Walk.map_cons, walkSumPow_cons]
    change twoWingWeight (twoWingSwap _) (twoWingSwap _) ^ p +
      walkSumPow twoWingGraph twoWingWeight p (twoWingSwapWalk q) = _
    rw [twoWingSwap_weight, ih]

/-- `twoWingSwap` is an isometry for `weightedPShortestPathDist twoWingGraph twoWingWeight p`. -/
theorem weightedPShortestPathDist_twoWingSwap (p : ℝ) (u v : TwoWingVertex) :
    weightedPShortestPathDist twoWingGraph twoWingWeight p (twoWingSwap u) (twoWingSwap v) =
      weightedPShortestPathDist twoWingGraph twoWingWeight p u v := by
  simp only [weightedPShortestPathDist_def]
  congr 1
  ext r
  simp only [Set.mem_range]
  constructor
  · rintro ⟨γ, rfl⟩
    refine ⟨(twoWingSwapWalk γ).copy (twoWingSwap_involutive u) (twoWingSwap_involutive v), ?_⟩
    rw [walkLpCost_def, walkSumPow_copy, ← walkLpCost_def, walkLpCost_twoWingSwapWalk]
  · rintro ⟨γ, rfl⟩
    exact ⟨twoWingSwapWalk γ, walkLpCost_twoWingSwapWalk p γ⟩

/-- Equal shortest-path distances from `v₁ = Sum.inl false` and `v₂ = Sum.inl true` to every
spine vertex `Sum.inr x`. -/
theorem weightedPShortestPathDist_twoWing_wing_spine (p : ℝ) (x : ℕ ⊕ Unit) :
    weightedPShortestPathDist twoWingGraph twoWingWeight p (Sum.inl false) (Sum.inr x) =
      weightedPShortestPathDist twoWingGraph twoWingWeight p (Sum.inl true) (Sum.inr x) := by
  simpa using (weightedPShortestPathDist_twoWingSwap p (Sum.inl false) (Sum.inr x)).symm

/-- `PseudoMetricSpace` structure on `TwoWingVertex` given by `q_1` on `twoWingGraph`. -/
@[expose, instance_reducible]
noncomputable def twoWingPseudoMetricSpace : PseudoMetricSpace TwoWingVertex :=
  weightedPShortestPathPseudoMetric twoWingGraph twoWingWeight 1 twoWingGraph_connected
    le_rfl twoWingWeight_nonneg twoWingWeight_symm

/-- Metric symmetry of $v_1 = (-1, 0)$ and $v_2 = (1, 0)$ with respect to the spine
`Set.range Sum.inr` in `twoWingPseudoMetricSpace` (Example `fig:grfini2`). -/
theorem twoWing_isMetricallySymmetricOn_spine :
    @IsMetricallySymmetricOn TwoWingVertex twoWingPseudoMetricSpace
      (Set.range Sum.inr) (Sum.inl false) (Sum.inl true) := by
  rintro _ ⟨x, rfl⟩
  exact weightedPShortestPathDist_twoWing_wing_spine 1 x

/-- Integral domination implication in Example `fig:grfini2` (`arXiv:2410.21082v1`,
lines 732–737): for any measure $\mu$ on `TwoWingVertex` with $\mu(\{v_1, v_2\}) = 0$, every
functional $f : \mathrm{TwoWingVertex} \to \mathbb{R}$ dominated by
$|f(u) - f(v)| \le K \int |d(u, w) - d(v, w)| \, d\mu(w)$ satisfies $f(v_1) = f(v_2)$. -/
theorem twoWing_symmetric_functional_eq
    (μ : Measure TwoWingVertex) (hμ : μ {Sum.inl false, Sum.inl true} = 0)
    (K : ℝ) (f : TwoWingVertex → ℝ)
    (hdom : ∀ u v : TwoWingVertex,
      |f u - f v| ≤ K * ∫ w,
        |@dist TwoWingVertex twoWingPseudoMetricSpace.toDist u w -
          @dist TwoWingVertex twoWingPseudoMetricSpace.toDist v w| ∂μ) :
    f (Sum.inl false) = f (Sum.inl true) := by
  let _ : PseudoMetricSpace TwoWingVertex := twoWingPseudoMetricSpace
  have hae : ∀ᵐ w ∂μ, |dist (Sum.inl false) w - dist (Sum.inl true) w| = 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun w hw ↦ ?_) hμ
    rcases w with (_ | _) | x
    · simp
    · simp
    · exfalso
      apply hw
      change |weightedPShortestPathDist twoWingGraph twoWingWeight 1
          (Sum.inl false) (Sum.inr x) -
        weightedPShortestPathDist twoWingGraph twoWingWeight 1
          (Sum.inl true) (Sum.inr x)| = 0
      rw [weightedPShortestPathDist_twoWing_wing_spine 1 x, sub_self, abs_zero]
  have hint : ∫ w, |dist (Sum.inl false) w - dist (Sum.inl true) w| ∂μ = 0 :=
    MeasureTheory.integral_eq_zero_of_ae hae
  have hle : |f (Sum.inl false) - f (Sum.inl true)| ≤ 0 := by
    calc
      |f (Sum.inl false) - f (Sum.inl true)|
          ≤ K * ∫ w, |dist (Sum.inl false) w - dist (Sum.inl true) w| ∂μ :=
        hdom (Sum.inl false) (Sum.inl true)
      _ = K * 0 := by rw [hint]
      _ = 0 := mul_zero K
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))

/-- The series measure $\mu = \sum_{k=0}^\infty \alpha_k \delta_{a_k}$ on `TwoWingVertex`
(`arXiv:2410.21082v1`, lines 726–730) is a probability measure assigning measure zero to
$\{v_1, v_2\}$. -/
theorem twoWing_series_measure_null_wings (α : ℕ → ℝ) (hα_nonneg : ∀ k, 0 ≤ α k)
    (hα_sum : HasSum α 1) :
    let μ : Measure TwoWingVertex :=
      Measure.sum fun k : ℕ ↦ ENNReal.ofReal (α k) • Measure.dirac (Sum.inr (Sum.inl k))
    IsProbabilityMeasure μ ∧ μ {Sum.inl false, Sum.inl true} = 0 := by
  intro μ
  have hsum_enn : (∑' k : ℕ, ENNReal.ofReal (α k)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hα_nonneg hα_sum.summable, hα_sum.tsum_eq,
      ENNReal.ofReal_one]
  refine ⟨⟨?_⟩, ?_⟩
  · rw [Measure.sum_apply _ MeasurableSet.univ]
    simp [hsum_enn]
  · have heq : ({Sum.inl false, Sum.inl true} : Set TwoWingVertex) =
        (Sum.isLeft ⁻¹' ({true} : Set Bool)) := by
      ext w
      rcases w with (_ | _) | x <;> simp
    have hmeas : MeasurableSet ({Sum.inl false, Sum.inl true} : Set TwoWingVertex) := by
      rw [heq]
      exact (Measurable.sumElim measurable_const measurable_const)
        (MeasurableSet.of_discrete : MeasurableSet ({true} : Set Bool))
    rw [Measure.sum_apply _ hmeas]
    simp only [smul_apply, smul_eq_mul]
    simp_rw [Measure.dirac_apply' _ hmeas]
    simp

end TwoWingExample

section CircleWithCenterExample

/-- Uncountable vertex set of Example `fig:circlegraph` (`arXiv:2410.21082v1`, lines 740–785):
points `Sum.inl θ` on the unit circle parameterized by `Real.Angle` together with the center
vertex `Sum.inr ()`. -/
abbrev CircleCenterVertex : Type := Real.Angle ⊕ Unit

/-- Complete simple graph on `CircleCenterVertex` (`⊤`, every pair of distinct vertices is
adjacent). -/
@[expose]
def circleCenterGraph : SimpleGraph CircleCenterVertex := ⊤

/-- Connectedness of `circleCenterGraph`. -/
theorem circleCenterGraph_connected : circleCenterGraph.Connected :=
  SimpleGraph.connected_top

/-- Edge weights on `circleCenterGraph`: geodesic arc distance `dist θ₁ θ₂` between circle
vertices and `1` between the center `Sum.inr ()` and any circle vertex. -/
@[expose]
noncomputable def circleCenterWeight : CircleCenterVertex → CircleCenterVertex → ℝ
  | Sum.inl θ₁, Sum.inl θ₂ => dist θ₁ θ₂
  | Sum.inl _, Sum.inr () => 1
  | Sum.inr (), Sum.inl _ => 1
  | Sum.inr (), Sum.inr () => 0

@[simp, grind =]
lemma circleCenterWeight_inl_inl (θ₁ θ₂ : Real.Angle) :
    circleCenterWeight (Sum.inl θ₁) (Sum.inl θ₂) = dist θ₁ θ₂ := rfl

@[simp, grind =]
lemma circleCenterWeight_inl_inr (θ : Real.Angle) :
    circleCenterWeight (Sum.inl θ) (Sum.inr ()) = 1 := rfl

@[simp, grind =]
lemma circleCenterWeight_inr_inl (θ : Real.Angle) :
    circleCenterWeight (Sum.inr ()) (Sum.inl θ) = 1 := rfl

@[simp, grind =]
lemma circleCenterWeight_inr_inr :
    circleCenterWeight (Sum.inr ()) (Sum.inr ()) = 0 := rfl

lemma circleCenterWeight_nonneg (u v : CircleCenterVertex) : 0 ≤ circleCenterWeight u v := by
  rcases u with θ₁ | a <;> rcases v with θ₂ | b
  · exact dist_nonneg
  · cases b; norm_num
  · cases a; norm_num
  · cases a; cases b; norm_num

lemma circleCenterWeight_symm (u v : CircleCenterVertex) :
    circleCenterWeight u v = circleCenterWeight v u := by
  rcases u with θ₁ | a <;> rcases v with θ₂ | b
  · exact dist_comm θ₁ θ₂
  · cases b; rfl
  · cases a; rfl
  · cases a; cases b; rfl

/-- Exact `1`-shortest-path distance on `circleCenterGraph`: `min (dist θ₁ θ₂) 2` between circle
vertices (taking the 2-edge shortcut via the center when the arc length exceeds `2`), `1`
between the center and any circle vertex, and `0` on the diagonal. -/
@[expose]
noncomputable def circleCenterShortestDist : CircleCenterVertex → CircleCenterVertex → ℝ
  | Sum.inl θ₁, Sum.inl θ₂ => min (dist θ₁ θ₂) 2
  | Sum.inl _, Sum.inr () => 1
  | Sum.inr (), Sum.inl _ => 1
  | Sum.inr (), Sum.inr () => 0

@[simp, grind =]
lemma circleCenterShortestDist_inl_inl (θ₁ θ₂ : Real.Angle) :
    circleCenterShortestDist (Sum.inl θ₁) (Sum.inl θ₂) = min (dist θ₁ θ₂) 2 := rfl

@[simp, grind =]
lemma circleCenterShortestDist_inl_inr (θ : Real.Angle) :
    circleCenterShortestDist (Sum.inl θ) (Sum.inr ()) = 1 := rfl

@[simp, grind =]
lemma circleCenterShortestDist_inr_inl (θ : Real.Angle) :
    circleCenterShortestDist (Sum.inr ()) (Sum.inl θ) = 1 := rfl

@[simp, grind =]
lemma circleCenterShortestDist_inr_inr :
    circleCenterShortestDist (Sum.inr ()) (Sum.inr ()) = 0 := rfl

private lemma circleCenterShortestDist_nonneg (u v : CircleCenterVertex) :
    0 ≤ circleCenterShortestDist u v := by
  rcases u with θ₁ | a <;> rcases v with θ₂ | b
  · exact le_min dist_nonneg (by norm_num)
  · cases b; norm_num
  · cases a; norm_num
  · cases a; cases b; norm_num

private lemma circleCenterShortestDist_le_weight (u v : CircleCenterVertex) :
    circleCenterShortestDist u v ≤ circleCenterWeight u v := by
  rcases u with θ₁ | a <;> rcases v with θ₂ | b
  · exact min_le_left _ _
  · cases b; norm_num
  · cases a; norm_num
  · cases a; cases b; norm_num

private lemma circleCenterShortestDist_triangle (u v w : CircleCenterVertex) :
    circleCenterShortestDist u w ≤
      circleCenterShortestDist u v + circleCenterShortestDist v w := by
  rcases u with θ₁ | a <;> rcases v with θ₂ | b <;> rcases w with θ₃ | c
  · simp only [circleCenterShortestDist_inl_inl]
    rcases le_total 2 (dist θ₁ θ₂) with h12 | h12
    · have h23 : 0 ≤ min (dist θ₂ θ₃) 2 := le_min dist_nonneg (by norm_num)
      have hmin12 : min (dist θ₁ θ₂) 2 = 2 := min_eq_right h12
      calc
        min (dist θ₁ θ₃) 2 ≤ 2 := min_le_right _ _
        _ ≤ min (dist θ₁ θ₂) 2 + min (dist θ₂ θ₃) 2 := by linarith
    · rcases le_total 2 (dist θ₂ θ₃) with h23 | h23
      · have h12' : 0 ≤ min (dist θ₁ θ₂) 2 := le_min dist_nonneg (by norm_num)
        have hmin23 : min (dist θ₂ θ₃) 2 = 2 := min_eq_right h23
        calc
          min (dist θ₁ θ₃) 2 ≤ 2 := min_le_right _ _
          _ ≤ min (dist θ₁ θ₂) 2 + min (dist θ₂ θ₃) 2 := by linarith
      · rw [min_eq_left h12, min_eq_left h23]
        exact (min_le_left _ _).trans (dist_triangle θ₁ θ₂ θ₃)
  · cases c
    simp only [circleCenterShortestDist_inl_inr, circleCenterShortestDist_inl_inl]
    have h12 : 0 ≤ min (dist θ₁ θ₂) 2 := le_min dist_nonneg (by norm_num)
    linarith
  · cases b
    simp only [circleCenterShortestDist_inl_inl, circleCenterShortestDist_inl_inr,
      circleCenterShortestDist_inr_inl]
    exact (min_le_right _ _).trans (by norm_num)
  · cases b; cases c; simp
  · cases a
    simp only [circleCenterShortestDist_inr_inl, circleCenterShortestDist_inl_inl]
    have h23 : 0 ≤ min (dist θ₂ θ₃) 2 := le_min dist_nonneg (by norm_num)
    linarith
  · cases a; cases c; simp
  · cases a; cases b; simp
  · cases a; cases b; cases c; simp

private lemma circleCenterShortestDist_le_walkLpCost {u v : CircleCenterVertex}
    (γ : circleCenterGraph.Walk u v) :
    circleCenterShortestDist u v ≤
      walkLpCost circleCenterGraph circleCenterWeight 1 γ := by
  rw [walkLpCost_def, div_one, Real.rpow_one]
  induction γ with
  | @nil z =>
    rcases z with θ | a
    · simp
    · cases a; simp
  | @cons x m y _ q ih =>
    simp only [walkSumPow_cons, Real.rpow_one]
    exact (circleCenterShortestDist_triangle x m y).trans
      (add_le_add (circleCenterShortestDist_le_weight x m) ih)

/-- Exact closed form for `weightedPShortestPathDist circleCenterGraph circleCenterWeight 1`
(Example `fig:circlegraph`, lines 742–743): `min (dist θ₁ θ₂) 2` on the circle, `1` between the
center and any circle vertex, and `0` on the diagonal. -/
theorem weightedPShortestPathDist_circleCenterGraph_eq (u v : CircleCenterVertex) :
    weightedPShortestPathDist circleCenterGraph circleCenterWeight 1 u v =
      circleCenterShortestDist u v := by
  apply le_antisymm
  · rcases u with θ₁ | a <;> rcases v with θ₂ | b
    · simp only [circleCenterShortestDist_inl_inl, le_min_iff]
      constructor
      · by_cases hθ : θ₁ = θ₂
        · subst hθ
          rw [weightedPShortestPathDist_self circleCenterGraph circleCenterWeight_nonneg
            zero_lt_one, dist_self]
        · have hadj : circleCenterGraph.Adj (Sum.inl θ₁) (Sum.inl θ₂) := by
            simp [circleCenterGraph, hθ]
          exact weightedPShortestPathDist_adj_le circleCenterGraph circleCenterWeight_nonneg
            zero_lt_one hadj
      · calc
          weightedPShortestPathDist circleCenterGraph circleCenterWeight 1
              (Sum.inl θ₁) (Sum.inl θ₂)
              ≤ weightedPShortestPathDist circleCenterGraph circleCenterWeight 1
                  (Sum.inl θ₁) (Sum.inr ()) +
                weightedPShortestPathDist circleCenterGraph circleCenterWeight 1
                  (Sum.inr ()) (Sum.inl θ₂) :=
            weightedPShortestPathDist_triangle circleCenterGraph circleCenterGraph_connected
              circleCenterWeight_nonneg le_rfl _ _ _
          _ ≤ 1 + 1 := add_le_add
            (weightedPShortestPathDist_adj_le circleCenterGraph circleCenterWeight_nonneg
              zero_lt_one (by simp [circleCenterGraph]))
            (weightedPShortestPathDist_adj_le circleCenterGraph circleCenterWeight_nonneg
              zero_lt_one (by simp [circleCenterGraph]))
          _ = 2 := by norm_num
    · cases b
      have hadj : circleCenterGraph.Adj (Sum.inl θ₁) (Sum.inr ()) := by
        simp [circleCenterGraph]
      exact weightedPShortestPathDist_adj_le circleCenterGraph circleCenterWeight_nonneg
        zero_lt_one hadj
    · cases a
      have hadj : circleCenterGraph.Adj (Sum.inr ()) (Sum.inl θ₂) := by
        simp [circleCenterGraph]
      exact weightedPShortestPathDist_adj_le circleCenterGraph circleCenterWeight_nonneg
        zero_lt_one hadj
    · cases a; cases b
      rw [weightedPShortestPathDist_self circleCenterGraph circleCenterWeight_nonneg
        zero_lt_one, circleCenterShortestDist_inr_inr]
  · have hne : Nonempty (circleCenterGraph.Walk u v) := circleCenterGraph_connected u v
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨γ, rfl⟩
    exact circleCenterShortestDist_le_walkLpCost γ

/-- Whenever the arc distance `dist θ₁ θ₂` is at most `2` (in particular for the `π / 2` and
`π / 4` arcs in Figure `fig:circlegraph`), the shortest-path distance agrees with the direct
arc weight `circleCenterWeight (Sum.inl θ₁) (Sum.inl θ₂)`. -/
theorem weightedPShortestPathDist_circleCenterGraph_eq_weight_of_dist_le_two
    {θ₁ θ₂ : Real.Angle} (h : dist θ₁ θ₂ ≤ 2) :
    weightedPShortestPathDist circleCenterGraph circleCenterWeight 1
      (Sum.inl θ₁) (Sum.inl θ₂) = circleCenterWeight (Sum.inl θ₁) (Sum.inl θ₂) := by
  rw [weightedPShortestPathDist_circleCenterGraph_eq, circleCenterShortestDist_inl_inl,
    circleCenterWeight_inl_inl, min_eq_left h]

/-- `PseudoMetricSpace` structure on `CircleCenterVertex` given by `q_1` on
`circleCenterGraph`. -/
@[expose, instance_reducible]
noncomputable def circleCenterPseudoMetricSpace : PseudoMetricSpace CircleCenterVertex :=
  weightedPShortestPathPseudoMetric circleCenterGraph circleCenterWeight 1
    circleCenterGraph_connected le_rfl circleCenterWeight_nonneg circleCenterWeight_symm

/-- Domination by the Dirac measure at the center `v₀ = Sum.inr ()` in Example
`fig:circlegraph` (`arXiv:2410.21082v1`, lines 787–792): for any measurable space on
`CircleCenterVertex` in which singletons are measurable (e.g. Borel or discrete), every
functional `f : CircleCenterVertex → ℝ` satisfying
`|f u - f v| ≤ K * ∫ w, |d u w - d v w| ∂(Measure.dirac (Sum.inr ()))` is constant
`Q = f (Sum.inl 0)` on the unit circle and satisfies `|f (Sum.inr ()) - Q| ≤ K`. -/
theorem circleCenter_dirac_center_domination (m : MeasurableSpace CircleCenterVertex)
    (hsingle : @MeasurableSingletonClass CircleCenterVertex m) (K : ℝ)
    (f : CircleCenterVertex → ℝ)
    (hdom : ∀ u v : CircleCenterVertex,
      |f u - f v| ≤ K * ∫ w,
        |@dist CircleCenterVertex circleCenterPseudoMetricSpace.toDist u w -
          @dist CircleCenterVertex circleCenterPseudoMetricSpace.toDist v w|
        ∂(@Measure.dirac CircleCenterVertex m (Sum.inr ()))) :
    (∀ θ₁ θ₂ : Real.Angle, f (Sum.inl θ₁) = f (Sum.inl θ₂)) ∧
      |f (Sum.inr ()) - f (Sum.inl (0 : Real.Angle))| ≤ K := by
  let _ : PseudoMetricSpace CircleCenterVertex := circleCenterPseudoMetricSpace
  let _ : MeasurableSpace CircleCenterVertex := m
  have _ : MeasurableSingletonClass CircleCenterVertex := hsingle
  have hdist_inl_center : ∀ θ : Real.Angle,
      @dist CircleCenterVertex circleCenterPseudoMetricSpace.toDist
        (Sum.inl θ) (Sum.inr ()) = 1 := by
    intro θ
    change weightedPShortestPathDist circleCenterGraph circleCenterWeight 1
      (Sum.inl θ) (Sum.inr ()) = 1
    rw [weightedPShortestPathDist_circleCenterGraph_eq, circleCenterShortestDist_inl_inr]
  have hdist_center_center :
      @dist CircleCenterVertex circleCenterPseudoMetricSpace.toDist
        (Sum.inr () : CircleCenterVertex) (Sum.inr ()) = 0 :=
    dist_self _
  refine ⟨fun θ₁ θ₂ ↦ ?_, ?_⟩
  · have hle : |f (Sum.inl θ₁) - f (Sum.inl θ₂)| ≤ 0 := by
      calc
        |f (Sum.inl θ₁) - f (Sum.inl θ₂)|
            ≤ K * ∫ w, |dist (Sum.inl θ₁) w - dist (Sum.inl θ₂) w|
              ∂(Measure.dirac (Sum.inr ())) :=
          hdom (Sum.inl θ₁) (Sum.inl θ₂)
        _ = K * |dist (Sum.inl θ₁) (Sum.inr ()) - dist (Sum.inl θ₂) (Sum.inr ())| := by
          rw [MeasureTheory.integral_dirac]
        _ = 0 := by
          rw [hdist_inl_center θ₁, hdist_inl_center θ₂, sub_self, abs_zero, mul_zero]
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  · calc
      |f (Sum.inr ()) - f (Sum.inl (0 : Real.Angle))|
          ≤ K * ∫ w, |dist (Sum.inr () : CircleCenterVertex) w -
              dist (Sum.inl (0 : Real.Angle)) w|
            ∂(Measure.dirac (Sum.inr ())) :=
        hdom (Sum.inr ()) (Sum.inl (0 : Real.Angle))
      _ = K * |dist (Sum.inr () : CircleCenterVertex) (Sum.inr ()) -
            dist (Sum.inl (0 : Real.Angle)) (Sum.inr ())| := by
        rw [MeasureTheory.integral_dirac]
      _ = K := by
        rw [hdist_center_center, hdist_inl_center (0 : Real.Angle)]
        norm_num

end CircleWithCenterExample

end Papers.arxiv_2410_21082
