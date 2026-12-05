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

public import Papers.arxiv_2410_21082.Defs
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Weighted $p$-Shortest Path Pseudometrics and Distance Summing on Metric Graphs

Formalization of Section 4 of R. Arnau, E. A. Sánchez Pérez, and S. Sanjuan,
*Eccentric $p$-summing Lipschitz operators and integral inequalities on metric spaces and graphs*,
`arXiv:2410.21082v1`.

## Main declarations

* `Papers.arxiv_2410_21082.walkSumPow`, `Papers.arxiv_2410_21082.walkLpCost`,
  `Papers.arxiv_2410_21082.weightedPShortestPathDist`, and
  `Papers.arxiv_2410_21082.weightedPShortestPathPseudoMetric`: the $p$-weighted shortest path
  pseudodistance $q_p(v_1, v_2)$ on a connected undirected graph.
* `Papers.arxiv_2410_21082.IsMetricallySymmetricOn`: metric symmetry of two points relative to a
  subset $S$.
* `Papers.arxiv_2410_21082.pShortestPathDist` and
  `Papers.arxiv_2410_21082.pShortestPathDist_discreteLineGraph_three`: the $p$-shortest path
  pseudodistance $d_p$ and the discrete-line counterexample showing $d_p \not\le d$ in general.
* `Papers.arxiv_2410_21082.pShortestPathDist_weighted_le` and
  `Papers.arxiv_2410_21082.pShortestPathDist_weighted_self`: monotonicity $(q_r)_p \le q_r$
  for $1 \le r \le p$ and idempotence $(q_p)_p = q_p$.
* `Papers.arxiv_2410_21082.pAvgShortestPathDist`,
  `Papers.arxiv_2410_21082.pAvgShortestPathDist_le_pShortestPathDist`, and
  `Papers.arxiv_2410_21082.weighted_pAvg_le_pShortest_le_self`: the $p$-average shortest path
  pseudodistance $d_{p,\mu}$ and the comparison chain $(q_r)_{p,\mu} \le (q_r)_p \le q_r$.
* `Papers.arxiv_2410_21082.pBestPathEstimate`,
  `Papers.arxiv_2410_21082.SatisfiesPthPowerIntegralEstimate`,
  `Papers.arxiv_2410_21082.pBestPathEstimate_le_mul_pShortestPathDist`,
  `Papers.arxiv_2410_21082.pBestPathEstimate_le_mul_pAvgShortestPathDist`,
  `Papers.arxiv_2410_21082.exists_constant_walk_of_pBestPathEstimate_eq_zero_of_finite`, and
  `Papers.arxiv_2410_21082.infinite_graph_no_constant_walk_counterexample`: the $p$-best path
  estimate $E_p(f)$, domination estimates, constant-walk existence on finite graphs (or when
  attained), and the countable infinite-graph counterexample.
-/

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory

namespace Papers.arxiv_2410_21082

section WeightedShortestPath

variable {V : Type*}

/-- Sum of `p`-th powers of edge costs `c u v` along a walk `γ` in a simple graph `G`. -/
noncomputable def walkSumPow (G : SimpleGraph V) (c : V → V → ℝ) (p : ℝ) :
    ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ q => (c u v) ^ p + walkSumPow G c p q

@[simp]
lemma walkSumPow_nil (G : SimpleGraph V) (c : V → V → ℝ) (p : ℝ) (u : V) :
    walkSumPow G c p (SimpleGraph.Walk.nil : G.Walk u u) = 0 := rfl

@[simp]
lemma walkSumPow_cons (G : SimpleGraph V) (c : V → V → ℝ) (p : ℝ)
    {u v w : V} (h : G.Adj u v) (q : G.Walk v w) :
    walkSumPow G c p (SimpleGraph.Walk.cons h q) = (c u v) ^ p + walkSumPow G c p q := rfl

@[simp]
lemma walkSumPow_copy (G : SimpleGraph V) (c : V → V → ℝ) (p : ℝ)
    {u v u' v' : V} (γ : G.Walk u v) (hu : u = u') (hv : v = v') :
    walkSumPow G c p (γ.copy hu hv) = walkSumPow G c p γ := by
  subst hu hv
  rfl

lemma walkSumPow_nonneg (G : SimpleGraph V) {c : V → V → ℝ} (hc : ∀ u v, 0 ≤ c u v)
    (p : ℝ) {u v : V} (γ : G.Walk u v) : 0 ≤ walkSumPow G c p γ := by
  induction γ with
  | nil => simp
  | cons _ q ih =>
    simp only [walkSumPow_cons]
    exact add_nonneg (Real.rpow_nonneg (hc _ _) p) ih

lemma walkSumPow_append (G : SimpleGraph V) (c : V → V → ℝ) (p : ℝ)
    {u v w : V} (γ₁ : G.Walk u v) (γ₂ : G.Walk v w) :
    walkSumPow G c p (γ₁.append γ₂) = walkSumPow G c p γ₁ + walkSumPow G c p γ₂ := by
  induction γ₁ with
  | nil => simp
  | cons h q ih =>
    simp only [SimpleGraph.Walk.cons_append, walkSumPow_cons, ih, add_assoc]

lemma walkSumPow_reverse (G : SimpleGraph V) {c : V → V → ℝ} (hc : ∀ u v, c u v = c v u)
    (p : ℝ) {u v : V} (γ : G.Walk u v) :
    walkSumPow G c p γ.reverse = walkSumPow G c p γ := by
  induction γ with
  | nil => simp
  | cons h q ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkSumPow_append, ih]
    simp [hc _ _, add_comm]

/-- The `ℓ^p`-cost `(∑_{i=1}^{n-1} c(v_i, v_{i+1})^p)^{1/p}` of a walk `γ` in `G`. -/
noncomputable def walkLpCost (G : SimpleGraph V) (c : V → V → ℝ) (p : ℝ)
    {u v : V} (γ : G.Walk u v) : ℝ :=
  (walkSumPow G c p γ) ^ (1 / p)

lemma walkLpCost_def (G : SimpleGraph V) (c : V → V → ℝ) (p : ℝ) {u v : V} (γ : G.Walk u v) :
    walkLpCost G c p γ = (walkSumPow G c p γ) ^ (1 / p) := rfl

@[simp]
lemma walkLpCost_nil (G : SimpleGraph V) (c : V → V → ℝ) {p : ℝ} (hp : 0 < p) (u : V) :
    walkLpCost G c p (SimpleGraph.Walk.nil : G.Walk u u) = 0 := by
  rw [walkLpCost_def, walkSumPow_nil, Real.zero_rpow (one_div_pos.mpr hp).ne']

lemma walkLpCost_nonneg (G : SimpleGraph V) {c : V → V → ℝ} (hc : ∀ u v, 0 ≤ c u v)
    (p : ℝ) {u v : V} (γ : G.Walk u v) : 0 ≤ walkLpCost G c p γ :=
  Real.rpow_nonneg (walkSumPow_nonneg G hc p γ) _

lemma walkLpCost_append (G : SimpleGraph V) {c : V → V → ℝ} (hc : ∀ u v, 0 ≤ c u v)
    {p : ℝ} (hp : 1 ≤ p) {u v w : V} (γ₁ : G.Walk u v) (γ₂ : G.Walk v w) :
    walkLpCost G c p (γ₁.append γ₂) ≤ walkLpCost G c p γ₁ + walkLpCost G c p γ₂ := by
  rw [walkLpCost_def, walkSumPow_append, walkLpCost_def, walkLpCost_def]
  exact Real.rpow_add_le_add_rpow (walkSumPow_nonneg G hc p γ₁) (walkSumPow_nonneg G hc p γ₂)
    (by positivity) ((div_le_one (zero_lt_one.trans_le hp)).mpr hp)

lemma walkLpCost_reverse (G : SimpleGraph V) {c : V → V → ℝ} (hc : ∀ u v, c u v = c v u)
    (p : ℝ) {u v : V} (γ : G.Walk u v) :
    walkLpCost G c p γ.reverse = walkLpCost G c p γ := by
  simp only [walkLpCost_def, walkSumPow_reverse G hc p γ]

/-- The weighted `p`-shortest path pseudodistance
`q_p(v₁, v₂) = inf { (∑ w(v_i, v_{i+1})^p)^{1/p} : walk from v₁ to v₂ }`. -/
noncomputable def weightedPShortestPathDist (G : SimpleGraph V) (w : V → V → ℝ)
    (p : ℝ) (v₁ v₂ : V) : ℝ :=
  sInf (Set.range fun γ : G.Walk v₁ v₂ ↦ walkLpCost G w p γ)

lemma weightedPShortestPathDist_def (G : SimpleGraph V) (w : V → V → ℝ)
    (p : ℝ) (v₁ v₂ : V) :
    weightedPShortestPathDist G w p v₁ v₂ =
      sInf (Set.range fun γ : G.Walk v₁ v₂ ↦ walkLpCost G w p γ) := rfl

lemma bddBelow_range_walkLpCost (G : SimpleGraph V) {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v)
    (p : ℝ) (v₁ v₂ : V) :
    BddBelow (Set.range fun γ : G.Walk v₁ v₂ ↦ walkLpCost G w p γ) :=
  ⟨0, by
    rintro _ ⟨γ, rfl⟩
    exact walkLpCost_nonneg G hw p γ⟩

lemma weightedPShortestPathDist_le_walkLpCost (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ u v, 0 ≤ w u v) (p : ℝ) {v₁ v₂ : V} (γ : G.Walk v₁ v₂) :
    weightedPShortestPathDist G w p v₁ v₂ ≤ walkLpCost G w p γ :=
  csInf_le (bddBelow_range_walkLpCost G hw p v₁ v₂) ⟨γ, rfl⟩

lemma weightedPShortestPathDist_adj_le (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ u v, 0 ≤ w u v) {p : ℝ} (hp : 0 < p) {u v : V} (h : G.Adj u v) :
    weightedPShortestPathDist G w p u v ≤ w u v := by
  calc
    weightedPShortestPathDist G w p u v ≤ walkLpCost G w p h.toWalk :=
      weightedPShortestPathDist_le_walkLpCost G hw p h.toWalk
    _ = (w u v ^ p + 0) ^ (1 / p) := rfl
    _ = w u v := by
      rw [add_zero, one_div, Real.rpow_rpow_inv (hw u v) hp.ne']

lemma weightedPShortestPathDist_nonneg (G : SimpleGraph V) (hG : G.Connected)
    {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v) (p : ℝ) (v₁ v₂ : V) :
    0 ≤ weightedPShortestPathDist G w p v₁ v₂ := by
  have hne : Nonempty (G.Walk v₁ v₂) := hG v₁ v₂
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨γ, rfl⟩
  exact walkLpCost_nonneg G hw p γ

lemma weightedPShortestPathDist_self (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ u v, 0 ≤ w u v) {p : ℝ} (hp : 0 < p) (v : V) :
    weightedPShortestPathDist G w p v v = 0 := by
  apply le_antisymm
  · calc
      weightedPShortestPathDist G w p v v
          ≤ walkLpCost G w p (SimpleGraph.Walk.nil : G.Walk v v) :=
        weightedPShortestPathDist_le_walkLpCost G hw p SimpleGraph.Walk.nil
      _ = 0 := walkLpCost_nil G w hp v
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨γ, rfl⟩
    exact walkLpCost_nonneg G hw p γ

lemma weightedPShortestPathDist_comm (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ u v, w u v = w v u) (p : ℝ) (v₁ v₂ : V) :
    weightedPShortestPathDist G w p v₁ v₂ = weightedPShortestPathDist G w p v₂ v₁ := by
  simp only [weightedPShortestPathDist_def]
  congr 1
  ext r
  simp only [Set.mem_range]
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨γ.reverse, walkLpCost_reverse G hw p γ⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨γ.reverse, walkLpCost_reverse G hw p γ⟩

lemma weightedPShortestPathDist_triangle (G : SimpleGraph V) (hG : G.Connected)
    {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v) {p : ℝ} (hp : 1 ≤ p) (v₁ v₂ v₃ : V) :
    weightedPShortestPathDist G w p v₁ v₃ ≤
      weightedPShortestPathDist G w p v₁ v₂ + weightedPShortestPathDist G w p v₂ v₃ := by
  have hne₁ : Nonempty (G.Walk v₁ v₂) := hG v₁ v₂
  have hne₂ : Nonempty (G.Walk v₂ v₃) := hG v₂ v₃
  have hstep : ∀ (γ₁ : G.Walk v₁ v₂) (γ₂ : G.Walk v₂ v₃),
      weightedPShortestPathDist G w p v₁ v₃ ≤ walkLpCost G w p γ₁ + walkLpCost G w p γ₂ := by
    intro γ₁ γ₂
    exact (weightedPShortestPathDist_le_walkLpCost G hw p (γ₁.append γ₂)).trans
      (walkLpCost_append G hw hp γ₁ γ₂)
  have h₁ : ∀ γ₂ : G.Walk v₂ v₃,
      weightedPShortestPathDist G w p v₁ v₃ - walkLpCost G w p γ₂ ≤
        weightedPShortestPathDist G w p v₁ v₂ := by
    intro γ₂
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨γ₁, rfl⟩
    linarith [hstep γ₁ γ₂]
  have h₂ : weightedPShortestPathDist G w p v₁ v₃ - weightedPShortestPathDist G w p v₁ v₂ ≤
      weightedPShortestPathDist G w p v₂ v₃ := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨γ₂, rfl⟩
    linarith [h₁ γ₂]
  linarith

/-- The `PseudoMetricSpace` structure on `V` induced by the weighted `p`-shortest path
pseudodistance `q_p` for `1 ≤ p` and symmetric nonnegative edge weights on a connected graph. -/
@[instance_reducible]
noncomputable def weightedPShortestPathPseudoMetric (G : SimpleGraph V)
    (w : V → V → ℝ) (p : ℝ) (hG : G.Connected) (hp : 1 ≤ p)
    (hw_nonneg : ∀ u v, 0 ≤ w u v) (hw_symm : ∀ u v, w u v = w v u) :
    PseudoMetricSpace V where
  dist := weightedPShortestPathDist G w p
  dist_self := weightedPShortestPathDist_self G hw_nonneg (zero_lt_one.trans_le hp)
  dist_comm := weightedPShortestPathDist_comm G hw_symm p
  dist_triangle := weightedPShortestPathDist_triangle G hG hw_nonneg hp
  edist_dist x y := by
    simp only [ENNReal.ofReal_eq_coe_nnreal
      (weightedPShortestPathDist_nonneg G hG hw_nonneg p x y)]

lemma weightedPShortestPathDist_mono_weight (G : SimpleGraph V) (hG : G.Connected)
    {w₁ w₂ : V → V → ℝ} (hw₁ : ∀ u v, 0 ≤ w₁ u v) (hw₁₂ : ∀ u v, G.Adj u v → w₁ u v ≤ w₂ u v)
    {p : ℝ} (hp : 0 < p) (v₁ v₂ : V) :
    weightedPShortestPathDist G w₁ p v₁ v₂ ≤ weightedPShortestPathDist G w₂ p v₁ v₂ := by
  have hne : Nonempty (G.Walk v₁ v₂) := hG v₁ v₂
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨γ, rfl⟩
  dsimp only
  refine (weightedPShortestPathDist_le_walkLpCost G hw₁ p γ).trans ?_
  rw [walkLpCost_def, walkLpCost_def]
  refine Real.rpow_le_rpow (walkSumPow_nonneg G hw₁ p γ) ?_ (one_div_nonneg.mpr hp.le)
  induction γ with
  | nil => simp
  | cons h q ih =>
    simp only [walkSumPow_cons]
    exact add_le_add (Real.rpow_le_rpow (hw₁ _ _) (hw₁₂ _ _ h) hp.le) (ih ⟨q⟩)

lemma weightedPShortestPathDist_const_mul (G : SimpleGraph V) (hG : G.Connected)
    (w : V → V → ℝ) (hw : ∀ u v, 0 ≤ w u v) {C : ℝ} (hC : 0 ≤ C)
    {p : ℝ} (hp : 0 < p) (v₁ v₂ : V) :
    weightedPShortestPathDist G (fun u v ↦ C * w u v) p v₁ v₂ =
      C * weightedPShortestPathDist G w p v₁ v₂ := by
  have hwalk : ∀ {u v : V} (γ : G.Walk u v),
      walkLpCost G (fun a b ↦ C * w a b) p γ = C * walkLpCost G w p γ := by
    intro u v γ
    have hsum : walkSumPow G (fun a b ↦ C * w a b) p γ = C ^ p * walkSumPow G w p γ := by
      induction γ with
      | nil => simp
      | cons h q ih =>
        simp only [walkSumPow_cons, ih, Real.mul_rpow hC (hw _ _), mul_add]
    rw [walkLpCost_def, hsum, Real.mul_rpow (Real.rpow_nonneg hC p) (walkSumPow_nonneg G hw p γ),
      one_div, Real.rpow_rpow_inv hC hp.ne', walkLpCost_def, one_div]
  have hne : Nonempty (G.Walk v₁ v₂) := hG v₁ v₂
  apply le_antisymm
  · obtain rfl | hCpos := eq_or_lt_of_le hC
    · simp only [zero_mul]
      have h0 := hwalk hne.some
      simp only [zero_mul] at h0
      refine (weightedPShortestPathDist_le_walkLpCost G (fun _ _ ↦ le_refl 0) p hne.some).trans ?_
      rw [h0]
    · rw [← div_le_iff₀' hCpos]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨γ, rfl⟩
      dsimp only
      rw [div_le_iff₀' hCpos, ← hwalk]
      exact weightedPShortestPathDist_le_walkLpCost G (fun a b ↦ mul_nonneg hC (hw a b)) p γ
  · obtain rfl | hCpos := eq_or_lt_of_le hC
    · simp only [zero_mul]
      exact weightedPShortestPathDist_nonneg G hG (fun _ _ ↦ le_refl 0) p v₁ v₂
    · rw [weightedPShortestPathDist_def G (fun u v ↦ C * w u v)]
      refine le_csInf
        (Set.range_nonempty fun γ : G.Walk v₁ v₂ ↦ walkLpCost G (fun u v ↦ C * w u v) p γ) ?_
      rintro _ ⟨γ, rfl⟩
      dsimp only
      rw [hwalk]
      exact mul_le_mul_of_nonneg_left (weightedPShortestPathDist_le_walkLpCost G hw p γ) hC

end WeightedShortestPath

section MetricSymmetryAndDiscreteLine

/-- Two points `x₁, x₂` in a pseudometric space `M` are metrically symmetric with respect to
`S ⊆ M` if `dist x₁ y = dist x₂ y` for every `y ∈ S`. -/
def IsMetricallySymmetricOn {M : Type*} [PseudoMetricSpace M] (S : Set M) (x₁ x₂ : M) : Prop :=
  ∀ y ∈ S, dist x₁ y = dist x₂ y

@[simp]
lemma isMetricallySymmetricOn_iff {M : Type*} [PseudoMetricSpace M] (S : Set M) (x₁ x₂ : M) :
    IsMetricallySymmetricOn S x₁ x₂ ↔ ∀ y ∈ S, dist x₁ y = dist x₂ y := Iff.rfl

theorem isMetricallySymmetricOn_iff_eccentricDist_eq_zero {M : Type*} [PseudoMetricSpace M]
    {S : Set M} (hS : S.Nonempty) (x₁ x₂ : M) :
    IsMetricallySymmetricOn S x₁ x₂ ↔ eccentricDist S x₁ x₂ = 0 := by
  constructor
  · intro h
    apply le_antisymm
    · have : Nonempty S := hS.to_subtype
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨y, rfl⟩
      simp [h y.1 y.2]
    · exact eccentricDist_nonneg hS x₁ x₂
  · intro h y hy
    have hle : |dist x₁ y - dist x₂ y| ≤ 0 := h ▸ abs_dist_sub_le_eccentricDist hy x₁ x₂
    have heq : |dist x₁ y - dist x₂ y| = 0 := le_antisymm hle (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp heq)

/-- The `p`-shortest path pseudodistance `d_p` associated to a pseudometric `dist` on `V`. -/
noncomputable def pShortestPathDist {V : Type*} (G : SimpleGraph V) [PseudoMetricSpace V]
    (p : ℝ) (v₁ v₂ : V) : ℝ :=
  weightedPShortestPathDist G dist p v₁ v₂

lemma pShortestPathDist_def {V : Type*} (G : SimpleGraph V) [PseudoMetricSpace V]
    (p : ℝ) (v₁ v₂ : V) :
    pShortestPathDist G p v₁ v₂ = weightedPShortestPathDist G dist p v₁ v₂ := rfl

/-- The countable path graph on `ℕ` where `i` and `j` are adjacent iff `|i - j| = 1`. -/
def discreteLineGraph : SimpleGraph ℕ where
  Adj i j := i + 1 = j ∨ j + 1 = i
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Discrete `MetricSpace` structure on `ℕ` with `dist i j = if i = j then 0 else 1`. -/
@[instance_reducible]
def discreteNatMetricSpace : MetricSpace ℕ :=
  MetricSpace.ofDistTopology
    (fun i j ↦ if i = j then (0 : ℝ) else 1)
    (fun _ ↦ ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
    (fun _ _ ↦ by split_ifs <;> simp_all)
    (fun _ _ _ ↦ by split_ifs <;> simp_all)
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ by
      split_ifs at hy with hxy
      · exact hxy ▸ hx
      · norm_num at hy⟩, fun _ ↦ trivial⟩)
    (fun _ _ h ↦ by split_ifs at h <;> simp_all)

private def discreteLineWalk : (n : ℕ) → discreteLineGraph.Walk 0 n
  | 0 => SimpleGraph.Walk.nil
  | n + 1 => (discreteLineWalk n).append
      (SimpleGraph.Walk.cons (v := n + 1) (Or.inl rfl) SimpleGraph.Walk.nil)

private lemma discreteLineWalk_length (n : ℕ) : (discreteLineWalk n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [discreteLineWalk, SimpleGraph.Walk.length_append, ih]
    rfl

theorem discreteLineGraph_connected : discreteLineGraph.Connected :=
  { preconnected := fun i j ↦ ⟨(discreteLineWalk i).reverse.append (discreteLineWalk j)⟩
    nonempty := ⟨0⟩ }

private lemma discreteLineGraph_walk_length_ge {u v : ℕ} (γ : discreteLineGraph.Walk u v) :
    ((v : ℤ) - (u : ℤ)).natAbs ≤ γ.length := by
  induction γ with
  | nil => simp
  | @cons x m y h q ih =>
    have h' : x + 1 = m ∨ m + 1 = x := h
    simp only [SimpleGraph.Walk.length_cons]
    rcases h' with rfl | rfl <;> omega

private lemma discreteLineGraph_walkSumPow (p : ℝ) {u v : ℕ} (γ : discreteLineGraph.Walk u v) :
    @walkSumPow ℕ discreteLineGraph discreteNatMetricSpace.dist p u v γ = (γ.length : ℝ) := by
  induction γ with
  | nil => simp
  | cons h q ih =>
    have hne : _ ≠ _ := discreteLineGraph.ne_of_adj h
    have hdist : @dist ℕ discreteNatMetricSpace.toDist _ _ = 1 :=
      ite_eq_right_iff.mpr fun heq ↦ (hne heq).elim
    simp only [walkSumPow_cons, hdist, Real.one_rpow, ih, SimpleGraph.Walk.length_cons,
      Nat.cast_add, Nat.cast_one]
    ring

/-- On the discrete line graph on `ℕ` with the discrete metric, `d_p(0, n) = n^(1/p)` for
`1 ≤ p`. -/
theorem pShortestPathDist_discreteLineGraph {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    @pShortestPathDist ℕ discreteLineGraph discreteNatMetricSpace.toPseudoMetricSpace p 0 n =
      (n : ℝ) ^ (1 / p) := by
  let _ : MetricSpace ℕ := discreteNatMetricSpace
  have hpos : 0 < p := zero_lt_one.trans_le hp
  apply le_antisymm
  · calc
      pShortestPathDist discreteLineGraph p 0 n
          ≤ walkLpCost discreteLineGraph discreteNatMetricSpace.dist p (discreteLineWalk n) :=
        weightedPShortestPathDist_le_walkLpCost discreteLineGraph
          (w := discreteNatMetricSpace.dist) (fun _ _ ↦ dist_nonneg) p (discreteLineWalk n)
      _ = (n : ℝ) ^ (1 / p) := by
        rw [walkLpCost_def, discreteLineGraph_walkSumPow, discreteLineWalk_length]
  · have hne : Nonempty (discreteLineGraph.Walk 0 n) := discreteLineGraph_connected 0 n
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨γ, rfl⟩
    dsimp only
    rw [walkLpCost_def, discreteLineGraph_walkSumPow]
    refine Real.rpow_le_rpow (Nat.cast_nonneg n) ?_ (one_div_nonneg.mpr hpos.le)
    have hlen : n ≤ γ.length := by
      simpa using discreteLineGraph_walk_length_ge γ
    exact Nat.cast_le.mpr hlen

/-- Counterexample (Section 4, lines 594–595): on `discreteLineGraph` with the discrete metric,
`d_1(0, 3) = 3 > 1 = dist 0 3`, so `d_p ≤ d` fails in general. -/
theorem pShortestPathDist_discreteLineGraph_three :
    @pShortestPathDist ℕ discreteLineGraph discreteNatMetricSpace.toPseudoMetricSpace 1 0 3 = 3 ∧
      @dist ℕ discreteNatMetricSpace.toDist 0 3 = 1 := by
  constructor
  · rw [pShortestPathDist_discreteLineGraph le_rfl 3]
    norm_num
  · change (if (0 : ℕ) = 3 then (0 : ℝ) else 1) = 1
    norm_num

end MetricSymmetryAndDiscreteLine

section IdempotenceAndOrder

private lemma rpow_walkSumPow_le_of_le {V : Type*} (G : SimpleGraph V)
    {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v) {r p : ℝ} (hr : 0 < r) (hrp : r ≤ p)
    {u v : V} (γ : G.Walk u v) :
    (walkSumPow G w p γ) ^ (1 / p) ≤ (walkSumPow G w r γ) ^ (1 / r) := by
  have hp : 0 < p := hr.trans_le hrp
  have hsub : ∀ {a b : V} (η : G.Walk a b),
      (walkSumPow G w p η) ^ (r / p) ≤ walkSumPow G w r η := by
    intro a b η
    induction η with
    | nil =>
      simp only [walkSumPow_nil]
      rw [Real.zero_rpow (div_pos hr hp).ne']
    | @cons x m y h q ih =>
      simp only [walkSumPow_cons]
      have h1 : 0 ≤ w x m ^ p := Real.rpow_nonneg (hw x m) p
      have h2 : 0 ≤ walkSumPow G w p q := walkSumPow_nonneg G hw p q
      calc
        (w x m ^ p + walkSumPow G w p q) ^ (r / p)
            ≤ (w x m ^ p) ^ (r / p) + (walkSumPow G w p q) ^ (r / p) :=
          Real.rpow_add_le_add_rpow h1 h2 (div_nonneg hr.le hp.le) ((div_le_one hp).mpr hrp)
        _ = w x m ^ r + (walkSumPow G w p q) ^ (r / p) := by
          rw [← Real.rpow_mul (hw x m), mul_div_cancel₀ r hp.ne']
        _ ≤ w x m ^ r + walkSumPow G w r q := add_le_add (le_refl _) ih
  have hexp : (r / p) * (1 / r) = 1 / p := by
    field_simp [hr.ne', hp.ne']
  calc
    (walkSumPow G w p γ) ^ (1 / p)
        = ((walkSumPow G w p γ) ^ (r / p)) ^ (1 / r) := by
      rw [← Real.rpow_mul (walkSumPow_nonneg G hw p γ), hexp]
    _ ≤ (walkSumPow G w r γ) ^ (1 / r) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (walkSumPow_nonneg G hw p γ) _) (hsub γ)
        (one_div_nonneg.mpr hr.le)

/-- Lemma `lem1p` (lines 598–627): for `1 ≤ r ≤ p` and a weighted connected graph `(G, w)`
endowed with `q_r`, we have `(q_r)_p(v₁, v₂) ≤ q_r(v₁, v₂)`. -/
theorem pShortestPathDist_weighted_le {V : Type*} (G : SimpleGraph V)
    (w : V → V → ℝ) {r p : ℝ} (hr : 1 ≤ r) (hrp : r ≤ p)
    (hG : G.Connected) (hw_nonneg : ∀ u v, 0 ≤ w u v) (hw_symm : ∀ u v, w u v = w v u)
    (v₁ v₂ : V) :
    @pShortestPathDist V G
      (weightedPShortestPathPseudoMetric G w r hG hr hw_nonneg hw_symm) p v₁ v₂ ≤
      weightedPShortestPathDist G w r v₁ v₂ := by
  let _ : PseudoMetricSpace V := weightedPShortestPathPseudoMetric G w r hG hr hw_nonneg hw_symm
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hppos : 0 < p := hrpos.trans_le hrp
  have hadj : ∀ u v, G.Adj u v → weightedPShortestPathDist G w r u v ≤ w u v :=
    fun u v h ↦ weightedPShortestPathDist_adj_le G hw_nonneg hrpos h
  calc
    pShortestPathDist G p v₁ v₂
        ≤ weightedPShortestPathDist G w p v₁ v₂ :=
      weightedPShortestPathDist_mono_weight G hG
        (fun u v ↦ weightedPShortestPathDist_nonneg G hG hw_nonneg r u v) hadj hppos v₁ v₂
    _ ≤ weightedPShortestPathDist G w r v₁ v₂ := by
      have hne : Nonempty (G.Walk v₁ v₂) := hG v₁ v₂
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨γ, rfl⟩
      exact (weightedPShortestPathDist_le_walkLpCost G hw_nonneg p γ).trans
        (rpow_walkSumPow_le_of_le G hw_nonneg hrpos hrp γ)

private lemma exists_walkSumPow_le_add {V : Type*} (G : SimpleGraph V)
    (w : V → V → ℝ) {p : ℝ} (hp : 0 < p) (hG : G.Connected)
    (hw_nonneg : ∀ u v, 0 ≤ w u v) {u v : V} (γ : G.Walk u v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ' : G.Walk u v,
      walkSumPow G w p γ' ≤ walkSumPow G (weightedPShortestPathDist G w p) p γ + δ := by
  induction γ generalizing δ with
  | nil =>
    exact ⟨SimpleGraph.Walk.nil, by simp [hδ.le]⟩
  | @cons x m y h q ih =>
    have hδ₂ : 0 < δ / 2 := half_pos hδ
    let a := weightedPShortestPathDist G w p x m
    have ha : 0 ≤ a := weightedPShortestPathDist_nonneg G hG hw_nonneg p x m
    have hlt : a < (a ^ p + δ / 2) ^ (1 / p) := by
      have h1 : a ^ p < a ^ p + δ / 2 := lt_add_of_pos_right _ hδ₂
      calc
        a = (a ^ p) ^ (1 / p) := by rw [one_div, Real.rpow_rpow_inv ha hp.ne']
        _ < (a ^ p + δ / 2) ^ (1 / p) :=
          Real.rpow_lt_rpow (Real.rpow_nonneg ha p) h1 (one_div_pos.mpr hp)
    have hne : Nonempty (G.Walk x m) := hG x m
    obtain ⟨_, ⟨γ₁, rfl⟩, hγ₁⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
    have hγ₁' : walkSumPow G w p γ₁ ≤ a ^ p + δ / 2 := by
      have hpow := Real.rpow_le_rpow (walkLpCost_nonneg G hw_nonneg p γ₁) hγ₁.le hp.le
      rw [walkLpCost_def, one_div, Real.rpow_inv_rpow (walkSumPow_nonneg G hw_nonneg p γ₁) hp.ne',
        Real.rpow_inv_rpow (add_nonneg (Real.rpow_nonneg ha p) hδ₂.le) hp.ne'] at hpow
      exact hpow
    obtain ⟨γ₂, hγ₂⟩ := ih hδ₂
    refine ⟨γ₁.append γ₂, ?_⟩
    rw [walkSumPow_append, walkSumPow_cons]
    linarith

/-- Idempotence `(q_p)_p = q_p` (line 629): taking `r = p` in `lem1p` yields equality. -/
theorem pShortestPathDist_weighted_self {V : Type*} (G : SimpleGraph V)
    (w : V → V → ℝ) {p : ℝ} (hp : 1 ≤ p)
    (hG : G.Connected) (hw_nonneg : ∀ u v, 0 ≤ w u v) (hw_symm : ∀ u v, w u v = w v u)
    (v₁ v₂ : V) :
    @pShortestPathDist V G
      (weightedPShortestPathPseudoMetric G w p hG hp hw_nonneg hw_symm) p v₁ v₂ =
      weightedPShortestPathDist G w p v₁ v₂ := by
  let _ : PseudoMetricSpace V := weightedPShortestPathPseudoMetric G w p hG hp hw_nonneg hw_symm
  have hppos : 0 < p := zero_lt_one.trans_le hp
  apply le_antisymm
  · exact pShortestPathDist_weighted_le G w hp (le_refl p) hG hw_nonneg hw_symm v₁ v₂
  · have hne : Nonempty (G.Walk v₁ v₂) := hG v₁ v₂
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨γ, rfl⟩
    have hpow_le : weightedPShortestPathDist G w p v₁ v₂ ^ p ≤
        walkSumPow G (weightedPShortestPathDist G w p) p γ := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨γ', hγ'⟩ := exists_walkSumPow_le_add G w hppos hG hw_nonneg γ hδ
      have h1 : weightedPShortestPathDist G w p v₁ v₂ ≤ walkLpCost G w p γ' :=
        weightedPShortestPathDist_le_walkLpCost G hw_nonneg p γ'
      have h2 := Real.rpow_le_rpow
        (weightedPShortestPathDist_nonneg G hG hw_nonneg p v₁ v₂) h1 hppos.le
      rw [walkLpCost_def, one_div,
        Real.rpow_inv_rpow (walkSumPow_nonneg G hw_nonneg p γ') hppos.ne'] at h2
      exact h2.trans hγ'
    calc
      weightedPShortestPathDist G w p v₁ v₂
          = (weightedPShortestPathDist G w p v₁ v₂ ^ p) ^ (1 / p) := by
        rw [one_div,
          Real.rpow_rpow_inv (weightedPShortestPathDist_nonneg G hG hw_nonneg p v₁ v₂) hppos.ne']
      _ ≤ walkLpCost G (weightedPShortestPathDist G w p) p γ := by
        rw [walkLpCost_def]
        exact Real.rpow_le_rpow
          (Real.rpow_nonneg (weightedPShortestPathDist_nonneg G hG hw_nonneg p v₁ v₂) p)
          hpow_le (one_div_nonneg.mpr hppos.le)

end IdempotenceAndOrder

section AverageShortestPath

/-- The `p`-average shortest path pseudodistance `d_{p,μ}(v₁, v₂)` relative to a subset `S ⊆ V`
and measure `μ` on `S`. -/
noncomputable def pAvgShortestPathDist {V : Type*} (G : SimpleGraph V) [PseudoMetricSpace V]
    (p : ℝ) (S : Set V) [MeasurableSpace S] (μ : Measure S) (v₁ v₂ : V) : ℝ :=
  weightedPShortestPathDist G
    (fun u v ↦ (∫ w : S, |dist u w.1 - dist v w.1| ^ p ∂μ) ^ (1 / p)) p v₁ v₂

lemma pAvgShortestPathDist_def {V : Type*} (G : SimpleGraph V) [PseudoMetricSpace V]
    (p : ℝ) (S : Set V) [MeasurableSpace S] (μ : Measure S) (v₁ v₂ : V) :
    pAvgShortestPathDist G p S μ v₁ v₂ =
      weightedPShortestPathDist G
        (fun u v ↦ (∫ w : S, |dist u w.1 - dist v w.1| ^ p ∂μ) ^ (1 / p)) p v₁ v₂ := rfl

/-- Lemma `lem2p` (lines 650–656): for every probability measure `μ` on `S` and `1 ≤ p`,
`d_{p,μ}(v₁, v₂) ≤ d_p(v₁, v₂)`. -/
theorem pAvgShortestPathDist_le_pShortestPathDist {V : Type*} {G : SimpleGraph V}
    [PseudoMetricSpace V] (hG : G.Connected) {p : ℝ} (hp : 1 ≤ p)
    (S : Set V) [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ] (v₁ v₂ : V) :
    pAvgShortestPathDist G p S μ v₁ v₂ ≤ pShortestPathDist G p v₁ v₂ := by
  have hppos : 0 < p := zero_lt_one.trans_le hp
  refine weightedPShortestPathDist_mono_weight G hG
    (fun u v ↦ Real.rpow_nonneg
      (MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _)
    (fun u v _ ↦ ?_) hppos v₁ v₂
  have hint : ∫ w : S, |dist u w.1 - dist v w.1| ^ p ∂μ ≤ dist u v ^ p := by
    calc
      ∫ w : S, |dist u w.1 - dist v w.1| ^ p ∂μ
          ≤ ∫ _ : S, dist u v ^ p ∂μ :=
        MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
          (MeasureTheory.integrable_const _)
          (Filter.Eventually.of_forall fun w ↦
            Real.rpow_le_rpow (abs_nonneg _) (abs_dist_sub_le u v w.1) hppos.le)
      _ = dist u v ^ p := by simp
  calc
    (∫ w : S, |dist u w.1 - dist v w.1| ^ p ∂μ) ^ (1 / p)
        ≤ (dist u v ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow
        (MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        hint (one_div_nonneg.mpr hppos.le)
    _ = dist u v := by
      rw [one_div, Real.rpow_rpow_inv dist_nonneg hppos.ne']

/-- Proposition (lines 675–682): for `1 ≤ r ≤ p` and a probability measure `μ` on `S`,
`(q_r)_{p,μ}(v₁, v₂) ≤ (q_r)_p(v₁, v₂) ≤ q_r(v₁, v₂)`. -/
theorem weighted_pAvg_le_pShortest_le_self {V : Type*} (G : SimpleGraph V)
    (w : V → V → ℝ) {r p : ℝ} (hr : 1 ≤ r) (hrp : r ≤ p)
    (hG : G.Connected) (hw_nonneg : ∀ u v, 0 ≤ w u v) (hw_symm : ∀ u v, w u v = w v u)
    (S : Set V) [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ] (v₁ v₂ : V) :
    @pAvgShortestPathDist V G
      (weightedPShortestPathPseudoMetric G w r hG hr hw_nonneg hw_symm) p S _ μ v₁ v₂ ≤
      @pShortestPathDist V G
        (weightedPShortestPathPseudoMetric G w r hG hr hw_nonneg hw_symm) p v₁ v₂ ∧
    @pShortestPathDist V G
      (weightedPShortestPathPseudoMetric G w r hG hr hw_nonneg hw_symm) p v₁ v₂ ≤
      weightedPShortestPathDist G w r v₁ v₂ := by
  let _ : PseudoMetricSpace V :=
    weightedPShortestPathPseudoMetric G w r hG hr hw_nonneg hw_symm
  exact ⟨pAvgShortestPathDist_le_pShortestPathDist hG (hr.trans hrp) S μ v₁ v₂,
    pShortestPathDist_weighted_le G w hr hrp hG hw_nonneg hw_symm v₁ v₂⟩

end AverageShortestPath

section BestPathEstimate

/-- The `p`-best path estimate `E_p(f)(v₁, v₂)` of a real-valued functional `f : V → ℝ` on `G`. -/
noncomputable def pBestPathEstimate {V : Type*} (G : SimpleGraph V) (f : V → ℝ)
    (p : ℝ) (v₁ v₂ : V) : ℝ :=
  weightedPShortestPathDist G (fun u v ↦ |f u - f v|) p v₁ v₂

lemma pBestPathEstimate_def {V : Type*} (G : SimpleGraph V) (f : V → ℝ)
    (p : ℝ) (v₁ v₂ : V) :
    pBestPathEstimate G f p v₁ v₂ =
      weightedPShortestPathDist G (fun u v ↦ |f u - f v|) p v₁ v₂ := rfl

/-- A functional `f : V → ℝ` satisfies a `p`-th power integral estimate (lines 813–820) if there
exist `Q > 0`, a compact subset `S ⊆ V`, and a probability measure `μ` on `S` such that
`E_p(f)(v₁, v₂) ≤ Q * d_{p,μ}(v₁, v₂)` for all `v₁, v₂ ∈ V`. -/
def SatisfiesPthPowerIntegralEstimate {V : Type*} (G : SimpleGraph V) [PseudoMetricSpace V]
    (p : ℝ) (f : V → ℝ) : Prop :=
  ∃ (Q : ℝ) (S : Set V) (_ : MeasurableSpace S) (μ : Measure S),
    0 < Q ∧ IsCompact S ∧ IsProbabilityMeasure μ ∧
      ∀ v₁ v₂ : V, pBestPathEstimate G f p v₁ v₂ ≤ Q * pAvgShortestPathDist G p S μ v₁ v₂

/-- Theorem `t2` (1) (lines 826–833): for every `K`-Lipschitz functional `f : V → ℝ`,
`E_p(f)(v₁, v₂) ≤ K * d_p(v₁, v₂)`. -/
theorem pBestPathEstimate_le_mul_pShortestPathDist {V : Type*} {G : SimpleGraph V}
    [PseudoMetricSpace V] (hG : G.Connected) {p : ℝ} (hp : 1 ≤ p)
    {f : V → ℝ} {K : ℝ} (hK : 0 ≤ K) (hf : LipschitzWith ⟨K, hK⟩ f) (v₁ v₂ : V) :
    pBestPathEstimate G f p v₁ v₂ ≤ K * pShortestPathDist G p v₁ v₂ := by
  have hppos : 0 < p := zero_lt_one.trans_le hp
  have hlip : ∀ u v : V, |f u - f v| ≤ K * dist u v := by
    intro u v
    have h := (lipschitzWith_iff_dist_le_mul.mp hf) u v
    rw [Real.dist_eq] at h
    exact h
  calc
    pBestPathEstimate G f p v₁ v₂
        ≤ weightedPShortestPathDist G (fun u v ↦ K * dist u v) p v₁ v₂ :=
      weightedPShortestPathDist_mono_weight G hG (fun _ _ ↦ abs_nonneg _)
        (fun u v _ ↦ hlip u v) hppos v₁ v₂
    _ = K * pShortestPathDist G p v₁ v₂ :=
      weightedPShortestPathDist_const_mul G hG dist (fun _ _ ↦ dist_nonneg) hK hppos v₁ v₂

/-- Theorem `t2` (2) (lines 834–852): when `f` satisfies the integral domination
`|f u - f v| ≤ C * (∫ w : S, |dist u w.1 - dist v w.1| ^ p ∂μ)^(1/p)`, we have
`E_p(f)(v₁, v₂) ≤ C * d_{p,μ}(v₁, v₂)`. -/
theorem pBestPathEstimate_le_mul_pAvgShortestPathDist {V : Type*} {G : SimpleGraph V}
    [PseudoMetricSpace V] (hG : G.Connected) {p : ℝ} (hp : 1 ≤ p)
    {f : V → ℝ} {C : ℝ} (hC : 0 < C)
    (S : Set V) [MeasurableSpace S] (μ : Measure S)
    (hdom : ∀ u v : V, |f u - f v| ≤ C * (∫ w : S, |dist u w.1 - dist v w.1| ^ p ∂μ) ^ (1 / p))
    (v₁ v₂ : V) :
    pBestPathEstimate G f p v₁ v₂ ≤ C * pAvgShortestPathDist G p S μ v₁ v₂ := by
  have hppos : 0 < p := zero_lt_one.trans_le hp
  calc
    pBestPathEstimate G f p v₁ v₂
        ≤ weightedPShortestPathDist G
            (fun u v ↦ C * (∫ w : S, |dist u w.1 - dist v w.1| ^ p ∂μ) ^ (1 / p)) p v₁ v₂ :=
      weightedPShortestPathDist_mono_weight G hG (fun _ _ ↦ abs_nonneg _)
        (fun u v _ ↦ hdom u v) hppos v₁ v₂
    _ = C * pAvgShortestPathDist G p S μ v₁ v₂ :=
      weightedPShortestPathDist_const_mul G hG
        (fun u v ↦ (∫ w : S, |dist u w.1 - dist v w.1| ^ p ∂μ) ^ (1 / p))
        (fun _ _ ↦ Real.rpow_nonneg
          (MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _)
        hC.le hppos v₁ v₂

/-- Corollary of Theorem `t2` (2): if `S` is compact and `f` satisfies the integral domination,
then `f` satisfies a `p`-th power integral estimate. -/
theorem satisfiesPthPowerIntegralEstimate_of_integral_domination {V : Type*} {G : SimpleGraph V}
    [PseudoMetricSpace V] (hG : G.Connected) {p : ℝ} (hp : 1 ≤ p)
    {f : V → ℝ} {C : ℝ} (hC : 0 < C)
    {S : Set V} (hS : IsCompact S) [mS : MeasurableSpace S] (μ : Measure S)
    [hμ : IsProbabilityMeasure μ]
    (hdom : ∀ u v : V, |f u - f v| ≤ C * (∫ w : S, |dist u w.1 - dist v w.1| ^ p ∂μ) ^ (1 / p)) :
    SatisfiesPthPowerIntegralEstimate G p f :=
  ⟨C, S, mS, μ, hC, hS, hμ,
    pBestPathEstimate_le_mul_pAvgShortestPathDist hG hp hC S μ hdom⟩

/-- First part of Corollary (lines 901–903): if `v₁` and `v₂` are symmetric with respect to `μ`
(i.e. `d_{p,μ}(v₁, v₂) = 0`) and `E_p(I)(v₁, v₂) ≤ C * d_{p,μ}(v₁, v₂)`, then
`E_p(I)(v₁, v₂) = 0`. -/
theorem pBestPathEstimate_eq_zero_of_pAvgShortestPathDist_eq_zero {V : Type*} {G : SimpleGraph V}
    [PseudoMetricSpace V] (hG : G.Connected) {I : V → ℝ} {p C : ℝ}
    {S : Set V} [MeasurableSpace S] {μ : Measure S} {v₁ v₂ : V}
    (hsymm : pAvgShortestPathDist G p S μ v₁ v₂ = 0)
    (hdom : pBestPathEstimate G I p v₁ v₂ ≤ C * pAvgShortestPathDist G p S μ v₁ v₂) :
    pBestPathEstimate G I p v₁ v₂ = 0 := by
  have h0 : 0 ≤ pBestPathEstimate G I p v₁ v₂ :=
    weightedPShortestPathDist_nonneg G hG (fun _ _ ↦ abs_nonneg _) p v₁ v₂
  have hle : pBestPathEstimate G I p v₁ v₂ ≤ 0 := by
    calc
      pBestPathEstimate G I p v₁ v₂ ≤ C * pAvgShortestPathDist G p S μ v₁ v₂ := hdom
      _ = C * 0 := by rw [hsymm]
      _ = 0 := mul_zero C
  exact le_antisymm hle h0

private lemma eq_of_walkSumPow_abs_eq_zero {V : Type*} {G : SimpleGraph V} {I : V → ℝ}
    {p : ℝ} (hp : 0 < p) {u v : V} (γ : G.Walk u v)
    (hsum : walkSumPow G (fun a b ↦ |I a - I b|) p γ = 0) :
    ∀ z ∈ γ.support, I z = I u := by
  induction γ with
  | nil =>
    intro z hz
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ rfl
  | @cons x m y h q ih =>
    simp only [walkSumPow_cons] at hsum
    have h1 : 0 ≤ |I x - I m| ^ p := Real.rpow_nonneg (abs_nonneg _) p
    have h2 : 0 ≤ walkSumPow G (fun a b ↦ |I a - I b|) p q :=
      walkSumPow_nonneg G (fun _ _ ↦ abs_nonneg _) p q
    have h1zero : |I x - I m| ^ p = 0 := by linarith
    have h2zero : walkSumPow G (fun a b ↦ |I a - I b|) p q = 0 := by linarith
    have hmx : I m = I x := by
      have habs : |I x - I m| = 0 := by
        have hle := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) h1zero.le
          (one_div_nonneg.mpr hp.le)
        rw [one_div, Real.rpow_rpow_inv (abs_nonneg _) hp.ne',
          Real.zero_rpow (inv_ne_zero hp.ne')] at hle
        exact le_antisymm hle (abs_nonneg _)
      exact (sub_eq_zero.mp (abs_eq_zero.mp habs)).symm
    intro z hz
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · rfl
    · exact (ih h2zero z hz).trans hmx

/-- Whenever the infimum in `E_p(I)(v₁, v₂)` is attained and equals `0` (`0 < p`), there exists a
walk connecting `v₁` and `v₂` along which `I` is constant. -/
theorem exists_constant_walk_of_attained {V : Type*} {G : SimpleGraph V} {I : V → ℝ}
    {p : ℝ} (hp : 0 < p) {v₁ v₂ : V}
    (hatt : ∃ γ : G.Walk v₁ v₂,
      walkLpCost G (fun a b ↦ |I a - I b|) p γ = pBestPathEstimate G I p v₁ v₂)
    (hzero : pBestPathEstimate G I p v₁ v₂ = 0) :
    ∃ γ : G.Walk v₁ v₂, ∀ v ∈ γ.support, I v = I v₁ ∧ I v = I v₂ := by
  obtain ⟨γ, hγ⟩ := hatt
  rw [hzero, walkLpCost_def] at hγ
  have hsum : walkSumPow G (fun a b ↦ |I a - I b|) p γ = 0 := by
    have h0 := Real.rpow_le_rpow
      (Real.rpow_nonneg (walkSumPow_nonneg G (fun _ _ ↦ abs_nonneg _) p γ) _) hγ.le hp.le
    rw [one_div, Real.rpow_inv_rpow (walkSumPow_nonneg G (fun _ _ ↦ abs_nonneg _) p γ) hp.ne',
      Real.zero_rpow hp.ne'] at h0
    exact le_antisymm h0 (walkSumPow_nonneg G (fun _ _ ↦ abs_nonneg _) p γ)
  have hconst := eq_of_walkSumPow_abs_eq_zero hp γ hsum
  have hv₂ : I v₂ = I v₁ := hconst v₂ γ.end_mem_support
  exact ⟨γ, fun v hv ↦ ⟨hconst v hv, (hconst v hv).trans hv₂.symm⟩⟩

private lemma walkSumPow_dropUntil_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {c : V → V → ℝ} (hc : ∀ u v, 0 ≤ c u v) (p : ℝ) {u v w : V}
    (γ : G.Walk u v) (hw : w ∈ γ.support) :
    walkSumPow G c p (γ.dropUntil w hw) ≤ walkSumPow G c p γ := by
  induction γ with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    subst hw
    simp [SimpleGraph.Walk.dropUntil]
  | @cons x m y h q ih =>
    simp only [SimpleGraph.Walk.dropUntil]
    split_ifs with hxw
    · subst hxw
      exact le_refl _
    · simp only [walkSumPow_cons]
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      have hmem : w ∈ q.support := hw.resolve_left (Ne.symm hxw)
      exact (ih hmem).trans (le_add_of_nonneg_left (Real.rpow_nonneg (hc x m) p))

private lemma walkSumPow_bypass_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {c : V → V → ℝ} (hc : ∀ u v, 0 ≤ c u v) (p : ℝ) {u v : V} (γ : G.Walk u v) :
    walkSumPow G c p γ.bypass ≤ walkSumPow G c p γ := by
  induction γ with
  | nil => rfl
  | @cons x m y h q ih =>
    simp only [SimpleGraph.Walk.bypass]
    split_ifs with hs
    · calc
        walkSumPow G c p (q.bypass.dropUntil x hs)
            ≤ walkSumPow G c p q.bypass := walkSumPow_dropUntil_le G hc p q.bypass hs
        _ ≤ walkSumPow G c p q := ih
        _ ≤ c x m ^ p + walkSumPow G c p q :=
          le_add_of_nonneg_left (Real.rpow_nonneg (hc x m) p)
    · simp only [walkSumPow_cons]
      exact add_le_add (le_refl _) ih

private lemma finite_lists_of_length_le {V : Type*} [Finite V] :
    ∀ N : ℕ, ({l : List V | l.length ≤ N}).Finite
  | 0 => by
    have heq : {l : List V | l.length ≤ 0} = {[]} := by
      ext l
      simp
    rw [heq]
    exact Set.finite_singleton []
  | N + 1 => by
    have hsub : {l : List V | l.length ≤ N + 1} ⊆
        insert [] ((Set.univ ×ˢ {l : List V | l.length ≤ N}).image fun p ↦ p.1 :: p.2) := by
      intro l hl
      cases l with
      | nil => exact Set.mem_insert _ _
      | cons a t =>
        simp only [Set.mem_ofPred_eq, List.length_cons, Nat.add_le_add_iff_right] at hl
        exact Set.mem_insert_of_mem _ ⟨(a, t), ⟨Set.mem_univ a, hl⟩, rfl⟩
    exact Set.Finite.subset
      (((Set.finite_univ : (Set.univ : Set V).Finite).prod
        (finite_lists_of_length_le N)).image _ |>.insert []) hsub

/-- Sharp finite-graph version of Corollary (lines 901–903): when `[Finite V]`, `G.Connected`,
`1 ≤ p`, and `E_p(I)(v₁, v₂) = 0`, there exists a walk connecting `v₁` and `v₂` along which `I`
is constant. -/
theorem exists_constant_walk_of_pBestPathEstimate_eq_zero_of_finite {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {I : V → ℝ} {p : ℝ} (hp : 1 ≤ p)
    {v₁ v₂ : V} (hzero : pBestPathEstimate G I p v₁ v₂ = 0) :
    ∃ γ : G.Walk v₁ v₂, ∀ v ∈ γ.support, I v = I v₁ ∧ I v = I v₂ := by
  let _ : DecidableEq V := Classical.decEq V
  have := Fintype.ofFinite V
  have hppos : 0 < p := zero_lt_one.trans_le hp
  let c : V → V → ℝ := fun a b ↦ |I a - I b|
  have hc : ∀ a b, 0 ≤ c a b := fun _ _ ↦ abs_nonneg _
  let S_walks : Set (G.Walk v₁ v₂) := {γ | γ.length ≤ Fintype.card V}
  have hS_fin : S_walks.Finite := by
    refine Set.Finite.of_finite_image (f := fun γ : G.Walk v₁ v₂ ↦ γ.support) ?_
      (fun _ _ _ _ h ↦ SimpleGraph.Walk.support_injective h)
    refine Set.Finite.subset (finite_lists_of_length_le (Fintype.card V + 1)) ?_
    rintro _ ⟨γ, hγ, rfl⟩
    simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.length_support]
    exact Nat.add_le_add_right hγ 1
  obtain ⟨γ₀⟩ := hG v₁ v₂
  have hS_ne : S_walks.Nonempty := ⟨γ₀.bypass, (γ₀.bypass_isPath.length_lt).le⟩
  obtain ⟨γ_min, hγ_min_mem, hγ_min⟩ :=
    Set.exists_min_image S_walks (fun γ : G.Walk v₁ v₂ ↦ walkLpCost G c p γ) hS_fin hS_ne
  refine exists_constant_walk_of_attained hppos ⟨γ_min, ?_⟩ hzero
  have hne : Nonempty (G.Walk v₁ v₂) := hG v₁ v₂
  apply le_antisymm
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨γ, rfl⟩
    dsimp only
    have hbyp_mem : γ.bypass ∈ S_walks := (γ.bypass_isPath.length_lt).le
    have hbyp_le : walkLpCost G c p γ.bypass ≤ walkLpCost G c p γ := by
      rw [walkLpCost_def, walkLpCost_def]
      exact Real.rpow_le_rpow (walkSumPow_nonneg G hc p γ.bypass)
        (walkSumPow_bypass_le G hc p γ) (one_div_nonneg.mpr hppos.le)
    exact (hγ_min γ.bypass hbyp_mem).trans hbyp_le
  · exact weightedPShortestPathDist_le_walkLpCost G hc p γ_min

section InfiniteCounterexample

private abbrev InfCounterVertex : Type := Bool ⊕ (ℕ ⊕ Unit)

private def icLeft : InfCounterVertex := Sum.inl false
private def icRight : InfCounterVertex := Sum.inl true
private def icSeq (k : ℕ) : InfCounterVertex := Sum.inr (Sum.inl k)
private def icInf : InfCounterVertex := Sum.inr (Sum.inr ())

private def icAdj : InfCounterVertex → InfCounterVertex → Prop
  | Sum.inl _, Sum.inr (Sum.inl _) => True
  | Sum.inr (Sum.inl _), Sum.inl _ => True
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr ()) => True
  | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl _) => True
  | Sum.inr (Sum.inl k), Sum.inr (Sum.inl m) => k + 1 = m ∨ m + 1 = k
  | _, _ => False

private def icGraph : SimpleGraph InfCounterVertex where
  Adj := icAdj
  symm := ⟨by
    rintro (b | (k | ⟨⟩)) (b' | (m | ⟨⟩)) <;> simp [icAdj]
    omega⟩
  loopless := ⟨by
    rintro (b | (k | ⟨⟩)) <;> simp [icAdj]⟩

private noncomputable def icIndex : InfCounterVertex → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl k) => 1 / ((k : ℝ) + 1)
  | Sum.inr (Sum.inr ()) => 0

private noncomputable def icWeight : InfCounterVertex → InfCounterVertex → ℝ
  | Sum.inl _, Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inl _), Sum.inl _ => 1
  | Sum.inr (Sum.inl k), Sum.inr (Sum.inr ()) => 1 / ((k : ℝ) + 1)
  | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl k) => 1 / ((k : ℝ) + 1)
  | Sum.inr (Sum.inl k), Sum.inr (Sum.inl m) =>
    if k + 1 = m ∨ m + 1 = k then |icIndex (icSeq k) - icIndex (icSeq m)| else 0
  | _, _ => 0

private lemma icWeight_nonneg (u v : InfCounterVertex) : 0 ≤ icWeight u v := by
  rcases u with b | (k | ⟨⟩) <;> rcases v with b' | (m | ⟨⟩) <;> simp only [icWeight]
  · exact le_refl 0
  · positivity
  · exact le_refl 0
  · positivity
  · split_ifs <;> positivity
  · positivity
  · exact le_refl 0
  · positivity
  · exact le_refl 0

private lemma icWeight_symm (u v : InfCounterVertex) : icWeight u v = icWeight v u := by
  rcases u with b | (k | ⟨⟩) <;> rcases v with b' | (m | ⟨⟩) <;> simp only [icWeight]
  simp only [Or.comm, abs_sub_comm]

private def icSeqWalk : (k : ℕ) → icGraph.Walk icInf (icSeq k)
  | 0 => SimpleGraph.Walk.cons (v := icSeq 0) (by simp [icGraph, icAdj, icInf, icSeq])
      SimpleGraph.Walk.nil
  | k + 1 =>
    (icSeqWalk k).append
      (SimpleGraph.Walk.cons (v := icSeq (k + 1)) (by simp [icGraph, icAdj, icSeq])
        SimpleGraph.Walk.nil)

private lemma icGraph_connected : icGraph.Connected := by
  have hreach : ∀ v : InfCounterVertex, icGraph.Reachable icInf v := by
    rintro (b | (k | ⟨⟩))
    · exact ⟨(icSeqWalk 0).append
        (SimpleGraph.Walk.cons (v := Sum.inl b) (by simp [icGraph, icAdj, icSeq])
          SimpleGraph.Walk.nil)⟩
    · exact ⟨icSeqWalk k⟩
    · exact SimpleGraph.Reachable.rfl
  exact { preconnected := fun u v ↦ (hreach u).symm.trans (hreach v), nonempty := ⟨icInf⟩ }

private lemma icIndex_sub_le_icWeight {u v : InfCounterVertex} (h : icGraph.Adj u v) :
    |icIndex u - icIndex v| ≤ icWeight u v := by
  rcases u with b | (k | ⟨⟩) <;> rcases v with b' | (m | ⟨⟩) <;>
    simp only [icGraph, icAdj] at h
  · simp only [icIndex, icWeight, zero_sub, abs_neg]
    rw [abs_of_pos (by positivity)]
    have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (div_le_one (by positivity)).mpr h1
  · simp only [icIndex, icWeight, sub_zero]
    rw [abs_of_pos (by positivity)]
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (div_le_one (by positivity)).mpr h1
  · simp [icWeight, icSeq, h]
  · simp [icIndex, icWeight, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)]
  · simp [icIndex, icWeight, zero_sub, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹)]

private lemma icIndex_sub_le_dist (u v : InfCounterVertex) :
    |icIndex u - icIndex v| ≤ weightedPShortestPathDist icGraph icWeight 1 u v := by
  have hwalk : ∀ {a b : InfCounterVertex} (γ : icGraph.Walk a b),
      |icIndex a - icIndex b| ≤ walkLpCost icGraph icWeight 1 γ := by
    intro a b γ
    rw [walkLpCost_def, div_one, Real.rpow_one]
    induction γ with
    | nil => simp
    | cons h q ih =>
      simp only [walkSumPow_cons, Real.rpow_one]
      exact (abs_sub_le _ _ _).trans (add_le_add (icIndex_sub_le_icWeight h) ih)
  have hne : Nonempty (icGraph.Walk u v) := icGraph_connected u v
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨γ, rfl⟩
  exact hwalk γ

private lemma icDist_seq_inf (k : ℕ) :
    weightedPShortestPathDist icGraph icWeight 1 (icSeq k) icInf = 1 / ((k : ℝ) + 1) := by
  apply le_antisymm
  · have hadj : icGraph.Adj (icSeq k) icInf := by simp [icGraph, icAdj, icSeq, icInf]
    exact (weightedPShortestPathDist_adj_le icGraph icWeight_nonneg zero_lt_one hadj).trans
      (by simp [icWeight, icSeq, icInf])
  · have h := icIndex_sub_le_dist (icSeq k) icInf
    simp only [icIndex, icSeq, icInf, sub_zero,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))] at h
    exact h

private lemma icDist_bool_inf (b : Bool) :
    weightedPShortestPathDist icGraph icWeight 1 (Sum.inl b) icInf = 1 := by
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (K := ℝ) hε
    let γ : icGraph.Walk (Sum.inl b) icInf :=
      SimpleGraph.Walk.cons (v := icSeq k) (by simp [icGraph, icAdj, icSeq])
        (SimpleGraph.Walk.cons (v := icInf) (by simp [icGraph, icAdj, icSeq, icInf])
          SimpleGraph.Walk.nil)
    calc
      weightedPShortestPathDist icGraph icWeight 1 (Sum.inl b) icInf
          ≤ walkLpCost icGraph icWeight 1 γ :=
        weightedPShortestPathDist_le_walkLpCost icGraph icWeight_nonneg 1 γ
      _ = 1 + 1 / ((k : ℝ) + 1) := by
        simp only [γ, walkLpCost_def, walkSumPow, icSeq, icInf, one_div, div_one, Real.rpow_one,
          add_zero]
        simp [icWeight]
      _ ≤ 1 + ε := by linarith
  · have hne : Nonempty (icGraph.Walk (Sum.inl b) icInf) := icGraph_connected _ _
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨γ, rfl⟩
    dsimp only
    cases γ with
    | @cons _ v _ h q =>
      rcases v with b' | (k | ⟨⟩)
      · simp [icGraph, icAdj] at h
      · rw [walkLpCost_def, div_one, Real.rpow_one, walkSumPow_cons, Real.rpow_one]
        have hw : icWeight (Sum.inl b) (Sum.inr (Sum.inl k)) = 1 := by simp [icWeight]
        rw [hw]
        exact le_add_of_nonneg_right (walkSumPow_nonneg icGraph icWeight_nonneg 1 q)
      · simp [icGraph, icAdj] at h

private lemma icDist_seq_zero (k : ℕ) :
    weightedPShortestPathDist icGraph icWeight 1 (icSeq k) (icSeq 0) =
      1 - 1 / ((k : ℝ) + 1) := by
  apply le_antisymm
  · induction k with
    | zero =>
      rw [weightedPShortestPathDist_self icGraph icWeight_nonneg zero_lt_one]
      norm_num
    | succ k ih =>
      have hadj : icGraph.Adj (icSeq (k + 1)) (icSeq k) := by
        simp [icGraph, icAdj, icSeq]
      have hstep : weightedPShortestPathDist icGraph icWeight 1 (icSeq (k + 1)) (icSeq k) ≤
          1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
        refine (weightedPShortestPathDist_adj_le icGraph icWeight_nonneg zero_lt_one hadj).trans ?_
        have hpos₁ : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hpos₂ : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hle : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le hpos₁ (by linarith)
        simp only [icWeight, icSeq, icIndex, Nat.cast_add, Nat.cast_one, add_assoc,
          one_add_one_eq_two, or_true, ↓reduceIte]
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      calc
        weightedPShortestPathDist icGraph icWeight 1 (icSeq (k + 1)) (icSeq 0)
            ≤ weightedPShortestPathDist icGraph icWeight 1 (icSeq (k + 1)) (icSeq k) +
                weightedPShortestPathDist icGraph icWeight 1 (icSeq k) (icSeq 0) :=
          weightedPShortestPathDist_triangle icGraph icGraph_connected icWeight_nonneg le_rfl _ _ _
        _ ≤ (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) + (1 - 1 / ((k : ℝ) + 1)) :=
          add_le_add hstep ih
        _ = 1 - 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
          push_cast
          ring
  · have h := icIndex_sub_le_dist (icSeq k) (icSeq 0)
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    simp only [icIndex, icSeq, Nat.cast_zero, zero_add, div_one] at h
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at h

private lemma icDist_eq_one_sub_icIndex (x : InfCounterVertex) :
    weightedPShortestPathDist icGraph icWeight 1 x (icSeq 0) = 1 - icIndex x := by
  rcases x with b | (k | ⟨⟩)
  · apply le_antisymm
    · have hadj : icGraph.Adj (Sum.inl b) (icSeq 0) := by simp [icGraph, icAdj, icSeq]
      refine (weightedPShortestPathDist_adj_le icGraph icWeight_nonneg zero_lt_one hadj).trans ?_
      simp [icWeight, icSeq, icIndex]
    · have h := icIndex_sub_le_dist (Sum.inl b) (icSeq 0)
      simpa [icIndex, icSeq] using h
  · exact icDist_seq_zero k
  · apply le_antisymm
    · have hadj : icGraph.Adj icInf (icSeq 0) := by simp [icGraph, icAdj, icInf, icSeq]
      refine (weightedPShortestPathDist_adj_le icGraph icWeight_nonneg zero_lt_one hadj).trans ?_
      simp [icWeight, icInf, icSeq, icIndex]
    · have h := icIndex_sub_le_dist icInf (icSeq 0)
      simpa [icIndex, icInf, icSeq] using h

/-- Countable infinite-graph counterexample (Section 4, Corollary lines 901–903):
for `G = icGraph` on `V = Bool ⊕ (ℕ ⊕ Unit)` endowed with `d = q_1`, `I = icIndex` is eccentric
`1`-summing with constant `1`, `S = {u_∞}` is compact, `μ = Measure.dirac ⟨u_∞, rfl⟩`,
`d_{1,μ}(left, right) = 0`, and `E_1(I)(left, right) = 0`, yet no walk between `left` and `right`
has constant `I`-value along its vertices. -/
theorem infinite_graph_no_constant_walk_counterexample :
    ∃ (V : Type) (G : SimpleGraph V) (inst : PseudoMetricSpace V) (I : V → ℝ)
      (S : Set V) (mS : MeasurableSpace S) (μ : @Measure S mS) (v₁ v₂ : V),
      G.Connected ∧
      @IsCompact V inst.toUniformSpace.toTopologicalSpace S ∧
      @IsProbabilityMeasure S mS μ ∧
      @IsEccentricPSumming V ℝ inst _ 1 I 1 ∧
      @pAvgShortestPathDist V G inst 1 S mS μ v₁ v₂ = 0 ∧
      pBestPathEstimate G I 1 v₁ v₂ = 0 ∧
      ¬ ∃ γ : G.Walk v₁ v₂, ∀ v ∈ γ.support, I v = I v₁ ∧ I v = I v₂ := by
  let inst : PseudoMetricSpace InfCounterVertex :=
    @weightedPShortestPathPseudoMetric InfCounterVertex icGraph icWeight 1 icGraph_connected
      le_rfl icWeight_nonneg icWeight_symm
  let S : Set InfCounterVertex := {icInf}
  have hS_compact : @IsCompact InfCounterVertex inst.toUniformSpace.toTopologicalSpace S :=
    @isCompact_singleton InfCounterVertex inst.toUniformSpace.toTopologicalSpace icInf
  let _ : PseudoMetricSpace InfCounterVertex := inst
  let mS : MeasurableSpace S := ⊤
  let _ : MeasurableSpace S := mS
  let μ : Measure S := Measure.dirac ⟨icInf, rfl⟩
  have hdist_seq0 : ∀ x y : InfCounterVertex,
      |icIndex x - icIndex y| = |dist x (icSeq 0) - dist y (icSeq 0)| := by
    intro x y
    have hx : dist x (icSeq 0) = 1 - icIndex x := icDist_eq_one_sub_icIndex x
    have hy : dist y (icSeq 0) = 1 - icIndex y := icDist_eq_one_sub_icIndex y
    rw [hx, hy]
    simp only [sub_sub_sub_cancel_left]
    exact abs_sub_comm _ _
  refine ⟨InfCounterVertex, icGraph, inst, icIndex, S, mS, μ, icLeft, icRight,
    icGraph_connected, hS_compact, inferInstance, ?_, ?_, ?_, ?_⟩
  · refine ⟨zero_le_one, fun n x₁ x₂ ↦ ?_⟩
    simp only [one_mul, seqAbsClose_def, Function.comp_apply, Real.dist_eq, div_one, Real.rpow_one]
    have hsum : ∑ i : Fin n, |icIndex (x₁ i) - icIndex (x₂ i)| =
        ∑ i : Fin n, |dist (x₁ i) (icSeq 0) - dist (x₂ i) (icSeq 0)| :=
      Finset.sum_congr rfl fun i _ ↦ hdist_seq0 (x₁ i) (x₂ i)
    rw [hsum, seqEccClose_def]
    have hle := le_csSup (bddAbove_seqEccClose zero_lt_one Set.univ x₁ x₂)
      ⟨⟨icSeq 0, Set.mem_univ _⟩, rfl⟩
    simpa [div_one, Real.rpow_one] using hle
  · apply le_antisymm
    · let γ₀ : icGraph.Walk icLeft icRight :=
        SimpleGraph.Walk.cons (v := icSeq 0) (by simp [icGraph, icAdj, icLeft, icSeq])
          (SimpleGraph.Walk.cons (v := icRight) (by simp [icGraph, icAdj, icRight, icSeq])
            SimpleGraph.Walk.nil)
      have hcost₀ : walkLpCost icGraph
          (fun u v ↦ (∫ w : S, |dist u w.1 - dist v w.1| ^ (1 : ℝ) ∂μ) ^ (1 / (1 : ℝ)))
          1 γ₀ = 0 := by
        have h1 : dist icLeft icInf = 1 := icDist_bool_inf false
        have h2 : dist icRight icInf = 1 := icDist_bool_inf true
        have h3 : dist (icSeq 0) icInf = 1 := by
          change weightedPShortestPathDist icGraph icWeight 1 (icSeq 0) icInf = 1
          rw [icDist_seq_inf 0]
          norm_num
        simp only [γ₀, walkLpCost_def, walkSumPow, μ, MeasureTheory.integral_dirac, h1, h2, h3,
          sub_self, abs_zero, div_one, Real.rpow_one, add_zero]
      calc
        pAvgShortestPathDist icGraph 1 S μ icLeft icRight
            ≤ walkLpCost icGraph
                (fun u v ↦ (∫ w : S, |dist u w.1 - dist v w.1| ^ (1 : ℝ) ∂μ) ^ (1 / (1 : ℝ)))
                1 γ₀ :=
          weightedPShortestPathDist_le_walkLpCost icGraph
            (fun _ _ ↦ Real.rpow_nonneg
              (MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _) 1 γ₀
        _ = 0 := hcost₀
    · exact weightedPShortestPathDist_nonneg icGraph icGraph_connected
        (fun _ _ ↦ Real.rpow_nonneg
          (MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _) 1 _ _
  · apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (K := ℝ) (half_pos hε)
      let γk : icGraph.Walk icLeft icRight :=
        SimpleGraph.Walk.cons (v := icSeq k) (by simp [icGraph, icAdj, icLeft, icSeq])
          (SimpleGraph.Walk.cons (v := icRight) (by simp [icGraph, icAdj, icRight, icSeq])
            SimpleGraph.Walk.nil)
      calc
        pBestPathEstimate icGraph icIndex 1 icLeft icRight
            ≤ walkLpCost icGraph (fun u v ↦ |icIndex u - icIndex v|) 1 γk :=
          weightedPShortestPathDist_le_walkLpCost icGraph (fun _ _ ↦ abs_nonneg _) 1 γk
        _ = 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by
          simp only [γk, walkLpCost_def, walkSumPow, icLeft, icRight, icSeq, icIndex, zero_sub,
            sub_zero, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)),
            div_one, Real.rpow_one, add_zero]
        _ ≤ 0 + ε := by linarith
    · exact weightedPShortestPathDist_nonneg icGraph icGraph_connected
        (fun _ _ ↦ abs_nonneg _) 1 icLeft icRight
  · rintro ⟨γ, hγ⟩
    cases γ with
    | @cons _ v _ h q =>
      rcases v with b | (k | ⟨⟩)
      · simp [icGraph, icAdj, icLeft] at h
      · have hmem : Sum.inr (Sum.inl k) ∈ (SimpleGraph.Walk.cons h q).support := by
          simp
        have heq := (hγ _ hmem).1
        simp only [icIndex, icLeft] at heq
        exact (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)).ne' heq
      · simp [icGraph, icAdj, icLeft] at h

end InfiniteCounterexample

end BestPathEstimate

end Papers.arxiv_2410_21082
