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
public import Mathlib.MeasureTheory.Measure.Regular
import Papers.arxiv_2410_21082.PietschFactorization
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
  `Papers.arxiv_2410_21082.exists_measure_pBestPathEstimate_le_of_isEccentricPSummingOn`,
  `Papers.arxiv_2410_21082.satisfiesPthPowerIntegralEstimate_of_isEccentricPSumming`,
  `Papers.arxiv_2410_21082.exists_constant_walk_of_pBestPathEstimate_eq_zero_of_finite`,
  `Papers.arxiv_2410_21082.infinite_graph_no_constant_walk_counterexample`,
  `Papers.arxiv_2410_21082.infinite_graph_corollary_4_12_refutation`, and
  `Papers.arxiv_2410_21082.countable_graph_corollary_4_12_refutation`: the $p$-best path estimate
  $E_p(f)$, Theorem 4.11 via Pietsch factorization (`pietfunc_iff`), constant-walk existence on
  finite graphs (or when attained), and counterexamples for Corollary 4.12 on infinite graphs.
-/

public section

open scoped ENNReal NNReal
open MeasureTheory

namespace Papers.arxiv_2410_21082

section WeightedShortestPath

variable {V : Type*}

/-- Sum of `p`-th powers of edge costs `c u v` along a walk `γ` in a simple graph `G`. -/
@[expose] noncomputable def walkSumPow (G : SimpleGraph V) (c : V → V → ℝ) (p : ℝ) :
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
@[expose] noncomputable def walkLpCost (G : SimpleGraph V) (c : V → V → ℝ) (p : ℝ)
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
@[expose] noncomputable def weightedPShortestPathDist (G : SimpleGraph V) (w : V → V → ℝ)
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
@[expose, instance_reducible]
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
@[expose] def IsMetricallySymmetricOn {M : Type*} [PseudoMetricSpace M]
    (S : Set M) (x₁ x₂ : M) : Prop :=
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
@[expose] noncomputable def pShortestPathDist {V : Type*} (G : SimpleGraph V)
    [PseudoMetricSpace V] (p : ℝ) (v₁ v₂ : V) : ℝ :=
  weightedPShortestPathDist G dist p v₁ v₂

lemma pShortestPathDist_def {V : Type*} (G : SimpleGraph V) [PseudoMetricSpace V]
    (p : ℝ) (v₁ v₂ : V) :
    pShortestPathDist G p v₁ v₂ = weightedPShortestPathDist G dist p v₁ v₂ := rfl

/-- The countable path graph on `ℕ` where `i` and `j` are adjacent iff `|i - j| = 1`. -/
@[expose] def discreteLineGraph : SimpleGraph ℕ where
  Adj i j := i + 1 = j ∨ j + 1 = i
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Discrete `MetricSpace` structure on `ℕ` with `dist i j = if i = j then 0 else 1`. -/
@[expose, instance_reducible]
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
@[expose]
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
@[expose] noncomputable def pBestPathEstimate {V : Type*} (G : SimpleGraph V) (f : V → ℝ)
    (p : ℝ) (v₁ v₂ : V) : ℝ :=
  weightedPShortestPathDist G (fun u v ↦ |f u - f v|) p v₁ v₂

lemma pBestPathEstimate_def {V : Type*} (G : SimpleGraph V) (f : V → ℝ)
    (p : ℝ) (v₁ v₂ : V) :
    pBestPathEstimate G f p v₁ v₂ =
      weightedPShortestPathDist G (fun u v ↦ |f u - f v|) p v₁ v₂ := rfl

/-- A functional `f : V → ℝ` satisfies a `p`-th power integral estimate (lines 813–820) if there
exist `Q > 0`, a compact subset `S ⊆ V`, and a probability measure `μ` on `S` such that
`E_p(f)(v₁, v₂) ≤ Q * d_{p,μ}(v₁, v₂)` for all `v₁, v₂ ∈ V`. -/
@[expose] def SatisfiesPthPowerIntegralEstimate {V : Type*} (G : SimpleGraph V)
    [PseudoMetricSpace V] (p : ℝ) (f : V → ℝ) : Prop :=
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

/-- Theorem `t2` (2) (lines 834–852), $S$-eccentric $p$-summing form: if $S \subseteq V$ is
nonempty compact and $f : V \to \mathbb{R}$ is $S$-eccentric $p$-summing with constant $C > 0$,
then by Theorem `pietfunc` (`pietfunc_iff`) there exists a Borel regular probability measure $\mu$
on $S$ such that $E_p(f)(v_1, v_2) \le C \, d_{p,\mu}(v_1, v_2)$ for all $v_1, v_2 \in V$. -/
theorem exists_measure_pBestPathEstimate_le_of_isEccentricPSummingOn
    {V : Type*} {G : SimpleGraph V} [MetricSpace V] (hG : G.Connected)
    {p : ℝ} (hp : 1 ≤ p) {S : Set V} (hS : IsCompact S) (hSne : S.Nonempty)
    {f : V → ℝ} {C : ℝ} (hC : 0 < C) (hf : IsEccentricPSummingOn p S f C) :
    let _ : MeasurableSpace S := borel S
    ∃ μ : Measure S, IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ v₁ v₂ : V, pBestPathEstimate G f p v₁ v₂ ≤ C * pAvgShortestPathDist G p S μ v₁ v₂ := by
  let _ : MeasurableSpace S := borel S
  obtain ⟨μ, hμ_prob, hμ_reg, hdom⟩ := (pietfunc_iff hS hSne hp hC).mp hf
  exact ⟨μ, hμ_prob, hμ_reg, pBestPathEstimate_le_mul_pAvgShortestPathDist hG hp hC S μ hdom⟩

/-- Corollary of Theorem `t2` (2) via `pietfunc_iff`: if $S \subseteq V$ is nonempty compact and
$f$ is $S$-eccentric $p$-summing with constant $C > 0$, then $f$ satisfies a $p$-th power integral
estimate. -/
theorem satisfiesPthPowerIntegralEstimate_of_isEccentricPSummingOn
    {V : Type*} {G : SimpleGraph V} [MetricSpace V] (hG : G.Connected)
    {p : ℝ} (hp : 1 ≤ p) {S : Set V} (hS : IsCompact S) (hSne : S.Nonempty)
    {f : V → ℝ} {C : ℝ} (hC : 0 < C) (hf : IsEccentricPSummingOn p S f C) :
    SatisfiesPthPowerIntegralEstimate G p f := by
  let _ : MeasurableSpace S := borel S
  obtain ⟨μ, hμ_prob, _, hle⟩ :=
    exists_measure_pBestPathEstimate_le_of_isEccentricPSummingOn hG hp hS hSne hC hf
  exact ⟨C, S, borel S, μ, hC, hS, hμ_prob, hle⟩

/-- Theorem `t2` (2) (lines 834–852), compact-graph form: if $(V, d)$ is a nonempty compact
metric graph and $f : V \to \mathbb{R}$ is eccentric $p$-summing with constant $C > 0$, then
there exist a compact set $S \subseteq V$ and a Borel regular probability measure $\mu$ on $S$
such that $E_p(f)(v_1, v_2) \le C \, d_{p,\mu}(v_1, v_2)$ for all $v_1, v_2 \in V$. -/
theorem exists_measure_pBestPathEstimate_le_of_isEccentricPSumming
    {V : Type*} {G : SimpleGraph V} [MetricSpace V] [CompactSpace V] [Nonempty V]
    (hG : G.Connected) {p : ℝ} (hp : 1 ≤ p)
    {f : V → ℝ} {C : ℝ} (hC : 0 < C) (hf : IsEccentricPSumming p f C) :
    ∃ (S : Set V) (_ : MeasurableSpace S) (μ : Measure S),
      IsCompact S ∧ IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ v₁ v₂ : V, pBestPathEstimate G f p v₁ v₂ ≤ C * pAvgShortestPathDist G p S μ v₁ v₂ := by
  let _ : MeasurableSpace (Set.univ : Set V) := borel Set.univ
  obtain ⟨μ, hμ_prob, hμ_reg, hle⟩ :=
    exists_measure_pBestPathEstimate_le_of_isEccentricPSummingOn hG hp isCompact_univ
      Set.univ_nonempty hC ((isEccentricPSumming_iff p f C).mp hf)
  exact ⟨Set.univ, borel Set.univ, μ, isCompact_univ, hμ_prob, hμ_reg, hle⟩

/-- Theorem `t2` (2) (lines 834–852): on a nonempty compact metric graph, every eccentric
$p$-summing functional $f$ satisfies a $p$-th power integral estimate. -/
theorem satisfiesPthPowerIntegralEstimate_of_isEccentricPSumming
    {V : Type*} {G : SimpleGraph V} [MetricSpace V] [CompactSpace V] [Nonempty V]
    (hG : G.Connected) {p : ℝ} (hp : 1 ≤ p)
    {f : V → ℝ} {C : ℝ} (hC : 0 < C) (hf : IsEccentricPSumming p f C) :
    SatisfiesPthPowerIntegralEstimate G p f :=
  satisfiesPthPowerIntegralEstimate_of_isEccentricPSummingOn hG hp isCompact_univ
    Set.univ_nonempty hC ((isEccentricPSumming_iff p f C).mp hf)

/-- If $f$ is $S$-eccentric $p$-summing for some constant, then the infimal constant
`eccPSummingConstOn p S f` ($C(f)$) is itself an admissible $S$-eccentric $p$-summing
constant. -/
lemma isEccentricPSummingOn_eccPSummingConstOn {M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] {p : ℝ} (hp : 0 < p) (S : Set M) (T : M → N)
    (hT : ∃ C, IsEccentricPSummingOn p S T C) :
    IsEccentricPSummingOn p S T (eccPSummingConstOn p S T) := by
  have hne : ({K : ℝ | IsEccentricPSummingOn p S T K}).Nonempty := hT
  have hnonneg : 0 ≤ eccPSummingConstOn p S T :=
    Real.sInf_nonneg fun K hK ↦ hK.1
  refine ⟨hnonneg, fun n x₁ x₂ ↦ ?_⟩
  have hecc_nonneg : 0 ≤ seqEccClose p S x₁ x₂ := by
    by_cases hSne : S.Nonempty
    · exact seqEccClose_nonneg hp hSne x₁ x₂
    · have hempty : (Set.range fun y : S ↦
          (∑ i, |dist (x₁ i) y.1 - dist (x₂ i) y.1| ^ p) ^ (1 / p)) = ∅ := by
        ext r
        simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
        rintro ⟨y, hy⟩ _
        exact hSne ⟨y, hy⟩
      simp only [seqEccClose_def, hempty, Real.sSup_empty, le_refl]
  rcases eq_or_lt_of_le hecc_nonneg with hecc0 | hecc_pos
  · obtain ⟨K₀, hK₀⟩ := hT
    have habs0 : seqAbsClose p (T ∘ x₁) (T ∘ x₂) = 0 := by
      have hle := hK₀.2 n x₁ x₂
      rw [← hecc0, mul_zero] at hle
      exact le_antisymm hle (seqAbsClose_nonneg p _ _)
    rw [habs0, ← hecc0, mul_zero]
  · rw [← div_le_iff₀ hecc_pos]
    refine le_csInf hne fun K hK ↦ ?_
    rw [div_le_iff₀ hecc_pos]
    exact hK.2 n x₁ x₂

/-- Theorem `t2` (2) with the exact eccentric $p$-summing constant
$C(f) = \mathrm{eccPSummingConstOn}$: given any nonempty compact $S \subseteq V$ and
`∃ C, IsEccentricPSummingOn p S f C`, there exists a Borel regular probability measure $\mu$ on $S$
satisfying $E_p(f)(v_1, v_2) \le C(f) \, d_{p,\mu}(v_1, v_2)$ for all $v_1, v_2 \in V$. -/
theorem exists_measure_pBestPathEstimate_le_eccPSummingConstOn
    {V : Type*} {G : SimpleGraph V} [MetricSpace V] (hG : G.Connected)
    {p : ℝ} (hp : 1 ≤ p) {S : Set V} (hS : IsCompact S) (hSne : S.Nonempty)
    {f : V → ℝ} (hf : ∃ C, IsEccentricPSummingOn p S f C) :
    let _ : MeasurableSpace S := borel S
    ∃ μ : Measure S, IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ v₁ v₂ : V, pBestPathEstimate G f p v₁ v₂ ≤
        eccPSummingConstOn p S f * pAvgShortestPathDist G p S μ v₁ v₂ := by
  have hppos : 0 < p := zero_lt_one.trans_le hp
  have hf₀ := isEccentricPSummingOn_eccPSummingConstOn hppos S f hf
  rcases eq_or_lt_of_le hf₀.1 with hC0 | hCpos
  · have hf1 : IsEccentricPSummingOn p S f 1 := by
      refine ⟨zero_le_one, fun n x₁ x₂ ↦ ?_⟩
      have hle := hf₀.2 n x₁ x₂
      rw [← hC0, zero_mul] at hle
      exact hle.trans (mul_nonneg zero_le_one (seqEccClose_nonneg hppos hSne x₁ x₂))
    let _ : MeasurableSpace S := borel S
    obtain ⟨μ, hμ_prob, hμ_reg, _⟩ := (pietfunc_iff hS hSne hp zero_lt_one).mp hf1
    refine ⟨μ, hμ_prob, hμ_reg, fun v₁ v₂ ↦ ?_⟩
    have hconst : ∀ u v : V, |f u - f v| = 0 := by
      intro u v
      have h1 := hf₀.2 1 (fun _ ↦ u) (fun _ ↦ v)
      rw [← hC0, zero_mul] at h1
      have habs : seqAbsClose p (f ∘ fun _ : Fin 1 ↦ u) (f ∘ fun _ : Fin 1 ↦ v) = 0 :=
        le_antisymm h1 (seqAbsClose_nonneg p _ _)
      rw [seqAbsClose_def, Fin.sum_univ_one, Function.comp_apply, Function.comp_apply,
        Real.dist_eq, one_div, Real.rpow_rpow_inv (abs_nonneg _) hppos.ne'] at habs
      exact habs
    have hE0 : pBestPathEstimate G f p v₁ v₂ = 0 := by
      apply le_antisymm
      · obtain ⟨γ⟩ := hG v₁ v₂
        refine (weightedPShortestPathDist_le_walkLpCost G (fun _ _ ↦ abs_nonneg _) p γ).trans ?_
        have hsum : walkSumPow G (fun u v ↦ |f u - f v|) p γ = 0 := by
          induction γ with
          | nil => simp
          | cons _ q ih =>
            rw [walkSumPow_cons, hconst, Real.zero_rpow hppos.ne', zero_add, ih]
        rw [walkLpCost_def, hsum, Real.zero_rpow (one_div_pos.mpr hppos).ne']
      · exact weightedPShortestPathDist_nonneg G hG (fun _ _ ↦ abs_nonneg _) p v₁ v₂
    rw [hE0, ← hC0, zero_mul]
  · exact exists_measure_pBestPathEstimate_le_of_isEccentricPSummingOn hG hp hS hSne hCpos hf₀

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
  rcases u with b | (k | ⟨⟩) <;> rcases v with b' | (m | ⟨⟩) <;> simp only [icWeight] <;>
    first | exact le_refl 0 | positivity

private lemma icWeight_symm (u v : InfCounterVertex) : icWeight u v = icWeight v u := by
  rcases u with b | (k | ⟨⟩) <;> rcases v with b' | (m | ⟨⟩) <;> simp only [icWeight]
  simp only [Or.comm, abs_sub_comm]

private def icSeqWalk : (k : ℕ) → icGraph.Walk icInf (icSeq k)
  | 0 => SimpleGraph.Walk.cons (v := icSeq 0) (by simp [icGraph, icAdj, icInf, icSeq])
      SimpleGraph.Walk.nil
  | k + 1 => (icSeqWalk k).append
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
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
  · simp only [icIndex, icWeight, sub_zero]
    rw [abs_of_pos (by positivity)]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  · simp [icWeight, icSeq, h]
  · simp [icIndex, icWeight, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)]
  · simp [icIndex, icWeight, zero_sub, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹)]

private lemma icIndex_sub_le_dist (u v : InfCounterVertex) :
    |icIndex u - icIndex v| ≤ weightedPShortestPathDist icGraph icWeight 1 u v := by
  refine le_csInf (by obtain ⟨γ₀⟩ := icGraph_connected u v; exact ⟨_, γ₀, rfl⟩) ?_
  rintro _ ⟨γ, rfl⟩
  dsimp only
  rw [walkLpCost_def, div_one, Real.rpow_one]
  induction γ with
  | nil => simp
  | cons h q ih =>
    simp only [walkSumPow_cons, Real.rpow_one]
    exact (abs_sub_le _ _ _).trans (add_le_add (icIndex_sub_le_icWeight h) ih)

private lemma icDist_seq_zero (k : ℕ) :
    weightedPShortestPathDist icGraph icWeight 1 (icSeq k) (icSeq 0) =
      1 - 1 / ((k : ℝ) + 1) := by
  apply le_antisymm
  · induction k with
    | zero =>
      rw [weightedPShortestPathDist_self icGraph icWeight_nonneg zero_lt_one]
      norm_num
    | succ k ih =>
      have hadj : icGraph.Adj (icSeq (k + 1)) (icSeq k) := by simp [icGraph, icAdj, icSeq]
      have hle : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hstep : weightedPShortestPathDist icGraph icWeight 1 (icSeq (k + 1)) (icSeq k) ≤
          1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
        refine (weightedPShortestPathDist_adj_le icGraph icWeight_nonneg zero_lt_one hadj).trans ?_
        simp only [icWeight, icSeq, icIndex, Nat.cast_add, Nat.cast_one, add_assoc,
          one_add_one_eq_two, or_true, ↓reduceIte]
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      have htri := weightedPShortestPathDist_triangle icGraph icGraph_connected icWeight_nonneg
        le_rfl (icSeq (k + 1)) (icSeq k) (icSeq 0)
      linarith [show (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) + (1 - 1 / ((k : ℝ) + 1)) =
        1 - 1 / (((k + 1 : ℕ) : ℝ) + 1) by push_cast; ring]
  · have h := icIndex_sub_le_dist (icSeq k) (icSeq 0)
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    simp only [icIndex, icSeq, Nat.cast_zero, zero_add, div_one] at h
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at h

private lemma icDist_eq_one_sub_icIndex (x : InfCounterVertex) :
    weightedPShortestPathDist icGraph icWeight 1 x (icSeq 0) = 1 - icIndex x := by
  rcases x with b | (k | ⟨⟩)
  · exact le_antisymm
      ((weightedPShortestPathDist_adj_le icGraph icWeight_nonneg zero_lt_one
        (by simp [icGraph, icAdj, icSeq])).trans (by simp [icWeight, icSeq, icIndex]))
      (by simpa [icIndex, icSeq] using icIndex_sub_le_dist (Sum.inl b) (icSeq 0))
  · exact icDist_seq_zero k
  · exact le_antisymm
      ((weightedPShortestPathDist_adj_le icGraph icWeight_nonneg zero_lt_one
        (by simp [icGraph, icAdj, icSeq])).trans (by simp [icWeight, icSeq, icIndex]))
      (by simpa [icIndex, icInf, icSeq] using icIndex_sub_le_dist icInf (icSeq 0))

/-- Countable infinite-graph counterexample to the Theorem 4.11(2) → Corollary 4.12 deduction
(Section 4, lines 901–903): on `icGraph` (`V = Bool ⊕ (ℕ ⊕ Unit)`) endowed with `d = q_1`,
`I = icIndex` is eccentric `1`-summing with constant `1`, and the compact set `S = {u_0}` with
`μ = δ_{u_0}` satisfies Theorem 4.11(2)'s integral domination with `I` (pointwise equality and
`E_1(I) ≤ d_{1,μ}`), `d_{1,μ}(left, right) = 0`, and `E_1(I)(left, right) = 0`, yet no walk
between `left` and `right` has constant `I`-value along its vertices. -/
theorem infinite_graph_no_constant_walk_counterexample :
    ∃ (V : Type) (G : SimpleGraph V) (inst : PseudoMetricSpace V) (I : V → ℝ)
      (S : Set V) (mS : MeasurableSpace S) (μ : @Measure S mS) (v₁ v₂ : V),
      G.Connected ∧
      @IsCompact V inst.toUniformSpace.toTopologicalSpace S ∧
      @IsProbabilityMeasure S mS μ ∧
      @IsEccentricPSumming V ℝ inst _ 1 I 1 ∧
      (∀ u v : V, |I u - I v| ≤
        1 * (∫ w : S, |@dist V inst.toDist u w.1 - @dist V inst.toDist v w.1| ^ (1 : ℝ) ∂μ) ^
          (1 / (1 : ℝ))) ∧
      (∀ u v : V, pBestPathEstimate G I 1 u v ≤ 1 * @pAvgShortestPathDist V G inst 1 S mS μ u v) ∧
      @pAvgShortestPathDist V G inst 1 S mS μ v₁ v₂ = 0 ∧
      pBestPathEstimate G I 1 v₁ v₂ = 0 ∧
      ¬ ∃ γ : G.Walk v₁ v₂, ∀ v ∈ γ.support, I v = I v₁ ∧ I v = I v₂ := by
  let inst : PseudoMetricSpace InfCounterVertex :=
    @weightedPShortestPathPseudoMetric InfCounterVertex icGraph icWeight 1 icGraph_connected
      le_rfl icWeight_nonneg icWeight_symm
  let S : Set InfCounterVertex := {icSeq 0}
  have hS_compact : @IsCompact InfCounterVertex inst.toUniformSpace.toTopologicalSpace S :=
    @isCompact_singleton InfCounterVertex inst.toUniformSpace.toTopologicalSpace (icSeq 0)
  let _ : PseudoMetricSpace InfCounterVertex := inst
  let mS : MeasurableSpace S := ⊤
  let _ : MeasurableSpace S := mS
  let μ : Measure S := Measure.dirac ⟨icSeq 0, rfl⟩
  have hdist_seq0 : ∀ x y : InfCounterVertex,
      |icIndex x - icIndex y| = |dist x (icSeq 0) - dist y (icSeq 0)| := by
    intro x y
    have hx : dist x (icSeq 0) = 1 - icIndex x := icDist_eq_one_sub_icIndex x
    have hy : dist y (icSeq 0) = 1 - icIndex y := icDist_eq_one_sub_icIndex y
    rw [hx, hy, sub_sub_sub_cancel_left]
    exact abs_sub_comm _ _
  have hdom : ∀ u v : InfCounterVertex,
      |icIndex u - icIndex v| ≤
        1 * (∫ w : S, |dist u w.1 - dist v w.1| ^ (1 : ℝ) ∂μ) ^ (1 / (1 : ℝ)) := by
    intro u v
    simp only [μ, MeasureTheory.integral_dirac, div_one, Real.rpow_one, one_mul]
    exact (hdist_seq0 u v).le
  have hbest_eq : pBestPathEstimate icGraph icIndex 1 icLeft icRight = 0 := by
    apply le_antisymm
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
  have havg_eq : pAvgShortestPathDist icGraph 1 S μ icLeft icRight = 0 := by
    have hweight : (fun u v : InfCounterVertex ↦
        (∫ w : S, |dist u w.1 - dist v w.1| ^ (1 : ℝ) ∂μ) ^ (1 / (1 : ℝ))) =
          (fun u v ↦ |icIndex u - icIndex v|) := by
      ext u v
      simp only [μ, MeasureTheory.integral_dirac, div_one, Real.rpow_one]
      exact (hdist_seq0 u v).symm
    rw [pAvgShortestPathDist_def, hweight]
    exact hbest_eq
  refine ⟨InfCounterVertex, icGraph, inst, icIndex, S, mS, μ, icLeft, icRight,
    icGraph_connected, hS_compact, inferInstance, ?_, hdom,
    pBestPathEstimate_le_mul_pAvgShortestPathDist icGraph_connected le_rfl zero_lt_one S μ hdom,
    havg_eq, hbest_eq, ?_⟩
  · refine ⟨zero_le_one, fun n x₁ x₂ ↦ ?_⟩
    simp only [one_mul, seqAbsClose_def, Function.comp_apply, Real.dist_eq, div_one, Real.rpow_one]
    have hsum : ∑ i : Fin n, |icIndex (x₁ i) - icIndex (x₂ i)| =
        ∑ i : Fin n, |dist (x₁ i) (icSeq 0) - dist (x₂ i) (icSeq 0)| :=
      Finset.sum_congr rfl fun i _ ↦ hdist_seq0 (x₁ i) (x₂ i)
    rw [hsum, seqEccClose_def]
    have hle := le_csSup (bddAbove_seqEccClose zero_lt_one Set.univ x₁ x₂)
      ⟨⟨icSeq 0, Set.mem_univ _⟩, rfl⟩
    simpa [div_one, Real.rpow_one] using hle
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

private lemma weightedPShortestPathDist_top_one_eq_dist {V : Type*} [PseudoMetricSpace V]
    (hG : (⊤ : SimpleGraph V).Connected) (u v : V) :
    weightedPShortestPathDist (⊤ : SimpleGraph V) dist 1 u v = dist u v := by
  apply le_antisymm
  · rcases eq_or_ne u v with rfl | huv
    · simp [weightedPShortestPathDist_self (⊤ : SimpleGraph V) (fun _ _ ↦ dist_nonneg)
        zero_lt_one u]
    · exact weightedPShortestPathDist_adj_le (⊤ : SimpleGraph V) (fun _ _ ↦ dist_nonneg)
        zero_lt_one huv
  · refine le_csInf (by obtain ⟨γ₀⟩ := hG u v; exact ⟨_, γ₀, rfl⟩) ?_
    rintro _ ⟨γ, rfl⟩
    dsimp only
    rw [walkLpCost_def, div_one, Real.rpow_one]
    induction γ with
    | nil => simp
    | cons _ q ih =>
      simp only [walkSumPow_cons, Real.rpow_one]
      exact (dist_triangle _ _ _).trans (add_le_add (le_refl _) ih)

private noncomputable def intervalGridWalk {V : Type*} (pt : ℕ → V) (N : ℕ) :
    ∀ k : ℕ, k ≤ N → (∀ i < N, pt i ≠ pt (i + 1)) → (⊤ : SimpleGraph V).Walk (pt k) (pt N)
  | k, hk, hne =>
    if hlt : k < N then
      SimpleGraph.Walk.cons (hne k hlt) (intervalGridWalk pt N (k + 1) hlt hne)
    else
      (Nat.le_antisymm hk (Nat.not_lt.mp hlt)) ▸ SimpleGraph.Walk.nil

private lemma walkSumPow_intervalGridWalk_le {V : Type*} [PseudoMetricSpace V]
    (S : Set V) [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (pt : ℕ → V) (N : ℕ) (hN : 0 < N) (hne : ∀ i < N, pt i ≠ pt (i + 1))
    (hstep : ∀ i < N, dist (pt i) (pt (i + 1)) ≤ 1 / (N : ℝ)) :
    ∀ k (hk : k ≤ N),
      walkSumPow (⊤ : SimpleGraph V)
        (fun u v ↦ (∫ w : S, |dist u w.1 - dist v w.1| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)))
        2 (intervalGridWalk pt N k hk hne) ≤ ((N - k : ℕ) : ℝ) * (1 / (N : ℝ)) ^ (2 : ℝ) := by
  intro k hk
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp [intervalGridWalk]
  · have ih := walkSumPow_intervalGridWalk_le S μ pt N hN hne hstep (k + 1) hlt
    have hstep_walk : intervalGridWalk pt N k hk hne =
        SimpleGraph.Walk.cons (hne k hlt) (intervalGridWalk pt N (k + 1) hlt hne) := by
      rw [intervalGridWalk]
      exact dite_eq_left_of_eq_true (eq_true hlt)
    rw [hstep_walk, walkSumPow_cons]
    have hint_le : ∫ w : S, |dist (pt k) w.1 - dist (pt (k + 1)) w.1| ^ (2 : ℝ) ∂μ ≤
        (1 / (N : ℝ)) ^ (2 : ℝ) := by
      have h1 : (∫ w : S, |dist (pt k) w.1 - dist (pt (k + 1)) w.1| ^ (2 : ℝ) ∂μ) ≤
          ∫ _ : S, (1 / (N : ℝ)) ^ (2 : ℝ) ∂μ :=
        MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) 2)
          (MeasureTheory.integrable_const _)
          (Filter.Eventually.of_forall fun w ↦ Real.rpow_le_rpow (abs_nonneg _)
            ((abs_dist_sub_le (pt k) (pt (k + 1)) w.1).trans (hstep k hlt)) (by norm_num))
      simpa using h1
    have hint_nonneg : 0 ≤ ∫ w : S, |dist (pt k) w.1 - dist (pt (k + 1)) w.1| ^ (2 : ℝ) ∂μ :=
      MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) 2
    have hpow_edge :
        ((∫ w : S, |dist (pt k) w.1 - dist (pt (k + 1)) w.1| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^
          (2 : ℝ) ≤ (1 / (N : ℝ)) ^ (2 : ℝ) := by
      rwa [one_div, Real.rpow_inv_rpow hint_nonneg (by norm_num)]
    have hcast : ((N - k : ℕ) : ℝ) = 1 + ((N - (k + 1) : ℕ) : ℝ) := by
      have h1 : N - k = 1 + (N - (k + 1)) := by omega
      rw [h1, Nat.cast_add, Nat.cast_one]
    linarith [hpow_edge, ih, show ((N - k : ℕ) : ℝ) * (1 / (N : ℝ)) ^ (2 : ℝ) =
      (1 / (N : ℝ)) ^ (2 : ℝ) + ((N - (k + 1) : ℕ) : ℝ) * (1 / (N : ℝ)) ^ (2 : ℝ) by
        rw [hcast]; ring]
termination_by k _ => N - k

private lemma pAvgShortestPathDist_two_eq_zero_of_subdiv {V : Type*} [PseudoMetricSpace V]
    (hG : (⊤ : SimpleGraph V).Connected)
    (S : Set V) [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ] (v₀ v₁ : V)
    (hsub : ∀ N : ℕ, 0 < N → ∃ pt : ℕ → V, pt 0 = v₀ ∧ pt N = v₁ ∧
      (∀ i < N, pt i ≠ pt (i + 1)) ∧ (∀ i < N, dist (pt i) (pt (i + 1)) ≤ 1 / (N : ℝ))) :
    pAvgShortestPathDist (⊤ : SimpleGraph V) 2 S μ v₀ v₁ = 0 := by
  let w : V → V → ℝ := fun u v ↦ (∫ x : S, |dist u x.1 - dist v x.1| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
  have hw : ∀ u v, 0 ≤ w u v := fun _ _ ↦
    Real.rpow_nonneg (MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) 2) _
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / ε ^ 2)
    have hN_pos : 0 < N := Nat.pos_of_ne_zero fun hN0 ↦ by
      rw [hN0, Nat.cast_zero] at hN_gt
      exact absurd hN_gt (not_lt.mpr (by positivity))
    have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    obtain ⟨pt, hpt0, hptN, hne, hstep⟩ := hsub N hN_pos
    let γ : (⊤ : SimpleGraph V).Walk v₀ v₁ :=
      (intervalGridWalk pt N 0 (Nat.zero_le N) hne).copy hpt0 hptN
    have hsum_le : walkSumPow (⊤ : SimpleGraph V) w 2 γ ≤ 1 / (N : ℝ) := by
      have h0 : walkSumPow (⊤ : SimpleGraph V) w 2 γ ≤ (N : ℝ) * (1 / (N : ℝ)) ^ (2 : ℝ) := by
        simpa [w, γ, Nat.sub_zero] using
          walkSumPow_intervalGridWalk_le S μ pt N hN_pos hne hstep 0 (Nat.zero_le N)
      refine h0.trans_eq ?_
      rw [show (1 / (N : ℝ)) ^ (2 : ℝ) = 1 / (N : ℝ) ^ 2 by norm_num]; field_simp [hN_real.ne']
    have h1 : 1 / (N : ℝ) ≤ ε ^ (2 : ℝ) := by
      have := (one_div_lt_one_div_of_lt (by positivity : 0 < 1 / ε ^ 2) hN_gt).le
      norm_num at this ⊢; exact this
    have hcost_le : walkLpCost (⊤ : SimpleGraph V) w 2 γ ≤ ε := by
      rw [walkLpCost_def]
      calc
        _ ≤ (1 / (N : ℝ)) ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow (walkSumPow_nonneg _ hw 2 γ) hsum_le (by norm_num)
        _ ≤ (ε ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = ε := by rw [one_div, Real.rpow_rpow_inv hε.le (by norm_num)]
    have hle : pAvgShortestPathDist (⊤ : SimpleGraph V) 2 S μ v₀ v₁ ≤ ε :=
      (weightedPShortestPathDist_le_walkLpCost (⊤ : SimpleGraph V) hw 2 γ).trans hcost_le
    linarith
  · exact weightedPShortestPathDist_nonneg (⊤ : SimpleGraph V) hG hw 2 v₀ v₁

/-- Unconditional refutation of the literal statement of Corollary 4.12 (lines 901–903) on a
compact metric graph for $p = 2$: on $V = [0, 1]$ with the complete graph, Euclidean metric
($q_1 = d$), and the globally eccentric $2$-summing index $I(x) = x$, for **every** compact
$S \subseteq V$ and **every** probability measure $\mu$ on $S$, the endpoints $0$ and $1$ satisfy
$d_{2,\mu}(0, 1) = 0$ (via $N$-step subdivisions of step $1/N$), yet $I(0) \ne I(1)$, so no
$I$-constant walk connects $0$ and $1$. -/
theorem infinite_graph_corollary_4_12_refutation :
    ∃ (V : Type) (G : SimpleGraph V) (inst : MetricSpace V) (I : V → ℝ),
      @CompactSpace V inst.toUniformSpace.toTopologicalSpace ∧
      G.Connected ∧
      (∀ u v : V,
        weightedPShortestPathDist G (fun a b ↦ @dist V inst.toDist a b) 1 u v =
          @dist V inst.toDist u v) ∧
      @IsEccentricPSumming V ℝ inst.toPseudoMetricSpace _ 2 I 1 ∧
      ∀ (S : Set V) (mS : MeasurableSpace S) (μ : @Measure S mS),
        @IsCompact V inst.toUniformSpace.toTopologicalSpace S →
        @IsProbabilityMeasure S mS μ →
        ∃ v₁ v₂ : V,
          @pAvgShortestPathDist V G inst.toPseudoMetricSpace 2 S mS μ v₁ v₂ = 0 ∧
          ¬ ∃ γ : G.Walk v₁ v₂, ∀ v ∈ γ.support, I v = I v₁ ∧ I v = I v₂ := by
  let V := Set.Icc (0 : ℝ) 1
  let G : SimpleGraph V := ⊤
  let inst : MetricSpace V := inferInstance
  let I : V → ℝ := fun x ↦ x.1
  let v₀ : V := ⟨0, le_rfl, zero_le_one⟩
  let v₁ : V := ⟨1, zero_le_one, le_rfl⟩
  have hG : G.Connected := SimpleGraph.connected_top
  refine ⟨V, G, inst, I, inferInstance, hG, weightedPShortestPathDist_top_one_eq_dist hG, ?_, ?_⟩
  · refine ⟨zero_le_one, fun n x₁ x₂ ↦ ?_⟩
    simp only [one_mul, seqAbsClose_def, Function.comp_apply, Real.dist_eq]
    have hsum : ∑ i : Fin n, |I (x₁ i) - I (x₂ i)| ^ (2 : ℝ) =
        ∑ i : Fin n, |dist (x₁ i) v₀ - dist (x₂ i) v₀| ^ (2 : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hx₁ : dist (x₁ i) v₀ = (x₁ i).1 := by
        simp [Subtype.dist_eq, v₀, abs_of_nonneg (x₁ i).2.1]
      have hx₂ : dist (x₂ i) v₀ = (x₂ i).1 := by
        simp [Subtype.dist_eq, v₀, abs_of_nonneg (x₂ i).2.1]
      rw [hx₁, hx₂]
    rw [hsum, seqEccClose_def]
    exact le_csSup (bddAbove_seqEccClose (by norm_num) Set.univ x₁ x₂) ⟨⟨v₀, Set.mem_univ v₀⟩, rfl⟩
  · intro S mS μ _ hμ
    refine ⟨v₀, v₁, pAvgShortestPathDist_two_eq_zero_of_subdiv hG S μ v₀ v₁ fun N hN_pos ↦ ?_, ?_⟩
    · have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      let pt : ℕ → V := fun k ↦
        ⟨min ((k : ℝ) / N) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
      refine ⟨pt, by ext; simp [pt, v₀], by ext; simp [pt, v₁, div_self hN_real.ne'], ?_, ?_⟩
      · intro i hi hEq
        have hv := congrArg Subtype.val hEq
        have hi1 : (i : ℝ) / N ≤ 1 := (div_le_one hN_real).mpr (Nat.cast_le.mpr hi.le)
        have hi2 : ((i + 1 : ℕ) : ℝ) / N ≤ 1 := (div_le_one hN_real).mpr (Nat.cast_le.mpr hi)
        simp only [pt, min_eq_left hi1, min_eq_left hi2] at hv
        have hlt : (i : ℝ) / N < ((i + 1 : ℕ) : ℝ) / N :=
          div_lt_div_of_pos_right (by push_cast; linarith) hN_real
        linarith
      · intro i hi
        have hi1 : (i : ℝ) / N ≤ 1 := (div_le_one hN_real).mpr (Nat.cast_le.mpr hi.le)
        have hi2 : ((i + 1 : ℕ) : ℝ) / N ≤ 1 := (div_le_one hN_real).mpr (Nat.cast_le.mpr hi)
        simp only [pt, Subtype.dist_eq, Real.dist_eq, min_eq_left hi1, min_eq_left hi2]
        rw [abs_sub_comm, show ((i + 1 : ℕ) : ℝ) / N - (i : ℝ) / N = 1 / (N : ℝ) by
          push_cast; ring, abs_of_nonneg (by positivity)]
    · rintro ⟨γ, hγ⟩
      have heq := (hγ v₁ γ.end_mem_support).1
      simp only [I, v₀, v₁] at heq
      norm_num at heq

/-- Countable-graph refutation of the literal statement of Corollary 4.12 (lines 901–903) for
$p = 2$: on the countable metric graph $V = \mathbb{Q} \cap [0, 1]$ with the complete graph,
Euclidean metric ($q_1 = d$), compact singleton $K = \{0\}$, and $K$-eccentric $2$-summing index
$I(x) = x$, for **every** compact $S \subseteq V$ and **every** probability measure $\mu$ on $S$,
we have $d_{2,\mu}(0, 1) = 0$ while $I(0) \ne I(1)$. -/
theorem countable_graph_corollary_4_12_refutation :
    ∃ (V : Type) (G : SimpleGraph V) (inst : MetricSpace V) (K : Set V) (I : V → ℝ),
      Countable V ∧
      G.Connected ∧
      @IsCompact V inst.toUniformSpace.toTopologicalSpace K ∧
      K.Nonempty ∧
      (∀ u v : V,
        weightedPShortestPathDist G (fun a b ↦ @dist V inst.toDist a b) 1 u v =
          @dist V inst.toDist u v) ∧
      @IsEccentricPSummingOn V ℝ inst.toPseudoMetricSpace _ 2 K I 1 ∧
      ∀ (S : Set V) (mS : MeasurableSpace S) (μ : @Measure S mS),
        @IsCompact V inst.toUniformSpace.toTopologicalSpace S →
        @IsProbabilityMeasure S mS μ →
        ∃ v₁ v₂ : V,
          @pAvgShortestPathDist V G inst.toPseudoMetricSpace 2 S mS μ v₁ v₂ = 0 ∧
          ¬ ∃ γ : G.Walk v₁ v₂, ∀ v ∈ γ.support, I v = I v₁ ∧ I v = I v₂ := by
  let V := Set.Icc (0 : ℚ) 1
  let G : SimpleGraph V := ⊤
  let inst : MetricSpace V := inferInstance
  let I : V → ℝ := fun x ↦ (x.1 : ℝ)
  let v₀ : V := ⟨0, le_rfl, zero_le_one⟩
  let v₁ : V := ⟨1, zero_le_one, le_rfl⟩
  let K : Set V := {v₀}
  have hG : G.Connected := SimpleGraph.connected_top
  refine ⟨V, G, inst, K, I, inferInstance, hG, isCompact_singleton, ⟨v₀, rfl⟩,
    weightedPShortestPathDist_top_one_eq_dist hG, ?_, ?_⟩
  · refine ⟨zero_le_one, fun n x₁ x₂ ↦ ?_⟩
    simp only [one_mul, seqAbsClose_def, Function.comp_apply, Real.dist_eq]
    have hsum : ∑ i : Fin n, |I (x₁ i) - I (x₂ i)| ^ (2 : ℝ) =
        ∑ i : Fin n, |dist (x₁ i) v₀ - dist (x₂ i) v₀| ^ (2 : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hx₁ : dist (x₁ i) v₀ = I (x₁ i) := by
        rw [Subtype.dist_eq, Rat.dist_eq]
        simp only [I, v₀, Rat.cast_zero, sub_zero]
        exact abs_of_nonneg (Rat.cast_nonneg.mpr (x₁ i).2.1)
      have hx₂ : dist (x₂ i) v₀ = I (x₂ i) := by
        rw [Subtype.dist_eq, Rat.dist_eq]
        simp only [I, v₀, Rat.cast_zero, sub_zero]
        exact abs_of_nonneg (Rat.cast_nonneg.mpr (x₂ i).2.1)
      rw [hx₁, hx₂]
    rw [hsum, seqEccClose_def]
    exact le_csSup (bddAbove_seqEccClose (by norm_num) K x₁ x₂) ⟨⟨v₀, rfl⟩, rfl⟩
  · intro S mS μ _ hμ
    refine ⟨v₀, v₁, pAvgShortestPathDist_two_eq_zero_of_subdiv hG S μ v₀ v₁ fun N hN_pos ↦ ?_, ?_⟩
    · have hN_q : (0 : ℚ) < N := Nat.cast_pos.mpr hN_pos
      let pt : ℕ → V := fun k ↦
        ⟨min ((k : ℚ) / N) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
      refine ⟨pt, by ext; simp [pt, v₀], by ext; simp [pt, v₁, div_self hN_q.ne'], ?_, ?_⟩
      · intro i hi hEq
        have hv := congrArg Subtype.val hEq
        have hi1 : (i : ℚ) / N ≤ 1 := (div_le_one hN_q).mpr (Nat.cast_le.mpr hi.le)
        have hi2 : ((i + 1 : ℕ) : ℚ) / N ≤ 1 := (div_le_one hN_q).mpr (Nat.cast_le.mpr hi)
        simp only [pt, min_eq_left hi1, min_eq_left hi2] at hv
        have hlt : (i : ℚ) / N < ((i + 1 : ℕ) : ℚ) / N :=
          div_lt_div_of_pos_right (by push_cast; linarith) hN_q
        linarith
      · intro i hi
        have hi1 : (i : ℚ) / N ≤ 1 := (div_le_one hN_q).mpr (Nat.cast_le.mpr hi.le)
        have hi2 : ((i + 1 : ℕ) : ℚ) / N ≤ 1 := (div_le_one hN_q).mpr (Nat.cast_le.mpr hi)
        rw [Subtype.dist_eq, Rat.dist_eq]
        simp only [pt, min_eq_left hi1, min_eq_left hi2]
        push_cast
        rw [abs_sub_comm, show ((i : ℝ) + 1) / N - (i : ℝ) / N = 1 / (N : ℝ) by ring,
          abs_of_nonneg (by positivity)]
    · rintro ⟨γ, hγ⟩
      have heq := (hγ v₁ γ.end_mem_support).1
      simp only [I, v₀, v₁, Rat.cast_zero, Rat.cast_one] at heq
      norm_num at heq

end InfiniteCounterexample

end BestPathEstimate

end Papers.arxiv_2410_21082
