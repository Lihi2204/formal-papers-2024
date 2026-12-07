module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, and Lejla
Smajlović, "Constructing heat kernels on infinite graphs", arXiv:2404.11535 (v2),
https://arxiv.org/abs/2404.11535. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11535.ParametrixTheorem
public import PaperLib.Combinatorics.WeightedGraph.Metric

/-!
# Uniformly Lower-Bounded Graph Metrics and Laplacian-Adapted Distances

This module formalizes Section 6.1 (`main.tex:984–1043`) and Section 7.2
(`main.tex:1171–1205`) of `arXiv:2404.11535v2`:

- **Uniformly lower-bounded graph metrics (Eq. (22), `main.tex:988`)**:
  `LowerBoundedGraphMetric` and constructor `LowerBoundedGraphMetric.ofEdgeWeight`.
- **Combinatorial graph distance (Section 6.1.1, `main.tex:995–1008`)**: `combGraphDist`,
  `exists_walk_length_eq_combGraphDist`, and `mul_combGraphDist_le_weightedDist`.
- **Laplacian-adapted metrics (`main.tex:1010–1043`)**: `normalizedCombGraphDist` with
  Eq. (23) (`normalizedCombGraphDist_adapted_le`), `degenerateConductanceDist`,
  and `laplacianAdaptedDist` (`laplacianAdaptedDist_adapted_le`).
- **Edge-weighted graph distance under `(E1)` (`main.tex:1171–1205`)**:
  `HasEdgeWeightLowerBound` and `edgeWeightedGraphDist`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.11535v2`):
- Section 6.1 (`main.tex:984–1043`): uniformly lower-bounded graph
  metrics (Eq. (22), `main.tex:988`), combinatorial distance $d_G$, normalized
  combinatorial distance $\rho_G$ (Eq. (23), `main.tex:1023`), degenerate conductance metric
  $d_\theta^w$, and Laplacian-adapted path metric $\tilde{d}_G$.
- Section 7.2 (`main.tex:1171–1205`): `(E1)` and the
  edge-weighted graph distance $\tilde{d}_G$.
-/

public section

namespace Papers.arxiv_2404_11535

open WeightedGraph

/-! ### 1. Uniformly Lower-Bounded Graph Metrics (Eq. (22), `main.tex:988`) -/

section LowerBoundedMetric

/-- A graph metric $d : V \times V \to [0, \infty)$ uniformly bounded from below off the
diagonal: $d(x, y) \ge \delta > 0$ for all $x \ne y$ (Eq. (22), `main.tex:988`). -/
structure LowerBoundedGraphMetric (V : Type*) where
  /-- Distance function $d(x, y)$. -/
  dist : V → V → ℝ
  /-- Nonnegativity $0 \le d(x, y)$. -/
  dist_nonneg : ∀ x y : V, 0 ≤ dist x y
  /-- Zero diagonal $d(x, x) = 0$. -/
  dist_self : ∀ x : V, dist x x = 0
  /-- Symmetry $d(x, y) = d(y, x)$. -/
  dist_symm : ∀ x y : V, dist x y = dist y x
  /-- Triangle inequality $d(x, z) \le d(x, y) + d(y, z)$. -/
  dist_triangle : ∀ x y z : V, dist x z ≤ dist x y + dist y z
  /-- Uniform positive lower bound $\delta > 0$ off the diagonal. -/
  delta : ℝ
  /-- Positivity of $\delta$. -/
  delta_pos : 0 < delta
  /-- Lower bound $d(x, y) \ge \delta$ for $x \ne y$. -/
  delta_le_of_ne : ∀ x y : V, x ≠ y → delta ≤ dist x y

namespace LowerBoundedGraphMetric

variable {V : Type*} (d : LowerBoundedGraphMetric V)

lemma dist_pos_of_ne {x y : V} (h : x ≠ y) : 0 < d.dist x y :=
  d.delta_pos.trans_le (d.delta_le_of_ne x y h)

@[simp, grind =]
lemma dist_eq_zero_iff (x y : V) : d.dist x y = 0 ↔ x = y :=
  ⟨fun h ↦ by by_contra hne; exact (d.dist_pos_of_ne hne).ne' h, fun h ↦ h ▸ d.dist_self x⟩

/-- Construct a `LowerBoundedGraphMetric` from a symmetric edge cost $c$ on a connected simple
graph $G$ with $c(u, v) \ge \delta > 0$ along every edge. -/
noncomputable def ofEdgeWeight (G : SimpleGraph V) (hG : G.Connected)
    (c : V → V → ℝ) (hc_symm : ∀ x y : V, c x y = c y x)
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le : ∀ x y : V, G.Adj x y → δ ≤ c x y) :
    LowerBoundedGraphMetric V where
  dist := G.weightedDist c
  dist_nonneg := SimpleGraph.weightedDist_nonneg fun _ _ h ↦ (hδ_pos.trans_le (hδ_le _ _ h)).le
  dist_self := SimpleGraph.weightedDist_self fun _ _ h ↦ (hδ_pos.trans_le (hδ_le _ _ h)).le
  dist_symm := SimpleGraph.weightedDist_symm hc_symm
  dist_triangle := SimpleGraph.weightedDist_triangle hG fun _ _ h ↦
    (hδ_pos.trans_le (hδ_le _ _ h)).le
  delta := δ
  delta_pos := hδ_pos
  delta_le_of_ne x y hxy := by
    refine le_csInf (let ⟨p⟩ := hG x y; ⟨p.weight c, p, rfl⟩) ?_
    rintro _ ⟨p, rfl⟩
    cases p with
    | nil => exact absurd rfl hxy
    | cons hadj q =>
      have hq := q.weight_nonneg fun _ _ h' ↦ (hδ_pos.trans_le (hδ_le _ _ h')).le
      rw [SimpleGraph.Walk.weight_cons]; linarith [hδ_le _ _ hadj]

lemma ofEdgeWeight_apply (G : SimpleGraph V) (hG : G.Connected)
    (c : V → V → ℝ) (hc_symm : ∀ x y : V, c x y = c y x)
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le : ∀ x y : V, G.Adj x y → δ ≤ c x y) (x y : V) :
    (ofEdgeWeight G hG c hc_symm δ hδ_pos hδ_le).dist x y = G.weightedDist c x y := by rfl

end LowerBoundedGraphMetric

end LowerBoundedMetric

/-! ### 2. Concrete Graph Distance Metrics (`main.tex:995–1043, 1171–1205`) -/

section GraphMetrics

private lemma weightedDegree_pos_of_connected {V : Type*} {w : V → V → ℝ}
    (hw : IsGraphWeight w) (hconn : (supportGraph w hw).Connected)
    [Infinite V] (x : V) : 0 < weightedDegree w x := by
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨p⟩ := hconn x y
  cases p with
  | nil => exact absurd rfl hy
  | @cons _ z _ hadj _ =>
    exact ((supportGraph_adj w hw x z).mp hadj).trans_le
      ((hw.summable x).le_tsum z fun _ _ ↦ hw.nonneg x _)

private lemma walk_weight_one_eq_length {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) : p.weight (fun _ _ ↦ 1) = (p.length : ℝ) := by
  induction p with
  | nil => simp
  | cons _ p ih => simp [ih, add_comm]

private lemma mul_length_le_walk_weight {V : Type*} {G : SimpleGraph V}
    {c : V → V → ℝ} {c₀ : ℝ} (hstep : ∀ u v : V, G.Adj u v → c₀ ≤ c u v)
    {u v : V} (p : G.Walk u v) : c₀ * (p.length : ℝ) ≤ p.weight c := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one,
      SimpleGraph.Walk.weight_cons]
    linarith [hstep _ _ hadj]

/-- **Combinatorial graph distance** $d_G$ (`main.tex:995–1008`): minimal path length in
`supportGraph w hw`, satisfying $d_G(x, y) \ge 1$ for $x \ne y$. -/
noncomputable def combGraphDist {V : Type*} (w : V → V → ℝ) (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) : LowerBoundedGraphMetric V :=
  LowerBoundedGraphMetric.ofEdgeWeight (supportGraph w hw) hconn (fun _ _ ↦ 1)
    (fun _ _ ↦ rfl) 1 zero_lt_one (fun _ _ _ ↦ le_rfl)

@[simp, grind =]
lemma combGraphDist_delta {V : Type*} (w : V → V → ℝ) (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) : (combGraphDist w hw hconn).delta = 1 := by rfl

lemma combGraphDist_apply {V : Type*} (w : V → V → ℝ) (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) (u v : V) :
    (combGraphDist w hw hconn).dist u v =
      (supportGraph w hw).weightedDist (fun _ _ ↦ 1) u v := by rfl

lemma exists_walk_length_eq_combGraphDist {V : Type*} {w : V → V → ℝ}
    (hw : IsGraphWeight w) (hconn : (supportGraph w hw).Connected) (u v : V) :
    ∃ (m : ℕ) (p : (supportGraph w hw).Walk u v),
      p.length = m ∧ (combGraphDist w hw hconn).dist u v = (m : ℝ) := by
  classical
  have hex : ∃ n : ℕ, ∃ p : (supportGraph w hw).Walk u v, p.length = n :=
    let ⟨p⟩ := hconn u v; ⟨p.length, p, rfl⟩
  let m : ℕ := Nat.find hex
  obtain ⟨p, hp⟩ := Nat.find_spec hex
  refine ⟨m, p, hp, le_antisymm ?_ ?_⟩
  · have hle := SimpleGraph.weightedDist_le_weight
      (G := supportGraph w hw) (w := fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_le_one) p
    rwa [walk_weight_one_eq_length, hp] at hle
  · refine le_csInf ⟨(m : ℝ), p, by rw [walk_weight_one_eq_length, hp]⟩ ?_
    rintro _ ⟨q, rfl⟩; rw [walk_weight_one_eq_length]
    exact Nat.cast_le.mpr (Nat.find_min' hex ⟨q, rfl⟩)

lemma mul_combGraphDist_le_weightedDist {V : Type*} {w : V → V → ℝ}
    (hw : IsGraphWeight w) (hconn : (supportGraph w hw).Connected)
    {c : V → V → ℝ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hstep : ∀ u v : V, (supportGraph w hw).Adj u v → c₀ ≤ c u v) (x y : V) :
    c₀ * (combGraphDist w hw hconn).dist x y ≤ (supportGraph w hw).weightedDist c x y := by
  obtain ⟨m, p, _, hm⟩ := exists_walk_length_eq_combGraphDist hw hconn x y
  refine le_csInf ⟨p.weight c, p, rfl⟩ ?_
  rintro _ ⟨q, rfl⟩
  have hlen : m ≤ q.length := by
    have hq := SimpleGraph.weightedDist_le_weight
      (G := supportGraph w hw) (w := fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_le_one) q
    dsimp only [combGraphDist, LowerBoundedGraphMetric.ofEdgeWeight] at hm
    rw [walk_weight_one_eq_length, hm] at hq; exact Nat.cast_le.mp hq
  calc c₀ * (combGraphDist w hw hconn).dist x y = c₀ * (m : ℝ) := by rw [hm]
    _ ≤ c₀ * (q.length : ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlen) hc₀
    _ ≤ q.weight c := mul_length_le_walk_weight hstep q

private lemma adapted_le_of_adj_bound {V : Type*} (w : V → V → ℝ) (θ : V → ℝ)
    [hG : IsInfiniteWeightedGraph V w θ] (d : V → V → ℝ) (x : V)
    (hadj_sq : ∀ y : V, w x y ≠ 0 → (d x y) ^ 2 ≤ θ x / weightedDegree w x) :
    (θ x)⁻¹ * ∑' y : V, (d x y) ^ 2 * w x y ≤ 1 := by
  have : Infinite V := hG.infinite
  have hμ_pos := weightedDegree_pos_of_connected hG.graphWeight hG.connected x
  have hterm : ∀ y : V, (d x y) ^ 2 * w x y ≤ (θ x / weightedDegree w x) * w x y := fun y ↦ by
    by_cases hw0 : w x y = 0
    · simp [hw0]
    · exact mul_le_mul_of_nonneg_right (hadj_sq y hw0) (hG.graphWeight.nonneg x y)
  have hsum := (hG.graphWeight.summable x).mul_left (θ x / weightedDegree w x)
  have hts : (∑' y : V, (d x y) ^ 2 * w x y) ≤ (θ x / weightedDegree w x) * weightedDegree w x := by
    rw [weightedDegree_def, ← tsum_mul_left]
    exact (Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (sq_nonneg _) (hG.graphWeight.nonneg x y)) hterm hsum).tsum_le_tsum
      hterm hsum
  calc (θ x)⁻¹ * ∑' y : V, (d x y) ^ 2 * w x y
      ≤ (θ x)⁻¹ * ((θ x / weightedDegree w x) * weightedDegree w x) :=
        mul_le_mul_of_nonneg_left hts (inv_nonneg.mpr (hG.weight_nonneg x))
    _ = 1 := by field_simp [(hG.weight_pos x).ne', hμ_pos.ne']

/-- **Normalized combinatorial graph distance** $\rho_G := A(G, w, \theta)^{-1/2} d_G$
(`main.tex:1014–1028`), uniformly bounded below by $M^{-1/2}$ under `(G1)`. -/
noncomputable def normalizedCombGraphDist {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) (M : ℝ)
    [hG : IsInfiniteWeightedGraph V w θ] [hbd : IsLaplacianBounded w θ M] :
    LowerBoundedGraphMetric V where
  dist x y := (Real.sqrt (laplacianSupRatio w θ))⁻¹ *
    (combGraphDist w hG.graphWeight hG.connected).dist x y
  dist_nonneg x y := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    ((combGraphDist w hG.graphWeight hG.connected).dist_nonneg x y)
  dist_self x := by simp [(combGraphDist w hG.graphWeight hG.connected).dist_self x]
  dist_symm x y := by rw [(combGraphDist w hG.graphWeight hG.connected).dist_symm x y]
  dist_triangle x y z := by
    have htri := (combGraphDist w hG.graphWeight hG.connected).dist_triangle x y z
    exact (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq
      (mul_add _ _ _)
  delta := (Real.sqrt M)⁻¹
  delta_pos := inv_pos.mpr (Real.sqrt_pos.mpr hbd.bound_pos)
  delta_le_of_ne x y hxy := by
    have hinv_le : (Real.sqrt M)⁻¹ ≤ (Real.sqrt (laplacianSupRatio w θ))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (laplacianSupRatio_pos M))
        (Real.sqrt_le_sqrt (laplacianSupRatio_le (w := w) (θ := θ) (M := M)))
    have hd_ge := (combGraphDist w hG.graphWeight hG.connected).delta_le_of_ne x y hxy
    rw [combGraphDist_delta] at hd_ge
    exact hinv_le.trans (le_mul_of_one_le_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) hd_ge)

@[simp, grind =]
lemma normalizedCombGraphDist_dist {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) (M : ℝ)
    [hG : IsInfiniteWeightedGraph V w θ] [IsLaplacianBounded w θ M] (x y : V) :
    (normalizedCombGraphDist w θ M).dist x y =
      (Real.sqrt (laplacianSupRatio w θ))⁻¹ *
        (combGraphDist w hG.graphWeight hG.connected).dist x y := by rfl

@[simp, grind =]
lemma normalizedCombGraphDist_delta {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) (M : ℝ)
    [IsInfiniteWeightedGraph V w θ] [IsLaplacianBounded w θ M] :
    (normalizedCombGraphDist w θ M).delta = (Real.sqrt M)⁻¹ := by rfl

/-- **Laplacian-adapted inequality** (Eq. (23), `main.tex:1023–1025`):
$\theta(x)^{-1} \sum_{y \in V} \rho_G(x, y)^2 w(x, y) \le 1$ at every vertex $x \in V$. -/
theorem normalizedCombGraphDist_adapted_le {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) (M : ℝ)
    [hG : IsInfiniteWeightedGraph V w θ] [IsLaplacianBounded w θ M] (x : V) :
    (θ x)⁻¹ * ∑' y : V, ((normalizedCombGraphDist w θ M).dist x y) ^ 2 * w x y ≤ 1 := by
  have : Infinite V := hG.infinite
  have hA_pos : 0 < laplacianSupRatio w θ := laplacianSupRatio_pos M
  have hμ_pos := weightedDegree_pos_of_connected hG.graphWeight hG.connected x
  refine adapted_le_of_adj_bound w θ _ x fun y hw0 ↦ ?_
  have hadj : (supportGraph w hG.graphWeight).Adj x y :=
    lt_of_le_of_ne (hG.graphWeight.nonneg x y) (Ne.symm hw0)
  have hd_le : (combGraphDist w hG.graphWeight hG.connected).dist x y ≤ 1 :=
    SimpleGraph.weightedDist_adj_le (fun _ _ _ ↦ zero_le_one) hadj
  have hd_nn := (combGraphDist w hG.graphWeight hG.connected).dist_nonneg x y
  have hsq_le : ((normalizedCombGraphDist w θ M).dist x y) ^ 2 ≤ (laplacianSupRatio w θ)⁻¹ := by
    dsimp only [normalizedCombGraphDist]; rw [mul_pow, inv_pow, Real.sq_sqrt hA_pos.le]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hA_pos.le) (by nlinarith)
  have hinv_le : (laplacianSupRatio w θ)⁻¹ ≤ θ x / weightedDegree w x := by
    rw [inv_le_comm₀ hA_pos (div_pos (hG.weight_pos x) hμ_pos), inv_div]
    exact ratio_le_laplacianSupRatio (w := w) (θ := θ) M x
  exact hsq_le.trans hinv_le

/-- Edge cost $\sqrt{\min(1, \min(\theta(u), \theta(v)) / w(u, v))}$ for the degenerate
conductance intrinsic metric $d_\theta^w$ (`main.tex:1032`). -/
noncomputable def degenerateConductanceEdgeCost {V : Type*} (w : V → V → ℝ) (θ : V → ℝ)
    (u v : V) : ℝ :=
  Real.sqrt (min 1 (min (θ u) (θ v) / w u v))

lemma degenerateConductanceEdgeCost_ge {V : Type*} {w : V → V → ℝ} {θ : V → ℝ} (M : ℝ)
    [hG : IsInfiniteWeightedGraph V w θ] [hbd : IsLaplacianBounded w θ M]
    (u v : V) (hadj : (supportGraph w hG.graphWeight).Adj u v) :
    Real.sqrt (min 1 M⁻¹) ≤ degenerateConductanceEdgeCost w θ u v := by
  have hw_pos : 0 < w u v := (supportGraph_adj w hG.graphWeight u v).mp hadj
  have hM_pos : 0 < M := hbd.bound_pos
  have hu_le : w u v ≤ M * θ u :=
    ((hG.graphWeight.summable u).le_tsum v fun _ _ ↦ hG.graphWeight.nonneg u _).trans
      (weightedDegree_le_mul_theta (w := w) (θ := θ) M hG.weight_pos u)
  have hv_le : w u v ≤ M * θ v := by
    rw [hG.graphWeight.symm u v]
    exact ((hG.graphWeight.summable v).le_tsum u fun _ _ ↦ hG.graphWeight.nonneg v _).trans
      (weightedDegree_le_mul_theta (w := w) (θ := θ) M hG.weight_pos v)
  have hmin_le : w u v ≤ M * min (θ u) (θ v) := by
    rw [mul_min_of_nonneg _ _ hM_pos.le]; exact le_min hu_le hv_le
  have hinv_le : M⁻¹ ≤ min (θ u) (θ v) / w u v := by
    rw [le_div_iff₀ hw_pos, inv_mul_eq_div, div_le_iff₀ hM_pos]; linarith
  exact Real.sqrt_le_sqrt (min_le_min le_rfl hinv_le)

/-- **Degenerate conductance intrinsic metric** $d_\theta^w$ (`main.tex:1030–1034`). -/
noncomputable def degenerateConductanceDist {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) (M : ℝ)
    [hG : IsInfiniteWeightedGraph V w θ] [hbd : IsLaplacianBounded w θ M] :
    LowerBoundedGraphMetric V :=
  LowerBoundedGraphMetric.ofEdgeWeight (supportGraph w hG.graphWeight) hG.connected
    (degenerateConductanceEdgeCost w θ)
    (fun u v ↦ by
      dsimp only [degenerateConductanceEdgeCost]
      rw [min_comm (θ u) (θ v), hG.graphWeight.symm u v, min_comm])
    (Real.sqrt (min 1 M⁻¹))
    (Real.sqrt_pos.mpr (lt_min zero_lt_one (inv_pos.mpr hbd.bound_pos)))
    (degenerateConductanceEdgeCost_ge M)

lemma degenerateConductanceDist_dist {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) (M : ℝ)
    [hG : IsInfiniteWeightedGraph V w θ] [hbd : IsLaplacianBounded w θ M] (x y : V) :
    (degenerateConductanceDist w θ M).dist x y =
      (supportGraph w hG.graphWeight).weightedDist (degenerateConductanceEdgeCost w θ) x y := by
  rfl

/-- Edge cost $\min(1, \sqrt{\min(\theta(u)/\mu(u), \theta(v)/\mu(v))})$ for the Laplacian-adapted
path metric $\tilde{d}_G$ (`main.tex:1040–1042`). -/
noncomputable def laplacianAdaptedEdgeCost {V : Type*} (w : V → V → ℝ) (θ : V → ℝ)
    (u v : V) : ℝ :=
  min 1 (Real.sqrt (min (θ u / weightedDegree w u) (θ v / weightedDegree w v)))

lemma laplacianAdaptedEdgeCost_ge {V : Type*} {w : V → V → ℝ} {θ : V → ℝ} (M : ℝ)
    [hG : IsInfiniteWeightedGraph V w θ] [hbd : IsLaplacianBounded w θ M]
    (u v : V) (_ : (supportGraph w hG.graphWeight).Adj u v) :
    min 1 (Real.sqrt M⁻¹) ≤ laplacianAdaptedEdgeCost w θ u v := by
  have : Infinite V := hG.infinite
  have hinv_z : ∀ z : V, M⁻¹ ≤ θ z / weightedDegree w z := fun z ↦ by
    have hμ_pos := weightedDegree_pos_of_connected hG.graphWeight hG.connected z
    have hle := weightedDegree_le_mul_theta (w := w) (θ := θ) M hG.weight_pos z
    rw [le_div_iff₀ hμ_pos, inv_mul_eq_div, div_le_iff₀ hbd.bound_pos]; linarith
  exact min_le_min le_rfl (Real.sqrt_le_sqrt (le_min (hinv_z u) (hinv_z v)))

/-- **Laplacian-adapted path metric** $\tilde{d}_G$ (`main.tex:1038–1043`). -/
noncomputable def laplacianAdaptedDist {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) (M : ℝ)
    [hG : IsInfiniteWeightedGraph V w θ] [hbd : IsLaplacianBounded w θ M] :
    LowerBoundedGraphMetric V :=
  LowerBoundedGraphMetric.ofEdgeWeight (supportGraph w hG.graphWeight) hG.connected
    (laplacianAdaptedEdgeCost w θ)
    (fun u v ↦ by dsimp only [laplacianAdaptedEdgeCost]; rw [min_comm (θ u / weightedDegree w u)])
    (min 1 (Real.sqrt M⁻¹))
    (lt_min zero_lt_one (Real.sqrt_pos.mpr (inv_pos.mpr hbd.bound_pos)))
    (laplacianAdaptedEdgeCost_ge M)

lemma laplacianAdaptedDist_dist {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) (M : ℝ)
    [hG : IsInfiniteWeightedGraph V w θ] [hbd : IsLaplacianBounded w θ M] (x y : V) :
    (laplacianAdaptedDist w θ M).dist x y =
      (supportGraph w hG.graphWeight).weightedDist (laplacianAdaptedEdgeCost w θ) x y := by
  rfl

/-- The path metric $\tilde{d}_G$ is adapted to the Laplacian $\Delta_G$ (`main.tex:1038`). -/
theorem laplacianAdaptedDist_adapted_le {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) (M : ℝ)
    [hG : IsInfiniteWeightedGraph V w θ] [hbd : IsLaplacianBounded w θ M] (x : V) :
    (θ x)⁻¹ * ∑' y : V, ((laplacianAdaptedDist w θ M).dist x y) ^ 2 * w x y ≤ 1 := by
  have : Infinite V := hG.infinite
  have hμ_pos := weightedDegree_pos_of_connected hG.graphWeight hG.connected x
  refine adapted_le_of_adj_bound w θ _ x fun y hw0 ↦ ?_
  have hadj : (supportGraph w hG.graphWeight).Adj x y :=
    lt_of_le_of_ne (hG.graphWeight.nonneg x y) (Ne.symm hw0)
  have hd_le : (laplacianAdaptedDist w θ M).dist x y ≤ Real.sqrt (θ x / weightedDegree w x) :=
    (SimpleGraph.weightedDist_adj_le (fun _ _ hadj' ↦
      ((lt_min zero_lt_one (Real.sqrt_pos.mpr (inv_pos.mpr hbd.bound_pos))).trans_le
        (laplacianAdaptedEdgeCost_ge M _ _ hadj')).le) hadj).trans
      ((min_le_right _ _).trans (Real.sqrt_le_sqrt (min_le_left _ _)))
  have hd_nn := (laplacianAdaptedDist w θ M).dist_nonneg x y
  exact (by nlinarith : ((laplacianAdaptedDist w θ M).dist x y) ^ 2 ≤
    (Real.sqrt (θ x / weightedDegree w x)) ^ 2).trans_eq
    (Real.sq_sqrt (div_nonneg (hG.weight_nonneg x) hμ_pos.le))

/-- Condition `(E1)` (`main.tex:1176–1180`): uniform positive lower bound $\tilde{\delta} > 0$
on all nonzero edge weights $w(x, y) \ne 0$. -/
class HasEdgeWeightLowerBound {V : Type*} (w : V → V → ℝ) (δ_tilde : ℝ) : Prop where
  /-- Strict positivity of $\tilde{\delta}$. -/
  lower_pos : 0 < δ_tilde
  /-- Uniform lower bound $\tilde{\delta} \le w(x, y)$ whenever $w(x, y) \ne 0$. -/
  lower_le : ∀ x y : V, w x y ≠ 0 → δ_tilde ≤ w x y

/-- **Edge-weighted graph distance** $\tilde{d}_G$ under `(E1)` (`main.tex:1190–1205`),
bounded below by $\tilde{\delta}$ off the diagonal. -/
noncomputable def edgeWeightedGraphDist {V : Type*} (w : V → V → ℝ) (δ_tilde : ℝ)
    (hw : IsGraphWeight w) (hconn : (supportGraph w hw).Connected)
    [hE1 : HasEdgeWeightLowerBound w δ_tilde] : LowerBoundedGraphMetric V :=
  LowerBoundedGraphMetric.ofEdgeWeight (supportGraph w hw) hconn w hw.symm
    δ_tilde hE1.lower_pos
    (fun x y hadj ↦ hE1.lower_le x y ((supportGraph_adj w hw x y).mp hadj).ne')

lemma edgeWeightedGraphDist_dist {V : Type*} (w : V → V → ℝ) (δ_tilde : ℝ)
    (hw : IsGraphWeight w) (hconn : (supportGraph w hw).Connected)
    [hE1 : HasEdgeWeightLowerBound w δ_tilde] (x y : V) :
    (edgeWeightedGraphDist w δ_tilde hw hconn).dist x y =
      (supportGraph w hw).weightedDist w x y := by
  rfl

/-- The integer line graph on $\mathbb{Z}$ with unit edge weights satisfies `(E1)` with
$\tilde{\delta} = 1 / 2$. -/
theorem intLine_hasEdgeWeightLowerBound :
    HasEdgeWeightLowerBound (simpleGraphWeight SimpleGraph.intLineGraph) (1 / 2) where
  lower_pos := by norm_num
  lower_le x y hne := by
    have hadj : SimpleGraph.intLineGraph.Adj x y := by
      by_contra hnadj
      exact hne (simpleGraphWeight_of_not_adj hnadj)
    rw [simpleGraphWeight_of_adj hadj]
    norm_num

end GraphMetrics

end Papers.arxiv_2404_11535
