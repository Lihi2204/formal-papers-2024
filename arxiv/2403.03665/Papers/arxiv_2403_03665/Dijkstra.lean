module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michele Bucelli, Francesco Regazzoni, Luca Dede', and Alfio Quarteroni, "Robust Radial Basis
Function Interpolation Based on Geodesic Distance for the Numerical Coupling of Multiphysics
Problems", arXiv:2403.03665, https://arxiv.org/abs/2403.03665 (DOI: 10.1137/24m1643888).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements, algorithms, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.Combinatorial.Dijkstra
public import Papers.arxiv_2403_03665.GeodesicDistance
public import Papers.arxiv_2403_03665.RBF

/-!
# Truncated Dijkstra Evaluation, Settled-Set Cache Reuse, and Local $r_{\max}$-Submesh Sufficiency

Formalization of the discrete geodesic distance evaluation algorithm, early-stopping cutoff
semantics, settled-set cache reuse across multiple queries, distributed $r_{\max}$-local submesh
sufficiency, and compiling counterexamples and repairs for Algorithm 2 from Michele Bucelli,
Francesco Regazzoni, Luca Dede', and Alfio Quarteroni, *Robust radial basis function interpolation
based on geodesic distance for the numerical coupling of multiphysics problems*
(`paper-rbf-geodesic.tex`, Section 3.4).

## Main declarations
- **Full-mesh Dijkstra equivalence on `TauCeti.DoubledQuiver G`**:
  `Papers.«arxiv-2403.03665».instDecidableEqDoubledQuiver`,
  `Papers.«arxiv-2403.03665».card_doubledQuiver`, `Papers.«arxiv-2403.03665».meshDijkstraRun`,
  `Papers.«arxiv-2403.03665».meshDijkstraDist`,
  `Papers.«arxiv-2403.03665».meshDijkstraDist_eq_meshVertexGeodesicDist`,
  `Papers.«arxiv-2403.03665».meshDijkstraExtractAt`,
  `Papers.«arxiv-2403.03665».meshDijkstraExtractAt_spec`,
  `Papers.«arxiv-2403.03665».extract_dist_le_shortestPathDist_of_notMem_settled`,
  `Papers.«arxiv-2403.03665».lt_meshVertexGeodesicDist_of_notMem_settled`,
  `Papers.«arxiv-2403.03665».lt_meshVertexGeodesicDist_of_lt_dist`.
- **Reachable-frontier semantics of Algorithm 2 and Notes 4a + 4b counterexamples**:
  `Papers.«arxiv-2403.03665».closestMeshVertex_eq_of_lt`,
  `Papers.«arxiv-2403.03665».reachableFrontierInit`,
  `Papers.«arxiv-2403.03665».reachableFrontierStep`,
  `Papers.«arxiv-2403.03665».reachableFrontierRun`,
  `Papers.«arxiv-2403.03665».mem_reachableFrontierRun_reachable`,
  `Papers.«arxiv-2403.03665».notMem_reachableFrontierRun_of_not_reachable`,
  `Papers.«arxiv-2403.03665».alg2_line2_return_R_corrupts_rbf_counterexample`,
  `Papers.«arxiv-2403.03665».alg2_disconnected_exhausts_frontier_counterexample`.
- **Repaired truncated early-stopping Dijkstra and zero-loss RL-RBF-G matrix identity**:
  `Papers.«arxiv-2403.03665».earlyStopSet`, `Papers.«arxiv-2403.03665».earlyStopStep`,
  `Papers.«arxiv-2403.03665».earlyStopStep_lt_card`,
  `Papers.«arxiv-2403.03665».earlyStopStep_spec`, `Papers.«arxiv-2403.03665».truncatedDijkstra`,
  `Papers.«arxiv-2403.03665».truncatedDijkstra_le_iff`,
  `Papers.«arxiv-2403.03665».truncatedDijkstra_eq_of_le`,
  `Papers.«arxiv-2403.03665».truncatedDijkstra_eq_top_iff`,
  `Papers.«arxiv-2403.03665».truncatedDijkstra_comm`,
  `Papers.«arxiv-2403.03665».truncatedAmbientGeodesicDist`,
  `Papers.«arxiv-2403.03665».truncatedThresholdedDist`,
  `Papers.«arxiv-2403.03665».truncatedThresholdedDist_eq_thresholdedDist`,
  `Papers.«arxiv-2403.03665».truncatedGeodesicDistToSrc`,
  `Papers.«arxiv-2403.03665».truncatedGeodesicDistToSrc_eq_geodesicDistToSrc`,
  `Papers.«arxiv-2403.03665».rbfInterpMatrix_truncatedGeodesicDistToSrc`,
  `Papers.«arxiv-2403.03665».rbfEvalMatrix_truncatedGeodesicDistToSrc`,
  `Papers.«arxiv-2403.03665».rescaledRBFInterpolant_truncatedGeodesicDistToSrc`.
- **Shortest-path tree / settled-set cache reuse across destination queries**:
  `Papers.«arxiv-2403.03665».dijkstraStep_iterate_run`,
  `Papers.«arxiv-2403.03665».cachedDijkstraQuery`,
  `Papers.«arxiv-2403.03665».cachedDijkstraQuery_of_mem`,
  `Papers.«arxiv-2403.03665».cachedDijkstraQuery_of_notMem`,
  `Papers.«arxiv-2403.03665».cachedDijkstraQuery_eq_meshVertexGeodesicDist`.
- **Distributed $r_{\max}$-local submesh sufficiency and $r_j > r_{\max}$ sharpness**:
  `Papers.«arxiv-2403.03665».localRMaxSubmesh`,
  `Papers.«arxiv-2403.03665».dist_le_addWeight_of_mem_vertices`,
  `Papers.«arxiv-2403.03665».mem_submesh_of_mem_vertices_of_addWeight_le`,
  `Papers.«arxiv-2403.03665».submesh_dijkstraDist_eq_of_le`,
  `Papers.«arxiv-2403.03665».submesh_dijkstraDist_le_iff`,
  `Papers.«arxiv-2403.03665».lt_meshVertexGeodesicDist_of_notMem_submesh`,
  `Papers.«arxiv-2403.03665».submeshGeodesicQuery`,
  `Papers.«arxiv-2403.03665».submeshGeodesicQuery_eq_of_le`,
  `Papers.«arxiv-2403.03665».submeshGeodesicQuery_le_iff`,
  `Papers.«arxiv-2403.03665».thresholdedDistCore_submeshGeodesicQuery_eq`,
  `Papers.«arxiv-2403.03665».submeshDistToSrc`,
  `Papers.«arxiv-2403.03665».submeshDistToSrc_eq_geodesicDistToSrc`,
  `Papers.«arxiv-2403.03665».rbfInterpMatrix_submeshDistToSrc`,
  `Papers.«arxiv-2403.03665».rbfEvalMatrix_submeshDistToSrc`,
  `Papers.«arxiv-2403.03665».rescaledRBFInterpolant_submeshDistToSrc`,
  `Papers.«arxiv-2403.03665».rbfInterpMatrix_localRMaxSubmesh`,
  `Papers.«arxiv-2403.03665».rbfEvalMatrix_localRMaxSubmesh`,
  `Papers.«arxiv-2403.03665».submeshGeodesicQuery_gt_rMax_sharpness`.

## Source correspondence
`paper-rbf-geodesic.tex`:
- Section 3.4 (`\label{sec:algorithm-geodist}`, line 291): `meshDijkstraRun`, `meshDijkstraDist`,
  `meshDijkstraDist_eq_meshVertexGeodesicDist`.
- Section 3.4 (lines 293–295) and Algorithm 2 (`\label{alg:dijkstra}`, lines 304–339):
  `earlyStopSet`, `earlyStopStep`, `truncatedDijkstra`,
  `lt_meshVertexGeodesicDist_of_notMem_settled`, `lt_meshVertexGeodesicDist_of_lt_dist`,
  `truncatedDijkstra_le_iff`, `truncatedDijkstra_eq_of_le`, `truncatedDijkstra_eq_top_iff`,
  `truncatedAmbientGeodesicDist`, `truncatedThresholdedDist`,
  `truncatedThresholdedDist_eq_thresholdedDist`, `rbfInterpMatrix_truncatedGeodesicDistToSrc`,
  `rbfEvalMatrix_truncatedGeodesicDistToSrc`, `rescaledRBFInterpolant_truncatedGeodesicDistToSrc`.
- Section 3.4 (line 297): `dijkstraStep_iterate_run`, `cachedDijkstraQuery`,
  `cachedDijkstraQuery_of_mem`, `cachedDijkstraQuery_eq_meshVertexGeodesicDist`.
- Section 3.4 (lines 300–303): `localRMaxSubmesh`, `dist_le_addWeight_of_mem_vertices`,
  `mem_submesh_of_mem_vertices_of_addWeight_le`, `submesh_dijkstraDist_eq_of_le`,
  `submesh_dijkstraDist_le_iff`, `lt_meshVertexGeodesicDist_of_notMem_submesh`,
  `submeshGeodesicQuery`, `submeshDistToSrc`, `submeshDistToSrc_eq_geodesicDistToSrc`,
  `rbfInterpMatrix_localRMaxSubmesh`, `rbfEvalMatrix_localRMaxSubmesh`,
  `submeshGeodesicQuery_gt_rMax_sharpness`.

## Formalization notes
- **Note 4a (Algorithm 2 lines 1–3, `.tex` lines 314–316, and prose line 295)**: Returning exact
  $R$ (`return R`) instead of a value strictly exceeding $R$ when
  $\|\mathbf{x}' - \mathbf{y}'\| > R$ passes Algorithm 1 line 24's guard $\le r_j$ and triggers
  Branch 3 of Eq. (8) whenever $\|\mathbf{x}' - \mathbf{y}'\| > r_j > \|\mathbf{x} - \mathbf{y}\|$
  across a disconnected slit, corrupting `thresholdedDist` and producing nonzero cross-slit RBF
  weights $\phi(\|\mathbf{x} - \mathbf{y}\|, r_j) > 0$. Certified by
  `alg2_line2_return_R_corrupts_rbf_counterexample` and repaired in `truncatedDijkstra` via `⊤`.
- **Note 4b (Algorithm 2 lines 8–24, `.tex` lines 321–337)**:
  Initializing $A = \{\mathbf{x}\}$, inserting only graph neighbors, and returning only inside the
  loop when $\mathbf{z} = \mathbf{y}$ or $s_{\mathbf{z}} > R$ omits a post-loop `return +\infty`
  when $A$ becomes empty on a disconnected mesh with $\|\mathbf{x} - \mathbf{y}\| \le R$ and
  component diameter $\le R$. Certified by `mem_reachableFrontierRun_reachable` and
  `alg2_disconnected_exhausts_frontier_counterexample`, and repaired in `truncatedDijkstra`.
- **Interaction with Note 3a (`submeshGeodesicQuery_gt_rMax_sharpness`)**: When $r_j > r_{\max}$
  (as under un-repaired `max` in Algorithm 1 line 18), `submeshGeodesicQuery` on the local
  $r_{\max}$-submesh can return `⊤` while global `meshVertexGeodesicDist ≤ r_j`, demonstrating why
  the `min` cap $r_j \le r_{\max}$ is essential for Section 3.4's submesh sufficiency.
-/

@[expose] public section

namespace Papers.arxiv_2403_03665

/-! ### 1. Full-Mesh Dijkstra Equivalence and Settlement Order on `TauCeti.DoubledQuiver` -/

section QuiverInstances

/-- Decidable equality on `TauCeti.DoubledQuiver G` inherited from `[DecidableEq V]` via
`TauCeti.DoubledQuiver.vertexEquiv`. -/
scoped instance instDecidableEqDoubledQuiver {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    DecidableEq (TauCeti.DoubledQuiver G) :=
  Equiv.decidableEq (TauCeti.DoubledQuiver.vertexEquiv G).symm

/-- Cardinality of `TauCeti.DoubledQuiver G` agrees with `Fintype.card V`. -/
theorem card_doubledQuiver {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype.card (TauCeti.DoubledQuiver G) = Fintype.card V :=
  Fintype.card_congr (TauCeti.DoubledQuiver.vertexEquiv G).symm

end QuiverInstances

section GeneralDijkstraSettlement
variable {W : Type*} [Quiver W] [Fintype W] [DecidableEq W] [∀ a b : W, Fintype (a ⟶ b)]
variable {K : Type*} [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]

private lemma dijkstraRun_settled_succ_eq_insert {c : ∀ {a b : W}, (a ⟶ b) → K}
    (hc : ∀ ⦃a b : W⦄ (e : a ⟶ b), 0 ≤ c e) (s : W) {k : ℕ} (hk : k < Fintype.card W) :
    (Quiver.dijkstraRun c s (k + 1)).1 =
      insert (Quiver.dijkstraExtractAt c s k hk) (Quiver.dijkstraRun c s k).1 := by
  have hspec := Quiver.dijkstraExtractAt_spec hc s hk
  have hsub := Finset.insert_subset_iff.mpr
    ⟨hspec.2.1, Quiver.dijkstraRun_settled_subset_succ c s k⟩
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Quiver.dijkstraRun_card, Finset.card_insert_of_notMem hspec.1, Quiver.dijkstraRun_card]; omega

private lemma exists_dijkstraExtractAt_eq_of_mem {c : ∀ {a b : W}, (a ⟶ b) → K}
    (hc : ∀ ⦃a b : W⦄ (e : a ⟶ b), 0 ≤ c e) (s : W) {m : ℕ} (hm : m ≤ Fintype.card W)
    {w : W} (hw : w ∈ (Quiver.dijkstraRun c s m).1) :
    ∃ (k : ℕ) (hk : k < Fintype.card W), k < m ∧ Quiver.dijkstraExtractAt c s k hk = w := by
  induction m generalizing w with
  | zero => simp at hw
  | succ m ih =>
    have hm_lt : m < Fintype.card W := Nat.lt_of_succ_le hm
    rw [dijkstraRun_settled_succ_eq_insert hc s hm_lt, Finset.mem_insert] at hw
    rcases hw with rfl | hw_old
    · exact ⟨m, hm_lt, Nat.lt_succ_self m, rfl⟩
    · obtain ⟨k, hk, hkm, rfl⟩ := ih hm_lt.le hw_old
      exact ⟨k, hk, Nat.lt_succ_of_lt hkm, rfl⟩

private lemma exists_dijkstraExtractAt_eq {c : ∀ {a b : W}, (a ⟶ b) → K}
    (hc : ∀ ⦃a b : W⦄ (e : a ⟶ b), 0 ≤ c e) (s w : W) :
    ∃ (k : ℕ) (hk : k < Fintype.card W), Quiver.dijkstraExtractAt c s k hk = w := by
  have hw : w ∈ (Quiver.dijkstraRun c s (Fintype.card W)).1 := by
    rw [Quiver.dijkstraRun_settled_eq_univ_of_card_le c s le_rfl]; exact Finset.mem_univ w
  obtain ⟨k, hk, -, heq⟩ := exists_dijkstraExtractAt_eq_of_mem hc s le_rfl hw
  exact ⟨k, hk, heq⟩

private lemma extractAt_dist_le_shortestPathDist_of_notMem {c : ∀ {a b : W}, (a ⟶ b) → K}
    (hc : ∀ ⦃a b : W⦄ (e : a ⟶ b), 0 ≤ c e) (s : W) {k : ℕ} (hk : k < Fintype.card W)
    {w : W} (hw : w ∉ (Quiver.dijkstraRun c s k).1) :
    (Quiver.dijkstraRun c s k).2 (Quiver.dijkstraExtractAt c s k hk) ≤
      Quiver.shortestPathDist c s w := by
  obtain ⟨k₂, hk₂, rfl⟩ := exists_dijkstraExtractAt_eq hc s w
  have hle : k ≤ k₂ := by
    by_contra hlt
    exact hw (Quiver.dijkstraRun_settled_mono c s
      (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)) (Quiver.dijkstraExtractAt_spec hc s hk₂).2.1)
  rw [(Quiver.dijkstraExtractAt_spec hc s hk).2.2]
  exact Quiver.dijkstraExtractAt_shortestPathDist_mono hc s hk hk₂ hle

end GeneralDijkstraSettlement

section EuclideanPrecheckBound
variable {V E : Type*} [PseudoMetricSpace E] [Finite V]

/-- **Euclidean pre-check correctness**: whenever `R < dist (pos u) (pos v)`, the discrete geodesic
distance `meshVertexGeodesicDist G pos u v` strictly exceeds `(R : WithTop ℝ)`. -/
theorem lt_meshVertexGeodesicDist_of_lt_dist (G : SimpleGraph V) (pos : V → E) {u v : V} {R : ℝ}
    (hdist : R < dist (pos u) (pos v)) :
    (R : WithTop ℝ) < meshVertexGeodesicDist G pos u v :=
  (WithTop.coe_lt_coe.mpr hdist).trans_le (coe_dist_le_meshVertexGeodesicDist G pos u v)

end EuclideanPrecheckBound

section FullMeshDijkstra
variable {V E : Type*} [PseudoMetricSpace E] [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (pos : V → E)

/-- `k`-step state `(S_k, d_k)` of Dijkstra's algorithm on `TauCeti.DoubledQuiver G` with Euclidean
edge weights `meshArcWeight G pos` starting from mesh vertex `u : V`. -/
noncomputable def meshDijkstraRun (u : V) (k : ℕ) :
    Finset (TauCeti.DoubledQuiver G) × (TauCeti.DoubledQuiver G → WithTop ℝ) :=
  Quiver.dijkstraRun (meshArcWeight G pos) (TauCeti.DoubledQuiver.vertex G u) k

lemma meshDijkstraRun_def (u : V) (k : ℕ) :
    meshDijkstraRun G pos u k =
      Quiver.dijkstraRun (meshArcWeight G pos) (TauCeti.DoubledQuiver.vertex G u) k := rfl

@[simp, grind =] lemma meshDijkstraRun_zero (u : V) :
    meshDijkstraRun G pos u 0 = (∅, Quiver.dijkstraInit (TauCeti.DoubledQuiver.vertex G u)) := by
  rw [meshDijkstraRun_def, Quiver.dijkstraRun_zero]

@[simp, grind =] lemma meshDijkstraRun_succ (u : V) (k : ℕ) :
    meshDijkstraRun G pos u (k + 1) =
      Quiver.dijkstraStep (meshArcWeight G pos) (meshDijkstraRun G pos u k) := by
  rw [meshDijkstraRun_def, meshDijkstraRun_def, Quiver.dijkstraRun_succ]

/-- Full-mesh Dijkstra distance in `WithTop ℝ` between mesh vertices `u` and `v` on
`TauCeti.DoubledQuiver G` weighted by `meshArcWeight G pos`. -/
noncomputable def meshDijkstraDist (u v : V) : WithTop ℝ :=
  Quiver.dijkstraDist (meshArcWeight G pos)
    (TauCeti.DoubledQuiver.vertex G u) (TauCeti.DoubledQuiver.vertex G v)

lemma meshDijkstraDist_def (u v : V) :
    meshDijkstraDist G pos u v = Quiver.dijkstraDist (meshArcWeight G pos)
      (TauCeti.DoubledQuiver.vertex G u) (TauCeti.DoubledQuiver.vertex G v) := rfl

/-- **Full-mesh Dijkstra correctness**: `meshDijkstraDist` coincides identically with the discrete
shortest-path geodesic distance `meshVertexGeodesicDist` for all mesh vertices `u, v : V`. -/
theorem meshDijkstraDist_eq_meshVertexGeodesicDist (u v : V) :
    meshDijkstraDist G pos u v = meshVertexGeodesicDist G pos u v := by
  rw [meshDijkstraDist_def,
    Quiver.dijkstraDist_eq_shortestPathDist (fun _ _ e ↦ meshArcWeight_nonneg G pos e),
    meshVertexGeodesicDist_def]

@[simp, grind =] theorem meshDijkstraDist_self (u : V) : meshDijkstraDist G pos u u = 0 := by
  rw [meshDijkstraDist_eq_meshVertexGeodesicDist, meshVertexGeodesicDist_self]

/-- Symmetry of `meshDijkstraDist` on undirected mesh graphs. -/
theorem meshDijkstraDist_comm (u v : V) :
    meshDijkstraDist G pos u v = meshDijkstraDist G pos v u := by
  rw [meshDijkstraDist_eq_meshVertexGeodesicDist, meshDijkstraDist_eq_meshVertexGeodesicDist,
    meshVertexGeodesicDist_comm]

/-- Vertex of `TauCeti.DoubledQuiver G` extracted at step `k < Fintype.card V` of
`meshDijkstraRun G pos u`. -/
noncomputable def meshDijkstraExtractAt (u : V) (k : ℕ) (hk : k < Fintype.card V) :
    TauCeti.DoubledQuiver G :=
  Quiver.dijkstraExtractAt (meshArcWeight G pos) (TauCeti.DoubledQuiver.vertex G u) k
    ((card_doubledQuiver G).symm ▸ hk)

lemma meshDijkstraExtractAt_def (u : V) (k : ℕ) (hk : k < Fintype.card V) :
    meshDijkstraExtractAt G pos u k hk =
      Quiver.dijkstraExtractAt (meshArcWeight G pos) (TauCeti.DoubledQuiver.vertex G u) k
        ((card_doubledQuiver G).symm ▸ hk) := rfl

/-- The `k`-th vertex extracted by `meshDijkstraRun` is not yet settled at step `k`, becomes
settled at step `k + 1`, and already holds its exact shortest-path distance from `u`. -/
theorem meshDijkstraExtractAt_spec (u : V) {k : ℕ} (hk : k < Fintype.card V) :
    meshDijkstraExtractAt G pos u k hk ∉ (meshDijkstraRun G pos u k).1 ∧
    meshDijkstraExtractAt G pos u k hk ∈ (meshDijkstraRun G pos u (k + 1)).1 ∧
    (meshDijkstraRun G pos u k).2 (meshDijkstraExtractAt G pos u k hk) =
      Quiver.shortestPathDist (meshArcWeight G pos) (TauCeti.DoubledQuiver.vertex G u)
        (meshDijkstraExtractAt G pos u k hk) := by
  rw [meshDijkstraExtractAt_def, meshDijkstraRun_def, meshDijkstraRun_def]
  exact Quiver.dijkstraExtractAt_spec (fun _ _ e ↦ meshArcWeight_nonneg G pos e)
    (TauCeti.DoubledQuiver.vertex G u) ((card_doubledQuiver G).symm ▸ hk)

/-- **Monotone unsettled lower bound**: at any step `k < Fintype.card V`, the tentative distance of
`meshDijkstraExtractAt G pos u k hk` lower-bounds the exact shortest-path distance of every
not-yet-settled vertex `w ∉ (meshDijkstraRun G pos u k).1`. -/
theorem extract_dist_le_shortestPathDist_of_notMem_settled (u : V) {k : ℕ}
    (hk : k < Fintype.card V) {w : TauCeti.DoubledQuiver G}
    (hw : w ∉ (meshDijkstraRun G pos u k).1) :
    (meshDijkstraRun G pos u k).2 (meshDijkstraExtractAt G pos u k hk) ≤
      Quiver.shortestPathDist (meshArcWeight G pos) (TauCeti.DoubledQuiver.vertex G u) w := by
  rw [meshDijkstraRun_def] at hw ⊢; rw [meshDijkstraExtractAt_def]
  exact extractAt_dist_le_shortestPathDist_of_notMem
    (fun _ _ e ↦ meshArcWeight_nonneg G pos e) (TauCeti.DoubledQuiver.vertex G u)
    ((card_doubledQuiver G).symm ▸ hk) hw

/-- **Early-stopping correctness**: if the vertex extracted at step `k` has tentative distance
strictly exceeding `R`, then every vertex `v : V` not yet in `(meshDijkstraRun G pos u k).1` has
exact `meshVertexGeodesicDist G pos u v` strictly exceeding `R`. -/
theorem lt_meshVertexGeodesicDist_of_notMem_settled (u : V) {k : ℕ} (hk : k < Fintype.card V)
    {R : ℝ}
    (hgt : (R : WithTop ℝ) < (meshDijkstraRun G pos u k).2 (meshDijkstraExtractAt G pos u k hk))
    {v : V} (hv : TauCeti.DoubledQuiver.vertex G v ∉ (meshDijkstraRun G pos u k).1) :
    (R : WithTop ℝ) < meshVertexGeodesicDist G pos u v := by
  rw [meshVertexGeodesicDist_def]
  exact hgt.trans_le (extract_dist_le_shortestPathDist_of_notMem_settled G pos u hk hv)

end FullMeshDijkstra

/-! ### 2. Literal Reachable-Frontier Semantics & Counterexamples for Unrepaired Cutoff/Return -/

section ClosestVertexAndFrontierInit

/-- If `v` strictly minimizes `dist x (pos w)` over all `w ≠ v`, then `closestMeshVertex pos x = v`.
-/
theorem closestMeshVertex_eq_of_lt {V E : Type*} [PseudoMetricSpace E] [Fintype V] [Nonempty V]
    {pos : V → E} {x : E} {v : V} (hlt : ∀ w : V, w ≠ v → dist x (pos v) < dist x (pos w)) :
    closestMeshVertex pos x = v := by
  by_contra hne
  exact (lt_irrefl _) ((dist_closestMeshVertex_le pos x v).trans_lt (hlt _ hne))

/-- Initial reachable-frontier triple `(A₀, B₀, s₀) = ({u}, ∅, 0)` starting from mesh vertex `u`. -/
def reachableFrontierInit {V : Type*} (u : V) : Finset V × Finset V × (V → ℝ) :=
  ({u}, ∅, fun _ ↦ 0)

lemma reachableFrontierInit_def {V : Type*} (u : V) :
    reachableFrontierInit u = ({u}, ∅, fun _ ↦ 0) := rfl

end ClosestVertexAndFrontierInit

section ReachableFrontierSemantics
variable {V E : Type*} [PseudoMetricSpace E] [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (pos : V → E)

/-- One iteration of reachable-frontier expansion on `(A, B, s)`: if `A` is nonempty, extract a
tentative-distance minimizer `z ∈ A`, move `z` from `A` to `B`, and insert/relax only graph
neighbors `w` of `z` outside `insert z B`. -/
noncomputable def reachableFrontierStep (state : Finset V × Finset V × (V → ℝ)) :
    Finset V × Finset V × (V → ℝ) :=
  if hA : state.1.Nonempty then
    let z := (state.1.exists_min_image state.2.2 hA).choose
    (state.1.erase z ∪ Finset.univ.filter (fun w ↦ G.Adj z w ∧ w ∉ insert z state.2.1),
      insert z state.2.1,
      fun w ↦
        if G.Adj z w ∧ w ∉ insert z state.2.1 then
          if w ∈ state.1.erase z then min (state.2.2 z + dist (pos w) (pos z)) (state.2.2 w)
          else state.2.2 z + dist (pos w) (pos z)
        else state.2.2 w)
  else state

lemma reachableFrontierStep_def (state : Finset V × Finset V × (V → ℝ)) :
    reachableFrontierStep G pos state =
      if hA : state.1.Nonempty then
        let z := (state.1.exists_min_image state.2.2 hA).choose
        (state.1.erase z ∪ Finset.univ.filter (fun w ↦ G.Adj z w ∧ w ∉ insert z state.2.1),
          insert z state.2.1,
          fun w ↦
            if G.Adj z w ∧ w ∉ insert z state.2.1 then
              if w ∈ state.1.erase z then min (state.2.2 z + dist (pos w) (pos z)) (state.2.2 w)
              else state.2.2 z + dist (pos w) (pos z)
            else state.2.2 w)
      else state := rfl

/-- `k`-step iterate `(A_k, B_k, s_k)` of reachable-frontier expansion starting from `u : V`. -/
noncomputable def reachableFrontierRun (u : V) : ℕ → Finset V × Finset V × (V → ℝ)
  | 0 => reachableFrontierInit u
  | k + 1 => reachableFrontierStep G pos (reachableFrontierRun u k)

@[simp, grind =] lemma reachableFrontierRun_zero (u : V) :
    reachableFrontierRun G pos u 0 = reachableFrontierInit u := rfl

@[simp, grind =] lemma reachableFrontierRun_succ (u : V) (k : ℕ) :
    reachableFrontierRun G pos u (k + 1) =
      reachableFrontierStep G pos (reachableFrontierRun G pos u k) := rfl

/-- **Reachable-component confinement**: at every step `k`, every vertex in the open frontier `A_k`
or closed set `B_k` of `reachableFrontierRun G pos u k` is reachable from `u` in `G`. -/
theorem mem_reachableFrontierRun_reachable (u : V) : ∀ (k : ℕ) {w : V},
    w ∈ (reachableFrontierRun G pos u k).1 ∪ (reachableFrontierRun G pos u k).2.1 →
      G.Reachable u w
  | 0, w, hw => by
    simp only [reachableFrontierRun_zero, reachableFrontierInit_def, Finset.union_empty,
      Finset.mem_singleton] at hw
    rw [hw]
  | k + 1, w, hw => by
    rw [reachableFrontierRun_succ, reachableFrontierStep_def] at hw
    split_ifs at hw with hA
    · dsimp only at hw
      set state := reachableFrontierRun G pos u k
      let z := (state.1.exists_min_image state.2.2 hA).choose
      have hz_reach : G.Reachable u z := mem_reachableFrontierRun_reachable u k
        (Finset.mem_union_left _ (state.1.exists_min_image state.2.2 hA).choose_spec.1)
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert] at hw
      rcases hw with (⟨_, hwA⟩ | ⟨hadj, _⟩) | (rfl | hwB)
      · exact mem_reachableFrontierRun_reachable u k (Finset.mem_union_left _ hwA)
      · exact hz_reach.trans hadj.reachable
      · exact hz_reach
      · exact mem_reachableFrontierRun_reachable u k (Finset.mem_union_right _ hwB)
    · exact mem_reachableFrontierRun_reachable u k hw

/-- Any vertex `v` unreachable from `u` in `G` never enters `A_k` or `B_k` at any step `k`. -/
theorem notMem_reachableFrontierRun_of_not_reachable {u v : V} (hunreach : ¬ G.Reachable u v)
    (k : ℕ) :
    v ∉ (reachableFrontierRun G pos u k).1 ∧ v ∉ (reachableFrontierRun G pos u k).2.1 :=
  ⟨fun hvA ↦ hunreach (mem_reachableFrontierRun_reachable G pos u k (Finset.mem_union_left _ hvA)),
   fun hvB ↦ hunreach (mem_reachableFrontierRun_reachable G pos u k (Finset.mem_union_right _ hvB))⟩

end ReachableFrontierSemantics

section PlanarCounterexamples

private lemma dist_xaxis2 (a b : ℝ) :
    dist (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) !₂[b, 0] = |a - b| := by
  rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two, Real.dist_eq, Real.sqrt_sq_eq_abs]

private lemma xaxis2_ne_of_ne {a b : ℝ} (hab : a ≠ b) :
    (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[b, 0] := fun heq ↦
  hab (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq)

private noncomputable def twoPointPos (d : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ if i = 0 then !₂[0, 0] else !₂[d, 0]

private lemma injective_twoPointPos {d : ℝ} (hd : d ≠ 0) :
    Function.Injective (twoPointPos d) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij (xaxis2_ne_of_ne hd.symm)
  · exact absurd hij.symm (xaxis2_ne_of_ne hd.symm)
  · rfl

private lemma dist_twoPointPos_zero_one {d : ℝ} (hd : 0 ≤ d) :
    dist (twoPointPos d 0) (twoPointPos d 1) = d := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [twoPointPos, h10, ↓reduceIte, dist_xaxis2, zero_sub, abs_neg, abs_of_nonneg hd]

private lemma eq_of_bot_reachable {u v : Fin 2} (h : (⊥ : SimpleGraph (Fin 2)).Reachable u v) :
    u = v := by
  have hrt := ((⊥ : SimpleGraph (Fin 2)).reachable_iff_reflTransGen u v).mp h
  induction hrt with
  | refl => rfl
  | tail _ ha _ => exact False.elim ha

private lemma not_bot_reachable_zero_one : ¬ (⊥ : SimpleGraph (Fin 2)).Reachable 0 1 :=
  fun h ↦ absurd (eq_of_bot_reachable h) (by decide)

/-- **Compiling counterexample for returning `R` on Euclidean pre-check failure**: on the
disconnected 2-vertex mesh `G = ⊥` in `EuclideanSpace ℝ (Fin 2)` with `pos 0 = (0, 0)`,
`pos 1 = (4, 0)`, `β = 1`, `hMax = 2`, `R = 3`, and ambient points `x = (1, 0)`, `y = (3, 0)`:
1. `closestMeshVertex pos x = 0` and `closestMeshVertex pos y = 1`, with `dist (pos 0) (pos 1) = 4`
   strictly exceeding `R = 3` while ambient `dist x y = 2 < 3 = R`;
2. Exact `discreteGeodesicDist G pos x y = ⊤ > (R : WithTop ℝ)`, so exact
   `thresholdedDist G pos β hMax x y R = ⊤` and
   `extWendlandRBF (thresholdedDist G pos β hMax x y R) R = 0`;
3. By contrast, if the Euclidean pre-check returns `(R : WithTop ℝ)` when
   `R < dist (pos u) (pos v)` (`ghLine2`), then `ghLine2 ≤ (R : WithTop ℝ)` holds,
   `thresholdedDistCore ghLine2 (dist x y) (β * hMax) R = (2 : WithTop ℝ)`, and
   `extWendlandRBF (thresholdedDistCore ghLine2 (dist x y) (β * hMax) R) R = wendlandRBF 2 3 > 0`,
   producing a nonzero cross-slit RBF entry where the exact entry is `0`. -/
theorem alg2_line2_return_R_corrupts_rbf_counterexample :
    ∃ (G : SimpleGraph (Fin 2)) (pos : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (β hMax R : ℝ) (x y : EuclideanSpace ℝ (Fin 2)),
      let ghLine2 : WithTop ℝ :=
        if R < dist (pos (closestMeshVertex pos x)) (pos (closestMeshVertex pos y)) then
          (R : WithTop ℝ)
        else discreteGeodesicDist G pos x y
      Function.Injective pos ∧ 0 < β ∧ 0 < hMax ∧ 0 < R ∧
      closestMeshVertex pos x = 0 ∧ closestMeshVertex pos y = 1 ∧
      dist x (pos 0) ≤ hMax ∧ dist y (pos 1) ≤ hMax ∧
      dist (pos 0) (pos 1) = 4 ∧ R < dist (pos 0) (pos 1) ∧
      dist x y = 2 ∧ dist x y < R ∧
      discreteGeodesicDist G pos x y = ⊤ ∧
      (R : WithTop ℝ) < discreteGeodesicDist G pos x y ∧
      thresholdedDist G pos β hMax x y R = ⊤ ∧
      extWendlandRBF (thresholdedDist G pos β hMax x y R) R = 0 ∧
      ghLine2 ≤ (R : WithTop ℝ) ∧
      thresholdedDistCore ghLine2 (dist x y) (β * hMax) R = ((2 : ℝ) : WithTop ℝ) ∧
      extWendlandRBF (thresholdedDistCore ghLine2 (dist x y) (β * hMax) R) R = wendlandRBF 2 3 ∧
      0 < extWendlandRBF (thresholdedDistCore ghLine2 (dist x y) (β * hMax) R) R ∧
      extWendlandRBF (thresholdedDistCore ghLine2 (dist x y) (β * hMax) R) R ≠
        extWendlandRBF (thresholdedDist G pos β hMax x y R) R := by
  let G : SimpleGraph (Fin 2) := ⊥
  let pos := twoPointPos 4
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let y : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hdx0 : dist x (pos 0) = 1 := by
    simp only [x, pos, twoPointPos, ↓reduceIte, dist_xaxis2]; norm_num
  have hdx1 : dist x (pos 1) = 3 := by
    simp only [x, pos, twoPointPos, h10, ↓reduceIte, dist_xaxis2]; norm_num
  have hdy0 : dist y (pos 0) = 3 := by
    simp only [y, pos, twoPointPos, ↓reduceIte, dist_xaxis2]; norm_num
  have hdy1 : dist y (pos 1) = 1 := by
    simp only [y, pos, twoPointPos, h10, ↓reduceIte, dist_xaxis2]; norm_num
  have hcx : closestMeshVertex pos x = 0 := closestMeshVertex_eq_of_lt fun w hw ↦ by
    rcases Fin.eq_zero_or_eq_succ w with rfl | ⟨k, rfl⟩
    · exact absurd rfl hw
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      change dist x (pos 0) < dist x (pos 1); linarith
  have hcy : closestMeshVertex pos y = 1 := closestMeshVertex_eq_of_lt fun w hw ↦ by
    rcases Fin.eq_zero_or_eq_succ w with rfl | ⟨k, rfl⟩
    · linarith
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      exact absurd rfl hw
  have hd01 : dist (pos 0) (pos 1) = 4 := dist_twoPointPos_zero_one (by norm_num)
  have hdxy : dist x y = 2 := by simp only [x, y, dist_xaxis2]; norm_num
  have hgh : discreteGeodesicDist G pos x y = ⊤ := by
    rw [discreteGeodesicDist_def, hcx, hcy, meshVertexGeodesicDist_eq_top_iff_not_reachable]
    exact not_bot_reachable_zero_one
  have htd : thresholdedDist G pos 1 2 x y 3 = ⊤ := by
    rw [thresholdedDist_def, hgh, thresholdedDistCore_top]
  refine ⟨G, pos, 1, 2, 3, x, y, ?_⟩
  dsimp only
  have hline2 : (if (3 : ℝ) < dist (pos (closestMeshVertex pos x)) (pos (closestMeshVertex pos y))
      then ((3 : ℝ) : WithTop ℝ) else discreteGeodesicDist G pos x y) = ((3 : ℝ) : WithTop ℝ) := by
    rw [hcx, hcy, hd01, ite_eq_left (by norm_num)]
  have hcore : thresholdedDistCore ((3 : ℝ) : WithTop ℝ) (dist x y) (1 * 2) 3 =
      ((2 : ℝ) : WithTop ℝ) := by
    rw [hdxy, thresholdedDistCore_of_le le_rfl (WithTop.coe_le_coe.mpr (by norm_num))]
  have hwpos : 0 < wendlandRBF 2 3 := wendlandRBF_pos_of_lt (by norm_num) (by norm_num)
  refine ⟨injective_twoPointPos (by norm_num), by norm_num, by norm_num, by norm_num,
    hcx, hcy, by linarith, by linarith, hd01, by linarith, hdxy, by linarith,
    hgh, hgh ▸ WithTop.coe_lt_top 3, htd, by rw [htd, extWendlandRBF_top],
    by rw [hline2], by rw [hline2, hcore], by rw [hline2, hcore, extWendlandRBF_coe],
    by rw [hline2, hcore, extWendlandRBF_coe]; exact hwpos,
    by rw [hline2, hcore, extWendlandRBF_coe, htd, extWendlandRBF_top]; exact hwpos.ne'⟩

/-- **Compiling counterexample for frontier exhaustion on disconnected components**: on `G = ⊥ :
SimpleGraph (Fin 2)` in `EuclideanSpace ℝ (Fin 2)` with `pos 0 = (0, 0)`, `pos 1 = (1, 0)`, and
cutoff `R = 2`:
1. `dist (pos 0) (pos 1) = 1 ≤ R`, so the Euclidean pre-check `R < dist (pos 0) (pos 1)` does not
   trigger;
2. Every vertex `z` reachable from `0` in `G` satisfies `z ≠ 1` and
   `meshVertexGeodesicDist G pos 0 z = 0 ≤ (R : WithTop ℝ)`, so the loop return guard
   `z = 1 ∨ R < s_z` never triggers on any reachable vertex;
3. After `1` step of `reachableFrontierRun`, the open frontier `A₁` is empty (`A₁ = ∅`) while
   `1 ∉ B₁` (and `1 ∉ A_k ∪ B_k` for all `k`), leaving the loop without a return value unless a
   post-loop `⊤` fallback is supplied. -/
theorem alg2_disconnected_exhausts_frontier_counterexample :
    let G : SimpleGraph (Fin 2) := ⊥
    let pos : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then !₂[0, 0] else !₂[1, 0]
    let R : ℝ := 2
    Function.Injective pos ∧
    dist (pos 0) (pos 1) = 1 ∧
    dist (pos 0) (pos 1) ≤ R ∧
    (∀ z : Fin 2, G.Reachable 0 z →
      z ≠ 1 ∧ meshVertexGeodesicDist G pos 0 z = 0 ∧
        meshVertexGeodesicDist G pos 0 z ≤ (R : WithTop ℝ)) ∧
    (reachableFrontierRun G pos 0 1).1 = ∅ ∧
    (1 : Fin 2) ∉ (reachableFrontierRun G pos 0 1).2.1 ∧
    (∀ k : ℕ, (1 : Fin 2) ∉ (reachableFrontierRun G pos 0 k).1 ∧
      (1 : Fin 2) ∉ (reachableFrontierRun G pos 0 k).2.1) ∧
    meshVertexGeodesicDist G pos 0 1 = ⊤ := by
  intro G pos R
  have hpos_eq : pos = twoPointPos 1 := rfl
  have hd01 : dist (pos 0) (pos 1) = 1 := by
    rw [hpos_eq]; exact dist_twoPointPos_zero_one (by norm_num)
  have hA1 : (reachableFrontierRun G pos 0 1).1 = ∅ := by
    rw [reachableFrontierRun_succ, reachableFrontierRun_zero, reachableFrontierInit_def,
      reachableFrontierStep_def]
    have hne : ({0} : Finset (Fin 2)).Nonempty := Finset.singleton_nonempty 0
    rw [dite_eq_left hne]; dsimp only
    have hz0 : (({0} : Finset (Fin 2)).exists_min_image (fun _ ↦ (0 : ℝ)) hne).choose = 0 :=
      Finset.mem_singleton.mp
        (({0} : Finset (Fin 2)).exists_min_image (fun _ ↦ (0 : ℝ)) hne).choose_spec.1
    rw [hz0]; ext w; simp [G]
  have hnot_mem : ∀ k : ℕ, (1 : Fin 2) ∉ (reachableFrontierRun G pos 0 k).1 ∧
      (1 : Fin 2) ∉ (reachableFrontierRun G pos 0 k).2.1 :=
    notMem_reachableFrontierRun_of_not_reachable G pos not_bot_reachable_zero_one
  refine ⟨hpos_eq ▸ injective_twoPointPos (by norm_num), hd01, by linarith, fun z hz ↦ ?_,
    hA1, (hnot_mem 1).2, hnot_mem,
    (meshVertexGeodesicDist_eq_top_iff_not_reachable G pos).mpr not_bot_reachable_zero_one⟩
  obtain rfl := eq_of_bot_reachable hz
  refine ⟨by decide, meshVertexGeodesicDist_self G pos 0, ?_⟩
  rw [meshVertexGeodesicDist_self]; exact WithTop.coe_le_coe.mpr (by norm_num [R])

end PlanarCounterexamples

/-! ### 3. Repaired Truncated Early-Stopping Dijkstra & Zero-Loss RL-RBF-G Matrix Identity -/

section TruncatedDijkstra
variable {V E : Type*} [PseudoMetricSpace E] [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (pos : V → E)

/-- Finite set of step indices `k < Fintype.card V` at which the extracted vertex
`z = meshDijkstraExtractAt G pos u k.1 k.2` either equals `vertex G v` or has tentative distance
strictly exceeding `(R : WithTop ℝ)`. -/
noncomputable def earlyStopSet (u v : V) (R : ℝ) : Finset (Fin (Fintype.card V)) :=
  Finset.univ.filter fun k ↦
    let z := meshDijkstraExtractAt G pos u k.1 k.2
    z = TauCeti.DoubledQuiver.vertex G v ∨ (R : WithTop ℝ) < (meshDijkstraRun G pos u k.1).2 z

lemma earlyStopSet_def (u v : V) (R : ℝ) :
    earlyStopSet G pos u v R = Finset.univ.filter fun k ↦
      let z := meshDijkstraExtractAt G pos u k.1 k.2
      z = TauCeti.DoubledQuiver.vertex G v ∨
        (R : WithTop ℝ) < (meshDijkstraRun G pos u k.1).2 z := rfl

private lemma earlyStopSet_nonempty (u v : V) (R : ℝ) : (earlyStopSet G pos u v R).Nonempty := by
  obtain ⟨k, hk, heq⟩ := exists_dijkstraExtractAt_eq (fun _ _ e ↦ meshArcWeight_nonneg G pos e)
    (TauCeti.DoubledQuiver.vertex G u) (TauCeti.DoubledQuiver.vertex G v)
  have hkV : k < Fintype.card V := card_doubledQuiver G ▸ hk
  refine ⟨⟨k, hkV⟩, ?_⟩
  simp only [earlyStopSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inl (by rw [meshDijkstraExtractAt_def]; exact heq)

/-- First step index `k < Fintype.card V` at which the extracted vertex
`z = meshDijkstraExtractAt G pos u k hk` either reaches `vertex G v` or has tentative distance
strictly exceeding `(R : WithTop ℝ)` (with fallback `Fintype.card V`). -/
noncomputable def earlyStopStep (u v : V) (R : ℝ) : ℕ :=
  if h : (earlyStopSet G pos u v R).Nonempty then ((earlyStopSet G pos u v R).min' h).1
  else Fintype.card V

lemma earlyStopStep_def (u v : V) (R : ℝ) :
    earlyStopStep G pos u v R =
      if h : (earlyStopSet G pos u v R).Nonempty then ((earlyStopSet G pos u v R).min' h).1
      else Fintype.card V := rfl

private lemma earlyStopStep_eq_min (u v : V) (R : ℝ) :
    earlyStopStep G pos u v R =
      ((earlyStopSet G pos u v R).min' (earlyStopSet_nonempty G pos u v R)).1 := by
  rw [earlyStopStep_def, dite_eq_left (earlyStopSet_nonempty G pos u v R)]

/-- Because `vertex G v` is extracted within `Fintype.card V` steps, `earlyStopStep` is always
strictly less than `Fintype.card V`. -/
theorem earlyStopStep_lt_card (u v : V) (R : ℝ) :
    earlyStopStep G pos u v R < Fintype.card V := by
  rw [earlyStopStep_eq_min]
  exact ((earlyStopSet G pos u v R).min' (earlyStopSet_nonempty G pos u v R)).2

/-- At step `k = earlyStopStep G pos u v R`, the extracted vertex either equals `vertex G v` or
has tentative distance strictly exceeding `(R : WithTop ℝ)`. -/
theorem earlyStopStep_spec (u v : V) (R : ℝ) :
    let hk := earlyStopStep_lt_card G pos u v R
    let z := meshDijkstraExtractAt G pos u (earlyStopStep G pos u v R) hk
    z = TauCeti.DoubledQuiver.vertex G v ∨
      (R : WithTop ℝ) < (meshDijkstraRun G pos u (earlyStopStep G pos u v R)).2 z := by
  have hmem : (⟨earlyStopStep G pos u v R, earlyStopStep_lt_card G pos u v R⟩ :
      Fin (Fintype.card V)) ∈ earlyStopSet G pos u v R := by
    convert Finset.min'_mem (earlyStopSet G pos u v R) (earlyStopSet_nonempty G pos u v R)
    exact earlyStopStep_eq_min G pos u v R
  simpa only [earlyStopSet, Finset.mem_filter, Finset.mem_univ, true_and] using hmem

/-- Minimality of `earlyStopStep`: at every earlier step `j < earlyStopStep G pos u v R`, the
extracted vertex is distinct from `vertex G v` and has tentative distance at most `R`. -/
theorem not_stop_of_lt_earlyStopStep (u v : V) (R : ℝ) {j : ℕ}
    (hj : j < earlyStopStep G pos u v R) :
    have hjc : j < Fintype.card V := hj.trans (earlyStopStep_lt_card G pos u v R)
    meshDijkstraExtractAt G pos u j hjc ≠ TauCeti.DoubledQuiver.vertex G v ∧
      (meshDijkstraRun G pos u j).2 (meshDijkstraExtractAt G pos u j hjc) ≤ (R : WithTop ℝ) := by
  have hjc : j < Fintype.card V := hj.trans (earlyStopStep_lt_card G pos u v R)
  have hnot_mem : (⟨j, hjc⟩ : Fin (Fintype.card V)) ∉ earlyStopSet G pos u v R := fun hmem ↦ by
    have hle : ((earlyStopSet G pos u v R).min' (earlyStopSet_nonempty G pos u v R)).1 ≤ j :=
      Finset.min'_le (earlyStopSet G pos u v R) ⟨j, hjc⟩ hmem
    rw [← earlyStopStep_eq_min] at hle; omega
  simpa only [earlyStopSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] using
    hnot_mem

/-- Before step `earlyStopStep G pos u v R`, the destination `vertex G v` has not yet been settled.
-/
theorem vertex_notMem_settled_earlyStopStep (u v : V) (R : ℝ) :
    TauCeti.DoubledQuiver.vertex G v ∉
      (meshDijkstraRun G pos u (earlyStopStep G pos u v R)).1 := by
  intro hmem; rw [meshDijkstraRun_def] at hmem
  have hle : earlyStopStep G pos u v R ≤ Fintype.card (TauCeti.DoubledQuiver G) := by
    rw [card_doubledQuiver]; exact (earlyStopStep_lt_card G pos u v R).le
  obtain ⟨j, hjD, hj_lt, heq⟩ :=
    exists_dijkstraExtractAt_eq_of_mem (fun _ _ e ↦ meshArcWeight_nonneg G pos e)
      (TauCeti.DoubledQuiver.vertex G u) hle hmem
  have hne := (not_stop_of_lt_earlyStopStep G pos u v R hj_lt).1
  rw [meshDijkstraExtractAt_def] at hne; exact hne heq

/-- Repaired truncated early-stopping Dijkstra evaluation in `WithTop ℝ`:
1. Performs the Euclidean pre-check `if R < dist (pos u) (pos v) then ⊤`;
2. Otherwise runs `meshDijkstraRun G pos u` up to `k = earlyStopStep G pos u v R` and returns
   `(meshDijkstraRun G pos u k).2 z` when `z = vertex G v` with tentative distance `≤ R`, and `⊤`
   whenever `(R : WithTop ℝ) < (meshDijkstraRun G pos u k).2 z` (or on post-loop exhaustion). -/
noncomputable def truncatedDijkstra (u v : V) (R : ℝ) : WithTop ℝ :=
  if R < dist (pos u) (pos v) then ⊤
  else if hk : earlyStopStep G pos u v R < Fintype.card V then
    if (R : WithTop ℝ) <
        (meshDijkstraRun G pos u (earlyStopStep G pos u v R)).2
          (meshDijkstraExtractAt G pos u (earlyStopStep G pos u v R) hk) then ⊤
    else if meshDijkstraExtractAt G pos u (earlyStopStep G pos u v R) hk =
        TauCeti.DoubledQuiver.vertex G v then
      (meshDijkstraRun G pos u (earlyStopStep G pos u v R)).2
        (meshDijkstraExtractAt G pos u (earlyStopStep G pos u v R) hk)
    else ⊤
  else ⊤

lemma truncatedDijkstra_def (u v : V) (R : ℝ) :
    truncatedDijkstra G pos u v R =
      if R < dist (pos u) (pos v) then ⊤
      else if hk : earlyStopStep G pos u v R < Fintype.card V then
        if (R : WithTop ℝ) <
            (meshDijkstraRun G pos u (earlyStopStep G pos u v R)).2
              (meshDijkstraExtractAt G pos u (earlyStopStep G pos u v R) hk) then ⊤
        else if meshDijkstraExtractAt G pos u (earlyStopStep G pos u v R) hk =
            TauCeti.DoubledQuiver.vertex G v then
          (meshDijkstraRun G pos u (earlyStopStep G pos u v R)).2
            (meshDijkstraExtractAt G pos u (earlyStopStep G pos u v R) hk)
        else ⊤
      else ⊤ := rfl

/-- **Exact agreement below cutoff**: whenever `meshVertexGeodesicDist G pos u v ≤ (R : WithTop ℝ)`,
`truncatedDijkstra G pos u v R` equals `meshVertexGeodesicDist G pos u v` identically. -/
theorem truncatedDijkstra_eq_of_le {u v : V} {R : ℝ}
    (hle : meshVertexGeodesicDist G pos u v ≤ (R : WithTop ℝ)) :
    truncatedDijkstra G pos u v R = meshVertexGeodesicDist G pos u v := by
  have hdist : ¬ (R < dist (pos u) (pos v)) := fun hlt ↦
    not_lt_of_ge hle (lt_meshVertexGeodesicDist_of_lt_dist G pos hlt)
  have hk := earlyStopStep_lt_card G pos u v R
  have hv_not := vertex_notMem_settled_earlyStopStep G pos u v R
  have hz_le : (meshDijkstraRun G pos u (earlyStopStep G pos u v R)).2
      (meshDijkstraExtractAt G pos u (earlyStopStep G pos u v R) hk) ≤ (R : WithTop ℝ) := by
    refine (extract_dist_le_shortestPathDist_of_notMem_settled G pos u hk hv_not).trans ?_
    rwa [← meshVertexGeodesicDist_def]
  have hz_nlt := not_lt.mpr hz_le
  have hz_eq := (earlyStopStep_spec G pos u v R).resolve_right hz_nlt
  rw [truncatedDijkstra_def]; split_ifs
  rw [(meshDijkstraExtractAt_spec G pos u hk).2.2, hz_eq, ← meshVertexGeodesicDist_def]

/-- **Exact `⊤` truncation above cutoff**: whenever
`(R : WithTop ℝ) < meshVertexGeodesicDist G pos u v`, `truncatedDijkstra G pos u v R = ⊤`. -/
theorem truncatedDijkstra_eq_top_of_lt {u v : V} {R : ℝ}
    (hgt : (R : WithTop ℝ) < meshVertexGeodesicDist G pos u v) :
    truncatedDijkstra G pos u v R = ⊤ := by
  rw [truncatedDijkstra_def]
  split_ifs with h₁ h₂ h₃ h₄
  · rfl
  · rfl
  · exfalso
    have heq := (meshDijkstraExtractAt_spec G pos u h₂).2.2
    rw [heq, h₄, ← meshVertexGeodesicDist_def] at h₃
    exact h₃ hgt
  · rfl
  · rfl

/-- **Sharp `⊤` characterization of `truncatedDijkstra`**:
`truncatedDijkstra G pos u v R = ⊤ ↔ (R : WithTop ℝ) < meshVertexGeodesicDist G pos u v`. -/
@[simp, grind =] theorem truncatedDijkstra_eq_top_iff (u v : V) (R : ℝ) :
    truncatedDijkstra G pos u v R = ⊤ ↔ (R : WithTop ℝ) < meshVertexGeodesicDist G pos u v := by
  refine ⟨fun htop ↦ ?_, truncatedDijkstra_eq_top_of_lt G pos⟩
  by_contra hnlt
  have hle : meshVertexGeodesicDist G pos u v ≤ (R : WithTop ℝ) := le_of_not_gt hnlt
  rw [truncatedDijkstra_eq_of_le G pos hle] at htop
  exact absurd (htop ▸ hle) (not_le_of_gt (WithTop.coe_lt_top R))

/-- **Cutoff equivalence for `truncatedDijkstra`**:
`truncatedDijkstra G pos u v R ≤ (R : WithTop ℝ) ↔
meshVertexGeodesicDist G pos u v ≤ (R : WithTop ℝ)`. -/
@[simp, grind =] theorem truncatedDijkstra_le_iff (u v : V) (R : ℝ) :
    truncatedDijkstra G pos u v R ≤ (R : WithTop ℝ) ↔
      meshVertexGeodesicDist G pos u v ≤ (R : WithTop ℝ) := by
  rcases le_or_gt (meshVertexGeodesicDist G pos u v) (R : WithTop ℝ) with hle | hgt
  · rw [truncatedDijkstra_eq_of_le G pos hle]
  · rw [truncatedDijkstra_eq_top_of_lt G pos hgt]
    exact ⟨fun h ↦ absurd h (not_le_of_gt (WithTop.coe_lt_top R)),
      fun h ↦ absurd h (not_le.mpr hgt)⟩

private lemma truncatedDijkstra_eq_ite (u v : V) (R : ℝ) :
    truncatedDijkstra G pos u v R =
      if (R : WithTop ℝ) < meshVertexGeodesicDist G pos u v then ⊤
      else meshVertexGeodesicDist G pos u v := by
  split_ifs with hgt
  · exact truncatedDijkstra_eq_top_of_lt G pos hgt
  · exact truncatedDijkstra_eq_of_le G pos (le_of_not_gt hgt)

@[simp, grind =] theorem truncatedDijkstra_self (u : V) {R : ℝ} (hR : 0 ≤ R) :
    truncatedDijkstra G pos u u R = 0 := by
  rw [truncatedDijkstra_eq_of_le G pos, meshVertexGeodesicDist_self]
  rw [meshVertexGeodesicDist_self]; exact WithTop.coe_le_coe.mpr hR

/-- Symmetry of `truncatedDijkstra` on undirected mesh graphs. -/
theorem truncatedDijkstra_comm (u v : V) (R : ℝ) :
    truncatedDijkstra G pos u v R = truncatedDijkstra G pos v u R := by
  rw [truncatedDijkstra_eq_ite, truncatedDijkstra_eq_ite, meshVertexGeodesicDist_comm]

section AmbientTruncated
variable [Nonempty V]

/-- Ambient nearest-vertex extension of `truncatedDijkstra` on `E`. -/
noncomputable def truncatedAmbientGeodesicDist (x y : E) (R : ℝ) : WithTop ℝ :=
  truncatedDijkstra G pos (closestMeshVertex pos x) (closestMeshVertex pos y) R

lemma truncatedAmbientGeodesicDist_def (x y : E) (R : ℝ) :
    truncatedAmbientGeodesicDist G pos x y R =
      truncatedDijkstra G pos (closestMeshVertex pos x) (closestMeshVertex pos y) R := rfl

@[simp, grind =] theorem truncatedAmbientGeodesicDist_le_iff (x y : E) (R : ℝ) :
    truncatedAmbientGeodesicDist G pos x y R ≤ (R : WithTop ℝ) ↔
      discreteGeodesicDist G pos x y ≤ (R : WithTop ℝ) := by
  rw [truncatedAmbientGeodesicDist_def, discreteGeodesicDist_def, truncatedDijkstra_le_iff]

/-- Below cutoff `R`, `truncatedAmbientGeodesicDist` equals exact `discreteGeodesicDist`. -/
theorem truncatedAmbientGeodesicDist_eq_of_le {x y : E} {R : ℝ}
    (hle : discreteGeodesicDist G pos x y ≤ (R : WithTop ℝ)) :
    truncatedAmbientGeodesicDist G pos x y R = discreteGeodesicDist G pos x y := by
  rw [discreteGeodesicDist_def] at hle
  rw [truncatedAmbientGeodesicDist_def, discreteGeodesicDist_def]
  exact truncatedDijkstra_eq_of_le G pos hle

/-- Thresholded Euclidean distance built from `truncatedAmbientGeodesicDist`. -/
noncomputable def truncatedThresholdedDist (β hMax : ℝ) (x y : E) (R : ℝ) : WithTop ℝ :=
  thresholdedDistCore (truncatedAmbientGeodesicDist G pos x y R) (dist x y) (β * hMax) R

lemma truncatedThresholdedDist_def (β hMax : ℝ) (x y : E) (R : ℝ) :
    truncatedThresholdedDist G pos β hMax x y R =
      thresholdedDistCore (truncatedAmbientGeodesicDist G pos x y R) (dist x y) (β * hMax) R := rfl

/-- **Zero-approximation-loss thresholding**: replacing exact `discreteGeodesicDist` by
`truncatedAmbientGeodesicDist` produces the exact same `thresholdedDist` everywhere. -/
@[simp, grind =] theorem truncatedThresholdedDist_eq_thresholdedDist (β hMax : ℝ) (x y : E)
    (R : ℝ) :
    truncatedThresholdedDist G pos β hMax x y R = thresholdedDist G pos β hMax x y R := by
  rw [truncatedThresholdedDist_def]
  exact thresholdedDist_congr_of_le_cutoff G pos β hMax x y R
    (truncatedAmbientGeodesicDist_le_iff G pos x y R)
    fun h ↦ truncatedAmbientGeodesicDist_eq_of_le G pos
      ((truncatedAmbientGeodesicDist_le_iff G pos x y R).mp h)

/-- Point-to-source distance kernel built from `truncatedThresholdedDist`. -/
noncomputable def truncatedGeodesicDistToSrc (β hMax : ℝ) {ιSrc : Type*} (xSrc : ιSrc → E)
    (r : ιSrc → ℝ) (x : E) (j : ιSrc) : WithTop ℝ :=
  truncatedThresholdedDist G pos β hMax x (xSrc j) (r j)

lemma truncatedGeodesicDistToSrc_def (β hMax : ℝ) {ιSrc : Type*} (xSrc : ιSrc → E)
    (r : ιSrc → ℝ) (x : E) (j : ιSrc) :
    truncatedGeodesicDistToSrc G pos β hMax xSrc r x j =
      truncatedThresholdedDist G pos β hMax x (xSrc j) (r j) := rfl

@[simp, grind =] lemma truncatedGeodesicDistToSrc_apply (β hMax : ℝ) {ιSrc : Type*}
    (xSrc : ιSrc → E) (r : ιSrc → ℝ) (x : E) (j : ιSrc) :
    truncatedGeodesicDistToSrc G pos β hMax xSrc r x j =
      thresholdedDist G pos β hMax x (xSrc j) (r j) := by
  rw [truncatedGeodesicDistToSrc_def, truncatedThresholdedDist_eq_thresholdedDist]

/-- Exact kernel equality `truncatedGeodesicDistToSrc = geodesicDistToSrc`. -/
theorem truncatedGeodesicDistToSrc_eq_geodesicDistToSrc (β hMax : ℝ) {ιSrc : Type*}
    (xSrc : ιSrc → E) (r : ιSrc → ℝ) :
    truncatedGeodesicDistToSrc G pos β hMax xSrc r = geodesicDistToSrc G pos β hMax xSrc r := by
  ext x j; rw [truncatedGeodesicDistToSrc_apply, geodesicDistToSrc_apply]

/-- **Exact collocation matrix identity**: `rbfInterpMatrix` assembled with `truncatedDijkstra`
equals `rbfInterpMatrix` assembled with exact `meshVertexGeodesicDist`. -/
theorem rbfInterpMatrix_truncatedGeodesicDistToSrc (β hMax : ℝ) {ιSrc : Type*}
    (xSrc : ιSrc → E) (r : ιSrc → ℝ) :
    rbfInterpMatrix xSrc (truncatedGeodesicDistToSrc G pos β hMax xSrc r) r =
      rbfInterpMatrix xSrc (geodesicDistToSrc G pos β hMax xSrc r) r := by
  rw [truncatedGeodesicDistToSrc_eq_geodesicDistToSrc]

/-- **Exact evaluation matrix identity**: `rbfEvalMatrix` assembled with `truncatedDijkstra`
equals `rbfEvalMatrix` assembled with exact `meshVertexGeodesicDist`. -/
theorem rbfEvalMatrix_truncatedGeodesicDistToSrc (β hMax : ℝ) {ιDst ιSrc : Type*}
    (xDst : ιDst → E) (xSrc : ιSrc → E) (r : ιSrc → ℝ) :
    rbfEvalMatrix xDst (truncatedGeodesicDistToSrc G pos β hMax xSrc r) r =
      rbfEvalMatrix xDst (geodesicDistToSrc G pos β hMax xSrc r) r := by
  rw [truncatedGeodesicDistToSrc_eq_geodesicDistToSrc]

/-- **Exact rescaled RL-RBF-G interpolant identity**: `rescaledRBFInterpolant` evaluated with
`truncatedDijkstra` equals `rescaledRBFInterpolant` evaluated with exact `meshVertexGeodesicDist`.
-/
theorem rescaledRBFInterpolant_truncatedGeodesicDistToSrc (β hMax : ℝ) {ιSrc : Type*}
    [Fintype ιSrc] (xSrc : ιSrc → E) (r γf γone : ιSrc → ℝ) (x : E) :
    rescaledRBFInterpolant (truncatedGeodesicDistToSrc G pos β hMax xSrc r) r γf γone x =
      rescaledRBFInterpolant (geodesicDistToSrc G pos β hMax xSrc r) r γf γone x := by
  rw [truncatedGeodesicDistToSrc_eq_geodesicDistToSrc]

end AmbientTruncated
end TruncatedDijkstra

/-! ### 4. Shortest-Path Tree / Settled-Set Cache Reuse Across Destination Queries -/

section StepAddition

/-- Iterating `Quiver.dijkstraStep` for `m` additional steps from `Quiver.dijkstraRun c s k`
coincides with `Quiver.dijkstraRun c s (k + m)`. -/
theorem dijkstraStep_iterate_run {W : Type*} [Quiver W] [Fintype W] [DecidableEq W]
    [∀ a b : W, Fintype (a ⟶ b)] {K : Type*} [Add K] [Zero K] [LinearOrder K]
    (c : ∀ {a b : W}, (a ⟶ b) → K) (s : W) (k m : ℕ) :
    Nat.iterate (Quiver.dijkstraStep c) m (Quiver.dijkstraRun c s k) =
      Quiver.dijkstraRun c s (k + m) := by
  induction m generalizing k with
  | zero => rw [Function.iterate_zero_apply, Nat.add_zero]
  | succ m ih => rw [Function.iterate_succ_apply, ← Quiver.dijkstraRun_succ, ih]; congr 1; omega

end StepAddition

section CacheReuse
variable {V E : Type*} [PseudoMetricSpace E] [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (pos : V → E)

/-- Cached Dijkstra query from source `u` to destination `v` reusing the `k`-step intermediate
state `meshDijkstraRun G pos u k`:
- **Cache hit**: if `vertex G v ∈ (meshDijkstraRun G pos u k).1`, returns the settled distance
  `(meshDijkstraRun G pos u k).2 (vertex G v)` immediately;
- **Cache miss**: otherwise resumes `Quiver.dijkstraStep` from `meshDijkstraRun G pos u k` for
  `Fintype.card V - k` steps. -/
noncomputable def cachedDijkstraQuery (u : V) (k : ℕ) (v : V) : WithTop ℝ :=
  let state := meshDijkstraRun G pos u k
  if TauCeti.DoubledQuiver.vertex G v ∈ state.1 then
    state.2 (TauCeti.DoubledQuiver.vertex G v)
  else
    (Nat.iterate (Quiver.dijkstraStep (meshArcWeight G pos)) (Fintype.card V - k) state).2
      (TauCeti.DoubledQuiver.vertex G v)

lemma cachedDijkstraQuery_def (u : V) (k : ℕ) (v : V) :
    cachedDijkstraQuery G pos u k v =
      let state := meshDijkstraRun G pos u k
      if TauCeti.DoubledQuiver.vertex G v ∈ state.1 then
        state.2 (TauCeti.DoubledQuiver.vertex G v)
      else
        (Nat.iterate (Quiver.dijkstraStep (meshArcWeight G pos)) (Fintype.card V - k) state).2
          (TauCeti.DoubledQuiver.vertex G v) := rfl

/-- On a cache hit (`vertex G v ∈ (meshDijkstraRun G pos u k).1`), `cachedDijkstraQuery` reads
the already settled distance `(meshDijkstraRun G pos u k).2 (vertex G v)` directly. -/
theorem cachedDijkstraQuery_of_mem {u : V} {k : ℕ} {v : V}
    (hv : TauCeti.DoubledQuiver.vertex G v ∈ (meshDijkstraRun G pos u k).1) :
    cachedDijkstraQuery G pos u k v =
      (meshDijkstraRun G pos u k).2 (TauCeti.DoubledQuiver.vertex G v) := by
  rw [cachedDijkstraQuery_def]; dsimp only; rw [ite_eq_left hv]

/-- On a cache miss (`vertex G v ∉ (meshDijkstraRun G pos u k).1`), `cachedDijkstraQuery` resumes
`Quiver.dijkstraStep` from `meshDijkstraRun G pos u k` for `Fintype.card V - k` steps. -/
theorem cachedDijkstraQuery_of_notMem {u : V} {k : ℕ} {v : V}
    (hv : TauCeti.DoubledQuiver.vertex G v ∉ (meshDijkstraRun G pos u k).1) :
    cachedDijkstraQuery G pos u k v =
      (Nat.iterate (Quiver.dijkstraStep (meshArcWeight G pos)) (Fintype.card V - k)
        (meshDijkstraRun G pos u k)).2 (TauCeti.DoubledQuiver.vertex G v) := by
  rw [cachedDijkstraQuery_def]; dsimp only; rw [ite_eq_right hv]

/-- **Exactness of settled-set cache reuse**: for every intermediate step count `k : ℕ` and every
destination vertex `v : V`, `cachedDijkstraQuery G pos u k v` equals the exact discrete geodesic
distance `meshVertexGeodesicDist G pos u v`. -/
theorem cachedDijkstraQuery_eq_meshVertexGeodesicDist (u : V) (k : ℕ) (v : V) :
    cachedDijkstraQuery G pos u k v = meshVertexGeodesicDist G pos u v := by
  by_cases hv : TauCeti.DoubledQuiver.vertex G v ∈ (meshDijkstraRun G pos u k).1
  · rw [cachedDijkstraQuery_of_mem G pos hv, meshDijkstraRun_def]
    rw [meshDijkstraRun_def] at hv
    rw [(Quiver.dijkstraRun_dist_eq_of_mem (fun _ _ e ↦ meshArcWeight_nonneg G pos e)
      (TauCeti.DoubledQuiver.vertex G u) le_rfl hv).2, meshVertexGeodesicDist_def]
  · rw [cachedDijkstraQuery_of_notMem G pos hv, meshDijkstraRun_def, dijkstraStep_iterate_run]
    have hcard : Fintype.card (TauCeti.DoubledQuiver G) ≤ k + (Fintype.card V - k) := by
      rw [card_doubledQuiver]; omega
    rw [Quiver.dijkstraRun_eq_of_card_le _ _ hcard, ← Quiver.dijkstraDist_def,
      ← meshDijkstraDist_def, meshDijkstraDist_eq_meshVertexGeodesicDist]

end CacheReuse

/-! ### 5. Distributed $r_{\max}$-Local Submesh Sufficiency & Erratum 3a Sharpness -/

section LocalSubmeshWalkConfinement
variable {V E : Type*} [PseudoMetricSpace E] (G : SimpleGraph V) (pos : V → E)

private lemma meshArcWeight_eq_dist {a b : TauCeti.DoubledQuiver G} (e : a ⟶ b) :
    meshArcWeight G pos e =
      dist (pos ((TauCeti.DoubledQuiver.vertexEquiv G).symm a))
        (pos ((TauCeti.DoubledQuiver.vertexEquiv G).symm b)) := by
  rw [meshArcWeight_def, TauCeti.DoubledQuiver.totalArrowEquivDart_apply]

/-- **Prefix Euclidean ball confinement along mesh walks**: for any directed walk
`p : Quiver.Path a b` in `TauCeti.DoubledQuiver G` and any vertex `z ∈ p.vertices` visited along
`p`, the Euclidean distance from `a` to `z` never exceeds `p.addWeight (meshArcWeight G pos)`. -/
theorem dist_le_addWeight_of_mem_vertices {a b : TauCeti.DoubledQuiver G} (p : Quiver.Path a b)
    {z : TauCeti.DoubledQuiver G} (hz : z ∈ p.vertices) :
    dist (pos ((TauCeti.DoubledQuiver.vertexEquiv G).symm a))
      (pos ((TauCeti.DoubledQuiver.vertexEquiv G).symm z)) ≤
      p.addWeight (meshArcWeight G pos) := by
  induction p generalizing z with
  | nil => simp only [Quiver.Path.vertices_nil, List.mem_singleton] at hz; subst hz; simp
  | @cons b' c' p' e ih =>
    rw [Quiver.Path.mem_vertices_cons] at hz; rw [Quiver.Path.addWeight_cons]
    rcases hz with hz' | rfl
    · exact (ih hz').trans (le_add_of_nonneg_right (meshArcWeight_nonneg G pos e))
    · rw [meshArcWeight_eq_dist]
      exact (dist_triangle _ (pos ((TauCeti.DoubledQuiver.vertexEquiv G).symm b')) _).trans
        (add_le_add (ih (Quiver.Path.end_mem_vertices p')) le_rfl)

/-- Every vertex `z ∈ p.vertices` along a walk `p` of weight `≤ rMax` starting from `vertex G u`
belongs to any submesh `S` containing the Euclidean `rMax`-ball around `u`. -/
theorem mem_submesh_of_mem_vertices_of_addWeight_le {S : Finset (TauCeti.DoubledQuiver G)}
    {u v : V} {rMax : ℝ}
    (hBall : ∀ w : V, dist (pos u) (pos w) ≤ rMax → TauCeti.DoubledQuiver.vertex G w ∈ S)
    (p : Quiver.Path (TauCeti.DoubledQuiver.vertex G u) (TauCeti.DoubledQuiver.vertex G v))
    (hp : p.addWeight (meshArcWeight G pos) ≤ rMax)
    {z : TauCeti.DoubledQuiver G} (hz : z ∈ p.vertices) : z ∈ S := by
  have hdist := dist_le_addWeight_of_mem_vertices G pos p hz
  rw [TauCeti.DoubledQuiver.vertexEquiv_symm_vertex] at hdist
  have hmem := hBall ((TauCeti.DoubledQuiver.vertexEquiv G).symm z) (hdist.trans hp)
  rwa [TauCeti.DoubledQuiver.vertexEquiv_symm_apply] at hmem

end LocalSubmeshWalkConfinement

section LocalRMaxSubmeshDef
variable {V E : Type*} [PseudoMetricSpace E] [Fintype V] (G : SimpleGraph V) (pos : V → E)

/-- Distributed $r_{\max}$-neighborhood submesh around a finite set `localAnchorVerts : Finset V`
of locally owned anchor vertices, storing all vertices of `TauCeti.DoubledQuiver G` within
Euclidean distance `rMax` of some `a ∈ localAnchorVerts`. -/
noncomputable def localRMaxSubmesh (localAnchorVerts : Finset V) (rMax : ℝ) :
    Finset (TauCeti.DoubledQuiver G) := by
  classical
  exact Finset.univ.filter fun w ↦
    ∃ a ∈ localAnchorVerts,
      dist (pos a) (pos ((TauCeti.DoubledQuiver.vertexEquiv G).symm w)) ≤ rMax

lemma localRMaxSubmesh_def (localAnchorVerts : Finset V) (rMax : ℝ) :
    localRMaxSubmesh G pos localAnchorVerts rMax = (by
      classical
      exact Finset.univ.filter fun w ↦
        ∃ a ∈ localAnchorVerts,
          dist (pos a) (pos ((TauCeti.DoubledQuiver.vertexEquiv G).symm w)) ≤ rMax) := rfl

@[simp, grind =] theorem mem_localRMaxSubmesh_iff {localAnchorVerts : Finset V} {rMax : ℝ}
    {w : TauCeti.DoubledQuiver G} :
    w ∈ localRMaxSubmesh G pos localAnchorVerts rMax ↔
      ∃ a ∈ localAnchorVerts,
        dist (pos a) (pos ((TauCeti.DoubledQuiver.vertexEquiv G).symm w)) ≤ rMax := by
  classical rw [localRMaxSubmesh_def]; simp

/-- For any local anchor `u ∈ localAnchorVerts`, `localRMaxSubmesh` contains the entire Euclidean
`rMax`-ball around `u`. -/
theorem vertex_mem_localRMaxSubmesh_of_dist_le {localAnchorVerts : Finset V} {rMax : ℝ} {u : V}
    (hu : u ∈ localAnchorVerts) {w : V} (hw : dist (pos u) (pos w) ≤ rMax) :
    TauCeti.DoubledQuiver.vertex G w ∈ localRMaxSubmesh G pos localAnchorVerts rMax := by
  rw [mem_localRMaxSubmesh_iff]
  exact ⟨u, hu, by simpa only [TauCeti.DoubledQuiver.vertexEquiv_symm_vertex] using hw⟩

/-- Every local anchor `u ∈ localAnchorVerts` belongs to `localRMaxSubmesh` when `0 ≤ rMax`. -/
theorem vertex_mem_localRMaxSubmesh_self {localAnchorVerts : Finset V} {rMax : ℝ} (hrMax : 0 ≤ rMax)
    {u : V} (hu : u ∈ localAnchorVerts) :
    TauCeti.DoubledQuiver.vertex G u ∈ localRMaxSubmesh G pos localAnchorVerts rMax :=
  vertex_mem_localRMaxSubmesh_of_dist_le G pos hu ((dist_self (pos u)).trans_le hrMax)

end LocalRMaxSubmeshDef

section SubmeshComplement
variable {V E : Type*} [PseudoMetricSpace E] [Finite V]

/-- **Submesh complement exclusion**: if `S` contains the Euclidean `rMax`-ball around `u`,
`R ≤ rMax`, and `vertex G v ∉ S`, then `rMax < dist (pos u) (pos v)` and hence
`(R : WithTop ℝ) < meshVertexGeodesicDist G pos u v`. -/
theorem lt_meshVertexGeodesicDist_of_notMem_submesh (G : SimpleGraph V) (pos : V → E)
    {S : Finset (TauCeti.DoubledQuiver G)} {u v : V} {R rMax : ℝ} (hRrMax : R ≤ rMax)
    (hBall : ∀ w : V, dist (pos u) (pos w) ≤ rMax → TauCeti.DoubledQuiver.vertex G w ∈ S)
    (hv : TauCeti.DoubledQuiver.vertex G v ∉ S) :
    rMax < dist (pos u) (pos v) ∧ (R : WithTop ℝ) < meshVertexGeodesicDist G pos u v := by
  have hgt : rMax < dist (pos u) (pos v) := lt_of_not_ge fun hle ↦ hv (hBall v hle)
  exact ⟨hgt, lt_meshVertexGeodesicDist_of_lt_dist G pos (hRrMax.trans_lt hgt)⟩

end SubmeshComplement

section SubmeshQueryDef
variable {V E : Type*} [PseudoMetricSpace E] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (pos : V → E)

/-- Distributed submesh geodesic query from local source vertex `u` (`hu : vertex G u ∈ S`) to any
global mesh vertex `v : V`: evaluates `Quiver.dijkstraDist` on `Quiver.SubquiverVerts S` when
`vertex G v ∈ S`, and returns `⊤` immediately when `vertex G v ∉ S`. -/
noncomputable def submeshGeodesicQuery (S : Finset (TauCeti.DoubledQuiver G)) (u : V)
    (hu : TauCeti.DoubledQuiver.vertex G u ∈ S) (v : V) : WithTop ℝ :=
  if hv : TauCeti.DoubledQuiver.vertex G v ∈ S then
    Quiver.dijkstraDist (Quiver.SubquiverVerts.restrictWeight S (meshArcWeight G pos))
      ⟨TauCeti.DoubledQuiver.vertex G u, hu⟩ ⟨TauCeti.DoubledQuiver.vertex G v, hv⟩
  else ⊤

lemma submeshGeodesicQuery_def (S : Finset (TauCeti.DoubledQuiver G)) (u : V)
    (hu : TauCeti.DoubledQuiver.vertex G u ∈ S) (v : V) :
    submeshGeodesicQuery G pos S u hu v =
      if hv : TauCeti.DoubledQuiver.vertex G v ∈ S then
        Quiver.dijkstraDist (Quiver.SubquiverVerts.restrictWeight S (meshArcWeight G pos))
          ⟨TauCeti.DoubledQuiver.vertex G u, hu⟩ ⟨TauCeti.DoubledQuiver.vertex G v, hv⟩
      else ⊤ := rfl

/-- When `vertex G v ∈ S`, `submeshGeodesicQuery` evaluates `Quiver.dijkstraDist` on
`Quiver.SubquiverVerts S`. -/
theorem submeshGeodesicQuery_of_mem (S : Finset (TauCeti.DoubledQuiver G)) (u : V)
    (hu : TauCeti.DoubledQuiver.vertex G u ∈ S) {v : V}
    (hv : TauCeti.DoubledQuiver.vertex G v ∈ S) :
    submeshGeodesicQuery G pos S u hu v =
      Quiver.dijkstraDist (Quiver.SubquiverVerts.restrictWeight S (meshArcWeight G pos))
        ⟨TauCeti.DoubledQuiver.vertex G u, hu⟩ ⟨TauCeti.DoubledQuiver.vertex G v, hv⟩ := by
  rw [submeshGeodesicQuery_def, dite_eq_left hv]

@[simp, grind =] theorem submeshGeodesicQuery_of_notMem (S : Finset (TauCeti.DoubledQuiver G))
    (u : V) (hu : TauCeti.DoubledQuiver.vertex G u ∈ S) {v : V}
    (hv : TauCeti.DoubledQuiver.vertex G v ∉ S) :
    submeshGeodesicQuery G pos S u hu v = ⊤ := by
  rw [submeshGeodesicQuery_def, dite_eq_right hv]

end SubmeshQueryDef

section LocalSubmeshSufficiency
variable {V E : Type*} [PseudoMetricSpace E] [Finite V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (pos : V → E)

/-- Full-mesh geodesic distance never exceeds Dijkstra distance restricted to an induced submesh
`Quiver.SubquiverVerts S`. -/
theorem meshVertexGeodesicDist_le_submesh_dijkstraDist (S : Finset (TauCeti.DoubledQuiver G))
    {u v : V} (hu : TauCeti.DoubledQuiver.vertex G u ∈ S)
    (hv : TauCeti.DoubledQuiver.vertex G v ∈ S) :
    meshVertexGeodesicDist G pos u v ≤
      Quiver.dijkstraDist (Quiver.SubquiverVerts.restrictWeight S (meshArcWeight G pos))
        ⟨TauCeti.DoubledQuiver.vertex G u, hu⟩ ⟨TauCeti.DoubledQuiver.vertex G v, hv⟩ := by
  have hc_sub : ∀ ⦃a b : Quiver.SubquiverVerts S⦄ (e : a ⟶ b),
      0 ≤ Quiver.SubquiverVerts.restrictWeight S (meshArcWeight G pos) e :=
    fun _ _ e ↦ Quiver.SubquiverVerts.restrictWeight_nonneg S
      (fun _ _ e' ↦ meshArcWeight_nonneg G pos e') e
  rw [Quiver.dijkstraDist_eq_shortestPathDist hc_sub, meshVertexGeodesicDist_def]
  exact (isConservativeWeight_meshArcWeight G pos).shortestPathDist_le_subquiverVerts S
    ⟨TauCeti.DoubledQuiver.vertex G u, hu⟩ ⟨TauCeti.DoubledQuiver.vertex G v, hv⟩

/-- **Sharp local submesh geodesic exactness**: if `S` contains the Euclidean `rMax`-ball around
`u`, `R ≤ rMax`, and `meshVertexGeodesicDist G pos u v ≤ (R : WithTop ℝ)`, then
`Quiver.dijkstraDist` on `Quiver.SubquiverVerts S` equals the global full-mesh
`meshVertexGeodesicDist G pos u v` identically. -/
theorem submesh_dijkstraDist_eq_of_le {S : Finset (TauCeti.DoubledQuiver G)} {u v : V}
    {R rMax : ℝ} (hRrMax : R ≤ rMax)
    (hBall : ∀ w : V, dist (pos u) (pos w) ≤ rMax → TauCeti.DoubledQuiver.vertex G w ∈ S)
    (hu : TauCeti.DoubledQuiver.vertex G u ∈ S) (hv : TauCeti.DoubledQuiver.vertex G v ∈ S)
    (hle : meshVertexGeodesicDist G pos u v ≤ (R : WithTop ℝ)) :
    Quiver.dijkstraDist (Quiver.SubquiverVerts.restrictWeight S (meshArcWeight G pos))
      ⟨TauCeti.DoubledQuiver.vertex G u, hu⟩ ⟨TauCeti.DoubledQuiver.vertex G v, hv⟩ =
      meshVertexGeodesicDist G pos u v := by
  refine le_antisymm ?_ (meshVertexGeodesicDist_le_submesh_dijkstraDist G pos S hu hv)
  let _ : Fintype V := Fintype.ofFinite V
  have hc := isConservativeWeight_meshArcWeight G pos
  have hc_sub : ∀ ⦃a b : Quiver.SubquiverVerts S⦄ (e : a ⟶ b),
      0 ≤ Quiver.SubquiverVerts.restrictWeight S (meshArcWeight G pos) e :=
    fun _ _ e ↦ Quiver.SubquiverVerts.restrictWeight_nonneg S
      (fun _ _ e' ↦ meshArcWeight_nonneg G pos e') e
  rw [Quiver.dijkstraDist_eq_shortestPathDist hc_sub]
  have hne_top : meshVertexGeodesicDist G pos u v ≠ ⊤ :=
    (lt_of_le_of_lt hle (WithTop.coe_lt_top R)).ne
  have hreach : Nonempty (Quiver.Path (TauCeti.DoubledQuiver.vertex G u)
      (TauCeti.DoubledQuiver.vertex G v)) := by
    rw [meshVertexGeodesicDist_def] at hne_top; exact hc.shortestPathDist_ne_top_iff.mp hne_top
  obtain ⟨p, -, -, hp_eq⟩ := hc.exists_lt_card_addWeight_eq_shortestPathDist hreach
  rw [← meshVertexGeodesicDist_def] at hp_eq
  have hp_rMax : p.addWeight (meshArcWeight G pos) ≤ rMax :=
    (WithTop.coe_le_coe.mp (hp_eq.trans_le hle)).trans hRrMax
  have hpS : ∀ z ∈ p.vertices, z ∈ S :=
    fun _ hz ↦ mem_submesh_of_mem_vertices_of_addWeight_le G pos hBall p hp_rMax hz
  let q := Quiver.Path.ofSubquiver p hpS hu hv
  have hq_wt :
      ((q.addWeight (Quiver.SubquiverVerts.restrictWeight S (meshArcWeight G pos)) : ℝ) :
        WithTop ℝ) = meshVertexGeodesicDist G pos u v := by
    rw [Quiver.addWeight_ofSubquiver, hp_eq]
  exact hq_wt ▸ (hc.subquiverVerts S).shortestPathDist_le_addWeight q

/-- **Sharp local submesh cutoff equivalence**: for `R ≤ rMax` and `S` containing the Euclidean
`rMax`-ball around `u`, local `Quiver.dijkstraDist` on `Quiver.SubquiverVerts S` is at most `R` if
and only if global `meshVertexGeodesicDist G pos u v` is at most `R`. -/
theorem submesh_dijkstraDist_le_iff {S : Finset (TauCeti.DoubledQuiver G)} {u v : V} {R rMax : ℝ}
    (hRrMax : R ≤ rMax)
    (hBall : ∀ w : V, dist (pos u) (pos w) ≤ rMax → TauCeti.DoubledQuiver.vertex G w ∈ S)
    (hu : TauCeti.DoubledQuiver.vertex G u ∈ S) (hv : TauCeti.DoubledQuiver.vertex G v ∈ S) :
    Quiver.dijkstraDist (Quiver.SubquiverVerts.restrictWeight S (meshArcWeight G pos))
      ⟨TauCeti.DoubledQuiver.vertex G u, hu⟩ ⟨TauCeti.DoubledQuiver.vertex G v, hv⟩ ≤
      (R : WithTop ℝ) ↔
      meshVertexGeodesicDist G pos u v ≤ (R : WithTop ℝ) :=
  ⟨fun h ↦ (meshVertexGeodesicDist_le_submesh_dijkstraDist G pos S hu hv).trans h,
   fun h ↦ (submesh_dijkstraDist_eq_of_le G pos hRrMax hBall hu hv h).trans_le h⟩

/-- Below any cutoff `R ≤ rMax` on a submesh `S` containing the `rMax`-ball around `u`,
`submeshGeodesicQuery` agrees identically with global `meshVertexGeodesicDist`. -/
theorem submeshGeodesicQuery_eq_of_le {S : Finset (TauCeti.DoubledQuiver G)} {u v : V}
    {R rMax : ℝ} (hRrMax : R ≤ rMax)
    (hBall : ∀ w : V, dist (pos u) (pos w) ≤ rMax → TauCeti.DoubledQuiver.vertex G w ∈ S)
    (hu : TauCeti.DoubledQuiver.vertex G u ∈ S)
    (hle : meshVertexGeodesicDist G pos u v ≤ (R : WithTop ℝ)) :
    submeshGeodesicQuery G pos S u hu v = meshVertexGeodesicDist G pos u v := by
  by_cases hv : TauCeti.DoubledQuiver.vertex G v ∈ S
  · rw [submeshGeodesicQuery_of_mem G pos S u hu hv]
    exact submesh_dijkstraDist_eq_of_le G pos hRrMax hBall hu hv hle
  · exact absurd hle
      (not_le.mpr (lt_meshVertexGeodesicDist_of_notMem_submesh G pos hRrMax hBall hv).2)

/-- Cutoff equivalence between `submeshGeodesicQuery` and global `meshVertexGeodesicDist` whenever
`R ≤ rMax` and `S` contains the Euclidean `rMax`-ball around `u`. -/
theorem submeshGeodesicQuery_le_iff {S : Finset (TauCeti.DoubledQuiver G)} {u v : V} {R rMax : ℝ}
    (hRrMax : R ≤ rMax)
    (hBall : ∀ w : V, dist (pos u) (pos w) ≤ rMax → TauCeti.DoubledQuiver.vertex G w ∈ S)
    (hu : TauCeti.DoubledQuiver.vertex G u ∈ S) :
    submeshGeodesicQuery G pos S u hu v ≤ (R : WithTop ℝ) ↔
      meshVertexGeodesicDist G pos u v ≤ (R : WithTop ℝ) := by
  by_cases hv : TauCeti.DoubledQuiver.vertex G v ∈ S
  · rw [submeshGeodesicQuery_of_mem G pos S u hu hv]
    exact submesh_dijkstraDist_le_iff G pos hRrMax hBall hu hv
  · rw [submeshGeodesicQuery_of_notMem G pos S u hu hv]
    exact ⟨fun h ↦ absurd h (not_le_of_gt (WithTop.coe_lt_top R)),
      fun h ↦ absurd h
        (not_le.mpr (lt_meshVertexGeodesicDist_of_notMem_submesh G pos hRrMax hBall hv).2)⟩

end LocalSubmeshSufficiency

section AmbientSubmeshMatrices
variable {V E : Type*} [PseudoMetricSpace E] [Fintype V] [Nonempty V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (pos : V → E)

/-- **Single-pair thresholded distance identity on a local submesh**: for `R ≤ rMax` and `S`
containing the Euclidean `rMax`-ball around `u = closestMeshVertex pos x`, replacing global
`discreteGeodesicDist G pos x y` by `submeshGeodesicQuery` produces the exact same
`thresholdedDist G pos β hMax x y R`. -/
theorem thresholdedDistCore_submeshGeodesicQuery_eq {S : Finset (TauCeti.DoubledQuiver G)}
    (β hMax : ℝ) {x y : E} {R rMax : ℝ} (hRrMax : R ≤ rMax)
    (hBall : ∀ w : V, dist (pos (closestMeshVertex pos x)) (pos w) ≤ rMax →
      TauCeti.DoubledQuiver.vertex G w ∈ S)
    (hu : TauCeti.DoubledQuiver.vertex G (closestMeshVertex pos x) ∈ S) :
    thresholdedDistCore
      (submeshGeodesicQuery G pos S (closestMeshVertex pos x) hu (closestMeshVertex pos y))
      (dist x y) (β * hMax) R =
      thresholdedDist G pos β hMax x y R := by
  refine thresholdedDist_congr_of_le_cutoff G pos β hMax x y R ?_ ?_
  · rw [discreteGeodesicDist_def]; exact submeshGeodesicQuery_le_iff G pos hRrMax hBall hu
  · intro hle; rw [discreteGeodesicDist_def]
    exact submeshGeodesicQuery_eq_of_le G pos hRrMax hBall hu
      ((submeshGeodesicQuery_le_iff G pos hRrMax hBall hu).mp hle)

/-- Distributed point-to-source thresholded distance kernel evaluating `submeshGeodesicQuery` on
`S` from each locally anchored source vertex `closestMeshVertex pos (xSrc j)`. -/
noncomputable def submeshDistToSrc (S : Finset (TauCeti.DoubledQuiver G)) (β hMax : ℝ)
    {ιSrc : Type*} (xSrc : ιSrc → E)
    (hu : ∀ j : ιSrc, TauCeti.DoubledQuiver.vertex G (closestMeshVertex pos (xSrc j)) ∈ S)
    (r : ιSrc → ℝ) (x : E) (j : ιSrc) : WithTop ℝ :=
  thresholdedDistCore
    (submeshGeodesicQuery G pos S (closestMeshVertex pos (xSrc j)) (hu j)
      (closestMeshVertex pos x))
    (dist x (xSrc j)) (β * hMax) (r j)

lemma submeshDistToSrc_def (S : Finset (TauCeti.DoubledQuiver G)) (β hMax : ℝ) {ιSrc : Type*}
    (xSrc : ιSrc → E)
    (hu : ∀ j : ιSrc, TauCeti.DoubledQuiver.vertex G (closestMeshVertex pos (xSrc j)) ∈ S)
    (r : ιSrc → ℝ) (x : E) (j : ιSrc) :
    submeshDistToSrc G pos S β hMax xSrc hu r x j =
      thresholdedDistCore
        (submeshGeodesicQuery G pos S (closestMeshVertex pos (xSrc j)) (hu j)
          (closestMeshVertex pos x))
        (dist x (xSrc j)) (β * hMax) (r j) := rfl

@[simp, grind =] lemma submeshDistToSrc_apply (S : Finset (TauCeti.DoubledQuiver G)) (β hMax : ℝ)
    {ιSrc : Type*} (xSrc : ιSrc → E)
    (hu : ∀ j : ιSrc, TauCeti.DoubledQuiver.vertex G (closestMeshVertex pos (xSrc j)) ∈ S)
    (r : ιSrc → ℝ) (x : E) (j : ιSrc) :
    submeshDistToSrc G pos S β hMax xSrc hu r x j =
      thresholdedDistCore
        (submeshGeodesicQuery G pos S (closestMeshVertex pos (xSrc j)) (hu j)
          (closestMeshVertex pos x))
        (dist x (xSrc j)) (β * hMax) (r j) := rfl

/-- **Exact distributed kernel equivalence**: whenever `r j ≤ rMax` and `S` contains the Euclidean
`rMax`-ball around `closestMeshVertex pos (xSrc j)` for every `j`, `submeshDistToSrc` equals
global `geodesicDistToSrc` identically. -/
theorem submeshDistToSrc_eq_geodesicDistToSrc {S : Finset (TauCeti.DoubledQuiver G)} (β hMax : ℝ)
    {ιSrc : Type*} {xSrc : ιSrc → E} {r : ιSrc → ℝ} {rMax : ℝ} (hr_le : ∀ j : ιSrc, r j ≤ rMax)
    (hBall : ∀ (j : ιSrc) (w : V),
      dist (pos (closestMeshVertex pos (xSrc j))) (pos w) ≤ rMax →
        TauCeti.DoubledQuiver.vertex G w ∈ S)
    (hu : ∀ j : ιSrc, TauCeti.DoubledQuiver.vertex G (closestMeshVertex pos (xSrc j)) ∈ S) :
    submeshDistToSrc G pos S β hMax xSrc hu r = geodesicDistToSrc G pos β hMax xSrc r := by
  ext x j
  rw [submeshDistToSrc_apply, geodesicDistToSrc_apply, thresholdedDist_comm, dist_comm]
  exact thresholdedDistCore_submeshGeodesicQuery_eq G pos β hMax (hr_le j) (hBall j) (hu j)

/-- **Distributed `rbfInterpMatrix` sufficiency**: replacing global `discreteGeodesicDist` by
`submeshGeodesicQuery` on `S` yields the exact same collocation matrix `rbfInterpMatrix` whenever
`r j ≤ rMax` and `S` contains the `rMax`-balls around `closestMeshVertex pos (xSrc j)`. -/
theorem rbfInterpMatrix_submeshDistToSrc {S : Finset (TauCeti.DoubledQuiver G)} (β hMax : ℝ)
    {ιSrc : Type*} {xSrc : ιSrc → E} {r : ιSrc → ℝ} {rMax : ℝ} (hr_le : ∀ j : ιSrc, r j ≤ rMax)
    (hBall : ∀ (j : ιSrc) (w : V),
      dist (pos (closestMeshVertex pos (xSrc j))) (pos w) ≤ rMax →
        TauCeti.DoubledQuiver.vertex G w ∈ S)
    (hu : ∀ j : ιSrc, TauCeti.DoubledQuiver.vertex G (closestMeshVertex pos (xSrc j)) ∈ S) :
    rbfInterpMatrix xSrc (submeshDistToSrc G pos S β hMax xSrc hu r) r =
      rbfInterpMatrix xSrc (geodesicDistToSrc G pos β hMax xSrc r) r := by
  rw [submeshDistToSrc_eq_geodesicDistToSrc G pos β hMax hr_le hBall hu]

/-- **Distributed `rbfEvalMatrix` sufficiency**: replacing global `discreteGeodesicDist` by
`submeshGeodesicQuery` on `S` yields the exact same intergrid evaluation matrix `rbfEvalMatrix`
whenever `r j ≤ rMax` and `S` contains the `rMax`-balls around `closestMeshVertex pos (xSrc j)`. -/
theorem rbfEvalMatrix_submeshDistToSrc {S : Finset (TauCeti.DoubledQuiver G)} (β hMax : ℝ)
    {ιDst ιSrc : Type*} (xDst : ιDst → E) {xSrc : ιSrc → E} {r : ιSrc → ℝ} {rMax : ℝ}
    (hr_le : ∀ j : ιSrc, r j ≤ rMax)
    (hBall : ∀ (j : ιSrc) (w : V),
      dist (pos (closestMeshVertex pos (xSrc j))) (pos w) ≤ rMax →
        TauCeti.DoubledQuiver.vertex G w ∈ S)
    (hu : ∀ j : ιSrc, TauCeti.DoubledQuiver.vertex G (closestMeshVertex pos (xSrc j)) ∈ S) :
    rbfEvalMatrix xDst (submeshDistToSrc G pos S β hMax xSrc hu r) r =
      rbfEvalMatrix xDst (geodesicDistToSrc G pos β hMax xSrc r) r := by
  rw [submeshDistToSrc_eq_geodesicDistToSrc G pos β hMax hr_le hBall hu]

/-- **Distributed `rescaledRBFInterpolant` sufficiency**: replacing global `discreteGeodesicDist`
by `submeshGeodesicQuery` on `S` preserves `rescaledRBFInterpolant` identically everywhere. -/
theorem rescaledRBFInterpolant_submeshDistToSrc {S : Finset (TauCeti.DoubledQuiver G)}
    (β hMax : ℝ) {ιSrc : Type*} [Fintype ιSrc] {xSrc : ιSrc → E} {r : ιSrc → ℝ} {rMax : ℝ}
    (hr_le : ∀ j : ιSrc, r j ≤ rMax)
    (hBall : ∀ (j : ιSrc) (w : V),
      dist (pos (closestMeshVertex pos (xSrc j))) (pos w) ≤ rMax →
        TauCeti.DoubledQuiver.vertex G w ∈ S)
    (hu : ∀ j : ιSrc, TauCeti.DoubledQuiver.vertex G (closestMeshVertex pos (xSrc j)) ∈ S)
    (γf γone : ιSrc → ℝ) (x : E) :
    rescaledRBFInterpolant (submeshDistToSrc G pos S β hMax xSrc hu r) r γf γone x =
      rescaledRBFInterpolant (geodesicDistToSrc G pos β hMax xSrc r) r γf γone x := by
  rw [submeshDistToSrc_eq_geodesicDistToSrc G pos β hMax hr_le hBall hu]

/-- Concrete specialization of `rbfInterpMatrix_submeshDistToSrc` to `localRMaxSubmesh`: when every
`closestMeshVertex pos (xSrc j)` lies in `localAnchorVerts` and `0 < r j ≤ rMax`,
`localRMaxSubmesh` suffices to assemble `rbfInterpMatrix` with zero loss. -/
theorem rbfInterpMatrix_localRMaxSubmesh (localAnchorVerts : Finset V) (β hMax : ℝ) {ιSrc : Type*}
    {xSrc : ιSrc → E} {r : ιSrc → ℝ} {rMax : ℝ}
    (hAnchor : ∀ j : ιSrc, closestMeshVertex pos (xSrc j) ∈ localAnchorVerts)
    (hr_pos : ∀ j : ιSrc, 0 < r j) (hr_le : ∀ j : ιSrc, r j ≤ rMax) :
    rbfInterpMatrix xSrc
      (submeshDistToSrc G pos (localRMaxSubmesh G pos localAnchorVerts rMax) β hMax xSrc
        (fun j ↦ vertex_mem_localRMaxSubmesh_self G pos
          ((hr_pos j).le.trans (hr_le j)) (hAnchor j)) r) r =
      rbfInterpMatrix xSrc (geodesicDistToSrc G pos β hMax xSrc r) r :=
  rbfInterpMatrix_submeshDistToSrc G pos β hMax hr_le
    (fun j _ hw ↦ vertex_mem_localRMaxSubmesh_of_dist_le G pos (hAnchor j) hw)
    (fun j ↦ vertex_mem_localRMaxSubmesh_self G pos ((hr_pos j).le.trans (hr_le j)) (hAnchor j))

/-- Concrete specialization of `rbfEvalMatrix_submeshDistToSrc` to `localRMaxSubmesh` for
`0 < r j ≤ rMax`. -/
theorem rbfEvalMatrix_localRMaxSubmesh (localAnchorVerts : Finset V) (β hMax : ℝ)
    {ιDst ιSrc : Type*} (xDst : ιDst → E) {xSrc : ιSrc → E} {r : ιSrc → ℝ} {rMax : ℝ}
    (hAnchor : ∀ j : ιSrc, closestMeshVertex pos (xSrc j) ∈ localAnchorVerts)
    (hr_pos : ∀ j : ιSrc, 0 < r j) (hr_le : ∀ j : ιSrc, r j ≤ rMax) :
    rbfEvalMatrix xDst
      (submeshDistToSrc G pos (localRMaxSubmesh G pos localAnchorVerts rMax) β hMax xSrc
        (fun j ↦ vertex_mem_localRMaxSubmesh_self G pos
          ((hr_pos j).le.trans (hr_le j)) (hAnchor j)) r) r =
      rbfEvalMatrix xDst (geodesicDistToSrc G pos β hMax xSrc r) r :=
  rbfEvalMatrix_submeshDistToSrc G pos β hMax xDst hr_le
    (fun j _ hw ↦ vertex_mem_localRMaxSubmesh_of_dist_le G pos (hAnchor j) hw)
    (fun j ↦ vertex_mem_localRMaxSubmesh_self G pos ((hr_pos j).le.trans (hr_le j)) (hAnchor j))

end AmbientSubmeshMatrices

section SubmeshRadiusSharpness

/-- **Nontrivial sharpness of the `r_j ≤ rMax` cap for distributed `rMax`-submesh sufficiency**:
on the connected 2-vertex mesh `G = ⊤ : SimpleGraph (Fin 2)` in `EuclideanSpace ℝ (Fin 2)` with
`pos 0 = (0, 0)`, `pos 1 = (2, 0)` and `rMax = 1`:
1. If an un-capped support radius `rUncapped = max 3 rMax = 3 > rMax` is used, then on the
   `rMax`-submesh `S = localRMaxSubmesh G pos {0} rMax`, `submeshGeodesicQuery G pos S 0 hu 1 = ⊤`
   while global `meshVertexGeodesicDist G pos 0 1 = 2 ≤ rUncapped`, corrupting `thresholdedDist`
   and `extWendlandRBF` (`0 ≠ wendlandRBF 2 3`);
2. By contrast, under the `min`-capped radius `rCapped = min 3 rMax = 1 ≤ rMax`, local
   `submeshGeodesicQuery` and global `meshVertexGeodesicDist` produce identical thresholded
   distances (`= ⊤`) and RBF weights (`= 0`). -/
theorem submeshGeodesicQuery_gt_rMax_sharpness :
    let G : SimpleGraph (Fin 2) := ⊤
    let pos : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then !₂[0, 0] else !₂[2, 0]
    let rMax : ℝ := 1
    let rUncapped : ℝ := max 3 rMax
    let rCapped : ℝ := min 3 rMax
    let S := localRMaxSubmesh G pos {0} rMax
    have hu : TauCeti.DoubledQuiver.vertex G 0 ∈ S :=
      vertex_mem_localRMaxSubmesh_self G pos (by norm_num) (Finset.mem_singleton_self 0)
    Nontrivial (Fin 2) ∧ Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
    Function.Injective pos ∧
    rMax < rUncapped ∧ rCapped ≤ rMax ∧
    TauCeti.DoubledQuiver.vertex G 1 ∉ S ∧
    submeshGeodesicQuery G pos S 0 hu 1 = ⊤ ∧
    meshVertexGeodesicDist G pos 0 1 = ((2 : ℝ) : WithTop ℝ) ∧
    meshVertexGeodesicDist G pos 0 1 ≤ (rUncapped : WithTop ℝ) ∧
    thresholdedDist G pos 1 2 (pos 0) (pos 1) rUncapped = ((2 : ℝ) : WithTop ℝ) ∧
    extWendlandRBF
      (thresholdedDistCore (submeshGeodesicQuery G pos S 0 hu 1)
        (dist (pos 0) (pos 1)) (1 * 2) rUncapped) rUncapped = 0 ∧
    0 < extWendlandRBF (thresholdedDist G pos 1 2 (pos 0) (pos 1) rUncapped) rUncapped ∧
    extWendlandRBF
      (thresholdedDistCore (submeshGeodesicQuery G pos S 0 hu 1)
        (dist (pos 0) (pos 1)) (1 * 2) rUncapped) rUncapped ≠
      extWendlandRBF (thresholdedDist G pos 1 2 (pos 0) (pos 1) rUncapped) rUncapped ∧
    thresholdedDistCore (submeshGeodesicQuery G pos S 0 hu 1)
      (dist (pos 0) (pos 1)) (1 * 2) rCapped =
      thresholdedDist G pos 1 2 (pos 0) (pos 1) rCapped := by
  intro G pos rMax rUncapped rCapped S hu
  have hpos_eq : pos = twoPointPos 2 := rfl
  have hinj : Function.Injective pos := hpos_eq ▸ injective_twoPointPos (by norm_num)
  have hd01 : dist (pos 0) (pos 1) = 2 := by
    rw [hpos_eq]; exact dist_twoPointPos_zero_one (by norm_num)
  have h1_notMem : TauCeti.DoubledQuiver.vertex G 1 ∉ S := by
    rw [mem_localRMaxSubmesh_iff]
    rintro ⟨a, ha, hda⟩
    rw [Finset.mem_singleton] at ha; subst ha
    rw [TauCeti.DoubledQuiver.vertexEquiv_symm_vertex, hd01] at hda
    norm_num [rMax] at hda
  have hsub_top : submeshGeodesicQuery G pos S 0 hu 1 = ⊤ :=
    submeshGeodesicQuery_of_notMem G pos S 0 hu h1_notMem
  have hadj01 : G.Adj 0 1 := by decide
  have hm01 : meshVertexGeodesicDist G pos 0 1 = ((2 : ℝ) : WithTop ℝ) :=
    le_antisymm ((meshVertexGeodesicDist_le_of_adj G pos hadj01).trans_eq (by rw [hd01]))
      (by simpa only [hd01] using coe_dist_le_meshVertexGeodesicDist G pos 0 1)
  have hgh01 : discreteGeodesicDist G pos (pos 0) (pos 1) = ((2 : ℝ) : WithTop ℝ) := by
    rw [discreteGeodesicDist_pos_of_injective G hinj, hm01]
  have hrU : rUncapped = 3 := by norm_num [rUncapped, rMax]
  have htdU : thresholdedDist G pos 1 2 (pos 0) (pos 1) rUncapped = ((2 : ℝ) : WithTop ℝ) := by
    rw [thresholdedDist_of_le G pos, hd01]
    · rw [hgh01, hrU, WithTop.coe_le_coe]; norm_num
    · rw [hgh01, hd01, WithTop.coe_le_coe]; norm_num
  have hwpos : 0 < extWendlandRBF (thresholdedDist G pos 1 2 (pos 0) (pos 1) rUncapped)
      rUncapped := by
    rw [htdU, hrU, extWendlandRBF_coe]
    exact wendlandRBF_pos_of_lt (by norm_num) (by norm_num)
  have hsub_ext0 : extWendlandRBF
      (thresholdedDistCore (submeshGeodesicQuery G pos S 0 hu 1)
        (dist (pos 0) (pos 1)) (1 * 2) rUncapped) rUncapped = 0 := by
    rw [hsub_top, thresholdedDistCore_top, extWendlandRBF_top]
  have hcap_eq : thresholdedDistCore (submeshGeodesicQuery G pos S 0 hu 1)
      (dist (pos 0) (pos 1)) (1 * 2) rCapped =
      thresholdedDist G pos 1 2 (pos 0) (pos 1) rCapped := by
    have hc0 : closestMeshVertex pos (pos 0) = 0 := closestMeshVertex_pos_of_injective hinj 0
    have hc1 : closestMeshVertex pos (pos 1) = 1 := closestMeshVertex_pos_of_injective hinj 1
    simpa only [hc0, hc1] using
      thresholdedDistCore_submeshGeodesicQuery_eq G pos 1 2 (x := pos 0) (y := pos 1)
        (R := rCapped) (rMax := rMax) (by norm_num [rCapped, rMax])
        (fun w hw ↦ vertex_mem_localRMaxSubmesh_of_dist_le G pos (Finset.mem_singleton_self 0)
          (hc0 ▸ hw))
        (hc0.symm ▸ hu)
  exact ⟨inferInstance, inferInstance, hinj, by norm_num [rUncapped, rMax],
    by norm_num [rCapped, rMax], h1_notMem, hsub_top, hm01,
    by rw [hm01, hrU, WithTop.coe_le_coe]; norm_num,
    htdU, hsub_ext0, hwpos, by rw [hsub_ext0]; exact hwpos.ne, hcap_eq⟩

end SubmeshRadiusSharpness

end Papers.arxiv_2403_03665
