module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cashous Bortner, John Gilliana, Dev Patel,
   Zaia Tamras, "Graph-Based Proofs of Indistinguishability of Linear Compartmental Models",
   arXiv:2412.01135, https://arxiv.org/abs/2412.01135. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01135.Indistinguishability

/-!
# Worked Running Examples, Figures, and Explicit Coefficient Computations

Formalization of the graph, model, elementary-symmetric, associated-graph, and indistinguishability
examples (and accompanying TikZ figures) in Cashous Bortner, John Gilliana, Dev Patel, and Zaia
Tamras, *Graph-Based Proofs of Indistinguishability of Linear Compartmental Models*
(`arXiv:2412.01135`, submitted 2024-12-02). The step-by-step differential elimination example
(`Example ex:ioequation`) and its compiled intermediate-step counterexamples live in
`Papers/arxiv_2412_01135/EliminationExamples.lean`.

## Main declarations

- `Papers.arxiv_2412_01135.exampleUndirectedPath`, `exampleUndirectedPath_isAcyclic`,
  `isIncomingForest_orientedPath_four`, `incomingForests_orientedPath_four_two`,
  `incomingForestsPath_orientedPath_four_two`, `productivity_orientedPath_four`
- `Papers.arxiv_2412_01135.LinearCompartmentalModel.modelM3`, `m3a21`, `m3a32`, `m3a43`, `m3a03`,
  `compartmentalMatrix_modelM3`, `isCompartmentalTrajectory_modelM3_iff`, `coeffMapAt_modelM3`,
  `modelM3_io_equation`
- `Papers.arxiv_2412_01135.LinearCompartmentalModel.modelM4`, `m4a21`, `m4a32`, `m4a43`, `m4a34`,
  `modelM4_io_equation`, `isPermIndistinguishableVia_modelM3_modelM4`,
  `modelM3_ne_modelM4_and_isPermIndistinguishable`
- `Papers.arxiv_2412_01135.elemSymmOn_fin_four`
- `Papers.arxiv_2412_01135.LinearCompartmentalModel.associatedGraphStar_modelM3`,
  `associatedGraphStar_modelM4_adj`, `incomingForests_modelM3_one`,
  `incomingForests_modelM3_two`, `incomingForests_modelM3_three`,
  `incomingForests_modelM3_four`, `incomingForestsPath_modelM3_star`,
  `ioCoeffC_modelM3_eq`, `ioCoeffDAt_modelM3_eq`

## Source correspondence

- `indist-ug.tex`:
  - `Example ex:graphs` & `Figure fig:graphs` (`L192-296`), incoming-forest example (`L306-314`),
    and productivity example (`L329-334`).
  - `Example ex:path` & `Figure fig:path` (`L353-411`) and ODE/matrix example (`L441-471`).
  - Coefficient map example (`L553-570`) and `Example ex:indist` & `Figure fig:indist` (`L587-676`).
  - `Example ex:elemsymm` & remark (`L692-707`).
  - Associated-graph `Figure fig:tilde` (`L732-843`), `Example ex:iobygraph` (`L884-915`), and
    `Example ex:firstsigma` (`L1106-1129`).

## Formalization Notes

- `Example ex:firstsigma` (`indist-ug.tex:1110,1114,1118,1122`) omits a comma inside the set
  difference notation `Q_3 \setminus \{a_{03}a_{(3+1)3}\}`, while the expanded polynomials on the
  adjacent lines use `{a_{03}, a_{43}}`. Substantial arithmetic discrepancies in
  `Example ex:ioequation` are documented with counterexamples in `EliminationExamples.lean`.
-/

public section

open scoped BigOperators Graph

namespace Papers.arxiv_2412_01135

/-! ### Graph Examples (`ex:graphs`, `fig:graphs`, L306-314, L329-334) -/

section GraphExamples

/-- Undirected path graph $G$ on 4 vertices (`Fin 4`) from `Example ex:graphs` /
`Figure fig:graphs`. -/
def exampleUndirectedPath : SimpleGraph (Fin 4) :=
  (Digraph.orientedPath 4).toSimpleGraphInclusive

lemma exampleUndirectedPath_def :
    exampleUndirectedPath = (Digraph.orientedPath 4).toSimpleGraphInclusive := by
  unfold exampleUndirectedPath; rfl

/-- Adjacency in `exampleUndirectedPath` connects consecutive vertices along `0 - 1 - 2 - 3`. -/
theorem exampleUndirectedPath_adj (u v : Fin 4) :
    exampleUndirectedPath.Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val := by
  rw [exampleUndirectedPath_def, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
    Digraph.orientedPath_adj, Digraph.orientedPath_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl; omega

/-- The undirected path graph $G$ on 4 vertices is a forest (`SimpleGraph.IsAcyclic`). -/
theorem exampleUndirectedPath_isAcyclic : exampleUndirectedPath.IsAcyclic := by
  rw [exampleUndirectedPath_def]
  exact (Digraph.isRootedForest_orientedPath 4).isOrientedForest.isAcyclic_toSimpleGraphInclusive

private theorem isForest_restrictGraph_subset_orientedPath {n : ℕ}
    {F : Finset (Fin n × Fin n)} (hF : F ⊆ arcFinset (Digraph.orientedPath n)) :
    ((pairMultigraph (Fin n)).restrictGraph F).IsForest := by
  set G := (pairMultigraph (Fin n)).restrictGraph F
  refine Graph.isForest_iff_forall_isBridge.mpr fun e heG ↦ ?_
  have heF : e ∈ F := by simpa [G] using heG
  have hlink : G.IsLink e e.1 e.2 :=
    ((pairMultigraph (Fin n)).restrictGraph_isLink F e e.1 e.2).mpr
      ⟨heF, .inl ⟨pairMultigraph_src _ e, pairMultigraph_tgt _ e⟩⟩
  rw [hlink.isBridge_iff_forall_walk_mem_edges]
  intro p; by_contra he_not
  have he_adj : e.1.val + 1 = e.2.val := by
    simpa [Digraph.orientedPath_adj] using mem_arcFinset.mp (hF heF)
  let side : Fin n → Bool := fun w ↦ decide (w.val ≤ e.1.val)
  have hwalk : ∀ {x y : Fin n} (w : G.Walk x y), e ∉ w.edges → side x = side y := fun w ↦ by
    induction w with
    | nil => exact fun _ ↦ rfl
    | @cons x y z f hf tail ih =>
      intro hnot; simp only [Graph.Walk.edges_cons, List.mem_cons, not_or] at hnot
      obtain ⟨hfF, hends⟩ := ((pairMultigraph (Fin n)).restrictGraph_isLink F f x y).mp hf
      have hfe : f ≠ e := fun h ↦ hnot.1 h.symm
      have hf_adj : f.1.val + 1 = f.2.val := by
        simpa [Digraph.orientedPath_adj] using mem_arcFinset.mp (hF hfF)
      have hne : f.1.val ≠ e.1.val := fun heq ↦
        hfe (Prod.ext (Fin.ext heq) (Fin.ext (by omega)))
      have hsame : side f.1 = side f.2 := by
        simp only [side, decide_eq_decide]; omega
      have hxy : side x = side y := by
        simp only [pairMultigraph_src, pairMultigraph_tgt] at hends
        rcases hends with ⟨hsrc, htgt⟩ | ⟨hsrc, htgt⟩
        · rw [← hsrc, ← htgt]; exact hsame
        · rw [← hsrc, ← htgt]; exact hsame.symm
      exact hxy.trans (ih hnot.2)
  have h12 := hwalk p he_not
  simp only [side, decide_eq_decide] at h12
  omega

/-- Every subset of arcs of `Digraph.orientedPath 4` (including the whole graph $G'$) is an
incoming forest. -/
theorem isIncomingForest_of_subset_orientedPath {F : Finset (Fin 4 × Fin 4)}
    (hF : F ⊆ arcFinset (Digraph.orientedPath 4)) : IsIncomingForest F := by
  rw [isIncomingForest_iff]
  refine ⟨isForest_restrictGraph_subset_orientedPath hF, fun u v₁ v₂ h₁ h₂ ↦ ?_⟩
  have ha₁ : u.val + 1 = v₁.val := by
    simpa [Digraph.orientedPath_adj] using mem_arcFinset.mp (hF h₁)
  have ha₂ : u.val + 1 = v₂.val := by
    simpa [Digraph.orientedPath_adj] using mem_arcFinset.mp (hF h₂)
  exact Fin.ext (ha₁.symm.trans ha₂)

/-- The directed 4-vertex path $G'$ is an incoming forest. -/
theorem isIncomingForest_orientedPath_four :
    IsIncomingForest (arcFinset (Digraph.orientedPath 4)) :=
  isIncomingForest_of_subset_orientedPath Finset.Subset.rfl

/-- Outgoing-edge property on `Digraph.orientedPath 4`: vertices `0, 1, 2` each have a unique
outgoing arc, while vertex `3` has none. -/
theorem outdeg_orientedPath_four :
    (∃! v, (Digraph.orientedPath 4).Adj 0 v) ∧ (∃! v, (Digraph.orientedPath 4).Adj 1 v) ∧
      (∃! v, (Digraph.orientedPath 4).Adj 2 v) ∧ (∀ v, ¬ (Digraph.orientedPath 4).Adj 3 v) := by
  refine ⟨⟨1, by simp [Digraph.orientedPath_adj], fun v hv ↦ ?_⟩,
    ⟨2, by simp [Digraph.orientedPath_adj], fun v hv ↦ ?_⟩,
    ⟨3, by simp [Digraph.orientedPath_adj], fun v hv ↦ ?_⟩, fun v hv ↦ ?_⟩ <;>
    simp only [Digraph.orientedPath_adj] at hv <;> omega

/-- Explicit arc set of $G' = \mathrm{orientedPath}\ 4$. -/
theorem arcFinset_orientedPath_four :
    arcFinset (Digraph.orientedPath 4) = {(0, 1), (1, 2), (2, 3)} := by
  ext ⟨u, v⟩
  simp only [mem_arcFinset, Digraph.orientedPath_adj, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]
  fin_cases u <;> fin_cases v <;> simp

/-- Explicit 2-edge incoming forests $\mathcal{F}_2(G')$ on `Digraph.orientedPath 4`. -/
theorem incomingForests_orientedPath_four_two :
    incomingForests (Digraph.orientedPath 4) 2 =
      {{(0, 1), (1, 2)}, {(0, 1), (2, 3)}, {(1, 2), (2, 3)}} := by
  ext F
  simp only [mem_incomingForests, arcFinset_orientedPath_four]
  have hpow : ({(0, 1), (1, 2), (2, 3)} : Finset (Fin 4 × Fin 4)).powersetCard 2 =
      {{(0, 1), (1, 2)}, {(0, 1), (2, 3)}, {(1, 2), (2, 3)}} := by decide
  constructor
  · rintro ⟨hsub, _, hcard⟩
    rw [← hpow, Finset.mem_powersetCard]
    exact ⟨hsub, hcard⟩
  · intro hF
    rcases Finset.mem_insert.mp hF with rfl | hF
    · exact ⟨by decide, isIncomingForest_of_subset_orientedPath (by
        rw [arcFinset_orientedPath_four]; decide), by decide⟩
    · rcases Finset.mem_insert.mp hF with rfl | hF
      · exact ⟨by decide, isIncomingForest_of_subset_orientedPath (by
          rw [arcFinset_orientedPath_four]; decide), by decide⟩
      · rw [Finset.mem_singleton] at hF; subst hF
        exact ⟨by decide, isIncomingForest_of_subset_orientedPath (by
          rw [arcFinset_orientedPath_four]; decide), by decide⟩

/-- Explicit 2-edge incoming forests $\mathcal{F}_2^{1,2}(G')$ containing a path `0 ↝ 1`
(1-indexed `1 ↝ 2`). -/
theorem incomingForestsPath_orientedPath_four_two :
    incomingForestsPath (Digraph.orientedPath 4) 2 0 1 =
      {{(0, 1), (1, 2)}, {(0, 1), (2, 3)}} := by
  ext F
  simp only [mem_incomingForestsPath, incomingForests_orientedPath_four_two, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hF | hF | hF, hr⟩
    · exact .inl hF
    · exact .inr hF
    · subst hF
      exfalso
      let inv : Fin 4 → Prop := fun x ↦ x ≠ 1
      have hinv : ∀ {a b : Fin 4}, Relation.ReflTransGen (fun u v ↦ ∃ e ∈ ({(1, 2), (2, 3)} :
          Finset (Fin 4 × Fin 4)), (pairMultigraph (Fin 4)).src e = u ∧
          (pairMultigraph (Fin 4)).tgt e = v) a b → inv a → inv b := by
        intro a b hrt
        induction hrt with
        | refl => exact id
        | @tail x y _ hxy ih =>
          intro ha
          obtain ⟨e, he, hs, ht⟩ := hxy
          simp only [pairMultigraph_src, pairMultigraph_tgt] at hs ht
          rcases Finset.mem_insert.mp he with rfl | he
          · simp only at ht; rw [← ht]; decide
          · rw [Finset.mem_singleton] at he; subst he
            simp only at ht; rw [← ht]; decide
      exact hinv ((DirectedMultigraph.reachesIn_def _ _ _ _).mp hr) (by decide) rfl
  · rintro (rfl | rfl)
    · refine ⟨.inl rfl, ?_⟩
      simpa [pairMultigraph_src, pairMultigraph_tgt] using
        DirectedMultigraph.ReachesIn.single (G := pairMultigraph (Fin 4))
          (Finset.mem_insert_self (0, 1) {(1, 2)})
    · refine ⟨.inr (.inl rfl), ?_⟩
      simpa [pairMultigraph_src, pairMultigraph_tgt] using
        DirectedMultigraph.ReachesIn.single (G := pairMultigraph (Fin 4))
          (Finset.mem_insert_self (0, 1) {(2, 3)})

/-- Productivity of $G'$ equals the product $a_{21} a_{32} a_{43}$ (`L329-334`). -/
theorem productivity_orientedPath_four {R : Type*} [CommMonoid R] (L : Fin 4 × Fin 4 → R) :
    productivity L (arcFinset (Digraph.orientedPath 4)) = L (0, 1) * L (1, 2) * L (2, 3) := by
  rw [productivity_def, arcFinset_orientedPath_four, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton, mul_assoc]

end GraphExamples

/-! ### Running Models $\mathcal{M}_3$ (`ex:path`, `fig:path`) and $\mathcal{M}_4$ (`ex:indist`) -/

namespace LinearCompartmentalModel

section RunningModels

/-- Running skeletal path model $\mathcal{M}_3 = (P_4, \{1\}, \{4\}, \{3\})$ from `Example ex:path`
(0-indexed on `Fin 4` with leak at `2`). -/
abbrev modelM3 : LinearCompartmentalModel (Fin 4) :=
  pathLeakModel 4 (by omega) ⟨2, by omega⟩

/-- Running return-cycle model $\mathcal{M}_4 = (P_4 \cup \{4 \to 3\}, \{1\}, \{4\}, \emptyset)$
from `Example ex:indist` (0-indexed on `Fin 4`). -/
abbrev modelM4 : LinearCompartmentalModel (Fin 4) :=
  pathCycleModel 4 (by omega)

/-- Forward transfer parameter $a_{21}$ (`0 → 1`) of `modelM3`. -/
def m3a21 : modelM3.Param := pathLeakEdgeParam 4 (by omega) ⟨2, by omega⟩ 0

/-- Forward transfer parameter $a_{32}$ (`1 → 2`) of `modelM3`. -/
def m3a32 : modelM3.Param := pathLeakEdgeParam 4 (by omega) ⟨2, by omega⟩ 1

/-- Forward transfer parameter $a_{43}$ (`2 → 3`) of `modelM3`. -/
def m3a43 : modelM3.Param := pathLeakEdgeParam 4 (by omega) ⟨2, by omega⟩ 2

/-- Leak rate parameter $a_{03}$ (`2 → 0`) of `modelM3`. -/
def m3a03 : modelM3.Param := pathLeakRateParam 4 (by omega) ⟨2, by omega⟩

lemma m3a21_def : m3a21 = pathLeakEdgeParam 4 (by omega) ⟨2, by omega⟩ 0 := by unfold m3a21; rfl
lemma m3a32_def : m3a32 = pathLeakEdgeParam 4 (by omega) ⟨2, by omega⟩ 1 := by unfold m3a32; rfl
lemma m3a43_def : m3a43 = pathLeakEdgeParam 4 (by omega) ⟨2, by omega⟩ 2 := by unfold m3a43; rfl
lemma m3a03_def : m3a03 = pathLeakRateParam 4 (by omega) ⟨2, by omega⟩ := by unfold m3a03; rfl

@[simp] theorem m3a21_coe : m3a21.1 = .edge 0 1 := by rw [m3a21_def]; simp
@[simp] theorem m3a32_coe : m3a32.1 = .edge 1 2 := by rw [m3a32_def]; simp
@[simp] theorem m3a43_coe : m3a43.1 = .edge 2 3 := by rw [m3a43_def]; simp
@[simp] theorem m3a03_coe : m3a03.1 = .leak 2 := by rw [m3a03_def]; simp

/-- Forward transfer parameter $a_{21}$ (`0 → 1`) of `modelM4`. -/
def m4a21 : modelM4.Param := pathCycleEdgeParam 4 (by omega) 0

/-- Forward transfer parameter $a_{32}$ (`1 → 2`) of `modelM4`. -/
def m4a32 : modelM4.Param := pathCycleEdgeParam 4 (by omega) 1

/-- Forward transfer parameter $a_{43}$ (`2 → 3`) of `modelM4`. -/
def m4a43 : modelM4.Param := pathCycleEdgeParam 4 (by omega) 2

/-- Return transfer parameter $a_{34}$ (`3 → 2`) of `modelM4`. -/
def m4a34 : modelM4.Param := pathReturnEdgeParam 4 (by omega)

lemma m4a21_def : m4a21 = pathCycleEdgeParam 4 (by omega) 0 := by unfold m4a21; rfl
lemma m4a32_def : m4a32 = pathCycleEdgeParam 4 (by omega) 1 := by unfold m4a32; rfl
lemma m4a43_def : m4a43 = pathCycleEdgeParam 4 (by omega) 2 := by unfold m4a43; rfl
lemma m4a34_def : m4a34 = pathReturnEdgeParam 4 (by omega) := by unfold m4a34; rfl

@[simp] theorem m4a21_coe : m4a21.1 = .edge 0 1 := by rw [m4a21_def]; simp
@[simp] theorem m4a32_coe : m4a32.1 = .edge 1 2 := by rw [m4a32_def]; simp
@[simp] theorem m4a43_coe : m4a43.1 = .edge 2 3 := by rw [m4a43_def]; simp
@[simp] theorem m4a34_coe : m4a34.1 = .edge 3 2 := by rw [m4a34_def]; simp

/-- Explicit parameter set $\mathcal{P}(\mathcal{M}_3) = \{a_{03}, a_{21}, a_{32}, a_{43}\}$. -/
theorem univ_param_modelM3 :
    (Finset.univ : Finset modelM3.Param) = {m3a03, m3a21, m3a32, m3a43} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hp := (pathLeakParamEquivSum 4 (by omega) ⟨2, by omega⟩).symm_apply_apply p
  rcases h : pathLeakParamEquivSum 4 (by omega) ⟨2, by omega⟩ p with m | ⟨⟩
  · fin_cases m
    · exact .inr (.inl (by
        rw [h, pathLeakParamEquivSum_symm_inl] at hp; rw [m3a21_def]; exact hp.symm))
    · exact .inr (.inr (.inl (by
        rw [h, pathLeakParamEquivSum_symm_inl] at hp; rw [m3a32_def]; exact hp.symm)))
    · exact .inr (.inr (.inr (by
        rw [h, pathLeakParamEquivSum_symm_inl] at hp; rw [m3a43_def]; exact hp.symm)))
  · exact .inl (by rw [h, pathLeakParamEquivSum_symm_inr] at hp; rw [m3a03_def]; exact hp.symm)

/-- Explicit parameter set $\mathcal{P}(\mathcal{M}_4) = \{a_{34}, a_{21}, a_{32}, a_{43}\}$. -/
theorem univ_param_modelM4 :
    (Finset.univ : Finset modelM4.Param) = {m4a34, m4a21, m4a32, m4a43} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hp := (pathCycleParamEquivSum 4 (by omega)).symm_apply_apply p
  rcases h : pathCycleParamEquivSum 4 (by omega) p with m | ⟨⟩
  · fin_cases m
    · exact .inr (.inl (by
        rw [h, pathCycleParamEquivSum_symm_inl] at hp; rw [m4a21_def]; exact hp.symm))
    · exact .inr (.inr (.inl (by
        rw [h, pathCycleParamEquivSum_symm_inl] at hp; rw [m4a32_def]; exact hp.symm)))
    · exact .inr (.inr (.inr (by
        rw [h, pathCycleParamEquivSum_symm_inl] at hp; rw [m4a43_def]; exact hp.symm)))
  · exact .inl (by rw [h, pathCycleParamEquivSum_symm_inr] at hp; rw [m4a34_def]; exact hp.symm)

/-- Explicit $4 \times 4$ compartmental matrix of $\mathcal{M}_3$ (`indist-ug.tex:457-462`). -/
theorem compartmentalMatrix_modelM3 (R : Type*) [CommRing R] (a : modelM3.Param → R) :
    modelM3.compartmentalMatrix a = Matrix.of fun i j : Fin 4 ↦
      match i, j with
      | 0, 0 => -a m3a21
      | 1, 0 => a m3a21
      | 1, 1 => -a m3a32
      | 2, 1 => a m3a32
      | 2, 2 => -(a m3a03 + a m3a43)
      | 3, 2 => a m3a43
      | _, _ => 0 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [compartmentalMatrix_apply, Matrix.of_apply, pathLeakModel_graph,
      pathLeakModel_leaks, Digraph.orientedPath_adj, Fin.sum_univ_four, Finset.mem_singleton] <;>
    norm_num [m3a21_def, m3a32_def, m3a43_def, m3a03_def, pathLeakEdgeParam_def,
      pathLeakRateParam_def]

/-- Explicit ODE characterization \eqref{eq:iofind1}--\eqref{eq:iofind5} of trajectories of
$\mathcal{M}_3$. -/
theorem isCompartmentalTrajectory_modelM3_iff (a : modelM3.Param → ℝ) (x u y : ℝ → Fin 4 → ℝ) :
    modelM3.IsCompartmentalTrajectory a x u y ↔
      (∀ t, u t 1 = 0 ∧ u t 2 = 0 ∧ u t 3 = 0 ∧ y t 3 = x t 3) ∧
      (∀ t, HasDerivAt (fun s ↦ x s 0) (-a m3a21 * x t 0 + u t 0) t) ∧
      (∀ t, HasDerivAt (fun s ↦ x s 1) (a m3a21 * x t 0 - a m3a32 * x t 1) t) ∧
      (∀ t, HasDerivAt (fun s ↦ x s 2) (a m3a32 * x t 1 - (a m3a03 + a m3a43) * x t 2) t) ∧
      (∀ t, HasDerivAt (fun s ↦ x s 3) (a m3a43 * x t 2) t) := by
  rw [isCompartmentalTrajectory_iff]
  have hcm := compartmentalMatrix_modelM3 ℝ a
  have hin : ∀ i : Fin 4, i ∉ modelM3.inputs ↔ i = 1 ∨ i = 2 ∨ i = 3 := fun i ↦ by
    fin_cases i <;> simp
  have hout : ∀ j : Fin 4, j ∈ modelM3.outputs ↔ j = 3 := fun j ↦ by
    fin_cases j <;> simp
  constructor
  · rintro ⟨hu, hy, hode⟩
    simp_rw [hcm] at hode
    refine ⟨fun t ↦ ⟨hu 1 ((hin 1).mpr (.inl rfl)) t, hu 2 ((hin 2).mpr (.inr (.inl rfl))) t,
        hu 3 ((hin 3).mpr (.inr (.inr rfl))) t, hy 3 ((hout 3).mpr rfl) t⟩,
      fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · simpa [Fin.sum_univ_four, neg_mul] using hode 0 t
    · exact (hode 1 t).congr_deriv (by
        simp [Fin.sum_univ_four, hu 1 ((hin 1).mpr (.inl rfl)) t]; ring)
    · exact (hode 2 t).congr_deriv (by
        simp [Fin.sum_univ_four, hu 2 ((hin 2).mpr (.inr (.inl rfl))) t]; ring)
    · exact (hode 3 t).congr_deriv (by
        simp [Fin.sum_univ_four, hu 3 ((hin 3).mpr (.inr (.inr rfl))) t])
  · rintro ⟨huy, h0, h1, h2, h3⟩
    simp_rw [hcm]
    refine ⟨fun i hi t ↦ ?_, fun j hj t ↦ ?_, fun i t ↦ ?_⟩
    · rcases (hin i).mp hi with rfl | rfl | rfl
      · exact (huy t).1
      · exact (huy t).2.1
      · exact (huy t).2.2.1
    · rw [(hout j).mp hj]; exact (huy t).2.2.2
    · have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl | rfl
      · simpa [Fin.sum_univ_four, neg_mul] using h0 t
      · exact (h1 t).congr_deriv (by simp [Fin.sum_univ_four, (huy t).1]; ring)
      · exact (h2 t).congr_deriv (by simp [Fin.sum_univ_four, (huy t).2.1]; ring)
      · exact (h3 t).congr_deriv (by simp [Fin.sum_univ_four, (huy t).2.2.1])

private lemma elemSymmOn_singleton {σ : Type*} (R : Type*) [CommSemiring R]
    (k : ℤ) (x : σ) :
    elemSymmOn R k ({x} : Finset σ) =
      if k = 0 then 1 else if k = 1 then MvPolynomial.X x else 0 := by
  classical
  rw [show ({x} : Finset σ) = insert x ∅ from rfl,
    elemSymmOn_insert R k (Finset.notMem_empty x)]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k < 0 ∨ 1 < k) with rfl | rfl | hneg | hgt
  · simp [elemSymmOn_of_neg R (by omega : (-1 : ℤ) < 0)]
  · simp [elemSymmOn_empty_of_ne_zero R (by omega : (1 : ℤ) ≠ 0)]
  · rw [elemSymmOn_of_neg R hneg, elemSymmOn_of_neg R (by omega : k - 1 < 0)]
    split_ifs <;> simp_all
  · rw [elemSymmOn_empty_of_ne_zero R (by omega), elemSymmOn_empty_of_ne_zero R (by omega)]
    split_ifs <;> simp_all

private theorem elemSymmOn_pair_eval {σ : Type*} [DecidableEq σ] (a : σ → ℝ)
    (p₀ p₁ p₂ p₃ : σ) (hp01 : p₀ ≠ p₁) (hp02 : p₀ ≠ p₂) (hp03 : p₀ ≠ p₃)
    (hp12 : p₁ ≠ p₂) (hp13 : p₁ ≠ p₃) (hp23 : p₂ ≠ p₃)
    (S : Finset σ) (hS : S = {p₀, p₁, p₂, p₃}) :
    MvPolynomial.eval a (elemSymmOn ℝ 1 S - (MvPolynomial.X p₀ * MvPolynomial.X p₃) *
        elemSymmOn ℝ (-1) (S \ {p₀, p₃})) = a p₁ + a p₂ + a p₀ + a p₃ ∧
      MvPolynomial.eval a (elemSymmOn ℝ 2 S - (MvPolynomial.X p₀ * MvPolynomial.X p₃) *
        elemSymmOn ℝ 0 (S \ {p₀, p₃})) =
        a p₁ * a p₂ + a p₁ * a p₀ + a p₁ * a p₃ + a p₂ * a p₀ + a p₂ * a p₃ ∧
      MvPolynomial.eval a (elemSymmOn ℝ 3 S - (MvPolynomial.X p₀ * MvPolynomial.X p₃) *
        elemSymmOn ℝ 1 (S \ {p₀, p₃})) =
        a p₁ * a p₂ * a p₃ + a p₁ * a p₂ * a p₀ := by
  subst hS
  have hp01' : p₀ ∉ ({p₁, p₂, p₃} : Finset σ) := by simp [hp01, hp02, hp03]
  have hp12' : p₁ ∉ ({p₂, p₃} : Finset σ) := by simp [hp12, hp13]
  have hp23' : p₂ ∉ ({p₃} : Finset σ) := by simp [hp23]
  have hsdiff : ({p₀, p₁, p₂, p₃} \ {p₀, p₃} : Finset σ) = {p₁, p₂} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    grind
  have hp1_2 : p₁ ∉ ({p₂} : Finset σ) := by simp [hp12]
  simp only [hsdiff, elemSymmOn_insert _ _ hp01', elemSymmOn_insert _ _ hp12',
    elemSymmOn_insert _ _ hp23', elemSymmOn_insert _ _ hp1_2, elemSymmOn_singleton]
  norm_num
  refine ⟨by ring, by ring, by ring⟩

private lemma modelM3_param_ne :
    m3a03 ≠ m3a21 ∧ m3a03 ≠ m3a32 ∧ m3a03 ≠ m3a43 ∧
      m3a21 ≠ m3a32 ∧ m3a21 ≠ m3a43 ∧ m3a32 ≠ m3a43 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have hc := congrArg Subtype.val h <;> simp at hc

private lemma modelM4_param_ne :
    m4a34 ≠ m4a21 ∧ m4a34 ≠ m4a32 ∧ m4a34 ≠ m4a43 ∧
      m4a21 ≠ m4a32 ∧ m4a21 ≠ m4a43 ∧ m4a32 ≠ m4a43 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have hc := congrArg Subtype.val h <;> simp at hc

/-- Explicit input-output ODE of $\mathcal{M}_3$ (`indist-ug.tex:540-541`). -/
theorem modelM3_io_equation {a : modelM3.Param → ℝ} {x u y : ℝ → Fin 4 → ℝ}
    (htraj : modelM3.IsCompartmentalTrajectory a x u y)
    (hx : ∀ v, ContDiff ℝ 4 (fun t ↦ x t v)) (hu : ∀ v, ContDiff ℝ 4 (fun t ↦ u t v)) (t : ℝ) :
    iteratedDeriv 4 (fun s ↦ y s 3) t +
        (a m3a21 + a m3a32 + a m3a03 + a m3a43) * iteratedDeriv 3 (fun s ↦ y s 3) t +
        (a m3a21 * a m3a32 + a m3a21 * a m3a03 + a m3a21 * a m3a43 +
          a m3a32 * a m3a03 + a m3a32 * a m3a43) * iteratedDeriv 2 (fun s ↦ y s 3) t +
        (a m3a21 * a m3a32 * a m3a43 + a m3a21 * a m3a32 * a m3a03) *
          iteratedDeriv 1 (fun s ↦ y s 3) t =
      (a m3a21 * a m3a32 * a m3a43) * u t 0 := by
  have hio := pathLeakModel_io_equation 4 (by omega) ⟨2, by omega⟩ (by dsimp; omega) htraj hx hu t
  have hIco : Finset.Ico 1 4 = {1, 2, 3} := by decide
  rw [hIco, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, Fin.prod_univ_three] at hio
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := modelM3_param_ne
  obtain ⟨hc3, hc2, hc1⟩ := elemSymmOn_pair_eval a m3a03 m3a21 m3a32 m3a43
    h01 h02 h03 h12 h13 h23 Finset.univ univ_param_modelM3
  have hm0 : pathLeakRateParam 4 (by omega) ⟨2, by omega⟩ = m3a03 := m3a03_def.symm
  have hm3 : pathNextEdgeParam 4 (by omega) ⟨2, by omega⟩ (by dsimp; omega) = m3a43 := by
    rw [pathNextEdgeParam_eq_pathLeakEdgeParam]; exact m3a43_def.symm
  have hfin3 : ∀ h, (⟨4 - 1, h⟩ : Fin 4) = 3 := fun _ ↦ rfl
  have hfin0 : ∀ h, (⟨0, h⟩ : Fin 4) = 0 := fun _ ↦ rfl
  rw [hm0, hm3] at hio
  simp_rw [hfin3, hfin0] at hio
  rw [show ((4 : ℕ) : ℤ) - (1 : ℕ) = 3 from rfl, show (3 : ℤ) - 2 = 1 from rfl,
    show ((4 : ℕ) : ℤ) - (2 : ℕ) = 2 from rfl, show (2 : ℤ) - 2 = 0 from rfl,
    show ((4 : ℕ) : ℤ) - (3 : ℕ) = 1 from rfl, show (1 : ℤ) - 2 = -1 from rfl] at hio
  rw [hc1, hc2, hc3] at hio
  rw [← sub_eq_zero] at hio ⊢
  rw [← hio]
  simp only [m3a21_def, m3a32_def, m3a43_def]
  ring

/-- Explicit input-output ODE of $\mathcal{M}_4$ (`indist-ug.tex:660-662`). -/
theorem modelM4_io_equation {a : modelM4.Param → ℝ} {x u y : ℝ → Fin 4 → ℝ}
    (htraj : modelM4.IsCompartmentalTrajectory a x u y)
    (hx : ∀ v, ContDiff ℝ 4 (fun t ↦ x t v)) (hu : ∀ v, ContDiff ℝ 4 (fun t ↦ u t v)) (t : ℝ) :
    iteratedDeriv 4 (fun s ↦ y s 3) t +
        (a m4a21 + a m4a32 + a m4a34 + a m4a43) * iteratedDeriv 3 (fun s ↦ y s 3) t +
        (a m4a21 * a m4a32 + a m4a21 * a m4a34 + a m4a21 * a m4a43 +
          a m4a32 * a m4a34 + a m4a32 * a m4a43) * iteratedDeriv 2 (fun s ↦ y s 3) t +
        (a m4a21 * a m4a32 * a m4a43 + a m4a21 * a m4a32 * a m4a34) *
          iteratedDeriv 1 (fun s ↦ y s 3) t =
      (a m4a21 * a m4a32 * a m4a43) * u t 0 := by
  have hio := pathCycleModel_io_equation 4 (by omega) htraj hx hu t
  have hIco : Finset.Ico 1 4 = {1, 2, 3} := by decide
  rw [hIco, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, Fin.prod_univ_three] at hio
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := modelM4_param_ne
  obtain ⟨hc3, hc2, hc1⟩ := elemSymmOn_pair_eval a m4a34 m4a21 m4a32 m4a43
    h01 h02 h03 h12 h13 h23 Finset.univ univ_param_modelM4
  have hm0 : pathReturnEdgeParam 4 (by omega) = m4a34 := m4a34_def.symm
  have hm3 : pathLastForwardParam 4 (by omega) = m4a43 := by
    rw [pathLastForwardParam_eq_pathCycleEdgeParam]; exact m4a43_def.symm
  have hfin3 : ∀ h, (⟨4 - 1, h⟩ : Fin 4) = 3 := fun _ ↦ rfl
  have hfin0 : ∀ h, (⟨0, h⟩ : Fin 4) = 0 := fun _ ↦ rfl
  rw [hm0, hm3] at hio
  simp_rw [mul_comm (MvPolynomial.X m4a43), Finset.pair_comm m4a43, hfin3, hfin0] at hio
  rw [show ((4 : ℕ) : ℤ) - (1 : ℕ) = 3 from rfl, show (3 : ℤ) - 2 = 1 from rfl,
    show ((4 : ℕ) : ℤ) - (2 : ℕ) = 2 from rfl, show (2 : ℤ) - 2 = 0 from rfl,
    show ((4 : ℕ) : ℤ) - (3 : ℕ) = 1 from rfl, show (1 : ℤ) - 2 = -1 from rfl] at hio
  rw [hc1, hc2, hc3] at hio
  rw [← sub_eq_zero] at hio ⊢
  rw [← hio]
  simp only [m4a21_def, m4a32_def, m4a43_def]
  ring

/-- Explicit permutation indistinguishability of $\mathcal{M}_3$ and $\mathcal{M}_4$ (`ex:indist`),
verifying that `pathLeakToCycleEquiv 4 (by omega)` maps `a₀₃ ↦ a₃₄` and fixes `a₂₁, a₃₂, a₄₃`. -/
theorem isPermIndistinguishableVia_modelM3_modelM4 :
    modelM3.IsPermIndistinguishableVia modelM4 (pathLeakToCycleEquiv 4 (by omega)) ∧
      pathLeakToCycleEquiv 4 (by omega) m3a03 = m4a34 ∧
      pathLeakToCycleEquiv 4 (by omega) m3a21 = m4a21 ∧
      pathLeakToCycleEquiv 4 (by omega) m3a32 = m4a32 ∧
      pathLeakToCycleEquiv 4 (by omega) m3a43 = m4a43 := by
  refine ⟨isPermIndistinguishableVia_pathLeakModel_last_pathCycleModel 4 (by omega),
    ?_, ?_, ?_, ?_⟩
  · rw [m3a03_def, m4a34_def]; exact pathLeakToCycleEquiv_leak 4 (by omega)
  · rw [m3a21_def, m4a21_def]; exact pathLeakToCycleEquiv_edge 4 (by omega) 0
  · rw [m3a32_def, m4a32_def]; exact pathLeakToCycleEquiv_edge 4 (by omega) 1
  · rw [m3a43_def, m4a43_def]; exact pathLeakToCycleEquiv_edge 4 (by omega) 2

/-- Non-vacuity witness: `modelM3` and `modelM4` have distinct graphs and leak sets yet are
permutation indistinguishable. -/
theorem modelM3_ne_modelM4_and_isPermIndistinguishable :
    modelM3.leaks ≠ modelM4.leaks ∧ modelM3.IsPermIndistinguishable modelM4 :=
  ⟨by simp, isPermIndistinguishable_pathLeakModel_last_pathCycleModel 4 (by omega)⟩

end RunningModels

end LinearCompartmentalModel

/-! ### Elementary Symmetric Polynomials (`ex:elemsymm`) -/

section ElemSymmExample

/-- Explicit formulas for $\sigma_0,\ldots,\sigma_4$ on `Fin 4` (`Example ex:elemsymm`). -/
theorem elemSymmOn_fin_four (R : Type*) [CommSemiring R] :
    elemSymmOn R 0 (Finset.univ : Finset (Fin 4)) = 1 ∧
      elemSymmOn R 1 (Finset.univ : Finset (Fin 4)) =
        MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3 ∧
      elemSymmOn R 2 (Finset.univ : Finset (Fin 4)) =
        MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 +
          MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 2 +
          MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 * MvPolynomial.X 3 ∧
      elemSymmOn R 3 (Finset.univ : Finset (Fin 4)) =
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
          MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3 +
          MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3 +
          MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 ∧
      elemSymmOn R 4 (Finset.univ : Finset (Fin 4)) =
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 := by
  obtain ⟨h1, h2, h3, h4⟩ := TauCeti.esymm_fin_four (R := R)
  refine ⟨elemSymmOn_zero R _, ?_, ?_, ?_, ?_⟩
  · simpa [elemSymmOn_univ, TauCeti.esymmInt_of_nonneg] using h1
  · simpa [elemSymmOn_univ, TauCeti.esymmInt_of_nonneg] using h2
  · simpa [elemSymmOn_univ, TauCeti.esymmInt_of_nonneg] using h3
  · simpa [elemSymmOn_univ, TauCeti.esymmInt_of_nonneg] using h4

end ElemSymmExample

/-! ### Associated Graphs and Incoming Forests (`fig:tilde`, `ex:iobygraph`, `ex:firstsigma`) -/

namespace LinearCompartmentalModel

section AssociatedAndFirstSigmaExamples

/-- On $\mathcal{M}_3$, $\widetilde{P}_4^* = \widetilde{P}_4$ (`Figure fig:tilde`). -/
theorem associatedGraphStar_modelM3 :
    modelM3.associatedGraphStar = modelM3.associatedGraph :=
  associatedGraphStar_pathLeakModel_eq 4 (by omega) ⟨2, by omega⟩ (by dsimp; omega)

/-- On $\mathcal{M}_4$, $\widetilde{H}^*$ retains only the forward path edges `0 → 1 → 2 → 3`
(`Figure fig:tilde`). -/
theorem associatedGraphStar_modelM4_adj (x y : Option (Fin 4)) :
    modelM4.associatedGraphStar.Adj x y ↔
      (x = some 0 ∧ y = some 1) ∨ (x = some 1 ∧ y = some 2) ∨ (x = some 2 ∧ y = some 3) := by
  rw [associatedGraphStar_pathCycleModel_adj]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v, rfl, rfl, huv⟩
    simp only [Digraph.orientedPath_adj] at huv
    fin_cases u <;> fin_cases v <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, 1, rfl, rfl, by simp [Digraph.orientedPath_adj]⟩
    · exact ⟨1, 2, rfl, rfl, by simp [Digraph.orientedPath_adj]⟩
    · exact ⟨2, 3, rfl, rfl, by simp [Digraph.orientedPath_adj]⟩

private lemma arcFinset_modelM3_associatedGraph :
    arcFinset modelM3.associatedGraph =
      {(some 0, some 1), (some 1, some 2), (some 2, some 3), (some 2, none)} := by
  ext ⟨x, y⟩
  rcases x with _ | u <;> rcases y with _ | v
  · simp
  · simp
  · simp only [mem_arcFinset, associatedGraph_adj_some_none, pathLeakModel_leaks,
      Finset.mem_singleton, Finset.mem_insert, Prod.mk.injEq, Option.some.injEq, and_false,
      and_true, false_or, reduceCtorEq]
    fin_cases u <;> decide
  · simp only [mem_arcFinset, associatedGraph_adj_some_some, pathLeakModel_graph,
      Digraph.orientedPath_adj, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Option.some.injEq, Option.some_ne_none, and_false, or_false]
    fin_cases u <;> fin_cases v <;> decide

private lemma mem_incomingForests_modelM3_iff {k : ℕ}
    {F : Finset (Option (Fin 4) × Option (Fin 4))} :
    F ∈ incomingForests modelM3.associatedGraph k ↔
      F ∈ (({(some 0, some 1), (some 1, some 2), (some 2, some 3),
        (some 2, none)} : Finset (Option (Fin 4) × Option (Fin 4))).powersetCard k).filter
        (fun F ↦ ¬ ((some 2, none) ∈ F ∧ (some 2, some 3) ∈ F)) := by
  rw [mem_incomingForests, ← arcFinset_modelM3_associatedGraph, Finset.mem_filter,
    Finset.mem_powersetCard]
  exact ⟨fun ⟨hsub, hF, hc⟩ ↦
    ⟨⟨hsub, hc⟩, (isIncomingForest_pathLeakModel_iff (by omega) (by dsimp; omega) hsub).mp hF⟩,
    fun ⟨⟨hsub, hc⟩, hnot⟩ ↦
      ⟨hsub, (isIncomingForest_pathLeakModel_iff (by omega) (by dsimp; omega) hsub).mpr hnot, hc⟩⟩

/-- Explicit 1-edge incoming forests $\mathcal{F}_1(\widetilde{P}_4)$ (`ex:iobygraph` L892). -/
theorem incomingForests_modelM3_one :
    incomingForests modelM3.associatedGraph 1 =
      {{(some 2, none)}, {(some 0, some 1)}, {(some 1, some 2)}, {(some 2, some 3)}} := by
  have hpow : (({(some 0, some 1), (some 1, some 2), (some 2, some 3),
      (some 2, none)} : Finset (Option (Fin 4) × Option (Fin 4))).powersetCard 1).filter
      (fun F ↦ ¬ ((some 2, none) ∈ F ∧ (some 2, some 3) ∈ F)) =
      {{(some 2, none)}, {(some 0, some 1)}, {(some 1, some 2)}, {(some 2, some 3)}} := by decide
  ext F; rw [mem_incomingForests_modelM3_iff, hpow]

/-- Explicit 2-edge incoming forests $\mathcal{F}_2(\widetilde{P}_4)$ (`ex:iobygraph` L894). -/
theorem incomingForests_modelM3_two :
    incomingForests modelM3.associatedGraph 2 =
      {{(some 0, some 1), (some 1, some 2)}, {(some 0, some 1), (some 2, some 3)},
       {(some 0, some 1), (some 2, none)}, {(some 1, some 2), (some 2, some 3)},
       {(some 1, some 2), (some 2, none)}} := by
  have hpow : (({(some 0, some 1), (some 1, some 2), (some 2, some 3),
      (some 2, none)} : Finset (Option (Fin 4) × Option (Fin 4))).powersetCard 2).filter
      (fun F ↦ ¬ ((some 2, none) ∈ F ∧ (some 2, some 3) ∈ F)) =
      {{(some 0, some 1), (some 1, some 2)}, {(some 0, some 1), (some 2, some 3)},
       {(some 0, some 1), (some 2, none)}, {(some 1, some 2), (some 2, some 3)},
       {(some 1, some 2), (some 2, none)}} := by decide
  ext F; rw [mem_incomingForests_modelM3_iff, hpow]

/-- Explicit 3-edge incoming forests $\mathcal{F}_3(\widetilde{P}_4)$ (`ex:iobygraph` L896). -/
theorem incomingForests_modelM3_three :
    incomingForests modelM3.associatedGraph 3 =
      {{(some 0, some 1), (some 1, some 2), (some 2, some 3)},
       {(some 0, some 1), (some 1, some 2), (some 2, none)}} := by
  have hpow : (({(some 0, some 1), (some 1, some 2), (some 2, some 3),
      (some 2, none)} : Finset (Option (Fin 4) × Option (Fin 4))).powersetCard 3).filter
      (fun F ↦ ¬ ((some 2, none) ∈ F ∧ (some 2, some 3) ∈ F)) =
      {{(some 0, some 1), (some 1, some 2), (some 2, some 3)},
       {(some 0, some 1), (some 1, some 2), (some 2, none)}} := by decide
  ext F; rw [mem_incomingForests_modelM3_iff, hpow]

/-- No 4-edge incoming forests exist on $\widetilde{P}_4$ (`ex:iobygraph` L897). -/
theorem incomingForests_modelM3_four :
    incomingForests modelM3.associatedGraph 4 = ∅ :=
  incomingForests_card_pathLeakModel_eq_empty 4 (by omega) ⟨2, by omega⟩ (by dsimp; omega)

/-- Explicit path-containing incoming forests $\mathcal{F}_k^{1,4}(\widetilde{P}_4^*)$ for
$k = 1, 2, 3$ (`ex:iobygraph` L902-906). -/
theorem incomingForestsPath_modelM3_star :
    incomingForestsPath modelM3.associatedGraphStar 1 (some 0) (some 3) = ∅ ∧
      incomingForestsPath modelM3.associatedGraphStar 2 (some 0) (some 3) = ∅ ∧
      incomingForestsPath modelM3.associatedGraphStar 3 (some 0) (some 3) =
        {{(some 0, some 1), (some 1, some 2), (some 2, some 3)}} := by
  refine ⟨incomingForestsPath_pathLeakModel_eq_empty_of_lt 4 (by omega) ⟨2, by omega⟩
      (by dsimp; omega) (by decide),
    incomingForestsPath_pathLeakModel_eq_empty_of_lt 4 (by omega) ⟨2, by omega⟩
      (by dsimp; omega) (by decide), ?_⟩
  ext F
  rw [associatedGraphStar_modelM3, mem_incomingForestsPath, incomingForests_modelM3_three]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hF | hF, hr⟩
    · exact hF
    · subst hF
      exfalso
      let inv : Option (Fin 4) → Prop := fun z ↦ z ≠ some 3
      have hinv : ∀ {a b : Option (Fin 4)}, Relation.ReflTransGen (fun u v ↦ ∃ e ∈
          ({(some 0, some 1), (some 1, some 2), (some 2, none)} :
            Finset (Option (Fin 4) × Option (Fin 4))),
          (pairMultigraph (Option (Fin 4))).src e = u ∧
          (pairMultigraph (Option (Fin 4))).tgt e = v) a b → inv a → inv b := by
        intro a b hrt
        induction hrt with
        | refl => exact id
        | @tail x y _ hxy ih =>
          intro _; obtain ⟨e, he, _, ht⟩ := hxy
          simp only [pairMultigraph_tgt] at ht
          rcases Finset.mem_insert.mp he with rfl | he
          · simp only at ht; rw [← ht]; decide
          · rcases Finset.mem_insert.mp he with rfl | he
            · simp only at ht; rw [← ht]; decide
            · rw [Finset.mem_singleton] at he; subst he
              simp only at ht; rw [← ht]; decide
      exact hinv ((DirectedMultigraph.reachesIn_def _ _ _ _).mp hr) (by decide) rfl
  · rintro rfl
    refine ⟨.inl rfl, ?_⟩
    let G := pairMultigraph (Option (Fin 4))
    let S : Finset (Option (Fin 4) × Option (Fin 4)) :=
      {(some 0, some 1), (some 1, some 2), (some 2, some 3)}
    have step : ∀ x y : Option (Fin 4), (x, y) ∈ S → G.ReachesIn S x y := fun x y h ↦ by
      simpa [G, pairMultigraph_src, pairMultigraph_tgt] using
        DirectedMultigraph.ReachesIn.single (G := G) h
    exact ((step _ (some 1) (by simp [S])).trans (step _ (some 2) (by simp [S]))).trans
      (step _ (some 3) (by simp [S]))

private lemma associatedEdgeWeight_modelM3_eval (R : Type*) [CommRing R] :
    modelM3.associatedEdgeWeight R (some 0, some 1) = MvPolynomial.X m3a21 ∧
      modelM3.associatedEdgeWeight R (some 1, some 2) = MvPolynomial.X m3a32 ∧
      modelM3.associatedEdgeWeight R (some 2, some 3) = MvPolynomial.X m3a43 ∧
      modelM3.associatedEdgeWeight R (some 2, none) = MvPolynomial.X m3a03 := by
  have hp : ∀ u v, u.val + 1 = v.val → modelM3.graph.Adj u v := fun _ _ h ↦ by
    simpa [Digraph.orientedPath_adj] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [associatedEdgeWeight_some_some_of_adj _ R (hp 0 1 rfl)]
    exact congrArg _ (Subtype.ext m3a21_coe.symm)
  · rw [associatedEdgeWeight_some_some_of_adj _ R (hp 1 2 rfl)]
    exact congrArg _ (Subtype.ext m3a32_coe.symm)
  · rw [associatedEdgeWeight_some_some_of_adj _ R (hp 2 3 rfl)]
    exact congrArg _ (Subtype.ext m3a43_coe.symm)
  · rw [associatedEdgeWeight_some_none_of_mem _ R (by simp)]
    exact congrArg _ (Subtype.ext m3a03_coe.symm)

/-- Explicit polynomial coefficients $c_0, c_1, c_2, c_3$ of $\mathcal{M}_3$
(`Example ex:firstsigma`, `indist-ug.tex:1110-1126`). -/
theorem ioCoeffC_modelM3_eq (R : Type*) [CommRing R] :
    modelM3.ioCoeffC R 0 = 0 ∧
      modelM3.ioCoeffC R 1 =
        MvPolynomial.X m3a21 * MvPolynomial.X m3a32 * MvPolynomial.X m3a43 +
          MvPolynomial.X m3a21 * MvPolynomial.X m3a32 * MvPolynomial.X m3a03 ∧
      modelM3.ioCoeffC R 2 =
        MvPolynomial.X m3a21 * MvPolynomial.X m3a32 +
          MvPolynomial.X m3a21 * MvPolynomial.X m3a03 +
          MvPolynomial.X m3a21 * MvPolynomial.X m3a43 +
          MvPolynomial.X m3a32 * MvPolynomial.X m3a03 +
          MvPolynomial.X m3a32 * MvPolynomial.X m3a43 ∧
      modelM3.ioCoeffC R 3 =
        MvPolynomial.X m3a21 + MvPolynomial.X m3a32 + MvPolynomial.X m3a43 +
          MvPolynomial.X m3a03 := by
  obtain ⟨w01, w12, w23, w20⟩ := associatedEdgeWeight_modelM3_eval R
  refine ⟨ioCoeffC_pathLeakModel_zero 4 (by omega) ⟨2, by omega⟩ (by dsimp; omega) R, ?_, ?_, ?_⟩
  · rw [ioCoeffC_eq_sum_incomingForests _ R (by rw [Fintype.card_fin]; omega), Fintype.card_fin,
      show 4 - 1 = 3 from rfl, incomingForests_modelM3_three,
      Finset.sum_insert (by decide), Finset.sum_singleton, productivity_def, productivity_def,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      w01, w12, w23, w20]; ring
  · rw [ioCoeffC_eq_sum_incomingForests _ R (by rw [Fintype.card_fin]; omega), Fintype.card_fin,
      show 4 - 2 = 2 from rfl, incomingForests_modelM3_two,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp_rw [productivity_def]
    rw [Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide),
      Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide),
      Finset.prod_singleton, w01, w12, w23, w20]; ring
  · rw [ioCoeffC_eq_sum_incomingForests _ R (by rw [Fintype.card_fin]; omega), Fintype.card_fin,
      show 4 - 3 = 1 from rfl, incomingForests_modelM3_one]
    simp [productivity_singleton, w01, w12, w23, w20]; ring

/-- Explicit right-hand polynomial coefficient $d_0 = a_{21} a_{32} a_{43}$ of $\mathcal{M}_3$
(`Example ex:firstsigma`, `indist-ug.tex:1126`). -/
theorem ioCoeffDAt_modelM3_eq (R : Type*) [CommRing R] :
    modelM3.ioCoeffDAt R 0 3 0 =
      MvPolynomial.X m3a21 * MvPolynomial.X m3a32 * MvPolynomial.X m3a43 := by
  change (pathLeakModel 4 (by omega) ⟨2, by omega⟩).ioCoeffDAt R ⟨0, by omega⟩ ⟨4 - 1, by omega⟩
    0 = _
  rw [ioCoeffDAt_pathLeakModel_zero 4 (by omega) ⟨2, by omega⟩ (by dsimp; omega) R,
    Fin.prod_univ_three, m3a21_def, m3a32_def, m3a43_def, mul_assoc]

/-- Explicit coefficient map $\mathbf{c}$ of $\mathcal{M}_3$ (`indist-ug.tex:553-570`). -/
theorem coeffMapAt_modelM3 (a : modelM3.Param → ℝ) :
    modelM3.coeffMapAt ℝ 0 3 a =
      (fun k : Fin 4 ↦ match k with
        | 0 => 0
        | 1 => a m3a21 * a m3a32 * a m3a43 + a m3a21 * a m3a32 * a m3a03
        | 2 => a m3a21 * a m3a32 + a m3a21 * a m3a03 + a m3a21 * a m3a43 +
            a m3a32 * a m3a03 + a m3a32 * a m3a43
        | 3 => a m3a21 + a m3a32 + a m3a03 + a m3a43,
       fun k : Fin 4 ↦ if k = 0 then a m3a21 * a m3a32 * a m3a43 else 0) := by
  obtain ⟨hc0, hc1, hc2, hc3⟩ := ioCoeffC_modelM3_eq ℝ
  have hd0 := ioCoeffDAt_modelM3_eq ℝ
  rw [coeffMapAt_def]
  refine Prod.ext (funext fun k : Fin 4 ↦ ?_) (funext fun k : Fin 4 ↦ ?_)
  · have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl | rfl
    · simp [hc0]
    · simp [hc1]
    · simp [hc2]
    · simp [hc3]; ring
  · have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl | rfl
    · simp [hd0]
    all_goals
      dsimp only
      rw [show (0 : Fin 4) = ⟨0, by omega⟩ from rfl,
        show (3 : Fin 4) = ⟨4 - 1, by omega⟩ from rfl,
        ioCoeffDAt_pathLeakModel 4 (by omega) ⟨2, by omega⟩ (by dsimp; omega) ℝ _]
      simp

end AssociatedAndFirstSigmaExamples

end LinearCompartmentalModel

end Papers.arxiv_2412_01135
