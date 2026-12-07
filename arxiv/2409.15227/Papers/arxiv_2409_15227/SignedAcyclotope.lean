module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleon Bach, Matthias Beck, Sophie Rehberg,
   "Acyclotopes and Tocyclotopes", arXiv:2409.15227, https://arxiv.org/abs/2409.15227. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePolytope.Unimodular
public import PaperLib.Combinatorics.LatticePolytope.ZonotopeEhrhart
public import PaperLib.Combinatorics.SignedGraph.BiasMatroidRank
public import Papers.arxiv_2409_15227.CographicTocyclotope
public import Papers.arxiv_2409_15227.SignedAcyclotopeRoots

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Signed Acyclotopes and Zaslavsky's Signed Graphic Matroid Dictionary

Formalization of Section 4 (*Acyclotopes for signed graphs*) of Eleon Bach, Matthias Beck, and
Sophie Rehberg, *Acyclotopes and Tocyclotopes* (`arXiv:2409.15227v2`, lines 636–870) under
standard Lean axioms:

- **Subgraph incidence matrices, empty component counts, switching, and full-rank criterion**:
  `incidenceMatrix_restrictEdges`, `isSignedPseudoForest_restrictEdges_empty`,
  `treeCompCount_restrictEdges_empty`, `pseudoTreeCompCount_restrictEdges_empty`,
  `loopTreeCompCount_restrictEdges_empty`, `halfedgeTreeCompCount_restrictEdges_empty`,
  `signedGraph_switchVertices_summary`, and `signedGraph_fullRank_iff_not_isBalanced`.
- **Signed graphic matroid dictionary**:
  `signedIndependence_prop` (parts (1)–(4)), `isSignedCircuit_isolated_vertices`,
  `signedMatroid_spanning_iff`, `signedMatroid_coloop_iff`, and
  `signedMatroid_coloop_iff_balancedCompCount`.
- **Signed acyclotope, biorientation invariance, Lemma `\label{lem:relvolpi}`, and Theorem
  `\label{thm:signedehrhart}`**: `signedAcyclotope`, `signedAcyclotope_def`,
  `mem_signedAcyclotope_iff`, `ehrCount_signedAcyclotope_eq_of_orient`,
  `ehrCount_signedAcyclotope_switchVertices`, `pseudoForestSubsets`,
  `signedPseudoForest_relVol_and_card`, `signedAcyclotopeEhrPoly`,
  `ehrCount_signedAcyclotope`, `eval_signedAcyclotopeEhrPoly`, and
  `signedAcyclotopeEhrPoly_eq_zonotopeEhrPoly`.
- **Concrete non-vacuous witness**: `acycWitnessGraph` and `signedAcyclotope_witness`.

## Formalization Notes

None.
-/

public section

open Matrix Set Function Finset
open scoped Graph Matrix Pointwise Polynomial BigOperators

namespace Papers.arxiv_2409_15227

open SignedGraph

/-! ### 1. Subgraph Incidence Matrices, Empty Counts, Switching, and Full-Rank Criterion -/

section SubgraphsAndSwitching

/-- The incidence matrix of the edge subgraph `Γ.restrictEdges R` equals the column submatrix of
`Γ.incidenceMatrix τ` indexed by `R` (`arXiv:2409.15227v2`, line 703). -/
theorem incidenceMatrix_restrictEdges {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) (τ : E → Bool) (R : Set E) :
    (Γ.restrictEdges R).incidenceMatrix (fun e ↦ τ e.1) =
      (Γ.incidenceMatrix τ).submatrix id Subtype.val := by
  ext v ⟨e, he⟩
  cases h : Γ.edge e
  · rw [SignedBidirectedGraph.incidenceMatrix_apply,
      SignedBidirectedGraph.incidenceCol_posLink _ _ (Γ.restrictEdges_edge R ⟨e, he⟩ ▸ h),
      Matrix.submatrix_apply, id_eq, SignedBidirectedGraph.incidenceMatrix_apply,
      SignedBidirectedGraph.incidenceCol_posLink _ _ h]
  · rw [SignedBidirectedGraph.incidenceMatrix_apply,
      SignedBidirectedGraph.incidenceCol_negLink _ _ (Γ.restrictEdges_edge R ⟨e, he⟩ ▸ h),
      Matrix.submatrix_apply, id_eq, SignedBidirectedGraph.incidenceMatrix_apply,
      SignedBidirectedGraph.incidenceCol_negLink _ _ h]
  · rw [SignedBidirectedGraph.incidenceMatrix_apply,
      SignedBidirectedGraph.incidenceCol_negLoop _ _ (Γ.restrictEdges_edge R ⟨e, he⟩ ▸ h),
      Matrix.submatrix_apply, id_eq, SignedBidirectedGraph.incidenceMatrix_apply,
      SignedBidirectedGraph.incidenceCol_negLoop _ _ h]
  · rw [SignedBidirectedGraph.incidenceMatrix_apply,
      SignedBidirectedGraph.incidenceCol_halfedge _ _ (Γ.restrictEdges_edge R ⟨e, he⟩ ▸ h),
      Matrix.submatrix_apply, id_eq, SignedBidirectedGraph.incidenceMatrix_apply,
      SignedBidirectedGraph.incidenceCol_halfedge _ _ h]

private lemma empty_induceComponent_isSignedTree {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (K : (Γ.restrictEdges (∅ : Set E)).toLinkGraph.ConnectedComponent) :
    ((Γ.restrictEdges (∅ : Set E)).induceComponent K).IsSignedTree := by
  let Γ₀ := Γ.restrictEdges (∅ : Set E)
  have hE_empty : IsEmpty (Γ₀.compEdges K) := ⟨fun e ↦ Set.notMem_empty e.1.1 e.1.2⟩
  refine ⟨Γ₀.induceComponent_toLinkGraph_connected K, ?_, ?_, ?_⟩
  · refine Graph.isForest_def.mpr fun u p hp ↦ ?_
    cases p with
    | nil =>
      rw [Graph.Walk.isCycle_def] at hp
      exact hp.1 rfl
    | cons e _ _ => exact False.elim (hE_empty.false e)
  · exact fun ⟨e, _⟩ ↦ False.elim (hE_empty.false e)
  · exact fun ⟨e, _⟩ ↦ False.elim (hE_empty.false e)

/-- The empty edge subset always induces a signed pseudo-forest (`arXiv:2409.15227v2`, line 788).
-/
theorem isSignedPseudoForest_restrictEdges_empty {V E : Type*} (Γ : SignedBidirectedGraph V E) :
    (Γ.restrictEdges (∅ : Set E)).IsSignedPseudoForest :=
  fun K ↦ Or.inl (empty_induceComponent_isSignedTree Γ K)

/-- On an empty edge subset, every vertex is an isolated signed-tree component, so
`tc(∅) = |V|` (`arXiv:2409.15227v2`, lines 788 and 846). -/
theorem treeCompCount_restrictEdges_empty {V E : Type*} [Fintype V]
    (Γ : SignedBidirectedGraph V E) :
    (Γ.restrictEdges (∅ : Set E)).treeCompCount = Fintype.card V := by
  classical
  have hcard := Γ.card_eq_sub_treeCompCount ∅ (by
    rw [Finset.coe_empty]; exact isSignedPseudoForest_restrictEdges_empty Γ)
  simp only [Finset.card_empty] at hcard
  rw [Finset.coe_empty] at hcard
  let Γ₀ := Γ.restrictEdges (∅ : Set E)
  let vOf : Γ₀.toLinkGraph.ConnectedComponent → V := fun K ↦ Classical.choose K.property.nonempty
  have hinj : Function.Injective vOf := fun K₁ K₂ h ↦ by
    have hv1 : vOf K₁ ∈ V(K₁.1) := Classical.choose_spec K₁.property.nonempty
    have hv2 : vOf K₂ ∈ V(K₂.1) := Classical.choose_spec K₂.property.nonempty
    rw [h] at hv1
    exact Graph.ConnectedComponent.eq_of_mem_of_mem hv1 hv2
  let _ : Fintype Γ₀.toLinkGraph.ConnectedComponent := Fintype.ofInjective _ hinj
  have hle : Γ₀.treeCompCount ≤ Fintype.card V := by
    calc Γ₀.treeCompCount
        ≤ (Set.univ : Set Γ₀.toLinkGraph.ConnectedComponent).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      _ = Fintype.card Γ₀.toLinkGraph.ConnectedComponent := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      _ ≤ Fintype.card V := Fintype.card_le_of_injective vOf hinj
  change 0 = Fintype.card V - Γ₀.treeCompCount at hcard
  change Γ₀.treeCompCount = Fintype.card V
  omega

/-- On an empty edge subset, `pc(∅) = 0`. -/
theorem pseudoTreeCompCount_restrictEdges_empty {V E : Type*}
    (Γ : SignedBidirectedGraph V E) :
    (Γ.restrictEdges (∅ : Set E)).pseudoTreeCompCount = 0 := by
  have hs : {K : (Γ.restrictEdges (∅ : Set E)).toLinkGraph.ConnectedComponent |
      ((Γ.restrictEdges (∅ : Set E)).induceComponent K).IsSignedPseudoTree} = ∅ := by
    ext K
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hP
    obtain ⟨C, hC, _⟩ := hP.2.2.2.1
    obtain ⟨e, _⟩ := hC.nonempty
    exact Set.notMem_empty e.1.1 e.1.2
  change Set.ncard _ = 0
  rw [hs, Set.ncard_empty]

/-- On an empty edge subset, `lc(∅) = 0`. -/
theorem loopTreeCompCount_restrictEdges_empty {V E : Type*}
    (Γ : SignedBidirectedGraph V E) :
    (Γ.restrictEdges (∅ : Set E)).loopTreeCompCount = 0 := by
  have hs : {K : (Γ.restrictEdges (∅ : Set E)).toLinkGraph.ConnectedComponent |
      ((Γ.restrictEdges (∅ : Set E)).induceComponent K).IsLoopTree} = ∅ := by
    ext K
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hL
    obtain ⟨e, _, _⟩ := hL.2.2.2
    exact Set.notMem_empty e.1.1 e.1.2
  change Set.ncard _ = 0
  rw [hs, Set.ncard_empty]

/-- On an empty edge subset, `hc(∅) = 0`. -/
theorem halfedgeTreeCompCount_restrictEdges_empty {V E : Type*}
    (Γ : SignedBidirectedGraph V E) :
    (Γ.restrictEdges (∅ : Set E)).halfedgeTreeCompCount = 0 := by
  have hs : {K : (Γ.restrictEdges (∅ : Set E)).toLinkGraph.ConnectedComponent |
      ((Γ.restrictEdges (∅ : Set E)).induceComponent K).IsHalfedgeTree} = ∅ := by
    ext K
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hH
    obtain ⟨e, _, _⟩ := hH.2.2.1
    exact Set.notMem_empty e.1.1 e.1.2
  change Set.ncard _ = 0
  rw [hs, Set.ncard_empty]

/-- Switching vertices `S : Set V` multiplies the incidence matrix on the left by the signed
diagonal involution `diagSignUnit S`, preserves balance, and preserves the bias matroid
(`arXiv:2409.15227v2`, lines 793–803). -/
theorem signedGraph_switchVertices_summary {V E : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (S : Set V) (τ : E → Bool) :
    (Γ.switchVertices S).incidenceMatrix τ =
        (SignedBidirectedGraph.diagSignUnit S : Matrix V V ℤ) *
          Γ.incidenceMatrix (Γ.switchOrient S τ) ∧
      ((Γ.switchVertices S).IsBalanced ↔ Γ.IsBalanced) ∧
      (Γ.switchVertices S).biasMatroid τ = Γ.biasMatroid τ :=
  ⟨Γ.incidenceMatrix_switchVertices S τ, Γ.isBalanced_switchVertices S,
    Γ.biasMatroid_switchVertices S τ⟩

/-- **Full-Rank Criterion** (`arXiv:2409.15227v2`, line 795): the incidence matrix of a connected
loopless-links signed graph has full row rank `|V|` if and only if the graph is not balanced. -/
theorem signedGraph_fullRank_iff_not_isBalanced {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) (hconn : Γ.toLinkGraph.Connected) :
    ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V ↔ ¬ Γ.IsBalanced :=
  Γ.rank_incidenceMatrix_eq_card_iff τ hconn

end SubgraphsAndSwitching

/-! ### 2. Signed Graphic Matroid Dictionary (Proposition `\label{thm:signedindependence}`) -/

section SignedGraphicMatroidProp

/-- Vertices lying outside `Γ.figureVertexSet C` are completely isolated in `Γ.restrictEdges C`
(`arXiv:2409.15227v2`, line 809). -/
theorem not_isIncident_restrictEdges_of_notMem_figureVertexSet {V E : Type*}
    (Γ : SignedBidirectedGraph V E) (C : Set E) {v : V} (hv : v ∉ Γ.figureVertexSet C)
    (e : C) : ¬ ((Γ.restrictEdges C).edge e).IsIncident v := fun hinc ↦
  hv ⟨e.1, e.2, hinc⟩

/-- Characterization of signed circuits in `Γ.signedMatroid`: `C` is a circuit in `M(Γ)` if and
only if `Γ.restrictEdges C` is a balanced circle or handcuff (with all vertices outside
`Γ.figureVertexSet C` isolated). -/
theorem signedMatroid_isCircuit_iff_balancedCircle_or_handcuff {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (C : Set E) :
    Γ.signedMatroid.IsCircuit C ↔
      (Γ.IsBalancedCircle C ∨ Γ.IsHandcuff C) ∧
        ∀ v ∉ Γ.figureVertexSet C, ∀ e : C, ¬ ((Γ.restrictEdges C).edge e).IsIncident v := by
  rw [Γ.signedMatroid_isCircuit_iff, Γ.isSignedCircuit_iff_isBalancedCircle_or_isHandcuff]
  exact ⟨fun h ↦ ⟨h, fun v hv e ↦ not_isIncident_restrictEdges_of_notMem_figureVertexSet Γ C hv e⟩,
    And.left⟩

/-- **Signed Graphic Matroid Dictionary** (Proposition `\label{thm:signedindependence}`,
Zaslavsky; `arXiv:2409.15227v2`, lines 804–812):
1. `F` is independent in `M(Γ)` iff `Γ.restrictEdges F` is a signed pseudo-forest;
2. `T` is a basis in `M(Γ)` iff `Γ.restrictEdges T` is an inclusion-maximal signed pseudo-forest;
3. `C` is a circuit in `M(Γ)` iff `C` is a signed circuit (balanced circle or handcuff, with
   all non-incident vertices isolated);
4. `D` is dependent in `M(Γ)` iff `D` contains a signed circuit. -/
theorem signedIndependence_prop {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] :
    (∀ F : Set E, Γ.signedMatroid.Indep F ↔ (Γ.restrictEdges F).IsSignedPseudoForest) ∧
    (∀ T : Set E, Γ.signedMatroid.IsBase T ↔
      Maximal (fun F : Set E ↦ (Γ.restrictEdges F).IsSignedPseudoForest) T) ∧
    (∀ C : Set E, Γ.signedMatroid.IsCircuit C ↔
      (Γ.IsBalancedCircle C ∨ Γ.IsHandcuff C) ∧
        ∀ v ∉ Γ.figureVertexSet C, ∀ e : C, ¬ ((Γ.restrictEdges C).edge e).IsIncident v) ∧
    (∀ D : Set E, Γ.signedMatroid.Dep D ↔ ∃ C ⊆ D, Γ.IsSignedCircuit C) :=
  ⟨Γ.signedMatroid_indep_iff, Γ.signedMatroid_isBase_iff,
    signedMatroid_isCircuit_iff_balancedCircle_or_handcuff Γ,
    Γ.signedMatroid_dep_iff_exists_isSignedCircuit⟩

/-- Spanning-set and coloop characterizations for `Γ.signedMatroid` (`arXiv:2409.15227v2`, lines
815–820). -/
theorem signedMatroid_spanning_and_coloop {V E : Type*} [Finite V] [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] :
    (∀ S : Set E, Γ.signedMatroid.Spanning S ↔ Γ.IsSignedSpanning S) ∧
    (∀ e : E, Γ.signedMatroid.IsColoop e ↔
      (Γ.restrictEdges ({e}ᶜ : Set E)).balancedCompCount = Γ.balancedCompCount + 1) :=
  ⟨Γ.signedMatroid_spanning_iff_isSignedSpanning, Γ.signedMatroid_coloop_iff_balancedCompCount⟩

end SignedGraphicMatroidProp

/-! ### 3. Signed Acyclotope, Lemma `\label{lem:relvolpi}`, and Theorem `\label{thm:signedehrhart}`
-/

section SignedAcyclotopeEhrhart

/-- The **signed acyclotope** $\mathcal{Z}(\mathbf{A}_\Sigma) \subseteq \mathbb{R}^V$
generated by the columns of `Γ.incidenceMatrix τ` (`arXiv:2409.15227v2`, lines 400–401 and
824–830). -/
def signedAcyclotope {V E : Type*} [DecidableEq V] [Fintype E]
    (Γ : SignedBidirectedGraph V E) (τ : E → Bool) : Set (V → ℝ) :=
  Matrix.zonotope ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ))

/-- Definitional characterization of `signedAcyclotope`. -/
theorem signedAcyclotope_def {V E : Type*} [DecidableEq V] [Fintype E]
    (Γ : SignedBidirectedGraph V E) (τ : E → Bool) :
    signedAcyclotope Γ τ = Matrix.zonotope ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)) := by
  unfold signedAcyclotope; rfl

/-- Membership criterion for `signedAcyclotope`. -/
@[simp] theorem mem_signedAcyclotope_iff {V E : Type*} [DecidableEq V] [Fintype E]
    {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {x : V → ℝ} :
    x ∈ signedAcyclotope Γ τ ↔
      ∃ c : E → ℝ, (∀ e, 0 ≤ c e ∧ c e ≤ 1) ∧
        ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)) *ᵥ c = x := by
  rw [signedAcyclotope_def]
  exact Matrix.mem_zonotope_iff

private lemma incidenceCol_orient_diff {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) (τ τ' : E → Bool) (e : E) (v : V) :
    Γ.incidenceCol τ' e v = (if τ' e = τ e then (1 : ℤ) else -1) * Γ.incidenceCol τ e v := by
  cases hge : Γ.edge e <;>
    first
    | rw [Γ.incidenceCol_posLink τ' hge v, Γ.incidenceCol_posLink τ hge v]
    | rw [Γ.incidenceCol_negLink τ' hge v, Γ.incidenceCol_negLink τ hge v]
    | rw [Γ.incidenceCol_negLoop τ' hge v, Γ.incidenceCol_negLoop τ hge v]
    | rw [Γ.incidenceCol_halfedge τ' hge v, Γ.incidenceCol_halfedge τ hge v]
  all_goals
    cases h1 : τ e <;> cases h2 : τ' e <;> split_ifs <;>
      simp_all [SignedBidirectedGraph.orientSign_true,
        SignedBidirectedGraph.orientSign_false]

/-- Changing biorientation from `τ` to `τ'` sends `signedAcyclotope Γ τ` to `signedAcyclotope Γ τ'`
via the unimodular integer translation `matrixAffineEquiv 1 (Γ.incidenceMatrix τ *ᵥ δ)`. -/
theorem signedAcyclotope_image_affineEquiv_orient {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (Γ : SignedBidirectedGraph V E) (τ τ' : E → Bool) :
    let δ : E → ℤ := fun e ↦ if τ' e = τ e then 0 else -1
    (LatticePolytope.matrixAffineEquiv (1 : Matrix.GeneralLinearGroup V ℤ)
      (Γ.incidenceMatrix τ *ᵥ δ)) '' signedAcyclotope Γ τ = signedAcyclotope Γ τ' := by
  intro δ
  have hf_eq (x : V → ℝ) :
      LatticePolytope.matrixAffineEquiv (1 : Matrix.GeneralLinearGroup V ℤ)
          (Γ.incidenceMatrix τ *ᵥ δ) x =
        x + LatticePolytope.intCast (Γ.incidenceMatrix τ *ᵥ δ) := by
    ext v
    simp [LatticePolytope.matrixAffineEquiv_apply, Matrix.mulVec, dotProduct]
  ext y
  rw [Set.mem_image]
  simp only [mem_signedAcyclotope_iff]
  constructor
  · rintro ⟨x, ⟨c, hc, rfl⟩, hy⟩
    rw [hf_eq] at hy
    subst hy
    refine ⟨fun e ↦ if τ' e = τ e then c e else 1 - c e, fun e ↦ ?_, ?_⟩
    · by_cases hτ : τ' e = τ e
      · simp [hτ, hc e]
      · simp [hτ]; constructor <;> linarith [(hc e).1, (hc e).2]
    · ext v
      rw [Pi.add_apply, LatticePolytope.intCast_apply, Matrix.mulVec, dotProduct,
        Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Int.cast_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Matrix.map_apply, Matrix.map_apply, Int.cast_mul,
        SignedBidirectedGraph.incidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply,
        incidenceCol_orient_diff Γ τ τ' e v]
      dsimp only [δ]
      by_cases hτ : τ' e = τ e <;> simp [hτ]; ring
  · rintro ⟨c', hc', rfl⟩
    refine ⟨((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)) *ᵥ
        (fun e ↦ if τ' e = τ e then c' e else 1 - c' e),
      ⟨fun e ↦ if τ' e = τ e then c' e else 1 - c' e, fun e ↦ ?_, rfl⟩, ?_⟩
    · by_cases hτ : τ' e = τ e
      · simp [hτ, hc' e]
      · simp [hτ]; constructor <;> linarith [(hc' e).1, (hc' e).2]
    · rw [hf_eq]
      ext v
      rw [Pi.add_apply, LatticePolytope.intCast_apply, Matrix.mulVec, dotProduct,
        Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Int.cast_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Matrix.map_apply, Matrix.map_apply, Int.cast_mul,
        SignedBidirectedGraph.incidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply,
        incidenceCol_orient_diff Γ τ τ' e v]
      dsimp only [δ]
      by_cases hτ : τ' e = τ e <;> simp [hτ]; ring

/-- Biorientation independence of `ehrCount (signedAcyclotope Γ τ) t` (`arXiv:2409.15227v2`,
lines 391–393 and 826–830). -/
theorem ehrCount_signedAcyclotope_eq_of_orient {V E : Type*} [Finite V] [DecidableEq V] [Fintype E]
    (Γ : SignedBidirectedGraph V E) (τ τ' : E → Bool) (t : ℕ) :
    LatticePolytope.ehrCount (signedAcyclotope Γ τ') t =
      LatticePolytope.ehrCount (signedAcyclotope Γ τ) t := by
  let _ := Fintype.ofFinite V
  rw [← signedAcyclotope_image_affineEquiv_orient Γ τ τ']
  let δ : E → ℤ := fun e ↦ if τ' e = τ e then 0 else -1
  exact LatticePolytope.ehrCount_image_affineEquiv
    (LatticePolytope.isUnimodularAffineEquiv_matrixAffineEquiv
      (1 : Matrix.GeneralLinearGroup V ℤ) (Γ.incidenceMatrix τ *ᵥ δ))
    (signedAcyclotope Γ τ) t

/-- Vertex-switching invariance of `ehrCount (signedAcyclotope Γ τ) t`: switching across `S`
corresponds to unimodular left multiplication by `diagSignUnit S` and reorientation. -/
theorem ehrCount_signedAcyclotope_switchVertices {V E : Type*} [Finite V] [DecidableEq V]
    [Fintype E] (Γ : SignedBidirectedGraph V E) (S : Set V) (τ : E → Bool) (t : ℕ) :
    LatticePolytope.ehrCount (signedAcyclotope (Γ.switchVertices S) τ) t =
      LatticePolytope.ehrCount (signedAcyclotope Γ τ) t := by
  let _ := Fintype.ofFinite V
  let U := SignedBidirectedGraph.diagSignUnit S
  let τ' := Γ.switchOrient S τ
  have hmul : ((U : Matrix V V ℤ) * Γ.incidenceMatrix τ').map (Int.cast : ℤ → ℝ) =
      (U : Matrix V V ℤ).map (Int.cast : ℤ → ℝ) *
        (Γ.incidenceMatrix τ').map (Int.cast : ℤ → ℝ) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have himg : (LatticePolytope.matrixAffineEquiv U 0) '' signedAcyclotope Γ τ' =
      Matrix.zonotope (((U : Matrix V V ℤ) * Γ.incidenceMatrix τ').map (Int.cast : ℤ → ℝ)) := by
    rw [hmul, signedAcyclotope_def, ← Matrix.image_mulVecLin_zonotope
      ((U : Matrix V V ℤ).map (Int.cast : ℤ → ℝ)) ((Γ.incidenceMatrix τ').map (Int.cast : ℤ → ℝ))]
    congr 1
    ext x
    simp [LatticePolytope.matrixAffineEquiv_apply, LatticePolytope.intCast_zero]
  rw [signedAcyclotope_def, Γ.incidenceMatrix_switchVertices S τ,
    ← SignedBidirectedGraph.coe_diagSignUnit S]
  change LatticePolytope.ehrCount
      (Matrix.zonotope (((U : Matrix V V ℤ) * Γ.incidenceMatrix τ').map (Int.cast : ℤ → ℝ))) t = _
  rw [← himg, LatticePolytope.ehrCount_image_affineEquiv
    (LatticePolytope.isUnimodularAffineEquiv_matrixAffineEquiv U 0)]
  exact ehrCount_signedAcyclotope_eq_of_orient Γ τ τ' t

/-- The finset of edge subsets `F : Finset E` inducing a signed pseudo-forest of `Γ`. -/
noncomputable def pseudoForestSubsets {V E : Type*} (Γ : SignedBidirectedGraph V E) [Fintype E] :
    Finset (Finset E) := by
  classical
  exact Finset.univ.filter fun F : Finset E ↦ (Γ.restrictEdges (F : Set E)).IsSignedPseudoForest

/-- Definitional characterization of `pseudoForestSubsets`. -/
theorem pseudoForestSubsets_def {V E : Type*} (Γ : SignedBidirectedGraph V E) [Fintype E] :
    pseudoForestSubsets Γ = @Finset.filter (Finset E)
      (fun F : Finset E ↦ (Γ.restrictEdges (F : Set E)).IsSignedPseudoForest)
      (fun _ ↦ Classical.propDecidable _) Finset.univ := by
  unfold pseudoForestSubsets; rfl

/-- Membership criterion for `pseudoForestSubsets`. -/
@[simp] theorem mem_pseudoForestSubsets_iff {V E : Type*} (Γ : SignedBidirectedGraph V E)
    [Fintype E] (F : Finset E) :
    F ∈ pseudoForestSubsets Γ ↔ (Γ.restrictEdges (F : Set E)).IsSignedPseudoForest := by
  classical simp [pseudoForestSubsets]

private lemma map_indepColSubsets_incidenceMatrix {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) (eV : V ≃ Fin (Fintype.card V)) (eE : E ≃ Fin (Fintype.card E))
    (F : Finset E) :
    F.map eE.toEmbedding ∈ ((Γ.incidenceMatrix τ).reindex eV eE).indepColSubsets ↔
      F ∈ pseudoForestSubsets Γ := by
  classical
  rw [Matrix.mem_indepColSubsets_iff, mem_pseudoForestSubsets_iff,
    ← Γ.linearIndependent_incidenceCol_real_iff τ (F : Set E)]
  let g : ↥(F.map eE.toEmbedding) ≃ (F : Set E) :=
    { toFun := fun j ↦ ⟨eE.symm j.1, by
        obtain ⟨a, ha, haeq⟩ := Finset.mem_map.mp j.2
        simpa [← haeq] using ha⟩
      invFun := fun a ↦ ⟨eE a.1, Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩
      left_inv := fun j ↦ Subtype.ext (eE.apply_symm_apply j.1)
      right_inv := fun a ↦ Subtype.ext (eE.symm_apply_apply a.1) }
  let L : (V → ℝ) ≃ₗ[ℝ] (Fin (Fintype.card V) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ eV.symm
  have hcomp : (fun j : ↥(F.map eE.toEmbedding) ↦
      fun i : Fin (Fintype.card V) ↦ (((Γ.incidenceMatrix τ).reindex eV eE) i j.1 : ℝ)) =
      (L.toLinearMap ∘ fun a : (F : Set E) ↦ fun v : V ↦ (Γ.incidenceCol τ a.1 v : ℝ)) ∘ g := by
    ext j i
    simp [L, g, Matrix.reindex_apply]
  rw [hcomp, linearIndependent_equiv g, L.toLinearMap.linearIndependent_iff L.ker]

private lemma submatrixMinorGcd_incidenceMatrix_eq_pseudoForest {V E : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] (Γ : SignedBidirectedGraph V E)
    (τ : E → Bool) (eV : V ≃ Fin (Fintype.card V))
    (eE : E ≃ Fin (Fintype.card E)) (F : Finset E) :
    ((Γ.incidenceMatrix τ).reindex eV eE).submatrixMinorGcd (F.map eE.toEmbedding) =
      (((Γ.restrictEdges (F : Set E)).incidenceMatrix (fun e ↦ τ e.1))ᵀ).minorGcd.natAbs := by
  rw [Matrix.submatrixMinorGcd_def]
  let g : ↥(F.map eE.toEmbedding) ≃ (F : Set E) :=
    { toFun := fun j ↦ ⟨eE.symm j.1, by
        obtain ⟨a, ha, haeq⟩ := Finset.mem_map.mp j.2
        simpa [← haeq] using ha⟩
      invFun := fun a ↦ ⟨eE a.1, Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩
      left_inv := fun j ↦ Subtype.ext (eE.apply_symm_apply j.1)
      right_inv := fun a ↦ Subtype.ext (eE.symm_apply_apply a.1) }
  have hsub : (((Γ.incidenceMatrix τ).reindex eV eE).submatrix id
      (Subtype.val : ↥(F.map eE.toEmbedding) → Fin (Fintype.card E)))ᵀ =
      (((Γ.restrictEdges (F : Set E)).incidenceMatrix (fun e ↦ τ e.1))ᵀ).submatrix g eV.symm := by
    ext j i
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Matrix.reindex_apply, g,
      Equiv.coe_fn_mk, SignedBidirectedGraph.incidenceMatrix_apply]
    have hEq := congrFun (congrFun (incidenceMatrix_restrictEdges Γ τ (F : Set E)) (eV.symm i))
      ⟨eE.symm j.1, by obtain ⟨a, ha, haeq⟩ := Finset.mem_map.mp j.2; simpa [← haeq] using ha⟩
    exact hEq.symm
  rw [hsub, Matrix.minorGcd_submatrix_equiv]

/-- **Lemma 4.3** (`\label{lem:relvolpi}`, `arXiv:2409.15227v2`, lines 850–859): if the columns
of `Γ.incidenceMatrix τ` indexed by `F : Finset E` are linearly independent over `ℝ`, then `F`
induces a signed pseudo-forest, the relative volume / minor gcd equals `2 ^ (pc(F) + lc(F))`,
and `|F| = |V| - tc(F)`. -/
theorem signedPseudoForest_relVol_and_card {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) (eV : V ≃ Fin (Fintype.card V)) (eE : E ≃ Fin (Fintype.card E))
    (F : Finset E)
    (hli : LinearIndependent ℝ (fun e : F ↦ fun v : V ↦ (Γ.incidenceCol τ e.1 v : ℝ))) :
    (Γ.restrictEdges (F : Set E)).IsSignedPseudoForest ∧
      ((Γ.incidenceMatrix τ).reindex eV eE).submatrixMinorGcd (F.map eE.toEmbedding) =
        2 ^ ((Γ.restrictEdges (F : Set E)).pseudoTreeCompCount +
          (Γ.restrictEdges (F : Set E)).loopTreeCompCount) ∧
      F.card = Fintype.card V - (Γ.restrictEdges (F : Set E)).treeCompCount := by
  classical
  have hPF : (Γ.restrictEdges (F : Set E)).IsSignedPseudoForest :=
    (Γ.linearIndependent_incidenceCol_real_iff τ (F : Set E)).mp hli
  have hmg := (Γ.pseudoForest_minorGcd_natAbs F hPF τ).1
  rw [← submatrixMinorGcd_incidenceMatrix_eq_pseudoForest Γ τ eV eE F] at hmg
  exact ⟨hPF, hmg, Γ.card_eq_sub_treeCompCount F hPF⟩

/-- The Ehrhart polynomial of the signed acyclotope of `Γ` (`arXiv:2409.15227v2`, line 837),
independent of biorientation `τ`. -/
noncomputable def signedAcyclotopeEhrPoly {V E : Type*} [Fintype V] [Fintype E]
    (Γ : SignedBidirectedGraph V E) : ℝ[X] :=
  ∑ F ∈ pseudoForestSubsets Γ,
    (2 ^ ((Γ.restrictEdges (F : Set E)).pseudoTreeCompCount +
      (Γ.restrictEdges (F : Set E)).loopTreeCompCount) : ℝ) •
      Polynomial.X ^ (Fintype.card V - (Γ.restrictEdges (F : Set E)).treeCompCount)

/-- Definitional characterization of `signedAcyclotopeEhrPoly`. -/
theorem signedAcyclotopeEhrPoly_def {V E : Type*} [Fintype V] [Fintype E]
    (Γ : SignedBidirectedGraph V E) :
    signedAcyclotopeEhrPoly Γ =
      ∑ F ∈ pseudoForestSubsets Γ,
        (2 ^ ((Γ.restrictEdges (F : Set E)).pseudoTreeCompCount +
          (Γ.restrictEdges (F : Set E)).loopTreeCompCount) : ℝ) •
          Polynomial.X ^ (Fintype.card V - (Γ.restrictEdges (F : Set E)).treeCompCount) := by
  unfold signedAcyclotopeEhrPoly; rfl

/-- **Ehrhart Polynomial of the Signed Acyclotope** (Theorem `\label{thm:signedehrhart}`,
`arXiv:2409.15227v2`, lines 834–841): for every biorientation `τ` and dilation `t : ℕ`,
$\mathrm{ehr}_{\mathcal{Z}(\mathbf{A}_\Gamma)}(t) = \sum_{F \text{ pseudo-forest}}
2^{\mathrm{pc}(F) + \mathrm{lc}(F)}\, t^{|V| - \mathrm{tc}(F)}$. -/
theorem ehrCount_signedAcyclotope {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool)
    (t : ℕ) :
    LatticePolytope.ehrCount (signedAcyclotope Γ τ) t =
      ∑ F ∈ pseudoForestSubsets Γ,
        2 ^ ((Γ.restrictEdges (F : Set E)).pseudoTreeCompCount +
          (Γ.restrictEdges (F : Set E)).loopTreeCompCount) *
          t ^ (Fintype.card V - (Γ.restrictEdges (F : Set E)).treeCompCount) := by
  classical
  let eV := Fintype.equivFin V
  let eE := Fintype.equivFin E
  let A_fin := (Γ.incidenceMatrix τ).reindex eV eE
  rw [signedAcyclotope_def, ehrCount_zonotope_reindex eV eE (Γ.incidenceMatrix τ) t,
    (stanley_zonotope_ehrhart A_fin t).1]
  refine Finset.sum_bij (fun J _ ↦ J.image eE.symm) ?_ ?_ ?_ ?_
  · intro J hJ
    have heq : (J.image eE.symm).map eE.toEmbedding = J := by
      ext k
      simp only [Finset.mem_map, Finset.mem_image, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨a, ⟨k', hk', ha⟩, hk⟩ ↦ (hk ▸ ha ▸ eE.apply_symm_apply k') ▸ hk',
        fun hk ↦ ⟨eE.symm k, ⟨k, hk, rfl⟩, eE.apply_symm_apply k⟩⟩
    rwa [← map_indepColSubsets_incidenceMatrix Γ τ eV eE, heq]
  · intro J₁ _ J₂ _ h
    exact Finset.image_injective eE.symm.injective h
  · intro F hF
    refine ⟨F.map eE.toEmbedding, (map_indepColSubsets_incidenceMatrix Γ τ eV eE F).mpr hF, ?_⟩
    ext e
    simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨a, ⟨x, hx, hax⟩, hxe⟩ ↦ by
      have h : x = e := (eE.symm_apply_apply x).symm.trans ((congrArg eE.symm hax).trans hxe)
      exact h ▸ hx,
      fun he ↦ ⟨eE e, ⟨e, he, rfl⟩, eE.symm_apply_apply e⟩⟩
  · intro J hJ
    let F := J.image eE.symm
    have hFmap : F.map eE.toEmbedding = J := by
      ext k
      simp only [F, Finset.mem_map, Finset.mem_image, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨a, ⟨k', hk', ha⟩, hk⟩ ↦ (hk ▸ ha ▸ eE.apply_symm_apply k') ▸ hk',
        fun hk ↦ ⟨eE.symm k, ⟨k, hk, rfl⟩, eE.apply_symm_apply k⟩⟩
    have hF_indep : F ∈ pseudoForestSubsets Γ := by
      rw [← map_indepColSubsets_incidenceMatrix Γ τ eV eE F, hFmap]
      exact hJ
    have hPF : (Γ.restrictEdges (F : Set E)).IsSignedPseudoForest :=
      (mem_pseudoForestSubsets_iff Γ F).mp hF_indep
    have hli : LinearIndependent ℝ (fun e : F ↦ fun v : V ↦ (Γ.incidenceCol τ e.1 v : ℝ)) :=
      (Γ.linearIndependent_incidenceCol_real_iff τ (F : Set E)).mpr hPF
    obtain ⟨_, hmg, hcard⟩ := signedPseudoForest_relVol_and_card Γ τ eV eE F hli
    rw [hFmap] at hmg
    have hcardJ : J.card = F.card := by
      rw [← hFmap, Finset.card_map]
    rw [hmg, hcardJ, hcard]

/-- Polynomial evaluation identity for `signedAcyclotopeEhrPoly`. -/
theorem eval_signedAcyclotopeEhrPoly {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool) (t : ℕ) :
    (signedAcyclotopeEhrPoly Γ).eval (t : ℝ) =
      (LatticePolytope.ehrCount (signedAcyclotope Γ τ) t : ℝ) := by
  rw [signedAcyclotopeEhrPoly_def, Polynomial.eval_finsetSum, ehrCount_signedAcyclotope Γ τ t]
  push_cast
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]

/-- The zonotope Ehrhart polynomial `zonotopeEhrPoly` of any reindexed incidence matrix of `Γ`
equals `signedAcyclotopeEhrPoly Γ`. -/
theorem signedAcyclotopeEhrPoly_eq_zonotopeEhrPoly {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) (eV : V ≃ Fin (Fintype.card V)) (eE : E ≃ Fin (Fintype.card E)) :
    ((Γ.incidenceMatrix τ).reindex eV eE).zonotopeEhrPoly = signedAcyclotopeEhrPoly Γ := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
  rintro _ ⟨t, rfl⟩
  have h1 := (stanley_zonotope_ehrhart ((Γ.incidenceMatrix τ).reindex eV eE) t).2
  have h2 := eval_signedAcyclotopeEhrPoly Γ τ t
  rw [signedAcyclotope_def, ehrCount_zonotope_reindex eV eE (Γ.incidenceMatrix τ) t] at h2
  exact h1.trans h2.symm

end SignedAcyclotopeEhrhart

/-! ### 4. Concrete Non-Vacuous Signed Acyclotope Witness -/

section Witness

/-- Concrete $2$-vertex, $3$-edge connected unbalanced signed graph with a positive link `0`, a
negative link `1`, and a negative loop `2` at vertex `0`. -/
def acycWitnessGraph : SignedBidirectedGraph (Fin 2) (Fin 3) where
  edge
    | 0 => .posLink 0 1
    | 1 => .negLink 0 1
    | 2 => .negLoop 0

/-- `acycWitnessGraph` has loopless links. -/
instance instIsLooplessLinksAcycWitnessGraph : IsLooplessLinks acycWitnessGraph where
  ne_of_link e u v h := by
    fin_cases e <;> rcases h with h | h <;> cases h <;> decide

private lemma acycWitnessGraph_indep_iff (F : Finset (Fin 3)) :
    (acycWitnessGraph.restrictEdges (F : Set (Fin 3))).IsSignedPseudoForest ↔ F ≠ Finset.univ := by
  let τ : Fin 3 → Bool := fun _ ↦ true
  rw [← acycWitnessGraph.linearIndependent_incidenceCol_real_iff τ (F : Set (Fin 3))]
  have hc0 (v : Fin 2) : acycWitnessGraph.incidenceCol τ 0 v = if v = 0 then 1 else -1 := by
    rw [acycWitnessGraph.incidenceCol_posLink τ (rfl : acycWitnessGraph.edge 0 = .posLink 0 1)]
    simp only [τ, SignedBidirectedGraph.orientSign_true]; fin_cases v <;> decide
  have hc1 (v : Fin 2) : acycWitnessGraph.incidenceCol τ 1 v = 1 := by
    rw [acycWitnessGraph.incidenceCol_negLink τ (rfl : acycWitnessGraph.edge 1 = .negLink 0 1)]
    simp only [τ, SignedBidirectedGraph.orientSign_true]; fin_cases v <;> decide
  have hc2 (v : Fin 2) : acycWitnessGraph.incidenceCol τ 2 v = if v = 0 then 2 else 0 := by
    rw [acycWitnessGraph.incidenceCol_negLoop τ (rfl : acycWitnessGraph.edge 2 = .negLoop 0)]
    simp only [τ, SignedBidirectedGraph.orientSign_true]; fin_cases v <;> decide
  constructor
  · intro hli hF
    have hle : F.card ≤ 2 := by
      simpa [Fintype.card_coe, Module.finrank_fintype_fun_eq_card] using hli.fintype_card_le_finrank
    rw [hF, Finset.card_univ, Fintype.card_fin] at hle
    omega
  · intro hne
    rw [Fintype.linearIndependent_iff]
    intro c hc ⟨e, heF⟩
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
    let g : Fin 3 → ℝ := fun k ↦ if hk : k ∈ F then c ⟨k, hk⟩ else 0
    have hg0 : g 0 * 1 + g 1 * 1 + g 2 * 2 = 0 := by
      have hsum : (∑ x : F, c ⟨x.1, x.2⟩ * (acycWitnessGraph.incidenceCol τ x.1 0 : ℝ)) =
          ∑ k : Fin 3, g k * (acycWitnessGraph.incidenceCol τ k 0 : ℝ) := by
        calc (∑ x : F, c ⟨x.1, x.2⟩ * (acycWitnessGraph.incidenceCol τ x.1 0 : ℝ))
            = ∑ x : F, g x.1 * (acycWitnessGraph.incidenceCol τ x.1 0 : ℝ) :=
              Finset.sum_congr rfl fun x _ ↦ by simp [g, x.2]
          _ = ∑ k ∈ F, g k * (acycWitnessGraph.incidenceCol τ k 0 : ℝ) :=
              Finset.sum_coe_sort F (fun k ↦ g k * (acycWitnessGraph.incidenceCol τ k 0 : ℝ))
          _ = ∑ k : Fin 3, g k * (acycWitnessGraph.incidenceCol τ k 0 : ℝ) :=
              Finset.sum_subset (Finset.subset_univ F) fun k _ hk ↦ by simp [g, hk]
      change (∑ x : F, c ⟨x.1, x.2⟩ * (acycWitnessGraph.incidenceCol τ x.1 0 : ℝ)) = 0 at h0
      rw [hsum] at h0
      simpa [Fin.sum_univ_three, hc0, hc1, hc2] using h0
    have hg1 : g 0 * (-1) + g 1 * 1 + g 2 * 0 = 0 := by
      have hsum : (∑ x : F, c ⟨x.1, x.2⟩ * (acycWitnessGraph.incidenceCol τ x.1 1 : ℝ)) =
          ∑ k : Fin 3, g k * (acycWitnessGraph.incidenceCol τ k 1 : ℝ) := by
        calc (∑ x : F, c ⟨x.1, x.2⟩ * (acycWitnessGraph.incidenceCol τ x.1 1 : ℝ))
            = ∑ x : F, g x.1 * (acycWitnessGraph.incidenceCol τ x.1 1 : ℝ) :=
              Finset.sum_congr rfl fun x _ ↦ by simp [g, x.2]
          _ = ∑ k ∈ F, g k * (acycWitnessGraph.incidenceCol τ k 1 : ℝ) :=
              Finset.sum_coe_sort F (fun k ↦ g k * (acycWitnessGraph.incidenceCol τ k 1 : ℝ))
          _ = ∑ k : Fin 3, g k * (acycWitnessGraph.incidenceCol τ k 1 : ℝ) :=
              Finset.sum_subset (Finset.subset_univ F) fun k _ hk ↦ by simp [g, hk]
      change (∑ x : F, c ⟨x.1, x.2⟩ * (acycWitnessGraph.incidenceCol τ x.1 1 : ℝ)) = 0 at h1
      rw [hsum] at h1
      simpa [Fin.sum_univ_three, hc0, hc1, hc2] using h1
    have hex : ∃ k : Fin 3, k ∉ F := by
      by_contra! hall
      exact hne (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨k₀, hk₀⟩ := hex
    have hgk₀ : g k₀ = 0 := by simp [g, hk₀]
    have hdisj : g 0 = 0 ∨ g 1 = 0 ∨ g 2 = 0 := by
      match k₀ with
      | ⟨0, _⟩ => exact Or.inl hgk₀
      | ⟨1, _⟩ => exact Or.inr (Or.inl hgk₀)
      | ⟨2, _⟩ => exact Or.inr (Or.inr hgk₀)
    have hgall : ∀ k : Fin 3, g k = 0 := by
      intro k
      have hg012 : g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0 := by
        rcases hdisj with hz | hz | hz <;>
          simp only [hz, zero_mul, zero_add, add_zero] at hg0 hg1 <;>
          exact ⟨by linarith, by linarith, by linarith⟩
      fin_cases k
      · exact hg012.1
      · exact hg012.2.1
      · exact hg012.2.2
    have hge := hgall e
    have hge_val : c ⟨e, heF⟩ = g e := by
      dsimp only [g]
      split_ifs with h
      · rfl
      · exact absurd heF h
    exact hge_val.trans hge

private lemma submatrixMinorGcd_pair {m : ℕ} (A : Matrix (Fin 2) (Fin m) ℤ) {a b : Fin m}
    (hab : a ≠ b) :
    A.submatrixMinorGcd {a, b} = (A 0 a * A 1 b - A 0 b * A 1 a).natAbs := by
  rw [Matrix.submatrixMinorGcd_def]
  let F : Finset (Fin m) := {a, b}
  let va : F := ⟨a, Finset.mem_insert_self a {b}⟩
  let vb : F := ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
  have hvab : va ≠ vb := fun h ↦ hab (congrArg Subtype.val h)
  let e : F ≃ Fin 2 :=
    { toFun := fun x ↦ if x = va then 0 else 1
      invFun := fun i ↦ if i = 0 then va else vb
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        dsimp only
        by_cases h : (⟨x, hx⟩ : F) = va
        · simp only [h, ↓reduceIte]; exact (congrArg Subtype.val h).symm
        · have hx' : x = b := Finset.mem_singleton.mp
            ((Finset.mem_insert.mp hx).resolve_left fun hxa ↦ h (Subtype.ext hxa))
          simp only [h, ↓reduceIte, vb]
          exact hx'.symm
      right_inv := fun i ↦ by fin_cases i <;> simp [hvab.symm] }
  let B : Matrix (Fin 2) (Fin 2) ℤ := A.submatrix id (fun j ↦ (e.symm j).1)
  have hM : ((A.submatrix id (Subtype.val : F → Fin m))ᵀ).submatrix e.symm id = Bᵀ := by
    ext i j; simp [B, e]
  have hgcd : ((A.submatrix id (Subtype.val : F → Fin m))ᵀ).minorGcd = Bᵀ.minorGcd := by
    rw [← hM, Matrix.minorGcd_submatrix_equiv_left]
  rw [hgcd]
  have hdvd1 : Bᵀ.minorGcd ∣ B.det := by
    have h0 := Matrix.minorGcd_dvd Bᵀ (Equiv.refl (Fin 2)).toEmbedding
    rwa [show Bᵀ.submatrix id (Equiv.refl (Fin 2)).toEmbedding = Bᵀ from rfl,
      Matrix.det_transpose] at h0
  have hdvd2 : B.det ∣ Bᵀ.minorGcd := by
    rw [Matrix.dvd_minorGcd_iff]; intro g
    have hbij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨g.injective, rfl⟩
    let σ : Equiv.Perm (Fin 2) := Equiv.ofBijective g hbij
    have hsub : Bᵀ.submatrix id g = Bᵀ.submatrix id σ := by ext i j; rfl
    rw [hsub, Matrix.det_permute', Matrix.det_transpose]
    exact ⟨(σ.sign : ℤ), mul_comm _ _⟩
  rw [Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hdvd1) (Int.natAbs_dvd_natAbs.mpr hdvd2),
    Matrix.det_fin_two]
  simp [B, e, va, vb]

/-- Concrete witness verifying Theorem `\label{thm:signedehrhart}`, full rank,
`tc(∅) = |V| = 2`, and biorientation invariance on `acycWitnessGraph`:
$\mathrm{ehr}_{\mathcal{Z}(\mathbf{A}_\Sigma)}(t) = 6 t^2 + 4 t + 1$ for every biorientation `τ`. -/
theorem signedAcyclotope_witness (τ : Fin 3 → Bool) (t : ℕ) :
    acycWitnessGraph.toLinkGraph.Connected ∧
      ¬ acycWitnessGraph.IsBalanced ∧
      ((acycWitnessGraph.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = 2 ∧
      (acycWitnessGraph.restrictEdges (∅ : Set (Fin 3))).treeCompCount = 2 ∧
      LatticePolytope.ehrCount (signedAcyclotope acycWitnessGraph τ) t = 6 * t ^ 2 + 4 * t + 1 ∧
      signedAcyclotopeEhrPoly acycWitnessGraph =
        1 + (4 : ℝ) • Polynomial.X + (6 : ℝ) • Polynomial.X ^ 2 := by
  classical
  have hconn : acycWitnessGraph.toLinkGraph.Connected := by
    rw [SignedBidirectedGraph.toLinkGraph_connected_iff]
    refine ⟨⟨0⟩, fun u v ↦ ?_⟩
    have h01 : acycWitnessGraph.toLinkGraph.IsLink 0 0 1 := by
      rw [SignedBidirectedGraph.toLinkGraph_isLink]; exact Or.inl (Or.inl rfl)
    have h0r : ∀ x : Fin 2, acycWitnessGraph.toLinkGraph.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact Graph.Reachable.refl (Set.mem_univ 0)
      · exact h01.reachable
    exact (h0r u).symm.trans (h0r v)
  have hnb : ¬ acycWitnessGraph.IsBalanced := fun hbal ↦
    (SignedBidirectedGraph.isBalanced_def _).mp hbal |>.2.1 ⟨2, rfl⟩
  have hrk : ((acycWitnessGraph.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = 2 :=
    (signedGraph_fullRank_iff_not_isBalanced acycWitnessGraph τ hconn).mpr hnb
  have htc0 : (acycWitnessGraph.restrictEdges (∅ : Set (Fin 3))).treeCompCount = 2 := by
    simpa [Fintype.card_fin] using treeCompCount_restrictEdges_empty acycWitnessGraph
  let τ₁ : Fin 3 → Bool := fun _ ↦ true
  let A₁ : Matrix (Fin 2) (Fin 3) ℤ := acycWitnessGraph.incidenceMatrix τ₁
  have hA₁ : A₁ = Matrix.of ![![1, 1, 2], ![-1, 1, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hindep : A₁.indepColSubsets = {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}} := by
    ext F
    have hmem : F ∈ A₁.indepColSubsets ↔ F ≠ Finset.univ := by
      rw [Matrix.mem_indepColSubsets_iff]
      change LinearIndependent ℝ
          (fun e : (F : Set (Fin 3)) ↦
            fun v : Fin 2 ↦ (acycWitnessGraph.incidenceCol τ₁ e.1 v : ℝ)) ↔
        F ≠ Finset.univ
      rw [acycWitnessGraph.linearIndependent_incidenceCol_real_iff τ₁ (F : Set (Fin 3)),
        acycWitnessGraph_indep_iff]
    rw [hmem]
    clear hmem
    revert F
    decide
  have hehr_true : ∀ s : ℕ,
      LatticePolytope.ehrCount (signedAcyclotope acycWitnessGraph τ₁) s =
        6 * s ^ 2 + 4 * s + 1 := by
    intro s
    rw [signedAcyclotope_def]
    change LatticePolytope.ehrCount (Matrix.zonotope (A₁.map Int.cast)) s = _
    rw [LatticePolytope.ehrCount_zonotope_eq_sum, hindep,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hA₁, Matrix.submatrixMinorGcd_empty,
      show (Matrix.of ![![(1 : ℤ), 1, 2], ![-1, 1, 0]]).submatrixMinorGcd {0} = 1 by
        rw [Matrix.submatrixMinorGcd_singleton]; decide,
      show (Matrix.of ![![(1 : ℤ), 1, 2], ![-1, 1, 0]]).submatrixMinorGcd {1} = 1 by
        rw [Matrix.submatrixMinorGcd_singleton]; decide,
      show (Matrix.of ![![(1 : ℤ), 1, 2], ![-1, 1, 0]]).submatrixMinorGcd {2} = 2 by
        rw [Matrix.submatrixMinorGcd_singleton]; decide,
      show (Matrix.of ![![(1 : ℤ), 1, 2], ![-1, 1, 0]]).submatrixMinorGcd {0, 1} = 2 by
        rw [submatrixMinorGcd_pair _ (by decide)]; decide,
      show (Matrix.of ![![(1 : ℤ), 1, 2], ![-1, 1, 0]]).submatrixMinorGcd {0, 2} = 2 by
        rw [submatrixMinorGcd_pair _ (by decide)]; decide,
      show (Matrix.of ![![(1 : ℤ), 1, 2], ![-1, 1, 0]]).submatrixMinorGcd {1, 2} = 2 by
        rw [submatrixMinorGcd_pair _ (by decide)]; decide]
    simp only [Finset.card_empty, pow_zero, Finset.card_singleton, pow_one,
      show ({0, 1} : Finset (Fin 3)).card = 2 from rfl,
      show ({0, 2} : Finset (Fin 3)).card = 2 from rfl,
      show ({1, 2} : Finset (Fin 3)).card = 2 from rfl]
    ring
  have hehr : LatticePolytope.ehrCount (signedAcyclotope acycWitnessGraph τ) t =
      6 * t ^ 2 + 4 * t + 1 :=
    (ehrCount_signedAcyclotope_eq_of_orient acycWitnessGraph τ₁ τ t).trans (hehr_true t)
  have hpoly : signedAcyclotopeEhrPoly acycWitnessGraph =
      1 + (4 : ℝ) • Polynomial.X + (6 : ℝ) • Polynomial.X ^ 2 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨s, rfl⟩
    have hev := eval_signedAcyclotopeEhrPoly acycWitnessGraph τ₁ s
    rw [hehr_true s] at hev
    simp only [Set.mem_ofPred_eq, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    rw [hev]
    push_cast
    ring
  exact ⟨hconn, hnb, hrk, htc0, hehr, hpoly⟩

end Witness

end Papers.arxiv_2409_15227
