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

public import Papers.arxiv_2409_15227.BinetIntegrality
public import Papers.arxiv_2409_15227.SignedAcyclotope
public import Papers.arxiv_2409_15227.SignedDualFlow

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Ehrhart Polynomial of Signed Tocyclotopes

Formalization of Subsection 6.2 (*The Ehrhart polynomial of the tocyclotope*, lines 1176–1257)
of Eleon Bach, Matthias Beck, and Sophie Rehberg, *Acyclotopes and Tocyclotopes*
(`arXiv:2409.15227v2`) under standard Lean axioms:

- **Spanning sets & minimal component count**: `signedSpanningSubsets`,
  `minPseudoForestCompCount`, `isIntegralBinet_of_connected_basis`.
- **Dual column independence & minor-gcd duality Corollary** (`arXiv:2409.15227v2`, lines
  1204–1210): `linearIndependent_cols_signedDualMatrix_iff`,
  `submatrixMinorGcd_signedDualMatrix_mul`, `submatrixMinorGcd_signedDualMatrix_eq_nat_div`,
  `submatrixMinorGcd_signedDualMatrix_eq_div`.
- **Spanning minor-gcd formula** (Lemma `\label{lem:gofSforsignedgraphs}`, lines 1218–1230) and
  full-graph minor-gcd dichotomy (`1` iff halfedge, `2` iff no halfedge):
  `spanningMinorGcd_incidenceMatrix_eq_exists_isBase`, `spanningMinorGcd_incidenceMatrix_eq`,
  `minorGcd_incidenceMatrix_eq_one_iff_hasHalfedge`,
  `minorGcd_incidenceMatrix_eq_two_iff_not_hasHalfedge`.
- **Ehrhart Polynomial of Signed Tocyclotopes** (Theorem `\label{thm:signedtocyclotopeehr}`,
  lines 1180–1192): `ehrCount_signedTocyclotope_of_hasHalfedge`,
  `ehrCount_signedTocyclotope_of_not_hasHalfedge`, `ehrCount_signedTocyclotope`,
  `signedTocyclotopeEhrPoly`, `eval_signedTocyclotopeEhrPoly`, and
  `signedTocyclotopeEhrPoly_eq_zonotopeEhrPoly`.
- **Concrete non-vacuous witnesses** for both branches:
  `tocyHalfedgeWitnessGraph` (`signedTocyclotope_halfedge_witness`, `ehrCount = 4 * t + 1`) and
  `tocyNoHalfedgeWitnessGraph` (`signedTocyclotope_noHalfedge_witness`, `ehrCount = 3 * t + 1`).

## Formalization Notes

None.
-/

public section

open Matrix Set Function Finset
open scoped Graph Matrix Polynomial BigOperators

namespace Papers.arxiv_2409_15227

open SignedGraph

/-! ### 1. Spanning Subsets, Minimal Component Counts, and Connected Integral Bases -/

section SpanningAndComponents

/-- The finset of spanning edge subsets $S \subseteq E$ in the signed graphic matroid
`Γ.signedMatroid` (i.e. subsets containing a maximal signed pseudo-forest). -/
noncomputable def signedSpanningSubsets {V E : Type*} [DecidableEq V] [Fintype E]
    (Γ : SignedBidirectedGraph V E) : Finset (Finset E) := by
  classical
  exact Finset.univ.filter fun S : Finset E ↦ Γ.signedMatroid.Spanning (S : Set E)

/-- Definitional characterization of `signedSpanningSubsets`. -/
theorem signedSpanningSubsets_def {V E : Type*} [DecidableEq V] [Fintype E]
    (Γ : SignedBidirectedGraph V E) :
    signedSpanningSubsets Γ = @Finset.filter (Finset E)
      (fun S : Finset E ↦ Γ.signedMatroid.Spanning (S : Set E))
      (fun _ ↦ Classical.propDecidable _) Finset.univ := by
  unfold signedSpanningSubsets; rfl

/-- Membership criterion for `signedSpanningSubsets`. -/
@[simp] theorem mem_signedSpanningSubsets_iff {V E : Type*} [DecidableEq V] [Fintype E]
    (Γ : SignedBidirectedGraph V E) (S : Finset E) :
    S ∈ signedSpanningSubsets Γ ↔ Γ.signedMatroid.Spanning (S : Set E) := by
  classical simp [signedSpanningSubsets]

/-- Graph-theoretic signed-spanning characterization of `signedSpanningSubsets`. -/
theorem mem_signedSpanningSubsets_iff_isSignedSpanning {V E : Type*} [DecidableEq V] [Fintype E]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (S : Finset E) :
    S ∈ signedSpanningSubsets Γ ↔ Γ.IsSignedSpanning (S : Set E) := by
  rw [mem_signedSpanningSubsets_iff, Γ.signedMatroid_spanning_iff_isSignedSpanning]

/-- Base-containment characterization of `signedSpanningSubsets`. -/
theorem mem_signedSpanningSubsets_iff_exists_isBase {V E : Type*} [DecidableEq V] [Fintype E]
    (Γ : SignedBidirectedGraph V E) (S : Finset E) :
    S ∈ signedSpanningSubsets Γ ↔
      ∃ F : Finset E, F ⊆ S ∧ Γ.signedMatroid.IsBase (F : Set E) := by
  classical
  have hsub : (S : Set E) ⊆ Γ.signedMatroid.E := Set.subset_univ _
  rw [mem_signedSpanningSubsets_iff, Matroid.spanning_iff_exists_isBase_subset hsub]
  refine ⟨fun ⟨B, hB, hBS⟩ ↦ ⟨(Set.toFinite B).toFinset, fun e he ↦
      Finset.mem_coe.mp (hBS ((Set.Finite.mem_toFinset _).mp he)),
      by simpa [Set.Finite.coe_toFinset] using hB⟩,
    fun ⟨F, hFS, hF⟩ ↦ ⟨F, hF, fun e he ↦ hFS he⟩⟩

/-- When `Γ.incidenceMatrix τ` has full row rank `|V|`, `spanningColSubsets` of the reindexed
incidence matrix corresponds bijectively to `signedSpanningSubsets Γ`. -/
theorem map_spanningColSubsets_incidenceMatrix {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool)
    (hrank : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V)
    (eV : V ≃ Fin (Fintype.card V)) (eE : E ≃ Fin (Fintype.card E)) (S : Finset E) :
    S.map eE.toEmbedding ∈ spanningColSubsets ((Γ.incidenceMatrix τ).reindex eV eE) ↔
      S ∈ signedSpanningSubsets Γ := by
  classical
  let A_fin := (Γ.incidenceMatrix τ).reindex eV eE
  have hrank_fin : (A_fin.map (Int.cast : ℤ → ℝ)).rank = Fintype.card V := by
    have hmap : A_fin.map (Int.cast : ℤ → ℝ) =
        ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).submatrix eV.symm eE.symm := rfl
    rwa [hmap, Matrix.rank_submatrix]
  rw [mem_spanningColSubsets_iff_span_eq_top hrank_fin, mem_signedSpanningSubsets_iff,
    signedMatroid_eq_vectorMatroid_real Γ τ, Matroid.spanning_iff_closure_eq (Set.subset_univ _),
    Matroid.vectorMatroid_ground, Matroid.vectorMatroid_closure_eq, Set.inter_univ]
  let A_R := (Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)
  let L : (V → ℝ) ≃ₗ[ℝ] (Fin (Fintype.card V) → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ eV.symm
  have hrange : Set.range (fun j : ↥(S.map eE.toEmbedding) ↦
      fun i : Fin (Fintype.card V) ↦ (A_fin i j.1 : ℝ)) =
      L.toLinearMap '' (A_R.col '' (S : Set E)) := by
    ext y
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Finset.mem_map,
      Equiv.coe_toEmbedding, Subtype.exists]
    constructor
    · rintro ⟨j, ⟨e, he, hje⟩, rfl⟩
      refine ⟨A_R.col e, ⟨e, he, rfl⟩, funext fun i ↦ ?_⟩
      simp [L, A_fin, A_R, ← hje, Matrix.reindex_apply]
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      refine ⟨eE e, ⟨e, he, rfl⟩, funext fun i ↦ ?_⟩
      simp [L, A_fin, A_R, Matrix.reindex_apply]
  have hspan_top : Submodule.span ℝ (Set.range A_R.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin]
    exact Submodule.eq_top_of_finrank_eq
      (hrank.trans (Module.finrank_fintype_fun_eq_card ℝ).symm)
  rw [hrange, ← Submodule.map_span L.toLinearMap]
  constructor
  · intro hL
    have hS_top : Submodule.span ℝ (A_R.col '' (S : Set E)) = ⊤ := by
      have h1 := congrArg (Submodule.map L.symm.toLinearMap) hL
      have hcomp : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := by ext; simp
      rw [← Submodule.map_comp, hcomp, Submodule.map_id, Submodule.map_top,
        LinearMap.range_eq_top.mpr L.symm.surjective] at h1
      exact h1
    ext e
    change (e ∈ Set.univ ∧ A_R.col e ∈ Submodule.span ℝ (A_R.col '' (S : Set E))) ↔ e ∈ Set.univ
    simp [hS_top]
  · intro hcl
    have hS_top : Submodule.span ℝ (A_R.col '' (S : Set E)) = ⊤ := by
      rw [eq_top_iff, ← hspan_top, Submodule.span_le]
      rintro _ ⟨e, rfl⟩
      exact (Set.mem_sep_iff.mp (hcl.symm.subset (Set.mem_univ e))).2
    rw [hS_top, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr L.surjective

/-- The minimal number $\mathrm{pc}(F) + \mathrm{lc}(F)$ of pseudo-tree components plus
loop-tree components among bases (maximal pseudo-forests) $F \subseteq S$ of `Γ.signedMatroid`
(`arXiv:2409.15227v2`, line 1191). -/
noncomputable def minPseudoForestCompCount {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) (S : Finset E) : ℕ :=
  sInf {k : ℕ | ∃ F : Finset E, F ⊆ S ∧ Γ.signedMatroid.IsBase (F : Set E) ∧
    (Γ.restrictEdges (F : Set E)).pseudoTreeCompCount +
      (Γ.restrictEdges (F : Set E)).loopTreeCompCount = k}

/-- Definitional characterization of `minPseudoForestCompCount`. -/
theorem minPseudoForestCompCount_def {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) (S : Finset E) :
    minPseudoForestCompCount Γ S =
      sInf {k : ℕ | ∃ F : Finset E, F ⊆ S ∧ Γ.signedMatroid.IsBase (F : Set E) ∧
        (Γ.restrictEdges (F : Set E)).pseudoTreeCompCount +
          (Γ.restrictEdges (F : Set E)).loopTreeCompCount = k} := by
  rfl

/-- On any spanning subset `S ∈ signedSpanningSubsets Γ`, `minPseudoForestCompCount Γ S` is the
least component count `pc(F) + lc(F)` over bases `F ⊆ S` of `Γ.signedMatroid`. -/
theorem isLeast_minPseudoForestCompCount_of_spanning {V E : Type*} [DecidableEq V] [Fintype E]
    (Γ : SignedBidirectedGraph V E) {S : Finset E}
    (hS : S ∈ signedSpanningSubsets Γ) :
    IsLeast {k : ℕ | ∃ F : Finset E, F ⊆ S ∧ Γ.signedMatroid.IsBase (F : Set E) ∧
        (Γ.restrictEdges (F : Set E)).pseudoTreeCompCount +
          (Γ.restrictEdges (F : Set E)).loopTreeCompCount = k}
      (minPseudoForestCompCount Γ S) := by
  obtain ⟨F, hFS, hBase⟩ := (mem_signedSpanningSubsets_iff_exists_isBase Γ S).mp hS
  exact ⟨Nat.sInf_mem ⟨_, ⟨F, hFS, hBase, rfl⟩⟩, fun _ hk ↦ Nat.sInf_le hk⟩

/-- Existence of a base `F ⊆ S` attaining `minPseudoForestCompCount Γ S`. -/
theorem exists_isBase_minPseudoForestCompCount {V E : Type*} [DecidableEq V] [Fintype E]
    (Γ : SignedBidirectedGraph V E) {S : Finset E}
    (hS : S ∈ signedSpanningSubsets Γ) :
    ∃ F : Finset E, F ⊆ S ∧ Γ.signedMatroid.IsBase (F : Set E) ∧
      (Γ.restrictEdges (F : Set E)).pseudoTreeCompCount +
        (Γ.restrictEdges (F : Set E)).loopTreeCompCount = minPseudoForestCompCount Γ S :=
  (isLeast_minPseudoForestCompCount_of_spanning Γ hS).1

/-- Any base `F ⊆ S` gives an upper bound on `minPseudoForestCompCount Γ S`. -/
theorem minPseudoForestCompCount_le_of_isBase {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) {S F : Finset E}
    (hFS : F ⊆ S) (hBase : Γ.signedMatroid.IsBase (F : Set E)) :
    minPseudoForestCompCount Γ S ≤
      (Γ.restrictEdges (F : Set E)).pseudoTreeCompCount +
        (Γ.restrictEdges (F : Set E)).loopTreeCompCount :=
  Nat.sInf_le ⟨F, hFS, hBase, rfl⟩

private lemma connected_components_eq_singleton {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (hconn : Γ.toLinkGraph.Connected) :
    ∃ K₀ : Γ.toLinkGraph.ConnectedComponent, ∀ K : Γ.toLinkGraph.ConnectedComponent, K = K₀ := by
  obtain ⟨v₀⟩ := hconn.nonempty
  refine ⟨Γ.toLinkGraph.connectedComponentOf v₀ (Set.mem_univ v₀), fun K ↦ ?_⟩
  obtain ⟨v, hv⟩ := K.property.nonempty
  have hv' : v ∈ V((Γ.toLinkGraph.connectedComponentOf v₀ (Set.mem_univ v₀)).1) :=
    (Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ v₀)).mpr
      (hconn.reachable (Set.mem_univ v₀) (Set.mem_univ v))
  exact Graph.ConnectedComponent.eq_of_mem_of_mem hv hv'

private lemma pseudoTreeCompCount_eq_ncard' {V E : Type*} (Γ : SignedBidirectedGraph V E) :
    Γ.pseudoTreeCompCount =
      {K : Γ.toLinkGraph.ConnectedComponent | (Γ.induceComponent K).IsSignedPseudoTree}.ncard :=
  rfl

private lemma loopTreeCompCount_eq_ncard' {V E : Type*} (Γ : SignedBidirectedGraph V E) :
    Γ.loopTreeCompCount =
      {K : Γ.toLinkGraph.ConnectedComponent | (Γ.induceComponent K).IsLoopTree}.ncard :=
  rfl

private lemma treeCompCount_eq_ncard' {V E : Type*} (Γ : SignedBidirectedGraph V E) :
    Γ.treeCompCount =
      {K : Γ.toLinkGraph.ConnectedComponent | (Γ.induceComponent K).IsSignedTree}.ncard :=
  rfl

private lemma induceComponent_edge_spec'' {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (K : Γ.toLinkGraph.ConnectedComponent) (e : Γ.compEdges K) :
    ((Γ.induceComponent K).edge e).isHalfedge = (Γ.edge e.1).isHalfedge ∧
      ((Γ.induceComponent K).edge e).isNegLoop = (Γ.edge e.1).isNegLoop := by
  have hed : (Γ.induceComponent K).edge e =
      match h : Γ.edge e.1 with
      | .posLink u v => .posLink ⟨u, e.2 u (by rw [h]; exact Or.inl rfl)⟩
          ⟨v, e.2 v (by rw [h]; exact Or.inr rfl)⟩
      | .negLink u v => .negLink ⟨u, e.2 u (by rw [h]; exact Or.inl rfl)⟩
          ⟨v, e.2 v (by rw [h]; exact Or.inr rfl)⟩
      | .negLoop v => .negLoop ⟨v, e.2 v (by rw [h]; rfl)⟩
      | .halfedge v => .halfedge ⟨v, e.2 v (by rw [h]; rfl)⟩ := rfl
  split at hed <;> rename_i h <;> rw [hed] <;>
    exact ⟨(congrArg SignedEdgeSpec.isHalfedge h).symm,
      (congrArg SignedEdgeSpec.isNegLoop h).symm⟩

private lemma isSignedPseudoForest_and_no_tree_of_isInvertible {V E : Type*} [Finite V]
    [DecidableEq V] [Finite E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) {T : Set E} (hInv : IsInvertibleBasisSubmatrix Γ τ T) :
    (Γ.restrictEdges T).IsSignedPseudoForest ∧
      ∀ K : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent,
        ¬ ((Γ.restrictEdges T).induceComponent K).IsSignedTree := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite T
  have hcol : ((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).col =
      fun (e : T) (v : V) ↦ (Γ.incidenceCol τ e.1 v : ℝ) := by
    ext e v; simp [basisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply]
  have hPF : (Γ.restrictEdges T).IsSignedPseudoForest :=
    (Γ.linearIndependent_incidenceCol_real_iff τ T).mp (hcol ▸ hInv.linearIndependent_col)
  let F : Finset E := (Set.toFinite T).toFinset
  have hTc : (F : Set E) = T := Set.Finite.coe_toFinset _
  have hPF_fin : (Γ.restrictEdges (F : Set E)).IsSignedPseudoForest := by rwa [hTc]
  have hc := Γ.card_eq_sub_treeCompCount F hPF_fin
  have hTcard : F.card = Fintype.card V := by
    have hmem (a : E) : a ∈ F ↔ a ∈ T := by rw [← Finset.mem_coe, hTc]
    let eFT : F ≃ T := ⟨fun x ↦ ⟨x.1, (hmem x.1).mp x.2⟩,
      fun x ↦ ⟨x.1, (hmem x.1).mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Fintype.card_coe F, Fintype.card_congr eFT, hInv.card_eq]
  let ΓT := Γ.restrictEdges T
  have hc' : F.card = Fintype.card V - ΓT.treeCompCount := by
    change F.card = Fintype.card V - (Γ.restrictEdges (F : Set E)).treeCompCount at hc
    rwa [hTc] at hc
  rw [hTcard] at hc'
  let vOf : ΓT.toLinkGraph.ConnectedComponent → V :=
    fun K ↦ Classical.choose K.property.nonempty
  have hinj : Function.Injective vOf := fun K₁ K₂ h ↦ by
    have hv1 : vOf K₁ ∈ V(K₁.1) := Classical.choose_spec K₁.property.nonempty
    have hv2 : vOf K₂ ∈ V(K₂.1) := Classical.choose_spec K₂.property.nonempty
    rw [h] at hv1
    exact Graph.ConnectedComponent.eq_of_mem_of_mem hv1 hv2
  let _ : Fintype ΓT.toLinkGraph.ConnectedComponent := Fintype.ofInjective _ hinj
  have hle : ΓT.treeCompCount ≤ Fintype.card V := by
    calc ΓT.treeCompCount
        ≤ (Set.univ : Set ΓT.toLinkGraph.ConnectedComponent).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      _ = Fintype.card ΓT.toLinkGraph.ConnectedComponent := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      _ ≤ Fintype.card V := Fintype.card_le_of_injective vOf hinj
  have htc0 : ΓT.treeCompCount = 0 := by omega
  refine ⟨hPF, fun K hKT ↦ ?_⟩
  rw [treeCompCount_eq_ncard'] at htc0
  have hfin : {K' : ΓT.toLinkGraph.ConnectedComponent |
      (ΓT.induceComponent K').IsSignedTree}.Finite := Set.toFinite _
  exact ((Set.ncard_eq_zero hfin).mp htc0 ▸ Set.notMem_empty K) hKT

private lemma all_isHalfedgeTree_of_connected_basis {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) {T : Set E} (hInv : IsInvertibleBasisSubmatrix Γ τ T)
    (hconnT : (Γ.restrictEdges T).toLinkGraph.Connected)
    (hex : ∃ e ∈ T, (Γ.edge e).isHalfedge = true) :
    ∀ K : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent,
      ((Γ.restrictEdges T).induceComponent K).IsHalfedgeTree := by
  obtain ⟨hPF, hnoT⟩ := isSignedPseudoForest_and_no_tree_of_isInvertible Γ τ hInv
  obtain ⟨e, heT, heH⟩ := hex
  intro K
  have hV : V(K.1) = Set.univ := by
    ext x
    obtain ⟨v₀, hv₀⟩ := K.property.nonempty
    rw [K.eq_connectedComponentOf hv₀,
      Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ _)]
    exact iff_of_true (hconnT.reachable (Set.mem_univ v₀) (Set.mem_univ x)) (Set.mem_univ x)
  have he_comp : ⟨e, heT⟩ ∈ (Γ.restrictEdges T).compEdges K := by
    rw [SignedBidirectedGraph.mem_compEdges_iff_incVertex_mem, hV]; exact Set.mem_univ _
  have hHasH_K : ((Γ.restrictEdges T).induceComponent K).HasHalfedge :=
    ⟨⟨⟨e, heT⟩, he_comp⟩, (induceComponent_edge_spec'' (Γ.restrictEdges T) K _).1.trans
      (by rw [Γ.restrictEdges_edge]; exact heH)⟩
  rcases (SignedBidirectedGraph.isSignedPseudoForest_def _).mp hPF K with
    hT | hHT | hL | hP
  · exact absurd hT (hnoT K)
  · exact hHT
  · exact absurd hHasH_K hL.2.2.1
  · exact absurd hHasH_K hP.2.1

private lemma pseudo_add_loop_eq_zero_of_all_isHalfedgeTree {V E : Type*}
    (Γ : SignedBidirectedGraph V E) {T : Set E}
    (hall : ∀ K : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent,
      ((Γ.restrictEdges T).induceComponent K).IsHalfedgeTree) :
    (Γ.restrictEdges T).pseudoTreeCompCount + (Γ.restrictEdges T).loopTreeCompCount = 0 := by
  have hpc0 : (Γ.restrictEdges T).pseudoTreeCompCount = 0 := by
    have hs : {K : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent |
        ((Γ.restrictEdges T).induceComponent K).IsSignedPseudoTree} = ∅ := by
      ext K; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hP; obtain ⟨e, he, _⟩ := (hall K).2.2.1; exact hP.2.1 ⟨e, he⟩
    rw [pseudoTreeCompCount_eq_ncard', hs, Set.ncard_empty]
  have hlc0 : (Γ.restrictEdges T).loopTreeCompCount = 0 := by
    have hs : {K : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent |
        ((Γ.restrictEdges T).induceComponent K).IsLoopTree} = ∅ := by
      ext K; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hL; obtain ⟨e, he, _⟩ := hL.2.2.2; exact (hall K).2.2.2 ⟨e, he⟩
    rw [loopTreeCompCount_eq_ncard', hs, Set.ncard_empty]
  omega

private lemma pseudo_add_loop_eq_one_of_connected_no_halfedge {V E : Type*} [Finite V]
    [DecidableEq V] [Finite E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) {T : Set E} (hInv : IsInvertibleBasisSubmatrix Γ τ T)
    (hconnT : (Γ.restrictEdges T).toLinkGraph.Connected) (hnoH : ¬ Γ.HasHalfedge) :
    (Γ.restrictEdges T).pseudoTreeCompCount + (Γ.restrictEdges T).loopTreeCompCount = 1 := by
  obtain ⟨hPF, hnoT⟩ := isSignedPseudoForest_and_no_tree_of_isInvertible Γ τ hInv
  obtain ⟨K₀, hK₀⟩ := connected_components_eq_singleton (Γ.restrictEdges T) hconnT
  have hnoH_K : ¬ ((Γ.restrictEdges T).induceComponent K₀).HasHalfedge := fun ⟨f, hf⟩ ↦
    hnoH ⟨f.1.1, (induceComponent_edge_spec'' (Γ.restrictEdges T) K₀ f).1.symm.trans hf⟩
  rcases (SignedBidirectedGraph.isSignedPseudoForest_def _).mp hPF K₀ with
    hT | hHT | hL | hP
  · exact absurd hT (hnoT K₀)
  · obtain ⟨f, hf, _⟩ := hHT.2.2.1; exact absurd ⟨f, hf⟩ hnoH_K
  · have hnotP : ¬ ((Γ.restrictEdges T).induceComponent K₀).IsSignedPseudoTree := fun hP ↦ by
      obtain ⟨e, he, _⟩ := hL.2.2.2; exact hP.2.2.1 ⟨e, he⟩
    have hps : {K : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent |
        ((Γ.restrictEdges T).induceComponent K).IsSignedPseudoTree} = ∅ := by
      ext K; rw [hK₀ K]; simp [hnotP]
    have hls : {K : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent |
        ((Γ.restrictEdges T).induceComponent K).IsLoopTree} = {K₀} := by
      ext K; rw [hK₀ K]; simp [hL]
    rw [pseudoTreeCompCount_eq_ncard', loopTreeCompCount_eq_ncard', hps, hls, Set.ncard_empty,
      Set.ncard_singleton]
  · have hnotL : ¬ ((Γ.restrictEdges T).induceComponent K₀).IsLoopTree := fun hL ↦ by
      obtain ⟨e, he, _⟩ := hL.2.2.2; exact hP.2.2.1 ⟨e, he⟩
    have hps : {K : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent |
        ((Γ.restrictEdges T).induceComponent K).IsSignedPseudoTree} = {K₀} := by
      ext K; rw [hK₀ K]; simp [hP]
    have hls : {K : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent |
        ((Γ.restrictEdges T).induceComponent K).IsLoopTree} = ∅ := by
      ext K; rw [hK₀ K]; simp [hnotL]
    rw [pseudoTreeCompCount_eq_ncard', loopTreeCompCount_eq_ncard', hps, hls,
      Set.ncard_singleton, Set.ncard_empty]

private lemma one_le_pseudo_add_loop_of_isBase_no_halfedge {V E : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) (hconn : Γ.toLinkGraph.Connected)
    (hrank : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V)
    (hnoH : ¬ Γ.HasHalfedge) {F : Finset E} (hBase : Γ.signedMatroid.IsBase (F : Set E)) :
    1 ≤ (Γ.restrictEdges (F : Set E)).pseudoTreeCompCount +
      (Γ.restrictEdges (F : Set E)).loopTreeCompCount := by
  classical
  have hInv := isInvertibleBasisSubmatrix_of_isBase hrank hBase
  obtain ⟨hPF, hnoT⟩ := isSignedPseudoForest_and_no_tree_of_isInvertible Γ τ hInv
  obtain ⟨v₀⟩ := hconn.nonempty
  let K₀ := (Γ.restrictEdges (F : Set E)).toLinkGraph.connectedComponentOf v₀ (Set.mem_univ v₀)
  have hnoH_K : ¬ ((Γ.restrictEdges (F : Set E)).induceComponent K₀).HasHalfedge := fun ⟨f, hf⟩ ↦
    hnoH ⟨f.1.1, (induceComponent_edge_spec'' (Γ.restrictEdges (F : Set E)) K₀ f).1.symm.trans hf⟩
  have hfin_p : {K : (Γ.restrictEdges (F : Set E)).toLinkGraph.ConnectedComponent |
      ((Γ.restrictEdges (F : Set E)).induceComponent K).IsSignedPseudoTree}.Finite := by
    let vOf : (Γ.restrictEdges (F : Set E)).toLinkGraph.ConnectedComponent → V :=
      fun K ↦ Classical.choose K.property.nonempty
    have hinj : Function.Injective vOf := fun K₁ K₂ h ↦ by
      have hv1 : vOf K₁ ∈ V(K₁.1) := Classical.choose_spec K₁.property.nonempty
      have hv2 : vOf K₂ ∈ V(K₂.1) := Classical.choose_spec K₂.property.nonempty
      rw [h] at hv1; exact Graph.ConnectedComponent.eq_of_mem_of_mem hv1 hv2
    let _ := Fintype.ofInjective _ hinj; exact Set.toFinite _
  have hfin_l : {K : (Γ.restrictEdges (F : Set E)).toLinkGraph.ConnectedComponent |
      ((Γ.restrictEdges (F : Set E)).induceComponent K).IsLoopTree}.Finite := by
    let vOf : (Γ.restrictEdges (F : Set E)).toLinkGraph.ConnectedComponent → V :=
      fun K ↦ Classical.choose K.property.nonempty
    have hinj : Function.Injective vOf := fun K₁ K₂ h ↦ by
      have hv1 : vOf K₁ ∈ V(K₁.1) := Classical.choose_spec K₁.property.nonempty
      have hv2 : vOf K₂ ∈ V(K₂.1) := Classical.choose_spec K₂.property.nonempty
      rw [h] at hv1; exact Graph.ConnectedComponent.eq_of_mem_of_mem hv1 hv2
    let _ := Fintype.ofInjective _ hinj; exact Set.toFinite _
  rcases (SignedBidirectedGraph.isSignedPseudoForest_def _).mp hPF K₀ with
    hT | hHT | hL | hP
  · exact absurd hT (hnoT K₀)
  · obtain ⟨f, hf, _⟩ := hHT.2.2.1; exact absurd ⟨f, hf⟩ hnoH_K
  · have hpos : 0 < (Γ.restrictEdges (F : Set E)).loopTreeCompCount := by
      rw [loopTreeCompCount_eq_ncard', Set.ncard_pos hfin_l]; exact ⟨K₀, hL⟩
    omega
  · have hpos : 0 < (Γ.restrictEdges (F : Set E)).pseudoTreeCompCount := by
      rw [pseudoTreeCompCount_eq_ncard', Set.ncard_pos hfin_p]; exact ⟨K₀, hP⟩
    omega

/-- When `Γ` is connected of full rank and has no halfedges, `1 ≤ minPseudoForestCompCount Γ S`
for every spanning set `S`. -/
theorem one_le_minPseudoForestCompCount_of_not_hasHalfedge {V E : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) (hconn : Γ.toLinkGraph.Connected)
    (hrank : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V)
    (hnoH : ¬ Γ.HasHalfedge) {S : Finset E} (hS : S ∈ signedSpanningSubsets Γ) :
    1 ≤ minPseudoForestCompCount Γ S := by
  obtain ⟨F, _, hBase, hF⟩ := exists_isBase_minPseudoForestCompCount Γ hS
  rw [← hF]
  exact one_le_pseudo_add_loop_of_isBase_no_halfedge Γ τ hconn hrank hnoH hBase

/-- Any connected basis `T` of a full-rank signed graph `Γ` (containing a halfedge if
`Γ.HasHalfedge`) yields an invertible basis submatrix with an integral Binet matrix. -/
theorem isIntegralBinet_of_connected_basis {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool)
    {T : Set E} (hrank : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V)
    (hBase : Γ.signedMatroid.IsBase T) (hconnT : (Γ.restrictEdges T).toLinkGraph.Connected)
    (hH_T : Γ.HasHalfedge → ∃ e ∈ T, (Γ.edge e).isHalfedge = true) :
    IsInvertibleBasisSubmatrix Γ τ T ∧ IsIntegralBinet Γ τ T := by
  have hInv := isInvertibleBasisSubmatrix_of_isBase hrank hBase
  refine ⟨hInv, ?_⟩
  by_cases hH : Γ.HasHalfedge
  · exact isIntegralBinet_of_all_isHalfedgeTree hInv
      (all_isHalfedgeTree_of_connected_basis Γ τ hInv hconnT (hH_T hH))
  · exact isIntegralBinet_of_connected_no_halfedge hInv hH hconnT

/-- When `Γ` is connected, full rank, and contains a halfedge, `minPseudoForestCompCount Γ
Finset.univ = 0`. -/
theorem minPseudoForestCompCount_univ_eq_zero_of_hasHalfedge {V E : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] (Γ : SignedBidirectedGraph V E)
    [IsLooplessLinks Γ] (τ : E → Bool) (hconn : Γ.toLinkGraph.Connected)
    (hrank : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V)
    (hH : Γ.HasHalfedge) :
    minPseudoForestCompCount Γ Finset.univ = 0 := by
  classical
  obtain ⟨T, hInv, hconnT, hH_T, _⟩ := exists_connected_isIntegralBinet Γ τ hconn hrank
  let T_fin : Finset E := (Set.toFinite T).toFinset
  have hTc : (T_fin : Set E) = T := Set.Finite.coe_toFinset _
  have hBase : Γ.signedMatroid.IsBase (T_fin : Set E) := by
    rw [hTc]; exact (isInvertibleBasisSubmatrix_iff_isBase Γ τ hrank T).mp hInv
  have hle := minPseudoForestCompCount_le_of_isBase Γ (Finset.subset_univ T_fin) hBase
  have hzero : (Γ.restrictEdges (T_fin : Set E)).pseudoTreeCompCount +
      (Γ.restrictEdges (T_fin : Set E)).loopTreeCompCount = 0 := by
    rw [hTc]
    exact pseudo_add_loop_eq_zero_of_all_isHalfedgeTree Γ
      (all_isHalfedgeTree_of_connected_basis Γ τ hInv hconnT (hH_T hH))
  omega

/-- When `Γ` is connected, full rank, and contains no halfedges, `minPseudoForestCompCount Γ
Finset.univ = 1`. -/
theorem minPseudoForestCompCount_univ_eq_one_of_not_hasHalfedge {V E : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] (Γ : SignedBidirectedGraph V E)
    [IsLooplessLinks Γ] (τ : E → Bool) (hconn : Γ.toLinkGraph.Connected)
    (hrank : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V)
    (hnoH : ¬ Γ.HasHalfedge) :
    minPseudoForestCompCount Γ Finset.univ = 1 := by
  classical
  obtain ⟨T, hInv, hconnT, _, _⟩ := exists_connected_isIntegralBinet Γ τ hconn hrank
  let T_fin : Finset E := (Set.toFinite T).toFinset
  have hTc : (T_fin : Set E) = T := Set.Finite.coe_toFinset _
  have hBase : Γ.signedMatroid.IsBase (T_fin : Set E) := by
    rw [hTc]; exact (isInvertibleBasisSubmatrix_iff_isBase Γ τ hrank T).mp hInv
  have hle := minPseudoForestCompCount_le_of_isBase Γ (Finset.subset_univ T_fin) hBase
  have hone : (Γ.restrictEdges (T_fin : Set E)).pseudoTreeCompCount +
      (Γ.restrictEdges (T_fin : Set E)).loopTreeCompCount = 1 := by
    rw [hTc]
    exact pseudo_add_loop_eq_one_of_connected_no_halfedge Γ τ hInv hconnT hnoH
  have hsp : (Finset.univ : Finset E) ∈ signedSpanningSubsets Γ := by
    rw [mem_signedSpanningSubsets_iff, Finset.coe_univ]
    exact Γ.signedMatroid.ground_spanning
  have hge := one_le_minPseudoForestCompCount_of_not_hasHalfedge Γ τ hconn hrank hnoH hsp
  omega

end SpanningAndComponents

/-! ### 2. Corollary: Dual Independence and Minor-GCD Duality
(`arXiv:2409.15227v2`, lines 1204–1210) -/

section SignedDualMinorGcdCorollary

private lemma map_indepColSubsets_signedDualMatrix_iff {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (hInt : IsIntegralBinet Γ τ T)
    (eTc : (Tᶜ : Set E) ≃ Fin (Fintype.card E - Fintype.card V))
    (eE : E ≃ Fin (Fintype.card E)) (J : Finset E) :
    J.map eE.toEmbedding ∈ ((signedDualMatrix hInt).reindex eTc eE).indepColSubsets ↔
      LinearIndependent ℝ
        (fun j : J ↦ fun r : (Tᶜ : Set E) ↦ (signedDualMatrix hInt r j.1 : ℝ)) := by
  classical
  rw [Matrix.mem_indepColSubsets_iff]
  let g : ↥(J.map eE.toEmbedding) ≃ (J : Set E) :=
    { toFun := fun k ↦ ⟨eE.symm k.1, by
        obtain ⟨a, ha, haeq⟩ := Finset.mem_map.mp k.2
        simpa [← haeq] using ha⟩
      invFun := fun a ↦ ⟨eE a.1, Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩
      left_inv := fun k ↦ Subtype.ext (eE.apply_symm_apply k.1)
      right_inv := fun a ↦ Subtype.ext (eE.symm_apply_apply a.1) }
  let L : ((Tᶜ : Set E) → ℝ) ≃ₗ[ℝ] (Fin (Fintype.card E - Fintype.card V) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ eTc.symm
  have hcomp : (fun k : ↥(J.map eE.toEmbedding) ↦
        fun i : Fin (Fintype.card E - Fintype.card V) ↦
          (((signedDualMatrix hInt).reindex eTc eE) i k.1 : ℝ)) =
      (L.toLinearMap ∘
        fun j : J ↦ fun r : (Tᶜ : Set E) ↦ (signedDualMatrix hInt r j.1 : ℝ)) ∘ g := by
    ext k i
    simp [L, g, Matrix.reindex_apply]
  rw [hcomp, linearIndependent_equiv g, L.toLinearMap.linearIndependent_iff L.ker]

private lemma sdiff_map_equiv {E : Type*} [Fintype E] [DecidableEq E]
    (eE : E ≃ Fin (Fintype.card E)) (J : Finset E) :
    Finset.univ \ J.map eE.toEmbedding = (Finset.univ \ J).map eE.toEmbedding := by
  ext k
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun h ↦ ⟨eE.symm k, fun hmem ↦ h ⟨eE.symm k, hmem, eE.apply_symm_apply k⟩,
      eE.apply_symm_apply k⟩,
    fun ⟨a, ha, hka⟩ ⟨b, hb, hkb⟩ ↦ ha (eE.injective (hka.trans hkb.symm) ▸ hb)⟩

/-- **Dual Column Independence Corollary** (`arXiv:2409.15227v2`, lines 1204–1206): columns `J`
of `(signedDualMatrix hInt)` are `ℝ`-linearly independent if and only if the complement
`Finset.univ \ J` is spanning in `Γ.signedMatroid`. -/
theorem linearIndependent_cols_signedDualMatrix_iff {V E : Type*} [Finite V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} [IsLooplessLinks Γ]
    {τ : E → Bool} {T : Set E} (hInv : IsInvertibleBasisSubmatrix Γ τ T)
    (hInt : IsIntegralBinet Γ τ T) (J : Finset E) :
    LinearIndependent ℝ
        (fun j : J ↦ fun r : (Tᶜ : Set E) ↦ (signedDualMatrix hInt r j.1 : ℝ)) ↔
      (Finset.univ \ J) ∈ signedSpanningSubsets Γ := by
  classical
  let _ := Fintype.ofFinite V
  let eV := Fintype.equivFin V
  let eE := Fintype.equivFin E
  let _ : Fintype (Tᶜ : Set E) := Fintype.ofFinite _
  let eTc := Fintype.equivFinOfCardEq hInv.card_compl_eq
  have hD := isLatticeGaleDual_signedDualMatrix_transpose hInv hInt eV eE eTc
  have hDT : ((signedDualMatrix hInt)ᵀ.submatrix eE.symm eTc.symm)ᵀ =
      (signedDualMatrix hInt).reindex eTc eE := rfl
  rw [← map_indepColSubsets_signedDualMatrix_iff hInt eTc eE J, ← hDT,
    mem_indepColSubsets_transpose_iff hD, sdiff_map_equiv]
  exact map_spanningColSubsets_incidenceMatrix Γ τ hInv.incidenceMatrix_rank_eq eV eE _

private lemma submatrixMinorGcd_signedDualMatrix_aux {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {Γ : SignedBidirectedGraph V E}
    {τ : E → Bool} {T : Set E} (hInv : IsInvertibleBasisSubmatrix Γ τ T)
    (hInt : IsIntegralBinet Γ τ T) (eV : V ≃ Fin (Fintype.card V))
    (eE : E ≃ Fin (Fintype.card E))
    (eTc : (Tᶜ : Set E) ≃ Fin (Fintype.card E - Fintype.card V)) {J : Finset E}
    (hJ : LinearIndependent ℝ
      (fun j : J ↦ fun r : (Tᶜ : Set E) ↦ (signedDualMatrix hInt r j.1 : ℝ))) :
    ((signedDualMatrix hInt).reindex eTc eE).submatrixMinorGcd (J.map eE.toEmbedding) *
        ((Γ.incidenceMatrix τ).reindex eV eE).minorGcd.natAbs =
      spanningMinorGcd ((Γ.incidenceMatrix τ).reindex eV eE)
        ((Finset.univ \ J).map eE.toEmbedding) ∧
      0 < ((Γ.incidenceMatrix τ).reindex eV eE).minorGcd.natAbs := by
  have hD := isLatticeGaleDual_signedDualMatrix_transpose hInv hInt eV eE eTc
  have hrank : (((Γ.incidenceMatrix τ).submatrix eV.symm eE.symm).map
      (Int.cast : ℤ → ℝ)).rank = Fintype.card V := by
    have hmap : ((Γ.incidenceMatrix τ).submatrix eV.symm eE.symm).map (Int.cast : ℤ → ℝ) =
        ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).submatrix eV.symm eE.symm := rfl
    rw [hmap, Matrix.rank_submatrix]
    exact hInv.incidenceMatrix_rank_eq
  have hJ_fin : J.map eE.toEmbedding ∈ ((signedDualMatrix hInt).reindex eTc eE).indepColSubsets :=
    (map_indepColSubsets_signedDualMatrix_iff hInt eTc eE J).mpr hJ
  rw [Matrix.mem_indepColSubsets_iff] at hJ_fin
  have hDT : ((signedDualMatrix hInt)ᵀ.submatrix eE.symm eTc.symm)ᵀ =
      (signedDualMatrix hInt).reindex eTc eE := rfl
  have hmul := submatrixMinorGcd_dual_mul hrank hD
    (show LinearIndependent ℝ (fun i : ↥(J.map eE.toEmbedding) ↦
      (((signedDualMatrix hInt)ᵀ.submatrix eE.symm eTc.symm).map (Int.cast : ℤ → ℝ)).row i.1) from
      hJ_fin)
  rw [hDT, sdiff_map_equiv] at hmul
  have hpos : 0 < ((Γ.incidenceMatrix τ).reindex eV eE).minorGcd.natAbs := by
    have hrow : LinearIndependent ℤ ((Γ.incidenceMatrix τ).reindex eV eE).row := by
      have hmap : ((Γ.incidenceMatrix τ).reindex eV eE).map (algebraMap ℤ ℝ) =
          ((Γ.incidenceMatrix τ).submatrix eV.symm eE.symm).map (Int.cast : ℤ → ℝ) := rfl
      rw [← Matrix.linearIndependent_map_algebraMap_row_iff (S := ℝ)]
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
        ← Matrix.rank_eq_finrank_span_row, hmap, hrank, Fintype.card_fin]
    exact Int.natAbs_pos.mpr (Matrix.minorGcd_ne_zero_iff.mpr hrow)
  exact ⟨hmul, hpos⟩

/-- **Multiplicative Minor-GCD Duality Corollary** (`arXiv:2409.15227v2`, lines 1206–1209):
for any linearly independent column subset `J` of `signedDualMatrix hInt`,
`g(J) * g(A_Γ) = g(S)` where `S = E \ J`. -/
theorem submatrixMinorGcd_signedDualMatrix_mul {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {Γ : SignedBidirectedGraph V E}
    {τ : E → Bool} {T : Set E} (hInv : IsInvertibleBasisSubmatrix Γ τ T)
    (hInt : IsIntegralBinet Γ τ T) (eV : V ≃ Fin (Fintype.card V))
    (eE : E ≃ Fin (Fintype.card E))
    (eTc : (Tᶜ : Set E) ≃ Fin (Fintype.card E - Fintype.card V)) {J : Finset E}
    (hJ : LinearIndependent ℝ
      (fun j : J ↦ fun r : (Tᶜ : Set E) ↦ (signedDualMatrix hInt r j.1 : ℝ))) :
    ((signedDualMatrix hInt).reindex eTc eE).submatrixMinorGcd (J.map eE.toEmbedding) *
        ((Γ.incidenceMatrix τ).reindex eV eE).minorGcd.natAbs =
      spanningMinorGcd ((Γ.incidenceMatrix τ).reindex eV eE)
        ((Finset.univ \ J).map eE.toEmbedding) :=
  (submatrixMinorGcd_signedDualMatrix_aux hInv hInt eV eE eTc hJ).1

/-- **Natural-number division Minor-GCD Duality Corollary** (`arXiv:2409.15227v2`,
equation (1208)): `g(J) = g(S) / g(A_Γ)`. -/
theorem submatrixMinorGcd_signedDualMatrix_eq_nat_div {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {Γ : SignedBidirectedGraph V E}
    {τ : E → Bool} {T : Set E} (hInv : IsInvertibleBasisSubmatrix Γ τ T)
    (hInt : IsIntegralBinet Γ τ T) (eV : V ≃ Fin (Fintype.card V))
    (eE : E ≃ Fin (Fintype.card E))
    (eTc : (Tᶜ : Set E) ≃ Fin (Fintype.card E - Fintype.card V)) {J : Finset E}
    (hJ : LinearIndependent ℝ
      (fun j : J ↦ fun r : (Tᶜ : Set E) ↦ (signedDualMatrix hInt r j.1 : ℝ))) :
    ((signedDualMatrix hInt).reindex eTc eE).submatrixMinorGcd (J.map eE.toEmbedding) =
      spanningMinorGcd ((Γ.incidenceMatrix τ).reindex eV eE)
          ((Finset.univ \ J).map eE.toEmbedding) /
        ((Γ.incidenceMatrix τ).reindex eV eE).minorGcd.natAbs := by
  obtain ⟨hmul, hpos⟩ := submatrixMinorGcd_signedDualMatrix_aux hInv hInt eV eE eTc hJ
  exact Nat.eq_div_of_mul_eq_left hpos.ne' hmul

/-- **Rational division Minor-GCD Duality Corollary** (`arXiv:2409.15227v2`, equation (1208)):
`(g(J) : ℚ) = (g(S) : ℚ) / (g(A_Γ) : ℚ)`. -/
theorem submatrixMinorGcd_signedDualMatrix_eq_div {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {Γ : SignedBidirectedGraph V E}
    {τ : E → Bool} {T : Set E} (hInv : IsInvertibleBasisSubmatrix Γ τ T)
    (hInt : IsIntegralBinet Γ τ T) (eV : V ≃ Fin (Fintype.card V))
    (eE : E ≃ Fin (Fintype.card E))
    (eTc : (Tᶜ : Set E) ≃ Fin (Fintype.card E - Fintype.card V)) {J : Finset E}
    (hJ : LinearIndependent ℝ
      (fun j : J ↦ fun r : (Tᶜ : Set E) ↦ (signedDualMatrix hInt r j.1 : ℝ))) :
    (((signedDualMatrix hInt).reindex eTc eE).submatrixMinorGcd (J.map eE.toEmbedding) : ℚ) =
      (spanningMinorGcd ((Γ.incidenceMatrix τ).reindex eV eE)
          ((Finset.univ \ J).map eE.toEmbedding) : ℚ) /
        (((Γ.incidenceMatrix τ).reindex eV eE).minorGcd.natAbs : ℚ) := by
  obtain ⟨hmul, hpos⟩ := submatrixMinorGcd_signedDualMatrix_aux hInv hInt eV eE eTc hJ
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hpos.ne')]
  exact_mod_cast hmul

end SignedDualMinorGcdCorollary

/-! ### 3. Lemma 6.5 and Full-Graph Minor-GCD Dichotomy -/

section SpanningMinorGcdLemma

private lemma square_minorGcd_transpose_eq_natAbs_det' {V F : Type*} [Fintype V] [DecidableEq V]
    [Fintype F] [DecidableEq F] (M : Matrix V F ℤ) (e : V ≃ F) :
    Mᵀ.minorGcd.natAbs = (M.submatrix id e).det.natAbs := by
  let M_sq : Matrix V V ℤ := M.submatrix id e
  have hdvd1 : Mᵀ.minorGcd ∣ M_sq.det := by
    have h0 := Matrix.minorGcd_dvd Mᵀ e.symm.toEmbedding
    have hsub : Mᵀ.submatrix id e.symm.toEmbedding = (M_sqᵀ).submatrix e.symm e.symm := by
      ext f₁ f₂; simp [M_sq]
    rwa [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_transpose] at h0
  have hdvd2 : M_sq.det ∣ Mᵀ.minorGcd := by
    rw [Matrix.dvd_minorGcd_iff]; intro f
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨f.injective, by rw [Fintype.card_congr e]⟩
    let g : F ≃ V := Equiv.ofBijective f hbij
    let σ : Equiv.Perm V := e.trans g
    have hsub : Mᵀ.submatrix id f = (M_sqᵀ.submatrix id σ).submatrix e.symm e.symm := by
      ext f₁ f₂
      change M (f f₂) f₁ = M_sqᵀ (e.symm f₁) (σ (e.symm f₂))
      simp [M_sq, σ, g]
    rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute', Matrix.det_transpose]
    exact ⟨(σ.sign : ℤ), mul_comm _ _⟩
  exact Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hdvd1) (Int.natAbs_dvd_natAbs.mpr hdvd2)

private lemma natAbs_det_submatrix_isBase {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool)
    (hrank : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V)
    {F : Finset E} (hBase : Γ.signedMatroid.IsBase (F : Set E)) (e : V ≃ F) :
    ((Γ.incidenceMatrix τ).submatrix id (fun v ↦ (e v).1)).det.natAbs =
      2 ^ ((Γ.restrictEdges (F : Set E)).pseudoTreeCompCount +
        (Γ.restrictEdges (F : Set E)).loopTreeCompCount) := by
  classical
  have hInv := isInvertibleBasisSubmatrix_of_isBase hrank hBase
  obtain ⟨hPF, _⟩ := isSignedPseudoForest_and_no_tree_of_isInvertible Γ τ hInv
  have hmg := (Γ.pseudoForest_minorGcd_natAbs F hPF τ).1
  have hsub : (basisIncidenceMatrix Γ τ (F : Set E))ᵀ =
      ((Γ.restrictEdges (F : Set E)).incidenceMatrix (fun a ↦ τ a.1))ᵀ := by
    ext t v
    simp only [Matrix.transpose_apply, SignedBidirectedGraph.incidenceMatrix_apply,
      basisIncidenceMatrix_apply]
    cases h : Γ.edge t.1
    · rw [SignedBidirectedGraph.incidenceCol_posLink _ _ h,
        SignedBidirectedGraph.incidenceCol_posLink _ _ (Γ.restrictEdges_edge _ _ ▸ h)]
    · rw [SignedBidirectedGraph.incidenceCol_negLink _ _ h,
        SignedBidirectedGraph.incidenceCol_negLink _ _ (Γ.restrictEdges_edge _ _ ▸ h)]
    · rw [SignedBidirectedGraph.incidenceCol_negLoop _ _ h,
        SignedBidirectedGraph.incidenceCol_negLoop _ _ (Γ.restrictEdges_edge _ _ ▸ h)]
    · rw [SignedBidirectedGraph.incidenceCol_halfedge _ _ h,
        SignedBidirectedGraph.incidenceCol_halfedge _ _ (Γ.restrictEdges_edge _ _ ▸ h)]
  have hmat : (basisIncidenceMatrix Γ τ (F : Set E)).submatrix id e =
      (Γ.incidenceMatrix τ).submatrix id (fun v ↦ (e v).1) := by
    ext u v; simp [basisIncidenceMatrix_apply]
  rw [← hsub, square_minorGcd_transpose_eq_natAbs_det' (basisIncidenceMatrix Γ τ (F : Set E)) e,
    hmat] at hmg
  exact hmg

private lemma spanningMinorGcd_incidenceMatrix_eq_matrix {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (Γ : SignedBidirectedGraph V E) (τ : E → Bool)
    (eV : V ≃ Fin (Fintype.card V)) (eE : E ≃ Fin (Fintype.card E)) (S : Finset E) :
    spanningMinorGcd ((Γ.incidenceMatrix τ).reindex eV eE) (S.map eE.toEmbedding) =
      ((Γ.incidenceMatrix τ).submatrix id (Subtype.val : S → E)).minorGcd.natAbs := by
  classical
  rw [spanningMinorGcd_def]
  let g : S ≃ ↥(S.map eE.toEmbedding) :=
    { toFun := fun a ↦ ⟨eE a.1, Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩
      invFun := fun j ↦ ⟨eE.symm j.1, by
        obtain ⟨a, ha, haeq⟩ := Finset.mem_map.mp j.2
        simpa [← haeq] using ha⟩
      left_inv := fun a ↦ Subtype.ext (eE.symm_apply_apply a.1)
      right_inv := fun j ↦ Subtype.ext (eE.apply_symm_apply j.1) }
  have hsub : ((Γ.incidenceMatrix τ).submatrix id (Subtype.val : S → E)) =
      (((Γ.incidenceMatrix τ).reindex eV eE).submatrix id
        (Subtype.val : ↥(S.map eE.toEmbedding) → Fin (Fintype.card E))).submatrix eV g := by
    ext v a
    simp [Matrix.submatrix_apply, Matrix.reindex_apply, g]
  rw [hsub, Matrix.minorGcd_submatrix_equiv]

/-- **Lemma 6.5** (`\label{lem:gofSforsignedgraphs}`, `arXiv:2409.15227v2`, lines 1218–1230):
for any spanning set `S ∈ signedSpanningSubsets Γ`, there exists a maximal signed pseudo-forest
(base) `F ⊆ S` minimizing `pc(F) + lc(F)` such that
`g(A_{Γ|_S}) = g(A_{Γ|_F}) = 2 ^ (pc(F) + lc(F)) = 2 ^ minPseudoForestCompCount Γ S`. -/
theorem spanningMinorGcd_incidenceMatrix_eq_exists_isBase {V E : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) (hrank : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V)
    (eV : V ≃ Fin (Fintype.card V)) (eE : E ≃ Fin (Fintype.card E))
    {S : Finset E} (hS : S ∈ signedSpanningSubsets Γ) :
    ∃ F : Finset E, F ⊆ S ∧ Γ.signedMatroid.IsBase (F : Set E) ∧
      (Γ.restrictEdges (F : Set E)).pseudoTreeCompCount +
        (Γ.restrictEdges (F : Set E)).loopTreeCompCount = minPseudoForestCompCount Γ S ∧
      spanningMinorGcd ((Γ.incidenceMatrix τ).reindex eV eE) (S.map eE.toEmbedding) =
        spanningMinorGcd ((Γ.incidenceMatrix τ).reindex eV eE) (F.map eE.toEmbedding) ∧
      spanningMinorGcd ((Γ.incidenceMatrix τ).reindex eV eE) (S.map eE.toEmbedding) =
        2 ^ minPseudoForestCompCount Γ S := by
  classical
  obtain ⟨F₀, hF₀S, hF₀_base, hF₀_min⟩ := exists_isBase_minPseudoForestCompCount Γ hS
  let k_min := minPseudoForestCompCount Γ S
  let M_S : Matrix V S ℤ := (Γ.incidenceMatrix τ).submatrix id (Subtype.val : S → E)
  have hS_eq := spanningMinorGcd_incidenceMatrix_eq_matrix Γ τ eV eE S
  have hF₀_eq := spanningMinorGcd_incidenceMatrix_eq_matrix Γ τ eV eE F₀
  have hInv₀ := isInvertibleBasisSubmatrix_of_isBase hrank hF₀_base
  have hcard₀ : Fintype.card V = Fintype.card F₀ := by
    have hce := hInv₀.card_eq
    simpa [Fintype.card_coe] using hce.symm
  let e₀ : V ≃ F₀ := Fintype.equivOfCardEq hcard₀
  let f₀ : V ↪ S :=
    ⟨fun v ↦ ⟨(e₀ v).1, hF₀S (e₀ v).2⟩, fun u v h ↦
      e₀.injective (Subtype.ext (congrArg (fun x : S ↦ x.1) h))⟩
  have hdet₀ : (M_S.submatrix id f₀).det.natAbs = 2 ^ k_min := by
    have heq : M_S.submatrix id f₀ =
        (Γ.incidenceMatrix τ).submatrix id (fun v ↦ (e₀ v).1) := rfl
    rw [heq, natAbs_det_submatrix_isBase Γ τ hrank hF₀_base e₀, hF₀_min]
  have hdvd_left : M_S.minorGcd.natAbs ∣ 2 ^ k_min := by
    rw [← hdet₀]
    exact Int.natAbs_dvd_natAbs.mpr (Matrix.minorGcd_dvd M_S f₀)
  have hdvd_right : 2 ^ k_min ∣ M_S.minorGcd.natAbs := by
    have hz : ((2 : ℤ) ^ k_min) ∣ M_S.minorGcd := by
      rw [Matrix.dvd_minorGcd_iff]
      intro f
      by_cases hdet : (M_S.submatrix id f).det = 0
      · rw [hdet]; exact dvd_zero _
      · let F : Finset E := Finset.univ.image fun v ↦ (f v).1
        have hf_val_inj : Function.Injective (fun v ↦ (f v).1) :=
          fun u v h ↦ f.injective (Subtype.ext h)
        let e : V ≃ F :=
          { toFun := fun v ↦ ⟨(f v).1, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
            invFun := fun x ↦ (Finset.mem_image.mp x.2).choose
            left_inv := fun v ↦ by
              have hspec := (Finset.mem_image.mp
                (Finset.mem_image_of_mem (fun v ↦ (f v).1) (Finset.mem_univ v))).choose_spec.2
              exact hf_val_inj hspec
            right_inv := fun x ↦ Subtype.ext (Finset.mem_image.mp x.2).choose_spec.2 }
        have hsub_F : (Γ.incidenceMatrix τ).submatrix id (fun v ↦ (e v).1) =
            M_S.submatrix id f := rfl
        have hdetR : (((basisIncidenceMatrix Γ τ (F : Set E)).map (Int.cast : ℤ → ℝ)).submatrix
            id e).det ≠ 0 := by
          have hmap : ((basisIncidenceMatrix Γ τ (F : Set E)).map (Int.cast : ℤ → ℝ)).submatrix
              id e = (Int.castRingHom ℝ).mapMatrix (M_S.submatrix id f) := by
            ext u v; simp [basisIncidenceMatrix_apply, M_S, e]
          rw [hmap, ← RingHom.map_det (Int.castRingHom ℝ)]
          exact Int.cast_ne_zero.mpr hdet
        have hli : LinearIndependent ℝ
            ((basisIncidenceMatrix Γ τ (F : Set E)).map (Int.cast : ℤ → ℝ)).col := by
          let B_sq := ((basisIncidenceMatrix Γ τ (F : Set E)).map
            (Int.cast : ℤ → ℝ)).submatrix id e
          have hrk : B_sq.rank = Fintype.card V := Matrix.rank_of_det_ne_zero hdetR
          have hli_sq : LinearIndependent ℝ B_sq.col := by
            rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
              ← Matrix.rank_eq_finrank_span_cols, hrk]
          have hcol_eq : B_sq.col =
              ((basisIncidenceMatrix Γ τ (F : Set E)).map (Int.cast : ℤ → ℝ)).col ∘ e := rfl
          rwa [hcol_eq, linearIndependent_equiv e] at hli_sq
        have hcardF : Fintype.card (F : Set E) = Fintype.card V :=
          (Fintype.card_congr e).symm
        have hInvF : IsInvertibleBasisSubmatrix Γ τ (F : Set E) :=
          (isInvertibleBasisSubmatrix_iff Γ τ (F : Set E)).mpr ⟨hcardF, hli⟩
        have hBaseF : Γ.signedMatroid.IsBase (F : Set E) :=
          (isInvertibleBasisSubmatrix_iff_isBase Γ τ hrank (F : Set E)).mp hInvF
        have hFS : F ⊆ S := fun x hx ↦ by
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
          exact (f v).2
        have hmin_le : k_min ≤ (Γ.restrictEdges (F : Set E)).pseudoTreeCompCount +
            (Γ.restrictEdges (F : Set E)).loopTreeCompCount :=
          minPseudoForestCompCount_le_of_isBase Γ hFS hBaseF
        have hdetF : (M_S.submatrix id f).det.natAbs =
            2 ^ ((Γ.restrictEdges (F : Set E)).pseudoTreeCompCount +
              (Γ.restrictEdges (F : Set E)).loopTreeCompCount) := by
          rw [← hsub_F]
          exact natAbs_det_submatrix_isBase Γ τ hrank hBaseF e
        have hpow : 2 ^ k_min ∣ (M_S.submatrix id f).det.natAbs := by
          rw [hdetF]; exact Nat.pow_dvd_pow 2 hmin_le
        exact_mod_cast Int.ofNat_dvd_left.mpr hpow
    exact Int.ofNat_dvd_left.mp hz
  have hS_val : spanningMinorGcd ((Γ.incidenceMatrix τ).reindex eV eE) (S.map eE.toEmbedding) =
      2 ^ k_min := by
    rw [hS_eq]
    exact Nat.dvd_antisymm hdvd_left hdvd_right
  have hF₀_val :
      spanningMinorGcd ((Γ.incidenceMatrix τ).reindex eV eE) (F₀.map eE.toEmbedding) =
        2 ^ k_min := by
    let M₀ : Matrix V F₀ ℤ := (Γ.incidenceMatrix τ).submatrix id Subtype.val
    rw [hF₀_eq, show M₀.minorGcd.natAbs = M₀ᵀ.minorGcd.natAbs from
        congrArg Int.natAbs (minorGcd_transpose hcard₀ M₀).symm,
      square_minorGcd_transpose_eq_natAbs_det' M₀ e₀]
    change ((Γ.incidenceMatrix τ).submatrix id (fun v ↦ (e₀ v).1)).det.natAbs = 2 ^ k_min
    rw [natAbs_det_submatrix_isBase Γ τ hrank hF₀_base e₀, hF₀_min]
  exact ⟨F₀, hF₀S, hF₀_base, hF₀_min, hS_val.trans hF₀_val.symm, hS_val⟩

/-- Direct formula for `spanningMinorGcd` on any spanning set `S ∈ signedSpanningSubsets Γ`
(Lemma `\label{lem:gofSforsignedgraphs}`). -/
theorem spanningMinorGcd_incidenceMatrix_eq {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool)
    (hrank : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V)
    (eV : V ≃ Fin (Fintype.card V)) (eE : E ≃ Fin (Fintype.card E))
    {S : Finset E} (hS : S ∈ signedSpanningSubsets Γ) :
    spanningMinorGcd ((Γ.incidenceMatrix τ).reindex eV eE) (S.map eE.toEmbedding) =
      2 ^ minPseudoForestCompCount Γ S := by
  obtain ⟨_, _, _, _, _, h⟩ :=
    spanningMinorGcd_incidenceMatrix_eq_exists_isBase Γ τ hrank eV eE hS
  exact h

private lemma minorGcd_incidenceMatrix_eq_ite {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) (hconn : Γ.toLinkGraph.Connected)
    (hrank : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V)
    (eV : V ≃ Fin (Fintype.card V)) (eE : E ≃ Fin (Fintype.card E)) :
    ((Γ.incidenceMatrix τ).reindex eV eE).minorGcd.natAbs =
      @ite ℕ Γ.HasHalfedge (Classical.propDecidable _) 1 2 := by
  classical
  have huniv : (Finset.univ : Finset E).map eE.toEmbedding = Finset.univ := by
    ext k; simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
    exact ⟨eE.symm k, eE.apply_symm_apply k⟩
  have hsp : (Finset.univ : Finset E) ∈ signedSpanningSubsets Γ := by
    rw [mem_signedSpanningSubsets_iff, Finset.coe_univ]
    exact Γ.signedMatroid.ground_spanning
  have hgcd : ((Γ.incidenceMatrix τ).reindex eV eE).minorGcd.natAbs =
      2 ^ minPseudoForestCompCount Γ Finset.univ := by
    rw [← spanningMinorGcd_univ, ← huniv]
    exact spanningMinorGcd_incidenceMatrix_eq Γ τ hrank eV eE hsp
  rw [hgcd]
  by_cases hH : Γ.HasHalfedge
  · simp [hH, minPseudoForestCompCount_univ_eq_zero_of_hasHalfedge Γ τ hconn hrank hH]
  · simp [hH, minPseudoForestCompCount_univ_eq_one_of_not_hasHalfedge Γ τ hconn hrank hH]

/-- For a connected full-rank signed graph `Γ`, `g(A_Γ) = 1` if and only if `Γ` contains a
halfedge (`arXiv:2409.15227v2`, lines 1242–1244). -/
theorem minorGcd_incidenceMatrix_eq_one_iff_hasHalfedge {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) (hconn : Γ.toLinkGraph.Connected)
    (hrank : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V)
    (eV : V ≃ Fin (Fintype.card V)) (eE : E ≃ Fin (Fintype.card E)) :
    ((Γ.incidenceMatrix τ).reindex eV eE).minorGcd.natAbs = 1 ↔ Γ.HasHalfedge := by
  rw [minorGcd_incidenceMatrix_eq_ite Γ τ hconn hrank eV eE]
  by_cases hH : Γ.HasHalfedge <;> simp [hH]

/-- For a connected full-rank signed graph `Γ`, `g(A_Γ) = 2` if and only if `Γ` contains no
halfedges (`arXiv:2409.15227v2`, line 1244). -/
theorem minorGcd_incidenceMatrix_eq_two_iff_not_hasHalfedge {V E : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) (hconn : Γ.toLinkGraph.Connected)
    (hrank : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V)
    (eV : V ≃ Fin (Fintype.card V)) (eE : E ≃ Fin (Fintype.card E)) :
    ((Γ.incidenceMatrix τ).reindex eV eE).minorGcd.natAbs = 2 ↔ ¬ Γ.HasHalfedge := by
  rw [minorGcd_incidenceMatrix_eq_ite Γ τ hconn hrank eV eE]
  by_cases hH : Γ.HasHalfedge <;> simp [hH]

end SpanningMinorGcdLemma

/-! ### 4. Theorem 6.3: Ehrhart Polynomial of Signed
Tocyclotopes -/

section SignedTocyclotopeEhrhart

private lemma ehrCount_signedTocyclotope_eq_sum_spanning {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) {T : Set E}
    (hrank : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V)
    (hInv : IsInvertibleBasisSubmatrix Γ τ T) (hInt : IsIntegralBinet Γ τ T)
    (eV : V ≃ Fin (Fintype.card V)) (eE : E ≃ Fin (Fintype.card E)) (t : ℕ) :
    LatticePolytope.ehrCount (signedTocyclotope hInt) t =
      ∑ S ∈ signedSpanningSubsets Γ,
        (2 ^ minPseudoForestCompCount Γ S /
          ((Γ.incidenceMatrix τ).reindex eV eE).minorGcd.natAbs) *
          t ^ (Fintype.card E - S.card) := by
  classical
  let _ : Fintype (Tᶜ : Set E) := Fintype.ofFinite _
  let eTc := Fintype.equivFinOfCardEq hInv.card_compl_eq
  let A_fin := (Γ.incidenceMatrix τ).reindex eV eE
  let D_fin := (signedDualMatrix hInt)ᵀ.submatrix eE.symm eTc.symm
  have hD := isLatticeGaleDual_signedDualMatrix_transpose hInv hInt eV eE eTc
  have hrank_fin : (A_fin.map (Int.cast : ℤ → ℝ)).rank = Fintype.card V := by
    have hmap : A_fin.map (Int.cast : ℤ → ℝ) =
        ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).submatrix eV.symm eE.symm := rfl
    rwa [hmap, Matrix.rank_submatrix]
  have hehr_D : LatticePolytope.ehrCount (signedTocyclotope hInt) t =
      LatticePolytope.ehrCount (Matrix.zonotope (D_finᵀ.map (Int.cast : ℤ → ℝ))) t := by
    simpa [D_fin] using ehrCount_signedTocyclotope_eq_ehrCount_submatrix hInt eE eTc t
  rw [hehr_D, ehrCount_latticeGaleZonotope hrank_fin hD t]
  refine (Finset.sum_bij (fun S _ ↦ S.map eE.toEmbedding) ?_ ?_ ?_ ?_).symm
  · intro S hS
    exact (map_spanningColSubsets_incidenceMatrix Γ τ hrank eV eE S).mpr hS
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective eE.toEmbedding h
  · intro S_fin hS_fin
    refine ⟨S_fin.image eE.symm, ?_, ?_⟩
    · have heq : (S_fin.image eE.symm).map eE.toEmbedding = S_fin := by
        ext k
        simp only [Finset.mem_map, Finset.mem_image, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨a, ⟨k', hk', ha⟩, hk⟩ ↦ (hk ▸ ha ▸ eE.apply_symm_apply k') ▸ hk',
          fun hk ↦ ⟨eE.symm k, ⟨k, hk, rfl⟩, eE.apply_symm_apply k⟩⟩
      rwa [← map_spanningColSubsets_incidenceMatrix Γ τ hrank eV eE, heq]
    · ext k
      simp only [Finset.mem_map, Finset.mem_image, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨a, ⟨k', hk', ha⟩, hk⟩ ↦ (hk ▸ ha ▸ eE.apply_symm_apply k') ▸ hk',
        fun hk ↦ ⟨eE.symm k, ⟨k, hk, rfl⟩, eE.apply_symm_apply k⟩⟩
  · intro S hS
    rw [spanningMinorGcd_incidenceMatrix_eq Γ τ hrank eV eE hS, Finset.card_map]

/-- **Theorem 6.3 (Halfedge Case)** (`\label{thm:signedtocyclotopeehr}`, `arXiv:2409.15227v2`,
lines 1180–1186): if `Γ` is connected of full rank, contains a halfedge, and `T` is a connected
basis containing a halfedge, then
$\mathrm{ehr}_{\mathcal{Z}([\mathbf{I} \mid -\mathbf{B}^T])}(t) =
\sum_S 2^{\mathrm{pc}(S) + \mathrm{lc}(S)}\, t^{m - |S|}$. -/
theorem ehrCount_signedTocyclotope_of_hasHalfedge {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) {T : Set E} (hconn : Γ.toLinkGraph.Connected)
    (hrank : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V)
    (hBase : Γ.signedMatroid.IsBase T) (hconnT : (Γ.restrictEdges T).toLinkGraph.Connected)
    (hH_T : ∃ e ∈ T, (Γ.edge e).isHalfedge = true) (t : ℕ) :
    let hInt : IsIntegralBinet Γ τ T :=
      (isIntegralBinet_of_connected_basis Γ τ hrank hBase hconnT fun _ ↦ hH_T).2
    LatticePolytope.ehrCount (signedTocyclotope hInt) t =
      ∑ S ∈ signedSpanningSubsets Γ,
        2 ^ minPseudoForestCompCount Γ S * t ^ (Fintype.card E - S.card) := by
  classical
  intro hInt
  have hInv := isInvertibleBasisSubmatrix_of_isBase hrank hBase
  let eV := Fintype.equivFin V
  let eE := Fintype.equivFin E
  obtain ⟨e_h, _, he_h⟩ := hH_T
  have hA1 : ((Γ.incidenceMatrix τ).reindex eV eE).minorGcd.natAbs = 1 :=
    (minorGcd_incidenceMatrix_eq_one_iff_hasHalfedge Γ τ hconn hrank eV eE).mpr ⟨e_h, he_h⟩
  rw [ehrCount_signedTocyclotope_eq_sum_spanning Γ τ hrank hInv hInt eV eE t, hA1]
  simp [Nat.div_one]

/-- **Theorem 6.3 (No-Halfedge Case)** (`\label{thm:signedtocyclotopeehr}`, `arXiv:2409.15227v2`,
lines 1180–1188): if `Γ` is connected of full rank without halfedges, and `T` is a connected
basis, then
$\mathrm{ehr}_{\mathcal{Z}([\mathbf{I} \mid -\mathbf{B}^T])}(t) =
\sum_S 2^{\mathrm{pc}(S) + \mathrm{lc}(S) - 1}\, t^{m - |S|}$. -/
theorem ehrCount_signedTocyclotope_of_not_hasHalfedge {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) {T : Set E} (hconn : Γ.toLinkGraph.Connected)
    (hrank : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V)
    (hnoH : ¬ Γ.HasHalfedge) (hBase : Γ.signedMatroid.IsBase T)
    (hconnT : (Γ.restrictEdges T).toLinkGraph.Connected) (t : ℕ) :
    let hInt : IsIntegralBinet Γ τ T :=
      (isIntegralBinet_of_connected_basis Γ τ hrank hBase hconnT fun h ↦ absurd h hnoH).2
    LatticePolytope.ehrCount (signedTocyclotope hInt) t =
      ∑ S ∈ signedSpanningSubsets Γ,
        2 ^ (minPseudoForestCompCount Γ S - 1) * t ^ (Fintype.card E - S.card) := by
  classical
  intro hInt
  have hInv := isInvertibleBasisSubmatrix_of_isBase hrank hBase
  let eV := Fintype.equivFin V
  let eE := Fintype.equivFin E
  have hA2 : ((Γ.incidenceMatrix τ).reindex eV eE).minorGcd.natAbs = 2 :=
    (minorGcd_incidenceMatrix_eq_two_iff_not_hasHalfedge Γ τ hconn hrank eV eE).mpr hnoH
  rw [ehrCount_signedTocyclotope_eq_sum_spanning Γ τ hrank hInv hInt eV eE t, hA2]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hge1 := one_le_minPseudoForestCompCount_of_not_hasHalfedge Γ τ hconn hrank hnoH hS
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hge1
  rw [hk, pow_succ', Nat.add_sub_cancel, Nat.mul_div_right _ (by decide)]

/-- **Theorem 6.3 (Ehrhart Polynomial of the Signed Tocyclotope)**
(`\label{thm:signedtocyclotopeehr}`, `arXiv:2409.15227v2`, lines 1180–1192): for any connected
full-rank signed bidirected graph `Γ` and any connected basis `T` (containing a halfedge if
`Γ.HasHalfedge`), the Ehrhart count at dilation `t` equals the piecewise combinatorial sum
over `signedSpanningSubsets Γ`. -/
theorem ehrCount_signedTocyclotope {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) {T : Set E} (hconn : Γ.toLinkGraph.Connected)
    (hrank : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V)
    (hBase : Γ.signedMatroid.IsBase T) (hconnT : (Γ.restrictEdges T).toLinkGraph.Connected)
    (hH_T : Γ.HasHalfedge → ∃ e ∈ T, (Γ.edge e).isHalfedge = true) (t : ℕ) :
    let hInt : IsIntegralBinet Γ τ T :=
      (isIntegralBinet_of_connected_basis Γ τ hrank hBase hconnT hH_T).2
    LatticePolytope.ehrCount (signedTocyclotope hInt) t =
      @ite ℕ Γ.HasHalfedge (Classical.propDecidable _)
        (∑ S ∈ signedSpanningSubsets Γ,
          2 ^ minPseudoForestCompCount Γ S * t ^ (Fintype.card E - S.card))
        (∑ S ∈ signedSpanningSubsets Γ,
          2 ^ (minPseudoForestCompCount Γ S - 1) * t ^ (Fintype.card E - S.card)) := by
  intro hInt
  by_cases hH : Γ.HasHalfedge
  · simp only [hH, ↓reduceIte]
    exact ehrCount_signedTocyclotope_of_hasHalfedge Γ τ hconn hrank hBase hconnT (hH_T hH) t
  · simp only [hH, ↓reduceIte]
    exact ehrCount_signedTocyclotope_of_not_hasHalfedge Γ τ hconn hrank hH hBase hconnT t

/-- The Ehrhart polynomial of the signed tocyclotope of `Γ` (`arXiv:2409.15227v2`, lines
1185–1190), independent of biorientation `τ` and basis choice `T`. -/
noncomputable def signedTocyclotopeEhrPoly {V E : Type*} [DecidableEq V] [Fintype E]
    (Γ : SignedBidirectedGraph V E) : ℝ[X] := by
  classical
  exact if Γ.HasHalfedge then
    ∑ S ∈ signedSpanningSubsets Γ,
      (2 ^ minPseudoForestCompCount Γ S : ℝ) • Polynomial.X ^ (Fintype.card E - S.card)
  else
    ∑ S ∈ signedSpanningSubsets Γ,
      (2 ^ (minPseudoForestCompCount Γ S - 1) : ℝ) • Polynomial.X ^ (Fintype.card E - S.card)

/-- Definitional characterization of `signedTocyclotopeEhrPoly`. -/
theorem signedTocyclotopeEhrPoly_def {V E : Type*} [DecidableEq V] [Fintype E]
    (Γ : SignedBidirectedGraph V E) :
    signedTocyclotopeEhrPoly Γ = @ite ℝ[X] Γ.HasHalfedge (Classical.propDecidable _)
      (∑ S ∈ signedSpanningSubsets Γ,
        (2 ^ minPseudoForestCompCount Γ S : ℝ) • Polynomial.X ^ (Fintype.card E - S.card))
      (∑ S ∈ signedSpanningSubsets Γ,
        (2 ^ (minPseudoForestCompCount Γ S - 1) : ℝ) •
          Polynomial.X ^ (Fintype.card E - S.card)) := by
  unfold signedTocyclotopeEhrPoly; rfl

/-- Evaluating `signedTocyclotopeEhrPoly Γ` at `t : ℕ` yields `ehrCount (signedTocyclotope hInt) t`,
proving invariance across choices of `T` and `τ` (`arXiv:2409.15227v2`, lines 1152–1153). -/
theorem eval_signedTocyclotopeEhrPoly {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) {T : Set E} (hconn : Γ.toLinkGraph.Connected)
    (hrank : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V)
    (hBase : Γ.signedMatroid.IsBase T) (hconnT : (Γ.restrictEdges T).toLinkGraph.Connected)
    (hH_T : Γ.HasHalfedge → ∃ e ∈ T, (Γ.edge e).isHalfedge = true) (t : ℕ) :
    let hInt : IsIntegralBinet Γ τ T :=
      (isIntegralBinet_of_connected_basis Γ τ hrank hBase hconnT hH_T).2
    (signedTocyclotopeEhrPoly Γ).eval (t : ℝ) =
      (LatticePolytope.ehrCount (signedTocyclotope hInt) t : ℝ) := by
  intro hInt
  rw [ehrCount_signedTocyclotope Γ τ hconn hrank hBase hconnT hH_T t, signedTocyclotopeEhrPoly_def]
  by_cases hH : Γ.HasHalfedge <;>
    · simp only [hH, ↓reduceIte, Polynomial.eval_finsetSum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- The matrix zonotope Ehrhart polynomial `zonotopeEhrPoly` of `signedDualMatrix hInt` equals
`signedTocyclotopeEhrPoly Γ`. -/
theorem signedTocyclotopeEhrPoly_eq_zonotopeEhrPoly {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) {T : Set E} (hconn : Γ.toLinkGraph.Connected)
    (hrank : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V)
    (hBase : Γ.signedMatroid.IsBase T) (hconnT : (Γ.restrictEdges T).toLinkGraph.Connected)
    (hH_T : Γ.HasHalfedge → ∃ e ∈ T, (Γ.edge e).isHalfedge = true)
    (eE : E ≃ Fin (Fintype.card E))
    (eTc : (Tᶜ : Set E) ≃ Fin (Fintype.card E - Fintype.card V)) :
    let hInt : IsIntegralBinet Γ τ T :=
      (isIntegralBinet_of_connected_basis Γ τ hrank hBase hconnT hH_T).2
    ((signedDualMatrix hInt).submatrix eTc.symm eE.symm).zonotopeEhrPoly =
      signedTocyclotopeEhrPoly Γ := by
  intro hInt
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
  rintro _ ⟨t, rfl⟩
  have h1 := Matrix.eval_zonotopeEhrPoly ((signedDualMatrix hInt).submatrix eTc.symm eE.symm) t
  have h2 := eval_signedTocyclotopeEhrPoly Γ τ hconn hrank hBase hconnT hH_T t
  rw [← ehrCount_signedTocyclotope_eq_ehrCount_submatrix hInt eE eTc t] at h1
  exact h1.trans h2.symm

end SignedTocyclotopeEhrhart

/-! ### 5. Concrete Non-Vacuous Witnesses for Both Cases of Theorem 6.3 -/

section Witnesses

/-- Concrete 2-vertex, 3-edge connected signed graph with positive link `0`, negative link `1`,
and halfedge `2` at vertex `0`, witnessing the halfedge case of Theorem 6.3. -/
def tocyHalfedgeWitnessGraph : SignedBidirectedGraph (Fin 2) (Fin 3) where
  edge
    | 0 => .posLink 0 1
    | 1 => .negLink 0 1
    | 2 => .halfedge 0

/-- `tocyHalfedgeWitnessGraph` has loopless links. -/
instance instIsLooplessLinksTocyHalfedgeWitnessGraph :
    IsLooplessLinks tocyHalfedgeWitnessGraph where
  ne_of_link e u v h := by
    fin_cases e <;> rcases h with h | h <;> cases h <;> decide

/-- Concrete 2-vertex, 3-edge connected unbalanced signed graph with positive link `0`, negative
link `1`, and negative loop `2` at vertex `0`, witnessing the no-halfedge case of Theorem 6.3. -/
def tocyNoHalfedgeWitnessGraph : SignedBidirectedGraph (Fin 2) (Fin 3) where
  edge
    | 0 => .posLink 0 1
    | 1 => .negLink 0 1
    | 2 => .negLoop 0

/-- `tocyNoHalfedgeWitnessGraph` has loopless links. -/
instance instIsLooplessLinksTocyNoHalfedgeWitnessGraph :
    IsLooplessLinks tocyNoHalfedgeWitnessGraph where
  ne_of_link e u v h := by
    fin_cases e <;> rcases h with h | h <;> cases h <;> decide

private lemma tocyWitness_sum_pair_linearIndep {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) (τ : E → Bool) {T : Set E} [Fintype T] [DecidableEq T]
    (t0 t2 : T) (hne : t0 ≠ t2) (hT_univ : (Finset.univ : Finset T) = {t0, t2})
    (hdet : ∀ a b : ℝ,
      a • (fun v : V ↦ ((basisIncidenceMatrix Γ τ T v t0 : ℤ) : ℝ)) +
      b • (fun v : V ↦ ((basisIncidenceMatrix Γ τ T v t2 : ℤ) : ℝ)) = 0 → a = 0 ∧ b = 0) :
    LinearIndependent ℝ ((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).col := by
  rw [Fintype.linearIndependent_iff]; intro c hc t_idx
  have hsum : c t0 • (fun v : V ↦ ((basisIncidenceMatrix Γ τ T v t0 : ℤ) : ℝ)) +
      c t2 • (fun v : V ↦ ((basisIncidenceMatrix Γ τ T v t2 : ℤ) : ℝ)) = 0 := by
    ext v
    have hv := congrFun hc v
    rw [Finset.sum_apply, hT_univ, Finset.sum_pair hne] at hv
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.col_apply,
      Matrix.map_apply] using hv
  have hab := hdet (c t0) (c t2) hsum
  rcases Finset.mem_insert.mp (hT_univ ▸ Finset.mem_univ t_idx) with heq | heq
  · rw [heq]; exact hab.1
  · rw [Finset.mem_singleton.mp heq]; exact hab.2

private lemma dual_row_indepColSubsets {m : ℕ} (D0 : Matrix (Fin 1) (Fin m) ℤ) (hm : 0 < m)
    (hcol : ∀ a : Fin m, (D0 (0 : Fin 1) a : ℝ) ≠ 0) (F : Finset (Fin m)) :
    F ∈ D0.indepColSubsets ↔ F.card ≤ 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [Matrix.mem_indepColSubsets_iff]
  constructor
  · intro hF
    simpa [Fintype.card_coe, Module.finrank_fintype_fun_eq_card] using hF.fintype_card_le_finrank
  · intro hcard
    rcases Finset.card_le_one_iff_subset_singleton.mp hcard with ⟨a, ha⟩
    rcases Finset.subset_singleton_iff.mp ha with rfl | rfl
    · exact linearIndependent_empty_type
    · rw [Fintype.linearIndependent_iff]; intro c hc j
      rw [Finset.sum_eq_single j (fun x _ hx ↦ False.elim (hx (Subtype.ext
        ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp j.2).symm))))
        (fun hm' ↦ False.elim (hm' (Finset.mem_univ _)))] at hc
      have h0 := congrFun hc (0 : Fin 1)
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finset.mem_singleton.mp j.2] at h0
      exact (mul_eq_zero.mp h0).resolve_right (hcol a)

private lemma tocyWitness_setup (Γ : SignedBidirectedGraph (Fin 2) (Fin 3)) [IsLooplessLinks Γ]
    (τ : Fin 3 → Bool) (he0 : Γ.edge 0 = .posLink 0 1) (hnb : ¬ Γ.IsBalanced)
    (hdet : ∀ a b : ℝ,
      a • (fun v : Fin 2 ↦ (Γ.incidenceCol τ 0 v : ℝ)) +
      b • (fun v : Fin 2 ↦ (Γ.incidenceCol τ 2 v : ℝ)) = 0 → a = 0 ∧ b = 0) :
    let T : Set (Fin 3) := {0, 2}
    Γ.toLinkGraph.Connected ∧
      ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = 2 ∧
      Γ.signedMatroid.IsBase T ∧
      (Γ.restrictEdges T).toLinkGraph.Connected := by
  classical
  intro T
  have hconn : Γ.toLinkGraph.Connected := by
    rw [SignedBidirectedGraph.toLinkGraph_connected_iff]
    refine ⟨⟨0⟩, fun u v ↦ ?_⟩
    have h01 : Γ.toLinkGraph.IsLink 0 0 1 := by
      rw [SignedBidirectedGraph.toLinkGraph_isLink]; exact Or.inl (Or.inl he0)
    have h0r : ∀ x : Fin 2, Γ.toLinkGraph.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact Graph.Reachable.refl (Set.mem_univ 0)
      · exact h01.reachable
    exact (h0r u).symm.trans (h0r v)
  have hrank : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = 2 :=
    (Γ.rank_incidenceMatrix_eq_card_iff τ hconn).mpr hnb
  let t0 : T := ⟨0, by simp [T]⟩
  let t2 : T := ⟨2, by simp [T]⟩
  have hT_univ : (Finset.univ : Finset T) = {t0, t2} := by
    ext ⟨e, he⟩; fin_cases e <;> simp [T, t0, t2] at he ⊢
  have hcard : Fintype.card T = Fintype.card (Fin 2) := by
    rw [Fintype.card_fin, ← Finset.card_univ, hT_univ]; decide
  have hli : LinearIndependent ℝ
      ((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).col := by
    refine tocyWitness_sum_pair_linearIndep Γ τ t0 t2 (by simp [t0, t2]) hT_univ fun a b hsum ↦
      hdet a b ?_
    simpa [basisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply, t0, t2] using
      hsum
  have hInv : IsInvertibleBasisSubmatrix Γ τ T :=
    (isInvertibleBasisSubmatrix_iff Γ τ T).mpr ⟨hcard, hli⟩
  have hBase : Γ.signedMatroid.IsBase T :=
    (isInvertibleBasisSubmatrix_iff_isBase Γ τ hrank T).mp hInv
  have hconnT : (Γ.restrictEdges T).toLinkGraph.Connected := by
    rw [SignedBidirectedGraph.toLinkGraph_connected_iff]
    refine ⟨⟨0⟩, fun u v ↦ ?_⟩
    have h01 : (Γ.restrictEdges T).toLinkGraph.IsLink ⟨0, by simp [T]⟩ 0 1 := by
      rw [SignedBidirectedGraph.toLinkGraph_restrictEdges_isLink,
        SignedBidirectedGraph.toLinkGraph_isLink]
      exact Or.inl (Or.inl he0)
    have h0r : ∀ x : Fin 2, (Γ.restrictEdges T).toLinkGraph.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact Graph.Reachable.refl (Set.mem_univ 0)
      · exact h01.reachable
    exact (h0r u).symm.trans (h0r v)
  exact ⟨hconn, hrank, hBase, hconnT⟩

private lemma tocyWitness_dual_ehrCount_and_poly (Γ : SignedBidirectedGraph (Fin 2) (Fin 3))
    [IsLooplessLinks Γ] (τ : Fin 3 → Bool) (hconn : Γ.toLinkGraph.Connected)
    (hrank : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = 2)
    (hBase : Γ.signedMatroid.IsBase ({0, 2} : Set (Fin 3)))
    (hconnT : (Γ.restrictEdges ({0, 2} : Set (Fin 3))).toLinkGraph.Connected)
    (hH_T : Γ.HasHalfedge → ∃ e ∈ ({0, 2} : Set (Fin 3)), (Γ.edge e).isHalfedge = true)
    (hInt : IsIntegralBinet Γ τ ({0, 2} : Set (Fin 3))) (b2 : ℤ)
    (hcol_mul : ∀ v : Fin 2,
      -(Γ.incidenceCol τ 0 v) + Γ.incidenceCol τ 2 v * b2 = Γ.incidenceCol τ 1 v)
    (hb2_nz : b2 ≠ 0) (c : ℕ)
    (hc : let D0 : Matrix (Fin (3 - 2)) (Fin 3) ℤ := Matrix.of ![![1, 1, -b2]]
      D0.submatrixMinorGcd {0} + D0.submatrixMinorGcd {1} + D0.submatrixMinorGcd {2} = c)
    (t : ℕ) :
    LatticePolytope.ehrCount (signedTocyclotope hInt) t = c * t + 1 ∧
      signedTocyclotopeEhrPoly Γ = 1 + (c : ℝ) • Polynomial.X := by
  classical
  let T : Set (Fin 3) := {0, 2}
  have hInv := isInvertibleBasisSubmatrix_of_isBase hrank hBase
  let t0 : T := ⟨0, by simp [T]⟩
  let t2 : T := ⟨2, by simp [T]⟩
  let r1 : (Tᶜ : Set (Fin 3)) := ⟨1, by simp [T]⟩
  have hT_univ : (Finset.univ : Finset T) = {t0, t2} := by
    ext ⟨e, he⟩; fin_cases e <;> simp [T, t0, t2] at he ⊢
  have hTc_univ : (Finset.univ : Finset (Tᶜ : Set (Fin 3))) = {r1} := by
    ext ⟨e, he⟩; fin_cases e <;> simp [T, r1] at he ⊢
  let B_Z : Matrix T (Tᶜ : Set (Fin 3)) ℤ :=
    Matrix.of fun t_idx _ ↦ if t_idx = t0 then -1 else b2
  have hBZ_mul : (basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ) *
      B_Z.map (Int.cast : ℤ → ℝ) =
      (nonBasisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ) := by
    rw [show (basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ) *
        B_Z.map (Int.cast : ℤ → ℝ) =
        (basisIncidenceMatrix Γ τ T * B_Z).map (Int.cast : ℤ → ℝ) from
      (Matrix.map_mul (f := Int.castRingHom ℝ)).symm]
    congr 1; ext v r_idx
    have hr_eq : r_idx = r1 := Finset.mem_singleton.mp (hTc_univ ▸ Finset.mem_univ r_idx)
    subst hr_eq
    rw [Matrix.mul_apply, hT_univ, Finset.sum_pair (by simp [t0, t2] : t0 ≠ t2)]
    have hne : t2 ≠ t0 := by simp [t0, t2]
    simpa [B_Z, t0, t2, r1, hne, basisIncidenceMatrix_apply, nonBasisIncidenceMatrix_apply,
      SignedBidirectedGraph.incidenceMatrix_apply, mul_comm (-1 : ℤ)] using hcol_mul v
  have hB_eq : intBinetMatrix hInt = B_Z :=
    (intBinetMatrix_eq_of_map_cast hInt ((binetMatrix_unique hInv _).mpr hBZ_mul)).symm
  let eTc : (Tᶜ : Set (Fin 3)) ≃ Fin (Fintype.card (Fin 3) - Fintype.card (Fin 2)) :=
    { toFun := fun _ ↦ ⟨0, by simp⟩, invFun := fun _ ↦ r1
      left_inv := fun r_idx ↦ (Finset.mem_singleton.mp (hTc_univ ▸ Finset.mem_univ r_idx)).symm
      right_inv := fun k ↦ Fin.ext (by
        have hk := k.isLt; simp only [Fintype.card_fin] at hk; change 0 = k.val; omega) }
  let D0 : Matrix (Fin (3 - 2)) (Fin 3) ℤ := Matrix.of ![![1, 1, -b2]]
  let D_sub : Matrix (Fin (3 - 2)) (Fin 3) ℤ :=
    (signedDualMatrix hInt).submatrix eTc.symm (Equiv.refl (Fin 3)).symm
  have hD_sub : D_sub = D0 := by
    ext i j
    have hi : i = (0 : Fin 1) := Fin.ext (by omega)
    subst hi
    have hm0 : (0 : Fin 3) ∈ T := by simp [T]
    have hm1 : (1 : Fin 3) ∉ T := by simp [T]
    have hm2 : (2 : Fin 3) ∈ T := by simp [T]
    fin_cases j
    · change signedDualMatrix hInt r1 0 = 1
      rw [signedDualMatrix_apply_of_mem hInt r1 hm0, hB_eq]; rfl
    · change signedDualMatrix hInt r1 1 = 1
      rw [signedDualMatrix_apply_of_notMem hInt r1 hm1]; rfl
    · change signedDualMatrix hInt r1 2 = -b2
      rw [signedDualMatrix_apply_of_mem hInt r1 hm2, hB_eq]
      simp [B_Z, show (⟨2, hm2⟩ : T) ≠ t0 by simp [t0]]
  have hehr_fn : ∀ s : ℕ, LatticePolytope.ehrCount (signedTocyclotope hInt) s = c * s + 1 := by
    intro s
    rw [ehrCount_signedTocyclotope_eq_ehrCount_submatrix hInt (Equiv.refl (Fin 3)) eTc s]
    change LatticePolytope.ehrCount (Matrix.zonotope (D_sub.map Int.cast)) s = c * s + 1
    rw [hD_sub, LatticePolytope.ehrCount_zonotope_eq_sum]
    have hindep : D0.indepColSubsets = {∅, {0}, {1}, {2}} := by
      ext F
      rw [dual_row_indepColSubsets D0 (by decide) fun a ↦ by fin_cases a <;> simp [D0, hb2_nz]]
      fin_cases F <;> decide
    rw [hindep, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, Matrix.submatrixMinorGcd_empty]
    simp only [Finset.card_empty, pow_zero, Finset.card_singleton, pow_one]
    have hc' : D0.submatrixMinorGcd {0} + D0.submatrixMinorGcd {1} +
        D0.submatrixMinorGcd {2} = c := hc
    rw [← hc']; ring
  have hpoly : signedTocyclotopeEhrPoly Γ = 1 + (c : ℝ) • Polynomial.X := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨s, rfl⟩
    have hev := eval_signedTocyclotopeEhrPoly Γ τ hconn hrank hBase hconnT hH_T s
    dsimp only at hev
    rw [hehr_fn s] at hev
    simp only [Set.mem_ofPred_eq, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [hev]; push_cast; ring
  exact ⟨hehr_fn t, hpoly⟩

/-- Joint non-vacuous witness for the halfedge branch of Theorem 6.3 on
`tocyHalfedgeWitnessGraph` (`T = {0, 2}` containing halfedge `2`): verifies connectivity, full
rank `2`, `g(A) = 1`, `intBinetMatrix` integrality (`[-1, 2]ᵀ`), and
$\mathrm{ehr}_{\mathcal{Z}([\mathbf{I} \mid -\mathbf{B}^T])}(t) = 4t + 1$. -/
theorem signedTocyclotope_halfedge_witness (t : ℕ) :
    let τ : Fin 3 → Bool := fun _ ↦ true
    let T : Set (Fin 3) := {0, 2}
    tocyHalfedgeWitnessGraph.toLinkGraph.Connected ∧
      ((tocyHalfedgeWitnessGraph.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = 2 ∧
      tocyHalfedgeWitnessGraph.HasHalfedge ∧
      tocyHalfedgeWitnessGraph.signedMatroid.IsBase T ∧
      (tocyHalfedgeWitnessGraph.restrictEdges T).toLinkGraph.Connected ∧
      (∃ e ∈ T, (tocyHalfedgeWitnessGraph.edge e).isHalfedge = true) ∧
      ((tocyHalfedgeWitnessGraph.incidenceMatrix τ).reindex (Equiv.refl (Fin 2))
        (Equiv.refl (Fin 3))).minorGcd.natAbs = 1 ∧
      (∃ (hInt : IsIntegralBinet tocyHalfedgeWitnessGraph τ T),
        LatticePolytope.ehrCount (signedTocyclotope hInt) t = 4 * t + 1) ∧
      signedTocyclotopeEhrPoly tocyHalfedgeWitnessGraph = 1 + (4 : ℝ) • Polynomial.X := by
  intro τ T
  have hc0 (v : Fin 2) :
      tocyHalfedgeWitnessGraph.incidenceCol τ 0 v = if v = 0 then 1 else -1 := by
    rw [tocyHalfedgeWitnessGraph.incidenceCol_posLink τ
      (rfl : tocyHalfedgeWitnessGraph.edge 0 = .posLink 0 1)]
    simp only [τ, SignedBidirectedGraph.orientSign_true]; fin_cases v <;> decide
  have hc1 (v : Fin 2) : tocyHalfedgeWitnessGraph.incidenceCol τ 1 v = 1 := by
    rw [tocyHalfedgeWitnessGraph.incidenceCol_negLink τ
      (rfl : tocyHalfedgeWitnessGraph.edge 1 = .negLink 0 1)]
    simp only [τ, SignedBidirectedGraph.orientSign_true]; fin_cases v <;> decide
  have hc2 (v : Fin 2) :
      tocyHalfedgeWitnessGraph.incidenceCol τ 2 v = if v = 0 then 1 else 0 := by
    rw [tocyHalfedgeWitnessGraph.incidenceCol_halfedge τ
      (rfl : tocyHalfedgeWitnessGraph.edge 2 = .halfedge 0)]
    simp only [τ, SignedBidirectedGraph.orientSign_true]
  have hH : tocyHalfedgeWitnessGraph.HasHalfedge := ⟨2, rfl⟩
  have hnb : ¬ tocyHalfedgeWitnessGraph.IsBalanced := fun hbal ↦
    (SignedBidirectedGraph.isBalanced_def _).mp hbal |>.1 ⟨2, rfl⟩
  obtain ⟨hconn, hrank, hBase, hconnT⟩ := tocyWitness_setup tocyHalfedgeWitnessGraph τ rfl hnb
    fun a b hsum ↦ by
      have h0 := congrFun hsum 0; have h1 := congrFun hsum 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hc0, hc2,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h0 h1
      norm_num at h0 h1
      exact ⟨by linarith, by linarith⟩
  have hHT : ∃ e ∈ T, (tocyHalfedgeWitnessGraph.edge e).isHalfedge = true :=
    ⟨2, by simp [T], rfl⟩
  have hgcd1 : ((tocyHalfedgeWitnessGraph.incidenceMatrix τ).reindex (Equiv.refl (Fin 2))
      (Equiv.refl (Fin 3))).minorGcd.natAbs = 1 :=
    (minorGcd_incidenceMatrix_eq_one_iff_hasHalfedge tocyHalfedgeWitnessGraph τ hconn hrank
      (Equiv.refl (Fin 2)) (Equiv.refl (Fin 3))).mpr hH
  have hInt : IsIntegralBinet tocyHalfedgeWitnessGraph τ T :=
    (isIntegralBinet_of_connected_basis tocyHalfedgeWitnessGraph τ hrank hBase hconnT
      fun _ ↦ hHT).2
  have hc_sum : let D0 : Matrix (Fin (3 - 2)) (Fin 3) ℤ := Matrix.of ![![1, 1, -2]]
      D0.submatrixMinorGcd {0} + D0.submatrixMinorGcd {1} + D0.submatrixMinorGcd {2} = 4 := by
    dsimp only
    rw [show (Matrix.of ![![(1 : ℤ), 1, -2]]).submatrixMinorGcd {0} = 1 by
        rw [Matrix.submatrixMinorGcd_singleton]; decide,
      show (Matrix.of ![![(1 : ℤ), 1, -2]]).submatrixMinorGcd {1} = 1 by
        rw [Matrix.submatrixMinorGcd_singleton]; decide,
      show (Matrix.of ![![(1 : ℤ), 1, -2]]).submatrixMinorGcd {2} = 2 by
        rw [Matrix.submatrixMinorGcd_singleton]; decide]
  obtain ⟨hehr, hpoly⟩ := tocyWitness_dual_ehrCount_and_poly tocyHalfedgeWitnessGraph τ hconn
    hrank hBase hconnT (fun _ ↦ hHT) hInt 2 (fun v ↦ by fin_cases v <;> simp [hc0, hc1, hc2])
    (by decide) 4 hc_sum t
  exact ⟨hconn, hrank, hH, hBase, hconnT, hHT, hgcd1, ⟨hInt, hehr⟩, hpoly⟩

/-- Joint non-vacuous witness for the no-halfedge branch of Theorem 6.3 on
`tocyNoHalfedgeWitnessGraph` (`T = {0, 2}`, connected loop-tree basis): verifies connectivity,
full rank `2`, `¬ tocyNoHalfedgeWitnessGraph.HasHalfedge`, `g(A) = 2`, `intBinetMatrix`
integrality (`[-1, 1]ᵀ`), and
$\mathrm{ehr}_{\mathcal{Z}([\mathbf{I} \mid -\mathbf{B}^T])}(t) = 3t + 1$. -/
theorem signedTocyclotope_noHalfedge_witness (t : ℕ) :
    let τ : Fin 3 → Bool := fun _ ↦ true
    let T : Set (Fin 3) := {0, 2}
    tocyNoHalfedgeWitnessGraph.toLinkGraph.Connected ∧
      ((tocyNoHalfedgeWitnessGraph.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = 2 ∧
      ¬ tocyNoHalfedgeWitnessGraph.HasHalfedge ∧
      tocyNoHalfedgeWitnessGraph.signedMatroid.IsBase T ∧
      (tocyNoHalfedgeWitnessGraph.restrictEdges T).toLinkGraph.Connected ∧
      ((tocyNoHalfedgeWitnessGraph.incidenceMatrix τ).reindex (Equiv.refl (Fin 2))
        (Equiv.refl (Fin 3))).minorGcd.natAbs = 2 ∧
      (∃ (hInt : IsIntegralBinet tocyNoHalfedgeWitnessGraph τ T),
        LatticePolytope.ehrCount (signedTocyclotope hInt) t = 3 * t + 1) ∧
      signedTocyclotopeEhrPoly tocyNoHalfedgeWitnessGraph = 1 + (3 : ℝ) • Polynomial.X := by
  intro τ T
  have hc0 (v : Fin 2) :
      tocyNoHalfedgeWitnessGraph.incidenceCol τ 0 v = if v = 0 then 1 else -1 := by
    rw [tocyNoHalfedgeWitnessGraph.incidenceCol_posLink τ
      (rfl : tocyNoHalfedgeWitnessGraph.edge 0 = .posLink 0 1)]
    simp only [τ, SignedBidirectedGraph.orientSign_true]; fin_cases v <;> decide
  have hc1 (v : Fin 2) : tocyNoHalfedgeWitnessGraph.incidenceCol τ 1 v = 1 := by
    rw [tocyNoHalfedgeWitnessGraph.incidenceCol_negLink τ
      (rfl : tocyNoHalfedgeWitnessGraph.edge 1 = .negLink 0 1)]
    simp only [τ, SignedBidirectedGraph.orientSign_true]; fin_cases v <;> decide
  have hc2 (v : Fin 2) :
      tocyNoHalfedgeWitnessGraph.incidenceCol τ 2 v = if v = 0 then 2 else 0 := by
    rw [tocyNoHalfedgeWitnessGraph.incidenceCol_negLoop τ
      (rfl : tocyNoHalfedgeWitnessGraph.edge 2 = .negLoop 0)]
    simp only [τ, SignedBidirectedGraph.orientSign_true]; fin_cases v <;> decide
  have hnoH : ¬ tocyNoHalfedgeWitnessGraph.HasHalfedge := fun ⟨e, he⟩ ↦ by
    fin_cases e <;> cases he
  have hnb : ¬ tocyNoHalfedgeWitnessGraph.IsBalanced := fun hbal ↦
    (SignedBidirectedGraph.isBalanced_def _).mp hbal |>.2.1 ⟨2, rfl⟩
  obtain ⟨hconn, hrank, hBase, hconnT⟩ := tocyWitness_setup tocyNoHalfedgeWitnessGraph τ rfl hnb
    fun a b hsum ↦ by
      have h0 := congrFun hsum 0; have h1 := congrFun hsum 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hc0, hc2,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h0 h1
      norm_num at h0 h1
      exact ⟨by linarith, by linarith⟩
  have hgcd2 : ((tocyNoHalfedgeWitnessGraph.incidenceMatrix τ).reindex (Equiv.refl (Fin 2))
      (Equiv.refl (Fin 3))).minorGcd.natAbs = 2 :=
    (minorGcd_incidenceMatrix_eq_two_iff_not_hasHalfedge tocyNoHalfedgeWitnessGraph τ hconn hrank
      (Equiv.refl (Fin 2)) (Equiv.refl (Fin 3))).mpr hnoH
  have hInt : IsIntegralBinet tocyNoHalfedgeWitnessGraph τ T :=
    (isIntegralBinet_of_connected_basis tocyNoHalfedgeWitnessGraph τ hrank hBase hconnT
      fun h ↦ absurd h hnoH).2
  have hc_sum : let D0 : Matrix (Fin (3 - 2)) (Fin 3) ℤ := Matrix.of ![![1, 1, -1]]
      D0.submatrixMinorGcd {0} + D0.submatrixMinorGcd {1} + D0.submatrixMinorGcd {2} = 3 := by
    dsimp only
    rw [show (Matrix.of ![![(1 : ℤ), 1, -1]]).submatrixMinorGcd {0} = 1 by
        rw [Matrix.submatrixMinorGcd_singleton]; decide,
      show (Matrix.of ![![(1 : ℤ), 1, -1]]).submatrixMinorGcd {1} = 1 by
        rw [Matrix.submatrixMinorGcd_singleton]; decide,
      show (Matrix.of ![![(1 : ℤ), 1, -1]]).submatrixMinorGcd {2} = 1 by
        rw [Matrix.submatrixMinorGcd_singleton]; decide]
  obtain ⟨hehr, hpoly⟩ := tocyWitness_dual_ehrCount_and_poly tocyNoHalfedgeWitnessGraph τ hconn
    hrank hBase hconnT (fun h ↦ absurd h hnoH) hInt 1
    (fun v ↦ by fin_cases v <;> simp [hc0, hc1, hc2]) (by decide) 3 hc_sum t
  exact ⟨hconn, hrank, hnoH, hBase, hconnT, hgcd2, ⟨hInt, hehr⟩, hpoly⟩

end Witnesses

end Papers.arxiv_2409_15227
