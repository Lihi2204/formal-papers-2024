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

public import PaperLib.Combinatorics.SignedGraph.BiasMatroidRank
public import Papers.arxiv_2409_15227.BinetMatrix

import PaperLib.Combinatorics.Graph.CycleMatroid
import PaperLib.Combinatorics.Graph.Tree
import PaperLib.Combinatorics.SignedGraph.PseudoForest
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

/-!
# Integrality of Binet Matrices and Existence of Connected Integral Bases

Formalization of Appa--Kotnyek's integrality criterion for Binet matrices (`\label{lem:integral}`,
[Appa--Kotnyek, Lemma 17]) and existence of connected integral Binet bases from Subsection 6.1
(*Binet matrices and the tocyclotope*, lines 1124–1137) of Eleon Bach, Matthias Beck, and Sophie
Rehberg, *Acyclotopes and Tocyclotopes* (`arXiv:2409.15227v2`) under standard Lean axioms:

- **Sufficiency and necessity**:
  `isIntegralBinet_of_all_isHalfedgeTree`, `isIntegralBinet_of_connected_no_halfedge`,
  `not_isIntegralBinet_of_neither_connected`, and `isIntegralBinet_iff_halfedge_or_connected`
  under the Section 6 standing assumption that `Γ.toLinkGraph.Connected` (noting the necessity
  proof uses a link crossing an unbalanced-non-halfedge component cut when `Γ` is connected).
- **Existence of connected integral Binet bases (`arXiv:2409.15227v2`, lines 1134–1137)**:
  `exists_connected_isIntegralBinet`.

## Formalization Notes

None.
-/

public section

open Matrix Set Function Finset
open scoped Graph Matrix BigOperators

namespace Papers.arxiv_2409_15227

open SignedGraph

/-! ### 1. Square Minor-GCD and Pseudo-Forest Component Helpers -/

section Helpers

private lemma treeCompCount_eq_ncard {V E : Type*} (Γ : SignedBidirectedGraph V E) :
    Γ.treeCompCount =
      {K : Γ.toLinkGraph.ConnectedComponent | (Γ.induceComponent K).IsSignedTree}.ncard :=
  rfl

private lemma pseudoTreeCompCount_eq_ncard {V E : Type*} (Γ : SignedBidirectedGraph V E) :
    Γ.pseudoTreeCompCount =
      {K : Γ.toLinkGraph.ConnectedComponent | (Γ.induceComponent K).IsSignedPseudoTree}.ncard :=
  rfl

private lemma loopTreeCompCount_eq_ncard {V E : Type*} (Γ : SignedBidirectedGraph V E) :
    Γ.loopTreeCompCount =
      {K : Γ.toLinkGraph.ConnectedComponent | (Γ.induceComponent K).IsLoopTree}.ncard :=
  rfl

private lemma induceComponent_edge_spec' {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (K : Γ.toLinkGraph.ConnectedComponent) (e : Γ.compEdges K) :
    ((Γ.induceComponent K).edge e).isHalfedge = (Γ.edge e.1).isHalfedge ∧
      ((Γ.induceComponent K).edge e).isNegLoop = (Γ.edge e.1).isNegLoop ∧
      ((Γ.induceComponent K).edge e).isNegLink = (Γ.edge e.1).isNegLink := by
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
      (congrArg SignedEdgeSpec.isNegLoop h).symm, (congrArg SignedEdgeSpec.isNegLink h).symm⟩

private lemma induceComponent_isLink_iff' {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (K : Γ.toLinkGraph.ConnectedComponent) (e : Γ.compEdges K) (x y : V(K.1)) :
    (Γ.induceComponent K).toLinkGraph.IsLink e x y ↔ Γ.toLinkGraph.IsLink e.1 x.1 y.1 := by
  rw [SignedBidirectedGraph.toLinkGraph_isLink, SignedBidirectedGraph.toLinkGraph_isLink]
  have hed : (Γ.induceComponent K).edge e =
      match h : Γ.edge e.1 with
      | .posLink u v => .posLink ⟨u, e.2 u (by rw [h]; exact Or.inl rfl)⟩
          ⟨v, e.2 v (by rw [h]; exact Or.inr rfl)⟩
      | .negLink u v => .negLink ⟨u, e.2 u (by rw [h]; exact Or.inl rfl)⟩
          ⟨v, e.2 v (by rw [h]; exact Or.inr rfl)⟩
      | .negLoop v => .negLoop ⟨v, e.2 v (by rw [h]; rfl)⟩
      | .halfedge v => .halfedge ⟨v, e.2 v (by rw [h]; rfl)⟩ := rfl
  split at hed <;> rename_i h <;> rw [hed]
  all_goals conv_rhs => rw [h]
  all_goals simp [Subtype.ext_iff]

private lemma vertexSet_component_eq_univ {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (hconn : Γ.toLinkGraph.Connected) (K : Γ.toLinkGraph.ConnectedComponent) :
    V(K.1) = Set.univ := by
  ext x
  obtain ⟨v₀, hv₀⟩ := K.property.nonempty
  rw [K.eq_connectedComponentOf hv₀,
    Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ _)]
  exact iff_of_true (hconn.reachable (Set.mem_univ v₀) (Set.mem_univ x)) (Set.mem_univ x)

private lemma isSignedPseudoForest_of_isInvertibleBasisSubmatrix {V E : Type*} [Finite V]
    [DecidableEq V] [Finite E] {Γ : SignedBidirectedGraph V E}
    [IsLooplessLinks Γ] {τ : E → Bool} {T : Set E}
    (hInv : IsInvertibleBasisSubmatrix Γ τ T) :
    (Γ.restrictEdges T).IsSignedPseudoForest := by
  rw [← Γ.linearIndependent_incidenceCol_real_iff τ T]
  have hcol : ((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).col =
      fun (e : T) (v : V) ↦ (Γ.incidenceCol τ e.1 v : ℝ) := by
    ext e v; simp [basisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply]
  exact hcol ▸ hInv.linearIndependent_col

private lemma treeCompCount_eq_zero_of_isInvertibleBasisSubmatrix {V E : Type*} [Finite V]
    [DecidableEq V] [Finite E] {Γ : SignedBidirectedGraph V E}
    [IsLooplessLinks Γ] {τ : E → Bool} {T : Set E}
    (hInv : IsInvertibleBasisSubmatrix Γ τ T) :
    (Γ.restrictEdges T).treeCompCount = 0 := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite T
  classical
  have hPF := isSignedPseudoForest_of_isInvertibleBasisSubmatrix hInv
  let F : Finset E := (Set.toFinite T).toFinset
  have hTc : (F : Set E) = T := Set.Finite.coe_toFinset _
  have hPF_fin : (Γ.restrictEdges (F : Set E)).IsSignedPseudoForest := by
    rw [hTc]; exact hPF
  have hcard := Γ.card_eq_sub_treeCompCount F hPF_fin
  have hTcard : F.card = Fintype.card V := by
    have hmem (a : E) : a ∈ F ↔ a ∈ T := by rw [← Finset.mem_coe, hTc]
    let eFT : F ≃ T := ⟨fun x ↦ ⟨x.1, (hmem x.1).mp x.2⟩,
      fun x ↦ ⟨x.1, (hmem x.1).mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Fintype.card_coe F, Fintype.card_congr eFT, hInv.card_eq]
  rw [hTc, hTcard] at hcard
  let ΓT := Γ.restrictEdges T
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
  change Fintype.card V = Fintype.card V - ΓT.treeCompCount at hcard
  change ΓT.treeCompCount = 0
  omega

private lemma comp_not_isSignedTree_of_isInvertibleBasisSubmatrix {V E : Type*} [Finite V]
    [DecidableEq V] [Finite E] {Γ : SignedBidirectedGraph V E}
    [IsLooplessLinks Γ] {τ : E → Bool} {T : Set E}
    (hInv : IsInvertibleBasisSubmatrix Γ τ T)
    (K : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent) :
    ¬ ((Γ.restrictEdges T).induceComponent K).IsSignedTree := by
  let _ := Fintype.ofFinite V
  intro hKT
  have htc0 := treeCompCount_eq_zero_of_isInvertibleBasisSubmatrix hInv
  rw [treeCompCount_eq_ncard] at htc0
  let vOf : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent → V :=
    fun K' ↦ Classical.choose K'.property.nonempty
  have hinj : Function.Injective vOf := fun K₁ K₂ h ↦ by
    have hv1 : vOf K₁ ∈ V(K₁.1) := Classical.choose_spec K₁.property.nonempty
    have hv2 : vOf K₂ ∈ V(K₂.1) := Classical.choose_spec K₂.property.nonempty
    rw [h] at hv1
    exact Graph.ConnectedComponent.eq_of_mem_of_mem hv1 hv2
  let _ : Fintype (Γ.restrictEdges T).toLinkGraph.ConnectedComponent :=
    Fintype.ofInjective _ hinj
  have hfin : {K' : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent |
      ((Γ.restrictEdges T).induceComponent K').IsSignedTree}.Finite := Set.toFinite _
  have hne : K ∉ {K' : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent |
      ((Γ.restrictEdges T).induceComponent K').IsSignedTree} :=
    (Set.ncard_eq_zero hfin).mp htc0 ▸ Set.notMem_empty K
  exact hne hKT

private lemma minorGcd_transpose_basisIncidence {V E : Type*} [Fintype V] [DecidableEq V]
    [Finite E] [DecidableEq E] (Γ : SignedBidirectedGraph V E)
    [IsLooplessLinks Γ] (τ : E → Bool) (T : Set E) [Fintype T]
    (hPF : (Γ.restrictEdges T).IsSignedPseudoForest) :
    (basisIncidenceMatrix Γ τ T)ᵀ.minorGcd.natAbs =
      2 ^ ((Γ.restrictEdges T).pseudoTreeCompCount + (Γ.restrictEdges T).loopTreeCompCount) := by
  classical
  let F : Finset E := (Set.toFinite T).toFinset
  have hTc : (F : Set E) = T := Set.Finite.coe_toFinset _
  have hPF_fin : (Γ.restrictEdges (F : Set E)).IsSignedPseudoForest := by
    rw [hTc]; exact hPF
  have hmg := (Γ.pseudoForest_minorGcd_natAbs F hPF_fin τ).1
  have hmem (a : E) : a ∈ T ↔ a ∈ F := by rw [← Finset.mem_coe, hTc]
  let e : T ≃ (F : Set E) :=
    ⟨fun x ↦ ⟨x.1, (hmem x.1).mp x.2⟩, fun x ↦ ⟨x.1, (hmem x.1).mpr x.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsub : (basisIncidenceMatrix Γ τ T)ᵀ =
      (((Γ.restrictEdges (F : Set E)).incidenceMatrix (fun a ↦ τ a.1))ᵀ).submatrix
        e id := by
    ext t v
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      SignedBidirectedGraph.incidenceMatrix_apply, basisIncidenceMatrix_apply]
    cases h : Γ.edge t.1
    · rw [SignedBidirectedGraph.incidenceCol_posLink _ _ h,
        SignedBidirectedGraph.incidenceCol_posLink _ _ (Γ.restrictEdges_edge _ _ ▸ h)]
      rfl
    · rw [SignedBidirectedGraph.incidenceCol_negLink _ _ h,
        SignedBidirectedGraph.incidenceCol_negLink _ _ (Γ.restrictEdges_edge _ _ ▸ h)]
      rfl
    · rw [SignedBidirectedGraph.incidenceCol_negLoop _ _ h,
        SignedBidirectedGraph.incidenceCol_negLoop _ _ (Γ.restrictEdges_edge _ _ ▸ h)]
      rfl
    · rw [SignedBidirectedGraph.incidenceCol_halfedge _ _ h,
        SignedBidirectedGraph.incidenceCol_halfedge _ _ (Γ.restrictEdges_edge _ _ ▸ h)]
      rfl
  have hminor : (basisIncidenceMatrix Γ τ T)ᵀ.minorGcd =
      (((Γ.restrictEdges (F : Set E)).incidenceMatrix (fun a ↦ τ a.1))ᵀ).minorGcd := by
    rw [hsub]
    exact Matrix.minorGcd_submatrix_equiv_left e _
  rw [hminor, hmg, hTc]

private lemma square_minorGcd_transpose_eq_natAbs_det {V T : Type*} [Fintype V] [DecidableEq V]
    [Fintype T] [DecidableEq T] (M : Matrix V T ℤ) (e : T ≃ V) :
    Mᵀ.minorGcd.natAbs = (M.submatrix id e.symm).det.natAbs := by
  let M_sq : Matrix V V ℤ := M.submatrix id e.symm
  have hdvd1 : Mᵀ.minorGcd ∣ M_sq.det := by
    have h0 := Matrix.minorGcd_dvd Mᵀ e.toEmbedding
    have hsub : Mᵀ.submatrix id e.toEmbedding = (M_sqᵀ).submatrix e e := by
      ext t₁ t₂; simp [M_sq]
    rwa [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_transpose] at h0
  have hdvd2 : M_sq.det ∣ Mᵀ.minorGcd := by
    rw [Matrix.dvd_minorGcd_iff]; intro f
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨f.injective, by rw [Fintype.card_congr e]⟩
    let g : T ≃ V := Equiv.ofBijective f hbij
    let σ : Equiv.Perm V := e.symm.trans g
    have hsub : Mᵀ.submatrix id f = (M_sqᵀ.submatrix id σ).submatrix e e := by
      ext t₁ t₂
      change M (f t₂) t₁ = M_sqᵀ (e t₁) (σ (e t₂))
      simp [M_sq, σ, g]
    rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute', Matrix.det_transpose]
    exact ⟨(σ.sign : ℤ), mul_comm _ _⟩
  exact Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hdvd1) (Int.natAbs_dvd_natAbs.mpr hdvd2)

private lemma natAbs_det_basisIncidence_eq {V E : Type*} [Fintype V] [DecidableEq V] [Finite E]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) {T : Set E} (hInv : IsInvertibleBasisSubmatrix Γ τ T) (e : T ≃ V) :
    let _ : Fintype T := Fintype.ofFinite T
    ((basisIncidenceMatrix Γ τ T).submatrix id e.symm).det.natAbs =
      2 ^ ((Γ.restrictEdges T).pseudoTreeCompCount + (Γ.restrictEdges T).loopTreeCompCount) := by
  let _ : Fintype T := Fintype.ofFinite T
  classical
  have hPF := isSignedPseudoForest_of_isInvertibleBasisSubmatrix hInv
  rw [← square_minorGcd_transpose_eq_natAbs_det (basisIncidenceMatrix Γ τ T) e,
    minorGcd_transpose_basisIncidence Γ τ T hPF]

end Helpers

/-! ### 2. Sufficiency and Necessity of Lemma 17 -/

section BinetIntegrality

/-- **Lemma 17, Condition (a) $\implies$ Integral Binet Matrix**: if every connected component of
`Γ.restrictEdges T` is a halfedge-tree, then `IsIntegralBinet Γ τ T`. -/
theorem isIntegralBinet_of_all_isHalfedgeTree {V E : Type*} [Finite V] [DecidableEq V] [Finite E]
    [DecidableEq E] {Γ : SignedBidirectedGraph V E} [IsLooplessLinks Γ]
    {τ : E → Bool} {T : Set E} (hInv : IsInvertibleBasisSubmatrix Γ τ T)
    (hall : ∀ K : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent,
      ((Γ.restrictEdges T).induceComponent K).IsHalfedgeTree) :
    IsIntegralBinet Γ τ T := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite T
  classical
  let ΓT := Γ.restrictEdges T
  have hpc0 : ΓT.pseudoTreeCompCount = 0 := by
    have hs : {K : ΓT.toLinkGraph.ConnectedComponent |
        (ΓT.induceComponent K).IsSignedPseudoTree} = ∅ := by
      ext K; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hP
      obtain ⟨e, he, _⟩ := (hall K).2.2.1
      exact hP.2.1 ⟨e, he⟩
    rw [pseudoTreeCompCount_eq_ncard, hs, Set.ncard_empty]
  have hlc0 : ΓT.loopTreeCompCount = 0 := by
    have hs : {K : ΓT.toLinkGraph.ConnectedComponent |
        (ΓT.induceComponent K).IsLoopTree} = ∅ := by
      ext K; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hL
      obtain ⟨e, he, _⟩ := hL.2.2.2
      exact (hall K).2.2.2 ⟨e, he⟩
    rw [loopTreeCompCount_eq_ncard, hs, Set.ncard_empty]
  let e : T ≃ V := Fintype.equivOfCardEq hInv.card_eq
  let M_sq : Matrix V V ℤ := (basisIncidenceMatrix Γ τ T).submatrix id e.symm
  have hdet_nat : M_sq.det.natAbs = 1 := by
    have h := natAbs_det_basisIncidence_eq Γ τ hInv e
    rwa [hpc0, hlc0, add_zero, pow_zero] at h
  have hdet_sq : M_sq.det * M_sq.det = 1 := by
    rcases Int.natAbs_eq_iff.mp hdet_nat with h | h <;> simp [h]
  rw [isIntegralBinet_iff_forall_exists_mulVec hInv]
  intro r
  let y : V → ℤ := (nonBasisIncidenceMatrix Γ τ T).col r
  let x : T → ℤ := fun t ↦ (M_sq.det • (M_sq.adjugate *ᵥ y)) (e t)
  refine ⟨x, ?_⟩
  have hmul : M_sq *ᵥ (M_sq.det • (M_sq.adjugate *ᵥ y)) = y := by
    calc M_sq *ᵥ (M_sq.det • (M_sq.adjugate *ᵥ y))
        = M_sq.det • (M_sq *ᵥ (M_sq.adjugate *ᵥ y)) := Matrix.mulVec_smul _ _ _
      _ = M_sq.det • ((M_sq * M_sq.adjugate) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
      _ = M_sq.det • ((M_sq.det • (1 : Matrix V V ℤ)) *ᵥ y) := by rw [Matrix.mul_adjugate]
      _ = M_sq.det • (M_sq.det • y) := by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (M_sq.det * M_sq.det) • y := smul_smul _ _ _
      _ = y := by rw [hdet_sq, one_smul]
  ext v
  let w : V → ℤ := M_sq.det • (M_sq.adjugate *ᵥ y)
  calc (basisIncidenceMatrix Γ τ T *ᵥ x) v
      = ∑ t : T, basisIncidenceMatrix Γ τ T v t * w (e t) := rfl
    _ = ∑ t : T, basisIncidenceMatrix Γ τ T v (e.symm (e t)) * w (e t) :=
        Finset.sum_congr rfl fun t _ ↦ by rw [e.symm_apply_apply]
    _ = ∑ u : V, basisIncidenceMatrix Γ τ T v (e.symm u) * w u :=
        e.sum_comp (fun u ↦ basisIncidenceMatrix Γ τ T v (e.symm u) * w u)
    _ = (M_sq *ᵥ w) v := rfl
    _ = y v := congrFun hmul v

private lemma exists_even_diff_walk_of_link_walk {V E : Type*} [DecidableEq V]
    {Γ : SignedBidirectedGraph V E} [IsLooplessLinks Γ]
    (τ : E → Bool) (T : Set E) [Fintype T] {u v : V}
    (w : (Γ.restrictEdges T).toLinkGraph.Walk u v) :
    ∃ (x : T → ℤ) (q : V → ℤ),
      basisIncidenceMatrix Γ τ T *ᵥ x = (Pi.single u (1 : ℤ) - Pi.single v 1) + (2 : ℤ) • q := by
  classical
  induction w with
  | nil =>
    exact ⟨0, 0, by simp [Matrix.mulVec_zero, sub_self]⟩
  | @cons a c b f hfc w' ih =>
    obtain ⟨x', q', ih'⟩ := ih
    have hlink : Γ.toLinkGraph.IsLink f.1 a c :=
      (Γ.toLinkGraph_restrictEdges_isLink T f a c).mp hfc
    have hac : a ≠ c :=
      Graph.loopless_iff_forall_ne_of_adj.mp Γ.toLinkGraph_loopless a c ⟨f.1, hlink⟩
    have hdiff : ∃ q₀ : V → ℤ,
        (basisIncidenceMatrix Γ τ T).col f =
          (Pi.single a (1 : ℤ) - Pi.single c 1) + (2 : ℤ) • q₀ := by
      have hcol : ∀ x : V, ∃ k : ℤ,
          basisIncidenceMatrix Γ τ T x f -
            ((Pi.single a (1 : ℤ) - Pi.single c (1 : ℤ) : V → ℤ) x) = 2 * k := by
        intro x
        rw [SignedBidirectedGraph.toLinkGraph_isLink] at hlink
        rcases hlink with (h | h) | (h | h)
        · rw [basisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply,
            Γ.incidenceCol_posLink τ h x]
          rcases τ f.1 <;> by_cases hxa : x = a <;> by_cases hxc : x = c <;>
            simp only [hxa, hxc, hac, hac.symm, ↓reduceIte,
              SignedBidirectedGraph.orientSign_true, SignedBidirectedGraph.orientSign_false,
              Pi.sub_apply, Pi.single_apply] <;>
            first | exact ⟨0, by decide⟩ | exact ⟨-1, by decide⟩ | exact ⟨1, by decide⟩
        · rw [basisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply,
            Γ.incidenceCol_posLink τ h x]
          rcases τ f.1 <;> by_cases hxa : x = a <;> by_cases hxc : x = c <;>
            simp only [hxa, hxc, hac, hac.symm, ↓reduceIte,
              SignedBidirectedGraph.orientSign_true, SignedBidirectedGraph.orientSign_false,
              Pi.sub_apply, Pi.single_apply] <;>
            first | exact ⟨0, by decide⟩ | exact ⟨-1, by decide⟩ | exact ⟨1, by decide⟩
        · rw [basisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply,
            Γ.incidenceCol_negLink τ h x]
          rcases τ f.1 <;> by_cases hxa : x = a <;> by_cases hxc : x = c <;>
            simp only [hxa, hxc, hac, hac.symm, ↓reduceIte,
              SignedBidirectedGraph.orientSign_true, SignedBidirectedGraph.orientSign_false,
              Pi.sub_apply, Pi.single_apply] <;>
            first | exact ⟨0, by decide⟩ | exact ⟨-1, by decide⟩ | exact ⟨1, by decide⟩
        · rw [basisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply,
            Γ.incidenceCol_negLink τ h x]
          rcases τ f.1 <;> by_cases hxa : x = a <;> by_cases hxc : x = c <;>
            simp only [hxa, hxc, hac, hac.symm, ↓reduceIte,
              SignedBidirectedGraph.orientSign_true, SignedBidirectedGraph.orientSign_false,
              Pi.sub_apply, Pi.single_apply] <;>
            first | exact ⟨0, by decide⟩ | exact ⟨-1, by decide⟩ | exact ⟨1, by decide⟩
      choose q₀ hq₀ using hcol
      refine ⟨q₀, funext fun x ↦ ?_⟩
      have hx := hq₀ x
      change basisIncidenceMatrix Γ τ T x f -
        ((Pi.single a (1 : ℤ) - Pi.single c (1 : ℤ) : V → ℤ) x) = 2 * q₀ x at hx
      simp only [Matrix.col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      omega
    obtain ⟨q₀, hq₀⟩ := hdiff
    have hsingle : basisIncidenceMatrix Γ τ T *ᵥ Pi.single f (1 : ℤ) =
        (basisIncidenceMatrix Γ τ T).col f := by
      ext v
      rw [Matrix.mulVec, dotProduct, Matrix.col_apply,
        Finset.sum_eq_single f (fun t _ ht ↦ by simp [Pi.single_eq_of_ne ht])
          (fun hm ↦ absurd (Finset.mem_univ f) hm),
        Pi.single_eq_same, mul_one]
    refine ⟨Pi.single f 1 + x', q₀ + q', ?_⟩
    rw [Matrix.mulVec_add, hsingle, hq₀, ih']
    ext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Lemma 17, Condition (b) $\implies$ Integral Binet Matrix**: if `Γ` has no halfedges and
`Γ.restrictEdges T` is connected, then `IsIntegralBinet Γ τ T`. -/
theorem isIntegralBinet_of_connected_no_halfedge {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] [DecidableEq E] {Γ : SignedBidirectedGraph V E}
    [IsLooplessLinks Γ] {τ : E → Bool} {T : Set E}
    (hInv : IsInvertibleBasisSubmatrix Γ τ T) (hnoH : ¬ Γ.HasHalfedge)
    (hconnT : (Γ.restrictEdges T).toLinkGraph.Connected) :
    IsIntegralBinet Γ τ T := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite T
  classical
  let ΓT := Γ.restrictEdges T
  obtain ⟨v₀⟩ := hconnT.nonempty
  let K₀ := ΓT.toLinkGraph.connectedComponentOf v₀ (Set.mem_univ _)
  have huniq : ∀ K : ΓT.toLinkGraph.ConnectedComponent, K = K₀ := fun K ↦
    let ⟨w, hw⟩ := K.property.nonempty
    Graph.ConnectedComponent.eq_of_mem_of_mem hw
      ((Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ _)).mpr
        (hconnT.reachable (Set.mem_univ v₀) (Set.mem_univ w)))
  have hnot_H : ¬ (ΓT.induceComponent K₀).IsHalfedgeTree := fun hH ↦ by
    obtain ⟨e, he, _⟩ := hH.2.2.1
    have he1 := (induceComponent_edge_spec' ΓT K₀ e).1.symm.trans he
    exact hnoH ⟨e.1.1, Γ.restrictEdges_edge T e.1 ▸ he1⟩
  have hnot_T : ¬ (ΓT.induceComponent K₀).IsSignedTree :=
    comp_not_isSignedTree_of_isInvertibleBasisSubmatrix hInv K₀
  have hPF := isSignedPseudoForest_of_isInvertibleBasisSubmatrix hInv
  have hsum_comp : ΓT.pseudoTreeCompCount + ΓT.loopTreeCompCount = 1 := by
    rcases (SignedBidirectedGraph.isSignedPseudoForest_def ΓT).mp hPF K₀ with hT | hH | hL | hP
    · exact absurd hT hnot_T
    · exact absurd hH hnot_H
    · have hP0 : ¬ (ΓT.induceComponent K₀).IsSignedPseudoTree := fun hp ↦ by
        obtain ⟨e, he, _⟩ := hL.2.2.2
        exact hp.2.2.1 ⟨e, he⟩
      have hs1 : {K | (ΓT.induceComponent K).IsSignedPseudoTree} = ∅ := by
        ext K; simp [huniq K, hP0]
      have hs2 : {K | (ΓT.induceComponent K).IsLoopTree} = {K₀} := by
        ext K; simp [huniq K, hL]
      rw [pseudoTreeCompCount_eq_ncard, loopTreeCompCount_eq_ncard,
        hs1, hs2, Set.ncard_empty, Set.ncard_singleton]
    · have hL0 : ¬ (ΓT.induceComponent K₀).IsLoopTree := fun hl ↦ by
        obtain ⟨e, he, _⟩ := hl.2.2.2
        exact hP.2.2.1 ⟨e, he⟩
      have hs1 : {K | (ΓT.induceComponent K).IsSignedPseudoTree} = {K₀} := by
        ext K; simp [huniq K, hP]
      have hs2 : {K | (ΓT.induceComponent K).IsLoopTree} = ∅ := by
        ext K; simp [huniq K, hL0]
      rw [pseudoTreeCompCount_eq_ncard, loopTreeCompCount_eq_ncard,
        hs1, hs2, Set.ncard_singleton, Set.ncard_empty]
  let e : T ≃ V := Fintype.equivOfCardEq hInv.card_eq
  let M_sq : Matrix V V ℤ := (basisIncidenceMatrix Γ τ T).submatrix id e.symm
  have hdet_nat : M_sq.det.natAbs = 2 := by
    have h := natAbs_det_basisIncidence_eq Γ τ hInv e
    rwa [hsum_comp, pow_one] at h
  let s : ℤ := if M_sq.det = 2 then 1 else -1
  have hs_det : s * M_sq.det = 2 := by
    rcases Int.natAbs_eq_iff.mp hdet_nat with h | h <;> simp [s, h]
  have htwo_mulVec : ∀ y : V → ℤ, ∃ z : T → ℤ, basisIncidenceMatrix Γ τ T *ᵥ z = (2 : ℤ) • y := by
    intro y
    refine ⟨fun t ↦ (s • (M_sq.adjugate *ᵥ y)) (e t), ?_⟩
    have hmul : M_sq *ᵥ (s • (M_sq.adjugate *ᵥ y)) = (2 : ℤ) • y := by
      calc M_sq *ᵥ (s • (M_sq.adjugate *ᵥ y))
          = s • (M_sq *ᵥ (M_sq.adjugate *ᵥ y)) := Matrix.mulVec_smul _ _ _
        _ = s • ((M_sq * M_sq.adjugate) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
        _ = s • ((M_sq.det • (1 : Matrix V V ℤ)) *ᵥ y) := by rw [Matrix.mul_adjugate]
        _ = s • (M_sq.det • y) := by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = (s * M_sq.det) • y := smul_smul _ _ _
        _ = (2 : ℤ) • y := by rw [hs_det]
    ext v
    let w : V → ℤ := s • (M_sq.adjugate *ᵥ y)
    calc (basisIncidenceMatrix Γ τ T *ᵥ fun t ↦ (s • (M_sq.adjugate *ᵥ y)) (e t)) v
        = ∑ t : T, basisIncidenceMatrix Γ τ T v t * w (e t) := rfl
      _ = ∑ t : T, basisIncidenceMatrix Γ τ T v (e.symm (e t)) * w (e t) :=
          Finset.sum_congr rfl fun t _ ↦ by rw [e.symm_apply_apply]
      _ = ∑ u : V, basisIncidenceMatrix Γ τ T v (e.symm u) * w u :=
          e.sum_comp (fun u ↦ basisIncidenceMatrix Γ τ T v (e.symm u) * w u)
      _ = (M_sq *ᵥ w) v := rfl
      _ = ((2 : ℤ) • y) v := congrFun hmul v
  rw [isIntegralBinet_iff_forall_exists_mulVec hInv]
  intro r
  cases hr : Γ.edge r.1 with
  | halfedge v => exact False.elim (hnoH ⟨r.1, by rw [hr]; rfl⟩)
  | negLoop v =>
    let y : V → ℤ := SignedBidirectedGraph.orientSign (τ r.1) • Pi.single v 1
    obtain ⟨z, hz⟩ := htwo_mulVec y
    refine ⟨z, hz.trans ?_⟩
    ext x
    rw [Matrix.col_apply, nonBasisIncidenceMatrix_apply,
      SignedBidirectedGraph.incidenceMatrix_apply, Γ.incidenceCol_negLoop τ hr x]
    simp [y, Pi.single_apply, mul_comm]
  | posLink u v =>
    have huv : u ≠ v := Γ.ne_of_posLink hr
    obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp (hconnT.reachable (Set.mem_univ u) (Set.mem_univ v))
    obtain ⟨x₀, q₀, hx₀⟩ := exists_even_diff_walk_of_link_walk τ T w
    have hcol : ∃ q₁ : V → ℤ,
        (nonBasisIncidenceMatrix Γ τ T).col r =
          (Pi.single u (1 : ℤ) - Pi.single v 1) + (2 : ℤ) • q₁ := by
      have hc : ∀ x : V, ∃ k : ℤ,
          (nonBasisIncidenceMatrix Γ τ T).col r x -
            ((Pi.single u (1 : ℤ) - Pi.single v (1 : ℤ) : V → ℤ) x) = 2 * k := fun x ↦ by
        rw [Matrix.col_apply, nonBasisIncidenceMatrix_apply,
          SignedBidirectedGraph.incidenceMatrix_apply, Γ.incidenceCol_posLink τ hr x]
        rcases τ r.1 <;> by_cases hxu : x = u <;> by_cases hxv : x = v <;>
          simp only [hxu, hxv, huv, huv.symm, ↓reduceIte,
            SignedBidirectedGraph.orientSign_true, SignedBidirectedGraph.orientSign_false,
            Pi.sub_apply, Pi.single_apply] <;>
          first | exact ⟨0, by decide⟩ | exact ⟨-1, by decide⟩ | exact ⟨1, by decide⟩
      choose q₁ hq₁ using hc
      refine ⟨q₁, funext fun x ↦ ?_⟩
      have hx := hq₁ x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      omega
    obtain ⟨q₁, hq₁⟩ := hcol
    obtain ⟨z, hz⟩ := htwo_mulVec (q₁ - q₀)
    refine ⟨x₀ + z, ?_⟩
    rw [Matrix.mulVec_add, hx₀, hz, hq₁]
    ext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  | negLink u v =>
    have huv : u ≠ v := Γ.ne_of_negLink hr
    obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp (hconnT.reachable (Set.mem_univ u) (Set.mem_univ v))
    obtain ⟨x₀, q₀, hx₀⟩ := exists_even_diff_walk_of_link_walk τ T w
    have hcol : ∃ q₁ : V → ℤ,
        (nonBasisIncidenceMatrix Γ τ T).col r =
          (Pi.single u (1 : ℤ) - Pi.single v 1) + (2 : ℤ) • q₁ := by
      have hc : ∀ x : V, ∃ k : ℤ,
          (nonBasisIncidenceMatrix Γ τ T).col r x -
            ((Pi.single u (1 : ℤ) - Pi.single v (1 : ℤ) : V → ℤ) x) = 2 * k := fun x ↦ by
        rw [Matrix.col_apply, nonBasisIncidenceMatrix_apply,
          SignedBidirectedGraph.incidenceMatrix_apply, Γ.incidenceCol_negLink τ hr x]
        rcases τ r.1 <;> by_cases hxu : x = u <;> by_cases hxv : x = v <;>
          simp only [hxu, hxv, huv, huv.symm, ↓reduceIte,
            SignedBidirectedGraph.orientSign_true, SignedBidirectedGraph.orientSign_false,
            Pi.sub_apply, Pi.single_apply] <;>
          first | exact ⟨0, by decide⟩ | exact ⟨-1, by decide⟩ | exact ⟨1, by decide⟩
      choose q₁ hq₁ using hc
      refine ⟨q₁, funext fun x ↦ ?_⟩
      have hx := hq₁ x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      omega
    obtain ⟨q₁, hq₁⟩ := hcol
    obtain ⟨z, hz⟩ := htwo_mulVec (q₁ - q₀)
    refine ⟨x₀ + z, ?_⟩
    rw [Matrix.mulVec_add, hx₀, hz, hq₁]
    ext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma even_sum_basisIncidence_over_comp {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] {Γ : SignedBidirectedGraph V E} [IsLooplessLinks Γ]
    (τ : E → Bool) (T : Set E) [Fintype T]
    (K₀ : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent)
    (hnoH_K : ¬ ((Γ.restrictEdges T).induceComponent K₀).HasHalfedge)
    (x : T → ℤ) :
    Even (∑ v ∈ (Set.toFinite V(K₀.1)).toFinset, (basisIncidenceMatrix Γ τ T *ᵥ x) v) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite E
  classical
  let S : Finset V := (Set.toFinite V(K₀.1)).toFinset
  have hswap : (∑ v ∈ S, (basisIncidenceMatrix Γ τ T *ᵥ x) v) =
      ∑ t : T, (∑ v ∈ S, basisIncidenceMatrix Γ τ T v t) * x t := by
    simp_rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hswap]
  apply Finset.even_sum
  intro t _
  apply Even.mul_right
  by_cases htK : t ∈ (Γ.restrictEdges T).compEdges K₀
  · have hnot_half : (Γ.edge t.1).isHalfedge = false := by
      by_contra htf
      have hfl : (Γ.edge t.1).isHalfedge = true := by
        cases h : (Γ.edge t.1).isHalfedge <;> simp_all
      have hspec := (induceComponent_edge_spec' (Γ.restrictEdges T) K₀ ⟨t, htK⟩).1
      exact hnoH_K ⟨⟨t, htK⟩, hspec.trans (Γ.restrictEdges_edge T t ▸ hfl)⟩
    have hmemS : ∀ v : V, (Γ.edge t.1).IsIncident v → v ∈ S := fun v hv ↦
      (Set.Finite.mem_toFinset _).mpr (htK v hv)
    cases hed : Γ.edge t.1 with
    | halfedge _ => rw [hed] at hnot_half; cases hnot_half
    | negLoop v =>
      have hvS : v ∈ S := hmemS v (by rw [hed]; rfl)
      rw [Finset.sum_eq_single v (fun w _ hne ↦ by
          rw [basisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply,
            Γ.incidenceCol_negLoop τ hed w, ite_eq_right_iff.mpr fun h' ↦ absurd h' hne])
        (fun hm ↦ absurd hvS hm)]
      rw [basisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply,
        Γ.incidenceCol_negLoop τ hed v, ite_eq_left_iff.mpr fun h' ↦ absurd rfl h']
      exact ⟨SignedBidirectedGraph.orientSign (τ t.1), two_mul _⟩
    | posLink u v =>
      have huv : u ≠ v := Γ.ne_of_posLink hed
      have huS : u ∈ S := hmemS u (by rw [hed]; exact Or.inl rfl)
      have hvS : v ∈ S := hmemS v (by rw [hed]; exact Or.inr rfl)
      have hsum_uv : (∑ w ∈ S, basisIncidenceMatrix Γ τ T w t) =
          basisIncidenceMatrix Γ τ T u t + basisIncidenceMatrix Γ τ T v t := by
        rw [← Finset.add_sum_erase S _ huS,
          ← Finset.add_sum_erase (S.erase u) _ (Finset.mem_erase.mpr ⟨huv.symm, hvS⟩)]
        have hzero : (∑ w ∈ (S.erase u).erase v, basisIncidenceMatrix Γ τ T w t) = 0 :=
          Finset.sum_eq_zero fun w hw ↦ by
            have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
            have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
            rw [basisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply,
              Γ.incidenceCol_posLink τ hed w,
              ite_eq_right_iff.mpr fun h' ↦ absurd h' hwu,
              ite_eq_right_iff.mpr fun h' ↦ absurd h' hwv, sub_zero]
        rw [hzero, add_zero]
      rw [hsum_uv]
      simp only [basisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply,
        Γ.incidenceCol_posLink τ hed, ↓reduceIte, huv, huv.symm]
      ring_nf; exact Even.zero
    | negLink u v =>
      have huv : u ≠ v := Γ.ne_of_negLink hed
      have huS : u ∈ S := hmemS u (by rw [hed]; exact Or.inl rfl)
      have hvS : v ∈ S := hmemS v (by rw [hed]; exact Or.inr rfl)
      have hsum_uv : (∑ w ∈ S, basisIncidenceMatrix Γ τ T w t) =
          basisIncidenceMatrix Γ τ T u t + basisIncidenceMatrix Γ τ T v t := by
        rw [← Finset.add_sum_erase S _ huS,
          ← Finset.add_sum_erase (S.erase u) _ (Finset.mem_erase.mpr ⟨huv.symm, hvS⟩)]
        have hzero : (∑ w ∈ (S.erase u).erase v, basisIncidenceMatrix Γ τ T w t) = 0 :=
          Finset.sum_eq_zero fun w hw ↦ by
            have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
            have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
            rw [basisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply,
              Γ.incidenceCol_negLink τ hed w,
              ite_eq_right_iff.mpr fun h' ↦ absurd h' hwu,
              ite_eq_right_iff.mpr fun h' ↦ absurd h' hwv, add_zero]
        rw [hzero, add_zero]
      rw [hsum_uv]
      simp only [basisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply,
        Γ.incidenceCol_negLink τ hed, ↓reduceIte, huv, huv.symm]
      exact ⟨SignedBidirectedGraph.orientSign (τ t.1), by ring⟩
  · have hzero : (∑ v ∈ S, basisIncidenceMatrix Γ τ T v t) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        rw [basisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply]
        refine Γ.incidenceCol_eq_zero_of_not_isIncident τ fun hinc ↦ htK ?_
        have hv_mem : v ∈ V(K₀.1) := (Set.Finite.mem_toFinset _).mp hv
        have hcomp : t ∈ (Γ.restrictEdges T).compEdges
            ((Γ.restrictEdges T).toLinkGraph.connectedComponentOf v (Set.mem_univ _)) := by
          intro x hx
          rw [Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ _)]
          by_cases hxv : x = v
          · exact hxv ▸ Graph.Reachable.refl (Set.mem_univ _)
          · rw [Γ.restrictEdges_edge] at hx
            cases hed : Γ.edge t.1 with
            | negLoop a =>
              rw [hed] at hinc hx
              exact False.elim (hxv (hx.trans hinc.symm))
            | halfedge a =>
              rw [hed] at hinc hx
              exact False.elim (hxv (hx.trans hinc.symm))
            | posLink a b =>
              rw [hed] at hinc hx
              have hlink : (Γ.restrictEdges T).toLinkGraph.IsLink t v x := by
                rw [SignedBidirectedGraph.toLinkGraph_restrictEdges_isLink,
                  SignedBidirectedGraph.toLinkGraph_isLink, hed]
                rcases hinc with rfl | rfl <;> rcases hx with rfl | rfl
                · exact absurd rfl hxv
                · exact Or.inl (Or.inl rfl)
                · exact Or.inl (Or.inr rfl)
                · exact absurd rfl hxv
              exact hlink.reachable
            | negLink a b =>
              rw [hed] at hinc hx
              have hlink : (Γ.restrictEdges T).toLinkGraph.IsLink t v x := by
                rw [SignedBidirectedGraph.toLinkGraph_restrictEdges_isLink,
                  SignedBidirectedGraph.toLinkGraph_isLink, hed]
                rcases hinc with rfl | rfl <;> rcases hx with rfl | rfl
                · exact absurd rfl hxv
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · exact absurd rfl hxv
              exact hlink.reachable
        rwa [← K₀.eq_connectedComponentOf hv_mem] at hcomp
    rw [hzero]
    exact Even.zero

private lemma walk_exists_crossing_isLink {V E : Type*} {G : Graph V E} {S : Set V}
    {u w : V} (p : G.Walk u w) (hu : u ∈ S) (hw : w ∉ S) :
    ∃ e a b, G.IsLink e a b ∧ a ∈ S ∧ b ∉ S := by
  induction p with
  | nil => exact absurd hu hw
  | @cons a c b e hac q ih =>
    by_cases hc : c ∈ S
    · exact ih hc hw
    · exact ⟨e, a, c, hac, hu, hc⟩

/-- **Lemma 17, Necessity ($\implies$)** under the Section 6 connectedness assumption: if `Γ` is
connected, `IsInvertibleBasisSubmatrix Γ τ T`, and `IsIntegralBinet Γ τ T`, then either every
component of `Γ.restrictEdges T` is a halfedge-tree or `Γ` has no halfedges and `Γ.restrictEdges T`
is connected. -/
theorem halfedge_or_connected_of_isIntegralBinet {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] [DecidableEq E] {Γ : SignedBidirectedGraph V E}
    [IsLooplessLinks Γ] {τ : E → Bool} {T : Set E}
    (hconn : Γ.toLinkGraph.Connected) (hInv : IsInvertibleBasisSubmatrix Γ τ T)
    (hInt : IsIntegralBinet Γ τ T) :
    (∀ K : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent,
      ((Γ.restrictEdges T).induceComponent K).IsHalfedgeTree) ∨
      (¬ Γ.HasHalfedge ∧ (Γ.restrictEdges T).toLinkGraph.Connected) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite T
  classical
  let ΓT := Γ.restrictEdges T
  by_contra! hneither
  rcases hneither with ⟨hnot_all_H, hnot_b⟩
  obtain ⟨K₀, hK₀_notH⟩ := hnot_all_H
  have hPF := isSignedPseudoForest_of_isInvertibleBasisSubmatrix hInv
  have hK₀_noH : ¬ (ΓT.induceComponent K₀).HasHalfedge := by
    rcases (SignedBidirectedGraph.isSignedPseudoForest_def ΓT).mp hPF K₀ with
      hT | hH | hL | hP
    · exact absurd hT (comp_not_isSignedTree_of_isInvertibleBasisSubmatrix hInv K₀)
    · exact absurd hH hK₀_notH
    · exact hL.2.2.1
    · exact hP.2.1
  let S : Finset V := (Set.toFinite V(K₀.1)).toFinset
  have heven_all : ∀ r : (Tᶜ : Set E),
      Even (∑ v ∈ S, (nonBasisIncidenceMatrix Γ τ T) v r) := by
    intro r
    obtain ⟨x, hx⟩ := (isIntegralBinet_iff_forall_exists_mulVec hInv).mp hInt r
    have hcol_eq : (∑ v ∈ S, (nonBasisIncidenceMatrix Γ τ T) v r) =
        ∑ v ∈ S, (basisIncidenceMatrix Γ τ T *ᵥ x) v :=
      Finset.sum_congr rfl fun v _ ↦ (congrFun hx v).symm
    rw [hcol_eq]
    exact even_sum_basisIncidence_over_comp τ T K₀ hK₀_noH x
  by_cases hV_univ : V(K₀.1) = Set.univ
  · obtain ⟨v₀, _⟩ := hconn.nonempty
    have hconnT : ΓT.toLinkGraph.Connected := by
      rw [SignedBidirectedGraph.toLinkGraph_connected_iff]
      refine ⟨⟨v₀⟩, fun u v ↦ ?_⟩
      have hru : u ∈ V(K₀.1) := hV_univ ▸ Set.mem_univ u
      have hrv : v ∈ V(K₀.1) := hV_univ ▸ Set.mem_univ v
      exact ((K₀.property.connected.reachable hru hrv).mono K₀.property.le)
    have hHasH : Γ.HasHalfedge := by
      by_contra hnoH
      exact hnot_b hnoH hconnT
    obtain ⟨e_h, he_h⟩ := hHasH
    cases hed : Γ.edge e_h with
    | posLink _ _ | negLink _ _ | negLoop _ => rw [hed] at he_h; cases he_h
    | halfedge v_h =>
      have he_notT : e_h ∉ T := by
        intro heT
        have hv_mem : v_h ∈ V(K₀.1) := hV_univ ▸ Set.mem_univ v_h
        have hcomp : ⟨e_h, heT⟩ ∈ ΓT.compEdges K₀ := by
          intro x hx
          have hxv : x = v_h := by
            rw [Γ.restrictEdges_edge T ⟨e_h, heT⟩, hed] at hx
            exact hx
          exact hxv ▸ hv_mem
        have hspec := (induceComponent_edge_spec' ΓT K₀ ⟨⟨e_h, heT⟩, hcomp⟩).1
        refine hK₀_noH ⟨⟨⟨e_h, heT⟩, hcomp⟩, hspec.trans ?_⟩
        rw [Γ.restrictEdges_edge T ⟨e_h, heT⟩, hed]; rfl
      have hsum_eh : (∑ v ∈ S, (nonBasisIncidenceMatrix Γ τ T) v ⟨e_h, he_notT⟩) =
          SignedBidirectedGraph.orientSign (τ e_h) := by
        have hvS : v_h ∈ S := (Set.Finite.mem_toFinset _).mpr (hV_univ ▸ Set.mem_univ _)
        rw [Finset.sum_eq_single v_h (fun w _ hne ↦ by
            rw [nonBasisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply,
              Γ.incidenceCol_halfedge τ hed w, ite_eq_right_iff.mpr fun h' ↦ absurd h' hne])
          (fun hm ↦ absurd hvS hm)]
        rw [nonBasisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply,
          Γ.incidenceCol_halfedge τ hed v_h, ite_eq_left_iff.mpr fun h' ↦ absurd rfl h']
      have hev := heven_all ⟨e_h, he_notT⟩
      rw [hsum_eh] at hev
      rcases hev with ⟨k, hk⟩
      cases hτ : τ e_h with
      | true =>
        rw [hτ, SignedBidirectedGraph.orientSign_true] at hk
        omega
      | false =>
        rw [hτ, SignedBidirectedGraph.orientSign_false] at hk
        omega
  · have hex_notMem : ∃ w₀ : V, w₀ ∉ V(K₀.1) := by
      by_contra! hall
      exact hV_univ (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨w₀, hw₀⟩ := hex_notMem
    obtain ⟨u₀, hu₀⟩ := K₀.property.nonempty
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp
      (hconn.reachable (Set.mem_univ u₀) (Set.mem_univ w₀))
    obtain ⟨e, a, b, heab, haK, hbK⟩ := walk_exists_crossing_isLink p hu₀ hw₀
    have he_notT : e ∉ T := fun heT ↦ hbK <| by
      have hlinkT : ΓT.toLinkGraph.IsLink ⟨e, heT⟩ a b :=
        (Γ.toLinkGraph_restrictEdges_isLink T ⟨e, heT⟩ a b).mpr heab
      exact K₀.property.isClosedSubgraph.mem_vertexSet_of_reachable haK hlinkT.reachable
    have haS : a ∈ S := (Set.Finite.mem_toFinset _).mpr haK
    have hbS : b ∉ S := fun hb ↦ hbK ((Set.Finite.mem_toFinset _).mp hb)
    have hodd : ¬ Even (∑ v ∈ S, (nonBasisIncidenceMatrix Γ τ T) v ⟨e, he_notT⟩) := by
      rw [SignedBidirectedGraph.toLinkGraph_isLink] at heab
      rcases heab with (h | h) | (h | h)
      · have hsum : (∑ v ∈ S, (nonBasisIncidenceMatrix Γ τ T) v ⟨e, he_notT⟩) =
            SignedBidirectedGraph.orientSign (τ e) := by
          rw [Finset.sum_eq_single a (fun w hw hne ↦ by
              have hwb : w ≠ b := fun hwb ↦ hbS (hwb ▸ hw)
              rw [nonBasisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply,
                Γ.incidenceCol_posLink τ h w,
                ite_eq_right_iff.mpr fun h' ↦ absurd h' hne,
                ite_eq_right_iff.mpr fun h' ↦ absurd h' hwb, sub_zero])
            (fun hm ↦ absurd haS hm)]
          have hab : a ≠ b := Γ.ne_of_posLink h
          rw [nonBasisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply,
            Γ.incidenceCol_posLink τ h a,
            ite_eq_left_iff.mpr fun h' ↦ absurd rfl h',
            ite_eq_right_iff.mpr fun h' ↦ absurd h' hab, sub_zero]
        rw [hsum]
        cases τ e <;>
          simp only [SignedBidirectedGraph.orientSign_true,
            SignedBidirectedGraph.orientSign_false] <;>
          rintro ⟨k, hk⟩ <;> omega
      · have hsum : (∑ v ∈ S, (nonBasisIncidenceMatrix Γ τ T) v ⟨e, he_notT⟩) =
            -SignedBidirectedGraph.orientSign (τ e) := by
          rw [Finset.sum_eq_single a (fun w hw hne ↦ by
              have hwb : w ≠ b := fun hwb ↦ hbS (hwb ▸ hw)
              rw [nonBasisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply,
                Γ.incidenceCol_posLink τ h w,
                ite_eq_right_iff.mpr fun h' ↦ absurd h' hwb,
                ite_eq_right_iff.mpr fun h' ↦ absurd h' hne, sub_zero])
            (fun hm ↦ absurd haS hm)]
          have hab : a ≠ b := (Γ.ne_of_posLink h).symm
          rw [nonBasisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply,
            Γ.incidenceCol_posLink τ h a,
            ite_eq_right_iff.mpr fun h' ↦ absurd h' hab,
            ite_eq_left_iff.mpr fun h' ↦ absurd rfl h', zero_sub]
        rw [hsum]
        cases τ e <;>
          simp only [SignedBidirectedGraph.orientSign_true,
            SignedBidirectedGraph.orientSign_false, neg_neg] <;>
          rintro ⟨k, hk⟩ <;> omega
      · have hsum : (∑ v ∈ S, (nonBasisIncidenceMatrix Γ τ T) v ⟨e, he_notT⟩) =
            SignedBidirectedGraph.orientSign (τ e) := by
          rw [Finset.sum_eq_single a (fun w hw hne ↦ by
              have hwb : w ≠ b := fun hwb ↦ hbS (hwb ▸ hw)
              rw [nonBasisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply,
                Γ.incidenceCol_negLink τ h w,
                ite_eq_right_iff.mpr fun h' ↦ absurd h' hne,
                ite_eq_right_iff.mpr fun h' ↦ absurd h' hwb, add_zero])
            (fun hm ↦ absurd haS hm)]
          have hab : a ≠ b := Γ.ne_of_negLink h
          rw [nonBasisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply,
            Γ.incidenceCol_negLink τ h a,
            ite_eq_left_iff.mpr fun h' ↦ absurd rfl h',
            ite_eq_right_iff.mpr fun h' ↦ absurd h' hab, add_zero]
        rw [hsum]
        cases τ e <;>
          simp only [SignedBidirectedGraph.orientSign_true,
            SignedBidirectedGraph.orientSign_false] <;>
          rintro ⟨k, hk⟩ <;> omega
      · have hsum : (∑ v ∈ S, (nonBasisIncidenceMatrix Γ τ T) v ⟨e, he_notT⟩) =
            SignedBidirectedGraph.orientSign (τ e) := by
          rw [Finset.sum_eq_single a (fun w hw hne ↦ by
              have hwb : w ≠ b := fun hwb ↦ hbS (hwb ▸ hw)
              rw [nonBasisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply,
                Γ.incidenceCol_negLink τ h w,
                ite_eq_right_iff.mpr fun h' ↦ absurd h' hwb,
                ite_eq_right_iff.mpr fun h' ↦ absurd h' hne, add_zero])
            (fun hm ↦ absurd haS hm)]
          have hab : a ≠ b := (Γ.ne_of_negLink h).symm
          rw [nonBasisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply,
            Γ.incidenceCol_negLink τ h a,
            ite_eq_right_iff.mpr fun h' ↦ absurd h' hab,
            ite_eq_left_iff.mpr fun h' ↦ absurd rfl h', zero_add]
        rw [hsum]
        cases τ e <;>
          simp only [SignedBidirectedGraph.orientSign_true,
            SignedBidirectedGraph.orientSign_false] <;>
          rintro ⟨k, hk⟩ <;> omega
    exact hodd (heven_all ⟨e, he_notT⟩)

/-- **Appa--Kotnyek Binet Matrix Integrality Criterion** (`\label{lem:integral}`,
[Appa--Kotnyek, Lemma 17]; `arXiv:2409.15227v2`, lines 1124–1132): for a connected signed graph `Γ`
with invertible basis submatrix `T`, the Binet matrix `binetMatrix Γ τ T` is integral if and only if
either every component of `Γ.restrictEdges T` is a halfedge-tree or `Γ` has no halfedges and `T`
spans one connected component. -/
theorem isIntegralBinet_iff_halfedge_or_connected {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] [DecidableEq E] {Γ : SignedBidirectedGraph V E}
    [IsLooplessLinks Γ] {τ : E → Bool} {T : Set E}
    (hconn : Γ.toLinkGraph.Connected) (hInv : IsInvertibleBasisSubmatrix Γ τ T) :
    IsIntegralBinet Γ τ T ↔
      (∀ K : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent,
        ((Γ.restrictEdges T).induceComponent K).IsHalfedgeTree) ∨
        (¬ Γ.HasHalfedge ∧ (Γ.restrictEdges T).toLinkGraph.Connected) :=
  ⟨halfedge_or_connected_of_isIntegralBinet hconn hInv, fun h ↦
    h.elim (isIntegralBinet_of_all_isHalfedgeTree hInv)
      (fun ⟨hnoH, hconnT⟩ ↦ isIntegralBinet_of_connected_no_halfedge hInv hnoH hconnT)⟩

end BinetIntegrality

/-! ### 3. Existence of Connected Integral Binet Bases (`arXiv:2409.15227v2`, lines 1134–1137) -/

section ConnectedIntegralBasisExistence

private def liftWalkPred {V E V' E' : Type*} {G : Graph V E} {H : Graph V' E'}
    (fV : V → V') (fE : E → E') (P : E → Prop)
    (hlink : ∀ e a b, P e → G.IsLink e a b → H.IsLink (fE e) (fV a) (fV b)) :
    ∀ {a b : V} (q : G.Walk a b), (∀ e ∈ q.edges, P e) → H.Walk (fV a) (fV b)
  | _, _, .nil, _ => .nil
  | _, _, .cons e h w, hq =>
    .cons (fE e) (hlink e _ _ (hq e (by rw [Graph.Walk.edges_cons]; simp)) h)
      (liftWalkPred fV fE P hlink w fun g hg ↦ hq g (by rw [Graph.Walk.edges_cons]; simp [hg]))

private lemma liftWalkPred_edges {V E V' E' : Type*} {G : Graph V E} {H : Graph V' E'}
    (fV : V → V') (fE : E → E') (P : E → Prop)
    (hlink : ∀ e a b, P e → G.IsLink e a b → H.IsLink (fE e) (fV a) (fV b))
    {a b : V} (q : G.Walk a b) (hq : ∀ e ∈ q.edges, P e) :
    (liftWalkPred fV fE P hlink q hq).edges = q.edges.map fE := by
  induction q with
  | nil => simp [liftWalkPred, Graph.Walk.edges_nil]
  | cons _ _ _ ih => simp [liftWalkPred, Graph.Walk.edges_cons, ih]

private lemma liftWalkPred_nil_iff {V E V' E' : Type*} {G : Graph V E} {H : Graph V' E'}
    (fV : V → V') (fE : E → E') (P : E → Prop)
    (hlink : ∀ e a b, P e → G.IsLink e a b → H.IsLink (fE e) (fV a) (fV b))
    {u : V} (q : G.Walk u u) (hq : ∀ e ∈ q.edges, P e) :
    liftWalkPred fV fE P hlink q hq = .nil ↔ q = .nil := by
  refine ⟨fun h ↦ (Graph.Walk.edges_eq_nil.mp ?_).eq_nil, ?_⟩
  · have h' := congrArg Graph.Walk.edges h
    rw [liftWalkPred_edges, Graph.Walk.edges_nil, List.map_eq_nil_iff] at h'
    exact h'
  · rintro rfl
    rfl

private lemma liftWalkPred_support {V E V' E' : Type*} {G : Graph V E} {H : Graph V' E'}
    (fV : V → V') (fE : E → E') (P : E → Prop)
    (hlink : ∀ e a b, P e → G.IsLink e a b → H.IsLink (fE e) (fV a) (fV b))
    {a b : V} (q : G.Walk a b) (hq : ∀ e ∈ q.edges, P e) :
    (liftWalkPred fV fE P hlink q hq).support = q.support.map fV := by
  induction q with
  | nil => simp [liftWalkPred, Graph.Walk.support_nil]
  | cons _ _ _ ih => simp [liftWalkPred, Graph.Walk.support_cons, ih]

private lemma liftWalkPred_isCycle {V E V' E' : Type*} {G : Graph V E} {H : Graph V' E'}
    (fV : V → V') (fE : E → E') (P : E → Prop)
    (hlink : ∀ e a b, P e → G.IsLink e a b → H.IsLink (fE e) (fV a) (fV b))
    (hfV : Function.Injective fV) (hfE : Function.Injective fE)
    {u : V} (q : G.Walk u u) (hq : ∀ e ∈ q.edges, P e) (hcyc : q.IsCycle) :
    (liftWalkPred fV fE P hlink q hq).IsCycle := by
  rw [Graph.Walk.isCycle_def] at hcyc ⊢
  refine ⟨fun hnil ↦ hcyc.1 ((liftWalkPred_nil_iff fV fE P hlink q hq).mp hnil), ?_, ?_⟩
  · rw [liftWalkPred_edges]; exact hcyc.2.1.map hfE
  · rw [liftWalkPred_support, ← List.map_tail]; exact hcyc.2.2.map hfV

private lemma connected_and_isForest_restrict_spanningTree {V E : Type*}
    (Γ : SignedBidirectedGraph V E) {T_sp : Graph V E}
    (hT_sp : T_sp.IsSpanningTree Γ.toLinkGraph) :
    (Γ.toLinkGraph.restrict E(T_sp)).Connected ∧ (Γ.toLinkGraph.restrict E(T_sp)).IsForest := by
  let T₀ : Set E := E(T_sp)
  have hlink : ∀ e a b, T_sp.IsLink e a b → (Γ.toLinkGraph.restrict T₀).IsLink e a b :=
    fun e a b h ↦ (Γ.toLinkGraph.restrict_isLink T₀ e a b).mpr ⟨h.edge_mem, h.mono hT_sp.le⟩
  have hback : ∀ e a b, True → (Γ.toLinkGraph.restrict T₀).IsLink e a b → T_sp.IsLink e a b :=
    fun e a b _ h ↦ by
      rcases (Γ.toLinkGraph.restrict_isLink T₀ e a b).mp h with ⟨he, hG⟩
      exact (hT_sp.le.isLink_iff he).mpr hG
  have hV : V(Γ.toLinkGraph.restrict T₀) = V(T_sp) := by
    simp [hT_sp.vertexSet_eq, SignedBidirectedGraph.vertexSet_toLinkGraph]
  refine ⟨?_, ?_⟩
  · rw [Graph.connected_iff_forall_reachable]
    refine ⟨hV ▸ hT_sp.isTree.connected.nonempty, fun x y hx hy ↦ ?_⟩
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp
      (hT_sp.isTree.connected.reachable (hV ▸ hx) (hV ▸ hy))
    exact Graph.reachable_def.mpr
      ⟨hx, ⟨liftWalkPred id id (fun _ ↦ True) (fun e a b _ h ↦ hlink e a b h) p
        (fun _ _ ↦ trivial)⟩⟩
  · rw [Graph.isForest_def]
    intro u p hp
    have hcyc := liftWalkPred_isCycle id id (fun _ ↦ True) hback Function.injective_id
      Function.injective_id p (fun _ _ ↦ trivial) hp
    exact Graph.isForest_def.mp hT_sp.isTree.isForest _ hcyc

private lemma edges_mem_of_walk_insert_nonlink {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (T₀ : Set E) (e₀ : E) (hnl : (Γ.edge e₀).isLink = false) :
    ∀ {a b : V} (q : (Γ.restrictEdges (insert e₀ T₀)).toLinkGraph.Walk a b)
      (f : (insert e₀ T₀ : Set E)), f ∈ q.edges → f.1 ∈ T₀
  | _, _, .nil, _, hf => by simp at hf
  | _, _, .cons g hg w, f, hf => by
    rw [Graph.Walk.edges_cons, List.mem_cons] at hf
    rcases hf with rfl | hw
    · have hlink : Γ.toLinkGraph.IsLink f.1 _ _ :=
        (Γ.toLinkGraph_restrictEdges_isLink _ f _ _).mp hg
      have hf_link : (Γ.edge f.1).isLink = true := by
        rw [SignedBidirectedGraph.toLinkGraph_isLink] at hlink
        rcases hlink with (h | h) | (h | h) <;> rw [h] <;> rfl
      have hf_ne : f.1 ≠ e₀ := fun heq ↦ by rw [heq, hnl] at hf_link; cases hf_link
      exact (f.2 : f.1 = e₀ ∨ f.1 ∈ T₀).resolve_left hf_ne
    · exact edges_mem_of_walk_insert_nonlink Γ T₀ e₀ hnl w f hw

private lemma restrictEdges_insert_nonlink_connected {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (T₀ : Set E) (e₀ : E) (hT₀_conn : (Γ.toLinkGraph.restrict T₀).Connected) :
    (Γ.restrictEdges (insert e₀ T₀)).toLinkGraph.Connected := by
  rw [SignedBidirectedGraph.toLinkGraph_restrictEdges_connected_iff]
  have hle : Γ.toLinkGraph.restrict T₀ ≤ Γ.toLinkGraph.restrict (insert e₀ T₀) :=
    Γ.toLinkGraph.restrict_mono_right (Set.subset_insert e₀ T₀)
  have hV : V(Γ.toLinkGraph.restrict T₀) = V(Γ.toLinkGraph.restrict (insert e₀ T₀)) := by simp
  rw [Graph.connected_iff_forall_reachable] at hT₀_conn ⊢
  exact ⟨hV ▸ hT₀_conn.1, fun x y hx hy ↦
    (hT₀_conn.2 (hV ▸ hx) (hV ▸ hy)).mono hle⟩

private lemma restrictEdges_insert_nonlink_isForest {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (T₀ : Set E) (e₀ : E) (hnl : (Γ.edge e₀).isLink = false)
    (hT₀_for : (Γ.toLinkGraph.restrict T₀).IsForest) :
    (Γ.restrictEdges (insert e₀ T₀)).toLinkGraph.IsForest := by
  rw [Graph.isForest_def]
  intro u p hp
  have hlink : ∀ (f : (insert e₀ T₀ : Set E)) a b, f.1 ∈ T₀ →
      (Γ.restrictEdges (insert e₀ T₀)).toLinkGraph.IsLink f a b →
        (Γ.toLinkGraph.restrict T₀).IsLink f.1 a b := fun f a b hfT₀ hfc ↦ by
    rw [Graph.restrict_isLink]
    exact ⟨hfT₀, (Γ.toLinkGraph_restrictEdges_isLink _ f a b).mp hfc⟩
  have hcyc := liftWalkPred_isCycle id Subtype.val (fun f ↦ f.1 ∈ T₀) hlink
    Function.injective_id Subtype.val_injective p
    (edges_mem_of_walk_insert_nonlink Γ T₀ e₀ hnl p) hp
  exact Graph.isForest_def.mp hT₀_for _ hcyc

private lemma isInvertibleBasisSubmatrix_of_pseudoForest {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool) {T : Set E}
    (hPF : (Γ.restrictEdges T).IsSignedPseudoForest)
    (hnoT : ∀ K : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent,
      ¬ ((Γ.restrictEdges T).induceComponent K).IsSignedTree) :
    IsInvertibleBasisSubmatrix Γ τ T := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite T
  classical
  let F : Finset E := (Set.toFinite T).toFinset
  have hTc : (F : Set E) = T := Set.Finite.coe_toFinset _
  have hPF_fin : (Γ.restrictEdges (F : Set E)).IsSignedPseudoForest := by
    rw [hTc]; exact hPF
  have hc := Γ.card_eq_sub_treeCompCount F hPF_fin
  have hs : {K : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent |
      ((Γ.restrictEdges T).induceComponent K).IsSignedTree} = ∅ := by
    ext K; simp [hnoT K]
  have htc0 : (Γ.restrictEdges (F : Set E)).treeCompCount = 0 := by
    rw [hTc, treeCompCount_eq_ncard, hs, Set.ncard_empty]
  rw [htc0, tsub_zero] at hc
  have hmem (a : E) : a ∈ F ↔ a ∈ T := by rw [← Finset.mem_coe, hTc]
  let eFT : F ≃ T :=
    ⟨fun x ↦ ⟨x.1, (hmem x.1).mp x.2⟩, fun x ↦ ⟨x.1, (hmem x.1).mpr x.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Fintype.card_coe F, Fintype.card_congr eFT] at hc
  refine (isInvertibleBasisSubmatrix_iff Γ τ T).mpr ⟨hc, ?_⟩
  have hli := (Γ.linearIndependent_incidenceCol_real_iff τ T).mpr hPF
  have hcol : ((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).col =
      fun (e : T) (v : V) ↦ (Γ.incidenceCol τ e.1 v : ℝ) := by
    ext e v; simp [basisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply]
  exact hcol ▸ hli

private lemma connected_hasHalfedge_witness {V E : Type*} [Finite V] [DecidableEq V] [Finite E]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) (hconn : Γ.toLinkGraph.Connected) (e_h : E)
    (he_h : (Γ.edge e_h).isHalfedge = true) :
    ∃ T : Set E, IsInvertibleBasisSubmatrix Γ τ T ∧
      (Γ.restrictEdges T).toLinkGraph.Connected ∧
      (∃ e ∈ T, (Γ.edge e).isHalfedge = true) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite E
  classical
  obtain ⟨T_sp, hT_sp⟩ := hconn.exists_isSpanningTree
  let T₀ : Set E := E(T_sp)
  have hT₀_sub : T₀ ⊆ E(Γ.toLinkGraph) := Graph.IsSubgraph.edgeSet_mono hT_sp.le
  have hT₀_link : ∀ e ∈ T₀, (Γ.edge e).isLink = true := fun e he ↦ by
    have he' := hT₀_sub he
    rwa [SignedBidirectedGraph.edgeSet_toLinkGraph, Set.mem_ofPred_eq] at he'
  obtain ⟨hT₀_conn, hT₀_for⟩ := connected_and_isForest_restrict_spanningTree Γ hT_sp
  let T : Set E := insert e_h T₀
  have he_nl : (Γ.edge e_h).isLink = false := by
    cases h : Γ.edge e_h with
    | posLink _ _ | negLink _ _ | negLoop _ => rw [h] at he_h; cases he_h
    | halfedge _ => rfl
  have hconnT : (Γ.restrictEdges T).toLinkGraph.Connected :=
    restrictEdges_insert_nonlink_connected Γ T₀ e_h hT₀_conn
  have hforT : (Γ.restrictEdges T).toLinkGraph.IsForest :=
    restrictEdges_insert_nonlink_isForest Γ T₀ e_h he_nl hT₀_for
  have huniqH : ∃! e : T, ((Γ.restrictEdges T).edge e).isHalfedge = true := by
    refine ⟨⟨e_h, Set.mem_insert e_h T₀⟩, by dsimp only; rw [Γ.restrictEdges_edge]; exact he_h,
      fun ⟨e, heT⟩ he' ↦ Subtype.ext ?_⟩
    dsimp only at he'
    rw [Γ.restrictEdges_edge] at he'
    rcases Set.mem_insert_iff.mp heT with rfl | heT₀
    · rfl
    · have hl := hT₀_link e heT₀
      cases hed : Γ.edge e with
      | halfedge _ => rw [hed] at hl; cases hl
      | posLink _ _ | negLink _ _ | negLoop _ => rw [hed] at he'; cases he'
  have hnoL : ¬ (Γ.restrictEdges T).HasNegLoop := by
    rintro ⟨⟨e, heT⟩, heL⟩
    rw [Γ.restrictEdges_edge] at heL
    rcases Set.mem_insert_iff.mp heT with rfl | heT₀
    · cases hed : Γ.edge e with
      | negLoop _ => rw [hed] at he_h; cases he_h
      | posLink _ _ | negLink _ _ | halfedge _ => rw [hed] at heL; cases heL
    · have hl := hT₀_link e heT₀
      cases hed : Γ.edge e with
      | negLoop _ => rw [hed] at hl; cases hl
      | posLink _ _ | negLink _ _ | halfedge _ => rw [hed] at heL; cases heL
  have hcomp_H : ∀ K : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent,
      ((Γ.restrictEdges T).induceComponent K).IsHalfedgeTree := fun K ↦ by
    have hV := vertexSet_component_eq_univ (Γ.restrictEdges T) hconnT K
    have hfor_K : ((Γ.restrictEdges T).induceComponent K).toLinkGraph.IsForest := by
      rw [(Γ.restrictEdges T).induceComponent_toLinkGraph_isForest_iff K]
      exact hforT.anti K.property.le
    refine ⟨(Γ.restrictEdges T).induceComponent_toLinkGraph_connected K, hfor_K, ?_, ?_⟩
    · have hcomp_eh : ⟨e_h, Set.mem_insert e_h T₀⟩ ∈ (Γ.restrictEdges T).compEdges K := by
        rw [SignedBidirectedGraph.mem_compEdges_iff_incVertex_mem, hV]; exact Set.mem_univ _
      refine ⟨⟨⟨e_h, Set.mem_insert e_h T₀⟩, hcomp_eh⟩, ?_, fun f hf ↦ Subtype.ext ?_⟩
      · exact (induceComponent_edge_spec' (Γ.restrictEdges T) K _).1.trans
          (by rw [Γ.restrictEdges_edge]; exact he_h)
      · have hf1 : ((Γ.restrictEdges T).edge f.1).isHalfedge = true :=
          (induceComponent_edge_spec' (Γ.restrictEdges T) K f).1.symm.trans hf
        exact huniqH.unique hf1 (by rw [Γ.restrictEdges_edge]; exact he_h)
    · rintro ⟨f, hf⟩
      exact hnoL ⟨f.1, (induceComponent_edge_spec' (Γ.restrictEdges T) K f).2.1.symm.trans hf⟩
  have hPF : (Γ.restrictEdges T).IsSignedPseudoForest := fun K ↦ Or.inr (Or.inl (hcomp_H K))
  have hnoT : ∀ K : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent,
      ¬ ((Γ.restrictEdges T).induceComponent K).IsSignedTree := fun K hKT ↦ by
    obtain ⟨e, he, _⟩ := (hcomp_H K).2.2.1
    exact hKT.2.2.1 ⟨e, he⟩
  exact ⟨T, isInvertibleBasisSubmatrix_of_pseudoForest Γ τ hPF hnoT, hconnT,
    ⟨e_h, Set.mem_insert e_h T₀, he_h⟩⟩

private lemma connected_hasNegLoop_witness {V E : Type*} [Finite V] [DecidableEq V] [Finite E]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) (hconn : Γ.toLinkGraph.Connected) (hnoH : ¬ Γ.HasHalfedge)
    (e_l : E) (he_l : (Γ.edge e_l).isNegLoop = true) :
    ∃ T : Set E, IsInvertibleBasisSubmatrix Γ τ T ∧ (Γ.restrictEdges T).toLinkGraph.Connected := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite E
  classical
  obtain ⟨T_sp, hT_sp⟩ := hconn.exists_isSpanningTree
  let T₀ : Set E := E(T_sp)
  have hT₀_sub : T₀ ⊆ E(Γ.toLinkGraph) := Graph.IsSubgraph.edgeSet_mono hT_sp.le
  have hT₀_link : ∀ e ∈ T₀, (Γ.edge e).isLink = true := fun e he ↦ by
    have he' := hT₀_sub he
    rwa [SignedBidirectedGraph.edgeSet_toLinkGraph, Set.mem_ofPred_eq] at he'
  obtain ⟨hT₀_conn, hT₀_for⟩ := connected_and_isForest_restrict_spanningTree Γ hT_sp
  let T : Set E := insert e_l T₀
  have he_nl : (Γ.edge e_l).isLink = false := by
    cases h : Γ.edge e_l with
    | posLink _ _ | negLink _ _ | halfedge _ => rw [h] at he_l; cases he_l
    | negLoop _ => rfl
  have hconnT : (Γ.restrictEdges T).toLinkGraph.Connected :=
    restrictEdges_insert_nonlink_connected Γ T₀ e_l hT₀_conn
  have hforT : (Γ.restrictEdges T).toLinkGraph.IsForest :=
    restrictEdges_insert_nonlink_isForest Γ T₀ e_l he_nl hT₀_for
  have huniqL : ∃! e : T, ((Γ.restrictEdges T).edge e).isNegLoop = true := by
    refine ⟨⟨e_l, Set.mem_insert e_l T₀⟩, by dsimp only; rw [Γ.restrictEdges_edge]; exact he_l,
      fun ⟨e, heT⟩ he' ↦ Subtype.ext ?_⟩
    dsimp only at he'
    rw [Γ.restrictEdges_edge] at he'
    rcases Set.mem_insert_iff.mp heT with rfl | heT₀
    · rfl
    · have hl := hT₀_link e heT₀
      cases hed : Γ.edge e with
      | negLoop _ => rw [hed] at hl; cases hl
      | posLink _ _ | negLink _ _ | halfedge _ => rw [hed] at he'; cases he'
  have hnoH_T : ¬ (Γ.restrictEdges T).HasHalfedge := fun ⟨e, he⟩ ↦ hnoH ⟨e.1, he⟩
  have hcomp_L : ∀ K : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent,
      ((Γ.restrictEdges T).induceComponent K).IsLoopTree := fun K ↦ by
    have hV := vertexSet_component_eq_univ (Γ.restrictEdges T) hconnT K
    have hfor_K : ((Γ.restrictEdges T).induceComponent K).toLinkGraph.IsForest := by
      rw [(Γ.restrictEdges T).induceComponent_toLinkGraph_isForest_iff K]
      exact hforT.anti K.property.le
    refine ⟨(Γ.restrictEdges T).induceComponent_toLinkGraph_connected K, hfor_K, ?_, ?_⟩
    · rintro ⟨f, hf⟩
      exact hnoH_T ⟨f.1, (induceComponent_edge_spec' (Γ.restrictEdges T) K f).1.symm.trans hf⟩
    · have hcomp_el : ⟨e_l, Set.mem_insert e_l T₀⟩ ∈ (Γ.restrictEdges T).compEdges K := by
        rw [SignedBidirectedGraph.mem_compEdges_iff_incVertex_mem, hV]; exact Set.mem_univ _
      refine ⟨⟨⟨e_l, Set.mem_insert e_l T₀⟩, hcomp_el⟩, ?_, fun f hf ↦ Subtype.ext ?_⟩
      · exact (induceComponent_edge_spec' (Γ.restrictEdges T) K _).2.1.trans
          (by rw [Γ.restrictEdges_edge]; exact he_l)
      · have hf1 : ((Γ.restrictEdges T).edge f.1).isNegLoop = true :=
          (induceComponent_edge_spec' (Γ.restrictEdges T) K f).2.1.symm.trans hf
        exact huniqL.unique hf1 (by rw [Γ.restrictEdges_edge]; exact he_l)
  have hPF : (Γ.restrictEdges T).IsSignedPseudoForest :=
    fun K ↦ Or.inr (Or.inr (Or.inl (hcomp_L K)))
  have hnoT : ∀ K : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent,
      ¬ ((Γ.restrictEdges T).induceComponent K).IsSignedTree := fun K hKT ↦ by
    obtain ⟨e, he, _⟩ := (hcomp_L K).2.2.2
    exact hKT.2.2.2 ⟨e, he⟩
  exact ⟨T, isInvertibleBasisSubmatrix_of_pseudoForest Γ τ hPF hnoT, hconnT⟩

private lemma connected_pseudoTree_witness {V E : Type*} [Finite V] [DecidableEq V] [Finite E]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) (hconn : Γ.toLinkGraph.Connected) (hnoH : ¬ Γ.HasHalfedge)
    (hnoL : ¬ Γ.HasNegLoop) (C : Set E) (hCu : Γ.IsUnbalancedCircle C) :
    ∃ T : Set E, IsInvertibleBasisSubmatrix Γ τ T ∧ (Γ.restrictEdges T).toLinkGraph.Connected := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite E
  classical
  let M := Γ.toLinkGraph.cycleMatroid
  have hC_circ : M.IsCircuit C := by
    obtain ⟨u, _, p, hp, rfl⟩ := Graph.isCircle_iff_exists_isCycle.mp hCu.1
    exact Graph.cycleMatroid_isCircuit_iff.mpr ⟨u, Set.mem_univ u, p, hp, rfl⟩
  obtain ⟨e₁, he₁C⟩ := hCu.1.nonempty
  have hI_indep : M.Indep (C \ {e₁}) := hC_circ.sdiff_singleton_indep he₁C
  obtain ⟨T₀, hT₀_base, hCsub⟩ := hI_indep.exists_isBase_superset
  have hT₀_sp : T₀ ⊆ E(Γ.toLinkGraph) ∧ (Γ.toLinkGraph.restrict T₀).IsSpanningTree Γ.toLinkGraph :=
    (hconn.cycleMatroid_isBase_iff).mp hT₀_base
  let T : Set E := insert e₁ T₀
  have hconnT : (Γ.restrictEdges T).toLinkGraph.Connected := by
    rw [SignedBidirectedGraph.toLinkGraph_restrictEdges_connected_iff]
    have hle : Γ.toLinkGraph.restrict T₀ ≤ Γ.toLinkGraph.restrict T :=
      Γ.toLinkGraph.restrict_mono_right (Set.subset_insert e₁ T₀)
    have hV : V(Γ.toLinkGraph.restrict T₀) = V(Γ.toLinkGraph.restrict T) := by simp
    rw [Graph.connected_iff_forall_reachable]
    exact ⟨hV ▸ hT₀_sp.2.isTree.connected.nonempty, fun x y hx hy ↦
      (hT₀_sp.2.isTree.connected.reachable (hV ▸ hx) (hV ▸ hy)).mono hle⟩
  have hnoH_T : ¬ (Γ.restrictEdges T).HasHalfedge := fun ⟨e, he⟩ ↦ hnoH ⟨e.1, he⟩
  have hnoL_T : ¬ (Γ.restrictEdges T).HasNegLoop := fun ⟨e, he⟩ ↦ hnoL ⟨e.1, he⟩
  have hC_sub_T : C ⊆ T := fun x hx ↦ by
    by_cases hxeq : x = e₁
    · exact hxeq ▸ Set.mem_insert e₁ T₀
    · exact Set.mem_insert_of_mem e₁ (hCsub ⟨hx, hxeq⟩)
  let C_T : Set T := Subtype.val ⁻¹' C
  have hC_T_circ : (Γ.restrictEdges T).toLinkGraph.IsCircle C_T := by
    obtain ⟨u, _, p, hp, hp_ed⟩ := Graph.isCircle_iff_exists_isCycle.mp hCu.1
    let fE : E → T := fun f ↦ if hf : f ∈ T then ⟨f, hf⟩ else ⟨e₁, Set.mem_insert e₁ T₀⟩
    have hfE_val : ∀ f ∈ T, (fE f).1 = f := fun f hf ↦ by simp [fE, hf]
    have hlinkT : ∀ f a b, f ∈ T → Γ.toLinkGraph.IsLink f a b →
        (Γ.restrictEdges T).toLinkGraph.IsLink (fE f) a b := fun f a b hf h ↦ by
      rw [Γ.toLinkGraph_restrictEdges_isLink, hfE_val f hf]
      exact h
    have hp_sub : ∀ e ∈ p.edges, e ∈ T := fun e he ↦ hC_sub_T (hp_ed ▸ he)
    let p_T := liftWalkPred id fE (fun f ↦ f ∈ T) hlinkT p hp_sub
    have hp_T_cyc : p_T.IsCycle := by
      rw [Graph.Walk.isCycle_def] at hp ⊢
      refine ⟨fun hnil ↦ hp.1 ((liftWalkPred_nil_iff id fE _ hlinkT p hp_sub).mp hnil), ?_, ?_⟩
      · have hed : p_T.edges.map Subtype.val = p.edges := by
          rw [liftWalkPred_edges, List.map_map]
          have hcomp : List.map (Subtype.val ∘ fE) p.edges = List.map id p.edges :=
            List.map_congr_left fun f hf ↦ hfE_val f (hp_sub f hf)
          rwa [List.map_id] at hcomp
        exact List.Nodup.of_map Subtype.val (by rw [hed]; exact hp.2.1)
      · rw [liftWalkPred_support, List.map_id]
        exact hp.2.2
    refine Graph.isCircle_iff_exists_isCycle.mpr ⟨u, Set.mem_univ u, p_T, hp_T_cyc, ?_⟩
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, C_T, ← hp_ed]
    change f ∈ p_T.edges ↔ f.1 ∈ p.edges
    rw [liftWalkPred_edges, List.mem_map]
    refine ⟨fun ⟨g, hg, hgf⟩ ↦ ?_, fun hf ↦ ⟨f.1, hf, Subtype.ext (hfE_val f.1 f.2)⟩⟩
    rw [← hgf, hfE_val g (hp_sub g hg)]
    exact hg
  have hC_T_uniq : ∀ C' : Set T, (Γ.restrictEdges T).toLinkGraph.IsCircle C' → C' = C_T := by
    intro C' hC'
    obtain ⟨u, _, p, hp, rfl⟩ := Graph.isCircle_iff_exists_isCycle.mp hC'
    have hp_cyc := liftWalkPred_isCycle id Subtype.val (fun _ ↦ True)
      (fun f a b _ h ↦ (Γ.toLinkGraph_restrictEdges_isLink T f a b).mp h)
      Function.injective_id Subtype.val_injective p (fun _ _ ↦ trivial) hp
    let p' := liftWalkPred id Subtype.val (fun _ ↦ True)
      (fun f a b _ h ↦ (Γ.toLinkGraph_restrictEdges_isLink T f a b).mp h) p (fun _ _ ↦ trivial)
    let C'' : Set E := {e | e ∈ p'.edges}
    have hC''_circ : M.IsCircuit C'' :=
      Graph.cycleMatroid_isCircuit_iff.mpr ⟨u, Set.mem_univ u, p', hp_cyc, rfl⟩
    have hC''_sub : C'' ⊆ T := by
      intro e he
      change e ∈ p'.edges at he
      rw [liftWalkPred_edges, List.mem_map] at he
      obtain ⟨f, _, rfl⟩ := he
      exact f.2
    have heq : C'' = C :=
      (hC''_circ.eq_fundCircuit_of_subset hT₀_base.indep hC''_sub).trans
        (hC_circ.eq_fundCircuit_of_subset hT₀_base.indep hC_sub_T).symm
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, C_T]
    have he_mem : f.1 ∈ C'' ↔ f ∈ p.edges := by
      change f.1 ∈ p'.edges ↔ f ∈ p.edges
      rw [liftWalkPred_edges, List.mem_map]
      exact ⟨fun ⟨g, hg, hgf⟩ ↦ (Subtype.ext hgf) ▸ hg, fun hf ↦ ⟨f, hf, rfl⟩⟩
    rw [← he_mem, heq]
  have hC_T_unbal : (Γ.restrictEdges T).IsUnbalancedCircle C_T := by
    refine ⟨hC_T_circ, ?_⟩
    have hneg : {e ∈ C_T | ((Γ.restrictEdges T).edge e).isNegLink = true} =
        Subtype.val ⁻¹' {e ∈ C | (Γ.edge e).isNegLink = true} := by
      ext f; simp [C_T]
    have himg : ((Subtype.val : T → E) '' ((Subtype.val : T → E) ⁻¹'
          {e ∈ C | (Γ.edge e).isNegLink = true})) =
        {e ∈ C | (Γ.edge e).isNegLink = true} := by
      ext e
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_sep_iff, Subtype.exists]
      exact ⟨fun ⟨_, _, ha, hae⟩ ↦ hae ▸ ha, fun ha ↦ ⟨e, hC_sub_T ha.1, ha, rfl⟩⟩
    rw [hneg, ← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
    exact hCu.2
  have hcomp_P : ∀ K : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent,
      ((Γ.restrictEdges T).induceComponent K).IsSignedPseudoTree := fun K ↦ by
    have hV := vertexSet_component_eq_univ (Γ.restrictEdges T) hconnT K
    have hnoH_K : ¬ ((Γ.restrictEdges T).induceComponent K).HasHalfedge := fun ⟨f, hf⟩ ↦
      hnoH_T ⟨f.1, (induceComponent_edge_spec' (Γ.restrictEdges T) K f).1.symm.trans hf⟩
    have hnoL_K : ¬ ((Γ.restrictEdges T).induceComponent K).HasNegLoop := fun ⟨f, hf⟩ ↦
      hnoL_T ⟨f.1, (induceComponent_edge_spec' (Γ.restrictEdges T) K f).2.1.symm.trans hf⟩
    let C_K : Set ((Γ.restrictEdges T).compEdges K) := Subtype.val ⁻¹' C_T
    have hcomp_all : ∀ f : T, f ∈ (Γ.restrictEdges T).compEdges K := fun f ↦ by
      rw [SignedBidirectedGraph.mem_compEdges_iff_incVertex_mem, hV]; exact Set.mem_univ _
    have hCK_circ : ((Γ.restrictEdges T).induceComponent K).toLinkGraph.IsCircle C_K := by
      obtain ⟨u, _, q, hq, hqed⟩ := Graph.isCircle_iff_exists_isCycle.mp hC_T_circ
      let fV : V → V(K.1) := fun a ↦ ⟨a, hV ▸ Set.mem_univ a⟩
      let fE : T → (Γ.restrictEdges T).compEdges K := fun f ↦ ⟨f, hcomp_all f⟩
      have hfV : Function.Injective fV := fun _ _ h ↦ congrArg Subtype.val h
      have hfE : Function.Injective fE := fun _ _ h ↦ congrArg Subtype.val h
      have hlinkK : ∀ f a b, True → (Γ.restrictEdges T).toLinkGraph.IsLink f a b →
          ((Γ.restrictEdges T).induceComponent K).toLinkGraph.IsLink (fE f) (fV a) (fV b) :=
        fun f a b _ h ↦
          (induceComponent_isLink_iff' (Γ.restrictEdges T) K (fE f) (fV a) (fV b)).mpr h
      let qK := liftWalkPred fV fE (fun _ ↦ True) hlinkK q (fun _ _ ↦ trivial)
      have hqK_cyc := liftWalkPred_isCycle fV fE (fun _ ↦ True) hlinkK hfV hfE q
        (fun _ _ ↦ trivial) hq
      refine Graph.isCircle_iff_exists_isCycle.mpr ⟨fV u, Set.mem_univ _, qK, hqK_cyc, ?_⟩
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, C_K, ← hqed]
      rw [liftWalkPred_edges, List.mem_map]
      exact ⟨fun ⟨g, hg, hgf⟩ ↦ (congrArg Subtype.val hgf) ▸ hg,
        fun hf ↦ ⟨f.1, hf, Subtype.ext rfl⟩⟩
    have hCK_uniq : ∀ C',
        ((Γ.restrictEdges T).induceComponent K).toLinkGraph.IsCircle C' → C' = C_K := by
      intro C' hC'
      obtain ⟨u, _, q, hq, rfl⟩ := Graph.isCircle_iff_exists_isCycle.mp hC'
      have hlinkE : ∀ f a b, True →
          ((Γ.restrictEdges T).induceComponent K).toLinkGraph.IsLink f a b →
            (Γ.restrictEdges T).toLinkGraph.IsLink f.1 a.1 b.1 :=
        fun f a b _ h ↦ (induceComponent_isLink_iff' (Γ.restrictEdges T) K f a b).mp h
      let qE := liftWalkPred Subtype.val Subtype.val (fun _ ↦ True) hlinkE q (fun _ _ ↦ trivial)
      have hqE_cyc := liftWalkPred_isCycle Subtype.val Subtype.val (fun _ ↦ True) hlinkE
        Subtype.val_injective Subtype.val_injective q (fun _ _ ↦ trivial) hq
      have heq := hC_T_uniq {e | e ∈ qE.edges}
        (Graph.isCircle_iff_exists_isCycle.mpr ⟨u.1, Set.mem_univ u.1, qE, hqE_cyc, rfl⟩)
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, C_K]
      have hf_mem : f.1 ∈ {e | e ∈ qE.edges} ↔ f ∈ q.edges := by
        change f.1 ∈ qE.edges ↔ f ∈ q.edges
        rw [liftWalkPred_edges, List.mem_map]
        exact ⟨fun ⟨g, hg, hgf⟩ ↦ (Subtype.ext hgf) ▸ hg, fun hf ↦ ⟨f, hf, rfl⟩⟩
      rw [← hf_mem, heq]
    have hCK_unbal : ((Γ.restrictEdges T).induceComponent K).IsUnbalancedCircle C_K := by
      refine ⟨hCK_circ, ?_⟩
      have hneg : {f ∈ C_K | (((Γ.restrictEdges T).induceComponent K).edge f).isNegLink = true} =
          Subtype.val ⁻¹' {f ∈ C_T | ((Γ.restrictEdges T).edge f).isNegLink = true} := by
        ext f
        have hfl := (induceComponent_edge_spec' (Γ.restrictEdges T) K f).2.2
        simp [C_K, hfl]
      have himg : ((Subtype.val : ((Γ.restrictEdges T).compEdges K) → T) ''
            ((Subtype.val : ((Γ.restrictEdges T).compEdges K) → T) ⁻¹'
              {f ∈ C_T | ((Γ.restrictEdges T).edge f).isNegLink = true})) =
          {f ∈ C_T | ((Γ.restrictEdges T).edge f).isNegLink = true} := by
        ext f
        simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨_, ha, haf⟩ ↦ haf ▸ ha, fun ha ↦ ⟨⟨f, hcomp_all f⟩, ha, rfl⟩⟩
      rw [hneg, ← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
      exact hC_T_unbal.2
    exact ⟨(Γ.restrictEdges T).induceComponent_toLinkGraph_connected K, hnoH_K, hnoL_K,
      ⟨C_K, hCK_circ, hCK_uniq⟩, fun C' hC' ↦ hCK_uniq C' hC' ▸ hCK_unbal⟩
  have hPF : (Γ.restrictEdges T).IsSignedPseudoForest :=
    fun K ↦ Or.inr (Or.inr (Or.inr (hcomp_P K)))
  have hnoT : ∀ K : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent,
      ¬ ((Γ.restrictEdges T).induceComponent K).IsSignedTree := fun K hKT ↦ by
    obtain ⟨C_K, hCK_circ, _⟩ := (hcomp_P K).2.2.2.1
    obtain ⟨_, _, q, hq, _⟩ := Graph.isCircle_iff_exists_isCycle.mp hCK_circ
    exact Graph.isForest_def.mp hKT.2.1 q hq
  exact ⟨T, isInvertibleBasisSubmatrix_of_pseudoForest Γ τ hPF hnoT, hconnT⟩

/-- **Existence of a Connected Integral Binet Basis** (`arXiv:2409.15227v2`, lines 1134–1137):
for any connected signed bidirected graph `Γ` whose incidence matrix has full row rank `|V|`, there
exists a connected basis `T ⊆ E` (containing a halfedge whenever `Γ.HasHalfedge`) whose Binet
matrix is integral. -/
theorem exists_connected_isIntegralBinet {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) (hconn : Γ.toLinkGraph.Connected)
    (hrank : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V) :
    ∃ T : Set E,
      IsInvertibleBasisSubmatrix Γ τ T ∧
      (Γ.restrictEdges T).toLinkGraph.Connected ∧
      (Γ.HasHalfedge → ∃ e ∈ T, (Γ.edge e).isHalfedge = true) ∧
      IsIntegralBinet Γ τ T := by
  classical
  have hnb : ¬ Γ.IsBalanced := (Γ.rank_incidenceMatrix_eq_card_iff τ hconn).mp hrank
  by_cases hH : Γ.HasHalfedge
  · obtain ⟨e_h, he_h⟩ := hH
    obtain ⟨T, hInv, hconnT, hex⟩ := connected_hasHalfedge_witness Γ τ hconn e_h he_h
    have hall : ∀ K : (Γ.restrictEdges T).toLinkGraph.ConnectedComponent,
        ((Γ.restrictEdges T).induceComponent K).IsHalfedgeTree := fun K ↦ by
      obtain ⟨e, heT, heH⟩ := hex
      have hPF := isSignedPseudoForest_of_isInvertibleBasisSubmatrix hInv
      have hV := vertexSet_component_eq_univ (Γ.restrictEdges T) hconnT K
      have he_comp : ⟨e, heT⟩ ∈ (Γ.restrictEdges T).compEdges K := by
        rw [SignedBidirectedGraph.mem_compEdges_iff_incVertex_mem, hV]; exact Set.mem_univ _
      have hHasH_K : ((Γ.restrictEdges T).induceComponent K).HasHalfedge :=
        ⟨⟨⟨e, heT⟩, he_comp⟩, (induceComponent_edge_spec' (Γ.restrictEdges T) K _).1.trans
          (by rw [Γ.restrictEdges_edge]; exact heH)⟩
      rcases (SignedBidirectedGraph.isSignedPseudoForest_def _).mp hPF K with
        hT | hHT | hL | hP
      · exact absurd hHasH_K hT.2.2.1
      · exact hHT
      · exact absurd hHasH_K hL.2.2.1
      · exact absurd hHasH_K hP.2.1
    exact ⟨T, hInv, hconnT, fun _ ↦ hex, isIntegralBinet_of_all_isHalfedgeTree hInv hall⟩
  · have hT_ex : ∃ T : Set E,
        IsInvertibleBasisSubmatrix Γ τ T ∧ (Γ.restrictEdges T).toLinkGraph.Connected := by
      by_cases hL : Γ.HasNegLoop
      · obtain ⟨e_l, he_l⟩ := hL
        exact connected_hasNegLoop_witness Γ τ hconn hH e_l he_l
      · obtain ⟨C, hCu⟩ : ∃ C : Set E, Γ.IsUnbalancedCircle C := by
          by_contra! hnoC
          exact hnb ((Γ.isBalanced_iff_not_exists_isUnbalancedCircle).mpr ⟨hH, hL, hnoC⟩)
        exact connected_pseudoTree_witness Γ τ hconn hH hL C hCu
    obtain ⟨T, hInv, hconnT⟩ := hT_ex
    exact ⟨T, hInv, hconnT, fun h ↦ absurd h hH,
      isIntegralBinet_of_connected_no_halfedge hInv hH hconnT⟩

end ConnectedIntegralBasisExistence

end Papers.arxiv_2409_15227
