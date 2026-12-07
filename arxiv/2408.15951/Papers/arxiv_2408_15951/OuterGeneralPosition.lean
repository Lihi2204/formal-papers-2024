module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pakanun Dokyeesun, Sandi Klavžar, Dorota
   Kuziak, Jing Tian, "General position problems in strong and lexicographic products of
   graphs", arXiv:2408.15951v1, https://arxiv.org/abs/2408.15951v1, DOI:
   https://doi.org/10.1007/s40314-025-03547-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15951.Defs
public import PaperLib.Combinatorics.HereditaryGraph.SubdividedStar
public import PaperLib.Combinatorics.SimpleGraph.DistancePower

/-!
# Outer, Dual, and Total General Position Sets (`arXiv:2408.15951v1`, Sections 2–3)

Sections 2–3 of Dokyeesun, Klavžar, Kuziak, and Tian (2024):

- **Theorem 2.1 and Equation (1)**: characterizations `thm_all_total`, `thm_all_outer`,
  `thm_all_dual`, and `outerGeneralPositionNumber_eq_cliqueNum_strongResolvingNonIsoGraph`.
- **Lemma 3.1**: isometric subgraph inheritance `IsGeneralPositionSet.induce_of_isIsometric`,
  `IsDualGeneralPositionSet.induce_of_isIsometric`,
  `IsOuterGeneralPositionSet.induce_of_isIsometric`, and
  `IsTotalGeneralPositionSet.induce_of_isIsometric`.
- **Proposition 3.2**: diameter-`2` reduction, counterexample `prop_outer_diam_2_literal_false`,
  repaired theorem `prop_outer_diam_2_repaired`, and true-twin-free corollary
  `prop_outer_diam_2_no_trueTwin`.
- **Proposition 3.3**: `(k - 1)`-independence lower bound (`prop_gpo_ge_distIndepNum`) and
  sharpness families `SimpleGraph.uniformSubdividedStar` ($K_{1,s}^r$) and
  `cliqueAttachedPaths` ($K_n^t$).
-/

public section

namespace Papers.arxiv_2408_15951

open SimpleGraph

/-! ### 1. Characterizations (Theorem 2.1) and Strong Resolving Equation (1) -/

/-- Characterization of total general position sets: they coincide with subsets of
`G.simplicialVerts`, and `G.totalGeneralPositionNumber = G.simplicialNumber`. -/
theorem thm_all_total {V : Type*} (G : SimpleGraph V) (X : Set V) :
    (G.IsTotalGeneralPositionSet X ↔ X ⊆ G.simplicialVerts) ∧
      G.totalGeneralPositionNumber = G.simplicialNumber :=
  ⟨G.isTotalGeneralPositionSet_iff_subset_simplicialVerts,
    G.totalGeneralPositionNumber_eq_simplicialNumber⟩

/-- Characterization of outer general position sets: in a connected graph `G`, a set `X` with
`2 ≤ X.ncard` is an outer general position set iff its elements are pairwise MMD, and
`G.outerGeneralPositionNumber = G.strongResolvingGraph.cliqueNum`. -/
theorem thm_all_outer {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (X : Set V) :
    (2 ≤ X.ncard →
      (G.IsOuterGeneralPositionSet X ↔ X.Pairwise G.IsMutuallyMaximallyDistant)) ∧
      G.outerGeneralPositionNumber = G.strongResolvingGraph.cliqueNum :=
  ⟨fun h2 ↦ hG.isOuterGeneralPositionSet_iff_pairwise_isMutuallyMaximallyDistant h2,
    hG.outerGeneralPositionNumber_eq_cliqueNum_strongResolvingGraph⟩

/-- Characterization of dual general position sets: if `X` is a general position set of `G`,
then `X` is a dual general position set iff `Xᶜ` is geodesically convex in `G`. -/
theorem thm_all_dual {V : Type*} {G : SimpleGraph V} {X : Set V}
    (hX : G.IsGeneralPositionSet X) :
    G.IsDualGeneralPositionSet X ↔ PaperLib.SimpleGraph.IsConvexSet G Xᶜ :=
  G.isDualGeneralPositionSet_iff_isGeneralPositionSet_and_isConvexSet_compl.trans
    (and_iff_right hX)

/-- Non-isolated strong resolving clique number: for every finite connected nontrivial graph `G`,
`G.outerGeneralPositionNumber = (strongResolvingNonIsoGraph G).cliqueNum`. -/
theorem outerGeneralPositionNumber_eq_cliqueNum_strongResolvingNonIsoGraph
    {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    G.outerGeneralPositionNumber = (strongResolvingNonIsoGraph G).cliqueNum := by
  rw [hG.outerGeneralPositionNumber_eq_cliqueNum_strongResolvingGraph,
    cliqueNum_strongResolvingNonIsoGraph hG]

/-! ### 2. Isometric Subgraph Inheritance (Lemma 3.1) -/

section IsometricInheritance

variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- Positionability pulls back along any injective homomorphism preserving `edist`. -/
theorem IsPositionable.preimage_of_edist_eq (φ : G' →g G) (hinj : Function.Injective φ)
    (hed : ∀ u v : V', G'.edist u v = G.edist (φ u) (φ v)) {X : Set V} {u v : V'}
    (h : G.IsPositionable X (φ u) (φ v)) : G'.IsPositionable (φ ⁻¹' X) u v := by
  rw [isPositionable_iff_walk]; intro p hlen x hx hxX
  exact ((isPositionable_iff_walk.mp h) (p.map φ) (by rw [Walk.length_map, hlen, hed])
    (φ x) (by rw [Walk.support_map]; exact List.mem_map_of_mem hx) hxX).imp (hinj ·) (hinj ·)

/-- Pullback of general position sets along an isometric injective homomorphism. -/
theorem IsGeneralPositionSet.preimage_of_edist_eq (φ : G' →g G) (hinj : Function.Injective φ)
    (hed : ∀ u v : V', G'.edist u v = G.edist (φ u) (φ v)) {X : Set V}
    (hX : G.IsGeneralPositionSet X) : G'.IsGeneralPositionSet (φ ⁻¹' X) :=
  fun _ _ hu hv ↦ IsPositionable.preimage_of_edist_eq φ hinj hed (hX hu hv)
/-- Pullback of dual general position sets along an isometric injective homomorphism. -/
theorem IsDualGeneralPositionSet.preimage_of_edist_eq (φ : G' →g G) (hinj : Function.Injective φ)
    (hed : ∀ u v : V', G'.edist u v = G.edist (φ u) (φ v)) {X : Set V}
    (hX : G.IsDualGeneralPositionSet X) : G'.IsDualGeneralPositionSet (φ ⁻¹' X) :=
  ⟨fun _ _ hu hv ↦ IsPositionable.preimage_of_edist_eq φ hinj hed (hX.1 hu hv),
   fun _ _ hu hv ↦ IsPositionable.preimage_of_edist_eq φ hinj hed (hX.2 hu hv)⟩
/-- Pullback of outer general position sets along an isometric injective homomorphism. -/
theorem IsOuterGeneralPositionSet.preimage_of_edist_eq (φ : G' →g G) (hinj : Function.Injective φ)
    (hed : ∀ u v : V', G'.edist u v = G.edist (φ u) (φ v)) {X : Set V}
    (hX : G.IsOuterGeneralPositionSet X) : G'.IsOuterGeneralPositionSet (φ ⁻¹' X) :=
  ⟨fun _ _ hu hv ↦ IsPositionable.preimage_of_edist_eq φ hinj hed (hX.1 hu hv),
   fun _ _ hu hv ↦ IsPositionable.preimage_of_edist_eq φ hinj hed (hX.2 hu hv)⟩
/-- Pullback of total general position sets along an isometric injective homomorphism. -/
theorem IsTotalGeneralPositionSet.preimage_of_edist_eq (φ : G' →g G) (hinj : Function.Injective φ)
    (hed : ∀ u v : V', G'.edist u v = G.edist (φ u) (φ v)) {X : Set V}
    (hX : G.IsTotalGeneralPositionSet X) : G'.IsTotalGeneralPositionSet (φ ⁻¹' X) :=
  fun u v ↦ IsPositionable.preimage_of_edist_eq φ hinj hed (hX (φ u) (φ v))

/-- Isometric subgraph inheritance for general position sets on isometric subgraphs. -/
theorem IsGeneralPositionSet.induce_of_isIsometric {H : G.Subgraph}
    (hH : ∀ u v : H.verts, H.coe.edist u v = G.edist u.1 v.1) {X : Set V}
    (hX : G.IsGeneralPositionSet X) : H.coe.IsGeneralPositionSet (Subtype.val ⁻¹' X) :=
  IsGeneralPositionSet.preimage_of_edist_eq H.hom Subtype.val_injective hH hX
/-- Isometric subgraph inheritance for dual general position sets on isometric subgraphs. -/
theorem IsDualGeneralPositionSet.induce_of_isIsometric {H : G.Subgraph}
    (hH : ∀ u v : H.verts, H.coe.edist u v = G.edist u.1 v.1) {X : Set V}
    (hX : G.IsDualGeneralPositionSet X) : H.coe.IsDualGeneralPositionSet (Subtype.val ⁻¹' X) :=
  IsDualGeneralPositionSet.preimage_of_edist_eq H.hom Subtype.val_injective hH hX
/-- Isometric subgraph inheritance for outer general position sets on isometric subgraphs. -/
theorem IsOuterGeneralPositionSet.induce_of_isIsometric {H : G.Subgraph}
    (hH : ∀ u v : H.verts, H.coe.edist u v = G.edist u.1 v.1) {X : Set V}
    (hX : G.IsOuterGeneralPositionSet X) : H.coe.IsOuterGeneralPositionSet (Subtype.val ⁻¹' X) :=
  IsOuterGeneralPositionSet.preimage_of_edist_eq H.hom Subtype.val_injective hH hX
/-- Isometric subgraph inheritance for total general position sets on isometric subgraphs. -/
theorem IsTotalGeneralPositionSet.induce_of_isIsometric {H : G.Subgraph}
    (hH : ∀ u v : H.verts, H.coe.edist u v = G.edist u.1 v.1) {X : Set V}
    (hX : G.IsTotalGeneralPositionSet X) : H.coe.IsTotalGeneralPositionSet (Subtype.val ⁻¹' X) :=
  IsTotalGeneralPositionSet.preimage_of_edist_eq H.hom Subtype.val_injective hH hX

private abbrev induceHom (G : SimpleGraph V) (S : Set V) : G.induce S →g G :=
  (Embedding.induce S).toHom

/-- Isometric-subset inheritance for general position sets on `G.induce S`. -/
theorem IsGeneralPositionSet.induce_of_isIsometricSet {S : Set V}
    (hS : ∀ u v : S, (G.induce S).edist u v = G.edist u.1 v.1) {X : Set V}
    (hX : G.IsGeneralPositionSet X) : (G.induce S).IsGeneralPositionSet (Subtype.val ⁻¹' X) :=
  IsGeneralPositionSet.preimage_of_edist_eq (induceHom G S) Subtype.val_injective hS hX
/-- Isometric-subset inheritance for dual general position sets on `G.induce S`. -/
theorem IsDualGeneralPositionSet.induce_of_isIsometricSet {S : Set V}
    (hS : ∀ u v : S, (G.induce S).edist u v = G.edist u.1 v.1) {X : Set V}
    (hX : G.IsDualGeneralPositionSet X) :
    (G.induce S).IsDualGeneralPositionSet (Subtype.val ⁻¹' X) :=
  IsDualGeneralPositionSet.preimage_of_edist_eq (induceHom G S) Subtype.val_injective hS hX
/-- Isometric-subset inheritance for outer general position sets on `G.induce S`. -/
theorem IsOuterGeneralPositionSet.induce_of_isIsometricSet {S : Set V}
    (hS : ∀ u v : S, (G.induce S).edist u v = G.edist u.1 v.1) {X : Set V}
    (hX : G.IsOuterGeneralPositionSet X) :
    (G.induce S).IsOuterGeneralPositionSet (Subtype.val ⁻¹' X) :=
  IsOuterGeneralPositionSet.preimage_of_edist_eq (induceHom G S) Subtype.val_injective hS hX
/-- Isometric-subset inheritance for total general position sets on `G.induce S`. -/
theorem IsTotalGeneralPositionSet.induce_of_isIsometricSet {S : Set V}
    (hS : ∀ u v : S, (G.induce S).edist u v = G.edist u.1 v.1) {X : Set V}
    (hX : G.IsTotalGeneralPositionSet X) :
    (G.induce S).IsTotalGeneralPositionSet (Subtype.val ⁻¹' X) :=
  IsTotalGeneralPositionSet.preimage_of_edist_eq (induceHom G S) Subtype.val_injective hS hX

end IsometricInheritance

/-! ### 3. Diameter-Two Graphs, True-Twin Reduction, and Discrepancy Repair (Proposition 3.2) -/

private lemma diam_eq_of_bounds {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {k : ℕ} (hle : ∀ u v : V, G.dist u v ≤ k) (hge : ∃ a b : V, G.dist a b = k) :
    G.diam = k := by
  have _ : Nonempty V := hG.nonempty; obtain ⟨a, b, hab⟩ := hge
  have hed := ediam_le_iff.mpr fun u v ↦
    (hG u v).coe_dist_eq_edist.symm ▸ Nat.cast_le.mpr (hle u v)
  rw [← natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hG)] at hed
  exact le_antisymm (by exact_mod_cast hed)
    (hab ▸ dist_le_diam (connected_iff_ediam_ne_top.mp hG))

private lemma diam_eq_two_of_edist {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (hle : ∀ u v : V, G.edist u v ≤ 2) {a b : V} (h2 : G.edist a b = 2) : G.diam = 2 :=
  diam_eq_of_bounds hG (fun u v ↦ by
    have := hle u v; rw [← (hG u v).coe_dist_eq_edist] at this; exact_mod_cast this)
    ⟨a, b, by rw [← (hG a b).coe_dist_eq_edist] at h2; exact_mod_cast h2⟩

private lemma edist_starGraph_le_two {V : Type*} (r u v : V) : (starGraph r).edist u v ≤ 2 := by
  by_cases huv : u = v; · subst huv; simp
  by_cases h : u = r ∨ v = r
  · exact (edist_eq_one_iff_adj.mpr (starGraph_adj.mpr ⟨huv, h⟩)).le.trans (by decide)
  push Not at h; exact edist_le (Walk.cons (starGraph_adj.mpr ⟨h.1, Or.inr rfl⟩)
    (Walk.cons (starGraph_adj.mpr ⟨h.2.symm, Or.inl rfl⟩) Walk.nil))

/-- Counterexample to the literal `cliqueNum` formulation for diameter-`2` graphs:
`G = starGraph (0 : Fin 4)` ($K_{1,3}$) is connected of diameter `2` with no true twins, yet
`gp_o(G) = 3 ≠ 2 = ω(G_tt^-)`. -/
theorem prop_outer_diam_2_literal_false :
    (starGraph (0 : Fin 4)).Connected ∧ (starGraph (0 : Fin 4)).diam = 2 ∧
      (∀ u v : Fin 4, ¬ (starGraph (0 : Fin 4)).IsTrueTwin u v) ∧
      (starGraph (0 : Fin 4)).outerGeneralPositionNumber = 3 ∧
      (trueTwinReduced (starGraph (0 : Fin 4))).cliqueNum = 2 ∧
      (starGraph (0 : Fin 4)).outerGeneralPositionNumber ≠
        (trueTwinReduced (starGraph (0 : Fin 4))).cliqueNum := by
  let G : SimpleGraph (Fin 4) := starGraph 0
  have hconn : G.Connected := connected_starGraph 0
  have hdiam : G.diam = 2 := diam_eq_two_of_edist hconn (edist_starGraph_le_two 0) <|
    le_antisymm (edist_starGraph_le_two 0 1 2) <| by
      by_contra! h; rw [← one_add_one_eq_two] at h
      cases edist_le_one_iff_adj_or_eq.mp (Order.le_of_lt_add_one h) <;> simp_all [G]
  have hntw0 : ∀ x : Fin 4, ¬ G.IsTrueTwin 0 x := fun x ht ↦ by
    let w : Fin 4 := if x = 1 then 2 else 1
    have hw0 : w ≠ 0 := by dsimp [w]; split_ifs <;> decide
    have hwx : w ≠ x := by dsimp [w]; split_ifs with h <;> intro e <;> subst e <;> simp at h ⊢
    exact (starGraph_adj.mp ((ht.adj_iff hw0 hwx).mp
      (starGraph_adj.mpr ⟨hw0.symm, Or.inl rfl⟩))).2.elim (fun hx0 ↦ ht.ne hx0.symm) hw0
  have hntw : ∀ u v : Fin 4, ¬ G.IsTrueTwin u v := fun u v ht ↦
    (starGraph_adj.mp ht.adj).2.elim (fun h ↦ hntw0 v (h ▸ ht)) (fun h ↦ hntw0 u (h ▸ ht.symm))
  have hgpo : G.outerGeneralPositionNumber = 3 := by
    have hvar := SimpleGraph.IsBlockGraph.variety_eq_simplicialNumber hconn
      (PaperLib.SimpleGraph.IsTree.isBlockGraph (isTree_starGraph 0))
    have hsim : G.simplicialVerts = ({0}ᶜ : Set (Fin 4)) := by
      ext v; simp only [mem_simplicialVerts_iff, isSimplicial_iff, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      refine ⟨fun h hv0 ↦ ?_, fun hv0 x hx y hy hxy ↦ ?_⟩
      · subst hv0; exact absurd (starGraph_adj.mp (h (starGraph_adj.mpr ⟨by decide, Or.inl rfl⟩)
          (starGraph_adj.mpr ⟨by decide, Or.inl rfl⟩) (by decide : (1 : Fin 4) ≠ 2))) (by decide)
      · rw [mem_neighborSet, starGraph_adj] at hx hy; simp only [hv0, false_or] at hx hy
        exact absurd (hx.2.trans hy.2.symm) hxy
    rw [hvar.2.1, hvar.2.2.1, hvar.2.2.2, simplicialNumber_def, hsim, Set.ncard_compl,
      Set.ncard_singleton, Nat.card_fin]
  have hcl : (trueTwinReduced G).cliqueNum = 2 := by
    rw [trueTwinReduced_eq_self hntw]; refine le_antisymm ?_ (by simpa using (by
      simp [IsClique, Set.Pairwise, G] :
        G.IsClique (({0, 1} : Finset (Fin 4)) : Set (Fin 4))).card_le_cliqueNum)
    obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
    have hsub : (S.erase 0).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      rw [Finset.mem_erase] at ha hb; by_contra hab
      exact (starGraph_adj.mp (hS.isClique ha.2 hb.2 hab)).2.elim ha.1 hb.1
    have := S.pred_card_le_card_erase (a := (0 : Fin 4)); rw [← hS.card_eq]; omega
  exact ⟨hconn, hdiam, hntw, hgpo, hcl, by rw [hgpo, hcl]; decide⟩

/-- Every pair of true twins in a graph is mutually maximally distant. -/
theorem IsTrueTwin.isMutuallyMaximallyDistant {V : Type*} {G : SimpleGraph V} {u v : V}
    (ht : G.IsTrueTwin u v) : G.IsMutuallyMaximallyDistant u v :=
  let h : ∀ ⦃a b : V⦄, G.IsTrueTwin a b → G.IsMaximallyDistant a b := fun a b hab w hw ↦ by
    rw [mem_neighborSet] at hw; rw [edist_eq_one_iff_adj.mpr hab.adj]
    by_cases hwb : w = b; · subst hwb; simp
    exact (edist_eq_one_iff_adj.mpr ((hab.adj_iff hw.ne' hwb).mp hw)).le
  ⟨h ht, h ht.symm⟩

/-- Adjacent mutually maximally distant vertices are necessarily true twins. -/
theorem isTrueTwin_of_isMutuallyMaximallyDistant_of_adj {V : Type*} {G : SimpleGraph V}
    {u v : V} (hm : G.IsMutuallyMaximallyDistant u v) (hadj : G.Adj u v) : G.IsTrueTwin u v :=
  isTrueTwin_iff.mpr ⟨hadj, fun w hwu hwv ↦
    let h1 : ∀ ⦃a b : V⦄, G.IsMaximallyDistant a b → G.Adj a b → G.Adj a w → w ≠ b → G.Adj b w :=
      fun a b hab hba haw hwb ↦ (edist_le_one_iff_adj_or_eq.mp (by
        simpa [edist_eq_one_iff_adj.mpr hba] using hab w haw)).resolve_right fun h ↦ hwb h.symm
    ⟨fun huw ↦ h1 hm.1 hadj huw hwv, fun hvw ↦ h1 hm.2 hadj.symm hvw hwu⟩⟩

/-- `trueTwinReduced G` never has any true twins. -/
theorem not_isTrueTwin_trueTwinReduced {V : Type*} (G : SimpleGraph V) (u v : V) :
    ¬ (trueTwinReduced G).IsTrueTwin u v := by
  intro ht; have ⟨hadj, hntw⟩ := (trueTwinReduced_adj G u v).mp ht.adj
  rw [isTrueTwin_iff] at hntw; push Not at hntw; obtain ⟨w, hwu, hwv, hdiff⟩ := hntw hadj
  have go : ∀ ⦃a b : V⦄, G.Adj a b → (trueTwinReduced G).IsTrueTwin a b → w ≠ a → w ≠ b →
      G.Adj a w → ¬ G.Adj b w → False := fun a b hab htab hwa hwb haw hnbw ↦
    hnbw ((trueTwinReduced_adj G b w).mp ((htab.adj_iff hwa hwb).mp
      ((trueTwinReduced_adj G a w).mpr ⟨haw, fun htaw ↦
        hnbw ((htaw.adj_iff hab.ne' hwb.symm).mp hab).symm⟩))).1
  exact hdiff.elim (fun h ↦ go hadj ht hwu hwv h.1 h.2)
    (fun h ↦ go hadj.symm ht.symm hwv hwu h.2 h.1)

/-- Applying `trueTwinReduced` twice is idempotent. -/
@[simp] theorem trueTwinReduced_trueTwinReduced {V : Type*} (G : SimpleGraph V) :
    trueTwinReduced (trueTwinReduced G) = trueTwinReduced G :=
  trueTwinReduced_eq_self (not_isTrueTwin_trueTwinReduced G)

private lemma exists_adj_not_isTrueTwin_of_ne_top {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (hGne : G ≠ ⊤) (x : V) : ∃ w : V, G.Adj x w ∧ ¬ G.IsTrueTwin x w := by
  by_contra! hall; let S := insert x (G.neighborSet x)
  have hcl : ∀ u ∈ S, insert u (G.neighborSet u) = S := fun u hu ↦
    hu.elim (· ▸ rfl) fun hxu ↦ (isTrueTwin_iff_insert_neighborSet_eq.mp (hall u hxu)).2.symm
  have hw {a b : V} (q : G.Walk a b) (ha : a ∈ S) : b ∈ S := by
    induction q with | nil => exact ha | @cons _ _ _ h1 _ ih => exact ih ((hcl _ ha) ▸ Or.inr h1)
  have huniv (v : V) : v ∈ S := hw (hG.preconnected x v).some (Or.inl rfl)
  exact hGne (by ext u v; simp only [top_adj]; exact ⟨fun h ↦ h.ne, fun huv ↦
    ((hcl u (huniv u)) ▸ huniv v).resolve_left huv.symm⟩)

private lemma edist_trueTwinReduced_eq_two_of_edist_eq_two {V : Type*} {G : SimpleGraph V}
    {u v : V} (h : G.edist u v = 2) : (trueTwinReduced G).edist u v = 2 := by
  have huv : u ≠ v := fun heq ↦ by subst heq; simp at h
  have hnadj : ¬ G.Adj u v := fun h1 ↦ by rw [edist_eq_one_iff_adj.mpr h1] at h; cases h
  obtain ⟨w, huw, hvw⟩ := (edist_eq_two_iff.mp h).2.2; rw [mem_neighborSet] at huw hvw
  exact le_antisymm (edist_le (Walk.cons ((trueTwinReduced_adj G u w).mpr
      ⟨huw, fun ht ↦ hnadj ((ht.adj_iff huv.symm hvw.ne).mpr hvw.symm)⟩)
    (Walk.cons ((trueTwinReduced_adj G w v).mpr
      ⟨hvw.symm, fun ht ↦ hnadj ((ht.adj_iff huw.ne huv).mp huw.symm).symm⟩) Walk.nil)))
    (h ▸ Hom.edist_le (⟨id, fun e ↦ trueTwinReduced_le G e⟩ : trueTwinReduced G →g G) u v)

private lemma edist_trueTwinReduced_eq_two_of_isTrueTwin {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (hGne : G ≠ ⊤) {u v : V} (ht : G.IsTrueTwin u v) :
    (trueTwinReduced G).edist u v = 2 := by
  obtain ⟨w, huw, hntw_uw⟩ := exists_adj_not_isTrueTwin_of_ne_top hG hGne u
  have hvw : G.Adj v w := (ht.adj_iff huw.ne' (fun heq ↦ hntw_uw (heq ▸ ht))).mp huw
  have hntw_vw : ¬ G.IsTrueTwin w v := fun htwv ↦ hntw_uw
    (isTrueTwin_iff_insert_neighborSet_eq.mpr ⟨huw.ne, (isTrueTwin_iff_insert_neighborSet_eq.mp
      ht).2.trans (isTrueTwin_iff_insert_neighborSet_eq.mp htwv.symm).2⟩)
  refine le_antisymm (edist_le (Walk.cons ((trueTwinReduced_adj G u w).mpr ⟨huw, hntw_uw⟩)
    (Walk.cons ((trueTwinReduced_adj G w v).mpr ⟨hvw.symm, hntw_vw⟩) Walk.nil))) ?_
  by_contra! hlt; rw [← one_add_one_eq_two] at hlt
  exact (edist_le_one_iff_adj_or_eq.mp (Order.le_of_lt_add_one hlt)).elim
    (fun h1 ↦ ((trueTwinReduced_adj G u v).mp h1).2 ht) ht.ne

private lemma dist_eq_two_of_diam_eq_two_of_not_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hdiam : G.diam = 2) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.dist u v = 2 := by
  have _ : Nonempty V := hG.nonempty; have := hG.pos_dist_of_ne huv
  have := hdiam ▸ dist_le_diam (connected_iff_ediam_ne_top.mp hG) (u := u) (v := v)
  have : G.dist u v ≠ 1 := fun h ↦ hnadj (edist_eq_one_iff_adj.mp
    (by rw [← (hG u v).coe_dist_eq_edist, h]; rfl))
  omega

/-- In a finite connected graph of diameter `2`, `G.strongResolvingGraph = twoCompl G`. -/
theorem strongResolvingGraph_eq_twoCompl_of_diam_eq_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hdiam : G.diam = 2) :
    G.strongResolvingGraph = twoCompl G := by
  have _ := nontrivial_of_diam_ne_zero (by rw [hdiam]; decide : G.diam ≠ 0)
  ext u v; rw [strongResolvingGraph_adj, twoCompl_adj_iff_dist hG, and_congr_right_iff]
  refine fun huv ↦ ⟨fun hm ↦ ?_, ?_⟩
  · by_cases hadj : G.Adj u v
    · exact Or.inr (isTrueTwin_of_isMutuallyMaximallyDistant_of_adj hm hadj)
    · exact Or.inl (dist_eq_two_of_diam_eq_two_of_not_adj hG hdiam huv hadj).ge
  · rintro (h2 | ht)
    · have := hdiam ▸ dist_le_diam (connected_iff_ediam_ne_top.mp hG) (u := u) (v := v)
      exact isMutuallyMaximallyDistant_of_dist_eq_diam hG (by omega)
    · exact IsTrueTwin.isMutuallyMaximallyDistant ht

/-- Removing true-twin edges from a finite connected graph of diameter `2` preserves
`strongResolvingGraph`: `(trueTwinReduced G).strongResolvingGraph = G.strongResolvingGraph`. -/
theorem strongResolvingGraph_trueTwinReduced_of_diam_eq_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hdiam : G.diam = 2) :
    (trueTwinReduced G).strongResolvingGraph = G.strongResolvingGraph := by
  have _ := nontrivial_of_diam_ne_zero (by rw [hdiam]; decide : G.diam ≠ 0)
  have hGne : G ≠ ⊤ := diam_eq_one.not.mp (by omega)
  have hed2 : ∀ {u v : V}, u ≠ v → ¬ G.Adj u v → (trueTwinReduced G).edist u v = 2 :=
    fun {u v} huv hn ↦ edist_trueTwinReduced_eq_two_of_edist_eq_two (by rw
      [← (hG u v).coe_dist_eq_edist, dist_eq_two_of_diam_eq_two_of_not_adj hG hdiam huv hn]; rfl)
  have hed_le : ∀ u v : V, (trueTwinReduced G).edist u v ≤ 2 := fun u v ↦ by
    by_cases huv : u = v; · subst huv; simp
    by_cases hadj : G.Adj u v
    · by_cases ht : G.IsTrueTwin u v
      · exact (edist_trueTwinReduced_eq_two_of_isTrueTwin hG hGne ht).le
      · exact (edist_eq_one_iff_adj.mpr ((trueTwinReduced_adj G u v).mpr ⟨hadj, ht⟩)).le.trans
          (by decide)
    · exact (hed2 huv hadj).le
  have hconn_red : (trueTwinReduced G).Connected := ⟨fun u v ↦
    edist_ne_top_iff_reachable.mp ((hed_le u v).trans_lt (by decide)).ne⟩
  have hdiam_red : (trueTwinReduced G).diam = 2 :=
    let ⟨a, b, hab, hnadj⟩ := ne_top_iff_exists_not_adj.mp hGne
    diam_eq_two_of_edist hconn_red hed_le (hed2 hab hnadj)
  simp only [strongResolvingGraph_eq_twoCompl_of_diam_eq_two hconn_red hdiam_red,
    strongResolvingGraph_eq_twoCompl_of_diam_eq_two hG hdiam, twoCompl_eq_compl_trueTwinReduced,
    trueTwinReduced_trueTwinReduced]

/-- Repaired diameter-`2` outer general position formula: for every finite connected graph `G` of
diameter `2`, `G.outerGeneralPositionNumber = (trueTwinReduced G).indepNum`
(and `(trueTwinReduced G).indepNum = (twoCompl G).cliqueNum`). -/
theorem prop_outer_diam_2_repaired {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hdiam : G.diam = 2) :
    G.outerGeneralPositionNumber = (trueTwinReduced G).indepNum ∧
      (trueTwinReduced G).indepNum = (twoCompl G).cliqueNum := by
  rw [hG.outerGeneralPositionNumber_eq_cliqueNum_strongResolvingGraph,
    strongResolvingGraph_eq_twoCompl_of_diam_eq_two hG hdiam,
    twoCompl_eq_compl_trueTwinReduced, cliqueNum_compl]; exact ⟨rfl, rfl⟩

/-- Twin-free diameter-`2` outer general position formula: if `G` has diameter `2` and no
true twins, then `G.outerGeneralPositionNumber = G.indepNum`. -/
theorem prop_outer_diam_2_no_trueTwin {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hdiam : G.diam = 2)
    (htw : ∀ u v : V, ¬ G.IsTrueTwin u v) : G.outerGeneralPositionNumber = G.indepNum := by
  simpa [trueTwinReduced_eq_self htw] using (prop_outer_diam_2_repaired hG hdiam).1

/-! ### 4. Lower Bound via `(k - 1)`-Independence and Sharpness Families -/

/-- Lower bound via `(k - 1)`-independence number: if `G` is a finite connected graph of diameter
`k ≥ 2`, then `G.distIndepNum (k - 1) ≤ G.outerGeneralPositionNumber`. -/
theorem prop_gpo_ge_distIndepNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {k : ℕ} (hk : G.diam = k) (hk2 : 2 ≤ k) :
    G.distIndepNum (k - 1) ≤ G.outerGeneralPositionNumber := by
  have _ : Nonempty V := hG.nonempty; obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
  have _ : Nontrivial V := ⟨⟨a, b, fun h ↦ by simp [h, hk] at hab; omega⟩⟩
  obtain ⟨S, hS⟩ := G.exists_isNDistIndepSet_distIndepNum (k - 1)
  have hcl : G.strongResolvingGraph.IsClique (S : Set V) := fun u hu v hv huv ↦ by
    have : k - 1 < G.dist u v := by
      exact_mod_cast (hG u v).coe_dist_eq_edist.symm ▸
        isDistIndepSet_iff.mp hS.isDistIndepSet hu hv huv
    have : G.dist u v ≤ k := hk ▸ dist_le_diam (connected_iff_ediam_ne_top.mp hG)
    exact (hG.strongResolvingGraph_adj_iff u v).mpr
      (isMutuallyMaximallyDistant_of_dist_eq_diam hG (by omega))
  rw [hG.outerGeneralPositionNumber_eq_cliqueNum_strongResolvingGraph, ← hS.card_eq]
  exact hcl.card_le_cliqueNum

private lemma ncard_leafSet_of_iff {V : Type*} {G : SimpleGraph V} {n : ℕ} (f : Fin n → V)
    (hinj : Function.Injective f) (hiff : ∀ x : V, G.IsLeaf x ↔ ∃ i : Fin n, x = f i) :
    G.leafSet.ncard = n := by
  rw [show G.leafSet = Set.range f from Set.ext fun x ↦ by
    simp only [mem_leafSet_iff, hiff, Set.mem_range, eq_comm],
    Set.ncard_range_of_injective hinj, Nat.card_fin]

private lemma leaf_sharpness_sandwich {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {k m : ℕ} (hdiam : G.diam = k) (hk2 : 2 ≤ k) (d : V → V → ℕ)
    (hd : ∀ u v : V, G.dist u v = d u v) (f : Fin m → V) (hleaf : G.leafSet.ncard = m)
    (hiff : ∀ x : V, G.IsLeaf x ↔ ∃ i : Fin m, x = f i)
    (hdist : ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → d (f i₁) (f i₂) = k)
    (hstep : ∀ x : V, x ∉ G.leafSet → ∀ v : V, v ≠ x → ∃ w : V, G.Adj x w ∧ d x v < d v w) :
    G.distIndepNum (k - 1) = m ∧ G.outerGeneralPositionNumber = m ∧
      G.outerGeneralPositionNumber = G.leafSet.ncard := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hm_le : m ≤ G.distIndepNum (k - 1) := by
    have hle := ((by simp : (G.leafFinset : Set V) = G.leafSet) ▸ (by
      rw [isDistIndepSet_iff]; intro u hu v hv huv
      obtain ⟨i₁, rfl⟩ := (hiff u).mp hu; obtain ⟨i₂, rfl⟩ := (hiff v).mp hv
      rw [← (hG _ _).coe_dist_eq_edist, hd, hdist i₁ i₂ (fun h ↦ huv (congrArg f h))]
      norm_cast; omega : G.IsDistIndepSet (k - 1) G.leafSet)).card_le_distIndepNum
    rwa [card_leafFinset_eq_ncard_leafSet, hleaf] at hle
  have hgpo_le : G.outerGeneralPositionNumber ≤ m :=
    (outerGeneralPositionNumber_le_strongResolvingBoundaryNum hG).trans
      ((strongResolvingBoundaryNum_def _ ▸ Set.ncard_le_ncard (fun x hx ↦ by
        by_contra hnl; obtain ⟨v, hvx, hm⟩ := (mem_strongResolvingBoundary_iff _ x).mp hx
        obtain ⟨w, hw, _⟩ := hstep x hnl v hvx
        have := (isMaximallyDistant_iff_dist (hG x v)).mp hm.1 w hw; rw [hd, hd] at this; omega)
        G.leafSet.toFinite).trans hleaf.le)
  have := prop_gpo_ge_distIndepNum hG hdiam hk2; exact ⟨by omega, by omega, by omega⟩

private lemma pick_ne_fin {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ∃ j : Fin n, j ≠ i :=
  ⟨if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩,
    by split_ifs <;> intro h <;> simp [Fin.ext_iff] at h <;> omega⟩

private lemma path_walk_le {V : Type*} {G : SimpleGraph V} {k : ℕ} (f : Fin (k + 1) → V)
    (hadj : ∀ j : Fin (k + 1), ∀ hj : j.1 + 1 < k + 1, G.Adj (f j) (f ⟨j.1 + 1, hj⟩)) :
    ∀ (d : ℕ) (a b : Fin (k + 1)), a.1 + d = b.1 → ∃ p : G.Walk (f a) (f b), p.length = d
  | 0, a, b, h => (Fin.ext (by omega) : a = b) ▸ ⟨Walk.nil, rfl⟩
  | d + 1, a, b, h => let ⟨p, hp⟩ := path_walk_le f hadj d ⟨a.1 + 1, by omega⟩ b (by dsimp; omega)
    ⟨Walk.cons (hadj a (by omega)) p, by simp [hp]⟩

private lemma path_walk {V : Type*} {G : SimpleGraph V} {k : ℕ} (f : Fin (k + 1) → V)
    (hadj : ∀ j : Fin (k + 1), ∀ hj : j.1 + 1 < k + 1, G.Adj (f j) (f ⟨j.1 + 1, hj⟩))
    (a b : Fin (k + 1)) : ∃ p : G.Walk (f a) (f b), p.length = (a.1 - b.1) + (b.1 - a.1) := by
  rcases le_total a.1 b.1 with h | h
  · obtain ⟨p, hp⟩ := path_walk_le f hadj (b.1 - a.1) a b (by omega); exact ⟨p, by omega⟩
  · obtain ⟨p, hp⟩ := path_walk_le f hadj (a.1 - b.1) b a (by omega)
    exact ⟨p.reverse, by simp only [Walk.length_reverse, hp]; omega⟩

private lemma dist_eq_of_walk_lip {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (d : V → V → ℕ) (hex : ∀ u v : V, ∃ p : G.Walk u v, p.length = d u v)
    (h0 : ∀ x : V, d x x = 0) (hlip : ∀ {u w : V}, G.Adj u w → ∀ v : V, d u v ≤ 1 + d w v)
    (u v : V) : G.dist u v = d u v := by
  refine le_antisymm (let ⟨p, hp⟩ := hex u v; hp ▸ dist_le p) ?_
  obtain ⟨p, _, hp⟩ := hG.exists_path_of_dist u v
  suffices ∀ {a b} (q : G.Walk a b), d a b ≤ q.length from hp ▸ this p
  intro a b q; induction q with
  | @nil x => simp [h0 x]
  | @cons _ _ b hadj _ ih => have := hlip hadj b; rw [Walk.length_cons]; omega

private lemma arm_step_up {α : Type*} [DecidableEq α] {c : ℕ} {i₁ i₂ : α} {j₁ j₂ : ℕ}
    (h : ¬ (i₂ = i₁ ∧ j₁ < j₂)) (hne : ¬ (i₁ = i₂ ∧ j₁ = j₂)) :
    (if i₁ = i₂ then (j₁ - j₂) + (j₂ - j₁) else j₁ + j₂ + c) <
      (if i₂ = i₁ then (j₂ - (j₁ + 1)) + ((j₁ + 1) - j₂) else j₂ + (j₁ + 1) + c) := by
  by_cases hi : i₁ = i₂
  · subst hi; simp only [true_and] at h hne; rw [ite_eq_left rfl, ite_eq_left rfl]; omega
  · rw [ite_eq_right hi, ite_eq_right (Ne.symm hi)]; omega

/-- Exact distance function on `uniformSubdividedStar s (r + 1)`. -/
def subdividedStarDist {s r : ℕ} :
    Option (Σ _ : Fin s, Fin (r + 1)) → Option (Σ _ : Fin s, Fin (r + 1)) → ℕ
  | none, none => 0 | none, some ⟨_, j⟩ => j.1 + 1 | some ⟨_, j⟩, none => j.1 + 1
  | some ⟨i₁, j₁⟩, some ⟨i₂, j₂⟩ =>
    if i₁ = i₂ then (j₁.1 - j₂.1) + (j₂.1 - j₁.1) else j₁.1 + j₂.1 + 2

private lemma subdividedStarDist_le_add_one {s r : ℕ}
    {u w : Option (Σ _ : Fin s, Fin (r + 1))}
    (hadj : (uniformSubdividedStar s (r + 1)).Adj u w)
    (v : Option (Σ _ : Fin s, Fin (r + 1))) :
    subdividedStarDist u v ≤ 1 + subdividedStarDist w v := by
  rw [uniformSubdividedStar_def] at hadj
  rcases u with _ | ⟨_, _⟩ <;> rcases w with _ | ⟨_, _⟩ <;> rcases v with _ | ⟨_, _⟩
  all_goals try exact absurd hadj (not_subdividedStar_adj_none_none s (fun _ ↦ r + 1))
  all_goals simp only [subdividedStar_adj_none_some, subdividedStar_adj_some_none,
    subdividedStar_adj_some_some] at hadj
  all_goals dsimp [subdividedStarDist]; (try split_ifs) <;> omega

private lemma subdividedStar_exists_walk_eq_dist (s r : ℕ)
    (u v : Option (Σ _ : Fin s, Fin (r + 1))) :
    ∃ p : (uniformSubdividedStar s (r + 1)).Walk u v, p.length = subdividedStarDist u v := by
  have seg (i : Fin s) (a b : Fin (r + 1)) := path_walk (G := uniformSubdividedStar s (r + 1))
    (fun j ↦ some ⟨i, j⟩) (fun _ _ ↦ by
      rw [uniformSubdividedStar_def, subdividedStar_adj_some_some]; exact ⟨rfl, Or.inl rfl⟩) a b
  have arm (i : Fin s) (j : Fin (r + 1)) :
      ∃ p : (uniformSubdividedStar s (r + 1)).Walk none (some ⟨i, j⟩), p.length = j.1 + 1 :=
    let ⟨p, hp⟩ := seg i 0 j
    ⟨Walk.cons (by rw [uniformSubdividedStar_def, subdividedStar_adj_none_some]; rfl) p,
      by simp [hp]⟩
  rcases u with _ | ⟨i₁, j₁⟩ <;> rcases v with _ | ⟨i₂, j₂⟩
  · exact ⟨Walk.nil, rfl⟩
  · exact arm i₂ j₂
  · obtain ⟨p, hp⟩ := arm i₁ j₁; exact ⟨p.reverse, by simp [hp, subdividedStarDist]⟩
  · by_cases hi : i₁ = i₂
    · subst hi; obtain ⟨p, hp⟩ := seg i₁ j₁ j₂; exact ⟨p, by simp [subdividedStarDist, hp]⟩
    · obtain ⟨p₁, hp₁⟩ := arm i₁ j₁; obtain ⟨p₂, hp₂⟩ := arm i₂ j₂
      exact ⟨p₁.reverse.append p₂, by simp [subdividedStarDist, hp₁, hp₂, hi]; omega⟩

/-- Exact shortest-path distance formula in `uniformSubdividedStar s (r + 1)`. -/
theorem dist_subdividedStar (s r : ℕ) (u v : Option (Σ _ : Fin s, Fin (r + 1))) :
    (uniformSubdividedStar s (r + 1)).dist u v = subdividedStarDist u v :=
  dist_eq_of_walk_lip (connected_subdividedStar s (fun _ ↦ r + 1)) subdividedStarDist
    (subdividedStar_exists_walk_eq_dist s r)
    (fun x ↦ by cases x <;> simp [subdividedStarDist]) subdividedStarDist_le_add_one u v

/-- For `2 ≤ s`, `uniformSubdividedStar s (r + 1)` has diameter `2 * r + 2`. -/
theorem diam_subdividedStar (s r : ℕ) (hs : 2 ≤ s) :
    (uniformSubdividedStar s (r + 1)).diam = 2 * r + 2 :=
  diam_eq_of_bounds (connected_subdividedStar s (fun _ ↦ r + 1)) (fun u v ↦ by
    rw [dist_subdividedStar]; rcases u with _ | ⟨_, _⟩ <;> rcases v with _ | ⟨_, _⟩ <;>
      dsimp [subdividedStarDist] <;> (try split_ifs) <;> omega)
    ⟨some ⟨⟨0, by omega⟩, Fin.last r⟩, some ⟨⟨1, by omega⟩, Fin.last r⟩, by
      rw [dist_subdividedStar]; dsimp [subdividedStarDist]; omega⟩

/-- Leaf characterization in `uniformSubdividedStar s (r + 1)` for `2 ≤ s`. -/
theorem isLeaf_subdividedStar_iff {s r : ℕ} (hs : 2 ≤ s)
    (x : Option (Σ _ : Fin s, Fin (r + 1))) :
    (uniformSubdividedStar s (r + 1)).IsLeaf x ↔ ∃ i : Fin s, x = some ⟨i, Fin.last r⟩ := by
  rcases x with _ | ⟨i, j⟩
  · refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ by cases h⟩
    have h01 := h.eq_of_adj
      (by simp : (uniformSubdividedStar s (r + 1)).Adj none (some ⟨⟨0, by omega⟩, 0⟩))
      (by simp : (uniformSubdividedStar s (r + 1)).Adj none (some ⟨⟨1, by omega⟩, 0⟩))
    have := congrArg (Option.elim · 0 (fun p ↦ p.1.1)) h01
    dsimp at this; omega
  · refine ⟨fun hx ↦ ?_, fun ⟨i', hi'⟩ ↦ ?_⟩
    · by_contra! hne; have hj : j.1 < r := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2)
        fun h ↦ hne i (by rw [show j = Fin.last r from Fin.ext h])
      have hup : (uniformSubdividedStar s (r + 1)).Adj (some ⟨i, j⟩)
          (some ⟨i, ⟨j.1 + 1, by omega⟩⟩) := by
        rw [uniformSubdividedStar_def, subdividedStar_adj_some_some]; exact ⟨rfl, Or.inl rfl⟩
      by_cases hj0 : j.1 = 0
      · cases hx.eq_of_adj hup ((subdividedStar_adj_some_none s (fun _ ↦ r + 1) ⟨i, j⟩).mpr hj0)
      · have heq := hx.eq_of_adj hup ((subdividedStar_adj_some_some s (fun _ ↦ r + 1) ⟨i, j⟩
          ⟨i, ⟨j.1 - 1, by omega⟩⟩).mpr ⟨rfl, Or.inr (by dsimp; omega)⟩)
        have h2 := congrArg (Option.elim · 0 (fun p ↦ p.2.1)) heq
        dsimp at h2; omega
    · cases hi'; by_cases hr : r = 0
      · subst hr; refine ⟨none, by simp, fun w hw ↦ ?_⟩
        rcases w with _ | ⟨_, _⟩; · rfl
        rw [uniformSubdividedStar_def, subdividedStar_adj_some_some] at hw; dsimp at hw; omega
      · refine ⟨some ⟨i, ⟨r - 1, by omega⟩⟩, by simp [Fin.val_last]; omega, fun w hw ↦ ?_⟩
        rcases w with _ | ⟨i', j'⟩
        · simp only [uniformSubdividedStar_def, subdividedStar_adj_some_none, Fin.val_last] at hw
          omega
        · simp only [uniformSubdividedStar_def, subdividedStar_adj_some_some, Fin.val_last] at hw
          rcases hw with ⟨rfl, _ | _⟩
          · omega
          · rw [show j' = ⟨r - 1, by omega⟩ from Fin.ext (by dsimp; omega)]

/-- For `2 ≤ s`, `uniformSubdividedStar s (r + 1)` has `s` leaves. -/
theorem ncard_leafSet_subdividedStar {s r : ℕ} (hs : 2 ≤ s) :
    (uniformSubdividedStar s (r + 1)).leafSet.ncard = s :=
  ncard_leafSet_of_iff (fun i : Fin s ↦ some ⟨i, Fin.last r⟩)
    (fun _ _ h ↦ congrArg Sigma.fst (Option.some.inj h)) (isLeaf_subdividedStar_iff hs)

/-- Exact `(2 * r + 1)`-independence number and outer general position number of
`uniformSubdividedStar s (r + 1)` for `2 ≤ s`: both equal `s = leafSet.ncard`. -/
theorem distIndepNum_and_outerGeneralPositionNumber_subdividedStar {s r : ℕ} (hs : 2 ≤ s) :
    (uniformSubdividedStar s (r + 1)).distIndepNum (2 * r + 1) = s ∧
      (uniformSubdividedStar s (r + 1)).outerGeneralPositionNumber = s ∧
      (uniformSubdividedStar s (r + 1)).outerGeneralPositionNumber =
        (uniformSubdividedStar s (r + 1)).leafSet.ncard := by
  have _ : Nontrivial (Option (Σ _ : Fin s, Fin (r + 1))) :=
    ⟨⟨none, some ⟨⟨0, by omega⟩, 0⟩, by simp⟩⟩
  refine leaf_sharpness_sandwich (connected_subdividedStar s (fun _ ↦ r + 1))
    (diam_subdividedStar s r hs) (by omega) subdividedStarDist (dist_subdividedStar s r) _
    (ncard_leafSet_subdividedStar hs) (isLeaf_subdividedStar_iff hs)
    (fun i₁ i₂ hi ↦ by simp [subdividedStarDist, hi]; omega) fun x hnl v hvx ↦ ?_
  rcases x with _ | ⟨i, j⟩
  · rcases v with _ | ⟨i₁, _⟩; · exact (hvx rfl).elim
    obtain ⟨i₂, hi₂⟩ := pick_ne_fin hs i₁; exact ⟨some ⟨i₂, 0⟩, by simp, by
      dsimp [subdividedStarDist]; rw [ite_eq_right hi₂.symm]; omega⟩
  · have hjr : j.1 < r := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) fun h ↦
      hnl ((isLeaf_subdividedStar_iff hs _).mpr
        ⟨i, by rw [show j = Fin.last r from Fin.ext h]⟩)
    rcases v with _ | ⟨i', j'⟩
    · exact ⟨some ⟨i, ⟨j.1 + 1, by omega⟩⟩, by simp, by dsimp [subdividedStarDist]; omega⟩
    · by_cases hsame : i' = i ∧ j.1 < j'.1
      · rcases hsame with ⟨rfl, hlt⟩; by_cases hj0 : j.1 = 0
        · exact ⟨none, by simp [hj0], by dsimp [subdividedStarDist]; rw [ite_eq_left rfl]; omega⟩
        · exact ⟨some ⟨i', ⟨j.1 - 1, by omega⟩⟩, by
            rw [subdividedStar_adj_some_some]; exact ⟨rfl, Or.inr (by dsimp; omega)⟩, by
            dsimp [subdividedStarDist]; rw [ite_eq_left rfl, ite_eq_left rfl]; omega⟩
      · exact ⟨some ⟨i, ⟨j.1 + 1, by omega⟩⟩, by simp, arm_step_up hsame fun ⟨hi, hj⟩ ↦
          hvx (by cases hi; rw [show j' = j from Fin.ext hj.symm])⟩

/-- Exact `(2 * r + 1)`-independence number of `uniformSubdividedStar s (r + 1)` for `2 ≤ s`. -/
theorem distIndepNum_subdividedStar {s r : ℕ} (hs : 2 ≤ s) :
    (uniformSubdividedStar s (r + 1)).distIndepNum (2 * r + 1) = s :=
  (distIndepNum_and_outerGeneralPositionNumber_subdividedStar hs).1
/-- Exact outer general position number of `uniformSubdividedStar s (r + 1)` for `2 ≤ s`. -/
theorem outerGeneralPositionNumber_subdividedStar {s r : ℕ} (hs : 2 ≤ s) :
    (uniformSubdividedStar s (r + 1)).outerGeneralPositionNumber = s :=
  (distIndepNum_and_outerGeneralPositionNumber_subdividedStar hs).2.1

/-- The clique with attached paths $K_n^t$: clique `(i, 0)` and paths `(i, 0) - ... - (i, t)`. -/
def cliqueAttachedPaths (n t : ℕ) : SimpleGraph (Fin n × Fin (t + 1)) where
  Adj u v := (u.1 ≠ v.1 ∧ u.2.1 = 0 ∧ v.2.1 = 0) ∨
    (u.1 = v.1 ∧ (u.2.1 + 1 = v.2.1 ∨ v.2.1 + 1 = u.2.1))
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hne, h1, h2⟩ ↦ Or.inl ⟨hne.symm, h2, h1⟩)
    fun ⟨heq, hj⟩ ↦ Or.inr ⟨heq.symm, hj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨hne, _⟩ ↦ hne rfl) fun ⟨_, hj⟩ ↦ by omega⟩

lemma cliqueAttachedPaths_def (n t : ℕ) (u v : Fin n × Fin (t + 1)) :
    (cliqueAttachedPaths n t).Adj u v = ((u.1 ≠ v.1 ∧ u.2.1 = 0 ∧ v.2.1 = 0) ∨
      (u.1 = v.1 ∧ (u.2.1 + 1 = v.2.1 ∨ v.2.1 + 1 = u.2.1))) := by rw [cliqueAttachedPaths]

@[simp, grind =]
theorem cliqueAttachedPaths_adj (n t : ℕ) (u v : Fin n × Fin (t + 1)) :
    (cliqueAttachedPaths n t).Adj u v ↔ (u.1 ≠ v.1 ∧ u.2.1 = 0 ∧ v.2.1 = 0) ∨
      (u.1 = v.1 ∧ (u.2.1 + 1 = v.2.1 ∨ v.2.1 + 1 = u.2.1)) := by rw [cliqueAttachedPaths_def]

/-- Exact distance function on `cliqueAttachedPaths n t`. -/
def cliqueAttachedPathsDist {n t : ℕ} (u v : Fin n × Fin (t + 1)) : ℕ :=
  if u.1 = v.1 then (u.2.1 - v.2.1) + (v.2.1 - u.2.1) else u.2.1 + v.2.1 + 1

private lemma cliqueAttachedPathsDist_le_add_one {n t : ℕ} {u w : Fin n × Fin (t + 1)}
    (hadj : (cliqueAttachedPaths n t).Adj u w) (v : Fin n × Fin (t + 1)) :
    cliqueAttachedPathsDist u v ≤ 1 + cliqueAttachedPathsDist w v := by
  rw [cliqueAttachedPaths_adj] at hadj; rcases hadj with ⟨_, h1, h2⟩ | ⟨heq, _⟩
  · dsimp [cliqueAttachedPathsDist]; split_ifs <;> omega
  · dsimp [cliqueAttachedPathsDist]; rw [heq]; split_ifs <;> omega

private lemma cliqueAttachedPaths_exists_walk_eq_dist (n t : ℕ) (u v : Fin n × Fin (t + 1)) :
    ∃ p : (cliqueAttachedPaths n t).Walk u v, p.length = cliqueAttachedPathsDist u v := by
  have seg (i : Fin n) (a b : Fin (t + 1)) := path_walk (G := cliqueAttachedPaths n t)
    (fun j ↦ (i, j)) (fun j _ ↦ by simp) a b
  rcases u with ⟨i₁, j₁⟩; rcases v with ⟨i₂, j₂⟩
  by_cases hi : i₁ = i₂
  · subst hi; obtain ⟨p, hp⟩ := seg i₁ j₁ j₂; exact ⟨p, by simp [cliqueAttachedPathsDist, hp]⟩
  · obtain ⟨p₁, hp₁⟩ := seg i₁ j₁ 0; obtain ⟨p₂, hp₂⟩ := seg i₂ 0 j₂
    exact ⟨p₁.append (Walk.cons (by simp [hi]) p₂), by
      simp [cliqueAttachedPathsDist, hp₁, hp₂, hi]; omega⟩

/-- `cliqueAttachedPaths n t` is connected whenever `1 ≤ n`. -/
theorem connected_cliqueAttachedPaths {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    (cliqueAttachedPaths n t).Connected :=
  have _ : Nonempty (Fin n × Fin (t + 1)) := ⟨(⟨0, by omega⟩, 0)⟩
  ⟨fun u v ↦ ⟨(cliqueAttachedPaths_exists_walk_eq_dist n t u v).choose⟩⟩

/-- Exact shortest-path distance formula in `cliqueAttachedPaths n t`. -/
theorem dist_cliqueAttachedPaths {n : ℕ} (hn : 1 ≤ n) (t : ℕ) (u v : Fin n × Fin (t + 1)) :
    (cliqueAttachedPaths n t).dist u v = cliqueAttachedPathsDist u v :=
  dist_eq_of_walk_lip (connected_cliqueAttachedPaths hn t) cliqueAttachedPathsDist
    (cliqueAttachedPaths_exists_walk_eq_dist n t)
    (fun _ ↦ by simp [cliqueAttachedPathsDist]) cliqueAttachedPathsDist_le_add_one u v

/-- For `2 ≤ n`, `cliqueAttachedPaths n t` has diameter `2 * t + 1`. -/
theorem diam_cliqueAttachedPaths (n t : ℕ) (hn : 2 ≤ n) :
    (cliqueAttachedPaths n t).diam = 2 * t + 1 :=
  diam_eq_of_bounds (connected_cliqueAttachedPaths (by omega : 1 ≤ n) t) (fun u v ↦ by
    rw [dist_cliqueAttachedPaths (by omega)]; dsimp [cliqueAttachedPathsDist]
    split_ifs <;> omega)
    ⟨(⟨0, by omega⟩, Fin.last t), (⟨1, by omega⟩, Fin.last t), by
      rw [dist_cliqueAttachedPaths (by omega)]; dsimp [cliqueAttachedPathsDist]; omega⟩

/-- Leaf characterization in `cliqueAttachedPaths n t` for `2 ≤ n` and `1 ≤ t`. -/
theorem isLeaf_cliqueAttachedPaths_iff {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t)
    (x : Fin n × Fin (t + 1)) :
    (cliqueAttachedPaths n t).IsLeaf x ↔ ∃ i : Fin n, x = (i, Fin.last t) := by
  rcases x with ⟨i, j⟩; refine ⟨fun hx ↦ ?_, fun ⟨i', hi'⟩ ↦ ?_⟩
  · by_contra! hne; have hjt : j.1 < t := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2)
      fun h ↦ hne i (Prod.ext rfl (Fin.ext h))
    have hup : (cliqueAttachedPaths n t).Adj (i, j) (i, ⟨j.1 + 1, by omega⟩) := by simp
    by_cases hj0 : j.1 = 0
    · obtain ⟨i', hi'⟩ := pick_ne_fin hn i
      exact hi' (congrArg Prod.fst (hx.eq_of_adj hup (by
        simp [Ne.symm hi', hj0] : (cliqueAttachedPaths n t).Adj (i, j) (i', 0)))).symm
    · have heq := hx.eq_of_adj hup ((cliqueAttachedPaths_adj n t (i, j)
        (i, ⟨j.1 - 1, by omega⟩)).mpr (Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩))
      simp only [Prod.mk.injEq, Fin.ext_iff] at heq; omega
  · cases hi'; refine ⟨(i, ⟨t - 1, by omega⟩), ?_, fun w hw ↦ ?_⟩
    · simp only [cliqueAttachedPaths_adj, true_and, Fin.val_last]; right; omega
    · rcases w with ⟨_, _⟩; simp only [cliqueAttachedPaths_adj, Fin.val_last] at hw
      rcases hw with ⟨_, h1, _⟩ | ⟨rfl, _ | _⟩ <;>
        [omega; omega; exact Prod.ext rfl (Fin.ext (by dsimp; omega))]

/-- For `2 ≤ n` and `1 ≤ t`, `cliqueAttachedPaths n t` has `n` leaves. -/
theorem ncard_leafSet_cliqueAttachedPaths {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) :
    (cliqueAttachedPaths n t).leafSet.ncard = n :=
  ncard_leafSet_of_iff (fun i : Fin n ↦ (i, Fin.last t))
    (fun _ _ h ↦ (Prod.mk.inj h).1) (isLeaf_cliqueAttachedPaths_iff hn ht)

/-- Exact `(2 * t)`-independence number and outer general position number of
`cliqueAttachedPaths n t` for `2 ≤ n` and `1 ≤ t`: both equal `n = leafSet.ncard`. -/
theorem distIndepNum_and_outerGeneralPositionNumber_cliqueAttachedPaths {n t : ℕ}
    (hn : 2 ≤ n) (ht : 1 ≤ t) :
    (cliqueAttachedPaths n t).distIndepNum (2 * t) = n ∧
      (cliqueAttachedPaths n t).outerGeneralPositionNumber = n ∧
      (cliqueAttachedPaths n t).outerGeneralPositionNumber =
        (cliqueAttachedPaths n t).leafSet.ncard := by
  have _ : Nontrivial (Fin n × Fin (t + 1)) :=
    ⟨⟨(⟨0, by omega⟩, 0), (⟨1, by omega⟩, 0), by simp [Fin.ext_iff]⟩⟩
  refine leaf_sharpness_sandwich (connected_cliqueAttachedPaths (by omega : 1 ≤ n) t)
    (diam_cliqueAttachedPaths n t hn) (by omega) cliqueAttachedPathsDist
    (dist_cliqueAttachedPaths (n := n) (by omega) t) _ (ncard_leafSet_cliqueAttachedPaths hn ht)
    (isLeaf_cliqueAttachedPaths_iff hn ht)
    (fun i₁ i₂ hi ↦ by simp [cliqueAttachedPathsDist, hi]; omega) fun x hnl v hvx ↦ ?_
  rcases x with ⟨i, j⟩; rcases v with ⟨i', j'⟩
  have hjt : j.1 < t := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) fun h ↦
    hnl ((isLeaf_cliqueAttachedPaths_iff hn ht _).mpr ⟨i, Prod.ext rfl (Fin.ext h)⟩)
  by_cases hsame : i' = i ∧ j.1 < j'.1
  · rcases hsame with ⟨rfl, hlt⟩; by_cases hj0 : j.1 = 0
    · obtain ⟨i'', hi''⟩ := pick_ne_fin hn i'; exact ⟨(i'', 0), by simp [hi''.symm, hj0], by
        dsimp [cliqueAttachedPathsDist]; rw [ite_eq_left rfl, ite_eq_right hi''.symm]; omega⟩
    · exact ⟨(i', ⟨j.1 - 1, by omega⟩),
        by rw [cliqueAttachedPaths_adj]; exact Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩,
        by dsimp [cliqueAttachedPathsDist]; rw [ite_eq_left rfl, ite_eq_left rfl]; omega⟩
  · exact ⟨(i, ⟨j.1 + 1, by omega⟩), by simp, arm_step_up hsame
      fun ⟨hi, hj⟩ ↦ hvx (Prod.ext hi.symm (Fin.ext hj.symm))⟩

/-- Exact `(2 * t)`-independence number of `cliqueAttachedPaths n t` for `2 ≤ n`, `1 ≤ t`. -/
theorem distIndepNum_cliqueAttachedPaths {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) :
    (cliqueAttachedPaths n t).distIndepNum (2 * t) = n :=
  (distIndepNum_and_outerGeneralPositionNumber_cliqueAttachedPaths hn ht).1
/-- Exact outer general position number of `cliqueAttachedPaths n t` for `2 ≤ n`, `1 ≤ t`. -/
theorem outerGeneralPositionNumber_cliqueAttachedPaths {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) :
    (cliqueAttachedPaths n t).outerGeneralPositionNumber = n :=
  (distIndepNum_and_outerGeneralPositionNumber_cliqueAttachedPaths hn ht).2.1

/-- Sharpness of the `(k - 1)`-independence lower bound for all `k ≥ 2`: there exists a
finite connected graph `G` with `G.diam = k` and
`G.outerGeneralPositionNumber = G.distIndepNum (k - 1)`. -/
theorem prop_gpo_ge_distIndepNum_sharp {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.Connected ∧ G.diam = k ∧ G.outerGeneralPositionNumber = G.distIndepNum (k - 1) := by
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨t, ht⟩
  · obtain ⟨h1, h2, _⟩ :=
      distIndepNum_and_outerGeneralPositionNumber_subdividedStar (r := r - 1) (le_refl 2)
    exact ⟨_, inferInstance, uniformSubdividedStar 2 (r - 1 + 1),
      connected_subdividedStar 2 (fun _ ↦ r - 1 + 1),
      (by omega : k = 2 * (r - 1) + 2) ▸ diam_subdividedStar 2 (r - 1) (le_refl 2),
      by rw [(by omega : k - 1 = 2 * (r - 1) + 1), h1, h2]⟩
  · obtain ⟨h1, h2, _⟩ := distIndepNum_and_outerGeneralPositionNumber_cliqueAttachedPaths
      (le_refl 2) (by omega : 1 ≤ t)
    exact ⟨_, inferInstance, cliqueAttachedPaths 2 t, connected_cliqueAttachedPaths (by omega) t,
      (by omega : k = 2 * t + 1) ▸ diam_cliqueAttachedPaths 2 t (le_refl 2),
      by rw [(by omega : k - 1 = 2 * t), h1, h2]⟩

end Papers.arxiv_2408_15951
