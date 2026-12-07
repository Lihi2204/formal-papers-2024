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

public import PaperLib.Combinatorics.SimpleGraph.BlockGraph.Basic
public import Papers.arxiv_2408_15951.CyclePlusPendant

import Papers.arxiv_2408_15951.Defs
import Papers.arxiv_2408_15951.OuterGeneralPosition

/-!
# Dual General Position Numbers of Strong Products (`arXiv:2408.15951v1`, Section 4.2)

Section 4.2 of Dokyeesun, Klavžar, Kuziak, and Tian (2024):

- **Theorem 4.6**: lower and upper bounds on `(G ⊠ H).dualGeneralPositionNumber`
  for finite connected graphs `G` and `H` (`thm_strong_dual_bounds`).
- Pairwise incomparability witnesses for all six strict inequalities among the three upper bounds
  using `(C_5^+, C_5^+)`, `(P_3, C_7^+)`, and `(C_7^+, P_3)`.
- **Theorem 4.7** and sharpness: `((⊤ : SimpleGraph V) ⊠ H).dualGeneralPositionNumber
  = Nat.card V * H.dualGeneralPositionNumber`, and equality with the simplicial lower bound when
  `H.dualGeneralPositionNumber = H.simplicialNumber` (for instance, when `H` is a block graph).
-/

public section

namespace Papers.arxiv_2408_15951

open SimpleGraph
open scoped SimpleGraph

/-! ### 1. Dual General Position Bounds on Strong Products (Theorem 4.6) -/

section StrongDualBounds

private lemma simplicialVerts_prod_subset_simplicialVerts_strongProd {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.simplicialVerts ×ˢ H.simplicialVerts ⊆ (G ⊠ H).simplicialVerts := by
  rintro ⟨g, h⟩ ⟨hg, hh⟩
  rw [mem_simplicialVerts_iff, isSimplicial_iff] at hg hh ⊢
  rintro ⟨g₁, h₁⟩ hadj₁ ⟨g₂, h₂⟩ hadj₂ hne
  rw [mem_neighborSet, strongProd_adj] at hadj₁ hadj₂
  refine strongProd_adj.mpr ⟨hne, ?_, ?_⟩
  · rcases hadj₁.2.1 with h1 | h1 <;> rcases hadj₂.2.1 with h2 | h2
    · exact Or.inl (h1.symm.trans h2)
    · exact Or.inr (h1 ▸ h2)
    · exact Or.inr (h2 ▸ h1.symm)
    · by_cases hg12 : g₁ = g₂
      · exact Or.inl hg12
      · exact Or.inr (hg h1 h2 hg12)
  · rcases hadj₁.2.2 with h1 | h1 <;> rcases hadj₂.2.2 with h2 | h2
    · exact Or.inl (h1.symm.trans h2)
    · exact Or.inr (h1 ▸ h2)
    · exact Or.inr (h2 ▸ h1.symm)
    · by_cases hh12 : h₁ = h₂
      · exact Or.inl hh12
      · exact Or.inr (hh h1 h2 hh12)

/-- Simplicial lower bound for dual general position in strong products:
`G.simplicialNumber * H.simplicialNumber ≤ (G ⊠ H).dualGeneralPositionNumber`. -/
theorem simplicialNumber_mul_le_dualGeneralPositionNumber_strongProd {V W : Type*}
    [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    G.simplicialNumber * H.simplicialNumber ≤ (G ⊠ H).dualGeneralPositionNumber := by
  have hdual : (G ⊠ H).IsDualGeneralPositionSet (G.simplicialVerts ×ˢ H.simplicialVerts) :=
    isDualGeneralPositionSet_of_subset_simplicialVerts
      (simplicialVerts_prod_subset_simplicialVerts_strongProd G H)
  simpa [simplicialNumber_def, Set.ncard_prod] using hdual.ncard_le_dualGeneralPositionNumber

/-- Simplicial-union upper bound for dual general position in strong products:
`(G ⊠ H).dualGeneralPositionNumber ≤
G.simplicialNumber * Nat.card W + H.simplicialNumber * Nat.card V -
G.simplicialNumber * H.simplicialNumber`. -/
theorem dualGeneralPositionNumber_strongProd_le_simplicial_union {V W : Type*}
    [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊠ H).dualGeneralPositionNumber ≤
      G.simplicialNumber * Nat.card W + H.simplicialNumber * Nat.card V -
        G.simplicialNumber * H.simplicialNumber := by
  classical
  obtain ⟨R, hR, hRcard⟩ := (G ⊠ H).exists_isDualGeneralPositionSet_ncard_eq
  rw [← hRcard]
  let A : Set (V × W) := G.simplicialVerts ×ˢ (Set.univ : Set W)
  let B : Set (V × W) := (Set.univ : Set V) ×ˢ H.simplicialVerts
  have hAcard : A.ncard = G.simplicialNumber * Nat.card W := by
    simp [A, Set.ncard_prod, simplicialNumber_def]
  have hBcard : B.ncard = Nat.card V * H.simplicialNumber := by
    simp [B, Set.ncard_prod, simplicialNumber_def]
  have hABinter : A ∩ B = G.simplicialVerts ×ˢ H.simplicialVerts := by
    ext ⟨x, y⟩; simp [A, B]
  have hABcard : (A ∩ B).ncard = G.simplicialNumber * H.simplicialNumber := by
    rw [hABinter, Set.ncard_prod, simplicialNumber_def, simplicialNumber_def]
  have hunion : (A ∪ B).ncard + (A ∩ B).ncard = A.ncard + B.ncard :=
    Set.ncard_union_add_ncard_inter A B A.toFinite B.toFinite
  have hunion_eq : (A ∪ B).ncard =
      G.simplicialNumber * Nat.card W + H.simplicialNumber * Nat.card V -
        G.simplicialNumber * H.simplicialNumber := by
    rw [hAcard, hBcard, hABcard] at hunion
    have hm : H.simplicialNumber * Nat.card V = Nat.card V * H.simplicialNumber := mul_comm _ _
    omega
  rw [← hunion_eq]
  refine Set.ncard_le_ncard (fun ⟨x, y⟩ hxyR ↦ ?_) (A ∪ B).toFinite
  by_contra hnot
  simp only [A, B, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, not_or] at hnot
  have hnsx : ¬ G.IsSimplicial x := by simpa [mem_simplicialVerts_iff] using hnot.1
  have hnsy : ¬ H.IsSimplicial y := by simpa [mem_simplicialVerts_iff] using hnot.2
  rw [isSimplicial_iff, isClique_iff] at hnsx hnsy
  simp only [Set.Pairwise, mem_neighborSet, not_forall] at hnsx hnsy
  obtain ⟨x₁, hx₁, x₂, hx₂, hx12, hnadjx⟩ := hnsx
  obtain ⟨y₁, hy₁, y₂, hy₂, hy12, hnadjy⟩ := hnsy
  have hed_x : G.edist x₁ x₂ = 2 :=
    edist_eq_two_iff.mpr ⟨hx12, hnadjx, ⟨x, hx₁.symm, hx₂.symm⟩⟩
  have hed_y : H.edist y₁ y₂ = 2 :=
    edist_eq_two_iff.mpr ⟨hy12, hnadjy, ⟨y, hy₁.symm, hy₂.symm⟩⟩
  have gp_contra : ∀ {a₁ a₂ : V × W},
      a₁ ∈ R → a₂ ∈ R → (G ⊠ H).Adj a₁ (x, y) → (G ⊠ H).Adj (x, y) a₂ →
      (G ⊠ H).edist a₁ a₂ = 2 → (x, y) ≠ a₁ → (x, y) ≠ a₂ → False := by
    intro a₁ a₂ ha₁ ha₂ h₁ h₂ hed hne₁ hne₂
    let p := Walk.cons h₁ (Walk.cons h₂ Walk.nil)
    rcases (isPositionable_iff_walk.mp (hR.1 ha₁ ha₂)) p (by simp [p, hed]) (x, y)
      (by simp [p]) hxyR with h | h
    · exact hne₁ h
    · exact hne₂ h
  have mem_of_notMem : ∀ {a₁ a₂ : V × W},
      a₁ ∉ R → (G ⊠ H).Adj a₁ (x, y) → (G ⊠ H).Adj (x, y) a₂ →
      (G ⊠ H).edist a₁ a₂ = 2 → (x, y) ≠ a₁ → (x, y) ≠ a₂ → a₂ ∈ R := by
    intro a₁ a₂ ha₁ h₁ h₂ hed hne₁ hne₂
    by_contra ha₂
    let p := Walk.cons h₁ (Walk.cons h₂ Walk.nil)
    rcases (isPositionable_iff_walk.mp (hR.2 ha₁ ha₂)) p (by simp [p, hed]) (x, y)
      (by simp [p]) hxyR with h | h
    · exact hne₁ h
    · exact hne₂ h
  have step_wlog : ∀ (a b : V), G.Adj x a → G.Adj x b → G.edist a b = 2 → (a, y) ∈ R →
      False := by
    intro a b hxa hxb hed_ab hayR
    have hax : G.Adj a x := hxa.symm
    have hbx : G.Adj b x := hxb.symm
    have hby_not : ∀ z : W, H.Adj y z → (b, z) ∉ R := fun z hyz hbzR ↦ by
      refine gp_contra hayR hbzR (strongProd_adj_left.mpr hax)
        (strongProd_adj.mpr ⟨fun h ↦ hxb.ne (congrArg Prod.fst h), Or.inr hxb, Or.inr hyz⟩)
        ?_ (fun h ↦ hxa.ne (congrArg Prod.fst h)) (fun h ↦ hxb.ne (congrArg Prod.fst h))
      rw [edist_strongProd, hed_ab, edist_eq_one_iff_adj.mpr hyz]; decide
    have hay_mem : ∀ z : W, H.Adj y z → (a, z) ∈ R := fun z hyz ↦ by
      refine mem_of_notMem (hby_not z hyz)
        (strongProd_adj.mpr ⟨fun h ↦ hbx.ne (congrArg Prod.fst h), Or.inr hbx, Or.inr hyz.symm⟩)
        (strongProd_adj.mpr ⟨fun h ↦ hxa.ne (congrArg Prod.fst h), Or.inr hxa, Or.inr hyz⟩)
        ?_ (fun h ↦ hxb.ne (congrArg Prod.fst h)) (fun h ↦ hxa.ne (congrArg Prod.fst h))
      rw [edist_strongProd, SimpleGraph.edist_comm, hed_ab, SimpleGraph.edist_self]; decide
    let q : (G ⊠ H).Walk (a, y₁) (a, y₂) :=
      Walk.cons (strongProd_adj_right.mpr hy₁.symm)
        (Walk.cons (strongProd_adj_right.mpr hy₂) Walk.nil)
    have hqed : (q.length : ℕ∞) = (G ⊠ H).edist (a, y₁) (a, y₂) := by
      rw [edist_strongProd, SimpleGraph.edist_self, hed_y]; simp [q]
    rcases (isPositionable_iff_walk.mp (hR.1 (hay_mem y₁ hy₁) (hay_mem y₂ hy₂))) q hqed (a, y)
        (by simp [q]) hayR with h | h
    · exact hy₁.ne (congrArg Prod.snd h)
    · exact hy₂.ne (congrArg Prod.snd h)
  by_cases hx₁R : (x₁, y) ∈ R
  · exact step_wlog x₁ x₂ hx₁ hx₂ hed_x hx₁R
  · have hx₂R : (x₂, y) ∈ R := by
      refine mem_of_notMem hx₁R (strongProd_adj_left.mpr hx₁.symm)
        (strongProd_adj_left.mpr hx₂) ?_ ?_ ?_
      · rw [edist_strongProd, hed_x, SimpleGraph.edist_self]; decide
      · exact fun h ↦ hx₁.ne (congrArg Prod.fst h)
      · exact fun h ↦ hx₂.ne (congrArg Prod.fst h)
    exact step_wlog x₂ x₁ hx₂ hx₁ (SimpleGraph.edist_comm.trans hed_x) hx₂R

/-- Right-layer upper bound for dual general position in strong products:
`(G ⊠ H).dualGeneralPositionNumber ≤ Nat.card V * H.dualGeneralPositionNumber`. -/
theorem dualGeneralPositionNumber_strongProd_le_card_mul_right {V W : Type*}
    [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) :
    (G ⊠ H).dualGeneralPositionNumber ≤ Nat.card V * H.dualGeneralPositionNumber := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype W := Fintype.ofFinite W
  obtain ⟨R, hR, hRcard⟩ := (G ⊠ H).exists_isDualGeneralPositionSet_ncard_eq
  have hlayer : ∀ g : V, (R ∩ {p : V × W | p.1 = g}).ncard ≤ H.dualGeneralPositionNumber := by
    intro g
    let L : Set (V × W) := {p : V × W | p.1 = g}
    let e := strongProdLayerRightIso G H g
    have hiso : ∀ u v : L, ((G ⊠ H).induce L).edist u v = (G ⊠ H).edist u.1 v.1 := by
      intro u v
      have hu1 : u.1.1 = g := u.2
      have hv1 : v.1.1 = g := v.2
      rw [← e.edist_eq u v, strongProdLayerRightIso_apply, strongProdLayerRightIso_apply,
        ← (hH u.1.2 v.1.2).coe_dist_eq_edist,
        ← ((hG.strongProd hH) u.1 v.1).coe_dist_eq_edist,
        dist_strongProd hG hH u.1 v.1, hu1, hv1, dist_self, Nat.zero_max]
    have hdual_ind : ((G ⊠ H).induce L).IsDualGeneralPositionSet (Subtype.val ⁻¹' R) :=
      IsDualGeneralPositionSet.induce_of_isIsometricSet hiso hR
    have hdual_H : H.IsDualGeneralPositionSet (e '' (Subtype.val ⁻¹' R)) :=
      e.isDualGeneralPositionSet_image_iff.mpr hdual_ind
    have hncard_eq : (R ∩ L).ncard = (e '' (Subtype.val ⁻¹' R)).ncard := by
      rw [Set.ncard_image_of_injective _ e.injective,
        ← Set.ncard_image_of_injective (Subtype.val ⁻¹' R) Subtype.val_injective,
        Subtype.image_preimage_coe, Set.inter_comm]
    rw [hncard_eq]
    exact hdual_H.ncard_le_dualGeneralPositionNumber
  let Rf : Finset (V × W) := R.toFinset
  have hsum : Rf.card = ∑ g ∈ (Finset.univ : Finset V), (Rf.filter fun p ↦ p.1 = g).card :=
    Finset.card_eq_sum_card_fiberwise (fun p _ ↦ Finset.mem_univ p.1)
  have hle_sum : Rf.card ≤ ∑ _g ∈ (Finset.univ : Finset V), H.dualGeneralPositionNumber := by
    rw [hsum]
    refine Finset.sum_le_sum fun g _ ↦ ?_
    have hcoe : ((Rf.filter fun p ↦ p.1 = g : Finset (V × W)) : Set (V × W)) =
        R ∩ {p : V × W | p.1 = g} := by
      ext p; simp [Rf]
    rw [← Set.ncard_coe_finset (Rf.filter fun p ↦ p.1 = g), hcoe]
    exact hlayer g
  rw [← hRcard]
  calc R.ncard = (Rf : Set (V × W)).ncard := by rw [Set.coe_toFinset R]
    _ = Rf.card := Set.ncard_coe_finset Rf
    _ ≤ Nat.card V * H.dualGeneralPositionNumber := by
      simpa [Nat.card_eq_fintype_card] using hle_sum

private def strongProdCommIso {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    G ⊠ H ≃g H ⊠ G where
  toEquiv := Equiv.prodComm V W
  map_rel_iff' := by
    rintro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩
    simp only [Equiv.prodComm_apply, strongProd_adj, ne_eq, Prod.ext_iff]
    tauto

/-- Left-layer upper bound for dual general position in strong products:
`(G ⊠ H).dualGeneralPositionNumber ≤ Nat.card W * G.dualGeneralPositionNumber`. -/
theorem dualGeneralPositionNumber_strongProd_le_card_mul_left {V W : Type*}
    [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) :
    (G ⊠ H).dualGeneralPositionNumber ≤ Nat.card W * G.dualGeneralPositionNumber := by
  obtain ⟨R, hR, hRcard⟩ := (G ⊠ H).exists_isDualGeneralPositionSet_ncard_eq
  let e := strongProdCommIso G H
  have hdual : (H ⊠ G).IsDualGeneralPositionSet (e '' R) :=
    e.isDualGeneralPositionSet_image_iff.mpr hR
  calc (G ⊠ H).dualGeneralPositionNumber = R.ncard := hRcard.symm
    _ = (e '' R).ncard := (Set.ncard_image_of_injective R e.injective).symm
    _ ≤ (H ⊠ G).dualGeneralPositionNumber := hdual.ncard_le_dualGeneralPositionNumber
    _ ≤ Nat.card W * G.dualGeneralPositionNumber :=
      dualGeneralPositionNumber_strongProd_le_card_mul_right hH hG

/-- Combined lower and upper bounds for `(G ⊠ H).dualGeneralPositionNumber`:
`s(G) * s(H) ≤ gp_d(G ⊠ H) ≤ min { s(G) * n(H) + s(H) * n(G) - s(G) * s(H), n(G) * gp_d(H),
n(H) * gp_d(G) }`. -/
theorem thm_strong_dual_bounds {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) :
    G.simplicialNumber * H.simplicialNumber ≤ (G ⊠ H).dualGeneralPositionNumber ∧
      (G ⊠ H).dualGeneralPositionNumber ≤
        min
          (G.simplicialNumber * Nat.card W + H.simplicialNumber * Nat.card V -
            G.simplicialNumber * H.simplicialNumber)
          (min (Nat.card V * H.dualGeneralPositionNumber)
            (Nat.card W * G.dualGeneralPositionNumber)) := by
  refine ⟨simplicialNumber_mul_le_dualGeneralPositionNumber_strongProd G H,
    le_min ?_ (le_min ?_ ?_)⟩
  · exact dualGeneralPositionNumber_strongProd_le_simplicial_union G H
  · exact dualGeneralPositionNumber_strongProd_le_card_mul_right hG hH
  · exact dualGeneralPositionNumber_strongProd_le_card_mul_left hG hH

end StrongDualBounds

section IncomparabilityWitnesses

/-- `pathGraph 3` has `simplicialNumber = 2` and `dualGeneralPositionNumber = 2`. -/
theorem dualGeneralPositionNumber_pathGraph_three :
    (pathGraph 3).simplicialNumber = 2 ∧ (pathGraph 3).dualGeneralPositionNumber = 2 := by
  have hconn : (pathGraph 3).Connected := connected_pathGraph.mpr (by decide)
  have hBG : PaperLib.SimpleGraph.IsBlockGraph (pathGraph 3) :=
    PaperLib.SimpleGraph.IsTree.isBlockGraph (isTree_pathGraph_add_one 2)
  have hsim : (pathGraph 3).simplicialVerts = ({0, 2} : Set (Fin 3)) := by
    ext v
    rw [mem_simplicialVerts_iff, isSimplicial_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases v
    · refine ⟨fun _ ↦ by decide, fun _ a ha b hb hab ↦ ?_⟩
      rw [mem_neighborSet, pathGraph_adj] at ha hb
      fin_cases a <;> fin_cases b <;> simp_all
    · refine ⟨fun hcl ↦ ?_, fun h ↦ False.elim (by revert h; decide)⟩
      have h02 := hcl (by rw [mem_neighborSet, pathGraph_adj]; right; rfl :
        (0 : Fin 3) ∈ (pathGraph 3).neighborSet 1)
        (by rw [mem_neighborSet, pathGraph_adj]; left; rfl :
          (2 : Fin 3) ∈ (pathGraph 3).neighborSet 1) (by decide)
      rw [pathGraph_adj] at h02
      revert h02; decide
    · refine ⟨fun _ ↦ by decide, fun _ a ha b hb hab ↦ ?_⟩
      rw [mem_neighborSet, pathGraph_adj] at ha hb
      fin_cases a <;> fin_cases b <;> simp_all
  have hs : (pathGraph 3).simplicialNumber = 2 := by
    rw [simplicialNumber_def, hsim, Set.ncard_pair (by decide)]
  have hvar := SimpleGraph.IsBlockGraph.variety_eq_simplicialNumber hconn hBG
  exact ⟨hs, hvar.2.2.1.trans (hvar.2.2.2.trans hs)⟩

/-- Concrete witness `(C_5^+, C_5^+)` showing `b₁ = 11 < 18 = b₂ = b₃`. -/
theorem strongDualBounds_cycleFivePlus_self_witness :
    let G := cyclePlusPendant 5
    G.Connected ∧
      G.simplicialNumber * Nat.card (Option (Fin 5)) +
          G.simplicialNumber * Nat.card (Option (Fin 5)) -
          G.simplicialNumber * G.simplicialNumber = 11 ∧
      Nat.card (Option (Fin 5)) * G.dualGeneralPositionNumber = 18 := by
  have hs : (cyclePlusPendant 5).simplicialNumber = 1 :=
    simplicialNumber_cyclePlusPendant (by omega)
  have hgpd : (cyclePlusPendant 5).dualGeneralPositionNumber = 3 :=
    dualGeneralPositionNumber_cyclePlusPendant_five
  refine ⟨connected_cyclePlusPendant (by omega), ?_, ?_⟩ <;> simp [hs, hgpd]

/-- Concrete witness `(P_3, C_7^+)` showing `b₂ = 3 < b₃ = 16 < b₁ = 17`. -/
theorem strongDualBounds_pathThree_cycleSevenPlus_witness :
    let G := pathGraph 3
    let H := cyclePlusPendant 7
    G.Connected ∧ H.Connected ∧
      Nat.card (Fin 3) * H.dualGeneralPositionNumber = 3 ∧
      Nat.card (Option (Fin 7)) * G.dualGeneralPositionNumber = 16 ∧
      G.simplicialNumber * Nat.card (Option (Fin 7)) +
          H.simplicialNumber * Nat.card (Fin 3) -
          G.simplicialNumber * H.simplicialNumber = 17 := by
  have hp := dualGeneralPositionNumber_pathGraph_three
  have hs7 : (cyclePlusPendant 7).simplicialNumber = 1 :=
    simplicialNumber_cyclePlusPendant (by omega)
  have hgpd7 := dualGeneralPositionNumber_cyclePlusPendant_seven.1
  refine ⟨connected_pathGraph.mpr (by decide), connected_cyclePlusPendant (by omega), ?_, ?_, ?_⟩
    <;> simp [hp.1, hp.2, hs7, hgpd7]

/-- Concrete witness `(C_7^+, P_3)` showing `b₃ = 3 < b₂ = 16 < b₁ = 17`. -/
theorem strongDualBounds_cycleSevenPlus_pathThree_witness :
    let G := cyclePlusPendant 7
    let H := pathGraph 3
    G.Connected ∧ H.Connected ∧
      Nat.card (Fin 3) * G.dualGeneralPositionNumber = 3 ∧
      Nat.card (Option (Fin 7)) * H.dualGeneralPositionNumber = 16 ∧
      G.simplicialNumber * Nat.card (Fin 3) +
          H.simplicialNumber * Nat.card (Option (Fin 7)) -
          G.simplicialNumber * H.simplicialNumber = 17 := by
  have hp := dualGeneralPositionNumber_pathGraph_three
  have hs7 : (cyclePlusPendant 7).simplicialNumber = 1 :=
    simplicialNumber_cyclePlusPendant (by omega)
  have hgpd7 := dualGeneralPositionNumber_cyclePlusPendant_seven.1
  refine ⟨connected_cyclePlusPendant (by omega), connected_pathGraph.mpr (by decide), ?_, ?_, ?_⟩
    <;> simp [hp.1, hp.2, hs7, hgpd7]

/-- Pairwise incomparability of all three upper bounds on `(G ⊠ H).dualGeneralPositionNumber`:
all six strict inequalities `bᵢ < bⱼ` (`i ≠ j`) are witnessed by finite connected graphs
`(C_5^+, C_5^+)`, `(P_3, C_7^+)`, and `(C_7^+, P_3)`. -/
theorem strongDualBounds_pairwise_incomparable :
    let b₁ : ∀ {V W : Type}, SimpleGraph V → SimpleGraph W → ℕ :=
      fun {V W} G H ↦ G.simplicialNumber * Nat.card W + H.simplicialNumber * Nat.card V -
        G.simplicialNumber * H.simplicialNumber
    let b₂ : ∀ {V W : Type}, SimpleGraph V → SimpleGraph W → ℕ :=
      fun {V _} _ H ↦ Nat.card V * H.dualGeneralPositionNumber
    let b₃ : ∀ {V W : Type}, SimpleGraph V → SimpleGraph W → ℕ :=
      fun {_ W} G _ ↦ Nat.card W * G.dualGeneralPositionNumber
    (∃ (V W : Type) (_ : Finite V) (_ : Finite W) (G : SimpleGraph V) (H : SimpleGraph W),
        G.Connected ∧ H.Connected ∧ b₁ G H < b₂ G H ∧ b₁ G H < b₃ G H) ∧
      (∃ (V W : Type) (_ : Finite V) (_ : Finite W) (G : SimpleGraph V) (H : SimpleGraph W),
        G.Connected ∧ H.Connected ∧ b₂ G H < b₁ G H ∧ b₂ G H < b₃ G H) ∧
      (∃ (V W : Type) (_ : Finite V) (_ : Finite W) (G : SimpleGraph V) (H : SimpleGraph W),
        G.Connected ∧ H.Connected ∧ b₃ G H < b₁ G H ∧ b₃ G H < b₂ G H) := by
  intro b₁ b₂ b₃
  obtain ⟨hc5, h5a, h5b⟩ := strongDualBounds_cycleFivePlus_self_witness
  obtain ⟨hcp3, hc7a, hp7_2, hp7_3, hp7_1⟩ := strongDualBounds_pathThree_cycleSevenPlus_witness
  obtain ⟨hc7b, hcp3', h7p_3, h7p_2, h7p_1⟩ := strongDualBounds_cycleSevenPlus_pathThree_witness
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨Option (Fin 5), Option (Fin 5), inferInstance, inferInstance,
      cyclePlusPendant 5, cyclePlusPendant 5, hc5, hc5,
      by dsimp [b₁, b₂]; omega, by dsimp [b₁, b₃]; omega⟩
  · exact ⟨Fin 3, Option (Fin 7), inferInstance, inferInstance,
      pathGraph 3, cyclePlusPendant 7, hcp3, hc7a,
      by dsimp [b₁, b₂]; omega, by dsimp [b₂, b₃]; omega⟩
  · exact ⟨Option (Fin 7), Fin 3, inferInstance, inferInstance,
      cyclePlusPendant 7, pathGraph 3, hc7b, hcp3',
      by dsimp [b₁, b₃]; omega, by dsimp [b₂, b₃]; omega⟩


end IncomparabilityWitnesses

/-! ### 3. Complete Factor Formula and Sharpness (Theorem 4.7) -/

section StrongDualComplete

private lemma edist_add_edist_eq_of_mem_support_shortest {V : Type*} {G : SimpleGraph V}
    {u v x : V} {p : G.Walk u v} (hlen : (p.length : ℕ∞) = G.edist u v) (hx : x ∈ p.support) :
    G.edist u x + G.edist x v = G.edist u v := by
  classical
  refine le_antisymm ?_ (SimpleGraph.edist_triangle (v := x))
  have h1 : G.edist u x ≤ ((p.takeUntil x hx).length : ℕ∞) := edist_le _
  have h2 : G.edist x v ≤ ((p.dropUntil x hx).length : ℕ∞) := edist_le _
  have hlen_split : ((p.takeUntil x hx).length : ℕ∞) + ((p.dropUntil x hx).length : ℕ∞) =
      G.edist u v := by
    rw [← Nat.cast_add, ← Walk.length_append, Walk.take_spec p hx, hlen]
  exact (add_le_add h1 h2).trans hlen_split.le

private lemma dist_add_dist_of_mem_support {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {u v x : V} {p : G.Walk u v}
    (hlen : (p.length : ℕ∞) = G.edist u v) (hx : x ∈ p.support) :
    G.dist u x + G.dist x v = G.dist u v := by
  have hsum := edist_add_edist_eq_of_mem_support_shortest hlen hx
  rw [← (hG u x).coe_dist_eq_edist, ← (hG x v).coe_dist_eq_edist,
    ← (hG u v).coe_dist_eq_edist] at hsum
  exact_mod_cast hsum

private lemma exists_walk_mem_support_of_dist_add_dist {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {a b c : V} (hsum : G.dist a b + G.dist b c = G.dist a c) :
    ∃ p : G.Walk a c, (p.length : ℕ∞) = G.edist a c ∧ b ∈ p.support := by
  obtain ⟨p₁, _, hp₁⟩ := hG.exists_path_of_dist a b
  obtain ⟨p₂, _, hp₂⟩ := hG.exists_path_of_dist b c
  refine ⟨p₁.append p₂, ?_, ?_⟩
  · rw [Walk.length_append, hp₁, hp₂, hsum, (hG a c).coe_dist_eq_edist]
  · rw [Walk.mem_support_append_iff]
    exact Or.inr (Walk.start_mem_support p₂)

private lemma dist_top_strongProd_of_ne {V W : Type*} {H : SimpleGraph W}
    (hH : H.Connected) (i j : V) {h₁ h₂ : W} (hne : h₁ ≠ h₂) :
    ((⊤ : SimpleGraph V) ⊠ H).dist (i, h₁) (j, h₂) = H.dist h₁ h₂ := by
  have htop : (⊤ : SimpleGraph V).dist i j ≤ 1 := by
    by_cases hij : i = j
    · subst hij; simp
    · rw [dist_eq_one_iff_adj.mpr hij]
  have hpos : 1 ≤ H.dist h₁ h₂ := hH.pos_dist_of_ne hne
  have _ : Nonempty V := ⟨i⟩
  rw [dist_strongProd connected_top hH]
  exact max_eq_right (htop.trans hpos)

private lemma mem_support_and_ne_of_mem_internalVertices_shortest {V : Type*} {G : SimpleGraph V}
    {u v x : V} {p : G.Walk u v} (hlen : (p.length : ℕ∞) = G.edist u v)
    (hx : x ∈ p.internalVertices) : x ∈ p.support ∧ x ≠ u ∧ x ≠ v := by
  have hp : p.IsPath := p.isPath_of_length_eq_edist hlen
  have hxs : x ∈ p.support := by
    rw [Walk.internalVertices_def] at hx
    exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)
  have hxu : x ≠ u := by
    intro h; subst h
    rw [Walk.internalVertices_def] at hx
    exact hp.start_notMem_tail_support (List.mem_of_mem_dropLast hx)
  have hxv : x ≠ v := by
    intro h; subst h
    have hxrev : x ∈ p.reverse.internalVertices := by
      rw [Walk.internalVertices_reverse, List.mem_reverse]; exact hx
    rw [Walk.internalVertices_def] at hxrev
    exact hp.reverse.start_notMem_tail_support (List.mem_of_mem_dropLast hxrev)
  exact ⟨hxs, hxu, hxv⟩

private lemma dist_add_dist_eq_of_mem_support_top_strongProd {V W : Type*} {H : SimpleGraph W}
    (hH : H.Connected) {i i' j : V} {h h' k : W}
    {p : ((⊤ : SimpleGraph V) ⊠ H).Walk (i, h) (i', h')}
    (hlen : (p.length : ℕ∞) = ((⊤ : SimpleGraph V) ⊠ H).edist (i, h) (i', h'))
    (hmem : (j, k) ∈ p.support) (hne1 : (j, k) ≠ (i, h)) (hne2 : (j, k) ≠ (i', h')) :
    h ≠ k ∧ k ≠ h' ∧ H.dist h k + H.dist k h' = H.dist h h' := by
  have hconn : ((⊤ : SimpleGraph V) ⊠ H).Connected :=
    let _ : Nonempty V := ⟨i⟩; connected_top.strongProd hH
  have hsum := dist_add_dist_of_mem_support hconn hlen hmem
  have hhh' : h ≠ h' := by
    intro heq; subst heq
    have h0 : ((⊤ : SimpleGraph V) ⊠ H).dist (i, h) (i', h) ≤ 1 := by
      have _ : Nonempty V := ⟨i⟩
      rw [dist_strongProd connected_top hH, dist_self, Nat.max_zero]
      by_cases hii' : i = i'
      · subst hii'; simp
      · rw [dist_eq_one_iff_adj.mpr hii']
    have h1 := hconn.pos_dist_of_ne hne1.symm
    have h2 := hconn.pos_dist_of_ne hne2
    omega
  have hhk : h ≠ k := by
    intro heq; subst heq
    have h1 := hconn.pos_dist_of_ne hne1.symm
    have h2 := dist_top_strongProd_of_ne hH j i' hhh'
    have h0 := dist_top_strongProd_of_ne hH i i' hhh'
    omega
  have hkh' : k ≠ h' := by
    intro heq; subst heq
    have h1 := dist_top_strongProd_of_ne hH i j hhh'
    have h2 := hconn.pos_dist_of_ne hne2
    have h0 := dist_top_strongProd_of_ne hH i i' hhh'
    omega
  rw [dist_top_strongProd_of_ne hH i j hhk, dist_top_strongProd_of_ne hH j i' hkh',
    dist_top_strongProd_of_ne hH i i' hhh'] at hsum
  exact ⟨hhk, hkh', hsum⟩

/-- Exact formula with a complete left factor: for every finite vertex type `V` and finite
connected graph `H`, `gp_d(K_n ⊠ H) = n * gp_d(H)`. -/
theorem thm_strong_dual_complete {V W : Type*} [Finite V] [Finite W]
    {H : SimpleGraph W} (hH : H.Connected) :
    ((⊤ : SimpleGraph V) ⊠ H).dualGeneralPositionNumber =
      Nat.card V * H.dualGeneralPositionNumber := by
  have _ : Fintype V := Fintype.ofFinite V
  rcases isEmpty_or_nonempty V with hV | hV
  · have _ : IsEmpty V := hV
    have hcard0 : Nat.card V = 0 := by simp [Nat.card_eq_fintype_card]
    rw [hcard0, zero_mul, dualGeneralPositionNumber_def]
    have hempty : {n | ∃ S : Finset (V × W), S.card = n ∧
        ((⊤ : SimpleGraph V) ⊠ H).IsDualGeneralPositionSet (S : Set (V × W))} = {0} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨S, hS, _⟩ ↦ ?_, fun h ↦ ?_⟩
      · have : S = ∅ := Finset.eq_empty_of_isEmpty S
        subst this; simpa using hS.symm
      · subst h
        exact ⟨∅, Finset.card_empty, by simp⟩
    rw [hempty, csSup_singleton]
  · refine le_antisymm (dualGeneralPositionNumber_strongProd_le_card_mul_right connected_top hH) ?_
    obtain ⟨X, hX, hXcard⟩ := H.exists_isDualGeneralPositionSet_ncard_eq
    let X' : Set (V × W) := (Set.univ : Set V) ×ˢ X
    have hX'card : X'.ncard = Nat.card V * H.dualGeneralPositionNumber := by
      rw [Set.ncard_prod, Set.ncard_univ, hXcard]
    have hgp : ((⊤ : SimpleGraph V) ⊠ H).IsGeneralPositionSet X' := by
      rintro ⟨i, h⟩ ⟨i', h'⟩ ⟨_, hhX⟩ ⟨_, hh'X⟩
      rw [isPositionable_iff_internalVertices]
      intro p hlen ⟨i'', h''⟩ hxint hxX'
      obtain ⟨hxsup, hne1, hne2⟩ :=
        mem_support_and_ne_of_mem_internalVertices_shortest hlen hxint
      obtain ⟨hhk, hkh', hsum⟩ :=
        dist_add_dist_eq_of_mem_support_top_strongProd hH hlen hxsup hne1 hne2
      obtain ⟨q, hqlen, hqmem⟩ := exists_walk_mem_support_of_dist_add_dist hH hsum
      rcases (isPositionable_iff_walk.mp (hX.1 hhX hh'X)) q hqlen h'' hqmem hxX'.2 with h1 | h2
      · exact hhk h1.symm
      · exact hkh' h2
    have hconv : PaperLib.SimpleGraph.IsConvexSet ((⊤ : SimpleGraph V) ⊠ H) X'ᶜ := by
      have hXconv : PaperLib.SimpleGraph.IsConvexSet H Xᶜ :=
        (isDualGeneralPositionSet_iff_isGeneralPositionSet_and_isConvexSet_compl.mp hX).2
      rw [PaperLib.SimpleGraph.isConvexSet_iff]
      rintro ⟨i, h⟩ ⟨i', h'⟩ hhX hh'X p hlen ⟨j, k⟩ hmem
      have hh : h ∉ X := by simpa [X'] using hhX
      have hh' : h' ∉ X := by simpa [X'] using hh'X
      by_contra hjk
      have hk : k ∈ X := by simpa [X'] using hjk
      have hne1 : (j, k) ≠ (i, h) := fun heq ↦ by cases heq; exact hh hk
      have hne2 : (j, k) ≠ (i', h') := fun heq ↦ by cases heq; exact hh' hk
      obtain ⟨_, _, hsum⟩ :=
        dist_add_dist_eq_of_mem_support_top_strongProd hH hlen hmem hne1 hne2
      obtain ⟨q, hqlen, hqmem⟩ := exists_walk_mem_support_of_dist_add_dist hH hsum
      exact hXconv hh hh' q hqlen k hqmem hk
    have hdual : ((⊤ : SimpleGraph V) ⊠ H).IsDualGeneralPositionSet X' :=
      isDualGeneralPositionSet_iff_isGeneralPositionSet_and_isConvexSet_compl.mpr ⟨hgp, hconv⟩
    simpa [hX'card] using hdual.ncard_le_dualGeneralPositionNumber

/-- Sharpness of the simplicial lower bound on `(G ⊠ H).dualGeneralPositionNumber` when `G` is
complete and `H.dualGeneralPositionNumber = H.simplicialNumber`. -/
theorem dualGeneralPositionNumber_top_strongProd_eq_simplicialNumber_mul {V W : Type*}
    [Finite V] [Finite W] {H : SimpleGraph W} (hH : H.Connected)
    (heq : H.dualGeneralPositionNumber = H.simplicialNumber) :
    ((⊤ : SimpleGraph V) ⊠ H).dualGeneralPositionNumber =
      (⊤ : SimpleGraph V).simplicialNumber * H.simplicialNumber := by
  have htop_sim : (⊤ : SimpleGraph V).simplicialNumber = Nat.card V := by
    rw [simplicialNumber_def, show (⊤ : SimpleGraph V).simplicialVerts = Set.univ from
      Set.eq_univ_iff_forall.mpr fun v ↦ isSimplicial_top v, Set.ncard_univ]
  rw [thm_strong_dual_complete hH, heq, htop_sim]

/-- Sharpness of the simplicial lower bound on `(G ⊠ H).dualGeneralPositionNumber` when `G` is
complete and `H` is a connected block graph. -/
theorem dualGeneralPositionNumber_top_strongProd_of_isBlockGraph {V W : Type*}
    [Finite V] [Finite W] {H : SimpleGraph W} (hH : H.Connected)
    (hBG : PaperLib.SimpleGraph.IsBlockGraph H) :
    ((⊤ : SimpleGraph V) ⊠ H).dualGeneralPositionNumber =
      (⊤ : SimpleGraph V).simplicialNumber * H.simplicialNumber := by
  have hvar := SimpleGraph.IsBlockGraph.variety_eq_simplicialNumber hH hBG
  exact dualGeneralPositionNumber_top_strongProd_eq_simplicialNumber_mul hH
    (hvar.2.2.1.trans hvar.2.2.2)

end StrongDualComplete

end Papers.arxiv_2408_15951
