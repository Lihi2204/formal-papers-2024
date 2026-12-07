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

public import PaperLib.Combinatorics.GeneralPosition.StrongResolving
public import PaperLib.Combinatorics.SimpleGraph.BlockGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.LexProduct

import Papers.arxiv_2408_15951.Defs
import Papers.arxiv_2408_15951.OuterGeneralPosition

/-!
# Dual General Position Numbers of Lexicographic Products (`arXiv:2408.15951v1`, Section 5.2)

This module formalizes the dual general position results for lexicographic graph products
(Theorem 5.9):

- **Proper convex subsets are cliques** (Anand–Changat–Klavžar–Peterin 2012): when `G` is
  connected on a nontrivial vertex type and `H ≠ ⊤`, every proper geodesically convex subset of
  `G.lexProd H` is a clique (`isClique_of_isConvexSet_ne_univ_lexProd`).
- **Vanishing dual general position number** (Theorem 5.9(i)): when `G` is connected and neither
  `G` nor `H` has a simplicial vertex, `(G.lexProd H).dualGeneralPositionNumber = 0`
  (`dualGeneralPositionNumber_lexProd_eq_zero`).
- **Complete right factor** (Theorem 5.9(ii)): when `G` is finite and connected and `W` is finite
  and nonempty,
  `(G.lexProd (⊤ : SimpleGraph W)).dualGeneralPositionNumber =
    G.dualGeneralPositionNumber * Nat.card W`
  (`dualGeneralPositionNumber_lexProd_top`).
-/

public section

namespace Papers.arxiv_2408_15951

open SimpleGraph

/-! ### 1. Proper Convex Subsets of Lexicographic Products -/

section ConvexSubsets

variable {V W : Type*}

private lemma lexProd_fiber_subset_of_adj_of_pair_not_adj {G : SimpleGraph V} {H : SimpleGraph W}
    {C : Set (V × W)} (hC : PaperLib.SimpleGraph.IsConvexSet (G.lexProd H) C) {u v : V}
    (huv : G.Adj u v)
    {a b : W} (hab : a ≠ b) (hnadj : ¬ H.Adj a b) (ha : (u, a) ∈ C) (hb : (u, b) ∈ C)
    (w : W) : (v, w) ∈ C := by
  have hu_niso : ¬ G.IsIsolated u := fun h ↦ h v huv
  have hed : (G.lexProd H).edist (u, a) (u, b) = 2 :=
    edist_lexProd_same_fst_of_not_adj hu_niso hab hnadj
  have h1 : (G.lexProd H).Adj (u, a) (v, w) := lexProd_adj.mpr (Or.inl huv)
  have h2 : (G.lexProd H).Adj (v, w) (u, b) := lexProd_adj.mpr (Or.inl huv.symm)
  let p : (G.lexProd H).Walk (u, a) (u, b) := Walk.cons h1 (Walk.cons h2 Walk.nil)
  have hlen : (p.length : ℕ∞) = (G.lexProd H).edist (u, a) (u, b) := by
    rw [hed]
    rfl
  exact hC ha hb p hlen (v, w) (by simp [p])

private lemma lexProd_eq_univ_of_fiber_subset {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H ≠ ⊤) {C : Set (V × W)}
    (hC : PaperLib.SimpleGraph.IsConvexSet (G.lexProd H) C)
    {u₀ : V} (hu₀ : ∀ w : W, (u₀, w) ∈ C) : C = Set.univ := by
  obtain ⟨a, b, hab, hnadj⟩ := ne_top_iff_exists_not_adj.mp hH
  have hstep : ∀ {u v : V}, G.Adj u v → (∀ w : W, (u, w) ∈ C) → ∀ w : W, (v, w) ∈ C :=
    fun huv hu w ↦ lexProd_fiber_subset_of_adj_of_pair_not_adj hC huv hab hnadj (hu a) (hu b) w
  have hwalk : ∀ {u v : V} (q : G.Walk u v),
      (∀ w : W, (u, w) ∈ C) → ∀ w : W, (v, w) ∈ C := by
    intro u v q
    induction q with
    | nil => exact id
    | @cons x y z hxy _ ih => exact fun hx ↦ ih (hstep hxy hx)
  refine Set.eq_univ_iff_forall.mpr fun ⟨v, w⟩ ↦ ?_
  obtain ⟨q⟩ := hG.preconnected u₀ v
  exact hwalk q hu₀ w

/-- When `G` is connected on a nontrivial vertex type and `H ≠ ⊤`, every proper geodesically
convex subset of `G.lexProd H` is a clique in `G.lexProd H`. -/
theorem isClique_of_isConvexSet_ne_univ_lexProd [Nontrivial V] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (hH : H ≠ ⊤) {C : Set (V × W)}
    (hC : PaperLib.SimpleGraph.IsConvexSet (G.lexProd H) C) (hne : C ≠ Set.univ) :
    (G.lexProd H).IsClique C := by
  rintro ⟨g₁, h₁⟩ hg₁C ⟨g₂, h₂⟩ hg₂C hxy
  by_contra hnadj
  apply hne
  by_cases hg : g₁ = g₂
  · subst hg
    have hh : h₁ ≠ h₂ := fun h ↦ hxy (congrArg (Prod.mk g₁) h)
    have hnadjH : ¬ H.Adj h₁ h₂ := fun h ↦ hnadj (lexProd_adj_same_fst.mpr h)
    obtain ⟨v, hgv⟩ := exists_adj_iff_not_isIsolated.mpr (hG.preconnected.not_isIsolated g₁)
    exact lexProd_eq_univ_of_fiber_subset hG hH hC
      (lexProd_fiber_subset_of_adj_of_pair_not_adj hC hgv hh hnadjH hg₁C hg₂C)
  · have hnadjG : ¬ G.Adj g₁ g₂ := fun h ↦ hnadj ((lexProd_adj_of_ne_fst hg).mpr h)
    obtain ⟨q, hqlen⟩ := (hG g₁ g₂).exists_walk_length_eq_edist
    rcases q with _ | @⟨_, u₁, _, hgu₁, q'⟩
    · exact (hg rfl).elim
    · rcases q' with _ | @⟨_, u₂, _, hu₁u₂, r⟩
      · exact (hnadjG hgu₁).elim
      · refine lexProd_eq_univ_of_fiber_subset hG hH hC (u₀ := u₁) fun w ↦ ?_
        let r' : (G.lexProd H).Walk (u₂, h₂) (g₂, h₂) :=
          (r.map (Embedding.lexProdBase G H h₂).toHom).copy
            (Embedding.lexProdBase_apply G H h₂ u₂) (Embedding.lexProdBase_apply G H h₂ g₂)
        let p : (G.lexProd H).Walk (g₁, h₁) (g₂, h₂) :=
          Walk.cons (lexProd_adj.mpr (Or.inl hgu₁) : (G.lexProd H).Adj (g₁, h₁) (u₁, w))
            (Walk.cons (lexProd_adj.mpr (Or.inl hu₁u₂) : (G.lexProd H).Adj (u₁, w) (u₂, h₂)) r')
        have hr' : r'.length = r.length := (Walk.length_copy _ _ _).trans (Walk.length_map _ r)
        have hplen : (p.length : ℕ∞) = (G.lexProd H).edist (g₁, h₁) (g₂, h₂) := by
          rw [edist_lexProd_of_ne_fst hg, ← hqlen]
          simp [p, hr']
        exact hC hg₁C hg₂C p hplen (u₁, w) (by simp [p])

end ConvexSubsets

/-! ### 2. Vanishing Dual General Position Number -/

section VanishingDualGP

variable {V W : Type*}

/-- If `G` is connected and neither `G` nor `H` has any simplicial vertex, then the only dual
general position set of `G.lexProd H` is `∅`. -/
theorem eq_empty_of_isDualGeneralPositionSet_lexProd {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hGsimp : G.simplicialVerts = ∅) (hHsimp : H.simplicialVerts = ∅)
    {R : Set (V × W)} (hR : (G.lexProd H).IsDualGeneralPositionSet R) : R = ∅ := by
  rcases isEmpty_or_nonempty W with hW | hW
  · exact Set.eq_empty_of_isEmpty R
  · have _ : Nontrivial V := by
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      obtain ⟨v₀⟩ := hG.nonempty
      have hsimp : v₀ ∈ G.simplicialVerts := by
        rw [mem_simplicialVerts_iff, isSimplicial_iff]
        intro x _ y _ hxy
        exact (hxy (Subsingleton.elim x y)).elim
      rw [hGsimp] at hsimp
      exact hsimp
    have hHne : H ≠ ⊤ := by
      intro htop
      subst htop
      obtain ⟨w₀⟩ := hW
      have hsimp : w₀ ∈ (⊤ : SimpleGraph W).simplicialVerts := isSimplicial_top w₀
      rw [hHsimp] at hsimp
      exact hsimp
    obtain ⟨a, b, hab, hnadjH⟩ := ne_top_iff_exists_not_adj.mp hHne
    by_contra hRne
    obtain ⟨⟨g₀, h₀⟩, hg₀R⟩ := Set.nonempty_iff_ne_empty.mpr hRne
    have hconv : PaperLib.SimpleGraph.IsConvexSet (G.lexProd H) Rᶜ :=
      (isDualGeneralPositionSet_iff_isGeneralPositionSet_and_isConvexSet_compl.mp hR).2
    have hne_univ : Rᶜ ≠ Set.univ := fun huniv ↦ by
      rw [Set.compl_univ_iff.mp huniv] at hg₀R
      exact hg₀R
    have hcl : (G.lexProd H).IsClique Rᶜ :=
      isClique_of_isConvexSet_ne_univ_lexProd hG hHne hconv hne_univ
    have hfib : ∀ g : V, ∃ h : W, (g, h) ∈ R := by
      intro g
      by_contra! hall
      have hne_ab : (g, a) ≠ (g, b) := fun h ↦ hab (congrArg Prod.snd h)
      exact hnadjH (lexProd_adj_same_fst.mp (hcl (hall a) (hall b) hne_ab))
    have hnsimp : ¬ G.IsSimplicial g₀ := fun h ↦ by
      have hm : g₀ ∈ G.simplicialVerts := h
      rw [hGsimp] at hm
      exact hm
    rw [isSimplicial_iff, isClique_iff, Set.Pairwise] at hnsimp
    push Not at hnsimp
    obtain ⟨g₁, hg₁, g₂, hg₂, hg₁₂, hnadj₁₂⟩ := hnsimp
    rw [mem_neighborSet] at hg₁ hg₂
    obtain ⟨h₁, hg₁R⟩ := hfib g₁
    obtain ⟨h₂, hg₂R⟩ := hfib g₂
    have hed₁₂ : (G.lexProd H).edist (g₁, h₁) (g₂, h₂) = 2 := by
      rw [edist_lexProd_of_ne_fst hg₁₂, edist_eq_two_iff]
      exact ⟨hg₁₂, hnadj₁₂, ⟨g₀, hg₁.symm, hg₂.symm⟩⟩
    let p : (G.lexProd H).Walk (g₁, h₁) (g₂, h₂) :=
      Walk.cons (lexProd_adj.mpr (Or.inl hg₁.symm) : (G.lexProd H).Adj (g₁, h₁) (g₀, h₀))
        (Walk.cons (lexProd_adj.mpr (Or.inl hg₂) : (G.lexProd H).Adj (g₀, h₀) (g₂, h₂)) Walk.nil)
    have hlen : (p.length : ℕ∞) = (G.lexProd H).edist (g₁, h₁) (g₂, h₂) := by
      rw [hed₁₂]
      rfl
    rcases (isPositionable_iff_walk.mp (hR.1 hg₁R hg₂R)) p hlen (g₀, h₀) (by simp [p]) hg₀R
        with heq₁ | heq₂
    · exact hg₁.ne (congrArg Prod.fst heq₁)
    · exact hg₂.ne (congrArg Prod.fst heq₂)

/-- If `G` is finite and connected, `H` is finite, and neither `G` nor `H` has any simplicial
vertex, then `(G.lexProd H).dualGeneralPositionNumber = 0`. -/
theorem dualGeneralPositionNumber_lexProd_eq_zero [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (hGsimp : G.simplicialVerts = ∅)
    (hHsimp : H.simplicialVerts = ∅) :
    (G.lexProd H).dualGeneralPositionNumber = 0 := by
  obtain ⟨R, hR, hcard⟩ := (G.lexProd H).exists_isDualGeneralPositionSet_ncard_eq
  rw [← hcard, eq_empty_of_isDualGeneralPositionSet_lexProd hG hGsimp hHsimp hR, Set.ncard_empty]

end VanishingDualGP

/-! ### 3. Dual General Position Number of `G.lexProd ⊤` -/

section LexProdTop

variable {V W : Type*}

private def lexProdLayerIso (G : SimpleGraph V) (H : SimpleGraph W) (h : W) :
    (G.lexProd H).induce {p : V × W | p.2 = h} ≃g G where
  toFun p := p.1.1
  invFun v := ⟨(v, h), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.2.symm)
  right_inv _ := rfl
  map_rel_iff' {p q} := by
    rcases p with ⟨⟨u, w₁⟩, hw₁⟩
    rcases q with ⟨⟨v, w₂⟩, hw₂⟩
    have h1 : w₁ = h := hw₁
    have h2 : w₂ = h := hw₂
    simp [lexProd_adj, h1, h2]

private lemma edist_induce_lexProd_layer (G : SimpleGraph V) (H : SimpleGraph W) (h : W)
    (u v : {p : V × W | p.2 = h}) :
    ((G.lexProd H).induce {p : V × W | p.2 = h}).edist u v = (G.lexProd H).edist u.1 v.1 := by
  by_cases huv : u = v
  · subst huv; simp
  · have hne : u.1.1 ≠ v.1.1 := by
      intro heq
      exact huv (Subtype.ext (Prod.ext heq (u.2.trans v.2.symm)))
    rw [← (lexProdLayerIso G H h).edist_eq, edist_lexProd_of_ne_fst hne]
    rfl

/-- General layer-wise upper bound for the dual general position number of any lexicographic
product: `(G.lexProd H).dualGeneralPositionNumber ≤ G.dualGeneralPositionNumber * Nat.card W`. -/
theorem dualGeneralPositionNumber_lexProd_le [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.lexProd H).dualGeneralPositionNumber ≤ G.dualGeneralPositionNumber * Nat.card W := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype W := Fintype.ofFinite W
  obtain ⟨R, hR, hcard⟩ := (G.lexProd H).exists_isDualGeneralPositionSet_ncard_eq
  let Rf : Finset (V × W) := R.toFinite.toFinset
  have hpart : Rf = Finset.univ.biUnion fun h : W ↦ Rf.filter fun p ↦ p.2 = h := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, exists_eq_right']
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset W)
      (fun h : W ↦ Rf.filter fun p ↦ p.2 = h) := by
    intro h₁ _ h₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    rw [Finset.mem_filter] at hp₁ hp₂
    exact hne (hp₁.2.symm.trans hp₂.2)
  have hlayer : ∀ h : W, (Rf.filter fun p ↦ p.2 = h).card ≤ G.dualGeneralPositionNumber := by
    intro h
    let S : Set (V × W) := {p | p.2 = h}
    have hdg : ((G.lexProd H).induce S).IsDualGeneralPositionSet (Subtype.val ⁻¹' R) :=
      IsDualGeneralPositionSet.induce_of_isIsometricSet (edist_induce_lexProd_layer G H h) hR
    let e := lexProdLayerIso G H h
    have hdgG : G.IsDualGeneralPositionSet (e '' (Subtype.val ⁻¹' R)) :=
      e.isDualGeneralPositionSet_image_iff.mpr hdg
    have hle := hdgG.ncard_le_dualGeneralPositionNumber
    have himg : Subtype.val '' (Subtype.val ⁻¹' R : Set S) = R ∩ S := by
      ext p
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists,
        exists_and_right, exists_eq_right, S, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hpS, hpR⟩ ↦ ⟨hpR, hpS⟩, fun ⟨hpR, hpS⟩ ↦ ⟨hpS, hpR⟩⟩
    rw [Set.ncard_image_of_injective _ e.injective,
      ← Set.ncard_image_of_injective _ Subtype.val_injective, himg] at hle
    have hcoe : ((Rf.filter fun p ↦ p.2 = h : Finset (V × W)) : Set (V × W)) = R ∩ S := by
      ext p
      simp only [Rf, S, Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
    rwa [← Set.ncard_coe_finset, hcoe]
  rw [← hcard, Set.ncard_eq_toFinset_card R R.toFinite]
  calc (R.toFinite.toFinset).card
      = ∑ h : W, (Rf.filter fun p ↦ p.2 = h).card := by
        simpa [Rf] using congrArg Finset.card hpart |>.trans (Finset.card_biUnion hdisj)
    _ ≤ ∑ _h : W, G.dualGeneralPositionNumber := Finset.sum_le_sum fun h _ ↦ hlayer h
    _ = Fintype.card W * G.dualGeneralPositionNumber := by simp
    _ = G.dualGeneralPositionNumber * Nat.card W := by
        rw [Nat.card_eq_fintype_card, mul_comm]

private noncomputable def projLexProd {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V × W} : (G.lexProd H).Walk x y → G.Walk x.1 y.1
  | .nil => .nil
  | .cons (v := z) h q => by
    classical
    by_cases hxz : x.1 = z.1
    · exact (projLexProd q).copy hxz.symm rfl
    · have hadj : G.Adj x.1 z.1 := (lexProd_adj.mp h).resolve_right fun ⟨heq, _⟩ ↦ hxz heq
      exact .cons hadj (projLexProd q)

private lemma length_projLexProd_le {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V × W} (p : (G.lexProd H).Walk x y) : (projLexProd p).length ≤ p.length := by
  induction p with
  | nil => simp [projLexProd]
  | @cons a b c h q ih =>
    classical
    dsimp [projLexProd]
    split_ifs with hab
    · simp only [Walk.length_copy]; omega
    · simp only [Walk.length_cons]; omega

private lemma support_projLexProd_eq_map_of_length_eq {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V × W} (p : (G.lexProd H).Walk x y) (hlen : (projLexProd p).length = p.length) :
    (projLexProd p).support = p.support.map Prod.fst := by
  induction p with
  | nil => simp [projLexProd]
  | @cons a b c h q ih =>
    classical
    dsimp [projLexProd] at hlen ⊢
    split_ifs at hlen ⊢
    · have hle := length_projLexProd_le q
      simp only [Walk.length_copy] at hlen
      omega
    · simp only [Walk.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [Walk.support_cons, List.map_cons, ih hlen]

private lemma eq_of_mem_of_nodup_map {α β : Type*} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | _ :: xs, hnd, a, b, ha, hb, hfab => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact (hnd.1 ⟨b, hb, hfab.symm⟩).elim
    · exact (hnd.1 ⟨a, ha, hfab⟩).elim
    · exact eq_of_mem_of_nodup_map hnd.2 ha hb hfab

/-- Lifting `X`-positionability from `G` to `X ×ˢ Set.univ` in `G.lexProd ⊤`. -/
theorem isPositionable_lexProd_top_prod_univ {G : SimpleGraph V} {X : Set V} {g₁ g₂ : V}
    (hpos : G.IsPositionable X g₁ g₂) (h₁ h₂ : W) :
    (G.lexProd (⊤ : SimpleGraph W)).IsPositionable (X ×ˢ Set.univ) (g₁, h₁) (g₂, h₂) := by
  by_cases hg : g₁ = g₂
  · subst hg
    by_cases hh : h₁ = h₂
    · subst hh; exact (G.lexProd (⊤ : SimpleGraph W)).isPositionable_self _ _
    · exact (lexProd_adj_same_fst.mpr ((top_adj h₁ h₂).mpr hh)).isPositionable _
  · rw [isPositionable_iff_walk]
    intro p hlen ⟨g₃, h₃⟩ hsupp hgX
    have hx3 : g₃ ∈ X := hgX.1
    let q := projLexProd p
    have hqlen_le : q.length ≤ p.length := length_projLexProd_le p
    have hed_eq : (G.lexProd (⊤ : SimpleGraph W)).edist (g₁, h₁) (g₂, h₂) = G.edist g₁ g₂ :=
      edist_lexProd_of_ne_fst hg
    have hq_ed : (q.length : ℕ∞) = G.edist g₁ g₂ := by
      have h1 : G.edist g₁ g₂ ≤ (q.length : ℕ∞) := edist_le q
      have h2 : (q.length : ℕ∞) ≤ (p.length : ℕ∞) := Nat.cast_le.mpr hqlen_le
      rw [hlen, hed_eq] at h2
      exact le_antisymm h2 h1
    have hlen_eq : q.length = p.length :=
      Nat.cast_injective (hq_ed.trans (hlen.trans hed_eq).symm)
    have hsupp_eq : q.support = p.support.map Prod.fst :=
      support_projLexProd_eq_map_of_length_eq p hlen_eq
    have hnodup : (p.support.map Prod.fst).Nodup :=
      hsupp_eq ▸ (q.isPath_of_length_eq_edist hq_ed).support_nodup
    have hg3_supp : g₃ ∈ q.support := hsupp_eq ▸ List.mem_map_of_mem hsupp
    rcases (isPositionable_iff_walk.mp hpos) q hq_ed g₃ hg3_supp hx3 with rfl | rfl
    · exact Or.inl (eq_of_mem_of_nodup_map hnodup hsupp p.start_mem_support rfl)
    · exact Or.inr (eq_of_mem_of_nodup_map hnodup hsupp p.end_mem_support rfl)

/-- Lifting dual general position sets from `G` to `G.lexProd ⊤`. -/
theorem isDualGeneralPositionSet_lexProd_top_prod_univ {G : SimpleGraph V} {X : Set V}
    (hX : G.IsDualGeneralPositionSet X) :
    (G.lexProd (⊤ : SimpleGraph W)).IsDualGeneralPositionSet (X ×ˢ Set.univ) :=
  ⟨fun _ _ hg₁ hg₂ ↦ isPositionable_lexProd_top_prod_univ (hX.1 hg₁.1 hg₂.1) _ _,
   fun _ _ hg₁ hg₂ ↦ isPositionable_lexProd_top_prod_univ
     (hX.2 (fun h ↦ hg₁ ⟨h, Set.mem_univ _⟩) (fun h ↦ hg₂ ⟨h, Set.mem_univ _⟩)) _ _⟩

/-- For any finite graph `G` and finite vertex type `W`,
`(G.lexProd (⊤ : SimpleGraph W)).dualGeneralPositionNumber =
  G.dualGeneralPositionNumber * Nat.card W`. -/
theorem dualGeneralPositionNumber_lexProd_top [Finite V] [Finite W] (G : SimpleGraph V) :
    (G.lexProd (⊤ : SimpleGraph W)).dualGeneralPositionNumber =
      G.dualGeneralPositionNumber * Nat.card W := by
  refine le_antisymm (dualGeneralPositionNumber_lexProd_le G (⊤ : SimpleGraph W)) ?_
  obtain ⟨X, hX, hcard⟩ := G.exists_isDualGeneralPositionSet_ncard_eq
  have hle :=
    (isDualGeneralPositionSet_lexProd_top_prod_univ (W := W) hX).ncard_le_dualGeneralPositionNumber
  rwa [Set.ncard_prod, Set.ncard_univ, hcard] at hle

end LexProdTop

end Papers.arxiv_2408_15951
