module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wushuang Zhai, Yan Yang, "Counterexamples
   to Two Conjectures on Mean Color Numbers of Graphs", arXiv:2405.01890,
   https://arxiv.org/abs/2405.01890, DOI: https://doi.org/10.1002/jgt.70050. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2405_01890.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chromatic Polynomials and Mean Color Bounds for Two-Vertex Clique Extensions (`arXiv:2405.01890`)

This module formalizes Theorem 2.4, equations (4)–(5), and the Remark 2.8
edge-deletion comparison formula from Wushuang Zhai and Yan Yang,
*Counterexamples to two conjectures on mean color numbers of graphs* (`arXiv:2405.01890`),
strictly inside `namespace Papers.arxiv_2405_01890`:

1. **Chromatic polynomials (equations (4)–(5))**:
   - `IsCliqueTwoExtension.chromaticPoly_deleteEdges`:
     $P(G_1 - uv, X) = (X - i - t)(X - j)P(G_0, X)$.
   - `IsCliqueTwoExtension.chromaticPoly_contractEdge`: $P(G_1 / uv, X) = (X - k)P(G_0, X)$.
   - `IsCliqueTwoExtension.chromaticPoly_eq`:
     $P(G_1, X) = ((X - i - t)(X - j) - (X - k))P(G_0, X)$.
   - `IsCliqueTwoExtension.chromaticPoly_isolate_eq`:
     $P((G_1 - v) \cup K_1, X) = X(X - i - t)P(G_0, X)$.
2. **Theorem 2.4**:
   - `IsCliqueTwoExtension.dongInvariant_isolate_eq` and
     `meanColorNumber_lt_isolate_of_isCliqueTwoExtension`.
3. **Remark 2.8 edge-deletion formulas**:
   - `IsCliqueTwoExtension.dongInvariant_deleteEdge_eq` and
     `meanColorNumber_lt_deleteEdge_of_isCliqueTwoExtension`.

## Main declarations

* `Papers.arxiv_2405_01890.IsCliqueTwoExtension.chromaticPoly_deleteEdges`,
  `Papers.arxiv_2405_01890.IsCliqueTwoExtension.chromaticPoly_contractEdge`,
  `Papers.arxiv_2405_01890.IsCliqueTwoExtension.chromaticPoly_eq`,
  `Papers.arxiv_2405_01890.IsCliqueTwoExtension.chromaticPoly_isolate_eq`,
  `Papers.arxiv_2405_01890.IsCliqueTwoExtension.dongInvariant_isolate_eq`,
  `Papers.arxiv_2405_01890.meanColorNumber_lt_isolate_of_isCliqueTwoExtension`,
  `Papers.arxiv_2405_01890.IsCliqueTwoExtension.dongInvariant_deleteEdge_eq`,
  `Papers.arxiv_2405_01890.meanColorNumber_lt_deleteEdge_of_isCliqueTwoExtension`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.01890`):

* Equations (4)–(5) and Theorem `\label{5}` (lines 173–193):
  `Papers.arxiv_2405_01890.IsCliqueTwoExtension.chromaticPoly_deleteEdges`,
  `Papers.arxiv_2405_01890.IsCliqueTwoExtension.chromaticPoly_contractEdge`,
  `Papers.arxiv_2405_01890.IsCliqueTwoExtension.chromaticPoly_eq`,
  `Papers.arxiv_2405_01890.IsCliqueTwoExtension.chromaticPoly_isolate_eq`,
  `Papers.arxiv_2405_01890.IsCliqueTwoExtension.dongInvariant_isolate_eq`,
  `Papers.arxiv_2405_01890.meanColorNumber_lt_isolate_of_isCliqueTwoExtension`.
* Remark 2.8 edge-deletion identities (lines 234–241):
  `Papers.arxiv_2405_01890.IsCliqueTwoExtension.dongInvariant_deleteEdge_eq`,
  `Papers.arxiv_2405_01890.meanColorNumber_lt_deleteEdge_of_isCliqueTwoExtension`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_01890

open SimpleGraph

section Theorem24

variable {V₁ : Type*} [Fintype V₁]

namespace IsCliqueTwoExtension

/-- Chromatic polynomial of `G₁ - uv` for a two-vertex clique extension `G₁`:
$P(G_1 - uv, X) = (X - (i + t)) (X - j) P(G_0, X)$, where $G_0 = G_1 - \{u, v\}$. -/
theorem chromaticPoly_deleteEdges {G₁ : SimpleGraph V₁} {u v : V₁} {K : Set V₁}
    {k s i j t : ℕ}
    (h : IsCliqueTwoExtension G₁ u v K k s i j t) :
    (G₁.deleteEdges {s(u, v)}).chromaticPoly =
      (Polynomial.X - ((i + t : ℕ) : Polynomial ℤ)) *
        (Polynomial.X - (j : Polynomial ℤ)) *
        (G₁.induce ({u, v}ᶜ : Set V₁)).chromaticPoly := by
  classical
  rw [isCliqueTwoExtension_iff] at h
  have huv := h.1
  have hKclique := h.2.2.2.2.2.2.2.2.1
  have huK := h.2.2.2.2.2.2.2.2.2.2.1
  have hucard := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hvK := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hvcard := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let Gdel := G₁.deleteEdges {s(u, v)}
  have hnb_v : Gdel.neighborSet v = G₁.neighborSet v \ {u} := by
    ext x
    simp only [Gdel, mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff, Set.mem_sdiff]
    constructor
    · rintro ⟨hvx, hne⟩
      refine ⟨hvx, fun hxu ↦ hne ?_⟩
      subst hxu
      exact Sym2.eq_swap
    · rintro ⟨hvx, hxu⟩
      refine ⟨hvx, fun hpair ↦ ?_⟩
      rcases Sym2.eq_iff.mp hpair with ⟨hvu, _⟩ | ⟨_, hxu'⟩
      · exact huv hvu.symm
      · exact hxu hxu'
  have hclique_v : Gdel.IsClique (Gdel.neighborSet v) := by
    rw [hnb_v]
    intro x hx y hy hxy
    refine deleteEdges_adj.mpr ⟨hKclique (hvK hx) (hvK hy) hxy, fun hpair ↦ ?_⟩
    rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hx.2 rfl
    · exact hy.2 rfl
  let Gdel_v := Gdel.induce ({v}ᶜ : Set V₁)
  let u' : ({v}ᶜ : Set V₁) := ⟨u, huv⟩
  have hnb_u' : Subtype.val '' Gdel_v.neighborSet u' = G₁.neighborSet u \ {v} := by
    ext x
    simp only [Set.mem_image, mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff,
      Subtype.exists, Set.mem_compl_iff]
    constructor
    · rintro ⟨a, ha, hadj, rfl⟩
      exact ⟨(deleteEdges_adj.mp hadj).1, ha⟩
    · rintro ⟨hux, hxv⟩
      refine ⟨x, hxv, deleteEdges_adj.mpr ⟨hux, fun hpair ↦ ?_⟩, rfl⟩
      rcases Sym2.eq_iff.mp hpair with ⟨_, hxv'⟩ | ⟨huv', _⟩
      · exact hxv hxv'
      · exact huv huv'
  have hclique_u' : Gdel_v.IsClique (Gdel_v.neighborSet u') := by
    intro ⟨a, ha⟩ ha_mem ⟨b, hb⟩ hb_mem hab
    have ha_in : a ∈ G₁.neighborSet u \ {v} := hnb_u' ▸ ⟨⟨a, ha⟩, ha_mem, rfl⟩
    have hb_in : b ∈ G₁.neighborSet u \ {v} := hnb_u' ▸ ⟨⟨b, hb⟩, hb_mem, rfl⟩
    have hab' : a ≠ b := fun hEq ↦ hab (Subtype.ext hEq)
    refine deleteEdges_adj.mpr ⟨hKclique (huK ha_in) (huK hb_in) hab', fun hpair ↦ ?_⟩
    rcases Sym2.eq_iff.mp hpair with ⟨_, hbv⟩ | ⟨hav, _⟩
    · exact hb hbv
    · exact ha hav
  have hcard_u' : (Gdel_v.neighborSet u').ncard = i + t := by
    rw [← Set.ncard_image_of_injective (Gdel_v.neighborSet u') Subtype.val_injective,
      hnb_u', hucard]
  have hiso : (Gdel_v.induce ({u'}ᶜ : Set ({v}ᶜ : Set V₁))) ≃g
      (G₁.induce ({u, v}ᶜ : Set V₁)) :=
    { toFun := fun ⟨⟨x, hxv⟩, hxu⟩ ↦ ⟨x, fun hmem ↦ by
        rcases hmem with rfl | rfl
        · exact hxu rfl
        · exact hxv rfl⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, fun hxv ↦ hx (Or.inr hxv)⟩,
        fun hxu ↦ hx (Or.inl (congrArg Subtype.val hxu))⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := by
        rintro ⟨⟨a, hav⟩, hau⟩ ⟨⟨b, hbv⟩, hbu⟩
        dsimp
        simp only [comap_adj, Function.Embedding.coe_subtype, Gdel_v, Gdel, deleteEdges_adj,
          Set.mem_singleton_iff]
        refine ⟨fun hab ↦ ⟨hab, fun hpair ↦ ?_⟩, fun ⟨hab, _⟩ ↦ hab⟩
        rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hau rfl
        · exact hbu rfl }
  rw [Gdel.chromaticPoly_eq_X_sub_ncard_mul_induce v hclique_v, hnb_v, hvcard]
  change (Polynomial.X - (j : Polynomial ℤ)) * Gdel_v.chromaticPoly = _
  rw [Gdel_v.chromaticPoly_eq_X_sub_ncard_mul_induce u' hclique_u', hcard_u',
    hiso.chromaticPoly_eq]
  ring

/-- Chromatic polynomial of `G₁ / uv` for a two-vertex clique extension `G₁`:
$P(G_1 / uv, X) = (X - k) P(G_0, X)$, where $G_0 = G_1 - \{u, v\}$. -/
theorem chromaticPoly_contractEdge {G₁ : SimpleGraph V₁} {u v : V₁} {K : Set V₁}
    {k s i j t : ℕ}
    (h : IsCliqueTwoExtension G₁ u v K k s i j t) :
    (G₁.contractEdge s(u, v)).chromaticPoly =
      (Polynomial.X - (k : Polynomial ℤ)) *
        (G₁.induce ({u, v}ᶜ : Set V₁)).chromaticPoly := by
  classical
  have hunion := h.union_eq
  rw [isCliqueTwoExtension_iff] at h
  have hdisj := h.2.2.2.2.2.2.2.1
  have hKclique := h.2.2.2.2.2.2.2.2.1
  have hKcard := h.2.2.2.2.2.2.2.2.2.1
  let e := s(u, v)
  let Gc := G₁.contractEdge e
  let z : Quotient (edgeSetoid e) := contractProj e u
  have hz_v : contractProj e v = z := contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
  have hmem_uv_of_proj_eq : ∀ {x : V₁}, contractProj e x = z → x ∈ ({u, v} : Set V₁) := by
    intro x hx
    rcases contractProj_eq_iff.mp hx with rfl | hpair
    · exact Or.inl rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hnot_mem_uv_of_proj_ne : ∀ {x : V₁}, contractProj e x ≠ z → x ∉ ({u, v} : Set V₁) := by
    rintro x hx (rfl | rfl)
    · exact hx rfl
    · exact hx hz_v
  have hproj_inj : Set.InjOn (contractProj e) ({u, v}ᶜ : Set V₁) := by
    rintro x hx y hy hxy
    rcases contractProj_eq_iff.mp hxy with rfl | hpair
    · rfl
    · exfalso
      rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        [exact hx (Or.inl rfl); exact hx (Or.inr rfl)]
  have hnb_z : Gc.neighborSet z = contractProj e '' K := by
    ext c
    constructor
    · intro hc
      obtain ⟨x, rfl⟩ := Quotient.exists_rep c
      have hne : contractProj e x ≠ z := (Gc.ne_of_adj hc).symm
      have hxnot : x ∉ ({u, v} : Set V₁) := hnot_mem_uv_of_proj_ne hne
      obtain ⟨_, a, b, hab, ha, hb⟩ := contractEdge_adj_iff.mp (Gc.adj_symm hc)
      have ha_eq : a = x := by
        rcases contractProj_eq_iff.mp ha with rfl | hpair
        · rfl
        · exfalso
          rcases Sym2.eq_iff.mp hpair with ⟨_, hax⟩ | ⟨_, hax⟩
          · exact hxnot (Or.inr hax)
          · exact hxnot (Or.inl hax)
      subst ha_eq
      have hb_uv : b = u ∨ b = v := by
        rcases contractProj_eq_iff.mp hb with rfl | hpair
        · exact Or.inl rfl
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
      have hx_union : a ∈ G₁.neighborSet u ∪ G₁.neighborSet v := by
        rcases hb_uv with rfl | rfl
        · exact Or.inl (G₁.adj_symm hab)
        · exact Or.inr (G₁.adj_symm hab)
      rw [hunion] at hx_union
      rcases hx_union with haK | ha_uv
      · exact ⟨a, haK, rfl⟩
      · exact False.elim (hxnot ha_uv)
    · rintro ⟨x, hxK, rfl⟩
      have hxnot : x ∉ ({u, v} : Set V₁) := Set.disjoint_left.mp hdisj hxK
      have hne : z ≠ contractProj e x := fun hEq ↦ hxnot (hmem_uv_of_proj_eq hEq.symm)
      have hx_in : x ∈ G₁.neighborSet u ∪ G₁.neighborSet v := hunion ▸ Or.inl hxK
      rcases hx_in with hux | hvx
      · exact contractEdge_adj_iff.mpr ⟨hne, u, x, hux, rfl, rfl⟩
      · exact contractEdge_adj_iff.mpr ⟨hne, v, x, hvx, hz_v, rfl⟩
  have hclique_z : Gc.IsClique (Gc.neighborSet z) := by
    rw [hnb_z]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have hab' : a ≠ b := fun hEq ↦ hab (congrArg (contractProj e) hEq)
    exact contractEdge_adj_iff.mpr ⟨hab, a, b, hKclique ha hb hab', rfl, rfl⟩
  have hcard_z : (Gc.neighborSet z).ncard = k := by
    rw [hnb_z, (hproj_inj.mono (fun x hx ↦ Set.disjoint_left.mp hdisj hx)).ncard_image, hKcard]
  have hiso : (Gc.induce ({z}ᶜ : Set (Quotient (edgeSetoid e)))) ≃g
      (G₁.induce ({u, v}ᶜ : Set V₁)) :=
    { toFun := fun ⟨c, hc⟩ ↦
        let x := Quotient.out c
        ⟨x, hnot_mem_uv_of_proj_ne (x := x) (by
          have hc' : c ≠ z := hc
          change Quotient.mk (edgeSetoid e) c.out ≠ z
          rwa [Quotient.out_eq c])⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨contractProj e x, fun hEq ↦ hx (hmem_uv_of_proj_eq hEq)⟩
      left_inv := fun ⟨c, hc⟩ ↦ by
        apply Subtype.ext
        exact Quotient.out_eq c
      right_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        apply hproj_inj _ hx (Quotient.out_eq (contractProj e x))
        exact hnot_mem_uv_of_proj_ne (x := Quotient.out (contractProj e x)) (by
          intro hEq
          have hEq' : contractProj e x = z := (Quotient.out_eq (contractProj e x)).symm.trans hEq
          exact hx (hmem_uv_of_proj_eq hEq'))
      map_rel_iff' := by
        rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
        change (G₁.induce ({u, v}ᶜ : Set V₁)).Adj _ _ ↔ Gc.Adj c₁ c₂
        have hx₁ : Quotient.out c₁ ∉ ({u, v} : Set V₁) :=
          hnot_mem_uv_of_proj_ne (x := Quotient.out c₁) (by
            change Quotient.mk (edgeSetoid e) c₁.out ≠ z
            rwa [Quotient.out_eq c₁])
        have hx₂ : Quotient.out c₂ ∉ ({u, v} : Set V₁) :=
          hnot_mem_uv_of_proj_ne (x := Quotient.out c₂) (by
            change Quotient.mk (edgeSetoid e) c₂.out ≠ z
            rwa [Quotient.out_eq c₂])
        constructor
        · intro hadj
          have hne : c₁ ≠ c₂ := fun hEq ↦ by
            subst hEq
            exact hadj.ne rfl
          exact contractEdge_adj_iff.mpr
            ⟨hne, Quotient.out c₁, Quotient.out c₂, hadj, Quotient.out_eq c₁, Quotient.out_eq c₂⟩
        · intro hadj
          obtain ⟨_, a, b, hab, ha, hb⟩ := contractEdge_adj_iff.mp hadj
          have ha_eq : a = Quotient.out c₁ := by
            rcases contractProj_eq_iff.mp (ha.trans (Quotient.out_eq c₁).symm) with rfl | hpair
            · rfl
            · exfalso
              rcases Sym2.eq_iff.mp hpair with ⟨_, hq⟩ | ⟨_, hq⟩
              · exact hx₁ (Or.inr hq)
              · exact hx₁ (Or.inl hq)
          have hb_eq : b = Quotient.out c₂ := by
            rcases contractProj_eq_iff.mp (hb.trans (Quotient.out_eq c₂).symm) with rfl | hpair
            · rfl
            · exfalso
              rcases Sym2.eq_iff.mp hpair with ⟨_, hq⟩ | ⟨_, hq⟩
              · exact hx₂ (Or.inr hq)
              · exact hx₂ (Or.inl hq)
          change G₁.Adj (Quotient.out c₁) (Quotient.out c₂)
          rwa [← ha_eq, ← hb_eq] }
  rw [Gc.chromaticPoly_eq_X_sub_ncard_mul_induce z hclique_z, hcard_z, hiso.chromaticPoly_eq]

/-- Chromatic polynomial of a two-vertex clique extension `G₁`:
$P(G_1, X) = ((X - (i + t)) (X - j) - (X - k)) P(G_0, X)$. -/
theorem chromaticPoly_eq {G₁ : SimpleGraph V₁} {u v : V₁} {K : Set V₁}
    {k s i j t : ℕ}
    (h : IsCliqueTwoExtension G₁ u v K k s i j t) :
    G₁.chromaticPoly =
      ((Polynomial.X - ((i + t : ℕ) : Polynomial ℤ)) *
          (Polynomial.X - (j : Polynomial ℤ)) -
        (Polynomial.X - (k : Polynomial ℤ))) *
        (G₁.induce ({u, v}ᶜ : Set V₁)).chromaticPoly := by
  classical
  have hadj := (isCliqueTwoExtension_iff.mp h).2.1
  rw [G₁.chromaticPoly_eq_deleteEdges_sub_contractEdge hadj,
    h.chromaticPoly_deleteEdges, h.chromaticPoly_contractEdge]
  ring

/-- Chromatic polynomial of `G₂ = (G₁ - v) ∪ K₁` for a two-vertex clique extension `G₁`:
$P(G_2, X) = X (X - (i + t)) P(G_0, X)$. -/
theorem chromaticPoly_isolate_eq {G₁ : SimpleGraph V₁} {u v : V₁} {K : Set V₁}
    {k s i j t : ℕ}
    (h : IsCliqueTwoExtension G₁ u v K k s i j t) :
    ((G₁.induce ({v}ᶜ : Set V₁)) ⊕g (⊥ : SimpleGraph Unit)).chromaticPoly =
      Polynomial.X * (Polynomial.X - ((i + t : ℕ) : Polynomial ℤ)) *
        (G₁.induce ({u, v}ᶜ : Set V₁)).chromaticPoly := by
  classical
  rw [isCliqueTwoExtension_iff] at h
  have huv := h.1
  have hKclique := h.2.2.2.2.2.2.2.2.1
  have huK := h.2.2.2.2.2.2.2.2.2.2.1
  have hucard := h.2.2.2.2.2.2.2.2.2.2.2.1
  let G₁v := G₁.induce ({v}ᶜ : Set V₁)
  let u' : ({v}ᶜ : Set V₁) := ⟨u, huv⟩
  have hnb_u' : Subtype.val '' G₁v.neighborSet u' = G₁.neighborSet u \ {v} := by
    ext x
    simp only [Set.mem_image, mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff,
      Subtype.exists, Set.mem_compl_iff]
    constructor
    · rintro ⟨a, ha, hadj, rfl⟩
      exact ⟨hadj, ha⟩
    · rintro ⟨hux, hxv⟩
      exact ⟨x, hxv, hux, rfl⟩
  have hclique_u' : G₁v.IsClique (G₁v.neighborSet u') := by
    intro ⟨a, ha⟩ ha_mem ⟨b, hb⟩ hb_mem hab
    have ha_in : a ∈ G₁.neighborSet u \ {v} := hnb_u' ▸ ⟨⟨a, ha⟩, ha_mem, rfl⟩
    have hb_in : b ∈ G₁.neighborSet u \ {v} := hnb_u' ▸ ⟨⟨b, hb⟩, hb_mem, rfl⟩
    exact hKclique (huK ha_in) (huK hb_in) (fun hEq ↦ hab (Subtype.ext hEq))
  have hcard_u' : (G₁v.neighborSet u').ncard = i + t := by
    rw [← Set.ncard_image_of_injective (G₁v.neighborSet u') Subtype.val_injective,
      hnb_u', hucard]
  have hiso : (G₁v.induce ({u'}ᶜ : Set ({v}ᶜ : Set V₁))) ≃g
      (G₁.induce ({u, v}ᶜ : Set V₁)) :=
    { toFun := fun ⟨⟨x, hxv⟩, hxu⟩ ↦ ⟨x, fun hmem ↦ by
        rcases hmem with rfl | rfl
        · exact hxu rfl
        · exact hxv rfl⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, fun hxv ↦ hx (Or.inr hxv)⟩,
        fun hxu ↦ hx (Or.inl (congrArg Subtype.val hxu))⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := by
        rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩
        rfl }
  rw [G₁v.chromaticPoly_sum_bot_of_unique,
    G₁v.chromaticPoly_eq_X_sub_ncard_mul_induce u' hclique_u', hcard_u', hiso.chromaticPoly_eq]
  ring

/-- Exact formula for Dong's comparison invariant $\tau(G_1, G_2, n)$ between a two-vertex clique
extension `G₁` and $G_2 = (G_1 - v) \cup K_1$. -/
theorem dongInvariant_isolate_eq {G₁ : SimpleGraph V₁} {u v : V₁} {K : Set V₁}
    {k s i j t : ℕ} [Fintype ({v}ᶜ : Set V₁)]
    (h : IsCliqueTwoExtension G₁ u v K k s i j t) :
    G₁.dongInvariant ((G₁.induce ({v}ᶜ : Set V₁)) ⊕g (⊥ : SimpleGraph Unit))
        (Fintype.card V₁ : ℤ) =
      (G₁.induce ({u, v}ᶜ : Set V₁)).chromaticPoly.eval (Fintype.card V₁ : ℤ) *
        (G₁.induce ({u, v}ᶜ : Set V₁)).chromaticPoly.eval ((Fintype.card V₁ : ℤ) - 1) *
        ((j : ℤ) ^ 3 + 2 * ((s : ℤ) - t - 1) * (j : ℤ) ^ 2 +
          ((t : ℤ) ^ 2 + 2 * t - 2 * t * s + (s : ℤ) ^ 2 - s) * j +
          (s : ℤ) ^ 2 - s + ((t : ℤ) - j) * i) := by
  classical
  have hik : i + j = k := h.add_eq
  have hcardV : Fintype.card V₁ = k + s := (isCliqueTwoExtension_iff.mp h).2.2.2.2.2.2.1
  have hn : (Fintype.card V₁ : ℤ) = (i : ℤ) + (j : ℤ) + (s : ℤ) := by omega
  rw [dongInvariant_def, h.chromaticPoly_eq, h.chromaticPoly_isolate_eq]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_natCast]
  rw [hn, ← hik]
  push_cast
  ring

/-- Exact formula for Dong's comparison invariant $\tau(G_1, G_1 - uv, n)$ in a two-vertex clique
extension `G₁`:
$\tau(G_1, G_1 - uv, n) = P(G_0, n) P(G_0, n - 1) (i (t - j) + s (s - 1))$. -/
theorem dongInvariant_deleteEdge_eq {G₁ : SimpleGraph V₁} {u v : V₁}
    {K : Set V₁} {k s i j t : ℕ}
    (h : IsCliqueTwoExtension G₁ u v K k s i j t) :
    G₁.dongInvariant (G₁.deleteEdges {s(u, v)}) (Fintype.card V₁ : ℤ) =
      (G₁.induce ({u, v}ᶜ : Set V₁)).chromaticPoly.eval (Fintype.card V₁ : ℤ) *
        (G₁.induce ({u, v}ᶜ : Set V₁)).chromaticPoly.eval ((Fintype.card V₁ : ℤ) - 1) *
        ((i : ℤ) * ((t : ℤ) - j) + (s : ℤ) * ((s : ℤ) - 1)) := by
  classical
  have hik : i + j = k := h.add_eq
  have hcardV : Fintype.card V₁ = k + s := (isCliqueTwoExtension_iff.mp h).2.2.2.2.2.2.1
  have hn : (Fintype.card V₁ : ℤ) = (i : ℤ) + (j : ℤ) + (s : ℤ) := by omega
  rw [dongInvariant_def, h.chromaticPoly_eq, h.chromaticPoly_deleteEdges]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_natCast]
  rw [hn, ← hik]
  push_cast
  ring

end IsCliqueTwoExtension

/-- For a two-vertex clique extension `G₁` with parameters `(u, v, K, k, s, i, j, t)`, if $t < j$
and $i > \frac{j^3 + 2(s - t - 1)j^2 + (t^2 + 2t - 2ts + s^2 - s)j + s^2 - s}{j - t}$, then
$\mu(G_1) < \mu((G_1 - v) \cup K_1)$. -/
theorem meanColorNumber_lt_isolate_of_isCliqueTwoExtension
    {G₁ : SimpleGraph V₁} {u v : V₁} {K : Set V₁} {k s i j t : ℕ}
    [Fintype ({v}ᶜ : Set V₁)] (h : IsCliqueTwoExtension G₁ u v K k s i j t) (htj : t < j)
    (hi : (((j : ℤ) ^ 3 + 2 * ((s : ℤ) - t - 1) * (j : ℤ) ^ 2 +
        ((t : ℤ) ^ 2 + 2 * t - 2 * t * s + (s : ℤ) ^ 2 - s) * j +
        (s : ℤ) ^ 2 - s : ℤ) : ℝ) / ((j : ℝ) - t) < i) :
    G₁.meanColorNumber <
      ((G₁.induce ({v}ᶜ : Set V₁)) ⊕g (⊥ : SimpleGraph Unit)).meanColorNumber := by
  classical
  have : Fintype ({u, v}ᶜ : Set V₁) := Fintype.ofFinite _
  have h' := isCliqueTwoExtension_iff.mp h
  have hk := h'.2.2.1
  have hs := h'.2.2.2.1
  have hcardV : Fintype.card V₁ = k + s := h'.2.2.2.2.2.2.1
  have hpos_V₁ : 1 ≤ Fintype.card V₁ := by omega
  have hcard_compl : Fintype.card ({v}ᶜ : Set V₁) = Fintype.card V₁ - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_compl,
      Set.ncard_singleton, Nat.card_eq_fintype_card]
  have hcard_eq : Fintype.card V₁ = Fintype.card (↥({v}ᶜ : Set V₁) ⊕ Unit) := by
    rw [Fintype.card_sum, Fintype.card_unique (α := Unit), hcard_compl]
    omega
  rw [meanColorNumber_lt_iff_dongInvariant_lt _ _ hpos_V₁ hcard_eq, h.dongInvariant_isolate_eq]
  let G₀ := G₁.induce ({u, v}ᶜ : Set V₁)
  have hcard_G₀ : Fintype.card ({u, v}ᶜ : Set V₁) = Fintype.card V₁ - 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_compl,
      Set.ncard_pair h'.1, Nat.card_eq_fintype_card]
  have hpos₁ : 0 < G₀.chromaticPoly.eval (Fintype.card V₁ : ℤ) :=
    G₀.chromaticPoly_eval_pos_of_card_le (by omega)
  have hsub_cast : (Fintype.card V₁ : ℤ) - 1 = ((Fintype.card V₁ - 1 : ℕ) : ℤ) := by omega
  have hpos₂ : 0 < G₀.chromaticPoly.eval ((Fintype.card V₁ : ℤ) - 1) := by
    rw [hsub_cast]
    exact G₀.chromaticPoly_eval_pos_of_card_le (by omega)
  have hjt_pos : (0 : ℝ) < (j : ℝ) - t := by
    have : (t : ℝ) < j := by exact_mod_cast htj
    linarith
  have hpoly_neg_real : (((j : ℤ) ^ 3 + 2 * ((s : ℤ) - t - 1) * (j : ℤ) ^ 2 +
      ((t : ℤ) ^ 2 + 2 * t - 2 * t * s + (s : ℤ) ^ 2 - s) * j +
      (s : ℤ) ^ 2 - s + ((t : ℤ) - j) * i : ℤ) : ℝ) < 0 := by
    have hmul := (div_lt_iff₀ hjt_pos).mp hi
    push_cast at hmul ⊢
    linarith
  have hpoly_neg : (j : ℤ) ^ 3 + 2 * ((s : ℤ) - t - 1) * (j : ℤ) ^ 2 +
      ((t : ℤ) ^ 2 + 2 * t - 2 * t * s + (s : ℤ) ^ 2 - s) * j +
      (s : ℤ) ^ 2 - s + ((t : ℤ) - j) * i < 0 := by
    exact_mod_cast hpoly_neg_real
  exact mul_neg_of_pos_of_neg (mul_pos hpos₁ hpos₂) hpoly_neg

/-- For a two-vertex clique extension `G₁` with $t < j$ and $i > \frac{s(s - 1)}{j - t}$, deleting
the edge `s(u, v)` strictly increases the mean color number: $\mu(G_1) < \mu(G_1 - uv)$. -/
theorem meanColorNumber_lt_deleteEdge_of_isCliqueTwoExtension {G₁ : SimpleGraph V₁} {u v : V₁}
    {K : Set V₁} {k s i j t : ℕ} (h : IsCliqueTwoExtension G₁ u v K k s i j t) (htj : t < j)
    (hi : ((s : ℝ) * ((s : ℝ) - 1)) / ((j : ℝ) - t) < i) :
    G₁.meanColorNumber < (G₁.deleteEdges {s(u, v)}).meanColorNumber := by
  classical
  have : Fintype ({u, v}ᶜ : Set V₁) := Fintype.ofFinite _
  have h' := isCliqueTwoExtension_iff.mp h
  have hk := h'.2.2.1
  have hs := h'.2.2.2.1
  have hcardV : Fintype.card V₁ = k + s := h'.2.2.2.2.2.2.1
  have hpos_V₁ : 1 ≤ Fintype.card V₁ := by omega
  rw [meanColorNumber_lt_iff_dongInvariant_lt _ _ hpos_V₁ rfl,
    h.dongInvariant_deleteEdge_eq]
  let G₀ := G₁.induce ({u, v}ᶜ : Set V₁)
  have hcard_G₀ : Fintype.card ({u, v}ᶜ : Set V₁) = Fintype.card V₁ - 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_compl,
      Set.ncard_pair h'.1, Nat.card_eq_fintype_card]
  have hpos₁ : 0 < G₀.chromaticPoly.eval (Fintype.card V₁ : ℤ) :=
    G₀.chromaticPoly_eval_pos_of_card_le (by omega)
  have hsub_cast : (Fintype.card V₁ : ℤ) - 1 = ((Fintype.card V₁ - 1 : ℕ) : ℤ) := by omega
  have hpos₂ : 0 < G₀.chromaticPoly.eval ((Fintype.card V₁ : ℤ) - 1) := by
    rw [hsub_cast]
    exact G₀.chromaticPoly_eval_pos_of_card_le (by omega)
  have hjt_pos : (0 : ℝ) < (j : ℝ) - t := by
    have : (t : ℝ) < j := by exact_mod_cast htj
    linarith
  have hpoly_neg_real : (((i : ℤ) * ((t : ℤ) - j) + (s : ℤ) * ((s : ℤ) - 1) : ℤ) : ℝ) < 0 := by
    have hmul := (div_lt_iff₀ hjt_pos).mp hi
    push_cast at hmul ⊢
    linarith
  have hpoly_neg : (i : ℤ) * ((t : ℤ) - j) + (s : ℤ) * ((s : ℤ) - 1) < 0 := by
    exact_mod_cast hpoly_neg_real
  exact mul_neg_of_pos_of_neg (mul_pos hpos₁ hpos₂) hpoly_neg

end Theorem24

end Papers.arxiv_2405_01890
