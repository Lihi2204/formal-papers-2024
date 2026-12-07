module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marietta Galea, John Baptist Gauci, "The
   minimum orientable genus of the repeated Cartesian product of graphs", arXiv:2405.05368,
   https://arxiv.org/abs/2405.05368v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05368.LinkSplice
public import Papers.arxiv_2405_05368.RingelWhite

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Genus of the Cartesian Product of the $2r$-Cube with Cycles

Formalizes Section 3 of Marietta Galea and John Baptist Gauci, *"The minimum orientable genus of
the repeated Cartesian product of graphs"* (`arXiv:2405.05368v2`, `GaleaGauci-final-arxiv.tex`):

1. **Inductive `2r`-partitioned quadrilateral embedding of $Q_i^{(2r)}$** (`repCubeEvenRot`,
   `repCubeEvenPart`): constructs a quadrilateral rotation system on `repCube i (2 * r)` for all
   `1 ≤ i` and `1 ≤ r` equipped with `2 * r` pairwise disjoint vertex-exact face sets, each of
   cardinality `2 ^ (2 * i - 2) * r ^ i`.
2. **Even-cycle handle-link step** (`exists_quadRotation_boxProd_cycleGraph`): extends any
   quadrilateral embedding of a finite bipartite graph carrying two disjoint vertex-exact face sets
   to `G □ cycleGraph (2 * s)` (`2 ≤ s`) while producing two new disjoint vertex-exact face sets.
3. **Genus of $Q_i^{(2r)} \square C_{2s}$ and $Q_i^{(2r)} \square G_j$**: establishes the exact
   quadrilateral embeddings, face counts, and minimum orientable genera under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_05368.repCubeEvenRot`, `repCubeEvenPart`: inductive quadrilateral rotation
  system on `repCube i (2 * r)` (`1 ≤ i`, `1 ≤ r`) and its `2 * r` disjoint vertex-exact face sets.
* `Papers.arxiv_2405_05368.isQuadRotation_repCubeEvenRot`,
  `Papers.arxiv_2405_05368.vertexExactFaces_repCubeEvenPart`,
  `Papers.arxiv_2405_05368.disjoint_repCubeEvenPart`,
  `Papers.arxiv_2405_05368.card_repCubeEvenPart`,
  `Papers.arxiv_2405_05368.hasQuadEmbedding_repCube_two_mul`: correctness, disjointness, and
  face-cardinality theorems for `repCubeEvenPart`.
* `Papers.arxiv_2405_05368.exists_quadRotation_boxProd_cycleGraph`: general even-cycle
  handle-link splice step preserving quadrilateral embeddings and two disjoint vertex-exact covers.
* `Papers.arxiv_2405_05368.hasQuadEmbedding_repCube_boxProd_cycleGraph`,
  `Papers.arxiv_2405_05368.graphGenus_repCube_boxProd_cycleGraph`: genus and quadrilateral
  embedding of `repCube i (2 * r) □ cycleGraph (2 * s)` (`1 ≤ i`, `1 ≤ r`, `2 ≤ s`).
* `Papers.arxiv_2405_05368.exists_quadRotation_repCube_boxProd_repCycle`,
  `Papers.arxiv_2405_05368.hasQuadEmbedding_repCube_boxProd_repCycle`,
  `Papers.arxiv_2405_05368.graphGenus_repCube_boxProd_repCycle`: inductive quadrilateral
  embedding and genus of `repCube i (2 * r) □ repCycle j m` (`1 ≤ i`, `1 ≤ r`, `1 ≤ j`,
  `∀ α, 2 ≤ m α`).
* `Papers.arxiv_2405_05368.graphGenus_repCycle_boxProd_completeBipartiteGraph`: genus of
  `repCycle j m □ completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))`.

## Source correspondence (`arXiv:2405.05368v2`, `GaleaGauci-final-arxiv.tex`)

* Section 3 (L255–273), Lemma `\label{thm:genus2jCubeC2s}`:
  `repCubeEvenRot`, `repCubeEvenPart`, `hasQuadEmbedding_repCube_boxProd_cycleGraph`,
  `graphGenus_repCube_boxProd_cycleGraph`.
* Section 3 (L276–309), Theorem `\label{thm:mainResult}`:
  `exists_quadRotation_repCube_boxProd_repCycle`, `hasQuadEmbedding_repCube_boxProd_repCycle`,
  `graphGenus_repCube_boxProd_repCycle`.
* Section 3 (L313–315), Corollary:
  `graphGenus_repCycle_boxProd_completeBipartiteGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_05368

open SimpleGraph Equiv Equiv.Perm

/-! ### 1. Graph Isomorphism Helpers -/

section IsoHelpers

private def boxProdIsoLeft {V₁ V₂ W : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (H : SimpleGraph W) (e : G₁ ≃g G₂) : (G₁ □ H) ≃g (G₂ □ H) where
  toFun p := (e p.1, p.2)
  invFun p := (e.symm p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, boxProd_adj, e.map_adj_iff, EmbeddingLike.apply_eq_iff_eq]

private def boxProdIsoRight {V W₁ W₂ : Type*} (G : SimpleGraph V) {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) : (G □ H₁) ≃g (G □ H₂) where
  toFun p := (p.1, e p.2)
  invFun p := (p.1, e.symm p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, boxProd_adj, e.map_adj_iff, EmbeddingLike.apply_eq_iff_eq]

private def repCycleOneIso (m : Fin 1 → ℕ) : repCycle 1 m ≃g cycleGraph (2 * m 0) where
  toFun x := x 0
  invFun v α := ⟨v.val, by rw [Fin.eq_zero α]; exact v.isLt⟩
  left_inv x := funext fun α ↦ Fin.ext (by rw [Fin.eq_zero α])
  right_inv _ := Fin.ext rfl
  map_rel_iff' {x y} := by
    rw [repCycle_adj]
    constructor
    · intro h
      refine ⟨0, h, fun β hβ ↦ False.elim (hβ (Fin.eq_zero β))⟩
    · rintro ⟨α, hα, _⟩
      rwa [Fin.eq_zero α] at hα

private noncomputable def transportQuadPart {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (ρ₁ : Perm G₁.Dart)
    (part₁ : ι → Finset (RotationFace G₁ ρ₁)) (hquad : IsQuadRotation G₁ ρ₁)
    (hexact : ∀ idx, VertexExactFaces G₁ ρ₁ (part₁ idx))
    (hdisj : ∀ idx₁ idx₂, idx₁ ≠ idx₂ → Disjoint (part₁ idx₁) (part₁ idx₂)) :
    Σ ρ₂ : Perm G₂.Dart,
      { part₂ : ι → Finset (RotationFace G₂ ρ₂) //
        IsQuadRotation G₂ ρ₂ ∧
          (∀ idx, VertexExactFaces G₂ ρ₂ (part₂ idx)) ∧
          (∀ idx₁ idx₂, idx₁ ≠ idx₂ → Disjoint (part₂ idx₁) (part₂ idx₂)) } :=
  let ρ₂ := (isoDartEquiv e).permCongr ρ₁
  let part₂ : ι → Finset (RotationFace G₂ ρ₂) := fun idx ↦ (part₁ idx).image (isoFaceEquiv e ρ₁)
  ⟨ρ₂, ⟨part₂,
    isQuadRotation_iso e hquad,
    fun idx ↦ VertexExactFaces.iso e (hexact idx),
    fun idx₁ idx₂ hne ↦ by
      rw [Finset.disjoint_left]
      intro f hf₁ hf₂
      obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp hf₁
      obtain ⟨g₂, hg₂, hg⟩ := Finset.mem_image.mp hf₂
      have heq := (isoFaceEquiv e ρ₁).injective hg
      subst heq
      exact Finset.disjoint_left.mp (hdisj idx₁ idx₂ hne) hg₁ hg₂⟩⟩

private lemma exists_quadRotation_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂)
    {ρ₁ : Perm G₁.Dart} {S₀ S₁ : Finset (RotationFace G₁ ρ₁)}
    (hquad : IsQuadRotation G₁ ρ₁) (hS₀ : VertexExactFaces G₁ ρ₁ S₀)
    (hS₁ : VertexExactFaces G₁ ρ₁ S₁) (hdisj : Disjoint S₀ S₁) :
    ∃ (ρ₂ : Perm G₂.Dart) (T₀ T₁ : Finset (RotationFace G₂ ρ₂)),
      IsQuadRotation G₂ ρ₂ ∧ VertexExactFaces G₂ ρ₂ T₀ ∧
        VertexExactFaces G₂ ρ₂ T₁ ∧ Disjoint T₀ T₁ := by
  let ρ₂ := (isoDartEquiv e).permCongr ρ₁
  refine ⟨ρ₂, S₀.image (isoFaceEquiv e ρ₁), S₁.image (isoFaceEquiv e ρ₁),
    isQuadRotation_iso e hquad, VertexExactFaces.iso e hS₀, VertexExactFaces.iso e hS₁, ?_⟩
  rw [Finset.disjoint_left]
  intro f hf₀ hf₁
  obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hf₀
  obtain ⟨g₁, hg₁, hg⟩ := Finset.mem_image.mp hf₁
  have heq := (isoFaceEquiv e ρ₁).injective hg
  subst heq
  exact Finset.disjoint_left.mp hdisj hg₀ hg₁

end IsoHelpers

/-! ### 2. Inductive `2r`-Partitioned Quadrilateral Embedding of `repCube i (2 * r)` -/

section RepCubePartition

private noncomputable def kDartColor {r : ℕ} [NeZero r]
    (e : (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Dart) : Fin (2 * r) :=
  match e.fst, e.snd with
  | Sum.inl a, Sum.inr b => b - a
  | Sum.inr b, Sum.inl a => b - a
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inr _, Sum.inr _ => 0

private lemma kDartColor_symm {r : ℕ} [NeZero r]
    (e : (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Dart) :
    kDartColor e.symm = kDartColor e := by
  rcases e with ⟨⟨a | b, c | d⟩, hadj⟩ <;> simp at hadj <;> rfl

private lemma kDartColor_inj_of_fst {r : ℕ} [NeZero r]
    {e₁ e₂ : (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Dart}
    (hfst : e₁.fst = e₂.fst) (hcol : kDartColor e₁ = kDartColor e₂) : e₁ = e₂ := by
  rcases e₁ with ⟨⟨a₁ | b₁, c₁ | d₁⟩, h1⟩ <;> rcases e₂ with ⟨⟨a₂ | b₂, c₂ | d₂⟩, h2⟩ <;>
    simp at h1 h2
  · obtain rfl : a₁ = a₂ := Sum.inl.inj hfst
    dsimp only [kDartColor] at hcol
    obtain rfl : d₁ = d₂ := sub_left_injective hcol
    rfl
  · exact (Sum.inl_ne_inr hfst).elim
  · exact (Sum.inr_ne_inl hfst).elim
  · obtain rfl : b₁ = b₂ := Sum.inr.inj hfst
    dsimp only [kDartColor] at hcol
    obtain rfl : c₁ = c₂ := sub_right_injective hcol
    rfl

private noncomputable def repCubeStepAux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) (r : ℕ) [NeZero r]
    (ρG : Perm G.Dart) (partG : Fin (2 * r) → Finset (RotationFace G ρG))
    (hquadG : IsQuadRotation G ρG)
    (hexactG : ∀ idx : Fin (2 * r), VertexExactFaces G ρG (partG idx))
    (hdisjG : ∀ idx₁ idx₂ : Fin (2 * r), idx₁ ≠ idx₂ → Disjoint (partG idx₁) (partG idx₂))
    [DecidableRel (G □ completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Adj] :
    let K := completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))
    Σ ρ' : Perm (G □ K).Dart,
      { part' : Fin (2 * r) → Finset (RotationFace (G □ K) ρ') //
        IsQuadRotation (G □ K) ρ' ∧
          (∀ idx : Fin (2 * r), VertexExactFaces (G □ K) ρ' (part' idx)) ∧
          (∀ idx₁ idx₂ : Fin (2 * r), idx₁ ≠ idx₂ → Disjoint (part' idx₁) (part' idx₂)) } :=
  let K := completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))
  let col : Fin (2 * r) ⊕ Fin (2 * r) → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)
  let hcol : ∀ {w₁ w₂}, K.Adj w₁ w₂ → col w₁ ≠ col w₂ := fun {w₁ w₂} hw ↦ by
    rcases w₁ with a | b <;> rcases w₂ with c | d <;> simp [K, col] at hw ⊢
  let linkFaces : K.Dart → Finset (RotationFace G ρG) := fun e ↦ partG (kDartColor e)
  let hsymm : ∀ e : K.Dart, linkFaces e.symm = linkFaces e := fun e ↦ by
    dsimp only [linkFaces]; rw [kDartColor_symm]
  let hdisj : ∀ e₁ e₂ : K.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ →
      Disjoint (linkFaces e₁) (linkFaces e₂) := fun e₁ e₂ hfst hne ↦ by
    dsimp only [linkFaces]
    exact hdisjG _ _ fun hc ↦ hne (kDartColor_inj_of_fst hfst hc)
  let hexact : ∀ e : K.Dart, VertexExactFaces G ρG (linkFaces e) :=
    fun e ↦ hexactG (kDartColor e)
  let ρ' := linkSpliceRot ρG col linkFaces hdisj hexact
  let hquad' : IsQuadRotation (G □ K) ρ' :=
    isQuadRotation_linkSpliceRot col hcol linkFaces hsymm hdisj hexact hquadG
  let cG : G.Coloring (Fin 2) := hbip.some
  let matchEdge (c : Fin r) (a : Fin (2 * r)) : K.Dart := dartLR a (a + evenFin c)
  let E (c : Fin r) : Finset K.Dart := Finset.univ.image (matchEdge c)
  let hE_col : ∀ (c : Fin r), ∀ e ∈ E c, col e.fst = false := fun c e he ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    rfl
  let hE_disj : ∀ (c : Fin r), ∀ e₁ ∈ E c, ∀ e₂ ∈ E c, e₁ ≠ e₂ →
      Disjoint ({e₁.fst, e₁.snd} : Finset (Fin (2 * r) ⊕ Fin (2 * r))) {e₂.fst, e₂.snd} :=
    fun c e₁ he₁ e₂ he₂ hne ↦ by
      obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp he₂
      have ha : a₁ ≠ a₂ := fun h ↦ hne (by subst h; rfl)
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
      rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h
      · exact ha (Sum.inl.inj h)
      · exact Sum.inl_ne_inr h
      · exact Sum.inr_ne_inl h
      · exact ha (add_right_cancel (Sum.inr.inj h))
  let hcover : ∀ (c : Fin r) (w : Fin (2 * r) ⊕ Fin (2 * r)),
      (∃ e ∈ E c, w = e.fst ∨ w = e.snd) ∨ w ∈ (∅ : Finset (Fin (2 * r) ⊕ Fin (2 * r))) :=
    fun c w ↦ by
      rcases w with a | b
      · exact Or.inl ⟨matchEdge c a, Finset.mem_image_of_mem _ (Finset.mem_univ a), Or.inl rfl⟩
      · exact Or.inl ⟨matchEdge c (b - evenFin c),
          Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Or.inr (by simp [matchEdge, sub_add_cancel])⟩
  let partPair (p : Fin r × Bool) : Finset (RotationFace (G □ K) ρ') :=
    (E p.1).attach.biUnion fun e ↦
      edgeHalfFaces col ρG linkFaces hdisj hexact e.1 (hE_col p.1 e.1 e.2) cG p.2
  let hexactPair : ∀ p : Fin r × Bool, VertexExactFaces (G □ K) ρ' (partPair p) := fun p ↦ by
    have h := vertexExactFaces_biUnion_edgeHalf_copyUntouched col hquadG.isGraphRotation hcol
      linkFaces hsymm hdisj hexact (E p.1) (hE_col p.1) (hE_disj p.1) cG (fun _ ↦ p.2) ∅
      (fun _ _ ↦ ⟨Finset.notMem_empty _, Finset.notMem_empty _⟩) (fun _ ↦ ∅)
      (fun _ hw ↦ (Finset.notMem_empty _ hw).elim)
      (fun _ hw ↦ (Finset.notMem_empty _ hw).elim) (hcover p.1)
    simpa [partPair, ρ'] using h
  let hdisjPair : ∀ p₁ p₂ : Fin r × Bool, p₁ ≠ p₂ → Disjoint (partPair p₁) (partPair p₂) := by
    rintro ⟨c₁, b₁⟩ ⟨c₂, b₂⟩ hne
    dsimp only [partPair]
    rw [Finset.disjoint_biUnion_left]
    rintro ⟨e₁, he₁⟩ _
    rw [Finset.disjoint_biUnion_right]
    rintro ⟨e₂, he₂⟩ _
    by_cases he : e₁ = e₂
    · subst he
      have hc : c₁ = c₂ := by
        obtain ⟨a₁, _, h₁⟩ := Finset.mem_image.mp he₁
        obtain ⟨a₂, _, h₂⟩ := Finset.mem_image.mp he₂
        have heq := h₁.trans h₂.symm
        have ha : a₁ = a₂ := Sum.inl.inj (congrArg (fun d : K.Dart ↦ d.fst) heq)
        subst ha
        have hb : a₁ + evenFin c₁ = a₁ + evenFin c₂ :=
          Sum.inr.inj (congrArg (fun d : K.Dart ↦ d.snd) heq)
        exact evenFin_injective r (add_left_cancel hb)
      subst hc
      have hb : b₁ ≠ b₂ := fun h ↦ hne (congrArg (c₁, ·) h)
      cases b₁ <;> cases b₂
      · exact (hb rfl).elim
      · exact disjoint_edgeHalfFaces_false_true col hquadG.isGraphRotation hcol linkFaces
          hsymm hdisj hexact (hE_col c₁ e₁ he₁) cG
      · exact (disjoint_edgeHalfFaces_false_true col hquadG.isGraphRotation hcol linkFaces
          hsymm hdisj hexact (hE_col c₁ e₁ he₁) cG).symm
      · exact (hb rfl).elim
    · exact disjoint_edgeHalfFaces_of_ne col hquadG.isGraphRotation hcol linkFaces hsymm
        hdisj hexact (hE_col c₁ e₁ he₁) (hE_col c₂ e₂ he₂) he cG b₁ b₂
  ⟨ρ', ⟨fun idx ↦ partPair (finTwoMulEquiv r idx), hquad',
    fun idx ↦ hexactPair (finTwoMulEquiv r idx),
    fun idx₁ idx₂ hne ↦ hdisjPair _ _ ((finTwoMulEquiv r).injective.ne hne)⟩⟩

private noncomputable def repCubeAux (r : ℕ) (hr : 1 ≤ r) :
    ∀ i : ℕ, 1 ≤ i →
      Σ ρ : Perm (repCube i (2 * r)).Dart,
        { part : Fin (2 * r) → Finset (RotationFace (repCube i (2 * r)) ρ) //
          IsQuadRotation (repCube i (2 * r)) ρ ∧
            (∀ idx : Fin (2 * r), VertexExactFaces (repCube i (2 * r)) ρ (part idx)) ∧
            (∀ idx₁ idx₂ : Fin (2 * r), idx₁ ≠ idx₂ → Disjoint (part idx₁) (part idx₂)) }
  | 0, hi => False.elim (by omega)
  | 1, _ =>
    let K := completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))
    have : NeZero r := ⟨by omega⟩
    let instK : DecidableRel K.Adj := fun u v ↦
      inferInstanceAs (Decidable (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft))
    @transportQuadPart _ _ (Fin (2 * r)) _ _ _ _ K (repCube 1 (2 * r)) instK _
      (boxPowerOneIso K).symm (ringelRot r) (@whitePart r _ instK)
      (@isQuadRotation_ringelRot r _ instK)
      (fun idx ↦ (@whitePartition_spec r _ instK).2.2.2.1 idx)
      (fun idx₁ idx₂ hne ↦ (@whitePartition_spec r _ instK).2.1 idx₁ idx₂ hne)
  | k + 2, _ =>
    let prev := repCubeAux r hr (k + 1) (by omega)
    let G := repCube (k + 1) (2 * r)
    let K := completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))
    have : NeZero r := ⟨by omega⟩
    let _ : DecidableRel K.Adj := fun u v ↦
      inferInstanceAs (Decidable (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft))
    let instGK : DecidableRel (G □ K).Adj := fun x y ↦
      inferInstanceAs (Decidable (G.Adj x.1 y.1 ∧ x.2 = y.2 ∨ K.Adj x.2 y.2 ∧ x.1 = y.1))
    let step := @repCubeStepAux _ _ _ G _ (isBipartite_repCube (k + 1) (2 * r)) r _
      prev.1 prev.2.1 prev.2.2.1 prev.2.2.2.1 prev.2.2.2.2 instGK
    @transportQuadPart _ _ (Fin (2 * r)) _ _ _ _ (G □ K) (repCube (k + 2) (2 * r)) instGK _
      (repCubeSuccIso (k + 1) (2 * r)).symm step.1 step.2.1
      step.2.2.1 step.2.2.2.1 step.2.2.2.2

/-- Quadrilateral rotation system on `repCube i (2 * r)` for `1 ≤ i` and `1 ≤ r`, constructed
inductively via Ringel's `K_{2r,2r}` embedding and White–Pisanski handle-link splicing. -/
noncomputable def repCubeEvenRot (i r : ℕ) (hi : 1 ≤ i) (hr : 1 ≤ r) :
    Perm (repCube i (2 * r)).Dart :=
  (repCubeAux r hr i hi).1

/-- Family of `2 * r` pairwise disjoint vertex-exact face sets of `repCubeEvenRot i r hi hr`. -/
noncomputable def repCubeEvenPart (i r : ℕ) (hi : 1 ≤ i) (hr : 1 ≤ r) (idx : Fin (2 * r)) :
    Finset (RotationFace (repCube i (2 * r)) (repCubeEvenRot i r hi hr)) :=
  (repCubeAux r hr i hi).2.1 idx

/-- `repCubeEvenRot i r hi hr` is a quadrilateral rotation system on `repCube i (2 * r)`. -/
theorem isQuadRotation_repCubeEvenRot (i r : ℕ) (hi : 1 ≤ i) (hr : 1 ≤ r) :
    IsQuadRotation (repCube i (2 * r)) (repCubeEvenRot i r hi hr) :=
  (repCubeAux r hr i hi).2.2.1

/-- Each `repCubeEvenPart i r hi hr idx` is a vertex-exact face set of
`repCubeEvenRot i r hi hr`. -/
theorem vertexExactFaces_repCubeEvenPart (i r : ℕ) (hi : 1 ≤ i) (hr : 1 ≤ r)
    (idx : Fin (2 * r)) :
    VertexExactFaces (repCube i (2 * r)) (repCubeEvenRot i r hi hr)
      (repCubeEvenPart i r hi hr idx) :=
  (repCubeAux r hr i hi).2.2.2.1 idx

/-- Distinct indices in `Fin (2 * r)` give disjoint face sets in `repCubeEvenPart i r hi hr`. -/
theorem disjoint_repCubeEvenPart (i r : ℕ) (hi : 1 ≤ i) (hr : 1 ≤ r)
    {idx₁ idx₂ : Fin (2 * r)} (hne : idx₁ ≠ idx₂) :
    Disjoint (repCubeEvenPart i r hi hr idx₁) (repCubeEvenPart i r hi hr idx₂) :=
  (repCubeAux r hr i hi).2.2.2.2 idx₁ idx₂ hne

/-- Cleared face-count identity `4 * |S| = 2^(2i) * r^i` for each `repCubeEvenPart` class. -/
theorem four_mul_card_repCubeEvenPart (i r : ℕ) (hi : 1 ≤ i) (hr : 1 ≤ r)
    (idx : Fin (2 * r)) :
    4 * (repCubeEvenPart i r hi hr idx).card = 2 ^ (2 * i) * r ^ i := by
  have hq := isQuadRotation_repCubeEvenRot i r hi hr
  have hx := vertexExactFaces_repCubeEvenPart i r hi hr idx
  have h := hx.quad_degree (fun f _ ↦ hq.faceDegree_eq_four f)
  rwa [card_vert_repCube] at h

/-- Exact cardinality `2^(2i - 2) * r^i` of each `repCubeEvenPart` class. -/
theorem card_repCubeEvenPart (i r : ℕ) (hi : 1 ≤ i) (hr : 1 ≤ r) (idx : Fin (2 * r)) :
    (repCubeEvenPart i r hi hr idx).card = 2 ^ (2 * i - 2) * r ^ i := by
  have h4 := four_mul_card_repCubeEvenPart i r hi hr idx
  have hexp : 2 ^ (2 * i) = 4 * 2 ^ (2 * i - 2) := by
    have hsplit : 2 * i = (2 * i - 2) + 2 := by omega
    conv_lhs => rw [hsplit, pow_add]
    ring
  rw [hexp] at h4
  have h4' : 4 * (repCubeEvenPart i r hi hr idx).card = 4 * (2 ^ (2 * i - 2) * r ^ i) := by
    rw [h4]; ring
  exact Nat.mul_left_cancel (by decide) h4'

/-- Every `2r`-cube `repCube i (2 * r)` (`1 ≤ i`, `1 ≤ r`) admits an orientable 2-cell
quadrilateral embedding. -/
theorem hasQuadEmbedding_repCube_two_mul (i r : ℕ) (hi : 1 ≤ i) (hr : 1 ≤ r) :
    HasQuadEmbedding (repCube i (2 * r)) := by
  have hconn : (repCube i (2 * r)).Connected := connected_repCube i (by omega)
  let x : Fin i → Fin (2 * r) ⊕ Fin (2 * r) := fun _ ↦ Sum.inl ⟨0, by omega⟩
  let y : Fin i → Fin (2 * r) ⊕ Fin (2 * r) :=
    Function.update x ⟨0, hi⟩ (Sum.inr ⟨0, by omega⟩)
  have hadj : (repCube i (2 * r)).Adj x y := by
    refine ⟨⟨0, hi⟩, ?_, fun β hβ ↦ by simp [y, Function.update_of_ne hβ]⟩
    simp [x, y]
  exact ⟨hconn, ⟨⟨(x, y), hadj⟩⟩, repCubeEvenRot i r hi hr,
    isQuadRotation_repCubeEvenRot i r hi hr⟩

end RepCubePartition

/-! ### 3. General Even-Cycle Handle-Link Step (`G □ cycleGraph (2 * s)`, `2 ≤ s`) -/

section EvenCycleStep

private lemma cycleGraph_even_adj_iff {s : ℕ} [NeZero s] (hs : 2 ≤ s) {u v : Fin (2 * s)} :
    (cycleGraph (2 * s)).Adj u v ↔ v = u + 1 ∨ u = v + 1 := by
  rw [cycleGraph_adj']
  have h1 : (1 : Fin (2 * s)).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hiff : ∀ x : Fin (2 * s), x.val = 1 ↔ x = 1 := fun x ↦
    ⟨fun hx ↦ Fin.ext (hx.trans h1.symm), fun hx ↦ hx ▸ h1⟩
  rw [hiff, hiff]
  constructor
  · rintro (h | h)
    · exact Or.inr ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))
    · exact Or.inl ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))
  · rintro (rfl | rfl)
    · exact Or.inr (add_sub_cancel_left _ _)
    · exact Or.inl (add_sub_cancel_left _ _)

private lemma fin_add_one_ne_sub_one {s : ℕ} [NeZero s] (hs : 2 ≤ s) {u v : Fin (2 * s)}
    (h1 : v = u + 1) (h2 : u = v + 1) : False := by
  have h1val : (1 : Fin (2 * s)).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have h11 : (1 + 1 : Fin (2 * s)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_add, h1val, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hsum : u + (1 + 1) = u := by rw [← add_assoc, ← h1, ← h2]
  exact h11 (add_left_cancel (hsum.trans (add_zero u).symm))

private lemma fin_add_one_parity_ne {s : ℕ} [NeZero s] (x : Fin (2 * s)) :
    (x + 1).val % 2 ≠ x.val % 2 := by
  rcases eq_evenFin_or_oddFin x with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [evenFin_add_one, val_oddFin, val_evenFin]; omega
  · rw [oddFin_add_one, val_evenFin, val_oddFin]; omega

private def cycleEdgeStart {s : ℕ} [NeZero s] (e : (cycleGraph (2 * s)).Dart) : Fin (2 * s) :=
  if e.snd = e.fst + 1 then e.fst else e.snd

private lemma cycleEdgeStart_symm {s : ℕ} [NeZero s] (hs : 2 ≤ s)
    (e : (cycleGraph (2 * s)).Dart) :
    cycleEdgeStart e.symm = cycleEdgeStart e := by
  rcases (cycleGraph_even_adj_iff hs).mp e.adj with h | h
  · have hne : ¬ (e.symm.snd = e.symm.fst + 1) := fun h' ↦ fin_add_one_ne_sub_one hs h h'
    dsimp only [cycleEdgeStart]
    split_ifs <;> first | contradiction | rfl
  · have hne : ¬ (e.snd = e.fst + 1) := fun h' ↦ fin_add_one_ne_sub_one hs h' h
    have h' : e.symm.snd = e.symm.fst + 1 := h
    dsimp only [cycleEdgeStart]
    split_ifs <;> first | contradiction | rfl

private lemma cycleEdgeStart_parity_ne {s : ℕ} [NeZero s] (hs : 2 ≤ s)
    {e₁ e₂ : (cycleGraph (2 * s)).Dart} (hfst : e₁.fst = e₂.fst) (hne : e₁ ≠ e₂) :
    (cycleEdgeStart e₁).val % 2 ≠ (cycleEdgeStart e₂).val % 2 := by
  have hsnd : e₁.snd ≠ e₂.snd := fun h ↦ hne (Dart.ext _ _ (Prod.ext hfst h))
  rcases (cycleGraph_even_adj_iff hs).mp e₁.adj with h1 | h1 <;>
    rcases (cycleGraph_even_adj_iff hs).mp e₂.adj with h2 | h2
  · exact (hsnd (by rw [h1, h2, hfst])).elim
  · have hne2 : ¬ (e₂.snd = e₂.fst + 1) := fun h' ↦ fin_add_one_ne_sub_one hs h' h2
    simp only [cycleEdgeStart, h1, ↓reduceIte, hne2]
    rw [hfst, h2]
    exact fin_add_one_parity_ne e₂.snd
  · have hne1 : ¬ (e₁.snd = e₁.fst + 1) := fun h' ↦ fin_add_one_ne_sub_one hs h' h1
    simp only [cycleEdgeStart, hne1, ↓reduceIte, h2]
    rw [← hfst, h1]
    exact (fin_add_one_parity_ne e₁.snd).symm
  · have hsame : e₁.snd + 1 = e₂.snd + 1 := h1.symm.trans (hfst.trans h2)
    exact (hsnd (add_right_cancel hsame)).elim

/-- Given a finite bipartite graph `G` with a quadrilateral rotation system `ρ` and two disjoint
vertex-exact face sets `S₀, S₁`, and any `s ≥ 2`, the Cartesian product `G □ cycleGraph (2 * s)`
admits a quadrilateral rotation system `ρ'` with two disjoint vertex-exact face sets `S₀', S₁'`. -/
theorem exists_quadRotation_boxProd_cycleGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hbip : G.IsBipartite) (hquad : IsQuadRotation G ρ)
    {S₀ S₁ : Finset (RotationFace G ρ)}
    (hS₀ : VertexExactFaces G ρ S₀) (hS₁ : VertexExactFaces G ρ S₁) (hdisj : Disjoint S₀ S₁)
    {s : ℕ} (hs : 2 ≤ s) [DecidableRel (G □ cycleGraph (2 * s)).Adj] :
    ∃ (ρ' : Perm (G □ cycleGraph (2 * s)).Dart)
      (S₀' S₁' : Finset (RotationFace (G □ cycleGraph (2 * s)) ρ')),
      IsQuadRotation (G □ cycleGraph (2 * s)) ρ' ∧
      VertexExactFaces (G □ cycleGraph (2 * s)) ρ' S₀' ∧
      VertexExactFaces (G □ cycleGraph (2 * s)) ρ' S₁' ∧
      Disjoint S₀' S₁' := by
  have : NeZero s := ⟨by omega⟩
  let col : Fin (2 * s) → Bool := fun w ↦ decide (w.val % 2 = 1)
  have hcol : ∀ {w₁ w₂}, (cycleGraph (2 * s)).Adj w₁ w₂ → col w₁ ≠ col w₂ := by
    intro w₁ w₂ hw
    rcases (cycleGraph_even_adj_iff hs).mp hw with rfl | rfl
    · have hp := fin_add_one_parity_ne w₁
      simp only [col, ne_eq, decide_eq_decide]; omega
    · have hp := fin_add_one_parity_ne w₂
      simp only [col, ne_eq, decide_eq_decide]; omega
  let linkFaces : (cycleGraph (2 * s)).Dart → Finset (RotationFace G ρ) :=
    fun e ↦ if (cycleEdgeStart e).val % 2 = 0 then S₀ else S₁
  have hsymm : ∀ e : (cycleGraph (2 * s)).Dart, linkFaces e.symm = linkFaces e := fun e ↦ by
    simp only [linkFaces, cycleEdgeStart_symm hs e]
  have hdisj_lf : ∀ e₁ e₂ : (cycleGraph (2 * s)).Dart,
      e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (linkFaces e₁) (linkFaces e₂) :=
    fun e₁ e₂ hfst hne ↦ by
      have hp := cycleEdgeStart_parity_ne hs hfst hne
      dsimp only [linkFaces]
      split_ifs with h1 h2
      · omega
      · exact hdisj
      · exact hdisj.symm
      · omega
  have hexact_lf : ∀ e : (cycleGraph (2 * s)).Dart, VertexExactFaces G ρ (linkFaces e) :=
    fun e ↦ by dsimp only [linkFaces]; split_ifs <;> assumption
  let ρ' := linkSpliceRot ρ col linkFaces hdisj_lf hexact_lf
  have hquad' : IsQuadRotation (G □ cycleGraph (2 * s)) ρ' :=
    isQuadRotation_linkSpliceRot col hcol linkFaces hsymm hdisj_lf hexact_lf hquad
  let cG : G.Coloring (Fin 2) := hbip.some
  let evenDart (k : Fin s) : (cycleGraph (2 * s)).Dart :=
    ⟨(evenFin k, oddFin k), (cycleGraph_even_adj_iff hs).mpr (Or.inl (evenFin_add_one k).symm)⟩
  let E_even : Finset (cycleGraph (2 * s)).Dart := Finset.univ.image evenDart
  have hE_col : ∀ e ∈ E_even, col e.fst = false := fun e he ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
    simp [col, evenDart, val_evenFin]
  have hE_disj : ∀ e₁ ∈ E_even, ∀ e₂ ∈ E_even, e₁ ≠ e₂ →
      Disjoint ({e₁.fst, e₁.snd} : Finset (Fin (2 * s))) {e₂.fst, e₂.snd} :=
    fun e₁ he₁ e₂ he₂ hne ↦ by
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp he₂
      have hk : k₁ ≠ k₂ := fun h ↦ hne (by subst h; rfl)
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_insert, Finset.mem_singleton, evenDart] at hw₁ hw₂
      rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h
      · exact hk (evenFin_injective s h)
      · exact evenFin_ne_oddFin k₁ k₂ h
      · exact evenFin_ne_oddFin k₂ k₁ h.symm
      · exact hk (oddFin_injective s h)
  have hcover : ∀ w : Fin (2 * s),
      (∃ e ∈ E_even, w = e.fst ∨ w = e.snd) ∨ w ∈ (∅ : Finset (Fin (2 * s))) := fun w ↦ by
    rcases eq_evenFin_or_oddFin w with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inl ⟨evenDart k, Finset.mem_image_of_mem _ (Finset.mem_univ k), Or.inl rfl⟩
    · exact Or.inl ⟨evenDart k, Finset.mem_image_of_mem _ (Finset.mem_univ k), Or.inr rfl⟩
  let S₀' : Finset (RotationFace (G □ cycleGraph (2 * s)) ρ') :=
    E_even.attach.biUnion fun e ↦
      edgeHalfFaces col ρ linkFaces hdisj_lf hexact_lf e.1 (hE_col e.1 e.2) cG false
  let S₁' : Finset (RotationFace (G □ cycleGraph (2 * s)) ρ') :=
    E_even.attach.biUnion fun e ↦
      edgeHalfFaces col ρ linkFaces hdisj_lf hexact_lf e.1 (hE_col e.1 e.2) cG true
  have hS₀' : VertexExactFaces (G □ cycleGraph (2 * s)) ρ' S₀' := by
    have h := vertexExactFaces_biUnion_edgeHalf_copyUntouched col hquad.isGraphRotation hcol
      linkFaces hsymm hdisj_lf hexact_lf E_even hE_col hE_disj cG (fun _ ↦ false) ∅
      (fun _ _ ↦ ⟨Finset.notMem_empty _, Finset.notMem_empty _⟩) (fun _ ↦ ∅)
      (fun _ hw ↦ (Finset.notMem_empty _ hw).elim)
      (fun _ hw ↦ (Finset.notMem_empty _ hw).elim) hcover
    simpa [S₀', ρ'] using h
  have hS₁' : VertexExactFaces (G □ cycleGraph (2 * s)) ρ' S₁' := by
    have h := vertexExactFaces_biUnion_edgeHalf_copyUntouched col hquad.isGraphRotation hcol
      linkFaces hsymm hdisj_lf hexact_lf E_even hE_col hE_disj cG (fun _ ↦ true) ∅
      (fun _ _ ↦ ⟨Finset.notMem_empty _, Finset.notMem_empty _⟩) (fun _ ↦ ∅)
      (fun _ hw ↦ (Finset.notMem_empty _ hw).elim)
      (fun _ hw ↦ (Finset.notMem_empty _ hw).elim) hcover
    simpa [S₁', ρ'] using h
  have hdisj' : Disjoint S₀' S₁' := by
    dsimp only [S₀', S₁']
    rw [Finset.disjoint_biUnion_left]
    rintro ⟨e₁, he₁⟩ _
    rw [Finset.disjoint_biUnion_right]
    rintro ⟨e₂, he₂⟩ _
    by_cases he : e₁ = e₂
    · subst he
      exact disjoint_edgeHalfFaces_false_true col hquad.isGraphRotation hcol linkFaces hsymm
        hdisj_lf hexact_lf (hE_col e₁ he₁) cG
    · exact disjoint_edgeHalfFaces_of_ne col hquad.isGraphRotation hcol linkFaces hsymm hdisj_lf
        hexact_lf (hE_col e₁ he₁) (hE_col e₂ he₂) he cG false true
  exact ⟨ρ', S₀', S₁', hquad', hS₀', hS₁', hdisj'⟩

end EvenCycleStep

/-! ### 4. Section 3 Genus Theorems for `Q_i^{(2r)} □ C_{2s}` and `Q_i^{(2r)} □ G_j` -/

section MainResults

private lemma card_vert_repCube_boxProd_cycleGraph (i r s : ℕ) :
    Fintype.card ((Fin i → Fin (2 * r) ⊕ Fin (2 * r)) × Fin (2 * s)) =
      2 * 2 ^ (2 * i) * s * r ^ i := by
  rw [Fintype.card_prod, card_vert_repCube, Fintype.card_fin]
  ring

private lemma card_edgeFinset_repCube_boxProd_cycleGraph (i r s : ℕ) (hs : 2 ≤ s)
    [DecidableRel (repCube i (2 * r) □ cycleGraph (2 * s)).Adj] :
    (repCube i (2 * r) □ cycleGraph (2 * s)).edgeFinset.card =
      2 * 2 ^ (2 * i) * s * r ^ i * (1 + i * r) := by
  rw [card_edgeFinset_boxProd, card_edgeFinset_repCube, card_vert_repCube,
    card_edgeFinset_cycleGraph (by omega), Fintype.card_fin]
  ring

private lemma connected_cycleGraph_two_mul {s : ℕ} (hs : 2 ≤ s) :
    (cycleGraph (2 * s)).Connected := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * s ≠ 0)
  rw [hk]
  exact connected_cycleGraph_add_one

private lemma nonempty_dart_repCube_boxProd_cycleGraph (i r s : ℕ) (hr : 1 ≤ r) (hs : 2 ≤ s) :
    Nonempty (repCube i (2 * r) □ cycleGraph (2 * s)).Dart := by
  have : NeZero s := ⟨by omega⟩
  let x : Fin i → Fin (2 * r) ⊕ Fin (2 * r) := fun _ ↦ Sum.inl ⟨0, by omega⟩
  have hadj : (cycleGraph (2 * s)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    rw [cycleGraph_even_adj_iff hs]
    have h1 : (1 : Fin (2 * s)).val = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    refine Or.inl (Fin.ext ?_)
    rw [Fin.val_add, h1]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  exact ⟨⟨((x, ⟨0, by omega⟩), (x, ⟨1, by omega⟩)), boxProd_adj_right.mpr hadj⟩⟩

/-- Quadrilateral rotation system, face count, and two disjoint vertex-exact face sets for
`repCube i (2 * r) □ cycleGraph (2 * s)` (`1 ≤ i`, `1 ≤ r`, `2 ≤ s`). -/
theorem exists_quadRotation_repCube_boxProd_cycleGraph (i r s : ℕ) (hi : 1 ≤ i) (hr : 1 ≤ r)
    (hs : 2 ≤ s) [DecidableRel (repCube i (2 * r) □ cycleGraph (2 * s)).Adj] :
    ∃ (ρ : Perm (repCube i (2 * r) □ cycleGraph (2 * s)).Dart)
      (S₀ S₁ : Finset (RotationFace (repCube i (2 * r) □ cycleGraph (2 * s)) ρ)),
      IsQuadRotation (repCube i (2 * r) □ cycleGraph (2 * s)) ρ ∧
      Fintype.card (RotationFace (repCube i (2 * r) □ cycleGraph (2 * s)) ρ) =
        2 ^ (2 * i) * s * r ^ i * (1 + i * r) ∧
      VertexExactFaces (repCube i (2 * r) □ cycleGraph (2 * s)) ρ S₀ ∧
      VertexExactFaces (repCube i (2 * r) □ cycleGraph (2 * s)) ρ S₁ ∧
      Disjoint S₀ S₁ := by
  have hne01 : (⟨0, by omega⟩ : Fin (2 * r)) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  obtain ⟨ρ, S₀, S₁, hquad, hS₀, hS₁, hdisj⟩ := exists_quadRotation_boxProd_cycleGraph
    (isBipartite_repCube i (2 * r)) (isQuadRotation_repCubeEvenRot i r hi hr)
    (vertexExactFaces_repCubeEvenPart i r hi hr ⟨0, by omega⟩)
    (vertexExactFaces_repCubeEvenPart i r hi hr ⟨1, by omega⟩)
    (disjoint_repCubeEvenPart i r hi hr hne01) hs
  have h4F := two_mul_card_edgeFinset_eq_four_mul_card_rotationFace_of_isQuadRotation hquad
  rw [card_edgeFinset_repCube_boxProd_cycleGraph i r s hs] at h4F
  have hF4 : 4 * Fintype.card (RotationFace (repCube i (2 * r) □ cycleGraph (2 * s)) ρ) =
      4 * (2 ^ (2 * i) * s * r ^ i * (1 + i * r)) := by
    rw [← h4F]; ring
  exact ⟨ρ, S₀, S₁, hquad, Nat.mul_left_cancel (by decide) hF4, hS₀, hS₁, hdisj⟩

/-- Every Cartesian product `repCube i (2 * r) □ cycleGraph (2 * s)` (`1 ≤ i`, `1 ≤ r`, `2 ≤ s`)
admits an orientable 2-cell quadrilateral embedding. -/
theorem hasQuadEmbedding_repCube_boxProd_cycleGraph (i r s : ℕ) (hi : 1 ≤ i) (hr : 1 ≤ r)
    (hs : 2 ≤ s) [DecidableRel (repCube i (2 * r) □ cycleGraph (2 * s)).Adj] :
    HasQuadEmbedding (repCube i (2 * r) □ cycleGraph (2 * s)) := by
  obtain ⟨ρ, _, _, hquad, _⟩ := exists_quadRotation_repCube_boxProd_cycleGraph i r s hi hr hs
  exact ⟨(connected_repCube i (by omega)).boxProd (connected_cycleGraph_two_mul hs),
    nonempty_dart_repCube_boxProd_cycleGraph i r s hr hs, ρ, hquad⟩

/-- For `1 ≤ i`, `1 ≤ r`, and `2 ≤ s`, the minimum orientable genus of
`repCube i (2 * r) □ cycleGraph (2 * s)` is `1 + 2 ^ (2 * i - 1) * s * r ^ i * (i * r - 1)`. -/
theorem graphGenus_repCube_boxProd_cycleGraph (i r s : ℕ) (hi : 1 ≤ i) (hr : 1 ≤ r)
    (hs : 2 ≤ s) :
    (repCube i (2 * r) □ cycleGraph (2 * s)).graphGenus =
      1 + 2 ^ (2 * i - 1) * s * r ^ i * (i * r - 1) := by
  classical
  have : Nonempty (Fin i → Fin (2 * r) ⊕ Fin (2 * r)) := ⟨fun _ ↦ Sum.inl ⟨0, by omega⟩⟩
  have : Nonempty (Fin (2 * s)) := ⟨⟨0, by omega⟩⟩
  have hbip : (repCube i (2 * r) □ cycleGraph (2 * s)).IsBipartite :=
    isBipartite_boxProd_iff.mpr ⟨isBipartite_repCube i (2 * r), isBipartite_cycleGraph_even s⟩
  have hgen := (graphGenus_eq_of_hasQuadEmbedding hbip
    (hasQuadEmbedding_repCube_boxProd_cycleGraph i r s hi hr hs)).1
  rw [card_vert_repCube_boxProd_cycleGraph, card_edgeFinset_repCube_boxProd_cycleGraph i r s hs]
    at hgen
  have hir : 1 ≤ i * r := Nat.mul_pos hi hr
  have hpow : 2 ^ (2 * i) = 2 * 2 ^ (2 * i - 1) := by
    have hsplit : 2 * i = (2 * i - 1) + 1 := by omega
    conv_lhs => rw [hsplit, pow_succ]
    ring
  have hnat : 4 * (1 + 2 ^ (2 * i - 1) * s * r ^ i * (i * r - 1)) +
      2 * (2 * 2 ^ (2 * i) * s * r ^ i) =
      4 + 2 * 2 ^ (2 * i) * s * r ^ i * (1 + i * r) := by
    rw [hpow]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hir
    have hsub : i * r - 1 = t := by omega
    rw [hsub, ht]
    ring
  exact Nat.mul_left_cancel (by decide : 0 < 4) (Nat.add_right_cancel (hgen.trans hnat.symm))

private lemma exists_quadRotation_repCube_boxProd_repCycle_aux (i r : ℕ) (hi : 1 ≤ i)
    (hr : 1 ≤ r) :
    ∀ (k : ℕ) (m : Fin (k + 1) → ℕ), (∀ α : Fin (k + 1), 2 ≤ m α) →
      ∀ [DecidableRel (repCube i (2 * r) □ repCycle (k + 1) m).Adj],
      ∃ (ρ : Perm (repCube i (2 * r) □ repCycle (k + 1) m).Dart)
        (S₀ S₁ : Finset (RotationFace (repCube i (2 * r) □ repCycle (k + 1) m) ρ)),
        IsQuadRotation (repCube i (2 * r) □ repCycle (k + 1) m) ρ ∧
        VertexExactFaces (repCube i (2 * r) □ repCycle (k + 1) m) ρ S₀ ∧
        VertexExactFaces (repCube i (2 * r) □ repCycle (k + 1) m) ρ S₁ ∧
        Disjoint S₀ S₁ := by
  intro k
  induction k with
  | zero =>
    intro m hm inst
    let G := repCube i (2 * r) □ cycleGraph (2 * m 0)
    let instG : DecidableRel G.Adj := fun x y ↦
      inferInstanceAs (Decidable ((repCube i (2 * r)).Adj x.1 y.1 ∧ x.2 = y.2 ∨
        (cycleGraph (2 * m 0)).Adj x.2 y.2 ∧ x.1 = y.1))
    obtain ⟨ρ₀, S₀, S₁, hquad₀, _, hS₀, hS₁, hdisj₀⟩ :=
      @exists_quadRotation_repCube_boxProd_cycleGraph i r (m 0) hi hr (hm 0) instG
    let iso : G ≃g (repCube i (2 * r) □ repCycle 1 m) :=
      boxProdIsoRight (repCube i (2 * r)) (repCycleOneIso m).symm
    exact @exists_quadRotation_of_iso _ _ _ _ _ _ G (repCube i (2 * r) □ repCycle 1 m) instG inst
      iso ρ₀ S₀ S₁ hquad₀ hS₀ hS₁ hdisj₀
  | succ k ih =>
    intro m hm inst
    let m' := Fin.init m
    have hm' : ∀ α : Fin (k + 1), 2 ≤ m' α := fun α ↦ hm α.castSucc
    let G' := repCube i (2 * r) □ repCycle (k + 1) m'
    let instG' : DecidableRel G'.Adj := fun x y ↦
      inferInstanceAs (Decidable ((repCube i (2 * r)).Adj x.1 y.1 ∧ x.2 = y.2 ∨
        (repCycle (k + 1) m').Adj x.2 y.2 ∧ x.1 = y.1))
    obtain ⟨ρ', S₀', S₁', hquad', hS₀', hS₁', hdisj'⟩ := @ih m' hm' instG'
    have hbip' : G'.IsBipartite := by
      have : Nonempty (Fin i → Fin (2 * r) ⊕ Fin (2 * r)) := ⟨fun _ ↦ Sum.inl ⟨0, by omega⟩⟩
      have : Nonempty (∀ α : Fin (k + 1), Fin (2 * m' α)) :=
        ⟨fun α ↦ ⟨0, by have := hm' α; omega⟩⟩
      exact isBipartite_boxProd_iff.mpr
        ⟨isBipartite_repCube i (2 * r), isBipartite_repCycle (k + 1) m'⟩
    let sLast := m (Fin.last (k + 1))
    let instG'C : DecidableRel (G' □ cycleGraph (2 * sLast)).Adj := fun x y ↦
      inferInstanceAs (Decidable (G'.Adj x.1 y.1 ∧ x.2 = y.2 ∨
        (cycleGraph (2 * sLast)).Adj x.2 y.2 ∧ x.1 = y.1))
    obtain ⟨ρ'', S₀'', S₁'', hquad'', hS₀'', hS₁'', hdisj''⟩ :=
      @exists_quadRotation_boxProd_cycleGraph _ _ _ G' instG' ρ' hbip' hquad' S₀' S₁'
        hS₀' hS₁' hdisj' sLast (hm (Fin.last (k + 1))) instG'C
    let iso : (G' □ cycleGraph (2 * sLast)) ≃g (repCube i (2 * r) □ repCycle (k + 2) m) :=
      (boxProdAssoc (repCube i (2 * r)) (repCycle (k + 1) m') (cycleGraph (2 * sLast))).trans
        (boxProdIsoRight (repCube i (2 * r)) (repCycleSuccIso (k + 1) m).symm)
    exact @exists_quadRotation_of_iso _ _ _ _ _ _ (G' □ cycleGraph (2 * sLast))
      (repCube i (2 * r) □ repCycle (k + 2) m) instG'C inst iso ρ'' S₀'' S₁''
      hquad'' hS₀'' hS₁'' hdisj''

private lemma card_vert_repCube_boxProd_repCycle (i r j : ℕ) (m : Fin j → ℕ) :
    Fintype.card ((Fin i → Fin (2 * r) ⊕ Fin (2 * r)) × (∀ α : Fin j, Fin (2 * m α))) =
      r ^ i * 2 ^ (2 * i + j) * ∏ α : Fin j, m α := by
  rw [Fintype.card_prod, card_vert_repCube, card_vert_repCycle, pow_add]
  ring

private lemma card_edgeFinset_repCube_boxProd_repCycle (i r j : ℕ) (m : Fin j → ℕ)
    (hm : ∀ α : Fin j, 2 ≤ m α)
    [DecidableRel (repCube i (2 * r) □ repCycle j m).Adj] :
    (repCube i (2 * r) □ repCycle j m).edgeFinset.card =
      r ^ i * 2 ^ (2 * i + j) * (∏ α : Fin j, m α) * (j + i * r) := by
  rw [card_edgeFinset_boxProd, card_edgeFinset_repCube, card_vert_repCube,
    card_vert_repCycle, card_edgeFinset_repCycle j m hm, pow_add]
  ring

/-- Inductive quadrilateral embedding statement for `repCube i (2 * r) □ repCycle j m`
(`1 ≤ i`, `1 ≤ r`, `1 ≤ j`, `∀ α, 2 ≤ m α`): yields a quadrilateral rotation system with
`r^i * 2^(2i + j - 1) * (∏ α, m α) * (j + i * r)` faces and two disjoint vertex-exact face sets
of cardinality `r^i * 2^(2i + j - 2) * (∏ α, m α)` each. -/
theorem exists_quadRotation_repCube_boxProd_repCycle (i r j : ℕ) (m : Fin j → ℕ)
    (hi : 1 ≤ i) (hr : 1 ≤ r) (hj : 1 ≤ j) (hm : ∀ α : Fin j, 2 ≤ m α)
    [DecidableRel (repCube i (2 * r) □ repCycle j m).Adj] :
    ∃ (ρ : Perm (repCube i (2 * r) □ repCycle j m).Dart)
      (S₀ S₁ : Finset (RotationFace (repCube i (2 * r) □ repCycle j m) ρ)),
      IsQuadRotation (repCube i (2 * r) □ repCycle j m) ρ ∧
      Fintype.card (RotationFace (repCube i (2 * r) □ repCycle j m) ρ) =
        r ^ i * 2 ^ (2 * i + j - 1) * (∏ α : Fin j, m α) * (j + i * r) ∧
      VertexExactFaces (repCube i (2 * r) □ repCycle j m) ρ S₀ ∧
      VertexExactFaces (repCube i (2 * r) □ repCycle j m) ρ S₁ ∧
      Disjoint S₀ S₁ ∧
      S₀.card = r ^ i * 2 ^ (2 * i + j - 2) * ∏ α : Fin j, m α ∧
      S₁.card = r ^ i * 2 ^ (2 * i + j - 2) * ∏ α : Fin j, m α := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨ρ, S₀, S₁, hquad, hS₀, hS₁, hdisj⟩ :=
    exists_quadRotation_repCube_boxProd_repCycle_aux i r hi hr k m hm
  have h4F := two_mul_card_edgeFinset_eq_four_mul_card_rotationFace_of_isQuadRotation hquad
  rw [card_edgeFinset_repCube_boxProd_repCycle i r (k + 1) m hm] at h4F
  have hpow1 : 2 ^ (2 * i + (k + 1)) = 2 * 2 ^ (2 * i + (k + 1) - 1) := by
    have hsplit : 2 * i + (k + 1) = (2 * i + (k + 1) - 1) + 1 := by omega
    conv_lhs => rw [hsplit, pow_succ]
    ring
  have hF4 : 4 * Fintype.card (RotationFace (repCube i (2 * r) □ repCycle (k + 1) m) ρ) =
      4 * (r ^ i * 2 ^ (2 * i + (k + 1) - 1) * (∏ α, m α) * (k + 1 + i * r)) := by
    rw [← h4F, hpow1]; ring
  have hpow2 : 2 ^ (2 * i + (k + 1)) = 4 * 2 ^ (2 * i + (k + 1) - 2) := by
    have hsplit : 2 * i + (k + 1) = (2 * i + (k + 1) - 2) + 2 := by omega
    conv_lhs => rw [hsplit, pow_add]
    ring
  have hV0 := hS₀.quad_degree (fun f _ ↦ hquad.faceDegree_eq_four f)
  have hV1 := hS₁.quad_degree (fun f _ ↦ hquad.faceDegree_eq_four f)
  rw [card_vert_repCube_boxProd_repCycle, hpow2] at hV0 hV1
  have hS0_4 : 4 * S₀.card = 4 * (r ^ i * 2 ^ (2 * i + (k + 1) - 2) * ∏ α, m α) := by
    rw [hV0]; ring
  have hS1_4 : 4 * S₁.card = 4 * (r ^ i * 2 ^ (2 * i + (k + 1) - 2) * ∏ α, m α) := by
    rw [hV1]; ring
  exact ⟨ρ, S₀, S₁, hquad, Nat.mul_left_cancel (by decide) hF4, hS₀, hS₁, hdisj,
    Nat.mul_left_cancel (by decide) hS0_4, Nat.mul_left_cancel (by decide) hS1_4⟩

/-- Every Cartesian product `repCube i (2 * r) □ repCycle j m` (`1 ≤ i`, `1 ≤ r`, `1 ≤ j`,
`∀ α, 2 ≤ m α`) admits an orientable 2-cell quadrilateral embedding. -/
theorem hasQuadEmbedding_repCube_boxProd_repCycle (i r j : ℕ) (m : Fin j → ℕ)
    (hi : 1 ≤ i) (hr : 1 ≤ r) (hj : 1 ≤ j) (hm : ∀ α : Fin j, 2 ≤ m α)
    [DecidableRel (repCube i (2 * r) □ repCycle j m).Adj] :
    HasQuadEmbedding (repCube i (2 * r) □ repCycle j m) := by
  obtain ⟨ρ, _, _, hquad, _⟩ :=
    exists_quadRotation_repCube_boxProd_repCycle i r j m hi hr hj hm
  have hconn : (repCube i (2 * r) □ repCycle j m).Connected :=
    (connected_repCube i (by omega)).boxProd (connected_repCycle fun α ↦ by have := hm α; omega)
  let x : Fin i → Fin (2 * r) ⊕ Fin (2 * r) := fun _ ↦ Sum.inl ⟨0, by omega⟩
  let y : Fin i → Fin (2 * r) ⊕ Fin (2 * r) :=
    Function.update x ⟨0, hi⟩ (Sum.inr ⟨0, by omega⟩)
  let z : ∀ α : Fin j, Fin (2 * m α) := fun α ↦ ⟨0, by have := hm α; omega⟩
  have hadj : (repCube i (2 * r)).Adj x y := by
    refine ⟨⟨0, hi⟩, ?_, fun β hβ ↦ by simp [y, Function.update_of_ne hβ]⟩
    simp [x, y]
  exact ⟨hconn, ⟨⟨((x, z), (y, z)), boxProd_adj_left.mpr hadj⟩⟩, ρ, hquad⟩

/-- For `1 ≤ i`, `1 ≤ r`, `1 ≤ j`, and `∀ α, 2 ≤ m α`, the minimum orientable genus of
`repCube i (2 * r) □ repCycle j m` is
`1 + (∏ α : Fin j, m α) * 2 ^ (2 * i + j - 2) * r ^ i * (j + i * r - 2)`. -/
theorem graphGenus_repCube_boxProd_repCycle (i r j : ℕ) (m : Fin j → ℕ)
    (hi : 1 ≤ i) (hr : 1 ≤ r) (hj : 1 ≤ j) (hm : ∀ α : Fin j, 2 ≤ m α) :
    (repCube i (2 * r) □ repCycle j m).graphGenus =
      1 + (∏ α : Fin j, m α) * 2 ^ (2 * i + j - 2) * r ^ i * (j + i * r - 2) := by
  classical
  have : Nonempty (Fin i → Fin (2 * r) ⊕ Fin (2 * r)) := ⟨fun _ ↦ Sum.inl ⟨0, by omega⟩⟩
  have : Nonempty (∀ α : Fin j, Fin (2 * m α)) := ⟨fun α ↦ ⟨0, by have := hm α; omega⟩⟩
  have hbip : (repCube i (2 * r) □ repCycle j m).IsBipartite :=
    isBipartite_boxProd_iff.mpr ⟨isBipartite_repCube i (2 * r), isBipartite_repCycle j m⟩
  have hgen := (graphGenus_eq_of_hasQuadEmbedding hbip
    (hasQuadEmbedding_repCube_boxProd_repCycle i r j m hi hr hj hm)).1
  rw [card_vert_repCube_boxProd_repCycle, card_edgeFinset_repCube_boxProd_repCycle i r j m hm]
    at hgen
  have hir : 2 ≤ j + i * r := by
    have : 1 ≤ i * r := Nat.mul_pos hi hr
    omega
  have hpow : 2 ^ (2 * i + j) = 4 * 2 ^ (2 * i + j - 2) := by
    have hsplit : 2 * i + j = (2 * i + j - 2) + 2 := by omega
    conv_lhs => rw [hsplit, pow_add]
    ring
  have hnat : 4 * (1 + (∏ α, m α) * 2 ^ (2 * i + j - 2) * r ^ i * (j + i * r - 2)) +
      2 * (r ^ i * 2 ^ (2 * i + j) * ∏ α, m α) =
      4 + r ^ i * 2 ^ (2 * i + j) * (∏ α, m α) * (j + i * r) := by
    rw [hpow]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hir
    have hsub : j + i * r - 2 = t := by omega
    rw [hsub, ht]
    ring
  exact Nat.mul_left_cancel (by decide : 0 < 4) (Nat.add_right_cancel (hgen.trans hnat.symm))

/-- For `1 ≤ r`, `1 ≤ j`, and `∀ α, 2 ≤ m α`, the minimum orientable genus of
`repCycle j m □ completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))` is
`1 + r * 2 ^ j * (∏ α : Fin j, m α) * (j + r - 2)`. -/
theorem graphGenus_repCycle_boxProd_completeBipartiteGraph (r j : ℕ) (m : Fin j → ℕ)
    (hr : 1 ≤ r) (hj : 1 ≤ j) (hm : ∀ α : Fin j, 2 ≤ m α) :
    (repCycle j m □ completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).graphGenus =
      1 + r * 2 ^ j * (∏ α : Fin j, m α) * (j + r - 2) := by
  let iso :
      (repCycle j m □ completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))) ≃g
        (repCube 1 (2 * r) □ repCycle j m) :=
    (boxProdComm _ _).trans (boxProdIsoLeft (repCycle j m) (boxPowerOneIso _).symm)
  rw [iso.graphGenus_eq, graphGenus_repCube_boxProd_repCycle 1 r j m le_rfl hr hj hm]
  have hpow : 2 * 1 + j - 2 = j := by omega
  rw [hpow, pow_one, one_mul]
  ring

end MainResults

end Papers.arxiv_2405_05368
