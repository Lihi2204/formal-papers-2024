module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marietta Galea, John Baptist Gauci, "The
   minimum orientable genus of the repeated Cartesian product of graphs", arXiv:2405.05368,
   https://arxiv.org/abs/2405.05368v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05368.CubeCycleGenus

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Genus of the Cartesian Product of the $2r$-Cube with Paths

Formalizes Section 4 of Marietta Galea and John Baptist Gauci, *"The minimum orientable genus of
the repeated Cartesian product of graphs"* (`arXiv:2405.05368v1`, `GaleaGauci-final-arxiv.tex`):

1. **Even-path handle-link step** (`exists_quadRotation_boxProd_pathGraph`, corresponding to
   Figure `\ref{fig:thm2}` and L350–369): extends any quadrilateral embedding of a finite bipartite
   graph carrying two disjoint vertex-exact face sets to `G □ pathGraph (2 * s)` for all `1 ≤ s`
   (including `s = 1`), preserving quadrilateral faces and producing two new disjoint vertex-exact
   face sets from opposite halves of `s` alternating handle links.
2. **Genus of $Q_i^{(2r)} \square P_{2s}$** (`graphGenus_repCube_boxProd_pathGraph`,
   `graphGenus_repCube_boxProd_pathGraph_rat`, `hasQuadEmbedding_repCube_boxProd_pathGraph`):
   establishes the quadrilateral embedding, face count, and exact orientable genus for all
   `1 ≤ i`, `1 ≤ r`, and `1 ≤ s` under standard Lean axioms.
3. **Genus of $Q_i^{(2r)} \square H_j$** (`exists_quadRotation_repCube_boxProd_repEvenPath`,
   `hasQuadEmbedding_repCube_boxProd_repEvenPath`, `graphGenus_repCube_boxProd_repEvenPath`):
   proves the inductive quadrilateral embedding and vertex-exact face-set invariant `P(j)` and
   derives the exact orientable genus of `repCube i (2 * r) □ repEvenPath j m` for all `1 ≤ i`,
   `1 ≤ r`, `1 ≤ j`, and `∀ α, 1 ≤ m α` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_05368.exists_quadRotation_boxProd_pathGraph`: general even-path
  handle-link splice step preserving quadrilateral embeddings and two disjoint vertex-exact
  covers for all `1 ≤ s`.
* `Papers.arxiv_2405_05368.exists_quadRotation_repCube_boxProd_pathGraph`,
  `Papers.arxiv_2405_05368.hasQuadEmbedding_repCube_boxProd_pathGraph`,
  `Papers.arxiv_2405_05368.graphGenus_repCube_boxProd_pathGraph`,
  `Papers.arxiv_2405_05368.graphGenus_repCube_boxProd_pathGraph_rat`: quadrilateral embedding,
  face count, and genus of `repCube i (2 * r) □ pathGraph (2 * s)` (`1 ≤ i`, `1 ≤ r`, `1 ≤ s`).
* `Papers.arxiv_2405_05368.exists_quadRotation_repCube_boxProd_repEvenPath`,
  `Papers.arxiv_2405_05368.hasQuadEmbedding_repCube_boxProd_repEvenPath`,
  `Papers.arxiv_2405_05368.graphGenus_repCube_boxProd_repEvenPath`: inductive quadrilateral
  embedding, face count, vertex-exact covers, and genus of `repCube i (2 * r) □ repEvenPath j m`
  (`1 ≤ i`, `1 ≤ r`, `1 ≤ j`, `∀ α, 1 ≤ m α`).

## Source correspondence (`arXiv:2405.05368v1`, `GaleaGauci-final-arxiv.tex`)

* Section 4 (L320–330), Lemma `\label{cor:genusRepK2r2rP2s}`:
  `exists_quadRotation_repCube_boxProd_pathGraph`, `hasQuadEmbedding_repCube_boxProd_pathGraph`,
  `graphGenus_repCube_boxProd_pathGraph`, `graphGenus_repCube_boxProd_pathGraph_rat`.
* Section 4 (L334–378, Figure `\ref{fig:thm2}`), Theorem `\label{thm:mainResult2}`:
  `exists_quadRotation_boxProd_pathGraph`, `exists_quadRotation_repCube_boxProd_repEvenPath`,
  `hasQuadEmbedding_repCube_boxProd_repEvenPath`, `graphGenus_repCube_boxProd_repEvenPath`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_05368

open SimpleGraph Equiv Equiv.Perm

/-! ### 1. Graph Isomorphism Helpers -/

section IsoHelpers

private def boxProdIsoRight {V W₁ W₂ : Type*} (G : SimpleGraph V) {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) : (G □ H₁) ≃g (G □ H₂) where
  toFun p := (p.1, e p.2)
  invFun p := (p.1, e.symm p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, boxProd_adj, e.map_adj_iff, EmbeddingLike.apply_eq_iff_eq]

private def repEvenPathOneIso (m : Fin 1 → ℕ) : repEvenPath 1 m ≃g pathGraph (2 * m 0) where
  toFun x := x 0
  invFun v α := ⟨v.val, by rw [Fin.eq_zero α]; exact v.isLt⟩
  left_inv x := funext fun α ↦ Fin.ext (by rw [Fin.eq_zero α])
  right_inv _ := Fin.ext rfl
  map_rel_iff' {x y} := by
    rw [repEvenPath_adj]
    constructor
    · intro h
      refine ⟨0, h, fun β hβ ↦ False.elim (hβ (Fin.eq_zero β))⟩
    · rintro ⟨α, hα, _⟩
      rwa [Fin.eq_zero α] at hα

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

/-! ### 2. General Even-Path Handle-Link Step (`G □ pathGraph (2 * s)`, `1 ≤ s`) -/

section EvenPathStep

private lemma path_linkFaces_disjoint {V : Type*} {G : SimpleGraph V} {ρ : Perm G.Dart}
    {m : ℕ} {S₀ S₁ : Finset (RotationFace G ρ)} (h01 : Disjoint S₀ S₁)
    {e₁ e₂ : (pathGraph m).Dart} (hfst : e₁.fst = e₂.fst) (hne : e₁ ≠ e₂) :
    Disjoint (if (min e₁.fst.val e₁.snd.val) % 2 = 0 then S₀ else S₁)
      (if (min e₂.fst.val e₂.snd.val) % 2 = 0 then S₀ else S₁) := by
  have hsnd : e₁.snd.val ≠ e₂.snd.val := fun h ↦ hne (Dart.ext _ _ (Prod.ext hfst (Fin.ext h)))
  have h1 := pathGraph_adj.mp e₁.adj
  have h2 := pathGraph_adj.mp e₂.adj
  rw [hfst] at h1
  have hpar : ¬ (((min e₁.fst.val e₁.snd.val) % 2 = 0) ↔
      ((min e₂.fst.val e₂.snd.val) % 2 = 0)) := by
    rw [hfst]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      [omega; (rw [Nat.min_eq_left (by omega), Nat.min_eq_right (by omega)]; omega);
       (rw [Nat.min_eq_right (by omega), Nat.min_eq_left (by omega)]; omega); omega]
  split_ifs with ha hb hc
  · exact (hpar (iff_of_true ha hb)).elim
  · exact h01
  · exact h01.symm
  · exact (hpar (iff_of_false ha hc)).elim

/-- Given a finite bipartite graph `G` with a quadrilateral rotation system `ρ` and two disjoint
vertex-exact face sets `S₀, S₁`, and any `s ≥ 1`, the Cartesian product `G □ pathGraph (2 * s)`
admits a quadrilateral rotation system `ρ'` with two disjoint vertex-exact face sets `S₀', S₁'`. -/
theorem exists_quadRotation_boxProd_pathGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hbip : G.IsBipartite) (hquad : IsQuadRotation G ρ)
    {S₀ S₁ : Finset (RotationFace G ρ)}
    (hS₀ : VertexExactFaces G ρ S₀) (hS₁ : VertexExactFaces G ρ S₁) (hdisj : Disjoint S₀ S₁)
    {s : ℕ} (hs : 1 ≤ s) [DecidableRel (G □ pathGraph (2 * s)).Adj] :
    ∃ (ρ' : Perm (G □ pathGraph (2 * s)).Dart)
      (S₀' S₁' : Finset (RotationFace (G □ pathGraph (2 * s)) ρ')),
      IsQuadRotation (G □ pathGraph (2 * s)) ρ' ∧
      VertexExactFaces (G □ pathGraph (2 * s)) ρ' S₀' ∧
      VertexExactFaces (G □ pathGraph (2 * s)) ρ' S₁' ∧
      Disjoint S₀' S₁' := by
  have : NeZero s := ⟨by omega⟩
  let col : Fin (2 * s) → Bool := fun w ↦ decide (w.val % 2 = 1)
  have hcol : ∀ {w₁ w₂}, (pathGraph (2 * s)).Adj w₁ w₂ → col w₁ ≠ col w₂ := by
    intro w₁ w₂ hw
    rcases pathGraph_adj.mp hw with h | h <;> dsimp only [col] <;>
      by_cases hp : w₁.val % 2 = 1 <;> simp [hp] <;> omega
  let linkFaces : (pathGraph (2 * s)).Dart → Finset (RotationFace G ρ) :=
    fun e ↦ if (min e.fst.val e.snd.val) % 2 = 0 then S₀ else S₁
  have hsymm : ∀ e : (pathGraph (2 * s)).Dart, linkFaces e.symm = linkFaces e := fun e ↦ by
    dsimp only [linkFaces]
    change (if (min e.snd.val e.fst.val) % 2 = 0 then S₀ else S₁) = _
    rw [Nat.min_comm]
  have hdisj_lf : ∀ e₁ e₂ : (pathGraph (2 * s)).Dart,
      e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (linkFaces e₁) (linkFaces e₂) :=
    fun _ _ hfst hne ↦ path_linkFaces_disjoint hdisj hfst hne
  have hexact_lf : ∀ e : (pathGraph (2 * s)).Dart, VertexExactFaces G ρ (linkFaces e) :=
    fun e ↦ by dsimp only [linkFaces]; split_ifs <;> assumption
  let ρ' := linkSpliceRot ρ col linkFaces hdisj_lf hexact_lf
  have hquad' : IsQuadRotation (G □ pathGraph (2 * s)) ρ' :=
    isQuadRotation_linkSpliceRot col hcol linkFaces hsymm hdisj_lf hexact_lf hquad
  let cG : G.Coloring (Fin 2) := hbip.some
  let evenDart (k : Fin s) : (pathGraph (2 * s)).Dart :=
    ⟨(evenFin k, oddFin k), pathGraph_adj.mpr (Or.inl rfl)⟩
  let E_match : Finset (pathGraph (2 * s)).Dart := Finset.univ.image evenDart
  have hE_col : ∀ e ∈ E_match, col e.fst = false := fun e he ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
    simp [col, evenDart, val_evenFin]
  have hE_disj : ∀ e₁ ∈ E_match, ∀ e₂ ∈ E_match, e₁ ≠ e₂ →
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
      (∃ e ∈ E_match, w = e.fst ∨ w = e.snd) ∨ w ∈ (∅ : Finset (Fin (2 * s))) := fun w ↦ by
    rcases eq_evenFin_or_oddFin w with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inl ⟨evenDart k, Finset.mem_image_of_mem _ (Finset.mem_univ k), Or.inl rfl⟩
    · exact Or.inl ⟨evenDart k, Finset.mem_image_of_mem _ (Finset.mem_univ k), Or.inr rfl⟩
  let S₀' : Finset (RotationFace (G □ pathGraph (2 * s)) ρ') :=
    E_match.attach.biUnion fun e ↦
      edgeHalfFaces col ρ linkFaces hdisj_lf hexact_lf e.1 (hE_col e.1 e.2) cG false
  let S₁' : Finset (RotationFace (G □ pathGraph (2 * s)) ρ') :=
    E_match.attach.biUnion fun e ↦
      edgeHalfFaces col ρ linkFaces hdisj_lf hexact_lf e.1 (hE_col e.1 e.2) cG true
  have hS₀' : VertexExactFaces (G □ pathGraph (2 * s)) ρ' S₀' := by
    have h := vertexExactFaces_biUnion_edgeHalf_copyUntouched col hquad.isGraphRotation hcol
      linkFaces hsymm hdisj_lf hexact_lf E_match hE_col hE_disj cG (fun _ ↦ false) ∅
      (fun _ _ ↦ ⟨Finset.notMem_empty _, Finset.notMem_empty _⟩) (fun _ ↦ ∅)
      (fun _ hw ↦ (Finset.notMem_empty _ hw).elim)
      (fun _ hw ↦ (Finset.notMem_empty _ hw).elim) hcover
    simpa [S₀', ρ'] using h
  have hS₁' : VertexExactFaces (G □ pathGraph (2 * s)) ρ' S₁' := by
    have h := vertexExactFaces_biUnion_edgeHalf_copyUntouched col hquad.isGraphRotation hcol
      linkFaces hsymm hdisj_lf hexact_lf E_match hE_col hE_disj cG (fun _ ↦ true) ∅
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

end EvenPathStep

/-! ### 3. Genus Theorems for `Q_i^{(2r)} □ P_{2s}` and `Q_i^{(2r)} □ H_j` -/

section MainResults

private lemma card_vert_repCube_boxProd_pathGraph (i r s : ℕ) :
    Fintype.card ((Fin i → Fin (2 * r) ⊕ Fin (2 * r)) × Fin (2 * s)) =
      2 * 2 ^ (2 * i) * s * r ^ i := by
  rw [Fintype.card_prod, card_vert_repCube, Fintype.card_fin]
  ring

private lemma card_edgeFinset_repCube_boxProd_pathGraph (i r s : ℕ) (hs : 1 ≤ s)
    [DecidableRel (repCube i (2 * r) □ pathGraph (2 * s)).Adj] :
    (repCube i (2 * r) □ pathGraph (2 * s)).edgeFinset.card =
      2 ^ (2 * i) * r ^ i * (2 * s * i * r + 2 * s - 1) := by
  rw [card_edgeFinset_boxProd, card_edgeFinset_repCube, card_vert_repCube,
    card_edgeFinset_pathGraph (by omega), Fintype.card_fin]
  obtain ⟨t, ht⟩ : ∃ t, 2 * s = t + 1 := ⟨2 * s - 1, by omega⟩
  rw [ht, Nat.add_sub_cancel, show (t + 1) * i * r + (t + 1) - 1 = (t + 1) * i * r + t by omega]
  ring

private lemma nonempty_dart_repCube_boxProd_pathGraph (i r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Nonempty (repCube i (2 * r) □ pathGraph (2 * s)).Dart := by
  let x : Fin i → Fin (2 * r) ⊕ Fin (2 * r) := fun _ ↦ Sum.inl ⟨0, by omega⟩
  have hadj : (pathGraph (2 * s)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    pathGraph_adj.mpr (Or.inl rfl)
  exact ⟨⟨((x, ⟨0, by omega⟩), (x, ⟨1, by omega⟩)), boxProd_adj_right.mpr hadj⟩⟩

/-- Quadrilateral rotation system, face count, and two disjoint vertex-exact face sets for
`repCube i (2 * r) □ pathGraph (2 * s)` (`1 ≤ i`, `1 ≤ r`, `1 ≤ s`). -/
theorem exists_quadRotation_repCube_boxProd_pathGraph (i r s : ℕ) (hi : 1 ≤ i) (hr : 1 ≤ r)
    (hs : 1 ≤ s) [DecidableRel (repCube i (2 * r) □ pathGraph (2 * s)).Adj] :
    ∃ (ρ : Perm (repCube i (2 * r) □ pathGraph (2 * s)).Dart)
      (S₀ S₁ : Finset (RotationFace (repCube i (2 * r) □ pathGraph (2 * s)) ρ)),
      IsQuadRotation (repCube i (2 * r) □ pathGraph (2 * s)) ρ ∧
      Fintype.card (RotationFace (repCube i (2 * r) □ pathGraph (2 * s)) ρ) =
        2 ^ (2 * i - 1) * r ^ i * (2 * s * i * r + 2 * s - 1) ∧
      VertexExactFaces (repCube i (2 * r) □ pathGraph (2 * s)) ρ S₀ ∧
      VertexExactFaces (repCube i (2 * r) □ pathGraph (2 * s)) ρ S₁ ∧
      Disjoint S₀ S₁ := by
  have hne01 : (⟨0, by omega⟩ : Fin (2 * r)) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  obtain ⟨ρ, S₀, S₁, hquad, hS₀, hS₁, hdisj⟩ := exists_quadRotation_boxProd_pathGraph
    (isBipartite_repCube i (2 * r)) (isQuadRotation_repCubeEvenRot i r hi hr)
    (vertexExactFaces_repCubeEvenPart i r hi hr ⟨0, by omega⟩)
    (vertexExactFaces_repCubeEvenPart i r hi hr ⟨1, by omega⟩)
    (disjoint_repCubeEvenPart i r hi hr hne01) hs
  have h4F := two_mul_card_edgeFinset_eq_four_mul_card_rotationFace_of_isQuadRotation hquad
  rw [card_edgeFinset_repCube_boxProd_pathGraph i r s hs] at h4F
  have hpow : 2 ^ (2 * i) = 2 * 2 ^ (2 * i - 1) := by
    have hsplit : 2 * i = (2 * i - 1) + 1 := by omega
    conv_lhs => rw [hsplit, pow_succ]
    ring
  have hF4 : 4 * Fintype.card (RotationFace (repCube i (2 * r) □ pathGraph (2 * s)) ρ) =
      4 * (2 ^ (2 * i - 1) * r ^ i * (2 * s * i * r + 2 * s - 1)) := by
    rw [← h4F, hpow]
    ring
  exact ⟨ρ, S₀, S₁, hquad, Nat.mul_left_cancel (by decide) hF4, hS₀, hS₁, hdisj⟩

/-- Every Cartesian product `repCube i (2 * r) □ pathGraph (2 * s)` (`1 ≤ i`, `1 ≤ r`, `1 ≤ s`)
admits an orientable 2-cell quadrilateral embedding. -/
theorem hasQuadEmbedding_repCube_boxProd_pathGraph (i r s : ℕ) (hi : 1 ≤ i) (hr : 1 ≤ r)
    (hs : 1 ≤ s) [DecidableRel (repCube i (2 * r) □ pathGraph (2 * s)).Adj] :
    HasQuadEmbedding (repCube i (2 * r) □ pathGraph (2 * s)) := by
  obtain ⟨ρ, _, _, hquad, _⟩ := exists_quadRotation_repCube_boxProd_pathGraph i r s hi hr hs
  exact ⟨(connected_repCube i (by omega)).boxProd (connected_pathGraph.mpr (by omega)),
    nonempty_dart_repCube_boxProd_pathGraph i r s hr hs, ρ, hquad⟩

/-- For `1 ≤ i`, `1 ≤ r`, and `1 ≤ s`, the minimum orientable genus of
`repCube i (2 * r) □ pathGraph (2 * s)` in `ℤ` is
`1 + 2 ^ (2 * i - 2) * r ^ i * (2 * s * (i * r - 1) - 1)`. -/
theorem graphGenus_repCube_boxProd_pathGraph (i r s : ℕ) (hi : 1 ≤ i) (hr : 1 ≤ r)
    (hs : 1 ≤ s) :
    ((repCube i (2 * r) □ pathGraph (2 * s)).graphGenus : ℤ) =
      1 + (2 : ℤ) ^ (2 * i - 2) * (r : ℤ) ^ i * (2 * (s : ℤ) * ((i : ℤ) * (r : ℤ) - 1) - 1) := by
  classical
  have : Nonempty (Fin i → Fin (2 * r) ⊕ Fin (2 * r)) := ⟨fun _ ↦ Sum.inl ⟨0, by omega⟩⟩
  have : Nonempty (Fin (2 * s)) := ⟨⟨0, by omega⟩⟩
  have hbip : (repCube i (2 * r) □ pathGraph (2 * s)).IsBipartite :=
    isBipartite_boxProd_iff.mpr ⟨isBipartite_repCube i (2 * r), isBipartite_pathGraph (2 * s)⟩
  have hgen := (graphGenus_eq_of_hasQuadEmbedding hbip
    (hasQuadEmbedding_repCube_boxProd_pathGraph i r s hi hr hs)).1
  rw [card_vert_repCube_boxProd_pathGraph, card_edgeFinset_repCube_boxProd_pathGraph i r s hs]
    at hgen
  have hpow : 2 ^ (2 * i) = 4 * 2 ^ (2 * i - 2) := by
    have hsplit : 2 * i = (2 * i - 2) + 2 := by omega
    conv_lhs => rw [hsplit, pow_add]
    ring
  rw [hpow] at hgen
  have hgenZ : (4 : ℤ) * ((repCube i (2 * r) □ pathGraph (2 * s)).graphGenus : ℤ) +
      2 * ((2 : ℤ) * (4 * (2 : ℤ) ^ (2 * i - 2)) * (s : ℤ) * (r : ℤ) ^ i) =
      4 + 4 * (2 : ℤ) ^ (2 * i - 2) * (r : ℤ) ^ i *
        ((2 * s * i * r + 2 * s - 1 : ℕ) : ℤ) := by
    exact_mod_cast hgen
  have hsub : ((2 * s * i * r + 2 * s - 1 : ℕ) : ℤ) =
      2 * (s : ℤ) * (i : ℤ) * (r : ℤ) + 2 * (s : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hsub] at hgenZ
  linarith

/-- Rational corollary of `graphGenus_repCube_boxProd_pathGraph` for `1 ≤ i`, `1 ≤ r`, `1 ≤ s`. -/
theorem graphGenus_repCube_boxProd_pathGraph_rat (i r s : ℕ) (hi : 1 ≤ i) (hr : 1 ≤ r)
    (hs : 1 ≤ s) :
    ((repCube i (2 * r) □ pathGraph (2 * s)).graphGenus : ℚ) =
      1 + (2 : ℚ) ^ (2 * i - 2) * (r : ℚ) ^ i * (2 * (s : ℚ) * ((i : ℚ) * (r : ℚ) - 1) - 1) := by
  have hz := graphGenus_repCube_boxProd_pathGraph i r s hi hr hs
  have hq : (((repCube i (2 * r) □ pathGraph (2 * s)).graphGenus : ℤ) : ℚ) =
      ((1 + (2 : ℤ) ^ (2 * i - 2) * (r : ℤ) ^ i *
        (2 * (s : ℤ) * ((i : ℤ) * (r : ℤ) - 1) - 1) : ℤ) : ℚ) :=
    congrArg Int.cast hz
  push_cast at hq
  exact hq

private lemma exists_quadRotation_repCube_boxProd_repEvenPath_aux (i r : ℕ) (hi : 1 ≤ i)
    (hr : 1 ≤ r) :
    ∀ (k : ℕ) (m : Fin (k + 1) → ℕ), (∀ α : Fin (k + 1), 1 ≤ m α) →
      ∀ [DecidableRel (repCube i (2 * r) □ repEvenPath (k + 1) m).Adj],
      ∃ (ρ : Perm (repCube i (2 * r) □ repEvenPath (k + 1) m).Dart)
        (S₀ S₁ : Finset (RotationFace (repCube i (2 * r) □ repEvenPath (k + 1) m) ρ)),
        IsQuadRotation (repCube i (2 * r) □ repEvenPath (k + 1) m) ρ ∧
        VertexExactFaces (repCube i (2 * r) □ repEvenPath (k + 1) m) ρ S₀ ∧
        VertexExactFaces (repCube i (2 * r) □ repEvenPath (k + 1) m) ρ S₁ ∧
        Disjoint S₀ S₁ := by
  intro k
  induction k with
  | zero =>
    intro m hm inst
    let G := repCube i (2 * r) □ pathGraph (2 * m 0)
    let instG : DecidableRel G.Adj := fun x y ↦
      inferInstanceAs (Decidable ((repCube i (2 * r)).Adj x.1 y.1 ∧ x.2 = y.2 ∨
        (pathGraph (2 * m 0)).Adj x.2 y.2 ∧ x.1 = y.1))
    obtain ⟨ρ₀, S₀, S₁, hquad₀, _, hS₀, hS₁, hdisj₀⟩ :=
      @exists_quadRotation_repCube_boxProd_pathGraph i r (m 0) hi hr (hm 0) instG
    let iso : G ≃g (repCube i (2 * r) □ repEvenPath 1 m) :=
      boxProdIsoRight (repCube i (2 * r)) (repEvenPathOneIso m).symm
    exact @exists_quadRotation_of_iso _ _ _ _ _ _ G (repCube i (2 * r) □ repEvenPath 1 m) instG inst
      iso ρ₀ S₀ S₁ hquad₀ hS₀ hS₁ hdisj₀
  | succ k ih =>
    intro m hm inst
    let m' := Fin.init m
    have hm' : ∀ α : Fin (k + 1), 1 ≤ m' α := fun α ↦ hm α.castSucc
    let G' := repCube i (2 * r) □ repEvenPath (k + 1) m'
    let instG' : DecidableRel G'.Adj := fun x y ↦
      inferInstanceAs (Decidable ((repCube i (2 * r)).Adj x.1 y.1 ∧ x.2 = y.2 ∨
        (repEvenPath (k + 1) m').Adj x.2 y.2 ∧ x.1 = y.1))
    obtain ⟨ρ', S₀', S₁', hquad', hS₀', hS₁', hdisj'⟩ := @ih m' hm' instG'
    have hbip' : G'.IsBipartite := by
      have : Nonempty (Fin i → Fin (2 * r) ⊕ Fin (2 * r)) := ⟨fun _ ↦ Sum.inl ⟨0, by omega⟩⟩
      have : Nonempty (∀ α : Fin (k + 1), Fin (2 * m' α)) :=
        ⟨fun α ↦ ⟨0, by have := hm' α; omega⟩⟩
      exact isBipartite_boxProd_iff.mpr
        ⟨isBipartite_repCube i (2 * r), isBipartite_repEvenPath (k + 1) m'⟩
    let sLast := m (Fin.last (k + 1))
    let instG'P : DecidableRel (G' □ pathGraph (2 * sLast)).Adj := fun x y ↦
      inferInstanceAs (Decidable (G'.Adj x.1 y.1 ∧ x.2 = y.2 ∨
        (pathGraph (2 * sLast)).Adj x.2 y.2 ∧ x.1 = y.1))
    obtain ⟨ρ'', S₀'', S₁'', hquad'', hS₀'', hS₁'', hdisj''⟩ :=
      @exists_quadRotation_boxProd_pathGraph _ _ _ G' instG' ρ' hbip' hquad' S₀' S₁'
        hS₀' hS₁' hdisj' sLast (hm (Fin.last (k + 1))) instG'P
    let iso : (G' □ pathGraph (2 * sLast)) ≃g (repCube i (2 * r) □ repEvenPath (k + 2) m) :=
      (boxProdAssoc (repCube i (2 * r)) (repEvenPath (k + 1) m') (pathGraph (2 * sLast))).trans
        (boxProdIsoRight (repCube i (2 * r)) (repEvenPathSuccIso (k + 1) m).symm)
    exact @exists_quadRotation_of_iso _ _ _ _ _ _ (G' □ pathGraph (2 * sLast))
      (repCube i (2 * r) □ repEvenPath (k + 2) m) instG'P inst iso ρ'' S₀'' S₁''
      hquad'' hS₀'' hS₁'' hdisj''

private lemma card_vert_repCube_boxProd_repEvenPath (i r j : ℕ) (m : Fin j → ℕ) :
    Fintype.card ((Fin i → Fin (2 * r) ⊕ Fin (2 * r)) × (∀ α : Fin j, Fin (2 * m α))) =
      r ^ i * 2 ^ (2 * i + j) * ∏ α : Fin j, m α := by
  rw [Fintype.card_prod, card_vert_repCube, card_vert_repEvenPath, pow_add]
  ring

private lemma card_edgeFinset_repCube_boxProd_repEvenPath_rat (i r j : ℕ) (m : Fin j → ℕ)
    (hj : 1 ≤ j) (hm : ∀ α : Fin j, 1 ≤ m α)
    [DecidableRel (repCube i (2 * r) □ repEvenPath j m).Adj] :
    ((repCube i (2 * r) □ repEvenPath j m).edgeFinset.card : ℚ) =
      (2 : ℚ) ^ (2 * i + j - 1) * (r : ℚ) ^ i * (∏ α : Fin j, (m α : ℚ)) *
        (2 * (j : ℚ) + 2 * (i : ℚ) * (r : ℚ) - ∑ α : Fin j, (1 : ℚ) / (m α : ℚ)) := by
  have hcard : ((repCube i (2 * r) □ repEvenPath j m).edgeFinset.card : ℚ) =
      ((repCube i (2 * r)).edgeFinset.card : ℚ) *
        (Fintype.card (∀ α : Fin j, Fin (2 * m α)) : ℚ) +
      (Fintype.card (Fin i → Fin (2 * r) ⊕ Fin (2 * r)) : ℚ) *
        ((repEvenPath j m).edgeFinset.card : ℚ) := by
    exact_mod_cast card_edgeFinset_boxProd (repCube i (2 * r)) (repEvenPath j m)
  rw [hcard, card_edgeFinset_repCube, card_vert_repEvenPath, card_vert_repCube,
    card_edgeFinset_repEvenPath_rat j m hm]
  push_cast
  have hpow : (2 : ℚ) ^ (2 * i) * (2 : ℚ) ^ j = 2 * (2 : ℚ) ^ (2 * i + j - 1) := by
    rw [← pow_add]
    conv_lhs => rw [show 2 * i + j = (2 * i + j - 1) + 1 by omega, pow_succ]
    ring
  calc
    (i : ℚ) * (2 : ℚ) ^ (2 * i) * (r : ℚ) ^ (i + 1) *
        ((2 : ℚ) ^ j * ∏ α : Fin j, (m α : ℚ)) +
        (2 : ℚ) ^ (2 * i) * (r : ℚ) ^ i *
          ((2 : ℚ) ^ j * (∏ α : Fin j, (m α : ℚ)) *
            ((j : ℚ) - (1 / 2 : ℚ) * ∑ α : Fin j, (1 : ℚ) / (m α : ℚ)))
      = ((2 : ℚ) ^ (2 * i) * (2 : ℚ) ^ j) * (r : ℚ) ^ i * (∏ α : Fin j, (m α : ℚ)) *
          ((i : ℚ) * (r : ℚ) + (j : ℚ) - (1 / 2 : ℚ) * ∑ α : Fin j, (1 : ℚ) / (m α : ℚ)) := by
        ring
    _ = (2 : ℚ) ^ (2 * i + j - 1) * (r : ℚ) ^ i * (∏ α : Fin j, (m α : ℚ)) *
          (2 * (j : ℚ) + 2 * (i : ℚ) * (r : ℚ) - ∑ α : Fin j, (1 : ℚ) / (m α : ℚ)) := by
        rw [hpow]
        ring

/-- Inductive quadrilateral embedding statement for `repCube i (2 * r) □ repEvenPath j m`
(`1 ≤ i`, `1 ≤ r`, `1 ≤ j`, `∀ α, 1 ≤ m α`): yields a quadrilateral rotation system with
`2 ^ (2 * i + j - 2) * r ^ i * (∏ α, m α) * (2 * j + 2 * i * r - ∑ α, 1 / m α)` faces and two
disjoint vertex-exact face sets of cardinality `r ^ i * 2 ^ (2 * i + j - 2) * (∏ α, m α)` each. -/
theorem exists_quadRotation_repCube_boxProd_repEvenPath (i r j : ℕ) (m : Fin j → ℕ)
    (hi : 1 ≤ i) (hr : 1 ≤ r) (hj : 1 ≤ j) (hm : ∀ α : Fin j, 1 ≤ m α)
    [DecidableRel (repCube i (2 * r) □ repEvenPath j m).Adj] :
    ∃ (ρ : Perm (repCube i (2 * r) □ repEvenPath j m).Dart)
      (S₀ S₁ : Finset (RotationFace (repCube i (2 * r) □ repEvenPath j m) ρ)),
      IsQuadRotation (repCube i (2 * r) □ repEvenPath j m) ρ ∧
      (Fintype.card (RotationFace (repCube i (2 * r) □ repEvenPath j m) ρ) : ℚ) =
        (2 : ℚ) ^ (2 * i + j - 2) * (r : ℚ) ^ i * (∏ α : Fin j, (m α : ℚ)) *
          (2 * (j : ℚ) + 2 * (i : ℚ) * (r : ℚ) - ∑ α : Fin j, (1 : ℚ) / (m α : ℚ)) ∧
      VertexExactFaces (repCube i (2 * r) □ repEvenPath j m) ρ S₀ ∧
      VertexExactFaces (repCube i (2 * r) □ repEvenPath j m) ρ S₁ ∧
      Disjoint S₀ S₁ ∧
      S₀.card = r ^ i * 2 ^ (2 * i + j - 2) * ∏ α : Fin j, m α ∧
      S₁.card = r ^ i * 2 ^ (2 * i + j - 2) * ∏ α : Fin j, m α := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨ρ, S₀, S₁, hquad, hS₀, hS₁, hdisj⟩ :=
    exists_quadRotation_repCube_boxProd_repEvenPath_aux i r hi hr k m hm
  have h4F := two_mul_card_edgeFinset_eq_four_mul_card_rotationFace_of_isQuadRotation hquad
  have h4FQ : (2 : ℚ) * ((repCube i (2 * r) □ repEvenPath (k + 1) m).edgeFinset.card : ℚ) =
      4 * (Fintype.card (RotationFace (repCube i (2 * r) □ repEvenPath (k + 1) m) ρ) : ℚ) := by
    exact_mod_cast h4F
  rw [card_edgeFinset_repCube_boxProd_repEvenPath_rat i r (k + 1) m (by omega) hm] at h4FQ
  have hpow1 : (2 : ℚ) ^ (2 * i + (k + 1) - 1) = 2 * (2 : ℚ) ^ (2 * i + (k + 1) - 2) := by
    have hsplit : 2 * i + (k + 1) - 1 = (2 * i + (k + 1) - 2) + 1 := by omega
    conv_lhs => rw [hsplit, pow_succ]
    ring
  have hF : (Fintype.card (RotationFace (repCube i (2 * r) □ repEvenPath (k + 1) m) ρ) : ℚ) =
      (2 : ℚ) ^ (2 * i + (k + 1) - 2) * (r : ℚ) ^ i * (∏ α : Fin (k + 1), (m α : ℚ)) *
        (2 * ((k + 1 : ℕ) : ℚ) + 2 * (i : ℚ) * (r : ℚ) -
          ∑ α : Fin (k + 1), (1 : ℚ) / (m α : ℚ)) := by
    rw [hpow1] at h4FQ
    linarith
  have hpow2 : 2 ^ (2 * i + (k + 1)) = 4 * 2 ^ (2 * i + (k + 1) - 2) := by
    have hsplit : 2 * i + (k + 1) = (2 * i + (k + 1) - 2) + 2 := by omega
    conv_lhs => rw [hsplit, pow_add]
    ring
  have hV0 := hS₀.quad_degree (fun f _ ↦ hquad.faceDegree_eq_four f)
  have hV1 := hS₁.quad_degree (fun f _ ↦ hquad.faceDegree_eq_four f)
  rw [card_vert_repCube_boxProd_repEvenPath, hpow2] at hV0 hV1
  have hS0_4 : 4 * S₀.card = 4 * (r ^ i * 2 ^ (2 * i + (k + 1) - 2) * ∏ α, m α) := by
    rw [hV0]; ring
  have hS1_4 : 4 * S₁.card = 4 * (r ^ i * 2 ^ (2 * i + (k + 1) - 2) * ∏ α, m α) := by
    rw [hV1]; ring
  exact ⟨ρ, S₀, S₁, hquad, hF, hS₀, hS₁, hdisj,
    Nat.mul_left_cancel (by decide) hS0_4, Nat.mul_left_cancel (by decide) hS1_4⟩

/-- Every Cartesian product `repCube i (2 * r) □ repEvenPath j m` (`1 ≤ i`, `1 ≤ r`, `1 ≤ j`,
`∀ α, 1 ≤ m α`) admits an orientable 2-cell quadrilateral embedding. -/
theorem hasQuadEmbedding_repCube_boxProd_repEvenPath (i r j : ℕ) (m : Fin j → ℕ)
    (hi : 1 ≤ i) (hr : 1 ≤ r) (hj : 1 ≤ j) (hm : ∀ α : Fin j, 1 ≤ m α)
    [DecidableRel (repCube i (2 * r) □ repEvenPath j m).Adj] :
    HasQuadEmbedding (repCube i (2 * r) □ repEvenPath j m) := by
  obtain ⟨ρ, _, _, hquad, _⟩ :=
    exists_quadRotation_repCube_boxProd_repEvenPath i r j m hi hr hj hm
  have hconn : (repCube i (2 * r) □ repEvenPath j m).Connected :=
    (connected_repCube i (by omega)).boxProd (connected_repEvenPath hm)
  let x : Fin i → Fin (2 * r) ⊕ Fin (2 * r) := fun _ ↦ Sum.inl ⟨0, by omega⟩
  let y : Fin i → Fin (2 * r) ⊕ Fin (2 * r) :=
    Function.update x ⟨0, hi⟩ (Sum.inr ⟨0, by omega⟩)
  let z : ∀ α : Fin j, Fin (2 * m α) := fun α ↦ ⟨0, by have := hm α; omega⟩
  have hadj : (repCube i (2 * r)).Adj x y := by
    refine ⟨⟨0, hi⟩, ?_, fun β hβ ↦ by simp [y, Function.update_of_ne hβ]⟩
    simp [x, y]
  exact ⟨hconn, ⟨⟨((x, z), (y, z)), boxProd_adj_left.mpr hadj⟩⟩, ρ, hquad⟩

/-- For `1 ≤ i`, `1 ≤ r`, `1 ≤ j`, and `∀ α, 1 ≤ m α`, the minimum orientable genus of
`repCube i (2 * r) □ repEvenPath j m` in `ℚ` is
`1 + 2 ^ (2 * i + j - 3) * r ^ i * (∏ α, m α) * (2 * i * r + 2 * j - (∑ α, 1 / m α) - 4)`. -/
theorem graphGenus_repCube_boxProd_repEvenPath (i r j : ℕ) (m : Fin j → ℕ)
    (hi : 1 ≤ i) (hr : 1 ≤ r) (hj : 1 ≤ j) (hm : ∀ α : Fin j, 1 ≤ m α) :
    ((repCube i (2 * r) □ repEvenPath j m).graphGenus : ℚ) =
      1 + (2 : ℚ) ^ (2 * i + j - 3) * (r : ℚ) ^ i * (∏ α : Fin j, (m α : ℚ)) *
        (2 * (i : ℚ) * (r : ℚ) + 2 * (j : ℚ) - (∑ α : Fin j, (1 : ℚ) / (m α : ℚ)) - 4) := by
  classical
  have : Nonempty (Fin i → Fin (2 * r) ⊕ Fin (2 * r)) := ⟨fun _ ↦ Sum.inl ⟨0, by omega⟩⟩
  have : Nonempty (∀ α : Fin j, Fin (2 * m α)) := ⟨fun α ↦ ⟨0, by have := hm α; omega⟩⟩
  have hbip : (repCube i (2 * r) □ repEvenPath j m).IsBipartite :=
    isBipartite_boxProd_iff.mpr ⟨isBipartite_repCube i (2 * r), isBipartite_repEvenPath j m⟩
  have hgen := (graphGenus_eq_of_hasQuadEmbedding hbip
    (hasQuadEmbedding_repCube_boxProd_repEvenPath i r j m hi hr hj hm)).2
  rw [hgen, card_edgeFinset_repCube_boxProd_repEvenPath_rat i r j m hj hm,
    card_vert_repCube_boxProd_repEvenPath]
  push_cast
  have hpow1 : (2 : ℚ) ^ (2 * i + j - 1) = 4 * (2 : ℚ) ^ (2 * i + j - 3) := by
    conv_lhs => rw [show 2 * i + j - 1 = (2 * i + j - 3) + 2 by omega, pow_add]
    ring
  have hpow2 : (2 : ℚ) ^ (2 * i + j) = 8 * (2 : ℚ) ^ (2 * i + j - 3) := by
    conv_lhs => rw [show 2 * i + j = (2 * i + j - 3) + 3 by omega, pow_add]
    ring
  rw [hpow1, hpow2]
  ring

end MainResults

end Papers.arxiv_2405_05368
