module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xandru Mifsud, "Flip colouring of graphs II", arXiv:2401.02315, https://arxiv.org/abs/2401.02315.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2401_02315.Defs

/-!
# Edge-Coloured Graph Packings and Cayley Union Counting

Formalizes graph packings (`GraphPacking`, `GraphsPack`), inherited edge-colourings on packing
unions, Cayley graph packings (`addCayley_graphsPack`), and the closed-neighbourhood counting
formulas for disjoint inverse-closed Cayley unions (Proposition 2.3 `cayley_union_counting`,
`sections/section2.tex:67`) from Section 2.2 of `arXiv:2401.02315v3`. All declarations live
inside `namespace Papers.arxiv_2401_02315`.

## Main declarations

- **Graph packing and union edge-colouring**: `GraphPacking`, `GraphsPack`, `graphsPack_def`,
  `graphsPack_iff`, `GraphPacking.graph`, `GraphPacking.graph_def`, `GraphPacking.graph_adj`,
  `GraphPacking.labeling`, `GraphPacking.labeling_get_left`, `GraphPacking.labeling_get_right`,
  `labelDegree_graphPacking_labeling`, `addCayleyGraphPacking`,
  `addCayleyGraphPackingGraphIso`, `addCayley_graphPacking_labeling_pullback`,
  `addCayley_graphsPack`.
- **Monochromatic edge-colouring helpers**: `monochromaticLabeling`,
  `monochromaticLabeling_get`, `monochromaticLabeling_labelGraph_eq`,
  `monochromaticLabeling_labelGraph_ne`, `labelDegree_monochromaticLabeling_eq`,
  `labelDegree_monochromaticLabeling_ne`, `closedNbhdColorCount_monochromaticLabeling_ne`,
  `closedNbhdColorCount_monochromatic_of_isSumFree`, `labelDegree_monochromatic_top`,
  `closedNbhdColorCount_monochromatic_top`, `openNbhdColorCount_completeBipartiteGraph`,
  `labelDegree_monochromatic_completeBipartiteGraph`,
  `openNbhdColorCount_monochromatic_completeBipartiteGraph`,
  `closedNbhdColorCount_monochromatic_completeBipartiteGraph`.
- **Cayley union colourings (Proposition 2.3 `cayley_union_counting`)**:
  `cayleyUnionLabeling`, `cayleyUnionLabeling_labelGraph_zero`,
  `cayleyUnionLabeling_labelGraph_one`, `labelDegree_cayleyUnionLabeling_zero`,
  `labelDegree_cayleyUnionLabeling_one`, `closedNbhdColorCount_cayleyUnionLabeling_diff`,
  `closedNbhdColorCount_cayleyUnionLabeling_lt`.

## Source correspondence

Section 2.2 (`sections/section2.tex`) of `arXiv:2401.02315v3`:
- Definition 2.3 (Packing, `sections/section2.tex:55`) and Cayley graph packing: `GraphPacking`,
  `GraphsPack`, `GraphPacking.graph`, `GraphPacking.labeling`, `addCayleyGraphPackingGraphIso`,
  `addCayley_graphPacking_labeling_pullback`, `addCayley_graphsPack`.
- Proposition 2.3 (`cayley_union_counting`, `sections/section2.tex:67`): `cayleyUnionLabeling`,
  `labelDegree_cayleyUnionLabeling_zero`, `labelDegree_cayleyUnionLabeling_one`,
  `closedNbhdColorCount_cayleyUnionLabeling_diff`,
  `closedNbhdColorCount_cayleyUnionLabeling_lt`.

-/

public section

namespace Papers.arxiv_2401_02315

open _root_.SimpleGraph
open scoped Pointwise

section Helpers

private lemma set_ncard_bij_finset {α β : Type*}
    {S : Set α} {T : Set β} (f : α → β)
    (hf_mem : ∀ a ∈ S, f a ∈ T)
    (hf_inj : Set.InjOn f S)
    (hf_surj : ∀ b ∈ T, ∃ a ∈ S, f a = b) :
    S.ncard = T.ncard := by
  have himg : f '' S = T := by
    ext b
    exact ⟨fun ⟨a, ha, hab⟩ ↦ hab ▸ hf_mem a ha, fun hb ↦ hf_surj b hb⟩
  rw [← himg, hf_inj.ncard_image]

private lemma card_ordered_adj_pair_eq_two_mul_ncard_edges {V : Type*} [Finite V]
    (G : SimpleGraph V) (S : Set V) :
    {p : V × V | p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2}.ncard =
      2 * {e ∈ G.edgeSet | ∀ u ∈ e, u ∈ S}.ncard := by
  classical
  have hft : Fintype V := Fintype.ofFinite V
  let r : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let A_lt : Set (V × V) := {p : V × V | p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2 ∧ r p.1 < r p.2}
  let A_gt : Set (V × V) := {p : V × V | p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2 ∧ r p.2 < r p.1}
  let E_S : Set (Sym2 V) := {e ∈ G.edgeSet | ∀ u ∈ e, u ∈ S}
  have hunion : {p : V × V | p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2} = A_lt ∪ A_gt := by
    ext ⟨u, v⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, A_lt, A_gt]
    constructor
    · rintro ⟨hu, hv, huv⟩
      rcases lt_trichotomy (r u) (r v) with hlt | heq | hgt
      · exact Or.inl ⟨hu, hv, huv, hlt⟩
      · exact absurd (r.injective heq) (G.ne_of_adj huv)
      · exact Or.inr ⟨hu, hv, huv, hgt⟩
    · rintro (⟨hu, hv, huv, _⟩ | ⟨hu, hv, huv, _⟩) <;> exact ⟨hu, hv, huv⟩
  have hdisj : Disjoint A_lt A_gt := by
    rw [Set.disjoint_left]
    intro p h1 h2
    exact lt_asymm h1.2.2.2 h2.2.2.2
  have hswap : A_lt.ncard = A_gt.ncard := by
    refine set_ncard_bij_finset (fun p : V × V ↦ (p.2, p.1)) ?_ ?_ ?_
    · rintro ⟨u, v⟩ ⟨hu, hv, huv, hlt⟩
      exact ⟨hv, hu, huv.symm, hlt⟩
    · intro p _ q _ hpq
      rcases p with ⟨_, _⟩; rcases q with ⟨_, _⟩
      simp_all
    · rintro ⟨u, v⟩ ⟨hu, hv, huv, hgt⟩
      exact ⟨(v, u), ⟨hv, hu, huv.symm, hgt⟩, rfl⟩
  have hbij : A_lt.ncard = E_S.ncard := by
    refine set_ncard_bij_finset (fun p : V × V ↦ s(p.1, p.2)) ?_ ?_ ?_
    · rintro ⟨u, v⟩ ⟨hu, hv, huv, _⟩
      refine ⟨huv, fun w hw ↦ ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
    · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hsym
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd h₁.2.2.2 (lt_asymm h₂.2.2.2)
    · intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        rcases he with ⟨huv, hsub⟩
        have hu : u ∈ S := hsub u (Sym2.mem_mk_left u v)
        have hv : v ∈ S := hsub v (Sym2.mem_mk_right u v)
        rcases lt_trichotomy (r u) (r v) with hlt | heq | hgt
        · exact ⟨(u, v), ⟨hu, hv, huv, hlt⟩, rfl⟩
        · exact absurd (r.injective heq) (G.ne_of_adj huv)
        · exact ⟨(v, u), ⟨hv, hu, huv.symm, hgt⟩, Sym2.eq_swap⟩
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ← hswap, hbij,
    two_mul]

end Helpers

/-! ### 1. Graph Packing and Edge-Coloured Packing Unions -/

section GraphPacking

/-- An explicit edge-disjoint packing of graphs `G` and `H` into `Fin n`:
bijections `V ≃ Fin n` and `W ≃ Fin n` whose induced edge images are disjoint. -/
@[ext]
structure GraphPacking {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (n : ℕ) where
  /-- Embedding bijection from `V` to `Fin n`. -/
  embedLeft : V ≃ Fin n
  /-- Embedding bijection from `W` to `Fin n`. -/
  embedRight : W ≃ Fin n
  /-- Edge-disjointness of the images of `G` and `H` on `Fin n`. -/
  disjoint_map : Disjoint (G.map embedLeft.toEmbedding) (H.map embedRight.toEmbedding)

attribute [nolint defsWithUnderscore] GraphPacking.embedLeft GraphPacking.embedRight

/-- Two graphs `G` and `H` **pack** if there exists `n` and an edge-disjoint packing of `G` and
`H` on `Fin n`. -/
@[nolint defsWithUnderscore]
def GraphsPack {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ n : ℕ, Nonempty (GraphPacking G H n)

lemma graphsPack_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    GraphsPack G H = ∃ n : ℕ, Nonempty (GraphPacking G H n) := by
  rfl

@[simp, grind =]
lemma graphsPack_iff {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    GraphsPack G H ↔ ∃ n : ℕ, Nonempty (GraphPacking G H n) := by
  exact Iff.rfl

/-- The union simple graph on `Fin n` formed by a packing of `G` and `H`. -/
@[nolint defsWithUnderscore]
def GraphPacking.graph {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}
    (P : GraphPacking G H n) : SimpleGraph (Fin n) :=
  G.map P.embedLeft.toEmbedding ⊔ H.map P.embedRight.toEmbedding

lemma GraphPacking.graph_def {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}
    (P : GraphPacking G H n) :
    P.graph = G.map P.embedLeft.toEmbedding ⊔ H.map P.embedRight.toEmbedding := by rfl

lemma GraphPacking.graph_adj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}
    (P : GraphPacking G H n) (x y : Fin n) :
    P.graph.Adj x y ↔
      G.Adj (P.embedLeft.symm x) (P.embedLeft.symm y) ∨
        H.Adj (P.embedRight.symm x) (P.embedRight.symm y) := by
  simp only [GraphPacking.graph, sup_adj, SimpleGraph.map_adj]
  constructor
  · rintro (⟨u, v, huv, hux, hvy⟩ | ⟨u, v, huv, hux, hvy⟩)
    · left; simpa [← hux, ← hvy] using huv
    · right; simpa [← hux, ← hvy] using huv
  · rintro (hG | hH)
    · exact Or.inl ⟨P.embedLeft.symm x, P.embedLeft.symm y, hG, P.embedLeft.apply_symm_apply x,
        P.embedLeft.apply_symm_apply y⟩
    · exact Or.inr ⟨P.embedRight.symm x, P.embedRight.symm y, hH, P.embedRight.apply_symm_apply x,
        P.embedRight.apply_symm_apply y⟩

private noncomputable def GraphPacking.colorRaw {V W K : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ} (P : GraphPacking G H n)
    (C_G : G.EdgeLabeling K) (C_H : H.EdgeLabeling K)
    (x y : Fin n) (hxy : P.graph.Adj x y) : K := by
  classical
  exact if hG : G.Adj (P.embedLeft.symm x) (P.embedLeft.symm y) then
    C_G.get (P.embedLeft.symm x) (P.embedLeft.symm y) hG
  else
    C_H.get (P.embedRight.symm x) (P.embedRight.symm y)
      (((P.graph_adj x y).mp hxy).resolve_left hG)

private lemma GraphPacking.colorRaw_symm {V W K : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ} (P : GraphPacking G H n)
    (C_G : G.EdgeLabeling K) (C_H : H.EdgeLabeling K)
    (x y : Fin n) (hxy : P.graph.Adj x y) :
    P.colorRaw C_G C_H y x hxy.symm = P.colorRaw C_G C_H x y hxy := by
  classical
  unfold GraphPacking.colorRaw
  by_cases hG : G.Adj (P.embedLeft.symm x) (P.embedLeft.symm y)
  · rw [dite_eq_left hG, dite_eq_left hG.symm]
    exact C_G.get_comm (P.embedLeft.symm x) (P.embedLeft.symm y) hG.symm
  · have hG' : ¬ G.Adj (P.embedLeft.symm y) (P.embedLeft.symm x) := fun h ↦ hG h.symm
    rw [dite_eq_right hG', dite_eq_right hG]
    exact C_H.get_comm (P.embedRight.symm x) (P.embedRight.symm y) _

/-- The inherited edge-colouring on the union graph `P.graph` of a packing `P`, preserving the
edge colours from `C_G` and `C_H`. -/
@[nolint defsWithUnderscore]
noncomputable def GraphPacking.labeling {V W K : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ} (P : GraphPacking G H n)
    (C_G : G.EdgeLabeling K) (C_H : H.EdgeLabeling K) :
    P.graph.EdgeLabeling K :=
  EdgeLabeling.mk (P.colorRaw C_G C_H) (P.colorRaw_symm C_G C_H)

theorem GraphPacking.labeling_get_left {V W K : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ} (P : GraphPacking G H n)
    (C_G : G.EdgeLabeling K) (C_H : H.EdgeLabeling K)
    {x y : Fin n} (hxy : P.graph.Adj x y)
    (hG : G.Adj (P.embedLeft.symm x) (P.embedLeft.symm y)) :
    (P.labeling C_G C_H).get x y hxy =
      C_G.get (P.embedLeft.symm x) (P.embedLeft.symm y) hG := by
  classical
  rw [show (P.labeling C_G C_H).get x y hxy = P.colorRaw C_G C_H x y hxy from rfl]
  unfold GraphPacking.colorRaw
  rw [dite_eq_left hG]

theorem GraphPacking.labeling_get_right {V W K : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ} (P : GraphPacking G H n)
    (C_G : G.EdgeLabeling K) (C_H : H.EdgeLabeling K)
    {x y : Fin n} (hxy : P.graph.Adj x y)
    (hH : H.Adj (P.embedRight.symm x) (P.embedRight.symm y)) :
    (P.labeling C_G C_H).get x y hxy =
      C_H.get (P.embedRight.symm x) (P.embedRight.symm y) hH := by
  classical
  have hnotG : ¬ G.Adj (P.embedLeft.symm x) (P.embedLeft.symm y) := by
    intro hG
    have hL : (G.map P.embedLeft.toEmbedding).Adj x y :=
      (SimpleGraph.map_adj _ _ _ _).mpr ⟨P.embedLeft.symm x, P.embedLeft.symm y, hG,
        P.embedLeft.apply_symm_apply x, P.embedLeft.apply_symm_apply y⟩
    have hR : (H.map P.embedRight.toEmbedding).Adj x y :=
      (SimpleGraph.map_adj _ _ _ _).mpr ⟨P.embedRight.symm x, P.embedRight.symm y, hH,
        P.embedRight.apply_symm_apply x, P.embedRight.apply_symm_apply y⟩
    exact SimpleGraph.disjoint_left.mp P.disjoint_map x y hL hR
  rw [GraphPacking.labeling, EdgeLabeling.get_mk]
  unfold GraphPacking.colorRaw
  rw [dite_eq_right hnotG]

/-- Colour-`j` degree of a vertex `x` in the packing union `P.graph` equals the sum of its
colour-`j` degrees in `G` and `H` under the packing embeddings. -/
theorem labelDegree_graphPacking_labeling {V W K : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ} (P : GraphPacking G H n)
    (C_G : G.EdgeLabeling K) (C_H : H.EdgeLabeling K) (j : K) (x : Fin n) :
    labelDegree (P.labeling C_G C_H) j x =
      labelDegree C_G j (P.embedLeft.symm x) + labelDegree C_H j (P.embedRight.symm x) := by
  let SL := P.embedLeft '' (C_G.labelGraph j).neighborSet (P.embedLeft.symm x)
  let SR := P.embedRight '' (C_H.labelGraph j).neighborSet (P.embedRight.symm x)
  have hunion : ((P.labeling C_G C_H).labelGraph j).neighborSet x = SL ∪ SR := by
    ext y
    simp only [mem_neighborSet, EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq,
      Set.mem_union, Set.mem_image, SL, SR]
    constructor
    · rintro ⟨hxy, hcol⟩
      rcases (P.graph_adj x y).mp hxy with hG | hH
      · left
        refine ⟨P.embedLeft.symm y, ⟨hG, ?_⟩, P.embedLeft.apply_symm_apply y⟩
        rwa [P.labeling_get_left C_G C_H hxy hG] at hcol
      · right
        refine ⟨P.embedRight.symm y, ⟨hH, ?_⟩, P.embedRight.apply_symm_apply y⟩
        rwa [P.labeling_get_right C_G C_H hxy hH] at hcol
    · rintro (⟨u, ⟨hG, hcol⟩, rfl⟩ | ⟨w, ⟨hH, hcol⟩, rfl⟩)
      · have hG' : G.Adj (P.embedLeft.symm x) (P.embedLeft.symm (P.embedLeft u)) := by
          simpa using hG
        have hxy : P.graph.Adj x (P.embedLeft u) := (P.graph_adj x _).mpr (Or.inl hG')
        refine ⟨hxy, ?_⟩
        rw [P.labeling_get_left C_G C_H hxy hG']
        simpa using hcol
      · have hH' : H.Adj (P.embedRight.symm x) (P.embedRight.symm (P.embedRight w)) := by
          simpa using hH
        have hxy : P.graph.Adj x (P.embedRight w) := (P.graph_adj x _).mpr (Or.inr hH')
        refine ⟨hxy, ?_⟩
        rw [P.labeling_get_right C_G C_H hxy hH']
        simpa using hcol
  have hdisj : Disjoint SL SR := by
    rw [Set.disjoint_left]
    rintro y ⟨u, hu, rfl⟩ ⟨w, hw, heq⟩
    have hL : (G.map P.embedLeft.toEmbedding).Adj x (P.embedLeft u) :=
      (SimpleGraph.map_adj _ _ _ _).mpr ⟨P.embedLeft.symm x, u, C_G.labelGraph_le hu,
        P.embedLeft.apply_symm_apply x, rfl⟩
    have hR : (H.map P.embedRight.toEmbedding).Adj x (P.embedLeft u) :=
      (SimpleGraph.map_adj _ _ _ _).mpr ⟨P.embedRight.symm x, w, C_H.labelGraph_le hw,
        P.embedRight.apply_symm_apply x, heq⟩
    exact SimpleGraph.disjoint_left.mp P.disjoint_map x (P.embedLeft u) hL hR
  rw [labelDegree_def, hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ P.embedLeft.injective,
    Set.ncard_image_of_injective _ P.embedRight.injective, labelDegree_def, labelDegree_def]

/-- Two Cayley graphs `addCayley B` and `addCayley R` with disjoint connecting sets pack into
`addCayley (B ∪ R)`. -/
@[nolint defsWithUnderscore]
noncomputable def addCayleyGraphPacking {Γ : Type*} [AddGroup Γ] [Fintype Γ]
    {B R : Set Γ} (hdisj : Disjoint B R) (hnegB : -B = B) (hnegR : -R = R) :
    GraphPacking (addCayley B) (addCayley R) (Fintype.card Γ) :=
  let e : Γ ≃ Fin (Fintype.card Γ) := Fintype.equivFin Γ
  { embedLeft := e
    embedRight := e
    disjoint_map := by
      rw [SimpleGraph.disjoint_left]
      intro x y hL hR
      rcases (SimpleGraph.map_adj _ _ _ _).mp hL with ⟨u₁, v₁, huv₁, hu1, hv1⟩
      rcases (SimpleGraph.map_adj _ _ _ _).mp hR with ⟨u₂, v₂, huv₂, hu2, hv2⟩
      have hu : u₂ = u₁ := e.injective (hu2.trans hu1.symm)
      have hv : v₂ = v₁ := e.injective (hv2.trans hv1.symm)
      rw [hu, hv] at huv₂
      rw [addCayley_adj] at huv₁ huv₂
      have huB : -u₁ + v₁ ∈ B := by
        rcases huv₁.2 with h | h
        · exact h
        · have : -(-v₁ + u₁) ∈ -B := Set.neg_mem_neg.mpr h
          rw [hnegB, neg_add_rev, neg_neg] at this
          exact this
      have huR : -u₁ + v₁ ∈ R := by
        rcases huv₂.2 with h | h
        · exact h
        · have : -(-v₁ + u₁) ∈ -R := Set.neg_mem_neg.mpr h
          rw [hnegR, neg_add_rev, neg_neg] at this
          exact this
      exact Set.disjoint_left.mp hdisj huB huR }

@[simp]
lemma addCayley_graphPacking_embedLeft {Γ : Type*} [AddGroup Γ] [Fintype Γ]
    {B R : Set Γ} (hdisj : Disjoint B R) (hnegB : -B = B) (hnegR : -R = R) :
    (addCayleyGraphPacking hdisj hnegB hnegR).embedLeft = Fintype.equivFin Γ := by
  rfl

@[simp]
lemma addCayley_graphPacking_embedRight {Γ : Type*} [AddGroup Γ] [Fintype Γ]
    {B R : Set Γ} (hdisj : Disjoint B R) (hnegB : -B = B) (hnegR : -R = R) :
    (addCayleyGraphPacking hdisj hnegB hnegR).embedRight = Fintype.equivFin Γ := by
  rfl

/-- The union graph of the Cayley packing `addCayleyGraphPacking hdisj hnegB hnegR` is
isomorphic to `addCayley (B ∪ R)`. -/
@[nolint defsWithUnderscore]
noncomputable def addCayleyGraphPackingGraphIso {Γ : Type*} [AddGroup Γ] [Fintype Γ]
    {B R : Set Γ} (hdisj : Disjoint B R) (hnegB : -B = B) (hnegR : -R = R) :
    (addCayleyGraphPacking hdisj hnegB hnegR).graph ≃g addCayley (B ∪ R) where
  toEquiv := (Fintype.equivFin Γ).symm
  map_rel_iff' {x y} := by
    rw [GraphPacking.graph_adj, addCayley_graphPacking_embedLeft,
      addCayley_graphPacking_embedRight]
    simp only [addCayley_adj, Set.mem_union]
    tauto

@[simp]
lemma addCayley_graphPacking_graph_iso_apply {Γ : Type*} [AddGroup Γ] [Fintype Γ]
    {B R : Set Γ} (hdisj : Disjoint B R) (hnegB : -B = B) (hnegR : -R = R)
    (x : Fin (Fintype.card Γ)) :
    addCayleyGraphPackingGraphIso hdisj hnegB hnegR x = (Fintype.equivFin Γ).symm x := by
  rfl

@[simp]
lemma addCayley_graphPacking_graph_iso_symm_apply {Γ : Type*} [AddGroup Γ] [Fintype Γ]
    {B R : Set Γ} (hdisj : Disjoint B R) (hnegB : -B = B) (hnegR : -R = R) (v : Γ) :
    (addCayleyGraphPackingGraphIso hdisj hnegB hnegR).symm v = Fintype.equivFin Γ v := by
  rfl

/-- Finite graphs `addCayley B` and `addCayley R` with disjoint inverse-closed connecting sets
satisfy `GraphsPack`. -/
theorem addCayley_graphsPack {Γ : Type*} [AddGroup Γ] [Finite Γ]
    {B R : Set Γ} (hdisj : Disjoint B R) (hnegB : -B = B) (hnegR : -R = R) :
    GraphsPack (addCayley B) (addCayley R) := by
  have hft : Fintype Γ := Fintype.ofFinite Γ
  exact ⟨Fintype.card Γ, ⟨addCayleyGraphPacking hdisj hnegB hnegR⟩⟩

end GraphPacking

/-! ### 2. Monochromatic Helpers and Cayley Union Colouring -/

section Monochromatic

/-- Monochromatic edge-colouring of `G` with constant colour `k : K`. -/
@[nolint defsWithUnderscore]
def monochromaticLabeling {V K : Type*} (G : SimpleGraph V) (k : K) : G.EdgeLabeling K :=
  EdgeLabeling.mk (fun _ _ _ ↦ k) (fun _ _ _ ↦ rfl)

@[simp]
lemma monochromaticLabeling_get {V K : Type*} (G : SimpleGraph V) (k : K) (x y : V)
    (h : G.Adj x y) : (monochromaticLabeling G k).get x y h = k := by
  rw [monochromaticLabeling, EdgeLabeling.get_mk]

@[simp]
theorem monochromaticLabeling_labelGraph_eq {V K : Type*} (G : SimpleGraph V) (k : K) :
    (monochromaticLabeling G k).labelGraph k = G := by
  ext x y
  simp [EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq]

@[simp]
theorem monochromaticLabeling_labelGraph_ne {V K : Type*} (G : SimpleGraph V) {j k : K}
    (hjk : j ≠ k) :
    (monochromaticLabeling G k).labelGraph j = ⊥ := by
  ext x y
  simp [EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq, hjk.symm]

@[simp]
theorem labelDegree_monochromaticLabeling_eq {V K : Type*} (G : SimpleGraph V) (k : K)
    (v : V) :
    labelDegree (monochromaticLabeling G k) k v = (G.neighborSet v).ncard := by
  rw [labelDegree_def, monochromaticLabeling_labelGraph_eq]

@[simp]
theorem labelDegree_monochromaticLabeling_ne {V K : Type*} (G : SimpleGraph V) {j k : K}
    (hjk : j ≠ k) (v : V) :
    labelDegree (monochromaticLabeling G k) j v = 0 := by
  rw [labelDegree_def, monochromaticLabeling_labelGraph_ne G hjk, SimpleGraph.neighborSet_bot,
    Set.ncard_empty]

@[simp]
theorem closedNbhdColorCount_monochromaticLabeling_ne {V K : Type*} (G : SimpleGraph V)
    {j k : K} (hjk : j ≠ k) (v : V) :
    closedNbhdColorCount (monochromaticLabeling G k) v j = 0 := by
  rw [closedNbhdColorCount_def, inducedColorCount_def, colorInducedEdges_def,
    monochromaticLabeling_labelGraph_ne G hjk]
  simp

/-- In a finite additive group `Γ`, for a sum-free negation-closed connecting set `S`, the
monochromatic `c`-colour closed-neighbourhood count at any vertex of `addCayley S` equals
`S.ncard`. -/
theorem closedNbhdColorCount_monochromatic_of_isSumFree {Γ K : Type*} [AddGroup Γ] [Finite Γ]
    {S : Set Γ} (hS : S.IsSumFree) (hneg : -S = S) (c : K) (v : Γ) :
    closedNbhdColorCount (monochromaticLabeling (addCayley S) c) v c = S.ncard := by
  have h0 : (0 : Γ) ∉ S := fun h ↦ hS h h (by simpa using h)
  rw [closedNbhdColorCount_eq_labelDegree_of_isSumFree _ hS hneg v c,
    labelDegree_monochromaticLabeling_eq, ncard_neighborSet_addCayley h0 hneg v]

/-- In the monochromatic `c`-colouring of $K_{m+1}$, every vertex has colour-`c` degree `m`. -/
theorem labelDegree_monochromatic_top {K : Type*} {m : ℕ} (c : K) (v : Fin (m + 1)) :
    labelDegree (monochromaticLabeling (⊤ : SimpleGraph (Fin (m + 1))) c) c v = m := by
  rw [labelDegree_monochromaticLabeling_eq]
  have hset : (⊤ : SimpleGraph (Fin (m + 1))).neighborSet v =
      ((Finset.univ.erase v : Finset (Fin (m + 1))) : Set (Fin (m + 1))) := by
    ext w
    simp [ne_comm]
  rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin]
  simp

/-- In the monochromatic `c`-colouring of $K_{m+1}$, every vertex has closed-neighbourhood
colour-`c` count `(m + 1).choose 2`. -/
theorem closedNbhdColorCount_monochromatic_top {K : Type*} {m : ℕ} (c : K) (v : Fin (m + 1)) :
    closedNbhdColorCount (monochromaticLabeling (⊤ : SimpleGraph (Fin (m + 1))) c) v c =
      (m + 1).choose 2 := by
  rw [closedNbhdColorCount_def, inducedColorCount_def, colorInducedEdges_def,
    monochromaticLabeling_labelGraph_eq]
  have hset : {e ∈ (⊤ : SimpleGraph (Fin (m + 1))).edgeSet |
        ∀ u ∈ e, u ∈ (⊤ : SimpleGraph (Fin (m + 1))).closedNeighborSet v} =
      ((⊤ : SimpleGraph (Fin (m + 1))).edgeFinset : Set (Sym2 (Fin (m + 1)))) := by
    ext e
    simp [SimpleGraph.closedNeighborSet_top]
  rw [hset, Set.ncard_coe_finset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

/-- Every open neighbourhood in `completeBipartiteGraph V W` is independent, so
`openNbhdColorCount` vanishes for any edge labeling and colour. -/
theorem openNbhdColorCount_completeBipartiteGraph {V W K : Type*}
    (C : (completeBipartiteGraph V W).EdgeLabeling K) (v : V ⊕ W) (j : K) :
    openNbhdColorCount C v j = 0 := by
  have hempty : colorInducedEdges C ((completeBipartiteGraph V W).neighborSet v) j = ∅ := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [mem_colorInducedEdges_iff, SimpleGraph.mem_edgeSet,
        EdgeLabeling.labelGraph_adj, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
        SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hadj, _⟩ hx hy
      cases v <;> cases x <;> cases y <;> simp [completeBipartiteGraph_adj] at hadj hx hy
  rw [openNbhdColorCount_def, inducedColorCount_def, hempty, Set.ncard_empty]

/-- In the monochromatic `c`-colouring of $K_{r, r}$, every vertex has colour-`c` degree `r`. -/
theorem labelDegree_monochromatic_completeBipartiteGraph {K : Type*} {r : ℕ}
    (c : K) (v : Fin r ⊕ Fin r) :
    labelDegree (monochromaticLabeling (completeBipartiteGraph (Fin r) (Fin r)) c) c v = r := by
  rw [labelDegree_monochromaticLabeling_eq]
  rcases v with i | j
  · have hset : (completeBipartiteGraph (Fin r) (Fin r)).neighborSet (Sum.inl i) =
        Set.range (Sum.inr : Fin r → Fin r ⊕ Fin r) := by
      ext w
      cases w <;> simp
    rw [hset, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
  · have hset : (completeBipartiteGraph (Fin r) (Fin r)).neighborSet (Sum.inr j) =
        Set.range (Sum.inl : Fin r → Fin r ⊕ Fin r) := by
      ext w
      cases w <;> simp
    rw [hset, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]

/-- In the monochromatic `c`-colouring of $K_{r, r}$, every vertex has open-neighbourhood
colour-`j` count `0`. -/
@[simp]
theorem openNbhdColorCount_monochromatic_completeBipartiteGraph {K : Type*} {r : ℕ}
    (c j : K) (v : Fin r ⊕ Fin r) :
    openNbhdColorCount
        (monochromaticLabeling (completeBipartiteGraph (Fin r) (Fin r)) c) v j = 0 :=
  openNbhdColorCount_completeBipartiteGraph _ v j

/-- In the monochromatic `c`-colouring of $K_{r, r}$, every vertex has closed-neighbourhood
colour-`c` count `r`. -/
theorem closedNbhdColorCount_monochromatic_completeBipartiteGraph {K : Type*} {r : ℕ}
    (c : K) (v : Fin r ⊕ Fin r) :
    closedNbhdColorCount
        (monochromaticLabeling (completeBipartiteGraph (Fin r) (Fin r)) c) v c = r := by
  rw [closedNbhdColorCount_eq_labelDegree_add_openNbhdColorCount,
    labelDegree_monochromatic_completeBipartiteGraph,
    openNbhdColorCount_monochromatic_completeBipartiteGraph, add_zero]

end Monochromatic

section CayleyUnion

/-- The `Fin 2`-edge-colouring of `addCayley (B ∪ R)` colouring `B`-edges with colour `0` and
`R`-edges with colour `1`. -/
@[nolint defsWithUnderscore]
noncomputable def cayleyUnionLabeling {Γ : Type*} [AddGroup Γ]
    (B R : Set Γ) : (addCayley (B ∪ R)).EdgeLabeling (Fin 2) := by
  classical
  exact EdgeLabeling.mk
    (fun u v _ ↦ if -u + v ∈ B ∨ -v + u ∈ B then 0 else 1)
    (fun u v _ ↦ by
      congr 1
      exact propext or_comm)

/-- Pulling back the inherited two-colour labeling of `addCayleyGraphPacking` along the inverse
isomorphism to `addCayley (B ∪ R)` recovers `cayleyUnionLabeling B R`. -/
theorem addCayley_graphPacking_labeling_pullback {Γ : Type*} [AddGroup Γ] [Fintype Γ]
    {B R : Set Γ} (hdisj : Disjoint B R) (hnegB : -B = B) (hnegR : -R = R) :
    ((addCayleyGraphPacking hdisj hnegB hnegR).labeling
      (monochromaticLabeling (addCayley B) (0 : Fin 2))
      (monochromaticLabeling (addCayley R) (1 : Fin 2))).pullback
        (addCayleyGraphPackingGraphIso hdisj hnegB hnegR).symm.toHom =
      cayleyUnionLabeling B R := by
  classical
  let P := addCayleyGraphPacking hdisj hnegB hnegR
  let iso := addCayleyGraphPackingGraphIso hdisj hnegB hnegR
  apply EdgeLabeling.ext_get
  intro u v huv
  rw [EdgeLabeling.get_eq, EdgeLabeling.pullback_apply]
  have hadj : P.graph.Adj (iso.symm u) (iso.symm v) := iso.symm.map_adj_iff.mpr huv
  change (P.labeling _ _).get (iso.symm u) (iso.symm v) hadj =
    (cayleyUnionLabeling B R).get u v huv
  have huv_adj := (addCayley_adj (B ∪ R) u v).mp huv
  by_cases hB : -u + v ∈ B ∨ -v + u ∈ B
  · have hBu : (addCayley B).Adj (P.embedLeft.symm (iso.symm u))
        (P.embedLeft.symm (iso.symm v)) := by
      simpa [P, iso, addCayley_adj] using ⟨huv_adj.1, hB⟩
    have h1 : (P.labeling (monochromaticLabeling (addCayley B) (0 : Fin 2))
        (monochromaticLabeling (addCayley R) (1 : Fin 2))).get
          (iso.symm u) (iso.symm v) hadj = 0 :=
      (P.labeling_get_left _ _ hadj hBu).trans (monochromaticLabeling_get _ _ _ _ _)
    have h2 : (cayleyUnionLabeling B R).get u v huv = 0 := by
      simp [cayleyUnionLabeling, EdgeLabeling.get_mk, hB]
    exact h1.trans h2.symm
  · have hR : -u + v ∈ R ∨ -v + u ∈ R := by
      rcases huv_adj.2 with (h | h) | (h | h)
      · exact absurd (Or.inl h) hB
      · exact Or.inl h
      · exact absurd (Or.inr h) hB
      · exact Or.inr h
    have hRu : (addCayley R).Adj (P.embedRight.symm (iso.symm u))
        (P.embedRight.symm (iso.symm v)) := by
      simpa [P, iso, addCayley_adj] using ⟨huv_adj.1, hR⟩
    have h1 : (P.labeling (monochromaticLabeling (addCayley B) (0 : Fin 2))
        (monochromaticLabeling (addCayley R) (1 : Fin 2))).get
          (iso.symm u) (iso.symm v) hadj = 1 :=
      (P.labeling_get_right _ _ hadj hRu).trans (monochromaticLabeling_get _ _ _ _ _)
    have h2 : (cayleyUnionLabeling B R).get u v huv = 1 := by
      simp [cayleyUnionLabeling, EdgeLabeling.get_mk, hB]
    exact h1.trans h2.symm

lemma cayleyUnionLabeling_labelGraph_zero {Γ : Type*} [AddGroup Γ]
    {B R : Set Γ} :
    (cayleyUnionLabeling B R).labelGraph 0 = addCayley B := by
  classical
  ext u v
  rw [EdgeLabeling.labelGraph_adj]
  simp only [cayleyUnionLabeling, addCayley_adj, Set.mem_union]
  change (∃ (H : u ≠ v ∧ ((-u + v ∈ B ∨ -u + v ∈ R) ∨ (-v + u ∈ B ∨ -v + u ∈ R))),
    (if -u + v ∈ B ∨ -v + u ∈ B then (0 : Fin 2) else 1) = 0) ↔
    u ≠ v ∧ (-u + v ∈ B ∨ -v + u ∈ B)
  constructor
  · rintro ⟨⟨hne, _⟩, hif⟩
    by_cases hB : -u + v ∈ B ∨ -v + u ∈ B
    · exact ⟨hne, hB⟩
    · simp [hB] at hif
  · rintro ⟨hne, hB⟩
    refine ⟨⟨hne, ?_⟩, ?_⟩
    · rcases hB with h | h <;> [exact Or.inl (Or.inl h); exact Or.inr (Or.inl h)]
    · simp [hB]

lemma cayleyUnionLabeling_labelGraph_one {Γ : Type*} [AddGroup Γ]
    {B R : Set Γ} (hdisj : Disjoint B R) (hnegR : -R = R) :
    (cayleyUnionLabeling B R).labelGraph 1 = addCayley R := by
  classical
  ext u v
  rw [EdgeLabeling.labelGraph_adj]
  simp only [cayleyUnionLabeling, addCayley_adj, Set.mem_union]
  change (∃ (H : u ≠ v ∧ ((-u + v ∈ B ∨ -u + v ∈ R) ∨ (-v + u ∈ B ∨ -v + u ∈ R))),
    (if -u + v ∈ B ∨ -v + u ∈ B then (0 : Fin 2) else 1) = 1) ↔
    u ≠ v ∧ (-u + v ∈ R ∨ -v + u ∈ R)
  constructor
  · rintro ⟨⟨hne, hBR⟩, hif⟩
    have hnB : ¬ (-u + v ∈ B ∨ -v + u ∈ B) := by
      intro hB
      simp [hB] at hif
    rw [not_or] at hnB
    refine ⟨hne, ?_⟩
    rcases hBR with (h | h) | (h | h)
    · exact absurd h hnB.1
    · exact Or.inl h
    · exact absurd h hnB.2
    · exact Or.inr h
  · rintro ⟨hne, hR⟩
    have hnB₁ : -u + v ∉ B := fun hB ↦ by
      rcases hR with h | h
      · exact Set.disjoint_left.mp hdisj hB h
      · have hmem : -(-v + u) ∈ -R := Set.neg_mem_neg.mpr h
        rw [hnegR, neg_add_rev, neg_neg] at hmem
        exact Set.disjoint_left.mp hdisj hB hmem
    have hnB₂ : -v + u ∉ B := fun hB ↦ by
      rcases hR with h | h
      · have hmem : -(-u + v) ∈ -R := Set.neg_mem_neg.mpr h
        rw [hnegR, neg_add_rev, neg_neg] at hmem
        exact Set.disjoint_left.mp hdisj hB hmem
      · exact Set.disjoint_left.mp hdisj hB h
    have hnB : ¬ (-u + v ∈ B ∨ -v + u ∈ B) := not_or.mpr ⟨hnB₁, hnB₂⟩
    refine ⟨⟨hne, ?_⟩, by simp [hnB]⟩
    rcases hR with h | h <;> [exact Or.inl (Or.inr h); exact Or.inr (Or.inr h)]

/-- Part (i) of Proposition 2.3 (`cayley_union_counting`) for colour `0` (blue):
$\deg_0(v) = \deg^G(v)$. -/
theorem labelDegree_cayleyUnionLabeling_zero {Γ : Type*} [AddGroup Γ]
    (B R : Set Γ) (v : Γ) :
    labelDegree (cayleyUnionLabeling B R) 0 v = ((addCayley B).neighborSet v).ncard := by
  rw [labelDegree_def, cayleyUnionLabeling_labelGraph_zero]

/-- Part (i) of Proposition 2.3 (`cayley_union_counting`) for colour `1` (red):
$\deg_1(v) = \deg^H(v)$. -/
theorem labelDegree_cayleyUnionLabeling_one {Γ : Type*} [AddGroup Γ]
    {B R : Set Γ} (hdisj : Disjoint B R) (hnegR : -R = R) (v : Γ) :
    labelDegree (cayleyUnionLabeling B R) 1 v = ((addCayley R).neighborSet v).ncard := by
  rw [labelDegree_def, cayleyUnionLabeling_labelGraph_one hdisj hnegR]

private lemma addCayley_closedNeighborSet_zero {Γ : Type*} [AddGroup Γ] {S : Set Γ}
    (h0S : (0 : Γ) ∉ S) (hnegS : -S = S) :
    (addCayley S).closedNeighborSet (0 : Γ) = insert (0 : Γ) S := by
  ext x
  rw [mem_closedNeighborSet, Set.mem_insert_iff, ← SimpleGraph.mem_neighborSet,
    addCayley_neighborSet_eq h0S hnegS]
  simp

private lemma inducedColorCount_addCayley_union_eq {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    {B R : Set Γ} (hdisj : Disjoint B R) (hnegB : -B = B) (hnegR : -R = R)
    (h0B : (0 : Γ) ∉ B) (h0R : (0 : Γ) ∉ R) :
    closedNbhdColorCount (cayleyUnionLabeling B R) (0 : Γ) 0 =
      closedNbhdColorCount (monochromaticLabeling (addCayley B) (0 : Fin 1)) (0 : Γ) 0 +
        inducedColorCount (monochromaticLabeling (addCayley B) (0 : Fin 1)) R 0 +
          2 * inducedColorCount (monochromaticLabeling (addCayley R) (0 : Fin 1)) B 0 := by
  classical
  let C := cayleyUnionLabeling B R
  let G := addCayley B
  let H := addCayley R
  let CG := monochromaticLabeling G (0 : Fin 1)
  let CH := monochromaticLabeling H (0 : Fin 1)
  let N0 := (addCayley (B ∪ R)).closedNeighborSet (0 : Γ)
  have h0BR : (0 : Γ) ∉ B ∪ R := fun h ↦ h.elim h0B h0R
  have hnegBR : -(B ∪ R) = B ∪ R := by rw [Set.union_neg, hnegB, hnegR]
  have hN0 : N0 = insert (0 : Γ) (B ∪ R) := addCayley_closedNeighborSet_zero h0BR hnegBR
  have hNB : G.closedNeighborSet (0 : Γ) = insert (0 : Γ) B :=
    addCayley_closedNeighborSet_zero h0B hnegB
  let E_all := colorInducedEdges C N0 0
  let E_BB := {e ∈ E_all | ∀ x ∈ e, x ∈ insert (0 : Γ) B}
  let E_RR := {e ∈ E_all | ∀ x ∈ e, x ∈ R}
  let E_BR := {e ∈ E_all | ∃ b ∈ B, ∃ r ∈ R, e = s(b, r)}
  have hlabC : C.labelGraph 0 = G := cayleyUnionLabeling_labelGraph_zero
  have hE_all_mem : ∀ e, e ∈ E_all ↔ e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ insert (0 : Γ) (B ∪ R) := by
    intro e
    simp only [E_all, mem_colorInducedEdges_iff, hlabC, hN0]
  have hunion : E_all = E_BB ∪ (E_RR ∪ E_BR) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      constructor
      · intro he
        have he' := (hE_all_mem s(u, v)).mp he
        have hu : u ∈ insert (0 : Γ) (B ∪ R) := he'.2 u (Sym2.mem_mk_left u v)
        have hv : v ∈ insert (0 : Γ) (B ∪ R) := he'.2 v (Sym2.mem_mk_right u v)
        have h0_not_adj_R : ∀ w ∈ R, ¬ G.Adj 0 w := by
          intro w hw hGw
          rw [addCayley_adj] at hGw
          have hwB : w ∈ B := by
            rcases hGw.2 with h | h
            · simpa using h
            · have : -(-w + 0) ∈ -B := Set.neg_mem_neg.mpr h
              simpa [hnegB] using this
          exact Set.disjoint_left.mp hdisj hwB hw
        rcases hu with rfl | huB | huR <;> rcases hv with rfl | hvB | hvR
        · exact absurd rfl (G.ne_of_adj he'.1)
        · left; refine ⟨he, fun x hx ↦ ?_⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> [exact Set.mem_insert _ _;
            exact Set.mem_insert_of_mem _ hvB]
        · exact absurd he'.1 (h0_not_adj_R v hvR)
        · left; refine ⟨he, fun x hx ↦ ?_⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> [exact Set.mem_insert_of_mem _ huB;
            exact Set.mem_insert _ _]
        · left; refine ⟨he, fun x hx ↦ ?_⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
            exact Set.mem_insert_of_mem _ (by assumption)
        · right; right; exact ⟨he, u, huB, v, hvR, rfl⟩
        · exact absurd he'.1.symm (h0_not_adj_R u huR)
        · right; right; exact ⟨he, v, hvB, u, huR, Sym2.eq_swap⟩
        · right; left; refine ⟨he, fun x hx ↦ ?_⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
      · rintro (⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  have h0B_disj_R : Disjoint (insert (0 : Γ) B) R := by
    rw [Set.disjoint_left]
    intro x hx hxR
    rcases hx with rfl | hxB
    · exact h0R hxR
    · exact Set.disjoint_left.mp hdisj hxB hxR
  have hdisj_BB_RR : Disjoint E_BB E_RR := by
    rw [Set.disjoint_left]
    intro e h1 h2
    induction e using Sym2.inductionOn with
    | _ u v =>
      exact Set.disjoint_left.mp h0B_disj_R
        (h1.2 u (Sym2.mem_mk_left u v)) (h2.2 u (Sym2.mem_mk_left u v))
  have hdisj_BB_BR : Disjoint E_BB E_BR := by
    rw [Set.disjoint_left]
    rintro e h1 ⟨_, b, _, r, hrR, rfl⟩
    exact Set.disjoint_left.mp h0B_disj_R (h1.2 r (Sym2.mem_mk_right b r)) hrR
  have hdisj_RR_BR : Disjoint E_RR E_BR := by
    rw [Set.disjoint_left]
    rintro e h1 ⟨_, b, hbB, r, _, rfl⟩
    exact Set.disjoint_left.mp hdisj hbB (h1.2 b (Sym2.mem_mk_left b r))
  have hBB : E_BB.ncard = closedNbhdColorCount CG (0 : Γ) 0 := by
    rw [closedNbhdColorCount_def, inducedColorCount_def]
    congr 1
    ext e
    simp only [E_BB, E_all, mem_colorInducedEdges_iff, hlabC, hN0, hNB, CG,
      monochromaticLabeling_labelGraph_eq]
    constructor
    · rintro ⟨⟨heG, _⟩, hsub⟩
      exact ⟨heG, hsub⟩
    · rintro ⟨heG, hsub⟩
      refine ⟨⟨heG, fun x hx ↦ ?_⟩, hsub⟩
      rcases hsub x hx with rfl | hxB
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Or.inl hxB)
  have hRR : E_RR.ncard = inducedColorCount CG R 0 := by
    rw [inducedColorCount_def]
    congr 1
    ext e
    simp only [E_RR, E_all, mem_colorInducedEdges_iff, hlabC, hN0, CG,
      monochromaticLabeling_labelGraph_eq]
    exact ⟨fun ⟨⟨heG, _⟩, hsub⟩ ↦ ⟨heG, hsub⟩,
      fun ⟨heG, hsub⟩ ↦ ⟨⟨heG, fun x hx ↦ Set.mem_insert_of_mem _ (Or.inr (hsub x hx))⟩, hsub⟩⟩
  have hBR : E_BR.ncard = 2 * inducedColorCount CH B 0 := by
    rw [inducedColorCount_def]
    have hCH : colorInducedEdges CH B 0 = {e ∈ H.edgeSet | ∀ w ∈ e, w ∈ B} := by
      ext e
      simp only [mem_colorInducedEdges_iff, CH, monochromaticLabeling_labelGraph_eq,
        Set.mem_ofPred_eq]
    rw [hCH, ← card_ordered_adj_pair_eq_two_mul_ncard_edges H B]
    let fBR : Sym2 Γ → Γ × Γ := fun s ↦
      if h : ∃ b ∈ B, ∃ r ∈ R, s = s(b, r) then
        (Classical.choose h, Classical.choose h - Classical.choose (Classical.choose_spec h).2)
      else (0, 0)
    have hfBR_spec : ∀ {b r : Γ}, b ∈ B → r ∈ R → fBR s(b, r) = (b, b - r) := by
      intro b r hbB hrR
      have hex : ∃ b' ∈ B, ∃ r' ∈ R, s(b, r) = s(b', r') := ⟨b, hbB, r, hrR, rfl⟩
      dsimp only [fBR]
      rw [dite_eq_left hex]
      have hb' := Classical.choose_spec hex
      have hr' := Classical.choose_spec hb'.2
      have hsym := hr'.2
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact Prod.ext h1.symm (congrArg₂ (· - ·) h1.symm h2.symm)
      · exact False.elim (Set.disjoint_left.mp hdisj hb'.1 (h2 ▸ hrR))
    refine set_ncard_bij_finset fBR ?_ ?_ ?_
    · intro e he
      rcases he with ⟨he_all, b, hbB, r, hrR, rfl⟩
      rw [hfBR_spec hbB hrR]
      have heG : G.Adj b r := (hE_all_mem s(b, r)).mp he_all |>.1
      rw [addCayley_adj] at heG
      have hxB : b - r ∈ B := by
        have : -b + r ∈ B := by
          rcases heG.2 with h | h
          · exact h
          · have : -(-r + b) ∈ -B := Set.neg_mem_neg.mpr h
            rw [hnegB, neg_add, neg_neg, add_comm] at this
            exact this
        have hneg : -(-b + r) ∈ -B := Set.neg_mem_neg.mpr this
        rw [hnegB, neg_add, neg_neg] at hneg
        simpa [sub_eq_add_neg] using hneg
      have hH_adj : H.Adj b (b - r) := by
        rw [addCayley_adj]
        refine ⟨fun heq ↦ h0R ?_, Or.inl ?_⟩
        · have hr0 : r = 0 := by simpa [sub_eq_add_neg] using heq
          exact hr0 ▸ hrR
        · have hnr : -r ∈ -R := Set.neg_mem_neg.mpr hrR
          rw [hnegR] at hnr
          simpa [sub_eq_add_neg] using hnr
      exact ⟨hbB, hxB, hH_adj⟩
    · intro e₁ he₁ e₂ he₂ heq
      rcases he₁ with ⟨_, b₁, hb₁, r₁, hr₁, rfl⟩
      rcases he₂ with ⟨_, b₂, hb₂, r₂, hr₂, rfl⟩
      rw [hfBR_spec hb₁ hr₁, hfBR_spec hb₂ hr₂] at heq
      rcases Prod.mk.inj heq with ⟨rfl, hsub⟩
      have hr_eq : r₁ = r₂ := sub_right_injective hsub
      rw [hr_eq]
    · rintro ⟨u, x⟩ ⟨huB, hxB, hHux⟩
      rw [addCayley_adj] at hHux
      let r := u - x
      have hrR : r ∈ R := by
        rcases hHux.2 with h | h
        · have hn : -(-u + x) ∈ -R := Set.neg_mem_neg.mpr h
          rw [hnegR] at hn
          simpa [r, sub_eq_add_neg, add_comm] using hn
        · simpa [r, sub_eq_add_neg, add_comm] using h
      have hu_ne_r : u ≠ r := fun heq ↦ Set.disjoint_left.mp hdisj huB (heq ▸ hrR)
      have hGur : G.Adj u r := by
        rw [addCayley_adj]
        refine ⟨hu_ne_r, Or.inr ?_⟩
        simpa [r, sub_eq_add_neg, add_comm] using hxB
      have he_all : s(u, r) ∈ E_all := by
        rw [hE_all_mem]
        refine ⟨hGur, fun w hw ↦ ?_⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact Set.mem_insert_of_mem _ (Or.inl huB)
        · exact Set.mem_insert_of_mem _ (Or.inr hrR)
      refine ⟨s(u, r), ⟨he_all, u, huB, r, hrR, rfl⟩, ?_⟩
      rw [hfBR_spec huB hrR]
      exact Prod.ext rfl (sub_sub_cancel u x)
  rw [closedNbhdColorCount_def, inducedColorCount_def]
  change E_all.ncard = _
  have hdisj_all : Disjoint E_BB (E_RR ∪ E_BR) :=
    Set.disjoint_union_right.mpr ⟨hdisj_BB_RR, hdisj_BB_BR⟩
  rw [hunion,
    Set.ncard_union_eq hdisj_all (Set.toFinite _) ((Set.toFinite _).union (Set.toFinite _)),
    Set.ncard_union_eq hdisj_RR_BR (Set.toFinite _) (Set.toFinite _), hBB, hRR, hBR]
  ring

private lemma closedNbhdColorCount_cayleyUnionLabeling_swap {Γ : Type*} [AddGroup Γ]
    {B R : Set Γ} (hdisj : Disjoint B R) (hnegR : -R = R) (v : Γ) :
    closedNbhdColorCount (cayleyUnionLabeling B R) v 1 =
      closedNbhdColorCount (cayleyUnionLabeling R B) v 0 := by
  have heq : (cayleyUnionLabeling B R).labelGraph 1 = (cayleyUnionLabeling R B).labelGraph 0 := by
    rw [cayleyUnionLabeling_labelGraph_one hdisj hnegR,
      cayleyUnionLabeling_labelGraph_zero]
  have hgr : addCayley (B ∪ R) = addCayley (R ∪ B) := by rw [Set.union_comm]
  rw [closedNbhdColorCount_def, inducedColorCount_def, closedNbhdColorCount_def,
    inducedColorCount_def]
  congr 1
  ext e
  simp only [mem_colorInducedEdges_iff, heq, hgr]

private lemma closedNbhdColorCount_cayleyUnionLabeling_const_vertex {Γ : Type*} [AddGroup Γ]
    (B R : Set Γ) (v : Γ) (j : Fin 2) :
    closedNbhdColorCount (cayleyUnionLabeling B R) v j =
      closedNbhdColorCount (cayleyUnionLabeling B R) (0 : Γ) j := by
  let e : addCayley (B ∪ R) ≃g addCayley (B ∪ R) := addCayley_leftAddIso (B ∪ R) v
  have hpb : (cayleyUnionLabeling B R).pullback e.toHom = cayleyUnionLabeling B R := by
    apply EdgeLabeling.ext_get
    intro x y hxy
    rw [EdgeLabeling.get_eq, EdgeLabeling.pullback_apply]
    change (cayleyUnionLabeling B R).get (e x) (e y) _ = (cayleyUnionLabeling B R).get x y hxy
    classical
    simp only [cayleyUnionLabeling, EdgeLabeling.get_mk, e, addCayley_leftAddIso_apply]
    have h1 : -(v + x) + (v + y) = -x + y := by
      rw [neg_add_rev, add_assoc, neg_add_cancel_left]
    have h2 : -(v + y) + (v + x) = -y + x := by
      rw [neg_add_rev, add_assoc, neg_add_cancel_left]
    rw [h1, h2]
  have hres := closedNbhdColorCount_pullback_iso (cayleyUnionLabeling B R) e (0 : Γ) j
  rw [hpb] at hres
  simpa [e] using hres.symm

private lemma monochromaticLabeling_pullback_iso {V W K : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (k : K) (e : G ≃g H) :
    (monochromaticLabeling H k).pullback e.toHom = monochromaticLabeling G k := by
  apply EdgeLabeling.ext_get
  intro x y hxy
  rw [EdgeLabeling.get_eq, EdgeLabeling.pullback_apply]
  change (monochromaticLabeling H k).get (e x) (e y) (e.map_adj_iff.mpr hxy) =
    (monochromaticLabeling G k).get x y hxy
  simp

private lemma closedNbhdColorCount_monochromatic_const_vertex {Γ : Type*} [AddGroup Γ]
    (S : Set Γ) (v : Γ) :
    closedNbhdColorCount (monochromaticLabeling (addCayley S) (0 : Fin 1)) v 0 =
      closedNbhdColorCount (monochromaticLabeling (addCayley S) (0 : Fin 1)) (0 : Γ) 0 := by
  let e : addCayley S ≃g addCayley S := addCayley_leftAddIso S v
  have hres := closedNbhdColorCount_pullback_iso
    (monochromaticLabeling (addCayley S) (0 : Fin 1)) e (0 : Γ) 0
  rw [monochromaticLabeling_pullback_iso] at hres
  simpa [e] using hres.symm

private lemma addCayley_leftAdd_image_closedNeighborSet {Γ : Type*} [AddGroup Γ]
    (B R : Set Γ) (v : Γ) :
    (addCayley_leftAddIso B v) '' (addCayley R).closedNeighborSet 0 =
      (addCayley R).closedNeighborSet v := by
  ext y
  simp only [addCayley_leftAddIso_apply, Set.mem_image, mem_closedNeighborSet]
  constructor
  · rintro ⟨x, rfl | hx, rfl⟩
    · exact Or.inl (add_zero v)
    · exact Or.inr
        (by simpa using (addCayley_adj_add_iff_right (u := 0) (v := x) (d := v)).mpr hx)
  · rintro (rfl | hy)
    · exact ⟨0, Or.inl rfl, add_zero y⟩
    · refine ⟨-v + y, Or.inr ?_, add_neg_cancel_left v y⟩
      simpa using (addCayley_adj_add_iff_right (u := v) (v := y) (d := -v)).mpr hy

/-- Part (ii) of Proposition 2.3 (`cayley_union_counting`): in the edge-coloured union
$\mathrm{Cay}(\Gamma; B \cup R)$ of two disjoint inverse-closed Cayley graphs on an Abelian
group $\Gamma$,
$$e_0[v] - e_1[v] = (e_0^G[v] - e_0^H[v]) + (e_0^H(N^G[v]) - e_0^G(N^H[v])).$$ -/
theorem closedNbhdColorCount_cayleyUnionLabeling_diff {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    {B R : Set Γ} (hdisj : Disjoint B R) (hnegB : -B = B) (hnegR : -R = R)
    (h0B : (0 : Γ) ∉ B) (h0R : (0 : Γ) ∉ R) (v : Γ) :
    (closedNbhdColorCount (cayleyUnionLabeling B R) v 0 : ℤ) -
        closedNbhdColorCount (cayleyUnionLabeling B R) v 1 =
      ((closedNbhdColorCount (monochromaticLabeling (addCayley B) (0 : Fin 1)) v 0 : ℤ) -
          closedNbhdColorCount (monochromaticLabeling (addCayley R) (0 : Fin 1)) v 0) +
        ((inducedColorCount (monochromaticLabeling (addCayley R) (0 : Fin 1))
            ((addCayley B).closedNeighborSet v) 0 : ℤ) -
          inducedColorCount (monochromaticLabeling (addCayley B) (0 : Fin 1))
            ((addCayley R).closedNeighborSet v) 0) := by
  have hc0 := closedNbhdColorCount_cayleyUnionLabeling_const_vertex B R v 0
  have hc1 := closedNbhdColorCount_cayleyUnionLabeling_const_vertex B R v 1
  have hc1' := closedNbhdColorCount_cayleyUnionLabeling_swap hdisj hnegR (0 : Γ)
  have hG_const := closedNbhdColorCount_monochromatic_const_vertex B v
  have hH_const := closedNbhdColorCount_monochromatic_const_vertex R v
  have heq1 := inducedColorCount_addCayley_union_eq hdisj hnegB hnegR h0B h0R
  have heq2 := inducedColorCount_addCayley_union_eq hdisj.symm hnegR hnegB h0R h0B
  have hCG_N :
      inducedColorCount (monochromaticLabeling (addCayley B) (0 : Fin 1))
        ((addCayley R).closedNeighborSet v) 0 =
      inducedColorCount (monochromaticLabeling (addCayley B) (0 : Fin 1)) R 0 := by
    let eB : addCayley B ≃g addCayley B := addCayley_leftAddIso B v
    have hcongr := inducedColorCount_pullback_iso
      (monochromaticLabeling (addCayley B) (0 : Fin 1)) eB ((addCayley R).closedNeighborSet 0) 0
    rw [monochromaticLabeling_pullback_iso, addCayley_leftAdd_image_closedNeighborSet] at hcongr
    rw [← hcongr, addCayley_closedNeighborSet_zero h0R hnegR, inducedColorCount_def,
      inducedColorCount_def]
    congr 1
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [mem_colorInducedEdges_iff, mem_edgeSet, monochromaticLabeling_labelGraph_eq,
        Sym2.mem_iff, forall_eq_or_imp, forall_eq, Set.mem_insert_iff]
      constructor
      · rintro ⟨hadj, rfl | hx, rfl | hy⟩
        · exact absurd rfl ((addCayley B).ne_of_adj hadj)
        · have hyB : y ∈ B := by
            rw [addCayley_adj] at hadj
            rcases hadj.2 with h | h
            · simpa using h
            · have : -(-y + 0) ∈ -B := Set.neg_mem_neg.mpr h
              simpa [hnegB] using this
          exact False.elim (Set.disjoint_left.mp hdisj hyB hy)
        · have hxB : x ∈ B := by
            rw [addCayley_adj] at hadj
            rcases hadj.2 with h | h
            · have : -(-x + 0) ∈ -B := Set.neg_mem_neg.mpr h
              simpa [hnegB] using this
            · simpa using h
          exact False.elim (Set.disjoint_left.mp hdisj hxB hx)
        · exact ⟨hadj, hx, hy⟩
      · rintro ⟨hadj, hx, hy⟩
        exact ⟨hadj, Or.inr hx, Or.inr hy⟩
  have hCH_N :
      inducedColorCount (monochromaticLabeling (addCayley R) (0 : Fin 1))
        ((addCayley B).closedNeighborSet v) 0 =
      inducedColorCount (monochromaticLabeling (addCayley R) (0 : Fin 1)) B 0 := by
    let eR : addCayley R ≃g addCayley R := addCayley_leftAddIso R v
    have hcongr := inducedColorCount_pullback_iso
      (monochromaticLabeling (addCayley R) (0 : Fin 1)) eR ((addCayley B).closedNeighborSet 0) 0
    rw [monochromaticLabeling_pullback_iso, addCayley_leftAdd_image_closedNeighborSet] at hcongr
    rw [← hcongr, addCayley_closedNeighborSet_zero h0B hnegB, inducedColorCount_def,
      inducedColorCount_def]
    congr 1
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [mem_colorInducedEdges_iff, mem_edgeSet, monochromaticLabeling_labelGraph_eq,
        Sym2.mem_iff, forall_eq_or_imp, forall_eq, Set.mem_insert_iff]
      constructor
      · rintro ⟨hadj, rfl | hx, rfl | hy⟩
        · exact absurd rfl ((addCayley R).ne_of_adj hadj)
        · have hyR : y ∈ R := by
            rw [addCayley_adj] at hadj
            rcases hadj.2 with h | h
            · simpa using h
            · have : -(-y + 0) ∈ -R := Set.neg_mem_neg.mpr h
              simpa [hnegR] using this
          exact False.elim (Set.disjoint_left.mp hdisj hy hyR)
        · have hxR : x ∈ R := by
            rw [addCayley_adj] at hadj
            rcases hadj.2 with h | h
            · have : -(-x + 0) ∈ -R := Set.neg_mem_neg.mpr h
              simpa [hnegR] using this
            · simpa using h
          exact False.elim (Set.disjoint_left.mp hdisj hx hxR)
        · exact ⟨hadj, hx, hy⟩
      · rintro ⟨hadj, hx, hy⟩
        exact ⟨hadj, Or.inr hx, Or.inr hy⟩
  rw [hc0, hc1, hc1', hG_const, hH_const, hCG_N, hCH_N]
  omega

/-- Part (iii) of Proposition 2.3 (`cayley_union_counting`): if additionally `(R + B) ∩ R = ∅`
and `e_0^G[v] > e_0^H[v]`, then `e_1[v] < e_0[v]` in the union Cayley graph. -/
theorem closedNbhdColorCount_cayleyUnionLabeling_lt {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    {B R : Set Γ} (hdisj : Disjoint B R) (hnegB : -B = B) (hnegR : -R = R)
    (h0B : (0 : Γ) ∉ B) (h0R : (0 : Γ) ∉ R) (hsum : Disjoint (R + B) R) (v : Γ)
    (hlt : closedNbhdColorCount (monochromaticLabeling (addCayley R) (0 : Fin 1)) v 0 <
      closedNbhdColorCount (monochromaticLabeling (addCayley B) (0 : Fin 1)) v 0) :
    closedNbhdColorCount (cayleyUnionLabeling B R) v 1 <
      closedNbhdColorCount (cayleyUnionLabeling B R) v 0 := by
  have hdiff := closedNbhdColorCount_cayleyUnionLabeling_diff hdisj hnegB hnegR h0B h0R v
  have hzero :
      inducedColorCount (monochromaticLabeling (addCayley B) (0 : Fin 1))
        ((addCayley R).closedNeighborSet v) 0 = 0 := by
    let eB : addCayley B ≃g addCayley B := addCayley_leftAddIso B v
    have hcongr := inducedColorCount_pullback_iso
      (monochromaticLabeling (addCayley B) (0 : Fin 1)) eB ((addCayley R).closedNeighborSet 0) 0
    rw [monochromaticLabeling_pullback_iso, addCayley_leftAdd_image_closedNeighborSet] at hcongr
    rw [← hcongr, inducedColorCount_def]
    have hempty :
        colorInducedEdges (monochromaticLabeling (addCayley B) (0 : Fin 1))
          ((addCayley R).closedNeighborSet 0) 0 = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        rw [mem_colorInducedEdges_iff, mem_edgeSet, monochromaticLabeling_labelGraph_eq,
          addCayley_adj] at he
        rcases he with ⟨⟨hne, hxy⟩, hsub⟩
        have hx := (mem_closedNeighborSet _ _ _).mp (hsub x (Sym2.mem_mk_left x y))
        have hy := (mem_closedNeighborSet _ _ _).mp (hsub y (Sym2.mem_mk_right x y))
        rw [← SimpleGraph.mem_neighborSet, addCayley_neighborSet_eq h0R hnegR] at hx hy
        simp only [zero_add, Set.mem_image] at hx hy
        have hx0 : x ≠ 0 := fun h ↦ by
          subst h
          rcases hy with rfl | ⟨y', hy', rfl⟩
          · exact hne rfl
          · have hyB : y' ∈ B := by
              rcases hxy with h | h
              · simpa using h
              · have : -(-y' + 0) ∈ -B := Set.neg_mem_neg.mpr h
                simpa [hnegB] using this
            exact Set.disjoint_left.mp hdisj hyB hy'
        have hy0 : y ≠ 0 := fun h ↦ by
          subst h
          rcases hx with rfl | ⟨x', hx', rfl⟩
          · exact hx0 rfl
          · have hxB : x' ∈ B := by
              rcases hxy with h | h
              · have : -(-x' + 0) ∈ -B := Set.neg_mem_neg.mpr h
                simpa [hnegB] using this
              · simpa using h
            exact Set.disjoint_left.mp hdisj hxB hx'
        have hxR : x ∈ R := by
          rcases hx with rfl | ⟨x', hx', rfl⟩
          · exact absurd rfl hx0
          · exact hx'
        have hyR : y ∈ R := by
          rcases hy with rfl | ⟨y', hy', rfl⟩
          · exact absurd rfl hy0
          · exact hy'
        rcases hxy with hb | hb
        · have heq : x + (-x + y) = y := by simp
          exact Set.disjoint_left.mp hsum (heq ▸ Set.add_mem_add hxR hb) hyR
        · have heq : y + (-y + x) = x := by simp
          exact Set.disjoint_left.mp hsum (heq ▸ Set.add_mem_add hyR hb) hxR
    rw [hempty, Set.ncard_empty]
  rw [hzero] at hdiff
  omega

end CayleyUnion

end Papers.arxiv_2401_02315
