module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Spectral conditions
   implying the existence of doubly chorded cycles without or with constraints",
   arXiv:2406.17820, https://arxiv.org/abs/2406.17820. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.OnePointUnion.Basic
public import Papers.arxiv_2406_17820.Defs

/-!
# Disjoint Graph Copies and Vertex Coalescence

This module defines the `r`-fold disjoint union `disjointCopies r H` ($rH$) and vertex coalescence
`coalesce G₁ G₂ u v` ($G_1 u v G_2$), connects `coalesce` via explicit graph isomorphism to
`SimpleGraph.onePointUnionPair`, and establishes vertex/edge counts, connectedness, center-deletion
decomposition, and chorded-cycle / `DCC` / `DCC₁` splitting across coalesced graphs for Xu and Zhou
(`arXiv:2406.17820`).

## Main declarations

* **Disjoint copies ($rH$)**: `disjointCopies`, `disjointCopiesEmb`, `disjointCopiesOneIso`,
  `degree_disjointCopies`, `card_edgeFinset_disjointCopies`,
  `hasDoublyChordedCycle_disjointCopies_iff`, `hasDCC1_disjointCopies_iff`.
* **Vertex coalescence ($G_1 u v G_2$)**: `coalesce`, `coalesceInlEmb`, `coalesceInrEmb`,
  `coalesceIsoOnePointUnionPair`, `card_coalesce_vertex`, `card_edgeFinset_coalesce`,
  `connected_coalesce_iff`, `coalesceDeleteCenterIso`, `hasChordedCycle_coalesce_iff`,
  `hasDoublyChordedCycle_coalesce_iff`, `hasDCC1_coalesce_iff`.

## Source correspondence

* Section 1: notation $kG$ for the disjoint union of $k$ copies of $G$.
* Section 2: definition of coalescence $G_1 u v G_2$ (and $G_1 u G_2$ when $u = v$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph

/-! ### 1. Disjoint Copies `rH` -/

section DisjointCopies

variable {W : Type*}

/-- Disjoint union of `r` copies of `H`, denoted $rH$ in Section 1. -/
def disjointCopies (r : ℕ) (H : SimpleGraph W) : SimpleGraph (Fin r × W) where
  Adj x y := x.1 = y.1 ∧ H.Adj x.2 y.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ H.loopless.irrefl _ h.2⟩

/-- Definitional unfolding of `disjointCopies`. -/
lemma disjointCopies_def (r : ℕ) (H : SimpleGraph W) :
    (disjointCopies r H).Adj = fun x y ↦ x.1 = y.1 ∧ H.Adj x.2 y.2 := by rfl

@[simp, grind =]
lemma disjointCopies_adj {r : ℕ} {H : SimpleGraph W} {x y : Fin r × W} :
    (disjointCopies r H).Adj x y ↔ x.1 = y.1 ∧ H.Adj x.2 y.2 := by rfl

/-- Decidable adjacency on `disjointCopies r H`. -/
instance instDecidableRelDisjointCopiesAdj (r : ℕ) (H : SimpleGraph W) [DecidableRel H.Adj] :
    DecidableRel (disjointCopies r H).Adj :=
  fun x y ↦ decidable_of_iff (x.1 = y.1 ∧ H.Adj x.2 y.2) (by rw [disjointCopies_adj])

/-- Canonical induced embedding of `H` as the `i`-th copy of `disjointCopies r H`. -/
def disjointCopiesEmb (r : ℕ) (H : SimpleGraph W) (i : Fin r) : H ↪g disjointCopies r H where
  toFun w := (i, w)
  inj' _ _ h := (Prod.ext_iff.mp h).2
  map_rel_iff' := by
    intro a b
    change (i, a).1 = (i, b).1 ∧ H.Adj (i, a).2 (i, b).2 ↔ H.Adj a b
    simp

@[simp, grind =]
lemma disjointCopiesEmb_apply (r : ℕ) (H : SimpleGraph W) (i : Fin r) (w : W) :
    disjointCopiesEmb r H i w = (i, w) := by rfl

/-- Graph isomorphism between `disjointCopies 1 H` and `H`. -/
def disjointCopiesOneIso (H : SimpleGraph W) : disjointCopies 1 H ≃g H where
  toFun x := x.2
  invFun w := (0, w)
  left_inv x := Prod.ext (Fin.ext (by omega)) rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    simp [Fin.eq_zero]

/-- Neighborhood finset of `(i, w)` in `disjointCopies r H`. -/
lemma neighborFinset_disjointCopies {r : ℕ} {H : SimpleGraph W} [Fintype W]
    [DecidableRel H.Adj] (i : Fin r) (w : W) :
    (disjointCopies r H).neighborFinset (i, w) =
      (H.neighborFinset w).map ⟨fun u ↦ (i, u), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
  classical
  ext ⟨j, u⟩
  simp only [mem_neighborFinset, disjointCopies_adj, Finset.mem_map, Prod.ext_iff]
  refine ⟨fun ⟨hij, hadj⟩ ↦ ⟨u, hadj, by simp [hij]⟩, fun ⟨_, hadj, hj⟩ ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := hj
  exact ⟨rfl, hadj⟩

@[simp]
lemma degree_disjointCopies {r : ℕ} {H : SimpleGraph W} [Fintype W] [DecidableRel H.Adj]
    (i : Fin r) (w : W) :
    (disjointCopies r H).degree (i, w) = H.degree w := by
  classical
  rw [← card_neighborFinset_eq_degree, neighborFinset_disjointCopies, Finset.card_map,
    card_neighborFinset_eq_degree]

/-- The edge count of `disjointCopies r H` equals `r * H.edgeFinset.card`. -/
theorem card_edgeFinset_disjointCopies (r : ℕ) (H : SimpleGraph W) [Fintype W]
    [DecidableRel H.Adj] :
    (disjointCopies r H).edgeFinset.card = r * H.edgeFinset.card := by
  classical
  apply Nat.mul_left_cancel (by omega : 0 < 2)
  rw [← sum_degrees_eq_twice_card_edges, Fintype.sum_prod_type]
  simp_rw [degree_disjointCopies, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  rw [mul_left_comm, ← sum_degrees_eq_twice_card_edges]

private lemma walk_fst_eq_of_mem_support_disjointCopies {r : ℕ} {H : SimpleGraph W}
    {a b : Fin r × W} (p : (disjointCopies r H).Walk a b) :
    ∀ x ∈ p.support, x.1 = a.1 := by
  induction p with
  | nil => simp
  | @cons a b c hadj p ih =>
    intro x hx
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact (ih x hx).trans hadj.1.symm

private def disjointCopiesSliceIso (r : ℕ) (H : SimpleGraph W) (i : Fin r) :
    (disjointCopies r H).induce {x : Fin r × W | x.1 = i} ≃g H where
  toFun x := x.1.2
  invFun w := ⟨(i, w), rfl⟩
  left_inv x := Subtype.ext (Prod.ext x.2.symm rfl)
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨⟨i₁, w₁⟩, h₁⟩ ⟨⟨i₂, w₂⟩, h₂⟩
    dsimp at h₁ h₂
    simp [disjointCopies_adj, h₁, h₂]

/-- For `r > 0`, `disjointCopies r H` contains a doubly chorded cycle iff `H` does. -/
theorem hasDoublyChordedCycle_disjointCopies_iff {r : ℕ} (hr : 0 < r) (H : SimpleGraph W) :
    HasDoublyChordedCycle (disjointCopies r H) ↔ HasDoublyChordedCycle H := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_embedding (disjointCopiesEmb r H ⟨0, hr⟩)⟩
  obtain ⟨u, c, hc⟩ := hasDoublyChordedCycle_iff.mp h
  have hsub := walk_fst_eq_of_mem_support_disjointCopies c
  exact (Iso.hasDoublyChordedCycle_iff (disjointCopiesSliceIso r H u.1)).mp
    (hasDoublyChordedCycle_iff.mpr
      ⟨⟨u, rfl⟩, c.induce _ hsub, (isDoublyChordedCycle_induce_iff hsub).mpr hc⟩)

/-- For `r > 0`, `disjointCopies r H` contains a `DCC₁` iff `H` does. -/
theorem hasDCC1_disjointCopies_iff {r : ℕ} (hr : 0 < r) (H : SimpleGraph W) :
    HasDCC1 (disjointCopies r H) ↔ HasDCC1 H := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_embedding (disjointCopiesEmb r H ⟨0, hr⟩)⟩
  obtain ⟨u, c, hc⟩ := hasDCC1_iff.mp h
  have hsub := walk_fst_eq_of_mem_support_disjointCopies c
  exact (Iso.hasDCC1_iff (disjointCopiesSliceIso r H u.1)).mp
    (hasDCC1_iff.mpr ⟨⟨u, rfl⟩, c.induce _ hsub, (isDCC1_induce_iff hsub).mpr hc⟩)

end DisjointCopies

/-! ### 2. Vertex Coalescence `G₁ u v G₂` -/

section Coalesce

variable {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : V₁) (v : V₂)

/-- Vertex coalescence `G₁ u v G₂`, identifying vertex `u` of `G₁` with vertex `v` of `G₂` on
the concrete vertex type `V₁ ⊕ {y : V₂ // y ≠ v}`. -/
def coalesce : SimpleGraph (V₁ ⊕ {y : V₂ // y ≠ v}) where
  Adj
    | .inl x₁, .inl x₂ => G₁.Adj x₁ x₂
    | .inr y₁, .inr y₂ => G₂.Adj y₁.1 y₂.1
    | .inl x, .inr y => x = u ∧ G₂.Adj v y.1
    | .inr y, .inl x => x = u ∧ G₂.Adj y.1 v
  symm := ⟨by
    rintro (x₁ | y₁) (x₂ | y₂) h
    · exact G₁.adj_symm h
    · exact ⟨h.1, h.2.symm⟩
    · exact ⟨h.1, h.2.symm⟩
    · exact G₂.adj_symm h⟩
  loopless := ⟨by
    rintro (x | y) h
    · exact G₁.loopless.irrefl x h
    · exact G₂.loopless.irrefl y.1 h⟩

/-- Definitional unfolding of `(coalesce G₁ G₂ u v).Adj`. -/
lemma coalesce_def :
    (coalesce G₁ G₂ u v).Adj = fun a b ↦ match a, b with
      | .inl x₁, .inl x₂ => G₁.Adj x₁ x₂
      | .inr y₁, .inr y₂ => G₂.Adj y₁.1 y₂.1
      | .inl x, .inr y => x = u ∧ G₂.Adj v y.1
      | .inr y, .inl x => x = u ∧ G₂.Adj y.1 v := by rfl

@[simp, grind =]
lemma coalesce_adj_inl_inl {x₁ x₂ : V₁} :
    (coalesce G₁ G₂ u v).Adj (Sum.inl x₁) (Sum.inl x₂) ↔ G₁.Adj x₁ x₂ := by rfl

@[simp, grind =]
lemma coalesce_adj_inr_inr {y₁ y₂ : {y : V₂ // y ≠ v}} :
    (coalesce G₁ G₂ u v).Adj (Sum.inr y₁) (Sum.inr y₂) ↔ G₂.Adj y₁.1 y₂.1 := by rfl

@[simp, grind =]
lemma coalesce_adj_inl_inr {x : V₁} {y : {y : V₂ // y ≠ v}} :
    (coalesce G₁ G₂ u v).Adj (Sum.inl x) (Sum.inr y) ↔ x = u ∧ G₂.Adj v y.1 := by rfl

@[simp, grind =]
lemma coalesce_adj_inr_inl {y : {y : V₂ // y ≠ v}} {x : V₁} :
    (coalesce G₁ G₂ u v).Adj (Sum.inr y) (Sum.inl x) ↔ x = u ∧ G₂.Adj y.1 v := by rfl

/-- Decidable adjacency on `coalesce G₁ G₂ u v`. -/
instance instDecidableRelCoalesceAdj [DecidableEq V₁] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (coalesce G₁ G₂ u v).Adj
  | .inl x₁, .inl x₂ => decidable_of_iff (G₁.Adj x₁ x₂) (by rw [coalesce_adj_inl_inl])
  | .inr y₁, .inr y₂ => decidable_of_iff (G₂.Adj y₁.1 y₂.1) (by rw [coalesce_adj_inr_inr])
  | .inl x, .inr y => decidable_of_iff (x = u ∧ G₂.Adj v y.1) (by rw [coalesce_adj_inl_inr])
  | .inr y, .inl x => decidable_of_iff (x = u ∧ G₂.Adj y.1 v) (by rw [coalesce_adj_inr_inl])

/-- Canonical induced embedding of `G₁` into `coalesce G₁ G₂ u v`. -/
def coalesceInlEmb : G₁ ↪g coalesce G₁ G₂ u v where
  toFun := Sum.inl
  inj' _ _ h := Sum.inl.inj h
  map_rel_iff' := by intro a b; rfl

@[simp, grind =]
lemma coalesceInlEmb_apply (x : V₁) : coalesceInlEmb G₁ G₂ u v x = Sum.inl x := by rfl

/-- Canonical induced embedding of `G₂` into `coalesce G₁ G₂ u v`, sending `v ↦ Sum.inl u`. -/
noncomputable def coalesceInrEmb : G₂ ↪g coalesce G₁ G₂ u v := by
  classical
  refine
    { toFun := fun y ↦ if hy : y = v then Sum.inl u else Sum.inr ⟨y, hy⟩
      inj' := fun y₁ y₂ h ↦ ?_
      map_rel_iff' := fun {y₁ y₂} ↦ ?_ }
  · by_cases hy1 : y₁ = v <;> by_cases hy2 : y₂ = v
    · exact hy1.trans hy2.symm
    · simp only [hy1, ↓reduceDIte, hy2, reduceCtorEq] at h
    · simp only [hy1, ↓reduceDIte, hy2, reduceCtorEq] at h
    · simp only [hy1, ↓reduceDIte, hy2, Sum.inr.injEq, Subtype.mk.injEq] at h; exact h
  · by_cases hy1 : y₁ = v <;> by_cases hy2 : y₂ = v
    · simp [hy1, hy2]
    · subst hy1; simp [hy2]
    · subst hy2; simp [hy1]
    · simp [hy1, hy2]

@[simp, grind =]
lemma coalesceInrEmb_base : coalesceInrEmb G₁ G₂ u v v = Sum.inl u := by
  classical
  simp [coalesceInrEmb]

@[simp, grind =]
lemma coalesceInrEmb_of_ne {y : V₂} (hy : y ≠ v) :
    coalesceInrEmb G₁ G₂ u v y = Sum.inr ⟨y, hy⟩ := by
  classical
  simp [coalesceInrEmb, hy]

/-- Explicit graph isomorphism connecting `coalesce G₁ G₂ u v` to
`SimpleGraph.onePointUnionPair G₁ G₂ u v`. -/
noncomputable def coalesceIsoOnePointUnionPair :
    coalesce G₁ G₂ u v ≃g SimpleGraph.onePointUnionPair G₁ G₂ u v := by
  classical
  let φ := SimpleGraph.onePointUnionPairIso G₁ G₂ u v
  let e : V₁ ⊕ {y : V₂ // y ≠ v} ≃ SimpleGraph.GluingVertex φ :=
    (Equiv.sumCongr (Equiv.refl V₁)
      (Equiv.subtypeEquivRight fun y ↦ by simp)).trans
      (SimpleGraph.gluingVertexEquivSum φ).symm
  have hbase : SimpleGraph.gluingInl φ u = SimpleGraph.gluingInr φ v :=
    SimpleGraph.gluingInl_apply_eq_gluingInr φ ⟨u, rfl⟩
  refine { e with map_rel_iff' := ?_ }
  rintro (x₁ | ⟨y₁, hy1⟩) (x₂ | ⟨y₂, hy2⟩)
  · dsimp only [e]; simp [φ]
  · have hy2' : y₂ ∉ ({v} : Set V₂) := by simpa using hy2
    change (SimpleGraph.glue φ).Adj (SimpleGraph.gluingInl φ x₁) (SimpleGraph.gluingInr φ y₂) ↔
      x₁ = u ∧ G₂.Adj v y₂
    by_cases hxu : x₁ = u
    · rcases hxu with rfl
      rw [hbase, SimpleGraph.glue_adj_inr_inr]
      exact ⟨fun h ↦ ⟨rfl, h⟩, fun h ↦ h.2⟩
    · have hnot := SimpleGraph.not_glue_adj_inl_inr φ (a := x₁) (b := y₂) (by simpa using hxu) hy2'
      exact ⟨fun h ↦ absurd h hnot, fun ⟨hx, _⟩ ↦ absurd hx hxu⟩
  · have hy1' : y₁ ∉ ({v} : Set V₂) := by simpa using hy1
    change (SimpleGraph.glue φ).Adj (SimpleGraph.gluingInr φ y₁) (SimpleGraph.gluingInl φ x₂) ↔
      x₂ = u ∧ G₂.Adj y₁ v
    by_cases hxu : x₂ = u
    · rcases hxu with rfl
      rw [hbase, SimpleGraph.glue_adj_inr_inr]
      exact ⟨fun h ↦ ⟨rfl, h⟩, fun h ↦ h.2⟩
    · have hnot := SimpleGraph.not_glue_adj_inl_inr φ (a := x₂) (b := y₁) (by simpa using hxu) hy1'
      rw [SimpleGraph.adj_comm] at hnot
      exact ⟨fun h ↦ absurd h hnot, fun ⟨hx, _⟩ ↦ absurd hx hxu⟩
  · dsimp only [e]; simp [φ]

@[simp, grind =]
lemma coalesceIsoOnePointUnionPair_inl (x : V₁) :
    coalesceIsoOnePointUnionPair G₁ G₂ u v (Sum.inl x) =
      SimpleGraph.gluingInl (SimpleGraph.onePointUnionPairIso G₁ G₂ u v) x := by
  classical
  simp [coalesceIsoOnePointUnionPair]

@[simp, grind =]
lemma coalesceIsoOnePointUnionPair_inr (y : {y : V₂ // y ≠ v}) :
    coalesceIsoOnePointUnionPair G₁ G₂ u v (Sum.inr y) =
      SimpleGraph.gluingInr (SimpleGraph.onePointUnionPairIso G₁ G₂ u v) y.1 := by
  classical
  simp [coalesceIsoOnePointUnionPair]

/-- The order of `coalesce G₁ G₂ u v` is `|V₁| + |V₂| - 1`. -/
theorem card_coalesce_vertex [Fintype V₁] [Fintype V₂] [Fintype {y : V₂ // y ≠ v}] :
    Fintype.card (V₁ ⊕ {y : V₂ // y ≠ v}) = Fintype.card V₁ + Fintype.card V₂ - 1 := by
  classical
  have hsub : Fintype.card {y : V₂ // y ≠ v} = Fintype.card V₂ - 1 := by
    convert Fintype.card_subtype_compl (fun y : V₂ ↦ y = v) using 2
    simp
  have hpos : 1 ≤ Fintype.card V₂ := Fintype.card_pos_iff.mpr ⟨v⟩
  rw [Fintype.card_sum, hsub]
  omega

/-- The edge count of `coalesce G₁ G₂ u v` is `e(G₁) + e(G₂)`. -/
theorem card_edgeFinset_coalesce [Fintype V₁] [Fintype V₂] [Fintype {y : V₂ // y ≠ v}]
    [DecidableEq V₁] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (coalesce G₁ G₂ u v).edgeFinset.card = G₁.edgeFinset.card + G₂.edgeFinset.card := by
  classical
  let isL : Sym2 (V₁ ⊕ {y : V₂ // y ≠ v}) → Prop := fun e ↦ ∀ z ∈ e, z.isLeft
  have hpart :
      ((coalesce G₁ G₂ u v).edgeFinset.filter isL).card +
        ((coalesce G₁ G₂ u v).edgeFinset.filter (fun e ↦ ¬ isL e)).card =
        (coalesce G₁ G₂ u v).edgeFinset.card :=
    Finset.card_filter_add_card_filter_not isL
  have hL : ((coalesce G₁ G₂ u v).edgeFinset.filter isL).card = G₁.edgeFinset.card := by
    refine Eq.symm (Finset.card_bij (fun e _ ↦ Sym2.map (coalesceInlEmb G₁ G₂ u v) e)
      (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Sym2.map.injective Sum.inl_injective h) (fun e he ↦ ?_))
    · induction e using Sym2.ind with | _ a b
      rw [Finset.mem_filter, Sym2.map_mk, mem_edgeFinset, mem_edgeSet]
      refine ⟨(coalesceInlEmb G₁ G₂ u v).map_adj_iff.mpr (mem_edgeFinset.mp he), fun z hz ↦ ?_⟩
      simp only [coalesceInlEmb_apply, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl <;> rfl
    · induction e using Sym2.ind with | _ a b
      rw [Finset.mem_filter, mem_edgeFinset, mem_edgeSet] at he
      rcases a with x₁ | y₁ <;> rcases b with x₂ | y₂
      · exact ⟨s(x₁, x₂), mem_edgeFinset.mpr he.1, rfl⟩
      · exact absurd (he.2 (.inr y₂) (by simp)) (by simp)
      · exact absurd (he.2 (.inr y₁) (by simp)) (by simp)
      · exact absurd (he.2 (.inr y₁) (by simp)) (by simp)
  have hR : ((coalesce G₁ G₂ u v).edgeFinset.filter (fun e ↦ ¬ isL e)).card =
      G₂.edgeFinset.card := by
    refine Eq.symm (Finset.card_bij (fun e _ ↦ Sym2.map (coalesceInrEmb G₁ G₂ u v) e)
      (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ Sym2.map.injective (coalesceInrEmb G₁ G₂ u v).injective h)
      (fun e he ↦ ?_))
    · induction e using Sym2.ind with | _ a b
      have hadj : G₂.Adj a b := mem_edgeFinset.mp he
      rw [Finset.mem_filter, Sym2.map_mk, mem_edgeFinset, mem_edgeSet]
      refine ⟨(coalesceInrEmb G₁ G₂ u v).map_adj_iff.mpr hadj, fun h ↦ ?_⟩
      by_cases hav : a = v
      · have hbv : b ≠ v := fun hb ↦ hadj.ne (hav.trans hb.symm)
        have hz := h (.inr ⟨b, hbv⟩) (by simp [coalesceInrEmb_of_ne G₁ G₂ u v hbv])
        simp at hz
      · have hz := h (.inr ⟨a, hav⟩) (by simp [coalesceInrEmb_of_ne G₁ G₂ u v hav])
        simp at hz
    · induction e using Sym2.ind with | _ a b
      rw [Finset.mem_filter, mem_edgeFinset, mem_edgeSet] at he
      rcases a with x₁ | y₁ <;> rcases b with x₂ | y₂
      · exact absurd
          (fun z hz ↦ by simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> rfl) he.2
      · exact ⟨s(v, y₂.1), mem_edgeFinset.mpr he.1.2, by
          simp [he.1.1, coalesceInrEmb_base, coalesceInrEmb_of_ne G₁ G₂ u v y₂.2]⟩
      · exact ⟨s(y₁.1, v), mem_edgeFinset.mpr he.1.2, by
          simp [he.1.1, coalesceInrEmb_base, coalesceInrEmb_of_ne G₁ G₂ u v y₁.2]⟩
      · exact ⟨s(y₁.1, y₂.1), mem_edgeFinset.mpr he.1, by
          simp [coalesceInrEmb_of_ne G₁ G₂ u v y₁.2, coalesceInrEmb_of_ne G₁ G₂ u v y₂.2]⟩
  omega

private def CoalesceReach (a b : V₁ ⊕ {y : V₂ // y ≠ v}) : Prop :=
  match a, b with
  | .inl x₁, .inl x₂ => G₁.Reachable x₁ x₂
  | .inl x₁, .inr y₂ => G₁.Reachable x₁ u ∧ G₂.Reachable v y₂.1
  | .inr y₁, .inl x₂ => G₂.Reachable y₁.1 v ∧ G₁.Reachable u x₂
  | .inr y₁, .inr y₂ => G₂.Reachable y₁.1 y₂.1

private lemma reachable_coalesce_walk {a b : V₁ ⊕ {y : V₂ // y ≠ v}}
    (w : (coalesce G₁ G₂ u v).Walk a b) : CoalesceReach G₁ G₂ u v a b := by
  induction w with
  | @nil z =>
    cases z with
    | inl x => exact Reachable.refl x
    | inr y => exact Reachable.refl y.1
  | @cons a a' b hadj w ih =>
    dsimp only [CoalesceReach] at ih ⊢
    rcases a with x₁ | y₁ <;> rcases a' with x' | y' <;> rcases b with x₂ | y₂
    · exact (Adj.reachable (G := G₁) hadj).trans ih
    · exact ⟨(Adj.reachable (G := G₁) hadj).trans ih.1, ih.2⟩
    · rcases hadj with ⟨rfl, _⟩; exact ih.2
    · rcases hadj with ⟨rfl, hadj⟩
      exact ⟨Reachable.refl x₁, (Adj.reachable (G := G₂) hadj).trans ih⟩
    · rcases hadj with ⟨rfl, hadj⟩
      exact ⟨Adj.reachable (G := G₂) hadj, ih⟩
    · rcases hadj with ⟨rfl, hadj⟩
      exact (Adj.reachable (G := G₂) hadj).trans ih.2
    · exact ⟨(Adj.reachable (G := G₂) hadj).trans ih.1, ih.2⟩
    · exact (Adj.reachable (G := G₂) hadj).trans ih

/-- `coalesce G₁ G₂ u v` is connected iff both `G₁` and `G₂` are connected. -/
theorem connected_coalesce_iff :
    (coalesce G₁ G₂ u v).Connected ↔ G₁.Connected ∧ G₂.Connected := by
  have : Nonempty V₁ := ⟨u⟩
  have : Nonempty V₂ := ⟨v⟩
  have : Nonempty (V₁ ⊕ {y : V₂ // y ≠ v}) := ⟨Sum.inl u⟩
  refine ⟨fun h ↦ ⟨⟨fun x₁ x₂ ↦ ?_⟩, ⟨fun y₁ y₂ ↦ ?_⟩⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · obtain ⟨w⟩ := h (Sum.inl x₁) (Sum.inl x₂)
    exact reachable_coalesce_walk G₁ G₂ u v w
  · obtain ⟨w⟩ := h (coalesceInrEmb G₁ G₂ u v y₁) (coalesceInrEmb G₁ G₂ u v y₂)
    have hreach := reachable_coalesce_walk G₁ G₂ u v w
    by_cases hy1 : y₁ = v <;> by_cases hy2 : y₂ = v
    · rw [hy1, hy2]
    · subst hy1
      rw [coalesceInrEmb_base, coalesceInrEmb_of_ne G₁ G₂ u y₁ hy2] at hreach
      exact hreach.2
    · subst hy2
      rw [coalesceInrEmb_of_ne G₁ G₂ u y₂ hy1, coalesceInrEmb_base] at hreach
      exact hreach.1
    · rw [coalesceInrEmb_of_ne G₁ G₂ u v hy1, coalesceInrEmb_of_ne G₁ G₂ u v hy2] at hreach
      exact hreach
  · refine ⟨fun a b ↦ ?_⟩
    have hreach_u : ∀ z : V₁ ⊕ {y : V₂ // y ≠ v},
        (coalesce G₁ G₂ u v).Reachable z (Sum.inl u) := by
      rintro (x | ⟨y, hy⟩)
      · exact (h₁ x u).map (coalesceInlEmb G₁ G₂ u v).toHom
      · simpa [hy] using (h₂ y v).map (coalesceInrEmb G₁ G₂ u v).toHom
    exact (hreach_u a).trans (hreach_u b).symm

/-- Deleting the coalesced vertex `Sum.inl u` from `coalesce G₁ G₂ u v` produces the disjoint
union `(G₁ - u) ⊕g (G₂ - v)`. -/
def coalesceDeleteCenterIso :
    (coalesce G₁ G₂ u v).induce {z : V₁ ⊕ {y : V₂ // y ≠ v} | z ≠ Sum.inl u} ≃g
      (G₁.induce {x : V₁ | x ≠ u}) ⊕g (G₂.induce {y : V₂ | y ≠ v}) where
  toFun
    | ⟨.inl x, hx⟩ => .inl ⟨x, fun h ↦ hx (congrArg Sum.inl h)⟩
    | ⟨.inr y, _⟩ => .inr y
  invFun
    | .inl x => ⟨.inl x.1, fun h ↦ x.2 (Sum.inl.inj h)⟩
    | .inr y => ⟨.inr y, fun h ↦ by cases h⟩
  left_inv := fun ⟨z, _⟩ ↦ by rcases z with x | y <;> rfl
  right_inv := fun z ↦ by rcases z with x | y <;> rfl
  map_rel_iff' := by
    rintro ⟨x₁ | y₁, h₁⟩ ⟨x₂ | y₂, h₂⟩
    · simp
    · have hx1 : x₁ ≠ u := fun h ↦ h₁ (congrArg Sum.inl h)
      simp [hx1]
    · have hx2 : x₂ ≠ u := fun h ↦ h₂ (congrArg Sum.inl h)
      simp [hx2]
    · simp

private lemma coalesce_cycle_split_sets :
    let A : Set (V₁ ⊕ {y : V₂ // y ≠ v}) := Set.range Sum.inl
    let B : Set (V₁ ⊕ {y : V₂ // y ≠ v}) := insert (Sum.inl u) (Set.range Sum.inr)
    (A ∩ B).Subsingleton ∧
      (∀ ⦃x y : V₁ ⊕ {y : V₂ // y ≠ v}⦄, (coalesce G₁ G₂ u v).Adj x y →
        (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨⟨x₁, rfl⟩, hxB⟩ _ ⟨⟨x₂, rfl⟩, hyB⟩
    rcases hxB with hx | ⟨y₁, hy₁⟩
    · rcases hyB with hy | ⟨y₂, hy₂⟩
      · exact hx.trans hy.symm
      · cases hy₂
    · cases hy₁
  · rintro (x₁ | y₁) (x₂ | y₂) hadj
    · exact Or.inl ⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩
    · simp only [coalesce_adj_inl_inr] at hadj
      rw [hadj.1]
      exact Or.inr ⟨Or.inl rfl, Or.inr ⟨y₂, rfl⟩⟩
    · simp only [coalesce_adj_inr_inl] at hadj
      rw [hadj.1]
      exact Or.inr ⟨Or.inr ⟨y₁, rfl⟩, Or.inl rfl⟩
    · exact Or.inr ⟨Or.inr ⟨y₁, rfl⟩, Or.inr ⟨y₂, rfl⟩⟩

private noncomputable def coalesceInduceLeftIso :
    (coalesce G₁ G₂ u v).induce (Set.range Sum.inl) ≃g G₁ :=
  (coalesceInlEmb G₁ G₂ u v).isoInduceRange.symm

private noncomputable def coalesceInduceRightIso :
    (coalesce G₁ G₂ u v).induce (insert (Sum.inl u) (Set.range Sum.inr)) ≃g G₂ := by
  classical
  have hrange :
      Set.range (coalesceInrEmb G₁ G₂ u v) = insert (Sum.inl u) (Set.range Sum.inr) := by
    ext (x | y)
    · simp only [Set.mem_range, Set.mem_insert_iff, Sum.inl.injEq, reduceCtorEq, exists_false,
        or_false]
      refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun h ↦ ⟨v, by simp [h]⟩⟩
      by_cases hwv : w = v
      · rcases hwv with rfl; simp only [coalesceInrEmb_base, Sum.inl.injEq] at hw; exact hw.symm
      · simp [hwv] at hw
    · simp only [Set.mem_range, Set.mem_insert_iff, reduceCtorEq, false_or, Sum.inr.injEq]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨y, rfl⟩, fun _ ↦ ⟨y.1, coalesceInrEmb_of_ne G₁ G₂ u v y.2⟩⟩
  let iso : (coalesce G₁ G₂ u v).induce (insert (Sum.inl u) (Set.range Sum.inr)) ≃g
      (coalesce G₁ G₂ u v).induce (Set.range (coalesceInrEmb G₁ G₂ u v)) :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨z, hrange.symm ▸ hz⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨z, hrange ▸ hz⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact iso.trans (coalesceInrEmb G₁ G₂ u v).isoInduceRange.symm

/-- `coalesce G₁ G₂ u v` contains a chorded cycle iff `G₁` or `G₂` does. -/
theorem hasChordedCycle_coalesce_iff :
    HasChordedCycle (coalesce G₁ G₂ u v) ↔ HasChordedCycle G₁ ∨ HasChordedCycle G₂ := by
  obtain ⟨hinter, hsep⟩ := coalesce_cycle_split_sets G₁ G₂ u v
  rw [hasChordedCycle_iff_of_subsingleton_inter hinter hsep,
    Iso.hasChordedCycle_iff (coalesceInduceLeftIso G₁ G₂ u v),
    Iso.hasChordedCycle_iff (coalesceInduceRightIso G₁ G₂ u v)]

/-- `coalesce G₁ G₂ u v` contains a doubly chorded cycle iff `G₁` or `G₂` does. -/
theorem hasDoublyChordedCycle_coalesce_iff :
    HasDoublyChordedCycle (coalesce G₁ G₂ u v) ↔
      HasDoublyChordedCycle G₁ ∨ HasDoublyChordedCycle G₂ := by
  obtain ⟨hinter, hsep⟩ := coalesce_cycle_split_sets G₁ G₂ u v
  rw [hasDoublyChordedCycle_iff_of_subsingleton_inter hinter hsep,
    Iso.hasDoublyChordedCycle_iff (coalesceInduceLeftIso G₁ G₂ u v),
    Iso.hasDoublyChordedCycle_iff (coalesceInduceRightIso G₁ G₂ u v)]

/-- `coalesce G₁ G₂ u v` contains a `DCC₁` iff `G₁` or `G₂` does. -/
theorem hasDCC1_coalesce_iff :
    HasDCC1 (coalesce G₁ G₂ u v) ↔ HasDCC1 G₁ ∨ HasDCC1 G₂ := by
  obtain ⟨hinter, hsep⟩ := coalesce_cycle_split_sets G₁ G₂ u v
  rw [hasDCC1_iff_of_subsingleton_inter hinter hsep,
    Iso.hasDCC1_iff (coalesceInduceLeftIso G₁ G₂ u v),
    Iso.hasDCC1_iff (coalesceInduceRightIso G₁ G₂ u v)]

end Coalesce

end Papers.arxiv_2406_17820

end
