module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Vishnupriya, R. Rajkumar, "New matrices
   for spectral hypergraph theory, I", arXiv:2411.07214, https://arxiv.org/abs/2411.07214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07214.OperationsExt

import PaperLib.Combinatorics.SimpleGraph.DistinctEigenvalues
import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum

/-!
# Coalescence of Simple Graphs and Hypergraphs (Section 8, Theorem 8.2)

Formalizes simple-graph and hypergraph coalescence and proves Theorem 8.2 of Section 8 of
R. Vishnupriya and R. Rajkumar, "New matrices for spectral hypergraph theory, I"
(`arXiv:2411.07214v1`):

1. **Simple-graph coalescence**: `coalesceSimpleGraph G₁ G₂ a b` and its adjacency characteristic
   polynomial formula `charpoly_adjMatrix_coalesceSimpleGraph` (Cvetković--Doob--Sachs
   Theorem 2.2.3).
2. **Hypergraph coalescence**: `coalesceMap`, `coalesceHypergraph`, simplicity preservation
   `isSimple_coalesceHypergraph`, unified-index equivalence `unifiedIndex_coalesceHypergraph`, and
   associated-graph isomorphism `assocGraph_coalesceHypergraph_iso`.
3. **Theorem 8.2**: `unifiedCharpoly_coalesceHypergraph`, the $g$-vertex specialization
   `unifiedCharpoly_coalesceHypergraph_of_isGVertex`, and the concrete non-trivial example
   `coalesceHypergraph_threeEdge_example`.

All results are proved under standard Lean axioms.

## Main declarations

- `coalesceSimpleGraph`, `charpoly_adjMatrix_coalesceSimpleGraph`.
- `coalesceMap`, `coalesceInlEmb`, `coalesceInrEmb`, `coalesceHypergraph`,
  `isSimple_coalesceHypergraph`, `unifiedIndex_coalesceHypergraph`,
  `assocGraph_coalesceHypergraph_iso`.
- `unifiedCharpoly_coalesceHypergraph`, `unifiedCharpoly_coalesceHypergraph_of_isGVertex`,
  `threeEdgeHypergraph`, `coalesceHypergraph_threeEdge_example`.

## Source correspondence

- `Part1.tex` (`arXiv:2411.07214v1`), Section 8 (`\label{sec8}`,
  lines 776--797): `coalesceHypergraph`, `unifiedCharpoly_coalesceHypergraph`,
  `unifiedCharpoly_coalesceHypergraph_of_isGVertex`.

## Formalization Notes

None.
-/

public section

open scoped Finset Polynomial BigOperators Matrix

namespace Papers.arxiv_2411_07214

section Coalescence

/-! ### 1. Simple-Graph Coalescence and Characteristic Polynomial -/

section SimpleGraphCoalescence

variable {V₁ V₂ : Type*}

/-- The coalescence $G_1(a) \diamond G_2(b)$ of two simple graphs `G₁` and `G₂` obtained by
identifying `b : V₂` with `a : V₁`, realized on `{x : V₁ ⊕ V₂ // x ≠ Sum.inr b}`. -/
def coalesceSimpleGraph (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (a : V₁) (b : V₂) : SimpleGraph {x : V₁ ⊕ V₂ // x ≠ Sum.inr b} where
  Adj x y := match x.1, y.1 with
    | .inl u, .inl v => G₁.Adj u v
    | .inr w, .inr z => G₂.Adj w z
    | .inl u, .inr w => u = a ∧ G₂.Adj b w
    | .inr w, .inl u => u = a ∧ G₂.Adj w b
  symm := ⟨by
    rintro ⟨u | w, hx⟩ ⟨v | z, hy⟩ h
    · exact G₁.adj_symm h
    · exact ⟨h.1, G₂.adj_symm h.2⟩
    · exact ⟨h.1, G₂.adj_symm h.2⟩
    · exact G₂.adj_symm h⟩
  loopless := ⟨by
    rintro ⟨u | w, hx⟩ h
    · exact G₁.loopless.irrefl u h
    · exact G₂.loopless.irrefl w h⟩

/-- Definitional unfolding of `coalesceSimpleGraph`. -/
lemma coalesceSimpleGraph_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (a : V₁) (b : V₂) :
    (coalesceSimpleGraph G₁ G₂ a b).Adj = fun x y ↦ match x.1, y.1 with
      | .inl u, .inl v => G₁.Adj u v
      | .inr w, .inr z => G₂.Adj w z
      | .inl u, .inr w => u = a ∧ G₂.Adj b w
      | .inr w, .inl u => u = a ∧ G₂.Adj w b := by rfl

@[simp, grind =]
lemma coalesceSimpleGraph_adj_inl_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (a : V₁) (b : V₂) (u v : V₁) (hu : (Sum.inl u : V₁ ⊕ V₂) ≠ Sum.inr b)
    (hv : (Sum.inl v : V₁ ⊕ V₂) ≠ Sum.inr b) :
    (coalesceSimpleGraph G₁ G₂ a b).Adj ⟨.inl u, hu⟩ ⟨.inl v, hv⟩ ↔ G₁.Adj u v := by rfl

@[simp, grind =]
lemma coalesceSimpleGraph_adj_inr_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (a : V₁) (b : V₂) (w z : V₂) (hw : (Sum.inr w : V₁ ⊕ V₂) ≠ Sum.inr b)
    (hz : (Sum.inr z : V₁ ⊕ V₂) ≠ Sum.inr b) :
    (coalesceSimpleGraph G₁ G₂ a b).Adj ⟨.inr w, hw⟩ ⟨.inr z, hz⟩ ↔ G₂.Adj w z := by rfl

@[simp, grind =]
lemma coalesceSimpleGraph_adj_inl_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (a : V₁) (b : V₂) (u : V₁) (w : V₂) (hu : (Sum.inl u : V₁ ⊕ V₂) ≠ Sum.inr b)
    (hw : (Sum.inr w : V₁ ⊕ V₂) ≠ Sum.inr b) :
    (coalesceSimpleGraph G₁ G₂ a b).Adj ⟨.inl u, hu⟩ ⟨.inr w, hw⟩ ↔
      u = a ∧ G₂.Adj b w := by rfl

@[simp, grind =]
lemma coalesceSimpleGraph_adj_inr_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (a : V₁) (b : V₂) (w : V₂) (u : V₁) (hw : (Sum.inr w : V₁ ⊕ V₂) ≠ Sum.inr b)
    (hu : (Sum.inl u : V₁ ⊕ V₂) ≠ Sum.inr b) :
    (coalesceSimpleGraph G₁ G₂ a b).Adj ⟨.inr w, hw⟩ ⟨.inl u, hu⟩ ↔
      u = a ∧ G₂.Adj w b := by rfl

/-- Decidability of adjacency in `coalesceSimpleGraph`. -/
instance instDecidableRelCoalesceSimpleGraphAdj [DecidableEq V₁]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {a : V₁} {b : V₂} : DecidableRel (coalesceSimpleGraph G₁ G₂ a b).Adj
  | ⟨.inl u, hu⟩, ⟨.inl v, hv⟩ =>
    decidable_of_iff (G₁.Adj u v) (coalesceSimpleGraph_adj_inl_inl G₁ G₂ a b u v hu hv).symm
  | ⟨.inr w, hw⟩, ⟨.inr z, hz⟩ =>
    decidable_of_iff (G₂.Adj w z) (coalesceSimpleGraph_adj_inr_inr G₁ G₂ a b w z hw hz).symm
  | ⟨.inl u, hu⟩, ⟨.inr w, hw⟩ =>
    decidable_of_iff (u = a ∧ G₂.Adj b w)
      (coalesceSimpleGraph_adj_inl_inr G₁ G₂ a b u w hu hw).symm
  | ⟨.inr w, hw⟩, ⟨.inl u, hu⟩ =>
    decidable_of_iff (u = a ∧ G₂.Adj w b)
      (coalesceSimpleGraph_adj_inr_inl G₁ G₂ a b w u hw hu).symm

private def equivCoalesceSum (V₁ : Type*) {V₂ : Type*} (b : V₂) :
    {x : V₁ ⊕ V₂ // x ≠ Sum.inr b} ≃ V₁ ⊕ ↑({w : V₂ | w ≠ b} : Set V₂) where
  toFun
    | ⟨.inl u, _⟩ => .inl u
    | ⟨.inr w, hw⟩ => .inr ⟨w, fun h ↦ hw (congrArg Sum.inr h)⟩
  invFun
    | .inl u => ⟨.inl u, Sum.inl_ne_inr⟩
    | .inr w => ⟨.inr w.1, fun h ↦ w.2 (Sum.inr.inj h)⟩
  left_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr _, _⟩ => rfl
  right_inv
    | .inl _ => rfl
    | .inr ⟨_, _⟩ => rfl

private def equivSumLeftToRight {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (a : V₁) (b : V₂) :
    V₁ ⊕ ↑({w : V₂ | w ≠ b} : Set V₂) ≃ ↑({u : V₁ | u ≠ a} : Set V₁) ⊕ V₂ where
  toFun
    | .inl u => if h : u = a then .inr b else .inl ⟨u, h⟩
    | .inr w => .inr w.1
  invFun
    | .inl u => .inl u.1
    | .inr w => if h : w = b then .inl a else .inr ⟨w, h⟩
  left_inv
    | .inl u => by by_cases h : u = a <;> simp [h]
    | .inr w => by have hw : (w : V₂) ≠ b := w.2; simp [hw]
  right_inv
    | .inl u => by have hu : (u : V₁) ≠ a := u.2; simp [hu]
    | .inr w => by by_cases h : w = b <;> simp [h]

private def equivSumLeftToUnitSum {V₁ V₂ : Type*} [DecidableEq V₁] (a : V₁) (b : V₂) :
    V₁ ⊕ ↑({w : V₂ | w ≠ b} : Set V₂) ≃
      Unit ⊕ (↑({u : V₁ | u ≠ a} : Set V₁) ⊕ ↑({w : V₂ | w ≠ b} : Set V₂)) where
  toFun
    | .inl u => if h : u = a then .inl () else .inr (.inl ⟨u, h⟩)
    | .inr w => .inr (.inr w)
  invFun
    | .inl () => .inl a
    | .inr (.inl u) => .inl u.1
    | .inr (.inr w) => .inr w
  left_inv
    | .inl u => by by_cases h : u = a <;> simp [h]
    | .inr _ => rfl
  right_inv
    | .inl () => by simp
    | .inr (.inl u) => by have hu : (u : V₁) ≠ a := u.2; simp [hu]
    | .inr (.inr _) => rfl

private lemma charmatrix_induce_ne' {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (G : SimpleGraph α) [DecidableRel G.Adj] (a : α) :
    ((G.induce {x : α | x ≠ a}).adjMatrix R).charmatrix =
      (G.adjMatrix R).charmatrix.submatrix
        (Subtype.val : ↑({x : α | x ≠ a} : Set α) → α) Subtype.val := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [Matrix.charmatrix_apply_eq]
  · have hne : (i : α) ≠ (j : α) := fun h ↦ hij (Subtype.ext h)
    simp [Matrix.charmatrix_apply_ne, hij, hne, SimpleGraph.adjMatrix_apply]

/-- **Simple-graph coalescence characteristic polynomial** (Cvetković--Doob--Sachs, Theorem 2.2.3):
over any commutative ring `R`,
`χ(G₁(a) ⋄ G₂(b)) = χ(G₁) * χ(G₂ - b) + χ(G₁ - a) * χ(G₂) - X * χ(G₁ - a) * χ(G₂ - b)`. -/
theorem charpoly_adjMatrix_coalesceSimpleGraph {R : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [CommRing R] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (a : V₁) (b : V₂)
    [DecidableRel (coalesceSimpleGraph G₁ G₂ a b).Adj] :
    ((coalesceSimpleGraph G₁ G₂ a b).adjMatrix R).charpoly =
      (G₁.adjMatrix R).charpoly * ((G₂.induce {w | w ≠ b}).adjMatrix R).charpoly +
        ((G₁.induce {u | u ≠ a}).adjMatrix R).charpoly * (G₂.adjMatrix R).charpoly -
        Polynomial.X * ((G₁.induce {u | u ≠ a}).adjMatrix R).charpoly *
          ((G₂.induce {w | w ≠ b}).adjMatrix R).charpoly := by
  classical
  let B := ↑({w : V₂ | w ≠ b} : Set V₂)
  let A := ↑({u : V₁ | u ≠ a} : Set V₁)
  let e : {x : V₁ ⊕ V₂ // x ≠ Sum.inr b} ≃ V₁ ⊕ B := equivCoalesceSum V₁ b
  let M : Matrix (V₁ ⊕ B) (V₁ ⊕ B) R[X] :=
    ((coalesceSimpleGraph G₁ G₂ a b).adjMatrix R).charmatrix.reindex e e
  have hchar : ((coalesceSimpleGraph G₁ G₂ a b).adjMatrix R).charpoly = M.det := by
    rw [Matrix.charpoly, ← Matrix.det_reindex_self e]
  have hM_inl_inl : ∀ u v : V₁, M (.inl u) (.inl v) = (G₁.adjMatrix R).charmatrix u v := by
    intro u v
    rcases eq_or_ne u v with rfl | huv
    · simp [M, e, equivCoalesceSum, Matrix.charmatrix_apply_eq]
    · have hne : (⟨.inl u, Sum.inl_ne_inr⟩ : {x : V₁ ⊕ V₂ // x ≠ .inr b}) ≠
          ⟨.inl v, Sum.inl_ne_inr⟩ := fun h ↦ huv (Sum.inl.inj (congrArg Subtype.val h))
      simp [M, e, equivCoalesceSum, Matrix.charmatrix_apply_ne, huv, hne,
        SimpleGraph.adjMatrix_apply]
  have hM_inr_inr : ∀ w z : B,
      M (.inr w) (.inr z) = ((G₂.induce {w | w ≠ b}).adjMatrix R).charmatrix w z := by
    intro w z
    rcases eq_or_ne w z with rfl | hwz
    · simp [M, e, equivCoalesceSum, Matrix.charmatrix_apply_eq]
    · have hne : (⟨.inr w.1, fun h ↦ w.2 (Sum.inr.inj h)⟩ :
          {x : V₁ ⊕ V₂ // x ≠ .inr b}) ≠
          ⟨.inr z.1, fun h ↦ z.2 (Sum.inr.inj h)⟩ := fun h ↦
        hwz (Subtype.ext (Sum.inr.inj (congrArg Subtype.val h)))
      have hwz' : w.1 ≠ z.1 := fun h ↦ hwz (Subtype.ext h)
      simp [M, e, equivCoalesceSum, Matrix.charmatrix_apply_ne, hwz, hne,
        SimpleGraph.adjMatrix_apply]
  have hM_inl_inr : ∀ (u : V₁) (w : B),
      M (.inl u) (.inr w) = if u = a then (G₂.adjMatrix R).charmatrix b w.1 else 0 := fun u w ↦ by
    have hbw : b ≠ w.1 := w.2.symm
    have hne : e.symm (.inl u) ≠ e.symm (.inr w) := fun h ↦
      Sum.inl_ne_inr (congrArg Subtype.val h)
    by_cases hua : u = a <;>
      simp [hua, M, e, equivCoalesceSum, Matrix.charmatrix_apply_ne, hbw,
        SimpleGraph.adjMatrix_apply]
  have hM_inr_inl : ∀ (w : B) (u : V₁),
      M (.inr w) (.inl u) = if u = a then (G₂.adjMatrix R).charmatrix w.1 b else 0 := fun w u ↦ by
    have hwb : w.1 ≠ b := w.2
    have hne : e.symm (.inr w) ≠ e.symm (.inl u) := fun h ↦
      Sum.inr_ne_inl (congrArg Subtype.val h)
    by_cases hua : u = a <;>
      simp [hua, M, e, equivCoalesceSum, Matrix.charmatrix_apply_ne, hwb,
        SimpleGraph.adjMatrix_apply]
  let r₁ : V₁ ⊕ B → R[X] := Sum.elim ((G₁.adjMatrix R).charmatrix a) (fun _ ↦ 0)
  let r₂ : V₁ ⊕ B → R[X] := Sum.elim (Pi.single a (Polynomial.X : R[X]))
    (fun w ↦ (G₂.adjMatrix R).charmatrix b w.1)
  let r₃ : V₁ ⊕ B → R[X] := Pi.single (.inl a) (-Polynomial.X : R[X])
  have hrow : M (.inl a) = r₁ + (r₂ + r₃) := by
    ext (v | w)
    · rw [hM_inl_inl]
      rcases eq_or_ne v a with rfl | hva
      · simp [r₁, r₂, r₃, Matrix.charmatrix_apply_eq]
      · simp [r₁, r₂, r₃, hva, hva.symm]
    · rw [hM_inl_inr, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      simp [r₁, r₂, r₃]
  have hsplit : M.det = (M.updateRow (.inl a) r₁).det +
      (M.updateRow (.inl a) r₂).det + (M.updateRow (.inl a) r₃).det := by
    have h1 : M.det = (M.updateRow (.inl a) r₁).det + (M.updateRow (.inl a) (r₂ + r₃)).det := by
      conv_lhs => rw [← Matrix.updateRow_eq_self M (.inl a), hrow]
      exact Matrix.det_updateRow_add M (.inl a) r₁ (r₂ + r₃)
    rw [h1, Matrix.det_updateRow_add M (.inl a) r₂ r₃, add_assoc]
  have hM1 : M.updateRow (.inl a) r₁ =
      Matrix.fromBlocks (G₁.adjMatrix R).charmatrix 0
        (Matrix.of fun w u ↦ M (.inr w) (.inl u))
        ((G₂.induce {w | w ≠ b}).adjMatrix R).charmatrix := by
    ext (u | w) (v | z)
    · rcases eq_or_ne u a with rfl | hua
      · simp [r₁]
      · simp [hua, hM_inl_inl]
    · rcases eq_or_ne u a with rfl | hua
      · simp [r₁]
      · simp [hua, hM_inl_inr]
    · simp
    · simp [hM_inr_inr]
  have hdet1 : (M.updateRow (.inl a) r₁).det =
      (G₁.adjMatrix R).charpoly * ((G₂.induce {w | w ≠ b}).adjMatrix R).charpoly := by
    rw [hM1, Matrix.det_fromBlocks_zero₁₂, Matrix.charpoly, Matrix.charpoly]
  let e₂ : V₁ ⊕ B ≃ A ⊕ V₂ := equivSumLeftToRight a b
  have hM2 : (M.updateRow (.inl a) r₂).reindex e₂ e₂ =
      Matrix.fromBlocks
        ((G₁.induce {u | u ≠ a}).adjMatrix R).charmatrix
        (Matrix.of fun u z ↦ if z = b then (G₁.adjMatrix R).charmatrix u.1 a else 0)
        0
        (G₂.adjMatrix R).charmatrix := by
    ext (u | w) (v | z)
    · have hu : u.1 ≠ a := u.2; have hv : v.1 ≠ a := v.2
      simp [e₂, equivSumLeftToRight, hu, hM_inl_inl, charmatrix_induce_ne']
    · have hu : u.1 ≠ a := u.2
      by_cases hzb : z = b
      · subst hzb; simp [e₂, equivSumLeftToRight, hu, hM_inl_inl]
      · simp [e₂, equivSumLeftToRight, hu, hzb, hM_inl_inr]
    · have hv : v.1 ≠ a := v.2
      by_cases hwb : w = b
      · subst hwb; simp [e₂, equivSumLeftToRight, hv, r₂]
      · simp [e₂, equivSumLeftToRight, hv, hwb, hM_inr_inl]
    · by_cases hwb : w = b <;> by_cases hzb : z = b
      · subst hwb; subst hzb; simp [e₂, equivSumLeftToRight, r₂, Matrix.charmatrix_apply_eq]
      · subst hwb; simp [e₂, equivSumLeftToRight, hzb, r₂]
      · subst hzb; simp [e₂, equivSumLeftToRight, hwb, hM_inr_inl]
      · simp [e₂, equivSumLeftToRight, hwb, hzb, hM_inr_inr, charmatrix_induce_ne']
  have hdet2 : (M.updateRow (.inl a) r₂).det =
      ((G₁.induce {u | u ≠ a}).adjMatrix R).charpoly * (G₂.adjMatrix R).charpoly := by
    rw [← Matrix.det_reindex_self e₂, hM2, Matrix.det_fromBlocks_zero₂₁,
      Matrix.charpoly, Matrix.charpoly]
  let e₃ : V₁ ⊕ B ≃ Unit ⊕ (A ⊕ B) := equivSumLeftToUnitSum a b
  have hM3 : (M.updateRow (.inl a) r₃).reindex e₃ e₃ =
      Matrix.fromBlocks
        (Matrix.of fun _ _ : Unit ↦ (-Polynomial.X : R[X]))
        0
        (Matrix.of fun y (_ : Unit) ↦ match y with
          | .inl u => M (.inl u.1) (.inl a)
          | .inr w => M (.inr w) (.inl a))
        (Matrix.fromBlocks
          ((G₁.induce {u | u ≠ a}).adjMatrix R).charmatrix 0 0
          ((G₂.induce {w | w ≠ b}).adjMatrix R).charmatrix) := by
    ext (⟨⟩ | (u | w)) (⟨⟩ | (v | z))
    · simp [e₃, equivSumLeftToUnitSum, r₃]
    · have hv : v.1 ≠ a := v.2; simp [e₃, equivSumLeftToUnitSum, hv, r₃]
    · simp [e₃, equivSumLeftToUnitSum, r₃]
    · have hu : u.1 ≠ a := u.2; simp [e₃, equivSumLeftToUnitSum, hu]
    · have hu : u.1 ≠ a := u.2; have hv : v.1 ≠ a := v.2
      simp [e₃, equivSumLeftToUnitSum, hu, hM_inl_inl, charmatrix_induce_ne']
    · have hu : u.1 ≠ a := u.2; simp [e₃, equivSumLeftToUnitSum, hu, hM_inl_inr]
    · simp [e₃, equivSumLeftToUnitSum]
    · have hv : v.1 ≠ a := v.2; simp [e₃, equivSumLeftToUnitSum, hv, hM_inr_inl]
    · simp [e₃, equivSumLeftToUnitSum, hM_inr_inr]
  have hdet3 : (M.updateRow (.inl a) r₃).det =
      -(Polynomial.X * ((G₁.induce {u | u ≠ a}).adjMatrix R).charpoly *
        ((G₂.induce {w | w ≠ b}).adjMatrix R).charpoly) := by
    rw [← Matrix.det_reindex_self e₃, hM3, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_unique, Matrix.det_fromBlocks_zero₁₂, Matrix.charpoly, Matrix.charpoly]
    change (-Polynomial.X) * _ = _
    ring
  rw [hchar, hsplit, hdet1, hdet2, hdet3]
  ring

end SimpleGraphCoalescence

/-! ### 2. Hypergraph Coalescence and Theorem 8.2 -/

section HypergraphCoalescence

variable {V₁ E₁ V₂ E₂ : Type*}

/-- Vertex-identification map `V₁ ⊕ V₂ → {x : V₁ ⊕ V₂ // x ≠ Sum.inr v}` sending `Sum.inr v`
to `Sum.inl u` and preserving all other elements. -/
noncomputable def coalesceMap (u : V₁) (v : V₂) :
    V₁ ⊕ V₂ → {x : V₁ ⊕ V₂ // x ≠ Sum.inr v}
  | .inl x => ⟨.inl x, Sum.inl_ne_inr⟩
  | .inr y =>
    let _ := Classical.decEq V₂
    if h : y = v then ⟨.inl u, Sum.inl_ne_inr⟩
    else ⟨.inr y, fun hc ↦ h (Sum.inr.inj hc)⟩

/-- Definitional unfolding of `coalesceMap`. -/
lemma coalesceMap_def (u : V₁) (v : V₂) :
    coalesceMap u v = fun
      | .inl x => ⟨.inl x, Sum.inl_ne_inr⟩
      | .inr y =>
        let _ := Classical.decEq V₂
        if h : y = v then ⟨.inl u, Sum.inl_ne_inr⟩
        else ⟨.inr y, fun hc ↦ h (Sum.inr.inj hc)⟩ := by rfl

@[simp, grind =]
lemma coalesceMap_inl (u : V₁) (v : V₂) (x : V₁) :
    coalesceMap u v (.inl x) = ⟨.inl x, Sum.inl_ne_inr⟩ := by rfl

@[simp, grind =]
lemma coalesceMap_inr_self (u : V₁) (v : V₂) :
    coalesceMap u v (.inr v) = ⟨.inl u, Sum.inl_ne_inr⟩ := by
  rw [coalesceMap_def]
  dsimp only
  split_ifs with h
  · rfl
  · exact (h rfl).elim

@[simp, grind =]
lemma coalesceMap_inr_of_ne (u : V₁) {v y : V₂} (hy : y ≠ v) :
    coalesceMap u v (.inr y) = ⟨.inr y, fun h ↦ hy (Sum.inr.inj h)⟩ := by
  rw [coalesceMap_def]
  dsimp only
  split_ifs with h
  · exact (hy h).elim
  · rfl

/-- Left vertex embedding `V₁ ↪ {x : V₁ ⊕ V₂ // x ≠ Sum.inr v}` induced by `coalesceMap u v`. -/
def coalesceInlEmb (_u : V₁) (v : V₂) :
    V₁ ↪ {x : V₁ ⊕ V₂ // x ≠ Sum.inr v} where
  toFun x := ⟨.inl x, Sum.inl_ne_inr⟩
  inj' _ _ h := Sum.inl.inj (congrArg Subtype.val h)

/-- Right vertex embedding `V₂ ↪ {x : V₁ ⊕ V₂ // x ≠ Sum.inr v}` induced by `coalesceMap u v`. -/
noncomputable def coalesceInrEmb (u : V₁) (v : V₂) :
    V₂ ↪ {x : V₁ ⊕ V₂ // x ≠ Sum.inr v} where
  toFun y := coalesceMap u v (.inr y)
  inj' y₁ y₂ h := by
    classical
    dsimp only at h
    by_cases h1 : y₁ = v <;> by_cases h2 : y₂ = v
    · exact h1.trans h2.symm
    · rw [h1, coalesceMap_inr_self, coalesceMap_inr_of_ne u h2] at h
      exact absurd (congrArg Subtype.val h) Sum.inl_ne_inr
    · rw [coalesceMap_inr_of_ne u h1, h2, coalesceMap_inr_self] at h
      exact absurd (congrArg Subtype.val h).symm Sum.inl_ne_inr
    · rw [coalesceMap_inr_of_ne u h1, coalesceMap_inr_of_ne u h2] at h
      exact Sum.inr.inj (congrArg Subtype.val h)

@[simp, grind =]
lemma coalesceInlEmb_apply (u : V₁) (v : V₂) (x : V₁) :
    coalesceInlEmb u v x = coalesceMap u v (.inl x) := by rfl

@[simp, grind =]
lemma coalesceInrEmb_apply (u : V₁) (v : V₂) (y : V₂) :
    coalesceInrEmb u v y = coalesceMap u v (.inr y) := by rfl

private lemma coalesceInlEmb_eq_coalesceInrEmb_iff {u x : V₁} {v y : V₂} :
    coalesceInlEmb u v x = coalesceInrEmb u v y ↔ x = u ∧ y = v := by
  classical
  by_cases hy : y = v
  · subst hy
    simp only [coalesceInlEmb_apply, coalesceInrEmb_apply, coalesceMap_inl,
      coalesceMap_inr_self, Subtype.mk.injEq, Sum.inl.injEq, and_true]
  · simp only [coalesceInlEmb_apply, coalesceInrEmb_apply, coalesceMap_inl,
      coalesceMap_inr_of_ne u hy, Subtype.mk.injEq, reduceCtorEq, false_iff, not_and]
    exact fun _ h ↦ hy h

/-- The coalescence $H_1(u) \diamond H_2(v)$ of two multi-hypergraphs `H₁` and `H₂` obtained by
identifying vertex `v ∈ H₂.verts` with `u ∈ H₁.verts`. -/
noncomputable def coalesceHypergraph (H₁ : MultiHypergraph V₁ E₁)
    (H₂ : MultiHypergraph V₂ E₂) (u : V₁) (v : V₂)
    (_hu : u ∈ H₁.verts) (_hv : v ∈ H₂.verts) :
    MultiHypergraph {x : V₁ ⊕ V₂ // x ≠ Sum.inr v} (E₁ ⊕ E₂) where
  verts :=
    let _ := Classical.decEq V₁
    let _ := Classical.decEq V₂
    (disjointUnion H₁ H₂).verts.image (coalesceMap u v)
  edges := H₁.edges.disjSum H₂.edges
  inc
    | .inl e => (H₁.inc e).map (coalesceInlEmb u v)
    | .inr e => (H₂.inc e).map (coalesceInrEmb u v)
  inc_subset_verts := by
    classical
    rintro (e | e) he z hz
    · rw [Finset.mem_map] at hz
      rcases hz with ⟨x, hx, rfl⟩
      rw [Finset.mem_image]
      exact ⟨.inl x, Finset.inl_mem_disjSum.mpr
        (H₁.inc_subset_verts (Finset.inl_mem_disjSum.mp he) hx), rfl⟩
    · rw [Finset.mem_map] at hz
      rcases hz with ⟨y, hy, rfl⟩
      rw [Finset.mem_image]
      exact ⟨.inr y, Finset.inr_mem_disjSum.mpr
        (H₂.inc_subset_verts (Finset.inr_mem_disjSum.mp he) hy), rfl⟩
  inc_eq_empty_of_notMem := by
    rintro (e | e) he
    · have he1 : e ∉ H₁.edges := fun h ↦ he (Finset.inl_mem_disjSum.mpr h)
      dsimp only
      rw [H₁.inc_eq_empty_of_notMem he1, Finset.map_empty]
    · have he2 : e ∉ H₂.edges := fun h ↦ he (Finset.inr_mem_disjSum.mpr h)
      dsimp only
      rw [H₂.inc_eq_empty_of_notMem he2, Finset.map_empty]

/-- Definitional unfolding of `coalesceHypergraph`. -/
lemma coalesceHypergraph_def (H₁ : MultiHypergraph V₁ E₁) (H₂ : MultiHypergraph V₂ E₂)
    (u : V₁) (v : V₂) (hu : u ∈ H₁.verts) (hv : v ∈ H₂.verts) :
    (coalesceHypergraph H₁ H₂ u v hu hv).verts =
        (let _ := Classical.decEq V₁; let _ := Classical.decEq V₂
         (disjointUnion H₁ H₂).verts.image (coalesceMap u v)) ∧
      (coalesceHypergraph H₁ H₂ u v hu hv).edges = H₁.edges.disjSum H₂.edges ∧
      (∀ e : E₁, (coalesceHypergraph H₁ H₂ u v hu hv).inc (.inl e) =
        (H₁.inc e).map (coalesceInlEmb u v)) ∧
      (∀ e : E₂, (coalesceHypergraph H₁ H₂ u v hu hv).inc (.inr e) =
        (H₂.inc e).map (coalesceInrEmb u v)) := by
  exact ⟨rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =]
lemma coalesceHypergraph_verts (H₁ : MultiHypergraph V₁ E₁) (H₂ : MultiHypergraph V₂ E₂)
    (u : V₁) (v : V₂) (hu : u ∈ H₁.verts) (hv : v ∈ H₂.verts) :
    (coalesceHypergraph H₁ H₂ u v hu hv).verts =
      let _ := Classical.decEq V₁; let _ := Classical.decEq V₂
      (disjointUnion H₁ H₂).verts.image (coalesceMap u v) := by rfl

@[simp, grind =]
lemma coalesceHypergraph_edges (H₁ : MultiHypergraph V₁ E₁) (H₂ : MultiHypergraph V₂ E₂)
    (u : V₁) (v : V₂) (hu : u ∈ H₁.verts) (hv : v ∈ H₂.verts) :
    (coalesceHypergraph H₁ H₂ u v hu hv).edges = H₁.edges.disjSum H₂.edges := by rfl

@[simp, grind =]
lemma coalesceHypergraph_inc_inl (H₁ : MultiHypergraph V₁ E₁) (H₂ : MultiHypergraph V₂ E₂)
    (u : V₁) (v : V₂) (hu : u ∈ H₁.verts) (hv : v ∈ H₂.verts) (e : E₁) :
    (coalesceHypergraph H₁ H₂ u v hu hv).inc (.inl e) =
      (H₁.inc e).map (coalesceInlEmb u v) := by rfl

@[simp, grind =]
lemma coalesceHypergraph_inc_inr (H₁ : MultiHypergraph V₁ E₁) (H₂ : MultiHypergraph V₂ E₂)
    (u : V₁) (v : V₂) (hu : u ∈ H₁.verts) (hv : v ∈ H₂.verts) (e : E₂) :
    (coalesceHypergraph H₁ H₂ u v hu hv).inc (.inr e) =
      (H₂.inc e).map (coalesceInrEmb u v) := by rfl

@[grind =]
lemma mem_coalesceHypergraph_verts_iff (H₁ : MultiHypergraph V₁ E₁) (H₂ : MultiHypergraph V₂ E₂)
    (u : V₁) (v : V₂) (hu : u ∈ H₁.verts) (hv : v ∈ H₂.verts)
    (z : {x : V₁ ⊕ V₂ // x ≠ Sum.inr v}) :
    z ∈ (coalesceHypergraph H₁ H₂ u v hu hv).verts ↔
      match z.1 with
      | .inl x => x ∈ H₁.verts
      | .inr y => y ∈ H₂.verts := by
  classical
  rw [coalesceHypergraph_verts, Subsingleton.elim (Classical.decEq V₁) inferInstance,
    Subsingleton.elim (Classical.decEq V₂) inferInstance, Finset.mem_image]
  rcases z with ⟨x | y, hz⟩
  · constructor
    · rintro ⟨a | b, ha, hmap⟩
      · have hx : a = x := Sum.inl.inj (congrArg Subtype.val hmap)
        exact hx ▸ Finset.inl_mem_disjSum.mp ha
      · by_cases hbv : b = v
        · subst hbv
          rw [coalesceMap_inr_self] at hmap
          exact (Sum.inl.inj (congrArg Subtype.val hmap)) ▸ hu
        · rw [coalesceMap_inr_of_ne u hbv] at hmap
          exact absurd (congrArg Subtype.val hmap) Sum.inr_ne_inl
    · intro hx
      exact ⟨.inl x, Finset.inl_mem_disjSum.mpr hx, rfl⟩
  · have hyv : y ≠ v := fun h ↦ hz (congrArg Sum.inr h)
    constructor
    · rintro ⟨a | b, ha, hmap⟩
      · rw [coalesceMap_inl] at hmap
        exact absurd (congrArg Subtype.val hmap) Sum.inl_ne_inr
      · by_cases hbv : b = v
        · subst hbv
          rw [coalesceMap_inr_self] at hmap
          exact absurd (congrArg Subtype.val hmap) Sum.inl_ne_inr
        · rw [coalesceMap_inr_of_ne u hbv] at hmap
          have hyb : b = y := Sum.inr.inj (congrArg Subtype.val hmap)
          exact hyb ▸ Finset.inr_mem_disjSum.mp ha
    · intro hy
      exact ⟨.inr y, Finset.inr_mem_disjSum.mpr hy, coalesceMap_inr_of_ne u hyv⟩

private lemma exists_ne_of_two_le_card {α : Type*} (s : Finset α) (a : α) (hc : 2 ≤ #s) :
    ∃ y ∈ s, y ≠ a := by
  classical
  have hpos : 0 < #(s.erase a) := by
    by_cases ha : a ∈ s
    · rw [Finset.card_erase_of_mem ha]; omega
    · rw [Finset.erase_eq_self.mpr ha]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  exact ⟨y, (Finset.mem_erase.mp hy).2, (Finset.mem_erase.mp hy).1⟩

private lemma map_inr_ne_map_inl_of_two_le {u : V₁} {v : V₂} {B : Finset V₂}
    {A : Finset V₁} (hc : 2 ≤ #B) :
    B.map (coalesceInrEmb u v) ≠ A.map (coalesceInlEmb u v) := by
  intro heq
  obtain ⟨y, hy, hyv⟩ := exists_ne_of_two_le_card B v hc
  have hm : coalesceInrEmb u v y ∈ A.map (coalesceInlEmb u v) :=
    heq ▸ Finset.mem_map.mpr ⟨y, hy, rfl⟩
  rw [Finset.mem_map] at hm
  rcases hm with ⟨_, _, hxy⟩
  exact hyv (coalesceInlEmb_eq_coalesceInrEmb_iff.mp hxy).2

/-- Coalescence of two simple multi-hypergraphs is simple. -/
theorem isSimple_coalesceHypergraph {H₁ : MultiHypergraph V₁ E₁} {H₂ : MultiHypergraph V₂ E₂}
    (hH₁ : IsSimple H₁) (hH₂ : IsSimple H₂) {u : V₁} {v : V₂}
    (hu : u ∈ H₁.verts) (hv : v ∈ H₂.verts) :
    IsSimple (coalesceHypergraph H₁ H₂ u v hu hv) := by
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
  · rcases e with e | e
    · rw [coalesceHypergraph_inc_inl, Finset.card_map]
      exact hH₁.1 (Finset.inl_mem_disjSum.mp he)
    · rw [coalesceHypergraph_inc_inr, Finset.card_map]
      exact hH₂.1 (Finset.inr_mem_disjSum.mp he)
  · rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂
    · rw [coalesceHypergraph_inc_inl, coalesceHypergraph_inc_inl] at heq
      exact congrArg Sum.inl (hH₁.2 (Finset.inl_mem_disjSum.mp he₁)
        (Finset.inl_mem_disjSum.mp he₂) ((Finset.map_inj (f := coalesceInlEmb u v)).mp heq))
    · rw [coalesceHypergraph_inc_inl, coalesceHypergraph_inc_inr] at heq
      exact absurd heq.symm (map_inr_ne_map_inl_of_two_le (hH₂.1 (Finset.inr_mem_disjSum.mp he₂)))
    · rw [coalesceHypergraph_inc_inr, coalesceHypergraph_inc_inl] at heq
      exact absurd heq (map_inr_ne_map_inl_of_two_le (hH₂.1 (Finset.inr_mem_disjSum.mp he₁)))
    · rw [coalesceHypergraph_inc_inr, coalesceHypergraph_inc_inr] at heq
      exact congrArg Sum.inr (hH₂.2 (Finset.inr_mem_disjSum.mp he₁)
        (Finset.inr_mem_disjSum.mp he₂) ((Finset.map_inj (f := coalesceInrEmb u v)).mp heq))

private lemma mem_unifiedIndex_coalesce_inl {H₁ : MultiHypergraph V₁ E₁}
    {H₂ : MultiHypergraph V₂ E₂} {u : V₁} {v : V₂} (hu : u ∈ H₁.verts) (hv : v ∈ H₂.verts)
    {S : Finset V₁} (hS : S ∈ unifiedIndex H₁) :
    S.map (coalesceInlEmb u v) ∈ unifiedIndex (coalesceHypergraph H₁ H₂ u v hu hv) := by
  rw [mem_unifiedIndex_iff] at hS ⊢
  rcases hS with ⟨x, hx, rfl⟩ | ⟨e, he, hSne, hSsub⟩
  · left
    refine ⟨coalesceInlEmb u v x, ?_, Finset.map_singleton _ _⟩
    rw [mem_coalesceHypergraph_verts_iff]
    exact hx
  · right
    refine ⟨.inl e, Finset.inl_mem_disjSum.mpr he, Finset.Nonempty.map hSne, ?_⟩
    rw [coalesceHypergraph_inc_inl, Finset.map_ssubset_map]
    exact hSsub

private lemma mem_unifiedIndex_coalesce_inr {H₁ : MultiHypergraph V₁ E₁}
    {H₂ : MultiHypergraph V₂ E₂} {u : V₁} {v : V₂} (hu : u ∈ H₁.verts) (hv : v ∈ H₂.verts)
    {S : Finset V₂} (hS : S ∈ unifiedIndex H₂) :
    S.map (coalesceInrEmb u v) ∈ unifiedIndex (coalesceHypergraph H₁ H₂ u v hu hv) := by
  rw [mem_unifiedIndex_iff] at hS ⊢
  rcases hS with ⟨y, hy, rfl⟩ | ⟨e, he, hSne, hSsub⟩
  · left
    refine ⟨coalesceInrEmb u v y, ?_, Finset.map_singleton _ _⟩
    rw [mem_coalesceHypergraph_verts_iff]
    by_cases hyv : y = v
    · subst hyv
      simpa using hu
    · simp [coalesceMap_inr_of_ne u hyv, hy]
  · right
    refine ⟨.inr e, Finset.inr_mem_disjSum.mpr he, Finset.Nonempty.map hSne, ?_⟩
    rw [coalesceHypergraph_inc_inr, Finset.map_ssubset_map]
    exact hSsub

private noncomputable def coalesceLeftPreimage {H₁ : MultiHypergraph V₁ E₁}
    {H₂ : MultiHypergraph V₂ E₂} {u : V₁} {v : V₂} {hu : u ∈ H₁.verts} {hv : v ∈ H₂.verts}
    (T : unifiedIndex (coalesceHypergraph H₁ H₂ u v hu hv)) : Finset V₁ :=
  @Finset.filter V₁ (fun x ↦ coalesceInlEmb u v x ∈ T.1) (Classical.decPred _) H₁.verts

private noncomputable def coalesceRightPreimage {H₁ : MultiHypergraph V₁ E₁}
    {H₂ : MultiHypergraph V₂ E₂} {u : V₁} {v : V₂} {hu : u ∈ H₁.verts} {hv : v ∈ H₂.verts}
    (T : unifiedIndex (coalesceHypergraph H₁ H₂ u v hu hv)) : Finset V₂ :=
  @Finset.filter V₂ (fun y ↦ coalesceInrEmb u v y ∈ T.1) (Classical.decPred _) H₂.verts

private lemma coalesce_left_pullback {H₁ : MultiHypergraph V₁ E₁}
    {H₂ : MultiHypergraph V₂ E₂} {u : V₁} {v : V₂} (hu : u ∈ H₁.verts) (hv : v ∈ H₂.verts)
    {T : unifiedIndex (coalesceHypergraph H₁ H₂ u v hu hv)}
    (h : ∀ z ∈ T.1, ∃ x', z = ⟨.inl x', Sum.inl_ne_inr⟩) :
    coalesceLeftPreimage T ∈ unifiedIndex H₁ ∧
      (coalesceLeftPreimage T).map (coalesceInlEmb u v) = T.1 := by
  classical
  let S₁ := coalesceLeftPreimage T
  have hS₁_eq : S₁ = H₁.verts.filter fun x ↦ coalesceInlEmb u v x ∈ T.1 := by
    dsimp only [S₁, coalesceLeftPreimage]
    rw [Subsingleton.elim (Classical.decPred _) inferInstance]
  have hS₁_map : S₁.map (coalesceInlEmb u v) = T.1 := by
    rw [hS₁_eq]
    ext z
    rcases z with ⟨x | y, hz⟩
    · simp only [Finset.mem_map, coalesceInlEmb_apply, coalesceMap_inl, Subtype.mk.injEq,
        Sum.inl.injEq, exists_eq_right, Finset.mem_filter]
      exact ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨(mem_coalesceHypergraph_verts_iff _ _ _ _ hu hv
        ⟨.inl x, Sum.inl_ne_inr⟩).mp (subset_verts_of_mem_unifiedIndex T.2 h1), h1⟩⟩
    · refine iff_of_false (fun hm ↦ ?_) (fun h1 ↦ ?_)
      · rcases Finset.mem_map.mp hm with ⟨_, _, hcon⟩
        exact Sum.inl_ne_inr (congrArg Subtype.val hcon)
      · obtain ⟨x', hx'⟩ := h _ h1
        exact Sum.inr_ne_inl (congrArg Subtype.val hx')
  have hS₁_mem : S₁ ∈ unifiedIndex H₁ := by
    rcases mem_unifiedIndex_iff.mp T.2 with ⟨z, hz, hT⟩ | ⟨e, he, _, hTsub⟩
    · rcases z with ⟨x | y, hz'⟩
      · have hx : x ∈ H₁.verts := (mem_coalesceHypergraph_verts_iff _ _ _ _ hu hv _).mp hz
        have hS₁ : S₁ = {x} := by
          rw [hS₁_eq]
          ext w
          simp only [Finset.mem_filter, hT, Finset.mem_singleton, coalesceInlEmb_apply,
            coalesceMap_inl, Subtype.mk.injEq, Sum.inl.injEq]
          exact ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨h1 ▸ hx, h1⟩⟩
        rw [hS₁]
        exact singleton_mem_unifiedIndex_iff.mpr hx
      · obtain ⟨x', hx'⟩ := h _ (hT ▸ Finset.mem_singleton_self _)
        exact absurd (congrArg Subtype.val hx') Sum.inr_ne_inl
    · rcases e with e₁ | e₂
      · have he₁ : e₁ ∈ H₁.edges := Finset.inl_mem_disjSum.mp he
        refine mem_unifiedIndex_iff.mpr (Or.inr ⟨e₁, he₁, ?_, ?_⟩)
        · obtain ⟨z, hz⟩ := nonempty_of_mem_unifiedIndex T.2
          obtain ⟨x, rfl⟩ := h _ hz
          rw [hS₁_eq]
          exact ⟨x, Finset.mem_filter.mpr ⟨(mem_coalesceHypergraph_verts_iff _ _ _ _ hu hv
            ⟨.inl x, Sum.inl_ne_inr⟩).mp (subset_verts_of_mem_unifiedIndex T.2 hz), hz⟩⟩
        · rw [← Finset.map_ssubset_map (f := coalesceInlEmb u v), hS₁_map]
          exact hTsub
      · have hT_eq : T.1 = {⟨.inl u, Sum.inl_ne_inr⟩} := by
          have hsub : T.1 ⊆ {⟨.inl u, Sum.inl_ne_inr⟩} := fun z hz ↦ by
            obtain ⟨x, rfl⟩ := h z hz
            have h1 := hTsub.subset hz
            rw [coalesceHypergraph_inc_inr, Finset.mem_map] at h1
            rcases h1 with ⟨y, _, hyx⟩
            have hxu := (coalesceInlEmb_eq_coalesceInrEmb_iff.mp hyx.symm).1
            simp [hxu]
          exact (Finset.subset_singleton_iff.mp hsub).resolve_left
            (nonempty_of_mem_unifiedIndex T.2).ne_empty
        have hS₁ : S₁ = {u} := by
          rw [hS₁_eq]
          ext x
          simp only [Finset.mem_filter, hT_eq, Finset.mem_singleton, coalesceInlEmb_apply,
            coalesceMap_inl, Subtype.mk.injEq, Sum.inl.injEq]
          exact ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨h1 ▸ hu, h1⟩⟩
        rw [hS₁]
        exact singleton_mem_unifiedIndex_iff.mpr hu
  exact ⟨hS₁_mem, hS₁_map⟩

private lemma coalesce_right_pullback {H₁ : MultiHypergraph V₁ E₁}
    {H₂ : MultiHypergraph V₂ E₂} {u : V₁} {v : V₂} (hu : u ∈ H₁.verts) (hv : v ∈ H₂.verts)
    {T : unifiedIndex (coalesceHypergraph H₁ H₂ u v hu hv)}
    (h : ¬ ∀ z ∈ T.1, ∃ x', z = ⟨.inl x', Sum.inl_ne_inr⟩) :
    coalesceRightPreimage T ∈ unifiedIndex H₂ ∧
      (coalesceRightPreimage T).map (coalesceInrEmb u v) = T.1 ∧
      coalesceRightPreimage T ≠ {v} := by
  classical
  let S₂ := coalesceRightPreimage T
  have hS₂_eq : S₂ = H₂.verts.filter fun y ↦ coalesceInrEmb u v y ∈ T.1 := by
    dsimp only [S₂, coalesceRightPreimage]
    rw [Subsingleton.elim (Classical.decPred _) inferInstance]
  have hS₂_map : S₂.map (coalesceInrEmb u v) = T.1 := by
    rw [hS₂_eq]
    ext z
    constructor
    · intro hm
      rw [Finset.mem_map] at hm
      rcases hm with ⟨y, hy, rfl⟩
      exact (Finset.mem_filter.mp hy).2
    · intro hz
      rcases z with ⟨x | y, hz'⟩
      · have hnex := h
        push Not at hnex
        obtain ⟨z', hz'T, hz'not⟩ := hnex
        rcases mem_unifiedIndex_iff.mp T.2 with ⟨w, _, hT⟩ | ⟨e, he, _, hTsub⟩
        · rw [hT, Finset.mem_singleton] at hz hz'T
          exact absurd (hz'T.trans hz.symm) (hz'not x)
        · rcases e with e₁ | e₂
          · have h1 := hTsub.subset hz'T
            rw [coalesceHypergraph_inc_inl, Finset.mem_map] at h1
            rcases h1 with ⟨x', _, hx'⟩
            exact absurd hx'.symm (hz'not x')
          · have h1 := hTsub.subset hz
            rw [coalesceHypergraph_inc_inr, Finset.mem_map] at h1
            rcases h1 with ⟨y, _, hy⟩
            have hxu := (coalesceInlEmb_eq_coalesceInrEmb_iff.mp hy.symm).1
            subst hxu
            exact Finset.mem_map.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, by simpa using hz⟩, by simp⟩
      · have hyv : y ≠ v := fun hc ↦ hz' (congrArg Sum.inr hc)
        have hyV : y ∈ H₂.verts :=
          (mem_coalesceHypergraph_verts_iff _ _ _ _ hu hv _).mp
            (subset_verts_of_mem_unifiedIndex T.2 hz)
        exact Finset.mem_map.mpr ⟨y, Finset.mem_filter.mpr ⟨hyV, by
          simpa [coalesceMap_inr_of_ne u hyv] using hz⟩, by simp [coalesceMap_inr_of_ne u hyv]⟩
  have hS₂_mem : S₂ ∈ unifiedIndex H₂ := by
    rcases mem_unifiedIndex_iff.mp T.2 with ⟨z, hz, hT⟩ | ⟨e, he, _, hTsub⟩
    · rcases z with ⟨x | y, hz'⟩
      · exfalso
        exact h fun z' hz' ↦ ⟨x, by rw [hT, Finset.mem_singleton] at hz'; exact hz'⟩
      · have hyV : y ∈ H₂.verts := (mem_coalesceHypergraph_verts_iff _ _ _ _ hu hv _).mp hz
        have hyv : y ≠ v := fun hc ↦ hz' (congrArg Sum.inr hc)
        have hS₂ : S₂ = {y} := by
          apply (Finset.map_inj (f := coalesceInrEmb u v)).mp
          rw [hS₂_map, hT, Finset.map_singleton]
          simp [coalesceMap_inr_of_ne u hyv]
        rw [hS₂]
        exact singleton_mem_unifiedIndex_iff.mpr hyV
    · rcases e with e₁ | e₂
      · exfalso
        exact h fun z' hz' ↦ by
          have h1 := hTsub.subset hz'
          rw [coalesceHypergraph_inc_inl, Finset.mem_map] at h1
          rcases h1 with ⟨x', _, rfl⟩
          exact ⟨x', rfl⟩
      · have he₂ : e₂ ∈ H₂.edges := Finset.inr_mem_disjSum.mp he
        refine mem_unifiedIndex_iff.mpr (Or.inr ⟨e₂, he₂, ?_, ?_⟩)
        · obtain ⟨z, hz⟩ := nonempty_of_mem_unifiedIndex T.2
          have hz' := hS₂_map ▸ hz
          rw [Finset.mem_map] at hz'
          rcases hz' with ⟨y, hy, _⟩
          exact ⟨y, hy⟩
        · rw [← Finset.map_ssubset_map (f := coalesceInrEmb u v), hS₂_map]
          exact hTsub
  have hS₂_ne : S₂ ≠ {v} := by
    intro heq
    apply h
    intro z hz
    have hz' : z ∈ S₂.map (coalesceInrEmb u v) := hS₂_map ▸ hz
    rw [heq, Finset.map_singleton, Finset.mem_singleton] at hz'
    exact ⟨u, by simpa using hz'⟩
  exact ⟨hS₂_mem, hS₂_map, hS₂_ne⟩

/-- Explicit bijection between `unifiedIndex (coalesceHypergraph H₁ H₂ u v hu hv)` and
`{x : unifiedIndex H₁ ⊕ unifiedIndex H₂ // x ≠ Sum.inr (singletonIndex H₂ v hv)}`. -/
noncomputable def unifiedIndex_coalesceHypergraph (H₁ : MultiHypergraph V₁ E₁)
    (H₂ : MultiHypergraph V₂ E₂) (u : V₁) (v : V₂) (hu : u ∈ H₁.verts) (hv : v ∈ H₂.verts) :
    unifiedIndex (coalesceHypergraph H₁ H₂ u v hu hv) ≃
      {x : unifiedIndex H₁ ⊕ unifiedIndex H₂ // x ≠ Sum.inr (singletonIndex H₂ v hv)} where
  toFun T := by
    classical
    exact if h : ∀ z ∈ T.1, ∃ x', z = ⟨.inl x', Sum.inl_ne_inr⟩ then
      ⟨.inl ⟨coalesceLeftPreimage T, (coalesce_left_pullback hu hv h).1⟩, Sum.inl_ne_inr⟩
    else
      ⟨.inr ⟨coalesceRightPreimage T, (coalesce_right_pullback hu hv h).1⟩, fun hcon ↦
        (coalesce_right_pullback hu hv h).2.2
          (congrArg (fun x : unifiedIndex H₂ ↦ x.1) (Sum.inr.inj hcon))⟩
  invFun
    | ⟨.inl S₁, _⟩ => ⟨S₁.1.map (coalesceInlEmb u v), mem_unifiedIndex_coalesce_inl hu hv S₁.2⟩
    | ⟨.inr S₂, _⟩ => ⟨S₂.1.map (coalesceInrEmb u v), mem_unifiedIndex_coalesce_inr hu hv S₂.2⟩
  left_inv T := by
    classical
    dsimp only
    by_cases h : ∀ z ∈ T.1, ∃ x', z = ⟨.inl x', Sum.inl_ne_inr⟩
    · rw [dite_eq_left h]
      exact Subtype.ext (coalesce_left_pullback hu hv h).2
    · rw [dite_eq_right h]
      exact Subtype.ext (coalesce_right_pullback hu hv h).2.1
  right_inv p := by
    classical
    rcases p with ⟨S₁ | S₂, hp⟩
    · dsimp only
      have h : ∀ z ∈ S₁.1.map (coalesceInlEmb u v), ∃ x', z = ⟨.inl x', Sum.inl_ne_inr⟩ :=
        fun z hz ↦ by rcases Finset.mem_map.mp hz with ⟨x', _, rfl⟩; exact ⟨x', rfl⟩
      rw [dite_eq_left h]
      refine Subtype.ext (congrArg Sum.inl (Subtype.ext ?_))
      dsimp only [coalesceLeftPreimage]
      rw [Subsingleton.elim (Classical.decPred _) inferInstance]
      ext x
      simp only [Finset.mem_filter, Finset.mem_map, coalesceInlEmb_apply, coalesceMap_inl,
        Subtype.mk.injEq, Sum.inl.injEq, exists_eq_right]
      exact ⟨fun h1 ↦ h1.2, fun hx ↦ ⟨subset_verts_of_mem_unifiedIndex S₁.2 hx, hx⟩⟩
    · dsimp only
      have hne : S₂ ≠ singletonIndex H₂ v hv := fun hc ↦ hp (congrArg Sum.inr hc)
      have hy_ex : ∃ y ∈ S₂.1, y ≠ v := by
        by_contra hno
        push Not at hno
        have hsub : S₂.1 ⊆ {v} := fun y hy ↦ Finset.mem_singleton.mpr (hno y hy)
        exact hne (Subtype.ext ((Finset.subset_singleton_iff.mp hsub).resolve_left
          (nonempty_of_mem_unifiedIndex S₂.2).ne_empty))
      have h : ¬ ∀ z ∈ S₂.1.map (coalesceInrEmb u v), ∃ x', z = ⟨.inl x', Sum.inl_ne_inr⟩ := by
        intro hf
        obtain ⟨y, hy, hyv⟩ := hy_ex
        obtain ⟨x', hx'⟩ := hf _ (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
        rw [coalesceInrEmb_apply, coalesceMap_inr_of_ne u hyv] at hx'
        exact Sum.inr_ne_inl (congrArg Subtype.val hx')
      rw [dite_eq_right h]
      refine Subtype.ext (congrArg Sum.inr (Subtype.ext ?_))
      dsimp only [coalesceRightPreimage]
      rw [Subsingleton.elim (Classical.decPred _) inferInstance]
      ext y
      simp only [Finset.mem_filter, Finset.mem_map]
      exact ⟨fun h1 ↦ by
        rcases h1.2 with ⟨y', hy', hyy'⟩
        exact ((coalesceInrEmb u v).injective hyy') ▸ hy',
        fun hy ↦ ⟨subset_verts_of_mem_unifiedIndex S₂.2 hy, y, hy, rfl⟩⟩

@[simp]
private lemma unifiedIndex_coalesceHypergraph_symm_inl (H₁ : MultiHypergraph V₁ E₁)
    (H₂ : MultiHypergraph V₂ E₂) (u : V₁) (v : V₂) (hu : u ∈ H₁.verts) (hv : v ∈ H₂.verts)
    (S₁ : unifiedIndex H₁) (h : (Sum.inl S₁ : unifiedIndex H₁ ⊕ unifiedIndex H₂) ≠
      Sum.inr (singletonIndex H₂ v hv)) :
    ((unifiedIndex_coalesceHypergraph H₁ H₂ u v hu hv).symm ⟨.inl S₁, h⟩).1 =
      S₁.1.map (coalesceInlEmb u v) := by rfl

@[simp]
private lemma unifiedIndex_coalesceHypergraph_symm_inr (H₁ : MultiHypergraph V₁ E₁)
    (H₂ : MultiHypergraph V₂ E₂) (u : V₁) (v : V₂) (hu : u ∈ H₁.verts) (hv : v ∈ H₂.verts)
    (S₂ : unifiedIndex H₂) (h : (Sum.inr S₂ : unifiedIndex H₁ ⊕ unifiedIndex H₂) ≠
      Sum.inr (singletonIndex H₂ v hv)) :
    ((unifiedIndex_coalesceHypergraph H₁ H₂ u v hu hv).symm ⟨.inr S₂, h⟩).1 =
      S₂.1.map (coalesceInrEmb u v) := by rfl

private lemma edgeMult_coalesce_inl {H₁ : MultiHypergraph V₁ E₁} {H₂ : MultiHypergraph V₂ E₂}
    {u : V₁} {v : V₂} (hu : u ∈ H₁.verts) (hv : v ∈ H₂.verts) {A : Finset V₁}
    (hcard : 2 ≤ #A) :
    edgeMult (coalesceHypergraph H₁ H₂ u v hu hv) (A.map (coalesceInlEmb u v)) =
      edgeMult H₁ A := by
  classical
  rw [edgeMult_def, edgeMult_def, Subsingleton.elim (Classical.decPred _) inferInstance,
    Subsingleton.elim (Classical.decPred _) inferInstance]
  have hno : ∀ e₂ : E₂, (H₂.inc e₂).map (coalesceInrEmb u v) ≠ A.map (coalesceInlEmb u v) :=
    fun e₂ heq ↦ map_inr_ne_map_inl_of_two_le (by
      have := congrArg Finset.card heq; rw [Finset.card_map, Finset.card_map] at this; omega) heq
  refine Finset.card_bij (fun e he ↦ match e with
      | .inl e₁ => e₁
      | .inr e₂ => absurd (Finset.mem_filter.mp he).2 (hno e₂))
    (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_) (fun e₁ he₁ ↦ ?_)
  · rcases Finset.mem_filter.mp he with ⟨heE, hinc⟩
    rcases e with e₁ | e₂
    · exact Finset.mem_filter.mpr ⟨Finset.inl_mem_disjSum.mp heE,
        (Finset.map_inj (f := coalesceInlEmb u v)).mp hinc⟩
    · exact absurd hinc (hno e₂)
  · rcases e₁ with a₁ | b₁ <;> rcases e₂ with a₂ | b₂
    · exact congrArg Sum.inl h
    · exact absurd (Finset.mem_filter.mp he₂).2 (hno b₂)
    · exact absurd (Finset.mem_filter.mp he₁).2 (hno b₁)
    · exact absurd (Finset.mem_filter.mp he₁).2 (hno b₁)
  · rcases Finset.mem_filter.mp he₁ with ⟨heE, hinc⟩
    exact ⟨.inl e₁, Finset.mem_filter.mpr ⟨Finset.inl_mem_disjSum.mpr heE,
      by rw [coalesceHypergraph_inc_inl, hinc]⟩, rfl⟩

private lemma edgeMult_coalesce_inr {H₁ : MultiHypergraph V₁ E₁} {H₂ : MultiHypergraph V₂ E₂}
    {u : V₁} {v : V₂} (hu : u ∈ H₁.verts) (hv : v ∈ H₂.verts) {B : Finset V₂}
    (hy_ex : ∃ y ∈ B, y ≠ v) :
    edgeMult (coalesceHypergraph H₁ H₂ u v hu hv) (B.map (coalesceInrEmb u v)) =
      edgeMult H₂ B := by
  classical
  rw [edgeMult_def, edgeMult_def, Subsingleton.elim (Classical.decPred _) inferInstance,
    Subsingleton.elim (Classical.decPred _) inferInstance]
  obtain ⟨y₀, hy₀B, hy₀v⟩ := hy_ex
  have hno : ∀ e₁ : E₁, (H₁.inc e₁).map (coalesceInlEmb u v) ≠ B.map (coalesceInrEmb u v) :=
    fun e₁ heq ↦ by
      have hm : coalesceInrEmb u v y₀ ∈ (H₁.inc e₁).map (coalesceInlEmb u v) :=
        heq.symm ▸ Finset.mem_map.mpr ⟨y₀, hy₀B, rfl⟩
      rcases Finset.mem_map.mp hm with ⟨_, _, hxy⟩
      exact hy₀v (coalesceInlEmb_eq_coalesceInrEmb_iff.mp hxy).2
  refine Finset.card_bij (fun e he ↦ match e with
      | .inl e₁ => absurd (Finset.mem_filter.mp he).2 (hno e₁)
      | .inr e₂ => e₂)
    (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_) (fun e₂ he₂ ↦ ?_)
  · rcases Finset.mem_filter.mp he with ⟨heE, hinc⟩
    rcases e with e₁ | e₂
    · exact absurd hinc (hno e₁)
    · exact Finset.mem_filter.mpr ⟨Finset.inr_mem_disjSum.mp heE,
        (Finset.map_inj (f := coalesceInrEmb u v)).mp hinc⟩
  · rcases e₁ with a₁ | b₁ <;> rcases e₂ with a₂ | b₂
    · exact absurd (Finset.mem_filter.mp he₁).2 (hno a₁)
    · exact absurd (Finset.mem_filter.mp he₁).2 (hno a₁)
    · exact absurd (Finset.mem_filter.mp he₂).2 (hno a₂)
    · exact congrArg Sum.inr h
  · rcases Finset.mem_filter.mp he₂ with ⟨heE, hinc⟩
    exact ⟨.inr e₂, Finset.mem_filter.mpr ⟨Finset.inr_mem_disjSum.mpr heE,
      by rw [coalesceHypergraph_inc_inr, hinc]⟩, rfl⟩

private lemma adj_coalesce_inl_inr_iff {H₁ : MultiHypergraph V₁ E₁}
    {H₂ : MultiHypergraph V₂ E₂} {u : V₁} {v : V₂} (hu : u ∈ H₁.verts) (hv : v ∈ H₂.verts)
    (S₁ : unifiedIndex H₁) {S₂ : unifiedIndex H₂} (hS₂_ne : S₂ ≠ singletonIndex H₂ v hv) :
    (S₁ = singletonIndex H₁ u hu ∧ (assocGraph H₂).Adj (singletonIndex H₂ v hv) S₂) ↔
      (assocGraph (coalesceHypergraph H₁ H₂ u v hu hv)).Adj
        ⟨S₁.1.map (coalesceInlEmb u v), mem_unifiedIndex_coalesce_inl hu hv S₁.2⟩
        ⟨S₂.1.map (coalesceInrEmb u v), mem_unifiedIndex_coalesce_inr hu hv S₂.2⟩ := by
  classical
  have hy_ex : ∃ y ∈ S₂.1, y ≠ v := by
    by_contra hno
    push Not at hno
    have hsub : S₂.1 ⊆ {v} := fun y hy ↦ Finset.mem_singleton.mpr (hno y hy)
    exact hS₂_ne (Subtype.ext ((Finset.subset_singleton_iff.mp hsub).resolve_left
      (nonempty_of_mem_unifiedIndex S₂.2).ne_empty))
  obtain ⟨y₀, hy₀, hy₀v⟩ := hy_ex
  simp only [assocGraph_adj_iff, partAdj_iff]
  rw [Subsingleton.elim (Classical.decEq {x : V₁ ⊕ V₂ // x ≠ .inr v}) inferInstance,
    Subsingleton.elim (Classical.decEq V₂) inferInstance]
  constructor
  · rintro ⟨rfl, _, _, hdisj, hm⟩
    have hdj : Disjoint (({u} : Finset V₁).map (coalesceInlEmb u v))
        (S₂.1.map (coalesceInrEmb u v)) := by
      rw [show ({u} : Finset V₁).map (coalesceInlEmb u v) =
          ({v} : Finset V₂).map (coalesceInrEmb u v) by simp, Finset.disjoint_map]
      exact hdisj
    have hun : ({u} : Finset V₁).map (coalesceInlEmb u v) ∪ S₂.1.map (coalesceInrEmb u v) =
        ({v} ∪ S₂.1).map (coalesceInrEmb u v) := by
      rw [show ({u} : Finset V₁).map (coalesceInlEmb u v) =
          ({v} : Finset V₂).map (coalesceInrEmb u v) by simp, Finset.map_union]
    refine ⟨mem_unifiedIndex_coalesce_inl hu hv (singletonIndex H₁ u hu).2,
      mem_unifiedIndex_coalesce_inr hu hv S₂.2, hdj, ?_⟩
    change 1 ≤ edgeMult (coalesceHypergraph H₁ H₂ u v hu hv)
      (({u} : Finset V₁).map (coalesceInlEmb u v) ∪ S₂.1.map (coalesceInrEmb u v))
    rw [hun, edgeMult_coalesce_inr hu hv ⟨y₀, Finset.mem_union_right _ hy₀, hy₀v⟩]
    exact hm
  · rintro ⟨_, _, hdisj, hm⟩
    obtain ⟨edge, _, hinc⟩ :=
      mem_distinctEdges_iff.mp (mem_distinctEdges_iff_edgeMult_pos.mpr hm)
    rcases edge with e₁ | e₂
    · exfalso
      have hmem : coalesceInrEmb u v y₀ ∈ (coalesceHypergraph H₁ H₂ u v hu hv).inc (.inl e₁) :=
        hinc ▸ Finset.mem_union_right _ (Finset.mem_map.mpr ⟨y₀, hy₀, rfl⟩)
      rw [coalesceHypergraph_inc_inl, Finset.mem_map] at hmem
      rcases hmem with ⟨_, _, hxy⟩
      exact hy₀v (coalesceInlEmb_eq_coalesceInrEmb_iff.mp hxy).2
    · have hS₁_sub : S₁.1 ⊆ {u} := fun x hx ↦ by
        have hmem : coalesceInlEmb u v x ∈ (coalesceHypergraph H₁ H₂ u v hu hv).inc (.inr e₂) :=
          hinc ▸ Finset.mem_union_left _ (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
        rw [coalesceHypergraph_inc_inr, Finset.mem_map] at hmem
        rcases hmem with ⟨y, _, hyx⟩
        exact Finset.mem_singleton.mpr (coalesceInlEmb_eq_coalesceInrEmb_iff.mp hyx.symm).1
      have hS₁_eq : S₁ = singletonIndex H₁ u hu := Subtype.ext
        ((Finset.subset_singleton_iff.mp hS₁_sub).resolve_left
          (nonempty_of_mem_unifiedIndex S₁.2).ne_empty)
      refine ⟨hS₁_eq, (singletonIndex H₂ v hv).2, S₂.2, ?_, ?_⟩
      · rw [← Finset.disjoint_map (coalesceInrEmb u v)]
        simpa [hS₁_eq] using hdisj
      · have hun : (({v} : Finset V₂) ∪ S₂.1).map (coalesceInrEmb u v) =
            S₁.1.map (coalesceInlEmb u v) ∪ S₂.1.map (coalesceInrEmb u v) := by
          rw [Finset.map_union, hS₁_eq]
          simp
        change 1 ≤ edgeMult H₂ ({v} ∪ S₂.1)
        rw [← edgeMult_coalesce_inr hu hv ⟨y₀, Finset.mem_union_right _ hy₀, hy₀v⟩, hun]
        exact hm

/-- Graph isomorphism between `assocGraph (coalesceHypergraph H₁ H₂ u v hu hv)` and
`coalesceSimpleGraph (assocGraph H₁) (assocGraph H₂) (singletonIndex H₁ u hu)
(singletonIndex H₂ v hv)`. -/
noncomputable def assocGraph_coalesceHypergraph_iso (H₁ : MultiHypergraph V₁ E₁)
    (H₂ : MultiHypergraph V₂ E₂) (u : V₁) (v : V₂) (hu : u ∈ H₁.verts) (hv : v ∈ H₂.verts) :
    assocGraph (coalesceHypergraph H₁ H₂ u v hu hv) ≃g
      coalesceSimpleGraph (assocGraph H₁) (assocGraph H₂)
        (singletonIndex H₁ u hu) (singletonIndex H₂ v hv) where
  toEquiv := unifiedIndex_coalesceHypergraph H₁ H₂ u v hu hv
  map_rel_iff' {T₁ T₂} := by
    classical
    let e := unifiedIndex_coalesceHypergraph H₁ H₂ u v hu hv
    have he1 : T₁ = e.symm (e T₁) := (e.symm_apply_apply T₁).symm
    have he2 : T₂ = e.symm (e T₂) := (e.symm_apply_apply T₂).symm
    change (coalesceSimpleGraph (assocGraph H₁) (assocGraph H₂)
        (singletonIndex H₁ u hu) (singletonIndex H₂ v hv)).Adj (e T₁) (e T₂) ↔
      (assocGraph (coalesceHypergraph H₁ H₂ u v hu hv)).Adj T₁ T₂
    conv_rhs => rw [he1, he2]
    rcases e T₁ with ⟨S₁ | S₂, h1⟩ <;> rcases e T₂ with ⟨S₁' | S₂', h2⟩
    · simp only [coalesceSimpleGraph_adj_inl_inl, assocGraph_adj_iff, partAdj_iff]
      have hdj : Disjoint (S₁.1.map (coalesceInlEmb u v)) (S₁'.1.map (coalesceInlEmb u v)) ↔
          Disjoint S₁.1 S₁'.1 := Finset.disjoint_map _
      have hun : (S₁.1.map (coalesceInlEmb u v)) ∪ (S₁'.1.map (coalesceInlEmb u v)) =
          (S₁.1 ∪ S₁'.1).map (coalesceInlEmb u v) :=
        (Finset.map_union (f := coalesceInlEmb u v) S₁.1 S₁'.1).symm
      rw [Subsingleton.elim (Classical.decEq {x : V₁ ⊕ V₂ // x ≠ .inr v}) inferInstance,
        Subsingleton.elim (Classical.decEq V₁) inferInstance,
        unifiedIndex_coalesceHypergraph_symm_inl, unifiedIndex_coalesceHypergraph_symm_inl,
        hun, hdj]
      have hcard_of : Disjoint S₁.1 S₁'.1 → 2 ≤ #(S₁.1 ∪ S₁'.1) := fun hdisj ↦ by
        obtain ⟨x₁, hx₁⟩ := nonempty_of_mem_unifiedIndex S₁.2
        obtain ⟨x₂, hx₂⟩ := nonempty_of_mem_unifiedIndex S₁'.2
        have hne : x₁ ≠ x₂ := fun h ↦ Finset.disjoint_left.mp hdisj hx₁ (h ▸ hx₂)
        exact Nat.succ_le_of_lt (Finset.one_lt_card_iff.mpr
          ⟨x₁, x₂, Finset.mem_union_left _ hx₁, Finset.mem_union_right _ hx₂, hne⟩)
      exact ⟨fun ⟨_, _, hdisj, hm⟩ ↦ ⟨(e.symm ⟨.inl S₁, h1⟩).2, (e.symm ⟨.inl S₁', h2⟩).2,
          hdisj, by rwa [edgeMult_coalesce_inl hu hv (hcard_of hdisj)]⟩,
        fun ⟨_, _, hdisj, hm⟩ ↦ ⟨S₁.2, S₁'.2, hdisj,
          by rwa [edgeMult_coalesce_inl hu hv (hcard_of hdisj)] at hm⟩⟩
    · have hS₂_ne : S₂' ≠ singletonIndex H₂ v hv := fun hc ↦ h2 (congrArg Sum.inr hc)
      rw [coalesceSimpleGraph_adj_inl_inr]
      exact adj_coalesce_inl_inr_iff hu hv S₁ hS₂_ne
    · have hS₂_ne : S₂ ≠ singletonIndex H₂ v hv := fun hc ↦ h1 (congrArg Sum.inr hc)
      rw [coalesceSimpleGraph_adj_inr_inl, SimpleGraph.adj_comm (assocGraph H₂),
        SimpleGraph.adj_comm (assocGraph (coalesceHypergraph H₁ H₂ u v hu hv))]
      exact adj_coalesce_inl_inr_iff hu hv S₁' hS₂_ne
    · have hS₂_ne : S₂ ≠ singletonIndex H₂ v hv := fun hc ↦ h1 (congrArg Sum.inr hc)
      have hy_ex : ∃ y ∈ S₂.1, y ≠ v := by
        by_contra hno
        push Not at hno
        have hsub : S₂.1 ⊆ {v} := fun y hy ↦ Finset.mem_singleton.mpr (hno y hy)
        exact hS₂_ne (Subtype.ext ((Finset.subset_singleton_iff.mp hsub).resolve_left
          (nonempty_of_mem_unifiedIndex S₂.2).ne_empty))
      obtain ⟨y₀, hy₀, hy₀v⟩ := hy_ex
      simp only [coalesceSimpleGraph_adj_inr_inr, assocGraph_adj_iff, partAdj_iff]
      have hdj : Disjoint (S₂.1.map (coalesceInrEmb u v)) (S₂'.1.map (coalesceInrEmb u v)) ↔
          Disjoint S₂.1 S₂'.1 := Finset.disjoint_map _
      have hun : (S₂.1.map (coalesceInrEmb u v)) ∪ (S₂'.1.map (coalesceInrEmb u v)) =
          (S₂.1 ∪ S₂'.1).map (coalesceInrEmb u v) :=
        (Finset.map_union (f := coalesceInrEmb u v) S₂.1 S₂'.1).symm
      rw [Subsingleton.elim (Classical.decEq {x : V₁ ⊕ V₂ // x ≠ .inr v}) inferInstance,
        Subsingleton.elim (Classical.decEq V₂) inferInstance,
        unifiedIndex_coalesceHypergraph_symm_inr, unifiedIndex_coalesceHypergraph_symm_inr,
        hun, hdj, edgeMult_coalesce_inr hu hv ⟨y₀, Finset.mem_union_left _ hy₀, hy₀v⟩]
      exact ⟨fun ⟨_, _, hd, hm⟩ ↦ ⟨(e.symm ⟨.inr S₂, h1⟩).2, (e.symm ⟨.inr S₂', h2⟩).2, hd, hm⟩,
        fun ⟨_, _, hd, hm⟩ ↦ ⟨S₂.2, S₂'.2, hd, hm⟩⟩

private lemma charpoly_induce_eq_of_inst {α R : Type*} [CommRing R] (G : SimpleGraph α)
    {s : Set α} (f₁ f₂ : Fintype s) (d₁ d₂ : DecidableEq s)
    (r₁ r₂ : DecidableRel (G.induce s).Adj) :
    (@Matrix.charpoly R _ s d₁ f₁ (@SimpleGraph.adjMatrix R s (G.induce s) r₁ _ _)) =
      (@Matrix.charpoly R _ s d₂ f₂ (@SimpleGraph.adjMatrix R s (G.induce s) r₂ _ _)) := by
  cases Subsingleton.elim f₁ f₂
  cases Subsingleton.elim d₁ d₂
  cases Subsingleton.elim r₁ r₂
  rfl

/-- **Theorem 8.2 (`Part1.tex`, lines 781--797)**: for two simple multi-hypergraphs `H₁` and `H₂`
with `u ∈ H₁.verts` and `v ∈ H₂.verts`, over any commutative ring `R`,
`P_{U(H₁(u) ⋄ H₂(v))} = P_{U(H₁)} P_{U(H₂)({v}|{v})} + P_{U(H₁)({u}|{u})} P_{U(H₂)}
  - X P_{U(H₁)({u}|{u})} P_{U(H₂)({v}|{v})}`. -/
theorem unifiedCharpoly_coalesceHypergraph (R : Type*) [CommRing R]
    {H₁ : MultiHypergraph V₁ E₁} {H₂ : MultiHypergraph V₂ E₂}
    (hH₁ : IsSimple H₁) (hH₂ : IsSimple H₂)
    (u : V₁) (v : V₂) (hu : u ∈ H₁.verts) (hv : v ∈ H₂.verts) :
    unifiedCharpoly R (coalesceHypergraph H₁ H₂ u v hu hv) =
      unifiedCharpoly R H₁ * unifiedCharpolyDelete R H₂ {singletonIndex H₂ v hv} +
        unifiedCharpolyDelete R H₁ {singletonIndex H₁ u hu} * unifiedCharpoly R H₂ -
        Polynomial.X * unifiedCharpolyDelete R H₁ {singletonIndex H₁ u hu} *
          unifiedCharpolyDelete R H₂ {singletonIndex H₂ v hv} := by
  classical
  let H := coalesceHypergraph H₁ H₂ u v hu hv
  have hS : IsSimple H := isSimple_coalesceHypergraph hH₁ hH₂ hu hv
  let _ := Classical.decRel (assocGraph H).Adj
  let _ := Classical.decRel (assocGraph H₁).Adj
  let _ := Classical.decRel (assocGraph H₂).Adj
  let a := singletonIndex H₁ u hu
  let b := singletonIndex H₂ v hv
  let _ : DecidableRel (coalesceSimpleGraph (assocGraph H₁) (assocGraph H₂) a b).Adj :=
    Classical.decRel _
  let _ : Fintype ↑({x : unifiedIndex H₁ | x ≠ a} : Set (unifiedIndex H₁)) :=
    Subtype.fintype _
  let _ : DecidableRel ((assocGraph H₁).induce {x : unifiedIndex H₁ | x ≠ a}).Adj :=
    Classical.decRel _
  let _ : Fintype ↑({w : unifiedIndex H₂ | w ≠ b} : Set (unifiedIndex H₂)) :=
    Subtype.fintype _
  let _ : DecidableRel ((assocGraph H₂).induce {w : unifiedIndex H₂ | w ≠ b}).Adj :=
    Classical.decRel _
  have hL : ((assocGraph H).adjMatrix R).charpoly = unifiedCharpoly R H := by
    have h := charpoly_assocGraph_eq_unifiedCharpoly R hS
    rwa [Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance] at h
  have hG₁ : ((assocGraph H₁).adjMatrix R).charpoly = unifiedCharpoly R H₁ := by
    have h := charpoly_assocGraph_eq_unifiedCharpoly R hH₁
    rwa [Subsingleton.elim (Classical.decEq (unifiedIndex H₁)) inferInstance] at h
  have hG₂ : ((assocGraph H₂).adjMatrix R).charpoly = unifiedCharpoly R H₂ := by
    have h := charpoly_assocGraph_eq_unifiedCharpoly R hH₂
    rwa [Subsingleton.elim (Classical.decEq (unifiedIndex H₂)) inferInstance] at h
  have hG₁_del := charpoly_induce_ne_assocGraph_eq_unifiedCharpolyDelete R hH₁ a
  have hG₂_del := charpoly_induce_ne_assocGraph_eq_unifiedCharpolyDelete R hH₂ b
  have hiso := (assocGraph_coalesceHypergraph_iso H₁ H₂ u v hu hv).charpoly_adjMatrix_eq R
  have hcoa := charpoly_adjMatrix_coalesceSimpleGraph (R := R) (assocGraph H₁) (assocGraph H₂) a b
  rw [hL, hcoa, hG₁, hG₂,
    (charpoly_induce_eq_of_inst (assocGraph H₁) _ _ _ _ _ _).trans hG₁_del,
    (charpoly_induce_eq_of_inst (assocGraph H₂) _ _ _ _ _ _).trans hG₂_del] at hiso
  exact hiso

/-- **Theorem 8.2 (`Part1.tex`, lines 787--790), $g$-vertex specialization**: when `u` and `v` are
$g$-vertices of `H₁` and `H₂`,
`P_{U(H₁(u) ⋄ H₂(v))} = P_{U(H₁)} P_{U(H₂ \ {v})} + P_{U(H₁ \ {u})} P_{U(H₂)}
  - X P_{U(H₁ \ {u})} P_{U(H₂ \ {v})}`. -/
theorem unifiedCharpoly_coalesceHypergraph_of_isGVertex (R : Type*) [CommRing R]
    {H₁ : MultiHypergraph V₁ E₁} {H₂ : MultiHypergraph V₂ E₂}
    (hH₁ : IsSimple H₁) (hH₂ : IsSimple H₂)
    {u : V₁} {v : V₂} (hu : u ∈ H₁.verts) (hv : v ∈ H₂.verts)
    (hg₁ : IsGVertex H₁ u) (hg₂ : IsGVertex H₂ v) :
    unifiedCharpoly R (coalesceHypergraph H₁ H₂ u v hu hv) =
      unifiedCharpoly R H₁ * unifiedCharpoly R (deleteVert H₂ v) +
        unifiedCharpoly R (deleteVert H₁ u) * unifiedCharpoly R H₂ -
        Polynomial.X * unifiedCharpoly R (deleteVert H₁ u) *
          unifiedCharpoly R (deleteVert H₂ v) := by
  rw [unifiedCharpoly_coalesceHypergraph R hH₁ hH₂ u v hu hv,
    unifiedCharpoly_deleteVert_of_isGVertex R hu hg₁,
    unifiedCharpoly_deleteVert_of_isGVertex R hv hg₂]

end HypergraphCoalescence

/-! ### 3. Concrete Non-Trivial Example for Theorem 8.2 -/

section ConcreteExample

/-- The single `3`-edge hypergraph `{0, 1, 2}` on `Fin 3` with edge type `Unit`. -/
def threeEdgeHypergraph : MultiHypergraph (Fin 3) Unit where
  verts := Finset.univ
  edges := Finset.univ
  inc _ := Finset.univ
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem e he := (he (Finset.mem_univ e)).elim

/-- Definitional unfolding of `threeEdgeHypergraph`. -/
lemma threeEdgeHypergraph_def :
    threeEdgeHypergraph.verts = Finset.univ ∧ threeEdgeHypergraph.edges = Finset.univ ∧
      ∀ e : Unit, threeEdgeHypergraph.inc e = Finset.univ := by exact ⟨rfl, rfl, fun _ ↦ rfl⟩

@[simp, grind =]
lemma threeEdgeHypergraph_verts : threeEdgeHypergraph.verts = Finset.univ := by rfl

@[simp, grind =]
lemma threeEdgeHypergraph_edges : threeEdgeHypergraph.edges = Finset.univ := by rfl

@[simp, grind =]
lemma threeEdgeHypergraph_inc (e : Unit) : threeEdgeHypergraph.inc e = Finset.univ := by rfl

private lemma isSimple_threeEdgeHypergraph : IsSimple threeEdgeHypergraph := by
  refine ⟨fun e _ ↦ ?_, fun e₁ _ e₂ _ _ ↦ Subsingleton.elim e₁ e₂⟩
  rw [threeEdgeHypergraph_inc]
  decide

private lemma not_isGVertex_threeEdgeHypergraph_zero :
    ¬ IsGVertex threeEdgeHypergraph 0 := fun hg ↦ by
  have h := hg (Finset.mem_univ ()) (Finset.mem_univ 0)
  have hcard : #(threeEdgeHypergraph.inc ()) = 3 := by rw [threeEdgeHypergraph_inc]; decide
  omega

private lemma mem_unifiedIndex_threeEdgeHypergraph_iff (S : Finset (Fin 3)) :
    S ∈ unifiedIndex threeEdgeHypergraph ↔
      S = {0} ∨ S = {1, 2} ∨ S = {1} ∨ S = {0, 2} ∨ S = {2} ∨ S = {0, 1} := by
  rw [mem_unifiedIndex_iff]
  constructor
  · rintro (⟨v, _, rfl⟩ | ⟨⟨⟩, _, hne, hsub⟩)
    · fin_cases v <;> simp
    · rw [threeEdgeHypergraph_inc] at hsub; revert S hne hsub; decide
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl ⟨0, Finset.mem_univ 0, rfl⟩
    · exact Or.inr ⟨(), Finset.mem_univ (), by decide, by rw [threeEdgeHypergraph_inc]; decide⟩
    · exact Or.inl ⟨1, Finset.mem_univ 1, rfl⟩
    · exact Or.inr ⟨(), Finset.mem_univ (), by decide, by rw [threeEdgeHypergraph_inc]; decide⟩
    · exact Or.inl ⟨2, Finset.mem_univ 2, rfl⟩
    · exact Or.inr ⟨(), Finset.mem_univ (), by decide, by rw [threeEdgeHypergraph_inc]; decide⟩

private lemma edgeMult_threeEdgeHypergraph (S : Finset (Fin 3)) :
    edgeMult threeEdgeHypergraph S = if S = Finset.univ then 1 else 0 := by
  classical
  rw [edgeMult_def, Subsingleton.elim (Classical.decPred _) inferInstance]
  by_cases hS : S = Finset.univ
  · subst hS
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have hfilt : (threeEdgeHypergraph.edges.filter fun e ↦
        threeEdgeHypergraph.inc e = Finset.univ) = Finset.univ := by ext e; simp
    rw [hfilt]; decide
  · rw [ite_eq_right_iff.mpr fun h ↦ (hS h).elim]
    have hfilt : (threeEdgeHypergraph.edges.filter fun e ↦
        threeEdgeHypergraph.inc e = S) = ∅ := by ext e; simp [Ne.symm hS]
    rw [hfilt, Finset.card_empty]

private lemma partAdj_threeEdgeHypergraph_iff {S₁ S₂ : Finset (Fin 3)}
    (h₁ : S₁ ∈ unifiedIndex threeEdgeHypergraph)
    (h₂ : S₂ ∈ unifiedIndex threeEdgeHypergraph) :
    PartAdj threeEdgeHypergraph S₁ S₂ ↔ S₂ = Finset.univ \ S₁ := by
  classical
  rw [partAdj_iff]
  dsimp only
  rw [Subsingleton.elim (Classical.decEq (Fin 3)) inferInstance, edgeMult_threeEdgeHypergraph]
  constructor
  · rintro ⟨_, _, hdisj, hm⟩
    have hun : S₁ ∪ S₂ = Finset.univ := by by_contra hne; simp [hne] at hm
    rw [← hun, Finset.union_sdiff_cancel_left hdisj]
  · rintro rfl
    refine ⟨h₁, h₂, Finset.disjoint_sdiff, ?_⟩
    simp [Finset.union_sdiff_of_subset (Finset.subset_univ _)]

private def threeEdgePart : Fin 3 × Fin 2 → Finset (Fin 3)
  | (0, 0) => {0} | (0, 1) => {1, 2}
  | (1, 0) => {1} | (1, 1) => {0, 2}
  | (2, 0) => {2} | (2, 1) => {0, 1}

private lemma threeEdgePart_mem (p : Fin 3 × Fin 2) :
    threeEdgePart p ∈ unifiedIndex threeEdgeHypergraph := by
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    exact (mem_unifiedIndex_threeEdgeHypergraph_iff _).mpr (by simp [threeEdgePart])

private lemma threeEdgePart_compl_iff (p q : Fin 3 × Fin 2) :
    threeEdgePart q = Finset.univ \ threeEdgePart p ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := by
  rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> decide

private def disjointK2Graph (ι : Type*) : SimpleGraph (ι × Fin 2) where
  Adj p q := p.1 = q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

private lemma charpoly_disjointK2Graph {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [DecidableRel (disjointK2Graph ι).Adj] :
    ((disjointK2Graph ι).adjMatrix R).charpoly = (Polynomial.X ^ 2 - 1) ^ Fintype.card ι := by
  let e : (Σ _ : ι, Fin 2) ≃ ι × Fin 2 := Equiv.sigmaEquivProd ι (Fin 2)
  have hmat : ((disjointK2Graph ι).adjMatrix R).reindex e.symm e.symm =
      Matrix.blockDiagonal' (fun (_ : ι) ↦ (SimpleGraph.pathGraph 2).adjMatrix R) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    change ((disjointK2Graph ι).adjMatrix R) (i, a) (j, b) = _
    rw [SimpleGraph.adjMatrix_apply]
    by_cases hij : i = j
    · subst hij; rw [Matrix.blockDiagonal'_apply_eq]
      fin_cases a <;> fin_cases b <;> simp [disjointK2Graph, SimpleGraph.adjMatrix_apply,
        SimpleGraph.pathGraph_adj]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]; simp [disjointK2Graph, hij]
  rw [← Matrix.charpoly_reindex e.symm, hmat, Matrix.charpoly_blockDiagonal',
    SimpleGraph.charpoly_adjMatrix_pathGraph_two]
  simp

private noncomputable def threeEdgeEquiv : Fin 3 × Fin 2 ≃ unifiedIndex threeEdgeHypergraph :=
  Equiv.ofBijective (fun p ↦ ⟨threeEdgePart p, threeEdgePart_mem p⟩)
    ⟨fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h ↦ by
      have h1 : threeEdgePart (i₁, j₁) = threeEdgePart (i₂, j₂) := congrArg Subtype.val h
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
        first | rfl | (revert h1; dsimp only [threeEdgePart]; decide),
    fun ⟨S, hS⟩ ↦ by
      rcases (mem_unifiedIndex_threeEdgeHypergraph_iff S).mp hS with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(0, 0), rfl⟩
      · exact ⟨(0, 1), rfl⟩
      · exact ⟨(1, 0), rfl⟩
      · exact ⟨(1, 1), rfl⟩
      · exact ⟨(2, 0), rfl⟩
      · exact ⟨(2, 1), rfl⟩⟩

private lemma unifiedCharpoly_threeEdgeHypergraph (R : Type*) [CommRing R] :
    unifiedCharpoly R threeEdgeHypergraph = (Polynomial.X ^ 2 - 1) ^ 3 := by
  classical
  have hS : IsSimple threeEdgeHypergraph := isSimple_threeEdgeHypergraph
  let _ := Classical.decRel (assocGraph threeEdgeHypergraph).Adj
  let _ := Classical.decRel (disjointK2Graph (Fin 3)).Adj
  have hchar : ((assocGraph threeEdgeHypergraph).adjMatrix R).charpoly =
      unifiedCharpoly R threeEdgeHypergraph := by
    have h := charpoly_assocGraph_eq_unifiedCharpoly R hS
    rwa [Subsingleton.elim (Classical.decEq (unifiedIndex threeEdgeHypergraph)) inferInstance] at h
  have hiso : disjointK2Graph (Fin 3) ≃g assocGraph threeEdgeHypergraph :=
    { toEquiv := threeEdgeEquiv
      map_rel_iff' {p q} := by
        rw [assocGraph_adj_iff, partAdj_threeEdgeHypergraph_iff
          (threeEdgeEquiv p).2 (threeEdgeEquiv q).2]
        change threeEdgePart q = Finset.univ \ threeEdgePart p ↔ (disjointK2Graph (Fin 3)).Adj p q
        exact threeEdgePart_compl_iff p q }
  rw [← hchar, ← hiso.charpoly_adjMatrix_eq R, charpoly_disjointK2Graph, Fintype.card_fin]

private def threeEdgeDelMap : Unit ⊕ Fin 2 × Fin 2 → Fin 3 × Fin 2
  | .inl () => (0, 1)
  | .inr (i, j) => (i.succ, j)

private noncomputable def threeEdgeDelEquiv (a : unifiedIndex threeEdgeHypergraph)
    (ha : a = threeEdgeEquiv (0, 0)) :
    Unit ⊕ Fin 2 × Fin 2 ≃ ↑({S : unifiedIndex threeEdgeHypergraph | S ≠ a} :
      Set (unifiedIndex threeEdgeHypergraph)) where
  toFun y := ⟨threeEdgeEquiv (threeEdgeDelMap y), fun h ↦ by
    have h1 : threeEdgePart (threeEdgeDelMap y) = threeEdgePart (0, 0) :=
      congrArg Subtype.val (h.trans ha)
    rcases y with ⟨⟩ | ⟨i, j⟩
    · revert h1; dsimp only [threeEdgeDelMap, threeEdgePart]; decide
    · fin_cases i <;> fin_cases j <;>
        (revert h1; dsimp only [threeEdgeDelMap, threeEdgePart]; decide)⟩
  invFun S := match threeEdgeEquiv.symm S.1 with
    | (0, 0) => .inl () | (0, 1) => .inl () | (1, j) => .inr (0, j) | (2, j) => .inr (1, j)
  left_inv
    | .inl () => by simp [threeEdgeDelMap]
    | .inr (i, j) => by fin_cases i <;> fin_cases j <;> simp [threeEdgeDelMap]
  right_inv S := by
    rcases S with ⟨S, hS⟩
    have hne : threeEdgeEquiv.symm S ≠ (0, 0) := fun h ↦ hS (by
      rw [← threeEdgeEquiv.apply_symm_apply S, h, ← ha])
    have hinv : threeEdgeDelMap (match threeEdgeEquiv.symm S with
        | (0, 0) => .inl () | (0, 1) => .inl ()
        | (1, j) => .inr (0, j) | (2, j) => .inr (1, j)) = threeEdgeEquiv.symm S := by
      rcases h1 : threeEdgeEquiv.symm S with ⟨i, j⟩
      fin_cases i <;> fin_cases j
      · exact absurd h1 hne
      all_goals rfl
    apply Subtype.ext; dsimp only; rw [hinv, threeEdgeEquiv.apply_symm_apply]

private lemma unifiedCharpolyDelete_threeEdgeHypergraph_zero (R : Type*) [CommRing R] :
    unifiedCharpolyDelete R threeEdgeHypergraph
        {singletonIndex threeEdgeHypergraph 0 (Finset.mem_univ 0)} =
      Polynomial.X * (Polynomial.X ^ 2 - 1) ^ 2 := by
  classical
  have hS : IsSimple threeEdgeHypergraph := isSimple_threeEdgeHypergraph
  let a := singletonIndex threeEdgeHypergraph 0 (Finset.mem_univ 0)
  let _ := Classical.decRel (assocGraph threeEdgeHypergraph).Adj
  let _ := Classical.decRel (disjointK2Graph (Fin 2)).Adj
  let _ : Fintype ↑({S : unifiedIndex threeEdgeHypergraph | S ≠ a} :
      Set (unifiedIndex threeEdgeHypergraph)) := Subtype.fintype _
  let _ : DecidableRel ((assocGraph threeEdgeHypergraph).induce
      {S : unifiedIndex threeEdgeHypergraph | S ≠ a}).Adj := Classical.decRel _
  have hdel := charpoly_induce_ne_assocGraph_eq_unifiedCharpolyDelete R hS a
  have ha : a = threeEdgeEquiv (0, 0) := Subtype.ext rfl
  let e := threeEdgeDelEquiv a ha
  have hiso : (⊥ : SimpleGraph Unit) ⊕g disjointK2Graph (Fin 2) ≃g
      (assocGraph threeEdgeHypergraph).induce {S | S ≠ a} :=
    { toEquiv := e
      map_rel_iff' {y₁ y₂} := by
        rw [SimpleGraph.induce_adj, assocGraph_adj_iff,
          partAdj_threeEdgeHypergraph_iff (e y₁).1.2 (e y₂).1.2]
        change threeEdgePart (threeEdgeDelMap y₂) =
          Finset.univ \ threeEdgePart (threeEdgeDelMap y₁) ↔ _
        rw [threeEdgePart_compl_iff]
        rcases y₁ with ⟨⟩ | ⟨i₁, j₁⟩ <;> rcases y₂ with ⟨⟩ | ⟨i₂, j₂⟩
        · simp [threeEdgeDelMap]
        · fin_cases i₂ <;> fin_cases j₂ <;> simp [threeEdgeDelMap]
        · fin_cases i₁ <;> fin_cases j₁ <;> simp [threeEdgeDelMap]
        · simp [threeEdgeDelMap, disjointK2Graph] }
  rw [← (charpoly_induce_eq_of_inst (assocGraph threeEdgeHypergraph) _ _ _ _ _ _).trans hdel,
    ← hiso.charpoly_adjMatrix_eq R, SimpleGraph.charpoly_adjMatrix_sum,
    SimpleGraph.charpoly_adjMatrix_of_unique, charpoly_disjointK2Graph, Fintype.card_fin]

/-- **Concrete Theorem 8.2 example**: coalescing two single-`3`-edge hypergraphs (`{0, 1, 2}` on
`Fin 3`) at vertex `0` (where `0` is NOT a $g$-vertex) yields a simple hypergraph whose unified
characteristic polynomial over any commutative ring `R` equals `(X ^ 2 - 1) ^ 4 * (X ^ 3 - 2 * X)`,
verifying `unifiedCharpoly_coalesceHypergraph`. -/
theorem coalesceHypergraph_threeEdge_example (R : Type*) [CommRing R] :
    let H := threeEdgeHypergraph
    let hu : (0 : Fin 3) ∈ H.verts := threeEdgeHypergraph_verts ▸ Finset.mem_univ 0
    IsSimple H ∧ ¬ IsGVertex H 0 ∧
      IsSimple (coalesceHypergraph H H 0 0 hu hu) ∧
      unifiedCharpoly R (coalesceHypergraph H H 0 0 hu hu) =
        (Polynomial.X ^ 2 - 1) ^ 4 * (Polynomial.X ^ 3 - 2 * Polynomial.X) := by
  let H := threeEdgeHypergraph
  let hu : (0 : Fin 3) ∈ H.verts := threeEdgeHypergraph_verts ▸ Finset.mem_univ 0
  refine ⟨isSimple_threeEdgeHypergraph, not_isGVertex_threeEdgeHypergraph_zero,
    isSimple_coalesceHypergraph isSimple_threeEdgeHypergraph isSimple_threeEdgeHypergraph hu hu,
    ?_⟩
  rw [unifiedCharpoly_coalesceHypergraph R isSimple_threeEdgeHypergraph
    isSimple_threeEdgeHypergraph 0 0 hu hu, unifiedCharpoly_threeEdgeHypergraph,
    unifiedCharpolyDelete_threeEdgeHypergraph_zero]
  ring

end ConcreteExample

end Coalescence

end Papers.arxiv_2411_07214
