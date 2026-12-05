module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierrette Cassou-Noguès, Daniel Daigle,
   "Decorated trees", arXiv:2409.11559v1, https://arxiv.org/abs/2409.11559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11559.Defs
public import Papers.arxiv_2409_11559.Basic
public import Papers.arxiv_2409_11559.Isos
public import Papers.arxiv_2409_11559.EdgeContraction
public import Papers.arxiv_2409_11559.ENSplitting

import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!
# Decorated Trees: Creating Determinant-Zero Edges and Vertex EN-Splitting

This module formalizes the operation $\mathrm{Edz}(\mathcal{T}, v, \mathscr{P}) =
(\mathcal{T}_0, e)$ of creating a contractible determinant-zero edge from a vertex $v$ and a
$2$-prepartition $\mathscr{P}$ of its incident edges, its inverse relationship with determinant-zero
edge contraction, the invariance of cell multiplicities $N_x$, global multiplicity $M(\mathcal{T})$,
and $F(\mathcal{T})$, and the Eisenbud–Neumann splitting $\mathrm{ENSpl}(\mathcal{T}, v,
\mathscr{P})$ at a vertex under standard Lean axioms, following Cassou-Noguès and Daigle
(`arXiv:2409.11559v1`).

## Main declarations

* `Papers.arxiv_2409_11559.DecoratedTree.EdzVert`,
  `Papers.arxiv_2409_11559.DecoratedTree.edzDecA1`,
  `Papers.arxiv_2409_11559.DecoratedTree.edzDecA2`,
  `Papers.arxiv_2409_11559.DecoratedTree.edz`,
  `Papers.arxiv_2409_11559.DecoratedTree.edz_adj`: creation of a determinant-zero edge
  $e = \{v_1, v_2\}$ splitting a vertex $v$ according to a $2$-prepartition $\mathscr{P}$ of its
  incident edges.
* `Papers.arxiv_2409_11559.DecoratedTree.edz_isContractibleEdge`,
  `Papers.arxiv_2409_11559.DecoratedTree.edz_swap_iso`,
  `Papers.arxiv_2409_11559.DecoratedTree.contractZeroDetEdge_edz_iso`: contractibility of the
  created edge, swap symmetry under reversing $\mathscr{P}$, and isomorphism between contracting
  the created edge and the original tree.
* `Papers.arxiv_2409_11559.DecoratedTree.M_edz`,
  `Papers.arxiv_2409_11559.DecoratedTree.F_edz`,
  `Papers.arxiv_2409_11559.DecoratedTree.mult_edz_v1`,
  `Papers.arxiv_2409_11559.DecoratedTree.mult_edz_v2`,
  `Papers.arxiv_2409_11559.DecoratedTree.mult_edz_inl`,
  `Papers.arxiv_2409_11559.DecoratedTree.mult_edz_inr`: preservation of $M$, $F$, and all cell
  multiplicities under $\mathrm{Edz}$.
* `Papers.arxiv_2409_11559.DecoratedTree.enSplitVertexLeft`,
  `Papers.arxiv_2409_11559.DecoratedTree.enSplitVertexRight`,
  `Papers.arxiv_2409_11559.DecoratedTree.enSplitVertexDegree`,
  `Papers.arxiv_2409_11559.DecoratedTree.enSplitVertexType`,
  `Papers.arxiv_2409_11559.DecoratedTree.M_enSplitVertex`,
  `Papers.arxiv_2409_11559.DecoratedTree.F_enSplitVertex`,
  `Papers.arxiv_2409_11559.DecoratedTree.modEq_M_add_F_enSplitVertex`,
  `Papers.arxiv_2409_11559.DecoratedTree.even_M_add_F_iff_enSplitVertex`: Eisenbud–Neumann
  splitting at $(v, \mathscr{P})$ and its additive and modulo-$2$ invariant formulas.

## Source correspondence

* Creating an edge of determinant zero (`983tet3w23hwryhj4djne`,
  `8765rfdmpldnpwrfp8jmlrwpuy65dr43gfd4w228834yj`) — `DecoratedTree.edz`,
  `DecoratedTree.edz_adj`, `DecoratedTree.edz_isContractibleEdge`,
  `DecoratedTree.edz_swap_iso`, `DecoratedTree.contractZeroDetEdge_edz_iso`,
  `DecoratedTree.M_edz`, `DecoratedTree.F_edz`, `DecoratedTree.mult_edz_v1`,
  `DecoratedTree.mult_edz_v2`, `DecoratedTree.mult_edz_inl`, `DecoratedTree.mult_edz_inr`
* Eisenbud–Neumann splitting at a vertex and invariant formulas
  (`SPLICINGdBfo23bn6i8404f8hfwA7ylfaroj`) — `DecoratedTree.enSplitVertexLeft`,
  `DecoratedTree.enSplitVertexRight`, `DecoratedTree.enSplitVertexDegree`,
  `DecoratedTree.enSplitVertexType`, `DecoratedTree.M_enSplitVertex`,
  `DecoratedTree.F_enSplitVertex`, `DecoratedTree.modEq_M_add_F_enSplitVertex`,
  `DecoratedTree.even_M_add_F_iff_enSplitVertex`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11559

universe u

namespace DecoratedTree

/-! ### Creating an edge of determinant zero $\mathrm{Edz}(\mathcal{T}, v, \mathscr{P})$ -/

/-- Unsplit vertex subtype `{ w : V // w ≠ v }` used in `T.edz v P`. -/
@[expose] def EdzOtherVert (V : Type u) (v : V) : Type u :=
  { w : V // w ≠ v }

noncomputable instance instFintypeEdzOtherVert {V : Type u} [Fintype V] (v : V) :
    Fintype (EdzOtherVert V v) := by
  classical exact Subtype.fintype _

instance instDecidableEqEdzOtherVert {V : Type u} [DecidableEq V] (v : V) :
    DecidableEq (EdzOtherVert V v) :=
  inferInstanceAs (DecidableEq { w : V // w ≠ v })

/-- Vertex type `EdzOtherVert V v ⊕ Bool` (`{ w : V // w ≠ v } ⊕ Bool`) of `T.edz v P`, where
`.inr false` represents $v_1$, `.inr true` represents $v_2$, and `.inl w` represents $w \neq v$. -/
abbrev EdzVert (V : Type u) (v : V) : Type u :=
  EdzOtherVert V v ⊕ Bool

section EdgeCreation

variable {V A : Type u} [Fintype V] [Fintype A]

/-- Characterization of edges incident to a vertex `v` in `T`. -/
theorem mem_incidentEdges_iff (T : DecoratedTree V A) (v : V) (e : Sym2 (V ⊕ A)) :
    e ∈ T.incidentEdges (.inl v) ↔ e ∈ T.graph.edgeSet ∧ (.inl v : V ⊕ A) ∈ e :=
  T.mem_incidentEdges

private def edzPart {α : Type*} {E : Finset α} (P : TwoPrepartition E) : Bool → Finset α
  | false => P.fst
  | true => P.snd

private theorem edzPart_subset {α : Type*} {E : Finset α} (P : TwoPrepartition E) :
    ∀ b, edzPart P b ⊆ E
  | false => P.fst_subset
  | true => P.snd_subset

private theorem adj_of_mem_edzPart (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (b : Bool) {y : V ⊕ A}
    (h : s(.inl v, y) ∈ edzPart P b) : T.graph.Adj (.inl v) y :=
  T.graph.mem_edgeSet.mp (T.mem_incidentEdges.mp (edzPart_subset P b h)).1

/-- Product $a_1 = \prod_{e \in E_1} q(e, v)$ of incident decorations on `P.fst`. -/
noncomputable def edzDecA1 (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) : ℤ :=
  ∏ e ∈ P.fst.attach,
    T.incDec (T.mem_incidentEdges.mp (P.fst_subset e.2)).1
      (T.mem_incidentEdges.mp (P.fst_subset e.2)).2

theorem edzDecA1_def (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    T.edzDecA1 v P =
      ∏ e ∈ P.fst.attach,
        T.incDec (T.mem_incidentEdges.mp (P.fst_subset e.2)).1
          (T.mem_incidentEdges.mp (P.fst_subset e.2)).2 := by rfl

/-- Product $a_2 = \prod_{e \in E_2} q(e, v)$ of incident decorations on `P.snd`. -/
noncomputable def edzDecA2 (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) : ℤ :=
  ∏ e ∈ P.snd.attach,
    T.incDec (T.mem_incidentEdges.mp (P.snd_subset e.2)).1
      (T.mem_incidentEdges.mp (P.snd_subset e.2)).2

theorem edzDecA2_def (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    T.edzDecA2 v P =
      ∏ e ∈ P.snd.attach,
        T.incDec (T.mem_incidentEdges.mp (P.snd_subset e.2)).1
          (T.mem_incidentEdges.mp (P.snd_subset e.2)).2 := by rfl

@[simp] theorem edzDecA1_swap (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    T.edzDecA1 v P.swap = T.edzDecA2 v P := by
  rw [edzDecA1_def, edzDecA2_def]
  exact Finset.prod_bij (fun e _ ↦ ⟨e.1, P.swap_fst ▸ e.2⟩) (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : { e // e ∈ P.snd } → _) h))
    (fun e _ ↦ ⟨⟨e.1, P.swap_fst.symm ▸ e.2⟩, Finset.mem_attach _ _, rfl⟩) (fun _ _ ↦ rfl)

@[simp] theorem edzDecA2_swap (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    T.edzDecA2 v P.swap = T.edzDecA1 v P := by
  simpa using (T.edzDecA1_swap v P.swap).symm

/-- Neighbor-indexed product representation of $a_1 = \prod_{e \in E_1} q(e, v)$. -/
theorem edzDecA1_eq_prod_neighbors (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    T.edzDecA1 v P =
      ∏ x ∈ (Set.toFinite { x : { x : V ⊕ A // T.graph.Adj (.inl v) x } |
        s(.inl v, x.1) ∈ P.fst }).toFinset, T.adjDec x.2 := by
  rw [edzDecA1_def]
  refine Finset.prod_bij
    (fun e _ ↦
      let hinc := T.mem_incidentEdges.mp (P.fst_subset e.2)
      ⟨Sym2.Mem.other hinc.2, T.graph.mem_edgeSet.mp ((Sym2.other_spec hinc.2).symm ▸ hinc.1)⟩)
    (fun e _ ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; dsimp only
      rw [Sym2.other_spec (T.mem_incidentEdges.mp (P.fst_subset e.2)).2]; exact e.2)
    (fun e₁ _ e₂ _ heq ↦ Subtype.ext <| by
      have hval : Sym2.Mem.other (T.mem_incidentEdges.mp (P.fst_subset e₁.2)).2 =
          Sym2.Mem.other (T.mem_incidentEdges.mp (P.fst_subset e₂.2)).2 :=
        congrArg Subtype.val heq
      rw [← Sym2.other_spec (T.mem_incidentEdges.mp (P.fst_subset e₁.2)).2,
        ← Sym2.other_spec (T.mem_incidentEdges.mp (P.fst_subset e₂.2)).2, hval])
    (fun x hx ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx
      refine ⟨⟨s(.inl v, x.1), hx⟩, Finset.mem_attach _ _, Subtype.ext ?_⟩
      rcases Sym2.eq_iff.mp (Sym2.other_spec (Sym2.mem_mk_left (.inl v : V ⊕ A) x.1)) with
        ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1)
    (fun _ _ ↦ T.incDec_eq_adjDec_other _ _)

/-- Neighbor-indexed product representation of $a_2 = \prod_{e \in E_2} q(e, v)$. -/
theorem edzDecA2_eq_prod_neighbors (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    T.edzDecA2 v P =
      ∏ x ∈ (Set.toFinite { x : { x : V ⊕ A // T.graph.Adj (.inl v) x } |
        s(.inl v, x.1) ∈ P.snd }).toFinset, T.adjDec x.2 := by
  rw [← T.edzDecA1_swap v P, T.edzDecA1_eq_prod_neighbors v P.swap]
  simp only [TwoPrepartition.swap_fst]

private theorem isCoprime_edzDecA2_edzDecA1 (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    IsCoprime (T.edzDecA2 v P) (T.edzDecA1 v P) := by
  rw [edzDecA2_def, edzDecA1_def]
  refine IsCoprime.prod_left fun e₂ _ ↦ IsCoprime.prod_right fun e₁ _ ↦ ?_
  exact Int.isCoprime_iff_gcd_eq_one.mpr
    (T.gcd_incDec_eq_one _ _ _ _ fun heq ↦ P.notMem_snd_of_mem_fst e₁.2 (heq ▸ e₂.2))

/-- Coprimality $\gcd(a_2, a_1) = 1$ of the complementary part products at `v`. -/
theorem gcd_edzDecA2_edzDecA1_eq_one (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    Int.gcd (T.edzDecA2 v P) (T.edzDecA1 v P) = 1 :=
  Int.isCoprime_iff_gcd_eq_one.mp (T.isCoprime_edzDecA2_edzDecA1 v P)

/-- Symmetric coprimality $\gcd(a_1, a_2) = 1$ of the complementary part products at `v`. -/
theorem gcd_edzDecA1_edzDecA2_eq_one (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    Int.gcd (T.edzDecA1 v P) (T.edzDecA2 v P) = 1 := by
  rw [Int.gcd_comm]; exact T.gcd_edzDecA2_edzDecA1_eq_one v P

private theorem gcd_adjDec_edzDecA2_eq_one (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) {y : V ⊕ A}
    (hy : s((.inl v : V ⊕ A), y) ∈ P.fst) :
    Int.gcd (T.adjDec (adj_of_mem_edzPart T v P false hy)) (T.edzDecA2 v P) = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one, edzDecA2_def,
    ← T.incDec_mk (adj_of_mem_edzPart T v P false hy)]
  refine IsCoprime.prod_right fun e₂ _ ↦ Int.isCoprime_iff_gcd_eq_one.mpr ?_
  exact T.gcd_incDec_eq_one _ _ _ _ fun heq ↦ P.notMem_snd_of_mem_fst hy (heq ▸ e₂.2)

private theorem gcd_adjDec_edzDecA1_eq_one (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) {y : V ⊕ A}
    (hy : s((.inl v : V ⊕ A), y) ∈ P.snd) :
    Int.gcd (T.adjDec (adj_of_mem_edzPart T v P true hy)) (T.edzDecA1 v P) = 1 := by
  rw [← T.edzDecA2_swap v P]
  exact T.gcd_adjDec_edzDecA2_eq_one v P.swap (P.swap_fst.symm ▸ hy)

private def edzCellKind {v : V} : EdzVert V v ⊕ A → (V ⊕ A) ⊕ Bool
  | .inl (.inl w) => .inl (.inl w.1)
  | .inl (.inr b) => .inr b
  | .inr α => .inl (.inr α)

private def edzProj {v : V} : EdzVert V v ⊕ A → V ⊕ A
  | .inl (.inl w) => .inl w.1
  | .inl (.inr _) => .inl v
  | .inr α => .inr α

private def edzLiftOther {v : V} : ∀ x : V ⊕ A, x ≠ .inl v → EdzVert V v ⊕ A
  | .inl w, hx => .inl (.inl ⟨w, fun h ↦ hx (h ▸ rfl)⟩)
  | .inr α, _ => .inr α

omit [Fintype V] [Fintype A] in
private theorem edzLiftOther_congr {v : V} {x y : V ⊕ A} (hx : x ≠ .inl v) (hy : y ≠ .inl v)
    (h : x = y) : edzLiftOther x hx = edzLiftOther y hy := by
  subst h; rfl

omit [Fintype V] [Fintype A] in
private theorem edzCellKind_liftOther {v : V} (x : V ⊕ A) (hx : x ≠ .inl v) :
    edzCellKind (edzLiftOther x hx) = .inl x := by
  cases x <;> rfl

omit [Fintype V] [Fintype A] in
private theorem edzProj_liftOther {v : V} (x : V ⊕ A) (hx : x ≠ .inl v) :
    edzProj (edzLiftOther x hx) = x := by
  cases x <;> rfl

omit [Fintype V] [Fintype A] in
private theorem edzProj_eq_inl_v_iff {v : V} {x' : EdzVert V v ⊕ A} :
    edzProj x' = .inl v ↔ x' = .inl (.inr false) ∨ x' = .inl (.inr true) := by
  rcases x' with (⟨w, hw⟩ | b) | α
  · exact ⟨fun h ↦ (hw (Sum.inl.inj h)).elim, fun h ↦ by rcases h with h | h <;> cases h⟩
  · cases b <;> simp [edzProj]
  · simp [edzProj]

omit [Fintype V] [Fintype A] in
private theorem edzLiftOther_edzProj {v : V} {x' : EdzVert V v ⊕ A}
    (hx' : edzProj x' ≠ .inl v) : edzLiftOther (edzProj x') hx' = x' := by
  rcases x' with (⟨w, hw⟩ | b) | α
  · rfl
  · exact (hx' rfl).elim
  · rfl

private def edzAdjAux (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    (V ⊕ A) ⊕ Bool → (V ⊕ A) ⊕ Bool → Prop
  | .inl x, .inl y => T.graph.Adj x y
  | .inr b₁, .inr b₂ => b₁ ≠ b₂
  | .inr b, .inl y => s(.inl v, y) ∈ edzPart P b
  | .inl x, .inr b => s(.inl v, x) ∈ edzPart P b

private theorem edzAdjAux_symm (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    ∀ kx ky, edzAdjAux T v P kx ky → edzAdjAux T v P ky kx
  | .inl _, .inl _, h => h.symm
  | .inr _, .inr _, h => h.symm
  | .inr _, .inl _, h => h
  | .inl _, .inr _, h => h

private theorem edzAdjAux_irrefl (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    ∀ kx, ¬edzAdjAux T v P kx kx
  | .inl x, h => T.graph.loopless.irrefl x h
  | .inr _, h => h rfl

private def edzGraph (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) : SimpleGraph (EdzVert V v ⊕ A) where
  Adj x' y' := edzAdjAux T v P (edzCellKind x') (edzCellKind y')
  symm := ⟨fun _ _ h ↦ edzAdjAux_symm T v P _ _ h⟩
  loopless := ⟨fun _ h ↦ edzAdjAux_irrefl T v P _ h⟩

private def edzIsNewPair {v : V} : EdzVert V v ⊕ A → EdzVert V v ⊕ A → Bool
  | .inl (.inr b₁), .inl (.inr b₂) => b₁ != b₂
  | _, _ => false

omit [Fintype V] [Fintype A] in
private theorem edzIsNewPair_symm {v : V} (x' y' : EdzVert V v ⊕ A) :
    edzIsNewPair x' y' = edzIsNewPair y' x' := by
  rcases x' with (_ | b₁) | _ <;> rcases y' with (_ | b₂) | _ <;> try rfl
  cases b₁ <;> cases b₂ <;> rfl

private def edzEdgeIsNew {v : V} : Sym2 (EdzVert V v ⊕ A) → Bool :=
  Sym2.lift ⟨edzIsNewPair, edzIsNewPair_symm⟩

private def edzNewEdge (v : V) : Sym2 (EdzVert V v ⊕ A) :=
  s(.inl (.inr false), .inl (.inr true))

omit [Fintype V] [Fintype A] in
private theorem edzEdgeIsNew_iff {v : V} {d : Sym2 (EdzVert V v ⊕ A)} :
    edzEdgeIsNew d = true ↔ d = edzNewEdge v := by
  induction d with | h a' b' =>
  change edzIsNewPair a' b' = true ↔ s(a', b') = s(.inl (.inr false), .inl (.inr true))
  rw [Sym2.eq_iff]
  constructor
  · intro h
    rcases a' with (_ | b₁) | _ <;> rcases b' with (_ | b₂) | _ <;> simp [edzIsNewPair] at h
    cases b₁ <;> cases b₂ <;> simp at h ⊢
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl

omit [Fintype V] [Fintype A] in
private theorem edzProj_eq_of_isNewPair {v : V} {a' b' : EdzVert V v ⊕ A}
    (hs : edzIsNewPair a' b' = true) : edzProj a' = edzProj b' := by
  rcases Sym2.eq_iff.mp (edzEdgeIsNew_iff.mp hs) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private theorem edzProj_adj_of_not_isNewPair (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) {a' b' : EdzVert V v ⊕ A}
    (hadj' : (T.edzGraph v P).Adj a' b') (hne : ¬edzIsNewPair a' b' = true) :
    T.graph.Adj (edzProj a') (edzProj b') := by
  rcases a' with (w₁ | i₁) | α₁ <;> rcases b' with (w₂ | i₂) | α₂
  · exact hadj'
  · exact (adj_of_mem_edzPart T v P i₂ hadj').symm
  · exact hadj'
  · exact adj_of_mem_edzPart T v P i₁ hadj'
  · exfalso
    cases i₁ <;> cases i₂
    · exact hadj' rfl
    · exact hne rfl
    · exact hne rfl
    · exact hadj' rfl
  · exact adj_of_mem_edzPart T v P i₁ hadj'
  · exact hadj'
  · exact (adj_of_mem_edzPart T v P i₂ hadj').symm
  · exact hadj'

private theorem edzMemPart_of_adj_inr (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (b : Bool) {w' : EdzVert V v ⊕ A}
    (hw : edzProj w' ≠ .inl v) (hadj : (T.edzGraph v P).Adj (.inl (.inr b)) w') :
    s(.inl v, edzProj w') ∈ edzPart P b := by
  rw [← edzLiftOther_edzProj hw] at hadj
  change edzAdjAux T v P (.inr b) (edzCellKind (edzLiftOther (edzProj w') hw)) at hadj
  rwa [edzCellKind_liftOther] at hadj

private theorem edzProj_edge_inj (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) {d₁ d₂ : Sym2 (EdzVert V v ⊕ A)}
    (hd₁ : d₁ ∈ (T.edzGraph v P).edgeSet) (hd₂ : d₂ ∈ (T.edzGraph v P).edgeSet)
    (hne₁ : edzEdgeIsNew d₁ = false) (_hne₂ : edzEdgeIsNew d₂ = false)
    (heq : Sym2.map edzProj d₁ = Sym2.map edzProj d₂) : d₁ = d₂ := by
  induction d₁ with | h a₁ b₁ =>
  induction d₂ with | h a₂ b₂ =>
  have hadj₁ : (T.edzGraph v P).Adj a₁ b₁ := (T.edzGraph v P).mem_edgeSet.mp hd₁
  have hadj₂ : (T.edzGraph v P).Adj a₂ b₂ := (T.edzGraph v P).mem_edgeSet.mp hd₂
  have hn₁ : ¬edzIsNewPair a₁ b₁ = true := by change ¬edzEdgeIsNew s(a₁, b₁) = true; simp [hne₁]
  have hT₁ := T.edzProj_adj_of_not_isNewPair v P hadj₁ hn₁
  have hcell : ∀ {u₁ w₁ u₂ w₂ : EdzVert V v ⊕ A},
      (T.edzGraph v P).Adj u₁ w₁ → (T.edzGraph v P).Adj u₂ w₂ →
      edzProj u₁ = edzProj u₂ → edzProj w₁ = edzProj w₂ → edzProj u₁ ≠ edzProj w₁ → u₁ = u₂ := by
    intro u₁ w₁ u₂ w₂ hu₁ hu₂ hpu hpw hne_uw
    by_cases huv : edzProj u₁ = .inl v
    · have hpw₁ : edzProj w₁ ≠ .inl v := fun h ↦ hne_uw (huv.trans h.symm)
      have hpw₂ : edzProj w₂ ≠ .inl v := hpw ▸ hpw₁
      rcases edzProj_eq_inl_v_iff.mp huv with rfl | rfl <;>
        rcases edzProj_eq_inl_v_iff.mp (hpu.symm.trans huv) with rfl | rfl
      · rfl
      · exact (P.notMem_snd_of_mem_fst (T.edzMemPart_of_adj_inr v P false hpw₁ hu₁)
          (hpw ▸ T.edzMemPart_of_adj_inr v P true hpw₂ hu₂)).elim
      · exact (P.notMem_snd_of_mem_fst (hpw ▸ T.edzMemPart_of_adj_inr v P false hpw₂ hu₂)
          (T.edzMemPart_of_adj_inr v P true hpw₁ hu₁)).elim
      · rfl
    · have huv₂ : edzProj u₂ ≠ .inl v := hpu ▸ huv
      rw [← edzLiftOther_edzProj huv, ← edzLiftOther_edzProj huv₂]
      exact edzLiftOther_congr huv huv₂ hpu
  simp only [Sym2.map_mk, Sym2.eq_iff] at heq
  rcases heq with ⟨hp₁, hp₂⟩ | ⟨hp₁, hp₂⟩
  · rw [hcell hadj₁ hadj₂ hp₁ hp₂ hT₁.ne, hcell hadj₁.symm hadj₂.symm hp₂ hp₁ hT₁.ne.symm]
  · rw [hcell hadj₁ hadj₂.symm hp₁ hp₂ hT₁.ne, hcell hadj₁.symm hadj₂ hp₂ hp₁ hT₁.ne.symm]
    exact Sym2.eq_swap

private noncomputable def edzProjectWalk (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    ∀ {a' b' : EdzVert V v ⊕ A}, (T.edzGraph v P).Walk a' b' →
      T.graph.Walk (edzProj a') (edzProj b')
  | _, _, .nil => .nil
  | a', _, .cons (v := b') h' r =>
      if hs : edzIsNewPair a' b' = true then
        (edzProjectWalk T v P r).copy (edzProj_eq_of_isNewPair hs).symm rfl
      else
        .cons (T.edzProj_adj_of_not_isNewPair v P h' hs) (edzProjectWalk T v P r)

private theorem edzProjectWalk_edges (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v)))
    {a' b' : EdzVert V v ⊕ A} (p : (T.edzGraph v P).Walk a' b') :
    (edzProjectWalk T v P p).edges =
      (p.edges.filter (fun d ↦ !edzEdgeIsNew d)).map (Sym2.map edzProj) := by
  induction p with
  | nil => rfl
  | @cons x' y' _ _ _ ih =>
    simp only [edzProjectWalk, SimpleGraph.Walk.edges_cons]
    by_cases hs : edzIsNewPair x' y' = true
    · have hed : edzEdgeIsNew s(x', y') = true := hs; simp [hs, hed, ih]
    · have hed : edzEdgeIsNew s(x', y') = false := Bool.eq_false_iff.mpr hs; simp [hs, hed, ih]

private theorem edzGraph_preconnected (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    (T.edzGraph v P).Preconnected := by
  have hadj_12 : (T.edzGraph v P).Adj (.inl (.inr false)) (.inl (.inr true)) := Bool.false_ne_true
  have hsame : ∀ {a' b' : EdzVert V v ⊕ A}, edzProj a' = edzProj b' →
      (T.edzGraph v P).Reachable a' b' := fun {a' b'} heq ↦ by
    by_cases hv : edzProj a' = .inl v
    · rcases edzProj_eq_inl_v_iff.mp hv with rfl | rfl <;>
        rcases edzProj_eq_inl_v_iff.mp (heq.symm.trans hv) with rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact hadj_12.reachable
      · exact hadj_12.symm.reachable
      · exact SimpleGraph.Reachable.refl _
    · have hv' : edzProj b' ≠ .inl v := heq ▸ hv
      have hab : a' = b' := by
        rw [← edzLiftOther_edzProj hv, ← edzLiftOther_edzProj hv']
        exact edzLiftOther_congr hv hv' heq
      exact hab ▸ SimpleGraph.Reachable.refl a'
  have hstep_v : ∀ {y : V ⊕ A}, T.graph.Adj (.inl v) y →
      ∃ x' y' : EdzVert V v ⊕ A,
        edzProj x' = .inl v ∧ edzProj y' = y ∧ (T.edzGraph v P).Adj x' y' := fun {y} hvy ↦ by
    have hy : y ≠ .inl v := hvy.ne.symm
    have hmem : (s(.inl v, y) : Sym2 (V ⊕ A)) ∈ T.incidentEdges (.inl v) :=
      T.mem_incidentEdges.mpr ⟨T.graph.mem_edgeSet.mpr hvy, Sym2.mem_mk_left _ _⟩
    obtain ⟨b, hb⟩ : ∃ b, s((.inl v : V ⊕ A), y) ∈ edzPart P b := by
      rcases (P.mem_or_iff _).mpr hmem with h | h; exacts [⟨false, h⟩, ⟨true, h⟩]
    refine ⟨.inl (.inr b), edzLiftOther y hy, rfl, edzProj_liftOther y hy, ?_⟩
    change edzAdjAux T v P (.inr b) (edzCellKind (edzLiftOther y hy))
    rwa [edzCellKind_liftOther]
  have hstep : ∀ {x y : V ⊕ A}, T.graph.Adj x y →
      ∃ x' y' : EdzVert V v ⊕ A,
        edzProj x' = x ∧ edzProj y' = y ∧ (T.edzGraph v P).Adj x' y' := fun {x y} hxy ↦ by
    by_cases hx : x = .inl v
    · exact hx ▸ hstep_v (hx ▸ hxy)
    · by_cases hy : y = .inl v
      · obtain ⟨y', x', hy', hx', hadj'⟩ := hstep_v (hy ▸ hxy.symm)
        exact ⟨x', y', hx', hy'.trans hy.symm, hadj'.symm⟩
      · refine ⟨edzLiftOther x hx, edzLiftOther y hy,
          edzProj_liftOther x hx, edzProj_liftOther y hy, ?_⟩
        change edzAdjAux T v P (edzCellKind (edzLiftOther x hx)) (edzCellKind (edzLiftOther y hy))
        rwa [edzCellKind_liftOther, edzCellKind_liftOther]
  have hwalk : ∀ {x y : V ⊕ A} (p : T.graph.Walk x y) (a' b' : EdzVert V v ⊕ A),
      edzProj a' = x → edzProj b' = y → (T.edzGraph v P).Reachable a' b' := by
    intro x y p; induction p with
    | nil => exact fun _ _ ha hb ↦ hsame (ha.trans hb.symm)
    | @cons _ _ _ hxz _ ih =>
      intro a' b' ha hb
      obtain ⟨x₁, z₁, hx₁, hz₁, hadj₁⟩ := hstep hxz
      exact (hsame (ha.trans hx₁.symm)).trans (hadj₁.reachable.trans (ih z₁ b' hz₁ hb))
  exact fun a' b' ↦ hwalk (T.uniquePath (edzProj a') (edzProj b')) a' b' rfl rfl

private theorem edzGraph_isAcyclic (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    (T.edzGraph v P).IsAcyclic := by
  intro x' c hc
  let q := edzProjectWalk T v P c
  have hq_edges := T.edzProjectWalk_edges v P c
  have hq_nodup : q.edges.Nodup := by
    rw [hq_edges]
    refine (hc.isTrail.edges_nodup.filter _).map_on fun d₁ hd₁ d₂ hd₂ heq ↦ ?_
    rw [List.mem_filter, Bool.not_eq_true'] at hd₁ hd₂
    exact T.edzProj_edge_inj v P
      (c.edges_subset_edgeSet hd₁.1) (c.edges_subset_edgeSet hd₂.1) hd₁.2 hd₂.2 heq
  have hq_path : q.IsPath := (isTrail_iff_isPath_of_isAcyclic T.isAcyclic q).mp ⟨hq_nodup⟩
  have hq_nil : q = .nil := (T.is_tree _ _).unique hq_path SimpleGraph.Walk.IsPath.nil
  have hfilt_nil : c.edges.filter (fun d ↦ !edzEdgeIsNew d) = [] :=
    List.map_eq_nil_iff.mp (hq_edges ▸ congrArg SimpleGraph.Walk.edges hq_nil)
  have hall_eq : ∀ d ∈ c.edges, d = edzNewEdge v := fun d hd ↦ by
    apply edzEdgeIsNew_iff.mp; by_contra hne
    have hmem : d ∈ c.edges.filter (fun d ↦ !edzEdgeIsNew d) :=
      List.mem_filter.mpr ⟨hd, by simp [Bool.eq_false_iff.mpr hne]⟩
    simp [hfilt_nil] at hmem
  have hlen3 : 3 ≤ c.edges.length := SimpleGraph.Walk.length_edges c ▸ hc.three_le_length
  rcases he : c.edges with _ | ⟨d₁, _ | ⟨d₂, rest⟩⟩
  · simp [he] at hlen3
  · simp [he] at hlen3
  · have hnd := hc.isTrail.edges_nodup; rw [he, List.nodup_cons] at hnd
    have hd₁ := hall_eq d₁ (he ▸ List.mem_cons_self)
    have hd₂ := hall_eq d₂ (he ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    exact hnd.1 (hd₁.trans hd₂.symm ▸ List.mem_cons_self)

private theorem edzGraph_is_tree (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    ∀ x' y' : EdzVert V v ⊕ A, ∃! p : (T.edzGraph v P).Walk x' y', p.IsPath :=
  (existsUnique_isPath_iff_preconnected_and_isAcyclic _).mpr
    ⟨T.edzGraph_preconnected v P, T.edzGraph_isAcyclic v P⟩

private theorem edzGraph_arrow_valency_one (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (α : A) :
    Set.ncard ((T.edzGraph v P).incidenceSet (.inr α)) = 1 := by
  classical
  rw [Set.ncard_congr' ((T.edzGraph v P).incidenceSetEquivNeighborSet (.inr α)),
    Set.ncard_eq_one]
  have hu_adj : T.graph.Adj (.inr α) (T.arrowNeighbor α) := T.arrowNeighbor_adj α
  by_cases huv : T.arrowNeighbor α = .inl v
  · have hmem : (s(.inl v, .inr α) : Sym2 (V ⊕ A)) ∈ T.incidentEdges (.inl v) :=
      T.mem_incidentEdges.mpr ⟨T.graph.mem_edgeSet.mpr (huv ▸ hu_adj).symm, Sym2.mem_mk_left _ _⟩
    obtain ⟨b₀, hb₀⟩ : ∃ b₀, s((.inl v : V ⊕ A), .inr α) ∈ edzPart P b₀ := by
      rcases (P.mem_or_iff _).mpr hmem with h | h; exacts [⟨false, h⟩, ⟨true, h⟩]
    refine ⟨.inl (.inr b₀), ?_⟩
    ext y'; simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
    rcases y' with (⟨w, hw⟩ | b) | β
    · exact ⟨fun h ↦ (hw (Sum.inl.inj ((T.adj_inr_iff.mp h).trans huv))).elim, fun h ↦ nomatch h⟩
    · cases b₀ <;> cases b
      · exact ⟨fun _ ↦ rfl, fun _ ↦ hb₀⟩
      · exact ⟨fun h ↦ (P.notMem_snd_of_mem_fst hb₀ h).elim, fun h ↦ nomatch h⟩
      · exact ⟨fun h ↦ (P.notMem_fst_of_mem_snd hb₀ h).elim, fun h ↦ nomatch h⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ hb₀⟩
    · exact ⟨fun h ↦ (Sum.inr_ne_inl ((T.adj_inr_iff.mp h).trans huv)).elim, fun h ↦ nomatch h⟩
  · refine ⟨edzLiftOther (T.arrowNeighbor α) huv, ?_⟩
    ext y'; simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
    refine ⟨fun hy' ↦ ?_, ?_⟩
    · rcases y' with (⟨w, hw⟩ | b) | β
      · exact edzLiftOther_congr (by simp [hw]) huv (T.adj_inr_iff.mp hy')
      · exact (huv (T.adj_inr_iff.mp (adj_of_mem_edzPart T v P b hy').symm).symm).elim
      · exact edzLiftOther_congr (by simp) huv (T.adj_inr_iff.mp hy')
    · rintro rfl
      change edzAdjAux T v P (.inl (.inr α)) (edzCellKind (edzLiftOther (T.arrowNeighbor α) huv))
      rwa [edzCellKind_liftOther]

private noncomputable def edzDecAux (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    ∀ (kx ky : (V ⊕ A) ⊕ Bool), edzAdjAux T v P kx ky → ℤ
  | .inl _, .inl _, h => T.adjDec h
  | .inr b, .inl _, h => T.adjDec (adj_of_mem_edzPart T v P b h)
  | .inl _, .inr b, h => T.adjDec (adj_of_mem_edzPart T v P b h).symm
  | .inr false, .inr _, _ => T.edzDecA2 v P
  | .inr true, .inr _, _ => T.edzDecA1 v P

private noncomputable def edzDec (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v)))
    (x' y' : EdzVert V v ⊕ A) (h' : (T.edzGraph v P).Adj x' y') : ℤ :=
  edzDecAux T v P (edzCellKind x') (edzCellKind y') h'

private theorem edzDec_arrow (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (α : A) (y' : EdzVert V v ⊕ A)
    (h' : (T.edzGraph v P).Adj (.inr α) y') :
    T.edzDec v P (.inr α) y' h' = 1 := by
  rcases y' with (w | b) | β
  · exact T.adjDec_inr h'
  · exact T.adjDec_inr (adj_of_mem_edzPart T v P b h').symm
  · exact T.adjDec_inr h'

private theorem edzDec_inl_eq_adjDec_edzProj (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (w : { w : V // w ≠ v })
    (y' : EdzVert V v ⊕ A) (h' : (T.edzGraph v P).Adj (.inl (.inl w)) y') :
    ∃ hy : T.graph.Adj (.inl w.1) (edzProj y'),
      T.edzDec v P (.inl (.inl w)) y' h' = T.adjDec hy := by
  rcases y' with (w₂ | b) | α
  · exact ⟨h', rfl⟩
  · exact ⟨(adj_of_mem_edzPart T v P b h').symm, rfl⟩
  · exact ⟨h', rfl⟩

private theorem gcd_adjDec_edzPart_eq_one (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    ∀ (b : Bool) {y : V ⊕ A} (hy : s((.inl v : V ⊕ A), y) ∈ edzPart P b),
      Int.gcd (T.adjDec (adj_of_mem_edzPart T v P b hy))
        (if b then T.edzDecA1 v P else T.edzDecA2 v P) = 1
  | false, _, hy => T.gcd_adjDec_edzDecA2_eq_one v P hy
  | true, _, hy => T.gcd_adjDec_edzDecA1_eq_one v P hy

private theorem edzDec_inr_eq_ite (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (b b' : Bool)
    (h : (T.edzGraph v P).Adj (.inl (.inr b)) (.inl (.inr b'))) :
    T.edzDec v P (.inl (.inr b)) (.inl (.inr b')) h =
      if b then T.edzDecA1 v P else T.edzDecA2 v P := by
  cases b <;> rfl

private theorem edzDec_coprime (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (u' : EdzVert V v)
    (y' z' : EdzVert V v ⊕ A)
    (hy' : (T.edzGraph v P).Adj (.inl u') y')
    (hz' : (T.edzGraph v P).Adj (.inl u') z') (hne : y' ≠ z') :
    Int.gcd (T.edzDec v P (.inl u') y' hy') (T.edzDec v P (.inl u') z' hz') = 1 := by
  rcases u' with w | b
  · obtain ⟨hyT, hy_eq⟩ := T.edzDec_inl_eq_adjDec_edzProj v P w y' hy'
    obtain ⟨hzT, hz_eq⟩ := T.edzDec_inl_eq_adjDec_edzProj v P w z' hz'
    rw [hy_eq, hz_eq]
    refine T.gcd_adjDec_eq_one hyT hzT fun hp_eq ↦ hne ?_
    by_cases hv : edzProj y' = .inl v
    · rcases edzProj_eq_inl_v_iff.mp hv with rfl | rfl <;>
        rcases edzProj_eq_inl_v_iff.mp (hp_eq.symm.trans hv) with rfl | rfl
      · rfl
      · exact (P.notMem_snd_of_mem_fst hy' hz').elim
      · exact (P.notMem_snd_of_mem_fst hz' hy').elim
      · rfl
    · have hv' : edzProj z' ≠ .inl v := hp_eq ▸ hv
      rw [← edzLiftOther_edzProj hv, ← edzLiftOther_edzProj hv']
      exact edzLiftOther_congr hv hv' hp_eq
  · rcases y' with (⟨wy, hwy⟩ | iy) | αy <;> rcases z' with (⟨wz, hwz⟩ | iz) | αz
    · exact T.gcd_adjDec_eq_one (adj_of_mem_edzPart T v P b hy')
        (adj_of_mem_edzPart T v P b hz') fun h ↦ hne (by cases h; rfl)
    · rw [T.edzDec_inr_eq_ite v P b iz hz']; exact T.gcd_adjDec_edzPart_eq_one v P b hy'
    · exact T.gcd_adjDec_eq_one (adj_of_mem_edzPart T v P b hy')
        (adj_of_mem_edzPart T v P b hz') (by simp)
    · rw [T.edzDec_inr_eq_ite v P b iy hy', Int.gcd_comm]
      exact T.gcd_adjDec_edzPart_eq_one v P b hz'
    · cases b <;> cases iy <;> cases iz <;>
        first | exact (hy' rfl).elim | exact (hz' rfl).elim | exact (hne rfl).elim
    · rw [T.edzDec_inr_eq_ite v P b iy hy', Int.gcd_comm]
      exact T.gcd_adjDec_edzPart_eq_one v P b hz'
    · exact T.gcd_adjDec_eq_one (adj_of_mem_edzPart T v P b hy')
        (adj_of_mem_edzPart T v P b hz') (by simp)
    · rw [T.edzDec_inr_eq_ite v P b iz hz']; exact T.gcd_adjDec_edzPart_eq_one v P b hy'
    · exact T.gcd_adjDec_eq_one (adj_of_mem_edzPart T v P b hy')
        (adj_of_mem_edzPart T v P b hz') fun h ↦ hne (by cases h; rfl)

/-- Create a determinant-zero edge $e = \{v_1, v_2\}$ from `(T, v, P)`, obtaining the decorated tree
$\mathcal{T}_0$ in $\mathrm{Edz}(\mathcal{T}, v, \mathscr{P}) = (\mathcal{T}_0, e)$ with $v_1$ at
`.inr false` and $v_2$ at `.inr true`. -/
noncomputable def edz (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) : DecoratedTree (EdzVert V v) A :=
  DecoratedTree.ofAdjDec (T.edzGraph v P) (T.edzGraph_is_tree v P)
    (T.edzGraph_arrow_valency_one v P) T.f (T.edzDec v P)
    (T.edzDec_arrow v P) (T.edzDec_coprime v P)

theorem edz_f (T : DecoratedTree V A) (v : V) (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    (T.edz v P).f = T.f := by rfl

@[simp, grind =] theorem edz_f_apply (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (α : A) :
    (T.edz v P).f α = T.f α := by rfl

/-- The created edge $e = \{v_1, v_2\}$ joining `.inr false` and `.inr true` in `T.edz v P`. -/
theorem edz_adj (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    (T.edz v P).graph.Adj (.inl (.inr false)) (.inl (.inr true)) :=
  Bool.false_ne_true

@[simp, grind =] theorem edz_adj_inr_inr_iff (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (b₁ b₂ : Bool) :
    (T.edz v P).graph.Adj (.inl (.inr b₁)) (.inl (.inr b₂)) ↔ b₁ ≠ b₂ := by rfl

@[simp, grind =] theorem edz_adj_inl_inl_iff (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (w₁ w₂ : EdzOtherVert V v) :
    (T.edz v P).graph.Adj (.inl (.inl w₁)) (.inl (.inl w₂)) ↔
      T.graph.Adj (.inl w₁.1) (.inl w₂.1) := by rfl

@[simp, grind =] theorem edz_adj_inl_arrow_iff (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (w : EdzOtherVert V v) (α : A) :
    (T.edz v P).graph.Adj (.inl (.inl w)) (.inr α) ↔ T.graph.Adj (.inl w.1) (.inr α) := by rfl

@[simp, grind =] theorem edz_adj_arrow_inl_iff (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (α : A) (w : EdzOtherVert V v) :
    (T.edz v P).graph.Adj (.inr α) (.inl (.inl w)) ↔ T.graph.Adj (.inr α) (.inl w.1) := by rfl

@[simp, grind =] theorem edz_adj_arrow_arrow_iff (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (α₁ α₂ : A) :
    (T.edz v P).graph.Adj (.inr α₁) (.inr α₂) ↔ T.graph.Adj (.inr α₁) (.inr α₂) := by rfl

@[simp, grind =] theorem edz_adj_v1_inl_iff (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (w : EdzOtherVert V v) :
    (T.edz v P).graph.Adj (.inl (.inr false)) (.inl (.inl w)) ↔
      s(.inl v, .inl w.1) ∈ P.fst := by rfl

@[simp, grind =] theorem edz_adj_inl_v1_iff (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (w : EdzOtherVert V v) :
    (T.edz v P).graph.Adj (.inl (.inl w)) (.inl (.inr false)) ↔
      s(.inl v, .inl w.1) ∈ P.fst := by rfl

@[simp, grind =] theorem edz_adj_v2_inl_iff (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (w : EdzOtherVert V v) :
    (T.edz v P).graph.Adj (.inl (.inr true)) (.inl (.inl w)) ↔
      s(.inl v, .inl w.1) ∈ P.snd := by rfl

@[simp, grind =] theorem edz_adj_inl_v2_iff (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (w : EdzOtherVert V v) :
    (T.edz v P).graph.Adj (.inl (.inl w)) (.inl (.inr true)) ↔
      s(.inl v, .inl w.1) ∈ P.snd := by rfl

@[simp, grind =] theorem edz_adj_v1_arrow_iff (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (α : A) :
    (T.edz v P).graph.Adj (.inl (.inr false)) (.inr α) ↔ s(.inl v, .inr α) ∈ P.fst := by rfl

@[simp, grind =] theorem edz_adj_arrow_v1_iff (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (α : A) :
    (T.edz v P).graph.Adj (.inr α) (.inl (.inr false)) ↔ s(.inl v, .inr α) ∈ P.fst := by rfl

@[simp, grind =] theorem edz_adj_v2_arrow_iff (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (α : A) :
    (T.edz v P).graph.Adj (.inl (.inr true)) (.inr α) ↔ s(.inl v, .inr α) ∈ P.snd := by rfl

@[simp, grind =] theorem edz_adj_arrow_v2_iff (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (α : A) :
    (T.edz v P).graph.Adj (.inr α) (.inl (.inr true)) ↔ s(.inl v, .inr α) ∈ P.snd := by rfl

@[simp, grind =] theorem edz_adjDec_v1_v2 (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v)))
    (h : (T.edz v P).graph.Adj (.inl (.inr false)) (.inl (.inr true))) :
    (T.edz v P).adjDec h = T.edzDecA2 v P := ofAdjDec_adjDec _ _ _ _ _ _ _ h

@[simp, grind =] theorem edz_adjDec_v2_v1 (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v)))
    (h : (T.edz v P).graph.Adj (.inl (.inr true)) (.inl (.inr false))) :
    (T.edz v P).adjDec h = T.edzDecA1 v P := ofAdjDec_adjDec _ _ _ _ _ _ _ h

@[simp, grind =] theorem edz_adjDec_inl_inl (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) {w₁ w₂ : EdzOtherVert V v}
    (h : (T.edz v P).graph.Adj (.inl (.inl w₁)) (.inl (.inl w₂))) :
    (T.edz v P).adjDec h = T.adjDec ((T.edz_adj_inl_inl_iff v P w₁ w₂).mp h) :=
  ofAdjDec_adjDec _ _ _ _ _ _ _ h

@[simp, grind =] theorem edz_adjDec_inl_arrow (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) {w : EdzOtherVert V v} {α : A}
    (h : (T.edz v P).graph.Adj (.inl (.inl w)) (.inr α)) :
    (T.edz v P).adjDec h = T.adjDec ((T.edz_adj_inl_arrow_iff v P w α).mp h) :=
  ofAdjDec_adjDec _ _ _ _ _ _ _ h

theorem edz_adjDec_v1_inl (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) {w : EdzOtherVert V v}
    (h : (T.edz v P).graph.Adj (.inl (.inr false)) (.inl (.inl w)))
    (hadj : T.graph.Adj (.inl v) (.inl w.1)) :
    (T.edz v P).adjDec h = T.adjDec hadj := ofAdjDec_adjDec _ _ _ _ _ _ _ h

theorem edz_adjDec_inl_v1 (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) {w : EdzOtherVert V v}
    (h : (T.edz v P).graph.Adj (.inl (.inl w)) (.inl (.inr false)))
    (hadj : T.graph.Adj (.inl w.1) (.inl v)) :
    (T.edz v P).adjDec h = T.adjDec hadj := ofAdjDec_adjDec _ _ _ _ _ _ _ h

theorem edz_adjDec_v2_inl (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) {w : EdzOtherVert V v}
    (h : (T.edz v P).graph.Adj (.inl (.inr true)) (.inl (.inl w)))
    (hadj : T.graph.Adj (.inl v) (.inl w.1)) :
    (T.edz v P).adjDec h = T.adjDec hadj := ofAdjDec_adjDec _ _ _ _ _ _ _ h

theorem edz_adjDec_inl_v2 (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) {w : EdzOtherVert V v}
    (h : (T.edz v P).graph.Adj (.inl (.inl w)) (.inl (.inr true)))
    (hadj : T.graph.Adj (.inl w.1) (.inl v)) :
    (T.edz v P).adjDec h = T.adjDec hadj := ofAdjDec_adjDec _ _ _ _ _ _ _ h

theorem edz_adjDec_v1_arrow (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) {α : A}
    (h : (T.edz v P).graph.Adj (.inl (.inr false)) (.inr α))
    (hadj : T.graph.Adj (.inl v) (.inr α)) :
    (T.edz v P).adjDec h = T.adjDec hadj := ofAdjDec_adjDec _ _ _ _ _ _ _ h

theorem edz_adjDec_v2_arrow (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) {α : A}
    (h : (T.edz v P).graph.Adj (.inl (.inr true)) (.inr α))
    (hadj : T.graph.Adj (.inl v) (.inr α)) :
    (T.edz v P).adjDec h = T.adjDec hadj := ofAdjDec_adjDec _ _ _ _ _ _ _ h

private theorem adjBigQ_edz_inr_bool (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (b : Bool)
    (hadj : (T.edz v P).graph.Adj (.inl (.inr b)) (.inl (.inr (!b)))) :
    (T.edz v P).adjBigQ hadj =
      ∏ x ∈ (Set.toFinite { x : { x : V ⊕ A // T.graph.Adj (.inl v) x } |
        s(.inl v, x.1) ∈ edzPart P b }).toFinset, T.adjDec x.2 := by
  classical
  rw [(T.edz v P).adjBigQ_def]; symm
  refine Finset.prod_bij
    (fun x hx ↦ ⟨edzLiftOther x.1 x.2.ne.symm, by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx
      change edzAdjAux T v P (.inr b) (edzCellKind (edzLiftOther x.1 x.2.ne.symm))
      rwa [edzCellKind_liftOther]⟩)
    (fun x _ ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; intro heq
      have hp := congrArg edzProj heq; rw [edzProj_liftOther] at hp; exact x.2.ne.symm hp)
    (fun x₁ _ x₂ _ heq ↦ Subtype.ext <| by
      have hp := congrArg edzProj (congrArg Subtype.val heq)
      rwa [edzProj_liftOther, edzProj_liftOther] at hp)
    (fun z' hz' ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz'
      rcases z' with ⟨(⟨w, hw⟩ | i) | α, hz_adj⟩
      · refine ⟨⟨.inl w, adj_of_mem_edzPart T v P b hz_adj⟩, ?_, rfl⟩
        rwa [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      · cases b <;> cases i <;> first | exact (hz_adj rfl).elim | exact (hz' rfl).elim
      · refine ⟨⟨.inr α, adj_of_mem_edzPart T v P b hz_adj⟩, ?_, rfl⟩
        rwa [Set.Finite.mem_toFinset, Set.mem_ofPred_eq])
    (fun x _ ↦ by
      rcases x with ⟨w | α, hx_adj⟩ <;> cases b
      · exact (T.edz_adjDec_v1_inl v P (w := ⟨w, fun h ↦ hx_adj.ne.symm (h ▸ rfl)⟩) _ hx_adj).symm
      · exact (T.edz_adjDec_v2_inl v P (w := ⟨w, fun h ↦ hx_adj.ne.symm (h ▸ rfl)⟩) _ hx_adj).symm
      · exact (T.edz_adjDec_v1_arrow v P _ hx_adj).symm
      · exact (T.edz_adjDec_v2_arrow v P _ hx_adj).symm)

@[simp] theorem adjBigQ_edz_v1 (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    (T.edz v P).adjBigQ (T.edz_adj v P) = T.edzDecA1 v P := by
  rw [T.edzDecA1_eq_prod_neighbors v P]; exact T.adjBigQ_edz_inr_bool v P false (T.edz_adj v P)

@[simp] theorem adjBigQ_edz_v2 (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    (T.edz v P).adjBigQ (T.edz_adj v P).symm = T.edzDecA2 v P := by
  rw [T.edzDecA2_eq_prod_neighbors v P]
  exact T.adjBigQ_edz_inr_bool v P true (T.edz_adj v P).symm

/-- The created edge $e = \{v_1, v_2\}$ in `T.edz v P` is a contractible determinant-zero edge. -/
theorem edz_isContractibleEdge (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    (T.edz v P).IsContractibleEdge (T.edz_adj v P) := by
  rw [isContractibleEdge_iff, T.edz_adjDec_v1_v2 v P, T.edz_adjDec_v2_v1 v P,
    T.adjBigQ_edz_v2 v P, T.adjBigQ_edz_v1 v P]
  exact ⟨rfl, rfl⟩

/-- The created edge $e = \{v_1, v_2\}$ in `T.edz v P` has determinant zero. -/
@[simp] theorem edz_adjDet_eq_zero (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    (T.edz v P).adjDet (T.edz_adj v P) = 0 :=
  (T.edz_isContractibleEdge v P).adjDet_eq_zero

/-- Swapping `P` to `P.swap` induces an isomorphism `T.edz v P.swap ≃ T.edz v P` exchanging $v_1$
(`.inr false`) and $v_2$ (`.inr true`). -/
noncomputable def edz_swap_iso (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    DecoratedTree.Iso (T.edz v P.swap) (T.edz v P) where
  vertEquiv := Equiv.sumCongr (Equiv.refl (EdzOtherVert V v))
    { toFun := not, invFun := not, left_inv := Bool.not_not, right_inv := Bool.not_not }
  arrowEquiv := Equiv.refl A
  adj_iff x' y' := by
    rcases x' with (w₁ | b₁) | α₁ <;> rcases y' with (w₂ | b₂) | α₂
    · rfl
    · cases b₂ <;> simp
    · rfl
    · cases b₁ <;> simp
    · cases b₁ <;> cases b₂ <;> simp
    · cases b₁ <;> simp
    · rfl
    · cases b₂ <;> simp
    · rfl
  f_map _ := rfl
  adjDec_map {x' y'} h₁ := by
    rcases x' with (w₁ | b₁) | α₁ <;> rcases y' with (w₂ | b₂) | α₂ <;>
      simp only [Equiv.sumCongr_apply, Equiv.coe_refl, Equiv.coe_fn_mk, Sum.map_inl, Sum.map_inr,
        id_eq] <;>
      intro h₂
    · rw [edz_adjDec_inl_inl, edz_adjDec_inl_inl]
    · cases b₂
      · have hadj := (adj_of_mem_edzPart T v P.swap false h₁).symm
        rw [T.edz_adjDec_inl_v2 v P h₂ hadj, T.edz_adjDec_inl_v1 v P.swap h₁ hadj]
      · have hadj := (adj_of_mem_edzPart T v P.swap true h₁).symm
        rw [T.edz_adjDec_inl_v1 v P h₂ hadj, T.edz_adjDec_inl_v2 v P.swap h₁ hadj]
    · rw [edz_adjDec_inl_arrow, edz_adjDec_inl_arrow]
    · cases b₁
      · have hadj := adj_of_mem_edzPart T v P.swap false h₁
        rw [T.edz_adjDec_v2_inl v P h₂ hadj, T.edz_adjDec_v1_inl v P.swap h₁ hadj]
      · have hadj := adj_of_mem_edzPart T v P.swap true h₁
        rw [T.edz_adjDec_v1_inl v P h₂ hadj, T.edz_adjDec_v2_inl v P.swap h₁ hadj]
    · cases b₁ <;> cases b₂
      · exact (h₁ rfl).elim
      · rw [T.edz_adjDec_v2_v1 v P h₂, T.edz_adjDec_v1_v2 v P.swap h₁, T.edzDecA2_swap v P]
      · rw [T.edz_adjDec_v1_v2 v P h₂, T.edz_adjDec_v2_v1 v P.swap h₁, T.edzDecA1_swap v P]
      · exact (h₁ rfl).elim
    · cases b₁
      · have hadj := adj_of_mem_edzPart T v P.swap false h₁
        rw [T.edz_adjDec_v2_arrow v P h₂ hadj, T.edz_adjDec_v1_arrow v P.swap h₁ hadj]
      · have hadj := adj_of_mem_edzPart T v P.swap true h₁
        rw [T.edz_adjDec_v1_arrow v P h₂ hadj, T.edz_adjDec_v2_arrow v P.swap h₁ hadj]
    · rw [adjDec_inr, adjDec_inr]
    · rw [adjDec_inr, adjDec_inr]
    · rw [adjDec_inr, adjDec_inr]

@[simp] theorem edz_swap_iso_vertEquiv_inl (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (w : EdzOtherVert V v) :
    (T.edz_swap_iso v P).vertEquiv (.inl w) = .inl w := by rfl

@[simp] theorem edz_swap_iso_vertEquiv_inr (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (b : Bool) :
    (T.edz_swap_iso v P).vertEquiv (.inr b) = .inr (!b) := by rfl

@[simp] theorem edz_swap_iso_arrowEquiv (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (α : A) :
    (T.edz_swap_iso v P).arrowEquiv α = α := by rfl

private def edzContractVertEquiv [DecidableEq V] (v : V) :
    ({ u : EdzVert V v // u ≠ .inr false ∧ u ≠ .inr true } ⊕ Unit) ≃ V where
  toFun
    | .inl ⟨.inl w, _⟩ => w.1
    | .inl ⟨.inr false, hu⟩ => (hu.1 rfl).elim
    | .inl ⟨.inr true, hu⟩ => (hu.2 rfl).elim
    | .inr () => v
  invFun w :=
    if hw : w ≠ v then .inl ⟨.inl ⟨w, hw⟩, ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩⟩ else .inr ()
  left_inv
    | .inl ⟨.inl ⟨w, hw⟩, _⟩ => by simp [hw]
    | .inl ⟨.inr false, hu⟩ => (hu.1 rfl).elim
    | .inl ⟨.inr true, hu⟩ => (hu.2 rfl).elim
    | .inr () => by simp
  right_inv w := by by_cases hw : w = v <;> simp [hw]

omit [Fintype V] [Fintype A] in
@[simp] private theorem edzContractVertEquiv_new [DecidableEq V] (v : V) (u : Unit) :
    edzContractVertEquiv v (.inr u) = v := rfl

omit [Fintype V] [Fintype A] in
@[simp] private theorem edzContractVertEquiv_inl [DecidableEq V] (v : V) (w : EdzOtherVert V v)
    (hu : (.inl w : EdzVert V v) ≠ .inr false ∧ (.inl w : EdzVert V v) ≠ .inr true) :
    edzContractVertEquiv v (.inl ⟨.inl w, hu⟩) = w.1 := rfl

/-- Contracting the created edge $e = \{v_1, v_2\}$ of `T.edz v P` recovers a decorated tree
canonically isomorphic to `T`. -/
noncomputable def contractZeroDetEdge_edz_iso [DecidableEq V] (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    DecoratedTree.Iso
      ((T.edz v P).contractZeroDetEdge (T.edz_adj v P) (T.edz_isContractibleEdge v P)) T where
  vertEquiv := edzContractVertEquiv v
  arrowEquiv := Equiv.refl A
  adj_iff x' y' := by
    have hmem_iff : ∀ y : V ⊕ A,
        (s(.inl v, y) ∈ P.fst ∨ s(.inl v, y) ∈ P.snd) ↔ T.graph.Adj (.inl v) y := fun y ↦ by
      rw [P.mem_or_iff, T.mem_incidentEdges, T.graph.mem_edgeSet]
      exact ⟨And.left, fun h ↦ ⟨h, Sym2.mem_mk_left _ _⟩⟩
    rcases x' with (⟨w₁ | b₁, hu₁⟩ | u₁) | α₁
    · rcases y' with (⟨w₂ | b₂, hu₂⟩ | u₂) | α₂
      · simp
      · cases b₂ <;> [exact (hu₂.1 rfl).elim; exact (hu₂.2 rfl).elim]
      · cases u₂
        simp only [Equiv.sumCongr_apply, Sum.map_inl, edzContractVertEquiv_inl,
          edzContractVertEquiv_new, contractZeroDetEdge_adj_inl_new_iff, edz_adj_inl_v1_iff,
          edz_adj_inl_v2_iff, hmem_iff]
        exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩
      · simp
    · cases b₁ <;> [exact (hu₁.1 rfl).elim; exact (hu₁.2 rfl).elim]
    · cases u₁
      rcases y' with (⟨w₂ | b₂, hu₂⟩ | u₂) | α₂
      · simp only [Equiv.sumCongr_apply, Sum.map_inl, edzContractVertEquiv_new,
          edzContractVertEquiv_inl, contractZeroDetEdge_adj_new_inl_iff, edz_adj_v1_inl_iff,
          edz_adj_v2_inl_iff, hmem_iff]
      · cases b₂ <;> [exact (hu₂.1 rfl).elim; exact (hu₂.2 rfl).elim]
      · cases u₂
        simp only [Equiv.sumCongr_apply, Sum.map_inl, edzContractVertEquiv_new]
        exact ⟨fun h ↦ (T.graph.loopless.irrefl (.inl v) h).elim,
          fun h ↦ ((T.edz v P).contractZeroDetEdge_adj_new_new
            (T.edz_adj v P) (T.edz_isContractibleEdge v P) h).elim⟩
      · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
          edzContractVertEquiv_new, contractZeroDetEdge_adj_new_inr_iff, edz_adj_v1_arrow_iff,
          edz_adj_v2_arrow_iff, hmem_iff]
    · rcases y' with (⟨w₂ | b₂, hu₂⟩ | u₂) | α₂
      · simp
      · cases b₂ <;> [exact (hu₂.1 rfl).elim; exact (hu₂.2 rfl).elim]
      · cases u₂
        simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
          edzContractVertEquiv_new, contractZeroDetEdge_adj_inr_new_iff, edz_adj_arrow_v1_iff,
          edz_adj_arrow_v2_iff, hmem_iff]
        exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩
      · simp
  f_map α := ((T.edz v P).contractZeroDetEdge_f_apply
      (T.edz_adj v P) (T.edz_isContractibleEdge v P) α).symm
  adjDec_map {x' y'} h₁ h₂ := by
    rcases x' with (⟨w₁ | b₁, hu₁⟩ | u₁) | α₁
    · rcases y' with (⟨w₂ | b₂, hu₂⟩ | u₂) | α₂
      · rw [contractZeroDetEdge_adjDec_inl_inl, edz_adjDec_inl_inl]; rfl
      · cases b₂ <;> [exact (hu₂.1 rfl).elim; exact (hu₂.2 rfl).elim]
      · cases u₂
        rcases ((T.edz v P).contractZeroDetEdge_adj_inl_new_iff
            (T.edz_adj v P) (T.edz_isContractibleEdge v P) ⟨.inl w₁, hu₁⟩).mp h₁ with hl | hr
        · rw [(T.edz v P).contractZeroDetEdge_adjDec_inl_new_left
            (T.edz_adj v P) (T.edz_isContractibleEdge v P) h₁ hl,
            T.edz_adjDec_inl_v1 v P hl h₂]; rfl
        · rw [(T.edz v P).contractZeroDetEdge_adjDec_inl_new_right
            (T.edz_adj v P) (T.edz_isContractibleEdge v P) h₁ hr,
            T.edz_adjDec_inl_v2 v P hr h₂]; rfl
      · rw [contractZeroDetEdge_adjDec_inl_inr, edz_adjDec_inl_arrow]; rfl
    · cases b₁ <;> [exact (hu₁.1 rfl).elim; exact (hu₁.2 rfl).elim]
    · cases u₁
      rcases y' with (⟨w₂ | b₂, hu₂⟩ | u₂) | α₂
      · rcases ((T.edz v P).contractZeroDetEdge_adj_new_inl_iff
            (T.edz_adj v P) (T.edz_isContractibleEdge v P) ⟨.inl w₂, hu₂⟩).mp h₁ with hl | hr
        · rw [(T.edz v P).contractZeroDetEdge_adjDec_new_inl_left
            (T.edz_adj v P) (T.edz_isContractibleEdge v P) h₁ hl,
            T.edz_adjDec_v1_inl v P hl h₂]; rfl
        · rw [(T.edz v P).contractZeroDetEdge_adjDec_new_inl_right
            (T.edz_adj v P) (T.edz_isContractibleEdge v P) h₁ hr,
            T.edz_adjDec_v2_inl v P hr h₂]; rfl
      · cases b₂ <;> [exact (hu₂.1 rfl).elim; exact (hu₂.2 rfl).elim]
      · cases u₂; exact (h₁.ne rfl).elim
      · rcases ((T.edz v P).contractZeroDetEdge_adj_new_inr_iff
            (T.edz_adj v P) (T.edz_isContractibleEdge v P) α₂).mp h₁ with hl | hr
        · rw [(T.edz v P).contractZeroDetEdge_adjDec_new_inr_left
            (T.edz_adj v P) (T.edz_isContractibleEdge v P) h₁ hl,
            T.edz_adjDec_v1_arrow v P hl h₂]; rfl
        · rw [(T.edz v P).contractZeroDetEdge_adjDec_new_inr_right
            (T.edz_adj v P) (T.edz_isContractibleEdge v P) h₁ hr,
            T.edz_adjDec_v2_arrow v P hr h₂]; rfl
    · simp only [Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inr, id_eq, adjDec_inr]

@[simp] theorem contractZeroDetEdge_edz_iso_vertEquiv_new [DecidableEq V] (T : DecoratedTree V A)
    (v : V) (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    (T.contractZeroDetEdge_edz_iso v P).vertEquiv (.inr ()) = v := by rfl

@[simp] theorem contractZeroDetEdge_edz_iso_vertEquiv_inl [DecidableEq V] (T : DecoratedTree V A)
    (v : V) (P : TwoPrepartition (T.incidentEdges (.inl v))) (w : EdzOtherVert V v)
    (hu : (.inl w : EdzVert V v) ≠ .inr false ∧ (.inl w : EdzVert V v) ≠ .inr true) :
    (T.contractZeroDetEdge_edz_iso v P).vertEquiv (.inl ⟨.inl w, hu⟩) = w.1 := by rfl

@[simp] theorem contractZeroDetEdge_edz_iso_arrowEquiv [DecidableEq V] (T : DecoratedTree V A)
    (v : V) (P : TwoPrepartition (T.incidentEdges (.inl v))) (α : A) :
    (T.contractZeroDetEdge_edz_iso v P).arrowEquiv α = α := by rfl

/-- Creating a determinant-zero edge preserves global multiplicity $M(\mathcal{T}_0) =
M(\mathcal{T})$. -/
@[simp] theorem M_edz (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    (T.edz v P).M = T.M := by
  classical
  exact ((T.edz v P).M_contractZeroDetEdge (T.edz_adj v P)
    (T.edz_isContractibleEdge v P)).symm.trans (T.contractZeroDetEdge_edz_iso v P).M_eq.symm

/-- Creating a determinant-zero edge preserves $F(\mathcal{T}_0) = F(\mathcal{T})$. -/
@[simp] theorem F_edz (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    (T.edz v P).F = T.F := by
  classical
  exact ((T.edz v P).F_contractZeroDetEdge (T.edz_adj v P)
    (T.edz_isContractibleEdge v P)).symm.trans (T.contractZeroDetEdge_edz_iso v P).F_eq.symm

/-- Multiplicity identity $N_{v_1} = N_v$ at `.inr false` in `T.edz v P`. -/
@[simp] theorem mult_edz_v1 (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    (T.edz v P).mult (.inl (.inr false)) = T.mult (.inl v) := by
  classical
  simpa using ((T.contractZeroDetEdge_edz_iso v P).mult_eq (.inl (.inr ()))).symm

/-- Multiplicity identity $N_{v_2} = N_v$ at `.inr true` in `T.edz v P`. -/
@[simp] theorem mult_edz_v2 (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    (T.edz v P).mult (.inl (.inr true)) = T.mult (.inl v) := by
  rw [← mult_eq_of_isContractibleEdge (T.edz_isContractibleEdge v P), T.mult_edz_v1 v P]

/-- Multiplicity preservation at every vertex $w \neq v$ in `T.edz v P`. -/
@[simp] theorem mult_edz_inl (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (w : EdzOtherVert V v) :
    (T.edz v P).mult (.inl (.inl w)) = T.mult (.inl w.1) := by
  classical
  have hu : (.inl w : EdzVert V v) ≠ .inr false ∧ (.inl w : EdzVert V v) ≠ .inr true :=
    ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩
  simpa using ((T.contractZeroDetEdge_edz_iso v P).mult_eq (.inl (.inl ⟨.inl w, hu⟩))).symm

/-- Multiplicity preservation at every arrow $\alpha \in \mathcal{A}$ in `T.edz v P`. -/
@[simp] theorem mult_edz_inr (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (α : A) :
    (T.edz v P).mult (.inr α) = T.mult (.inr α) := by
  classical
  simpa using ((T.contractZeroDetEdge_edz_iso v P).mult_eq (.inr α)).symm

end EdgeCreation

/-! ### Eisenbud–Neumann splitting at a vertex $(v, \mathscr{P})$ -/

section ENSplitVertex

variable {V A : Type u} [Fintype V] [Fintype A]

/-- Left tree $\mathcal{T}_1$ of the Eisenbud–Neumann splitting $\mathrm{ENSpl}(\mathcal{T}, v,
\mathscr{P})$ at $(v, \mathscr{P})$, defined as `(T.edz v P).enSplitLeft (T.edz_adj v P)`. -/
noncomputable def enSplitVertexLeft (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    DecoratedTree ((T.edz v P).CutVert (.inl (.inr false)) (.inl (.inr true)))
      ((T.edz v P).CutArrow (.inl (.inr false)) (.inl (.inr true)) ⊕ Unit) :=
  (T.edz v P).enSplitLeft (T.edz_adj v P)

theorem enSplitVertexLeft_def (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    T.enSplitVertexLeft v P = (T.edz v P).enSplitLeft (T.edz_adj v P) := by rfl

/-- Right tree $\mathcal{T}_2$ of the Eisenbud–Neumann splitting $\mathrm{ENSpl}(\mathcal{T}, v,
\mathscr{P})$ at $(v, \mathscr{P})$, defined as `(T.edz v P).enSplitRight (T.edz_adj v P)`. -/
noncomputable def enSplitVertexRight (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    DecoratedTree ((T.edz v P).CutVert (.inl (.inr true)) (.inl (.inr false)))
      ((T.edz v P).CutArrow (.inl (.inr true)) (.inl (.inr false)) ⊕ Unit) :=
  (T.edz v P).enSplitRight (T.edz_adj v P)

theorem enSplitVertexRight_def (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    T.enSplitVertexRight v P = (T.edz v P).enSplitRight (T.edz_adj v P) := by rfl

/-- Degree $d \in \mathbb{N}$ of the Eisenbud–Neumann splitting $\mathrm{ENSpl}(\mathcal{T}, v,
\mathscr{P})$. -/
noncomputable def enSplitVertexDegree (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) : ℕ :=
  (T.edz v P).enSplitDegree (T.edz_adj v P)

theorem enSplitVertexDegree_def (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    T.enSplitVertexDegree v P = (T.edz v P).enSplitDegree (T.edz_adj v P) := by rfl

/-- Type $t \in \{-1, 0, 1\}$ of the Eisenbud–Neumann splitting $\mathrm{ENSpl}(\mathcal{T}, v,
\mathscr{P})$. -/
noncomputable def enSplitVertexType (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) : ℤ :=
  (T.edz v P).enSplitType (T.edz_adj v P)

theorem enSplitVertexType_def (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    T.enSplitVertexType v P = (T.edz v P).enSplitType (T.edz_adj v P) := by rfl

/-- The type of a vertex EN-splitting belongs to `{-1, 0, 1}`. -/
theorem enSplitVertexType_mem (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    T.enSplitVertexType v P ∈ ({-1, 0, 1} : Set ℤ) :=
  (T.edz v P).enSplitType_mem (T.edz_adj v P)

/-- Additive formula for global multiplicity $M$ under vertex EN-splitting:
$M(\mathcal{T}_1) + M(\mathcal{T}_2) = M(\mathcal{T}) + t d$. -/
theorem M_enSplitVertex (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    (T.enSplitVertexLeft v P).M + (T.enSplitVertexRight v P).M =
      T.M + T.enSplitVertexType v P * (T.enSplitVertexDegree v P : ℤ) := by
  rw [enSplitVertexLeft_def, enSplitVertexRight_def, enSplitVertexType_def,
    enSplitVertexDegree_def, (T.edz v P).M_enSplitEdge (T.edz_adj v P), T.M_edz v P]

/-- Additive formula for $F$ under vertex EN-splitting:
$F(\mathcal{T}_1) + F(\mathcal{T}_2) = F(\mathcal{T}) + (2 - |t|) d$. -/
theorem F_enSplitVertex (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    (T.enSplitVertexLeft v P).F + (T.enSplitVertexRight v P).F =
      T.F + (2 - |T.enSplitVertexType v P|) * (T.enSplitVertexDegree v P : ℤ) := by
  rw [enSplitVertexLeft_def, enSplitVertexRight_def, enSplitVertexType_def,
    enSplitVertexDegree_def, (T.edz v P).F_enSplitEdge (T.edz_adj v P), T.F_edz v P]

/-- Modulo-`2` congruence for $M + F$ under vertex EN-splitting:
$M(\mathcal{T}) + F(\mathcal{T}) \equiv (M(\mathcal{T}_1) + F(\mathcal{T}_1)) +
(M(\mathcal{T}_2) + F(\mathcal{T}_2)) \pmod{2}$. -/
theorem modEq_M_add_F_enSplitVertex (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    T.M + T.F ≡
      ((T.enSplitVertexLeft v P).M + (T.enSplitVertexLeft v P).F) +
        ((T.enSplitVertexRight v P).M + (T.enSplitVertexRight v P).F) [ZMOD 2] := by
  rw [← T.M_edz v P, ← T.F_edz v P, enSplitVertexLeft_def, enSplitVertexRight_def]
  exact (T.edz v P).modEq_M_add_F_enSplitEdge (T.edz_adj v P)

/-- Parity equivalence for $M(\mathcal{T}) + F(\mathcal{T})$ across a vertex EN-splitting. -/
theorem even_M_add_F_iff_enSplitVertex (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    Even (T.M + T.F) ↔
      Even (((T.enSplitVertexLeft v P).M + (T.enSplitVertexLeft v P).F) +
        ((T.enSplitVertexRight v P).M + (T.enSplitVertexRight v P).F)) := by
  rw [even_iff_two_dvd, even_iff_two_dvd]
  exact (T.modEq_M_add_F_enSplitVertex v P).dvd_iff

/-- If both branches of a vertex EN-splitting have even $M + F$, then $M(\mathcal{T}) +
F(\mathcal{T})$ is even. -/
theorem even_M_add_F_of_enSplitVertex (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v)))
    (h₁ : Even ((T.enSplitVertexLeft v P).M + (T.enSplitVertexLeft v P).F))
    (h₂ : Even ((T.enSplitVertexRight v P).M + (T.enSplitVertexRight v P).F)) :
    Even (T.M + T.F) :=
  (T.even_M_add_F_iff_enSplitVertex v P).mpr (h₁.add h₂)

end ENSplitVertex

end DecoratedTree

end Papers.arxiv_2409_11559
