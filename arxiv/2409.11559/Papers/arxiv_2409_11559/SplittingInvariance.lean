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

public import Papers.arxiv_2409_11559.Basic
public import Papers.arxiv_2409_11559.Defs
public import Papers.arxiv_2409_11559.EdgeCreation
public import Papers.arxiv_2409_11559.ENSplitting
public import Papers.arxiv_2409_11559.GoodPairs
public import Papers.arxiv_2409_11559.Splitting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Decorated Trees: Invariance under Edge and Vertex Splitting, Dead Ends, and Arrow Splitting

This module formalizes the additive invariant formulas ($M$ and $F$) and edge-determinant formulas
for edge splitting $\mathrm{Spl}(\mathcal{T}, e)$ and vertex splitting
$\mathrm{Spl}(\mathcal{T}, v, \mathscr{P})$, the specialization to splitting at a dead end, and
the arrow-edge splitting API preserving pseudo-roots and strictly decreasing the count of non-unit
nonzero arrows under standard Lean axioms, following Cassou-Noguès and Daigle
(`arXiv:2409.11559v3`).

## Main declarations

* `Papers.arxiv_2409_11559.DecoratedTree.arrowF_splitLeft_inl`,
  `Papers.arxiv_2409_11559.DecoratedTree.arrowF_splitLeft_unitArrow`,
  `Papers.arxiv_2409_11559.DecoratedTree.M_splitLeft_eq`,
  `Papers.arxiv_2409_11559.DecoratedTree.F_splitLeft_eq`,
  `Papers.arxiv_2409_11559.DecoratedTree.M_splitLeft_add_M_splitRight`,
  `Papers.arxiv_2409_11559.DecoratedTree.F_splitLeft_add_F_splitRight`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitDegree_dvd_mult_left`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitDegree_mul_edgeDet_splitLeft`,
  `Papers.arxiv_2409_11559.DecoratedTree.edgeDet_splitLeft_eq_neg_mult_div`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitDegree_dvd_mult_right`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitDegree_mul_edgeDet_splitRight`,
  `Papers.arxiv_2409_11559.DecoratedTree.edgeDet_splitRight_eq_neg_mult_div`:
  additive invariant formulas and edge-determinant formulas for edge splitting.
* `Papers.arxiv_2409_11559.DecoratedTree.splitVertexLeft`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitVertexRight`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitVertexDegree`,
  `Papers.arxiv_2409_11559.DecoratedTree.M_splitVertexLeft_add_M_splitVertexRight`,
  `Papers.arxiv_2409_11559.DecoratedTree.F_splitVertexLeft_add_F_splitVertexRight`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitVertexDegree_dvd_mult`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitVertexDegree_mul_edgeDet_splitVertexLeft`,
  `Papers.arxiv_2409_11559.DecoratedTree.edgeDet_splitVertexLeft_eq_neg_mult_div`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitVertexDegree_mul_edgeDet_splitVertexRight`,
  `Papers.arxiv_2409_11559.DecoratedTree.edgeDet_splitVertexRight_eq_neg_mult_div`:
  vertex splitting $\mathrm{Spl}(\mathcal{T}, v, \mathscr{P})$ and its invariant and
  edge-determinant formulas.
* `Papers.arxiv_2409_11559.DecoratedTree.pVal_deadEnd_left`,
  `Papers.arxiv_2409_11559.DecoratedTree.adjDec_mul_pVal_deadEnd_right`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitDegree_deadEnd`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitParamA1_deadEnd`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitParamX1_deadEnd`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitParamA2_deadEnd`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitParamX2_deadEnd`,
  `Papers.arxiv_2409_11559.DecoratedTree.M_splitRight_deadEnd`,
  `Papers.arxiv_2409_11559.DecoratedTree.F_splitRight_deadEnd`,
  `Papers.arxiv_2409_11559.DecoratedTree.M_splitLeft_deadEnd`,
  `Papers.arxiv_2409_11559.DecoratedTree.F_splitLeft_deadEnd`:
  specialization of edge splitting to a dead end.
* `Papers.arxiv_2409_11559.DecoratedTree.splitDegree_nonZeroArrow`,
  `Papers.arxiv_2409_11559.DecoratedTree.M_splitRight_nonZeroArrow`,
  `Papers.arxiv_2409_11559.DecoratedTree.F_splitRight_nonZeroArrow`,
  `Papers.arxiv_2409_11559.DecoratedTree.M_splitLeft_nonZeroArrow`,
  `Papers.arxiv_2409_11559.DecoratedTree.F_splitLeft_nonZeroArrow`,
  `Papers.arxiv_2409_11559.DecoratedTree.isPseudoRoot_splitLeft_arrow`,
  `Papers.arxiv_2409_11559.PseudoRootedTree.splitArrowLeft`,
  `Papers.arxiv_2409_11559.DecoratedTree.card_nonUnitNonZeroArrows_splitLeft_arrow`:
  arrow-edge splitting API for nonzero arrows and pseudo-rooted trees.

## Source correspondence

* Vertex splitting (`4512943mnbvxclfayqu53678xaw3cdrvubhlpmhlm0hkjnt7yfgd`) —
  `DecoratedTree.splitVertexLeft`, `DecoratedTree.splitVertexRight`,
  `DecoratedTree.splitVertexDegree`
* Invariance of $M$, $F$, and edge determinants under edge and vertex splitting
  (`dBfo23bn6i8404f8hfwA7ylfaroj`) — `DecoratedTree.M_splitLeft_add_M_splitRight`,
  `DecoratedTree.F_splitLeft_add_F_splitRight`, `DecoratedTree.splitDegree_mul_edgeDet_splitLeft`,
  `DecoratedTree.edgeDet_splitLeft_eq_neg_mult_div`,
  `DecoratedTree.M_splitVertexLeft_add_M_splitVertexRight`,
  `DecoratedTree.F_splitVertexLeft_add_F_splitVertexRight`,
  `DecoratedTree.splitVertexDegree_mul_edgeDet_splitVertexLeft`,
  `DecoratedTree.edgeDet_splitVertexLeft_eq_neg_mult_div`
* Splitting at a dead end — `DecoratedTree.pVal_deadEnd_left`,
  `DecoratedTree.adjDec_mul_pVal_deadEnd_right`, `DecoratedTree.splitDegree_deadEnd`,
  `DecoratedTree.splitParamA1_deadEnd`, `DecoratedTree.splitParamX1_deadEnd`,
  `DecoratedTree.splitParamA2_deadEnd`, `DecoratedTree.splitParamX2_deadEnd`,
  `DecoratedTree.M_splitRight_deadEnd`, `DecoratedTree.F_splitRight_deadEnd`,
  `DecoratedTree.M_splitLeft_deadEnd`, `DecoratedTree.F_splitLeft_deadEnd`
* Arrow-edge splitting for pseudo-rooted trees (`ieirywu76cbeHgl3uy87wVh827t36273892`) —
  `DecoratedTree.splitDegree_nonZeroArrow`, `DecoratedTree.M_splitRight_nonZeroArrow`,
  `DecoratedTree.F_splitRight_nonZeroArrow`, `DecoratedTree.M_splitLeft_nonZeroArrow`,
  `DecoratedTree.F_splitLeft_nonZeroArrow`, `DecoratedTree.isPseudoRoot_splitLeft_arrow`,
  `PseudoRootedTree.splitArrowLeft`, `DecoratedTree.card_nonUnitNonZeroArrows_splitLeft_arrow`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11559

universe u

namespace DecoratedTree

/-! ### Edge splitting invariants and edge determinants -/

section EdgeSplittingInvariance

variable {V A : Type u} [Fintype V] [Fintype A]

private theorem pVal_arrowEdge_eq_mult {W B : Type u} [Fintype W] [Fintype B]
    (T : DecoratedTree W B) (α : B) :
    T.pVal (.inr α) (T.arrowEdge α) = T.mult (.inr α) := by
  classical
  rw [T.pVal_def, T.mult_def]
  refine Finset.sum_bij
    (fun β _ ↦ ⟨β.1, T.ne_inr_of_mem_arrowDir β.2⟩)
    (fun β _ ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact (T.mem_arrowDir.mp β.2).1)
    (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq))
    (fun β hβ ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hβ
      refine ⟨⟨β.1, T.mem_arrowDir.mpr ⟨hβ, ?_⟩⟩, Finset.mem_attach _ _, rfl⟩
      have hnil : ¬(T.uniquePath (.inr α) (.inr β.1)).Nil :=
        SimpleGraph.Walk.not_nil_of_ne β.2
      have hsnd : (T.uniquePath (.inr α) (.inr β.1)).snd = T.arrowNeighbor α :=
        T.adj_inr_iff.mp ((T.uniquePath (.inr α) (.inr β.1)).adj_snd hnil)
      rw [T.arrowEdge_def, ← hsnd]
      exact (T.uniquePath (.inr α) (.inr β.1)).edge_firstDart hnil ▸
        List.mem_map_of_mem ((T.uniquePath (.inr α) (.inr β.1)).firstDart_mem_darts hnil))
    (fun β _ ↦ by
      rw [T.xVal_eq_adjBigQ_mul_xHatVal, T.adjBigQ_inr, one_mul])

/-- Every old arrow `α` in `T.splitLeft hadj` has the same GCD invariant `arrowF` as in `T`. -/
@[simp] theorem arrowF_splitLeft_inl (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (α : T.CutArrow x₁ x₂) :
    (T.splitLeft hadj).arrowF (.inl α) = T.arrowF α.1 := by
  rw [(T.splitLeft hadj).arrowF_def, T.arrowF_def, pVal_arrowEdge_eq_mult,
    pVal_arrowEdge_eq_mult, T.splitLeft_f_inl]
  exact congrArg (Int.gcd (T.f α.1)) (T.mult_splitLeft_liftCell hadj (x := .inr α.1) α.2)

/-- Every newly attached unit arrow `.inr (.inr j)` in `T.splitLeft hadj` has `arrowF = 1`. -/
@[simp] theorem arrowF_splitLeft_unitArrow (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (j : Fin (T.splitDegree hadj)) :
    (T.splitLeft hadj).arrowF (.inr (.inr j)) = 1 :=
  (T.splitLeft hadj).arrowF_eq_one_of_eq_one_or_eq_neg_one
    (Or.inl (T.splitLeft_f_unitArrow hadj j))

/-- Formula for `M(T.splitLeft hadj)` as the negative weighted sum over original zero cells on the
`x₁`-side of `e = {x₁, x₂}`. -/
theorem M_splitLeft_eq (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (hadj : T.graph.Adj x₁ x₂) :
    (T.splitLeft hadj).M =
      -∑ x ∈ (Set.toFinite { x : V ⊕ A | T.IsZeroCell x ∧
          s(x₁, x₂) ∉ (T.uniquePath x₁ x).edges }).toFinset,
        T.mult x * ((T.valency x : ℤ) - 2) := by
  classical
  let T₁ := T.splitLeft hadj
  have hgp := T.isGoodPair_splitLeft hadj
  have hα₀ : hgp.zeroArrow = .inr (.inl ()) :=
    (hgp.eq_zeroArrow_of_mem_zeroArrows (by rw [mem_zeroArrows, T.splitLeft_f_zeroArrow])
      (T.splitAnchor_ne_new hadj (.inl ())).symm (T.splitLeft_adj_z_zeroArrow hadj)).symm
  rw [hgp.M_eq_neg_sum_erase, hα₀]
  congr 1
  symm
  refine Finset.sum_bij
    (fun x hx ↦ T.splitLiftCell hadj x ((Set.Finite.mem_toFinset _).mp hx).2)
    (fun x hx ↦ by
      obtain ⟨hx_zero, hx_not⟩ := (Set.Finite.mem_toFinset _).mp hx
      rw [Finset.mem_erase, Finset.mem_erase, T₁.mem_zeroCells]
      refine ⟨T.splitLiftCell_ne_new hadj hx_not (.inl ()),
        T.splitLiftCell_ne_z hadj hx_not, ?_⟩
      rcases x with v | α
      · exact T₁.isZeroCell_inl (.inl ⟨v, hx_not⟩)
      · rw [T.splitLiftCell_inr, T₁.isZeroCell_inr, T₁.mem_zeroArrows]
        have hf := T.splitLeft_f_inl hadj ⟨α, hx_not⟩
        rw [hf]
        exact T.mem_zeroArrows.mp (T.isZeroCell_inr.mp hx_zero))
    (fun x hx y hy heq ↦ by
      rcases x with vx | αx <;> rcases y with vy | αy
      · rw [T.splitLiftCell_inl, T.splitLiftCell_inl] at heq
        exact congrArg Sum.inl (Subtype.mk.inj (Sum.inl.inj (Sum.inl.inj heq)))
      · rw [T.splitLiftCell_inl, T.splitLiftCell_inr] at heq; cases heq
      · rw [T.splitLiftCell_inr, T.splitLiftCell_inl] at heq; cases heq
      · rw [T.splitLiftCell_inr, T.splitLiftCell_inr] at heq
        exact congrArg Sum.inr (Subtype.mk.inj (Sum.inl.inj (Sum.inr.inj heq))))
    (fun c hc ↦ by
      obtain ⟨hc_ne_α₀, hc2⟩ := Finset.mem_erase.mp hc
      obtain ⟨hc_ne_z, hc_zero⟩ := Finset.mem_erase.mp hc2
      rw [T₁.mem_zeroCells] at hc_zero
      rcases c with (v | ⟨⟩) | (α | (⟨⟩ | j))
      · exact ⟨.inl v.1, (Set.Finite.mem_toFinset _).mpr ⟨T.isZeroCell_inl v.1, v.2⟩, rfl⟩
      · exact (hc_ne_z rfl).elim
      · rw [T₁.isZeroCell_inr, T₁.mem_zeroArrows, T.splitLeft_f_inl] at hc_zero
        exact ⟨.inr α.1, (Set.Finite.mem_toFinset _).mpr
          ⟨T.isZeroCell_inr.mpr (T.mem_zeroArrows.mpr hc_zero), α.2⟩, rfl⟩
      · exact (hc_ne_α₀ rfl).elim
      · rw [T₁.isZeroCell_inr, T₁.mem_zeroArrows, T.splitLeft_f_unitArrow] at hc_zero
        omega)
    (fun x hx ↦ by
      have hx_not := ((Set.Finite.mem_toFinset _).mp hx).2
      rw [T.mult_splitLeft_liftCell hadj hx_not, T.splitLeft_valency_liftCell hadj hx_not])

/-- Additive invariance of global multiplicity $M$ under edge splitting:
$M(\mathcal{T}_1) + M(\mathcal{T}_2) = M(\mathcal{T})$. -/
theorem M_splitLeft_add_M_splitRight (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.splitLeft hadj).M + (T.splitRight hadj).M = T.M := by
  classical
  rw [T.splitRight_def hadj, T.M_splitLeft_eq hadj, T.M_splitLeft_eq hadj.symm]
  let X₁ := (Set.toFinite { x : V ⊕ A | T.IsZeroCell x ∧
    s(x₁, x₂) ∉ (T.uniquePath x₁ x).edges }).toFinset
  let X₂ := (Set.toFinite { x : V ⊕ A | T.IsZeroCell x ∧
    s(x₂, x₁) ∉ (T.uniquePath x₂ x).edges }).toFinset
  have hpart : T.zeroCells = X₁ ∪ X₂ := by
    ext x
    simp only [T.mem_zeroCells, Finset.mem_union, X₁, X₂, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, T.notMem_edges_uniquePath_symm_iff hadj]
    tauto
  have hdisj : Disjoint X₁ X₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx₁ hx₂
    exact hx₁.2 ((T.notMem_edges_uniquePath_symm_iff hadj x).mp hx₂.2)
  rw [T.M_def, hpart, Finset.sum_union hdisj]
  ring

/-- Formula for `F(T.splitLeft hadj)` as the splitting degree $d$ plus the sum of `arrowF` over
original nonzero arrows on the `x₁`-side of `e = {x₁, x₂}`. -/
theorem F_splitLeft_eq (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (hadj : T.graph.Adj x₁ x₂) :
    (T.splitLeft hadj).F =
      (T.splitDegree hadj : ℤ) +
        ∑ α ∈ T.arrowDirCompl x₁ s(x₁, x₂), (T.arrowF α : ℤ) := by
  classical
  let T₁ := T.splitLeft hadj
  rw [T₁.F_def]
  let A_old := T₁.nonZeroArrows.filter (fun β ↦ ∃ α : T.CutArrow x₁ x₂, β = .inl α)
  let A_new := T₁.nonZeroArrows.filter (fun β ↦ ¬∃ α : T.CutArrow x₁ x₂, β = .inl α)
  have hpart : T₁.nonZeroArrows = A_new ∪ A_old := by
    ext β; simp only [Finset.mem_union, A_new, A_old, Finset.mem_filter]; tauto
  have hdisj : Disjoint A_new A_old :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  · have hbij : (∑ β ∈ A_new, (T₁.arrowF β : ℤ)) =
        ∑ _j : Fin (T.splitDegree hadj), (1 : ℤ) := by
      symm
      refine Finset.sum_bij (fun j _ ↦ .inr (.inr j))
        (fun j _ ↦ by
          rw [Finset.mem_filter, T.mem_nonZeroArrows_splitLeft_iff]
          exact ⟨Or.inr ⟨j, rfl⟩, by simp⟩)
        (fun _ _ _ _ heq ↦ Sum.inr.inj (Sum.inr.inj heq))
        (fun β hβ ↦ by
          obtain ⟨hm, hnot⟩ := Finset.mem_filter.mp hβ
          rcases (T.mem_nonZeroArrows_splitLeft_iff hadj β).mp hm with ⟨α, rfl, _⟩ | ⟨j, rfl⟩
          · exact (hnot ⟨α, rfl⟩).elim
          · exact ⟨j, Finset.mem_univ j, rfl⟩)
        (fun j _ ↦ by rw [T.arrowF_splitLeft_unitArrow hadj j]; rfl)
    rw [hbij, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · symm
    refine Finset.sum_bij
      (fun α hα ↦ .inl ⟨α, (T.mem_arrowDirCompl.mp hα).2⟩)
      (fun α hα ↦ by
        rw [Finset.mem_filter, T.mem_nonZeroArrows_splitLeft_iff]
        exact ⟨Or.inl ⟨⟨α, (T.mem_arrowDirCompl.mp hα).2⟩, rfl, (T.mem_arrowDirCompl.mp hα).1⟩,
          ⟨⟨α, (T.mem_arrowDirCompl.mp hα).2⟩, rfl⟩⟩)
      (fun _ _ _ _ heq ↦ Subtype.mk.inj (Sum.inl.inj heq))
      (fun β hβ ↦ by
        obtain ⟨hm, α, rfl⟩ := Finset.mem_filter.mp hβ
        rcases (T.mem_nonZeroArrows_splitLeft_iff hadj (.inl α)).mp hm with
          ⟨α', hα', hnz⟩ | ⟨j, hj⟩
        · cases Sum.inl.inj hα'
          exact ⟨α.1, T.mem_arrowDirCompl.mpr ⟨hnz, α.2⟩, rfl⟩
        · cases hj)
      (fun α hα ↦ (congrArg Nat.cast
        (T.arrowF_splitLeft_inl hadj ⟨α, (T.mem_arrowDirCompl.mp hα).2⟩)).symm)

/-- Additive formula for $F$ under edge splitting:
$F(\mathcal{T}_1) + F(\mathcal{T}_2) = F(\mathcal{T}) + 2 d$. -/
theorem F_splitLeft_add_F_splitRight (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.splitLeft hadj).F + (T.splitRight hadj).F =
      T.F + 2 * (T.splitDegree hadj : ℤ) := by
  classical
  rw [T.splitRight_def hadj, T.F_splitLeft_eq hadj, T.F_splitLeft_eq hadj.symm,
    T.splitDegree_symm hadj]
  have hA₂ : T.arrowDirCompl x₂ s(x₂, x₁) = T.arrowDir x₁ s(x₁, x₂) := by
    rw [T.arrowDirCompl_eq_arrowDir hadj.symm, Sym2.eq_swap]
  have hpart : T.nonZeroArrows = T.arrowDirCompl x₁ s(x₁, x₂) ∪ T.arrowDir x₁ s(x₁, x₂) := by
    ext α; simp only [Finset.mem_union, T.mem_arrowDirCompl, T.mem_arrowDir]; tauto
  have hdisj : Disjoint (T.arrowDirCompl x₁ s(x₁, x₂)) (T.arrowDir x₁ s(x₁, x₂)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (T.mem_arrowDirCompl.mp h1).2 (T.mem_arrowDir.mp h2).2
  rw [hA₂, T.F_def, hpart, Finset.sum_union hdisj]
  ring

/-- Integer product formula for the edge determinant of `{v₁, z₁}` in `T.splitLeft hadj` when
`e = {v₁, v₂}` connects two vertices: $d \cdot \det^{(1)}(\{v_1, z_1\}) = -N_{v_1}$. -/
theorem splitDegree_mul_edgeDet_splitLeft (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    (T.splitDegree hadj : ℤ) *
        (T.splitLeft hadj).edgeDet
          ((T.splitLeft hadj).graph.mem_edgeSet.mpr (T.splitLeft_adj_anchor_z hadj)) =
      -T.mult (.inl v₁) := by
  rw [(T.splitLeft hadj).edgeDet_mk (T.splitLeft_adj_anchor_z hadj), adjDet_def,
    T.splitLeft_adjDec_anchor_z hadj, T.splitLeft_adjDec_z_anchor hadj,
    T.splitLeft_adjBigQ_anchor_z hadj, T.splitLeft_adjBigQ_z_anchor hadj,
    T.mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal hadj (T.isZeroCell_inl v₁)]
  calc (T.splitDegree hadj : ℤ) *
        (T.adjDec hadj * T.splitParamX1 hadj - T.adjBigQ hadj * T.splitParamA1 hadj)
    _ = T.adjDec hadj * (T.splitParamX1 hadj * (T.splitDegree hadj : ℤ)) -
          T.adjBigQ hadj * (T.splitParamA1 hadj * (T.splitDegree hadj : ℤ)) := by ring
    _ = T.adjDec hadj * (-T.pVal (.inl v₂) s(.inl v₁, .inl v₂)) -
          T.adjBigQ hadj * T.pVal (.inl v₁) s(.inl v₁, .inl v₂) := by
        rw [T.splitParamX1_mul_splitDegree hadj, T.splitParamA1_mul_splitDegree hadj]
    _ = -(T.adjBigQ hadj * T.pVal (.inl v₁) s(.inl v₁, .inl v₂) +
          T.adjDec hadj * T.pVal (.inl v₂) s(.inl v₁, .inl v₂)) := by ring

/-- Divisibility $(d : \mathbb{Z}) \mid N_{v_1}$ for an edge splitting along `{v₁, v₂}`. -/
theorem splitDegree_dvd_mult_left (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    (T.splitDegree hadj : ℤ) ∣ T.mult (.inl v₁) := by
  refine ⟨-(T.splitLeft hadj).edgeDet
    ((T.splitLeft hadj).graph.mem_edgeSet.mpr (T.splitLeft_adj_anchor_z hadj)), ?_⟩
  have h := T.splitDegree_mul_edgeDet_splitLeft hadj
  linarith

/-- Exact division formula for the edge determinant of `{v₁, z₁}` in `T.splitLeft hadj` when
$d \neq 0$: $\det^{(1)}(\{v_1, z_1\}) = -N_{v_1} / d$. -/
theorem edgeDet_splitLeft_eq_neg_mult_div (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hd : T.splitDegree hadj ≠ 0) :
    (T.splitLeft hadj).edgeDet
        ((T.splitLeft hadj).graph.mem_edgeSet.mpr (T.splitLeft_adj_anchor_z hadj)) =
      -T.mult (.inl v₁) / (T.splitDegree hadj : ℤ) := by
  have hmul := T.splitDegree_mul_edgeDet_splitLeft hadj
  rw [mul_comm] at hmul
  exact Int.eq_ediv_of_mul_eq_left (Nat.cast_ne_zero.mpr hd) hmul

private theorem edgeDet_congr_tree {W B : Type u} [Fintype W] [Fintype B]
    {T₁ T₂ : DecoratedTree W B} (hT : T₁ = T₂) {e : Sym2 (W ⊕ B)}
    (he₁ : e ∈ T₁.graph.edgeSet) (he₂ : e ∈ T₂.graph.edgeSet) :
    T₁.edgeDet he₁ = T₂.edgeDet he₂ := by
  subst hT; rfl

/-- Integer product formula for the edge determinant of `{v₂, z₂}` in `T.splitRight hadj` when
`e = {v₁, v₂}` connects two vertices: $d \cdot \det^{(2)}(\{v_2, z_2\}) = -N_{v_2}$. -/
theorem splitDegree_mul_edgeDet_splitRight (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    (T.splitDegree hadj : ℤ) *
        (T.splitRight hadj).edgeDet
          ((T.splitRight hadj).graph.mem_edgeSet.mpr (T.splitRight_adj_anchor_z hadj)) =
      -T.mult (.inl v₂) := by
  rw [← T.splitDegree_symm hadj,
    edgeDet_congr_tree (T.splitRight_def hadj) _
      ((T.splitLeft hadj.symm).graph.mem_edgeSet.mpr (T.splitLeft_adj_anchor_z hadj.symm))]
  exact T.splitDegree_mul_edgeDet_splitLeft hadj.symm

/-- Divisibility $(d : \mathbb{Z}) \mid N_{v_2}$ for an edge splitting along `{v₁, v₂}`. -/
theorem splitDegree_dvd_mult_right (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    (T.splitDegree hadj : ℤ) ∣ T.mult (.inl v₂) := by
  rw [← T.splitDegree_symm hadj]
  exact T.splitDegree_dvd_mult_left hadj.symm

/-- Exact division formula for the edge determinant of `{v₂, z₂}` in `T.splitRight hadj` when
$d \neq 0$: $\det^{(2)}(\{v_2, z_2\}) = -N_{v_2} / d$. -/
theorem edgeDet_splitRight_eq_neg_mult_div (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hd : T.splitDegree hadj ≠ 0) :
    (T.splitRight hadj).edgeDet
        ((T.splitRight hadj).graph.mem_edgeSet.mpr (T.splitRight_adj_anchor_z hadj)) =
      -T.mult (.inl v₂) / (T.splitDegree hadj : ℤ) := by
  rw [← T.splitDegree_symm hadj,
    edgeDet_congr_tree (T.splitRight_def hadj) _
      ((T.splitLeft hadj.symm).graph.mem_edgeSet.mpr (T.splitLeft_adj_anchor_z hadj.symm))]
  exact T.edgeDet_splitLeft_eq_neg_mult_div hadj.symm (by rwa [T.splitDegree_symm hadj])

end EdgeSplittingInvariance

/-! ### Splitting at a vertex $\mathrm{Spl}(\mathcal{T}, v, \mathscr{P})$ -/

section VertexSplitting

variable {V A : Type u} [Fintype V] [Fintype A]

/-- Degree $d \in \mathbb{N}$ of the vertex splitting $\mathrm{Spl}(\mathcal{T}, v, \mathscr{P})$,
defined as the edge splitting degree of `(T.edz v P, T.edz_adj v P)`. -/
noncomputable def splitVertexDegree (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) : ℕ :=
  (T.edz v P).splitDegree (T.edz_adj v P)

theorem splitVertexDegree_def (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    T.splitVertexDegree v P = (T.edz v P).splitDegree (T.edz_adj v P) := by rfl

/-- Left tree $\mathcal{T}_1$ of the vertex splitting $\mathrm{Spl}(\mathcal{T}, v, \mathscr{P})$,
defined as `(T.edz v P).splitLeft (T.edz_adj v P)`. -/
noncomputable def splitVertexLeft (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    DecoratedTree ((T.edz v P).CutVert (.inl (.inr false)) (.inl (.inr true)) ⊕ Unit)
      ((T.edz v P).CutArrow (.inl (.inr false)) (.inl (.inr true)) ⊕
        (Unit ⊕ Fin ((T.edz v P).splitDegree (T.edz_adj v P)))) :=
  (T.edz v P).splitLeft (T.edz_adj v P)

theorem splitVertexLeft_def (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    T.splitVertexLeft v P = (T.edz v P).splitLeft (T.edz_adj v P) := by rfl

/-- Right tree $\mathcal{T}_2$ of the vertex splitting $\mathrm{Spl}(\mathcal{T}, v, \mathscr{P})$,
defined as `(T.edz v P).splitRight (T.edz_adj v P)`. -/
noncomputable def splitVertexRight (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    DecoratedTree ((T.edz v P).CutVert (.inl (.inr true)) (.inl (.inr false)) ⊕ Unit)
      ((T.edz v P).CutArrow (.inl (.inr true)) (.inl (.inr false)) ⊕
        (Unit ⊕ Fin ((T.edz v P).splitDegree (T.edz_adj v P).symm))) :=
  (T.edz v P).splitRight (T.edz_adj v P)

theorem splitVertexRight_def (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    T.splitVertexRight v P = (T.edz v P).splitRight (T.edz_adj v P) := by rfl

/-- The anchor vertex `v₁` is adjacent to the new vertex `z₁` in `T.splitVertexLeft v P`. -/
theorem splitVertexLeft_adj_anchor_z (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    (T.splitVertexLeft v P).graph.Adj ((T.edz v P).splitAnchor (T.edz_adj v P))
      (.inl (.inr ())) := by
  rw [splitVertexLeft_def]
  exact (T.edz v P).splitLeft_adj_anchor_z (T.edz_adj v P)

/-- The anchor vertex `v₂` is adjacent to the new vertex `z₂` in `T.splitVertexRight v P`. -/
theorem splitVertexRight_adj_anchor_z (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    (T.splitVertexRight v P).graph.Adj ((T.edz v P).splitAnchor (T.edz_adj v P).symm)
      (.inl (.inr ())) := by
  rw [splitVertexRight_def]
  exact (T.edz v P).splitRight_adj_anchor_z (T.edz_adj v P)

/-- Additive invariance of global multiplicity $M$ under vertex splitting:
$M(\mathcal{T}_1) + M(\mathcal{T}_2) = M(\mathcal{T})$. -/
theorem M_splitVertexLeft_add_M_splitVertexRight (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    (T.splitVertexLeft v P).M + (T.splitVertexRight v P).M = T.M := by
  rw [splitVertexLeft_def, splitVertexRight_def,
    (T.edz v P).M_splitLeft_add_M_splitRight (T.edz_adj v P), T.M_edz v P]

/-- Additive formula for $F$ under vertex splitting:
$F(\mathcal{T}_1) + F(\mathcal{T}_2) = F(\mathcal{T}) + 2 d$. -/
theorem F_splitVertexLeft_add_F_splitVertexRight (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    (T.splitVertexLeft v P).F + (T.splitVertexRight v P).F =
      T.F + 2 * (T.splitVertexDegree v P : ℤ) := by
  rw [splitVertexLeft_def, splitVertexRight_def, splitVertexDegree_def,
    (T.edz v P).F_splitLeft_add_F_splitRight (T.edz_adj v P), T.F_edz v P]

/-- Divisibility $(d : \mathbb{Z}) \mid N_v$ for a vertex splitting at $(v, \mathscr{P})$. -/
theorem splitVertexDegree_dvd_mult (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    (T.splitVertexDegree v P : ℤ) ∣ T.mult (.inl v) := by
  rw [splitVertexDegree_def, ← T.mult_edz_v1 v P]
  exact (T.edz v P).splitDegree_dvd_mult_left (T.edz_adj v P)

/-- Integer product formula for the edge determinant of `{v₁, z₁}` in `T.splitVertexLeft v P`:
$d \cdot \det^{(1)}(\{v_1, z_1\}) = -N_v$. -/
theorem splitVertexDegree_mul_edgeDet_splitVertexLeft (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    (T.splitVertexDegree v P : ℤ) *
        (T.splitVertexLeft v P).edgeDet
          ((T.splitVertexLeft v P).graph.mem_edgeSet.mpr (T.splitVertexLeft_adj_anchor_z v P)) =
      -T.mult (.inl v) := by
  rw [splitVertexDegree_def, ← T.mult_edz_v1 v P,
    edgeDet_congr_tree (T.splitVertexLeft_def v P) _
      (((T.edz v P).splitLeft (T.edz_adj v P)).graph.mem_edgeSet.mpr
        ((T.edz v P).splitLeft_adj_anchor_z (T.edz_adj v P)))]
  exact (T.edz v P).splitDegree_mul_edgeDet_splitLeft (T.edz_adj v P)

/-- Exact division formula for the edge determinant of `{v₁, z₁}` in `T.splitVertexLeft v P` when
$d \neq 0$: $\det^{(1)}(\{v_1, z_1\}) = -N_v / d$. -/
theorem edgeDet_splitVertexLeft_eq_neg_mult_div (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (hd : T.splitVertexDegree v P ≠ 0) :
    (T.splitVertexLeft v P).edgeDet
        ((T.splitVertexLeft v P).graph.mem_edgeSet.mpr (T.splitVertexLeft_adj_anchor_z v P)) =
      -T.mult (.inl v) / (T.splitVertexDegree v P : ℤ) := by
  rw [splitVertexDegree_def, ← T.mult_edz_v1 v P,
    edgeDet_congr_tree (T.splitVertexLeft_def v P) _
      (((T.edz v P).splitLeft (T.edz_adj v P)).graph.mem_edgeSet.mpr
        ((T.edz v P).splitLeft_adj_anchor_z (T.edz_adj v P)))]
  exact (T.edz v P).edgeDet_splitLeft_eq_neg_mult_div (T.edz_adj v P) hd

/-- Integer product formula for the edge determinant of `{v₂, z₂}` in `T.splitVertexRight v P`:
$d \cdot \det^{(2)}(\{v_2, z_2\}) = -N_v$. -/
theorem splitVertexDegree_mul_edgeDet_splitVertexRight (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) :
    (T.splitVertexDegree v P : ℤ) *
        (T.splitVertexRight v P).edgeDet
          ((T.splitVertexRight v P).graph.mem_edgeSet.mpr (T.splitVertexRight_adj_anchor_z v P)) =
      -T.mult (.inl v) := by
  rw [splitVertexDegree_def, ← T.mult_edz_v2 v P,
    edgeDet_congr_tree (T.splitVertexRight_def v P) _
      (((T.edz v P).splitRight (T.edz_adj v P)).graph.mem_edgeSet.mpr
        ((T.edz v P).splitRight_adj_anchor_z (T.edz_adj v P)))]
  exact (T.edz v P).splitDegree_mul_edgeDet_splitRight (T.edz_adj v P)

/-- Exact division formula for the edge determinant of `{v₂, z₂}` in `T.splitVertexRight v P` when
$d \neq 0$: $\det^{(2)}(\{v_2, z_2\}) = -N_v / d$. -/
theorem edgeDet_splitVertexRight_eq_neg_mult_div (T : DecoratedTree V A) (v : V)
    (P : TwoPrepartition (T.incidentEdges (.inl v))) (hd : T.splitVertexDegree v P ≠ 0) :
    (T.splitVertexRight v P).edgeDet
        ((T.splitVertexRight v P).graph.mem_edgeSet.mpr (T.splitVertexRight_adj_anchor_z v P)) =
      -T.mult (.inl v) / (T.splitVertexDegree v P : ℤ) := by
  rw [splitVertexDegree_def, ← T.mult_edz_v2 v P,
    edgeDet_congr_tree (T.splitVertexRight_def v P) _
      (((T.edz v P).splitRight (T.edz_adj v P)).graph.mem_edgeSet.mpr
        ((T.edz v P).splitRight_adj_anchor_z (T.edz_adj v P)))]
  exact (T.edz v P).edgeDet_splitRight_eq_neg_mult_div (T.edz_adj v P) hd

end VertexSplitting

/-! ### Splitting at a dead end -/

section DeadEndSplitting

variable {V A : Type u} [Fintype V] [Fintype A]

private theorem notMem_edges_uniquePath_from_inr_iff (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) (x : V ⊕ A) :
    s(.inr α, .inl v) ∉ (T.uniquePath (.inr α) x).edges ↔ x = .inr α := by
  refine ⟨fun hnot ↦ ?_, fun hx ↦ by subst hx; simp⟩
  by_contra hne
  have hnil : ¬(T.uniquePath (.inr α) x).Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm hne)
  have hsnd : (T.uniquePath (.inr α) x).snd = .inl v := by
    have h1 := T.adj_inr_iff.mp ((T.uniquePath (.inr α) x).adj_snd hnil)
    have h2 := T.adj_inr_iff.mp hadj.symm
    exact h1.trans h2.symm
  have hmem : s(.inr α, (T.uniquePath (.inr α) x).snd) ∈ (T.uniquePath (.inr α) x).edges :=
    (T.uniquePath (.inr α) x).edge_firstDart hnil ▸
      List.mem_map_of_mem ((T.uniquePath (.inr α) x).firstDart_mem_darts hnil)
  exact hnot (hsnd ▸ hmem)

private theorem arrowEdge_eq_of_adj_inl_inr (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) :
    T.arrowEdge α = s(.inl v, .inr α) := by
  rw [T.arrowEdge_def, ← T.adj_inr_iff.mp hadj.symm, Sym2.eq_swap]

/-- For a dead-end edge $e = \{v, \alpha\}$ with $\alpha \in \mathcal{A}_0$, $p(v, e) = 0$. -/
theorem pVal_deadEnd_left (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.zeroArrows) (_hadj : T.graph.Adj (.inl v) (.inr α)) :
    T.pVal (.inl v) s(.inl v, .inr α) = 0 := by
  have hempty : T.arrowDir (.inl v) s(.inl v, .inr α) = ∅ := by
    ext β
    simp only [T.mem_arrowDir, Finset.notMem_empty, iff_false, not_and]
    intro hβ_nz hmem
    have hsupp := (T.uniquePath (.inl v) (.inr β)).snd_mem_support_of_mem_edges hmem
    rcases T.eq_endpoints_of_inr_mem_support (T.uniquePath_isPath _ _) hsupp with h1 | h2
    · exact Sum.inl_ne_inr h1.symm
    · exact T.mem_nonZeroArrows.mp hβ_nz (Sum.inr.inj h2 ▸ T.mem_zeroArrows.mp hα)
  rw [T.pVal_def]
  exact Finset.sum_eq_zero fun β _ ↦ False.elim (by simpa [hempty] using β.2)

/-- For a dead-end edge $e = \{v, \alpha\}$ with $\alpha \in \mathcal{A}_0$,
$q(e, v) \cdot p(\alpha, e) = N_v$. -/
theorem adjDec_mul_pVal_deadEnd_right (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.zeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α)) :
    T.adjDec hadj * T.pVal (.inr α) s(.inl v, .inr α) = T.mult (.inl v) := by
  have h := T.mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal hadj (T.isZeroCell_inl v)
  rw [T.pVal_deadEnd_left hα hadj, mul_zero, zero_add] at h
  exact h.symm

/-- For a dead-end edge $e = \{v, \alpha\}$ with $a = q(e, v) \neq 0$,
$p(\alpha, e) = N_v / a$. -/
theorem pVal_deadEnd_right (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.zeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α))
    (ha : T.adjDec hadj ≠ 0) :
    T.pVal (.inr α) s(.inl v, .inr α) = T.mult (.inl v) / T.adjDec hadj :=
  Int.eq_ediv_of_mul_eq_right ha (T.adjDec_mul_pVal_deadEnd_right hα hadj)

/-- For a dead-end edge $e = \{v, \alpha\}$ with $a = q(e, v) \neq 0$, the splitting degree is
$d = |N_v / a|$. -/
theorem splitDegree_deadEnd (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.zeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α))
    (ha : T.adjDec hadj ≠ 0) :
    T.splitDegree hadj = (T.mult (.inl v) / T.adjDec hadj).natAbs := by
  rw [T.splitDegree_def hadj, T.pVal_deadEnd_left hα hadj,
    T.pVal_deadEnd_right hα hadj ha, Int.gcd_zero_left]

private theorem splitDegree_deadEnd_ne_zero (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.zeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α))
    (ha : T.adjDec hadj ≠ 0) (hN : T.mult (.inl v) ≠ 0) :
    T.splitDegree hadj ≠ 0 := by
  rw [T.splitDegree_deadEnd hα hadj ha, Int.natAbs_ne_zero]
  intro hq
  have hmul := T.adjDec_mul_pVal_deadEnd_right hα hadj
  rw [T.pVal_deadEnd_right hα hadj ha, hq, mul_zero] at hmul
  exact hN hmul.symm

/-- For a dead-end edge $e = \{v, \alpha\}$ with $a \neq 0$ and $N_v \neq 0$, $a_1 = 0$. -/
theorem splitParamA1_deadEnd (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.zeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α))
    (ha : T.adjDec hadj ≠ 0) (hN : T.mult (.inl v) ≠ 0) :
    T.splitParamA1 hadj = 0 := by
  have hd : T.splitDegree hadj ≠ 0 := T.splitDegree_deadEnd_ne_zero hα hadj ha hN
  rw [T.splitParamA1_def hadj, ite_eq_right_iff.mpr fun h0 ↦ (hd h0).elim,
    T.pVal_deadEnd_left hα hadj, Int.zero_ediv]

/-- For a dead-end edge $e = \{v, \alpha\}$ with $a \neq 0$ and $N_v \neq 0$,
$a_2 = \mathrm{sgn}(N_v / a)$. -/
theorem splitParamA2_deadEnd (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.zeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α))
    (ha : T.adjDec hadj ≠ 0) (hN : T.mult (.inl v) ≠ 0) :
    T.splitParamA2 hadj = (T.mult (.inl v) / T.adjDec hadj).sign := by
  have hd : T.splitDegree hadj ≠ 0 := T.splitDegree_deadEnd_ne_zero hα hadj ha hN
  rw [T.splitParamA2_def hadj, ite_eq_right_iff.mpr fun h0 ↦ (hd h0).elim,
    T.pVal_deadEnd_right hα hadj ha, T.splitDegree_deadEnd hα hadj ha]
  set q := T.mult (.inl v) / T.adjDec hadj
  have hq_nat : (q.natAbs : ℤ) ≠ 0 := by
    rw [← T.splitDegree_deadEnd hα hadj ha]; exact Nat.cast_ne_zero.mpr hd
  exact (Int.eq_ediv_of_mul_eq_left hq_nat (Int.sign_mul_natAbs q)).symm

/-- For a dead-end edge $e = \{v, \alpha\}$ with $a \neq 0$ and $N_v \neq 0$,
$x_1 = -\mathrm{sgn}(N_v / a)$. -/
theorem splitParamX1_deadEnd (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.zeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α))
    (ha : T.adjDec hadj ≠ 0) (hN : T.mult (.inl v) ≠ 0) :
    T.splitParamX1 hadj = -(T.mult (.inl v) / T.adjDec hadj).sign := by
  have hd : T.splitDegree hadj ≠ 0 := T.splitDegree_deadEnd_ne_zero hα hadj ha hN
  rw [T.splitParamX1_def hadj, ite_eq_right_iff.mpr fun h0 ↦ (hd h0).elim,
    T.splitParamA2_deadEnd hα hadj ha hN]

/-- For a dead-end edge $e = \{v, \alpha\}$ with $a \neq 0$ and $N_v \neq 0$, $x_2 = 0$. -/
theorem splitParamX2_deadEnd (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.zeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α))
    (ha : T.adjDec hadj ≠ 0) (hN : T.mult (.inl v) ≠ 0) :
    T.splitParamX2 hadj = 0 := by
  have hd : T.splitDegree hadj ≠ 0 := T.splitDegree_deadEnd_ne_zero hα hadj ha hN
  rw [T.splitParamX2_def hadj, ite_eq_right_iff.mpr fun h0 ↦ (hd h0).elim,
    T.splitParamA1_deadEnd hα hadj ha hN, neg_zero]

/-- For a dead-end edge $e = \{v, \alpha\}$ with $a = q(e, v) \neq 0$,
$M(\mathcal{T}_2) = N_v / a$. -/
theorem M_splitRight_deadEnd (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.zeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α))
    (ha : T.adjDec hadj ≠ 0) :
    (T.splitRight hadj).M = T.mult (.inl v) / T.adjDec hadj := by
  classical
  rw [T.splitRight_def hadj, T.M_splitLeft_eq hadj.symm]
  have hsing : (Set.toFinite { x : V ⊕ A | T.IsZeroCell x ∧
      s(.inr α, .inl v) ∉ (T.uniquePath (.inr α) x).edges }).toFinset = {.inr α} := by
    ext x
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton,
      T.notMem_edges_uniquePath_from_inr_iff hadj]
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hx ▸ T.isZeroCell_inr.mpr hα, hx⟩⟩
  rw [hsing, Finset.sum_singleton, T.valency_inr α]
  have hmult : T.mult (.inr α) = T.mult (.inl v) / T.adjDec hadj :=
    Int.eq_ediv_of_mul_eq_right ha (T.mult_inl_eq_adjDec_mul_mult_inr hadj hα).symm
  rw [hmult]; norm_num

/-- For a dead-end edge $e = \{v, \alpha\}$ with $a = q(e, v) \neq 0$,
$F(\mathcal{T}_2) = |N_v / a|$. -/
theorem F_splitRight_deadEnd (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.zeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α))
    (ha : T.adjDec hadj ≠ 0) :
    (T.splitRight hadj).F = |T.mult (.inl v) / T.adjDec hadj| := by
  rw [T.splitRight_def hadj, T.F_splitLeft_eq hadj.symm, T.splitDegree_symm hadj]
  have hempty : T.arrowDirCompl (.inr α) s(.inr α, .inl v) = ∅ := by
    ext β
    simp only [T.mem_arrowDirCompl, Finset.notMem_empty, iff_false, not_and]
    intro hβ_nz hnot
    have heq := (T.notMem_edges_uniquePath_from_inr_iff hadj (.inr β)).mp hnot
    exact T.mem_nonZeroArrows.mp hβ_nz (Sum.inr.inj heq ▸ T.mem_zeroArrows.mp hα)
  rw [hempty, Finset.sum_empty, add_zero, T.splitDegree_deadEnd hα hadj ha, Int.natCast_natAbs]

/-- For a dead-end edge $e = \{v, \alpha\}$ with $a = q(e, v) \neq 0$,
$M(\mathcal{T}_1) = M(\mathcal{T}) - N_v / a$. -/
theorem M_splitLeft_deadEnd (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.zeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α))
    (ha : T.adjDec hadj ≠ 0) :
    (T.splitLeft hadj).M = T.M - T.mult (.inl v) / T.adjDec hadj := by
  have h := T.M_splitLeft_add_M_splitRight hadj
  rw [T.M_splitRight_deadEnd hα hadj ha] at h
  linarith

/-- For a dead-end edge $e = \{v, \alpha\}$ with $a = q(e, v) \neq 0$,
$F(\mathcal{T}_1) = F(\mathcal{T}) + |N_v / a|$. -/
theorem F_splitLeft_deadEnd (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.zeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α))
    (ha : T.adjDec hadj ≠ 0) :
    (T.splitLeft hadj).F = T.F + |T.mult (.inl v) / T.adjDec hadj| := by
  have h := T.F_splitLeft_add_F_splitRight hadj
  have hd : (T.splitDegree hadj : ℤ) = |T.mult (.inl v) / T.adjDec hadj| := by
    rw [T.splitDegree_deadEnd hα hadj ha, Int.natCast_natAbs]
  rw [T.F_splitRight_deadEnd hα hadj ha] at h
  linarith

end DeadEndSplitting

/-! ### Arrow-edge splitting API for nonzero arrows and pseudo-rooted trees -/

section ArrowEdgeSplitting

variable {V A : Type u} [Fintype V] [Fintype A]

/-- For a nonzero arrow edge $e = \{v, \alpha\}$, $p(v, e) = f(\alpha)$. -/
theorem pVal_nonZeroArrow_left (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.nonZeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α)) :
    T.pVal (.inl v) s(.inl v, .inr α) = T.f α := by
  have hsing : T.arrowDir (.inl v) s(.inl v, .inr α) = {α} := by
    ext β
    rw [T.mem_arrowDir, Finset.mem_singleton]
    refine ⟨fun ⟨_, hmem⟩ ↦ ?_, fun hβ ↦ ?_⟩
    · have hsupp := (T.uniquePath (.inl v) (.inr β)).snd_mem_support_of_mem_edges hmem
      rcases T.eq_endpoints_of_inr_mem_support (T.uniquePath_isPath _ _) hsupp with h1 | h2
      · exact (Sum.inl_ne_inr h1.symm).elim
      · exact (Sum.inr.inj h2).symm
    · subst hβ
      refine ⟨hα, ?_⟩
      rw [T.uniquePath_adj hadj, SimpleGraph.Walk.edges_cons]
      exact List.mem_cons_self
  rw [T.pVal_def]
  have hmem_α : α ∈ T.arrowDir (.inl v) s(.inl v, .inr α) := by
    rw [hsing]; exact Finset.mem_singleton_self α
  rw [Finset.sum_eq_single (a := ⟨α, hmem_α⟩)]
  · rw [T.xHatVal_eq_f_mul_pathQStar, T.pathQStar_def, T.uniquePath_adj hadj]
    have hIoo : Finset.Ioo 0 1 = ∅ := by decide
    simp [hIoo]
  · intro β _ hne
    exfalso; apply hne; apply Subtype.ext
    have hβ : β.1 ∈ ({α} : Finset A) := by rw [← hsing]; exact β.2
    exact Finset.mem_singleton.mp hβ
  · intro hnot
    exact (hnot (Finset.mem_attach _ _)).elim

/-- Splitting along a nonzero arrow edge $e = \{v, \alpha\}$ has degree $d = F(\alpha)$. -/
theorem splitDegree_nonZeroArrow (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.nonZeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α)) :
    T.splitDegree hadj = T.arrowF α := by
  rw [T.splitDegree_def hadj, T.pVal_nonZeroArrow_left hα hadj,
    ← T.arrowEdge_eq_of_adj_inl_inr hadj, T.arrowF_def α]

/-- Splitting along a nonzero arrow edge has strictly positive degree $d = F(\alpha) > 0$. -/
theorem splitDegree_nonZeroArrow_pos (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.nonZeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α)) :
    0 < T.splitDegree hadj := by
  rw [T.splitDegree_nonZeroArrow hα hadj]
  exact T.arrowF_pos hα

/-- Left dead-end parameter $a_1 = f(\alpha) / F(\alpha)$ for splitting along a nonzero arrow
edge. -/
theorem splitParamA1_nonZeroArrow (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.nonZeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α)) :
    T.splitParamA1 hadj = T.f α / (T.arrowF α : ℤ) := by
  have hd : T.splitDegree hadj ≠ 0 := (T.splitDegree_nonZeroArrow_pos hα hadj).ne'
  rw [T.splitParamA1_def hadj, ite_eq_right_iff.mpr fun h0 ↦ (hd h0).elim,
    T.pVal_nonZeroArrow_left hα hadj, T.splitDegree_nonZeroArrow hα hadj]

/-- Left dead-end parameter $a_1$ is nonzero when splitting along a nonzero arrow edge. -/
theorem splitParamA1_nonZeroArrow_ne_zero (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.nonZeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α)) :
    T.splitParamA1 hadj ≠ 0 := by
  intro h0
  have hmul := T.splitParamA1_mul_splitDegree hadj
  rw [h0, zero_mul, T.pVal_nonZeroArrow_left hα hadj] at hmul
  exact T.mem_nonZeroArrows.mp hα hmul.symm

/-- Right dead-end parameter $a_2 = p(\alpha, e) / F(\alpha)$ for splitting along a nonzero arrow
edge. -/
theorem splitParamA2_nonZeroArrow (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.nonZeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α)) :
    T.splitParamA2 hadj = T.pVal (.inr α) s(.inl v, .inr α) / (T.arrowF α : ℤ) := by
  have hd : T.splitDegree hadj ≠ 0 := (T.splitDegree_nonZeroArrow_pos hα hadj).ne'
  rw [T.splitParamA2_def hadj, ite_eq_right_iff.mpr fun h0 ↦ (hd h0).elim,
    T.splitDegree_nonZeroArrow hα hadj]

/-- For a nonzero arrow edge $e = \{v, \alpha\}$, $M(\mathcal{T}_2) = 0$. -/
theorem M_splitRight_nonZeroArrow (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.nonZeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α)) :
    (T.splitRight hadj).M = 0 := by
  classical
  rw [T.splitRight_def hadj, T.M_splitLeft_eq hadj.symm]
  have hempty : (Set.toFinite { x : V ⊕ A | T.IsZeroCell x ∧
      s(.inr α, .inl v) ∉ (T.uniquePath (.inr α) x).edges }).toFinset = ∅ := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false, not_and]
    intro hx_zero hnot
    have hx := (T.notMem_edges_uniquePath_from_inr_iff hadj x).mp hnot
    subst hx
    exact T.mem_nonZeroArrows.mp hα (T.mem_zeroArrows.mp (T.isZeroCell_inr.mp hx_zero))
  rw [hempty, Finset.sum_empty, neg_zero]

/-- For a nonzero arrow edge $e = \{v, \alpha\}$, $F(\mathcal{T}_2) = 2 F(\alpha)$. -/
theorem F_splitRight_nonZeroArrow (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.nonZeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α)) :
    (T.splitRight hadj).F = 2 * (T.arrowF α : ℤ) := by
  rw [T.splitRight_def hadj, T.F_splitLeft_eq hadj.symm, T.splitDegree_symm hadj,
    T.splitDegree_nonZeroArrow hα hadj]
  have hsing : T.arrowDirCompl (.inr α) s(.inr α, .inl v) = {α} := by
    ext β
    rw [T.mem_arrowDirCompl, Finset.mem_singleton,
      T.notMem_edges_uniquePath_from_inr_iff hadj]
    exact ⟨fun ⟨_, h⟩ ↦ Sum.inr.inj h, fun h ↦ ⟨h ▸ hα, congrArg Sum.inr h⟩⟩
  rw [hsing, Finset.sum_singleton]
  ring

/-- For a nonzero arrow edge $e = \{v, \alpha\}$, $M(\mathcal{T}_1) = M(\mathcal{T})$. -/
theorem M_splitLeft_nonZeroArrow (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.nonZeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α)) :
    (T.splitLeft hadj).M = T.M := by
  have h := T.M_splitLeft_add_M_splitRight hadj
  rw [T.M_splitRight_nonZeroArrow hα hadj, add_zero] at h
  exact h

/-- For a nonzero arrow edge $e = \{v, \alpha\}$, $F(\mathcal{T}_1) = F(\mathcal{T})$. -/
theorem F_splitLeft_nonZeroArrow (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.nonZeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α)) :
    (T.splitLeft hadj).F = T.F := by
  have h := T.F_splitLeft_add_F_splitRight hadj
  have hd : (T.splitDegree hadj : ℤ) = (T.arrowF α : ℤ) :=
    congrArg Nat.cast (T.splitDegree_nonZeroArrow hα hadj)
  rw [T.F_splitRight_nonZeroArrow hα hadj] at h
  linarith

/-- For any arrow edge `{v, α}`, every vertex `w : V` lies on the `v`-side of `{v, α}`:
`s(.inl v, .inr α) ∉ (T.uniquePath (.inl v) (.inl w)).edges`. -/
theorem notMem_edges_uniquePath_inl_of_adj_inr (T : DecoratedTree V A) {v : V} {α : A}
    (_hadj : T.graph.Adj (.inl v) (.inr α)) (w : V) :
    s(.inl v, .inr α) ∉ (T.uniquePath (.inl v) (.inl w)).edges := by
  intro hmem
  have hsupp := (T.uniquePath (.inl v) (.inl w)).snd_mem_support_of_mem_edges hmem
  rcases T.eq_endpoints_of_inr_mem_support (T.uniquePath_isPath _ _) hsupp with h1 | h2
  · exact Sum.inl_ne_inr h1.symm
  · exact Sum.inl_ne_inr h2.symm

/-- For any arrow edge `{v, α}`, an arrow `β : A` lies on the `v`-side of `{v, α}` if and only if
`β ≠ α`. -/
theorem notMem_edges_uniquePath_inr_of_adj_inr_iff (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) (β : A) :
    s(.inl v, .inr α) ∉ (T.uniquePath (.inl v) (.inr β)).edges ↔ β ≠ α := by
  refine ⟨fun hnot hβ ↦ ?_, fun hne hmem ↦ ?_⟩
  · subst hβ
    apply hnot
    rw [T.uniquePath_adj hadj, SimpleGraph.Walk.edges_cons]
    exact List.mem_cons_self
  · have hsupp := (T.uniquePath (.inl v) (.inr β)).snd_mem_support_of_mem_edges hmem
    rcases T.eq_endpoints_of_inr_mem_support (T.uniquePath_isPath _ _) hsupp with h1 | h2
    · exact Sum.inl_ne_inr h1.symm
    · exact hne (Sum.inr.inj h2).symm

private noncomputable def cutBranchToSplitHom (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.cutBranch hadj 0).graph →g (T.splitLeft hadj).graph where
  toFun
    | .inl w => .inl (.inl w)
    | .inr (.inl β) => .inr (.inl β)
    | .inr (.inr ()) => .inl (.inr ())
  map_rel' {a b} h := by
    rcases a with w₁ | (β₁ | u₁) <;> rcases b with w₂ | (β₂ | u₂)
    · exact (T.splitLeft_adj_liftCell_iff hadj w₁.2 w₂.2).mpr
        ((T.cutBranch_adj_iff hadj 0 (.inl w₁) (.inl w₂)).mp h)
    · exact (T.splitLeft_adj_liftCell_iff hadj w₁.2 β₂.2).mpr
        ((T.cutBranch_adj_iff hadj 0 (.inl w₁) (.inr (.inl β₂))).mp h)
    · cases u₂
      have hanc := (T.cutBranch_adj_new_right_iff hadj 0 (.inl w₁)).mp h
      have hsp : (.inl (.inl w₁) : T.SplitCell hadj) = T.splitAnchor hadj := by
        rw [T.cutAnchor_def] at hanc; rw [T.splitAnchor_def]
        rcases x₁ with v₁ | α₁
        · exact congrArg (Sum.inl ∘ Sum.inl) (Sum.inl.inj hanc)
        · simp at hanc
      dsimp only
      rw [hsp]
      exact T.splitLeft_adj_anchor_z hadj
    · exact (T.splitLeft_adj_liftCell_iff hadj β₁.2 w₂.2).mpr
        ((T.cutBranch_adj_iff hadj 0 (.inr (.inl β₁)) (.inl w₂)).mp h)
    · exact (T.splitLeft_adj_liftCell_iff hadj β₁.2 β₂.2).mpr
        ((T.cutBranch_adj_iff hadj 0 (.inr (.inl β₁)) (.inr (.inl β₂))).mp h)
    · cases u₂
      have hanc := (T.cutBranch_adj_new_right_iff hadj 0 (.inr (.inl β₁))).mp h
      have hsp : (.inr (.inl β₁) : T.SplitCell hadj) = T.splitAnchor hadj := by
        rw [T.cutAnchor_def] at hanc; rw [T.splitAnchor_def]
        rcases x₁ with v₁ | α₁
        · simp at hanc
        · exact congrArg (Sum.inr ∘ Sum.inl) (Sum.inl.inj (Sum.inr.inj hanc))
      dsimp only
      rw [hsp]
      exact T.splitLeft_adj_anchor_z hadj
    · cases u₁
      have hanc := (T.cutBranch_adj_new_left_iff hadj 0 (.inl w₂)).mp h
      have hsp : (.inl (.inl w₂) : T.SplitCell hadj) = T.splitAnchor hadj := by
        rw [T.cutAnchor_def] at hanc; rw [T.splitAnchor_def]
        rcases x₁ with v₁ | α₁
        · exact congrArg (Sum.inl ∘ Sum.inl) (Sum.inl.inj hanc)
        · simp at hanc
      dsimp only
      rw [hsp]
      exact T.splitLeft_adj_z_anchor hadj
    · cases u₁
      have hanc := (T.cutBranch_adj_new_left_iff hadj 0 (.inr (.inl β₂))).mp h
      have hsp : (.inr (.inl β₂) : T.SplitCell hadj) = T.splitAnchor hadj := by
        rw [T.cutAnchor_def] at hanc; rw [T.splitAnchor_def]
        rcases x₁ with v₁ | α₁
        · simp at hanc
        · exact congrArg (Sum.inr ∘ Sum.inl) (Sum.inl.inj (Sum.inr.inj hanc))
      dsimp only
      rw [hsp]
      exact T.splitLeft_adj_z_anchor hadj
    · cases u₁; cases u₂; exact (h.ne rfl).elim

private theorem cutBranchToSplitHom_injective (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : Function.Injective (T.cutBranchToSplitHom hadj) := by
  intro a b h
  rcases a with w₁ | (β₁ | ⟨⟩) <;> rcases b with w₂ | (β₂ | ⟨⟩) <;>
    dsimp only [cutBranchToSplitHom, DFunLike.coe] at h
  · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))
  · cases h
  · cases Sum.inl.inj h
  · cases h
  · exact congrArg (Sum.inr ∘ Sum.inl) (Sum.inl.inj (Sum.inr.inj h))
  · cases h
  · cases Sum.inl.inj h
  · cases h
  · rfl

private theorem splitLeft_uniquePath_cutBranch (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (a b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) :
    (T.splitLeft hadj).uniquePath (T.cutBranchToSplitHom hadj a) (T.cutBranchToSplitHom hadj b) =
      ((T.cutBranch hadj 0).uniquePath a b).map (T.cutBranchToSplitHom hadj) :=
  (T.splitLeft hadj).uniquePath_eq_of_isPath
    (((T.cutBranch hadj 0).uniquePath_isPath a b).map (T.cutBranchToSplitHom_injective hadj))

private theorem splitLeft_adj_inl_eq_cutBranch (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α))
    (w : T.CutVert (.inl v) (.inr α)) (c : T.SplitCell hadj)
    (hc : (T.splitLeft hadj).graph.Adj (.inl (.inl w)) c) :
    ∃ (b : T.CutVert (.inl v) (.inr α) ⊕ (T.CutArrow (.inl v) (.inr α) ⊕ Unit))
      (hb : T.graph.Adj (.inl w.1) (T.cutCellToOrig hadj b)),
      T.cutBranchToSplitHom hadj b = c ∧ (T.splitLeft hadj).adjDec hc = T.adjDec hb := by
  rcases c with (u | ⟨⟩) | (β | γ)
  · have hu : T.graph.Adj (.inl w.1) (.inl u.1) :=
      (T.splitLeft_adj_liftCell_iff hadj w.2 u.2).mp hc
    exact ⟨.inl u, hu, rfl, T.splitLeft_adjDec_liftCell hadj w.2 u.2 hc⟩
  · have hanc : (.inl (.inl w) : T.SplitCell hadj) = T.splitAnchor hadj := by
      rcases (T.splitLeft_adj_z_right_iff hadj (.inl (.inl w))).mp hc with h1 | ⟨γ, h2⟩
      · exact h1
      · cases h2
    have hwv : w.1 = v := by
      rw [T.splitAnchor_def, T.splitLiftCell_inl] at hanc
      exact congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj hanc))
    have hb : T.graph.Adj (.inl w.1) (.inr α) := by rw [hwv]; exact hadj
    refine ⟨.inr (.inr ()), hb, rfl, ?_⟩
    have hdec1 : (T.splitLeft hadj).adjDec hc =
        (T.splitLeft hadj).adjDec (T.splitLeft_adj_anchor_z hadj) :=
      (T.splitLeft hadj).adjDec_congr hanc rfl hc (T.splitLeft_adj_anchor_z hadj)
    rw [hdec1, T.splitLeft_adjDec_anchor_z hadj]
    exact T.adjDec_congr (congrArg Sum.inl hwv.symm) rfl hadj hb
  · have hβ : T.graph.Adj (.inl w.1) (.inr β.1) :=
      (T.splitLeft_adj_liftCell_iff hadj w.2 β.2).mp hc
    exact ⟨.inr (.inl β), hβ, rfl, T.splitLeft_adjDec_liftCell hadj w.2 β.2 hc⟩
  · exfalso
    have hEq := (T.splitLeft_adj_new_right_iff hadj (.inl (.inl w)) γ).mp hc
    cases hEq

/-- Splitting along an arrow edge `{v, α}` preserves any pseudo-root `v₀` of `T`. -/
theorem isPseudoRoot_splitLeft_arrow (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) {v₀ : V} (hv₀ : T.IsPseudoRoot v₀) :
    (T.splitLeft hadj).IsPseudoRoot
      (.inl ⟨v₀, T.notMem_edges_uniquePath_inl_of_adj_inr hadj v₀⟩) := by
  let T₁ := T.splitLeft hadj
  let w₀ : T.CutVert (.inl v) (.inr α) := ⟨v₀, T.notMem_edges_uniquePath_inl_of_adj_inr hadj v₀⟩
  rw [T₁.isPseudoRoot_iff]
  refine ⟨?_, ?_⟩
  · intro e he hw₀_mem
    have hadj_e : T₁.graph.Adj (.inl (.inl w₀)) (Sym2.Mem.other hw₀_mem) :=
      T₁.graph.mem_edgeSet.mp ((Sym2.other_spec hw₀_mem).symm ▸ he)
    have he_eq : e = s(.inl (.inl w₀), Sym2.Mem.other hw₀_mem) := (Sym2.other_spec hw₀_mem).symm
    have hinc : T₁.incDec he hw₀_mem = T₁.adjDec hadj_e := by
      have hgen : ∀ (e' : Sym2 (T.SplitCell hadj)) (he' : e' ∈ T₁.graph.edgeSet)
          (hm' : .inl (.inl w₀) ∈ e'), e' = s(.inl (.inl w₀), Sym2.Mem.other hw₀_mem) →
          T₁.incDec he' hm' = T₁.adjDec hadj_e := by
        rintro _ he' hm' rfl; exact T₁.incDec_mk hadj_e
      exact hgen e he hw₀_mem he_eq
    obtain ⟨b, hb, _, hdec⟩ := T.splitLeft_adj_inl_eq_cutBranch hadj w₀ _ hadj_e
    rw [hinc, hdec, ← T.incDec_mk hb]
    exact hv₀.1 _ (T.graph.mem_edgeSet.mpr hb) (Sym2.mem_mk_left _ _)
  · intro u hu_ne e₁ e₂ he₁ he₂ hu₁ hu₂ hnot₁ hnot₂ hdec₁ hdec₂
    have hadj₁ : T₁.graph.Adj (.inl u) (Sym2.Mem.other hu₁) :=
      T₁.graph.mem_edgeSet.mp ((Sym2.other_spec hu₁).symm ▸ he₁)
    have hadj₂ : T₁.graph.Adj (.inl u) (Sym2.Mem.other hu₂) :=
      T₁.graph.mem_edgeSet.mp ((Sym2.other_spec hu₂).symm ▸ he₂)
    have hinc_eq : ∀ (e' : Sym2 (T.SplitCell hadj)) (he' : e' ∈ T₁.graph.edgeSet)
        (hm' : .inl u ∈ e') (h' : T₁.graph.Adj (.inl u) (Sym2.Mem.other hm')),
        T₁.incDec he' hm' = T₁.adjDec h' := fun e' he' hm' h' ↦ by
      have hgen : ∀ (e'' : Sym2 (T.SplitCell hadj)) (he'' : e'' ∈ T₁.graph.edgeSet)
          (hm'' : .inl u ∈ e''), e'' = s(.inl u, Sym2.Mem.other hm') →
          T₁.incDec he'' hm'' = T₁.adjDec h' := by
        rintro _ _ _ rfl; exact T₁.incDec_mk h'
      exact hgen e' he' hm' (Sym2.other_spec hm').symm
    rw [hinc_eq e₁ he₁ hu₁ hadj₁] at hdec₁
    rw [hinc_eq e₂ he₂ hu₂ hadj₂] at hdec₂
    rcases u with w | ⟨⟩
    · have hw_ne : w.1 ≠ v₀ := fun h ↦ hu_ne (congrArg Sum.inl (Subtype.ext h))
      obtain ⟨b₁, hb₁, hmap₁, hEq₁⟩ := T.splitLeft_adj_inl_eq_cutBranch hadj w _ hadj₁
      obtain ⟨b₂, hb₂, hmap₂, hEq₂⟩ := T.splitLeft_adj_inl_eq_cutBranch hadj w _ hadj₂
      have hnot_orig : ∀ (b : T.CutVert (.inl v) (.inr α) ⊕ (T.CutArrow (.inl v) (.inr α) ⊕ Unit)),
          s(.inl (.inl w), T.cutBranchToSplitHom hadj b) ∉
            (T₁.uniquePath (.inl (.inl w₀)) (.inl (.inl w))).edges →
          s(.inl w.1, T.cutCellToOrig hadj b) ∉ (T.uniquePath (.inl v₀) (.inl w.1)).edges := by
        intro b hnot_sp hmem_orig
        have hcb_map := congrArg SimpleGraph.Walk.edges
          (T.cutBranch_uniquePath_map hadj 0 (.inl w₀) (.inl w))
        rw [SimpleGraph.Walk.edges_map] at hcb_map
        conv_lhs at hcb_map => rw [T.cutBranchHom_coe hadj 0]
        have hmem_orig' : Sym2.map (T.cutCellToOrig hadj) s(.inl w, b) ∈
            ((T.cutBranch hadj 0).uniquePath (.inl w₀) (.inl w)).edges.map
              (Sym2.map (T.cutCellToOrig hadj)) := by
          rw [hcb_map]; exact hmem_orig
        obtain ⟨e_cb, he_cb, he_cb_eq⟩ := List.mem_map.mp hmem_orig'
        have he_cb_s : e_cb = s(.inl w, b) :=
          sym2_map_injective (T.cutCellToOrig_injective hadj) he_cb_eq
        subst he_cb_s
        apply hnot_sp
        have hp_sp := T.splitLeft_uniquePath_cutBranch hadj (.inl w₀) (.inl w)
        have hedges : (T₁.uniquePath (.inl (.inl w₀)) (.inl (.inl w))).edges =
            (((T.cutBranch hadj 0).uniquePath (.inl w₀) (.inl w)).edges).map
              (Sym2.map (T.cutBranchToSplitHom hadj)) := by
          simpa [T₁, cutBranchToSplitHom, SimpleGraph.Walk.edges_map] using
            congrArg SimpleGraph.Walk.edges hp_sp
        rw [hedges]
        exact List.mem_map.mpr ⟨s(.inl w, b), he_cb, rfl⟩
      have hnot₁' : s(.inl w.1, T.cutCellToOrig hadj b₁) ∉
          (T.uniquePath (.inl v₀) (.inl w.1)).edges :=
        hnot_orig b₁ (by rwa [hmap₁, Sym2.other_spec hu₁])
      have hnot₂' : s(.inl w.1, T.cutCellToOrig hadj b₂) ∉
          (T.uniquePath (.inl v₀) (.inl w.1)).edges :=
        hnot_orig b₂ (by rwa [hmap₂, Sym2.other_spec hu₂])
      have hdec₁' : T.incDec (T.graph.mem_edgeSet.mpr hb₁) (Sym2.mem_mk_left _ _) ≠ 1 := by
        rw [T.incDec_mk hb₁, ← hEq₁]; exact hdec₁
      have hdec₂' : T.incDec (T.graph.mem_edgeSet.mpr hb₂) (Sym2.mem_mk_left _ _) ≠ 1 := by
        rw [T.incDec_mk hb₂, ← hEq₂]; exact hdec₂
      have heq_orig := hv₀.2 w.1 hw_ne _ _ (T.graph.mem_edgeSet.mpr hb₁)
        (T.graph.mem_edgeSet.mpr hb₂) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        hnot₁' hnot₂' hdec₁' hdec₂'
      have hy_eq : T.cutCellToOrig hadj b₁ = T.cutCellToOrig hadj b₂ := by
        rcases Sym2.eq_iff.mp heq_orig with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact (hb₂.ne h1).elim
      have hb_eq : b₁ = b₂ := T.cutCellToOrig_injective hadj hy_eq
      rw [← Sym2.other_spec hu₁, ← Sym2.other_spec hu₂, ← hmap₁, ← hmap₂, hb_eq]
    · have hanc_mem : s(.inl (.inr ()), T.splitAnchor hadj) ∈
          (T₁.uniquePath (.inl (.inl w₀)) (.inl (.inr ()))).edges := by
        have hp_sp := T.splitLeft_uniquePath_cutBranch hadj (.inl w₀) (.inr (.inr ()))
        have hedges : (T₁.uniquePath (.inl (.inl w₀)) (.inl (.inr ()))).edges =
            (((T.cutBranch hadj 0).uniquePath (.inl w₀) (.inr (.inr ()))).edges).map
              (Sym2.map (T.cutBranchToSplitHom hadj)) := by
          simpa [T₁, cutBranchToSplitHom, SimpleGraph.Walk.edges_map] using
            congrArg SimpleGraph.Walk.edges hp_sp
        rw [hedges, T.cutBranch_uniquePath_new hadj 0 (a := .inl w₀) (by simp),
          SimpleGraph.Walk.edges_append, List.map_append, List.mem_append]
        refine Or.inr ?_
        rw [List.mem_map]
        refine ⟨s(T.cutAnchor hadj, .inr (.inr ())), by simp, ?_⟩
        have hca : T.cutBranchToSplitHom hadj (T.cutAnchor hadj) = T.splitAnchor hadj := by
          rw [T.cutAnchor_def, T.splitAnchor_def]; rfl
        have hcb_z : T.cutBranchToSplitHom hadj (.inr (.inr ())) = .inl (.inr ()) := rfl
        change s(T.cutBranchToSplitHom hadj (T.cutAnchor hadj),
          T.cutBranchToSplitHom hadj (.inr (.inr ()))) = _
        rw [hca, hcb_z, Sym2.eq_swap]
      have hmust_zero : ∀ (e' : Sym2 (T.SplitCell hadj)) (hm' : .inl (.inr ()) ∈ e')
          (h' : T₁.graph.Adj (.inl (.inr ())) (Sym2.Mem.other hm')),
          e' ∉ (T₁.uniquePath (.inl (.inl w₀)) (.inl (.inr ()))).edges →
          T₁.adjDec h' ≠ 1 → Sym2.Mem.other hm' = .inr (.inr (.inl ())) := by
        intro e' hm' h' hnot' hdec'
        rcases (T.splitLeft_adj_z_left_iff hadj (Sym2.Mem.other hm')).mp h' with
          hanc | ⟨⟨⟩ | j, hγ⟩
        · exact (hnot' (by rw [← Sym2.other_spec hm', hanc]; exact hanc_mem)).elim
        · exact hγ
        · exfalso; apply hdec'
          exact (T₁.adjDec_congr rfl hγ h' (T.splitLeft_adj_z_unitArrow hadj j)).trans
            (T.splitLeft_adjDec_z_unitArrow hadj j)
      have ho₁ := hmust_zero e₁ hu₁ hadj₁ hnot₁ hdec₁
      have ho₂ := hmust_zero e₂ hu₂ hadj₂ hnot₂ hdec₂
      rw [← Sym2.other_spec hu₁, ← Sym2.other_spec hu₂, ho₁, ho₂]

/-- Splitting along a nonzero arrow edge `{v, α}` with `f(α) ≠ 1` decreases the number of non-unit
nonzero arrows by exactly `1`. -/
theorem card_nonUnitNonZeroArrows_splitLeft_arrow (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.nonZeroArrows) (hf : T.f α ≠ 1) (hadj : T.graph.Adj (.inl v) (.inr α)) :
    ((T.splitLeft hadj).nonZeroArrows.filter (fun β ↦ (T.splitLeft hadj).f β ≠ 1)).card + 1 =
      (T.nonZeroArrows.filter (fun β ↦ T.f β ≠ 1)).card := by
  classical
  let T₁ := T.splitLeft hadj
  let S := T.nonZeroArrows.filter (fun β ↦ T.f β ≠ 1)
  let S₁ := T₁.nonZeroArrows.filter (fun β ↦ T₁.f β ≠ 1)
  have hα_in : α ∈ S := Finset.mem_filter.mpr ⟨hα, hf⟩
  suffices hcard : S₁.card = (S.erase α).card by
    rw [hcard, Finset.card_erase_add_one hα_in]
  refine Finset.card_bij (fun β _ ↦ match β with | .inl γ => γ.1 | .inr _ => α)
    (fun β hβ ↦ by
      obtain ⟨hβ_nz, hβ_f⟩ := Finset.mem_filter.mp hβ
      rcases (T.mem_nonZeroArrows_splitLeft_iff hadj β).mp hβ_nz with ⟨γ, rfl, hγ_nz⟩ | ⟨j, rfl⟩
      · rw [T.splitLeft_f_inl] at hβ_f
        exact Finset.mem_erase.mpr ⟨(T.notMem_edges_uniquePath_inr_of_adj_inr_iff hadj γ.1).mp γ.2,
          Finset.mem_filter.mpr ⟨hγ_nz, hβ_f⟩⟩
      · exact (hβ_f (T.splitLeft_f_unitArrow hadj j)).elim)
    (fun β₁ hβ₁ β₂ hβ₂ heq ↦ by
      obtain ⟨h1_nz, h1_f⟩ := Finset.mem_filter.mp hβ₁
      obtain ⟨h2_nz, h2_f⟩ := Finset.mem_filter.mp hβ₂
      rcases (T.mem_nonZeroArrows_splitLeft_iff hadj β₁).mp h1_nz with ⟨γ₁, rfl, _⟩ | ⟨j₁, rfl⟩
      · rcases (T.mem_nonZeroArrows_splitLeft_iff hadj β₂).mp h2_nz with ⟨γ₂, rfl, _⟩ | ⟨j₂, rfl⟩
        · exact congrArg Sum.inl (Subtype.ext heq)
        · exact (h2_f (T.splitLeft_f_unitArrow hadj j₂)).elim
      · exact (h1_f (T.splitLeft_f_unitArrow hadj j₁)).elim)
    (fun β hβ ↦ by
      obtain ⟨hβ_ne, hβ_S⟩ := Finset.mem_erase.mp hβ
      obtain ⟨hβ_nz, hβ_f⟩ := Finset.mem_filter.mp hβ_S
      let γ : T.CutArrow (.inl v) (.inr α) :=
        ⟨β, (T.notMem_edges_uniquePath_inr_of_adj_inr_iff hadj β).mpr hβ_ne⟩
      refine ⟨.inl γ, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
      · exact (T.mem_nonZeroArrows_splitLeft_iff hadj (.inl γ)).mpr (Or.inl ⟨γ, rfl, hβ_nz⟩)
      · rw [T.splitLeft_f_inl]; exact hβ_f)

/-- Strict decrease of the number of non-unit nonzero arrows under splitting along a nonzero arrow
edge with `f(α) ≠ 1`. -/
theorem card_nonUnitNonZeroArrows_splitLeft_arrow_lt (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.nonZeroArrows) (hf : T.f α ≠ 1) (hadj : T.graph.Adj (.inl v) (.inr α)) :
    ((T.splitLeft hadj).nonZeroArrows.filter (fun β ↦ (T.splitLeft hadj).f β ≠ 1)).card <
      (T.nonZeroArrows.filter (fun β ↦ T.f β ≠ 1)).card := by
  have h := T.card_nonUnitNonZeroArrows_splitLeft_arrow hα hf hadj
  omega

end ArrowEdgeSplitting

end DecoratedTree

/-! ### Arrow-edge splitting for pseudo-rooted trees -/

section PseudoRootedArrowSplitting

variable {V A : Type u} [Fintype V] [Fintype A]

/-- Left branch of splitting a pseudo-rooted tree `T` along an arrow edge `{v, α}`, preserving
the pseudo-root `T.root`. -/
noncomputable def PseudoRootedTree.splitArrowLeft (T : PseudoRootedTree V A) {v : V} {α : A}
    (hadj : T.tree.graph.Adj (.inl v) (.inr α)) :
    PseudoRootedTree (T.tree.CutVert (.inl v) (.inr α) ⊕ Unit)
      (T.tree.CutArrow (.inl v) (.inr α) ⊕ (Unit ⊕ Fin (T.tree.splitDegree hadj))) where
  tree := T.tree.splitLeft hadj
  root := .inl ⟨T.root, T.tree.notMem_edges_uniquePath_inl_of_adj_inr hadj T.root⟩
  is_pseudoRoot := T.tree.isPseudoRoot_splitLeft_arrow hadj T.is_pseudoRoot

@[simp] theorem PseudoRootedTree.splitArrowLeft_tree (T : PseudoRootedTree V A) {v : V} {α : A}
    (hadj : T.tree.graph.Adj (.inl v) (.inr α)) :
    (T.splitArrowLeft hadj).tree = T.tree.splitLeft hadj := by rfl

@[simp] theorem PseudoRootedTree.splitArrowLeft_root (T : PseudoRootedTree V A) {v : V} {α : A}
    (hadj : T.tree.graph.Adj (.inl v) (.inr α)) :
    (T.splitArrowLeft hadj).root =
      .inl ⟨T.root, T.tree.notMem_edges_uniquePath_inl_of_adj_inr hadj T.root⟩ := by rfl

/-- Preservation of global multiplicity $M$ under `PseudoRootedTree.splitArrowLeft` along a
nonzero arrow. -/
theorem PseudoRootedTree.M_splitArrowLeft (T : PseudoRootedTree V A) {v : V} {α : A}
    (hα : α ∈ T.tree.nonZeroArrows) (hadj : T.tree.graph.Adj (.inl v) (.inr α)) :
    (T.splitArrowLeft hadj).tree.M = T.tree.M :=
  T.tree.M_splitLeft_nonZeroArrow hα hadj

/-- Preservation of $F$ under `PseudoRootedTree.splitArrowLeft` along a nonzero arrow. -/
theorem PseudoRootedTree.F_splitArrowLeft (T : PseudoRootedTree V A) {v : V} {α : A}
    (hα : α ∈ T.tree.nonZeroArrows) (hadj : T.tree.graph.Adj (.inl v) (.inr α)) :
    (T.splitArrowLeft hadj).tree.F = T.tree.F :=
  T.tree.F_splitLeft_nonZeroArrow hα hadj

/-- Exact decrease by `1` in the number of non-unit nonzero arrows under
`PseudoRootedTree.splitArrowLeft`. -/
theorem PseudoRootedTree.card_nonUnitNonZeroArrows_splitArrowLeft (T : PseudoRootedTree V A)
    {v : V} {α : A} (hα : α ∈ T.tree.nonZeroArrows) (hf : T.tree.f α ≠ 1)
    (hadj : T.tree.graph.Adj (.inl v) (.inr α)) :
    ((T.splitArrowLeft hadj).tree.nonZeroArrows.filter
        (fun β ↦ (T.splitArrowLeft hadj).tree.f β ≠ 1)).card + 1 =
      (T.tree.nonZeroArrows.filter (fun β ↦ T.tree.f β ≠ 1)).card :=
  T.tree.card_nonUnitNonZeroArrows_splitLeft_arrow hα hf hadj

/-- Strict decrease in the number of non-unit nonzero arrows under
`PseudoRootedTree.splitArrowLeft`. -/
theorem PseudoRootedTree.card_nonUnitNonZeroArrows_splitArrowLeft_lt (T : PseudoRootedTree V A)
    {v : V} {α : A} (hα : α ∈ T.tree.nonZeroArrows) (hf : T.tree.f α ≠ 1)
    (hadj : T.tree.graph.Adj (.inl v) (.inr α)) :
    ((T.splitArrowLeft hadj).tree.nonZeroArrows.filter
        (fun β ↦ (T.splitArrowLeft hadj).tree.f β ≠ 1)).card <
      (T.tree.nonZeroArrows.filter (fun β ↦ T.tree.f β ≠ 1)).card :=
  T.tree.card_nonUnitNonZeroArrows_splitLeft_arrow_lt hα hf hadj

end PseudoRootedArrowSplitting

end Papers.arxiv_2409_11559
