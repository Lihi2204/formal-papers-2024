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
public import Papers.arxiv_2409_11559.ENSplitting
public import Papers.arxiv_2409_11559.GoodPairs

import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_11559.Simplifications

/-!
# Decorated Trees: Edge Splitting Construction and Path/Multiplicity API

This module formalizes the edge splitting
$\mathrm{Spl}(\mathcal{T}, e) = \{\mathcal{T}_1, \mathcal{T}_2\}$ of a decorated tree along an
edge, its coprime parameters, graph and decoration API, path-weight preservation, multiplicity
preservation at old `0`-cells, and the good-pair property of $(z_i, v_i)$ under standard Lean
axioms, following Cassou-Noguès and Daigle (`arXiv:2409.11559v3`).

## Main declarations

* `Papers.arxiv_2409_11559.DecoratedTree.splitDegree`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitParamA1`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitParamA2`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitParamX1`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitParamX2`: edge splitting degree $d$ and coprime
  parameters $(a_1, a_2, x_1, x_2)$.
* `Papers.arxiv_2409_11559.DecoratedTree.SplitCell`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitLiftCell`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitAnchor`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitLeft`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitRight`: construction of $\mathcal{T}_1$ and
  $\mathcal{T}_2$ in $\mathrm{Spl}(\mathcal{T}, e)$.
* `Papers.arxiv_2409_11559.DecoratedTree.mult_splitLeft_liftCell`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitLeft_pVal_z_anchor`,
  `Papers.arxiv_2409_11559.DecoratedTree.isGoodPair_splitLeft`,
  `Papers.arxiv_2409_11559.DecoratedTree.isGoodPair_splitRight`,
  `Papers.arxiv_2409_11559.DecoratedTree.mult_splitLeft_z`,
  `Papers.arxiv_2409_11559.DecoratedTree.mult_splitLeft_zeroArrow`: multiplicity preservation
  and the good-pair property of $(z_i, v_i)$.

## Source correspondence

* Splitting at an edge (`jkc65432o396r839f0f6n30`, `pd9iui237125fs72b32376iefcbuz`) —
  `DecoratedTree.splitDegree`, `DecoratedTree.splitParamA1`, `DecoratedTree.splitParamA2`,
  `DecoratedTree.splitParamX1`, `DecoratedTree.splitParamX2`, `DecoratedTree.splitLeft`,
  `DecoratedTree.splitRight`, `DecoratedTree.mult_splitLeft_liftCell`,
  `DecoratedTree.splitLeft_pVal_z_anchor`, `DecoratedTree.isGoodPair_splitLeft`,
  `DecoratedTree.isGoodPair_splitRight`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11559

universe u

namespace DecoratedTree

/-! ### Splitting at an edge $\mathrm{Spl}(\mathcal{T}, e) = \{\mathcal{T}_1, \mathcal{T}_2\}$ -/

section SplitEdge

variable {V A : Type u} [Fintype V] [Fintype A]

/-- Degree $d = \gcd(p(x_1, e), p(x_2, e)) \in \mathbb{N}$ of the splitting
$\mathrm{Spl}(\mathcal{T}, e)$ along `hadj : T.graph.Adj x₁ x₂`. -/
noncomputable def splitDegree (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (_hadj : T.graph.Adj x₁ x₂) : ℕ :=
  Int.gcd (T.pVal x₁ s(x₁, x₂)) (T.pVal x₂ s(x₁, x₂))

theorem splitDegree_def (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (hadj : T.graph.Adj x₁ x₂) :
    T.splitDegree hadj = Int.gcd (T.pVal x₁ s(x₁, x₂)) (T.pVal x₂ s(x₁, x₂)) := by
  rfl

/-- The degree of $\mathrm{Spl}(\mathcal{T}, e)$ coincides with `T.enSplitDegree hadj`. -/
theorem splitDegree_eq_enSplitDegree (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : T.splitDegree hadj = T.enSplitDegree hadj := by
  rw [splitDegree_def, T.enSplitDegree_def]

theorem splitDegree_symm (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (hadj : T.graph.Adj x₁ x₂) :
    T.splitDegree hadj.symm = T.splitDegree hadj := by
  rw [splitDegree_def, splitDegree_def, Sym2.eq_swap, Int.gcd_comm]

/-- Left dead-end decoration parameter $a_1 \in \mathbb{Z}$ (`1` if $d = 0$, else $p(x_1, e) / d$)
of the splitting $\mathrm{Spl}(\mathcal{T}, e)$. -/
noncomputable def splitParamA1 (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : ℤ :=
  if T.splitDegree hadj = 0 then 1 else T.pVal x₁ s(x₁, x₂) / (T.splitDegree hadj : ℤ)

theorem splitParamA1_def (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (hadj : T.graph.Adj x₁ x₂) :
    T.splitParamA1 hadj =
      if T.splitDegree hadj = 0 then 1 else T.pVal x₁ s(x₁, x₂) / (T.splitDegree hadj : ℤ) := by
  rfl

/-- Right dead-end decoration parameter $a_2 \in \mathbb{Z}$ (`1` if $d = 0$, else $p(x_2, e) / d$)
of the splitting $\mathrm{Spl}(\mathcal{T}, e)$. -/
noncomputable def splitParamA2 (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : ℤ :=
  if T.splitDegree hadj = 0 then 1 else T.pVal x₂ s(x₁, x₂) / (T.splitDegree hadj : ℤ)

theorem splitParamA2_def (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (hadj : T.graph.Adj x₁ x₂) :
    T.splitParamA2 hadj =
      if T.splitDegree hadj = 0 then 1 else T.pVal x₂ s(x₁, x₂) / (T.splitDegree hadj : ℤ) := by
  rfl

/-- Left anchor-edge decoration parameter $x_1 \in \mathbb{Z}$ (`0` if $d = 0$, else $-a_2$) near
$z_1$ in $\mathrm{Spl}(\mathcal{T}, e)$. -/
noncomputable def splitParamX1 (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : ℤ :=
  if T.splitDegree hadj = 0 then 0 else -T.splitParamA2 hadj

theorem splitParamX1_def (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (hadj : T.graph.Adj x₁ x₂) :
    T.splitParamX1 hadj = if T.splitDegree hadj = 0 then 0 else -T.splitParamA2 hadj := by
  rfl

/-- Right anchor-edge decoration parameter $x_2 \in \mathbb{Z}$ (`0` if $d = 0$, else $-a_1$) near
$z_2$ in $\mathrm{Spl}(\mathcal{T}, e)$. -/
noncomputable def splitParamX2 (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : ℤ :=
  if T.splitDegree hadj = 0 then 0 else -T.splitParamA1 hadj

theorem splitParamX2_def (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (hadj : T.graph.Adj x₁ x₂) :
    T.splitParamX2 hadj = if T.splitDegree hadj = 0 then 0 else -T.splitParamA1 hadj := by
  rfl

@[simp] theorem splitParamA1_symm (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : T.splitParamA1 hadj.symm = T.splitParamA2 hadj := by
  rw [splitParamA1_def, splitParamA2_def, splitDegree_symm, Sym2.eq_swap]

@[simp] theorem splitParamA2_symm (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : T.splitParamA2 hadj.symm = T.splitParamA1 hadj := by
  rw [splitParamA2_def, splitParamA1_def, splitDegree_symm, Sym2.eq_swap]

@[simp] theorem splitParamX1_symm (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : T.splitParamX1 hadj.symm = T.splitParamX2 hadj := by
  rw [splitParamX1_def, splitParamX2_def, splitDegree_symm, splitParamA2_symm]

@[simp] theorem splitParamX2_symm (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : T.splitParamX2 hadj.symm = T.splitParamX1 hadj := by
  rw [splitParamX2_def, splitParamX1_def, splitDegree_symm, splitParamA1_symm]

/-- Exact divisibility $(d : \mathbb{Z}) \mid p(x_1, e)$ for the edge splitting degree $d$. -/
theorem splitDegree_dvd_pVal_left (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : (T.splitDegree hadj : ℤ) ∣ T.pVal x₁ s(x₁, x₂) := by
  rw [splitDegree_def]; exact Int.gcd_dvd_left _ _

/-- Exact divisibility $(d : \mathbb{Z}) \mid p(x_2, e)$ for the edge splitting degree $d$. -/
theorem splitDegree_dvd_pVal_right (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : (T.splitDegree hadj : ℤ) ∣ T.pVal x₂ s(x₁, x₂) := by
  rw [splitDegree_def]; exact Int.gcd_dvd_right _ _

/-- Identity $a_1 \cdot d = p(x_1, e)$ holding for all splitting degrees $d \ge 0$. -/
theorem splitParamA1_mul_splitDegree (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    T.splitParamA1 hadj * (T.splitDegree hadj : ℤ) = T.pVal x₁ s(x₁, x₂) := by
  rw [splitParamA1_def]
  split_ifs with hd
  · rw [hd, Nat.cast_zero, mul_zero]
    exact ((Int.gcd_eq_zero_iff.mp (T.splitDegree_def hadj ▸ hd)).1).symm
  · exact Int.ediv_mul_cancel (T.splitDegree_dvd_pVal_left hadj)

/-- Identity $a_2 \cdot d = p(x_2, e)$ holding for all splitting degrees $d \ge 0$. -/
theorem splitParamA2_mul_splitDegree (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    T.splitParamA2 hadj * (T.splitDegree hadj : ℤ) = T.pVal x₂ s(x₁, x₂) := by
  have h := T.splitParamA1_mul_splitDegree hadj.symm
  rwa [splitParamA1_symm, splitDegree_symm, Sym2.eq_swap] at h

/-- Identity $x_1 \cdot d = -p(x_2, e)$ holding for all splitting degrees $d \ge 0$. -/
theorem splitParamX1_mul_splitDegree (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    T.splitParamX1 hadj * (T.splitDegree hadj : ℤ) = -T.pVal x₂ s(x₁, x₂) := by
  rw [splitParamX1_def]
  split_ifs with hd
  · have hp2 : T.pVal x₂ s(x₁, x₂) = 0 :=
      (Int.gcd_eq_zero_iff.mp (by rwa [← T.splitDegree_def])).2
    rw [hd, hp2, Nat.cast_zero, mul_zero, neg_zero]
  · rw [neg_mul, T.splitParamA2_mul_splitDegree hadj]

/-- Identity $x_2 \cdot d = -p(x_1, e)$ holding for all splitting degrees $d \ge 0$. -/
theorem splitParamX2_mul_splitDegree (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    T.splitParamX2 hadj * (T.splitDegree hadj : ℤ) = -T.pVal x₁ s(x₁, x₂) := by
  have h := T.splitParamX1_mul_splitDegree hadj.symm
  rwa [splitParamX1_symm, splitDegree_symm, Sym2.eq_swap] at h

private theorem isCoprime_splitParamX1_splitParamA1 (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : IsCoprime (T.splitParamX1 hadj) (T.splitParamA1 hadj) := by
  rw [splitParamX1_def, splitParamA1_def]
  split_ifs with hd
  · exact ⟨0, 1, by ring⟩
  · rw [splitParamA2_def, ite_eq_right_iff.mpr fun h0 ↦ (hd h0).elim]
    set p₁ := T.pVal x₁ s(x₁, x₂)
    set p₂ := T.pVal x₂ s(x₁, x₂)
    set d : ℤ := (T.splitDegree hadj : ℤ)
    have hd_ne : d ≠ 0 := Nat.cast_ne_zero.mpr hd
    have hp₁ : p₁ / d * d = p₁ := Int.ediv_mul_cancel (T.splitDegree_dvd_pVal_left hadj)
    have hp₂ : p₂ / d * d = p₂ := Int.ediv_mul_cancel (T.splitDegree_dvd_pVal_right hadj)
    have hbez : d = p₁ * Int.gcdA p₁ p₂ + p₂ * Int.gcdB p₁ p₂ := by
      dsimp only [d, p₁, p₂]; rw [T.splitDegree_def]; exact Int.gcd_eq_gcd_ab _ _
    refine ⟨-Int.gcdB p₁ p₂, Int.gcdA p₁ p₂, mul_right_cancel₀ hd_ne ?_⟩
    calc (-Int.gcdB p₁ p₂ * -(p₂ / d) + Int.gcdA p₁ p₂ * (p₁ / d)) * d
      _ = (p₁ / d * d) * Int.gcdA p₁ p₂ + (p₂ / d * d) * Int.gcdB p₁ p₂ := by ring
      _ = 1 * d := by rw [hp₁, hp₂, ← hbez, one_mul]

/-- Coprimality $\gcd(x_1, a_1) = 1$ of the decorations near $z_1$ in
$\mathrm{Spl}(\mathcal{T}, e)$. -/
theorem gcd_splitParamX1_splitParamA1_eq_one (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    Int.gcd (T.splitParamX1 hadj) (T.splitParamA1 hadj) = 1 :=
  Int.isCoprime_iff_gcd_eq_one.mp (T.isCoprime_splitParamX1_splitParamA1 hadj)

/-- Coprimality $\gcd(x_2, a_2) = 1$ of the decorations near $z_2$ in
$\mathrm{Spl}(\mathcal{T}, e)$. -/
theorem gcd_splitParamX2_splitParamA2_eq_one (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    Int.gcd (T.splitParamX2 hadj) (T.splitParamA2 hadj) = 1 := by
  rw [← splitParamX1_symm, ← splitParamA1_symm]
  exact T.gcd_splitParamX1_splitParamA1_eq_one hadj.symm

/-- The `0`-cell type of `T.splitLeft hadj`. -/
abbrev SplitCell (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (hadj : T.graph.Adj x₁ x₂) :
    Type u :=
  (T.CutVert x₁ x₂ ⊕ Unit) ⊕ (T.CutArrow x₁ x₂ ⊕ (Unit ⊕ Fin (T.splitDegree hadj)))

/-- Lift a `0`-cell `x` on the `x₁`-side of `{x₁, x₂}` into `T.splitLeft hadj`. -/
@[expose] noncomputable def splitLiftCell (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    ∀ x : V ⊕ A, s(x₁, x₂) ∉ (T.uniquePath x₁ x).edges → T.SplitCell hadj
  | .inl v, hv => .inl (.inl ⟨v, hv⟩)
  | .inr α, hα => .inr (.inl ⟨α, hα⟩)

@[simp] theorem splitLiftCell_inl (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (v : V) (hv : s(x₁, x₂) ∉ (T.uniquePath x₁ (.inl v)).edges) :
    T.splitLiftCell hadj (.inl v) hv = .inl (.inl ⟨v, hv⟩) := by rfl

@[simp] theorem splitLiftCell_inr (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (α : A) (hα : s(x₁, x₂) ∉ (T.uniquePath x₁ (.inr α)).edges) :
    T.splitLiftCell hadj (.inr α) hα = .inr (.inl ⟨α, hα⟩) := by rfl

/-- Anchor `0`-cell $v_1$ (lifting `x₁`) in `T.splitLeft hadj`. -/
@[expose] noncomputable def splitAnchor (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : T.SplitCell hadj :=
  T.splitLiftCell hadj x₁ (by simp)

theorem splitAnchor_def (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (hadj : T.graph.Adj x₁ x₂) :
    T.splitAnchor hadj = T.splitLiftCell hadj x₁ (by simp) := by rfl

@[simp] theorem splitLiftCell_ne_z (T : DecoratedTree V A) {x₁ x₂ x : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (hx : s(x₁, x₂) ∉ (T.uniquePath x₁ x).edges) :
    T.splitLiftCell hadj x hx ≠ .inl (.inr ()) := by cases x <;> simp

@[simp] theorem splitLiftCell_ne_new (T : DecoratedTree V A) {x₁ x₂ x : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (hx : s(x₁, x₂) ∉ (T.uniquePath x₁ x).edges)
    (γ : Unit ⊕ Fin (T.splitDegree hadj)) :
    T.splitLiftCell hadj x hx ≠ .inr (.inr γ) := by cases x <;> simp

@[simp] theorem splitAnchor_ne_z (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : T.splitAnchor hadj ≠ .inl (.inr ()) :=
  T.splitLiftCell_ne_z hadj _

@[simp] theorem splitAnchor_ne_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (γ : Unit ⊕ Fin (T.splitDegree hadj)) :
    T.splitAnchor hadj ≠ .inr (.inr γ) :=
  T.splitLiftCell_ne_new hadj _ γ

private noncomputable def splitLeftGraph (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : SimpleGraph (T.SplitCell hadj) :=
  (attachLeaves (L := Unit ⊕ Fin (T.splitDegree hadj))
    (T.graph.comap (T.cutCellToOrig hadj)) (.inr (.inr ()))).comap splitCellEquiv

private theorem splitLeftGraph_is_tree (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    ∀ a b, ∃! p : (T.splitLeftGraph hadj).Walk a b, p.IsPath := by
  have hbase : ∀ x y, ∃! p : (T.graph.comap (T.cutCellToOrig hadj)).Walk x y, p.IsPath := by
    rw [← T.cutBranch_graph hadj 0]; exact (T.cutBranch hadj 0).is_tree
  have hatt := attachLeaves_is_tree (L := Unit ⊕ Fin (T.splitDegree hadj))
    (T.graph.comap (T.cutCellToOrig hadj)) (.inr (.inr ())) hbase
  obtain ⟨hconn, hacyc⟩ := (existsUnique_isPath_iff_preconnected_and_isAcyclic _).mp hatt
  rw [existsUnique_isPath_iff_preconnected_and_isAcyclic]
  let iso : T.splitLeftGraph hadj ≃g
      attachLeaves (L := Unit ⊕ Fin (T.splitDegree hadj))
        (T.graph.comap (T.cutCellToOrig hadj)) (.inr (.inr ())) :=
    { splitCellEquiv with map_rel_iff' := Iff.rfl }
  refine ⟨fun a b ↦ ?_, fun a c hc ↦ hacyc (c.map iso.toHom) (hc.map iso.injective)⟩
  obtain ⟨w⟩ := hconn (iso a) (iso b)
  exact ⟨(w.map iso.symm.toHom).copy (iso.symm_apply_apply a) (iso.symm_apply_apply b)⟩

private theorem splitLeftGraph_arrow_valency_one (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂)
    (β : T.CutArrow x₁ x₂ ⊕ (Unit ⊕ Fin (T.splitDegree hadj))) :
    Set.ncard ((T.splitLeftGraph hadj).incidenceSet (.inr β)) = 1 := by
  classical
  let G := T.splitLeftGraph hadj
  rw [Set.ncard_congr' (G.incidenceSetEquivNeighborSet (.inr β))]
  rcases β with α | γ
  · let emb : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit) → T.SplitCell hadj :=
      fun b ↦ splitCellEquiv.symm (.inl b)
    have hemb_inj : Function.Injective emb :=
      fun _ _ h ↦ Sum.inl.inj (splitCellEquiv.symm.injective h)
    have hnb : G.neighborSet (.inr (.inl α)) =
        emb '' ((T.cutBranch hadj 0).graph.neighborSet (.inr (.inl α))) := by
      ext c
      simp only [SimpleGraph.mem_neighborSet, Set.mem_image, T.cutBranch_adj_iff]
      refine ⟨fun hc ↦ ?_, fun ⟨b, hb, heq⟩ ↦ ?_⟩
      · rcases hsc : splitCellEquiv c with b | l
        · refine ⟨b, ?_, ?_⟩
          · change (attachLeaves (L := Unit ⊕ Fin (T.splitDegree hadj))
              (T.graph.comap (T.cutCellToOrig hadj)) (.inr (.inr ()))).Adj
              (.inl (.inr (.inl α))) (splitCellEquiv c) at hc
            rw [hsc] at hc; exact hc
          · dsimp only [emb]; rw [← hsc, splitCellEquiv.symm_apply_apply]
        · change (attachLeaves (L := Unit ⊕ Fin (T.splitDegree hadj))
            (T.graph.comap (T.cutCellToOrig hadj)) (.inr (.inr ()))).Adj
            (.inl (.inr (.inl α))) (splitCellEquiv c) at hc
          rw [hsc] at hc; cases hc
      · subst heq
        change (attachLeaves (L := Unit ⊕ Fin (T.splitDegree hadj))
          (T.graph.comap (T.cutCellToOrig hadj)) (.inr (.inr ()))).Adj
          (.inl (.inr (.inl α))) (splitCellEquiv (splitCellEquiv.symm (.inl b)))
        rw [splitCellEquiv.apply_symm_apply]; exact hb
    have hcard := (T.cutBranch hadj 0).valency_inr (.inl α)
    rw [(T.cutBranch hadj 0).valency_eq_ncard_neighborSet] at hcard
    rw [hnb, Set.ncard_image_of_injective _ hemb_inj, hcard]
  · have hnb : G.neighborSet (.inr (.inr γ)) = {.inl (.inr ())} := by
      ext c
      simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
      rcases c with (v | ⟨⟩) | (α | γ') <;> simp [G, splitLeftGraph]
    rw [hnb, Set.ncard_singleton]

private noncomputable def splitLeftAdjDec (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    ∀ (a b : T.SplitCell hadj), (T.splitLeftGraph hadj).Adj a b → ℤ
  | .inl (.inl _), .inl (.inl _), h => T.adjDec h
  | .inl (.inl _), .inl (.inr ()), h => T.adjDec h
  | .inl (.inl _), .inr (.inl _), h => T.adjDec h
  | .inl (.inl _), .inr (.inr _), h => nomatch h
  | .inr (.inl _), _, _ => 1
  | .inr (.inr _), _, _ => 1
  | .inl (.inr ()), .inl (.inl _), _ => T.splitParamX1 hadj
  | .inl (.inr ()), .inr (.inl _), _ => T.splitParamX1 hadj
  | .inl (.inr ()), .inl (.inr ()), _ => 1
  | .inl (.inr ()), .inr (.inr (.inl ())), _ => T.splitParamA1 hadj
  | .inl (.inr ()), .inr (.inr (.inr _)), _ => 1

private theorem cutAnchor_inl_iff_splitAnchor (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (v : T.CutVert x₁ x₂) :
    (.inl v : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) = T.cutAnchor hadj ↔
      (.inl (.inl v) : T.SplitCell hadj) = T.splitAnchor hadj := by
  rw [T.cutAnchor_def, T.splitAnchor_def]
  rcases x₁ with v₁ | α₁
  · rw [T.liftCutCell_inl, T.splitLiftCell_inl]
    exact ⟨fun h ↦ congrArg (Sum.inl ∘ Sum.inl) (Sum.inl.inj h),
      fun h ↦ congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))⟩
  · rw [T.liftCutCell_inr, T.splitLiftCell_inr]; simp

private theorem cutAnchor_inr_iff_splitAnchor (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (α : T.CutArrow x₁ x₂) :
    (.inr (.inl α) : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) = T.cutAnchor hadj ↔
      (.inr (.inl α) : T.SplitCell hadj) = T.splitAnchor hadj := by
  rw [T.cutAnchor_def, T.splitAnchor_def]
  rcases x₁ with v₁ | α₁
  · rw [T.liftCutCell_inl, T.splitLiftCell_inl]; simp
  · rw [T.liftCutCell_inr, T.splitLiftCell_inr]
    exact ⟨fun h ↦ congrArg (Sum.inr ∘ Sum.inl) (Sum.inl.inj (Sum.inr.inj h)),
      fun h ↦ congrArg (Sum.inr ∘ Sum.inl) (Sum.inl.inj (Sum.inr.inj h))⟩

private theorem splitLeftAdjDec_coprime (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (w : T.CutVert x₁ x₂ ⊕ Unit)
    (y z : T.SplitCell hadj)
    (hy : (T.splitLeftGraph hadj).Adj (.inl w) y)
    (hz : (T.splitLeftGraph hadj).Adj (.inl w) z) (hyz : y ≠ z) :
    Int.gcd (T.splitLeftAdjDec hadj (.inl w) y hy)
      (T.splitLeftAdjDec hadj (.inl w) z hz) = 1 := by
  rcases w with v | ⟨⟩
  · have hold_dec : ∀ (c : T.SplitCell hadj)
        (hc : (T.splitLeftGraph hadj).Adj (.inl (.inl v)) c),
        ∃ (b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit))
          (hb : T.graph.Adj (.inl v.1) (T.cutCellToOrig hadj b)),
          splitCellEquiv c = .inl b ∧
            T.splitLeftAdjDec hadj (.inl (.inl v)) c hc = T.adjDec hb := by
      intro c hc
      rcases c with (v' | ⟨⟩) | (α' | γ')
      · exact ⟨.inl v', hc, rfl, rfl⟩
      · exact ⟨.inr (.inr ()), hc, rfl, rfl⟩
      · exact ⟨.inr (.inl α'), hc, rfl, rfl⟩
      · cases hc
    obtain ⟨b₁, hb₁, hsc₁, hdec₁⟩ := hold_dec y hy
    obtain ⟨b₂, hb₂, hsc₂, hdec₂⟩ := hold_dec z hz
    rw [hdec₁, hdec₂]
    exact T.gcd_adjDec_eq_one hb₁ hb₂ fun heq ↦ hyz (splitCellEquiv.injective
      (hsc₁.trans ((congrArg Sum.inl (T.cutCellToOrig_injective hadj heq)).trans hsc₂.symm)))
  · have hy_anc : ∀ c : T.SplitCell hadj, (T.splitLeftGraph hadj).Adj (.inl (.inr ())) c →
        (∀ γ, c ≠ .inr (.inr γ)) → c = T.splitAnchor hadj := by
      intro c hc hnot
      rcases c with (v | ⟨⟩) | (α | γ)
      · exact (T.cutAnchor_inl_iff_splitAnchor hadj v).mp
          ((T.cutBranch_adj_new_left_iff hadj 0 (.inl v)).mp
            ((T.cutBranch_adj_iff hadj 0 _ _).mpr hc))
      · exact (hc.ne rfl).elim
      · exact (T.cutAnchor_inr_iff_splitAnchor hadj α).mp
          ((T.cutBranch_adj_new_left_iff hadj 0 (.inr (.inl α))).mp
            ((T.cutBranch_adj_iff hadj 0 _ _).mpr hc))
      · exact (hnot γ rfl).elim
    have hcases : ∀ c (hc : (T.splitLeftGraph hadj).Adj (.inl (.inr ())) c),
        (c = T.splitAnchor hadj ∧ T.splitLeftAdjDec hadj (.inl (.inr ())) c hc =
          T.splitParamX1 hadj) ∨
        (c = .inr (.inr (.inl ())) ∧ T.splitLeftAdjDec hadj (.inl (.inr ())) c hc =
          T.splitParamA1 hadj) ∨
        T.splitLeftAdjDec hadj (.inl (.inr ())) c hc = 1 := by
      intro c hc
      rcases c with (v | ⟨⟩) | (α | (⟨⟩ | j))
      · exact Or.inl ⟨hy_anc _ hc (by simp), rfl⟩
      · exact (hc.ne rfl).elim
      · exact Or.inl ⟨hy_anc _ hc (by simp), rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr rfl)
    rcases hcases y hy with ⟨hy1, hd1⟩ | ⟨hy1, hd1⟩ | hd1 <;>
      rcases hcases z hz with ⟨hz1, hd2⟩ | ⟨hz1, hd2⟩ | hd2
    · exact (hyz (hy1.trans hz1.symm)).elim
    · rw [hd1, hd2]; exact T.gcd_splitParamX1_splitParamA1_eq_one hadj
    · rw [hd1, hd2]; exact Int.gcd_one_right _
    · rw [hd1, hd2, Int.gcd_comm]; exact T.gcd_splitParamX1_splitParamA1_eq_one hadj
    · exact (hyz (hy1.trans hz1.symm)).elim
    · rw [hd1, hd2]; exact Int.gcd_one_right _
    · rw [hd1]; exact Int.gcd_one_left _
    · rw [hd1]; exact Int.gcd_one_left _
    · rw [hd1]; exact Int.gcd_one_left _

/-- Left tree $\mathcal{T}_1$ of the edge splitting $\mathrm{Spl}(\mathcal{T}, e)$ along
`hadj : T.graph.Adj x₁ x₂`, obtained from the `x₁`-component of $\mathcal{T} - e$ by attaching a
new vertex $z_1$ (`.inr ()`), a dead-end arrow $\alpha_{1,0}$ (`.inr (.inl ())`), and $d$ unit
arrows $\alpha_{1,1}, \dots, \alpha_{1,d}$ (`.inr (.inr j)`). -/
noncomputable def splitLeft (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (hadj : T.graph.Adj x₁ x₂) :
    DecoratedTree (T.CutVert x₁ x₂ ⊕ Unit)
      (T.CutArrow x₁ x₂ ⊕ (Unit ⊕ Fin (T.splitDegree hadj))) :=
  DecoratedTree.ofAdjDec (T.splitLeftGraph hadj) (T.splitLeftGraph_is_tree hadj)
    (T.splitLeftGraph_arrow_valency_one hadj)
    (Sum.elim (fun α ↦ T.f α.1) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)))
    (T.splitLeftAdjDec hadj)
    (fun β _ _ ↦ by rcases β with α | γ <;> rfl)
    (T.splitLeftAdjDec_coprime hadj)

/-- Right tree $\mathcal{T}_2$ of the edge splitting $\mathrm{Spl}(\mathcal{T}, e)$ along
`hadj : T.graph.Adj x₁ x₂`, defined symmetrically as `T.splitLeft hadj.symm`. -/
noncomputable def splitRight (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (hadj : T.graph.Adj x₁ x₂) :
    DecoratedTree (T.CutVert x₂ x₁ ⊕ Unit)
      (T.CutArrow x₂ x₁ ⊕ (Unit ⊕ Fin (T.splitDegree hadj.symm))) :=
  T.splitLeft hadj.symm

theorem splitRight_def (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A} (hadj : T.graph.Adj x₁ x₂) :
    T.splitRight hadj = T.splitLeft hadj.symm := by rfl

/-! ### Graph, decoration, valency, and path API for `splitLeft` -/

@[simp] theorem splitLeft_f_inl (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (α : T.CutArrow x₁ x₂) :
    (T.splitLeft hadj).f (.inl α) = T.f α.1 := by rfl

@[simp] theorem splitLeft_f_zeroArrow (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (u : Unit) :
    (T.splitLeft hadj).f (.inr (.inl u)) = 0 := by rfl

@[simp] theorem splitLeft_f_unitArrow (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (j : Fin (T.splitDegree hadj)) :
    (T.splitLeft hadj).f (.inr (.inr j)) = 1 := by rfl

/-- Characterization of the non-zero arrows of `T.splitLeft hadj`. -/
theorem mem_nonZeroArrows_splitLeft_iff (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂)
    (β : T.CutArrow x₁ x₂ ⊕ (Unit ⊕ Fin (T.splitDegree hadj))) :
    β ∈ (T.splitLeft hadj).nonZeroArrows ↔
      (∃ α : T.CutArrow x₁ x₂, β = .inl α ∧ α.1 ∈ T.nonZeroArrows) ∨
        ∃ j : Fin (T.splitDegree hadj), β = .inr (.inr j) := by
  rw [(T.splitLeft hadj).mem_nonZeroArrows]
  rcases β with α | (⟨⟩ | j)
  · simp [T.mem_nonZeroArrows]
  · simp
  · simp

@[simp] theorem splitLeft_adj_liftCell_iff (T : DecoratedTree V A) {x₁ x₂ x y : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (hx : s(x₁, x₂) ∉ (T.uniquePath x₁ x).edges)
    (hy : s(x₁, x₂) ∉ (T.uniquePath x₁ y).edges) :
    (T.splitLeft hadj).graph.Adj (T.splitLiftCell hadj x hx) (T.splitLiftCell hadj y hy) ↔
      T.graph.Adj x y := by
  cases x <;> cases y <;> rfl

/-- Adjacency `{v₁, z₁}` between `T.splitAnchor hadj` and `.inl (.inr ())` in `T.splitLeft hadj`. -/
theorem splitLeft_adj_anchor_z (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.splitLeft hadj).graph.Adj (T.splitAnchor hadj) (.inl (.inr ())) := by
  cases x₁ <;> exact hadj

theorem splitLeft_adj_z_anchor (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.splitLeft hadj).graph.Adj (.inl (.inr ())) (T.splitAnchor hadj) :=
  (T.splitLeft_adj_anchor_z hadj).symm

/-- Adjacency `{v₂, z₂}` in `T.splitRight hadj`. -/
theorem splitRight_adj_anchor_z (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.splitRight hadj).graph.Adj (T.splitAnchor hadj.symm) (.inl (.inr ())) :=
  T.splitLeft_adj_anchor_z hadj.symm

theorem splitLeft_adj_z_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (γ : Unit ⊕ Fin (T.splitDegree hadj)) :
    (T.splitLeft hadj).graph.Adj (.inl (.inr ())) (.inr (.inr γ)) := by rfl

theorem splitLeft_adj_z_zeroArrow (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.splitLeft hadj).graph.Adj (.inl (.inr ())) (.inr (.inr (.inl ()))) :=
  T.splitLeft_adj_z_new hadj (.inl ())

theorem splitLeft_adj_z_unitArrow (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (j : Fin (T.splitDegree hadj)) :
    (T.splitLeft hadj).graph.Adj (.inl (.inr ())) (.inr (.inr (.inr j))) :=
  T.splitLeft_adj_z_new hadj (.inr j)

@[simp] theorem splitLeft_adj_new_left_iff (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (γ : Unit ⊕ Fin (T.splitDegree hadj)) (c : T.SplitCell hadj) :
    (T.splitLeft hadj).graph.Adj (.inr (.inr γ)) c ↔ c = .inl (.inr ()) := by
  change (attachLeaves (L := Unit ⊕ Fin (T.splitDegree hadj))
    (T.graph.comap (T.cutCellToOrig hadj)) (.inr (.inr ()))).Adj (.inr γ) (splitCellEquiv c) ↔
    c = .inl (.inr ())
  rcases c with (v | ⟨⟩) | (α | γ') <;> simp

@[simp] theorem splitLeft_adj_new_right_iff (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (c : T.SplitCell hadj) (γ : Unit ⊕ Fin (T.splitDegree hadj)) :
    (T.splitLeft hadj).graph.Adj c (.inr (.inr γ)) ↔ c = .inl (.inr ()) := by
  rw [SimpleGraph.adj_comm, T.splitLeft_adj_new_left_iff]

theorem splitLeft_adj_z_left_iff (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (c : T.SplitCell hadj) :
    (T.splitLeft hadj).graph.Adj (.inl (.inr ())) c ↔
      c = T.splitAnchor hadj ∨ ∃ γ : Unit ⊕ Fin (T.splitDegree hadj), c = .inr (.inr γ) := by
  rcases c with (v | ⟨⟩) | (α | γ)
  · have hnot : ¬∃ γ : Unit ⊕ Fin (T.splitDegree hadj),
        (.inl (.inl v) : T.SplitCell hadj) = .inr (.inr γ) := by simp
    rw [or_iff_left hnot]
    change T.graph.Adj (T.cutCellToOrig hadj (.inr (.inr ()))) (T.cutCellToOrig hadj (.inl v)) ↔ _
    rw [← T.cutBranch_adj_iff hadj 0 (.inr (.inr ())) (.inl v),
      T.cutBranch_adj_new_left_iff, T.cutAnchor_inl_iff_splitAnchor]
  · refine ⟨fun h ↦ (h.ne rfl).elim, ?_⟩
    rintro (h | ⟨γ, h⟩)
    · exact (T.splitAnchor_ne_z hadj h.symm).elim
    · cases h
  · have hnot : ¬∃ γ : Unit ⊕ Fin (T.splitDegree hadj),
        (.inr (.inl α) : T.SplitCell hadj) = .inr (.inr γ) := by simp
    rw [or_iff_left hnot]
    change T.graph.Adj (T.cutCellToOrig hadj (.inr (.inr ())))
      (T.cutCellToOrig hadj (.inr (.inl α))) ↔ _
    rw [← T.cutBranch_adj_iff hadj 0 (.inr (.inr ())) (.inr (.inl α)),
      T.cutBranch_adj_new_left_iff, T.cutAnchor_inr_iff_splitAnchor]
  · exact ⟨fun _ ↦ Or.inr ⟨γ, rfl⟩, fun _ ↦ T.splitLeft_adj_z_new hadj γ⟩

theorem splitLeft_adj_z_right_iff (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (c : T.SplitCell hadj) :
    (T.splitLeft hadj).graph.Adj c (.inl (.inr ())) ↔
      c = T.splitAnchor hadj ∨ ∃ γ : Unit ⊕ Fin (T.splitDegree hadj), c = .inr (.inr γ) := by
  rw [SimpleGraph.adj_comm, T.splitLeft_adj_z_left_iff]

private noncomputable def baseToSplitHom (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) :
    (T.cutBranch hadj s).graph →g (T.splitLeft hadj).graph where
  toFun b := splitCellEquiv.symm (.inl b)
  map_rel' {b₁ b₂} h := by
    change (attachLeaves (L := Unit ⊕ Fin (T.splitDegree hadj))
      (T.graph.comap (T.cutCellToOrig hadj)) (.inr (.inr ()))).Adj
      (splitCellEquiv (splitCellEquiv.symm (.inl b₁)))
      (splitCellEquiv (splitCellEquiv.symm (.inl b₂)))
    rw [splitCellEquiv.apply_symm_apply, splitCellEquiv.apply_symm_apply]
    exact (T.cutBranch_adj_iff hadj s b₁ b₂).mp h

private theorem baseToSplitHom_injective (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) : Function.Injective (T.baseToSplitHom hadj s) :=
  fun _ _ h ↦ Sum.inl.inj (splitCellEquiv.symm.injective h)

@[simp] private theorem baseToSplitHom_ne_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    (b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit))
    (γ : Unit ⊕ Fin (T.splitDegree hadj)) :
    T.baseToSplitHom hadj s b ≠ .inr (.inr γ) := by
  rcases b with v | (α | ⟨⟩) <;> intro h <;> cases h

@[simp] private theorem baseToSplitHom_liftCutCell (T : DecoratedTree V A) {x₁ x₂ x : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) (hx : s(x₁, x₂) ∉ (T.uniquePath x₁ x).edges) :
    T.baseToSplitHom hadj s (T.liftCutCell x hx) = T.splitLiftCell hadj x hx := by
  cases x <;> rfl

@[simp] private theorem baseToSplitHom_cutAnchor (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) :
    T.baseToSplitHom hadj s (T.cutAnchor hadj) = T.splitAnchor hadj :=
  T.baseToSplitHom_liftCutCell hadj s _

@[simp] private theorem baseToSplitHom_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) :
    T.baseToSplitHom hadj s (.inr (.inr ())) = .inl (.inr ()) := rfl

private theorem splitLeft_adjDec_eq_raw (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) {a b : T.SplitCell hadj}
    (h : (T.splitLeft hadj).graph.Adj a b) :
    (T.splitLeft hadj).adjDec h = T.splitLeftAdjDec hadj a b h :=
  ofAdjDec_adjDec _ _ _ _ _ _ _ h

private theorem splitLeft_adjDec_base_of_ne_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    {a b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)} (ha : a ≠ .inr (.inr ()))
    (h : (T.cutBranch hadj s).graph.Adj a b) :
    (T.splitLeft hadj).adjDec ((T.baseToSplitHom hadj s).map_adj h) =
      (T.cutBranch hadj s).adjDec h := by
  rw [T.splitLeft_adjDec_eq_raw hadj]
  rcases a with v | (α | ⟨⟩)
  · rw [T.cutBranch_adjDec_of_ne_new hadj s ha h]; rcases b with v' | (α' | ⟨⟩) <;> rfl
  · exact ((T.cutBranch hadj s).adjDec_inr h).symm
  · exact (ha rfl).elim

@[simp] theorem splitLeft_adjDec_liftCell (T : DecoratedTree V A) {x₁ x₂ x y : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂)
    (hx : s(x₁, x₂) ∉ (T.uniquePath x₁ x).edges) (hy : s(x₁, x₂) ∉ (T.uniquePath x₁ y).edges)
    (h : (T.splitLeft hadj).graph.Adj (T.splitLiftCell hadj x hx) (T.splitLiftCell hadj y hy)) :
    (T.splitLeft hadj).adjDec h =
      T.adjDec ((T.splitLeft_adj_liftCell_iff hadj hx hy).mp h) := by
  rw [T.splitLeft_adjDec_eq_raw hadj]
  rcases x with v₁ | α₁ <;> rcases y with v₂ | α₂ <;> [rfl; rfl; exact (T.adjDec_inr _).symm;
    exact (T.adjDec_inr _).symm]

@[simp] theorem splitLeft_adjDec_anchor_z (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.splitLeft hadj).adjDec (T.splitLeft_adj_anchor_z hadj) = T.adjDec hadj := by
  rw [T.splitLeft_adjDec_eq_raw hadj]
  rcases x₁ with v₁ | α₁ <;> [rfl; exact (T.adjDec_inr hadj).symm]

@[simp] theorem splitLeft_adjDec_z_anchor (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.splitLeft hadj).adjDec (T.splitLeft_adj_z_anchor hadj) = T.splitParamX1 hadj := by
  rw [T.splitLeft_adjDec_eq_raw hadj]; rcases x₁ with v₁ | α₁ <;> rfl

@[simp] theorem splitLeft_adjDec_z_zeroArrow (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.splitLeft hadj).adjDec (T.splitLeft_adj_z_zeroArrow hadj) = T.splitParamA1 hadj :=
  T.splitLeft_adjDec_eq_raw hadj (T.splitLeft_adj_z_zeroArrow hadj)

@[simp] theorem splitLeft_adjDec_z_unitArrow (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (j : Fin (T.splitDegree hadj)) :
    (T.splitLeft hadj).adjDec (T.splitLeft_adj_z_unitArrow hadj j) = 1 :=
  T.splitLeft_adjDec_eq_raw hadj (T.splitLeft_adj_z_unitArrow hadj j)

private theorem splitLeft_valency_base_of_ne_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂)
    {a : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)} (ha : a ≠ .inr (.inr ())) :
    (T.splitLeft hadj).valency (T.baseToSplitHom hadj 0 a) =
      T.valency (T.cutCellToOrig hadj a) := by
  rw [(T.splitLeft hadj).valency_eq_ncard_neighborSet,
    ← T.cutBranch_valency_of_ne_new hadj 0 ha,
    (T.cutBranch hadj 0).valency_eq_ncard_neighborSet]
  have hnb : (T.splitLeft hadj).graph.neighborSet (T.baseToSplitHom hadj 0 a) =
      (T.baseToSplitHom hadj 0) '' ((T.cutBranch hadj 0).graph.neighborSet a) := by
    ext c; simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
    refine ⟨fun hc ↦ ?_, fun ⟨b, hb, heq⟩ ↦ heq ▸ (T.baseToSplitHom hadj 0).map_adj hb⟩
    rcases hsc : splitCellEquiv c with b | l
    · refine ⟨b, (T.cutBranch_adj_iff hadj 0 a b).mpr ?_, ?_⟩
      · change (attachLeaves _ _).Adj (splitCellEquiv (splitCellEquiv.symm (.inl a)))
          (splitCellEquiv c) at hc
        rw [splitCellEquiv.apply_symm_apply, hsc] at hc; exact hc
      · change splitCellEquiv.symm (.inl b) = c; rw [← hsc, splitCellEquiv.symm_apply_apply]
    · change (attachLeaves _ _).Adj (splitCellEquiv (splitCellEquiv.symm (.inl a)))
        (splitCellEquiv c) at hc
      rw [splitCellEquiv.apply_symm_apply, hsc] at hc; exact (ha hc).elim
  rw [hnb, Set.ncard_image_of_injective _ (T.baseToSplitHom_injective hadj 0)]

@[simp] theorem splitLeft_valency_liftCell (T : DecoratedTree V A) {x₁ x₂ x : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (hx : s(x₁, x₂) ∉ (T.uniquePath x₁ x).edges) :
    (T.splitLeft hadj).valency (T.splitLiftCell hadj x hx) = T.valency x := by
  rw [← T.baseToSplitHom_liftCutCell hadj 0 hx,
    T.splitLeft_valency_base_of_ne_new hadj (T.liftCutCell_ne_new hx),
    T.cutCellToOrig_liftCutCell]

@[simp] theorem splitLeft_valency_anchor (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.splitLeft hadj).valency (T.splitAnchor hadj) = T.valency x₁ :=
  T.splitLeft_valency_liftCell hadj _

@[simp] theorem splitLeft_valency_z (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.splitLeft hadj).valency (.inl (.inr ())) = T.splitDegree hadj + 2 := by
  classical
  rw [(T.splitLeft hadj).valency_eq_ncard_neighborSet]
  have hnb : (T.splitLeft hadj).graph.neighborSet (.inl (.inr ())) =
      insert (T.splitAnchor hadj)
        (Set.range (fun γ : Unit ⊕ Fin (T.splitDegree hadj) ↦
          (.inr (.inr γ) : T.SplitCell hadj))) := by
    ext c
    rw [SimpleGraph.mem_neighborSet, T.splitLeft_adj_z_left_iff, Set.mem_insert_iff, Set.mem_range]
    simp only [eq_comm (b := c)]
  have hnot : T.splitAnchor hadj ∉ Set.range
      (fun γ : Unit ⊕ Fin (T.splitDegree hadj) ↦ (.inr (.inr γ) : T.SplitCell hadj)) := by
    rintro ⟨γ, hγ⟩; exact T.splitAnchor_ne_new hadj γ hγ.symm
  have hinj : Function.Injective
      (fun γ : Unit ⊕ Fin (T.splitDegree hadj) ↦ (.inr (.inr γ) : T.SplitCell hadj)) :=
    fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)
  rw [hnb, Set.ncard_insert_of_notMem hnot (Set.toFinite _),
    Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_unit, Fintype.card_fin]
  omega

private theorem splitLeft_uniquePath_base (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) (a b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) :
    (T.splitLeft hadj).uniquePath (T.baseToSplitHom hadj s a) (T.baseToSplitHom hadj s b) =
      ((T.cutBranch hadj s).uniquePath a b).map (T.baseToSplitHom hadj s) :=
  (T.splitLeft hadj).uniquePath_eq_of_isPath
    (((T.cutBranch hadj s).uniquePath_isPath a b).map (T.baseToSplitHom_injective hadj s))

private theorem splitLeft_uniquePath_base_to_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ) (a : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit))
    (γ : Unit ⊕ Fin (T.splitDegree hadj)) :
    (T.splitLeft hadj).uniquePath (T.baseToSplitHom hadj s a) (.inr (.inr γ)) =
      ((T.splitLeft hadj).uniquePath (T.baseToSplitHom hadj s a) (.inl (.inr ()))).append
        (.cons (T.splitLeft_adj_z_new hadj γ) .nil) := by
  apply (T.splitLeft hadj).uniquePath_eq_of_isPath
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
    SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
    List.nodup_append]
  refine ⟨((T.splitLeft hadj).uniquePath_isPath _ _).support_nodup, List.nodup_singleton _,
    fun c hc1 d hd heq ↦ ?_⟩
  subst heq; rw [List.mem_singleton] at hd; subst hd
  rw [← T.baseToSplitHom_new hadj s, T.splitLeft_uniquePath_base hadj s a (.inr (.inr ())),
    SimpleGraph.Walk.support_map, List.mem_map] at hc1
  obtain ⟨b, _, hb⟩ := hc1
  exact T.baseToSplitHom_ne_new hadj s b γ hb

theorem splitLeft_uniquePath_new_to_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) {γ₁ γ₂ : Unit ⊕ Fin (T.splitDegree hadj)} (hne : γ₁ ≠ γ₂) :
    (T.splitLeft hadj).uniquePath (.inr (.inr γ₁)) (.inr (.inr γ₂)) =
      .cons (T.splitLeft_adj_z_new hadj γ₁).symm (.cons (T.splitLeft_adj_z_new hadj γ₂) .nil) := by
  apply (T.splitLeft hadj).uniquePath_eq_of_isPath
  rw [SimpleGraph.Walk.isPath_def]; simp [hne]

private theorem splitLeft_adjBigQ_base_of_ne_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    {a b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)} (ha : a ≠ .inr (.inr ()))
    (h : (T.cutBranch hadj s).graph.Adj a b) :
    (T.splitLeft hadj).adjBigQ ((T.baseToSplitHom hadj s).map_adj h) =
      (T.cutBranch hadj s).adjBigQ h := by
  classical
  rw [(T.splitLeft hadj).adjBigQ_def, (T.cutBranch hadj s).adjBigQ_def]; symm
  refine Finset.prod_bij
    (fun z _ ↦ ⟨T.baseToSplitHom hadj s z.1, (T.baseToSplitHom hadj s).map_adj z.2⟩)
    (fun z hz ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz ⊢
      exact (T.baseToSplitHom_injective hadj s).ne hz)
    (fun _ _ _ _ heq ↦ Subtype.ext (T.baseToSplitHom_injective hadj s (congrArg Subtype.val heq)))
    (fun z' hz' ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz'
      rcases hsc : splitCellEquiv z'.1 with z₀ | l
      · have hz₀_adj : (T.cutBranch hadj s).graph.Adj a z₀ := by
          rw [T.cutBranch_adj_iff]
          have h1 := z'.2
          change (attachLeaves _ _).Adj (splitCellEquiv (splitCellEquiv.symm (.inl a)))
            (splitCellEquiv z'.1) at h1
          rw [splitCellEquiv.apply_symm_apply, hsc] at h1; exact h1
        have hz'_eq : T.baseToSplitHom hadj s z₀ = z'.1 := by
          change splitCellEquiv.symm (.inl z₀) = z'.1
          rw [← hsc, splitCellEquiv.symm_apply_apply]
        exact ⟨⟨z₀, hz₀_adj⟩, (Set.Finite.mem_toFinset _).mpr fun heq ↦
          hz' (hz'_eq.symm.trans (congrArg (T.baseToSplitHom hadj s) heq)), Subtype.ext hz'_eq⟩
      · have h1 := z'.2
        change (attachLeaves _ _).Adj (splitCellEquiv (splitCellEquiv.symm (.inl a)))
          (splitCellEquiv z'.1) at h1
        rw [splitCellEquiv.apply_symm_apply, hsc] at h1; exact (ha h1).elim)
    (fun z _ ↦ (T.splitLeft_adjDec_base_of_ne_new hadj s ha z.2).symm)

@[simp] theorem splitLeft_adjBigQ_anchor_z (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.splitLeft hadj).adjBigQ (T.splitLeft_adj_anchor_z hadj) = T.adjBigQ hadj := by
  have hb := T.cutBranch_adj_anchor_new hadj 0
  have hcongr : (T.splitLeft hadj).adjBigQ (T.splitLeft_adj_anchor_z hadj) =
      (T.splitLeft hadj).adjBigQ ((T.baseToSplitHom hadj 0).map_adj hb) := by
    have hgen : ∀ (u w : T.SplitCell hadj)
        (h₁ : (T.splitLeft hadj).graph.Adj (T.splitAnchor hadj) (.inl (.inr ())))
        (h₂ : (T.splitLeft hadj).graph.Adj u w),
        T.splitAnchor hadj = u → (.inl (.inr ()) : T.SplitCell hadj) = w →
        (T.splitLeft hadj).adjBigQ h₁ = (T.splitLeft hadj).adjBigQ h₂ := by
      rintro u w h₁ h₂ rfl rfl; rfl
    exact hgen _ _ _ _ (T.baseToSplitHom_cutAnchor hadj 0).symm (T.baseToSplitHom_new hadj 0).symm
  rw [hcongr, T.splitLeft_adjBigQ_base_of_ne_new hadj 0 (T.cutAnchor_ne_new hadj) hb,
    T.cutBranch_adjBigQ_of_ne_new hadj 0 (T.cutAnchor_ne_new hadj) hb]
  have hgen2 : ∀ (u w : V ⊕ A) (h₁ : T.graph.Adj u w),
      u = x₁ → w = x₂ → T.adjBigQ h₁ = T.adjBigQ hadj := by rintro u w h₁ rfl rfl; rfl
  exact hgen2 _ _ _ (T.cutCellToOrig_cutAnchor hadj) (T.cutCellToOrig_new hadj)

@[simp] theorem splitLeft_adjBigQ_z_anchor (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.splitLeft hadj).adjBigQ (T.splitLeft_adj_z_anchor hadj) = T.splitParamA1 hadj := by
  classical
  rw [(T.splitLeft hadj).adjBigQ_def]
  let S := (Set.toFinite { z : { z // (T.splitLeft hadj).graph.Adj (.inl (.inr ())) z } |
    z.1 ≠ T.splitAnchor hadj }).toFinset
  let α₀ : { z // (T.splitLeft hadj).graph.Adj (.inl (.inr ())) z } :=
    ⟨.inr (.inr (.inl ())), T.splitLeft_adj_z_zeroArrow hadj⟩
  have hα₀_mem : α₀ ∈ S :=
    (Set.Finite.mem_toFinset _).mpr (T.splitAnchor_ne_new hadj (.inl ())).symm
  rw [← Finset.mul_prod_erase S (fun z ↦ (T.splitLeft hadj).adjDec z.2) hα₀_mem,
    T.splitLeft_adjDec_z_zeroArrow hadj]
  suffices h1 : (∏ z ∈ S.erase α₀, (T.splitLeft hadj).adjDec z.2) = 1 by rw [h1, mul_one]
  refine Finset.prod_eq_one fun z hz ↦ ?_
  obtain ⟨hz_ne_α₀, hz_S⟩ := Finset.mem_erase.mp hz
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz_S
  rcases (T.splitLeft_adj_z_left_iff hadj z.1).mp z.2 with hanc | ⟨⟨⟩ | j, hγ⟩
  · exact (hz_S hanc).elim
  · exact (hz_ne_α₀ (Subtype.ext hγ)).elim
  · exact ((T.splitLeft hadj).adjDec_congr rfl hγ z.2
      (T.splitLeft_adj_z_unitArrow hadj j)).trans (T.splitLeft_adjDec_z_unitArrow hadj j)

private theorem splitLeft_pathBigQ_base_of_ne_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    (a b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit))
    {u : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)} (hu : u ≠ .inr (.inr ())) :
    (T.splitLeft hadj).pathBigQ
        ((T.splitLeft hadj).uniquePath (T.baseToSplitHom hadj s a) (T.baseToSplitHom hadj s b))
        (T.baseToSplitHom hadj s u) =
      (T.cutBranch hadj s).pathBigQ ((T.cutBranch hadj s).uniquePath a b) u := by
  classical
  have hp_edges : ((T.splitLeft hadj).uniquePath
      (T.baseToSplitHom hadj s a) (T.baseToSplitHom hadj s b)).edges =
      ((T.cutBranch hadj s).uniquePath a b).edges.map (Sym2.map (T.baseToSplitHom hadj s)) := by
    rw [T.splitLeft_uniquePath_base hadj s a b, SimpleGraph.Walk.edges_map]
  rw [(T.splitLeft hadj).pathBigQ_eq_prod_neighbors,
    (T.cutBranch hadj s).pathBigQ_eq_prod_neighbors]; symm
  refine Finset.prod_bij
    (fun z _ ↦ ⟨T.baseToSplitHom hadj s z.1, (T.baseToSplitHom hadj s).map_adj z.2⟩)
    (fun z hz ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz ⊢
      dsimp only; rw [hp_edges, List.mem_map]
      rintro ⟨e0, he0, heq⟩
      have heq' : Sym2.map (T.baseToSplitHom hadj s) e0 =
          Sym2.map (T.baseToSplitHom hadj s) s(u, z.1) := heq
      exact hz ((sym2_map_injective (T.baseToSplitHom_injective hadj s) heq') ▸ he0))
    (fun _ _ _ _ heq ↦ Subtype.ext (T.baseToSplitHom_injective hadj s (congrArg Subtype.val heq)))
    (fun z' hz' ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz'
      rcases hsc : splitCellEquiv z'.1 with z₀ | l
      · have hz₀_adj : (T.cutBranch hadj s).graph.Adj u z₀ := by
          rw [T.cutBranch_adj_iff]
          have h1 := z'.2
          change (attachLeaves _ _).Adj (splitCellEquiv (splitCellEquiv.symm (.inl u)))
            (splitCellEquiv z'.1) at h1
          rw [splitCellEquiv.apply_symm_apply, hsc] at h1; exact h1
        have hz'_eq : T.baseToSplitHom hadj s z₀ = z'.1 := by
          change splitCellEquiv.symm (.inl z₀) = z'.1
          rw [← hsc, splitCellEquiv.symm_apply_apply]
        exact ⟨⟨z₀, hz₀_adj⟩, (Set.Finite.mem_toFinset _).mpr fun hm ↦
          hz' (hp_edges ▸ List.mem_map.mpr ⟨s(u, z₀), hm, by simp [hz'_eq]⟩), Subtype.ext hz'_eq⟩
      · have h1 := z'.2
        change (attachLeaves _ _).Adj (splitCellEquiv (splitCellEquiv.symm (.inl u)))
          (splitCellEquiv z'.1) at h1
        rw [splitCellEquiv.apply_symm_apply, hsc] at h1; exact (hu h1).elim)
    (fun z _ ↦ (T.splitLeft_adjDec_base_of_ne_new hadj s hu z.2).symm)

private theorem splitLeft_pathQStar_base (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (a b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) :
    (T.splitLeft hadj).pathQStar
        ((T.splitLeft hadj).uniquePath (T.baseToSplitHom hadj 0 a) (T.baseToSplitHom hadj 0 b)) =
      T.pathQStar (T.uniquePath (T.cutCellToOrig hadj a) (T.cutCellToOrig hadj b)) := by
  rw [← T.cutBranch_pathQStar hadj 0 a b, (T.splitLeft hadj).pathQStar_def,
    (T.cutBranch hadj 0).pathQStar_def]
  have hlen : ((T.splitLeft hadj).uniquePath
      (T.baseToSplitHom hadj 0 a) (T.baseToSplitHom hadj 0 b)).length =
      ((T.cutBranch hadj 0).uniquePath a b).length := by
    rw [T.splitLeft_uniquePath_base hadj 0 a b, SimpleGraph.Walk.length_map]
  rw [hlen]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Ioo] at hi
  have hv : ((T.splitLeft hadj).uniquePath
      (T.baseToSplitHom hadj 0 a) (T.baseToSplitHom hadj 0 b)).getVert i =
      T.baseToSplitHom hadj 0 (((T.cutBranch hadj 0).uniquePath a b).getVert i) := by
    rw [T.splitLeft_uniquePath_base hadj 0 a b, SimpleGraph.Walk.getVert_map]
  obtain ⟨v', hv'⟩ := (T.cutBranch hadj 0).exists_inl_getVert_of_isPath
    ((T.cutBranch hadj 0).uniquePath_isPath a b) hi.1 hi.2
  rw [hv]; exact T.splitLeft_pathBigQ_base_of_ne_new hadj 0 a b (by rw [hv']; simp)

/-- Preservation of `pathQStar` between any two old `0`-cells in `T.splitLeft hadj`. -/
theorem pathQStar_splitLeft_liftCell (T : DecoratedTree V A) {x₁ x₂ x y : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (hx : s(x₁, x₂) ∉ (T.uniquePath x₁ x).edges)
    (hy : s(x₁, x₂) ∉ (T.uniquePath x₁ y).edges) :
    (T.splitLeft hadj).pathQStar
        ((T.splitLeft hadj).uniquePath (T.splitLiftCell hadj x hx) (T.splitLiftCell hadj y hy)) =
      T.pathQStar (T.uniquePath x y) := by
  rw [← T.baseToSplitHom_liftCutCell hadj 0 hx, ← T.baseToSplitHom_liftCutCell hadj 0 hy,
    T.splitLeft_pathQStar_base hadj, T.cutCellToOrig_liftCutCell, T.cutCellToOrig_liftCutCell]

/-- Preservation of `pathQStar` between any two old arrows in `T.splitLeft hadj`. -/
theorem pathQStar_splitLeft_old_old (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (β₁ β₂ : T.CutArrow x₁ x₂) :
    (T.splitLeft hadj).pathQStar
        ((T.splitLeft hadj).uniquePath (.inr (.inl β₁)) (.inr (.inl β₂))) =
      T.pathQStar (T.uniquePath (.inr β₁.1) (.inr β₂.1)) :=
  T.splitLeft_pathQStar_base hadj (.inr (.inl β₁)) (.inr (.inl β₂))

/-- Formula for `pathQStar` between two distinct unit arrows at $z_1$ in `T.splitLeft hadj`. -/
theorem pathQStar_splitLeft_unitArrow_unitArrow (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) {j₁ j₂ : Fin (T.splitDegree hadj)} (hne : j₁ ≠ j₂) :
    (T.splitLeft hadj).pathQStar
        ((T.splitLeft hadj).uniquePath (.inr (.inr (.inr j₁))) (.inr (.inr (.inr j₂)))) =
      T.splitParamX1 hadj * T.splitParamA1 hadj := by
  classical
  let p := (T.splitLeft hadj).uniquePath (.inr (.inr (.inr j₁))) (.inr (.inr (.inr j₂)))
  have hp_eq : p = .cons (T.splitLeft_adj_z_unitArrow hadj j₁).symm
      (.cons (T.splitLeft_adj_z_unitArrow hadj j₂) .nil) :=
    T.splitLeft_uniquePath_new_to_new hadj (Sum.inr_injective.ne hne)
  have hIoo : Finset.Ioo 0 p.length = {1} := by
    have hlen : p.length = 2 := by rw [hp_eq]; rfl
    rw [hlen]; decide
  rw [(T.splitLeft hadj).pathQStar_def]
  change (∏ i ∈ Finset.Ioo 0 p.length, (T.splitLeft hadj).pathBigQ p (p.getVert i)) = _
  rw [hIoo, Finset.prod_singleton, show p.getVert 1 = .inl (.inr ()) by rw [hp_eq]; rfl,
    (T.splitLeft hadj).pathBigQ_eq_prod_neighbors]
  let S := (Set.toFinite { w : { w // (T.splitLeft hadj).graph.Adj (.inl (.inr ())) w } |
    s(.inl (.inr ()), w.1) ∉ p.edges }).toFinset
  let w_anc : { w // (T.splitLeft hadj).graph.Adj (.inl (.inr ())) w } :=
    ⟨T.splitAnchor hadj, T.splitLeft_adj_z_anchor hadj⟩
  let w_zero : { w // (T.splitLeft hadj).graph.Adj (.inl (.inr ())) w } :=
    ⟨.inr (.inr (.inl ())), T.splitLeft_adj_z_zeroArrow hadj⟩
  have hp_edges : p.edges = [s(.inr (.inr (.inr j₁)), .inl (.inr ())),
      s(.inl (.inr ()), .inr (.inr (.inr j₂)))] := by rw [hp_eq]; rfl
  have hanc_mem : w_anc ∈ S := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; dsimp only [w_anc]
    rw [hp_edges, List.mem_cons, List.mem_singleton, not_or]
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Sum.inl_ne_inr h1
      · exact T.splitAnchor_ne_new hadj (.inr j₁) h2
    · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact T.splitAnchor_ne_new hadj (.inr j₂) h2
      · exact Sum.inl_ne_inr h1
  have hzero_mem : w_zero ∈ S.erase w_anc := by
    rw [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨fun heq ↦ T.splitAnchor_ne_new hadj (.inl ()) (congrArg Subtype.val heq).symm, ?_⟩
    dsimp only [w_zero]; rw [hp_edges]; simp
  rw [← Finset.mul_prod_erase S (fun w ↦ (T.splitLeft hadj).adjDec w.2) hanc_mem,
    ← Finset.mul_prod_erase (S.erase w_anc) (fun w ↦ (T.splitLeft hadj).adjDec w.2) hzero_mem,
    T.splitLeft_adjDec_z_anchor hadj, T.splitLeft_adjDec_z_zeroArrow hadj]
  suffices h1 : (∏ w ∈ (S.erase w_anc).erase w_zero, (T.splitLeft hadj).adjDec w.2) = 1 by
    rw [h1, mul_one]
  refine Finset.prod_eq_one fun w hw ↦ ?_
  obtain ⟨hw_ne_zero, hw1⟩ := Finset.mem_erase.mp hw
  obtain ⟨hw_ne_anc, _⟩ := Finset.mem_erase.mp hw1
  rcases (T.splitLeft_adj_z_left_iff hadj w.1).mp w.2 with hanc | ⟨⟨⟩ | j, hγ⟩
  · exact (hw_ne_anc (Subtype.ext hanc)).elim
  · exact (hw_ne_zero (Subtype.ext hγ)).elim
  · exact ((T.splitLeft hadj).adjDec_congr rfl hγ w.2
      (T.splitLeft_adj_z_unitArrow hadj j)).trans (T.splitLeft_adjDec_z_unitArrow hadj j)

/-- Preservation of `xVal` from any old `0`-cell to any old arrow in `T.splitLeft hadj`. -/
theorem xVal_splitLeft_old_inl (T : DecoratedTree V A) {x₁ x₂ x : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (hx : s(x₁, x₂) ∉ (T.uniquePath x₁ x).edges)
    (α : T.CutArrow x₁ x₂)
    (hne' : T.splitLiftCell hadj x hx ≠ .inr (.inl α)) (hne : x ≠ .inr α.1) :
    (T.splitLeft hadj).xVal (T.splitLiftCell hadj x hx) (.inl α) hne' =
      T.xVal x α.1 hne := by
  have hne_cb : T.liftCutCell x hx ≠ .inr (.inl α) := fun h ↦
    hne' (by rw [← T.baseToSplitHom_liftCutCell hadj 0 hx, h]; rfl)
  have hne_orig : T.cutCellToOrig hadj (T.liftCutCell x hx) ≠ .inr α.1 := by
    rwa [T.cutCellToOrig_liftCutCell]
  have hcb := T.cutBranch_xVal_inl_of_ne_new hadj 0 (T.liftCutCell_ne_new hx) α hne_cb hne_orig
  have horig_eq : T.xVal (T.cutCellToOrig hadj (T.liftCutCell x hx)) α.1 hne_orig =
      T.xVal x α.1 hne := by cases x <;> rfl
  have hpq : (T.splitLeft hadj).pathQStar
      ((T.splitLeft hadj).uniquePath (T.splitLiftCell hadj x hx) (.inr (.inl α))) =
      T.pathQStar (T.uniquePath x (.inr α.1)) := by
    rw [← T.baseToSplitHom_liftCutCell hadj 0 hx]
    exact (T.splitLeft_pathQStar_base hadj (T.liftCutCell x hx) (.inr (.inl α))).trans
      (by rw [T.cutCellToOrig_liftCutCell, T.cutCellToOrig_inr_inl])
  rw [← horig_eq, ← hcb, (T.splitLeft hadj).xVal_eq_adjBigQ_mul_xHatVal,
    (T.cutBranch hadj 0).xVal_eq_adjBigQ_mul_xHatVal,
    (T.splitLeft hadj).xHatVal_eq_f_mul_pathQStar,
    (T.cutBranch hadj 0).xHatVal_eq_f_mul_pathQStar,
    T.splitLeft_f_inl, T.cutBranch_f_inl, hpq,
    T.cutBranch_pathQStar hadj 0 (T.liftCutCell x hx) (.inr (.inl α)),
    T.cutCellToOrig_liftCutCell, T.cutCellToOrig_inr_inl]
  congr 1
  have hnil_cb : ¬((T.cutBranch hadj 0).uniquePath (T.liftCutCell x hx) (.inr (.inl α))).Nil :=
    SimpleGraph.Walk.not_nil_of_ne hne_cb
  have hsnd : ((T.splitLeft hadj).uniquePath (T.splitLiftCell hadj x hx) (.inr (.inl α))).snd =
      T.baseToSplitHom hadj 0
        ((T.cutBranch hadj 0).uniquePath (T.liftCutCell x hx) (.inr (.inl α))).snd := by
    have h1 : T.baseToSplitHom hadj 0 (.inr (.inl α)) = .inr (.inl α) := rfl
    rw [← T.baseToSplitHom_liftCutCell hadj 0 hx, ← h1]
    simpa only [SimpleGraph.Walk.snd, SimpleGraph.Walk.getVert_map] using
      congrArg (fun w ↦ SimpleGraph.Walk.getVert w 1)
        (T.splitLeft_uniquePath_base hadj 0 (T.liftCutCell x hx) (.inr (.inl α)))
  have hadj_cb := ((T.cutBranch hadj 0).uniquePath (T.liftCutCell x hx) (.inr (.inl α))).adj_snd
    hnil_cb
  rw [← T.splitLeft_adjBigQ_base_of_ne_new hadj 0 (T.liftCutCell_ne_new hx) hadj_cb]
  have hgen : ∀ (u v a b : T.SplitCell hadj)
      (h₁ : (T.splitLeft hadj).graph.Adj u a) (h₂ : (T.splitLeft hadj).graph.Adj v b),
      u = v → a = b → (T.splitLeft hadj).adjBigQ h₁ = (T.splitLeft hadj).adjBigQ h₂ := by
    rintro u v a b h₁ h₂ rfl rfl; rfl
  exact hgen _ _ _ _ _ _ (T.baseToSplitHom_liftCutCell hadj 0 hx).symm hsnd

private theorem xVal_splitLeft_base_unitArrow (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂)
    {a : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)} (ha : a ≠ .inr (.inr ()))
    (j : Fin (T.splitDegree hadj)) :
    (T.splitLeft hadj).xVal (T.baseToSplitHom hadj 1 a) (.inr (.inr j))
        (T.baseToSplitHom_ne_new hadj 1 a (.inr j)) =
      T.splitParamA1 hadj * (T.cutBranch hadj 1).xVal a (.inr ()) ha := by
  classical
  let T₁ := T.splitLeft hadj
  let B₁ := T.cutBranch hadj 1
  have hne_s := T.baseToSplitHom_ne_new hadj 1 a (.inr j)
  rw [T₁.xVal_eq_f_mul_prod_support, B₁.xVal_eq_f_mul_prod_support,
    T.splitLeft_f_unitArrow, T.cutBranch_f_inr, one_mul, one_mul]
  let pS := T₁.uniquePath (T.baseToSplitHom hadj 1 a) (.inr (.inr (.inr j)))
  let pB := B₁.uniquePath a (.inr (.inr ()))
  have hpS_eq : pS = (pB.map (T.baseToSplitHom hadj 1)).append
      (.cons (T.splitLeft_adj_z_unitArrow hadj j) .nil) :=
    (T.splitLeft_uniquePath_base_to_new hadj 1 a (.inr j)).trans
      (congrArg (fun w ↦ w.append (.cons (T.splitLeft_adj_z_unitArrow hadj j) .nil))
        (T.splitLeft_uniquePath_base hadj 1 a (.inr (.inr ()))))
  let SS := (Set.toFinite { w | w ∈ pS.support }).toFinset
  let SB := (Set.toFinite { w | w ∈ pB.support }).toFinset
  have hj_mem : (.inr (.inr (.inr j)) : T.SplitCell hadj) ∈ SS :=
    (Set.Finite.mem_toFinset _).mpr pS.end_mem_support
  have hz_mem : (.inl (.inr ()) : T.SplitCell hadj) ∈ SS.erase (.inr (.inr (.inr j))) := by
    rw [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨by simp, ?_⟩
    rw [hpS_eq, SimpleGraph.Walk.support_append, List.mem_append]
    exact Or.inl (by
      rw [← T.baseToSplitHom_new hadj 1, SimpleGraph.Walk.support_map]
      exact List.mem_map_of_mem pB.end_mem_support)
  have hj_bigQ : T₁.pathBigQ pS (.inr (.inr (.inr j))) = 1 := by
    rw [T₁.pathBigQ_end_eq_adjBigQ (T₁.uniquePath_isPath _ _)
        (SimpleGraph.Walk.not_nil_of_ne hne_s), T₁.adjBigQ_inr]
  have hz_bigQ : T₁.pathBigQ pS (.inl (.inr ())) = T.splitParamA1 hadj := by
    have hanc_z : s(T.splitAnchor hadj, .inl (.inr ())) ∈ pS.edges := by
      rw [hpS_eq, SimpleGraph.Walk.edges_append, List.mem_append]; refine Or.inl ?_
      have hcb_new : pB = (B₁.uniquePath a (T.cutAnchor hadj)).append
          (.cons (T.cutBranch_adj_anchor_new hadj 1) .nil) := T.cutBranch_uniquePath_new hadj 1 ha
      rw [hcb_new, SimpleGraph.Walk.map_append, SimpleGraph.Walk.edges_append, List.mem_append]
      refine Or.inr ?_
      rw [SimpleGraph.Walk.edges_map, List.mem_map]
      refine ⟨s(T.cutAnchor hadj, .inr (.inr ())), ?_, ?_⟩
      · rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self
      · simp [T.baseToSplitHom_cutAnchor hadj 1, T.baseToSplitHom_new hadj 1]
    rw [T₁.pathBigQ_eq_prod_neighbors]
    let Sz := (Set.toFinite { w : { w // T₁.graph.Adj (.inl (.inr ())) w } |
      s(.inl (.inr ()), w.1) ∉ pS.edges }).toFinset
    let w_zero : { w // T₁.graph.Adj (.inl (.inr ())) w } :=
      ⟨.inr (.inr (.inl ())), T.splitLeft_adj_z_zeroArrow hadj⟩
    have hzero_in : w_zero ∈ Sz := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; dsimp only [w_zero]
      rw [hpS_eq, SimpleGraph.Walk.edges_append, List.mem_append, not_or]
      refine ⟨?_, by simp⟩
      rw [SimpleGraph.Walk.edges_map, List.mem_map]
      rintro ⟨e0, _, heq⟩
      induction e0 with | h c₁ c₂ =>
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact T.baseToSplitHom_ne_new hadj 1 c₂ (.inl ()) h2
      · exact T.baseToSplitHom_ne_new hadj 1 c₁ (.inl ()) h1
    rw [← Finset.mul_prod_erase Sz (fun w ↦ T₁.adjDec w.2) hzero_in,
      T.splitLeft_adjDec_z_zeroArrow hadj]
    suffices h1 : (∏ w ∈ Sz.erase w_zero, T₁.adjDec w.2) = 1 by rw [h1, mul_one]
    refine Finset.prod_eq_one fun w hw ↦ ?_
    obtain ⟨hw_ne_zero, hw_Sz⟩ := Finset.mem_erase.mp hw
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw_Sz
    rcases (T.splitLeft_adj_z_left_iff hadj w.1).mp w.2 with hanc | ⟨⟨⟩ | k, hγ⟩
    · exact (hw_Sz (by rw [hanc, Sym2.eq_swap]; exact hanc_z)).elim
    · exact (hw_ne_zero (Subtype.ext hγ)).elim
    · exact (T₁.adjDec_congr rfl hγ w.2
        (T.splitLeft_adj_z_unitArrow hadj k)).trans (T.splitLeft_adjDec_z_unitArrow hadj k)
  have hB_end_mem : (.inr (.inr ()) : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) ∈ SB :=
    (Set.Finite.mem_toFinset _).mpr pB.end_mem_support
  have hB_end_bigQ : B₁.pathBigQ pB (.inr (.inr ())) = 1 := by
    rw [B₁.pathBigQ_end_eq_adjBigQ (B₁.uniquePath_isPath _ _) (SimpleGraph.Walk.not_nil_of_ne ha),
      B₁.adjBigQ_inr]
  rw [← Finset.mul_prod_erase SS (fun w ↦ T₁.pathBigQ pS w) hj_mem, hj_bigQ, one_mul,
    ← Finset.mul_prod_erase (SS.erase (.inr (.inr (.inr j)))) (fun w ↦ T₁.pathBigQ pS w) hz_mem,
    hz_bigQ, ← Finset.mul_prod_erase SB (fun w ↦ B₁.pathBigQ pB w) hB_end_mem,
    hB_end_bigQ, one_mul]
  congr 1; symm
  refine Finset.prod_bij
    (fun w _ ↦ T.baseToSplitHom hadj 1 w)
    (fun w hw ↦ by
      obtain ⟨hw_ne, hw_SB⟩ := Finset.mem_erase.mp hw
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw_SB
      rw [Finset.mem_erase, Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      refine ⟨fun heq ↦ hw_ne (T.baseToSplitHom_injective hadj 1
        (heq.trans (T.baseToSplitHom_new hadj 1).symm)),
        T.baseToSplitHom_ne_new hadj 1 w (.inr j), ?_⟩
      rw [hpS_eq, SimpleGraph.Walk.support_append, List.mem_append]
      exact Or.inl (SimpleGraph.Walk.support_map (T.baseToSplitHom hadj 1) pB ▸
        List.mem_map_of_mem hw_SB))
    (fun _ _ _ _ heq ↦ T.baseToSplitHom_injective hadj 1 heq)
    (fun w' hw' ↦ by
      obtain ⟨hw'_ne_z, hw2⟩ := Finset.mem_erase.mp hw'
      obtain ⟨hw'_ne_j, hw'_SS⟩ := Finset.mem_erase.mp hw2
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hpS_eq, SimpleGraph.Walk.support_append,
        List.mem_append] at hw'_SS
      have hw'_map : w' ∈ (pB.map (T.baseToSplitHom hadj 1)).support := by
        refine hw'_SS.resolve_right fun hm ↦ ?_
        change w' ∈ [.inr (.inr (.inr j))] at hm
        exact hw'_ne_j (List.mem_singleton.mp hm)
      obtain ⟨w, hw_mem, rfl⟩ :=
        List.mem_map.mp (SimpleGraph.Walk.support_map (T.baseToSplitHom hadj 1) pB ▸ hw'_map)
      exact ⟨w, Finset.mem_erase.mpr ⟨fun h ↦ hw'_ne_z (h ▸ rfl),
        (Set.Finite.mem_toFinset _).mpr hw_mem⟩, rfl⟩)
    (fun w hw ↦ by
      have hw_ne : w ≠ .inr (.inr ()) := (Finset.mem_erase.mp hw).1
      rw [← T.splitLeft_pathBigQ_base_of_ne_new hadj 1 a (.inr (.inr ())) hw_ne,
        T₁.pathBigQ_eq_prod_neighbors, T₁.pathBigQ_eq_prod_neighbors]
      refine Finset.prod_congr (Finset.ext fun z' ↦ ?_) (fun _ _ ↦ rfl)
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      have hp_edges : pS.edges = ((T₁.uniquePath (T.baseToSplitHom hadj 1 a)
          (T.baseToSplitHom hadj 1 (.inr (.inr ())))).edges) ++
          [s(.inl (.inr ()), .inr (.inr (.inr j)))] := by
        dsimp only [pS, T₁]
        rw [T.splitLeft_uniquePath_base_to_new hadj 1 a (.inr j), SimpleGraph.Walk.edges_append,
          SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, T.baseToSplitHom_new]
      rw [hp_edges, List.mem_append, List.mem_singleton, not_or]
      refine ⟨fun h1 ↦ ⟨h1, fun heq ↦ ?_⟩, fun h1 ↦ h1.1⟩
      rcases Sym2.eq_iff.mp heq with ⟨h_l, _⟩ | ⟨h_l, _⟩
      · exact hw_ne (T.baseToSplitHom_injective hadj 1
          (h_l.trans (T.baseToSplitHom_new hadj 1).symm))
      · exact T.baseToSplitHom_ne_new hadj 1 w (.inr j) h_l)

/-- Multiplicity preservation at every old `0`-cell in `T.splitLeft hadj`. -/
@[simp] theorem mult_splitLeft_liftCell (T : DecoratedTree V A) {x₁ x₂ x : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (hx : s(x₁, x₂) ∉ (T.uniquePath x₁ x).edges) :
    (T.splitLeft hadj).mult (T.splitLiftCell hadj x hx) = T.mult x := by
  classical
  let T₁ := T.splitLeft hadj
  have ha : T.liftCutCell x hx ≠ .inr (.inr ()) := T.liftCutCell_ne_new hx
  let B₀ := T.cutBranch hadj 0
  let B₁ := T.cutBranch hadj 1
  have hB₀_mult := T.cutBranch_mult_of_ne_new hadj 0 ha
  have hB₁_mult := T.cutBranch_mult_of_ne_new hadj 1 ha
  rw [T.cutCellToOrig_liftCutCell] at hB₀_mult hB₁_mult
  let US := (Set.toFinite { β : { β // T.splitLiftCell hadj x hx ≠ .inr β } |
    β.1 ∈ T₁.nonZeroArrows }).toFinset
  let US_old := US.filter (fun β ↦ ∃ α : T.CutArrow x₁ x₂, β.1 = .inl α)
  let US_new := US.filter (fun β ↦ ¬∃ α : T.CutArrow x₁ x₂, β.1 = .inl α)
  have hUS_part : US = US_old ∪ US_new := by
    ext β; simp only [Finset.mem_union, US_old, US_new, Finset.mem_filter]; tauto
  have hUS_disj : Disjoint US_old US_new :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hlift_ne : ∀ α : T.CutArrow x₁ x₂,
      T.liftCutCell x hx ≠ .inr (.inl α) ↔ T.splitLiftCell hadj x hx ≠ .inr (.inl α) := by
    intro α; rcases x with vx | αx
    · simp
    · exact ⟨fun h h' ↦ h (congrArg (Sum.inr ∘ Sum.inl) (Sum.inl.inj (Sum.inr.inj h'))),
        fun h h' ↦ h (congrArg (Sum.inr ∘ Sum.inl) (Sum.inl.inj (Sum.inr.inj h')))⟩
  have hne_orig_of : ∀ {α : T.CutArrow x₁ x₂}, T.liftCutCell x hx ≠ .inr (.inl α) →
      T.cutCellToOrig hadj (T.liftCutCell x hx) ≠ .inr α.1 := by
    intro α hne_a h
    rcases x with vx | αx
    · cases h
    · exact hne_a (congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (Sum.inr.inj h)))
  have hold_eq : (∑ β ∈ US_old, T₁.xVal (T.splitLiftCell hadj x hx) β.1 β.2) =
      B₀.mult (T.liftCutCell x hx) := by
    rw [B₀.mult_def]; symm
    refine Finset.sum_bij
      (fun β _ ↦ match β with
        | ⟨.inl α, hne_a⟩ => ⟨.inl α, (hlift_ne α).mp hne_a⟩
        | ⟨.inr (), _⟩ => ⟨.inr (.inl ()), T.splitLiftCell_ne_new hadj hx (.inl ())⟩)
      (fun β hβ ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, B₀.mem_nonZeroArrows] at hβ
        rcases β with ⟨α | ⟨⟩, hne_a⟩
        · rw [T.cutBranch_f_inl] at hβ
          rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, T₁.mem_nonZeroArrows]
          exact ⟨hβ, ⟨α, rfl⟩⟩
        · rw [T.cutBranch_f_inr] at hβ; exact (hβ rfl).elim)
      (fun β₁ hβ₁ β₂ hβ₂ heq ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, B₀.mem_nonZeroArrows] at hβ₁ hβ₂
        rcases β₁ with ⟨α₁ | ⟨⟩, _⟩
        · rcases β₂ with ⟨α₂ | ⟨⟩, _⟩
          · exact Subtype.ext (congrArg Sum.inl (Sum.inl.inj (Subtype.mk.inj heq)))
          · rw [T.cutBranch_f_inr] at hβ₂; exact (hβ₂ rfl).elim
        · rw [T.cutBranch_f_inr] at hβ₁; exact (hβ₁ rfl).elim)
      (fun β hβ ↦ by
        obtain ⟨hm, α, hα_eq⟩ := Finset.mem_filter.mp hβ
        rcases β with ⟨β_val, hne_sp⟩
        dsimp only at hα_eq; subst hα_eq
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, T₁.mem_nonZeroArrows,
          T.splitLeft_f_inl] at hm
        refine ⟨⟨.inl α, (hlift_ne α).mpr hne_sp⟩, ?_, rfl⟩
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, B₀.mem_nonZeroArrows, T.cutBranch_f_inl]
        exact hm)
      (fun β hβ ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, B₀.mem_nonZeroArrows] at hβ
        rcases β with ⟨α | ⟨⟩, hne_a⟩
        · have hne_sp : T.splitLiftCell hadj x hx ≠ .inr (.inl α) := (hlift_ne α).mp hne_a
          have hne_orig := hne_orig_of hne_a
          have hne_x : x ≠ .inr α.1 := by rwa [T.cutCellToOrig_liftCutCell] at hne_orig
          have h1 := T.cutBranch_xVal_inl_of_ne_new hadj 0 ha α hne_a hne_orig
          have h2 := T.xVal_splitLeft_old_inl hadj hx α hne_sp hne_x
          have h3 : T.xVal (T.cutCellToOrig hadj (T.liftCutCell x hx)) α.1 hne_orig =
              T.xVal x α.1 hne_x := by cases x <;> rfl
          exact h1.trans (h3.trans h2.symm)
        · rw [T.cutBranch_f_inr] at hβ; exact (hβ rfl).elim)
  have hB₁_diff : B₁.mult (T.liftCutCell x hx) - B₀.mult (T.liftCutCell x hx) =
      B₁.xVal (T.liftCutCell x hx) (.inr ()) ha := by
    let UB₁ := (Set.toFinite { β : { β : T.CutArrow x₁ x₂ ⊕ Unit // T.liftCutCell x hx ≠ .inr β } |
      β.1 ∈ B₁.nonZeroArrows }).toFinset
    let b₀ : { β : T.CutArrow x₁ x₂ ⊕ Unit // T.liftCutCell x hx ≠ .inr β } := ⟨.inr (), ha⟩
    have hb₀_in : b₀ ∈ UB₁ := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, B₁.mem_nonZeroArrows]
      dsimp only [b₀, B₁]; rw [T.cutBranch_f_inr]; decide
    rw [B₁.mult_def, ← Finset.add_sum_erase _ _ hb₀_in]
    suffices herase : (∑ β ∈ UB₁.erase b₀, B₁.xVal (T.liftCutCell x hx) β.1 β.2) =
        B₀.mult (T.liftCutCell x hx) by
      change (B₁.xVal (T.liftCutCell x hx) (.inr ()) ha +
        ∑ β ∈ UB₁.erase b₀, B₁.xVal (T.liftCutCell x hx) β.1 β.2) -
        B₀.mult (T.liftCutCell x hx) = _
      rw [herase]; ring
    rw [B₀.mult_def]
    refine Finset.sum_bij (fun β _ ↦ β)
      (fun β hβ ↦ by
        obtain ⟨hne_b₀, hm⟩ := Finset.mem_erase.mp hβ
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, B₁.mem_nonZeroArrows] at hm
        rcases β with ⟨α | ⟨⟩, hne_a⟩
        · rw [T.cutBranch_f_inl] at hm
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, B₀.mem_nonZeroArrows, T.cutBranch_f_inl]
          exact hm
        · exact (hne_b₀ rfl).elim)
      (fun _ _ _ _ h ↦ h)
      (fun β hβ ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, B₀.mem_nonZeroArrows] at hβ
        rcases β with ⟨α | ⟨⟩, hne_a⟩
        · rw [T.cutBranch_f_inl] at hβ
          refine ⟨⟨.inl α, hne_a⟩, Finset.mem_erase.mpr ⟨by simp [b₀], ?_⟩, rfl⟩
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, B₁.mem_nonZeroArrows, T.cutBranch_f_inl]
          exact hβ
        · rw [T.cutBranch_f_inr] at hβ; exact (hβ rfl).elim)
      (fun β hβ ↦ by
        obtain ⟨hne_b₀, _⟩ := Finset.mem_erase.mp hβ
        rcases β with ⟨α | ⟨⟩, hne_a⟩ <;> [skip; exact (hne_b₀ rfl).elim]
        have hne_orig := hne_orig_of hne_a
        exact (T.cutBranch_xVal_inl_of_ne_new hadj 1 ha α hne_a hne_orig).trans
          (T.cutBranch_xVal_inl_of_ne_new hadj 0 ha α hne_a hne_orig).symm)
  have hsum_new : (∑ β ∈ US_new, T₁.xVal (T.splitLiftCell hadj x hx) β.1 β.2) =
      (T.splitDegree hadj : ℤ) *
        (T.splitParamA1 hadj * B₁.xVal (T.liftCutCell x hx) (.inr ()) ha) := by
    have hbij : (∑ β ∈ US_new, T₁.xVal (T.splitLiftCell hadj x hx) β.1 β.2) =
        ∑ _j : Fin (T.splitDegree hadj),
          (T.splitParamA1 hadj * B₁.xVal (T.liftCutCell x hx) (.inr ()) ha) := by
      symm
      refine Finset.sum_bij
        (fun j _ ↦ ⟨.inr (.inr j), T.splitLiftCell_ne_new hadj hx (.inr j)⟩)
        (fun j _ ↦ by
          rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, T₁.mem_nonZeroArrows]
          exact ⟨by simp [T₁], by simp⟩)
        (fun _ _ _ _ heq ↦ Sum.inr.inj (Sum.inr.inj (Subtype.mk.inj heq)))
        (fun β hβ ↦ by
          obtain ⟨hm, hnot⟩ := Finset.mem_filter.mp hβ
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, T₁.mem_nonZeroArrows] at hm
          rcases β with ⟨α | (⟨⟩ | j), _⟩
          · exact (hnot ⟨α, rfl⟩).elim
          · exact (hm rfl).elim
          · exact ⟨j, Finset.mem_univ j, rfl⟩)
        (fun j _ ↦ by
          have heq := T.xVal_splitLeft_base_unitArrow hadj ha j
          have hlhs : (T.splitLeft hadj).xVal (T.baseToSplitHom hadj 1 (T.liftCutCell x hx))
              (.inr (.inr j)) (T.baseToSplitHom_ne_new hadj 1 (T.liftCutCell x hx) (.inr j)) =
              T₁.xVal (T.splitLiftCell hadj x hx) (.inr (.inr j))
                (T.splitLiftCell_ne_new hadj hx (.inr j)) := by cases x <;> rfl
          exact heq.symm.trans hlhs)
    rw [hbij, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [T₁.mult_def]
  change (∑ β ∈ US, T₁.xVal (T.splitLiftCell hadj x hx) β.1 β.2) = T.mult x
  rw [hUS_part, Finset.sum_union hUS_disj, hold_eq, hsum_new, ← mul_assoc,
    mul_comm (T.splitDegree hadj : ℤ), T.splitParamA1_mul_splitDegree hadj, ← hB₁_diff]
  change B₀.mult (T.liftCutCell x hx) +
    T.pVal x₁ s(x₁, x₂) * (B₁.mult (T.liftCutCell x hx) - B₀.mult (T.liftCutCell x hx)) = T.mult x
  rw [hB₀_mult, hB₁_mult]; ring

/-- Directional sum at $z_1$ along $\{z_1, v_1\}$ in `T.splitLeft hadj` equals `p(x₂, e)`. -/
@[simp] theorem splitLeft_pVal_z_anchor (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.splitLeft hadj).pVal (.inl (.inr ())) s(.inl (.inr ()), T.splitAnchor hadj) =
      T.pVal x₂ s(x₁, x₂) := by
  classical
  let T₁ := T.splitLeft hadj
  rw [T₁.pVal_def, T.pVal_symm_eq_sum_arrowDirCompl hadj]; symm
  refine Finset.sum_bij
    (fun α _ ↦ ⟨(.inl (⟨α.1, (T.mem_arrowDirCompl.mp α.2).2⟩ : T.CutArrow x₁ x₂) :
        T.CutArrow x₁ x₂ ⊕ (Unit ⊕ Fin (T.splitDegree hadj))), ?_⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.mk.inj (Sum.inl.inj (Subtype.mk.inj heq))))
    (fun β _ ↦ ?_)
    (fun α _ ↦ ?_)
  · obtain ⟨hα_nz, hα_not⟩ := T.mem_arrowDirCompl.mp α.2
    let a_sp : T.CutArrow x₁ x₂ := ⟨α.1, hα_not⟩
    rw [T₁.mem_arrowDir, T₁.mem_nonZeroArrows]
    refine ⟨T.mem_nonZeroArrows.mp hα_nz, ?_⟩
    have hcb : (T.cutBranch hadj 0).uniquePath (.inr (.inr ())) (.inr (.inl a_sp)) =
        .cons (T.cutBranch_adj_anchor_new hadj 0).symm
          ((T.cutBranch hadj 0).uniquePath (T.cutAnchor hadj) (.inr (.inl a_sp))) := by
      have hrev := congrArg SimpleGraph.Walk.reverse
        (T.cutBranch_uniquePath_new hadj 0 (a := .inr (.inl a_sp)) (by simp))
      simpa only [(T.cutBranch hadj 0).uniquePath_reverse, SimpleGraph.Walk.reverse_append,
        SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.reverse_nil, SimpleGraph.Walk.cons_append,
        SimpleGraph.Walk.nil_append] using hrev
    change s(.inl (.inr ()), T.splitAnchor hadj) ∈
      (T₁.uniquePath (T.baseToSplitHom hadj 0 (.inr (.inr ())))
        (T.baseToSplitHom hadj 0 (.inr (.inl a_sp)))).edges
    rw [T.splitLeft_uniquePath_base hadj 0 (.inr (.inr ())) (.inr (.inl a_sp)), hcb,
      SimpleGraph.Walk.edges_map, List.mem_map]
    refine ⟨s(.inr (.inr ()), T.cutAnchor hadj), ?_, ?_⟩
    · rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self
    · simp [T.baseToSplitHom_new hadj 0, T.baseToSplitHom_cutAnchor hadj 0]
  · obtain ⟨hβ_nz, hβ_edge⟩ := T₁.mem_arrowDir.mp β.2
    rcases β with ⟨α | (⟨⟩ | j), _⟩
    · rw [T₁.mem_nonZeroArrows, T.splitLeft_f_inl] at hβ_nz
      exact ⟨⟨α.1, T.mem_arrowDirCompl.mpr ⟨T.mem_nonZeroArrows.mpr hβ_nz, α.2⟩⟩,
        Finset.mem_attach _ _, rfl⟩
    · exact (T₁.mem_nonZeroArrows.mp hβ_nz rfl).elim
    · exfalso
      rw [T₁.uniquePath_adj (T.splitLeft_adj_z_unitArrow hadj j), SimpleGraph.Walk.edges_cons,
        SimpleGraph.Walk.edges_nil, List.mem_singleton] at hβ_edge
      rcases Sym2.eq_iff.mp hβ_edge with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact T.splitAnchor_ne_new hadj (.inr j) h2
      · exact Sum.inl_ne_inr h1
  · obtain ⟨_, hα_not⟩ := T.mem_arrowDirCompl.mp α.2
    let a_sp : T.CutArrow x₁ x₂ := ⟨α.1, hα_not⟩
    rw [T₁.xHatVal_eq_f_mul_pathQStar, T.xHatVal_eq_f_mul_pathQStar]
    change T.f α.1 * _ = T₁.f (.inl a_sp) *
      T₁.pathQStar (T₁.uniquePath (T.baseToSplitHom hadj 0 (.inr (.inr ())))
        (T.baseToSplitHom hadj 0 (.inr (.inl a_sp))))
    rw [T.splitLeft_f_inl, T.splitLeft_pathQStar_base hadj (.inr (.inr ())) (.inr (.inl a_sp)),
      T.cutCellToOrig_new, T.cutCellToOrig_inr_inl]

/-- For every edge `hadj`, `(z₁, v₁)` is a good pair of `T.splitLeft hadj`. -/
theorem isGoodPair_splitLeft (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.splitLeft hadj).IsGoodPair (.inr ()) (T.splitAnchor hadj) := by
  rw [isGoodPair_iff]
  refine ⟨T.splitLeft_adj_z_anchor hadj, ?_, ?_, ?_⟩
  · refine ⟨.inr (.inl ()), ⟨by rw [mem_zeroArrows, T.splitLeft_f_zeroArrow],
      (T.splitAnchor_ne_new hadj (.inl ())).symm, T.splitLeft_adj_z_zeroArrow hadj⟩,
      fun β ⟨hβ_zero, hβ_ne, hβ_adj⟩ ↦ ?_⟩
    rcases (T.splitLeft_adj_z_left_iff hadj (.inr β)).mp hβ_adj with hanc | ⟨⟨⟩ | j, hγ⟩
    · exact (hβ_ne hanc).elim
    · exact Sum.inr.inj hγ
    · exfalso
      have hf0 := (T.splitLeft hadj).mem_zeroArrows.mp hβ_zero
      rw [Sum.inr.inj hγ, T.splitLeft_f_unitArrow] at hf0; omega
  · intro w hw hw_v hw_zero
    have hw_ne_α₀ : w ≠ .inr (.inr (.inl ())) :=
      hw_zero (.inr (.inl ())) (by rw [mem_zeroArrows, T.splitLeft_f_zeroArrow])
        (T.splitAnchor_ne_new hadj (.inl ())).symm (T.splitLeft_adj_z_zeroArrow hadj)
    rcases (T.splitLeft_adj_z_left_iff hadj w).mp hw with hanc | ⟨⟨⟩ | j, hγ⟩
    · exact (hw_v hanc).elim
    · exact (hw_ne_α₀ hγ).elim
    · exact ⟨.inr (.inr j), hγ, T.splitLeft_f_unitArrow hadj j, fun _ ↦
        T.splitLeft_adjDec_z_unitArrow hadj j⟩
  · intro h_adj
    rw [show (T.splitLeft hadj).adjDec h_adj = T.splitParamX1 hadj from
      T.splitLeft_adjDec_z_anchor hadj, T.splitLeft_valency_z hadj, T.splitLeft_pVal_z_anchor hadj]
    push_cast; rw [add_sub_cancel_right, T.splitParamX1_mul_splitDegree hadj, neg_add_cancel]

/-- For every edge `hadj`, `(z₂, v₂)` is a good pair of `T.splitRight hadj`. -/
theorem isGoodPair_splitRight (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.splitRight hadj).IsGoodPair (.inr ()) (T.splitAnchor hadj.symm) :=
  T.isGoodPair_splitLeft hadj.symm

/-- Vanishing multiplicity $N_{z_1} = 0$ in `T.splitLeft hadj`. -/
@[simp] theorem mult_splitLeft_z (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : (T.splitLeft hadj).mult (.inl (.inr ())) = 0 :=
  (T.isGoodPair_splitLeft hadj).mult_eq_zero

/-- Vanishing multiplicity $N_{\alpha_{1,0}} = 0$ in `T.splitLeft hadj`. -/
@[simp] theorem mult_splitLeft_zeroArrow (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : (T.splitLeft hadj).mult (.inr (.inr (.inl ()))) = 0 :=
  (T.isGoodPair_splitLeft hadj).mult_inr_eq_zero_of_mem_zeroArrows
    (by rw [mem_zeroArrows, T.splitLeft_f_zeroArrow])
    (T.splitAnchor_ne_new hadj (.inl ())).symm (T.splitLeft_adj_z_zeroArrow hadj)

end SplitEdge

end DecoratedTree

end Papers.arxiv_2409_11559
