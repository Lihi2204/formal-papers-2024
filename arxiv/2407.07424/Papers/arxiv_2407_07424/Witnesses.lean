module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maidoun Mortada, Olivier Togni, "Further
   results and questions on S-packing coloring of subcubic graphs", arXiv:2407.07424,
   https://arxiv.org/abs/2407.07424, DOI: https://doi.org/10.1016/j.disc.2024.114376. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import Papers.arxiv_2407_07424.Defs
public import Papers.arxiv_2407_07424.OneSaturatedClaims13to15
import Mathlib.Tactic.FinCases

/-!
# Subdivision Link, Maximum Average Degree Bound, and Sharpness Witnesses for `arXiv:2407.07424`

This module formalizes under standard Lean axioms the subdivision packing-coloring link, the
maximum average degree lower bound, and all concrete saturation and non-colorability witnesses from
Maidoun Mortada and Olivier Togni, *Further Results and Questions on $S$-Packing Coloring of
Subcubic Graphs* (`arXiv:2407.07424`, *Discrete Mathematics*, 2025):

1. **Gastineau–Togni subdivision link (`arXiv:2407.07424`, Section 1, line 207)**:
   Every `(1, 1, 2, 2)`-packing colorable subcubic graph `G` has `(1, 2, 3, 4, 5)`-packing
   colorable subdivision `subdivisionGraph G`, whence
   `(subdivisionGraph G).packingChromaticNumber ≤ 5`
   (`isPackingColorable_subdivisionGraph_of_one_one_two_two`,
   `packingChromaticNumber_subdivisionGraph_le_five_of_one_one_two_two`).
2. **Subdivided triangular prism (`arXiv:2407.07424`, Section 1, line 213)**:
   `subdividedPrismGraph` is `(3, 0)`-saturated subcubic
   (`isHeavySaturatedSubcubic_subdividedPrismGraph_zero`), has average degree `22 / 8`
   (`averageDegree_subdividedPrismGraph`), and satisfies
   `30 / 11 < subdividedPrismGraph.maxAverageDegree`
   (`thirty_div_eleven_lt_maxAverageDegree_subdividedPrismGraph`).
3. **Figure 1 (`arXiv:2407.07424`, lines 161–205 & 536)**:
   `fig2LeftGraph` is `1`-saturated subcubic (`isSaturatedSubcubic_fig2LeftGraph_one`) and not
   `(1, 1, 4, 4)`-packing colorable (`not_isPackingColorable_fig2LeftGraph_1144`);
   `fig2RightGraph` is `(3, 2)`-saturated subcubic (`isHeavySaturatedSubcubic_fig2RightGraph_two`)
   and not `(1, 1, 3, 3)`-packing colorable (`not_isPackingColorable_fig2RightGraph_1133`).
4. **Figure 3 (`arXiv:2407.07424`, lines 425–445)**:
   `fig3Graph` is `1`-saturated subcubic (`isSaturatedSubcubic_fig3Graph_one`) and not
   `(1, 2, 2, 2)`-packing colorable (`not_isPackingColorable_fig3Graph_1222`).
5. **Figure 4 (`arXiv:2407.07424`, lines 476–528)**:
   `fig4LeftGraph` and `fig4RightGraph` are `(3, 0)`-saturated subcubic
   (`isHeavySaturatedSubcubic_fig4LeftGraph_zero`, `isHeavySaturatedSubcubic_fig4RightGraph_zero`),
   `(1, 2^4)`-packing colorable (`isPackingColorable_fig4LeftGraph_12222`,
   `isPackingColorable_fig4RightGraph_12222`), and not `(1, 2^3)`-packing colorable
   (`not_isPackingColorable_fig4LeftGraph_1222`, `not_isPackingColorable_fig4RightGraph_1222`).
6. **Table 1 `0`-saturated sharpness witnesses (`arXiv:2407.07424`, lines 232–236)**:
   `twoK3BridgeGraph` ($2K_3^*$) is `0`-saturated subcubic
   (`isSaturatedSubcubic_twoK3BridgeGraph_zero`) and not `(1, 1, 4)`-packing colorable
   (`not_isPackingColorable_twoK3BridgeGraph_114`);
   `subdivisionGraph (completeGraph (Fin 4))` ($S(K_4)$) is `0`-saturated subcubic
   (`isSaturatedSubcubic_subdivision_completeGraph_four_zero`) and not `(1, 2, 2)`-packing
   colorable (`not_isPackingColorable_subdivision_completeGraph_four_122`).
7. **Section 2 Claim 4(3) and Claim 2 sharpness witness (`arXiv:2407.07424`, lines 327 & 365)**:
   `claim14CexGraph` (`Fin 12`), with `claim14CexS = {1, 2, 5, 9}` and `claim14CexB = {3, 4}`,
   proves that a `3`-sib (`3`) of a `γ`-maximizing bad set can lie at distance `3` from a mid
   bad `3`-vertex (`0`), and that the `IsP12Vertex` hypothesis in `badSibling_adj_of_ne` is sharp
   (`errata_claim14_part3_counterexample`).
-/

public section

namespace Papers.arxiv_2407_07424

open scoped Finset
open SimpleGraph

/-! ### 1. Gastineau–Togni Subdivision Packing-Coloring Link -/

section SubdivisionLink

private lemma subdivisionGraph_edist_inl_le {V : Type*} (G : SimpleGraph V) (x y : V) :
    (subdivisionGraph G).edist (Sum.inl x) (Sum.inl y) ≤ 2 * G.edist x y := by
  by_cases hreach : G.Reachable x y
  · obtain ⟨p0⟩ := hreach
    suffices hwalk : ∀ {a b : V} (q : G.Walk a b),
        (subdivisionGraph G).edist (Sum.inl a) (Sum.inl b) ≤ 2 * q.length by
      have hne : G.edist x y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) p0.edist_le
      obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top hne
      rw [← hq]
      exact_mod_cast hwalk q
    intro a b q
    induction q with
    | nil => simp
    | @cons u w z huw r ih =>
      let e : G.edgeSet := ⟨s(u, w), huw⟩
      have h1 : (subdivisionGraph G).Adj (Sum.inl u) (Sum.inr e) := Sym2.mem_mk_left u w
      have h2 : (subdivisionGraph G).Adj (Sum.inr e) (Sum.inl w) := Sym2.mem_mk_right u w
      calc (subdivisionGraph G).edist (Sum.inl u) (Sum.inl z)
          ≤ (subdivisionGraph G).edist (Sum.inl u) (Sum.inl w) +
              (subdivisionGraph G).edist (Sum.inl w) (Sum.inl z) :=
            (subdivisionGraph G).edist_triangle
        _ ≤ 2 + 2 * (r.length : ℕ∞) := by
            refine add_le_add ?_ ih
            simpa using (Walk.cons h1 (Walk.cons h2 Walk.nil)).edist_le
        _ = 2 * ((Walk.cons huw r).length : ℕ∞) := by
            simp [Walk.length_cons, Nat.cast_add, mul_add, add_comm]
  · rw [edist_eq_top_of_not_reachable hreach]
    simp

private lemma two_mul_edist_le_subdivision_walk_length {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V ⊕ G.edgeSet} (p : (subdivisionGraph G).Walk a b) {x y : V},
      a = Sum.inl x → b = Sum.inl y → 2 * G.edist x y ≤ (p.length : ℕ∞)
  | _, _, Walk.nil, x, y, ha, hb => by
    have hxy : x = y := Sum.inl.inj (ha.symm.trans hb)
    subst hxy
    simp
  | _, _, Walk.cons h1 Walk.nil, x, y, ha, hb => by
    subst ha hb
    simp at h1
  | _, _, Walk.cons (v := Sum.inl _) h1 _, x, _, ha, _ => by
    subst ha
    simp at h1
  | _, _, Walk.cons (v := Sum.inr _) _ (Walk.cons (v := Sum.inr _) h2 _), _, _, _, _ => by
    simp at h2
  | _, _, Walk.cons (v := Sum.inr e) h1 (Walk.cons (v := Sum.inl x') h2 r), x, y, ha, hb => by
    subst ha
    have hxe : x ∈ e.1 := (subdivisionGraph_adj_inl_inr G x e).mp h1
    have hx'e : x' ∈ e.1 := (subdivisionGraph_adj_inr_inl G e x').mp h2
    have ih := two_mul_edist_le_subdivision_walk_length r rfl hb
    have hstep : G.edist x x' ≤ 1 := by
      by_cases hxx' : x = x'
      · subst hxx'; simp
      · obtain ⟨s, hs⟩ := e
        induction s using Sym2.ind with
        | _ u v =>
          simp only [Sym2.mem_iff] at hxe hx'e
          have hadj : G.Adj x x' := by
            rcases hxe with rfl | rfl <;> rcases hx'e with rfl | rfl
            · exact absurd rfl hxx'
            · exact hs
            · exact hs.symm
            · exact absurd rfl hxx'
          exact le_of_eq (edist_eq_one_iff_adj.mpr hadj)
    calc 2 * G.edist x y
        ≤ 2 * (G.edist x x' + G.edist x' y) :=
          mul_le_mul_of_nonneg_left G.edist_triangle (by decide)
      _ = 2 * G.edist x x' + 2 * G.edist x' y := mul_add 2 _ _
      _ ≤ 2 * (1 : ℕ∞) + (r.length : ℕ∞) :=
          add_le_add (mul_le_mul_of_nonneg_left hstep (by decide)) ih
      _ = ((Walk.cons h1 (Walk.cons h2 r)).length : ℕ∞) := by
          simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one, mul_one]
          rw [add_assoc, add_comm (2 : ℕ∞)]
          norm_num

private lemma subdivisionGraph_edist_inl_inl {V : Type*} (G : SimpleGraph V) (x y : V) :
    (subdivisionGraph G).edist (Sum.inl x) (Sum.inl y) = 2 * G.edist x y := by
  refine le_antisymm (subdivisionGraph_edist_inl_le G x y) ?_
  rw [(subdivisionGraph G).edist_eq_sInf]
  refine le_sInf (α := ℕ∞) ?_
  rintro d ⟨p, rfl⟩
  exact two_mul_edist_le_subdivision_walk_length p rfl rfl

private lemma subdiv_step_bound (k : Fin 4) {d : ℕ∞}
    (hd : (([1, 1, 2, 2][k.val] : ℕ) : ℕ∞) < d) :
    (([1, 2, 3, 4, 5][k.succ.val] : ℕ) : ℕ∞) < 2 * d := by
  fin_cases k
  · simp only [Fin.zero_eta, List.getElem_cons_zero, Nat.cast_one,
      Fin.succ_zero_eq_one, Fin.val_one, List.getElem_cons_succ, Nat.cast_ofNat] at hd ⊢
    have h2 : (2 : ℕ∞) ≤ d := Order.add_one_le_of_lt hd
    calc (2 : ℕ∞) < 2 * (2 : ℕ∞) := by decide
      _ ≤ 2 * d := mul_le_mul_of_nonneg_left h2 (by decide)
  · simp only [Fin.mk_one, List.getElem_cons_succ, List.getElem_cons_zero,
      Nat.cast_one, Fin.succ_one_eq_two, Fin.val_two, Nat.cast_ofNat] at hd ⊢
    have h2 : (2 : ℕ∞) ≤ d := Order.add_one_le_of_lt hd
    calc (3 : ℕ∞) < 2 * (2 : ℕ∞) := by decide
      _ ≤ 2 * d := mul_le_mul_of_nonneg_left h2 (by decide)
  · simp only [Fin.reduceFinMk, List.getElem_cons_succ, List.getElem_cons_zero,
      Nat.cast_ofNat] at hd ⊢
    have h3 : (3 : ℕ∞) ≤ d := Order.add_one_le_of_lt hd
    calc (4 : ℕ∞) < 2 * (3 : ℕ∞) := by decide
      _ ≤ 2 * d := mul_le_mul_of_nonneg_left h3 (by decide)
  · simp only [Fin.reduceFinMk, List.getElem_cons_succ, List.getElem_cons_zero,
      Nat.cast_ofNat] at hd ⊢
    have h3 : (3 : ℕ∞) ≤ d := Order.add_one_le_of_lt hd
    calc (5 : ℕ∞) < 2 * (3 : ℕ∞) := by decide
      _ ≤ 2 * d := mul_le_mul_of_nonneg_left h3 (by decide)

private theorem isPackingColorable_subdivisionGraph_of_one_one_two_two_general
    {V : Type*} {G : SimpleGraph V} (hcol : G.IsPackingColorable [1, 1, 2, 2]) :
    (subdivisionGraph G).IsPackingColorable [1, 2, 3, 4, 5] := by
  obtain ⟨c, hc⟩ := hcol
  rw [isPackingColoring_iff_edist] at hc
  let c' : V ⊕ G.edgeSet → Fin 5
    | Sum.inl v => (c v).succ
    | Sum.inr _ => 0
  refine ⟨c', isPackingColoring_iff_edist.mpr ?_⟩
  intro a b hab hceq
  cases a with
  | inr e₁ =>
    cases b with
    | inl y =>
      simp only [c'] at hceq
      exact False.elim (Fin.succ_ne_zero _ hceq.symm)
    | inr e₂ =>
      simp only [c']
      change (1 : ℕ∞) < (subdivisionGraph G).edist (Sum.inr e₁) (Sum.inr e₂)
      by_contra! hle
      rcases edist_le_one_iff_adj_or_eq.mp hle with hadj | heq
      · exact (subdivisionGraph_adj_inr_inr G e₁ e₂).mp hadj
      · exact hab heq
  | inl x =>
    cases b with
    | inr e₂ =>
      simp only [c'] at hceq
      exact False.elim (Fin.succ_ne_zero _ hceq)
    | inl y =>
      have hxy : x ≠ y := fun h ↦ hab (congrArg Sum.inl h)
      have hcx : c x = c y := Fin.succ_injective _ hceq
      have hgt := hc hxy hcx
      rw [subdivisionGraph_edist_inl_inl]
      simp only [c', Fin.getElem_fin] at hgt ⊢
      exact subdiv_step_bound (c x) hgt

/-- **Gastineau–Togni subdivision link** (`arXiv:2407.07424`, Section 1, line 207):
if a subcubic graph `G` is `(1, 1, 2, 2)`-packing colorable, then its subdivision
`subdivisionGraph G` is `(1, 2, 3, 4, 5)`-packing colorable. -/
theorem isPackingColorable_subdivisionGraph_of_one_one_two_two
    {V : Type*} {G : SimpleGraph V} :
    IsSubcubic G → G.IsPackingColorable [1, 1, 2, 2] →
      (subdivisionGraph G).IsPackingColorable [1, 2, 3, 4, 5] :=
  fun _ hcol ↦ isPackingColorable_subdivisionGraph_of_one_one_two_two_general hcol

/-- **Gastineau–Togni subdivision packing chromatic bound** (`arXiv:2407.07424`, Section 1,
line 207): if a subcubic graph `G` is `(1, 1, 2, 2)`-packing colorable, then
`(subdivisionGraph G).packingChromaticNumber ≤ 5`. -/
theorem packingChromaticNumber_subdivisionGraph_le_five_of_one_one_two_two
    {V : Type*} {G : SimpleGraph V} :
    IsSubcubic G → G.IsPackingColorable [1, 1, 2, 2] →
      (subdivisionGraph G).packingChromaticNumber ≤ 5 := by
  intro hsub hcol
  rw [show (5 : ℕ∞) = (5 : ℕ) from rfl, packingChromaticNumber_le_iff]
  exact isPackingColorable_subdivisionGraph_of_one_one_two_two hsub hcol

end SubdivisionLink

/-! ### 2. Computable Saturation, Distance, and Packing-Coloring Helpers -/

/-- Decidable adjacency for `subdividedPrismGraph`. -/
local instance instDecidableRelSubdividedPrism : DecidableRel subdividedPrismGraph.Adj :=
  instDecidableRelGraphOfEdges _

/-- Decidable adjacency for `fig2LeftGraph`. -/
local instance instDecidableRelFig2Left : DecidableRel fig2LeftGraph.Adj :=
  instDecidableRelGraphOfEdges _

/-- Decidable adjacency for `fig2RightGraph`. -/
local instance instDecidableRelFig2Right : DecidableRel fig2RightGraph.Adj :=
  instDecidableRelGraphOfEdges _

/-- Decidable adjacency for `fig3Graph`. -/
local instance instDecidableRelFig3 : DecidableRel fig3Graph.Adj :=
  instDecidableRelGraphOfEdges _

/-- Decidable adjacency for `fig4LeftGraph`. -/
local instance instDecidableRelFig4Left : DecidableRel fig4LeftGraph.Adj :=
  instDecidableRelGraphOfEdges _

/-- Decidable adjacency for `fig4RightGraph`. -/
local instance instDecidableRelFig4Right : DecidableRel fig4RightGraph.Adj :=
  instDecidableRelGraphOfEdges _

/-- Decidable adjacency for `twoK3BridgeGraph`. -/
local instance instDecidableRelTwoK3Bridge : DecidableRel twoK3BridgeGraph.Adj :=
  instDecidableRelGraphOfEdges _

section FiniteHelpers

private def isHeavyBool {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : Bool :=
  decide (G.degree v = 3 ∧ ∀ w : Fin n, G.Adj v w → G.degree w = 3)

private lemma isHeavyBool_eq_true_iff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v : Fin n} : isHeavyBool G v = true ↔ IsHeavyVertex G v := by
  simp [isHeavyBool, isHeavyVertex_def, isKVertex_iff_degree_eq]

private lemma isSaturatedSubcubic_fin_of_card_filter {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {i : ℕ} (hsub : ∀ v : Fin n, G.degree v ≤ 3)
    (hsat : ∀ v : Fin n, G.degree v = 3 →
      #(Finset.univ.filter fun w : Fin n ↦ G.Adj v w ∧ G.degree w = 3) ≤ i) :
    IsSaturatedSubcubic G i := by
  refine ⟨isSubcubic_iff_degree_le_three.mpr hsub, fun v hv ↦ ?_⟩
  rw [isKVertex_iff_degree_eq] at hv
  have heq : {w : Fin n | G.Adj v w ∧ IsKVertex G 3 w} =
      ((Finset.univ.filter fun w : Fin n ↦ G.Adj v w ∧ G.degree w = 3) : Set (Fin n)) := by
    ext w
    simp [isKVertex_iff_degree_eq]
  rw [heq, Set.ncard_coe_finset]
  exact hsat v hv

private lemma isHeavySaturatedSubcubic_fin_of_card_filter {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {i : ℕ} (hsub : ∀ v : Fin n, G.degree v ≤ 3)
    (hsat : ∀ v : Fin n, isHeavyBool G v = true →
      #(Finset.univ.filter fun w : Fin n ↦ G.Adj v w ∧ isHeavyBool G w = true) ≤ i) :
    IsHeavySaturatedSubcubic G i := by
  refine ⟨isSubcubic_iff_degree_le_three.mpr hsub, fun v hv ↦ ?_⟩
  have hv' : isHeavyBool G v = true := isHeavyBool_eq_true_iff.mpr hv
  have heq : {w : Fin n | G.Adj v w ∧ IsHeavyVertex G w} =
      ((Finset.univ.filter fun w : Fin n ↦ G.Adj v w ∧ isHeavyBool G w = true) :
        Set (Fin n)) := by
    ext w
    simp [isHeavyBool_eq_true_iff]
  rw [heq, Set.ncard_coe_finset]
  exact hsat v hv'

private lemma edist_le_one_of_eq_or_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : u = v ∨ G.Adj u v) : G.edist u v ≤ 1 := by
  rcases h with rfl | hadj
  · simp
  · exact le_of_eq (edist_eq_one_iff_adj.mpr hadj)

private lemma edist_le_three_of_chain {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : ∃ a b : V, (u = a ∨ G.Adj u a) ∧ (a = b ∨ G.Adj a b) ∧ (b = v ∨ G.Adj b v)) :
    G.edist u v ≤ 3 := by
  obtain ⟨a, b, hua, hab, hbv⟩ := h
  calc G.edist u v
      ≤ G.edist u a + G.edist a v := G.edist_triangle
    _ ≤ G.edist u a + (G.edist a b + G.edist b v) :=
        add_le_add_right G.edist_triangle (G.edist u a)
    _ ≤ 1 + (1 + 1) :=
        add_le_add (edist_le_one_of_eq_or_adj hua)
          (add_le_add (edist_le_one_of_eq_or_adj hab) (edist_le_one_of_eq_or_adj hbv))
    _ = 3 := by decide

private lemma edist_le_four_of_chain {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : ∃ a b c : V, (u = a ∨ G.Adj u a) ∧ (a = b ∨ G.Adj a b) ∧
      (b = c ∨ G.Adj b c) ∧ (c = v ∨ G.Adj c v)) :
    G.edist u v ≤ 4 := by
  obtain ⟨a, b, c, hua, hab, hbc, hcv⟩ := h
  calc G.edist u v
      ≤ G.edist u a + G.edist a v := G.edist_triangle
    _ ≤ G.edist u a + (G.edist a b + (G.edist b c + G.edist c v)) :=
        add_le_add_right
          ((G.edist_triangle (v := b)).trans
            (add_le_add_right G.edist_triangle (G.edist a b))) (G.edist u a)
    _ ≤ 1 + (1 + (1 + 1)) :=
        add_le_add (edist_le_one_of_eq_or_adj hua)
          (add_le_add (edist_le_one_of_eq_or_adj hab)
            (add_le_add (edist_le_one_of_eq_or_adj hbc) (edist_le_one_of_eq_or_adj hcv)))
    _ = 4 := by decide

private lemma one_lt_edist_of_not_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : (1 : ℕ∞) < G.edist u v := by
  by_contra! hle
  rcases edist_le_one_iff_adj_or_eq.mp hle with hadj | rfl
  · exact hnadj hadj
  · exact hne rfl

private lemma two_lt_edist_of_not_adj_not_common {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (hcom : ∀ w : V, ¬ (G.Adj u w ∧ G.Adj w v)) :
    (2 : ℕ∞) < G.edist u v := by
  by_contra! hle
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by decide) hle)
  rw [← hp] at hle
  have hlen : p.length ≤ 2 := Nat.cast_le.mp hle
  cases p with
  | nil => exact hne rfl
  | @cons _ w _ huw q =>
    cases q with
    | nil => exact hnadj huw
    | @cons _ z _ hwz r =>
      cases r with
      | nil => exact hcom w ⟨huw, hwz⟩
      | cons _ _ => simp at hlen

private lemma isPackingColorable_of_le2_table {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : List ℕ} (c : Fin n → Fin S.length)
    (h : ∀ u v : Fin n, u ≠ v → c u = c v →
      if S[c u] ≤ 1 then ¬ G.Adj u v
      else S[c u] ≤ 2 ∧ ¬ G.Adj u v ∧ ∀ w : Fin n, ¬ (G.Adj u w ∧ G.Adj w v)) :
    G.IsPackingColorable S := by
  refine ⟨c, isPackingColoring_iff_edist.mpr fun u v huv hcol ↦ ?_⟩
  have hc := h u v huv hcol
  split_ifs at hc with h1
  · interval_cases hval : S[c u]
    · by_contra! hle
      have h0 : G.edist u v = 0 := le_antisymm (by simpa using hle) bot_le
      have hle1 : G.edist u v ≤ 1 := h0 ▸ (zero_le : (0 : ℕ∞) ≤ 1)
      rcases edist_le_one_iff_adj_or_eq.mp hle1 with hadj | rfl
      · rw [edist_eq_one_iff_adj.mpr hadj] at h0
        exact absurd h0 (by decide)
      · exact huv rfl
    · exact one_lt_edist_of_not_adj huv hc
  · obtain ⟨h2, hnadj, hcom⟩ := hc
    have heq2 : S[c u] = 2 := by omega
    rw [heq2]
    exact two_lt_edist_of_not_adj_not_common huv hnadj hcom

private def conflict1222 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) (k : Fin 4) : Bool :=
  if k == 0 then decide (G.Adj u v)
  else decide (G.Adj u v ∨ ∃ w : Fin n, G.Adj u w ∧ G.Adj w v)

private def noConflictWithPrev {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : ℕ) (hv : v < n) (k : Fin 4) : ℕ → List (Fin 4) → Bool
  | _, [] => true
  | u, k' :: rest =>
    if hu : u < n then
      if k == k' && conflict1222 G ⟨v, hv⟩ ⟨u, hu⟩ k then false
      else noConflictWithPrev G v hv k (u - 1) rest
    else false

private def hasValid1222Ext {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ℕ → ℕ → List (Fin 4) → Bool
  | 0, _, _ => true
  | rem + 1, v, acc =>
    if hv : v < n then
      let tryColor (k : Fin 4) : Bool :=
        noConflictWithPrev G v hv k (v - 1) acc &&
          hasValid1222Ext G rem (v + 1) (k :: acc)
      tryColor 0 || tryColor 1 || tryColor 2 || tryColor 3
    else false

private def revPrefix1222 {n : ℕ} (c : Fin n → Fin 4) : (m : ℕ) → m ≤ n → List (Fin 4)
  | 0, _ => []
  | m + 1, hm => c ⟨m, hm⟩ :: revPrefix1222 c m (Nat.le_of_lt hm)

private lemma conflict1222_eq_false_of_lt {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v : Fin n} (k : Fin 4)
    (hgt : (([1, 2, 2, 2][k.val] : ℕ) : ℕ∞) < G.edist u v) :
    conflict1222 G u v k = false := by
  fin_cases k
  · simp only [List.getElem_cons_zero, Nat.cast_one] at hgt
    change decide (G.Adj u v) = false
    rw [decide_eq_false_iff_not]
    intro hadj
    rw [edist_eq_one_iff_adj.mpr hadj] at hgt
    exact lt_irrefl 1 hgt
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.cast_ofNat] at hgt
    change decide (G.Adj u v ∨ ∃ w : Fin n, G.Adj u w ∧ G.Adj w v) = false
    rw [decide_eq_false_iff_not]
    rintro (hadj | ⟨w, huw, hwv⟩)
    · rw [edist_eq_one_iff_adj.mpr hadj] at hgt
      exact (by decide : ¬ ((2 : ℕ∞) < 1)) hgt
    · have hle : G.edist u v ≤ 2 := by
        simpa using (Walk.cons huw (Walk.cons hwv Walk.nil)).edist_le
      exact not_lt_of_ge hle hgt
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.cast_ofNat] at hgt
    change decide (G.Adj u v ∨ ∃ w : Fin n, G.Adj u w ∧ G.Adj w v) = false
    rw [decide_eq_false_iff_not]
    rintro (hadj | ⟨w, huw, hwv⟩)
    · rw [edist_eq_one_iff_adj.mpr hadj] at hgt
      exact (by decide : ¬ ((2 : ℕ∞) < 1)) hgt
    · have hle : G.edist u v ≤ 2 := by
        simpa using (Walk.cons huw (Walk.cons hwv Walk.nil)).edist_le
      exact not_lt_of_ge hle hgt
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.cast_ofNat] at hgt
    change decide (G.Adj u v ∨ ∃ w : Fin n, G.Adj u w ∧ G.Adj w v) = false
    rw [decide_eq_false_iff_not]
    rintro (hadj | ⟨w, huw, hwv⟩)
    · rw [edist_eq_one_iff_adj.mpr hadj] at hgt
      exact (by decide : ¬ ((2 : ℕ∞) < 1)) hgt
    · have hle : G.edist u v ≤ 2 := by
        simpa using (Walk.cons huw (Walk.cons hwv Walk.nil)).edist_le
      exact not_lt_of_ge hle hgt

private lemma conflict1222_eq_false {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {c : Fin n → Fin 4} (hc : G.IsPackingColoring [1, 2, 2, 2] c)
    {u v : Fin n} (huv : u ≠ v) (hcol : c u = c v) :
    conflict1222 G u v (c u) = false :=
  conflict1222_eq_false_of_lt (c u) (isPackingColoring_iff_edist.mp hc huv hcol)

private lemma noConflictWithPrev_revPrefix {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {c : Fin n → Fin 4} (hc : G.IsPackingColoring [1, 2, 2, 2] c)
    (v : ℕ) (hv : v < n) :
    ∀ (m : ℕ) (hm : m ≤ v),
      noConflictWithPrev G v hv (c ⟨v, hv⟩) (m - 1) (revPrefix1222 c m (by omega)) = true
  | 0, _ => by simp [revPrefix1222, noConflictWithPrev]
  | m + 1, hm => by
    simp only [revPrefix1222, Nat.add_sub_cancel, noConflictWithPrev]
    have hmn : m < n := by omega
    rw [dite_eq_left hmn]
    have hnot : (c ⟨v, hv⟩ == c ⟨m, hmn⟩ &&
        conflict1222 G ⟨v, hv⟩ ⟨m, hmn⟩ (c ⟨v, hv⟩)) = false := by
      cases hbeq : c ⟨v, hv⟩ == c ⟨m, hmn⟩
      · simp
      · have hcol : c ⟨v, hv⟩ = c ⟨m, hmn⟩ := beq_iff_eq.mp hbeq
        have hne : (⟨v, hv⟩ : Fin n) ≠ ⟨m, hmn⟩ := by
          intro heq
          have : v = m := congrArg Fin.val heq
          omega
        simp [conflict1222_eq_false hc hne hcol]
    simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    exact noConflictWithPrev_revPrefix hc v hv m (by omega)

private lemma hasValid1222Ext_revPrefix {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {c : Fin n → Fin 4} (hc : G.IsPackingColoring [1, 2, 2, 2] c) :
    ∀ (rem v : ℕ) (hvr : v + rem = n),
      hasValid1222Ext G rem v (revPrefix1222 c v (by omega)) = true
  | 0, v, _ => by simp [hasValid1222Ext]
  | rem + 1, v, hvr => by
    have hv : v < n := by omega
    simp only [hasValid1222Ext]
    rw [dite_eq_left hv]
    have hstep : (noConflictWithPrev G v hv (c ⟨v, hv⟩) (v - 1)
          (revPrefix1222 c v (by omega)) &&
        hasValid1222Ext G rem (v + 1) (c ⟨v, hv⟩ :: revPrefix1222 c v (by omega))) = true := by
      rw [Bool.and_eq_true]
      refine ⟨noConflictWithPrev_revPrefix hc v hv v (le_refl v), ?_⟩
      change hasValid1222Ext G rem (v + 1) (revPrefix1222 c (v + 1) (by omega)) = true
      exact hasValid1222Ext_revPrefix hc rem (v + 1) (by omega)
    generalize hk : c ⟨v, hv⟩ = k
    rw [hk] at hstep
    fin_cases k <;> simp_all

private lemma not_isPackingColorable_1222_of_search {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hsearch : hasValid1222Ext G n 0 [] = false) :
    ¬ G.IsPackingColorable [1, 2, 2, 2] := by
  rintro ⟨c, hc⟩
  have htrue : hasValid1222Ext G n 0 [] = true := by
    simpa [revPrefix1222] using hasValid1222Ext_revPrefix hc n 0 (zero_add n)
  rw [hsearch] at htrue
  exact Bool.false_ne_true htrue

end FiniteHelpers

/-! ### 3. Subdivided Triangular Prism (`arXiv:2407.07424`, Section 1, line 213) -/

section SubdividedPrism

/-- `subdividedPrismGraph` is `(3, 0)`-saturated subcubic (`arXiv:2407.07424`, Section 1,
line 213). -/
theorem isHeavySaturatedSubcubic_subdividedPrismGraph_zero :
    IsHeavySaturatedSubcubic subdividedPrismGraph 0 :=
  isHeavySaturatedSubcubic_fin_of_card_filter (by decide) (by decide)

/-- `subdividedPrismGraph` has average degree `22 / 8` (`arXiv:2407.07424`, Section 1,
line 213). -/
theorem averageDegree_subdividedPrismGraph :
    subdividedPrismGraph.averageDegree = 22 / 8 := by
  rw [averageDegree_def]
  have hedges : #subdividedPrismGraph.edgeFinset = 11 := by decide
  rw [hedges, Fintype.card_fin]
  norm_num

/-- `subdividedPrismGraph` has maximum average degree strictly exceeding `30 / 11`
(`arXiv:2407.07424`, Section 1, line 213). -/
theorem thirty_div_eleven_lt_maxAverageDegree_subdividedPrismGraph :
    (30 : ℝ) / 11 < subdividedPrismGraph.maxAverageDegree := by
  have havg : (30 : ℝ) / 11 < subdividedPrismGraph.averageDegree := by
    rw [averageDegree_subdividedPrismGraph]
    norm_num
  exact lt_of_lt_of_le havg subdividedPrismGraph.averageDegree_le_maxAverageDegree

end SubdividedPrism

/-! ### 4. Figure 1 (`arXiv:2407.07424`, lines 161–205 & 536) -/

section Figure1

/-- `fig2LeftGraph` is `1`-saturated subcubic (`arXiv:2407.07424`, Figure 1). -/
theorem isSaturatedSubcubic_fig2LeftGraph_one :
    IsSaturatedSubcubic fig2LeftGraph 1 :=
  isSaturatedSubcubic_fin_of_card_filter (by decide) (by decide)

private lemma fig2LeftGraph_edist_le_four_on_triangles :
    ∀ u ∈ ({0, 2, 3, 4, 6, 7, 8, 10, 11} : Finset (Fin 12)),
      ∀ v ∈ ({0, 2, 3, 4, 6, 7, 8, 10, 11} : Finset (Fin 12)),
        fig2LeftGraph.edist u v ≤ 4 := by
  intro u hu v hv
  refine edist_le_four_of_chain ?_
  revert u hu v hv
  decide

private lemma one_le_getElem_1144 (k : Fin 4) : 1 ≤ [1, 1, 4, 4][k.val] := by
  fin_cases k <;> decide

private lemma four_eq_getElem_1144 (k : Fin 4) (hk : 2 ≤ k.val) : [1, 1, 4, 4][k.val] = 4 := by
  fin_cases k <;> simp at hk <;> decide

private lemma one_le_getElem_1133 (k : Fin 4) : 1 ≤ [1, 1, 3, 3][k.val] := by
  fin_cases k <;> decide

private lemma three_eq_getElem_1133 (k : Fin 4) (hk : 2 ≤ k.val) : [1, 1, 3, 3][k.val] = 3 := by
  fin_cases k <;> simp at hk <;> decide

private lemma exists_ge_two_in_triangle_four {V : Type*} {G : SimpleGraph V}
    {c : V → Fin 4} (hc : G.IsPackingColoring [1, 1, 4, 4] c)
    {a b d : V} (hab : G.Adj a b) (hbd : G.Adj b d) (hda : G.Adj d a) :
    ∃ x : V, (x = a ∨ x = b ∨ x = d) ∧ 2 ≤ (c x).val := by
  have hdist := isPackingColoring_iff_edist.mp hc
  have hne_ab : (c a).val ≠ (c b).val := fun hval ↦ by
    have hgt := hdist hab.ne (Fin.ext hval)
    rw [Fin.getElem_fin, edist_eq_one_iff_adj.mpr hab] at hgt
    have h1 : (1 : ℕ∞) ≤ ([1, 1, 4, 4][(c a).val] : ℕ) :=
      Nat.cast_le.mpr (one_le_getElem_1144 (c a))
    exact not_lt_of_ge h1 hgt
  have hne_bd : (c b).val ≠ (c d).val := fun hval ↦ by
    have hgt := hdist hbd.ne (Fin.ext hval)
    rw [Fin.getElem_fin, edist_eq_one_iff_adj.mpr hbd] at hgt
    have h1 : (1 : ℕ∞) ≤ ([1, 1, 4, 4][(c b).val] : ℕ) :=
      Nat.cast_le.mpr (one_le_getElem_1144 (c b))
    exact not_lt_of_ge h1 hgt
  have hne_da : (c d).val ≠ (c a).val := fun hval ↦ by
    have hgt := hdist hda.ne (Fin.ext hval)
    rw [Fin.getElem_fin, edist_eq_one_iff_adj.mpr hda] at hgt
    have h1 : (1 : ℕ∞) ≤ ([1, 1, 4, 4][(c d).val] : ℕ) :=
      Nat.cast_le.mpr (one_le_getElem_1144 (c d))
    exact not_lt_of_ge h1 hgt
  by_cases ha : 2 ≤ (c a).val
  · exact ⟨a, Or.inl rfl, ha⟩
  · by_cases hb : 2 ≤ (c b).val
    · exact ⟨b, Or.inr (Or.inl rfl), hb⟩
    · by_cases hd : 2 ≤ (c d).val
      · exact ⟨d, Or.inr (Or.inr rfl), hd⟩
      · omega

/-- `fig2LeftGraph` is not `(1, 1, 4, 4)`-packing colorable (`arXiv:2407.07424`, Figure 1, and
Section 4, line 536). -/
theorem not_isPackingColorable_fig2LeftGraph_1144 :
    ¬ fig2LeftGraph.IsPackingColorable [1, 1, 4, 4] := by
  rintro ⟨c, hc⟩
  obtain ⟨x₀, hx₀, hcx₀⟩ := exists_ge_two_in_triangle_four hc
    (by decide : fig2LeftGraph.Adj 10 11)
    (by decide : fig2LeftGraph.Adj 11 0)
    (by decide : fig2LeftGraph.Adj 0 10)
  obtain ⟨x₁, hx₁, hcx₁⟩ := exists_ge_two_in_triangle_four hc
    (by decide : fig2LeftGraph.Adj 2 3)
    (by decide : fig2LeftGraph.Adj 3 4)
    (by decide : fig2LeftGraph.Adj 4 2)
  obtain ⟨x₂, hx₂, hcx₂⟩ := exists_ge_two_in_triangle_four hc
    (by decide : fig2LeftGraph.Adj 6 7)
    (by decide : fig2LeftGraph.Adj 7 8)
    (by decide : fig2LeftGraph.Adj 8 6)
  have hx₀' : x₀ ∈ ({0, 2, 3, 4, 6, 7, 8, 10, 11} : Finset (Fin 12)) := by
    rcases hx₀ with rfl | rfl | rfl <;> decide
  have hx₁' : x₁ ∈ ({0, 2, 3, 4, 6, 7, 8, 10, 11} : Finset (Fin 12)) := by
    rcases hx₁ with rfl | rfl | rfl <;> decide
  have hx₂' : x₂ ∈ ({0, 2, 3, 4, 6, 7, 8, 10, 11} : Finset (Fin 12)) := by
    rcases hx₂ with rfl | rfl | rfl <;> decide
  have hdist := isPackingColoring_iff_edist.mp hc
  have hno_eq : ∀ u ∈ ({0, 2, 3, 4, 6, 7, 8, 10, 11} : Finset (Fin 12)),
      ∀ v ∈ ({0, 2, 3, 4, 6, 7, 8, 10, 11} : Finset (Fin 12)),
      u ≠ v → 2 ≤ (c u).val → (c u).val ≠ (c v).val := by
    intro u hu v hv huv hcu hval
    have hgt := hdist huv (Fin.ext hval)
    rw [Fin.getElem_fin] at hgt
    have hle := fig2LeftGraph_edist_le_four_on_triangles u hu v hv
    have h4 : (([1, 1, 4, 4][(c u).val] : ℕ) : ℕ∞) = 4 :=
      congrArg Nat.cast (four_eq_getElem_1144 (c u) hcu)
    rw [h4] at hgt
    exact not_lt_of_ge hle hgt
  have hne01 : x₀ ≠ x₁ := by
    rcases hx₀ with rfl | rfl | rfl <;> rcases hx₁ with rfl | rfl | rfl <;> decide
  have hne02 : x₀ ≠ x₂ := by
    rcases hx₀ with rfl | rfl | rfl <;> rcases hx₂ with rfl | rfl | rfl <;> decide
  have hne12 : x₁ ≠ x₂ := by
    rcases hx₁ with rfl | rfl | rfl <;> rcases hx₂ with rfl | rfl | rfl <;> decide
  have hc01 := hno_eq x₀ hx₀' x₁ hx₁' hne01 hcx₀
  have hc02 := hno_eq x₀ hx₀' x₂ hx₂' hne02 hcx₀
  have hc12 := hno_eq x₁ hx₁' x₂ hx₂' hne12 hcx₁
  have hlt0 : (c x₀).val < 4 := (c x₀).isLt
  have hlt1 : (c x₁).val < 4 := (c x₁).isLt
  have hlt2 : (c x₂).val < 4 := (c x₂).isLt
  omega

/-- `fig2RightGraph` is `(3, 2)`-saturated subcubic (`arXiv:2407.07424`, Figure 1). -/
theorem isHeavySaturatedSubcubic_fig2RightGraph_two :
    IsHeavySaturatedSubcubic fig2RightGraph 2 :=
  isHeavySaturatedSubcubic_fin_of_card_filter (by decide) (by decide)

private lemma fig2RightGraph_edist_le_three_on_triangles :
    ∀ u ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 12)),
      ∀ v ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 12)),
        fig2RightGraph.edist u v ≤ 3 := by
  intro u hu v hv
  refine edist_le_three_of_chain ?_
  revert u hu v hv
  decide

private lemma exists_ge_two_in_triangle_three_four {V : Type*} {G : SimpleGraph V}
    {c : V → Fin 4} (hc : G.IsPackingColoring [1, 1, 3, 3] c)
    {a b d : V} (hab : G.Adj a b) (hbd : G.Adj b d) (hda : G.Adj d a) :
    ∃ x : V, (x = a ∨ x = b ∨ x = d) ∧ 2 ≤ (c x).val := by
  have hdist := isPackingColoring_iff_edist.mp hc
  have hne_ab : (c a).val ≠ (c b).val := fun hval ↦ by
    have hgt := hdist hab.ne (Fin.ext hval)
    rw [Fin.getElem_fin, edist_eq_one_iff_adj.mpr hab] at hgt
    have h1 : (1 : ℕ∞) ≤ ([1, 1, 3, 3][(c a).val] : ℕ) :=
      Nat.cast_le.mpr (one_le_getElem_1133 (c a))
    exact not_lt_of_ge h1 hgt
  have hne_bd : (c b).val ≠ (c d).val := fun hval ↦ by
    have hgt := hdist hbd.ne (Fin.ext hval)
    rw [Fin.getElem_fin, edist_eq_one_iff_adj.mpr hbd] at hgt
    have h1 : (1 : ℕ∞) ≤ ([1, 1, 3, 3][(c b).val] : ℕ) :=
      Nat.cast_le.mpr (one_le_getElem_1133 (c b))
    exact not_lt_of_ge h1 hgt
  have hne_da : (c d).val ≠ (c a).val := fun hval ↦ by
    have hgt := hdist hda.ne (Fin.ext hval)
    rw [Fin.getElem_fin, edist_eq_one_iff_adj.mpr hda] at hgt
    have h1 : (1 : ℕ∞) ≤ ([1, 1, 3, 3][(c d).val] : ℕ) :=
      Nat.cast_le.mpr (one_le_getElem_1133 (c d))
    exact not_lt_of_ge h1 hgt
  by_cases ha : 2 ≤ (c a).val
  · exact ⟨a, Or.inl rfl, ha⟩
  · by_cases hb : 2 ≤ (c b).val
    · exact ⟨b, Or.inr (Or.inl rfl), hb⟩
    · by_cases hd : 2 ≤ (c d).val
      · exact ⟨d, Or.inr (Or.inr rfl), hd⟩
      · omega

/-- `fig2RightGraph` is not `(1, 1, 3, 3)`-packing colorable (`arXiv:2407.07424`, Figure 1). -/
theorem not_isPackingColorable_fig2RightGraph_1133 :
    ¬ fig2RightGraph.IsPackingColorable [1, 1, 3, 3] := by
  rintro ⟨c, hc⟩
  obtain ⟨x₀, hx₀, hcx₀⟩ := exists_ge_two_in_triangle_three_four hc
    (by decide : fig2RightGraph.Adj 0 1)
    (by decide : fig2RightGraph.Adj 1 2)
    (by decide : fig2RightGraph.Adj 2 0)
  obtain ⟨x₁, hx₁, hcx₁⟩ := exists_ge_two_in_triangle_three_four hc
    (by decide : fig2RightGraph.Adj 3 4)
    (by decide : fig2RightGraph.Adj 4 5)
    (by decide : fig2RightGraph.Adj 5 3)
  obtain ⟨x₂, hx₂, hcx₂⟩ := exists_ge_two_in_triangle_three_four hc
    (by decide : fig2RightGraph.Adj 6 7)
    (by decide : fig2RightGraph.Adj 7 8)
    (by decide : fig2RightGraph.Adj 8 6)
  have hx₀' : x₀ ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 12)) := by
    rcases hx₀ with rfl | rfl | rfl <;> decide
  have hx₁' : x₁ ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 12)) := by
    rcases hx₁ with rfl | rfl | rfl <;> decide
  have hx₂' : x₂ ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 12)) := by
    rcases hx₂ with rfl | rfl | rfl <;> decide
  have hdist := isPackingColoring_iff_edist.mp hc
  have hno_eq : ∀ u ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 12)),
      ∀ v ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 12)),
      u ≠ v → 2 ≤ (c u).val → (c u).val ≠ (c v).val := by
    intro u hu v hv huv hcu hval
    have hgt := hdist huv (Fin.ext hval)
    rw [Fin.getElem_fin] at hgt
    have hle := fig2RightGraph_edist_le_three_on_triangles u hu v hv
    have h3 : (([1, 1, 3, 3][(c u).val] : ℕ) : ℕ∞) = 3 :=
      congrArg Nat.cast (three_eq_getElem_1133 (c u) hcu)
    rw [h3] at hgt
    exact not_lt_of_ge hle hgt
  have hne01 : x₀ ≠ x₁ := by
    rcases hx₀ with rfl | rfl | rfl <;> rcases hx₁ with rfl | rfl | rfl <;> decide
  have hne02 : x₀ ≠ x₂ := by
    rcases hx₀ with rfl | rfl | rfl <;> rcases hx₂ with rfl | rfl | rfl <;> decide
  have hne12 : x₁ ≠ x₂ := by
    rcases hx₁ with rfl | rfl | rfl <;> rcases hx₂ with rfl | rfl | rfl <;> decide
  have hc01 := hno_eq x₀ hx₀' x₁ hx₁' hne01 hcx₀
  have hc02 := hno_eq x₀ hx₀' x₂ hx₂' hne02 hcx₀
  have hc12 := hno_eq x₁ hx₁' x₂ hx₂' hne12 hcx₁
  have hlt0 : (c x₀).val < 4 := (c x₀).isLt
  have hlt1 : (c x₁).val < 4 := (c x₁).isLt
  have hlt2 : (c x₂).val < 4 := (c x₂).isLt
  omega

end Figure1

/-! ### 5. Figure 3 (`arXiv:2407.07424`, Section 2) -/

section Figure3

/-- `fig3Graph` is `1`-saturated subcubic (`arXiv:2407.07424`, Figure 3). -/
theorem isSaturatedSubcubic_fig3Graph_one :
    IsSaturatedSubcubic fig3Graph 1 :=
  isSaturatedSubcubic_fin_of_card_filter (by decide) (by decide)

/-- `fig3Graph` is not `(1, 2, 2, 2)`-packing colorable (`arXiv:2407.07424`, Figure 3). -/
theorem not_isPackingColorable_fig3Graph_1222 :
    ¬ fig3Graph.IsPackingColorable [1, 2, 2, 2] :=
  not_isPackingColorable_1222_of_search (by decide)

end Figure3

/-! ### 6. Figure 4 (`arXiv:2407.07424`, Section 3) -/

section Figure4

/-- `fig4LeftGraph` is `(3, 0)`-saturated subcubic (`arXiv:2407.07424`, Figure 4). -/
theorem isHeavySaturatedSubcubic_fig4LeftGraph_zero :
    IsHeavySaturatedSubcubic fig4LeftGraph 0 :=
  isHeavySaturatedSubcubic_fin_of_card_filter (by decide) (by decide)

/-- `fig4LeftGraph` is `(1, 2^4)`-packing colorable (`arXiv:2407.07424`, Figure 4). -/
theorem isPackingColorable_fig4LeftGraph_12222 :
    fig4LeftGraph.IsPackingColorable [1, 2, 2, 2, 2] :=
  isPackingColorable_of_le2_table ![0, 1, 0, 2, 0, 3, 4, 4, 4] (by decide)

/-- `fig4LeftGraph` is not `(1, 2^3)`-packing colorable (`arXiv:2407.07424`, Figure 4, line 527). -/
theorem not_isPackingColorable_fig4LeftGraph_1222 :
    ¬ fig4LeftGraph.IsPackingColorable [1, 2, 2, 2] :=
  not_isPackingColorable_1222_of_search (by decide)

/-- `fig4RightGraph` is `(3, 0)`-saturated subcubic (`arXiv:2407.07424`, Figure 4). -/
theorem isHeavySaturatedSubcubic_fig4RightGraph_zero :
    IsHeavySaturatedSubcubic fig4RightGraph 0 :=
  isHeavySaturatedSubcubic_fin_of_card_filter (by decide) (by decide)

/-- `fig4RightGraph` is `(1, 2^4)`-packing colorable (`arXiv:2407.07424`, Figure 4). -/
theorem isPackingColorable_fig4RightGraph_12222 :
    fig4RightGraph.IsPackingColorable [1, 2, 2, 2, 2] :=
  isPackingColorable_of_le2_table ![0, 2, 0, 3, 4, 0, 1, 2, 3, 4, 0, 1, 1] (by decide)

/-- `fig4RightGraph` is not `(1, 2^3)`-packing colorable (`arXiv:2407.07424`, Figure 4, line
527). -/
theorem not_isPackingColorable_fig4RightGraph_1222 :
    ¬ fig4RightGraph.IsPackingColorable [1, 2, 2, 2] :=
  not_isPackingColorable_1222_of_search (by decide)

end Figure4

/-! ### 7. Table 1 `0`-Saturated Sharpness Witnesses (`arXiv:2407.07424`, lines 232–236) -/

section Table1Witnesses

/-- `twoK3BridgeGraph` ($2K_3^*$) is `0`-saturated subcubic (`arXiv:2407.07424`, Table 1). -/
theorem isSaturatedSubcubic_twoK3BridgeGraph_zero :
    IsSaturatedSubcubic twoK3BridgeGraph 0 :=
  isSaturatedSubcubic_fin_of_card_filter (by decide) (by decide)

private lemma twoK3BridgeGraph_edist_le_four_between_triangles :
    ∀ u ∈ ({0, 1, 2} : Finset (Fin 7)),
      ∀ v ∈ ({4, 5, 6} : Finset (Fin 7)),
        twoK3BridgeGraph.edist u v ≤ 4 := by
  intro u hu v hv
  refine edist_le_four_of_chain ?_
  revert u hu v hv
  decide

private lemma one_le_getElem_114 (k : Fin 3) : 1 ≤ [1, 1, 4][k.val] := by
  fin_cases k <;> decide

private lemma two_eq_getElem_122 (k : Fin 3) (hk : 1 ≤ k.val) : [1, 2, 2][k.val] = 2 := by
  fin_cases k <;> simp at hk <;> decide

private lemma exists_two_in_triangle_three {V : Type*} {G : SimpleGraph V}
    {c : V → Fin 3} (hc : G.IsPackingColoring [1, 1, 4] c)
    {a b d : V} (hab : G.Adj a b) (hbd : G.Adj b d) (hda : G.Adj d a) :
    ∃ x : V, (x = a ∨ x = b ∨ x = d) ∧ c x = 2 := by
  have hdist := isPackingColoring_iff_edist.mp hc
  have hne_ab : (c a).val ≠ (c b).val := fun hval ↦ by
    have hgt := hdist hab.ne (Fin.ext hval)
    rw [Fin.getElem_fin, edist_eq_one_iff_adj.mpr hab] at hgt
    have h1 : (1 : ℕ∞) ≤ ([1, 1, 4][(c a).val] : ℕ) :=
      Nat.cast_le.mpr (one_le_getElem_114 (c a))
    exact not_lt_of_ge h1 hgt
  have hne_bd : (c b).val ≠ (c d).val := fun hval ↦ by
    have hgt := hdist hbd.ne (Fin.ext hval)
    rw [Fin.getElem_fin, edist_eq_one_iff_adj.mpr hbd] at hgt
    have h1 : (1 : ℕ∞) ≤ ([1, 1, 4][(c b).val] : ℕ) :=
      Nat.cast_le.mpr (one_le_getElem_114 (c b))
    exact not_lt_of_ge h1 hgt
  have hne_da : (c d).val ≠ (c a).val := fun hval ↦ by
    have hgt := hdist hda.ne (Fin.ext hval)
    rw [Fin.getElem_fin, edist_eq_one_iff_adj.mpr hda] at hgt
    have h1 : (1 : ℕ∞) ≤ ([1, 1, 4][(c d).val] : ℕ) :=
      Nat.cast_le.mpr (one_le_getElem_114 (c d))
    exact not_lt_of_ge h1 hgt
  by_cases ha : (c a).val = 2
  · exact ⟨a, Or.inl rfl, Fin.ext ha⟩
  · by_cases hb : (c b).val = 2
    · exact ⟨b, Or.inr (Or.inl rfl), Fin.ext hb⟩
    · by_cases hd : (c d).val = 2
      · exact ⟨d, Or.inr (Or.inr rfl), Fin.ext hd⟩
      · have hlt_a : (c a).val < 3 := (c a).isLt
        have hlt_b : (c b).val < 3 := (c b).isLt
        have hlt_d : (c d).val < 3 := (c d).isLt
        omega

/-- `twoK3BridgeGraph` ($2K_3^*$) is not `(1, 1, 4)`-packing colorable (`arXiv:2407.07424`,
Table 1). -/
theorem not_isPackingColorable_twoK3BridgeGraph_114 :
    ¬ twoK3BridgeGraph.IsPackingColorable [1, 1, 4] := by
  rintro ⟨c, hc⟩
  obtain ⟨x, hx, hcx⟩ := exists_two_in_triangle_three hc
    (by decide : twoK3BridgeGraph.Adj 0 1)
    (by decide : twoK3BridgeGraph.Adj 1 2)
    (by decide : twoK3BridgeGraph.Adj 2 0)
  obtain ⟨y, hy, hcy⟩ := exists_two_in_triangle_three hc
    (by decide : twoK3BridgeGraph.Adj 4 5)
    (by decide : twoK3BridgeGraph.Adj 5 6)
    (by decide : twoK3BridgeGraph.Adj 6 4)
  have hx' : x ∈ ({0, 1, 2} : Finset (Fin 7)) := by
    rcases hx with rfl | rfl | rfl <;> decide
  have hy' : y ∈ ({4, 5, 6} : Finset (Fin 7)) := by
    rcases hy with rfl | rfl | rfl <;> decide
  have hxy : x ≠ y := by
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide
  have hgt := isPackingColoring_iff_edist.mp hc hxy (hcx.trans hcy.symm)
  simp only [Fin.getElem_fin, hcx] at hgt
  have hle := twoK3BridgeGraph_edist_le_four_between_triangles x hx' y hy'
  exact not_lt_of_ge hle hgt

/-- `subdivisionGraph (completeGraph (Fin 4))` ($S(K_4)$) is `0`-saturated subcubic
(`arXiv:2407.07424`, Table 1). -/
theorem isSaturatedSubcubic_subdivision_completeGraph_four_zero :
    IsSaturatedSubcubic (subdivisionGraph (completeGraph (Fin 4))) 0 :=
  isSaturatedSubcubic_subdivisionGraph_zero (isSubcubic_iff_degree_le_three.mpr (by decide))

/-- `subdivisionGraph (completeGraph (Fin 4))` ($S(K_4)$) is not `(1, 2, 2)`-packing colorable
(`arXiv:2407.07424`, Table 1). -/
theorem not_isPackingColorable_subdivision_completeGraph_four_122 :
    ¬ (subdivisionGraph (completeGraph (Fin 4))).IsPackingColorable [1, 2, 2] := by
  rintro ⟨c, hc⟩
  have hdist := isPackingColoring_iff_edist.mp hc
  have hinl_edist : ∀ i j : Fin 4,
      (subdivisionGraph (completeGraph (Fin 4))).edist (Sum.inl i) (Sum.inl j) ≤ 2 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · let e : (completeGraph (Fin 4)).edgeSet := ⟨s(i, j), hij⟩
      have h1 : (subdivisionGraph (completeGraph (Fin 4))).Adj (Sum.inl i) (Sum.inr e) :=
        Sym2.mem_mk_left i j
      have h2 : (subdivisionGraph (completeGraph (Fin 4))).Adj (Sum.inr e) (Sum.inl j) :=
        Sym2.mem_mk_right i j
      simpa using (Walk.cons h1 (Walk.cons h2 Walk.nil)).edist_le
  have hinl_ne_of_pos : ∀ {i j : Fin 4}, i ≠ j → 1 ≤ (c (Sum.inl i)).val →
      (c (Sum.inl i)).val ≠ (c (Sum.inl j)).val := by
    intro i j hij hpos hval
    have hcol : c (Sum.inl i) = c (Sum.inl j) := Fin.ext hval
    have hgt := hdist (Sum.inl_injective.ne hij) hcol
    rw [Fin.getElem_fin] at hgt
    have hle := hinl_edist i j
    have h2 : (([1, 2, 2][(c (Sum.inl i)).val] : ℕ) : ℕ∞) = 2 :=
      congrArg Nat.cast (two_eq_getElem_122 (c (Sum.inl i)) hpos)
    rw [h2] at hgt
    exact not_lt_of_ge hle hgt
  have hex_zero : ∃ i₀ : Fin 4, c (Sum.inl i₀) = 0 := by
    by_contra! hnz
    have hv0 : 1 ≤ (c (Sum.inl 0)).val := Nat.pos_of_ne_zero fun h ↦ hnz 0 (Fin.ext h)
    have hv1 : 1 ≤ (c (Sum.inl 1)).val := Nat.pos_of_ne_zero fun h ↦ hnz 1 (Fin.ext h)
    have hv2 : 1 ≤ (c (Sum.inl 2)).val := Nat.pos_of_ne_zero fun h ↦ hnz 2 (Fin.ext h)
    have h01 := hinl_ne_of_pos (by decide : (0 : Fin 4) ≠ 1) hv0
    have h02 := hinl_ne_of_pos (by decide : (0 : Fin 4) ≠ 2) hv0
    have h12 := hinl_ne_of_pos (by decide : (1 : Fin 4) ≠ 2) hv1
    have hlt0 : (c (Sum.inl 0)).val < 3 := (c (Sum.inl 0)).isLt
    have hlt1 : (c (Sum.inl 1)).val < 3 := (c (Sum.inl 1)).isLt
    have hlt2 : (c (Sum.inl 2)).val < 3 := (c (Sum.inl 2)).isLt
    omega
  obtain ⟨i₀, hci₀⟩ := hex_zero
  obtain ⟨j₁, j₂, j₃, hj₁, hj₂, hj₃, hj12, hj13, hj23⟩ :
      ∃ j₁ j₂ j₃ : Fin 4, i₀ ≠ j₁ ∧ i₀ ≠ j₂ ∧ i₀ ≠ j₃ ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ := by
    fin_cases i₀
    · exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
  let e₁ : (completeGraph (Fin 4)).edgeSet := ⟨s(i₀, j₁), hj₁⟩
  let e₂ : (completeGraph (Fin 4)).edgeSet := ⟨s(i₀, j₂), hj₂⟩
  let e₃ : (completeGraph (Fin 4)).edgeSet := ⟨s(i₀, j₃), hj₃⟩
  have he12 : e₁ ≠ e₂ := fun heq ↦ by
    have hsym : s(i₀, j₁) = s(i₀, j₂) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨h1, _⟩
    · exact hj12 h
    · exact hj₂ h1
  have he13 : e₁ ≠ e₃ := fun heq ↦ by
    have hsym : s(i₀, j₁) = s(i₀, j₃) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨h1, _⟩
    · exact hj13 h
    · exact hj₃ h1
  have he23 : e₂ ≠ e₃ := fun heq ↦ by
    have hsym : s(i₀, j₂) = s(i₀, j₃) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨h1, _⟩
    · exact hj23 h
    · exact hj₃ h1
  have hne_zero : ∀ e : (completeGraph (Fin 4)).edgeSet, i₀ ∈ e.1 → (c (Sum.inr e)).val ≠ 0 := by
    intro e hie hce
    have hce' : c (Sum.inr e) = 0 := Fin.ext hce
    have hadj : (subdivisionGraph (completeGraph (Fin 4))).Adj (Sum.inl i₀) (Sum.inr e) := hie
    have hgt := hdist hadj.ne (hci₀.trans hce'.symm)
    simp only [Fin.getElem_fin, hci₀] at hgt
    rw [edist_eq_one_iff_adj.mpr hadj] at hgt
    exact lt_irrefl 1 hgt
  have hed2 : ∀ ea eb : (completeGraph (Fin 4)).edgeSet,
      i₀ ∈ ea.1 → i₀ ∈ eb.1 → ea ≠ eb → (c (Sum.inr ea)).val ≠ (c (Sum.inr eb)).val := by
    intro ea eb ha hb hne hval
    have hcol : c (Sum.inr ea) = c (Sum.inr eb) := Fin.ext hval
    have hgt := hdist (Sum.inr_injective.ne hne) hcol
    rw [Fin.getElem_fin] at hgt
    have hle : (subdivisionGraph (completeGraph (Fin 4))).edist (Sum.inr ea) (Sum.inr eb) ≤ 2 := by
      have h1 : (subdivisionGraph (completeGraph (Fin 4))).Adj (Sum.inr ea) (Sum.inl i₀) := ha
      have h2 : (subdivisionGraph (completeGraph (Fin 4))).Adj (Sum.inl i₀) (Sum.inr eb) := hb
      simpa using (Walk.cons h1 (Walk.cons h2 Walk.nil)).edist_le
    have h0 := hne_zero ea ha
    have h2 : (([1, 2, 2][(c (Sum.inr ea)).val] : ℕ) : ℕ∞) = 2 :=
      congrArg Nat.cast (two_eq_getElem_122 (c (Sum.inr ea)) (Nat.pos_of_ne_zero h0))
    rw [h2] at hgt
    exact not_lt_of_ge hle hgt
  have h1_0 := hne_zero e₁ (Sym2.mem_mk_left i₀ j₁)
  have h2_0 := hne_zero e₂ (Sym2.mem_mk_left i₀ j₂)
  have h3_0 := hne_zero e₃ (Sym2.mem_mk_left i₀ j₃)
  have h12 := hed2 e₁ e₂ (Sym2.mem_mk_left i₀ j₁) (Sym2.mem_mk_left i₀ j₂) he12
  have h13 := hed2 e₁ e₃ (Sym2.mem_mk_left i₀ j₁) (Sym2.mem_mk_left i₀ j₃) he13
  have h23 := hed2 e₂ e₃ (Sym2.mem_mk_left i₀ j₂) (Sym2.mem_mk_left i₀ j₃) he23
  have hlt1 : (c (Sum.inr e₁)).val < 3 := (c (Sum.inr e₁)).isLt
  have hlt2 : (c (Sum.inr e₂)).val < 3 := (c (Sum.inr e₂)).isLt
  have hlt3 : (c (Sum.inr e₃)).val < 3 := (c (Sum.inr e₃)).isLt
  omega

end Table1Witnesses

/-! ### 8. Claim 4(3) and `IsP12Vertex` Sharpness Witness (`claim14CexGraph` on `Fin 12`) -/

section Claim14Part3Counterexample

/-- Decidable adjacency for `claim14CexGraph`. -/
local instance instDecidableRelClaim14Cex : DecidableRel claim14CexGraph.Adj :=
  instDecidableRelGraphOfEdges _

/-- Optimal independent set `{1, 2, 5, 9}` in `claim14CexGraph` (`Fin 12`). -/
@[expose] def claim14CexS : Finset (Fin 12) := {1, 2, 5, 9}

/-- `γ`-maximizing bad set `{3, 4}` in `claim14CexGraph` (`Fin 12`). -/
@[expose] def claim14CexB : Finset (Fin 12) := {3, 4}

private lemma claim14Cex_isSat : IsSaturatedSubcubic claim14CexGraph 1 :=
  isSaturatedSubcubic_fin_of_card_filter (by decide) (by decide)

private lemma claim14Cex_connected : claim14CexGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach0 : ∀ x : Fin 12, claim14CexGraph.Reachable 0 x := by
    intro x
    fin_cases x
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : claim14CexGraph.Adj 0 6)).trans
        (Adj.reachable (by decide : claim14CexGraph.Adj 6 2))
    · exact ((Adj.reachable (by decide : claim14CexGraph.Adj 0 6)).trans
        (Adj.reachable (by decide : claim14CexGraph.Adj 6 2))).trans
        (Adj.reachable (by decide : claim14CexGraph.Adj 2 3))
    · exact ((((Adj.reachable (by decide : claim14CexGraph.Adj 0 6)).trans
        (Adj.reachable (by decide : claim14CexGraph.Adj 6 2))).trans
        (Adj.reachable (by decide : claim14CexGraph.Adj 2 3))).trans
        (Adj.reachable (by decide : claim14CexGraph.Adj 3 9))).trans
        (Adj.reachable (by decide : claim14CexGraph.Adj 9 4))
    · exact ((((Adj.reachable (by decide : claim14CexGraph.Adj 0 6)).trans
        (Adj.reachable (by decide : claim14CexGraph.Adj 6 2))).trans
        (Adj.reachable (by decide : claim14CexGraph.Adj 2 3))).trans
        (Adj.reachable (by decide : claim14CexGraph.Adj 3 10))).trans
        (Adj.reachable (by decide : claim14CexGraph.Adj 10 5))
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : claim14CexGraph.Adj 0 1)).trans
        (Adj.reachable (by decide : claim14CexGraph.Adj 1 8))
    · exact (((Adj.reachable (by decide : claim14CexGraph.Adj 0 6)).trans
        (Adj.reachable (by decide : claim14CexGraph.Adj 6 2))).trans
        (Adj.reachable (by decide : claim14CexGraph.Adj 2 3))).trans
        (Adj.reachable (by decide : claim14CexGraph.Adj 3 9))
    · exact (((Adj.reachable (by decide : claim14CexGraph.Adj 0 6)).trans
        (Adj.reachable (by decide : claim14CexGraph.Adj 6 2))).trans
        (Adj.reachable (by decide : claim14CexGraph.Adj 2 3))).trans
        (Adj.reachable (by decide : claim14CexGraph.Adj 3 10))
    · exact (((((Adj.reachable (by decide : claim14CexGraph.Adj 0 6)).trans
        (Adj.reachable (by decide : claim14CexGraph.Adj 6 2))).trans
        (Adj.reachable (by decide : claim14CexGraph.Adj 2 3))).trans
        (Adj.reachable (by decide : claim14CexGraph.Adj 3 9))).trans
        (Adj.reachable (by decide : claim14CexGraph.Adj 9 4))).trans
        (Adj.reachable (by decide : claim14CexGraph.Adj 4 11))
  exact (hreach0 u).symm.trans (hreach0 v)

private lemma claim14Cex_vertexWeight20 (v : Fin 12) :
    vertexWeight20 claim14CexGraph v = if v.val < 6 then 20 else 7 := by
  have hd : ∀ i : Fin 12, i.val < 6 → IsKVertex claim14CexGraph 3 i := by
    intro i hi; rw [isKVertex_iff_degree_eq]; revert i hi; decide
  have hd2 : ∀ i : Fin 12, ¬ i.val < 6 → IsKVertex claim14CexGraph 2 i := by
    intro i hi; rw [isKVertex_iff_degree_eq]; revert i hi; decide
  fin_cases v
  · exact (vertexWeight20_eq_twenty_of_adj_three (hd 0 (by decide)) (hd 1 (by decide))
      (by decide)).trans (by simp)
  · exact (vertexWeight20_eq_twenty_of_adj_three (hd 1 (by decide)) (hd 0 (by decide))
      (by decide)).trans (by simp)
  · exact (vertexWeight20_eq_twenty_of_adj_three (hd 2 (by decide)) (hd 3 (by decide))
      (by decide)).trans (by simp)
  · exact (vertexWeight20_eq_twenty_of_adj_three (hd 3 (by decide)) (hd 2 (by decide))
      (by decide)).trans (by simp)
  · exact (vertexWeight20_eq_twenty_of_adj_three (hd 4 (by decide)) (hd 5 (by decide))
      (by decide)).trans (by simp)
  · exact (vertexWeight20_eq_twenty_of_adj_three (hd 5 (by decide)) (hd 4 (by decide))
      (by decide)).trans (by simp)
  · exact (vertexWeight20_eq_seven_of_two (hd2 6 (by decide))).trans (by simp)
  · exact (vertexWeight20_eq_seven_of_two (hd2 7 (by decide))).trans (by simp)
  · exact (vertexWeight20_eq_seven_of_two (hd2 8 (by decide))).trans (by simp)
  · exact (vertexWeight20_eq_seven_of_two (hd2 9 (by decide))).trans (by simp)
  · exact (vertexWeight20_eq_seven_of_two (hd2 10 (by decide))).trans (by simp)
  · exact (vertexWeight20_eq_seven_of_two (hd2 11 (by decide))).trans (by simp)

private lemma claim14Cex_complNbrs_eq (T : Finset (Fin 12)) (u : Fin 12) :
    complNbrs claim14CexGraph T u = claim14CexGraph.neighborFinset u \ T := by
  ext w; simp [mem_complNbrs]

private lemma claim14Cex_phiWeight20_split (T : Finset (Fin 12)) :
    phiWeight20 claim14CexGraph T =
      20 * (T.filter fun v : Fin 12 ↦ v.val < 6).card +
      7 * (T.filter fun v : Fin 12 ↦ ¬ v.val < 6).card := by
  rw [phiWeight20_def, ← Finset.sum_filter_add_sum_filter_not T (fun v : Fin 12 ↦ v.val < 6)]
  congr 1
  · calc ∑ x ∈ T.filter (fun v : Fin 12 ↦ v.val < 6), vertexWeight20 claim14CexGraph x
        = ∑ x ∈ T.filter (fun v : Fin 12 ↦ v.val < 6), 20 := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            simp [claim14Cex_vertexWeight20, (Finset.mem_filter.mp hx).2]
      _ = 20 * (T.filter fun v : Fin 12 ↦ v.val < 6).card := by simp [mul_comm]
  · calc ∑ x ∈ T.filter (fun v : Fin 12 ↦ ¬ v.val < 6), vertexWeight20 claim14CexGraph x
        = ∑ x ∈ T.filter (fun v : Fin 12 ↦ ¬ v.val < 6), 7 := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            simp [claim14Cex_vertexWeight20, (Finset.mem_filter.mp hx).2]
      _ = 7 * (T.filter fun v : Fin 12 ↦ ¬ v.val < 6).card := by simp [mul_comm]

private def claim14CexFree (X : Finset (Fin 6)) : Finset (Fin 6) :=
  Finset.univ.filter fun j : Fin 6 ↦
    ∀ i ∈ X, ¬ claim14CexGraph.Adj ⟨i.val, by omega⟩ ⟨j.val + 6, by omega⟩

private lemma claim14Cex_A_bound : ∀ X : Finset (Fin 6),
    (∀ i ∈ X, ∀ j ∈ X, ¬ claim14CexGraph.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) →
    20 * X.card + 7 * (claim14CexFree X).card ≤ 67 := by
  decide

private lemma claim14Cex_A_exact : ∀ X : Finset (Fin 6),
    (∀ i ∈ X, ∀ j ∈ X, ¬ claim14CexGraph.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) →
    20 * X.card + 7 * (claim14CexFree X).card = 67 →
    X = {1, 2, 5} ∨ X = {1, 2, 4} ∨ X = {1, 3, 5} ∨ X = {1, 3, 4} ∨
    X = {0, 2, 5} ∨ X = {0, 2, 4} ∨ X = {0, 3, 5} ∨ X = {0, 3, 4} := by
  decide

private lemma claim14Cex_eq_of_split {T : Finset (Fin 12)} {A : Finset (Fin 6)}
    (hT_mem : ∀ v : Fin 12, v ∈ T ↔
      (∃ hv : v.val < 6, (⟨v.val, hv⟩ : Fin 6) ∈ A) ∨
      (∃ hv : 6 ≤ v.val, (⟨v.val - 6, by omega⟩ : Fin 6) ∈ claim14CexFree A))
    {A₀ : Finset (Fin 6)} {T₀ : Finset (Fin 12)} (hA : A = A₀)
    (hcheck : ∀ v : Fin 12,
      ((∃ hv : v.val < 6, (⟨v.val, hv⟩ : Fin 6) ∈ A₀) ∨
       (∃ hv : 6 ≤ v.val, (⟨v.val - 6, by omega⟩ : Fin 6) ∈ claim14CexFree A₀)) ↔ v ∈ T₀) :
    T = T₀ := by
  ext v; rw [hT_mem v, hA]; exact hcheck v

private lemma claim14Cex_indep_weight_le_and_eq (T : Finset (Fin 12))
    (hT : claim14CexGraph.IsIndepSet (T : Set (Fin 12))) :
    phiWeight20 claim14CexGraph T ≤ 67 ∧
    (phiWeight20 claim14CexGraph T = 67 →
      T = {1, 2, 5, 9} ∨ T = {1, 2, 4, 10} ∨ T = {1, 3, 5, 6} ∨ T = {1, 3, 4, 6} ∨
      T = {0, 2, 5, 9} ∨ T = {0, 2, 4, 10} ∨ T = {0, 3, 5, 8} ∨ T = {0, 3, 4, 8}) := by
  have nadj : ∀ a ∈ T, ∀ b ∈ T, ¬ claim14CexGraph.Adj a b := fun a ha b hb hab ↦
    hT (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) (claim14CexGraph.ne_of_adj hab) hab
  let A : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 ↦ ⟨i.val, by omega⟩ ∈ T
  let B : Finset (Fin 6) := Finset.univ.filter fun j : Fin 6 ↦ ⟨j.val + 6, by omega⟩ ∈ T
  have hA_card : (T.filter fun v : Fin 12 ↦ v.val < 6).card = A.card := by
    refine Finset.card_bij (fun v hv ↦ ⟨v.val, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).1⟩
    · intro u _ v _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro i hi
      refine ⟨⟨i.val, by omega⟩,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩, rfl⟩
  have hB_card : (T.filter fun v : Fin 12 ↦ ¬ v.val < 6).card = B.card := by
    refine Finset.card_bij (fun v hv ↦ ⟨v.val - 6, by
        have := v.isLt; have := (Finset.mem_filter.mp hv).2; omega⟩) ?_ ?_ ?_
    · intro v hv
      have hge : ¬ v.val < 6 := (Finset.mem_filter.mp hv).2
      have hvT : v ∈ T := (Finset.mem_filter.mp hv).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      convert hvT using 1; ext; dsimp; omega
    · intro u hu v hv h
      have hu6 := (Finset.mem_filter.mp hu).2
      have hv6 := (Finset.mem_filter.mp hv).2
      have hval : u.val - 6 = v.val - 6 := by simpa using congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro j hj
      refine ⟨⟨j.val + 6, by omega⟩,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, by dsimp; omega⟩, ?_⟩
      ext; dsimp; omega
  have hphi : phiWeight20 claim14CexGraph T = 20 * A.card + 7 * B.card := by
    rw [claim14Cex_phiWeight20_split, hA_card, hB_card]
  have hA_ind :
      ∀ i ∈ A, ∀ j ∈ A, ¬ claim14CexGraph.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by
    intro i hi j hj
    exact nadj _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2
  have hB_sub : B ⊆ claim14CexFree A := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
    exact nadj _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2
  have hB_le : B.card ≤ (claim14CexFree A).card := Finset.card_le_card hB_sub
  have hle : phiWeight20 claim14CexGraph T ≤ 67 := by
    have := claim14Cex_A_bound A hA_ind
    omega
  refine ⟨hle, fun heq ↦ ?_⟩
  have hA_eq : 20 * A.card + 7 * (claim14CexFree A).card = 67 ∧
      B.card = (claim14CexFree A).card := by
    have := claim14Cex_A_bound A hA_ind
    omega
  have hB_eq : B = claim14CexFree A := Finset.eq_of_subset_of_card_le hB_sub (by omega)
  have hT_mem : ∀ v : Fin 12, v ∈ T ↔
      (∃ hv : v.val < 6, (⟨v.val, hv⟩ : Fin 6) ∈ A) ∨
      (∃ hv : 6 ≤ v.val, (⟨v.val - 6, by omega⟩ : Fin 6) ∈ claim14CexFree A) := by
    intro v
    rw [← hB_eq]
    by_cases hlt : v.val < 6
    · constructor
      · intro hv; left; exact ⟨hlt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      · rintro (⟨_, h⟩ | ⟨hge, _⟩)
        · exact (Finset.mem_filter.mp h).2
        · omega
    · constructor
      · intro hv
        right
        refine ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        convert hv using 1; ext; dsimp; omega
      · rintro (⟨h, _⟩ | ⟨_, h⟩)
        · omega
        · have hv' := (Finset.mem_filter.mp h).2
          convert hv' using 1; ext; dsimp; omega
  rcases claim14Cex_A_exact A hA_ind hA_eq.1 with hA | hA | hA | hA | hA | hA | hA | hA
  · exact Or.inl (claim14Cex_eq_of_split hT_mem hA (by decide))
  · exact Or.inr (Or.inl (claim14Cex_eq_of_split hT_mem hA (by decide)))
  · exact Or.inr (Or.inr (Or.inl (claim14Cex_eq_of_split hT_mem hA (by decide))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (claim14Cex_eq_of_split hT_mem hA (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (claim14Cex_eq_of_split hT_mem hA (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (claim14Cex_eq_of_split hT_mem hA (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (claim14Cex_eq_of_split hT_mem hA (by decide))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (claim14Cex_eq_of_split hT_mem hA (by decide))))))))

private lemma claim14Cex_isOptimal : IsOptimalIndepSet claim14CexGraph claim14CexS := by
  have hphiS : phiWeight20 claim14CexGraph claim14CexS = 67 := by
    rw [claim14Cex_phiWeight20_split]; decide
  have hmax : IsMaxWeightIndepSet claim14CexGraph claim14CexS := by
    refine ⟨?_, fun T hT ↦ hphiS.symm ▸ (claim14Cex_indep_weight_le_and_eq T hT).1⟩
    intro a ha b hb hne
    simp only [Finset.mem_coe, claim14CexS] at ha hb
    revert a b ha hb hne; decide
  refine ⟨hmax, ?_⟩
  intro T hTmax
  have hTphi : phiWeight20 claim14CexGraph T = 67 :=
    le_antisymm (claim14Cex_indep_weight_le_and_eq T hTmax.1).1
      (hphiS ▸ hTmax.2 claim14CexS hmax.1)
  have htheta : ∀ X : Finset (Fin 12), thetaCount claim14CexGraph X =
      (Finset.univ.filter fun u : Fin 12 ↦
        u ∉ X ∧ claim14CexGraph.degree u = 3 ∧
          ((claim14CexGraph.neighborFinset u) \ X).card = 1).card := by
    intro X
    classical
    rw [thetaCount_def]
    congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦
        ⟨h1, isKVertex_iff_degree_eq.mp h2, claim14Cex_complNbrs_eq X u ▸ h3⟩,
      fun ⟨h1, h2, h3⟩ ↦
        ⟨h1, isKVertex_iff_degree_eq.mpr h2, (claim14Cex_complNbrs_eq X u).symm ▸ h3⟩⟩
  rw [htheta claim14CexS, htheta T]
  rcases (claim14Cex_indep_weight_le_and_eq T hTmax.1).2 hTphi with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Counterexample to literal Claim 4(3) and sharpness of `IsP12Vertex` in Claim 2**:
`claim14CexGraph` (`Fin 12`) is connected, `1`-saturated subcubic with `δ ≥ 2`,
`claim14CexS = {1, 2, 5, 9}` is an optimal independent set, and `claim14CexB = {3, 4}` is a
`γ`-maximizing bad set whose lonely vertices are all `2`-vertices, yet:
1. the mid bad `3`-vertex `0` and the `3`-sib `3` of `claim14CexB` satisfy `edist 0 3 = 3`;
2. the weak bad `3`-vertex `3` has two distinct non-adjacent bad siblings `6` (not on
   $\mathcal{P}_{1,2}$) and `4`. -/
theorem errata_claim14_part3_counterexample :
    IsSaturatedSubcubic claim14CexGraph 1 ∧
    claim14CexGraph.Connected ∧
    (∀ v : Fin 12, 2 ≤ claim14CexGraph.degree v) ∧
    IsOptimalIndepSet claim14CexGraph claim14CexS ∧
    IsBadSet claim14CexGraph claim14CexS claim14CexB ∧
    (∀ W : Finset (Fin 12), IsBadSet claim14CexGraph claim14CexS W →
      gammaCount claim14CexGraph claim14CexS W ≤
        gammaCount claim14CexGraph claim14CexS claim14CexB) ∧
    (∀ v : Fin 12, IsLonelyIn claim14CexGraph claim14CexS claim14CexB v →
      IsBadTwo claim14CexGraph claim14CexS v) ∧
    IsMidBadThree claim14CexGraph claim14CexS 0 ∧
    IsSibIn claim14CexGraph claim14CexS claim14CexB 3 ∧
    claim14CexGraph.edist 0 3 = 3 ∧
    IsWeakBadThree claim14CexGraph claim14CexS 3 ∧
    IsBadSibling claim14CexGraph claim14CexS 3 6 ∧
    IsBadSibling claim14CexGraph claim14CexS 3 4 ∧
    (6 : Fin 12) ≠ 4 ∧
    ¬ claim14CexGraph.Adj 6 4 := by
  have hmid0 : IsMidBadThree claim14CexGraph claim14CexS 0 := by
    refine ⟨by decide, by rw [isKVertex_iff_degree_eq]; decide, ?_⟩
    rw [claim14Cex_complNbrs_eq]; decide
  have hwk3 : IsWeakBadThree claim14CexGraph claim14CexS 3 := by
    refine ⟨by decide, by rw [isKVertex_iff_degree_eq]; decide, ?_⟩
    rw [claim14Cex_complNbrs_eq]; decide
  have hwk4 : IsWeakBadThree claim14CexGraph claim14CexS 4 := by
    refine ⟨by decide, by rw [isKVertex_iff_degree_eq]; decide, ?_⟩
    rw [claim14Cex_complNbrs_eq]; decide
  have hbn3 : badNbr claim14CexGraph claim14CexS 3 = 10 :=
    (eq_badNbr_of_adj_notMem hwk3.2.2 (by decide) (by decide)).symm
  have hbn4 : badNbr claim14CexGraph claim14CexS 4 = 11 :=
    (eq_badNbr_of_adj_notMem hwk4.2.2 (by decide) (by decide)).symm
  have hbad10 : IsBadTwo claim14CexGraph claim14CexS 10 := by
    refine ⟨by decide, by rw [isKVertex_iff_degree_eq]; decide, ?_⟩
    rw [claim14Cex_complNbrs_eq]; decide
  have hbad11 : IsBadTwo claim14CexGraph claim14CexS 11 := by
    refine ⟨by decide, by rw [isKVertex_iff_degree_eq]; decide, ?_⟩
    rw [claim14Cex_complNbrs_eq]; decide
  have hbn10 : badNbr claim14CexGraph claim14CexS 10 = 3 :=
    (eq_badNbr_of_adj_notMem hbad10.2.2 (by decide) (by decide)).symm
  have hbn11 : badNbr claim14CexGraph claim14CexS 11 = 4 :=
    (eq_badNbr_of_adj_notMem hbad11.2.2 (by decide) (by decide)).symm
  have hbad6 : IsBadTwo claim14CexGraph claim14CexS 6 := by
    refine ⟨by decide, by rw [isKVertex_iff_degree_eq]; decide, ?_⟩
    rw [claim14Cex_complNbrs_eq]; decide
  have hbn6 : badNbr claim14CexGraph claim14CexS 6 = 0 :=
    (eq_badNbr_of_adj_notMem hbad6.2.2 (by decide) (by decide)).symm
  have hbad7 : IsBadTwo claim14CexGraph claim14CexS 7 := by
    refine ⟨by decide, by rw [isKVertex_iff_degree_eq]; decide, ?_⟩
    rw [claim14Cex_complNbrs_eq]; decide
  have hbn7 : badNbr claim14CexGraph claim14CexS 7 = 0 :=
    (eq_badNbr_of_adj_notMem hbad7.2.2 (by decide) (by decide)).symm
  have hP12_iff : ∀ u : Fin 12, IsP12Vertex claim14CexGraph claim14CexS u ↔
      u = 3 ∨ u = 4 ∨ u = 10 ∨ u = 11 := by
    intro u
    fin_cases u
    · constructor
      · rintro (h | ⟨h, _⟩)
        · have h2 := h.2.2; rw [claim14Cex_complNbrs_eq] at h2; exact absurd h2 (by decide)
        · exact absurd (isKVertex_iff_degree_eq.mp h.2.1) (by decide)
      · intro h; simp at h
    · constructor
      · rintro (h | ⟨h, _⟩) <;> exact absurd h.1 (by decide)
      · intro h; simp at h
    · constructor
      · rintro (h | ⟨h, _⟩) <;> exact absurd h.1 (by decide)
      · intro h; simp at h
    · exact ⟨fun _ ↦ by decide, fun _ ↦ Or.inl hwk3⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ Or.inl hwk4⟩
    · constructor
      · rintro (h | ⟨h, _⟩) <;> exact absurd h.1 (by decide)
      · intro h; simp at h
    · constructor
      · rintro (h | ⟨_, hnm⟩)
        · exact absurd (isKVertex_iff_degree_eq.mp h.2.1) (by decide)
        · exact absurd (hbn6.symm ▸ hmid0) hnm
      · intro h; simp at h
    · constructor
      · rintro (h | ⟨_, hnm⟩)
        · exact absurd (isKVertex_iff_degree_eq.mp h.2.1) (by decide)
        · exact absurd (hbn7.symm ▸ hmid0) hnm
      · intro h; simp at h
    · constructor
      · rintro (h | ⟨h, _⟩)
        · exact absurd (isKVertex_iff_degree_eq.mp h.2.1) (by decide)
        · have h2 := h.2.2; rw [claim14Cex_complNbrs_eq] at h2; exact absurd h2 (by decide)
      · intro h; simp at h
    · constructor
      · rintro (h | ⟨h, _⟩) <;> exact absurd h.1 (by decide)
      · intro h; simp at h
    · refine ⟨fun _ ↦ by decide, fun _ ↦ Or.inr ⟨hbad10, ?_⟩⟩
      change ¬ IsMidBadThree claim14CexGraph claim14CexS (badNbr claim14CexGraph claim14CexS 10)
      rw [hbn10]; intro hmid; exact absurd hmid.2.2 (by rw [claim14Cex_complNbrs_eq]; decide)
    · refine ⟨fun _ ↦ by decide, fun _ ↦ Or.inr ⟨hbad11, ?_⟩⟩
      change ¬ IsMidBadThree claim14CexGraph claim14CexS (badNbr claim14CexGraph claim14CexS 11)
      rw [hbn11]; intro hmid; exact absurd hmid.2.2 (by rw [claim14Cex_complNbrs_eq]; decide)
  have hB : IsBadSet claim14CexGraph claim14CexS claim14CexB := by
    refine ⟨fun u hu ↦ (hP12_iff u).mpr (by revert u hu; decide), fun u hu ↦ ?_⟩
    rcases (hP12_iff u).mp hu with rfl | rfl | rfl | rfl
    · rw [hbn3]; decide
    · rw [hbn4]; decide
    · rw [hbn10]; decide
    · rw [hbn11]; decide
  have hsib34 : IsBadSibling claim14CexGraph claim14CexS 3 4 :=
    ⟨⟨by decide, by decide, by decide, by decide,
      ⟨9, ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩⟩,
      Or.inr (Or.inl hwk4)⟩
  have hsib43 : IsBadSibling claim14CexGraph claim14CexS 4 3 :=
    ⟨hsib34.1.symm, Or.inr (Or.inl hwk3)⟩
  have hsib36 : IsBadSibling claim14CexGraph claim14CexS 3 6 :=
    ⟨⟨by decide, by decide, by decide, by decide,
      ⟨2, ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩⟩,
      Or.inl hbad6⟩
  have hgammaB : gammaCount claim14CexGraph claim14CexS claim14CexB = 2 := by
    classical
    rw [gammaCount_def]
    have hfilt : (claim14CexB.filter fun u ↦ IsSibIn claim14CexGraph claim14CexS claim14CexB u) =
        claim14CexB := by
      refine Finset.filter_true_of_mem fun u hu ↦ ?_
      have hu' : u = 3 ∨ u = 4 := by revert u hu; decide
      rcases hu' with rfl | rfl
      · exact ⟨by decide, 4, by decide, hsib34⟩
      · exact ⟨by decide, 3, by decide, hsib43⟩
    rw [hfilt]; decide
  have hBmax : ∀ W : Finset (Fin 12), IsBadSet claim14CexGraph claim14CexS W →
      gammaCount claim14CexGraph claim14CexS W ≤
        gammaCount claim14CexGraph claim14CexS claim14CexB := by
    intro W hW
    rw [hgammaB]
    classical
    rw [gammaCount_def]
    have hWsub : W ⊆ ({3, 4, 10, 11} : Finset (Fin 12)) := fun u hu ↦ by
      rcases (hP12_iff u).mp (hW.1 u hu) with rfl | rfl | rfl | rfl <;> decide
    have h3 : (3 : Fin 12) ∈ W ↔ (10 : Fin 12) ∉ W := by
      simpa [hbn3] using hW.2 3 ((hP12_iff 3).mpr (by decide))
    have h4 : (4 : Fin 12) ∈ W ↔ (11 : Fin 12) ∉ W := by
      simpa [hbn4] using hW.2 4 ((hP12_iff 4).mpr (by decide))
    have hWcard : W.card ≤ 2 := by
      have hdecomp : W = ({3, 4, 10, 11} : Finset (Fin 12)).filter (· ∈ W) := by
        ext x; simp only [Finset.mem_filter]
        exact ⟨fun hx ↦ ⟨hWsub hx, hx⟩, fun h ↦ h.2⟩
      rw [hdecomp]
      by_cases c3 : (3 : Fin 12) ∈ W <;> by_cases c4 : (4 : Fin 12) ∈ W
      · have c10 : (10 : Fin 12) ∉ W := h3.mp c3
        have c11 : (11 : Fin 12) ∉ W := h4.mp c4
        simp [Finset.filter_insert, Finset.filter_singleton, c3, c4, c10, c11]
      · have c10 : (10 : Fin 12) ∉ W := h3.mp c3
        have c11 : (11 : Fin 12) ∈ W := not_not.mp (mt h4.mpr c4)
        simp [Finset.filter_insert, Finset.filter_singleton, c3, c4, c10, c11]
      · have c10 : (10 : Fin 12) ∈ W := not_not.mp (mt h3.mpr c3)
        have c11 : (11 : Fin 12) ∉ W := h4.mp c4
        simp [Finset.filter_insert, Finset.filter_singleton, c3, c4, c10, c11]
      · have c10 : (10 : Fin 12) ∈ W := not_not.mp (mt h3.mpr c3)
        have c11 : (11 : Fin 12) ∈ W := not_not.mp (mt h4.mpr c4)
        simp [Finset.filter_insert, Finset.filter_singleton, c3, c4, c10, c11]
    exact le_trans (Finset.card_filter_le _ _) hWcard
  have hed : claim14CexGraph.edist 0 3 = 3 := by
    apply le_antisymm
    · exact edist_le_three_of_chain
        ⟨6, 2, Or.inr (by decide), Or.inr (by decide), Or.inr (by decide)⟩
    · have hgt2 : (2 : ℕ∞) < claim14CexGraph.edist 0 3 :=
        two_lt_edist_of_not_adj_not_common (by decide) (by decide) fun w hw ↦ by
          revert w hw; decide
      exact Order.add_one_le_of_lt hgt2
  refine ⟨claim14Cex_isSat, claim14Cex_connected, by decide, claim14Cex_isOptimal, hB, hBmax,
    ?_, hmid0, ⟨by decide, 4, by decide, hsib34⟩, hed, hwk3, hsib36, hsib34, by decide, by decide⟩
  · intro v ⟨hvB, hnsib⟩
    have hv' : v = 3 ∨ v = 4 := by
      clear hnsib; revert v hvB; decide
    rcases hv' with rfl | rfl
    · exact absurd ⟨4, by decide, hsib34⟩ hnsib
    · exact absurd ⟨3, by decide, hsib43⟩ hnsib

end Claim14Part3Counterexample

end Papers.arxiv_2407_07424
