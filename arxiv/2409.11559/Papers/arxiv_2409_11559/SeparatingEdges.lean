module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierrette Cassou-Noguès, Daniel Daigle,
   "Decorated trees", arXiv:2409.11559v3, https://arxiv.org/abs/2409.11559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Tactic.TFAE
public import Papers.arxiv_2409_11559.CyclotomicSubgroup
public import Papers.arxiv_2409_11559.Defs
public import Papers.arxiv_2409_11559.PositiveENSplitting
public import Papers.arxiv_2409_11559.PositiveTrees
public import Papers.arxiv_2409_11559.RootedTrees

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_11559.Basic
import Papers.arxiv_2409_11559.ENSplitting
import Papers.arxiv_2409_11559.Simplifications

/-!
# Separating Edges, Characterizations of $p(\mathcal{T}) = 1$, and Subtree Reduction

This module formalizes Proposition 5.19, Corollary 5.20, Lemma 5.21, and a concrete
separating-edge positive tree benchmark under standard Lean axioms, following Cassou-Noguès and
Daigle (`arXiv:2409.11559v3`).

## Main declarations

* `DecoratedTree.enSplitW_eq_one_iff`, `DecoratedTree.enSplitWRat_eq_one_iff`,
  `DecoratedTree.enSplitW_eq_one_of_not_isSeparatingEdge`,
  `DecoratedTree.IsWeaklyPositive.pRat_eq_one_tfae`, `DecoratedTree.pRat_eq_one_tfae`:
  characterizations of $W(\mathcal{T}, e) = 1$ and $p(\mathcal{T}) = 1$ (Proposition 5.19).
* `DecoratedTree.pRat_eq_one_of_forall_not_isSeparatingEdge`: $p(\mathcal{T}) = 1$ when no edge
  in $E(\mathcal{T})$ is separating (Corollary 5.20).
* `DecoratedTree.sepVerts`, `DecoratedTree.sepEdges`, `DecoratedTree.sepGraph`,
  `DecoratedTree.isConnectedSubset_sepVerts`, `DecoratedTree.sepGraph_isTree`,
  `DecoratedTree.sepGraphEdgeEquivSepEdges`,
  `DecoratedTree.pRat_eq_one_of_sepEdges_eq_empty`, `DecoratedTree.omega_eq_gcd_sepVerts`,
  `DecoratedTree.pRat_eq_sep_formula`, `DecoratedTree.lemma_5_21`: separating subtree
  $(\mathcal{V}_s, E_s)$ and the reduced formula for $p(\mathcal{T})$ (Lemma 5.21).
* `DecoratedTree.sepBenchmark`: concrete positive tree with a separating edge, satisfying
  $W(\mathcal{T}, e) \neq 1$ and $p(\mathcal{T}) \neq 1$.

## Source correspondence (`arXiv:2409.11559v3`)

* Prop. 5.19(a) — `enSplitW_eq_one_iff`, `enSplitWRat_eq_one_iff`
* Prop. 5.19(b) — `enSplitW_eq_one_of_not_isSeparatingEdge`
* Prop. 5.19(c) — `IsWeaklyPositive.pRat_eq_one_tfae`, `pRat_eq_one_tfae`
* Cor. 5.20 — `pRat_eq_one_of_forall_not_isSeparatingEdge`
* Lem. 5.21 — `sepVerts`, `sepEdges`, `sepEdges_eq_empty_iff_sepVerts_eq_empty`,
  `isConnectedSubset_sepVerts`, `sepGraph`, `sepGraph_isTree`, `sepGraphEdgeEquivSepEdges`,
  `pRat_eq_one_of_sepEdges_eq_empty`, `omega_eq_gcd_sepVerts`, `pRat_eq_sep_formula`,
  `lemma_5_21`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2409_11559

universe u

namespace DecoratedTree

open Polynomial

/-! ### Internal helpers -/

section Helpers

variable {V A : Type u} [Fintype V] [Fintype A]

private theorem eq_firstEdge_of_mem_edges_of_isPath {X : Type*} {G : SimpleGraph X} {x y : X}
    {p : G.Walk x y} (hp : p.IsPath) (hnil : ¬p.Nil) {e : Sym2 X}
    (he : e ∈ p.edges) (hx : x ∈ e) : e = s(x, p.snd) := by
  cases p with
  | nil => exact (hnil .nil).elim
  | cons hadj q =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hq
    · simp
    · rw [← Sym2.other_spec hx] at hq
      exact (((SimpleGraph.Walk.cons_isPath_iff hadj q).mp hp).2
        (q.fst_mem_support_of_mem_edges hq)).elim

private theorem mem_support_of_mem_edges {X : Type*} {G : SimpleGraph X} {x y u : X}
    {p : G.Walk x y} {e : Sym2 X} (he : e ∈ p.edges) (hu : u ∈ e) : u ∈ p.support := by
  rw [← Sym2.other_spec hu] at he; exact p.fst_mem_support_of_mem_edges he

private theorem exists_edge_mem_of_mem_support {X : Type*} {G : SimpleGraph X} {x y : X}
    (p : G.Walk x y) (hnil : ¬p.Nil) {u : X} (hu : u ∈ p.support) :
    ∃ e ∈ p.edges, u ∈ e := by
  induction p with
  | nil => exact (hnil .nil).elim
  | @cons a b _ _ q ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | huq
    · exact ⟨s(u, b), by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self,
        Sym2.mem_mk_left u b⟩
    · cases q with
      | nil =>
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at huq
        exact ⟨s(a, b), by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self,
          huq ▸ Sym2.mem_mk_right a b⟩
      | cons _ _ =>
        obtain ⟨e, he, hue⟩ := ih (by simp) huq
        exact ⟨e, by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ he, hue⟩

private theorem mem_edges_adj_self (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : s(x₁, x₂) ∈ (T.uniquePath x₁ x₂).edges := by
  rw [T.uniquePath_adj hadj, SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self

private theorem sym2_map_cutCellToOrig_injective (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : Function.Injective (Sym2.map (T.cutCellToOrig hadj)) := by
  intro a b h; induction a with | h a₁ a₂ => induction b with | h b₁ b₂ =>
  have hinj := T.cutCellToOrig_injective hadj
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hinj h1, hinj h2]
  · rw [hinj h1, hinj h2, Sym2.eq_swap]

private theorem mem_edges_enSplitLeft_iff (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂)
    (a b c d : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) :
    s(a, b) ∈ ((T.enSplitLeft hadj).uniquePath c d).edges ↔
      s(T.cutCellToOrig hadj a, T.cutCellToOrig hadj b) ∈
        (T.uniquePath (T.cutCellToOrig hadj c) (T.cutCellToOrig hadj d)).edges := by
  have hmap := congrArg SimpleGraph.Walk.edges
    (T.cutBranch_uniquePath_map hadj (T.pVal x₁ s(x₁, x₂)) c d)
  rw [SimpleGraph.Walk.edges_map] at hmap
  have hmap' : ((T.enSplitLeft hadj).uniquePath c d).edges.map (Sym2.map (T.cutCellToOrig hadj)) =
      (T.uniquePath (T.cutCellToOrig hadj c) (T.cutCellToOrig hadj d)).edges := by
    rw [T.enSplitLeft_def]; simpa [cutBranchHom_coe] using hmap
  refine ⟨fun hm ↦ hmap' ▸ List.mem_map.mpr ⟨s(a, b), hm, rfl⟩, fun hm ↦ ?_⟩
  obtain ⟨e, he, heq⟩ := List.mem_map.mp (hmap'.symm ▸ hm)
  rw [← Sym2.map_mk] at heq; exact (T.sym2_map_cutCellToOrig_injective hadj heq) ▸ he

private theorem snd_eq_inl_of_uniquePath_inl (T : DecoratedTree V A) {v w : V} (hne : v ≠ w) :
    ∃ z : V, (T.uniquePath (.inl v) (.inl w)).snd = .inl z := by
  have hnil : ¬(T.uniquePath (.inl v) (.inl w)).Nil :=
    SimpleGraph.Walk.not_nil_of_ne (Sum.inl_injective.ne hne)
  have hmem := List.mem_of_mem_tail ((T.uniquePath (.inl v) (.inl w)).snd_mem_tail_support hnil)
  obtain ⟨z, hz⟩ := (isConnectedSubset_iff_uniquePath T (Set.range Sum.inl)).mp
    T.isConnectedSubset_vertices ⟨v, rfl⟩ ⟨w, rfl⟩ _ hmem
  exact ⟨z, hz.symm⟩

private theorem exists_leaf_of_isTree (T : DecoratedTree V A) (hcard : 1 < Fintype.card V) :
    ∃ v₁ v₂ : V, T.graph.Adj (.inl v₁) (.inl v₂) ∧
      ∀ z : V, T.graph.Adj (.inl v₂) (.inl z) → z = v₁ := by
  classical
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hcard
  let pathOf (u w : V) : T.vertGraph.Walk u w := (T.vertGraph_isTree.existsUnique_path u w).choose
  have hpathOf : ∀ u w : V, (pathOf u w).IsPath :=
    fun u w ↦ (T.vertGraph_isTree.existsUnique_path u w).choose_spec.1
  have huniq : ∀ {u w : V} {p : T.vertGraph.Walk u w}, p.IsPath → p = pathOf u w :=
    fun {u w p} hp ↦ (T.vertGraph_isTree.existsUnique_path u w).choose_spec.2 p hp
  let len : V × V → ℕ := fun p ↦ (pathOf p.1 p.2).length
  obtain ⟨⟨u₀, v₂⟩, _, hmax⟩ := Finset.exists_max_image Finset.univ len Finset.univ_nonempty
  have hnil : ¬(pathOf u₀ v₂).Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr
    ((SimpleGraph.Walk.not_nil_iff_lt_length.mp (SimpleGraph.Walk.not_nil_of_ne hab)).trans_le
      (hmax (a, b) (Finset.mem_univ _)))
  refine ⟨(pathOf u₀ v₂).penultimate, v₂, (pathOf u₀ v₂).adj_penultimate hnil, fun z hz ↦ ?_⟩
  have hzv : T.vertGraph.Adj v₂ z := hz
  by_cases hz_supp : z ∈ (pathOf u₀ v₂).support
  · exact T.vertGraph_isTree.isAcyclic.eq_penultimate_of_adj_end (hpathOf u₀ v₂) hzv hz_supp
  · have heq := huniq ((SimpleGraph.Walk.cons_isPath_iff hzv.symm (pathOf u₀ v₂).reverse).mpr
      ⟨(hpathOf u₀ v₂).reverse, by simpa using hz_supp⟩).reverse
    have hlen_ext : len (u₀, z) = len (u₀, v₂) + 1 := by
      dsimp only [len]
      rw [← heq, SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_reverse]
    have hle := hmax (u₀, z) (Finset.mem_univ _); omega

private theorem pVal_eq_zero_of_arrowDir_empty (T : DecoratedTree V A) {u : V ⊕ A}
    {e : Sym2 (V ⊕ A)} (hempty : T.arrowDir u e = ∅) : T.pVal u e = 0 := by
  rw [T.pVal_def]
  exact Finset.sum_eq_zero fun α _ ↦ absurd (hempty ▸ α.2) (Finset.notMem_empty α.1)

end Helpers

/-! ### Proposition 5.19: characterizations of `W(T, e) = 1` and `p(T) = 1` -/

section Prop519

variable {V A : Type u} [Fintype V] [Fintype A]

/-- For a vertex-vertex edge $e = \{v, w\}$, `T.enSplitW e = 1` iff `T.enSplitWSet e = ∅`. -/
theorem enSplitW_mk_eq_one_iff_enSplitWSet_eq_empty (T : DecoratedTree V A) (v w : V) :
    T.enSplitW s(.inl v, .inl w) = 1 ↔ T.enSplitWSet s(.inl v, .inl w) = ∅ := by
  classical
  constructor
  · intro h1; by_contra hne
    obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hs_pos : 0 < s := by
      rw [enSplitWSet_mk, Finset.mem_filter] at hs; exact Nat.pos_of_mem_divisors hs.1
    have hmul : T.enSplitW s(.inl v, .inl w) =
        Polynomial.cyclotomic s ℚ *
          ∏ t ∈ (T.enSplitWSet s(.inl v, .inl w)).erase s, Polynomial.cyclotomic t ℚ := by
      rw [T.enSplitW_def, ← Finset.mul_prod_erase _ _ hs]
    have hprod_ne : (∏ t ∈ (T.enSplitWSet s(.inl v, .inl w)).erase s,
        Polynomial.cyclotomic t ℚ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t _ ↦ Polynomial.cyclotomic_ne_zero t ℚ
    have hdeg := congrArg Polynomial.natDegree hmul
    rw [h1, Polynomial.natDegree_one,
      Polynomial.natDegree_mul (Polynomial.cyclotomic_ne_zero s ℚ) hprod_ne,
      Polynomial.natDegree_cyclotomic] at hdeg
    have htot : 0 < Nat.totient s := Nat.totient_pos.mpr hs_pos; omega
  · intro hemp; rw [T.enSplitW_def, hemp, Finset.prod_empty]

/-- `T.enSplitWRat e = 1` if and only if `T.enSplitW e = 1`. -/
theorem enSplitWRat_eq_one_iff_enSplitW_eq_one (T : DecoratedTree V A) (e : Sym2 (V ⊕ A)) :
    T.enSplitWRat e = 1 ↔ T.enSplitW e = 1 := by
  rw [T.enSplitWRat_def, ← map_one (algebraMap ℚ[X] (RatFunc ℚ))]
  exact (RatFunc.algebraMap_injective ℚ).eq_iff

/-- Proposition 5.19(a) on `posMultEdges`: for $e = \{v, w\} \in E(\mathcal{T})$,
$W(\mathcal{T}, e) = 1 \iff \rho_e = c(v, e) \lor \rho_e = c(w, e)$. -/
theorem enSplitW_eq_one_iff_of_mem_posMultEdges (T : DecoratedTree V A) {v w : V}
    (he : s(.inl v, .inl w) ∈ T.posMultEdges) :
    T.enSplitW s(.inl v, .inl w) = 1 ↔
      T.edgeRho s(.inl v, .inl w) = T.dirRho v s(.inl v, .inl w) ∨
        T.edgeRho s(.inl v, .inl w) = T.dirRho w s(.inl v, .inl w) := by
  obtain ⟨hadj, hv, _⟩ := T.mem_posMultEdges_inl.mp he
  have he_pos : 0 < T.edgeRho s(.inl v, .inl w) :=
    T.edgeRho_pos_of_mem_posMultVerts hv (T.graph.mem_edgeSet.mpr hadj) (Sym2.mem_mk_left _ _)
  have hc_dvd := T.dirRho_dvd_vertRho_of_mem_posMultEdges he
  have hdvd_v := hc_dvd.1.trans
    (T.vertRho_dvd_edgeRho (T.graph.mem_edgeSet.mpr hadj) (Sym2.mem_mk_right _ _))
  have hdvd_w := hc_dvd.2.trans
    (T.vertRho_dvd_edgeRho (T.graph.mem_edgeSet.mpr hadj) (Sym2.mem_mk_left _ _))
  rw [T.enSplitW_mk_eq_one_iff_enSplitWSet_eq_empty, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hnot
    have hm := hnot (T.edgeRho s(.inl v, .inl w))
    rw [T.mem_enSplitWSet he_pos] at hm
    by_cases hv_d : T.edgeRho s(.inl v, .inl w) ∣ T.dirRho v s(.inl v, .inl w)
    · exact Or.inl (Nat.dvd_antisymm hv_d hdvd_v)
    · by_cases hw_d : T.edgeRho s(.inl v, .inl w) ∣ T.dirRho w s(.inl v, .inl w)
      · exact Or.inr (Nat.dvd_antisymm hw_d hdvd_w)
      · exact (hm ⟨he_pos, dvd_refl _, hv_d, hw_d⟩).elim
  · rintro (hv_eq | hw_eq) s hs <;> rw [T.mem_enSplitWSet he_pos] at hs
    · exact hs.2.2.1 (hv_eq ▸ hs.2.1)
    · exact hs.2.2.2 (hw_eq ▸ hs.2.1)

/-- Rational-function form of Proposition 5.19(a) on `posMultEdges`. -/
theorem enSplitWRat_eq_one_iff_of_mem_posMultEdges (T : DecoratedTree V A) {v w : V}
    (he : s(.inl v, .inl w) ∈ T.posMultEdges) :
    T.enSplitWRat s(.inl v, .inl w) = 1 ↔
      T.edgeRho s(.inl v, .inl w) = T.dirRho v s(.inl v, .inl w) ∨
        T.edgeRho s(.inl v, .inl w) = T.dirRho w s(.inl v, .inl w) :=
  (T.enSplitWRat_eq_one_iff_enSplitW_eq_one _).trans (T.enSplitW_eq_one_iff_of_mem_posMultEdges he)

/-- Proposition 5.19(a): for a weakly positive tree `T` and edge $e = \{v, w\}$,
$W(\mathcal{T}, e) = 1 \iff \rho_e = c(v, e) \lor \rho_e = c(w, e)$. -/
theorem enSplitW_eq_one_iff (T : DecoratedTree V A) (h : T.IsWeaklyPositive) {v w : V}
    (hadj : T.graph.Adj (.inl v) (.inl w)) :
    T.enSplitW s(.inl v, .inl w) = 1 ↔
      T.edgeRho s(.inl v, .inl w) = T.dirRho v s(.inl v, .inl w) ∨
        T.edgeRho s(.inl v, .inl w) = T.dirRho w s(.inl v, .inl w) :=
  T.enSplitW_eq_one_iff_of_mem_posMultEdges
    (h.posMultEdges_eq_vertEdges ▸ T.mem_vertEdges_inl.mpr hadj)

/-- Rational-function form of Proposition 5.19(a) for weakly positive trees. -/
theorem enSplitWRat_eq_one_iff (T : DecoratedTree V A) (h : T.IsWeaklyPositive) {v w : V}
    (hadj : T.graph.Adj (.inl v) (.inl w)) :
    T.enSplitWRat s(.inl v, .inl w) = 1 ↔
      T.edgeRho s(.inl v, .inl w) = T.dirRho v s(.inl v, .inl w) ∨
        T.edgeRho s(.inl v, .inl w) = T.dirRho w s(.inl v, .inl w) :=
  (T.enSplitWRat_eq_one_iff_enSplitW_eq_one _).trans (T.enSplitW_eq_one_iff h hadj)

/-- Proposition 5.19(a) specialized to positive trees. -/
theorem IsPositive.enSplitW_eq_one_iff {T : DecoratedTree V A} (h : T.IsPositive) {v w : V}
    (hadj : T.graph.Adj (.inl v) (.inl w)) :
    T.enSplitW s(.inl v, .inl w) = 1 ↔
      T.edgeRho s(.inl v, .inl w) = T.dirRho v s(.inl v, .inl w) ∨
        T.edgeRho s(.inl v, .inl w) = T.dirRho w s(.inl v, .inl w) :=
  T.enSplitW_eq_one_iff h.isWeaklyPositive hadj

/-- Rational-function form of Proposition 5.19(a) specialized to positive trees. -/
theorem IsPositive.enSplitWRat_eq_one_iff {T : DecoratedTree V A} (h : T.IsPositive) {v w : V}
    (hadj : T.graph.Adj (.inl v) (.inl w)) :
    T.enSplitWRat s(.inl v, .inl w) = 1 ↔
      T.edgeRho s(.inl v, .inl w) = T.dirRho v s(.inl v, .inl w) ∨
        T.edgeRho s(.inl v, .inl w) = T.dirRho w s(.inl v, .inl w) :=
  T.enSplitWRat_eq_one_iff h.isWeaklyPositive hadj

private theorem edgeRho_eq_dirRho_of_arrowDir_empty (T : DecoratedTree V A) {v w : V}
    (hadj : T.graph.Adj (.inl v) (.inl w)) (hw : w ∈ T.posMultVerts)
    (hempty : T.arrowDir (.inl v) s(.inl v, .inl w) = ∅) :
    T.edgeRho s(.inl v, .inl w) = T.dirRho v s(.inl v, .inl w) := by
  classical
  have hdvd₁ : T.dirRho v s(.inl v, .inl w) ∣ T.edgeRho s(.inl v, .inl w) :=
    (T.dirRho_dvd_vertRho_of_adj hadj hw).trans
      (T.vertRho_dvd_edgeRho (T.graph.mem_edgeSet.mpr hadj) (Sym2.mem_mk_right _ _))
  have hdvd₂ : T.edgeRho s(.inl v, .inl w) ∣ T.dirRho v s(.inl v, .inl w) := by
    rw [T.dirRho_def]
    refine Finset.dvd_gcd fun z hz ↦ ?_
    rw [T.mem_posReachVerts] at hz
    exact (T.vertRho_dvd_of_arrowDir_empty hadj hempty hz.2).2
  exact Nat.dvd_antisymm hdvd₂ hdvd₁

/-- If $e = \{v, w\} \in E(\mathcal{T})$ is not separating, then $\rho_e = c(v, e)$ or
$\rho_e = c(w, e)$. -/
theorem edgeRho_eq_dirRho_or_of_not_isSeparatingEdge_of_mem_posMultEdges
    (T : DecoratedTree V A) {v w : V} (he : s(.inl v, .inl w) ∈ T.posMultEdges)
    (hsep : ¬ T.IsSeparatingEdge s(.inl v, .inl w)) :
    T.edgeRho s(.inl v, .inl w) = T.dirRho v s(.inl v, .inl w) ∨
      T.edgeRho s(.inl v, .inl w) = T.dirRho w s(.inl v, .inl w) := by
  obtain ⟨hadj, hv, hw⟩ := T.mem_posMultEdges_inl.mp he
  by_cases hv_dir : (T.arrowDir (.inl v) s(.inl v, .inl w)).Nonempty
  · have hw_emp : T.arrowDir (.inl w) s(.inl w, .inl v) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro α hα; apply hsep; rw [T.isSeparatingEdge_iff]
      exact ⟨v, w, hadj, rfl, hv_dir, ⟨α, Sym2.eq_swap ▸ hα⟩⟩
    right; rw [Sym2.eq_swap]; exact T.edgeRho_eq_dirRho_of_arrowDir_empty hadj.symm hv hw_emp
  · rw [Finset.not_nonempty_iff_eq_empty] at hv_dir
    exact Or.inl (T.edgeRho_eq_dirRho_of_arrowDir_empty hadj hw hv_dir)

/-- Proposition 5.19(b) (value equality): for a weakly positive tree `T`, if $e = \{v, w\}$ is not
separating, then $\rho_e = c(v, e)$ or $\rho_e = c(w, e)$. -/
theorem edgeRho_eq_dirRho_or_of_not_isSeparatingEdge (T : DecoratedTree V A)
    (h : T.IsWeaklyPositive) {v w : V} (hadj : T.graph.Adj (.inl v) (.inl w))
    (hsep : ¬ T.IsSeparatingEdge s(.inl v, .inl w)) :
    T.edgeRho s(.inl v, .inl w) = T.dirRho v s(.inl v, .inl w) ∨
      T.edgeRho s(.inl v, .inl w) = T.dirRho w s(.inl v, .inl w) :=
  T.edgeRho_eq_dirRho_or_of_not_isSeparatingEdge_of_mem_posMultEdges
    (h.posMultEdges_eq_vertEdges ▸ T.mem_vertEdges_inl.mpr hadj) hsep

/-- Proposition 5.19(b): for a weakly positive tree `T`, if $e = \{v, w\}$ is not separating, then
$W(\mathcal{T}, e) = 1$. -/
theorem enSplitW_eq_one_of_not_isSeparatingEdge (T : DecoratedTree V A)
    (h : T.IsWeaklyPositive) {v w : V} (hadj : T.graph.Adj (.inl v) (.inl w))
    (hsep : ¬ T.IsSeparatingEdge s(.inl v, .inl w)) :
    T.enSplitW s(.inl v, .inl w) = 1 :=
  (T.enSplitW_eq_one_iff h hadj).mpr (T.edgeRho_eq_dirRho_or_of_not_isSeparatingEdge h hadj hsep)

/-- Rational-function form of Proposition 5.19(b) for weakly positive trees. -/
theorem enSplitWRat_eq_one_of_not_isSeparatingEdge (T : DecoratedTree V A)
    (h : T.IsWeaklyPositive) {v w : V} (hadj : T.graph.Adj (.inl v) (.inl w))
    (hsep : ¬ T.IsSeparatingEdge s(.inl v, .inl w)) :
    T.enSplitWRat s(.inl v, .inl w) = 1 :=
  (T.enSplitWRat_eq_one_iff_enSplitW_eq_one _).mpr
    (T.enSplitW_eq_one_of_not_isSeparatingEdge h hadj hsep)

/-- Proposition 5.19(b) specialized to positive trees. -/
theorem IsPositive.enSplitW_eq_one_of_not_isSeparatingEdge {T : DecoratedTree V A}
    (h : T.IsPositive) {v w : V} (hadj : T.graph.Adj (.inl v) (.inl w))
    (hsep : ¬ T.IsSeparatingEdge s(.inl v, .inl w)) :
    T.enSplitW s(.inl v, .inl w) = 1 :=
  T.enSplitW_eq_one_of_not_isSeparatingEdge h.isWeaklyPositive hadj hsep

/-- Rational-function form of Proposition 5.19(b) specialized to positive trees. -/
theorem IsPositive.enSplitWRat_eq_one_of_not_isSeparatingEdge {T : DecoratedTree V A}
    (h : T.IsPositive) {v w : V} (hadj : T.graph.Adj (.inl v) (.inl w))
    (hsep : ¬ T.IsSeparatingEdge s(.inl v, .inl w)) :
    T.enSplitWRat s(.inl v, .inl w) = 1 :=
  T.enSplitWRat_eq_one_of_not_isSeparatingEdge h.isWeaklyPositive hadj hsep

/-- Value equality form of Proposition 5.19(b) specialized to positive trees. -/
theorem IsPositive.edgeRho_eq_dirRho_or_of_not_isSeparatingEdge {T : DecoratedTree V A}
    (h : T.IsPositive) {v w : V} (hadj : T.graph.Adj (.inl v) (.inl w))
    (hsep : ¬ T.IsSeparatingEdge s(.inl v, .inl w)) :
    T.edgeRho s(.inl v, .inl w) = T.dirRho v s(.inl v, .inl w) ∨
      T.edgeRho s(.inl v, .inl w) = T.dirRho w s(.inl v, .inl w) :=
  T.edgeRho_eq_dirRho_or_of_not_isSeparatingEdge h.isWeaklyPositive hadj hsep

private theorem dirRho_dvd_enSplitLeft (T : DecoratedTree V A) (h : T.IsWeaklyPositive)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂))
    {a b : T.CutVert (.inl v₁) (.inl v₂)} :
    T.dirRho a.1 s(.inl a.1, .inl b.1) ∣
      (T.enSplitLeft hadj).dirRho a s(.inl a, .inl b) := by
  classical
  let T₁ := T.enSplitLeft hadj; rw [T₁.dirRho_def]; refine Finset.dvd_gcd fun c hc ↦ ?_
  rw [T₁.mem_posReachVerts] at hc
  have hm := (T.mem_edges_enSplitLeft_iff hadj (.inl a) (.inl b) (.inl a) (.inl c)).mp hc.2
  rw [T.cutCellToOrig_inl hadj a, T.cutCellToOrig_inl hadj b,
    T.cutCellToOrig_inl hadj c] at hm
  rw [T.vertRho_enSplitLeft hadj c, T.dirRho_def]
  exact Finset.gcd_dvd (T.mem_posReachVerts.mpr ⟨h.posMultVerts_eq_univ ▸ Finset.mem_univ c.1, hm⟩)

private theorem pRat_eq_one_of_forall_enSplitW_eq_one_aux :
    ∀ (n : ℕ) {V A : Type u} [Fintype V] [Fintype A] (T : DecoratedTree V A),
      Fintype.card V = n → T.IsWeaklyPositive →
      (∀ e ∈ T.posMultEdges, T.enSplitW e = 1) → T.pRat = 1 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V A _ _ T hcard h hW
    rcases le_or_gt (Fintype.card V) 1 with hle1 | hlt1
    · have _ : Nonempty V := h.nonempty_vert
      exact h.hasPosRho.pRat_eq_one_of_card_vert_eq_one (le_antisymm hle1 Fintype.card_pos)
    · obtain ⟨v₁, v₂, hadj, hleaf⟩ := T.exists_leaf_of_isTree hlt1
      let T₁ := T.enSplitLeft hadj; let T₂ := T.enSplitRight hadj
      have h₁ := h.enSplitLeft hadj; have h₂ := h.enSplitRight hadj
      have hW_e : T.enSplitWRat s(.inl v₁, .inl v₂) = 1 :=
        (T.enSplitWRat_eq_one_iff_enSplitW_eq_one _).mpr
          (hW _ (h.posMultEdges_eq_vertEdges ▸ T.mem_vertEdges_inl.mpr hadj))
      have hcard2 : Fintype.card (T.CutVert (.inl v₂) (.inl v₁)) = 1 := by
        refine Fintype.card_eq_one_iff.mpr ⟨⟨v₂, by simp⟩, fun w ↦ Subtype.ext ?_⟩
        by_contra hne
        obtain ⟨z, hz⟩ := T.snd_eq_inl_of_uniquePath_inl (Ne.symm hne)
        have hnil : ¬(T.uniquePath (.inl v₂) (.inl w.1)).Nil :=
          SimpleGraph.Walk.not_nil_of_ne (Sum.inl_injective.ne (Ne.symm hne))
        have hv₁_eq : z = v₁ := hleaf z (hz ▸ (T.uniquePath (.inl v₂) (.inl w.1)).adj_snd hnil)
        have hmem_snd : s(.inl v₂, (T.uniquePath (.inl v₂) (.inl w.1)).snd) ∈
            (T.uniquePath (.inl v₂) (.inl w.1)).edges :=
          (T.uniquePath (.inl v₂) (.inl w.1)).edge_firstDart hnil ▸
            List.mem_map_of_mem ((T.uniquePath (.inl v₂) (.inl w.1)).firstDart_mem_darts hnil)
        rw [hz, hv₁_eq] at hmem_snd; exact w.2 hmem_snd
      have hp2 : T₂.pRat = 1 := h₂.hasPosRho.pRat_eq_one_of_card_vert_eq_one hcard2
      have hW₁ : ∀ ε ∈ T₁.posMultEdges, T₁.enSplitW ε = 1 := by
        intro ε hε; rw [h₁.posMultEdges_eq_vertEdges, T₁.mem_vertEdges] at hε
        induction ε using Sym2.ind with | _ x y =>
        obtain ⟨a, rfl⟩ := hε.2 x (Sym2.mem_mk_left x y)
        obtain ⟨b, rfl⟩ := hε.2 y (Sym2.mem_mk_right _ y)
        have hab : T₁.graph.Adj (.inl a) (.inl b) := hε.1
        have hab_T : T.graph.Adj (.inl a.1) (.inl b.1) := by
          simpa only [T₁, T.enSplitLeft_def, cutBranch_adj_iff, cutCellToOrig_inl] using hab
        have hor_T := (T.enSplitW_eq_one_iff h hab_T).mp
          (hW _ (h.posMultEdges_eq_vertEdges ▸ T.mem_vertEdges_inl.mpr hab_T))
        have hrho_eq : T₁.edgeRho s(.inl a, .inl b) = T.edgeRho s(.inl a.1, .inl b.1) := by
          simpa only [T.cutCellToOrig_inl] using
            T.edgeRho_enSplitLeft_of_ne_new hadj (by simp) (by simp) hab
        have hdvd_a := T.dirRho_dvd_enSplitLeft h hadj (a := a) (b := b)
        have hdvd_b : T.dirRho b.1 s(.inl a.1, .inl b.1) ∣ T₁.dirRho b s(.inl a, .inl b) := by
          rw [Sym2.eq_swap (a := Sum.inl a), Sym2.eq_swap (a := Sum.inl a.1)]
          exact T.dirRho_dvd_enSplitLeft h hadj (a := b) (b := a)
        have hc_dvd := T₁.dirRho_dvd_vertRho_of_mem_posMultEdges
          (h₁.posMultEdges_eq_vertEdges ▸ T₁.mem_vertEdges_inl.mpr hab)
        have hca := hc_dvd.1.trans
          (T₁.vertRho_dvd_edgeRho (T₁.graph.mem_edgeSet.mpr hab) (Sym2.mem_mk_right _ _))
        have hcb := hc_dvd.2.trans
          (T₁.vertRho_dvd_edgeRho (T₁.graph.mem_edgeSet.mpr hab) (Sym2.mem_mk_left _ _))
        rw [T₁.enSplitW_eq_one_iff h₁ hab]
        rcases hor_T with ha_eq | hb_eq
        · exact Or.inl (Nat.dvd_antisymm (hrho_eq ▸ ha_eq ▸ hdvd_a) hca)
        · exact Or.inr (Nat.dvd_antisymm (hrho_eq ▸ hb_eq ▸ hdvd_b) hcb)
      have hp1 : T₁.pRat = 1 :=
        ih (Fintype.card (T.CutVert (.inl v₁) (.inl v₂)))
          (hcard ▸ T.card_cutVert_lt hadj) T₁ rfl h₁ hW₁
      rw [T.pRat_enSplitEdge h hadj]
      change T.enSplitWRat s(.inl v₁, .inl v₂) * T₁.pRat * T₂.pRat = 1
      rw [hW_e, hp1, hp2, one_mul, mul_one]

/-- Proposition 5.19(c) for weakly positive decorated trees: equivalence of $p(\mathcal{T}) = 1$,
$W(\mathcal{T}, e) = 1$ for all $e \in E(\mathcal{T})$, and $W(\mathcal{T}, e) = 1$ for all
separating edges $e \in E(\mathcal{T})$. -/
theorem IsWeaklyPositive.pRat_eq_one_tfae {T : DecoratedTree V A} (h : T.IsWeaklyPositive) :
    List.TFAE [
      T.pRat = 1,
      ∀ e ∈ T.posMultEdges, T.enSplitW e = 1,
      ∀ e ∈ T.posMultEdges, T.IsSeparatingEdge e → T.enSplitW e = 1
    ] := by
  tfae_have 1 → 2 := by
    intro hp e he; rw [h.posMultEdges_eq_vertEdges, T.mem_vertEdges] at he
    induction e using Sym2.ind with | _ x y =>
    obtain ⟨v₁, rfl⟩ := he.2 x (Sym2.mem_mk_left x y)
    obtain ⟨v₂, rfl⟩ := he.2 y (Sym2.mem_mk_right _ y)
    have hadj : T.graph.Adj (.inl v₁) (.inl v₂) := he.1
    obtain ⟨p₁, hp₁_mem, hp₁_eq⟩ :=
      (mem_MPolRatFunc_iff).mp (h.enSplitLeft hadj).pRat_mem_MPolRatFunc
    obtain ⟨p₂, hp₂_mem, hp₂_eq⟩ :=
      (mem_MPolRatFunc_iff).mp (h.enSplitRight hadj).pRat_mem_MPolRatFunc
    have hmul_rat := T.pRat_enSplitEdge h hadj
    rw [hp, T.enSplitWRat_def, hp₁_eq, hp₂_eq, ← map_mul, ← map_mul,
      ← map_one (algebraMap ℚ[X] (RatFunc ℚ))] at hmul_rat
    have hW_mem := T.enSplitW_mem_MPol s(.inl v₁, .inl v₂)
    have hdeg := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective ℚ hmul_rat)
    rw [mul_assoc, Polynomial.natDegree_one, Polynomial.natDegree_mul (MPol.ne_zero hW_mem)
      (mul_ne_zero (MPol.ne_zero hp₁_mem) (MPol.ne_zero hp₂_mem))] at hdeg
    exact Polynomial.eq_one_of_monic_natDegree_zero (MPol.monic hW_mem) (by omega)
  tfae_have 2 → 3 := fun hW e he _ ↦ hW e he
  tfae_have 3 → 2 := by
    intro hsep e he
    by_cases hs : T.IsSeparatingEdge e
    · exact hsep e he hs
    · rw [h.posMultEdges_eq_vertEdges, T.mem_vertEdges] at he
      induction e using Sym2.ind with | _ x y =>
      obtain ⟨v, rfl⟩ := he.2 x (Sym2.mem_mk_left x y)
      obtain ⟨w, rfl⟩ := he.2 y (Sym2.mem_mk_right _ y)
      exact T.enSplitW_eq_one_of_not_isSeparatingEdge h he.1 hs
  tfae_have 2 → 1 := fun hW ↦ pRat_eq_one_of_forall_enSplitW_eq_one_aux (Fintype.card V) T rfl h hW
  tfae_finish

/-- Proposition 5.19(c) for positive decorated trees. -/
theorem pRat_eq_one_tfae (T : DecoratedTree V A) (h : T.IsPositive) :
    List.TFAE [
      T.pRat = 1,
      ∀ e ∈ T.posMultEdges, T.enSplitW e = 1,
      ∀ e ∈ T.posMultEdges, T.IsSeparatingEdge e → T.enSplitW e = 1
    ] :=
  h.isWeaklyPositive.pRat_eq_one_tfae

private theorem forall_posMultEdges_iff_adj {T : DecoratedTree V A} (h : T.IsWeaklyPositive)
    (P : Sym2 (V ⊕ A) → Prop) :
    (∀ e ∈ T.posMultEdges, P e) ↔ ∀ v w : V, T.graph.Adj (.inl v) (.inl w) →
      P s(.inl v, .inl w) := by
  refine ⟨fun hP v w hadj ↦ hP _ (h.posMultEdges_eq_vertEdges ▸ T.mem_vertEdges_inl.mpr hadj),
    fun hP e he ↦ ?_⟩
  rw [h.posMultEdges_eq_vertEdges, T.mem_vertEdges] at he
  induction e using Sym2.ind with | _ x y =>
  obtain ⟨v, rfl⟩ := he.2 x (Sym2.mem_mk_left x y)
  obtain ⟨w, rfl⟩ := he.2 y (Sym2.mem_mk_right _ y)
  exact hP v w he.1

/-- Adjacency-indexed version of Proposition 5.19(c) for weakly positive trees. -/
theorem IsWeaklyPositive.pRat_eq_one_tfae_adj {T : DecoratedTree V A} (h : T.IsWeaklyPositive) :
    List.TFAE [
      T.pRat = 1,
      ∀ (v w : V), T.graph.Adj (.inl v) (.inl w) → T.enSplitW s(.inl v, .inl w) = 1,
      ∀ (v w : V), T.graph.Adj (.inl v) (.inl w) →
        T.IsSeparatingEdge s(.inl v, .inl w) → T.enSplitW s(.inl v, .inl w) = 1
    ] := by
  have ht := h.pRat_eq_one_tfae
  tfae_have 1 ↔ 2 := (ht.out 1 2).trans (forall_posMultEdges_iff_adj h fun e ↦ T.enSplitW e = 1)
  tfae_have 1 ↔ 3 :=
    (ht.out 1 3).trans (forall_posMultEdges_iff_adj h fun e ↦ T.IsSeparatingEdge e →
      T.enSplitW e = 1)
  tfae_finish

/-- Adjacency-indexed version of Proposition 5.19(c) for positive trees. -/
theorem pRat_eq_one_tfae_adj (T : DecoratedTree V A) (h : T.IsPositive) :
    List.TFAE [
      T.pRat = 1,
      ∀ (v w : V), T.graph.Adj (.inl v) (.inl w) → T.enSplitW s(.inl v, .inl w) = 1,
      ∀ (v w : V), T.graph.Adj (.inl v) (.inl w) →
        T.IsSeparatingEdge s(.inl v, .inl w) → T.enSplitW s(.inl v, .inl w) = 1
    ] :=
  h.isWeaklyPositive.pRat_eq_one_tfae_adj

theorem IsWeaklyPositive.pRat_eq_one_iff_forall_enSplitW_eq_one {T : DecoratedTree V A}
    (h : T.IsWeaklyPositive) :
    T.pRat = 1 ↔ ∀ e ∈ T.posMultEdges, T.enSplitW e = 1 :=
  h.pRat_eq_one_tfae.out 1 2

theorem pRat_eq_one_iff_forall_enSplitW_eq_one (T : DecoratedTree V A) (h : T.IsPositive) :
    T.pRat = 1 ↔ ∀ e ∈ T.posMultEdges, T.enSplitW e = 1 :=
  (T.pRat_eq_one_tfae h).out 1 2

theorem IsWeaklyPositive.pRat_eq_one_iff_forall_isSeparatingEdge_enSplitW_eq_one
    {T : DecoratedTree V A} (h : T.IsWeaklyPositive) :
    T.pRat = 1 ↔ ∀ e ∈ T.posMultEdges, T.IsSeparatingEdge e → T.enSplitW e = 1 :=
  h.pRat_eq_one_tfae.out 1 3

theorem pRat_eq_one_iff_forall_isSeparatingEdge_enSplitW_eq_one (T : DecoratedTree V A)
    (h : T.IsPositive) :
    T.pRat = 1 ↔ ∀ e ∈ T.posMultEdges, T.IsSeparatingEdge e → T.enSplitW e = 1 :=
  (T.pRat_eq_one_tfae h).out 1 3

end Prop519

/-! ### Corollary 5.20 -/

section Cor520

variable {V A : Type u} [Fintype V] [Fintype A]

/-- Corollary 5.20 for weakly positive trees: if no edge in $E(\mathcal{T})$ is separating, then
$p(\mathcal{T}) = 1$. -/
theorem IsWeaklyPositive.pRat_eq_one_of_forall_not_isSeparatingEdge {T : DecoratedTree V A}
    (h : T.IsWeaklyPositive) (hsep : ∀ e ∈ T.posMultEdges, ¬ T.IsSeparatingEdge e) :
    T.pRat = 1 :=
  (h.pRat_eq_one_tfae.out 1 3).mpr fun e he hse ↦ (hsep e he hse).elim

/-- Corollary 5.20: if $\mathcal{T}$ is a positive tree such that no element of $E(\mathcal{T})$ is
separating, then $p(\mathcal{T}) = 1$. -/
theorem pRat_eq_one_of_forall_not_isSeparatingEdge (T : DecoratedTree V A) (h : T.IsPositive)
    (hsep : ∀ e ∈ T.posMultEdges, ¬ T.IsSeparatingEdge e) :
    T.pRat = 1 :=
  h.isWeaklyPositive.pRat_eq_one_of_forall_not_isSeparatingEdge hsep

end Cor520

/-! ### Lemma 5.21: separating subtree `(V_s, E_s)` and reduced formula for `p(T)` -/

section Lemma521

variable {V A : Type u} [Fintype V] [Fintype A]

/-- The finite set $\mathcal{V}_s = \{v \in \mathcal{V} \mid v \text{ is a separating vertex}\}$
of separating vertices of `T`. -/
noncomputable def sepVerts (T : DecoratedTree V A) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ T.IsSeparatingVert v

theorem sepVerts_def (T : DecoratedTree V A) :
    T.sepVerts = by classical exact Finset.univ.filter fun v ↦ T.IsSeparatingVert v := by
  rfl

@[simp, grind =]
theorem mem_sepVerts {T : DecoratedTree V A} {v : V} :
    v ∈ T.sepVerts ↔ T.IsSeparatingVert v := by
  classical simp only [sepVerts, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The finite set $E_s = \{e \in E \mid e \text{ is a separating edge}\}$ of separating edges
of `T`. -/
noncomputable def sepEdges (T : DecoratedTree V A) : Finset (Sym2 (V ⊕ A)) := by
  classical exact T.vertEdges.filter fun e ↦ T.IsSeparatingEdge e

theorem sepEdges_def (T : DecoratedTree V A) :
    T.sepEdges = by classical exact T.vertEdges.filter fun e ↦ T.IsSeparatingEdge e := by
  rfl

@[simp, grind =]
theorem mem_sepEdges {T : DecoratedTree V A} {e : Sym2 (V ⊕ A)} :
    e ∈ T.sepEdges ↔ e ∈ T.vertEdges ∧ T.IsSeparatingEdge e := by
  classical simp only [sepEdges, Finset.mem_filter]

theorem mem_sepEdges_iff_isSeparatingEdge {T : DecoratedTree V A} {e : Sym2 (V ⊕ A)} :
    e ∈ T.sepEdges ↔ T.IsSeparatingEdge e := by
  rw [T.mem_sepEdges]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [T.isSeparatingEdge_iff] at h
  obtain ⟨v, w, hadj, rfl, _, _⟩ := h
  exact T.mem_vertEdges_inl.mpr hadj

theorem sepEdges_subset_vertEdges (T : DecoratedTree V A) : T.sepEdges ⊆ T.vertEdges :=
  fun _ he ↦ (T.mem_sepEdges.mp he).1

private theorem mem_sepVerts_of_isSeparatingEdge {T : DecoratedTree V A} {v w : V}
    (hsep : T.IsSeparatingEdge s(.inl v, .inl w)) : v ∈ T.sepVerts ∧ w ∈ T.sepVerts := by
  obtain ⟨a, b, hadj, heq, _, _⟩ := (T.isSeparatingEdge_iff _).mp hsep
  have he : s(.inl v, .inl w) ∈ T.graph.edgeSet := heq ▸ T.graph.mem_edgeSet.mpr hadj
  exact ⟨T.mem_sepVerts.mpr ((T.isSeparatingVert_iff v).mpr ⟨_, he, Sym2.mem_mk_left _ _, hsep⟩),
    T.mem_sepVerts.mpr ((T.isSeparatingVert_iff w).mpr ⟨_, he, Sym2.mem_mk_right _ _, hsep⟩)⟩

/-- $E_s = \varnothing$ if and only if $\mathcal{V}_s = \varnothing$. -/
theorem sepEdges_eq_empty_iff_sepVerts_eq_empty (T : DecoratedTree V A) :
    T.sepEdges = ∅ ↔ T.sepVerts = ∅ := by
  simp only [Finset.eq_empty_iff_forall_notMem, T.mem_sepEdges_iff_isSeparatingEdge, T.mem_sepVerts]
  refine ⟨fun h v hv ↦ ?_, fun h e he ↦ ?_⟩
  · obtain ⟨e, _, _, hsep⟩ := (T.isSeparatingVert_iff v).mp hv; exact h e hsep
  · obtain ⟨v, w, _, rfl, _, _⟩ := (T.isSeparatingEdge_iff e).mp he
    exact h v (T.mem_sepVerts.mp (T.mem_sepVerts_of_isSeparatingEdge he).1)

/-- $E_s$ is nonempty if and only if $\mathcal{V}_s$ is nonempty. -/
theorem sepEdges_nonempty_iff_sepVerts_nonempty (T : DecoratedTree V A) :
    T.sepEdges.Nonempty ↔ T.sepVerts.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, Finset.nonempty_iff_ne_empty, ne_eq, ne_eq,
    not_congr T.sepEdges_eq_empty_iff_sepVerts_eq_empty]

private theorem exists_arrow_notMem_firstEdge_of_isSeparatingVert_aux (T : DecoratedTree V A)
    {u w : V} (hadj_uw : T.graph.Adj (.inl u) (.inl w))
    (hu_ne : (T.arrowDir (.inl u) s(.inl u, .inl w)).Nonempty)
    (hw_ne : (T.arrowDir (.inl w) s(.inl u, .inl w)).Nonempty) {x : V ⊕ A} :
    ∃ α ∈ T.nonZeroArrows, s(.inl u, x) ∉ (T.uniquePath (.inl u) (.inr α)).edges := by
  by_cases heq : s(.inl u, x) = s(.inl u, .inl w)
  · obtain ⟨α, hα⟩ := hw_ne; obtain ⟨hα_nz, hα_mem⟩ := T.mem_arrowDir.mp hα
    exact ⟨α, hα_nz, heq ▸
      (T.notMem_edges_uniquePath_symm_iff hadj_uw.symm (.inr α)).mpr (Sym2.eq_swap ▸ hα_mem)⟩
  · obtain ⟨α, hα⟩ := hu_ne; obtain ⟨hα_nz, hα_mem⟩ := T.mem_arrowDir.mp hα
    refine ⟨α, hα_nz, fun hm ↦ heq ?_⟩
    have hp := T.uniquePath_isPath (.inl u) (.inr α)
    have hnil : ¬(T.uniquePath (.inl u) (.inr α)).Nil :=
      SimpleGraph.Walk.not_nil_of_ne Sum.inl_ne_inr
    exact (eq_firstEdge_of_mem_edges_of_isPath hp hnil hm (Sym2.mem_mk_left _ _)).trans
      (eq_firstEdge_of_mem_edges_of_isPath hp hnil hα_mem (Sym2.mem_mk_left _ _)).symm

private theorem exists_arrow_notMem_firstEdge_of_isSeparatingVert (T : DecoratedTree V A)
    {u : V} (hu : T.IsSeparatingVert u) (x : V ⊕ A) :
    ∃ α ∈ T.nonZeroArrows, s(.inl u, x) ∉ (T.uniquePath (.inl u) (.inr α)).edges := by
  obtain ⟨eu, _, hu_mem, hsep⟩ := (T.isSeparatingVert_iff u).mp hu
  obtain ⟨v, w, hvw_adj, rfl, hv_ne, hw_ne⟩ := (T.isSeparatingEdge_iff eu).mp hsep
  rcases Sym2.mem_iff.mp hu_mem with h | h
  · obtain rfl := Sum.inl.inj h
    exact T.exists_arrow_notMem_firstEdge_of_isSeparatingVert_aux hvw_adj hv_ne hw_ne
  · obtain rfl := Sum.inl.inj h; rw [Sym2.eq_swap] at hv_ne hw_ne
    exact T.exists_arrow_notMem_firstEdge_of_isSeparatingVert_aux hvw_adj.symm hw_ne hv_ne

private theorem arrowDir_nonempty_of_notMem_edges_uniquePath (T : DecoratedTree V A)
    {u a b : V} (hu : T.IsSeparatingVert u) (hadj : T.graph.Adj (.inl a) (.inl b))
    (hnot : s(.inl a, .inl b) ∉ (T.uniquePath (.inl a) (.inl u)).edges) :
    (T.arrowDir (.inl b) s(.inl a, .inl b)).Nonempty := by
  by_cases hau : a = u
  · subst hau
    obtain ⟨α, hα_nz, hα_not⟩ := T.exists_arrow_notMem_firstEdge_of_isSeparatingVert hu (.inl b)
    exact ⟨α, T.mem_arrowDir.mpr ⟨hα_nz, Sym2.eq_swap ▸
      (T.notMem_edges_uniquePath_symm_iff hadj.symm (.inr α)).mp (Sym2.eq_swap ▸ hα_not)⟩⟩
  · let q := T.uniquePath (.inl u) (.inl a)
    have hnil_q : ¬q.Nil := SimpleGraph.Walk.not_nil_of_ne (Sum.inl_injective.ne (Ne.symm hau))
    obtain ⟨α, hα_nz, hα_not⟩ := T.exists_arrow_notMem_firstEdge_of_isSeparatingVert hu q.snd
    let pα := T.uniquePath (.inl u) (.inr α)
    have hpα : pα.IsPath := T.uniquePath_isPath (.inl u) (.inr α)
    have hnil_α : ¬pα.Nil := SimpleGraph.Walk.not_nil_of_ne Sum.inl_ne_inr
    have hfirst_not : s(.inl u, pα.snd) ∉ q.reverse.edges := by
      intro hm; rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hm
      have heq := eq_firstEdge_of_mem_edges_of_isPath (T.uniquePath_isPath (.inl u) (.inl a))
        hnil_q hm (Sym2.mem_mk_left _ _)
      exact hα_not (heq ▸ pα.edge_firstDart hnil_α ▸
        List.mem_map_of_mem (pα.firstDart_mem_darts hnil_α))
    have ha_eq : T.uniquePath (.inl a) (.inr α) = q.reverse.append pα :=
      T.uniquePath_eq_of_isPath (T.append_isPath_of_firstEdge_notMem
        (T.uniquePath_isPath _ _).reverse hpα hnil_α hfirst_not)
    have hnot_qrev : s(.inl a, .inl b) ∉ q.reverse.edges := by
      simpa only [q, T.uniquePath_reverse] using hnot
    have hnot_pα : s(.inl a, .inl b) ∉ pα.edges := fun hm ↦ by
      have hsplit := T.uniquePath_append_of_mem_support
        (mem_support_of_mem_edges hm (Sym2.mem_mk_left _ _))
      have hf_mem : s(.inl u, q.snd) ∈ q.edges :=
        q.edge_firstDart hnil_q ▸ List.mem_map_of_mem (q.firstDart_mem_darts hnil_q)
      exact hα_not (hsplit ▸ SimpleGraph.Walk.edges_append _ _ ▸ List.mem_append_left _ hf_mem)
    have hnot_a : s(.inl a, .inl b) ∉ (T.uniquePath (.inl a) (.inr α)).edges := by
      rw [ha_eq, SimpleGraph.Walk.edges_append, List.mem_append]; exact not_or.mpr ⟨hnot_qrev,
        hnot_pα⟩
    exact ⟨α, T.mem_arrowDir.mpr ⟨hα_nz, Sym2.eq_swap ▸
      (T.notMem_edges_uniquePath_symm_iff hadj.symm (.inr α)).mp (Sym2.eq_swap ▸ hnot_a)⟩⟩

/-- Every edge on the unique path between two separating vertices is a separating edge. -/
theorem mem_sepEdges_of_mem_edges_uniquePath (T : DecoratedTree V A) {u w : V}
    (hu : u ∈ T.sepVerts) (hw : w ∈ T.sepVerts) {e : Sym2 (V ⊕ A)}
    (he : e ∈ (T.uniquePath (.inl u) (.inl w)).edges) : e ∈ T.sepEdges := by
  rw [T.mem_sepVerts] at hu hw
  rw [T.mem_sepEdges_iff_isSeparatingEdge, T.isSeparatingEdge_iff]
  induction e using Sym2.ind with | _ x y =>
  have hx_supp := mem_support_of_mem_edges he (Sym2.mem_mk_left x y)
  have hy_supp := mem_support_of_mem_edges he (Sym2.mem_mk_right x y)
  have hvis := (T.isConnectedSubset_iff_uniquePath (Set.range Sum.inl)).mp
    T.isConnectedSubset_vertices
  obtain ⟨a, rfl⟩ := hvis ⟨u, rfl⟩ ⟨w, rfl⟩ x hx_supp
  obtain ⟨b, rfl⟩ := hvis ⟨u, rfl⟩ ⟨w, rfl⟩ y hy_supp
  have hadj : T.graph.Adj (.inl a) (.inl b) := (T.uniquePath (.inl u) (.inl w)).adj_of_mem_edges he
  have hsplit := T.uniquePath_append_of_mem_support hx_supp
  have hor : s(.inl a, .inl b) ∈ (T.uniquePath (.inl u) (.inl a)).edges ∨
      s(.inl a, .inl b) ∈ (T.uniquePath (.inl a) (.inl w)).edges := by
    rwa [← hsplit, SimpleGraph.Walk.edges_append, List.mem_append] at he
  by_cases hau : s(.inl a, .inl b) ∈ (T.uniquePath (.inl a) (.inl u)).edges
  · have hbu : s(.inl b, .inl a) ∉ (T.uniquePath (.inl b) (.inl u)).edges :=
      (T.notMem_edges_uniquePath_symm_iff hadj (.inl u)).mpr hau
    have haw : s(.inl a, .inl b) ∉ (T.uniquePath (.inl a) (.inl w)).edges := fun hmem ↦ by
      have ha_rev : s(.inl a, .inl b) ∈ (T.uniquePath (.inl u) (.inl a)).edges := by
        simpa only [← T.uniquePath_reverse (.inl a) (.inl u), SimpleGraph.Walk.edges_reverse,
          List.mem_reverse] using hau
      have hcount := (T.uniquePath_isPath (.inl u) (.inl w)).edges_nodup
      rw [← hsplit, SimpleGraph.Walk.edges_append] at hcount
      exact (List.disjoint_of_nodup_append hcount) ha_rev hmem
    exact ⟨a, b, hadj, rfl, Sym2.eq_swap ▸
        T.arrowDir_nonempty_of_notMem_edges_uniquePath hu hadj.symm hbu,
      T.arrowDir_nonempty_of_notMem_edges_uniquePath hw hadj haw⟩
  · have hau' := T.arrowDir_nonempty_of_notMem_edges_uniquePath hu hadj hau
    have haw := hor.resolve_left (by
      simpa only [← T.uniquePath_reverse (.inl a) (.inl u), SimpleGraph.Walk.edges_reverse,
        List.mem_reverse] using hau)
    have hbw : s(.inl b, .inl a) ∉ (T.uniquePath (.inl b) (.inl w)).edges :=
      (T.notMem_edges_uniquePath_symm_iff hadj (.inl w)).mpr haw
    exact ⟨a, b, hadj, rfl,
      Sym2.eq_swap ▸ T.arrowDir_nonempty_of_notMem_edges_uniquePath hw hadj.symm hbw, hau'⟩

/-- The set of separating vertices $\mathcal{V}_s$ is connected in `T`. -/
theorem isConnectedSubset_sepVerts (T : DecoratedTree V A) :
    T.IsConnectedSubset (Sum.inl '' (T.sepVerts : Set V)) := by
  rw [T.isConnectedSubset_iff_uniquePath]
  rintro _ _ ⟨u, hu, rfl⟩ ⟨w, hw, rfl⟩ y hy
  rcases eq_or_ne u w with rfl | huw
  · rw [T.uniquePath_self, SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
    exact ⟨u, hu, hy.symm⟩
  · have hnil : ¬(T.uniquePath (.inl u) (.inl w)).Nil :=
      SimpleGraph.Walk.not_nil_of_ne (Sum.inl_injective.ne huw)
    obtain ⟨e, he, hye⟩ := exists_edge_mem_of_mem_support _ hnil hy
    have he_sep := T.mem_sepEdges_of_mem_edges_uniquePath hu hw he
    obtain ⟨z, hz⟩ := (T.isConnectedSubset_iff_uniquePath (Set.range Sum.inl)).mp
      T.isConnectedSubset_vertices ⟨u, rfl⟩ ⟨w, rfl⟩ y hy
    exact ⟨z, T.mem_sepVerts.mpr ((T.isSeparatingVert_iff z).mpr
      ⟨e, (T.mem_vertEdges.mp (T.sepEdges_subset_vertEdges he_sep)).1, hz ▸ hye,
        (T.mem_sepEdges_iff_isSeparatingEdge).mp he_sep⟩), hz⟩

/-- The induced graph on the separating vertex set $\mathcal{V}_s$. -/
@[expose] noncomputable def sepGraph (T : DecoratedTree V A) : SimpleGraph T.sepVerts :=
  T.vertGraph.induce (T.sepVerts : Set V)

@[simp, grind =]
theorem sepGraph_adj (T : DecoratedTree V A) (u v : T.sepVerts) :
    T.sepGraph.Adj u v ↔ T.graph.Adj (.inl u.1) (.inl v.1) :=
  Iff.rfl

private theorem walk_sepGraph_nonempty_of_support (T : DecoratedTree V A) :
    ∀ {a b : V ⊕ A} (q : T.graph.Walk a b),
      (∀ z ∈ q.support, z ∈ Sum.inl '' (T.sepVerts : Set V)) →
      ∀ (u w : T.sepVerts), a = .inl u.1 → b = .inl w.1 → Nonempty (T.sepGraph.Walk u w) := by
  intro a b q; induction q with
  | nil => intro _ u w ha hb; cases Subtype.ext (Sum.inl.inj (ha.symm.trans hb)); exact ⟨.nil⟩
  | @cons x z y hadj q ih =>
    intro hsupp u w hx hy; subst hx
    obtain ⟨v, hv, hzv⟩ := hsupp z (by simp [q.start_mem_support])
    obtain ⟨w'⟩ := ih (fun r hr ↦ hsupp r (by simp [hr])) ⟨v, hv⟩ w hzv.symm hy
    exact ⟨.cons (by rw [T.sepGraph_adj]; exact hzv ▸ hadj) w'⟩

/-- When $\mathcal{V}_s \neq \varnothing$, the induced graph on $\mathcal{V}_s$ is a tree. -/
theorem sepGraph_isTree (T : DecoratedTree V A) (hne : T.sepVerts.Nonempty) :
    T.sepGraph.IsTree := by
  classical
  obtain ⟨v₀, hv₀⟩ := hne
  let _ : Nonempty T.sepVerts := ⟨⟨v₀, hv₀⟩⟩
  rw [SimpleGraph.isTree_iff_existsUnique_path]; refine ⟨inferInstance, fun u w ↦ ?_⟩
  have hsupp : ∀ z ∈ (T.uniquePath (.inl u.1) (.inl w.1)).support,
      z ∈ Sum.inl '' (T.sepVerts : Set V) := fun z hz ↦
    (T.isConnectedSubset_iff_uniquePath _).mp T.isConnectedSubset_sepVerts
      ⟨u.1, u.2, rfl⟩ ⟨w.1, w.2, rfl⟩ z hz
  obtain ⟨w'⟩ := T.walk_sepGraph_nonempty_of_support _ hsupp u w rfl rfl
  refine ⟨w'.toPath.1, w'.toPath.2, fun p hp ↦ ?_⟩
  let φ : T.sepGraph →g T.graph := ⟨fun v ↦ .inl v.1, fun {a b} h ↦ (T.sepGraph_adj a b).mp h⟩
  have hφ : Function.Injective φ := fun _ _ h ↦ Subtype.ext (Sum.inl.inj h)
  have hwalk : ∀ {a b : T.sepVerts} (p₁ p₂ : T.sepGraph.Walk a b),
      p₁.map φ = p₂.map φ → p₁ = p₂ := by
    intro a b p₁ p₂ hpq; induction p₁ with
    | nil => cases p₂ <;> [rfl; simp at hpq]
    | @cons x m y h1 p₁' ih =>
      cases p₂ with
      | nil => simp at hpq
      | @cons _ m' _ h2 p₂' =>
        simp only [SimpleGraph.Walk.map_cons] at hpq
        obtain ⟨hm, hpq'⟩ := SimpleGraph.Walk.cons.inj hpq
        obtain rfl := hφ hm
        exact congrArg (SimpleGraph.Walk.cons h1) (ih _ (eq_of_heq hpq'))
  exact hwalk p w'.toPath.1 ((T.uniquePath_eq_of_isPath (hp.map (f := φ) hφ)).symm.trans
    (T.uniquePath_eq_of_isPath (w'.toPath.2.map (f := φ) hφ)))

/-- When $E_s \neq \varnothing$, the induced graph on $\mathcal{V}_s$ is a tree. -/
theorem sepGraph_isTree_of_sepEdges_nonempty (T : DecoratedTree V A) (hne : T.sepEdges.Nonempty) :
    T.sepGraph.IsTree :=
  T.sepGraph_isTree (T.sepEdges_nonempty_iff_sepVerts_nonempty.mp hne)

/-- Bijection between `T.sepGraph.edgeSet` and `T.sepEdges`. -/
noncomputable def sepGraphEdgeSetEquivSepEdges (T : DecoratedTree V A) :
    T.sepGraph.edgeSet ≃ T.sepEdges := by
  let f : Sym2 T.sepVerts → Sym2 (V ⊕ A) := Sym2.map fun v : T.sepVerts ↦ (.inl v.1 : V ⊕ A)
  have hf_inj : Function.Injective f := by
    intro a b h; induction a using Sym2.ind with | _ a₁ a₂ => induction b using Sym2.ind with
    | _ b₁ b₂ =>
      simp only [f, Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Subtype.ext (Sum.inl.inj h1), Subtype.ext (Sum.inl.inj h2)]
      · rw [Subtype.ext (Sum.inl.inj h1), Subtype.ext (Sum.inl.inj h2), Sym2.eq_swap]
  have hf_mem : ∀ e ∈ T.sepGraph.edgeSet, f e ∈ T.sepEdges := by
    intro e he; induction e using Sym2.ind with | _ u w =>
    exact T.mem_sepEdges_of_mem_edges_uniquePath u.2 w.2
      (T.mem_edges_adj_self ((T.sepGraph_adj u w).mp he))
  refine Equiv.ofBijective (fun e ↦ ⟨f e.1, hf_mem e.1 e.2⟩)
    ⟨fun _ _ heq ↦ Subtype.ext (hf_inj (congrArg Subtype.val heq)), fun ⟨e, he⟩ ↦ ?_⟩
  obtain ⟨v, w, hadj, rfl, ha_ne, hb_ne⟩ :=
    (T.isSeparatingEdge_iff e).mp ((T.mem_sepEdges_iff_isSeparatingEdge).mp he)
  have hvw := T.mem_sepVerts_of_isSeparatingEdge
    ((T.isSeparatingEdge_iff _).mpr ⟨v, w, hadj, rfl, ha_ne, hb_ne⟩)
  exact ⟨⟨s(⟨v, hvw.1⟩, ⟨w, hvw.2⟩), hadj⟩, rfl⟩

/-- Bijection between `T.sepGraph.edgeFinset` and `T.sepEdges`. -/
noncomputable def sepGraphEdgeEquivSepEdges (T : DecoratedTree V A)
    [Fintype T.sepGraph.edgeSet] : T.sepGraph.edgeFinset ≃ T.sepEdges where
  toFun e := T.sepGraphEdgeSetEquivSepEdges ⟨e.1, SimpleGraph.mem_edgeFinset.mp e.2⟩
  invFun e := ⟨(T.sepGraphEdgeSetEquivSepEdges.symm e).1,
    SimpleGraph.mem_edgeFinset.mpr (T.sepGraphEdgeSetEquivSepEdges.symm e).2⟩
  left_inv e := by
    have h : (T.sepGraphEdgeSetEquivSepEdges.symm
        (T.sepGraphEdgeSetEquivSepEdges ⟨e.1, SimpleGraph.mem_edgeFinset.mp e.2⟩)).1 = e.1 :=
      congrArg Subtype.val
        (T.sepGraphEdgeSetEquivSepEdges.symm_apply_apply ⟨e.1, SimpleGraph.mem_edgeFinset.mp e.2⟩)
    exact Subtype.ext h
  right_inv e := T.sepGraphEdgeSetEquivSepEdges.apply_symm_apply e

@[simp]
theorem sepGraphEdgeEquivSepEdges_apply (T : DecoratedTree V A) [Fintype T.sepGraph.edgeSet]
    (e : T.sepGraph.edgeFinset) :
    (T.sepGraphEdgeEquivSepEdges e).1 =
      Sym2.map (fun v : T.sepVerts ↦ (.inl v.1 : V ⊕ A)) e.1 := by
  rfl

theorem sepGraph_edgeFinset_image_eq_sepEdges (T : DecoratedTree V A)
    [Fintype T.sepGraph.edgeSet] [DecidableEq (V ⊕ A)] :
    T.sepGraph.edgeFinset.image (Sym2.map fun v : T.sepVerts ↦ (.inl v.1 : V ⊕ A)) =
      T.sepEdges := by
  ext e; simp only [Finset.mem_image]
  refine ⟨fun ⟨e', he', h⟩ ↦ h ▸ (T.sepGraphEdgeEquivSepEdges ⟨e', he'⟩).2, fun he ↦ ?_⟩
  obtain ⟨⟨e', he'⟩, h⟩ := T.sepGraphEdgeEquivSepEdges.surjective ⟨e, he⟩
  exact ⟨e', he', congrArg Subtype.val h⟩

theorem sepGraph_edgeFinset_card_eq (T : DecoratedTree V A) [Fintype T.sepGraph.edgeSet] :
    T.sepGraph.edgeFinset.card = T.sepEdges.card := by
  rw [← Fintype.card_coe T.sepGraph.edgeFinset, ← Fintype.card_coe T.sepEdges]
  exact Fintype.card_eq.mpr ⟨T.sepGraphEdgeEquivSepEdges⟩

/-- Lemma 5.21(a) for weakly positive trees: if $E_s = \varnothing$, then $p(\mathcal{T}) = 1$. -/
theorem IsWeaklyPositive.pRat_eq_one_of_sepEdges_eq_empty {T : DecoratedTree V A}
    (h : T.IsWeaklyPositive) (hemp : T.sepEdges = ∅) : T.pRat = 1 := by
  refine h.pRat_eq_one_of_forall_not_isSeparatingEdge fun e he hsep ↦ ?_
  exact Finset.notMem_empty e (hemp ▸ T.mem_sepEdges.mpr ⟨h.posMultEdges_eq_vertEdges ▸ he, hsep⟩)

/-- Lemma 5.21(a): if $\mathcal{T}$ is positive and $E_s = \varnothing$, then
$p(\mathcal{T}) = 1$. -/
theorem pRat_eq_one_of_sepEdges_eq_empty (T : DecoratedTree V A) (h : T.IsPositive)
    (hemp : T.sepEdges = ∅) : T.pRat = 1 :=
  h.isWeaklyPositive.pRat_eq_one_of_sepEdges_eq_empty hemp

private theorem exists_edge_from_sepVerts_to_notMem_sepVerts (T : DecoratedTree V A)
    (hsep : T.sepVerts.Nonempty) {z : V} (hz : z ∉ T.sepVerts) :
    ∃ v₁ v₂ : V, v₁ ∈ T.sepVerts ∧ v₂ ∉ T.sepVerts ∧ T.graph.Adj (.inl v₁) (.inl v₂) ∧
      s(.inl v₁, .inl v₂) ∈ (T.uniquePath (.inl v₁) (.inl z)).edges ∧
      T.arrowDir (.inl v₁) s(.inl v₁, .inl v₂) = ∅ := by
  obtain ⟨v₁, hv₁, hmin⟩ :=
    Finset.exists_min_image T.sepVerts (fun x ↦ (T.uniquePath (.inl x) (.inl z)).length) hsep
  have hv₁_ne : v₁ ≠ z := fun h ↦ hz (h ▸ hv₁)
  obtain ⟨v₂, hv₂_snd⟩ := T.snd_eq_inl_of_uniquePath_inl hv₁_ne
  have hnil : ¬(T.uniquePath (.inl v₁) (.inl z)).Nil :=
    SimpleGraph.Walk.not_nil_of_ne (Sum.inl_injective.ne hv₁_ne)
  have hadj : T.graph.Adj (.inl v₁) (.inl v₂) :=
    hv₂_snd ▸ (T.uniquePath (.inl v₁) (.inl z)).adj_snd hnil
  have hfirst_mem : s(.inl v₁, .inl v₂) ∈ (T.uniquePath (.inl v₁) (.inl z)).edges :=
    hv₂_snd ▸ (T.uniquePath (.inl v₁) (.inl z)).edge_firstDart hnil ▸
      List.mem_map_of_mem ((T.uniquePath (.inl v₁) (.inl z)).firstDart_mem_darts hnil)
  have hv₂_not : v₂ ∉ T.sepVerts := fun hv₂_sep ↦ by
    have hwalk : T.uniquePath (.inl v₁) (.inl z) =
        .cons hadj (T.uniquePath (.inl v₂) (.inl z)) := by
      rcases T.adj_uniquePath_dichotomy hadj (.inl z) with ⟨hw, _, _, _⟩ | ⟨_, _, hnot, _⟩
      · exact hw
      · exact (hnot hfirst_mem).elim
    have hlen := congrArg SimpleGraph.Walk.length hwalk
    rw [SimpleGraph.Walk.length_cons] at hlen; have hle := hmin v₂ hv₂_sep; omega
  have hnot_sep : ¬ T.IsSeparatingEdge s(.inl v₁, .inl v₂) :=
    fun hse ↦ hv₂_not (T.mem_sepVerts_of_isSeparatingEdge hse).2
  have hdir₂ : (T.arrowDir (.inl v₂) s(.inl v₁, .inl v₂)).Nonempty :=
    T.arrowDir_nonempty_of_notMem_edges_uniquePath (T.mem_sepVerts.mp hv₁) hadj (by simp)
  have hdir₁ : T.arrowDir (.inl v₁) s(.inl v₁, .inl v₂) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    exact fun α hα ↦ hnot_sep ((T.isSeparatingEdge_iff _).mpr ⟨v₁, v₂, hadj, rfl, ⟨α, hα⟩, hdir₂⟩)
  exact ⟨v₁, v₂, hv₁, hv₂_not, hadj, hfirst_mem, hdir₁⟩

/-- Lemma 5.21(b) GCD identity for weakly positive trees: when $E_s \neq \varnothing$,
$\omega(\mathcal{T}) = \gcd_{v \in \mathcal{V}_s} \rho_v$. -/
theorem IsWeaklyPositive.omega_eq_gcd_sepVerts {T : DecoratedTree V A} (h : T.IsWeaklyPositive)
    (hne : T.sepEdges.Nonempty) :
    T.omega = by classical exact T.sepVerts.gcd T.vertRho := by
  classical
  have hsep_ne := T.sepEdges_nonempty_iff_sepVerts_nonempty.mp hne
  rw [h.omega_eq_gcd_vertRho]
  refine Nat.dvd_antisymm (Finset.dvd_gcd fun v _ ↦ Finset.gcd_dvd (Finset.mem_univ v))
    (Finset.dvd_gcd fun z _ ↦ ?_)
  by_cases hz : z ∈ T.sepVerts
  · exact Finset.gcd_dvd hz
  · obtain ⟨v₁, _, hv₁, _, hadj, hmem, hempty⟩ :=
      T.exists_edge_from_sepVerts_to_notMem_sepVerts hsep_ne hz
    have hdvd := T.vertRho_dvd_of_arrowDir_empty hadj hempty hmem
    exact (Finset.gcd_dvd hv₁).trans (hdvd.1.trans hdvd.2)

/-- Lemma 5.21(b) GCD identity for positive trees: when $E_s \neq \varnothing$,
$\omega(\mathcal{T}) = \gcd_{v \in \mathcal{V}_s} \rho_v$. -/
theorem omega_eq_gcd_sepVerts (T : DecoratedTree V A) (h : T.IsPositive)
    (hne : T.sepEdges.Nonempty) :
    T.omega = by classical exact T.sepVerts.gcd T.vertRho :=
  h.isWeaklyPositive.omega_eq_gcd_sepVerts hne

private theorem mem_sepVerts_cutVert_of_not_sep {T : DecoratedTree V A} {v₁ v₂ : V}
    (hv₁ : v₁ ∈ T.sepVerts) (hnot_sep : ¬ T.IsSeparatingEdge s(.inl v₁, .inl v₂))
    {w : V} (hw : w ∈ T.sepVerts) :
    s(.inl v₁, .inl v₂) ∉ (T.uniquePath (.inl v₁) (.inl w)).edges := fun hm ↦
  hnot_sep ((T.mem_sepEdges_iff_isSeparatingEdge).mp
    (T.mem_sepEdges_of_mem_edges_uniquePath hv₁ hw hm))

private theorem sepEdges_enSplitRight_eq_empty {T : DecoratedTree V A} {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂))
    (hempty : T.arrowDir (.inl v₁) s(.inl v₁, .inl v₂) = ∅) :
    (T.enSplitRight hadj).sepEdges = ∅ := by
  classical
  let T₂ := T.enSplitRight hadj; rw [Finset.eq_empty_iff_forall_notMem]; intro ε hε
  obtain ⟨a, b, hab, rfl, ⟨β₁, hβ₁⟩, ⟨β₂, hβ₂⟩⟩ :=
    (T₂.isSeparatingEdge_iff _).mp ((T₂.mem_sepEdges_iff_isSeparatingEdge).mp hε)
  rw [T₂.mem_arrowDir] at hβ₁ hβ₂
  have hβ_new : ∀ β ∈ T₂.nonZeroArrows, β = .inr () := fun β hβ ↦ by
    rcases β with α | ⟨⟩
    · exfalso; dsimp only [T₂] at hβ
      rw [mem_nonZeroArrows, T.enSplitRight_eq_enSplitLeft_symm hadj,
        T.enSplitLeft_f_inl hadj.symm α] at hβ
      have hm_edge : s(.inl v₁, .inl v₂) ∈ (T.uniquePath (.inl v₁) (.inr α.1)).edges := by
        rw [← T.notMem_edges_uniquePath_symm_iff hadj (.inr α.1)]; exact α.2
      exact Finset.notMem_empty α.1
        (hempty ▸ T.mem_arrowDir.mpr ⟨T.mem_nonZeroArrows.mpr hβ, hm_edge⟩)
    · rfl
  obtain rfl := hβ_new β₁ hβ₁.1; obtain rfl := hβ_new β₂ hβ₂.1
  rcases T₂.adj_uniquePath_dichotomy hab (.inr (.inr ())) with ⟨_, _, _, hnot⟩ | ⟨_, _, hnot, _⟩
  · exact hnot (Sym2.eq_swap ▸ hβ₂.2)
  · exact hnot hβ₁.2

private theorem arrowDir_enSplitLeft_nonempty_iff {T : DecoratedTree V A} {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂))
    (hempty : T.arrowDir (.inl v₁) s(.inl v₁, .inl v₂) = ∅)
    {a b : T.CutVert (.inl v₁) (.inl v₂)} :
    ((T.enSplitLeft hadj).arrowDir (.inl a) s(.inl a, .inl b)).Nonempty ↔
      (T.arrowDir (.inl a.1) s(.inl a.1, .inl b.1)).Nonempty := by
  let T₁ := T.enSplitLeft hadj
  have hp0 : T.pVal (.inl v₁) s(.inl v₁, .inl v₂) = 0 := T.pVal_eq_zero_of_arrowDir_empty hempty
  constructor
  · rintro ⟨β, hβ⟩; rw [T₁.mem_arrowDir] at hβ
    rcases β with α | ⟨⟩
    · rw [T₁.mem_nonZeroArrows, T.enSplitLeft_f_inl hadj α, ← T.mem_nonZeroArrows] at hβ
      have hm' := (T.mem_edges_enSplitLeft_iff hadj (.inl a) (.inl b)
        (.inl a) (.inr (.inl α))).mp hβ.2
      rw [T.cutCellToOrig_inl hadj a, T.cutCellToOrig_inl hadj b,
        T.cutCellToOrig_inr_inl hadj α] at hm'
      exact ⟨α.1, T.mem_arrowDir.mpr ⟨hβ.1, hm'⟩⟩
    · have hβ1 : (.inr () : T.CutArrow (.inl v₁) (.inl v₂) ⊕ Unit) ∈ T₁.nonZeroArrows := hβ.1
      exact ((T.new_mem_nonZeroArrows_enSplitLeft_iff hadj).mp hβ1 hp0).elim
  · rintro ⟨α, hα⟩; rw [T.mem_arrowDir] at hα
    have hnot : s(.inl v₁, .inl v₂) ∉ (T.uniquePath (.inl v₁) (.inr α)).edges := fun hm ↦
      Finset.notMem_empty α (hempty ▸ T.mem_arrowDir.mpr ⟨hα.1, hm⟩)
    let α' : T.CutArrow (.inl v₁) (.inl v₂) := ⟨α, hnot⟩
    refine ⟨.inl α', T₁.mem_arrowDir.mpr ⟨?_, ?_⟩⟩
    · rw [T₁.mem_nonZeroArrows, T.enSplitLeft_f_inl hadj α']; exact T.mem_nonZeroArrows.mp hα.1
    · rw [T.mem_edges_enSplitLeft_iff hadj (.inl a) (.inl b) (.inl a) (.inr (.inl α')),
        T.cutCellToOrig_inl hadj a, T.cutCellToOrig_inl hadj b, T.cutCellToOrig_inr_inl hadj α']
      exact hα.2

private theorem isSeparatingEdge_enSplitLeft_iff {T : DecoratedTree V A} {v₁ v₂ : V}
    (hv₁ : v₁ ∈ T.sepVerts) (hadj : T.graph.Adj (.inl v₁) (.inl v₂))
    (hnot_sep : ¬ T.IsSeparatingEdge s(.inl v₁, .inl v₂))
    (hempty : T.arrowDir (.inl v₁) s(.inl v₁, .inl v₂) = ∅)
    (a b : T.CutVert (.inl v₁) (.inl v₂)) :
    (T.enSplitLeft hadj).IsSeparatingEdge s(.inl a, .inl b) ↔
      T.IsSeparatingEdge s(.inl a.1, .inl b.1) := by
  let T₁ := T.enSplitLeft hadj
  rw [T₁.isSeparatingEdge_iff, T.isSeparatingEdge_iff]
  constructor
  · rintro ⟨x, y, hxy, heq, hx_ne, hy_ne⟩
    have hxy' : T.graph.Adj (.inl x.1) (.inl y.1) := by
      simpa only [T₁, T.enSplitLeft_def, cutBranch_adj_iff, cutCellToOrig_inl] using hxy
    rw [heq] at hx_ne hy_ne
    rw [T.arrowDir_enSplitLeft_nonempty_iff hadj hempty] at hx_ne
    rw [Sym2.eq_swap, T.arrowDir_enSplitLeft_nonempty_iff hadj hempty] at hy_ne
    have heq' := congrArg (Sym2.map (T.cutCellToOrig hadj)) heq
    simp only [Sym2.map_mk, T.cutCellToOrig_inl] at heq'
    rw [← heq'] at hx_ne
    rw [Sym2.eq_swap (a := Sum.inl y.1) (b := Sum.inl x.1), ← heq'] at hy_ne
    exact ⟨x.1, y.1, hxy', heq', hx_ne, hy_ne⟩
  · rintro ⟨x, y, hxy, heq, hx_ne, hy_ne⟩
    have hse : T.IsSeparatingEdge s(.inl x, .inl y) :=
      (T.isSeparatingEdge_iff _).mpr ⟨x, y, hxy, rfl, heq ▸ hx_ne, heq ▸ hy_ne⟩
    let x' : T.CutVert (.inl v₁) (.inl v₂) :=
      ⟨x, T.mem_sepVerts_cutVert_of_not_sep hv₁ hnot_sep (T.mem_sepVerts_of_isSeparatingEdge hse).1⟩
    let y' : T.CutVert (.inl v₁) (.inl v₂) :=
      ⟨y, T.mem_sepVerts_cutVert_of_not_sep hv₁ hnot_sep (T.mem_sepVerts_of_isSeparatingEdge hse).2⟩
    have hxy' : T₁.graph.Adj (.inl x') (.inl y') := by
      dsimp only [T₁]; rw [T.enSplitLeft_def, cutBranch_adj_iff, cutCellToOrig_inl,
        cutCellToOrig_inl]; exact hxy
    have heq' : (s(.inl a, .inl b) : Sym2 (T.CutVert (.inl v₁) (.inl v₂) ⊕
        (T.CutArrow (.inl v₁) (.inl v₂) ⊕ Unit))) = s(.inl x', .inl y') := by
      apply T.sym2_map_cutCellToOrig_injective hadj
      simpa only [Sym2.map_mk, T.cutCellToOrig_inl] using heq
    rw [heq] at hx_ne hy_ne
    rw [← T.arrowDir_enSplitLeft_nonempty_iff hadj hempty (a := x') (b := y'), ← heq'] at hx_ne
    rw [Sym2.eq_swap (a := Sum.inl x) (b := Sum.inl y),
      ← T.arrowDir_enSplitLeft_nonempty_iff hadj hempty (a := y') (b := x'),
      Sym2.eq_swap (a := Sum.inl y') (b := Sum.inl x'), ← heq'] at hy_ne
    exact ⟨x', y', hxy', heq', hx_ne, hy_ne⟩

private theorem mem_sepVerts_enSplitLeft_iff {T : DecoratedTree V A} {v₁ v₂ : V}
    (hv₁ : v₁ ∈ T.sepVerts) (hadj : T.graph.Adj (.inl v₁) (.inl v₂))
    (hnot_sep : ¬ T.IsSeparatingEdge s(.inl v₁, .inl v₂))
    (hempty : T.arrowDir (.inl v₁) s(.inl v₁, .inl v₂) = ∅)
    (v : T.CutVert (.inl v₁) (.inl v₂)) :
    v ∈ (T.enSplitLeft hadj).sepVerts ↔ v.1 ∈ T.sepVerts := by
  let T₁ := T.enSplitLeft hadj
  rw [T₁.mem_sepVerts, T.mem_sepVerts, T₁.isSeparatingVert_iff, T.isSeparatingVert_iff]
  constructor
  · rintro ⟨_, _, hv', hse'⟩
    obtain ⟨a, b, hab, rfl, ha_ne, hb_ne⟩ := (T₁.isSeparatingEdge_iff _).mp hse'
    have hse := (T.isSeparatingEdge_enSplitLeft_iff hv₁ hadj hnot_sep hempty a b).mp
      ((T₁.isSeparatingEdge_iff _).mpr ⟨a, b, hab, rfl, ha_ne, hb_ne⟩)
    have hadj' : T.graph.Adj (.inl a.1) (.inl b.1) := by
      simpa only [T₁, T.enSplitLeft_def, cutBranch_adj_iff, cutCellToOrig_inl] using hab
    refine ⟨s(.inl a.1, .inl b.1), T.graph.mem_edgeSet.mpr hadj', ?_, hse⟩
    rcases Sym2.mem_iff.mp hv' with h' | h'
    · rw [congrArg Subtype.val (Sum.inl.inj h')]; exact Sym2.mem_mk_left _ _
    · rw [congrArg Subtype.val (Sum.inl.inj h')]; exact Sym2.mem_mk_right _ _
  · rintro ⟨_, _, hv_mem, hse⟩
    obtain ⟨a, b, hab, rfl, ha_ne, hb_ne⟩ := (T.isSeparatingEdge_iff _).mp hse
    have hse_full : T.IsSeparatingEdge s(.inl a, .inl b) :=
      (T.isSeparatingEdge_iff _).mpr ⟨a, b, hab, rfl, ha_ne, hb_ne⟩
    let a' : T.CutVert (.inl v₁) (.inl v₂) := ⟨a, T.mem_sepVerts_cutVert_of_not_sep hv₁ hnot_sep
      (T.mem_sepVerts_of_isSeparatingEdge hse_full).1⟩
    let b' : T.CutVert (.inl v₁) (.inl v₂) := ⟨b, T.mem_sepVerts_cutVert_of_not_sep hv₁ hnot_sep
      (T.mem_sepVerts_of_isSeparatingEdge hse_full).2⟩
    have hse' := (T.isSeparatingEdge_enSplitLeft_iff hv₁ hadj hnot_sep hempty a' b').mpr hse_full
    have hadj' : T₁.graph.Adj (.inl a') (.inl b') := by
      dsimp only [T₁]; rw [T.enSplitLeft_def, cutBranch_adj_iff, cutCellToOrig_inl,
        cutCellToOrig_inl]; exact hab
    refine ⟨s(.inl a', .inl b'), T₁.graph.mem_edgeSet.mpr hadj', ?_, hse'⟩
    rcases Sym2.mem_iff.mp hv_mem with h' | h'
    · rw [show v = a' from Subtype.ext (Sum.inl.inj h')]; exact Sym2.mem_mk_left _ _
    · rw [show v = b' from Subtype.ext (Sum.inl.inj h')]; exact Sym2.mem_mk_right _ _

private theorem pRat_eq_sep_formula_aux :
    ∀ (k : ℕ) {V A : Type u} [Fintype V] [Fintype A] (T : DecoratedTree V A),
      Fintype.card V - T.sepVerts.card = k → T.IsWeaklyPositive → T.sepEdges.Nonempty →
      T.pRat =
        ((RatFunc.X ^ T.omega - 1) * ∏ e ∈ T.sepEdges, (RatFunc.X ^ T.edgeRho e - 1)) /
          ∏ v ∈ T.sepVerts, (RatFunc.X ^ T.vertRho v - 1) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro V A _ _ T hk h hne; classical
    by_cases hk0 : k = 0
    · subst hk0
      have huniv : T.sepVerts = Finset.univ :=
        Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by omega))
      have hsep_edges : T.sepEdges = T.posMultEdges := by
        rw [h.posMultEdges_eq_vertEdges]; ext e
        refine ⟨fun he ↦ T.sepEdges_subset_vertEdges he, fun he ↦ ?_⟩
        rw [T.mem_vertEdges] at he; induction e using Sym2.ind with | _ x y =>
        obtain ⟨a, rfl⟩ := he.2 x (Sym2.mem_mk_left x y)
        obtain ⟨b, rfl⟩ := he.2 y (Sym2.mem_mk_right _ y)
        exact T.mem_sepEdges_of_mem_edges_uniquePath (huniv ▸ Finset.mem_univ a)
          (huniv ▸ Finset.mem_univ b) (T.mem_edges_adj_self he.1)
      rw [T.pRat_def, huniv, hsep_edges]
    · have hsep_ne := T.sepEdges_nonempty_iff_sepVerts_nonempty.mp hne
      have hdiff_ne : (Finset.univ \ T.sepVerts).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        have := Finset.card_le_univ T.sepVerts; have := Finset.card_le_card hemp
        rw [Finset.card_univ] at *; omega
      obtain ⟨z, hz⟩ := hdiff_ne
      obtain ⟨v₁, v₂, hv₁, hv₂, hadj, _, hempty⟩ :=
        T.exists_edge_from_sepVerts_to_notMem_sepVerts hsep_ne (Finset.mem_sdiff.mp hz).2
      have hnot_sep : ¬ T.IsSeparatingEdge s(.inl v₁, .inl v₂) :=
        fun hse ↦ hv₂ (T.mem_sepVerts_of_isSeparatingEdge hse).2
      let T₁ := T.enSplitLeft hadj; let T₂ := T.enSplitRight hadj
      have h₁ := h.enSplitLeft hadj; have h₂ := h.enSplitRight hadj
      have hp_eq : T.pRat = T₁.pRat := by
        have hsplit := T.pRat_enSplitEdge h hadj
        change T.pRat = T.enSplitWRat s(.inl v₁, .inl v₂) * T₁.pRat * T₂.pRat at hsplit
        rwa [T.enSplitWRat_eq_one_of_not_isSeparatingEdge h hadj hnot_sep,
          h₂.pRat_eq_one_of_sepEdges_eq_empty (T.sepEdges_enSplitRight_eq_empty hadj hempty),
          one_mul, mul_one] at hsplit
      have hsepEdge := T.isSeparatingEdge_enSplitLeft_iff hv₁ hadj hnot_sep hempty
      have hsepVert := T.mem_sepVerts_enSplitLeft_iff hv₁ hadj hnot_sep hempty
      have hcut_of : ∀ {w : V}, w ∈ T.sepVerts →
          s(.inl v₁, .inl v₂) ∉ (T.uniquePath (.inl v₁) (.inl w)).edges :=
        fun hw ↦ T.mem_sepVerts_cutVert_of_not_sep hv₁ hnot_sep hw
      have hne₁ : T₁.sepEdges.Nonempty := by
        obtain ⟨e, he⟩ := hne
        obtain ⟨a, b, hab, rfl, ha_ne, hb_ne⟩ :=
          (T.isSeparatingEdge_iff e).mp ((T.mem_sepEdges_iff_isSeparatingEdge).mp he)
        have hse := (T.isSeparatingEdge_iff _).mpr ⟨a, b, hab, rfl, ha_ne, hb_ne⟩
        have hvw := T.mem_sepVerts_of_isSeparatingEdge hse
        exact ⟨s(.inl ⟨a, hcut_of hvw.1⟩, .inl ⟨b, hcut_of hvw.2⟩),
          T₁.mem_sepEdges_iff_isSeparatingEdge.mpr
            ((hsepEdge ⟨a, hcut_of hvw.1⟩ ⟨b, hcut_of hvw.2⟩).mpr hse)⟩
      have hcard_verts : T₁.sepVerts.card = T.sepVerts.card :=
        Finset.card_bij (fun v _ ↦ v.1) (fun v hv ↦ (hsepVert v).mp hv)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun w hw ↦ ⟨⟨w, hcut_of hw⟩, (hsepVert ⟨w, hcut_of hw⟩).mpr hw, rfl⟩)
      have hlt_k : Fintype.card (T.CutVert (.inl v₁) (.inl v₂)) - T₁.sepVerts.card < k := by
        have := T.card_cutVert_lt hadj; have := Finset.card_le_univ T.sepVerts
        have := Finset.card_le_univ T₁.sepVerts; omega
      have hp1 := ih _ hlt_k T₁ rfl h₁ hne₁
      have homega_eq : T₁.omega = T.omega := by
        rw [h₁.omega_eq_gcd_sepVerts hne₁, h.omega_eq_gcd_sepVerts hne]
        refine Nat.dvd_antisymm (Finset.dvd_gcd fun w hw ↦ ?_) (Finset.dvd_gcd fun w hw ↦ ?_)
        · rw [← T.vertRho_enSplitLeft hadj ⟨w, hcut_of hw⟩]
          exact Finset.gcd_dvd ((hsepVert ⟨w, hcut_of hw⟩).mpr hw)
        · rw [T.vertRho_enSplitLeft hadj w]; exact Finset.gcd_dvd ((hsepVert w).mp hw)
      have hprod_verts : (∏ v ∈ T₁.sepVerts, ((RatFunc.X : RatFunc ℚ) ^ T₁.vertRho v - 1)) =
          ∏ v ∈ T.sepVerts, ((RatFunc.X : RatFunc ℚ) ^ T.vertRho v - 1) :=
        Finset.prod_bij (fun v _ ↦ v.1) (fun v hv ↦ (hsepVert v).mp hv)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun w hw ↦ ⟨⟨w, hcut_of hw⟩, (hsepVert ⟨w, hcut_of hw⟩).mpr hw, rfl⟩)
          (fun v _ ↦ by rw [T.vertRho_enSplitLeft hadj v])
      have hprod_edges : (∏ e ∈ T₁.sepEdges, ((RatFunc.X : RatFunc ℚ) ^ T₁.edgeRho e - 1)) =
          ∏ e ∈ T.sepEdges, ((RatFunc.X : RatFunc ℚ) ^ T.edgeRho e - 1) := by
        refine Finset.prod_bij (fun e _ ↦ e.map (T.cutCellToOrig hadj))
          (fun e he ↦ ?_) (fun _ _ _ _ heq ↦ T.sym2_map_cutCellToOrig_injective hadj heq)
          (fun e he ↦ ?_) (fun e he ↦ ?_)
        · obtain ⟨a, b, hab, rfl, ha_ne, hb_ne⟩ :=
            (T₁.isSeparatingEdge_iff _).mp (T₁.mem_sepEdges_iff_isSeparatingEdge.mp he)
          simpa only [Sym2.map_mk, T.cutCellToOrig_inl] using
            T.mem_sepEdges_iff_isSeparatingEdge.mpr
              ((hsepEdge a b).mp ((T₁.isSeparatingEdge_iff _).mpr ⟨a, b, hab, rfl, ha_ne, hb_ne⟩))
        · obtain ⟨a, b, hab, rfl, ha_ne, hb_ne⟩ :=
            (T.isSeparatingEdge_iff _).mp (T.mem_sepEdges_iff_isSeparatingEdge.mp he)
          have hse := (T.isSeparatingEdge_iff _).mpr ⟨a, b, hab, rfl, ha_ne, hb_ne⟩
          have hvw := T.mem_sepVerts_of_isSeparatingEdge hse
          exact ⟨s(.inl ⟨a, hcut_of hvw.1⟩, .inl ⟨b, hcut_of hvw.2⟩),
            T₁.mem_sepEdges_iff_isSeparatingEdge.mpr
              ((hsepEdge ⟨a, hcut_of hvw.1⟩ ⟨b, hcut_of hvw.2⟩).mpr hse), rfl⟩
        · obtain ⟨a, b, hab, rfl, _, _⟩ :=
            (T₁.isSeparatingEdge_iff _).mp (T₁.mem_sepEdges_iff_isSeparatingEdge.mp he)
          rw [Sym2.map_mk, T.edgeRho_enSplitLeft_of_ne_new hadj (by simp) (by simp) hab]
      rw [hp_eq, hp1, homega_eq, hprod_edges, hprod_verts]

/-- Lemma 5.21(b) reduced rational formula for weakly positive trees: when $E_s \neq \varnothing$,
$p(\mathcal{T}) = \frac{\mathfrak{F}(\omega(\mathcal{T})) \prod_{e \in E_s} \mathfrak{F}(\rho_e)}
{\prod_{v \in \mathcal{V}_s} \mathfrak{F}(\rho_v)}$. -/
theorem IsWeaklyPositive.pRat_eq_sep_formula {T : DecoratedTree V A} (h : T.IsWeaklyPositive)
    (hne : T.sepEdges.Nonempty) :
    T.pRat =
      ((RatFunc.X ^ T.omega - 1) * ∏ e ∈ T.sepEdges, (RatFunc.X ^ T.edgeRho e - 1)) /
        ∏ v ∈ T.sepVerts, (RatFunc.X ^ T.vertRho v - 1) :=
  pRat_eq_sep_formula_aux (Fintype.card V - T.sepVerts.card) T rfl h hne

/-- Lemma 5.21(b) reduced rational formula for positive trees: when $E_s \neq \varnothing$,
$p(\mathcal{T}) = \frac{\mathfrak{F}(\omega(\mathcal{T})) \prod_{e \in E_s} \mathfrak{F}(\rho_e)}
{\prod_{v \in \mathcal{V}_s} \mathfrak{F}(\rho_v)}$. -/
theorem pRat_eq_sep_formula (T : DecoratedTree V A) (h : T.IsPositive)
    (hne : T.sepEdges.Nonempty) :
    T.pRat =
      ((RatFunc.X ^ T.omega - 1) * ∏ e ∈ T.sepEdges, (RatFunc.X ^ T.edgeRho e - 1)) /
        ∏ v ∈ T.sepVerts, (RatFunc.X ^ T.vertRho v - 1) :=
  h.isWeaklyPositive.pRat_eq_sep_formula hne

/-- Packaged statement of Lemma 5.21 for weakly positive trees. -/
theorem IsWeaklyPositive.lemma_5_21 {T : DecoratedTree V A} (h : T.IsWeaklyPositive) :
    (T.sepEdges = ∅ ↔ T.sepVerts = ∅) ∧
      T.IsConnectedSubset (Sum.inl '' (T.sepVerts : Set V)) ∧
      (T.sepVerts.Nonempty → T.sepGraph.IsTree) ∧
      (T.sepEdges = ∅ → T.pRat = 1) ∧
      (T.sepEdges.Nonempty →
        T.omega = (by classical exact T.sepVerts.gcd T.vertRho) ∧
        T.pRat =
          ((RatFunc.X ^ T.omega - 1) * ∏ e ∈ T.sepEdges, (RatFunc.X ^ T.edgeRho e - 1)) /
            ∏ v ∈ T.sepVerts, (RatFunc.X ^ T.vertRho v - 1)) :=
  ⟨T.sepEdges_eq_empty_iff_sepVerts_eq_empty, T.isConnectedSubset_sepVerts, T.sepGraph_isTree,
    fun hemp ↦ h.pRat_eq_one_of_sepEdges_eq_empty hemp,
    fun hne ↦ ⟨h.omega_eq_gcd_sepVerts hne, h.pRat_eq_sep_formula hne⟩⟩

/-- Packaged statement of Lemma 5.21 for positive trees. -/
theorem lemma_5_21 (T : DecoratedTree V A) (h : T.IsPositive) :
    (T.sepEdges = ∅ ↔ T.sepVerts = ∅) ∧
      T.IsConnectedSubset (Sum.inl '' (T.sepVerts : Set V)) ∧
      (T.sepVerts.Nonempty → T.sepGraph.IsTree) ∧
      (T.sepEdges = ∅ → T.pRat = 1) ∧
      (T.sepEdges.Nonempty →
        T.omega = (by classical exact T.sepVerts.gcd T.vertRho) ∧
        T.pRat =
          ((RatFunc.X ^ T.omega - 1) * ∏ e ∈ T.sepEdges, (RatFunc.X ^ T.edgeRho e - 1)) /
            ∏ v ∈ T.sepVerts, (RatFunc.X ^ T.vertRho v - 1)) :=
  h.isWeaklyPositive.lemma_5_21

end Lemma521

/-! ### Non-trivial separating-edge positive tree benchmark -/

section Benchmark

private def sepBenchmarkGraph : SimpleGraph (Fin 2 ⊕ Fin 4) :=
  SimpleGraph.fromRel fun x y ↦
    (x = .inl 0 ∧ y = .inl 1) ∨ (x = .inl 0 ∧ y = .inr 0) ∨ (x = .inl 0 ∧ y = .inr 1) ∨
    (x = .inl 1 ∧ y = .inr 2) ∨ (x = .inl 1 ∧ y = .inr 3)

private theorem sepBenchmarkGraph_adj_iff (x y : Fin 2 ⊕ Fin 4) :
    sepBenchmarkGraph.Adj x y ↔
      ((x = .inl 0 ∧ y = .inl 1) ∨ (x = .inl 1 ∧ y = .inl 0)) ∨
      ((x = .inl 0 ∧ y = .inr 0) ∨ (x = .inr 0 ∧ y = .inl 0)) ∨
      ((x = .inl 0 ∧ y = .inr 1) ∨ (x = .inr 1 ∧ y = .inl 0)) ∨
      ((x = .inl 1 ∧ y = .inr 2) ∨ (x = .inr 2 ∧ y = .inl 1)) ∨
      ((x = .inl 1 ∧ y = .inr 3) ∨ (x = .inr 3 ∧ y = .inl 1)) := by
  simp only [sepBenchmarkGraph, SimpleGraph.fromRel_adj, ne_eq]
  constructor
  · rintro ⟨_, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> simp
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;> simp

private theorem sepBenchmarkGraph_adj_inr_iff (α : Fin 4) (w : Fin 2 ⊕ Fin 4) :
    sepBenchmarkGraph.Adj (.inr α) w ↔ w = .inl (if α = 0 ∨ α = 1 then 0 else 1) := by
  fin_cases α <;> rcases w with a | b <;>
    [fin_cases a; fin_cases b; fin_cases a; fin_cases b; fin_cases a; fin_cases b;
      fin_cases a; fin_cases b] <;> rw [sepBenchmarkGraph_adj_iff] <;> decide

private theorem sepBenchmarkGraph_is_tree :
    ∀ x y : Fin 2 ⊕ Fin 4, ∃! p : sepBenchmarkGraph.Walk x y, p.IsPath := by
  rw [existsUnique_isPath_iff_preconnected_and_isAcyclic]
  have h01 : sepBenchmarkGraph.Adj (.inl 0) (.inl 1) := by rw [sepBenchmarkGraph_adj_iff]; simp
  have h0a0 : sepBenchmarkGraph.Adj (.inl 0) (.inr 0) := by rw [sepBenchmarkGraph_adj_iff]; simp
  have h0a1 : sepBenchmarkGraph.Adj (.inl 0) (.inr 1) := by rw [sepBenchmarkGraph_adj_iff]; simp
  have h1a2 : sepBenchmarkGraph.Adj (.inl 1) (.inr 2) := by rw [sepBenchmarkGraph_adj_iff]; simp
  have h1a3 : sepBenchmarkGraph.Adj (.inl 1) (.inr 3) := by rw [sepBenchmarkGraph_adj_iff]; simp
  refine ⟨fun x y ↦ ?_, fun v p hp ↦ ?_⟩
  · have hreach : ∀ z : Fin 2 ⊕ Fin 4, sepBenchmarkGraph.Reachable z (.inl 1) := by
      rintro (i | j)
      · fin_cases i <;> [exact h01.reachable; exact .refl _]
      · fin_cases j <;> [exact h0a0.symm.reachable.trans h01.reachable;
          exact h0a1.symm.reachable.trans h01.reachable;
          exact h1a2.symm.reachable; exact h1a3.symm.reachable]
    exact (hreach x).trans (hreach y).symm
  · have htwo : ∀ x y z : Fin 2 ⊕ Fin 4, sepBenchmarkGraph.Adj x y → sepBenchmarkGraph.Adj x z →
        y ≠ z → x = .inl 0 ∨ x = .inl 1 := by
      rintro (i | j) y z hxy hxz hyz
      · fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
      · exact (hyz (((sepBenchmarkGraph_adj_inr_iff j y).mp hxy).trans
          ((sepBenchmarkGraph_adj_inr_iff j z).mp hxz).symm)).elim
    have hlen := hp.three_le_length
    have hne : ∀ {a b : ℕ}, a < p.length → b < p.length → a ≠ b →
        p.getVert (a + 1) ≠ p.getVert (b + 1) := fun {a b} ha hb hab heq ↦ by
      have helem : ∀ k (hk : k < p.support.tail.length), p.support.tail[k] = p.getVert (k + 1) :=
        fun k _ ↦ by rw [List.getElem_tail, p.support_getElem_eq_getVert]
      rw [← helem a (by simp; omega), ← helem b (by simp; omega)] at heq
      exact hab ((List.Nodup.getElem_inj_iff hp.support_nodup).mp heq)
    have hv0 : p.getVert 0 = p.getVert p.length := by simp
    have h0l : p.getVert 1 ≠ p.getVert p.length := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ p.length)] using
        hne (a := 0) (b := p.length - 1) (by omega) (by omega) (by omega)
    have h1l : p.getVert 2 ≠ p.getVert p.length := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ p.length)] using
        hne (a := 1) (b := p.length - 1) (by omega) (by omega) (by omega)
    have h1p : p.getVert 1 ≠ p.getVert (p.length - 1) := by
      simpa [show p.length - 2 + 1 = p.length - 1 by omega] using
        hne (a := 0) (b := p.length - 2) (by omega) (by omega) (by omega)
    have hu1 := htwo _ (p.getVert 0) (p.getVert 2) (p.adj_getVert_succ (by omega)).symm
      (p.adj_getVert_succ (by omega)) (hv0 ▸ h1l.symm)
    have hu2 := htwo _ (p.getVert 1) (p.getVert 3) (p.adj_getVert_succ (by omega)).symm
      (p.adj_getVert_succ (by omega)) (hne (a := 0) (b := 2) (by omega) (by omega) (by omega))
    have huv := htwo _ (p.getVert 1) (p.getVert (p.length - 1))
      (hv0 ▸ p.adj_getVert_succ (by omega))
      (by have h := (p.adj_getVert_succ (i := p.length - 1) (by omega)).symm
          rwa [Nat.sub_add_cancel (by omega)] at h) h1p
    have h01' := hne (a := 0) (b := 1) (by omega) (by omega) (by omega)
    rcases hu1 with h1 | h1 <;> rcases hu2 with h2 | h2 <;> rcases huv with h3 | h3 <;>
      first | exact h01' (h1.trans h2.symm) | exact h0l (h1.trans h3.symm) |
        exact h1l (h2.trans h3.symm)

private theorem sepBenchmarkGraph_arrow_valency_one (α : Fin 4) :
    Set.ncard (sepBenchmarkGraph.incidenceSet (.inr α)) = 1 := by
  have hs : sepBenchmarkGraph.incidenceSet (.inr α) =
      {s(.inr α, .inl (if α = 0 ∨ α = 1 then 0 else 1))} := by
    ext e; simp only [Set.mem_singleton_iff]; constructor
    · rintro ⟨he, hα⟩
      have hadj : sepBenchmarkGraph.Adj (.inr α) (Sym2.Mem.other hα) :=
        sepBenchmarkGraph.mem_edgeSet.mp ((Sym2.other_spec hα).symm ▸ he)
      rw [← Sym2.other_spec hα, (sepBenchmarkGraph_adj_inr_iff α _).mp hadj]
    · rintro rfl
      exact ⟨sepBenchmarkGraph.mem_edgeSet.mpr
        ((sepBenchmarkGraph_adj_inr_iff α _).mpr rfl), Sym2.mem_mk_left _ _⟩
  change Set.ncard (sepBenchmarkGraph.incidenceSet (.inr α)) = 1; rw [hs, Set.ncard_singleton]

/-- Concrete positive decorated tree with `V = Fin 2`, `A = Fin 4`, arrows `0, 1` attached to
vertex `0`, arrows `2, 3` attached to vertex `1`, edge `{0, 1}`, and all arrow and edge
decorations equal to `1`. -/
noncomputable def sepBenchmark : DecoratedTree (Fin 2) (Fin 4) :=
  DecoratedTree.ofAdjDec sepBenchmarkGraph sepBenchmarkGraph_is_tree
    sepBenchmarkGraph_arrow_valency_one (fun _ ↦ 1) (fun _ _ _ ↦ 1)
    (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl)

@[simp]
theorem sepBenchmark_f (α : Fin 4) : sepBenchmark.f α = 1 := by rfl

@[simp]
theorem sepBenchmark_adjDec {x y : Fin 2 ⊕ Fin 4} (h : sepBenchmark.graph.Adj x y) :
    sepBenchmark.adjDec h = 1 := by
  dsimp only [sepBenchmark]
  exact DecoratedTree.ofAdjDec_adjDec sepBenchmarkGraph sepBenchmarkGraph_is_tree
    sepBenchmarkGraph_arrow_valency_one (fun _ ↦ 1) (fun _ _ _ ↦ 1)
    (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl) h

private theorem sepBenchmark_adj_01 : sepBenchmark.graph.Adj (.inl 0) (.inl 1) := by
  change sepBenchmarkGraph.Adj _ _; rw [sepBenchmarkGraph_adj_iff]; simp
private theorem sepBenchmark_adj_0a0 : sepBenchmark.graph.Adj (.inl 0) (.inr 0) := by
  change sepBenchmarkGraph.Adj _ _; rw [sepBenchmarkGraph_adj_iff]; simp
private theorem sepBenchmark_adj_0a1 : sepBenchmark.graph.Adj (.inl 0) (.inr 1) := by
  change sepBenchmarkGraph.Adj _ _; rw [sepBenchmarkGraph_adj_iff]; simp
private theorem sepBenchmark_adj_1a2 : sepBenchmark.graph.Adj (.inl 1) (.inr 2) := by
  change sepBenchmarkGraph.Adj _ _; rw [sepBenchmarkGraph_adj_iff]; simp
private theorem sepBenchmark_adj_1a3 : sepBenchmark.graph.Adj (.inl 1) (.inr 3) := by
  change sepBenchmarkGraph.Adj _ _; rw [sepBenchmarkGraph_adj_iff]; simp

private theorem sepBenchmark_nonZeroArrows : sepBenchmark.nonZeroArrows = Finset.univ := by
  ext α; simp [sepBenchmark.mem_nonZeroArrows]

private theorem sepBenchmark_xHatVal (u : Fin 2 ⊕ Fin 4) (α : Fin 4) (hne : u ≠ .inr α) :
    sepBenchmark.xHatVal u α hne = 1 := by
  rw [sepBenchmark.xHatVal_eq_f_mul_pathQStar, sepBenchmark_f, sepBenchmark.pathQStar_def,
    Finset.prod_eq_one fun _ _ ↦ by
      rw [sepBenchmark.pathBigQ_def]
      exact Finset.prod_eq_one fun ε _ ↦ by
        rw [sepBenchmark.incDec_eq_adjDec_other ε.2.1 ε.2.2, sepBenchmark_adjDec],
    mul_one]

private theorem sepBenchmark_pVal_eq_card (u : Fin 2 ⊕ Fin 4) (e : Sym2 (Fin 2 ⊕ Fin 4)) :
    sepBenchmark.pVal u e = ((sepBenchmark.arrowDir u e).card : ℤ) := by
  rw [sepBenchmark.pVal_def, Finset.sum_congr rfl (fun α _ ↦ sepBenchmark_xHatVal u α.1 _),
    Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one]

private theorem sepBenchmark_uniquePath_two {x m : Fin 2 ⊕ Fin 4} {α : Fin 4}
    (h1 : sepBenchmark.graph.Adj x m) (h2 : sepBenchmark.graph.Adj m (.inr α))
    (hxα : x ≠ .inr α) : sepBenchmark.uniquePath x (.inr α) = .cons h1 (.cons h2 .nil) := by
  refine sepBenchmark.uniquePath_eq_of_isPath ?_
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons,
    SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
  simp [h1.ne, hxα, h2.ne]

theorem sepBenchmark_isPositive : sepBenchmark.IsPositive := by
  rw [sepBenchmark.isPositive_iff]; refine ⟨⟨0⟩, fun x hx ↦ ?_⟩
  rcases x with v | α
  · rw [sepBenchmark.mult_eq_sum_nonZeroArrows (sepBenchmark.isZeroCell_inl v)]
    have hsum : (∑ α ∈ sepBenchmark.nonZeroArrows.attach,
        sepBenchmark.xVal (.inl v) α.1 (sepBenchmark.ne_inr_of_isZeroCell_of_mem_nonZeroArrows
          (sepBenchmark.isZeroCell_inl v) α.2)) =
        ∑ _ ∈ sepBenchmark.nonZeroArrows.attach, (1 : ℤ) :=
      Finset.sum_congr rfl fun α _ ↦ by
        rw [sepBenchmark.xVal_eq_adjBigQ_mul_xHatVal, sepBenchmark.adjBigQ_def,
          sepBenchmark_xHatVal, mul_one, ← mul_one (1 : ℤ)]
        simp only [mul_one]
        exact Finset.prod_eq_one fun z _ ↦ sepBenchmark_adjDec z.2
    rw [hsum, Finset.sum_const, Finset.card_attach, sepBenchmark_nonZeroArrows]; simp
  · rw [sepBenchmark.isZeroCell_inr, sepBenchmark.mem_zeroArrows, sepBenchmark_f] at hx
    exact absurd hx one_ne_zero

private theorem sepBenchmark_arrowDir_0 :
    sepBenchmark.arrowDir (.inl 0) s(.inl 0, .inl 1) = {2, 3} := by
  ext α; rw [sepBenchmark.mem_arrowDir]; fin_cases α
  · simp [sepBenchmark_nonZeroArrows, sepBenchmark.uniquePath_adj sepBenchmark_adj_0a0]
  · simp [sepBenchmark_nonZeroArrows, sepBenchmark.uniquePath_adj sepBenchmark_adj_0a1]
  · simp [sepBenchmark_nonZeroArrows,
      sepBenchmark_uniquePath_two sepBenchmark_adj_01 sepBenchmark_adj_1a2 Sum.inl_ne_inr]
  · simp [sepBenchmark_nonZeroArrows,
      sepBenchmark_uniquePath_two sepBenchmark_adj_01 sepBenchmark_adj_1a3 Sum.inl_ne_inr]

private theorem sepBenchmark_arrowDir_1 :
    sepBenchmark.arrowDir (.inl 1) s(.inl 0, .inl 1) = {0, 1} := by
  ext α; rw [sepBenchmark.mem_arrowDir]; fin_cases α
  · simp [sepBenchmark_nonZeroArrows, sepBenchmark_uniquePath_two
      sepBenchmark_adj_01.symm sepBenchmark_adj_0a0 Sum.inl_ne_inr, Sym2.eq_swap]
  · simp [sepBenchmark_nonZeroArrows, sepBenchmark_uniquePath_two
      sepBenchmark_adj_01.symm sepBenchmark_adj_0a1 Sum.inl_ne_inr, Sym2.eq_swap]
  · simp [sepBenchmark_nonZeroArrows, sepBenchmark.uniquePath_adj sepBenchmark_adj_1a2]
  · simp [sepBenchmark_nonZeroArrows, sepBenchmark.uniquePath_adj sepBenchmark_adj_1a3]

theorem sepBenchmark_isSeparatingEdge : sepBenchmark.IsSeparatingEdge s(.inl 0, .inl 1) := by
  rw [sepBenchmark.isSeparatingEdge_iff]; refine ⟨0, 1, sepBenchmark_adj_01, rfl, ?_, ?_⟩
  · rw [sepBenchmark_arrowDir_0]; exact ⟨2, by simp⟩
  · rw [sepBenchmark_arrowDir_1]; exact ⟨0, by simp⟩

private theorem sepBenchmark_vertRho_eq_one {v : Fin 2} {α : Fin 4}
    (hadj : sepBenchmark.graph.Adj (.inl v) (.inr α)) : sepBenchmark.vertRho v = 1 := by
  have hdir : sepBenchmark.arrowDir (.inl v) s(.inl v, .inr α) = {α} := by
    ext β; simp only [sepBenchmark.mem_arrowDir, Finset.mem_singleton]
    refine ⟨fun ⟨_, hm⟩ ↦ ?_, ?_⟩
    · have hsupp := (sepBenchmark.uniquePath (.inl v) (.inr β)).snd_mem_support_of_mem_edges hm
      rcases sepBenchmark.eq_endpoints_of_inr_mem_support
          (sepBenchmark.uniquePath_isPath _ _) hsupp with h1 | h2
      · exact (Sum.inl_ne_inr h1.symm).elim
      · exact Sum.inr_injective h2.symm
    · rintro rfl
      refine ⟨sepBenchmark_nonZeroArrows ▸ Finset.mem_univ _, ?_⟩
      rw [sepBenchmark.uniquePath_adj hadj, SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self
  have hp : sepBenchmark.pVal (.inl v) s(.inl v, .inr α) = 1 := by
    rw [sepBenchmark_pVal_eq_card, hdir, Finset.card_singleton]; rfl
  have hedge : sepBenchmark.edgeRho s(.inl v, .inr α) = 1 := by
    rw [sepBenchmark.edgeRho_mk, hp]; simp
  exact Nat.dvd_one.mp (hedge ▸ sepBenchmark.vertRho_dvd_edgeRho_adj hadj)

theorem sepBenchmark_enSplitW_ne_one : sepBenchmark.enSplitW s(.inl 0, .inl 1) ≠ 1 := by
  intro h1
  rw [sepBenchmark_isPositive.enSplitW_eq_one_iff sepBenchmark_adj_01] at h1
  have hedge : sepBenchmark.edgeRho s(.inl 0, .inl 1) = 2 := by
    rw [sepBenchmark.edgeRho_mk, sepBenchmark_pVal_eq_card, sepBenchmark_pVal_eq_card,
      sepBenchmark_arrowDir_0, sepBenchmark_arrowDir_1]
    decide
  have hdir0 : sepBenchmark.dirRho 0 s(.inl 0, .inl 1) = 1 := by
    have h := sepBenchmark.dirRho_dvd_vertRho_of_adj sepBenchmark_adj_01
      (sepBenchmark_isPositive.posMultVerts_eq_univ ▸ Finset.mem_univ 1)
    rw [sepBenchmark_vertRho_eq_one sepBenchmark_adj_1a2] at h; exact Nat.dvd_one.mp h
  have hdir1 : sepBenchmark.dirRho 1 s(.inl 0, .inl 1) = 1 := by
    rw [Sym2.eq_swap]
    have h := sepBenchmark.dirRho_dvd_vertRho_of_adj sepBenchmark_adj_01.symm
      (sepBenchmark_isPositive.posMultVerts_eq_univ ▸ Finset.mem_univ 0)
    rw [sepBenchmark_vertRho_eq_one sepBenchmark_adj_0a0] at h; exact Nat.dvd_one.mp h
  rw [hedge, hdir0, hdir1] at h1
  rcases h1 with h | h <;> exact absurd h (by decide)

theorem sepBenchmark_pRat_ne_one : sepBenchmark.pRat ≠ 1 := by
  intro hp
  have hmem : s(.inl 0, .inl 1) ∈ sepBenchmark.posMultEdges :=
    sepBenchmark_isPositive.posMultEdges_eq_vertEdges ▸
      sepBenchmark.mem_vertEdges_inl.mpr sepBenchmark_adj_01
  exact sepBenchmark_enSplitW_ne_one
    ((sepBenchmark.pRat_eq_one_iff_forall_enSplitW_eq_one sepBenchmark_isPositive).mp hp _ hmem)

end Benchmark

end DecoratedTree

end Papers.arxiv_2409_11559
