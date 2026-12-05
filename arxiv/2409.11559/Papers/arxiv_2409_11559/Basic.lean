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

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2409_11559.Defs

import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!
# Decorated Trees: Path Determinants and Basic Identities

This module develops basic identities for decorated trees under standard Lean axioms, building on
`Papers.arxiv_2409_11559.Defs` and following Cassou-Noguès and Daigle (`arXiv:2409.11559v1`).

## Main declarations

* `Papers.arxiv_2409_11559.DecoratedTree.xVal_eq_adjBigQ_mul_xHatVal`,
  `Papers.arxiv_2409_11559.DecoratedTree.xVal_eq_bigQ_mul_xHatVal`: factorization of
  path-multiplicity weights into complementary endpoint decoration and reduced weight.
* `Papers.arxiv_2409_11559.DecoratedTree.mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal`,
  `Papers.arxiv_2409_11559.DecoratedTree.mult_eq_bigQ_mul_pVal_add_incDec_mul_pStarVal`:
  decomposition of cell multiplicity along an incident edge.
* `Papers.arxiv_2409_11559.DecoratedTree.arrowF_pos`,
  `Papers.arxiv_2409_11559.DecoratedTree.arrowF_eq_one_of_natAbs_eq_one`,
  `Papers.arxiv_2409_11559.DecoratedTree.F_eq_card_nonZeroArrows`: positivity and unit-arrow
  specialization for the GCD invariants $F(\alpha)$ and $F(\mathcal{T})$.
* `Papers.arxiv_2409_11559.DecoratedTree.mult_inl_eq_adjDec_mul_mult_inr`,
  `Papers.arxiv_2409_11559.DecoratedTree.adjDec_dvd_f_of_mult_inl_eq_zero`: dead-end
  multiplicity relation and divisibility at multiplicity-zero vertices.
* `Papers.arxiv_2409_11559.DecoratedTree.pathStartDec`,
  `Papers.arxiv_2409_11559.DecoratedTree.pathEndDec`,
  `Papers.arxiv_2409_11559.DecoratedTree.pathBigQ`,
  `Papers.arxiv_2409_11559.DecoratedTree.pathQStar`,
  `Papers.arxiv_2409_11559.DecoratedTree.pathDet`,
  `Papers.arxiv_2409_11559.DecoratedTree.IsLinearPath`,
  `Papers.arxiv_2409_11559.DecoratedTree.linear_path_mult_det`: path decorations, path
  determinants, linear paths, and the linear path determinant identity.

## Source correspondence

* Factorization of $x_{v, \alpha}$ — `DecoratedTree.xVal_eq_adjBigQ_mul_xHatVal`,
  `DecoratedTree.xVal_eq_bigQ_mul_xHatVal`
* Edge decomposition of $N_x$ — `DecoratedTree.mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal`,
  `DecoratedTree.mult_eq_bigQ_mul_pVal_add_incDec_mul_pStarVal`
* Properties of $F(\alpha)$ and $F(\mathcal{T})$ — `DecoratedTree.arrowF_pos`,
  `DecoratedTree.arrowF_eq_one_of_natAbs_eq_one`, `DecoratedTree.F_eq_card_nonZeroArrows`
* Dead-end multiplicity and vanishing multiplicity divisibility —
  `DecoratedTree.xVal_inl_eq_adjDec_mul_xVal_inr`,
  `DecoratedTree.mult_inl_eq_adjDec_mul_mult_inr`,
  `DecoratedTree.adjDec_dvd_f_of_mult_inl_eq_zero`,
  `DecoratedTree.incDec_dvd_f_of_mult_inl_eq_zero`
* Path decorations, determinants, linear paths, and determinant identity —
  `DecoratedTree.pathStartDec`, `DecoratedTree.pathEndDec`, `DecoratedTree.pathBigQ`,
  `DecoratedTree.pathQStar`, `DecoratedTree.xHatVal_eq_f_mul_pathQStar`,
  `DecoratedTree.pathDet`, `DecoratedTree.IsLinearPath`, `DecoratedTree.linear_path_mult_det`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_11559

universe u v w

namespace DecoratedTree

section WalkHelpers

private theorem eq_firstEdge_of_mem_edges_of_isPath {X : Type*} {G : SimpleGraph X} {x y : X}
    {p : G.Walk x y} (hp : p.IsPath) (hnil : ¬p.Nil) {e : Sym2 X}
    (he : e ∈ p.edges) (hx : x ∈ e) : e = s(x, p.snd) := by
  cases p with
  | nil => exact (hnil .nil).elim
  | cons hadj q =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hq
    · simp
    · exfalso
      have hx_not : x ∉ q.support := (SimpleGraph.Walk.cons_isPath_iff hadj q).mp hp |>.2
      rw [← Sym2.other_spec hx] at hq
      exact hx_not (q.fst_mem_support_of_mem_edges hq)

private theorem fst_edge_mem_edges {X : Type*} {G : SimpleGraph X} {x y : X}
    (p : G.Walk x y) (hnil : ¬p.Nil) : s(x, p.snd) ∈ p.edges :=
  p.edge_firstDart hnil ▸ List.mem_map_of_mem (p.firstDart_mem_darts hnil)

end WalkHelpers

section PathWeightIdentities

variable {V A : Type u} [Fintype V] [Fintype A]

theorem adjDec_congr (T : DecoratedTree V A) {x₁ y₁ x₂ y₂ : V ⊕ A}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (h₁ : T.graph.Adj x₁ y₁) (h₂ : T.graph.Adj x₂ y₂) :
    T.adjDec h₁ = T.adjDec h₂ := by
  subst hx hy
  rfl

/-- Factorization $x_{v,\alpha} = Q(e, v) \hat{x}_{v,\alpha}$ where $e$ is the unique edge in
$\gamma_{v,\alpha}$ incident to $v$, expressed via `adjBigQ`. -/
theorem xVal_eq_adjBigQ_mul_xHatVal (T : DecoratedTree V A) (v : V ⊕ A) (α : A)
    (hne : v ≠ .inr α) :
    T.xVal v α hne =
      T.adjBigQ ((T.uniquePath v (.inr α)).adj_snd (SimpleGraph.Walk.not_nil_of_ne hne)) *
        T.xHatVal v α hne := by
  classical
  let p := T.uniquePath v (.inr α)
  have hp : p.IsPath := T.uniquePath_isPath v (.inr α)
  have hnil : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne hne
  have hadj : T.graph.Adj v p.snd := p.adj_snd hnil
  rw [T.xVal_def, T.xHatVal_def, ← T.bigQ_mk hadj, T.bigQ_def, mul_left_comm]
  congr 1
  let U : Finset { ε : Sym2 (V ⊕ A) // T.IsIncidentToPath p ε } :=
    (Set.toFinite (Set.univ : Set { ε : Sym2 (V ⊕ A) // T.IsIncidentToPath p ε })).toFinset
  rw [← Finset.prod_filter_mul_prod_filter_not U (fun ε ↦ v ∈ ε.1)
    (fun ε ↦ T.pathIncidenceDec hp ε.2)]
  congr 1
  · refine Finset.prod_bij (fun ε hε ↦ ⟨ε.1, ε.2.1, (Finset.mem_filter.mp hε).2⟩)
      (fun ε _ ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact fun heq ↦ ε.2.2.1 (heq ▸ fst_edge_mem_edges p hnil))
      (fun _ _ _ _ heq ↦ Subtype.ext (congrArg (fun x ↦ x.1) heq))
      (fun e' he' ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he'
        have hnot : e'.1 ∉ p.edges := fun hm ↦
          he' (eq_firstEdge_of_mem_edges_of_isPath hp hnil hm e'.2.2)
        exact ⟨⟨e'.1, e'.2.1, hnot, v, p.start_mem_support, e'.2.2⟩,
          by simp [U, e'.2.2], Subtype.ext rfl⟩)
      (fun ε hε ↦ T.pathIncidenceDec_eq_of_mem_support hp ε.2 p.start_mem_support
        (Finset.mem_filter.mp hε).2)
  · refine Finset.prod_bij (fun ε _ ↦ ε)
      (fun ε hε ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact (Finset.mem_filter.mp hε).2)
      (fun _ _ _ _ h ↦ h)
      (fun ε hε ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hε
        exact ⟨ε, Finset.mem_filter.mpr ⟨by simp [U], hε⟩, rfl⟩)
      (fun _ _ ↦ rfl)

/-- Factorization $x_{v,\alpha} = Q(e, v) \hat{x}_{v,\alpha}$ for any edge $e$ of
$\gamma_{v,\alpha}$ incident to $v$. -/
theorem xVal_eq_bigQ_mul_xHatVal (T : DecoratedTree V A) {v : V ⊕ A} {α : A}
    (hne : v ≠ .inr α) {e : Sym2 (V ⊕ A)} (he : e ∈ T.graph.edgeSet)
    (he_path : e ∈ (T.uniquePath v (.inr α)).edges) (hv : v ∈ e) :
    T.xVal v α hne = T.bigQ he hv * T.xHatVal v α hne := by
  have hnil : ¬(T.uniquePath v (.inr α)).Nil := SimpleGraph.Walk.not_nil_of_ne hne
  have he_eq : e = s(v, (T.uniquePath v (.inr α)).snd) :=
    eq_firstEdge_of_mem_edges_of_isPath (T.uniquePath_isPath v (.inr α)) hnil he_path hv
  subst he_eq
  rw [T.bigQ_mk ((T.uniquePath v (.inr α)).adj_snd hnil)]
  exact T.xVal_eq_adjBigQ_mul_xHatVal v α hne

private theorem not_mem_support_of_adj_of_not_mem_edges (T : DecoratedTree V A)
    {u v z : V ⊕ A} (h : T.graph.Adj u v) (hnot : s(u, v) ∉ (T.uniquePath u z).edges) :
    v ∉ (T.uniquePath u z).support ∧
      T.uniquePath v z = .cons h.symm (T.uniquePath u z) ∧
      s(u, v) ∈ (T.uniquePath v z).edges := by
  rcases T.adj_uniquePath_dichotomy h z with ⟨_, _, h1, _⟩ | ⟨hwalk, hv, _, h2⟩
  · exact (hnot h1).elim
  · exact ⟨hv, hwalk, h2⟩

private theorem eq_adj_of_mem_cons_support (T : DecoratedTree V A) {u v z : V ⊕ A}
    (h : T.graph.Adj u v) (hv_supp : v ∉ (T.uniquePath u z).support)
    (hwalk : T.uniquePath v z = .cons h.symm (T.uniquePath u z))
    {ε : Sym2 (V ⊕ A)} (he : ε ∈ T.graph.edgeSet) (hv_mem : v ∈ ε)
    {w : V ⊕ A} (hw_supp : w ∈ (T.uniquePath u z).support) (hw_mem : w ∈ ε) :
    ε = s(u, v) := by
  have hq : (T.uniquePath v z).IsPath := T.uniquePath_isPath v z
  have hq_supp : (T.uniquePath v z).support = v :: (T.uniquePath u z).support := by
    rw [hwalk, SimpleGraph.Walk.support_cons]
  have hw_ne : v ≠ w := fun heq ↦ hv_supp (heq ▸ hw_supp)
  have hε_eq : ε = s(v, w) := by
    rw [← Sym2.other_spec hv_mem]
    have hspec := Sym2.other_spec hv_mem
    rw [← hspec] at hw_mem
    rcases Sym2.mem_iff.mp hw_mem with rfl | rfl
    · exact (hw_ne rfl).elim
    · rfl
  have hadj : T.graph.Adj v w := T.graph.mem_edgeSet.mp (hε_eq ▸ he)
  have hw_u : w = u := by
    have hs := T.isAcyclic.eq_snd_of_adj_start hq hadj (hq_supp ▸ List.mem_cons_of_mem v hw_supp)
    exact hs.trans (by rw [hwalk, SimpleGraph.Walk.snd_cons])
  rw [hε_eq, hw_u, Sym2.eq_swap]

/-- If an edge `e = {u, v}` does not lie on $\gamma_{u,\alpha}$, then $x_{u,\alpha} = q(e, u)
\hat{x}_{v,\alpha}$. -/
theorem xVal_eq_adjDec_mul_xHatVal_of_not_mem_edges (T : DecoratedTree V A)
    {u v : V ⊕ A} (h : T.graph.Adj u v) {α : A} (hu : u ≠ .inr α) (hv : v ≠ .inr α)
    (hnot : s(u, v) ∉ (T.uniquePath u (.inr α)).edges) :
    T.xVal u α hu = T.adjDec h * T.xHatVal v α hv := by
  classical
  obtain ⟨hv_supp, hwalk_v, _⟩ := not_mem_support_of_adj_of_not_mem_edges T h hnot
  let p := T.uniquePath u (.inr α)
  let q := T.uniquePath v (.inr α)
  have hp : p.IsPath := T.uniquePath_isPath u (.inr α)
  have hq : q.IsPath := T.uniquePath_isPath v (.inr α)
  have he_inc : T.IsIncidentToPath p s(u, v) :=
    ⟨T.graph.mem_edgeSet.mpr h, hnot, u, p.start_mem_support, Sym2.mem_mk_left u v⟩
  have he_dec : T.pathIncidenceDec hp he_inc = T.adjDec h := by
    rw [T.pathIncidenceDec_eq_of_mem_support hp he_inc p.start_mem_support (Sym2.mem_mk_left u v),
      T.incDec_mk h]
  rw [T.xVal_def, T.xHatVal_def, mul_left_comm]
  congr 1
  let Up : Finset { ε : Sym2 (V ⊕ A) // T.IsIncidentToPath p ε } :=
    (Set.toFinite (Set.univ : Set { ε : Sym2 (V ⊕ A) // T.IsIncidentToPath p ε })).toFinset
  have hmem_e : (⟨s(u, v), he_inc⟩ : { ε // T.IsIncidentToPath p ε }) ∈ Up := by simp [Up]
  rw [← Finset.mul_prod_erase Up (fun ε ↦ T.pathIncidenceDec hp ε.2) hmem_e, he_dec]
  congr 1
  have hq_edges : q.edges = s(u, v) :: p.edges := by
    change (T.uniquePath v (.inr α)).edges = _
    rw [hwalk_v, SimpleGraph.Walk.edges_cons, Sym2.eq_swap]
  have hq_supp : q.support = v :: p.support := by
    change (T.uniquePath v (.inr α)).support = _
    rw [hwalk_v, SimpleGraph.Walk.support_cons]
  have hnot_q : ∀ {ε : Sym2 (V ⊕ A)}, ε ∈ T.graph.edgeSet → ε ∉ p.edges → ε ≠ s(u, v) →
      ε ∉ q.edges := fun _ hm hne ↦ by
    rw [hq_edges, List.mem_cons]
    rintro (rfl | h0) <;> [exact hne rfl; exact hm h0]
  have hv_not : ∀ {ε : Sym2 (V ⊕ A)}, T.IsIncidentToPath p ε → ε ≠ s(u, v) → v ∉ ε := by
    intro ε hε hne hv_mem
    obtain ⟨w, hw_supp, hw_mem⟩ := hε.2.2
    exact hne (eq_adj_of_mem_cons_support T h hv_supp hwalk_v hε.1 hv_mem hw_supp hw_mem)
  refine Finset.prod_bij
    (fun ε hε ↦ ⟨ε.1, ε.2.1,
      hnot_q ε.2.1 ε.2.2.1 (fun heq ↦ (Finset.mem_erase.mp hε).1 (Subtype.ext heq)),
      ε.2.2.2.choose, hq_supp ▸ List.mem_cons_of_mem v ε.2.2.2.choose_spec.1,
      ε.2.2.2.choose_spec.2⟩)
    (fun ε hε ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact hv_not ε.2 (fun heq ↦ (Finset.mem_erase.mp hε).1 (Subtype.ext heq)))
    (fun _ _ _ _ heq ↦ Subtype.ext (congrArg (fun x ↦ x.1) heq))
    (fun ε hε ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hε
      have hne_e : ε.1 ≠ s(u, v) := fun heq ↦ hε (heq ▸ Sym2.mem_mk_right u v)
      have hnot_p : ε.1 ∉ p.edges := fun hm ↦
        ε.2.2.1 (hq_edges ▸ List.mem_cons_of_mem s(u, v) hm)
      obtain ⟨w, hw_supp, hw_mem⟩ := ε.2.2.2
      rw [hq_supp, List.mem_cons] at hw_supp
      have hw_p : w ∈ p.support := hw_supp.elim (fun h0 ↦ (hε (h0 ▸ hw_mem)).elim) id
      exact ⟨⟨ε.1, ε.2.1, hnot_p, w, hw_p, hw_mem⟩,
        Finset.mem_erase.mpr ⟨fun heq ↦ hne_e (congrArg Subtype.val heq), by simp [Up]⟩,
        Subtype.ext rfl⟩)
    (fun ε _ ↦ by
      obtain ⟨w, hw_supp, hw_mem⟩ := ε.2.2.2
      rw [T.pathIncidenceDec_eq_of_mem_support hp ε.2 hw_supp hw_mem]
      exact (T.pathIncidenceDec_eq_of_mem_support hq _
        (hq_supp ▸ List.mem_cons_of_mem v hw_supp) hw_mem).symm)

end PathWeightIdentities

section Section1Results

variable {V A : Type u} [Fintype V] [Fintype A]

/-- Decomposition of cell multiplicity $N_x$ along an adjacent edge $e = \{x, y\}$:
$N_x = Q(e, x) p(x, e) + q(e, x) p(y, e)$. -/
theorem mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal (T : DecoratedTree V A)
    {x y : V ⊕ A} (h : T.graph.Adj x y) (hx : T.IsZeroCell x) :
    T.mult x = T.adjBigQ h * T.pVal x s(x, y) + T.adjDec h * T.pVal y s(x, y) := by
  classical
  rw [T.mult_eq_sum_nonZeroArrows hx]
  have hpart : T.nonZeroArrows = T.arrowDir x s(x, y) ∪ T.arrowDirCompl x s(x, y) := by
    ext α; simp only [Finset.mem_union, T.mem_arrowDir, T.mem_arrowDirCompl]; tauto
  have hdisj : Disjoint (T.arrowDir x s(x, y)) (T.arrowDirCompl x s(x, y)) := by
    rw [Finset.disjoint_left]; intro α h1 h2
    exact (T.mem_arrowDirCompl.mp h2).2 (T.mem_arrowDir.mp h1).2
  let g : A → ℤ := fun α ↦ if hα : α ∈ T.nonZeroArrows then
    T.xVal x α (T.ne_inr_of_isZeroCell_of_mem_nonZeroArrows hx hα) else 0
  have hbij1 : ∀ (S : Finset A) (hS : ∀ α ∈ S, α ∈ T.nonZeroArrows),
      (∑ α ∈ S.attach, T.xVal x α.1 (T.ne_inr_of_isZeroCell_of_mem_nonZeroArrows hx
        (hS α.1 α.2))) = ∑ α ∈ S, g α := by
    intro S hS
    rw [← Finset.sum_attach S g]
    exact Finset.sum_congr rfl fun α _ ↦ by
      dsimp only [g]
      exact (dite_eq_left_iff.mpr fun hn ↦ (hn (hS α.1 α.2)).elim).symm
  have hsum_split :
      (∑ α ∈ T.nonZeroArrows.attach,
        T.xVal x α.1 (T.ne_inr_of_isZeroCell_of_mem_nonZeroArrows hx α.2)) =
      (∑ α ∈ (T.arrowDir x s(x, y)).attach,
        T.xVal x α.1 (T.ne_inr_of_mem_arrowDir α.2)) +
      (∑ α ∈ (T.arrowDirCompl x s(x, y)).attach,
        T.xVal x α.1 (T.ne_inr_of_isZeroCell_of_mem_nonZeroArrows hx
          (T.mem_arrowDirCompl.mp α.2).1)) := by
    rw [hbij1 T.nonZeroArrows (fun _ h ↦ h),
      congrArg (fun S ↦ ∑ α ∈ S, g α) hpart, Finset.sum_union hdisj,
      ← hbij1 (T.arrowDir x s(x, y)) (fun α h ↦ (T.mem_arrowDir.mp h).1),
      ← hbij1 (T.arrowDirCompl x s(x, y)) (fun α h ↦ (T.mem_arrowDirCompl.mp h).1)]
  rw [hsum_split]
  congr 1
  · rw [T.pVal_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [T.xVal_eq_bigQ_mul_xHatVal (T.ne_inr_of_mem_arrowDir α.2)
      (T.graph.mem_edgeSet.mpr h) (T.mem_arrowDir.mp α.2).2 (Sym2.mem_mk_left x y), T.bigQ_mk h]
  · rw [T.pVal_symm_eq_sum_arrowDirCompl h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ T.xVal_eq_adjDec_mul_xHatVal_of_not_mem_edges h
      (T.ne_inr_of_isZeroCell_of_mem_nonZeroArrows hx (T.mem_arrowDirCompl.mp α.2).1)
      (T.ne_inr_of_mem_arrowDirCompl h α.2) (T.mem_arrowDirCompl.mp α.2).2

/-- Decomposition of cell multiplicity $N_x$ along an incident edge $e$:
$N_x = Q(e, x) p(x, e) + q(e, x) p^*(x, e)$. -/
theorem mult_eq_bigQ_mul_pVal_add_incDec_mul_pStarVal (T : DecoratedTree V A)
    {e : Sym2 (V ⊕ A)} {x : V ⊕ A} (he : e ∈ T.graph.edgeSet)
    (hx_mem : x ∈ e) (hx : T.IsZeroCell x) :
    T.mult x = T.bigQ he hx_mem * T.pVal x e + T.incDec he hx_mem * T.pStarVal he hx_mem := by
  have heq : e = s(x, Sym2.Mem.other hx_mem) := (Sym2.other_spec hx_mem).symm
  have hadj : T.graph.Adj x (Sym2.Mem.other hx_mem) := T.graph.mem_edgeSet.mp (heq ▸ he)
  rw [T.bigQ_eq_adjBigQ_other he hx_mem, T.incDec_eq_adjDec_other he hx_mem,
    T.pStarVal_def he hx_mem, congrArg (T.pVal x) heq,
    congrArg (T.pVal (Sym2.Mem.other hx_mem)) heq]
  exact T.mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal hadj hx

/-- For every nonzero arrow $\alpha \in \mathcal{A} \setminus \mathcal{A}_0$, $F(\alpha) > 0$. -/
theorem arrowF_pos (T : DecoratedTree V A) {α : A} (hα : α ∈ T.nonZeroArrows) :
    0 < T.arrowF α := by
  rw [Nat.pos_iff_ne_zero, ne_eq, T.arrowF_def, Int.gcd_eq_zero_iff]
  rintro ⟨hf, _⟩
  exact T.mem_nonZeroArrows.mp hα hf

/-- If $|f(\alpha)| = 1$, then $F(\alpha) = 1$. -/
theorem arrowF_eq_one_of_natAbs_eq_one (T : DecoratedTree V A) {α : A}
    (hα : (T.f α).natAbs = 1) : T.arrowF α = 1 := by
  rw [T.arrowF_def]
  exact Nat.dvd_one.mp (hα ▸ Int.ofNat_dvd_left.mp
    (Int.gcd_dvd_left (T.f α) (T.pVal (.inr α) (T.arrowEdge α))))

/-- If $f(\alpha) = 1$ or $f(\alpha) = -1$, then $F(\alpha) = 1$. -/
theorem arrowF_eq_one_of_eq_one_or_eq_neg_one (T : DecoratedTree V A) {α : A}
    (hα : T.f α = 1 ∨ T.f α = -1) : T.arrowF α = 1 :=
  T.arrowF_eq_one_of_natAbs_eq_one (by rcases hα with h | h <;> simp [h])

/-- If $f(\alpha) \in \{-1, 0, 1\}$ for all $\alpha \in \mathcal{A}$, then
$F(\mathcal{T}) = |\mathcal{A} \setminus \mathcal{A}_0|$. -/
theorem F_eq_card_nonZeroArrows (T : DecoratedTree V A)
    (hf : ∀ α : A, T.f α = -1 ∨ T.f α = 0 ∨ T.f α = 1) :
    T.F = (T.nonZeroArrows.card : ℤ) := by
  rw [T.F_def]
  have hsum : (∑ α ∈ T.nonZeroArrows, (T.arrowF α : ℤ)) =
      ∑ _α ∈ T.nonZeroArrows, (1 : ℤ) := by
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hne := T.mem_nonZeroArrows.mp hα
    have h1 : T.f α = 1 ∨ T.f α = -1 := by
      rcases hf α with h | h | h
      · exact Or.inr h
      · exact (hne h).elim
      · exact Or.inl h
    rw [T.arrowF_eq_one_of_eq_one_or_eq_neg_one h1]; rfl
  rw [hsum]; simp

/-- Along an edge `{v, α}` incident to an arrow `α`, $x_{v,\beta} = q(\{v,\alpha\}, v)
x_{\alpha,\beta}$ for every arrow `β ≠ α`. -/
theorem xVal_inl_eq_adjDec_mul_xVal_inr (T : DecoratedTree V A) {v : V} {α : A}
    (h : T.graph.Adj (.inl v) (.inr α)) {β : A} (hβ : β ≠ α) :
    T.xVal (.inl v) β Sum.inl_ne_inr =
      T.adjDec h * T.xVal (.inr α) β (Sum.inr_injective.ne hβ.symm) := by
  have hne_αβ : (.inr α : V ⊕ A) ≠ .inr β := Sum.inr_injective.ne hβ.symm
  have hnil : ¬(T.uniquePath (.inr α) (.inr β)).Nil := SimpleGraph.Walk.not_nil_of_ne hne_αβ
  have hsnd : (T.uniquePath (.inr α) (.inr β)).snd = .inl v :=
    (T.adj_inr_iff.mp ((T.uniquePath (.inr α) (.inr β)).adj_snd hnil)).trans
      (T.adj_inr_iff.mp h.symm).symm
  have hmem : s(.inl v, .inr α) ∈ (T.uniquePath (.inr α) (.inr β)).edges := by
    rw [Sym2.eq_swap, ← hsnd]; exact fst_edge_mem_edges _ hnil
  have hnot : s(.inl v, .inr α) ∉ (T.uniquePath (.inl v) (.inr β)).edges := by
    rcases T.adj_uniquePath_dichotomy h (.inr β) with ⟨_, _, _, h2⟩ | ⟨_, _, h1, _⟩
    · exact (h2 hmem).elim
    · exact h1
  rw [T.xVal_eq_adjDec_mul_xHatVal_of_not_mem_edges h Sum.inl_ne_inr hne_αβ hnot,
    T.xVal_eq_adjBigQ_mul_xHatVal (.inr α) β hne_αβ, T.adjBigQ_inr, one_mul]

/-- For a dead end $e = \{v, \alpha\}$ with $v \in \mathcal{V}$ and $\alpha \in \mathcal{A}_0$,
$N_v = q(e, v) N_\alpha$. -/
theorem mult_inl_eq_adjDec_mul_mult_inr (T : DecoratedTree V A) {v : V} {α : A}
    (h : T.graph.Adj (.inl v) (.inr α)) (hα : α ∈ T.zeroArrows) :
    T.mult (.inl v) = T.adjDec h * T.mult (.inr α) := by
  rw [T.mult_eq_sum_nonZeroArrows (T.isZeroCell_inl v),
    T.mult_eq_sum_nonZeroArrows (T.isZeroCell_inr.mpr hα), Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hβα : β.1 ≠ α := fun heq ↦ T.mem_nonZeroArrows.mp β.2 (heq ▸ T.mem_zeroArrows.mp hα)
  exact T.xVal_inl_eq_adjDec_mul_xVal_inr h hβα

/-- If $e = \{v, \alpha\}$ is an edge with $v \in \mathcal{V}$, $\alpha \in \mathcal{A} \setminus
\mathcal{A}_0$, and $N_v = 0$, then $q(e, v) \mid f(\alpha)$. -/
theorem adjDec_dvd_f_of_mult_inl_eq_zero (T : DecoratedTree V A) {v : V} {α : A}
    (h : T.graph.Adj (.inl v) (.inr α)) (hα : α ∈ T.nonZeroArrows)
    (hmult : T.mult (.inl v) = 0) :
    T.adjDec h ∣ T.f α := by
  classical
  have hrem := T.mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal h (T.isZeroCell_inl v)
  rw [hmult] at hrem
  have hdir : T.arrowDir (.inl v) s(.inl v, .inr α) = {α} := by
    ext β; simp only [T.mem_arrowDir, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hm⟩
      have hsupp := (T.uniquePath (.inl v) (.inr β)).snd_mem_support_of_mem_edges hm
      rcases T.eq_endpoints_of_inr_mem_support (T.uniquePath_isPath (.inl v) (.inr β)) hsupp with
        h1 | h2
      · exact (Sum.inl_ne_inr h1.symm).elim
      · exact Sum.inr_injective h2.symm
    · rintro rfl
      exact ⟨hα, by rw [T.uniquePath_adj h, SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self⟩
  have hpval : T.pVal (.inl v) s(.inl v, .inr α) = T.f α := by
    rw [T.pVal_def]
    have hattach : (T.arrowDir (.inl v) s(.inl v, .inr α)).attach =
        {⟨α, hdir ▸ Finset.mem_singleton_self α⟩} := by
      ext ⟨β, hβ⟩; simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      rw [hdir, Finset.mem_singleton] at hβ; exact hβ
    rw [hattach, Finset.sum_singleton, T.xHatVal_def]
    have hemp : (Set.toFinite
        { ε : { ε : Sym2 (V ⊕ A) //
          T.IsIncidentToPath (T.uniquePath (.inl v) (.inr α)) ε } |
          Sum.inl v ∉ ε.1 }).toFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ε hε
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hε
      have hpath : T.uniquePath (.inl v) (.inr α) = .cons h .nil := T.uniquePath_adj h
      obtain ⟨w, hw_supp, hw_mem⟩ := ε.2.2.2
      rw [hpath, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.mem_singleton] at hw_supp
      rcases hw_supp with rfl | rfl
      · exact hε hw_mem
      · have h1 := T.mem_incidenceSet_inr_iff.mp ⟨ε.2.1, hw_mem⟩
        have h2 := T.mem_incidenceSet_inr_iff.mp
          ⟨T.graph.mem_edgeSet.mpr h, Sym2.mem_mk_right (Sum.inl v) (Sum.inr α)⟩
        exact ε.2.2.1 ((h1.trans h2.symm) ▸
          (by rw [hpath, SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self))
    rw [hemp, Finset.prod_empty, mul_one]
  rw [hpval] at hrem
  have hdvd : T.adjDec h ∣ T.adjBigQ h * T.f α :=
    ⟨-T.pVal (.inr α) s(.inl v, .inr α), by
      have heq := eq_neg_of_add_eq_zero_left hrem.symm
      simpa [mul_neg] using heq⟩
  exact (Int.isCoprime_iff_gcd_eq_one.mpr (T.gcd_adjDec_adjBigQ h)).dvd_of_dvd_mul_left hdvd

/-- Edge-set formulation of `adjDec_dvd_f_of_mult_inl_eq_zero`. -/
theorem incDec_dvd_f_of_mult_inl_eq_zero (T : DecoratedTree V A) {e : Sym2 (V ⊕ A)}
    {v : V} {α : A} (he : e ∈ T.graph.edgeSet) (hv : Sum.inl v ∈ e)
    (hα_mem : Sum.inr α ∈ e) (hα : α ∈ T.nonZeroArrows) (hmult : T.mult (.inl v) = 0) :
    T.incDec he hv ∣ T.f α := by
  have he_eq : e = s(.inl v, .inr α) := by
    rw [← Sym2.other_spec hv]
    have hspec := Sym2.other_spec hv
    rw [← hspec] at hα_mem
    rcases Sym2.mem_iff.mp hα_mem with h1 | h2
    · exact (Sum.inl_ne_inr h1.symm).elim
    · rw [h2.symm]
  subst he_eq
  have hadj : T.graph.Adj (.inl v) (.inr α) := T.graph.mem_edgeSet.mp he
  rw [T.incDec_mk hadj]
  exact T.adjDec_dvd_f_of_mult_inl_eq_zero hadj hα hmult

end Section1Results

section PathDeterminants

variable {V A : Type u} [Fintype V] [Fintype A]

/-- First-edge decoration $q(\gamma, x_0) = q(\{x_0, x_1\}, x_0)$ of a non-nil walk `p`. -/
noncomputable def pathStartDec (T : DecoratedTree V A) {x y : V ⊕ A}
    (p : T.graph.Walk x y) (hnil : ¬p.Nil) : ℤ :=
  T.adjDec (p.adj_snd hnil)

theorem pathStartDec_def (T : DecoratedTree V A) {x y : V ⊕ A}
    (p : T.graph.Walk x y) (hnil : ¬p.Nil) :
    T.pathStartDec p hnil = T.adjDec (p.adj_snd hnil) :=
  rfl

/-- Last-edge decoration $q(\gamma, x_n) = q(\{x_{n-1}, x_n\}, x_n)$ of a non-nil walk `p`. -/
noncomputable def pathEndDec (T : DecoratedTree V A) {x y : V ⊕ A}
    (p : T.graph.Walk x y) (hnil : ¬p.Nil) : ℤ :=
  T.adjDec (p.adj_penultimate hnil).symm

theorem pathEndDec_def (T : DecoratedTree V A) {x y : V ⊕ A}
    (p : T.graph.Walk x y) (hnil : ¬p.Nil) :
    T.pathEndDec p hnil = T.adjDec (p.adj_penultimate hnil).symm :=
  rfl

theorem pathStartDec_reverse (T : DecoratedTree V A) {x y : V ⊕ A}
    (p : T.graph.Walk x y) (hnil : ¬p.Nil) :
    T.pathStartDec p.reverse (by simp [hnil]) = T.pathEndDec p hnil := by
  rw [pathStartDec_def, pathEndDec_def]
  exact adjDec_congr T rfl p.snd_reverse _ _

theorem pathEndDec_reverse (T : DecoratedTree V A) {x y : V ⊕ A}
    (p : T.graph.Walk x y) (hnil : ¬p.Nil) :
    T.pathEndDec p.reverse (by simp [hnil]) = T.pathStartDec p hnil := by
  rw [← T.pathStartDec_reverse p.reverse (by simp [hnil])]
  have hgen : ∀ (q : T.graph.Walk x y) (hq : ¬q.Nil), q = p →
      T.pathStartDec q hq = T.pathStartDec p hnil := by rintro q hq rfl; rfl
  exact hgen p.reverse.reverse _ p.reverse_reverse

/-- Complementary path decoration $Q(\gamma, u) = \prod_{\epsilon \in \mathcal{E}(\gamma, u)}
q(\epsilon, u)$, where $\mathcal{E}(\gamma, u)$ is the set of edges of `T` incident to `u` and
not in `p.edges`. -/
noncomputable def pathBigQ (T : DecoratedTree V A) {x y : V ⊕ A}
    (p : T.graph.Walk x y) (u : V ⊕ A) : ℤ :=
  ∏ ε ∈ (Set.toFinite { ε : { ε : Sym2 (V ⊕ A) // ε ∈ T.graph.edgeSet ∧ u ∈ ε } |
    ε.1 ∉ p.edges }).toFinset, T.incDec ε.2.1 ε.2.2

theorem pathBigQ_def (T : DecoratedTree V A) {x y : V ⊕ A}
    (p : T.graph.Walk x y) (u : V ⊕ A) :
    T.pathBigQ p u =
      ∏ ε ∈ (Set.toFinite { ε : { ε : Sym2 (V ⊕ A) // ε ∈ T.graph.edgeSet ∧ u ∈ ε } |
        ε.1 ∉ p.edges }).toFinset, T.incDec ε.2.1 ε.2.2 :=
  rfl

@[simp]
theorem pathBigQ_reverse (T : DecoratedTree V A) {x y : V ⊕ A}
    (p : T.graph.Walk x y) (u : V ⊕ A) :
    T.pathBigQ p.reverse u = T.pathBigQ p u := by
  classical
  simp only [pathBigQ_def]
  exact Finset.prod_congr (by ext ε; simp) fun _ _ ↦ rfl

/-- For a non-nil path `p`, $Q(p, x_0) = Q(\{x_0, x_1\}, x_0)$. -/
theorem pathBigQ_start_eq_adjBigQ (T : DecoratedTree V A) {x y : V ⊕ A}
    {p : T.graph.Walk x y} (hp : p.IsPath) (hnil : ¬p.Nil) :
    T.pathBigQ p x = T.adjBigQ (p.adj_snd hnil) := by
  classical
  rw [T.pathBigQ_def, ← T.bigQ_mk (p.adj_snd hnil), T.bigQ_def]
  refine Finset.prod_congr (by
    ext ε; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun hnot heq ↦ hnot (heq ▸ fst_edge_mem_edges p hnil),
      fun hne hmem ↦ hne (eq_firstEdge_of_mem_edges_of_isPath hp hnil hmem ε.2.2)⟩) fun _ _ ↦ rfl

/-- For a non-nil path `p`, $Q(p, x_n) = Q(\{x_{n-1}, x_n\}, x_n)$. -/
theorem pathBigQ_end_eq_adjBigQ (T : DecoratedTree V A) {x y : V ⊕ A}
    {p : T.graph.Walk x y} (hp : p.IsPath) (hnil : ¬p.Nil) :
    T.pathBigQ p y = T.adjBigQ (p.adj_penultimate hnil).symm := by
  rw [← T.pathBigQ_reverse p y, T.pathBigQ_start_eq_adjBigQ hp.reverse (by simp [hnil])]
  have hgen : ∀ (z : V ⊕ A) (hz : T.graph.Adj y z), z = p.penultimate →
      T.adjBigQ hz = T.adjBigQ (p.adj_penultimate hnil).symm := by rintro z hz rfl; rfl
  exact hgen _ _ p.snd_reverse

/-- If an interior `0`-cell `p.getVert i` ($0 < i < p.\mathrm{length}$) of a path `p` has valency
`2`, then $Q(p, p.\mathrm{getVert}\ i) = 1$. -/
theorem pathBigQ_eq_one_of_valency_eq_two (T : DecoratedTree V A) {x y : V ⊕ A}
    {p : T.graph.Walk x y} (hp : p.IsPath) {i : ℕ} (hi₀ : 0 < i) (hi : i < p.length)
    (hval : T.valency (p.getVert i) = 2) :
    T.pathBigQ p (p.getVert i) = 1 := by
  classical
  let u := p.getVert i; let u₁ := p.getVert (i - 1); let u₂ := p.getVert (i + 1)
  have hadj₁ : T.graph.Adj u₁ u := by
    simpa [Nat.sub_add_cancel hi₀] using p.adj_getVert_succ (i := i - 1) (by omega)
  have hadj₂ : T.graph.Adj u u₂ := p.adj_getVert_succ hi
  have he₁_mem : s(u₁, u) ∈ p.edges := by
    have h := p.getElem_edges (i := i - 1) (by simp; omega)
    rw [Nat.sub_add_cancel hi₀] at h; exact h ▸ List.getElem_mem _
  have he₂_mem : s(u, u₂) ∈ p.edges := (p.getElem_edges (i := i) (by simp; omega)) ▸
    List.getElem_mem _
  have hu₁₂ : u₁ ≠ u₂ := fun heq ↦ by
    have hinj := List.Nodup.getElem_inj_iff hp.support_nodup (i := i - 1) (j := i + 1)
      (hi := by rw [p.length_support]; omega) (hj := by rw [p.length_support]; omega)
    rw [p.support_getElem_eq_getVert, p.support_getElem_eq_getVert] at hinj
    have := hinj.mp heq; omega
  have he_ne : s(u₁, u) ≠ s(u, u₂) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hadj₁.ne h1
    · exact hu₁₂ h1
  have hinc_eq : T.graph.incidenceSet u = {s(u₁, u), s(u, u₂)} := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro e (rfl | rfl)
      · exact ⟨T.graph.mem_edgeSet.mpr hadj₁, Sym2.mem_mk_right u₁ u⟩
      · exact ⟨T.graph.mem_edgeSet.mpr hadj₂, Sym2.mem_mk_left u u₂⟩
    · rw [Set.ncard_pair he_ne, ← T.valency_def, hval]
  rw [T.pathBigQ_def]
  apply Finset.prod_eq_one
  intro ε hε
  exfalso
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hε
  have hm : ε.1 ∈ T.graph.incidenceSet u := ε.2
  rw [hinc_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with h1 | h2 <;> [exact hε (h1 ▸ he₁_mem); exact hε (h2 ▸ he₂_mem)]

/-- The interior complementary product $Q^*(\gamma) = \prod_{0 < i < n} Q(\gamma, x_i)$ of a
walk `p`. -/
noncomputable def pathQStar (T : DecoratedTree V A) {x y : V ⊕ A} (p : T.graph.Walk x y) : ℤ :=
  ∏ i ∈ Finset.Ioo 0 p.length, T.pathBigQ p (p.getVert i)

theorem pathQStar_def (T : DecoratedTree V A) {x y : V ⊕ A} (p : T.graph.Walk x y) :
    T.pathQStar p = ∏ i ∈ Finset.Ioo 0 p.length, T.pathBigQ p (p.getVert i) :=
  rfl

@[simp]
theorem pathQStar_nil (T : DecoratedTree V A) (x : V ⊕ A) :
    T.pathQStar (.nil : T.graph.Walk x x) = 1 := by
  simp [pathQStar_def]

@[simp]
theorem pathQStar_adj (T : DecoratedTree V A) {x y : V ⊕ A} (h : T.graph.Adj x y) :
    T.pathQStar (.cons h .nil) = 1 := by
  rw [pathQStar_def]
  exact Finset.prod_eq_one fun i hi ↦ by
    simp only [Finset.mem_Ioo, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hi
    omega

@[simp]
theorem pathQStar_reverse (T : DecoratedTree V A) {x y : V ⊕ A} (p : T.graph.Walk x y) :
    T.pathQStar p.reverse = T.pathQStar p := by
  rw [pathQStar_def, pathQStar_def, SimpleGraph.Walk.length_reverse]
  refine Finset.prod_bij (fun i _ ↦ p.length - i)
    (fun i hi ↦ by simp only [Finset.mem_Ioo] at hi ⊢; omega)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ by simp only [Finset.mem_Ioo] at hi₁ hi₂; omega)
    (fun j hj ↦ by simp only [Finset.mem_Ioo] at hj; exact ⟨p.length - j,
      by simp only [Finset.mem_Ioo]; omega, by omega⟩)
    (fun i _ ↦ by rw [p.getVert_reverse, T.pathBigQ_reverse])

/-- Reduced path-multiplicity weight expressed via $Q^*$:
$\hat{x}_{v,\alpha} = f(\alpha) Q^*(\gamma_{v,\alpha})$. -/
theorem xHatVal_eq_f_mul_pathQStar (T : DecoratedTree V A) (v : V ⊕ A) (α : A)
    (hne : v ≠ .inr α) :
    T.xHatVal v α hne = T.f α * T.pathQStar (T.uniquePath v (.inr α)) := by
  classical
  let p := T.uniquePath v (.inr α)
  have hp : p.IsPath := T.uniquePath_isPath v (.inr α)
  have hnil : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne hne
  let U : Finset { ε : Sym2 (V ⊕ A) // T.IsIncidentToPath p ε } :=
    (Set.toFinite (Set.univ : Set { ε : Sym2 (V ⊕ A) // T.IsIncidentToPath p ε })).toFinset
  have hQ_eq : ∀ i ∈ Finset.Ioo 0 p.length,
      T.pathBigQ p (p.getVert i) =
        ∏ ε ∈ U.filter (fun ε ↦ p.getVert i ∈ ε.1), T.pathIncidenceDec hp ε.2 := by
    intro i hi
    rw [T.pathBigQ_def]
    refine Finset.prod_bij
      (fun ε hε ↦ ⟨ε.1, ε.2.1,
        by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hε; exact hε,
        p.getVert i, p.getVert_mem_support i, ε.2.2⟩)
      (fun ε _ ↦ by simp [U, ε.2.2])
      (fun _ _ _ _ heq ↦ Subtype.ext (congrArg (fun z ↦ z.1) heq))
      (fun ε hε ↦ ⟨⟨ε.1, ε.2.1, (Finset.mem_filter.mp hε).2⟩,
        by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact ε.2.2.1, Subtype.ext rfl⟩)
      (fun ε _ ↦ (T.pathIncidenceDec_eq_of_mem_support hp _
        (p.getVert_mem_support i) ε.2.2).symm)
  have hdisj : (Finset.Ioo 0 p.length : Set ℕ).PairwiseDisjoint
      (fun i ↦ U.filter (fun ε ↦ p.getVert i ∈ ε.1)) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Ioo] at hi hj
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro ε hε₁ hε₂
    have heq_vert : p.getVert i = p.getVert j :=
      (T.existsUnique_mem_support_of_isIncidentToPath hp ε.2).unique
        ⟨p.getVert_mem_support i, (Finset.mem_filter.mp hε₁).2⟩
        ⟨p.getVert_mem_support j, (Finset.mem_filter.mp hε₂).2⟩
    have hinj := @List.Nodup.getElem_inj_iff _ _ hp.support_nodup i
      (by rw [p.length_support]; omega) j (by rw [p.length_support]; omega)
    rw [p.support_getElem_eq_getVert, p.support_getElem_eq_getVert] at hinj
    exact hij (hinj.mp heq_vert)
  have hbi : (Finset.Ioo 0 p.length).biUnion (fun i ↦ U.filter (fun ε ↦ p.getVert i ∈ ε.1)) =
      U.filter (fun ε ↦ v ∉ ε.1) := by
    ext ε; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro ⟨i, ⟨hi0, hil⟩, hU, himem⟩
      refine ⟨hU, fun hv_mem ↦ ?_⟩
      have h0 := (T.existsUnique_mem_support_of_isIncidentToPath hp ε.2).unique
        ⟨p.getVert_mem_support 0, by simpa using hv_mem⟩ ⟨p.getVert_mem_support i, himem⟩
      have hinj := @List.Nodup.getElem_inj_iff _ _ hp.support_nodup 0
        (by simp) i (by rw [p.length_support]; omega)
      rw [p.support_getElem_eq_getVert, p.support_getElem_eq_getVert] at hinj
      exact hi0.ne (hinj.mp h0)
    · rintro ⟨hU, hv_not⟩
      obtain ⟨w, hw_supp, hw_mem⟩ := ε.2.2.2
      obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hw_supp
      rw [p.support_getElem_eq_getVert] at hi_eq
      have hi0 : 0 < i := by
        by_contra hle
        have hz : i = 0 := by omega
        subst hz
        exact hv_not (by simpa [← hi_eq] using hw_mem)
      have hil : i < p.length := by
        by_contra hge
        rw [p.length_support] at hi_len
        have hl : i = p.length := by omega
        subst hl
        rw [p.getVert_length] at hi_eq
        obtain ⟨u, hu⟩ := T.exists_inl_of_isIncidentToPath_of_not_nil hp hnil ε.2 hw_supp hw_mem
        exact Sum.inl_ne_inr (hi_eq.trans hu).symm
      exact ⟨i, ⟨hi0, hil⟩, hU, hi_eq ▸ hw_mem⟩
  rw [T.xHatVal_def, T.pathQStar_def]
  congr 1
  rw [Finset.prod_congr rfl hQ_eq, ← Finset.prod_biUnion hdisj, hbi]
  refine Finset.prod_bij (fun ε _ ↦ ε)
    (fun ε hε ↦ Finset.mem_filter.mpr
      ⟨by simp [U], by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hε; exact hε⟩)
    (fun _ _ _ _ h ↦ h)
    (fun ε hε ↦ ⟨ε, by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact (Finset.mem_filter.mp hε).2, rfl⟩)
    (fun _ _ ↦ rfl)

/-- The determinant $\det(\gamma) = q(\gamma, x_0) q(\gamma, x_n) - Q^*(\gamma)^2
Q(\gamma, x_0) Q(\gamma, x_n)$ of a non-nil walk `p`. -/
noncomputable def pathDet (T : DecoratedTree V A) {x y : V ⊕ A}
    (p : T.graph.Walk x y) (hnil : ¬p.Nil) : ℤ :=
  T.pathStartDec p hnil * T.pathEndDec p hnil -
    T.pathQStar p ^ 2 * T.pathBigQ p x * T.pathBigQ p y

theorem pathDet_def (T : DecoratedTree V A) {x y : V ⊕ A}
    (p : T.graph.Walk x y) (hnil : ¬p.Nil) :
    T.pathDet p hnil =
      T.pathStartDec p hnil * T.pathEndDec p hnil -
        T.pathQStar p ^ 2 * T.pathBigQ p x * T.pathBigQ p y :=
  rfl

@[simp]
theorem pathDet_adj (T : DecoratedTree V A) {x y : V ⊕ A} (h : T.graph.Adj x y) :
    T.pathDet (.cons h .nil) (by simp) = T.adjDet h := by
  have hp : (SimpleGraph.Walk.cons h .nil).IsPath :=
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [h.ne])
  rw [T.pathDet_def, T.pathStartDec_def, T.pathEndDec_def, T.pathQStar_adj,
    T.pathBigQ_start_eq_adjBigQ hp (by simp), T.pathBigQ_end_eq_adjBigQ hp (by simp), T.adjDet_def]
  simp only [SimpleGraph.Walk.snd_cons, SimpleGraph.Walk.penultimate_cons_nil, one_pow, one_mul]

theorem pathDet_reverse (T : DecoratedTree V A) {x y : V ⊕ A}
    (p : T.graph.Walk x y) (hnil : ¬p.Nil) :
    T.pathDet p.reverse (by simp [hnil]) = T.pathDet p hnil := by
  rw [T.pathDet_def, T.pathDet_def, T.pathStartDec_reverse p hnil, T.pathEndDec_reverse p hnil,
    T.pathQStar_reverse, T.pathBigQ_reverse, T.pathBigQ_reverse]
  ring

/-- A walk `p` is a *linear path* if every interior `0`-cell $x_i$ ($0 < i < n$) has valency `2`. -/
def IsLinearPath (T : DecoratedTree V A) {x y : V ⊕ A} (p : T.graph.Walk x y) : Prop :=
  ∀ i, 0 < i → i < p.length → T.valency (p.getVert i) = 2

theorem isLinearPath_iff (T : DecoratedTree V A) {x y : V ⊕ A} (p : T.graph.Walk x y) :
    T.IsLinearPath p ↔ ∀ i, 0 < i → i < p.length → T.valency (p.getVert i) = 2 :=
  Iff.rfl

@[simp]
theorem isLinearPath_adj (T : DecoratedTree V A) {x y : V ⊕ A} (h : T.graph.Adj x y) :
    T.IsLinearPath (.cons h .nil) := fun i _ hi ↦ by
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hi; omega

theorem isLinearPath_reverse (T : DecoratedTree V A) {x y : V ⊕ A}
    {p : T.graph.Walk x y} (hlin : T.IsLinearPath p) :
    T.IsLinearPath p.reverse := fun i hi₀ hi ↦ by
  rw [SimpleGraph.Walk.length_reverse] at hi; rw [p.getVert_reverse]
  exact hlin (p.length - i) (by omega) (by omega)

/-- On any linear path `p`, $Q^*(p) = 1$. -/
theorem pathQStar_eq_one_of_isLinearPath (T : DecoratedTree V A) {x y : V ⊕ A}
    {p : T.graph.Walk x y} (hp : p.IsPath) (hlin : T.IsLinearPath p) :
    T.pathQStar p = 1 := by
  rw [T.pathQStar_def]
  exact Finset.prod_eq_one fun i hi ↦
    let ⟨h1, h2⟩ := Finset.mem_Ioo.mp hi
    T.pathBigQ_eq_one_of_valency_eq_two hp h1 h2 (hlin i h1 h2)

/-- On a non-nil linear path `p`, $\det(p) = q(e_1, x_0) q(e_n, x_n) - Q(e_1, x_0) Q(e_n, x_n)$. -/
theorem pathDet_of_isLinearPath (T : DecoratedTree V A) {x y : V ⊕ A}
    {p : T.graph.Walk x y} (hp : p.IsPath) (hnil : ¬p.Nil) (hlin : T.IsLinearPath p) :
    T.pathDet p hnil =
      T.adjDec (p.adj_snd hnil) * T.adjDec (p.adj_penultimate hnil).symm -
        T.adjBigQ (p.adj_snd hnil) * T.adjBigQ (p.adj_penultimate hnil).symm := by
  rw [T.pathDet_def, T.pathStartDec_def, T.pathEndDec_def,
    T.pathQStar_eq_one_of_isLinearPath hp hlin,
    T.pathBigQ_start_eq_adjBigQ hp hnil, T.pathBigQ_end_eq_adjBigQ hp hnil, one_pow, one_mul]

private theorem pVal_step_of_valency_two (T : DecoratedTree V A) {x w z : V ⊕ A}
    (hxw : T.graph.Adj x w) (hwz : T.graph.Adj w z) (hxz : x ≠ z) (hw_val : T.valency w = 2) :
    T.pVal x s(x, w) = T.pVal w s(w, z) := by
  classical
  have he_ne : s(x, w) ≠ s(w, z) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hxw.ne h1; exact hxz h1]
  have hinc_eq : T.graph.incidenceSet w = {s(x, w), s(w, z)} := by
    symm; refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro e (rfl | rfl)
      · exact ⟨T.graph.mem_edgeSet.mpr hxw, Sym2.mem_mk_right x w⟩
      · exact ⟨T.graph.mem_edgeSet.mpr hwz, Sym2.mem_mk_left w z⟩
    · rw [Set.ncard_pair he_ne, ← T.valency_def, hw_val]
  have hdir : T.arrowDir x s(x, w) = T.arrowDir w s(w, z) := by
    ext α; simp only [T.mem_arrowDir]
    refine and_congr_right fun _ ↦ ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
    · rcases T.adj_uniquePath_dichotomy hxw (.inr α) with ⟨_, hx_not, _, _⟩ | ⟨_, _, h1, _⟩
      · have hw_ne : w ≠ .inr α := fun heq ↦ by
          have hv := heq ▸ hw_val; rw [T.valency_inr] at hv; omega
        have hnil_w : ¬(T.uniquePath w (.inr α)).Nil := SimpleGraph.Walk.not_nil_of_ne hw_ne
        let u := (T.uniquePath w (.inr α)).snd
        have hwu : T.graph.Adj w u := (T.uniquePath w (.inr α)).adj_snd hnil_w
        have hu_mem : s(w, u) ∈ T.graph.incidenceSet w :=
          ⟨T.graph.mem_edgeSet.mpr hwu, Sym2.mem_mk_left w u⟩
        rw [hinc_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hu_mem
        have hu_eq : u = z := by
          rcases hu_mem with h1 | h2
          · exfalso
            have hu_x : u = x := by
              rcases Sym2.eq_iff.mp h1 with ⟨hwx, _⟩ | ⟨_, hux⟩
              · exact absurd hwx hxw.symm.ne
              · exact hux
            exact hx_not (hu_x ▸ List.mem_of_mem_tail
              ((T.uniquePath w (.inr α)).snd_mem_tail_support hnil_w))
          · rcases Sym2.eq_iff.mp h2 with ⟨_, huz⟩ | ⟨hwz', _⟩
            · exact huz
            · exact absurd hwz' hwz.ne
        rw [← hu_eq]; exact fst_edge_mem_edges (T.uniquePath w (.inr α)) hnil_w
      · exact (h1 hm).elim
    · rcases T.adj_uniquePath_dichotomy hxw (.inr α) with ⟨_, _, h1, _⟩ | ⟨hwalk, hw_not, _, _⟩
      · exact h1
      · exfalso
        have hmem_cons : s(w, z) ∈ s(w, x) :: (T.uniquePath x (.inr α)).edges := by
          simpa [hwalk, SimpleGraph.Walk.edges_cons] using hm
        rcases List.mem_cons.mp hmem_cons with heq | hx_edge
        · exact he_ne (Sym2.eq_swap.trans heq.symm)
        · exact hw_not ((T.uniquePath x (.inr α)).fst_mem_support_of_mem_edges hx_edge)
  have hgen : ∀ (S₁ S₂ : Finset A) (h1 : ∀ α ∈ S₁, x ≠ .inr α)
      (h2 : ∀ α ∈ S₂, w ≠ .inr α), S₁ = S₂ →
      (∀ (α : A) (h₁ : α ∈ S₁) (h₂ : α ∈ S₂),
        T.xHatVal x α (h1 α h₁) = T.xHatVal w α (h2 α h₂)) →
      (∑ α ∈ S₁.attach, T.xHatVal x α.1 (h1 α.1 α.2)) =
        ∑ α ∈ S₂.attach, T.xHatVal w α.1 (h2 α.1 α.2) := by
    rintro S₁ _ h1 h2 rfl hval; exact Finset.sum_congr rfl fun α _ ↦ hval α.1 α.2 α.2
  rw [T.pVal_def, T.pVal_def]
  refine hgen _ _ (fun _ h ↦ T.ne_inr_of_mem_arrowDir h)
    (fun _ h ↦ T.ne_inr_of_mem_arrowDir h) hdir fun α h₁ h₂ ↦ ?_
  rw [T.xHatVal_eq_f_mul_pathQStar, T.xHatVal_eq_f_mul_pathQStar]
  congr 1
  rcases T.adj_uniquePath_dichotomy hxw (.inr α) with ⟨hwalk, hx_not, _, _⟩ | ⟨_, _, h1, _⟩
  · let q := T.uniquePath w (.inr α); let p := T.uniquePath x (.inr α)
    have hq_edges : s(w, z) ∈ q.edges := (T.mem_arrowDir.mp h₂).2
    have hq_nil : ¬q.Nil := fun hnil ↦ by
      cases hq : q with
      | nil => simp [hq] at hq_edges
      | cons _ _ => rw [hq] at hnil; cases hnil
    have hq_pos : 0 < q.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp hq_nil
    have hp_len : p.length = q.length + 1 := by
      change (T.uniquePath x (.inr α)).length = _; rw [hwalk, SimpleGraph.Walk.length_cons]
    have hIoo : Finset.Ioo 0 p.length = insert 1 ((Finset.Ioo 0 q.length).image (· + 1)) := by
      ext k; simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_image, hp_len]
      constructor
      · rintro ⟨hk0, hkl⟩; rcases eq_or_ne k 1 with rfl | hne1
        · exact Or.inl rfl
        · exact Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨j, ⟨hj0, hjl⟩, rfl⟩) <;> omega
    have hp_edges : p.edges = s(x, w) :: q.edges := by
      change (T.uniquePath x (.inr α)).edges = _; rw [hwalk, SimpleGraph.Walk.edges_cons]
    have h1_val : T.pathBigQ p (p.getVert 1) = 1 := by
      have hp1 : p.getVert 1 = w := by
        change (T.uniquePath x (.inr α)).getVert 1 = w
        rw [hwalk, SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]
      rw [hp1, T.pathBigQ_def]
      apply Finset.prod_eq_one; intro ε hε; exfalso
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hε
      have hm : ε.1 ∈ T.graph.incidenceSet w := ε.2
      rw [hinc_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with h1 | h2
      · exact hε (hp_edges ▸ h1 ▸ List.mem_cons_self)
      · exact hε (hp_edges ▸ h2 ▸ List.mem_cons_of_mem s(x, w) hq_edges)
    rw [T.pathQStar_def, hIoo, Finset.prod_insert (by simp), h1_val, one_mul,
      Finset.prod_image (fun a _ b _ h ↦ Nat.succ_injective h), T.pathQStar_def]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ioo] at hj
    have hpj : p.getVert (j + 1) = q.getVert j := by
      change (T.uniquePath x (.inr α)).getVert (j + 1) = q.getVert j
      rw [hwalk, SimpleGraph.Walk.getVert_cons_succ]
    rw [hpj, T.pathBigQ_def, T.pathBigQ_def]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext ε; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have hnot_xw : ε.1 ≠ s(x, w) := fun heq ↦ by
      rcases Sym2.mem_iff.mp (heq ▸ ε.2.2) with hq_x | hq_w
      · exact hx_not (hq_x ▸ q.getVert_mem_support j)
      · have hq0 : q.getVert j = q.getVert 0 := hq_w.trans q.getVert_zero.symm
        have hinj := @List.Nodup.getElem_inj_iff _ _
          (T.uniquePath_isPath w (.inr α)).support_nodup j
          (by rw [SimpleGraph.Walk.length_support]; exact Nat.lt_succ_of_lt hj.2) 0 (by simp)
        rw [q.support_getElem_eq_getVert, q.support_getElem_eq_getVert] at hinj
        exact hj.1.ne' (hinj.mp hq0)
    rw [hp_edges, List.mem_cons]
    exact ⟨fun h hm ↦ h (Or.inr hm), fun h hm ↦ hm.elim hnot_xw h⟩
  · exact (h1 (T.mem_arrowDir.mp h₁).2).elim

private theorem pVal_start_eq_pVal_penultimate_of_isLinearPath (T : DecoratedTree V A) :
    ∀ {x y : V ⊕ A} (p : T.graph.Walk x y),
      p.IsPath → (hnil : ¬p.Nil) → T.IsLinearPath p →
      T.pVal x s(x, p.snd) = T.pVal p.penultimate s(p.penultimate, y)
  | _, _, .nil, _, hnil, _ => (hnil .nil).elim
  | _, _, .cons _ .nil, _, _, _ => rfl
  | x, _, .cons (v := w) h₁ (.cons (v := z) h₂ q), hp, _, hlin => by
    have hq_path := (SimpleGraph.Walk.cons_isPath_iff h₁ (SimpleGraph.Walk.cons h₂ q)).mp hp |>.1
    have hq_lin : T.IsLinearPath (SimpleGraph.Walk.cons h₂ q) := fun i hi₀ hi ↦ by
      have hi' : i + 1 < (SimpleGraph.Walk.cons h₁ (SimpleGraph.Walk.cons h₂ q)).length := by
        simpa [SimpleGraph.Walk.length_cons] using hi
      exact hlin (i + 1) (Nat.succ_pos i) hi'
    have hxz : x ≠ z := fun heq ↦
      ((SimpleGraph.Walk.cons_isPath_iff h₁ (SimpleGraph.Walk.cons h₂ q)).mp hp |>.2)
        (by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ (heq ▸ q.start_mem_support))
    have hstep := T.pVal_step_of_valency_two h₁ h₂ hxz (by simpa using hlin 1 zero_lt_one (by simp))
    have ih := T.pVal_start_eq_pVal_penultimate_of_isLinearPath (SimpleGraph.Walk.cons h₂ q)
      hq_path (by simp) hq_lin
    rw [SimpleGraph.Walk.snd_cons] at ih
    have hpen : (SimpleGraph.Walk.cons h₁ (SimpleGraph.Walk.cons h₂ q)).penultimate =
        (SimpleGraph.Walk.cons h₂ q).penultimate :=
      SimpleGraph.Walk.penultimate_cons_cons h₁ h₂ q
    simpa only [SimpleGraph.Walk.snd_cons, hpen] using hstep.trans ih

/-- Along a linear path $\gamma = \gamma_{v, v'}$ between distinct $v, v' \in \mathcal{V} \cup
\mathcal{A}_0$, the $2 \times 2$ determinant $\det \begin{pmatrix} q(\gamma, v) & Q(\gamma, v') \\
N_v & N_{v'} \end{pmatrix}$ equals $\det(\gamma)\, p(v, e)$, where $e$ is the first edge of
$\gamma$. -/
theorem linear_path_mult_det (T : DecoratedTree V A) {v v' : V ⊕ A}
    (hv : T.IsZeroCell v) (hv' : T.IsZeroCell v') (hne : v ≠ v')
    (hlin : T.IsLinearPath (T.uniquePath v v')) :
    T.pathStartDec (T.uniquePath v v') (SimpleGraph.Walk.not_nil_of_ne hne) * T.mult v' -
      T.pathBigQ (T.uniquePath v v') v' * T.mult v =
        T.pathDet (T.uniquePath v v') (SimpleGraph.Walk.not_nil_of_ne hne) *
          T.pVal v s(v, (T.uniquePath v v').snd) := by
  let γ := T.uniquePath v v'
  have hp : γ.IsPath := T.uniquePath_isPath v v'
  have hnil : ¬γ.Nil := SimpleGraph.Walk.not_nil_of_ne hne
  have h1 : T.graph.Adj v γ.snd := γ.adj_snd hnil
  have h2 : T.graph.Adj v' γ.penultimate := (γ.adj_penultimate hnil).symm
  have hp_eq := T.pVal_start_eq_pVal_penultimate_of_isLinearPath γ hp hnil hlin
  have hp'_eq : T.pVal v' s(v', γ.penultimate) = T.pVal γ.snd s(γ.snd, v) := by
    have hrev := T.pVal_start_eq_pVal_penultimate_of_isLinearPath γ.reverse hp.reverse
      (by simp [hnil]) (T.isLinearPath_reverse hlin)
    have hpen_rev : γ.reverse.penultimate = γ.snd := by
      have h := γ.reverse.snd_reverse; rw [γ.reverse_reverse] at h; exact h.symm
    simpa only [γ.snd_reverse, hpen_rev] using hrev
  have hmv := T.mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal h1 hv
  have hmv' := T.mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal h2 hv'
  rw [Sym2.eq_swap (a := v) (b := γ.snd), ← hp'_eq,
    Sym2.eq_swap (a := v') (b := γ.penultimate)] at hmv
  have h2_swap : s(v', γ.penultimate) = s(γ.penultimate, v') := Sym2.eq_swap
  rw [h2_swap, ← hp_eq] at hmv'
  rw [T.pathBigQ_end_eq_adjBigQ hp hnil, T.pathDet_of_isLinearPath hp hnil hlin,
    T.pathStartDec_def, hmv, hmv', Sym2.eq_swap (a := γ.snd) (b := v)]
  ring

end PathDeterminants

end DecoratedTree

end Papers.arxiv_2409_11559


