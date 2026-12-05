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
public import Papers.arxiv_2409_11559.OutPairs
public import Papers.arxiv_2409_11559.Parity
public import Papers.arxiv_2409_11559.RootedTrees
public import Papers.arxiv_2409_11559.Twisting

import Mathlib.Tactic.Ring

/-!
# Decorated Rooted Trees: Root Branches, Degree, and the Genus Formula

This module formalizes the root-branch trees $\mathcal{T}_i'$ and
$\mathcal{T}_i = (\mathcal{T}_i')^{(\alpha_i)}$ associated with the neighbors of the root $v_0$ of
a decorated rooted tree, the degree $\deg(\mathcal{T}) = N_{v_0}$, the multiplicity sum identity
$N_x + N_x^{(i)} = \phi(v_0, x)\, \deg(\mathcal{T})$, and the genus formula
$g(\mathcal{T}) = \frac{(d - 1)(d - 2)}{2} - \sum_i \delta(\mathcal{T}_i)$ when
$f(\mathcal{A}) \subseteq \{0, 1\}$, proved under standard Lean axioms following Cassou-Noguès and
Daigle (`arXiv:2409.11559v1`).

## Main declarations

* `Papers.arxiv_2409_11559.RootedTree.rootBranchPrime`,
  `Papers.arxiv_2409_11559.RootedTree.isCentral_rootBranchPrime_new`,
  `Papers.arxiv_2409_11559.RootedTree.rootBranch`: cut-branch tree $\mathcal{T}_i'$, centrality
  of $\alpha_i$, and twisted root-branch tree $\mathcal{T}_i = (\mathcal{T}_i')^{(\alpha_i)}$.
* `Papers.arxiv_2409_11559.RootedTree.deg`, `RootedTree.deg_eq_sum_pVal`: degree
  $\deg(\mathcal{T}) = N_{v_0}$ and $\deg(\mathcal{T}) = \sum_i p(v_0, e_i)$.
* `Papers.arxiv_2409_11559.RootedTree.existsUnique_root_neighbor_of_ne_root`,
  `Papers.arxiv_2409_11559.RootedTree.mult_add_mult_rootBranch`: unique root-branch membership
  and $N_x + N_x^{(i)} = \phi(v_0, x)\, \deg(\mathcal{T})$.
* `Papers.arxiv_2409_11559.RootedTree.two_mul_genus_add_two_mul_sum_deltaInv`,
  `Papers.arxiv_2409_11559.RootedTree.genus_eq_deg_choose_sub_sum_deltaInv`,
  `Papers.arxiv_2409_11559.RootedTree.cast_genus_eq_deg_choose_sub_sum_deltaInv_rat`: the genus
  formula for $f(\mathcal{A}) \subseteq \{0, 1\}$ in integer, integer-division, and `ℚ` forms.

## Source correspondence

* Root-branch trees $\mathcal{T}_i'$ and $\mathcal{T}_i$ — `RootedTree.rootBranchPrime`,
  `RootedTree.isCentral_rootBranchPrime_new`, `RootedTree.rootBranch`
* Degree $\deg(\mathcal{T}) = N_{v_0}$ — `RootedTree.deg`, `RootedTree.deg_def`,
  `RootedTree.deg_eq_sum_pVal`
* Branch multiplicity identity — `RootedTree.existsUnique_root_neighbor_of_ne_root`,
  `RootedTree.mult_add_mult_rootBranch`
* Genus formula — `RootedTree.two_mul_genus_add_two_mul_sum_deltaInv`,
  `RootedTree.genus_eq_deg_choose_sub_sum_deltaInv`,
  `RootedTree.cast_genus_eq_deg_choose_sub_sum_deltaInv_rat`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11559

universe u

/-! ### Walk, edge, and parity helpers -/

section Helpers

private theorem sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro a b h; induction a with | h a₁ a₂ => induction b with | h b₁ b₂ =>
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hf h1, hf h2]
  · rw [hf h1, hf h2, Sym2.eq_swap]

private theorem fst_edge_mem_edges {X : Type*} {G : SimpleGraph X} {x y : X}
    (p : G.Walk x y) (hnil : ¬p.Nil) : s(x, p.snd) ∈ p.edges :=
  p.edge_firstDart hnil ▸ List.mem_map_of_mem (p.firstDart_mem_darts hnil)

private theorem last_edge_mem_edges {X : Type*} {G : SimpleGraph X} {x y : X}
    (p : G.Walk x y) (hnil : ¬p.Nil) : s(p.penultimate, y) ∈ p.edges :=
  p.edge_lastDart hnil ▸ List.mem_map_of_mem (p.lastDart_mem_darts hnil)

private theorem penultimate_map {X Y : Type*} {G : SimpleGraph X} {H : SimpleGraph Y}
    (φ : G →g H) {x y : X} (p : G.Walk x y) : (p.map φ).penultimate = φ p.penultimate := by
  simp only [SimpleGraph.Walk.penultimate, SimpleGraph.Walk.length_map,
    SimpleGraph.Walk.getVert_map]

private theorem two_dvd_sub_one_mul_sub_two (d : ℤ) : (2 : ℤ) ∣ (d - 1) * (d - 2) := by
  rcases Int.emod_two_eq_zero_or_one d with hd | hd
  · refine ⟨(d - 1) * (d / 2 - 1), ?_⟩
    have hq : 2 * (d / 2) = d := by omega
    calc (d - 1) * (d - 2) = (d - 1) * (2 * (d / 2) - 2) := by rw [hq]
      _ = 2 * ((d - 1) * (d / 2 - 1)) := by ring
  · refine ⟨(d / 2) * (d - 2), ?_⟩
    have hq : 2 * (d / 2) + 1 = d := by omega
    calc (d - 1) * (d - 2) = (2 * (d / 2) + 1 - 1) * (d - 2) := by rw [hq]
      _ = 2 * (d / 2 * (d - 2)) := by ring

private theorem two_mul_deg_choose (d : ℤ) : 2 * ((d - 1) * (d - 2) / 2) = (d - 1) * (d - 2) := by
  obtain ⟨k, hk⟩ := two_dvd_sub_one_mul_sub_two d; omega

private theorem pVal_arrowEdge_eq_mult {W B : Type u} [Fintype W] [Fintype B]
    (S : DecoratedTree W B) (β : B) : S.pVal (.inr β) (S.arrowEdge β) = S.mult (.inr β) := by
  classical
  have hdir : ∀ γ : B, γ ∈ S.arrowDir (.inr β) (S.arrowEdge β) ↔
      γ ∈ S.nonZeroArrows ∧ (.inr β : W ⊕ B) ≠ .inr γ := by
    intro γ; rw [S.mem_arrowDir]
    refine and_congr_right fun _ ↦ ⟨fun hm h ↦ ?_, fun hne ↦ ?_⟩
    · rw [← h, S.uniquePath_self] at hm; exact List.not_mem_nil hm
    · have hnil : ¬(S.uniquePath (.inr β) (.inr γ)).Nil := SimpleGraph.Walk.not_nil_of_ne hne
      have hsnd : (S.uniquePath (.inr β) (.inr γ)).snd = S.arrowNeighbor β :=
        S.adj_inr_iff.mp ((S.uniquePath (.inr β) (.inr γ)).adj_snd hnil)
      have hm := fst_edge_mem_edges (S.uniquePath (.inr β) (.inr γ)) hnil
      rwa [hsnd, ← S.arrowEdge_def] at hm
  rw [S.pVal_def, S.mult_def]
  refine Finset.sum_bij (fun γ _ ↦ ⟨γ.1, (hdir γ.1).mp γ.2 |>.2⟩)
    (fun γ _ ↦ by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact (hdir γ.1).mp γ.2 |>.1)
    (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq))
    (fun γ hγ ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hγ
      exact ⟨⟨γ.1, (hdir γ.1).mpr ⟨hγ, γ.2⟩⟩, Finset.mem_attach _ _, rfl⟩)
    (fun γ _ ↦ by rw [S.xVal_eq_adjBigQ_mul_xHatVal, S.adjBigQ_inr, one_mul])

private theorem pVal_adj_inr_eq_f {W B : Type u} [Fintype W] [Fintype B]
    (S : DecoratedTree W B) {x : W ⊕ B} (α : B) (h : S.graph.Adj x (.inr α)) :
    S.pVal x s(x, .inr α) = S.f α := by
  classical
  have hall : S.allOutCells x s(x, .inr α) = {.inr α} := by
    ext z; rw [S.mem_allOutCells_iff_eq_or_exists_neighbor h, Finset.mem_singleton]
    exact or_iff_left fun ⟨w, hw, hwx, _⟩ ↦
      hwx ((S.adj_inr_iff.mp hw).trans (S.adj_inr_iff.mp h.symm).symm)
  by_cases hf0 : S.f α = 0
  · have hdir : S.arrowDir x s(x, .inr α) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro β hβ
      obtain ⟨hβ_nz, hβ_edge⟩ := S.mem_arrowDir.mp hβ
      have hm : Sum.inr β ∈ ({.inr α} : Finset (W ⊕ B)) := hall ▸ S.mem_allOutCells.mpr hβ_edge
      exact S.mem_nonZeroArrows.mp hβ_nz (Sum.inr_injective (Finset.mem_singleton.mp hm) ▸ hf0)
    rw [S.pVal_def, hf0]
    exact Finset.sum_eq_zero fun β _ ↦ (Finset.notMem_empty β.1 (hdir ▸ β.2)).elim
  · have hdir : S.arrowDir x s(x, .inr α) = {α} := by
      ext β; rw [S.mem_arrowDir, Finset.mem_singleton]
      refine ⟨fun ⟨_, hm⟩ ↦ Sum.inr_injective
        (Finset.mem_singleton.mp (hall ▸ S.mem_allOutCells.mpr hm)), ?_⟩
      rintro rfl
      exact ⟨S.mem_nonZeroArrows.mpr hf0, S.mem_allOutCells.mp (S.snd_mem_allOutCells h)⟩
    have hattach : (S.arrowDir x s(x, .inr α)).attach =
        {⟨α, hdir ▸ Finset.mem_singleton_self α⟩} := by
      ext ⟨β, hβ⟩
      simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact Finset.mem_singleton.mp (hdir ▸ hβ)
    rw [S.pVal_def, hattach, Finset.sum_singleton, S.xHatVal_eq_f_mul_pathQStar,
      S.uniquePath_adj h, S.pathQStar_adj, mul_one]

private theorem adjDec_mul_mult_sub_adjBigQ_mul_mult {W B : Type u} [Fintype W] [Fintype B]
    (S : DecoratedTree W B) {a b : W ⊕ B} (h : S.graph.Adj a b)
    (ha : S.IsZeroCell a) (hb : S.IsZeroCell b) :
    S.adjDec h * S.mult b - S.adjBigQ h.symm * S.mult a = S.adjDet h * S.pVal a s(a, b) := by
  rw [S.mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal h ha,
    S.mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal h.symm hb,
    Sym2.eq_swap (a := b) (b := a), S.adjDet_def]; ring

end Helpers

/-! ### Root-branch trees $\mathcal{T}_i'$ and $\mathcal{T}_i$, degree, and the genus formula -/

namespace RootedTree

section RootBranchesAndGenus

variable {V A : Type u} [Fintype V] [Fintype A]

/-- Finite-type instance on the subtype of neighbors of `R.root` in `R.tree`. -/
noncomputable scoped instance instFintypeRootNeighbor (R : RootedTree V A) :
    Fintype { y : V ⊕ A // R.tree.graph.Adj (.inl R.root) y } := by
  classical exact Subtype.fintype _

/-- For a neighbor `y` of `R.root`, the pre-twisted root-branch tree $\mathcal{T}_i'$ obtained by
taking the `y`-component of `R.tree` after deleting `{v_0, y}` and attaching a new `0`-arrow
`.inr ()` to `y` with decorations `q({v_0, y}, y)` near `y` and `1` near `.inr ()`. -/
noncomputable def rootBranchPrime (R : RootedTree V A) {y : V ⊕ A}
    (hadj : R.tree.graph.Adj (.inl R.root) y) :
    DecoratedTree (R.tree.CutVert y (.inl R.root)) (R.tree.CutArrow y (.inl R.root) ⊕ Unit) :=
  R.tree.cutBranch hadj.symm 0

theorem rootBranchPrime_def (R : RootedTree V A) {y : V ⊕ A}
    (hadj : R.tree.graph.Adj (.inl R.root) y) :
    R.rootBranchPrime hadj = R.tree.cutBranch hadj.symm 0 := by rfl

/-- Deleting all edges incident to the root $v_0$ cuts out the exact same connected component
around a neighbor $y$ of $v_0$ as deleting $\{y, v_0\}$ alone: a path from $y$ to $x$ avoids
$\{y, v_0\}$ if and only if it avoids $v_0$, equivalently $\{v_0, y\}$ lies on $\gamma_{v_0, x}$. -/
theorem notMem_edges_root_branch_iff (R : RootedTree V A) {y x : V ⊕ A}
    (hadj : R.tree.graph.Adj (.inl R.root) y) :
    s(y, .inl R.root) ∉ (R.tree.uniquePath y x).edges ↔
      s(.inl R.root, y) ∈ (R.tree.uniquePath (.inl R.root) x).edges := by
  rw [R.tree.notMem_edges_uniquePath_iff_mem_allOutCells hadj.symm x, R.tree.mem_allOutCells,
    Sym2.eq_swap]

/-- Every `0`-cell $x \neq v_0$ in a decorated rooted tree `R` belongs to the branch of a unique
neighbor `y` of `R.root`. -/
theorem existsUnique_root_neighbor_of_ne_root (R : RootedTree V A) {x : V ⊕ A}
    (hx : x ≠ .inl R.root) :
    ∃! y : { y : V ⊕ A // R.tree.graph.Adj (.inl R.root) y },
      s(y.1, .inl R.root) ∉ (R.tree.uniquePath y.1 x).edges := by
  let p := R.tree.uniquePath (.inl R.root) x
  have hnil : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne hx.symm
  refine ⟨⟨p.snd, p.adj_snd hnil⟩, (R.notMem_edges_root_branch_iff (p.adj_snd hnil)).mpr
    (fst_edge_mem_edges p hnil), fun z hz ↦ Subtype.ext ?_⟩
  have hz_mem := (R.notMem_edges_root_branch_iff z.2).mp hz
  by_contra hne
  exact Finset.disjoint_left.mp (R.tree.disjoint_allOutCells_of_ne z.2 (p.adj_snd hnil) hne)
    (R.tree.mem_allOutCells.mpr hz_mem) (R.tree.mem_allOutCells.mpr (fst_edge_mem_edges p hnil))

/-- The newly attached `0`-arrow `.inr (.inr ())` is central in `R.rootBranchPrime hadj`. -/
theorem isCentral_rootBranchPrime_new (R : RootedTree V A) {y : V ⊕ A}
    (hadj : R.tree.graph.Adj (.inl R.root) y) :
    (R.rootBranchPrime hadj).IsCentral (.inr (.inr ())) := by
  rw [R.rootBranchPrime_def, DecoratedTree.isCentral_iff]
  intro w hne
  let T' := R.tree.cutBranch hadj.symm 0
  let ψ := R.tree.cutCellToOrig hadj.symm
  have hψ_inj : Function.Injective ψ := R.tree.cutCellToOrig_injective hadj.symm
  let p' := T'.uniquePath (.inr (.inr ())) (.inl w)
  have hnil' : ¬p'.Nil := SimpleGraph.Walk.not_nil_of_ne hne
  have hne_orig : (.inl R.root : V ⊕ A) ≠ .inl w.1 := fun heq ↦
    hne (hψ_inj (by simpa [ψ] using heq))
  let p := R.tree.uniquePath (.inl R.root) (.inl w.1)
  have hnil : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne hne_orig
  have hpen : ψ p'.penultimate = p.penultimate := by
    have hp_pen := congrArg SimpleGraph.Walk.penultimate
      (R.tree.cutBranch_uniquePath_map hadj.symm 0 (.inr (.inr ())) (.inl w))
    simp only [penultimate_map, R.tree.cutBranchHom_coe] at hp_pen; exact hp_pen
  obtain ⟨hge_root, huniq_root⟩ := (R.tree.satisfiesPlus_iff_adj p hnil).mp
    ((R.tree.isCentral_iff (.inl R.root)).mp R.isCentral_root w.1 hne_orig)
  rw [T'.satisfiesPlus_iff_adj p' hnil']
  refine ⟨fun z' hz' hz'_ne ↦ ?_, fun z₁' z₂' hz₁' hz₂' hne₁ hne₂ hlt₁ hlt₂ ↦ ?_⟩
  · have hz_orig := (R.tree.cutBranch_adj_iff hadj.symm 0 (.inl w) z').mp hz'
    rw [R.tree.cutBranch_adjDec_of_ne_new hadj.symm 0 Sum.inl_ne_inr hz']
    exact hge_root (ψ z') hz_orig fun heq ↦ hz'_ne (hψ_inj (heq.trans hpen.symm))
  · have hz₁_orig := (R.tree.cutBranch_adj_iff hadj.symm 0 (.inl w) z₁').mp hz₁'
    have hz₂_orig := (R.tree.cutBranch_adj_iff hadj.symm 0 (.inl w) z₂').mp hz₂'
    rw [R.tree.cutBranch_adjDec_of_ne_new hadj.symm 0 Sum.inl_ne_inr hz₁'] at hlt₁
    rw [R.tree.cutBranch_adjDec_of_ne_new hadj.symm 0 Sum.inl_ne_inr hz₂'] at hlt₂
    exact hψ_inj (huniq_root (ψ z₁') (ψ z₂') hz₁_orig hz₂_orig
      (fun heq ↦ hne₁ (hψ_inj (heq.trans hpen.symm)))
      (fun heq ↦ hne₂ (hψ_inj (heq.trans hpen.symm))) hlt₁ hlt₂)

/-- The root-branch decorated tree $\mathcal{T}_i = (\mathcal{T}_i')^{(\alpha_i)} \in \mathbf{DT}$
associated with a neighbor `y` of `R.root`. -/
noncomputable def rootBranch (R : RootedTree V A) {y : V ⊕ A}
    (hadj : R.tree.graph.Adj (.inl R.root) y) :
    DecoratedTree (R.tree.CutVert y (.inl R.root)) (R.tree.CutArrow y (.inl R.root) ⊕ Unit) :=
  (R.rootBranchPrime hadj).twistTree (.inr (.inr ())) (R.isCentral_rootBranchPrime_new hadj)

theorem rootBranch_def (R : RootedTree V A) {y : V ⊕ A}
    (hadj : R.tree.graph.Adj (.inl R.root) y) :
    R.rootBranch hadj =
      (R.rootBranchPrime hadj).twistTree (.inr (.inr ()))
        (R.isCentral_rootBranchPrime_new hadj) := by rfl

@[simp] theorem rootBranchPrime_graph (R : RootedTree V A) {y : V ⊕ A}
    (hadj : R.tree.graph.Adj (.inl R.root) y) :
    (R.rootBranchPrime hadj).graph = R.tree.graph.comap (R.tree.cutCellToOrig hadj.symm) := by
  rw [R.rootBranchPrime_def, R.tree.cutBranch_graph]

@[simp] theorem rootBranch_graph (R : RootedTree V A) {y : V ⊕ A}
    (hadj : R.tree.graph.Adj (.inl R.root) y) :
    (R.rootBranch hadj).graph = R.tree.graph.comap (R.tree.cutCellToOrig hadj.symm) := by
  rw [R.rootBranch_def, DecoratedTree.twistTree_graph, R.rootBranchPrime_graph]

theorem rootBranch_adj_iff (R : RootedTree V A) {y : V ⊕ A}
    (hadj : R.tree.graph.Adj (.inl R.root) y)
    {a b : R.tree.CutVert y (.inl R.root) ⊕ (R.tree.CutArrow y (.inl R.root) ⊕ Unit)} :
    (R.rootBranch hadj).graph.Adj a b ↔ (R.rootBranchPrime hadj).graph.Adj a b :=
  DecoratedTree.twistTree_adj_iff _ _ _

@[simp] theorem rootBranchPrime_f_inl (R : RootedTree V A) {y : V ⊕ A}
    (hadj : R.tree.graph.Adj (.inl R.root) y) (α : R.tree.CutArrow y (.inl R.root)) :
    (R.rootBranchPrime hadj).f (.inl α) = R.tree.f α.1 := by
  rw [R.rootBranchPrime_def, R.tree.cutBranch_f_inl]

@[simp] theorem rootBranchPrime_f_inr (R : RootedTree V A) {y : V ⊕ A}
    (hadj : R.tree.graph.Adj (.inl R.root) y) (u : Unit) :
    (R.rootBranchPrime hadj).f (.inr u) = 0 := by
  rw [R.rootBranchPrime_def, R.tree.cutBranch_f_inr]

@[simp] theorem rootBranch_f_inl (R : RootedTree V A) {y : V ⊕ A}
    (hadj : R.tree.graph.Adj (.inl R.root) y) (α : R.tree.CutArrow y (.inl R.root)) :
    (R.rootBranch hadj).f (.inl α) = R.tree.f α.1 := by
  rw [R.rootBranch_def, DecoratedTree.twistTree_f, R.rootBranchPrime_f_inl]

@[simp] theorem rootBranch_f_inr (R : RootedTree V A) {y : V ⊕ A}
    (hadj : R.tree.graph.Adj (.inl R.root) y) (u : Unit) :
    (R.rootBranch hadj).f (.inr u) = 0 := by
  rw [R.rootBranch_def, DecoratedTree.twistTree_f, R.rootBranchPrime_f_inr]

@[simp] theorem rootBranch_valency_liftCutCell (R : RootedTree V A) {y x : V ⊕ A}
    (hadj : R.tree.graph.Adj (.inl R.root) y)
    (hx : s(y, .inl R.root) ∉ (R.tree.uniquePath y x).edges) :
    (R.rootBranch hadj).valency (R.tree.liftCutCell x hx) = R.tree.valency x := by
  rw [R.rootBranch_def, DecoratedTree.twistTree_valency, R.rootBranchPrime_def,
    R.tree.cutBranch_valency_liftCutCell]

theorem rootBranch_valency_new (R : RootedTree V A) {y : V ⊕ A}
    (hadj : R.tree.graph.Adj (.inl R.root) y) :
    (R.rootBranch hadj).valency (.inr (.inr ())) = 1 :=
  (R.rootBranch hadj).valency_inr (.inr ())

/-- The directional sum $p_i(\alpha_i, \epsilon_i)$ at the new arrow `.inr (.inr ())` in
`R.rootBranch hadj` equals $p(v_0, e_i)$ in `R.tree`. -/
theorem rootBranch_pVal_new (R : RootedTree V A) {y : V ⊕ A}
    (hadj : R.tree.graph.Adj (.inl R.root) y) :
    (R.rootBranch hadj).pVal (.inr (.inr ())) s(.inr (.inr ()), R.tree.cutAnchor hadj.symm) =
      R.tree.pVal (.inl R.root) s(.inl R.root, y) := by
  rw [R.rootBranch_def, DecoratedTree.twistTree_pVal_self _ _ _ (Sym2.mem_mk_left _ _),
    R.rootBranchPrime_def, R.tree.cutBranch_pVal_new hadj.symm 0,
    Sym2.eq_swap (a := y) (b := .inl R.root)]

/-- The multiplicity $N^{(i)}_{\alpha_i}$ of the new `0`-arrow `.inr (.inr ())` in
`R.rootBranch hadj` equals $p(v_0, e_i)$ in `R.tree`. -/
@[simp] theorem rootBranch_mult_new (R : RootedTree V A) {y : V ⊕ A}
    (hadj : R.tree.graph.Adj (.inl R.root) y) :
    (R.rootBranch hadj).mult (.inr (.inr ())) = R.tree.pVal (.inl R.root) s(.inl R.root, y) := by
  have hadj_new : (R.rootBranch hadj).graph.Adj (.inr (.inr ())) (R.tree.cutAnchor hadj.symm) := by
    rw [R.rootBranch_def, DecoratedTree.twistTree_adj_iff, R.rootBranchPrime_def]
    exact (R.tree.cutBranch_adj_anchor_new hadj.symm 0).symm
  have hedge : (R.rootBranch hadj).arrowEdge (.inr ()) =
      s(.inr (.inr ()), R.tree.cutAnchor hadj.symm) := by
    rw [(R.rootBranch hadj).arrowEdge_def, ← (R.rootBranch hadj).adj_inr_iff.mp hadj_new]
  rw [← pVal_arrowEdge_eq_mult (R.rootBranch hadj) (.inr ()), hedge, R.rootBranch_pVal_new]

/-! ### Degree $\deg(\mathcal{T}) = N_{v_0}$ of a decorated rooted tree -/

/-- The degree $\deg(\mathcal{T}) = N_{v_0}$ of a decorated rooted tree `R`. -/
noncomputable def deg (R : RootedTree V A) : ℤ := R.tree.mult (.inl R.root)

theorem deg_def (R : RootedTree V A) : R.deg = R.tree.mult (.inl R.root) := by rfl

/-- Every complementary edge decoration $Q(e, v_0)$ at the root equals `1`. -/
@[simp] theorem adjBigQ_root (R : RootedTree V A) {y : V ⊕ A}
    (h : R.tree.graph.Adj (.inl R.root) y) : R.tree.adjBigQ h = 1 := by
  rw [R.tree.adjBigQ_def]; exact Finset.prod_eq_one fun z _ ↦ R.adjDec_root z.2

private theorem nonZeroArrows_eq_biUnion_root_neighbors [DecidableEq A] (R : RootedTree V A) :
    R.tree.nonZeroArrows =
      (Finset.univ : Finset { y : V ⊕ A // R.tree.graph.Adj (.inl R.root) y }).biUnion
        (fun y ↦ R.tree.arrowDir (.inl R.root) s(.inl R.root, y.1)) := by
  ext α; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, R.tree.mem_arrowDir]
  refine ⟨fun hα ↦ ?_, fun ⟨_, hα, _⟩ ↦ hα⟩
  let p := R.tree.uniquePath (.inl R.root) (.inr α)
  have hnil : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne Sum.inl_ne_inr
  exact ⟨⟨p.snd, p.adj_snd hnil⟩, hα, fst_edge_mem_edges p hnil⟩

private theorem pairwiseDisjoint_arrowDir_root_neighbors (R : RootedTree V A) :
    ((Finset.univ : Finset { y : V ⊕ A // R.tree.graph.Adj (.inl R.root) y }) :
      Set { y : V ⊕ A // R.tree.graph.Adj (.inl R.root) y }).PairwiseDisjoint
        (fun y ↦ R.tree.arrowDir (.inl R.root) s(.inl R.root, y.1)) := by
  intro y₁ _ y₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro α hα₁ hα₂
  exact Finset.disjoint_left.mp
    (R.tree.disjoint_allOutCells_of_ne y₁.2 y₂.2 (Subtype.val_injective.ne hne))
    (R.tree.mem_allOutCells.mpr (R.tree.mem_arrowDir.mp hα₁).2)
    (R.tree.mem_allOutCells.mpr (R.tree.mem_arrowDir.mp hα₂).2)

/-- Decomposition $\deg(\mathcal{T}) = \sum_{y \sim v_0} p(v_0, \{v_0, y\})$ of the degree of `R`
across the neighbors of `R.root`. -/
theorem deg_eq_sum_pVal (R : RootedTree V A) :
    R.deg = ∑ y : { y : V ⊕ A // R.tree.graph.Adj (.inl R.root) y },
      R.tree.pVal (.inl R.root) s(.inl R.root, y.1) := by
  classical
  rw [R.deg_def, R.tree.mult_eq_sum_nonZeroArrows (R.tree.isZeroCell_inl R.root)]
  let g : A → ℤ := fun α ↦ R.tree.f α * R.tree.pathQStar (R.tree.uniquePath (.inl R.root) (.inr α))
  have hlhs : (∑ α ∈ R.tree.nonZeroArrows.attach,
      R.tree.xVal (.inl R.root) α.1
        (R.tree.ne_inr_of_isZeroCell_of_mem_nonZeroArrows
          (R.tree.isZeroCell_inl R.root) α.2)) = ∑ α ∈ R.tree.nonZeroArrows, g α := by
    rw [← Finset.sum_attach R.tree.nonZeroArrows g]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [R.tree.xVal_eq_adjBigQ_mul_xHatVal, R.adjBigQ_root, one_mul,
      R.tree.xHatVal_eq_f_mul_pathQStar]
  have hrhs : ∀ y : { y : V ⊕ A // R.tree.graph.Adj (.inl R.root) y },
      R.tree.pVal (.inl R.root) s(.inl R.root, y.1) =
        ∑ α ∈ R.tree.arrowDir (.inl R.root) s(.inl R.root, y.1), g α := fun y ↦ by
    rw [R.tree.pVal_def, ← Finset.sum_attach _ g]
    exact Finset.sum_congr rfl fun α _ ↦ R.tree.xHatVal_eq_f_mul_pathQStar _ _ _
  rw [hlhs, R.nonZeroArrows_eq_biUnion_root_neighbors,
    Finset.sum_biUnion R.pairwiseDisjoint_arrowDir_root_neighbors]
  exact Finset.sum_congr rfl fun y _ ↦ (hrhs y).symm

private theorem deg_eq_pVal_add_pVal (R : RootedTree V A) {y : V ⊕ A}
    (hadj : R.tree.graph.Adj (.inl R.root) y) :
    R.deg = R.tree.pVal (.inl R.root) s(.inl R.root, y) + R.tree.pVal y s(.inl R.root, y) := by
  rw [R.deg_def, R.tree.mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal hadj
    (R.tree.isZeroCell_inl R.root), R.adjBigQ_root hadj, R.adjDec_root hadj, one_mul, one_mul]

/-! ### Branch multiplicity identity $N_x + N_x^{(i)} = \phi(v_0, x)\, \deg(\mathcal{T})$ -/

private theorem mem_edges_rootBranchPrime_uniquePath_iff (R : RootedTree V A) {y : V ⊕ A}
    (hadj : R.tree.graph.Adj (.inl R.root) y)
    (a b c d : R.tree.CutVert y (.inl R.root) ⊕ (R.tree.CutArrow y (.inl R.root) ⊕ Unit)) :
    s(c, d) ∈ ((R.rootBranchPrime hadj).uniquePath a b).edges ↔
      s(R.tree.cutCellToOrig hadj.symm c, R.tree.cutCellToOrig hadj.symm d) ∈
        (R.tree.uniquePath (R.tree.cutCellToOrig hadj.symm a)
          (R.tree.cutCellToOrig hadj.symm b)).edges := by
  rw [R.rootBranchPrime_def]
  have hmap : List.map (Sym2.map (R.tree.cutCellToOrig hadj.symm))
      ((R.tree.cutBranch hadj.symm 0).uniquePath a b).edges =
      (R.tree.uniquePath (R.tree.cutCellToOrig hadj.symm a)
        (R.tree.cutCellToOrig hadj.symm b)).edges := by
    have h := congrArg SimpleGraph.Walk.edges (R.tree.cutBranch_uniquePath_map hadj.symm 0 a b)
    simp only [SimpleGraph.Walk.edges_map, R.tree.cutBranchHom_coe] at h
    exact h
  rw [← hmap, List.mem_map]
  refine ⟨fun hm ↦ ⟨s(c, d), hm, rfl⟩, fun ⟨e₀, he₀, heq⟩ ↦ ?_⟩
  have heq' : Sym2.map (R.tree.cutCellToOrig hadj.symm) e₀ =
      Sym2.map (R.tree.cutCellToOrig hadj.symm) s(c, d) := heq
  exact sym2_map_injective (R.tree.cutCellToOrig_injective hadj.symm) heq' ▸ he₀

private theorem isZeroCell_rootBranch_liftCutCell (R : RootedTree V A) {y x : V ⊕ A}
    (hadj : R.tree.graph.Adj (.inl R.root) y) (hx0 : R.tree.IsZeroCell x)
    (hx : s(y, .inl R.root) ∉ (R.tree.uniquePath y x).edges) :
    (R.rootBranch hadj).IsZeroCell (R.tree.liftCutCell x hx) := by
  rcases x with v | α
  · exact (R.rootBranch hadj).isZeroCell_inl (⟨v, hx⟩ : R.tree.CutVert y (.inl R.root))
  · let α' : R.tree.CutArrow y (.inl R.root) := ⟨α, hx⟩
    change (R.rootBranch hadj).IsZeroCell (.inr (.inl α'))
    rw [(R.rootBranch hadj).isZeroCell_inr, (R.rootBranch hadj).mem_zeroArrows, R.rootBranch_f_inl]
    exact R.tree.mem_zeroArrows.mp (R.tree.isZeroCell_inr.mp hx0)

private theorem rootBranchPrime_pVal_liftCutCell (R : RootedTree V A) {y x : V ⊕ A}
    (hadj : R.tree.graph.Adj (.inl R.root) y) {u₀ : V}
    (hu : s(y, .inl R.root) ∉ (R.tree.uniquePath y (.inl u₀)).edges)
    (hx : s(y, .inl R.root) ∉ (R.tree.uniquePath y x).edges)
    (hux : R.tree.graph.Adj (.inl u₀) x)
    (hnot_ru : s(.inl u₀, x) ∉ (R.tree.uniquePath (.inl R.root) (.inl u₀)).edges) :
    (R.rootBranchPrime hadj).pVal (R.tree.liftCutCell (.inl u₀) hu)
      s(R.tree.liftCutCell (.inl u₀) hu, R.tree.liftCutCell x hx) =
      R.tree.pVal (.inl u₀) s(.inl u₀, x) := by
  have hu_root := (R.notMem_edges_root_branch_iff hadj).mp hu
  have hα_branch : ∀ {α : A}, α ∈ R.tree.arrowDir (.inl u₀) s(.inl u₀, x) →
      s(y, .inl R.root) ∉ (R.tree.uniquePath y (.inr α)).edges := by
    intro α hα; obtain ⟨_, hm_ux⟩ := R.tree.mem_arrowDir.mp hα
    let q := R.tree.uniquePath (.inl u₀) (.inr α)
    have hnil_q : ¬q.Nil := SimpleGraph.Walk.not_nil_of_ne Sum.inl_ne_inr
    have hsnd_q : q.snd = x := by
      rcases R.tree.adj_uniquePath_dichotomy hux (.inr α) with ⟨hw, _, _, _⟩ | ⟨_, _, h1, _⟩
      · change (R.tree.uniquePath (.inl u₀) (.inr α)).snd = x; rw [hw, SimpleGraph.Walk.snd_cons]
      · exact (h1 hm_ux).elim
    have happ_path := R.tree.append_isPath_of_firstEdge_notMem
      (R.tree.uniquePath_isPath (.inl R.root) (.inl u₀))
      (R.tree.uniquePath_isPath (.inl u₀) (.inr α)) hnil_q (hsnd_q ▸ hnot_ru)
    rw [R.notMem_edges_root_branch_iff hadj, R.tree.uniquePath_eq_of_isPath happ_path,
      SimpleGraph.Walk.edges_append]
    exact List.mem_append_left _ hu_root
  let liftArr (α : A) (hα : α ∈ R.tree.arrowDir (.inl u₀) s(.inl u₀, x)) :
      R.tree.CutArrow y (.inl R.root) := ⟨α, hα_branch hα⟩
  rw [(R.rootBranchPrime hadj).pVal_def, R.tree.pVal_def]; symm
  refine Finset.sum_bij (fun α _ ↦ ⟨.inl (liftArr α.1 α.2), ?_⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.mk.inj (Sum.inl.inj (congrArg Subtype.val heq))))
    (fun β _ ↦ ?_) (fun α _ ↦ ?_)
  · obtain ⟨hα_nz, hm_ux⟩ := R.tree.mem_arrowDir.mp α.2
    rw [(R.rootBranchPrime hadj).mem_arrowDir, (R.rootBranchPrime hadj).mem_nonZeroArrows,
      R.rootBranchPrime_f_inl hadj (liftArr α.1 α.2)]
    refine ⟨R.tree.mem_nonZeroArrows.mp hα_nz, ?_⟩
    have hm_lift : s(R.tree.liftCutCell (.inl u₀) hu, R.tree.liftCutCell x hx) ∈
        ((R.rootBranchPrime hadj).uniquePath (R.tree.liftCutCell (.inl u₀) hu)
          (R.tree.liftCutCell (.inr α.1) (hα_branch α.2))).edges := by
      rw [R.mem_edges_rootBranchPrime_uniquePath_iff hadj]
      simp only [DecoratedTree.cutCellToOrig_liftCutCell]; exact hm_ux
    exact hm_lift
  · obtain ⟨hβ_nz, hm_β⟩ := (R.rootBranchPrime hadj).mem_arrowDir.mp β.2
    rcases β with ⟨α | ⟨⟩, hβ_mem⟩
    · rw [(R.rootBranchPrime hadj).mem_nonZeroArrows, R.rootBranchPrime_f_inl] at hβ_nz
      have hm_orig : s(.inl u₀, x) ∈ (R.tree.uniquePath (.inl u₀) (.inr α.1)).edges := by
        have hm' : s(R.tree.liftCutCell (.inl u₀) hu, R.tree.liftCutCell x hx) ∈
            ((R.rootBranchPrime hadj).uniquePath (R.tree.liftCutCell (.inl u₀) hu)
              (R.tree.liftCutCell (.inr α.1) α.2)).edges := hm_β
        rw [R.mem_edges_rootBranchPrime_uniquePath_iff hadj] at hm'
        simp only [DecoratedTree.cutCellToOrig_liftCutCell] at hm'; exact hm'
      exact ⟨⟨α.1, R.tree.mem_arrowDir.mpr ⟨R.tree.mem_nonZeroArrows.mpr hβ_nz, hm_orig⟩⟩,
        Finset.mem_attach _ _, Subtype.ext rfl⟩
    · rw [(R.rootBranchPrime hadj).mem_nonZeroArrows, R.rootBranchPrime_f_inr] at hβ_nz
      exact (hβ_nz rfl).elim
  · exact (R.tree.cutBranch_xHatVal_inl hadj.symm 0 (R.tree.liftCutCell (.inl u₀) hu)
      (liftArr α.1 α.2) Sum.inl_ne_inr Sum.inl_ne_inr).symm

private theorem mult_add_mult_rootBranch_base (R : RootedTree V A) {y : V ⊕ A}
    (hadj : R.tree.graph.Adj (.inl R.root) y) (hy0 : R.tree.IsZeroCell y)
    (hy : s(y, .inl R.root) ∉ (R.tree.uniquePath y y).edges) :
    R.tree.mult y + (R.rootBranch hadj).mult (R.tree.liftCutCell y hy) =
      R.tree.phi (.inl R.root) y * R.deg := by
  let η : R.tree.CutVert y (.inl R.root) ⊕ (R.tree.CutArrow y (.inl R.root) ⊕ Unit) :=
    .inr (.inr ())
  have hη : (R.rootBranchPrime hadj).IsCentral η := R.isCentral_rootBranchPrime_new hadj
  have hanc_eq : R.tree.liftCutCell y hy = R.tree.cutAnchor hadj.symm := rfl
  have hadj_anc' := R.tree.cutBranch_adj_anchor_new hadj.symm 0
  have hadj_anc : (R.rootBranch hadj).graph.Adj (R.tree.cutAnchor hadj.symm) η :=
    (R.rootBranch_adj_iff hadj).mpr hadj_anc'
  have hp_new_zero : (R.rootBranch hadj).pVal (R.tree.cutAnchor hadj.symm)
      s(R.tree.cutAnchor hadj.symm, η) = 0 := by
    rw [pVal_adj_inr_eq_f (R.rootBranch hadj) (.inr ()) hadj_anc, R.rootBranch_f_inr]
  have hp_η : (R.rootBranch hadj).pVal η s(R.tree.cutAnchor hadj.symm, η) =
      R.tree.pVal (.inl R.root) s(.inl R.root, y) := by
    rw [Sym2.eq_swap, R.rootBranch_pVal_new hadj]
  rcases y with v | α
  · have hmult_v := R.tree.mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal hadj.symm
      (R.tree.isZeroCell_inl v)
    rw [Sym2.eq_swap (a := (.inl v : V ⊕ A)) (b := .inl R.root)] at hmult_v
    have hmult_i := (R.rootBranch hadj).mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal hadj_anc
      ((R.rootBranch hadj).isZeroCell_inl ⟨v, _⟩)
    have hq_anc : (R.rootBranchPrime hadj).adjBigQ hadj_anc' = R.tree.adjBigQ hadj.symm :=
      R.tree.cutBranch_adjBigQ_of_ne_new hadj.symm 0 (R.tree.cutAnchor_ne_new hadj.symm) hadj_anc'
    have hd_anc : (R.rootBranchPrime hadj).adjDec hadj_anc' = R.tree.adjDec hadj.symm :=
      R.tree.cutBranch_adjDec_anchor_new hadj.symm 0
    have hdec_i : (R.rootBranch hadj).adjDec hadj_anc =
        R.tree.adjBigQ hadj.symm - R.tree.adjDec hadj.symm :=
      ((R.rootBranchPrime hadj).twistTree_adjDec_of_adj_self η hη hadj_anc' hadj_anc).trans
        (congrArg₂ Sub.sub hq_anc hd_anc)
    rw [hanc_eq, R.tree.phi_adj hadj, hmult_v, hmult_i, hp_new_zero, hp_η, hdec_i,
      R.deg_eq_pVal_add_pVal hadj]; ring
  · have hf0 : R.tree.f α = 0 := R.tree.mem_zeroArrows.mp (R.tree.isZeroCell_inr.mp hy0)
    have hp_root_zero : R.tree.pVal (.inl R.root) s(.inl R.root, .inr α) = 0 := by
      rw [pVal_adj_inr_eq_f R.tree α hadj, hf0]
    have hdeg : R.deg = R.tree.pVal (.inr α) s(.inl R.root, .inr α) := by
      rw [R.deg_eq_pVal_add_pVal hadj, hp_root_zero, zero_add]
    have hmult_α : R.tree.mult (.inr α) = R.deg := by
      rw [R.tree.mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal hadj.symm hy0, R.tree.adjBigQ_inr,
        R.tree.adjDec_inr, Sym2.eq_swap (a := (.inr α : V ⊕ A)) (b := .inl R.root),
        hp_root_zero, hdeg]; ring
    have hy0' := R.isZeroCell_rootBranch_liftCutCell hadj hy0 (by simp)
    have hmult_i : (R.rootBranch hadj).mult (R.tree.cutAnchor hadj.symm) = 0 := by
      rw [(R.rootBranch hadj).mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal hadj_anc hy0',
        hp_new_zero, hp_η, hp_root_zero, mul_zero, mul_zero, add_zero]
    rw [hanc_eq, hmult_α, hmult_i, R.tree.phi_adj_inr hadj, add_zero, one_mul]

/-- For every neighbor `y` of `R.root` and every zero-cell `x` in the `y`-branch of `R`,
$N_x + N_x^{(i)} = \phi(v_0, x)\, \deg(\mathcal{T})$. -/
theorem mult_add_mult_rootBranch (R : RootedTree V A) {y x : V ⊕ A}
    (hadj : R.tree.graph.Adj (.inl R.root) y) (hx0 : R.tree.IsZeroCell x)
    (hx : s(y, .inl R.root) ∉ (R.tree.uniquePath y x).edges) :
    R.tree.mult x + (R.rootBranch hadj).mult (R.tree.liftCutCell x hx) =
      R.tree.phi (.inl R.root) x * R.deg := by
  suffices hrec : ∀ (k : ℕ) (x : V ⊕ A) (hx0 : R.tree.IsZeroCell x)
      (hx : s(y, .inl R.root) ∉ (R.tree.uniquePath y x).edges),
      (R.tree.uniquePath (.inl R.root) x).length = k →
      R.tree.mult x + (R.rootBranch hadj).mult (R.tree.liftCutCell x hx) =
        R.tree.phi (.inl R.root) x * R.deg from hrec _ x hx0 hx rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x hx0 hx hlen
    by_cases hxy : x = y
    · subst hxy; exact R.mult_add_mult_rootBranch_base hadj hx0 hx
    · have hwalk_rx : R.tree.uniquePath (.inl R.root) x = .cons hadj (R.tree.uniquePath y x) := by
        rcases R.tree.adj_uniquePath_dichotomy hadj x with ⟨hw, _, _, _⟩ | ⟨_, _, hnot, _⟩
        · exact hw
        · exact (hnot ((R.notMem_edges_root_branch_iff hadj).mp hx)).elim
      have hk_ge2 : 2 ≤ k := by
        have hl := congrArg SimpleGraph.Walk.length hwalk_rx
        have hyx_pos : 0 < (R.tree.uniquePath y x).length :=
          SimpleGraph.Walk.not_nil_iff_lt_length.mp (SimpleGraph.Walk.not_nil_of_ne (Ne.symm hxy))
        rw [hlen, SimpleGraph.Walk.length_cons] at hl; omega
      let p := R.tree.uniquePath (.inl R.root) x
      have hp_len : p.length = k := hlen
      have hp : p.IsPath := R.tree.uniquePath_isPath (.inl R.root) x
      have hnil_p : ¬p.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
      obtain ⟨u₀, hu₀_eq⟩ := R.tree.exists_inl_getVert_of_isPath hp
        (i := p.length - 1) (by omega) (by omega)
      have hpen_eq : p.penultimate = .inl u₀ := hu₀_eq
      have hux : R.tree.graph.Adj (.inl u₀) x := hpen_eq ▸ p.adj_penultimate hnil_p
      have hp_split : (R.tree.uniquePath (.inl R.root) (.inl u₀)).append (.cons hux .nil) = p := by
        have happ := R.tree.uniquePath_append_of_mem_support
          (hu₀_eq ▸ p.getVert_mem_support (p.length - 1))
        rwa [R.tree.uniquePath_adj hux] at happ
      have hlen_ru : (R.tree.uniquePath (.inl R.root) (.inl u₀)).length = k - 1 := by
        have hl := congrArg SimpleGraph.Walk.length hp_split
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_nil] at hl
        change (R.tree.uniquePath (.inl R.root) (.inl u₀)).length + 1 = p.length at hl; omega
      have hu₀_ne_root : u₀ ≠ R.root := by
        rintro rfl; rw [R.tree.uniquePath_self, SimpleGraph.Walk.length_nil] at hlen_ru; omega
      have hx_not_ru : x ∉ (R.tree.uniquePath (.inl R.root) (.inl u₀)).support := by
        intro hx_mem; have hnodup := hp.support_nodup
        rw [← hp_split, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil, List.tail_cons] at hnodup
        exact (List.disjoint_of_nodup_append hnodup) hx_mem (List.mem_singleton_self x)
      have hnot_ru : s(.inl u₀, x) ∉ (R.tree.uniquePath (.inl R.root) (.inl u₀)).edges :=
        fun hm ↦ hx_not_ru
          ((R.tree.uniquePath (.inl R.root) (.inl u₀)).snd_mem_support_of_mem_edges hm)
      have hu_branch : s(y, .inl R.root) ∉ (R.tree.uniquePath y (.inl u₀)).edges := by
        rw [R.notMem_edges_root_branch_iff hadj]
        have hnil_ru : ¬(R.tree.uniquePath (.inl R.root) (.inl u₀)).Nil :=
          SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
        have hsnd_eq : (R.tree.uniquePath (.inl R.root) (.inl u₀)).snd = y := by
          have hs₁ := congrArg (fun w ↦ w.getVert 1) hp_split
          rw [SimpleGraph.Walk.getVert_append] at hs₁
          have hs₂ : p.getVert 1 = y := by
            change (R.tree.uniquePath (.inl R.root) x).getVert 1 = y
            rw [hwalk_rx, SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]
          split_ifs at hs₁ with h1
          · exact hs₁.trans hs₂
          · have hlen1 : (R.tree.uniquePath (.inl R.root) (.inl u₀)).length = 1 := by omega
            have hgv1 : (R.tree.uniquePath (.inl R.root) (.inl u₀)).getVert 1 = .inl u₀ := by
              rw [← hlen1, SimpleGraph.Walk.getVert_length]
            rw [hlen1, tsub_self, SimpleGraph.Walk.getVert_zero] at hs₁
            exact hgv1.trans (hs₁.trans hs₂)
        exact hsnd_eq ▸ fst_edge_mem_edges _ hnil_ru
      have hih := ih (k - 1) (by omega) (.inl u₀) (R.tree.isZeroCell_inl u₀) hu_branch hlen_ru
      let η : R.tree.CutVert y (.inl R.root) ⊕ (R.tree.CutArrow y (.inl R.root) ⊕ Unit) :=
        .inr (.inr ())
      have hη := R.isCentral_rootBranchPrime_new hadj
      let u' := R.tree.liftCutCell (.inl u₀) hu_branch
      let x' := R.tree.liftCutCell x hx
      have hux' := (R.tree.cutBranch_adj_liftCutCell_iff hadj.symm 0 hu_branch hx).mpr hux
      have hux_i : (R.rootBranch hadj).graph.Adj u' x' := (R.rootBranch_adj_iff hadj).mpr hux'
      have hx0_i := R.isZeroCell_rootBranch_liftCutCell hadj hx0 hx
      have hnot_ηu' : s(u', x') ∉ ((R.rootBranchPrime hadj).uniquePath η u').edges := by
        rw [R.mem_edges_rootBranchPrime_uniquePath_iff hadj η u' u' x']
        simp only [η, u', x', DecoratedTree.cutCellToOrig_liftCutCell]; exact hnot_ru
      have hdec_eq : (R.rootBranch hadj).adjDec hux_i = R.tree.adjDec hux :=
        ((R.rootBranchPrime hadj).twistTree_adjDec_of_notMem_edges η hη
          (R.tree.liftCutCell_ne_new hu_branch) hux' hux_i hnot_ηu').trans
          (R.tree.cutBranch_adjDec_liftCutCell hadj.symm 0 hu_branch hx hux')
      have hbigQ_eq : (R.rootBranch hadj).adjBigQ hux_i.symm = R.tree.adjBigQ hux.symm := by
        rcases x with v | α
        · have hmem_vx : s(.inl v, .inl u₀) ∈ (R.tree.uniquePath (.inl R.root) (.inl v)).edges := by
            change s(.inl v, .inl u₀) ∈ p.edges; rw [Sym2.eq_swap, ← hpen_eq]
            exact last_edge_mem_edges p hnil_p
          have hmem_ηx' : s(x', u') ∈ ((R.rootBranchPrime hadj).uniquePath η x').edges := by
            rw [R.mem_edges_rootBranchPrime_uniquePath_iff hadj η x' x' u']
            simp only [η, u', x', DecoratedTree.cutCellToOrig_liftCutCell]; exact hmem_vx
          exact ((R.rootBranchPrime hadj).twistTree_adjBigQ_of_mem_edges η hη
            (R.tree.liftCutCell_ne_new hx) hux'.symm hux_i.symm hmem_ηx').trans
            (R.tree.cutBranch_adjBigQ_of_ne_new hadj.symm 0 (R.tree.liftCutCell_ne_new hx)
              hux'.symm)
        · let α' : R.tree.CutArrow y (.inl R.root) := ⟨α, hx⟩
          exact ((R.rootBranch hadj).adjBigQ_inr (α := .inl α') hux_i.symm).trans
            (R.tree.adjBigQ_inr hux.symm).symm
      have hpVal_eq : (R.rootBranch hadj).pVal u' s(u', x') =
          R.tree.pVal (.inl u₀) s(.inl u₀, x) :=
        ((R.rootBranchPrime hadj).twistTree_pVal_of_notMem_edges η hη
          (Sym2.mem_mk_left u' x') hnot_ηu').trans
          (R.rootBranchPrime_pVal_liftCutCell hadj hu_branch hx hux hnot_ru)
      have hrhs_zero : (R.tree.adjDet hux + (R.rootBranch hadj).adjDet hux_i) *
          R.tree.pVal (.inl u₀) s(.inl u₀, x) = 0 := by
        rcases x with v | α
        · have hdet_T' : (R.rootBranchPrime hadj).adjDet hux' = R.tree.adjDet hux :=
            ((R.rootBranchPrime hadj).adjDet_def hux').trans <|
              (congrArg₂ Sub.sub
                (congrArg₂ HMul.hMul
                  (R.tree.cutBranch_adjDec_liftCutCell hadj.symm 0 hu_branch hx hux')
                  (R.tree.cutBranch_adjDec_liftCutCell hadj.symm 0 hx hu_branch hux'.symm))
                (congrArg₂ HMul.hMul
                  (R.tree.cutBranch_adjBigQ_of_ne_new hadj.symm 0
                    (R.tree.liftCutCell_ne_new hu_branch) hux')
                  (R.tree.cutBranch_adjBigQ_of_ne_new hadj.symm 0
                    (R.tree.liftCutCell_ne_new hx) hux'.symm))).trans
                (R.tree.adjDet_def hux).symm
          have hdet_i : (R.rootBranch hadj).adjDet hux_i = -R.tree.adjDet hux :=
            ((R.rootBranchPrime hadj).twistTree_adjDet η hη
              (R.tree.liftCutCell_ne_new hu_branch) (R.tree.liftCutCell_ne_new hx)
              hux' hux_i).trans (congrArg Neg.neg hdet_T')
          rw [hdet_i, add_neg_cancel, zero_mul]
        · have hf0 : R.tree.f α = 0 := R.tree.mem_zeroArrows.mp (R.tree.isZeroCell_inr.mp hx0)
          rw [pVal_adj_inr_eq_f R.tree α hux, hf0, mul_zero]
      have hdet1 := adjDec_mul_mult_sub_adjBigQ_mul_mult R.tree hux (R.tree.isZeroCell_inl u₀) hx0
      have hdet2 := adjDec_mul_mult_sub_adjBigQ_mul_mult (R.rootBranch hadj) hux_i
        ((R.rootBranch hadj).isZeroCell_inl ⟨u₀, hu_branch⟩) hx0_i
      rw [hdec_eq, hbigQ_eq, hpVal_eq] at hdet2
      have hsum_det : R.tree.adjDec hux * (R.tree.mult x + (R.rootBranch hadj).mult x') =
          R.tree.adjBigQ hux.symm * (R.tree.mult (.inl u₀) + (R.rootBranch hadj).mult u') := by
        have hdiff : (R.tree.adjDec hux * R.tree.mult x -
            R.tree.adjBigQ hux.symm * R.tree.mult (.inl u₀)) +
          (R.tree.adjDec hux * (R.rootBranch hadj).mult x' -
            R.tree.adjBigQ hux.symm * (R.rootBranch hadj).mult u') = 0 := by
          rw [hdet1, hdet2, ← add_mul, hrhs_zero]
        exact sub_eq_zero.mp (by rw [← hdiff]; ring)
      have hphi_step := R.tree.phi_step_right (Sum.inl_injective.ne hu₀_ne_root.symm) hux hx_not_ru
      have hmul_eq : R.tree.adjDec hux * (R.tree.mult x + (R.rootBranch hadj).mult x') =
          R.tree.adjDec hux * (R.tree.phi (.inl R.root) x * R.deg) := by
        dsimp only [u'] at hsum_det
        rw [hsum_det, hih, ← mul_assoc, ← hphi_step, mul_assoc]
      have hb_ge1 : 1 ≤ R.tree.adjDec hux := by
        have hge := R.is_root.2 u₀ hu₀_ne_root s(.inl u₀, x)
          (R.tree.graph.mem_edgeSet.mpr hux) (Sym2.mem_mk_left _ _) hnot_ru
        rwa [R.tree.incDec_mk hux] at hge
      exact mul_left_cancel₀ (by omega) hmul_eq

/-! ### The Genus Formula -/

private theorem F_eq_sum_rootBranch_F (R : RootedTree V A)
    (hf : ∀ α : A, R.tree.f α = 0 ∨ R.tree.f α = 1) :
    R.tree.F = ∑ y : { y : V ⊕ A // R.tree.graph.Adj (.inl R.root) y }, (R.rootBranch y.2).F := by
  classical
  rw [R.tree.F_eq_card_nonZeroArrows fun α ↦ Or.inr (hf α)]
  have hbranch_F : ∀ y : { y : V ⊕ A // R.tree.graph.Adj (.inl R.root) y },
      (R.rootBranch y.2).F =
        ((R.tree.arrowDir (.inl R.root) s(.inl R.root, y.1)).card : ℤ) := fun y ↦ by
    have hf_y : ∀ β : R.tree.CutArrow y.1 (.inl R.root) ⊕ Unit,
        (R.rootBranch y.2).f β = -1 ∨ (R.rootBranch y.2).f β = 0 ∨
          (R.rootBranch y.2).f β = 1 := by
      rintro (α | ⟨⟩)
      · rw [R.rootBranch_f_inl]; exact Or.inr (hf α.1)
      · rw [R.rootBranch_f_inr]; exact Or.inr (Or.inl rfl)
    rw [(R.rootBranch y.2).F_eq_card_nonZeroArrows hf_y]; congr 1; symm
    let liftArr (α : A) (hα : α ∈ R.tree.arrowDir (.inl R.root) s(.inl R.root, y.1)) :
        R.tree.CutArrow y.1 (.inl R.root) :=
      ⟨α, (R.notMem_edges_root_branch_iff y.2).mpr (R.tree.mem_arrowDir.mp hα).2⟩
    refine Finset.card_bij
      (fun α hα ↦ (.inl (liftArr α hα) : R.tree.CutArrow y.1 (.inl R.root) ⊕ Unit))
      (fun α hα ↦ by
        rw [(R.rootBranch y.2).mem_nonZeroArrows, R.rootBranch_f_inl y.2 (liftArr α hα)]
        exact R.tree.mem_nonZeroArrows.mp (R.tree.mem_arrowDir.mp hα).1)
      (fun _ _ _ _ heq ↦ Subtype.mk.inj (Sum.inl.inj heq))
      (fun β hβ ↦ by
        rw [(R.rootBranch y.2).mem_nonZeroArrows] at hβ; rcases β with α | ⟨⟩
        · rw [R.rootBranch_f_inl] at hβ
          exact ⟨α.1, R.tree.mem_arrowDir.mpr ⟨R.tree.mem_nonZeroArrows.mpr hβ,
            (R.notMem_edges_root_branch_iff y.2).mp α.2⟩, rfl⟩
        · rw [R.rootBranch_f_inr] at hβ; exact (hβ rfl).elim)
  rw [Finset.sum_congr rfl fun y _ ↦ hbranch_F y, ← Nat.cast_sum,
    ← Finset.card_biUnion R.pairwiseDisjoint_arrowDir_root_neighbors,
    ← R.nonZeroArrows_eq_biUnion_root_neighbors]

private theorem zeroCells_erase_root_eq_biUnion [DecidableEq V] [DecidableEq A]
    (R : RootedTree V A) :
    R.tree.zeroCells.erase (.inl R.root) =
      (Finset.univ : Finset { y : V ⊕ A // R.tree.graph.Adj (.inl R.root) y }).biUnion
        (fun y ↦ R.tree.outCells (.inl R.root) s(.inl R.root, y.1)) := by
  ext x; simp only [Finset.mem_erase, R.tree.mem_zeroCells, Finset.mem_biUnion, Finset.mem_univ,
    true_and, R.tree.mem_outCells]
  refine ⟨fun ⟨hne, hx0⟩ ↦ ?_, fun ⟨y, hx0, hmem⟩ ↦
    ⟨R.tree.ne_of_mem_outCells (R.tree.mem_outCells.mpr ⟨hx0, hmem⟩), hx0⟩⟩
  let p := R.tree.uniquePath (.inl R.root) x
  have hnil : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne hne.symm
  exact ⟨⟨p.snd, p.adj_snd hnil⟩, hx0, fst_edge_mem_edges p hnil⟩

private theorem sum_outCells_mult_valency_eq (R : RootedTree V A)
    (hf : ∀ α : A, R.tree.f α = 0 ∨ R.tree.f α = 1)
    {y : V ⊕ A} (hadj : R.tree.graph.Adj (.inl R.root) y) :
    ∑ x ∈ R.tree.outCells (.inl R.root) s(.inl R.root, y),
        R.tree.mult x * ((R.tree.valency x : ℤ) - 2) =
      R.deg * (R.tree.pVal (.inl R.root) s(.inl R.root, y) - 1) +
        (R.rootBranch hadj).M - R.tree.pVal (.inl R.root) s(.inl R.root, y) := by
  classical
  let X := R.tree.outCells (.inl R.root) s(.inl R.root, y)
  let η : R.tree.CutVert y (.inl R.root) ⊕ (R.tree.CutArrow y (.inl R.root) ⊕ Unit) :=
    .inr (.inr ())
  have hbr : ∀ x ∈ X, s(y, .inl R.root) ∉ (R.tree.uniquePath y x).edges := fun x hx ↦
    (R.notMem_edges_root_branch_iff hadj).mpr (R.tree.mem_outCells.mp hx).2
  have hη_zero : η ∈ (R.rootBranch hadj).zeroCells := by
    rw [(R.rootBranch hadj).mem_zeroCells, (R.rootBranch hadj).isZeroCell_inr,
      (R.rootBranch hadj).mem_zeroArrows, R.rootBranch_f_inr]
  have hMi_split : -(R.rootBranch hadj).M = -R.tree.pVal (.inl R.root) s(.inl R.root, y) +
      ∑ x ∈ X.attach,
        (R.rootBranch hadj).mult (R.tree.liftCutCell x.1 (hbr x.1 x.2)) *
          ((R.tree.valency x.1 : ℤ) - 2) := by
    rw [(R.rootBranch hadj).M_def, neg_neg,
      ← Finset.add_sum_erase (R.rootBranch hadj).zeroCells
        (fun z ↦ (R.rootBranch hadj).mult z * (((R.rootBranch hadj).valency z : ℤ) - 2)) hη_zero,
      R.rootBranch_mult_new hadj, R.rootBranch_valency_new hadj]
    have hη_term : R.tree.pVal (.inl R.root) s(.inl R.root, y) * ((1 : ℕ) - 2 : ℤ) =
        -R.tree.pVal (.inl R.root) s(.inl R.root, y) := by ring
    rw [hη_term]; congr 1; symm
    refine Finset.sum_bij (fun x _ ↦ R.tree.liftCutCell x.1 (hbr x.1 x.2))
      (fun x _ ↦ by
        rw [Finset.mem_erase, (R.rootBranch hadj).mem_zeroCells]
        exact ⟨R.tree.liftCutCell_ne_new _,
          R.isZeroCell_rootBranch_liftCutCell hadj (R.tree.mem_outCells.mp x.2).1 (hbr x.1 x.2)⟩)
      (fun x₁ _ x₂ _ heq ↦ Subtype.ext <| by
        have h1 := congrArg (R.tree.cutCellToOrig hadj.symm) heq
        rwa [R.tree.cutCellToOrig_liftCutCell, R.tree.cutCellToOrig_liftCutCell] at h1)
      (fun z hz ↦ by
        obtain ⟨hne_η, hz_zero⟩ := Finset.mem_erase.mp hz
        rw [(R.rootBranch hadj).mem_zeroCells] at hz_zero; rcases z with v | (α | ⟨⟩)
        · exact ⟨⟨.inl v.1, R.tree.mem_outCells.mpr
            ⟨R.tree.isZeroCell_inl v.1, (R.notMem_edges_root_branch_iff hadj).mp v.2⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        · rw [(R.rootBranch hadj).isZeroCell_inr, (R.rootBranch hadj).mem_zeroArrows,
            R.rootBranch_f_inl] at hz_zero
          exact ⟨⟨.inr α.1, R.tree.mem_outCells.mpr
            ⟨R.tree.isZeroCell_inr.mpr (R.tree.mem_zeroArrows.mpr hz_zero),
              (R.notMem_edges_root_branch_iff hadj).mp α.2⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        · exact (hne_η rfl).elim)
      (fun x _ ↦ by rw [R.rootBranch_valency_liftCutCell])
  have hp_out := R.pVal_eq_one_add_sum_outCells hf (R.isOutPair_root hadj)
  have hsum_split : (∑ x ∈ X, R.tree.mult x * ((R.tree.valency x : ℤ) - 2)) =
      R.deg * (∑ x ∈ X, R.tree.phi (.inl R.root) x * ((R.tree.valency x : ℤ) - 2)) -
        ∑ x ∈ X.attach,
          (R.rootBranch hadj).mult (R.tree.liftCutCell x.1 (hbr x.1 x.2)) *
            ((R.tree.valency x.1 : ℤ) - 2) := by
    rw [← Finset.sum_attach X (fun x ↦ R.tree.mult x * ((R.tree.valency x : ℤ) - 2)),
      ← Finset.sum_attach X (fun x ↦ R.tree.phi (.inl R.root) x * ((R.tree.valency x : ℤ) - 2)),
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hm := R.mult_add_mult_rootBranch hadj (R.tree.mem_outCells.mp x.2).1 (hbr x.1 x.2)
    have hmx : R.tree.mult x.1 = R.tree.phi (.inl R.root) x.1 * R.deg -
        (R.rootBranch hadj).mult (R.tree.liftCutCell x.1 (hbr x.1 x.2)) := by omega
    rw [hmx]; ring
  change (∑ x ∈ X, R.tree.mult x * ((R.tree.valency x : ℤ) - 2)) = _
  have hphi_sum : (∑ x ∈ X, R.tree.phi (.inl R.root) x * ((R.tree.valency x : ℤ) - 2)) =
      R.tree.pVal (.inl R.root) s(.inl R.root, y) - 1 := by
    change (∑ x ∈ R.tree.outCells (.inl R.root) s(.inl R.root, y), _) = _; omega
  rw [hsum_split, hphi_sum]; omega

/-- Division-free form of the genus formula: for any decorated rooted tree `R` with
$f(\mathcal{A}) \subseteq \{0, 1\}$,
$2 g(\mathcal{T}) + 2 \sum_{y \sim v_0} \delta(\mathcal{T}_y) = (\deg(\mathcal{T}) - 1)
(\deg(\mathcal{T}) - 2)$. Because the sum ranges over `{ y // R.tree.graph.Adj (.inl R.root) y }`,
the identity holds unconditionally for $\delta_{v_0} = 0$ as well as $\delta_{v_0} \ge 1$. -/
theorem two_mul_genus_add_two_mul_sum_deltaInv (R : RootedTree V A)
    (hf : ∀ α : A, R.tree.f α = 0 ∨ R.tree.f α = 1) :
    2 * R.tree.genus +
      2 * (∑ y : { y : V ⊕ A // R.tree.graph.Adj (.inl R.root) y },
        (R.rootBranch y.2).deltaInv) =
      (R.deg - 1) * (R.deg - 2) := by
  classical
  let U : Finset { y : V ⊕ A // R.tree.graph.Adj (.inl R.root) y } := Finset.univ
  have hcard_val : R.tree.valency (.inl R.root) = U.card := by
    have hcoe : ((U.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset (V ⊕ A)) : Set (V ⊕ A)) =
        R.tree.graph.neighborSet (.inl R.root) := by
      ext z; simp [U, SimpleGraph.mem_neighborSet]
    rw [R.tree.valency_eq_ncard_neighborSet, ← hcoe, Set.ncard_coe_finset, Finset.card_map]
  have h2delta : 2 * (∑ y ∈ U, (R.rootBranch y.2).deltaInv) =
      (∑ y ∈ U, (R.rootBranch y.2).F) - ∑ y ∈ U, (R.rootBranch y.2).M := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ (R.rootBranch y.2).two_mul_deltaInv
  have hlhs : 2 * R.tree.genus + 2 * (∑ y ∈ U, (R.rootBranch y.2).deltaInv) =
      2 - R.tree.M - ∑ y ∈ U, (R.rootBranch y.2).M := by
    rw [R.tree.two_mul_genus, h2delta, R.F_eq_sum_rootBranch_F hf]; ring
  have hdisj_out : (U : Set { y : V ⊕ A // R.tree.graph.Adj (.inl R.root) y }).PairwiseDisjoint
      (fun y ↦ R.tree.outCells (.inl R.root) s(.inl R.root, y.1)) :=
    fun y₁ _ y₂ _ hne ↦ R.tree.disjoint_outCells_of_ne y₁.2 y₂.2 (Subtype.val_injective.ne hne)
  have hroot_zero : Sum.inl R.root ∈ R.tree.zeroCells :=
    R.tree.mem_zeroCells.mpr (R.tree.isZeroCell_inl R.root)
  have hM_root : -R.tree.M = R.deg ^ 2 - 3 * R.deg + ∑ y ∈ U, (R.rootBranch y.2).M := by
    rw [R.tree.M_def, neg_neg,
      ← Finset.add_sum_erase R.tree.zeroCells
        (fun x ↦ R.tree.mult x * ((R.tree.valency x : ℤ) - 2)) hroot_zero,
      ← R.deg_def, hcard_val, R.zeroCells_erase_root_eq_biUnion, Finset.sum_biUnion hdisj_out,
      Finset.sum_congr rfl fun y _ ↦ R.sum_outCells_mult_valency_eq hf y.2]
    have hsum_expand :
        (∑ y ∈ U, (R.deg * (R.tree.pVal (.inl R.root) s(.inl R.root, y.1) - 1) +
          (R.rootBranch y.2).M - R.tree.pVal (.inl R.root) s(.inl R.root, y.1))) =
        (R.deg - 1) * (∑ y ∈ U, R.tree.pVal (.inl R.root) s(.inl R.root, y.1)) -
          (U.card : ℤ) * R.deg + ∑ y ∈ U, (R.rootBranch y.2).M := by
      calc (∑ y ∈ U, (R.deg * (R.tree.pVal (.inl R.root) s(.inl R.root, y.1) - 1) +
              (R.rootBranch y.2).M - R.tree.pVal (.inl R.root) s(.inl R.root, y.1)))
        _ = ∑ y ∈ U, (((R.deg - 1) * R.tree.pVal (.inl R.root) s(.inl R.root, y.1) - R.deg) +
              (R.rootBranch y.2).M) := Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ((∑ y ∈ U, (R.deg - 1) * R.tree.pVal (.inl R.root) s(.inl R.root, y.1)) -
              ∑ _y ∈ U, R.deg) + ∑ y ∈ U, (R.rootBranch y.2).M := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (R.deg - 1) * (∑ y ∈ U, R.tree.pVal (.inl R.root) s(.inl R.root, y.1)) -
              (U.card : ℤ) * R.deg + ∑ y ∈ U, (R.rootBranch y.2).M := by
            rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_expand, ← R.deg_eq_sum_pVal]; ring
  change 2 * R.tree.genus + 2 * (∑ y ∈ U, (R.rootBranch y.2).deltaInv) = _
  have hsub : 2 - R.tree.M = 2 + (-R.tree.M) := by ring
  rw [hlhs, hsub, hM_root]; ring

/-- The genus formula for decorated rooted trees: if $f(\alpha) \in \{0, 1\}$ for all
$\alpha \in \mathcal{A}$ and $d = \deg(\mathcal{T})$, then
$g(\mathcal{T}) = \frac{(d - 1)(d - 2)}{2} - \sum_{y \sim v_0} \delta(\mathcal{T}_y)$. Indexing the
sum over `{ y // R.tree.graph.Adj (.inl R.root) y }` covers both $\delta_{v_0} \ge 1$ and the
trivial single-root case $\delta_{v_0} = 0$. -/
theorem genus_eq_deg_choose_sub_sum_deltaInv (R : RootedTree V A)
    (hf : ∀ α : A, R.tree.f α = 0 ∨ R.tree.f α = 1) :
    R.tree.genus =
      (R.deg - 1) * (R.deg - 2) / 2 -
        ∑ y : { y : V ⊕ A // R.tree.graph.Adj (.inl R.root) y }, (R.rootBranch y.2).deltaInv := by
  have h2 := R.two_mul_genus_add_two_mul_sum_deltaInv hf
  have hdiv := two_mul_deg_choose R.deg; omega

/-- Rational-cast formulation of the genus formula `genus_eq_deg_choose_sub_sum_deltaInv`. -/
theorem cast_genus_eq_deg_choose_sub_sum_deltaInv_rat (R : RootedTree V A)
    (hf : ∀ α : A, R.tree.f α = 0 ∨ R.tree.f α = 1) :
    (R.tree.genus : ℚ) = ((R.deg : ℚ) - 1) * ((R.deg : ℚ) - 2) / 2 -
      ∑ y : { y : V ⊕ A // R.tree.graph.Adj (.inl R.root) y },
        ((R.rootBranch y.2).deltaInv : ℚ) := by
  have h2 : ((R.deg : ℚ) - 1) * ((R.deg : ℚ) - 2) = (2 : ℚ) * (R.tree.genus : ℚ) +
      2 * ∑ y : { y : V ⊕ A // R.tree.graph.Adj (.inl R.root) y },
        ((R.rootBranch y.2).deltaInv : ℚ) := by
    exact_mod_cast (R.two_mul_genus_add_two_mul_sum_deltaInv hf).symm
  rw [h2]; ring

end RootBranchesAndGenus

end RootedTree

end Papers.arxiv_2409_11559
