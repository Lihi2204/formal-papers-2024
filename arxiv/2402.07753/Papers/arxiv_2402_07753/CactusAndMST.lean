module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Fonseca Faraj, Ernestine Großmann,
   Felix Joos, Thomas Möller, Christian Schulz, "Engineering Weighted Connectivity Augmentation
   Algorithms", arXiv:2402.07753, https://arxiv.org/abs/2402.07753. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph
public import Papers.arxiv_2402_07753.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Cactus Reduction, Minimum Spanning Forests, Greedy Heuristic, and Exact ILP

Formalizes the structural theorems and formulations from Sections 2 and 4 of `arXiv:2402.07753`:

- **Theorem 1** (`\label{thm:sol}`, `main.tex:335-337`): Dinic–Karzanov–Lomonosov cactus reduction
  (`cactus_solution_is_valid_wcap`, `cactus_solution_is_valid_simple_wcap`,
  `wcap_solution_projects_to_cactus`, and `wcap_optimal_of_cactus_optimal`).
- **Disconnected-graph MST reduction** (`main.tex:206`): `disconnected_wcap_iff_connected_sup` and
  `connected_sup_iff_component_connected`.
- **Theorem 2** (`\label{thm:mst}`, `main.tex:397-403`): any spanning forest, and in particular
  any minimum spanning forest (including Kruskal's `kruskalGraph`), of the cactus link graph `C_L`
  is a feasible WCAP solution (`spanningForest_isValidWCAP`, `msf_isValidWCAP`,
  `kruskalGraph_isValidWCAP`).
- **Algorithm 1 (`GWC`)** (`\label{algo:gwc}`, `main.tex:338-367`): greedy cost-per-covered-cut
  heuristic, its termination, validity (`gwc_isValidWCAP`), and `|S| ≤ |V_c| - 1` solution size
  bound (`gwc_card_le`).
- **Exact ILP formulation** (`\label{eq:ilp}`, `main.tex:571-576`): exact equivalence of feasibility
  and optimality between the binary ILP and WCAP (`isILPFeasible_iff_isValidWCAP`,
  `ilp_optimal_iff_wcap_optimal`).
-/

public section

namespace Papers.arxiv_2402_07753

open Cslib.WeightedCut

/-! ### Theorem 1 (`thm:sol`): Cactus Reduction for WCAP -/

section Theorem1

variable {V Vc : Type*} [Fintype V] [Fintype Vc] [DecidableEq V] [DecidableEq Vc]

/-- **Theorem 1 (`thm:sol`, `main.tex:335-337`)** for weighted multigraphs: lifting any valid WCAP
solution `Sc` on the cactus representation `C` via a preimage lift `lift` produces a valid WCAP
solution `Sc.image lift` on `W` with identical cost. -/
theorem cactus_solution_is_valid_wcap (hV : 2 ≤ Fintype.card V) (hVc : 2 ≤ Fintype.card Vc)
    {W : V → V → ℕ} {C : SimpleGraph Vc} {k : ℕ} {π : V → Vc}
    (hrep : IsCactusRepresentation W C k π)
    {L : Finset (Sym2 V)} {cost : Sym2 V → ℝ} {lift : Sym2 Vc → Sym2 V}
    (hlift : IsLinkLift π L cost lift)
    {Sc : Finset (Sym2 Vc)}
    (hSc : IsValidWCAP (cactusWeightDoubled C k) (cactusLinks π L) Sc 2) :
    IsValidWCAP W L (Sc.image lift) 1 ∧
      setCost cost (Sc.image lift) = setCost (cactusCost cost lift) Sc := by
  have hSubL : Sc.image lift ⊆ L := by
    intro l hl
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hl
    exact hlift.mem e (hSc.subset he)
  have hnd : ∀ l ∈ Sc.image lift, ¬ l.IsDiag := by
    intro l hl hdiag
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hl
    have hmap : Sym2.map π (lift e) = e := hlift.map_eq e (hSc.subset he)
    have hdiag_e : e.IsDiag := by
      rw [← hmap]
      generalize lift e = l₀ at hdiag
      induction l₀ using Sym2.ind with
      | _ u v =>
        have huv : u = v := Sym2.mk_isDiag_iff.mp hdiag
        change (s(π u, π v)).IsDiag
        simp [huv]
    exact hSc.no_diag e he hdiag_e
  have hcovC : CoversAllMinCuts (cactusWeightDoubled C k) Sc :=
    (isValidWCAP_iff_coversAllMinCuts hVc _ hSc.subset hSc.no_diag (by omega)).mp hSc
  have hcovW : CoversAllMinCuts W (Sc.image lift) := by
    rw [coversAllMinCuts_iff] at hcovC ⊢
    intro c hc
    obtain ⟨c', hc', hpull⟩ := hrep.exists_pullback c hc
    obtain ⟨e, he, hcross⟩ := hcovC c' hc'
    refine ⟨lift e, Finset.mem_image_of_mem lift he, ?_⟩
    rw [← hpull, linkCoversCut_pullbackCut_iff, hlift.map_eq e (hSc.subset he)]
    exact hcross
  have hvalW : IsValidWCAP W L (Sc.image lift) 1 :=
    (isValidWCAP_iff_coversAllMinCuts hV W hSubL hnd one_pos).mpr hcovW
  have hinj : Set.InjOn lift (Sc : Set (Sym2 Vc)) := by
    intro e₁ he₁ e₂ he₂ heq
    have h1 := hlift.map_eq e₁ (hSc.subset he₁)
    have h2 := hlift.map_eq e₂ (hSc.subset he₂)
    rw [← h1, ← h2, heq]
  have hcost : setCost cost (Sc.image lift) = setCost (cactusCost cost lift) Sc := by
    rw [setCost_eq_sum, setCost_eq_sum]
    rw [Finset.sum_image fun e₁ he₁ e₂ he₂ heq => hinj he₁ he₂ heq]
    exact Finset.sum_congr rfl fun e _ => (cactusCost_eq cost lift e).symm
  exact ⟨hvalW, hcost⟩

/-- **Theorem 1 (`thm:sol`, `main.tex:335-337`)** for unweighted simple graphs `G`: lifting a valid
cactus WCAP solution yields a valid simple-graph WCAP solution increasing `G`'s edge connectivity
from `k` to at least `k + 1`, with identical cost. -/
theorem cactus_solution_is_valid_simple_wcap (hV : 2 ≤ Fintype.card V) (hVc : 2 ≤ Fintype.card Vc)
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : SimpleGraph Vc} {k : ℕ} {π : V → Vc}
    (hrep : IsCactusRepresentation (simpleGraphWeight G) C k π)
    {L : Finset (Sym2 V)} (hdisj : ∀ l ∈ L, l ∉ G.edgeSet)
    {cost : Sym2 V → ℝ} {lift : Sym2 Vc → Sym2 V} (hlift : IsLinkLift π L cost lift)
    {Sc : Finset (Sym2 Vc)}
    (hSc : IsValidWCAP (cactusWeightDoubled C k) (cactusLinks π L) Sc 2) :
    IsValidSimpleWCAP G L (Sc.image lift) ∧
      setCost cost (Sc.image lift) = setCost (cactusCost cost lift) Sc := by
  obtain ⟨hvalW, hcost⟩ := cactus_solution_is_valid_wcap hV hVc hrep hlift hSc
  have hcov : CoversAllMinCuts (simpleGraphWeight G) (Sc.image lift) :=
    (isValidWCAP_iff_coversAllMinCuts hV _ hvalW.subset hvalW.no_diag one_pos).mp hvalW
  exact ⟨(isValidSimpleWCAP_iff_coversAllMinCuts hV G hvalW.subset hvalW.no_diag hdisj).mpr hcov,
    hcost⟩

/-- Converse of Theorem 1: projecting any valid WCAP solution `S ⊆ L` on `W` to `cactusLinks π S`
produces a valid WCAP solution on the cactus representation `C` of cost at most `setCost cost S`
(when link costs are non-negative, `main.tex:203, 212`). -/
theorem wcap_solution_projects_to_cactus (hV : 2 ≤ Fintype.card V) (hVc : 2 ≤ Fintype.card Vc)
    {W : V → V → ℕ} {C : SimpleGraph Vc} {k : ℕ} {π : V → Vc}
    (hrep : IsCactusRepresentation W C k π)
    {L : Finset (Sym2 V)} {cost : Sym2 V → ℝ} (hcost_nonneg : ∀ l ∈ L, 0 ≤ cost l)
    {lift : Sym2 Vc → Sym2 V} (hlift : IsLinkLift π L cost lift)
    {S : Finset (Sym2 V)} (hS : IsValidWCAP W L S 1) :
    IsValidWCAP (cactusWeightDoubled C k) (cactusLinks π L) (cactusLinks π S) 2 ∧
      setCost (cactusCost cost lift) (cactusLinks π S) ≤ setCost cost S := by
  have hSub : cactusLinks π S ⊆ cactusLinks π L := by
    intro e he
    rw [mem_cactusLinks_iff] at he ⊢
    obtain ⟨⟨l, hl, rfl⟩, hnd⟩ := he
    exact ⟨⟨l, hS.subset hl, rfl⟩, hnd⟩
  have hnd : ∀ e ∈ cactusLinks π S, ¬ e.IsDiag :=
    fun e he => ((mem_cactusLinks_iff π S e).mp he).2
  have hcovW : CoversAllMinCuts W S :=
    (isValidWCAP_iff_coversAllMinCuts hV W hS.subset hS.no_diag one_pos).mp hS
  have hcovC : CoversAllMinCuts (cactusWeightDoubled C k) (cactusLinks π S) := by
    rw [coversAllMinCuts_iff] at hcovW ⊢
    intro c hc
    obtain ⟨l, hl, hcross⟩ := hcovW (pullbackCut π c) (hrep.pullback_mem c hc)
    have hcross' : LinkCoversCut c (Sym2.map π l) :=
      (linkCoversCut_pullbackCut_iff π c l).mp hcross
    have hnd_e : ¬ (Sym2.map π l).IsDiag := by
      intro hdiag
      induction l using Sym2.ind with
      | _ u v =>
        change (s(π u, π v)).IsDiag at hdiag
        have huv : π u = π v := Sym2.mk_isDiag_iff.mp hdiag
        change LinkCoversCut c s(π u, π v) at hcross'
        rw [linkCoversCut_mk_iff, huv] at hcross'
        tauto
    refine ⟨Sym2.map π l, (mem_cactusLinks_iff π S _).mpr ⟨⟨l, hl, rfl⟩, hnd_e⟩, hcross'⟩
  have hvalC : IsValidWCAP (cactusWeightDoubled C k) (cactusLinks π L) (cactusLinks π S) 2 :=
    (isValidWCAP_iff_coversAllMinCuts hVc _ hSub hnd (by omega)).mpr hcovC
  have hrep_ex : ∀ e ∈ cactusLinks π S, ∃ l ∈ S, Sym2.map π l = e :=
    fun e he => ((mem_cactusLinks_iff π S e).mp he).1
  choose rep hrep_mem hrep_map using hrep_ex
  have hcost_le : setCost (cactusCost cost lift) (cactusLinks π S) ≤ setCost cost S := by
    rw [setCost_eq_sum, setCost_eq_sum]
    calc
      ∑ e ∈ cactusLinks π S, cactusCost cost lift e
          = ∑ e ∈ (cactusLinks π S).attach, cost (lift e.1) := by
            rw [← Finset.sum_attach (cactusLinks π S)]
            exact Finset.sum_congr rfl fun e _ => cactusCost_eq cost lift e.1
      _ ≤ ∑ e ∈ (cactusLinks π S).attach, cost (rep e.1 e.2) := by
            refine Finset.sum_le_sum fun e _ => ?_
            exact hlift.cost_le e.1 (hSub e.2) (rep e.1 e.2) (hS.subset (hrep_mem e.1 e.2))
              (hrep_map e.1 e.2)
      _ = ∑ l ∈ (cactusLinks π S).attach.image (fun e => rep e.1 e.2), cost l := by
            symm
            refine Finset.sum_image fun e₁ _ e₂ _ heq => ?_
            apply Subtype.ext
            rw [← hrep_map e₁.1 e₁.2, ← hrep_map e₂.1 e₂.2, heq]
      _ ≤ ∑ l ∈ S, cost l := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_
              fun l hl _ => hcost_nonneg l (hS.subset hl)
            intro l hl
            obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hl
            exact hrep_mem e.1 e.2
  exact ⟨hvalC, hcost_le⟩

/-- Optimality equivalence between WCAP on `W` and WCAP on its cactus representation `C`. -/
theorem wcap_optimal_of_cactus_optimal (hV : 2 ≤ Fintype.card V) (hVc : 2 ≤ Fintype.card Vc)
    {W : V → V → ℕ} {C : SimpleGraph Vc} {k : ℕ} {π : V → Vc}
    (hrep : IsCactusRepresentation W C k π)
    {L : Finset (Sym2 V)} {cost : Sym2 V → ℝ} (hcost_nonneg : ∀ l ∈ L, 0 ≤ cost l)
    {lift : Sym2 Vc → Sym2 V} (hlift : IsLinkLift π L cost lift)
    {Sc : Finset (Sym2 Vc)}
    (hSc : IsValidWCAP (cactusWeightDoubled C k) (cactusLinks π L) Sc 2)
    (hopt : ∀ Sc', IsValidWCAP (cactusWeightDoubled C k) (cactusLinks π L) Sc' 2 →
      setCost (cactusCost cost lift) Sc ≤ setCost (cactusCost cost lift) Sc') :
    IsValidWCAP W L (Sc.image lift) 1 ∧
      ∀ S', IsValidWCAP W L S' 1 → setCost cost (Sc.image lift) ≤ setCost cost S' := by
  obtain ⟨hval, hcost_eq⟩ := cactus_solution_is_valid_wcap hV hVc hrep hlift hSc
  refine ⟨hval, fun S' hS' => ?_⟩
  obtain ⟨hval', hcost_le⟩ := wcap_solution_projects_to_cactus hV hVc hrep hcost_nonneg hlift hS'
  rw [hcost_eq]
  exact (hopt _ hval').trans hcost_le

end Theorem1

/-! ### Disconnected-Graph MST Reduction (`main.tex:206`) -/

section DisconnectedMST

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When a finite simple graph `G` with `|V| ≥ 2` is disconnected, its minimum cut weight is `0`. -/
theorem minCut_eq_zero_of_not_connected (hV : 2 ≤ Fintype.card V) {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdisc : ¬ G.Connected) :
    minCut (simpleGraphWeight G) = 0 := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h1 : ¬ G.IsEdgeConnected ((1 : ℕ) : ℕ∞) := by
    rw [Nat.cast_one, SimpleGraph.isEdgeConnected_one]
    exact fun hpre => hdisc ⟨hpre⟩
  rw [isEdgeConnected_iff_le_minCut hV G 1] at h1
  omega

/-- On a disconnected graph `G` (`|V| ≥ 2`), a valid simple WCAP solution `S ⊆ L` is precisely a
link set making `G ⊔ linkSimpleGraph S` connected (`main.tex:206`). -/
theorem disconnected_wcap_iff_connected_sup (hV : 2 ≤ Fintype.card V) {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdisc : ¬ G.Connected) {L S : Finset (Sym2 V)}
    (hSL : S ⊆ L) (hnd : ∀ l ∈ S, ¬ l.IsDiag) (hdisj : ∀ l ∈ L, l ∉ G.edgeSet) :
    IsValidSimpleWCAP G L S ↔ (G ⊔ linkSimpleGraph S).Connected := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h0 := minCut_eq_zero_of_not_connected hV hdisc
  constructor
  · intro h
    have hconn := h.edgeConnected_succ
    rw [h0, zero_add, Nat.cast_one, SimpleGraph.isEdgeConnected_one] at hconn
    exact ⟨hconn⟩
  · intro h
    refine ⟨hSL, hnd, hdisj, ?_⟩
    rw [h0, zero_add, Nat.cast_one, SimpleGraph.isEdgeConnected_one]
    exact h.preconnected

omit [Fintype V] [DecidableEq V] in
/-- Contraction of a link set `S` onto the connected components of `G`: `G ⊔ linkSimpleGraph S` is
connected iff the component-quotient link graph is connected (`main.tex:206`). -/
theorem connected_sup_iff_component_connected {G : SimpleGraph V} (S : Finset (Sym2 V)) :
    (G ⊔ linkSimpleGraph S).Connected ↔
      (SimpleGraph.fromEdgeSet
        (Sym2.map G.connectedComponentMk '' (S : Set (Sym2 V)))).Connected := by
  let π : V → G.ConnectedComponent := G.connectedComponentMk
  let H : SimpleGraph G.ConnectedComponent :=
    SimpleGraph.fromEdgeSet (Sym2.map π '' (S : Set (Sym2 V)))
  constructor
  · intro hconn
    have : Nonempty G.ConnectedComponent := ⟨π hconn.nonempty.some⟩
    refine ⟨fun c₁ c₂ => ?_⟩
    obtain ⟨u, rfl⟩ := Quot.exists_rep c₁
    obtain ⟨v, rfl⟩ := Quot.exists_rep c₂
    obtain ⟨p⟩ := hconn.preconnected u v
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab q ih =>
      rcases hab with hG | hS
      · have heq : π a = π b := SimpleGraph.ConnectedComponent.eq.mpr hG.reachable
        change H.Reachable (π a) (π c)
        rw [heq]
        exact ih
      · rw [linkSimpleGraph_adj] at hS
        by_cases heq : π a = π b
        · change H.Reachable (π a) (π c)
          rw [heq]
          exact ih
        · have hadjH : H.Adj (π a) (π b) := by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨⟨s(a, b), Finset.mem_coe.mpr hS.1, rfl⟩, heq⟩
          exact hadjH.reachable.trans ih
  · intro hconn
    obtain ⟨c₀⟩ := hconn.nonempty
    obtain ⟨v₀, _⟩ := Quot.exists_rep c₀
    have : Nonempty V := ⟨v₀⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨p⟩ := hconn.preconnected (π u) (π v)
    suffices ∀ c₁ c₂, H.Reachable c₁ c₂ →
        ∀ a b : V, π a = c₁ → π b = c₂ → (G ⊔ linkSimpleGraph S).Reachable a b from
      this (π u) (π v) ⟨p⟩ u v rfl rfl
    intro c₁ c₂ hr
    obtain ⟨q⟩ := hr
    induction q with
    | @nil c =>
      intro a b ha hb
      have hG : G.Reachable a b :=
        SimpleGraph.ConnectedComponent.eq.mp (ha.trans hb.symm)
      exact hG.mono le_sup_left
    | @cons x y z hxy r ih =>
      intro a b ha hb
      rw [SimpleGraph.fromEdgeSet_adj] at hxy
      obtain ⟨l, hlS, hmap⟩ := hxy.1
      induction l using Sym2.ind with
      | _ u' v' =>
        change s(π u', π v') = s(x, y) at hmap
        have hne_uv : u' ≠ v' := by
          intro h
          apply hxy.2
          rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2, h]
          · rw [← h1, ← h2, h]
        have hadj_uv : (G ⊔ linkSimpleGraph S).Adj u' v' :=
          Or.inr ((linkSimpleGraph_adj S u' v').mpr ⟨Finset.mem_coe.mp hlS, hne_uv⟩)
        rcases Sym2.eq_iff.mp hmap with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
        · have h1 : (G ⊔ linkSimpleGraph S).Reachable a u' :=
            (SimpleGraph.ConnectedComponent.eq.mp (ha.trans hu'.symm)).mono le_sup_left
          exact (h1.trans hadj_uv.reachable).trans (ih v' b hv' hb)
        · have h1 : (G ⊔ linkSimpleGraph S).Reachable a v' :=
            (SimpleGraph.ConnectedComponent.eq.mp (ha.trans hv'.symm)).mono le_sup_left
          exact (h1.trans hadj_uv.symm.reachable).trans (ih u' b hu' hb)

end DisconnectedMST

/-! ### Theorem 2 (`thm:mst`): Minimum Spanning Forest Feasibility -/

section Theorem2

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- A subgraph `F` is a spanning forest of `G` when it is a maximal acyclic subgraph of `G`. -/
def IsSpanningForestGraph (G F : SimpleGraph V) : Prop :=
  Maximal (fun H => H ≤ G ∧ H.IsAcyclic) F

omit [Fintype V] [DecidableEq V] in
/-- A subgraph `F` is a minimum spanning forest of `(G, w)` when it is a spanning forest minimizing
total edge weight among all spanning forests of `G`. -/
def IsMinSpanningForestGraph (G : SimpleGraph V) (w : Sym2 V → ℝ) (F : SimpleGraph V) : Prop :=
  IsSpanningForestGraph G F ∧
    ∀ F', IsSpanningForestGraph G F' →
      SimpleGraph.edgeWeightSum F w ≤ SimpleGraph.edgeWeightSum F' w

/-- **Theorem 2 (`thm:mst`, `main.tex:397-403`)** (general spanning-forest form): if a feasible WCAP
solution exists in the link graph `C_L = (V, L_c)` for a weighted multigraph `W`, then every
spanning forest `F` of `C_L` is a feasible WCAP solution. -/
theorem spanningForest_isValidWCAP (hVc : 2 ≤ Fintype.card V) (W : V → V → ℕ)
    {Lc : Finset (Sym2 V)} (hnd : ∀ l ∈ Lc, ¬ l.IsDiag) {wLink : ℕ} (hw : 0 < wLink)
    (hfeas : ∃ S, IsValidWCAP W Lc S wLink)
    {F : SimpleGraph V} [DecidableRel F.Adj]
    (hF : IsSpanningForestGraph (linkSimpleGraph Lc) F) :
    IsValidWCAP W Lc F.edgeFinset wLink := by
  classical
  have hF_le : F ≤ linkSimpleGraph Lc := hF.prop.1
  have hF_sub : F.edgeFinset ⊆ Lc := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    exact linkSimpleGraph_edgeSet_subset Lc (SimpleGraph.edgeSet_mono hF_le he)
  have hF_nd : ∀ l ∈ F.edgeFinset, ¬ l.IsDiag :=
    fun l hl => hnd l (hF_sub hl)
  have hreach_eq : F.Reachable = (linkSimpleGraph Lc).Reachable :=
    (SimpleGraph.maximal_isAcyclic_iff_reachable_eq hF_le hF.prop.2).mp hF
  obtain ⟨S₀, hS₀⟩ := hfeas
  have hcov₀ : CoversAllMinCuts W S₀ :=
    (isValidWCAP_iff_coversAllMinCuts hVc W hS₀.subset hS₀.no_diag hw).mp hS₀
  rw [isValidWCAP_iff_coversAllMinCuts hVc W hF_sub hF_nd hw, coversAllMinCuts_iff]
  rw [coversAllMinCuts_iff] at hcov₀
  intro c hc
  obtain ⟨l, hlS, hcross⟩ := hcov₀ c hc
  have hlLc : l ∈ Lc := hS₀.subset hlS
  induction l using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := fun h => hnd s(u, v) hlLc (by simp [h])
    have hadj : (linkSimpleGraph Lc).Adj u v := (linkSimpleGraph_adj Lc u v).mpr ⟨hlLc, hne⟩
    have hreachF : F.Reachable u v := by
      rw [hreach_eq]
      exact hadj.reachable
    rw [linkCoversCut_mk_iff] at hcross
    rcases hcross with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · obtain ⟨p⟩ := hreachF
      obtain ⟨e, he, hout⟩ := walk_exists_outgoingEdge p hu hv
      refine ⟨e, SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet he), ?_⟩
      induction e using Sym2.ind with
      | _ x y => exact (linkCoversCut_mk_iff c x y).mpr ((SimpleGraph.isOutgoingEdge_mk).mp hout).2
    · obtain ⟨p⟩ := hreachF.symm
      obtain ⟨e, he, hout⟩ := walk_exists_outgoingEdge p hv hu
      refine ⟨e, SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet he), ?_⟩
      induction e using Sym2.ind with
      | _ x y => exact (linkCoversCut_mk_iff c x y).mpr ((SimpleGraph.isOutgoingEdge_mk).mp hout).2

/-- **Theorem 2 (`thm:mst`, `main.tex:397-403`)**: any minimum spanning forest `F` of the cactus
link graph `C_L` is a feasible WCAP solution on the cactus `C`, raising the doubled minimum cut
weight from `2 * k` to at least `2 * k + 2` (i.e. from `k` to at least `k + 1` in original
scale). -/
theorem msf_isValidWCAP (hVc : 2 ≤ Fintype.card V) {C : SimpleGraph V}
    (hC : IsCactus C) (k : ℕ) {Lc : Finset (Sym2 V)} (hnd : ∀ l ∈ Lc, ¬ l.IsDiag)
    (w : Sym2 V → ℝ)
    (hfeas : ∃ S, IsValidWCAP (cactusWeightDoubled C k) Lc S 2)
    {F : SimpleGraph V} [DecidableRel F.Adj]
    (hF : IsMinSpanningForestGraph (linkSimpleGraph Lc) w F) :
    IsValidWCAP (cactusWeightDoubled C k) Lc F.edgeFinset 2 ∧
      2 * k + 2 ≤ minCut (addLinkWeights (cactusWeightDoubled C k) F.edgeFinset 2) := by
  have hval := spanningForest_isValidWCAP hVc (cactusWeightDoubled C k) hnd (by omega) hfeas hF.1
  refine ⟨hval, ?_⟩
  rw [le_minCut_iff hVc]
  intro A hA
  have hlt : 2 * k < cutWeight (addLinkWeights (cactusWeightDoubled C k) F.edgeFinset 2) A := by
    calc
      2 * k = minCut (cactusWeightDoubled C k) := (minCut_cactusWeightDoubled hC hVc k).symm
      _ < minCut (addLinkWeights (cactusWeightDoubled C k) F.edgeFinset 2) := hval.minCut_lt
      _ ≤ cutWeight (addLinkWeights (cactusWeightDoubled C k) F.edgeFinset 2) A :=
        minCut_le_cutWeight _ hA
  obtain ⟨r, hr⟩ := two_dvd_cutWeight_cactus_addLinks hC k F.edgeFinset A
  omega

/-- **Theorem 2 instantiated with CslibFrontier's Kruskal algorithm**: `kruskalGraph` applied to
the cactus link graph `C_L` on `Fin n` produces a minimum spanning forest that is a valid WCAP
solution on `C`. -/
theorem kruskalGraph_isValidWCAP {n : ℕ} (hn : 2 ≤ n) {C : SimpleGraph (Fin n)}
    (hC : IsCactus C) (k : ℕ) {Lc : Finset (Sym2 (Fin n))} (hnd : ∀ l ∈ Lc, ¬ l.IsDiag)
    [DecidableRel (linkSimpleGraph Lc).Adj] (w : Sym2 (Fin n) → ℝ)
    (hfeas : ∃ S, IsValidWCAP (cactusWeightDoubled C k) Lc S 2) :
    let F := Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
      (Cslib.Algorithms.Lean.Kruskal.kruskalGraph (linkSimpleGraph Lc) w)
    IsMinSpanningForestGraph (linkSimpleGraph Lc) w F ∧
      IsValidWCAP (cactusWeightDoubled C k) Lc F.edgeFinset 2 ∧
      2 * k + 2 ≤ minCut (addLinkWeights (cactusWeightDoubled C k) F.edgeFinset 2) := by
  classical
  intro F
  have hmax : IsSpanningForestGraph (linkSimpleGraph Lc) F :=
    Cslib.Algorithms.Lean.Kruskal.kruskalGraph_maximal_isAcyclic (linkSimpleGraph Lc) w
  have hmin : IsMinSpanningForestGraph (linkSimpleGraph Lc) w F := by
    refine ⟨hmax, fun F' hF' => ?_⟩
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    exact Cslib.Algorithms.Lean.Kruskal.sum_edgeFinset_kruskalGraph_le_of_maximal_isAcyclic
      (linkSimpleGraph Lc) w F' hF'
  exact ⟨hmin, msf_isValidWCAP (by simpa using hn) hC k hnd w hfeas hmin⟩

end Theorem2

/-! ### Algorithm 1 (`GWC`): Greedy Weight Coverage (`main.tex:338-367`) -/

section GWC

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Minimum cuts of `W` not yet covered by the partial link set `S`. -/
noncomputable def uncoveredMinCuts (W : V → V → ℕ) (S : Finset (Sym2 V)) : Finset (Finset V) :=
  (minCuts W).filter fun c => ¬ ∃ l ∈ S, LinkCoversCut c l

/-- Number of currently uncovered minimum cuts of `W` covered by link `l` (`a_l` in
`main.tex:351, 365`). -/
noncomputable def coveredCutsCount (W : V → V → ℕ) (S : Finset (Sym2 V)) (l : Sym2 V) : ℕ :=
  ((uncoveredMinCuts W S).filter fun c => SimpleGraph.crossesCut c l).card

/-- Greedy score `c(l) / a_l` of a link `l` (`main.tex:351, 365`). -/
noncomputable def gwcScore (cost : Sym2 V → ℝ) (W : V → V → ℕ) (S : Finset (Sym2 V))
    (l : Sym2 V) : ℝ :=
  cost l / (coveredCutsCount W S l : ℝ)

/-- Links in `L` that cover at least one currently uncovered minimum cut of `W`. -/
noncomputable def activeLinks (W : V → V → ℕ) (L S : Finset (Sym2 V)) : Finset (Sym2 V) :=
  L.filter fun l => 0 < coveredCutsCount W S l

theorem coveredCutsCount_pos_iff (W : V → V → ℕ) (S : Finset (Sym2 V)) (l : Sym2 V) :
    0 < coveredCutsCount W S l ↔ ∃ c ∈ uncoveredMinCuts W S, LinkCoversCut c l := by
  simp only [coveredCutsCount, Finset.card_pos, Finset.Nonempty, Finset.mem_filter,
    linkCoversCut_iff_crossesCut]

/-- Adding an active link strictly decreases the number of uncovered minimum cuts. -/
theorem card_uncoveredMinCuts_insert_lt (W : V → V → ℕ) (S : Finset (Sym2 V)) {l : Sym2 V}
    (hl : 0 < coveredCutsCount W S l) :
    (uncoveredMinCuts W (insert l S)).card < (uncoveredMinCuts W S).card := by
  obtain ⟨c₀, hc₀, hcov₀⟩ := (coveredCutsCount_pos_iff W S l).mp hl
  refine Finset.card_lt_card ⟨fun c hc => ?_, fun hsub => ?_⟩
  · simp only [uncoveredMinCuts, Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, fun ⟨e, he, h⟩ => hc.2 ⟨e, Finset.mem_insert_of_mem he, h⟩⟩
  · have hmem := hsub hc₀
    simp only [uncoveredMinCuts, Finset.mem_filter] at hmem
    exact hmem.2 ⟨l, Finset.mem_insert_self l S, hcov₀⟩

/-- One step of `GWC` (`algo:gwc`, `main.tex:350-355`): pick a link in `activeLinks W L S`
minimizing `gwcScore cost W S`, and repeat until `activeLinks W L S = ∅`. -/
noncomputable def gwcLoop (cost : Sym2 V → ℝ) (W : V → V → ℕ) (L S : Finset (Sym2 V)) :
    Finset (Sym2 V) := by
  classical
  exact if h : (activeLinks W L S).Nonempty then
    let l := (Finset.exists_min_image (activeLinks W L S) (gwcScore cost W S) h).choose
    gwcLoop cost W L (insert l S)
  else S
termination_by (uncoveredMinCuts W S).card
decreasing_by
  have hl_mem :
      (Finset.exists_min_image (activeLinks W L S) (gwcScore cost W S) h).choose ∈
        activeLinks W L S :=
    (Finset.exists_min_image (activeLinks W L S) (gwcScore cost W S) h).choose_spec.1
  exact card_uncoveredMinCuts_insert_lt W S (Finset.mem_filter.mp hl_mem).2

/-- **Algorithm 1 (`GWC`, `main.tex:338-360`)**: Greedy Weight Coverage starting from `S = ∅`. -/
noncomputable def gwc (cost : Sym2 V → ℝ) (W : V → V → ℕ) (L : Finset (Sym2 V)) :
    Finset (Sym2 V) :=
  gwcLoop cost W L ∅

private theorem gwcLoop_subset (cost : Sym2 V → ℝ) (W : V → V → ℕ) (L S : Finset (Sym2 V))
    (hS : S ⊆ L) :
    gwcLoop cost W L S ⊆ L := by
  classical
  unfold gwcLoop
  split_ifs with h
  · let l := (Finset.exists_min_image (activeLinks W L S) (gwcScore cost W S) h).choose
    have hl_mem : l ∈ activeLinks W L S :=
      (Finset.exists_min_image (activeLinks W L S) (gwcScore cost W S) h).choose_spec.1
    have hdec := card_uncoveredMinCuts_insert_lt W S (Finset.mem_filter.mp hl_mem).2
    exact gwcLoop_subset cost W L (insert l S)
      (Finset.insert_subset (Finset.mem_filter.mp hl_mem).1 hS)
  · exact hS
termination_by (uncoveredMinCuts W S).card

private theorem gwcLoop_active_empty (cost : Sym2 V → ℝ) (W : V → V → ℕ) (L S : Finset (Sym2 V)) :
    activeLinks W L (gwcLoop cost W L S) = ∅ := by
  classical
  unfold gwcLoop
  split_ifs with h
  · let l := (Finset.exists_min_image (activeLinks W L S) (gwcScore cost W S) h).choose
    have hl_mem : l ∈ activeLinks W L S :=
      (Finset.exists_min_image (activeLinks W L S) (gwcScore cost W S) h).choose_spec.1
    have hdec := card_uncoveredMinCuts_insert_lt W S (Finset.mem_filter.mp hl_mem).2
    exact gwcLoop_active_empty cost W L (insert l S)
  · exact Finset.not_nonempty_iff_eq_empty.mp h
termination_by (uncoveredMinCuts W S).card

/-- Soundness of Algorithm 1 (`GWC`): whenever a feasible WCAP solution exists in `L` (loop-free),
`gwc` returns a valid WCAP solution `S ⊆ L`. -/
theorem gwc_isValidWCAP (hV : 2 ≤ Fintype.card V) (W : V → V → ℕ)
    {L : Finset (Sym2 V)} (hnd : ∀ l ∈ L, ¬ l.IsDiag) {wLink : ℕ} (hw : 0 < wLink)
    (cost : Sym2 V → ℝ) (hfeas : ∃ S₀, IsValidWCAP W L S₀ wLink) :
    IsValidWCAP W L (gwc cost W L) wLink := by
  have hSub : gwc cost W L ⊆ L := gwcLoop_subset cost W L ∅ (Finset.empty_subset L)
  have hndS : ∀ l ∈ gwc cost W L, ¬ l.IsDiag := fun l hl => hnd l (hSub hl)
  rw [isValidWCAP_iff_coversAllMinCuts hV W hSub hndS hw, coversAllMinCuts_iff]
  obtain ⟨S₀, hS₀⟩ := hfeas
  have hcov₀ : CoversAllMinCuts W S₀ :=
    (isValidWCAP_iff_coversAllMinCuts hV W hS₀.subset hS₀.no_diag hw).mp hS₀
  rw [coversAllMinCuts_iff] at hcov₀
  have hempty : activeLinks W L (gwc cost W L) = ∅ := gwcLoop_active_empty cost W L ∅
  intro c hc
  by_contra huncov
  have huc : c ∈ uncoveredMinCuts W (gwc cost W L) :=
    Finset.mem_filter.mpr ⟨hc, huncov⟩
  obtain ⟨l, hlS₀, hcross⟩ := hcov₀ c hc
  have hl_act : l ∈ activeLinks W L (gwc cost W L) :=
    Finset.mem_filter.mpr ⟨hS₀.subset hlS₀,
      (coveredCutsCount_pos_iff W _ l).mpr ⟨c, huc, hcross⟩⟩
  rw [hempty] at hl_act
  exact Finset.notMem_empty l hl_act

private theorem natCard_components_insert_lt (W : V → V → ℕ) (S : Finset (Sym2 V)) {l : Sym2 V}
    (hl_pos : 0 < coveredCutsCount W S l) :
    Nat.card (linkSimpleGraph (insert l S)).ConnectedComponent <
      Nat.card (linkSimpleGraph S).ConnectedComponent := by
  obtain ⟨c, hc_uc, hcross⟩ := (coveredCutsCount_pos_iff W S l).mp hl_pos
  have hc_uncov : ¬ ∃ e ∈ S, LinkCoversCut c e := (Finset.mem_filter.mp hc_uc).2
  have hle : linkSimpleGraph S ≤ linkSimpleGraph (insert l S) := by
    intro x y hxy
    rw [linkSimpleGraph_adj] at hxy ⊢
    exact ⟨Finset.mem_insert_of_mem hxy.1, hxy.2⟩
  let φ : (linkSimpleGraph S).ConnectedComponent →
      (linkSimpleGraph (insert l S)).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
  have hsurj : Function.Surjective φ := by
    intro d
    obtain ⟨v, rfl⟩ := Quot.exists_rep d
    exact ⟨(linkSimpleGraph S).connectedComponentMk v, rfl⟩
  have : Finite (linkSimpleGraph S).ConnectedComponent :=
    Finite.of_surjective _ Quot.exists_rep
  have : Finite (linkSimpleGraph (insert l S)).ConnectedComponent :=
    Finite.of_surjective _ Quot.exists_rep
  have hnot_inj : ¬ Function.Injective φ := by
    induction l using Sym2.ind with
    | _ u v =>
      rw [linkCoversCut_mk_iff] at hcross
      have huv_ne : u ≠ v := by
        rcases hcross with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact fun heq => hv (heq ▸ hu)
        · exact fun heq => hu (heq ▸ hv)
      have hnr : ¬ (linkSimpleGraph S).Reachable u v := by
        intro hr
        rcases hcross with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · obtain ⟨p⟩ := hr
          obtain ⟨e, he, hout⟩ := walk_exists_outgoingEdge p hu hv
          have heS : e ∈ S := linkSimpleGraph_edgeSet_subset S (p.edges_subset_edgeSet he)
          have hcov : LinkCoversCut c e := by
            induction e using Sym2.ind with
            | _ x y =>
              exact (linkCoversCut_mk_iff c x y).mpr ((SimpleGraph.isOutgoingEdge_mk).mp hout).2
          exact hc_uncov ⟨e, heS, hcov⟩
        · obtain ⟨p⟩ := hr.symm
          obtain ⟨e, he, hout⟩ := walk_exists_outgoingEdge p hv hu
          have heS : e ∈ S := linkSimpleGraph_edgeSet_subset S (p.edges_subset_edgeSet he)
          have hcov : LinkCoversCut c e := by
            induction e using Sym2.ind with
            | _ x y =>
              exact (linkCoversCut_mk_iff c x y).mpr ((SimpleGraph.isOutgoingEdge_mk).mp hout).2
          exact hc_uncov ⟨e, heS, hcov⟩
      have hcomp_ne :
          (linkSimpleGraph S).connectedComponentMk u ≠
            (linkSimpleGraph S).connectedComponentMk v := fun hEq =>
        hnr (SimpleGraph.ConnectedComponent.eq.mp hEq)
      have hphi_eq :
          φ ((linkSimpleGraph S).connectedComponentMk u) =
            φ ((linkSimpleGraph S).connectedComponentMk v) := by
        change (linkSimpleGraph (insert s(u, v) S)).connectedComponentMk u =
          (linkSimpleGraph (insert s(u, v) S)).connectedComponentMk v
        apply SimpleGraph.ConnectedComponent.eq.mpr
        exact ((linkSimpleGraph_adj (insert s(u, v) S) u v).mpr
          ⟨Finset.mem_insert_self _ _, huv_ne⟩).reachable
      exact fun hinj => hcomp_ne (hinj hphi_eq)
  have hle_card : Nat.card (linkSimpleGraph (insert l S)).ConnectedComponent ≤
      Nat.card (linkSimpleGraph S).ConnectedComponent :=
    Nat.card_le_card_of_surjective φ hsurj
  rcases eq_or_lt_of_le hle_card with hEq | hlt
  · let _ := Fintype.ofFinite (linkSimpleGraph S).ConnectedComponent
    let _ := Fintype.ofFinite (linkSimpleGraph (insert l S)).ConnectedComponent
    have hfeq : Fintype.card (linkSimpleGraph S).ConnectedComponent =
        Fintype.card (linkSimpleGraph (insert l S)).ConnectedComponent := by
      simpa [Nat.card_eq_fintype_card] using hEq.symm
    exact absurd ((Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hsurj, hfeq⟩).1 hnot_inj
  · exact hlt

private theorem gwcLoop_card_add_components (cost : Sym2 V → ℝ) (W : V → V → ℕ)
    (L S : Finset (Sym2 V)) :
    (gwcLoop cost W L S).card ≤
      S.card + (Nat.card (linkSimpleGraph S).ConnectedComponent - 1) := by
  classical
  unfold gwcLoop
  split_ifs with h
  · dsimp only
    let l := (Finset.exists_min_image (activeLinks W L S) (gwcScore cost W S) h).choose
    have hl_mem : l ∈ activeLinks W L S :=
      (Finset.exists_min_image (activeLinks W L S) (gwcScore cost W S) h).choose_spec.1
    have hl_pos : 0 < coveredCutsCount W S l := (Finset.mem_filter.mp hl_mem).2
    have hdec := card_uncoveredMinCuts_insert_lt W S hl_pos
    obtain ⟨c, hc_uc, hcross⟩ := (coveredCutsCount_pos_iff W S l).mp hl_pos
    have hl_notS : l ∉ S := fun hlS => (Finset.mem_filter.mp hc_uc).2 ⟨l, hlS, hcross⟩
    have hcomp_lt := natCard_components_insert_lt W S hl_pos
    have hih := gwcLoop_card_add_components cost W L (insert l S)
    have hcard_ins : (insert l S).card = S.card + 1 := Finset.card_insert_of_notMem hl_notS
    have hpos_comp : 1 ≤ Nat.card (linkSimpleGraph (insert l S)).ConnectedComponent := by
      have : Finite (linkSimpleGraph (insert l S)).ConnectedComponent :=
        Finite.of_surjective _ Quot.exists_rep
      obtain ⟨x, _⟩ := ((mem_minCuts_iff W c).mp (Finset.mem_filter.mp hc_uc).1).1.1
      have : Nonempty (linkSimpleGraph (insert l S)).ConnectedComponent :=
        ⟨(linkSimpleGraph (insert l S)).connectedComponentMk x⟩
      exact Nat.card_pos
    change (gwcLoop cost W L (insert l S)).card ≤ _
    omega
  · omega
termination_by (uncoveredMinCuts W S).card

/-- Every solution returned by Algorithm 1 (`GWC`) contains at most `|V| - 1` links
(`main.tex:367`). -/
theorem gwc_card_le (cost : Sym2 V → ℝ) (W : V → V → ℕ) (L : Finset (Sym2 V)) :
    (gwc cost W L).card ≤ Fintype.card V - 1 := by
  have h := gwcLoop_card_add_components cost W L ∅
  have hbot : linkSimpleGraph (∅ : Finset (Sym2 V)) = ⊥ := by
    ext u v
    simp [linkSimpleGraph_adj]
  have hcard_comp : Nat.card (linkSimpleGraph (∅ : Finset (Sym2 V))).ConnectedComponent =
      Fintype.card V := by
    have hbij :
        Function.Bijective (linkSimpleGraph (∅ : Finset (Sym2 V))).connectedComponentMk := by
      refine ⟨fun u v heq => ?_, fun c => Quot.exists_rep c⟩
      have hr : (⊥ : SimpleGraph V).Reachable u v := by
        rw [← hbot]
        exact SimpleGraph.ConnectedComponent.eq.mp heq
      obtain ⟨p⟩ := hr
      cases p with
      | nil => rfl
      | cons h _ => exact False.elim h
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm
  rw [Finset.card_empty, zero_add, hcard_comp] at h
  exact h

end GWC

/-! ### Exact ILP Formulation (`eq:ilp`, `main.tex:571-576`) -/

section ExactILP

variable {V : Type*}

/-- Objective function `∑_{l ∈ L} x_l * c(l)` of the exact ILP (`eq:ilp`, `main.tex:572`). -/
def ilpObjective (L : Finset (Sym2 V)) (cost : Sym2 V → ℝ) (x : Sym2 V → ℕ) : ℝ :=
  ∑ l ∈ L, (x l : ℝ) * cost l

/-- Selected link subset corresponding to a binary ILP vector `x`. -/
def ilpSupport (L : Finset (Sym2 V)) (x : Sym2 V → ℕ) : Finset (Sym2 V) :=
  L.filter fun l => x l = 1

/-- Binary indicator vector of a link subset `S`. -/
def indicatorOfFinset [DecidableEq V] (S : Finset (Sym2 V)) (l : Sym2 V) : ℕ :=
  if l ∈ S then 1 else 0

/-- Evaluation formula for `indicatorOfFinset`. -/
theorem indicatorOfFinset_apply [DecidableEq V] (S : Finset (Sym2 V)) (l : Sym2 V) :
    indicatorOfFinset S l = if l ∈ S then 1 else 0 := by
  rfl

/-- The support of `indicatorOfFinset S` inside `L` equals `S` whenever `S ⊆ L`. -/
theorem ilpSupport_indicatorOfFinset [DecidableEq V] {L S : Finset (Sym2 V)} (hSL : S ⊆ L) :
    ilpSupport L (indicatorOfFinset S) = S := by
  ext l
  simp only [ilpSupport, indicatorOfFinset]
  by_cases h : l ∈ S
  · simp [h, hSL h]
  · simp [h]

theorem ilpObjective_eq_setCost {L : Finset (Sym2 V)} (cost : Sym2 V → ℝ) {x : Sym2 V → ℕ}
    (hbin : ∀ l ∈ L, x l = 0 ∨ x l = 1) :
    ilpObjective L cost x = setCost cost (ilpSupport L x) := by
  rw [setCost_eq_sum]
  unfold ilpObjective ilpSupport
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun l hl => ?_
  rcases hbin l hl with h0 | h1
  · simp [h0]
  · simp [h1]

theorem ilpObjective_indicatorOfFinset [DecidableEq V] {L S : Finset (Sym2 V)} (hSL : S ⊆ L)
    (cost : Sym2 V → ℝ) :
    ilpObjective L cost (indicatorOfFinset S) = setCost cost S := by
  rw [ilpObjective_eq_setCost cost (fun l _ => by unfold indicatorOfFinset; split_ifs <;> simp),
    ilpSupport_indicatorOfFinset hSL]

variable [Fintype V] [DecidableEq V]

/-- Feasibility of a binary vector `x : Sym2 V → ℕ` for the exact ILP (`eq:ilp`,
`main.tex:571-576`): `x_l ∈ {0, 1}` for every `l ∈ L` and `∑_{l ∈ L} cut(c, l) * x_l ≥ 1` for
every minimum cut `c ∈ C_G`. -/
def IsILPFeasible (W : V → V → ℕ) (L : Finset (Sym2 V)) (x : Sym2 V → ℕ) : Prop :=
  (∀ l ∈ L, x l = 0 ∨ x l = 1) ∧
    ∀ c ∈ minCuts W, 1 ≤ ∑ l ∈ L, cutIndicator c l * x l

/-- Rooted-cut feasibility (using `rootedMinCuts W r` per `main.tex:200`). -/
def IsRootedILPFeasible (W : V → V → ℕ) (r : V) (L : Finset (Sym2 V)) (x : Sym2 V → ℕ) : Prop :=
  (∀ l ∈ L, x l = 0 ∨ x l = 1) ∧
    ∀ c ∈ rootedMinCuts W r, 1 ≤ ∑ l ∈ L, cutIndicator c l * x l

/-- For a symmetric multigraph `W`, the rooted ILP (`main.tex:200, 571-576`) has the exact same
feasible set as the full-cut ILP. -/
theorem isRootedILPFeasible_iff_isILPFeasible {W : V → V → ℕ} (hW : IsMultigraph W) (r : V)
    (L : Finset (Sym2 V)) (x : Sym2 V → ℕ) :
    IsRootedILPFeasible W r L x ↔ IsILPFeasible W L x := by
  refine and_congr_right fun _ =>
    ⟨fun h c hc => ?_, fun h c hc => h c ((mem_rootedMinCuts_iff W r c).mp hc).1⟩
  by_cases hr : r ∈ c
  · have hc' : Finset.univ \ c ∈ rootedMinCuts W r :=
      (mem_rootedMinCuts_iff W r _).mpr ⟨compl_mem_minCuts hW hc, by simp [hr]⟩
    have hsum : ∑ l ∈ L, cutIndicator (Finset.univ \ c) l * x l =
        ∑ l ∈ L, cutIndicator c l * x l := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have heq : cutIndicator (Finset.univ \ c) l = cutIndicator c l := by
        by_cases h1 : LinkCoversCut c l
        · rw [cutIndicator_eq_one_of_covers h1,
            cutIndicator_eq_one_of_covers ((linkCoversCut_compl_iff c l).mpr h1)]
        · rw [cutIndicator_eq_zero_of_not_covers h1,
            cutIndicator_eq_zero_of_not_covers (mt (linkCoversCut_compl_iff c l).mp h1)]
      rw [heq]
    rw [← hsum]
    exact h _ hc'
  · exact h c ((mem_rootedMinCuts_iff W r c).mpr ⟨hc, hr⟩)

/-- A binary vector `x` on `L` is feasible for the ILP (`eq:ilp`) if and only if its support
`ilpSupport L x` covers all minimum cuts of `W`. -/
theorem isILPFeasible_iff_coversAllMinCuts (W : V → V → ℕ) {L : Finset (Sym2 V)}
    {x : Sym2 V → ℕ} (hbin : ∀ l ∈ L, x l = 0 ∨ x l = 1) :
    IsILPFeasible W L x ↔ CoversAllMinCuts W (ilpSupport L x) := by
  rw [coversAllMinCuts_iff]
  refine ⟨fun h c hc => ?_, fun h => ⟨hbin, fun c hc => ?_⟩⟩
  · have hpos : 0 < ∑ l ∈ L, cutIndicator c l * x l := h.2 c hc
    obtain ⟨l, hl, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    rcases hbin l hl with h0 | h1
    · simp [h0] at hterm
    · have hcov : LinkCoversCut c l := by
        by_contra hnc
        have hci0 : cutIndicator c l = 0 := cutIndicator_eq_zero_of_not_covers hnc
        simp [hci0] at hterm
      exact ⟨l, Finset.mem_filter.mpr ⟨hl, h1⟩, hcov⟩
  · obtain ⟨l, hl, hcov⟩ := h c hc
    obtain ⟨hlL, hxl⟩ := Finset.mem_filter.mp hl
    have h1 : cutIndicator c l * x l = 1 := by
      rw [cutIndicator_eq_one_of_covers hcov, hxl, mul_one]
    exact h1 ▸ Finset.single_le_sum (f := fun e => cutIndicator c e * x e)
      (fun _ _ => Nat.zero_le _) hlL

/-- Exact feasibility equivalence between the ILP (`eq:ilp`, `main.tex:571-576`) and WCAP. -/
theorem isILPFeasible_iff_isValidWCAP (hV : 2 ≤ Fintype.card V) (W : V → V → ℕ)
    {L : Finset (Sym2 V)} (hnd : ∀ l ∈ L, ¬ l.IsDiag) {wLink : ℕ} (hw : 0 < wLink)
    {x : Sym2 V → ℕ} (hbin : ∀ l ∈ L, x l = 0 ∨ x l = 1) :
    IsILPFeasible W L x ↔ IsValidWCAP W L (ilpSupport L x) wLink := by
  have hSub : ilpSupport L x ⊆ L := Finset.filter_subset _ L
  have hndS : ∀ l ∈ ilpSupport L x, ¬ l.IsDiag := fun l hl => hnd l (hSub hl)
  rw [isILPFeasible_iff_coversAllMinCuts W hbin,
    isValidWCAP_iff_coversAllMinCuts hV W hSub hndS hw]

/-- Exact optimality equivalence between the ILP (`eq:ilp`, `main.tex:571-576`) and WCAP: a binary
vector `x` is an optimal solution to the ILP if and only if `ilpSupport L x` is an optimal WCAP
augmentation in `L`. -/
theorem ilp_optimal_iff_wcap_optimal (hV : 2 ≤ Fintype.card V) (W : V → V → ℕ)
    {L : Finset (Sym2 V)} (hnd : ∀ l ∈ L, ¬ l.IsDiag) {wLink : ℕ} (hw : 0 < wLink)
    (cost : Sym2 V → ℝ) {x : Sym2 V → ℕ} (hbin : ∀ l ∈ L, x l = 0 ∨ x l = 1) :
    (IsILPFeasible W L x ∧ ∀ y, IsILPFeasible W L y →
        ilpObjective L cost x ≤ ilpObjective L cost y) ↔
      (IsValidWCAP W L (ilpSupport L x) wLink ∧ ∀ S', IsValidWCAP W L S' wLink →
        setCost cost (ilpSupport L x) ≤ setCost cost S') := by
  rw [isILPFeasible_iff_isValidWCAP hV W hnd hw hbin, ilpObjective_eq_setCost cost hbin]
  refine and_congr_right fun _ => ⟨fun hopt S' hS' => ?_, fun hopt y hy => ?_⟩
  · have hbin' : ∀ l ∈ L, indicatorOfFinset S' l = 0 ∨ indicatorOfFinset S' l = 1 :=
      fun l _ => by unfold indicatorOfFinset; split_ifs <;> simp
    have hfeas' : IsILPFeasible W L (indicatorOfFinset S') := by
      rw [isILPFeasible_iff_isValidWCAP hV W hnd hw hbin',
        ilpSupport_indicatorOfFinset hS'.subset]
      exact hS'
    rw [← ilpObjective_indicatorOfFinset hS'.subset cost]
    exact hopt _ hfeas'
  · rw [ilpObjective_eq_setCost cost hy.1]
    exact hopt (ilpSupport L y) ((isILPFeasible_iff_isValidWCAP hV W hnd hw hy.1).mp hy)

end ExactILP

end Papers.arxiv_2402_07753
