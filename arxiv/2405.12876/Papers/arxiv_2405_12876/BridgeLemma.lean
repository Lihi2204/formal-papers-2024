module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Böhm, Zachary Friggstad, Tobias
   Mömke, Joachim Spoerhase, "Approximating Traveling Salesman Problems Using a Bridge Lemma",
   arXiv:2405.12876, https://arxiv.org/abs/2405.12876. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12876.RootedForest
public import Papers.arxiv_2405_12876.DirectedForest
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# The Bridge Lemma (Lemma 3 and Theorem 3)

Proves Lemma 3 (`lem:support`, `main.tex:249-251`) and Theorem 3 (`thm:bridge`,
`main.tex:153-155` and `main.tex:285-293`), adapting the Steiner-tree bridge lemma to $T$-rooted
spanning forests.

## Main results

- `minRootedForestCost_le_sum_drop_mul`: **Lemma 3 (`lem:support`)** — for any fractional cover
  `z` of `V \ T`, `c_T ≤ ∑ S, drop_T(S) * z S`.
- `expected_minRootedForestCost_le`: **Theorem 3 (`thm:bridge`)** — if a distribution `μ` over
  subsets `S ⊆ V` misses every `v ∈ V \ T` with probability at most `γ`, then
  `∑ S, μ S * c_{T ∪ S} ≤ γ * c_T`.
- `expected_minRootedForestCost_le_pmf` / `expected_minRootedForestCost_le_rat`: `PMF` and
  rational-distribution corollaries matching the exact statement of Theorem 3.
-/

public section

namespace Papers.arxiv_2405_12876

open scoped BigOperators

section BottleneckAndTreeHelpers

variable {V : Type*}

private noncomputable def choosePath {F : SimpleGraph V} {u v : V} (h : F.Reachable u v) :
    F.Path u v :=
  ⟨h.exists_isPath.choose, h.exists_isPath.choose_spec⟩

private theorem path_eq_of_isAcyclic {F : SimpleGraph V} (hacyc : F.IsAcyclic) {u v : V}
    (p₁ p₂ : F.Path u v) : p₁ = p₂ :=
  (hacyc.subsingleton_path u v).elim p₁ p₂

private theorem path_props_of_eq_end {F : SimpleGraph V} (hacyc : F.IsAcyclic) {u v w : V}
    (hvw : v = w) (p₁ : F.Path u v) (p₂ : F.Path u w) :
    p₁.1.length = p₂.1.length ∧ p₁.1.edges = p₂.1.edges ∧
      (∀ x (h : F.Adj u x) (q : F.Walk x v), p₁.1 = SimpleGraph.Walk.cons h q →
        ∀ y (h' : F.Adj u y) (q' : F.Walk y w), p₂.1 = SimpleGraph.Walk.cons h' q' → x = y) := by
  subst hvw
  have h := path_eq_of_isAcyclic hacyc p₁ p₂
  rw [h]
  refine ⟨rfl, rfl, fun x hx q hq y hy q' hq' ↦ ?_⟩
  rw [hq] at hq'
  cases hq'
  rfl

/-- Bottleneck cost `c'(u, v)` along the unique `u`-`v` path in an acyclic graph `F`, returning `0`
when `u = v` or `u` and `v` lie in different components of `F`. -/
private noncomputable def bottleneck (F : SimpleGraph V) (c : Sym2 V → ℝ) (u v : V) : ℝ := by
  classical
  exact
    if h : F.Reachable u v then
      let E : Finset (Sym2 V) := (choosePath h).1.edges.toFinset
      if hne : E.Nonempty then (E.image c).max' (hne.image c) else 0
    else 0

private theorem bottleneck_nonneg {F : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ c e) (u v : V) : 0 ≤ bottleneck F c u v := by
  classical
  unfold bottleneck
  by_cases h : F.Reachable u v
  · simp only [h, ↓reduceDIte]
    by_cases hne : (choosePath h).1.edges.toFinset.Nonempty
    · simp only [hne, ↓reduceDIte]
      obtain ⟨e, he⟩ := hne
      exact (hc e).trans (Finset.le_max' _ _ (Finset.mem_image_of_mem c he))
    · simp only [hne, ↓reduceDIte]; exact le_rfl
  · simp only [h, ↓reduceDIte]; exact le_rfl

private theorem bottleneck_eq_of_isPath {F : SimpleGraph V} (hacyc : F.IsAcyclic)
    {c : Sym2 V → ℝ} {u v : V} (p : F.Walk u v) (hp : p.IsPath) :
    by
      classical
      exact bottleneck F c u v =
        if hne : p.edges.toFinset.Nonempty then
          (p.edges.toFinset.image c).max' (hne.image c)
        else 0 := by
  classical
  have hr : F.Reachable u v := p.reachable
  unfold bottleneck
  simp only [hr, ↓reduceDIte]
  have hpeq : (choosePath hr).1 = p :=
    congrArg Subtype.val (path_eq_of_isAcyclic hacyc (choosePath hr) ⟨p, hp⟩)
  simp only [hpeq]

private theorem bottleneck_comm {F : SimpleGraph V} (hacyc : F.IsAcyclic)
    (c : Sym2 V → ℝ) (u v : V) : bottleneck F c u v = bottleneck F c v u := by
  classical
  by_cases hr : F.Reachable u v
  · obtain ⟨p, hp⟩ := hr.exists_isPath
    rw [bottleneck_eq_of_isPath hacyc p hp, bottleneck_eq_of_isPath hacyc p.reverse hp.reverse]
    have hset : p.reverse.edges.toFinset = p.edges.toFinset := by
      ext e
      simp [SimpleGraph.Walk.edges_reverse]
    simp only [hset]
  · have hr' : ¬ F.Reachable v u := fun h ↦ hr h.symm
    unfold bottleneck
    simp only [hr, hr', ↓reduceDIte]

private theorem bottleneck_eq_of_adj {F : SimpleGraph V} (hacyc : F.IsAcyclic)
    {c : Sym2 V → ℝ} {u v : V} (huv : F.Adj u v) : bottleneck F c u v = c s(u, v) := by
  classical
  let p : F.Walk u v := SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil
  have hp : p.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [huv.ne])
  rw [bottleneck_eq_of_isPath hacyc p hp]
  have hE : p.edges.toFinset = {s(u, v)} := by
    ext e; simp [p]
  simp only [hE, Finset.singleton_nonempty, ↓reduceDIte, Finset.image_singleton,
    Finset.max'_singleton]

private theorem le_bottleneck_of_mem_edges {F : SimpleGraph V} (hacyc : F.IsAcyclic)
    {c : Sym2 V → ℝ} {u v : V} (p : F.Walk u v) (hp : p.IsPath) {e : Sym2 V} (he : e ∈ p.edges) :
    c e ≤ bottleneck F c u v := by
  classical
  rw [bottleneck_eq_of_isPath hacyc p hp]
  have he' : e ∈ p.edges.toFinset := List.mem_toFinset.2 he
  have hne : p.edges.toFinset.Nonempty := ⟨e, he'⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem c he')

private theorem bottleneck_le_of_isPath {F : SimpleGraph V} (hacyc : F.IsAcyclic)
    {c : Sym2 V → ℝ} {u v : V} (p : F.Walk u v) (hp : p.IsPath) {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ e ∈ p.edges, c e ≤ M) : bottleneck F c u v ≤ M := by
  classical
  rw [bottleneck_eq_of_isPath hacyc p hp]
  split_ifs with hne
  · rw [Finset.max'_le_iff]
    intro r hr
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hr
    exact hle e (List.mem_toFinset.1 he)
  · exact hM

private theorem edge_adj_of_ne {u v : V} (huv : u ≠ v) : (SimpleGraph.edge u v).Adj u v :=
  (SimpleGraph.edge_adj u v u v).2 ⟨Or.inl ⟨rfl, rfl⟩, huv⟩

private theorem reachable_deleteEdge_of_not_mem {H : SimpleGraph V} {u v x y : V}
    (w : H.Walk x y) (hnot : s(u, v) ∉ w.edges) : (H.deleteEdges {s(u, v)}).Reachable x y := by
  induction w with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons r s z hrs w' ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
    exact (SimpleGraph.deleteEdges_adj.2
      ⟨hrs, by simp [Ne.symm hnot.1]⟩).reachable.trans (ih hnot.2)

/-- Deleting an edge `s(a, b)` of an acyclic graph `F` disconnects `a` and `b`. -/
private theorem not_reachable_deleteEdge_self {F : SimpleGraph V} (hacyc : F.IsAcyclic)
    {a b : V} (hab : F.Adj a b) : ¬ (F.deleteEdges {s(a, b)}).Reachable a b := by
  classical
  intro ⟨w⟩
  let p := w.toPath
  have hp_sub : p.1.edges ⊆ w.edges := SimpleGraph.Walk.edges_toPath_subset_edges w
  have hab_not : s(a, b) ∉ p.1.edges := fun h ↦ by
    have hw := hp_sub h
    have hadj := w.adj_of_mem_edges hw
    exact (SimpleGraph.deleteEdges_adj.1 hadj).2 (Set.mem_singleton _)
  let pF : F.Walk a b := p.1.mapLe (SimpleGraph.deleteEdges_le _)
  have hpF_path : pF.IsPath := p.2.mapLe _
  let qF : F.Walk a b := SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil
  have hqF_path : qF.IsPath :=
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hab.ne])
  have heq : pF = qF :=
    congrArg Subtype.val (path_eq_of_isAcyclic hacyc ⟨pF, hpF_path⟩ ⟨qF, hqF_path⟩)
  have hmem : s(a, b) ∈ pF.edges := by rw [heq]; simp [qF]
  have hmem' : s(a, b) ∈ p.1.edges := by
    simpa [pF, SimpleGraph.Walk.edges_map] using hmem
  exact hab_not hmem'

/-- Along a path in an acyclic graph `F`, if `distF` increases on the first step, then `distF`
strictly increases at every step of the path. -/
private theorem dist_lt_along_path {F : SimpleGraph V} (dist : V → ℕ) (parent : V → V)
    (hstep : ∀ u v, F.Adj u v → (parent v = u ∧ dist u + 1 = dist v) ∨
      (parent u = v ∧ dist v + 1 = dist u))
    {x y : V} (p : F.Walk x y) (hp : p.IsPath) (hfirst : ∀ z (h : F.Adj x z) (q : F.Walk z y),
      p = SimpleGraph.Walk.cons h q → parent z = x ∧ dist x + 1 = dist z) :
    x ≠ y → dist x < dist y := by
  induction p with
  | nil => intro hne; exact (hne rfl).elim
  | @cons a b c hab q ih =>
    intro _
    have h1 := hfirst b hab q rfl
    cases q with
    | nil => omega
    | @cons _ d _ hbd q' =>
      have hne_ad : a ≠ d := by
        have hnd := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
        exact fun h ↦ hnd.1 (Or.inr (h ▸ SimpleGraph.Walk.start_mem_support q'))
      have hdown : parent d = b ∧ dist b + 1 = dist d := by
        rcases hstep b d hbd with h | h
        · exact h
        · exfalso
          have : d = a := h.1.symm.trans h1.1
          exact hne_ad this.symm
      have hq_path : (SimpleGraph.Walk.cons hbd q').IsPath := hp.of_cons
      have hlt_rest : dist b < dist c := by
        refine ih hq_path ?_ ?_
        · intro z hbz q₂ heq
          cases heq
          exact hdown
        · intro hbc
          have hnd := hq_path.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (hbc ▸ SimpleGraph.Walk.end_mem_support q')
      omega

/-- Exchange lemma (`main.tex:278-280`): for any `T`-rooted spanning forest `F` of `G` and any
`T`-rooted directed spanning forest `F_dir` in the component-complete digraph `D'` with bottleneck
costs `c'`, we have `forestCost c F ≤ digraphArcCost c' F_dir`. -/
private theorem forestCost_le_digraphArcCost_bottleneck [Fintype V] {G F : SimpleGraph V}
    {c : Sym2 V → ℝ} {T : Finset V} (hF : IsRootedSpanningForest G T F)
    {F_dir : Digraph V}
    (hF_dir : IsDirectedRootedSpanningForest
      { Adj := fun u v ↦ F.Reachable u v ∧ u ≠ v } T F_dir) :
    forestCost c F ≤ digraphArcCost (bottleneck F c) F_dir := by
  classical
  let KF : SimpleGraph V :=
    { Adj := fun u v ↦ F.Reachable u v ∧ u ≠ v
      symm := ⟨fun _ _ ⟨hr, hne⟩ ↦ ⟨hr.symm, hne.symm⟩⟩
      loopless := ⟨fun _ ⟨_, hne⟩ ↦ hne rfl⟩ }
  have hKF_reach_F : ∀ {x y : V}, KF.Reachable x y → F.Reachable x y := by
    intro x y ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons r s z hrs _ ih => exact hrs.1.trans ih
  let H₀ : SimpleGraph V := SimpleGraph.fromRel F_dir.Adj
  have hH₀_le : H₀ ≤ KF := by
    intro u v huv
    rw [SimpleGraph.fromRel_adj] at huv
    rcases huv with ⟨hne, huv | hvu⟩
    · exact ⟨(hF_dir.le huv).1, hne⟩
    · exact ⟨(hF_dir.le hvu).1.symm, hne⟩
  have hH₀_acyc : H₀.IsAcyclic := hF_dir.isBranching.toSimpleGraph_isAcyclic
  have hH₀_forest : IsRootedSpanningForest KF T H₀ := by
    refine ⟨hH₀_le, hH₀_acyc, fun v ↦ ?_⟩
    obtain ⟨t, htT, htv⟩ := hF_dir.reachable v
    have hvt : H₀.Reachable v t := by
      have htv_H : H₀.Reachable t v := by
        induction htv with
        | refl => exact SimpleGraph.Reachable.rfl
        | @tail a b _ hab ih =>
          have hne : a ≠ b := (hF_dir.le hab).2
          exact ih.trans (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hne,
            Or.inl hab⟩))
      exact htv_H.symm
    refine ⟨t, ⟨htT, hvt⟩, fun t' ⟨ht'T, hvt'⟩ ↦ ?_⟩
    exact eq_of_mem_of_reachable hF ht'T htT (hKF_reach_F ((hvt'.symm.trans hvt).mono hH₀_le))
  let cSym : Sym2 V → ℝ :=
    Sym2.lift ⟨bottleneck F c, fun u v ↦ bottleneck_comm hF.acyclic c u v⟩
  have hcSym_mk : ∀ u v : V, cSym s(u, v) = bottleneck F c u v := fun _ _ ↦ rfl
  have hcost_H₀ : forestCost cSym H₀ = digraphArcCost (bottleneck F c) F_dir := by
    rw [forestCost_eq_sum, digraphArcCost_eq_sum]
    symm
    refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      have hadj : F_dir.Adj p.1 p.2 := (Finset.mem_filter.1 hp).2
      have hne : p.1 ≠ p.2 := (hF_dir.le hadj).2
      exact SimpleGraph.mem_edgeFinset.2 ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl hadj⟩)
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : F_dir.Adj p₁.1 p₁.2 := (Finset.mem_filter.1 hp₁).2
      have h2 : F_dir.Adj p₂.1 p₂.2 := (Finset.mem_filter.1 hp₂).2
      rcases Sym2.eq_iff.1 heq with ⟨h11, h22⟩ | ⟨h12, h21⟩
      · exact Prod.ext h11 h22
      · exfalso
        have hback : F_dir.Adj p₁.2 p₁.1 := h12.symm ▸ h21.symm ▸ h2
        have hreach : Relation.TransGen F_dir.Adj p₁.1 p₁.1 :=
          Relation.TransGen.head h1 (Relation.TransGen.single hback)
        exact hF_dir.isBranching.2 hreach
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : H₀.Adj u v := SimpleGraph.mem_edgeFinset.1 he
        rw [SimpleGraph.fromRel_adj] at huv
        rcases huv.2 with h | h
        · exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩
        · exact ⟨(v, u), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, Sym2.eq_swap⟩
    · intro p _; rfl
  -- Strong induction on `(H.edgeSet \ F.edgeSet).ncard` (avoids `Fintype` edgeSet diamonds!).
  have hmain : ∀ k : ℕ, ∀ H : SimpleGraph V,
      IsRootedSpanningForest KF T H → (H.edgeSet \ F.edgeSet).ncard = k →
      forestCost c F ≤ forestCost cSym H := by
    intro k
    induction k with
    | zero =>
      intro H hH hcard0
      have hsub_set : H.edgeSet ⊆ F.edgeSet := Set.sdiff_eq_empty.1
        ((Set.ncard_eq_zero (Set.toFinite _)).1 hcard0)
      have hsub : H.edgeFinset ⊆ F.edgeFinset := fun e he ↦
        SimpleGraph.mem_edgeFinset.2 (hsub_set (SimpleGraph.mem_edgeFinset.1 he))
      have hcard_eq : H.edgeFinset.card = F.edgeFinset.card := by
        have h1 := card_edgeFinset_add_card_terminals hH
        have h2 := card_edgeFinset_add_card_terminals hF
        omega
      have heq : H.edgeFinset = F.edgeFinset := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      rw [forestCost_eq_sum, forestCost_eq_sum, heq]
      refine le_of_eq (Finset.sum_congr rfl fun e he ↦ ?_)
      induction e using Sym2.ind with
      | _ u v =>
        have huv : F.Adj u v := SimpleGraph.mem_edgeFinset.1 he
        rw [hcSym_mk, bottleneck_eq_of_adj hF.acyclic huv]
    | succ k ih =>
      intro H hH hcard
      have hne_sdiff : (H.edgeSet \ F.edgeSet).Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨e, heH_set, henotF_set⟩ := hne_sdiff
      induction e using Sym2.ind with
      | _ u v =>
        have huvH : H.Adj u v := heH_set
        have heH : s(u, v) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.2 huvH
        have huvF_reach : F.Reachable u v := (hH.le huvH).1
        have huv_notF : ¬ F.Adj u v := henotF_set
        set D := H.deleteEdges {s(u, v)}
        have hsep_uv : ¬ D.Reachable u v := not_reachable_deleteEdge_self hH.acyclic huvH
        obtain ⟨p, hp⟩ := huvF_reach.exists_isPath
        have hT_split :
            ((∃ t ∈ T, D.Reachable u t) ∧ ¬ (∃ t ∈ T, D.Reachable v t)) ∨
            (¬ (∃ t ∈ T, D.Reachable u t) ∧ (∃ t ∈ T, D.Reachable v t)) := by
          have hor : (∃ t ∈ T, D.Reachable u t) ∨ (∃ t ∈ T, D.Reachable v t) := by
            let t₀ := terminalOf hH u
            have ht₀ : t₀ ∈ T := terminalOf_mem hH u
            obtain ⟨q, hq⟩ := (reachable_terminalOf hH u).exists_isPath
            by_cases hmem : s(u, v) ∈ q.edges
            · have hsplit_q : ∀ {x y : V} (w : H.Walk x y), w.IsPath →
                  s(u, v) ∈ w.edges → D.Reachable u y ∨ D.Reachable v y := by
                intro x y w hw hme
                induction w with
                | nil => simp at hme
                | @cons r s z hrs w' ihw =>
                  simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hme
                  rcases hme with heq | hme'
                  · have hnot_in : s(u, v) ∉ w'.edges := by
                      intro hin
                      have hdup : s(r, s) ∈ w'.edges := heq ▸ hin
                      have hnd := hw.edges_nodup
                      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
                      exact hnd.1 hdup
                    have hwD : D.Reachable s z := reachable_deleteEdge_of_not_mem w' hnot_in
                    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact Or.inr hwD
                    · exact Or.inl hwD
                  · exact ihw hw.of_cons hme'
              rcases hsplit_q q hq hmem with huD | hvD
              · exact Or.inl ⟨t₀, ht₀, huD⟩
              · exact Or.inr ⟨t₀, ht₀, hvD⟩
            · exact Or.inl ⟨t₀, ht₀, reachable_deleteEdge_of_not_mem q hmem⟩
          have hnot_both : ¬ ((∃ t ∈ T, D.Reachable u t) ∧ (∃ t ∈ T, D.Reachable v t)) := by
            rintro ⟨⟨t₁, ht₁, h1⟩, ⟨t₂, ht₂, h2⟩⟩
            have heq : t₁ = t₂ := eq_of_mem_of_reachable hH ht₁ ht₂
              ((h1.mono (SimpleGraph.deleteEdges_le _)).symm.trans
                (huvH.reachable.trans (h2.mono (SimpleGraph.deleteEdges_le _))))
            subst heq
            exact hsep_uv (h1.trans h2.symm)
          rcases hor with h | h
          · exact Or.inl ⟨h, fun h2 ↦ hnot_both ⟨h, h2⟩⟩
          · exact Or.inr ⟨fun h1 ↦ hnot_both ⟨h1, h⟩, h⟩
        let B : Set V := { x | ¬ ∃ t ∈ T, D.Reachable x t }
        have huv_B : (u ∈ B ∧ v ∉ B) ∨ (v ∈ B ∧ u ∉ B) := by
          rcases hT_split with ⟨huT, hvT⟩ | ⟨huT, hvT⟩
          · exact Or.inr ⟨hvT, fun h ↦ h huT⟩
          · exact Or.inl ⟨huT, fun h ↦ h hvT⟩
        have hex_cross : ∃ a b : V, F.Adj a b ∧ a ∈ B ∧ b ∉ B ∧ c s(a, b) ≤ cSym s(u, v) := by
          rcases huv_B with ⟨huB, hvB⟩ | ⟨hvB, huB⟩
          · obtain ⟨d', hd'_mem, hda', hdb'⟩ := p.exists_boundary_dart B huB hvB
            have he' : s(d'.fst, d'.snd) ∈ p.edges := by
              rw [SimpleGraph.Walk.edges_eq_map_darts]
              exact List.mem_map.2 ⟨d', hd'_mem, rfl⟩
            exact ⟨d'.fst, d'.snd, d'.adj, hda', hdb',
              le_bottleneck_of_mem_edges hF.acyclic p hp he'⟩
          · obtain ⟨d', hd'_mem, hda', hdb'⟩ := p.reverse.exists_boundary_dart B hvB huB
            have he' : s(d'.fst, d'.snd) ∈ p.edges := by
              have h1 : s(d'.fst, d'.snd) ∈ p.reverse.edges := by
                rw [SimpleGraph.Walk.edges_eq_map_darts]
                exact List.mem_map.2 ⟨d', hd'_mem, rfl⟩
              simpa [SimpleGraph.Walk.edges_reverse] using h1
            exact ⟨d'.fst, d'.snd, d'.adj, hda', hdb',
              le_bottleneck_of_mem_edges hF.acyclic p hp he'⟩
        obtain ⟨a, b, habF', haB, hbB, hcost_le⟩ := hex_cross
        have hnotD_ab : ¬ D.Reachable a b := by
          intro hr
          apply haB
          have hbT : ∃ t ∈ T, D.Reachable b t := by by_contra h; exact hbB h
          obtain ⟨t, ht, hbt⟩ := hbT
          exact ⟨t, ht, hr.trans hbt⟩
        have hab_notH' : ¬ H.Adj a b := by
          intro hadj
          by_cases heq : s(a, b) = s(u, v)
          · rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact huv_notF (h1 ▸ h2 ▸ habF')
            · exact huv_notF (h1 ▸ h2 ▸ habF'.symm)
          · exact hnotD_ab (SimpleGraph.deleteEdges_adj.2 ⟨hadj, by simp [heq]⟩).reachable
        let H' : SimpleGraph V := D ⊔ SimpleGraph.edge a b
        have hH'_acyc : H'.IsAcyclic :=
          (hH.acyclic.anti (SimpleGraph.deleteEdges_le _)).sup_edge_of_not_reachable hnotD_ab
        have hH'_le : H' ≤ KF := by
          refine sup_le ((SimpleGraph.deleteEdges_le _).trans hH.le) ?_
          intro x y hxy
          rw [SimpleGraph.edge_adj] at hxy
          rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨habF'.reachable, habF'.ne⟩
          · exact ⟨habF'.symm.reachable, habF'.ne.symm⟩
        have hH'_forest : IsRootedSpanningForest KF T H' := by
          refine ⟨hH'_le, hH'_acyc, fun x ↦ ?_⟩
          have hx_reach : ∃ t ∈ T, H'.Reachable x t := by
            by_cases hxB : x ∈ B
            · have hx_a : D.Reachable x a := by
                have hreach_B : ∀ z ∈ B, (u ∈ B → D.Reachable z u) ∧ (v ∈ B → D.Reachable z v) := by
                  intro z hzB
                  obtain ⟨qz, hqz⟩ := (reachable_terminalOf hH z).exists_isPath
                  have hmem : s(u, v) ∈ qz.edges := by
                    by_contra hnot
                    exact hzB ⟨terminalOf hH z, terminalOf_mem hH z,
                      reachable_deleteEdge_of_not_mem qz hnot⟩
                  have hpref : ∀ {r w : V} (q₀ : H.Walk r w), q₀.IsPath → s(u, v) ∈ q₀.edges →
                      D.Reachable r u ∨ D.Reachable r v := by
                    intro r w q₀ hq₀ hm
                    induction q₀ with
                    | nil => simp at hm
                    | @cons r' s' w' hr's' q₁ ih₁ =>
                      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hm
                      rcases hm with heq | hm'
                      · rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · exact Or.inl SimpleGraph.Reachable.rfl
                        · exact Or.inr SimpleGraph.Reachable.rfl
                      · by_cases heq : s(r', s') = s(u, v)
                        · rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                          · exact Or.inl SimpleGraph.Reachable.rfl
                          · exact Or.inr SimpleGraph.Reachable.rfl
                        · have hstepD : D.Reachable r' s' :=
                            (SimpleGraph.deleteEdges_adj.2 ⟨hr's', by simp [heq]⟩).reachable
                          exact (ih₁ hq₀.of_cons hm').imp hstepD.trans hstepD.trans
                  rcases hpref qz hqz hmem with hzu | hzv
                  · refine ⟨fun _ ↦ hzu, fun hvB ↦ ?_⟩
                    exfalso
                    rcases huv_B with ⟨_, hv_not⟩ | ⟨_, hu_not⟩
                    · exact hv_not hvB
                    · apply hzB
                      have huT : ∃ t ∈ T, D.Reachable u t := by by_contra h; exact hu_not h
                      obtain ⟨t, ht, hut⟩ := huT
                      exact ⟨t, ht, hzu.trans hut⟩
                  · refine ⟨fun huB ↦ ?_, fun _ ↦ hzv⟩
                    exfalso
                    rcases huv_B with ⟨_, hv_not⟩ | ⟨_, hu_not⟩
                    · apply hzB
                      have hvT : ∃ t ∈ T, D.Reachable v t := by by_contra h; exact hv_not h
                      obtain ⟨t, ht, hvt⟩ := hvT
                      exact ⟨t, ht, hzv.trans hvt⟩
                    · exact hu_not huB
                rcases huv_B with ⟨huB, _⟩ | ⟨hvB, _⟩
                · exact ((hreach_B x hxB).1 huB).trans ((hreach_B a haB).1 huB).symm
                · exact ((hreach_B x hxB).2 hvB).trans ((hreach_B a haB).2 hvB).symm
              have hbT : ∃ t ∈ T, D.Reachable b t := by by_contra h; exact hbB h
              obtain ⟨t, ht, hbt⟩ := hbT
              have habH' : H'.Adj a b := Or.inr (edge_adj_of_ne habF'.ne)
              exact ⟨t, ht, (hx_a.mono le_sup_left).trans
                (habH'.reachable.trans (hbt.mono le_sup_left))⟩
            · have hxT : ∃ t ∈ T, D.Reachable x t := by by_contra h; exact hxB h
              obtain ⟨t, ht, hxt⟩ := hxT
              exact ⟨t, ht, hxt.mono le_sup_left⟩
          obtain ⟨t, ht, hxt⟩ := hx_reach
          refine ⟨t, ⟨ht, hxt⟩, fun t' ⟨ht', hxt'⟩ ↦ ?_⟩
          exact eq_of_mem_of_reachable hF ht' ht (hKF_reach_F ((hxt'.symm.trans hxt).mono hH'_le))
        have hH'_edges_set : H'.edgeSet = insert s(a, b) (H.edgeSet \ {s(u, v)}) := by
          ext e'
          induction e' using Sym2.ind with
          | _ x y =>
            simp only [H', D, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_deleteEdges,
              Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff,
              SimpleGraph.mem_edgeSet, SimpleGraph.edge_adj]
            constructor
            · rintro (⟨hxy, hne⟩ | ⟨hxy, _⟩)
              · exact Or.inr ⟨hxy, hne⟩
              · exact Or.inl (Sym2.eq_iff.2 hxy)
            · rintro (heq | ⟨hxy, hne⟩)
              · refine Or.inr ⟨Sym2.eq_iff.1 heq, ?_⟩
                rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact habF'.ne
                · exact habF'.ne.symm
              · exact Or.inl ⟨hxy, hne⟩
        have hcard' : (H'.edgeSet \ F.edgeSet).ncard = k := by
          have habF_mem : s(a, b) ∈ F.edgeSet := habF'
          have hsdiff_eq : H'.edgeSet \ F.edgeSet = (H.edgeSet \ F.edgeSet) \ {s(u, v)} := by
            ext e'
            rw [hH'_edges_set]
            simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨rfl | ⟨hH', hne⟩, hnot⟩
              · exact (hnot habF_mem).elim
              · exact ⟨⟨hH', hnot⟩, hne⟩
            · rintro ⟨⟨hH', hnot⟩, hne⟩
              exact ⟨Or.inr ⟨hH', hne⟩, hnot⟩
          have huv_mem : s(u, v) ∈ H.edgeSet \ F.edgeSet := ⟨heH_set, henotF_set⟩
          rw [hsdiff_eq, Set.ncard_sdiff_singleton_of_mem huv_mem, hcard]
          omega
        have hH'_edges : H'.edgeFinset = insert s(a, b) (H.edgeFinset.erase s(u, v)) := by
          ext e'
          simp only [SimpleGraph.mem_edgeFinset, hH'_edges_set, Set.mem_insert_iff, Set.mem_sdiff,
            Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_erase]
          tauto
        have hcost_H' : forestCost cSym H' ≤ forestCost cSym H := by
          rw [forestCost_eq_sum, forestCost_eq_sum, hH'_edges]
          have hnot_in : s(a, b) ∉ H.edgeFinset.erase s(u, v) := fun hm ↦
            hab_notH' (SimpleGraph.mem_edgeFinset.1 (Finset.mem_of_mem_erase hm))
          rw [Finset.sum_insert hnot_in]
          have hsum_eq := Finset.add_sum_erase H.edgeFinset cSym heH
          have hcSym_ab : cSym s(a, b) = c s(a, b) := by
            rw [hcSym_mk, bottleneck_eq_of_adj hF.acyclic habF']
          linarith
        exact (ih H' hH'_forest hcard').trans hcost_H'
  rw [← hcost_H₀]
  exact hmain _ H₀ hH₀_forest rfl

end BottleneckAndTreeHelpers

section LemmaThreeAndTheoremThree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 3 (`lem:support`, `main.tex:249-251`)**: Let `G` be a connected finite graph with
nonnegative edge costs `c`, let `T ⊆ V` be nonempty, and let `z` be a fractional cover of
`V \ T`. Then `minRootedForestCost G c T ≤ ∑ S, drop G c T S * z S`. -/
theorem minRootedForestCost_le_sum_drop_mul {G : SimpleGraph V} (hG : G.Connected)
    {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e) {T : Finset V} (hT : T.Nonempty)
    {z : Finset V → ℝ} (hz : IsFractionalCover T z) :
    minRootedForestCost G c T ≤ ∑ S : Finset V, drop G c T S * z S := by
  classical
  have hexT : ∃ F, IsRootedSpanningForest G T F := exists_isRootedSpanningForest_of_connected hG hT
  obtain ⟨F, hF⟩ := exists_isMinRootedSpanningForest c hexT
  have hF_cost : forestCost c F = minRootedForestCost G c T := hF.forestCost_eq
  -- Orient `F` away from `T` using distance `distF` and parent `parentF`.
  let pathToT : ∀ v : V, F.Path v (terminalOf hF.isForest v) :=
    fun v ↦ choosePath (reachable_terminalOf hF.isForest v)
  let distF : V → ℕ := fun v ↦ (pathToT v).1.length
  have hdistF_zero : ∀ v : V, distF v = 0 ↔ v ∈ T := by
    intro v
    constructor
    · intro h0
      have heq := SimpleGraph.Walk.eq_of_length_eq_zero h0
      rw [heq]
      exact terminalOf_mem hF.isForest v
    · intro hvT
      have hterm : terminalOf hF.isForest v = v := terminalOf_of_mem hF.isForest hvT
      have hlen := (path_props_of_eq_end hF.isForest.acyclic hterm (pathToT v)
        ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil⟩).1
      exact hlen
  have hex_parent : ∀ v : V, v ∉ T →
      ∃ u : V, ∃ hvu : F.Adj v u, distF u + 1 = distF v ∧
        ∃ q : F.Walk u (terminalOf hF.isForest v),
          (pathToT v).1 = SimpleGraph.Walk.cons hvu q := by
    intro v hvT
    have haux : ∀ (t : V) (w : F.Walk v t) (ht : t = terminalOf hF.isForest v),
        (pathToT v).1 = (ht ▸ w) → w.IsPath →
        ∃ u : V, ∃ hvu : F.Adj v u, distF u + 1 = distF v ∧
          ∃ q : F.Walk u (terminalOf hF.isForest v),
            (pathToT v).1 = SimpleGraph.Walk.cons hvu q := by
      intro t w ht hw hwp
      cases w with
      | nil =>
        exfalso
        have hv_eq : v = terminalOf hF.isForest v := ht
        exact hvT (hv_eq ▸ terminalOf_mem hF.isForest v)
      | @cons _ u _ hvu q =>
        subst ht
        have hq_path : q.IsPath := hwp.of_cons
        have htu : terminalOf hF.isForest u = terminalOf hF.isForest v :=
          (terminalOf_eq_iff hF.isForest).2 hvu.symm.reachable
        have hdist_u : distF u = q.length :=
          (path_props_of_eq_end hF.isForest.acyclic htu (pathToT u) ⟨q, hq_path⟩).1
        refine ⟨u, hvu, ?_, q, hw⟩
        change distF u + 1 = (pathToT v).1.length
        rw [hw, SimpleGraph.Walk.length_cons, hdist_u]
    exact haux (terminalOf hF.isForest v) (pathToT v).1 rfl rfl (pathToT v).2
  let parentF : V → V := fun v ↦ if hv : v ∈ T then v else (hex_parent v hv).choose
  have hparentF_spec : ∀ v : V, v ∉ T → F.Adj (parentF v) v ∧ distF (parentF v) + 1 = distF v := by
    intro v hvT
    simp only [parentF, hvT, ↓reduceDIte]
    obtain ⟨hvu, hd, _, _⟩ := (hex_parent v hvT).choose_spec
    exact ⟨hvu.symm, hd⟩
  have hparentF_eq_of_cons : ∀ {v w : V} (hvw : F.Adj v w)
      {t : V} (ht : terminalOf hF.isForest v = t) (q : F.Walk w t),
      (SimpleGraph.Walk.cons hvw q).IsPath → v ∉ T → parentF v = w := by
    intro v w hvw t ht q hqp hvT
    simp only [parentF, hvT, ↓reduceDIte]
    obtain ⟨hvu, _, q₀, hq₀⟩ := (hex_parent v hvT).choose_spec
    exact (path_props_of_eq_end hF.isForest.acyclic ht (pathToT v) ⟨_, hqp⟩).2.2
      _ hvu q₀ hq₀ w hvw q rfl
  have hparentF_edge : ∀ u v : V, F.Adj u v →
      (parentF v = u ∧ distF u + 1 = distF v) ∨ (parentF u = v ∧ distF v + 1 = distF u) := by
    intro u v huv
    have hterm : terminalOf hF.isForest u = terminalOf hF.isForest v :=
      (terminalOf_eq_iff hF.isForest).2 huv.reachable
    by_cases hvT : v ∈ T
    · right
      have huT : u ∉ T := fun huT' ↦
        huv.ne (eq_of_mem_of_reachable hF.isForest huT' hvT huv.reachable)
      have hterm_u : terminalOf hF.isForest u = v := hterm.trans (terminalOf_of_mem hF.isForest hvT)
      have hp_uv : (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil : F.Walk u v).IsPath :=
        SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [huv.ne])
      have hpu_eq : parentF u = v := hparentF_eq_of_cons huv hterm_u .nil hp_uv huT
      exact ⟨hpu_eq, by rw [← hpu_eq]; exact (hparentF_spec u huT).2⟩
    · by_cases hpu : parentF v = u
      · left; exact ⟨hpu, by rw [← hpu]; exact (hparentF_spec v hvT).2⟩
      · right
        have huT : u ∉ T := by
          intro huT'
          have hterm_v : terminalOf hF.isForest v = u :=
            hterm.symm.trans (terminalOf_of_mem hF.isForest huT')
          have hp_vu : (SimpleGraph.Walk.cons huv.symm SimpleGraph.Walk.nil : F.Walk v u).IsPath :=
            SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [huv.ne.symm])
          exact hpu (hparentF_eq_of_cons huv.symm hterm_v .nil hp_vu hvT)
        have hu_not_supp : u ∉ (pathToT v).1.support := by
          intro hu_supp
          let w := (hex_parent v hvT).choose
          have hw_eq : w = parentF v := by simp [parentF, hvT, w]
          obtain ⟨hvw, _, q, hq⟩ := (hex_parent v hvT).choose_spec
          have hvu_supp : u ∈ q.support := by
            rw [hq, SimpleGraph.Walk.support_cons, List.mem_cons] at hu_supp
            exact hu_supp.resolve_left huv.ne
          let q₁ := q.takeUntil u hvu_supp
          have hq₁_path : q₁.IsPath := ((hq ▸ (pathToT v).2).of_cons).takeUntil hvu_supp
          have hv_not_q₁ : v ∉ q₁.support := by
            intro hv_in
            have hv_q : v ∈ q.support :=
              SimpleGraph.Walk.support_takeUntil_subset_support q hvu_supp hv_in
            have hnd := (hq ▸ (pathToT v).2).support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 hv_q
          let pvu : F.Walk v u := SimpleGraph.Walk.cons hvw q₁
          have hpvu_path : pvu.IsPath := SimpleGraph.Walk.IsPath.cons hq₁_path hv_not_q₁
          let pvu' : F.Walk v u := SimpleGraph.Walk.cons huv.symm SimpleGraph.Walk.nil
          have hpvu'_path : pvu'.IsPath :=
            SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [huv.ne.symm])
          have hweq : w = u :=
            (path_props_of_eq_end hF.isForest.acyclic rfl ⟨pvu, hpvu_path⟩ ⟨pvu', hpvu'_path⟩).2.2
              w hvw q₁ rfl u huv.symm .nil rfl
          exact hpu (hw_eq.symm.trans hweq)
        have hpu_path : (SimpleGraph.Walk.cons huv (pathToT v).1).IsPath :=
          SimpleGraph.Walk.IsPath.cons (pathToT v).2 hu_not_supp
        have hpu_eq : parentF u = v := hparentF_eq_of_cons huv hterm (pathToT v).1 hpu_path huT
        exact ⟨hpu_eq, by rw [← hpu_eq]; exact (hparentF_spec u huT).2⟩
  -- Define component-complete digraph `D'` and bottleneck cost `c'`.
  let D' : Digraph V := { Adj := fun u v ↦ F.Reachable u v ∧ u ≠ v }
  let c' : V → V → ℝ := bottleneck F c
  have hc'_nonneg : ∀ u v, 0 ≤ c' u v := bottleneck_nonneg hc
  -- For each `S : Finset V`, build `F'_S ≤ D'` with `digraphArcCost c' F'_S = drop G c T S`
  -- and every `v ∈ S` reachable from `T` in `F'_S`.
  have hex_FS_dir : ∀ S : Finset V,
      ∃ H : Digraph V, H ≤ D' ∧ digraphArcCost c' H = drop G c T S ∧
        ∀ v ∈ S, ∃ t ∈ T, Relation.ReflTransGen H.Adj t v := by
    intro S
    obtain ⟨FS, hFS_le, hFS_min⟩ := exists_minRootedSubforest hF S
    have hdrop_eq : drop G c T S = ∑ e ∈ F.edgeFinset \ FS.edgeFinset, c e := by
      rw [drop_eq, ← hF_cost, ← hFS_min.forestCost_eq, forestCost_eq_sum, forestCost_eq_sum]
      have hsub : FS.edgeFinset ⊆ F.edgeFinset := fun e he ↦
        SimpleGraph.mem_edgeFinset.2
          (SimpleGraph.edgeSet_mono hFS_le (SimpleGraph.mem_edgeFinset.1 he))
      have h := Finset.sum_sdiff hsub (f := c)
      linarith
    let rS : V → V := terminalOf hFS_min.isForest
    have hex_wS : ∀ s : V, s ∈ S \ T →
        ∃ w : V, rS w = s ∧ ∀ v : V, rS v = s → distF w ≤ distF v := by
      intro s hs
      let Ks : Finset V := Finset.univ.filter fun v ↦ rS v = s
      have hsKs : s ∈ Ks := Finset.mem_filter.2 ⟨Finset.mem_univ _,
        terminalOf_of_mem hFS_min.isForest (Finset.mem_union_right T (Finset.mem_sdiff.1 hs).1)⟩
      obtain ⟨w, hwKs, hwmin⟩ := Finset.exists_min_image Ks distF ⟨s, hsKs⟩
      exact ⟨w, (Finset.mem_filter.1 hwKs).2,
        fun v hv ↦ hwmin v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)⟩
    let wS : ∀ s : V, s ∈ S \ T → V := fun s hs ↦ (hex_wS s hs).choose
    have hwS_rS : ∀ s (hs : s ∈ S \ T), rS (wS s hs) = s := fun s hs ↦ (hex_wS s hs).choose_spec.1
    have hwS_min : ∀ s (hs : s ∈ S \ T) v, rS v = s → distF (wS s hs) ≤ distF v :=
      fun s hs ↦ (hex_wS s hs).choose_spec.2
    have hwS_notT : ∀ s (hs : s ∈ S \ T), wS s hs ∉ T := by
      intro s hs hwT
      have h1 : rS (wS s hs) = wS s hs :=
        terminalOf_of_mem hFS_min.isForest (Finset.mem_union_left S hwT)
      rw [hwS_rS s hs] at h1
      exact (Finset.mem_sdiff.1 hs).2 (h1 ▸ hwT)
    let uS : ∀ s : V, s ∈ S \ T → V := fun s hs ↦ parentF (wS s hs)
    have huS_adj : ∀ s (hs : s ∈ S \ T), F.Adj (uS s hs) (wS s hs) :=
      fun s hs ↦ (hparentF_spec (wS s hs) (hwS_notT s hs)).1
    have huS_dist : ∀ s (hs : s ∈ S \ T), distF (uS s hs) + 1 = distF (wS s hs) :=
      fun s hs ↦ (hparentF_spec (wS s hs) (hwS_notT s hs)).2
    have huS_rS_ne : ∀ s (hs : s ∈ S \ T), rS (uS s hs) ≠ s := by
      intro s hs heq
      have hle := hwS_min s hs (uS s hs) heq
      have hlt := huS_dist s hs
      omega
    have huS_notFS : ∀ s (hs : s ∈ S \ T), ¬ FS.Adj (uS s hs) (wS s hs) := by
      intro s hs hadj
      exact huS_rS_ne s hs
        (((terminalOf_eq_iff hFS_min.isForest).2 hadj.reachable).trans (hwS_rS s hs))
    let H : Digraph V :=
      { Adj := fun a b ↦ ∃ hb : b ∈ S \ T, a = rS (uS b hb) }
    have hH_le : H ≤ D' := by
      rintro a b ⟨hb, rfl⟩
      refine ⟨?_, huS_rS_ne b hb⟩
      have h1 : F.Reachable (rS (uS b hb)) (uS b hb) :=
        (reachable_terminalOf hFS_min.isForest (uS b hb)).symm.mono hFS_le
      have h2 : F.Reachable (wS b hb) b := by
        have h2' : F.Reachable (wS b hb) (rS (wS b hb)) :=
          (reachable_terminalOf hFS_min.isForest (wS b hb)).mono hFS_le
        rwa [hwS_rS b hb] at h2'
      exact h1.trans ((huS_adj b hb).reachable.trans h2)
    -- Step A: `c' (rS (uS s hs)) s = c s(uS s hs, wS s hs)` for every `s ∈ S \ T`.
    have hcost_arc : ∀ s (hs : s ∈ S \ T), c' (rS (uS s hs)) s = c s(uS s hs, wS s hs) := by
      intro s hs
      let a := rS (uS s hs)
      let u := uS s hs
      let w := wS s hs
      have hab_ne : a ≠ s := huS_rS_ne s hs
      have huw_notR : ¬ FS.Reachable u w := fun hr ↦
        hab_ne (((terminalOf_eq_iff hFS_min.isForest).2 hr).trans (hwS_rS s hs))
      obtain ⟨p₁, hp₁⟩ := (reachable_terminalOf hFS_min.isForest u).symm.exists_isPath
      obtain ⟨p₂, hp₂⟩ := (reachable_terminalOf hFS_min.isForest w).exists_isPath
      have hdisj : List.Disjoint p₁.support p₂.support := by
        intro z hz₁ hz₂
        exact huw_notR
          ((p₁.reachable_of_mem_support (SimpleGraph.Walk.end_mem_support p₁) hz₁).trans
            (p₂.reachable_of_mem_support hz₂ (SimpleGraph.Walk.start_mem_support p₂)))
      let b := terminalOf hFS_min.isForest w
      have hb_eq : b = s := hwS_rS s hs
      let PF : F.Walk a b :=
        (p₁.mapLe hFS_le).append (SimpleGraph.Walk.cons (huS_adj s hs) (p₂.mapLe hFS_le))
      have hPF_path : PF.IsPath := by
        have hnd : PF.support.Nodup := by
          rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
            SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map]
          have htail : (u :: p₂.support).tail = p₂.support := rfl
          simpa [htail] using hp₁.support_nodup.append hp₂.support_nodup hdisj
        exact SimpleGraph.Walk.IsPath.mk' hnd
      let Sup := FS ⊔ SimpleGraph.edge u w
      have huw_Sup : Sup.Adj u w := Or.inr (edge_adj_of_ne (huS_adj s hs).ne)
      let PS : Sup.Walk a b :=
        (p₁.mapLe le_sup_left).append (SimpleGraph.Walk.cons huw_Sup (p₂.mapLe le_sup_left))
      have hPS_path : PS.IsPath := by
        have hnd : PS.support.Nodup := by
          rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
            SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map]
          have htail : (u :: p₂.support).tail = p₂.support := rfl
          simpa [htail] using hp₁.support_nodup.append hp₂.support_nodup hdisj
        exact SimpleGraph.Walk.IsPath.mk' hnd
      have hmem_uw : s(u, w) ∈ PF.edges := by
        simp only [PF, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
          List.mem_append, List.mem_cons]
        exact Or.inr (Or.inl rfl)
      have hle1 : c s(u, w) ≤ c' a b :=
        le_bottleneck_of_mem_edges hF.isForest.acyclic PF hPF_path hmem_uw
      have hcyc := (isMinRootedSpanningForest_iff_cycle_property hFS_min.isForest).1 hFS_min
        u w (hF.isForest.le (huS_adj s hs)) (huS_notFS s hs)
      have hbound := hcyc.2 huw_notR PS hPS_path
      have hle2 : c' a b ≤ c s(u, w) := by
        refine bottleneck_le_of_isPath hF.isForest.acyclic PF hPF_path (hc _) fun e he ↦ ?_
        apply hbound e
        have hmap : ∀ {x y : V} (q : FS.Walk x y), (q.mapLe hFS_le).edges = q.edges := fun q ↦ by
          simp [SimpleGraph.Walk.edges_map]
        have hmap2 : ∀ {x y : V} (q : FS.Walk x y), (q.mapLe le_sup_left : Sup.Walk x y).edges =
          q.edges :=
          fun q ↦ by simp [SimpleGraph.Walk.edges_map]
        simpa only [PF, PS, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons, hmap,
          hmap2] using he
      have heq_ab : c' a b = c s(u, w) := le_antisymm hle2 hle1
      rwa [hb_eq] at heq_ab
    -- Step B: `digraphArcCost c' H = drop G c T S` via bijection `s ↦ s(uS s hs, wS s hs)`.
    have hH_cost : digraphArcCost c' H = drop G c T S := by
      rw [digraphArcCost_eq_sum, hdrop_eq]
      have hsum_H :
          (∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ H.Adj p.1 p.2), c' p.1 p.2) =
          ∑ s ∈ S \ T, c' (rS (parentF (if hs : s ∈ S \ T then wS s hs else s))) s := by
        refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
        · intro p hp; exact (Finset.mem_filter.1 hp).2.choose
        · intro p₁ hp₁ p₂ hp₂ h2
          obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.1 hp₁).2
          obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.1 hp₂).2
          refine Prod.ext ?_ h2
          rw [h1b, h2b]
          have hsub : uS p₁.2 h1a = uS p₂.2 h2a := by
            have : ∀ {z₁ z₂ : V} (hz₁ : z₁ ∈ S \ T) (hz₂ : z₂ ∈ S \ T), z₁ = z₂ →
              uS z₁ hz₁ = uS z₂ hz₂ := by
              intro z₁ z₂ hz₁ hz₂ heq; subst heq; rfl
            exact this h1a h2a h2
          rw [hsub]
        · intro s hs
          exact ⟨(rS (uS s hs), s), Finset.mem_filter.2 ⟨Finset.mem_univ _, hs, rfl⟩, rfl⟩
        · intro p hp
          obtain ⟨hb, ha⟩ := (Finset.mem_filter.1 hp).2
          simp only [hb, ↓reduceDIte, ha, uS]
      rw [hsum_H]
      refine Finset.sum_bij (fun s hs ↦ s(uS s hs, wS s hs)) ?_ ?_ ?_ ?_
      · intro s hs
        exact Finset.mem_sdiff.2 ⟨SimpleGraph.mem_edgeFinset.2 (huS_adj s hs),
          fun h ↦ huS_notFS s hs (SimpleGraph.mem_edgeFinset.1 h)⟩
      · intro s₁ hs₁ s₂ hs₂ heq
        have hw_eq : wS s₁ hs₁ = wS s₂ hs₂ := by
          rcases Sym2.eq_iff.1 heq with ⟨_, h2⟩ | ⟨h1, h2⟩
          · exact h2
          · exfalso
            have d1 := huS_dist s₁ hs₁
            have d2 := huS_dist s₂ hs₂
            rw [h1, h2] at d1
            omega
        have := congrArg rS hw_eq
        rwa [hwS_rS s₁ hs₁, hwS_rS s₂ hs₂] at this
      · intro e he
        obtain ⟨heF, henotFS⟩ := Finset.mem_sdiff.1 he
        induction e using Sym2.ind with
        | _ a b =>
          have habF : F.Adj a b := SimpleGraph.mem_edgeFinset.1 heF
          have hab_notFS : ¬ FS.Adj a b := fun h ↦ henotFS (SimpleGraph.mem_edgeFinset.2 h)
          have horient : ∃ x y : V, s(x, y) = s(a, b) ∧ F.Adj x y ∧ ¬ FS.Adj x y ∧
              parentF y = x ∧ distF x + 1 = distF y := by
            rcases hparentF_edge a b habF with ⟨hp, hd⟩ | ⟨hp, hd⟩
            · exact ⟨a, b, rfl, habF, hab_notFS, hp, hd⟩
            · exact ⟨b, a, Sym2.eq_swap, habF.symm, fun h ↦ hab_notFS h.symm, hp, hd⟩
          obtain ⟨x, y, hxy_eq, hxyF, hxy_notFS, hpy, hdist_xy⟩ := horient
          have hy_notT : y ∉ T := fun hyT ↦ by
            have := (hdistF_zero y).2 hyT; omega
          let s := rS y
          have hs_mem : s ∈ T ∪ S := terminalOf_mem hFS_min.isForest y
          have hs_notT : s ∉ T := by
            intro hsT
            have hterm_y : terminalOf hF.isForest y = s :=
              (terminalOf_eq_of_mem_of_reachable hF.isForest hsT
                ((reachable_terminalOf hFS_min.isForest y).mono hFS_le)).symm
            obtain ⟨q, hq⟩ := (reachable_terminalOf hFS_min.isForest y).exists_isPath
            have hqF : (q.mapLe hFS_le : F.Walk y s).IsPath := hq.mapLe hFS_le
            have hedges_eq := (path_props_of_eq_end hF.isForest.acyclic hterm_y (pathToT y)
              ⟨q.mapLe hFS_le, hqF⟩).2.1
            have hx_edge : s(y, x) ∈ (pathToT y).1.edges := by
              obtain ⟨_, _, q₀, hq₀⟩ := (hex_parent y hy_notT).choose_spec
              have hch : (hex_parent y hy_notT).choose = x := by
                have : parentF y = (hex_parent y hy_notT).choose := by simp [parentF, hy_notT]
                rw [← this, hpy]
              rw [hq₀, SimpleGraph.Walk.edges_cons, List.mem_cons]
              left
              exact congrArg (fun z ↦ s(y, z)) hch.symm
            rw [hedges_eq] at hx_edge
            have hx_q : s(y, x) ∈ q.edges := by
              simpa [SimpleGraph.Walk.edges_map] using hx_edge
            exact hxy_notFS (q.adj_of_mem_edges hx_q).symm
          have hs_sdiff : s ∈ S \ T := Finset.mem_sdiff.2
            ⟨(Finset.mem_union.1 hs_mem).resolve_left hs_notT, hs_notT⟩
          have hy_eq : y = wS s hs_sdiff := by
            by_contra hne
            have hyw : FS.Reachable y (wS s hs_sdiff) :=
              (terminalOf_eq_iff hFS_min.isForest).1 (hwS_rS s hs_sdiff).symm
            obtain ⟨q, hq⟩ := hyw.exists_isPath
            have hlt_aux : ∀ {w : V} (qw : FS.Walk y w), qw.IsPath → y ≠ w →
                distF y < distF w := by
              intro w qw hqw hneq
              refine dist_lt_along_path distF parentF hparentF_edge (qw.mapLe hFS_le)
                (hqw.mapLe hFS_le) ?_ hneq
              intro z hyz q' heq
              cases qw with
              | nil => exact (hneq rfl).elim
              | @cons _ z' _ hyz' q₀ =>
                cases heq
                rcases hparentF_edge y z' (hFS_le hyz') with h | h
                · exact h
                · exfalso
                  have hz'_eq : z' = x := h.1.symm.trans hpy
                  exact hxy_notFS (hz'_eq ▸ hyz'.symm)
            have hlt := hlt_aux q hq hne
            have hle := hwS_min s hs_sdiff y rfl
            omega
          refine ⟨s, hs_sdiff, ?_⟩
          rw [← hxy_eq]
          have hu_eq : uS s hs_sdiff = x := by
            dsimp [uS]; rw [← hy_eq, hpy]
          rw [hu_eq, ← hy_eq]
      · intro s hs
        simp only [hs, ↓reduceDIte]
        exact hcost_arc s hs
    -- Step C: Every `v ∈ S` is reachable from `T` in `H`.
    have hH_reach : ∀ v ∈ S, ∃ t ∈ T, Relation.ReflTransGen H.Adj t v := by
      let rk : V → ℕ := fun v ↦ if hv : v ∈ S \ T then distF (wS v hv) + 1 else 0
      have haux : ∀ k : ℕ, ∀ v : V, v ∈ T ∪ S → rk v = k →
          ∃ t ∈ T, Relation.ReflTransGen H.Adj t v := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro v hvTS hrk
          by_cases hvT : v ∈ T
          · exact ⟨v, hvT, Relation.ReflTransGen.refl⟩
          · have hv_sdiff : v ∈ S \ T := Finset.mem_sdiff.2
              ⟨(Finset.mem_union.1 hvTS).resolve_left hvT, hvT⟩
            let a := rS (uS v hv_sdiff)
            have haTS : a ∈ T ∪ S := terminalOf_mem hFS_min.isForest _
            have ha_adj : H.Adj a v := ⟨hv_sdiff, rfl⟩
            have hrk_lt : rk a < rk v := by
              have hv_rk : rk v = distF (wS v hv_sdiff) + 1 := by
                simp only [rk, hv_sdiff, ↓reduceDIte]
              rw [hv_rk]
              by_cases ha_sdiff : a ∈ S \ T
              · have ha_rk : rk a = distF (wS a ha_sdiff) + 1 := by
                  simp only [rk, ha_sdiff, ↓reduceDIte]
                rw [ha_rk]
                have h1 := hwS_min a ha_sdiff (uS v hv_sdiff) rfl
                have h2 := huS_dist v hv_sdiff
                omega
              · have ha_rk : rk a = 0 := by simp only [rk, ha_sdiff, ↓reduceDIte]
                rw [ha_rk]; omega
            obtain ⟨t, htT, hta⟩ := ih (rk a) (hrk ▸ hrk_lt) a haTS rfl
            exact ⟨t, htT, hta.tail ha_adj⟩
      intro v hvS
      exact haux (rk v) v (Finset.mem_union_right T hvS) rfl
    exact ⟨H, hH_le, hH_cost, hH_reach⟩
  -- Define fractional arc vector `y(a) := ∑_{S : a ∈ F'_S} z S` on `D'`.
  let FS_dir : Finset V → Digraph V := fun S ↦ (hex_FS_dir S).choose
  have hFS_le : ∀ S, FS_dir S ≤ D' := fun S ↦ (hex_FS_dir S).choose_spec.1
  have hFS_cost : ∀ S, digraphArcCost c' (FS_dir S) = drop G c T S :=
    fun S ↦ (hex_FS_dir S).choose_spec.2.1
  have hFS_reach : ∀ S, ∀ v ∈ S, ∃ t ∈ T, Relation.ReflTransGen (FS_dir S).Adj t v :=
    fun S ↦ (hex_FS_dir S).choose_spec.2.2
  let y : V × V → ℝ := fun p ↦
    ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S ↦ (FS_dir S).Adj p.1 p.2), z S
  have hy_mem : y ∈ bidirectedCutPolyhedron D' T := by
    rw [mem_bidirectedCutPolyhedron]
    refine ⟨fun p ↦ Finset.sum_nonneg fun S _ ↦ hz.nonneg S, ?_, ?_⟩
    · intro p hnot
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      exact (hnot (hFS_le S (Finset.mem_filter.1 hS).2)).elim
    · intro U hUne hdisj
      obtain ⟨v, hvU⟩ := hUne
      have hv_notT : v ∉ T := fun hvT ↦ Finset.disjoint_left.1 hdisj hvU hvT
      have hcov := hz.cover v hv_notT
      have hswap : inCutSum D' y U =
          ∑ S : Finset V,
            ((Finset.univ : Finset (V × V)).filter
              (fun p ↦ (FS_dir S).Adj p.1 p.2 ∧ p.1 ∉ U ∧ p.2 ∈ U)).card * z S := by
        rw [inCutSum_eq_sum]
        calc
          _ = ∑ p : V × V, ∑ S : Finset V,
                if (FS_dir S).Adj p.1 p.2 ∧ p.1 ∉ U ∧ p.2 ∈ U then z S else 0 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              by_cases hcond : D'.Adj p.1 p.2 ∧ p.1 ∉ U ∧ p.2 ∈ U
              · simp only [hcond, y, Finset.sum_filter]
                refine Finset.sum_congr rfl fun S _ ↦ by simp
              · simp only [hcond, ↓reduceIte]
                symm
                refine Finset.sum_eq_zero fun S _ ↦ ?_
                have hnot : ¬ ((FS_dir S).Adj p.1 p.2 ∧ p.1 ∉ U ∧ p.2 ∈ U) :=
                  fun h ↦ hcond ⟨hFS_le S h.1, h.2.1, h.2.2⟩
                simp [hnot]
          _ = ∑ S : Finset V, ∑ p : V × V,
                if (FS_dir S).Adj p.1 p.2 ∧ p.1 ∉ U ∧ p.2 ∈ U then z S else 0 := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      refine hcov.trans ?_
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun S _ ↦ ?_
      by_cases hvS : v ∈ S
      · simp only [hvS, ↓reduceIte]
        obtain ⟨t, htT, htv⟩ := hFS_reach S v hvS
        have htU : t ∉ U := fun h ↦ Finset.disjoint_left.1 hdisj h htT
        have hex_arc : ∀ {a : V}, Relation.ReflTransGen (FS_dir S).Adj a v → a ∉ U →
            ∃ x w : V, (FS_dir S).Adj x w ∧ x ∉ U ∧ w ∈ U := by
          intro a hav haU
          induction hav using Relation.ReflTransGen.head_induction_on with
          | refl => exact (haU hvU).elim
          | @head x w hxw _ ih =>
            by_cases hwU : w ∈ U
            · exact ⟨x, w, hxw, haU, hwU⟩
            · exact ih hwU
        obtain ⟨a, b, hab, haU, hbU⟩ := hex_arc htv htU
        have hpos : (1 : ℝ) ≤ (((Finset.univ : Finset (V × V)).filter
            (fun p ↦ (FS_dir S).Adj p.1 p.2 ∧ p.1 ∉ U ∧ p.2 ∈ U)).card : ℝ) := by
          have hcard : 1 ≤ ((Finset.univ : Finset (V × V)).filter
              (fun p ↦ (FS_dir S).Adj p.1 p.2 ∧ p.1 ∉ U ∧ p.2 ∈ U)).card :=
            Finset.card_pos.2 ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hab, haU, hbU⟩⟩
          exact_mod_cast hcard
        nlinarith [hz.nonneg S]
      · simp only [hvS, ↓reduceIte]
        exact mul_nonneg (Nat.cast_nonneg _) (hz.nonneg S)
  have hy_cost : arcVecCost D' c' y = ∑ S : Finset V, drop G c T S * z S := by
    rw [arcVecCost_eq_sum]
    calc
      _ = ∑ p : V × V, ∑ S : Finset V,
            if (FS_dir S).Adj p.1 p.2 then c' p.1 p.2 * z S else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hD : D'.Adj p.1 p.2
          · simp only [hD, ↓reduceIte, y, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> ring
          · simp only [hD, ↓reduceIte]
            symm
            refine Finset.sum_eq_zero fun S _ ↦ ?_
            have hnot : ¬ (FS_dir S).Adj p.1 p.2 := fun h ↦ hD (hFS_le S h)
            simp [hnot]
      _ = ∑ S : Finset V, ∑ p : V × V,
            if (FS_dir S).Adj p.1 p.2 then c' p.1 p.2 * z S else 0 := Finset.sum_comm
      _ = ∑ S : Finset V, digraphArcCost c' (FS_dir S) * z S := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [← Finset.sum_filter, ← Finset.sum_mul, digraphArcCost_eq_sum]
      _ = ∑ S : Finset V, drop G c T S * z S := by
          refine Finset.sum_congr rfl fun S _ ↦ by rw [hFS_cost S]
  obtain ⟨F_dir, hF_dir, hF_dir_cost⟩ :=
    exists_directedRootedSpanningForest_cost_le hy_mem hc'_nonneg
  have h1 : minRootedForestCost G c T ≤ digraphArcCost c' F_dir := by
    rw [← hF_cost]
    exact forestCost_le_digraphArcCost_bottleneck hF.isForest hF_dir
  exact h1.trans (hF_dir_cost.trans_eq hy_cost)

/-- **Theorem 3 (`thm:bridge`, `main.tex:153-155` & `main.tex:285-293`)**: For any connected finite
graph `G` with nonnegative edge costs `c`, nonempty terminal set `T`, probability distribution `μ`
on `Finset V`, and `γ : ℝ` such that every `v ∉ T` is omitted with probability at most `γ`, the
expected minimum `(T ∪ S)`-rooted spanning forest cost is at most `γ * c_T`. -/
theorem expected_minRootedForestCost_le {G : SimpleGraph V} (hG : G.Connected)
    {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e) {T : Finset V} (hT : T.Nonempty)
    {μ : Finset V → ℝ} (hμ_nonneg : ∀ S, 0 ≤ μ S) (hμ_sum : ∑ S : Finset V, μ S = 1)
    {γ : ℝ} (hγ : ∀ v : V, v ∉ T →
      (∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S ↦ v ∉ S), μ S) ≤ γ) :
    (∑ S : Finset V, μ S * minRootedForestCost G c (T ∪ S)) ≤
      γ * minRootedForestCost G c T := by
  classical
  have hexT : ∃ F, IsRootedSpanningForest G T F := exists_isRootedSpanningForest_of_connected hG hT
  have hcT_nonneg : 0 ≤ minRootedForestCost G c T := by
    obtain ⟨F, hF⟩ := exists_isMinRootedSpanningForest c hexT
    rw [← hF.forestCost_eq, forestCost_eq_sum]
    exact Finset.sum_nonneg fun e _ ↦ hc e
  by_cases hγ1 : 1 ≤ γ
  · have hstep : (∑ S : Finset V, μ S * minRootedForestCost G c (T ∪ S)) ≤
        ∑ S : Finset V, μ S * minRootedForestCost G c T :=
      Finset.sum_le_sum fun S _ ↦
        mul_le_mul_of_nonneg_left (minRootedForestCost_union_le hc hexT S) (hμ_nonneg S)
    rw [← Finset.sum_mul, hμ_sum, one_mul] at hstep
    nlinarith
  · push Not at hγ1
    have hpos : 0 < 1 - γ := by linarith
    let z : Finset V → ℝ := fun S ↦ μ S / (1 - γ)
    have hz : IsFractionalCover T z := by
      refine ⟨fun S ↦ div_nonneg (hμ_nonneg S) hpos.le, fun v hvT ↦ ?_⟩
      have hpart : (∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S ↦ v ∈ S), μ S) +
          (∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S ↦ v ∉ S), μ S) = 1 := by
        rw [Finset.sum_filter_add_sum_filter_not, hμ_sum]
      have hge : 1 - γ ≤ ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S ↦ v ∈ S), μ S := by
        linarith [hγ v hvT]
      dsimp [z]
      have hdiv : (∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S ↦ v ∈ S), μ S / (1 - γ)) =
          (∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S ↦ v ∈ S), μ S) / (1 - γ) := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [hdiv, one_le_div hpos]
      exact hge
    have hlem3 := minRootedForestCost_le_sum_drop_mul hG hc hT hz
    have hmul : (1 - γ) * minRootedForestCost G c T ≤
        ∑ S : Finset V, μ S * drop G c T S := by
      have h1 := mul_le_mul_of_nonneg_left hlem3 hpos.le
      have h2 : (1 - γ) * (∑ S : Finset V, drop G c T S * z S) =
          ∑ S : Finset V, μ S * drop G c T S := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        dsimp [z]
        field_simp [hpos.ne']
      linarith
    have hsum_drop : (∑ S : Finset V, μ S * drop G c T S) =
        minRootedForestCost G c T - ∑ S : Finset V, μ S * minRootedForestCost G c (T ∪ S) := by
      calc
        _ = ∑ S : Finset V, (μ S * minRootedForestCost G c T -
              μ S * minRootedForestCost G c (T ∪ S)) := by
            refine Finset.sum_congr rfl fun S _ ↦ by rw [drop_eq]; ring
        _ = (∑ S : Finset V, μ S * minRootedForestCost G c T) -
              ∑ S : Finset V, μ S * minRootedForestCost G c (T ∪ S) := by
            rw [Finset.sum_sub_distrib]
        _ = minRootedForestCost G c T -
              ∑ S : Finset V, μ S * minRootedForestCost G c (T ∪ S) := by
            rw [← Finset.sum_mul, hμ_sum, one_mul]
    linarith

/-- **Theorem 3 (`thm:bridge`, `PMF` form)**: Version for a `PMF (Finset V)` distribution. -/
theorem expected_minRootedForestCost_le_pmf {G : SimpleGraph V} (hG : G.Connected)
    {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e) {T : Finset V} (hT : T.Nonempty)
    (μ : PMF (Finset V)) {γ : ℝ}
    (hγ : ∀ v : V, v ∉ T →
      (∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S ↦ v ∉ S), (μ S).toReal) ≤ γ) :
    (∑ S : Finset V, (μ S).toReal * minRootedForestCost G c (T ∪ S)) ≤
      γ * minRootedForestCost G c T := by
  have hsum_enn : ∑ S : Finset V, μ S = 1 := by
    rw [← μ.tsum_coe, tsum_fintype]
  have hsum_real : ∑ S : Finset V, (μ S).toReal = 1 := by
    have hne : ∀ S : Finset V, μ S ≠ ⊤ := fun S ↦ μ.apply_ne_top S
    rw [← ENNReal.toReal_sum (fun S _ ↦ hne S), hsum_enn, ENNReal.toReal_one]
  exact expected_minRootedForestCost_le hG hc hT (fun _ ↦ ENNReal.toReal_nonneg) hsum_real hγ

/-- **Theorem 3 (`thm:bridge`, rational distribution form, `main.tex:153-155`)**: Exact statement
for a rational probability distribution `μ : Finset V → ℚ` over subsets of `V \ T`. -/
theorem expected_minRootedForestCost_le_rat {G : SimpleGraph V} (hG : G.Connected)
    {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e) {T : Finset V} (hT : T.Nonempty)
    (μ : Finset V → ℚ) (hμ_nonneg : ∀ S, 0 ≤ μ S) (hμ_sum : ∑ S : Finset V, μ S = 1)
    {γ : ℝ} (hγ : ∀ v : V, v ∉ T →
      (∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S ↦ v ∉ S), (μ S : ℝ)) ≤ γ) :
    (∑ S : Finset V, (μ S : ℝ) * minRootedForestCost G c (T ∪ S)) ≤
      γ * minRootedForestCost G c T := by
  have hsumR : ∑ S : Finset V, (μ S : ℝ) = 1 := by exact_mod_cast hμ_sum
  exact expected_minRootedForestCost_le hG hc hT (fun S ↦ by exact_mod_cast hμ_nonneg S) hsumR hγ

end LemmaThreeAndTheoremThree

end Papers.arxiv_2405_12876
