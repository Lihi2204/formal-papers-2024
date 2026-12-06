module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Álvarez-Miranda, Markus Sinnl,
   Kübra Tanınmış, "Competing for the most profitable tour: The orienteering interdiction game",
   arXiv:2407.02959, https://arxiv.org/abs/2407.02959. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02959.Model

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Search, Heuristic Separation, Preprocessing, and Benchmark Prizes

This module formalizes the algorithmic enhancements for the orienteering interdiction game (`OIG`)
from Sections 2.3 and 4.1 of Eduardo Álvarez-Miranda, Markus Sinnl, and Kübra Tanınmış
(`arXiv:2407.02959`), with the Section 3 genetic algorithm in
`Papers.arxiv_2407_02959.GeneticAlgorithm`:

- **Simple-cycle local-search primitives**: `exists_two_neighbors_in_cycle`, `shortcutVertex`,
  `insertVertex`, `twoOptSwap`, and `exists_twoOptDecomp`.
- **Heuristic follower separation (Algorithm 1)**: `FolImprovementOp`, `heuristicRepairTour`,
  `findHeuristicFolSoln`, `findHeuristicFolSolnRaw`, `findHeuristicFolSoln_feasibleTour`, and
  `findHeuristicFolSoln_violates_icut`.
- **Follower preprocessing (Algorithm 2 — original and repaired)**: `alg2WSet`,
  `PreprocOriginalSpec`, `PreprocRepairedSpec`, `preprocRepairedSpec_iff_exists_binarySelectors`,
  `exists_isOptimalSEP_preprocRepaired`, and `exists_isOptimalSEP_zero_of_no_threeCycle`.
- **Section 4.1 instance and prize generators**: `unitPrize`, `fstRandomPrize`, and
  `tsplibOIGInstance`.

## Source correspondence

Corresponds to Section 2.3 (Algorithms `FindHeuristicFolSoln` and `FollowerPreprocessing`) and
Section 4.1 (unit and FST pseudorandom prize models and TSPLIB instance parameters) of `IOG.tex`.

## Formalization Notes

Algorithm `FindHeuristicFolSoln` in `IOG.tex` (`arXiv:2407.02959`) uses the raw sum of prizes
$\sum_{i \in V_{c'}} p_i$ rather than $\sum_{i \in V_{c'}} p_i(1 - \bar{z}_i)$ when initializing
$\pi'$; `findHeuristicFolSoln` uses `tourProfit` while `findHeuristicFolSolnRaw` preserves the
literal raw prize check for contrasting witnesses. Algorithm `FollowerPreprocessing` omits the depot
(`i = \rho_f`) and 3-cycle (`\sum_v y_v \le 3`) exceptions and writes $x_i \le 0$ for $y_i \le 0$;
`PreprocRepairedSpec` states the repaired disjunction and `exists_isOptimalSEP_preprocRepaired`
proves its soundness.
-/

public section

namespace Papers.arxiv_2407_02959

/-! ### Genuine simple-cycle local-search primitives -/

section LocalSearch

private lemma mem_support_of_mem_edges_of_mem' {V : Type*} {G : SimpleGraph V} {u w : V}
    {p : G.Walk u w} {e : Sym2 V} (he : e ∈ p.edges) {v : V} (hv : v ∈ e) : v ∈ p.support := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact p.fst_mem_support_of_mem_edges he
    · exact p.snd_mem_support_of_mem_edges he

private lemma tourVertSet_ofWalk {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u : V}
    (c : G.Walk u u) (hc : c.IsCycle) :
    tourVertSet (SimpleGraph.SimpleCycle.ofWalk c hc) = c.support.tail.toFinset := by
  ext v; rw [mem_tourVertSet_iff, List.mem_toFinset]
  constructor
  · rintro ⟨e, he, hve⟩
    have hvs : v ∈ c.support := mem_support_of_mem_edges_of_mem'
      ((SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff c hc e).mp he) hve
    by_cases hvu : v = u
    · exact hvu ▸ c.end_mem_tail_support hc.not_nil
    · have hcons := List.cons_head_tail c.support_ne_nil
      rw [c.head_support] at hcons
      rcases List.mem_cons.mp (hcons ▸ hvs) with rfl | hmem <;> [exact (hvu rfl).elim; exact hmem]
  · intro hvtail
    obtain ⟨e, he, hve⟩ := (c.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil).mp
      (List.mem_of_mem_tail hvtail)
    exact ⟨e, (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff c hc e).mpr he, hve⟩

private lemma finset_sum_toFinset_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) (f : α → ℝ) : ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1), List.map_cons,
      List.sum_cons, ih hnd.2]

private lemma tourDist_ofWalk {V : Type*} [Fintype V] (inst : OIGInstance V) {u : V}
    (c : (⊤ : SimpleGraph V).Walk u u) (hc : c.IsCycle) :
    inst.tourDist (SimpleGraph.SimpleCycle.ofWalk c hc) = (c.edges.map inst.dist).sum := by
  classical
  rw [OIGInstance.tourDist_def, SimpleGraph.SimpleCycle.edges_ofWalk_eq_toFinset]
  exact finset_sum_toFinset_of_nodup hc.isTrail.edges_nodup inst.dist

private lemma sum_map_dist_reverse {V : Type*} [Fintype V] (inst : OIGInstance V) {a b : V}
    (p : (⊤ : SimpleGraph V).Walk a b) :
    (p.reverse.edges.map inst.dist).sum = (p.edges.map inst.dist).sum := by
  rw [SimpleGraph.Walk.edges_reverse, List.map_reverse, List.sum_reverse]

/-- Every vertex `i` visited by a simple cycle `γ` has two distinct neighbors `a ≠ b` (both
distinct from `i`) such that `s(a, i) ∈ γ.edges` and `s(i, b) ∈ γ.edges`. -/
theorem exists_two_neighbors_in_cycle {V : Type*} {G : SimpleGraph V}
    (γ : SimpleGraph.SimpleCycle G) {i : V} (hi : i ∈ tourVertSet γ) :
    ∃ a b : V, a ≠ b ∧ a ≠ i ∧ b ≠ i ∧ s(a, i) ∈ γ.edges ∧ s(i, b) ∈ γ.edges := by
  classical
  obtain ⟨u, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq
  obtain ⟨e₀, he₀, hie₀⟩ := (mem_tourVertSet_iff _ i).mp hi
  rw [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff] at he₀
  have hi_supp : i ∈ c₀.support := mem_support_of_mem_edges_of_mem' he₀ hie₀
  let c : G.Walk i i := c₀.rotate i hi_supp
  have hc : c.IsCycle := hc₀.rotate hi_supp
  have hrot := SimpleGraph.SimpleCycle.ofWalk_rotate c₀ hc₀ hi_supp
  have ha_mem : s(i, c.snd) ∈ c.edges := by
    rw [← c.edge_firstDart hc.not_nil]; exact List.mem_map.mpr ⟨_, c.firstDart_mem_darts _, rfl⟩
  have hb_mem : s(c.penultimate, i) ∈ c.edges := by
    have hr := c.reverse.firstDart_mem_darts (by simpa using hc.not_nil)
    have hre : (c.reverse.firstDart (by simpa using hc.not_nil)).edge ∈ c.reverse.edges :=
      List.mem_map.mpr ⟨_, hr, rfl⟩
    rw [SimpleGraph.Walk.edge_firstDart, SimpleGraph.Walk.snd_reverse,
      SimpleGraph.Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap] at hre
    exact hre
  refine ⟨c.snd, c.penultimate, hc.snd_ne_penultimate, (c.adj_snd hc.not_nil).ne.symm,
    (c.adj_penultimate hc.not_nil).ne,
    by rwa [← hrot, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, Sym2.eq_swap],
    by rwa [← hrot, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, Sym2.eq_swap]⟩

private lemma exists_oriented_walk_edge {V : Type*} {G : SimpleGraph V}
    (γ : SimpleGraph.SimpleCycle G) (a b : V) (hab : s(a, b) ∈ γ.edges) :
    ∃ (h_ab : G.Adj a b) (q : G.Walk b a)
      (hc : (SimpleGraph.Walk.cons h_ab q).IsCycle),
      γ = SimpleGraph.SimpleCycle.ofWalk (SimpleGraph.Walk.cons h_ab q) hc := by
  classical
  obtain ⟨u, c₀, hc₀, hγ⟩ := γ.exists_ofWalk_eq
  have ha_supp : a ∈ c₀.support := c₀.fst_mem_support_of_mem_edges
    (by rwa [← hγ, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff] at hab)
  let c₁ : G.Walk a a := c₀.rotate a ha_supp
  have hc₁ : c₁.IsCycle := hc₀.rotate ha_supp
  have hγ₁ : SimpleGraph.SimpleCycle.ofWalk c₁ hc₁ = γ :=
    (SimpleGraph.SimpleCycle.ofWalk_rotate c₀ hc₀ ha_supp).trans hγ
  have hab₁ : s(a, b) ∈ c₁.edges := by
    rw [← hγ₁, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff] at hab; exact hab
  have hcases := SimpleGraph.Walk.IsPath.eq_snd_or_eq_penultimate_of_start_mem_edges
    hc₁.isPath_dropLast hab₁
  by_cases hsnd : b = c₁.snd
  · cases hc_eq : c₁ with
    | nil => exact (hc₁.ne_nil hc_eq).elim
    | @cons _ w _ h_aw q =>
      have hw : w = b := by simpa [hsnd] using (congrArg SimpleGraph.Walk.snd hc_eq).symm
      subst hw; exact ⟨h_aw, q, hc_eq ▸ hc₁, by rw [← hγ₁]; congr 1⟩
  · have hpen : b = c₁.reverse.snd := by
      rw [SimpleGraph.Walk.snd_reverse]; exact hcases.resolve_left hsnd
    have hγ_rev : SimpleGraph.SimpleCycle.ofWalk c₁.reverse hc₁.reverse = γ := by
      rw [SimpleGraph.SimpleCycle.ofWalk_reverse]; exact hγ₁
    cases hc_eq : c₁.reverse with
    | nil => exact (hc₁.reverse.ne_nil hc_eq).elim
    | @cons _ w _ h_aw q =>
      have hw : w = b := by simpa [hpen] using (congrArg SimpleGraph.Walk.snd hc_eq).symm
      subst hw; exact ⟨h_aw, q, hc_eq ▸ hc₁.reverse, by rw [← hγ_rev]; congr 1⟩

private lemma concat_copy_right {V : Type*} {G : SimpleGraph V} {u v w w' : V}
    (p : G.Walk u v) (hv : v = w) (h : G.Adj w w') :
    (p.copy rfl hv).concat h = p.concat (hv ▸ h) := by subst hv; rfl

private lemma exists_oriented_walk_shortcut {V : Type*}
    (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) (i a b : V) (hab : a ≠ b)
    (hai : s(a, i) ∈ γ.edges) (hib : s(i, b) ∈ γ.edges) :
    ∃ (h_ia : (⊤ : SimpleGraph V).Adj i a) (p : (⊤ : SimpleGraph V).Walk a b)
      (h_bi : (⊤ : SimpleGraph V).Adj b i)
      (hc : (SimpleGraph.Walk.cons h_ia (p.concat h_bi)).IsCycle),
      γ = SimpleGraph.SimpleCycle.ofWalk (SimpleGraph.Walk.cons h_ia (p.concat h_bi)) hc := by
  classical
  obtain ⟨h_ia, q, hc, hγ⟩ := exists_oriented_walk_edge γ i a (Sym2.eq_swap ▸ hai)
  have hib_c : s(i, b) ∈ (SimpleGraph.Walk.cons h_ia q).edges := by
    rwa [← SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff _ hc, ← hγ]
  rcases (SimpleGraph.Walk.cons_isCycle_iff q h_ia).mp hc with ⟨hq, _⟩
  have hib_q : s(i, b) ∈ q.edges := by
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hib_c
    refine hib_c.resolve_left fun heq ↦ ?_
    rcases Sym2.eq_iff.mp heq with ⟨_, hba⟩ | ⟨hia', _⟩
    · exact hab hba.symm
    · exact h_ia.ne hia'
  have hq_pen : q.penultimate = b := (hq.eq_penultimate_of_mem_edges hib_q).symm
  have hq_nnil : ¬ q.Nil := SimpleGraph.Walk.edges_eq_nil.not.mp (List.ne_nil_of_mem hib_q)
  let p : (⊤ : SimpleGraph V).Walk a b := q.dropLast.copy rfl hq_pen
  have h_bi : (⊤ : SimpleGraph V).Adj b i := hq_pen ▸ q.adj_penultimate hq_nnil
  have hq_eq : p.concat h_bi = q := by
    dsimp [p]; rw [concat_copy_right]; exact q.concat_dropLast (q.adj_penultimate hq_nnil)
  have hofw : SimpleGraph.SimpleCycle.ofWalk (SimpleGraph.Walk.cons h_ia q) hc =
      SimpleGraph.SimpleCycle.ofWalk (SimpleGraph.Walk.cons h_ia (p.concat h_bi))
        (hq_eq.symm ▸ hc) := by
    generalize hq' : p.concat h_bi = q' at hq_eq; subst hq_eq; rfl
  exact ⟨h_ia, p, h_bi, hq_eq.symm ▸ hc, hγ.trans hofw⟩

/-- In a simple cycle `γ` of length at least `4`, if `a ≠ b` are the two neighbors of `i`
(`s(a, i), s(i, b) ∈ γ.edges`), the chord `s(a, b)` cannot already lie in `γ.edges`. -/
theorem notMem_edges_chord_of_four_le {V : Type*}
    {γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} (h4 : 4 ≤ γ.length)
    {i a b : V} (hab : a ≠ b) (hai : s(a, i) ∈ γ.edges) (hib : s(i, b) ∈ γ.edges) :
    s(a, b) ∉ γ.edges := by
  classical
  intro hchord
  obtain ⟨h_ia, p, h_bi, hc, rfl⟩ := exists_oriented_walk_shortcut γ i a b hab hai hib
  rcases (SimpleGraph.Walk.cons_isCycle_iff (p.concat h_bi) h_ia).mp hc with ⟨hpc, _⟩
  have hp : p.IsPath := hpc.of_append_left
  have hp_len : 2 ≤ p.length := by
    have h4' : 4 ≤ (SimpleGraph.Walk.cons h_ia (p.concat h_bi)).length := by
      simpa [SimpleGraph.SimpleCycle.length_ofWalk] using h4
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat] at h4'; omega
  have hab_mem : s(a, b) ∈ (SimpleGraph.Walk.cons h_ia (p.concat h_bi)).edges := by
    simpa [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff] using hchord
  rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hab_mem
  have hab_tail : s(a, b) ∈ (p.concat h_bi).edges := hab_mem.resolve_left fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨hai', _⟩ | ⟨_, hbi'⟩
    · exact h_ia.ne hai'.symm
    · exact h_bi.ne hbi'
  rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
    List.mem_singleton] at hab_tail
  have hab_p : s(a, b) ∈ p.edges := hab_tail.resolve_right fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨hab', _⟩ | ⟨hai', _⟩
    · exact hab hab'
    · exact h_ia.ne.symm hai'
  have hsnd : b = p.snd := hp.eq_snd_of_mem_edges hab_p
  cases p with
  | nil => simp at hp_len
  | @cons _ c _ h_ac p' =>
    simp only [SimpleGraph.Walk.snd_cons] at hsnd; subst hsnd
    cases SimpleGraph.Walk.isPath_iff_nil.mp hp.of_cons; simp at hp_len

/-- Shortcut vertex `i` out of a simple cycle `γ` of length at least `4` along its two neighbors
`a ≠ b` (`s(a, i), s(i, b) ∈ γ.edges`), replacing `s(a, i)` and `s(i, b)` by `s(a, b)`. -/
@[expose] noncomputable def shortcutVertex {V : Type*}
    (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) (h4 : 4 ≤ γ.length) (i a b : V)
    (hab : a ≠ b) (hai : s(a, i) ∈ γ.edges) (hib : s(i, b) ∈ γ.edges) :
    SimpleGraph.SimpleCycle (⊤ : SimpleGraph V) :=
  let s' : Finset (Sym2 V) := by
    classical exact insert s(a, b) ((γ.edges.erase s(a, i)).erase s(i, b))
  ⟨s', by
    classical
    obtain ⟨h_ia, p, h_bi, hc, hγ⟩ := exists_oriented_walk_shortcut γ i a b hab hai hib
    have hc_edges : ∀ e, e ∈ γ.edges ↔ e ∈ (SimpleGraph.Walk.cons h_ia (p.concat h_bi)).edges :=
      fun e ↦ by rw [hγ, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff]
    have hnd := hc.isTrail.edges_nodup
    have hp : p.IsPath :=
      ((SimpleGraph.Walk.cons_isCycle_iff (p.concat h_bi) h_ia).mp hc).1.of_append_left
    have hnot_ba : s(b, a) ∉ p.edges := fun hm ↦
      notMem_edges_chord_of_four_le h4 hab hai hib ((hc_edges _).mpr (by
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons, SimpleGraph.Walk.edges_concat,
          List.concat_eq_append, List.mem_append, List.mem_singleton, Sym2.eq_swap]
        exact Or.inr (Or.inl hm)))
    have hc_short : (SimpleGraph.Walk.cons (hab.symm : (⊤ : SimpleGraph V).Adj b a) p).IsCycle :=
      (SimpleGraph.Walk.cons_isCycle_iff p hab.symm).mpr ⟨hp, hnot_ba⟩
    refine ⟨b, SimpleGraph.Walk.cons hab.symm p, hc_short, fun e ↦ ?_⟩
    have hai_not_p : s(a, i) ∉ p.edges := by
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      intro hm; exact hnd.1 (by
        rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
          List.mem_singleton, Sym2.eq_swap]
        exact Or.inl hm)
    have hib_not_p : s(i, b) ∉ p.edges := by
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons, SimpleGraph.Walk.edges_concat,
        List.concat_eq_append] at hnd
      rcases List.nodup_append'.mp hnd.2 with ⟨_, _, hdisj⟩
      intro hm; exact hdisj hm (Sym2.eq_swap ▸ List.mem_singleton_self _)
    have hs' : ∀ x : Sym2 V, x ∈ s' ↔
        x = s(a, b) ∨ (x ≠ s(i, b) ∧ x ≠ s(a, i) ∧ x ∈ γ.edges) := fun x ↦ by
      dsimp only [s']; simp only [Finset.mem_insert, Finset.mem_erase]
    simp only [hs', hc_edges, SimpleGraph.Walk.edges_cons, List.mem_cons,
      SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append, List.not_mem_nil,
      or_false]
    constructor
    · rintro (rfl | ⟨hne1, hne2, h_ia' | hp' | h_bi'⟩)
      · exact Or.inl Sym2.eq_swap
      · exact (hne2 (h_ia'.trans Sym2.eq_swap)).elim
      · exact Or.inr hp'
      · exact (hne1 (h_bi'.trans Sym2.eq_swap)).elim
    · rintro (rfl | hp')
      · exact Or.inl Sym2.eq_swap
      · exact Or.inr ⟨fun h ↦ hib_not_p (h ▸ hp'), fun h ↦ hai_not_p (h ▸ hp'),
          Or.inr (Or.inl hp')⟩⟩

@[simp, grind =]
lemma shortcutVertex_edges {V : Type*} [DecidableEq V]
    (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) (h4 : 4 ≤ γ.length)
    (i a b : V) (hab : a ≠ b) (hai : s(a, i) ∈ γ.edges) (hib : s(i, b) ∈ γ.edges) :
    (shortcutVertex γ h4 i a b hab hai hib).edges =
      insert s(a, b) ((γ.edges.erase s(a, i)).erase s(i, b)) := by
  ext e; dsimp only [shortcutVertex]; rw [SimpleGraph.SimpleCycle.edges_mk]
  simp only [Finset.mem_insert, Finset.mem_erase]

@[simp, grind =]
lemma length_shortcutVertex {V : Type*} (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))
    (h4 : 4 ≤ γ.length) (i a b : V) (hab : a ≠ b)
    (hai : s(a, i) ∈ γ.edges) (hib : s(i, b) ∈ γ.edges) :
    (shortcutVertex γ h4 i a b hab hai hib).length = γ.length - 1 := by
  classical
  rw [SimpleGraph.SimpleCycle.length_def, shortcutVertex_edges]
  have hnot : s(a, b) ∉ (γ.edges.erase s(a, i)).erase s(i, b) := fun hm ↦
    notMem_edges_chord_of_four_le h4 hab hai hib
      (Finset.erase_subset _ _ (Finset.erase_subset _ _ hm))
  have hne : s(i, b) ≠ s(a, i) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨hia, _⟩ | ⟨_, hba⟩
    · exact (γ.not_isDiag_of_mem_edges hai) (Sym2.mk_isDiag_iff.mpr hia.symm)
    · exact hab hba.symm
  rw [Finset.card_insert_of_notMem hnot,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, hib⟩),
    Finset.card_erase_of_mem hai, SimpleGraph.SimpleCycle.length_def]
  rw [SimpleGraph.SimpleCycle.length_def] at h4; omega

@[simp, grind =]
lemma tourVertSet_shortcutVertex {V : Type*} [DecidableEq V]
    (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) (h4 : 4 ≤ γ.length)
    (i a b : V) (hab : a ≠ b) (hai : s(a, i) ∈ γ.edges) (hib : s(i, b) ∈ γ.edges) :
    tourVertSet (shortcutVertex γ h4 i a b hab hai hib) = (tourVertSet γ).erase i := by
  classical
  obtain ⟨h_ia, p, h_bi, hc, hγ⟩ := exists_oriented_walk_shortcut γ i a b hab hai hib
  have hi_not_p : i ∉ p.support := by
    have hnodup := hc.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.support_concat,
      List.nodup_append'] at hnodup
    exact fun hm ↦ hnodup.2.2 hm (List.mem_singleton_self i)
  have hai_ne : a ≠ i := fun h ↦ γ.not_isDiag_of_mem_edges hai (Sym2.mk_isDiag_iff.mpr h)
  have hbi_ne : b ≠ i := fun h ↦ γ.not_isDiag_of_mem_edges hib (Sym2.mk_isDiag_iff.mpr h.symm)
  ext v
  simp only [mem_tourVertSet_iff, shortcutVertex_edges, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨e, rfl | ⟨hne1, hne2, he_c⟩, hve⟩
    · rcases Sym2.mem_iff.mp hve with hva | hvb <;>
        [exact ⟨hva ▸ hai_ne, s(a, i), hai, hva ▸ Sym2.mem_mk_left a i⟩;
         exact ⟨hvb ▸ hbi_ne, s(i, b), hib, hvb ▸ Sym2.mem_mk_right i b⟩]
    · have he_w : e ∈ (SimpleGraph.Walk.cons h_ia (p.concat h_bi)).edges := by
        rwa [← SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff _ hc, ← hγ]
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons, SimpleGraph.Walk.edges_concat,
        List.concat_eq_append, List.mem_append, List.mem_singleton] at he_w
      have hp_e : e ∈ p.edges := by
        rcases he_w with hia' | hp' | hbi' <;>
          [exact (hne2 (hia'.trans Sym2.eq_swap)).elim; exact hp';
           exact (hne1 (hbi'.trans Sym2.eq_swap)).elim]
      exact ⟨fun heq ↦ hi_not_p (heq ▸ mem_support_of_mem_edges_of_mem' hp_e hve), e, he_c, hve⟩
  · rintro ⟨hvi, e, he_c, hve⟩
    by_cases h1 : e = s(a, i)
    · subst h1; rcases Sym2.mem_iff.mp hve with hva | hvi' <;>
        [exact ⟨s(a, b), Or.inl rfl, hva ▸ Sym2.mem_mk_left a b⟩; exact (hvi hvi').elim]
    · by_cases h2 : e = s(i, b)
      · subst h2; rcases Sym2.mem_iff.mp hve with hvi' | hvb <;>
          [exact (hvi hvi').elim; exact ⟨s(a, b), Or.inl rfl, hvb ▸ Sym2.mem_mk_right a b⟩]
      · exact ⟨e, Or.inr ⟨h2, h1, he_c⟩, hve⟩

lemma tourDist_shortcutVertex {V : Type*} [Fintype V] (inst : OIGInstance V)
    (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) (h4 : 4 ≤ γ.length)
    (i a b : V) (hab : a ≠ b) (hai : s(a, i) ∈ γ.edges) (hib : s(i, b) ∈ γ.edges) :
    inst.tourDist (shortcutVertex γ h4 i a b hab hai hib) + inst.dist s(a, i) + inst.dist s(i, b) =
      inst.tourDist γ + inst.dist s(a, b) := by
  classical
  rw [OIGInstance.tourDist_def, OIGInstance.tourDist_def, shortcutVertex_edges]
  have hnot : s(a, b) ∉ (γ.edges.erase s(a, i)).erase s(i, b) := fun hm ↦
    notMem_edges_chord_of_four_le h4 hab hai hib
      (Finset.erase_subset _ _ (Finset.erase_subset _ _ hm))
  have hne : s(i, b) ≠ s(a, i) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨hia, _⟩ | ⟨_, hba⟩
    · exact (γ.not_isDiag_of_mem_edges hai) (Sym2.mk_isDiag_iff.mpr hia.symm)
    · exact hab hba.symm
  rw [Finset.sum_insert hnot]
  have h1 := Finset.add_sum_erase (γ.edges.erase s(a, i)) inst.dist
    (Finset.mem_erase.mpr ⟨hne, hib⟩)
  have h2 := Finset.add_sum_erase γ.edges inst.dist hai; linarith

theorem feasibleTour_shortcutVertex {V : Type*} [Fintype V] (inst : OIGInstance V)
    {γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} (hγ : inst.FeasibleTour γ)
    (h4 : 4 ≤ γ.length) {i a b : V} (hi_dep : i ≠ inst.depot) (hab : a ≠ b)
    (hai : s(a, i) ∈ γ.edges) (hib : s(i, b) ∈ γ.edges)
    (hle : inst.dist s(a, b) ≤ inst.dist s(a, i) + inst.dist s(i, b)) :
    inst.FeasibleTour (shortcutVertex γ h4 i a b hab hai hib) := by
  classical
  refine ⟨by rw [tourVertSet_shortcutVertex]; exact Finset.mem_erase.mpr ⟨hi_dep.symm, hγ.1⟩, ?_⟩
  have hdelta := tourDist_shortcutVertex inst γ h4 i a b hab hai hib; linarith [hγ.2]

theorem tourProfit_shortcutVertex_eq_sub {V : Type*} [Fintype V] (inst : OIGInstance V)
    (z : V → ℝ) (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) (h4 : 4 ≤ γ.length)
    (i a b : V) (hab : a ≠ b) (hai : s(a, i) ∈ γ.edges) (hib : s(i, b) ∈ γ.edges) :
    inst.tourProfit z (shortcutVertex γ h4 i a b hab hai hib) + inst.prize i * (1 - z i) =
      inst.tourProfit z γ := by
  classical
  rw [OIGInstance.tourProfit_def, OIGInstance.tourProfit_def, tourVertSet_shortcutVertex, add_comm]
  exact Finset.add_sum_erase (tourVertSet γ) (fun v ↦ inst.prize v * (1 - z v))
    ((mem_tourVertSet_iff γ i).mpr ⟨s(a, i), hai, Sym2.mem_mk_right a i⟩)

theorem tourProfit_shortcutVertex_of_eq_one {V : Type*} [Fintype V] (inst : OIGInstance V)
    {z : V → ℝ} (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) (h4 : 4 ≤ γ.length)
    {i a b : V} (hzi : z i = 1) (hab : a ≠ b) (hai : s(a, i) ∈ γ.edges)
    (hib : s(i, b) ∈ γ.edges) :
    inst.tourProfit z (shortcutVertex γ h4 i a b hab hai hib) = inst.tourProfit z γ := by
  have h := tourProfit_shortcutVertex_eq_sub inst z γ h4 i a b hab hai hib
  rw [hzi, sub_self, mul_zero, add_zero] at h; exact h

/-- Insert a non-visited vertex `w ∉ tourVertSet γ` along edge `s(a, b) ∈ γ.edges`, replacing
`s(a, b)` with `s(a, w)` and `s(w, b)`. -/
@[expose] noncomputable def insertVertex {V : Type*}
    (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) {a b : V} (hab : s(a, b) ∈ γ.edges)
    (w : V) (hw : w ∉ tourVertSet γ) : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V) :=
  let s' : Finset (Sym2 V) := by
    classical exact insert s(a, w) (insert s(w, b) (γ.edges.erase s(a, b)))
  ⟨s', by
    classical
    obtain ⟨h_ab, q, hc, hγ⟩ := exists_oriented_walk_edge γ a b hab
    have hc_edges : ∀ e, e ∈ γ.edges ↔ e ∈ (SimpleGraph.Walk.cons h_ab q).edges :=
      fun e ↦ by rw [hγ, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff]
    rcases (SimpleGraph.Walk.cons_isCycle_iff q h_ab).mp hc with ⟨hq, hnot_ab⟩
    have hwa : w ≠ a := fun h ↦ hw (h ▸ (mem_tourVertSet_iff γ a).mpr ⟨s(a, b), hab, by simp⟩)
    have hwb : w ≠ b := fun h ↦ hw (h ▸ (mem_tourVertSet_iff γ b).mpr ⟨s(a, b), hab, by simp⟩)
    have hab_ne : a ≠ b := fun h ↦ γ.not_isDiag_of_mem_edges hab (Sym2.mk_isDiag_iff.mpr h)
    have hw_not_q : w ∉ q.support := fun hmq ↦ by
      have hq_nnil : ¬ q.Nil := fun hnil ↦ by cases hnil; exact hab_ne rfl
      obtain ⟨e, he, hwe⟩ := (q.mem_support_iff_exists_mem_edges_of_not_nil hq_nnil).mp hmq
      exact hw ((mem_tourVertSet_iff γ w).mpr
        ⟨e, (hc_edges e).mpr (by simp [SimpleGraph.Walk.edges_cons, he]), hwe⟩)
    have hq_cat := (SimpleGraph.Walk.isPath_concat hwa.symm).mpr ⟨hq, hw_not_q⟩
    have hnot_wb_q : s(w, b) ∉ q.edges := fun hm ↦ hw ((mem_tourVertSet_iff γ w).mpr
      ⟨s(w, b), (hc_edges _).mpr (by simp [SimpleGraph.Walk.edges_cons, hm]), by simp⟩)
    have hne_wb_aw : s(w, b) ≠ s(a, w) := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hwa h; exact hab_ne h.symm]
    have hnot_wb_cat : s(w, b) ∉ (q.concat hwa.symm).edges := by
      rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
      exact not_or.mpr ⟨hnot_wb_q, hne_wb_aw⟩
    refine ⟨w, SimpleGraph.Walk.cons hwb (q.concat hwa.symm),
      (SimpleGraph.Walk.cons_isCycle_iff _ hwb).mpr ⟨hq_cat, hnot_wb_cat⟩, fun e ↦ ?_⟩
    have hs' : ∀ x : Sym2 V, x ∈ s' ↔
        x = s(a, w) ∨ x = s(w, b) ∨ (x ≠ s(a, b) ∧ x ∈ γ.edges) := fun x ↦ by
      dsimp only [s']; simp only [Finset.mem_insert, Finset.mem_erase]
    simp only [hs', hc_edges, SimpleGraph.Walk.edges_cons, List.mem_cons,
      SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append, List.not_mem_nil,
      or_false]
    constructor
    · rintro (rfl | rfl | ⟨hne, h_ab' | hq'⟩) <;> [exact Or.inr (Or.inr rfl);
        exact Or.inl rfl; exact (hne h_ab').elim; exact Or.inr (Or.inl hq')]
    · rintro (rfl | hq' | rfl) <;>
        [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr ⟨fun h ↦ hnot_ab (h ▸ hq'), Or.inr hq'⟩);
         exact Or.inl rfl]⟩

@[simp, grind =]
lemma insertVertex_edges {V : Type*} [DecidableEq V]
    (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) {a b : V} (hab : s(a, b) ∈ γ.edges)
    (w : V) (hw : w ∉ tourVertSet γ) :
    (insertVertex γ hab w hw).edges =
      insert s(a, w) (insert s(w, b) (γ.edges.erase s(a, b))) := by
  ext e; dsimp only [insertVertex]; rw [SimpleGraph.SimpleCycle.edges_mk]
  simp only [Finset.mem_insert, Finset.mem_erase]

@[simp, grind =]
lemma tourVertSet_insertVertex {V : Type*} [DecidableEq V]
    (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) {a b : V} (hab : s(a, b) ∈ γ.edges)
    (w : V) (hw : w ∉ tourVertSet γ) :
    tourVertSet (insertVertex γ hab w hw) = insert w (tourVertSet γ) := by
  classical
  ext v; simp only [mem_tourVertSet_iff, insertVertex_edges, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨e, rfl | rfl | ⟨_, he⟩, hve⟩
    · rcases Sym2.mem_iff.mp hve with hva | hvw <;>
        [exact Or.inr ⟨s(a, b), hab, hva ▸ Sym2.mem_mk_left a b⟩; exact Or.inl hvw]
    · rcases Sym2.mem_iff.mp hve with hvw | hvb <;>
        [exact Or.inl hvw; exact Or.inr ⟨s(a, b), hab, hvb ▸ Sym2.mem_mk_right a b⟩]
    · exact Or.inr ⟨e, he, hve⟩
  · rintro (hvw | ⟨e, he, hve⟩)
    · exact ⟨s(a, w), Or.inl rfl, hvw ▸ Sym2.mem_mk_right a w⟩
    · by_cases h1 : e = s(a, b)
      · subst h1; rcases Sym2.mem_iff.mp hve with hva | hvb <;>
          [exact ⟨s(a, w), Or.inl rfl, hva ▸ Sym2.mem_mk_left a w⟩;
           exact ⟨s(w, b), Or.inr (Or.inl rfl), hvb ▸ Sym2.mem_mk_right w b⟩]
      · exact ⟨e, Or.inr (Or.inr ⟨h1, he⟩), hve⟩

@[simp, grind =]
lemma length_insertVertex {V : Type*} (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))
    {a b : V} (hab : s(a, b) ∈ γ.edges) (w : V) (hw : w ∉ tourVertSet γ) :
    (insertVertex γ hab w hw).length = γ.length + 1 := by
  classical
  have h := congr_arg Finset.card (tourVertSet_insertVertex γ hab w hw)
  rwa [card_tourVertSet_eq_length, Finset.card_insert_of_notMem hw, card_tourVertSet_eq_length] at h

lemma tourDist_insertVertex {V : Type*} [Fintype V] (inst : OIGInstance V)
    (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) {a b : V} (hab : s(a, b) ∈ γ.edges)
    (w : V) (hw : w ∉ tourVertSet γ) :
    inst.tourDist (insertVertex γ hab w hw) + inst.dist s(a, b) =
      inst.tourDist γ + inst.dist s(a, w) + inst.dist s(w, b) := by
  classical
  rw [OIGInstance.tourDist_def, OIGInstance.tourDist_def, insertVertex_edges]
  have haw_not : s(a, w) ∉ insert s(w, b) (γ.edges.erase s(a, b)) := by
    simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
    refine ⟨fun heq ↦ ?_, fun _ hm ↦ hw ((mem_tourVertSet_iff γ w).mpr ⟨s(a, w), hm, by simp⟩)⟩
    have hab_ne : a ≠ b := fun h ↦ γ.not_isDiag_of_mem_edges hab (Sym2.mk_isDiag_iff.mpr h)
    have haw_ne : a ≠ w := fun h ↦
      hw (h ▸ (mem_tourVertSet_iff γ a).mpr ⟨s(a, b), hab, Sym2.mem_mk_left a b⟩)
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact haw_ne h; exact hab_ne h]
  have hwb_not : s(w, b) ∉ γ.edges.erase s(a, b) := fun hm ↦
    hw ((mem_tourVertSet_iff γ w).mpr ⟨s(w, b), Finset.erase_subset _ _ hm, Sym2.mem_mk_left w b⟩)
  rw [Finset.sum_insert haw_not, Finset.sum_insert hwb_not]
  have hsum := Finset.add_sum_erase γ.edges inst.dist hab; linarith

theorem feasibleTour_insertVertex {V : Type*} [Fintype V] (inst : OIGInstance V)
    {γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} (hγ : inst.FeasibleTour γ)
    {a b : V} (hab : s(a, b) ∈ γ.edges) (w : V) (hw : w ∉ tourVertSet γ)
    (hle : inst.tourDist (insertVertex γ hab w hw) ≤ inst.distBudget) :
    inst.FeasibleTour (insertVertex γ hab w hw) := by
  classical exact ⟨by rw [tourVertSet_insertVertex]; exact Finset.mem_insert_of_mem hγ.1, hle⟩

theorem tourProfit_insertVertex {V : Type*} [Fintype V] (inst : OIGInstance V) (z : V → ℝ)
    (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) {a b : V} (hab : s(a, b) ∈ γ.edges)
    (w : V) (hw : w ∉ tourVertSet γ) :
    inst.tourProfit z (insertVertex γ hab w hw) =
      inst.tourProfit z γ + inst.prize w * (1 - z w) := by
  classical
  rw [inst.tourProfit_def, inst.tourProfit_def, tourVertSet_insertVertex,
    Finset.sum_insert hw, add_comm]

/-- `2-Opt` swap on a closed cycle walk decomposed as `u₁ → v₁ →*(p) u₂ → v₂ →*(q) u₁`:
replaces edges `s(u₁, v₁)` and `s(u₂, v₂)` by `s(u₁, u₂)` and `s(v₁, v₂)` and reverses `p`. -/
@[expose] def twoOptSwap {V : Type*} {u₁ v₁ u₂ v₂ : V}
    (h1 : (⊤ : SimpleGraph V).Adj u₁ v₁) (p : (⊤ : SimpleGraph V).Walk v₁ u₂)
    (h2 : (⊤ : SimpleGraph V).Adj u₂ v₂) (q : (⊤ : SimpleGraph V).Walk v₂ u₁)
    (hc : (SimpleGraph.Walk.cons h1 (p.append (SimpleGraph.Walk.cons h2 q))).IsCycle) :
    SimpleGraph.SimpleCycle (⊤ : SimpleGraph V) :=
  let h_disj : p.support.Disjoint q.support := by
    have hnodup := hc.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.support_append,
      SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_append'] at hnodup
    exact hnodup.2.2
  let h1' : (⊤ : SimpleGraph V).Adj u₁ u₂ := fun h ↦
    h_disj (h ▸ p.end_mem_support) q.end_mem_support
  let h2' : (⊤ : SimpleGraph V).Adj v₁ v₂ := fun h ↦
    h_disj p.start_mem_support (h ▸ q.start_mem_support)
  let c_swap : (⊤ : SimpleGraph V).Walk u₁ u₁ :=
    SimpleGraph.Walk.cons h1' (p.reverse.append (SimpleGraph.Walk.cons h2' q))
  have hc_swap : c_swap.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    have hnodup := hc.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.support_append,
      SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_append'] at hnodup
    have htail_nodup : c_swap.tail.support.Nodup := by
      rw [SimpleGraph.Walk.support_tail_of_not_nil _ SimpleGraph.Walk.not_nil_cons]
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons,
        SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_reverse, List.nodup_append']
      exact ⟨List.nodup_reverse.mpr hnodup.1, hnodup.2.1, fun x hxp hxq ↦
        hnodup.2.2 (List.mem_reverse.mp hxp) hxq⟩
    exact ⟨SimpleGraph.Walk.IsPath.mk' htail_nodup, by simpa [c_swap] using hc.three_le_length⟩
  SimpleGraph.SimpleCycle.ofWalk c_swap hc_swap

@[simp, grind =]
lemma length_twoOptSwap {V : Type*} {u₁ v₁ u₂ v₂ : V}
    (h1 : (⊤ : SimpleGraph V).Adj u₁ v₁) (p : (⊤ : SimpleGraph V).Walk v₁ u₂)
    (h2 : (⊤ : SimpleGraph V).Adj u₂ v₂) (q : (⊤ : SimpleGraph V).Walk v₂ u₁)
    (hc : (SimpleGraph.Walk.cons h1 (p.append (SimpleGraph.Walk.cons h2 q))).IsCycle) :
    (twoOptSwap h1 p h2 q hc).length =
      (SimpleGraph.SimpleCycle.ofWalk
        (SimpleGraph.Walk.cons h1 (p.append (SimpleGraph.Walk.cons h2 q))) hc).length := by
  dsimp only [twoOptSwap]; simp

lemma twoOptSwap_edges {V : Type*} [DecidableEq V] {u₁ v₁ u₂ v₂ : V}
    (h1 : (⊤ : SimpleGraph V).Adj u₁ v₁) (p : (⊤ : SimpleGraph V).Walk v₁ u₂)
    (h2 : (⊤ : SimpleGraph V).Adj u₂ v₂) (q : (⊤ : SimpleGraph V).Walk v₂ u₁)
    (hc : (SimpleGraph.Walk.cons h1 (p.append (SimpleGraph.Walk.cons h2 q))).IsCycle) :
    (twoOptSwap h1 p h2 q hc).edges =
      insert s(u₁, u₂) (insert s(v₁, v₂)
        (((SimpleGraph.SimpleCycle.ofWalk
          (SimpleGraph.Walk.cons h1 (p.append (SimpleGraph.Walk.cons h2 q))) hc).edges.erase
          s(u₁, v₁)).erase s(u₂, v₂))) := by
  classical
  have hnd := hc.isTrail.edges_nodup
  rw [SimpleGraph.Walk.edges_cons, List.nodup_cons, SimpleGraph.Walk.edges_append,
    SimpleGraph.Walk.edges_cons, List.mem_append, List.mem_cons] at hnd
  rcases hnd with ⟨hnot_1, hnd_tail⟩
  rw [List.nodup_append', List.nodup_cons] at hnd_tail
  rcases hnd_tail with ⟨_, ⟨hnot_2, _⟩, hdisj⟩
  have hu2v2_not_p : s(u₂, v₂) ∉ p.edges := fun hm ↦ hdisj hm (List.mem_cons_self ..)
  ext e; dsimp only [twoOptSwap]
  simp only [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, Finset.mem_insert, Finset.mem_erase,
    SimpleGraph.Walk.edges_cons, List.mem_cons, SimpleGraph.Walk.edges_append, List.mem_append,
    SimpleGraph.Walk.edges_reverse, List.mem_reverse]
  constructor
  · rintro (rfl | hp | rfl | hq)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨fun h ↦ hu2v2_not_p (h ▸ hp),
        fun h ↦ hnot_1 (Or.inl (h ▸ hp)), Or.inr (Or.inl hp)⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨fun h ↦ hnot_2 (h ▸ hq),
        fun h ↦ hnot_1 (Or.inr (Or.inr (h ▸ hq))), Or.inr (Or.inr (Or.inr hq))⟩)
  · rintro (rfl | rfl | ⟨hne2, hne1, he | hp | he' | hq⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact (hne1 he).elim
    · exact Or.inr (Or.inl hp)
    · exact (hne2 he').elim
    · exact Or.inr (Or.inr (Or.inr hq))

@[simp, grind =]
lemma tourVertSet_twoOptSwap {V : Type*} {u₁ v₁ u₂ v₂ : V}
    (h1 : (⊤ : SimpleGraph V).Adj u₁ v₁) (p : (⊤ : SimpleGraph V).Walk v₁ u₂)
    (h2 : (⊤ : SimpleGraph V).Adj u₂ v₂) (q : (⊤ : SimpleGraph V).Walk v₂ u₁)
    (hc : (SimpleGraph.Walk.cons h1 (p.append (SimpleGraph.Walk.cons h2 q))).IsCycle) :
    tourVertSet (twoOptSwap h1 p h2 q hc) =
      tourVertSet (SimpleGraph.SimpleCycle.ofWalk
        (SimpleGraph.Walk.cons h1 (p.append (SimpleGraph.Walk.cons h2 q))) hc) := by
  classical
  dsimp only [twoOptSwap]; rw [tourVertSet_ofWalk, tourVertSet_ofWalk]
  ext x; simp [SimpleGraph.Walk.support_append]

lemma tourDist_twoOptSwap {V : Type*} [Fintype V] (inst : OIGInstance V) {u₁ v₁ u₂ v₂ : V}
    (h1 : (⊤ : SimpleGraph V).Adj u₁ v₁) (p : (⊤ : SimpleGraph V).Walk v₁ u₂)
    (h2 : (⊤ : SimpleGraph V).Adj u₂ v₂) (q : (⊤ : SimpleGraph V).Walk v₂ u₁)
    (hc : (SimpleGraph.Walk.cons h1 (p.append (SimpleGraph.Walk.cons h2 q))).IsCycle) :
    inst.tourDist (twoOptSwap h1 p h2 q hc) + inst.dist s(u₁, v₁) + inst.dist s(u₂, v₂) =
      inst.tourDist (SimpleGraph.SimpleCycle.ofWalk
        (SimpleGraph.Walk.cons h1 (p.append (SimpleGraph.Walk.cons h2 q))) hc) +
        inst.dist s(u₁, u₂) + inst.dist s(v₁, v₂) := by
  dsimp only [twoOptSwap]; rw [tourDist_ofWalk, tourDist_ofWalk]
  simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_append,
    List.map_cons, List.map_append, List.sum_cons, List.sum_append, sum_map_dist_reverse]
  ring

theorem feasibleTour_twoOptSwap {V : Type*} [Fintype V] (inst : OIGInstance V) {u₁ v₁ u₂ v₂ : V}
    (h1 : (⊤ : SimpleGraph V).Adj u₁ v₁) (p : (⊤ : SimpleGraph V).Walk v₁ u₂)
    (h2 : (⊤ : SimpleGraph V).Adj u₂ v₂) (q : (⊤ : SimpleGraph V).Walk v₂ u₁)
    (hc : (SimpleGraph.Walk.cons h1 (p.append (SimpleGraph.Walk.cons h2 q))).IsCycle)
    (hγ : inst.FeasibleTour (SimpleGraph.SimpleCycle.ofWalk
      (SimpleGraph.Walk.cons h1 (p.append (SimpleGraph.Walk.cons h2 q))) hc))
    (hle : inst.dist s(u₁, u₂) + inst.dist s(v₁, v₂) ≤
      inst.dist s(u₁, v₁) + inst.dist s(u₂, v₂)) :
    inst.FeasibleTour (twoOptSwap h1 p h2 q hc) := by
  classical
  refine ⟨by rw [tourVertSet_twoOptSwap]; exact hγ.1, ?_⟩
  have hdelta := tourDist_twoOptSwap inst h1 p h2 q hc; linarith [hγ.2]

theorem tourProfit_twoOptSwap {V : Type*} [Fintype V] (inst : OIGInstance V) (z : V → ℝ)
    {u₁ v₁ u₂ v₂ : V}
    (h1 : (⊤ : SimpleGraph V).Adj u₁ v₁) (p : (⊤ : SimpleGraph V).Walk v₁ u₂)
    (h2 : (⊤ : SimpleGraph V).Adj u₂ v₂) (q : (⊤ : SimpleGraph V).Walk v₂ u₁)
    (hc : (SimpleGraph.Walk.cons h1 (p.append (SimpleGraph.Walk.cons h2 q))).IsCycle) :
    inst.tourProfit z (twoOptSwap h1 p h2 q hc) =
      inst.tourProfit z (SimpleGraph.SimpleCycle.ofWalk
        (SimpleGraph.Walk.cons h1 (p.append (SimpleGraph.Walk.cons h2 q))) hc) := by
  classical
  rw [inst.tourProfit_def, inst.tourProfit_def, tourVertSet_twoOptSwap]

private lemma exists_append_cons_of_mem_edges {V : Type*} {G : SimpleGraph V} {x y : V}
    (r : G.Walk x y) {e : Sym2 V} (he : e ∈ r.edges) :
    ∃ (a b : V) (p : G.Walk x a) (h : G.Adj a b) (q : G.Walk b y),
      e = s(a, b) ∧ r = p.append (SimpleGraph.Walk.cons h q) := by
  induction r with
  | nil => simp at he
  | @cons u v w h' r' ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨u, v, SimpleGraph.Walk.nil, h', r', rfl, rfl⟩
    · obtain ⟨a, b, p, h, q, heq, rfl⟩ := ih he'
      exact ⟨a, b, SimpleGraph.Walk.cons h' p, h, q, heq, rfl⟩

/-- Any two distinct edges `e₁ ≠ e₂` of a simple cycle `γ` admit a closed-walk decomposition
`u₁ → v₁ →*(p) u₂ → v₂ →*(q) u₁` witnessing `e₁ = s(u₁, v₁)` and `e₂ = s(u₂, v₂)`. -/
theorem exists_twoOptDecomp {V : Type*} {G : SimpleGraph V} (γ : SimpleGraph.SimpleCycle G)
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ γ.edges) (he₂ : e₂ ∈ γ.edges) (hne : e₁ ≠ e₂) :
    ∃ (u₁ v₁ u₂ v₂ : V) (h1 : G.Adj u₁ v₁) (p : G.Walk v₁ u₂)
      (h2 : G.Adj u₂ v₂) (q : G.Walk v₂ u₁)
      (hc : (SimpleGraph.Walk.cons h1 (p.append (SimpleGraph.Walk.cons h2 q))).IsCycle),
      e₁ = s(u₁, v₁) ∧ e₂ = s(u₂, v₂) ∧
        γ = SimpleGraph.SimpleCycle.ofWalk
          (SimpleGraph.Walk.cons h1 (p.append (SimpleGraph.Walk.cons h2 q))) hc := by
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    obtain ⟨h1, r, hc, hγ⟩ := exists_oriented_walk_edge γ u₁ v₁ he₁
    have he₂_r : e₂ ∈ r.edges := by
      rw [hγ, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, SimpleGraph.Walk.edges_cons,
        List.mem_cons] at he₂
      exact he₂.resolve_left fun heq ↦ hne heq.symm
    obtain ⟨u₂, v₂, p, h2, q, he₂_eq, rfl⟩ := exists_append_cons_of_mem_edges r he₂_r
    exact ⟨u₁, v₁, u₂, v₂, h1, p, h2, q, hc, rfl, he₂_eq, hγ⟩

end LocalSearch

/-! ### Heuristic follower separation (Algorithm 1: `FindHeuristicFolSoln`) -/

section AlgorithmOne

/-- Concrete local-search move applied to a follower tour during heuristic separation and
objective estimation: shortcutting an interdicted vertex, applying a `2-Opt` edge swap, or
inserting a non-visited vertex along a tour edge. -/
inductive FolImprovementOp (V : Type*)
  /-- Shortcut vertex `i` out of the tour when `zBar i = 1`, `i ≠ depot`, `4 ≤ γ.length`, and
  shortcutting does not increase tour length. -/
  | shortcut (i : V)
  /-- Apply a `2-Opt` swap on edge pair `(u₁, v₁)` and `(u₂, v₂)` when non-length-increasing. -/
  | twoOpt (u₁ v₁ u₂ v₂ : V)
  /-- Insert unvisited vertex `w` along tour edge `s(a, b)` when distance budget holds. -/
  | insert (a b w : V)
  deriving DecidableEq

/-- Single-vertex shortcut repair step of `FindHeuristicFolSoln`: if `i ≠ inst.depot`,
`zBar i = 1`, `4 ≤ γ.length`, `i ∈ tourVertSet γ`, and shortcutting `i` along its two cycle
neighbors `a ≠ b` does not increase tour length, return `shortcutVertex`; else leave `γ` unchanged.
-/
@[expose] noncomputable def heuristicRepairStep {V : Type*} [Fintype V] (inst : OIGInstance V)
    (zBar : V → ℝ) (i : V) (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    SimpleGraph.SimpleCycle (⊤ : SimpleGraph V) := by
  classical
  exact if hcond : i ≠ inst.depot ∧ zBar i = 1 ∧ 4 ≤ γ.length ∧ i ∈ tourVertSet γ then
    let hex := exists_two_neighbors_in_cycle γ hcond.2.2.2
    let a := Classical.choose hex
    let b := Classical.choose (Classical.choose_spec hex)
    let hspec := Classical.choose_spec (Classical.choose_spec hex)
    if hlen : inst.dist s(a, b) ≤ inst.dist s(a, i) + inst.dist s(i, b) then
      shortcutVertex γ hcond.2.2.1 i a b hspec.1 hspec.2.2.2.1 hspec.2.2.2.2
    else γ
  else γ

theorem heuristicRepairStep_feasibleTour {V : Type*} [Fintype V] (inst : OIGInstance V)
    (zBar : V → ℝ) (i : V) {γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)}
    (hγ : inst.FeasibleTour γ) : inst.FeasibleTour (heuristicRepairStep inst zBar i γ) := by
  classical dsimp only [heuristicRepairStep]; split_ifs with hcond hlen
  · exact feasibleTour_shortcutVertex inst hγ hcond.2.2.1 hcond.1 _ _ _ hlen
  · exact hγ
  · exact hγ

theorem heuristicRepairStep_tourProfit {V : Type*} [Fintype V] (inst : OIGInstance V)
    (zBar : V → ℝ) (i : V) (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    inst.tourProfit zBar (heuristicRepairStep inst zBar i γ) = inst.tourProfit zBar γ := by
  classical dsimp only [heuristicRepairStep]; split_ifs with hcond hlen
  · exact tourProfit_shortcutVertex_of_eq_one inst γ hcond.2.2.1 hcond.2.1 _ _ _
  · rfl
  · rfl

theorem heuristicRepairStep_tourDist_le {V : Type*} [Fintype V] (inst : OIGInstance V)
    (zBar : V → ℝ) (i : V) (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    inst.tourDist (heuristicRepairStep inst zBar i γ) ≤ inst.tourDist γ := by
  classical dsimp only [heuristicRepairStep]; split_ifs with hcond hlen
  · let hex := exists_two_neighbors_in_cycle γ hcond.2.2.2
    let a := Classical.choose hex; let b := Classical.choose (Classical.choose_spec hex)
    let hspec := Classical.choose_spec (Classical.choose_spec hex)
    have hdelta := tourDist_shortcutVertex inst γ hcond.2.2.1 i a b
      hspec.1 hspec.2.2.2.1 hspec.2.2.2.2
    have hlen' : inst.dist s(a, b) ≤ inst.dist s(a, i) + inst.dist s(i, b) := hlen; linarith
  · exact le_rfl
  · exact le_rfl

/-- Iterated shortcut repair pass over a candidate vertex sequence `order`. -/
@[expose] noncomputable def heuristicRepairTour {V : Type*} [Fintype V] (inst : OIGInstance V)
    (zBar : V → ℝ) (order : List V) (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    SimpleGraph.SimpleCycle (⊤ : SimpleGraph V) :=
  order.foldl (fun c i ↦ heuristicRepairStep inst zBar i c) γ

theorem heuristicRepairTour_feasibleTour {V : Type*} [Fintype V] (inst : OIGInstance V)
    (zBar : V → ℝ) (order : List V) {γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)}
    (hγ : inst.FeasibleTour γ) :
    inst.FeasibleTour (heuristicRepairTour inst zBar order γ) := by
  induction order generalizing γ with
  | nil => exact hγ
  | cons i _ ih => exact ih (heuristicRepairStep_feasibleTour inst zBar i hγ)

theorem heuristicRepairTour_tourProfit {V : Type*} [Fintype V] (inst : OIGInstance V)
    (zBar : V → ℝ) (order : List V) (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    inst.tourProfit zBar (heuristicRepairTour inst zBar order γ) = inst.tourProfit zBar γ := by
  induction order generalizing γ with
  | nil => rfl
  | cons i _ ih =>
    simpa [heuristicRepairTour] using
      (ih (heuristicRepairStep inst zBar i γ)).trans (heuristicRepairStep_tourProfit inst zBar i γ)

theorem heuristicRepairTour_tourDist_le {V : Type*} [Fintype V] (inst : OIGInstance V)
    (zBar : V → ℝ) (order : List V) (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    inst.tourDist (heuristicRepairTour inst zBar order γ) ≤ inst.tourDist γ := by
  induction order generalizing γ with
  | nil => exact le_rfl
  | cons i _ ih =>
    exact (ih (heuristicRepairStep inst zBar i γ)).trans
      (heuristicRepairStep_tourDist_le inst zBar i γ)

/-- Apply one concrete `FolImprovementOp` to a tour `γ`, preserving `FeasibleTour`. -/
@[expose] noncomputable def applyFolOp {V : Type*} [Fintype V] (inst : OIGInstance V)
    (zBar : V → ℝ) (op : FolImprovementOp V) (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    SimpleGraph.SimpleCycle (⊤ : SimpleGraph V) := by
  classical exact match op with
  | .shortcut i => heuristicRepairStep inst zBar i γ
  | .twoOpt u₁ v₁ u₂ v₂ =>
    if h : ∃ (h1 : (⊤ : SimpleGraph V).Adj u₁ v₁) (p : (⊤ : SimpleGraph V).Walk v₁ u₂)
        (h2 : (⊤ : SimpleGraph V).Adj u₂ v₂) (q : (⊤ : SimpleGraph V).Walk v₂ u₁)
        (hc : (SimpleGraph.Walk.cons h1 (p.append (SimpleGraph.Walk.cons h2 q))).IsCycle),
        γ = SimpleGraph.SimpleCycle.ofWalk
          (SimpleGraph.Walk.cons h1 (p.append (SimpleGraph.Walk.cons h2 q))) hc ∧
          inst.dist s(u₁, u₂) + inst.dist s(v₁, v₂) ≤
            inst.dist s(u₁, v₁) + inst.dist s(u₂, v₂) then
      let s1 := Classical.choose_spec h; let s2 := Classical.choose_spec s1
      let s3 := Classical.choose_spec s2
      twoOptSwap (Classical.choose h) (Classical.choose s1) (Classical.choose s2)
        (Classical.choose s3) (Classical.choose (Classical.choose_spec s3))
    else γ
  | .insert a b w =>
    if h : s(a, b) ∈ γ.edges ∧ w ∉ tourVertSet γ then
      let γ' := insertVertex γ h.1 w h.2
      if inst.tourDist γ' ≤ inst.distBudget then γ' else γ
    else γ

theorem applyFolOp_feasibleTour {V : Type*} [Fintype V] (inst : OIGInstance V) (zBar : V → ℝ)
    (op : FolImprovementOp V) {γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)}
    (hγ : inst.FeasibleTour γ) : inst.FeasibleTour (applyFolOp inst zBar op γ) := by
  classical cases op with
  | shortcut i => exact heuristicRepairStep_feasibleTour inst zBar i hγ
  | twoOpt _ _ _ _ =>
    dsimp only [applyFolOp]; split_ifs with h
    · have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec h))))
      exact feasibleTour_twoOptSwap inst _ _ _ _ _ (hs.1 ▸ hγ) hs.2
    · exact hγ
  | insert _ _ _ =>
    dsimp only [applyFolOp]; split_ifs with h hle
    · exact feasibleTour_insertVertex inst hγ h.1 _ h.2 hle
    · exact hγ
    · exact hγ

lemma foldl_applyFolOp_feasibleTour {V : Type*} [Fintype V] (inst : OIGInstance V)
    (zBar : V → ℝ) (ops : List (FolImprovementOp V))
    {γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} (hγ : inst.FeasibleTour γ) :
    inst.FeasibleTour (ops.foldl (fun c op ↦ applyFolOp inst zBar op c) γ) := by
  induction ops generalizing γ with
  | nil => exact hγ
  | cons op _ ih => exact ih (applyFolOp_feasibleTour inst zBar op hγ)

/-- Bounded local-search improvement `while` loop (`π'' < π' ≤ tBar`) of `FindHeuristicFolSoln`.
-/
@[expose] noncomputable def runImproveWhile {V : Type*} [Fintype V] (inst : OIGInstance V)
    (zBar : V → ℝ) (obj : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V) → ℝ) (tBar : ℝ)
    (c : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) (πPrev : ℝ) :
    List (List (FolImprovementOp V)) → SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)
  | [] => c
  | ops :: rest =>
    let πCur := obj c
    if πPrev < πCur ∧ πCur ≤ tBar then
      runImproveWhile inst zBar obj tBar
        (ops.foldl (fun γ op ↦ applyFolOp inst zBar op γ) c) πCur rest
    else c

theorem runImproveWhile_feasibleTour {V : Type*} [Fintype V] (inst : OIGInstance V)
    (zBar : V → ℝ) (obj : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V) → ℝ) (tBar : ℝ)
    {c : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} (hc : inst.FeasibleTour c) (πPrev : ℝ)
    (rounds : List (List (FolImprovementOp V))) :
    inst.FeasibleTour (runImproveWhile inst zBar obj tBar c πPrev rounds) := by
  induction rounds generalizing c πPrev with
  | nil => exact hc
  | cons ops _ ih =>
    dsimp only [runImproveWhile]; split_ifs
    · exact ih (foldl_applyFolOp_feasibleTour inst zBar ops hc) _
    · exact hc

/-- Repaired `FindHeuristicFolSoln`: searches `pool`, applies shortcut repair
`heuristicRepairTour` and local-search improvement rounds `rounds` using the true follower
profit `inst.tourProfit zBar`, and returns a feasible follower tour with profit `> tBar`. -/
@[expose] noncomputable def findHeuristicFolSoln {V : Type*} [Fintype V] (inst : OIGInstance V)
    (tBar : ℝ) (zBar : V → ℝ) (pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)))
    (repairOrder : List V) (rounds : List (List (FolImprovementOp V))) :
    Option (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :=
  pool.findSome? fun c ↦
    let cFinal := runImproveWhile inst zBar (inst.tourProfit zBar) tBar
      (heuristicRepairTour inst zBar repairOrder c) 0 rounds
    if tBar < inst.tourProfit zBar cFinal then some cFinal else none

/-- Raw follower tour prize sum $\sum_{i \in V_\gamma} p_i$ (ignoring interdiction), matching the
unmasked prize initialization of `FindHeuristicFolSoln`. -/
@[expose] noncomputable def rawTourPrize {V : Type*} [Fintype V]
    (inst : OIGInstance V) (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) : ℝ := by
  classical exact ∑ i ∈ tourVertSet γ, inst.prize i

/-- Literal `FindHeuristicFolSoln` using the unmasked raw prize sum `rawTourPrize inst` in place
of `inst.tourProfit zBar`. -/
@[expose] noncomputable def findHeuristicFolSolnRaw {V : Type*} [Fintype V] (inst : OIGInstance V)
    (tBar : ℝ) (zBar : V → ℝ) (pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)))
    (repairOrder : List V) (rounds : List (List (FolImprovementOp V))) :
    Option (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :=
  pool.findSome? fun c ↦
    let cFinal := runImproveWhile inst zBar (rawTourPrize inst) tBar
      (heuristicRepairTour inst zBar repairOrder c) 0 rounds
    if tBar < rawTourPrize inst cFinal then some cFinal else none

private lemma findSome?_eq_some_iff {α β : Type*} {l : List α} {f : α → Option β} {b : β}
    (h : l.findSome? f = some b) : ∃ a ∈ l, f a = some b := by
  induction l with
  | nil => simp at h
  | cons x _ ih =>
    dsimp [List.findSome?] at h
    cases hx : f x with
    | none => rw [hx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩
    | some _ => rw [hx] at h; cases h; exact ⟨x, List.mem_cons_self .., hx⟩

/-- Every tour returned by `findHeuristicFolSoln` from a feasible pool is a feasible tour. -/
theorem findHeuristicFolSoln_feasibleTour {V : Type*} [Fintype V] (inst : OIGInstance V)
    {tBar : ℝ} {zBar : V → ℝ} {pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    (hpool : ∀ c ∈ pool, inst.FeasibleTour c) {repairOrder : List V}
    {rounds : List (List (FolImprovementOp V))}
    {γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)}
    (hres : findHeuristicFolSoln inst tBar zBar pool repairOrder rounds = some γ) :
    inst.FeasibleTour γ := by
  obtain ⟨c, hc_mem, hc_eq⟩ := findSome?_eq_some_iff hres
  dsimp only at hc_eq; split_ifs at hc_eq; cases hc_eq
  exact runImproveWhile_feasibleTour inst zBar (inst.tourProfit zBar) tBar
    (heuristicRepairTour_feasibleTour inst zBar repairOrder (hpool c hc_mem)) 0 rounds

/-- Every tour returned by `findHeuristicFolSoln` from a feasible pool witnesses a violated
interdiction cut (`tBar < inst.tourProfit zBar γ ∧ ¬ inst.SatisfiesICUT tBar zBar`). -/
theorem findHeuristicFolSoln_violates_icut {V : Type*} [Fintype V] (inst : OIGInstance V)
    {tBar : ℝ} {zBar : V → ℝ} {pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    (hpool : ∀ c ∈ pool, inst.FeasibleTour c) {repairOrder : List V}
    {rounds : List (List (FolImprovementOp V))}
    {γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)}
    (hres : findHeuristicFolSoln inst tBar zBar pool repairOrder rounds = some γ) :
    tBar < inst.tourProfit zBar γ ∧ ¬ inst.SatisfiesICUT tBar zBar := by
  have hfeas := findHeuristicFolSoln_feasibleTour inst hpool hres
  obtain ⟨c, _, hc_eq⟩ := findSome?_eq_some_iff hres
  dsimp only at hc_eq; split_ifs at hc_eq with hlt; cases hc_eq
  exact ⟨hlt, (inst.not_satisfiesICUT_of_feasibleTour_of_lt hfeas hlt).2⟩

/-- Every tour returned by `findHeuristicFolSolnRaw` from a feasible pool is a feasible tour. -/
theorem findHeuristicFolSolnRaw_feasibleTour {V : Type*} [Fintype V] (inst : OIGInstance V)
    {tBar : ℝ} {zBar : V → ℝ} {pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    (hpool : ∀ c ∈ pool, inst.FeasibleTour c) {repairOrder : List V}
    {rounds : List (List (FolImprovementOp V))}
    {γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)}
    (hres : findHeuristicFolSolnRaw inst tBar zBar pool repairOrder rounds = some γ) :
    inst.FeasibleTour γ := by
  obtain ⟨c, hc_mem, hc_eq⟩ := findSome?_eq_some_iff hres
  dsimp only at hc_eq; split_ifs at hc_eq; cases hc_eq
  exact runImproveWhile_feasibleTour inst zBar (rawTourPrize inst) tBar
    (heuristicRepairTour_feasibleTour inst zBar repairOrder (hpool c hc_mem)) 0 rounds

end AlgorithmOne

/-! ### Follower preprocessing (Algorithm 2: `FollowerPreprocessing`) -/

section AlgorithmTwo

/-- Candidate shortcut-improving neighbor pairs `W_i = {(a, b) | a ≠ b, a ≠ i, b ≠ i,
d_{ai} + d_{ib} < d_{ab}}` for an interdicted vertex `i` in `FollowerPreprocessing`. -/
@[expose] noncomputable def alg2WSet {V : Type*} [Fintype V]
    (inst : OIGInstance V) (i : V) : Finset (V × V) := by
  classical
  exact (Finset.univ : Finset (V × V)).filter fun p ↦
    p.1 ≠ p.2 ∧ p.1 ≠ i ∧ p.2 ≠ i ∧
      inst.dist s(p.1, i) + inst.dist s(i, p.2) < inst.dist s(p.1, p.2)

lemma alg2WSet_def {V : Type*} [Fintype V] (inst : OIGInstance V) (i : V) :
    alg2WSet inst i = by
      classical
      exact (Finset.univ : Finset (V × V)).filter fun p ↦
        p.1 ≠ p.2 ∧ p.1 ≠ i ∧ p.2 ≠ i ∧
          inst.dist s(p.1, i) + inst.dist s(i, p.2) < inst.dist s(p.1, p.2) := rfl

@[grind =]
lemma mem_alg2WSet_iff {V : Type*} [Fintype V] (inst : OIGInstance V) (i : V) (p : V × V) :
    p ∈ alg2WSet inst i ↔ p.1 ≠ p.2 ∧ p.1 ≠ i ∧ p.2 ≠ i ∧
      inst.dist s(p.1, i) + inst.dist s(i, p.2) < inst.dist s(p.1, p.2) := by
  classical simp [alg2WSet_def inst i]

/-- Literal `FollowerPreprocessing` disjunction specification (interpreting the fixed-vertex bound
$x_i \le 0$ as $y_i \le 0$ per the text): omits both the depot exemption (`i ≠ inst.depot`) and
the 3-cycle exception (`∑ v, y v ≤ 3`). -/
@[expose] def PreprocOriginalSpec {V : Type*} [Fintype V]
    (inst : OIGInstance V) (zBar : V → ℝ) (x : Sym2 V → ℝ) (y : V → ℝ) : Prop :=
  ∀ i : V, zBar i = 1 → (alg2WSet inst i = ∅ → y i ≤ 0) ∧
    (alg2WSet inst i ≠ ∅ → y i = 0 ∨ ∃ p ∈ alg2WSet inst i, 2 ≤ x s(p.1, i) + x s(i, p.2))

lemma preprocOriginalSpec_def {V : Type*} [Fintype V] (inst : OIGInstance V) (zBar : V → ℝ)
    (x : Sym2 V → ℝ) (y : V → ℝ) : PreprocOriginalSpec inst zBar x y =
      (∀ i : V, zBar i = 1 → (alg2WSet inst i = ∅ → y i ≤ 0) ∧
        (alg2WSet inst i ≠ ∅ →
          y i = 0 ∨ ∃ p ∈ alg2WSet inst i, 2 ≤ x s(p.1, i) + x s(i, p.2))) := rfl

@[grind =]
lemma preprocOriginalSpec_iff {V : Type*} [Fintype V] (inst : OIGInstance V) (zBar : V → ℝ)
    (x : Sym2 V → ℝ) (y : V → ℝ) : PreprocOriginalSpec inst zBar x y ↔
      ∀ i : V, zBar i = 1 → (alg2WSet inst i = ∅ → y i ≤ 0) ∧
        (alg2WSet inst i ≠ ∅ →
          y i = 0 ∨ ∃ p ∈ alg2WSet inst i, 2 ≤ x s(p.1, i) + x s(i, p.2)) :=
  Iff.of_eq (preprocOriginalSpec_def inst zBar x y)

/-- Repaired `FollowerPreprocessing` disjunction specification: for every non-depot vertex
`i ≠ inst.depot` with `zBar i = 1`, either `y i = 0` (`i` is unvisited), or the tour is a
3-cycle (`∑ v, y v ≤ 3`, so shortcutting `i` cannot produce a valid simple cycle), or `i` lies
between a strictly distance-improving pair `p ∈ alg2WSet inst i`. -/
@[expose] def PreprocRepairedSpec {V : Type*} [Fintype V]
    (inst : OIGInstance V) (zBar : V → ℝ) (x : Sym2 V → ℝ) (y : V → ℝ) : Prop :=
  ∀ i : V, i ≠ inst.depot → zBar i = 1 →
    y i = 0 ∨ (∑ v : V, y v ≤ 3) ∨ ∃ p ∈ alg2WSet inst i, x s(p.1, i) = 1 ∧ x s(i, p.2) = 1

lemma preprocRepairedSpec_def {V : Type*} [Fintype V] (inst : OIGInstance V) (zBar : V → ℝ)
    (x : Sym2 V → ℝ) (y : V → ℝ) : PreprocRepairedSpec inst zBar x y =
      (∀ i : V, i ≠ inst.depot → zBar i = 1 → y i = 0 ∨ (∑ v : V, y v ≤ 3) ∨
        ∃ p ∈ alg2WSet inst i, x s(p.1, i) = 1 ∧ x s(i, p.2) = 1) := rfl

@[grind =]
lemma preprocRepairedSpec_iff {V : Type*} [Fintype V] (inst : OIGInstance V) (zBar : V → ℝ)
    (x : Sym2 V → ℝ) (y : V → ℝ) : PreprocRepairedSpec inst zBar x y ↔
      ∀ i : V, i ≠ inst.depot → zBar i = 1 → y i = 0 ∨ (∑ v : V, y v ≤ 3) ∨
        ∃ p ∈ alg2WSet inst i, x s(p.1, i) = 1 ∧ x s(i, p.2) = 1 :=
  Iff.of_eq (preprocRepairedSpec_def inst zBar x y)

/-- MILP binary-selector linearization equivalence for `PreprocRepairedSpec`: for binary `(x, y)`,
`PreprocRepairedSpec` holds iff for each non-depot vertex `i` with `zBar i = 1`, binary selector
variables `b0`, `bTri`, `bW` summing to `1` satisfy the repaired `FollowerPreprocessing`
linear constraints. -/
theorem preprocRepairedSpec_iff_exists_binarySelectors {V : Type*} [Fintype V]
    (inst : OIGInstance V) (zBar : V → ℝ) {x : Sym2 V → ℝ} {y : V → ℝ}
    (hx : Optimization.IsBinaryVec x) (hy : Optimization.IsBinaryVec y) :
    PreprocRepairedSpec inst zBar x y ↔
      ∀ i : V, i ≠ inst.depot → zBar i = 1 →
        ∃ (b0 bTri : ℝ) (bW : V × V → ℝ),
          Optimization.IsBinary b0 ∧ Optimization.IsBinary bTri ∧
            (∀ p ∈ alg2WSet inst i, Optimization.IsBinary (bW p)) ∧
            b0 + bTri + ∑ p ∈ alg2WSet inst i, bW p = 1 ∧ y i ≤ 1 - b0 ∧
            ∑ v : V, y v ≤ 3 + ((Fintype.card V : ℝ) - 3) * (1 - bTri) ∧
            ∀ p ∈ alg2WSet inst i, 2 * bW p ≤ x s(p.1, i) + x s(i, p.2) := by
  classical
  constructor
  · intro hspec i hi_dep hzi
    have hy_le_card : ∑ v : V, y v ≤ (Fintype.card V : ℝ) :=
      (Finset.sum_le_sum fun v _ ↦ (hy v).le_one).trans_eq (by simp)
    rcases hspec i hi_dep hzi with hy0 | htri | ⟨p₀, hp₀, hx1, hx2⟩
    · refine ⟨1, 0, fun _ ↦ 0, Or.inr rfl, Or.inl rfl, fun _ _ ↦ Or.inl rfl, by simp,
        by linarith, by linarith, fun p _ ↦ by
          linarith [(hx s(p.1, i)).nonneg, (hx s(i, p.2)).nonneg]⟩
    · refine ⟨0, 1, fun _ ↦ 0, Or.inl rfl, Or.inr rfl, fun _ _ ↦ Or.inl rfl, by simp,
        by linarith [(hy i).le_one], by linarith, fun p _ ↦ by
          linarith [(hx s(p.1, i)).nonneg, (hx s(i, p.2)).nonneg]⟩
    · refine ⟨0, 0, fun p ↦ if p = p₀ then 1 else 0, Or.inl rfl, Or.inl rfl,
        fun p _ ↦ Optimization.isBinary_ite (p = p₀), by simp [hp₀],
        by linarith [(hy i).le_one], by linarith, fun p _ ↦ ?_⟩
      dsimp only; split_ifs with hp
      · subst hp; linarith
      · linarith [(hx s(p.1, i)).nonneg, (hx s(i, p.2)).nonneg]
  · intro hbin i hi_dep hzi
    obtain ⟨b0, bTri, bW, hb0, hbTri, hbW, hsum1, hy_bd, htri_bd, hw_bd⟩ := hbin i hi_dep hzi
    rcases hb0 with rfl | rfl
    · rcases hbTri with rfl | rfl
      · right; right; have hsumW : ∑ p ∈ alg2WSet inst i, bW p = 1 := by linarith
        by_contra hnone
        have hall0 : ∀ p ∈ alg2WSet inst i, bW p = 0 := fun p hp ↦
          (hbW p hp).eq_zero_of_ne_one fun hp1 ↦ by
            have hle := hw_bd p hp; rw [hp1, mul_one] at hle
            exact hnone ⟨p, hp, by linarith [(hx s(p.1, i)).le_one, (hx s(i, p.2)).le_one],
              by linarith [(hx s(p.1, i)).le_one, (hx s(i, p.2)).le_one]⟩
        linarith [Finset.sum_eq_zero hall0]
      · right; left; linarith
    · left; exact le_antisymm (by linarith) (hy i).nonneg

private lemma sum_tourVertInd_eq_length {V : Type*} [Fintype V]
    (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    ∑ v : V, tourVertInd γ v = (γ.length : ℝ) := by
  classical
  have hsum : ∑ v : V, tourVertInd γ v = ∑ v ∈ tourVertSet γ, (1 : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ (tourVertSet γ)) fun v _ hv ↦
      tourVertInd_of_notMem hv]
    exact Finset.sum_congr rfl fun v hv ↦ tourVertInd_of_mem hv
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, card_tourVertSet_eq_length]

/-- Main Repaired Soundness Theorem for `FollowerPreprocessing`: whenever a feasible follower
tour exists, some optimal `(SEP)` tour `γStar` satisfies `PreprocRepairedSpec` (found by
picking a minimum-length optimal `(SEP)` tour so no non-depot interdicted vertex has a
non-length-increasing shortcut). -/
theorem exists_isOptimalSEP_preprocRepaired {V : Type*} [Fintype V] (inst : OIGInstance V)
    (hft : inst.feasibleTourFinset.Nonempty) (zBar : V → ℝ) :
    ∃ γStar : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V),
      inst.IsOptimalSEP zBar γStar ∧
        PreprocRepairedSpec inst zBar (tourEdgeInd γStar) (tourVertInd γStar) := by
  classical
  let optTours := inst.feasibleTourFinset.filter fun γ ↦ inst.tourProfit zBar γ = inst.valueFn zBar
  obtain ⟨γ₀, hγ₀_feas, hγ₀_prof⟩ := inst.exists_feasibleTour_tourProfit_eq_valueFn zBar hft
  obtain ⟨γStar, hγStar_mem, hmin⟩ := optTours.exists_min_image SimpleGraph.SimpleCycle.length
    ⟨γ₀, Finset.mem_filter.mpr ⟨(inst.mem_feasibleTourFinset_iff γ₀).mpr hγ₀_feas, hγ₀_prof⟩⟩
  rw [Finset.mem_filter, inst.mem_feasibleTourFinset_iff] at hγStar_mem
  refine ⟨γStar, (inst.isOptimalSEP_iff_tourProfit_eq_valueFn hft zBar γStar).mpr hγStar_mem,
    fun i hi_dep hzi ↦ ?_⟩
  by_cases hi_mem : i ∈ tourVertSet γStar
  · by_cases h4 : 4 ≤ γStar.length
    · obtain ⟨a, b, hab, hai_ne, hbi_ne, hai, hib⟩ := exists_two_neighbors_in_cycle γStar hi_mem
      by_cases hdist : inst.dist s(a, i) + inst.dist s(i, b) < inst.dist s(a, b)
      · exact Or.inr (Or.inr ⟨(a, b),
          (mem_alg2WSet_iff inst i (a, b)).mpr ⟨hab, hai_ne, hbi_ne, hdist⟩,
          tourEdgeInd_of_mem hai, tourEdgeInd_of_mem hib⟩)
      · exfalso
        let γ' := shortcutVertex γStar h4 i a b hab hai hib
        have hγ'_feas := feasibleTour_shortcutVertex inst hγStar_mem.1 h4 hi_dep hab hai hib
          (not_lt.mp hdist)
        have hγ'_prof : inst.tourProfit zBar γ' = inst.valueFn zBar := by
          rw [tourProfit_shortcutVertex_of_eq_one inst γStar h4 hzi hab hai hib, hγStar_mem.2]
        have hmin_le := hmin γ' (Finset.mem_filter.mpr
          ⟨(inst.mem_feasibleTourFinset_iff γ').mpr hγ'_feas, hγ'_prof⟩)
        rw [length_shortcutVertex] at hmin_le; omega
    · right; left; rw [sum_tourVertInd_eq_length]; exact_mod_cast (show γStar.length ≤ 3 by omega)
  · exact Or.inl (tourVertInd_of_notMem hi_mem)

/-- Variable-fixing corollary of `exists_isOptimalSEP_preprocRepaired`: if `i ≠ inst.depot` is
interdicted (`zBar i = 1`), admits no distance-improving shortcut pair (`alg2WSet inst i = ∅`),
and lies on no feasible 3-cycle, then some optimal `(SEP)` tour omits `i`. -/
theorem exists_isOptimalSEP_zero_of_no_threeCycle {V : Type*} [Fintype V] (inst : OIGInstance V)
    (hft : inst.feasibleTourFinset.Nonempty) (zBar : V → ℝ) {i : V} (hi_dep : i ≠ inst.depot)
    (hzi : zBar i = 1) (hW : alg2WSet inst i = ∅)
    (hno3 : ∀ γ, inst.FeasibleTour γ → i ∈ tourVertSet γ → 4 ≤ γ.length) :
    ∃ γStar : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V),
      inst.IsOptimalSEP zBar γStar ∧ tourVertInd γStar i = 0 := by
  obtain ⟨γStar, hopt, hspec⟩ := exists_isOptimalSEP_preprocRepaired inst hft zBar
  refine ⟨γStar, hopt, ?_⟩
  rcases hspec i hi_dep hzi with hy0 | htri | ⟨p, hp, _⟩
  · exact hy0
  · rw [sum_tourVertInd_eq_length] at htri
    have hlen3 : γStar.length ≤ 3 := by exact_mod_cast htri
    by_contra hne0
    have h4 := hno3 γStar hopt.1 (by by_contra hnot; exact hne0 (tourVertInd_of_notMem hnot))
    omega
  · rw [hW] at hp; exact (Finset.notMem_empty p hp).elim

end AlgorithmTwo

/-! ### Section 4.1 benchmark prize models and TSPLIB instance constructor -/
section SectionFourOnePrizes
/-- Unit benchmark prize assignment `p_i = 1` (denoted `u`). -/
@[expose] def unitPrize {V : Type*} : V → ℝ := fun _ ↦ 1
lemma unitPrize_pos {V : Type*} (v : V) : 0 < (unitPrize : V → ℝ) v := one_pos
/-- FST pseudorandom prize formula `p_i = 1 + (7141 * i + 73) % 100` (denoted `r`). -/
@[expose] def fstRandomPrize {n : ℕ} (i : Fin n) : ℝ := 1 + (((7141 * i.val + 73) % 100 : ℕ) : ℝ)
theorem fstRandomPrize_pos {n : ℕ} (i : Fin n) : 0 < fstRandomPrize i := by
  dsimp only [fstRandomPrize]; positivity
theorem fstRandomPrize_mem_Icc {n : ℕ} (i : Fin n) :
    fstRandomPrize i ∈ Set.Icc (1 : ℝ) 100 := by
  dsimp only [fstRandomPrize]; have hmod : (((7141 * i.val + 73) % 100 : ℕ) : ℝ) ≤ 99 := by
    exact_mod_cast Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) ((7141 * i.val + 73) % 100)], by linarith⟩

/-- Construct an `OIGInstance (Fin n)` from TSPLIB parameters: depot vertex, prize function,
edge distances, optimal TSP tour length `tspOptLen` (setting `distBudget := 0.5 * tspOptLen`), and
leader interdiction budget `leaderBudget` (e.g. `5` or `8`). -/
@[expose] noncomputable def tsplibOIGInstance {n : ℕ} (depot : Fin n)
    (prize : Fin n → ℝ) (hprize : ∀ v, 0 < prize v) (dist : Sym2 (Fin n) → ℝ)
    (tspOptLen : ℝ) (leaderBudget : ℝ) (hQ : 0 ≤ leaderBudget) : OIGInstance (Fin n) :=
  ⟨depot, prize, dist, leaderBudget, (1 / 2 : ℝ) * tspOptLen, hprize, hQ⟩

@[simp] lemma tsplibOIGInstance_distBudget {n : ℕ} (depot : Fin n) (prize : Fin n → ℝ)
    (hprize : ∀ v, 0 < prize v) (dist : Sym2 (Fin n) → ℝ)
    (tspOptLen : ℝ) (leaderBudget : ℝ) (hQ : 0 ≤ leaderBudget) :
    (tsplibOIGInstance depot prize hprize dist tspOptLen leaderBudget hQ).distBudget =
      (1 / 2 : ℝ) * tspOptLen := rfl
end SectionFourOnePrizes

end Papers.arxiv_2407_02959
