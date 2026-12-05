module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahar Diskin, Joshua Erde, Mihyun Kang,
   Michael Krivelevich, "Large Matchings and nearly Spanning, nearly Regular Subgraphs of Random
   Subgraphs", arXiv:2407.16458, https://arxiv.org/abs/2407.16458, DOI:
   https://doi.org/10.37236/14036. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedDifferences
public import PaperLib.Probability.Percolation.GraphPercolation
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2407_16458.Basic

import PaperLib.Combinatorics.ExtremalGraphTheory.RegularGirth
import PaperLib.Probability.Concentration.BernoulliBoundedDifferencesExt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.ZMod.Basic
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Formalization Notes Counterexamples (`arXiv:2407.16458`)

This module formalizes explicit genuine-carrier counterexamples to two statements in
Diskin–Erde–Kang–Krivelevich (`arXiv:2407.16458`), proved under standard Lean axioms:

1. **Counterexample to Lemma `\ref{l: azuma}` (`main.tex:105-110`)**:
   `azuma_lemma_counterexample` exhibits `m = 1`, `p = 1 / 10`, `K = 1`,
   `f ω = if ω 0 then 1 else 0`, and `t = 9 / 10`, showing that dropping the linear Bernstein
   denominator term `K * t / 3` violates the stated exponential tail bound.
   (`exists_azuma_lemma_counterexample` records the existential corollary via
   `exists_bernoulliBoundedDifferences_without_linear_term_fails`.)
2. **Counterexample to unbounded-order Theorem `\ref{th: general}` (`main.tex:253-255`)**:
   - `exists_balanced_orientation`: every finite even-degree simple graph admits an Eulerian
     balanced orientation with out-degree equal to half the degree at every vertex.
   - `cyclicLift`: the `M`-fold cyclic lift of a directed graph on `V₀ × ZMod M`, shown to
     preserve regularity (`cyclicLift_isRegularOfDegree`) and not decrease girth
     (`le_egirth_cyclicLift`), hence satisfying the backward-neighborhood condition
     (`card_backward_neighbors_le_one_of_le_egirth`) for arbitrarily large `d` and `ℓ`.
   - `empty_block_cascade`: for `M = 2 * m`, if any even block of lift edges is completely closed
     in bond percolation, no nonempty subgraph `S` can have minimum degree exceeding `d / 2`.
   - `general_theorem_counterexample`: combining these with `SimpleGraph.exists_erdos_sachs`
     yields, for every `d₀`, a `d`-regular graph with `d ≥ d₀`, `(log d)^5 / d ≤ 3 / 4`, and
     backward neighborhoods of size at most `1 ≤ log d`, whose percolated graph at `p = 3 / 4`
     fails to contain a `(3 / 4)`-spanning `(1 / 4)`-nearly regular subgraph with probability
     at least `99 / 100`.

## Main declarations

* `Papers.arxiv_2407_16458.azuma_lemma_counterexample`
* `Papers.arxiv_2407_16458.exists_azuma_lemma_counterexample`
* `Papers.arxiv_2407_16458.exists_balanced_orientation`
* `Papers.arxiv_2407_16458.cyclicLift`
* `Papers.arxiv_2407_16458.cyclicLift_isRegularOfDegree`
* `Papers.arxiv_2407_16458.le_egirth_cyclicLift`
* `Papers.arxiv_2407_16458.card_backward_neighbors_le_one_of_le_egirth`
* `Papers.arxiv_2407_16458.empty_block_cascade`
* `Papers.arxiv_2407_16458.general_theorem_counterexample`

## Source correspondence

* `main.tex` (`arXiv:2407.16458`):
  - Lemma  (lines 105–110): `azuma_lemma_counterexample`.
  - Theorem  (lines 253–255): `general_theorem_counterexample`.
-/

public section

namespace Papers.arxiv_2407_16458

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Papers.arxiv_2407_16458

/-! ### 1. Counterexample to Lemma `\ref{l: azuma}` (`main.tex:105-110`) -/

section AzumaCounterexample

/-- Explicit counterexample to Lemma `\ref{l: azuma}` (`main.tex:105-110`) without the linear
Bernstein denominator term `K * t / 3`: at `m = 1`, `p = 1 / 10`, `K = 1`,
`f ω = if ω 0 then 1 else 0`, and `t = 9 / 10`, `HasBoundedDifferences f (fun _ ↦ K)` holds yet
`2 * exp (-t^2 / (2 * K^2 * m * p)) < P[|f - E[f]| ≥ t]`. -/
theorem azuma_lemma_counterexample :
    let m : ℕ := 1
    let p : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
    let K : ℝ := 1
    let f : (Fin 1 → Bool) → ℝ := fun ω ↦ if ω 0 then 1 else 0
    let t : ℝ := 9 / 10
    0 ≤ t ∧ HasBoundedDifferences f (fun _ ↦ K) ∧
      2 * Real.exp (-t ^ 2 / (2 * K ^ 2 * (m : ℝ) * (p : ℝ))) <
        (bernoulliHomMeasure (Fin 1) p).real
          {ω | t ≤ |f ω - ∫ ω', f ω' ∂bernoulliHomMeasure (Fin 1) p|} := by
  dsimp only
  let p : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
  let f : (Fin 1 → Bool) → ℝ := fun ω ↦ if ω 0 then 1 else 0
  let t : ℝ := 9 / 10
  have hbd : HasBoundedDifferences f (fun _ ↦ (1 : ℝ)) := by
    rw [hasBoundedDifferences_iff]
    intro i x x' _
    cases h0 : x 0 <;> cases h0' : x' 0 <;> simp [f, h0, h0']
  have hint : ∫ ω', f ω' ∂bernoulliHomMeasure (Fin 1) p = 1 / 10 := by
    rw [bernoulliHomMeasure_def, integral_bernoulliProdMeasure_fintype, tsum_fintype]
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
      (fun b ↦ (if b then (p : ℝ) else 1 - (p : ℝ)) * (if b then 1 else 0))
      (fun ω ↦ by simp [f])]
    simp [p]
  have hev : {ω : Fin 1 → Bool | t ≤ |f ω - ∫ ω', f ω' ∂bernoulliHomMeasure (Fin 1) p|} =
      {fun _ ↦ true} := by
    rw [hint]
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      ext i
      fin_cases i
      by_cases h0 : ω 0
      · exact h0
      · simp [f, h0, t] at h
        norm_num at h
    · rintro rfl
      simp [f, t]
      norm_num
  have hmeas : (bernoulliHomMeasure (Fin 1) p).real
      {ω | t ≤ |f ω - ∫ ω', f ω' ∂bernoulliHomMeasure (Fin 1) p|} = 1 / 10 := by
    rw [hev, bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
    simp [p]
  have hexp :
      2 * Real.exp (-t ^ 2 / (2 * (1 : ℝ) ^ 2 * ((1 : ℕ) : ℝ) * (p : ℝ))) < 1 / 10 := by
    have hpow : -t ^ 2 / (2 * (1 : ℝ) ^ 2 * ((1 : ℕ) : ℝ) * (p : ℝ)) = -(81 / 20 : ℝ) := by
      simp [t, p]
      norm_num
    rw [hpow, Real.exp_neg]
    have h4 : (20 : ℝ) < Real.exp 4 := by
      have h1b : (5 / 2 : ℝ) < Real.exp 1 := by
        have ht := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at ht
        norm_num at ht
        linarith
      have hsq : (5 / 2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by gcongr
      have hexp4 : (Real.exp 1) ^ 4 = Real.exp 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
      linarith
    have h20 : (20 : ℝ) < Real.exp (81 / 20 : ℝ) :=
      h4.trans_le (Real.exp_le_exp.mpr (by norm_num))
    rw [mul_inv_lt_iff₀ (Real.exp_pos _)]
    linarith
  refine ⟨by norm_num, hbd, ?_⟩
  rw [hmeas]
  exact hexp

/-- Existential counterexample to Lemma `\ref{l: azuma}` (`main.tex:105-110`) derived directly
from `exists_bernoulliBoundedDifferences_without_linear_term_fails`. -/
theorem exists_azuma_lemma_counterexample :
    ∃ (m : ℕ) (p : unitInterval) (f : (Fin m → Bool) → ℝ) (K t : ℝ),
      0 ≤ t ∧ HasBoundedDifferences f (fun _ ↦ K) ∧
      2 * Real.exp (-t ^ 2 / (2 * K ^ 2 * (m : ℝ) * (p : ℝ))) <
        (bernoulliHomMeasure (Fin m) p).real
          {ω | t ≤ |f ω - ∫ ω', f ω' ∂bernoulliHomMeasure (Fin m) p|} := by
  obtain ⟨p, f, t, ht, hbd, hlt⟩ := exists_bernoulliBoundedDifferences_without_linear_term_fails
  exact ⟨1, p, f, 1, t, ht, hbd, by simpa using hlt⟩

end AzumaCounterexample

/-! ### 2. Balanced Eulerian Orientation of Finite Even-Degree Graphs -/

section BalancedOrientation

private lemma not_isAcyclic_of_even_degree_of_adj {V₀ : Type*} [Fintype V₀]
    (G₀ : SimpleGraph V₀) [DecidableRel G₀.Adj] (heven : ∀ v : V₀, Even (G₀.degree v))
    {u₀ v₀ : V₀} (huv : G₀.Adj u₀ v₀) : ¬ G₀.IsAcyclic := by
  classical
  intro hacyc
  let C := G₀.connectedComponentMk u₀
  have htree : C.toSimpleGraph.IsTree := hacyc.isTree_connectedComponent C
  have hnontriv : Nontrivial C :=
    ⟨⟨⟨u₀, rfl⟩, ⟨v₀, ConnectedComponent.sound huv.symm.reachable⟩,
      fun h ↦ huv.ne (congrArg Subtype.val h)⟩⟩
  have hfin : Finite C.toSimpleGraph.edgeSet := inferInstance
  have hloc : C.toSimpleGraph.LocallyFinite := inferInstance
  obtain ⟨x, _, _, hdeg1, _⟩ := htree.exists_ne_and_degree_eq_one
  have hdeg_eq : C.toSimpleGraph.degree x = G₀.degree x.1 := by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
    refine Fintype.card_congr
      { toFun := fun ⟨y, hy⟩ ↦ ⟨y.1, hy⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨⟨y, C.mem_supp_of_adj_mem_supp x.2 hy⟩, hy⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hev : Even 1 := hdeg1 ▸ hdeg_eq ▸ heven x.1
  exact Nat.not_even_one hev

private lemma walk_darts_map_fst {V₀ : Type*} {G₀ : SimpleGraph V₀} :
    ∀ {u v : V₀} (p : G₀.Walk u v), p.darts.map (fun d ↦ d.fst) = p.support.dropLast
  | _, _, .nil => rfl
  | u, _, .cons _ q => by
    simp only [Walk.darts_cons, List.map_cons, Walk.support_cons,
      List.dropLast_cons_of_ne_nil q.support_ne_nil]
    exact congrArg (u :: ·) (walk_darts_map_fst q)

private lemma mem_support_dropLast_of_isCycle {V₀ : Type*} {G₀ : SimpleGraph V₀} {a v : V₀}
    {c : G₀.Walk a a} (hc : c.IsCycle) (hv : v ∈ c.support) : v ∈ c.support.dropLast := by
  rw [← c.tail_support_perm_dropLast_support.mem_iff]
  rw [← List.cons_head_tail c.support_ne_nil] at hv
  rcases List.mem_cons.mp hv with rfl | hv'
  · rw [c.head_support]
    exact c.end_mem_tail_support hc.not_nil
  · exact hv'

private lemma cycle_incident_filter_card {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj] {a : V₀} {c : G₀.Walk a a} (hc : c.IsCycle)
    {v : V₀} (hv : v ∈ c.support) :
    ((G₀.neighborFinset v).filter fun w ↦ s(v, w) ∈ c.edges).card = 2 := by
  let c' := c.rotate v hv
  have hc' : c'.IsCycle := hc.rotate hv
  have hfilt : (G₀.neighborFinset v).filter (fun w ↦ s(v, w) ∈ c.edges) =
      {c'.snd, c'.penultimate} := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, hmem⟩
      rw [← (c.rotate_edges v hv).mem_iff] at hmem
      exact hc'.isPath_tail.eq_snd_or_eq_penultimate_of_end_mem_edges hmem
    · rintro (rfl | rfl)
      · refine ⟨c'.adj_snd hc'.not_nil, ?_⟩
        rw [← (c.rotate_edges v hv).mem_iff]
        exact c'.mk_start_snd_mem_edges hc'.not_nil
      · refine ⟨(c'.adj_penultimate hc'.not_nil).symm, ?_⟩
        have hrev : s(v, c'.reverse.snd) ∈ c'.reverse.edges :=
          c'.reverse.mk_start_snd_mem_edges (by simp [hc'.not_nil])
        rw [Walk.edges_reverse, List.mem_reverse, Walk.snd_reverse,
          (c.rotate_edges v hv).mem_iff] at hrev
        exact hrev
  rw [hfilt, Finset.card_pair hc'.snd_ne_penultimate]

private lemma exists_balanced_orientation_aux {V₀ : Type*} [Fintype V₀] (n : ℕ) :
    ∀ (G₀ : SimpleGraph V₀) [DecidableRel G₀.Adj],
      G₀.edgeFinset.card = n → (∀ v : V₀, Even (G₀.degree v)) →
      ∃ (dir : V₀ → V₀ → Prop) (_ : DecidableRel dir),
        (∀ u v, dir u v → G₀.Adj u v) ∧
        (∀ u v, G₀.Adj u v → (dir u v ∧ ¬ dir v u) ∨ (dir v u ∧ ¬ dir u v)) ∧
        (∀ v, 2 * (Finset.univ.filter fun w ↦ dir v w).card = G₀.degree v) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G₀ hdec hn heven
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hbot : G₀.edgeFinset = ∅ := Finset.card_eq_zero.mp hn
      refine ⟨fun _ _ ↦ False, inferInstance, fun _ _ h ↦ h.elim, fun u v huv ↦ ?_, fun v ↦ ?_⟩
      · exfalso
        have hmem : s(u, v) ∈ G₀.edgeFinset := G₀.mem_edgeFinset.mpr huv
        rw [hbot] at hmem
        simp at hmem
      · have hdeg0 : G₀.degree v = 0 := by
          rw [← G₀.card_neighborFinset_eq_degree, Finset.card_eq_zero]
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
          intro hadj
          have hmem : s(v, w) ∈ G₀.edgeFinset := G₀.mem_edgeFinset.mpr hadj
          rw [hbot] at hmem
          simp at hmem
        simp [hdeg0]
    · have hne : G₀.edgeFinset.Nonempty := Finset.card_pos.mp (hn ▸ hn_pos)
      obtain ⟨e, he⟩ := hne
      induction e using Sym2.ind with | _ u₀ v₀ =>
      have huv₀ : G₀.Adj u₀ v₀ := G₀.mem_edgeFinset.mp he
      have hnot_acyc : ¬ G₀.IsAcyclic := not_isAcyclic_of_even_degree_of_adj G₀ heven huv₀
      obtain ⟨a, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hnot_acyc
      let S : Set (Sym2 V₀) := {e | e ∈ c.edges}
      let G₁ := G₀.deleteEdges S
      have hG₁_lt : G₁.edgeFinset.card < n := by
        rw [← hn]
        refine Finset.card_lt_card ⟨fun e' he' ↦ ?_, fun hsub ↦ ?_⟩
        · simp only [SimpleGraph.mem_edgeFinset] at he' ⊢
          exact SimpleGraph.edgeSet_mono (G₀.deleteEdges_le S) he'
        · obtain ⟨e', he'⟩ := List.exists_mem_of_ne_nil c.edges (by simp [hc.not_nil])
          have he'_mem : e' ∈ G₀.edgeFinset :=
            G₀.mem_edgeFinset.mpr (c.edges_subset_edgeSet he')
          have he'_in_G₁ : e' ∈ G₁.edgeFinset := hsub he'_mem
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges] at he'_in_G₁
          exact he'_in_G₁.2 he'
      have hG₁_deg : ∀ v : V₀,
          G₁.degree v + (if v ∈ c.support then 2 else 0) = G₀.degree v := by
        intro v
        rw [← G₁.card_neighborFinset_eq_degree, ← G₀.card_neighborFinset_eq_degree]
        have hpart :
            (G₀.neighborFinset v).filter (fun w ↦ s(v, w) ∉ c.edges) = G₁.neighborFinset v := by
          ext w
          simp [G₁, S, SimpleGraph.deleteEdges_adj]
        have hsum := Finset.card_filter_add_card_filter_not
          (s := G₀.neighborFinset v) (fun w ↦ s(v, w) ∉ c.edges)
        simp only [not_not, hpart] at hsum
        rw [← hsum]
        congr 1
        split_ifs with hv
        · exact (cycle_incident_filter_card hc hv).symm
        · symm
          rw [Finset.card_eq_zero]
          ext w
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty,
            iff_false, not_and]
          intro _ hmem
          exact hv (c.fst_mem_support_of_mem_edges hmem)
      have hG₁_even : ∀ v : V₀, Even (G₁.degree v) := by
        intro v
        have hdv := hG₁_deg v
        split_ifs at hdv with hv
        · exact (Nat.even_add.mp (hdv ▸ heven v)).mpr (by decide)
        · rw [add_zero] at hdv
          exact hdv ▸ heven v
      obtain ⟨dir₁, _, hdir₁_adj, hdir₁_anti, hdir₁_bal⟩ :=
        ih G₁.edgeFinset.card hG₁_lt G₁ rfl hG₁_even
      let dirC : V₀ → V₀ → Prop := fun u v ↦ ∃ d ∈ c.darts, d.fst = u ∧ d.snd = v
      have hdirC_edges : ∀ {u v}, dirC u v → s(u, v) ∈ c.edges := by
        rintro u v ⟨d, hd, rfl, rfl⟩
        rw [Walk.edges]
        exact List.mem_map_of_mem hd
      have hdirC_not_both : ∀ u v, ¬ (dirC u v ∧ dirC v u) := by
        rintro u v ⟨⟨d₁, hd₁, hu₁, hv₁⟩, ⟨d₂, hd₂, hv₂, hu₂⟩⟩
        have hedge : d₁.edge = d₂.edge := by
          change s(d₁.fst, d₁.snd) = s(d₂.fst, d₂.snd)
          rw [hu₁, hv₁, hu₂, hv₂, Sym2.eq_swap]
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd₁
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd₂
        have hnodup : (c.darts.map SimpleGraph.Dart.edge).Nodup := by
          simpa [Walk.edges] using hc.isTrail.edges_nodup
        have hinj := List.nodup_iff_injective_getElem.mp hnodup
        have hij_fin : (⟨i, by simpa using hi⟩ : Fin (c.darts.map SimpleGraph.Dart.edge).length) =
            ⟨j, by simpa using hj⟩ := hinj (by simpa using hedge)
        have hij : i = j := congrArg Fin.val hij_fin
        subst hij
        have heq_uv : u = v := hu₁.symm.trans hv₂
        have hadj : G₀.Adj u u := by
          have hd := c.darts[i].adj
          rw [hu₁, hv₁, ← heq_uv] at hd
          exact hd
        exact G₀.loopless.irrefl u hadj
      have hdirC_cover : ∀ {u v}, s(u, v) ∈ c.edges → dirC u v ∨ dirC v u := by
        intro u v he_mem
        rw [Walk.edges] at he_mem
        obtain ⟨d, hd, hde⟩ := List.mem_map.mp he_mem
        have hs : s(d.fst, d.snd) = s(u, v) := hde
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨d, hd, rfl, rfl⟩
        · exact Or.inr ⟨d, hd, rfl, rfl⟩
      let dir : V₀ → V₀ → Prop := fun u v ↦ dir₁ u v ∨ dirC u v
      refine ⟨dir, inferInstance, ?_, ?_, ?_⟩
      · intro u v h
        rcases h with h1 | hC
        · exact (G₀.deleteEdges_le S) (hdir₁_adj u v h1)
        · rcases hC with ⟨d, _, rfl, rfl⟩
          exact d.adj
      · intro u v huv
        by_cases hmem : s(u, v) ∈ c.edges
        · have hnot1 : ¬ dir₁ u v ∧ ¬ dir₁ v u := by
            constructor <;> intro h
            · exact ((SimpleGraph.deleteEdges_adj.mp (hdir₁_adj u v h)).2) hmem
            · exact ((SimpleGraph.deleteEdges_adj.mp (hdir₁_adj v u h)).2)
                (Sym2.eq_swap ▸ hmem)
          rcases hdirC_cover hmem with hC | hC
          · exact Or.inl ⟨Or.inr hC, fun h ↦ h.elim hnot1.2 fun h' ↦ hdirC_not_both u v ⟨hC, h'⟩⟩
          · exact Or.inr ⟨Or.inr hC, fun h ↦ h.elim hnot1.1 fun h' ↦ hdirC_not_both v u ⟨hC, h'⟩⟩
        · have hadj1 : G₁.Adj u v := SimpleGraph.deleteEdges_adj.mpr ⟨huv, hmem⟩
          have hnotC : ¬ dirC u v ∧ ¬ dirC v u :=
            ⟨fun h ↦ hmem (hdirC_edges h), fun h ↦ hmem (Sym2.eq_swap ▸ hdirC_edges h)⟩
          rcases hdir₁_anti u v hadj1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Or.inl h1, fun h ↦ h.elim h2 hnotC.2⟩
          · exact Or.inr ⟨Or.inl h1, fun h ↦ h.elim h2 hnotC.1⟩
      · intro v
        have hdisj : Disjoint (Finset.univ.filter fun w ↦ dir₁ v w)
            (Finset.univ.filter fun w ↦ dirC v w) := by
          rw [Finset.disjoint_left]
          intro w hw1 hwC
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hwC
          exact (SimpleGraph.deleteEdges_adj.mp (hdir₁_adj v w hw1)).2 (hdirC_edges hwC)
        have hunion : (Finset.univ.filter fun w ↦ dir v w) =
            (Finset.univ.filter fun w ↦ dir₁ v w) ∪ (Finset.univ.filter fun w ↦ dirC v w) := by
          ext w
          simp [dir]
        rw [hunion, Finset.card_union_of_disjoint hdisj, mul_add, hdir₁_bal v]
        have hdirC_card : (Finset.univ.filter fun w ↦ dirC v w).card =
            if v ∈ c.support then 1 else 0 := by
          split_ifs with hv
          · have hv_dl : v ∈ c.support.dropLast := mem_support_dropLast_of_isCycle hc hv
            rw [← walk_darts_map_fst c] at hv_dl
            obtain ⟨d₀, hd₀, hd₀_fst⟩ := List.mem_map.mp hv_dl
            have huniq : Finset.univ.filter (fun w ↦ dirC v w) = {d₀.snd} := by
              ext w
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, dirC]
              refine ⟨fun ⟨d₁, hd₁, hd₁_fst, hd₁_snd⟩ ↦ ?_,
                fun hw ↦ ⟨d₀, hd₀, hd₀_fst, hw.symm⟩⟩
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd₀
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd₁
              have hnodup : (c.darts.map (fun d ↦ d.fst)).Nodup := by
                rw [walk_darts_map_fst]
                exact hc.nodup_dropLast_support
              have hinj := List.nodup_iff_injective_getElem.mp hnodup
              have hij_fin :
                  (⟨i, by simpa using hi⟩ : Fin (c.darts.map (fun d ↦ d.fst)).length) =
                    ⟨j, by simpa using hj⟩ :=
                hinj (by simpa using hd₀_fst.trans hd₁_fst.symm)
              have hij : i = j := congrArg Fin.val hij_fin
              subst hij
              exact hd₁_snd.symm
            rw [huniq, Finset.card_singleton]
          · rw [Finset.card_eq_zero]
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            rintro ⟨d, hd, rfl, rfl⟩
            have hmem : d.fst ∈ c.support.dropLast := by
              rw [← walk_darts_map_fst]
              exact List.mem_map_of_mem hd
            exact hv (List.dropLast_subset _ hmem)
        rw [hdirC_card]
        have hdv := hG₁_deg v
        split_ifs at hdv ⊢ <;> omega

/-- Every finite simple graph whose vertices all have even degree admits an Eulerian balanced
orientation `dir` such that each edge is oriented in exactly one direction and every vertex has
out-degree equal to `degree v / 2`. -/
theorem exists_balanced_orientation {V₀ : Type*} [Fintype V₀] (G₀ : SimpleGraph V₀)
    [DecidableRel G₀.Adj] (heven : ∀ v : V₀, Even (G₀.degree v)) :
    ∃ (dir : V₀ → V₀ → Prop) (_ : DecidableRel dir),
      (∀ u v, dir u v → G₀.Adj u v) ∧
      (∀ u v, G₀.Adj u v → (dir u v ∧ ¬ dir v u) ∨ (dir v u ∧ ¬ dir u v)) ∧
      (∀ v, 2 * (Finset.univ.filter fun w ↦ dir v w).card = G₀.degree v) := by
  classical
  exact exists_balanced_orientation_aux G₀.edgeFinset.card G₀ rfl heven

end BalancedOrientation

/-! ### 3. Cyclic Lift: Regularity, Girth, Backward-Neighbor Bound, and Empty-Block Cascade -/

section CyclicLift

/-- The `M`-fold cyclic lift of `(G₀, dir)` on `V₀ × ZMod M`, joining `(x, i)` to `(y, j)` when
`dir x y` and `j = i + 1`, or `dir y x` and `i = j + 1`. -/
def cyclicLift {V₀ : Type*} (G₀ : SimpleGraph V₀) (dir : V₀ → V₀ → Prop) (M : ℕ) :
    SimpleGraph (V₀ × ZMod M) where
  Adj u v := G₀.Adj u.1 v.1 ∧
    ((dir u.1 v.1 ∧ v.2 = u.2 + 1) ∨ (dir v.1 u.1 ∧ u.2 = v.2 + 1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ G₀.loopless.irrefl u.1 h.1⟩

/-- Definitional expansion of `cyclicLift`. -/
theorem cyclicLift_def {V₀ : Type*} (G₀ : SimpleGraph V₀) (dir : V₀ → V₀ → Prop) (M : ℕ) :
    cyclicLift G₀ dir M =
      { Adj := fun u v ↦ G₀.Adj u.1 v.1 ∧
          ((dir u.1 v.1 ∧ v.2 = u.2 + 1) ∨ (dir v.1 u.1 ∧ u.2 = v.2 + 1))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun u h ↦ G₀.loopless.irrefl u.1 h.1⟩ } := by rfl

/-- Raw adjacency characterization in `cyclicLift G₀ dir M`. -/
@[simp]
theorem cyclicLift_adj_iff {V₀ : Type*} (G₀ : SimpleGraph V₀) (dir : V₀ → V₀ → Prop) (M : ℕ)
    (u v : V₀ × ZMod M) :
    (cyclicLift G₀ dir M).Adj u v ↔
      G₀.Adj u.1 v.1 ∧ ((dir u.1 v.1 ∧ v.2 = u.2 + 1) ∨ (dir v.1 u.1 ∧ u.2 = v.2 + 1)) := by
  rfl

/-- Adjacency characterization in `cyclicLift G₀ dir M` when `dir` refines `G₀.Adj`. -/
theorem cyclicLift_adj {V₀ : Type*} {G₀ : SimpleGraph V₀} {dir : V₀ → V₀ → Prop}
    (hdir : ∀ u v, dir u v → G₀.Adj u v) (M : ℕ) (x y : V₀) (i j : ZMod M) :
    (cyclicLift G₀ dir M).Adj (x, i) (y, j) ↔
      (dir x y ∧ j = i + 1) ∨ (dir y x ∧ i = j + 1) := by
  rw [cyclicLift_adj_iff]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with ⟨hxy, _⟩ | ⟨hyx, _⟩
    · exact hdir x y hxy
    · exact (hdir y x hyx).symm

/-- Scoped decidability for adjacency in `cyclicLift G₀ dir M`. -/
scoped instance instDecidableRelCyclicLiftAdj {V₀ : Type*} (G₀ : SimpleGraph V₀)
    (dir : V₀ → V₀ → Prop) (M : ℕ) [DecidableRel G₀.Adj] [DecidableRel dir] :
    DecidableRel (cyclicLift G₀ dir M).Adj := fun u v ↦
  decidable_of_iff
    (G₀.Adj u.1 v.1 ∧ ((dir u.1 v.1 ∧ v.2 = u.2 + 1) ∨ (dir v.1 u.1 ∧ u.2 = v.2 + 1)))
    (cyclicLift_adj_iff G₀ dir M u v).symm

private lemma zmod_add_one_ne_sub_one {M : ℕ} (hM : 3 ≤ M) (i : ZMod M) : i + 1 ≠ i - 1 := by
  intro heq
  have h2 : (2 : ZMod M) = 0 := by
    have hsub := sub_eq_zero.mpr heq
    ring_nf at hsub
    exact hsub
  have _ : NeZero M := ⟨by omega⟩
  rw [← Nat.cast_two (R := ZMod M)] at h2
  have hv := congrArg ZMod.val h2
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hM] at hv
  omega

private lemma outDeg_add_inDeg_eq_degree {V₀ : Type*} [Fintype V₀] {G₀ : SimpleGraph V₀}
    [DecidableRel G₀.Adj] {dir : V₀ → V₀ → Prop} [DecidableRel dir]
    (hdir : ∀ u v, dir u v → G₀.Adj u v)
    (hanti : ∀ u v, G₀.Adj u v → (dir u v ∧ ¬ dir v u) ∨ (dir v u ∧ ¬ dir u v)) (x : V₀) :
    (Finset.univ.filter fun y ↦ dir x y).card + (Finset.univ.filter fun y ↦ dir y x).card =
      G₀.degree x := by
  classical
  rw [← G₀.card_neighborFinset_eq_degree]
  have hdisj : Disjoint (Finset.univ.filter fun y ↦ dir x y)
      (Finset.univ.filter fun y ↦ dir y x) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
    rcases hanti x y (hdir x y hy1) with ⟨_, hnot⟩ | ⟨_, hnot⟩
    · exact hnot hy2
    · exact hnot hy1
  have hunion : (Finset.univ.filter fun y ↦ dir x y) ∪ (Finset.univ.filter fun y ↦ dir y x) =
      G₀.neighborFinset x := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    refine ⟨fun h ↦ h.elim (hdir x y) (fun hy ↦ (hdir y x hy).symm), fun hadj ↦ ?_⟩
    rcases hanti x y hadj with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl h1
    · exact Or.inr h2
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- The `M`-fold cyclic lift of a `d`-regular oriented graph (`M ≥ 3`) is `d`-regular. -/
theorem cyclicLift_isRegularOfDegree {V₀ : Type*} [Fintype V₀] {G₀ : SimpleGraph V₀}
    [DecidableRel G₀.Adj] {dir : V₀ → V₀ → Prop} [DecidableRel dir] {d M : ℕ}
    (hdir : ∀ u v, dir u v → G₀.Adj u v)
    (hanti : ∀ u v, G₀.Adj u v → (dir u v ∧ ¬ dir v u) ∨ (dir v u ∧ ¬ dir u v))
    (hreg : G₀.IsRegularOfDegree d) (hM : 3 ≤ M) :
    let _ : NeZero M := ⟨by omega⟩
    (cyclicLift G₀ dir M).IsRegularOfDegree d := by
  intro _
  classical
  intro ⟨x, i⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let outF : Finset (V₀ × ZMod M) :=
    (Finset.univ.filter fun y ↦ dir x y).map
      ⟨fun y ↦ (y, i + 1), fun y₁ y₂ h ↦ congrArg Prod.fst h⟩
  let inF : Finset (V₀ × ZMod M) :=
    (Finset.univ.filter fun y ↦ dir y x).map
      ⟨fun y ↦ (y, i - 1), fun y₁ y₂ h ↦ congrArg Prod.fst h⟩
  have hne : i + 1 ≠ i - 1 := zmod_add_one_ne_sub_one hM i
  have hdisj : Disjoint outF inF := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [outF, inF, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
    rcases hz1 with ⟨y₁, _, hy₁⟩
    rcases hz2 with ⟨y₂, _, hy₂⟩
    exact hne (congrArg Prod.snd (hy₁.trans hy₂.symm))
  have hnbr : (cyclicLift G₀ dir M).neighborFinset (x, i) = outF ∪ inF := by
    ext ⟨y, j⟩
    simp only [SimpleGraph.mem_neighborFinset, cyclicLift_adj hdir, Finset.mem_union, outF, inF,
      Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hxy, rfl⟩ | ⟨hyx, hij⟩)
      · exact Or.inl ⟨y, hxy, rfl⟩
      · exact Or.inr ⟨y, hyx, Prod.ext rfl (eq_sub_of_add_eq hij.symm).symm⟩
    · rintro (⟨y', hy', h⟩ | ⟨y', hy', h⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (y', i + 1) = (y, j) from h)
        exact Or.inl ⟨hy', rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (y', i - 1) = (y, j) from h)
        exact Or.inr ⟨hy', (sub_add_cancel i 1).symm⟩
  rw [hnbr, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    outDeg_add_inDeg_eq_degree hdir hanti x, hreg x]

private def cyclicLiftProjHom {V₀ : Type*} (G₀ : SimpleGraph V₀) (dir : V₀ → V₀ → Prop)
    (M : ℕ) : cyclicLift G₀ dir M →g G₀ where
  toFun := Prod.fst
  map_rel' h := h.1

private lemma cyclicLift_locally_injective {V₀ : Type*} {G₀ : SimpleGraph V₀}
    {dir : V₀ → V₀ → Prop} (hanti : ∀ u v, ¬ (dir u v ∧ dir v u)) {M : ℕ}
    {u v w : V₀ × ZMod M} (huv : (cyclicLift G₀ dir M).Adj u v)
    (hvw : (cyclicLift G₀ dir M).Adj v w) (huw : u ≠ w) : u.1 ≠ w.1 := by
  intro heq
  rcases huv.2 with ⟨h1, hj1⟩ | ⟨h1, hj1⟩ <;> rcases hvw.2 with ⟨h2, hk2⟩ | ⟨h2, hk2⟩
  · exact hanti u.1 v.1 ⟨h1, heq.symm ▸ h2⟩
  · apply huw
    exact Prod.ext heq (add_right_cancel (hj1.symm.trans hk2))
  · apply huw
    exact Prod.ext heq (hj1.trans hk2.symm)
  · exact hanti v.1 u.1 ⟨h1, heq.symm ▸ h2⟩

private lemma egirth_le_length_of_locally_injective {V₀ : Type*} {G₀ : SimpleGraph V₀} {a : V₀}
    (p : G₀.Walk a a) (hp3 : 3 ≤ p.length)
    (hloc : ∀ i : ℕ, i + 2 ≤ p.length → p.getVert i ≠ p.getVert (i + 2)) :
    G₀.egirth ≤ (p.length : ℕ∞) := by
  classical
  by_cases hc : p.IsCycle
  · exact hc.egirth_le_length
  · have hnot_path : ¬ p.tail.IsPath := fun hp ↦
      hc (Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hp, hp3⟩)
    rw [Walk.isPath_def] at hnot_path
    have hne_nil : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    have htail_len : p.tail.support.length = p.length := by
      rw [Walk.support_tail_of_not_nil p hne_nil, List.length_tail, p.length_support]
      omega
    have hex_dup : ∃ d : ℕ, 1 ≤ d ∧ d < p.length ∧
        ∃ i : ℕ, i + d ≤ p.length ∧ p.getVert i = p.getVert (i + d) := by
      have hnot_inj :
          ¬ Function.Injective (fun k : Fin p.tail.support.length ↦ p.tail.support[k]) :=
        mt List.nodup_iff_injective_getElem.mpr hnot_path
      rw [Function.Injective] at hnot_inj
      push Not at hnot_inj
      obtain ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩, heq_ab, hne_ab⟩ := hnot_inj
      have hne_nat : a₁ ≠ b₁ := fun h ↦ hne_ab (Fin.ext h)
      wlog hlt : a₁ < b₁ generalizing a₁ b₁
      · exact this b₁ hb₁ a₁ ha₁ heq_ab.symm hne_ab.symm hne_nat.symm
          (lt_of_le_of_ne (not_lt.mp hlt) hne_nat.symm)
      have hget :
          ∀ k (hk : k < p.tail.support.length), p.tail.support[k] = p.getVert (k + 1) := by
        intro k hk
        have hk1 : k + 1 ≤ p.length := by omega
        rw [Walk.getVert_eq_support_getElem p hk1]
        simp [Walk.support_tail_of_not_nil p hne_nil]
      refine ⟨b₁ - a₁, by omega, by omega, a₁ + 1, by omega, ?_⟩
      change p.tail.support[a₁] = p.tail.support[b₁] at heq_ab
      rw [← hget a₁ ha₁, show a₁ + 1 + (b₁ - a₁) = b₁ + 1 by omega, ← hget b₁ hb₁, heq_ab]
    let P : ℕ → Prop := fun d ↦ 1 ≤ d ∧ d < p.length ∧
      ∃ i : ℕ, i + d ≤ p.length ∧ p.getVert i = p.getVert (i + d)
    have hP : ∃ d, P d := hex_dup
    set d₀ := Nat.find hP
    obtain ⟨hd₀_1, hd₀_lt, i₀, hi₀_le, hi₀_eq⟩ := Nat.find_spec hP
    change 1 ≤ d₀ at hd₀_1
    change d₀ < p.length at hd₀_lt
    change i₀ + d₀ ≤ p.length at hi₀_le
    change p.getVert i₀ = p.getVert (i₀ + d₀) at hi₀_eq
    have hd₀_ne1 : d₀ ≠ 1 := by
      intro h1
      have hadj : G₀.Adj (p.getVert i₀) (p.getVert (i₀ + 1)) := p.adj_getVert_succ (by omega)
      rw [h1] at hi₀_eq
      exact hadj.ne hi₀_eq
    have hd₀_ne2 : d₀ ≠ 2 := by
      intro h2
      rw [h2] at hi₀_le hi₀_eq
      exact hloc i₀ hi₀_le hi₀_eq
    have hd₀_3 : 3 ≤ d₀ := by omega
    let q₀ := (p.drop i₀).take d₀
    have hlen_drop : d₀ ≤ (p.drop i₀).length := by
      rw [Walk.drop_length]
      omega
    have hq₀_len : q₀.length = d₀ := by
      rw [Walk.take_length, min_eq_left hlen_drop]
    have hend_eq : (p.drop i₀).getVert d₀ = p.getVert i₀ := by
      rw [Walk.drop_getVert]
      exact hi₀_eq.symm
    let q : G₀.Walk (p.getVert i₀) (p.getVert i₀) := q₀.copy rfl hend_eq
    have hq_len : q.length = d₀ := by simpa [q] using hq₀_len
    have hq_getVert : ∀ k, k ≤ d₀ → q.getVert k = p.getVert (i₀ + k) := by
      intro k hk
      simp [q, q₀, Walk.take_getVert, min_eq_right hk, Walk.drop_getVert]
    have hq_nodup : q.support.dropLast.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ heq_k
      have hlen_dl : q.support.dropLast.length = d₀ := by
        rw [List.length_dropLast, q.length_support, hq_len]
        omega
      have hk₁_lt : k₁ < d₀ := hlen_dl ▸ hk₁
      have hk₂_lt : k₂ < d₀ := hlen_dl ▸ hk₂
      have hget_dl : ∀ k (hk : k < d₀), q.support.dropLast[k]'(hlen_dl ▸ hk) =
          p.getVert (i₀ + k) := by
        intro k hk
        have hlt_supp : k < q.support.length := by
          rw [q.length_support, hq_len]
          omega
        rw [List.getElem_dropLast (hlen_dl ▸ hk), ← Walk.getVert_eq_support_getElem q (by omega),
          hq_getVert k hk.le]
      have heq_get : q.support.dropLast[k₁] = q.support.dropLast[k₂] := heq_k
      rw [hget_dl k₁ hk₁_lt, hget_dl k₂ hk₂_lt] at heq_get
      by_contra hne_fin
      have hne_k : k₁ ≠ k₂ := fun h ↦ hne_fin (Fin.ext h)
      wlog hlt_k : k₁ < k₂ generalizing k₁ k₂
      · exact this k₂ hk₂ k₁ hk₁ heq_k.symm hk₂_lt hk₁_lt heq_get.symm (Ne.symm hne_fin)
          hne_k.symm (lt_of_le_of_ne (not_lt.mp hlt_k) hne_k.symm)
      have hP_smaller : P (k₂ - k₁) := by
        refine ⟨by omega, by omega, i₀ + k₁, by omega, ?_⟩
        simpa [show i₀ + k₁ + (k₂ - k₁) = i₀ + k₂ by omega] using heq_get
      exact Nat.find_min hP (by omega : k₂ - k₁ < d₀) hP_smaller
    have hq_not_nil : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    rw [← Walk.support_dropLast hq_not_nil] at hq_nodup
    have hq_cyc : q.IsCycle :=
      Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨Walk.IsPath.mk' hq_nodup, by omega⟩
    exact hq_cyc.egirth_le_length.trans (Nat.cast_le.mpr (hq_len.symm ▸ hd₀_lt.le))

/-- Lifting by `cyclicLift G₀ dir M` cannot decrease extended girth when `dir` is
antisymmetric. -/
theorem egirth_le_egirth_cyclicLift {V₀ : Type*} {G₀ : SimpleGraph V₀} {dir : V₀ → V₀ → Prop}
    (hanti : ∀ u v, ¬ (dir u v ∧ dir v u)) (M : ℕ) :
    G₀.egirth ≤ (cyclicLift G₀ dir M).egirth := by
  rw [SimpleGraph.le_egirth]
  intro v c hc
  let w := c.map (cyclicLiftProjHom G₀ dir M)
  have hw_len : w.length = c.length := Walk.length_map _ c
  have hw3 : 3 ≤ w.length := hw_len ▸ hc.three_le_length
  have hloc : ∀ i : ℕ, i + 2 ≤ w.length → w.getVert i ≠ w.getVert (i + 2) := by
    intro i hi
    have hi_c : i + 2 ≤ c.length := hw_len ▸ hi
    have hadj1 : (cyclicLift G₀ dir M).Adj (c.getVert i) (c.getVert (i + 1)) :=
      c.adj_getVert_succ (by omega)
    have hadj2 : (cyclicLift G₀ dir M).Adj (c.getVert (i + 1)) (c.getVert (i + 2)) :=
      c.adj_getVert_succ (by omega)
    have hne_c : c.getVert i ≠ c.getVert (i + 2) :=
      hc.getVert_sub_one_ne_getVert_add_one (i := i + 1) (by omega)
    simpa [w, cyclicLiftProjHom] using cyclicLift_locally_injective hanti hadj1 hadj2 hne_c
  exact (egirth_le_length_of_locally_injective w hw3 hloc).trans (by simp [hw_len])

/-- Lower bound on the extended girth of `cyclicLift G₀ dir M`. -/
theorem le_egirth_cyclicLift {V₀ : Type*} {G₀ : SimpleGraph V₀} {dir : V₀ → V₀ → Prop}
    (hanti : ∀ u v, ¬ (dir u v ∧ dir v u)) (M : ℕ) {ℓ : ℕ∞} (hℓ : ℓ ≤ G₀.egirth) :
    ℓ ≤ (cyclicLift G₀ dir M).egirth :=
  hℓ.trans (egirth_le_egirth_cyclicLift hanti M)

/-- In any graph of extended girth at least `ℓ ≥ 2 * k + 3`, every vertex at distance `k ≥ 1`
from `v` has at most one neighbor in `⋃_{i=1}^k N^i(v)`. -/
theorem card_backward_neighbors_le_one_of_le_egirth {V : Type*} [Fintype V]
    (G : SimpleGraph V) {ℓ k : ℕ} (_hk : 1 ≤ k) (hℓ : 2 * k + 3 ≤ ℓ)
    (hgirth : (ℓ : ℕ∞) ≤ G.egirth) {v u : V} (hvu : G.edist v u = (k : ℕ∞)) :
    let _ := Classical.propDecidable
    ((G.neighborFinset u).filter fun w ↦
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ G.edist v w = (i : ℕ∞)).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw₁ hw₂
  obtain ⟨hadj₁, i₁, hi₁_pos, hi₁_le, hdw₁⟩ := hw₁
  obtain ⟨hadj₂, i₂, hi₂_pos, hi₂_le, hdw₂⟩ := hw₂
  by_contra hne
  obtain ⟨p₁, hp₁_len⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hdw₁
  obtain ⟨p₂, hp₂_len⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hdw₂
  have hdist₁ : G.dist v w₁ = i₁ := by
    simp [SimpleGraph.dist, hdw₁]
  have hdist₂ : G.dist v w₂ = i₂ := by
    simp [SimpleGraph.dist, hdw₂]
  have hp₁_path : p₁.IsPath := p₁.isPath_of_length_eq_dist (hp₁_len.trans hdist₁.symm)
  have hp₂_path : p₂.IsPath := p₂.isPath_of_length_eq_dist (hp₂_len.trans hdist₂.symm)
  have hu_not₁ : u ∉ p₁.support := by
    intro hu
    have hlt := p₁.length_takeUntil_lt_length hu hadj₁.ne
    have hle : G.edist v u ≤ ((p₁.takeUntil u hu).length : ℕ∞) := SimpleGraph.edist_le _
    rw [hvu] at hle
    have hnat : k ≤ (p₁.takeUntil u hu).length := Nat.cast_le.mp hle
    omega
  have hu_not₂ : u ∉ p₂.support := by
    intro hu
    have hlt := p₂.length_takeUntil_lt_length hu hadj₂.ne
    have hle : G.edist v u ≤ ((p₂.takeUntil u hu).length : ℕ∞) := SimpleGraph.edist_le _
    rw [hvu] at hle
    have hnat : k ≤ (p₂.takeUntil u hu).length := Nat.cast_le.mp hle
    omega
  let q₁ := p₁.concat hadj₁.symm
  let q₂ := p₂.concat hadj₂.symm
  have hq₁_path : q₁.IsPath := hp₁_path.concat hu_not₁ hadj₁.symm
  have hq₂_path : q₂.IsPath := hp₂_path.concat hu_not₂ hadj₂.symm
  have hq_ne : q₁ ≠ q₂ := by
    intro heq
    apply hne
    have hpen := congrArg Walk.penultimate heq
    simpa [q₁, q₂] using hpen
  obtain ⟨z, _, _, c, hc_cyc, hc_len⟩ :=
    Walk.IsPath.exists_isCycle_length_le_add_of_ne hq₁_path hq₂_path hq_ne
  have hg_le : (ℓ : ℕ∞) ≤ (c.length : ℕ∞) :=
    hgirth.trans (SimpleGraph.le_egirth.mp le_rfl z c hc_cyc)
  have hg_nat : ℓ ≤ c.length := Nat.cast_le.mp hg_le
  have hq₁_len : q₁.length = i₁ + 1 := by simp [q₁, hp₁_len]
  have hq₂_len : q₂.length = i₂ + 1 := by simp [q₂, hp₂_len]
  omega

/-- The `j`-th forward edge block `E_j` in `cyclicLift G₀ dir (2 * m)` consisting of edges
`s((x, 2j), (y, 2j + 1))` with `dir x y`. -/
noncomputable def cyclicLiftBlockEdges {n₀ m : ℕ} [NeZero m] (G₀ : SimpleGraph (Fin n₀))
    (dir : Fin n₀ → Fin n₀ → Prop) (j : Fin m) :
    Finset (cyclicLift G₀ dir (2 * m)).edgeSet :=
  let _ : NeZero (2 * m) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m)⟩
  let _ := Classical.decEq (Fin n₀ × ZMod (2 * m))
  let _ := Classical.propDecidable
  Finset.univ.filter fun e : (cyclicLift G₀ dir (2 * m)).edgeSet ↦
    ∃ x y : Fin n₀, dir x y ∧
      e.1 = s((x, ((2 * j.1 : ℕ) : ZMod (2 * m))), (y, ((2 * j.1 + 1 : ℕ) : ZMod (2 * m))))

/-- Membership characterization for `cyclicLiftBlockEdges`. -/
@[simp]
theorem mem_cyclicLiftBlockEdges {n₀ m : ℕ} [NeZero m] (G₀ : SimpleGraph (Fin n₀))
    (dir : Fin n₀ → Fin n₀ → Prop) (j : Fin m)
    (e : (cyclicLift G₀ dir (2 * m)).edgeSet) :
    e ∈ cyclicLiftBlockEdges G₀ dir j ↔
      ∃ x y : Fin n₀, dir x y ∧
        e.1 = s((x, ((2 * j.1 : ℕ) : ZMod (2 * m))),
          (y, ((2 * j.1 + 1 : ℕ) : ZMod (2 * m)))) := by
  classical
  unfold cyclicLiftBlockEdges
  simp

private lemma natCast_zmod_inj {M a b : ℕ} (ha : a < M) (hb : b < M)
    (h : ((a : ℕ) : ZMod M) = ((b : ℕ) : ZMod M)) : a = b := by
  have _ : NeZero M := ⟨by omega⟩
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv

private lemma exists_nat_sub_eq_zmod {M : ℕ} (hM : 0 < M) (r₀ i : ZMod M) :
    ∃ t : ℕ, r₀ - (t : ZMod M) = i := by
  have _ : NeZero M := ⟨hM.ne'⟩
  refine ⟨(r₀ - i).val, ?_⟩
  rw [ZMod.natCast_zmod_val, sub_sub_cancel]

/-- The edge blocks `cyclicLiftBlockEdges G₀ dir j` (`j : Fin m`) are pairwise disjoint. -/
theorem cyclicLiftBlockEdges_disjoint {n₀ m : ℕ} [NeZero m] (G₀ : SimpleGraph (Fin n₀))
    (dir : Fin n₀ → Fin n₀ → Prop) :
    Pairwise fun j₁ j₂ : Fin m ↦
      Disjoint (cyclicLiftBlockEdges G₀ dir j₁) (cyclicLiftBlockEdges G₀ dir j₂) := by
  intro j₁ j₂ hne
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rw [mem_cyclicLiftBlockEdges] at he₁ he₂
  obtain ⟨x₁, y₁, _, h₁⟩ := he₁
  obtain ⟨x₂, y₂, _, h₂⟩ := he₂
  have hs : s((x₁, ((2 * j₁.1 : ℕ) : ZMod (2 * m))),
      (y₁, ((2 * j₁.1 + 1 : ℕ) : ZMod (2 * m)))) =
      s((x₂, ((2 * j₂.1 : ℕ) : ZMod (2 * m))),
        (y₂, ((2 * j₂.1 + 1 : ℕ) : ZMod (2 * m)))) := h₁.symm.trans h₂
  rw [Sym2.eq_iff] at hs
  rcases hs with ⟨hl, _⟩ | ⟨hl, _⟩
  · have hz := natCast_zmod_inj (by omega : 2 * j₁.1 < 2 * m) (by omega : 2 * j₂.1 < 2 * m)
      (congrArg Prod.snd hl)
    exact hne (Fin.ext (by omega))
  · have hz := natCast_zmod_inj (by omega : 2 * j₁.1 < 2 * m)
      (by omega : 2 * j₂.1 + 1 < 2 * m) (congrArg Prod.snd hl)
    omega

private lemma outDeg_eq_half_and_inDeg_eq_half {V₀ : Type*} [Fintype V₀] {G₀ : SimpleGraph V₀}
    [DecidableRel G₀.Adj] {dir : V₀ → V₀ → Prop} [DecidableRel dir] {d : ℕ}
    (hdir : ∀ u v, dir u v → G₀.Adj u v)
    (hanti : ∀ u v, G₀.Adj u v → (dir u v ∧ ¬ dir v u) ∨ (dir v u ∧ ¬ dir u v))
    (hbal : ∀ v, 2 * (Finset.univ.filter fun w ↦ dir v w).card = G₀.degree v)
    (hreg : G₀.IsRegularOfDegree d) (x : V₀) :
    (Finset.univ.filter fun y ↦ dir x y).card = d / 2 ∧
      (Finset.univ.filter fun y ↦ dir y x).card = d / 2 := by
  have hsum := outDeg_add_inDeg_eq_degree hdir hanti x
  have hbx := hbal x
  have hrx := hreg x
  omega

/-- Each edge block `cyclicLiftBlockEdges G₀ dir j` has cardinality `n₀ * (d / 2)`. -/
theorem cyclicLiftBlockEdges_card {n₀ m d : ℕ} (hm : 2 ≤ m)
    {G₀ : SimpleGraph (Fin n₀)} [DecidableRel G₀.Adj] {dir : Fin n₀ → Fin n₀ → Prop}
    [DecidableRel dir] (hdir : ∀ u v, dir u v → G₀.Adj u v)
    (hanti : ∀ u v, G₀.Adj u v → (dir u v ∧ ¬ dir v u) ∨ (dir v u ∧ ¬ dir u v))
    (hbal : ∀ v, 2 * (Finset.univ.filter fun w ↦ dir v w).card = G₀.degree v)
    (hreg : G₀.IsRegularOfDegree d) (j : Fin m) :
    let _ : NeZero m := ⟨by omega⟩
    (cyclicLiftBlockEdges G₀ dir j).card = n₀ * (d / 2) := by
  intro _
  classical
  let _ : NeZero (2 * m) := ⟨by omega⟩
  let P : Finset (Fin n₀ × Fin n₀) := Finset.univ.filter fun q ↦ dir q.1 q.2
  let f : Fin n₀ × Fin n₀ → Sym2 (Fin n₀ × ZMod (2 * m)) := fun q ↦
    s((q.1, ((2 * j.1 : ℕ) : ZMod (2 * m))), (q.2, ((2 * j.1 + 1 : ℕ) : ZMod (2 * m))))
  have hf_mem : ∀ q ∈ P, f q ∈ (cyclicLift G₀ dir (2 * m)).edgeSet := by
    intro q hq
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [SimpleGraph.mem_edgeSet, cyclicLift_adj hdir]
    exact Or.inl ⟨hq, by push_cast; rfl⟩
  have hf_inj : ∀ q₁ (hq₁ : q₁ ∈ P) q₂ (hq₂ : q₂ ∈ P),
      (⟨f q₁, hf_mem q₁ hq₁⟩ : (cyclicLift G₀ dir (2 * m)).edgeSet) =
        ⟨f q₂, hf_mem q₂ hq₂⟩ → q₁ = q₂ := by
    intro q₁ _ q₂ _ heq
    have hs : f q₁ = f q₂ := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext
        (congrArg (fun p : Fin n₀ × ZMod (2 * m) ↦ p.1) h1)
        (congrArg (fun p : Fin n₀ × ZMod (2 * m) ↦ p.1) h2)
    · have hz := natCast_zmod_inj (by omega : 2 * j.1 < 2 * m)
        (by omega : 2 * j.1 + 1 < 2 * m) (congrArg Prod.snd h1)
      omega
  have himg : P.attach.image
      (fun q : P ↦ (⟨f q.1, hf_mem q.1 q.2⟩ : (cyclicLift G₀ dir (2 * m)).edgeSet)) =
      cyclicLiftBlockEdges G₀ dir j := by
    ext e
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      mem_cyclicLiftBlockEdges]
    constructor
    · rintro ⟨q, hq, rfl⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨q.1, q.2, hq, rfl⟩
    · rintro ⟨x, y, hxy, he⟩
      have hxym : (x, y) ∈ P := by simp [P, hxy]
      exact ⟨(x, y), hxym, Subtype.ext he.symm⟩
  have hcard_eq : (cyclicLiftBlockEdges G₀ dir j).card = P.card := by
    rw [← himg, Finset.card_image_of_injOn]
    · exact Finset.card_attach
    · intro q₁ _ q₂ _ h
      exact Subtype.ext (hf_inj q₁.1 q₁.2 q₂.1 q₂.2 h)
  have hP_card : P.card = n₀ * (d / 2) := by
    let pairEmb : Fin n₀ → Fin n₀ ↪ Fin n₀ × Fin n₀ := fun x ↦
      { toFun := fun y ↦ (x, y)
        inj' := fun _ _ h ↦ (Prod.mk.inj h).2 }
    have hsplit : P = (Finset.univ : Finset (Fin n₀)).biUnion
        (fun x ↦ (Finset.univ.filter fun y ↦ dir x y).map (pairEmb x)) := by
      ext ⟨x, y⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      refine ⟨fun h ↦ ⟨x, y, h, rfl⟩, fun ⟨x', y', h, heq⟩ ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (x', y') = (x, y) from heq)
      exact h
    rw [hsplit, Finset.card_biUnion]
    · simp only [Finset.card_map]
      have hconst : ∀ x ∈ (Finset.univ : Finset (Fin n₀)),
          (Finset.univ.filter fun y ↦ dir x y).card = d / 2 := fun x _ ↦
        (outDeg_eq_half_and_inDeg_eq_half hdir hanti hbal hreg x).1
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    · intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
      rcases hq1 with ⟨y₁, _, hy₁⟩
      rcases hq2 with ⟨y₂, _, hy₂⟩
      have hpair : (x₁, y₁) = (x₂, y₂) := hy₁.trans hy₂.symm
      exact hne (congrArg Prod.fst hpair)
  exact hcard_eq.trans hP_card

/-- **Deterministic empty-block cascade**: for `M = 2 * m` (`m ≥ 2`), if some forward block
`cyclicLiftBlockEdges G₀ dir j` has all edges closed under `ω`, then no nonempty vertex subset `S`
can induce minimum degree strictly exceeding `d / 2` in `bondOpenGraph ω`. -/
theorem empty_block_cascade {n₀ m d : ℕ} (hm : 2 ≤ m) {G₀ : SimpleGraph (Fin n₀)}
    [DecidableRel G₀.Adj] {dir : Fin n₀ → Fin n₀ → Prop} [DecidableRel dir]
    (hdir : ∀ u v, dir u v → G₀.Adj u v)
    (hanti : ∀ u v, G₀.Adj u v → (dir u v ∧ ¬ dir v u) ∨ (dir v u ∧ ¬ dir u v))
    (hbal : ∀ v, 2 * (Finset.univ.filter fun w ↦ dir v w).card = G₀.degree v)
    (hreg : G₀.IsRegularOfDegree d) (ω : (cyclicLift G₀ dir (2 * m)).edgeSet → Bool)
    (j : Fin m) (hclosed : ∀ e ∈ let _ : NeZero m := ⟨by omega⟩
      cyclicLiftBlockEdges G₀ dir j, ω e = false)
    (S : Finset (Fin n₀ × ZMod (2 * m)))
    (hdeg : ∀ v : S, ((d / 2 : ℕ) : ℝ) <
      ((((cyclicLift G₀ dir (2 * m)).bondOpenGraph ω).induce (S : Set _)).degree v : ℝ)) :
    ¬ S.Nonempty := by
  classical
  let _ : NeZero m := ⟨by omega⟩
  let _ : NeZero (2 * m) := ⟨by omega⟩
  let G := cyclicLift G₀ dir (2 * m)
  let H := (G.bondOpenGraph ω).induce (S : Set (Fin n₀ × ZMod (2 * m)))
  have hstep : ∀ (x : Fin n₀) (r : ZMod (2 * m)),
      (r = ((2 * j.1 : ℕ) : ZMod (2 * m)) ∨ ∀ y : Fin n₀, (y, r + 1) ∉ S) →
      (x, r) ∉ S := by
    intro x r hcond hxS
    have hnot_fwd : ∀ (w : S) (hxy : dir x w.1.1) (hj1 : w.1.2 = r + 1),
        ω ⟨s((x, r), w.1), G.mem_edgeSet.mpr ((cyclicLift_adj hdir _ _ _ _ _).mpr
          (Or.inl ⟨hxy, hj1⟩))⟩ = true → False := by
      intro w hxy hj1 hω
      rcases hcond with hr | hnext
      · have hsub : s((x, r), w.1) = s((x, ((2 * j.1 : ℕ) : ZMod (2 * m))),
            (w.1.1, ((2 * j.1 + 1 : ℕ) : ZMod (2 * m)))) := by
          have hw_snd : w.1.2 = ((2 * j.1 + 1 : ℕ) : ZMod (2 * m)) := by
            rw [hj1, hr]
            push_cast
            rfl
          have hw_eq : w.1 = (w.1.1, ((2 * j.1 + 1 : ℕ) : ZMod (2 * m))) := Prod.ext rfl hw_snd
          rw [hr, hw_eq]
        have hmem : (⟨s((x, r), w.1), G.mem_edgeSet.mpr ((cyclicLift_adj hdir _ _ _ _ _).mpr
            (Or.inl ⟨hxy, hj1⟩))⟩ : G.edgeSet) ∈ cyclicLiftBlockEdges G₀ dir j :=
          (mem_cyclicLiftBlockEdges G₀ dir j _).mpr ⟨x, w.1.1, hxy, hsub⟩
        have hf := hclosed _ hmem
        simp [hf] at hω
      · have hw_eq : (w.1.1, r + 1) = w.1 := Prod.ext rfl hj1.symm
        exact hnext w.1.1 (hw_eq ▸ w.2)
    have hcard_le : H.degree ⟨(x, r), hxS⟩ ≤ (Finset.univ.filter fun y ↦ dir y x).card := by
      rw [← H.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn (fun w ↦ w.1.1) ?_ ?_
      · intro w hw
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw
        change (G.bondOpenGraph ω).Adj (x, r) w.1 at hw
        rw [SimpleGraph.bondOpenGraph_adj] at hw
        obtain ⟨hadj, hω⟩ := hw
        rcases (cyclicLift_adj hdir _ _ _ _ _).mp hadj with ⟨hxy, hj1⟩ | ⟨hyx, _⟩
        · exact False.elim (hnot_fwd w hxy hj1 hω)
        · exact hyx
      · intro w₁ hw₁ w₂ hw₂ heq
        simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw₁ hw₂
        change (G.bondOpenGraph ω).Adj (x, r) w₁.1 at hw₁
        change (G.bondOpenGraph ω).Adj (x, r) w₂.1 at hw₂
        rw [SimpleGraph.bondOpenGraph_adj] at hw₁ hw₂
        obtain ⟨hadj₁, hω₁⟩ := hw₁
        obtain ⟨hadj₂, hω₂⟩ := hw₂
        have hsnd : ∀ w : S,
            (∃ h : G.Adj (x, r) w.1, ω ⟨s((x, r), w.1), G.mem_edgeSet.mpr h⟩ = true) →
            w.1.2 = r - 1 := by
          intro w ⟨hadj, hω⟩
          rcases (cyclicLift_adj hdir _ _ _ _ _).mp hadj with ⟨hxy, hj1⟩ | ⟨_, hij⟩
          · exact False.elim (hnot_fwd w hxy hj1 hω)
          · exact eq_sub_of_add_eq hij.symm
        exact Subtype.ext
          (Prod.ext heq ((hsnd w₁ ⟨hadj₁, hω₁⟩).trans (hsnd w₂ ⟨hadj₂, hω₂⟩).symm))
    have hin : (Finset.univ.filter fun y ↦ dir y x).card = d / 2 :=
      (outDeg_eq_half_and_inDeg_eq_half hdir hanti hbal hreg x).2
    have hlt := hdeg ⟨(x, r), hxS⟩
    have hle_real : (H.degree ⟨(x, r), hxS⟩ : ℝ) ≤ ((d / 2 : ℕ) : ℝ) := by
      exact_mod_cast hcard_le.trans hin.le
    have hdeg_eq : (H.degree ⟨(x, r), hxS⟩ : ℝ) =
        (((G.bondOpenGraph ω).induce (S : Set _)).degree ⟨(x, r), hxS⟩ : ℝ) := by
      congr 1
    linarith
  let r₀ : ZMod (2 * m) := ((2 * j.1 : ℕ) : ZMod (2 * m))
  have hlayer : ∀ t : ℕ, ∀ x : Fin n₀, (x, r₀ - (t : ZMod (2 * m))) ∉ S := by
    intro t
    induction t with
    | zero =>
      intro x
      simpa using hstep x r₀ (Or.inl rfl)
    | succ t ih =>
      intro x
      refine hstep x (r₀ - ((t + 1 : ℕ) : ZMod (2 * m))) (Or.inr fun y ↦ ?_)
      have hshift : r₀ - ((t + 1 : ℕ) : ZMod (2 * m)) + 1 = r₀ - (t : ZMod (2 * m)) := by
        push_cast
        ring
      rw [hshift]
      exact ih y
  rintro ⟨⟨x, i⟩, hmem⟩
  obtain ⟨t, ht⟩ := exists_nat_sub_eq_zmod (by omega : 0 < 2 * m) r₀ i
  exact hlayer t x (ht ▸ hmem)

end CyclicLift

/-! ### 4. Counterexample to Unbounded-Order Theorem `\ref{th: general}` (`main.tex:253-255`) -/

section GeneralTheoremCounterexample

private lemma log_pow_five_div_le_three_fourths {d : ℕ} (hd : 2 * 10 ^ 26 ≤ d) :
    (Real.log (d : ℝ)) ^ 5 / (d : ℝ) ≤ 3 / 4 := by
  have hd_pos_nat : 0 < d := by
    have : 0 < 2 * 10 ^ 26 := by decide
    omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos_nat
  have hd_real : (2 * 10 ^ 26 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hexp55 : Real.exp 55 < (d : ℝ) := by
    have h1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have h5 : Real.exp 5 < (150 : ℝ) := by
      have hp : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 := by gcongr
      have he5 : (Real.exp 1) ^ 5 = Real.exp 5 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have hnum : (2.72 : ℝ) ^ 5 < 150 := by norm_num
      linarith
    have h55 : (Real.exp 5) ^ 11 < (150 : ℝ) ^ 11 := by gcongr
    have he55 : (Real.exp 5) ^ 11 = Real.exp 55 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hnum : (150 : ℝ) ^ 11 < (2 * 10 ^ 26 : ℝ) := by norm_num
    linarith
  have hlog_gt : (55 : ℝ) < Real.log (d : ℝ) :=
    (Real.lt_log_iff_exp_lt hd_pos).mpr hexp55
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
  have hsq : (Real.log (d : ℝ) / 5) ^ 2 / 2 ≤ Real.exp (Real.log (d : ℝ) / 5) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ Real.log (d : ℝ) / 5) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hsum
    norm_num at hsum ⊢
    linarith
  have hpow5 : ((Real.log (d : ℝ) / 5) ^ 2 / 2) ^ 5 ≤ (d : ℝ) := by
    have hexp_d : (Real.exp (Real.log (d : ℝ) / 5)) ^ 5 = (d : ℝ) := by
      rw [← Real.exp_nat_mul]
      have hm : ((5 : ℕ) : ℝ) * (Real.log (d : ℝ) / 5) = Real.log (d : ℝ) := by push_cast; ring
      rw [hm, Real.exp_log hd_pos]
    calc ((Real.log (d : ℝ) / 5) ^ 2 / 2) ^ 5
        ≤ (Real.exp (Real.log (d : ℝ) / 5)) ^ 5 := by gcongr
      _ = (d : ℝ) := hexp_d
  have hpow10 : (Real.log (d : ℝ)) ^ 10 ≤ 312500000 * (d : ℝ) := by
    have hcalc : ((Real.log (d : ℝ) / 5) ^ 2 / 2) ^ 5 =
        (Real.log (d : ℝ)) ^ 10 / 312500000 := by ring
    rw [hcalc] at hpow5
    linarith
  have h55_5 : (312500000 : ℝ) ≤ (3 / 4 : ℝ) * (Real.log (d : ℝ)) ^ 5 := by
    have hgt : (55 : ℝ) ^ 5 < (Real.log (d : ℝ)) ^ 5 := by gcongr
    norm_num at hgt ⊢
    linarith
  have hmul : (Real.log (d : ℝ)) ^ 10 ≤ (3 / 4 : ℝ) * (Real.log (d : ℝ)) ^ 5 * (d : ℝ) :=
    hpow10.trans (mul_le_mul_of_nonneg_right h55_5 hd_pos.le)
  rw [div_le_iff₀ hd_pos]
  have hpow5_pos : 0 < (Real.log (d : ℝ)) ^ 5 := pow_pos hlog_pos 5
  have hsq5 : (Real.log (d : ℝ)) ^ 10 = (Real.log (d : ℝ)) ^ 5 * (Real.log (d : ℝ)) ^ 5 := by
    ring
  nlinarith

private lemma one_sub_quarter_pow_le_one_hundredth {B m : ℕ} (hm : 100 * 4 ^ B ≤ m) :
    (1 - (1 / 4 : ℝ) ^ B) ^ m ≤ 1 / 100 := by
  let x : ℝ := (1 / 4 : ℝ) ^ B
  have hx_nonneg : 0 ≤ x := by positivity
  have hx_le_one : x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1mx_nonneg : 0 ≤ 1 - x := sub_nonneg.mpr hx_le_one
  have h1px_pos : 0 < 1 + x := by linarith
  have hle_inv : 1 - x ≤ (1 + x)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1px_pos]
    nlinarith [sq_nonneg x]
  have hpow_le : (1 - x) ^ m ≤ ((1 + x) ^ m)⁻¹ := by
    calc (1 - x) ^ m ≤ ((1 + x)⁻¹) ^ m := by gcongr
      _ = ((1 + x) ^ m)⁻¹ := inv_pow (1 + x) m
  have hbern : (100 : ℝ) ≤ (1 + x) ^ m := by
    have hmul : (100 : ℝ) ≤ (m : ℝ) * x := by
      have hm_real : ((100 * 4 ^ B : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h4 : (4 : ℝ) ^ B * x = 1 := by
        dsimp [x]
        rw [← mul_pow]
        norm_num
      have hcast : ((100 * 4 ^ B : ℕ) : ℝ) = 100 * (4 : ℝ) ^ B := by push_cast; ring
      rw [hcast] at hm_real
      nlinarith [mul_le_mul_of_nonneg_right hm_real hx_nonneg]
    have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ x) m
    linarith
  calc (1 - x) ^ m ≤ ((1 + x) ^ m)⁻¹ := hpow_le
    _ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hbern
    _ = 1 / 100 := by norm_num

private lemma bondMeasure_inter_disjoint_blocks {V : Type*} (G : SimpleGraph V) (p : unitInterval)
    {ι : Type*} (E : ι → Finset G.edgeSet) (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (E j₁) (E j₂))
    (s : Finset ι) :
    let A : ι → Set (G.edgeSet → Bool) := fun j ↦ {ω | ∃ e ∈ E j, ω e = true}
    (G.bondMeasure p) (⋂ j ∈ s, A j) = ∏ j ∈ s, (G.bondMeasure p) (A j) := by
  classical
  intro A
  let Z : G.edgeSet → (G.edgeSet → Bool) → Bool := fun e ω ↦ ω e
  have hZ_indep : iIndepFun Z (G.bondMeasure p) := by
    rw [G.bondMeasure_def p, bernoulliHomMeasure_def]
    exact iIndepFun_eval_bernoulliProdMeasure _
  let S : ι → Set G.edgeSet := fun j ↦ (E j : Set G.edgeSet)
  let m : ι → MeasurableSpace (G.edgeSet → Bool) := fun j ↦ TauCeti.Probability.blockSigma Z (S j)
  have hA_meas : ∀ j : ι, MeasurableSet[m j] (A j) := by
    intro j
    have hA_eq : A j = ⋃ e ∈ E j, {ω : G.edgeSet → Bool | Z e ω = true} := by
      ext ω
      simp [A, Z]
    rw [hA_eq]
    refine Finset.measurableSet_biUnion (E j) fun e he ↦ ?_
    exact (measurableSet_singleton true).preimage
      (TauCeti.Probability.measurable_blockSigma_of_mem he)
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    have hdisj_at : Disjoint (S a) (⋃ j ∈ t, S j) := by
      rw [Set.disjoint_iUnion₂_right]
      intro j hj
      exact Finset.disjoint_coe.mpr (hdisj (fun heq ↦ ha (heq ▸ hj)))
    have hindep_at : Indep (m a) (⨆ j ∈ t, m j) (G.bondMeasure p) := by
      have hsup_eq : (⨆ j ∈ t, m j) = TauCeti.Probability.blockSigma Z (⋃ j ∈ t, S j) := by
        apply le_antisymm
        · exact iSup₂_le fun j hj ↦
            TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hj)
        · rw [TauCeti.Probability.blockSigma_le_iff]
          intro e he
          obtain ⟨j, hj, hej⟩ := Set.mem_iUnion₂.mp he
          exact Measurable.mono (TauCeti.Probability.measurable_blockSigma_of_mem hej)
            (le_iSup₂ (f := fun k (_ : k ∈ t) ↦ m k) j hj) le_rfl
      rw [hsup_eq]
      exact TauCeti.Probability.indep_blockSigma_of_disjoint hZ_indep
        (fun e ↦ measurable_pi_apply e) hdisj_at
    have hfa : MeasurableSet[m a] (A a) := hA_meas a
    have hft : MeasurableSet[⨆ j ∈ t, m j] (⋂ j ∈ t, A j) := by
      refine Finset.measurableSet_biInter t fun j hj ↦ ?_
      exact (le_iSup₂ (f := fun k (_ : k ∈ t) ↦ m k) j hj) _ (hA_meas j)
    have hind := (Indep_iff (m a) (⨆ j ∈ t, m j) (G.bondMeasure p)).mp hindep_at
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      hind (A a) (⋂ j ∈ t, A j) hfa hft, ih]

/-- Counterexample to the unbounded-order statement of Theorem `\ref{th: general}`
(`main.tex:253-255`): for `ε = 1 / 4`, `p = 3 / 4`, `C₀ = 1`, and every `d₀ : ℕ`, there exist
an even `d ≥ d₀`, a nonempty finite type `V`, and a `d`-regular graph `G` on `V` satisfying
`(log d)^5 / d ≤ p` and the backward-neighborhood bound `≤ C₀ * log d` at every distance
`1 ≤ k ≤ log d`, yet the probability that `G.bondOpenGraph ω` contains a `(1 - ε)`-spanning
subgraph with all degrees within `(1 ± ε) * d * p` is at most `1 / 100`. -/
theorem general_theorem_counterexample :
    let ε : ℝ := 1 / 4
    let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    let C₀ : ℝ := 1
    ∀ d₀ : ℕ, ∃ (d : ℕ) (V : Type) (_ : Fintype V) (_ : Nonempty V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      d₀ ≤ d ∧ 2 ∣ d ∧ G.IsRegularOfDegree d ∧
      (Real.log (d : ℝ)) ^ 5 / (d : ℝ) ≤ (p : ℝ) ∧
      (∀ (v : V) (k : ℕ), 1 ≤ k → (k : ℝ) ≤ Real.log (d : ℝ) → ∀ u : V,
        G.edist v u = (k : ℕ∞) →
          let _ := Classical.propDecidable
          (((G.neighborFinset u).filter fun w ↦
            ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ G.edist v w = (i : ℕ∞)).card : ℝ) ≤
            C₀ * Real.log (d : ℝ)) ∧
      (G.bondMeasure p).real {ω | ∃ S : Finset V,
        (1 - ε) * (Fintype.card V : ℝ) ≤ (S.card : ℝ) ∧
        ∀ v : S,
          |1 - (((G.bondOpenGraph ω).induce (S : Set V)).degree v : ℝ) /
            ((d : ℝ) * (p : ℝ))| ≤ ε} ≤ 1 / 100 := by
  dsimp only
  let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  intro d₀
  let d : ℕ := 2 * max d₀ (10 ^ 26)
  have hd_ge : d₀ ≤ d :=
    le_trans (le_max_left d₀ (10 ^ 26)) (Nat.le_mul_of_pos_left _ (by decide))
  have hd_26 : 2 * 10 ^ 26 ≤ d := Nat.mul_le_mul_left 2 (le_max_right d₀ (10 ^ 26))
  have hd_even : 2 ∣ d := ⟨max d₀ (10 ^ 26), rfl⟩
  have hd2 : 2 ≤ d := le_trans (by decide : 2 ≤ 2 * 10 ^ 26) hd_26
  have hlog_dens : (Real.log (d : ℝ)) ^ 5 / (d : ℝ) ≤ (p : ℝ) :=
    log_pow_five_div_le_three_fourths hd_26
  have hlog_ge1 : 1 ≤ Real.log (d : ℝ) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd2
      exact_mod_cast this
    have hexp1 : Real.exp 1 < (d : ℝ) := by
      have h1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
      have hd_r : (2 * 10 ^ 26 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_26
      linarith
    exact ((Real.lt_log_iff_exp_lt hd_pos).mpr hexp1).le
  let ℓ : ℕ := 2 * Nat.floor (Real.log (d : ℝ)) + 3
  have hℓ3 : 3 ≤ ℓ := by omega
  obtain ⟨n₀, hn₀_pos, _, G₀, hdec₀, hreg₀, hgirth₀⟩ := SimpleGraph.exists_erdos_sachs hd2 hℓ3
  have heven_G₀ : ∀ v : Fin n₀, Even (G₀.degree v) := fun v ↦ by
    rw [hreg₀ v]
    rcases hd_even with ⟨q, hq⟩
    exact ⟨q, by omega⟩
  obtain ⟨dir, hdec_dir, hdir_adj, hdir_anti, hdir_bal⟩ :=
    exists_balanced_orientation G₀ heven_G₀
  let m : ℕ := max 2 (100 * 4 ^ (n₀ * (d / 2)))
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_ge : 100 * 4 ^ (n₀ * (d / 2)) ≤ m := le_max_right _ _
  let _ : NeZero m := ⟨by omega⟩
  let _ : NeZero (2 * m) := ⟨by omega⟩
  let V : Type := Fin n₀ × ZMod (2 * m)
  let _ : Fintype V := inferInstance
  have hV_nonempty : Nonempty V := ⟨(⟨0, hn₀_pos⟩, 0)⟩
  let G : SimpleGraph V := cyclicLift G₀ dir (2 * m)
  have hreg_G : G.IsRegularOfDegree d :=
    cyclicLift_isRegularOfDegree hdir_adj hdir_anti hreg₀ (by omega)
  have hanti_dir : ∀ u v, ¬ (dir u v ∧ dir v u) := by
    intro u v ⟨huv, hvu⟩
    rcases hdir_anti u v (hdir_adj u v huv) with ⟨_, hn⟩ | ⟨_, hn⟩
    · exact hn hvu
    · exact hn huv
  have hgirth_G : (ℓ : ℕ∞) ≤ G.egirth := le_egirth_cyclicLift hanti_dir (2 * m) hgirth₀
  refine ⟨d, V, inferInstance, hV_nonempty, G, inferInstance, hd_ge, hd_even, hreg_G,
    hlog_dens, ?_, ?_⟩
  · intro v k hk1 hk_log u hvu
    let _ := Classical.propDecidable
    have hk_floor : k ≤ Nat.floor (Real.log (d : ℝ)) := Nat.le_floor hk_log
    have h2k3 : 2 * k + 3 ≤ ℓ := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hk_floor) 3
    have hcard_le_one : ((G.neighborFinset u).filter fun w ↦
        ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ G.edist v w = (i : ℕ∞)).card ≤ 1 :=
      card_backward_neighbors_le_one_of_le_egirth G hk1 h2k3 hgirth_G hvu
    have hcard_real : (((G.neighborFinset u).filter fun w ↦
        ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ G.edist v w = (i : ℕ∞)).card : ℝ) ≤ 1 := by
      exact_mod_cast hcard_le_one
    linarith
  · let E : Fin m → Finset G.edgeSet := fun j ↦ cyclicLiftBlockEdges G₀ dir j
    let A : Fin m → Set (G.edgeSet → Bool) := fun j ↦ {ω | ∃ e ∈ E j, ω e = true}
    let Good : Set (G.edgeSet → Bool) := {ω | ∃ S : Finset V,
      (1 - (1 / 4 : ℝ)) * (Fintype.card V : ℝ) ≤ (S.card : ℝ) ∧
      ∀ v : S,
        |1 - (((G.bondOpenGraph ω).induce (S : Set V)).degree v : ℝ) /
          ((d : ℝ) * (p : ℝ))| ≤ (1 / 4 : ℝ)}
    have hsub : Good ⊆ ⋂ j : Fin m, A j := by
      intro ω hω
      simp only [Set.mem_iInter]
      intro j
      by_contra hnot
      have hclosed : ∀ e ∈ E j, ω e = false := by
        intro e he
        by_contra htrue
        have htr : ω e = true := Bool.eq_true_of_not_eq_false htrue
        exact hnot ⟨e, he, htr⟩
      obtain ⟨S, hS_card, hS_deg⟩ := hω
      have hS_ne : S.Nonempty := by
        rw [← Finset.card_pos]
        have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
        have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by linarith
        exact_mod_cast hcard_pos
      have hS_deg_gt : ∀ v : S, ((d / 2 : ℕ) : ℝ) <
          (((G.bondOpenGraph ω).induce (S : Set V)).degree v : ℝ) := by
        intro v
        have hv := hS_deg v
        have hp_eq : (p : ℝ) = 3 / 4 := rfl
        rw [hp_eq] at hv
        set deg : ℝ := (((G.bondOpenGraph ω).induce (S : Set V)).degree v : ℝ)
        have hv_abs : 1 - deg / ((d : ℝ) * (3 / 4 : ℝ)) ≤ 1 / 4 := by
          convert (abs_le.mp hv).2
        have hv_low : (3 / 4 : ℝ) ≤ deg / ((d : ℝ) * (3 / 4 : ℝ)) := by linarith
        have hdp_pos : (0 : ℝ) < (d : ℝ) * (3 / 4 : ℝ) := by positivity
        have hmul : (9 / 16 : ℝ) * (d : ℝ) ≤ deg := by
          have := (le_div_iff₀ hdp_pos).mp hv_low
          linarith
        have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
        have hhalf : ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) / 2 := by
          have h2 : (2 : ℝ) * ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) := by
            exact_mod_cast Nat.mul_div_le d 2
          linarith
        linarith
      exact empty_block_cascade hm2 hdir_adj hdir_anti hdir_bal hreg₀ ω j hclosed S
        hS_deg_gt hS_ne
    have hprod_meas :
        (G.bondMeasure p) (⋂ j : Fin m, A j) = ∏ j : Fin m, (G.bondMeasure p) (A j) := by
      have hinter_eq : (⋂ j : Fin m, A j) = ⋂ j ∈ (Finset.univ : Finset (Fin m)), A j := by
        ext ω
        simp
      rw [hinter_eq]
      exact bondMeasure_inter_disjoint_blocks G p E (cyclicLiftBlockEdges_disjoint G₀ dir)
        Finset.univ
    have hprod_real : (G.bondMeasure p).real (⋂ j : Fin m, A j) =
        ∏ j : Fin m, (G.bondMeasure p).real (A j) := by
      simp only [measureReal_def, hprod_meas, ENNReal.toReal_prod]
    have hA_val :
        ∀ j : Fin m, (G.bondMeasure p).real (A j) = 1 - (1 / 4 : ℝ) ^ (n₀ * (d / 2)) := by
      intro j
      have hA_meas : MeasurableSet (A j) := by
        have hA_eq : A j = ⋃ e ∈ E j, {ω : G.edgeSet → Bool | ω e = true} := by
          ext ω
          simp [A]
        rw [hA_eq]
        exact Finset.measurableSet_biUnion (E j) fun e _ ↦
          (measurableSet_singleton true).preimage (measurable_pi_apply e)
      have hcompl_eq : (A j)ᶜ = (fun (ω : G.edgeSet → Bool) (e : E j) ↦ ω e.1) ⁻¹'
          {fun _ : E j ↦ false} := by
        ext ω
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, Set.mem_preimage,
          Set.mem_singleton_iff, A]
        constructor
        · intro h
          ext e
          exact Bool.eq_false_iff.mpr (h e.1 e.2)
        · intro h e he he_true
          have := congrFun h ⟨e, he⟩
          simp_all
      have hmeas_proj : Measurable (fun (ω : G.edgeSet → Bool) (e : E j) ↦ ω e.1) :=
        Measurable.of_eval fun e ↦ measurable_pi_apply e.1
      have hcompl_val : (G.bondMeasure p).real (A j)ᶜ = (1 / 4 : ℝ) ^ (n₀ * (d / 2)) := by
        rw [hcompl_eq, G.bondMeasure_def p,
          ← map_measureReal_apply hmeas_proj (measurableSet_singleton _),
          map_precomp_bernoulliHomMeasure Subtype.val_injective p, bernoulliHomMeasure_def,
          bernoulliProdMeasure_real_singleton]
        have hcard_j : (E j).card = n₀ * (d / 2) :=
          cyclicLiftBlockEdges_card hm2 hdir_adj hdir_anti hdir_bal hreg₀ j
        simp only [Bool.false_eq_true, ↓reduceIte, Finset.prod_const, Finset.card_univ,
          Fintype.card_coe, hcard_j]
        have hp_val : (1 - (p : ℝ)) = 1 / 4 := by
          change 1 - (3 / 4 : ℝ) = 1 / 4
          norm_num
        rw [hp_val]
      have hprob_compl := MeasureTheory.probReal_compl_eq_one_sub (μ := G.bondMeasure p) hA_meas
      linarith
    have hinter_le : (G.bondMeasure p).real (⋂ j : Fin m, A j) ≤ 1 / 100 := by
      rw [hprod_real]
      have hprod_eq : ∏ j : Fin m, (G.bondMeasure p).real (A j) =
          (1 - (1 / 4 : ℝ) ^ (n₀ * (d / 2))) ^ m := by
        simp [hA_val]
      rw [hprod_eq]
      exact one_sub_quarter_pow_le_one_hundredth hm_ge
    exact (measureReal_mono hsub).trans hinter_le

end GeneralTheoremCounterexample

end Papers.arxiv_2407_16458
