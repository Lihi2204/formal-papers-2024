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

public import PaperLib.Probability.Percolation.GraphPercolation
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Papers.arxiv_2407_16458.Basic

import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
import PaperLib.Probability.Percolation.CorrelationInequality
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Large Matchings in Percolated Regular Graphs (`arXiv:2407.16458`)

This module formalizes Theorem `th: matching` of Diskin–Erde–Kang–Krivelevich
(`arXiv:2407.16458`): for every `ε > 0`, there exists `C > 0` such that bond percolation at
density `p ≥ C / d` on any sufficiently large `d`-regular simple graph with `d ≥ C` contains a
matching covering at least `(1 - ε) * |V(G)|` vertices with high probability.

## Main declarations

* `Papers.arxiv_2407_16458.highDegreeVerts`: the set `V_0` of vertices of degree at least `M`
  in `G.bondOpenGraph ω`.
* `Papers.arxiv_2407_16458.badEdges`: the set `E_0` of open edges incident to `V_0`.
* `Papers.arxiv_2407_16458.prunedGraph`: the pruned subgraph `H` obtained by removing edges
  incident to `V_0`.
* `Papers.arxiv_2407_16458.large_matching_whp`: existence of a matching covering at least
  `(1 - ε) * |V(G)|` vertices whp in `G.bondMeasure p` for `p ≥ C / d`.

## Source correspondence

* `main.tex` (`arXiv:2407.16458`):
  - Theorem  (Section 1) and its proof (Section 2.1): `large_matching_whp`,
    using the Bernstein-repaired bounded-differences inequality `bernoulli_bounded_diff_bernstein`
    (`Basic.lean`) for concentration of `|E_0|` and `|E(G_p)|`.
-/

public section

namespace Papers.arxiv_2407_16458

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Finset
open scoped Papers.arxiv_2407_16458

/-! ### 1. High-Degree Vertices, Bad Edges, and the Pruned Graph -/

section PruningDefs

/-- The set `V_0` of vertices whose degree in `G.bondOpenGraph ω` is at least `M`. -/
noncomputable def highDegreeVerts {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (M : ℝ) (ω : G.edgeSet → Bool) : Finset V :=
  let _ : DecidablePred (fun v : V ↦ M ≤ ((G.bondOpenGraph ω).degree v : ℝ)) :=
    Classical.decPred _
  Finset.univ.filter fun v ↦ M ≤ ((G.bondOpenGraph ω).degree v : ℝ)

/-- Definitional expansion of `highDegreeVerts`. -/
theorem highDegreeVerts_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (M : ℝ) (ω : G.edgeSet → Bool) :
    highDegreeVerts G M ω =
      let _ : DecidablePred (fun v : V ↦ M ≤ ((G.bondOpenGraph ω).degree v : ℝ)) :=
        Classical.decPred _
      Finset.univ.filter fun v ↦ M ≤ ((G.bondOpenGraph ω).degree v : ℝ) := by
  rfl

/-- Membership characterization for `highDegreeVerts`. -/
@[simp]
theorem mem_highDegreeVerts {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (M : ℝ) (ω : G.edgeSet → Bool) (v : V) :
    v ∈ highDegreeVerts G M ω ↔ M ≤ ((G.bondOpenGraph ω).degree v : ℝ) := by
  rw [highDegreeVerts_def, Finset.mem_filter]
  simp

/-- The set `E_0` of open edges in `G.bondOpenGraph ω` having at least one endpoint in
`highDegreeVerts G M ω`. -/
noncomputable def badEdges {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : ℝ) (ω : G.edgeSet → Bool) : Finset G.edgeSet :=
  let _ := Classical.decEq V
  Finset.univ.filter fun e ↦ ω e = true ∧ ∃ v ∈ (e.1 : Sym2 V), v ∈ highDegreeVerts G M ω

/-- Definitional expansion of `badEdges`. -/
theorem badEdges_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : ℝ) (ω : G.edgeSet → Bool) :
    badEdges G M ω =
      let _ := Classical.decEq V
      Finset.univ.filter fun e ↦ ω e = true ∧ ∃ v ∈ (e.1 : Sym2 V), v ∈ highDegreeVerts G M ω := by
  rfl

/-- Membership characterization for `badEdges`. -/
@[simp]
theorem mem_badEdges {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : ℝ) (ω : G.edgeSet → Bool) (e : G.edgeSet) :
    e ∈ badEdges G M ω ↔ ω e = true ∧ ∃ v ∈ (e.1 : Sym2 V), v ∈ highDegreeVerts G M ω := by
  classical
  simp [badEdges_def]

/-- The pruned graph `H = G_p[V \ V_0]` retaining edges of `G.bondOpenGraph ω` with both
endpoints outside `highDegreeVerts G M ω`. -/
noncomputable def prunedGraph {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : ℝ) (ω : G.edgeSet → Bool) : SimpleGraph V where
  Adj u v := (G.bondOpenGraph ω).Adj u v ∧
    u ∉ highDegreeVerts G M ω ∧ v ∉ highDegreeVerts G M ω
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ (G.bondOpenGraph ω).loopless.irrefl _ h.1⟩

/-- Definitional expansion of `prunedGraph`. -/
theorem prunedGraph_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : ℝ) (ω : G.edgeSet → Bool) :
    prunedGraph G M ω =
      { Adj := fun u v ↦ (G.bondOpenGraph ω).Adj u v ∧
          u ∉ highDegreeVerts G M ω ∧ v ∉ highDegreeVerts G M ω
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h ↦ (G.bondOpenGraph ω).loopless.irrefl _ h.1⟩ } := by
  rfl

/-- Adjacency characterization for `prunedGraph`. -/
@[simp]
theorem prunedGraph_adj {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : ℝ) (ω : G.edgeSet → Bool) (u v : V) :
    (prunedGraph G M ω).Adj u v ↔
      (G.bondOpenGraph ω).Adj u v ∧ u ∉ highDegreeVerts G M ω ∧ v ∉ highDegreeVerts G M ω := by
  rw [prunedGraph_def]

/-- `prunedGraph G M ω` is a spanning subgraph of `G.bondOpenGraph ω`. -/
theorem prunedGraph_le_bondOpenGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (M : ℝ) (ω : G.edgeSet → Bool) :
    prunedGraph G M ω ≤ G.bondOpenGraph ω :=
  fun _ _ h ↦ ((prunedGraph_adj G M ω _ _).mp h).1

/-- When `0 < M`, every vertex of `prunedGraph G M ω` has degree strictly less than `M`. -/
theorem prunedGraph_degree_lt {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : ℝ} (hM : 0 < M) (ω : G.edgeSet → Bool) (v : V)
    [Fintype ((prunedGraph G M ω).neighborSet v)] :
    ((prunedGraph G M ω).degree v : ℝ) < M := by
  by_cases hv : v ∈ highDegreeVerts G M ω
  · have hiso : (prunedGraph G M ω).degree v = 0 := by
      rw [SimpleGraph.degree_eq_zero]
      intro w hw
      exact ((prunedGraph_adj G M ω v w).mp hw).2.1 hv
    simpa [hiso] using hM
  · have hv' : ((G.bondOpenGraph ω).degree v : ℝ) < M := by
      simpa [mem_highDegreeVerts] using hv
    have hle : (prunedGraph G M ω).degree v ≤ (G.bondOpenGraph ω).degree v :=
      SimpleGraph.degree_le_of_le (prunedGraph_le_bondOpenGraph G M ω)
    exact (Nat.cast_le.mpr hle).trans_lt hv'

/-- Edge-count decomposition `#E(H) + #E_0 = #E(G_p)`. -/
theorem card_prunedGraph_edgeFinset_add_card_badEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : ℝ) (ω : G.edgeSet → Bool)
    [Fintype (prunedGraph G M ω).edgeSet] :
    #(prunedGraph G M ω).edgeFinset + #(badEdges G M ω) = #(G.bondOpenGraph ω).edgeFinset := by
  classical
  let Ebad : Finset (Sym2 V) := (badEdges G M ω).image Subtype.val
  have hbad_card : Ebad.card = #(badEdges G M ω) :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hdisj : Disjoint (prunedGraph G M ω).edgeFinset Ebad := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he2 with ⟨e', he', rfl⟩
    rw [mem_badEdges] at he'
    rcases he' with ⟨-, v, hv, hv0⟩
    rw [SimpleGraph.mem_edgeFinset] at he1
    induction heq : e'.1 using Sym2.ind with | _ a b =>
      rw [heq] at he1 hv
      have hadj : (prunedGraph G M ω).Adj a b := he1
      rw [prunedGraph_adj] at hadj
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact hadj.2.1 hv0
      · exact hadj.2.2 hv0
  have hunion : (prunedGraph G M ω).edgeFinset ∪ Ebad = (G.bondOpenGraph ω).edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ a b =>
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Finset.mem_image, Subtype.exists, Ebad, prunedGraph_adj, bondOpenGraph_adj]
      constructor
      · rintro (⟨h, -, -⟩ | ⟨e', he', hbad, rfl⟩)
        · exact h
        · rw [mem_badEdges] at hbad
          exact ⟨he', hbad.1⟩
      · rintro ⟨hadj, hω⟩
        by_cases ha : a ∈ highDegreeVerts G M ω
        · right
          refine ⟨s(a, b), G.mem_edgeSet.mpr hadj, ?_, rfl⟩
          exact (mem_badEdges G M ω _).mpr ⟨hω, a, Sym2.mem_mk_left a b, ha⟩
        · by_cases hb : b ∈ highDegreeVerts G M ω
          · right
            refine ⟨s(a, b), G.mem_edgeSet.mpr hadj, ?_, rfl⟩
            exact (mem_badEdges G M ω _).mpr ⟨hω, b, Sym2.mem_mk_right a b, hb⟩
          · left
            exact ⟨⟨hadj, hω⟩, ha, hb⟩
  rw [← hbad_card, ← Finset.card_union_of_disjoint hdisj, hunion]

end PruningDefs

/-! ### 2. Probabilistic Estimates and Deterministic Matching Extraction -/

section Helpers

private lemma incident_edge_inj {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (v : V) :
    Function.Injective (fun w : G.neighborFinset v ↦
      (⟨s(v, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v w.1).mp w.2)⟩ : G.edgeSet)) := by
  intro w₁ w₂ h
  have hs : s(v, w₁.1) = s(v, w₂.1) := congrArg Subtype.val h
  rw [Sym2.eq_iff] at hs
  rcases hs with ⟨_, heq⟩ | ⟨h1, _⟩
  · exact Subtype.ext heq
  · exfalso
    have hadj2 : G.Adj v w₂.1 := (G.mem_neighborFinset v w₂.1).mp w₂.2
    exact G.ne_of_adj hadj2 h1

private lemma map_boolToNat_bernoulliMeasure (p : unitInterval) :
    (bernoulliMeasure true false p).map (fun b : Bool ↦ if b then (1 : ℕ) else 0) =
      Ber((1 : ℕ), 0, p) := by
  refine Measure.ext_iff_singleton.mpr fun n ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton n)]
  rcases n with _ | _ | n
  · have hpre : (fun b : Bool ↦ if b then (1 : ℕ) else 0) ⁻¹' {(0 : ℕ)} = {false} := by
      ext b; cases b <;> simp
    rw [hpre, bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false)
      (by simp) rfl, bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton 0)
      (by simp) rfl]
  · have hpre : (fun b : Bool ↦ if b then (1 : ℕ) else 0) ⁻¹' {(1 : ℕ)} = {true} := by
      ext b; cases b <;> simp
    rw [hpre, bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true)
      rfl (by simp), bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton 1)
      rfl (by simp)]
  · have hpre : (fun b : Bool ↦ if b then (1 : ℕ) else 0) ⁻¹' {(n + 2 : ℕ)} = ∅ := by
      ext b; cases b <;> simp
    rw [hpre, measure_empty, bernoulliMeasure_apply_of_notMem_of_notMem p
      (measurableSet_singleton (n + 2)) (by simp) (by simp)]

private lemma hasLaw_sum_indicator_of_injective {V : Type*} (G : SimpleGraph V) (p : unitInterval)
    {ι : Type*} [Fintype ι] {inc : ι → G.edgeSet} (hinc : Function.Injective inc) :
    HasLaw (fun ω : G.edgeSet → Bool ↦ ∑ i : ι, if ω (inc i) then (1 : ℕ) else 0)
      Bin(Fintype.card ι, p) (G.bondMeasure p) := by
  let proj : (G.edgeSet → Bool) → (ι → ℕ) := fun ω i ↦ if ω (inc i) then 1 else 0
  have hmap_bool : (G.bondMeasure p).map (fun ω i ↦ ω (inc i)) = bernoulliHomMeasure ι p := by
    rw [bondMeasure_def]
    exact map_precomp_bernoulliHomMeasure hinc p
  have hmeas_inc : Measurable (fun (ω : G.edgeSet → Bool) i ↦ ω (inc i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (inc i)
  have hmeas_nat : Measurable (fun (z : ι → Bool) i ↦ if z i then (1 : ℕ) else 0) :=
    Measurable.of_eval fun i ↦
      (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℕ) else 0)).comp
        (measurable_pi_apply i)
  have hmap_nat : (G.bondMeasure p).map proj = Measure.pi (fun _ : ι ↦ Ber((1 : ℕ), 0, p)) := by
    have hcomp : proj = (fun (z : ι → Bool) i ↦ if z i then 1 else 0) ∘
        (fun (ω : G.edgeSet → Bool) i ↦ ω (inc i)) := rfl
    rw [hcomp, ← Measure.map_map hmeas_nat hmeas_inc, hmap_bool,
      bernoulliHomMeasure_def, bernoulliProdMeasure_eq_pi]
    have hpi_eq := Measure.pi_map_pi (μ := fun _ : ι ↦ bernoulliMeasure true false p)
      (f := fun _ ↦ fun b : Bool ↦ if b then (1 : ℕ) else 0)
      (fun _ ↦ (measurable_of_countable
        (fun b : Bool ↦ if b then (1 : ℕ) else 0)).aemeasurable)
    simpa [map_boolToNat_bernoulliMeasure] using hpi_eq
  have hsum_law := hasLaw_sum_pi_bernoulliMeasure ι p
  have hmeas_sum : Measurable (fun z : ι → ℕ ↦ ∑ i : ι, z i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have hmeas_proj : Measurable proj := hmeas_nat.comp hmeas_inc
  refine ⟨(hmeas_sum.comp hmeas_proj).aemeasurable, ?_⟩
  have hcomp2 : (fun ω : G.edgeSet → Bool ↦ ∑ i : ι, if ω (inc i) then (1 : ℕ) else 0) =
      (fun z : ι → ℕ ↦ ∑ i : ι, z i) ∘ proj := rfl
  rw [hcomp2, ← Measure.map_map hmeas_sum hmeas_proj, hmap_nat]
  exact hsum_law.map_eq

private lemma integral_card_badEdges_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (p₀ : unitInterval)
    {C δ : ℝ} (hδ0 : 0 < δ) (hC2 : 2 ≤ C) (hCd : C ≤ (d : ℝ)) (hp₀ : (p₀ : ℝ) = C / (d : ℝ))
    (hδC1 : 2 ≤ δ * C) (hδC2 : δ * C / 2 ≤ C - 1) :
    ∫ ω, ((badEdges G ((1 + δ) * C) ω).card : ℝ) ∂G.bondMeasure p₀ ≤
      (Fintype.card V : ℝ) * C * Real.exp (-(δ * C / 2) ^ 2 / (3 * C)) := by
  classical
  set M₀ : ℝ := (1 + δ) * C
  let inc : ∀ v : V, G.neighborFinset v → G.edgeSet := fun v w ↦
    ⟨s(v, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v w.1).mp w.2)⟩
  have hpair_le : ∀ ω : G.edgeSet → Bool,
      ((badEdges G M₀ ω).card : ℝ) ≤
        ∑ v : V, ∑ w : G.neighborFinset v,
          if ω (inc v w) = true ∧ M₀ ≤ ((G.bondOpenGraph ω).degree v : ℝ) then (1 : ℝ) else 0 := by
    intro ω
    let S : Finset (Σ v : V, G.neighborFinset v) :=
      Finset.univ.filter fun vw ↦
        ω (inc vw.1 vw.2) = true ∧ M₀ ≤ ((G.bondOpenGraph ω).degree vw.1 : ℝ)
    have hsub : badEdges G M₀ ω ⊆ S.image (fun vw ↦ inc vw.1 vw.2) := by
      intro e he
      rw [mem_badEdges] at he
      rcases he with ⟨hω, v, hv, hv0⟩
      let w : V := Sym2.Mem.other hv
      have he_eq : s(v, w) = e.1 := Sym2.other_spec hv
      have hadj : G.Adj v w := G.mem_edgeSet.mp (he_eq.symm ▸ e.2)
      have hw : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hadj
      have he_sub : inc v ⟨w, hw⟩ = e := Subtype.ext he_eq
      refine Finset.mem_image.mpr ⟨⟨v, ⟨w, hw⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        he_sub⟩
      · rwa [he_sub]
      · exact (mem_highDegreeVerts G M₀ ω v).mp hv0
    have hcard_le : (badEdges G M₀ ω).card ≤ S.card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    have hS_card : (S.card : ℝ) = ∑ v : V, ∑ w : G.neighborFinset v,
        if ω (inc v w) = true ∧ M₀ ≤ ((G.bondOpenGraph ω).degree v : ℝ) then (1 : ℝ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs <;> simp
    exact hS_card ▸ (Nat.cast_le.mpr hcard_le)
  have hint_le : ∫ ω, ((badEdges G M₀ ω).card : ℝ) ∂G.bondMeasure p₀ ≤
      ∑ v : V, ∑ w : G.neighborFinset v,
        (G.bondMeasure p₀).real
          {ω | ω (inc v w) = true ∧ M₀ ≤ ((G.bondOpenGraph ω).degree v : ℝ)} := by
    have h1 := integral_mono (μ := G.bondMeasure p₀)
      Integrable.of_finite Integrable.of_finite hpair_le
    refine h1.trans_eq ?_
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hm : MeasurableSet
        {ω : G.edgeSet → Bool |
          ω (inc v w) = true ∧ M₀ ≤ ((G.bondOpenGraph ω).degree v : ℝ)} := by
      rw [MeasurableSet, measurableSpace_pi_bool_eq_top]
      trivial
    have hind : (fun ω : G.edgeSet → Bool ↦
        if ω (inc v w) = true ∧ M₀ ≤ ((G.bondOpenGraph ω).degree v : ℝ) then (1 : ℝ) else 0) =
        {ω : G.edgeSet → Bool |
          ω (inc v w) = true ∧ M₀ ≤ ((G.bondOpenGraph ω).degree v : ℝ)}.indicator 1 := by
      ext ω; simp [Set.indicator]
    rw [hind, integral_indicator_one hm]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd_ge_two : 2 ≤ d := by
    by_contra! hlt
    have h1 : (d : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hlt
    linarith
  have hμ_le : (((d - 1 : ℕ) : ℝ) * (p₀ : ℝ)) ≤ C := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, hp₀]
    have hsub : ((d : ℝ) - 1) * (C / (d : ℝ)) = C - C / (d : ℝ) := by
      field_simp [hd_pos.ne']
    rw [hsub]
    have hpos : 0 ≤ C / (d : ℝ) := div_nonneg (by linarith) hd_pos.le
    linarith
  have hμ_ge : C - 1 ≤ (((d - 1 : ℕ) : ℝ) * (p₀ : ℝ)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, hp₀]
    have hsub : ((d : ℝ) - 1) * (C / (d : ℝ)) = C - C / (d : ℝ) := by
      field_simp [hd_pos.ne']
    rw [hsub]
    have hle1 : C / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr hCd
    linarith
  have hμ_pos : 0 < (((d - 1 : ℕ) : ℝ) * (p₀ : ℝ)) := by linarith
  have hterm_le : ∀ (v : V) (w : G.neighborFinset v),
      (G.bondMeasure p₀).real
          {ω | ω (inc v w) = true ∧ M₀ ≤ ((G.bondOpenGraph ω).degree v : ℝ)} ≤
        (C / (d : ℝ)) * Real.exp (-(δ * C / 2) ^ 2 / (3 * C)) := by
    intro v w
    let e : G.edgeSet := inc v w
    let S' : Finset (G.neighborFinset v) := Finset.univ.erase w
    let degRest : (G.edgeSet → Bool) → ℕ :=
      fun ω ↦ ∑ u ∈ S', if ω (inc v u) then 1 else 0
    have hdeg_split : ∀ ω : G.edgeSet → Bool,
        (G.bondOpenGraph ω).degree v = (if ω e then 1 else 0) + degRest ω := by
      intro ω
      rw [bondDegree_eq_sum G ω v, ← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have hev_eq : {ω : G.edgeSet → Bool |
        ω e = true ∧ M₀ ≤ ((G.bondOpenGraph ω).degree v : ℝ)} =
        ((fun ω ↦ ω e) ⁻¹' {true}) ∩ (degRest ⁻¹' {k : ℕ | M₀ - 1 ≤ (k : ℝ)}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      rw [hdeg_split ω]
      constructor
      · rintro ⟨hω, hdeg⟩
        refine ⟨hω, ?_⟩
        simp only [hω, ↓reduceIte, Nat.cast_add, Nat.cast_one] at hdeg
        linarith
      · rintro ⟨hω, hdeg⟩
        refine ⟨hω, ?_⟩
        simp only [hω, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        linarith
    have hindep : IndepFun (fun ω : G.edgeSet → Bool ↦ ω e) degRest (G.bondMeasure p₀) := by
      have hdisj : Disjoint ({e} : Set G.edgeSet) ({e}ᶜ : Set G.edgeSet) :=
        disjoint_compl_right
      have hind := indepFun_domRestrict_bernoulliProdMeasure (fun _ : G.edgeSet ↦ p₀) hdisj
      rw [← bernoulliHomMeasure_def, ← G.bondMeasure_def p₀] at hind
      let φ : (({e} : Set G.edgeSet) → Bool) → Bool := fun z ↦ z ⟨e, Set.mem_singleton e⟩
      let ψ : (({e}ᶜ : Set G.edgeSet) → Bool) → ℕ := fun z ↦
        ∑ u ∈ S', if h : inc v u ∈ ({e}ᶜ : Set G.edgeSet) then
          if z ⟨inc v u, h⟩ then 1 else 0
        else 0
      have hcomp1 : (fun ω : G.edgeSet → Bool ↦ ω e) = φ ∘ ({e} : Set G.edgeSet).domRestrict :=
        rfl
      have hcomp2 : degRest = ψ ∘ ({e}ᶜ : Set G.edgeSet).domRestrict := by
        ext ω
        dsimp only [degRest, ψ, Function.comp_apply]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hu_ne : u ≠ w := (Finset.mem_erase.mp hu).1
        have hmem : inc v u ∈ ({e}ᶜ : Set G.edgeSet) := by
          intro heq
          exact hu_ne (incident_edge_inj v heq)
        by_cases hval : ω (inc v u) = true <;> simp [hmem, Set.domRestrict_apply, hval]
      rw [hcomp1, hcomp2]
      exact hind.comp (measurable_of_countable φ) (measurable_of_countable ψ)
    have hm1 : MeasurableSet ({true} : Set Bool) := measurableSet_singleton true
    have hm2 : MeasurableSet ({k : ℕ | M₀ - 1 ≤ (k : ℝ)} : Set ℕ) :=
      (Set.to_countable _).measurableSet
    have hmul : (G.bondMeasure p₀).real
        (((fun ω ↦ ω e) ⁻¹' {true}) ∩ (degRest ⁻¹' {k : ℕ | M₀ - 1 ≤ (k : ℝ)})) =
        (G.bondMeasure p₀).real {ω | ω e = true} *
          (G.bondMeasure p₀).real {ω | M₀ - 1 ≤ (degRest ω : ℝ)} := by
      rw [measureReal_def, hindep.measure_inter_preimage_eq_mul _ _ hm1 hm2,
        ENNReal.toReal_mul]
      rfl
    have hfirst : (G.bondMeasure p₀).real {ω | ω e = true} = C / (d : ℝ) := by
      rw [G.bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true, hp₀]
    have hlaw_rest : HasLaw degRest Bin(d - 1, p₀) (G.bondMeasure p₀) := by
      let inc' : S' → G.edgeSet := fun u ↦ inc v u.1
      have hinc' : Function.Injective inc' :=
        fun u₁ u₂ heq ↦ Subtype.ext (incident_edge_inj v heq)
      have hlaw := hasLaw_sum_indicator_of_injective G p₀ hinc'
      have hcard : Fintype.card S' = d - 1 := by
        rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ w),
          Finset.card_univ, Fintype.card_coe, G.card_neighborFinset_eq_degree, hreg.degree_eq v]
      rw [hcard] at hlaw
      have hfun : (fun ω : G.edgeSet → Bool ↦ ∑ i : S', if ω (inc' i) then (1 : ℕ) else 0) =
          degRest := by
        ext ω
        exact Finset.sum_coe_sort S' (fun u ↦ if ω (inc v u) then (1 : ℕ) else 0)
      exact hfun ▸ hlaw
    have hsecond : (G.bondMeasure p₀).real {ω | M₀ - 1 ≤ (degRest ω : ℝ)} =
        Bin(d - 1, p₀).real {k : ℕ | M₀ - 1 ≤ (k : ℝ)} :=
      hlaw_rest.measureReal_eq (p := fun k : ℕ ↦ M₀ - 1 ≤ (k : ℝ)) hm2
    have hsub_tail : {k : ℕ | M₀ - 1 ≤ (k : ℝ)} ⊆
        {k : ℕ | (((d - 1 : ℕ) : ℝ) * (p₀ : ℝ)) + (δ * C / 2) ≤ (k : ℝ)} := by
      intro k hk
      simp only [Set.mem_ofPred_eq] at hk ⊢
      have hM0 : M₀ = C + δ * C := by dsimp [M₀]; ring
      linarith
    have hchern := chernoff_binomial_ge_le (d - 1) p₀ (by positivity) (hδC2.trans hμ_ge)
    have hexp_le : Real.exp (-(δ * C / 2) ^ 2 / (3 * (((d - 1 : ℕ) : ℝ) * (p₀ : ℝ)))) ≤
        Real.exp (-(δ * C / 2) ^ 2 / (3 * C)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    rw [hev_eq, hmul, hfirst, hsecond]
    refine mul_le_mul_of_nonneg_left
      (((measureReal_mono hsub_tail).trans hchern).trans hexp_le) (by positivity)
  calc
    ∫ ω, ((badEdges G M₀ ω).card : ℝ) ∂G.bondMeasure p₀
      ≤ ∑ v : V, ∑ w : G.neighborFinset v,
          (G.bondMeasure p₀).real
            {ω | ω (inc v w) = true ∧ M₀ ≤ ((G.bondOpenGraph ω).degree v : ℝ)} := hint_le
    _ ≤ ∑ _v : V, ∑ _w : G.neighborFinset _v,
          (C / (d : ℝ)) * Real.exp (-(δ * C / 2) ^ 2 / (3 * C)) :=
        Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun w _ ↦ hterm_le v w
    _ = (Fintype.card V : ℝ) * C * Real.exp (-(δ * C / 2) ^ 2 / (3 * C)) := by
        have hdeg : ∀ v : V, (Fintype.card (G.neighborFinset v) : ℝ) = (d : ℝ) := fun v ↦ by
          rw [Fintype.card_coe, G.card_neighborFinset_eq_degree, hreg.degree_eq v]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hdeg]
        field_simp [hd_pos.ne']

private lemma degree_bondOpenGraph_eq_of_notMem {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {e : G.edgeSet} {ω ω' : G.edgeSet → Bool}
    (hω : ∀ e', e' ≠ e → ω e' = ω' e') {v : V} (hv : v ∉ (e.1 : Sym2 V)) :
    (G.bondOpenGraph ω).degree v = (G.bondOpenGraph ω').degree v := by
  rw [bondDegree_eq_sum G ω v, bondDegree_eq_sum G ω' v]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hne : (⟨s(v, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v w.1).mp w.2)⟩ : G.edgeSet)
      ≠ e := by
    intro heq
    apply hv
    rw [← heq]
    exact Sym2.mem_mk_left v w.1
  rw [hω _ hne]

private lemma hasBoundedDifferences_card_badEdges_of_flip {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (e : G.edgeSet)
    {ω ω' : G.edgeSet → Bool} (hω : ∀ e', e' ≠ e → ω e' = ω' e') (hfalse : ω e = false)
    (htrue : ω' e = true) :
    |((badEdges G M₀ ω).card : ℝ) - ((badEdges G M₀ ω').card : ℝ)| ≤ 2 * (M₀ + 1) := by
  classical
  have hle : ω ≤ ω' := fun e' ↦ by
    by_cases he : e' = e
    · subst he; simp [hfalse, htrue]
    · rw [hω e' he]
  have hsub : badEdges G M₀ ω ⊆ badEdges G M₀ ω' := by
    intro e' he'
    rw [mem_badEdges] at he' ⊢
    rcases he' with ⟨h1, v, hv, hv0⟩
    have hne : e' ≠ e := by rintro rfl; simp [hfalse] at h1
    refine ⟨(hω e' hne) ▸ h1, v, hv, ?_⟩
    rw [mem_highDegreeVerts] at hv0 ⊢
    have hdeg := SimpleGraph.degree_le_of_le (v := v) (G.bondOpenGraph_mono hle)
    exact hv0.trans (Nat.cast_le.mpr hdeg)
  have hdiff : ((badEdges G M₀ ω').card : ℝ) - ((badEdges G M₀ ω).card : ℝ) =
      (((badEdges G M₀ ω' \ badEdges G M₀ ω).card : ℕ) : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Finset.card_le_card hsub))),
    hdiff]
  induction heq : e.1 using Sym2.ind with | _ a b =>
    let A₀ : Finset (Sym2 V) :=
      if a ∈ highDegreeVerts G M₀ ω then ∅ else (G.bondOpenGraph ω).incidenceFinset a
    let B₀ : Finset (Sym2 V) :=
      if b ∈ highDegreeVerts G M₀ ω then ∅ else (G.bondOpenGraph ω).incidenceFinset b
    have hcover : (badEdges G M₀ ω' \ badEdges G M₀ ω).image Subtype.val ⊆
        insert e.1 (A₀ ∪ B₀) := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨e', he', rfl⟩
      rcases Finset.mem_sdiff.mp he' with ⟨hin, hout⟩
      by_cases he'e : e' = e
      · subst he'e; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rw [mem_badEdges] at hin hout
        rcases hin with ⟨hω'e', v, hv, hv0⟩
        have hωe' : ω e' = true := (hω e' he'e).trans hω'e'
        have hv_not : v ∉ highDegreeVerts G M₀ ω := fun hmem ↦ hout ⟨hωe', v, hv, hmem⟩
        have hv_mem_e : v ∈ (e.1 : Sym2 V) := by
          by_contra hv_not_e
          apply hv_not
          rw [mem_highDegreeVerts] at hv0 ⊢
          rwa [degree_bondOpenGraph_eq_of_notMem G hω hv_not_e]
        have he'_inc : e'.1 ∈ (G.bondOpenGraph ω).incidenceFinset v := by
          rw [SimpleGraph.mem_incidenceFinset]
          refine ⟨?_, hv⟩
          rw [bondOpenGraph_edgeSet]
          exact ⟨e'.2, hωe'⟩
        rw [heq, Sym2.mem_iff] at hv_mem_e
        rcases hv_mem_e with rfl | rfl
        · exact Finset.mem_union_left _ (by simp [A₀, hv_not, he'_inc])
        · exact Finset.mem_union_right _ (by simp [B₀, hv_not, he'_inc])
    have hcard_le : (badEdges G M₀ ω' \ badEdges G M₀ ω).card ≤ 1 + A₀.card + B₀.card := by
      calc (badEdges G M₀ ω' \ badEdges G M₀ ω).card
          = ((badEdges G M₀ ω' \ badEdges G M₀ ω).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ (insert e.1 (A₀ ∪ B₀)).card := Finset.card_le_card hcover
        _ ≤ (A₀ ∪ B₀).card + 1 := Finset.card_insert_le _ _
        _ ≤ A₀.card + B₀.card + 1 := by grw [Finset.card_union_le]
        _ = 1 + A₀.card + B₀.card := by omega
    have hA₀ : (A₀.card : ℝ) ≤ M₀ := by
      dsimp only [A₀]
      split_ifs with ha
      · simpa using hM₀
      · rw [SimpleGraph.card_incidenceFinset_eq_degree]
        have ha' : ((G.bondOpenGraph ω).degree a : ℝ) < M₀ := by
          simpa [mem_highDegreeVerts] using ha
        exact ha'.le
    have hB₀ : (B₀.card : ℝ) ≤ M₀ := by
      dsimp only [B₀]
      split_ifs with hb
      · simpa using hM₀
      · rw [SimpleGraph.card_incidenceFinset_eq_degree]
        have hb' : ((G.bondOpenGraph ω).degree b : ℝ) < M₀ := by
          simpa [mem_highDegreeVerts] using hb
        exact hb'.le
    have hcast : ((badEdges G M₀ ω' \ badEdges G M₀ ω).card : ℝ) ≤ 1 + (A₀.card : ℝ) +
        (B₀.card : ℝ) := by
      exact_mod_cast hcard_le
    linarith

private lemma hasBoundedDifferences_card_badEdges {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    HasBoundedDifferences (fun ω ↦ ((badEdges G M₀ ω).card : ℝ)) (fun _ ↦ 2 * (M₀ + 1)) := by
  rw [hasBoundedDifferences_iff]
  intro e ω ω' hω
  cases h1 : ω e <;> cases h2 : ω' e
  · have heq : ω = ω' := funext fun e' ↦ by
      by_cases he : e' = e
      · subst he; rw [h1, h2]
      · exact hω e' he
    subst heq
    simpa using by linarith
  · exact hasBoundedDifferences_card_badEdges_of_flip G hM₀ e hω h1 h2
  · rw [abs_sub_comm]
    exact hasBoundedDifferences_card_badEdges_of_flip G hM₀ e (fun e' he ↦ (hω e' he).symm) h2 h1
  · have heq : ω = ω' := funext fun e' ↦ by
      by_cases he : e' = e
      · subst he; rw [h1, h2]
      · exact hω e' he
    subst heq
    simpa using by linarith

private lemma bondOpenGraph_card_edgeFinset_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : G.edgeSet → Bool) :
    (#(G.bondOpenGraph ω).edgeFinset : ℝ) = ∑ e : G.edgeSet, if ω e then (1 : ℝ) else 0 := by
  classical
  let E_open : Finset G.edgeSet := Finset.univ.filter fun e ↦ ω e = true
  have himg : (G.bondOpenGraph ω).edgeFinset = E_open.image Subtype.val := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, bondOpenGraph_edgeSet, Set.mem_ofPred_eq,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists, E_open]
    constructor
    · rintro ⟨he, hω⟩
      exact ⟨e, he, hω, rfl⟩
    · rintro ⟨e', he', hω, rfl⟩
      exact ⟨he', hω⟩
  rw [himg, Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_filter,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  cases ω e <;> simp

private lemma integral_bondOpenGraph_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p₀ : unitInterval) :
    ∫ ω, (#(G.bondOpenGraph ω).edgeFinset : ℝ) ∂G.bondMeasure p₀ =
      (Fintype.card G.edgeSet : ℝ) * (p₀ : ℝ) := by
  have hfun : (fun ω : G.edgeSet → Bool ↦ (#(G.bondOpenGraph ω).edgeFinset : ℝ)) =
      fun ω ↦ ∑ e : G.edgeSet, if ω e then (1 : ℝ) else 0 :=
    funext (bondOpenGraph_card_edgeFinset_eq_sum G)
  rw [hfun, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have heach : ∀ e : G.edgeSet,
      ∫ ω : G.edgeSet → Bool, (if ω e then (1 : ℝ) else 0) ∂G.bondMeasure p₀ = (p₀ : ℝ) := by
    intro e
    have hm : MeasurableSet {ω : G.edgeSet → Bool | ω e = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply e)
    have hind : (fun ω : G.edgeSet → Bool ↦ if ω e then (1 : ℝ) else 0) =
        {ω : G.edgeSet → Bool | ω e = true}.indicator 1 := by
      ext ω; simp [Set.indicator]
    rw [hind, integral_indicator_one hm, G.bondMeasure_def, bernoulliHomMeasure_def,
      bernoulliProdMeasure_real_eval_true]
  simp [heach]

private lemma hasBoundedDifferences_bondOpenGraph_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasBoundedDifferences (fun ω ↦ (#(G.bondOpenGraph ω).edgeFinset : ℝ)) (fun _ ↦ (1 : ℝ)) := by
  have hfun : (fun ω : G.edgeSet → Bool ↦ (#(G.bondOpenGraph ω).edgeFinset : ℝ)) =
      fun ω ↦ ∑ e : G.edgeSet, if ω e then (1 : ℝ) else 0 :=
    funext (bondOpenGraph_card_edgeFinset_eq_sum G)
  rw [hfun]
  exact hasBoundedDifferences_sum_coord (α := fun _ : G.edgeSet ↦ Bool)
    (g := fun _ (y : Bool) ↦ if y then (1 : ℝ) else 0) (c := fun _ ↦ (1 : ℝ)) fun _ y y' ↦ by
    cases y <;> cases y' <;> norm_num

private lemma card_edgeSet_eq_card_mul_div_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    (Fintype.card G.edgeSet : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) / 2 := by
  have hsum : ∑ v : V, G.degree v = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V, G.degree v = Fintype.card V * d := by
    simp [hreg.degree_eq]
  rw [hdeg, ← G.card_edgeSet] at hsum
  have hcast : ((Fintype.card V * d : ℕ) : ℝ) = ((2 * Fintype.card G.edgeSet : ℕ) : ℝ) :=
    congrArg Nat.cast hsum
  push_cast at hcast
  linarith

private lemma exists_matching_of_prunedGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {M₀ : ℝ} (hM₀ : 0 < M₀) (ω : G.edgeSet → Bool) {ε : ℝ} (hε1 : ε < 1)
    [instE : Fintype (prunedGraph G M₀ ω).edgeSet]
    (hcard : (1 - ε) * (M₀ + 1) * (Fintype.card V : ℝ) ≤
      2 * (#(prunedGraph G M₀ ω).edgeFinset : ℝ)) :
    ∃ M : (G.bondOpenGraph ω).Subgraph,
      M.IsMatching ∧ (1 - ε) * (Fintype.card V : ℝ) ≤ (M.verts.ncard : ℝ) := by
  classical
  let H := prunedGraph G M₀ ω
  let D : ℕ := Nat.ceil M₀ - 1
  have hceil_pos : 0 < Nat.ceil M₀ := Nat.ceil_pos.mpr hM₀
  have hD_add : D + 1 = Nat.ceil M₀ := Nat.sub_add_cancel hceil_pos
  have hdeg_le : ∀ v : V, H.degree v ≤ D := fun v ↦ by
    have hlt : H.degree v < Nat.ceil M₀ :=
      Nat.lt_ceil.mpr (prunedGraph_degree_lt G hM₀ ω v)
    omega
  have hvizing := SimpleGraph.card_edgeFinset_le_add_one_mul_matchingNumber_of_forall_degree_le
    H hdeg_le
  rw [hD_add] at hvizing
  have hceil_lt : (Nat.ceil M₀ : ℝ) < M₀ + 1 := Nat.ceil_lt_add_one hM₀.le
  have hceil_pos_r : (0 : ℝ) < (Nat.ceil M₀ : ℝ) := by exact_mod_cast hceil_pos
  have hcard_eq : #(@SimpleGraph.edgeFinset V (prunedGraph G M₀ ω) instE) =
      #(@SimpleGraph.edgeFinset V H H.fintypeEdgeSet) := by
    rw [@SimpleGraph.edgeFinset_card V _ instE, @SimpleGraph.edgeFinset_card V H H.fintypeEdgeSet]
    exact @Fintype.card_congr H.edgeSet H.edgeSet instE H.fintypeEdgeSet (Equiv.refl _)
  have hcard' : (1 - ε) * (M₀ + 1) * (Fintype.card V : ℝ) ≤
      2 * (#(@SimpleGraph.edgeFinset V H H.fintypeEdgeSet) : ℝ) := by
    rw [← hcard_eq]
    exact hcard
  have hvizing_r : 2 * (#(@SimpleGraph.edgeFinset V H H.fintypeEdgeSet) : ℝ) ≤
      (Nat.ceil M₀ : ℝ) * (2 * (H.matchingNumber : ℝ)) := by
    have h2 : (2 * #(@SimpleGraph.edgeFinset V H H.fintypeEdgeSet) : ℝ) ≤
        ((2 * (Nat.ceil M₀ * H.matchingNumber) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 hvizing
    push_cast at h2 ⊢
    linarith
  have h1ε : 0 ≤ 1 - ε := by linarith
  have hM_bound : (1 - ε) * (Fintype.card V : ℝ) ≤ 2 * (H.matchingNumber : ℝ) := by
    have hle1 : (Nat.ceil M₀ : ℝ) * ((1 - ε) * (Fintype.card V : ℝ)) ≤
        (M₀ + 1) * ((1 - ε) * (Fintype.card V : ℝ)) :=
      mul_le_mul_of_nonneg_right hceil_lt.le (mul_nonneg h1ε (Nat.cast_nonneg _))
    have hle2 : (Nat.ceil M₀ : ℝ) * ((1 - ε) * (Fintype.card V : ℝ)) ≤
        (Nat.ceil M₀ : ℝ) * (2 * (H.matchingNumber : ℝ)) := by
      linarith [hle1, hcard', hvizing_r]
    exact le_of_mul_le_mul_left hle2 hceil_pos_r
  obtain ⟨M_H, hM_H, hM_fin, hM_edge⟩ :=
    SimpleGraph.cliqueUnion_two_isContained_iff_exists_isMatching.mp
      (H.cliqueUnion_two_isContained_matchingNumber)
  let _ : Fintype M_H.verts := hM_fin.fintype
  have hverts_eq : M_H.verts.ncard = 2 * H.matchingNumber := by
    have hsum := M_H.coe.sum_degrees_eq_twice_card_edges
    have hdeg : ∀ (v : M_H.verts) (inst : Fintype (M_H.coe.neighborSet v)),
        @SimpleGraph.degree M_H.verts M_H.coe v inst = 1 := fun v inst ↦ by
      let _ : Fintype (M_H.coe.neighborSet v) := inst
      rw [SimpleGraph.Subgraph.coe_degree]
      convert (SimpleGraph.Subgraph.isMatching_iff_forall_degree.mp hM_H) v.1 v.2
    simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, hM_edge] at hsum
    exact hsum
  refine ⟨M_H.map (SimpleGraph.Hom.ofLE (prunedGraph_le_bondOpenGraph G M₀ ω)),
    hM_H.map_ofLE (prunedGraph_le_bondOpenGraph G M₀ ω), ?_⟩
  simpa only [SimpleGraph.Subgraph.map_verts, SimpleGraph.Hom.coe_ofLE, id_eq, Set.image_id',
    hverts_eq, Nat.cast_mul, Nat.cast_ofNat] using hM_bound

end Helpers

/-! ### 3. Main Theorem: Large Matchings in Percolated Regular Graphs (`th: matching`) -/

section MainTheorem

/-- **Theorem**: For every `ε > 0`, there exists `C > 0` such that
whenever `d ≥ C`, `G` is a `d`-regular finite graph on sufficiently many vertices, and `p ≥ C / d`,
with high probability `G.bondOpenGraph ω` contains a matching covering at least `(1 - ε) * |V(G)|`
vertices. -/
theorem large_matching_whp {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ η : ℝ, 0 < η →
        ∃ n₀ : ℕ,
          ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
            (d : ℕ) (p : unitInterval),
            C ≤ (d : ℝ) →
            G.IsRegularOfDegree d →
            C / (d : ℝ) ≤ (p : ℝ) →
            n₀ ≤ Fintype.card V →
            1 - η ≤ (G.bondMeasure p).real
              {ω : G.edgeSet → Bool | ∃ M : (G.bondOpenGraph ω).Subgraph,
                M.IsMatching ∧ (1 - ε) * (Fintype.card V : ℝ) ≤ (M.verts.ncard : ℝ)} := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, zero_lt_one, fun η hη ↦ ⟨0, fun {V} _ G _ d p _ _ _ _ ↦ ?_⟩⟩
    have huniv : {ω : G.edgeSet → Bool | ∃ M : (G.bondOpenGraph ω).Subgraph,
        M.IsMatching ∧ (1 - ε) * (Fintype.card V : ℝ) ≤ (M.verts.ncard : ℝ)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨⊥, fun v hv ↦ False.elim hv, ?_⟩
      have hneg : 1 - ε ≤ 0 := by linarith
      have hn : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
      simpa using mul_nonpos_of_nonpos_of_nonneg hneg hn
    rw [huniv, MeasureTheory.probReal_univ]
    linarith
  · push Not at hε1
    set δ : ℝ := ε / 4
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt : δ < 1 / 4 := by dsimp [δ]; linarith
    set C : ℝ := max (max (2 / ε) (9 / δ)) (2304 / (δ ^ 4 * ε))
    have hC_ge_eps : 2 / ε ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have hC_ge_delta : 9 / δ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    have hC_ge_exp : 2304 / (δ ^ 4 * ε) ≤ C := le_max_right _ _
    have hC_ge_two : 2 ≤ C := by
      have : 2 ≤ 2 / ε := by rw [le_div_iff₀ hε]; linarith
      exact this.trans hC_ge_eps
    have hC_pos : 0 < C := by linarith
    have hδC1 : 2 ≤ δ * C := by
      have : 9 ≤ δ * C := (div_le_iff₀' hδ_pos).mp hC_ge_delta
      linarith
    have hδC2 : δ * C / 2 ≤ C - 1 := by
      have hmul : δ * C / 2 ≤ (1 / 8 : ℝ) * C := by nlinarith [hδ_lt, hC_pos]
      linarith
    have hexp_C : C * Real.exp (-(δ * C / 2) ^ 2 / (3 * C)) ≤ ε / 8 := by
      set x : ℝ := (δ * C / 2) ^ 2 / (3 * C)
      have hx_pos : 0 < x := by positivity
      have hx_eq : x = δ ^ 2 * C / 12 := by
        dsimp [x]; field_simp [hC_pos.ne']; ring
      have hsum := Real.sum_le_exp_of_nonneg hx_pos.le 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hsum
      have hsq_le : x ^ 2 / 2 ≤ Real.exp x := by linarith
      have hexp_inv : Real.exp (-x) ≤ 2 / x ^ 2 := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (by positivity)]
        linarith
      have hmul_le : C * Real.exp (-x) ≤ 288 / (δ ^ 4 * C) := by
        have hcalc : C * (2 / x ^ 2) = 288 / (δ ^ 4 * C) := by
          rw [hx_eq]
          field_simp [hδ_pos.ne', hC_pos.ne']
          ring
        exact (mul_le_mul_of_nonneg_left hexp_inv hC_pos.le).trans_eq hcalc
      have h288 : 288 / (δ ^ 4 * C) ≤ ε / 8 := by
        have hden : 0 < δ ^ 4 * ε := by positivity
        have hmul_C : 2304 ≤ δ ^ 4 * ε * C := (div_le_iff₀' hden).mp hC_ge_exp
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hx_neg : -x = -(δ * C / 2) ^ 2 / (3 * C) := by dsimp [x]; ring
      exact hx_neg ▸ (hmul_le.trans h288)
    have hC_margin : (1 - ε) * ((1 + δ) * C + 1) ≤ C - ε := by
      have h1 : 2 ≤ ε * C := (div_le_iff₀' hε).mp hC_ge_eps
      have hdiff : C - ε - (1 - ε) * ((1 + δ) * C + 1) =
          (3 * (ε * C) + ε * (ε * C)) / 4 - 1 := by
        dsimp [δ]; ring
      nlinarith [sq_nonneg ε]
    set M₀ : ℝ := (1 + δ) * C
    have hM₀_pos : 0 < M₀ := by positivity
    set K : ℝ := 2 * (M₀ + 1)
    have hK_nonneg : 0 ≤ K := by positivity
    set c₁ : ℝ := (ε / 8) ^ 2 / (K ^ 2 * C + K * ε / 12)
    set c₂ : ℝ := (ε / 4) ^ 2 / (C + ε / 6)
    have hc₁_pos : 0 < c₁ := by positivity
    have hc₂_pos : 0 < c₂ := by positivity
    set c : ℝ := min c₁ c₂
    have hc_pos : 0 < c := lt_min hc₁_pos hc₂_pos
    refine ⟨C, hC_pos, fun η hη ↦ ⟨max 1 (Nat.ceil (4 / (c * η))), ?_⟩⟩
    intro V _ G _ d p hdC hreg hpd hn₀
    have hn_ge_one : 1 ≤ Fintype.card V := (le_max_left _ _).trans hn₀
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn_ge_one
    have hn_ge_ceil : 4 / (c * η) ≤ (Fintype.card V : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn₀)
    have hd_pos : 0 < (d : ℝ) := hC_pos.trans_le hdC
    let p₀ : unitInterval := ⟨C / (d : ℝ), div_nonneg hC_pos.le hd_pos.le,
      (div_le_one hd_pos).mpr hdC⟩
    have hp₀p : p₀ ≤ p := hpd
    let E_match : Set (G.edgeSet → Bool) :=
      {ω | ∃ M : (G.bondOpenGraph ω).Subgraph,
        M.IsMatching ∧ (1 - ε) * (Fintype.card V : ℝ) ≤ (M.verts.ncard : ℝ)}
    have h_upper : IsUpperSet E_match := by
      rintro ω ω' hω ⟨M, hM, hcard⟩
      have hle : G.bondOpenGraph ω ≤ G.bondOpenGraph ω' := G.bondOpenGraph_mono hω
      refine ⟨M.map (SimpleGraph.Hom.ofLE hle), hM.map_ofLE hle, ?_⟩
      simpa only [SimpleGraph.Subgraph.map_verts, SimpleGraph.Hom.coe_ofLE, id_eq, Set.image_id']
        using hcard
    have h_meas : MeasurableSet E_match := by
      rw [MeasurableSet, measurableSpace_pi_bool_eq_top]
      trivial
    have hmono : (G.bondMeasure p₀).real E_match ≤ (G.bondMeasure p).real E_match := by
      rw [G.bondMeasure_def p₀, G.bondMeasure_def p]
      exact bernoulliHomMeasure_real_mono_of_isUpperSet hp₀p h_upper h_meas
    let f₀ : (G.edgeSet → Bool) → ℝ := fun ω ↦ ((badEdges G M₀ ω).card : ℝ)
    let f₁ : (G.edgeSet → Bool) → ℝ := fun ω ↦ (#(G.bondOpenGraph ω).edgeFinset : ℝ)
    have hf₀_exp : ∫ ω', f₀ ω' ∂G.bondMeasure p₀ ≤ ε * (Fintype.card V : ℝ) / 8 := by
      have hexp := integral_card_badEdges_le G hreg p₀ hδ_pos hC_ge_two hdC rfl hδC1 hδC2
      have hmul : (Fintype.card V : ℝ) * (C * Real.exp (-(δ * C / 2) ^ 2 / (3 * C))) ≤
          (Fintype.card V : ℝ) * (ε / 8) :=
        mul_le_mul_of_nonneg_left hexp_C hn_pos.le
      linarith [hexp, hmul]
    have hmp₀ : (Fintype.card G.edgeSet : ℝ) * (p₀ : ℝ) = C * (Fintype.card V : ℝ) / 2 := by
      rw [card_edgeSet_eq_card_mul_div_two G hreg]
      change ((Fintype.card V : ℝ) * (d : ℝ) / 2) * (C / (d : ℝ)) = C * (Fintype.card V : ℝ) / 2
      field_simp [hd_pos.ne']
    have hf₁_exp : ∫ ω', f₁ ω' ∂G.bondMeasure p₀ = C * (Fintype.card V : ℝ) / 2 := by
      rw [integral_bondOpenGraph_card_edgeFinset, hmp₀]
    let Bad₁ : Set (G.edgeSet → Bool) :=
      {ω | ε * (Fintype.card V : ℝ) / 8 ≤ |f₀ ω - ∫ ω', f₀ ω' ∂G.bondMeasure p₀|}
    let Bad₂ : Set (G.edgeSet → Bool) :=
      {ω | ε * (Fintype.card V : ℝ) / 4 ≤ |f₁ ω - C * (Fintype.card V : ℝ) / 2|}
    have hBad₁ : (G.bondMeasure p₀).real Bad₁ ≤ 2 * Real.exp (-c₁ * (Fintype.card V : ℝ)) := by
      have hbd := hasBoundedDifferences_card_badEdges G hM₀_pos.le
      have hbern := bernoulli_bounded_diff_bernstein_fintype p₀ hK_nonneg hbd
        (by positivity : 0 ≤ ε * (Fintype.card V : ℝ) / 8)
      rw [← G.bondMeasure_def p₀] at hbern
      refine hbern.trans_eq ?_
      congr 2
      rw [mul_assoc (K ^ 2) _ _, hmp₀]
      dsimp [c₁]
      field_simp [hn_pos.ne']
      ring
    have hBad₂ : (G.bondMeasure p₀).real Bad₂ ≤ 2 * Real.exp (-c₂ * (Fintype.card V : ℝ)) := by
      have hbd := hasBoundedDifferences_bondOpenGraph_card_edgeFinset G
      have hbern := bernoulli_bounded_diff_bernstein_fintype p₀ zero_le_one hbd
        (by positivity : 0 ≤ ε * (Fintype.card V : ℝ) / 4)
      rw [← G.bondMeasure_def p₀, hf₁_exp] at hbern
      refine hbern.trans_eq ?_
      congr 2
      rw [one_pow, one_mul, one_mul, hmp₀]
      dsimp [c₂]
      field_simp [hn_pos.ne']
      ring
    have hgood : (Bad₁ ∪ Bad₂)ᶜ ⊆ E_match := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_ofPred_eq, not_le,
        Bad₁, Bad₂] at hω
      rcases hω with ⟨h1, h2⟩
      have hf₀_lt : f₀ ω < ε * (Fintype.card V : ℝ) / 4 := by
        have := (abs_lt.mp h1).2
        linarith
      have hf₁_gt : C * (Fintype.card V : ℝ) / 2 - ε * (Fintype.card V : ℝ) / 4 < f₁ ω := by
        have := (abs_lt.mp h2).1
        linarith
      classical
      have hdecomp := card_prunedGraph_edgeFinset_add_card_badEdges G M₀ ω
      have hH_ge : (1 - ε) * (M₀ + 1) * (Fintype.card V : ℝ) ≤
          2 * (#(prunedGraph G M₀ ω).edgeFinset : ℝ) := by
        have hcast : (#(prunedGraph G M₀ ω).edgeFinset : ℝ) + f₀ ω = f₁ ω := by
          dsimp [f₀, f₁]
          exact_mod_cast hdecomp
        have h1_bound : (C - ε) * (Fintype.card V : ℝ) ≤
            2 * (#(prunedGraph G M₀ ω).edgeFinset : ℝ) := by linarith
        have h2_bound : (1 - ε) * (M₀ + 1) * (Fintype.card V : ℝ) ≤
            (C - ε) * (Fintype.card V : ℝ) :=
          mul_le_mul_of_nonneg_right hC_margin hn_pos.le
        exact h2_bound.trans h1_bound
      exact exists_matching_of_prunedGraph G hM₀_pos ω hε1 hH_ge
    have hcompl : E_matchᶜ ⊆ Bad₁ ∪ Bad₂ := fun ω hω ↦ by
      by_contra hnot
      exact hω (hgood hnot)
    have hfail : 1 - (G.bondMeasure p₀).real E_match ≤ η := by
      rw [← probReal_compl_eq_one_sub h_meas]
      have hexp1 : Real.exp (-c₁ * (Fintype.card V : ℝ)) ≤
          Real.exp (-c * (Fintype.card V : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hn_pos.le)
      have hexp2 : Real.exp (-c₂ * (Fintype.card V : ℝ)) ≤
          Real.exp (-c * (Fintype.card V : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hn_pos.le)
      have hexp_tail : Real.exp (-c * (Fintype.card V : ℝ)) ≤ 1 / (c * (Fintype.card V : ℝ)) := by
        have hadd := Real.add_one_le_exp (c * (Fintype.card V : ℝ))
        rw [show -c * (Fintype.card V : ℝ) = -(c * (Fintype.card V : ℝ)) by ring,
          Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
        linarith
      have h4_le : 4 * (1 / (c * (Fintype.card V : ℝ))) ≤ η := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hn_ge_ceil (by positivity : 0 ≤ c * η)
        have hcalc : c * η * (4 / (c * η)) = 4 := by field_simp [hc_pos.ne', hη.ne']
        linarith
      calc (G.bondMeasure p₀).real E_matchᶜ
          ≤ (G.bondMeasure p₀).real (Bad₁ ∪ Bad₂) := measureReal_mono hcompl
        _ ≤ (G.bondMeasure p₀).real Bad₁ + (G.bondMeasure p₀).real Bad₂ :=
            measureReal_union_le _ _
        _ ≤ 2 * Real.exp (-c₁ * (Fintype.card V : ℝ)) +
              2 * Real.exp (-c₂ * (Fintype.card V : ℝ)) := add_le_add hBad₁ hBad₂
        _ ≤ 4 * Real.exp (-c * (Fintype.card V : ℝ)) := by linarith
        _ ≤ 4 * (1 / (c * (Fintype.card V : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_tail (by norm_num)
        _ ≤ η := h4_le
    linarith [hmono, hfail]

end MainTheorem

end Papers.arxiv_2407_16458
