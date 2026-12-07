module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, Pranshu Gupta,
   Domenico Mergoni Cecchelli, Olaf Parczyk, Amedeo Sgueglia, "Dirac's theorem for graphs of
   bounded bandwidth", arXiv:2407.05889v1, https://arxiv.org/abs/2407.05889v1, DOI:
   https://doi.org/10.37236/13474. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Bandwidth.Basic
public import PaperLib.Combinatorics.SimpleGraph.Bandwidth.Conjectures
public import PaperLib.Combinatorics.SimpleGraph.Bandwidth.SpanningSubdivision
public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2407_05889.GreedyState

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Papers.arxiv_2407_05889.MainTheorems
import Papers.arxiv_2407_05889.RandomGeometricGraphConcentration
import Papers.arxiv_2407_05889.RandomGeometricGraphGreedy

/-!
# Local Resilience of 1D Random Geometric Graphs

This module formalizes the local resilience applications of our bounded-bandwidth spanning
subdivision and Hamiltonicity theorems to one-dimensional random geometric graphs
`SimpleGraph.geometricGraph` over `unitInterval` (`main.tex`,
lines 134–148):

1. **Local resilience (`main.tex:134`)**:
   - `Papers.arxiv_2407_05889.rgg_local_resilience_subdivision_real_aas`,
     `Papers.arxiv_2407_05889.rgg_local_resilience_subdivision_aas`, and
     `Papers.arxiv_2407_05889.rgg_local_resilience_isHamiltonian_aas`: for every `ε > 0` and
     `ℓ ≥ 1`, there exists `C > 0` such that whenever `r n ≥ C * log n / n`, a.a.s. every spanning
     subgraph `H ≤ geometricGraph Ψ (r n)` with effective minimum degree at least `(1 + ε) * n *
     r n`
     contains a rooted `K_{2, ℓ}` spanning subdivision (and hence a spanning topological minor,
     and for `ℓ = 2` a Hamilton cycle).
2. **Strengthened greedy local resilience (`main.tex:137`)**:
   - `Papers.arxiv_2407_05889.rgg_greedy_local_resilience_subdivision_aas` (general `ℓ ≥ 1` with
     `r n ≤ 1 - c`) and `Papers.arxiv_2407_05889.rgg_greedy_local_resilience_isHamiltonian_aas`
     (all `r n ≥ C * log n / n`, combining `greedyRun_isRootedKTwoLSpanningSubdivision` and Pósa's
     criterion).
3. **Conjecture implication (`main.tex:148`)**:
   - `Papers.arxiv_2407_05889.rgg_local_resilience_half_plus_eps_of_pathPowerHalfDegreeConjecture`:
     shows that `SimpleGraph.PathPowerHalfDegreeHamiltonianConjecture` implies the `d = 1`
     `(1 / 2 + ε) * deg_G(v)` local resilience conjecture of Espuny Díaz–Lichev–Wunsch.
4. **Non-vacuity witnesses**:
   - `Papers.arxiv_2407_05889.rggWitnessSixCoords`, `Papers.arxiv_2407_05889.rggWitnessSixSubgraph`,
     `Papers.arxiv_2407_05889.rggWitnessSixGreedySubgraph`, and
     `Papers.arxiv_2407_05889.rgg_const_half_witness_aas`.

## Main declarations

* `Papers.arxiv_2407_05889.rgg_local_resilience_subdivision_real_aas`,
  `Papers.arxiv_2407_05889.rgg_local_resilience_subdivision_aas`,
  `Papers.arxiv_2407_05889.rgg_local_resilience_isHamiltonian_aas`.
* `Papers.arxiv_2407_05889.rgg_greedy_local_resilience_subdivision_aas`,
  `Papers.arxiv_2407_05889.rgg_greedy_local_resilience_isHamiltonian_aas`.
* `Papers.arxiv_2407_05889.rgg_local_resilience_half_plus_eps_of_pathPowerHalfDegreeConjecture`.
* `Papers.arxiv_2407_05889.rggWitnessSixCoords`, `Papers.arxiv_2407_05889.rggWitnessSixCoords_def`,
  `Papers.arxiv_2407_05889.rggWitnessSixCoords_apply`,
  `Papers.arxiv_2407_05889.sort_rggWitnessSixCoords`,
  `Papers.arxiv_2407_05889.geometricGraph_rggWitnessSixCoords_eq`,
  `Papers.arxiv_2407_05889.rggWitnessSixSubgraph`,
  `Papers.arxiv_2407_05889.rggWitnessSixSubgraph_def`,
  `Papers.arxiv_2407_05889.rggWitnessSixSubgraph_adj`,
  `Papers.arxiv_2407_05889.rggWitnessSixSubgraph_properties`,
  `Papers.arxiv_2407_05889.rggWitnessSixGreedySubgraph`,
  `Papers.arxiv_2407_05889.rggWitnessSixGreedySubgraph_def`,
  `Papers.arxiv_2407_05889.rggWitnessSixGreedySubgraph_adj`,
  `Papers.arxiv_2407_05889.rggWitnessSixGreedySubgraph_properties`,
  `Papers.arxiv_2407_05889.rgg_const_half_witness_aas`.

## Source correspondence

* `main.tex`, lines 134–148.

## Formalization notes

* `main.tex:134` remarks that `P_n^{k₁} ⊆ G(n, r) ⊆ P_n^{k₂}` together with
  `δ_e^{G(n, r)}(H) ≥ (1 + ε) * n * r` gives `δ_e^{k₂}(H) ≥ k₂ + 2`. At boundary vertices in
  `[0, r] ∪ [1 - r, 1]`, `deg_{G(n, r)}(v)` can be smaller than `deg_{P_n^{k₂}}(v)` (around
  `(1 + ε/3) * n * r`), so `δ_e^{k₂}(H)` need not exceed `k₂`. Nevertheless, the conclusion of
  `main.tex:134` holds unconditionally because near `[0, r]` and `[1 - r, 1]` every `H ≤ G(n, r)`
  retains all its `G(n, r)`-neighbors, feeding directly into
  `Papers.arxiv_2407_05889.greedyRun_isRootedKTwoLSpanningSubdivision` when `r n ≤ 1 - 3 * δ` and
  into `Papers.arxiv_2407_05889.isRootedKTwoLSpanningSubdivision_graphPower_pathGraph` (with
  `H = G`) when `1 - 3 * δ < r n`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped unitInterval ENNReal

namespace Papers.arxiv_2407_05889

/-! ### 1. Local Resilience Main Theorems (`main.tex:134, 137`) -/

private lemma rgg_local_resilience_subdivision_large_r {n ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hn : ℓ + 2 ≤ n) (hn_2l : 2 * ℓ ≤ n) (Ψ : Fin n → I) {r δ ε : ℝ}
    (hδ : 0 < δ) (hδ12 : δ ≤ 1 / 12) (h12δ : 12 * δ ≤ ε) (hr_gt : 1 - 3 * δ < r)
    (hsand : (SimpleGraph.pathGraph n).graphPower ⌊(1 - (1 : ℝ) / 3) * n * r⌋₊ ≤
      (SimpleGraph.geometricGraph Ψ r).comap (Tuple.sort Ψ))
    (H : SimpleGraph (Fin n)) (hHG : H ≤ SimpleGraph.geometricGraph Ψ r)
    (hdeg : ∀ v : Fin n,
      min ((1 + ε) * n * r) (((SimpleGraph.geometricGraph Ψ r).neighborSet v).ncard : ℝ) ≤
        ((H.neighborSet v).ncard : ℝ)) :
    H.IsRootedKTwoLSpanningSubdivision ℓ
        (Tuple.sort Ψ ⟨0, by omega⟩) (Tuple.sort Ψ ⟨n - 1, by omega⟩) ∧
      SimpleGraph.IsSpanningTopologicalMinor (completeBipartiteGraph (Fin 2) (Fin ℓ)) H := by
  have h1r : 1 < (1 + ε) * r := by
    have h1 : (1 + 12 * δ) * (1 - 3 * δ) ≤ (1 + ε) * r :=
      mul_le_mul (by linarith) hr_gt.le (by linarith) (by linarith)
    have h2 : (1 : ℝ) < (1 + 12 * δ) * (1 - 3 * δ) := by
      nlinarith [mul_le_mul_of_nonneg_left hδ12 hδ.le]
    linarith
  have hHEq : H = SimpleGraph.geometricGraph Ψ r := by
    refine le_antisymm hHG fun u v huv ↦ ?_
    have hdu := hdeg u
    have hlt_n : ((SimpleGraph.geometricGraph Ψ r).neighborSet u).ncard ≤ n := by
      have hsub : (SimpleGraph.geometricGraph Ψ r).neighborSet u ⊆
          ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := fun _ _ ↦ Finset.mem_univ _
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
        (by rw [Set.ncard_coe_finset, Finset.card_univ, Fintype.card_fin])
    have hlt_prod : (((SimpleGraph.geometricGraph Ψ r).neighborSet u).ncard : ℝ) ≤
        (1 + ε) * n * r := by
      have hle_n : (((SimpleGraph.geometricGraph Ψ r).neighborSet u).ncard : ℝ) ≤ n :=
        by exact_mod_cast hlt_n
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      calc
        (((SimpleGraph.geometricGraph Ψ r).neighborSet u).ncard : ℝ) ≤ n := hle_n
        _ ≤ (1 + ε) * r * n := by nlinarith
        _ = (1 + ε) * n * r := by ring
    rw [min_eq_right hlt_prod] at hdu
    have hset_eq : H.neighborSet u = (SimpleGraph.geometricGraph Ψ r).neighborSet u :=
      Set.eq_of_subset_of_ncard_le (SimpleGraph.neighborSet_mono hHG u)
        (by exact_mod_cast hdu) (Set.toFinite _)
    rwa [← SimpleGraph.mem_neighborSet, hset_eq, SimpleGraph.mem_neighborSet]
  have hℓ_le : ℓ ≤ ⌊(1 - (1 : ℝ) / 3) * n * r⌋₊ := by
    refine Nat.le_floor ?_
    have h34 : (3 : ℝ) / 4 ≤ r := by linarith
    have hn_r : (2 * ℓ : ℝ) ≤ n := by exact_mod_cast hn_2l
    nlinarith
  have hG_sub : (SimpleGraph.pathGraph n).graphPower ℓ ≤
      (SimpleGraph.geometricGraph Ψ r).comap (Tuple.sort Ψ) :=
    (SimpleGraph.graphPower_mono le_rfl hℓ_le).trans hsand
  have hsub_comap : ((SimpleGraph.geometricGraph Ψ r).comap
      (Tuple.sort Ψ)).IsRootedKTwoLSpanningSubdivision ℓ ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
    (isRootedKTwoLSpanningSubdivision_graphPower_pathGraph hℓ hn).mono hG_sub
  have hsub_G := ((SimpleGraph.Iso.comap (Tuple.sort Ψ)
    (SimpleGraph.geometricGraph Ψ r)).isRootedKTwoLSpanningSubdivision_iff
    ℓ ⟨0, by omega⟩ ⟨n - 1, by omega⟩).mp hsub_comap
  rw [← hHEq] at hsub_G
  exact ⟨hsub_G, hsub_G.isSpanningTopologicalMinor⟩

/-- **1D RGG local resilience (`main.tex:134`, real minimum-degree form)**: for every `ε > 0`
and `1 ≤ ℓ`, there exists `C > 0` such that for `r n ≥ C * Real.log n / n`, a.a.s. every
`H ≤ G(n, r n)` with `min ((1 + ε) * n * r n) (G.neighborSet v).ncard ≤ (H.neighborSet v).ncard`
contains a spanning subdivision of `K_{2, ℓ}` rooted at `perm 0` and `perm (n - 1)` (where
`perm := Tuple.sort Ψ`), and hence `IsSpanningTopologicalMinor`. -/
theorem rgg_local_resilience_subdivision_real_aas {ε : ℝ} (hε : 0 < ε)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ → ℝ,
      (∀ᶠ n : ℕ in Filter.atTop, C * Real.log n / n ≤ r n) →
      Filter.Tendsto
        (fun n : ℕ ↦ (uniformSampleMeasure (Fin n) (volume : Measure I)).real
          {Ψ : Fin n → I |
            let G := SimpleGraph.geometricGraph Ψ (r n)
            let perm := Tuple.sort Ψ
            ∀ (hn : ℓ + 2 ≤ n) (H : SimpleGraph (Fin n)),
              H ≤ G →
              (∀ v : Fin n,
                min ((1 + ε) * n * r n) ((G.neighborSet v).ncard : ℝ) ≤
                  ((H.neighborSet v).ncard : ℝ)) →
              H.IsRootedKTwoLSpanningSubdivision ℓ
                (perm ⟨0, by omega⟩) (perm ⟨n - 1, by omega⟩) ∧
              SimpleGraph.IsSpanningTopologicalMinor
                (completeBipartiteGraph (Fin 2) (Fin ℓ)) H})
        Filter.atTop (nhds 1) := by
  let δ : ℝ := min (ε / 12) (1 / 12)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ12 : δ ≤ 1 / 12 := min_le_right _ _
  have h12δ : 12 * δ ≤ ε := by have : δ ≤ ε / 12 := min_le_left _ _; linarith
  obtain ⟨C₁, hC₁, hcore⟩ := rgg_greedy_sub_regime_core hε (by positivity : 0 < 3 * δ) hℓ
  obtain ⟨C₂, hC₂, hsand⟩ := rgg_graphPower_sandwich_aas (by norm_num : (0 : ℝ) < 1)
  let C : ℝ := max C₁ C₂
  have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  have hlog_nn : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 0
  have hr1 : ∀ᶠ n : ℕ in Filter.atTop, C₁ * Real.log n / n ≤ r n := by
    filter_upwards [hr, hlog_nn] with n hrn hln
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hln)
      (Nat.cast_nonneg n)).trans hrn
  have hr2 : ∀ᶠ n : ℕ in Filter.atTop, C₂ * Real.log n / n ≤ r n := by
    filter_upwards [hr, hlog_nn] with n hrn hln
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hln)
      (Nat.cast_nonneg n)).trans hrn
  obtain ⟨bad₁, hm1, hz1, hg1⟩ := hcore r hr1
  let good₂ (n : ℕ) : Set (Fin n → I) :=
    {Ψ : Fin n → I |
      let perm := Tuple.sort Ψ
      (SimpleGraph.pathGraph n).graphPower ⌊(1 - (1 : ℝ) / 3) * n * r n⌋₊ ≤
        (SimpleGraph.geometricGraph Ψ (r n)).comap perm ∧
      (SimpleGraph.geometricGraph Ψ (r n)).comap perm ≤
        (SimpleGraph.pathGraph n).graphPower ⌊(1 + (1 : ℝ) / 3) * n * r n⌋₊}
  have hsand2 := hsand r hr2
  change Filter.Tendsto
    (fun n ↦ (uniformSampleMeasure (Fin n) (volume : Measure I)).real (good₂ n))
    Filter.atTop (nhds 1) at hsand2
  have hn_big : ∀ᶠ n : ℕ in Filter.atTop, 2 * ℓ ≤ n := Filter.eventually_ge_atTop (2 * ℓ)
  let good (n : ℕ) : Set (Fin n → I) :=
    {Ψ : Fin n → I |
      let G := SimpleGraph.geometricGraph Ψ (r n)
      let perm := Tuple.sort Ψ
      ∀ (hn : ℓ + 2 ≤ n) (H : SimpleGraph (Fin n)),
        H ≤ G →
        (∀ v : Fin n,
          min ((1 + ε) * n * r n) ((G.neighborSet v).ncard : ℝ) ≤
            ((H.neighborSet v).ncard : ℝ)) →
        H.IsRootedKTwoLSpanningSubdivision ℓ (perm ⟨0, by omega⟩) (perm ⟨n - 1, by omega⟩) ∧
        SimpleGraph.IsSpanningTopologicalMinor (completeBipartiteGraph (Fin 2) (Fin ℓ)) H}
  have hsub_ev : ∀ᶠ n in Filter.atTop,
      (if r n ≤ 1 - 3 * δ then (bad₁ n)ᶜ else good₂ n) ⊆ good n := by
    filter_upwards [hg1, hn_big] with n hgn1 hn_2l
    split_ifs with hle
    · intro Ψ hΨ
      dsimp only [good]
      intro hn H hHG hdeg
      exact hgn1 Ψ hΨ hle hn H hHG fun i ↦ (min_le_right _ _).trans (hdeg (Tuple.sort Ψ i))
    · have hr_gt : 1 - 3 * δ < r n := not_le.mp hle
      intro Ψ hΨ
      dsimp only [good]
      intro hn H hHG hdeg
      exact rgg_local_resilience_subdivision_large_r hℓ hn hn_2l Ψ hδ hδ12 h12δ hr_gt
        hΨ.1 H hHG hdeg
  have hlo_prob : ∀ᶠ n : ℕ in Filter.atTop,
      min (1 - (uniformSampleMeasure (Fin n) (volume : Measure I)).real (bad₁ n))
        ((uniformSampleMeasure (Fin n) (volume : Measure I)).real (good₂ n)) ≤
      (uniformSampleMeasure (Fin n) (volume : Measure I)).real (good n) := by
    filter_upwards [hsub_ev] with n hs
    split_ifs at hs with hle
    · refine (min_le_left _ _).trans ?_
      rw [← probReal_compl_eq_one_sub (hm1 n)]
      exact measureReal_mono hs
    · exact (min_le_right _ _).trans (measureReal_mono hs)
  have hlim_min : Filter.Tendsto (fun n : ℕ ↦
      min (1 - (uniformSampleMeasure (Fin n) (volume : Measure I)).real (bad₁ n))
        ((uniformSampleMeasure (Fin n) (volume : Measure I)).real (good₂ n)))
      Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto
        (fun n : ℕ ↦ 1 - (uniformSampleMeasure (Fin n) (volume : Measure I)).real (bad₁ n))
        Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hz1
    simpa using h1.min hsand2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_min tendsto_const_nhds
    hlo_prob (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- **1D RGG local resilience (`main.tex:134`, `effectiveMinDegree` `ℕ∞` form)**. -/
theorem rgg_local_resilience_subdivision_aas {ε : ℝ} (hε : 0 < ε) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ → ℝ,
      (∀ᶠ n : ℕ in Filter.atTop, C * Real.log n / n ≤ r n) →
      Filter.Tendsto
        (fun n : ℕ ↦ (uniformSampleMeasure (Fin n) (volume : Measure I)).real
          {Ψ : Fin n → I |
            let G := SimpleGraph.geometricGraph Ψ (r n)
            let perm := Tuple.sort Ψ
            ∀ (hn : ℓ + 2 ≤ n) (H : SimpleGraph (Fin n)),
              H ≤ G → (⌈(1 + ε) * n * r n⌉₊ : ℕ∞) ≤ H.effectiveMinDegree G →
                H.IsRootedKTwoLSpanningSubdivision ℓ
                  (perm ⟨0, by omega⟩) (perm ⟨n - 1, by omega⟩) ∧
                SimpleGraph.IsSpanningTopologicalMinor
                  (completeBipartiteGraph (Fin 2) (Fin ℓ)) H})
        Filter.atTop (nhds 1) := by
  obtain ⟨C, hC, hreal⟩ := rgg_local_resilience_subdivision_real_aas hε hℓ
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  have hlog_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  have hn1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have hle : ∀ᶠ n : ℕ in Filter.atTop,
      (uniformSampleMeasure (Fin n) (volume : Measure I)).real
        {Ψ : Fin n → I |
          let G := SimpleGraph.geometricGraph Ψ (r n)
          let perm := Tuple.sort Ψ
          ∀ (hn : ℓ + 2 ≤ n) (H : SimpleGraph (Fin n)),
            H ≤ G →
            (∀ v : Fin n,
              min ((1 + ε) * n * r n) ((G.neighborSet v).ncard : ℝ) ≤
                ((H.neighborSet v).ncard : ℝ)) →
            H.IsRootedKTwoLSpanningSubdivision ℓ (perm ⟨0, by omega⟩) (perm ⟨n - 1, by omega⟩) ∧
            SimpleGraph.IsSpanningTopologicalMinor (completeBipartiteGraph (Fin 2) (Fin ℓ)) H} ≤
      (uniformSampleMeasure (Fin n) (volume : Measure I)).real
        {Ψ : Fin n → I |
          let G := SimpleGraph.geometricGraph Ψ (r n)
          let perm := Tuple.sort Ψ
          ∀ (hn : ℓ + 2 ≤ n) (H : SimpleGraph (Fin n)),
            H ≤ G → (⌈(1 + ε) * n * r n⌉₊ : ℕ∞) ≤ H.effectiveMinDegree G →
              H.IsRootedKTwoLSpanningSubdivision ℓ (perm ⟨0, by omega⟩) (perm ⟨n - 1, by omega⟩) ∧
              SimpleGraph.IsSpanningTopologicalMinor
                (completeBipartiteGraph (Fin 2) (Fin ℓ)) H} := by
    filter_upwards [hr, hlog_pos, hn1] with n hrn hln hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hr_pos : 0 < r n := lt_of_lt_of_le (by positivity) hrn
    have ht_pos : 0 < (1 + ε) * n * r n := by positivity
    refine measureReal_mono fun Ψ hΨ hn_ge H hHG hdeg ↦ hΨ hn_ge H hHG ?_
    exact ((coe_ceil_le_effectiveMinDegree_iff_real H _ ht_pos).mp hdeg).2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hreal r hr) tendsto_const_nhds
    hle (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- **1D RGG Hamiltonicity local resilience (`main.tex:134`, `ℓ = 2` corollary)**. -/
theorem rgg_local_resilience_isHamiltonian_aas {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ → ℝ,
      (∀ᶠ n : ℕ in Filter.atTop, C * Real.log n / n ≤ r n) →
      Filter.Tendsto
        (fun n : ℕ ↦ (uniformSampleMeasure (Fin n) (volume : Measure I)).real
          {Ψ : Fin n → I |
            let G := SimpleGraph.geometricGraph Ψ (r n)
            ∀ H : SimpleGraph (Fin n),
              H ≤ G → (⌈(1 + ε) * n * r n⌉₊ : ℕ∞) ≤ H.effectiveMinDegree G →
                H.IsHamiltonian})
        Filter.atTop (nhds 1) := by
  obtain ⟨C, hC, hsub⟩ := rgg_local_resilience_subdivision_aas hε (by decide : 1 ≤ 2)
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  have hn4 : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ n := Filter.eventually_ge_atTop 4
  have hle : ∀ᶠ n : ℕ in Filter.atTop,
      (uniformSampleMeasure (Fin n) (volume : Measure I)).real
        {Ψ : Fin n → I |
          let G := SimpleGraph.geometricGraph Ψ (r n)
          let perm := Tuple.sort Ψ
          ∀ (hn : 2 + 2 ≤ n) (H : SimpleGraph (Fin n)),
            H ≤ G → (⌈(1 + ε) * n * r n⌉₊ : ℕ∞) ≤ H.effectiveMinDegree G →
              H.IsRootedKTwoLSpanningSubdivision 2
                (perm ⟨0, by omega⟩) (perm ⟨n - 1, by omega⟩) ∧
              SimpleGraph.IsSpanningTopologicalMinor (completeBipartiteGraph (Fin 2) (Fin 2)) H} ≤
      (uniformSampleMeasure (Fin n) (volume : Measure I)).real
        {Ψ : Fin n → I |
          let G := SimpleGraph.geometricGraph Ψ (r n)
          ∀ H : SimpleGraph (Fin n),
            H ≤ G → (⌈(1 + ε) * n * r n⌉₊ : ℕ∞) ≤ H.effectiveMinDegree G →
              H.IsHamiltonian} := by
    filter_upwards [hn4] with n hn
    refine measureReal_mono fun Ψ hΨ H hHG hdeg ↦ (hΨ hn H hHG hdeg).1.isHamiltonian
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hsub r hr) tendsto_const_nhds
    hle (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- **Strengthened greedy 1D RGG local resilience (`main.tex:137`, general `ℓ ≥ 1`,
`r n ≤ 1 - c`)**: allows vertices near `0` to have degree descending linearly down to `ℓ`. -/
theorem rgg_greedy_local_resilience_subdivision_aas {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ → ℝ,
      (∀ᶠ n : ℕ in Filter.atTop, C * Real.log n / n ≤ r n ∧ r n ≤ 1 - c) →
      Filter.Tendsto
        (fun n : ℕ ↦ (uniformSampleMeasure (Fin n) (volume : Measure I)).real
          {Ψ : Fin n → I |
            let G := SimpleGraph.geometricGraph Ψ (r n)
            let perm := Tuple.sort Ψ
            ∀ (hn : ℓ + 2 ≤ n) (H : SimpleGraph (Fin n)),
              H ≤ G →
              (∀ i : Fin n,
                min ((ℓ + i.val : ℝ))
                  (min ((1 + ε) * n * r n) (((G.neighborSet (perm i)).ncard : ℝ))) ≤
                  ((H.neighborSet (perm i)).ncard : ℝ)) →
              H.IsRootedKTwoLSpanningSubdivision ℓ
                (perm ⟨0, by omega⟩) (perm ⟨n - 1, by omega⟩) ∧
              SimpleGraph.IsSpanningTopologicalMinor
                (completeBipartiteGraph (Fin 2) (Fin ℓ)) H})
        Filter.atTop (nhds 1) := by
  obtain ⟨C, hC, hcore⟩ := rgg_greedy_sub_regime_core hε hc hℓ
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  obtain ⟨bad, hm, hzero, hgood⟩ := hcore r (hr.mono fun _ h ↦ h.1)
  have hsub : ∀ᶠ n in Filter.atTop, (bad n)ᶜ ⊆
      {Ψ : Fin n → I |
        let G := SimpleGraph.geometricGraph Ψ (r n)
        let perm := Tuple.sort Ψ
        ∀ (hn : ℓ + 2 ≤ n) (H : SimpleGraph (Fin n)),
          H ≤ G →
          (∀ i : Fin n,
            min ((ℓ + i.val : ℝ))
              (min ((1 + ε) * n * r n) (((G.neighborSet (perm i)).ncard : ℝ))) ≤
              ((H.neighborSet (perm i)).ncard : ℝ)) →
          H.IsRootedKTwoLSpanningSubdivision ℓ (perm ⟨0, by omega⟩) (perm ⟨n - 1, by omega⟩) ∧
          SimpleGraph.IsSpanningTopologicalMinor (completeBipartiteGraph (Fin 2) (Fin ℓ)) H} := by
    filter_upwards [hr, hgood] with n hrn hg Ψ hΨ
    dsimp only
    exact hg Ψ hΨ hrn.2
  exact tendsto_measureReal_one_of_bad (Filter.Eventually.of_forall hm) hsub hzero

/-- **Strengthened greedy 1D RGG Hamiltonicity local resilience (`main.tex:137`)**: holds for all
`r n ≥ C * Real.log n / n`, combining `greedyRun_isRootedKTwoLSpanningSubdivision` for
`r n ≤ 1 - 3 * δ` with Pósa's criterion for `1 - 3 * δ < r n`. -/
theorem rgg_greedy_local_resilience_isHamiltonian_aas {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ → ℝ,
      (∀ᶠ n : ℕ in Filter.atTop, C * Real.log n / n ≤ r n) →
      Filter.Tendsto
        (fun n : ℕ ↦ (uniformSampleMeasure (Fin n) (volume : Measure I)).real
          {Ψ : Fin n → I |
            let G := SimpleGraph.geometricGraph Ψ (r n)
            let perm := Tuple.sort Ψ
            ∀ H : SimpleGraph (Fin n),
              H ≤ G →
              (∀ i : Fin n,
                min (2 + i.val : ℝ)
                  (min ((1 + ε) * n * r n) (((G.neighborSet (perm i)).ncard : ℝ))) ≤
                  ((H.neighborSet (perm i)).ncard : ℝ)) →
              H.IsHamiltonian})
        Filter.atTop (nhds 1) := by
  let δ : ℝ := min (ε / 12) (1 / 12)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ12 : δ ≤ 1 / 12 := min_le_right _ _
  have h12δ : 12 * δ ≤ ε := by have : δ ≤ ε / 12 := min_le_left _ _; linarith
  obtain ⟨C, hC, hcore⟩ := rgg_greedy_sub_regime_core hε (by positivity : 0 < 3 * δ)
    (by decide : 1 ≤ 2)
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  obtain ⟨bad₁, hm1, hz1, hg1⟩ := hcore r hr
  let bad_large (n : ℕ) : Set (Fin n → I) :=
    {Ψ : Fin n → I | (#{i : Fin n | (Ψ i : ℝ) ∈ Set.Icc (0 : ℝ) (3 / 4)} : ℝ) ≤
      (1 - 1 / 12 : ℝ) * (n * (3 / 4 : ℝ))} ∪
    {Ψ : Fin n → I | (#{i : Fin n | (Ψ i : ℝ) ∈ Set.Icc (1 / 4 : ℝ) 1} : ℝ) ≤
      (1 - 1 / 12 : ℝ) * (n * (3 / 4 : ℝ))}
  let bad (n : ℕ) : Set (Fin n → I) := if r n ≤ 1 - 3 * δ then bad₁ n else bad_large n
  have hmeas_bad : ∀ n : ℕ, MeasurableSet (bad n) := fun n ↦ by
    dsimp only [bad]; split_ifs
    · exact hm1 n
    · exact (measurableSet_card_filter_pred_le _
        (measurableSet_Icc.preimage measurable_subtype_coe) _).union
        (measurableSet_card_filter_pred_le _
          (measurableSet_Icc.preimage measurable_subtype_coe) _)
  have hzero_large : Filter.Tendsto
      (fun n : ℕ ↦ (uniformSampleMeasure (Fin n) (volume : Measure I)).real (bad_large n))
      Filter.atTop (nhds 0) := by
    have hupper : ∀ n : ℕ,
        (uniformSampleMeasure (Fin n) (volume : Measure I)).real (bad_large n) ≤
          2 * Real.exp (-(n * (3 / 4 : ℝ)) * (1 / 12 : ℝ) ^ 2 / 2) := fun n ↦ by
      let p1 : I → Prop := fun x ↦ (x : ℝ) ∈ Set.Icc (0 : ℝ) (3 / 4)
      let p2 : I → Prop := fun x ↦ (x : ℝ) ∈ Set.Icc (1 / 4 : ℝ) 1
      have hv1 : (volume : Measure I).real {x : I | p1 x} = 3 / 4 := by
        simpa [p1] using unitInterval_real_Icc_eq (a := (0 : ℝ)) (b := 3 / 4)
          le_rfl (by norm_num) (by norm_num)
      have hv2 : (volume : Measure I).real {x : I | p2 x} = 3 / 4 := by
        have h := unitInterval_real_Icc_eq (a := (1 : ℝ) / 4) (b := 1)
          (by norm_num) (by norm_num) le_rfl
        norm_num at h
        simpa [p2] using h
      have hc1 := prob_card_pred_le (n := n) p1
        (measurableSet_Icc.preimage measurable_subtype_coe) (by norm_num : (0 : ℝ) ≤ 1 / 12)
      have hc2 := prob_card_pred_le (n := n) p2
        (measurableSet_Icc.preimage measurable_subtype_coe) (by norm_num : (0 : ℝ) ≤ 1 / 12)
      rw [hv1] at hc1; rw [hv2] at hc2
      exact (measureReal_union_le _ _).trans (by linarith)
    have hlim : Filter.Tendsto
        (fun n : ℕ ↦ 2 * Real.exp (-(n * (3 / 4 : ℝ)) * (1 / 12 : ℝ) ^ 2 / 2))
        Filter.atTop (nhds 0) := by
      have hexp : Filter.Tendsto
          (fun n : ℕ ↦ Real.exp (-((3 / 4 : ℝ) * (1 / 12 : ℝ) ^ 2 / 2) * n))
          Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num)
          tendsto_natCast_atTop_atTop)
      have heq : (fun n : ℕ ↦ 2 * Real.exp (-(n * (3 / 4 : ℝ)) * (1 / 12 : ℝ) ^ 2 / 2)) =
          fun n : ℕ ↦ 2 * Real.exp (-((3 / 4 : ℝ) * (1 / 12 : ℝ) ^ 2 / 2) * n) := by
        funext n; congr 2; ring
      rw [heq]
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hexp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Filter.Eventually.of_forall hupper)
  have hzero_bad : Filter.Tendsto
      (fun n : ℕ ↦ (uniformSampleMeasure (Fin n) (volume : Measure I)).real (bad n))
      Filter.atTop (nhds 0) := by
    have hupper : ∀ n : ℕ,
        (uniformSampleMeasure (Fin n) (volume : Measure I)).real (bad n) ≤
          (uniformSampleMeasure (Fin n) (volume : Measure I)).real (bad₁ n) +
          (uniformSampleMeasure (Fin n) (volume : Measure I)).real (bad_large n) := fun n ↦ by
      dsimp only [bad]; split_ifs
      · linarith [measureReal_nonneg (μ := uniformSampleMeasure (Fin n) (volume : Measure I))
          (s := bad_large n)]
      · linarith [measureReal_nonneg (μ := uniformSampleMeasure (Fin n) (volume : Measure I))
          (s := bad₁ n)]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hz1.add hzero_large)
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Filter.Eventually.of_forall hupper)
  have hn48 : ∀ᶠ n : ℕ in Filter.atTop, 48 ≤ n := Filter.eventually_ge_atTop 48
  have hsub : ∀ᶠ n in Filter.atTop, (bad n)ᶜ ⊆
      {Ψ : Fin n → I |
        let G := SimpleGraph.geometricGraph Ψ (r n)
        let perm := Tuple.sort Ψ
        ∀ H : SimpleGraph (Fin n),
          H ≤ G →
          (∀ i : Fin n,
            min (2 + i.val : ℝ)
              (min ((1 + ε) * n * r n) (((G.neighborSet (perm i)).ncard : ℝ))) ≤
              ((H.neighborSet (perm i)).ncard : ℝ)) →
          H.IsHamiltonian} := by
    filter_upwards [hg1, hn48] with n hgn1 hn Ψ hΨ H hHG hdeg
    dsimp only [bad] at hΨ
    split_ifs at hΨ with hle
    · exact (hgn1 Ψ hΨ hle (by omega) H hHG hdeg).1.isHamiltonian
    · have hr_gt : 1 - 3 * δ < r n := not_le.mp hle
      have hr34 : (3 : ℝ) / 4 < r n := by linarith
      have h1r : 1 < (1 + ε) * r n := by
        have h1 : (1 + 12 * δ) * (1 - 3 * δ) ≤ (1 + ε) * r n :=
          mul_le_mul (by linarith) hr_gt.le (by linarith) (by positivity)
        have h2 : (1 : ℝ) < (1 + 12 * δ) * (1 - 3 * δ) := by
          nlinarith [mul_le_mul_of_nonneg_left hδ12 hδ.le]
        linarith
      have hcnt1 : (1 - 1 / 12 : ℝ) * (n * (3 / 4 : ℝ)) <
          #{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc (0 : ℝ) (3 / 4)} :=
        lt_of_not_ge fun h ↦ hΨ (.inl h)
      have hcnt2 : (1 - 1 / 12 : ℝ) * (n * (3 / 4 : ℝ)) <
          #{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc (1 / 4 : ℝ) 1} :=
        lt_of_not_ge fun h ↦ hΨ (.inr h)
      exact rgg_posa_of_large_degree hn Ψ hr34 h1r hcnt1 hcnt2 H hdeg
  exact tendsto_measureReal_one_of_bad (Filter.Eventually.of_forall hmeas_bad) hsub hzero_bad

/-! ### 2. Conjecture Implication (`main.tex:148`, `ELW24` Conjecture 1.3 for `d = 1`) -/

/-- **`PathPowerHalfDegreeHamiltonianConjecture` implies 1D `(1 / 2 + ε)`-local resilience
(`main.tex:148`)**: assuming `SimpleGraph.PathPowerHalfDegreeHamiltonianConjecture`, for every
`ε > 0` there exists `C > 0` such that whenever `r n ≥ C * Real.log n / n`, a.a.s. every
`H ≤ G(n, r n)` with `deg_H(v) ≥ (1 / 2 + ε) * deg_G(v)` for all `v` is Hamiltonian. -/
theorem rgg_local_resilience_half_plus_eps_of_pathPowerHalfDegreeConjecture
    (hconj : SimpleGraph.PathPowerHalfDegreeHamiltonianConjecture)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ → ℝ,
      (∀ᶠ n : ℕ in Filter.atTop, C * Real.log n / n ≤ r n) →
      Filter.Tendsto
        (fun n : ℕ ↦ (uniformSampleMeasure (Fin n) (volume : Measure I)).real
          {Ψ : Fin n → I |
            let G := SimpleGraph.geometricGraph Ψ (r n)
            ∀ H : SimpleGraph (Fin n),
              H ≤ G →
              (∀ v : Fin n,
                (1 / 2 + ε) * ((G.neighborSet v).ncard : ℝ) ≤
                  ((H.neighborSet v).ncard : ℝ)) →
              H.IsHamiltonian})
        Filter.atTop (nhds 1) := by
  let η : ℝ := min (ε / (1 + ε)) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη12 : η ≤ 1 / 2 := min_le_right _ _
  have hη_eps : (1 + ε) * η ≤ ε := by
    have hle : η ≤ ε / (1 + ε) := min_le_left _ _
    rwa [mul_comm, ← le_div_iff₀ (by linarith)]
  obtain ⟨C, hC, hsand⟩ := rgg_graphPower_sandwich_aas hη
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  let M₀ : ℝ := max (6 / η) (16 / ε)
  have hlog_big : ∀ᶠ n : ℕ in Filter.atTop, M₀ ≤ C * Real.log n :=
    ((Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hC).eventually_ge_atTop M₀
  have hn_big : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ n ∧ 8 / ε + 1 ≤ (n : ℝ) :=
    (Filter.eventually_ge_atTop 4).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 / ε + 1))
  let goodSand (n : ℕ) : Set (Fin n → I) :=
    {Ψ : Fin n → I |
      let perm := Tuple.sort Ψ
      (SimpleGraph.pathGraph n).graphPower ⌊(1 - η / 3) * n * r n⌋₊ ≤
        (SimpleGraph.geometricGraph Ψ (r n)).comap perm ∧
      (SimpleGraph.geometricGraph Ψ (r n)).comap perm ≤
        (SimpleGraph.pathGraph n).graphPower ⌊(1 + η / 3) * n * r n⌋₊}
  let goodHalf (n : ℕ) : Set (Fin n → I) :=
    {Ψ : Fin n → I |
      let G := SimpleGraph.geometricGraph Ψ (r n)
      ∀ H : SimpleGraph (Fin n),
        H ≤ G →
        (∀ v : Fin n,
          (1 / 2 + ε) * ((G.neighborSet v).ncard : ℝ) ≤ ((H.neighborSet v).ncard : ℝ)) →
        H.IsHamiltonian}
  have hle : ∀ᶠ n : ℕ in Filter.atTop,
      (uniformSampleMeasure (Fin n) (volume : Measure I)).real (goodSand n) ≤
      (uniformSampleMeasure (Fin n) (volume : Measure I)).real (goodHalf n) := by
    filter_upwards [hr, hlog_big, hn_big] with n hrn hM ⟨hn4, hn_eps⟩
    have hn_pos : (0 : ℝ) < n := by positivity
    have hnr : M₀ ≤ (n : ℝ) * r n := by
      have := mul_le_mul_of_nonneg_left hrn hn_pos.le
      rw [mul_div_cancel₀ _ hn_pos.ne'] at this
      exact hM.trans this
    have hnr_6 : 6 / η ≤ (n : ℝ) * r n := (le_max_left _ _).trans hnr
    have hnr_16 : 16 / ε ≤ (n : ℝ) * r n := (le_max_right _ _).trans hnr
    refine measureReal_mono fun Ψ hΨ H hHG hdeg ↦
      rgg_isHamiltonian_of_half_degree_ge_of_sandwich hconj hn4 hε hη hη12 hη_eps
        Ψ hnr_6 hnr_16 hn_eps hΨ H hHG hdeg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hsand r hr) tendsto_const_nhds
    hle (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)

section Witnesses

open SimpleGraph

/-! ### 3. Non-Vacuity Witnesses -/

/-- Canonical evenly spaced 6-point embedding in `[0, 1]`. -/
noncomputable def rggWitnessSixCoords : Fin 6 → I := fun i ↦
  ⟨(i.val : ℝ) / 5, by positivity, by
    have : (i.val : ℝ) ≤ 5 := by exact_mod_cast (by omega : i.val ≤ 5)
    linarith⟩

/-- Definitional expansion of `Papers.arxiv_2407_05889.rggWitnessSixCoords`. -/
lemma rggWitnessSixCoords_def :
    rggWitnessSixCoords = fun i : Fin 6 ↦
      (⟨(i.val : ℝ) / 5, by positivity, by
        have : (i.val : ℝ) ≤ 5 := by exact_mod_cast (by omega : i.val ≤ 5)
        linarith⟩ : I) := rfl

/-- Coordinate evaluation of `Papers.arxiv_2407_05889.rggWitnessSixCoords`. -/
@[simp, grind =]
lemma rggWitnessSixCoords_apply (i : Fin 6) :
    (rggWitnessSixCoords i : ℝ) = (i.val : ℝ) / 5 := rfl

/-- `Tuple.sort rggWitnessSixCoords` is the identity permutation on `Fin 6`. -/
theorem sort_rggWitnessSixCoords : Tuple.sort rggWitnessSixCoords = Equiv.refl (Fin 6) := by
  rw [Tuple.sort_eq_refl_iff_monotone]
  intro i j hij
  exact Subtype.coe_le_coe.mp (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by norm_num))

/-- `geometricGraph rggWitnessSixCoords (3 / 5)` equals `(pathGraph 6).graphPower 3`. -/
theorem geometricGraph_rggWitnessSixCoords_eq :
    geometricGraph rggWitnessSixCoords (3 / 5) = (pathGraph 6).graphPower 3 := by
  ext u v
  rw [geometricGraph_adj, graphPower_pathGraph_adj]
  refine and_congr_right fun _ ↦ ?_
  rw [Subtype.dist_eq, Real.dist_eq, rggWitnessSixCoords_apply, rggWitnessSixCoords_apply]
  have heq : (u.val : ℝ) / 5 - (v.val : ℝ) / 5 = ((u.val : ℤ) - (v.val : ℤ) : ℝ) / 5 := by
    push_cast; ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5),
    div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 5)]
  have hcast : |((u.val : ℤ) - (v.val : ℤ) : ℝ)| =
      ((Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) : ℕ) : ℝ) := by
    rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs, Int.cast_sub,
      Int.cast_natCast, Int.cast_natCast]
  rw [hcast]
  exact_mod_cast Iff.rfl

/-- Strict proper subgraph of `(pathGraph 6).graphPower 3` obtained by deleting edge `{2, 3}`. -/
def rggWitnessSixSubgraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 3 ∧ s(u, v) ≠ s(2, 3)
  symm.symm _ _ h := ⟨h.1.symm, by omega, by rw [Sym2.eq_swap]; exact h.2.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `Papers.arxiv_2407_05889.rggWitnessSixSubgraph`. -/
lemma rggWitnessSixSubgraph_def :
    rggWitnessSixSubgraph =
      { Adj := fun u v ↦ u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 3 ∧ s(u, v) ≠ s(2, 3)
        symm.symm := fun _ _ h ↦ ⟨h.1.symm, by omega, by rw [Sym2.eq_swap]; exact h.2.2⟩
        loopless.irrefl := fun _ h ↦ h.1 rfl } := rfl

/-- Adjacency characterization of `Papers.arxiv_2407_05889.rggWitnessSixSubgraph`. -/
@[simp, grind =]
lemma rggWitnessSixSubgraph_adj {u v : Fin 6} :
    rggWitnessSixSubgraph.Adj u v ↔
      u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 3 ∧ s(u, v) ≠ s(2, 3) := Iff.rfl

/-- Decidable adjacency instance for `Papers.arxiv_2407_05889.rggWitnessSixSubgraph`. -/
instance instDecidableRelRggWitnessSixSubgraph : DecidableRel rggWitnessSixSubgraph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 3 ∧ s(u, v) ≠ s(2, 3)))

/-- `rggWitnessSixSubgraph` is a strict proper subgraph of
`geometricGraph rggWitnessSixCoords (3/5)` satisfying `HasLeftUmbrella`, `effectiveMinDegree = 4`,
`IsRootedKTwoLSpanningSubdivision 2 0 5`, and `IsHamiltonian`. -/
theorem rggWitnessSixSubgraph_properties :
    let G := geometricGraph rggWitnessSixCoords (3 / 5)
    let perm := Tuple.sort rggWitnessSixCoords
    HasLeftUmbrella (G.comap perm) ∧
      rggWitnessSixSubgraph < G ∧
      rggWitnessSixSubgraph.effectiveMinDegree G = 4 ∧
      (⌈(1 + 1 / 9 : ℝ) * 6 * (3 / 5 : ℝ)⌉₊ : ℕ∞) ≤ rggWitnessSixSubgraph.effectiveMinDegree G ∧
      rggWitnessSixSubgraph.IsRootedKTwoLSpanningSubdivision 2 (perm 0) (perm 5) ∧
      rggWitnessSixSubgraph.IsHamiltonian := by
  let perm := Tuple.sort rggWitnessSixCoords
  have hG_eq : geometricGraph rggWitnessSixCoords (3 / 5) = (pathGraph 6).graphPower 3 :=
    geometricGraph_rggWitnessSixCoords_eq
  have hperm : perm = Equiv.refl (Fin 6) := sort_rggWitnessSixCoords
  have hle : rggWitnessSixSubgraph ≤ geometricGraph rggWitnessSixCoords (3 / 5) := fun u v h ↦ by
    rw [hG_eq, graphPower_pathGraph_adj]
    rw [rggWitnessSixSubgraph_adj] at h
    exact ⟨h.1, h.2.1⟩
  have hlt : rggWitnessSixSubgraph < geometricGraph rggWitnessSixCoords (3 / 5) := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hadj : rggWitnessSixSubgraph.Adj 2 3 := by
      rw [heq, hG_eq, graphPower_pathGraph_adj]; decide
    exact ((rggWitnessSixSubgraph_adj).mp hadj).2.2 rfl
  have hdeg_G : ∀ v : Fin 6, (geometricGraph rggWitnessSixCoords (3 / 5)).degree v =
      if v.val < 3 then v.val + 3 else if v.val = 3 then 5 else 8 - v.val := fun v ↦ by
    rw [← ncard_neighborSet, hG_eq, ncard_neighborSet_graphPower_pathGraph]
    fin_cases v <;> decide
  have heff4 : rggWitnessSixSubgraph.HasEffectiveMinDegree
      (geometricGraph rggWitnessSixCoords (3 / 5)) 4 := by
    rw [hasEffectiveMinDegree_iff_degree]
    refine ⟨hle, fun v ↦ ?_⟩
    rw [hdeg_G]; fin_cases v <;> decide
  have hnot5 : ¬ rggWitnessSixSubgraph.HasEffectiveMinDegree
      (geometricGraph rggWitnessSixCoords (3 / 5)) 5 := by
    rw [hasEffectiveMinDegree_iff_degree]
    rintro ⟨_, hdeg⟩
    have h2 := hdeg 2
    rw [hdeg_G] at h2
    revert h2; decide
  have heff_eq : rggWitnessSixSubgraph.effectiveMinDegree
      (geometricGraph rggWitnessSixCoords (3 / 5)) = 4 := by
    refine le_antisymm ?_ ((coe_le_effectiveMinDegree_iff hle 4).mpr heff4)
    rw [effectiveMinDegree_def]
    refine sSup_le ?_
    rintro _ ⟨m, rfl, hm⟩
    rcases le_or_gt m 4 with hm4 | hm5
    · exact Nat.cast_le.mpr hm4
    · exact absurd (hm.anti_deg hm5) hnot5
  have hceil : (⌈(1 + 1 / 9 : ℝ) * 6 * (3 / 5 : ℝ)⌉₊ : ℕ∞) ≤
      rggWitnessSixSubgraph.effectiveMinDegree (geometricGraph rggWitnessSixCoords (3 / 5)) := by
    rw [show (1 + 1 / 9 : ℝ) * 6 * (3 / 5 : ℝ) = 4 by norm_num, Nat.ceil_ofNat, heff_eq]
    rfl
  let hp1 : rggWitnessSixSubgraph.Walk 1 5 :=
    Walk.cons (by decide : rggWitnessSixSubgraph.Adj 1 3)
      (Walk.cons (by decide : rggWitnessSixSubgraph.Adj 3 5) Walk.nil)
  let hp2 : rggWitnessSixSubgraph.Walk 2 4 :=
    Walk.cons (by decide : rggWitnessSixSubgraph.Adj 2 4) Walk.nil
  have hp1_supp : hp1.support = [1, 3, 5] := by simp [hp1]
  have hp2_supp : hp2.support = [2, 4] := by simp [hp2]
  let s : Fin 2 → Fin 6 := fun j ↦ match j with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2
  let t : Fin 2 → Fin 6 := fun j ↦ match j with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 4
  let P : ∀ j : Fin 2, rggWitnessSixSubgraph.Walk (s j) (t j) := fun j ↦
    match j with
    | ⟨0, _⟩ => hp1
    | ⟨1, _⟩ => hp2
  have hsub : rggWitnessSixSubgraph.IsRootedKTwoLSpanningSubdivision 2 (perm 0) (perm 5) := by
    rw [hperm]; dsimp
    refine IsRootedKTwoLSpanningSubdivision.of_paths (by decide : (0 : Fin 6) ≠ 5)
      (s := s) (t := t) (P := P) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro ⟨_ | _ | _, hj⟩
      · exact Walk.IsPath.mk' (by change hp1.support.Nodup; rw [hp1_supp]; decide)
      · exact Walk.IsPath.mk' (by change hp2.support.Nodup; rw [hp2_supp]; decide)
      · omega
    · rintro ⟨j1, hj1⟩ ⟨j2, hj2⟩ hne x hx1 hx2
      rcases j1 with _ | _ | j1 <;> rcases j2 with _ | _ | j2
      · exact absurd rfl hne
      · change x ∈ hp1.support at hx1; change x ∈ hp2.support at hx2
        rw [hp1_supp] at hx1; rw [hp2_supp] at hx2
        fin_cases x <;> simp_all
      · omega
      · change x ∈ hp2.support at hx1; change x ∈ hp1.support at hx2
        rw [hp2_supp] at hx1; rw [hp1_supp] at hx2
        fin_cases x <;> simp_all
      · exact absurd rfl hne
      all_goals omega
    · intro z; fin_cases z
      · exact .inl rfl
      · exact .inr (.inr ⟨0, by change (1 : Fin 6) ∈ hp1.support; rw [hp1_supp]; decide⟩)
      · exact .inr (.inr ⟨1, by change (2 : Fin 6) ∈ hp2.support; rw [hp2_supp]; decide⟩)
      · exact .inr (.inr ⟨0, by change (3 : Fin 6) ∈ hp1.support; rw [hp1_supp]; decide⟩)
      · exact .inr (.inr ⟨1, by change (4 : Fin 6) ∈ hp2.support; rw [hp2_supp]; decide⟩)
      · exact .inr (.inl rfl)
    · rintro ⟨_ | _ | _, hj⟩
      · right; dsimp [s]; decide
      · right; dsimp [s]; decide
      · omega
    · rintro ⟨_ | _ | _, hj⟩
      · left; rfl
      · right; dsimp [t]; decide
      · omega
    · rintro ⟨_ | _ | _, hj⟩ h0
      · change (0 : Fin 6) ∈ hp1.support at h0; rw [hp1_supp] at h0; simp at h0
      · change (0 : Fin 6) ∈ hp2.support at h0; rw [hp2_supp] at h0; simp at h0
      · omega
    · rintro ⟨_ | _ | _, hj⟩ h5
      · rfl
      · change (5 : Fin 6) ∈ hp2.support at h5; rw [hp2_supp] at h5; simp at h5
      · omega
    · rintro ⟨_ | _ | _, hj⟩
      · exact ⟨1, by change (1 : Fin 6) ∈ hp1.support; rw [hp1_supp]; decide, by decide⟩
      · exact ⟨2, by change (2 : Fin 6) ∈ hp2.support; rw [hp2_supp]; decide, by decide⟩
      · omega
  exact ⟨hasLeftUmbrella_geometricGraph_comap_sort _ _, hlt, heff_eq, hceil, hsub,
    hsub.isHamiltonian⟩

/-- Strict proper subgraph of `(pathGraph 6).graphPower 3` obtained by deleting edge `{0, 3}`,
separating strengthened greedy local resilience from `effectiveMinDegree ≥ 3`. -/
def rggWitnessSixGreedySubgraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 3 ∧ s(u, v) ≠ s(0, 3)
  symm.symm _ _ h := ⟨h.1.symm, by omega, by rw [Sym2.eq_swap]; exact h.2.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `Papers.arxiv_2407_05889.rggWitnessSixGreedySubgraph`. -/
lemma rggWitnessSixGreedySubgraph_def :
    rggWitnessSixGreedySubgraph =
      { Adj := fun u v ↦ u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 3 ∧ s(u, v) ≠ s(0, 3)
        symm.symm := fun _ _ h ↦ ⟨h.1.symm, by omega, by rw [Sym2.eq_swap]; exact h.2.2⟩
        loopless.irrefl := fun _ h ↦ h.1 rfl } := rfl

/-- Adjacency characterization of `Papers.arxiv_2407_05889.rggWitnessSixGreedySubgraph`. -/
@[simp, grind =]
lemma rggWitnessSixGreedySubgraph_adj {u v : Fin 6} :
    rggWitnessSixGreedySubgraph.Adj u v ↔
      u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 3 ∧ s(u, v) ≠ s(0, 3) := Iff.rfl

/-- Decidable adjacency instance for `Papers.arxiv_2407_05889.rggWitnessSixGreedySubgraph`. -/
instance instDecidableRelRggWitnessSixGreedySubgraph :
    DecidableRel rggWitnessSixGreedySubgraph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 3 ∧ s(u, v) ≠ s(0, 3)))

/-- `rggWitnessSixGreedySubgraph` satisfies the strengthened greedy degree-sequence condition while
failing `effectiveMinDegree ≥ 3` (`deg 0 = 2 < 3 = deg_G 0`), and is Hamiltonian. -/
theorem rggWitnessSixGreedySubgraph_properties :
    let G := geometricGraph rggWitnessSixCoords (3 / 5)
    let perm := Tuple.sort rggWitnessSixCoords
    rggWitnessSixGreedySubgraph ≤ G ∧
      ¬ ((3 : ℕ∞) ≤ rggWitnessSixGreedySubgraph.effectiveMinDegree G) ∧
      (∀ i : Fin 6,
        min (2 + i.val : ℝ) (min ((1 + 1 / 9 : ℝ) * 6 * (3 / 5 : ℝ))
          (((G.neighborSet (perm i)).ncard : ℝ))) ≤
          ((rggWitnessSixGreedySubgraph.neighborSet (perm i)).ncard : ℝ)) ∧
      rggWitnessSixGreedySubgraph.IsHamiltonian := by
  let perm := Tuple.sort rggWitnessSixCoords
  have hG_eq : geometricGraph rggWitnessSixCoords (3 / 5) = (pathGraph 6).graphPower 3 :=
    geometricGraph_rggWitnessSixCoords_eq
  have hperm : perm = Equiv.refl (Fin 6) := sort_rggWitnessSixCoords
  have hle : rggWitnessSixGreedySubgraph ≤ geometricGraph rggWitnessSixCoords (3 / 5) :=
    fun u v h ↦ by
      rw [hG_eq, graphPower_pathGraph_adj]
      rw [rggWitnessSixGreedySubgraph_adj] at h
      exact ⟨h.1, h.2.1⟩
  have hdeg_G : ∀ v : Fin 6, (geometricGraph rggWitnessSixCoords (3 / 5)).degree v =
      if v.val < 3 then v.val + 3 else if v.val = 3 then 5 else 8 - v.val := fun v ↦ by
    rw [← ncard_neighborSet, hG_eq, ncard_neighborSet_graphPower_pathGraph]
    fin_cases v <;> decide
  have hnot3 : ¬ ((3 : ℕ∞) ≤ rggWitnessSixGreedySubgraph.effectiveMinDegree
      (geometricGraph rggWitnessSixCoords (3 / 5))) := by
    change ¬ (((3 : ℕ) : ℕ∞) ≤ _)
    rw [coe_le_effectiveMinDegree_iff_of_pos (by decide), hasEffectiveMinDegree_iff_degree]
    rintro ⟨_, hdeg⟩
    have h0 := hdeg 0
    rw [hdeg_G] at h0
    revert h0; decide
  have hgreedy : ∀ i : Fin 6,
      min (2 + i.val : ℝ) (min ((1 + 1 / 9 : ℝ) * 6 * (3 / 5 : ℝ))
        ((((geometricGraph rggWitnessSixCoords (3 / 5)).neighborSet
          (perm i)).ncard : ℝ))) ≤
        ((rggWitnessSixGreedySubgraph.neighborSet (perm i)).ncard : ℝ) := fun i ↦ by
    rw [hperm]; dsimp
    rw [ncard_neighborSet, ncard_neighborSet, hdeg_G,
      show (1 + 1 / 9 : ℝ) * 6 * (3 / 5 : ℝ) = 4 by norm_num]
    have hnat : min (2 + i.val) (min 4 (if i.val < 3 then i.val + 3 else if i.val = 3 then 5
        else 8 - i.val)) ≤ rggWitnessSixGreedySubgraph.degree i := by
      fin_cases i <;> decide
    have hcast : ((min (2 + i.val) (min 4 (if i.val < 3 then i.val + 3
        else if i.val = 3 then 5 else 8 - i.val)) : ℕ) : ℝ) ≤
        (rggWitnessSixGreedySubgraph.degree i : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_min] using hcast
  have hham : rggWitnessSixGreedySubgraph.IsHamiltonian := by
    let c : rggWitnessSixGreedySubgraph.Walk 0 0 :=
      Walk.cons (by decide : rggWitnessSixGreedySubgraph.Adj 0 1)
        (Walk.cons (by decide : rggWitnessSixGreedySubgraph.Adj 1 3)
          (Walk.cons (by decide : rggWitnessSixGreedySubgraph.Adj 3 5)
            (Walk.cons (by decide : rggWitnessSixGreedySubgraph.Adj 5 4)
              (Walk.cons (by decide : rggWitnessSixGreedySubgraph.Adj 4 2)
                (Walk.cons (by decide : rggWitnessSixGreedySubgraph.Adj 2 0) Walk.nil)))))
    have hc_supp : c.support = [0, 1, 3, 5, 4, 2, 0] := by simp [c]
    have hc_edges : c.edges =
        [s(0, 1), s(1, 3), s(3, 5), s(5, 4), s(4, 2), s(2, 0)] := by simp [c]
    refine ((Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support (p := c)).mpr
      ⟨?_, fun v ↦ ?_⟩).isHamiltonian
    · rw [Walk.isCycle_def, Walk.isTrail_def, hc_edges, hc_supp]
      exact ⟨by decide, by simp [c], by decide⟩
    · rw [hc_supp]; fin_cases v <;> decide
  exact ⟨hle, hnot3, hgreedy, hham⟩

end Witnesses

/-! ### 4. Probabilistic Instantiation Witness -/

/-- **Probabilistic instantiation witness**: at constant threshold `r _ := 1 / 2` and `ε := 1 / 2`,
the greedy Hamiltonicity local resilience event holds asymptotically almost surely. -/
theorem rgg_const_half_witness_aas :
    Filter.Tendsto
      (fun n : ℕ ↦ (uniformSampleMeasure (Fin n) (volume : Measure I)).real
        {Ψ : Fin n → I |
          let G := SimpleGraph.geometricGraph Ψ (1 / 2)
          let perm := Tuple.sort Ψ
          ∀ H : SimpleGraph (Fin n),
            H ≤ G →
            (∀ i : Fin n,
              min (2 + i.val : ℝ)
                (min ((1 + 1 / 2 : ℝ) * n * (1 / 2)) (((G.neighborSet (perm i)).ncard : ℝ))) ≤
                ((H.neighborSet (perm i)).ncard : ℝ)) →
            H.IsHamiltonian})
      Filter.atTop (nhds 1) := by
  obtain ⟨C, _, hthm⟩ :=
    rgg_greedy_local_resilience_isHamiltonian_aas (by norm_num : (0 : ℝ) < 1 / 2)
  have hlog : Filter.Tendsto (fun n : ℕ ↦ C * Real.log n / n) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h1 : Filter.Tendsto (fun n : ℕ ↦ C * (Real.log n / n)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul (h0.comp tendsto_natCast_atTop_atTop)
    simpa [mul_div_assoc] using h1
  exact hthm (fun _ ↦ 1 / 2) (hlog.eventually_lt_const (by norm_num) |>.mono fun _ h ↦ h.le)

end Papers.arxiv_2407_05889
