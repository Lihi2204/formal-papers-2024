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

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Probability.Concentration.BernoulliBoundedDifferencesExt
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import PaperLib.Probability.Percolation.GraphPercolation

import Mathlib.Combinatorics.SimpleGraph.Metric
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Shared Probabilistic and Combinatorial Lemmas (`arXiv:2407.16458`)

This module establishes the common probabilistic and graph-theoretic tools used throughout the
formalization of Diskin–Erde–Kang–Krivelevich (`arXiv:2407.16458`):

1. **Chernoff tail bounds for binomial degrees**: two-sided and upper
   multiplicative Chernoff inequalities for `Bin(d, p)` (`chernoff_binomial_abs_sub_gt_le`,
   `chernoff_binomial_abs_sub_ge_le`, `chernoff_binomial_ge_le`).
2. **Bernstein-repaired bounded-differences inequality**: concentration for
   bounded-differences observables on `{0, 1}^m` under i.i.d. `Ber(p)` coordinates, incorporating
   the linear Bernstein denominator term `K * t / 3` (`bernoulli_bounded_diff_bernstein`).
3. **Bond percolation degrees and independent sets**: binomial degree laws in `G.bondOpenGraph ω`
   (`bondDegree_hasLaw_binomial`) and mutual independence of vertex degrees across any independent
   set (`iIndepFun_bondDegree_of_pairwise_not_adj`).
4. **Hypercube sphere neighbor counts** (`\eqref{e:cubestructure}`): exact upward and downward
   neighbor counts at distance `k` from a root in `SimpleGraph.hypercubeGraph d`.

## Main declarations

* `Papers.arxiv_2407_16458.chernoff_binomial_abs_sub_gt_le`
* `Papers.arxiv_2407_16458.chernoff_binomial_abs_sub_ge_le`
* `Papers.arxiv_2407_16458.chernoff_binomial_ge_le`
* `Papers.arxiv_2407_16458.bernoulli_bounded_diff_bernstein`
* `Papers.arxiv_2407_16458.bondDegree_hasLaw_binomial`
* `Papers.arxiv_2407_16458.iIndepFun_bondDegree_of_pairwise_not_adj`
* `Papers.arxiv_2407_16458.hypercube_sphere_neighbor_card`

## Source correspondence

* `main.tex` (`arXiv:2407.16458`, Section 2):
  -  (lines 97–102): `chernoff_binomial_abs_sub_gt_le`.
  -  (lines 105–110): `bernoulli_bounded_diff_bernstein` (repaired form).
  - `\eqref{e:cubestructure}` (lines 169–174): `hypercube_sphere_neighbor_card`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2407_16458/Errata.lean` for a
counterexample to the stated denominator `2 * K^2 * m * p` of  (lines 105–110),
repaired here with the Bernstein denominator `2 * (K^2 * m * p + K * t / 3)`.
-/

public section

namespace Papers.arxiv_2407_16458

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal

/-! ### 1. Binomial Chernoff Bounds -/

section Chernoff

/-- **Upper Chernoff bound**: for `d : ℕ`, `p : unitInterval`, and `0 ≤ t ≤ d * p`,
`Bin(d, p).real {k | d * p + t ≤ k} ≤ exp (-t^2 / (3 * (d * p)))`. -/
theorem chernoff_binomial_ge_le (d : ℕ) (p : unitInterval) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ (d : ℝ) * (p : ℝ)) :
    Bin(d, p).real {k : ℕ | (d : ℝ) * (p : ℝ) + t ≤ (k : ℝ)} ≤
      Real.exp (-t ^ 2 / (3 * ((d : ℝ) * (p : ℝ)))) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp only [add_zero, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq MeasureTheory.probReal_univ
  · have hdp_pos : 0 < (d : ℝ) * (p : ℝ) := ht_pos.trans_le ht
    set δ : ℝ := t / ((d : ℝ) * (p : ℝ))
    have hδ0 : 0 ≤ δ := div_nonneg ht0 hdp_pos.le
    have hδ1 : δ ≤ 1 := (div_le_one hdp_pos).mpr ht
    have hset : {k : ℕ | (d : ℝ) * (p : ℝ) + t ≤ (k : ℝ)} =
        {k : ℕ | (1 + δ) * ((p : ℝ) * (d : ℝ)) ≤ (k : ℝ)} := by
      ext k
      simp only [Set.mem_ofPred_eq]
      have heq : (1 + δ) * ((p : ℝ) * (d : ℝ)) = (d : ℝ) * (p : ℝ) + t := by
        dsimp [δ]
        rw [add_mul, one_mul, mul_comm (p : ℝ) (d : ℝ), div_mul_cancel₀ _ hdp_pos.ne']
      rw [heq]
    rw [hset]
    refine (binomial_real_ge_one_add_mul_le_exp_div_three d p hδ0 hδ1).trans_eq ?_
    congr 1
    dsimp [δ]
    have hdp_ne : (d : ℝ) * (p : ℝ) ≠ 0 := hdp_pos.ne'
    have hd_ne : (d : ℝ) ≠ 0 := left_ne_zero_of_mul hdp_ne
    have hp_ne : (p : ℝ) ≠ 0 := right_ne_zero_of_mul hdp_ne
    field_simp [hd_ne, hp_ne]

/-- **Lower Chernoff bound**: for `d : ℕ`, `p : unitInterval`, and `0 ≤ t ≤ d * p`,
`Bin(d, p).real {k | k ≤ d * p - t} ≤ exp (-t^2 / (2 * (d * p)))`. -/
theorem chernoff_binomial_le_le (d : ℕ) (p : unitInterval) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ (d : ℝ) * (p : ℝ)) :
    Bin(d, p).real {k : ℕ | (k : ℝ) ≤ (d : ℝ) * (p : ℝ) - t} ≤
      Real.exp (-t ^ 2 / (2 * ((d : ℝ) * (p : ℝ)))) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp only [sub_zero, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq MeasureTheory.probReal_univ
  · have hdp_pos : 0 < (d : ℝ) * (p : ℝ) := ht_pos.trans_le ht
    set δ : ℝ := t / ((d : ℝ) * (p : ℝ))
    have hδ0 : 0 ≤ δ := div_nonneg ht0 hdp_pos.le
    have hset : {k : ℕ | (k : ℝ) ≤ (d : ℝ) * (p : ℝ) - t} =
        {k : ℕ | (k : ℝ) ≤ (1 - δ) * ((p : ℝ) * (d : ℝ))} := by
      ext k
      simp only [Set.mem_ofPred_eq]
      have heq : (1 - δ) * ((p : ℝ) * (d : ℝ)) = (d : ℝ) * (p : ℝ) - t := by
        dsimp [δ]
        rw [sub_mul, one_mul, mul_comm (p : ℝ) (d : ℝ), div_mul_cancel₀ _ hdp_pos.ne']
      rw [heq]
    rw [hset]
    refine (binomial_real_le_one_sub_mul_le_exp d p hδ0).trans_eq ?_
    congr 1
    dsimp [δ]
    have hdp_ne : (d : ℝ) * (p : ℝ) ≠ 0 := hdp_pos.ne'
    have hd_ne : (d : ℝ) ≠ 0 := left_ne_zero_of_mul hdp_ne
    have hp_ne : (p : ℝ) ≠ 0 := right_ne_zero_of_mul hdp_ne
    field_simp [hd_ne, hp_ne]

/-- **Lemma (`l: chernoff`)** (closed threshold version): for `d : ℕ`, `p : unitInterval`, and
`0 < t ≤ d * p / 2`, `Bin(d, p).real {k | t ≤ |k - d * p|} ≤ 2 * exp (-t^2 / (3 * (d * p)))`. -/
theorem chernoff_binomial_abs_sub_ge_le (d : ℕ) (p : unitInterval) {t : ℝ}
    (ht0 : 0 < t) (ht : t ≤ (d : ℝ) * (p : ℝ) / 2) :
    Bin(d, p).real {k : ℕ | t ≤ |(k : ℝ) - (d : ℝ) * (p : ℝ)|} ≤
      2 * Real.exp (-t ^ 2 / (3 * ((d : ℝ) * (p : ℝ)))) := by
  have hdp_pos : 0 < (d : ℝ) * (p : ℝ) := by linarith
  have ht_le : t ≤ (d : ℝ) * (p : ℝ) := by linarith
  have hsub : {k : ℕ | t ≤ |(k : ℝ) - (d : ℝ) * (p : ℝ)|} ⊆
      {k : ℕ | (d : ℝ) * (p : ℝ) + t ≤ (k : ℝ)} ∪
        {k : ℕ | (k : ℝ) ≤ (d : ℝ) * (p : ℝ) - t} := by
    intro k hk
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hk ⊢
    rcases le_abs.mp hk with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hlow : Real.exp (-t ^ 2 / (2 * ((d : ℝ) * (p : ℝ)))) ≤
      Real.exp (-t ^ 2 / (3 * ((d : ℝ) * (p : ℝ)))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
  calc Bin(d, p).real {k : ℕ | t ≤ |(k : ℝ) - (d : ℝ) * (p : ℝ)|}
      ≤ Bin(d, p).real ({k : ℕ | (d : ℝ) * (p : ℝ) + t ≤ (k : ℝ)} ∪
          {k : ℕ | (k : ℝ) ≤ (d : ℝ) * (p : ℝ) - t}) := measureReal_mono hsub
    _ ≤ Bin(d, p).real {k : ℕ | (d : ℝ) * (p : ℝ) + t ≤ (k : ℝ)} +
          Bin(d, p).real {k : ℕ | (k : ℝ) ≤ (d : ℝ) * (p : ℝ) - t} := measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (3 * ((d : ℝ) * (p : ℝ)))) +
          Real.exp (-t ^ 2 / (2 * ((d : ℝ) * (p : ℝ)))) :=
        add_le_add (chernoff_binomial_ge_le d p ht0.le ht_le)
          (chernoff_binomial_le_le d p ht0.le ht_le)
    _ ≤ 2 * Real.exp (-t ^ 2 / (3 * ((d : ℝ) * (p : ℝ)))) := by linarith

/-- **Lemma (`l: chernoff`)**: for `d : ℕ`, `p : unitInterval`, and `0 < t ≤ d * p / 2`,
`Bin(d, p).real {k | |(k : ℝ) - d * p| > t} ≤ 2 * exp (-t^2 / (3 * (d * p)))`. -/
theorem chernoff_binomial_abs_sub_gt_le (d : ℕ) (p : unitInterval) {t : ℝ}
    (ht0 : 0 < t) (ht : t ≤ (d : ℝ) * (p : ℝ) / 2) :
    Bin(d, p).real {k : ℕ | t < |(k : ℝ) - (d : ℝ) * (p : ℝ)|} ≤
      2 * Real.exp (-t ^ 2 / (3 * ((d : ℝ) * (p : ℝ)))) := by
  have hsub : {k : ℕ | t < |(k : ℝ) - (d : ℝ) * (p : ℝ)|} ⊆
      {k : ℕ | t ≤ |(k : ℝ) - (d : ℝ) * (p : ℝ)|} :=
    fun _ hk ↦ le_of_lt (Set.mem_ofPred_eq.mp hk)
  exact (measureReal_mono hsub).trans (chernoff_binomial_abs_sub_ge_le d p ht0 ht)

end Chernoff

/-! ### 2. Repaired Bounded-Differences Concentration -/

section BoundedDiff

/-- **Repaired Lemma (`l: azuma`)**: for `f : (Fin m → Bool) → ℝ` with coordinatewise bounded
differences at most `K ≥ 0` under i.i.d. `Ber(p)` coordinates, for every `t ≥ 0`,
`P[|f X - E[f X]| ≥ t] ≤ 2 * exp (-t^2 / (2 * (K^2 * m * p + K * t / 3)))`.
See `README.md#formalization-notes` for why the linear `K * t / 3` term is necessary. -/
theorem bernoulli_bounded_diff_bernstein (m : ℕ) (p : unitInterval) {f : (Fin m → Bool) → ℝ}
    {K : ℝ} (hK : 0 ≤ K) (hbd : HasBoundedDifferences f (fun _ ↦ K)) {t : ℝ} (ht : 0 ≤ t) :
    (bernoulliHomMeasure (Fin m) p).real
        {ω | t ≤ |f ω - ∫ ω', f ω' ∂bernoulliHomMeasure (Fin m) p|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (K ^ 2 * (m : ℝ) * (p : ℝ) + K * t / 3))) := by
  simpa only [Fintype.card_fin] using
    hbd.measureReal_abs_sub_integral_ge_le_bernoulliHom p hK ht

/-- General finite-index Bernstein bounded-differences inequality for `bernoulliHomMeasure ι p`. -/
theorem bernoulli_bounded_diff_bernstein_fintype {ι : Type*} [Fintype ι] (p : unitInterval)
    {f : (ι → Bool) → ℝ} {K : ℝ} (hK : 0 ≤ K) (hbd : HasBoundedDifferences f (fun _ ↦ K))
    {t : ℝ} (ht : 0 ≤ t) :
    (bernoulliHomMeasure ι p).real
        {ω | t ≤ |f ω - ∫ ω', f ω' ∂bernoulliHomMeasure ι p|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (K ^ 2 * (Fintype.card ι : ℝ) * (p : ℝ) + K * t / 3))) :=
  hbd.measureReal_abs_sub_integral_ge_le_bernoulliHom p hK ht

end BoundedDiff

/-! ### 3. Bond Percolation Degree Laws and Independent-Set Independence -/

section BondPercolationDegrees

/-- Scoped decidability for adjacency in `G.bondOpenGraph ω` when `G.Adj` is decidable. -/
scoped instance instDecidableRelBondOpenGraphAdj {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : G.edgeSet → Bool) :
    DecidableRel (G.bondOpenGraph ω).Adj := fun u v ↦
  decidable_of_iff (∃ h : G.Adj u v, ω ⟨s(u, v), G.mem_edgeSet.mpr h⟩ = true)
    (G.bondOpenGraph_adj ω u v).symm

/-- The degree of vertex `v` in the open bond subgraph `G.bondOpenGraph ω` equals the sum of
open-edge indicators over `G.neighborFinset v`. -/
theorem bondDegree_eq_sum {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (ω : G.edgeSet → Bool) (v : V) :
    (G.bondOpenGraph ω).degree v =
      ∑ w : G.neighborFinset v,
        if ω ⟨s(v, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v w.1).mp w.2)⟩
        then 1 else 0 := by
  classical
  have hsub : (G.bondOpenGraph ω).neighborFinset v =
      (G.neighborFinset v).filter fun w ↦
        ∃ hw : G.Adj v w, ω ⟨s(v, w), G.mem_edgeSet.mpr hw⟩ = true := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_filter, bondOpenGraph_adj]
    exact ⟨fun ⟨h, hω⟩ ↦ ⟨h, h, hω⟩, fun ⟨_, h, hω⟩ ↦ ⟨h, hω⟩⟩
  rw [← card_neighborFinset_eq_degree, hsub, Finset.card_filter,
    ← Finset.sum_attach (G.neighborFinset v) (fun w ↦
      if ∃ hw : G.Adj v w, ω ⟨s(v, w), G.mem_edgeSet.mpr hw⟩ = true then 1 else 0)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hw_adj : G.Adj v w.1 := (G.mem_neighborFinset v w.1).mp w.2
  simp [hw_adj]

private lemma incident_edge_inj {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] (v : V) :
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

private lemma measurable_bool_toNat :
    Measurable (fun b : Bool ↦ if b then (1 : ℕ) else 0) :=
  measurable_of_countable _

private lemma map_boolToNat_bernoulliMeasure (p : unitInterval) :
    (bernoulliMeasure true false p).map (fun b : Bool ↦ if b then (1 : ℕ) else 0) =
      Ber((1 : ℕ), 0, p) := by
  refine Measure.ext_iff_singleton.mpr fun n ↦ ?_
  rw [Measure.map_apply measurable_bool_toNat (measurableSet_singleton n)]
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

/-- In bond percolation on any finite graph `G` with parameter `p`, the degree
`(G.bondOpenGraph ω).degree v` of a vertex `v` is distributed as `Bin(G.degree v, p)`. -/
theorem bondDegree_hasLaw_binomial {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (p : unitInterval) (v : V) :
    HasLaw (fun ω : G.edgeSet → Bool ↦ (G.bondOpenGraph ω).degree v)
      Bin(G.degree v, p) (G.bondMeasure p) := by
  classical
  let ι := G.neighborFinset v
  let inc : ι → G.edgeSet := fun w ↦
    ⟨s(v, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v w.1).mp w.2)⟩
  have hinc : Function.Injective inc := incident_edge_inj v
  let proj : (G.edgeSet → Bool) → (ι → ℕ) :=
    fun ω w ↦ if ω (inc w) then 1 else 0
  have hmap_bool : (G.bondMeasure p).map (fun ω w ↦ ω (inc w)) = bernoulliHomMeasure ι p := by
    rw [bondMeasure_def]
    exact map_precomp_bernoulliHomMeasure hinc p
  have hmeas_inc : Measurable (fun (ω : G.edgeSet → Bool) w ↦ ω (inc w)) :=
    Measurable.of_eval fun w ↦ measurable_pi_apply (inc w)
  have hmeas_nat : Measurable (fun (z : ι → Bool) w ↦ if z w then (1 : ℕ) else 0) :=
    Measurable.of_eval fun w ↦ measurable_bool_toNat.comp (measurable_pi_apply w)
  have hmap_nat : (G.bondMeasure p).map proj = Measure.pi (fun _ : ι ↦ Ber((1 : ℕ), 0, p)) := by
    have hcomp : proj = (fun (z : ι → Bool) w ↦ if z w then 1 else 0) ∘
        (fun (ω : G.edgeSet → Bool) w ↦ ω (inc w)) := rfl
    rw [hcomp, ← Measure.map_map hmeas_nat hmeas_inc, hmap_bool,
      bernoulliHomMeasure_def, bernoulliProdMeasure_eq_pi]
    have hpi_eq := Measure.pi_map_pi (μ := fun _ : ι ↦ bernoulliMeasure true false p)
      (f := fun _ ↦ fun b : Bool ↦ if b then (1 : ℕ) else 0)
      (fun _ ↦ measurable_bool_toNat.aemeasurable)
    simpa [map_boolToNat_bernoulliMeasure] using hpi_eq
  have hsum_law := hasLaw_sum_pi_bernoulliMeasure ι p
  have hcard : Fintype.card ι = G.degree v := by
    rw [Fintype.card_coe, card_neighborFinset_eq_degree]
  rw [hcard] at hsum_law
  have hcomp_law : HasLaw (fun ω ↦ ∑ w : ι, proj ω w) Bin(G.degree v, p) (G.bondMeasure p) := by
    refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
    have hcomp2 : (fun ω ↦ ∑ w : ι, proj ω w) = (fun z : ι → ℕ ↦ ∑ w : ι, z w) ∘ proj := rfl
    have hmeas_proj : Measurable proj := hmeas_nat.comp hmeas_inc
    rw [hcomp2, ← Measure.map_map Measurable.of_discrete hmeas_proj, hmap_nat]
    exact hsum_law.map_eq
  exact hcomp_law.congr (ae_of_all _ fun ω ↦ bondDegree_eq_sum G ω v)

/-- For any independent set `X : Finset V` in `G` (no edge of `G` has both endpoints in `X`),
the random degrees `(fun ω ↦ (G.bondOpenGraph ω).degree x.1)` for `x ∈ X` are mutually independent
under `G.bondMeasure p`. -/
theorem iIndepFun_bondDegree_of_pairwise_not_adj {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] (p : unitInterval) {X : Finset V}
    (hX : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) :
    iIndepFun (fun (x : X) (ω : G.edgeSet → Bool) ↦ (G.bondOpenGraph ω).degree x.1)
      (G.bondMeasure p) := by
  classical
  let Z : G.edgeSet → (G.edgeSet → Bool) → Bool := fun e ω ↦ ω e
  have hZ_indep : iIndepFun Z (G.bondMeasure p) := by
    rw [bondMeasure_def, bernoulliHomMeasure_def]
    exact iIndepFun_eval_bernoulliProdMeasure _
  let S : X → Set G.edgeSet := fun x ↦ {e : G.edgeSet | x.1 ∈ (e.1 : Sym2 V)}
  have hdisj : ∀ ⦃x y : X⦄, x ≠ y → Disjoint (S x) (S y) := by
    intro x y hxy
    rw [Set.disjoint_left]
    intro e hx hy
    induction he : e.1 using Sym2.ind with | _ a b =>
      have hx' : x.1 = a ∨ x.1 = b := by simpa [S, he] using hx
      have hy' : y.1 = a ∨ y.1 = b := by simpa [S, he] using hy
      have hadj : G.Adj a b := G.mem_edgeSet.mp (he ▸ e.2)
      rcases hx' with hxa | hxb <;> rcases hy' with hya | hyb
      · exact hxy (Subtype.ext (hxa.trans hya.symm))
      · rw [← hxa, ← hyb] at hadj; exact hX x.1 x.2 y.1 y.2 hadj
      · rw [← hxb, ← hya] at hadj; exact hX y.1 y.2 x.1 x.2 hadj
      · exact hxy (Subtype.ext (hxb.trans hyb.symm))
  let m : X → MeasurableSpace (G.edgeSet → Bool) :=
    fun x ↦ TauCeti.Probability.blockSigma Z (S x)
  have hm_indep : iIndep m (G.bondMeasure p) := by
    rw [iIndep_iff]
    intro s f hf
    induction s using Finset.induction with
    | empty => simp
    | @insert a t ha ih =>
      have hdisj_at : Disjoint (S a) (⋃ x ∈ t, S x) := by
        rw [Set.disjoint_iUnion₂_right]
        intro x hx
        exact hdisj (fun heq ↦ ha (heq ▸ hx))
      have hindep_at : Indep (m a) (⨆ x ∈ t, m x) (G.bondMeasure p) := by
        have hsup_eq : (⨆ x ∈ t, m x) = TauCeti.Probability.blockSigma Z (⋃ x ∈ t, S x) := by
          apply le_antisymm
          · exact iSup₂_le fun x hx ↦
              TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hx)
          · rw [TauCeti.Probability.blockSigma_le_iff]
            intro e he
            obtain ⟨x, hx, hex⟩ := Set.mem_iUnion₂.mp he
            exact Measurable.mono (TauCeti.Probability.measurable_blockSigma_of_mem hex)
              (le_iSup₂ (f := fun y (_ : y ∈ t) ↦ m y) x hx) le_rfl
        rw [hsup_eq]
        exact TauCeti.Probability.indep_blockSigma_of_disjoint hZ_indep
          (fun e ↦ measurable_pi_apply e) hdisj_at
      have hfa : MeasurableSet[m a] (f a) := hf a (Finset.mem_insert_self a t)
      have hft : MeasurableSet[⨆ x ∈ t, m x] (⋂ x ∈ t, f x) := by
        refine Finset.measurableSet_biInter t fun x hx ↦ ?_
        exact (le_iSup₂ (f := fun y (_ : y ∈ t) ↦ m y) x hx) _
          (hf x (Finset.mem_insert_of_mem hx))
      have hind := (Indep_iff (m a) (⨆ x ∈ t, m x) (G.bondMeasure p)).mp hindep_at
      rw [Finset.set_biInter_insert, Finset.prod_insert ha,
        hind (f a) (⋂ x ∈ t, f x) hfa hft,
        ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))]
  have hmeas : ∀ x : X, Measurable[m x]
      (fun ω : G.edgeSet → Bool ↦ (G.bondOpenGraph ω).degree x.1) := by
    intro x
    have hfun : (fun ω : G.edgeSet → Bool ↦ (G.bondOpenGraph ω).degree x.1) =
        fun ω ↦ ∑ w : G.neighborFinset x.1,
          if Z ⟨s(x.1, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset x.1 w.1).mp w.2)⟩ ω
          then 1 else 0 := by
      ext ω; exact bondDegree_eq_sum G ω x.1
    rw [hfun]
    refine Finset.measurable_sum Finset.univ fun w _ ↦ ?_
    have hmem : (⟨s(x.1, w.1),
        G.mem_edgeSet.mpr ((G.mem_neighborFinset x.1 w.1).mp w.2)⟩ : G.edgeSet) ∈ S x := by
      simp [S]
    exact measurable_bool_toNat.comp (TauCeti.Probability.measurable_blockSigma_of_mem hmem)
  rw [iIndepFun_iff_iIndep]
  exact iIndep_of_iIndep_of_le hm_indep fun x ↦ (hmeas x).comap_le

end BondPercolationDegrees

/-! ### 4. Hypercube Distance-Sphere Neighbor Counts (`\eqref{e:cubestructure}`) -/

section HypercubeStructure

/-- **Equation (`\eqref{e:cubestructure}`)**: in `hypercubeGraph d`, if `k ≤ d` and `v` and `w`
are at distance `k`, then `w` has exactly `d - k` neighbors at distance `k + 1` from `v`, and
(when `1 ≤ k`) exactly `k` neighbors at distance `k - 1` from `v`. -/
theorem hypercube_sphere_neighbor_card {d k : ℕ} (hk : k ≤ d) {v w : Fin d → Bool}
    (hdist : (hypercubeGraph d).dist v w = k) :
    ((hypercubeGraph d).neighborFinset w |>.filter fun u ↦
        (hypercubeGraph d).dist v u = k + 1).card = d - k ∧
      ((hypercubeGraph d).neighborFinset w |>.filter fun u ↦
        (hypercubeGraph d).dist v u + 1 = k).card = k := by
  classical
  rw [dist_hypercubeGraph] at hdist
  have hnbr : (hypercubeGraph d).neighborFinset w =
      Finset.univ.image (fun i : Fin d ↦ Function.update w i (!w i)) := by
    ext u
    rw [mem_neighborFinset, hypercubeGraph_adj_iff_exists_update_not, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, eq_comm]
  have hinj : Function.Injective (fun i : Fin d ↦ Function.update w i (!w i)) := by
    intro i j hij
    by_contra hne
    have hval := congrFun hij i
    dsimp only at hval
    rw [Function.update_self, Function.update_of_ne hne] at hval
    cases hwi : w i <;> simp [hwi] at hval
  have hstep : ∀ i : Fin d, hammingDist v (Function.update w i (!w i)) =
      if v i = w i then hammingDist v w + 1 else hammingDist v w - 1 := by
    intro i
    have heq_filter : ∀ b : Bool,
        (Finset.univ.filter fun j : Fin d ↦ v j ≠ Function.update w i b j) =
          if v i = b then (Finset.univ.filter fun j : Fin d ↦ v j ≠ w j).erase i
          else insert i (Finset.univ.filter fun j : Fin d ↦ v j ≠ w j) := by
      intro b
      split_ifs with hvb
      · ext j
        by_cases hji : j = i
        · subst hji; simp [hvb]
        · simp [Finset.mem_erase, hji]
      · ext j
        by_cases hji : j = i
        · subst hji; simp [hvb]
        · simp [Finset.mem_insert, hji]
    by_cases hvi : v i = w i
    · have hne_b : v i ≠ !w i := by cases hv : v i <;> cases hw : w i <;> simp_all
      have hnot_mem : i ∉ Finset.univ.filter (fun j : Fin d ↦ v j ≠ w j) := by simp [hvi]
      rw [hammingDist, heq_filter (!w i)]
      simp [Finset.card_insert_of_notMem hnot_mem, hammingDist, hvi]
    · have heq_b : v i = !w i := by cases hv : v i <;> cases hw : w i <;> simp_all
      have hmem : i ∈ Finset.univ.filter (fun j : Fin d ↦ v j ≠ w j) := by simp [hvi]
      rw [hammingDist, heq_filter (!w i)]
      simp [heq_b, Finset.card_erase_of_mem hmem, hammingDist]
  have hup_set : ((hypercubeGraph d).neighborFinset w |>.filter fun u ↦
      (hypercubeGraph d).dist v u = k + 1) =
      (Finset.univ.filter fun i : Fin d ↦ v i = w i).image
        (fun i ↦ Function.update w i (!w i)) := by
    rw [hnbr]
    ext u
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, dist_hypercubeGraph]
    constructor
    · rintro ⟨⟨i, rfl⟩, hdu⟩
      refine ⟨i, ?_, rfl⟩
      rw [hstep i, hdist] at hdu
      by_cases hvi : v i = w i
      · exact hvi
      · simp [hvi] at hdu
    · rintro ⟨i, hvi, rfl⟩
      refine ⟨⟨i, rfl⟩, ?_⟩
      rw [hstep i, hdist]
      simp [hvi]
  have hdown_set : ((hypercubeGraph d).neighborFinset w |>.filter fun u ↦
      (hypercubeGraph d).dist v u + 1 = k) =
      (Finset.univ.filter fun i : Fin d ↦ v i ≠ w i).image
        (fun i ↦ Function.update w i (!w i)) := by
    rw [hnbr]
    ext u
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, dist_hypercubeGraph]
    constructor
    · rintro ⟨⟨i, rfl⟩, hdu⟩
      refine ⟨i, ?_, rfl⟩
      rw [hstep i, hdist] at hdu
      by_cases hvi : v i = w i
      · simp [hvi] at hdu
        omega
      · exact hvi
    · rintro ⟨i, hvi, rfl⟩
      refine ⟨⟨i, rfl⟩, ?_⟩
      have hpos : 0 < k := by
        rw [← hdist, hammingDist]
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩⟩
      rw [hstep i, hdist]
      simp [hvi]
      omega
  have hcard_ne : (Finset.univ.filter fun i : Fin d ↦ v i ≠ w i).card = k := by
    simpa [hammingDist] using hdist
  have hcard_eq : (Finset.univ.filter fun i : Fin d ↦ v i = w i).card = d - k := by
    have hsum := Finset.card_filter_add_card_filter_not
      (fun i : Fin d ↦ v i = w i) (s := Finset.univ)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    have hnot : (Finset.univ.filter fun i : Fin d ↦ ¬ (v i = w i)) =
        Finset.univ.filter fun i : Fin d ↦ v i ≠ w i := rfl
    rw [hnot, hcard_ne] at hsum
    omega
  refine ⟨?_, ?_⟩
  · rw [hup_set, Finset.card_image_of_injective _ hinj, hcard_eq]
  · rw [hdown_set, Finset.card_image_of_injective _ hinj, hcard_ne]

end HypercubeStructure

end Papers.arxiv_2407_16458
