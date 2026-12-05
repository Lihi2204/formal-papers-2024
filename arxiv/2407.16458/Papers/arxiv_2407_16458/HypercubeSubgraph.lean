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
public import PaperLib.Probability.Percolation.GraphPercolation
public import Papers.arxiv_2407_16458.Basic
public import Papers.arxiv_2407_16458.PruningProcess

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Nearly Spanning, Nearly Regular Subgraphs of Percolated Hypercubes (`arXiv:2407.16458`)

This module completes the proof of Theorem `th: induced` of Diskin–Erde–Kang–Krivelevich
(`arXiv:2407.16458`): for every `ε > 0`, there exists `d₀` such that whenever `d ≥ d₀` and
`p ≥ (log d)^5 / d`, bond percolation on `hypercubeGraph d` at density `p` contains an induced
subgraph `H` on at least `(1 - ε) * 2^d` vertices with every degree in `[(1 - ε) dp, (1 + ε) dp]`
with high probability as `d → ∞`.

## Main declarations

* `Papers.arxiv_2407_16458.hypercubeSphere`: vertices at distance `k` from `v` in
  `hypercubeGraph d`.
* `Papers.arxiv_2407_16458.pairwise_not_adj_hypercubeSphere`: distance spheres in
  `hypercubeGraph d` are independent sets.
* `Papers.arxiv_2407_16458.card_hypercubeSphere_le_pow`: cardinality bound
  `|(hypercubeSphere d k v)| ≤ d ^ k`.
* `Papers.arxiv_2407_16458.prob_mem_pruneSet_one_le`: Chernoff tail bound for `v ∈ A_1`.
* `Papers.arxiv_2407_16458.prob_mem_pruneSet_le`: equation `\eqref{e:pvinAt}` bounding
  `P[v ∈ A_t]` for `2 ≤ t ≤ τ(d)`.
* `Papers.arxiv_2407_16458.induced_nearly_regular_hypercube`: Theorem `\ref{th: induced}`.

## Source correspondence

* `main.tex` (`arXiv:2407.16458`):
  - Theorem  (lines 86–88): `induced_nearly_regular_hypercube`.
  - Section 2.2 (lines 200–235): `\eqref{e:pvinAt}` (`prob_mem_pruneSet_one_le`,
    `prob_mem_pruneSet_le`), Markov bound on `|A|`, and union bound on `A_τ ≠ ∅`.
-/

public section

namespace Papers.arxiv_2407_16458

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal

/-! ### 1. Hypercube Distance Spheres: Independence and Cardinality -/

section HypercubeSphere

/-- The distance-`k` sphere around `v` in `hypercubeGraph d`. -/
noncomputable def hypercubeSphere (d k : ℕ) (v : Fin d → Bool) : Finset (Fin d → Bool) :=
  Finset.univ.filter fun u ↦ (hypercubeGraph d).dist v u = k

/-- Definitional expansion of `hypercubeSphere`. -/
theorem hypercubeSphere_def (d k : ℕ) (v : Fin d → Bool) :
    hypercubeSphere d k v = Finset.univ.filter fun u ↦ (hypercubeGraph d).dist v u = k := by
  rfl

/-- Membership characterization for `hypercubeSphere` in terms of `hammingDist`. -/
@[simp]
theorem mem_hypercubeSphere {d k : ℕ} {v u : Fin d → Bool} :
    u ∈ hypercubeSphere d k v ↔ hammingDist v u = k := by
  simp [hypercubeSphere_def]

/-- Membership characterization for `hypercubeSphere` in terms of graph distance. -/
theorem mem_hypercubeSphere_iff_dist {d k : ℕ} {v u : Fin d → Bool} :
    u ∈ hypercubeSphere d k v ↔ (hypercubeGraph d).dist v u = k := by
  simp [hypercubeSphere_def]

/-- `hypercubeSphere d k v` coincides with `TauCeti.hammingSphere v k`. -/
theorem hypercubeSphere_eq_hammingSphere (d k : ℕ) (v : Fin d → Bool) :
    hypercubeSphere d k v = TauCeti.hammingSphere v k := by
  ext u
  simp [mem_hypercubeSphere, TauCeti.mem_hammingSphere]

/-- Vertices in `hypercubeSphere d k v` form an independent set in `hypercubeGraph d`. -/
theorem pairwise_not_adj_hypercubeSphere (d k : ℕ) (v : Fin d → Bool) :
    ∀ x ∈ hypercubeSphere d k v, ∀ y ∈ hypercubeSphere d k v, ¬ (hypercubeGraph d).Adj x y := by
  intro x hx y hy hadj
  have hdx : hammingDist v x = k := mem_hypercubeSphere.mp hx
  have hdy : hammingDist v y = k := mem_hypercubeSphere.mp hy
  obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
  have hdiff : hammingDist v (Function.update x i (!x i)) ≠ hammingDist v x := by
    by_cases hvi : v i = x i
    · have hne_b : v i ≠ !x i := by cases hv : v i <;> cases hx' : x i <;> simp_all
      have hins : (Finset.univ.filter fun j : Fin d ↦ v j ≠ Function.update x i (!x i) j) =
          insert i (Finset.univ.filter fun j : Fin d ↦ v j ≠ x j) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [hne_b]
        · simp [Finset.mem_insert, hji]
      have hnot_mem : i ∉ Finset.univ.filter (fun j : Fin d ↦ v j ≠ x j) := by simp [hvi]
      rw [hammingDist, hins, Finset.card_insert_of_notMem hnot_mem, hammingDist]
      omega
    · have heq_b : v i = !x i := by cases hv : v i <;> cases hx' : x i <;> simp_all
      have herase : (Finset.univ.filter fun j : Fin d ↦ v j ≠ Function.update x i (!x i) j) =
          (Finset.univ.filter fun j : Fin d ↦ v j ≠ x j).erase i := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [heq_b]
        · simp [Finset.mem_erase, hji]
      have hmem : i ∈ Finset.univ.filter (fun j : Fin d ↦ v j ≠ x j) := by simp [hvi]
      have hcard := Finset.card_erase_add_one hmem
      rw [hammingDist, herase, hammingDist]
      omega
  omega

/-- Exact binomial cardinality `(hypercubeSphere d k v).card = d.choose k`. -/
theorem card_hypercubeSphere_eq_choose (d k : ℕ) (v : Fin d → Bool) :
    (hypercubeSphere d k v).card = d.choose k := by
  rw [hypercubeSphere_eq_hammingSphere, TauCeti.card_hammingSphere,
    TauCeti.hammingSphereVolume_def]
  simp

/-- Cardinality of `hypercubeSphere d k v` is at most `d ^ k`. -/
theorem card_hypercubeSphere_le_pow (d k : ℕ) (v : Fin d → Bool) :
    (hypercubeSphere d k v).card ≤ d ^ k := by
  rw [card_hypercubeSphere_eq_choose]
  exact Nat.choose_le_pow d k

end HypercubeSphere

/-! ### 2. Pruning Probability Bounds (`\eqref{e:pvinAt}`) -/

section PruningProbability

/-- Probability bound for a vertex being pruned in step `1`. -/
theorem prob_mem_pruneSet_one_le {d : ℕ} {δ : ℝ} {p : unitInterval}
    (hd : 8 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hdp : (Real.log (d : ℝ)) ^ 2 ≤ δ ^ 2 * (d : ℝ) * (p : ℝ) / 12)
    (v : Fin d → Bool) :
    ((hypercubeGraph d).bondMeasure p).real
        {ω | v ∈ pruneSet (hypercubeGraph d) d δ p ω 1} ≤
      Real.exp (-(δ ^ 2 * ((d : ℝ) * (p : ℝ)) / (4 * (Real.log (d : ℝ)) ^ 2))) := by
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 8) hd
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  have hlog_sq_pos : 0 < (Real.log (d : ℝ)) ^ 2 := sq_pos_of_pos hlog_pos
  have hdp_pos : 0 < (d : ℝ) * (p : ℝ) := by
    by_contra hle
    push Not at hle
    have hnonpos : δ ^ 2 * (d : ℝ) * (p : ℝ) / 12 ≤ 0 := by
      have hmul : δ ^ 2 * ((d : ℝ) * (p : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) hle
      linarith [mul_assoc (δ ^ 2) (d : ℝ) (p : ℝ)]
    linarith
  have hτ_pos : (0 : ℝ) < (tau d : ℝ) := by exact_mod_cast tau_pos_of_eight_le hd
  have hτ2 : (2 : ℝ) ≤ (tau d : ℝ) := by exact_mod_cast two_le_tau_of_eight_le hd
  have hτ_le : (tau d : ℝ) ≤ Real.log (d : ℝ) := tau_le_log d
  let t₁ : ℝ := deltaStep d δ 1 * ((d : ℝ) * (p : ℝ))
  have ht₁_pos : 0 < t₁ := by
    dsimp [t₁]
    rw [deltaStep_def]
    positivity
  have ht₁_le : t₁ ≤ (d : ℝ) * (p : ℝ) / 2 := by
    have hstep1 : deltaStep d δ 1 ≤ 1 / 2 := by
      rw [deltaStep_def, Nat.cast_one, one_mul, div_le_iff₀ hτ_pos]
      linarith
    dsimp [t₁]
    calc
      deltaStep d δ 1 * ((d : ℝ) * (p : ℝ)) ≤ (1 / 2) * ((d : ℝ) * (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hstep1 hdp_pos.le
      _ = (d : ℝ) * (p : ℝ) / 2 := by ring
  have hevent : {ω : (hypercubeGraph d).edgeSet → Bool |
      v ∈ pruneSet (hypercubeGraph d) d δ p ω 1} =
      (fun ω ↦ ((hypercubeGraph d).bondOpenGraph ω).degree v) ⁻¹'
        {k : ℕ | t₁ < |(k : ℝ) - (d : ℝ) * (p : ℝ)|} := by
    ext ω
    simp [mem_pruneSet_one, t₁]
  have hlaw := bondDegree_hasLaw_binomial (hypercubeGraph d) p v
  rw [degree_hypercubeGraph v] at hlaw
  have hmeas : MeasurableSet ({k : ℕ | t₁ < |(k : ℝ) - (d : ℝ) * (p : ℝ)|} : Set ℕ) :=
    (Set.to_countable _).measurableSet
  have heq_bin : ((hypercubeGraph d).bondMeasure p).real
      {ω | v ∈ pruneSet (hypercubeGraph d) d δ p ω 1} =
      Bin(d, p).real {k : ℕ | t₁ < |(k : ℝ) - (d : ℝ) * (p : ℝ)|} := by
    rw [hevent]
    exact hlaw.measureReal_eq (p := fun k : ℕ ↦ t₁ < |(k : ℝ) - (d : ℝ) * (p : ℝ)|) hmeas
  have hchern := chernoff_binomial_abs_sub_gt_le d p ht₁_pos ht₁_le
  set A : ℝ := δ ^ 2 * ((d : ℝ) * (p : ℝ)) / (Real.log (d : ℝ)) ^ 2
  have ht₁_sq : t₁ ^ 2 / (3 * ((d : ℝ) * (p : ℝ))) =
      δ ^ 2 * ((d : ℝ) * (p : ℝ)) / (3 * (tau d : ℝ) ^ 2) := by
    dsimp [t₁]
    rw [deltaStep_def, Nat.cast_one, one_mul]
    have hdp_ne : (d : ℝ) * (p : ℝ) ≠ 0 := hdp_pos.ne'
    have hτ_ne : (tau d : ℝ) ≠ 0 := hτ_pos.ne'
    field_simp [hdp_ne, hτ_ne]
  have hA_div3 : A / 3 ≤ t₁ ^ 2 / (3 * ((d : ℝ) * (p : ℝ))) := by
    rw [ht₁_sq]
    have hτ_sq : (tau d : ℝ) ^ 2 ≤ (Real.log (d : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hτ_pos.le hτ_le 2
    have hnum_nonneg : 0 ≤ δ ^ 2 * ((d : ℝ) * (p : ℝ)) := by positivity
    have hden_pos : 0 < 3 * (tau d : ℝ) ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_left hnum_nonneg hden_pos
      (by linarith : 3 * (tau d : ℝ) ^ 2 ≤ 3 * (Real.log (d : ℝ)) ^ 2)
    refine le_trans (le_of_eq ?_) hdiv
    dsimp [A]; ring
  have hA12 : 12 ≤ A := by
    dsimp [A]
    rw [le_div_iff₀ hlog_sq_pos]
    linarith [mul_assoc (δ ^ 2) (d : ℝ) (p : ℝ)]
  have hexp_two : (2 : ℝ) ≤ Real.exp (A / 12) := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact h1.trans (Real.exp_le_exp.mpr (by linarith))
  have hexp_mul : 2 * Real.exp (-t₁ ^ 2 / (3 * ((d : ℝ) * (p : ℝ)))) ≤
      Real.exp (-(A / 4)) := by
    have hexp1 : Real.exp (-t₁ ^ 2 / (3 * ((d : ℝ) * (p : ℝ)))) ≤ Real.exp (-(A / 3)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div]
      linarith
    calc
      2 * Real.exp (-t₁ ^ 2 / (3 * ((d : ℝ) * (p : ℝ))))
          ≤ 2 * Real.exp (-(A / 3)) := by linarith
      _ ≤ Real.exp (A / 12) * Real.exp (-(A / 3)) :=
          mul_le_mul_of_nonneg_right hexp_two (Real.exp_pos _).le
      _ = Real.exp (A / 12 + -(A / 3)) := (Real.exp_add _ _).symm
      _ = Real.exp (-(A / 4)) := by congr 1; ring
  have hA_eq : -(A / 4) = -(δ ^ 2 * ((d : ℝ) * (p : ℝ)) / (4 * (Real.log (d : ℝ)) ^ 2)) := by
    dsimp [A]; ring
  rw [heq_bin]
  exact hchern.trans (hA_eq ▸ hexp_mul)

/-- **Equation (`\eqref{e:pvinAt}`)**: for `8 ≤ d`, `0 < δ ≤ 1`, `2 ≤ t ≤ τ(d)`, and
sufficiently large `d * p`, the probability that a vertex `v` is pruned at step `t` is at most
`exp (-((δ * d * p / (2 * t * log d)) ^ (t - 1)))`. -/
theorem prob_mem_pruneSet_le {d t : ℕ} {δ : ℝ} {p : unitInterval}
    (hd : 8 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ht2 : 2 ≤ t) (ht_tau : t ≤ tau d)
    (hdp1 : 2 * (Real.log (d : ℝ)) ^ 2 ≤ δ * (d : ℝ) * (p : ℝ))
    (hdp2 : 12 * (Real.log (d : ℝ)) ^ 2 ≤ δ ^ 2 * (d : ℝ) * (p : ℝ))
    (hdp3 : 4 * (Real.log (d : ℝ)) ^ 4 + 8 * (Real.log (d : ℝ)) ^ 2 ≤
      δ ^ 2 * (d : ℝ) * (p : ℝ))
    (v : Fin d → Bool) :
    ((hypercubeGraph d).bondMeasure p).real
        {ω | v ∈ pruneSet (hypercubeGraph d) d δ p ω t} ≤
      Real.exp (-((δ * (d : ℝ) * (p : ℝ) / (2 * (t : ℝ) * Real.log (d : ℝ))) ^ (t - 1))) := by
  classical
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 8) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  have hlog_sq_pos : 0 < (Real.log (d : ℝ)) ^ 2 := sq_pos_of_pos hlog_pos
  set q : ℝ := (δ * (d : ℝ) * (p : ℝ) / (2 * (t : ℝ) * Real.log (d : ℝ))) ^ (t - 1)
  set r : ℕ := Nat.ceil q
  have hq_nonneg : 0 ≤ q := by
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    positivity
  rcases lt_or_ge (hypercubeSphere d (t - 1) v).card r with hlt | hle
  · have hempty : {ω : (hypercubeGraph d).edgeSet → Bool |
        v ∈ pruneSet (hypercubeGraph d) d δ p ω t} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro ω hv
      obtain ⟨X, hX_dist, _, hX_card⟩ :=
        key_lemma_hypercube hd hδ0 ht2 ht_tau hdp1 v hv
      have hX_sub : X ⊆ hypercubeSphere d (t - 1) v := fun x hx ↦
        mem_hypercubeSphere_iff_dist.mpr (hX_dist x hx)
      have hr_le_X : r ≤ X.card := Nat.ceil_le.mpr hX_card
      have hX_le_sph : X.card ≤ (hypercubeSphere d (t - 1) v).card := Finset.card_le_card hX_sub
      omega
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · let powSet : Finset (Finset (Fin d → Bool)) := (hypercubeSphere d (t - 1) v).powersetCard r
    have hcov : {ω : (hypercubeGraph d).edgeSet → Bool |
        v ∈ pruneSet (hypercubeGraph d) d δ p ω t} ⊆
        ⋃ Y ∈ powSet, {ω | ∀ x ∈ Y, x ∈ pruneSet (hypercubeGraph d) d δ p ω 1} := by
      intro ω hv
      obtain ⟨X, hX_dist, hX_prune, hX_card⟩ :=
        key_lemma_hypercube hd hδ0 ht2 ht_tau hdp1 v hv
      have hX_sub : X ⊆ hypercubeSphere d (t - 1) v := fun x hx ↦
        mem_hypercubeSphere_iff_dist.mpr (hX_dist x hx)
      have hr_le_X : r ≤ X.card := Nat.ceil_le.mpr hX_card
      obtain ⟨Y, hYX, hYcard⟩ := Finset.exists_subset_card_eq hr_le_X
      refine Set.mem_iUnion₂.mpr ⟨Y, Finset.mem_powersetCard.mpr ⟨hYX.trans hX_sub, hYcard⟩, ?_⟩
      exact fun x hx ↦ hX_prune x (hYX hx)
    have hdp_one : (Real.log (d : ℝ)) ^ 2 ≤ δ ^ 2 * (d : ℝ) * (p : ℝ) / 12 := by linarith
    set c : ℝ := δ ^ 2 * ((d : ℝ) * (p : ℝ)) / (4 * (Real.log (d : ℝ)) ^ 2)
    have hterm_le : ∀ Y ∈ powSet,
        ((hypercubeGraph d).bondMeasure p).real
            {ω | ∀ x ∈ Y, x ∈ pruneSet (hypercubeGraph d) d δ p ω 1} ≤
          Real.exp (-(r : ℝ) * c) := by
      intro Y hY
      obtain ⟨hY_sub, hY_card⟩ := Finset.mem_powersetCard.mp hY
      have hY_indep_set : ∀ x ∈ Y, ∀ y ∈ Y, ¬ (hypercubeGraph d).Adj x y := fun x hx y hy ↦
        pairwise_not_adj_hypercubeSphere d (t - 1) v x (hY_sub hx) y (hY_sub hy)
      have hY_indep := iIndepFun_bondDegree_of_pairwise_not_adj (hypercubeGraph d) p hY_indep_set
      let T : Set ℕ :=
        {k : ℕ | deltaStep d δ 1 * ((d : ℝ) * (p : ℝ)) < |(k : ℝ) - (d : ℝ) * (p : ℝ)|}
      have hT_meas : MeasurableSet T := (Set.to_countable T).measurableSet
      have hevent_eq : {ω : (hypercubeGraph d).edgeSet → Bool |
          ∀ x ∈ Y, x ∈ pruneSet (hypercubeGraph d) d δ p ω 1} =
          ⋂ x : Y, {ω | x.1 ∈ pruneSet (hypercubeGraph d) d δ p ω 1} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
      have hpre_eq : ∀ x : Y, {ω : (hypercubeGraph d).edgeSet → Bool |
          x.1 ∈ pruneSet (hypercubeGraph d) d δ p ω 1} =
          (fun ω ↦ ((hypercubeGraph d).bondOpenGraph ω).degree x.1) ⁻¹' T := by
        intro x
        ext ω
        simp [T, mem_pruneSet_one]
      have hmeas_inter : ((hypercubeGraph d).bondMeasure p)
          {ω | ∀ x ∈ Y, x ∈ pruneSet (hypercubeGraph d) d δ p ω 1} =
          ∏ x : Y, ((hypercubeGraph d).bondMeasure p)
            {ω | x.1 ∈ pruneSet (hypercubeGraph d) d δ p ω 1} := by
        rw [hevent_eq]
        exact hY_indep.meas_iInter fun x ↦ by rw [hpre_eq x]; exact ⟨T, hT_meas, rfl⟩
      have hreal_prod : ((hypercubeGraph d).bondMeasure p).real
          {ω | ∀ x ∈ Y, x ∈ pruneSet (hypercubeGraph d) d δ p ω 1} =
          ∏ x : Y, ((hypercubeGraph d).bondMeasure p).real
            {ω | x.1 ∈ pruneSet (hypercubeGraph d) d δ p ω 1} := by
        rw [measureReal_def, hmeas_inter, ENNReal.toReal_prod]
        simp only [measureReal_def]
      have hprod_le : ∏ x : Y, ((hypercubeGraph d).bondMeasure p).real
          {ω | x.1 ∈ pruneSet (hypercubeGraph d) d δ p ω 1} ≤
          (Real.exp (-c)) ^ r := by
        have hle_each : ∏ x : Y, ((hypercubeGraph d).bondMeasure p).real
            {ω | x.1 ∈ pruneSet (hypercubeGraph d) d δ p ω 1} ≤
            ∏ _x : Y, Real.exp (-c) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun x _ ↦
            prob_mem_pruneSet_one_le hd hδ0 hδ1 hdp_one x.1
        refine hle_each.trans_eq ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hY_card]
      rw [hreal_prod]
      refine hprod_le.trans_eq ?_
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hcard_powSet : (powSet.card : ℝ) ≤ Real.exp ((r : ℝ) * (Real.log (d : ℝ)) ^ 2) := by
      have hnat1 : powSet.card ≤ (hypercubeSphere d (t - 1) v).card ^ r := by
        dsimp [powSet]
        rw [Finset.card_powersetCard]
        exact Nat.choose_le_pow _ r
      have hnat2 : (hypercubeSphere d (t - 1) v).card ^ r ≤ (d ^ (t - 1)) ^ r :=
        Nat.pow_le_pow_left (card_hypercubeSphere_le_pow d (t - 1) v) r
      have hreal_nat : (powSet.card : ℝ) ≤ (((d : ℝ) ^ (t - 1)) ^ r) := by
        exact_mod_cast hnat1.trans hnat2
      have hd_exp : (d : ℝ) = Real.exp (Real.log (d : ℝ)) := (Real.exp_log hd_pos).symm
      have ht1_log : ((t - 1 : ℕ) : ℝ) ≤ Real.log (d : ℝ) := by
        have ht1_le : t - 1 ≤ tau d := le_trans (Nat.sub_le t 1) ht_tau
        exact le_trans (by exact_mod_cast ht1_le) (tau_le_log d)
      have hpow_exp : ((d : ℝ) ^ (t - 1)) ^ r =
          Real.exp ((r : ℝ) * (((t - 1 : ℕ) : ℝ) * Real.log (d : ℝ))) := by
        calc
          ((d : ℝ) ^ (t - 1)) ^ r
              = ((Real.exp (Real.log (d : ℝ))) ^ (t - 1)) ^ r := by rw [← hd_exp]
          _ = (Real.exp (((t - 1 : ℕ) : ℝ) * Real.log (d : ℝ))) ^ r := by
              rw [← Real.exp_nat_mul]
          _ = Real.exp ((r : ℝ) * (((t - 1 : ℕ) : ℝ) * Real.log (d : ℝ))) := by
              rw [← Real.exp_nat_mul]
      refine hreal_nat.trans (hpow_exp ▸ Real.exp_le_exp.mpr ?_)
      have hmul1 : ((t - 1 : ℕ) : ℝ) * Real.log (d : ℝ) ≤ (Real.log (d : ℝ)) ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right ht1_log hlog_pos.le
      exact mul_le_mul_of_nonneg_left hmul1 (Nat.cast_nonneg r)
    have hsum_le : ((hypercubeGraph d).bondMeasure p).real
        {ω | v ∈ pruneSet (hypercubeGraph d) d δ p ω t} ≤
        (powSet.card : ℝ) * Real.exp (-(r : ℝ) * c) := by
      calc
        ((hypercubeGraph d).bondMeasure p).real
            {ω | v ∈ pruneSet (hypercubeGraph d) d δ p ω t}
            ≤ ((hypercubeGraph d).bondMeasure p).real
                (⋃ Y ∈ powSet, {ω | ∀ x ∈ Y, x ∈ pruneSet (hypercubeGraph d) d δ p ω 1}) :=
              measureReal_mono hcov (measure_ne_top _ _)
        _ ≤ ∑ Y ∈ powSet, ((hypercubeGraph d).bondMeasure p).real
              {ω | ∀ x ∈ Y, x ∈ pruneSet (hypercubeGraph d) d δ p ω 1} :=
              measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _Y ∈ powSet, Real.exp (-(r : ℝ) * c) := Finset.sum_le_sum hterm_le
        _ = (powSet.card : ℝ) * Real.exp (-(r : ℝ) * c) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hc_lower : (Real.log (d : ℝ)) ^ 2 + 2 ≤ c := by
      dsimp [c]
      rw [le_div_iff₀ (by positivity)]
      have hpow4 : (Real.log (d : ℝ)) ^ 2 * (4 * (Real.log (d : ℝ)) ^ 2) =
          4 * (Real.log (d : ℝ)) ^ 4 := by ring
      linarith [mul_assoc (δ ^ 2) (d : ℝ) (p : ℝ)]
    have hr_ge_q : q ≤ (r : ℝ) := Nat.le_ceil q
    calc
      ((hypercubeGraph d).bondMeasure p).real
          {ω | v ∈ pruneSet (hypercubeGraph d) d δ p ω t}
          ≤ (powSet.card : ℝ) * Real.exp (-(r : ℝ) * c) := hsum_le
      _ ≤ Real.exp ((r : ℝ) * (Real.log (d : ℝ)) ^ 2) * Real.exp (-(r : ℝ) * c) :=
          mul_le_mul_of_nonneg_right hcard_powSet (Real.exp_pos _).le
      _ = Real.exp ((r : ℝ) * ((Real.log (d : ℝ)) ^ 2 - c)) := by
          rw [← Real.exp_add]
          congr 1; ring
      _ ≤ Real.exp (-q) := by
          apply Real.exp_le_exp.mpr
          have hdiff : (Real.log (d : ℝ)) ^ 2 - c ≤ -2 := by linarith
          have hmul : (r : ℝ) * ((Real.log (d : ℝ)) ^ 2 - c) ≤ (r : ℝ) * (-2) :=
            mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg r)
          linarith

end PruningProbability

/-! ### 3. Main Theorem: Nearly Spanning, Nearly Regular Induced Subgraph (`\ref{th: induced}`) -/

section MainTheorem

private lemma log_ge_of_ceil_exp_le {K : ℝ} {d : ℕ} (h : Nat.ceil (Real.exp K) ≤ d) :
    K ≤ Real.log (d : ℝ) := by
  have h1 : Real.exp K ≤ (d : ℝ) := (Nat.le_ceil (Real.exp K)).trans (by exact_mod_cast h)
  have hd_pos : (0 : ℝ) < (d : ℝ) := (Real.exp_pos K).trans_le h1
  exact (Real.le_log_iff_exp_le hd_pos).mpr h1

private lemma eight_le_of_log_ge_three {d : ℕ} (hlog : 3 ≤ Real.log (d : ℝ)) : 8 ≤ d := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hexp3 : (8 : ℝ) < Real.exp 3 := by
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    rw [h3]
    nlinarith [sq_nonneg (Real.exp 1)]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    by_contra hle
    push Not at hle
    have h0 : d = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg d)
    subst h0
    simp at hlog
    linarith
  have hd_gt : (8 : ℝ) < (d : ℝ) := hexp3.trans_le ((Real.le_log_iff_exp_le hd_pos).mp hlog)
  have hd_nat : 8 < d := by exact_mod_cast hd_gt
  exact hd_nat.le

private lemma log_ge_81_of_pow4 {d : ℕ} {L : ℝ} (hL3 : 3 ≤ L)
    (hL4 : L ^ 4 = Real.log (d : ℝ)) : 81 ≤ Real.log (d : ℝ) := by
  have : (81 : ℝ) = (3 : ℝ) ^ 4 := by norm_num
  rw [this, ← hL4]
  exact pow_le_pow_left₀ (by norm_num) hL3 4

private lemma dp_bounds_of_log_pow5 {d : ℕ} {δ L : ℝ} {p : unitInterval} (hL3 : 3 ≤ L)
    (hL4 : L ^ 4 = Real.log (d : ℝ)) (hδ : δ = L⁻¹)
    (hdp_ge : (Real.log (d : ℝ)) ^ 5 ≤ (d : ℝ) * (p : ℝ)) :
    L ^ 19 ≤ δ * (d : ℝ) * (p : ℝ) ∧
      2 * (Real.log (d : ℝ)) ^ 2 ≤ δ * (d : ℝ) * (p : ℝ) ∧
      12 * (Real.log (d : ℝ)) ^ 2 ≤ δ ^ 2 * (d : ℝ) * (p : ℝ) ∧
      4 * (Real.log (d : ℝ)) ^ 4 + 8 * (Real.log (d : ℝ)) ^ 2 ≤ δ ^ 2 * (d : ℝ) * (p : ℝ) := by
  have hL_pos : 0 < L := by linarith
  have hδ_pos : 0 < δ := hδ ▸ inv_pos.mpr hL_pos
  have hδL : δ * L = 1 := by rw [hδ, inv_mul_cancel₀ hL_pos.ne']
  have hL8_pos : 0 < L ^ 8 := by positivity
  have hΛ2_L8 : (Real.log (d : ℝ)) ^ 2 = L ^ 8 := by rw [← hL4]; ring
  have hΛ4_L16 : (Real.log (d : ℝ)) ^ 4 = L ^ 16 := by rw [← hL4]; ring
  have hL20 : L ^ 20 = (Real.log (d : ℝ)) ^ 5 := by rw [← hL4]; ring
  have hδ_dp : L ^ 19 ≤ δ * (d : ℝ) * (p : ℝ) := by
    calc
      L ^ 19 = δ * L ^ 20 := by
        calc
          L ^ 19 = 1 * L ^ 19 := (one_mul _).symm
          _ = (δ * L) * L ^ 19 := by rw [hδL]
          _ = δ * L ^ 20 := by ring
      _ = δ * (Real.log (d : ℝ)) ^ 5 := by rw [hL20]
      _ ≤ δ * ((d : ℝ) * (p : ℝ)) := mul_le_mul_of_nonneg_left hdp_ge hδ_pos.le
      _ = δ * (d : ℝ) * (p : ℝ) := by ring
  have hδ2_dp : L ^ 18 ≤ δ ^ 2 * (d : ℝ) * (p : ℝ) := by
    calc
      L ^ 18 = δ ^ 2 * L ^ 20 := by
        calc
          L ^ 18 = 1 ^ 2 * L ^ 18 := by ring
          _ = (δ * L) ^ 2 * L ^ 18 := by rw [hδL]
          _ = δ ^ 2 * L ^ 20 := by ring
      _ = δ ^ 2 * (Real.log (d : ℝ)) ^ 5 := by rw [hL20]
      _ ≤ δ ^ 2 * ((d : ℝ) * (p : ℝ)) := mul_le_mul_of_nonneg_left hdp_ge (sq_nonneg δ)
      _ = δ ^ 2 * (d : ℝ) * (p : ℝ) := by ring
  have hdp1 : 2 * (Real.log (d : ℝ)) ^ 2 ≤ δ * (d : ℝ) * (p : ℝ) := by
    have hL11 : 2 ≤ L ^ 11 :=
      (by norm_num : (2 : ℝ) ≤ (3 : ℝ) ^ 11).trans (pow_le_pow_left₀ (by norm_num) hL3 11)
    calc
      2 * (Real.log (d : ℝ)) ^ 2 = 2 * L ^ 8 := by rw [hΛ2_L8]
      _ ≤ L ^ 11 * L ^ 8 := mul_le_mul_of_nonneg_right hL11 hL8_pos.le
      _ = L ^ 19 := by ring
      _ ≤ δ * (d : ℝ) * (p : ℝ) := hδ_dp
  have hdp2 : 12 * (Real.log (d : ℝ)) ^ 2 ≤ δ ^ 2 * (d : ℝ) * (p : ℝ) := by
    have hL10 : 12 ≤ L ^ 10 :=
      (by norm_num : (12 : ℝ) ≤ (3 : ℝ) ^ 10).trans (pow_le_pow_left₀ (by norm_num) hL3 10)
    calc
      12 * (Real.log (d : ℝ)) ^ 2 = 12 * L ^ 8 := by rw [hΛ2_L8]
      _ ≤ L ^ 10 * L ^ 8 := mul_le_mul_of_nonneg_right hL10 hL8_pos.le
      _ = L ^ 18 := by ring
      _ ≤ δ ^ 2 * (d : ℝ) * (p : ℝ) := hδ2_dp
  have hdp3 : 4 * (Real.log (d : ℝ)) ^ 4 + 8 * (Real.log (d : ℝ)) ^ 2 ≤
      δ ^ 2 * (d : ℝ) * (p : ℝ) := by
    have h8_le : 8 * (Real.log (d : ℝ)) ^ 2 ≤ (Real.log (d : ℝ)) ^ 4 := by
      have h8_L8 : 8 ≤ L ^ 8 :=
        (by norm_num : (8 : ℝ) ≤ (3 : ℝ) ^ 8).trans (pow_le_pow_left₀ (by norm_num) hL3 8)
      calc
        8 * (Real.log (d : ℝ)) ^ 2 = 8 * L ^ 8 := by rw [hΛ2_L8]
        _ ≤ L ^ 8 * L ^ 8 := mul_le_mul_of_nonneg_right h8_L8 hL8_pos.le
        _ = (Real.log (d : ℝ)) ^ 4 := by rw [hΛ4_L16]; ring
    have h5_le : 5 * (Real.log (d : ℝ)) ^ 4 ≤ L ^ 18 := by
      have hL2_ge : 5 ≤ L ^ 2 := by nlinarith
      calc
        5 * (Real.log (d : ℝ)) ^ 4 = 5 * L ^ 16 := by rw [hΛ4_L16]
        _ ≤ L ^ 2 * L ^ 16 := mul_le_mul_of_nonneg_right hL2_ge (by positivity)
        _ = L ^ 18 := by ring
    linarith [hδ2_dp]
  exact ⟨hδ_dp, hdp1, hdp2, hdp3⟩

private lemma prob_pruneSet_step_le {d t : ℕ} {δ L : ℝ} {p : unitInterval}
    (hd8 : 8 ≤ d) (hL3 : 3 ≤ L) (hL4 : L ^ 4 = Real.log (d : ℝ)) (hδ : δ = L⁻¹)
    (hdp_ge : (Real.log (d : ℝ)) ^ 5 ≤ (d : ℝ) * (p : ℝ))
    (ht1 : 1 ≤ t) (ht_tau : t ≤ tau d) (v : Fin d → Bool) :
    ((hypercubeGraph d).bondMeasure p).real
        {ω | v ∈ pruneSet (hypercubeGraph d) d δ p ω t} ≤
      Real.exp (-(Real.log (d : ℝ)) ^ 2) := by
  have hL_pos : 0 < L := by linarith
  have hδ_pos : 0 < δ := hδ ▸ inv_pos.mpr hL_pos
  have hδ_le_one : δ ≤ 1 := by
    rw [hδ]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hlog_ge81 : 81 ≤ Real.log (d : ℝ) := log_ge_81_of_pow4 hL3 hL4
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
  have hτ_le : (tau d : ℝ) ≤ Real.log (d : ℝ) := tau_le_log d
  have hΛ4_L16 : (Real.log (d : ℝ)) ^ 4 = L ^ 16 := by rw [← hL4]; ring
  obtain ⟨hδ_dp, hdp1, hdp2, hdp3⟩ := dp_bounds_of_log_pow5 hL3 hL4 hδ hdp_ge
  rcases eq_or_lt_of_le ht1 with rfl | ht2
  · have hdp_one : (Real.log (d : ℝ)) ^ 2 ≤ δ ^ 2 * (d : ℝ) * (p : ℝ) / 12 := by linarith
    have hprob1 := prob_mem_pruneSet_one_le hd8 hδ_pos hδ_le_one hdp_one v
    have hexp_le : (Real.log (d : ℝ)) ^ 2 ≤
        δ ^ 2 * ((d : ℝ) * (p : ℝ)) / (4 * (Real.log (d : ℝ)) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul4 : (Real.log (d : ℝ)) ^ 2 * (4 * (Real.log (d : ℝ)) ^ 2) =
          4 * (Real.log (d : ℝ)) ^ 4 := by ring
      linarith [mul_assoc (δ ^ 2) (d : ℝ) (p : ℝ), sq_nonneg (Real.log (d : ℝ))]
    refine hprob1.trans (Real.exp_le_exp.mpr ?_)
    linarith
  · have hprob_t := prob_mem_pruneSet_le hd8 hδ_pos hδ_le_one ht2 ht_tau hdp1 hdp2 hdp3 v
    have hbase_le : (Real.log (d : ℝ)) ^ 2 ≤
        δ * (d : ℝ) * (p : ℝ) / (2 * (t : ℝ) * Real.log (d : ℝ)) := by
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
      have hden_pos : 0 < 2 * (t : ℝ) * Real.log (d : ℝ) := by positivity
      rw [le_div_iff₀ hden_pos]
      have ht_le_Λ : (t : ℝ) ≤ Real.log (d : ℝ) := le_trans (by exact_mod_cast ht_tau) hτ_le
      have hmul_den : (Real.log (d : ℝ)) ^ 2 * (2 * (t : ℝ) * Real.log (d : ℝ)) ≤
          2 * (Real.log (d : ℝ)) ^ 4 := by
        have : 2 * (t : ℝ) * Real.log (d : ℝ) ≤ 2 * (Real.log (d : ℝ)) ^ 2 := by
          rw [sq]
          nlinarith
        calc
          (Real.log (d : ℝ)) ^ 2 * (2 * (t : ℝ) * Real.log (d : ℝ))
              ≤ (Real.log (d : ℝ)) ^ 2 * (2 * (Real.log (d : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left this (sq_nonneg _)
          _ = 2 * (Real.log (d : ℝ)) ^ 4 := by ring
      have h2Λ4 : 2 * (Real.log (d : ℝ)) ^ 4 ≤ δ * (d : ℝ) * (p : ℝ) := by
        have hL3' : 2 ≤ L ^ 3 :=
          (by norm_num : (2 : ℝ) ≤ (3 : ℝ) ^ 3).trans (pow_le_pow_left₀ (by norm_num) hL3 3)
        calc
          2 * (Real.log (d : ℝ)) ^ 4 = 2 * L ^ 16 := by rw [hΛ4_L16]
          _ ≤ L ^ 3 * L ^ 16 := mul_le_mul_of_nonneg_right hL3' (by positivity)
          _ = L ^ 19 := by ring
          _ ≤ δ * (d : ℝ) * (p : ℝ) := hδ_dp
      exact hmul_den.trans h2Λ4
    have hΛ2_ge1 : 1 ≤ (Real.log (d : ℝ)) ^ 2 := by nlinarith
    have hpow_ge : (Real.log (d : ℝ)) ^ 2 ≤
        (δ * (d : ℝ) * (p : ℝ) / (2 * (t : ℝ) * Real.log (d : ℝ))) ^ (t - 1) := by
      have h1 : (Real.log (d : ℝ)) ^ 2 ≤ ((Real.log (d : ℝ)) ^ 2) ^ (t - 1) :=
        le_self_pow₀ hΛ2_ge1 (by omega)
      have h2 : ((Real.log (d : ℝ)) ^ 2) ^ (t - 1) ≤
          (δ * (d : ℝ) * (p : ℝ) / (2 * (t : ℝ) * Real.log (d : ℝ))) ^ (t - 1) :=
        pow_le_pow_left₀ (by positivity) hbase_le (t - 1)
      exact h1.trans h2
    refine hprob_t.trans (Real.exp_le_exp.mpr ?_)
    linarith

private lemma integral_card_totalPruned_le {d : ℕ} {δ L : ℝ} {p : unitInterval}
    (hd8 : 8 ≤ d) (hL3 : 3 ≤ L) (hL4 : L ^ 4 = Real.log (d : ℝ)) (hδ : δ = L⁻¹)
    (hdp_ge : (Real.log (d : ℝ)) ^ 5 ≤ (d : ℝ) * (p : ℝ)) :
    ∫ ω, ((totalPruned (hypercubeGraph d) d δ p ω).card : ℝ)
        ∂((hypercubeGraph d).bondMeasure p) ≤
      (2 : ℝ) ^ d / Real.log (d : ℝ) := by
  classical
  have hlog_ge81 : 81 ≤ Real.log (d : ℝ) := log_ge_81_of_pow4 hL3 hL4
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
  have hτ_le : (tau d : ℝ) ≤ Real.log (d : ℝ) := tau_le_log d
  let μ := (hypercubeGraph d).bondMeasure p
  let sizeFn : ((hypercubeGraph d).edgeSet → Bool) → ℝ :=
    fun ω ↦ ((totalPruned (hypercubeGraph d) d δ p ω).card : ℝ)
  have hsize_le : ∀ ω : (hypercubeGraph d).edgeSet → Bool,
      sizeFn ω ≤ ∑ v : Fin d → Bool, ∑ t ∈ Finset.Icc 1 (tau d),
        if v ∈ pruneSet (hypercubeGraph d) d δ p ω t then (1 : ℝ) else 0 := by
    intro ω
    have hcard_sum : sizeFn ω = ∑ _v ∈ totalPruned (hypercubeGraph d) d δ p ω, (1 : ℝ) := by
      dsimp [sizeFn]
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      simp only [Nat.cast_one]
    rw [hcard_sum]
    calc
      ∑ _v ∈ totalPruned (hypercubeGraph d) d δ p ω, (1 : ℝ)
          ≤ ∑ v ∈ totalPruned (hypercubeGraph d) d δ p ω,
              ∑ i ∈ Finset.Icc 1 (tau d),
                if v ∈ pruneSet (hypercubeGraph d) d δ p ω i then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        obtain ⟨t, ht, hvt⟩ := (mem_totalPruned (hypercubeGraph d) d δ p ω).mp hv
        have hsingle : (if v ∈ pruneSet (hypercubeGraph d) d δ p ω t then (1 : ℝ) else 0) ≤
            ∑ i ∈ Finset.Icc 1 (tau d),
              if v ∈ pruneSet (hypercubeGraph d) d δ p ω i then (1 : ℝ) else 0 :=
          Finset.single_le_sum
            (f := fun i ↦ if v ∈ pruneSet (hypercubeGraph d) d δ p ω i then (1 : ℝ) else 0)
            (fun _ _ ↦ by split_ifs <;> norm_num) ht
        have ht1 : (1 : ℝ) ≤ if v ∈ pruneSet (hypercubeGraph d) d δ p ω t then (1 : ℝ) else 0 := by
          simp [hvt]
        exact ht1.trans hsingle
      _ ≤ ∑ v : Fin d → Bool, ∑ i ∈ Finset.Icc 1 (tau d),
            if v ∈ pruneSet (hypercubeGraph d) d δ p ω i then (1 : ℝ) else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hint_sum : ∫ ω, (∑ v : Fin d → Bool, ∑ t ∈ Finset.Icc 1 (tau d),
      if v ∈ pruneSet (hypercubeGraph d) d δ p ω t then (1 : ℝ) else 0) ∂μ =
      ∑ v : Fin d → Bool, ∑ t ∈ Finset.Icc 1 (tau d),
        μ.real {ω | v ∈ pruneSet (hypercubeGraph d) d δ p ω t} := by
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [integral_finsetSum (Finset.Icc 1 (tau d)) fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hm : MeasurableSet {ω : (hypercubeGraph d).edgeSet → Bool |
        v ∈ pruneSet (hypercubeGraph d) d δ p ω t} := by
      rw [MeasurableSet, measurableSpace_pi_bool_eq_top]
      trivial
    have hind : (fun ω : (hypercubeGraph d).edgeSet → Bool ↦
        if v ∈ pruneSet (hypercubeGraph d) d δ p ω t then (1 : ℝ) else 0) =
        {ω : (hypercubeGraph d).edgeSet → Bool |
          v ∈ pruneSet (hypercubeGraph d) d δ p ω t}.indicator 1 := by
      ext ω; simp [Set.indicator]
    rw [hind, integral_indicator_one hm]
  have h1 := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite hsize_le
  have h2 : ∑ v : Fin d → Bool, ∑ t ∈ Finset.Icc 1 (tau d),
      μ.real {ω | v ∈ pruneSet (hypercubeGraph d) d δ p ω t} ≤
      (2 : ℝ) ^ d * Real.log (d : ℝ) * Real.exp (-(Real.log (d : ℝ)) ^ 2) := by
    have hterm : ∑ v : Fin d → Bool, ∑ t ∈ Finset.Icc 1 (tau d),
        μ.real {ω | v ∈ pruneSet (hypercubeGraph d) d δ p ω t} ≤
        ∑ _v : Fin d → Bool, ∑ _t ∈ Finset.Icc 1 (tau d),
          Real.exp (-(Real.log (d : ℝ)) ^ 2) := by
      refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun t ht ↦ ?_
      have ht_mem := Finset.mem_Icc.mp ht
      exact prob_pruneSet_step_le hd8 hL3 hL4 hδ hdp_ge ht_mem.1 ht_mem.2 v
    have hcard_v : (Fintype.card (Fin d → Bool) : ℝ) = (2 : ℝ) ^ d := by
      simp [Fintype.card_pi]
    have hcard_t : ((Finset.Icc 1 (tau d)).card : ℝ) = (tau d : ℝ) := by
      rw [Nat.card_Icc]
      simp
    have hconst : ∑ _v : Fin d → Bool, ∑ _t ∈ Finset.Icc 1 (tau d),
        Real.exp (-(Real.log (d : ℝ)) ^ 2) =
        (2 : ℝ) ^ d * (tau d : ℝ) * Real.exp (-(Real.log (d : ℝ)) ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_v, hcard_t]
      ring
    have hle_log : (2 : ℝ) ^ d * (tau d : ℝ) * Real.exp (-(Real.log (d : ℝ)) ^ 2) ≤
        (2 : ℝ) ^ d * Real.log (d : ℝ) * Real.exp (-(Real.log (d : ℝ)) ^ 2) := by
      have hnonneg : 0 ≤ (2 : ℝ) ^ d * Real.exp (-(Real.log (d : ℝ)) ^ 2) := by positivity
      nlinarith [hτ_le]
    exact hterm.trans (hconst ▸ hle_log)
  have hexp_inv : Real.log (d : ℝ) * Real.exp (-(Real.log (d : ℝ)) ^ 2) ≤
      1 / Real.log (d : ℝ) := by
    have hadd := Real.add_one_le_exp ((Real.log (d : ℝ)) ^ 2)
    have hexp_ge : (Real.log (d : ℝ)) ^ 2 ≤ Real.exp ((Real.log (d : ℝ)) ^ 2) := by linarith
    have hinv : Real.exp (-(Real.log (d : ℝ)) ^ 2) ≤ 1 / (Real.log (d : ℝ)) ^ 2 := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (sq_pos_of_pos hlog_pos)]
      exact hexp_ge
    calc
      Real.log (d : ℝ) * Real.exp (-(Real.log (d : ℝ)) ^ 2)
          ≤ Real.log (d : ℝ) * (1 / (Real.log (d : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hinv hlog_pos.le
      _ = 1 / Real.log (d : ℝ) := by
        rw [one_div, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hlog_pos.ne', one_mul, one_div]
  calc
    ∫ ω, sizeFn ω ∂μ
        ≤ (2 : ℝ) ^ d * Real.log (d : ℝ) * Real.exp (-(Real.log (d : ℝ)) ^ 2) :=
      h1.trans (hint_sum ▸ h2)
    _ = (2 : ℝ) ^ d * (Real.log (d : ℝ) * Real.exp (-(Real.log (d : ℝ)) ^ 2)) := by ring
    _ ≤ (2 : ℝ) ^ d * (1 / Real.log (d : ℝ)) := mul_le_mul_of_nonneg_left hexp_inv (by positivity)
    _ = (2 : ℝ) ^ d / Real.log (d : ℝ) := by ring

private lemma prob_pruneSet_tau_ne_empty_le {d : ℕ} {δ L η : ℝ} {p : unitInterval}
    (hd8 : 8 ≤ d) (hL3 : 3 ≤ L) (hL4 : L ^ 4 = Real.log (d : ℝ)) (hδ : δ = L⁻¹)
    (hdp_ge : (Real.log (d : ℝ)) ^ 5 ≤ (d : ℝ) * (p : ℝ))
    (hη : 0 < η) (hd_eta : 2 / η ≤ (d : ℝ)) :
    ((hypercubeGraph d).bondMeasure p).real
        {ω | pruneSet (hypercubeGraph d) d δ p ω (tau d) ≠ ∅} ≤
      η / 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 8) hd8
  have hL_pos : 0 < L := by linarith
  have hδ_pos : 0 < δ := hδ ▸ inv_pos.mpr hL_pos
  have hδ_le_one : δ ≤ 1 := by
    rw [hδ]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hlog_ge81 : 81 ≤ Real.log (d : ℝ) := log_ge_81_of_pow4 hL3 hL4
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
  have hτ2 : 2 ≤ tau d := two_le_tau_of_eight_le hd8
  have hτ_le : (tau d : ℝ) ≤ Real.log (d : ℝ) := tau_le_log d
  have hL8_pos : 0 < L ^ 8 := by positivity
  have hΛ2_L8 : (Real.log (d : ℝ)) ^ 2 = L ^ 8 := by rw [← hL4]; ring
  obtain ⟨hδ_dp, hdp1, hdp2, hdp3⟩ := dp_bounds_of_log_pow5 hL3 hL4 hδ hdp_ge
  have hcov_empty : {ω : (hypercubeGraph d).edgeSet → Bool |
      pruneSet (hypercubeGraph d) d δ p ω (tau d) ≠ ∅} ⊆
      ⋃ v : Fin d → Bool, {ω | v ∈ pruneSet (hypercubeGraph d) d δ p ω (tau d)} := by
    intro ω hω
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hω
    exact Set.mem_iUnion.mpr ⟨v, hv⟩
  have htau_prob : ∀ v : Fin d → Bool,
      ((hypercubeGraph d).bondMeasure p).real
          {ω | v ∈ pruneSet (hypercubeGraph d) d δ p ω (tau d)} ≤
        Real.exp (-(2 * (d : ℝ))) := by
    intro v
    have hpt := prob_mem_pruneSet_le hd8 hδ_pos hδ_le_one hτ2 le_rfl hdp1 hdp2 hdp3 v
    set a : ℝ := δ * (d : ℝ) * (p : ℝ) / (2 * (tau d : ℝ) * Real.log (d : ℝ))
    have hexp4_lt : Real.exp 4 < 81 := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      rw [h4]
      have hpow : (Real.exp 1) ^ 4 < (3 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide : 4 ≠ 0)
      linarith [show (3 : ℝ) ^ 4 = 81 by norm_num]
    have ha_ge : Real.exp 4 ≤ a := by
      have hden : 2 * (tau d : ℝ) * Real.log (d : ℝ) ≤ 2 * (Real.log (d : ℝ)) ^ 2 := by
        rw [sq]
        nlinarith [hτ_le]
      have hnum : 2 * 81 * (Real.log (d : ℝ)) ^ 2 ≤ L ^ 19 := by
        have h162 : 162 ≤ L ^ 11 :=
          (by norm_num : (162 : ℝ) ≤ (3 : ℝ) ^ 11).trans
            (pow_le_pow_left₀ (by norm_num) hL3 11)
        calc
          2 * 81 * (Real.log (d : ℝ)) ^ 2 = 162 * L ^ 8 := by rw [hΛ2_L8]; ring
          _ ≤ L ^ 11 * L ^ 8 := mul_le_mul_of_nonneg_right h162 hL8_pos.le
          _ = L ^ 19 := by ring
      have ha_num : 81 * (2 * (tau d : ℝ) * Real.log (d : ℝ)) ≤ δ * (d : ℝ) * (p : ℝ) := by
        calc
          81 * (2 * (tau d : ℝ) * Real.log (d : ℝ)) ≤ 81 * (2 * (Real.log (d : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hden (by norm_num)
          _ = 2 * 81 * (Real.log (d : ℝ)) ^ 2 := by ring
          _ ≤ L ^ 19 := hnum
          _ ≤ δ * (d : ℝ) * (p : ℝ) := hδ_dp
      have h81_le_a : 81 ≤ a := (le_div_iff₀ (by positivity)).mpr ha_num
      exact hexp4_lt.le.trans h81_le_a
    have hτ_sub_ge : Real.log (d : ℝ) / 2 ≤ ((tau d - 1 : ℕ) : ℝ) := by
      have h1 : Real.log (d : ℝ) < (tau d : ℝ) + 1 := log_lt_tau_add_one d
      have hcast : ((tau d - 1 : ℕ) : ℝ) = (tau d : ℝ) - 1 := by
        rw [Nat.cast_sub (le_trans (by decide : 1 ≤ 2) hτ2), Nat.cast_one]
      linarith
    have hpow_ge : 2 * (d : ℝ) ≤ a ^ (tau d - 1) := by
      have h2d_le_d2 : 2 * (d : ℝ) ≤ (d : ℝ) ^ 2 := by
        have hd_real : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd8
        nlinarith
      have hd2_exp : (d : ℝ) ^ 2 = Real.exp (2 * Real.log (d : ℝ)) := by
        calc
          (d : ℝ) ^ 2 = (Real.exp (Real.log (d : ℝ))) ^ 2 := by rw [Real.exp_log hd_pos]
          _ = Real.exp (2 * Real.log (d : ℝ)) := by
              rw [show (2 : ℝ) * Real.log (d : ℝ) = (2 : ℕ) * Real.log (d : ℝ) by norm_num,
                Real.exp_nat_mul]
      have hexp_le : Real.exp (2 * Real.log (d : ℝ)) ≤ (Real.exp 4) ^ (tau d - 1) := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        linarith
      have hpow_mono : (Real.exp 4) ^ (tau d - 1) ≤ a ^ (tau d - 1) :=
        pow_le_pow_left₀ (Real.exp_pos 4).le ha_ge (tau d - 1)
      exact h2d_le_d2.trans (hd2_exp ▸ hexp_le.trans hpow_mono)
    exact hpt.trans (Real.exp_le_exp.mpr (by linarith))
  have hsum : ((hypercubeGraph d).bondMeasure p).real
      {ω | pruneSet (hypercubeGraph d) d δ p ω (tau d) ≠ ∅} ≤
      ((2 : ℝ) * Real.exp (-2)) ^ d := by
    have h1 : ((hypercubeGraph d).bondMeasure p).real
        {ω | pruneSet (hypercubeGraph d) d δ p ω (tau d) ≠ ∅} ≤
        ∑ v : Fin d → Bool, ((hypercubeGraph d).bondMeasure p).real
          {ω | v ∈ pruneSet (hypercubeGraph d) d δ p ω (tau d)} :=
      (measureReal_mono hcov_empty (measure_ne_top _ _)).trans (measureReal_iUnion_fintype_le _)
    have h2 : ∑ v : Fin d → Bool, ((hypercubeGraph d).bondMeasure p).real
        {ω | v ∈ pruneSet (hypercubeGraph d) d δ p ω (tau d)} ≤
        (2 : ℝ) ^ d * Real.exp (-(2 * (d : ℝ))) := by
      have hle := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ htau_prob v
      refine hle.trans_eq ?_
      have hcard_v : (Fintype.card (Fin d → Bool) : ℝ) = (2 : ℝ) ^ d := by
        simp [Fintype.card_pi]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_v]
    have h3 : Real.exp (-(2 * (d : ℝ))) = (Real.exp (-2)) ^ d := by
      rw [← Real.exp_nat_mul]
      congr 1; ring
    have h4 : (2 : ℝ) ^ d * (Real.exp (-2)) ^ d = ((2 : ℝ) * Real.exp (-2)) ^ d :=
      (mul_pow _ _ d).symm
    exact h1.trans (h2.trans (h3 ▸ h4.le))
  have hbase : (2 : ℝ) * Real.exp (-2) ≤ 1 / 2 := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      rw [h2]
      nlinarith
    rw [Real.exp_neg]
    have hexp2_pos : 0 < Real.exp 2 := Real.exp_pos 2
    rw [← div_eq_mul_inv, div_le_div_iff₀ hexp2_pos (by norm_num)]
    linarith
  have hpow_half : ((2 : ℝ) * Real.exp (-2)) ^ d ≤ (1 / 2 : ℝ) ^ d :=
    pow_le_pow_left₀ (by positivity) hbase d
  have hhalf_eta : (1 / 2 : ℝ) ^ d ≤ η / 2 := by
    have hd_pow : (d : ℝ) ≤ (2 : ℝ) ^ d := by
      exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
    have h2d_eta : 2 / η ≤ (2 : ℝ) ^ d := hd_eta.trans hd_pow
    rw [one_div, inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 2 ≤ η * (2 : ℝ) ^ d := (div_le_iff₀' hη).mp h2d_eta
    linarith
  exact hsum.trans (hpow_half.trans hhalf_eta)

/-- **Theorem**: for every `ε > 0`, there exists `d₀ : ℕ` such that
whenever `d ≥ d₀` is sufficiently large and `p ≥ (log d)^5 / d`, with high probability as
`d → ∞` the percolated hypercube `(hypercubeGraph d).bondOpenGraph ω` contains an induced subgraph
`S` with `|S| ≥ (1 - ε) * 2^d` and every degree `d_H(v) = (1 ± ε) * d * p`. -/
theorem induced_nearly_regular_hypercube {ε : ℝ} (hε : 0 < ε) :
    ∃ d₀ : ℕ, ∀ η : ℝ, 0 < η →
      ∃ d₁ : ℕ, d₀ ≤ d₁ ∧
        ∀ (d : ℕ) (p : unitInterval),
          d₁ ≤ d →
          (Real.log (d : ℝ)) ^ 5 / (d : ℝ) ≤ (p : ℝ) →
          1 - η ≤ ((hypercubeGraph d).bondMeasure p).real
            {ω : (hypercubeGraph d).edgeSet → Bool |
              ∃ S : Finset (Fin d → Bool),
                (1 - ε) * ((2 : ℝ) ^ d) ≤ (S.card : ℝ) ∧
                ∀ v : S,
                  |1 - ((((hypercubeGraph d).bondOpenGraph ω).induce (S : Set _)).degree v :
                    ℝ) / ((d : ℝ) * (p : ℝ))| ≤ ε} := by
  classical
  set ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le_one : ε₀ ≤ 1 := min_le_right ε 1
  have hε₀_le_ε : ε₀ ≤ ε := min_le_left ε 1
  set K₀ : ℝ := max 81 (ε₀⁻¹ ^ 4)
  set d₀ : ℕ := Nat.ceil (Real.exp K₀)
  refine ⟨d₀, fun η hη ↦ ?_⟩
  set K₁ : ℝ := max K₀ (2 / (ε * η))
  set d₁ : ℕ := max d₀ (max (Nat.ceil (Real.exp K₁)) (Nat.ceil (2 / η)))
  refine ⟨d₁, le_max_left _ _, fun d p hd₁ hp_low ↦ ?_⟩
  have hd_ceil_exp : Nat.ceil (Real.exp K₁) ≤ d :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hd₁)
  have hd_ceil_eta : Nat.ceil (2 / η) ≤ d :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hd₁)
  have hlog_ge_K₁ : K₁ ≤ Real.log (d : ℝ) := log_ge_of_ceil_exp_le hd_ceil_exp
  have hlog_ge_81 : 81 ≤ Real.log (d : ℝ) :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hlog_ge_K₁)
  have hlog_ge_eps : ε₀⁻¹ ^ 4 ≤ Real.log (d : ℝ) :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hlog_ge_K₁)
  have hlog_ge_eta : 2 / (ε * η) ≤ Real.log (d : ℝ) := (le_max_right _ _).trans hlog_ge_K₁
  have hd_eta : 2 / η ≤ (d : ℝ) := (Nat.le_ceil (2 / η)).trans (by exact_mod_cast hd_ceil_eta)
  have hd8 : 8 ≤ d := eight_le_of_log_ge_three (by linarith)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 8) hd8
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
  have hτ2 : 2 ≤ tau d := two_le_tau_of_eight_le hd8
  set L : ℝ := Real.sqrt (Real.sqrt (Real.log (d : ℝ)))
  have hL4 : L ^ 4 = Real.log (d : ℝ) := by
    have hL_sq : L ^ 2 = Real.sqrt (Real.log (d : ℝ)) :=
      Real.sq_sqrt (Real.sqrt_nonneg (Real.log (d : ℝ)))
    calc
      L ^ 4 = (L ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (Real.log (d : ℝ))) ^ 2 := by rw [hL_sq]
      _ = Real.log (d : ℝ) := Real.sq_sqrt hlog_pos.le
  have hL3 : 3 ≤ L := by
    have hpow : (3 : ℝ) ^ 4 ≤ L ^ 4 := by linarith
    by_contra hlt
    push Not at hlt
    have hpow_lt : L ^ 4 < (3 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by decide : 4 ≠ 0)
    linarith
  have hL_pos : 0 < L := by linarith
  set δ : ℝ := L⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr hL_pos
  have hδ_le_ε₀ : δ ≤ ε₀ := by
    have hinv_le : ε₀⁻¹ ≤ L := by
      have hpow : (ε₀⁻¹) ^ 4 ≤ L ^ 4 := by linarith
      by_contra hlt
      push Not at hlt
      have hpow_lt : L ^ 4 < (ε₀⁻¹) ^ 4 :=
        pow_lt_pow_left₀ hlt hL_pos.le (by decide : 4 ≠ 0)
      linarith
    calc
      δ = L⁻¹ := rfl
      _ ≤ (ε₀⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hε₀_pos) hinv_le
      _ = ε₀ := inv_inv ε₀
  have hδ_le_one : δ ≤ 1 := hδ_le_ε₀.trans hε₀_le_one
  have hδ_le_ε : δ ≤ ε := hδ_le_ε₀.trans hε₀_le_ε
  have hdp_ge : (Real.log (d : ℝ)) ^ 5 ≤ (d : ℝ) * (p : ℝ) := by
    have hmul := (div_le_iff₀ hd_pos).mp hp_low
    linarith
  have hdp_pos : 0 < (d : ℝ) * (p : ℝ) := lt_of_lt_of_le (by positivity) hdp_ge
  let μ := (hypercubeGraph d).bondMeasure p
  let sizeFn : ((hypercubeGraph d).edgeSet → Bool) → ℝ :=
    fun ω ↦ ((totalPruned (hypercubeGraph d) d δ p ω).card : ℝ)
  let BadSize : Set ((hypercubeGraph d).edgeSet → Bool) :=
    {ω | ε * ((2 : ℝ) ^ d) < sizeFn ω}
  have hBadSize : μ.real BadSize ≤ η / 2 := by
    have hint_le := integral_card_totalPruned_le hd8 hL3 hL4 rfl hdp_ge
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall (p := fun ω ↦ 0 ≤ sizeFn ω) fun _ ↦ Nat.cast_nonneg _)
      (Integrable.of_finite (μ := μ)) (ε * ((2 : ℝ) ^ d))
    have hsub : BadSize ⊆ {ω | ε * ((2 : ℝ) ^ d) ≤ sizeFn ω} :=
      fun _ hω ↦ le_of_lt (Set.mem_ofPred_eq.mp hω)
    have h1 : (ε * ((2 : ℝ) ^ d)) * μ.real BadSize ≤ (2 : ℝ) ^ d / Real.log (d : ℝ) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _))
        (by positivity)).trans (hmarkov.trans hint_le)
    have hpos_coef : 0 < ε * ((2 : ℝ) ^ d) := by positivity
    have h2 : μ.real BadSize ≤ 1 / (ε * Real.log (d : ℝ)) := by
      have hdiv := (le_div_iff₀' hpos_coef).mpr h1
      refine hdiv.trans_eq ?_
      rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
      ring
    have h3 : 1 / (ε * Real.log (d : ℝ)) ≤ η / 2 := by
      have hmul : 2 ≤ ε * η * Real.log (d : ℝ) := by
        have hden : 0 < ε * η := by positivity
        exact (div_le_iff₀' hden).mp hlog_ge_eta
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact h2.trans h3
  let BadEmpty : Set ((hypercubeGraph d).edgeSet → Bool) :=
    {ω | pruneSet (hypercubeGraph d) d δ p ω (tau d) ≠ ∅}
  have hBadEmpty : μ.real BadEmpty ≤ η / 2 :=
    prob_pruneSet_tau_ne_empty_le hd8 hL3 hL4 rfl hdp_ge hη hd_eta
  let Good : Set ((hypercubeGraph d).edgeSet → Bool) :=
    {ω | ∃ S : Finset (Fin d → Bool),
      (1 - ε) * ((2 : ℝ) ^ d) ≤ (S.card : ℝ) ∧
      ∀ v : S,
        |1 - ((((hypercubeGraph d).bondOpenGraph ω).induce (S : Set _)).degree v : ℝ) /
          ((d : ℝ) * (p : ℝ))| ≤ ε}
  have hgood_cov : (BadEmpty ∪ BadSize)ᶜ ⊆ Good := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt, not_not,
      BadEmpty, BadSize, sizeFn] at hω
    rcases hω with ⟨hempty, hsize⟩
    have hobs := degree_pruneSubgraph_tau_of_empty hτ2 hδ_pos.le hδ_le_one hempty
    let S : Finset (Fin d → Bool) := pruneActive (hypercubeGraph d) d δ p ω (tau d)
    refine ⟨S, ?_, fun v ↦ ?_⟩
    · have hS_eq : S = Finset.univ \ totalPruned (hypercubeGraph d) d δ p ω := hobs.1
      have hsub : totalPruned (hypercubeGraph d) d δ p ω ⊆ Finset.univ := Finset.subset_univ _
      have hcard_sdiff : S.card =
          (Finset.univ : Finset (Fin d → Bool)).card -
            (totalPruned (hypercubeGraph d) d δ p ω).card := by
        rw [hS_eq, Finset.card_sdiff_of_subset hsub]
      have hcard_le : (totalPruned (hypercubeGraph d) d δ p ω).card ≤
          (Finset.univ : Finset (Fin d → Bool)).card := Finset.card_le_card hsub
      have huniv_card : ((Finset.univ : Finset (Fin d → Bool)).card : ℝ) = (2 : ℝ) ^ d := by
        simp [Fintype.card_pi]
      have hcard_real : (S.card : ℝ) =
          (2 : ℝ) ^ d - ((totalPruned (hypercubeGraph d) d δ p ω).card : ℝ) := by
        rw [hcard_sdiff, Nat.cast_sub hcard_le, huniv_card]
      linarith
    · have hv_obs := (hobs.2 v).1 hdp_pos
      have hdeg_eq : (((hypercubeGraph d).bondOpenGraph ω).induce (S : Set _)).degree v =
          (pruneSubgraph (hypercubeGraph d) d δ p ω (tau d)).degree v := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        exact congrArg Finset.card (Finset.ext fun w ↦ by
          simp [mem_neighborFinset, pruneSubgraph_adj])
      rw [hdeg_eq]
      exact hv_obs.trans hδ_le_ε
  have hGood_meas : MeasurableSet Good := by
    rw [MeasurableSet, measurableSpace_pi_bool_eq_top]
    trivial
  have hcompl : Goodᶜ ⊆ BadEmpty ∪ BadSize := fun ω hω ↦ by
    by_contra hnot
    exact hω (hgood_cov hnot)
  have hfail : 1 - μ.real Good ≤ η := by
    rw [← probReal_compl_eq_one_sub hGood_meas]
    calc
      μ.real Goodᶜ ≤ μ.real (BadEmpty ∪ BadSize) :=
        measureReal_mono hcompl (measure_ne_top _ _)
      _ ≤ μ.real BadEmpty + μ.real BadSize := measureReal_union_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add hBadEmpty hBadSize
      _ = η := by ring
  linarith

end MainTheorem

end Papers.arxiv_2407_16458
