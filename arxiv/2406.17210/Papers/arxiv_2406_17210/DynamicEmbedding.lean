module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiarash Banihashem, MohammadTaghi
   Hajiaghayi, Dariusz R. Kowalski, Jan Olkowski, Max Springer, "Dynamic Metric Embedding into
   $\ell_p$ Space", arXiv:2406.17210, https://arxiv.org/abs/2406.17210. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17210.Defs
public import Papers.arxiv_2406_17210.StaticCuts
public import Papers.arxiv_2406_17210.StaticEmbedding
public import Papers.arxiv_2406_17210.DynamicDecomp
import Papers.arxiv_2406_17210.Bourgain
import CslibFrontier.Probability.Product
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decremental Dynamic $\ell_p$ Embeddings (Theorem 5.1, Lemma 5.3, Theorem 1.3)

This module formalizes Theorem 5.1 (`thm:dynamic_if_cut`, `main.tex:745-760`, proof
`main.tex:1050-1060`), Lemma 5.3 (`lem:dyn-cut-lem`, `main.tex:773-775`, proof
`main.tex:1074-1115`), and the main dynamic embedding result Theorem 1.3 (`thm:dyn-emb`,
`main.tex:297-300`) of Banihashem et al., *"Dynamic Metric Embedding into $\ell_p$ Space"*
(`arXiv:2406.17210`), together with concrete non-degenerate joint-hypothesis witnesses.

## Main definitions

* `k4Graph`, `k4DecWeightSeq`: concrete `4`-vertex witness graph and `2`-step decremental integer
  weight sequence used in `joint_hypotheses_nonvacuous_witness`.

## Main results

* `dynamic_embedding_of_cut_alg`: Theorem 5.1 (`thm:dynamic_if_cut`), reducing decremental
  `O(log^3 n)`-distortion $\ell_p$ embedding maintenance into `ℝ^(log Δ + 1)` with `O(log Δ)`
  query time and `O(T * log Δ)` total update time whp to `log Δ + 1` copies of a decremental
  `(O(log^2 n / R), R, Ω(R / n))`-distance preserving cut algorithm.
* `decremental_cut_of_weak_decomp`: general Lemma 5.3 reduction lifting any decremental weak
  decomposition on the `ε`-thresholded graph to a decremental `(β, R, ε)`-distance preserving
  cut with explicit change reporting and `O(m + Q)` preprocessing/update-forwarding overhead.
* `exists_decremental_distancePreservingCut`: unconditional Lemma 5.3 (`lem:dyn-cut-lem`)
  maintaining a `(48(a + 2)(log_2 n)^2 / R, R, R / (2n))`-distance preserving cut dynamically
  with explicit cut-change reporting.
* `decremental_dynamic_lp_embedding`: unconditional Theorem 1.3 (`thm:dyn-emb`) maintaining
  an explicit `(log Δ + 1)`-dimensional $\ell_p$ embedding (`p ∈ [1, ∞)`) with `O(log^3 n)`
  expected distortion at every step and `O(log Δ)` distance query time.
* `decremental_dynamic_lp_embedding_sssp_time`: composed total update time bound for
  Theorem 1.3 parameterized by a decremental SSSP runtime envelope (`DecrementalSSSPBound`).
* `joint_hypotheses_nonvacuous_witness`: unconditional non-degenerate witness on a `4`-vertex
  connected weighted graph `K_4` with a `2`-step decremental integer weight sequence and a
  `4`-point line metric jointly inhabiting Theorem 1.3 (and hence Lemma 5.3 and Lemma 5.2),
  Theorem 4.8 / Lemma 4.2, and Theorem 1.1 with `p = 2`.
-/

public section

namespace Papers.arxiv_2406_17210

open scoped BigOperators ENNReal

/-! ### Helper Lemmas -/

private theorem card_edges_le_sq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card ≤ Fintype.card V ^ 2 := by
  have hdeg : ∀ v : V, G.degree v ≤ Fintype.card V := fun v ↦
    (G.neighborFinset v).card_le_univ
  have hsum : ∑ v : V, G.degree v ≤ Fintype.card V * Fintype.card V := by
    calc
      ∑ v : V, G.degree v ≤ ∑ _v : V, Fintype.card V := Finset.sum_le_sum fun v _ ↦ hdeg v
      _ = Fintype.card V * Fintype.card V := by simp
  have h2m : 2 * G.edgeFinset.card = ∑ v : V, G.degree v :=
    G.sum_degrees_eq_twice_card_edges.symm
  have hsq : Fintype.card V ^ 2 = Fintype.card V * Fintype.card V := sq _
  omega

private theorem beta_decomp_le_logb_sq {n m : ℕ} (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hm2 : m ≤ n ^ 2)
    {a R : ℝ} (ha : 1 ≤ a) (hR : 0 < R) :
    12 * (a + 2) * (2 + Real.logb 2 (m : ℝ)) * Real.log (n : ℝ) / R ≤
      48 * (a + 2) * (Real.logb 2 (n : ℝ)) ^ 2 / R := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlogb_n_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h1 := Real.logb_le_logb_of_le one_lt_two (by norm_num : (0 : ℝ) < 2)
      (by exact_mod_cast hn : (2 : ℝ) ≤ (n : ℝ))
    rwa [Real.logb_self_eq_one one_lt_two] at h1
  have hlogb_m_le : Real.logb 2 (m : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
    have h1 := Real.logb_le_logb_of_le one_lt_two hm_pos
      (by exact_mod_cast hm2 : (m : ℝ) ≤ ((n : ℝ) ^ 2))
    rwa [Real.logb_pow, Nat.cast_ofNat] at h1
  have h2m_le : 2 + Real.logb 2 (m : ℝ) ≤ 4 * Real.logb 2 (n : ℝ) := by linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog_le_logb : Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hdef : Real.log (n : ℝ) = Real.log 2 * Real.logb 2 (n : ℝ) := by
      rw [Real.logb, mul_div_cancel₀ _ hlog2_pos.ne']
    rw [hdef]
    nlinarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have h2m_nn : 0 ≤ 2 + Real.logb 2 (m : ℝ) := by
    have := Real.logb_nonneg one_lt_two (by exact_mod_cast hm1 : (1 : ℝ) ≤ (m : ℝ))
    linarith
  have hprod : (2 + Real.logb 2 (m : ℝ)) * Real.log (n : ℝ) ≤
      4 * (Real.logb 2 (n : ℝ)) ^ 2 := by
    calc
      (2 + Real.logb 2 (m : ℝ)) * Real.log (n : ℝ)
          ≤ (4 * Real.logb 2 (n : ℝ)) * Real.logb 2 (n : ℝ) :=
            mul_le_mul h2m_le hlog_le_logb hlog_nn (by linarith)
      _ = 4 * (Real.logb 2 (n : ℝ)) ^ 2 := by ring
  refine div_le_div_of_nonneg_right ?_ hR.le
  have h12 : 0 ≤ 12 * (a + 2) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hprod h12
  linarith

/-! ### Theorem 5.1 (`thm:dynamic_if_cut`): Black-Box Reduction from Cuts to Embeddings -/

/-- Theorem 5.1 (`thm:dynamic_if_cut`, `main.tex:745-760`, proof `L1050-1060`): given
`logDelta + 1` decremental distance-preserving cut algorithms at dyadic scales
`R_i = scaleParam logDelta i` with `β_i ≤ Cβ * (log_2 n)^2 / R_i`, `ε_i ≥ cε * R_i / n`, and
running time exceeding `T` with probability at most `δ`, there exists a decremental $\ell_p$
embedding algorithm (`p ∈ [1, ∞)`) into `LpSpace p (logDelta + 1)` with:
1. expected distortion at most `4 * (2 + Cβ * (log_2 n)^2 * (log_2 (n / cε) + 1))`
   (`O(log^3 n)`) at every update step `t : Fin (Q + 1)`,
2. distance query time `logDelta + 1` (`O(log Δ)`), and
3. total update time exceeding `2 * (logDelta + 1) * T` (`O(T * log Δ)`) with probability at
   most `(logDelta + 1) * δ`. -/
theorem dynamic_embedding_of_cut_alg {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) {Q : ℕ}
    (w : DynamicWeightSeq V Q) {maxW : ℝ}
    (hW : ∀ t : Fin (Q + 1), ∀ ⦃u v : V⦄, G.Adj u v → 1 ≤ w t s(u, v) ∧ w t s(u, v) ≤ maxW)
    (logDelta : ℕ)
    (hDelta : ∀ t : Fin (Q + 1), ∀ u v : V, SimpleGraph.vertexDist G (w t) u v ≤ (2 : ℝ) ^ logDelta)
    {Cβ cε : ℝ} (hCβ : 0 ≤ Cβ) (hcε : 0 < cε) (hcn : cε ≤ (Fintype.card V : ℝ))
    (A : Fin (logDelta + 1) → DecrementalCutAlg V Q)
    (β ε : Fin (logDelta + 1) → ℝ)
    (hcut : ∀ (i : Fin (logDelta + 1)) (t : Fin (Q + 1)),
      IsDistancePreservingCut G (w t) (β i) (scaleParam logDelta i) (ε i)
        (A i).law (fun ω ↦ (A i).cut ω t))
    (hβ : ∀ i : Fin (logDelta + 1),
      β i ≤ Cβ * (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 / scaleParam logDelta i)
    (hε : ∀ i : Fin (logDelta + 1),
      cε * scaleParam logDelta i / (Fintype.card V : ℝ) ≤ ε i)
    {T : ℕ} {δ : ℝ}
    (htime : ∀ i : Fin (logDelta + 1), pmfProb (A i).law (fun ω ↦ T < (A i).totalTime ω) ≤ δ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hptop : p ≠ ⊤) :
    ∃ E : DecrementalEmbeddingAlg V p (logDelta + 1) Q,
      (∀ t : Fin (Q + 1),
        HasExpectedDistortion (SimpleGraph.vertexDist G (w t)) E.law (fun ω ↦ E.embed ω t)
          (4 * (2 + Cβ * (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 *
            (Real.logb 2 ((Fintype.card V : ℝ) / cε) + 1)))) ∧
      E.queryTime = logDelta + 1 ∧
      pmfProb E.law (fun ω ↦ 2 * (logDelta + 1) * T < E.totalTime ω) ≤
        ((logDelta + 1 : ℕ) : ℝ) * δ := by
  classical
  let Ω : Type := ∀ i : Fin (logDelta + 1), (A i).Seed
  let μ : PMF Ω := Cslib.Probability.PMF.pi (fun i ↦ (A i).law)
  let cutsOf : Ω → Fin (Q + 1) → Fin (logDelta + 1) → V → Bool :=
    fun ω t i ↦ (A i).cut (ω i) t
  let emb : Ω → Fin (Q + 1) → V → LpSpace p (logDelta + 1) :=
    fun ω t v ↦ characteristicEmbedding p (cutsOf ω t) (scaleParam logDelta) v
  let rep : Ω → Fin Q → List (V × LpSpace p (logDelta + 1)) :=
    fun ω t ↦ (List.finRange (logDelta + 1)).flatMap fun i ↦
      ((A i).reported (ω i) t).map fun q ↦ (q.1, emb ω t.succ q.1)
  have hrep_len : ∀ ω (t : Fin Q),
      (rep ω t).length = ∑ i : Fin (logDelta + 1), ((A i).reported (ω i) t).length := by
    intro ω t
    dsimp only [rep]
    rw [List.length_flatMap]
    have hfn :
        ((List.finRange (logDelta + 1)).map fun a ↦
            (((A a).reported (ω a) t).map fun q ↦ (q.1, emb ω t.succ q.1)).length) =
        (List.finRange (logDelta + 1)).map fun a ↦ ((A a).reported (ω a) t).length :=
      List.map_congr_left fun i _ ↦ by simp
    rw [hfn, ← Fin.sum_univ_def]
  have hrep_sum_le : ∀ ω,
      (∑ t : Fin Q, (rep ω t).length) ≤ ∑ i : Fin (logDelta + 1), (A i).totalTime (ω i) := by
    intro ω
    simp_rw [hrep_len ω]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ ↦ (A i).reported_le_time (ω i)
  let E : DecrementalEmbeddingAlg V p (logDelta + 1) Q :=
    { Seed := Ω
      instFintype := inferInstance
      law := μ
      embed := emb
      reported := rep
      maintains := fun ω hω ↦ (explicitlyMaintains_iff _ _).mpr fun t v hne ↦ by
        have hex : ∃ i : Fin (logDelta + 1),
            (A i).cut (ω i) t.succ v ≠ (A i).cut (ω i) t.castSucc v := by
          by_contra hall
          push Not at hall
          apply hne
          ext i
          rw [characteristicEmbedding_apply, characteristicEmbedding_apply]
          simp only [cutsOf, hall i]
        obtain ⟨i, hi⟩ := hex
        have hωi : ω i ∈ (A i).law.support := by
          rw [PMF.mem_support_iff] at hω ⊢
          rw [Cslib.Probability.PMF.pi_apply] at hω
          intro h0
          exact hω (Finset.prod_eq_zero (Finset.mem_univ i) h0)
        have hmem_i : (v, (A i).cut (ω i) t.succ v) ∈ (A i).reported (ω i) t :=
          ((explicitlyMaintains_iff _ _).mp ((A i).maintains (ω i) hωi)) t v hi
        dsimp only [rep]
        rw [List.mem_flatMap]
        refine ⟨i, List.mem_finRange i, ?_⟩
        rw [List.mem_map]
        exact ⟨(v, (A i).cut (ω i) t.succ v), hmem_i, rfl⟩
      totalTime := fun ω ↦
        (∑ i : Fin (logDelta + 1), (A i).totalTime (ω i)) + (∑ t : Fin Q, (rep ω t).length)
      reported_le_time := fun _ ↦ Nat.le_add_left _ _
      queryTime := logDelta + 1 }
  refine ⟨E, ?_, rfl, ?_⟩
  · -- Expected distortion bound at every step `t : Fin (Q + 1)` via Claims 1 and 2.
    intro t
    have hp1 : 1 ≤ p := Fact.out
    let Wt : SimpleGraph.WeightedGraph V :=
      { graph := G
        weight := w t
        weight_pos := fun _ _ hadj ↦ lt_of_lt_of_le zero_lt_one (hW t hadj).1
        connected := hconn }
    have hWt_bd : HasBoundedWeights Wt maxW :=
      (hasBoundedWeights_iff Wt maxW).mpr fun u v hadj ↦ hW t hadj
    have hWt_diam : ∀ u v : V, wdist Wt u v ≤ (2 : ℝ) ^ logDelta := fun u v ↦ by
      rw [wdist_eq_vertexDist]; exact hDelta t u v
    have hcut_joint : ∀ i : Fin (logDelta + 1),
        IsDistancePreservingCut Wt.graph Wt.weight (β i) (scaleParam logDelta i) (ε i)
          μ (fun ω ↦ cutsOf ω t i) := by
      intro i
      have hprob_eq : ∀ u v : V,
          pmfProb μ (fun ω ↦ cutEvent (cutsOf ω t i) u v) =
            pmfProb (A i).law (fun ωi ↦ cutEvent ((A i).cut ωi t) u v) := by
        intro u v
        have hmap : μ.map (fun ω : Ω ↦ ω i) = (A i).law :=
          Cslib.Probability.PMF.pi_map_eval (fun j ↦ (A j).law) i
        calc
          pmfProb μ (fun ω ↦ cutEvent (cutsOf ω t i) u v)
              = pmfProb (μ.map (fun ω : Ω ↦ ω i)) (fun ωi ↦ cutEvent ((A i).cut ωi t) u v) :=
                (pmfProb_map μ (fun ω : Ω ↦ ω i) (fun ωi ↦ cutEvent ((A i).cut ωi t) u v)).symm
          _ = pmfProb (A i).law (fun ωi ↦ cutEvent ((A i).cut ωi t) u v) := by rw [hmap]
      obtain ⟨h1, h2, h3⟩ := (isDistancePreservingCut_iff ..).mp (hcut i t)
      rw [isDistancePreservingCut_iff]
      exact ⟨fun u v ↦ (hprob_eq u v).trans_le (h1 u v),
             fun u v hlt ↦ (hprob_eq u v).trans (h2 u v hlt),
             fun u v hgt ↦ (h3 u v hgt).trans_eq (hprob_eq u v).symm⟩
    have hB : 0 ≤ Cβ * (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 := by positivity
    set U : ℝ := 2 + Cβ * (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 *
      (Real.logb 2 ((Fintype.card V : ℝ) / cε) + 1)
    have hlog_ge0 : 0 ≤ Real.logb 2 ((Fintype.card V : ℝ) / cε) :=
      Real.logb_nonneg one_lt_two ((one_le_div hcε).mpr hcn)
    have hU_pos : 0 < U := by
      have : 0 ≤ Cβ * (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 *
          (Real.logb 2 ((Fintype.card V : ℝ) / cε) + 1) := by positivity
      linarith
    rw [hasExpectedDistortion_iff]
    refine ⟨4, U, (hasExpectedDistortionBounds_iff ..).mpr ⟨by norm_num, hU_pos, fun u v ↦ ?_⟩,
      le_rfl⟩
    have hlow := static_embedding_lower_bound Wt hWt_bd logDelta hWt_diam μ (fun ω ↦ cutsOf ω t)
      (fun i a b hlt ↦ by
        rw [wdist_eq_vertexDist] at hlt
        exact ((isDistancePreservingCut_iff ..).mp (hcut_joint i)).2.2 a b hlt)
      p hp1 hptop u v
    have hup := static_embedding_upper_bound_general Wt.graph Wt.weight Wt.weight_nonneg
      logDelta hB hcε hcn μ (fun ω ↦ cutsOf ω t) β ε hcut_joint hβ hε p hp1 hptop u v
    rw [wdist_eq_vertexDist] at hlow
    have hlo : SimpleGraph.vertexDist G (w t) u v / 4 ≤
        pmfExpect μ (fun ω ↦ dist (emb ω t u) (emb ω t v)) := hlow.1.trans hlow.2
    have hhi : pmfExpect μ (fun ω ↦ dist (emb ω t u) (emb ω t v)) ≤
        U * SimpleGraph.vertexDist G (w t) u v := hup.1.trans hup.2
    exact ⟨by linarith, hhi⟩
  · -- High-probability runtime bound via union bound over the `logDelta + 1` cut instances.
    have himp : ∀ ω : Ω, 2 * (logDelta + 1) * T < E.totalTime ω →
        ∃ i ∈ (Finset.univ : Finset (Fin (logDelta + 1))), T < (A i).totalTime (ω i) := by
      intro ω hgt
      by_contra hall
      push Not at hall
      have hsum_le : (∑ i : Fin (logDelta + 1), (A i).totalTime (ω i)) ≤ (logDelta + 1) * T := by
        calc
          ∑ i : Fin (logDelta + 1), (A i).totalTime (ω i)
              ≤ ∑ _i : Fin (logDelta + 1), T :=
                Finset.sum_le_sum fun i _ ↦ hall i (Finset.mem_univ i)
          _ = (logDelta + 1) * T := by simp
      have htot : E.totalTime ω ≤ 2 * (logDelta + 1) * T := by
        calc
          E.totalTime ω
              = (∑ i : Fin (logDelta + 1), (A i).totalTime (ω i)) +
                  (∑ t : Fin Q, (rep ω t).length) := rfl
          _ ≤ (logDelta + 1) * T + (logDelta + 1) * T :=
                Nat.add_le_add hsum_le ((hrep_sum_le ω).trans hsum_le)
          _ = 2 * (logDelta + 1) * T := by ring
      exact not_lt_of_ge htot hgt
    calc
      pmfProb E.law (fun ω ↦ 2 * (logDelta + 1) * T < E.totalTime ω)
          ≤ pmfProb μ (fun ω ↦ ∃ i ∈ (Finset.univ : Finset (Fin (logDelta + 1))),
              T < (A i).totalTime (ω i)) := pmfProb_mono μ himp
      _ ≤ ∑ i : Fin (logDelta + 1), pmfProb μ (fun ω ↦ T < (A i).totalTime (ω i)) :=
            pmfProb_exists_finset_le μ Finset.univ _
      _ ≤ ∑ _i : Fin (logDelta + 1), δ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hmap : μ.map (fun ω : Ω ↦ ω i) = (A i).law :=
              Cslib.Probability.PMF.pi_map_eval (fun j ↦ (A j).law) i
            rw [← pmfProb_map μ (fun ω : Ω ↦ ω i) (fun ωi ↦ T < (A i).totalTime ωi), hmap]
            exact htime i
      _ = ((logDelta + 1 : ℕ) : ℝ) * δ := by simp

/-! ### Lemma 5.3 (`lem:dyn-cut-lem`): Decremental Distance-Preserving Cuts -/

/-- General Lemma 5.3 reduction (`main.tex:1074-1115`): given any decremental weak decomposition
algorithm `D` maintaining a `(β, R / 2)`-weak decomposition of the `ε`-thresholded graph `G'`
(for `0 < ε ≤ R / (2n)`) that preserves zero-distance pairs in `G'`, assigning independent
uniform `Bernoulli(1/2)` bits to cluster identifiers yields a decremental `(β, R, ε)`-distance
preserving cut algorithm `C` explicitly reporting all cut changes with total time
`D.totalTime ωD + m + Q`. -/
theorem decremental_cut_of_weak_decomp {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    {Q : ℕ} (w : DynamicWeightSeq V Q) (hdec : IsDecrementalSeq G w)
    {β R ε : ℝ} (hβ : 0 ≤ β) (hε_pos : 0 < ε)
    (hε_le : (Fintype.card V : ℝ) * ε ≤ R / 2)
    (D : DecrementalDecompAlg V Q)
    (hweak : ∀ t : Fin (Q + 1),
      IsWeakDecomposition G (thresholdWeight (w t) ε) β (R / 2) D.law (fun ω ↦ D.cluster ω t))
    (hzero : ∀ ω ∈ D.law.support, ∀ t : Fin (Q + 1), ∀ u v : V,
      SimpleGraph.vertexDist G (thresholdWeight (w t) ε) u v = 0 →
        D.cluster ω t u = D.cluster ω t v) :
    ∃ C : DecrementalCutAlg V Q,
      (∀ t : Fin (Q + 1),
        IsDistancePreservingCut G (w t) β R ε C.law (fun ω ↦ C.cut ω t)) ∧
      (∀ ω ∈ C.law.support, ∃ ωD ∈ D.law.support,
        (∀ t : Fin Q, (C.reported ω t).length = ((D.newClusters ωD t).map List.length).sum) ∧
        C.totalTime ω = D.totalTime ωD + G.edgeFinset.card + Q) := by
  classical
  have hw_nn : ∀ t : Fin (Q + 1), ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w t s(u, v) :=
    ((isDecrementalSeq_iff G w).mp hdec).1
  let SeedC : Type := D.Seed × (D.Cluster → Bool)
  let lawC : PMF SeedC := clusterCutPMF (κ := D.Cluster) D.law
  let cutC : SeedC → Fin (Q + 1) → V → Bool :=
    fun ωx t v ↦ clusterCut (fun ω ↦ D.cluster ω t) ωx v
  let repC : SeedC → Fin Q → List (V × Bool) :=
    fun ωx t ↦ (D.newClusters ωx.1 t).flatMap fun c ↦ c.map fun v ↦ (v, cutC ωx t.succ v)
  have hrep_len : ∀ ωx (t : Fin Q),
      (repC ωx t).length = ((D.newClusters ωx.1 t).map List.length).sum := by
    intro ωx t
    dsimp only [repC]
    rw [List.length_flatMap]
    congr 1
    exact List.map_congr_left fun c _ ↦ by simp
  let C : DecrementalCutAlg V Q :=
    { Seed := SeedC
      instFintype := inferInstance
      law := lawC
      cut := cutC
      reported := repC
      maintains := fun ωx hωx ↦ (explicitlyMaintains_iff _ _).mpr fun t v hne ↦ by
        have hclus_ne : D.cluster ωx.1 t.succ v ≠ D.cluster ωx.1 t.castSucc v := fun heq ↦
          hne (clusterCut_eq_of_cluster_eq heq)
        have hmemD : ωx.1 ∈ D.law.support := clusterCutPMF_fst_mem_support D.law hωx
        obtain ⟨c, hc, hv⟩ := D.reports_changes ωx.1 hmemD t v hclus_ne
        dsimp only [repC]
        rw [List.mem_flatMap]
        exact ⟨c, hc, List.mem_map.mpr ⟨v, hv, rfl⟩⟩
      totalTime := fun ωx ↦ D.totalTime ωx.1 + G.edgeFinset.card + Q
      reported_le_time := fun ωx ↦ by
        simp_rw [hrep_len ωx]
        exact (D.reported_le_time ωx.1).trans (by omega) }
  refine ⟨C, ?_, fun ωx hωx ↦
    ⟨ωx.1, clusterCutPMF_fst_mem_support D.law hωx, hrep_len ωx, rfl⟩⟩
  intro t
  -- Lift the `(β, R / 2)`-weak decomposition of `(G, thresholdWeight (w t) ε)` to `(G, w t)`.
  have hweak_G : IsWeakDecomposition G (w t) β R D.law (fun ω ↦ D.cluster ω t) := by
    obtain ⟨hprob, hdiam⟩ := (isWeakDecomposition_iff ..).mp (hweak t)
    rw [isWeakDecomposition_iff]
    refine ⟨fun u v ↦ ?_, fun ω hω ↦ (isRPartition_iff ..).mpr fun u v heq ↦ ?_⟩
    · calc
        pmfProb D.law (fun ω ↦ D.cluster ω t u ≠ D.cluster ω t v)
            ≤ β * SimpleGraph.vertexDist G (thresholdWeight (w t) ε) u v := hprob u v
        _ ≤ β * SimpleGraph.vertexDist G (w t) u v :=
            mul_le_mul_of_nonneg_left (vertexDist_thresholdWeight_le (hw_nn t) ε (hconn u v)) hβ
    · have hd' : SimpleGraph.vertexDist G (thresholdWeight (w t) ε) u v ≤ R / 2 :=
        (isRPartition_iff ..).mp (hdiam ω hω) u v heq
      have hadd := vertexDist_le_thresholdWeight_add (hw_nn t) hε_pos.le (hconn u v)
      have hsub : ((Fintype.card V : ℝ) - 1) * ε ≤ (Fintype.card V : ℝ) * ε := by nlinarith
      linarith
  have hclose : ∀ u v : V, SimpleGraph.vertexDist G (w t) u v < ε →
      pmfProb D.law (fun ω ↦ D.cluster ω t u ≠ D.cluster ω t v) = 0 := by
    intro u v hlt
    have hd0 : SimpleGraph.vertexDist G (thresholdWeight (w t) ε) u v = 0 :=
      vertexDist_thresholdWeight_eq_zero_of_le (hw_nn t) (hconn u v) hlt.le
    exact pmfProb_eq_zero_of_forall_not D.law fun ω hω ↦
      not_not_intro (hzero ω hω t u v hd0)
  exact clusterCut_isDistancePreservingCut hweak_G hclose

/-- Lemma 5.3 (`lem:dyn-cut-lem`, `main.tex:773-775`): unconditional decremental
`(β, R, ε)`-distance preserving cut algorithm for every connected graph `G` on `n ≥ 2` vertices,
every decremental weight sequence `w`, every `a ≥ 1`, and every `R > 0`, with
`β = 12(a + 2)(2 + log_2 m) ln n / R ≤ 48(a + 2)(log_2 n)^2 / R` and `ε = R / (2n)`, explicitly
reporting all cut changes with total reported changes at most `n * Nat.log 2 n`. -/
theorem exists_decremental_distancePreservingCut {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hn : 2 ≤ Fintype.card V) {Q : ℕ} (w : DynamicWeightSeq V Q) (hdec : IsDecrementalSeq G w)
    {a R : ℝ} (ha : 1 ≤ a) (hR : 0 < R) :
    let n := Fintype.card V
    let m := G.edgeFinset.card
    let β := 12 * (a + 2) * (2 + Real.logb 2 (m : ℝ)) * Real.log (n : ℝ) / R
    let ε := R / (2 * (n : ℝ))
    ∃ C : DecrementalCutAlg V Q,
      β ≤ 48 * (a + 2) * (Real.logb 2 (n : ℝ)) ^ 2 / R ∧
      (∀ t : Fin (Q + 1), IsDistancePreservingCut G (w t) β R ε C.law (fun ω ↦ C.cut ω t)) ∧
      (∀ ω ∈ C.law.support, (∑ t : Fin Q, (C.reported ω t).length) ≤ n * Nat.log 2 n) ∧
      (∀ ω ∈ C.law.support, C.totalTime ω ≤ n * Nat.log 2 n + m + Q) := by
  classical
  set n : ℕ := Fintype.card V
  set m : ℕ := G.edgeFinset.card
  set ε : ℝ := R / (2 * (n : ℝ))
  have hn_pos : 0 < n := by omega
  have hm_ge : n ≤ 2 * m := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    have hdeg : ∀ v : V, 1 ≤ G.degree v := by
      intro v
      have hex : ∃ u : V, u ≠ v := by
        by_contra h
        push Not at h
        have hle : Fintype.card V ≤ 1 :=
          Fintype.card_le_one_iff.mpr fun x y ↦ (h x).trans (h y).symm
        omega
      obtain ⟨u, huv⟩ := hex
      obtain ⟨p⟩ := hconn v u
      cases p with
      | nil => exact absurd rfl huv
      | @cons _ w' _ hadj _ =>
        exact Finset.card_pos.mpr ⟨w', (G.mem_neighborFinset v w').mpr hadj⟩
    calc
      n = ∑ _v : V, 1 := by simp [n]
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hdeg v
  have hm1 : 1 ≤ m := by omega
  have hm2 : m ≤ n ^ 2 := card_edges_le_sq G
  have hε_pos : 0 < ε := by positivity
  have hε_le : (n : ℝ) * ε ≤ R / 2 := by
    dsimp only [ε]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have h1 : (n : ℝ) * (R / (2 * (n : ℝ))) = R / 2 := by field_simp
    linarith
  set β : ℝ := 12 * (a + 2) * (2 + Real.logb 2 (m : ℝ)) * Real.log (n : ℝ) / R
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlogm_nn : 0 ≤ Real.logb 2 (m : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hm1)
  have hβ_pos : 0 < β := by positivity
  have hδ_eq : decDecompDiam n m a β = R / 2 := by
    apply mul_right_cancel₀ hβ_pos.ne'
    rw [decDecompDiam_mul_beta hβ_pos.ne']
    dsimp only [β]
    field_simp
    ring
  let w' : DynamicWeightSeq V Q := fun t ↦ thresholdWeight (w t) ε
  have hdec' : IsDecrementalSeq G w' := by
    obtain ⟨hnn, hmono⟩ := (isDecrementalSeq_iff G w).mp hdec
    rw [isDecrementalSeq_iff]
    exact ⟨fun t u v hadj ↦ thresholdWeight_nonneg (hnn t) ε hadj,
           fun t u v hadj ↦ thresholdWeight_mono hε_pos.le (hmono t hadj)⟩
  obtain ⟨D, hweak, hzero, _, hrepD, _⟩ :=
    decremental_weak_decomposition G hconn hn w' hdec' ha hβ_pos
  rw [hδ_eq] at hweak
  have hβ_bound : β ≤ 48 * (a + 2) * (Real.logb 2 (n : ℝ)) ^ 2 / R :=
    beta_decomp_le_logb_sq hn hm1 hm2 ha hR
  -- Construct `C'` directly from `D` so its total time accounts for reported changes + `m + Q`.
  let SeedC : Type := D.Seed × (D.Cluster → Bool)
  let lawC : PMF SeedC := clusterCutPMF (κ := D.Cluster) D.law
  let cutC : SeedC → Fin (Q + 1) → V → Bool :=
    fun ωx t v ↦ clusterCut (fun ω ↦ D.cluster ω t) ωx v
  let repC : SeedC → Fin Q → List (V × Bool) :=
    fun ωx t ↦ (D.newClusters ωx.1 t).flatMap fun c ↦ c.map fun v ↦ (v, cutC ωx t.succ v)
  have hrep_len : ∀ ωx (t : Fin Q),
      (repC ωx t).length = ((D.newClusters ωx.1 t).map List.length).sum := fun ωx t ↦ by
    dsimp only [repC]
    rw [List.length_flatMap]
    congr 1
    exact List.map_congr_left fun c _ ↦ by simp
  let C' : DecrementalCutAlg V Q :=
    { Seed := SeedC
      instFintype := inferInstance
      law := lawC
      cut := cutC
      reported := repC
      maintains := fun ωx hωx ↦ (explicitlyMaintains_iff _ _).mpr fun t v hne ↦ by
        have hclus_ne : D.cluster ωx.1 t.succ v ≠ D.cluster ωx.1 t.castSucc v := fun heq ↦
          hne (clusterCut_eq_of_cluster_eq heq)
        have hmemD : ωx.1 ∈ D.law.support := clusterCutPMF_fst_mem_support D.law hωx
        obtain ⟨c, hc, hv⟩ := D.reports_changes ωx.1 hmemD t v hclus_ne
        dsimp only [repC]
        rw [List.mem_flatMap]
        exact ⟨c, hc, List.mem_map.mpr ⟨v, hv, rfl⟩⟩
      totalTime := fun ωx ↦ (∑ t : Fin Q, (repC ωx t).length) + m + Q
      reported_le_time := fun _ ↦ by omega }
  have hw_nn : ∀ t : Fin (Q + 1), ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w t s(u, v) :=
    ((isDecrementalSeq_iff G w).mp hdec).1
  refine ⟨C', hβ_bound, ?_, ?_, ?_⟩
  · intro t
    have hweak_G : IsWeakDecomposition G (w t) β R D.law (fun ω ↦ D.cluster ω t) := by
      obtain ⟨hprob, hdiam⟩ := (isWeakDecomposition_iff ..).mp (hweak t)
      rw [isWeakDecomposition_iff]
      refine ⟨fun u v ↦ ?_, fun ω hω ↦ (isRPartition_iff ..).mpr fun u v heq ↦ ?_⟩
      · exact (hprob u v).trans
          (mul_le_mul_of_nonneg_left
            (vertexDist_thresholdWeight_le (hw_nn t) ε (hconn u v)) hβ_pos.le)
      · have hd' : SimpleGraph.vertexDist G (thresholdWeight (w t) ε) u v ≤ R / 2 :=
          (isRPartition_iff ..).mp (hdiam ω hω) u v heq
        have hadd := vertexDist_le_thresholdWeight_add (hw_nn t) hε_pos.le (hconn u v)
        have hsub : ((n : ℝ) - 1) * ε ≤ (n : ℝ) * ε := by nlinarith
        linarith
    have hclose : ∀ u v : V, SimpleGraph.vertexDist G (w t) u v < ε →
        pmfProb D.law (fun ω ↦ D.cluster ω t u ≠ D.cluster ω t v) = 0 := by
      intro u v hlt
      have hd0 : SimpleGraph.vertexDist G (thresholdWeight (w t) ε) u v = 0 :=
        vertexDist_thresholdWeight_eq_zero_of_le (hw_nn t) (hconn u v) hlt.le
      exact pmfProb_eq_zero_of_forall_not D.law fun ω hω ↦
        not_not_intro (hzero ω hω t u v hd0)
    exact clusterCut_isDistancePreservingCut hweak_G hclose
  · intro ωx hωx
    change (∑ t : Fin Q, (repC ωx t).length) ≤ n * Nat.log 2 n
    simp_rw [hrep_len ωx]
    exact hrepD ωx.1 (clusterCutPMF_fst_mem_support D.law hωx)
  · intro ωx hωx
    change (∑ t : Fin Q, (repC ωx t).length) + m + Q ≤ n * Nat.log 2 n + m + Q
    simp_rw [hrep_len ωx]
    have h := hrepD ωx.1 (clusterCutPMF_fst_mem_support D.law hωx)
    exact Nat.add_le_add_right (Nat.add_le_add_right h m) Q

/-! ### Theorem 1.3 (`thm:dyn-emb`): Main Decremental $\ell_p$ Embedding Theorem -/

/-- Theorem 1.3 (`thm:dyn-emb`, `main.tex:297-300`): unconditional decremental algorithm
maintaining an explicit `(logDelta + 1)`-dimensional $\ell_p$ embedding (`p ∈ [1, ∞)`) of any
connected graph `G` on `n ≥ 2` vertices undergoing a decremental sequence of edge weights in
`[1, maxW]` with diameter bounded by `2^logDelta`.

At every step `t : Fin (Q + 1)`, the maintained embedding achieves expected distortion at most
`4 * (2 + 144 * (log_2 n)^2 * (log_2 (2n) + 1))` (`O(log^3 n)`), answers distance queries in
`logDelta + 1` (`O(log Δ)`) coordinate evaluations, explicitly reports every changed vertex,
and incurs total cut-tracking update time at most `2 * (logDelta + 1) * (n * Nat.log 2 n + m + Q)`
deterministically. -/
theorem decremental_dynamic_lp_embedding {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hn : 2 ≤ Fintype.card V) {Q : ℕ}
    (w : DynamicWeightSeq V Q) (hdec : IsDecrementalSeq G w)
    {maxW : ℝ}
    (hW : ∀ t : Fin (Q + 1), ∀ ⦃u v : V⦄, G.Adj u v → 1 ≤ w t s(u, v) ∧ w t s(u, v) ≤ maxW)
    (logDelta : ℕ)
    (hDelta : ∀ t : Fin (Q + 1), ∀ u v : V, SimpleGraph.vertexDist G (w t) u v ≤ (2 : ℝ) ^ logDelta)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hptop : p ≠ ⊤) :
    let n := Fintype.card V
    let m := G.edgeFinset.card
    ∃ E : DecrementalEmbeddingAlg V p (logDelta + 1) Q,
      (∀ t : Fin (Q + 1),
        HasExpectedDistortion (SimpleGraph.vertexDist G (w t)) E.law (fun ω ↦ E.embed ω t)
          (4 * (2 + 144 * (Real.logb 2 (n : ℝ)) ^ 2 *
            (Real.logb 2 ((n : ℝ) / (1 / 2)) + 1)))) ∧
      E.queryTime = logDelta + 1 ∧
      pmfProb E.law (fun ω ↦
        2 * (logDelta + 1) * (n * Nat.log 2 n + m + Q) < E.totalTime ω) = 0 := by
  classical
  set n : ℕ := Fintype.card V
  set m : ℕ := G.edgeFinset.card
  have hcut_ex : ∀ i : Fin (logDelta + 1),
      ∃ C : DecrementalCutAlg V Q,
        12 * ((1 : ℝ) + 2) * (2 + Real.logb 2 (m : ℝ)) * Real.log (n : ℝ) /
            scaleParam logDelta i ≤
          144 * (Real.logb 2 (n : ℝ)) ^ 2 / scaleParam logDelta i ∧
        (∀ t : Fin (Q + 1),
          IsDistancePreservingCut G (w t)
            (12 * ((1 : ℝ) + 2) * (2 + Real.logb 2 (m : ℝ)) * Real.log (n : ℝ) /
              scaleParam logDelta i)
            (scaleParam logDelta i) (scaleParam logDelta i / (2 * (n : ℝ)))
            C.law (fun ω ↦ C.cut ω t)) ∧
        (∀ ω ∈ C.law.support, C.totalTime ω ≤ n * Nat.log 2 n + m + Q) := by
    intro i
    obtain ⟨C, hβle, hcut, _, htime⟩ :=
      exists_decremental_distancePreservingCut G hconn hn w hdec
        (a := 1) le_rfl (scaleParam_pos logDelta i)
    refine ⟨C, ?_, hcut, htime⟩
    convert hβle using 1
    ring
  let A : Fin (logDelta + 1) → DecrementalCutAlg V Q := fun i ↦ (hcut_ex i).choose
  let β : Fin (logDelta + 1) → ℝ := fun i ↦
    12 * ((1 : ℝ) + 2) * (2 + Real.logb 2 (m : ℝ)) * Real.log (n : ℝ) / scaleParam logDelta i
  let ε : Fin (logDelta + 1) → ℝ := fun i ↦ scaleParam logDelta i / (2 * (n : ℝ))
  have hβ : ∀ i, β i ≤ 144 * (Real.logb 2 (n : ℝ)) ^ 2 / scaleParam logDelta i :=
    fun i ↦ (hcut_ex i).choose_spec.1
  have hcut : ∀ i t,
      IsDistancePreservingCut G (w t) (β i) (scaleParam logDelta i) (ε i)
        (A i).law (fun ω ↦ (A i).cut ω t) :=
    fun i t ↦ (hcut_ex i).choose_spec.2.1 t
  have htime0 : ∀ i,
      pmfProb (A i).law (fun ω ↦ n * Nat.log 2 n + m + Q < (A i).totalTime ω) ≤ 0 := by
    intro i
    have hp0 : pmfProb (A i).law
        (fun ω ↦ n * Nat.log 2 n + m + Q < (A i).totalTime ω) = 0 :=
      pmfProb_eq_zero_of_forall_not _ fun ω hω hgt ↦
        not_lt_of_ge ((hcut_ex i).choose_spec.2.2 ω hω) hgt
    exact hp0.le
  have hcn : (1 / 2 : ℝ) ≤ (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  obtain ⟨E, hdist, hq, hprob_le⟩ :=
    dynamic_embedding_of_cut_alg G hconn w hW logDelta hDelta
      (by norm_num : (0 : ℝ) ≤ 144) (by norm_num : (0 : ℝ) < 1 / 2) hcn
      A β ε hcut hβ (fun i ↦ by dsimp only [ε]; ring_nf; exact le_rfl) htime0 p hptop
  refine ⟨E, hdist, hq, ?_⟩
  rw [mul_zero] at hprob_le
  exact le_antisymm hprob_le (pmfProb_nonneg _ _)

/-- Composed Theorem 1.3 (`thm:dyn-emb`) total update time bound parameterized by a decremental
`(1 + ε)`-SSSP runtime envelope `B : DecrementalSSSPBound` across all `logDelta + 1` dyadic
scales (`main.tex:297-300, 1056-1058, 1065-1071, 1114`).

Instantiating `R_rec = O(log n)` (`recentering_count_whp`), `logDelta = O(log(nW))`, and
HKN18's `B.ssspTime m n W = m^{1 + o(1)} log W` recovers the
`O((m^{1 + o(1)} log^2 W + Q log n) log(nW))` total update time of Theorem 1.3. -/
theorem decremental_dynamic_lp_embedding_sssp_time (B : DecrementalSSSPBound)
    {n m W Q R_rec logDelta : ℕ}
    (scaleLevelEdges : Fin (logDelta + 1) → Fin (Nat.log 2 n + 1) → List ℕ)
    (hlevel_sum : ∀ (i : Fin (logDelta + 1)) (ℓ : Fin (Nat.log 2 n + 1)),
      (scaleLevelEdges i ℓ).sum ≤ m) :
    (∑ i : Fin (logDelta + 1),
      ((∑ ℓ : Fin (Nat.log 2 n + 1),
        R_rec * ((scaleLevelEdges i ℓ).map fun m_c ↦ B.ssspTime m_c n W).sum) +
        Q * (Nat.log 2 n + 1) + 2 * m * (Nat.log 2 n + 1) + m + Q)) ≤
    (logDelta + 1) *
      (R_rec * (Nat.log 2 n + 1) * B.ssspTime m n W +
        Q * (Nat.log 2 n + 1) + 2 * m * (Nat.log 2 n + 1) + m + Q) := by
  calc
    ∑ i : Fin (logDelta + 1),
        ((∑ ℓ : Fin (Nat.log 2 n + 1),
          R_rec * ((scaleLevelEdges i ℓ).map fun m_c ↦ B.ssspTime m_c n W).sum) +
          Q * (Nat.log 2 n + 1) + 2 * m * (Nat.log 2 n + 1) + m + Q)
        ≤ ∑ _i : Fin (logDelta + 1),
            (R_rec * (Nat.log 2 n + 1) * B.ssspTime m n W +
              Q * (Nat.log 2 n + 1) + 2 * m * (Nat.log 2 n + 1) + m + Q) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h := decremental_weak_decomposition_sssp_time B (W := W) (Q := Q) (R_rec := R_rec)
            (scaleLevelEdges i) (hlevel_sum i)
          exact Nat.add_le_add_right (Nat.add_le_add_right h m) Q
    _ = (logDelta + 1) *
          (R_rec * (Nat.log 2 n + 1) * B.ssspTime m n W +
            Q * (Nat.log 2 n + 1) + 2 * m * (Nat.log 2 n + 1) + m + Q) := by simp

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- Complete graph `K_4` on `Fin 4`, used in `joint_hypotheses_nonvacuous_witness`. -/
def k4Graph : SimpleGraph (Fin 4) := ⊤

/-- Non-trivial `2`-step decremental integer weight sequence on `K_4`: starts at unit weights,
increases edge `(0, 1)` to weight `2` at step `1`, and increases edge `(2, 3)` to weight `3` at
step `2`. -/
noncomputable def k4DecWeightSeq : DynamicWeightSeq (Fin 4) 2 :=
  fun t e ↦
    if t.val = 0 then 1
    else if t.val = 1 then
      if e = s((0 : Fin 4), (1 : Fin 4)) then 2 else 1
    else
      if e = s((0 : Fin 4), (1 : Fin 4)) then 2
      else if e = s((2 : Fin 4), (3 : Fin 4)) then 3 else 1

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness on the `4`-vertex
complete graph `K_4` (`n = 4 ≥ 2`, `m = 6` edges) undergoing the `2`-step decremental integer
weight sequence `k4DecWeightSeq` (`w_0 ≡ 1`, `w_1(0,1) = 2`, `w_2(2,3) = 3`, weights in `[1, 3]`,
distances `≤ 2^3 = 8`) and the `4`-point subspace `{0, 1, 2, 3} ⊂ ℝ`, jointly inhabiting
`decremental_dynamic_lp_embedding` (Theorem 1.3, and hence Lemma 5.3 and Lemma 5.2),
`static_embedding_from_bartal_cuts` (Theorem 4.8 + Lemma 4.2), and
`bourgain_euclidean_embedding` (Theorem 1.1) with `p = 2`. -/
theorem joint_hypotheses_nonvacuous_witness :
    ∃ (E : DecrementalEmbeddingAlg (Fin 4) 2 4 2),
      (∀ t : Fin 3,
        HasExpectedDistortion (SimpleGraph.vertexDist k4Graph (k4DecWeightSeq t))
          E.law (fun ω ↦ E.embed ω t)
          (4 * (2 + 144 * (Real.logb 2 4) ^ 2 * (Real.logb 2 (4 / (1 / 2)) + 1)))) ∧
      E.queryTime = 4 ∧
      (∃ (N : ℕ) (f : {x : ℝ // x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3} → LpSpace 2 N),
        HasDistortion dist f (7 * (Nat.clog 2 4 : ℝ))) := by
  classical
  have hconn : k4Graph.Connected := SimpleGraph.connected_top
  have hn : 2 ≤ Fintype.card (Fin 4) := by decide
  have hW : ∀ t : Fin 3, ∀ ⦃u v : Fin 4⦄, k4Graph.Adj u v →
      1 ≤ k4DecWeightSeq t s(u, v) ∧ k4DecWeightSeq t s(u, v) ≤ (3 : ℝ) := by
    intro t u v _
    dsimp only [k4DecWeightSeq]
    split_ifs <;> norm_num
  have hdec : IsDecrementalSeq k4Graph k4DecWeightSeq := by
    rw [isDecrementalSeq_iff]
    refine ⟨fun t u v hadj ↦ le_trans zero_le_one (hW t hadj).1, fun t u v _ ↦ ?_⟩
    fin_cases t <;> simp only [k4DecWeightSeq, Fin.val_castSucc, Fin.val_succ] <;>
      split_ifs <;> norm_num
  have hDelta : ∀ t : Fin 3, ∀ u v : Fin 4,
      SimpleGraph.vertexDist k4Graph (k4DecWeightSeq t) u v ≤ (2 : ℝ) ^ (3 : ℕ) := by
    intro t u v
    by_cases huv : u = v
    · subst huv
      rw [SimpleGraph.vertexDist_self (fun a b hab ↦ le_trans zero_le_one (hW t hab).1)]
      norm_num
    · have hadj : k4Graph.Adj u v := huv
      calc
        SimpleGraph.vertexDist k4Graph (k4DecWeightSeq t) u v
            ≤ k4DecWeightSeq t s(u, v) :=
              SimpleGraph.vertexDist_adj_le (fun a b hab ↦ le_trans zero_le_one (hW t hab).1) hadj
        _ ≤ 3 := (hW t hadj).2
        _ ≤ (2 : ℝ) ^ (3 : ℕ) := by norm_num
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨E, hdist, hq, _⟩ :=
    decremental_dynamic_lp_embedding k4Graph hconn hn k4DecWeightSeq hdec hW 3 hDelta 2 (by simp)
  let e : Fin 4 ≃ {x : ℝ // x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3} :=
    { toFun := fun i ↦ ⟨(i.val : ℝ), by fin_cases i <;> simp⟩
      invFun := fun x ↦
        if x.1 = 0 then 0 else if x.1 = 1 then 1 else if x.1 = 2 then 2 else 3
      left_inv := fun i ↦ by fin_cases i <;> norm_num
      right_inv := fun ⟨x, hx⟩ ↦ by rcases hx with rfl | rfl | rfl | rfl <;> norm_num }
  let := Fintype.ofEquiv (Fin 4) e
  have hS_card : Fintype.card {x : ℝ // x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3} = 4 := by
    rw [Fintype.card_congr e.symm]
    decide
  have hS_ge2 : 2 ≤ Fintype.card {x : ℝ // x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3} := by omega
  obtain ⟨N, f, hf⟩ :=
    bourgain_euclidean_embedding (X := {x : ℝ // x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3}) hS_ge2
  rw [hS_card] at hf
  refine ⟨E, ?_, hq, N, f, hf⟩
  simpa using hdist

end Papers.arxiv_2406_17210
