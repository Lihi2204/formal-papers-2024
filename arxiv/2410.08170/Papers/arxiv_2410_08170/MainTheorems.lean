module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D Ellis Hershkowitz, Richard Z Huang,
   "Simple Length-Constrained Minimum Spanning Trees", arXiv:2410.08170,
   https://arxiv.org/abs/2410.08170. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08170.Diameter
public import Papers.arxiv_2410_08170.WeightAnalysis
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Main Theorems (Theorems 3.1 & 1.1) and Non-Vacuity Witnesses

This module proves Theorem 3.1 and the probabilistic high-probability
amplification for Theorem 1.1 of Hershkowitz and Huang,
*Simple Length-Constrained Minimum Spanning Trees* (`arXiv:2410.08170`), together with the
lower bound $n^\varepsilon / \varepsilon \ge \log n$ from Section 1.2 (Footnote 3) and concrete
non-degenerate joint-hypothesis non-vacuity witnesses.

The genuine Multi-Tape Probabilistic Turing Machine (`Cslib.Probability.IsPPTOn`) polynomial-time
realizations of Theorems 3.1 and 1.1 appear in `Papers.arxiv_2410_08170.PolyTime`.

## Main results

* `Papers.arxiv_2410_08170.thm_expectation_general`,
  `Papers.arxiv_2410_08170.thm_expectation`: Theorem 3.1, combining
  Lemma 3.2 and Lemma 3.9.
* `Papers.arxiv_2410_08170.amplified_whp_ge`: reusable Markov + independent-trial
  amplification theorem for any valid chooser and shortest-path-tree instantiation.
* `Papers.arxiv_2410_08170.thm_main_probabilistic`: Theorem 1.1 on
  arbitrary finite real-weighted graphs, succeeding with probability `≥ 1 - n ^ (-d)` for any
  polynomial exponent `d ≥ 1`.
* `Papers.arxiv_2410_08170.rpow_div_ge_log`: Section 1.2 Footnote 3 (`n ^ ε / ε ≥ log n`).
* `Papers.arxiv_2410_08170.witness_thm_expectation`,
  `Papers.arxiv_2410_08170.witness_thm_main`: concrete non-degenerate joint-hypothesis
  non-vacuity witnesses on a 4-vertex weighted graph.
-/

public section

namespace Papers.arxiv_2410_08170

open SimpleGraph
open scoped NNReal ENNReal

section TheoremExpectation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- General `(p, R)` form of Theorem 3.1: Algorithm 1 outputs a
spanning tree of diameter at most `2 * R * h` with probability at least `1 - (n - 1) * p ^ R`, and
has expected weight at most `(2 * R / p) * OPT_h`. -/
theorem thm_expectation_general {G : SimpleGraph V} {h : ℕ}
    (hG : HasLengthConstrainedSpanningTree G h) {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (r : V)
    {p : ℝ≥0} (hp0 : (0 : ℝ) < (p : ℝ)) (hp1 : p ≤ 1) (R : ℕ) :
    1 - ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ) ^ R ≤
      ((algStarsPMF G w r h p hp1 R).toOuterMeasure
        {H : SimpleGraph V |
          G.IsSpanningTree H ∧ H.ediam ≤ (2 * R * h : ℕ) ∧ H.diam ≤ 2 * R * h}).toReal ∧
    expectedWeight (algStarsPMF G w r h p hp1 R) w ≤
      (2 * (R : ℝ) / (p : ℝ)) * optWeight G w h :=
  ⟨lemma_randstarsfeasiblediameter_general hG w r p hp1 R,
   lemma_randstarscost_general hG hw r hp0 hp1 R⟩

/-- **Theorem 3.1** (`\label{thm:expectation}`, `main.tex:365–367`): for `0 < ε ≤ 1`, Algorithm 1
with `R = ⌈3 / ε⌉` rounds and sampling probability `p = n ^ (-ε)` finds a spanning tree of `G` with
diameter at most `2 * ⌈3 / ε⌉ * h ≤ (8 / ε) * h` with probability at least `1 - n ^ (-2)`, and
with expected weight at most `(8 * n ^ ε / ε) * OPT_h`. -/
theorem thm_expectation {G : SimpleGraph V} {h : ℕ}
    (hG : HasLengthConstrainedSpanningTree G h) {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (r : V)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 - ((Fintype.card V : ℝ) ^ (2 : ℕ))⁻¹ ≤
      ((algStarsPMF G w r h (algStarsProb V ε) (algStarsProb_le_one r hε0.le)
        (algStarsRoundCount ε)).toOuterMeasure
        {H : SimpleGraph V |
          G.IsSpanningTree H ∧
            H.ediam ≤ (2 * algStarsRoundCount ε * h : ℕ) ∧
            (H.diam : ℝ) ≤ (8 / ε) * (h : ℝ)}).toReal ∧
    expectedWeight
      (algStarsPMF G w r h (algStarsProb V ε) (algStarsProb_le_one r hε0.le)
        (algStarsRoundCount ε)) w ≤
      (8 * (Fintype.card V : ℝ) ^ ε / ε) * optWeight G w h :=
  ⟨lemma_randstarsfeasiblediameter hG w r hε0 hε1,
   lemma_randstarscost hG hw r hε0 hε1⟩

end TheoremExpectation

section Amplification

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Finite Markov inequality: if `f ≥ 0` everywhere and `E[f] ≤ B` with `B ≥ 0`, then
`Pr(f > 4 * B) ≤ 1 / 4` (including the degenerate case `B = 0`). -/
lemma markov_four_mul_le {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) {B : ℝ} (hB : 0 ≤ B)
    (hexp : ∑ a : α, (μ a).toReal * f a ≤ B) :
    (μ.toOuterMeasure {a : α | 4 * B < f a}).toReal ≤ 1 / 4 := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  simp only [Set.mem_ofPred_eq]
  by_cases hB0 : B = 0
  · subst hB0
    have hsum0 : ∑ a : α, (if 4 * (0 : ℝ) < f a then (μ a).toReal else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases hfa : 4 * (0 : ℝ) < f a
      · rw [ite_eq_left hfa]
        have hterm_le : (μ a).toReal * f a ≤ ∑ x : α, (μ x).toReal * f x :=
          Finset.single_le_sum (fun x _ => mul_nonneg ENNReal.toReal_nonneg (hf x))
            (Finset.mem_univ a)
        have hterm0 : (μ a).toReal * f a = 0 :=
          le_antisymm (hterm_le.trans hexp) (mul_nonneg ENNReal.toReal_nonneg (hf a))
        have hfpos : 0 < f a := by linarith
        exact (mul_eq_zero.mp hterm0).resolve_right hfpos.ne'
      · rw [ite_eq_right hfa]
    rw [hsum0]
    norm_num
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have hmul : (4 * B) * ∑ a : α, (if 4 * B < f a then (μ a).toReal else 0) ≤ B := by
      rw [Finset.mul_sum]
      calc
        ∑ a : α, (4 * B) * (if 4 * B < f a then (μ a).toReal else 0)
          ≤ ∑ a : α, (μ a).toReal * f a := by
            refine Finset.sum_le_sum fun a _ => ?_
            by_cases hfa : 4 * B < f a
            · rw [ite_eq_left hfa]
              nlinarith [ENNReal.toReal_nonneg (a := μ a)]
            · rw [ite_eq_right hfa, mul_zero]
              exact mul_nonneg ENNReal.toReal_nonneg (hf a)
        _ ≤ B := hexp
    have h4B : 0 < 4 * B := by positivity
    have : (∑ a : α, if 4 * B < f a then (μ a).toReal else 0) ≤ B / (4 * B) :=
      (le_div_iff₀' h4B).mpr hmul
    have hdiv : B / (4 * B) = 1 / 4 := by field_simp [hBpos.ne']
    linarith

omit [Fintype V] [DecidableEq V] in
/-- Product probability of all `k` independent draws landing in an event `E` equals
`(μ.toOuterMeasure E) ^ k`. -/
lemma toOuterMeasure_pi_forall {α : Type*} [Finite α] (μ : PMF α) (E : Set α) (k : ℕ) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin k => μ)).toOuterMeasure
      {x : Fin k → α | ∀ j : Fin k, x j ∈ E}).toReal =
      (μ.toOuterMeasure E).toReal ^ k := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  trans (∑ x : Fin k → α, ∏ j : Fin k, (if x j ∈ E then (μ (x j)).toReal else 0))
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : ∀ j : Fin k, x j ∈ E
    · have hx' : x ∈ {y : Fin k → α | ∀ j : Fin k, y j ∈ E} := hx
      rw [ite_eq_left hx', Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [ite_eq_left (hx j)]
    · have hx' : x ∉ {y : Fin k → α | ∀ j : Fin k, y j ∈ E} := hx
      rw [ite_eq_right hx']
      push Not at hx
      obtain ⟨j₀, hj₀⟩ := hx
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      rw [ite_eq_right hj₀]
  · rw [← Fintype.prod_sum (fun (_ : Fin k) (a : α) => if a ∈ E then (μ a).toReal else 0)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

omit [Fintype V] in
/-- Reusable high-probability amplification lemma: given `k` independent runs of a round
distribution `μ` with single-run deactivation failure at most `1 / 4` and expected BFS-tree weight
at most `B`, selecting the lightest deactivated run via `bestFeasibleTree` yields a spanning tree
of diameter at most `2 * R * h` and weight at most `4 * B` with probability at least
`1 - (1 / 2) ^ k`. -/
theorem amplified_whp_ge [Finite V] {G : SimpleGraph V} {h R : ℕ}
    {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (r : V)
    {μ : PMF (RoundState V)} {B : ℝ} (hB : 0 ≤ B)
    (hinv : ∀ st ∈ μ.support,
      r ∈ st.active ∧ st.subgraph ≤ G ∧
        ∀ u : V, ∃ s ∈ st.active, st.subgraph.edist u s ≤ (R * h : ℕ))
    (hfail_diam : (μ.toOuterMeasure {st : RoundState V | st.active ≠ {r}}).toReal ≤ 1 / 4)
    (hexp : expectedWeight (μ.map fun st => bfsForest st.subgraph r) w ≤ B)
    (k : ℕ) :
    1 - ((1 : ℝ) / 2) ^ k ≤
      (((Cslib.Probability.PMF.pi (fun _ : Fin k => μ)).map
        (bestFeasibleTree w r k)).toOuterMeasure
        {H : SimpleGraph V |
          G.IsSpanningTree H ∧
            H.ediam ≤ (2 * R * h : ℕ) ∧
            H.diam ≤ 2 * R * h ∧
            H.edgeWeightSum w ≤ 4 * B}).toReal := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype (RoundState V) := Fintype.ofFinite (RoundState V)
  have : Fintype (SimpleGraph V) := Fintype.ofFinite (SimpleGraph V)
  let Good : Set (RoundState V) :=
    {st : RoundState V | st.active = {r} ∧ (bfsForest st.subgraph r).edgeWeightSum w ≤ 4 * B}
  -- Bound `Pr(st ∉ Good) ≤ 1 / 2` via Markov's inequality + union bound.
  have hwt_exp :
      ∑ st : RoundState V, (μ st).toReal * (bfsForest st.subgraph r).edgeWeightSum w ≤ B := by
    rw [expectedWeight_eq_sum, Cslib.Probability.PMF.sum_map_mul] at hexp
    exact hexp
  have hmarkov :
      (μ.toOuterMeasure {st : RoundState V |
        4 * B < (bfsForest st.subgraph r).edgeWeightSum w}).toReal ≤ 1 / 4 :=
    markov_four_mul_le μ (fun st => edgeWeightSum_nonneg _ hw) hB hwt_exp
  have hbad_le : (μ.toOuterMeasure Goodᶜ).toReal ≤ 1 / 2 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hfail_diam hmarkov
    refine le_trans ?_ ((add_le_add hfail_diam hmarkov).trans (by norm_num))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun st _ => ?_
    have hnn : 0 ≤ (μ st).toReal := ENNReal.toReal_nonneg
    split_ifs with h0 h1 h2 h3
    · linarith
    · linarith
    · linarith
    · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Good, not_and_or, not_le] at h0
      simp only [Set.mem_ofPred_eq] at h1 h3
      rcases h0 with hne | hgt
      · exact (h1 hne).elim
      · exact (h3 hgt).elim
    · linarith
    · linarith
    · linarith
    · linarith
  -- Bound probability that all `k` independent runs fail by `(1 / 2) ^ k`.
  let μk := Cslib.Probability.PMF.pi (fun _ : Fin k => μ)
  let AllBad : Set (Fin k → RoundState V) := {runs | ∀ j : Fin k, runs j ∈ Goodᶜ}
  have hallbad_le : (μk.toOuterMeasure AllBad).toReal ≤ ((1 : ℝ) / 2) ^ k := by
    rw [toOuterMeasure_pi_forall μ Goodᶜ k]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hbad_le k
  -- Whenever at least one run is in `Good` (and `runs ∈ μk.support`), `bestFeasibleTree` succeeds.
  let Target : Set (SimpleGraph V) :=
    {H : SimpleGraph V |
      G.IsSpanningTree H ∧
        H.ediam ≤ (2 * R * h : ℕ) ∧
        H.diam ≤ 2 * R * h ∧
        H.edgeWeightSum w ≤ 4 * B}
  have hgood_sub :
      μk.toOuterMeasure AllBadᶜ ≤ (μk.map (bestFeasibleTree w r k)).toOuterMeasure Target := by
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun runs => ?_
    by_cases hsupp : runs ∈ μk.support
    · by_cases hmem : runs ∈ AllBadᶜ
      · have hex : ∃ j : Fin k, runs j ∈ Good := by
          simp only [Set.mem_compl_iff, AllBad, Set.mem_ofPred_eq, not_forall, not_not] at hmem
          exact hmem
        obtain ⟨j, hj_act, hj_wt⟩ := hex
        obtain ⟨j₀, hj₀_act, hbest_eq, hj₀_wt⟩ := exists_bestFeasibleTree_eq w r k runs hj_act
        have hj₀_supp : runs j₀ ∈ μ.support :=
          (Cslib.Probability.PMF.mem_support_pi_iff _ runs).mp hsupp j₀
        obtain ⟨_, hle, hdist⟩ := hinv (runs j₀) hj₀_supp
        have hconn : (runs j₀).subgraph.Connected := by
          have : Nonempty V := ⟨r⟩
          refine SimpleGraph.Connected.mk fun u v => ?_
          have hreach : ∀ x : V, (runs j₀).subgraph.Reachable r x := by
            intro x
            obtain ⟨s, hs, hdx⟩ := hdist x
            rw [hj₀_act, Finset.mem_singleton] at hs
            subst hs
            rw [SimpleGraph.edist_comm] at hdx
            exact SimpleGraph.reachable_of_edist_ne_top
              (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdx)
          exact (hreach u).symm.trans (hreach v)
        have hdiam := isSpanningTree_and_ediam_of_active_eq_singleton
          hle hdist hj₀_act (isBFSTree_bfsForest hconn r)
        have htarget : runs ∈ bestFeasibleTree w r k ⁻¹' Target := by
          simp only [Set.mem_preimage, Target, Set.mem_ofPred_eq, hbest_eq]
          exact ⟨hdiam.1, hdiam.2.1, hdiam.2.2, hj₀_wt.trans hj_wt⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem htarget]
      · rw [Set.indicator_of_notMem hmem]
        exact zero_le
    · have hzero : μk runs = 0 := by simpa [PMF.mem_support_iff] using hsupp
      rw [Set.indicator_apply, Set.indicator_apply, hzero]
      split_ifs <;> exact le_rfl
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μk AllBad
  have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hgood_sub
  linarith

/-- Number of independent trials `d * (⌊log₂ n⌋ + 1)` achieving failure probability `≤ n ^ (-d)`. -/
def algStarsTrialCount (n d : ℕ) : ℕ :=
  d * (Nat.log 2 n + 1)

lemma half_pow_trialCount_le {n d : ℕ} (hn : 1 ≤ n) :
    ((1 : ℝ) / 2) ^ algStarsTrialCount n d ≤ ((n : ℝ) ^ d)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hle : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt.le
  have hpow : (n : ℝ) ^ d ≤ (2 : ℝ) ^ (algStarsTrialCount n d) := by
    calc
      (n : ℝ) ^ d ≤ ((2 : ℝ) ^ (Nat.log 2 n + 1)) ^ d :=
        pow_le_pow_left₀ hn_pos.le hle d
      _ = (2 : ℝ) ^ (algStarsTrialCount n d) := by
        rw [← pow_mul, algStarsTrialCount, mul_comm]
  have hinv := inv_anti₀ (pow_pos hn_pos d) hpow
  simpa [one_div, inv_pow] using hinv

/-- **Theorem 1.1** (`\label{thm:main}`, `main.tex:273–275` & `369`): on any `n`-vertex weighted
graph (`n ≥ 2`) admitting a length-constrained spanning tree of diameter at most `h`, for any
`0 < ε ≤ 1` and any polynomial high-probability exponent `d : ℕ`, running `d * (⌊log₂ n⌋ + 1)`
independent trials of Algorithm 1 (`algStarsAmplifiedPMF`) outputs with probability at least
`1 - n ^ (-d)` a spanning tree of `G` with:
- diameter at most `2 * ⌈3 / ε⌉ * h ≤ (8 / ε) * h` (`O(1 / ε)` length slack), and
- weight at most `(32 * n ^ ε / ε) * OPT_h` (`O(n ^ ε / ε)` approximation). -/
theorem thm_main_probabilistic {G : SimpleGraph V} {h : ℕ}
    (hG : HasLengthConstrainedSpanningTree G h) {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (r : V)
    (hn : 2 ≤ Fintype.card V) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (d : ℕ) :
    1 - ((Fintype.card V : ℝ) ^ d)⁻¹ ≤
      ((algStarsAmplifiedPMF G w r h (algStarsProb V ε) (algStarsProb_le_one r hε0.le)
        (algStarsRoundCount ε) (algStarsTrialCount (Fintype.card V) d)).toOuterMeasure
        {H : SimpleGraph V |
          G.IsSpanningTree H ∧
            H.ediam ≤ (2 * algStarsRoundCount ε * h : ℕ) ∧
            (H.diam : ℝ) ≤ (8 / ε) * (h : ℝ) ∧
            H.edgeWeightSum w ≤ (32 * (Fintype.card V : ℝ) ^ ε / ε) * optWeight G w h}).toReal := by
  let p := algStarsProb V ε
  let hp1 := algStarsProb_le_one r hε0.le
  let R := algStarsRoundCount ε
  let k := algStarsTrialCount (Fintype.card V) d
  let B : ℝ := (8 * (Fintype.card V : ℝ) ^ ε / ε) * optWeight G w h
  have hB : 0 ≤ B := by
    refine mul_nonneg ?_ (optWeight_nonneg hG hw)
    have hn_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    exact div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hn_nn _)) hε0.le
  have hfail_diam :
      ((algStarsRoundsPMF G w r h p hp1 R).toOuterMeasure
        {st : RoundState V | st.active ≠ {r}}).toReal ≤ 1 / 4 := by
    rw [algStarsRoundsPMF_eq]
    have h1 := prob_not_allDeactivated_roundsWith_le
      (minHopWalkGraph G w h) (nearestSampled G w h) r p hp1 R
    have h2 : ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ) ^ R ≤
        ((Fintype.card V : ℝ) ^ (2 : ℕ))⁻¹ := by
      simpa [p, R] using deactivation_failure_bound (by omega : 1 ≤ Fintype.card V) hε0
    have h3 : ((Fintype.card V : ℝ) ^ (2 : ℕ))⁻¹ ≤ 1 / 4 := by
      have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
      have hsq : (4 : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 : ℕ) := by nlinarith
      simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 4) hsq
    linarith
  have hexp : expectedWeight ((algStarsRoundsPMF G w r h p hp1 R).map fun st =>
      bfsForest st.subgraph r) w ≤ B := by
    have heq : (algStarsRoundsPMF G w r h p hp1 R).map (fun st => bfsForest st.subgraph r) =
        algStarsPMF G w r h p hp1 R := by
      rw [algStarsPMF_eq, algStarsWithPMF_eq_map, algStarsRoundsPMF_eq]
    rw [heq]
    exact lemma_randstarscost hG hw r hε0 hε1
  have hamp := amplified_whp_ge (G := G) (h := h) (R := R) hw r hB
    (fun st hst => by
      rw [algStarsRoundsPMF_eq] at hst
      exact roundState_invariant_with
        (minHopWalkGraph_le G w h)
        (fun u v => edist_minHopWalkGraph_le (hG.edist_le u v) w)
        (fun _ hS u => nearestSampled_mem hS u)
        r p hp1 R st hst)
    hfail_diam hexp k
  have h4B : 4 * B = (32 * (Fintype.card V : ℝ) ^ ε / ε) * optWeight G w h := by
    simp only [B]
    ring
  have hsub :
      ((Cslib.Probability.PMF.pi (fun _ : Fin k => algStarsRoundsPMF G w r h p hp1 R)).map
        (bestFeasibleTree w r k)).toOuterMeasure
        {H : SimpleGraph V |
          G.IsSpanningTree H ∧ H.ediam ≤ (2 * R * h : ℕ) ∧ H.diam ≤ 2 * R * h ∧
            H.edgeWeightSum w ≤ 4 * B} ≤
      (algStarsAmplifiedPMF G w r h p hp1 R k).toOuterMeasure
        {H : SimpleGraph V |
          G.IsSpanningTree H ∧ H.ediam ≤ (2 * R * h : ℕ) ∧
            (H.diam : ℝ) ≤ (8 / ε) * (h : ℝ) ∧
            H.edgeWeightSum w ≤ (32 * (Fintype.card V : ℝ) ^ ε / ε) * optWeight G w h} := by
    rw [algStarsAmplifiedPMF_eq_map]
    refine MeasureTheory.OuterMeasure.mono _ fun H hH => ?_
    refine ⟨hH.1, hH.2.1, ?_, h4B ▸ hH.2.2.2⟩
    have h1 : (H.diam : ℝ) ≤ (2 * (R : ℝ)) * (h : ℝ) := by exact_mod_cast hH.2.2.1
    exact h1.trans (mul_le_mul_of_nonneg_right (two_mul_roundCount_le hε0 hε1) (Nat.cast_nonneg h))
  have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hsub
  have hpow := half_pow_trialCount_le (n := Fintype.card V) (d := d) (by omega)
  linarith

end Amplification

section FootnoteLowerBound

/-- **Section 1.2 Footnote 3** (`main.tex:308`): for every `n ≥ 1` and `ε > 0`,
`log n ≤ n ^ ε / ε`. In particular, Kapoor–Sarwat's `O(n ^ ε / ε)` length slack is always
`Ω(log n)` regardless of `ε > 0`. -/
theorem rpow_div_ge_log {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    Real.log (n : ℝ) ≤ (n : ℝ) ^ ε / ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hexp : ε * Real.log (n : ℝ) + 1 ≤ Real.exp (ε * Real.log (n : ℝ)) :=
    Real.add_one_le_exp (ε * Real.log (n : ℝ))
  have hrpow : (n : ℝ) ^ ε = Real.exp (ε * Real.log (n : ℝ)) := by
    rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  rw [hrpow, le_div_iff₀ hε]
  linarith

end FootnoteLowerBound

section NonVacuityWitness

/-- Concrete non-degenerate 4-vertex complete graph `K_4` on `Fin 4` used to witness joint
satisfiability of all headline theorem hypotheses. -/
def witnessGraph : SimpleGraph (Fin 4) := ⊤

/-- Non-uniform strictly positive edge weights on `witnessGraph`: `w({u, v}) = u + v + 1`. -/
def witnessWeight (e : Sym2 (Fin 4)) : ℝ :=
  Sym2.lift ⟨fun u v : Fin 4 => (u.1 + v.1 + 1 : ℝ), fun u v => by ring⟩ e

lemma witnessWeight_nonneg (e : Sym2 (Fin 4)) : 0 ≤ witnessWeight e := by
  induction e using Sym2.ind with
  | _ u v =>
    change (0 : ℝ) ≤ (u.1 + v.1 + 1 : ℝ)
    positivity

lemma witnessWeight_ge_one (e : Sym2 (Fin 4)) : 1 ≤ witnessWeight e := by
  induction e using Sym2.ind with
  | _ u v =>
    change (1 : ℝ) ≤ (u.1 + v.1 + 1 : ℝ)
    have hu : (0 : ℝ) ≤ (u.1 : ℝ) := Nat.cast_nonneg _
    have hv : (0 : ℝ) ≤ (v.1 : ℝ) := Nat.cast_nonneg _
    linarith

/-- Star spanning tree on `Fin 4` centered at `0` (diameter 2, 3 edges). -/
def witnessStarTree : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

lemma witnessStarTree_isLengthConstrained :
    IsLengthConstrainedSpanningTree witnessGraph 2 witnessStarTree := by
  classical
  rw [isLengthConstrainedSpanningTree_iff]
  have hle : witnessStarTree ≤ witnessGraph := fun u v huv => by
    change u ≠ v
    rcases huv with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
    · exact hne.symm
    · exact hne
  have hconn : witnessStarTree.Connected := by
    refine SimpleGraph.Connected.mk fun u v => ?_
    have h0 : ∀ x : Fin 4, witnessStarTree.Reachable 0 x := fun x => by
      by_cases hx : x = 0
      · subst hx; exact Reachable.refl _
      · exact ⟨(show witnessStarTree.Adj 0 x from Or.inl ⟨rfl, hx⟩).toWalk⟩
    exact (h0 u).symm.trans (h0 v)
  have hcard : witnessStarTree.edgeFinset.card = 3 := by
    have hset : witnessStarTree.edgeFinset =
        {s((0 : Fin 4), 1), s((0 : Fin 4), 2), s((0 : Fin 4), 3)} := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, witnessStarTree]
        fin_cases u <;> fin_cases v <;> decide
    rw [hset]
    decide
  have htree : witnessStarTree.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hc1 : Nat.card witnessStarTree.edgeSet = witnessStarTree.edgeFinset.card := by
      rw [← witnessStarTree.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hc1, hcard, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hdiam : witnessStarTree.ediam ≤ (2 : ℕ) := by
    rw [SimpleGraph.ediam_le_iff]
    intro u v
    have hd0 : ∀ x : Fin 4, witnessStarTree.edist 0 x ≤ 1 := fun x => by
      by_cases hx : x = 0
      · subst hx; simp
      · exact SimpleGraph.edist_le (show witnessStarTree.Adj 0 x from Or.inl ⟨rfl, hx⟩).toWalk
    calc
      witnessStarTree.edist u v
        ≤ witnessStarTree.edist u 0 + witnessStarTree.edist 0 v := SimpleGraph.edist_triangle
      _ = witnessStarTree.edist 0 u + witnessStarTree.edist 0 v := by rw [SimpleGraph.edist_comm]
      _ ≤ 1 + 1 := add_le_add (hd0 u) (hd0 v)
      _ = (2 : ℕ) := by norm_cast
  exact ⟨⟨hle, htree⟩, hdiam⟩

/-- Non-degeneracy: `OPT_2 ≥ 3 > 0` on the concrete 4-vertex witness graph. -/
theorem witness_optWeight_ge_three :
    (3 : ℝ) ≤ optWeight witnessGraph witnessWeight 2 := by
  classical
  have hG : HasLengthConstrainedSpanningTree witnessGraph 2 :=
    witnessStarTree_isLengthConstrained.has
  obtain ⟨Topt, hTopt, hTopt_wt⟩ := exists_optSpanningTree hG witnessWeight
  rw [← hTopt_wt, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  have hcard : Topt.edgeFinset.card = 3 := by
    have htree := (SimpleGraph.isTree_iff_connected_and_card (G := Topt)).mp hTopt.isTree
    have hc1 : Nat.card Topt.edgeSet = Topt.edgeFinset.card := by
      rw [← Topt.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hc1, Nat.card_eq_fintype_card, Fintype.card_fin] at htree
    omega
  calc
    (3 : ℝ) = ∑ _e ∈ Topt.edgeFinset, (1 : ℝ) := by
      simp [hcard]
    _ ≤ ∑ e ∈ Topt.edgeFinset, witnessWeight e :=
      Finset.sum_le_sum fun e _ => witnessWeight_ge_one e

/-- Concrete non-vacuity witness for Theorem 3.1 on `witnessGraph`
(`n = 4`, `h = 2`, `ε = 1 / 2`, `r = 0`). -/
theorem witness_thm_expectation :
    1 - ((Fintype.card (Fin 4) : ℝ) ^ (2 : ℕ))⁻¹ ≤
      ((algStarsPMF witnessGraph witnessWeight 0 2 (algStarsProb (Fin 4) (1 / 2))
        (algStarsProb_le_one (0 : Fin 4) (by norm_num))
        (algStarsRoundCount (1 / 2))).toOuterMeasure
        {H : SimpleGraph (Fin 4) |
          witnessGraph.IsSpanningTree H ∧
            H.ediam ≤ (2 * algStarsRoundCount (1 / 2) * 2 : ℕ) ∧
            (H.diam : ℝ) ≤ (8 / (1 / 2 : ℝ)) * (2 : ℝ)}).toReal ∧
    expectedWeight
      (algStarsPMF witnessGraph witnessWeight 0 2 (algStarsProb (Fin 4) (1 / 2))
        (algStarsProb_le_one (0 : Fin 4) (by norm_num))
        (algStarsRoundCount (1 / 2))) witnessWeight ≤
      (8 * (Fintype.card (Fin 4) : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) *
        optWeight witnessGraph witnessWeight 2 :=
  thm_expectation witnessStarTree_isLengthConstrained.has witnessWeight_nonneg 0
    (by norm_num) (by norm_num)

/-- Concrete non-vacuity witness for Theorem 1.1 on `witnessGraph`
(`n = 4`, `h = 2`, `ε = 1 / 2`, `r = 0`, `d = 2`). -/
theorem witness_thm_main :
    1 - ((Fintype.card (Fin 4) : ℝ) ^ (2 : ℕ))⁻¹ ≤
      ((algStarsAmplifiedPMF witnessGraph witnessWeight 0 2 (algStarsProb (Fin 4) (1 / 2))
        (algStarsProb_le_one (0 : Fin 4) (by norm_num))
        (algStarsRoundCount (1 / 2))
        (algStarsTrialCount (Fintype.card (Fin 4)) 2)).toOuterMeasure
        {H : SimpleGraph (Fin 4) |
          witnessGraph.IsSpanningTree H ∧
            H.ediam ≤ (2 * algStarsRoundCount (1 / 2) * 2 : ℕ) ∧
            (H.diam : ℝ) ≤ (8 / (1 / 2 : ℝ)) * (2 : ℝ) ∧
            H.edgeWeightSum witnessWeight ≤
              (32 * (Fintype.card (Fin 4) : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) *
                optWeight witnessGraph witnessWeight 2}).toReal :=
  thm_main_probabilistic witnessStarTree_isLengthConstrained.has witnessWeight_nonneg 0
    (by decide) (by norm_num) (by norm_num) 2

end NonVacuityWitness

end Papers.arxiv_2410_08170
