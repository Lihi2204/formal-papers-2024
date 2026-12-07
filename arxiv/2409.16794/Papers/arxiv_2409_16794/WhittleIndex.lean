module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, Amira
   Alloum, Touraj Soleymani, "Optimal Denial-of-Service Attacks Against Partially-Observable
   Real-Time Monitoring Systems", arXiv:2409.16794 (v2), https://arxiv.org/abs/2409.16794.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16794.BellmanThreshold
public import Papers.arxiv_2409_16794.SingleSourceOptimal

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Whittle Passive Sets, Indexability, and Triangular Quotient Inequality

This module formalizes the passive sets, indexability, and triangular quotient inequality for each
single-source EAoII subsystem under standard Lean axioms (`main.tex`,
`arXiv:2409.16794v2`, Section 3.3). It establishes equivalence between the Bellman-advantage passive
condition, the steady-state threshold maximization condition, and the intersection sequence
`intersectionLambda`, proves Proposition 4 (indexability from decreasing active probabilities),
and proves Lemma 6 (the triangular quotient inequality used in Theorem 3, formalized alongside
Algorithm 1 and Lemma 5 in `Papers/arxiv_2409_16794/WhittleAlgorithm.lean`).

## Main declarations

* `Papers.arxiv_2409_16794.passiveStates`, `Papers.arxiv_2409_16794.strictPassiveStates`,
  `Papers.arxiv_2409_16794.mem_passiveStates_iff`,
  `Papers.arxiv_2409_16794.mem_strictPassiveStates_iff`,
  `Papers.arxiv_2409_16794.mem_passiveStates_iff_bellmanAdvantage`,
  `Papers.arxiv_2409_16794.mem_strictPassiveStates_iff_bellmanAdvantage`,
  `Papers.arxiv_2409_16794.bellmanThreshold_eq_optimalThreshold`: characterization of optimal
  passive and strictly passive states via `intersectionLambda` and `bellmanAdvantage`.
* `Papers.arxiv_2409_16794.IsIndexable`, `Papers.arxiv_2409_16794.whittleIndex`,
  `Papers.arxiv_2409_16794.thresholdPassiveSet`,
  `Papers.arxiv_2409_16794.avgActiveTime_succ_sub`,
  `Papers.arxiv_2409_16794.isIndexable_of_strictAnti`,
  `Papers.arxiv_2409_16794.isIndexable_passiveStates`,
  `Papers.arxiv_2409_16794.isIndexable_strictPassiveStates`: Definition 2–3 and Proposition 4.
* `Papers.arxiv_2409_16794.quotient_ge_succ_of_strictMono_slope`,
  `Papers.arxiv_2409_16794.quotient_gt_succ_of_strictMono_slope`,
  `Papers.arxiv_2409_16794.avgEAoII_quotient_ge_succ`,
  `Papers.arxiv_2409_16794.avgEAoII_quotient_gt_succ`: general and EAoII Lemma 6.

## Source correspondence

* `main.tex` (`arXiv:2409.16794v2`), Section 3.3:
  * `\label{def:Whitt_index}`, `\label{eq:exp-WI}`: `passiveStates`, `strictPassiveStates`,
    `IsIndexable`, `whittleIndex`.
  * Proposition 4 (`main.tex:626-637`): `avgActiveTime_succ_sub`, `isIndexable_of_strictAnti`,
    `isIndexable_passiveStates`, `isIndexable_strictPassiveStates`.
  * Lemma 6 (`\label{lem:th_triangulaire}`,
    `main.tex:668-702`): `quotient_ge_succ_of_strictMono_slope`,
    `quotient_gt_succ_of_strictMono_slope`, `avgEAoII_quotient_ge_succ`,
    `avgEAoII_quotient_gt_succ`.

## Formalization Notes

None in this module (Algorithm 1 and Lemma 5 interval discrepancies are formalized in
`Papers/arxiv_2409_16794/WhittleAlgorithm.lean` and
`Papers/arxiv_2409_16794/MultiSourcePolicy.lean`).
-/

public section

namespace Papers.arxiv_2409_16794

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

section PassiveSetsAndBellmanBridge

/-- Set `D(W)` of EAoII state indices `k : ℕ` where the passive action (`d = false`) is optimal
for the steady-state threshold problem at subsidy/penalty `W` (`main.tex:615-617`), formalized via
existence of an optimal threshold `n : ℕ∞` strictly above `k`. -/
def passiveStates (p q r W : ℝ) : Set ℕ :=
  {k : ℕ |
    ∃ n : ℕ∞,
      (∀ m : ℕ∞, thresholdSteadyReward p q r W m ≤ thresholdSteadyReward p q r W n) ∧
        (k : ℕ∞) < n}

/-- Definitional formula for `passiveStates`. -/
lemma passiveStates_def (p q r W : ℝ) :
    passiveStates p q r W =
      {k : ℕ |
        ∃ n : ℕ∞,
          (∀ m : ℕ∞, thresholdSteadyReward p q r W m ≤ thresholdSteadyReward p q r W n) ∧
            (k : ℕ∞) < n} := by
  rfl

/-- Membership unfolding for `passiveStates`. -/
@[simp, grind =]
lemma mem_passiveStates (p q r W : ℝ) (k : ℕ) :
    k ∈ passiveStates p q r W ↔
      ∃ n : ℕ∞,
        (∀ m : ℕ∞, thresholdSteadyReward p q r W m ≤ thresholdSteadyReward p q r W n) ∧
          (k : ℕ∞) < n := by
  rfl

/-- Set of EAoII state indices `k : ℕ` where the canonical minimal optimal threshold policy
`thresholdPolicy (optimalThreshold p q r W)` strictly selects the passive action (`false`). -/
noncomputable def strictPassiveStates (p q r W : ℝ) : Set ℕ :=
  {k : ℕ | thresholdPolicy (optimalThreshold p q r W) k = false}

/-- Definitional formula for `strictPassiveStates`. -/
lemma strictPassiveStates_def (p q r W : ℝ) :
    strictPassiveStates p q r W =
      {k : ℕ | thresholdPolicy (optimalThreshold p q r W) k = false} := by
  rfl

/-- Membership unfolding for `strictPassiveStates`. -/
@[simp, grind =]
lemma mem_strictPassiveStates (p q r W : ℝ) (k : ℕ) :
    k ∈ strictPassiveStates p q r W ↔ thresholdPolicy (optimalThreshold p q r W) k = false := by
  rfl

private lemma succ_le_sInf_natCast {f : ℕ → ℝ} (hf : Monotone f) {c : ℝ} {k : ℕ}
    (hk : f k < c) :
    ((k + 1 : ℕ) : ℕ∞) ≤ sInf ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | c ≤ f m}) := by
  refine le_sInf ?_
  rintro _ ⟨m, hm, rfl⟩
  rw [Set.mem_ofPred_eq] at hm
  refine Nat.cast_le.mpr ?_
  by_contra hmk
  exact not_lt_of_ge (le_trans hm (hf (by omega : m ≤ k))) hk

/-- Characterization of `passiveStates p q r W`: passive action is optimal at state `k` iff
`intersectionLambda p q r k ≤ W`. -/
theorem mem_passiveStates_iff {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (W : ℝ) (k : ℕ) :
    k ∈ passiveStates p q r W ↔ intersectionLambda p q r k ≤ W := by
  have hsm := intersectionLambda_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁
  constructor
  · rintro ⟨n, hn_max, hkn⟩
    by_contra hlt
    have hW_lt : W < intersectionLambda p q r k := lt_of_not_ge hlt
    by_cases h0 : W ≤ intersectionLambda p q r 0
    · rcases eq_or_lt_of_le h0 with rfl | hW0
      · have hk0 : 0 < k := by
          by_contra hk0
          obtain rfl : k = 0 := Nat.eq_zero_of_not_pos hk0
          exact lt_irrefl _ hW_lt
        have hn2 : (2 : ℕ∞) ≤ n := by
          have h1k : (1 : ℕ∞) ≤ (k : ℕ∞) := Nat.cast_le.mpr hk0
          exact (Order.add_one_le_of_lt hkn).trans' (by norm_cast; omega)
        have hlt0 := steadyReward_lt_zero_of_le_of_two_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ le_rfl hn2
        exact not_lt_of_ge (hn_max 0) hlt0
      · have hn0 : n ≠ 0 := fun h ↦ by simp [h] at hkn
        have hlt0 := steadyReward_lt_zero_of_lt hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hW0 hn0
        exact not_lt_of_ge (hn_max 0) hlt0
    · have hex : ∃ j : ℕ, W ≤ intersectionLambda p q r (j + 1) := by
        rcases eq_or_ne k 0 with rfl | hkne
        · exact False.elim (h0 hW_lt.le)
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkne
          exact ⟨m, hW_lt.le⟩
      classical
      let j := Nat.find hex
      have hj_le : W ≤ intersectionLambda p q r (j + 1) := Nat.find_spec hex
      have hj_gt : intersectionLambda p q r j < W := by
        rcases eq_or_ne j 0 with hj0 | hjne
        · exact hj0 ▸ lt_of_not_ge h0
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hjne
          exact hm ▸ lt_of_not_ge (Nat.find_min hex (show m < j by omega))
      have hk_ge : j + 1 ≤ k := by
        by_contra hlt_k
        have hkj : k ≤ j := by omega
        exact not_lt_of_ge (le_trans (hsm.monotone hkj) hj_gt.le) hW_lt
      rcases eq_or_lt_of_le hk_ge with h_eq | h_lt
      · subst h_eq
        have hW_lt' : W < intersectionLambda p q r (j + 1) := hW_lt
        have hn_ne : n ≠ ((j + 1 : ℕ) : ℕ∞) := ne_of_gt hkn
        have hlt_j1 := steadyReward_lt_succ_of_mem_Ioo hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hj_gt hW_lt' hn_ne
        exact not_lt_of_ge (hn_max ((j + 1 : ℕ) : ℕ∞)) hlt_j1
      · have hn3 : ((j + 3 : ℕ) : ℕ∞) ≤ n := by
          have hk2 : ((j + 2 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := Nat.cast_le.mpr h_lt
          have hkn1 : ((k + 1 : ℕ) : ℕ∞) ≤ n := by
            cases n with
            | top => exact le_top
            | coe m => exact Nat.cast_le.mpr (Nat.cast_lt.mp hkn)
          exact le_trans (by norm_cast; omega) hkn1
        have hlt_j1 :=
          steadyReward_lt_succ_of_mem_Ioc_of_add_three_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hj_le hn3
        exact not_lt_of_ge (hn_max ((j + 1 : ℕ) : ℕ∞)) hlt_j1
  · intro hlam
    rcases eq_or_lt_of_le hlam with rfl | hlt
    · refine ⟨((k + 1 : ℕ) : ℕ∞), fun m ↦ ?_, by norm_cast; omega⟩
      have heq := thresholdSteadyReward_intersectionLambda (r := r) hp₀ hp₁ hq₀ hq₁ k
      rw [← heq]
      rcases eq_or_ne k 0 with rfl | hkne
      · exact steadyReward_le_zero_of_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ le_rfl m
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkne
        exact steadyReward_le_succ_of_mem_Ioc hp₀ hp₁ hq₀ hq₁ hr₀ hr₁
          (hsm (Nat.lt_succ_self j)) le_rfl m
    · refine ⟨optimalThreshold p q r W,
        fun m ↦ steadyReward_le_optimalThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W m, ?_⟩
      have hlb : ((k + 1 : ℕ) : ℕ∞) ≤ optimalThreshold p q r W := by
        rw [optimalThreshold_def]
        exact succ_le_sInf_natCast hsm.monotone hlt
      exact lt_of_lt_of_le (by norm_cast; omega) hlb

/-- Characterization of `strictPassiveStates p q r W`: `thresholdPolicy (optimalThreshold ...)`
is passive at state `k` iff `intersectionLambda p q r k < W`. -/
theorem mem_strictPassiveStates_iff {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (W : ℝ) (k : ℕ) :
    k ∈ strictPassiveStates p q r W ↔ intersectionLambda p q r k < W := by
  have hsm := intersectionLambda_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁
  rw [mem_strictPassiveStates, thresholdPolicy_apply, decide_eq_false_iff_not, not_le]
  constructor
  · intro hk
    by_contra hle
    exact not_le_of_gt hk (by rw [optimalThreshold_def]; exact sInf_le ⟨k, not_lt.mp hle, rfl⟩)
  · intro hlt
    have hlb : ((k + 1 : ℕ) : ℕ∞) ≤ optimalThreshold p q r W := by
      rw [optimalThreshold_def]
      exact succ_le_sInf_natCast hsm.monotone hlt
    exact lt_of_lt_of_le (by norm_cast; omega) hlb

private lemma thresholdSteadyReward_sub_bellmanGain {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (lam : ℝ) (n : ℕ∞) :
    (∀ i : ℕ, bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam +
        bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam i =
      averageQValue (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam
        (bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) i (thresholdPolicy n i)) ↔
      thresholdSteadyReward p q r lam n = bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam := by
  let θ := bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam
  let V := bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam
  let π := thresholdPolicy n
  let Q := averageQValue (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam V
  let Δ : ℕ → ℝ := fun i ↦ θ + V i - Q i (π i)
  have hΔ_nonneg (i : ℕ) : 0 ≤ Δ i := by
    have hacoe := satisfiesACOE_bellman hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam i
    have hle : Q i (π i) ≤
        averageBellmanOp (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁)
          lam V i := by
      rw [averageBellmanOp_bool_apply]
      cases π i
      · exact le_max_left _ _
      · exact le_max_right _ _
    dsimp only [Δ]; linarith
  have hu_sum := summable_thresholdProb hp₀ hp₁ hq₀ hq₁ n
  have hV_bdd : ∀ i, |V i| ≤ ‖V‖ := fun i ↦ Real.norm_eq_abs (V i) ▸ V.norm_coe_le_norm i
  have hV_sum : Summable (fun i : ℕ ↦ thresholdProb p q n i * V i) := by
    refine (hu_sum.mul_right ‖V‖).of_norm_bounded fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (thresholdProb_nonneg hp₀ hp₁ hq₀ hq₁ n i)]
    exact mul_le_mul_of_nonneg_left (hV_bdd i) (thresholdProb_nonneg hp₀ hp₁ hq₀ hq₁ n i)
  have hKV_eq (i : ℕ) :
      thresholdProb p q n i * jammingExpOp hp₀ hp₁ hq₀ hq₁ (π i) V i =
        thresholdProb p q n (i + 1) * V (i + 1) := by
    have hV0 : V 0 = 0 := bellmanPotential_zero hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam
    have hK : jammingExpOp hp₀ hp₁ hq₀ hq₁ (π i) V i =
        (1 - activeResetProb p q n i) * V (i + 1) := by
      rw [activeResetProb_apply]
      change jammingExpOp hp₀ hp₁ hq₀ hq₁ (thresholdPolicy n i) V i =
        (1 - if thresholdPolicy n i then p * (1 - q) else p) * V (i + 1)
      cases hπ : thresholdPolicy n i <;> simp [hV0]
    rw [hK, ← mul_assoc, mul_comm (thresholdProb p q n i), ← thresholdProb_succ]
  have hKV_sum : Summable (fun i : ℕ ↦
      thresholdProb p q n i * jammingExpOp hp₀ hp₁ hq₀ hq₁ (π i) V i) := by
    simp_rw [hKV_eq]
    exact (summable_nat_add_iff 1).mpr hV_sum
  have hKV_tsum :
      (∑' i : ℕ, thresholdProb p q n i * jammingExpOp hp₀ hp₁ hq₀ hq₁ (π i) V i) =
        ∑' i : ℕ, thresholdProb p q n i * V i := by
    simp_rw [hKV_eq]
    have h0 : thresholdProb p q n 0 * V 0 = 0 := by
      rw [bellmanPotential_zero hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam, mul_zero]
    rw [hV_sum.tsum_eq_zero_add, h0, zero_add]
  have heaoii_sum : Summable (fun i : ℕ ↦ thresholdProb p q n i * eaoii r i) := by
    refine (hu_sum.mul_right (1 / (2 * r))).of_norm_bounded fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (thresholdProb_nonneg hp₀ hp₁ hq₀ hq₁ n i),
      abs_of_nonneg (eaoii_nonneg hr₀ hr₁ i)]
    exact mul_le_mul_of_nonneg_left (eaoii_le hr₀ hr₁ i)
      (thresholdProb_nonneg hp₀ hp₁ hq₀ hq₁ n i)
  have hact_sum : Summable (fun i : ℕ ↦
      thresholdProb p q n i * (if π i then (1 : ℝ) else 0)) := by
    refine (hu_sum.mul_right 1).of_norm_bounded fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (thresholdProb_nonneg hp₀ hp₁ hq₀ hq₁ n i)]
    refine mul_le_mul_of_nonneg_left ?_ (thresholdProb_nonneg hp₀ hp₁ hq₀ hq₁ n i)
    split_ifs <;> norm_num
  have hR_sum : Summable (fun i : ℕ ↦
      thresholdProb p q n i * singleStepReward r lam i (π i)) := by
    have hfn : (fun i : ℕ ↦ thresholdProb p q n i * singleStepReward r lam i (π i)) =
        fun i ↦ thresholdProb p q n i * eaoii r i -
          lam * (thresholdProb p q n i * (if π i then (1 : ℝ) else 0)) := by
      ext i; rw [singleStepReward_apply]; ring
    rw [hfn]
    exact heaoii_sum.sub (hact_sum.mul_left lam)
  have hR_tsum :
      (∑' i : ℕ, thresholdProb p q n i * singleStepReward r lam i (π i)) =
        thresholdSteadyReward p q r lam n := by
    have hfn : (fun i : ℕ ↦ thresholdProb p q n i * singleStepReward r lam i (π i)) =
        fun i ↦ thresholdProb p q n i * eaoii r i -
          lam * (thresholdProb p q n i * (if π i then (1 : ℝ) else 0)) := by
      ext i; rw [singleStepReward_apply]; ring
    rw [hfn, heaoii_sum.tsum_sub (hact_sum.mul_left lam), tsum_mul_left,
      thresholdSteadyReward_apply, avgEAoII_def, avgActiveTime_def]
  have hΔ_eq (i : ℕ) : thresholdProb p q n i * Δ i =
      (thresholdProb p q n i * θ + thresholdProb p q n i * V i) -
        (thresholdProb p q n i * singleStepReward r lam i (π i) +
          thresholdProb p q n i * jammingExpOp hp₀ hp₁ hq₀ hq₁ (π i) V i) := by
    dsimp only [Δ, Q]
    rw [averageQValue_apply, actionCost_apply, singleStepReward_apply]
    ring
  have hΔ_sum : Summable (fun i : ℕ ↦ thresholdProb p q n i * Δ i) := by
    simp_rw [hΔ_eq]
    exact ((hu_sum.mul_right θ).add hV_sum).sub (hR_sum.add hKV_sum)
  have hΔ_tsum :
      (∑' i : ℕ, thresholdProb p q n i * Δ i) = θ - thresholdSteadyReward p q r lam n := by
    simp_rw [hΔ_eq]
    rw [((hu_sum.mul_right θ).add hV_sum).tsum_sub (hR_sum.add hKV_sum),
      (hu_sum.mul_right θ).tsum_add hV_sum, hR_sum.tsum_add hKV_sum,
      tsum_mul_right, tsum_thresholdProb_eq_one hp₀ hp₁ hq₀ hq₁ n, one_mul,
      hKV_tsum, hR_tsum]
    ring
  constructor
  · intro hpoiss
    have h0 : ∀ i : ℕ, thresholdProb p q n i * Δ i = 0 := fun i ↦ by
      have hi := hpoiss i
      dsimp only [Δ, Q, π, θ, V] at hi ⊢
      rw [hi, sub_self, mul_zero]
    have hsum0 : (∑' i : ℕ, thresholdProb p q n i * Δ i) = 0 := by simp [h0]
    rw [hΔ_tsum] at hsum0
    linarith
  · intro heq i
    have hsum0 : (∑' i : ℕ, thresholdProb p q n i * Δ i) = 0 := by
      rw [hΔ_tsum, heq, sub_self]
    have hi0 : thresholdProb p q n i * Δ i = 0 :=
      le_antisymm
        ((hΔ_sum.le_tsum i fun j _ ↦
          mul_nonneg (thresholdProb_nonneg hp₀ hp₁ hq₀ hq₁ n j) (hΔ_nonneg j)).trans_eq hsum0)
        (mul_nonneg (thresholdProb_nonneg hp₀ hp₁ hq₀ hq₁ n i) (hΔ_nonneg i))
    have hupos := (thresholdProb_pos hp₀ hp₁ hq₀ hq₁ n i).ne'
    have hΔ0 : Δ i = 0 := (mul_eq_zero.mp hi0).resolve_left hupos
    dsimp only [Δ, Q, π, θ, V] at hΔ0
    linarith

/-- Equivalence between `passiveStates p q r W` and non-positive Bellman advantage
`bellmanAdvantage ... W k ≤ 0`. -/
theorem mem_passiveStates_iff_bellmanAdvantage {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (W : ℝ) (k : ℕ) :
    k ∈ passiveStates p q r W ↔
      bellmanAdvantage hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W k ≤ 0 := by
  let θ := bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W
  let V := bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W
  let Q := averageQValue (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) W V
  have hgain_eq :
      bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W =
        thresholdSteadyReward p q r W (optimalThreshold p q r W) := by
    have h1 := bellmanGain_eq_thresholdSteady hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W
    rw [← thresholdSteadyReward_apply] at h1
    have h2 : thresholdSteadyReward p q r W (bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W) ≤
        thresholdSteadyReward p q r W (optimalThreshold p q r W) :=
      steadyReward_le_optimalThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W _
    have h3 : thresholdSteadyReward p q r W (optimalThreshold p q r W) ≤
        bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W := by
      rw [thresholdSteadyReward_apply]
      exact thresholdSteady_le_bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W _
    linarith
  constructor
  · rintro ⟨n, hn_max, hkn⟩
    have hn_gain : thresholdSteadyReward p q r W n = θ := by
      refine le_antisymm ?_ (by dsimp only [θ]; rw [hgain_eq]; exact hn_max _)
      rw [thresholdSteadyReward_apply]
      exact thresholdSteady_le_bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W n
    have hpoiss := (thresholdSteadyReward_sub_bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W n).mpr
      hn_gain k
    have hfalse : thresholdPolicy n k = false := by
      simp [thresholdPolicy_apply, not_le.mpr hkn]
    rw [hfalse] at hpoiss
    have hacoe := satisfiesACOE_bellman hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W k
    rw [averageBellmanOp_bool_apply] at hacoe
    change θ + V k = max (Q k false) (Q k true) at hacoe
    change θ + V k = Q k false at hpoiss
    rw [bellmanAdvantage_apply, marginalAverageQValue_apply]
    change Q k true - Q k false ≤ 0
    linarith [le_max_right (Q k false) (Q k true)]
  · intro hadv
    have hlt_or_eq := lt_or_eq_of_le hadv
    rcases hlt_or_eq with hlt | heq
    · have hkb : (k : ℕ∞) < bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W := by
        have hlb : ((k + 1 : ℕ) : ℕ∞) ≤ bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W := by
          rw [bellmanThreshold_def]
          exact succ_le_sInf_natCast
            (bellmanAdvantage_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W).monotone hlt
        exact lt_of_lt_of_le (by norm_cast; omega) hlb
      refine ⟨bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W, fun m ↦ ?_, hkb⟩
      have hbm : thresholdSteadyReward p q r W (bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W) =
          θ := by
        rw [thresholdSteadyReward_apply]
        exact (bellmanGain_eq_thresholdSteady hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W).symm
      rw [hbm]
      rw [thresholdSteadyReward_apply]
      exact thresholdSteady_le_bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W m
    · have hpoiss_k :
          ∀ i : ℕ, θ + V i = Q i (thresholdPolicy ((k + 1 : ℕ) : ℕ∞) i) := fun i ↦ by
        rcases lt_trichotomy i k with hik | rfl | hik
        · have hlt_i : bellmanAdvantage hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W i < 0 :=
            heq ▸ bellmanAdvantage_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W hik
          have hpi : thresholdPolicy ((k + 1 : ℕ) : ℕ∞) i = false := by
            rw [thresholdPolicy_coe]; simp; omega
          rw [hpi]
          have hacoe := satisfiesACOE_bellman hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W i
          rw [averageBellmanOp_bool_apply] at hacoe
          rw [bellmanAdvantage_apply, marginalAverageQValue_apply] at hlt_i
          change θ + V i = max (Q i false) (Q i true) at hacoe
          change Q i true - Q i false < 0 at hlt_i
          rw [hacoe, max_eq_left (by linarith)]
        · have hpi : thresholdPolicy ((i + 1 : ℕ) : ℕ∞) i = false := by
            rw [thresholdPolicy_coe]; simp
          rw [hpi]
          have hacoe := satisfiesACOE_bellman hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W i
          rw [averageBellmanOp_bool_apply] at hacoe
          rw [bellmanAdvantage_apply, marginalAverageQValue_apply] at heq
          change θ + V i = max (Q i false) (Q i true) at hacoe
          change Q i true - Q i false = 0 at heq
          rw [hacoe, max_eq_left (by linarith)]
        · have hgt_i : 0 < bellmanAdvantage hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W i :=
            heq ▸ bellmanAdvantage_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W hik
          have hpi : thresholdPolicy ((k + 1 : ℕ) : ℕ∞) i = true := by
            rw [thresholdPolicy_coe]; simp; omega
          rw [hpi]
          have hacoe := satisfiesACOE_bellman hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W i
          rw [averageBellmanOp_bool_apply] at hacoe
          rw [bellmanAdvantage_apply, marginalAverageQValue_apply] at hgt_i
          change θ + V i = max (Q i false) (Q i true) at hacoe
          change 0 < Q i true - Q i false at hgt_i
          rw [hacoe, max_eq_right (by linarith)]
      have hgain_k1 :=
        (thresholdSteadyReward_sub_bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W
          ((k + 1 : ℕ) : ℕ∞)).mp hpoiss_k
      refine ⟨((k + 1 : ℕ) : ℕ∞), fun m ↦ ?_, by norm_cast; omega⟩
      rw [hgain_k1, thresholdSteadyReward_apply]
      exact thresholdSteady_le_bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W m

/-- Exact characterization of the zero-advantage boundary:
`bellmanAdvantage ... W k = 0 ↔ W = intersectionLambda p q r k`. -/
theorem bellmanAdvantage_eq_zero_iff {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (W : ℝ) (k : ℕ) :
    bellmanAdvantage hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W k = 0 ↔ W = intersectionLambda p q r k := by
  let θ := bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W
  let V := bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W
  let Q := averageQValue (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) W V
  have hgain_eq :
      θ = thresholdSteadyReward p q r W (optimalThreshold p q r W) := by
    have h1 := bellmanGain_eq_thresholdSteady hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W
    rw [← thresholdSteadyReward_apply] at h1
    have h2 : thresholdSteadyReward p q r W (bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W) ≤
        thresholdSteadyReward p q r W (optimalThreshold p q r W) :=
      steadyReward_le_optimalThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W _
    have h3 : thresholdSteadyReward p q r W (optimalThreshold p q r W) ≤ θ := by
      rw [thresholdSteadyReward_apply]
      exact thresholdSteady_le_bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W _
    linarith
  constructor
  · intro heq
    have hpoiss (n : ℕ∞) (hn : n = (k : ℕ∞) ∨ n = ((k + 1 : ℕ) : ℕ∞)) :
        ∀ i : ℕ, θ + V i = Q i (thresholdPolicy n i) := fun i ↦ by
      have hacoe := satisfiesACOE_bellman hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W i
      rw [averageBellmanOp_bool_apply] at hacoe
      change θ + V i = max (Q i false) (Q i true) at hacoe
      rcases lt_trichotomy i k with hik | rfl | hik
      · have hlt := heq ▸ bellmanAdvantage_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W hik
        rw [bellmanAdvantage_apply, marginalAverageQValue_apply] at hlt
        have hpi : thresholdPolicy n i = false := by
          rcases hn with rfl | rfl <;> rw [thresholdPolicy_coe] <;> simp <;> omega
        rw [hpi, hacoe, max_eq_left (by linarith)]
      · rw [bellmanAdvantage_apply, marginalAverageQValue_apply] at heq
        change Q i true - Q i false = 0 at heq
        cases hpi : thresholdPolicy n i
        · rw [hacoe, max_eq_left (by linarith)]
        · rw [hacoe, max_eq_right (by linarith)]
      · have hgt := heq ▸ bellmanAdvantage_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W hik
        rw [bellmanAdvantage_apply, marginalAverageQValue_apply] at hgt
        have hpi : thresholdPolicy n i = true := by
          rcases hn with rfl | rfl <;> rw [thresholdPolicy_coe] <;> simp <;> omega
        rw [hpi, hacoe, max_eq_right (by linarith)]
    have hk0 := (thresholdSteadyReward_sub_bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W
      (k : ℕ∞)).mp (hpoiss (k : ℕ∞) (Or.inl rfl))
    have hk1 := (thresholdSteadyReward_sub_bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W
      ((k + 1 : ℕ) : ℕ∞)).mp (hpoiss ((k + 1 : ℕ) : ℕ∞) (Or.inr rfl))
    have hdiff : thresholdSteadyReward p q r W (k : ℕ∞) -
        thresholdSteadyReward p q r W ((k + 1 : ℕ) : ℕ∞) = 0 := by linarith
    rw [thresholdSteadyReward_sub_succ hp₀ hp₁ hq₀ hq₁ W k, mul_eq_zero] at hdiff
    rcases hdiff with hW | hd
    · linarith
    · exact False.elim ((avgActiveTime_succ_sub_neg hp₀ hp₁ hq₀ hq₁ k).ne hd)
  · rintro rfl
    have hk_max : thresholdSteadyReward p q r (intersectionLambda p q r k) (k : ℕ∞) = θ := by
      have hk_opt : optimalThreshold p q r (intersectionLambda p q r k) = (k : ℕ∞) := by
        rcases eq_or_ne k 0 with rfl | hkne
        · exact optimalThreshold_of_le_zero le_rfl
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkne
          exact optimalThreshold_of_mem_Ioc hp₀ hp₁ hq₀ hq₁ hr₀ hr₁
            (intersectionLambda_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ (Nat.lt_succ_self j)) le_rfl
      rw [← hk_opt, ← hgain_eq]
    have hk1_max :
        thresholdSteadyReward p q r (intersectionLambda p q r k) ((k + 1 : ℕ) : ℕ∞) = θ := by
      rw [← thresholdSteadyReward_intersectionLambda hp₀ hp₁ hq₀ hq₁ k, hk_max]
    have hp0 := (thresholdSteadyReward_sub_bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁
      (intersectionLambda p q r k) (k : ℕ∞)).mpr hk_max k
    have hp1 := (thresholdSteadyReward_sub_bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁
      (intersectionLambda p q r k) ((k + 1 : ℕ) : ℕ∞)).mpr hk1_max k
    have ht : thresholdPolicy (k : ℕ∞) k = true := by rw [thresholdPolicy_coe]; simp
    have hf : thresholdPolicy ((k + 1 : ℕ) : ℕ∞) k = false := by rw [thresholdPolicy_coe]; simp
    rw [ht] at hp0
    rw [hf] at hp1
    rw [bellmanAdvantage_apply, marginalAverageQValue_apply]
    change Q k true - Q k false = 0
    linarith

/-- Equivalence between `strictPassiveStates p q r W` and strictly negative Bellman advantage
`bellmanAdvantage ... W k < 0`. -/
theorem mem_strictPassiveStates_iff_bellmanAdvantage {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (W : ℝ) (k : ℕ) :
    k ∈ strictPassiveStates p q r W ↔
      bellmanAdvantage hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W k < 0 := by
  rw [mem_strictPassiveStates_iff hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W k, lt_iff_le_and_ne,
    ← mem_passiveStates_iff hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W k,
    mem_passiveStates_iff_bellmanAdvantage hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W k,
    ne_comm, ne_eq, ← bellmanAdvantage_eq_zero_iff hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W k,
    ← ne_eq, ← lt_iff_le_and_ne]

/-- Exact equality between the Bellman threshold `bellmanThreshold` (from RVI) and the
intersection-based `optimalThreshold`. -/
theorem bellmanThreshold_eq_optimalThreshold {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (lam : ℝ) :
    bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam = optimalThreshold p q r lam := by
  have hset : {k : ℕ | 0 ≤ bellmanAdvantage hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam k} =
      {k : ℕ | lam ≤ intersectionLambda p q r k} := by
    ext k
    simp only [Set.mem_ofPred_eq, ← not_lt,
      ← mem_strictPassiveStates_iff_bellmanAdvantage hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam k,
      ← mem_strictPassiveStates_iff hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam k]
  rw [bellmanThreshold_def, optimalThreshold_def, hset]

end PassiveSetsAndBellmanBridge

section Indexability

/-- Indexability (`def:Whitt_index`, `main.tex:620-621`): a passive-state family `D : ℝ → Set ℕ`
is indexable if `W' < W` implies `D W' ⊆ D W`. -/
def IsIndexable (D : ℝ → Set ℕ) : Prop :=
  ∀ ⦃W' W : ℝ⦄, W' < W → D W' ⊆ D W

/-- Definitional characterization of `IsIndexable`. -/
@[simp, grind =]
lemma isIndexable_iff (D : ℝ → Set ℕ) :
    IsIndexable D ↔ ∀ ⦃W' W : ℝ⦄, W' < W → D W' ⊆ D W :=
  Iff.rfl

/-- `IsIndexable D` is equivalent to `Monotone D`. -/
theorem isIndexable_iff_monotone (D : ℝ → Set ℕ) : IsIndexable D ↔ Monotone D := by
  constructor
  · intro h W' W hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Set.Subset.rfl
    · exact h hlt
  · intro h W' W hlt
    exact h hlt.le

/-- Whittle index (`eq:exp-WI`, `main.tex:622-624`) of state `k : ℕ` for a passive-state family
`D : ℝ → Set ℕ`. -/
noncomputable def whittleIndex (D : ℝ → Set ℕ) (k : ℕ) : ℝ :=
  sInf {W : ℝ | k ∈ D W}

/-- Unapplied definitional formula for `whittleIndex`. -/
lemma whittleIndex_def (D : ℝ → Set ℕ) :
    whittleIndex D = fun k ↦ sInf {W : ℝ | k ∈ D W} := by
  rfl

/-- Pointwise evaluation of `whittleIndex`. -/
@[simp, grind =]
lemma whittleIndex_apply (D : ℝ → Set ℕ) (k : ℕ) :
    whittleIndex D k = sInf {W : ℝ | k ∈ D W} := by
  rfl

/-- General passive-state family `{k | ∃ n : ℕ∞, n maximizes s m - W * d m ∧ (k : ℕ∞) < n}`
for arbitrary sequences `s d : ℕ∞ → ℝ`. -/
def thresholdPassiveSet (s d : ℕ∞ → ℝ) (W : ℝ) : Set ℕ :=
  {k : ℕ | ∃ n : ℕ∞, (∀ m : ℕ∞, s m - W * d m ≤ s n - W * d n) ∧ (k : ℕ∞) < n}

/-- Definitional formula for `thresholdPassiveSet`. -/
lemma thresholdPassiveSet_def (s d : ℕ∞ → ℝ) (W : ℝ) :
    thresholdPassiveSet s d W =
      {k : ℕ | ∃ n : ℕ∞, (∀ m : ℕ∞, s m - W * d m ≤ s n - W * d n) ∧ (k : ℕ∞) < n} := by
  rfl

/-- Membership unfolding for `thresholdPassiveSet`. -/
@[simp, grind =]
lemma mem_thresholdPassiveSet (s d : ℕ∞ → ℝ) (W : ℝ) (k : ℕ) :
    k ∈ thresholdPassiveSet s d W ↔
      ∃ n : ℕ∞, (∀ m : ℕ∞, s m - W * d m ≤ s n - W * d n) ∧ (k : ℕ∞) < n := by
  rfl

/-- Proposition 4 (`main.tex:632-633`): exact forward difference formula for the steady-state
average active attacking time `d̄_{n+1} - d̄_n`. -/
theorem avgActiveTime_succ_sub {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (n : ℕ) :
    avgActiveTime p q ((n + 1 : ℕ) : ℕ∞) - avgActiveTime p q (n : ℕ∞) =
      -((1 - p) ^ n * p * (1 - q)) /
        ((1 - q + (1 - p) ^ (n + 1) * q) * (1 - q + (1 - p) ^ n * q)) := by
  rw [avgActiveTime_coe_eq hp₀ hp₁ hq₀ hq₁ (n + 1), avgActiveTime_coe_eq hp₀ hp₁ hq₀ hq₁ n]
  have hpow0 : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) n
  have hpow1 : 0 ≤ (1 - p) ^ (n + 1) := pow_nonneg (by linarith) (n + 1)
  have hd0 : 1 - q + q * (1 - p) ^ n ≠ 0 := by nlinarith
  have hd1 : 1 - q + q * (1 - p) ^ (n + 1) ≠ 0 := by nlinarith
  have hd0' : 1 - q + (1 - p) ^ n * q ≠ 0 := by nlinarith
  have hd1' : 1 - q + (1 - p) ^ (n + 1) * q ≠ 0 := by nlinarith
  rw [pow_succ']
  field_simp [hd0, hd1, hd0', hd1']
  ring

/-- Proposition 4 general indexability theorem: for any sequences `s d : ℕ∞ → ℝ` such that `d`
is strictly decreasing (`StrictAnti d`) and a maximizing threshold exists at every `W`, the
passive-state family `thresholdPassiveSet s d` is indexable. -/
theorem isIndexable_of_strictAnti {s d : ℕ∞ → ℝ} (hd : StrictAnti d)
    (hmax : ∀ W : ℝ, ∃ n : ℕ∞, ∀ m : ℕ∞, s m - W * d m ≤ s n - W * d n) :
    IsIndexable (thresholdPassiveSet s d) := by
  intro W' W hlt k hk
  rcases hk with ⟨n', hn'_max, hkn'⟩
  obtain ⟨n, hn_max⟩ := hmax W
  rcases le_or_gt n' n with hle | hgt
  · exact ⟨n, hn_max, lt_of_lt_of_le hkn' hle⟩
  · have hd_lt : d n' < d n := hd hgt
    have h1 : s n - W' * d n ≤ s n' - W' * d n' := hn'_max n
    have h2 : s n' - W * d n' ≤ s n - W * d n := hn_max n'
    have h3 : (W - W') * (d n - d n') ≤ 0 := by linarith
    have h4 : 0 < (W - W') * (d n - d n') := mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hd_lt)
    exact False.elim (not_lt_of_ge h3 h4)

/-- Strict decreasing monotonicity of `avgActiveTime p q` on `ℕ∞`. -/
theorem avgActiveTime_strictAnti {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) : StrictAnti (avgActiveTime p q) := by
  intro a b hab
  cases b with
  | top =>
    cases a with
    | top => exact absurd hab (lt_irrefl _)
    | coe m =>
      rw [avgActiveTime_top]
      exact avgActiveTime_pos hp₀ hp₁ hq₀ hq₁ m
  | coe n =>
    cases a with
    | top => exact absurd hab not_top_lt
    | coe m => exact avgActiveTime_coe_strictAnti hp₀ hp₁ hq₀ hq₁ (Nat.cast_lt.mp hab)

/-- Proposition 4 (`main.tex:626-637`): for every subsystem `(p, q, r)`, `passiveStates p q r` is
indexable. -/
theorem isIndexable_passiveStates {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) :
    IsIndexable (passiveStates p q r) := by
  have hsub : passiveStates p q r = thresholdPassiveSet (avgEAoII p q r) (avgActiveTime p q) := by
    ext W k
    simp [passiveStates, thresholdPassiveSet, thresholdSteadyReward_apply]
  rw [hsub]
  exact isIndexable_of_strictAnti (avgActiveTime_strictAnti hp₀ hp₁ hq₀ hq₁) fun W ↦
    ⟨optimalThreshold p q r W, fun m ↦ by
      simpa only [thresholdSteadyReward_apply] using
        steadyReward_le_optimalThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W m⟩

/-- Indexability of `strictPassiveStates p q r`. -/
theorem isIndexable_strictPassiveStates {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) :
    IsIndexable (strictPassiveStates p q r) := by
  intro W' W hlt k hk
  rw [mem_strictPassiveStates_iff hp₀ hp₁ hq₀ hq₁ hr₀ hr₁] at hk ⊢
  exact lt_trans hk hlt

end Indexability

section TriangularQuotientLemma

/-- Strict version of Lemma 6 (`lem:th_triangulaire`, `main.tex:668-702`): for `k + 1 < n`, if
`d` is strictly decreasing on `ℕ` and the successive slopes `(s (m+1) - s m) / (d (m+1) - d m)` are
strictly increasing, then `(s (k+1) - s k) / (d (k+1) - d k) < (s n - s k) / (d n - d k)`. -/
theorem quotient_gt_succ_of_strictMono_slope {s d : ℕ → ℝ} (hd : StrictAnti d)
    (hslope : ∀ m : ℕ,
      (s (m + 1) - s m) / (d (m + 1) - d m) < (s (m + 2) - s (m + 1)) / (d (m + 2) - d (m + 1)))
    {k n : ℕ} (hkn : k + 1 < n) :
    (s (k + 1) - s k) / (d (k + 1) - d k) < (s n - s k) / (d n - d k) := by
  have hsm_slope : StrictMono (fun m : ℕ ↦ (s (m + 1) - s m) / (d (m + 1) - d m)) :=
    strictMono_nat_of_lt_succ hslope
  have hkn_le : k + 2 ≤ n := hkn
  induction n, hkn_le using Nat.le_induction with
  | base =>
    have hstep := hsm_slope (Nat.lt_succ_self k)
    have hdk1 : d (k + 1) - d k < 0 := sub_neg.mpr (hd (Nat.lt_succ_self k))
    have hdk2 : d (k + 2) - d (k + 1) < 0 := sub_neg.mpr (hd (Nat.lt_succ_self (k + 1)))
    have hdk02 : d (k + 2) - d k < 0 := sub_neg.mpr (hd (by omega))
    let q0 := (s (k + 1) - s k) / (d (k + 1) - d k)
    let q1 := (s (k + 2) - s (k + 1)) / (d (k + 2) - d (k + 1))
    let α := (d (k + 2) - d (k + 1)) / (d (k + 2) - d k)
    let β := (d (k + 1) - d k) / (d (k + 2) - d k)
    have hα : 0 < α := div_pos_of_neg_of_neg hdk2 hdk02
    have hβ : 0 < β := div_pos_of_neg_of_neg hdk1 hdk02
    have hsum : α + β = 1 := by
      dsimp only [α, β]; field_simp [hdk02.ne]; ring
    have hid : (s (k + 2) - s k) / (d (k + 2) - d k) = α * q1 + β * q0 := by
      dsimp only [α, β, q0, q1]; field_simp [hdk1.ne, hdk2.ne, hdk02.ne]; ring
    rw [hid]
    calc q0 = α * q0 + β * q0 := by rw [← add_mul, hsum, one_mul]
      _ < α * q1 + β * q0 :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hstep hα) le_rfl
  | succ m hm ih =>
    have hkm : k < m := by omega
    have hstep := hsm_slope hkm
    have hdmk : d m - d k < 0 := sub_neg.mpr (hd hkm)
    have hdm1 : d (m + 1) - d m < 0 := sub_neg.mpr (hd (Nat.lt_succ_self m))
    have hdm1k : d (m + 1) - d k < 0 := sub_neg.mpr (hd (by omega))
    let q0 := (s (k + 1) - s k) / (d (k + 1) - d k)
    let qm := (s (m + 1) - s m) / (d (m + 1) - d m)
    let qmk := (s m - s k) / (d m - d k)
    let α := (d (m + 1) - d m) / (d (m + 1) - d k)
    let β := (d m - d k) / (d (m + 1) - d k)
    have hα : 0 < α := div_pos_of_neg_of_neg hdm1 hdm1k
    have hβ : 0 < β := div_pos_of_neg_of_neg hdmk hdm1k
    have hsum : α + β = 1 := by
      dsimp only [α, β]; field_simp [hdm1k.ne]; ring
    have hid : (s (m + 1) - s k) / (d (m + 1) - d k) = α * qm + β * qmk := by
      dsimp only [α, β, qm, qmk]; field_simp [hdmk.ne, hdm1.ne, hdm1k.ne]; ring
    rw [hid]
    calc q0 = α * q0 + β * q0 := by rw [← add_mul, hsum, one_mul]
      _ < α * qm + β * qmk :=
        add_lt_add (mul_lt_mul_of_pos_left hstep hα) (mul_lt_mul_of_pos_left (ih hm) hβ)

/-- Lemma 6 (`lem:th_triangulaire`, `main.tex:668-702`): for `k < n`,
if `d` is strictly decreasing on `ℕ` and the successive slopes `(s (m+1) - s m) / (d (m+1) - d m)`
are strictly increasing, then `(s (k+1) - s k) / (d (k+1) - d k) ≤ (s n - s k) / (d n - d k)`. -/
theorem quotient_ge_succ_of_strictMono_slope {s d : ℕ → ℝ} (hd : StrictAnti d)
    (hslope : ∀ m : ℕ,
      (s (m + 1) - s m) / (d (m + 1) - d m) < (s (m + 2) - s (m + 1)) / (d (m + 2) - d (m + 1)))
    {k n : ℕ} (hkn : k < n) :
    (s (k + 1) - s k) / (d (k + 1) - d k) ≤ (s n - s k) / (d n - d k) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkn) with rfl | hgt
  · exact le_rfl
  · exact (quotient_gt_succ_of_strictMono_slope hd hslope hgt).le

/-- Specialization of Lemma 6 (`\eqref{eq:ineq_triang}`) to the single-source EAoII subsystem:
for `k < n`, `intersectionLambda p q r k ≤ (s̄_n - s̄_k) / (d̄_n - d̄_k)`. -/
theorem avgEAoII_quotient_ge_succ {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) {k n : ℕ} (hkn : k < n) :
    intersectionLambda p q r k ≤
      (avgEAoII p q r (n : ℕ∞) - avgEAoII p q r (k : ℕ∞)) /
        (avgActiveTime p q (n : ℕ∞) - avgActiveTime p q (k : ℕ∞)) := by
  rw [intersectionLambda_def]
  exact quotient_ge_succ_of_strictMono_slope
    (s := fun m ↦ avgEAoII p q r (m : ℕ∞))
    (d := fun m ↦ avgActiveTime p q (m : ℕ∞))
    (avgActiveTime_coe_strictAnti hp₀ hp₁ hq₀ hq₁)
    (fun m ↦ by
      simpa only [← intersectionLambda_def] using
        intersectionLambda_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ (Nat.lt_succ_self m))
    hkn

/-- Strict specialization of Lemma 6 to the single-source EAoII subsystem: for `k + 1 < n`,
`intersectionLambda p q r k < (s̄_n - s̄_k) / (d̄_n - d̄_k)`. -/
theorem avgEAoII_quotient_gt_succ {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) {k n : ℕ} (hkn : k + 1 < n) :
    intersectionLambda p q r k <
      (avgEAoII p q r (n : ℕ∞) - avgEAoII p q r (k : ℕ∞)) /
        (avgActiveTime p q (n : ℕ∞) - avgActiveTime p q (k : ℕ∞)) := by
  rw [intersectionLambda_def]
  exact quotient_gt_succ_of_strictMono_slope
    (s := fun m ↦ avgEAoII p q r (m : ℕ∞))
    (d := fun m ↦ avgActiveTime p q (m : ℕ∞))
    (avgActiveTime_coe_strictAnti hp₀ hp₁ hq₀ hq₁)
    (fun m ↦ by
      simpa only [← intersectionLambda_def] using
        intersectionLambda_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ (Nat.lt_succ_self m))
    hkn

end TriangularQuotientLemma

end Papers.arxiv_2409_16794

end
