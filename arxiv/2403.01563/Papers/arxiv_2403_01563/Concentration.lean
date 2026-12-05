module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Vojtěch Rödl, Marcelo Sales,
   "The $k$-representation number of the random graph", arXiv:2403.01563 (v1),
   https://arxiv.org/abs/2403.01563. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01563.QuasicliqueDefs
public import PaperLib.Combinatorics.SimpleGraph.LabeledAsymptotics
public import PaperLib.Probability.Concentration.Hypergeometric.Chernoff
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Moments.Azuma

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Concentration Inequalities, Random-Graph Binomial Laws, and Property $\mathscr{P}_1$

This module formalizes the concentration bounds from Section 2 and the random-graph binomial laws
and Property $\mathscr{P}_1$ verification from Sections 3 and 6–7 of *The $k$-representation number
of the random graph* (`arXiv:2403.01563v1`) under standard Lean axioms:

- Lemma 2.3 (`\label{thm: Chernoff1}`): strict two-sided and large-deviation Chernoff bounds for
  both binomial (`binomial_chernoff_two_sided`, `binomial_chernoff_large_dev_le`,
  `binomial_chernoff_large_dev`) and hypergeometric (`hypergeometric_chernoff_two_sided`,
  `hypergeometric_chernoff_large_dev_le`, `hypergeometric_chernoff_large_dev`) random variables.
- Lemma 2.4 (`\label{thm: Azuma}`): strict Azuma–Hoeffding concentration inequality for
  bounded-difference martingales (`azuma_hoeffding_strict`,
  `azuma_hoeffding_differences_strict`).
- Binomial laws in $G(n, 1/2)$ (`SimpleGraph.binomialRandom (Fin n) halfProb`):
  measure identification with `erdosRenyiMeasure`, induced edge count `inducedEdges G X`
  (`hasLaw_inducedEdges_binomialRandom`), and extension counts `(extNeighbors G S j).card` and
  `(extNeighborsAdj G S x j).card` (`hasLaw_card_extNeighbors_binomialRandom`,
  `hasLaw_card_extNeighborsAdj_binomialRandom`).
- Fact 3.1 (`\label{thm: Fact3.1}`): $G(n, 1/2)$ satisfies Property $\mathscr{P}_1$ with high
  probability (`fact3_1_not_satisfiesP1_le`, `tendsto_binomialRandom_satisfiesP1`,
  `fact3_1_satisfiesP1_whp`).

## Main declarations

- `Papers.«arxiv-2403.01563».binomial_chernoff_two_sided`,
  `Papers.«arxiv-2403.01563».hypergeometric_chernoff_two_sided`,
  `Papers.«arxiv-2403.01563».binomial_chernoff_large_dev_le`,
  `Papers.«arxiv-2403.01563».binomial_chernoff_large_dev`,
  `Papers.«arxiv-2403.01563».hypergeometric_chernoff_large_dev_le`,
  `Papers.«arxiv-2403.01563».hypergeometric_chernoff_large_dev`.
- `Papers.«arxiv-2403.01563».azuma_hoeffding_differences_strict`,
  `Papers.«arxiv-2403.01563».azuma_hoeffding_strict`.
- `Papers.«arxiv-2403.01563».binomialRandom_halfProb_eq_erdosRenyiMeasure`,
  `Papers.«arxiv-2403.01563».hasLaw_inducedEdges_binomialRandom`,
  `Papers.«arxiv-2403.01563».extNeighborProb`,
  `Papers.«arxiv-2403.01563».extNeighborAdjProb`,
  `Papers.«arxiv-2403.01563».hasLaw_card_extNeighbors_binomialRandom`,
  `Papers.«arxiv-2403.01563».hasLaw_card_extNeighborsAdj_binomialRandom`.
- `Papers.«arxiv-2403.01563».fact3_1_not_satisfiesP1_le`,
  `Papers.«arxiv-2403.01563».tendsto_binomialRandom_satisfiesP1`,
  `Papers.«arxiv-2403.01563».fact3_1_satisfiesP1_whp`.

## Source correspondence

- `Section2.tex`: `\label{thm: Chernoff1}`,
  `\label{eqn: Chernoff1}`, `\label{eqn: Chernoff2}`, `\label{thm: Azuma}`, `\label{eqn: Azuma}`.
- `Section3.tex`: `\label{thm: Fact3.1}`.
- `Section6.tex`, `Section7.tex`: binomial distribution of
  `inducedEdges G X`, `|W_S^j|`, and `|W_{S,x}^j|` in $G(n, 1/2)$.
-/

public section

namespace Papers.arxiv_2403_01563

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped BigOperators NNReal ENNReal unitInterval

/-! ### 1. Lemma 2.3: Strict Binomial and Hypergeometric Chernoff Bounds -/

private lemma one_lt_log_seven_sub_six_div_seven : (1 : ℝ) < Real.log 7 - 6 / 7 := by
  have hexp : Real.exp 13 < (7 : ℝ) ^ 7 := by
    have h1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    calc
      Real.exp 13 = Real.exp ((13 : ℕ) * 1) := by norm_num
      _ = (Real.exp 1) ^ 13 := Real.exp_nat_mul 1 13
      _ < (2.7182818286 : ℝ) ^ 13 := by gcongr
      _ < (7 : ℝ) ^ 7 := by norm_num
  have hlog : (13 : ℝ) < 7 * Real.log 7 := by
    have h := Real.log_lt_log (Real.exp_pos 13) hexp
    rw [Real.log_exp, Real.log_pow] at h
    exact h
  linarith

private lemma lt_mul_bennettRate_of_seven_mul_lt {μ t : ℝ} (hμ : 0 < μ) (ht : 7 * μ < t) :
    t < μ * bennettRate (t / μ - 1) := by
  let δ : ℝ := t / μ - 1
  have h1d : 1 + δ = t / μ := by dsimp [δ]; ring
  have ht_pos : 0 < t := by linarith
  have h7 : 7 < 1 + δ := by rw [h1d]; exact (lt_div_iff₀ hμ).mpr ht
  have hu_pos : 0 < 1 + δ := by linarith
  have hlog_ineq : 1 - (7 : ℝ) / (1 + δ) ≤ Real.log (1 + δ) - Real.log 7 := by
    have h := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < (1 + δ) / 7)
    rw [inv_div, Real.log_div hu_pos.ne' (by norm_num)] at h
    exact h
  have hgap : (6 : ℝ) * (1 + δ - 7) / (7 * (1 + δ)) > 0 := by
    have : 0 < 1 + δ - 7 := sub_pos.mpr h7
    positivity
  have hrate1 : (1 : ℝ) < Real.log (1 + δ) + 1 / (1 + δ) - 1 := by
    have hid : Real.log (1 + δ) + 1 / (1 + δ) - 1 =
        (Real.log 7 - 6 / 7) + (Real.log (1 + δ) - Real.log 7 - (1 - 7 / (1 + δ))) +
          6 * (1 + δ - 7) / (7 * (1 + δ)) := by
      field_simp [hu_pos.ne']; ring
    linarith [one_lt_log_seven_sub_six_div_seven, hlog_ineq, hgap]
  have hmul : t < t * (Real.log (1 + δ) + 1 / (1 + δ) - 1) :=
    lt_mul_of_one_lt_right ht_pos hrate1
  have heq : t * (Real.log (1 + δ) + 1 / (1 + δ) - 1) = μ * bennettRate δ := by
    rw [bennettRate_def]
    have ht_eq : t = μ * (1 + δ) := by rw [h1d]; field_simp [hμ.ne']
    rw [ht_eq]
    field_simp [hu_pos.ne']; ring
  linarith

private lemma two_sided_abs_union_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} {μ ε : ℝ} :
    P.real {ω | ε * μ ≤ |(X ω : ℝ) - μ|} ≤
      P.real {ω | (1 + ε) * μ ≤ (X ω : ℝ)} + P.real {ω | (X ω : ℝ) ≤ (1 - ε) * μ} := by
  have hsub : {ω | ε * μ ≤ |(X ω : ℝ) - μ|} ⊆
      {ω | (1 + ε) * μ ≤ (X ω : ℝ)} ∪ {ω | (X ω : ℝ) ≤ (1 - ε) * μ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h | h
    · left; linarith
    · right; linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

/-- Lemma 2.3 (`\label{thm: Chernoff1}`, `\eqref{eqn: Chernoff1}`): strict two-sided
multiplicative Chernoff bound for a binomial random variable `X ~ Bin(n, p)` with `0 < ε < 1`. -/
theorem binomial_chernoff_two_sided {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℕ} {n : ℕ} {p : unitInterval} (hX : HasLaw X Bin(n, p) P) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    P.real {ω | ε * ((p : ℝ) * n) ≤ |(X ω : ℝ) - (p : ℝ) * n|} <
      2 * Real.exp (-(ε ^ 2 * ((p : ℝ) * n) / 3)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  set μ : ℝ := (p : ℝ) * n
  have hμ_nn : 0 ≤ μ := mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n)
  rcases hμ_nn.eq_or_lt with hμ0 | hμ_pos
  · rw [← hμ0]
    simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    exact lt_of_le_of_lt measureReal_le_one (by norm_num)
  · have hup : P.real {ω | (1 + ε) * μ ≤ (X ω : ℝ)} < Real.exp (-(ε ^ 2 * μ / 3)) := by
      have h1 := measureReal_ge_one_add_mul_le_exp_bennettRate_of_hasLaw_binomial hX hε0.le
      have h2 := exp_neg_mul_bennettRate_lt_exp_neg_mul_div hμ_pos hε0
      have h3 := exp_neg_mul_div_lt_exp_neg_mul_div_three hμ_pos hε0 hε1.le
      rw [show -μ * ε ^ 2 / 3 = -(ε ^ 2 * μ / 3) by ring] at h3
      exact h1.trans_lt (h2.trans h3)
    have hlo : P.real {ω | (X ω : ℝ) ≤ (1 - ε) * μ} < Real.exp (-(ε ^ 2 * μ / 3)) := by
      have h1 := measureReal_le_one_sub_mul_le_exp_bennettRate_of_hasLaw_binomial hX hε0.le hε1
      have h2 := exp_neg_mul_bennettRate_neg_lt_exp_neg_mul_sq_div_two hμ_pos hε0 hε1
      have h3 : Real.exp (-μ * ε ^ 2 / 2) < Real.exp (-(ε ^ 2 * μ / 3)) := by
        apply Real.exp_lt_exp.mpr
        have hsq : 0 < ε ^ 2 * μ := mul_pos (sq_pos_of_pos hε0) hμ_pos
        linarith
      exact h1.trans_lt (h2.trans h3)
    have hun := two_sided_abs_union_bound (P := P) (X := X) (μ := μ) (ε := ε)
    linarith

/-- Lemma 2.3 (`\label{thm: Chernoff1}`, `\eqref{eqn: Chernoff1}`): strict two-sided
multiplicative Chernoff bound for a hypergeometric random variable with `0 < ε < 1`. -/
theorem hypergeometric_chernoff_two_sided {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℕ} {N K n : ℕ}
    (hX : HasLaw X (TauCeti.Probability.hypergeometricMeasure N K n) P)
    (hK : K ≤ N) (hn : n ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    P.real {ω | ε * ((K : ℝ) * n / N) ≤ |(X ω : ℝ) - (K : ℝ) * n / N|} <
      2 * Real.exp (-(ε ^ 2 * ((K : ℝ) * n / N) / 3)) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure N K n) :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hK hn
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  set μ : ℝ := (K : ℝ) * n / N
  have hμ_nn : 0 ≤ μ := by positivity
  rcases hμ_nn.eq_or_lt with hμ0 | hμ_pos
  · rw [← hμ0]
    simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    exact lt_of_le_of_lt measureReal_le_one (by norm_num)
  · have hup : P.real {ω | (1 + ε) * μ ≤ (X ω : ℝ)} < Real.exp (-(ε ^ 2 * μ / 3)) := by
      have h1 := hX.measureReal_ge_one_add_mul_le_exp_bennettRate_of_hypergeometricMeasure hK hn
        hε0.le
      have h2 := exp_neg_mul_bennettRate_lt_exp_neg_mul_div hμ_pos hε0
      have h3 := exp_neg_mul_div_lt_exp_neg_mul_div_three hμ_pos hε0 hε1.le
      rw [show -μ * ε ^ 2 / 3 = -(ε ^ 2 * μ / 3) by ring] at h3
      exact h1.trans_lt (h2.trans h3)
    have hlo : P.real {ω | (X ω : ℝ) ≤ (1 - ε) * μ} < Real.exp (-(ε ^ 2 * μ / 3)) := by
      have h1 := hX.measureReal_le_one_sub_mul_le_exp_bennettRate_of_hypergeometricMeasure hK hn
        hε0.le hε1
      have h2 := exp_neg_mul_bennettRate_neg_lt_exp_neg_mul_sq_div_two hμ_pos hε0 hε1
      have h3 : Real.exp (-μ * ε ^ 2 / 2) < Real.exp (-(ε ^ 2 * μ / 3)) := by
        apply Real.exp_lt_exp.mpr
        have hsq : 0 < ε ^ 2 * μ := mul_pos (sq_pos_of_pos hε0) hμ_pos
        linarith
      exact h1.trans_lt (h2.trans h3)
    have hun := two_sided_abs_union_bound (P := P) (X := X) (μ := μ) (ε := ε)
    linarith

/-- Non-strict threshold form of Lemma 2.3 (`\eqref{eqn: Chernoff2}`) for a binomial random
variable: when `7 * (p * n) < t`, `P.real {ω | t ≤ X ω} < exp (-t)`. -/
theorem binomial_chernoff_large_dev_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℕ} {n : ℕ} {p : unitInterval} (hX : HasLaw X Bin(n, p) P) {t : ℝ}
    (ht : 7 * ((p : ℝ) * n) < t) :
    P.real {ω | t ≤ (X ω : ℝ)} < Real.exp (-t) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  set μ : ℝ := (p : ℝ) * n
  have hμ_nn : 0 ≤ μ := mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n)
  have ht_pos : 0 < t := by linarith
  rcases hμ_nn.eq_or_lt with hμ0 | hμ_pos
  · have hp0_or_n0 : (p : ℝ) = 0 ∨ n = 0 := by
      rcases mul_eq_zero.mp hμ0.symm with h | h
      · exact Or.inl h
      · exact Or.inr (Nat.cast_eq_zero.mp h)
    have hbin0 : Bin(n, p).real {0} = 1 := by
      rw [binomial_real_zero]
      rcases hp0_or_n0 with hp0 | rfl
      · simp [hp0]
      · simp
    have hbin_compl : Bin(n, p).real ({0}ᶜ) = 0 := by
      rw [measureReal_compl (measurableSet_singleton 0), probReal_univ, hbin0, sub_self]
    have hsub_nat : {k : ℕ | t ≤ (k : ℝ)} ⊆ ({0} : Set ℕ)ᶜ := by
      intro k hk h0
      rw [Set.mem_singleton_iff] at h0
      simp only [Set.mem_ofPred_eq, h0, Nat.cast_zero] at hk
      linarith
    have hbin_tail : Bin(n, p).real {k : ℕ | t ≤ (k : ℝ)} = 0 :=
      measureReal_mono_null hsub_nat hbin_compl (measure_ne_top _ _)
    have hP0 : P.real {ω | t ≤ (X ω : ℝ)} = 0 := by
      rw [hX.measureReal_eq (p := fun k : ℕ ↦ t ≤ (k : ℝ)) MeasurableSet.of_discrete, hbin_tail]
    rw [hP0]
    exact Real.exp_pos (-t)
  · let δ : ℝ := t / μ - 1
    have hδ : 0 ≤ δ := by
      have h1 : 1 < t / μ := (one_lt_div hμ_pos).mpr (by linarith)
      dsimp [δ]; linarith
    have hthresh : (1 + δ) * μ = t := by dsimp [δ]; field_simp [hμ_pos.ne']; ring
    have h1 := measureReal_ge_one_add_mul_le_exp_bennettRate_of_hasLaw_binomial hX hδ
    rw [hthresh] at h1
    have h2 := Real.exp_lt_exp.mpr (neg_lt_neg (lt_mul_bennettRate_of_seven_mul_lt hμ_pos ht))
    rw [show -μ * bennettRate δ = -(μ * bennettRate δ) by ring] at h1
    exact h1.trans_lt h2

/-- Lemma 2.3 (`\label{thm: Chernoff1}`, `\eqref{eqn: Chernoff2}`): for a binomial random variable
`X ~ Bin(n, p)`, if `7 * (p * n) < t`, then `P.real {ω | t < X ω} < exp (-t)`. -/
theorem binomial_chernoff_large_dev {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℕ} {n : ℕ} {p : unitInterval} (hX : HasLaw X Bin(n, p) P) {t : ℝ}
    (ht : 7 * ((p : ℝ) * n) < t) :
    P.real {ω | t < (X ω : ℝ)} < Real.exp (-t) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hsub : {ω | t < (X ω : ℝ)} ⊆ {ω | t ≤ (X ω : ℝ)} :=
    fun _ (h : t < (X _ : ℝ)) ↦ h.le
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans_lt
    (binomial_chernoff_large_dev_le hX ht)

/-- Non-strict threshold form of Lemma 2.3 (`\eqref{eqn: Chernoff2}`) for a hypergeometric random
variable: when `7 * (K * n / N) < t`, `P.real {ω | t ≤ X ω} < exp (-t)`. -/
theorem hypergeometric_chernoff_large_dev_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {N K n : ℕ}
    (hX : HasLaw X (TauCeti.Probability.hypergeometricMeasure N K n) P)
    (hK : K ≤ N) (hn : n ≤ N) {t : ℝ} (ht : 7 * ((K : ℝ) * n / N) < t) :
    P.real {ω | t ≤ (X ω : ℝ)} < Real.exp (-t) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure N K n) :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hK hn
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  set μ : ℝ := (K : ℝ) * n / N
  have hμ_nn : 0 ≤ μ := by positivity
  have ht_pos : 0 < t := by linarith
  rcases hμ_nn.eq_or_lt with hμ0 | hμ_pos
  · have hdir : TauCeti.Probability.hypergeometricMeasure N K n = Measure.dirac 0 := by
      refine TauCeti.Probability.hypergeometricMeasure_eq_dirac_of_support hK hn fun k hk ↦ ?_
      by_cases hN : N = 0
      · omega
      · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
        have hKn : (K : ℝ) * n = 0 := (div_eq_zero_iff.mp hμ0.symm).resolve_right hN_ne
        rcases mul_eq_zero.mp hKn with hK0 | hn0
        · have : K = 0 := Nat.cast_eq_zero.mp hK0; omega
        · have : n = 0 := Nat.cast_eq_zero.mp hn0; omega
    have hP0 : P.real {ω | t ≤ (X ω : ℝ)} = 0 := by
      rw [hX.measureReal_eq (p := fun k : ℕ ↦ t ≤ (k : ℝ)) MeasurableSet.of_discrete, hdir,
        measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]
      have hnot : (0 : ℕ) ∉ {k : ℕ | t ≤ (k : ℝ)} := by simpa using ht_pos
      simp [Set.indicator_of_notMem hnot]
    rw [hP0]
    exact Real.exp_pos (-t)
  · let δ : ℝ := t / μ - 1
    have hδ : 0 ≤ δ := by
      have h1 : 1 < t / μ := (one_lt_div hμ_pos).mpr (by linarith)
      dsimp [δ]; linarith
    have hthresh : (1 + δ) * μ = t := by dsimp [δ]; field_simp [hμ_pos.ne']; ring
    have h1 := hX.measureReal_ge_one_add_mul_le_exp_bennettRate_of_hypergeometricMeasure hK hn hδ
    rw [hthresh] at h1
    have h2 := Real.exp_lt_exp.mpr (neg_lt_neg (lt_mul_bennettRate_of_seven_mul_lt hμ_pos ht))
    rw [show -μ * bennettRate δ = -(μ * bennettRate δ) by ring] at h1
    exact h1.trans_lt h2

/-- Lemma 2.3 (`\label{thm: Chernoff1}`, `\eqref{eqn: Chernoff2}`): for a hypergeometric random
variable, if `7 * (K * n / N) < t`, then `P.real {ω | t < X ω} < exp (-t)`. -/
theorem hypergeometric_chernoff_large_dev {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {N K n : ℕ}
    (hX : HasLaw X (TauCeti.Probability.hypergeometricMeasure N K n) P)
    (hK : K ≤ N) (hn : n ≤ N) {t : ℝ} (ht : 7 * ((K : ℝ) * n / N) < t) :
    P.real {ω | t < (X ω : ℝ)} < Real.exp (-t) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure N K n) :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hK hn
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hsub : {ω | t < (X ω : ℝ)} ⊆ {ω | t ≤ (X ω : ℝ)} :=
    fun _ (h : t < (X _ : ℝ)) ↦ h.le
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans_lt
    (hypergeometric_chernoff_large_dev_le hX hK hn ht)

/-! ### 2. Lemma 2.4: Strict Azuma–Hoeffding Inequality -/

private lemma measureReal_gt_lt_exp_of_hasSubgaussianMGF {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} {v : ℝ≥0}
    (hW : HasSubgaussianMGF W v P) (hv : 0 < (v : ℝ)) {lam : ℝ} (hlam : 0 < lam) :
    P.real {ω | lam < W ω} < Real.exp (-lam ^ 2 / (2 * (v : ℝ))) := by
  let W' : Ω → ℝ := hW.aemeasurable.mk W
  have hWW' : W =ᵐ[P] W' := hW.aemeasurable.ae_eq_mk
  have hmW' : Measurable W' := hW.aemeasurable.measurable_mk
  let t : ℝ := lam / (v : ℝ)
  have ht : 0 < t := div_pos hlam hv
  let A : Set Ω := {ω | lam < W' ω}
  have hmA : MeasurableSet A := hmW' measurableSet_Ioi
  let g : Ω → ℝ := A.indicator fun _ ↦ Real.exp (t * lam)
  let f : Ω → ℝ := fun ω ↦ Real.exp (t * W' ω)
  have hf_int : Integrable f P := by
    refine (hW.integrable_exp_mul t).congr ?_
    filter_upwards [hWW'] with ω hω
    simp [f, hω]
  have hg_int : Integrable g P := (integrable_const (Real.exp (t * lam))).indicator hmA
  have hdiff_pos : ∀ ω : Ω, 0 < f ω - g ω := fun ω ↦ by
    dsimp [f, g]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      exact sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hω ht))
    · rw [Set.indicator_of_notMem hω, sub_zero]
      exact Real.exp_pos _
  have hsupp : Function.support (fun ω ↦ f ω - g ω) = Set.univ := by
    ext ω; simp [(hdiff_pos ω).ne']
  have hint_pos : 0 < ∫ ω, (f ω - g ω) ∂P := by
    rw [integral_pos_iff_support_of_nonneg (fun ω ↦ (hdiff_pos ω).le) (hf_int.sub hg_int),
      hsupp]
    simp
  have hlt_int : ∫ ω, g ω ∂P < ∫ ω, f ω ∂P := by
    rw [integral_sub hf_int hg_int] at hint_pos
    linarith
  have hg_eq : ∫ ω, g ω ∂P = P.real A * Real.exp (t * lam) := by
    rw [integral_indicator hmA, setIntegral_const, smul_eq_mul]
  have hf_eq : ∫ ω, f ω ∂P = mgf W P t := by
    refine integral_congr_ae ?_
    filter_upwards [hWW'] with ω hω
    simp [f, hω]
  have hA_eq : P.real {ω | lam < W ω} = P.real A := by
    refine measureReal_congr ?_
    filter_upwards [hWW'] with ω hω
    change (lam < W ω) ↔ (lam < W' ω)
    rw [hω]
  have hprod_lt : P.real {ω | lam < W ω} * Real.exp (t * lam) <
      Real.exp ((v : ℝ) * t ^ 2 / 2) := by
    rw [hA_eq, ← hg_eq]
    exact hlt_int.trans_le (hf_eq ▸ hW.mgf_le t)
  have hdiv := (lt_div_iff₀ (Real.exp_pos (t * lam))).mpr hprod_lt
  rw [← Real.exp_sub] at hdiv
  refine hdiv.trans_eq ?_
  congr 1; dsimp [t]; field_simp [hv.ne']; ring

/-- Lemma 2.4 (`\label{thm: Azuma}`) in martingale-difference form with strict inequality `<`. -/
theorem azuma_hoeffding_differences_strict {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → ℝ} {b : ℕ → ℝ≥0} (h_adapted : StronglyAdapted ℱ Y) (n : ℕ)
    (hbound : ∀ i < n, ∀ᵐ ω ∂P, |Y i ω| ≤ (b i : ℝ))
    (hmean0 : ∫ ω, Y 0 ω ∂P = 0)
    (hmean : ∀ i < n - 1, P[Y (i + 1) | ℱ i] =ᵐ[P] 0)
    {lam : ℝ} (hlam : 0 ≤ lam) (hsum : 0 < ∑ i ∈ Finset.range n, (b i : ℝ) ^ 2) :
    P.real {ω | lam < |∑ i ∈ Finset.range n, Y i ω|} <
      2 * Real.exp (-lam ^ 2 / (2 * ∑ i ∈ Finset.range n, (b i : ℝ) ^ 2)) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    exact lt_of_le_of_lt measureReal_le_one (by norm_num)
  · have hIcc : ∀ i < n, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (-(b i : ℝ)) (b i : ℝ) := fun i hi ↦ by
      filter_upwards [hbound i hi] with ω hω
      exact abs_le.mp hω
    let v : ℝ≥0 := ∑ i ∈ Finset.range n, (‖(b i : ℝ) - -(b i : ℝ)‖₊ / 2) ^ 2
    have hsubG : HasSubgaussianMGF (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω) v P :=
      TauCeti.Probability.hasSubgaussianMGF_sum_range_of_mem_Icc h_adapted n hIcc hmean0 hmean
    have hv_eq : (v : ℝ) = ∑ i ∈ Finset.range n, (b i : ℝ) ^ 2 := by
      dsimp [v]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Real.norm_eq_abs, sub_neg_eq_add]
      rw [abs_of_nonneg (by positivity : 0 ≤ (b i : ℝ) + (b i : ℝ))]
      ring
    have hv_pos : 0 < (v : ℝ) := by rw [hv_eq]; exact hsum
    have hup := measureReal_gt_lt_exp_of_hasSubgaussianMGF hsubG hv_pos hlam_pos
    have hlo := measureReal_gt_lt_exp_of_hasSubgaussianMGF hsubG.neg hv_pos hlam_pos
    have hsub : {ω | lam < |∑ i ∈ Finset.range n, Y i ω|} ⊆
        {ω | lam < ∑ i ∈ Finset.range n, Y i ω} ∪
          {ω | lam < -(∑ i ∈ Finset.range n, Y i ω)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      exact lt_abs.mp hω
    have hun : P.real {ω | lam < |∑ i ∈ Finset.range n, Y i ω|} ≤
        P.real {ω | lam < ∑ i ∈ Finset.range n, Y i ω} +
          P.real {ω | lam < -(∑ i ∈ Finset.range n, Y i ω)} :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    rw [hv_eq] at hup hlo
    have hlo' : P.real {ω | lam < -(∑ i ∈ Finset.range n, Y i ω)} <
        Real.exp (-lam ^ 2 / (2 * ∑ i ∈ Finset.range n, (b i : ℝ) ^ 2)) := hlo
    linarith

/-- Lemma 2.4 (`\label{thm: Azuma}`, `\eqref{eqn: Azuma}`): strict Azuma–Hoeffding inequality for a
martingale `M` with bounded increments `|M (i + 1) - M i| ≤ c i` for `i < n`. -/
theorem azuma_hoeffding_strict {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ P) (n : ℕ) (c : ℕ → ℝ≥0)
    (hbound : ∀ i < n, ∀ᵐ ω ∂P, |M (i + 1) ω - M i ω| ≤ (c i : ℝ))
    {lam : ℝ} (hlam : 0 ≤ lam) (hsum : 0 < ∑ i ∈ Finset.range n, (c i : ℝ) ^ 2) :
    P.real {ω | lam < |M n ω - M 0 ω|} <
      2 * Real.exp (-lam ^ 2 / (2 * ∑ i ∈ Finset.range n, (c i : ℝ) ^ 2)) := by
  let ℱ' : Filtration ℕ mΩ :=
    ⟨fun i ↦ ℱ (i + 1), fun _ _ hij ↦ ℱ.mono (Nat.add_le_add_right hij 1), fun i ↦ ℱ.le (i + 1)⟩
  let Y : ℕ → Ω → ℝ := fun i ω ↦ M (i + 1) ω - M i ω
  have h_adapted : StronglyAdapted ℱ' Y := fun i ↦
    (hM.stronglyAdapted (i + 1)).sub ((hM.stronglyAdapted i).mono (ℱ.mono (Nat.le_succ i)))
  have hmean0 : ∫ ω, Y 0 ω ∂P = 0 := by
    have hcond : P[M 1 | ℱ 0] =ᵐ[P] M 0 := hM.condExp_ae_eq (Nat.zero_le 1)
    have heq : ∫ ω, M 0 ω ∂P = ∫ ω, M 1 ω ∂P := by
      rw [← integral_congr_ae hcond, integral_condExp (ℱ.le 0)]
    change ∫ ω, (M 1 ω - M 0 ω) ∂P = 0
    rw [integral_sub (hM.integrable 1) (hM.integrable 0), heq, sub_self]
  have hmean : ∀ i < n - 1, P[Y (i + 1) | ℱ' i] =ᵐ[P] 0 := fun i _ ↦ by
    have hsub : P[fun ω ↦ M (i + 2) ω - M (i + 1) ω | ℱ (i + 1)] =ᵐ[P]
        P[M (i + 2) | ℱ (i + 1)] - P[M (i + 1) | ℱ (i + 1)] :=
      condExp_sub (hM.integrable (i + 2)) (hM.integrable (i + 1)) (ℱ (i + 1))
    have h1 : P[M (i + 2) | ℱ (i + 1)] =ᵐ[P] M (i + 1) := hM.condExp_ae_eq (Nat.le_succ (i + 1))
    have h2 : P[M (i + 1) | ℱ (i + 1)] =ᵐ[P] M (i + 1) := hM.condExp_ae_eq le_rfl
    filter_upwards [hsub, h1, h2] with ω hsubω h1ω h2ω
    change (P[fun ω' ↦ M (i + 2) ω' - M (i + 1) ω' | ℱ (i + 1)]) ω = 0
    rw [hsubω, Pi.sub_apply, h1ω, h2ω, sub_self]
  have hsum_eq : ∀ ω : Ω, ∑ i ∈ Finset.range n, Y i ω = M n ω - M 0 ω := fun ω ↦ by
    simpa [Y] using Finset.sum_range_sub (fun i ↦ M i ω) n
  have haz := azuma_hoeffding_differences_strict h_adapted n hbound hmean0 hmean hlam hsum
  simpa [hsum_eq] using haz

/-! ### 3. Random Graph Binomial Laws -/

/-- Equality of `SimpleGraph.binomialRandom (Fin n) halfProb` and
`ProbabilityTheory.erdosRenyiMeasure (Fin n) halfProb` as measures. -/
theorem binomialRandom_halfProb_eq_erdosRenyiMeasure (n : ℕ) :
    SimpleGraph.binomialRandom (Fin n) halfProb =
      ProbabilityTheory.erdosRenyiMeasure (Fin n) halfProb := by
  ext A _
  have hreal := binomialRandom_halfProb_real_eq_erdosRenyiMeasure n A
  rw [measureReal_def, measureReal_def] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

private lemma hasLaw_of_bernoulliHomMeasure {n : ℕ} {α : Type*} [MeasurableSpace α]
    {f : SimpleGraph (Fin n) → α} {μ₀ : Measure α} (hf : Measurable f)
    (h : HasLaw (fun ω ↦ f (edgeBoolEquiv (Fin n) ω)) μ₀
      (bernoulliHomMeasure {e : Sym2 (Fin n) // ¬ e.IsDiag} halfProb)) :
    HasLaw f μ₀ (SimpleGraph.binomialRandom (Fin n) halfProb) := by
  refine ⟨hf.aemeasurable, ?_⟩
  rw [binomialRandom_halfProb_eq_erdosRenyiMeasure, erdosRenyiMeasure_def]
  have hm : Measurable (edgeBoolEquiv (Fin n)) := (edgeBoolMeasurableEquiv (Fin n)).measurable
  rw [Measure.map_map hf hm]
  exact h.map_eq

private lemma hasLaw_bool_toNat_eval {ι : Type*} (p : unitInterval) (i : ι) :
    HasLaw (fun ω : ι → Bool ↦ (ω i).toNat) Ber((1 : ℕ), 0, p) (bernoulliHomMeasure ι p) := by
  have hm_eval : Measurable (fun ω : ι → Bool ↦ ω i) := measurable_pi_apply i
  have hm_toNat : Measurable Bool.toNat := measurable_of_countable _
  refine ⟨(hm_toNat.comp hm_eval).aemeasurable, ?_⟩
  have hcomp : (fun ω : ι → Bool ↦ (ω i).toNat) = Bool.toNat ∘ (fun ω : ι → Bool ↦ ω i) := rfl
  rw [hcomp, ← Measure.map_map hm_toNat hm_eval, bernoulliHomMeasure_def,
    map_eval_bernoulliProdMeasure, map_bernoulliMeasure' true false hm_toNat p]
  simp

private lemma iIndepFun_bool_toNat_eval {ι : Type*} (p : unitInterval) :
    iIndepFun (fun (i : ι) (ω : ι → Bool) ↦ (ω i).toNat) (bernoulliHomMeasure ι p) := by
  have h := iIndepFun_eval_bernoulliProdMeasure (fun _ : ι ↦ p)
  rw [← bernoulliHomMeasure_def] at h
  exact h.comp (fun _ ↦ Bool.toNat) (fun _ ↦ measurable_of_countable _)

private lemma iIndepFun_of_measurable_blockSigma_local {Ω ι κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {β : κ → Type*} [∀ k, MeasurableSpace (β k)]
    {Z : ∀ k, Ω → β k} (hZ : iIndepFun Z μ) (hZ_meas : ∀ k, Measurable (Z k))
    {γ : ι → Type*} [∀ i, MeasurableSpace (γ i)]
    {B : ι → Set κ} (hB : Pairwise fun i j ↦ Disjoint (B i) (B j))
    {f : ∀ i, Ω → γ i} (hf : ∀ i, Measurable[TauCeti.Probability.blockSigma Z (B i)] (f i)) :
    iIndepFun f μ := by
  classical
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hs
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha]
    have hdisj : Disjoint (B a) (⋃ i ∈ s, B i) :=
      Set.disjoint_iUnion₂_right.2 fun i hi ↦ hB fun heq ↦ ha (heq ▸ hi)
    have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hZ hZ_meas hdisj
    have ha_meas : MeasurableSet[TauCeti.Probability.blockSigma Z (B a)] (f a ⁻¹' sets a) :=
      hf a (hs a (Finset.mem_insert_self a s))
    have hs_meas : MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ i ∈ s, B i)]
        (⋂ i ∈ s, f i ⁻¹' sets i) := MeasurableSet.biInter (Finset.countable_toSet s) fun i hi ↦
      TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hi) _
        (hf i (hs i (Finset.mem_insert_of_mem hi)))
    rw [(Indep_iff _ _ _).1 hind _ _ ha_meas hs_meas,
      ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)]

private lemma hasLaw_zero_one_bernoulli {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℕ} (hmW : Measurable W)
    (hW01 : ∀ ω, W ω = 0 ∨ W ω = 1) {p : unitInterval} (hp : P.real {ω | W ω = 1} = (p : ℝ)) :
    HasLaw W Ber((1 : ℕ), 0, p) P := by
  refine ⟨hmW.aemeasurable, ?_⟩
  let _ : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hmW .univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  match k with
  | 0 =>
    rw [map_measureReal_apply hmW (measurableSet_singleton 0),
      bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by simp) rfl]
    have hcompl : W ⁻¹' {0} = (W ⁻¹' {1})ᶜ := by
      ext ω
      rcases hW01 ω with h | h <;> simp [h]
    have hp' : P.real (W ⁻¹' {1}) = (p : ℝ) := hp
    rw [hcompl, measureReal_compl (hmW (measurableSet_singleton 1)), probReal_univ, hp']
  | 1 =>
    rw [map_measureReal_apply hmW (measurableSet_singleton 1),
      bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl (by simp)]
    exact hp
  | k + 2 =>
    rw [map_measureReal_apply hmW (measurableSet_singleton (k + 2)),
      bernoulliMeasure_real_apply_of_notMem_of_notMem p (measurableSet_singleton (k + 2))
        (by simp) (by simp)]
    have hemp : W ⁻¹' {k + 2} = ∅ := by
      ext ω
      rcases hW01 ω with h | h <;> simp [h]
    rw [hemp, measureReal_empty]

/-- Under `SimpleGraph.binomialRandom (Fin n) halfProb`, the induced edge count `inducedEdges G X`
has law `Bin(X.card.choose 2, halfProb)`. -/
theorem hasLaw_inducedEdges_binomialRandom (n : ℕ) (X : Finset (Fin n)) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦ inducedEdges G X)
      Bin(X.card.choose 2, halfProb) (SimpleGraph.binomialRandom (Fin n) halfProb) := by
  classical
  let ι := {e : Sym2 (Fin n) // ¬ e.IsDiag}
  let EX : Finset ι := Finset.univ.filter fun e : ι ↦ ∀ v ∈ e.1, v ∈ X
  have hEX_card : EX.card = X.card.choose 2 := by
    rw [← Fintype.card_coe, ← Fintype.card_coe X, ← Sym2.card_subtype_not_diag (α := X)]
    let f : {e : Sym2 X // ¬ e.IsDiag} → EX := fun e ↦
      ⟨⟨e.1.map Subtype.val, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v => simpa [Sym2.mk_isDiag_iff, Subtype.val_inj] using he⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv ↦ by
          rcases Sym2.mem_map.mp hv with ⟨w, _, rfl⟩; exact w.2⟩⟩
    refine (Fintype.card_of_bijective (f := f) ⟨?_, ?_⟩).symm
    · rintro ⟨e₁, _⟩ ⟨e₂, _⟩ h
      exact Subtype.ext (Sym2.map.injective Subtype.val_injective
        (congrArg (fun x : EX ↦ x.1.1) h))
    · rintro ⟨⟨e, he⟩, hmem⟩
      have hmem' := (Finset.mem_filter.mp hmem).2
      obtain ⟨⟨u, v⟩, rfl⟩ := Quot.exists_rep e
      change ¬ (s(u, v)).IsDiag at he
      have hu : u ∈ X := hmem' u (Sym2.mem_mk_left u v)
      have hv : v ∈ X := hmem' v (Sym2.mem_mk_right u v)
      have hne : (⟨u, hu⟩ : X) ≠ ⟨v, hv⟩ := fun h ↦
        Sym2.mk_isDiag_iff.not.mp he (congrArg Subtype.val h)
      exact ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), Sym2.mk_isDiag_iff.not.mpr hne⟩, Subtype.ext (Subtype.ext rfl)⟩
  have hsum_eq : ∀ ω : ι → Bool,
      inducedEdges (edgeBoolEquiv (Fin n) ω) X = ∑ e : EX, (ω e.1).toNat := by
    intro ω
    let _ : DecidableRel (edgeBoolEquiv (Fin n) ω).Adj := Classical.decRel _
    have hcard_filt :
        inducedEdges (edgeBoolEquiv (Fin n) ω) X =
          ((X.powersetCard 2).filter
            fun e ↦ ∀ u ∈ e, ∀ v ∈ e, u ≠ v → (edgeBoolEquiv (Fin n) ω).Adj u v).card := by
      rw [inducedEdges_eq_card_filter_powersetCard]
      congr 1
      exact Finset.filter_congr_decidable _ _ _
    rw [hcard_filt]
    have hsum_filt : ∑ e : EX, (ω e.1).toNat = (EX.filter fun e ↦ ω e = true).card := by
      rw [Finset.sum_coe_sort EX (fun e ↦ (ω e).toNat), Finset.card_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      cases ω e <;> simp
    rw [hsum_filt]
    refine (Finset.card_bij (fun e _ ↦ e.1.toFinset) ?_ ?_ ?_).symm
    · intro e he
      rw [Finset.mem_filter, Finset.mem_filter] at he
      rcases e with ⟨e, hnd⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
        have hu : u ∈ X := he.1.2 u (Sym2.mem_mk_left u v)
        have hv : v ∈ X := he.1.2 v (Sym2.mem_mk_right u v)
        have hadj : (edgeBoolEquiv (Fin n) ω).Adj u v :=
          (edgeBoolEquiv_adj (Fin n) ω u v).mpr ⟨huv, he.2⟩
        rw [Sym2.toFinset_mk_eq, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨fun z hz ↦ ?_, Finset.card_pair huv⟩, fun a ha b hb hab ↦ ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab rfl).elim
          · exact hadj
          · exact hadj.symm
          · exact (hab rfl).elim
    · rintro ⟨e₁, h₁⟩ _ ⟨e₂, h₂⟩ _ heq
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have huv₁ : u₁ ≠ v₁ := Sym2.mk_isDiag_iff.not.mp h₁
          rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq, Finset.ext_iff] at heq
          have hu : u₁ = u₂ ∨ u₁ = v₂ := by
            simpa only [Finset.mem_insert, Finset.mem_singleton] using (heq u₁).mp (by simp)
          have hv : v₁ = u₂ ∨ v₁ = v₂ := by
            simpa only [Finset.mem_insert, Finset.mem_singleton] using (heq v₁).mp (by simp)
          apply Subtype.ext
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact (huv₁ rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (huv₁ rfl).elim
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hs.1.2
      have hu : u ∈ X := hs.1.1 (by simp)
      have hv : v ∈ X := hs.1.1 (by simp)
      have hadj : (edgeBoolEquiv (Fin n) ω).Adj u v := hs.2 u (by simp) v (by simp) huv
      refine ⟨⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩, ?_, Sym2.toFinset_mk_eq⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, fun z hz ↦ ?_⟩, ((edgeBoolEquiv_adj (Fin n) ω u v).mp hadj).2⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
  have hind : iIndepFun (fun (e : EX) (ω : ι → Bool) ↦ (ω e.1).toNat)
      (bernoulliHomMeasure ι halfProb) :=
    (iIndepFun_bool_toNat_eval (ι := ι) halfProb).precomp Subtype.val_injective
  have hlaw_sum : HasLaw (fun ω : ι → Bool ↦ ∑ e : EX, (ω e.1).toNat)
      Bin(Fintype.card EX, halfProb) (bernoulliHomMeasure ι halfProb) :=
    TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind
      fun e ↦ hasLaw_bool_toNat_eval halfProb e.1
  rw [Fintype.card_coe, hEX_card] at hlaw_sum
  have hlaw_fun : HasLaw (fun ω : ι → Bool ↦ inducedEdges (edgeBoolEquiv (Fin n) ω) X)
      Bin(X.card.choose 2, halfProb) (bernoulliHomMeasure ι halfProb) := by
    simpa only [← hsum_eq] using hlaw_sum
  have hm : Measurable (fun G : SimpleGraph (Fin n) ↦ inducedEdges G X) := by
    intro s _
    change @MeasurableSet _ inferInstance _
    rw [SimpleGraph.measurableSpace_simpleGraph_eq_top]
    trivial
  exact hasLaw_of_bernoulliHomMeasure hm hlaw_fun

/-- Success probability $\binom{s}{j} 2^{-s}$ for a vertex outside $S$ of size $s$ to have $j$
neighbors in $S$ in $G(n, 1/2)$. -/
noncomputable def extNeighborProb (s j : ℕ) : unitInterval :=
  ⟨(s.choose j : ℝ) / (2 : ℝ) ^ s,
    div_nonneg (Nat.cast_nonneg _) (by positivity),
    (div_le_one (by positivity)).2 (by exact_mod_cast Nat.choose_le_two_pow s j)⟩

lemma extNeighborProb_def (s j : ℕ) :
    extNeighborProb s j =
      ⟨(s.choose j : ℝ) / (2 : ℝ) ^ s,
        div_nonneg (Nat.cast_nonneg _) (by positivity),
        (div_le_one (by positivity)).2 (by exact_mod_cast Nat.choose_le_two_pow s j)⟩ := by
  rfl

@[simp]
theorem coe_extNeighborProb (s j : ℕ) :
    (extNeighborProb s j : ℝ) = (s.choose j : ℝ) / (2 : ℝ) ^ s := by
  rfl

/-- Expectation bridge `(n - s) * extNeighborProb s j = muExt n s j` when `s ≤ n`. -/
theorem sub_mul_coe_extNeighborProb {n s j : ℕ} (hsn : s ≤ n) :
    ((n - s : ℕ) : ℝ) * (extNeighborProb s j : ℝ) = muExt n s j := by
  rw [coe_extNeighborProb, muExt_def, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hsn h).elim),
    Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv]
  ring

/-- Success probability $\binom{s - 1}{j - 1} 2^{-s}$ for a vertex outside $S$ of size $s \ge 1$
to have $j \ge 1$ neighbors in $S$ including a fixed $x \in S$ in $G(n, 1/2)$. -/
noncomputable def extNeighborAdjProb (s j : ℕ) : unitInterval :=
  ⟨((s - 1).choose (j - 1) : ℝ) / (2 : ℝ) ^ s,
    div_nonneg (Nat.cast_nonneg _) (by positivity),
    (div_le_one (by positivity)).2 <| by
      have h1 : (s - 1).choose (j - 1) ≤ 2 ^ (s - 1) := Nat.choose_le_two_pow _ _
      have h2 : 2 ^ (s - 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le s 1)
      exact_mod_cast h1.trans h2⟩

lemma extNeighborAdjProb_def (s j : ℕ) :
    extNeighborAdjProb s j =
      ⟨((s - 1).choose (j - 1) : ℝ) / (2 : ℝ) ^ s,
        div_nonneg (Nat.cast_nonneg _) (by positivity),
        (div_le_one (by positivity)).2 <| by
          have h1 : (s - 1).choose (j - 1) ≤ 2 ^ (s - 1) := Nat.choose_le_two_pow _ _
          have h2 : 2 ^ (s - 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le s 1)
          exact_mod_cast h1.trans h2⟩ := by
  rfl

@[simp]
theorem coe_extNeighborAdjProb (s j : ℕ) :
    (extNeighborAdjProb s j : ℝ) = ((s - 1).choose (j - 1) : ℝ) / (2 : ℝ) ^ s := by
  rfl

/-- Expectation bridge `(n - s) * extNeighborAdjProb s j = omegaExt n s j` when `s ≤ n`, `1 ≤ s`,
and `1 ≤ j`. -/
theorem sub_mul_coe_extNeighborAdjProb {n s j : ℕ} (hsn : s ≤ n) (hs : 1 ≤ s) (hj : 1 ≤ j) :
    ((n - s : ℕ) : ℝ) * (extNeighborAdjProb s j : ℝ) = omegaExt n s j := by
  have hs0 : s ≠ 0 := by omega
  have hj0 : j ≠ 0 := by omega
  rw [coe_extNeighborAdjProb, omegaExt_def,
    ite_eq_right_iff.mpr (by intro h; simp [not_lt.mpr hsn, hs0, hj0] at h),
    Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv]
  ring

private lemma starBlock_pairwise_disjoint {n : ℕ} (S : Finset (Fin n)) :
    Pairwise fun (v₁ v₂ : {v : Fin n // v ∈ Finset.univ \ S}) ↦
      Disjoint
        {e : {e : Sym2 (Fin n) // ¬ e.IsDiag} | ∃ u ∈ S, e.1 = s(v₁.1, u)}
        {e : {e : Sym2 (Fin n) // ¬ e.IsDiag} | ∃ u ∈ S, e.1 = s(v₂.1, u)} := by
  intro v₁ v₂ hne
  rw [Set.disjoint_left]
  rintro e ⟨u₁, hu₁, he₁⟩ ⟨u₂, hu₂, he₂⟩
  have heq : s(v₁.1, u₁) = s(v₂.1, u₂) := he₁.symm.trans he₂
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨hv, _⟩ | ⟨hv, _⟩
  · exact hne (Subtype.ext hv)
  · exact (Finset.mem_sdiff.mp v₁.2).2 (hv ▸ hu₂)

private lemma inducedDeg_edgeBoolEquiv_eq_sum {n : ℕ} (S : Finset (Fin n)) {v : Fin n}
    (hv : v ∉ S) (ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool) :
    inducedDeg (edgeBoolEquiv (Fin n) ω) S v =
      ∑ u : S, (ω ⟨s(v, u.1), Sym2.mk_isDiag_iff.not.mpr (fun h ↦ hv (h ▸ u.2))⟩).toNat := by
  classical
  rw [inducedDeg_eq_card_filter, Finset.card_filter,
    ← Finset.sum_attach (s := S) (f := fun u ↦ if (edgeBoolEquiv (Fin n) ω).Adj v u then 1 else 0)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hvu : v ≠ u.1 := fun h ↦ hv (h ▸ u.2)
  have hadj : (edgeBoolEquiv (Fin n) ω).Adj v u.1 ↔
      ω ⟨s(v, u.1), Sym2.mk_isDiag_iff.not.mpr hvu⟩ = true := by
    rw [edgeBoolEquiv_adj]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hvu, h⟩⟩
  cases hval : ω ⟨s(v, u.1), Sym2.mk_isDiag_iff.not.mpr hvu⟩ <;> simp [hadj, hval]

private lemma inducedDeg_edgeBoolEquiv_measurable_blockSigma {n : ℕ} (S : Finset (Fin n))
    (T : Finset (Fin n)) (hTS : T ⊆ S) {v : Fin n} (hv : v ∉ S) :
    Measurable[TauCeti.Probability.blockSigma
      (fun (e : {e : Sym2 (Fin n) // ¬ e.IsDiag}) (ω : _ → Bool) ↦ ω e)
      {e | ∃ u ∈ S, e.1 = s(v, u)}]
      (fun ω ↦ inducedDeg (edgeBoolEquiv (Fin n) ω) T v) := by
  have hvT : v ∉ T := fun h ↦ hv (hTS h)
  have hfun : (fun ω ↦ inducedDeg (edgeBoolEquiv (Fin n) ω) T v) =
      fun ω ↦ ∑ u : T,
        (ω ⟨s(v, u.1), Sym2.mk_isDiag_iff.not.mpr (fun h ↦ hvT (h ▸ u.2))⟩).toNat := by
    ext ω; exact inducedDeg_edgeBoolEquiv_eq_sum T hvT ω
  rw [hfun]
  refine Finset.measurable_fun_sum Finset.univ fun u _ ↦ ?_
  refine (measurable_of_countable Bool.toNat).comp ?_
  let evu : {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
    ⟨s(v, u.1), Sym2.mk_isDiag_iff.not.mpr fun h : v = u.1 ↦ hvT (h ▸ u.2)⟩
  exact TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := fun (e : {e : Sym2 (Fin n) // ¬ e.IsDiag}) (ω : _ → Bool) ↦ ω e)
    (i := evu) ⟨u.1, hTS u.2, rfl⟩

private lemma hasLaw_inducedDeg_bernoulliHomMeasure {n : ℕ} (S : Finset (Fin n)) {v : Fin n}
    (hv : v ∉ S) :
    HasLaw (fun ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool ↦
        inducedDeg (edgeBoolEquiv (Fin n) ω) S v)
      Bin(S.card, halfProb)
      (bernoulliHomMeasure {e : Sym2 (Fin n) // ¬ e.IsDiag} halfProb) := by
  let ι := {e : Sym2 (Fin n) // ¬ e.IsDiag}
  let φ : S → ι := fun u ↦ ⟨s(v, u.1), Sym2.mk_isDiag_iff.not.mpr (fun h ↦ hv (h ▸ u.2))⟩
  have hφ_inj : Function.Injective φ := by
    intro u₁ u₂ heq
    have hs : s(v, u₁.1) = s(v, u₂.1) := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨_, hu⟩ | ⟨hvu, _⟩
    · exact Subtype.ext hu
    · exact (hv (hvu ▸ u₂.2)).elim
  have hind : iIndepFun (fun (u : S) (ω : ι → Bool) ↦ (ω (φ u)).toNat)
      (bernoulliHomMeasure ι halfProb) :=
    (iIndepFun_bool_toNat_eval (ι := ι) halfProb).precomp hφ_inj
  have hlaw : HasLaw (fun ω : ι → Bool ↦ ∑ u : S, (ω (φ u)).toNat)
      Bin(Fintype.card S, halfProb) (bernoulliHomMeasure ι halfProb) :=
    TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind fun u ↦
      hasLaw_bool_toNat_eval halfProb (φ u)
  rw [Fintype.card_coe] at hlaw
  have hfun : (fun ω : ι → Bool ↦ inducedDeg (edgeBoolEquiv (Fin n) ω) S v) =
      fun ω ↦ ∑ u : S, (ω (φ u)).toNat := funext (inducedDeg_edgeBoolEquiv_eq_sum S hv)
  rwa [hfun]

private lemma binomial_halfProb_real_singleton (s j : ℕ) :
    Bin(s, halfProb).real {j} = (extNeighborProb s j : ℝ) := by
  rw [binomial_real_singleton, coe_extNeighborProb]
  by_cases hjs : j ≤ s
  · have hhalf : (1 - (halfProb : ℝ)) = (halfProb : ℝ) := by rw [coe_halfProb]; norm_num
    rw [hhalf, mul_assoc, ← pow_add, Nat.add_sub_of_le hjs, coe_halfProb, one_div, inv_pow,
      div_eq_mul_inv]
  · have hj0 : s.choose j = 0 := Nat.choose_eq_zero_of_lt (not_le.mp hjs)
    simp [hj0]

private lemma hasLaw_card_sdiff_filter_starBlock {n : ℕ} (S : Finset (Fin n))
    (Q : SimpleGraph (Fin n) → Fin n → Prop) [∀ G v, Decidable (Q G v)] (p : unitInterval)
    (hmQ : ∀ v : Fin n, v ∉ S →
      MeasurableSet[TauCeti.Probability.blockSigma
        (fun (e : {e : Sym2 (Fin n) // ¬ e.IsDiag}) (ω : _ → Bool) ↦ ω e)
        {e | ∃ u ∈ S, e.1 = s(v, u)}]
        {ω | Q (edgeBoolEquiv (Fin n) ω) v})
    (hprob : ∀ v : Fin n, v ∉ S →
      (bernoulliHomMeasure {e : Sym2 (Fin n) // ¬ e.IsDiag} halfProb).real
        {ω | Q (edgeBoolEquiv (Fin n) ω) v} = (p : ℝ)) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦ ((Finset.univ \ S).filter fun v ↦ Q G v).card)
      Bin(n - S.card, p) (SimpleGraph.binomialRandom (Fin n) halfProb) := by
  classical
  let ι := {e : Sym2 (Fin n) // ¬ e.IsDiag}
  let ν := bernoulliHomMeasure ι halfProb
  let Vrem := (Finset.univ : Finset (Fin n)) \ S
  let Z : ι → (ι → Bool) → Bool := fun e ω ↦ ω e
  let B : Vrem → Set ι := fun v ↦ {e : ι | ∃ u ∈ S, e.1 = s(v.1, u)}
  let Y : Vrem → (ι → Bool) → ℕ :=
    fun v ω ↦ if Q (edgeBoolEquiv (Fin n) ω) v.1 then 1 else 0
  have hmZ : ∀ e : ι, Measurable (Z e) := fun e ↦ measurable_pi_apply e
  have hindZ : iIndepFun Z ν := by
    have h := iIndepFun_eval_bernoulliProdMeasure (fun _ : ι ↦ halfProb)
    rwa [← bernoulliHomMeasure_def] at h
  have hmY_block : ∀ v : Vrem, Measurable[TauCeti.Probability.blockSigma Z (B v)] (Y v) :=
    fun v ↦ Measurable.ite (hmQ v.1 (Finset.mem_sdiff.mp v.2).2) measurable_const measurable_const
  have hindY : iIndepFun Y ν :=
    iIndepFun_of_measurable_blockSigma_local hindZ hmZ (starBlock_pairwise_disjoint S) hmY_block
  have hlawY : ∀ v : Vrem, HasLaw (Y v) Ber((1 : ℕ), 0, p) ν := fun v ↦ by
    have hv : v.1 ∉ S := (Finset.mem_sdiff.mp v.2).2
    have hmY_v : Measurable (Y v) :=
      (hmY_block v).mono (TauCeti.Probability.blockSigma_le (B v) fun e _ ↦ hmZ e) le_rfl
    have h01 : ∀ ω, Y v ω = 0 ∨ Y v ω = 1 := fun ω ↦ by
      dsimp [Y]; split_ifs <;> simp
    have hp_v : ν.real {ω | Y v ω = 1} = (p : ℝ) := by
      have heq : {ω : ι → Bool | Y v ω = 1} = {ω | Q (edgeBoolEquiv (Fin n) ω) v.1} := by
        ext ω
        change (Y v ω = 1) ↔ Q (edgeBoolEquiv (Fin n) ω) v.1
        dsimp [Y]
        by_cases h : Q (edgeBoolEquiv (Fin n) ω) v.1
        · simp [h]
        · simp [h]
      rw [heq]
      exact hprob v.1 hv
    exact hasLaw_zero_one_bernoulli hmY_v h01 hp_v
  have hlaw_sum : HasLaw (fun ω : ι → Bool ↦ ∑ v : Vrem, Y v ω)
      Bin(Fintype.card Vrem, p) ν :=
    TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindY hlawY
  have hVrem_card : Fintype.card Vrem = n - S.card := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin]
  rw [hVrem_card] at hlaw_sum
  have hcard_eq : ∀ ω : ι → Bool,
      ((Finset.univ \ S).filter fun v ↦ Q (edgeBoolEquiv (Fin n) ω) v).card =
        ∑ v : Vrem, Y v ω := fun ω ↦ by
    rw [Finset.card_filter]
    change (∑ v ∈ Vrem, if Q (edgeBoolEquiv (Fin n) ω) v then 1 else 0) = _
    rw [← Finset.sum_coe_sort Vrem (fun v ↦ if Q (edgeBoolEquiv (Fin n) ω) v then 1 else 0)]
  have hlaw_fun : HasLaw
      (fun ω : ι → Bool ↦ ((Finset.univ \ S).filter fun v ↦ Q (edgeBoolEquiv (Fin n) ω) v).card)
      Bin(n - S.card, p) ν := by
    simpa only [← hcard_eq] using hlaw_sum
  have hm : Measurable (fun G : SimpleGraph (Fin n) ↦
      ((Finset.univ \ S).filter fun v ↦ Q G v).card) := by
    intro s _
    change @MeasurableSet _ inferInstance _
    rw [SimpleGraph.measurableSpace_simpleGraph_eq_top]
    trivial
  exact hasLaw_of_bernoulliHomMeasure hm hlaw_fun

/-- Under `SimpleGraph.binomialRandom (Fin n) halfProb`, `|(extNeighbors G S j)|` has law
`Bin(n - S.card, extNeighborProb S.card j)`. -/
theorem hasLaw_card_extNeighbors_binomialRandom (n : ℕ) (S : Finset (Fin n)) (j : ℕ) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦ (extNeighbors G S j).card)
      Bin(n - S.card, extNeighborProb S.card j) (SimpleGraph.binomialRandom (Fin n) halfProb) := by
  classical
  have h := hasLaw_card_sdiff_filter_starBlock S (fun G v ↦ inducedDeg G S v = j)
    (extNeighborProb S.card j)
    (fun v hv ↦ (inducedDeg_edgeBoolEquiv_measurable_blockSigma S S Subset.rfl hv)
      (measurableSet_singleton j))
    (fun v hv ↦ by
      rw [(hasLaw_inducedDeg_bernoulliHomMeasure S hv).measureReal_eq
        (p := fun k : ℕ ↦ k = j) (measurableSet_singleton j)]
      simpa using binomial_halfProb_real_singleton S.card j)
  convert h using 2
  congr 1
  ext v
  simp [mem_extNeighbors_iff]

/-- Under `SimpleGraph.binomialRandom (Fin n) halfProb`, for `x ∈ S` and `1 ≤ j`,
`|(extNeighborsAdj G S x j)|` has law `Bin(n - S.card, extNeighborAdjProb S.card j)`. -/
theorem hasLaw_card_extNeighborsAdj_binomialRandom (n : ℕ) (S : Finset (Fin n)) {x : Fin n}
    (hx : x ∈ S) {j : ℕ} (hj : 1 ≤ j) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦ (extNeighborsAdj G S x j).card)
      Bin(n - S.card, extNeighborAdjProb S.card j)
      (SimpleGraph.binomialRandom (Fin n) halfProb) := by
  classical
  let ι := {e : Sym2 (Fin n) // ¬ e.IsDiag}
  let ν := bernoulliHomMeasure ι halfProb
  let Z : ι → (ι → Bool) → Bool := fun e ω ↦ ω e
  have hmZ : ∀ e : ι, Measurable (Z e) := fun e ↦ measurable_pi_apply e
  have hindZ : iIndepFun Z ν := by
    have h := iIndepFun_eval_bernoulliProdMeasure (fun _ : ι ↦ halfProb)
    rwa [← bernoulliHomMeasure_def] at h
  have hmQ : ∀ v : Fin n, v ∉ S →
      MeasurableSet[TauCeti.Probability.blockSigma Z {e : ι | ∃ u ∈ S, e.1 = s(v, u)}]
        {ω | inducedDeg (edgeBoolEquiv (Fin n) ω) S v = j ∧
          (edgeBoolEquiv (Fin n) ω).Adj v x} := by
    intro v hv
    have hvx : v ≠ x := fun h ↦ hv (h ▸ hx)
    let evx : ι := ⟨s(v, x), Sym2.mk_isDiag_iff.not.mpr hvx⟩
    have hevx_mem : evx ∈ {e : ι | ∃ u ∈ S, e.1 = s(v, u)} := ⟨x, hx, rfl⟩
    have hadj_set : MeasurableSet[TauCeti.Probability.blockSigma Z {e : ι | ∃ u ∈ S, e.1 = s(v, u)}]
        {ω | (edgeBoolEquiv (Fin n) ω).Adj v x} := by
      have heq : {ω : ι → Bool | (edgeBoolEquiv (Fin n) ω).Adj v x} = Z evx ⁻¹' {true} := by
        ext ω
        rw [Set.mem_ofPred_eq, edgeBoolEquiv_adj, Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hvx, h⟩⟩
      rw [heq]
      exact (TauCeti.Probability.measurable_blockSigma_of_mem hevx_mem)
        (measurableSet_singleton true)
    exact ((inducedDeg_edgeBoolEquiv_measurable_blockSigma S S Subset.rfl hv)
      (measurableSet_singleton j)).inter hadj_set
  have hprob : ∀ v : Fin n, v ∉ S →
      ν.real {ω | inducedDeg (edgeBoolEquiv (Fin n) ω) S v = j ∧
        (edgeBoolEquiv (Fin n) ω).Adj v x} = (extNeighborAdjProb S.card j : ℝ) := by
    intro v hv
    have hvx : v ≠ x := fun h ↦ hv (h ▸ hx)
    let evx : ι := ⟨s(v, x), Sym2.mk_isDiag_iff.not.mpr hvx⟩
    let S' := S.erase x
    have hvS' : v ∉ S' := fun h ↦ hv (Finset.erase_subset x S h)
    have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hx
    have hsplit : ∀ ω : ι → Bool,
        (inducedDeg (edgeBoolEquiv (Fin n) ω) S v = j ∧
          (edgeBoolEquiv (Fin n) ω).Adj v x) ↔
        (inducedDeg (edgeBoolEquiv (Fin n) ω) S' v = j - 1 ∧ ω evx = true) := by
      intro ω
      have hadj_iff : (edgeBoolEquiv (Fin n) ω).Adj v x ↔ ω evx = true := by
        rw [edgeBoolEquiv_adj]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hvx, h⟩⟩
      have hdeg_add : inducedDeg (edgeBoolEquiv (Fin n) ω) S v =
          inducedDeg (edgeBoolEquiv (Fin n) ω) S' v +
            if (edgeBoolEquiv (Fin n) ω).Adj v x then 1 else 0 := by
        rw [inducedDeg_eq_card_filter, inducedDeg_eq_card_filter]
        have hpart : S.filter ((edgeBoolEquiv (Fin n) ω).Adj v) =
            (if (edgeBoolEquiv (Fin n) ω).Adj v x then {x} else ∅) ∪
              S'.filter ((edgeBoolEquiv (Fin n) ω).Adj v) := by
          ext u
          simp only [S', Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
          split_ifs with hadj
          · simp only [Finset.mem_singleton]
            by_cases hux : u = x
            · subst hux
              exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨hx, hadj⟩⟩
            · exact ⟨fun ⟨huS, hadju⟩ ↦ Or.inr ⟨⟨hux, huS⟩, hadju⟩,
                fun h ↦ h.elim (fun h ↦ (hux h).elim) fun ⟨⟨_, huS⟩, hadju⟩ ↦ ⟨huS, hadju⟩⟩
          · simp only [Finset.notMem_empty, false_or]
            exact ⟨fun ⟨huS, hadju⟩ ↦ ⟨⟨fun hux ↦ hadj (hux ▸ hadju), huS⟩, hadju⟩,
              fun ⟨⟨_, huS⟩, hadju⟩ ↦ ⟨huS, hadju⟩⟩
        have hdisj : Disjoint (if (edgeBoolEquiv (Fin n) ω).Adj v x then {x} else ∅)
            (S'.filter ((edgeBoolEquiv (Fin n) ω).Adj v)) := by
          split_ifs <;> simp [S']
        rw [hpart, Finset.card_union_of_disjoint hdisj, add_comm]
        congr 1; split_ifs <;> simp
      constructor
      · rintro ⟨hdeg, hadj⟩
        rw [hdeg_add, ite_eq_left_iff.mpr (fun hn ↦ (hn hadj).elim)] at hdeg
        exact ⟨by omega, hadj_iff.mp hadj⟩
      · rintro ⟨hdeg', hω⟩
        have hadj : (edgeBoolEquiv (Fin n) ω).Adj v x := hadj_iff.mpr hω
        rw [hdeg_add, ite_eq_left_iff.mpr (fun hn ↦ (hn hadj).elim), hdeg']
        exact ⟨by omega, hadj⟩
    let B1 : Set ι := {e : ι | ∃ u ∈ S', e.1 = s(v, u)}
    let B2 : Set ι := {evx}
    have hB12 : Disjoint B1 B2 := by
      rw [Set.disjoint_singleton_right]
      rintro ⟨u, hu, heq⟩
      have hs : s(v, u) = s(v, x) := heq.symm
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨_, hux⟩ | ⟨hvu, _⟩
      · rw [hux] at hu
        exact Finset.notMem_erase x S hu
      · exact hvx hvu
    let f1 : (ι → Bool) → ℕ := fun ω ↦ inducedDeg (edgeBoolEquiv (Fin n) ω) S' v
    let f2 : (ι → Bool) → Bool := Z evx
    have hf1_mB : Measurable[TauCeti.Probability.blockSigma Z B1] f1 :=
      inducedDeg_edgeBoolEquiv_measurable_blockSigma S' S' Subset.rfl hvS'
    have hf2_mB : Measurable[TauCeti.Probability.blockSigma Z B2] f2 :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := B2) (i := evx)
        (Set.mem_singleton evx)
    have hind12 : IndepFun f1 f2 ν :=
      ProbabilityTheory.indep_of_indep_of_le
        (TauCeti.Probability.indep_blockSigma_of_disjoint hindZ hmZ hB12)
        hf1_mB.comap_le hf2_mB.comap_le
    have hA_eq : {ω : ι → Bool | inducedDeg (edgeBoolEquiv (Fin n) ω) S v = j ∧
        (edgeBoolEquiv (Fin n) ω).Adj v x} = (f1 ⁻¹' {j - 1}) ∩ (f2 ⁻¹' {true}) := by
      ext ω; exact hsplit ω
    have hprob_inter : ν ((f1 ⁻¹' {j - 1}) ∩ (f2 ⁻¹' {true})) =
        ν (f1 ⁻¹' {j - 1}) * ν (f2 ⁻¹' {true}) :=
      hind12.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton (j - 1))
        (measurableSet_singleton true)
    have hprob1 : ν.real (f1 ⁻¹' {j - 1}) = (extNeighborProb S'.card (j - 1) : ℝ) := by
      change ν.real {ω | inducedDeg (edgeBoolEquiv (Fin n) ω) S' v = j - 1} = _
      rw [(hasLaw_inducedDeg_bernoulliHomMeasure S' hvS').measureReal_eq
        (p := fun k : ℕ ↦ k = j - 1) (measurableSet_singleton (j - 1))]
      simpa using binomial_halfProb_real_singleton S'.card (j - 1)
    have hprob2 : ν.real (f2 ⁻¹' {true}) = 1 / 2 := by
      change (bernoulliHomMeasure ι halfProb).real {ω | ω evx = true} = 1 / 2
      rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true, coe_halfProb]
    rw [hA_eq, measureReal_def, hprob_inter, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, hprob1, hprob2, hS'_card, coe_extNeighborProb, coe_extNeighborAdjProb]
    have hS1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hx⟩
    have hpow : (2 : ℝ) ^ (S.card - 1) * 2 = (2 : ℝ) ^ S.card := by
      rw [← pow_succ, Nat.sub_add_cancel hS1]
    field_simp
    rw [mul_assoc, hpow]
  have h := hasLaw_card_sdiff_filter_starBlock S (fun G v ↦ inducedDeg G S v = j ∧ G.Adj v x)
    (extNeighborAdjProb S.card j) hmQ hprob
  convert h using 2
  congr 1
  ext v
  simp [mem_extNeighborsAdj_iff, mem_extNeighbors_iff, and_assoc]

/-! ### 4. Fact 3.1: $G(n, 1/2)$ Satisfies Property $\mathscr{P}_1$ w.h.p. -/

private lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : (1 : ℝ) < Real.log n := by
  have hexp : Real.exp 1 < (n : ℝ) := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9]
  have h := Real.log_lt_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at h

private lemma not_inPM_inducedEdges_empty_of_le {n : ℕ} {X : Finset (Fin n)}
    (h : X.card ≤ 1 ∨ 1 ≤ 4 * Real.sqrt (Real.log n / (X.card : ℝ))) :
    {G : SimpleGraph (Fin n) | ¬ InPM (inducedEdges G X : ℝ)
      ((1 / 2 : ℝ) * (X.card.choose 2 : ℝ))
      (2 * Real.sqrt (Real.log n / (X.card : ℝ)) * (X.card.choose 2 : ℝ))} = ∅ := by
  ext G
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
  rcases h with hx1 | hrad
  · have he0 := inducedEdges_eq_zero_of_card_le_one G hx1
    have hc0 : X.card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [he0, hc0]
    simp [inPM_iff]
  · rw [inPM_iff]
    have hleR : (inducedEdges G X : ℝ) ≤ (X.card.choose 2 : ℝ) := by
      exact_mod_cast inducedEdges_le_choose_two G X
    have hnnR : (0 : ℝ) ≤ (inducedEdges G X : ℝ) := Nat.cast_nonneg _
    have hm_nn : (0 : ℝ) ≤ (X.card.choose 2 : ℝ) := Nat.cast_nonneg _
    have hcoef : (1 / 2 : ℝ) ≤ 2 * Real.sqrt (Real.log n / (X.card : ℝ)) := by linarith
    constructor <;> nlinarith

private lemma cast_choose_two_eq_mul_sub {x : ℕ} :
    (x.choose 2 : ℝ) = (x : ℝ) * ((x : ℝ) - 1) / 2 := by
  cases x with
  | zero => norm_num
  | succ m =>
    have h2 : 2 * (m + 1).choose 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, mul_comm]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self (m + 1)).two_dvd
    have h2r : (2 : ℝ) * ((m + 1).choose 2 : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
      exact_mod_cast h2
    push_cast at h2r ⊢; linarith

private lemma binomialRandom_not_inPM_inducedEdges_le {n : ℕ} (hn : 3 ≤ n) (X : Finset (Fin n))
    (hx2 : 2 ≤ X.card) (hrad : 4 * Real.sqrt (Real.log n / (X.card : ℝ)) < 1) :
    (SimpleGraph.binomialRandom (Fin n) halfProb).real
        {G : SimpleGraph (Fin n) | ¬ InPM (inducedEdges G X : ℝ)
          ((1 / 2 : ℝ) * (X.card.choose 2 : ℝ))
          (2 * Real.sqrt (Real.log n / (X.card : ℝ)) * (X.card.choose 2 : ℝ))} ≤
      2 * (n : ℝ) ^ (-(4 / 3 : ℝ) * ((X.card : ℝ) - 1)) := by
  have hlog : (1 : ℝ) < Real.log n := one_lt_log_of_three_le hn
  have hx_pos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast (by omega : 0 < X.card)
  have hε0 : 0 < 4 * Real.sqrt (Real.log n / (X.card : ℝ)) := by positivity
  let ε : ℝ := 4 * Real.sqrt (Real.log n / (X.card : ℝ))
  let μ : ℝ := (halfProb : ℝ) * (X.card.choose 2 : ℝ)
  have hμ_eq : μ = (1 / 2 : ℝ) * (X.card.choose 2 : ℝ) := by simp [μ]
  have hεμ_eq : ε * μ = 2 * Real.sqrt (Real.log n / (X.card : ℝ)) * (X.card.choose 2 : ℝ) := by
    rw [hμ_eq]; dsimp [ε]; ring
  have hsub : {G : SimpleGraph (Fin n) | ¬ InPM (inducedEdges G X : ℝ)
      ((1 / 2 : ℝ) * (X.card.choose 2 : ℝ))
      (2 * Real.sqrt (Real.log n / (X.card : ℝ)) * (X.card.choose 2 : ℝ))} ⊆
      {G : SimpleGraph (Fin n) | ε * μ ≤ |(inducedEdges G X : ℝ) - μ|} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, inPM_iff_abs_sub_le, not_le] at hG ⊢
    rw [← hμ_eq, ← hεμ_eq] at hG
    exact hG.le
  have hch := binomial_chernoff_two_sided (hasLaw_inducedEdges_binomialRandom n X) hε0 hrad
  have hmono := (measureReal_mono hsub (measure_ne_top _ _)).trans hch.le
  refine hmono.trans_eq ?_
  have hdiv_nn : 0 ≤ Real.log n / (X.card : ℝ) := by positivity
  have hsq : ε ^ 2 = 16 * (Real.log n / (X.card : ℝ)) := by
    dsimp [ε]; rw [mul_pow, Real.sq_sqrt hdiv_nn]; norm_num
  have hexp_eq : -(ε ^ 2 * ((halfProb : ℝ) * (X.card.choose 2 : ℝ)) / 3) =
      (-(4 / 3 : ℝ) * ((X.card : ℝ) - 1)) * Real.log n := by
    rw [coe_halfProb, hsq, cast_choose_two_eq_mul_sub]
    field_simp [hx_pos.ne']; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [hexp_eq, Real.rpow_def_of_pos hn_pos, mul_comm (Real.log n)]

/-- Fact 3.1 (`\label{thm: Fact3.1}`), quantitative form: for `n ≥ 3`, the failure probability of
`SatisfiesP1` under `SimpleGraph.binomialRandom (Fin n) halfProb` is at most `2 * n ^ (-10/3)`. -/
theorem fact3_1_not_satisfiesP1_le {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.binomialRandom (Fin n) halfProb).real
        {G : SimpleGraph (Fin n) | ¬ SatisfiesP1 G} ≤
      2 * (n : ℝ) ^ (-(10 / 3 : ℝ)) := by
  classical
  have hlog : (1 : ℝ) < Real.log n := one_lt_log_of_three_le hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let bad : Finset (Fin n) → Set (SimpleGraph (Fin n)) := fun X ↦
    {G : SimpleGraph (Fin n) | ¬ InPM (inducedEdges G X : ℝ)
      ((1 / 2 : ℝ) * (X.card.choose 2 : ℝ))
      (2 * Real.sqrt (Real.log n / (X.card : ℝ)) * (X.card.choose 2 : ℝ))}
  let S : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun X : Finset (Fin n) ↦
      2 ≤ X.card ∧ 4 * Real.sqrt (Real.log n / (X.card : ℝ)) < 1
  have hsub : {G : SimpleGraph (Fin n) | ¬ SatisfiesP1 G} ⊆ ⋃ X ∈ S, bad X := by
    intro G hG
    simp only [Set.mem_ofPred_eq, satisfiesP1_iff, not_forall, Fintype.card_fin] at hG
    obtain ⟨X, hX⟩ := hG
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ X, ?_⟩) hX
    by_contra hnot
    have hor : X.card ≤ 1 ∨ 1 ≤ 4 * Real.sqrt (Real.log n / (X.card : ℝ)) := by
      by_cases h2 : 2 ≤ X.card
      · right; exact le_of_not_gt fun hlt ↦ hnot ⟨h2, hlt⟩
      · left; omega
    have hemp := not_inPM_inducedEdges_empty_of_le hor
    have hGX : G ∈ bad X := hX
    rw [show bad X = ∅ from hemp] at hGX
    exact hGX
  have hX17 : ∀ X ∈ S, 17 ≤ X.card := by
    intro X hX
    rcases (Finset.mem_filter.mp hX).2 with ⟨hx2, hrad⟩
    have hx_pos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast (by omega : 0 < X.card)
    have hlt_sq : (4 * Real.sqrt (Real.log n / (X.card : ℝ))) ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ hrad (by positivity) (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hlt_sq
    have h16 : 16 * Real.log n < (X.card : ℝ) := by
      have h1 : (4 : ℝ) ^ 2 * (Real.log n / (X.card : ℝ)) < 1 := by linarith
      rw [← mul_div_assoc] at h1
      have h2 := (div_lt_one hx_pos).mp h1
      linarith
    have hxR : (16 : ℝ) < (X.card : ℝ) := by linarith
    have hxNat : 16 < X.card := by exact_mod_cast hxR
    omega
  have hS_sub : S ⊆ (Finset.Icc 17 n).biUnion fun x ↦
      (Finset.univ : Finset (Fin n)).powersetCard x := by
    intro X hX
    refine Finset.mem_biUnion.mpr ⟨X.card, Finset.mem_Icc.mpr ⟨hX17 X hX, ?_⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X, rfl⟩⟩
    simpa using Finset.card_le_univ X
  have hdisj : ((Finset.Icc 17 n : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun x ↦ (Finset.univ : Finset (Fin n)).powersetCard x) := fun x₁ _ x₂ _ hne ↦
    Finset.disjoint_left.mpr fun X h₁ h₂ ↦
      hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
  calc
    (SimpleGraph.binomialRandom (Fin n) halfProb).real
        {G : SimpleGraph (Fin n) | ¬ SatisfiesP1 G}
      ≤ (SimpleGraph.binomialRandom (Fin n) halfProb).real (⋃ X ∈ S, bad X) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ X ∈ S, (SimpleGraph.binomialRandom (Fin n) halfProb).real (bad X) :=
        measureReal_biUnion_finset_le S bad
    _ ≤ ∑ X ∈ (Finset.Icc 17 n).biUnion (fun x ↦ (Finset.univ : Finset (Fin n)).powersetCard x),
        (SimpleGraph.binomialRandom (Fin n) halfProb).real (bad X) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ measureReal_nonneg
    _ = ∑ x ∈ Finset.Icc 17 n, ∑ X ∈ (Finset.univ : Finset (Fin n)).powersetCard x,
        (SimpleGraph.binomialRandom (Fin n) halfProb).real (bad X) :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ _x ∈ Finset.Icc 17 n, 2 * (n : ℝ) ^ (-(13 / 3 : ℝ)) := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hx17 : 17 ≤ x := (Finset.mem_Icc.mp hx).1
        have hterm : ∀ X ∈ (Finset.univ : Finset (Fin n)).powersetCard x,
            (SimpleGraph.binomialRandom (Fin n) halfProb).real (bad X) ≤
              2 * (n : ℝ) ^ (-(4 / 3 : ℝ) * ((x : ℝ) - 1)) := by
          intro X hX
          have hXc : X.card = x := (Finset.mem_powersetCard.mp hX).2
          by_cases hrad : 4 * Real.sqrt (Real.log n / (X.card : ℝ)) < 1
          · rw [← hXc]
            exact binomialRandom_not_inPM_inducedEdges_le hn X (by omega) hrad
          · have hemp := not_inPM_inducedEdges_empty_of_le (Or.inr (not_lt.mp hrad))
            rw [show bad X = ∅ from hemp, measureReal_empty]
            positivity
        calc
          ∑ X ∈ (Finset.univ : Finset (Fin n)).powersetCard x,
              (SimpleGraph.binomialRandom (Fin n) halfProb).real (bad X)
            ≤ ∑ _X ∈ (Finset.univ : Finset (Fin n)).powersetCard x,
                2 * (n : ℝ) ^ (-(4 / 3 : ℝ) * ((x : ℝ) - 1)) :=
              Finset.sum_le_sum hterm
          _ = (n.choose x : ℝ) * (2 * (n : ℝ) ^ (-(4 / 3 : ℝ) * ((x : ℝ) - 1))) := by
              simp [Finset.card_powersetCard]
          _ ≤ (n : ℝ) ^ x * (2 * (n : ℝ) ^ (-(4 / 3 : ℝ) * ((x : ℝ) - 1))) := by
              gcongr; exact_mod_cast Nat.choose_le_pow n x
          _ = 2 * ((n : ℝ) ^ (x : ℝ) * (n : ℝ) ^ (-(4 / 3 : ℝ) * ((x : ℝ) - 1))) := by
              rw [Real.rpow_natCast]; ring
          _ = 2 * (n : ℝ) ^ ((4 / 3 : ℝ) - (x : ℝ) / 3) := by
              rw [← Real.rpow_add hn_pos]; congr 2; ring
          _ ≤ 2 * (n : ℝ) ^ (-(13 / 3 : ℝ)) := by
              have hxR : (17 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx17
              gcongr; linarith
    _ = ((Finset.Icc 17 n).card : ℝ) * (2 * (n : ℝ) ^ (-(13 / 3 : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (2 * (n : ℝ) ^ (-(13 / 3 : ℝ))) := by
        gcongr
        have hsub_icc : Finset.Icc 17 n ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_left (by omega)
        have hcard_le : (Finset.Icc 17 n).card ≤ n :=
          (Finset.card_le_card hsub_icc).trans_eq (by simp)
        exact_mod_cast hcard_le
    _ = 2 * (n : ℝ) ^ (-(10 / 3 : ℝ)) := by
        rw [mul_left_comm]
        nth_rw 1 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]
        congr 2; norm_num

/-- Under `SimpleGraph.binomialRandom (Fin n) halfProb`, the probability of `SatisfiesP1`
tends to `1` as `n → ∞`. -/
theorem tendsto_binomialRandom_satisfiesP1 :
    Tendsto
      (fun n ↦ (SimpleGraph.binomialRandom (Fin n) halfProb).real {G | SatisfiesP1 G})
      atTop (nhds 1) := by
  have hzero : Tendsto
      (fun n ↦ (SimpleGraph.binomialRandom (Fin n) halfProb).real {G | ¬ SatisfiesP1 G})
      atTop (nhds 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-(10 / 3 : ℝ))) atTop (nhds 0) := by
      have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 10 / 3)).comp
        tendsto_natCast_atTop_atTop
      simpa only [mul_zero, Function.comp_apply] using (tendsto_const_nhds (x := (2 : ℝ))).mul h
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
    filter_upwards [eventually_ge_atTop 3] with n hn
    exact fact3_1_not_satisfiesP1_le hn
  have hsub : Tendsto
      (fun n ↦ 1 - (SimpleGraph.binomialRandom (Fin n) halfProb).real {G | ¬ SatisfiesP1 G})
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hzero
  refine hsub.congr fun n ↦ ?_
  have hcompl : {G : SimpleGraph (Fin n) | SatisfiesP1 G} =
      ({G : SimpleGraph (Fin n) | ¬ SatisfiesP1 G})ᶜ := by ext G; simp
  have hm : MeasurableSet {G : SimpleGraph (Fin n) | ¬ SatisfiesP1 G} := by
    change @MeasurableSet _ inferInstance _
    rw [SimpleGraph.measurableSpace_simpleGraph_eq_top]
    trivial
  rw [hcompl, measureReal_compl hm, probReal_univ]

/-- Fact 3.1 (`\label{thm: Fact3.1}`): almost all labeled simple graphs satisfy Property
$\mathscr{P}_1$. -/
theorem fact3_1_satisfiesP1_whp : SimpleGraph.AlmostAll (fun {_} G ↦ SatisfiesP1 G) := by
  rw [SimpleGraph.almostAll_iff]
  refine tendsto_binomialRandom_satisfiesP1.congr fun n ↦ ?_
  have hhalf : halfProb = ⟨1 / 2, by norm_num⟩ := Subtype.ext coe_halfProb
  rw [binomialRandom_halfProb_real_eq_erdosRenyiMeasure, hhalf]
  exact ProbabilityTheory.erdosRenyiMeasure_half_real (fun G ↦ SatisfiesP1 G) n

end Papers.arxiv_2403_01563
