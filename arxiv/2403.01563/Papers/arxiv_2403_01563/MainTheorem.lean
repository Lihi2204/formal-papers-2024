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

public import Papers.arxiv_2403_01563.LowerBound
public import Papers.arxiv_2403_01563.UpperBound
public import Papers.arxiv_2403_01563.CountingLemma

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Main Theorem, Errata Witnesses, and Non-Vacuity for `arXiv:2403.01563v1`

This module combines the deterministic and probabilistic lower and upper bounds to prove
Theorem 1.1 (`\label{thm:main}`) of *The $k$-representation number of the random graph*
(`arXiv:2403.01563v1`) under standard Lean axioms, together with witnesses for source discrepancies
and intended-domain non-vacuity:

- Lower bound of Theorem 1.1 (`theorem1_1_lower_prob_single`, `theorem1_1_lower_whp`), combining
  `fact3_1_not_satisfiesP1_le`, `lemma3_2_lower_bound`, and `kRepresentationNumber_eq_kCoverNumber`.
- Upper bound of Theorem 1.1 (`theorem1_1_upper_prob_single`, `theorem1_1_upper_whp`), combining
  `lemma3_7_counting_lemma`, `lemma3_8_upper_bound` (for $0 < \varepsilon < 1/2$),
  `upper_bound_of_half_le_eps` (for $\varepsilon \ge 1/2$), and
  `kRepresentationNumber_eq_kCoverNumber`.
- Combined Theorem 1.1 (`theorem1_1_main`) asserting absolute constants $c_1, c_2 > 0$ valid
  uniformly across all $\varepsilon > 0$.
- Non-integrality witnesses (`nonintegrality_witness_t`, `nonintegrality_witness_T`), proof-step
  weight witness (`claim4_8_proof_weight_exceeds_one`), and joint intended-domain non-vacuity
  witness (`intended_domain_nonvacuity`).

## Main declarations

- `Papers.«arxiv-2403.01563».theorem1_1_lower_prob_single`
- `Papers.«arxiv-2403.01563».theorem1_1_lower_whp`
- `Papers.«arxiv-2403.01563».theorem1_1_upper_prob_single`
- `Papers.«arxiv-2403.01563».theorem1_1_upper_whp`
- `Papers.«arxiv-2403.01563».theorem1_1_main`
- `Papers.«arxiv-2403.01563».nonintegrality_witness_t`
- `Papers.«arxiv-2403.01563».nonintegrality_witness_T`
- `Papers.«arxiv-2403.01563».claim4_8_proof_weight_exceeds_one`
- `Papers.«arxiv-2403.01563».intended_domain_nonvacuity`

## Source correspondence

- `Section1.tex`: Theorem 1.1 (`\label{thm:main}`).
- `Section3.tex`: Proof of Theorem 1.1 (lines 98–117).
- `Section4.tex`: Claim 4.8 (`\label{thm: claim3.7}`, proof step
  at lines 215–225).
-/

public section

namespace Papers.arxiv_2403_01563

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph

/-! ### 1. Asymptotic and Measurability Helpers -/

private lemma measurableSet_simpleGraph {n : ℕ} (S : Set (SimpleGraph (Fin n))) :
    MeasurableSet S := by
  change @MeasurableSet _ inferInstance _
  rw [SimpleGraph.measurableSpace_simpleGraph_eq_top]
  trivial

private lemma tendsto_log_atTop_nat : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_atTop_nat :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_atTop_nat

private lemma tendsto_log_mul_exp_neg_rpow :
    Tendsto (fun n : ℕ ↦ (Real.log n + 1) * (2 * Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ))))
      atTop (nhds 0) := by
  have ho_log : (fun x : ℝ ↦ Real.log x) =o[atTop] (fun x : ℝ ↦ Real.exp (x ^ (1 / 5 : ℝ))) := by
    have hlog_x : (fun x : ℝ ↦ Real.log x) =o[atTop] (fun x : ℝ ↦ x ^ (1 / 5 : ℝ)) := by
      simpa using isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 5)
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (1 / 5 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)
    have hx_exp : (fun y : ℝ ↦ y) =o[atTop] Real.exp := by
      simpa using (Real.isLittleO_pow_exp_atTop (n := 1))
    exact hlog_x.trans (hx_exp.comp_tendsto h1)
  have htend_exp : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) ^ (1 / 5 : ℝ)))) atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact tendsto_neg_atTop_atBot.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop)
  have htend_mul :
      Tendsto (fun n : ℕ ↦ Real.log n * Real.exp (-((n : ℝ) ^ (1 / 5 : ℝ)))) atTop (nhds 0) := by
    have hcomp := (ho_log.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    refine hcomp.congr fun n ↦ ?_
    simp [Real.exp_neg, div_eq_mul_inv]
  have hcomb :
      Tendsto (fun n : ℕ ↦
        2 * (Real.log n * Real.exp (-((n : ℝ) ^ (1 / 5 : ℝ))) +
          Real.exp (-((n : ℝ) ^ (1 / 5 : ℝ))))) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (htend_mul.add htend_exp)
  refine hcomb.congr fun n ↦ ?_
  ring

private lemma union_bound_bad_events {n : ℕ} {ι : Type*} (S : Finset ι)
    (E : ι → Set (SimpleGraph (Fin n))) (p : ℝ)
    (hE : ∀ i ∈ S, (SimpleGraph.binomialRandom (Fin n) halfProb).real (E i) ≤ p) :
    (SimpleGraph.binomialRandom (Fin n) halfProb).real (⋃ i ∈ S, E i) ≤ (S.card : ℝ) * p := by
  have h1 := measureReal_biUnion_finset_le S E
    (μ := SimpleGraph.binomialRandom (Fin n) halfProb)
  have h2 : ∑ i ∈ S, (SimpleGraph.binomialRandom (Fin n) halfProb).real (E i) ≤
      ∑ _i ∈ S, p := Finset.sum_le_sum hE
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  exact h1.trans h2

/-! ### 2. Lower Bound of Theorem 1.1 -/

/-- Single-$k$ quantitative lower bound in Theorem 1.1 (`\label{thm:main}`): there exists an
absolute constant $c_1 > 0$ such that for every $\varepsilon > 0$ there is $n_1(\varepsilon)$
such that for all $n \ge n_1(\varepsilon)$ and $1 < k < n^{1/2 - \varepsilon}$,
$\theta_k(G(n, 1/2)) \ge c_1 n^2 / (k^3 \log^2 n)$ with probability at least $1 - 2 n^{-10/3}$. -/
theorem theorem1_1_lower_prob_single :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, 0 < ε → ∃ n₁ : ℕ,
      ∀ ⦃n k : ℕ⦄, n₁ ≤ n → 1 < k → (k : ℝ) < (n : ℝ) ^ ((1 / 2 : ℝ) - ε) →
        1 - 2 * (n : ℝ) ^ (-(10 / 3 : ℝ)) ≤
          (SimpleGraph.binomialRandom (Fin n) halfProb).real
            {G : SimpleGraph (Fin n) |
              c₁ * (n : ℝ) ^ 2 / ((k : ℝ) ^ 3 * (Real.log n) ^ 2) ≤
                (kRepresentationNumber G k : ℝ)} := by
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := lemma3_2_lower_bound
  refine ⟨c₁, hc₁_pos, fun ε hε ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hc₁ ε hε
  refine ⟨max n₀ 3, fun n k hn hk hklt ↦ ?_⟩
  have hn₀' : n₀ ≤ n := (le_max_left n₀ 3).trans hn
  have hn3 : 3 ≤ n := (le_max_right n₀ 3).trans hn
  have hsub : {G : SimpleGraph (Fin n) | SatisfiesP1 G} ⊆
      {G : SimpleGraph (Fin n) |
        c₁ * (n : ℝ) ^ 2 / ((k : ℝ) ^ 3 * (Real.log n) ^ 2) ≤
          (kRepresentationNumber G k : ℝ)} := by
    intro G hG
    have hcov := hn₀ G k (by simpa only [Fintype.card_fin] using hn₀') hk
      (by simpa only [Fintype.card_fin] using hklt) hG
    rw [← kRepresentationNumber_eq_kCoverNumber G k] at hcov
    exact show c₁ * (n : ℝ) ^ 2 / ((k : ℝ) ^ 3 * (Real.log n) ^ 2) ≤
        (kRepresentationNumber G k : ℝ) by
      simpa only [Fintype.card_fin] using hcov
  have hP1_lb : 1 - 2 * (n : ℝ) ^ (-(10 / 3 : ℝ)) ≤
      (SimpleGraph.binomialRandom (Fin n) halfProb).real
        {G : SimpleGraph (Fin n) | SatisfiesP1 G} := by
    have hcompl : {G : SimpleGraph (Fin n) | SatisfiesP1 G} =
        ({G : SimpleGraph (Fin n) | ¬ SatisfiesP1 G})ᶜ := by ext G; simp
    rw [hcompl, measureReal_compl (measurableSet_simpleGraph _), probReal_univ]
    linarith [fact3_1_not_satisfiesP1_le hn3]
  exact hP1_lb.trans (measureReal_mono hsub (measure_ne_top _ _))

/-- Uniform high-probability lower bound in Theorem 1.1 (`\label{thm:main}`): simultaneously for
all $1 < k < n^{1/2 - \varepsilon}$, $\theta_k(G(n, 1/2)) \ge c_1 n^2 / (k^3 \log^2 n)$
holds with probability tending to $1$ as $n \to \infty$. -/
theorem theorem1_1_lower_whp :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, 0 < ε → ∃ n₁ : ℕ,
      (∀ ⦃n k : ℕ⦄, n₁ ≤ n → 1 < k → (k : ℝ) < (n : ℝ) ^ ((1 / 2 : ℝ) - ε) →
        1 - 2 * (n : ℝ) ^ (-(10 / 3 : ℝ)) ≤
          (SimpleGraph.binomialRandom (Fin n) halfProb).real
            {G : SimpleGraph (Fin n) |
              c₁ * (n : ℝ) ^ 2 / ((k : ℝ) ^ 3 * (Real.log n) ^ 2) ≤
                (kRepresentationNumber G k : ℝ)}) ∧
      Tendsto
        (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) halfProb).real
          {G : SimpleGraph (Fin n) | ∀ k : ℕ, 1 < k →
            (k : ℝ) < (n : ℝ) ^ ((1 / 2 : ℝ) - ε) →
            c₁ * (n : ℝ) ^ 2 / ((k : ℝ) ^ 3 * (Real.log n) ^ 2) ≤
              (kRepresentationNumber G k : ℝ)})
        atTop (nhds 1) := by
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := lemma3_2_lower_bound
  refine ⟨c₁, hc₁_pos, fun ε hε ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hc₁ ε hε
  refine ⟨max n₀ 3, fun n k hn hk hklt ↦ ?_, ?_⟩
  · have hn₀' : n₀ ≤ n := (le_max_left n₀ 3).trans hn
    have hn3 : 3 ≤ n := (le_max_right n₀ 3).trans hn
    have hsub : {G : SimpleGraph (Fin n) | SatisfiesP1 G} ⊆
        {G : SimpleGraph (Fin n) |
          c₁ * (n : ℝ) ^ 2 / ((k : ℝ) ^ 3 * (Real.log n) ^ 2) ≤
            (kRepresentationNumber G k : ℝ)} := by
      intro G hG
      have hcov := hn₀ G k (by simpa only [Fintype.card_fin] using hn₀') hk
        (by simpa only [Fintype.card_fin] using hklt) hG
      rw [← kRepresentationNumber_eq_kCoverNumber G k] at hcov
      exact show c₁ * (n : ℝ) ^ 2 / ((k : ℝ) ^ 3 * (Real.log n) ^ 2) ≤
          (kRepresentationNumber G k : ℝ) by
        simpa only [Fintype.card_fin] using hcov
    have hP1_lb : 1 - 2 * (n : ℝ) ^ (-(10 / 3 : ℝ)) ≤
        (SimpleGraph.binomialRandom (Fin n) halfProb).real
          {G : SimpleGraph (Fin n) | SatisfiesP1 G} := by
      have hcompl : {G : SimpleGraph (Fin n) | SatisfiesP1 G} =
          ({G : SimpleGraph (Fin n) | ¬ SatisfiesP1 G})ᶜ := by ext G; simp
      rw [hcompl, measureReal_compl (measurableSet_simpleGraph _), probReal_univ]
      linarith [fact3_1_not_satisfiesP1_le hn3]
    exact hP1_lb.trans (measureReal_mono hsub (measure_ne_top _ _))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_binomialRandom_satisfiesP1 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop n₀] with n hn
      have hsub : {G : SimpleGraph (Fin n) | SatisfiesP1 G} ⊆
          {G : SimpleGraph (Fin n) | ∀ k : ℕ, 1 < k →
            (k : ℝ) < (n : ℝ) ^ ((1 / 2 : ℝ) - ε) →
            c₁ * (n : ℝ) ^ 2 / ((k : ℝ) ^ 3 * (Real.log n) ^ 2) ≤
              (kRepresentationNumber G k : ℝ)} := by
        intro G hG k hk hklt
        have hcov := hn₀ G k (by simpa only [Fintype.card_fin] using hn) hk
          (by simpa only [Fintype.card_fin] using hklt) hG
        rw [← kRepresentationNumber_eq_kCoverNumber G k] at hcov
        simpa only [Fintype.card_fin] using hcov
      exact measureReal_mono hsub (measure_ne_top _ _)
    · exact Eventually.of_forall fun n ↦ measureReal_le_one

/-! ### 3. Upper Bound of Theorem 1.1 -/

private lemma alpha_range_of_k_range {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ n₀ : ℕ, ∀ ⦃n k : ℕ⦄, n₀ ≤ n →
      (Real.log (Real.log n)) ^ (1 / ε) ≤ (k : ℝ) → (k : ℝ) ≤ Real.log n →
      (1 / Real.log n) ^ ((1 / 2 : ℝ) - ε) ≤ (k : ℝ) ^ (-(1 / 2 : ℝ) + ε) ∧
        (k : ℝ) ^ (-(1 / 2 : ℝ) + ε) ≤ 1 / 2 := by
  have h12e : 0 < (1 / 2 : ℝ) - ε := by linarith
  have h2pow : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((1 / 2 - ε)⁻¹ : ℝ) ≤ (Real.log (Real.log n)) ^ (1 / ε) := by
    have htend : Tendsto (fun n : ℕ ↦ (Real.log (Real.log n)) ^ (1 / ε)) atTop atTop :=
      (tendsto_rpow_atTop (div_pos one_pos hε0)).comp tendsto_log_log_atTop_nat
    exact htend.eventually_ge_atTop _
  have hlog_ge2 : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.log n :=
    tendsto_log_atTop_nat.eventually_ge_atTop 2
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (h2pow.and hlog_ge2)
  refine ⟨n₀, fun n k hn hk_lo hk_hi ↦ ?_⟩
  obtain ⟨h2k, hlog2⟩ := hn₀ n hn
  have hk_ge_pow : (2 : ℝ) ^ ((1 / 2 - ε)⁻¹ : ℝ) ≤ (k : ℝ) := h2k.trans hk_lo
  have hk_pos : (0 : ℝ) < (k : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hk_ge_pow
  have hlog_pos : 0 < Real.log n := by linarith
  have hlo : (1 / Real.log n) ^ ((1 / 2 : ℝ) - ε) ≤ (k : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
    rw [one_div (Real.log n), Real.inv_rpow hlog_pos.le,
      show -(1 / 2 : ℝ) + ε = -((1 / 2 : ℝ) - ε) by ring, Real.rpow_neg hk_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hk_pos _)
      (Real.rpow_le_rpow hk_pos.le hk_hi h12e.le)
  have hhi : (k : ℝ) ^ (-(1 / 2 : ℝ) + ε) ≤ 1 / 2 := by
    rw [show -(1 / 2 : ℝ) + ε = -((1 / 2 : ℝ) - ε) by ring, Real.rpow_neg hk_pos.le]
    conv_rhs => rw [one_div]
    rw [inv_le_inv₀ (Real.rpow_pos_of_pos hk_pos _) (by norm_num : (0 : ℝ) < 2)]
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      hk_ge_pow h12e.le
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), inv_mul_cancel₀ h12e.ne',
      Real.rpow_one] at hpow
    exact hpow
  exact ⟨hlo, hhi⟩

private lemma alpha_half_cond :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n →
      16 ≤ Real.log n ∧ (1 / Real.log n) ^ ((1 / 2 : ℝ) - (1 / 4 : ℝ)) ≤ (1 / 2 : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (tendsto_log_atTop_nat.eventually_ge_atTop 16)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have h16 : (16 : ℝ) ≤ Real.log n := hn₀ n hn
  have hlog_pos : 0 < Real.log n := by linarith
  refine ⟨h16, ?_⟩
  rw [show (1 / 2 : ℝ) - (1 / 4 : ℝ) = (1 / 4 : ℝ) by norm_num, one_div (Real.log n),
    Real.inv_rpow hlog_pos.le, one_div (2 : ℝ),
    inv_le_inv₀ (Real.rpow_pos_of_pos hlog_pos _) (by norm_num : (0 : ℝ) < 2)]
  have hpow : (2 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact hpow.trans (Real.rpow_le_rpow (by norm_num) h16 (by norm_num))

section
universe u

private lemma exists_good_constant_upper :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ n₁ : ℕ, ∀ {V : Type u} [Fintype V]
        (G : SimpleGraph V) (k : ℕ), n₁ ≤ Fintype.card V →
        (Real.log (Real.log (Fintype.card V))) ^ (1 / ε) ≤ (k : ℝ) →
        (k : ℝ) ≤ Real.log (Fintype.card V) →
        IsAlphaTGood G ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε))
          ⌊constC * ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε)) ^ (-2 : ℤ) * Real.log (Fintype.card V)⌋₊ →
        (kCoverNumber G k : ℝ) ≤ c₂ * (Fintype.card V : ℝ) ^ 2 /
          ((k : ℝ) ^ (1 - 4 * ε) * (Real.log (Fintype.card V)) ^ 2)) ∧
      (∀ ε : ℝ, 1 / 2 ≤ ε → ∃ n₁ : ℕ, ∀ {V : Type u} [Fintype V]
        (G : SimpleGraph V) (k : ℕ), n₁ ≤ Fintype.card V →
        (Real.log (Real.log (Fintype.card V))) ^ (1 / ε) ≤ (k : ℝ) →
        (k : ℝ) ≤ Real.log (Fintype.card V) →
        IsAlphaTGood G (1 / 2)
          ⌊constC * ((1 / 2 : ℝ) ^ (-2 : ℤ)) * Real.log (Fintype.card V)⌋₊ →
        (kCoverNumber G k : ℝ) ≤ c₂ * (Fintype.card V : ℝ) ^ 2 /
          ((k : ℝ) ^ (1 - 4 * ε) * (Real.log (Fintype.card V)) ^ 2)) := by
  obtain ⟨c₂a, hc₂a_pos, hc₂a⟩ := lemma3_8_upper_bound
  obtain ⟨c₂b, hc₂b_pos, hc₂b⟩ := upper_bound_of_half_le_eps
  refine ⟨max c₂a c₂b, lt_max_of_lt_left hc₂a_pos, fun ε hε0 hε1 ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨n₁, hn₁⟩ := hc₂a ε hε0 hε1
    refine ⟨n₁, fun {V} _ G k hn hk_lo hk_hi hgood ↦ (hn₁ G k hn hk_lo hk_hi hgood).trans ?_⟩
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left c₂a c₂b) (sq_nonneg _)) (by positivity)
  · obtain ⟨n₁, hn₁⟩ := hc₂b ε hε
    refine ⟨n₁, fun {V} _ G k hn hk_lo hk_hi hgood ↦ (hn₁ G k hn hk_lo hk_hi hgood).trans ?_⟩
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right c₂a c₂b) (sq_nonneg _)) (by positivity)

end

/-- Single-$k$ quantitative upper bound in Theorem 1.1 (`\label{thm:main}`): there exists an
absolute constant $c_2 > 0$ such that for every $\varepsilon > 0$ there is $n_1(\varepsilon)$
such that for all $n \ge n_1(\varepsilon)$ and $(\log \log n)^{1/\varepsilon} \le k \le \log n$,
$\theta_k(G(n, 1/2)) \le c_2 n^2 / (k^{1 - 4\varepsilon} \log^2 n)$ with probability at least
$1 - 2 \exp(-n^{1/5})$. -/
theorem theorem1_1_upper_prob_single :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ ε : ℝ, 0 < ε → ∃ n₁ : ℕ,
      ∀ ⦃n k : ℕ⦄, n₁ ≤ n →
        (Real.log (Real.log n)) ^ (1 / ε) ≤ (k : ℝ) → (k : ℝ) ≤ Real.log n →
        1 - 2 * Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ)) ≤
          (SimpleGraph.binomialRandom (Fin n) halfProb).real
            {G : SimpleGraph (Fin n) |
              (kRepresentationNumber G k : ℝ) ≤
                c₂ * (n : ℝ) ^ 2 / ((k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2)} := by
  obtain ⟨c₂, hc₂_pos, hlt, hge⟩ := exists_good_constant_upper
  refine ⟨c₂, hc₂_pos, fun ε hε ↦ ?_⟩
  by_cases hε_half : ε < 1 / 2
  · obtain ⟨n_cnt, hcnt⟩ := lemma3_7_counting_lemma ε hε
    obtain ⟨n_rng, hrng⟩ := alpha_range_of_k_range hε hε_half
    obtain ⟨n_ub, hub⟩ := hlt ε hε hε_half
    refine ⟨max (max n_cnt n_rng) n_ub, fun n k hn hk_lo hk_hi ↦ ?_⟩
    have hn_cnt : n_cnt ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have hn_rng : n_rng ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    have hn_ub : n_ub ≤ n := (le_max_right _ _).trans hn
    obtain ⟨hα₁, hα₂⟩ := hrng hn_rng hk_lo hk_hi
    set α : ℝ := (k : ℝ) ^ (-(1 / 2 : ℝ) + ε)
    set t : ℕ := ⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊
    have hprob := hcnt hn_cnt hα₁ hα₂ rfl
    have hsub : {G : SimpleGraph (Fin n) | IsAlphaTGood G α t} ⊆
        {G : SimpleGraph (Fin n) | (kRepresentationNumber G k : ℝ) ≤
          c₂ * (n : ℝ) ^ 2 / ((k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2)} := by
      intro G hG
      change IsAlphaTGood G α t at hG
      have hG' : IsAlphaTGood G ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε))
          ⌊constC * ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε)) ^ (-2 : ℤ) *
            Real.log (Fintype.card (Fin n))⌋₊ := by
        simpa only [Fintype.card_fin] using hG
      have hcov := hub G k (by simpa only [Fintype.card_fin] using hn_ub)
        (by simpa only [Fintype.card_fin] using hk_lo)
        (by simpa only [Fintype.card_fin] using hk_hi) hG'
      rw [← kRepresentationNumber_eq_kCoverNumber G k] at hcov
      exact show (kRepresentationNumber G k : ℝ) ≤
          c₂ * (n : ℝ) ^ 2 / ((k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2) by
        simpa only [Fintype.card_fin] using hcov
    exact hprob.trans (measureReal_mono hsub (measure_ne_top _ _))
  · have hε_ge : 1 / 2 ≤ ε := not_lt.mp hε_half
    obtain ⟨n_cnt, hcnt⟩ := lemma3_7_counting_lemma (1 / 4) (by norm_num)
    obtain ⟨n_rng, hrng⟩ := alpha_half_cond
    obtain ⟨n_ub, hub⟩ := hge ε hε_ge
    refine ⟨max (max n_cnt n_rng) n_ub, fun n k hn hk_lo hk_hi ↦ ?_⟩
    have hn_cnt : n_cnt ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have hn_rng : n_rng ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    have hn_ub : n_ub ≤ n := (le_max_right _ _).trans hn
    obtain ⟨_, hα₁⟩ := hrng hn_rng
    set t : ℕ := ⌊constC * ((1 / 2 : ℝ) ^ (-2 : ℤ)) * Real.log n⌋₊
    have hprob := hcnt hn_cnt hα₁ le_rfl rfl
    have hsub : {G : SimpleGraph (Fin n) | IsAlphaTGood G (1 / 2) t} ⊆
        {G : SimpleGraph (Fin n) | (kRepresentationNumber G k : ℝ) ≤
          c₂ * (n : ℝ) ^ 2 / ((k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2)} := by
      intro G hG
      change IsAlphaTGood G (1 / 2) t at hG
      have hG' : IsAlphaTGood G (1 / 2)
          ⌊constC * ((1 / 2 : ℝ) ^ (-2 : ℤ)) * Real.log (Fintype.card (Fin n))⌋₊ := by
        simpa only [Fintype.card_fin] using hG
      have hcov := hub G k (by simpa only [Fintype.card_fin] using hn_ub)
        (by simpa only [Fintype.card_fin] using hk_lo)
        (by simpa only [Fintype.card_fin] using hk_hi) hG'
      rw [← kRepresentationNumber_eq_kCoverNumber G k] at hcov
      exact show (kRepresentationNumber G k : ℝ) ≤
          c₂ * (n : ℝ) ^ 2 / ((k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2) by
        simpa only [Fintype.card_fin] using hcov
    exact hprob.trans (measureReal_mono hsub (measure_ne_top _ _))

/-- Uniform high-probability upper bound in Theorem 1.1 (`\label{thm:main}`): simultaneously for
all $(\log \log n)^{1/\varepsilon} \le k \le \log n$,
$\theta_k(G(n, 1/2)) \le c_2 n^2 / (k^{1 - 4\varepsilon} \log^2 n)$ holds with probability
tending to $1$ as $n \to \infty$. -/
theorem theorem1_1_upper_whp :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ ε : ℝ, 0 < ε → ∃ n₁ : ℕ,
      (∀ ⦃n k : ℕ⦄, n₁ ≤ n →
        (Real.log (Real.log n)) ^ (1 / ε) ≤ (k : ℝ) → (k : ℝ) ≤ Real.log n →
        1 - 2 * Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ)) ≤
          (SimpleGraph.binomialRandom (Fin n) halfProb).real
            {G : SimpleGraph (Fin n) |
              (kRepresentationNumber G k : ℝ) ≤
                c₂ * (n : ℝ) ^ 2 / ((k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2)}) ∧
      Tendsto
        (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) halfProb).real
          {G : SimpleGraph (Fin n) | ∀ k : ℕ,
            (Real.log (Real.log n)) ^ (1 / ε) ≤ (k : ℝ) → (k : ℝ) ≤ Real.log n →
            (kRepresentationNumber G k : ℝ) ≤
              c₂ * (n : ℝ) ^ 2 / ((k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2)})
        atTop (nhds 1) := by
  obtain ⟨c₂, hc₂_pos, hlt, hge⟩ := exists_good_constant_upper
  refine ⟨c₂, hc₂_pos, fun ε hε ↦ ?_⟩
  by_cases hε_half : ε < 1 / 2
  · obtain ⟨n_cnt, hcnt⟩ := lemma3_7_counting_lemma ε hε
    obtain ⟨n_rng, hrng⟩ := alpha_range_of_k_range hε hε_half
    obtain ⟨n_ub, hub⟩ := hlt ε hε hε_half
    obtain ⟨n_ll, hn_ll⟩ := Filter.eventually_atTop.mp
      (tendsto_log_log_atTop_nat.eventually_ge_atTop 2)
    let N₁ := max (max n_cnt n_rng) (max n_ub n_ll)
    refine ⟨N₁, fun n k hn hk_lo hk_hi ↦ ?_, ?_⟩
    · have hn_cnt : n_cnt ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
      have hn_rng : n_rng ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
      have hn_ub : n_ub ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
      obtain ⟨hα₁, hα₂⟩ := hrng hn_rng hk_lo hk_hi
      set α : ℝ := (k : ℝ) ^ (-(1 / 2 : ℝ) + ε)
      set t : ℕ := ⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊
      have hsub : {G : SimpleGraph (Fin n) | IsAlphaTGood G α t} ⊆
          {G : SimpleGraph (Fin n) | (kRepresentationNumber G k : ℝ) ≤
            c₂ * (n : ℝ) ^ 2 / ((k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2)} := by
        intro G hG
        change IsAlphaTGood G α t at hG
        have hG' : IsAlphaTGood G ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε))
            ⌊constC * ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε)) ^ (-2 : ℤ) *
              Real.log (Fintype.card (Fin n))⌋₊ := by
          simpa only [Fintype.card_fin] using hG
        have hcov := hub G k (by simpa only [Fintype.card_fin] using hn_ub)
          (by simpa only [Fintype.card_fin] using hk_lo)
          (by simpa only [Fintype.card_fin] using hk_hi) hG'
        rw [← kRepresentationNumber_eq_kCoverNumber G k] at hcov
        exact show (kRepresentationNumber G k : ℝ) ≤
            c₂ * (n : ℝ) ^ 2 / ((k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2) by
          simpa only [Fintype.card_fin] using hcov
      exact (hcnt hn_cnt hα₁ hα₂ rfl).trans (measureReal_mono hsub (measure_ne_top _ _))
    · have hzero : Tendsto
          (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) halfProb).real
            {G : SimpleGraph (Fin n) | ¬ ∀ k : ℕ,
              (Real.log (Real.log n)) ^ (1 / ε) ≤ (k : ℝ) → (k : ℝ) ≤ Real.log n →
              (kRepresentationNumber G k : ℝ) ≤
                c₂ * (n : ℝ) ^ 2 / ((k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2)})
          atTop (nhds 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
          tendsto_log_mul_exp_neg_rpow
        filter_upwards [eventually_ge_atTop N₁] with n hn
        have hn_cnt : n_cnt ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
        have hn_rng : n_rng ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
        have hn_ub : n_ub ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
        have hn_2 : 2 ≤ Real.log (Real.log n) :=
          hn_ll n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
        let S : Finset ℕ := (Finset.Icc 1 ⌊Real.log n⌋₊).filter fun k ↦
          (Real.log (Real.log n)) ^ (1 / ε) ≤ (k : ℝ) ∧ (k : ℝ) ≤ Real.log n
        let E : ℕ → Set (SimpleGraph (Fin n)) := fun k ↦
          {G | ¬ IsAlphaTGood G ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε))
            ⌊constC * ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε)) ^ (-2 : ℤ) * Real.log n⌋₊}
        have hsub :
            {G : SimpleGraph (Fin n) | ¬ ∀ k : ℕ,
              (Real.log (Real.log n)) ^ (1 / ε) ≤ (k : ℝ) → (k : ℝ) ≤ Real.log n →
              (kRepresentationNumber G k : ℝ) ≤
                c₂ * (n : ℝ) ^ 2 / ((k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2)} ⊆
            ⋃ k ∈ S, E k := by
          intro G hG
          push Not at hG
          obtain ⟨k, hk_lo, hk_hi, hbad⟩ := hG
          have hk1 : 1 ≤ k := by
            have h1pow : (1 : ℝ) ≤ (Real.log (Real.log n)) ^ (1 / ε) :=
              Real.one_le_rpow (by linarith) (div_pos one_pos hε).le
            exact_mod_cast h1pow.trans hk_lo
          have hk_fl : k ≤ ⌊Real.log n⌋₊ := Nat.le_floor hk_hi
          have hkS : k ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk_fl⟩, hk_lo, hk_hi⟩
          refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hkS, ?_⟩⟩
          intro hgood
          have hgood' : IsAlphaTGood G ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε))
              ⌊constC * ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε)) ^ (-2 : ℤ) *
                Real.log (Fintype.card (Fin n))⌋₊ := by
            simpa only [Fintype.card_fin] using hgood
          have hcov := hub G k (by simpa only [Fintype.card_fin] using hn_ub)
            (by simpa only [Fintype.card_fin] using hk_lo)
            (by simpa only [Fintype.card_fin] using hk_hi) hgood'
          rw [← kRepresentationNumber_eq_kCoverNumber G k] at hcov
          simp only [Fintype.card_fin] at hcov
          linarith
        have hbad_le : ∀ k ∈ S, (SimpleGraph.binomialRandom (Fin n) halfProb).real (E k) ≤
            2 * Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ)) := by
          intro k hkS
          have hmem := (Finset.mem_filter.mp hkS).2
          obtain ⟨hα₁, hα₂⟩ := hrng hn_rng hmem.1 hmem.2
          have hcompl : E k = ({G : SimpleGraph (Fin n) |
              IsAlphaTGood G ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε))
                ⌊constC * ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε)) ^ (-2 : ℤ) * Real.log n⌋₊})ᶜ := by
            ext G; simp [E]
          rw [hcompl, measureReal_compl (measurableSet_simpleGraph _), probReal_univ]
          linarith [hcnt hn_cnt hα₁ hα₂ rfl]
        have hcard_le : (S.card : ℝ) ≤ Real.log n + 1 := by
          have hsub_icc : S ⊆ Finset.Icc 1 ⌊Real.log n⌋₊ := Finset.filter_subset _ _
          have hnat : S.card ≤ ⌊Real.log n⌋₊ :=
            (Finset.card_le_card hsub_icc).trans_eq (by simp)
          have hlog_nn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
          have hfl_le : (⌊Real.log n⌋₊ : ℝ) ≤ Real.log n := Nat.floor_le hlog_nn
          exact (Nat.cast_le.mpr hnat).trans (by linarith)
        have hm1 := (measureReal_mono hsub (measure_ne_top _ _)).trans
          (union_bound_bad_events S E _ hbad_le)
        exact hm1.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))
      have hsub1 : Tendsto
          (fun n : ℕ ↦ 1 - (SimpleGraph.binomialRandom (Fin n) halfProb).real
            {G : SimpleGraph (Fin n) | ¬ ∀ k : ℕ,
              (Real.log (Real.log n)) ^ (1 / ε) ≤ (k : ℝ) → (k : ℝ) ≤ Real.log n →
              (kRepresentationNumber G k : ℝ) ≤
                c₂ * (n : ℝ) ^ 2 / ((k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2)})
          atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub hzero
      refine hsub1.congr fun n ↦ ?_
      have hcompl :
          {G : SimpleGraph (Fin n) | ∀ k : ℕ,
            (Real.log (Real.log n)) ^ (1 / ε) ≤ (k : ℝ) → (k : ℝ) ≤ Real.log n →
            (kRepresentationNumber G k : ℝ) ≤
              c₂ * (n : ℝ) ^ 2 / ((k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2)} =
          ({G : SimpleGraph (Fin n) | ¬ ∀ k : ℕ,
            (Real.log (Real.log n)) ^ (1 / ε) ≤ (k : ℝ) → (k : ℝ) ≤ Real.log n →
            (kRepresentationNumber G k : ℝ) ≤
              c₂ * (n : ℝ) ^ 2 / ((k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2)})ᶜ := by
        ext G; simp
      rw [hcompl, measureReal_compl (measurableSet_simpleGraph _), probReal_univ]
  · have hε_ge : 1 / 2 ≤ ε := not_lt.mp hε_half
    obtain ⟨n_cnt, hcnt⟩ := lemma3_7_counting_lemma (1 / 4) (by norm_num)
    obtain ⟨n_rng, hrng⟩ := alpha_half_cond
    obtain ⟨n_ub, hub⟩ := hge ε hε_ge
    obtain ⟨n_ll, hn_ll⟩ := Filter.eventually_atTop.mp
      (tendsto_log_log_atTop_nat.eventually_ge_atTop 2)
    let N₁ := max (max n_cnt n_rng) (max n_ub n_ll)
    refine ⟨N₁, fun n k hn hk_lo hk_hi ↦ ?_, ?_⟩
    · have hn_cnt : n_cnt ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
      have hn_rng : n_rng ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
      have hn_ub : n_ub ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
      set t : ℕ := ⌊constC * ((1 / 2 : ℝ) ^ (-2 : ℤ)) * Real.log n⌋₊
      have hsub : {G : SimpleGraph (Fin n) | IsAlphaTGood G (1 / 2) t} ⊆
          {G : SimpleGraph (Fin n) | (kRepresentationNumber G k : ℝ) ≤
            c₂ * (n : ℝ) ^ 2 / ((k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2)} := by
        intro G hG
        change IsAlphaTGood G (1 / 2) t at hG
        have hG' : IsAlphaTGood G (1 / 2)
            ⌊constC * ((1 / 2 : ℝ) ^ (-2 : ℤ)) * Real.log (Fintype.card (Fin n))⌋₊ := by
          simpa only [Fintype.card_fin] using hG
        have hcov := hub G k (by simpa only [Fintype.card_fin] using hn_ub)
          (by simpa only [Fintype.card_fin] using hk_lo)
          (by simpa only [Fintype.card_fin] using hk_hi) hG'
        rw [← kRepresentationNumber_eq_kCoverNumber G k] at hcov
        exact show (kRepresentationNumber G k : ℝ) ≤
            c₂ * (n : ℝ) ^ 2 / ((k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2) by
          simpa only [Fintype.card_fin] using hcov
      exact (hcnt hn_cnt (hrng hn_rng).2 le_rfl rfl).trans
        (measureReal_mono hsub (measure_ne_top _ _))
    · have hgood_prob : Tendsto
          (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) halfProb).real
            {G : SimpleGraph (Fin n) |
              IsAlphaTGood G (1 / 2) ⌊constC * ((1 / 2 : ℝ) ^ (-2 : ℤ)) * Real.log n⌋₊})
          atTop (nhds 1) := by
        have hlim_exp : Tendsto (fun n : ℕ ↦ 1 - 2 * Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ)))
            atTop (nhds 1) := by
          have ht : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ))) atTop (nhds 0) :=
            Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
              ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
                tendsto_natCast_atTop_atTop))
          simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul ht)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_exp tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_ge_atTop (max n_cnt n_rng)] with n hn
          exact hcnt ((le_max_left _ _).trans hn) (hrng ((le_max_right _ _).trans hn)).2 le_rfl rfl
        · exact Eventually.of_forall fun n ↦ measureReal_le_one
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hgood_prob tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop N₁] with n hn
        have hn_ub : n_ub ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
        have hsub : {G : SimpleGraph (Fin n) | IsAlphaTGood G (1 / 2)
              ⌊constC * ((1 / 2 : ℝ) ^ (-2 : ℤ)) * Real.log n⌋₊} ⊆
            {G : SimpleGraph (Fin n) | ∀ k : ℕ,
              (Real.log (Real.log n)) ^ (1 / ε) ≤ (k : ℝ) → (k : ℝ) ≤ Real.log n →
              (kRepresentationNumber G k : ℝ) ≤
                c₂ * (n : ℝ) ^ 2 / ((k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2)} := by
          intro G hG k hk_lo hk_hi
          change IsAlphaTGood G (1 / 2)
              ⌊constC * ((1 / 2 : ℝ) ^ (-2 : ℤ)) * Real.log n⌋₊ at hG
          have hG' : IsAlphaTGood G (1 / 2)
              ⌊constC * ((1 / 2 : ℝ) ^ (-2 : ℤ)) * Real.log (Fintype.card (Fin n))⌋₊ := by
            simpa only [Fintype.card_fin] using hG
          have hcov := hub G k (by simpa only [Fintype.card_fin] using hn_ub)
            (by simpa only [Fintype.card_fin] using hk_lo)
            (by simpa only [Fintype.card_fin] using hk_hi) hG'
          rw [← kRepresentationNumber_eq_kCoverNumber G k] at hcov
          simpa only [Fintype.card_fin] using hcov
        exact measureReal_mono hsub (measure_ne_top _ _)
      · exact Eventually.of_forall fun n ↦ measureReal_le_one

/-! ### 4. Theorem 1.1 (`\label{thm:main}`) -/

/-- Theorem 1.1 (`\label{thm:main}`, `Section1.tex:29-40`): there exist absolute constants
$c_1, c_2 > 0$ such that for every $\varepsilon > 0$ there is $n_1(\varepsilon)$ such that:
1. whenever $n \ge n_1(\varepsilon)$ and $1 < k < n^{1/2 - \varepsilon}$,
   $\theta_k(G(n, 1/2)) \ge c_1 n^2 / (k^3 \log^2 n)$ with high probability (in both the
   quantitative single-$k$ bound and the simultaneous uniform asymptotic limit);
2. whenever $n \ge n_1(\varepsilon)$ and $(\log \log n)^{1/\varepsilon} \le k \le \log n$,
   $\theta_k(G(n, 1/2)) \le c_2 n^2 / (k^{1 - 4\varepsilon} \log^2 n)$ with high probability
   (in both the quantitative single-$k$ bound and the simultaneous uniform asymptotic limit). -/
theorem theorem1_1_main :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ ε : ℝ, 0 < ε → ∃ n₁ : ℕ,
      (∀ ⦃n k : ℕ⦄, n₁ ≤ n → 1 < k → (k : ℝ) < (n : ℝ) ^ ((1 / 2 : ℝ) - ε) →
        1 - 2 * (n : ℝ) ^ (-(10 / 3 : ℝ)) ≤
          (SimpleGraph.binomialRandom (Fin n) halfProb).real
            {G : SimpleGraph (Fin n) |
              c₁ * (n : ℝ) ^ 2 / ((k : ℝ) ^ 3 * (Real.log n) ^ 2) ≤
                (kRepresentationNumber G k : ℝ)}) ∧
      Tendsto
        (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) halfProb).real
          {G : SimpleGraph (Fin n) | ∀ k : ℕ, 1 < k →
            (k : ℝ) < (n : ℝ) ^ ((1 / 2 : ℝ) - ε) →
            c₁ * (n : ℝ) ^ 2 / ((k : ℝ) ^ 3 * (Real.log n) ^ 2) ≤
              (kRepresentationNumber G k : ℝ)})
        atTop (nhds 1) ∧
      (∀ ⦃n k : ℕ⦄, n₁ ≤ n →
        (Real.log (Real.log n)) ^ (1 / ε) ≤ (k : ℝ) → (k : ℝ) ≤ Real.log n →
        1 - 2 * Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ)) ≤
          (SimpleGraph.binomialRandom (Fin n) halfProb).real
            {G : SimpleGraph (Fin n) |
              (kRepresentationNumber G k : ℝ) ≤
                c₂ * (n : ℝ) ^ 2 / ((k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2)}) ∧
      Tendsto
        (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) halfProb).real
          {G : SimpleGraph (Fin n) | ∀ k : ℕ,
            (Real.log (Real.log n)) ^ (1 / ε) ≤ (k : ℝ) → (k : ℝ) ≤ Real.log n →
            (kRepresentationNumber G k : ℝ) ≤
              c₂ * (n : ℝ) ^ 2 / ((k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2)})
        atTop (nhds 1) := by
  obtain ⟨c₁, hc₁_pos, hlb⟩ := theorem1_1_lower_whp
  obtain ⟨c₂, hc₂_pos, hub⟩ := theorem1_1_upper_whp
  refine ⟨c₁, c₂, hc₁_pos, hc₂_pos, fun ε hε ↦ ?_⟩
  obtain ⟨n₁a, hlb_s, hlb_t⟩ := hlb ε hε
  obtain ⟨n₁b, hub_s, hub_t⟩ := hub ε hε
  refine ⟨max n₁a n₁b, fun n k hn hk hklt ↦ hlb_s ((le_max_left _ _).trans hn) hk hklt,
    hlb_t, fun n k hn hk_lo hk_hi ↦ hub_s ((le_max_right _ _).trans hn) hk_lo hk_hi, hub_t⟩

/-! ### 5. Source Discrepancy Witnesses and Intended-Domain Non-Vacuity -/

/-- Non-integrality witness for $t = c \alpha^{-2} \log n$: for arbitrarily large thresholds
$n_1$, taking an odd integer $n = 2n_1 + 3 \ge n_1$ and $\alpha = 1 / 2$ yields
$c \alpha^{-2} \log n \notin \mathbb{N}$. -/
theorem nonintegrality_witness_t :
    ∀ n₁ : ℕ, ∃ (n : ℕ) (α : ℝ), n₁ ≤ n ∧ 2 ≤ n ∧ 0 < α ∧ α ≤ 1 / 2 ∧
      ¬ ∃ m : ℕ, (m : ℝ) = constC * α ^ (-2 : ℤ) * Real.log n := by
  intro n₁
  refine ⟨2 * n₁ + 3, 1 / 2, by omega, by omega, by norm_num, le_rfl, ?_⟩
  rintro ⟨m, hm⟩
  have hcm : constC * ((1 / 2 : ℝ) ^ (-2 : ℤ)) = 4 * constC := by norm_num; ring
  rw [hcm] at hm
  have h100 : (25 : ℝ) * (m : ℝ) * Real.log 2 = Real.log ((2 * n₁ + 3 : ℕ) : ℝ) := by
    have hm' := congrArg (· * (25 * Real.log 2)) hm
    have h25 : 4 * constC * (25 * Real.log 2) = 1 := by
      calc 4 * constC * (25 * Real.log 2)
          = 100 * (constC * Real.log 2) := by ring
        _ = 100 * (1 / 100 : ℝ) := by rw [constC_mul_log_two]
        _ = 1 := by norm_num
    calc (25 : ℝ) * (m : ℝ) * Real.log 2
        = (m : ℝ) * (25 * Real.log 2) := by ring
      _ = 4 * constC * Real.log ((2 * n₁ + 3 : ℕ) : ℝ) * (25 * Real.log 2) := hm'
      _ = (4 * constC * (25 * Real.log 2)) * Real.log ((2 * n₁ + 3 : ℕ) : ℝ) := by ring
      _ = Real.log ((2 * n₁ + 3 : ℕ) : ℝ) := by rw [h25, one_mul]
  have hlog_pow : Real.log ((2 ^ (25 * m) : ℕ) : ℝ) = Real.log ((2 * n₁ + 3 : ℕ) : ℝ) := by
    push_cast [Nat.cast_pow]
    rw [Real.log_pow]
    push_cast at h100 ⊢
    exact h100
  have hpow_eq : (2 ^ (25 * m) : ℕ) = 2 * n₁ + 3 := by
    have hexp := congrArg Real.exp hlog_pow
    rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
    exact_mod_cast hexp
  rcases m with _ | m
  · simp at hpow_eq
  · have hdvd : 2 ∣ 2 ^ (25 * (m + 1)) := dvd_pow_self 2 (by omega)
    rw [hpow_eq] at hdvd
    omega

/-- Non-integrality witness for $T = (\frac{1}{2} + \alpha)\binom{t}{2}$: for arbitrarily large
thresholds $t_1$, taking $t = 4t_1 + 3 \ge t_1$ and $\alpha = 1 / 4$ gives
$(\frac{1}{2} + \alpha)\binom{t}{2} = \frac{3}{4}(4t_1 + 3)(2t_1 + 1) \notin \mathbb{N}$. -/
theorem nonintegrality_witness_T :
    ∀ t₁ : ℕ, ∃ (α : ℝ) (t : ℕ), t₁ ≤ t ∧ 3 ≤ t ∧ 0 < α ∧ α ≤ 1 / 2 ∧
      ¬ ∃ m : ℕ, (m : ℝ) = (1 / 2 + α) * (t.choose 2 : ℝ) := by
  intro t₁
  refine ⟨1 / 4, 4 * t₁ + 3, by omega, by omega, by norm_num, by norm_num, ?_⟩
  rintro ⟨m, hm⟩
  have hch : (4 * t₁ + 3).choose 2 = (4 * t₁ + 3) * (2 * t₁ + 1) := by
    have h2 : 2 * (4 * t₁ + 3).choose 2 = 2 * ((4 * t₁ + 3) * (2 * t₁ + 1)) := by
      rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]
      rw [show 4 * t₁ + 3 - 1 = 2 * (2 * t₁ + 1) by omega]
      ring
    exact Nat.mul_left_cancel (by norm_num) h2
  have hmul : (4 * m : ℕ) = 3 * ((4 * t₁ + 3) * (2 * t₁ + 1)) := by
    have hr : ((4 * m : ℕ) : ℝ) = ((3 * ((4 * t₁ + 3) * (2 * t₁ + 1)) : ℕ) : ℝ) := by
      push_cast [← hch]
      linarith
    exact_mod_cast hr
  have hmod := congrArg (· % 2) hmul
  simp [Nat.mul_mod, Nat.add_mod] at hmod

/-- Witness for the Claim 4.8 proof step (`Section4.tex:215-225`): there exists a valid $1$-FPC
$\mathcal{A}$ (`IsFractionalPseudocover 3 1 𝒜`) containing a large element $A_m = (x_m, w_m)$
and balancing weights $(\beta_i)_{i \in S}$ with $w_m + \sum_{i \in S} \beta_i > 1$, so collapsing
into a single pair $(x_0, w_0')$ violates $w_0' \le 1$ (repaired by unit-weight splitting in
`claim4_8_eliminate_large`). -/
theorem claim4_8_proof_weight_exceeds_one :
    ∃ (n k m : ℕ) (A : Fin (m + 1) → ℝ × ℝ),
      2 ≤ n ∧
      IsFractionalPseudocover n k ((Finset.univ : Finset (Fin (m + 1))).val.map A) ∧
      A (Fin.last m) ∈
        largePseudocoverElems k ((Finset.univ : Finset (Fin (m + 1))).val.map A) ∧
      ∃ (S : Finset (Fin m)) (β : Fin m → ℝ),
        (∀ i ∈ S, 0 < β i ∧ β i ≤ (A i.castSucc).2 ∧ (A i.castSucc).1 ≤ 8 * (k : ℝ) - 2) ∧
        (∑ i ∈ S, β i * ((A i.castSucc).1 ^ 3 - (A i.castSucc).1 ^ 4 / (8 * (k : ℝ) - 2)) +
          (A (Fin.last m)).2 *
            ((A (Fin.last m)).1 ^ 3 - (A (Fin.last m)).1 ^ 4 / (8 * (k : ℝ) - 2)) = 0) ∧
        1 < (A (Fin.last m)).2 + ∑ i ∈ S, β i := by
  let A : Fin 6 → ℝ × ℝ := fun i ↦ if i.1 = 5 then (7, 1) else (3, 1)
  have hmem : ∀ p ∈ ((Finset.univ : Finset (Fin 6)).val.map A), p = (7, 1) ∨ p = (3, 1) := by
    intro p hp
    rcases Multiset.mem_map.mp hp with ⟨i, _, rfl⟩
    by_cases hi : i.1 = 5 <;> simp [A, hi]
  have hsum : ∀ f : ℝ × ℝ → ℝ,
      (((Finset.univ : Finset (Fin 6)).val.map A).map f).sum = f (7, 1) + 5 * f (3, 1) := by
    intro f
    have heq : (((Finset.univ : Finset (Fin 6)).val.map A).map f).sum = ∑ i : Fin 6, f (A i) := by
      simp [Finset.sum_eq_multiset_sum]
    rw [heq, Fin.sum_univ_castSucc]
    have hconst : ∀ i : Fin 5, A i.castSucc = (3, 1) := fun i ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt i.2)
    have hrest : ∑ i : Fin 5, f (A i.castSucc) = 5 * f (3, 1) := by
      rw [Finset.sum_congr rfl fun i _ ↦ congrArg f (hconst i)]
      simp
    have hlast : f (A (Fin.last 5)) = f (7, 1) := by simp [A]
    linarith
  have hfpc : IsFractionalPseudocover 3 1 ((Finset.univ : Finset (Fin 6)).val.map A) := by
    rw [isFractionalPseudocover_iff]
    refine ⟨by omega, fun p hp ↦ ?_, ?_, ?_⟩
    · rcases hmem p hp with rfl | rfl <;> norm_num
    · rw [hsum]
      norm_num
    · rw [hsum]
      have hlog3 : (1 / 2 : ℝ) ≤ Real.log 3 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        have h2 : Real.exp (1 / 2) ≤ 2 := by
          have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
          rw [Real.exp_neg] at h1
          nlinarith [mul_inv_cancel₀ hpos.ne']
        have h3 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have := Real.log_le_log (Real.exp_pos _) h2
          rwa [Real.log_exp] at this
        exact h3.trans (Real.log_le_log (by norm_num) (by norm_num))
      have hden : 1 ≤ 3 * (9 * Real.log (3 : ℕ)) ^ 2 := by
        norm_num
        nlinarith [hlog3]
      have hfrac : (1 : ℝ) * (3 : ℕ) ^ 2 / (3 * (9 * Real.log (3 : ℕ)) ^ 2) ≤ 9 := by
        rw [div_le_iff₀ (by positivity)]
        norm_num at *
        nlinarith
      linarith
  have hlarge : A (Fin.last 5) ∈
      largePseudocoverElems 1 ((Finset.univ : Finset (Fin 6)).val.map A) := by
    rw [mem_largePseudocoverElems]
    refine ⟨Multiset.mem_map.mpr ⟨Fin.last 5, Finset.mem_def.mp (Finset.mem_univ _), rfl⟩, ?_⟩
    have hA5 : A (Fin.last 5) = (7, 1) := by simp [A]
    rw [hA5]
    norm_num
  obtain ⟨S, β, hS, hbal⟩ := claim4_7_balancing_subset hfpc hlarge
  refine ⟨3, 1, 5, A, by norm_num, hfpc, hlarge, S, β, hS, hbal, ?_⟩
  have hlast : A (Fin.last 5) = (7, 1) := by simp [A]
  have hS_pos : 0 < ∑ i ∈ S, β i := by
    have hbal' : ∑ i ∈ S, β i * (27 / 2 : ℝ) = (343 / 6 : ℝ) := by
      have hconst : ∀ i : Fin 5, A i.castSucc = (3, 1) := fun i ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt i.2)
      have h1 :
          ∑ i ∈ S, β i * ((A i.castSucc).1 ^ 3 - (A i.castSucc).1 ^ 4 / (8 * ((1 : ℕ) : ℝ) - 2)) =
          ∑ i ∈ S, β i * (27 / 2 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hconst i]
        norm_num
      rw [h1, hlast] at hbal
      norm_num at hbal ⊢
      linarith
    have hsum_eq : ∑ i ∈ S, β i = 343 / 81 := by
      rw [← Finset.sum_mul] at hbal'
      linarith
    linarith
  rw [hlast]
  linarith

/-- Witness for the proof step in Fact 7.4 (`\label{thm: entropy2}`, `Section7.tex:128-137`):
at $\alpha = 1 / 2$ and $\beta = 49 / 100 \in (0, 2\alpha]$, both the claimed parenthesized lower
bound $2 - \frac{1}{(1 - 2\beta)\log 2}$ and the true derivative
$f'(\beta) = -\frac{1}{\log 2}\log\!\left(1 + \frac{4\beta}{1 - 2\beta}\right) + 8\beta$ are
strictly negative (`fact7_4_binEntropy_sub_one_ge` proves the inequality on all of $[0, 1/2]$
by splitting at the inflection point). -/
theorem fact7_4_proof_deriv_negative :
    ∃ (α β : ℝ), 0 < α ∧ α ≤ 1 / 2 ∧ 0 < β ∧ β ≤ 2 * α ∧ β < 1 / 2 ∧
      2 - 1 / ((1 - 2 * β) * Real.log 2) < 0 ∧
      -(1 / Real.log 2) * Real.log (1 + 4 * β / (1 - 2 * β)) + 8 * β < 0 := by
  refine ⟨1 / 2, 49 / 100, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lt1 : Real.log 2 < 1 := by
      have h2_lt_e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      have := Real.log_lt_log (by norm_num) h2_lt_e
      rwa [Real.log_exp] at this
    have hmul : (1 - 2 * (49 / 100 : ℝ)) * Real.log 2 < 1 / 2 := by nlinarith
    have hgt : (2 : ℝ) < 1 / ((1 - 2 * (49 / 100 : ℝ)) * Real.log 2) := by
      rw [lt_div_iff₀ (mul_pos (by norm_num) hlog2_pos)]
      linarith
    linarith
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hval : (1 : ℝ) + 4 * (49 / 100 : ℝ) / (1 - 2 * (49 / 100 : ℝ)) = 99 := by norm_num
    rw [hval]
    have h64 : (2 : ℝ) ^ (6 : ℕ) < 99 := by norm_num
    have hlog64 : 6 * Real.log 2 < Real.log 99 := by
      have h := Real.log_lt_log (by positivity) h64
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hdiv6 : 6 < Real.log 99 / Real.log 2 := (lt_div_iff₀ hlog2_pos).mpr hlog64
    linarith [show -(1 / Real.log 2) * Real.log 99 + 8 * (49 / 100 : ℝ) =
        -(Real.log 99 / Real.log 2) + 98 / 25 by ring]

/-- Intended-domain joint non-vacuity: for $\varepsilon = 1 / 8$, there exist large $n$, $k$ in
the Theorem 1.1 window, $\alpha = k^{-1/2 + \varepsilon}$,
$t = \lfloor c \alpha^{-2} \log n \rfloor_+$, and a concrete graph $G$ on `Fin n` that
simultaneously satisfies `SatisfiesP1 G` and `IsAlphaTGood G α t` and achieves both the lower and
upper bounds of `theorem1_1_main`. -/
theorem intended_domain_nonvacuity :
    ∃ (c₁ c₂ : ℝ) (n k : ℕ) (α : ℝ) (t : ℕ) (G : SimpleGraph (Fin n)),
      0 < c₁ ∧ 0 < c₂ ∧ 2 ≤ n ∧ 1 < k ∧ (k : ℝ) < (n : ℝ) ^ ((1 / 2 : ℝ) - (1 / 8 : ℝ)) ∧
      (Real.log (Real.log n)) ^ (1 / (1 / 8 : ℝ)) ≤ (k : ℝ) ∧ (k : ℝ) ≤ Real.log n ∧
      (1 / Real.log n) ^ ((1 / 2 : ℝ) - (1 / 8 : ℝ)) ≤ α ∧ α ≤ 1 / 2 ∧
      α = (k : ℝ) ^ (-(1 / 2 : ℝ) + (1 / 8 : ℝ)) ∧
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊ ∧
      SatisfiesP1 G ∧
      IsAlphaTGood G α t ∧
      c₁ * (n : ℝ) ^ 2 / ((k : ℝ) ^ 3 * (Real.log n) ^ 2) ≤ (kRepresentationNumber G k : ℝ) ∧
      (kRepresentationNumber G k : ℝ) ≤
        c₂ * (n : ℝ) ^ 2 / ((k : ℝ) ^ (1 - 4 * (1 / 8 : ℝ)) * (Real.log n) ^ 2) := by
  let ε : ℝ := 1 / 8
  have hε0 : 0 < ε := by norm_num
  have hε1 : ε < 1 / 2 := by norm_num
  obtain ⟨c₁, hc₁_pos, hlb_det⟩ := lemma3_2_lower_bound
  obtain ⟨c₂, hc₂_pos, hlt_det, _⟩ := exists_good_constant_upper
  obtain ⟨n_lb, hlb_n⟩ := hlb_det ε hε0
  obtain ⟨n_ub, hub_n⟩ := hlt_det ε hε0 hε1
  obtain ⟨n_cnt, hcnt_n⟩ := lemma3_7_counting_lemma ε hε0
  obtain ⟨n_rng, hrng_n⟩ := alpha_range_of_k_range hε0 hε1
  have hk_win : ∀ᶠ n : ℕ in atTop,
      2 ≤ ⌈(Real.log (Real.log n)) ^ (1 / ε)⌉₊ ∧
      ((⌈(Real.log (Real.log n)) ^ (1 / ε)⌉₊ : ℕ) : ℝ) ≤ Real.log n ∧
      ((⌈(Real.log (Real.log n)) ^ (1 / ε)⌉₊ : ℕ) : ℝ) < (n : ℝ) ^ ((1 / 2 : ℝ) - ε) := by
    have ho1 : (fun x : ℝ ↦ (Real.log (Real.log x)) ^ (8 : ℝ) + 1) =o[atTop] Real.log := by
      have hlog8 : (fun y : ℝ ↦ (Real.log y) ^ (8 : ℝ)) =o[atTop] (fun y : ℝ ↦ y ^ (1 : ℝ)) :=
        isLittleO_log_rpow_rpow_atTop (8 : ℝ) one_pos
      have h8 : (fun x : ℝ ↦ (Real.log (Real.log x)) ^ (8 : ℝ)) =o[atTop] Real.log := by
        simpa only [Function.comp_def, Real.rpow_one] using
          hlog8.comp_tendsto Real.tendsto_log_atTop
      have hconst : (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop] Real.log :=
        Asymptotics.isLittleO_const_left.mpr
          (Or.inr (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop))
      exact h8.add hconst
    have hlog_n : (fun x : ℝ ↦ Real.log x) =o[atTop] (fun x : ℝ ↦ x ^ (3 / 8 : ℝ)) := by
      simpa using isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 3 / 8)
    filter_upwards [tendsto_log_log_atTop_nat.eventually_ge_atTop 2,
      tendsto_natCast_atTop_atTop.eventually (ho1.bound (by norm_num : (0 : ℝ) < 1 / 2)),
      tendsto_natCast_atTop_atTop.eventually (hlog_n.bound (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop 3] with n hll2 hb1 hb2 hn3
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hk_ge2 : (2 : ℝ) ≤ (Real.log (Real.log n)) ^ (1 / ε) := by
      rw [show 1 / ε = (8 : ℝ) by norm_num]
      have hpow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) hll2 (by norm_num : (0 : ℝ) ≤ 8)
      linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ (8 : ℝ) by norm_num]
    have hk_nat_ge2 : 2 ≤ ⌈(Real.log (Real.log n)) ^ (1 / ε)⌉₊ := by
      exact_mod_cast hk_ge2.trans (Nat.le_ceil _)
    have hceil_lt : ((⌈(Real.log (Real.log n)) ^ (1 / ε)⌉₊ : ℕ) : ℝ) <
        (Real.log (Real.log n)) ^ (8 : ℝ) + 1 := by
      have h1e : 1 / ε = (8 : ℝ) := by norm_num
      rw [h1e]
      exact Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith) (8 : ℝ))
    rw [Real.norm_of_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) (8 : ℝ)) zero_le_one),
      Real.norm_of_nonneg hlog_pos.le] at hb1
    rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hb2
    have hle_log : ((⌈(Real.log (Real.log n)) ^ (1 / ε)⌉₊ : ℕ) : ℝ) ≤ Real.log n := by linarith
    have hlt_pow : ((⌈(Real.log (Real.log n)) ^ (1 / ε)⌉₊ : ℕ) : ℝ) <
        (n : ℝ) ^ ((1 / 2 : ℝ) - ε) := by
      rw [show (1 / 2 : ℝ) - ε = 3 / 8 by norm_num]
      linarith
    exact ⟨hk_nat_ge2, hle_log, hlt_pow⟩
  have hprob_gt : ∀ᶠ n : ℕ in atTop,
      2 * (n : ℝ) ^ (-(10 / 3 : ℝ)) + 2 * Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ)) < 1 := by
    have hlim1 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-(10 / 3 : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 10 / 3)).comp
          tendsto_natCast_atTop_atTop)
    have hlim2 : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
          tendsto_natCast_atTop_atTop)))
    have hsum : Tendsto (fun n : ℕ ↦
        2 * (n : ℝ) ^ (-(10 / 3 : ℝ)) + 2 * Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ))) atTop (nhds 0) := by
      simpa using hlim1.add hlim2
    exact hsum.eventually_lt_const (by norm_num)
  obtain ⟨n, ⟨⟨⟨⟨⟨⟨hn_lb, hn_ub⟩, hn_cnt⟩, hn_rng⟩, hn_3⟩, hwin⟩, hprob_lt⟩⟩ :=
    (Filter.eventually_ge_atTop n_lb |>.and (eventually_ge_atTop n_ub)
      |>.and (eventually_ge_atTop n_cnt) |>.and (eventually_ge_atTop n_rng)
      |>.and (eventually_ge_atTop 3) |>.and hk_win |>.and hprob_gt).exists
  let k : ℕ := ⌈(Real.log (Real.log n)) ^ (1 / ε)⌉₊
  have hk_lo : (Real.log (Real.log n)) ^ (1 / ε) ≤ (k : ℝ) := Nat.le_ceil _
  obtain ⟨hk_ge2, hk_hi, hk_lt⟩ := hwin
  obtain ⟨hα₁, hα₂⟩ := hrng_n hn_rng hk_lo hk_hi
  set α : ℝ := (k : ℝ) ^ (-(1 / 2 : ℝ) + ε)
  set t : ℕ := ⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊
  have hbad1 : (SimpleGraph.binomialRandom (Fin n) halfProb).real
      {G : SimpleGraph (Fin n) | ¬ SatisfiesP1 G} ≤ 2 * (n : ℝ) ^ (-(10 / 3 : ℝ)) :=
    fact3_1_not_satisfiesP1_le hn_3
  have hbad2 : (SimpleGraph.binomialRandom (Fin n) halfProb).real
      {G : SimpleGraph (Fin n) | ¬ IsAlphaTGood G α t} ≤ 2 * Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ)) := by
    have hcompl : {G : SimpleGraph (Fin n) | ¬ IsAlphaTGood G α t} =
        ({G : SimpleGraph (Fin n) | IsAlphaTGood G α t})ᶜ := by ext G; simp
    rw [hcompl, measureReal_compl (measurableSet_simpleGraph _), probReal_univ]
    have hcnt_bound := hcnt_n hn_cnt hα₁ hα₂ rfl
    linarith [hcnt_bound]
  have hunion : (SimpleGraph.binomialRandom (Fin n) halfProb).real
      ({G | ¬ SatisfiesP1 G} ∪ {G | ¬ IsAlphaTGood G α t}) < 1 := by
    have hle := (measureReal_union_le (μ := SimpleGraph.binomialRandom (Fin n) halfProb)
      {G | ¬ SatisfiesP1 G} {G | ¬ IsAlphaTGood G α t}).trans (add_le_add hbad1 hbad2)
    exact lt_of_le_of_lt hle hprob_lt
  have hgood_pos : 0 < (SimpleGraph.binomialRandom (Fin n) halfProb).real
      {G : SimpleGraph (Fin n) | SatisfiesP1 G ∧ IsAlphaTGood G α t} := by
    have hcompl : {G : SimpleGraph (Fin n) | SatisfiesP1 G ∧ IsAlphaTGood G α t} =
        ({G | ¬ SatisfiesP1 G} ∪ {G | ¬ IsAlphaTGood G α t})ᶜ := by
      ext G; simp
    rw [hcompl, measureReal_compl (measurableSet_simpleGraph _), probReal_univ]
    linarith
  have hnonempty : {G : SimpleGraph (Fin n) | SatisfiesP1 G ∧ IsAlphaTGood G α t}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hgood_pos
    exact lt_irrefl 0 hgood_pos
  obtain ⟨G, hP1, hGood⟩ := hnonempty
  have hlb_cov := hlb_n G k (by simpa only [Fintype.card_fin] using hn_lb) hk_ge2
    (by simpa only [Fintype.card_fin] using hk_lt) hP1
  have hGood' : IsAlphaTGood G ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε))
      ⌊constC * ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε)) ^ (-2 : ℤ) *
        Real.log (Fintype.card (Fin n))⌋₊ := by
    simpa only [Fintype.card_fin] using hGood
  have hub_cov := hub_n G k (by simpa only [Fintype.card_fin] using hn_ub)
    (by simpa only [Fintype.card_fin] using hk_lo)
    (by simpa only [Fintype.card_fin] using hk_hi) hGood'
  rw [← kRepresentationNumber_eq_kCoverNumber G k] at hlb_cov hub_cov
  simp only [Fintype.card_fin] at hlb_cov hub_cov
  exact ⟨c₁, c₂, n, k, α, t, G, hc₁_pos, hc₂_pos, by omega, hk_ge2, hk_lt, hk_lo, hk_hi,
    hα₁, hα₂, rfl, rfl, hP1, hGood, hlb_cov, hub_cov⟩

end Papers.arxiv_2403_01563
