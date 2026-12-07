module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: The Anh Han, Manh Hong Duong, and Matjaz Perc,
"Evolutionary mechanisms that promote cooperation may not promote social welfare",
arXiv:2408.05373 (v2), https://arxiv.org/abs/2408.05373 (J. R. Soc. Interface 21, 20240547, 2024,
DOI 10.1098/rsif.2024.0547). Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
equations, and analytical results translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2408_05373.EvolutionaryProcess

/-!
# Stationary Mutation-Selection Equilibrium, Strategy Frequencies, and Net Social Welfare

This module formalizes the ergodicity, unique stationary distribution, long-term strategy
frequencies, social welfare, and institutional intervention costs from Sections 2.2 and 2.3 of
Han, Duong, and Perc (`arXiv:2408.05373v2`):

- **Ergodic Markov chain structure**: irreducibility (`isIrreducible_evolTransitionMatrix`),
  unichain structure (`isUnichain_evolTransitionMatrix`), aperiodicity and primitivity for
  $\mu < 1$ (`isAperiodic_evolTransitionMatrix`, `isPrimitive_evolTransitionMatrix`), and the
  exact bipartite sharpness boundary at $m = 2, \mu = 1$
  (`not_isAperiodic_evolTransitionMatrix_two_mu_one`).
- **Unique positive stationary distribution (`stationaryDist`)**: existence, uniqueness, strict
  positivity on all states (`stationaryDist_pos`), matrix-power convergence
  (`tendsto_evolTransitionMatrix_pow`), and invariance under payoff profiles sharing pairwise
  fitness differences (`stationaryDist_congr_fitness_diff`).
- **Strategy frequencies (`strategyFreq`, Equation (5))**: nonnegativity, upper bound $1$, unit
  sum, exact neutral-drift uniformity $f_i = 1 / m$ at $\beta = 0$
  (`strategyFreq_stationaryDist_zero_beta`), and the universal positive mutation floor
  $\mu / (N(\mu + m - 1)) \le f_i$ (`strategyFreq_stationaryDist_ge_floor`).
- **Social welfare and external intervention (`socialWelfare`, `stateInstBudget`,
  `expectedInstCost`, `unnormalizedNetWelfare`, `netSocialWelfare`, Equations (6)–(7))**: expected
  per-capita population welfare, expected institutional cost, per-capita net welfare
  $SW(\Theta) - E(\Theta) / N$, and its exact relation to the unnormalized expression
  $SW(\Theta) - E(\Theta)$.

## Main declarations

- `isIrreducible_evolTransitionMatrix`, `isUnichain_evolTransitionMatrix`,
  `isAperiodic_evolTransitionMatrix`, `isPrimitive_evolTransitionMatrix`,
  `not_isAperiodic_evolTransitionMatrix_two_mu_one`: ergodic classification of
  `evolTransitionMatrix`.
- `stationaryDist`, `stationaryDist_isProbDist`, `stationaryDist_isStationary`,
  `stationaryDist_pos`, `tendsto_evolTransitionMatrix_pow`, `stationaryDist_congr_fitness_diff`:
  unique positive stationary mutation-selection distribution.
- `strategyFreq`, `strategyFreq_stationaryDist_zero_beta`, `strategyFreq_stationaryDist_ge_floor`:
  equilibrium strategy frequencies, neutral drift, and universal mutation lower bound.
- `socialWelfare`, `stateInstBudget`, `expectedInstCost`, `unnormalizedNetWelfare`,
  `netSocialWelfare`, `netSocialWelfare_eq_sum`, `unnormalizedNetWelfare_sub_netSocialWelfare`:
  social welfare and institutional intervention budget equations.

## Source correspondence

Anchored to `revised1_-_clean.tex` (`arXiv:2408.05373v2`),
Section 2.2 (*Evolutionary processes*, Equations (5)–(6), lines 239–254) and Section 2.3
(*Social welfare with external intervention*, Equation (7), lines 256–269).

## Formalization Notes

In Section 2.3 (line 267), `unnormalizedNetWelfare` writes $SW(\Theta) - E(\Theta)$ where
$SW(\Theta)$ is normalized by $1/N$ (Equation (6), line 252) while $E(\Theta)$ is not
(Equation (7), line 265); `netSocialWelfare` records the dimensionally consistent per-capita
quantity $SW(\Theta) - E(\Theta) / N$ used in Section 3.2 (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2408_05373

open scoped BigOperators Matrix Topology
open Filter Finset ProbabilityTheory

section Ergodicity

private lemma exists_pos_pow_to_popSingle {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (β : ℝ) (f : PopulationState m N → Fin m → ℝ)
    (n : PopulationState m N) :
    let _ : NeZero m := ⟨by omega⟩
    ∃ k : ℕ, 0 < (evolTransitionMatrix m N μ β f ^ k) n (popSingle m N) := by
  let _ : NeZero m := ⟨by omega⟩
  have hStoch := isStochasticMatrix_evolTransitionMatrix hm hN hμ0.le hμ1 β f
  have haux : ∀ d : ℕ, ∀ s : PopulationState m N, N - (s.1 0 : ℕ) = d →
      ∃ k : ℕ, 0 < (evolTransitionMatrix m N μ β f ^ k) s (popSingle m N) := by
    intro d
    induction d with
    | zero =>
      intro s hd
      have hs0 : (s.1 0 : ℕ) = N := by have := popCount_le s 0; omega
      have hseq : s = popSingle m N := by
        apply Subtype.ext
        ext i
        by_cases hi : i = 0
        · subst hi; simp [hs0]
        · simp only [popSingle_apply, hi, ↓reduceIte]
          have hsum := s.2
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m)), hs0] at hsum
          have hzero : ∑ j ∈ Finset.univ.erase (0 : Fin m), (s.1 j : ℕ) = 0 := by omega
          exact Finset.sum_eq_zero_iff.mp hzero i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      subst hseq
      exact ⟨0, by simp⟩
    | succ d ih =>
      intro s hd
      have hs0_lt : (s.1 0 : ℕ) < N := by have := popCount_le s 0; omega
      have hex_i : ∃ i : Fin m, i ≠ 0 ∧ 1 ≤ (s.1 i : ℕ) := by
        by_contra hall
        push Not at hall
        have hsum := s.2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m))] at hsum
        have hzero : ∑ i ∈ Finset.univ.erase (0 : Fin m), (s.1 i : ℕ) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
          have := hall i hi0
          omega
        omega
      obtain ⟨i, hi0, hi1⟩ := hex_i
      let s' := popStep s i 0 hi0 hi1
      have hs'_d : N - (s'.1 0 : ℕ) = d := by
        simp only [s', popStep_apply_right]
        omega
      obtain ⟨k, hk⟩ := ih s' hs'_d
      refine ⟨k + 1, ?_⟩
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_pos' (fun u _ ↦ mul_nonneg (hStoch.nonneg s u)
        (Matrix.pow_apply_nonneg hStoch.nonneg k u (popSingle m N)))
        ⟨s', Finset.mem_univ s', mul_pos ?_ hk⟩
      rw [evolTransitionMatrix_popStep]
      exact stepTransitionProb_pos hm hN hμ0 hμ1 β f s i 0 hi1
  exact haux (N - (n.1 0 : ℕ)) n rfl

private lemma exists_pos_pow_from_popSingle {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (β : ℝ) (f : PopulationState m N → Fin m → ℝ)
    (n : PopulationState m N) :
    let _ : NeZero m := ⟨by omega⟩
    ∃ k : ℕ, 0 < (evolTransitionMatrix m N μ β f ^ k) (popSingle m N) n := by
  let _ : NeZero m := ⟨by omega⟩
  have hStoch := isStochasticMatrix_evolTransitionMatrix hm hN hμ0.le hμ1 β f
  have haux : ∀ d : ℕ, ∀ s : PopulationState m N, N - (s.1 0 : ℕ) = d →
      ∃ k : ℕ, 0 < (evolTransitionMatrix m N μ β f ^ k) (popSingle m N) s := by
    intro d
    induction d with
    | zero =>
      intro s hd
      have hs0 : (s.1 0 : ℕ) = N := by have := popCount_le s 0; omega
      have hseq : s = popSingle m N := by
        apply Subtype.ext
        ext i
        by_cases hi : i = 0
        · subst hi; simp [hs0]
        · simp only [popSingle_apply, hi, ↓reduceIte]
          have hsum := s.2
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m)), hs0] at hsum
          have hzero : ∑ j ∈ Finset.univ.erase (0 : Fin m), (s.1 j : ℕ) = 0 := by omega
          exact Finset.sum_eq_zero_iff.mp hzero i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      subst hseq
      exact ⟨0, by simp⟩
    | succ d ih =>
      intro s hd
      have hs0_lt : (s.1 0 : ℕ) < N := by have := popCount_le s 0; omega
      have hex_i : ∃ i : Fin m, i ≠ 0 ∧ 1 ≤ (s.1 i : ℕ) := by
        by_contra hall
        push Not at hall
        have hsum := s.2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m))] at hsum
        have hzero : ∑ i ∈ Finset.univ.erase (0 : Fin m), (s.1 i : ℕ) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
          have := hall i hi0
          omega
        omega
      obtain ⟨i, hi0, hi1⟩ := hex_i
      let sPrev := popStep s i 0 hi0 hi1
      have hsPrev_d : N - (sPrev.1 0 : ℕ) = d := by
        simp only [sPrev, popStep_apply_right]
        omega
      have hsPrev0 : 1 ≤ (sPrev.1 0 : ℕ) := by
        simp only [sPrev, popStep_apply_right]
        omega
      have hs_eq : popStep sPrev 0 i hi0.symm hsPrev0 = s := by
        apply Subtype.ext
        ext l
        by_cases hl0 : l = 0
        · subst hl0; simp [sPrev]
        · by_cases hli : l = i
          · subst hli; simp [sPrev]; omega
          · simp [sPrev, hl0, hli]
      obtain ⟨k, hk⟩ := ih sPrev hsPrev_d
      refine ⟨k + 1, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_pos' (fun u _ ↦ mul_nonneg
        (Matrix.pow_apply_nonneg hStoch.nonneg k (popSingle m N) u) (hStoch.nonneg u s))
        ⟨sPrev, Finset.mem_univ sPrev, mul_pos hk ?_⟩
      rw [← hs_eq, evolTransitionMatrix_popStep]
      exact stepTransitionProb_pos hm hN hμ0 hμ1 β f sPrev 0 i hsPrev0
  exact haux (N - (n.1 0 : ℕ)) n rfl

/-- The evolutionary transition matrix is irreducible whenever `2 ≤ m`, `1 ≤ N`, `0 < μ`, and
`μ ≤ 1`. -/
theorem isIrreducible_evolTransitionMatrix {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (β : ℝ) (f : PopulationState m N → Fin m → ℝ) :
    (evolTransitionMatrix m N μ β f).IsIrreducible := by
  let _ : NeZero m := ⟨by omega⟩
  have hStoch := isStochasticMatrix_evolTransitionMatrix hm hN hμ0.le hμ1 β f
  rw [Matrix.isIrreducible_iff_exists_pow_pos hStoch.nonneg]
  intro n n'
  obtain ⟨k₁, hk₁⟩ := exists_pos_pow_to_popSingle hm hN hμ0 hμ1 β f n
  obtain ⟨k₂, hk₂⟩ := exists_pos_pow_from_popSingle hm hN hμ0 hμ1 β f n'
  rcases eq_or_ne (k₁ + k₂) 0 with h0 | hpos
  · have hk10 : k₁ = 0 := by omega
    have hk20 : k₂ = 0 := by omega
    subst hk10; subst hk20
    simp only [pow_zero, Matrix.one_apply] at hk₁ hk₂
    have hn1 : n = popSingle m N := by by_contra hne; simp [hne] at hk₁
    have hn2 : popSingle m N = n' := by by_contra hne; simp [hne] at hk₂
    subst hn1; subst hn2
    have h0_lt : (0 : Fin m) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    let s1 := popStep (popSingle m N) 0 ⟨1, by omega⟩ h0_lt
      (by simp only [popSingle_apply, ↓reduceIte]; exact hN)
    have hs1_1 : 1 ≤ (s1.1 ⟨1, by omega⟩ : ℕ) := by simp [s1]
    have hback : popStep s1 ⟨1, by omega⟩ 0 h0_lt.symm hs1_1 = popSingle m N := by
      apply Subtype.ext; ext l
      by_cases hl0 : l = 0
      · subst hl0; simp [s1]; omega
      · by_cases hl1 : l = ⟨1, by omega⟩
        · subst hl1; simp [s1]
        · simp [s1, hl0, hl1]
    refine ⟨2, by omega, ?_⟩
    rw [pow_two, Matrix.mul_apply]
    refine Finset.sum_pos' (fun u _ ↦ mul_nonneg (hStoch.nonneg _ u) (hStoch.nonneg u _))
      ⟨s1, Finset.mem_univ s1, mul_pos ?_ ?_⟩
    · rw [evolTransitionMatrix_popStep]
      exact stepTransitionProb_pos hm hN hμ0 hμ1 β f (popSingle m N) 0 ⟨1, by omega⟩
        (by simp only [popSingle_apply, ↓reduceIte]; exact hN)
    · rw [← hback, evolTransitionMatrix_popStep]
      exact stepTransitionProb_pos hm hN hμ0 hμ1 β f s1 ⟨1, by omega⟩ 0 hs1_1
  · refine ⟨k₁ + k₂, Nat.pos_of_ne_zero hpos, ?_⟩
    exact Matrix.pow_apply_add_pos_of_pos hStoch.nonneg hk₁ hk₂

/-- The evolutionary transition matrix is unichain whenever `2 ≤ m`, `1 ≤ N`, `0 < μ`, and
`μ ≤ 1`. -/
theorem isUnichain_evolTransitionMatrix {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (β : ℝ) (f : PopulationState m N → Fin m → ℝ) :
    (evolTransitionMatrix m N μ β f).IsUnichain := by
  have _ : NeZero m := ⟨by omega⟩
  exact (isIrreducible_evolTransitionMatrix hm hN hμ0 hμ1 β f).isUnichain
    (isStochasticMatrix_evolTransitionMatrix hm hN hμ0.le hμ1 β f)

/-- The evolutionary transition matrix is aperiodic whenever `2 ≤ m`, `1 ≤ N`, and `0 ≤ μ < 1`. -/
theorem isAperiodic_evolTransitionMatrix {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (β : ℝ) (f : PopulationState m N → Fin m → ℝ) :
    (evolTransitionMatrix m N μ β f).IsAperiodic := by
  have hStoch := isStochasticMatrix_evolTransitionMatrix hm hN hμ0 hμ1.le β f
  intro n
  refine ⟨1, fun k hk ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction r with
  | zero =>
    simpa using evolTransitionMatrix_diag_pos hm hN hμ1 β f n
  | succ r ih =>
    rw [show 1 + (r + 1) = (1 + r) + 1 by omega]
    exact Matrix.pow_apply_add_pos_of_pos hStoch.nonneg (ih (by omega))
      (by simpa using evolTransitionMatrix_diag_pos hm hN hμ1 β f n)

/-- The evolutionary transition matrix is primitive whenever `2 ≤ m`, `1 ≤ N`, and `0 < μ < 1`. -/
theorem isPrimitive_evolTransitionMatrix {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (β : ℝ) (f : PopulationState m N → Fin m → ℝ) :
    (evolTransitionMatrix m N μ β f).IsPrimitive :=
  (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mpr
    ⟨isIrreducible_evolTransitionMatrix hm hN hμ0 hμ1.le β f,
      isAperiodic_evolTransitionMatrix hm hN hμ0.le hμ1 β f⟩

/-- Sharpness boundary at `m = 2, μ = 1`: pure uniform mutation between two strategies flips
parity at every step and is therefore not aperiodic. -/
theorem not_isAperiodic_evolTransitionMatrix_two_mu_one {N : ℕ} (hN : 1 ≤ N) (β : ℝ)
    (f : PopulationState 2 N → Fin 2 → ℝ) :
    ¬ (evolTransitionMatrix 2 N 1 β f).IsAperiodic := by
  have hparity : ∀ (n n' : PopulationState 2 N),
      ((n.1 0 : ℕ) + (n'.1 0 : ℕ)) % 2 = 0 → evolTransitionMatrix 2 N 1 β f n n' = 0 := by
    intro n n' hpar
    by_cases hnn' : n = n'
    · subst hnn'
      rw [evolTransitionMatrix_self]
      have huniv2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [huniv2, Finset.sum_pair (by decide)]
      have he0 : ({0, 1} : Finset (Fin 2)).erase 0 = {1} := by decide
      have he1 : ({0, 1} : Finset (Fin 2)).erase 1 = {0} := by decide
      rw [he0, he1, Finset.sum_singleton, Finset.sum_singleton]
      simp only [stepTransitionProb_def, Nat.cast_ofNat, sub_self, zero_mul, add_zero]
      have hsumN : ((n.1 0 : ℕ) : ℝ) + ((n.1 1 : ℕ) : ℝ) = (N : ℝ) := by
        have h := n.2
        rw [Fin.sum_univ_two] at h
        exact_mod_cast h
      have hNpos : (0 : ℝ) < (N : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      calc 1 - (((n.1 0 : ℕ) : ℝ) / (N : ℝ) * (1 / ((2 : ℝ) - 1)) +
              ((n.1 1 : ℕ) : ℝ) / (N : ℝ) * (1 / ((2 : ℝ) - 1))) =
            1 - (((n.1 0 : ℕ) : ℝ) + ((n.1 1 : ℕ) : ℝ)) / (N : ℝ) := by ring
        _ = 1 - (N : ℝ) / (N : ℝ) := by rw [hsumN]
        _ = 0 := by rw [div_self hNpos.ne', sub_self]
    · apply evolTransitionMatrix_eq_zero_of_not_step 2 N 1 β f hnn'
      intro i j hij hi heq
      have h0eq := congrArg (fun s : PopulationState 2 N ↦ (s.1 0 : ℕ)) heq
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change (n'.1 0 : ℕ) = ((popStep n 0 1 hij hi).1 0 : ℕ) at h0eq
        change 1 ≤ (n.1 0 : ℕ) at hi
        rw [popStep_apply_left] at h0eq
        omega
      · change (n'.1 0 : ℕ) = ((popStep n 1 0 hij hi).1 0 : ℕ) at h0eq
        rw [popStep_apply_right] at h0eq
        omega
      · exact absurd rfl hij
  have hpow_even : ∀ (r : ℕ) (n n' : PopulationState 2 N),
      ((n.1 0 : ℕ) + (n'.1 0 : ℕ)) % 2 = 1 →
        (evolTransitionMatrix 2 N 1 β f ^ (2 * r)) n n' = 0 := by
    intro r
    induction r with
    | zero =>
      rintro n n' hpar
      have hne : n ≠ n' := fun h ↦ by
        rw [← h] at hpar
        omega
      simp [pow_zero, hne]
    | succ r ih =>
      intro n n' hpar
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun mid _ ↦ ?_
      by_cases hmid : ((n.1 0 : ℕ) + (mid.1 0 : ℕ)) % 2 = 0
      · have h1 : (evolTransitionMatrix 2 N 1 β f ^ (2 * r + 1)) n mid = 0 := by
          rw [pow_succ, Matrix.mul_apply]
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          by_cases hu : ((n.1 0 : ℕ) + (u.1 0 : ℕ)) % 2 = 1
          · rw [ih n u hu, zero_mul]
          · rw [hparity u mid (by omega), mul_zero]
        rw [h1, zero_mul]
      · rw [hparity mid n' (by omega), mul_zero]
  intro hAp
  obtain ⟨M, hM⟩ := hAp (popSingle 2 N)
  have hodd := hM (2 * M + 1) (by omega)
  rw [pow_succ, Matrix.mul_apply] at hodd
  have hzero : ∑ mid : PopulationState 2 N,
      (evolTransitionMatrix 2 N 1 β f ^ (2 * M)) (popSingle 2 N) mid *
        evolTransitionMatrix 2 N 1 β f mid (popSingle 2 N) = 0 := by
    refine Finset.sum_eq_zero fun mid _ ↦ ?_
    by_cases hpar : (((popSingle 2 N).1 0 : ℕ) + (mid.1 0 : ℕ)) % 2 = 1
    · rw [hpow_even M (popSingle 2 N) mid hpar, zero_mul]
    · rw [hparity mid (popSingle 2 N) (by omega), mul_zero]
  linarith

end Ergodicity

section StationaryAndWelfare

/-- Unique stationary mutation-selection probability distribution $\bar{p}$ on $\Delta^m_N$
for `2 ≤ m`, `1 ≤ N`, `0 < μ ≤ 1`. -/
noncomputable def stationaryDist {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β : ℝ) (f : PopulationState m N → Fin m → ℝ) :
    PopulationState m N → ℝ :=
  (isUnichain_evolTransitionMatrix hm hN hμ0 hμ1 β f).stationary

/-- `stationaryDist` is a finite probability distribution (`0 ≤ p n` and `∑ n, p n = 1`). -/
theorem stationaryDist_isProbDist {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β : ℝ) (f : PopulationState m N → Fin m → ℝ) :
    IsProbDist (stationaryDist hm hN hμ0 hμ1 β f) :=
  (isUnichain_evolTransitionMatrix hm hN hμ0 hμ1 β f).isProbDist_stationary

/-- `stationaryDist` is stationary for `evolTransitionMatrix`. -/
theorem stationaryDist_isStationary {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β : ℝ) (f : PopulationState m N → Fin m → ℝ) :
    IsStationaryMeasure (evolTransitionMatrix m N μ β f) (stationaryDist hm hN hμ0 hμ1 β f) :=
  (isUnichain_evolTransitionMatrix hm hN hμ0 hμ1 β f).isStationaryMeasure_stationary

/-- Any stationary probability distribution for `evolTransitionMatrix` coincides with
`stationaryDist`. -/
theorem stationaryDist_eq_of_isStationary {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (β : ℝ) (f : PopulationState m N → Fin m → ℝ)
    {p : PopulationState m N → ℝ} (hp_prob : IsProbDist p)
    (hp_stat : IsStationaryMeasure (evolTransitionMatrix m N μ β f) p) :
    p = stationaryDist hm hN hμ0 hμ1 β f :=
  (isUnichain_evolTransitionMatrix hm hN hμ0 hμ1 β f).eq_stationary hp_prob hp_stat

/-- Every population state has strictly positive stationary probability. -/
theorem stationaryDist_pos {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β : ℝ) (f : PopulationState m N → Fin m → ℝ) (n : PopulationState m N) :
    0 < stationaryDist hm hN hμ0 hμ1 β f n := by
  have _ : NeZero m := ⟨by omega⟩
  have hUnichain := isUnichain_evolTransitionMatrix hm hN hμ0 hμ1 β f
  have hIrr := isIrreducible_evolTransitionMatrix hm hN hμ0 hμ1 β f
  rw [stationaryDist, hUnichain.stationary_pos_iff_mem_uniqueClosedClass,
    hIrr.uniqueClosedClass_eq_univ]
  trivial

/-- Ergodic matrix-power convergence to `stationaryDist` for `0 < μ < 1`. -/
theorem tendsto_evolTransitionMatrix_pow {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (β : ℝ) (f : PopulationState m N → Fin m → ℝ)
    (n n' : PopulationState m N) :
    Tendsto (fun t : ℕ ↦ (evolTransitionMatrix m N μ β f ^ t) n n')
      atTop (𝓝 (stationaryDist hm hN hμ0 hμ1.le β f n')) :=
  (isUnichain_evolTransitionMatrix hm hN hμ0 hμ1.le β f).tendsto_pow_of_isAperiodic
    (isAperiodic_evolTransitionMatrix hm hN hμ0.le hμ1 β f) n n'

/-- Two fitness profiles with identical pairwise differences induce the exact same
`stationaryDist`. -/
theorem stationaryDist_congr_fitness_diff {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (β : ℝ) {f₁ f₂ : PopulationState m N → Fin m → ℝ}
    (hdiff : ∀ (n : PopulationState m N) (i j : Fin m),
      i ≠ j → 1 ≤ (n.1 i : ℕ) → 1 ≤ (n.1 j : ℕ) → f₁ n i - f₁ n j = f₂ n i - f₂ n j) :
    stationaryDist hm hN hμ0 hμ1 β f₁ = stationaryDist hm hN hμ0 hμ1 β f₂ := by
  apply stationaryDist_eq_of_isStationary hm hN hμ0 hμ1 β f₂
    (stationaryDist_isProbDist hm hN hμ0 hμ1 β f₁)
  rw [← evolTransitionMatrix_congr_fitness_diff m N μ β hdiff]
  exact stationaryDist_isStationary hm hN hμ0 hμ1 β f₁

/-- Long-term expected frequency $f_i = \sum_{\mathbf{n}} \frac{n_i \bar{p}_{\mathbf{n}}}{N}$
of strategy `i` (Equation (5)). -/
noncomputable def strategyFreq {m N : ℕ} (p : PopulationState m N → ℝ) (i : Fin m) : ℝ :=
  ∑ n : PopulationState m N, (((n.1 i : ℕ) : ℝ) * p n) / (N : ℝ)

/-- Definitional equality for `strategyFreq`. -/
theorem strategyFreq_def {m N : ℕ} (p : PopulationState m N → ℝ) (i : Fin m) :
    strategyFreq p i = ∑ n : PopulationState m N, (((n.1 i : ℕ) : ℝ) * p n) / (N : ℝ) := by
  rfl

/-- `strategyFreq p i` is nonnegative for any probability distribution `p`. -/
theorem strategyFreq_nonneg {m N : ℕ} {p : PopulationState m N → ℝ} (hp : IsProbDist p)
    (i : Fin m) : 0 ≤ strategyFreq p i :=
  Finset.sum_nonneg fun n _ ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp.nonneg n))
    (Nat.cast_nonneg _)

/-- `strategyFreq p i` is at most `1` for `1 ≤ N` and any probability distribution `p`. -/
theorem strategyFreq_le_one {m N : ℕ} (hN : 1 ≤ N) {p : PopulationState m N → ℝ}
    (hp : IsProbDist p) (i : Fin m) : strategyFreq p i ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [strategyFreq_def]
  calc ∑ n : PopulationState m N, (((n.1 i : ℕ) : ℝ) * p n) / (N : ℝ) ≤
        ∑ n : PopulationState m N, ((N : ℝ) * p n) / (N : ℝ) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          refine div_le_div_of_nonneg_right ?_ hNpos.le
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast popCount_le n i) (hp.nonneg n)
    _ = ∑ n : PopulationState m N, p n :=
          Finset.sum_congr rfl fun n _ ↦ mul_div_cancel_left₀ _ hNpos.ne'
    _ = 1 := hp.sum_eq_one

/-- Strategy frequencies across all `m` strategies sum to `1` when `1 ≤ N`. -/
theorem sum_strategyFreq_eq_one {m N : ℕ} (hN : 1 ≤ N) {p : PopulationState m N → ℝ}
    (hp : IsProbDist p) : ∑ i : Fin m, strategyFreq p i = 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  simp only [strategyFreq_def]
  rw [Finset.sum_comm]
  have hterm (n : PopulationState m N) :
      ∑ i : Fin m, (((n.1 i : ℕ) : ℝ) * p n) / (N : ℝ) = p n := by
    rw [← Finset.sum_div, ← Finset.sum_mul]
    have hsum : ∑ i : Fin m, ((n.1 i : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast n.2
    rw [hsum, mul_comm, mul_div_cancel_right₀ _ hNpos.ne']
  simp_rw [hterm]
  exact hp.sum_eq_one

/-- Permutation action of `σ : Equiv.Perm (Fin m)` on population states `PopulationState m N`. -/
def permuteState {m N : ℕ} (σ : Equiv.Perm (Fin m)) (n : PopulationState m N) :
    PopulationState m N :=
  Subtype.mk (fun i ↦ n.1 (σ.symm i))
    (by simpa [Equiv.sum_comp σ.symm (fun i ↦ (n.1 i : ℕ))] using n.2)

/-- Inverse permutation cancels `permuteState σ`. -/
lemma permuteState_symm {m N : ℕ} (σ : Equiv.Perm (Fin m)) (n : PopulationState m N) :
    permuteState σ.symm (permuteState σ n) = n := by
  apply Subtype.ext; ext i; simp [permuteState]

/-- Equivalence on `PopulationState m N` induced by permuting strategy labels via `σ`. -/
def permuteStateEquiv {m N : ℕ} (σ : Equiv.Perm (Fin m)) :
    PopulationState m N ≃ PopulationState m N where
  toFun := permuteState σ
  invFun := permuteState σ.symm
  left_inv := permuteState_symm σ
  right_inv := permuteState_symm σ.symm

/-- Evaluation of `permuteStateEquiv`. -/
@[simp]
lemma permuteStateEquiv_apply {m N : ℕ} (σ : Equiv.Perm (Fin m)) (n : PopulationState m N) :
    permuteStateEquiv σ n = permuteState σ n := by
  rfl

private lemma permuteState_popStep {m N : ℕ} (σ : Equiv.Perm (Fin m)) (n : PopulationState m N)
    (i j : Fin m) (hij : i ≠ j) (hi : 1 ≤ (n.1 i : ℕ)) :
    permuteState σ (popStep n i j hij hi) =
      popStep (permuteState σ n) (σ i) (σ j) (σ.injective.ne hij) (by simp [permuteState, hi]) := by
  apply Subtype.ext; ext k
  by_cases hki : k = σ i
  · subst hki; simp [permuteState]
  · by_cases hkj : k = σ j
    · subst hkj; simp [permuteState]
    · have h1 : σ.symm k ≠ i := fun h ↦ hki (by simp [← h])
      have h2 : σ.symm k ≠ j := fun h ↦ hkj (by simp [← h])
      simp [permuteState, hki, hkj, h1, h2]

/-- At neutral drift $\beta = 0$, `stationaryDist` is invariant under every permutation of the
strategy labels. -/
theorem stationaryDist_permute_zero_beta {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (f : PopulationState m N → Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) (n : PopulationState m N) :
    stationaryDist hm hN hμ0 hμ1 0 f (permuteState σ n) =
      stationaryDist hm hN hμ0 hμ1 0 f n := by
  let p := stationaryDist hm hN hμ0 hμ1 0 f
  let p' : PopulationState m N → ℝ := fun s ↦ p (permuteState σ s)
  have hp'_prob : IsProbDist p' := by
    refine ⟨fun s ↦ (stationaryDist_isProbDist hm hN hμ0 hμ1 0 f).nonneg _, ?_⟩
    exact (Equiv.sum_comp (permuteStateEquiv σ) p).trans
      (stationaryDist_isProbDist hm hN hμ0 hμ1 0 f).sum_eq_one
  have hmat_perm (a b : PopulationState m N) :
      evolTransitionMatrix m N μ 0 f (permuteState σ a) (permuteState σ b) =
        evolTransitionMatrix m N μ 0 f a b := by
    by_cases hab : a = b
    · subst hab
      simp only [evolTransitionMatrix_self]
      congr 1
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have herase : Finset.univ.erase (σ i) = (Finset.univ.erase i).map σ.toEmbedding := by
        ext k; simp
      rw [herase, Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [stepTransitionProb_def, permuteState]
    · by_cases hstep : ∃ (i j : Fin m) (hij : i ≠ j) (hi : 1 ≤ (a.1 i : ℕ)),
          b = popStep a i j hij hi
      · obtain ⟨i, j, hij, hi, rfl⟩ := hstep
        rw [permuteState_popStep, evolTransitionMatrix_popStep, evolTransitionMatrix_popStep]
        simp [stepTransitionProb_def, permuteState]
      · push Not at hstep
        have hab' : permuteState σ a ≠ permuteState σ b := fun h ↦
          hab ((permuteStateEquiv σ).injective h)
        rw [evolTransitionMatrix_eq_zero_of_not_step m N μ 0 f hab hstep,
          evolTransitionMatrix_eq_zero_of_not_step m N μ 0 f hab']
        intro i' j' hij' hi' heq'
        have hi : 1 ≤ (a.1 (σ.symm i') : ℕ) := by simpa [permuteState] using hi'
        have hij : σ.symm i' ≠ σ.symm j' := σ.symm.injective.ne hij'
        have hb_eq : b = popStep a (σ.symm i') (σ.symm j') hij hi := by
          apply (permuteStateEquiv σ).injective
          simp only [permuteStateEquiv_apply]
          rw [permuteState_popStep]
          simpa using heq'
        exact hstep (σ.symm i') (σ.symm j') hij hi hb_eq
  have hp'_stat : IsStationaryMeasure (evolTransitionMatrix m N μ 0 f) p' := by
    ext b
    simp only [Matrix.vecMul, dotProduct, p']
    have hsum : ∑ a : PopulationState m N,
        p (permuteState σ a) * evolTransitionMatrix m N μ 0 f a b =
        ∑ a : PopulationState m N,
          p (permuteState σ a) *
            evolTransitionMatrix m N μ 0 f (permuteState σ a) (permuteState σ b) :=
      Finset.sum_congr rfl fun a _ ↦ by rw [hmat_perm a b]
    rw [hsum]
    have hcomp := Equiv.sum_comp (permuteStateEquiv σ)
      (fun u ↦ p u * evolTransitionMatrix m N μ 0 f u (permuteState σ b))
    simp only [permuteStateEquiv_apply] at hcomp
    rw [hcomp]
    exact congrFun (stationaryDist_isStationary hm hN hμ0 hμ1 0 f) (permuteState σ b)
  exact congrFun (stationaryDist_eq_of_isStationary hm hN hμ0 hμ1 0 f hp'_prob hp'_stat) n

/-- **Neutral drift theorem ($\beta = 0$)**: every strategy has stationary frequency $1 / m$
independent of the payoff/fitness landscape `f` and mutation rate `μ ∈ (0, 1]`. -/
theorem strategyFreq_stationaryDist_zero_beta {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (f : PopulationState m N → Fin m → ℝ) (i : Fin m) :
    strategyFreq (stationaryDist hm hN hμ0 hμ1 0 f) i = 1 / (m : ℝ) := by
  have heq_pair (j : Fin m) :
      strategyFreq (stationaryDist hm hN hμ0 hμ1 0 f) j =
        strategyFreq (stationaryDist hm hN hμ0 hμ1 0 f) i := by
    let σ := Equiv.swap i j
    simp only [strategyFreq_def]
    rw [← Equiv.sum_comp (permuteStateEquiv σ)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [permuteStateEquiv_apply]
    rw [stationaryDist_permute_zero_beta hm hN hμ0 hμ1 f σ n]
    simp [permuteState, σ]
  have hsum := sum_strategyFreq_eq_one hN (stationaryDist_isProbDist hm hN hμ0 hμ1 0 f)
  simp_rw [heq_pair] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hmpos : (m : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  exact eq_div_of_mul_eq hmpos (by linarith)

/-- **Universal positive mutation floor**: for all `2 ≤ m`, `1 ≤ N`, `0 < μ ≤ 1`, and any
selection intensity `β` and fitness `f`, every strategy `i` occurs with stationary frequency at
least $\mu / (N (\mu + m - 1)) > 0$. -/
theorem strategyFreq_stationaryDist_ge_floor {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (β : ℝ) (f : PopulationState m N → Fin m → ℝ) (i : Fin m) :
    μ / ((N : ℝ) * (μ + (m : ℝ) - 1)) ≤ strategyFreq (stationaryDist hm hN hμ0 hμ1 β f) i := by
  let p := stationaryDist hm hN hμ0 hμ1 β f
  have hp_prob := stationaryDist_isProbDist hm hN hμ0 hμ1 β f
  have hp_stat := stationaryDist_isStationary hm hN hμ0 hμ1 β f
  have hStoch := isStochasticMatrix_evolTransitionMatrix hm hN hμ0.le hμ1 β f
  let S0 : Finset (PopulationState m N) := Finset.univ.filter fun n ↦ (n.1 i : ℕ) = 0
  let S1 : Finset (PopulationState m N) := Finset.univ.filter fun n ↦ 1 ≤ (n.1 i : ℕ)
  have hunion : S0 ∪ S1 = Finset.univ := by
    ext u
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ Nat.eq_zero_or_pos (u.1 i : ℕ)⟩
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_filter]
    intro u _ h0 h1
    omega
  have hpart : ∑ n ∈ S0, p n + ∑ n ∈ S1, p n = 1 := by
    rw [← Finset.sum_union hdisj, hunion]
    exact hp_prob.sum_eq_one
  have hflux : ∑ n ∈ S0, ∑ n' ∈ S1, p n * evolTransitionMatrix m N μ β f n n' =
      ∑ n' ∈ S1, ∑ n ∈ S0, p n' * evolTransitionMatrix m N μ β f n' n := by
    have htot : ∑ n ∈ S1, p n =
        ∑ n ∈ S1, ∑ n' : PopulationState m N, p n * evolTransitionMatrix m N μ β f n n' := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.mul_sum, hStoch.row_sum n, mul_one]
    have hstat_S1 : ∑ n' ∈ S1, p n' =
        ∑ n' ∈ S1, ∑ n : PopulationState m N, p n * evolTransitionMatrix m N μ β f n n' :=
      Finset.sum_congr rfl fun n' _ ↦ (congrFun hp_stat n').symm
    have hsplit_left :
        ∑ n ∈ S1, ∑ n' : PopulationState m N, p n * evolTransitionMatrix m N μ β f n n' =
          ∑ n ∈ S1, ∑ n' ∈ S0, p n * evolTransitionMatrix m N μ β f n n' +
            ∑ n ∈ S1, ∑ n' ∈ S1, p n * evolTransitionMatrix m N μ β f n n' := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.sum_union hdisj, hunion]
    have hsplit_right :
        ∑ n' ∈ S1, ∑ n : PopulationState m N, p n * evolTransitionMatrix m N μ β f n n' =
          ∑ n' ∈ S1, ∑ n ∈ S0, p n * evolTransitionMatrix m N μ β f n n' +
            ∑ n' ∈ S1, ∑ n ∈ S1, p n * evolTransitionMatrix m N μ β f n n' := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n' _ ↦ ?_
      rw [← Finset.sum_union hdisj, hunion]
    rw [htot] at hstat_S1
    rw [hsplit_left, hsplit_right, Finset.sum_comm (s := S1) (t := S1)] at hstat_S1
    linarith [Finset.sum_comm (s := S0) (t := S1)
      (f := fun n n' ↦ p n * evolTransitionMatrix m N μ β f n n')]
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hin_lower : (μ / ((m : ℝ) - 1)) * ∑ n ∈ S0, p n ≤
      ∑ n ∈ S0, ∑ n' ∈ S1, p n * evolTransitionMatrix m N μ β f n n' := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn0 : (n.1 i : ℕ) = 0 := (Finset.mem_filter.mp hn).2
    rw [mul_comm, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hp_prob.nonneg n)
    let K := (Finset.univ.erase i).filter fun k ↦ 1 ≤ (n.1 k : ℕ)
    have hsumK :
        ∑ k ∈ K, (((n.1 k : ℕ) : ℝ) / (N : ℝ)) * (μ / ((m : ℝ) - 1)) = μ / ((m : ℝ) - 1) := by
      rw [← Finset.sum_mul, ← Finset.sum_div]
      have htotK : ∑ k ∈ K, ((n.1 k : ℕ) : ℝ) = (N : ℝ) := by
        have h1 : ∑ k ∈ K, ((n.1 k : ℕ) : ℝ) =
            ∑ k ∈ Finset.univ.erase i, ((n.1 k : ℕ) : ℝ) := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hknot ↦ ?_
          have hk0 : (n.1 k : ℕ) = 0 := by
            simp only [K, Finset.mem_filter, hk, true_and, not_le] at hknot
            exact Nat.lt_one_iff.mp hknot
          simp [hk0]
        have hsumN : ∑ k : Fin m, ((n.1 k : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast n.2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hn0, Nat.cast_zero, zero_add] at hsumN
        linarith
      rw [htotK, div_self hNpos.ne', one_mul]
    rw [← hsumK]
    let φ : Fin m → PopulationState m N := fun k ↦
      if hk : k ∈ K then
        popStep n k i (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
          (Finset.mem_filter.mp hk).2
      else n
    have hinj : Set.InjOn φ K := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 : k₁ ∈ K := hk₁
      have h2 : k₂ ∈ K := hk₂
      dsimp only [φ] at heq
      simp only [h1, h2, ↓reduceDIte] at heq
      exact (popStep_pair_unique heq).1
    have hsub : K.image φ ⊆ S1 := by
      rw [Finset.image_subset_iff]
      intro k hk
      have hk' : k ∈ K := hk
      dsimp only [φ]
      simp only [hk', ↓reduceDIte]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    calc ∑ k ∈ K, (((n.1 k : ℕ) : ℝ) / (N : ℝ)) * (μ / ((m : ℝ) - 1)) ≤
          ∑ k ∈ K, evolTransitionMatrix m N μ β f n (φ k) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk' : k ∈ K := hk
            dsimp only [φ]
            simp only [hk', ↓reduceDIte]
            rw [evolTransitionMatrix_popStep, stepTransitionProb_def]
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) hNpos.le)
            have himit :
                0 ≤ (1 - μ) * (((n.1 i : ℕ) : ℝ) / (N : ℝ)) * fermiProb β (f n k) (f n i) :=
              mul_nonneg (mul_nonneg (sub_nonneg.mpr hμ1) (div_nonneg (Nat.cast_nonneg _) hNpos.le))
                (fermiProb_nonneg β _ _)
            linarith
      _ = ∑ n' ∈ K.image φ, evolTransitionMatrix m N μ β f n n' :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑ n' ∈ S1, evolTransitionMatrix m N μ β f n n' :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hStoch.nonneg n _
  have hout_upper : ∑ n' ∈ S1, ∑ n ∈ S0, p n' * evolTransitionMatrix m N μ β f n' n ≤
      ∑ n' ∈ S1, p n' := by
    refine Finset.sum_le_sum fun n' _ ↦ ?_
    rw [← Finset.mul_sum]
    calc p n' * ∑ n ∈ S0, evolTransitionMatrix m N μ β f n' n ≤
          p n' * ∑ n : PopulationState m N, evolTransitionMatrix m N μ β f n' n :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ hStoch.nonneg n' _) (hp_prob.nonneg n')
      _ = p n' := by rw [hStoch.row_sum n', mul_one]
  have hS1_bound : μ / (μ + (m : ℝ) - 1) ≤ ∑ n' ∈ S1, p n' := by
    have h1 : (μ / ((m : ℝ) - 1)) * (1 - ∑ n' ∈ S1, p n') ≤ ∑ n' ∈ S1, p n' := by
      have hS0 : ∑ n ∈ S0, p n = 1 - ∑ n' ∈ S1, p n' := by linarith
      rw [← hS0]
      linarith
    have hdenom : 0 < μ + (m : ℝ) - 1 := by linarith
    have h2 : μ * (1 - ∑ n' ∈ S1, p n') ≤ (∑ n' ∈ S1, p n') * ((m : ℝ) - 1) := by
      calc μ * (1 - ∑ n' ∈ S1, p n') =
            (μ / ((m : ℝ) - 1)) * (1 - ∑ n' ∈ S1, p n') * ((m : ℝ) - 1) := by
              field_simp [hm1.ne']
        _ ≤ (∑ n' ∈ S1, p n') * ((m : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right h1 hm1.le
    rw [div_le_iff₀ hdenom]
    linarith
  have hfreq_S1 : (∑ n' ∈ S1, p n') / (N : ℝ) ≤ strategyFreq p i := by
    rw [strategyFreq_def, Finset.sum_div]
    calc ∑ n' ∈ S1, p n' / (N : ℝ) ≤ ∑ n' ∈ S1, (((n'.1 i : ℕ) : ℝ) * p n') / (N : ℝ) := by
          refine Finset.sum_le_sum fun n' hn' ↦ ?_
          have h1 : (1 : ℝ) ≤ ((n'.1 i : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hn').2
          refine div_le_div_of_nonneg_right ?_ hNpos.le
          nlinarith [hp_prob.nonneg n']
      _ ≤ ∑ n' : PopulationState m N, (((n'.1 i : ℕ) : ℝ) * p n') / (N : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
            div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp_prob.nonneg _)) hNpos.le
  calc μ / ((N : ℝ) * (μ + (m : ℝ) - 1)) = (μ / (μ + (m : ℝ) - 1)) / (N : ℝ) := by
        rw [div_div, mul_comm]
    _ ≤ (∑ n' ∈ S1, p n') / (N : ℝ) := div_le_div_of_nonneg_right hS1_bound hNpos.le
    _ ≤ strategyFreq p i := hfreq_S1

/-- Expected per-capita population payoff (social welfare) $SW = \sum_{\mathbf{n}}
\frac{SW(\mathbf{n})\,\bar{p}_{\mathbf{n}}}{N}$ (Equation (6)). -/
noncomputable def socialWelfare {m N : ℕ} (sw : PopulationState m N → ℝ)
    (p : PopulationState m N → ℝ) : ℝ :=
  ∑ n : PopulationState m N, (sw n * p n) / (N : ℝ)

/-- Definitional equality for `socialWelfare`. -/
theorem socialWelfare_def {m N : ℕ} (sw : PopulationState m N → ℝ) (p : PopulationState m N → ℝ) :
    socialWelfare sw p = ∑ n : PopulationState m N, (sw n * p n) / (N : ℝ) := by
  rfl

/-- Total institutional incentive budget $\theta_{\mathbf{n}} = \sum_{i=1}^m n_i \theta_i$ spent
at population state $\mathbf{n}$ under per-capita policy $\theta$ (Section 2.3). -/
noncomputable def stateInstBudget {m N : ℕ} (θ : Fin m → ℝ) (n : PopulationState m N) : ℝ :=
  ∑ i : Fin m, ((n.1 i : ℕ) : ℝ) * θ i

/-- Definitional equality for `stateInstBudget`. -/
theorem stateInstBudget_def {m N : ℕ} (θ : Fin m → ℝ) (n : PopulationState m N) :
    stateInstBudget θ n = ∑ i : Fin m, ((n.1 i : ℕ) : ℝ) * θ i := by
  rfl

/-- Expected total institutional cost per evolutionary step
$E(\Theta) = \sum_{\mathbf{n}} \theta_{\mathbf{n}} \bar{p}_{\mathbf{n}}$ (Equation (7)). -/
noncomputable def expectedInstCost {m N : ℕ} (θ : Fin m → ℝ) (p : PopulationState m N → ℝ) : ℝ :=
  ∑ n : PopulationState m N, stateInstBudget θ n * p n

/-- Definitional equality for `expectedInstCost`. -/
theorem expectedInstCost_def {m N : ℕ} (θ : Fin m → ℝ) (p : PopulationState m N → ℝ) :
    expectedInstCost θ p = ∑ n : PopulationState m N, stateInstBudget θ n * p n := by
  rfl

/-- Literal Section 2.3 expression $SW(\Theta) - E(\Theta)$ subtracting total unnormalized
institutional cost from per-capita population welfare. -/
noncomputable def unnormalizedNetWelfare {m N : ℕ} (sw : PopulationState m N → ℝ)
    (θ : Fin m → ℝ) (p : PopulationState m N → ℝ) : ℝ :=
  socialWelfare sw p - expectedInstCost θ p

/-- Dimensionally consistent per-capita net social welfare $SW(\Theta) - E(\Theta) / N$. -/
noncomputable def netSocialWelfare {m N : ℕ} (sw : PopulationState m N → ℝ) (θ : Fin m → ℝ)
    (p : PopulationState m N → ℝ) : ℝ :=
  socialWelfare sw p - expectedInstCost θ p / (N : ℝ)

/-- Definitional equality for `netSocialWelfare`. -/
theorem netSocialWelfare_def {m N : ℕ} (sw : PopulationState m N → ℝ) (θ : Fin m → ℝ)
    (p : PopulationState m N → ℝ) :
    netSocialWelfare sw θ p = socialWelfare sw p - expectedInstCost θ p / (N : ℝ) := by
  rfl

/-- Per-capita net social welfare equals the stationary average of
$(SW(\mathbf{n}) - \theta_{\mathbf{n}}) / N$. -/
theorem netSocialWelfare_eq_sum {m N : ℕ} (sw : PopulationState m N → ℝ) (θ : Fin m → ℝ)
    (p : PopulationState m N → ℝ) :
    netSocialWelfare sw θ p =
      ∑ n : PopulationState m N, ((sw n - stateInstBudget θ n) * p n) / (N : ℝ) := by
  simp only [netSocialWelfare, socialWelfare_def, expectedInstCost_def, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ by ring

/-- Exact difference between `unnormalizedNetWelfare` and `netSocialWelfare`. -/
theorem unnormalizedNetWelfare_sub_netSocialWelfare {m N : ℕ} (sw : PopulationState m N → ℝ)
    (θ : Fin m → ℝ) (p : PopulationState m N → ℝ) :
    unnormalizedNetWelfare sw θ p - netSocialWelfare sw θ p =
      (1 / (N : ℝ) - 1) * expectedInstCost θ p := by
  simp only [unnormalizedNetWelfare, netSocialWelfare]
  ring

end StationaryAndWelfare

end Papers.arxiv_2408_05373

end
