module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Jesús Lopez-Herrero, Diana Taipe,
   "Disease Incidence in a Stochastic SVIRS Model with Waning Immunity", arXiv:2410.14883 (v3),
   https://arxiv.org/abs/2410.14883. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.Unichain
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.MarkovProcess.UnichainErgodicity
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2410_14883.Model

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Long-Term Behavior and Stationary Distribution of the Stochastic SVIRS Model

Formalization of the long-term behavior and equilibrium analysis of the compartmental SVIRS
continuous-time Markov chain (CTMC) on `SVIRSState N`, following María Jesús Lopez-Herrero and
Diana Taipe, *Disease Incidence in a Stochastic SVIRS Model with Waning Immunity*
(`arXiv:2410.14883v3`).

## Main declarations

* `Papers.«arxiv-2410.14883».stationarySusceptibleProb`,
  `Papers.«arxiv-2410.14883».stationarySusceptibleProb_eq_ratio`,
  `Papers.«arxiv-2410.14883».sum_stationarySusceptibleProb`: binomial stationary law
  `Binomial(N, θ / (θ + ρ))` for the susceptible count on the pathogen-free absorbing set,
  together with its ratio form in terms of `ρ / θ`.
* `Papers.«arxiv-2410.14883».stationaryDist`,
  `Papers.«arxiv-2410.14883».stationaryDist_apply_absorbingStateOfSusceptible`,
  `Papers.«arxiv-2410.14883».stationaryDist_eq_zero_of_not_mem_absorbingSet`,
  `Papers.«arxiv-2410.14883».stationaryDist_pos_of_mem_absorbingSet`,
  `Papers.«arxiv-2410.14883».sum_stationaryDist`,
  `Papers.«arxiv-2410.14883».isProbDist_stationaryDist`: full stationary probability distribution
  `π` on `SVIRSState N` supported on `absorbingSet N`.
* `Papers.«arxiv-2410.14883».detailedBalance_stationaryDist`,
  `Papers.«arxiv-2410.14883».stationaryDist_vecMul_svirsGenerator`: time-reversibility (detailed
  balance) and global balance `π ᵥ* svirsGenerator N rates = 0`.
* `Papers.«arxiv-2410.14883».isUnichain_uniformizedChain_svirsGenerator`,
  `Papers.«arxiv-2410.14883».uniqueClosedClass_uniformizedChain_svirsGenerator`,
  `Papers.«arxiv-2410.14883».existsUnique_stationaryDist_svirsGenerator`,
  `Papers.«arxiv-2410.14883».eq_stationaryDist_of_vecMul_eq_zero`: unichain property of the
  uniformized chain with unique closed communicating class `absorbingSet N`, and uniqueness of the
  stationary probability distribution.
* `Papers.«arxiv-2410.14883».tendsto_tvDistVec_exp_smul_svirsGenerator`,
  `Papers.«arxiv-2410.14883».tendsto_exp_smul_svirsGenerator_apply`,
  `Papers.«arxiv-2410.14883».tendsto_ctmc_stateProb_svirsGenerator`,
  `Papers.«arxiv-2410.14883».tendsto_ctmc_absorbingSet_prob`,
  `Papers.«arxiv-2410.14883».tendsto_ctmc_susceptible_marginal`: continuous-time convergence of the
  CTMC semigroup `NormedSpace.exp (t • svirsGenerator N rates)` to `stationaryDist N rates` in
  total variation, entrywise state probabilities, certain absorption into `absorbingSet N`, and
  susceptible marginals.
* `Papers.«arxiv-2410.14883».benchmark_stationary_witness`: concrete non-vacuity verification on
  `benchmarkRates` at `N = 100` and exact rational values at `N = 2`.

## Source correspondence

* `Eurocast24LH_DT.tex` (`arXiv:2410.14883v3`), Section 2.1
  ("Long term behavior", `\label{s2.1}`):
  - Stationary binomial distribution `p_s` for `0 ≤ s ≤ N` (`stationarySusceptibleProb`,
    `stationarySusceptibleProb_eq_ratio`, `sum_stationarySusceptibleProb`).
  - Limiting state probabilities `lim_{t → ∞} P{I(t) = i, S(t) = s, V(t) = v}`
    (`stationaryDist`, `stationaryDist_eq_ite_v`, `isProbDist_stationaryDist`,
    `detailedBalance_stationaryDist`, `stationaryDist_vecMul_svirsGenerator`,
    `isUnichain_uniformizedChain_svirsGenerator`, `existsUnique_stationaryDist_svirsGenerator`,
    `tendsto_tvDistVec_exp_smul_svirsGenerator`, `tendsto_exp_smul_svirsGenerator_apply`,
    `tendsto_ctmc_stateProb_svirsGenerator`, `tendsto_ctmc_absorbingSet_prob`,
    `tendsto_ctmc_susceptible_marginal`).
-/

@[expose] public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2410_14883

/-! ### 1. Stationary Binomial Distribution on the Absorbing Set -/

/-- Stationary probability `p_s` of finding `s` susceptible and `N - s` vaccinated individuals
in the pathogen-free absorbing regime: `Binomial(N, θ / (θ + ρ))`. -/
noncomputable def stationarySusceptibleProb (N : ℕ) (rates : SVIRSRates) (s : ℕ) : ℝ :=
  (Nat.choose N s : ℝ) * (rates.θ / (rates.θ + rates.ρ)) ^ s *
    (rates.ρ / (rates.θ + rates.ρ)) ^ (N - s)

/-- Definitional expansion of `stationarySusceptibleProb`. -/
theorem stationarySusceptibleProb_def (N : ℕ) (rates : SVIRSRates) (s : ℕ) :
    stationarySusceptibleProb N rates s =
      (Nat.choose N s : ℝ) * (rates.θ / (rates.θ + rates.ρ)) ^ s *
        (rates.ρ / (rates.θ + rates.ρ)) ^ (N - s) := rfl

/-- Ratio parameterization of `stationarySusceptibleProb` in terms of `ρ / θ`. -/
theorem stationarySusceptibleProb_eq_ratio (N : ℕ) (rates : SVIRSRates) (s : ℕ) :
    stationarySusceptibleProb N rates s =
      (Nat.choose N s : ℝ) * (1 / (1 + rates.ρ / rates.θ)) ^ s *
        ((rates.ρ / rates.θ) / (1 + rates.ρ / rates.θ)) ^ (N - s) := by
  have hθ : rates.θ ≠ 0 := rates.θ_pos.ne'
  have hsum : rates.θ + rates.ρ ≠ 0 := (add_pos rates.θ_pos rates.ρ_pos).ne'
  have h1 : rates.θ / (rates.θ + rates.ρ) = 1 / (1 + rates.ρ / rates.θ) := by field_simp
  have h2 : rates.ρ / (rates.θ + rates.ρ) = (rates.ρ / rates.θ) / (1 + rates.ρ / rates.θ) := by
    field_simp
  rw [stationarySusceptibleProb_def, h1, h2]

/-- Nonnegativity of `stationarySusceptibleProb N rates s`. -/
theorem stationarySusceptibleProb_nonneg (N : ℕ) (rates : SVIRSRates) (s : ℕ) :
    0 ≤ stationarySusceptibleProb N rates s := by
  rw [stationarySusceptibleProb_def]
  have hsum : 0 ≤ rates.θ + rates.ρ := add_nonneg rates.θ_nonneg rates.ρ_nonneg
  exact mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg rates.θ_nonneg hsum) s))
    (pow_nonneg (div_nonneg rates.ρ_nonneg hsum) (N - s))

/-- Strict positivity of `stationarySusceptibleProb N rates s` for `s ≤ N`. -/
theorem stationarySusceptibleProb_pos {N : ℕ} (rates : SVIRSRates) {s : ℕ} (hs : s ≤ N) :
    0 < stationarySusceptibleProb N rates s := by
  rw [stationarySusceptibleProb_def]
  have hsum : 0 < rates.θ + rates.ρ := add_pos rates.θ_pos rates.ρ_pos
  exact mul_pos
    (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hs))
      (pow_pos (div_pos rates.θ_pos hsum) s))
    (pow_pos (div_pos rates.ρ_pos hsum) (N - s))

/-- Total mass of the stationary binomial susceptible distribution over `0 ≤ s ≤ N` is `1`. -/
theorem sum_stationarySusceptibleProb (N : ℕ) (rates : SVIRSRates) :
    ∑ s ∈ Finset.range (N + 1), stationarySusceptibleProb N rates s = 1 := by
  have hsum_ne : rates.θ + rates.ρ ≠ 0 := (add_pos rates.θ_pos rates.ρ_pos).ne'
  have hpq : rates.θ / (rates.θ + rates.ρ) + rates.ρ / (rates.θ + rates.ρ) = 1 := by
    rw [← add_div, div_self hsum_ne]
  have hbin := add_pow (rates.θ / (rates.θ + rates.ρ)) (rates.ρ / (rates.θ + rates.ρ)) N
  rw [hpq, one_pow] at hbin
  have hsum_eq : ∑ s ∈ Finset.range (N + 1), stationarySusceptibleProb N rates s =
      ∑ s ∈ Finset.range (N + 1),
        (rates.θ / (rates.θ + rates.ρ)) ^ s *
          (rates.ρ / (rates.θ + rates.ρ)) ^ (N - s) * (Nat.choose N s : ℝ) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [stationarySusceptibleProb_def]
    ring
  rw [hsum_eq, ← hbin]

/-- Sum of `stationarySusceptibleProb N rates s.1` over `s : Fin (N + 1)` equals `1`. -/
theorem sum_fin_stationarySusceptibleProb (N : ℕ) (rates : SVIRSRates) :
    ∑ s : Fin (N + 1), stationarySusceptibleProb N rates s.1 = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun s ↦ stationarySusceptibleProb N rates s),
    sum_stationarySusceptibleProb]

/-- Stationary probability distribution on `SVIRSState N`: supported on the pathogen-free
absorbing set `{(0, s, N - s) : 0 ≤ s ≤ N}` with binomial weights `stationarySusceptibleProb`. -/
noncomputable def stationaryDist (N : ℕ) (rates : SVIRSRates) (x : SVIRSState N) : ℝ :=
  if x.i = 0 ∧ x.s + x.v = N then stationarySusceptibleProb N rates x.s else 0

/-- Definitional expansion of `stationaryDist`. -/
theorem stationaryDist_def (N : ℕ) (rates : SVIRSRates) (x : SVIRSState N) :
    stationaryDist N rates x =
      if x.i = 0 ∧ x.s + x.v = N then stationarySusceptibleProb N rates x.s else 0 := rfl

/-- Evaluation of `stationaryDist` on any state in `absorbingSet N`. -/
theorem stationaryDist_of_mem_absorbingSet (N : ℕ) (rates : SVIRSRates) {x : SVIRSState N}
    (hx : x ∈ absorbingSet N) :
    stationaryDist N rates x = stationarySusceptibleProb N rates x.s := by
  rw [stationaryDist_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ((mem_absorbingSet_iff x).mp hx))

/-- Evaluation of `stationaryDist` at the canonical absorbing state `(0, s, N - s)`. -/
@[simp, grind =]
theorem stationaryDist_apply_absorbingStateOfSusceptible (N : ℕ) (rates : SVIRSRates)
    (s : Fin (N + 1)) :
    stationaryDist N rates (absorbingStateOfSusceptible N s) =
      stationarySusceptibleProb N rates s.1 := by
  rw [stationaryDist_of_mem_absorbingSet N rates (absorbingStateOfSusceptible_mem N s),
    absorbingStateOfSusceptible_s]

/-- `stationaryDist` vanishes outside `absorbingSet N`. -/
theorem stationaryDist_eq_zero_of_not_mem_absorbingSet (N : ℕ) (rates : SVIRSRates)
    {x : SVIRSState N} (hx : x ∉ absorbingSet N) :
    stationaryDist N rates x = 0 := by
  rw [stationaryDist_def]
  split_ifs with h
  · exact False.elim (hx ((mem_absorbingSet_iff x).mpr h))
  · rfl

/-- Explicit Kronecker-delta formula `δ_{i,0} δ_{v, N - s} binom(N, s) p^s q^v` for
`stationaryDist`. -/
theorem stationaryDist_eq_ite_v (N : ℕ) (rates : SVIRSRates) (x : SVIRSState N) :
    stationaryDist N rates x =
      if x.i = 0 ∧ x.v = N - x.s then
        (Nat.choose N x.s : ℝ) * (rates.θ / (rates.θ + rates.ρ)) ^ x.s *
          (rates.ρ / (rates.θ + rates.ρ)) ^ x.v
      else 0 := by
  rw [stationaryDist_def]
  have hle := x.sum_le
  split_ifs with h1 h2 h2
  · rw [stationarySusceptibleProb_def, show N - x.s = x.v by omega]
  · exact False.elim (h2 ⟨h1.1, by omega⟩)
  · exact False.elim (h1 ⟨h2.1, by omega⟩)
  · rfl

/-- Nonnegativity of `stationaryDist N rates x` at every state `x : SVIRSState N`. -/
theorem stationaryDist_nonneg (N : ℕ) (rates : SVIRSRates) (x : SVIRSState N) :
    0 ≤ stationaryDist N rates x := by
  rw [stationaryDist_def]
  split_ifs
  · exact stationarySusceptibleProb_nonneg N rates x.s
  · exact le_rfl

/-- Strict positivity of `stationaryDist N rates x` on every state `x ∈ absorbingSet N`. -/
theorem stationaryDist_pos_of_mem_absorbingSet (N : ℕ) (rates : SVIRSRates)
    {x : SVIRSState N} (hx : x ∈ absorbingSet N) :
    0 < stationaryDist N rates x := by
  rw [stationaryDist_of_mem_absorbingSet N rates hx]
  exact stationarySusceptibleProb_pos rates x.s_le

/-- Characterization of the support of `stationaryDist`: positive iff `x ∈ absorbingSet N`. -/
theorem stationaryDist_pos_iff_mem_absorbingSet (N : ℕ) (rates : SVIRSRates)
    (x : SVIRSState N) :
    0 < stationaryDist N rates x ↔ x ∈ absorbingSet N := by
  refine ⟨fun hpos ↦ ?_, stationaryDist_pos_of_mem_absorbingSet N rates⟩
  by_contra hx
  linarith [stationaryDist_eq_zero_of_not_mem_absorbingSet N rates hx]

/-- Characterization of zero entries of `stationaryDist`: zero iff `x ∉ absorbingSet N`. -/
theorem stationaryDist_eq_zero_iff_not_mem_absorbingSet (N : ℕ) (rates : SVIRSRates)
    (x : SVIRSState N) :
    stationaryDist N rates x = 0 ↔ x ∉ absorbingSet N := by
  refine ⟨fun hz hx ↦ ?_, stationaryDist_eq_zero_of_not_mem_absorbingSet N rates⟩
  linarith [stationaryDist_pos_of_mem_absorbingSet N rates hx]

/-- Total mass of `stationaryDist N rates` over `SVIRSState N` equals `1`. -/
theorem sum_stationaryDist (N : ℕ) (rates : SVIRSRates) :
    ∑ x : SVIRSState N, stationaryDist N rates x = 1 := by
  have hsplit := (Fintype.sum_subtype_add_sum_subtype
    (· ∈ absorbingSet N) (stationaryDist N rates)).symm
  have htrans : (∑ x : {x : SVIRSState N // x ∉ absorbingSet N},
      stationaryDist N rates x.1) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ stationaryDist_eq_zero_of_not_mem_absorbingSet N rates x.2
  have habs : (∑ x : absorbingSet N, stationaryDist N rates x.1) =
      ∑ s : Fin (N + 1), stationarySusceptibleProb N rates s.1 :=
    (Fintype.sum_equiv (absorbingSetEquivFin N)
      (fun s ↦ stationarySusceptibleProb N rates s.1)
      (fun x ↦ stationaryDist N rates x.1)
      (fun s ↦ (stationaryDist_apply_absorbingStateOfSusceptible N rates s).symm)).symm
  rw [hsplit, htrans, add_zero, habs, sum_fin_stationarySusceptibleProb]

/-- `stationaryDist N rates` is a valid probability distribution on `SVIRSState N`. -/
theorem isProbDist_stationaryDist (N : ℕ) (rates : SVIRSRates) :
    ProbabilityTheory.IsProbDist (stationaryDist N rates) :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨stationaryDist_nonneg N rates, sum_stationaryDist N rates⟩

/-! ### 2. Detailed Balance and Global Balance -/

private lemma detailedBalance_absorbing_succ {N : ℕ} (rates : SVIRSRates)
    {s : ℕ} (hs : s + 1 ≤ N) :
    stationarySusceptibleProb N rates s * (rates.θ * ((N - s : ℕ) : ℝ)) =
      stationarySusceptibleProb N rates (s + 1) * (rates.ρ * ((s + 1 : ℕ) : ℝ)) := by
  have hchoose : ((Nat.choose N (s + 1) * (s + 1) : ℕ) : ℝ) =
      ((Nat.choose N s * (N - s) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq N s
  have hsub : N - s = (N - (s + 1)) + 1 := by omega
  rw [hsub] at hchoose
  simp only [stationarySusceptibleProb_def, hsub, pow_succ]
  push_cast at hchoose ⊢
  calc
    (Nat.choose N s : ℝ) * (rates.θ / (rates.θ + rates.ρ)) ^ s *
        ((rates.ρ / (rates.θ + rates.ρ)) ^ (N - (s + 1)) * (rates.ρ / (rates.θ + rates.ρ))) *
        (rates.θ * ((N - (s + 1) : ℕ) + 1))
      = ((Nat.choose N s : ℝ) * ((N - (s + 1) : ℕ) + 1)) *
          (rates.θ / (rates.θ + rates.ρ)) ^ s * (rates.ρ / (rates.θ + rates.ρ)) ^ (N - (s + 1)) *
          ((rates.ρ / (rates.θ + rates.ρ)) * rates.θ) := by ring
    _ = ((Nat.choose N (s + 1) : ℝ) * ((s : ℝ) + 1)) *
          (rates.θ / (rates.θ + rates.ρ)) ^ s * (rates.ρ / (rates.θ + rates.ρ)) ^ (N - (s + 1)) *
          ((rates.θ / (rates.θ + rates.ρ)) * rates.ρ) := by rw [← hchoose]; ring
    _ = (Nat.choose N (s + 1) : ℝ) *
          ((rates.θ / (rates.θ + rates.ρ)) ^ s * (rates.θ / (rates.θ + rates.ρ))) *
          (rates.ρ / (rates.θ + rates.ρ)) ^ (N - (s + 1)) * (rates.ρ * ((s : ℝ) + 1)) := by ring

private lemma svirsRate_eq_zero_absorbing_of_ne_succ {N : ℕ} (rates : SVIRSRates)
    {x y : SVIRSState N} (hx : x ∈ absorbingSet N) (hy : y ∈ absorbingSet N)
    (hxy : x ≠ y) (h1 : y.s ≠ x.s + 1) (h2 : x.s ≠ y.s + 1) :
    svirsRate rates x y = 0 := by
  rw [mem_absorbingSet_iff] at hx hy
  refine svirsRate_eq_zero_of_forall_eventTarget_ne rates hxy fun e he ↦ ?_
  cases e <;> simp only [eventTarget_a1_eq_some_iff, eventTarget_a2_eq_some_iff,
    eventTarget_a3_eq_some_iff, eventTarget_a4_eq_some_iff,
    eventTarget_a5_eq_some_iff, eventTarget_a6_eq_some_iff] at he <;> omega

/-- Detailed balance (time-reversibility) of `stationaryDist N rates` with respect to
`svirsGenerator N rates`. -/
theorem detailedBalance_stationaryDist (N : ℕ) (rates : SVIRSRates) (x y : SVIRSState N) :
    stationaryDist N rates x * svirsGenerator N rates x y =
      stationaryDist N rates y * svirsGenerator N rates y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  by_cases hx : x ∈ absorbingSet N
  · by_cases hy : y ∈ absorbingSet N
    · rw [stationaryDist_of_mem_absorbingSet N rates hx,
        stationaryDist_of_mem_absorbingSet N rates hy,
        svirsGenerator_apply, svirsGenerator_apply]
      have hx' := (mem_absorbingSet_iff x).mp hx
      have hy' := (mem_absorbingSet_iff y).mp hy
      by_cases hsucc1 : y.s = x.s + 1
      · have hxy_rate : svirsRate rates x y = rates.θ * x.v :=
          svirsRate_a5 rates (by omega) hsucc1 (by omega)
        have hyx_rate : svirsRate rates y x = rates.ρ * y.s :=
          svirsRate_a4 rates (by omega) hsucc1.symm (by omega)
        rw [hxy_rate, hyx_rate, hsucc1,
          show (x.v : ℝ) = ((N - x.s : ℕ) : ℝ) by rw [show x.v = N - x.s by omega]]
        exact detailedBalance_absorbing_succ rates (by omega)
      · by_cases hsucc2 : x.s = y.s + 1
        · have hxy_rate : svirsRate rates x y = rates.ρ * x.s :=
            svirsRate_a4 rates (by omega) hsucc2.symm (by omega)
          have hyx_rate : svirsRate rates y x = rates.θ * y.v :=
            svirsRate_a5 rates (by omega) hsucc2 (by omega)
          rw [hxy_rate, hyx_rate, hsucc2,
            show (y.v : ℝ) = ((N - y.s : ℕ) : ℝ) by rw [show y.v = N - y.s by omega]]
          exact (detailedBalance_absorbing_succ rates (by omega)).symm
        · rw [svirsRate_eq_zero_absorbing_of_ne_succ rates hx hy hxy hsucc1 hsucc2,
            svirsRate_eq_zero_absorbing_of_ne_succ rates hy hx (Ne.symm hxy) hsucc2 hsucc1,
            mul_zero, mul_zero]
    · rw [stationaryDist_eq_zero_of_not_mem_absorbingSet N rates hy, zero_mul,
        svirsGenerator_eq_zero_of_mem_absorbingSet N rates hx hy, mul_zero]
  · rw [stationaryDist_eq_zero_of_not_mem_absorbingSet N rates hx, zero_mul]
    by_cases hy : y ∈ absorbingSet N
    · rw [svirsGenerator_eq_zero_of_mem_absorbingSet N rates hy hx, mul_zero]
    · rw [stationaryDist_eq_zero_of_not_mem_absorbingSet N rates hy, zero_mul]

/-- Detailed balance of `stationaryDist N rates` for every uniformized discrete-time chain
`Matrix.uniformizedChain (svirsGenerator N rates) Λ` (`Λ ≠ 0`). -/
theorem detailedBalance_uniformizedChain_stationaryDist (N : ℕ) (rates : SVIRSRates)
    {Λ : ℝ} (hΛ : Λ ≠ 0) (x y : SVIRSState N) :
    stationaryDist N rates x * Matrix.uniformizedChain (svirsGenerator N rates) Λ x y =
      stationaryDist N rates y * Matrix.uniformizedChain (svirsGenerator N rates) Λ y x :=
  (Matrix.detailedBalance_uniformizedChain_iff (svirsGenerator N rates) hΛ
    (stationaryDist N rates)).mpr (detailedBalance_stationaryDist N rates) x y

/-- Global balance: `stationaryDist N rates` is a stationary distribution of
`svirsGenerator N rates` (`π ᵥ* Q = 0`). -/
theorem stationaryDist_vecMul_svirsGenerator (N : ℕ) (rates : SVIRSRates) :
    stationaryDist N rates ᵥ* svirsGenerator N rates = 0 := by
  ext y
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  simp_rw [detailedBalance_stationaryDist N rates _ y, ← Finset.mul_sum,
    svirsGenerator_apply, sum_svirsRate_row, mul_zero]

/-! ### 3. Unichain Ergodicity and Continuous-Time Convergence -/

private lemma uniformizedChain_pow_succ_of_step {N : ℕ} {rates : SVIRSRates} {Λ : ℝ}
    (hΛ : 0 < Λ) (hbound : ∀ w : SVIRSState N, sojournRate rates w ≤ Λ)
    {x y z : SVIRSState N} {k : ℕ} (hxy : x ≠ y)
    (hpos : 0 < svirsGenerator N rates x y)
    (hk : 0 < (Matrix.uniformizedChain (svirsGenerator N rates) Λ ^ k) y z) :
    0 < (Matrix.uniformizedChain (svirsGenerator N rates) Λ ^ (k + 1)) x z := by
  have hQ := isMarkovGenerator_svirsGenerator N rates
  have hdep : ∀ w : SVIRSState N, Matrix.departureRate (svirsGenerator N rates) w ≤ Λ :=
    fun w ↦ by rw [departureRate_svirsGenerator]; exact hbound w
  have hStoch := Matrix.isStochasticMatrix_uniformizedChain hQ hΛ hdep
  have h1 : 0 < (Matrix.uniformizedChain (svirsGenerator N rates) Λ ^ 1) x y := by
    rw [pow_one, Matrix.uniformizedChain_of_ne (svirsGenerator N rates) Λ hxy]
    exact mul_pos (inv_pos.mpr hΛ) hpos
  rw [Nat.add_comm]
  exact Matrix.pow_apply_add_pos_of_pos hStoch.nonneg h1 hk

private lemma uniformizedChain_reach_zero_i {N : ℕ} (rates : SVIRSRates) {Λ : ℝ}
    (hΛ : 0 < Λ) (hbound : ∀ w : SVIRSState N, sojournRate rates w ≤ Λ)
    (k : ℕ) (x : SVIRSState N) (hx : x.i = k) :
    0 < (Matrix.uniformizedChain (svirsGenerator N rates) Λ ^ k) x
      ⟨0, x.s, x.v, by have := x.sum_le; omega⟩ := by
  induction k generalizing x with
  | zero =>
    have heq : x = ⟨0, x.s, x.v, by have := x.sum_le; omega⟩ := SVIRSState.ext hx rfl rfl
    rw [pow_zero, ← heq, Matrix.one_apply_eq]
    exact zero_lt_one
  | succ k ih =>
    let x' : SVIRSState N := ⟨k, x.s, x.v, by have := x.sum_le; omega⟩
    have hx'i : x'.i = k := rfl
    have hxy : x ≠ x' := fun h ↦ by have : x.i = x'.i := congrArg SVIRSState.i h; omega
    have hrate_eq : svirsRate rates x x' = rates.γ * x.i :=
      svirsRate_a3 rates (by rw [hx'i, hx]) rfl rfl
    have hrate : 0 < svirsGenerator N rates x x' := by
      rw [svirsGenerator_apply, hrate_eq]
      exact mul_pos rates.γ_pos (Nat.cast_pos.mpr (by omega))
    exact uniformizedChain_pow_succ_of_step hΛ hbound hxy hrate (ih x' hx'i)

private lemma uniformizedChain_reach_zero_r {N : ℕ} (rates : SVIRSRates) {Λ : ℝ}
    (hΛ : 0 < Λ) (hbound : ∀ w : SVIRSState N, sojournRate rates w ≤ Λ)
    (k : ℕ) (x : SVIRSState N) (hxi : x.i = 0) (hxr : x.r = k) :
    0 < (Matrix.uniformizedChain (svirsGenerator N rates) Λ ^ k) x
      ⟨0, x.s + x.r, x.v, by have := x.sum_add_r; omega⟩ := by
  induction k generalizing x with
  | zero =>
    have heq : x = ⟨0, x.s + x.r, x.v, by have := x.sum_add_r; omega⟩ :=
      SVIRSState.ext hxi (by dsimp; omega) rfl
    rw [pow_zero, ← heq, Matrix.one_apply_eq]
    exact zero_lt_one
  | succ k ih =>
    have hsum := x.sum_add_r
    let x' : SVIRSState N := ⟨0, x.s + 1, x.v, by omega⟩
    have hx'i : x'.i = 0 := rfl
    have hx's : x'.s = x.s + 1 := rfl
    have hx'v : x'.v = x.v := rfl
    have hx'r : x'.r = k := by rw [SVIRSState.r_def, hx'i, hx's, hx'v]; omega
    have hxy : x ≠ x' := fun h ↦ by have : x.s = x'.s := congrArg SVIRSState.s h; omega
    have hrate : 0 < svirsGenerator N rates x x' := by
      rw [svirsGenerator_apply, svirsRate_a6 rates (hx'i.trans hxi.symm) hx's hx'v]
      exact mul_pos rates.ε_pos (Nat.cast_pos.mpr (by omega))
    have htarget : (⟨0, x'.s + x'.r, x'.v, by have := x'.sum_add_r; omega⟩ : SVIRSState N) =
        ⟨0, x.s + x.r, x.v, by omega⟩ := SVIRSState.ext rfl (by dsimp; omega) hx'v
    rw [← htarget]
    exact uniformizedChain_pow_succ_of_step hΛ hbound hxy hrate (ih x' hx'i hx'r)

private lemma uniformizedChain_reach_zero_s {N : ℕ} (rates : SVIRSRates) {Λ : ℝ}
    (hΛ : 0 < Λ) (hbound : ∀ w : SVIRSState N, sojournRate rates w ≤ Λ)
    (k : ℕ) (x : SVIRSState N) (hx : x ∈ absorbingSet N) (hxs : x.s = k) :
    0 < (Matrix.uniformizedChain (svirsGenerator N rates) Λ ^ k) x
      (absorbingStateOfSusceptible N ⟨0, Nat.zero_lt_succ N⟩) := by
  induction k generalizing x with
  | zero =>
    have hx' := (mem_absorbingSet_iff x).mp hx
    have heq : x = absorbingStateOfSusceptible N ⟨0, Nat.zero_lt_succ N⟩ :=
      SVIRSState.ext hx'.1 hxs (by simp; omega)
    rw [pow_zero, ← heq, Matrix.one_apply_eq]
    exact zero_lt_one
  | succ k ih =>
    have hx' := (mem_absorbingSet_iff x).mp hx
    let x' : SVIRSState N := ⟨0, k, x.v + 1, by omega⟩
    have hx'i : x'.i = 0 := rfl
    have hx's : x'.s = k := rfl
    have hx'v : x'.v = x.v + 1 := rfl
    have hx'mem : x' ∈ absorbingSet N := (mem_absorbingSet_iff x').mpr ⟨hx'i, by omega⟩
    have hxy : x ≠ x' := fun h ↦ by have : x.s = x'.s := congrArg SVIRSState.s h; omega
    have hrate : 0 < svirsGenerator N rates x x' := by
      rw [svirsGenerator_apply,
        svirsRate_a4 rates (hx'i.trans hx'.1.symm) (by rw [hx's, hxs]) hx'v]
      exact mul_pos rates.ρ_pos (Nat.cast_pos.mpr (by omega))
    exact uniformizedChain_pow_succ_of_step hΛ hbound hxy hrate (ih x' hx'mem hx's)

private lemma uniformizedChain_reach_from_zero_s {N : ℕ} (rates : SVIRSRates) {Λ : ℝ}
    (hΛ : 0 < Λ) (hbound : ∀ w : SVIRSState N, sojournRate rates w ≤ Λ)
    (k : ℕ) (z : SVIRSState N) (hz : z ∈ absorbingSet N) (hzs : z.s = k) :
    0 < (Matrix.uniformizedChain (svirsGenerator N rates) Λ ^ k)
      (absorbingStateOfSusceptible N ⟨0, Nat.zero_lt_succ N⟩) z := by
  induction k generalizing z with
  | zero =>
    have hz' := (mem_absorbingSet_iff z).mp hz
    have heq : z = absorbingStateOfSusceptible N ⟨0, Nat.zero_lt_succ N⟩ :=
      SVIRSState.ext hz'.1 hzs (by simp; omega)
    rw [pow_zero, heq, Matrix.one_apply_eq]
    exact zero_lt_one
  | succ k ih =>
    have hz' := (mem_absorbingSet_iff z).mp hz
    let z' : SVIRSState N := ⟨0, k, z.v + 1, by omega⟩
    have hz'i : z'.i = 0 := rfl
    have hz's : z'.s = k := rfl
    have hz'v : z'.v = z.v + 1 := rfl
    have hz'mem : z' ∈ absorbingSet N := (mem_absorbingSet_iff z').mpr ⟨hz'i, by omega⟩
    have hzz' : z' ≠ z := fun h ↦ by have : z'.s = z.s := congrArg SVIRSState.s h; omega
    have hrate : 0 < svirsGenerator N rates z' z := by
      rw [svirsGenerator_apply,
        svirsRate_a5 rates (hz'.1.trans hz'i.symm) (by rw [hzs, hz's]) hz'v.symm]
      exact mul_pos rates.θ_pos (Nat.cast_pos.mpr (by omega))
    have hQ := isMarkovGenerator_svirsGenerator N rates
    have hdep : ∀ w : SVIRSState N, Matrix.departureRate (svirsGenerator N rates) w ≤ Λ :=
      fun w ↦ by rw [departureRate_svirsGenerator]; exact hbound w
    have hStoch := Matrix.isStochasticMatrix_uniformizedChain hQ hΛ hdep
    have h1 : 0 < (Matrix.uniformizedChain (svirsGenerator N rates) Λ ^ 1) z' z := by
      rw [pow_one, Matrix.uniformizedChain_of_ne (svirsGenerator N rates) Λ hzz']
      exact mul_pos (inv_pos.mpr hΛ) hrate
    exact Matrix.pow_apply_add_pos_of_pos hStoch.nonneg (ih z' hz'mem hz's) h1

/-- For every uniformization clock rate `Λ > 0` dominating all sojourn rates, the uniformized
discrete-time chain `Matrix.uniformizedChain (svirsGenerator N rates) Λ` is unichain. -/
theorem isUnichain_uniformizedChain_svirsGenerator (N : ℕ) (rates : SVIRSRates) {Λ : ℝ}
    (hΛ : 0 < Λ) (hbound : ∀ x : SVIRSState N, sojournRate rates x ≤ Λ) :
    (Matrix.uniformizedChain (svirsGenerator N rates) Λ).IsUnichain := by
  have hQ := isMarkovGenerator_svirsGenerator N rates
  have hdep : ∀ w : SVIRSState N, Matrix.departureRate (svirsGenerator N rates) w ≤ Λ :=
    fun w ↦ by rw [departureRate_svirsGenerator]; exact hbound w
  have hStoch := Matrix.isStochasticMatrix_uniformizedChain hQ hΛ hdep
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hStoch]
  refine ⟨absorbingStateOfSusceptible N ⟨0, Nat.zero_lt_succ N⟩, fun x ↦ ?_⟩
  let x₁ : SVIRSState N := ⟨0, x.s, x.v, by have := x.sum_le; omega⟩
  have hx₁i : x₁.i = 0 := rfl
  let x₂ : SVIRSState N := ⟨0, x₁.s + x₁.r, x₁.v, by have := x₁.sum_add_r; omega⟩
  have hx₂ : x₂ ∈ absorbingSet N := (mem_absorbingSet_iff x₂).mpr
    ⟨rfl, by have := x₁.sum_add_r; dsimp [x₁, x₂] at *; omega⟩
  have hp1 := uniformizedChain_reach_zero_i rates hΛ hbound x.i x rfl
  have hp2 := uniformizedChain_reach_zero_r rates hΛ hbound x₁.r x₁ hx₁i rfl
  have hp3 := uniformizedChain_reach_zero_s rates hΛ hbound x₂.s x₂ hx₂ rfl
  exact ⟨x.i + x₁.r + x₂.s,
    Matrix.pow_apply_add_pos_of_pos hStoch.nonneg
      (Matrix.pow_apply_add_pos_of_pos hStoch.nonneg hp1 hp2) hp3⟩

private lemma uniformizedChain_pow_eq_zero_of_mem_absorbingSet {N : ℕ} (rates : SVIRSRates)
    (Λ : ℝ) {x y : SVIRSState N} (hx : x ∈ absorbingSet N) (hy : y ∉ absorbingSet N)
    (m : ℕ) :
    (Matrix.uniformizedChain (svirsGenerator N rates) Λ ^ m) x y = 0 := by
  induction m generalizing x with
  | zero =>
    have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
    rw [pow_zero, Matrix.one_apply_ne hxy]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hz : z ∈ absorbingSet N
    · rw [ih hz, mul_zero]
    · have hxz : x ≠ z := fun h ↦ hz (h ▸ hx)
      rw [Matrix.uniformizedChain_of_ne (svirsGenerator N rates) Λ hxz,
        svirsGenerator_eq_zero_of_mem_absorbingSet N rates hx hz, mul_zero, zero_mul]

/-- The unique closed communicating class of the uniformized SVIRS chain is `absorbingSet N`. -/
theorem uniqueClosedClass_uniformizedChain_svirsGenerator (N : ℕ) (rates : SVIRSRates) {Λ : ℝ}
    (hΛ : 0 < Λ) (hbound : ∀ x : SVIRSState N, sojournRate rates x ≤ Λ) :
    (isUnichain_uniformizedChain_svirsGenerator N rates hΛ hbound).uniqueClosedClass =
      absorbingSet N := by
  symm
  refine (isUnichain_uniformizedChain_svirsGenerator N rates hΛ hbound).uniqueClosedClass_eq
    ⟨⟨absorbingStateOfSusceptible N ⟨0, Nat.zero_lt_succ N⟩, ?_⟩, fun x hx z hz ↦ ?_⟩
  · ext z
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hz ↦ ⟨⟨z.s, uniformizedChain_reach_from_zero_s rates hΛ hbound z.s z hz rfl⟩,
      ⟨z.s, uniformizedChain_reach_zero_s rates hΛ hbound z.s z hz rfl⟩⟩, ?_⟩
    rintro ⟨⟨m, hm⟩, _⟩
    by_contra hz'
    linarith [uniformizedChain_pow_eq_zero_of_mem_absorbingSet rates Λ
      (absorbingStateOfSusceptible_mem N ⟨0, Nat.zero_lt_succ N⟩) hz' m]
  · have hxz : x ≠ z := fun h ↦ hz (h ▸ hx)
    rw [Matrix.uniformizedChain_of_ne (svirsGenerator N rates) Λ hxz,
      svirsGenerator_eq_zero_of_mem_absorbingSet N rates hx hz, mul_zero]

/-- Existence and uniqueness of the stationary probability distribution of `svirsGenerator N rates`.
-/
theorem existsUnique_stationaryDist_svirsGenerator (N : ℕ) (rates : SVIRSRates) :
    ∃! π : SVIRSState N → ℝ,
      ProbabilityTheory.IsProbDist π ∧ π ᵥ* svirsGenerator N rates = 0 := by
  have hQ := isMarkovGenerator_svirsGenerator N rates
  set Λ : ℝ := Matrix.maxDepartureRate (svirsGenerator N rates) + 1
  have hΛ : 0 < Λ := by linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler]
  have hdep : ∀ x : SVIRSState N, Matrix.departureRate (svirsGenerator N rates) x ≤ Λ :=
    fun x ↦ by linarith [Matrix.departureRate_le_maxDepartureRate (svirsGenerator N rates) x]
  have hsoj : ∀ x : SVIRSState N, sojournRate rates x ≤ Λ :=
    fun x ↦ by rw [← departureRate_svirsGenerator N rates x]; exact hdep x
  exact (hQ.isUnichain_uniformizedChain_iff_of_le hΛ hdep).mp
    (isUnichain_uniformizedChain_svirsGenerator N rates hΛ hsoj)

/-- Uniqueness characterization: any probability distribution `π` solving `π ᵥ* Q = 0` equals
`stationaryDist N rates`. -/
theorem eq_stationaryDist_of_vecMul_eq_zero {N : ℕ} {rates : SVIRSRates} {π : SVIRSState N → ℝ}
    (hπ_prob : ProbabilityTheory.IsProbDist π) (hπ_stat : π ᵥ* svirsGenerator N rates = 0) :
    π = stationaryDist N rates :=
  (existsUnique_stationaryDist_svirsGenerator N rates).unique
    ⟨hπ_prob, hπ_stat⟩
    ⟨isProbDist_stationaryDist N rates, stationaryDist_vecMul_svirsGenerator N rates⟩

/-- Total-variation convergence of the SVIRS CTMC distribution `μ ᵥ* exp (t • Q)` to
`stationaryDist N rates` as `t → ∞` for any initial probability distribution `μ`. -/
theorem tendsto_tvDistVec_exp_smul_svirsGenerator (N : ℕ) (rates : SVIRSRates)
    {μ : SVIRSState N → ℝ} (hμ : ProbabilityTheory.IsProbDist μ) :
    Filter.Tendsto
      (fun t : ℝ ↦ ProbabilityTheory.tvDistVec
        (μ ᵥ* NormedSpace.exp (t • svirsGenerator N rates)) (stationaryDist N rates))
      Filter.atTop (nhds 0) :=
  (isMarkovGenerator_svirsGenerator N rates).tendsto_tvDistVec_vecMul_exp_smul_of_unique_stationary
    (existsUnique_stationaryDist_svirsGenerator N rates)
    (stationaryDist_vecMul_svirsGenerator N rates)
    (isProbDist_stationaryDist N rates) hμ

/-- Entrywise convergence `(μ ᵥ* exp (t • Q)) x → stationaryDist N rates x` as `t → ∞` for any
initial probability distribution `μ` and state `x : SVIRSState N`. -/
theorem tendsto_exp_smul_svirsGenerator_apply (N : ℕ) (rates : SVIRSRates)
    {μ : SVIRSState N → ℝ} (hμ : ProbabilityTheory.IsProbDist μ) (x : SVIRSState N) :
    Filter.Tendsto
      (fun t : ℝ ↦ (μ ᵥ* NormedSpace.exp (t • svirsGenerator N rates)) x)
      Filter.atTop (nhds (stationaryDist N rates x)) :=
  (isMarkovGenerator_svirsGenerator N rates).tendsto_vecMul_exp_smul_apply_of_unique_stationary
    (existsUnique_stationaryDist_svirsGenerator N rates)
    (stationaryDist_vecMul_svirsGenerator N rates)
    (isProbDist_stationaryDist N rates) hμ x

/-- Pointwise transition-probability convergence `exp (t • Q) x₀ x → stationaryDist N rates x`
starting from any initial state `x₀ : SVIRSState N`. -/
theorem tendsto_ctmc_stateProb_svirsGenerator (N : ℕ) (rates : SVIRSRates)
    (x₀ x : SVIRSState N) :
    Filter.Tendsto
      (fun t : ℝ ↦ NormedSpace.exp (t • svirsGenerator N rates) x₀ x)
      Filter.atTop (nhds (stationaryDist N rates x)) := by
  have hlim := tendsto_exp_smul_svirsGenerator_apply N rates
    (ProbabilityTheory.isProbDist_pi_single x₀) x
  refine hlim.congr fun t ↦ ?_
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

/-- Certain asymptotic absorption into `absorbingSet N`: the probability of occupying
`absorbingSet N` converges to `1` as `t → ∞` from any initial probability distribution `μ`. -/
theorem tendsto_ctmc_absorbingSet_prob (N : ℕ) (rates : SVIRSRates)
    {μ : SVIRSState N → ℝ} (hμ : ProbabilityTheory.IsProbDist μ) :
    Filter.Tendsto
      (fun t : ℝ ↦ ∑ x : absorbingSet N,
        (μ ᵥ* NormedSpace.exp (t • svirsGenerator N rates)) x.1)
      Filter.atTop (nhds 1) := by
  have hsum_abs : ∑ x : absorbingSet N, stationaryDist N rates x.1 = 1 := by
    have hsplit := (Fintype.sum_subtype_add_sum_subtype
      (· ∈ absorbingSet N) (stationaryDist N rates)).symm
    have htrans : (∑ x : {x : SVIRSState N // x ∉ absorbingSet N},
        stationaryDist N rates x.1) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ stationaryDist_eq_zero_of_not_mem_absorbingSet N rates x.2
    linarith [sum_stationaryDist N rates]
  rw [← hsum_abs]
  exact tendsto_finsetSum Finset.univ
    fun x _ ↦ tendsto_exp_smul_svirsGenerator_apply N rates hμ x.1

/-- Long-run marginal distribution of the susceptible compartment `S(t)`: for any `s : Fin (N + 1)`,
the probability `P(S(t) = s)` converges to `stationarySusceptibleProb N rates s.1` as `t → ∞`. -/
theorem tendsto_ctmc_susceptible_marginal (N : ℕ) (rates : SVIRSRates)
    {μ : SVIRSState N → ℝ} (hμ : ProbabilityTheory.IsProbDist μ) (s : Fin (N + 1)) :
    Filter.Tendsto
      (fun t : ℝ ↦ ∑ x ∈ Finset.univ.filter (fun x : SVIRSState N ↦ x.s = s.1),
        (μ ᵥ* NormedSpace.exp (t • svirsGenerator N rates)) x)
      Filter.atTop (nhds (stationarySusceptibleProb N rates s.1)) := by
  have hm : absorbingStateOfSusceptible N s ∈
      Finset.univ.filter (fun x : SVIRSState N ↦ x.s = s.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, absorbingStateOfSusceptible_s N s⟩
  have hsum_s : ∑ x ∈ Finset.univ.filter (fun x : SVIRSState N ↦ x.s = s.1),
      stationaryDist N rates x = stationarySusceptibleProb N rates s.1 := by
    rw [← Finset.add_sum_erase _ (stationaryDist N rates) hm,
      stationaryDist_apply_absorbingStateOfSusceptible]
    have hrest : ∑ x ∈ (Finset.univ.filter (fun x : SVIRSState N ↦ x.s = s.1)).erase
        (absorbingStateOfSusceptible N s), stationaryDist N rates x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
      have hxs : x.s = s.1 := (Finset.mem_filter.mp hmem).2
      refine stationaryDist_eq_zero_of_not_mem_absorbingSet N rates fun hxabs ↦ hne ?_
      have hx' := (mem_absorbingSet_iff x).mp hxabs
      exact SVIRSState.ext hx'.1 hxs (by simp; omega)
    rw [hrest, add_zero]
  rw [← hsum_s]
  exact tendsto_finsetSum (Finset.univ.filter (fun x : SVIRSState N ↦ x.s = s.1))
    fun x _ ↦ tendsto_exp_smul_svirsGenerator_apply N rates hμ x

/-! ### 4. Concrete Non-Vacuity Benchmark Witness -/

/-- Non-vacuity witness verifying `IsProbDist (stationaryDist 100 benchmarkRates)` on the
benchmark `N = 100` parameter set and exact rational stationary probabilities at `N = 2`. -/
theorem benchmark_stationary_witness :
    ProbabilityTheory.IsProbDist (stationaryDist 100 benchmarkRates) ∧
      stationaryDist 2 benchmarkRates (absorbingStateOfSusceptible 2 ⟨0, by omega⟩) = 4 / 9 ∧
      stationaryDist 2 benchmarkRates (absorbingStateOfSusceptible 2 ⟨1, by omega⟩) = 4 / 9 ∧
      stationaryDist 2 benchmarkRates (absorbingStateOfSusceptible 2 ⟨2, by omega⟩) = 1 / 9 ∧
      stationaryDist 2 benchmarkRates ⟨1, 1, 0, by omega⟩ = 0 := by
  have hθ : benchmarkRates.θ = 1 / 2 := rfl
  have hρ : benchmarkRates.ρ = 1 := rfl
  refine ⟨isProbDist_stationaryDist 100 benchmarkRates, ?_, ?_, ?_, ?_⟩
  · rw [stationaryDist_apply_absorbingStateOfSusceptible, stationarySusceptibleProb_def, hθ, hρ]
    norm_num
  · rw [stationaryDist_apply_absorbingStateOfSusceptible, stationarySusceptibleProb_def, hθ, hρ]
    norm_num
  · rw [stationaryDist_apply_absorbingStateOfSusceptible, stationarySusceptibleProb_def, hθ, hρ]
    norm_num
  · exact stationaryDist_eq_zero_of_not_mem_absorbingSet 2 benchmarkRates
      (by simp [mem_absorbingSet_iff])

end Papers.arxiv_2410_14883
