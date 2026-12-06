module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maddalena Donà, Pieter Trapman, "Possible
   counter-intuitive impact of local vaccine mandates for vaccine-preventable infectious
   diseases", arXiv:2403.18859 (v1), https://arxiv.org/abs/2403.18859v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.BranchingProcess.Extinction
public import PaperLib.Probability.BranchingProcess.Semigroup
public import PaperLib.Probability.Distributions.SizeBias
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2403_18859.Model
public import TauCeti.Probability.GeneratingFunction

import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Two-Level Mixing SIR Model: Size-Biased Class Distribution and Branching Process Approximation

Formalizes Section 2.2 (together with the size-biased distribution identities from Section 2.1)
of Maddalena Donà and Pieter Trapman, *Possible counter-intuitive impact of local vaccine mandates
for vaccine-preventable infectious diseases* (`arXiv:2403.18859v1`):

1. **Unvaccinated class count and size-biased distribution (`Eq. binomial`)**:
   `unvaccClassMeasure` (`Bin(n_c, u)`) and its count size-biased law `sizeBiasedClassMeasure`,
   identifying `sizeBiasedClassMeasure n_c u = (binomial (n_c - 1) u).map Nat.succ` for `1 ≤ n_c`
   and `u ≠ 0`, its singleton probability masses `\bar{\pi}_k`, its PGF, and its mean
   `\mu = 1 + (n_c - 1) u`.
2. **Pre-asymptotic class-infection distribution limit (`Eq. beforeapprox`)**:
   convergence as `p_G → 0⁺` of the single-generation class-infection distribution
   `preAsymptoticClassProb` to the size-biased weights `\bar{\pi}_k`.
3. **Birthday-problem non-collision bound**:
   lower bound `1 - n_c k (k - 1) / (2 N_u) ≤ distinctHouseholdsProb s k` for the first `k` global
   contacts hitting distinct households (`Paper.tex:225`), together with its `k = o(√N_u)` limit
   and the individual-level specialization `distinctContactsProb N_u k`.
4. **Approximating Galton–Watson offspring law and PGF (`Eq. qbar`)**:
   compound random sum `gwOffspringMeasure` mixing Poisson(`λ_G (1 - v)`) global infections over
   `sizeBiasedClassMeasure`, its closed-form generating function `gwPGF`, and identification of
   its offspring mean with `householdR0`.
5. **Extinction probability `\bar{q}` and escape probabilities `p_{me}`, `p_{wm}` (`Eq. xdef`)**:
   least fixed-point characterization of `barQ` on `[0, 1]`, criticality threshold
   `barQ = 1 ↔ R_{*,e} ≤ 1`, escape probabilities `pMe` (with mandate) and `pWm` (without
   mandate), and the polynomial identity relating `pWm` to `pMe` at `π = 0`.

## Main declarations

* `Papers.arxiv_2403_18859.unvaccClassMeasure`,
  `Papers.arxiv_2403_18859.sizeBiasedClassMeasure`,
  `Papers.arxiv_2403_18859.sizeBiasedClassMeasure_eq_map_succ`,
  `Papers.arxiv_2403_18859.sizeBiasedClassMeasure_real_singleton`,
  `Papers.arxiv_2403_18859.offspringMean_sizeBiasedClassMeasure`.
* `Papers.arxiv_2403_18859.binomWeight`, `Papers.arxiv_2403_18859.preAsymptoticClassProb`,
  `Papers.arxiv_2403_18859.tendsto_preAsymptoticClassProb_nhdsGT_zero`,
  `Papers.arxiv_2403_18859.tendsto_preAsymptoticClassProb_nhdsGT_zero_eq_choose`.
* `Papers.arxiv_2403_18859.distinctContactsProb`,
  `Papers.arxiv_2403_18859.one_sub_div_le_distinctContactsProb`,
  `Papers.arxiv_2403_18859.distinctHouseholdsProb`,
  `Papers.arxiv_2403_18859.one_sub_sum_sq_le_distinctHouseholdsProb`,
  `Papers.arxiv_2403_18859.one_sub_mul_div_le_distinctHouseholdsProb`,
  `Papers.arxiv_2403_18859.tendsto_distinctHouseholdsProb_of_isLittleO`.
* `Papers.arxiv_2403_18859.unvaccClassUnitInterval`,
  `Papers.arxiv_2403_18859.gwOffspringMeasure`, `Papers.arxiv_2403_18859.gwPGF`,
  `Papers.arxiv_2403_18859.pgf_gwOffspringMeasure`,
  `Papers.arxiv_2403_18859.offspringMean_gwOffspringMeasure`.
* `Papers.arxiv_2403_18859.barQ`, `Papers.arxiv_2403_18859.gwPGF_barQ`,
  `Papers.arxiv_2403_18859.isLeast_barQ`, `Papers.arxiv_2403_18859.barQ_eq_one_iff`,
  `Papers.arxiv_2403_18859.barQ_lt_one_iff`, `Papers.arxiv_2403_18859.pMe`,
  `Papers.arxiv_2403_18859.pWm`, `Papers.arxiv_2403_18859.pMe_eq_one_iff`,
  `Papers.arxiv_2403_18859.pWm_eq_one_iff`, `Papers.arxiv_2403_18859.pWm_eq_poly_pMe_zero`.

## Source correspondence

* `Paper.tex` (`arXiv:2403.18859v1`), Section 2 (`Analysis`, lines 160–178) and Subsection
  `Branching process approximation` (lines 210–258): Equations (3), (5), (6), and (7).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_18859

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Unvaccinated class count and size-biased distribution (`Eq. binomial`) -/

/-- Distribution `Bin(n_c, u)` of the number `X` of unvaccinated children in a class without a
vaccine mandate (`Paper.tex:160`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def unvaccClassMeasure (n_c : ℕ) (u : unitInterval) : Measure ℕ :=
  ProbabilityTheory.binomial n_c u

theorem unvaccClassMeasure_def (n_c : ℕ) (u : unitInterval) :
    unvaccClassMeasure n_c u = ProbabilityTheory.binomial n_c u := rfl

/-- Size-biased distribution `\bar{\pi}_k = k \pi_k / \mathbb{E}[X]` of the number of
unvaccinated children in the class of a uniformly chosen unvaccinated child (`Paper.tex:163`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def sizeBiasedClassMeasure (n_c : ℕ) (u : unitInterval) : Measure ℕ :=
  ProbabilityTheory.natSizeBias (unvaccClassMeasure n_c u)

theorem sizeBiasedClassMeasure_def (n_c : ℕ) (u : unitInterval) :
    sizeBiasedClassMeasure n_c u = ProbabilityTheory.natSizeBias (unvaccClassMeasure n_c u) := rfl

/-- For `1 ≤ n_c` and `u ≠ 0`, the size-biased unvaccinated class distribution equals the law of
`Y + 1` where `Y ~ Bin(n_c - 1, u)` (`Paper.tex:171`). -/
theorem sizeBiasedClassMeasure_eq_map_succ {n_c : ℕ} (hn : 1 ≤ n_c) {u : unitInterval}
    (hu : u ≠ 0) :
    sizeBiasedClassMeasure n_c u = (ProbabilityTheory.binomial (n_c - 1) u).map Nat.succ := by
  rw [sizeBiasedClassMeasure, unvaccClassMeasure]
  conv_lhs => rw [← Nat.sub_add_cancel hn]
  exact ProbabilityTheory.natSizeBias_binomial_succ (n_c - 1) hu

theorem isProbabilityMeasure_sizeBiasedClassMeasure {n_c : ℕ} (hn : 1 ≤ n_c) {u : unitInterval}
    (hu : u ≠ 0) :
    IsProbabilityMeasure (sizeBiasedClassMeasure n_c u) := by
  rw [sizeBiasedClassMeasure_eq_map_succ hn hu]
  have : Measurable Nat.succ := by fun_prop
  infer_instance

@[simp]
theorem sizeBiasedClassMeasure_real_zero (n_c : ℕ) (u : unitInterval) :
    (sizeBiasedClassMeasure n_c u).real {0} = 0 := by
  rw [sizeBiasedClassMeasure, measureReal_def, ProbabilityTheory.natSizeBias_singleton_zero]
  simp

/-- Closed-form probability mass `\bar{\pi}_k = \binom{n_c - 1}{k - 1} u^{k - 1} (1 - u)^{n_c - k}`
for `1 ≤ k ≤ n_c` (`Paper.tex:164–166`). -/
theorem sizeBiasedClassMeasure_real_singleton {n_c k : ℕ} (hn : 1 ≤ n_c) (hk1 : 1 ≤ k)
    (hkn : k ≤ n_c) {u : unitInterval} (hu : u ≠ 0) :
    (sizeBiasedClassMeasure n_c u).real {k} =
      ((n_c - 1).choose (k - 1) : ℝ) * (u : ℝ) ^ (k - 1) * (1 - (u : ℝ)) ^ (n_c - k) := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
  have hsub : (n_c - 1) - (k - 1) = n_c - k := by omega
  rw [sizeBiasedClassMeasure_eq_map_succ hn hu]
  conv_lhs => rw [hk_eq]
  rw [map_measureReal_apply (by fun_prop) (measurableSet_singleton _),
    show Nat.succ ⁻¹' {(k - 1) + 1} = {k - 1} by ext; simp,
    ProbabilityTheory.binomial_real_singleton, hsub]

theorem integrable_natCast_sizeBiasedClassMeasure (n_c : ℕ) (u : unitInterval) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (sizeBiasedClassMeasure n_c u) := by
  rcases Nat.eq_zero_or_pos n_c with rfl | hn
  · simp [sizeBiasedClassMeasure, unvaccClassMeasure]
  · by_cases hu : u = 0
    · subst hu
      simp [sizeBiasedClassMeasure, unvaccClassMeasure]
    · rw [sizeBiasedClassMeasure_eq_map_succ hn hu]
      exact (integrable_map_measure
        (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).aestronglyMeasurable
        (by fun_prop : Measurable Nat.succ).aemeasurable).mpr
        (ProbabilityTheory.integrable_binomial _)

theorem hasFiniteOffspringMean_sizeBiasedClassMeasure {n_c : ℕ} (hn : 1 ≤ n_c) {u : unitInterval}
    (hu : u ≠ 0) :
    ProbabilityTheory.HasFiniteOffspringMean (sizeBiasedClassMeasure n_c u) :=
  { toIsProbabilityMeasure := isProbabilityMeasure_sizeBiasedClassMeasure hn hu
    integrable_natCast := integrable_natCast_sizeBiasedClassMeasure n_c u }

/-- Probability generating function of `sizeBiasedClassMeasure n_c u`:
`G_{\bar{X}}(t) = (1 - u + u t)^{n_c - 1} t`. -/
theorem pgf_sizeBiasedClassMeasure {n_c : ℕ} (hn : 1 ≤ n_c) {u : unitInterval} (hu : u ≠ 0)
    (t : ℝ) :
    TauCeti.Probability.pgf id (sizeBiasedClassMeasure n_c u) t =
      (1 - (u : ℝ) + (u : ℝ) * t) ^ (n_c - 1) * t := by
  rw [sizeBiasedClassMeasure_eq_map_succ hn hu,
    TauCeti.Probability.pgf_map (by fun_prop),
    TauCeti.Probability.pgf_def]
  simp only [pow_succ]
  rw [integral_mul_const, show (fun a : ℕ ↦ t ^ a) = fun a : ℕ ↦ t ^ (id a) from rfl,
    ← TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_binomial]

/-! ### 2. Pre-asymptotic class-infection distribution limit (`Eq. beforeapprox`) -/

/-- Binomial probability mass `\pi_k = \binom{n_c}{k} u^k (1 - u)^{n_c - k}` (`Paper.tex:160`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def binomWeight (n_c : ℕ) (u : ℝ) (k : ℕ) : ℝ :=
  (n_c.choose k : ℝ) * u ^ k * (1 - u) ^ (n_c - k)

theorem binomWeight_def (n_c : ℕ) (u : ℝ) (k : ℕ) :
    binomWeight n_c u k = (n_c.choose k : ℝ) * u ^ k * (1 - u) ^ (n_c - k) := rfl

theorem binomWeight_nonneg {n_c : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (k : ℕ) :
    0 ≤ binomWeight n_c u k := by
  rw [binomWeight]
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  positivity

/-- Pre-asymptotic probability that a newly infected class has `k` unvaccinated children when the
index class has `\ell` unvaccinated children and per-pair global infection probability is `p_G`
(`Paper.tex:215–216`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def preAsymptoticClassProb (n_c : ℕ) (u pG : ℝ) (l k : ℕ) : ℝ :=
  (binomWeight n_c u k * (1 - (1 - pG) ^ (k * l))) /
    ∑ k' ∈ Finset.range (n_c + 1), binomWeight n_c u k' * (1 - (1 - pG) ^ (k' * l))

theorem preAsymptoticClassProb_def (n_c : ℕ) (u pG : ℝ) (l k : ℕ) :
    preAsymptoticClassProb n_c u pG l k =
      (binomWeight n_c u k * (1 - (1 - pG) ^ (k * l))) /
        ∑ k' ∈ Finset.range (n_c + 1), binomWeight n_c u k' * (1 - (1 - pG) ^ (k' * l)) := rfl

private lemma tendsto_one_sub_one_sub_pow_div_nhdsGT_zero (m : ℕ) :
    Tendsto (fun pG : ℝ ↦ (1 - (1 - pG) ^ m) / pG) (𝓝[>] 0) (𝓝 (m : ℝ)) := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ m) (-(m : ℝ)) 0 := by
    change HasDerivAt ((fun x : ℝ ↦ 1 - x) ^ m) (-(m : ℝ)) 0
    simpa using h1.pow m
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - (1 - x) ^ m) (m : ℝ) 0 := by
    simpa using h2.const_sub (1 : ℝ)
  have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hd
  simp only [sub_zero, one_pow, sub_self, smul_eq_mul, inv_mul_eq_div] at hsl
  simpa only [zero_add] using
    hsl.mono_left (nhdsWithin_mono 0 fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hx)

private lemma sum_natCast_mul_binomWeight_eq (n_c : ℕ) (u : ℝ) :
    ∑ k' ∈ Finset.range (n_c + 1), (k' : ℝ) * binomWeight n_c u k' = (n_c : ℝ) * u := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  rcases Nat.eq_zero_or_pos n_c with rfl | hn
  · simp
  · have hstep : ∀ j ∈ Finset.range n_c,
        ((j + 1 : ℕ) : ℝ) * binomWeight n_c u (j + 1) =
          ((n_c : ℝ) * u) *
            (((n_c - 1).choose j : ℝ) * u ^ j * (1 - u) ^ ((n_c - 1) - j)) := by
      intro j hj
      have hj_lt : j < n_c := Finset.mem_range.mp hj
      have hchoose : ((j + 1 : ℕ) : ℝ) * (n_c.choose (j + 1) : ℝ) =
          (n_c : ℝ) * ((n_c - 1).choose j : ℝ) := by
        have hnat : (j + 1) * n_c.choose (j + 1) = n_c * (n_c - 1).choose j := by
          have := Nat.add_one_mul_choose_eq (n_c - 1) j
          rw [Nat.sub_add_cancel hn] at this
          linarith
        exact_mod_cast hnat
      have hsub : n_c - (j + 1) = (n_c - 1) - j := by omega
      rw [binomWeight, hsub, pow_succ]
      calc
        ((j + 1 : ℕ) : ℝ) * ((n_c.choose (j + 1) : ℝ) * (u ^ j * u) *
            (1 - u) ^ ((n_c - 1) - j))
          = (((j + 1 : ℕ) : ℝ) * (n_c.choose (j + 1) : ℝ)) * u *
              (u ^ j * (1 - u) ^ ((n_c - 1) - j)) := by ring
        _ = ((n_c : ℝ) * ((n_c - 1).choose j : ℝ)) * u *
              (u ^ j * (1 - u) ^ ((n_c - 1) - j)) := by rw [hchoose]
        _ = ((n_c : ℝ) * u) *
              (((n_c - 1).choose j : ℝ) * u ^ j * (1 - u) ^ ((n_c - 1) - j)) := by ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
    have hbin : ∑ j ∈ Finset.range ((n_c - 1) + 1),
        ((n_c - 1).choose j : ℝ) * u ^ j * (1 - u) ^ ((n_c - 1) - j) = 1 := by
      have hap := add_pow u (1 - u) (n_c - 1)
      rw [add_sub_cancel, one_pow] at hap
      conv_rhs => rw [hap]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Nat.sub_add_cancel hn] at hbin
    rw [hbin, mul_one]

/-- Mean number `\mu = \mathbb{E}[\bar{X}] = 1 + (n_c - 1) u` of infected children in a class
(`Paper.tex:176`). -/
theorem offspringMean_sizeBiasedClassMeasure {n_c : ℕ} (hn : 1 ≤ n_c) {u : unitInterval}
    (hu : u ≠ 0) :
    ProbabilityTheory.offspringMean (sizeBiasedClassMeasure n_c u) =
      1 + ((n_c : ℝ) - 1) * (u : ℝ) := by
  have : IsProbabilityMeasure (sizeBiasedClassMeasure n_c u) :=
    isProbabilityMeasure_sizeBiasedClassMeasure hn hu
  rw [ProbabilityTheory.offspringMean_def, sizeBiasedClassMeasure_eq_map_succ hn hu,
    integral_map (by fun_prop : Measurable Nat.succ).aemeasurable
      (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).aestronglyMeasurable]
  simp only [Nat.cast_succ]
  rw [integral_add (ProbabilityTheory.integrable_binomial _) (integrable_const 1),
    integral_const, probReal_univ, one_smul]
  have hbin : ∫ k : ℕ, (k : ℝ) ∂ProbabilityTheory.binomial (n_c - 1) u =
      ((n_c - 1 : ℕ) : ℝ) * (u : ℝ) := by
    rw [ProbabilityTheory.integral_binomial, ← Nat.range_succ_eq_Iic,
      ← sum_natCast_mul_binomWeight_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [binomWeight, smul_eq_mul]
    ring
  rw [hbin, Nat.cast_sub hn, Nat.cast_one]
  ring

/-- Small-`p_G` asymptotic limit of `preAsymptoticClassProb` (`Paper.tex:218–221`): as `p_G →
0⁺`, the class-infection probability converges to
`k \pi_k / \sum_{k'=0}^{n_c} k' \pi_{k'}`. -/
theorem tendsto_preAsymptoticClassProb_nhdsGT_zero {n_c l : ℕ} (hn : 1 ≤ n_c) (hl : 1 ≤ l)
    {u : ℝ} (hu0 : 0 < u) (_hu1 : u ≤ 1) (k : ℕ) :
    Tendsto (fun pG : ℝ ↦ preAsymptoticClassProb n_c u pG l k) (𝓝[>] 0)
      (𝓝 (((k : ℝ) * binomWeight n_c u k) /
        ∑ k' ∈ Finset.range (n_c + 1), (k' : ℝ) * binomWeight n_c u k')) := by
  have hnum : Tendsto
      (fun pG : ℝ ↦ binomWeight n_c u k * ((1 - (1 - pG) ^ (k * l)) / pG))
      (𝓝[>] 0) (𝓝 (((k : ℝ) * binomWeight n_c u k) * (l : ℝ))) := by
    have h1 := (tendsto_one_sub_one_sub_pow_div_nhdsGT_zero (k * l)).const_mul (binomWeight n_c u k)
    convert h1 using 2
    push_cast
    ring
  have hden : Tendsto
      (fun pG : ℝ ↦ ∑ k' ∈ Finset.range (n_c + 1),
        binomWeight n_c u k' * ((1 - (1 - pG) ^ (k' * l)) / pG))
      (𝓝[>] 0)
      (𝓝 ((∑ k' ∈ Finset.range (n_c + 1), (k' : ℝ) * binomWeight n_c u k') * (l : ℝ))) := by
    rw [Finset.sum_mul]
    induction (Finset.range (n_c + 1)) using Finset.induction_on with
    | empty =>
      simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_lim : Tendsto
          (fun pG : ℝ ↦ binomWeight n_c u a * ((1 - (1 - pG) ^ (a * l)) / pG))
          (𝓝[>] 0) (𝓝 (((a : ℝ) * binomWeight n_c u a) * (l : ℝ))) := by
        have h1 := (tendsto_one_sub_one_sub_pow_div_nhdsGT_zero (a * l)).const_mul
          (binomWeight n_c u a)
        convert h1 using 2
        push_cast
        ring
      exact ha_lim.add ih
  have hsum_pos : 0 < ∑ k' ∈ Finset.range (n_c + 1), (k' : ℝ) * binomWeight n_c u k' := by
    rw [sum_natCast_mul_binomWeight_eq]
    have hn1 : (1 : ℝ) ≤ n_c := Nat.one_le_cast.mpr hn
    positivity
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hden_ne : (∑ k' ∈ Finset.range (n_c + 1), (k' : ℝ) * binomWeight n_c u k') * (l : ℝ) ≠ 0 :=
    mul_ne_zero (ne_of_gt hsum_pos) (ne_of_gt hl_pos)
  have hquot : Tendsto
      (fun pG : ℝ ↦ (binomWeight n_c u k * ((1 - (1 - pG) ^ (k * l)) / pG)) /
        ∑ k' ∈ Finset.range (n_c + 1),
          binomWeight n_c u k' * ((1 - (1 - pG) ^ (k' * l)) / pG))
      (𝓝[>] 0)
      (𝓝 (((k : ℝ) * binomWeight n_c u k) /
        ∑ k' ∈ Finset.range (n_c + 1), (k' : ℝ) * binomWeight n_c u k')) := by
    convert hnum.div hden hden_ne using 2
    rw [mul_div_mul_right _ _ (ne_of_gt hl_pos)]
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with pG hpG
  have hp_ne : pG ≠ 0 := ne_of_gt hpG
  rw [preAsymptoticClassProb]
  have hnum_eq : binomWeight n_c u k * ((1 - (1 - pG) ^ (k * l)) / pG) =
      (binomWeight n_c u k * (1 - (1 - pG) ^ (k * l))) / pG := by ring
  have hden_eq : (∑ k' ∈ Finset.range (n_c + 1),
      binomWeight n_c u k' * ((1 - (1 - pG) ^ (k' * l)) / pG)) =
      (∑ k' ∈ Finset.range (n_c + 1),
        binomWeight n_c u k' * (1 - (1 - pG) ^ (k' * l))) / pG := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k' _ ↦ by ring
  rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hp_ne]

/-- Identification of the `p_G → 0⁺` limit of `preAsymptoticClassProb` with the size-biased
binomial weight `\bar{\pi}_k = \binom{n_c - 1}{k - 1} u^{k - 1} (1 - u)^{n_c - k}` for
`1 ≤ k` (`Paper.tex:220`). -/
theorem tendsto_preAsymptoticClassProb_nhdsGT_zero_eq_choose {n_c l k : ℕ} (hn : 1 ≤ n_c)
    (hl : 1 ≤ l) (hk1 : 1 ≤ k) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    Tendsto (fun pG : ℝ ↦ preAsymptoticClassProb n_c u pG l k) (𝓝[>] 0)
      (𝓝 (((n_c - 1).choose (k - 1) : ℝ) * u ^ (k - 1) * (1 - u) ^ (n_c - k))) := by
  have hlim := tendsto_preAsymptoticClassProb_nhdsGT_zero hn hl hu0 hu1 k
  convert hlim using 2
  rw [sum_natCast_mul_binomWeight_eq, binomWeight]
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
  have hchoose : (k : ℝ) * (n_c.choose k : ℝ) =
      (n_c : ℝ) * ((n_c - 1).choose (k - 1) : ℝ) := by
    have hnat : k * n_c.choose k = n_c * (n_c - 1).choose (k - 1) := by
      have := Nat.add_one_mul_choose_eq (n_c - 1) (k - 1)
      rw [Nat.sub_add_cancel hn, ← hk_eq] at this
      linarith
    exact_mod_cast hnat
  have hn_ne : (n_c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu_ne : u ≠ 0 := ne_of_gt hu0
  have hpow : u ^ k = u ^ (k - 1) * u := by
    conv_lhs => rw [hk_eq, pow_succ]
  rw [hpow]
  calc
    ((n_c - 1).choose (k - 1) : ℝ) * u ^ (k - 1) * (1 - u) ^ (n_c - k)
      = (((n_c : ℝ) * ((n_c - 1).choose (k - 1) : ℝ)) * u *
          (u ^ (k - 1) * (1 - u) ^ (n_c - k))) / ((n_c : ℝ) * u) := by
        field_simp [hn_ne, hu_ne]
    _ = (((k : ℝ) * (n_c.choose k : ℝ)) * u *
          (u ^ (k - 1) * (1 - u) ^ (n_c - k))) / ((n_c : ℝ) * u) := by
        rw [hchoose]
    _ = ((k : ℝ) * ((n_c.choose k : ℝ) * (u ^ (k - 1) * u) * (1 - u) ^ (n_c - k))) /
          ((n_c : ℝ) * u) := by
        ring

/-! ### 3. Birthday-problem non-collision bound (`Paper.tex:225`) -/

/-- Probability `\prod_{j=0}^{k-1} (1 - j / N_u)` that `k` uniformly chosen global contacts
among `N_u` unvaccinated individuals are all distinct (`Paper.tex:225`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def distinctContactsProb (N_u k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (1 - (j : ℝ) / (N_u : ℝ))

theorem distinctContactsProb_def (N_u k : ℕ) :
    distinctContactsProb N_u k = ∏ j ∈ Finset.range k, (1 - (j : ℝ) / (N_u : ℝ)) := rfl

@[simp]
theorem distinctContactsProb_zero (N_u : ℕ) :
    distinctContactsProb N_u 0 = 1 := by
  simp [distinctContactsProb]

/-- Birthday-problem lower bound `1 - k (k - 1) / (2 N_u) ≤ \prod_{j=0}^{k-1} (1 - j / N_u)`
for `k ≤ N_u` with `0 < N_u` (`Paper.tex:225`). -/
theorem one_sub_div_le_distinctContactsProb {N_u k : ℕ} (hN : 0 < N_u) (hk : k ≤ N_u) :
    1 - ((k : ℝ) * ((k : ℝ) - 1)) / (2 * (N_u : ℝ)) ≤ distinctContactsProb N_u k := by
  have hN_pos : (0 : ℝ) < N_u := Nat.cast_pos.mpr hN
  have hN_ne : (N_u : ℝ) ≠ 0 := ne_of_gt hN_pos
  induction k with
  | zero =>
    simp [distinctContactsProb]
  | succ k ih =>
    have hk_le : k ≤ N_u := Nat.le_of_succ_le hk
    have hk_lt : (k : ℝ) < N_u := Nat.cast_lt.mpr (Nat.lt_of_succ_le hk)
    set a : ℝ := ((k : ℝ) * ((k : ℝ) - 1)) / (2 * (N_u : ℝ))
    set b : ℝ := (k : ℝ) / (N_u : ℝ)
    have ha : 0 ≤ a := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp [a]
      · have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hkpos
        have hnum : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
        dsimp [a]
        positivity
    have hb0 : 0 ≤ b := by dsimp [b]; positivity
    have hb1 : b ≤ 1 := (div_le_one hN_pos).mpr (le_of_lt hk_lt)
    have h1b : 0 ≤ 1 - b := sub_nonneg.mpr hb1
    have hprod : distinctContactsProb N_u (k + 1) =
        distinctContactsProb N_u k * (1 - b) := by
      simp [distinctContactsProb, Finset.prod_range_succ, b]
    have hstep1 : 1 - (a + b) ≤ (1 - a) * (1 - b) := by
      have hab : 0 ≤ a * b := mul_nonneg ha hb0
      linarith [show (1 - a) * (1 - b) = 1 - (a + b) + a * b by ring]
    have hstep2 : (1 - a) * (1 - b) ≤ distinctContactsProb N_u k * (1 - b) :=
      mul_le_mul_of_nonneg_right (ih hk_le) h1b
    have hsum_eq : a + b = (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1)) / (2 * (N_u : ℝ)) := by
      dsimp [a, b]
      push_cast
      field_simp [hN_ne]
      ring
    rw [hprod]
    linarith

/-- Probability that `k` independent global contacts—each choosing an unvaccinated child uniformly
from `N_u = ∑ c, s c` unvaccinated children partitioned across `m` households with unvaccinated
counts `s : Fin m → ℕ`—all land in **distinct households** (`Paper.tex:225`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def distinctHouseholdsProb {m : ℕ} (s : Fin m → ℕ) (k : ℕ) : ℝ :=
  ∑ f : Fin k ↪ Fin m, ∏ i : Fin k, (s (f i) : ℝ) / ((∑ c : Fin m, s c : ℕ) : ℝ)

theorem distinctHouseholdsProb_def {m : ℕ} (s : Fin m → ℕ) (k : ℕ) :
    distinctHouseholdsProb s k =
      ∑ f : Fin k ↪ Fin m, ∏ i : Fin k, (s (f i) : ℝ) / ((∑ c : Fin m, s c : ℕ) : ℝ) := rfl

@[simp]
theorem distinctHouseholdsProb_zero {m : ℕ} (s : Fin m → ℕ) :
    distinctHouseholdsProb s 0 = 1 := by
  simp [distinctHouseholdsProb]

theorem distinctHouseholdsProb_nonneg {m : ℕ} (s : Fin m → ℕ) (k : ℕ) :
    0 ≤ distinctHouseholdsProb s k := by
  refine Finset.sum_nonneg fun f _ ↦ Finset.prod_nonneg fun i _ ↦ ?_
  positivity

/-- When every household has size `1` (`N_u` singleton households) and `k ≤ N_u`,
`distinctHouseholdsProb` reduces to `distinctContactsProb N_u k`. -/
theorem distinctHouseholdsProb_const_one {N_u k : ℕ} (hk : k ≤ N_u) :
    distinctHouseholdsProb (fun _ : Fin N_u ↦ 1) k = distinctContactsProb N_u k := by
  rcases Nat.eq_zero_or_pos N_u with rfl | hN
  · obtain rfl : k = 0 := Nat.le_zero.mp hk
    simp
  · have hN_ne : (N_u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hsum : (∑ _c : Fin N_u, (1 : ℕ)) = N_u := by simp
    simp only [distinctHouseholdsProb, hsum, Nat.cast_one, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.sum_const, nsmul_eq_mul, Fintype.card_embedding_eq,
      distinctContactsProb]
    have hdesc : (N_u.descFactorial k : ℝ) = ∏ j ∈ Finset.range k, ((N_u : ℝ) - (j : ℝ)) := by
      clear hsum hN_ne hN
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k ≤ N_u := Nat.le_of_succ_le hk
        rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih hk',
          Nat.cast_sub hk', mul_comm]
    have hNk : (N_u : ℝ) ^ k = ∏ _j ∈ Finset.range k, (N_u : ℝ) := by simp
    rw [div_pow, one_pow, mul_one_div, hdesc, hNk, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    field_simp [hN_ne]

theorem distinctHouseholdsProb_le_one {m : ℕ} (s : Fin m → ℕ) {k : ℕ}
    (hN : 0 < ∑ c : Fin m, s c) :
    distinctHouseholdsProb s k ≤ 1 := by
  set N_u : ℕ := ∑ c : Fin m, s c
  let w : Fin m → ℝ := fun c ↦ (s c : ℝ) / (N_u : ℝ)
  have hw0 : ∀ c, 0 ≤ w c := fun c ↦ by positivity
  have hN_ne : (N_u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hwsum : ∑ c : Fin m, w c = 1 := by
    simp only [w, ← Finset.sum_div]
    rw [show (∑ x : Fin m, (s x : ℝ)) = (N_u : ℝ) by simp [N_u]]
    exact div_self hN_ne
  have hfull : ∑ f : Fin k → Fin m, ∏ i : Fin k, w (f i) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin k) (c : Fin m) ↦ w c)]
    simp [hwsum]
  have hinj : distinctHouseholdsProb s k =
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin m ↦ Function.Injective f),
        ∏ i : Fin k, w (f i) := by
    rw [distinctHouseholdsProb]
    symm
    refine Finset.sum_bij (fun f hf ↦ ⟨f, (Finset.mem_filter.mp hf).2⟩) ?_ ?_ ?_ ?_
    · intro f _; exact Finset.mem_univ _
    · intro f₁ _ f₂ _ h
      exact congrArg DFunLike.coe h
    · intro e _
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩, rfl⟩
    · intro f _; rfl
  rw [hinj, ← hfull]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun f _ _ ↦ Finset.prod_nonneg fun i _ ↦ hw0 (f i))

/-- Household birthday-problem non-collision lower bound (`Paper.tex:225`):
`1 - k(k - 1)/2 * ∑ c, (s c / N_u)^2 ≤ distinctHouseholdsProb s k`. -/
theorem one_sub_sum_sq_le_distinctHouseholdsProb {m : ℕ} (s : Fin m → ℕ)
    (hN : 0 < ∑ c : Fin m, s c) (k : ℕ) :
    1 - ((k : ℝ) * ((k : ℝ) - 1)) / 2 *
        ∑ c : Fin m, ((s c : ℝ) / ((∑ j : Fin m, s j : ℕ) : ℝ)) ^ 2 ≤
      distinctHouseholdsProb s k := by
  set N_u : ℕ := ∑ c : Fin m, s c
  let w : Fin m → ℝ := fun c ↦ (s c : ℝ) / (N_u : ℝ)
  have hw0 : ∀ c, 0 ≤ w c := fun c ↦ by positivity
  have hN_ne : (N_u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hwsum : ∑ c : Fin m, w c = 1 := by
    simp only [w, ← Finset.sum_div]
    rw [show (∑ x : Fin m, (s x : ℝ)) = (N_u : ℝ) by simp [N_u]]
    exact div_self hN_ne
  have hfull : ∑ f : Fin k → Fin m, ∏ i : Fin k, w (f i) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin k) (c : Fin m) ↦ w c)]
    simp [hwsum]
  have hinj : distinctHouseholdsProb s k =
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin m ↦ Function.Injective f),
        ∏ i : Fin k, w (f i) := by
    rw [distinctHouseholdsProb]
    symm
    refine Finset.sum_bij (fun f hf ↦ ⟨f, (Finset.mem_filter.mp hf).2⟩) ?_ ?_ ?_ ?_
    · intro f _; exact Finset.mem_univ _
    · intro f₁ _ f₂ _ h; exact congrArg DFunLike.coe h
    · intro e _; exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩, rfl⟩
    · intro f _; rfl
  have hsplit : ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin m ↦ Function.Injective f),
        ∏ i : Fin k, w (f i) +
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin m ↦ ¬ Function.Injective f),
        ∏ i : Fin k, w (f i) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, hfull]
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2)
  have hsub : Finset.univ.filter (fun f : Fin k → Fin m ↦ ¬ Function.Injective f) ⊆
      pairs.biUnion (fun p ↦ Finset.univ.filter (fun f : Fin k → Fin m ↦ f p.1 = f p.2)) := by
    intro f hf
    have hnot : ¬ Function.Injective f := (Finset.mem_filter.mp hf).2
    rw [Function.Injective] at hnot
    push Not at hnot
    rcases hnot with ⟨i, j, hij, hne⟩
    rw [Finset.mem_biUnion]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
    · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm⟩⟩
  have hbi : ∑ f ∈ pairs.biUnion
        (fun p ↦ Finset.univ.filter (fun f : Fin k → Fin m ↦ f p.1 = f p.2)),
        ∏ i : Fin k, w (f i) ≤
      ∑ p ∈ pairs, ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin m ↦ f p.1 = f p.2),
        ∏ i : Fin k, w (f i) := by
    refine Finset.induction_on pairs (by simp) fun p s hp ih ↦ ?_
    rw [Finset.biUnion_insert, Finset.sum_insert hp]
    have hunion := Finset.sum_union_inter
      (s₁ := Finset.univ.filter (fun f : Fin k → Fin m ↦ f p.1 = f p.2))
      (s₂ := s.biUnion (fun q ↦ Finset.univ.filter (fun f : Fin k → Fin m ↦ f q.1 = f q.2)))
      (f := fun f ↦ ∏ i : Fin k, w (f i))
    have hinter_nonneg : 0 ≤ ∑ f ∈
        Finset.univ.filter (fun f : Fin k → Fin m ↦ f p.1 = f p.2) ∩
        s.biUnion (fun q ↦ Finset.univ.filter (fun f : Fin k → Fin m ↦ f q.1 = f q.2)),
        ∏ i : Fin k, w (f i) :=
      Finset.sum_nonneg fun f _ ↦ Finset.prod_nonneg fun i _ ↦ hw0 (f i)
    linarith
  have hpair_eq : ∀ p ∈ pairs,
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin m ↦ f p.1 = f p.2),
        ∏ i : Fin k, w (f i) = ∑ c : Fin m, w c ^ 2 := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : p.1 ≠ p.2 := ne_of_lt hlt
    have hbyc : ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin m ↦ f p.1 = f p.2),
          ∏ i : Fin k, w (f i) =
        ∑ c : Fin m,
          ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin m ↦ f p.1 = c ∧ f p.2 = c),
            ∏ i : Fin k, w (f i) := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun f : Fin k → Fin m ↦ f p.1 = f p.2))
        (t := (Finset.univ : Finset (Fin m)))
        (g := fun f ↦ f p.1) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      congr 1
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.trans h2.symm, h1⟩⟩
    rw [hbyc]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    let g : Fin k → Fin m → ℝ :=
      fun i d ↦ if i = p.1 ∨ i = p.2 then (if d = c then w c else 0) else w d
    have hfilt : ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin m ↦ f p.1 = c ∧ f p.2 = c),
          ∏ i : Fin k, w (f i) =
        ∑ f : Fin k → Fin m, ∏ i : Fin k, g i (f i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      by_cases hfc : f p.1 = c ∧ f p.2 = c
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hfc h]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases h1 : i = p.1
        · subst h1; simp [g, hfc.1]
        · by_cases h2 : i = p.2
          · subst h2; simp [g, hfc.2]
          · simp [g, h1, h2]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfc]
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ (if f p.1 = c then p.2 else p.1)) ?_
        by_cases h1 : f p.1 = c
        · have h2 : f p.2 ≠ c := fun h2 ↦ hfc ⟨h1, h2⟩
          simp [g, h1, h2]
        · simp [g, h1]
    rw [hfilt, ← Fintype.prod_sum]
    have hprod_eq : (∏ i : Fin k, ∑ d : Fin m, g i d) =
        ∏ i : Fin k, if i = p.1 ∨ i = p.2 then w c else 1 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases h : i = p.1 ∨ i = p.2
      · simp [g, h]
      · simp [g, h, hwsum]
    rw [hprod_eq, Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one]
    have hcard2 : (Finset.univ.filter (fun i : Fin k ↦ i = p.1 ∨ i = p.2)).card = 2 := by
      have heq : Finset.univ.filter (fun i : Fin k ↦ i = p.1 ∨ i = p.2) = {p.1, p.2} := by
        ext i; simp
      rw [heq, Finset.card_pair hne]
    rw [hcard2]
  have hcards : (pairs.card : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    let pairs2 : Finset (Fin k × Fin k) := Finset.univ.filter (fun p : Fin k × Fin k ↦ p.2 < p.1)
    have hdisj : Disjoint pairs pairs2 := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact absurd (lt_trans h1 h2) (lt_irrefl _)
    have hunion : pairs ∪ pairs2 = Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 ≠ p.2) := by
      ext p
      simp only [pairs, pairs2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ne_iff_lt_or_gt.symm
    have hcard_swap : pairs2.card = pairs.card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro p₁ _ p₂ _ h
        ext <;> simp_all [Prod.ext_iff]
      · intro q hq
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩,
          rfl⟩
    have hne_card : (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 ≠ p.2)).card + k = k * k := by
      have hdiag : (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 = p.2)).card = k := by
        calc
          (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 = p.2)).card
            = (Finset.univ : Finset (Fin k)).card := by
              refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro p₁ hp₁ p₂ hp₂ h
                exact Prod.ext h ((Finset.mem_filter.mp hp₁).2.symm.trans
                  (h.trans (Finset.mem_filter.mp hp₂).2))
              · intro i _
                exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          _ = k := by simp
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k × Fin k))) (p := fun p ↦ p.1 ≠ p.2)
      have hnotne : Finset.univ.filter (fun p : Fin k × Fin k ↦ ¬ p.1 ≠ p.2) =
          Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 = p.2) := by
        ext p; simp
      rw [hnotne, hdiag] at hpart
      have huniv : (Finset.univ : Finset (Fin k × Fin k)).card = k * k := by simp
      omega
    have h2 : 2 * pairs.card + k = k * k := by
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, hcard_swap] at this
      omega
    have h2r : 2 * (pairs.card : ℝ) + (k : ℝ) = (k : ℝ) * (k : ℝ) := by exact_mod_cast h2
    linarith
  have hbad_le : ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin m ↦ ¬ Function.Injective f),
        ∏ i : Fin k, w (f i) ≤
      ((k : ℝ) * ((k : ℝ) - 1)) / 2 * ∑ c : Fin m, w c ^ 2 := by
    calc
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin m ↦ ¬ Function.Injective f),
          ∏ i : Fin k, w (f i)
        ≤ ∑ f ∈ pairs.biUnion
            (fun p ↦ Finset.univ.filter (fun f : Fin k → Fin m ↦ f p.1 = f p.2)),
            ∏ i : Fin k, w (f i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun f _ _ ↦ Finset.prod_nonneg fun i _ ↦ hw0 (f i))
      _ ≤ ∑ p ∈ pairs,
            ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin m ↦ f p.1 = f p.2),
              ∏ i : Fin k, w (f i) := hbi
      _ = ∑ _p ∈ pairs, ∑ c : Fin m, w c ^ 2 := Finset.sum_congr rfl hpair_eq
      _ = (pairs.card : ℝ) * ∑ c : Fin m, w c ^ 2 := by simp
      _ = ((k : ℝ) * ((k : ℝ) - 1)) / 2 * ∑ c : Fin m, w c ^ 2 := by rw [hcards]
  rw [hinj]
  linarith

/-- Household birthday-problem lower bound when every household has at most `n_c` unvaccinated
children (`Paper.tex:225`): `1 - n_c k (k - 1) / (2 N_u) ≤ distinctHouseholdsProb s k`. -/
theorem one_sub_mul_div_le_distinctHouseholdsProb {m n_c : ℕ} (s : Fin m → ℕ)
    (hs : ∀ c : Fin m, s c ≤ n_c) (hN : 0 < ∑ c : Fin m, s c) (k : ℕ) :
    1 - ((n_c : ℝ) * ((k : ℝ) * ((k : ℝ) - 1))) / (2 * ((∑ c : Fin m, s c : ℕ) : ℝ)) ≤
      distinctHouseholdsProb s k := by
  set N_u : ℕ := ∑ c : Fin m, s c
  have hN_pos : (0 : ℝ) < N_u := Nat.cast_pos.mpr hN
  have hN_ne : (N_u : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hsum_sq : ∑ c : Fin m, ((s c : ℝ) / (N_u : ℝ)) ^ 2 ≤ (n_c : ℝ) / (N_u : ℝ) := by
    calc
      ∑ c : Fin m, ((s c : ℝ) / (N_u : ℝ)) ^ 2
        = (∑ c : Fin m, (s c : ℝ) * (s c : ℝ)) / (N_u : ℝ) ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          ring
      _ ≤ (∑ c : Fin m, (n_c : ℝ) * (s c : ℝ)) / (N_u : ℝ) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          refine Finset.sum_le_sum fun c _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hs c)) (Nat.cast_nonneg _)
      _ = (n_c : ℝ) / (N_u : ℝ) := by
          rw [← Finset.mul_sum]
          have hNu : ∑ c : Fin m, (s c : ℝ) = (N_u : ℝ) := by simp [N_u]
          rw [hNu]
          field_simp [hN_ne]
  have hkk : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
      nlinarith
  have hmul : ((k : ℝ) * ((k : ℝ) - 1)) / 2 * ∑ c : Fin m, ((s c : ℝ) / (N_u : ℝ)) ^ 2 ≤
      ((n_c : ℝ) * ((k : ℝ) * ((k : ℝ) - 1))) / (2 * (N_u : ℝ)) := by
    calc
      ((k : ℝ) * ((k : ℝ) - 1)) / 2 * ∑ c : Fin m, ((s c : ℝ) / (N_u : ℝ)) ^ 2
        ≤ ((k : ℝ) * ((k : ℝ) - 1)) / 2 * ((n_c : ℝ) / (N_u : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_sq (by positivity)
      _ = ((n_c : ℝ) * ((k : ℝ) * ((k : ℝ) - 1))) / (2 * (N_u : ℝ)) := by ring
  linarith [one_sub_sum_sq_le_distinctHouseholdsProb s hN k]

/-- Asymptotic household non-collision (`Paper.tex:225`): if class sizes stay bounded by `n_c`
and `k_t = o(√N_{u,t})` (expressed as `k_t^2 / N_{u,t} → 0`), then the probability that the first
`k_t` global contacts hit distinct households converges to `1`. -/
theorem tendsto_distinctHouseholdsProb_of_isLittleO {n_c : ℕ} {m k : ℕ → ℕ}
    {s : ∀ t : ℕ, Fin (m t) → ℕ} (hs : ∀ t c, s t c ≤ n_c)
    (hN : ∀ t, 0 < ∑ c : Fin (m t), s t c)
    (hk : Tendsto (fun t : ℕ ↦ (k t : ℝ) ^ 2 / ((∑ c : Fin (m t), s t c : ℕ) : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun t : ℕ ↦ distinctHouseholdsProb (s t) (k t)) atTop (𝓝 1) := by
  have hlower : Tendsto (fun t : ℕ ↦
      1 - ((n_c : ℝ) * ((k t : ℝ) * ((k t : ℝ) - 1))) /
        (2 * ((∑ c : Fin (m t), s t c : ℕ) : ℝ))) atTop (𝓝 1) := by
    have hratio : Tendsto (fun t : ℕ ↦
        ((n_c : ℝ) / 2) * ((k t : ℝ) ^ 2 / ((∑ c : Fin (m t), s t c : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      simpa using hk.const_mul ((n_c : ℝ) / 2)
    have hlow : Tendsto (fun t : ℕ ↦
        1 - ((n_c : ℝ) / 2) * ((k t : ℝ) ^ 2 / ((∑ c : Fin (m t), s t c : ℕ) : ℝ)))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hratio
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
    · intro t
      have hNt : (0 : ℝ) < ((∑ c : Fin (m t), s t c : ℕ) : ℝ) := Nat.cast_pos.mpr (hN t)
      have hkk : (k t : ℝ) * ((k t : ℝ) - 1) ≤ (k t : ℝ) ^ 2 := by
        have hk0 : (0 : ℝ) ≤ k t := Nat.cast_nonneg _
        nlinarith
      have hle : ((n_c : ℝ) * ((k t : ℝ) * ((k t : ℝ) - 1))) /
            (2 * ((∑ c : Fin (m t), s t c : ℕ) : ℝ)) ≤
          ((n_c : ℝ) / 2) * ((k t : ℝ) ^ 2 / ((∑ c : Fin (m t), s t c : ℕ) : ℝ)) := by
        rw [show ((n_c : ℝ) / 2) * ((k t : ℝ) ^ 2 / ((∑ c : Fin (m t), s t c : ℕ) : ℝ)) =
            ((n_c : ℝ) * (k t : ℝ) ^ 2) / (2 * ((∑ c : Fin (m t), s t c : ℕ) : ℝ)) by ring]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hkk (Nat.cast_nonneg _)
      linarith
    · intro t
      have hkk : 0 ≤ (k t : ℝ) * ((k t : ℝ) - 1) := by
        rcases Nat.eq_zero_or_pos (k t) with h0 | hkpos
        · simp [h0]
        · have hk1 : (1 : ℝ) ≤ k t := Nat.one_le_cast.mpr hkpos
          nlinarith
      have hnonneg : 0 ≤ ((n_c : ℝ) * ((k t : ℝ) * ((k t : ℝ) - 1))) /
          (2 * ((∑ c : Fin (m t), s t c : ℕ) : ℝ)) := by positivity
      linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds
    (fun t ↦ one_sub_mul_div_le_distinctHouseholdsProb (s t) (hs t) (hN t) (k t))
    (fun t ↦ distinctHouseholdsProb_le_one (s t) (hN t))

/-! ### 4. Approximating Galton–Watson offspring measure and PGF (`Eq. qbar`) -/

/-- The unvaccinated probability `u(v, \pi) = (1 - v) / (1 - \pi)` clamped to `unitInterval`,
agreeing with `unvaccClassProb v pi` whenever `\pi ≤ v ≤ 1` and `\pi < 1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def unvaccClassUnitInterval (v pi : ℝ) : unitInterval :=
  ⟨max 0 (min 1 (unvaccClassProb v pi)),
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩⟩

theorem unvaccClassUnitInterval_val_of_mem_Icc {v pi : ℝ} (h0 : 0 ≤ unvaccClassProb v pi)
    (h1 : unvaccClassProb v pi ≤ 1) :
    (unvaccClassUnitInterval v pi : ℝ) = unvaccClassProb v pi := by
  simp [unvaccClassUnitInterval, min_eq_right h1, max_eq_right h0]

theorem unvaccClassUnitInterval_val_of_le {v pi : ℝ} (hv : v ≤ 1) (hpi : pi < 1)
    (hpiv : pi ≤ v) :
    (unvaccClassUnitInterval v pi : ℝ) = unvaccClassProb v pi :=
  unvaccClassUnitInterval_val_of_mem_Icc
    (div_nonneg (sub_nonneg.mpr hv) (sub_pos.mpr hpi).le)
    (unvaccClassProb_le_one hpi hpiv)

theorem unvaccClassUnitInterval_ne_zero {v pi : ℝ} (hv : v < 1) (hpi : pi < 1)
    (hpiv : pi ≤ v) :
    unvaccClassUnitInterval v pi ≠ 0 := by
  intro h
  have hval : (unvaccClassUnitInterval v pi : ℝ) = 0 := congrArg Subtype.val h
  rw [unvaccClassUnitInterval_val_of_le hv.le hpi hpiv] at hval
  exact (ne_of_gt (unvaccClassProb_pos hv hpi)) hval

/-- Approximating Galton–Watson offspring distribution (`Paper.tex:223, 234`): the compound sum of
`K ~ \bar{\pi}` independent `Poisson(\lambda_G (1 - v))` global class-infection counts. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gwOffspringMeasure (n_c : ℕ) (lamG v pi : ℝ) : Measure ℕ :=
  ProbabilityTheory.compoundRandomSumMeasure
    (sizeBiasedClassMeasure n_c (unvaccClassUnitInterval v pi))
    (ProbabilityTheory.poissonMeasure (Real.toNNReal (lamG * (1 - v))))

theorem gwOffspringMeasure_def (n_c : ℕ) (lamG v pi : ℝ) :
    gwOffspringMeasure n_c lamG v pi =
      ProbabilityTheory.compoundRandomSumMeasure
        (sizeBiasedClassMeasure n_c (unvaccClassUnitInterval v pi))
        (ProbabilityTheory.poissonMeasure (Real.toNNReal (lamG * (1 - v)))) := rfl

theorem isProbabilityMeasure_gwOffspringMeasure {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v pi : ℝ}
    (hv : v < 1) (hpi : pi < 1) (hpiv : pi ≤ v) :
    IsProbabilityMeasure (gwOffspringMeasure n_c lamG v pi) := by
  have : IsProbabilityMeasure (sizeBiasedClassMeasure n_c (unvaccClassUnitInterval v pi)) :=
    isProbabilityMeasure_sizeBiasedClassMeasure hn (unvaccClassUnitInterval_ne_zero hv hpi hpiv)
  rw [gwOffspringMeasure]
  infer_instance

private lemma hasFiniteOffspringMean_poissonMeasure (r : ℝ≥0) :
    ProbabilityTheory.HasFiniteOffspringMean (ProbabilityTheory.poissonMeasure r) :=
  { toIsProbabilityMeasure := inferInstance
    integrable_natCast := by
      simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one }

theorem hasFiniteOffspringMean_gwOffspringMeasure {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v pi : ℝ}
    (hv : v < 1) (hpi : pi < 1) (hpiv : pi ≤ v) :
    ProbabilityTheory.HasFiniteOffspringMean (gwOffspringMeasure n_c lamG v pi) := by
  have : ProbabilityTheory.HasFiniteOffspringMean
      (sizeBiasedClassMeasure n_c (unvaccClassUnitInterval v pi)) :=
    hasFiniteOffspringMean_sizeBiasedClassMeasure hn
      (unvaccClassUnitInterval_ne_zero hv hpi hpiv)
  have : ProbabilityTheory.HasFiniteOffspringMean
      (ProbabilityTheory.poissonMeasure (Real.toNNReal (lamG * (1 - v)))) :=
    hasFiniteOffspringMean_poissonMeasure _
  rw [gwOffspringMeasure]
  infer_instance

/-- Closed-form probability generating function of `gwOffspringMeasure` (`Paper.tex:242`):
`G(s) = (1 - u + u e^{-\lambda_G (1 - v) (1 - s)})^{n_c - 1} e^{-\lambda_G (1 - v) (1 - s)}`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gwPGF (n_c : ℕ) (lamG v pi s : ℝ) : ℝ :=
  (1 - unvaccClassProb v pi + unvaccClassProb v pi * Real.exp (-lamG * (1 - v) * (1 - s))) ^
      (n_c - 1) *
    Real.exp (-lamG * (1 - v) * (1 - s))

theorem gwPGF_def (n_c : ℕ) (lamG v pi s : ℝ) :
    gwPGF n_c lamG v pi s =
      (1 - unvaccClassProb v pi + unvaccClassProb v pi * Real.exp (-lamG * (1 - v) * (1 - s))) ^
          (n_c - 1) *
        Real.exp (-lamG * (1 - v) * (1 - s)) := rfl

@[simp]
theorem gwPGF_one (n_c : ℕ) (lamG v pi : ℝ) :
    gwPGF n_c lamG v pi 1 = 1 := by
  simp [gwPGF]

theorem gwPGF_pos {n_c : ℕ} {lamG v pi : ℝ} (hv : v ≤ 1) (hpi : pi < 1) (hpiv : pi ≤ v)
    (s : ℝ) :
    0 < gwPGF n_c lamG v pi s := by
  have hu0 : 0 ≤ unvaccClassProb v pi :=
    div_nonneg (sub_nonneg.mpr hv) (sub_pos.mpr hpi).le
  have hu1 : unvaccClassProb v pi ≤ 1 := unvaccClassProb_le_one hpi hpiv
  have hexp : 0 < Real.exp (-lamG * (1 - v) * (1 - s)) := Real.exp_pos _
  have hbase : 0 < 1 - unvaccClassProb v pi +
      unvaccClassProb v pi * Real.exp (-lamG * (1 - v) * (1 - s)) := by
    rcases eq_or_lt_of_le hu0 with heq | hpos
    · rw [← heq]
      linarith
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hu1) (mul_pos hpos hexp)
  rw [gwPGF]
  positivity

/-- Evaluation of the PGF of `gwOffspringMeasure` for `s ∈ [-1, 1]` (`Paper.tex:238–242`). -/
theorem pgf_gwOffspringMeasure {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v pi s : ℝ}
    (hlam : 0 ≤ lamG) (hv : v < 1) (hpi : pi < 1) (hpiv : pi ≤ v)
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    TauCeti.Probability.pgf id (gwOffspringMeasure n_c lamG v pi) s =
      gwPGF n_c lamG v pi s := by
  set u₀ := unvaccClassUnitInterval v pi
  set r := Real.toNNReal (lamG * (1 - v))
  have hu₀_ne : u₀ ≠ 0 := unvaccClassUnitInterval_ne_zero hv hpi hpiv
  have hu₀_val : (u₀ : ℝ) = unvaccClassProb v pi :=
    unvaccClassUnitInterval_val_of_le hv.le hpi hpiv
  have : IsProbabilityMeasure (sizeBiasedClassMeasure n_c u₀) :=
    isProbabilityMeasure_sizeBiasedClassMeasure hn hu₀_ne
  have hr_val : (r : ℝ) = lamG * (1 - v) :=
    Real.coe_toNNReal _ (mul_nonneg hlam (sub_nonneg.mpr hv.le))
  rw [gwOffspringMeasure, ProbabilityTheory.pgf_compoundRandomSumMeasure _ _ hs,
    TauCeti.Probability.pgf_poissonMeasure, pgf_sizeBiasedClassMeasure hn hu₀_ne,
    hu₀_val, hr_val, gwPGF]
  have hexp : (lamG * (1 - v)) * (s - 1) = -lamG * (1 - v) * (1 - s) := by ring
  rw [hexp]

/-- The offspring mean of `gwOffspringMeasure` equals the household reproduction number
`R_{*,e}(v, \pi)` (`Paper.tex:182, 249`). -/
theorem offspringMean_gwOffspringMeasure {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v pi : ℝ}
    (hlam : 0 ≤ lamG) (hv : v < 1) (hpi : pi < 1) (hpiv : pi ≤ v) :
    ProbabilityTheory.offspringMean (gwOffspringMeasure n_c lamG v pi) =
      householdR0 n_c lamG v pi := by
  set u₀ := unvaccClassUnitInterval v pi
  set r := Real.toNNReal (lamG * (1 - v))
  have hu₀_ne : u₀ ≠ 0 := unvaccClassUnitInterval_ne_zero hv hpi hpiv
  have hu₀_val : (u₀ : ℝ) = unvaccClassProb v pi :=
    unvaccClassUnitInterval_val_of_le hv.le hpi hpiv
  have : ProbabilityTheory.HasFiniteOffspringMean (sizeBiasedClassMeasure n_c u₀) :=
    hasFiniteOffspringMean_sizeBiasedClassMeasure hn hu₀_ne
  have : ProbabilityTheory.HasFiniteOffspringMean (ProbabilityTheory.poissonMeasure r) :=
    hasFiniteOffspringMean_poissonMeasure r
  have hr_val : (r : ℝ) = lamG * (1 - v) :=
    Real.coe_toNNReal _ (mul_nonneg hlam (sub_nonneg.mpr hv.le))
  rw [gwOffspringMeasure, ProbabilityTheory.offspringMean_compoundRandomSumMeasure,
    offspringMean_sizeBiasedClassMeasure hn hu₀_ne, hu₀_val,
    ProbabilityTheory.offspringMean_def, TauCeti.Probability.integral_natCast_poissonMeasure,
    hr_val, householdR0_def]
  ring

/-! ### 5. Extinction probability `\bar{q}` and escape probabilities `p_{me}`, `p_{wm}` -/

/-- Extinction probability `\bar{q}(v, \pi)` of the approximating Galton–Watson process initiated
by a uniformly chosen unvaccinated child (`Paper.tex:234–249`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def barQ (n_c : ℕ) (lamG v pi : ℝ) : ℝ :=
  ProbabilityTheory.gwExtinctionProb (gwOffspringMeasure n_c lamG v pi)

theorem barQ_def (n_c : ℕ) (lamG v pi : ℝ) :
    barQ n_c lamG v pi =
      ProbabilityTheory.gwExtinctionProb (gwOffspringMeasure n_c lamG v pi) := rfl

theorem barQ_mem_Icc {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v pi : ℝ} (hv : v < 1) (hpi : pi < 1)
    (hpiv : pi ≤ v) :
    barQ n_c lamG v pi ∈ Set.Icc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure (gwOffspringMeasure n_c lamG v pi) :=
    isProbabilityMeasure_gwOffspringMeasure hn hv hpi hpiv
  exact ProbabilityTheory.gwExtinctionProb_mem_Icc _

/-- `\bar{q}` satisfies the fixed-point equation `\bar{q} = G(\bar{q})` (`Paper.tex:247`). -/
theorem gwPGF_barQ {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v pi : ℝ} (hlam : 0 ≤ lamG) (hv : v < 1)
    (hpi : pi < 1) (hpiv : pi ≤ v) :
    gwPGF n_c lamG v pi (barQ n_c lamG v pi) = barQ n_c lamG v pi := by
  have : IsProbabilityMeasure (gwOffspringMeasure n_c lamG v pi) :=
    isProbabilityMeasure_gwOffspringMeasure hn hv hpi hpiv
  have hmem : barQ n_c lamG v pi ∈ Set.Icc (-1 : ℝ) 1 :=
    Set.Icc_subset_Icc (by norm_num) le_rfl (barQ_mem_Icc (lamG := lamG) hn hv hpi hpiv)
  rw [← pgf_gwOffspringMeasure hn hlam hv hpi hpiv hmem, barQ,
    ProbabilityTheory.pgf_gwExtinctionProb]

/-- `\bar{q}` is the least solution in `[0, 1]` of `G(q) = q` (`Paper.tex:249`). -/
theorem isLeast_barQ {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v pi : ℝ} (hlam : 0 ≤ lamG) (hv : v < 1)
    (hpi : pi < 1) (hpiv : pi ≤ v) :
    IsLeast {q ∈ Set.Icc (0 : ℝ) 1 | gwPGF n_c lamG v pi q = q} (barQ n_c lamG v pi) := by
  have : IsProbabilityMeasure (gwOffspringMeasure n_c lamG v pi) :=
    isProbabilityMeasure_gwOffspringMeasure hn hv hpi hpiv
  have hset : {q ∈ Set.Icc (0 : ℝ) 1 | gwPGF n_c lamG v pi q = q} =
      {q ∈ Set.Icc (0 : ℝ) 1 |
        TauCeti.Probability.pgf id (gwOffspringMeasure n_c lamG v pi) q = q} := by
    ext q
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro hq
    have hq' : q ∈ Set.Icc (-1 : ℝ) 1 := Set.Icc_subset_Icc (by norm_num) le_rfl hq
    rw [pgf_gwOffspringMeasure hn hlam hv hpi hpiv hq']
  rw [hset]
  exact ProbabilityTheory.isLeast_gwExtinctionProb _

private lemma gwOffspringMeasure_real_singleton_one_lt_one {n_c : ℕ} (hn : 1 ≤ n_c)
    {lamG v pi : ℝ} (hlam : 0 < lamG) (hv : v < 1) (hpi : pi < 1) (hpiv : pi ≤ v) :
    (gwOffspringMeasure n_c lamG v pi).real {1} < 1 := by
  set μ := gwOffspringMeasure n_c lamG v pi
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gwOffspringMeasure hn hv hpi hpiv
  have h0_pos : 0 < μ.real {0} := by
    rw [← TauCeti.Probability.pgf_zero μ,
      pgf_gwOffspringMeasure hn (le_of_lt hlam) hv hpi hpiv ⟨by norm_num, zero_le_one⟩]
    exact gwPGF_pos hv.le hpi hpiv 0
  have hdisj : Disjoint ({0} : Set ℕ) {1} := by simp
  have hunion : μ.real ({0} ∪ {1}) ≤ 1 := by
    calc
      μ.real ({0} ∪ {1}) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
  rw [measureReal_union hdisj (measurableSet_singleton 1)] at hunion
  linarith

/-- Subcritical/critical extinction certainty (`Paper.tex:249`): `\bar{q}(v, \pi) = 1` if and
only if `R_{*,e}(v, \pi) ≤ 1`. -/
theorem barQ_eq_one_iff {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v pi : ℝ} (hlam : 0 < lamG) (hv : v < 1)
    (hpi : pi < 1) (hpiv : pi ≤ v) :
    barQ n_c lamG v pi = 1 ↔ householdR0 n_c lamG v pi ≤ 1 := by
  set μ := gwOffspringMeasure n_c lamG v pi
  have : ProbabilityTheory.HasFiniteOffspringMean μ :=
    hasFiniteOffspringMean_gwOffspringMeasure hn hv hpi hpiv
  have hmean : ProbabilityTheory.offspringMean μ = householdR0 n_c lamG v pi :=
    offspringMean_gwOffspringMeasure hn (le_of_lt hlam) hv hpi hpiv
  constructor
  · intro hq1
    by_contra hgt
    push Not at hgt
    have : ProbabilityTheory.IsSupercriticalOffspring μ :=
      (ProbabilityTheory.isSupercriticalOffspring_iff μ).mpr ⟨inferInstance, hmean ▸ hgt⟩
    have hlt := ProbabilityTheory.gwExtinctionProb_lt_one_of_isSupercriticalOffspring μ
    rw [← barQ_def] at hlt
    linarith
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have : ProbabilityTheory.IsSubcriticalOffspring μ :=
        (ProbabilityTheory.isSubcriticalOffspring_iff μ).mpr ⟨inferInstance, hmean ▸ hlt⟩
      exact ProbabilityTheory.gwExtinctionProb_eq_one_of_isSubcriticalOffspring μ
    · have : ProbabilityTheory.IsCriticalOffspring μ :=
        (ProbabilityTheory.isCriticalOffspring_iff μ).mpr ⟨inferInstance, hmean ▸ heq⟩
      exact ProbabilityTheory.gwExtinctionProb_eq_one_of_isCriticalOffspring μ
        (gwOffspringMeasure_real_singleton_one_lt_one hn hlam hv hpi hpiv)

/-- Supercritical strict sub-unity (`Paper.tex:249`): `\bar{q}(v, \pi) < 1` if and only if
`1 < R_{*,e}(v, \pi)`. -/
theorem barQ_lt_one_iff {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v pi : ℝ} (hlam : 0 < lamG) (hv : v < 1)
    (hpi : pi < 1) (hpiv : pi ≤ v) :
    barQ n_c lamG v pi < 1 ↔ 1 < householdR0 n_c lamG v pi := by
  have hle : barQ n_c lamG v pi ≤ 1 := (barQ_mem_Icc (lamG := lamG) hn hv hpi hpiv).2
  constructor
  · intro hlt
    by_contra hR
    push Not at hR
    have h1 := (barQ_eq_one_iff hn hlam hv hpi hpiv).mpr hR
    linarith
  · intro hgt
    refine lt_of_le_of_ne hle ?_
    intro h1
    have hR := (barQ_eq_one_iff hn hlam hv hpi hpiv).mp h1
    linarith

/-- Probability `p_{me}(v, \pi) = \exp(-\lambda_G (1 - v) (1 - \bar{q}(v, \pi)))` that a
medically exempt child in a mandate school avoids infection (`Paper.tex:255`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def pMe (n_c : ℕ) (lamG v pi : ℝ) : ℝ :=
  Real.exp (-lamG * (1 - v) * (1 - barQ n_c lamG v pi))

theorem pMe_def (n_c : ℕ) (lamG v pi : ℝ) :
    pMe n_c lamG v pi = Real.exp (-lamG * (1 - v) * (1 - barQ n_c lamG v pi)) := rfl

theorem pMe_mem_Ioc {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v pi : ℝ} (hlam : 0 ≤ lamG) (hv : v < 1)
    (hpi : pi < 1) (hpiv : pi ≤ v) :
    pMe n_c lamG v pi ∈ Set.Ioc (0 : ℝ) 1 := by
  have hq : barQ n_c lamG v pi ≤ 1 := (barQ_mem_Icc (lamG := lamG) hn hv hpi hpiv).2
  have hexp : -lamG * (1 - v) * (1 - barQ n_c lamG v pi) ≤ 0 := by
    have h1v : 0 ≤ 1 - v := sub_nonneg.mpr hv.le
    have h1q : 0 ≤ 1 - barQ n_c lamG v pi := sub_nonneg.mpr hq
    have hprod : 0 ≤ lamG * (1 - v) * (1 - barQ n_c lamG v pi) := by positivity
    linarith
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr hexp⟩

theorem pMe_eq_one_iff {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v pi : ℝ} (hlam : 0 < lamG) (hv : v < 1)
    (hpi : pi < 1) (hpiv : pi ≤ v) :
    pMe n_c lamG v pi = 1 ↔ householdR0 n_c lamG v pi ≤ 1 := by
  have hlam_ne : lamG ≠ 0 := ne_of_gt hlam
  have h1v_ne : 1 - v ≠ 0 := ne_of_gt (sub_pos.mpr hv)
  rw [pMe, Real.exp_eq_one_iff, ← barQ_eq_one_iff hn hlam hv hpi hpiv]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · exfalso
      rcases mul_eq_zero.mp h1 with hlam0 | hv0
      · exact hlam_ne (neg_eq_zero.mp hlam0)
      · exact h1v_ne hv0
    · linarith
  · intro h
    rw [h]
    ring

theorem pMe_lt_one_iff {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v pi : ℝ} (hlam : 0 < lamG) (hv : v < 1)
    (hpi : pi < 1) (hpiv : pi ≤ v) :
    pMe n_c lamG v pi < 1 ↔ 1 < householdR0 n_c lamG v pi := by
  have hle : pMe n_c lamG v pi ≤ 1 := (pMe_mem_Ioc hn (le_of_lt hlam) hv hpi hpiv).2
  constructor
  · intro hlt
    by_contra hR
    push Not at hR
    have h1 := (pMe_eq_one_iff hn hlam hv hpi hpiv).mpr hR
    linarith
  · intro hgt
    refine lt_of_le_of_ne hle ?_
    intro h1
    have hR := (pMe_eq_one_iff hn hlam hv hpi hpiv).mp h1
    linarith

/-- Probability `p_{wm}(v) = \bar{q}(v, 0)` that a medically exempt (or any unvaccinated) child
avoids infection when no vaccine mandate is present (`Paper.tex:257`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def pWm (n_c : ℕ) (lamG v : ℝ) : ℝ :=
  barQ n_c lamG v 0

theorem pWm_def (n_c : ℕ) (lamG v : ℝ) :
    pWm n_c lamG v = barQ n_c lamG v 0 := rfl

theorem pWm_mem_Icc {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    pWm n_c lamG v ∈ Set.Icc (0 : ℝ) 1 :=
  barQ_mem_Icc (lamG := lamG) hn hv1 zero_lt_one hv0

theorem pWm_eq_one_iff {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v : ℝ} (hlam : 0 < lamG) (hv0 : 0 ≤ v)
    (hv1 : v < 1) :
    pWm n_c lamG v = 1 ↔ householdR0 n_c lamG v 0 ≤ 1 :=
  barQ_eq_one_iff hn hlam hv1 zero_lt_one hv0

theorem pWm_lt_one_iff {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v : ℝ} (hlam : 0 < lamG) (hv0 : 0 ≤ v)
    (hv1 : v < 1) :
    pWm n_c lamG v < 1 ↔ 1 < householdR0 n_c lamG v 0 :=
  barQ_lt_one_iff hn hlam hv1 zero_lt_one hv0

/-- Exact polynomial relation between `p_{wm}(v)` and `p_{me}(v, 0)` (`Paper.tex:257, 265`):
`p_{wm}(v) = (v + (1 - v) p_{me}(v, 0))^{n_c - 1} p_{me}(v, 0)`. -/
theorem pWm_eq_poly_pMe_zero {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v : ℝ} (hlam : 0 ≤ lamG)
    (hv0 : 0 ≤ v) (hv1 : v < 1) :
    pWm n_c lamG v =
      (v + (1 - v) * pMe n_c lamG v 0) ^ (n_c - 1) * pMe n_c lamG v 0 := by
  have hfix := gwPGF_barQ hn hlam hv1 zero_lt_one hv0
  rw [pWm, ← hfix, gwPGF, unvaccClassProb_zero_right, pMe]
  have hv_sub : 1 - (1 - v) = v := by ring
  rw [hv_sub]

end Papers.arxiv_2403_18859
