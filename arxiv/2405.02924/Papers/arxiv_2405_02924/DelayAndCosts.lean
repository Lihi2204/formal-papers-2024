module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Xiaomeng Chen, Aimin Li, Shaohua Wu,
"Optimal Sampling for Uncertainty-of-Information Minimization in a Remote Monitoring System",
arXiv:2405.02924 (v1), https://arxiv.org/abs/2405.02924.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2405_02924/README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2405_02924.SystemModel

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Transmission Delay Distributions, Epoch Costs, and Uniform Coercivity

This module formalizes random packet transmission delay distributions $Y \sim \nu$ on $\mathbb{N}$
($Y \ge 1$, $\mathbb{E}[Y] < \infty$), single-epoch cumulative binary Shannon entropy, expected
epoch UoI, expected epoch duration, the parameterized Dinkelbach stage cost $c(\omega, Z, \beta)$,
uniform exponential convergence to $H(\omega^*)$, and linear coercivity for $\beta < H(\omega^*)$
from Sections II–IV and Appendix B of Xiaomeng Chen, Aimin Li, and Shaohua Wu, *"Optimal Sampling
for Uncertainty-of-Information Minimization in a Remote Monitoring System"* (`arXiv:2405.02924v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_02924.summable_pmf_toReal`, `tsum_pmf_toReal_eq_one`,
  `pmf_toReal_pos_of_mem_support`, `IsValidDelayPMF`, `expectedDelay`, `diracDelayPMF`,
  `twoPointDelayPMF`: real-valued `PMF ℕ` integration lemmas and random packet transmission
  delay distributions $Y \sim \nu$ on $\mathbb{N}$ with $Y \ge 1$ and finite mean $\mathbb{E}[Y]$.
* `Papers.arxiv_2405_02924.epochCumEntropy`, `epochExpectedUoI`, `epochExpectedDuration`,
  `stageCost`: single-epoch UoI and duration functionals and Dinkelbach stage cost.
* `Papers.arxiv_2405_02924.abs_binaryEntropy_beliefEvol_sub_equilibrium_le`,
  `exists_uniform_entropy_ge_of_lt`, `stageCost_linear_lower_bound`, `tendsto_stageCost_atTop`:
  uniform exponential entropy convergence to $H(\omega^*)$ and linear coercivity of the Dinkelbach
  stage cost for $\beta < H(\omega^*)$.
-/

public section

namespace Papers.arxiv_2405_02924

open Filter
open scoped Topology ENNReal

/-! ### 1. Random Transmission Delay Distribution (`PMF ℕ`) -/

/-- General summability of the real-valued probability weights `(ν y).toReal` of any `PMF ℕ`. -/
theorem summable_pmf_toReal (ν : PMF ℕ) : Summable (fun y : ℕ ↦ (ν y).toReal) :=
  ENNReal.summable_toReal (by rw [ν.tsum_coe]; exact ENNReal.one_ne_top)

/-- The real-valued probability weights `(ν y).toReal` of any `PMF ℕ` sum to $1$. -/
theorem tsum_pmf_toReal_eq_one (ν : PMF ℕ) : (∑' y : ℕ, (ν y).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun y ↦ ν.apply_ne_top y), ν.tsum_coe, ENNReal.toReal_one]

/-- Any uniformly bounded real function is summable against `(ν y).toReal`. -/
theorem summable_pmf_toReal_mul_of_bdd (ν : PMF ℕ) {f : ℕ → ℝ} {C : ℝ} (hf : ∀ y, |f y| ≤ C) :
    Summable (fun y : ℕ ↦ (ν y).toReal * f y) := by
  refine Summable.of_norm_bounded ((summable_pmf_toReal ν).mul_right C) fun y ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hf y) ENNReal.toReal_nonneg

/-- Real probability weight vanishes outside the support of `ν`. -/
theorem pmf_toReal_eq_zero_of_notMem_support {ν : PMF ℕ} {y : ℕ} (hy : y ∉ ν.support) :
    (ν y).toReal = 0 := by
  have h0 : ν y = 0 := not_not.mp ((PMF.mem_support_iff ν y).not.mp hy)
  simp [h0]

/-- Real probability weight is strictly positive on the support of `ν`. -/
theorem pmf_toReal_pos_of_mem_support {ν : PMF ℕ} {y : ℕ} (hy : y ∈ ν.support) :
    0 < (ν y).toReal :=
  ENNReal.toReal_pos ((PMF.mem_support_iff ν y).mp hy) (ν.apply_ne_top y)

/-- Expectation of a function bounded inside `[a, b]` on `ν.support` lies in `[a, b]`. -/
theorem tsum_pmf_mem_Icc {ν : PMF ℕ} {f : ℕ → ℝ} {a b : ℝ}
    (hs : Summable fun y : ℕ ↦ (ν y).toReal * f y)
    (hf : ∀ y ∈ ν.support, f y ∈ Set.Icc a b) :
    (∑' y : ℕ, (ν y).toReal * f y) ∈ Set.Icc a b := by
  constructor
  · calc a = ∑' y : ℕ, (ν y).toReal * a := by
          rw [tsum_mul_right, tsum_pmf_toReal_eq_one ν, one_mul]
      _ ≤ ∑' y : ℕ, (ν y).toReal * f y :=
          ((summable_pmf_toReal ν).mul_right a).tsum_le_tsum (fun y ↦ by
            by_cases hy : y ∈ ν.support
            · exact mul_le_mul_of_nonneg_left (hf y hy).1 ENNReal.toReal_nonneg
            · simp [pmf_toReal_eq_zero_of_notMem_support hy]) hs
  · calc ∑' y : ℕ, (ν y).toReal * f y ≤ ∑' y : ℕ, (ν y).toReal * b :=
          hs.tsum_le_tsum (fun y ↦ by
            by_cases hy : y ∈ ν.support
            · exact mul_le_mul_of_nonneg_left (hf y hy).2 ENNReal.toReal_nonneg
            · simp [pmf_toReal_eq_zero_of_notMem_support hy])
            ((summable_pmf_toReal ν).mul_right b)
      _ = b := by rw [tsum_mul_right, tsum_pmf_toReal_eq_one ν, one_mul]

/-- Standing assumptions on the i.i.d. random transmission delay distribution $\nu$ on $\mathbb{N}$:
every supported delay is at least one time slot ($Y \ge 1$) and $\mathbb{E}[Y]$ is finite. -/
structure IsValidDelayPMF (ν : PMF ℕ) : Prop where
  /-- Every delay value in the support of $\nu$ is at least $1$. -/
  one_le_of_mem_support : ∀ y ∈ ν.support, 1 ≤ y
  /-- The expected transmission delay series converges. -/
  summable_expectedDelay : Summable (fun y : ℕ ↦ (ν y).toReal * (y : ℝ))

/-- Expected transmission delay $\mathbb{E}[Y] = \sum_{y=0}^{\infty} \nu(y) y$. -/
noncomputable def expectedDelay (ν : PMF ℕ) : ℝ :=
  ∑' y : ℕ, (ν y).toReal * (y : ℝ)

/-- Definitional unfolding of `expectedDelay`. -/
theorem expectedDelay_def (ν : PMF ℕ) :
    expectedDelay ν = ∑' y : ℕ, (ν y).toReal * (y : ℝ) := by rfl

/-- Under `IsValidDelayPMF ν`, delay $0$ is outside the support of $\nu$. -/
theorem IsValidDelayPMF.zero_notMem_support {ν : PMF ℕ} (hν : IsValidDelayPMF ν) :
    0 ∉ ν.support := fun h0 ↦ by have := hν.one_le_of_mem_support 0 h0; omega

/-- Under `IsValidDelayPMF ν`, $\nu(0) = 0$. -/
@[simp]
theorem IsValidDelayPMF.apply_zero {ν : PMF ℕ} (hν : IsValidDelayPMF ν) : ν 0 = 0 :=
  not_not.mp ((PMF.mem_support_iff ν 0).not.mp hν.zero_notMem_support)

/-- Under `IsValidDelayPMF ν`, the real weight `(ν 0).toReal` vanishes. -/
theorem IsValidDelayPMF.toReal_zero {ν : PMF ℕ} (hν : IsValidDelayPMF ν) : (ν 0).toReal = 0 := by
  simp [hν.apply_zero]

/-- Under `IsValidDelayPMF ν`, `(ν y).toReal ≤ (ν y).toReal * y` for every $y \in \mathbb{N}$. -/
theorem IsValidDelayPMF.toReal_le_toReal_mul_natCast {ν : PMF ℕ} (hν : IsValidDelayPMF ν)
    (y : ℕ) : (ν y).toReal ≤ (ν y).toReal * (y : ℝ) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [hν.toReal_zero]
  · have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
    simpa [mul_one] using mul_le_mul_of_nonneg_left hy1 (a := (ν y).toReal) ENNReal.toReal_nonneg

/-- Under `IsValidDelayPMF ν`, the real weights `(ν y).toReal` are summable. -/
theorem IsValidDelayPMF.summable_toReal {ν : PMF ℕ} (hν : IsValidDelayPMF ν) :
    Summable (fun y : ℕ ↦ (ν y).toReal) :=
  Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg)
    hν.toReal_le_toReal_mul_natCast hν.summable_expectedDelay

/-- Under `IsValidDelayPMF ν`, the real weights `(ν y).toReal` sum to $1$. -/
theorem IsValidDelayPMF.tsum_toReal_eq_one {ν : PMF ℕ} (hν : IsValidDelayPMF ν) :
    (∑' y : ℕ, (ν y).toReal) = 1 :=
  hν.summable_toReal.hasSum.tsum_eq.trans (tsum_pmf_toReal_eq_one ν)

/-- Under `IsValidDelayPMF ν`, the expected delay is at least $1$. -/
theorem IsValidDelayPMF.one_le_expectedDelay {ν : PMF ℕ} (hν : IsValidDelayPMF ν) :
    1 ≤ expectedDelay ν := by
  rw [← hν.tsum_toReal_eq_one, expectedDelay_def]
  exact hν.summable_toReal.tsum_le_tsum hν.toReal_le_toReal_mul_natCast hν.summable_expectedDelay

/-- Under `IsValidDelayPMF ν`, the expected delay is strictly positive. -/
theorem IsValidDelayPMF.expectedDelay_pos {ν : PMF ℕ} (hν : IsValidDelayPMF ν) :
    0 < expectedDelay ν := lt_of_lt_of_le zero_lt_one hν.one_le_expectedDelay

/-- Deterministic (Dirac) delay distribution concentrated at $y \in \mathbb{N}$. -/
noncomputable def diracDelayPMF (y : ℕ) : PMF ℕ := PMF.pure y

/-- Definitional unfolding of `diracDelayPMF`. -/
theorem diracDelayPMF_def (y : ℕ) : diracDelayPMF y = PMF.pure y := by rfl

/-- For $y \ge 1$, the deterministic delay distribution at $y$ satisfies `IsValidDelayPMF`. -/
theorem isValidDelayPMF_diracDelayPMF {y : ℕ} (hy : 1 ≤ y) :
    IsValidDelayPMF (diracDelayPMF y) where
  one_le_of_mem_support k hk := by
    rw [diracDelayPMF_def, PMF.support_pure, Set.mem_singleton_iff] at hk; omega
  summable_expectedDelay := summable_of_ne_finset_zero (s := {y}) fun k hk ↦ by
    rw [Finset.mem_singleton] at hk; simp [diracDelayPMF_def, PMF.pure_apply, hk]

/-- The expected delay of `diracDelayPMF y` equals $y$. -/
@[simp]
theorem expectedDelay_diracDelayPMF (y : ℕ) : expectedDelay (diracDelayPMF y) = (y : ℝ) := by
  rw [expectedDelay_def, tsum_eq_single y]
  · simp [diracDelayPMF_def, PMF.pure_apply]
  · intro k hk; simp [diracDelayPMF_def, PMF.pure_apply, hk]

private theorem hasSum_twoPointDelay (y : ℕ) :
    HasSum (fun k : ℕ ↦ (if k = 1 then (4 / 5 : ℝ≥0∞) else 0) +
      (if k = y then (1 / 5 : ℝ≥0∞) else 0)) 1 := by
  have h1 : HasSum (fun k : ℕ ↦ if k = 1 then (4 / 5 : ℝ≥0∞) else 0) (4 / 5) :=
    hasSum_ite_eq 1 (4 / 5 : ℝ≥0∞)
  have h2 : HasSum (fun k : ℕ ↦ if k = y then (1 / 5 : ℝ≥0∞) else 0) (1 / 5) :=
    hasSum_ite_eq y (1 / 5 : ℝ≥0∞)
  have hadd := HasSum.add h1 h2
  have hsum : (4 / 5 : ℝ≥0∞) + 1 / 5 = 1 := by
    rw [← ENNReal.add_div, show (4 : ℝ≥0∞) + 1 = 5 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  rwa [hsum] at hadd

/-- Two-point delay distribution with $\mathrm{P}[Y = 1] = 4/5$ and $\mathrm{P}[Y = y] = 1/5$. -/
noncomputable def twoPointDelayPMF (y : ℕ) : PMF ℕ :=
  ⟨fun k ↦ (if k = 1 then (4 / 5 : ℝ≥0∞) else 0) + (if k = y then (1 / 5 : ℝ≥0∞) else 0),
    hasSum_twoPointDelay y⟩

/-- Pointwise `ℝ≥0∞` evaluation of `twoPointDelayPMF`. -/
theorem twoPointDelayPMF_apply (y k : ℕ) :
    twoPointDelayPMF y k =
      (if k = 1 then (4 / 5 : ℝ≥0∞) else 0) + (if k = y then (1 / 5 : ℝ≥0∞) else 0) := by rfl

/-- Pointwise real-valued weight of `twoPointDelayPMF`. -/
theorem twoPointDelayPMF_toReal (y k : ℕ) :
    (twoPointDelayPMF y k).toReal =
      (if k = 1 then (4 / 5 : ℝ) else 0) + (if k = y then (1 / 5 : ℝ) else 0) := by
  rw [twoPointDelayPMF_apply, ENNReal.toReal_add]
  · split_ifs <;> norm_num
  · split_ifs
    · exact ENNReal.div_ne_top (by norm_num) (by norm_num)
    · simp
  · split_ifs
    · exact ENNReal.div_ne_top (by norm_num) (by norm_num)
    · simp

/-- For $y \ge 1$, `twoPointDelayPMF y` satisfies `IsValidDelayPMF`. -/
theorem isValidDelayPMF_twoPointDelayPMF {y : ℕ} (hy : 1 ≤ y) :
    IsValidDelayPMF (twoPointDelayPMF y) where
  one_le_of_mem_support k hk := by
    rw [PMF.mem_support_iff, twoPointDelayPMF_apply] at hk
    by_cases h1 : k = 1
    · omega
    · by_cases hyk : k = y
      · omega
      · simp [h1, hyk] at hk
  summable_expectedDelay := summable_of_ne_finset_zero (s := ({1, y} : Finset ℕ)) fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [twoPointDelayPMF_toReal, hk.1, hk.2]

/-- Expected delay of `twoPointDelayPMF y`, equal to $(4 + y) / 5$. -/
theorem expectedDelay_twoPointDelayPMF (y : ℕ) :
    expectedDelay (twoPointDelayPMF y) = (4 + (y : ℝ)) / 5 := by
  rw [expectedDelay_def]
  have hfun : (fun k : ℕ ↦ (twoPointDelayPMF y k).toReal * (k : ℝ)) =
      fun k : ℕ ↦ (if k = 1 then (4 / 5 : ℝ) * (k : ℝ) else 0) +
        (if k = y then (1 / 5 : ℝ) * (k : ℝ) else 0) := by
    ext k; rw [twoPointDelayPMF_toReal]; split_ifs <;> ring
  rw [hfun, Summable.tsum_add]
  · rw [tsum_eq_single 1 (fun k hk ↦ by simp [hk]), tsum_eq_single y (fun k hk ↦ by simp [hk])]
    simp; ring
  · exact summable_of_ne_finset_zero (s := {1}) fun k hk ↦ by
      rw [Finset.mem_singleton] at hk; simp [hk]
  · exact summable_of_ne_finset_zero (s := {y}) fun k hk ↦ by
      rw [Finset.mem_singleton] at hk; simp [hk]

/-! ### 2. Epoch Costs, Uniform Entropy Convergence, and Coercivity -/

/-- Under `IsValidMarkovSource p q`, all reachable belief states lie in $[0, 1]$. -/
theorem reachableBeliefs_subset_Icc {p q : ℝ} (h : IsValidMarkovSource p q) :
    reachableBeliefs p q ⊆ Set.Icc 0 1 := by
  intro ω hω
  rw [reachableBeliefs_def] at hω
  rcases hω with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact ⟨pStep_nonneg h.p_pos h.p_lt_one h.q_pos h.q_lt_one n,
      pStep_le_one h.p_pos h.p_lt_one h.q_pos h.q_lt_one n⟩
  · exact ⟨by linarith [qStep_le_one h.p_pos h.p_lt_one h.q_pos h.q_lt_one n],
      by linarith [qStep_nonneg h.p_pos h.p_lt_one h.q_pos h.q_lt_one n]⟩

/-- Cumulative binary entropy $\sum_{k=0}^{n-1} H(\tau^k(\omega))$ over $n$ slots from $\omega$.
-/
noncomputable def epochCumEntropy (p q ω : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, binaryEntropy (beliefEvol p q k ω)

/-- Definitional unfolding of `epochCumEntropy`. -/
theorem epochCumEntropy_def (p q ω : ℝ) (n : ℕ) :
    epochCumEntropy p q ω n = ∑ k ∈ Finset.range n, binaryEntropy (beliefEvol p q k ω) := by rfl

/-- Zero-length cumulative entropy is $0$. -/
@[simp]
theorem epochCumEntropy_zero (p q ω : ℝ) : epochCumEntropy p q ω 0 = 0 := by
  simp [epochCumEntropy_def]

/-- One-slot recursion for `epochCumEntropy`. -/
theorem epochCumEntropy_succ (p q ω : ℝ) (n : ℕ) :
    epochCumEntropy p q ω (n + 1) =
      epochCumEntropy p q ω n + binaryEntropy (beliefEvol p q n ω) := by
  simp [epochCumEntropy_def, Finset.sum_range_succ]

/-- Cumulative binary entropy starting from $\omega \in [0, 1]$ is nonnegative. -/
theorem epochCumEntropy_nonneg {p q : ℝ} (h : IsValidMarkovSource p q) {ω : ℝ}
    (hω : ω ∈ Set.Icc 0 1) (n : ℕ) : 0 ≤ epochCumEntropy p q ω n := by
  rw [epochCumEntropy_def]
  exact Finset.sum_nonneg fun k _ ↦
    have hk := beliefEvol_mem_Icc h.p_pos h.p_lt_one h.q_pos h.q_lt_one hω k
    binaryEntropy_nonneg hk.1 hk.2

/-- Cumulative binary entropy over $n$ slots starting from $\omega \in [0, 1]$ is at most $n$. -/
theorem epochCumEntropy_le_natCast {p q : ℝ} (h : IsValidMarkovSource p q) {ω : ℝ}
    (hω : ω ∈ Set.Icc 0 1) (n : ℕ) : epochCumEntropy p q ω n ≤ (n : ℝ) := by
  rw [epochCumEntropy_def]
  calc ∑ k ∈ Finset.range n, binaryEntropy (beliefEvol p q k ω)
      ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦
        have hk := beliefEvol_mem_Icc h.p_pos h.p_lt_one h.q_pos h.q_lt_one hω k
        binaryEntropy_le_one hk.1 hk.2
    _ = (n : ℝ) := by simp

/-- Expected epoch duration $\mathbb{E}[Z + Y] = \sum_{y=0}^{\infty} \nu(y)(Z + y)$. -/
noncomputable def epochExpectedDuration (ν : PMF ℕ) (Z : ℕ) : ℝ :=
  ∑' y : ℕ, (ν y).toReal * ((Z : ℝ) + (y : ℝ))

/-- Definitional unfolding of `epochExpectedDuration`. -/
theorem epochExpectedDuration_def (ν : PMF ℕ) (Z : ℕ) :
    epochExpectedDuration ν Z = ∑' y : ℕ, (ν y).toReal * ((Z : ℝ) + (y : ℝ)) := by rfl

/-- Under `IsValidDelayPMF ν`, the expected epoch duration series converges. -/
theorem IsValidDelayPMF.summable_epochExpectedDuration {ν : PMF ℕ} (hν : IsValidDelayPMF ν)
    (Z : ℕ) : Summable (fun y : ℕ ↦ (ν y).toReal * ((Z : ℝ) + (y : ℝ))) := by
  convert (hν.summable_toReal.mul_right (Z : ℝ)).add hν.summable_expectedDelay using 1
  ext y; ring

/-- Under `IsValidDelayPMF ν`, `epochExpectedDuration ν Z = Z + expectedDelay ν`. -/
theorem epochExpectedDuration_eq_add {ν : PMF ℕ} (hν : IsValidDelayPMF ν) (Z : ℕ) :
    epochExpectedDuration ν Z = (Z : ℝ) + expectedDelay ν := by
  rw [epochExpectedDuration_def]
  have hfun : (fun y : ℕ ↦ (ν y).toReal * ((Z : ℝ) + (y : ℝ))) =
      fun y : ℕ ↦ (ν y).toReal * (Z : ℝ) + (ν y).toReal * (y : ℝ) := by ext y; ring
  rw [hfun, (hν.summable_toReal.mul_right (Z : ℝ)).tsum_add hν.summable_expectedDelay,
    tsum_mul_right, hν.tsum_toReal_eq_one, one_mul, expectedDelay_def]

/-- At zero wait $Z = 0$, the expected epoch duration equals `expectedDelay ν`. -/
@[simp]
theorem epochExpectedDuration_zero (ν : PMF ℕ) : epochExpectedDuration ν 0 = expectedDelay ν := by
  simp [epochExpectedDuration_def, expectedDelay_def]

/-- Expected epoch duration is at least `expectedDelay ν`. -/
theorem expectedDelay_le_epochExpectedDuration {ν : PMF ℕ} (hν : IsValidDelayPMF ν) (Z : ℕ) :
    expectedDelay ν ≤ epochExpectedDuration ν Z := by
  rw [epochExpectedDuration_eq_add hν Z]; linarith [Nat.cast_nonneg (α := ℝ) Z]

/-- Under `IsValidDelayPMF ν`, expected epoch duration is at least $1$. -/
theorem one_le_epochExpectedDuration {ν : PMF ℕ} (hν : IsValidDelayPMF ν) (Z : ℕ) :
    1 ≤ epochExpectedDuration ν Z :=
  le_trans hν.one_le_expectedDelay (expectedDelay_le_epochExpectedDuration hν Z)

/-- Expected cumulative UoI $\mathbb{E}[\sum_{k=0}^{Z+Y-1} H(\tau^k(\omega))]$ over one renewal
epoch with initial belief $\omega$ and waiting time $Z$. -/
noncomputable def epochExpectedUoI (p q : ℝ) (ν : PMF ℕ) (ω : ℝ) (Z : ℕ) : ℝ :=
  ∑' y : ℕ, (ν y).toReal * epochCumEntropy p q ω (Z + y)

/-- Definitional unfolding of `epochExpectedUoI`. -/
theorem epochExpectedUoI_def (p q : ℝ) (ν : PMF ℕ) (ω : ℝ) (Z : ℕ) :
    epochExpectedUoI p q ν ω Z = ∑' y : ℕ, (ν y).toReal * epochCumEntropy p q ω (Z + y) := by rfl

/-- Summability of the series defining `epochExpectedUoI`. -/
theorem summable_epochExpectedUoI {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (Z : ℕ) :
    Summable (fun y : ℕ ↦ (ν y).toReal * epochCumEntropy p q ω (Z + y)) := by
  refine Summable.of_norm_bounded (hν.summable_epochExpectedDuration Z) fun y ↦ ?_
  have h1 := epochCumEntropy_le_natCast h hω (Z + y)
  push_cast at h1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
    abs_of_nonneg (epochCumEntropy_nonneg h hω (Z + y))]
  exact mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg

/-- Expected epoch UoI starting from $\omega \in [0, 1]$ is nonnegative. -/
theorem epochExpectedUoI_nonneg {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ) {ω : ℝ}
    (hω : ω ∈ Set.Icc 0 1) (Z : ℕ) : 0 ≤ epochExpectedUoI p q ν ω Z :=
  tsum_nonneg fun y ↦ mul_nonneg ENNReal.toReal_nonneg (epochCumEntropy_nonneg h hω (Z + y))

/-- Expected epoch UoI is bounded above by expected epoch duration (at most $1$ bit per slot). -/
theorem epochExpectedUoI_le_epochExpectedDuration {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (Z : ℕ) :
    epochExpectedUoI p q ν ω Z ≤ epochExpectedDuration ν Z := by
  rw [epochExpectedUoI_def, epochExpectedDuration_def]
  refine (summable_epochExpectedUoI h hν hω Z).tsum_le_tsum (fun y ↦ ?_)
    (hν.summable_epochExpectedDuration Z)
  have h1 := epochCumEntropy_le_natCast h hω (Z + y)
  push_cast at h1
  exact mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg

/-- Dinkelbach stage cost $c(\omega, Z, \beta) = \mathbb{E}[\sum_{k=0}^{Z+Y-1}
(H(\tau^k(\omega)) - \beta)]$. -/
noncomputable def stageCost (p q : ℝ) (ν : PMF ℕ) (ω : ℝ) (Z : ℕ) (β : ℝ) : ℝ :=
  ∑' y : ℕ, (ν y).toReal * ∑ k ∈ Finset.range (Z + y), (binaryEntropy (beliefEvol p q k ω) - β)

/-- Definitional unfolding of `stageCost`. -/
theorem stageCost_def (p q : ℝ) (ν : PMF ℕ) (ω : ℝ) (Z : ℕ) (β : ℝ) :
    stageCost p q ν ω Z β =
      ∑' y : ℕ, (ν y).toReal *
        ∑ k ∈ Finset.range (Z + y), (binaryEntropy (beliefEvol p q k ω) - β) := by rfl

private theorem stageCost_term_eq (p q : ℝ) (ν : PMF ℕ) (ω : ℝ) (Z : ℕ) (β : ℝ) :
    (fun y : ℕ ↦ (ν y).toReal *
      ∑ k ∈ Finset.range (Z + y), (binaryEntropy (beliefEvol p q k ω) - β)) =
      fun y : ℕ ↦ (ν y).toReal * epochCumEntropy p q ω (Z + y) -
        β * ((ν y).toReal * ((Z : ℝ) + (y : ℝ))) := by
  ext y
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← epochCumEntropy_def]
  push_cast; ring

/-- Summability of the series defining `stageCost`. -/
theorem summable_stageCost {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (Z : ℕ) (β : ℝ) :
    Summable (fun y : ℕ ↦ (ν y).toReal *
      ∑ k ∈ Finset.range (Z + y), (binaryEntropy (beliefEvol p q k ω) - β)) := by
  rw [stageCost_term_eq]
  exact (summable_epochExpectedUoI h hν hω Z).sub
    ((hν.summable_epochExpectedDuration Z).mul_left β)

/-- Exact decomposition `stageCost p q ν ω Z β = epochExpectedUoI p q ν ω Z - β *
epochExpectedDuration ν Z`. -/
theorem stageCost_eq_epochExpectedUoI_sub {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (Z : ℕ) (β : ℝ) :
    stageCost p q ν ω Z β = epochExpectedUoI p q ν ω Z - β * epochExpectedDuration ν Z := by
  rw [stageCost_def, stageCost_term_eq, (summable_epochExpectedUoI h hν hω Z).tsum_sub
    ((hν.summable_epochExpectedDuration Z).mul_left β),
    tsum_mul_left, ← epochExpectedUoI_def, ← epochExpectedDuration_def]

/-- Exact linear variation of `stageCost` with respect to $\beta$. -/
theorem stageCost_sub_eq {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (Z : ℕ) (β₁ β₂ : ℝ) :
    stageCost p q ν ω Z β₂ - stageCost p q ν ω Z β₁ =
      -(β₂ - β₁) * epochExpectedDuration ν Z := by
  rw [stageCost_eq_epochExpectedUoI_sub h hν hω Z β₂,
    stageCost_eq_epochExpectedUoI_sub h hν hω Z β₁]
  ring

/-- For fixed $\omega \in [0, 1]$ and $Z \in \mathbb{N}$,
$\beta \mapsto \mathrm{stageCost}\;p\;q\;\nu\;\omega\;Z\;\beta$ is strictly antitone. -/
theorem stageCost_strictAnti {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (Z : ℕ) :
    StrictAnti (fun β : ℝ ↦ stageCost p q ν ω Z β) := by
  intro β₁ β₂ hlt
  have hsub := stageCost_sub_eq h hν hω Z β₁ β₂
  have hpos : 0 < (β₂ - β₁) * epochExpectedDuration ν Z :=
    mul_pos (sub_pos.mpr hlt) (lt_of_lt_of_le zero_lt_one (one_le_epochExpectedDuration hν Z))
  linarith

/-- For fixed $\omega \in [0, 1]$ and $Z \in \mathbb{N}$,
$\beta \mapsto \mathrm{stageCost}\;p\;q\;\nu\;\omega\;Z\;\beta$ is continuous. -/
theorem continuous_stageCost {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (Z : ℕ) :
    Continuous (fun β : ℝ ↦ stageCost p q ν ω Z β) := by
  have hfun : (fun β : ℝ ↦ stageCost p q ν ω Z β) =
      fun β : ℝ ↦ epochExpectedUoI p q ν ω Z - β * epochExpectedDuration ν Z :=
    funext fun β ↦ stageCost_eq_epochExpectedUoI_sub h hν hω Z β
  rw [hfun]
  exact continuous_const.sub (continuous_id.mul continuous_const)

/-- For $\omega \in [0, 1]$ and $\beta \le 0$, the stage cost is nonnegative. -/
theorem stageCost_nonneg_of_nonpos {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (Z : ℕ) {β : ℝ} (hβ : β ≤ 0) :
    0 ≤ stageCost p q ν ω Z β := by
  rw [stageCost_eq_epochExpectedUoI_sub h hν hω Z β]
  have hu := epochExpectedUoI_nonneg h ν hω Z
  have hd : 0 ≤ epochExpectedDuration ν Z :=
    le_trans zero_le_one (one_le_epochExpectedDuration hν Z)
  nlinarith

/-- Stage cost at zero wait $Z = 0$. -/
theorem stageCost_zero_eq {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (β : ℝ) :
    stageCost p q ν ω 0 β = epochExpectedUoI p q ν ω 0 - β * expectedDelay ν := by
  rw [stageCost_eq_epochExpectedUoI_sub h hν hω 0 β, epochExpectedDuration_zero]

/-- Elementary upper bound `stageCost p q ν ω Z β ≤ (1 - β) * (Z + expectedDelay ν)`. -/
theorem stageCost_le_of_mem_Icc {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (Z : ℕ) (β : ℝ) :
    stageCost p q ν ω Z β ≤ (1 - β) * ((Z : ℝ) + expectedDelay ν) := by
  rw [stageCost_eq_epochExpectedUoI_sub h hν hω Z β]
  have hle := epochExpectedUoI_le_epochExpectedDuration h hν hω Z
  rw [epochExpectedDuration_eq_add hν Z] at hle ⊢; linarith

/-- Under `IsValidMarkovSource p q`, $\omega^* \in [\delta_0, 1 - \delta_0]$. -/
theorem equilibriumBelief_mem_Icc_margin {p q : ℝ} (h : IsValidMarkovSource p q) :
    equilibriumBelief p q ∈ Set.Icc (beliefMargin p q) (1 - beliefMargin p q) := by
  rw [← beliefEvol_equilibriumBelief h.add_ne_zero 1]
  exact beliefEvol_mem_Icc_margin_of_pos h
    ⟨h.equilibriumBelief_pos.le, h.equilibriumBelief_lt_one.le⟩ le_rfl

/-- Uniform exponential convergence bound for $H(\tau^k(\omega))$ to $H(\omega^*)$ across all
$\omega \in [0, 1]$ and $k \ge 1$. -/
theorem abs_binaryEntropy_beliefEvol_sub_equilibrium_le {p q : ℝ} (h : IsValidMarkovSource p q)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) {k : ℕ} (hk : 1 ≤ k) :
    |binaryEntropy (beliefEvol p q k ω) - binaryEntropy (equilibriumBelief p q)| ≤
      (2 * |Real.log (beliefMargin p q)| / Real.log 2) * |1 - p - q| ^ k := by
  have hlip := abs_binaryEntropy_sub_le_of_mem_Icc (beliefMargin_pos h) (beliefMargin_le_half h)
    (beliefEvol_mem_Icc_margin_of_pos h hω hk) (equilibriumBelief_mem_Icc_margin h)
  have hL : 0 ≤ 2 * |Real.log (beliefMargin p q)| / Real.log 2 :=
    div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (Real.log_pos one_lt_two).le
  have hdiff : |ω - equilibriumBelief p q| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hω.1, hω.2, h.equilibriumBelief_pos, h.equilibriumBelief_lt_one]
  calc |binaryEntropy (beliefEvol p q k ω) - binaryEntropy (equilibriumBelief p q)|
      ≤ (2 * |Real.log (beliefMargin p q)| / Real.log 2) *
          |beliefEvol p q k ω - equilibriumBelief p q| := hlip
    _ = (2 * |Real.log (beliefMargin p q)| / Real.log 2) *
          (|ω - equilibriumBelief p q| * |1 - p - q| ^ k) := by
        rw [beliefEvol_sub_equilibriumBelief h.add_ne_zero k ω, abs_mul, abs_pow]
    _ ≤ (2 * |Real.log (beliefMargin p q)| / Real.log 2) * (1 * |1 - p - q| ^ k) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hdiff (pow_nonneg (abs_nonneg _) k)) hL
    _ = (2 * |Real.log (beliefMargin p q)| / Real.log 2) * |1 - p - q| ^ k := by ring

/-- Whenever $\beta < H(\omega^*)$, there exist $K \in \mathbb{N}$ and $\varepsilon > 0$ such that
$H(\tau^k(\omega)) \ge \beta + \varepsilon$ uniformly for all $k \ge K$ and $\omega \in [0, 1]$. -/
theorem exists_uniform_entropy_ge_of_lt {p q : ℝ} (h : IsValidMarkovSource p q) {β : ℝ}
    (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    ∃ (K : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ k ≥ K, ∀ ω ∈ Set.Icc 0 1, β + ε ≤ binaryEntropy (beliefEvol p q k ω) := by
  let ε : ℝ := (binaryEntropy (equilibriumBelief p q) - β) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let L : ℝ := 2 * |Real.log (beliefMargin p q)| / Real.log 2
  have htend : Tendsto (fun k : ℕ ↦ L * |1 - p - q| ^ k) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) h.abs_one_sub_add_lt_one)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  refine ⟨max K₀ 1, ε, hε, fun k hk ω hω ↦ ?_⟩
  have hle : |binaryEntropy (beliefEvol p q k ω) - binaryEntropy (equilibriumBelief p q)| ≤ ε :=
    le_trans (abs_binaryEntropy_beliefEvol_sub_equilibrium_le h hω (le_trans (le_max_right _ _) hk))
      (hK₀ k (le_trans (le_max_left _ _) hk)).le
  rw [abs_le] at hle; dsimp [ε] at hle ⊢; linarith

/-- Uniform linear coercivity lower bound for `stageCost`: whenever $\beta < H(\omega^*)$, there
exist $\varepsilon > 0$ and $C \in \mathbb{R}$ with $\varepsilon Z - C \le c(\omega, Z, \beta)$
uniformly over $\omega \in [0, 1]$ and $Z \in \mathbb{N}$. -/
theorem stageCost_linear_lower_bound {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    ∃ (ε C : ℝ), 0 < ε ∧
      ∀ ω ∈ Set.Icc 0 1, ∀ Z : ℕ, ε * (Z : ℝ) - C ≤ stageCost p q ν ω Z β := by
  obtain ⟨K, ε, hε, hK⟩ := exists_uniform_entropy_ge_of_lt h hβ
  let M : ℝ := max (β + ε) 0
  refine ⟨ε, (K : ℝ) * M, hε, fun ω hω Z ↦ ?_⟩
  have hpoint : ∀ y : ℕ, ε * (Z : ℝ) - (K : ℝ) * M ≤
      ∑ k ∈ Finset.range (Z + y), (binaryEntropy (beliefEvol p q k ω) - β) := fun y ↦ by
    have hsum1 : ∑ k ∈ Finset.range (Z + y), (ε - if k < K then M else 0) ≤
        ∑ k ∈ Finset.range (Z + y), (binaryEntropy (beliefEvol p q k ω) - β) :=
      Finset.sum_le_sum fun k _ ↦ by
        split_ifs with hk
        · have h0 := beliefEvol_mem_Icc h.p_pos h.p_lt_one h.q_pos h.q_lt_one hω k
          linarith [binaryEntropy_nonneg h0.1 h0.2, le_max_left (β + ε) 0]
        · push Not at hk; linarith [hK k hk ω hω]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum1
    have hsum2 : (∑ k ∈ Finset.range (Z + y), if k < K then M else 0) ≤ (K : ℝ) * M := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.range (Z + y)).filter (· < K)).card ≤ K := by
        calc ((Finset.range (Z + y)).filter (· < K)).card ≤ (Finset.range K).card :=
              Finset.card_le_card fun k hk ↦ by
                simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; exact hk.2
          _ = K := Finset.card_range K
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (le_max_right _ _)
    have hZy : (Z : ℝ) ≤ ((Z + y : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right Z y
    nlinarith [mul_le_mul_of_nonneg_left hZy hε.le]
  calc ε * (Z : ℝ) - (K : ℝ) * M
      = ∑' y : ℕ, (ν y).toReal * (ε * (Z : ℝ) - (K : ℝ) * M) := by
        rw [tsum_mul_right, hν.tsum_toReal_eq_one, one_mul]
    _ ≤ stageCost p q ν ω Z β := (hν.summable_toReal.mul_right _).tsum_le_tsum
        (fun y ↦ mul_le_mul_of_nonneg_left (hpoint y) ENNReal.toReal_nonneg)
        (summable_stageCost h hν hω Z β)

/-- For $\beta < H(\omega^*)$ and $\omega \in [0, 1]$, `stageCost` diverges to $+\infty$ as
$Z \to \infty$. -/
theorem tendsto_stageCost_atTop {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) {β : ℝ}
    (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    Tendsto (fun Z : ℕ ↦ stageCost p q ν ω Z β) atTop atTop := by
  obtain ⟨ε, C, hε, hbound⟩ := stageCost_linear_lower_bound h hν hβ
  have hlin : Tendsto (fun Z : ℕ ↦ ε * (Z : ℝ) - C) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.const_mul_atTop hε).atTop_add
      (tendsto_const_nhds (x := -C))).congr fun Z ↦ by ring
  exact tendsto_atTop_mono (fun Z ↦ hbound ω hω Z) hlin

end Papers.arxiv_2405_02924
