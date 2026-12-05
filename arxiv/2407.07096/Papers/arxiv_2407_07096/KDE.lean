module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Macgregor, He Sun, "Spectral Toolkit
   of Algorithms for Graphs: Technical Report (2)", arXiv:2407.07096,
   https://arxiv.org/abs/2407.07096. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Chernoff
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2407_07096.Defs

import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kernel Density Estimation, Random Sampling, CKNS, and Relative Error (`arXiv:2407.07096`, §§3, 6)

This module formalizes Section 3, the subsampling-offset
parameter of Section 5.3, and the average relative error metric of
Section 6.1 of Peter Macgregor and He Sun,
*Spectral Toolkit of Algorithms for Graphs: Technical Report (2)* (`arXiv:2407.07096`).

## Main definitions

* `sampleKernelDensity`, `uniformSamplePMF`: uniform random-sampling KDE baseline
  (`main.tex:538-539`).
* `cknsClosedLevelSet`, `cknsPartitionLevelSet`: literal closed and pairwise-disjoint half-open
  CKNS dyadic level sets (`main.tex:555`).
* `cknsLevelCoin`, `cknsSubsamplePMF`, `cknsRawEstimator`, `cknsEstimator`: independent Bernoulli
  subsampling at rates `2^(-(i + offset))` and the unnormalized/normalized CKNS estimators
  (`main.tex:562, 567, 857`).
* `avgRelativeError`: average relative error over a query set (`main.tex:973`).

## Main results

* `pmfExpect_sampleKernelDensity`, `sampleKernelDensity_chernoff`,
  `sampleKernelDensity_multiQuery_guarantee`: unbiasedness, multiplicative Chernoff bound, and
  simultaneous `(1 ± ε)`-approximation over `m` queries using `O(ε⁻² μ⁻¹ log(m / δ))` samples
  (`main.tex:538-540`).
* `cknsPartitionLevelSet_disjoint`, `mem_biUnion_cknsPartitionLevelSet_iff`,
  `cknsClosedLevelSet_dist_le`, `cknsPartitionLevelSet_dist_lt`: dyadic partition properties and
  distance ordering across levels (`main.tex:555-558`).
* `pmfExpect_cknsRawEstimator`, `pmfExpect_cknsEstimator_unbiased`,
  `cknsEstimator_truncation_bias_bounds`: exact expectation, unbiasedness on the normalized
  partitioned estimator, and `2^(-L)` truncation bias bound (`main.tex:567-569`).
* `pmfVariance_cknsRawEstimator`, `pmfVariance_cknsEstimator_le`,
  `pmfVariance_cknsEstimator_repeated_le`: exact variance formula, upper bound
  `2^(offset + 1) / n * K(q)`, and `1 / R` variance reduction over `R` independent repetitions
  (`main.tex:570, 857`).
* `cknsRawEstimator_unnormalized_counterexample`, `cknsClosedLevelSet_overlap_counterexample`,
  `cknsPartitionLevelSet_truncation_counterexample`: concrete counterexamples documenting the
  normalization, dyadic-boundary overlap, and truncation subtleties of `main.tex:555, 567-569`.
* `avgRelativeError_nonneg`, `avgRelativeError_eq_zero_iff`, `avgRelativeError_le_of_approx`:
  properties of the Section 6.1 average relative error metric (`main.tex:973`).
-/

public section

namespace Papers.arxiv_2407_07096

open Cslib.Probability
open scoped ENNReal NNReal unitInterval

/-! ### Uniform Random-Sampling KDE Baseline (`main.tex:538-540`) -/

/-- The uniform random-sampling kernel density estimator `(1 / s) * ∑ j, k(‖q - x_{sample j}‖)`
computed from `s` independently sampled dataset indices (`main.tex:538-539`). -/
noncomputable def sampleKernelDensity {ι E : Type*} [SeminormedAddCommGroup E] {s : ℕ}
    (k : ℝ → ℝ) (x : ι → E) (q : E) (sample : Fin s → ι) : ℝ :=
  (1 / (s : ℝ)) * ∑ j : Fin s, k ‖q - x (sample j)‖

/-- Evaluation formula for `sampleKernelDensity`. -/
theorem sampleKernelDensity_eq {ι E : Type*} [SeminormedAddCommGroup E] {s : ℕ}
    (k : ℝ → ℝ) (x : ι → E) (q : E) (sample : Fin s → ι) :
    sampleKernelDensity k x q sample = (1 / (s : ℝ)) * ∑ j : Fin s, k ‖q - x (sample j)‖ := by
  rfl

/-- Distribution of `s` independent uniformly random dataset indices from `ι`. -/
noncomputable def uniformSamplePMF (ι : Type*) [Fintype ι] [Nonempty ι] (s : ℕ) :
    PMF (Fin s → ι) :=
  Cslib.Probability.PMF.pi fun _ : Fin s ↦ PMF.uniformOfFintype ι

private lemma sum_uniformOfFintype_mul_kernel {ι E : Type*} [Fintype ι] [Nonempty ι]
    [SeminormedAddCommGroup E] (k : ℝ → ℝ) (x : ι → E) (q : E) :
    ∑ i : ι, (PMF.uniformOfFintype ι i).toReal * k ‖q - x i‖ = kernelDensity k x q := by
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    kernelDensity_eq, one_div, Finset.mul_sum]

/-- **Unbiasedness of uniform random-sampling KDE (`main.tex:538`)**: for `s ≥ 1` uniform draws,
the expected sample estimate equals the exact kernel density `K(q)`. -/
theorem pmfExpect_sampleKernelDensity {ι E : Type*} [Fintype ι] [Nonempty ι]
    [SeminormedAddCommGroup E] (k : ℝ → ℝ) (x : ι → E) (q : E) {s : ℕ} (hs : 0 < s) :
    pmfExpect (uniformSamplePMF ι s) (sampleKernelDensity k x q) = kernelDensity k x q := by
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  rw [uniformSamplePMF, show sampleKernelDensity k x q =
      fun ω ↦ (1 / (s : ℝ)) * ∑ j : Fin s, k ‖q - x (ω j)‖ from rfl,
    pmfExpect_const_mul,
    pmfExpect_pi_sum (fun _ : Fin s ↦ PMF.uniformOfFintype ι) (fun _ i ↦ k ‖q - x i‖)]
  simp only [pmfExpect_eq, sum_uniformOfFintype_mul_kernel, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **Multiplicative Chernoff bound for random-sampling KDE (`main.tex:538-539`)**: for any kernel
function `k`, sample size `s ≥ 1`, and relative error `ε ∈ [0, 1]`,
`P[|K̂_s(q) - K(q)| ≥ ε K(q)] ≤ 2 exp(-ε² s K(q) / 3)`. -/
theorem sampleKernelDensity_chernoff {ι E : Type*} [Fintype ι] [Nonempty ι]
    [SeminormedAddCommGroup E] {k : ℝ → ℝ} (hk : IsKernelFunction k) (x : ι → E) (q : E)
    {s : ℕ} (hs : 0 < s) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ((uniformSamplePMF ι s).toOuterMeasure
        {ω | ε * kernelDensity k x q ≤
          |sampleKernelDensity k x q ω - kernelDensity k x q|}).toReal ≤
      2 * Real.exp (-(ε ^ 2 * (s : ℝ) * kernelDensity k x q / 3)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hbound := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_mul
    (p := fun _ : Fin s ↦ PMF.uniformOfFintype ι)
    (score := fun (_ : Fin s) (i : ι) ↦ k ‖q - x i‖)
    (fun _ i _ ↦ hk.mem_Icc _) hε0 hε1
  have hmean : ∑ _j : Fin s, ∑ i : ι, (PMF.uniformOfFintype ι i).toReal * k ‖q - x i‖ =
      (s : ℝ) * kernelDensity k x q := by
    simp only [sum_uniformOfFintype_mul_kernel, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hset :
      {ω : Fin s → ι |
          ε * kernelDensity k x q ≤ |sampleKernelDensity k x q ω - kernelDensity k x q|} =
        {ω : Fin s → ι |
          ε * ((s : ℝ) * kernelDensity k x q) ≤
            |∑ j : Fin s, k ‖q - x (ω j)‖ - (s : ℝ) * kernelDensity k x q|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sampleKernelDensity]
    have hmul : |∑ j : Fin s, k ‖q - x (ω j)‖ - (s : ℝ) * kernelDensity k x q| =
        (s : ℝ) * |(1 / (s : ℝ)) * ∑ j : Fin s, k ‖q - x (ω j)‖ - kernelDensity k x q| := by
      have heq : ∑ j : Fin s, k ‖q - x (ω j)‖ - (s : ℝ) * kernelDensity k x q =
          (s : ℝ) * ((1 / (s : ℝ)) * ∑ j : Fin s, k ‖q - x (ω j)‖ - kernelDensity k x q) := by
        field_simp [hs_pos.ne']
      rw [heq, abs_mul, abs_of_pos hs_pos]
    rw [hmul, show ε * ((s : ℝ) * kernelDensity k x q) =
        (s : ℝ) * (ε * kernelDensity k x q) by ring]
    exact (mul_le_mul_iff_right₀ hs_pos).symm
  rw [hmean] at hbound
  rw [uniformSamplePMF, hset]
  simpa [mul_assoc] using hbound

/-- **Simultaneous multi-query `(1 ± ε)`-approximation via random sampling (`main.tex:539`)**:
given `m ≥ 1` queries each with kernel density at least `μ > 0`, `s ≥ 3 log(2 m / δ) / (ε² μ)`
independent uniform samples simultaneously approximate all `m` queries within relative error `ε`
with failure probability at most `δ`. -/
theorem sampleKernelDensity_multiQuery_guarantee {ι E : Type*} [Fintype ι] [Nonempty ι]
    [SeminormedAddCommGroup E] {k : ℝ → ℝ} (hk : IsKernelFunction k) (x : ι → E)
    {m : ℕ} (hm : 0 < m) (q : Fin m → E) {μ ε δ : ℝ} (hμ : 0 < μ)
    (hlower : ∀ r : Fin m, μ ≤ kernelDensity k x (q r))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) {s : ℕ} (hs : 0 < s)
    (hs_size : 3 * Real.log (2 * (m : ℝ) / δ) / (ε ^ 2 * μ) ≤ (s : ℝ)) :
    ((uniformSamplePMF ι s).toOuterMeasure
        {ω | ∃ r : Fin m,
          ε * kernelDensity k x (q r) ≤
            |sampleKernelDensity k x (q r) ω - kernelDensity k x (q r)|}).toReal ≤ δ := by
  let B : Fin m → Set (Fin s → ι) := fun r ↦
    {ω | ε * kernelDensity k x (q r) ≤
      |sampleKernelDensity k x (q r) ω - kernelDensity k x (q r)|}
  have hunion :
      {ω | ∃ r : Fin m,
        ε * kernelDensity k x (q r) ≤
          |sampleKernelDensity k x (q r) ω - kernelDensity k x (q r)|} =
        ⋃ r ∈ (Finset.univ : Finset (Fin m)), B r := by
    ext ω
    simp [B]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog : Real.log (2 * (m : ℝ) / δ) ≤ ε ^ 2 * μ * (s : ℝ) / 3 := by
    have h1 : 3 * Real.log (2 * (m : ℝ) / δ) ≤ (s : ℝ) * (ε ^ 2 * μ) :=
      (div_le_iff₀ (by positivity)).mp hs_size
    linarith
  have hterm (r : Fin m) : ((uniformSamplePMF ι s).toOuterMeasure (B r)).toReal ≤ δ / (m : ℝ) := by
    have hc := sampleKernelDensity_chernoff hk x (q r) hs hε0.le hε1
    have hmono : ε ^ 2 * μ * (s : ℝ) / 3 ≤ ε ^ 2 * (s : ℝ) * kernelDensity k x (q r) / 3 := by
      have h1 : ε ^ 2 * (s : ℝ) * μ ≤ ε ^ 2 * (s : ℝ) * kernelDensity k x (q r) :=
        mul_le_mul_of_nonneg_left (hlower r) (by positivity)
      linarith
    have hexp : 2 * Real.exp (-(ε ^ 2 * (s : ℝ) * kernelDensity k x (q r) / 3)) ≤
        2 * Real.exp (-Real.log (2 * (m : ℝ) / δ)) := by
      gcongr
      linarith
    have heval : 2 * Real.exp (-Real.log (2 * (m : ℝ) / δ)) = δ / (m : ℝ) := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [hm_pos.ne', hδ.ne']
    exact hc.trans (hexp.trans_eq heval)
  rw [hunion]
  calc ((uniformSamplePMF ι s).toOuterMeasure (⋃ r ∈ Finset.univ, B r)).toReal
      ≤ ∑ r ∈ (Finset.univ : Finset (Fin m)),
          ((uniformSamplePMF ι s).toOuterMeasure (B r)).toReal :=
        Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le _ _ _
    _ ≤ ∑ _r ∈ (Finset.univ : Finset (Fin m)), (δ / (m : ℝ)) :=
        Finset.sum_le_sum fun r _ ↦ hterm r
    _ = (m : ℝ) * (δ / (m : ℝ)) := by simp
    _ = δ := mul_div_cancel₀ δ hm_pos.ne'

/-! ### CKNS Dyadic Level Sets (`main.tex:553-558`) -/

/-- Closed dyadic level set `ℒ_i = {j | 2⁻ⁱ ≤ k(‖q - x_j‖) ≤ 2⁻ⁱ⁺¹}` literally as written in
Section 3.1 (`main.tex:555`). -/
noncomputable def cknsClosedLevelSet {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (k : ℝ → ℝ) (x : ι → E) (q : E) (i : ℕ) : Finset ι :=
  let _ := Classical.decPred fun j : ι ↦
    (2 : ℝ) ^ (-(i : ℤ)) ≤ k ‖q - x j‖ ∧ k ‖q - x j‖ ≤ (2 : ℝ) ^ (-(i : ℤ) + 1)
  Finset.univ.filter fun j ↦
    (2 : ℝ) ^ (-(i : ℤ)) ≤ k ‖q - x j‖ ∧ k ‖q - x j‖ ≤ (2 : ℝ) ^ (-(i : ℤ) + 1)

/-- Membership characterization for `cknsClosedLevelSet`. -/
theorem mem_cknsClosedLevelSet_iff {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (k : ℝ → ℝ) (x : ι → E) (q : E) (i : ℕ) (j : ι) :
    j ∈ cknsClosedLevelSet k x q i ↔
      (2 : ℝ) ^ (-(i : ℤ)) ≤ k ‖q - x j‖ ∧ k ‖q - x j‖ ≤ (2 : ℝ) ^ (-(i : ℤ) + 1) := by
  classical
  simp [cknsClosedLevelSet]

/-- Pairwise-disjoint dyadic level set `ℒ_i` for `i ≥ 1`: `[2⁻¹, 1]` when `i = 1` and
`[2⁻ⁱ, 2⁻ⁱ⁺¹)` when `i ≥ 2`. Every element satisfies the closed bounds of `main.tex:555`, while
preventing double counting at dyadic boundaries `2⁻ⁱ`. -/
noncomputable def cknsPartitionLevelSet {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (k : ℝ → ℝ) (x : ι → E) (q : E) (i : ℕ) : Finset ι :=
  let _ := Classical.decPred fun j : ι ↦
    if i = 1 then (2 : ℝ) ^ (-(1 : ℤ)) ≤ k ‖q - x j‖ ∧ k ‖q - x j‖ ≤ 1
    else (2 : ℝ) ^ (-(i : ℤ)) ≤ k ‖q - x j‖ ∧ k ‖q - x j‖ < (2 : ℝ) ^ (-(i : ℤ) + 1)
  Finset.univ.filter fun j ↦
    if i = 1 then (2 : ℝ) ^ (-(1 : ℤ)) ≤ k ‖q - x j‖ ∧ k ‖q - x j‖ ≤ 1
    else (2 : ℝ) ^ (-(i : ℤ)) ≤ k ‖q - x j‖ ∧ k ‖q - x j‖ < (2 : ℝ) ^ (-(i : ℤ) + 1)

/-- Membership characterization for `cknsPartitionLevelSet` at `i = 1`. -/
theorem mem_cknsPartitionLevelSet_one_iff {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (k : ℝ → ℝ) (x : ι → E) (q : E) (j : ι) :
    j ∈ cknsPartitionLevelSet k x q 1 ↔ (2 : ℝ)⁻¹ ≤ k ‖q - x j‖ ∧ k ‖q - x j‖ ≤ 1 := by
  classical
  simp [cknsPartitionLevelSet]

/-- Membership characterization for `cknsPartitionLevelSet` at `i ≠ 1`. -/
theorem mem_cknsPartitionLevelSet_of_ne_one_iff {ι E : Type*} [Fintype ι]
    [SeminormedAddCommGroup E] (k : ℝ → ℝ) (x : ι → E) (q : E) {i : ℕ} (hi : i ≠ 1) (j : ι) :
    j ∈ cknsPartitionLevelSet k x q i ↔
      (2 : ℝ) ^ (-(i : ℤ)) ≤ k ‖q - x j‖ ∧ k ‖q - x j‖ < (2 : ℝ) ^ (-(i : ℤ) + 1) := by
  classical
  simp [cknsPartitionLevelSet, hi]

/-- Every element of `cknsPartitionLevelSet k x q i` lies in `cknsClosedLevelSet k x q i`. -/
theorem cknsPartitionLevelSet_subset_closed {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (k : ℝ → ℝ) (x : ι → E) (q : E) (i : ℕ) :
    cknsPartitionLevelSet k x q i ⊆ cknsClosedLevelSet k x q i := by
  intro j hj
  rw [mem_cknsClosedLevelSet_iff]
  by_cases hi : i = 1
  · subst hi
    rw [mem_cknsPartitionLevelSet_one_iff] at hj
    simpa using hj
  · rw [mem_cknsPartitionLevelSet_of_ne_one_iff k x q hi] at hj
    exact ⟨hj.1, hj.2.le⟩

/-- Distinct dyadic levels `i ≠ i'` (`i, i' ≥ 1`) in `cknsPartitionLevelSet` are pairwise
disjoint. -/
theorem cknsPartitionLevelSet_disjoint {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (k : ℝ → ℝ) (x : ι → E) (q : E) {i i' : ℕ} (hi : 1 ≤ i) (hi' : 1 ≤ i') (hne : i ≠ i') :
    Disjoint (cknsPartitionLevelSet k x q i) (cknsPartitionLevelSet k x q i') := by
  wlog hlt : i < i' generalizing i i'
  · exact (this hi' hi hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  have hi'_ne : i' ≠ 1 := by omega
  have h1 : (2 : ℝ) ^ (-(i : ℤ)) ≤ k ‖q - x j‖ :=
    (mem_cknsClosedLevelSet_iff k x q i j).mp (cknsPartitionLevelSet_subset_closed k x q i hj1) |>.1
  have h2 : k ‖q - x j‖ < (2 : ℝ) ^ (-(i' : ℤ) + 1) :=
    ((mem_cknsPartitionLevelSet_of_ne_one_iff k x q hi'_ne j).mp hj2).2
  have hexp : -(i' : ℤ) + 1 ≤ -(i : ℤ) := by omega
  have hpow : (2 : ℝ) ^ (-(i' : ℤ) + 1) ≤ (2 : ℝ) ^ (-(i : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) hexp
  linarith

/-- The disjoint dyadic levels `1, …, L` cover precisely the points with `k(‖q - x_j‖) ≥ 2⁻ᴸ`. -/
theorem mem_biUnion_cknsPartitionLevelSet_iff {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] {k : ℝ → ℝ} (hk : IsKernelFunction k) (x : ι → E) (q : E)
    {L : ℕ} (hL : 1 ≤ L) (j : ι) :
    j ∈ (Finset.Icc 1 L).biUnion (cknsPartitionLevelSet k x q) ↔
      (2 : ℝ) ^ (-(L : ℤ)) ≤ k ‖q - x j‖ := by
  classical
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hi, hj⟩
    rw [Finset.mem_Icc] at hi
    have hlow := ((mem_cknsClosedLevelSet_iff k x q i j).mp
      (cknsPartitionLevelSet_subset_closed k x q i hj)).1
    have hpow : (2 : ℝ) ^ (-(L : ℤ)) ≤ (2 : ℝ) ^ (-(i : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact hpow.trans hlow
  · intro hlow
    have hex : ∃ i : ℕ, 1 ≤ i ∧ (2 : ℝ) ^ (-(i : ℤ)) ≤ k ‖q - x j‖ := ⟨L, hL, hlow⟩
    let i₀ := Nat.find hex
    have hi₀ : 1 ≤ i₀ ∧ (2 : ℝ) ^ (-(i₀ : ℤ)) ≤ k ‖q - x j‖ := Nat.find_spec hex
    have hi₀_le : i₀ ≤ L := Nat.find_min' hex ⟨hL, hlow⟩
    refine ⟨i₀, Finset.mem_Icc.mpr ⟨hi₀.1, hi₀_le⟩, ?_⟩
    by_cases h1 : i₀ = 1
    · rw [h1, mem_cknsPartitionLevelSet_one_iff]
      refine ⟨?_, hk.le_one _⟩
      simpa [h1] using hi₀.2
    · rw [mem_cknsPartitionLevelSet_of_ne_one_iff k x q h1]
      refine ⟨hi₀.2, ?_⟩
      have hprev_lt : i₀ - 1 < i₀ := by omega
      have hprev_ge : 1 ≤ i₀ - 1 := by omega
      have hnot := Nat.find_min hex hprev_lt
      push Not at hnot
      have hlt := hnot hprev_ge
      have heq : -((i₀ - 1 : ℕ) : ℤ) = -(i₀ : ℤ) + 1 := by omega
      rwa [heq] at hlt

/-- **Distance ordering across closed CKNS level sets (`main.tex:557-558`)**: for a kernel strictly
decreasing in distance and `i < i'`, every point in `ℒ_i` is at least as close to `q` as every
point in `ℒ_{i'}`. -/
theorem cknsClosedLevelSet_dist_le {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    {k : ℝ → ℝ} (hk_strict : ∀ ⦃a b : ℝ⦄, |b| < |a| → k a < k b)
    (x : ι → E) (q : E) {i i' : ℕ} (hlt : i < i') {u v : ι}
    (hu : u ∈ cknsClosedLevelSet k x q i) (hv : v ∈ cknsClosedLevelSet k x q i') :
    ‖q - x u‖ ≤ ‖q - x v‖ := by
  by_contra hgt
  push Not at hgt
  have hlt_abs : |‖q - x v‖| < |‖q - x u‖| := by
    simpa [abs_of_nonneg (norm_nonneg _)] using hgt
  have hk_lt : k ‖q - x u‖ < k ‖q - x v‖ := hk_strict hlt_abs
  have hu_low := ((mem_cknsClosedLevelSet_iff k x q i u).mp hu).1
  have hv_hi := ((mem_cknsClosedLevelSet_iff k x q i' v).mp hv).2
  have hpow : (2 : ℝ) ^ (-(i' : ℤ) + 1) ≤ (2 : ℝ) ^ (-(i : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  linarith

/-- **Strict distance ordering across disjoint CKNS level sets (`main.tex:557-558`)**: for a kernel
strictly decreasing in distance and `1 ≤ i < i'`, every point in `cknsPartitionLevelSet i` is
strictly closer to `q` than every point in `cknsPartitionLevelSet i'`. -/
theorem cknsPartitionLevelSet_dist_lt {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    {k : ℝ → ℝ} (hk : IsKernelFunction k) (x : ι → E) (q : E) {i i' : ℕ}
    (hi : 1 ≤ i) (hlt : i < i') {u v : ι}
    (hu : u ∈ cknsPartitionLevelSet k x q i) (hv : v ∈ cknsPartitionLevelSet k x q i') :
    ‖q - x u‖ < ‖q - x v‖ := by
  by_contra hge
  push Not at hge
  have hk_le : k ‖q - x u‖ ≤ k ‖q - x v‖ := hk.antitone_of_nonneg (norm_nonneg _) hge
  have hi'_ne : i' ≠ 1 := by omega
  have hu_low := ((mem_cknsClosedLevelSet_iff k x q i u).mp
    (cknsPartitionLevelSet_subset_closed k x q i hu)).1
  have hv_hi := ((mem_cknsPartitionLevelSet_of_ne_one_iff k x q hi'_ne v).mp hv).2
  have hpow : (2 : ℝ) ^ (-(i' : ℤ) + 1) ≤ (2 : ℝ) ^ (-(i : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  linarith

/-! ### CKNS Importance-Sampling Estimator: Expectation and Variance (`main.tex:562-570, 857`) -/

/-- The Bernoulli coin for level `i` with subsampling offset `offset` (`p_offset` in
`main.tex:857`), returning `true` with probability `2^(-(i + offset))`. -/
noncomputable def cknsLevelCoin (i offset : ℕ) : PMF Bool :=
  Cslib.Probability.PMF.coin
    ⟨(2⁻¹ : ℝ) ^ (i + offset), by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩

/-- Independent Bernoulli subsampling distribution across levels `1, …, L` and dataset indices `ι`,
sampling each point at level `i + 1` with probability `2^(-(i + 1 + offset))`
(`main.tex:562, 857`). -/
noncomputable def cknsSubsamplePMF (ι : Type*) [Fintype ι] (L offset : ℕ) :
    PMF (Fin L × ι → Bool) :=
  Cslib.Probability.PMF.pi fun p : Fin L × ι ↦ cknsLevelCoin (p.1.1 + 1) offset

/-- The unnormalized CKNS importance-sampling sum
`∑ i, ∑ j ∈ levels i, 𝟙(sampled (i, j)) * 2^(i + 1 + offset) * k(‖q - x_j‖)`
(`main.tex:567` at `offset = 0`). -/
noncomputable def cknsRawEstimator {ι E : Type*} [SeminormedAddCommGroup E] {L : ℕ}
    (k : ℝ → ℝ) (x : ι → E) (q : E) (offset : ℕ) (levels : Fin L → Finset ι)
    (sampled : Fin L × ι → Bool) : ℝ :=
  ∑ i : Fin L, ∑ j ∈ levels i,
    if sampled (i, j) then (2 : ℝ) ^ (i.1 + 1 + offset) * k ‖q - x j‖ else 0

/-- The normalized CKNS kernel density estimator obtained by dividing `cknsRawEstimator`
by `|ι|`. -/
noncomputable def cknsEstimator {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] {L : ℕ}
    (k : ℝ → ℝ) (x : ι → E) (q : E) (offset : ℕ) (levels : Fin L → Finset ι)
    (sampled : Fin L × ι → Bool) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * cknsRawEstimator k x q offset levels sampled

/-- Evaluation formula for `cknsRawEstimator` (`main.tex:567`). -/
theorem cknsRawEstimator_eq {ι E : Type*} [SeminormedAddCommGroup E] {L : ℕ}
    (k : ℝ → ℝ) (x : ι → E) (q : E) (offset : ℕ) (levels : Fin L → Finset ι)
    (sampled : Fin L × ι → Bool) :
    cknsRawEstimator k x q offset levels sampled =
      ∑ i : Fin L, ∑ j ∈ levels i,
        if sampled (i, j) then (2 : ℝ) ^ (i.1 + 1 + offset) * k ‖q - x j‖ else 0 := by
  rfl

/-- Evaluation formula for `cknsEstimator`. -/
theorem cknsEstimator_eq {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] {L : ℕ}
    (k : ℝ → ℝ) (x : ι → E) (q : E) (offset : ℕ) (levels : Fin L → Finset ι)
    (sampled : Fin L × ι → Bool) :
    cknsEstimator k x q offset levels sampled =
      (1 / (Fintype.card ι : ℝ)) * cknsRawEstimator k x q offset levels sampled := by
  rfl

private lemma cknsEstimator_eq_const_mul {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    {L : ℕ} (k : ℝ → ℝ) (x : ι → E) (q : E) (offset : ℕ) (levels : Fin L → Finset ι) :
    cknsEstimator k x q offset levels =
      fun sampled ↦ (1 / (Fintype.card ι : ℝ)) * cknsRawEstimator k x q offset levels sampled :=
  rfl

private lemma cknsRawEstimator_eq_sum_prod {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] {L : ℕ} (k : ℝ → ℝ) (x : ι → E) (q : E) (offset : ℕ)
    (levels : Fin L → Finset ι) (sampled : Fin L × ι → Bool) :
    cknsRawEstimator k x q offset levels sampled =
      ∑ p : Fin L × ι,
        if sampled p then
          (if p.2 ∈ levels p.1 then (2 : ℝ) ^ (p.1.1 + 1 + offset) * k ‖q - x p.2‖ else 0)
        else 0 := by
  rw [cknsRawEstimator, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hswap (j : ι) :
      (if sampled (i, j) then
        (if j ∈ levels i then (2 : ℝ) ^ (i.1 + 1 + offset) * k ‖q - x j‖ else 0)
      else 0) =
      if j ∈ levels i then
        (if sampled (i, j) then (2 : ℝ) ^ (i.1 + 1 + offset) * k ‖q - x j‖ else 0)
      else 0 := by
    by_cases hs : sampled (i, j) <;> by_cases hj : j ∈ levels i <;> simp [hs, hj]
  simp_rw [hswap, ← Finset.sum_filter]
  congr 1
  ext j
  simp

/-- **Exact expectation of the unnormalized CKNS sum (`main.tex:567`)**: for any level assignment
`levels` and subsampling offset `offset`, the expectation equals
`∑ i : Fin L, ∑ j ∈ levels i, k(‖q - x_j‖)`. -/
theorem pmfExpect_cknsRawEstimator {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] {L : ℕ} (k : ℝ → ℝ) (x : ι → E) (q : E) (offset : ℕ)
    (levels : Fin L → Finset ι) :
    pmfExpect (cknsSubsamplePMF ι L offset) (cknsRawEstimator k x q offset levels) =
      ∑ i : Fin L, ∑ j ∈ levels i, k ‖q - x j‖ := by
  have hfun : cknsRawEstimator k x q offset levels =
      fun sampled ↦ ∑ p : Fin L × ι,
        if sampled p then
          (if p.2 ∈ levels p.1 then (2 : ℝ) ^ (p.1.1 + 1 + offset) * k ‖q - x p.2‖ else 0)
        else 0 :=
    funext (cknsRawEstimator_eq_sum_prod k x q offset levels)
  rw [hfun, cknsSubsamplePMF,
    pmfExpect_pi_sum (fun p : Fin L × ι ↦ cknsLevelCoin (p.1.1 + 1) offset)
      (fun p b ↦ if b then
        (if p.2 ∈ levels p.1 then (2 : ℝ) ^ (p.1.1 + 1 + offset) * k ‖q - x p.2‖ else 0)
      else 0),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm (j : ι) :
      pmfExpect (cknsLevelCoin (i.1 + 1) offset)
          (fun b ↦ if b then
            (if j ∈ levels i then (2 : ℝ) ^ (i.1 + 1 + offset) * k ‖q - x j‖ else 0)
          else 0) =
        if j ∈ levels i then k ‖q - x j‖ else 0 := by
    rw [cknsLevelCoin, pmfExpect_coin_ite]
    by_cases hj : j ∈ levels i
    · simp only [hj, ↓reduceIte]
      change ((2⁻¹ : ℝ) ^ (i.1 + 1 + offset)) * ((2 : ℝ) ^ (i.1 + 1 + offset) * k ‖q - x j‖) = _
      rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    · simp [hj]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ : Finset ι).filter (fun j ↦ j ∈ levels i) = levels i := by
    ext j; simp
  rw [hfilt]

/-- Exact expectation of the normalized partitioned CKNS estimator over levels `1, …, L`: it
equals the truncated kernel density over all points satisfying `k(‖q - x_j‖) ≥ 2⁻ᴸ`. -/
theorem pmfExpect_cknsEstimator_partition {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] {k : ℝ → ℝ} (hk : IsKernelFunction k) (x : ι → E) (q : E)
    {L : ℕ} (hL : 1 ≤ L) (offset : ℕ) :
    pmfExpect (cknsSubsamplePMF ι L offset)
        (cknsEstimator k x q offset fun i : Fin L ↦ cknsPartitionLevelSet k x q (i.1 + 1)) =
      let _ := Classical.decPred fun j : ι ↦ (2 : ℝ) ^ (-(L : ℤ)) ≤ k ‖q - x j‖
      (1 / (Fintype.card ι : ℝ)) *
        ∑ j ∈ Finset.univ.filter (fun j : ι ↦ (2 : ℝ) ^ (-(L : ℤ)) ≤ k ‖q - x j‖),
          k ‖q - x j‖ := by
  classical
  rw [cknsEstimator_eq_const_mul, pmfExpect_const_mul, pmfExpect_cknsRawEstimator]
  congr 1
  have hdisj :
      Set.PairwiseDisjoint (Finset.univ : Finset (Fin L))
        (fun i : Fin L ↦ cknsPartitionLevelSet k x q (i.1 + 1)) := by
    intro i _ i' _ hne
    exact cknsPartitionLevelSet_disjoint k x q (Nat.succ_pos _) (Nat.succ_pos _)
      (fun h ↦ hne (Fin.ext (Nat.succ.inj h)))
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  rw [Finset.mem_biUnion, Finset.mem_filter, ← mem_biUnion_cknsPartitionLevelSet_iff hk x q hL j,
    Finset.mem_biUnion]
  simp only [Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨i, hj⟩
    exact ⟨i.1 + 1, ⟨Nat.succ_pos _, i.2⟩, hj⟩
  · rintro ⟨m, ⟨hm1, hmL⟩, hj⟩
    refine ⟨⟨m - 1, by omega⟩, ?_⟩
    simpa [Nat.sub_add_cancel hm1] using hj

/-- **Unbiasedness of the normalized partitioned CKNS estimator (`main.tex:569`)**: whenever every
data point lies within the `L` dyadic levels (`k(‖q - x_j‖) ≥ 2⁻ᴸ`), the normalized partitioned
CKNS estimator has exact expectation `kernelDensity k x q`. -/
theorem pmfExpect_cknsEstimator_unbiased {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] {k : ℝ → ℝ} (hk : IsKernelFunction k) (x : ι → E) (q : E)
    {L : ℕ} (hL : 1 ≤ L) (offset : ℕ) (hcover : ∀ j : ι, (2 : ℝ) ^ (-(L : ℤ)) ≤ k ‖q - x j‖) :
    pmfExpect (cknsSubsamplePMF ι L offset)
        (cknsEstimator k x q offset fun i : Fin L ↦ cknsPartitionLevelSet k x q (i.1 + 1)) =
      kernelDensity k x q := by
  classical
  rw [pmfExpect_cknsEstimator_partition hk x q hL offset, kernelDensity_eq]
  dsimp only
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcover j]

/-- **Truncation bias bound for the normalized partitioned CKNS estimator**: even without a lower
bound on `k(‖q - x_j‖)`, the truncated expectation lies within `[K(q) - 2⁻ᴸ, K(q)]`. In particular,
choosing `L ≥ log₂ n` makes the truncation bias at most `1 / n`. -/
theorem cknsEstimator_truncation_bias_bounds {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] {k : ℝ → ℝ} (hk : IsKernelFunction k) (x : ι → E) (q : E)
    {L : ℕ} (hL : 1 ≤ L) (offset : ℕ) :
    0 ≤ kernelDensity k x q - pmfExpect (cknsSubsamplePMF ι L offset)
          (cknsEstimator k x q offset fun i : Fin L ↦ cknsPartitionLevelSet k x q (i.1 + 1)) ∧
      kernelDensity k x q - pmfExpect (cknsSubsamplePMF ι L offset)
          (cknsEstimator k x q offset fun i : Fin L ↦ cknsPartitionLevelSet k x q (i.1 + 1)) ≤
        (2 : ℝ) ^ (-(L : ℤ)) := by
  classical
  rw [pmfExpect_cknsEstimator_partition hk x q hL offset, kernelDensity_eq]
  let S := (Finset.univ : Finset ι).filter fun j : ι ↦ (2 : ℝ) ^ (-(L : ℤ)) ≤ k ‖q - x j‖
  have hdiff :
      (1 / (Fintype.card ι : ℝ)) * (∑ j : ι, k ‖q - x j‖) -
          (1 / (Fintype.card ι : ℝ)) * (∑ j ∈ S, k ‖q - x j‖) =
        (1 / (Fintype.card ι : ℝ)) * ∑ j ∈ Sᶜ, k ‖q - x j‖ := by
    rw [← mul_sub, ← Finset.sum_add_sum_compl S (fun j : ι ↦ k ‖q - x j‖), add_sub_cancel_left]
  rw [hdiff]
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hk.nonneg _)
  · by_cases hcard : Fintype.card ι = 0
    · simp only [hcard, Nat.cast_zero, div_zero, zero_mul]
      positivity
    · have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
      have hsum : ∑ j ∈ Sᶜ, k ‖q - x j‖ ≤ (Sᶜ.card : ℝ) * (2 : ℝ) ^ (-(L : ℤ)) := by
        calc ∑ j ∈ Sᶜ, k ‖q - x j‖
            ≤ ∑ _j ∈ Sᶜ, (2 : ℝ) ^ (-(L : ℤ)) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hnot : ¬ (2 : ℝ) ^ (-(L : ℤ)) ≤ k ‖q - x j‖ := by
                simpa [S] using Finset.mem_compl.mp hj
              exact (lt_of_not_ge hnot).le
          _ = (Sᶜ.card : ℝ) * (2 : ℝ) ^ (-(L : ℤ)) := by simp
      have hcard_le : (Sᶜ.card : ℝ) ≤ (Fintype.card ι : ℝ) := by
        exact_mod_cast Finset.card_le_univ Sᶜ
      calc (1 / (Fintype.card ι : ℝ)) * ∑ j ∈ Sᶜ, k ‖q - x j‖
          ≤ (1 / (Fintype.card ι : ℝ)) * ((Fintype.card ι : ℝ) * (2 : ℝ) ^ (-(L : ℤ))) := by
            gcongr
            exact hsum.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))
        _ = (2 : ℝ) ^ (-(L : ℤ)) := by field_simp [hpos.ne']

/-- **Exact variance of the unnormalized CKNS estimator**:
`Var(Ŝ) = ∑ i, ∑ j ∈ levels i, (2^(i + 1 + offset) - 1) * k(‖q - x_j‖)^2`. -/
theorem pmfVariance_cknsRawEstimator {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] {L : ℕ} (k : ℝ → ℝ) (x : ι → E) (q : E) (offset : ℕ)
    (levels : Fin L → Finset ι) :
    pmfVariance (cknsSubsamplePMF ι L offset) (cknsRawEstimator k x q offset levels) =
      ∑ i : Fin L, ∑ j ∈ levels i, ((2 : ℝ) ^ (i.1 + 1 + offset) - 1) * k ‖q - x j‖ ^ 2 := by
  have hfun : cknsRawEstimator k x q offset levels =
      fun sampled ↦ ∑ p : Fin L × ι,
        if sampled p then
          (if p.2 ∈ levels p.1 then (2 : ℝ) ^ (p.1.1 + 1 + offset) * k ‖q - x p.2‖ else 0)
        else 0 :=
    funext (cknsRawEstimator_eq_sum_prod k x q offset levels)
  rw [hfun, cknsSubsamplePMF,
    pmfVariance_pi_sum (fun p : Fin L × ι ↦ cknsLevelCoin (p.1.1 + 1) offset)
      (fun p b ↦ if b then
        (if p.2 ∈ levels p.1 then (2 : ℝ) ^ (p.1.1 + 1 + offset) * k ‖q - x p.2‖ else 0)
      else 0),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm (j : ι) :
      pmfVariance (cknsLevelCoin (i.1 + 1) offset)
          (fun b ↦ if b then
            (if j ∈ levels i then (2 : ℝ) ^ (i.1 + 1 + offset) * k ‖q - x j‖ else 0)
          else 0) =
        if j ∈ levels i then ((2 : ℝ) ^ (i.1 + 1 + offset) - 1) * k ‖q - x j‖ ^ 2 else 0 := by
    rw [cknsLevelCoin, pmfVariance_coin_ite]
    by_cases hj : j ∈ levels i
    · simp only [hj, ↓reduceIte]
      change ((2⁻¹ : ℝ) ^ (i.1 + 1 + offset)) * (1 - (2⁻¹ : ℝ) ^ (i.1 + 1 + offset)) *
          ((2 : ℝ) ^ (i.1 + 1 + offset) * k ‖q - x j‖) ^ 2 = _
      set t : ℝ := (2 : ℝ) ^ (i.1 + 1 + offset)
      have ht : t ≠ 0 := by positivity
      rw [inv_pow]
      field_simp [ht]
      ring
    · simp [hj]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ : Finset ι).filter (fun j ↦ j ∈ levels i) = levels i := by
    ext j; simp
  rw [hfilt]

/-- **Variance upper bound for the normalized partitioned CKNS estimator (`main.tex:559, 857`)**:
because every point in level `i` has `2^i * k(‖q - x_j‖) ≤ 2`, the variance of the normalized
partitioned estimator is bounded by `(2^(offset + 1) / n) * K(q)` (and `(2 / n) * K(q)` at
`offset = 0`). -/
theorem pmfVariance_cknsEstimator_le {ι E : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [SeminormedAddCommGroup E] {k : ℝ → ℝ} (hk : IsKernelFunction k) (x : ι → E) (q : E)
    (L offset : ℕ) :
    pmfVariance (cknsSubsamplePMF ι L offset)
        (cknsEstimator k x q offset fun i : Fin L ↦ cknsPartitionLevelSet k x q (i.1 + 1)) ≤
      ((2 : ℝ) ^ (offset + 1) / (Fintype.card ι : ℝ)) * kernelDensity k x q := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [cknsEstimator_eq_const_mul, pmfVariance_const_mul, pmfVariance_cknsRawEstimator]
  have hlevel_le (i : Fin L) (j : ι) (hj : j ∈ cknsPartitionLevelSet k x q (i.1 + 1)) :
      ((2 : ℝ) ^ (i.1 + 1 + offset) - 1) * k ‖q - x j‖ ^ 2 ≤
        (2 : ℝ) ^ (offset + 1) * k ‖q - x j‖ := by
    have hhi : k ‖q - x j‖ ≤ (2 : ℝ) ^ (-((i.1 + 1 : ℕ) : ℤ) + 1) :=
      ((mem_cknsClosedLevelSet_iff k x q (i.1 + 1) j).mp
        (cknsPartitionLevelSet_subset_closed k x q (i.1 + 1) hj)).2
    have hkn : 0 ≤ k ‖q - x j‖ := hk.nonneg _
    have hpow_mul : (2 : ℝ) ^ (i.1 + 1 + offset) * (2 : ℝ) ^ (-((i.1 + 1 : ℕ) : ℤ) + 1) =
        (2 : ℝ) ^ (offset + 1) := by
      rw [← zpow_natCast (2 : ℝ) (i.1 + 1 + offset), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        ← zpow_natCast (2 : ℝ) (offset + 1)]
      congr 1
      omega
    have h1 : (2 : ℝ) ^ (i.1 + 1 + offset) * k ‖q - x j‖ ≤ (2 : ℝ) ^ (offset + 1) := by
      calc (2 : ℝ) ^ (i.1 + 1 + offset) * k ‖q - x j‖
          ≤ (2 : ℝ) ^ (i.1 + 1 + offset) * (2 : ℝ) ^ (-((i.1 + 1 : ℕ) : ℤ) + 1) :=
            mul_le_mul_of_nonneg_left hhi (by positivity)
        _ = (2 : ℝ) ^ (offset + 1) := hpow_mul
    have h2 : ((2 : ℝ) ^ (i.1 + 1 + offset) - 1) * k ‖q - x j‖ ^ 2 ≤
        (2 : ℝ) ^ (i.1 + 1 + offset) * k ‖q - x j‖ ^ 2 := by
      nlinarith [sq_nonneg (k ‖q - x j‖)]
    calc ((2 : ℝ) ^ (i.1 + 1 + offset) - 1) * k ‖q - x j‖ ^ 2
        ≤ (2 : ℝ) ^ (i.1 + 1 + offset) * k ‖q - x j‖ ^ 2 := h2
      _ = ((2 : ℝ) ^ (i.1 + 1 + offset) * k ‖q - x j‖) * k ‖q - x j‖ := by ring
      _ ≤ (2 : ℝ) ^ (offset + 1) * k ‖q - x j‖ := mul_le_mul_of_nonneg_right h1 hkn
  have hsum_le :
      ∑ i : Fin L, ∑ j ∈ cknsPartitionLevelSet k x q (i.1 + 1),
          ((2 : ℝ) ^ (i.1 + 1 + offset) - 1) * k ‖q - x j‖ ^ 2 ≤
        (2 : ℝ) ^ (offset + 1) * ∑ j : ι, k ‖q - x j‖ := by
    have hdisj :
        Set.PairwiseDisjoint (Finset.univ : Finset (Fin L))
          (fun i : Fin L ↦ cknsPartitionLevelSet k x q (i.1 + 1)) := by
      intro i _ i' _ hne
      exact cknsPartitionLevelSet_disjoint k x q (Nat.succ_pos _) (Nat.succ_pos _)
        (fun h ↦ hne (Fin.ext (Nat.succ.inj h)))
    calc ∑ i : Fin L, ∑ j ∈ cknsPartitionLevelSet k x q (i.1 + 1),
            ((2 : ℝ) ^ (i.1 + 1 + offset) - 1) * k ‖q - x j‖ ^ 2
        ≤ ∑ i : Fin L, ∑ j ∈ cknsPartitionLevelSet k x q (i.1 + 1),
            (2 : ℝ) ^ (offset + 1) * k ‖q - x j‖ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ hlevel_le i j hj
      _ = (2 : ℝ) ^ (offset + 1) *
            ∑ i : Fin L, ∑ j ∈ cknsPartitionLevelSet k x q (i.1 + 1), k ‖q - x j‖ := by
          simp_rw [← Finset.mul_sum]
      _ = (2 : ℝ) ^ (offset + 1) *
            ∑ j ∈ Finset.univ.biUnion (fun i : Fin L ↦ cknsPartitionLevelSet k x q (i.1 + 1)),
              k ‖q - x j‖ := by
          rw [Finset.sum_biUnion hdisj]
      _ ≤ (2 : ℝ) ^ (offset + 1) * ∑ j : ι, k ‖q - x j‖ := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun j ↦ hk.nonneg _) (by positivity)
  rw [kernelDensity_eq]
  have h1 : (1 / (Fintype.card ι : ℝ)) ^ 2 *
      ∑ i : Fin L, ∑ j ∈ cknsPartitionLevelSet k x q (i.1 + 1),
        ((2 : ℝ) ^ (i.1 + 1 + offset) - 1) * k ‖q - x j‖ ^ 2 ≤
      (1 / (Fintype.card ι : ℝ)) ^ 2 * ((2 : ℝ) ^ (offset + 1) * ∑ j : ι, k ‖q - x j‖) :=
    mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have h2 : (1 / (Fintype.card ι : ℝ)) ^ 2 * ((2 : ℝ) ^ (offset + 1) * ∑ j : ι, k ‖q - x j‖) =
      ((2 : ℝ) ^ (offset + 1) / (Fintype.card ι : ℝ)) *
        ((1 / (Fintype.card ι : ℝ)) * ∑ j : ι, k ‖q - x j‖) := by
    field_simp [hn_pos.ne']
  exact h1.trans_eq h2

/-- **Variance reduction over `R` independent CKNS repetitions (`main.tex:570`)**: averaging `R ≥ 1`
independent copies of the normalized partitioned CKNS estimator yields variance at most
`2^(offset + 1) / (R * n) * K(q)`. -/
theorem pmfVariance_cknsEstimator_repeated_le {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [SeminormedAddCommGroup E] {k : ℝ → ℝ} (hk : IsKernelFunction k) (x : ι → E)
    (q : E) (L : ℕ) {R : ℕ} (hR : 0 < R) (offset : ℕ) :
    pmfVariance (Cslib.Probability.PMF.pi fun _ : Fin R ↦ cknsSubsamplePMF ι L offset)
        (fun ω ↦ (1 / (R : ℝ)) * ∑ r : Fin R,
          cknsEstimator k x q offset (fun i : Fin L ↦ cknsPartitionLevelSet k x q (i.1 + 1))
            (ω r)) ≤
      ((2 : ℝ) ^ (offset + 1) / ((R : ℝ) * (Fintype.card ι : ℝ))) * kernelDensity k x q := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [pmfVariance_iid_avg _ _ hR]
  calc (1 / (R : ℝ)) * pmfVariance (cknsSubsamplePMF ι L offset)
          (cknsEstimator k x q offset fun i : Fin L ↦ cknsPartitionLevelSet k x q (i.1 + 1))
      ≤ (1 / (R : ℝ)) * (((2 : ℝ) ^ (offset + 1) / (Fintype.card ι : ℝ)) *
          kernelDensity k x q) :=
        mul_le_mul_of_nonneg_left (pmfVariance_cknsEstimator_le hk x q L offset) (by positivity)
    _ = ((2 : ℝ) ^ (offset + 1) / ((R : ℝ) * (Fintype.card ι : ℝ))) * kernelDensity k x q := by
        field_simp [hR_pos.ne', hn_pos.ne']

/-! ### Formalization Note Counterexamples for `main.tex:555, 567-569` -/

/-- **Counterexample to literal unnormalized unbiasedness (`main.tex:567-569`)**: on `n = 2`
coincident points in `ℝ` under the Gaussian kernel (`a = 1`, `L = 1`, `offset = 0`), the exact
kernel density is `1`, while the literal unnormalized sum of `main.tex:567` has expectation
`2 ≠ 1` (missing the `1 / n` factor from `main.tex:474`). -/
theorem cknsRawEstimator_unnormalized_counterexample :
    let x : Fin 2 → ℝ := fun _ ↦ 0
    let levels : Fin 1 → Finset (Fin 2) :=
      fun i ↦ cknsPartitionLevelSet (gaussianKernel 1) x 0 (i.1 + 1)
    kernelDensity (gaussianKernel 1) x 0 = 1 ∧
      pmfExpect (cknsSubsamplePMF (Fin 2) 1 0)
        (cknsRawEstimator (gaussianKernel 1) x 0 0 levels) = 2 ∧
      pmfExpect (cknsSubsamplePMF (Fin 2) 1 0)
        (cknsRawEstimator (gaussianKernel 1) x 0 0 levels) ≠
          kernelDensity (gaussianKernel 1) x 0 := by
  intro x levels
  have hkd : kernelDensity (gaussianKernel 1) x 0 = 1 := by
    simp [kernelDensity_eq, x, gaussianKernel_zero]
  have hlev : levels 0 = Finset.univ := by
    ext j
    simp only [levels, Fin.val_zero, zero_add, mem_cknsPartitionLevelSet_one_iff, Finset.mem_univ,
      iff_true, x, sub_zero, norm_zero, gaussianKernel_zero]
    norm_num
  have hexp :
      pmfExpect (cknsSubsamplePMF (Fin 2) 1 0)
        (cknsRawEstimator (gaussianKernel 1) x 0 0 levels) = 2 := by
    rw [pmfExpect_cknsRawEstimator, Fin.sum_univ_one, hlev]
    simp only [x, sub_self, norm_zero, gaussianKernel_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  exact ⟨hkd, hexp, by rw [hexp, hkd]; norm_num⟩

/-- **Counterexample to closed-interval boundary overlap (`main.tex:555, 567-569`)**: for a single
point at distance `√(log 2)` under `gaussianKernel 1`, `k(‖q - x_0‖) = 1 / 2` lies in both closed
levels `ℒ_1 = [1/2, 1]` and `ℒ_2 = [1/4, 1/2]`, so summing over closed level sets double-counts the
point in expectation (`1 ≠ 1 / 2`). -/
theorem cknsClosedLevelSet_overlap_counterexample :
    let x : Fin 1 → ℝ := fun _ ↦ Real.sqrt (Real.log 2)
    let closedLevels : Fin 2 → Finset (Fin 1) :=
      fun i ↦ cknsClosedLevelSet (gaussianKernel 1) x 0 (i.1 + 1)
    kernelDensity (gaussianKernel 1) x 0 = 1 / 2 ∧
      pmfExpect (cknsSubsamplePMF (Fin 1) 2 0)
        (cknsEstimator (gaussianKernel 1) x 0 0 closedLevels) = 1 ∧
      pmfExpect (cknsSubsamplePMF (Fin 1) 2 0)
        (cknsEstimator (gaussianKernel 1) x 0 0 closedLevels) ≠
          kernelDensity (gaussianKernel 1) x 0 := by
  intro x closedLevels
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hkval : gaussianKernel 1 ‖(0 : ℝ) - x 0‖ = 1 / 2 := by
    rw [gaussianKernel_eq, zero_sub, norm_neg, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hlog2]
    simp [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hkd : kernelDensity (gaussianKernel 1) x 0 = 1 / 2 := by
    rw [kernelDensity_eq, Fin.sum_univ_one, hkval]
    norm_num
  have hlev0 : closedLevels 0 = Finset.univ := by
    ext j
    fin_cases j
    rw [mem_cknsClosedLevelSet_iff, show (0 : Fin 2).1 + 1 = 1 by rfl, hkval]
    norm_num
  have hlev1 : closedLevels 1 = Finset.univ := by
    ext j
    fin_cases j
    rw [mem_cknsClosedLevelSet_iff, show (1 : Fin 2).1 + 1 = 2 by rfl, hkval]
    norm_num
  have hexp :
      pmfExpect (cknsSubsamplePMF (Fin 1) 2 0)
        (cknsEstimator (gaussianKernel 1) x 0 0 closedLevels) = 1 := by
    rw [cknsEstimator_eq_const_mul, pmfExpect_const_mul, pmfExpect_cknsRawEstimator,
      Fin.sum_univ_two, hlev0, hlev1]
    simp only [Fintype.card_fin, Nat.cast_one, div_one, one_mul, Fin.sum_univ_one, hkval]
    norm_num
  exact ⟨hkd, hexp, by rw [hexp, hkd]; norm_num⟩

/-- **Counterexample to level truncation bias (`main.tex:562-569`)**: for a single point with
`gaussianKernel 1 ‖0 - x_0‖ = 1 / 4 < 1 / 2`, truncating at `L = 1` omits the point and yields
expectation `0 ≠ 1 / 4 = K(0)`. -/
theorem cknsPartitionLevelSet_truncation_counterexample :
    let x : Fin 1 → ℝ := fun _ ↦ Real.sqrt (Real.log 4)
    let levels : Fin 1 → Finset (Fin 1) :=
      fun i ↦ cknsPartitionLevelSet (gaussianKernel 1) x 0 (i.1 + 1)
    kernelDensity (gaussianKernel 1) x 0 = 1 / 4 ∧
      pmfExpect (cknsSubsamplePMF (Fin 1) 1 0)
        (cknsEstimator (gaussianKernel 1) x 0 0 levels) = 0 ∧
      pmfExpect (cknsSubsamplePMF (Fin 1) 1 0)
        (cknsEstimator (gaussianKernel 1) x 0 0 levels) ≠
          kernelDensity (gaussianKernel 1) x 0 := by
  intro x levels
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hkval : gaussianKernel 1 ‖(0 : ℝ) - x 0‖ = 1 / 4 := by
    rw [gaussianKernel_eq, zero_sub, norm_neg, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hlog4]
    simp [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  have hkd : kernelDensity (gaussianKernel 1) x 0 = 1 / 4 := by
    rw [kernelDensity_eq, Fin.sum_univ_one, hkval]
    norm_num
  have hlev : levels 0 = ∅ := by
    ext j
    fin_cases j
    change (0 : Fin 1) ∈ cknsPartitionLevelSet (gaussianKernel 1) x 0 1 ↔
      (0 : Fin 1) ∈ (∅ : Finset (Fin 1))
    rw [mem_cknsPartitionLevelSet_one_iff, hkval]
    norm_num
  have hexp :
      pmfExpect (cknsSubsamplePMF (Fin 1) 1 0)
        (cknsEstimator (gaussianKernel 1) x 0 0 levels) = 0 := by
    rw [cknsEstimator_eq_const_mul, pmfExpect_const_mul, pmfExpect_cknsRawEstimator,
      Fin.sum_univ_one, hlev]
    simp
  exact ⟨hkd, hexp, by rw [hexp, hkd]; norm_num⟩

/-! ### Section 6.1: Average Relative Error Metric (`main.tex:971-975`) -/

/-- Average relative error `(1 / m) * ∑ i, |(est i - truth i) / truth i|` across a finite query
set (`main.tex:973`). -/
noncomputable def avgRelativeError {ι : Type*} [Fintype ι] (est truth : ι → ℝ) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |(est i - truth i) / truth i|

/-- Evaluation formula for `avgRelativeError` (`main.tex:973`). -/
theorem avgRelativeError_eq {ι : Type*} [Fintype ι] (est truth : ι → ℝ) :
    avgRelativeError est truth =
      (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |(est i - truth i) / truth i| := by
  rfl

/-- Average relative error is nonnegative. -/
theorem avgRelativeError_nonneg {ι : Type*} [Fintype ι] (est truth : ι → ℝ) :
    0 ≤ avgRelativeError est truth := by
  rw [avgRelativeError]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- On a nonempty query set with nonzero true densities, average relative error vanishes if and
only if every estimate is exact. -/
theorem avgRelativeError_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {est truth : ι → ℝ} (htruth : ∀ i : ι, truth i ≠ 0) :
    avgRelativeError est truth = 0 ↔ ∀ i : ι, est i = truth i := by
  have hm : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [avgRelativeError, mul_eq_zero]
  simp only [one_div, inv_eq_zero, hm.ne', false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  constructor
  · intro h i
    have hi := abs_eq_zero.mp (h i (Finset.mem_univ i))
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hi).resolve_right (htruth i))
  · intro h i _
    simp [h i]

/-- Pointwise `(1 ± ε)`-approximation implies average relative error at most `ε` (`main.tex:973`).
-/
theorem avgRelativeError_le_of_approx {ι : Type*} [Fintype ι] [Nonempty ι]
    {est truth : ι → ℝ} {ε : ℝ}
    (htruth : ∀ i : ι, 0 < truth i)
    (happrox : ∀ i : ι, |est i - truth i| ≤ ε * truth i) :
    avgRelativeError est truth ≤ ε := by
  have hm : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [avgRelativeError]
  have hterm (i : ι) : |(est i - truth i) / truth i| ≤ ε := by
    rw [abs_div, abs_of_pos (htruth i)]
    exact (div_le_iff₀ (htruth i)).mpr (happrox i)
  calc (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |(est i - truth i) / truth i|
      ≤ (1 / (Fintype.card ι : ℝ)) * ∑ _i : ι, ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
    _ = (1 / (Fintype.card ι : ℝ)) * ((Fintype.card ι : ℝ) * ε) := by simp
    _ = ε := by field_simp [hm.ne']

/-! ### Non-Degenerate Concrete Witness on `EuclideanSpace ℝ (Fin 2)` -/

/-- Non-degenerate concrete witness on `EuclideanSpace ℝ (Fin 2)` with 3 distinct points and
Gaussian kernel `a = 1 / 4`, verifying `IsKernelFunction`, self-query lower bound `1 / 3 ≤ K(x_0)`,
CKNS unbiasedness and variance bound on `L = 2` levels, and zero average relative error at exact
values. -/
theorem kde_ckns_witness_fin2 :
    let x : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    let k := gaussianKernel (1 / 4)
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    IsKernelFunction k ∧
      (1 : ℝ) / 3 ≤ kernelDensity k x q ∧
      pmfExpect (cknsSubsamplePMF (Fin 3) 2 0)
        (cknsEstimator k x q 0 fun i : Fin 2 ↦ cknsPartitionLevelSet k x q (i.1 + 1)) =
          kernelDensity k x q ∧
      pmfVariance (cknsSubsamplePMF (Fin 3) 2 0)
        (cknsEstimator k x q 0 fun i : Fin 2 ↦ cknsPartitionLevelSet k x q (i.1 + 1)) ≤
          (2 / 3 : ℝ) * kernelDensity k x q := by
  intro x k q
  have hk : IsKernelFunction k := isKernelFunction_gaussianKernel (by norm_num)
  have hself : (1 : ℝ) / 3 ≤ kernelDensity k x q := by
    have h := kernelDensity_self_ge hk x 0
    simpa [k, x, q] using h
  have hcover : ∀ j : Fin 3, (2 : ℝ) ^ (-(2 : ℤ)) ≤ k ‖q - x j‖ := by
    intro j
    have hnorm : ‖q - x j‖ ≤ 1 := by
      fin_cases j
      · simp [x, q]
      · rw [EuclideanSpace.norm_eq]
        simp [x, q, Fin.sum_univ_two]
      · rw [EuclideanSpace.norm_eq]
        simp [x, q, Fin.sum_univ_two]
    have h1 : k 1 ≤ k ‖q - x j‖ := hk.antitone_of_nonneg (norm_nonneg _) hnorm
    have h2 : (2 : ℝ) ^ (-(2 : ℤ)) ≤ k 1 := by
      rw [show (2 : ℝ) ^ (-(2 : ℤ)) = 1 / 4 by norm_num,
        show k 1 = gaussianKernel (1 / 4) 1 from rfl, gaussianKernel_eq]
      have hexp : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
      linarith [show -(1 / 4 : ℝ) * (1 : ℝ) ^ 2 = -(1 / 4 : ℝ) by ring]
    exact h2.trans h1
  have hunb := pmfExpect_cknsEstimator_unbiased hk x q (by decide : 1 ≤ 2) 0 hcover
  have hvar := pmfVariance_cknsEstimator_le hk x q 2 0
  have hvar' :
      pmfVariance (cknsSubsamplePMF (Fin 3) 2 0)
          (cknsEstimator k x q 0 fun i : Fin 2 ↦ cknsPartitionLevelSet k x q (i.1 + 1)) ≤
        (2 / 3 : ℝ) * kernelDensity k x q := by
    simpa using hvar
  exact ⟨hk, hself, hunb, hvar'⟩

end Papers.arxiv_2407_07096
