module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomeng Chen, Aimin Li, Shaohua Wu,
   "Optimal Sampling for Uncertainty-of-Information Minimization in a Remote Monitoring System",
   arXiv:2405.02924, https://arxiv.org/abs/2405.02924. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2405_02924.BellmanEquations
public import Papers.arxiv_2405_02924.DinkelbachBisection

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sub-Optimal Index-Based Sampling Policy Under Large Transmission Delay

Formalizes Sections IV and V and Appendix C of Xiaomeng Chen, Aimin Li, and Shaohua Wu,
*"Optimal Sampling for Uncertainty-of-Information Minimization in a Remote Monitoring System"*
(`arXiv:2405.02924v1`), under standard Lean axioms:

1. Large-delay transition convergence and index function $\eta(\omega)$.
2. Single-epoch index decomposition (`indexBaseDelayCost`, `indexWaitExcessCost`,
   `indexEpochCost`, `largeDelayContinuation`, `indexBellmanRHS`), Fubini equivalence
   `indexEpochCost_eq_stageCost`, and threshold waiting rule `IsIndexThresholdWait`
   (`\label{eq3-9}`, `\label{eqB-5}`–`\label{eqB-12}`).
3. Un-truncated threshold existence `exists_uniform_le_indexFunc_of_lt`, `indexThresholdWait`,
   and uniform boundedness `exists_indexThresholdWait_le` for $\beta < H(\omega^*)$.
4. Un-truncated net Bellman objective `indexNetObj`, unique root $\beta_\psi \in (0, H(\omega^*))$,
   relative value function $V_\psi$, large-delay Bellman optimality `theorem2_bellman_optimality`,
   stationary Bellman cancellation, and global SMDP optimality `indexOptAvgUoI_le_largeDelayAvg`.
5. Algorithm 2 (`Bisec-index`) geometric convergence
   `tendsto_bisecApprox_indexOptAvgUoI`.
6. Section V zero-wait criterion `indexPolicy_eq_zeroWait_iff` and concrete
   non-vacuity witness `indexPolicy_nonvacuous_fig1`.

## Main declarations

* `Papers.arxiv_2405_02924.abs_beliefEvol_add_sub_equilibriumBelief_le`,
  `tendsto_beliefEvol_add_equilibriumBelief`: uniform large-delay transition convergence.
* `Papers.arxiv_2405_02924.expectedDelayedEntropy`, `indexAvg`, `indexFunc`,
  `le_indexFunc_iff_sum_sub_nonneg`: belief-state index function $\eta(\omega)$ and partial-sum
  threshold equivalence (`\label{eq3-8}`, `\label{eqB-7}`–`\label{eqB-8}`).
* `Papers.arxiv_2405_02924.IsIndexThresholdWait`, `indexThresholdWait`,
  `exists_indexThresholdWait_le`: finite existence and uniform boundedness of threshold waiting
  times for $\beta < H(\omega^*)$ (`\label{eq3-9}`, `\label{eqB-5}`–`\label{eqB-12}`).
* `Papers.arxiv_2405_02924.indexNetObj`, `existsUnique_indexNetObj_eq_zero`, `indexOptAvgUoI`,
  `indexRelVal`, `theorem2_bellman_optimality`, `stationaryPostDelayExpect_indexEpochCost_eq_zero`,
  `indexOptAvgUoI_le_largeDelayAvg`, `tendsto_largeDelayAvgUoI_indexPolicy`: **Theorem 2**
  Bellman optimality, stationary cancellation, unique root, and large-delay SMDP optimality.
* `Papers.arxiv_2405_02924.indexBisecObj`, `abs_bisecApprox_sub_indexOptAvgUoI_le`,
  `tendsto_bisecApprox_indexOptAvgUoI`, `indexPolicy_eq_zeroWait_iff`,
  `indexPolicy_nonvacuous_fig1`: **Algorithm 2** (`Bisec-index`)
  convergence, Section V zero-wait criterion, and non-vacuity witness.

## Formalization Notes

Theorem 2 and Algorithm 2 hold as stated without modification to their theorem statements. Three
intermediate proof slips in Appendix C (`document.tex:740-741, 785-800`) are
documented with counterexamples in `Papers/arxiv_2405_02924/Theorem1Errata.lean`
(`appendixC_initial_belief_shift_erratum`, `appendixC_inf_expect_swap_erratum`,
`appendixC_neg_infty_limit_erratum`) and bypassed here by working directly on $\beta < H(\omega^*)$.
-/

public section

namespace Papers.arxiv_2405_02924

open Filter
open scoped Topology ENNReal

/-! ### 1. Large-Delay Belief Transition Convergence and Index Function $\eta(\omega)$ -/

/-- Uniform geometric bound $|\tau^{Z+y}(\omega) - \omega^*| \le |\omega - \omega^*| |1 - p -
q|^y$. -/
theorem abs_beliefEvol_add_sub_equilibriumBelief_le {p q : ℝ} (h : IsValidMarkovSource p q)
    (ω : ℝ) (Z y : ℕ) :
    |beliefEvol p q (Z + y) ω - equilibriumBelief p q| ≤
      |ω - equilibriumBelief p q| * |1 - p - q| ^ y := by
  rw [beliefEvol_sub_equilibriumBelief h.add_ne_zero (Z + y) ω, abs_mul, abs_pow, pow_add]
  have hpowZ : |1 - p - q| ^ Z ≤ 1 := pow_le_one₀ (abs_nonneg _) h.abs_one_sub_add_lt_one.le
  calc |ω - equilibriumBelief p q| * (|1 - p - q| ^ Z * |1 - p - q| ^ y)
      = |ω - equilibriumBelief p q| * |1 - p - q| ^ y * |1 - p - q| ^ Z := by ring
    _ ≤ |ω - equilibriumBelief p q| * |1 - p - q| ^ y * 1 :=
        mul_le_mul_of_nonneg_left hpowZ (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) y))
    _ = |ω - equilibriumBelief p q| * |1 - p - q| ^ y := mul_one _

/-- Convergence $\tau^{Z(y)+y}(\omega) \to \omega^*$ as $y \to \infty$ for any waiting-time
sequence $Z : \mathbb{N} \to \mathbb{N}$. -/
theorem tendsto_beliefEvol_add_equilibriumBelief {p q : ℝ} (h : IsValidMarkovSource p q)
    (ω : ℝ) (Z : ℕ → ℕ) :
    Tendsto (fun y : ℕ ↦ beliefEvol p q (Z y + y) ω) atTop (𝓝 (equilibriumBelief p q)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpow : Tendsto (fun y : ℕ ↦ |1 - p - q| ^ y) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) h.abs_one_sub_add_lt_one
  have hbound : Tendsto (fun y : ℕ ↦ |ω - equilibriumBelief p q| * |1 - p -
    q| ^ y) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := |ω - equilibriumBelief p q|)).mul hpow
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) hbound
  simpa [Real.norm_eq_abs] using abs_beliefEvol_add_sub_equilibriumBelief_le h ω (Z y) y

/-- Expected delayed binary entropy $\mathbb{E}[H(\tau^{k+Y_i}(\omega))]$. -/
noncomputable def expectedDelayedEntropy (p q : ℝ) (ν : PMF ℕ) (ω : ℝ) (k : ℕ) : ℝ :=
  ∑' y : ℕ, (ν y).toReal * binaryEntropy (beliefEvol p q (k + y) ω)

/-- Definitional unfolding of `expectedDelayedEntropy`. -/
theorem expectedDelayedEntropy_def (p q : ℝ) (ν : PMF ℕ) (ω : ℝ) (k : ℕ) :
    expectedDelayedEntropy p q ν ω k =
      ∑' y : ℕ, (ν y).toReal * binaryEntropy (beliefEvol p q (k + y) ω) := by rfl

/-- Running average $\frac{1}{z+1} \sum_{k=0}^{z} \mathbb{E}[H(\tau^{k+Y_i}(\omega))]$ over
positive waiting horizon $Z_i = z + 1$. -/
noncomputable def indexAvg (p q : ℝ) (ν : PMF ℕ) (ω : ℝ) (z : ℕ) : ℝ :=
  (1 / ((z : ℝ) + 1)) * ∑ k ∈ Finset.range (z + 1), expectedDelayedEntropy p q ν ω k

/-- Definitional unfolding of `indexAvg`. -/
theorem indexAvg_def (p q : ℝ) (ν : PMF ℕ) (ω : ℝ) (z : ℕ) :
    indexAvg p q ν ω z =
      (1 / ((z : ℝ) + 1)) * ∑ k ∈ Finset.range (z + 1), expectedDelayedEntropy p q ν ω k := by
  rfl

/-- Belief-state index function
$\eta(\omega) = \inf_{z \in \mathbb{N}} \frac{1}{z+1} \sum_{k=0}^{z}
\mathbb{E}[H(\tau^{k+Y_i}(\omega))]$. -/
noncomputable def indexFunc (p q : ℝ) (ν : PMF ℕ) (ω : ℝ) : ℝ :=
  ⨅ z : ℕ, indexAvg p q ν ω z

/-- Definitional unfolding of `indexFunc`. -/
theorem indexFunc_def (p q : ℝ) (ν : PMF ℕ) (ω : ℝ) :
    indexFunc p q ν ω = ⨅ z : ℕ, indexAvg p q ν ω z := by rfl

/-- Shifting belief by $j$ steps in `expectedDelayedEntropy` shifts $k$ to $j + k$. -/
theorem expectedDelayedEntropy_add {p q : ℝ} (hpq : p + q ≠ 0) (ν : PMF ℕ) (ω : ℝ) (j k : ℕ) :
    expectedDelayedEntropy p q ν (beliefEvol p q j ω) k =
      expectedDelayedEntropy p q ν ω (j + k) := by
  rw [expectedDelayedEntropy_def, expectedDelayedEntropy_def]
  congr 1; ext y
  rw [beliefEvol_add hpq (k + y) j ω, show k + y + j = j + k + y by omega]

/-- Summability of the series defining `expectedDelayedEntropy`. -/
theorem summable_expectedDelayedEntropy {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (k : ℕ) :
    Summable (fun y : ℕ ↦ (ν y).toReal * binaryEntropy (beliefEvol p q (k + y) ω)) := by
  refine summable_pmf_toReal_mul_of_bdd ν (C := 1) fun y ↦ ?_
  have hmem := beliefEvol_mem_Icc h.p_pos h.p_lt_one h.q_pos h.q_lt_one hω (k + y)
  rw [abs_of_nonneg (binaryEntropy_nonneg hmem.1 hmem.2)]
  exact binaryEntropy_le_one hmem.1 hmem.2

/-- Nonnegativity of `expectedDelayedEntropy` for $\omega \in [0, 1]$. -/
theorem expectedDelayedEntropy_nonneg {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (k : ℕ) :
    0 ≤ expectedDelayedEntropy p q ν ω k := by
  rw [expectedDelayedEntropy_def]
  refine tsum_nonneg fun y ↦ ?_
  have hmem := beliefEvol_mem_Icc h.p_pos h.p_lt_one h.q_pos h.q_lt_one hω (k + y)
  exact mul_nonneg ENNReal.toReal_nonneg (binaryEntropy_nonneg hmem.1 hmem.2)

/-- Upper bound `expectedDelayedEntropy ≤ 1` for $\omega \in [0, 1]$. -/
theorem expectedDelayedEntropy_le_one {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (k : ℕ) :
    expectedDelayedEntropy p q ν ω k ≤ 1 := by
  rw [expectedDelayedEntropy_def, ← tsum_pmf_toReal_eq_one ν]
  refine (summable_expectedDelayedEntropy h ν hω k).tsum_le_tsum (fun y ↦ ?_)
    (summable_pmf_toReal ν)
  have hmem := beliefEvol_mem_Icc h.p_pos h.p_lt_one h.q_pos h.q_lt_one hω (k + y)
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (binaryEntropy_le_one hmem.1 hmem.2)

/-- Nonnegativity of `indexAvg` for $\omega \in [0, 1]$. -/
theorem indexAvg_nonneg {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (z : ℕ) :
    0 ≤ indexAvg p q ν ω z := by
  rw [indexAvg_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ ↦ expectedDelayedEntropy_nonneg h ν hω k)

/-- Upper bound `indexAvg ≤ 1` for $\omega \in [0, 1]$. -/
theorem indexAvg_le_one {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (z : ℕ) :
    indexAvg p q ν ω z ≤ 1 := by
  rw [indexAvg_def, one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (z : ℝ) + 1), mul_one]
  calc ∑ k ∈ Finset.range (z + 1), expectedDelayedEntropy p q ν ω k
      ≤ ∑ _k ∈ Finset.range (z + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ expectedDelayedEntropy_le_one h ν hω k
    _ = (z : ℝ) + 1 := by simp

/-- Lower boundedness of the range of `indexAvg p q ν ω`. -/
theorem bddBelow_range_indexAvg {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) :
    BddBelow (Set.range (indexAvg p q ν ω)) :=
  ⟨0, by rintro _ ⟨z, rfl⟩; exact indexAvg_nonneg h ν hω z⟩

/-- Nonnegativity of `indexFunc` for $\omega \in [0, 1]$. -/
theorem indexFunc_nonneg {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) :
    0 ≤ indexFunc p q ν ω :=
  Real.iInf_nonneg fun z ↦ indexAvg_nonneg h ν hω z

/-- Upper bound `indexFunc ≤ 1` for $\omega \in [0, 1]$. -/
theorem indexFunc_le_one {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) :
    indexFunc p q ν ω ≤ 1 :=
  le_trans (ciInf_le (bddBelow_range_indexAvg h ν hω) 0) (indexAvg_le_one h ν hω 0)

/-- Every running average bounds `indexFunc p q ν ω` from above. -/
theorem indexFunc_le_indexAvg {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (z : ℕ) :
    indexFunc p q ν ω ≤ indexAvg p q ν ω z :=
  ciInf_le (bddBelow_range_indexAvg h ν hω) z

/-- Equivalence
$\beta \le \eta(\omega) \iff \forall z, \beta \le \mathrm{indexAvg}(p,q,\nu,\omega,z)$. -/
theorem le_indexFunc_iff {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) {β : ℝ} :
    β ≤ indexFunc p q ν ω ↔ ∀ z : ℕ, β ≤ indexAvg p q ν ω z :=
  le_ciInf_iff (bddBelow_range_indexAvg h ν hω)

/-- Equivalence $\beta \le \eta(\omega) \iff \forall Z \ge 1, 0 \le \sum_{k=0}^{Z-1}
(\mathbb{E}[H(\tau^{k+Y_i}(\omega))] - \beta)$. -/
theorem le_indexFunc_iff_sum_sub_nonneg {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) {β : ℝ} :
    β ≤ indexFunc p q ν ω ↔
      ∀ Z : ℕ, 1 ≤ Z → 0 ≤ ∑ k ∈ Finset.range Z, (expectedDelayedEntropy p q ν ω k - β) := by
  rw [le_indexFunc_iff h ν hω]
  have hstep : ∀ z : ℕ, β ≤ indexAvg p q ν ω z ↔
      0 ≤ ∑ k ∈ Finset.range (z + 1), (expectedDelayedEntropy p q ν ω k - β) := fun z ↦ by
    have hz : (0 : ℝ) < (z : ℝ) + 1 := by positivity
    rw [indexAvg_def, one_div, le_inv_mul_iff₀ hz, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, sub_nonneg]
  refine ⟨fun hle Z hZ ↦ ?_, fun hsum z ↦ (hstep z).mpr (hsum (z + 1) (by omega))⟩
  obtain ⟨z, rfl⟩ : ∃ z, Z = z + 1 := ⟨Z - 1, by omega⟩
  exact (hstep z).mp (hle z)

/-! ### 2. Single-Epoch Decomposition, Fubini Equivalence, and Threshold Optimality -/

/-- Base transmission-delay cost $\mathbb{E}[\sum_{k=0}^{Y_{i+1}-1} (H(\tau^k(\omega)) - \beta)]$.
-/
noncomputable def indexBaseDelayCost (p q : ℝ) (ν : PMF ℕ) (ω β : ℝ) : ℝ :=
  ∑' y : ℕ, (ν y).toReal * ∑ k ∈ Finset.range y, (binaryEntropy (beliefEvol p q k ω) - β)

/-- Definitional unfolding of `indexBaseDelayCost`. -/
theorem indexBaseDelayCost_def (p q : ℝ) (ν : PMF ℕ) (ω β : ℝ) :
    indexBaseDelayCost p q ν ω β =
      ∑' y : ℕ, (ν y).toReal * ∑ k ∈ Finset.range y, (binaryEntropy (beliefEvol p q k ω) - β) := by
  rfl

/-- Waiting-time excess cost $\sum_{k=0}^{Z-1} (\mathbb{E}[H(\tau^{k+Y_{i+1}}(\omega))] - \beta)$.
-/
noncomputable def indexWaitExcessCost (p q : ℝ) (ν : PMF ℕ) (ω : ℝ) (Z : ℕ) (β : ℝ) : ℝ :=
  ∑ k ∈ Finset.range Z, (expectedDelayedEntropy p q ν ω k - β)

/-- Definitional unfolding of `indexWaitExcessCost`. -/
theorem indexWaitExcessCost_def (p q : ℝ) (ν : PMF ℕ) (ω : ℝ) (Z : ℕ) (β : ℝ) :
    indexWaitExcessCost p q ν ω Z β =
      ∑ k ∈ Finset.range Z, (expectedDelayedEntropy p q ν ω k - β) := by rfl

@[simp]
theorem indexWaitExcessCost_zero (p q : ℝ) (ν : PMF ℕ) (ω β : ℝ) :
    indexWaitExcessCost p q ν ω 0 β = 0 := by
  simp [indexWaitExcessCost_def]

/-- Single-epoch expected net cost decomposed into base delay cost and waiting excess cost. -/
noncomputable def indexEpochCost (p q : ℝ) (ν : PMF ℕ) (ω : ℝ) (Z : ℕ) (β : ℝ) : ℝ :=
  indexBaseDelayCost p q ν ω β + indexWaitExcessCost p q ν ω Z β

/-- Definitional unfolding of `indexEpochCost`. -/
theorem indexEpochCost_def (p q : ℝ) (ν : PMF ℕ) (ω : ℝ) (Z : ℕ) (β : ℝ) :
    indexEpochCost p q ν ω Z β =
      indexBaseDelayCost p q ν ω β + indexWaitExcessCost p q ν ω Z β := by rfl

@[simp]
theorem indexEpochCost_zero (p q : ℝ) (ν : PMF ℕ) (ω β : ℝ) :
    indexEpochCost p q ν ω 0 β = indexBaseDelayCost p q ν ω β := by
  simp [indexEpochCost_def]

/-- Waiting-time-independent continuation value in the large-delay Bellman equation. -/
noncomputable def largeDelayContinuation (p q : ℝ) (ν : PMF ℕ) (Vψ : ℝ → ℝ) : ℝ :=
  stationaryPostDelayExpect p q ν Vψ

/-- Definitional unfolding of `largeDelayContinuation`. -/
theorem largeDelayContinuation_def (p q : ℝ) (ν : PMF ℕ) (Vψ : ℝ → ℝ) :
    largeDelayContinuation p q ν Vψ =
      ∑' y : ℕ, (ν y).toReal *
        (equilibriumBelief p q * Vψ (1 - qStep p q y) +
          (1 - equilibriumBelief p q) * Vψ (pStep p q y)) := by
  exact stationaryPostDelayExpect_def p q ν Vψ

/-- Action-specific right-hand side of the large-delay Bellman optimality equation. -/
noncomputable def indexBellmanRHS (p q : ℝ) (ν : PMF ℕ) (Vψ : ℝ → ℝ) (ω β : ℝ) (Z : ℕ) : ℝ :=
  indexEpochCost p q ν ω Z β + largeDelayContinuation p q ν Vψ

/-- Definitional unfolding of `indexBellmanRHS`. -/
theorem indexBellmanRHS_def (p q : ℝ) (ν : PMF ℕ) (Vψ : ℝ → ℝ) (ω β : ℝ) (Z : ℕ) :
    indexBellmanRHS p q ν Vψ ω β Z =
      indexEpochCost p q ν ω Z β + largeDelayContinuation p q ν Vψ := by rfl

/-- Fubini identity identifying `indexEpochCost` with `stageCost`. -/
theorem indexEpochCost_eq_stageCost {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (Z : ℕ) (β : ℝ) :
    indexEpochCost p q ν ω Z β = stageCost p q ν ω Z β := by
  have hterm_bdd : ∀ n : ℕ, |binaryEntropy (beliefEvol p q n ω) - β| ≤ 1 + |β| := fun n ↦ by
    have hm := beliefEvol_mem_Icc h.p_pos h.p_lt_one h.q_pos h.q_lt_one hω n
    have hbe : |binaryEntropy (beliefEvol p q n ω)| ≤ 1 := by
      rw [abs_of_nonneg (binaryEntropy_nonneg hm.1 hm.2)]
      exact binaryEntropy_le_one hm.1 hm.2
    linarith [abs_sub (binaryEntropy (beliefEvol p q n ω)) β]
  let f₁ : ℕ → ℝ := fun y ↦
    (ν y).toReal * ∑ k ∈ Finset.range y, (binaryEntropy (beliefEvol p q k ω) - β)
  let f₂ : ℕ → ℝ := fun y ↦
    (ν y).toReal * ∑ k ∈ Finset.range Z, (binaryEntropy (beliefEvol p q (k + y) ω) - β)
  have hf₁ : Summable f₁ := by
    refine Summable.of_norm_bounded (g := fun y : ℕ ↦ ((ν y).toReal * (y : ℝ)) * (1 + |β|))
      (hν.summable_expectedDelay.mul_right (1 + |β|)) fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    calc |∑ k ∈ Finset.range y, (binaryEntropy (beliefEvol p q k ω) - β)|
        ≤ ∑ k ∈ Finset.range y, |binaryEntropy (beliefEvol p q k ω) - β| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range y, (1 + |β|) := Finset.sum_le_sum fun k _ ↦ hterm_bdd k
      _ = (y : ℝ) * (1 + |β|) := by simp; ring
  have hf₂ : Summable f₂ := by
    refine summable_pmf_toReal_mul_of_bdd ν (C := (Z : ℝ) * (1 + |β|)) fun y ↦ ?_
    calc |∑ k ∈ Finset.range Z, (binaryEntropy (beliefEvol p q (k + y) ω) - β)|
        ≤ ∑ k ∈ Finset.range Z, |binaryEntropy (beliefEvol p q (k + y) ω) - β| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range Z, (1 + |β|) := Finset.sum_le_sum fun k _ ↦ hterm_bdd (k + y)
      _ = (Z : ℝ) * (1 + |β|) := by simp; ring
  have hsplit : ∀ y : ℕ,
      (ν y).toReal * ∑ k ∈ Finset.range (Z + y), (binaryEntropy (beliefEvol p q k ω) - β) =
        f₁ y + f₂ y := fun y ↦ by
    dsimp [f₁, f₂]
    rw [Nat.add_comm Z y, Finset.sum_range_add, mul_add]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm y k]
  have hfub : (∑' y : ℕ, f₂ y) = indexWaitExcessCost p q ν ω Z β := by
    have hsumk : ∀ k ∈ Finset.range Z,
        Summable (fun y : ℕ ↦ (ν y).toReal * (binaryEntropy (beliefEvol p q (k + y) ω) - β)) :=
      fun k _ ↦ summable_pmf_toReal_mul_of_bdd ν (C := 1 + |β|) fun y ↦ hterm_bdd (k + y)
    have hfun : f₂ = fun y : ℕ ↦ ∑ k ∈ Finset.range Z,
        (ν y).toReal * (binaryEntropy (beliefEvol p q (k + y) ω) - β) := by
      ext y; dsimp [f₂]; rw [Finset.mul_sum]
    rw [hfun, Summable.tsum_finsetSum hsumk, indexWaitExcessCost_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : (fun y : ℕ ↦ (ν y).toReal * (binaryEntropy (beliefEvol p q (k + y) ω) - β)) =
        fun y : ℕ ↦ (ν y).toReal * binaryEntropy (beliefEvol p q (k + y) ω) -
          (ν y).toReal * β := by ext y; ring
    rw [hsub, (summable_expectedDelayedEntropy h ν hω k).tsum_sub
      ((summable_pmf_toReal ν).mul_right β), tsum_mul_right, tsum_pmf_toReal_eq_one ν, one_mul,
      expectedDelayedEntropy_def]
  rw [stageCost_def, indexEpochCost_def, indexBaseDelayCost_def, ← hfub, ← hf₁.tsum_add hf₂]
  exact tsum_congr fun y ↦ (hsplit y).symm

/-- Additive decomposition of `indexWaitExcessCost` over $k_0 + m$. -/
theorem indexWaitExcessCost_add {p q : ℝ} (hpq : p + q ≠ 0) (ν : PMF ℕ) (ω : ℝ) (k₀ m : ℕ)
    (β : ℝ) :
    indexWaitExcessCost p q ν ω (k₀ + m) β =
      indexWaitExcessCost p q ν ω k₀ β +
        indexWaitExcessCost p q ν (beliefEvol p q k₀ ω) m β := by
  rw [indexWaitExcessCost_def, indexWaitExcessCost_def, indexWaitExcessCost_def,
    Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [expectedDelayedEntropy_add hpq ν ω k₀ k]

/-- Additive decomposition of `indexEpochCost` over $k_0 + m$. -/
theorem indexEpochCost_add {p q : ℝ} (hpq : p + q ≠ 0) (ν : PMF ℕ) (ω : ℝ) (k₀ m : ℕ) (β : ℝ) :
    indexEpochCost p q ν ω (k₀ + m) β =
      indexEpochCost p q ν ω k₀ β +
        indexWaitExcessCost p q ν (beliefEvol p q k₀ ω) m β := by
  rw [indexEpochCost_def, indexEpochCost_def, indexWaitExcessCost_add hpq, add_assoc]

/-- Zero waiting time minimizes `indexEpochCost p q ν ω · β` iff $\beta \le \eta(\omega)$
(`\label{eqB-6}`–`\label{eqB-8}`). -/
theorem zero_minimizes_indexEpochCost_iff {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (β : ℝ) :
    (∀ Z : ℕ, indexEpochCost p q ν ω 0 β ≤ indexEpochCost p q ν ω Z β) ↔
      β ≤ indexFunc p q ν ω := by
  rw [le_indexFunc_iff_sum_sub_nonneg h ν hω]
  constructor
  · intro hmin Z _hZ
    have hZ0 := hmin Z
    rw [indexEpochCost_zero, indexEpochCost_def, le_add_iff_nonneg_right,
      indexWaitExcessCost_def] at hZ0
    exact hZ0
  · intro hnonneg Z
    rw [indexEpochCost_zero, indexEpochCost_def, le_add_iff_nonneg_right, indexWaitExcessCost_def]
    rcases Nat.eq_zero_or_pos Z with rfl | hZ
    · simp
    · exact hnonneg Z hZ

/-- Waiting $k_0$ slots has cost at most every $Z \ge k_0$ iff $\beta \le \eta(\tau^{k_0}(\omega))$
(`\label{eqB-9}`–`\label{eqB-11}`). -/
theorem k_le_suffix_indexEpochCost_iff {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (β : ℝ) (k₀ : ℕ) :
    (∀ Z : ℕ, k₀ ≤ Z → indexEpochCost p q ν ω k₀ β ≤ indexEpochCost p q ν ω Z β) ↔
      β ≤ indexFunc p q ν (beliefEvol p q k₀ ω) := by
  have hωk := beliefEvol_mem_Icc h.p_pos h.p_lt_one h.q_pos h.q_lt_one hω k₀
  rw [← zero_minimizes_indexEpochCost_iff h ν hωk β]
  constructor
  · intro hle m
    have hm := hle (k₀ + m) (Nat.le_add_right k₀ m)
    rw [indexEpochCost_add h.add_ne_zero] at hm
    rw [indexEpochCost_zero, indexEpochCost_def, le_add_iff_nonneg_right]
    linarith
  · intro hle Z hZ
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, Z = k₀ + m := ⟨Z - k₀, by omega⟩
    have hm := hle m
    rw [indexEpochCost_zero, indexEpochCost_def, le_add_iff_nonneg_right] at hm
    rw [indexEpochCost_add h.add_ne_zero]
    linarith

/-- Threshold waiting predicate $k_0 = \min \{k \in \mathbb{N} : \eta(\tau^k(\omega)) \ge
\beta\}$. -/
def IsIndexThresholdWait (p q : ℝ) (ν : PMF ℕ) (ω β : ℝ) (k₀ : ℕ) : Prop :=
  β ≤ indexFunc p q ν (beliefEvol p q k₀ ω) ∧
    ∀ j < k₀, indexFunc p q ν (beliefEvol p q j ω) < β

/-- Definitional unfolding of `IsIndexThresholdWait`. -/
theorem isIndexThresholdWait_def (p q : ℝ) (ν : PMF ℕ) (ω β : ℝ) (k₀ : ℕ) :
    IsIndexThresholdWait p q ν ω β k₀ ↔
      β ≤ indexFunc p q ν (beliefEvol p q k₀ ω) ∧
        ∀ j < k₀, indexFunc p q ν (beliefEvol p q j ω) < β :=
  Iff.rfl

/-- For $p + q \ne 0$, the index threshold rule selects $Z = 0$ iff $\beta \le \eta(\omega)$. -/
theorem isIndexThresholdWait_zero_iff (p q : ℝ) (ν : PMF ℕ) (hpq : p + q ≠ 0) (ω β : ℝ) :
    IsIndexThresholdWait p q ν ω β 0 ↔ β ≤ indexFunc p q ν ω := by
  simp [IsIndexThresholdWait, beliefEvol_zero hpq ω]

/-- For $p + q \ne 0$, an index threshold waiting time $k_0$ is strictly positive iff
$\eta(\omega) < \beta$. -/
theorem IsIndexThresholdWait.pos_iff_indexFunc_lt {p q : ℝ} (hpq : p + q ≠ 0) {ν : PMF ℕ}
    {ω β : ℝ} {k₀ : ℕ} (hk₀ : IsIndexThresholdWait p q ν ω β k₀) :
    0 < k₀ ↔ indexFunc p q ν ω < β := by
  constructor
  · intro hpos
    have h0 := hk₀.2 0 hpos
    rwa [beliefEvol_zero hpq ω] at h0
  · intro hlt
    refine Nat.pos_of_ne_zero fun hzero ↦ ?_
    subst hzero
    exact not_lt_of_ge ((isIndexThresholdWait_zero_iff p q ν hpq ω β).mp hk₀) hlt

/-- Uniqueness of the index threshold waiting time $k_0$. -/
theorem IsIndexThresholdWait.unique {p q : ℝ} {ν : PMF ℕ} {ω β : ℝ} {k₁ k₂ : ℕ}
    (hk₁ : IsIndexThresholdWait p q ν ω β k₁) (hk₂ : IsIndexThresholdWait p q ν ω β k₂) :
    k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact False.elim (not_lt_of_ge hk₁.1 (hk₂.2 k₁ hlt))
  · rfl
  · exact False.elim (not_lt_of_ge hk₂.1 (hk₁.2 k₂ hgt))

/-- Strict optimality of $k_0$ over every shorter waiting time $j < k_0$. -/
theorem IsIndexThresholdWait.indexEpochCost_lt_of_lt {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) {β : ℝ} {k₀ : ℕ}
    (hk₀ : IsIndexThresholdWait p q ν ω β k₀) {j : ℕ} (hj : j < k₀) :
    indexEpochCost p q ν ω k₀ β < indexEpochCost p q ν ω j β := by
  suffices ∀ d : ℕ, ∀ j : ℕ, k₀ - j = d → j < k₀ →
      indexEpochCost p q ν ω k₀ β < indexEpochCost p q ν ω j β from
    this (k₀ - j) j rfl hj
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro j hdj hjlt
    have hnot : ¬ (β ≤ indexFunc p q ν (beliefEvol p q j ω)) := not_le_of_gt (hk₀.2 j hjlt)
    rw [← k_le_suffix_indexEpochCost_iff h ν hω β j] at hnot
    push Not at hnot
    obtain ⟨Z, hjZ, hZlt⟩ := hnot
    rcases le_or_gt k₀ Z with hk₀Z | hZk₀
    · exact lt_of_le_of_lt ((k_le_suffix_indexEpochCost_iff h ν hω β k₀).mpr hk₀.1 Z hk₀Z) hZlt
    · have hj_ne_Z : j ≠ Z := by rintro rfl; exact lt_irrefl _ hZlt
      exact lt_trans (ih (k₀ - Z) (by omega) Z rfl hZk₀) hZlt

/-- Global optimality of $k_0$ over all waiting times $Z \in \mathbb{N}$. -/
theorem IsIndexThresholdWait.indexEpochCost_le {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) {β : ℝ} {k₀ : ℕ}
    (hk₀ : IsIndexThresholdWait p q ν ω β k₀) (Z : ℕ) :
    indexEpochCost p q ν ω k₀ β ≤ indexEpochCost p q ν ω Z β := by
  rcases lt_or_ge Z k₀ with hlt | hge
  · exact (hk₀.indexEpochCost_lt_of_lt h hω hlt).le
  · exact (k_le_suffix_indexEpochCost_iff h ν hω β k₀).mpr hk₀.1 Z hge

/-- Least-element optimality of $k_0$ for `indexBellmanRHS`. -/
theorem IsIndexThresholdWait.isLeast_range_indexBellmanRHS {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (Vψ : ℝ → ℝ) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) {β : ℝ} {k₀ : ℕ}
    (hk₀ : IsIndexThresholdWait p q ν ω β k₀) :
    IsLeast (Set.range (indexBellmanRHS p q ν Vψ ω β)) (indexBellmanRHS p q ν Vψ ω β k₀) := by
  refine ⟨⟨k₀, rfl⟩, ?_⟩
  rintro _ ⟨Z, rfl⟩
  rw [indexBellmanRHS_def, indexBellmanRHS_def]
  linarith [hk₀.indexEpochCost_le h hω Z]

/-! ### 3. Un-Truncated Threshold Existence and Uniform Bound for $\beta < H(\omega^*)$ -/

/-- Whenever $\beta < H(\omega^*)$, there exists $K \in \mathbb{N}$ such that
$\beta \le \eta(\tau^K(\omega))$ uniformly for all $\omega \in [0, 1]$. -/
theorem exists_uniform_le_indexFunc_of_lt {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ)
    {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    ∃ K : ℕ, ∀ ω ∈ Set.Icc 0 1, β ≤ indexFunc p q ν (beliefEvol p q K ω) := by
  obtain ⟨K, ε, hε, hK⟩ := exists_uniform_entropy_ge_of_lt h hβ
  refine ⟨K, fun ω hω ↦ ?_⟩
  have hωK := beliefEvol_mem_Icc h.p_pos h.p_lt_one h.q_pos h.q_lt_one hω K
  rw [le_indexFunc_iff h ν hωK]
  intro z
  have hj : ∀ j : ℕ, β ≤ expectedDelayedEntropy p q ν (beliefEvol p q K ω) j := fun j ↦ by
    rw [expectedDelayedEntropy_def]
    calc β = ∑' y : ℕ, (ν y).toReal * β := by
          rw [tsum_mul_right, tsum_pmf_toReal_eq_one ν, one_mul]
      _ ≤ ∑' y : ℕ, (ν y).toReal *
            binaryEntropy (beliefEvol p q (j + y) (beliefEvol p q K ω)) := by
          refine ((summable_pmf_toReal ν).mul_right β).tsum_le_tsum (fun y ↦ ?_)
            (summable_expectedDelayedEntropy h ν hωK j)
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [beliefEvol_add h.add_ne_zero (j + y) K ω]
          linarith [hK (j + y + K) (by omega) ω hω]
  rw [indexAvg_def, one_div, le_inv_mul_iff₀ (by positivity : (0 : ℝ) < (z : ℝ) + 1)]
  calc ((z : ℝ) + 1) * β = ∑ _k ∈ Finset.range (z + 1), β := by simp
    _ ≤ ∑ k ∈ Finset.range (z + 1), expectedDelayedEntropy p q ν (beliefEvol p q K ω) k :=
        Finset.sum_le_sum fun k _ ↦ hj k

/-- Un-truncated index threshold waiting time
$Z(\omega, \beta) = \min \{k \in \mathbb{N} : \eta(\tau^k(\omega)) \ge \beta\}$. -/
noncomputable def indexThresholdWait (p q : ℝ) (ν : PMF ℕ) (ω β : ℝ) : ℕ := by
  classical
  exact if hex : ∃ k : ℕ, β ≤ indexFunc p q ν (beliefEvol p q k ω) then Nat.find hex else 0

/-- For $\beta < H(\omega^*)$ and $\omega \in [0, 1]$, `indexThresholdWait p q ν ω β` satisfies
`IsIndexThresholdWait`. -/
theorem isIndexThresholdWait_indexThresholdWait {p q : ℝ} (h : IsValidMarkovSource p q)
    (ν : PMF ℕ) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) {β : ℝ}
    (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    IsIndexThresholdWait p q ν ω β (indexThresholdWait p q ν ω β) := by
  classical
  obtain ⟨K, hK⟩ := exists_uniform_le_indexFunc_of_lt h ν hβ
  have hex : ∃ k : ℕ, β ≤ indexFunc p q ν (beliefEvol p q k ω) := ⟨K, hK ω hω⟩
  simp only [indexThresholdWait, dite_eq_left hex]
  exact ⟨Nat.find_spec hex, fun j hj ↦ lt_of_not_ge (Nat.find_min hex hj)⟩

/-- Uniform upper bound on `indexThresholdWait p q ν ω β` across $\omega \in [0, 1]$ for
$\beta < H(\omega^*)$. -/
theorem exists_indexThresholdWait_le {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ)
    {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    ∃ K : ℕ, ∀ ω ∈ Set.Icc 0 1, indexThresholdWait p q ν ω β ≤ K := by
  classical
  obtain ⟨K, hK⟩ := exists_uniform_le_indexFunc_of_lt h ν hβ
  refine ⟨K, fun ω hω ↦ ?_⟩
  have hex : ∃ k : ℕ, β ≤ indexFunc p q ν (beliefEvol p q k ω) := ⟨K, hK ω hω⟩
  simp only [indexThresholdWait, dite_eq_left hex]
  exact Nat.find_le (hK ω hω)

/-! ### 4. Un-Truncated Net Bellman Objective, Unique Root $\beta_\psi$, and Theorem 2 -/

/-- Minimum single-epoch net cost at belief $\omega$ and threshold $\beta$. -/
noncomputable def indexMinEpochCost (p q : ℝ) (ν : PMF ℕ) (ω β : ℝ) : ℝ :=
  indexEpochCost p q ν ω (indexThresholdWait p q ν ω β) β

/-- Definitional unfolding of `indexMinEpochCost`. -/
theorem indexMinEpochCost_def (p q : ℝ) (ν : PMF ℕ) (ω β : ℝ) :
    indexMinEpochCost p q ν ω β =
      indexEpochCost p q ν ω (indexThresholdWait p q ν ω β) β := by rfl

/-- Un-truncated net Bellman root objective. -/
noncomputable def indexNetObj (p q : ℝ) (ν : PMF ℕ) (β : ℝ) : ℝ :=
  stationaryPostDelayExpect p q ν (fun ω ↦ indexMinEpochCost p q ν ω β)

/-- Definitional unfolding of `indexNetObj`. -/
theorem indexNetObj_def (p q : ℝ) (ν : PMF ℕ) (β : ℝ) :
    indexNetObj p q ν β =
      stationaryPostDelayExpect p q ν (fun ω ↦ indexMinEpochCost p q ν ω β) := by rfl

private theorem summable_stationaryPostDelayExpect_of_bddOn_Icc {p q : ℝ}
    (h : IsValidMarkovSource p q) (ν : PMF ℕ) (F : ℝ → ℝ) {C : ℝ}
    (hC : ∀ ω ∈ Set.Icc 0 1, |F ω| ≤ C) :
    Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * F (1 - qStep p q y) +
        (1 - equilibriumBelief p q) * F (pStep p q y))) := by
  refine summable_pmf_toReal_mul_of_bdd ν (C := C) fun y ↦ ?_
  have h1 := reachableBeliefs_subset_Icc h (one_sub_qStep_mem_reachableBeliefs p q y)
  have h2 := reachableBeliefs_subset_Icc h (pStep_mem_reachableBeliefs p q y)
  have hω0 := h.equilibriumBelief_pos.le
  have hω1 := sub_nonneg.mpr h.equilibriumBelief_lt_one.le
  calc |equilibriumBelief p q * F (1 - qStep p q y) +
          (1 - equilibriumBelief p q) * F (pStep p q y)|
      ≤ |equilibriumBelief p q * F (1 - qStep p q y)| +
          |(1 - equilibriumBelief p q) * F (pStep p q y)| := abs_add_le _ _
    _ = equilibriumBelief p q * |F (1 - qStep p q y)| +
          (1 - equilibriumBelief p q) * |F (pStep p q y)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hω0, abs_of_nonneg hω1]
    _ ≤ equilibriumBelief p q * C + (1 - equilibriumBelief p q) * C :=
        add_le_add (mul_le_mul_of_nonneg_left (hC _ h1) hω0)
          (mul_le_mul_of_nonneg_left (hC _ h2) hω1)
    _ = C := by ring

private theorem summable_stationaryPostDelayExpect_sub (p q : ℝ) (ν : PMF ℕ) (F G : ℝ → ℝ)
    (hF : Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * F (1 - qStep p q y) +
        (1 - equilibriumBelief p q) * F (pStep p q y))))
    (hG : Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * G (1 - qStep p q y) +
        (1 - equilibriumBelief p q) * G (pStep p q y)))) :
    Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * (F (1 - qStep p q y) - G (1 - qStep p q y)) +
        (1 - equilibriumBelief p q) * (F (pStep p q y) - G (pStep p q y)))) := by
  convert hF.sub hG using 1; ext y; ring

private theorem summable_stationaryPostDelayExpect_add (p q : ℝ) (ν : PMF ℕ) (F G : ℝ → ℝ)
    (hF : Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * F (1 - qStep p q y) +
        (1 - equilibriumBelief p q) * F (pStep p q y))))
    (hG : Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * G (1 - qStep p q y) +
        (1 - equilibriumBelief p q) * G (pStep p q y)))) :
    Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * (F (1 - qStep p q y) + G (1 - qStep p q y)) +
        (1 - equilibriumBelief p q) * (F (pStep p q y) + G (pStep p q y)))) := by
  convert hF.add hG using 1; ext y; ring

private theorem summable_stationaryPostDelayExpect_indexMinEpochCost {p q : ℝ}
    (h : IsValidMarkovSource p q) {ν : PMF ℕ} (hν : IsValidDelayPMF ν) {β : ℝ}
    (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * indexMinEpochCost p q ν (1 - qStep p q y) β +
        (1 - equilibriumBelief p q) * indexMinEpochCost p q ν (pStep p q y) β)) := by
  obtain ⟨K, hK⟩ := exists_indexThresholdWait_le h ν hβ
  refine summable_stationaryPostDelayExpect_of_bddOn_Icc h ν
    (fun ω ↦ indexMinEpochCost p q ν ω β)
    (C := (1 + |β|) * ((K : ℝ) + expectedDelay ν)) fun ω hω ↦ ?_
  have hk₀ := isIndexThresholdWait_indexThresholdWait h ν hω hβ
  have hub : indexMinEpochCost p q ν ω β ≤ (1 + |β|) * ((K : ℝ) + expectedDelay ν) := by
    rw [indexMinEpochCost_def]
    calc indexEpochCost p q ν ω (indexThresholdWait p q ν ω β) β
        ≤ indexEpochCost p q ν ω 0 β := hk₀.indexEpochCost_le h hω 0
      _ = stageCost p q ν ω 0 β := indexEpochCost_eq_stageCost h hν hω 0 β
      _ ≤ (1 - β) * (((0 : ℕ) : ℝ) + expectedDelay ν) := stageCost_le_of_mem_Icc h hν hω 0 β
      _ = (1 - β) * expectedDelay ν := by simp
      _ ≤ (1 + |β|) * ((K : ℝ) + expectedDelay ν) := by
          have h1 : 1 - β ≤ 1 + |β| := by linarith [neg_abs_le β]
          have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
          nlinarith [hν.expectedDelay_pos, abs_nonneg β]
  have hlb : -((1 + |β|) * ((K : ℝ) + expectedDelay ν)) ≤ indexMinEpochCost p q ν ω β := by
    rw [indexMinEpochCost_def, indexEpochCost_eq_stageCost h hν hω,
      stageCost_eq_epochExpectedUoI_sub h hν hω, epochExpectedDuration_eq_add hν]
    have hZ : (indexThresholdWait p q ν ω β : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (hK ω hω)
    have hd : 0 ≤ (indexThresholdWait p q ν ω β : ℝ) + expectedDelay ν := by
      have h0 : (0 : ℝ) ≤ (indexThresholdWait p q ν ω β : ℝ) := Nat.cast_nonneg _
      linarith [hν.expectedDelay_pos]
    nlinarith [epochExpectedUoI_nonneg h ν hω (indexThresholdWait p q ν ω β), le_abs_self β,
      abs_nonneg β, hν.expectedDelay_pos]
  exact abs_le.mpr ⟨hlb, hub⟩

private theorem stationaryPostDelayExpect_zeroWait_sub {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) (β : ℝ) :
    stationaryPostDelayExpect p q ν
      (fun ω ↦ epochExpectedUoI p q ν ω 0 - β * expectedDelay ν) =
      zeroWaitStationaryUoI p q ν - β * expectedDelay ν := by
  have hsu : Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * epochExpectedUoI p q ν (1 - qStep p q y) 0 +
        (1 - equilibriumBelief p q) * epochExpectedUoI p q ν (pStep p q y) 0)) :=
    summable_stationaryPostDelayExpect_of_bddOn_Icc h ν (fun ω ↦ epochExpectedUoI p q ν ω 0)
      (C := expectedDelay ν) fun ω hω ↦ by
      rw [abs_of_nonneg (epochExpectedUoI_nonneg h ν hω 0)]
      exact (epochExpectedUoI_le_epochExpectedDuration h hν hω 0).trans_eq
        (epochExpectedDuration_zero ν)
  have hsc : Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * (β * expectedDelay ν) +
        (1 - equilibriumBelief p q) * (β * expectedDelay ν))) :=
    summable_stationaryPostDelayExpect_of_bdd p q ν (F := fun _ ↦ β * expectedDelay ν)
      (C := |β * expectedDelay ν|) fun _ ↦ le_rfl
  rw [stationaryPostDelayExpect_sub p q ν (F := fun ω ↦ epochExpectedUoI p q ν ω 0)
      (G := fun _ ↦ β * expectedDelay ν) hsu hsc,
    stationaryPostDelayExpect_const, ← zeroWaitStationaryUoI_def]

private theorem indexMinEpochCost_sub_le {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) {β₁ β₂ : ℝ}
    (hβ : β₁ ≤ β₂) (hβ₂ : β₂ < binaryEntropy (equilibriumBelief p q)) :
    indexMinEpochCost p q ν ω β₂ - indexMinEpochCost p q ν ω β₁ ≤
      -(β₂ - β₁) * expectedDelay ν := by
  have hk₂ := isIndexThresholdWait_indexThresholdWait h ν hω hβ₂
  let Z₁ := indexThresholdWait p q ν ω β₁
  have hmin2 : indexMinEpochCost p q ν ω β₂ ≤ stageCost p q ν ω Z₁ β₂ := by
    rw [indexMinEpochCost_def, ← indexEpochCost_eq_stageCost h hν hω]
    exact hk₂.indexEpochCost_le h hω Z₁
  have hmin1 : indexMinEpochCost p q ν ω β₁ = stageCost p q ν ω Z₁ β₁ := by
    rw [indexMinEpochCost_def, indexEpochCost_eq_stageCost h hν hω]
  have hsub := stageCost_sub_eq h hν hω Z₁ β₁ β₂
  have hd := expectedDelay_le_epochExpectedDuration hν Z₁
  have hmul : (β₂ - β₁) * expectedDelay ν ≤ (β₂ - β₁) * epochExpectedDuration ν Z₁ :=
    mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hβ)
  rw [neg_mul] at hsub ⊢
  linarith

/-- Quantitative strict-decrease bound for `indexNetObj` on $(-\infty, H(\omega^*))$. -/
theorem indexNetObj_sub_le {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    (hβ₂ : β₂ < binaryEntropy (equilibriumBelief p q)) :
    indexNetObj p q ν β₂ - indexNetObj p q ν β₁ ≤ -(β₂ - β₁) * expectedDelay ν := by
  have hs₁ := summable_stationaryPostDelayExpect_indexMinEpochCost h hν (lt_of_le_of_lt hβ hβ₂)
  have hs₂ := summable_stationaryPostDelayExpect_indexMinEpochCost h hν hβ₂
  have hsd := summable_stationaryPostDelayExpect_sub p q ν
    (fun ω ↦ indexMinEpochCost p q ν ω β₂) (fun ω ↦ indexMinEpochCost p q ν ω β₁) hs₂ hs₁
  have hsc : Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * (-(β₂ - β₁) * expectedDelay ν) +
        (1 - equilibriumBelief p q) * (-(β₂ - β₁) * expectedDelay ν))) :=
    summable_stationaryPostDelayExpect_of_bdd p q ν (F := fun _ ↦ -(β₂ - β₁) * expectedDelay ν)
      (C := |-(β₂ - β₁) * expectedDelay ν|) fun _ ↦ le_rfl
  rw [indexNetObj_def, indexNetObj_def,
    ← stationaryPostDelayExpect_sub p q ν (F := fun ω ↦ indexMinEpochCost p q ν ω β₂)
      (G := fun ω ↦ indexMinEpochCost p q ν ω β₁) hs₂ hs₁]
  calc stationaryPostDelayExpect p q ν
        (fun ω ↦ indexMinEpochCost p q ν ω β₂ - indexMinEpochCost p q ν ω β₁)
      ≤ stationaryPostDelayExpect p q ν (fun _ ↦ -(β₂ - β₁) * expectedDelay ν) :=
        stationaryPostDelayExpect_mono h ν hsd hsc
          fun ω hω ↦ indexMinEpochCost_sub_le h hν hω hβ hβ₂
    _ = -(β₂ - β₁) * expectedDelay ν := stationaryPostDelayExpect_const p q ν _

/-- Strict decreasing monotonicity of `indexNetObj p q ν` on $(-\infty, H(\omega^*))$. -/
theorem indexNetObj_strictAntiOn {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    StrictAntiOn (indexNetObj p q ν) (Set.Iio (binaryEntropy (equilibriumBelief p q))) := by
  intro β₁ _ β₂ hβ₂ hlt
  have hsub := indexNetObj_sub_le h hν hlt.le hβ₂
  have hpos : 0 < (β₂ - β₁) * expectedDelay ν := mul_pos (sub_pos.mpr hlt) hν.expectedDelay_pos
  linarith

/-- Concavity of `indexNetObj p q ν` on $(-\infty, H(\omega^*))$. -/
theorem concaveOn_indexNetObj {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    ConcaveOn ℝ (Set.Iio (binaryEntropy (equilibriumBelief p q))) (indexNetObj p q ν) := by
  refine ⟨convex_Iio _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Iio] at hx hy
  have hxy : a * x + b * y < binaryEntropy (equilibriumBelief p q) := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy
    · have hax : a * x < a * binaryEntropy (equilibriumBelief p q) := mul_lt_mul_of_pos_left hx ha'
      have hby : b * y ≤ b * binaryEntropy (equilibriumBelief p q) :=
        mul_le_mul_of_nonneg_left hy.le hb
      have h1 : (a + b) * binaryEntropy (equilibriumBelief p q) =
          binaryEntropy (equilibriumBelief p q) := by rw [hab, one_mul]
      linarith
  have hsx := summable_stationaryPostDelayExpect_indexMinEpochCost h hν hx
  have hsy := summable_stationaryPostDelayExpect_indexMinEpochCost h hν hy
  have hsxy := summable_stationaryPostDelayExpect_indexMinEpochCost h hν hxy
  have hpt : ∀ ω ∈ Set.Icc 0 1,
      a * indexMinEpochCost p q ν ω x + b * indexMinEpochCost p q ν ω y ≤
        indexMinEpochCost p q ν ω (a * x + b * y) := fun ω hω ↦ by
    let Z := indexThresholdWait p q ν ω (a * x + b * y)
    have hkx := isIndexThresholdWait_indexThresholdWait h ν hω hx
    have hky := isIndexThresholdWait_indexThresholdWait h ν hω hy
    have hle_x : indexMinEpochCost p q ν ω x ≤ stageCost p q ν ω Z x := by
      rw [indexMinEpochCost_def, ← indexEpochCost_eq_stageCost h hν hω]
      exact hkx.indexEpochCost_le h hω Z
    have hle_y : indexMinEpochCost p q ν ω y ≤ stageCost p q ν ω Z y := by
      rw [indexMinEpochCost_def, ← indexEpochCost_eq_stageCost h hν hω]
      exact hky.indexEpochCost_le h hω Z
    have heq_xy : indexMinEpochCost p q ν ω (a * x + b * y) =
        a * stageCost p q ν ω Z x + b * stageCost p q ν ω Z y := by
      rw [indexMinEpochCost_def, indexEpochCost_eq_stageCost h hν hω,
        stageCost_eq_epochExpectedUoI_sub h hν hω, stageCost_eq_epochExpectedUoI_sub h hν hω,
        stageCost_eq_epochExpectedUoI_sub h hν hω]
      linear_combination -(epochExpectedUoI p q ν ω Z) * hab
    nlinarith
  have hsa : Summable (fun k : ℕ ↦ (ν k).toReal *
      (equilibriumBelief p q * (a * indexMinEpochCost p q ν (1 - qStep p q k) x) +
        (1 - equilibriumBelief p q) * (a * indexMinEpochCost p q ν (pStep p q k) x))) := by
    convert hsx.mul_left a using 1; ext k; ring
  have hsb : Summable (fun k : ℕ ↦ (ν k).toReal *
      (equilibriumBelief p q * (b * indexMinEpochCost p q ν (1 - qStep p q k) y) +
        (1 - equilibriumBelief p q) * (b * indexMinEpochCost p q ν (pStep p q k) y))) := by
    convert hsy.mul_left b using 1; ext k; ring
  have hsab := summable_stationaryPostDelayExpect_add p q ν
    (fun ω ↦ a * indexMinEpochCost p q ν ω x) (fun ω ↦ b * indexMinEpochCost p q ν ω y) hsa hsb
  simp only [smul_eq_mul, indexNetObj_def]
  rw [← stationaryPostDelayExpect_const_mul, ← stationaryPostDelayExpect_const_mul,
    ← stationaryPostDelayExpect_add p q ν (F := fun ω ↦ a * indexMinEpochCost p q ν ω x)
      (G := fun ω ↦ b * indexMinEpochCost p q ν ω y) hsa hsb]
  exact stationaryPostDelayExpect_mono h ν hsab hsxy hpt

/-- Continuity of `indexNetObj p q ν` on $(-\infty, H(\omega^*))$. -/
theorem continuousOn_indexNetObj {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    ContinuousOn (indexNetObj p q ν) (Set.Iio (binaryEntropy (equilibriumBelief p q))) := by
  intro β₀ hβ₀
  simp only [Set.mem_Iio] at hβ₀
  let b := (β₀ + binaryEntropy (equilibriumBelief p q)) / 2
  have hb : b < binaryEntropy (equilibriumBelief p q) := by dsimp [b]; linarith
  have hβ₀b : β₀ < b := by dsimp [b]; linarith
  obtain ⟨K, hK⟩ := exists_indexThresholdWait_le h ν hb
  have hlip : ∀ {β₁ β₂ : ℝ}, β₁ ≤ β₂ → β₂ < b →
      |indexNetObj p q ν β₁ - indexNetObj p q ν β₂| ≤
        ((K : ℝ) + expectedDelay ν) * |β₁ - β₂| := by
    intro β₁ β₂ hβ h₂b
    have h₁ : β₁ < binaryEntropy (equilibriumBelief p q) := lt_of_le_of_lt hβ (lt_trans h₂b hb)
    have h₂ : β₂ < binaryEntropy (equilibriumBelief p q) := lt_trans h₂b hb
    have hanti := indexNetObj_sub_le h hν hβ h₂
    have hs₁ := summable_stationaryPostDelayExpect_indexMinEpochCost h hν h₁
    have hs₂ := summable_stationaryPostDelayExpect_indexMinEpochCost h hν h₂
    have hsd := summable_stationaryPostDelayExpect_sub p q ν
      (fun ω ↦ indexMinEpochCost p q ν ω β₁) (fun ω ↦ indexMinEpochCost p q ν ω β₂) hs₁ hs₂
    let L := ((K : ℝ) + expectedDelay ν) * (β₂ - β₁)
    have hsc : Summable (fun y : ℕ ↦ (ν y).toReal *
        (equilibriumBelief p q * L + (1 - equilibriumBelief p q) * L)) :=
      summable_stationaryPostDelayExpect_of_bdd p q ν (F := fun _ ↦ L) (C := |L|) fun _ ↦ le_rfl
    have hupper : indexNetObj p q ν β₁ - indexNetObj p q ν β₂ ≤ L := by
      rw [indexNetObj_def, indexNetObj_def,
        ← stationaryPostDelayExpect_sub p q ν (F := fun ω ↦ indexMinEpochCost p q ν ω β₁)
          (G := fun ω ↦ indexMinEpochCost p q ν ω β₂) hs₁ hs₂]
      calc stationaryPostDelayExpect p q ν
            (fun ω ↦ indexMinEpochCost p q ν ω β₁ - indexMinEpochCost p q ν ω β₂)
          ≤ stationaryPostDelayExpect p q ν (fun _ ↦ L) := by
            refine stationaryPostDelayExpect_mono h ν hsd hsc fun ω hω ↦ ?_
            have hkb := isIndexThresholdWait_indexThresholdWait h ν hω hb
            have hk₁ := isIndexThresholdWait_indexThresholdWait h ν hω h₁
            have hk₂ := isIndexThresholdWait_indexThresholdWait h ν hω h₂
            let Z₂ := indexThresholdWait p q ν ω β₂
            have hZ₂_le_Zb : Z₂ ≤ indexThresholdWait p q ν ω b := by
              by_contra hgt; push Not at hgt
              exact not_le_of_gt (hk₂.2 _ hgt) (le_trans (le_of_lt h₂b) hkb.1)
            have hZ₂K : (Z₂ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_trans hZ₂_le_Zb (hK ω hω))
            have hmin1 : indexMinEpochCost p q ν ω β₁ ≤ stageCost p q ν ω Z₂ β₁ := by
              rw [indexMinEpochCost_def, ← indexEpochCost_eq_stageCost h hν hω]
              exact hk₁.indexEpochCost_le h hω Z₂
            have hmin2 : indexMinEpochCost p q ν ω β₂ = stageCost p q ν ω Z₂ β₂ := by
              rw [indexMinEpochCost_def, indexEpochCost_eq_stageCost h hν hω]
            have hsub := stageCost_sub_eq h hν hω Z₂ β₁ β₂
            rw [epochExpectedDuration_eq_add hν, neg_mul, mul_comm (β₂ - β₁)] at hsub
            have hmul : ((Z₂ : ℝ) + expectedDelay ν) * (β₂ - β₁) ≤
                ((K : ℝ) + expectedDelay ν) * (β₂ - β₁) :=
              mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hβ)
            dsimp [L]; linarith
        _ = L := stationaryPostDelayExpect_const p q ν L
    have hnonneg : 0 ≤ indexNetObj p q ν β₁ - indexNetObj p q ν β₂ := by
      have hmul : 0 ≤ (β₂ - β₁) * expectedDelay ν :=
        mul_nonneg (sub_nonneg.mpr hβ) hν.expectedDelay_pos.le
      linarith
    rw [abs_of_nonneg hnonneg, abs_sub_comm β₁ β₂, abs_of_nonneg (sub_nonneg.mpr hβ)]
    exact hupper
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  let C : ℝ := (K : ℝ) + expectedDelay ν + 1
  have hC : 0 < C := by
    dsimp [C]; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K), hν.expectedDelay_pos]
  refine ⟨min (b - β₀) (ε / C), lt_min (sub_pos.mpr hβ₀b) (div_pos hε hC), fun {β} hβ ↦ ?_⟩
  rw [Real.dist_eq] at hβ ⊢
  have hβb : β < b := by linarith [(abs_lt.mp (lt_of_lt_of_le hβ (min_le_left _ _))).2]
  have hdist : |β - β₀| < ε / C := lt_of_lt_of_le hβ (min_le_right _ _)
  rcases le_total β β₀ with hle | hge
  · calc |indexNetObj p q ν β - indexNetObj p q ν β₀|
        ≤ ((K : ℝ) + expectedDelay ν) * |β - β₀| := hlip hle hβ₀b
      _ ≤ C * |β - β₀| := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (abs_nonneg _)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  · rw [abs_sub_comm]
    calc |indexNetObj p q ν β₀ - indexNetObj p q ν β|
        ≤ ((K : ℝ) + expectedDelay ν) * |β₀ - β| := hlip hge hβb
      _ ≤ C * |β₀ - β| := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (abs_nonneg _)
      _ = C * |β - β₀| := by rw [abs_sub_comm]
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC
      _ = ε := mul_div_cancel₀ ε hC.ne'

/-- At $\beta = 0$, `indexNetObj p q ν 0` equals `zeroWaitStationaryUoI p q ν > 0`. -/
theorem indexNetObj_zero_eq {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    indexNetObj p q ν 0 = zeroWaitStationaryUoI p q ν := by
  rw [indexNetObj_def, zeroWaitStationaryUoI_def, stationaryPostDelayExpect_def,
    stationaryPostDelayExpect_def]
  congr 1; ext y
  have h1 := reachableBeliefs_subset_Icc h (one_sub_qStep_mem_reachableBeliefs p q y)
  have h2 := reachableBeliefs_subset_Icc h (pStep_mem_reachableBeliefs p q y)
  have hfind : ∀ ω ∈ Set.Icc 0 1, indexThresholdWait p q ν ω 0 = 0 := fun ω hω ↦
    (isIndexThresholdWait_indexThresholdWait h ν hω
      (lt_trans (zeroWaitStationaryAvgUoI_pos h hν)
        (zeroWaitStationaryAvgUoI_lt_equilibriumEntropy h hν))).unique
      ((isIndexThresholdWait_zero_iff p q ν h.add_ne_zero ω 0).mpr (indexFunc_nonneg h ν hω))
  rw [indexMinEpochCost_def, hfind _ h1, indexEpochCost_eq_stageCost h hν h1,
    stageCost_zero_eq h hν h1, zero_mul, sub_zero,
    indexMinEpochCost_def, hfind _ h2, indexEpochCost_eq_stageCost h hν h2,
    stageCost_zero_eq h hν h2, zero_mul, sub_zero]

/-- At $\beta_{\mathrm{zw}} = \mathrm{zeroWaitStationaryAvgUoI}\;p\;q\;\nu < H(\omega^*)$,
`indexNetObj p q ν β_zw ≤ 0`. -/
theorem indexNetObj_zeroWaitAvg_nonpos {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    indexNetObj p q ν (zeroWaitStationaryAvgUoI p q ν) ≤ 0 := by
  let βzw := zeroWaitStationaryAvgUoI p q ν
  have hβzw := zeroWaitStationaryAvgUoI_lt_equilibriumEntropy h hν
  have hs1 := summable_stationaryPostDelayExpect_indexMinEpochCost h hν hβzw
  have hs2 : Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * (epochExpectedUoI p q ν (1 - qStep p q y) 0 -
        βzw * expectedDelay ν) +
        (1 - equilibriumBelief p q) *
          (epochExpectedUoI p q ν (pStep p q y) 0 - βzw * expectedDelay ν))) :=
    summable_stationaryPostDelayExpect_of_bddOn_Icc h ν
      (fun ω ↦ epochExpectedUoI p q ν ω 0 - βzw * expectedDelay ν)
      (C := expectedDelay ν + |βzw| * expectedDelay ν) fun ω hω ↦ by
    have h0 := epochExpectedUoI_nonneg h ν hω 0
    have h1 := (epochExpectedUoI_le_epochExpectedDuration h hν hω 0).trans_eq
      (epochExpectedDuration_zero ν)
    rw [abs_le]; constructor <;> nlinarith [le_abs_self βzw, neg_abs_le βzw, hν.expectedDelay_pos]
  rw [indexNetObj_def]
  calc stationaryPostDelayExpect p q ν (fun ω ↦ indexMinEpochCost p q ν ω βzw)
      ≤ stationaryPostDelayExpect p q ν
          (fun ω ↦ epochExpectedUoI p q ν ω 0 - βzw * expectedDelay ν) := by
        refine stationaryPostDelayExpect_mono h ν hs1 hs2 fun ω hω ↦ ?_
        have hk₀ := isIndexThresholdWait_indexThresholdWait h ν hω hβzw
        rw [indexMinEpochCost_def]
        calc indexEpochCost p q ν ω (indexThresholdWait p q ν ω βzw) βzw
            ≤ indexEpochCost p q ν ω 0 βzw := hk₀.indexEpochCost_le h hω 0
          _ = stageCost p q ν ω 0 βzw := indexEpochCost_eq_stageCost h hν hω 0 βzw
          _ = epochExpectedUoI p q ν ω 0 - βzw * expectedDelay ν := stageCost_zero_eq h hν hω βzw
    _ = 0 := by
        rw [stationaryPostDelayExpect_zeroWait_sub h hν βzw]
        dsimp only [βzw]
        rw [zeroWaitStationaryAvgUoI_def, div_mul_cancel₀ _ hν.expectedDelay_pos.ne', sub_self]

/-- Existence and uniqueness of the root $\beta_\psi \in (-\infty, H(\omega^*))$ of
`indexNetObj p q ν β = 0`. -/
theorem existsUnique_indexNetObj_eq_zero {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    ∃! β : ℝ, β ∈ Set.Iio (binaryEntropy (equilibriumBelief p q)) ∧ indexNetObj p q ν β = 0 := by
  let βzw := zeroWaitStationaryAvgUoI p q ν
  have hβzw_pos := zeroWaitStationaryAvgUoI_pos h hν
  have hβzw_lt := zeroWaitStationaryAvgUoI_lt_equilibriumEntropy h hν
  have hsub : Set.Icc 0 βzw ⊆ Set.Iio (binaryEntropy (equilibriumBelief p q)) :=
    fun x hx ↦ lt_of_le_of_lt hx.2 hβzw_lt
  have hf0 : 0 < indexNetObj p q ν 0 := by
    rw [indexNetObj_zero_eq h hν]; exact zeroWaitStationaryUoI_pos h hν
  have hfzw : indexNetObj p q ν βzw ≤ 0 := indexNetObj_zeroWaitAvg_nonpos h hν
  obtain ⟨βψ, hβψ_mem, hβψ_eq⟩ := intermediate_value_Icc' hβzw_pos.le
    ((continuousOn_indexNetObj h hν).mono hsub) ⟨hfzw, hf0.le⟩
  refine ⟨βψ, ⟨hsub hβψ_mem, hβψ_eq⟩, fun β' hβ' ↦ ?_⟩
  exact (indexNetObj_strictAntiOn h hν).injOn hβ'.1 (hsub hβψ_mem) (hβ'.2.trans hβψ_eq.symm)

/-- Optimal average UoI $\beta_\psi = \bar{p}_{\mathrm{nopt}}$ of the large-delay SMDP. -/
noncomputable def indexOptAvgUoI (p q : ℝ) (ν : PMF ℕ) : ℝ := by
  classical
  exact if hex : ∃ β : ℝ, β ∈ Set.Iio (binaryEntropy (equilibriumBelief p q)) ∧
      indexNetObj p q ν β = 0 then
    Classical.choose hex
  else 0

/-- Strict entropy gap $\beta_\psi < H(\omega^*)$. -/
theorem indexOptAvgUoI_lt_equilibriumEntropy {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    indexOptAvgUoI p q ν < binaryEntropy (equilibriumBelief p q) := by
  classical
  have hex : ∃ β : ℝ, β ∈ Set.Iio (binaryEntropy (equilibriumBelief p q)) ∧
      indexNetObj p q ν β = 0 := (existsUnique_indexNetObj_eq_zero h hν).exists
  simp only [indexOptAvgUoI, dite_eq_left hex]
  exact (Classical.choose_spec hex).1

/-- Root identity `indexNetObj p q ν (indexOptAvgUoI p q ν) = 0`. -/
theorem indexNetObj_indexOptAvgUoI {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    indexNetObj p q ν (indexOptAvgUoI p q ν) = 0 := by
  classical
  have hex : ∃ β : ℝ, β ∈ Set.Iio (binaryEntropy (equilibriumBelief p q)) ∧
      indexNetObj p q ν β = 0 := (existsUnique_indexNetObj_eq_zero h hν).exists
  simp only [indexOptAvgUoI, dite_eq_left hex]
  exact (Classical.choose_spec hex).2

/-- Strict positivity $0 < \beta_\psi$. -/
theorem indexOptAvgUoI_pos {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    0 < indexOptAvgUoI p q ν := by
  by_contra hle; push Not at hle
  have h0 : 0 < indexNetObj p q ν 0 := by
    rw [indexNetObj_zero_eq h hν]; exact zeroWaitStationaryUoI_pos h hν
  have hanti := indexNetObj_sub_le h hν hle (lt_trans (zeroWaitStationaryAvgUoI_pos h hν)
    (zeroWaitStationaryAvgUoI_lt_equilibriumEntropy h hν))
  linarith [indexNetObj_indexOptAvgUoI h hν,
    mul_nonneg (sub_nonneg.mpr hle) hν.expectedDelay_pos.le]

/-- Upper bound $\beta_\psi \le \mathrm{zeroWaitStationaryAvgUoI}\;p\;q\;\nu$. -/
theorem indexOptAvgUoI_le_zeroWaitStationaryAvgUoI {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) :
    indexOptAvgUoI p q ν ≤ zeroWaitStationaryAvgUoI p q ν := by
  by_contra hgt; push Not at hgt
  have hlt := indexNetObj_strictAntiOn h hν (zeroWaitStationaryAvgUoI_lt_equilibriumEntropy h hν)
    (indexOptAvgUoI_lt_equilibriumEntropy h hν) hgt
  linarith [indexNetObj_zeroWaitAvg_nonpos h hν, indexNetObj_indexOptAvgUoI h hν]

/-- Uniqueness characterization of `indexOptAvgUoI`. -/
theorem indexOptAvgUoI_eq_of_indexNetObj_eq_zero {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) {β : ℝ}
    (hβ : β < binaryEntropy (equilibriumBelief p q)) (h0 : indexNetObj p q ν β = 0) :
    indexOptAvgUoI p q ν = β :=
  (existsUnique_indexNetObj_eq_zero h hν).unique
    ⟨indexOptAvgUoI_lt_equilibriumEntropy h hν, indexNetObj_indexOptAvgUoI h hν⟩ ⟨hβ, h0⟩

/-- Relative value function $V_\psi(\omega)$ of the large-delay SMDP. -/
noncomputable def indexRelVal (p q : ℝ) (ν : PMF ℕ) (ω : ℝ) : ℝ :=
  indexMinEpochCost p q ν ω (indexOptAvgUoI p q ν)

/-- Definitional unfolding of `indexRelVal`. -/
theorem indexRelVal_def (p q : ℝ) (ν : PMF ℕ) (ω : ℝ) :
    indexRelVal p q ν ω = indexMinEpochCost p q ν ω (indexOptAvgUoI p q ν) := by rfl

/-- Vanishing of `largeDelayContinuation p q ν (indexRelVal p q ν)`. -/
theorem largeDelayContinuation_indexRelVal_eq_zero {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) :
    largeDelayContinuation p q ν (indexRelVal p q ν) = 0 :=
  indexNetObj_indexOptAvgUoI h hν

/-- Theorem 2: large-delay Bellman optimality equation
attained at `indexThresholdWait p q ν ω (indexOptAvgUoI p q ν)`. -/
theorem theorem2_bellman_optimality {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) :
    IsLeast (Set.range (indexBellmanRHS p q ν (indexRelVal p q ν) ω (indexOptAvgUoI p q ν)))
      (indexRelVal p q ν ω) := by
  have hk₀ := isIndexThresholdWait_indexThresholdWait h ν hω
    (indexOptAvgUoI_lt_equilibriumEntropy h hν)
  have hval : indexBellmanRHS p q ν (indexRelVal p q ν) ω (indexOptAvgUoI p q ν)
      (indexThresholdWait p q ν ω (indexOptAvgUoI p q ν)) = indexRelVal p q ν ω := by
    rw [indexBellmanRHS_def, ← indexMinEpochCost_def, ← indexRelVal_def,
      largeDelayContinuation_indexRelVal_eq_zero h hν, add_zero]
  rw [← hval]
  exact hk₀.isLeast_range_indexBellmanRHS h (indexRelVal p q ν) hω

/-- Stationary Bellman cancellation. -/
theorem stationaryPostDelayExpect_indexEpochCost_eq_zero {p q : ℝ} (ν : PMF ℕ) (Vψ : ℝ → ℝ)
    (Zopt : ℝ → ℕ) (pNopt : ℝ)
    (hBellman : ∀ ω, Vψ ω =
      indexEpochCost p q ν ω (Zopt ω) pNopt + largeDelayContinuation p q ν Vψ)
    (hSumV : Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * Vψ (1 - qStep p q y) +
        (1 - equilibriumBelief p q) * Vψ (pStep p q y)))) :
    stationaryPostDelayExpect p q ν
      (fun ω ↦ indexEpochCost p q ν ω (Zopt ω) pNopt) = 0 := by
  let c := largeDelayContinuation p q ν Vψ
  have hEpoch : ∀ ω, indexEpochCost p q ν ω (Zopt ω) pNopt = Vψ ω - c := fun ω ↦ by
    have hB := hBellman ω; linarith
  rw [stationaryPostDelayExpect_def]
  have hterm : (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q *
          indexEpochCost p q ν (1 - qStep p q y) (Zopt (1 - qStep p q y)) pNopt +
        (1 - equilibriumBelief p q) *
          indexEpochCost p q ν (pStep p q y) (Zopt (pStep p q y)) pNopt)) =
      fun y : ℕ ↦ (ν y).toReal *
        (equilibriumBelief p q * Vψ (1 - qStep p q y) +
          (1 - equilibriumBelief p q) * Vψ (pStep p q y)) - (ν y).toReal * c := by
    ext y; rw [hEpoch (1 - qStep p q y), hEpoch (pStep p q y)]; ring
  rw [hterm, hSumV.tsum_sub ((summable_pmf_toReal ν).mul_right c), tsum_mul_right,
    tsum_pmf_toReal_eq_one ν, one_mul, ← largeDelayContinuation_def p q ν Vψ]
  exact sub_self c

/-- Cumulative expected UoI over $n + 1$ epochs ($0, \dots, n$) in the large-delay SMDP starting
at $\omega_0$ under non-stationary policy sequence $\sigma$. -/
noncomputable def largeDelayCumUoI (p q : ℝ) (ν : PMF ℕ) (ω₀ : ℝ) (σ : ℕ → ℝ → ℕ)
    (n : ℕ) : ℝ :=
  epochExpectedUoI p q ν ω₀ (σ 0 ω₀) +
    ∑ i ∈ Finset.range n,
      stationaryPostDelayExpect p q ν (fun ω ↦ epochExpectedUoI p q ν ω (σ (i + 1) ω))

/-- Cumulative expected duration over $n + 1$ epochs ($0, \dots, n$) in the large-delay SMDP
under non-stationary policy sequence $\sigma$. -/
noncomputable def largeDelayCumDuration (p q : ℝ) (ν : PMF ℕ) (ω₀ : ℝ) (σ : ℕ → ℝ → ℕ)
    (n : ℕ) : ℝ :=
  epochExpectedDuration ν (σ 0 ω₀) +
    ∑ i ∈ Finset.range n,
      stationaryPostDelayExpect p q ν (fun ω ↦ epochExpectedDuration ν (σ (i + 1) ω))

/-- $n$-horizon average UoI in the large-delay SMDP. -/
noncomputable def largeDelayAvgUoI (p q : ℝ) (ν : PMF ℕ) (ω₀ : ℝ) (σ : ℕ → ℝ → ℕ)
    (n : ℕ) : ℝ :=
  largeDelayCumUoI p q ν ω₀ σ n / largeDelayCumDuration p q ν ω₀ σ n

private theorem stationaryPostDelayExpect_uoi_sub_mul_dur {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) (d : ℝ → ℕ) (β : ℝ)
    (hd : Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * (d (1 - qStep p q y) : ℝ) +
        (1 - equilibriumBelief p q) * (d (pStep p q y) : ℝ)))) :
    expectedDelay ν ≤ stationaryPostDelayExpect p q ν (fun ω ↦ epochExpectedDuration ν (d ω)) ∧
    Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q *
          (epochExpectedUoI p q ν (1 - qStep p q y) (d (1 - qStep p q y)) -
            β * epochExpectedDuration ν (d (1 - qStep p q y))) +
        (1 - equilibriumBelief p q) *
          (epochExpectedUoI p q ν (pStep p q y) (d (pStep p q y)) -
            β * epochExpectedDuration ν (d (pStep p q y))))) ∧
    stationaryPostDelayExpect p q ν (fun ω ↦ epochExpectedUoI p q ν ω (d ω)) -
        β * stationaryPostDelayExpect p q ν (fun ω ↦ epochExpectedDuration ν (d ω)) =
      stationaryPostDelayExpect p q ν
        (fun ω ↦ epochExpectedUoI p q ν ω (d ω) - β * epochExpectedDuration ν (d ω)) := by
  have hs_dur : Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * epochExpectedDuration ν (d (1 - qStep p q y)) +
        (1 - equilibriumBelief p q) * epochExpectedDuration ν (d (pStep p q y)))) := by
    have heq : (fun y : ℕ ↦ (ν y).toReal *
        (equilibriumBelief p q * epochExpectedDuration ν (d (1 - qStep p q y)) +
          (1 - equilibriumBelief p q) * epochExpectedDuration ν (d (pStep p q y)))) =
        fun y : ℕ ↦ (ν y).toReal *
          (equilibriumBelief p q * (d (1 - qStep p q y) : ℝ) +
            (1 - equilibriumBelief p q) * (d (pStep p q y) : ℝ)) +
          (ν y).toReal * expectedDelay ν := by
      ext y; rw [epochExpectedDuration_eq_add hν, epochExpectedDuration_eq_add hν]; ring
    rw [heq]; exact hd.add ((summable_pmf_toReal ν).mul_right _)
  have hs_uoi : Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * epochExpectedUoI p q ν (1 - qStep p q y) (d (1 - qStep p q y)) +
        (1 - equilibriumBelief p q) * epochExpectedUoI p q ν (pStep p q y) (d (pStep p q y)))) := by
    refine Summable.of_nonneg_of_le (fun y ↦ ?_) (fun y ↦ ?_) hs_dur
    · have h1 := reachableBeliefs_subset_Icc h (one_sub_qStep_mem_reachableBeliefs p q y)
      have h2 := reachableBeliefs_subset_Icc h (pStep_mem_reachableBeliefs p q y)
      exact mul_nonneg ENNReal.toReal_nonneg (add_nonneg
        (mul_nonneg h.equilibriumBelief_pos.le (epochExpectedUoI_nonneg h ν h1 _))
        (mul_nonneg (sub_nonneg.mpr h.equilibriumBelief_lt_one.le)
          (epochExpectedUoI_nonneg h ν h2 _)))
    · have h1 := reachableBeliefs_subset_Icc h (one_sub_qStep_mem_reachableBeliefs p q y)
      have h2 := reachableBeliefs_subset_Icc h (pStep_mem_reachableBeliefs p q y)
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (epochExpectedUoI_le_epochExpectedDuration h hν h1 _)
          h.equilibriumBelief_pos.le)
        (mul_le_mul_of_nonneg_left (epochExpectedUoI_le_epochExpectedDuration h hν h2 _)
          (sub_nonneg.mpr h.equilibriumBelief_lt_one.le))) ENNReal.toReal_nonneg
  have hdur_ge : expectedDelay ν ≤
      stationaryPostDelayExpect p q ν (fun ω ↦ epochExpectedDuration ν (d ω)) := by
    rw [← stationaryPostDelayExpect_const p q ν (expectedDelay ν)]
    exact stationaryPostDelayExpect_mono h ν
      (summable_stationaryPostDelayExpect_of_bdd p q ν (F := fun _ ↦ expectedDelay ν)
        (C := |expectedDelay ν|) fun _ ↦ le_rfl)
      hs_dur fun ω _ ↦ expectedDelay_le_epochExpectedDuration hν (d ω)
  have hs_bdur : Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * (β * epochExpectedDuration ν (d (1 - qStep p q y))) +
        (1 - equilibriumBelief p q) * (β * epochExpectedDuration ν (d (pStep p q y))))) := by
    convert hs_dur.mul_left β using 1; ext y; ring
  have hs_sub := summable_stationaryPostDelayExpect_sub p q ν
    (fun ω ↦ epochExpectedUoI p q ν ω (d ω)) (fun ω ↦ β * epochExpectedDuration ν (d ω))
    hs_uoi hs_bdur
  refine ⟨hdur_ge, hs_sub, ?_⟩
  rw [← stationaryPostDelayExpect_const_mul,
    ← stationaryPostDelayExpect_sub p q ν (F := fun ω ↦ epochExpectedUoI p q ν ω (d ω))
      (G := fun ω ↦ β * epochExpectedDuration ν (d ω)) hs_uoi hs_bdur]

private theorem step_net_cost_nonneg {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) (d : ℝ → ℕ)
    (hd : Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * (d (1 - qStep p q y) : ℝ) +
        (1 - equilibriumBelief p q) * (d (pStep p q y) : ℝ)))) :
    expectedDelay ν ≤ stationaryPostDelayExpect p q ν (fun ω ↦ epochExpectedDuration ν (d ω)) ∧
    0 ≤ stationaryPostDelayExpect p q ν (fun ω ↦ epochExpectedUoI p q ν ω (d ω)) -
      indexOptAvgUoI p q ν * stationaryPostDelayExpect p q ν (fun ω ↦ epochExpectedDuration ν (d ω))
        := by
  let βψ := indexOptAvgUoI p q ν
  have hβψ := indexOptAvgUoI_lt_equilibriumEntropy h hν
  obtain ⟨hdur_ge, hs_sub, hsub_eq⟩ :=
    stationaryPostDelayExpect_uoi_sub_mul_dur h hν d βψ hd
  refine ⟨hdur_ge, ?_⟩
  rw [hsub_eq, ← indexNetObj_indexOptAvgUoI h hν, indexNetObj_def]
  refine stationaryPostDelayExpect_mono h ν
    (summable_stationaryPostDelayExpect_indexMinEpochCost h hν hβψ) hs_sub fun ω hω ↦ ?_
  have hk₀ := isIndexThresholdWait_indexThresholdWait h ν hω hβψ
  rw [indexMinEpochCost_def]
  calc indexEpochCost p q ν ω (indexThresholdWait p q ν ω βψ) βψ
      ≤ indexEpochCost p q ν ω (d ω) βψ := hk₀.indexEpochCost_le h hω (d ω)
    _ = stageCost p q ν ω (d ω) βψ := indexEpochCost_eq_stageCost h hν hω (d ω) βψ
    _ = epochExpectedUoI p q ν ω (d ω) - βψ * epochExpectedDuration ν (d ω) :=
        stageCost_eq_epochExpectedUoI_sub h hν hω (d ω) βψ

/-- Global optimality of $\beta_\psi$ over all stationary policies $d : \mathbb{R} \to \mathbb{N}$
in the large-delay SMDP. -/
theorem indexOptAvgUoI_le_largeDelayStationaryAvg {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) (d : ℝ → ℕ)
    (hd : Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * (d (1 - qStep p q y) : ℝ) +
        (1 - equilibriumBelief p q) * (d (pStep p q y) : ℝ)))) :
    indexOptAvgUoI p q ν ≤
      stationaryPostDelayExpect p q ν (fun ω ↦ epochExpectedUoI p q ν ω (d ω)) /
        stationaryPostDelayExpect p q ν (fun ω ↦ epochExpectedDuration ν (d ω)) := by
  obtain ⟨hdur_ge, hnet⟩ := step_net_cost_nonneg h hν d hd
  exact (le_div_iff₀ (lt_of_lt_of_le hν.expectedDelay_pos hdur_ge)).mpr (sub_nonneg.mp hnet)

/-- Global optimality of $\beta_\psi$ over every non-stationary policy sequence
$\sigma : \mathbb{N} \to \mathbb{R} \to \mathbb{N}$ in the large-delay SMDP. -/
theorem indexOptAvgUoI_le_largeDelayAvg {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {ω₀ : ℝ} (hω₀ : ω₀ ∈ Set.Icc 0 1) (σ : ℕ → ℝ → ℕ)
    (hσ : ∀ i : ℕ, Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * (σ (i + 1) (1 - qStep p q y) : ℝ) +
        (1 - equilibriumBelief p q) * (σ (i + 1) (pStep p q y) : ℝ)))) :
    (∀ n : ℕ, indexOptAvgUoI p q ν + indexRelVal p q ν ω₀ / largeDelayCumDuration p q ν ω₀ σ n ≤
      largeDelayAvgUoI p q ν ω₀ σ n) ∧
    (∀ L : ℝ, Tendsto (largeDelayAvgUoI p q ν ω₀ σ) atTop (𝓝 L) → indexOptAvgUoI p q ν ≤ L) := by
  let βψ := indexOptAvgUoI p q ν
  have hβψ := indexOptAvgUoI_lt_equilibriumEntropy h hν
  have h0 : indexRelVal p q ν ω₀ ≤
      epochExpectedUoI p q ν ω₀ (σ 0 ω₀) - βψ * epochExpectedDuration ν (σ 0 ω₀) := by
    have hk₀ := isIndexThresholdWait_indexThresholdWait h ν hω₀ hβψ
    rw [indexRelVal_def, indexMinEpochCost_def]
    calc indexEpochCost p q ν ω₀ (indexThresholdWait p q ν ω₀ βψ) βψ
        ≤ indexEpochCost p q ν ω₀ (σ 0 ω₀) βψ := hk₀.indexEpochCost_le h hω₀ (σ 0 ω₀)
      _ = stageCost p q ν ω₀ (σ 0 ω₀) βψ := indexEpochCost_eq_stageCost h hν hω₀ (σ 0 ω₀) βψ
      _ = epochExpectedUoI p q ν ω₀ (σ 0 ω₀) - βψ * epochExpectedDuration ν (σ 0 ω₀) :=
          stageCost_eq_epochExpectedUoI_sub h hν hω₀ (σ 0 ω₀) βψ
  have hdur_lb : ∀ n : ℕ, ((n : ℝ) + 1) * expectedDelay ν ≤
      largeDelayCumDuration p q ν ω₀ σ n := fun n ↦ by
    rw [largeDelayCumDuration]
    have h0d := expectedDelay_le_epochExpectedDuration hν (σ 0 ω₀)
    have hsumd : (n : ℝ) * expectedDelay ν ≤ ∑ i ∈ Finset.range n,
        stationaryPostDelayExpect p q ν (fun ω ↦ epochExpectedDuration ν (σ (i + 1) ω)) := by
      calc (n : ℝ) * expectedDelay ν = ∑ _i ∈ Finset.range n, expectedDelay ν := by simp
        _ ≤ ∑ i ∈ Finset.range n,
              stationaryPostDelayExpect p q ν (fun ω ↦ epochExpectedDuration ν (σ (i + 1) ω)) :=
            Finset.sum_le_sum fun i _ ↦ (step_net_cost_nonneg h hν (σ (i + 1)) (hσ i)).1
    linarith
  have hfin : ∀ n : ℕ, βψ + indexRelVal p q ν ω₀ / largeDelayCumDuration p q ν ω₀ σ n ≤
      largeDelayAvgUoI p q ν ω₀ σ n := fun n ↦ by
    have hd_pos : 0 < largeDelayCumDuration p q ν ω₀ σ n :=
      lt_of_lt_of_le (mul_pos (by positivity) hν.expectedDelay_pos) (hdur_lb n)
    have hnet_sum : indexRelVal p q ν ω₀ ≤
        largeDelayCumUoI p q ν ω₀ σ n - βψ * largeDelayCumDuration p q ν ω₀ σ n := by
      have hpos_sum : 0 ≤ ∑ i ∈ Finset.range n,
          (stationaryPostDelayExpect p q ν (fun ω ↦ epochExpectedUoI p q ν ω (σ (i + 1) ω)) -
            βψ * stationaryPostDelayExpect p q ν (fun ω ↦ epochExpectedDuration ν (σ (i + 1) ω))) :=
        Finset.sum_nonneg fun i _ ↦ (step_net_cost_nonneg h hν (σ (i + 1)) (hσ i)).2
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hpos_sum
      rw [largeDelayCumUoI, largeDelayCumDuration]
      linarith
    rw [largeDelayAvgUoI, le_div_iff₀ hd_pos, add_mul, div_mul_cancel₀ _ hd_pos.ne']
    linarith
  refine ⟨hfin, fun L hL ↦ ?_⟩
  have htend_cdur : Tendsto (largeDelayCumDuration p q ν ω₀ σ) atTop atTop :=
    tendsto_atTop_mono hdur_lb
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
        hν.expectedDelay_pos)
  have htend_lhs : Tendsto (fun n : ℕ ↦ βψ +
    indexRelVal p q ν ω₀ / largeDelayCumDuration p q ν ω₀ σ n)
      atTop (𝓝 (βψ + 0)) := tendsto_const_nhds.add (tendsto_const_nhds.div_atTop htend_cdur)
  rw [add_zero] at htend_lhs
  exact le_of_tendsto_of_tendsto htend_lhs hL (Eventually.of_forall hfin)

/-- The stationary index threshold policy attains $\beta_\psi$ asymptotically from any initial
belief $\omega_0 \in [0, 1]$. -/
theorem tendsto_largeDelayAvgUoI_indexPolicy {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {ω₀ : ℝ} (hω₀ : ω₀ ∈ Set.Icc 0 1) :
    Tendsto
      (largeDelayAvgUoI p q ν ω₀ (fun _ ω ↦ indexThresholdWait p q ν ω (indexOptAvgUoI p q ν)))
      atTop (𝓝 (indexOptAvgUoI p q ν)) := by
  let βψ := indexOptAvgUoI p q ν
  let dψ : ℝ → ℕ := fun ω ↦ indexThresholdWait p q ν ω βψ
  have hβψ := indexOptAvgUoI_lt_equilibriumEntropy h hν
  obtain ⟨K, hK⟩ := exists_indexThresholdWait_le h ν hβψ
  have hdψ_sum : Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * (dψ (1 - qStep p q y) : ℝ) +
        (1 - equilibriumBelief p q) * (dψ (pStep p q y) : ℝ))) := by
    refine summable_pmf_toReal_mul_of_bdd ν (C := (K : ℝ)) fun y ↦ ?_
    have h1 : (dψ (1 - qStep p q y) : ℝ) ≤ (K : ℝ) :=
      Nat.cast_le.mpr (hK _ (reachableBeliefs_subset_Icc h
        (one_sub_qStep_mem_reachableBeliefs p q y)))
    have h2 : (dψ (pStep p q y) : ℝ) ≤ (K : ℝ) :=
      Nat.cast_le.mpr (hK _ (reachableBeliefs_subset_Icc h (pStep_mem_reachableBeliefs p q y)))
    have hω0 := h.equilibriumBelief_pos.le
    have hω1 := sub_nonneg.mpr h.equilibriumBelief_lt_one.le
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hstep_eq : stationaryPostDelayExpect p q ν (fun ω ↦ epochExpectedUoI p q ν ω (dψ ω)) -
      βψ * stationaryPostDelayExpect p q ν (fun ω ↦ epochExpectedDuration ν (dψ ω)) = 0 := by
    obtain ⟨_, _, hsub_eq⟩ := stationaryPostDelayExpect_uoi_sub_mul_dur h hν dψ βψ hdψ_sum
    rw [hsub_eq, stationaryPostDelayExpect_def, ← indexNetObj_indexOptAvgUoI h hν, indexNetObj_def,
      stationaryPostDelayExpect_def]
    congr 1; ext y
    have h1 := reachableBeliefs_subset_Icc h (one_sub_qStep_mem_reachableBeliefs p q y)
    have h2 := reachableBeliefs_subset_Icc h (pStep_mem_reachableBeliefs p q y)
    rw [indexMinEpochCost_def, indexEpochCost_eq_stageCost h hν h1,
      stageCost_eq_epochExpectedUoI_sub h hν h1,
      indexMinEpochCost_def, indexEpochCost_eq_stageCost h hν h2,
      stageCost_eq_epochExpectedUoI_sub h hν h2]
  have hdur_lb : ∀ n : ℕ, ((n : ℝ) + 1) * expectedDelay ν ≤
      largeDelayCumDuration p q ν ω₀ (fun _ ↦ dψ) n := fun n ↦ by
    rw [largeDelayCumDuration]
    have h0d := expectedDelay_le_epochExpectedDuration hν (dψ ω₀)
    have hsumd : (n : ℝ) * expectedDelay ν ≤ ∑ _i ∈ Finset.range n,
        stationaryPostDelayExpect p q ν (fun ω ↦ epochExpectedDuration ν (dψ ω)) := by
      calc (n : ℝ) * expectedDelay ν = ∑ _i ∈ Finset.range n, expectedDelay ν := by simp
        _ ≤ ∑ _i ∈ Finset.range n,
              stationaryPostDelayExpect p q ν (fun ω ↦ epochExpectedDuration ν (dψ ω)) :=
            Finset.sum_le_sum fun _ _ ↦ (step_net_cost_nonneg h hν dψ hdψ_sum).1
    linarith
  have hexact : largeDelayAvgUoI p q ν ω₀ (fun _ ↦ dψ) =
      fun n ↦ βψ + indexRelVal p q ν ω₀ / largeDelayCumDuration p q ν ω₀ (fun _ ↦ dψ) n := by
    funext n
    have hd_pos : 0 < largeDelayCumDuration p q ν ω₀ (fun _ ↦ dψ) n :=
      lt_of_lt_of_le (mul_pos (by positivity) hν.expectedDelay_pos) (hdur_lb n)
    have hnet : largeDelayCumUoI p q ν ω₀ (fun _ ↦ dψ) n -
        βψ * largeDelayCumDuration p q ν ω₀ (fun _ ↦ dψ) n = indexRelVal p q ν ω₀ := by
      have hzero_sum : ∑ _i ∈ Finset.range n,
          (stationaryPostDelayExpect p q ν (fun ω ↦ epochExpectedUoI p q ν ω (dψ ω)) -
            βψ * stationaryPostDelayExpect p q ν (fun ω ↦ epochExpectedDuration ν (dψ ω))) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ hstep_eq
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hzero_sum
      have h0eq : epochExpectedUoI p q ν ω₀ (dψ ω₀) -
          βψ * epochExpectedDuration ν (dψ ω₀) = indexRelVal p q ν ω₀ := by
        rw [indexRelVal_def, indexMinEpochCost_def,
          indexEpochCost_eq_stageCost h hν hω₀, stageCost_eq_epochExpectedUoI_sub h hν hω₀]
      rw [largeDelayCumUoI, largeDelayCumDuration]
      linarith
    rw [largeDelayAvgUoI, div_eq_iff hd_pos.ne', add_mul, div_mul_cancel₀ _ hd_pos.ne']
    linarith
  change Tendsto (largeDelayAvgUoI p q ν ω₀ (fun _ ↦ dψ)) atTop (𝓝 βψ)
  rw [hexact]
  have htend_cdur : Tendsto (largeDelayCumDuration p q ν ω₀ (fun _ ↦ dψ)) atTop atTop :=
    tendsto_atTop_mono hdur_lb
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
        hν.expectedDelay_pos)
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop htend_cdur)

/-! ### 5. Algorithm 2 (`Bisec-index`) Convergence -/

/-- Bisection objective for Algorithm 2 (`Bisec-index`): equals
`indexNetObj p q ν β` for $\beta < H(\omega^*)$ and $-1$ for $\beta \ge H(\omega^*)$. -/
noncomputable def indexBisecObj (p q : ℝ) (ν : PMF ℕ) (β : ℝ) : ℝ :=
  if β < binaryEntropy (equilibriumBelief p q) then indexNetObj p q ν β else -1

/-- Definitional unfolding of `indexBisecObj`. -/
theorem indexBisecObj_def (p q : ℝ) (ν : PMF ℕ) (β : ℝ) :
    indexBisecObj p q ν β =
      if β < binaryEntropy (equilibriumBelief p q) then indexNetObj p q ν β else -1 := by rfl

/-- Connection between `indexBisecObj p q ν β` for $\beta < H(\omega^*)$ and the unconstrained
infimum over all waiting times $\mu \in \mathbb{N}$. -/
theorem indexBisecObj_eq_stationaryPostDelayExpect_iInf {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    indexBisecObj p q ν β =
      stationaryPostDelayExpect p q ν (fun ω ↦ ⨅ μ : ℕ, indexEpochCost p q ν ω μ β) := by
  have hpt : ∀ ω ∈ Set.Icc 0 1,
      indexMinEpochCost p q ν ω β = ⨅ μ : ℕ, indexEpochCost p q ν ω μ β := fun ω hω ↦ by
    have hk₀ := isIndexThresholdWait_indexThresholdWait h ν hω hβ
    have hbdd : BddBelow (Set.range (fun μ : ℕ ↦ indexEpochCost p q ν ω μ β)) :=
      ⟨indexMinEpochCost p q ν ω β, by rintro _ ⟨μ, rfl⟩; exact hk₀.indexEpochCost_le h hω μ⟩
    exact le_antisymm (le_ciInf fun μ ↦ hk₀.indexEpochCost_le h hω μ)
      (ciInf_le hbdd (indexThresholdWait p q ν ω β))
  rw [indexBisecObj_def, ite_eq_left hβ, indexNetObj_def, stationaryPostDelayExpect_def,
    stationaryPostDelayExpect_def]
  congr 1; ext y
  rw [hpt _ (reachableBeliefs_subset_Icc h (one_sub_qStep_mem_reachableBeliefs p q y)),
    hpt _ (reachableBeliefs_subset_Icc h (pStep_mem_reachableBeliefs p q y))]

private theorem indexBisecObj_pos_imp {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) (β : ℝ) (hpos : 0 < indexBisecObj p q ν β) :
    β ≤ indexOptAvgUoI p q ν := by
  rw [indexBisecObj_def] at hpos
  split_ifs at hpos with hβ
  · by_contra hgt; push Not at hgt
    have hlt := indexNetObj_strictAntiOn h hν (indexOptAvgUoI_lt_equilibriumEntropy h hν) hβ hgt
    linarith [indexNetObj_indexOptAvgUoI h hν]
  · linarith

private theorem indexBisecObj_nonpos_imp {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) (β : ℝ) (hnonpos : indexBisecObj p q ν β ≤ 0) :
    indexOptAvgUoI p q ν ≤ β := by
  rw [indexBisecObj_def] at hnonpos
  split_ifs at hnonpos with hβ
  · by_contra hlt; push Not at hlt
    have hgt := indexNetObj_strictAntiOn h hν hβ (indexOptAvgUoI_lt_equilibriumEntropy h hν) hlt
    linarith [indexNetObj_indexOptAvgUoI h hν]
  · push Not at hβ; exact le_trans (indexOptAvgUoI_lt_equilibriumEntropy h hν).le hβ

/-- Quantitative $(1/2)^{n+1}$ error bound for Algorithm 2 (`Bisec-index`). -/
theorem abs_bisecApprox_sub_indexOptAvgUoI_le {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) (n : ℕ) :
    |bisecApprox (indexBisecObj p q ν) n - indexOptAvgUoI p q ν| ≤ (1 / 2 : ℝ) ^ (n + 1) :=
  abs_bisecApprox_sub_le_of_sign (indexOptAvgUoI_pos h hν).le
    (le_trans (indexOptAvgUoI_lt_equilibriumEntropy h hν).le
      (binaryEntropy_le_one h.equilibriumBelief_pos.le h.equilibriumBelief_lt_one.le))
    (indexBisecObj_pos_imp h hν) (indexBisecObj_nonpos_imp h hν) n

/-- Geometric convergence of Algorithm 2 (`Bisec-index`) to $\beta_\psi =
\bar{p}_{\mathrm{nopt}}$. -/
theorem tendsto_bisecApprox_indexOptAvgUoI {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) :
    Tendsto (bisecApprox (indexBisecObj p q ν)) atTop (𝓝 (indexOptAvgUoI p q ν)) :=
  tendsto_bisecApprox_of_sign (indexOptAvgUoI_pos h hν).le
    (le_trans (indexOptAvgUoI_lt_equilibriumEntropy h hν).le
      (binaryEntropy_le_one h.equilibriumBelief_pos.le h.equilibriumBelief_lt_one.le))
    (indexBisecObj_pos_imp h hν) (indexBisecObj_nonpos_imp h hν)

/-! ### 6. Section V Zero-Wait Equivalence and Concrete Non-Vacuity Witness -/

/-- Zero-wait equivalence criterion: the index threshold policy reduces to
zero-wait across all reachable beliefs iff $\bar{p}_{\mathrm{zw}} \le \eta(\omega)$ for all
reachable beliefs $\omega$. -/
theorem indexPolicy_eq_zeroWait_iff {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    (∀ ω ∈ reachableBeliefs p q,
      indexThresholdWait p q ν ω (indexOptAvgUoI p q ν) = 0) ↔
    ∀ ω ∈ reachableBeliefs p q, zeroWaitStationaryAvgUoI p q ν ≤ indexFunc p q ν ω := by
  let βψ := indexOptAvgUoI p q ν
  have hβψ := indexOptAvgUoI_lt_equilibriumEntropy h hν
  constructor
  · intro hzero
    have hnet_zw : indexNetObj p q ν βψ = zeroWaitStationaryUoI p q ν - βψ * expectedDelay ν := by
      rw [indexNetObj_def, ← stationaryPostDelayExpect_zeroWait_sub h hν βψ,
        stationaryPostDelayExpect_def, stationaryPostDelayExpect_def]
      congr 1; ext y
      have h1_mem := one_sub_qStep_mem_reachableBeliefs p q y
      have h2_mem := pStep_mem_reachableBeliefs p q y
      have h1 := reachableBeliefs_subset_Icc h h1_mem
      have h2 := reachableBeliefs_subset_Icc h h2_mem
      rw [indexMinEpochCost_def, hzero _ h1_mem, indexEpochCost_eq_stageCost h hν h1,
        stageCost_zero_eq h hν h1,
        indexMinEpochCost_def, hzero _ h2_mem, indexEpochCost_eq_stageCost h hν h2,
        stageCost_zero_eq h hν h2]
    have hβ_eq : indexOptAvgUoI p q ν = zeroWaitStationaryAvgUoI p q ν := by
      rw [indexNetObj_indexOptAvgUoI h hν] at hnet_zw
      rw [zeroWaitStationaryAvgUoI_def, eq_div_iff hν.expectedDelay_pos.ne']
      linarith
    intro ω hω
    have hk₀ := isIndexThresholdWait_indexThresholdWait h ν (reachableBeliefs_subset_Icc h hω) hβψ
    rw [hzero ω hω, isIndexThresholdWait_zero_iff p q ν h.add_ne_zero, hβ_eq] at hk₀
    exact hk₀
  · intro hle
    let βzw := zeroWaitStationaryAvgUoI p q ν
    have hβzw := zeroWaitStationaryAvgUoI_lt_equilibriumEntropy h hν
    have hzero_zw : ∀ ω ∈ reachableBeliefs p q, indexThresholdWait p q ν ω βzw = 0 := fun ω hω ↦
      (isIndexThresholdWait_indexThresholdWait h ν (reachableBeliefs_subset_Icc h hω) hβzw).unique
        ((isIndexThresholdWait_zero_iff p q ν h.add_ne_zero ω βzw).mpr (hle ω hω))
    have hnet_zw : indexNetObj p q ν βzw = 0 := by
      rw [indexNetObj_def]
      have hcongr : stationaryPostDelayExpect p q ν (fun ω ↦ indexMinEpochCost p q ν ω βzw) =
          stationaryPostDelayExpect p q ν
            (fun ω ↦ epochExpectedUoI p q ν ω 0 - βzw * expectedDelay ν) := by
        rw [stationaryPostDelayExpect_def, stationaryPostDelayExpect_def]
        congr 1; ext y
        have h1_mem := one_sub_qStep_mem_reachableBeliefs p q y
        have h2_mem := pStep_mem_reachableBeliefs p q y
        have h1 := reachableBeliefs_subset_Icc h h1_mem
        have h2 := reachableBeliefs_subset_Icc h h2_mem
        rw [indexMinEpochCost_def, hzero_zw _ h1_mem, indexEpochCost_eq_stageCost h hν h1,
          stageCost_zero_eq h hν h1,
          indexMinEpochCost_def, hzero_zw _ h2_mem, indexEpochCost_eq_stageCost h hν h2,
          stageCost_zero_eq h hν h2]
      rw [hcongr, stationaryPostDelayExpect_zeroWait_sub h hν βzw]
      dsimp only [βzw]
      rw [zeroWaitStationaryAvgUoI_def, div_mul_cancel₀ _ hν.expectedDelay_pos.ne', sub_self]
    have hβ_eq : βψ = βzw := indexOptAvgUoI_eq_of_indexNetObj_eq_zero h hν hβzw hnet_zw
    intro ω hω
    change indexThresholdWait p q ν ω βψ = 0
    rw [hβ_eq]
    exact hzero_zw ω hω

/-- Concrete non-vacuity witness for Theorem 2, asymptotic attainment, and Algorithm 2 on the
Fig. 1 Markov source ($p = 0.05$, $q = 0.2$) with two-point transmission delay `twoPointDelayPMF 2`
and initial belief $\omega_0 = 1 / 2$. -/
theorem indexPolicy_nonvacuous_fig1 :
    IsLeast
      (Set.range (indexBellmanRHS (5 / 100) (20 / 100) (twoPointDelayPMF 2)
        (indexRelVal (5 / 100) (20 / 100) (twoPointDelayPMF 2)) (1 / 2)
        (indexOptAvgUoI (5 / 100) (20 / 100) (twoPointDelayPMF 2))))
      (indexRelVal (5 / 100) (20 / 100) (twoPointDelayPMF 2) (1 / 2)) ∧
    Tendsto
      (largeDelayAvgUoI (5 / 100) (20 / 100) (twoPointDelayPMF 2) (1 / 2)
        (fun _ ω ↦ indexThresholdWait (5 / 100) (20 / 100) (twoPointDelayPMF 2) ω
          (indexOptAvgUoI (5 / 100) (20 / 100) (twoPointDelayPMF 2))))
      atTop (𝓝 (indexOptAvgUoI (5 / 100) (20 / 100) (twoPointDelayPMF 2))) ∧
    Tendsto
      (bisecApprox (indexBisecObj (5 / 100) (20 / 100) (twoPointDelayPMF 2)))
      atTop (𝓝 (indexOptAvgUoI (5 / 100) (20 / 100) (twoPointDelayPMF 2))) := by
  have hν : IsValidDelayPMF (twoPointDelayPMF 2) := isValidDelayPMF_twoPointDelayPMF (by omega)
  have hω : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  exact ⟨theorem2_bellman_optimality isValidMarkovSource_fig1 hν hω,
    tendsto_largeDelayAvgUoI_indexPolicy isValidMarkovSource_fig1 hν hω,
    tendsto_bisecApprox_indexOptAvgUoI isValidMarkovSource_fig1 hν⟩

end Papers.arxiv_2405_02924
