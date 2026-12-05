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

public import Papers.arxiv_2405_02924.DelayAndCosts

/-!
# Stationary Post-Delay Expectations and SMDP/MDP Bellman Equations

This module formalizes stationary post-delay expectations (`stationaryPostDelayExpect`), the
zero-wait stationary UoI and strict entropy gap below $H(\omega^*)$, the repaired vs. literal-paper
expected relative future value functionals (`expectedRelFutureVal` vs. `paperExpectedRelFutureVal`),
and the unanchored MDP, $p$-anchored RVI, and SMDP Bellman optimality predicates from Sections
III–IV
and Appendices B–C of Xiaomeng Chen, Aimin Li, and Shaohua Wu, *"Optimal Sampling for
Uncertainty-of-Information Minimization in a Remote Monitoring System"* (`arXiv:2405.02924v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_02924.stationaryPostDelayExpect`, `zeroWaitStationaryUoI`,
  `zeroWaitStationaryAvgUoI`, `zeroWaitStationaryAvgUoI_lt_equilibriumEntropy`: stationary
  post-delay expectations and strict zero-wait entropy gap below $H(\omega^*)$.
* `Papers.arxiv_2405_02924.expectedPostDelayVal`, `expectedRelFutureVal`,
  `paperExpectedRelFutureVal`, `bellmanActionObj`, `paperBellmanActionObj`, `anchoredValue`:
  repaired vs. literal-paper expected relative future value functionals and Bellman objectives.
* `Papers.arxiv_2405_02924.SatisfiesUnanchoredMDPBellman`, `SatisfiesAnchoredRVI`,
  `SatisfiesSMDPBellman`, `SatisfiesPaperSMDPBellman`, `theorem1_smdp_iff_anchoredRVI`:
  Bellman optimality predicates and the SMDP-to-anchored-RVI equivalence.
-/

public section

namespace Papers.arxiv_2405_02924

open Filter
open scoped Topology ENNReal

/-! ### 1. Stationary Post-Delay Expectation and Strict Zero-Wait Entropy Gap -/

/-- Stationary post-delay expectation
$\mathbb{E}[\omega^* F(1 - q^{(Y)}) + (1 - \omega^*) F(p^{(Y)})]$ of a belief functional $F$. -/
noncomputable def stationaryPostDelayExpect (p q : ℝ) (ν : PMF ℕ) (F : ℝ → ℝ) : ℝ :=
  ∑' y : ℕ, (ν y).toReal *
    (equilibriumBelief p q * F (1 - qStep p q y) + (1 - equilibriumBelief p q) * F (pStep p q y))

/-- Definitional unfolding of `stationaryPostDelayExpect`. -/
theorem stationaryPostDelayExpect_def (p q : ℝ) (ν : PMF ℕ) (F : ℝ → ℝ) :
    stationaryPostDelayExpect p q ν F =
      ∑' y : ℕ, (ν y).toReal *
        (equilibriumBelief p q * F (1 - qStep p q y) +
          (1 - equilibriumBelief p q) * F (pStep p q y)) := by rfl

/-- The stationary post-delay expectation of a constant function equals that constant. -/
@[simp]
theorem stationaryPostDelayExpect_const (p q : ℝ) (ν : PMF ℕ) (c : ℝ) :
    stationaryPostDelayExpect p q ν (fun _ ↦ c) = c := by
  rw [stationaryPostDelayExpect_def]
  have hfun : (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * c + (1 - equilibriumBelief p q) * c)) =
      fun y : ℕ ↦ (ν y).toReal * c := by ext y; ring
  rw [hfun, tsum_mul_right, tsum_pmf_toReal_eq_one ν, one_mul]

/-- Summability of `stationaryPostDelayExpect` for any uniformly bounded $F$. -/
theorem summable_stationaryPostDelayExpect_of_bdd (p q : ℝ) (ν : PMF ℕ) {F : ℝ → ℝ} {C : ℝ}
    (hF : ∀ x, |F x| ≤ C) :
    Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * F (1 - qStep p q y) +
        (1 - equilibriumBelief p q) * F (pStep p q y))) := by
  refine summable_pmf_toReal_mul_of_bdd ν
    (C := (|equilibriumBelief p q| + |1 - equilibriumBelief p q|) * C) fun y ↦ ?_
  calc |equilibriumBelief p q * F (1 - qStep p q y) +
          (1 - equilibriumBelief p q) * F (pStep p q y)|
      ≤ |equilibriumBelief p q * F (1 - qStep p q y)| +
          |(1 - equilibriumBelief p q) * F (pStep p q y)| := abs_add_le _ _
    _ = |equilibriumBelief p q| * |F (1 - qStep p q y)| +
          |1 - equilibriumBelief p q| * |F (pStep p q y)| := by rw [abs_mul, abs_mul]
    _ ≤ (|equilibriumBelief p q| + |1 - equilibriumBelief p q|) * C := by
        have h1 := mul_le_mul_of_nonneg_left (hF (1 - qStep p q y))
          (abs_nonneg (equilibriumBelief p q))
        have h2 := mul_le_mul_of_nonneg_left (hF (pStep p q y))
          (abs_nonneg (1 - equilibriumBelief p q))
        linarith

/-- Additivity of `stationaryPostDelayExpect`. -/
theorem stationaryPostDelayExpect_add (p q : ℝ) (ν : PMF ℕ) {F G : ℝ → ℝ}
    (hF : Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * F (1 - qStep p q y) +
        (1 - equilibriumBelief p q) * F (pStep p q y))))
    (hG : Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * G (1 - qStep p q y) +
        (1 - equilibriumBelief p q) * G (pStep p q y)))) :
    stationaryPostDelayExpect p q ν (fun x ↦ F x + G x) =
      stationaryPostDelayExpect p q ν F + stationaryPostDelayExpect p q ν G := by
  rw [stationaryPostDelayExpect_def, stationaryPostDelayExpect_def, stationaryPostDelayExpect_def,
    ← hF.tsum_add hG]
  congr 1; ext y; ring

/-- Subtractivity of `stationaryPostDelayExpect`. -/
theorem stationaryPostDelayExpect_sub (p q : ℝ) (ν : PMF ℕ) {F G : ℝ → ℝ}
    (hF : Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * F (1 - qStep p q y) +
        (1 - equilibriumBelief p q) * F (pStep p q y))))
    (hG : Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * G (1 - qStep p q y) +
        (1 - equilibriumBelief p q) * G (pStep p q y)))) :
    stationaryPostDelayExpect p q ν (fun x ↦ F x - G x) =
      stationaryPostDelayExpect p q ν F - stationaryPostDelayExpect p q ν G := by
  rw [stationaryPostDelayExpect_def, stationaryPostDelayExpect_def, stationaryPostDelayExpect_def,
    ← hF.tsum_sub hG]
  congr 1; ext y; ring

/-- Left scalar linearity of `stationaryPostDelayExpect`. -/
theorem stationaryPostDelayExpect_const_mul (p q : ℝ) (ν : PMF ℕ) (c : ℝ) (F : ℝ → ℝ) :
    stationaryPostDelayExpect p q ν (fun x ↦ c * F x) =
      c * stationaryPostDelayExpect p q ν F := by
  rw [stationaryPostDelayExpect_def, stationaryPostDelayExpect_def, ← tsum_mul_left]
  congr 1; ext y; ring

/-- Right scalar linearity of `stationaryPostDelayExpect`. -/
theorem stationaryPostDelayExpect_mul_const (p q : ℝ) (ν : PMF ℕ) (F : ℝ → ℝ) (c : ℝ) :
    stationaryPostDelayExpect p q ν (fun x ↦ F x * c) =
      stationaryPostDelayExpect p q ν F * c := by
  rw [stationaryPostDelayExpect_def, stationaryPostDelayExpect_def, ← tsum_mul_right]
  congr 1; ext y; ring

/-- Monotonicity of `stationaryPostDelayExpect` on $[0, 1]$. -/
theorem stationaryPostDelayExpect_mono {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ)
    {F G : ℝ → ℝ}
    (hF : Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * F (1 - qStep p q y) +
        (1 - equilibriumBelief p q) * F (pStep p q y))))
    (hG : Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * G (1 - qStep p q y) +
        (1 - equilibriumBelief p q) * G (pStep p q y))))
    (hFG : ∀ ω ∈ Set.Icc 0 1, F ω ≤ G ω) :
    stationaryPostDelayExpect p q ν F ≤ stationaryPostDelayExpect p q ν G := by
  rw [stationaryPostDelayExpect_def, stationaryPostDelayExpect_def]
  refine hF.tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hFG _ (reachableBeliefs_subset_Icc h
      (one_sub_qStep_mem_reachableBeliefs p q y))) h.equilibriumBelief_pos.le)
    (mul_le_mul_of_nonneg_left (hFG _ (reachableBeliefs_subset_Icc h
      (pStep_mem_reachableBeliefs p q y))) (sub_nonneg.mpr h.equilibriumBelief_lt_one.le)))
    ENNReal.toReal_nonneg) hG

/-- Expected single-epoch UoI under the zero-wait policy ($Z = 0$) in stationarity. -/
noncomputable def zeroWaitStationaryUoI (p q : ℝ) (ν : PMF ℕ) : ℝ :=
  stationaryPostDelayExpect p q ν (fun ω ↦ epochExpectedUoI p q ν ω 0)

/-- Definitional unfolding of `zeroWaitStationaryUoI`. -/
theorem zeroWaitStationaryUoI_def (p q : ℝ) (ν : PMF ℕ) :
    zeroWaitStationaryUoI p q ν =
      stationaryPostDelayExpect p q ν (fun ω ↦ epochExpectedUoI p q ν ω 0) := by rfl

/-- Long-run average UoI under the zero-wait policy ($Z = 0$) in stationarity. -/
noncomputable def zeroWaitStationaryAvgUoI (p q : ℝ) (ν : PMF ℕ) : ℝ :=
  zeroWaitStationaryUoI p q ν / expectedDelay ν

/-- Definitional unfolding of `zeroWaitStationaryAvgUoI`. -/
theorem zeroWaitStationaryAvgUoI_def (p q : ℝ) (ν : PMF ℕ) :
    zeroWaitStationaryAvgUoI p q ν = zeroWaitStationaryUoI p q ν / expectedDelay ν := by rfl

private theorem summable_zeroWaitStationaryUoI {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    Summable (fun y : ℕ ↦ (ν y).toReal *
      (equilibriumBelief p q * epochExpectedUoI p q ν (1 - qStep p q y) 0 +
        (1 - equilibriumBelief p q) * epochExpectedUoI p q ν (pStep p q y) 0)) := by
  refine summable_pmf_toReal_mul_of_bdd ν (C := expectedDelay ν) fun y ↦ ?_
  have h1 := reachableBeliefs_subset_Icc h (one_sub_qStep_mem_reachableBeliefs p q y)
  have h2 := reachableBeliefs_subset_Icc h (pStep_mem_reachableBeliefs p q y)
  have ha0 := epochExpectedUoI_nonneg h ν h1 0
  have hb0 := epochExpectedUoI_nonneg h ν h2 0
  have ha1 : epochExpectedUoI p q ν (1 - qStep p q y) 0 ≤ expectedDelay ν := by
    simpa using epochExpectedUoI_le_epochExpectedDuration h hν h1 0
  have hb1 : epochExpectedUoI p q ν (pStep p q y) 0 ≤ expectedDelay ν := by
    simpa using epochExpectedUoI_le_epochExpectedDuration h hν h2 0
  rw [abs_of_nonneg (add_nonneg (mul_nonneg h.equilibriumBelief_pos.le ha0)
    (mul_nonneg (sub_nonneg.mpr h.equilibriumBelief_lt_one.le) hb0))]
  nlinarith [h.equilibriumBelief_pos, h.equilibriumBelief_lt_one]

/-- Under `IsValidMarkovSource p q` and `IsValidDelayPMF ν`, the stationary zero-wait epoch UoI
is strictly positive. -/
theorem zeroWaitStationaryUoI_pos {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) : 0 < zeroWaitStationaryUoI p q ν := by
  obtain ⟨y₀, hy₀⟩ := ν.support_nonempty
  have hy₀_pos : 1 ≤ y₀ := hν.one_le_of_mem_support y₀ hy₀
  have hν₀ : 0 < (ν y₀).toReal := pmf_toReal_pos_of_mem_support hy₀
  have hp₀_mem := reachableBeliefs_subset_Icc h (pStep_mem_reachableBeliefs p q y₀)
  have huoi_pos : 0 < epochExpectedUoI p q ν (pStep p q y₀) 0 := by
    rw [epochExpectedUoI_def]
    refine (summable_epochExpectedUoI h hν hp₀_mem 0).tsum_pos
      (fun y ↦ mul_nonneg ENNReal.toReal_nonneg (epochCumEntropy_nonneg h hp₀_mem (0 + y))) y₀ ?_
    refine mul_pos hν₀ ?_
    rw [zero_add, epochCumEntropy_def]
    refine Finset.sum_pos' (fun k _ ↦
      have hk := beliefEvol_mem_Icc h.p_pos h.p_lt_one h.q_pos h.q_lt_one hp₀_mem k
      binaryEntropy_nonneg hk.1 hk.2) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    rw [beliefEvol_zero h.add_ne_zero]
    exact binaryEntropy_pos (pStep_pos h.p_pos h.p_lt_one h.q_pos h.q_lt_one hy₀_pos)
      (pStep_lt_one h.p_pos h.p_lt_one h.q_pos h.q_lt_one hy₀_pos)
  rw [zeroWaitStationaryUoI_def, stationaryPostDelayExpect_def]
  refine (summable_zeroWaitStationaryUoI h hν).tsum_pos (fun y ↦ mul_nonneg ENNReal.toReal_nonneg
    (add_nonneg (mul_nonneg h.equilibriumBelief_pos.le (epochExpectedUoI_nonneg h ν
      (reachableBeliefs_subset_Icc h (one_sub_qStep_mem_reachableBeliefs p q y)) 0))
      (mul_nonneg (sub_nonneg.mpr h.equilibriumBelief_lt_one.le) (epochExpectedUoI_nonneg h ν
        (reachableBeliefs_subset_Icc h (pStep_mem_reachableBeliefs p q y)) 0)))) y₀ ?_
  exact mul_pos hν₀ (add_pos_of_nonneg_of_pos
    (mul_nonneg h.equilibriumBelief_pos.le (epochExpectedUoI_nonneg h ν
      (reachableBeliefs_subset_Icc h (one_sub_qStep_mem_reachableBeliefs p q y₀)) 0))
    (mul_pos (sub_pos.mpr h.equilibriumBelief_lt_one) huoi_pos))

/-- Under `IsValidMarkovSource p q` and `IsValidDelayPMF ν`, the stationary zero-wait long-run
average UoI is strictly positive. -/
theorem zeroWaitStationaryAvgUoI_pos {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) : 0 < zeroWaitStationaryAvgUoI p q ν :=
  div_pos (zeroWaitStationaryUoI_pos h hν) hν.expectedDelay_pos

/-- Strict zero-wait entropy gap: the stationary zero-wait epoch UoI is strictly less than
$H(\omega^*) \mathbb{E}[Y]$. -/
theorem zeroWaitStationaryUoI_lt_equilibriumEntropy_mul {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) :
    zeroWaitStationaryUoI p q ν < binaryEntropy (equilibriumBelief p q) * expectedDelay ν := by
  obtain ⟨y₀, hy₀⟩ := ν.support_nonempty
  have hinner : ∀ y₁ : ℕ, 1 ≤ y₁ →
      equilibriumBelief p q * epochExpectedUoI p q ν (1 - qStep p q y₁) 0 +
          (1 - equilibriumBelief p q) * epochExpectedUoI p q ν (pStep p q y₁) 0 <
        binaryEntropy (equilibriumBelief p q) * expectedDelay ν := fun y₁ hy₁ ↦ by
    have h1 := reachableBeliefs_subset_Icc h (one_sub_qStep_mem_reachableBeliefs p q y₁)
    have h2 := reachableBeliefs_subset_Icc h (pStep_mem_reachableBeliefs p q y₁)
    have hs1 := (summable_epochExpectedUoI h hν h1 0).mul_left (equilibriumBelief p q)
    have hs2 := (summable_epochExpectedUoI h hν h2 0).mul_left (1 - equilibriumBelief p q)
    have hterm : ∀ y₂ : ℕ,
        equilibriumBelief p q * ((ν y₂).toReal * epochCumEntropy p q (1 - qStep p q y₁) (0 + y₂)) +
          (1 - equilibriumBelief p q) *
            ((ν y₂).toReal * epochCumEntropy p q (pStep p q y₁) (0 + y₂)) =
        (ν y₂).toReal * ∑ k ∈ Finset.range y₂,
          (equilibriumBelief p q * binaryEntropy (1 - qStep p q (y₁ + k)) +
            (1 - equilibriumBelief p q) * binaryEntropy (pStep p q (y₁ + k))) := fun y₂ ↦ by
      simp only [zero_add, epochCumEntropy_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [beliefEvol_one_sub_qStep h.add_ne_zero k y₁, beliefEvol_pStep h.add_ne_zero k y₁]; ring
    rw [epochExpectedUoI_def, epochExpectedUoI_def, ← tsum_mul_left, ← tsum_mul_left,
      ← hs1.tsum_add hs2, expectedDelay_def, ← tsum_mul_left]
    have hsum_lhs : Summable (fun y₂ : ℕ ↦ (ν y₂).toReal * ∑ k ∈ Finset.range y₂,
        (equilibriumBelief p q * binaryEntropy (1 - qStep p q (y₁ + k)) +
          (1 - equilibriumBelief p q) * binaryEntropy (pStep p q (y₁ + k)))) := by
      convert hs1.add hs2 using 1
      ext y₂; exact (hterm y₂).symm
    have hsum_rhs : Summable (fun y₂ : ℕ ↦
        (ν y₂).toReal * ((y₂ : ℝ) * binaryEntropy (equilibriumBelief p q))) := by
      convert hν.summable_expectedDelay.mul_left (binaryEntropy (equilibriumBelief p q)) using 1
      ext y₂; ring
    have heqL : (∑' y₂ : ℕ, (equilibriumBelief p q * ((ν y₂).toReal *
          epochCumEntropy p q (1 - qStep p q y₁) (0 + y₂)) +
        (1 - equilibriumBelief p q) * ((ν y₂).toReal *
          epochCumEntropy p q (pStep p q y₁) (0 + y₂)))) =
        ∑' y₂ : ℕ, (ν y₂).toReal * ∑ k ∈ Finset.range y₂,
          (equilibriumBelief p q * binaryEntropy (1 - qStep p q (y₁ + k)) +
            (1 - equilibriumBelief p q) * binaryEntropy (pStep p q (y₁ + k))) := by
      congr 1; exact funext hterm
    have heqR : (∑' y₂ : ℕ, binaryEntropy (equilibriumBelief p q) * ((ν y₂).toReal * (y₂ : ℝ))) =
        ∑' y₂ : ℕ, (ν y₂).toReal * ((y₂ : ℝ) * binaryEntropy (equilibriumBelief p q)) := by
      congr 1; ext y₂; ring
    rw [heqL, heqR]
    refine hsum_lhs.tsum_lt_tsum (i := y₀) (fun y₂ ↦ mul_le_mul_of_nonneg_left ?_
      ENNReal.toReal_nonneg)
      (mul_lt_mul_of_pos_left ?_ (pmf_toReal_pos_of_mem_support hy₀)) hsum_rhs
    · calc ∑ k ∈ Finset.range y₂, _
          ≤ ∑ _k ∈ Finset.range y₂, binaryEntropy (equilibriumBelief p q) :=
            Finset.sum_le_sum fun k _ ↦ (stationary_entropy_lt_equilibrium h (by omega)).le
        _ = (y₂ : ℝ) * binaryEntropy (equilibriumBelief p q) := by simp
    · have hy₀_ne : (Finset.range y₀).Nonempty :=
        ⟨0, Finset.mem_range.mpr (by have := hν.one_le_of_mem_support y₀ hy₀; omega)⟩
      calc ∑ k ∈ Finset.range y₀, _
          < ∑ _k ∈ Finset.range y₀, binaryEntropy (equilibriumBelief p q) :=
            Finset.sum_lt_sum_of_nonempty hy₀_ne fun k _ ↦
              stationary_entropy_lt_equilibrium h (by omega)
        _ = (y₀ : ℝ) * binaryEntropy (equilibriumBelief p q) := by simp
  rw [zeroWaitStationaryUoI_def, stationaryPostDelayExpect_def,
    show binaryEntropy (equilibriumBelief p q) * expectedDelay ν =
      ∑' y₁ : ℕ, (ν y₁).toReal * (binaryEntropy (equilibriumBelief p q) * expectedDelay ν) by
        rw [tsum_mul_right, hν.tsum_toReal_eq_one, one_mul]]
  refine (summable_zeroWaitStationaryUoI h hν).tsum_lt_tsum (i := y₀) (fun y₁ ↦ ?_)
    (mul_lt_mul_of_pos_left (hinner y₀ (hν.one_le_of_mem_support y₀ hy₀))
      (pmf_toReal_pos_of_mem_support hy₀)) (hν.summable_toReal.mul_right _)
  by_cases hy₁ : y₁ ∈ ν.support
  · exact mul_le_mul_of_nonneg_left
      (hinner y₁ (hν.one_le_of_mem_support y₁ hy₁)).le ENNReal.toReal_nonneg
  · simp [pmf_toReal_eq_zero_of_notMem_support hy₁]

/-- Strict zero-wait average UoI gap: `zeroWaitStationaryAvgUoI p q ν < H(ω*)`. -/
theorem zeroWaitStationaryAvgUoI_lt_equilibriumEntropy {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) :
    zeroWaitStationaryAvgUoI p q ν < binaryEntropy (equilibriumBelief p q) :=
  (div_lt_iff₀ hν.expectedDelay_pos).mpr (zeroWaitStationaryUoI_lt_equilibriumEntropy_mul h hν)

/-! ### 2. True vs. Paper Relative Future Value and Bellman Predicates -/

/-- Expected post-delay value $\mathbb{E}[V(\mathrm{beliefAtAge}\;s\;Y)]$ given sampled state
$s \in \mathrm{Fin}\;2$. -/
noncomputable def expectedPostDelayVal (p q : ℝ) (ν : PMF ℕ) (V : ℝ → ℝ) (s : Fin 2) : ℝ :=
  ∑' y : ℕ, (ν y).toReal * V (beliefAtAge p q s y)

/-- Definitional unfolding of `expectedPostDelayVal`. -/
theorem expectedPostDelayVal_def (p q : ℝ) (ν : PMF ℕ) (V : ℝ → ℝ) (s : Fin 2) :
    expectedPostDelayVal p q ν V s = ∑' y : ℕ, (ν y).toReal * V (beliefAtAge p q s y) := by rfl

/-- State-$0$ specialization of `expectedPostDelayVal`. -/
theorem expectedPostDelayVal_zero (p q : ℝ) (ν : PMF ℕ) (V : ℝ → ℝ) :
    expectedPostDelayVal p q ν V 0 = ∑' y : ℕ, (ν y).toReal * V (pStep p q y) := by
  simp [expectedPostDelayVal_def]

/-- State-$1$ specialization of `expectedPostDelayVal`. -/
theorem expectedPostDelayVal_one (p q : ℝ) (ν : PMF ℕ) (V : ℝ → ℝ) :
    expectedPostDelayVal p q ν V 1 = ∑' y : ℕ, (ν y).toReal * V (1 - qStep p q y) := by
  simp [expectedPostDelayVal_def]

/-- Summability of `expectedPostDelayVal` for any uniformly bounded value function $V$. -/
theorem summable_expectedPostDelayVal (p q : ℝ) (ν : PMF ℕ) {V : ℝ → ℝ}
    (hV : ∃ M, ∀ x, |V x| ≤ M) (s : Fin 2) :
    Summable (fun y : ℕ ↦ (ν y).toReal * V (beliefAtAge p q s y)) := by
  obtain ⟨M, hM⟩ := hV; exact summable_pmf_toReal_mul_of_bdd ν (C := M) fun y ↦ hM _

/-- The expected post-delay value of a constant function equals that constant. -/
@[simp]
theorem expectedPostDelayVal_const (p q : ℝ) (ν : PMF ℕ) (c : ℝ) (s : Fin 2) :
    expectedPostDelayVal p q ν (fun _ ↦ c) s = c := by
  rw [expectedPostDelayVal_def, tsum_mul_right, tsum_pmf_toReal_eq_one ν, one_mul]

/-- True SMDP expected relative future value using the sampling-instant state probability
$\tau^Z(\omega) = \mathrm{P}[S(G_{i+1}) = 1 \mid \Omega(R_i) = \omega]$. -/
noncomputable def expectedRelFutureVal (p q : ℝ) (ν : PMF ℕ) (V : ℝ → ℝ) (ω : ℝ) (Z : ℕ) : ℝ :=
  ∑' y : ℕ, (ν y).toReal *
    (beliefEvol p q Z ω * V (1 - qStep p q y) + (1 - beliefEvol p q Z ω) * V (pStep p q y))

/-- Definitional unfolding of `expectedRelFutureVal`. -/
theorem expectedRelFutureVal_def (p q : ℝ) (ν : PMF ℕ) (V : ℝ → ℝ) (ω : ℝ) (Z : ℕ) :
    expectedRelFutureVal p q ν V ω Z =
      ∑' y : ℕ, (ν y).toReal *
        (beliefEvol p q Z ω * V (1 - qStep p q y) +
          (1 - beliefEvol p q Z ω) * V (pStep p q y)) := by rfl

/-- Summability of `expectedRelFutureVal` for bounded $V$. -/
theorem summable_expectedRelFutureVal {p q : ℝ} (ν : PMF ℕ) {V : ℝ → ℝ}
    (hV : ∃ M, ∀ x, |V x| ≤ M) (ω : ℝ) (Z : ℕ) :
    Summable (fun y : ℕ ↦ (ν y).toReal *
      (beliefEvol p q Z ω * V (1 - qStep p q y) +
        (1 - beliefEvol p q Z ω) * V (pStep p q y))) := by
  have hs0 : Summable (fun y : ℕ ↦ (ν y).toReal * V (pStep p q y)) := by
    simpa [beliefAtAge_zero] using summable_expectedPostDelayVal p q ν hV 0
  have hs1 : Summable (fun y : ℕ ↦ (ν y).toReal * V (1 - qStep p q y)) := by
    simpa [beliefAtAge_one] using summable_expectedPostDelayVal p q ν hV 1
  convert (hs1.mul_left (beliefEvol p q Z ω)).add (hs0.mul_left (1 - beliefEvol p q Z ω)) using 1
  ext y; ring

/-- Key factorization of `expectedRelFutureVal` as a convex combination of `expectedPostDelayVal`.
-/
theorem expectedRelFutureVal_eq_convex_comb {p q : ℝ} (ν : PMF ℕ) {V : ℝ → ℝ}
    (hV : ∃ M, ∀ x, |V x| ≤ M) (ω : ℝ) (Z : ℕ) :
    expectedRelFutureVal p q ν V ω Z =
      beliefEvol p q Z ω * expectedPostDelayVal p q ν V 1 +
        (1 - beliefEvol p q Z ω) * expectedPostDelayVal p q ν V 0 := by
  have hs0 : Summable (fun y : ℕ ↦ (ν y).toReal * V (pStep p q y)) := by
    simpa [beliefAtAge_zero] using summable_expectedPostDelayVal p q ν hV 0
  have hs1 : Summable (fun y : ℕ ↦ (ν y).toReal * V (1 - qStep p q y)) := by
    simpa [beliefAtAge_one] using summable_expectedPostDelayVal p q ν hV 1
  rw [expectedRelFutureVal_def, expectedPostDelayVal_one, expectedPostDelayVal_zero,
    ← tsum_mul_left, ← tsum_mul_left,
    ← (hs1.mul_left (beliefEvol p q Z ω)).tsum_add (hs0.mul_left (1 - beliefEvol p q Z ω))]
  congr 1; ext y; ring

/-- Relative value function anchored at $\omega_0$:
$\widetilde{V}(\omega) = V(\omega) - V(\omega_0)$. -/
def anchoredValue (V : ℝ → ℝ) (ω₀ ω : ℝ) : ℝ := V ω - V ω₀

/-- Definitional unfolding of `anchoredValue`. -/
theorem anchoredValue_def (V : ℝ → ℝ) (ω₀ ω : ℝ) :
    anchoredValue V ω₀ ω = V ω - V ω₀ := by rfl

/-- An anchored value function vanishes at its anchor point. -/
@[simp]
theorem anchoredValue_self (V : ℝ → ℝ) (ω₀ : ℝ) : anchoredValue V ω₀ ω₀ = 0 := by
  simp [anchoredValue_def]

/-- Shifting a bounded value function $V$ by $c$ shifts `expectedRelFutureVal` by $c$. -/
theorem expectedRelFutureVal_add_const {p q : ℝ} (ν : PMF ℕ) {V : ℝ → ℝ}
    (hV : ∃ M, ∀ x, |V x| ≤ M) (c ω : ℝ) (Z : ℕ) :
    expectedRelFutureVal p q ν (fun x ↦ V x + c) ω Z =
      expectedRelFutureVal p q ν V ω Z + c := by
  have hfun : (fun y : ℕ ↦ (ν y).toReal *
      (beliefEvol p q Z ω * (V (1 - qStep p q y) + c) +
        (1 - beliefEvol p q Z ω) * (V (pStep p q y) + c))) =
      fun y : ℕ ↦ (ν y).toReal * (beliefEvol p q Z ω * V (1 - qStep p q y) +
        (1 - beliefEvol p q Z ω) * V (pStep p q y)) + (ν y).toReal * c := by ext y; ring
  rw [expectedRelFutureVal_def, expectedRelFutureVal_def, hfun,
    (summable_expectedRelFutureVal ν hV ω Z).tsum_add ((summable_pmf_toReal ν).mul_right c),
    tsum_mul_right, tsum_pmf_toReal_eq_one ν, one_mul]

/-- Anchoring a bounded $V$ at $\omega_0$ shifts `expectedRelFutureVal` by $-V(\omega_0)$. -/
theorem expectedRelFutureVal_anchoredValue {p q : ℝ} (ν : PMF ℕ) {V : ℝ → ℝ}
    (hV : ∃ M, ∀ x, |V x| ≤ M) (ω₀ ω : ℝ) (Z : ℕ) :
    expectedRelFutureVal p q ν (anchoredValue V ω₀) ω Z =
      expectedRelFutureVal p q ν V ω Z - V ω₀ := by
  have hfun : anchoredValue V ω₀ = fun x ↦ V x + (-V ω₀) := by
    ext x; simp [anchoredValue_def, sub_eq_add_neg]
  rw [hfun, expectedRelFutureVal_add_const ν hV (-V ω₀) ω Z, sub_eq_add_neg]

/-- Literal-paper expected relative future value using $\tau^{Z + Y}(\omega)$ instead of
$\tau^Z(\omega)$. -/
noncomputable def paperExpectedRelFutureVal (p q : ℝ) (ν : PMF ℕ) (V : ℝ → ℝ) (ω : ℝ) (Z : ℕ) :
    ℝ :=
  ∑' y : ℕ, (ν y).toReal *
    (beliefEvol p q (Z + y) ω * V (1 - qStep p q y) +
      (1 - beliefEvol p q (Z + y) ω) * V (pStep p q y))

/-- Definitional unfolding of `paperExpectedRelFutureVal`. -/
theorem paperExpectedRelFutureVal_def (p q : ℝ) (ν : PMF ℕ) (V : ℝ → ℝ) (ω : ℝ) (Z : ℕ) :
    paperExpectedRelFutureVal p q ν V ω Z =
      ∑' y : ℕ, (ν y).toReal *
        (beliefEvol p q (Z + y) ω * V (1 - qStep p q y) +
          (1 - beliefEvol p q (Z + y) ω) * V (pStep p q y)) := by rfl

/-- Repaired Bellman action objective $c(\omega, Z, \beta) + r(\omega, Z, V)$. -/
noncomputable def bellmanActionObj (p q : ℝ) (ν : PMF ℕ) (V : ℝ → ℝ) (ω β : ℝ) (Z : ℕ) : ℝ :=
  stageCost p q ν ω Z β + expectedRelFutureVal p q ν V ω Z

/-- Definitional unfolding of `bellmanActionObj`. -/
theorem bellmanActionObj_def (p q : ℝ) (ν : PMF ℕ) (V : ℝ → ℝ) (ω β : ℝ) (Z : ℕ) :
    bellmanActionObj p q ν V ω β Z =
      stageCost p q ν ω Z β + expectedRelFutureVal p q ν V ω Z := by rfl

/-- Anchoring a bounded $V$ at $\omega_0$ shifts `bellmanActionObj` by $-V(\omega_0)$. -/
theorem bellmanActionObj_anchoredValue {p q : ℝ} (ν : PMF ℕ) {V : ℝ → ℝ}
    (hV : ∃ M, ∀ x, |V x| ≤ M) (ω₀ ω β : ℝ) (Z : ℕ) :
    bellmanActionObj p q ν (anchoredValue V ω₀) ω β Z =
      bellmanActionObj p q ν V ω β Z - V ω₀ := by
  rw [bellmanActionObj_def, bellmanActionObj_def, expectedRelFutureVal_anchoredValue ν hV ω₀ ω Z]
  ring

/-- Literal-paper Bellman action objective using `paperExpectedRelFutureVal`. -/
noncomputable def paperBellmanActionObj (p q : ℝ) (ν : PMF ℕ) (V : ℝ → ℝ) (ω β : ℝ) (Z : ℕ) : ℝ :=
  stageCost p q ν ω Z β + paperExpectedRelFutureVal p q ν V ω Z

/-- Definitional unfolding of `paperBellmanActionObj`. -/
theorem paperBellmanActionObj_def (p q : ℝ) (ν : PMF ℕ) (V : ℝ → ℝ) (ω β : ℝ) (Z : ℕ) :
    paperBellmanActionObj p q ν V ω β Z =
      stageCost p q ν ω Z β + paperExpectedRelFutureVal p q ν V ω Z := by rfl

/-- Unanchored average-cost MDP Bellman optimality equation on `reachableBeliefs p q`. -/
def SatisfiesUnanchoredMDPBellman (p q : ℝ) (ν : PMF ℕ) (β gVal : ℝ) (V : ℝ → ℝ) : Prop :=
  ∀ ω ∈ reachableBeliefs p q, IsGLB (Set.range (bellmanActionObj p q ν V ω β)) (gVal + V ω)

/-- Definitional characterization of `SatisfiesUnanchoredMDPBellman`. -/
theorem satisfiesUnanchoredMDPBellman_iff (p q : ℝ) (ν : PMF ℕ) (β gVal : ℝ) (V : ℝ → ℝ) :
    SatisfiesUnanchoredMDPBellman p q ν β gVal V ↔
      ∀ ω ∈ reachableBeliefs p q,
        IsGLB (Set.range (bellmanActionObj p q ν V ω β)) (gVal + V ω) := by rfl

/-- Anchored Relative Value Iteration (RVI) Bellman system anchored at $\omega = p$. -/
structure SatisfiesAnchoredRVI (p q : ℝ) (ν : PMF ℕ) (β gVal : ℝ) (Vtilde : ℝ → ℝ) : Prop where
  /-- Bellman optimality equation at every reachable belief state. -/
  bellman_glb : ∀ ω ∈ reachableBeliefs p q,
    IsGLB (Set.range (bellmanActionObj p q ν Vtilde ω β)) (gVal + Vtilde ω)
  /-- Gain anchoring equation at the reference belief state $\omega = p$. -/
  anchor_glb : IsGLB (Set.range (bellmanActionObj p q ν Vtilde p β)) gVal

/-- Repaired SMDP optimality equation at optimal average UoI $\bar{p}_{\mathrm{opt}}$. -/
def SatisfiesSMDPBellman (p q : ℝ) (ν : PMF ℕ) (pOpt : ℝ) (Vstar : ℝ → ℝ) : Prop :=
  ∀ ω ∈ reachableBeliefs p q, IsGLB (Set.range (bellmanActionObj p q ν Vstar ω pOpt)) (Vstar ω)

/-- Definitional characterization of `SatisfiesSMDPBellman`. -/
theorem satisfiesSMDPBellman_iff (p q : ℝ) (ν : PMF ℕ) (pOpt : ℝ) (Vstar : ℝ → ℝ) :
    SatisfiesSMDPBellman p q ν pOpt Vstar ↔
      ∀ ω ∈ reachableBeliefs p q,
        IsGLB (Set.range (bellmanActionObj p q ν Vstar ω pOpt)) (Vstar ω) := by rfl

/-- Literal-paper SMDP optimality equation using `paperBellmanActionObj`. -/
def SatisfiesPaperSMDPBellman (p q : ℝ) (ν : PMF ℕ) (pOpt : ℝ) (Vstar : ℝ → ℝ) : Prop :=
  ∀ ω ∈ reachableBeliefs p q,
    IsGLB (Set.range (paperBellmanActionObj p q ν Vstar ω pOpt)) (Vstar ω)

/-- Definitional characterization of `SatisfiesPaperSMDPBellman`. -/
theorem satisfiesPaperSMDPBellman_iff (p q : ℝ) (ν : PMF ℕ) (pOpt : ℝ) (Vstar : ℝ → ℝ) :
    SatisfiesPaperSMDPBellman p q ν pOpt Vstar ↔
      ∀ ω ∈ reachableBeliefs p q,
        IsGLB (Set.range (paperBellmanActionObj p q ν Vstar ω pOpt)) (Vstar ω) := by rfl

/-- Any anchored RVI solution vanishes at the anchor state $\omega = p$. -/
theorem SatisfiesAnchoredRVI.vtilde_anchor_eq_zero {p q : ℝ} (hpq : p + q ≠ 0) {ν : PMF ℕ}
    {β gVal : ℝ} {Vtilde : ℝ → ℝ} (hRVI : SatisfiesAnchoredRVI p q ν β gVal Vtilde) :
    Vtilde p = 0 := by
  have heq := (hRVI.bellman_glb p (p_mem_reachableBeliefs hpq)).unique hRVI.anchor_glb
  linarith

private theorem isGLB_range_sub_const {f : ℕ → ℝ} {a c : ℝ} (hf : IsGLB (Set.range f) a) :
    IsGLB (Set.range (fun n ↦ f n - c)) (a - c) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩; linarith [hf.1 ⟨n, rfl⟩]
  · intro b hb
    have hb' : b + c ∈ lowerBounds (Set.range f) := by
      rintro _ ⟨n, rfl⟩; linarith [hb ⟨n, rfl⟩]
    linarith [hf.2 hb']

/-- Anchoring a bounded unanchored MDP Bellman solution at $\omega = p$ yields an anchored RVI
solution with the same gain $g$. -/
theorem satisfiesAnchoredRVI_of_satisfiesUnanchoredMDPBellman {p q : ℝ} (hpq : p + q ≠ 0)
    {ν : PMF ℕ} {β gVal : ℝ} {V : ℝ → ℝ} (hV : ∃ M, ∀ x, |V x| ≤ M)
    (hB : SatisfiesUnanchoredMDPBellman p q ν β gVal V) :
    SatisfiesAnchoredRVI p q ν β gVal (anchoredValue V p) where
  bellman_glb ω hω := by
    have hfun : bellmanActionObj p q ν (anchoredValue V p) ω β =
        fun Z ↦ bellmanActionObj p q ν V ω β Z - V p := by
      ext Z; exact bellmanActionObj_anchoredValue ν hV p ω β Z
    have hval : gVal + anchoredValue V p ω = (gVal + V ω) - V p := by
      simp [anchoredValue_def]; ring
    rw [hfun, hval]; exact isGLB_range_sub_const (hB ω hω)
  anchor_glb := by
    have hfun : bellmanActionObj p q ν (anchoredValue V p) p β =
        fun Z ↦ bellmanActionObj p q ν V p β Z - V p := by
      ext Z; exact bellmanActionObj_anchoredValue ν hV p p β Z
    rw [hfun, show gVal = (gVal + V p) - V p by ring]
    exact isGLB_range_sub_const (hB p (p_mem_reachableBeliefs hpq))

/-- Every anchored RVI solution satisfies the unanchored MDP Bellman equation. -/
theorem satisfiesUnanchoredMDPBellman_of_satisfiesAnchoredRVI {p q : ℝ} {ν : PMF ℕ}
    {β gVal : ℝ} {Vtilde : ℝ → ℝ} (hRVI : SatisfiesAnchoredRVI p q ν β gVal Vtilde) :
    SatisfiesUnanchoredMDPBellman p q ν β gVal Vtilde := hRVI.bellman_glb

/-- Equivalence between the anchored SMDP Bellman equation and the zero-gain anchored RVI system.
-/
theorem theorem1_smdp_iff_anchoredRVI {p q : ℝ} (hpq : p + q ≠ 0) (ν : PMF ℕ) (pOpt : ℝ)
    (Vstar : ℝ → ℝ) :
    (SatisfiesSMDPBellman p q ν pOpt Vstar ∧ Vstar p = 0) ↔
      SatisfiesAnchoredRVI p q ν pOpt 0 Vstar := by
  constructor
  · rintro ⟨hSMDP, h0⟩
    exact ⟨fun ω hω ↦ by simpa using hSMDP ω hω,
      by simpa [h0] using hSMDP p (p_mem_reachableBeliefs hpq)⟩
  · intro hRVI
    exact ⟨fun ω hω ↦ by simpa using hRVI.bellman_glb ω hω, hRVI.vtilde_anchor_eq_zero hpq⟩

end Papers.arxiv_2405_02924
