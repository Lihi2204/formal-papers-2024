module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Cicolani, Elisa Continelli, Cristina
   Pignotti, "First and second-order Cucker-Smale models with non-universal interaction, time
   delay and communication failures", arXiv:2407.06647, https://arxiv.org/abs/2407.06647, DOI:
   https://doi.org/10.1007/s10884-025-10452-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06647.FirstOrderBounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First-Order Hegselmann–Krause Exponential Consensus

Directional contraction, exponential decay of period diameters, asymptotic consensus convergence,
and a concrete non-universal delayed persistent-excitation witness for Carathéodory solutions of
the first-order Hegselmann–Krause alignment system.

## Main declarations

- **Consensus predicate**: `CuckerSmaleNonUniversal.foConvergesToConsensus`,
  `CuckerSmaleNonUniversal.foConvergesToConsensus_iff`.
- **Shrinkage constant and rate**: `CuckerSmaleNonUniversal.foShrinkage`,
  `CuckerSmaleNonUniversal.foShrinkage_eq_formula`, `CuckerSmaleNonUniversal.foShrinkage_mem_Ioo`,
  `CuckerSmaleNonUniversal.foDecayRate`, `CuckerSmaleNonUniversal.foDecayRate_pos`.
- **Stepwise contraction and diameter decay**:
  `CuckerSmaleNonUniversal.fo_inner_contraction_step`,
  `CuckerSmaleNonUniversal.fo_inner_contraction_zero`,
  `CuckerSmaleNonUniversal.fo_inner_osc_contraction`,
  `CuckerSmaleNonUniversal.foPeriodDiam_succ_le_shrink`,
  `CuckerSmaleNonUniversal.foPeriodDiam_le_pow`,
  `CuckerSmaleNonUniversal.foPeriodDiam_le_exp`.
- **Main exponential consensus theorem and witness**:
  `CuckerSmaleNonUniversal.fo_exponential_consensus_explicit`,
  `CuckerSmaleNonUniversal.fo_exponential_consensus`,
  `CuckerSmaleNonUniversal.foConvergesToConsensus_of_solution`,
  `CuckerSmaleNonUniversal.fo_cycleFinThree_consensus_witness`.

## Source correspondence

- C. Cicolani, E. Continelli, C. Pignotti, *First and second-order Cucker-Smale models with
  non-universal interaction, time delay and communication failures* (2024), Section 2 and
  Subsection 2.2: Definition `\ref{consensus}`, Proposition `\ref{lemma 3onoff}` (`\eqref{Bonoff}`,
  `\eqref{Gammaonoff}`), Proposition `\ref{lemma3'onoff}` (`\eqref{B'onoff}`), `\eqref{D_nonoff}`,
  `\eqref{deconoff}`, `\eqref{decayonoff}`, `\eqref{decayonoffriscritta}`, and
  Theorem `\ref{consgenonoff}` (`\eqref{expconsonoff}`).

## Formalization Notes

In the proof of Proposition `\ref{lemma 3onoff}`, the manuscript writes
`\tilde{M}_0^v = \langle x_R(\gamma(T+\tau)-\tau), v \rangle` (Definition `\ref{quantonoff}`
defines `\tilde{M}_0^v` at `t = 0`) and `\eqref{Rinequalityonoff}` writes
`m_0^v (1 + e^{-K(\gamma(T+\tau)+\tau)}(\tilde{M}_0^v - m_0^v))` instead of
`m_0^v + e^{-K(\gamma(T+\tau)+\tau)}(\tilde{M}_0^v - m_0^v)`. All theorems in this module hold
with standard axioms under the exact paper hypotheses.
-/

@[expose] public section

namespace CuckerSmaleNonUniversal

open Filter MeasureTheory Set
open scoped InnerProductSpace

/-! ### Consensus definition -/

section ConsensusDef

/-- Convergence to consensus for a first-order trajectory `x`: the instantaneous diameter
`agentDiameter x t` tends to `0` as `t → ∞`. -/
def foConvergesToConsensus {V : Type*} {d : ℕ}
    (x : V → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  Filter.Tendsto (agentDiameter x) Filter.atTop (nhds 0)

/-- Definitional unfolding of `foConvergesToConsensus`. -/
lemma foConvergesToConsensus_def {V : Type*} {d : ℕ}
    (x : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    foConvergesToConsensus x = Filter.Tendsto (agentDiameter x) Filter.atTop (nhds 0) := rfl

@[simp, grind =]
theorem foConvergesToConsensus_iff {V : Type*} {d : ℕ}
    {x : V → ℝ → EuclideanSpace ℝ (Fin d)} :
    foConvergesToConsensus x ↔ Filter.Tendsto (agentDiameter x) Filter.atTop (nhds 0) := .rfl

end ConsensusDef

/-! ### Shrinkage constant -/

section ShrinkageConstant

variable {V : Type*} {d : ℕ} [Fintype V]

/-- One-step directional contraction constant `Γ` along paths of length at most `D.diam`. -/
noncomputable def foShrinkage (D : Digraph V)
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (T τMax αTilde : ℝ) : ℝ :=
  stepShrinkage (Fintype.card V) (influenceSup ψ) (foInitInfluenceMin ψ x τMax)
    T τMax αTilde D.diam D.diam

/-- Definitional unfolding of `foShrinkage`. -/
lemma foShrinkage_def (D : Digraph V)
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (T τMax αTilde : ℝ) :
    foShrinkage D ψ x T τMax αTilde =
      stepShrinkage (Fintype.card V) (influenceSup ψ) (foInitInfluenceMin ψ x τMax)
        T τMax αTilde D.diam D.diam := rfl

/-- Explicit closed-form expression for the one-step shrinkage constant `foShrinkage`. -/
theorem foShrinkage_eq_formula (D : Digraph V)
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (T τMax αTilde : ℝ) :
    foShrinkage D ψ x T τMax αTilde =
      Real.exp (-influenceSup ψ *
          ((1 / 2 * ((D.diam : ℝ) ^ 2 + 3 * (D.diam : ℝ))) * (T + τMax) + τMax)) *
        (foInitInfluenceMin ψ x τMax * αTilde / ((Fintype.card V : ℝ) - 1)) ^ D.diam := by
  rw [foShrinkage_def, stepShrinkage_def]
  congr 3
  ring

/-- Under persistence excitation on a strongly connected digraph with at least two agents,
positive bounded continuous influence `ψ`, and positive maximum delay `τMax`, the shrinkage
constant `foShrinkage` lies strictly in `(0, 1)`. -/
theorem foShrinkage_mem_Ioo {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (x : V → ℝ → EuclideanSpace ℝ (Fin d)) {T τMax αTilde : ℝ}
    (hN : 2 ≤ Fintype.card V) (hD : D.IsStronglyConnected) (hτMax : 0 < τMax)
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ p, 0 < ψ p) (hψ_bdd : BddAbove (Set.range ψ))
    (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1) :
    foShrinkage D ψ x T τMax αTilde ∈ Set.Ioo 0 1 := by
  have hc₀_pos : 0 < foInitInfluenceMin ψ x τMax :=
    foInitInfluenceMin_pos hψ_cont hψ_pos x τMax
  have hc₀_le : foInitInfluenceMin ψ x τMax ≤ influenceSup ψ := by
    rw [foInitInfluenceMin_def]
    exact influenceMinOnBall_le_influenceSup hψ_cont (foInitNormBound_nonneg x τMax) hψ_bdd
  have hdiam : 1 ≤ D.diam := one_le_diam_of_stronglyConnected hN hD
  have hαT : αTilde ≤ T := hPE.le_duration hN hD hα_meas hα_bdd
  rw [foShrinkage_def]
  exact stepShrinkage_gamma_mem_Ioo hN hdiam hc₀_pos hc₀_le hPE.2.1 hαT hτMax

end ShrinkageConstant

/-! ### Step-wise directional contraction, diameter decay, and consensus -/

section ConsensusTheorems

variable {V : Type*} {d : ℕ} [Fintype V]

/-- Step-wise directional inner-product contraction across consecutive period intervals `Iₙ` and
`I_{n+1}` for solutions of the first-order Hegselmann–Krause model. -/
theorem fo_inner_contraction_step {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {τ : V → V → ℝ → ℝ}
    {T τMax αTilde : ℝ} {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hτMax : 0 < τMax) (hψ_cont : Continuous ψ) (hψ_pos : ∀ p, 0 < ψ p)
    (hψ_bdd : BddAbove (Set.range ψ)) (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hsol : IsFirstOrderSolution D α ψ τ τMax x₀ x) :
    ∀ v : EuclideanSpace ℝ (Fin d), ∀ n : ℕ, ∀ t ∈ periodInterval D T τMax (n + 1), ∀ i : V,
      foInnerMin D x v T τMax n +
          foShrinkage D ψ x T τMax αTilde *
            (foInnerMaxAt D x v T τMax n - foInnerMin D x v T τMax n) ≤
        ⟪x i t, v⟫_ℝ ∧
        ⟪x i t, v⟫_ℝ ≤ foInnerMax D x v T τMax n -
          foShrinkage D ψ x T τMax αTilde *
            (foInnerMax D x v T τMax n - foInnerMinAt D x v T τMax n) := by
  obtain ⟨hx_cont, hx_ac, _, hx_ode⟩ := isFirstOrderSolution_iff.mp hsol
  have hc₀_pos : 0 < foInitInfluenceMin ψ x τMax :=
    foInitInfluenceMin_pos hψ_cont hψ_pos x τMax
  have hc₀_le : foInitInfluenceMin ψ x τMax ≤ influenceSup ψ := by
    rw [foInitInfluenceMin_def]
    exact influenceMinOnBall_le_influenceSup hψ_cont (foInitNormBound_nonneg x τMax) hψ_bdd
  have hψ_nn : ∀ p, 0 ≤ ψ p := fun p ↦ (hψ_pos p).le
  have hL_nn : 0 ≤ timePeriod D T τMax :=
    hτMax.le.trans (τMax_le_timePeriod D hPE.1.le hτMax.le)
  intro v n t ht i
  let t₀ : ℝ := (n : ℝ) * timePeriod D T τMax
  have ht₀ : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg n) hL_nn
  have hy_cont : ∀ j : V, ContinuousOn (x j) (Set.Ici (t₀ - τMax)) :=
    fun j ↦ (hx_cont j).mono (Set.Ici_subset_Ici.mpr (by linarith))
  have hy_ac : ∀ j : V, ∀ b : ℝ, t₀ ≤ b → AbsolutelyContinuousOnInterval (x j) t₀ b :=
    fun j b htb ↦ (hx_ac j b (ht₀.trans htb)).mono (by
      rw [Set.uIcc_of_le htb, Set.uIcc_of_le (ht₀.trans htb)]
      exact Set.Icc_subset_Icc_left ht₀)
  have hy_ode : ∀ j : V, ∀ᵐ s, t₀ < s →
      HasDerivAt (x j) (alignmentRHS D α (commRateFO ψ τ x) τ x j s) s := by
    intro j
    filter_upwards [hx_ode j] with s hs hlt
    rw [← hegselmannKrauseRHS_def]
    exact hs (ht₀.trans_lt hlt)
  have hc_win : ∀ a b : V, ∀ s ∈ Set.Icc t₀ (t₀ + timePeriod D T τMax),
      foInitInfluenceMin ψ x τMax / ((Fintype.card V : ℝ) - 1) ≤ commRateFO ψ τ x a b s ∧
        commRateFO ψ τ x a b s ≤ influenceSup ψ / ((Fintype.card V : ℝ) - 1) :=
    fun a b s hs ↦ ⟨le_commRateFO hN (foInitInfluenceMin_le_psi hN hτMax.le hα_bdd hτ hψ_cont
      hψ_nn hψ_bdd hsol (ht₀.trans hs.1)),
      commRateFO_le hN (le_influenceSup hψ_bdd) τ x a b s⟩
  have hc_ge : ∀ a b : V, ∀ s : ℝ, t₀ ≤ s →
      0 ≤ commRateFO ψ τ x a b s ∧
        commRateFO ψ τ x a b s ≤ influenceSup ψ / ((Fintype.card V : ℝ) - 1) :=
    fun a b s _ ↦ ⟨commRateFO_nonneg hN hψ_nn τ x a b s,
      commRateFO_le hN (le_influenceSup hψ_bdd) τ x a b s⟩
  rw [mem_periodInterval] at ht
  have ht_mem : t ∈ Set.Icc (t₀ + timePeriod D T τMax - τMax) (t₀ + timePeriod D T τMax) := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at ht
    exact ht
  have hlow := alignment_path_contraction_lower hN hL hD ht₀ hτMax hc₀_pos hc₀_le hPE
    hα_meas hα_bdd hτ hc_win hc_ge hy_cont hy_ac hy_ode v t ht_mem i
  have hup := alignment_path_contraction_upper hN hL hD ht₀ hτMax hc₀_pos hc₀_le hPE
    hα_meas hα_bdd hτ hc_win hc_ge hy_cont hy_ac hy_ode v t ht_mem i
  rw [foInnerMin_def, foInnerMax_def, foInnerMinAt_def, foInnerMaxAt_def, foShrinkage_def]
  exact ⟨hlow, hup⟩

/-- Initial-step directional inner-product contraction on `I₁` (`n = 0`). -/
theorem fo_inner_contraction_zero {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {τ : V → V → ℝ → ℝ}
    {T τMax αTilde : ℝ} {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hτMax : 0 < τMax) (hψ_cont : Continuous ψ) (hψ_pos : ∀ p, 0 < ψ p)
    (hψ_bdd : BddAbove (Set.range ψ)) (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hsol : IsFirstOrderSolution D α ψ τ τMax x₀ x) :
    ∀ v : EuclideanSpace ℝ (Fin d), ∀ t ∈ periodInterval D T τMax 1, ∀ i : V,
      foInnerMin D x v T τMax 0 +
          foShrinkage D ψ x T τMax αTilde *
            (foInnerMaxAt D x v T τMax 0 - foInnerMin D x v T τMax 0) ≤
        ⟪x i t, v⟫_ℝ ∧
        ⟪x i t, v⟫_ℝ ≤ foInnerMax D x v T τMax 0 -
          foShrinkage D ψ x T τMax αTilde *
            (foInnerMax D x v T τMax 0 - foInnerMinAt D x v T τMax 0) :=
  fun v t ht i ↦
    fo_inner_contraction_step hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd hτ hsol
      v 0 t ht i

/-- Step-wise contraction of directional oscillation
`M_{n+1}^v - m_{n+1}^v ≤ (1 - Γ) (M_n^v - m_n^v)`. -/
theorem fo_inner_osc_contraction {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {τ : V → V → ℝ → ℝ}
    {T τMax αTilde : ℝ} {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hτMax : 0 < τMax) (hψ_cont : Continuous ψ) (hψ_pos : ∀ p, 0 < ψ p)
    (hψ_bdd : BddAbove (Set.range ψ)) (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hsol : IsFirstOrderSolution D α ψ τ τMax x₀ x)
    (v : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    foInnerMax D x v T τMax (n + 1) - foInnerMin D x v T τMax (n + 1) ≤
      (1 - foShrinkage D ψ x T τMax αTilde) *
        (foInnerMax D x v T τMax n - foInnerMin D x v T τMax n) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hx_cont := (isFirstOrderSolution_iff.mp hsol).1
  have hx_icc : ∀ i : V, ContinuousOn (x i)
      (Set.Icc (((n + 1 : ℕ) : ℝ) * timePeriod D T τMax - τMax)
        (((n + 1 : ℕ) : ℝ) * timePeriod D T τMax)) :=
    fun i ↦ (hx_cont i).mono (by
      simpa only [periodInterval_def] using periodInterval_subset_Ici D hPE.1.le hτMax.le (n + 1))
  obtain ⟨i, s, hs, his⟩ := exists_eq_agentInnerMax v (by linarith) hx_icc
  obtain ⟨j, t, ht, hjt⟩ := exists_eq_agentInnerMin v (by linarith) hx_icc
  have hstep_i := (fo_inner_contraction_step hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas
    hα_bdd hτ hsol v n s (mem_periodInterval.mpr hs) i).2
  have hstep_j := (fo_inner_contraction_step hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas
    hα_bdd hτ hsol v n t (mem_periodInterval.mpr ht) j).1
  have hΓ := foShrinkage_mem_Ioo x hN hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd
  have hmM := foInnerMinAt_le_foInnerMaxAt hN D x v T τMax n
  rw [foInnerMax_def, foInnerMin_def, ← his, ← hjt]
  nlinarith [hΓ.1, hstep_i, hstep_j, hmM]

/-- One-step contraction of the period diameter `D_{n+1} ≤ (1 - Γ) D_n`. -/
theorem foPeriodDiam_succ_le_shrink {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {τ : V → V → ℝ → ℝ}
    {T τMax αTilde : ℝ} {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hτMax : 0 < τMax) (hψ_cont : Continuous ψ) (hψ_pos : ∀ p, 0 < ψ p)
    (hψ_bdd : BddAbove (Set.range ψ)) (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hsol : IsFirstOrderSolution D α ψ τ τMax x₀ x) (n : ℕ) :
    foPeriodDiam D x T τMax (n + 1) ≤
      (1 - foShrinkage D ψ x T τMax αTilde) * foPeriodDiam D x T τMax n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hx_cont := (isFirstOrderSolution_iff.mp hsol).1
  have hΓ := foShrinkage_mem_Ioo x hN hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd
  have hx_icc_n : ∀ i : V, ContinuousOn (x i)
      (Set.Icc ((n : ℝ) * timePeriod D T τMax - τMax) ((n : ℝ) * timePeriod D T τMax)) :=
    fun i ↦ (hx_cont i).mono
      (by simpa only [periodInterval_def] using periodInterval_subset_Ici D hPE.1.le hτMax.le n)
  have hx_icc_succ : ∀ i : V, ContinuousOn (x i)
      (Set.Icc (((n + 1 : ℕ) : ℝ) * timePeriod D T τMax - τMax)
        (((n + 1 : ℕ) : ℝ) * timePeriod D T τMax)) :=
    fun i ↦ (hx_cont i).mono (by
      simpa only [periodInterval_def] using periodInterval_subset_Ici D hPE.1.le hτMax.le (n + 1))
  rw [foPeriodDiam_def, foPeriodDiam_def]
  refine agentIntervalDiam_le_mul_of_inner_osc hx_icc_n (by linarith) (by linarith)
    (sub_nonneg.mpr hΓ.2.le) (fun w _ ↦ ?_) hx_icc_succ
  simpa only [← foInnerMax_def, ← foInnerMin_def] using
    fo_inner_osc_contraction hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd hτ hsol w n

/-- Geometric decay of period diameters: `D_n ≤ (1 - Γ)^n D_0`. -/
theorem foPeriodDiam_le_pow {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {τ : V → V → ℝ → ℝ}
    {T τMax αTilde : ℝ} {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hτMax : 0 < τMax) (hψ_cont : Continuous ψ) (hψ_pos : ∀ p, 0 < ψ p)
    (hψ_bdd : BddAbove (Set.range ψ)) (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hsol : IsFirstOrderSolution D α ψ τ τMax x₀ x) (n : ℕ) :
    foPeriodDiam D x T τMax n ≤
      (1 - foShrinkage D ψ x T τMax αTilde) ^ n * foPeriodDiam D x T τMax 0 := by
  have hΓ := foShrinkage_mem_Ioo x hN hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd
  induction n with
  | zero => simp
  | succ k ih =>
    calc foPeriodDiam D x T τMax (k + 1)
        ≤ (1 - foShrinkage D ψ x T τMax αTilde) * foPeriodDiam D x T τMax k :=
          foPeriodDiam_succ_le_shrink hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd hτ
            hsol k
      _ ≤ (1 - foShrinkage D ψ x T τMax αTilde) *
            ((1 - foShrinkage D ψ x T τMax αTilde) ^ k * foPeriodDiam D x T τMax 0) :=
          mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hΓ.2.le)
      _ = (1 - foShrinkage D ψ x T τMax αTilde) ^ (k + 1) * foPeriodDiam D x T τMax 0 := by ring

/-- Explicit exponential decay rate `log (1 / (1 - Γ)) / timePeriod D T τMax`. -/
noncomputable def foDecayRate (D : Digraph V)
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (T τMax αTilde : ℝ) : ℝ :=
  Real.log (1 / (1 - foShrinkage D ψ x T τMax αTilde)) / timePeriod D T τMax

/-- Definitional unfolding of `foDecayRate`. -/
lemma foDecayRate_def (D : Digraph V)
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (T τMax αTilde : ℝ) :
    foDecayRate D ψ x T τMax αTilde =
      Real.log (1 / (1 - foShrinkage D ψ x T τMax αTilde)) / timePeriod D T τMax := rfl

/-- Positivity of the exponential decay rate `foDecayRate`. -/
theorem foDecayRate_pos {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (x : V → ℝ → EuclideanSpace ℝ (Fin d)) {T τMax αTilde : ℝ}
    (hN : 2 ≤ Fintype.card V) (hD : D.IsStronglyConnected) (hτMax : 0 < τMax)
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ p, 0 < ψ p) (hψ_bdd : BddAbove (Set.range ψ))
    (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1) :
    0 < foDecayRate D ψ x T τMax αTilde := by
  have hΓ := foShrinkage_mem_Ioo x hN hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd
  have h1 : 1 < 1 / (1 - foShrinkage D ψ x T τMax αTilde) :=
    (one_lt_div (sub_pos.mpr hΓ.2)).mpr (by linarith [hΓ.1])
  rw [foDecayRate_def]
  exact div_pos (Real.log_pos h1) (timePeriod_pos D hPE.1.le hτMax)

/-- Exponential decay of period diameters: `D_n ≤ D_0 * exp (-n * C * L)`. -/
theorem foPeriodDiam_le_exp {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {τ : V → V → ℝ → ℝ}
    {T τMax αTilde : ℝ} {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hτMax : 0 < τMax) (hψ_cont : Continuous ψ) (hψ_pos : ∀ p, 0 < ψ p)
    (hψ_bdd : BddAbove (Set.range ψ)) (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hsol : IsFirstOrderSolution D α ψ τ τMax x₀ x) (n : ℕ) :
    foPeriodDiam D x T τMax n ≤
      foPeriodDiam D x T τMax 0 *
        Real.exp (-(n : ℝ) * foDecayRate D ψ x T τMax αTilde * timePeriod D T τMax) := by
  have hΓ := foShrinkage_mem_Ioo x hN hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd
  have hLpos : 0 < timePeriod D T τMax := timePeriod_pos D hPE.1.le hτMax
  have hexp : Real.exp (-(n : ℝ) * foDecayRate D ψ x T τMax αTilde * timePeriod D T τMax) =
      (1 - foShrinkage D ψ x T τMax αTilde) ^ n := by
    rw [foDecayRate_def, one_div, Real.log_inv]
    have harg :
        -(n : ℝ) * (-Real.log (1 - foShrinkage D ψ x T τMax αTilde) / timePeriod D T τMax) *
          timePeriod D T τMax = (n : ℝ) * Real.log (1 - foShrinkage D ψ x T τMax αTilde) := by
      field_simp [hLpos.ne']
    rw [harg, Real.exp_nat_mul, Real.exp_log (sub_pos.mpr hΓ.2)]
  rw [hexp, mul_comm]
  exact foPeriodDiam_le_pow hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd hτ hsol n

/-- Exponential decay of the opinion diameter with explicit decay rate `foDecayRate`:
for all `t ≥ 0`, `agentDiameter x t ≤ agentIntervalDiam x (-τMax) 0 * exp (-C * (t - L))`. -/
theorem fo_exponential_consensus_explicit {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {τ : V → V → ℝ → ℝ}
    {T τMax αTilde : ℝ} {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hτMax : 0 < τMax) (hψ_cont : Continuous ψ) (hψ_pos : ∀ p, 0 < ψ p)
    (hψ_bdd : BddAbove (Set.range ψ)) (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hsol : IsFirstOrderSolution D α ψ τ τMax x₀ x) :
    0 < foDecayRate D ψ x T τMax αTilde ∧
      ∀ t : ℝ, 0 ≤ t →
        agentDiameter x t ≤
          agentIntervalDiam x (-τMax) 0 *
            Real.exp (-foDecayRate D ψ x T τMax αTilde * (t - timePeriod D T τMax)) := by
  have hCpos := foDecayRate_pos x hN hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd
  refine ⟨hCpos, fun t ht ↦ ?_⟩
  have hLpos : 0 < timePeriod D T τMax := timePeriod_pos D hPE.1.le hτMax
  let n : ℕ := Nat.floor (t / timePeriod D T τMax)
  have hn_le : (n : ℝ) * timePeriod D T τMax ≤ t :=
    (le_div_iff₀ hLpos).mp (Nat.floor_le (div_nonneg ht hLpos.le))
  have ht_le : t ≤ ((n : ℝ) + 1) * timePeriod D T τMax :=
    (div_lt_iff₀ hLpos).mp (Nat.lt_floor_add_one (t / timePeriod D T τMax)) |>.le
  have hdiam_le : agentDiameter x t ≤ foPeriodDiam D x T τMax n :=
    fo_agentDiameter_le_periodDiam hN hPE.1.le hτMax.le hα_bdd hτ (fun p ↦ (hψ_pos p).le)
      hψ_bdd hsol n (by linarith)
  have hpow := foPeriodDiam_le_exp hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd hτ
    hsol n
  rw [foPeriodDiam_zero_eq] at hpow
  have hexp_le :
      Real.exp (-(n : ℝ) * foDecayRate D ψ x T τMax αTilde * timePeriod D T τMax) ≤
        Real.exp (-foDecayRate D ψ x T τMax αTilde * (t - timePeriod D T τMax)) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiff : t - timePeriod D T τMax ≤ (n : ℝ) * timePeriod D T τMax := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff hCpos.le
    linarith
  exact hdiam_le.trans (hpow.trans (mul_le_mul_of_nonneg_left hexp_le
    (agentIntervalDiam_nonneg x (-τMax) 0)))

/-- Exponential convergence to consensus for solutions of the delayed non-universal first-order
Hegselmann–Krause model under persistent excitation and strong digraph connectivity. -/
theorem fo_exponential_consensus {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {τ : V → V → ℝ → ℝ}
    {T τMax αTilde : ℝ} {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hτMax : 0 < τMax) (hψ_cont : Continuous ψ) (hψ_pos : ∀ p, 0 < ψ p)
    (hψ_bdd : BddAbove (Set.range ψ)) (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hsol : IsFirstOrderSolution D α ψ τ τMax x₀ x) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t : ℝ, 0 ≤ t →
        agentDiameter x t ≤
          agentIntervalDiam x (-τMax) 0 * Real.exp (-C * (t - timePeriod D T τMax)) :=
  ⟨foDecayRate D ψ x T τMax αTilde,
    fo_exponential_consensus_explicit hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd
      hτ hsol⟩

/-- Asymptotic convergence to consensus `foConvergesToConsensus x` deduced from the exponential
diameter decay estimate. -/
theorem foConvergesToConsensus_of_solution {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {τ : V → V → ℝ → ℝ}
    {T τMax αTilde : ℝ} {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hτMax : 0 < τMax) (hψ_cont : Continuous ψ) (hψ_pos : ∀ p, 0 < ψ p)
    (hψ_bdd : BddAbove (Set.range ψ)) (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hsol : IsFirstOrderSolution D α ψ τ τMax x₀ x) :
    foConvergesToConsensus x := by
  obtain ⟨C, hCpos, hbound⟩ :=
    fo_exponential_consensus hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd hτ hsol
  have hbot : Tendsto (fun t : ℝ ↦ -C * (t - timePeriod D T τMax)) atTop atBot := by
    rw [tendsto_atBot]
    intro b
    rw [eventually_atTop]
    refine ⟨timePeriod D T τMax - b / C, fun t ht ↦ ?_⟩
    have hmul : C * (timePeriod D T τMax - t) ≤ C * (b / C) :=
      mul_le_mul_of_nonneg_left (by linarith) hCpos.le
    rw [mul_div_cancel₀ _ hCpos.ne'] at hmul
    linarith
  have hupper : Tendsto (fun t : ℝ ↦
      agentIntervalDiam x (-τMax) 0 * Real.exp (-C * (t - timePeriod D T τMax)))
        atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hbot).const_mul (agentIntervalDiam x (-τMax) 0)
  rw [foConvergesToConsensus_iff]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall (agentDiameter_nonneg x)) (eventually_atTop.mpr ⟨0, hbound⟩)

end ConsensusTheorems

/-! ### Concrete non-degenerate intended-domain witness -/

section ConcreteWitness

private noncomputable def witnessFOAlpha : Fin 3 → Fin 3 → ℝ → ℝ :=
  fun _ _ t ↦ (1 + Real.cos (Real.pi * t)) / 2

private def witnessFOPsi : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun _ ↦ 1

private noncomputable def witnessFOTau : Fin 3 → Fin 3 → ℝ → ℝ :=
  fun _ _ _ ↦ 1 / 4

private noncomputable def witnessFOTraj : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun i s ↦ (max (-s - 1 / 2) 0 * (i.val : ℝ)) • EuclideanSpace.single 0 (1 : ℝ)

private lemma witnessFOAlpha_pe :
    PersistenceExcitation Digraph.cycleFinThree witnessFOAlpha 2 1 := by
  refine ⟨by norm_num, by norm_num, fun i j _ t _ ↦ ?_⟩
  let F : ℝ → ℝ := fun s ↦ s / 2 + Real.sin (Real.pi * s) / (2 * Real.pi)
  have hderiv : ∀ s ∈ Set.uIcc t (t + 2), HasDerivAt F (witnessFOAlpha i j s) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) s := (hasDerivAt_id s).div_const 2
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.sin (Real.pi * u))
        (Real.cos (Real.pi * s) * Real.pi) s := by
      simpa using ((hasDerivAt_id s).const_mul Real.pi).sin
    have h3 : HasDerivAt (fun u : ℝ ↦ Real.sin (Real.pi * u) / (2 * Real.pi))
        (Real.cos (Real.pi * s) * Real.pi / (2 * Real.pi)) s := h2.div_const (2 * Real.pi)
    have hsum := h1.add h3
    convert hsum using 1
    dsimp only [witnessFOAlpha]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  have hint : IntervalIntegrable (witnessFOAlpha i j) volume t (t + 2) :=
    (Continuous.div_const (continuous_const.add (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))) 2).intervalIntegrable t (t + 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have hsin : Real.sin (Real.pi * (t + 2)) = Real.sin (Real.pi * t) := by
    rw [show Real.pi * (t + 2) = Real.pi * t + 2 * Real.pi by ring]
    exact Real.sin_add_two_pi (Real.pi * t)
  rw [hsin]
  linarith

private lemma witnessFOTraj_continuous (i : Fin 3) : Continuous (witnessFOTraj i) :=
  (((continuous_neg.sub continuous_const).max continuous_const).mul
    continuous_const).smul continuous_const

private lemma witnessFOTraj_eq_zero_of_gt {i : Fin 3} {s : ℝ} (hs : -1 / 2 < s) :
    witnessFOTraj i s = 0 := by
  have hmax : max (-s - 1 / 2) 0 = 0 := max_eq_right (by linarith)
  rw [witnessFOTraj, hmax, zero_mul, zero_smul]

private lemma witnessFOTraj_sol :
    IsFirstOrderSolution Digraph.cycleFinThree witnessFOAlpha witnessFOPsi witnessFOTau 1
      witnessFOTraj witnessFOTraj := by
  rw [isFirstOrderSolution_iff]
  refine ⟨fun i ↦ (witnessFOTraj_continuous i).continuousOn, fun i b hb ↦ ?_, fun _ _ _ ↦ rfl,
    fun i ↦ ?_⟩
  · have hconst : ∀ s ∈ Set.uIcc 0 b, witnessFOTraj i s = 0 := fun s hs ↦ by
      rw [Set.uIcc_of_le hb] at hs
      exact witnessFOTraj_eq_zero_of_gt (by linarith [hs.1])
    refine (LipschitzOnWith.of_dist_le_mul (K := 0) fun x hx y hy ↦ ?_)
      |>.absolutelyContinuousOnInterval
    simp [hconst x hx, hconst y hy]
  · refine Filter.Eventually.of_forall fun t ht ↦ ?_
    have hev : witnessFOTraj i =ᶠ[nhds t] fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) := by
      filter_upwards [Ioi_mem_nhds (by linarith : (-1 / 2 : ℝ) < t)] with s hs
      exact witnessFOTraj_eq_zero_of_gt hs
    have hd : HasDerivAt (witnessFOTraj i) 0 t :=
      (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))).congr_of_eventuallyEq hev
    have hrhs : hegselmannKrauseRHS Digraph.cycleFinThree witnessFOAlpha witnessFOPsi witnessFOTau
        witnessFOTraj i t = 0 := by
      rw [hegselmannKrauseRHS_def, alignmentRHS_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs
      · have hi0 : witnessFOTraj i t = 0 := witnessFOTraj_eq_zero_of_gt (by linarith)
        have hj0 : witnessFOTraj j (t - witnessFOTau i j t) = 0 := by
          apply witnessFOTraj_eq_zero_of_gt
          dsimp only [witnessFOTau]
          linarith
        simp [hi0, hj0]
      · rfl
    rw [hrhs]
    exact hd

/-- Concrete non-degenerate intended-domain witness on the non-universal 3-cycle
`Digraph.cycleFinThree` in `ℝ²` with time-varying delayed communication (`τ = 1/4`, `τMax = 1`)
and vanishing persistent-excitation weights `α(t) = (1 + cos(π t)) / 2` (`α(1) = 0`):
initial spread is strictly positive (`0 < agentIntervalDiam x (-1) 0`), the trajectory solves the
first-order alignment system, converges to consensus, and satisfies the exponential decay bound. -/
theorem fo_cycleFinThree_consensus_witness :
    let D : Digraph (Fin 3) := Digraph.cycleFinThree
    let α : Fin 3 → Fin 3 → ℝ → ℝ := fun _ _ t ↦ (1 + Real.cos (Real.pi * t)) / 2
    let ψ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let τ : Fin 3 → Fin 3 → ℝ → ℝ := fun _ _ _ ↦ 1 / 4
    let x : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun i s ↦ (max (-s - 1 / 2) 0 * (i.val : ℝ)) • EuclideanSpace.single 0 1
    D.IsLoopless ∧ D.IsStronglyConnected ∧ D.diam = 2 ∧ ¬ D.Adj 0 2 ∧
      PersistenceExcitation D α 2 1 ∧ α 0 1 1 = 0 ∧
      0 < agentIntervalDiam x (-1) 0 ∧
      IsFirstOrderSolution D α ψ τ 1 x x ∧
      foConvergesToConsensus x ∧
      (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
        agentDiameter x t ≤
          agentIntervalDiam x (-1) 0 * Real.exp (-C * (t - timePeriod D 2 1))) := by
  have hL : Digraph.cycleFinThree.IsLoopless := by
    intro u hu
    fin_cases u <;> simp at hu
  have hD : Digraph.cycleFinThree.IsStronglyConnected := Digraph.isStronglyConnected_cycleFinThree
  have hdiam : Digraph.cycleFinThree.diam = 2 := Digraph.cycleFinThree_metric_witness.2.2.1
  have hnonuniv : ¬ Digraph.cycleFinThree.Adj 0 2 := by simp
  have halpha01 : witnessFOAlpha 0 1 1 = 0 := by
    dsimp only [witnessFOAlpha]
    norm_num [Real.cos_pi]
  have hdiam_pos : 0 < agentIntervalDiam witnessFOTraj (-1) 0 := by
    have hle := norm_sub_le_agentIntervalDiam (a := (-1 : ℝ)) (b := (0 : ℝ))
      (fun i ↦ (witnessFOTraj_continuous i).continuousOn)
      (2 : Fin 3) (0 : Fin 3) (r := -1) (s := -1) (by norm_num) (by norm_num)
    have hx0 : witnessFOTraj 0 (-1) = 0 := by
      dsimp only [witnessFOTraj]
      simp
    have hx2 : witnessFOTraj 2 (-1) = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      dsimp only [witnessFOTraj]
      have hval : ((2 : Fin 3).val : ℝ) = 2 := rfl
      have hmax : max (-(-1 : ℝ) - 1 / 2) 0 = 1 / 2 := by norm_num
      rw [hval, hmax]
      norm_num
    rw [hx2, hx0, sub_zero, PiLp.norm_single] at hle
    norm_num at hle
    linarith
  have hN : 2 ≤ Fintype.card (Fin 3) := by decide
  have hψ_cont : Continuous witnessFOPsi := continuous_const
  have hψ_pos : ∀ p, 0 < witnessFOPsi p := fun _ ↦ zero_lt_one
  have hψ_bdd : BddAbove (Set.range witnessFOPsi) := ⟨1, by rintro _ ⟨_, rfl⟩; rfl⟩
  have hα_meas : ∀ i j : Fin 3,
      AEStronglyMeasurable (witnessFOAlpha i j) (volume.restrict (Set.Ici 0)) := fun _ _ ↦
    (Continuous.div_const (continuous_const.add (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))) 2).aestronglyMeasurable
  have hα_bdd : ∀ i j : Fin 3, ∀ t : ℝ, 0 ≤ t → witnessFOAlpha i j t ∈ Set.Icc 0 1 :=
    fun _ _ t _ ↦ by
      dsimp only [witnessFOAlpha]
      exact ⟨by linarith [Real.neg_one_le_cos (Real.pi * t)],
        by linarith [Real.cos_le_one (Real.pi * t)]⟩
  have hτ_bdd : ∀ i j : Fin 3, ∀ t : ℝ, 0 ≤ t → witnessFOTau i j t ∈ Set.Icc 0 (1 : ℝ) :=
    fun _ _ _ _ ↦ by dsimp only [witnessFOTau]; norm_num
  refine ⟨hL, hD, hdiam, hnonuniv, witnessFOAlpha_pe, halpha01, hdiam_pos, witnessFOTraj_sol,
    foConvergesToConsensus_of_solution hN hL hD one_pos hψ_cont hψ_pos hψ_bdd witnessFOAlpha_pe
      hα_meas hα_bdd hτ_bdd witnessFOTraj_sol,
    fo_exponential_consensus hN hL hD one_pos hψ_cont hψ_pos hψ_bdd witnessFOAlpha_pe
      hα_meas hα_bdd hτ_bdd witnessFOTraj_sol⟩

end ConcreteWitness

end CuckerSmaleNonUniversal
