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

public import Papers.arxiv_2407_06647.SecondOrderContraction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Second-Order Cucker–Smale Exponential Flocking

Piecewise-linear energy `\mathcal{E}`, Lyapunov–energy functional `\mathcal{W}`, uniform spatial
diameter boundedness, exponential velocity decay, asymptotic flocking (`Theorem \ref{uf}`), and
a concrete non-universal delayed persistent-excitation witness for Carathéodory solutions of the
second-order Cucker–Smale alignment system.

## Main declarations

- **Energy and Lyapunov functionals**: `CuckerSmaleNonUniversal.soEnergyNode`,
  `CuckerSmaleNonUniversal.soEnergyE`, `CuckerSmaleNonUniversal.soEnergyE_nonneg`,
  `CuckerSmaleNonUniversal.soLyapunovW`, `CuckerSmaleNonUniversal.soLyapunovW_le_on_Icc`,
  `CuckerSmaleNonUniversal.soLyapunovW_le_at_timePeriod`.
- **Main exponential flocking theorems and witness**:
  `CuckerSmaleNonUniversal.so_pos_diam_bounded`,
  `CuckerSmaleNonUniversal.so_exponential_flocking`,
  `CuckerSmaleNonUniversal.so_exponential_flocking_of_not_integrableOn`,
  `CuckerSmaleNonUniversal.so_exponential_flocking_antitone_universal`,
  `CuckerSmaleNonUniversal.soExhibitsAsymptoticFlocking_of_solution`,
  `CuckerSmaleNonUniversal.soWitnessDigraph`, `CuckerSmaleNonUniversal.soWitnessAlpha`,
  `CuckerSmaleNonUniversal.soWitnessPsi`, `CuckerSmaleNonUniversal.soWitnessTau`,
  `CuckerSmaleNonUniversal.soWitnessProfile`, `CuckerSmaleNonUniversal.soWitnessVel`,
  `CuckerSmaleNonUniversal.soWitnessPos`, `CuckerSmaleNonUniversal.soWitnessAlpha_pe`,
  `CuckerSmaleNonUniversal.soWitness_sol`,
  `CuckerSmaleNonUniversal.so_pathFinThree_flocking_witness`.

## Source correspondence

- C. Cicolani, E. Continelli, C. Pignotti, *First and second-order Cucker-Smale models with
  non-universal interaction, time delay and communication failures* (2024), Section 3 and
  Subsection 3.2: `\mathcal{E}`, `\eqref{boundIn}`, `\mathcal{W}`, `\eqref{2tau1}`,
  `\eqref{firstcond}`, `\eqref{decunif}`, `\eqref{finalmente}`, Theorem `\ref{uf}`
  (`\eqref{posbound}`, `\eqref{vel}`), Definition `\ref{unflock}`, and the nonincreasing
  universal-interaction remark.

## Formalization Notes

In the proof of Theorem `\ref{uf}`, two proof-step statements in the source manuscript require
adjustment: `\tilde\Gamma_{n+1} < \Gamma_{n+1}` fails when `\gamma(T+\tau)+\tau \le 1` (only
`0 < \tilde\Gamma_{n+1}(\gamma(T+\tau)+\tau) = \Gamma_{n+1} < 1` is needed), and the equality
`\mathcal{E}(n(\gamma(T+\tau)+\tau))(1 - \Gamma_{n+1}) = (1 - \Gamma_{n+1})F_n` fails at
`n = 1` when `F_1 < F_0` (it holds as `F_n \le \mathcal{E}(n(\gamma(T+\tau)+\tau))`). All
theorems in this module hold with standard axioms under the exact paper hypotheses.
-/

@[expose] public section

namespace CuckerSmaleNonUniversal

open Filter MeasureTheory Set
open scoped InnerProductSpace

/-! ### Energy and Lyapunov functional monotonicity -/

section LyapunovFunctional

variable {V : Type*} {d : ℕ} [Fintype V]

/-- Discrete grid values `\mathcal{E}(n L)` of the piecewise-linear energy function `\mathcal{E}`:
`E_0 = E_1 = F_0` and `E_{n+1} = E_n (1 - Γ_{n+1})` for `n ≥ 1`. -/
noncomputable def soEnergyNode (D : Digraph V) (ψtilde : ℝ → ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (T τMax αTilde : ℝ) : ℕ → ℝ
  | 0 => soVelPeriodDiam D T τMax v 0
  | 1 => soVelPeriodDiam D T τMax v 0
  | n + 2 => soEnergyNode D ψtilde x v T τMax αTilde (n + 1) *
      (1 - soShrinkage D ψtilde x v T τMax αTilde (n + 2))

/-- Value of `soEnergyNode` at step `0`. -/
@[simp] theorem soEnergyNode_zero (D : Digraph V) (ψtilde : ℝ → ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (T τMax αTilde : ℝ) :
    soEnergyNode D ψtilde x v T τMax αTilde 0 = soVelPeriodDiam D T τMax v 0 := rfl

/-- Value of `soEnergyNode` at step `1`. -/
@[simp] theorem soEnergyNode_one (D : Digraph V) (ψtilde : ℝ → ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (T τMax αTilde : ℝ) :
    soEnergyNode D ψtilde x v T τMax αTilde 1 = soVelPeriodDiam D T τMax v 0 := rfl

/-- Recurrence relation for `soEnergyNode` at `n + 2`. -/
theorem soEnergyNode_succ_succ (D : Digraph V) (ψtilde : ℝ → ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (T τMax αTilde : ℝ) (n : ℕ) :
    soEnergyNode D ψtilde x v T τMax αTilde (n + 2) =
      soEnergyNode D ψtilde x v T τMax αTilde (n + 1) *
        (1 - soShrinkage D ψtilde x v T τMax αTilde (n + 2)) := rfl

/-- Nonnegativity of `soEnergyNode`. -/
theorem soEnergyNode_nonneg {D : Digraph V} {α : V → V → ℝ → ℝ} {ψtilde : ℝ → ℝ}
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) {T τMax αTilde : ℝ}
    (hN : 2 ≤ Fintype.card V) (hD : D.IsStronglyConnected) (hτMax : 0 < τMax)
    (hψ_cont : Continuous ψtilde) (hψ_pos : ∀ r : ℝ, 0 < ψtilde r)
    (hψ_bdd : BddAbove (Set.range ψtilde)) (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1) (n : ℕ) :
    0 ≤ soEnergyNode D ψtilde x v T τMax αTilde n := by
  induction n with
  | zero => exact soVelPeriodDiam_nonneg D T τMax v 0
  | succ m ih =>
    cases m with
    | zero => exact soVelPeriodDiam_nonneg D T τMax v 0
    | succ k =>
      have hΓ := soShrinkage_mem_Ioo x v hN hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd
        (k + 2)
      rw [soEnergyNode_succ_succ]
      exact mul_nonneg ih (sub_nonneg.mpr hΓ.2.le)

/-- Comparison `F_n ≤ \mathcal{E}(n L)` between period velocity diameters and discrete energy
nodes for all `n : ℕ`. -/
theorem soVelPeriodDiam_le_soEnergyNode {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψtilde : ℝ → ℝ} {τ : V → V → ℝ → ℝ} {T τMax αTilde : ℝ}
    {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hτMax : 0 < τMax) (hψ_cont : Continuous ψtilde) (hψ_pos : ∀ r : ℝ, 0 < ψtilde r)
    (hψ_bdd : BddAbove (Set.range ψtilde)) (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v) (n : ℕ) :
    soVelPeriodDiam D T τMax v n ≤ soEnergyNode D ψtilde x v T τMax αTilde n := by
  have hψ_nn : ∀ r : ℝ, 0 ≤ ψtilde r := fun r ↦ (hψ_pos r).le
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      rw [soEnergyNode_one]
      exact soVelPeriodDiam_succ_le hN hPE.1.le hsol hα_bdd hτ hψ_nn hψ_bdd 0
    | succ k =>
      have hΓ := soShrinkage_mem_Ioo x v hN hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd
        (k + 2)
      have hshrink := soVelPeriodDiam_succ_le_shrink hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hPE
        hα_meas hα_bdd hτ hsol (k + 1)
      rw [soEnergyNode_succ_succ, mul_comm]
      exact hshrink.trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hΓ.2.le))

/-- Piecewise-linear energy function `\mathcal{E}(t)`: returns `F₀` for `t ≤ L` (matching
`[-τMax, L]` on the solution domain) and linearly interpolates `soEnergyNode n` to
`soEnergyNode (n + 1)` on `[n L, (n + 1) L]` for `n ≥ 1`. -/
noncomputable def soEnergyE (D : Digraph V) (ψtilde : ℝ → ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (T τMax αTilde t : ℝ) : ℝ :=
  if t ≤ timePeriod D T τMax then soVelPeriodDiam D T τMax v 0
  else
    let n : ℕ := Nat.floor (t / timePeriod D T τMax)
    soEnergyNode D ψtilde x v T τMax αTilde n *
      (1 - (soShrinkage D ψtilde x v T τMax αTilde (n + 1) / timePeriod D T τMax) *
        (t - (n : ℝ) * timePeriod D T τMax))

/-- Definitional unfolding of `soEnergyE`. -/
lemma soEnergyE_def (D : Digraph V) (ψtilde : ℝ → ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (T τMax αTilde t : ℝ) :
    soEnergyE D ψtilde x v T τMax αTilde t =
      if t ≤ timePeriod D T τMax then soVelPeriodDiam D T τMax v 0
      else
        let n : ℕ := Nat.floor (t / timePeriod D T τMax)
        soEnergyNode D ψtilde x v T τMax αTilde n *
          (1 - (soShrinkage D ψtilde x v T τMax αTilde (n + 1) / timePeriod D T τMax) *
            (t - (n : ℝ) * timePeriod D T τMax)) := rfl

/-- Evaluation of `soEnergyE` for `t ≤ timePeriod D T τMax`. -/
theorem soEnergyE_of_le (D : Digraph V) (ψtilde : ℝ → ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (T τMax αTilde : ℝ) {t : ℝ}
    (ht : t ≤ timePeriod D T τMax) :
    soEnergyE D ψtilde x v T τMax αTilde t = soVelPeriodDiam D T τMax v 0 := by
  rw [soEnergyE_def, ite_eq_left_iff]; intro h; exact absurd ht h

/-- Grid-node evaluation `soEnergyE ... (k * L) = soEnergyNode ... k` for `k ≥ 1`. -/
theorem soEnergyE_nat_mul (D : Digraph V) (ψtilde : ℝ → ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) {T τMax : ℝ} (hT : 0 ≤ T) (hτMax : 0 < τMax)
    (αTilde : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    soEnergyE D ψtilde x v T τMax αTilde ((k : ℝ) * timePeriod D T τMax) =
      soEnergyNode D ψtilde x v T τMax αTilde k := by
  have hL_pos := timePeriod_pos D hT hτMax
  rw [soEnergyE_def]
  rcases eq_or_lt_of_le hk with rfl | hgt
  · simp
  · have hnot : ¬ ((k : ℝ) * timePeriod D T τMax ≤ timePeriod D T τMax) := by
      have hk1 : (1 : ℝ) < k := by exact_mod_cast hgt
      nlinarith
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    have hdiv : (k : ℝ) * timePeriod D T τMax / timePeriod D T τMax = (k : ℝ) :=
      mul_div_cancel_right₀ _ hL_pos.ne'
    dsimp only
    rw [hdiv, Nat.floor_natCast, sub_self, mul_zero, sub_zero, mul_one]

/-- Exact affine formula for `soEnergyE` on every closed interval `[n L, (n + 1) L]` with
`n ≥ 1`. -/
theorem soEnergyE_eq_affine_on (D : Digraph V) (ψtilde : ℝ → ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) {T τMax : ℝ} (hT : 0 ≤ T) (hτMax : 0 < τMax)
    (αTilde : ℝ) {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Icc ((n : ℝ) * timePeriod D T τMax) (((n + 1 : ℕ) : ℝ) * timePeriod D T τMax)) :
    soEnergyE D ψtilde x v T τMax αTilde t =
      soEnergyNode D ψtilde x v T τMax αTilde n *
        (1 - (soShrinkage D ψtilde x v T τMax αTilde (n + 1) / timePeriod D T τMax) *
          (t - (n : ℝ) * timePeriod D T τMax)) := by
  have hL_pos := timePeriod_pos D hT hτMax
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · rw [soEnergyE_nat_mul D ψtilde x v hT hτMax αTilde (by omega)]
    have hdiff : ((n + 1 : ℕ) : ℝ) * timePeriod D T τMax - (n : ℝ) * timePeriod D T τMax =
        timePeriod D T τMax := by
      rw [Nat.cast_add, Nat.cast_one]; ring
    rw [hdiff, div_mul_cancel₀ _ hL_pos.ne']
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact (soEnergyNode_succ_succ D ψtilde x v T τMax αTilde m).symm
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
    · rw [soEnergyE_nat_mul D ψtilde x v hT hτMax αTilde hn, sub_self, mul_zero, sub_zero, mul_one]
    · have hL_lt : timePeriod D T τMax < t := by
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      have hfloor : Nat.floor (t / timePeriod D T τMax) = n := by
        rw [Nat.floor_eq_iff (div_nonneg (by linarith) hL_pos.le)]
        refine ⟨(le_div_iff₀ hL_pos).mpr ht.1, (div_lt_iff₀ hL_pos).mpr ?_⟩
        simpa [Nat.cast_add, Nat.cast_one] using ht_lt
      rw [soEnergyE_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hL_lt)]
      dsimp only
      rw [hfloor]

/-- Nonnegativity of `soEnergyE` for all `t : ℝ`. -/
theorem soEnergyE_nonneg {D : Digraph V} {α : V → V → ℝ → ℝ} {ψtilde : ℝ → ℝ}
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) {T τMax αTilde : ℝ}
    (hN : 2 ≤ Fintype.card V) (hD : D.IsStronglyConnected) (hτMax : 0 < τMax)
    (hψ_cont : Continuous ψtilde) (hψ_pos : ∀ r : ℝ, 0 < ψtilde r)
    (hψ_bdd : BddAbove (Set.range ψtilde)) (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1) (t : ℝ) :
    0 ≤ soEnergyE D ψtilde x v T τMax αTilde t := by
  by_cases ht : t ≤ timePeriod D T τMax
  · rw [soEnergyE_of_le D ψtilde x v T τMax αTilde ht]
    exact soVelPeriodDiam_nonneg D T τMax v 0
  · have hL_pos := timePeriod_pos D hPE.1.le hτMax
    let n : ℕ := Nat.floor (t / timePeriod D T τMax)
    have hn_le : (n : ℝ) * timePeriod D T τMax ≤ t :=
      (le_div_iff₀ hL_pos).mp (Nat.floor_le (div_nonneg (by linarith) hL_pos.le))
    have ht_lt : t < ((n : ℝ) + 1) * timePeriod D T τMax :=
      (div_lt_iff₀ hL_pos).mp (Nat.lt_floor_add_one _)
    have hΓ := soShrinkage_mem_Ioo x v hN hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd (n + 1)
    have hfac : 0 ≤ 1 - (soShrinkage D ψtilde x v T τMax αTilde (n + 1) / timePeriod D T τMax) *
        (t - (n : ℝ) * timePeriod D T τMax) := by
      have h1 : (soShrinkage D ψtilde x v T τMax αTilde (n + 1) / timePeriod D T τMax) *
          (t - (n : ℝ) * timePeriod D T τMax) ≤
          (soShrinkage D ψtilde x v T τMax αTilde (n + 1) / timePeriod D T τMax) *
            timePeriod D T τMax :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hΓ.1.le hL_pos.le)
      rw [div_mul_cancel₀ _ hL_pos.ne'] at h1
      linarith [hΓ.2]
    rw [soEnergyE_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    exact mul_nonneg (soEnergyNode_nonneg x v hN hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas
      hα_bdd n) hfac

/-- Lyapunov functional `\mathcal{W}(t) = L \mathcal{E}(t) + C^* \int_0^{R(t)}
(\min_{[0, r]} \tilde\psi)^\gamma dr`, where `R(t) = τ C₀^V + M₀^X + \max_{[-τ, t + L]} d_X`. -/
noncomputable def soLyapunovW (D : Digraph V) (ψtilde : ℝ → ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (T τMax αTilde t : ℝ) : ℝ :=
  timePeriod D T τMax * soEnergyE D ψtilde x v T τMax αTilde t +
    soCoeffStar D T τMax αTilde (influenceSup ψtilde) *
      ∫ r in (0 : ℝ)..(τMax * soVelInitNormBound v τMax + soPosInitOsc x τMax +
        soRunningMaxPosDiam x τMax (t + timePeriod D T τMax)),
        (minOnIcc ψtilde 0 r) ^ D.diam

/-- Definitional unfolding of `soLyapunovW`. -/
lemma soLyapunovW_def (D : Digraph V) (ψtilde : ℝ → ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (T τMax αTilde t : ℝ) :
    soLyapunovW D ψtilde x v T τMax αTilde t =
      timePeriod D T τMax * soEnergyE D ψtilde x v T τMax αTilde t +
        soCoeffStar D T τMax αTilde (influenceSup ψtilde) *
          ∫ r in (0 : ℝ)..(τMax * soVelInitNormBound v τMax + soPosInitOsc x τMax +
            soRunningMaxPosDiam x τMax (t + timePeriod D T τMax)),
            (minOnIcc ψtilde 0 r) ^ D.diam := rfl

private lemma antitoneOn_minOnIcc_pow {ψtilde : ℝ → ℝ} (hψ_cont : Continuous ψtilde)
    (hψ_pos : ∀ r : ℝ, 0 < ψtilde r) (k : ℕ) :
    AntitoneOn (fun r : ℝ ↦ (minOnIcc ψtilde 0 r) ^ k) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  have hm : minOnIcc ψtilde 0 r₂ ≤ minOnIcc ψtilde 0 r₁ :=
    minOnIcc_anti_interval hr₁ le_rfl hr₁₂ hψ_cont.continuousOn
  obtain ⟨u, _, hu⟩ := exists_mem_Icc_eq_minOnIcc hr₂ hψ_cont.continuousOn
  exact pow_le_pow_left₀ (hu ▸ (hψ_pos u).le) hm k

private lemma intervalIntegrable_minOnIcc_pow {ψtilde : ℝ → ℝ} (hψ_cont : Continuous ψtilde)
    (hψ_pos : ∀ r : ℝ, 0 < ψtilde r) (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun r : ℝ ↦ (minOnIcc ψtilde 0 r) ^ k) volume a b := by
  have hsub : Set.uIcc a b ⊆ Set.Ici 0 := fun x hx ↦ by
    rcases le_total a b with hab | hba
    · rw [Set.uIcc_of_le hab] at hx; exact ha.trans hx.1
    · rw [Set.uIcc_of_ge hba] at hx; exact hb.trans hx.1
  exact ((antitoneOn_minOnIcc_pow hψ_cont hψ_pos k).mono hsub).intervalIntegrable

private lemma runningMaxPosDiam_sub_le_periodDiam_mul {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψtilde : ℝ → ℝ} {τ : V → V → ℝ → ℝ} {T τMax : ℝ}
    {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hT : 0 ≤ T)
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v)
    (hα : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hψ_nonneg : ∀ r : ℝ, 0 ≤ ψtilde r) (hψ_bdd : BddAbove (Set.range ψtilde))
    (n : ℕ) {a b : ℝ}
    (hab : a ≤ b) (ha_ge : (n : ℝ) * timePeriod D T τMax ≤ a) :
    soRunningMaxPosDiam x τMax (b + timePeriod D T τMax) -
        soRunningMaxPosDiam x τMax (a + timePeriod D T τMax) ≤
      (b - a) * soVelPeriodDiam D T τMax v n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hx_cont := (isSecondOrderSolution_iff.mp hsol).1
  have hv_cont := (isSecondOrderSolution_iff.mp hsol).2.1
  have hτ0 : 0 ≤ τMax := (hτ (Classical.arbitrary V) (Classical.arbitrary V) 0 le_rfl).1.trans
    (hτ (Classical.arbitrary V) (Classical.arbitrary V) 0 le_rfl).2
  have hL_nn : 0 ≤ timePeriod D T τMax := hτ0.trans (τMax_le_timePeriod D hT hτ0)
  have hnL_nn : 0 ≤ (n : ℝ) * timePeriod D T τMax := mul_nonneg (Nat.cast_nonneg n) hL_nn
  have haL_nn : 0 ≤ a + timePeriod D T τMax := by linarith
  have hdiam_le : ∀ s ∈ Set.Icc (-τMax) (b + timePeriod D T τMax),
      agentDiameter x s ≤ soRunningMaxPosDiam x τMax (a + timePeriod D T τMax) +
        (b - a) * soVelPeriodDiam D T τMax v n := by
    intro s hs
    by_cases hsa : s ≤ a + timePeriod D T τMax
    · have h1 := agentDiameter_le_soRunningMaxPosDiam hN hx_cont ⟨hs.1, hsa⟩
      have h2 := mul_nonneg (sub_nonneg.mpr hab) (soVelPeriodDiam_nonneg D T τMax v n)
      linarith
    · have has : a + timePeriod D T τMax ≤ s := le_of_not_ge hsa
      have hpair : ∀ i j : V, ‖x i s - x j s‖ ≤
          soRunningMaxPosDiam x τMax (a + timePeriod D T τMax) +
            (b - a) * soVelPeriodDiam D T τMax v n := by
        intro i j
        have hinc := so_pos_diff_sub_le_integral_vel_diff hsol haL_nn has i j
        have hv_int : IntervalIntegrable (fun u ↦ ‖v i u - v j u‖)
            volume (a + timePeriod D T τMax) s := by
          refine ((hv_cont i).sub (hv_cont j)).mono ?_ |>.norm |>.intervalIntegrable_of_Icc has
          exact fun _ hx ↦ show -τMax ≤ _ by linarith [hx.1]
        have hmono : ∫ u in (a + timePeriod D T τMax)..s, ‖v i u - v j u‖ ≤
            ∫ _ in (a + timePeriod D T τMax)..s, soVelPeriodDiam D T τMax v n :=
          intervalIntegral.integral_mono_on has hv_int intervalIntegrable_const fun u hu ↦
            so_vel_norm_sub_le_periodDiam hN hT hsol hα hτ hψ_nonneg hψ_bdd n u u
              (by linarith [hu.1, τMax_le_timePeriod D hT hτ0])
              (by linarith [hu.1, τMax_le_timePeriod D hT hτ0]) i j
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hs_mul : (s - (a + timePeriod D T τMax)) * soVelPeriodDiam D T τMax v n ≤
            (b - a) * soVelPeriodDiam D T τMax v n :=
          mul_le_mul_of_nonneg_right (by linarith [hs.2]) (soVelPeriodDiam_nonneg D T τMax v n)
        have hnorm_a : ‖x i (a + timePeriod D T τMax) - x j (a + timePeriod D T τMax)‖ ≤
            soRunningMaxPosDiam x τMax (a + timePeriod D T τMax) :=
          (norm_sub_le_agentDiameter x (a + timePeriod D T τMax) i j).trans
            (agentDiameter_le_soRunningMaxPosDiam hN hx_cont ⟨by linarith, le_rfl⟩)
        have htri := norm_sub_le_norm_sub_add_norm_sub (x i s - x j s)
          (x i (a + timePeriod D T τMax) - x j (a + timePeriod D T τMax)) 0
        rw [sub_zero, sub_zero] at htri
        linarith
      exact agentDiameter_le hpair
  have hmax : soRunningMaxPosDiam x τMax (b + timePeriod D T τMax) ≤
      soRunningMaxPosDiam x τMax (a + timePeriod D T τMax) +
        (b - a) * soVelPeriodDiam D T τMax v n := by
    rw [soRunningMaxPosDiam_def]
    exact maxOnIcc_le (by linarith) hdiam_le
  linarith

/-- Step-wise nonincrease of `soLyapunovW` on every period interval `[n L, (n + 1) L]`
with `n ≥ 1`. -/
theorem soLyapunovW_le_on_Icc {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψtilde : ℝ → ℝ} {τ : V → V → ℝ → ℝ} {T τMax αTilde : ℝ}
    {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hτMax : 0 < τMax) (hψ_cont : Continuous ψtilde) (hψ_pos : ∀ r : ℝ, 0 < ψtilde r)
    (hψ_bdd : BddAbove (Set.range ψtilde)) (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v)
    {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a ≤ b)
    (ha : a ∈ Set.Icc ((n : ℝ) * timePeriod D T τMax) (((n + 1 : ℕ) : ℝ) * timePeriod D T τMax))
    (hb : b ∈ Set.Icc ((n : ℝ) * timePeriod D T τMax) (((n + 1 : ℕ) : ℝ) * timePeriod D T τMax)) :
    soLyapunovW D ψtilde x v T τMax αTilde b ≤ soLyapunovW D ψtilde x v T τMax αTilde a := by
  have hx_cont := (isSecondOrderSolution_iff.mp hsol).1
  have hψ_nn : ∀ r : ℝ, 0 ≤ ψtilde r := fun r ↦ (hψ_pos r).le
  let L := timePeriod D T τMax
  have hL_pos := timePeriod_pos D hPE.1.le hτMax
  have hEa := soEnergyE_eq_affine_on D ψtilde x v hPE.1.le hτMax αTilde hn ha
  have hEb := soEnergyE_eq_affine_on D ψtilde x v hPE.1.le hτMax αTilde hn hb
  have hE_diff : L * soEnergyE D ψtilde x v T τMax αTilde b -
      L * soEnergyE D ψtilde x v T τMax αTilde a =
      - soEnergyNode D ψtilde x v T τMax αTilde n *
        soShrinkage D ψtilde x v T τMax αTilde (n + 1) * (b - a) := by
    rw [hEa, hEb]; dsimp only [L]; field_simp [hL_pos.ne']; ring
  have hΓ_pos := (soShrinkage_mem_Ioo x v hN hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd
    (n + 1)).1
  have hnode := soVelPeriodDiam_le_soEnergyNode hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hPE
    hα_meas hα_bdd hτ hsol n
  have hE_bound : L * soEnergyE D ψtilde x v T τMax αTilde b -
      L * soEnergyE D ψtilde x v T τMax αTilde a ≤
      - soVelPeriodDiam D T τMax v n *
        soShrinkage D ψtilde x v T τMax αTilde (n + 1) * (b - a) := by
    rw [hE_diff]
    have hmul := mul_le_mul_of_nonneg_right hnode (mul_nonneg hΓ_pos.le (sub_nonneg.mpr hab))
    linarith
  let R : ℝ → ℝ := fun u ↦
    τMax * soVelInitNormBound v τMax + soPosInitOsc x τMax + soRunningMaxPosDiam x τMax (u + L)
  have hnL_nn : 0 ≤ (n : ℝ) * L := mul_nonneg (Nat.cast_nonneg n) hL_pos.le
  have ha_ge : -τMax ≤ a + L := by linarith [ha.1]
  have hnL_ge : -τMax ≤ (n : ℝ) * L + L := by linarith
  have hRa_nn : 0 ≤ R a := soInfRadius_nonneg x v hτMax.le (a + L)
  have hRb_nn : 0 ≤ R b := soInfRadius_nonneg x v hτMax.le (b + L)
  have hRnL_nn : 0 ≤ R ((n : ℝ) * L) := soInfRadius_nonneg x v hτMax.le ((n : ℝ) * L + L)
  have hRa_mono : R ((n : ℝ) * L) ≤ R a := by
    dsimp only [R]
    refine add_le_add_right (soRunningMaxPosDiam_mono hN hx_cont hnL_ge ?_) _
    have ha1 : (n : ℝ) * L ≤ a := ha.1
    linarith
  have hRab_mono : R a ≤ R b := by
    dsimp only [R]
    refine add_le_add_right (soRunningMaxPosDiam_mono hN hx_cont ha_ge ?_) _
    linarith
  let g : ℝ → ℝ := fun r ↦ (minOnIcc ψtilde 0 r) ^ D.diam
  have hint_0a : IntervalIntegrable g volume 0 (R a) :=
    intervalIntegrable_minOnIcc_pow hψ_cont hψ_pos D.diam le_rfl hRa_nn
  have hint_ab : IntervalIntegrable g volume (R a) (R b) :=
    intervalIntegrable_minOnIcc_pow hψ_cont hψ_pos D.diam hRa_nn hRb_nn
  have hsplit : (∫ r in (0 : ℝ)..R a, g r) + (∫ r in R a..R b, g r) =
      ∫ r in (0 : ℝ)..R b, g r :=
    intervalIntegral.integral_add_adjacent_intervals hint_0a hint_ab
  have hRnL_eq : ((n : ℝ) * L + L) = ((n + 1 : ℕ) : ℝ) * L := by
    rw [Nat.cast_add, Nat.cast_one]; ring
  have hg_bound : ∀ r ∈ Set.Icc (R a) (R b),
      g r ≤ (soInfInfluenceAt ψtilde x v τMax (((n + 1 : ℕ) : ℝ) * L)) ^ D.diam := fun r hr ↦ by
    have h1 := antitoneOn_minOnIcc_pow hψ_cont hψ_pos D.diam hRnL_nn (hRa_nn.trans hr.1)
      (hRa_mono.trans hr.1)
    simpa only [g, soInfInfluenceAt_def, R, hRnL_eq] using h1
  have hint_le : ∫ r in R a..R b, g r ≤
      (R b - R a) * (soInfInfluenceAt ψtilde x v τMax (((n + 1 : ℕ) : ℝ) * L)) ^ D.diam := by
    have hmono := intervalIntegral.integral_mono_on hRab_mono hint_ab intervalIntegrable_const
      hg_bound
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hR_diff := runningMaxPosDiam_sub_le_periodDiam_mul hN hPE.1.le hsol hα_bdd hτ hψ_nn
    hψ_bdd n hab ha.1
  have hR_sub_eq : R b - R a = soRunningMaxPosDiam x τMax (b + L) -
      soRunningMaxPosDiam x τMax (a + L) := by dsimp only [R]; ring
  have hphi_nn : 0 ≤ (soInfInfluenceAt ψtilde x v τMax (((n + 1 : ℕ) : ℝ) * L)) ^ D.diam :=
    pow_nonneg (soInfInfluenceAt_pos hψ_cont hψ_pos x v hτMax.le _).le _
  have hint_diff : (∫ r in (0 : ℝ)..R b, g r) - (∫ r in (0 : ℝ)..R a, g r) ≤
      (b - a) * soVelPeriodDiam D T τMax v n *
        (soInfInfluenceAt ψtilde x v τMax (((n + 1 : ℕ) : ℝ) * L)) ^ D.diam := by
    rw [← hsplit, add_sub_cancel_left]
    refine hint_le.trans ?_
    rw [hR_sub_eq]
    exact mul_le_mul_of_nonneg_right hR_diff hphi_nn
  have hCstar_pos := soCoeffStar_pos hN D T τMax (influenceSup ψtilde) hPE.2.1
  have hW_int : soCoeffStar D T τMax αTilde (influenceSup ψtilde) * (∫ r in (0 : ℝ)..R b, g r) -
      soCoeffStar D T τMax αTilde (influenceSup ψtilde) * (∫ r in (0 : ℝ)..R a, g r) ≤
      soVelPeriodDiam D T τMax v n * soShrinkage D ψtilde x v T τMax αTilde (n + 1) * (b - a) := by
    have h1 := mul_le_mul_of_nonneg_left hint_diff hCstar_pos.le
    rw [← mul_sub]
    refine h1.trans_eq ?_
    rw [soShrinkage_eq_coeffStar_mul]
    ring
  have hW_b : soLyapunovW D ψtilde x v T τMax αTilde b =
      L * soEnergyE D ψtilde x v T τMax αTilde b +
        soCoeffStar D T τMax αTilde (influenceSup ψtilde) * ∫ r in (0 : ℝ)..R b, g r := rfl
  have hW_a : soLyapunovW D ψtilde x v T τMax αTilde a =
      L * soEnergyE D ψtilde x v T τMax αTilde a +
        soCoeffStar D T τMax αTilde (influenceSup ψtilde) * ∫ r in (0 : ℝ)..R a, g r := rfl
  rw [hW_b, hW_a]
  linarith [hE_bound, hW_int]

/-- Global Lyapunov inequality `\mathcal{W}(t) ≤ \mathcal{W}(L)` for all `t ≥ L = γ(T + τ) + τ`.
-/
theorem soLyapunovW_le_at_timePeriod {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψtilde : ℝ → ℝ} {τ : V → V → ℝ → ℝ} {T τMax αTilde : ℝ}
    {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hτMax : 0 < τMax) (hψ_cont : Continuous ψtilde) (hψ_pos : ∀ r : ℝ, 0 < ψtilde r)
    (hψ_bdd : BddAbove (Set.range ψtilde)) (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v)
    {t : ℝ} (ht : timePeriod D T τMax ≤ t) :
    soLyapunovW D ψtilde x v T τMax αTilde t ≤
      soLyapunovW D ψtilde x v T τMax αTilde (timePeriod D T τMax) := by
  let L := timePeriod D T τMax
  have hL_pos := timePeriod_pos D hPE.1.le hτMax
  have hnode_le : ∀ m : ℕ, 1 ≤ m →
      soLyapunovW D ψtilde x v T τMax αTilde ((m : ℝ) * L) ≤
        soLyapunovW D ψtilde x v T τMax αTilde L := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hm with h1 | hgt
      · have hk0 : k = 0 := by omega
        subst hk0; simp
      · have hk1 : 1 ≤ k := by omega
        have hstep := soLyapunovW_le_on_Icc hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas
          hα_bdd hτ hsol hk1 (a := (k : ℝ) * L) (b := ((k + 1 : ℕ) : ℝ) * L)
          (by rw [Nat.cast_add, Nat.cast_one]; nlinarith)
          ⟨le_rfl, by rw [Nat.cast_add, Nat.cast_one]; nlinarith⟩
          ⟨by rw [Nat.cast_add, Nat.cast_one]; nlinarith, le_rfl⟩
        exact hstep.trans (ih hk1)
  let m : ℕ := Nat.floor (t / L)
  have hm_ge1 : 1 ≤ m := Nat.floor_pos.mpr ((one_le_div hL_pos).mpr ht)
  have hm_le : (m : ℝ) * L ≤ t := (le_div_iff₀ hL_pos).mp (Nat.floor_le (div_nonneg (by linarith)
    hL_pos.le))
  have ht_le : t ≤ ((m + 1 : ℕ) : ℝ) * L := by
    rw [Nat.cast_add, Nat.cast_one]
    exact ((div_lt_iff₀ hL_pos).mp (Nat.lt_floor_add_one (t / L))).le
  exact (soLyapunovW_le_on_Icc hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd hτ hsol
    hm_ge1 hm_le ⟨le_rfl, by rw [Nat.cast_add, Nat.cast_one]; nlinarith⟩ ⟨hm_le, ht_le⟩).trans
    (hnode_le m hm_ge1)

end LyapunovFunctional

/-! ### Main exponential flocking theorem and asymptotic flocking -/

section MainFlocking

variable {V : Type*} {d : ℕ} [Fintype V]

private lemma minOnIcc_pow_nonneg {ψtilde : ℝ → ℝ} (hψ_cont : Continuous ψtilde)
    (hψ_pos : ∀ r : ℝ, 0 < ψtilde r) (k : ℕ) (r : ℝ) : 0 ≤ (minOnIcc ψtilde 0 r) ^ k := by
  have hmin : 0 ≤ minOnIcc ψtilde 0 r := by
    rcases le_total 0 r with hr | hr
    · obtain ⟨u, _, hu⟩ := exists_mem_Icc_eq_minOnIcc hr hψ_cont.continuousOn
      exact hu ▸ (hψ_pos u).le
    · rcases eq_or_lt_of_le hr with rfl | hlt
      · obtain ⟨u, _, hu⟩ := exists_mem_Icc_eq_minOnIcc le_rfl hψ_cont.continuousOn
        exact hu ▸ (hψ_pos u).le
      · rw [minOnIcc_def, Set.Icc_eq_empty (not_le_of_gt hlt), Set.image_empty, Real.sInf_empty]
  exact pow_nonneg hmin k

/-- Uniform spatial diameter and delayed-argument bound: when `∫ r in 0..R, (min_{[0, r]} ψtilde)^γ`
diverges to `+∞` as `R → ∞`, there exists `dStar > 0` such that
`τMax * C₀^V + M₀^X + max_{[-τMax, s]} d_X ≤ dStar` for all `s ≥ -τMax`. -/
theorem so_pos_diam_bounded {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψtilde : ℝ → ℝ} {τ : V → V → ℝ → ℝ} {T τMax αTilde : ℝ}
    {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hτMax : 0 < τMax) (hψ_cont : Continuous ψtilde) (hψ_pos : ∀ r : ℝ, 0 < ψtilde r)
    (hψ_bdd : BddAbove (Set.range ψtilde))
    (hψ_inf : Filter.Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, (minOnIcc ψtilde 0 r) ^ D.diam)
      Filter.atTop Filter.atTop)
    (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v) :
    ∃ dStar : ℝ, 0 < dStar ∧
      ∀ s : ℝ, -τMax ≤ s →
        τMax * soVelInitNormBound v τMax + soPosInitOsc x τMax + soRunningMaxPosDiam x τMax s ≤
          dStar := by
  have hx_cont := (isSecondOrderSolution_iff.mp hsol).1
  have hCstar_pos := soCoeffStar_pos hN D T τMax (influenceSup ψtilde) hPE.2.1
  have hL_pos := timePeriod_pos D hPE.1.le hτMax
  have hW_tend : Filter.Tendsto
      (fun R : ℝ ↦ soCoeffStar D T τMax αTilde (influenceSup ψtilde) *
        ∫ r in (0 : ℝ)..R, (minOnIcc ψtilde 0 r) ^ D.diam)
      Filter.atTop Filter.atTop :=
    hψ_inf.const_mul_atTop hCstar_pos
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
    (hW_tend (Filter.Ioi_mem_atTop (soLyapunovW D ψtilde x v T τMax αTilde (timePeriod D T τMax))))
  let dStar : ℝ := max 1 R₀
  have hd_pos : 0 < dStar := lt_of_lt_of_le zero_lt_one (le_max_left 1 R₀)
  have hd_gt : soLyapunovW D ψtilde x v T τMax αTilde (timePeriod D T τMax) <
      soCoeffStar D T τMax αTilde (influenceSup ψtilde) *
        ∫ r in (0 : ℝ)..dStar, (minOnIcc ψtilde 0 r) ^ D.diam :=
    hR₀ dStar (le_max_right 1 R₀)
  refine ⟨dStar, hd_pos, fun s hs ↦ ?_⟩
  let t : ℝ := max (timePeriod D T τMax) (s - timePeriod D T τMax)
  have ht_ge : timePeriod D T τMax ≤ t := le_max_left _ _
  have hs_le : s ≤ t + timePeriod D T τMax := by
    linarith [le_max_right (timePeriod D T τMax) (s - timePeriod D T τMax)]
  let Rs : ℝ :=
    τMax * soVelInitNormBound v τMax + soPosInitOsc x τMax + soRunningMaxPosDiam x τMax s
  let Rt : ℝ := τMax * soVelInitNormBound v τMax + soPosInitOsc x τMax +
    soRunningMaxPosDiam x τMax (t + timePeriod D T τMax)
  have hRs_nn : 0 ≤ Rs := soInfRadius_nonneg x v hτMax.le s
  have hRs_Rt : Rs ≤ Rt := add_le_add_right (soRunningMaxPosDiam_mono hN hx_cont hs hs_le) _
  have hW_t := soLyapunovW_le_at_timePeriod hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas
    hα_bdd hτ hsol ht_ge
  have hE_t := soEnergyE_nonneg x v hN hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd t
  have hCint_Rt : soCoeffStar D T τMax αTilde (influenceSup ψtilde) *
      ∫ r in (0 : ℝ)..Rt, (minOnIcc ψtilde 0 r) ^ D.diam ≤
      soLyapunovW D ψtilde x v T τMax αTilde t := by
    rw [soLyapunovW_def]
    linarith [mul_nonneg hL_pos.le hE_t]
  have hint_Rs_Rt : ∫ r in (0 : ℝ)..Rs, (minOnIcc ψtilde 0 r) ^ D.diam ≤
      ∫ r in (0 : ℝ)..Rt, (minOnIcc ψtilde 0 r) ^ D.diam :=
    intervalIntegral.integral_mono_interval le_rfl hRs_nn hRs_Rt
      (Filter.Eventually.of_forall (minOnIcc_pow_nonneg hψ_cont hψ_pos D.diam))
      (intervalIntegrable_minOnIcc_pow hψ_cont hψ_pos D.diam le_rfl (hRs_nn.trans hRs_Rt))
  have hstrict : ∫ r in (0 : ℝ)..Rs, (minOnIcc ψtilde 0 r) ^ D.diam <
      ∫ r in (0 : ℝ)..dStar, (minOnIcc ψtilde 0 r) ^ D.diam := by
    have hmul : soCoeffStar D T τMax αTilde (influenceSup ψtilde) *
        ∫ r in (0 : ℝ)..Rs, (minOnIcc ψtilde 0 r) ^ D.diam <
        soCoeffStar D T τMax αTilde (influenceSup ψtilde) *
          ∫ r in (0 : ℝ)..dStar, (minOnIcc ψtilde 0 r) ^ D.diam := by
      have h1 := mul_le_mul_of_nonneg_left hint_Rs_Rt hCstar_pos.le
      exact (h1.trans hCint_Rt).trans_lt (hW_t.trans_lt hd_gt)
    exact lt_of_mul_lt_mul_left hmul hCstar_pos.le
  by_contra hbad
  have hd_le_Rs : dStar ≤ Rs := lt_of_not_ge hbad |>.le
  have hcontra : ∫ r in (0 : ℝ)..dStar, (minOnIcc ψtilde 0 r) ^ D.diam ≤
      ∫ r in (0 : ℝ)..Rs, (minOnIcc ψtilde 0 r) ^ D.diam :=
    intervalIntegral.integral_mono_interval le_rfl hd_pos.le hd_le_Rs
      (Filter.Eventually.of_forall (minOnIcc_pow_nonneg hψ_cont hψ_pos D.diam))
      (intervalIntegrable_minOnIcc_pow hψ_cont hψ_pos D.diam le_rfl (hd_pos.le.trans hd_le_Rs))
  exact not_lt_of_ge hcontra hstrict

/-- **Second-order exponential flocking theorem**: under bounded delays, strong digraph
connectivity, positive bounded continuous `ψtilde` with divergent running-minimum integral
`∫_0^∞ (min_{[0, r]} ψtilde)^γ dr = ∞`, and `(PE)`, every Carathéodory solution to the delayed
non-universal Cucker–Smale system has uniformly bounded spatial diameter on `[-τMax, ∞)` and
exponentially decaying velocity diameter. -/
theorem so_exponential_flocking {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψtilde : ℝ → ℝ} {τ : V → V → ℝ → ℝ} {T τMax αTilde : ℝ}
    {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hτMax : 0 < τMax) (hψ_cont : Continuous ψtilde) (hψ_pos : ∀ r : ℝ, 0 < ψtilde r)
    (hψ_bdd : BddAbove (Set.range ψtilde))
    (hψ_inf : Filter.Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, (minOnIcc ψtilde 0 r) ^ D.diam)
      Filter.atTop Filter.atTop)
    (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v) :
    (∃ dStar : ℝ, 0 < dStar ∧ ∀ t : ℝ, -τMax ≤ t → agentDiameter x t ≤ dStar) ∧
      (∃ mu : ℝ, 0 < mu ∧
        ∀ t : ℝ, 0 ≤ t →
          agentDiameter v t ≤
            agentIntervalDiam v (-τMax) 0 * Real.exp (-mu * (t - timePeriod D T τMax))) := by
  have hx_cont := (isSecondOrderSolution_iff.mp hsol).1
  obtain ⟨dStar, hd_pos, hd_bound⟩ := so_pos_diam_bounded hN hL hD hτMax hψ_cont hψ_pos hψ_bdd
    hψ_inf hPE hα_meas hα_bdd hτ hsol
  have hpos_bound : ∀ t : ℝ, -τMax ≤ t → agentDiameter x t ≤ dStar := fun t ht ↦ by
    have h1 := agentDiameter_le_soRunningMaxPosDiam hN hx_cont ⟨ht, le_rfl⟩
    have h2 := mul_nonneg hτMax.le (soVelInitNormBound_nonneg v τMax)
    have h3 := soPosInitOsc_nonneg x τMax
    linarith [hd_bound t ht]
  let phiHat : ℝ := minOnIcc ψtilde 0 dStar
  have hphi_pos : 0 < phiHat := by
    obtain ⟨u, _, hu⟩ := exists_mem_Icc_eq_minOnIcc hd_pos.le hψ_cont.continuousOn
    dsimp only [phiHat]; rw [← hu]; exact hψ_pos u
  have hphi_le_sup : phiHat ≤ influenceSup ψtilde :=
    (minOnIcc_le hψ_cont.continuousOn (Set.left_mem_Icc.mpr hd_pos.le)).trans
      (le_influenceSup hψ_bdd 0)
  let rho : ℝ := soCoeffStar D T τMax αTilde (influenceSup ψtilde) * phiHat ^ D.diam
  have hrho_eq : rho =
      stepShrinkage (Fintype.card V) (influenceSup ψtilde) phiHat T τMax αTilde D.diam D.diam := by
    dsimp only [rho]
    rw [stepShrinkage_def, soCoeffStar_def, mul_assoc, ← mul_pow]
    congr 1
    · congr 2; ring
    · congr 1; ring
  have hrho_Ioo : rho ∈ Set.Ioo 0 1 := by
    rw [hrho_eq]
    exact stepShrinkage_gamma_mem_Ioo hN (one_le_diam_of_stronglyConnected hN hD)
      hphi_pos hphi_le_sup hPE.2.1 (hPE.le_duration hN hD hα_meas hα_bdd) hτMax
  have hL_pos := timePeriod_pos D hPE.1.le hτMax
  have hphi_le_at : ∀ n : ℕ,
      phiHat ≤ soInfInfluenceAt ψtilde x v τMax (((n + 1 : ℕ) : ℝ) * timePeriod D T τMax) := by
    intro n
    have ht_ge : -τMax ≤ ((n + 1 : ℕ) : ℝ) * timePeriod D T τMax := by
      have : 0 ≤ ((n + 1 : ℕ) : ℝ) * timePeriod D T τMax := mul_nonneg (Nat.cast_nonneg _)
        hL_pos.le
      linarith
    rw [soInfInfluenceAt_def]
    exact minOnIcc_anti_interval (soInfRadius_nonneg x v hτMax.le _) le_rfl
      (hd_bound _ ht_ge) hψ_cont.continuousOn
  have hrho_le_Γ : ∀ n : ℕ, rho ≤ soShrinkage D ψtilde x v T τMax αTilde (n + 1) := fun n ↦ by
    rw [soShrinkage_eq_coeffStar_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hphi_pos.le (hphi_le_at n) D.diam)
      (soCoeffStar_pos hN D T τMax (influenceSup ψtilde) hPE.2.1).le
  have hF_step : ∀ n : ℕ,
      soVelPeriodDiam D T τMax v (n + 1) ≤ (1 - rho) * soVelPeriodDiam D T τMax v n := fun n ↦
    (soVelPeriodDiam_succ_le_shrink hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd hτ
      hsol n).trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (hrho_le_Γ n) 1)
        (soVelPeriodDiam_nonneg D T τMax v n))
  have hF_pow : ∀ n : ℕ,
      soVelPeriodDiam D T τMax v n ≤ (1 - rho) ^ n * soVelPeriodDiam D T τMax v 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      calc soVelPeriodDiam D T τMax v (k + 1)
          ≤ (1 - rho) * soVelPeriodDiam D T τMax v k := hF_step k
        _ ≤ (1 - rho) * ((1 - rho) ^ k * soVelPeriodDiam D T τMax v 0) :=
            mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hrho_Ioo.2.le)
        _ = (1 - rho) ^ (k + 1) * soVelPeriodDiam D T τMax v 0 := by ring
  let mu : ℝ := Real.log (1 / (1 - rho)) / timePeriod D T τMax
  have hmu_pos : 0 < mu :=
    div_pos (Real.log_pos ((one_lt_div (sub_pos.mpr hrho_Ioo.2)).mpr (by linarith [hrho_Ioo.1])))
      hL_pos
  have hF_exp : ∀ n : ℕ, soVelPeriodDiam D T τMax v n ≤
      soVelPeriodDiam D T τMax v 0 * Real.exp (-(n : ℝ) * mu * timePeriod D T τMax) := fun n ↦ by
    have hexp : Real.exp (-(n : ℝ) * mu * timePeriod D T τMax) = (1 - rho) ^ n := by
      dsimp only [mu]
      rw [one_div, Real.log_inv]
      have harg : -(n : ℝ) * (-Real.log (1 - rho) / timePeriod D T τMax) *
          timePeriod D T τMax = (n : ℝ) * Real.log (1 - rho) := by field_simp [hL_pos.ne']
      rw [harg, Real.exp_nat_mul, Real.exp_log (sub_pos.mpr hrho_Ioo.2)]
    rw [hexp, mul_comm]
    exact hF_pow n
  refine ⟨⟨dStar, hd_pos, hpos_bound⟩, mu, hmu_pos, fun t ht ↦ ?_⟩
  let n : ℕ := Nat.floor (t / timePeriod D T τMax)
  have hn_le : (n : ℝ) * timePeriod D T τMax ≤ t :=
    (le_div_iff₀ hL_pos).mp (Nat.floor_le (div_nonneg ht hL_pos.le))
  have ht_le : t ≤ ((n : ℝ) + 1) * timePeriod D T τMax :=
    ((div_lt_iff₀ hL_pos).mp (Nat.lt_floor_add_one (t / timePeriod D T τMax))).le
  have hdiam_le : agentDiameter v t ≤ soVelPeriodDiam D T τMax v n :=
    so_velDiameter_le_periodDiam hN hPE.1.le hsol hα_bdd hτ (fun r ↦ (hψ_pos r).le) hψ_bdd n t
      (by linarith)
  have hpow := hF_exp n
  rw [soVelPeriodDiam_zero_eq] at hpow
  have hexp_le : Real.exp (-(n : ℝ) * mu * timePeriod D T τMax) ≤
      Real.exp (-mu * (t - timePeriod D T τMax)) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiff : t - timePeriod D T τMax ≤ (n : ℝ) * timePeriod D T τMax := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff hmu_pos.le
    linarith
  exact hdiam_le.trans (hpow.trans (mul_le_mul_of_nonneg_left hexp_le
    (agentIntervalDiam_nonneg v (-τMax) 0)))

/-- Equivalence helper for improper-integral divergence: if `(minOnIcc ψtilde 0 ·)^k` is not
integrable on `Set.Ici 0`, its definite integrals `∫ r in 0..R, ...` diverge to `+∞`. -/
theorem tendsto_integral_minOnIcc_atTop_of_not_integrableOn {ψtilde : ℝ → ℝ}
    (hψ_cont : Continuous ψtilde) (hψ_pos : ∀ r : ℝ, 0 < ψtilde r) (k : ℕ)
    (hnot : ¬ IntegrableOn (fun r : ℝ ↦ (minOnIcc ψtilde 0 r) ^ k) (Set.Ici 0)) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, (minOnIcc ψtilde 0 r) ^ k)
      Filter.atTop Filter.atTop := by
  let g : ℝ → ℝ := fun r ↦ (minOnIcc ψtilde 0 r) ^ k
  have hnot_ioi : ¬ IntegrableOn g (Set.Ioi 0) := fun hi ↦
    hnot ((integrableOn_Ici_iff_integrableOn_Ioi).mpr hi)
  have hmono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → ∫ r in (0 : ℝ)..a, g r ≤ ∫ r in (0 : ℝ)..b, g r :=
    fun ha hab ↦ intervalIntegral.integral_mono_interval le_rfl ha hab
      (Filter.Eventually.of_forall (minOnIcc_pow_nonneg hψ_cont hψ_pos k))
      (intervalIntegrable_minOnIcc_pow hψ_cont hψ_pos k le_rfl (ha.trans hab))
  rw [Filter.tendsto_atTop_atTop]
  intro C
  by_contra! hbad
  have hle_all : ∀ R : ℝ, 0 ≤ R → ∫ r in (0 : ℝ)..R, g r ≤ C := fun R hR ↦ by
    obtain ⟨R', hRR', hlt⟩ := hbad R
    exact (hmono hR hRR').trans hlt.le
  have hbdd : IntegrableOn g (Set.Ioi 0) :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded (b := fun R : ℝ ↦ R) C 0
      (fun R ↦ by
        rcases le_total 0 R with hR | hR
        · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp
            (intervalIntegrable_minOnIcc_pow hψ_cont hψ_pos k le_rfl hR)
        · rw [Set.Ioc_eq_empty (not_lt_of_ge hR)]; exact integrableOn_empty)
      Filter.tendsto_id (Filter.eventually_atTop.mpr ⟨0, fun R hR ↦ by
        have h_eq : ∫ r in (0 : ℝ)..R, ‖g r‖ = ∫ r in (0 : ℝ)..R, g r := by
          refine intervalIntegral.integral_congr fun r _ ↦ ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (minOnIcc_pow_nonneg hψ_cont hψ_pos k r)]
        rw [h_eq]
        exact hle_all R hR⟩)
  exact hnot_ioi hbdd

/-- Second-order exponential flocking stated with `¬ IntegrableOn` in place of the improper
integral limit `Filter.Tendsto (fun R ↦ ∫ r in 0..R, ...) atTop atTop`. -/
theorem so_exponential_flocking_of_not_integrableOn {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψtilde : ℝ → ℝ} {τ : V → V → ℝ → ℝ} {T τMax αTilde : ℝ}
    {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hτMax : 0 < τMax) (hψ_cont : Continuous ψtilde) (hψ_pos : ∀ r : ℝ, 0 < ψtilde r)
    (hψ_bdd : BddAbove (Set.range ψtilde))
    (hψ_not_int : ¬ IntegrableOn (fun r : ℝ ↦ (minOnIcc ψtilde 0 r) ^ D.diam) (Set.Ici 0))
    (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v) :
    (∃ dStar : ℝ, 0 < dStar ∧ ∀ t : ℝ, -τMax ≤ t → agentDiameter x t ≤ dStar) ∧
      (∃ mu : ℝ, 0 < mu ∧
        ∀ t : ℝ, 0 ≤ t →
          agentDiameter v t ≤
            agentIntervalDiam v (-τMax) 0 * Real.exp (-mu * (t - timePeriod D T τMax))) :=
  so_exponential_flocking hN hL hD hτMax hψ_cont hψ_pos hψ_bdd
    (tendsto_integral_minOnIcc_atTop_of_not_integrableOn hψ_cont hψ_pos D.diam hψ_not_int)
    hPE hα_meas hα_bdd hτ hsol

/-- Remark on nonincreasing universal interaction (`D.diam = 1`, `ψtilde` antitone on `[0, ∞)`):
`\int_0^\infty ψtilde(t) dt = +\infty` suffices directly for second-order exponential flocking. -/
theorem so_exponential_flocking_antitone_universal {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψtilde : ℝ → ℝ} {τ : V → V → ℝ → ℝ} {T τMax αTilde : ℝ}
    {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hdiam : D.diam = 1) (hτMax : 0 < τMax)
    (hψ_cont : Continuous ψtilde) (hψ_pos : ∀ r : ℝ, 0 < ψtilde r)
    (hψ_bdd : BddAbove (Set.range ψtilde)) (hψ_anti : AntitoneOn ψtilde (Set.Ici 0))
    (hψ_inf : Filter.Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, ψtilde r)
      Filter.atTop Filter.atTop)
    (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v) :
    (∃ dStar : ℝ, 0 < dStar ∧ ∀ t : ℝ, -τMax ≤ t → agentDiameter x t ≤ dStar) ∧
      (∃ mu : ℝ, 0 < mu ∧
        ∀ t : ℝ, 0 ≤ t →
          agentDiameter v t ≤
            agentIntervalDiam v (-τMax) 0 * Real.exp (-mu * (t - timePeriod D T τMax))) := by
  have hinf' : Filter.Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, (minOnIcc ψtilde 0 r) ^ D.diam)
      Filter.atTop Filter.atTop := by
    refine hψ_inf.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hR] at hr
    have hmin : minOnIcc ψtilde 0 r = ψtilde r := by
      rw [minOnIcc_def]
      exact le_antisymm
        (csInf_le (isCompact_Icc.image_of_continuousOn hψ_cont.continuousOn).bddBelow
          ⟨r, Set.right_mem_Icc.mpr hr.1, rfl⟩)
        (le_csInf ((Set.nonempty_Icc.mpr hr.1).image ψtilde)
          fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ hψ_anti hs.1 hr.1 hs.2)
    rw [hmin, hdiam, pow_one]
  exact so_exponential_flocking hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hinf' hPE hα_meas hα_bdd
    hτ hsol

/-- Asymptotic flocking (`soExhibitsAsymptoticFlocking`) deduced from `so_exponential_flocking`. -/
theorem soExhibitsAsymptoticFlocking_of_solution {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψtilde : ℝ → ℝ} {τ : V → V → ℝ → ℝ} {T τMax αTilde : ℝ}
    {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hτMax : 0 < τMax) (hψ_cont : Continuous ψtilde) (hψ_pos : ∀ r : ℝ, 0 < ψtilde r)
    (hψ_bdd : BddAbove (Set.range ψtilde))
    (hψ_inf : Filter.Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, (minOnIcc ψtilde 0 r) ^ D.diam)
      Filter.atTop Filter.atTop)
    (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v) :
    soExhibitsAsymptoticFlocking x v τMax := by
  obtain ⟨hpos, mu, hmu_pos, hvel⟩ := so_exponential_flocking hN hL hD hτMax hψ_cont hψ_pos
    hψ_bdd hψ_inf hPE hα_meas hα_bdd hτ hsol
  have hbot : Tendsto (fun t : ℝ ↦ -mu * (t - timePeriod D T τMax)) atTop atBot := by
    rw [tendsto_atBot]
    intro b
    rw [eventually_atTop]
    refine ⟨timePeriod D T τMax - b / mu, fun t ht ↦ ?_⟩
    have hmul : mu * (timePeriod D T τMax - t) ≤ mu * (b / mu) :=
      mul_le_mul_of_nonneg_left (by linarith) hmu_pos.le
    rw [mul_div_cancel₀ _ hmu_pos.ne'] at hmul
    linarith
  have hupper : Tendsto (fun t : ℝ ↦
      agentIntervalDiam v (-τMax) 0 * Real.exp (-mu * (t - timePeriod D T τMax)))
        atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hbot).const_mul (agentIntervalDiam v (-τMax) 0)
  rw [soExhibitsAsymptoticFlocking_iff]
  exact ⟨hpos, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall (agentDiameter_nonneg v)) (eventually_atTop.mpr ⟨0, hvel⟩)⟩

end MainFlocking

/-! ### Concrete non-degenerate intended-domain witness -/

section ConcreteWitness

/-- Bidirectional 3-vertex path digraph `0 ↔ 1 ↔ 2` on `Fin 3` (loopless, strongly connected,
non-universal with `¬ Adj 0 2` and `diam = 2`). -/
def soWitnessDigraph : Digraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)

/-- Definitional unfolding of `soWitnessDigraph`. -/
lemma soWitnessDigraph_def (i j : Fin 3) :
    soWitnessDigraph.Adj i j =
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) := rfl

private lemma soWitnessDigraph_isLoopless : soWitnessDigraph.IsLoopless := by
  intro i hi; fin_cases i <;> simp [soWitnessDigraph_def] at hi

private lemma soWitnessDigraph_isStronglyConnected : soWitnessDigraph.IsStronglyConnected := by
  intro i j
  have h01 : soWitnessDigraph.Adj 0 1 := by simp [soWitnessDigraph_def]
  have h10 : soWitnessDigraph.Adj 1 0 := by simp [soWitnessDigraph_def]
  have h12 : soWitnessDigraph.Adj 1 2 := by simp [soWitnessDigraph_def]
  have h21 : soWitnessDigraph.Adj 2 1 := by simp [soWitnessDigraph_def]
  fin_cases i <;> fin_cases j
  · exact .refl
  · exact .single h01
  · exact (Relation.ReflTransGen.single h01).tail h12
  · exact .single h10
  · exact .refl
  · exact .single h12
  · exact (Relation.ReflTransGen.single h21).tail h10
  · exact .single h21
  · exact .refl

private lemma soWitnessDigraph_diam : soWitnessDigraph.diam = 2 := by
  have hsc := soWitnessDigraph_isStronglyConnected
  have hle : soWitnessDigraph.diam ≤ 2 := by
    simpa using diam_le_card_sub_one hsc
  have hd02_ne0 : soWitnessDigraph.dist 0 2 ≠ 0 :=
    hsc.dist_eq_zero_iff.not.mpr (by decide)
  have hd02_ne1 : soWitnessDigraph.dist 0 2 ≠ 1 := by
    intro h1
    have hadj := (hsc.dist_eq_one_iff.mp h1).1
    simp [soWitnessDigraph_def] at hadj
  have hge : 2 ≤ soWitnessDigraph.dist 0 2 := by omega
  exact le_antisymm hle (hge.trans (hsc.dist_le_diam 0 2))

/-- Periodically vanishing persistent-excitation weight `(1 + cos(8πt)) / 2`. -/
noncomputable def soWitnessAlpha : Fin 3 → Fin 3 → ℝ → ℝ :=
  fun _ _ t ↦ (1 + Real.cos (8 * Real.pi * t)) / 2

/-- Definitional unfolding of `soWitnessAlpha`. -/
lemma soWitnessAlpha_def (i j : Fin 3) (t : ℝ) :
    soWitnessAlpha i j t = (1 + Real.cos (8 * Real.pi * t)) / 2 := rfl

/-- Constant unit influence function `ψtilde ≡ 1`. -/
def soWitnessPsi : ℝ → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `soWitnessPsi`. -/
lemma soWitnessPsi_def (r : ℝ) : soWitnessPsi r = 1 := rfl

/-- Constant delay `τᵢⱼ(t) ≡ 1 / 8`. -/
noncomputable def soWitnessTau : Fin 3 → Fin 3 → ℝ → ℝ := fun _ _ _ ↦ 1 / 8

/-- Definitional unfolding of `soWitnessTau`. -/
lemma soWitnessTau_def (i j : Fin 3) (t : ℝ) : soWitnessTau i j t = 1 / 8 := rfl

/-- Smooth strictly positive decaying velocity profile `exp(-t/4 - sin(8πt)/(32π))`. -/
noncomputable def soWitnessProfile (t : ℝ) : ℝ :=
  Real.exp (-t / 4 - Real.sin (8 * Real.pi * t) / (32 * Real.pi))

/-- Definitional unfolding of `soWitnessProfile`. -/
lemma soWitnessProfile_def (t : ℝ) :
    soWitnessProfile t = Real.exp (-t / 4 - Real.sin (8 * Real.pi * t) / (32 * Real.pi)) := rfl

/-- Antisymmetric 3-agent velocity trajectory for the `P₃` second-order witness. -/
noncomputable def soWitnessVel : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)
  | 0, t => soWitnessProfile t • EuclideanSpace.single (0 : Fin 2) 1
  | 1, _ => 0
  | 2, t => (-soWitnessProfile t) • EuclideanSpace.single (0 : Fin 2) 1

/-- Velocity of agent `0` in `soWitnessVel`. -/
lemma soWitnessVel_zero (t : ℝ) :
    soWitnessVel 0 t = soWitnessProfile t • EuclideanSpace.single (0 : Fin 2) 1 := rfl

/-- Velocity of agent `1` in `soWitnessVel`. -/
lemma soWitnessVel_one (t : ℝ) : soWitnessVel 1 t = 0 := rfl

/-- Velocity of agent `2` in `soWitnessVel`. -/
lemma soWitnessVel_two (t : ℝ) :
    soWitnessVel 2 t = (-soWitnessProfile t) • EuclideanSpace.single (0 : Fin 2) 1 := rfl

private noncomputable def witnessSOVelDeriv : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)
  | 0, t => (-((1 + Real.cos (8 * Real.pi * t)) / 4) * soWitnessProfile t) •
      EuclideanSpace.single (0 : Fin 2) 1
  | 1, _ => 0
  | 2, t => (((1 + Real.cos (8 * Real.pi * t)) / 4) * soWitnessProfile t) •
      EuclideanSpace.single (0 : Fin 2) 1

/-- Integrated 3-agent position trajectory for the `P₃` second-order witness. -/
noncomputable def soWitnessPos : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)
  | 0, t => (∫ s in (0 : ℝ)..t, soWitnessProfile s) • EuclideanSpace.single (0 : Fin 2) 1
  | 1, _ => 0
  | 2, t => (-(∫ s in (0 : ℝ)..t, soWitnessProfile s)) • EuclideanSpace.single (0 : Fin 2) 1

/-- Position of agent `0` in `soWitnessPos`. -/
lemma soWitnessPos_zero (t : ℝ) :
    soWitnessPos 0 t =
      (∫ s in (0 : ℝ)..t, soWitnessProfile s) • EuclideanSpace.single (0 : Fin 2) 1 := rfl

/-- Position of agent `1` in `soWitnessPos`. -/
lemma soWitnessPos_one (t : ℝ) : soWitnessPos 1 t = 0 := rfl

/-- Position of agent `2` in `soWitnessPos`. -/
lemma soWitnessPos_two (t : ℝ) :
    soWitnessPos 2 t =
      (-(∫ s in (0 : ℝ)..t, soWitnessProfile s)) • EuclideanSpace.single (0 : Fin 2) 1 := rfl

/-- Persistent excitation for `soWitnessAlpha` with `T = 1 / 4` and `α̃ = 1 / 8`. -/
theorem soWitnessAlpha_pe :
    PersistenceExcitation soWitnessDigraph soWitnessAlpha (1 / 4) (1 / 8) := by
  refine ⟨by norm_num, by norm_num, fun i j _ t _ ↦ ?_⟩
  let F : ℝ → ℝ := fun s ↦ s / 2 + Real.sin (8 * Real.pi * s) / (16 * Real.pi)
  have hderiv : ∀ s ∈ Set.uIcc t (t + 1 / 4), HasDerivAt F (soWitnessAlpha i j s) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) s := (hasDerivAt_id s).div_const 2
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.sin (8 * Real.pi * u))
        (Real.cos (8 * Real.pi * s) * (8 * Real.pi)) s := by
      simpa using ((hasDerivAt_id s).const_mul (8 * Real.pi)).sin
    have h3 : HasDerivAt (fun u : ℝ ↦ Real.sin (8 * Real.pi * u) / (16 * Real.pi))
        (Real.cos (8 * Real.pi * s) * (8 * Real.pi) / (16 * Real.pi)) s :=
      h2.div_const (16 * Real.pi)
    convert h1.add h3 using 1
    rw [soWitnessAlpha_def]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  have hint : IntervalIntegrable (soWitnessAlpha i j) volume t (t + 1 / 4) :=
    (Continuous.div_const (continuous_const.add (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))) 2).intervalIntegrable t (t + 1 / 4)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have hsin : Real.sin (8 * Real.pi * (t + 1 / 4)) = Real.sin (8 * Real.pi * t) := by
    rw [show 8 * Real.pi * (t + 1 / 4) = 8 * Real.pi * t + 2 * Real.pi by ring]
    exact Real.sin_add_two_pi (8 * Real.pi * t)
  rw [hsin]
  linarith

private lemma soWitnessProfile_continuous : Continuous soWitnessProfile := by
  have heq : soWitnessProfile =
      fun t ↦ Real.exp (-t / 4 - Real.sin (8 * Real.pi * t) / (32 * Real.pi)) :=
    funext soWitnessProfile_def
  rw [heq]
  exact Real.continuous_exp.comp ((continuous_neg.div_const 4).sub
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const _))

private lemma soWitnessProfile_hasDerivAt (t : ℝ) :
    HasDerivAt soWitnessProfile
      (-((1 + Real.cos (8 * Real.pi * t)) / 4) * soWitnessProfile t) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -u / 4) (-1 / 4) t := (hasDerivAt_id t).neg.div_const 4
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.sin (8 * Real.pi * u) / (32 * Real.pi))
      (Real.cos (8 * Real.pi * t) * (8 * Real.pi) / (32 * Real.pi)) t := by
    simpa using ((hasDerivAt_id t).const_mul (8 * Real.pi)).sin.div_const (32 * Real.pi)
  have hexp : HasDerivAt
      (fun u ↦ Real.exp (-u / 4 - Real.sin (8 * Real.pi * u) / (32 * Real.pi)))
      (Real.exp (-t / 4 - Real.sin (8 * Real.pi * t) / (32 * Real.pi)) *
        (-1 / 4 - Real.cos (8 * Real.pi * t) * (8 * Real.pi) / (32 * Real.pi))) t :=
    (h1.sub h2).exp
  have heq : (fun u ↦ Real.exp (-u / 4 - Real.sin (8 * Real.pi * u) / (32 * Real.pi))) =
      soWitnessProfile := funext fun u ↦ (soWitnessProfile_def u).symm
  rw [heq, ← soWitnessProfile_def] at hexp
  refine hexp.congr_deriv ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

private lemma soWitnessPos_continuous (i : Fin 3) : Continuous (soWitnessPos i) := by
  have hc_int : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, soWitnessProfile s := by
    rw [continuous_iff_continuousAt]
    intro t
    have hint : IntervalIntegrable soWitnessProfile volume 0 t :=
      soWitnessProfile_continuous.intervalIntegrable 0 t
    exact (intervalIntegral.integral_hasDerivAt_right hint
      (soWitnessProfile_continuous.stronglyMeasurableAtFilter volume (nhds t))
      soWitnessProfile_continuous.continuousAt).continuousAt
  fin_cases i
  · exact hc_int.smul continuous_const
  · exact continuous_const
  · exact hc_int.neg.smul continuous_const

private lemma soWitnessVel_continuous (i : Fin 3) : Continuous (soWitnessVel i) := by
  fin_cases i
  · exact soWitnessProfile_continuous.smul continuous_const
  · exact continuous_const
  · exact soWitnessProfile_continuous.neg.smul continuous_const

private lemma witnessSOVelDeriv_continuous (i : Fin 3) : Continuous (witnessSOVelDeriv i) := by
  have hcos : Continuous fun t : ℝ ↦ (1 + Real.cos (8 * Real.pi * t)) / 4 :=
    (continuous_const.add (Real.continuous_cos.comp (continuous_const.mul continuous_id))).div_const
      4
  fin_cases i
  · exact (hcos.neg.mul soWitnessProfile_continuous).smul continuous_const
  · exact continuous_const
  · exact (hcos.mul soWitnessProfile_continuous).smul continuous_const

private lemma soWitnessPos_hasDerivAt (i : Fin 3) (t : ℝ) :
    HasDerivAt (soWitnessPos i) (soWitnessVel i t) t := by
  have hint : IntervalIntegrable soWitnessProfile volume 0 t :=
    soWitnessProfile_continuous.intervalIntegrable 0 t
  have hFTC := intervalIntegral.integral_hasDerivAt_right hint
    (soWitnessProfile_continuous.stronglyMeasurableAtFilter volume (nhds t))
    soWitnessProfile_continuous.continuousAt
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
  · have heq : soWitnessPos 0 =
        fun u ↦ (∫ s in (0 : ℝ)..u, soWitnessProfile s) • EuclideanSpace.single (0 : Fin 2) 1 := rfl
    rw [heq, soWitnessVel_zero]
    exact hFTC.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  · exact hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))
  · have heq : soWitnessPos 2 =
        fun u ↦ (-(∫ s in (0 : ℝ)..u, soWitnessProfile s)) • EuclideanSpace.single (0 : Fin 2) 1 :=
      rfl
    rw [heq, soWitnessVel_two]
    exact hFTC.neg.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

private lemma soWitnessVel_hasDerivAt (i : Fin 3) (t : ℝ) :
    HasDerivAt (soWitnessVel i) (witnessSOVelDeriv i t) t := by
  have hprof := soWitnessProfile_hasDerivAt t
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
  · have heq : soWitnessVel 0 = fun u ↦ soWitnessProfile u • EuclideanSpace.single (0 : Fin 2) 1 :=
      rfl
    rw [heq]; exact hprof.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  · exact hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))
  · have heq : soWitnessVel 2 =
        fun u ↦ (-soWitnessProfile u) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := rfl
    rw [heq]
    refine (hprof.neg.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).congr_deriv ?_
    simp [witnessSOVelDeriv]

private lemma soWitnessVel_rhs_eq (i : Fin 3) (t : ℝ) :
    cuckerSmaleVelRHS soWitnessDigraph soWitnessAlpha soWitnessPsi soWitnessTau
      soWitnessPos soWitnessVel i t = witnessSOVelDeriv i t := by
  have h01 : soWitnessDigraph.Adj 0 1 := by simp [soWitnessDigraph_def]
  have h02 : ¬ soWitnessDigraph.Adj 0 2 := by simp [soWitnessDigraph_def]
  have h10 : soWitnessDigraph.Adj 1 0 := by simp [soWitnessDigraph_def]
  have h12 : soWitnessDigraph.Adj 1 2 := by simp [soWitnessDigraph_def]
  have h20 : ¬ soWitnessDigraph.Adj 2 0 := by simp [soWitnessDigraph_def]
  have h21 : soWitnessDigraph.Adj 2 1 := by simp [soWitnessDigraph_def]
  have hcard : ((Fintype.card (Fin 3) : ℝ) - 1) = 2 := by norm_num
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
  · rw [cuckerSmaleVelRHS_def, alignmentRHS_def, Fin.sum_univ_three]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Fin.isValue, Fin.reduceEq, not_false_eq_true,
      chiIndicator_of_adj h01, one_mul, chiIndicator_of_not_adj h02, zero_mul, zero_smul, zero_add,
      add_zero, commRateSO_def, soWitnessPsi_def, hcard, soWitnessVel_one, soWitnessVel_zero,
      zero_sub, smul_neg, soWitnessAlpha_def, witnessSOVelDeriv, smul_smul]
    rw [← neg_smul]
    congr 1; ring
  · rw [cuckerSmaleVelRHS_def, alignmentRHS_def, Fin.sum_univ_three]
    simp only [ne_eq, Fin.isValue, Fin.reduceEq, not_false_eq_true, chiIndicator_of_adj h10,
      one_mul, chiIndicator_of_adj h12, not_true_eq_false, ↓reduceIte, add_zero, commRateSO_def,
      soWitnessPsi_def, hcard, soWitnessTau_def, soWitnessAlpha_def, soWitnessVel_zero,
      soWitnessVel_one, soWitnessVel_two, sub_zero, witnessSOVelDeriv]
    module
  · rw [cuckerSmaleVelRHS_def, alignmentRHS_def, Fin.sum_univ_three]
    simp only [ne_eq, Fin.isValue, Fin.reduceEq, not_false_eq_true, chiIndicator_of_not_adj h20,
      zero_mul, zero_smul, ↓reduceIte, chiIndicator_of_adj h21, one_mul, not_true_eq_false,
      zero_add, add_zero, commRateSO_def, soWitnessPsi_def, hcard, soWitnessVel_one,
      soWitnessVel_two, zero_sub, neg_smul, neg_neg, soWitnessAlpha_def, witnessSOVelDeriv,
      smul_smul]
    congr 1; ring

/-- Verification that `(soWitnessPos, soWitnessVel)` is a genuine Carathéodory solution to the
second-order Cucker–Smale system on `soWitnessDigraph`. -/
theorem soWitness_sol :
    IsSecondOrderSolution soWitnessDigraph soWitnessAlpha soWitnessPsi soWitnessTau (1 / 8)
      soWitnessPos soWitnessVel soWitnessPos soWitnessVel := by
  rw [isSecondOrderSolution_iff]
  refine ⟨fun i ↦ (soWitnessPos_continuous i).continuousOn,
    fun i ↦ (soWitnessVel_continuous i).continuousOn,
    fun i b _ ↦ ?_, fun i b _ ↦ ?_, fun _ _ _ ↦ ⟨rfl, rfl⟩,
    fun i ↦ Filter.Eventually.of_forall fun t _ ↦ soWitnessPos_hasDerivAt i t,
    fun i ↦ Filter.Eventually.of_forall fun t _ ↦ ?_⟩
  · exact ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (s := ∅) (soWitnessPos_continuous i).continuousOn Set.countable_empty
      (fun t _ ↦ soWitnessPos_hasDerivAt i t) ((soWitnessVel_continuous i).intervalIntegrable 0 b)
  · exact ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (s := ∅) (soWitnessVel_continuous i).continuousOn Set.countable_empty
      (fun t _ ↦ soWitnessVel_hasDerivAt i t)
      ((witnessSOVelDeriv_continuous i).intervalIntegrable 0 b)
  · rw [soWitnessVel_rhs_eq]; exact soWitnessVel_hasDerivAt i t

/-- Concrete non-degenerate intended-domain witness on the non-universal 3-vertex path
`soWitnessDigraph` (`0 ↔ 1 ↔ 2`) in `ℝ²` with delayed communication (`τ = 1/8`, `T = 1/4`,
`L = 7/8 < 1`), vanishing persistent-excitation weights `α(t) = (1 + cos(8πt)) / 2`
(`α(1/8) = 0`), and strictly non-constant smooth velocities: `0 < agentDiameter v t` for every
`t`, `0 < F₀`, the trajectory solves the second-order Cucker–Smale system, exhibits asymptotic
flocking, and satisfies the exponential decay and spatial diameter bounds. -/
theorem so_pathFinThree_flocking_witness :
    soWitnessDigraph.IsLoopless ∧ soWitnessDigraph.IsStronglyConnected ∧
      soWitnessDigraph.diam = 2 ∧ ¬ soWitnessDigraph.Adj 0 2 ∧
      PersistenceExcitation soWitnessDigraph soWitnessAlpha (1 / 4) (1 / 8) ∧
      soWitnessAlpha 0 1 (1 / 8) = 0 ∧
      0 < soVelPeriodDiam soWitnessDigraph (1 / 4) (1 / 8) soWitnessVel 0 ∧
      (∀ t : ℝ, 0 < agentDiameter soWitnessVel t) ∧
      IsSecondOrderSolution soWitnessDigraph soWitnessAlpha soWitnessPsi soWitnessTau (1 / 8)
        soWitnessPos soWitnessVel soWitnessPos soWitnessVel ∧
      soExhibitsAsymptoticFlocking soWitnessPos soWitnessVel (1 / 8) ∧
      ((∃ dStar : ℝ, 0 < dStar ∧
          ∀ t : ℝ, -(1 / 8 : ℝ) ≤ t → agentDiameter soWitnessPos t ≤ dStar) ∧
        (∃ mu : ℝ, 0 < mu ∧ ∀ t : ℝ, 0 ≤ t →
          agentDiameter soWitnessVel t ≤
            agentIntervalDiam soWitnessVel (-(1 / 8 : ℝ)) 0 *
              Real.exp (-mu * (t - timePeriod soWitnessDigraph (1 / 4) (1 / 8))))) := by
  have hL := soWitnessDigraph_isLoopless
  have hD := soWitnessDigraph_isStronglyConnected
  have hdiam := soWitnessDigraph_diam
  have hnonuniv : ¬ soWitnessDigraph.Adj 0 2 := by simp [soWitnessDigraph_def]
  have halpha_zero : soWitnessAlpha 0 1 (1 / 8) = 0 := by
    rw [soWitnessAlpha_def, show 8 * Real.pi * (1 / 8 : ℝ) = Real.pi by ring, Real.cos_pi]
    norm_num
  have hdiam_v : ∀ t : ℝ, 0 < agentDiameter soWitnessVel t := fun t ↦ by
    have hle := norm_sub_le_agentDiameter soWitnessVel t 0 2
    have hdiff : soWitnessVel 0 t - soWitnessVel 2 t =
        (2 * soWitnessProfile t) • EuclideanSpace.single (0 : Fin 2) 1 := by
      rw [soWitnessVel_zero, soWitnessVel_two, neg_smul, sub_neg_eq_add, ← add_smul]
      ring_nf
    have hprof_pos : 0 < 2 * soWitnessProfile t := mul_pos two_pos (Real.exp_pos _)
    rw [hdiff, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_pos hprof_pos] at hle
    exact hprof_pos.trans_le hle
  have hF0_pos : 0 < soVelPeriodDiam soWitnessDigraph (1 / 4) (1 / 8) soWitnessVel 0 := by
    have hle := norm_sub_le_agentIntervalDiam (a := -(1 / 8 : ℝ)) (b := (0 : ℝ))
      (fun i ↦ (soWitnessVel_continuous i).continuousOn) (0 : Fin 3) (2 : Fin 3)
      (r := 0) (s := 0) (by norm_num) (by norm_num)
    have hdiff0 : soWitnessVel 0 0 - soWitnessVel 2 0 =
        (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 := by
      rw [soWitnessVel_zero, soWitnessVel_two, soWitnessProfile_def]
      simp only [neg_zero, zero_div, mul_zero, Real.sin_zero, sub_self, Real.exp_zero,
        one_smul, neg_smul, sub_neg_eq_add]
      rw [← two_smul ℝ]
    rw [hdiff0, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (by norm_num)] at hle
    rw [soVelPeriodDiam_zero_eq]
    linarith
  have hN : 2 ≤ Fintype.card (Fin 3) := by decide
  have hτMax : (0 : ℝ) < 1 / 8 := by norm_num
  have hψ_cont : Continuous soWitnessPsi := continuous_const
  have hψ_pos : ∀ r : ℝ, 0 < soWitnessPsi r := fun _ ↦ zero_lt_one
  have hψ_bdd : BddAbove (Set.range soWitnessPsi) := ⟨1, by rintro _ ⟨_, rfl⟩; rfl⟩
  have hψ_inf : Filter.Tendsto (fun R : ℝ ↦
      ∫ r in (0 : ℝ)..R, (minOnIcc soWitnessPsi 0 r) ^ soWitnessDigraph.diam)
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_id.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    have hcon : ∫ r in (0 : ℝ)..R, (minOnIcc soWitnessPsi 0 r) ^ soWitnessDigraph.diam =
        ∫ _ in (0 : ℝ)..R, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hR] at hr
      obtain ⟨u, _, hu⟩ := exists_mem_Icc_eq_minOnIcc hr.1 hψ_cont.continuousOn
      have h1 : soWitnessPsi u = 1 := rfl
      rw [← hu, h1, one_pow]
    rw [hcon, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    rfl
  have hα_meas : ∀ i j : Fin 3,
      AEStronglyMeasurable (soWitnessAlpha i j) (volume.restrict (Set.Ici 0)) := fun _ _ ↦
    (Continuous.div_const (continuous_const.add (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))) 2).aestronglyMeasurable
  have hα_bdd : ∀ i j : Fin 3, ∀ t : ℝ, 0 ≤ t → soWitnessAlpha i j t ∈ Set.Icc 0 1 :=
    fun _ _ t _ ↦ by
      rw [soWitnessAlpha_def]
      exact ⟨by linarith [Real.neg_one_le_cos (8 * Real.pi * t)],
        by linarith [Real.cos_le_one (8 * Real.pi * t)]⟩
  have hτ_bdd : ∀ i j : Fin 3, ∀ t : ℝ, 0 ≤ t → soWitnessTau i j t ∈ Set.Icc 0 (1 / 8 : ℝ) :=
    fun _ _ _ _ ↦ by rw [soWitnessTau_def]; norm_num
  refine ⟨hL, hD, hdiam, hnonuniv, soWitnessAlpha_pe, halpha_zero, hF0_pos, hdiam_v,
    soWitness_sol,
    soExhibitsAsymptoticFlocking_of_solution hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hψ_inf
      soWitnessAlpha_pe hα_meas hα_bdd hτ_bdd soWitness_sol,
    so_exponential_flocking hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hψ_inf
      soWitnessAlpha_pe hα_meas hα_bdd hτ_bdd soWitness_sol⟩

end ConcreteWitness

end CuckerSmaleNonUniversal
