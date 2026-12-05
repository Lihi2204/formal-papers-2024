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

public import Papers.arxiv_2407_06647.Models

import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Second-Order Alignment Observables and A Priori Bounds

Initial velocity and position bounds, directional inner-product extrema, period velocity diameters,
and a priori velocity, monotonicity, and delayed position-difference estimates for the delayed
non-universal second-order Cucker–Smale system.

## Main declarations

- **Initial observables**: `CuckerSmaleNonUniversal.soVelInitNormBound`,
  `CuckerSmaleNonUniversal.soPosInitOsc`.
- **Directional velocity extrema and period diameters**:
  `CuckerSmaleNonUniversal.soInnerMin`, `CuckerSmaleNonUniversal.soInnerMax`,
  `CuckerSmaleNonUniversal.soInnerMinAt`, `CuckerSmaleNonUniversal.soInnerMaxAt`,
  `CuckerSmaleNonUniversal.soVelPeriodDiam`.
- **A priori velocity and delayed-position bounds**:
  `CuckerSmaleNonUniversal.so_vel_inner_bounds_from_step`,
  `CuckerSmaleNonUniversal.so_vel_inner_bounds_zero`,
  `CuckerSmaleNonUniversal.so_vel_norm_sub_le_periodDiam`,
  `CuckerSmaleNonUniversal.so_velDiameter_le_periodDiam`,
  `CuckerSmaleNonUniversal.soVelPeriodDiam_succ_le`,
  `CuckerSmaleNonUniversal.so_vel_norm_le_initNormBound`,
  `CuckerSmaleNonUniversal.so_pos_sub_eq_integral`,
  `CuckerSmaleNonUniversal.so_pos_sub_le_integral_vel`,
  `CuckerSmaleNonUniversal.so_pos_diff_sub_le_integral_vel_diff`,
  `CuckerSmaleNonUniversal.so_pos_sub_le_mul_velInitNormBound`,
  `CuckerSmaleNonUniversal.so_norm_pos_sub_delayed_le`.

## Source correspondence

- C. Cicolani, E. Continelli, C. Pignotti, *First and second-order Cucker-Smale models with
  non-universal interaction, time delay and communication failures* (2024), Section 3 and
  Subsection 3.1: `\eqref{C0}`, `\eqref{MX}`, Definition `\ref{quantcs}`,
  Lemma `\ref{L1cs}` (`\eqref{scalprcs}`), Definition `\ref{Dncs}`,
  Lemma `\ref{lemmadiamcs}` (`\eqref{diamcs}`), `\eqref{diamcs2}`, `\eqref{decreasing}`,
  Lemma `\ref{L3cs}` (`\eqref{boundsolcs}`), and the delayed position-difference lemma
  (`\eqref{dist}`, `\eqref{split}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace CuckerSmaleNonUniversal

open MeasureTheory Set
open scoped InnerProductSpace

/-! ### Initial bounds and period velocity observables -/

section Observables

variable {V : Type*} {d : ℕ}

/-- Initial maximum velocity norm `C₀^V = max_i max_{s ∈ [-τ, 0]} ‖vᵢ(s)‖`. -/
noncomputable def soVelInitNormBound (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (τMax : ℝ) : ℝ :=
  agentNormBoundOn v (-τMax) 0

lemma soVelInitNormBound_def (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (τMax : ℝ) :
    soVelInitNormBound v τMax = agentNormBoundOn v (-τMax) 0 := rfl

/-- Nonnegativity of `soVelInitNormBound`. -/
theorem soVelInitNormBound_nonneg (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (τMax : ℝ) :
    0 ≤ soVelInitNormBound v τMax := agentNormBoundOn_nonneg v (-τMax) 0

/-- Initial position self-oscillation `M₀^X = max_i max_{r, s ∈ [-τ, 0]} ‖xᵢ(r) - xᵢ(s)‖`. -/
noncomputable def soPosInitOsc (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (τMax : ℝ) : ℝ :=
  agentSelfOscOn x (-τMax) 0

lemma soPosInitOsc_def (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (τMax : ℝ) :
    soPosInitOsc x τMax = agentSelfOscOn x (-τMax) 0 := rfl

/-- Nonnegativity of `soPosInitOsc`. -/
theorem soPosInitOsc_nonneg (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (τMax : ℝ) :
    0 ≤ soPosInitOsc x τMax := agentSelfOscOn_nonneg x (-τMax) 0

/-- Self-difference bound `‖xᵢ(r) - xᵢ(s)‖ ≤ soPosInitOsc x τMax` on `[-τMax, 0]`. -/
theorem norm_sub_self_le_soPosInitOsc [Finite V] {x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    {τMax : ℝ} (hx : ∀ i : V, ContinuousOn (x i) (Set.Icc (-τMax) 0)) (i : V) {r s : ℝ}
    (hr : r ∈ Set.Icc (-τMax) 0) (hs : s ∈ Set.Icc (-τMax) 0) :
    ‖x i r - x i s‖ ≤ soPosInitOsc x τMax := norm_sub_self_le_agentSelfOscOn hx i hr hs

/-- Period minimum directional velocity `rₙ^w = min_i min_{s ∈ Iₙ} ⟪vᵢ(s), w⟫`. -/
noncomputable def soInnerMin (D : Digraph V) (T τMax : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  agentInnerMin v w ((n : ℝ) * timePeriod D T τMax - τMax) ((n : ℝ) * timePeriod D T τMax)

lemma soInnerMin_def (D : Digraph V) (T τMax : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    soInnerMin D T τMax v w n =
      agentInnerMin v w ((n : ℝ) * timePeriod D T τMax - τMax) ((n : ℝ) * timePeriod D T τMax) :=
  rfl

/-- Period maximum directional velocity `Rₙ^w = max_i max_{s ∈ Iₙ} ⟪vᵢ(s), w⟫`. -/
noncomputable def soInnerMax (D : Digraph V) (T τMax : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  agentInnerMax v w ((n : ℝ) * timePeriod D T τMax - τMax) ((n : ℝ) * timePeriod D T τMax)

lemma soInnerMax_def (D : Digraph V) (T τMax : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    soInnerMax D T τMax v w n =
      agentInnerMax v w ((n : ℝ) * timePeriod D T τMax - τMax) ((n : ℝ) * timePeriod D T τMax) :=
  rfl

@[simp] theorem soInnerMin_zero (D : Digraph V) (T τMax : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    soInnerMin D T τMax v w 0 = agentInnerMin v w (-τMax) 0 := by simp [soInnerMin_def]

@[simp] theorem soInnerMax_zero (D : Digraph V) (T τMax : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    soInnerMax D T τMax v w 0 = agentInnerMax v w (-τMax) 0 := by simp [soInnerMax_def]

/-- Negating the direction turns `soInnerMin` into `-soInnerMax`. -/
theorem soInnerMin_neg (D : Digraph V) (T τMax : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    soInnerMin D T τMax v (-w) n = -soInnerMax D T τMax v w n := agentInnerMin_neg v w _ _

/-- Negating the direction turns `soInnerMax` into `-soInnerMin`. -/
theorem soInnerMax_neg (D : Digraph V) (T τMax : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    soInnerMax D T τMax v (-w) n = -soInnerMin D T τMax v w n := agentInnerMax_neg v w _ _

/-- Instantaneous endpoint minimum directional velocity `r̃ₙ^w = min_i ⟪vᵢ(n L), w⟫`. -/
noncomputable def soInnerMinAt (D : Digraph V) (T τMax : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  agentInnerMinAt v w ((n : ℝ) * timePeriod D T τMax)

lemma soInnerMinAt_def (D : Digraph V) (T τMax : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    soInnerMinAt D T τMax v w n = agentInnerMinAt v w ((n : ℝ) * timePeriod D T τMax) := rfl

/-- Instantaneous endpoint maximum directional velocity `R̃ₙ^w = max_i ⟪vᵢ(n L), w⟫`. -/
noncomputable def soInnerMaxAt (D : Digraph V) (T τMax : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  agentInnerMaxAt v w ((n : ℝ) * timePeriod D T τMax)

lemma soInnerMaxAt_def (D : Digraph V) (T τMax : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    soInnerMaxAt D T τMax v w n = agentInnerMaxAt v w ((n : ℝ) * timePeriod D T τMax) := rfl

@[simp] theorem soInnerMinAt_zero (D : Digraph V) (T τMax : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    soInnerMinAt D T τMax v w 0 = agentInnerMinAt v w 0 := by simp [soInnerMinAt_def]

@[simp] theorem soInnerMaxAt_zero (D : Digraph V) (T τMax : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    soInnerMaxAt D T τMax v w 0 = agentInnerMaxAt v w 0 := by simp [soInnerMaxAt_def]

/-- Negating the direction turns `soInnerMinAt` into `-soInnerMaxAt`. -/
theorem soInnerMinAt_neg (D : Digraph V) (T τMax : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    soInnerMinAt D T τMax v (-w) n = -soInnerMaxAt D T τMax v w n := agentInnerMinAt_neg v w _

/-- Negating the direction turns `soInnerMaxAt` into `-soInnerMinAt`. -/
theorem soInnerMaxAt_neg (D : Digraph V) (T τMax : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    soInnerMaxAt D T τMax v (-w) n = -soInnerMinAt D T τMax v w n := agentInnerMaxAt_neg v w _

/-- Lower bound on `⟪vᵢ(t), w⟫` for `t` in the `n`-th period interval. -/
theorem soInnerMin_le [Finite V] {D : Digraph V} {T τMax : ℝ}
    {v : V → ℝ → EuclideanSpace ℝ (Fin d)} {n : ℕ}
    (hv : ∀ i : V, ContinuousOn (v i) (periodInterval D T τMax n))
    (w : EuclideanSpace ℝ (Fin d)) (i : V) {t : ℝ} (ht : t ∈ periodInterval D T τMax n) :
    soInnerMin D T τMax v w n ≤ ⟪v i t, w⟫_ℝ :=
  agentInnerMin_le (by simpa only [periodInterval_def] using hv) w i
    (by simpa only [periodInterval_def] using ht)

/-- Upper bound on `⟪vᵢ(t), w⟫` for `t` in the `n`-th period interval. -/
theorem le_soInnerMax [Finite V] {D : Digraph V} {T τMax : ℝ}
    {v : V → ℝ → EuclideanSpace ℝ (Fin d)} {n : ℕ}
    (hv : ∀ i : V, ContinuousOn (v i) (periodInterval D T τMax n))
    (w : EuclideanSpace ℝ (Fin d)) (i : V) {t : ℝ} (ht : t ∈ periodInterval D T τMax n) :
    ⟪v i t, w⟫_ℝ ≤ soInnerMax D T τMax v w n :=
  le_agentInnerMax (by simpa only [periodInterval_def] using hv) w i
    (by simpa only [periodInterval_def] using ht)

/-- Lower bound on `⟪vᵢ(n L), w⟫` by `soInnerMinAt`. -/
theorem soInnerMinAt_le [Finite V] (D : Digraph V) (T τMax : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (n : ℕ) (i : V) :
    soInnerMinAt D T τMax v w n ≤ ⟪v i ((n : ℝ) * timePeriod D T τMax), w⟫_ℝ :=
  agentInnerMinAt_le v w _ i

/-- Upper bound on `⟪vᵢ(n L), w⟫` by `soInnerMaxAt`. -/
theorem le_soInnerMaxAt [Finite V] (D : Digraph V) (T τMax : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (n : ℕ) (i : V) :
    ⟪v i ((n : ℝ) * timePeriod D T τMax), w⟫_ℝ ≤ soInnerMaxAt D T τMax v w n :=
  le_agentInnerMaxAt v w _ i

/-- The period minimum `rₙ^w` is bounded above by the right-endpoint minimum `r̃ₙ^w`. -/
theorem soInnerMin_le_soInnerMinAt [Fintype V] (hN : 2 ≤ Fintype.card V)
    {D : Digraph V} {T τMax : ℝ} (hτ : 0 ≤ τMax)
    {v : V → ℝ → EuclideanSpace ℝ (Fin d)} {n : ℕ}
    (hv : ∀ i : V, ContinuousOn (v i) (periodInterval D T τMax n))
    (w : EuclideanSpace ℝ (Fin d)) :
    soInnerMin D T τMax v w n ≤ soInnerMinAt D T τMax v w n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact agentInnerMin_le_agentInnerMinAt (by simpa only [periodInterval_def] using hv) w
    (Set.right_mem_Icc.mpr (by linarith))

/-- The right-endpoint maximum `R̃ₙ^w` is bounded above by the period maximum `Rₙ^w`. -/
theorem soInnerMaxAt_le_soInnerMax [Fintype V] (hN : 2 ≤ Fintype.card V)
    {D : Digraph V} {T τMax : ℝ} (hτ : 0 ≤ τMax)
    {v : V → ℝ → EuclideanSpace ℝ (Fin d)} {n : ℕ}
    (hv : ∀ i : V, ContinuousOn (v i) (periodInterval D T τMax n))
    (w : EuclideanSpace ℝ (Fin d)) :
    soInnerMaxAt D T τMax v w n ≤ soInnerMax D T τMax v w n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact agentInnerMaxAt_le_agentInnerMax (by simpa only [periodInterval_def] using hv) w
    (Set.right_mem_Icc.mpr (by linarith))

/-- Ordering `r̃ₙ^w ≤ R̃ₙ^w` between the right-endpoint directional extrema. -/
theorem soInnerMinAt_le_soInnerMaxAt [Fintype V] (hN : 2 ≤ Fintype.card V)
    (D : Digraph V) (T τMax : ℝ) (v : V → ℝ → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    soInnerMinAt D T τMax v w n ≤ soInnerMaxAt D T τMax v w n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact agentInnerMinAt_le_agentInnerMaxAt v w _

/-- Ordering `rₙ^w ≤ Rₙ^w` between the period directional extrema. -/
theorem soInnerMin_le_soInnerMax [Fintype V] (hN : 2 ≤ Fintype.card V)
    {D : Digraph V} {T τMax : ℝ} (hτ : 0 ≤ τMax)
    {v : V → ℝ → EuclideanSpace ℝ (Fin d)} {n : ℕ}
    (hv : ∀ i : V, ContinuousOn (v i) (periodInterval D T τMax n))
    (w : EuclideanSpace ℝ (Fin d)) :
    soInnerMin D T τMax v w n ≤ soInnerMax D T τMax v w n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact agentInnerMin_le_agentInnerMax w (by linarith) (by simpa only [periodInterval_def] using hv)

/-- Period velocity diameter `Fₙ = max_{i, j} max_{r, s ∈ Iₙ} ‖vᵢ(r) - vⱼ(s)‖`. -/
noncomputable def soVelPeriodDiam (D : Digraph V) (T τMax : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  agentIntervalDiam v ((n : ℝ) * timePeriod D T τMax - τMax) ((n : ℝ) * timePeriod D T τMax)

lemma soVelPeriodDiam_def (D : Digraph V) (T τMax : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    soVelPeriodDiam D T τMax v n =
      agentIntervalDiam v ((n : ℝ) * timePeriod D T τMax - τMax) ((n : ℝ) * timePeriod D T τMax) :=
  rfl

@[simp] theorem soVelPeriodDiam_zero_eq (D : Digraph V) (T τMax : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    soVelPeriodDiam D T τMax v 0 = agentIntervalDiam v (-τMax) 0 := by simp [soVelPeriodDiam_def]

/-- Nonnegativity of `soVelPeriodDiam`. -/
theorem soVelPeriodDiam_nonneg (D : Digraph V) (T τMax : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : 0 ≤ soVelPeriodDiam D T τMax v n :=
  agentIntervalDiam_nonneg v _ _

/-- Two-time velocity difference bound within the `n`-th period interval. -/
theorem norm_sub_le_soVelPeriodDiam_of_mem [Finite V] {D : Digraph V} {T τMax : ℝ}
    {v : V → ℝ → EuclideanSpace ℝ (Fin d)} {n : ℕ}
    (hv : ∀ i : V, ContinuousOn (v i) (periodInterval D T τMax n)) (i j : V) {r s : ℝ}
    (hr : r ∈ periodInterval D T τMax n) (hs : s ∈ periodInterval D T τMax n) :
    ‖v i r - v j s‖ ≤ soVelPeriodDiam D T τMax v n :=
  norm_sub_le_agentIntervalDiam (by simpa only [periodInterval_def] using hv) i j
    (by simpa only [periodInterval_def] using hr) (by simpa only [periodInterval_def] using hs)

/-- Attainment of `soVelPeriodDiam` on a compact nonempty period interval. -/
theorem exists_eq_soVelPeriodDiam [Fintype V] (hN : 2 ≤ Fintype.card V)
    (D : Digraph V) (T : ℝ) {τMax : ℝ} (hτ : 0 ≤ τMax)
    {v : V → ℝ → EuclideanSpace ℝ (Fin d)} {n : ℕ}
    (hv : ∀ i : V, ContinuousOn (v i) (periodInterval D T τMax n)) :
    ∃ i j : V, ∃ r ∈ periodInterval D T τMax n, ∃ s ∈ periodInterval D T τMax n,
      ‖v i r - v j s‖ = soVelPeriodDiam D T τMax v n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  simpa only [periodInterval_def, soVelPeriodDiam_def] using
    exists_eq_agentIntervalDiam (by linarith) (by simpa only [periodInterval_def] using hv)

/-- Directional oscillation `Rₙ^w - rₙ^w` is bounded by `Fₙ` for vectors `‖w‖ ≤ 1`. -/
theorem soInnerMax_sub_soInnerMin_le_periodDiam [Fintype V] (hN : 2 ≤ Fintype.card V)
    {D : Digraph V} {T τMax : ℝ} (hτ : 0 ≤ τMax)
    {v : V → ℝ → EuclideanSpace ℝ (Fin d)} {n : ℕ}
    (hv : ∀ i : V, ContinuousOn (v i) (periodInterval D T τMax n))
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ ≤ 1) :
    soInnerMax D T τMax v w n - soInnerMin D T τMax v w n ≤ soVelPeriodDiam D T τMax v n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact agentInnerMax_sub_agentInnerMin_le_agentIntervalDiam
    (by simpa only [periodInterval_def] using hv) (by linarith) hw

end Observables

/-! ### A priori velocity and delayed position-difference bounds -/

section APrioriBounds

variable {V : Type*} {d : ℕ} [Fintype V] {D : Digraph V}
  {α : V → V → ℝ → ℝ} {ψtilde : ℝ → ℝ} {τ : V → V → ℝ → ℝ} {τMax : ℝ}
  {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}

private lemma nonneg_of_delay_mem (hN : 2 ≤ Fintype.card V)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax) : 0 ≤ τMax := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact (hτ (Classical.arbitrary V) (Classical.arbitrary V) 0 le_rfl).1.trans
    (hτ (Classical.arbitrary V) (Classical.arbitrary V) 0 le_rfl).2

private lemma so_vel_inner_bounds_at (hN : 2 ≤ Fintype.card V) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v)
    (hα : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hψ_nonneg : ∀ r : ℝ, 0 ≤ ψtilde r) (hψ_bdd : BddAbove (Set.range ψtilde))
    (w : EuclideanSpace ℝ (Fin d)) :
    ∀ t : ℝ, t₀ - τMax ≤ t → ∀ i : V,
      agentInnerMin v w (t₀ - τMax) t₀ ≤ ⟪v i t, w⟫_ℝ ∧
        ⟪v i t, w⟫_ℝ ≤ agentInnerMax v w (t₀ - τMax) t₀ := by
  have hτ0 : 0 ≤ τMax := nonneg_of_delay_mem hN hτ
  obtain ⟨_, hv_c, _, hv_a, _, _, hv_o⟩ := isSecondOrderSolution_iff.mp hsol
  have hv_cont : ∀ i : V, ContinuousOn (v i) (Set.Ici (t₀ - τMax)) :=
    fun i ↦ (hv_c i).mono (Set.Ici_subset_Ici.mpr (by linarith))
  have hv_ac : ∀ i : V, ∀ b : ℝ, t₀ ≤ b → AbsolutelyContinuousOnInterval (v i) t₀ b :=
    fun i b htb ↦ (hv_a i b (ht₀.trans htb)).mono (by
      rw [Set.uIcc_of_le htb, Set.uIcc_of_le (ht₀.trans htb)]
      exact Set.Icc_subset_Icc_left ht₀)
  have hv_ode : ∀ i : V, ∀ᵐ t, t₀ < t →
      HasDerivAt (v i) (alignmentRHS D α (commRateSO ψtilde τ x) τ v i t) t := fun i ↦ by
    filter_upwards [hv_o i] with t ht ht0
    simpa only [cuckerSmaleVelRHS_def] using ht (ht₀.trans_lt ht0)
  have hc : ∀ i j : V, ∀ t : ℝ, t₀ ≤ t →
      0 ≤ commRateSO ψtilde τ x i j t ∧
        commRateSO ψtilde τ x i j t ≤ influenceSup ψtilde / ((Fintype.card V : ℝ) - 1) :=
    fun i j t _ ↦ ⟨commRateSO_nonneg hN hψ_nonneg τ x i j t,
      commRateSO_le hN (le_influenceSup hψ_bdd) τ x i j t⟩
  intro t ht i
  exact ⟨alignment_barrier_lower hN ht₀ hτ0 hv_cont hv_ac hv_ode hα hτ hc w t ht i,
    alignment_barrier_upper hN ht₀ hτ0 hv_cont hv_ac hv_ode hα hτ hc w t ht i⟩

/-- Uniform directional velocity bounds `rₙ^w ≤ ⟪vᵢ(t), w⟫ ≤ Rₙ^w` for all
`t ≥ n (γ (T + τ) + τ) - τ`. -/
theorem so_vel_inner_bounds_from_step (hN : 2 ≤ Fintype.card V) {T : ℝ} (hT : 0 ≤ T)
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v)
    (hα : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hψ_nonneg : ∀ r : ℝ, 0 ≤ ψtilde r) (hψ_bdd : BddAbove (Set.range ψtilde))
    (w : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ∀ t : ℝ, (n : ℝ) * timePeriod D T τMax - τMax ≤ t → ∀ i : V,
      soInnerMin D T τMax v w n ≤ ⟪v i t, w⟫_ℝ ∧ ⟪v i t, w⟫_ℝ ≤ soInnerMax D T τMax v w n := by
  have hτ0 : 0 ≤ τMax := nonneg_of_delay_mem hN hτ
  have ht₀ : 0 ≤ (n : ℝ) * timePeriod D T τMax :=
    mul_nonneg (Nat.cast_nonneg n) (hτ0.trans (τMax_le_timePeriod D hT hτ0))
  simpa only [soInnerMin_def, soInnerMax_def] using
    so_vel_inner_bounds_at hN ht₀ hsol hα hτ hψ_nonneg hψ_bdd w

/-- Initial-window directional velocity bounds `r₀^w ≤ ⟪vᵢ(t), w⟫ ≤ R₀^w` for all `t ≥ -τMax`. -/
theorem so_vel_inner_bounds_zero (hN : 2 ≤ Fintype.card V)
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v)
    (hα : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hψ_nonneg : ∀ r : ℝ, 0 ≤ ψtilde r) (hψ_bdd : BddAbove (Set.range ψtilde))
    (T : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ∀ t : ℝ, -τMax ≤ t → ∀ i : V,
      soInnerMin D T τMax v w 0 ≤ ⟪v i t, w⟫_ℝ ∧ ⟪v i t, w⟫_ℝ ≤ soInnerMax D T τMax v w 0 := by
  simpa only [soInnerMin_zero, soInnerMax_zero, zero_sub] using
    so_vel_inner_bounds_at hN le_rfl hsol hα hτ hψ_nonneg hψ_bdd w

/-- Pairwise two-time velocity difference bound `‖vᵢ(s) - vⱼ(t)‖ ≤ Fₙ` for all
`s, t ≥ n (γ (T + τ) + τ) - τ`. -/
theorem so_vel_norm_sub_le_periodDiam (hN : 2 ≤ Fintype.card V) {T : ℝ} (hT : 0 ≤ T)
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v)
    (hα : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hψ_nonneg : ∀ r : ℝ, 0 ≤ ψtilde r) (hψ_bdd : BddAbove (Set.range ψtilde)) (n : ℕ) :
    ∀ s t : ℝ, (n : ℝ) * timePeriod D T τMax - τMax ≤ s →
      (n : ℝ) * timePeriod D T τMax - τMax ≤ t → ∀ i j : V,
      ‖v i s - v j t‖ ≤ soVelPeriodDiam D T τMax v n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hτ0 : 0 ≤ τMax := nonneg_of_delay_mem hN hτ
  have hv_icc : ∀ k : V, ContinuousOn (v k)
      (Set.Icc ((n : ℝ) * timePeriod D T τMax - τMax) ((n : ℝ) * timePeriod D T τMax)) :=
    fun k ↦ ((isSecondOrderSolution_iff.mp hsol).2.1 k).mono (by
      simpa only [periodInterval_def] using periodInterval_subset_Ici D hT hτ0 n)
  intro s t hs ht i j
  rw [soVelPeriodDiam_def, ← one_mul (agentIntervalDiam _ _ _)]
  refine norm_sub_le_mul_agentIntervalDiam_of_inner_osc hv_icc (by linarith) zero_le_one
    fun w _ ↦ ?_
  have hsi := (so_vel_inner_bounds_from_step hN hT hsol hα hτ hψ_nonneg hψ_bdd w n s hs i).2
  have htj := (so_vel_inner_bounds_from_step hN hT hsol hα hτ hψ_nonneg hψ_bdd w n t ht j).1
  rw [soInnerMax_def] at hsi; rw [soInnerMin_def] at htj; rw [inner_sub_left, one_mul]; linarith

/-- Instantaneous velocity diameter bound `d_V(t) ≤ Fₙ` for all `t ≥ n (γ (T + τ) + τ) - τ`. -/
theorem so_velDiameter_le_periodDiam (hN : 2 ≤ Fintype.card V) {T : ℝ} (hT : 0 ≤ T)
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v)
    (hα : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hψ_nonneg : ∀ r : ℝ, 0 ≤ ψtilde r) (hψ_bdd : BddAbove (Set.range ψtilde)) (n : ℕ) :
    ∀ t : ℝ, (n : ℝ) * timePeriod D T τMax - τMax ≤ t →
      agentDiameter v t ≤ soVelPeriodDiam D T τMax v n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  intro t ht
  exact agentDiameter_le fun i j ↦
    so_vel_norm_sub_le_periodDiam hN hT hsol hα hτ hψ_nonneg hψ_bdd n t t ht ht i j

/-- Monotonicity of period velocity diameters: `F_{n + 1} ≤ Fₙ` for all `n : ℕ`. -/
theorem soVelPeriodDiam_succ_le (hN : 2 ≤ Fintype.card V) {T : ℝ} (hT : 0 ≤ T)
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v)
    (hα : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hψ_nonneg : ∀ r : ℝ, 0 ≤ ψtilde r) (hψ_bdd : BddAbove (Set.range ψtilde)) (n : ℕ) :
    soVelPeriodDiam D T τMax v (n + 1) ≤ soVelPeriodDiam D T τMax v n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hτ0 : 0 ≤ τMax := nonneg_of_delay_mem hN hτ
  have hL0 : 0 ≤ timePeriod D T τMax := hτ0.trans (τMax_le_timePeriod D hT hτ0)
  rw [soVelPeriodDiam_def]
  refine agentIntervalDiam_le (by linarith) fun i j r hr s hs ↦ ?_
  have hr_ge : (n : ℝ) * timePeriod D T τMax - τMax ≤ r := by
    have h1 := hr.1; rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h1; linarith
  have hs_ge : (n : ℝ) * timePeriod D T τMax - τMax ≤ s := by
    have h1 := hs.1; rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h1; linarith
  exact so_vel_norm_sub_le_periodDiam hN hT hsol hα hτ hψ_nonneg hψ_bdd n r s hr_ge hs_ge i j

/-- Uniform a priori velocity norm bound `‖vᵢ(t)‖ ≤ C₀^V` for all `t ≥ -τMax`. -/
theorem so_vel_norm_le_initNormBound (hN : 2 ≤ Fintype.card V)
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v)
    (hα : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hψ_nonneg : ∀ r : ℝ, 0 ≤ ψtilde r) (hψ_bdd : BddAbove (Set.range ψtilde)) :
    ∀ i : V, ∀ t : ℝ, -τMax ≤ t → ‖v i t‖ ≤ soVelInitNormBound v τMax := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hτ0 : 0 ≤ τMax := nonneg_of_delay_mem hN hτ
  have hv_icc : ∀ j : V, ContinuousOn (v j) (Set.Icc (-τMax) 0) :=
    fun j ↦ ((isSecondOrderSolution_iff.mp hsol).2.1 j).mono Set.Icc_subset_Ici_self
  intro i t ht
  rw [soVelInitNormBound_def]
  refine norm_le_agentNormBoundOn_of_inner_box hv_icc (by linarith) fun w _ ↦ ?_
  simpa only [soInnerMax_zero] using
    (so_vel_inner_bounds_zero hN hsol hα hτ hψ_nonneg hψ_bdd 0 w t ht i).2

private lemma so_pos_ac (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : V) :
    AbsolutelyContinuousOnInterval (x j) a b :=
  ((isSecondOrderSolution_iff.mp hsol).2.2.1 j b (ha.trans hab)).mono (by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (ha.trans hab)]; exact Set.Icc_subset_Icc_left ha)

private lemma so_pos_ae_deriv (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : V) :
    ∀ᵐ t, t ∈ Set.uIoc a b → HasDerivAt (x j) (v j t) t := by
  rw [Set.uIoc_of_le hab]
  filter_upwards [(isSecondOrderSolution_iff.mp hsol).2.2.2.2.2.1 j] with t ht hmem
  exact ht (ha.trans_lt hmem.1)

/-- Fundamental theorem of calculus for agent positions on `[a, b] ⊆ [0, ∞)`:
`xⱼ(b) - xⱼ(a) = ∫ s in a..b, vⱼ(s)`. -/
theorem so_pos_sub_eq_integral (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : V) : x j b - x j a = ∫ s in a..b, v j s :=
  ((so_pos_ac hsol ha hab j).integral_eq_sub_of_ae_hasDerivAt
    (so_pos_ae_deriv hsol ha hab j)).symm

/-- Integral norm estimate `‖xⱼ(b) - xⱼ(a)‖ ≤ ∫ s in a..b, ‖vⱼ(s)‖` for `0 ≤ a ≤ b`. -/
theorem so_pos_sub_le_integral_vel (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : V) :
    ‖x j b - x j a‖ ≤ ∫ s in a..b, ‖v j s‖ := by
  rw [so_pos_sub_eq_integral hsol ha hab j]
  exact intervalIntegral.norm_integral_le_integral_norm hab

/-- Pairwise position-increment estimate
`‖(xᵢ(b) - xⱼ(b)) - (xᵢ(a) - xⱼ(a))‖ ≤ ∫ s in a..b, ‖vᵢ(s) - vⱼ(s)‖` for `0 ≤ a ≤ b`. -/
theorem so_pos_diff_sub_le_integral_vel_diff
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (i j : V) :
    ‖(x i b - x j b) - (x i a - x j a)‖ ≤ ∫ s in a..b, ‖v i s - v j s‖ := by
  have hi_int := (so_pos_ac hsol ha hab i).intervalIntegrable_of_ae_hasDerivAt
    (so_pos_ae_deriv hsol ha hab i)
  have hj_int := (so_pos_ac hsol ha hab j).intervalIntegrable_of_ae_hasDerivAt
    (so_pos_ae_deriv hsol ha hab j)
  have hdiff : (x i b - x j b) - (x i a - x j a) = ∫ s in a..b, v i s - v j s := by
    rw [show (x i b - x j b) - (x i a - x j a) = (x i b - x i a) - (x j b - x j a) by abel,
      so_pos_sub_eq_integral hsol ha hab i, so_pos_sub_eq_integral hsol ha hab j,
      ← intervalIntegral.integral_sub hi_int hj_int]
  rw [hdiff]
  exact intervalIntegral.norm_integral_le_integral_norm hab

/-- Uniform displacement estimate `‖xⱼ(b) - xⱼ(a)‖ ≤ (b - a) * C₀^V` for `0 ≤ a ≤ b`. -/
theorem so_pos_sub_le_mul_velInitNormBound (hN : 2 ≤ Fintype.card V)
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v)
    (hα : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hψ_nonneg : ∀ r : ℝ, 0 ≤ ψtilde r) (hψ_bdd : BddAbove (Set.range ψtilde))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : V) :
    ‖x j b - x j a‖ ≤ (b - a) * soVelInitNormBound v τMax := by
  have hτ0 : 0 ≤ τMax := nonneg_of_delay_mem hN hτ
  have hv_int : IntervalIntegrable (fun s ↦ ‖v j s‖) volume a b :=
    ((so_pos_ac hsol ha hab j).intervalIntegrable_of_ae_hasDerivAt
      (so_pos_ae_deriv hsol ha hab j)).norm
  have hmono : ∫ s in a..b, ‖v j s‖ ≤ ∫ _ in a..b, soVelInitNormBound v τMax :=
    intervalIntegral.integral_mono_on hab hv_int intervalIntegrable_const fun s hs ↦
      so_vel_norm_le_initNormBound hN hsol hα hτ hψ_nonneg hψ_bdd j s (by linarith [hs.1])
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact (so_pos_sub_le_integral_vel hsol ha hab j).trans hmono

/-- Delayed position-difference bound: for all `i, j` and `t ≥ 0`,
`‖xᵢ(t) - xⱼ(t - τᵢⱼ(t))‖ ≤ τMax * C₀^V + M₀^X + d_X(t)`. -/
theorem so_norm_pos_sub_delayed_le (hN : 2 ≤ Fintype.card V)
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v)
    (hα : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hψ_nonneg : ∀ r : ℝ, 0 ≤ ψtilde r) (hψ_bdd : BddAbove (Set.range ψtilde)) :
    ∀ i j : V, ∀ t : ℝ, 0 ≤ t →
      ‖x i t - x j (t - τ i j t)‖ ≤
        τMax * soVelInitNormBound v τMax + soPosInitOsc x τMax + agentDiameter x t := by
  have hτ0 : 0 ≤ τMax := nonneg_of_delay_mem hN hτ
  have hC0_nn : 0 ≤ soVelInitNormBound v τMax := soVelInitNormBound_nonneg v τMax
  have hMX_nn : 0 ≤ soPosInitOsc x τMax := soPosInitOsc_nonneg x τMax
  have hx_icc : ∀ k : V, ContinuousOn (x k) (Set.Icc (-τMax) 0) :=
    fun k ↦ ((isSecondOrderSolution_iff.mp hsol).1 k).mono Set.Icc_subset_Ici_self
  intro i j t ht
  have hτ_mem := hτ i j t ht
  have hsplit : ‖x i t - x j (t - τ i j t)‖ ≤
      ‖x i t - x j t‖ + ‖x j t - x j (t - τ i j t)‖ := by
    rw [show x i t - x j (t - τ i j t) = (x i t - x j t) + (x j t - x j (t - τ i j t)) by abel]
    exact norm_add_le _ _
  have hdiam : ‖x i t - x j t‖ ≤ agentDiameter x t := norm_sub_le_agentDiameter x t i j
  have hdel : ‖x j t - x j (t - τ i j t)‖ ≤
      τMax * soVelInitNormBound v τMax + soPosInitOsc x τMax := by
    by_cases hdel0 : 0 ≤ t - τ i j t
    · have h1 := so_pos_sub_le_mul_velInitNormBound hN hsol hα hτ hψ_nonneg hψ_bdd
        (a := t - τ i j t) (b := t) hdel0 (by linarith [hτ_mem.1]) j
      have h2 : (t - (t - τ i j t)) * soVelInitNormBound v τMax ≤
          τMax * soVelInitNormBound v τMax :=
        mul_le_mul_of_nonneg_right (by linarith [hτ_mem.2]) hC0_nn
      linarith
    · have hlt : t - τ i j t < 0 := lt_of_not_ge hdel0
      have hsplit0 : ‖x j t - x j (t - τ i j t)‖ ≤
          ‖x j t - x j 0‖ + ‖x j 0 - x j (t - τ i j t)‖ := by
        rw [show x j t - x j (t - τ i j t) =
          (x j t - x j 0) + (x j 0 - x j (t - τ i j t)) by abel]
        exact norm_add_le _ _
      have h_pos := so_pos_sub_le_mul_velInitNormBound hN hsol hα hτ hψ_nonneg hψ_bdd le_rfl ht j
      have h_vel : (t - 0) * soVelInitNormBound v τMax ≤ τMax * soVelInitNormBound v τMax :=
        mul_le_mul_of_nonneg_right (by linarith [hτ_mem.2]) hC0_nn
      have h_osc : ‖x j 0 - x j (t - τ i j t)‖ ≤ soPosInitOsc x τMax :=
        norm_sub_self_le_soPosInitOsc hx_icc j ⟨by linarith, le_rfl⟩
          ⟨by linarith [hτ_mem.2], hlt.le⟩
      linarith
  linarith

end APrioriBounds

end CuckerSmaleNonUniversal
