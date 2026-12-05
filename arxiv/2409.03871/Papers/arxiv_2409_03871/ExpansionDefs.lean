module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Weber, Bahman Gharesifard, Christian
   Ebenbauer, "Inferring Global Exponential Stability Properties using Lie-bracket
   Approximations", arXiv:2409.03871, https://arxiv.org/abs/2409.03871. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03871.Trajectories

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Functional Expansion Setup, Iterated Dither Integrals, and Remainder Terms

Formalizes the functional-expansion trajectory bound, the
scaled virtual inputs $v_i$, iterated integrals $V_i, V_{ij}$ with their full-period vanishing and
shift-invariance identities, and the functional-expansion remainder and comparison terms
$R, Q_{V_1}, Q_{V_2}, Q_1, Q_{1T}, H, I, R_{L1}, R_{T1}, J_0, J_{ij}$ for `arXiv:2409.03871v1`.

## Main declarations

* `Papers.arxiv_2409_03871.AssumptionFunctionalExpansion`: bounded trajectory hypothesis on
  $[t_0, t_1]$.
* `Papers.arxiv_2409_03871.periodCount`, `Papers.arxiv_2409_03871.gridTime`: period count
  $r = \lfloor (t_1 - t_0) / T_1 \rfloor$ and sample grid $t_q = t_0 + q T_1$.
* `Papers.arxiv_2409_03871.scaledInput`, `Papers.arxiv_2409_03871.singleIntegral`,
  `Papers.arxiv_2409_03871.doubleIntegral`: $v_i$, $V_i$, and $V_{ij}$, together with
  `singleIntegral_add_ditherPeriod_eq_zero` and `doubleIntegral_add_ditherPeriod_eq_gammaCoeff`.
* `Papers.arxiv_2409_03871.termR`, `Papers.arxiv_2409_03871.termQV1`,
  `Papers.arxiv_2409_03871.termQV2`, `Papers.arxiv_2409_03871.termQV2Verbatim`,
  `Papers.arxiv_2409_03871.termQ1`, `Papers.arxiv_2409_03871.termQ1T`,
  `Papers.arxiv_2409_03871.termH`, `Papers.arxiv_2409_03871.termI`,
  `Papers.arxiv_2409_03871.termRL1`, `Papers.arxiv_2409_03871.termRT1`,
  `Papers.arxiv_2409_03871.termRT1Verbatim`, `Papers.arxiv_2409_03871.termJ0`,
  `Papers.arxiv_2409_03871.termJij`.

## Source correspondence

* `src/assumptions/mixed.tex`: `\label{ass:functional-expansion}`,
  `\label{eqn:functional-expansion:R}`–`\label{eqn:functional-expansion:RL1}`.
* `src/sections/proofs/00--proofs.extended.tex`:
  `\label{eqn:proof:functional-expansion:J0}`, `\label{eqn:proof:functional-expansion:Jij}`.

## Formalization Notes

* In `\label{eqn:functional-expansion:QV2}` (`src/assumptions/mixed.tex:157`), the summation index
  is written $1 \le i < l$ rather than $1 \le i \le l$, omitting the $i = l$ time-derivative
  summand needed for `\label{lemma:functional-expansion}`. Both `termQV2` ($1 \le i \le l$) and
  `termQV2Verbatim` ($1 \le i < l$) are defined; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2409_03871

open Filter Function MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

/-! ### 1. Functional expansion assumption and period grid -/

/-- Bounded-trajectory hypothesis on $[t_0, t_1]$ for functional expansion of `(S)`. -/
structure AssumptionFunctionalExpansion {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (t₀ t₁ ω₁ Lambda1 : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop where
  /-- Nonempty forward horizon $t_0 < t_1$. -/
  t₀_lt_t₁ : t₀ < t₁
  /-- Frequency lower bound $\omega_1 \ge 1$. -/
  one_le_ω₁ : 1 ≤ ω₁
  /-- Growth factor lower bound $\Lambda_1 \ge 1$. -/
  one_le_Lambda1 : 1 ≤ Lambda1
  /-- Uniform linear-in-$\|x_0\|$ trajectory bound on $[t_0, t_1]$. -/
  norm_esTrajectory_le : ∀ t ∈ Icc t₀ t₁,
    ‖esTrajectory f u p ω₁ t₀ x₀ t‖ ≤ Lambda1 * ‖x₀‖

theorem AssumptionFunctionalExpansion.ω₁_pos {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ}
    {t₀ t₁ ω₁ Lambda1 : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : AssumptionFunctionalExpansion f u p t₀ t₁ ω₁ Lambda1 x₀) :
    0 < ω₁ :=
  zero_lt_one.trans_le h.one_le_ω₁

theorem AssumptionFunctionalExpansion.ditherPeriod_le_two_pi {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ}
    {t₀ t₁ ω₁ Lambda1 : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : AssumptionFunctionalExpansion f u p t₀ t₁ ω₁ Lambda1 x₀) :
    ditherPeriod ω₁ ≤ 2 * Real.pi := by
  rw [ditherPeriod_def]
  exact div_le_self Real.two_pi_pos.le h.one_le_ω₁

/-- Number of complete dither periods $r = \lfloor (t_1 - t_0) / T_1 \rfloor$ inside $[t_0, t_1]$.
-/
def periodCount (t₀ t₁ ω₁ : ℝ) : ℕ :=
  ⌊(t₁ - t₀) / ditherPeriod ω₁⌋₊

theorem periodCount_def (t₀ t₁ ω₁ : ℝ) :
    periodCount t₀ t₁ ω₁ = ⌊(t₁ - t₀) / ditherPeriod ω₁⌋₊ := rfl

/-- Sample grid point $t_q = t_0 + q T_1$ for $q \in \mathbb{N}$. -/
def gridTime (t₀ ω₁ : ℝ) (q : ℕ) : ℝ :=
  t₀ + (q : ℝ) * ditherPeriod ω₁

theorem gridTime_def (t₀ ω₁ : ℝ) (q : ℕ) :
    gridTime t₀ ω₁ q = t₀ + (q : ℝ) * ditherPeriod ω₁ := rfl

@[simp]
theorem gridTime_zero (t₀ ω₁ : ℝ) : gridTime t₀ ω₁ 0 = t₀ := by
  simp [gridTime]

theorem gridTime_succ (t₀ ω₁ : ℝ) (q : ℕ) :
    gridTime t₀ ω₁ (q + 1) = gridTime t₀ ω₁ q + ditherPeriod ω₁ := by
  simp [gridTime, add_mul]; ring

theorem gridTime_sub_gridTime (t₀ ω₁ : ℝ) (q : ℕ) :
    gridTime t₀ ω₁ (q + 1) - gridTime t₀ ω₁ q = ditherPeriod ω₁ := by
  rw [gridTime_succ]; ring

theorem periodCount_mul_ditherPeriod_le {t₀ t₁ ω₁ : ℝ} (ht : t₀ ≤ t₁) (hω : 0 < ω₁) :
    (periodCount t₀ t₁ ω₁ : ℝ) * ditherPeriod ω₁ ≤ t₁ - t₀ := by
  have hT : 0 < ditherPeriod ω₁ := ditherPeriod_pos hω
  exact (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) hT.le))

theorem gridTime_periodCount_le {t₀ t₁ ω₁ : ℝ} (ht : t₀ ≤ t₁) (hω : 0 < ω₁) :
    gridTime t₀ ω₁ (periodCount t₀ t₁ ω₁) ≤ t₁ := by
  linarith [periodCount_mul_ditherPeriod_le ht hω, show gridTime t₀ ω₁ (periodCount t₀ t₁ ω₁) =
    t₀ + (periodCount t₀ t₁ ω₁ : ℝ) * ditherPeriod ω₁ from rfl]

theorem sub_gridTime_periodCount_lt_ditherPeriod {t₀ t₁ ω₁ : ℝ} (hω : 0 < ω₁) :
    t₁ - gridTime t₀ ω₁ (periodCount t₀ t₁ ω₁) < ditherPeriod ω₁ := by
  have hT : 0 < ditherPeriod ω₁ := ditherPeriod_pos hω
  have hlt : (t₁ - t₀) / ditherPeriod ω₁ < (periodCount t₀ t₁ ω₁ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hmul : t₁ - t₀ < ((periodCount t₀ t₁ ω₁ : ℝ) + 1) * ditherPeriod ω₁ :=
    (div_lt_iff₀ hT).mp hlt
  dsimp [gridTime]
  linarith

theorem gridTime_mem_Icc {t₀ t₁ ω₁ : ℝ} (ht : t₀ ≤ t₁) (hω : 0 < ω₁) {q : ℕ}
    (hq : q ≤ periodCount t₀ t₁ ω₁) :
    gridTime t₀ ω₁ q ∈ Icc t₀ t₁ := by
  have hT : 0 ≤ ditherPeriod ω₁ := (ditherPeriod_pos hω).le
  refine ⟨?_, ?_⟩
  · dsimp [gridTime]; nlinarith
  · calc gridTime t₀ ω₁ q
      _ ≤ gridTime t₀ ω₁ (periodCount t₀ t₁ ω₁) := by
          dsimp [gridTime]; gcongr
      _ ≤ t₁ := gridTime_periodCount_le ht hω

/-! ### 2. Scaled virtual inputs $v_i$ and iterated integrals $V_i, V_{ij}$ -/

/-- Scaled virtual input $v_i(t) = \omega^{p_i} u_i(\omega t)$ on `Fin (l + 1)` (with $v_0(t) = 1$).
-/
def scaledInput {l : ℕ} (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ) (ω : ℝ)
    (i : Fin (l + 1)) (t : ℝ) : ℝ :=
  ω ^ extPower p i * extInput u i (ω * t)

theorem scaledInput_def {l : ℕ} (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ) (ω : ℝ)
    (i : Fin (l + 1)) (t : ℝ) :
    scaledInput u p ω i t = ω ^ extPower p i * extInput u i (ω * t) := rfl

@[simp]
theorem scaledInput_zero {l : ℕ} (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ) (ω t : ℝ) :
    scaledInput u p ω 0 t = 1 := by
  simp [scaledInput]

@[simp]
theorem scaledInput_succ {l : ℕ} (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ) (ω : ℝ)
    (i : Fin l) (t : ℝ) :
    scaledInput u p ω i.succ t = ω ^ p i * u i (ω * t) := by
  simp [scaledInput]

/-- First iterated dither integral $V_i(t_s, t_e) = \int_{t_s}^{t_e} v_i(\theta) \, d\theta$. -/
def singleIntegral {l : ℕ} (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ) (ω : ℝ)
    (i : Fin (l + 1)) (ts te : ℝ) : ℝ :=
  ∫ θ in ts..te, scaledInput u p ω i θ

theorem singleIntegral_def {l : ℕ} (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ) (ω : ℝ)
    (i : Fin (l + 1)) (ts te : ℝ) :
    singleIntegral u p ω i ts te = ∫ θ in ts..te, scaledInput u p ω i θ := rfl

/-- Second iterated dither integral
$V_{ij}(t_s, t_e) = \int_{t_s}^{t_e} v_i(\theta) V_j(t_s, \theta) \, d\theta$. -/
def doubleIntegral {l : ℕ} (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ) (ω : ℝ)
    (i j : Fin (l + 1)) (ts te : ℝ) : ℝ :=
  ∫ θ in ts..te, scaledInput u p ω i θ * singleIntegral u p ω j ts θ

theorem doubleIntegral_def {l : ℕ} (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ) (ω : ℝ)
    (i j : Fin (l + 1)) (ts te : ℝ) :
    doubleIntegral u p ω i j ts te =
      ∫ θ in ts..te, scaledInput u p ω i θ * singleIntegral u p ω j ts θ := rfl

theorem AssumptionUi.intervalIntegrable_scaledInput {l : ℕ} {u : Fin l → ℝ → ℝ}
    (hu : AssumptionUi u) (p : Fin l → ℝ) (ω : ℝ) (i : Fin (l + 1)) (a b : ℝ) :
    IntervalIntegrable (scaledInput u p ω i) volume a b := by
  refine Fin.cases ?_ ?_ i
  · have h0 : scaledInput u p ω 0 = fun _ ↦ 1 := funext (scaledInput_zero u p ω)
    rw [h0]
    exact intervalIntegrable_const
  · intro j
    have hj : scaledInput u p ω j.succ = fun t ↦ ω ^ p j * u j (ω * t) :=
      funext (scaledInput_succ u p ω j)
    rw [hj]
    exact (hu.intervalIntegrable_comp_mul j ω a b).const_mul (ω ^ p j)

theorem AssumptionUi.continuous_singleIntegral {l : ℕ} {u : Fin l → ℝ → ℝ}
    (hu : AssumptionUi u) (p : Fin l → ℝ) (ω : ℝ) (i : Fin (l + 1)) (ts : ℝ) :
    Continuous (fun θ ↦ singleIntegral u p ω i ts θ) :=
  intervalIntegral.continuous_primitive (hu.intervalIntegrable_scaledInput p ω i) ts

/-- Over any full dither period $[t_s, t_s + T]$, each virtual input $u_i$ ($i \ge 1$) integrates
to zero. -/
theorem AssumptionUi.singleIntegral_add_ditherPeriod_eq_zero {l : ℕ} {u : Fin l → ℝ → ℝ}
    (hu : AssumptionUi u) (p : Fin l → ℝ) {ω : ℝ} (hω : 0 < ω)
    (i : Fin l) (ts : ℝ) :
    singleIntegral u p ω i.succ ts (ts + ditherPeriod ω) = 0 := by
  have hω0 : ω ≠ 0 := hω.ne'
  rw [singleIntegral]
  simp_rw [scaledInput_succ]
  rw [intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_mul_left (u i) hω0 (a := ts)
    (b := ts + ditherPeriod ω)
  have hshift : ω * (ts + ditherPeriod ω) = ω * ts + 2 * Real.pi := by
    rw [mul_add, mul_ditherPeriod hω0]
  have hper : (∫ s in (ω * ts)..(ω * ts + 2 * Real.pi), u i s) =
      ∫ s in (0 : ℝ)..(2 * Real.pi), u i s := by
    simpa [zero_add] using (hu.periodic i).intervalIntegral_add_eq (ω * ts) 0
  have hint0 : (∫ θ in ts..(ts + ditherPeriod ω), u i (ω * θ)) = 0 := by
    rw [hcomp, smul_eq_mul, hshift, hper, hu.integral_zero i, mul_zero]
  rw [hint0, mul_zero]

/-- Shift-invariance of the full-period iterated dither integral: for any start time $t_s \in
\mathbb{R}$, $V_{j+1, i+1}(t_s, t_s + T) = T \, \gamma_{ij}(\omega)$. -/
theorem AssumptionUi.doubleIntegral_add_ditherPeriod_eq_gammaCoeff {l : ℕ} {u : Fin l → ℝ → ℝ}
    (hu : AssumptionUi u) (p : Fin l → ℝ) {ω : ℝ} (hω : 0 < ω)
    (i j : Fin l) (ts : ℝ) :
    doubleIntegral u p ω j.succ i.succ ts (ts + ditherPeriod ω) =
      ditherPeriod ω * gammaCoeff u p i j ω := by
  have hω0 : ω ≠ 0 := hω.ne'
  set U : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, u i τ
  have hU_cont : Continuous U :=
    intervalIntegral.continuous_primitive (hu.intervalIntegrable i) 0
  have hU_per : Function.Periodic U (2 * Real.pi) := fun s ↦ by
    dsimp [U]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hu.intervalIntegrable i 0 s)
      (hu.intervalIntegrable i s (s + 2 * Real.pi))]
    have hper : (∫ τ in s..(s + 2 * Real.pi), u i τ) = ∫ τ in (0 : ℝ)..(2 * Real.pi), u i τ := by
      simpa [zero_add] using (hu.periodic i).intervalIntegral_add_eq s 0
    rw [hper, hu.integral_zero i, add_zero]
  have hVi : ∀ θ : ℝ, singleIntegral u p ω i.succ ts θ =
      ω ^ (p i - 1) * (U (ω * θ) - U (ω * ts)) := fun θ ↦ by
    rw [singleIntegral]
    simp_rw [scaledInput_succ]
    rw [intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_mul_left (u i) hω0 (a := ts) (b := θ)
    have hsplit : (∫ s in (ω * ts)..(ω * θ), u i s) = U (ω * θ) - U (ω * ts) := by
      dsimp [U]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hu.intervalIntegrable i 0 (ω * ts))
        (hu.intervalIntegrable i (ω * ts) (ω * θ))]
      ring
    have hrp1 : ω ^ p i * ω⁻¹ = ω ^ (p i - 1) := by
      rw [← Real.rpow_neg_one ω, ← Real.rpow_add hω, sub_eq_add_neg]
    calc ω ^ p i * ∫ τ in ts..θ, u i (ω * τ)
      _ = ω ^ p i * (ω⁻¹ * (U (ω * θ) - U (ω * ts))) := by
          rw [← smul_eq_mul (a := ω⁻¹), hcomp, hsplit]
      _ = (ω ^ p i * ω⁻¹) * (U (ω * θ) - U (ω * ts)) := by ring
      _ = ω ^ (p i - 1) * (U (ω * θ) - U (ω * ts)) := by rw [hrp1]
  rw [doubleIntegral]
  simp_rw [scaledInput_succ, hVi]
  have hrew : (fun θ ↦ ω ^ p j * u j (ω * θ) * (ω ^ (p i - 1) * (U (ω * θ) - U (ω * ts)))) =
      fun θ ↦ ω ^ (p i + p j - 1) *
        (u j (ω * θ) * U (ω * θ) - U (ω * ts) * u j (ω * θ)) := by
    ext θ
    have hrp : ω ^ p j * ω ^ (p i - 1) = ω ^ (p i + p j - 1) := by
      rw [← Real.rpow_add hω]; congr 1; ring
    calc ω ^ p j * u j (ω * θ) * (ω ^ (p i - 1) * (U (ω * θ) - U (ω * ts)))
      _ = (ω ^ p j * ω ^ (p i - 1)) *
            (u j (ω * θ) * U (ω * θ) - U (ω * ts) * u j (ω * θ)) := by ring
      _ = ω ^ (p i + p j - 1) *
            (u j (ω * θ) * U (ω * θ) - U (ω * ts) * u j (ω * θ)) := by rw [hrp]
  rw [hrew, intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun s ↦ u j s * U s - U (ω * ts) * u j s) hω0 (a := ts) (b := ts + ditherPeriod ω)
  have hshift : ω * (ts + ditherPeriod ω) = ω * ts + 2 * Real.pi := by
    rw [mul_add, mul_ditherPeriod hω0]
  have hint_uU : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ u j s * U s) volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    obtain ⟨M, hM⟩ :=
      (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn hU_cont.continuousOn
    refine Integrable.mono' (integrableOn_const (C := max M 0) measure_Ioc_lt_top.ne)
      ((hu.measurable j).aestronglyMeasurable.mul hU_cont.measurable.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [Real.norm_eq_abs, abs_mul]
    calc |u j s| * |U s|
      _ ≤ 1 * max M 0 := mul_le_mul (hu.abs_le_one j s)
          ((hM s (uIoc_subset_uIcc hs)).trans (le_max_left M 0)) (abs_nonneg _) zero_le_one
      _ = max M 0 := one_mul _
  have hper_prod : Function.Periodic (fun s ↦ u j s * U s) (2 * Real.pi) :=
    fun s ↦ by dsimp; rw [hu.periodic j s, hU_per s]
  have heval : (∫ s in (ω * ts)..(ω * ts + 2 * Real.pi),
      (u j s * U s - U (ω * ts) * u j s)) =
      ∫ s in (0 : ℝ)..(2 * Real.pi), ∫ τ in (0 : ℝ)..s, u j s * u i τ := by
    rw [intervalIntegral.integral_sub (hint_uU _ _)
      ((hu.intervalIntegrable j _ _).const_mul _),
      intervalIntegral.integral_const_mul]
    have hp1 : (∫ s in (ω * ts)..(ω * ts + 2 * Real.pi), u j s * U s) =
        ∫ s in (0 : ℝ)..(2 * Real.pi), u j s * U s := by
      simpa [zero_add] using hper_prod.intervalIntegral_add_eq (ω * ts) 0
    have hp2 : (∫ s in (ω * ts)..(ω * ts + 2 * Real.pi), u j s) =
        ∫ s in (0 : ℝ)..(2 * Real.pi), u j s := by
      simpa [zero_add] using (hu.periodic j).intervalIntegral_add_eq (ω * ts) 0
    rw [hp1, hp2, hu.integral_zero j, mul_zero, sub_zero]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp [U]
    rw [intervalIntegral.integral_const_mul]
  rw [hcomp, hshift, smul_eq_mul, heval, gammaCoeff_eq_rpow_mul_unitPeriod p i j hω,
    unitPeriodIteratedIntegral_def, ditherPeriod_def]
  field_simp [Real.pi_ne_zero, hω0]

/-! ### 3. Remainder and comparison terms -/

/-- Third-order spatial Lie-derivative remainder $R(t_s, t_e)$. -/
def termR {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ts te : ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin l, ∑ j : Fin (l + 1), ∑ m : Fin (l + 1),
    ω₁ ^ (p i + extPower p j + extPower p m) •
      ∫ θ in ts..te, u i (ω₁ * θ) •
        ∫ τ in ts..θ, extInput u j (ω₁ * τ) •
          ∫ σ in ts..τ, extInput u m (ω₁ * σ) •
            lieDeriv (f m) (lieDeriv (f j) (f i.succ)) σ
              (esTrajectory f u p ω₁ t₀ x₀ σ)

/-- First time-partial remainder $Q_{V_1}(t_s, t_e)$. -/
def termQV1 {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ts te : ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin l, ω₁ ^ p i •
    ∫ θ in ts..te, ∫ τ in ts..θ,
      u i (ω₁ * θ) • timePartial (f i.succ) τ (esTrajectory f u p ω₁ t₀ x₀ τ)

/-- Second time-partial remainder $Q_{V_2}(t_s, t_e)$ summing over all $1 \le i \le l$ and
$0 \le j \le l$. -/
def termQV2 {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ts te : ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin l, ∑ j : Fin (l + 1),
    ω₁ ^ (p i + extPower p j) •
      ∫ θ in ts..te, u i (ω₁ * θ) •
        ∫ τ in ts..θ, extInput u j (ω₁ * τ) •
          ∫ σ in ts..τ,
            timePartial (lieDeriv (f j) (f i.succ)) σ (esTrajectory f u p ω₁ t₀ x₀ σ)

/-- Truncated summation $1 \le i < l$ variant of $Q_{V_2}(t_s, t_e)$ omitting channel $i = l$. -/
def termQV2Verbatim {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ts te : ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ i.val + 1 < l), ∑ j : Fin (l + 1),
    ω₁ ^ (p i + extPower p j) •
      ∫ θ in ts..te, u i (ω₁ * θ) •
        ∫ τ in ts..θ, extInput u j (ω₁ * τ) •
          ∫ σ in ts..τ,
            timePartial (lieDeriv (f j) (f i.succ)) σ (esTrajectory f u p ω₁ t₀ x₀ σ)

/-- Drift-input cross remainder $Q_1(t_s, t_e)$. -/
def termQ1 {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ts te : ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin l,
    doubleIntegral u p ω₁ i.succ 0 ts te •
      lieDeriv (f 0) (f i.succ) ts (esTrajectory f u p ω₁ t₀ x₀ ts)

/-- Symmetric second-order dither product remainder $Q_{1T}(t_s, t_e)$. -/
def termQ1T {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ts te : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (∑ ij ∈ upperPairs l,
      (singleIntegral u p ω₁ ij.1.succ ts te * singleIntegral u p ω₁ ij.2.succ ts te) •
        lieDeriv (f ij.2.succ) (f ij.1.succ) ts (esTrajectory f u p ω₁ t₀ x₀ ts)) +
    (1 / 2 : ℝ) • ∑ i : Fin l,
      (singleIntegral u p ω₁ i.succ ts te ^ 2) •
        lieDeriv (f i.succ) (f i.succ) ts (esTrajectory f u p ω₁ t₀ x₀ ts)

/-- Leading oscillatory and Lie-bracket boundary term $H(t_s, t_e)$. -/
def termH {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ts te : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (∑ i : Fin l,
      singleIntegral u p ω₁ i.succ ts te • f i.succ ts (esTrajectory f u p ω₁ t₀ x₀ ts)) +
    ∑ ij ∈ upperPairs l,
      doubleIntegral u p ω₁ ij.2.succ ij.1.succ ts te •
        lieBracketField (f ij.1.succ) (f ij.2.succ) ts (esTrajectory f u p ω₁ t₀ x₀ ts)

/-- Integrated finite-frequency Lie-bracket drift $I(t_s, t_e)$. -/
def termI {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ts te : ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∫ θ in ts..te, ∑ ij ∈ upperPairs l,
    gammaCoeff u p ij.1 ij.2 ω₁ •
      lieBracketField (f ij.1.succ) (f ij.2.succ) θ (esTrajectory f u p ω₁ t₀ x₀ θ)

/-- Frozen-time versus running Lie-bracket variation remainder $R_{L1}(t_s, t_e)$. -/
def termRL1 {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ts te : ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∑ ij ∈ upperPairs l,
    gammaCoeff u p ij.1 ij.2 ω₁ •
      ∫ θ in ts..te,
        (lieBracketField (f ij.1.succ) (f ij.2.succ) ts (esTrajectory f u p ω₁ t₀ x₀ ts) -
          lieBracketField (f ij.1.succ) (f ij.2.succ) θ (esTrajectory f u p ω₁ t₀ x₀ θ))

/-- Combined period-grid and tail remainder $R_{T1}(t_0, t_1)$ using `termQV2`. -/
def termRT1 {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t₁ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  let r := periodCount t₀ t₁ ω₁
  let tr := gridTime t₀ ω₁ r
  (∑ q ∈ Finset.range r,
      (termQV1 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)) +
        termQV2 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)) +
        termQ1 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)) +
        termRL1 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)))) -
    termI f u p ω₁ t₀ x₀ tr t₁ +
    termQV1 f u p ω₁ t₀ x₀ tr t₁ +
    termQV2 f u p ω₁ t₀ x₀ tr t₁ +
    termQ1 f u p ω₁ t₀ x₀ tr t₁ +
    termQ1T f u p ω₁ t₀ x₀ tr t₁ +
    termH f u p ω₁ t₀ x₀ tr t₁

/-- Combined period-grid and tail remainder $R_{T1}(t_0, t_1)$ using `termQV2Verbatim`. -/
def termRT1Verbatim {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t₁ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  let r := periodCount t₀ t₁ ω₁
  let tr := gridTime t₀ ω₁ r
  (∑ q ∈ Finset.range r,
      (termQV1 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)) +
        termQV2Verbatim f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)) +
        termQ1 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)) +
        termRL1 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)))) -
    termI f u p ω₁ t₀ x₀ tr t₁ +
    termQV1 f u p ω₁ t₀ x₀ tr t₁ +
    termQV2Verbatim f u p ω₁ t₀ x₀ tr t₁ +
    termQ1 f u p ω₁ t₀ x₀ tr t₁ +
    termQ1T f u p ω₁ t₀ x₀ tr t₁ +
    termH f u p ω₁ t₀ x₀ tr t₁

/-- Drift difference
$J_0(\theta) = f_0(\theta, x_{\omega_1}(\theta)) - f_0(\theta, \bar{x}(\theta))$. -/
def termJ0 {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (θ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  f 0 θ (esTrajectory f u p ω₁ t₀ x₀ θ) - f 0 θ (lbsTrajectory f u p t₀ x₀ θ)

/-- Lie-bracket difference
$J_{ij}(\theta) = \gamma_{ij}(\omega_1) [f_i, f_j](\theta, x_{\omega_1}(\theta)) -
\lim_{\omega \to \infty} \gamma_{ij}(\omega) [f_i, f_j](\theta, \bar{x}(\theta))$. -/
def termJij {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (i j : Fin l) (θ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  gammaCoeff u p i j ω₁ •
      lieBracketField (f i.succ) (f j.succ) θ (esTrajectory f u p ω₁ t₀ x₀ θ) -
    lbsBracketTerm f u p i j θ (lbsTrajectory f u p t₀ x₀ θ)

theorem termR_def {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ts te : ℝ) :
    termR f u p ω₁ t₀ x₀ ts te =
      ∑ i : Fin l, ∑ j : Fin (l + 1), ∑ m : Fin (l + 1),
        ω₁ ^ (p i + extPower p j + extPower p m) •
          ∫ θ in ts..te, u i (ω₁ * θ) •
            ∫ τ in ts..θ, extInput u j (ω₁ * τ) •
              ∫ σ in ts..τ, extInput u m (ω₁ * σ) •
                lieDeriv (f m) (lieDeriv (f j) (f i.succ)) σ
                  (esTrajectory f u p ω₁ t₀ x₀ σ) := rfl

theorem termQV1_def {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ts te : ℝ) :
    termQV1 f u p ω₁ t₀ x₀ ts te =
      ∑ i : Fin l, ω₁ ^ p i •
        ∫ θ in ts..te, ∫ τ in ts..θ,
          u i (ω₁ * θ) • timePartial (f i.succ) τ (esTrajectory f u p ω₁ t₀ x₀ τ) := rfl

theorem termQV2_def {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ts te : ℝ) :
    termQV2 f u p ω₁ t₀ x₀ ts te =
      ∑ i : Fin l, ∑ j : Fin (l + 1),
        ω₁ ^ (p i + extPower p j) •
          ∫ θ in ts..te, u i (ω₁ * θ) •
            ∫ τ in ts..θ, extInput u j (ω₁ * τ) •
              ∫ σ in ts..τ,
                timePartial (lieDeriv (f j) (f i.succ)) σ (esTrajectory f u p ω₁ t₀ x₀ σ) := rfl

theorem termQV2Verbatim_def {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ts te : ℝ) :
    termQV2Verbatim f u p ω₁ t₀ x₀ ts te =
      ∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ i.val + 1 < l), ∑ j : Fin (l + 1),
        ω₁ ^ (p i + extPower p j) •
          ∫ θ in ts..te, u i (ω₁ * θ) •
            ∫ τ in ts..θ, extInput u j (ω₁ * τ) •
              ∫ σ in ts..τ,
                timePartial (lieDeriv (f j) (f i.succ)) σ (esTrajectory f u p ω₁ t₀ x₀ σ) := rfl

theorem termQ1_def {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ts te : ℝ) :
    termQ1 f u p ω₁ t₀ x₀ ts te =
      ∑ i : Fin l,
        doubleIntegral u p ω₁ i.succ 0 ts te •
          lieDeriv (f 0) (f i.succ) ts (esTrajectory f u p ω₁ t₀ x₀ ts) := rfl

theorem termQ1T_def {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ts te : ℝ) :
    termQ1T f u p ω₁ t₀ x₀ ts te =
      (∑ ij ∈ upperPairs l,
          (singleIntegral u p ω₁ ij.1.succ ts te * singleIntegral u p ω₁ ij.2.succ ts te) •
            lieDeriv (f ij.2.succ) (f ij.1.succ) ts (esTrajectory f u p ω₁ t₀ x₀ ts)) +
        (1 / 2 : ℝ) • ∑ i : Fin l,
          (singleIntegral u p ω₁ i.succ ts te ^ 2) •
            lieDeriv (f i.succ) (f i.succ) ts (esTrajectory f u p ω₁ t₀ x₀ ts) := rfl

theorem termH_def {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ts te : ℝ) :
    termH f u p ω₁ t₀ x₀ ts te =
      (∑ i : Fin l,
          singleIntegral u p ω₁ i.succ ts te • f i.succ ts (esTrajectory f u p ω₁ t₀ x₀ ts)) +
        ∑ ij ∈ upperPairs l,
          doubleIntegral u p ω₁ ij.2.succ ij.1.succ ts te •
            lieBracketField (f ij.1.succ) (f ij.2.succ) ts (esTrajectory f u p ω₁ t₀ x₀ ts) := rfl

theorem termI_def {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ts te : ℝ) :
    termI f u p ω₁ t₀ x₀ ts te =
      ∫ θ in ts..te, ∑ ij ∈ upperPairs l,
        gammaCoeff u p ij.1 ij.2 ω₁ •
          lieBracketField (f ij.1.succ) (f ij.2.succ) θ (esTrajectory f u p ω₁ t₀ x₀ θ) := rfl

theorem termRL1_def {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ts te : ℝ) :
    termRL1 f u p ω₁ t₀ x₀ ts te =
      ∑ ij ∈ upperPairs l,
        gammaCoeff u p ij.1 ij.2 ω₁ •
          ∫ θ in ts..te,
            (lieBracketField (f ij.1.succ) (f ij.2.succ) ts (esTrajectory f u p ω₁ t₀ x₀ ts) -
              lieBracketField (f ij.1.succ) (f ij.2.succ) θ (esTrajectory f u p ω₁ t₀ x₀ θ)) := rfl

theorem termRT1_def {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t₁ : ℝ) :
    termRT1 f u p ω₁ t₀ x₀ t₁ =
      let r := periodCount t₀ t₁ ω₁
      let tr := gridTime t₀ ω₁ r
      (∑ q ∈ Finset.range r,
          (termQV1 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)) +
            termQV2 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)) +
            termQ1 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)) +
            termRL1 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)))) -
        termI f u p ω₁ t₀ x₀ tr t₁ +
        termQV1 f u p ω₁ t₀ x₀ tr t₁ +
        termQV2 f u p ω₁ t₀ x₀ tr t₁ +
        termQ1 f u p ω₁ t₀ x₀ tr t₁ +
        termQ1T f u p ω₁ t₀ x₀ tr t₁ +
        termH f u p ω₁ t₀ x₀ tr t₁ := rfl

theorem termRT1Verbatim_def {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t₁ : ℝ) :
    termRT1Verbatim f u p ω₁ t₀ x₀ t₁ =
      let r := periodCount t₀ t₁ ω₁
      let tr := gridTime t₀ ω₁ r
      (∑ q ∈ Finset.range r,
          (termQV1 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)) +
            termQV2Verbatim f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)) +
            termQ1 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)) +
            termRL1 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)))) -
        termI f u p ω₁ t₀ x₀ tr t₁ +
        termQV1 f u p ω₁ t₀ x₀ tr t₁ +
        termQV2Verbatim f u p ω₁ t₀ x₀ tr t₁ +
        termQ1 f u p ω₁ t₀ x₀ tr t₁ +
        termQ1T f u p ω₁ t₀ x₀ tr t₁ +
        termH f u p ω₁ t₀ x₀ tr t₁ := rfl

theorem termJ0_def {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    termJ0 f u p ω₁ t₀ x₀ θ =
      f 0 θ (esTrajectory f u p ω₁ t₀ x₀ θ) - f 0 θ (lbsTrajectory f u p t₀ x₀ θ) := rfl

theorem termJij_def {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (ω₁ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (i j : Fin l) (θ : ℝ) :
    termJij f u p ω₁ t₀ x₀ i j θ =
      gammaCoeff u p i j ω₁ •
          lieBracketField (f i.succ) (f j.succ) θ (esTrajectory f u p ω₁ t₀ x₀ θ) -
        lbsBracketTerm f u p i j θ (lbsTrajectory f u p t₀ x₀ θ) := rfl

end

end Papers.arxiv_2409_03871
