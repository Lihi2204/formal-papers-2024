module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucy Martinez, "A symbolic computational
   approach to the generalized gambler's ruin problem in one and two dimensions",
   arXiv:2412.07667, https://arxiv.org/abs/2412.07667, DOI:
   https://doi.org/10.1080/10236198.2025.2603390. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized One-Dimensional Gambler's Ruin

This module formalizes Section 1.2, Section 2 (`\label{sec:general 1d}`, and the
variance/generating-function analysis), Examples 2.1–2.3, and the
Appendix A symbolic 1D reduction routines from Lucy Martinez,
*A symbolic computational approach to the generalized gambler's ruin problem in one and two
dimensions* (`arXiv:2412.07667`).

## Main declarations

- `OneDimStepTable`: step table `P = [[a₁, p₁], …, [aᵣ, pᵣ]]` with `a₁ < ⋯ < aᵣ`, `a₁ < 0 < aᵣ`,
  `∑ i, pᵢ = 1`, and `pᵣ ≠ 0`.
- `HasLeftZeroBoundary`, `HasRightOneBoundary`, `HasRightZeroBoundary`: boundary conditions on
  `[a₁ + 1, 0]` and `[N, N + aᵣ - 1]`.
- `SatisfiesGen1DProbRec`, `SatisfiesGen1DShiftedProbRec`, `gen1DProbRec_iff_shifted`,
  `shifted_index_mem_domain`: direct and shifted winning-probability recurrences and index bounds.
- `probSymCoeff`, `gen1DProb_iff_reduced_system`: symbolic propagation coefficients and reduction
  of the `(N - 1) × (N - 1)` winning-probability system to an `aᵣ × aᵣ` linear system.
- `SatisfiesGen1DExpRec`, `SatisfiesGen1DShiftedExpRec`, `gen1DExpRec_iff_shifted`, `expSymConst`,
  `gen1DExp_iff_reduced_system`: direct/shifted expected-duration recurrences and `aᵣ × aᵣ` system.
- `SatisfiesGen1DPGFRec`, `gen1DExitAtProb`, `gen1DPGF`, `gen1DPGF_satisfies`,
  `SatisfiesGen1DShiftedPGFRec`, `shiftedGen1DPGF_coeff_zero_rec`, `shiftedGen1DPGF_coeff_one_rec`,
  `gen1D_second_factorial_moment_rec`, `gen1DVariance`, `gen1DVariance_of_pgf`: formal power series
  duration PGF, explicit exit-duration witness, shifted PGF under `t ↦ z + 1`, first two factorial
  moment recurrences, and variance `V(x) = g(x) + h(x) - g(x)^2`.
- `example21Table`, `example22_direct_solution`, `example23_reduced_system`,
  `example23_display_typo_counterexample`, `fairCoinTable`, `ggr1d_fair_coin_prob_system`,
  `ggr1d_fair_coin_exp_system`: verification of Examples 2.1–2.3 and Appendix A (`GR1dPG` /
  `NewGR1dPG` and `GR1dLG` / `NewGR1dLG`).

## Source correspondence

- Section 1.2: generalized 1D gambler's ruin problem setup and probability table `P`.
- Section 2.1:
  winning-probability boundary conditions, shifted recurrence, index bounds, `aᵣ × aᵣ` linear
  system, and Examples 2.1–2.3.
- Section 2.2:
  expected-duration boundary conditions, shifted recurrence, and `aᵣ × aᵣ` linear system.
- Section 2.4: formal power series
  duration PGF, substitution `t ↦ z + 1`, Taylor expansion for `g(x)` and `h(x)`, and variance
  `V(x) = g(x) + h(x) - g(x)^2`.
- Appendix A: `GR1dPG`, `NewGR1dPG`, `GR1dLG`, and `NewGR1dLG`
  reduction on `N = 10`, `P = [[-1, 1/2], [1, 1/2]]`.

## Formalization Notes

- In the domain-bound derivation of Section 2.1, the strict inequality
  `a_i > a_1` is stated for all `1 ≤ i ≤ r - 1`, whereas at `i = 1` (`0`-indexed `i = 0`) one has
  `a_1 = a_1`, so at `x = a_r + 1` and `i = 1` the shifted index satisfies `x + a_i - a_r = a_1 + 1`
  (non-strict `a_1 + 1 ≤ x + a_i - a_r`, formalized in `shifted_index_mem_domain`).
- In Example 2.3, the display equation for `f(5)` prints
  `18 d_1 - 9 d_1` as a typographical slip for `18 d_1 - 9 d_2` (which fails at `d_1 = 1/5`,
  verified in `example23_display_typo_counterexample`); the subsequent system uses
  `1 = 18 d_1 - 9 d_2` and `1 = 27 d_2 - 34 d_1`, yielding `d_1 = 1/5` and `d_2 = 13/45`
  (formalized in `example23_reduced_system`).
-/

@[expose] public section

namespace Papers.arxiv_2412_07667

/-! ### Step-Size and Probability Table -/

/-- A one-dimensional gambler's ruin probability table `P = [[a₁, p₁], …, [aᵣ, pᵣ]]` with
strictly increasing integer step sizes `a₁ < ⋯ < aᵣ`, `a₁ < 0 < aᵣ`, total probability `1`, and
nonzero maximum-step probability `pᵣ ≠ 0`. -/
structure OneDimStepTable (r : ℕ) where
  /-- Positivity of the number of step outcomes `r ≥ 1`. -/
  hr : 1 ≤ r
  /-- Strictly increasing integer jump sizes `a₁ < a₂ < ⋯ < aᵣ`. -/
  steps : Fin r → ℤ
  /-- Transition probabilities `p₁, …, pᵣ` corresponding to `steps`. -/
  probs : Fin r → ℝ
  /-- The jump sizes are strictly increasing. -/
  strictMono : StrictMono steps
  /-- The smallest jump size `a₁` is strictly negative. -/
  first_neg : steps ⟨0, hr⟩ < 0
  /-- The largest jump size `aᵣ` is strictly positive. -/
  last_pos : 0 < steps ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  /-- The transition probabilities sum to `1`. -/
  sum_probs : ∑ i, probs i = 1
  /-- The transition probability `pᵣ` of the largest jump is nonzero. -/
  last_prob_ne_zero : probs ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ ≠ 0

/-- The minimum step size `a₁ < 0` in `T`. -/
def OneDimStepTable.minStep {r : ℕ} (T : OneDimStepTable r) : ℤ := T.steps ⟨0, T.hr⟩

/-- Unfolding lemma for `OneDimStepTable.minStep`. -/
theorem OneDimStepTable.minStep_def {r : ℕ} (T : OneDimStepTable r) :
    T.minStep = T.steps ⟨0, T.hr⟩ := rfl

/-- The maximum step size `aᵣ > 0` in `T`. -/
def OneDimStepTable.maxStep {r : ℕ} (T : OneDimStepTable r) : ℤ :=
  T.steps ⟨r - 1, Nat.sub_lt T.hr Nat.one_pos⟩

/-- Unfolding lemma for `OneDimStepTable.maxStep`. -/
theorem OneDimStepTable.maxStep_def {r : ℕ} (T : OneDimStepTable r) :
    T.maxStep = T.steps ⟨r - 1, Nat.sub_lt T.hr Nat.one_pos⟩ := rfl

/-- The maximum step size `aᵣ` as a natural number. -/
def OneDimStepTable.maxStepNat {r : ℕ} (T : OneDimStepTable r) : ℕ := T.maxStep.toNat

/-- Unfolding lemma for `OneDimStepTable.maxStepNat`. -/
theorem OneDimStepTable.maxStepNat_def {r : ℕ} (T : OneDimStepTable r) :
    T.maxStepNat = T.maxStep.toNat := rfl

/-- The probability `pᵣ ≠ 0` associated with the maximum step size `aᵣ`. -/
def OneDimStepTable.maxProb {r : ℕ} (T : OneDimStepTable r) : ℝ :=
  T.probs ⟨r - 1, Nat.sub_lt T.hr Nat.one_pos⟩

/-- Unfolding lemma for `OneDimStepTable.maxProb`. -/
theorem OneDimStepTable.maxProb_def {r : ℕ} (T : OneDimStepTable r) :
    T.maxProb = T.probs ⟨r - 1, Nat.sub_lt T.hr Nat.one_pos⟩ := rfl

/-- The minimum step `T.minStep` is strictly negative. -/
theorem OneDimStepTable.minStep_neg {r : ℕ} (T : OneDimStepTable r) : T.minStep < 0 := T.first_neg

/-- The maximum step `T.maxStep` is strictly positive. -/
theorem OneDimStepTable.maxStep_pos {r : ℕ} (T : OneDimStepTable r) : 0 < T.maxStep := T.last_pos

/-- The natural-number maximum step `T.maxStepNat` is strictly positive. -/
theorem OneDimStepTable.maxStepNat_pos {r : ℕ} (T : OneDimStepTable r) : 0 < T.maxStepNat :=
  Int.lt_toNat.mpr T.last_pos

/-- Casting `T.maxStepNat` to `ℤ` recovers `T.maxStep`. -/
@[simp]
theorem OneDimStepTable.coe_maxStepNat {r : ℕ} (T : OneDimStepTable r) :
    (T.maxStepNat : ℤ) = T.maxStep := Int.toNat_of_nonneg (le_of_lt T.last_pos)

/-- The maximum-step probability `T.maxProb` is nonzero. -/
theorem OneDimStepTable.maxProb_ne_zero {r : ℕ} (T : OneDimStepTable r) : T.maxProb ≠ 0 :=
  T.last_prob_ne_zero

/-- Every step size in `T` is bounded below by `T.minStep`. -/
theorem OneDimStepTable.minStep_le_step {r : ℕ} (T : OneDimStepTable r) (i : Fin r) :
    T.minStep ≤ T.steps i := T.strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))

/-- Every proper initial step size `aᵢ` (`i < r - 1`) is strictly less than `T.maxStep`. -/
theorem OneDimStepTable.step_lt_maxStep {r : ℕ} (T : OneDimStepTable r) (i : Fin (r - 1)) :
    T.steps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ < T.maxStep :=
  T.strictMono (Fin.mk_lt_mk.mpr i.2)

private lemma sum_fin_split {r : ℕ} (hr : 1 ≤ r) (F : Fin r → ℝ) :
    ∑ i : Fin r, F i =
      (∑ i : Fin (r - 1), F ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩) +
        F ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  rw [Fin.sum_univ_castSucc]; rfl

private lemma shifted_rec_iff {r : ℕ} (T : OneDimStepTable r) (N : ℕ) (f : ℤ → ℝ) (c : ℝ) :
    (∀ x : ℤ, 0 < x → x < (N : ℤ) → f x = (∑ i : Fin r, T.probs i * f (x + T.steps i)) + c) ↔
      (∀ x : ℤ, T.maxStep < x → x < (N : ℤ) + T.maxStep →
        f x = (1 / T.maxProb) * f (x - T.maxStep) -
          (1 / T.maxProb) * (∑ i : Fin (r - 1),
            T.probs ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ *
              f (x + T.steps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ - T.maxStep)) -
          c / T.maxProb) := by
  have hp : T.maxProb ≠ 0 := T.maxProb_ne_zero
  constructor
  · intro h x hx1 hx2
    have hrec := h (x - T.maxStep) (by omega) (by omega)
    rw [sum_fin_split T.hr] at hrec
    have hlast : T.probs ⟨r - 1, Nat.sub_lt T.hr Nat.one_pos⟩ *
        f (x - T.maxStep + T.steps ⟨r - 1, Nat.sub_lt T.hr Nat.one_pos⟩) = T.maxProb * f x := by
      rw [← T.maxProb_def, ← T.maxStep_def]; ring_nf
    have hsum : (∑ i : Fin (r - 1), T.probs ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ *
        f (x - T.maxStep + T.steps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩)) =
        ∑ i : Fin (r - 1), T.probs ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ *
          f (x + T.steps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ - T.maxStep) :=
      Finset.sum_congr rfl fun i _ => by ring_nf
    rw [hlast, hsum] at hrec
    calc f x = (T.maxProb * f x) / T.maxProb := by field_simp [hp]
      _ = (f (x - T.maxStep) - (∑ i : Fin (r - 1),
            T.probs ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ *
              f (x + T.steps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ - T.maxStep)) - c) /
            T.maxProb := congrArg (· / T.maxProb) (by linarith)
      _ = _ := by ring
  · intro h y hy1 hy2
    have hrec := h (y + T.maxStep) (by omega) (by omega)
    have hsub : y + T.maxStep - T.maxStep = y := by omega
    have hsum : (∑ i : Fin (r - 1), T.probs ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ *
        f (y + T.maxStep + T.steps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ - T.maxStep)) =
        ∑ i : Fin (r - 1), T.probs ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ *
          f (y + T.steps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩) :=
      Finset.sum_congr rfl fun i _ => by ring_nf
    rw [hsub, hsum] at hrec
    rw [sum_fin_split T.hr, ← T.maxProb_def, ← T.maxStep_def]
    have hmul : T.maxProb * f (y + T.maxStep) = f y - (∑ i : Fin (r - 1),
        T.probs ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ *
          f (y + T.steps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩)) - c := by
      rw [hrec]; field_simp [hp]
    linarith

/-! ### Section 2.1 & 2.2: Boundary Conditions, Recurrences & Symbolic Reduction -/

/-- Left absorbing boundary condition `f(k) = 0` for `a₁ + 1 ≤ k ≤ 0` (`-a₁` conditions). -/
def HasLeftZeroBoundary {r : ℕ} (T : OneDimStepTable r) (f : ℤ → ℝ) : Prop :=
  ∀ k : ℤ, T.minStep + 1 ≤ k → k ≤ 0 → f k = 0

/-- Right winning boundary condition `f(ℓ) = 1` for `N ≤ ℓ ≤ N + aᵣ - 1` (`aᵣ` conditions). -/
def HasRightOneBoundary {r : ℕ} (T : OneDimStepTable r) (N : ℕ) (f : ℤ → ℝ) : Prop :=
  ∀ ℓ : ℤ, (N : ℤ) ≤ ℓ → ℓ ≤ (N : ℤ) + T.maxStep - 1 → f ℓ = 1

/-- Right absorbing zero boundary condition `g(ℓ) = 0` for `N ≤ ℓ ≤ N + aᵣ - 1`. -/
def HasRightZeroBoundary {r : ℕ} (T : OneDimStepTable r) (N : ℕ) (g : ℤ → ℝ) : Prop :=
  ∀ ℓ : ℤ, (N : ℤ) ≤ ℓ → ℓ ≤ (N : ℤ) + T.maxStep - 1 → g ℓ = 0

/-- Direct interior winning-probability recurrence `f(x) = ∑ i, pᵢ f(x + aᵢ)` for `0 < x < N`. -/
def SatisfiesGen1DProbRec {r : ℕ} (T : OneDimStepTable r) (N : ℕ) (f : ℤ → ℝ) : Prop :=
  ∀ x : ℤ, 0 < x → x < (N : ℤ) → f x = ∑ i : Fin r, T.probs i * f (x + T.steps i)

/-- Forward-shifted winning-probability recurrence via `x ↦ x - aᵣ` on `aᵣ < x < N + aᵣ`. -/
def SatisfiesGen1DShiftedProbRec {r : ℕ} (T : OneDimStepTable r) (N : ℕ) (f : ℤ → ℝ) : Prop :=
  ∀ x : ℤ, T.maxStep < x → x < (N : ℤ) + T.maxStep →
    f x = (1 / T.maxProb) * f (x - T.maxStep) -
      (1 / T.maxProb) * ∑ i : Fin (r - 1),
        T.probs ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ *
          f (x + T.steps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ - T.maxStep)

/-- Equivalence of direct and forward-shifted winning-probability recurrences. -/
theorem gen1DProbRec_iff_shifted {r : ℕ} (T : OneDimStepTable r) (N : ℕ) (f : ℤ → ℝ) :
    SatisfiesGen1DProbRec T N f ↔ SatisfiesGen1DShiftedProbRec T N f := by
  simpa [SatisfiesGen1DProbRec, SatisfiesGen1DShiftedProbRec] using shifted_rec_iff T N f 0

/-- Direct interior expected-duration recurrence `g(x) = ∑ i, pᵢ g(x + aᵢ) + 1` on `0 < x < N`. -/
def SatisfiesGen1DExpRec {r : ℕ} (T : OneDimStepTable r) (N : ℕ) (g : ℤ → ℝ) : Prop :=
  ∀ x : ℤ, 0 < x → x < (N : ℤ) → g x = (∑ i : Fin r, T.probs i * g (x + T.steps i)) + 1

/-- Forward-shifted expected-duration recurrence via `x ↦ x - aᵣ` on `aᵣ < x < N + aᵣ`. -/
def SatisfiesGen1DShiftedExpRec {r : ℕ} (T : OneDimStepTable r) (N : ℕ) (g : ℤ → ℝ) : Prop :=
  ∀ x : ℤ, T.maxStep < x → x < (N : ℤ) + T.maxStep →
    g x = (1 / T.maxProb) * g (x - T.maxStep) -
      (1 / T.maxProb) * (∑ i : Fin (r - 1),
        T.probs ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ *
          g (x + T.steps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ - T.maxStep)) -
      (1 / T.maxProb)

/-- Equivalence of direct and forward-shifted expected-duration recurrences. -/
theorem gen1DExpRec_iff_shifted {r : ℕ} (T : OneDimStepTable r) (N : ℕ) (g : ℤ → ℝ) :
    SatisfiesGen1DExpRec T N g ↔ SatisfiesGen1DShiftedExpRec T N g := by
  simpa [SatisfiesGen1DExpRec, SatisfiesGen1DShiftedExpRec] using shifted_rec_iff T N g 1

/-- For `aᵣ + 1 ≤ x ≤ N + aᵣ - 1` and `0 ≤ i < r - 1`, the shifted evaluation index
`x + aᵢ - aᵣ` lies strictly below `x` inside `[a₁ + 1, N + aᵣ - 1]`, and when `x = aᵣ + 1` it
lies at most at `aᵣ`. -/
theorem shifted_index_mem_domain {r : ℕ} (T : OneDimStepTable r) (N : ℕ) {x : ℤ}
    (hx1 : T.maxStep + 1 ≤ x) (hx2 : x ≤ (N : ℤ) + T.maxStep - 1) (i : Fin (r - 1)) :
    let idx := x + T.steps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ - T.maxStep
    T.minStep + 1 ≤ idx ∧ idx < x ∧ idx ≤ (N : ℤ) + T.maxStep - 1 ∧
      (x = T.maxStep + 1 → idx ≤ T.maxStep) := by
  dsimp only
  have hmin := T.minStep_le_step ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩
  have hmax := T.step_lt_maxStep i
  exact ⟨by omega, by omega, by omega, fun hx => by omega⟩

/-- Symbolic propagation coefficients `probSymCoeff T x j` expressing `f(x)` as a linear
combination of `d_j = f(j + 1)` (`0 ≤ j < aᵣ`), defined by well-founded recursion on
`(x - a₁).toNat`. -/
noncomputable def probSymCoeff {r : ℕ} (T : OneDimStepTable r) (x : ℤ) (j : Fin T.maxStepNat) : ℝ :=
  if hx0 : x ≤ 0 then 0
  else if hxmax : x ≤ T.maxStep then
    if x = (j.1 : ℤ) + 1 then 1 else 0
  else
    (1 / T.maxProb) * probSymCoeff T (x - T.maxStep) j -
      (1 / T.maxProb) * ∑ i : Fin (r - 1),
        T.probs ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ *
          probSymCoeff T (x + T.steps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ - T.maxStep) j
termination_by (x - T.minStep).toNat
decreasing_by
  · have hmin := T.minStep_neg; have hmax := T.maxStep_pos; omega
  · have hstep := T.step_lt_maxStep i
    have hlow := T.minStep_le_step ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩; omega

/-- `probSymCoeff` vanishes for `x ≤ 0`. -/
theorem probSymCoeff_of_nonpos {r : ℕ} (T : OneDimStepTable r) {x : ℤ} (hx : x ≤ 0)
    (j : Fin T.maxStepNat) : probSymCoeff T x j = 0 := by
  rw [probSymCoeff]; exact dite_eq_left hx

/-- `probSymCoeff` acts as the Kronecker delta on `1 ≤ x ≤ aᵣ`. -/
theorem probSymCoeff_of_mem_Icc {r : ℕ} (T : OneDimStepTable r) {x : ℤ} (hx1 : 1 ≤ x)
    (hx2 : x ≤ T.maxStep) (j : Fin T.maxStepNat) :
    probSymCoeff T x j = if x = (j.1 : ℤ) + 1 then 1 else 0 := by
  rw [probSymCoeff, dite_eq_right (fun h => absurd h (by omega)), dite_eq_left hx2]

/-- `probSymCoeff` satisfies the forward-shifted recurrence for `x > aᵣ`. -/
theorem probSymCoeff_of_gt {r : ℕ} (T : OneDimStepTable r) {x : ℤ} (hx : T.maxStep < x)
    (j : Fin T.maxStepNat) :
    probSymCoeff T x j =
      (1 / T.maxProb) * probSymCoeff T (x - T.maxStep) j -
        (1 / T.maxProb) * ∑ i : Fin (r - 1),
          T.probs ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ *
            probSymCoeff T
              (x + T.steps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ - T.maxStep) j := by
  have hmax := T.maxStep_pos
  rw [probSymCoeff, dite_eq_right (fun h => absurd h (by omega)),
    dite_eq_right (fun h => absurd h (by omega))]

/-- Affine inhomogeneous constant term `expSymConst T x` propagated by the shifted
expected-duration recurrence from zero initial values on `x ≤ aᵣ`. -/
noncomputable def expSymConst {r : ℕ} (T : OneDimStepTable r) (x : ℤ) : ℝ :=
  if hxmax : x ≤ T.maxStep then 0
  else
    (1 / T.maxProb) * expSymConst T (x - T.maxStep) -
      (1 / T.maxProb) * (∑ i : Fin (r - 1),
        T.probs ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ *
          expSymConst T (x + T.steps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ - T.maxStep)) -
      (1 / T.maxProb)
termination_by (x - T.minStep).toNat
decreasing_by
  · have hmin := T.minStep_neg; have hmax := T.maxStep_pos; omega
  · have hstep := T.step_lt_maxStep i
    have hlow := T.minStep_le_step ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩; omega

/-- `expSymConst` vanishes for `x ≤ aᵣ`. -/
theorem expSymConst_of_le {r : ℕ} (T : OneDimStepTable r) {x : ℤ} (hx : x ≤ T.maxStep) :
    expSymConst T x = 0 := by
  rw [expSymConst]; exact dite_eq_left hx

/-- `expSymConst` satisfies the inhomogeneous shifted recurrence for `x > aᵣ`. -/
theorem expSymConst_of_gt {r : ℕ} (T : OneDimStepTable r) {x : ℤ} (hx : T.maxStep < x) :
    expSymConst T x =
      (1 / T.maxProb) * expSymConst T (x - T.maxStep) -
        (1 / T.maxProb) * (∑ i : Fin (r - 1),
          T.probs ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ *
            expSymConst T
              (x + T.steps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ - T.maxStep)) -
        (1 / T.maxProb) := by
  rw [expSymConst]; exact dite_eq_right (fun h => absurd h (by omega))

private noncomputable def symEval {r : ℕ} (T : OneDimStepTable r) (c : ℝ)
    (d : Fin T.maxStepNat → ℝ) (x : ℤ) : ℝ :=
  c * expSymConst T x + ∑ j : Fin T.maxStepNat, probSymCoeff T x j * d j

private lemma symEval_of_nonpos {r : ℕ} (T : OneDimStepTable r) (c : ℝ)
    (d : Fin T.maxStepNat → ℝ) {x : ℤ} (hx : x ≤ 0) : symEval T c d x = 0 := by
  have hmax := T.maxStep_pos
  simp [symEval, @expSymConst_of_le r T x (by omega), probSymCoeff_of_nonpos T hx]

private lemma symEval_of_mem_Icc {r : ℕ} (T : OneDimStepTable r) (c : ℝ)
    (d : Fin T.maxStepNat → ℝ) {x : ℤ} (hx1 : 1 ≤ x) (hx2 : x ≤ T.maxStep) :
    symEval T c d x = d ⟨(x - 1).toNat, by have := T.coe_maxStepNat; omega⟩ := by
  unfold symEval
  let idx : Fin T.maxStepNat := ⟨(x - 1).toNat, by have := T.coe_maxStepNat; omega⟩
  have hidx : x = (idx.1 : ℤ) + 1 := by dsimp [idx]; omega
  rw [expSymConst_of_le T hx2, mul_zero, zero_add, Finset.sum_eq_single idx]
  · rw [probSymCoeff_of_mem_Icc T hx1 hx2, ite_eq_left hidx, one_mul]
  · intro j _ hj
    rw [probSymCoeff_of_mem_Icc T hx1 hx2,
      ite_eq_right (fun heq => hj (Fin.ext (by omega))), zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma symEval_of_gt {r : ℕ} (T : OneDimStepTable r) (c : ℝ)
    (d : Fin T.maxStepNat → ℝ) {x : ℤ} (hx : T.maxStep < x) :
    symEval T c d x =
      (1 / T.maxProb) * symEval T c d (x - T.maxStep) -
        (1 / T.maxProb) * (∑ i : Fin (r - 1),
          T.probs ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ *
            symEval T c d
              (x + T.steps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ - T.maxStep)) -
        c / T.maxProb := by
  unfold symEval
  simp_rw [expSymConst_of_gt T hx, probSymCoeff_of_gt T hx, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hswap : (∑ j : Fin T.maxStepNat, (∑ i : Fin (r - 1),
      T.probs ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ *
        probSymCoeff T
          (x + T.steps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ - T.maxStep) j) * d j) =
      ∑ i : Fin (r - 1), T.probs ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ *
        ∑ j : Fin T.maxStepNat,
          probSymCoeff T
            (x + T.steps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ - T.maxStep) j * d j := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hswap]; simp_rw [mul_add, Finset.sum_add_distrib]
  have hc : (∑ i : Fin (r - 1), T.probs ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ *
      (c * expSymConst T
        (x + T.steps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ - T.maxStep))) =
      c * ∑ i : Fin (r - 1), T.probs ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ *
        expSymConst T (x + T.steps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ - T.maxStep) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hc]; ring

private lemma reduced_system_iff {r : ℕ} (T : OneDimStepTable r) (N : ℕ) (f : ℤ → ℝ) (c b : ℝ) :
    (HasLeftZeroBoundary T f ∧
      (∀ ℓ : ℤ, (N : ℤ) ≤ ℓ → ℓ ≤ (N : ℤ) + T.maxStep - 1 → f ℓ = b) ∧
      (∀ x : ℤ, 0 < x → x < (N : ℤ) → f x = (∑ i : Fin r, T.probs i * f (x + T.steps i)) + c)) ↔
      (∀ x : ℤ, T.minStep + 1 ≤ x → x ≤ (N : ℤ) + T.maxStep - 1 →
        f x = symEval T c (fun j => f ((j.1 : ℤ) + 1)) x) ∧
      (∀ m : Fin T.maxStepNat,
        symEval T c (fun j => f ((j.1 : ℤ) + 1)) ((N : ℤ) + (m.1 : ℤ)) = b) := by
  have hmin := T.minStep_neg; have hmax := T.maxStep_pos; have hmaxNat := T.coe_maxStepNat
  constructor
  · rintro ⟨hL, hR, hRec⟩
    have hS := (shifted_rec_iff T N f c).mp hRec
    have hgen : ∀ x : ℤ, T.minStep + 1 ≤ x → x ≤ (N : ℤ) + T.maxStep - 1 →
        f x = symEval T c (fun j => f ((j.1 : ℤ) + 1)) x := by
      suffices h : ∀ n : ℕ, ∀ x : ℤ, (x - T.minStep).toNat = n →
          T.minStep + 1 ≤ x → x ≤ (N : ℤ) + T.maxStep - 1 →
          f x = symEval T c (fun j => f ((j.1 : ℤ) + 1)) x from
        fun x hx1 hx2 => h (x - T.minStep).toNat x rfl hx1 hx2
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro x hn hx1 hx2
        by_cases hx0 : x ≤ 0
        · rw [hL x hx1 hx0, symEval_of_nonpos T c _ hx0]
        · by_cases hxmax : x ≤ T.maxStep
          · rw [symEval_of_mem_Icc T c _ (by omega) hxmax]; congr 1; dsimp only; omega
          · have hxgt : T.maxStep < x := Int.not_le.mp hxmax
            rw [hS x hxgt (by omega), symEval_of_gt T c _ hxgt,
              ih (x - T.maxStep - T.minStep).toNat (by omega) (x - T.maxStep) rfl
                (by omega) (by omega)]
            congr 3
            refine Finset.sum_congr rfl fun i _ => ?_
            have hdom := shifted_index_mem_domain T N (by omega) hx2 i
            dsimp only at hdom
            rw [ih (x + T.steps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ - T.maxStep -
              T.minStep).toNat (by omega) _ rfl hdom.1 hdom.2.2.1]
    refine ⟨hgen, fun m => ?_⟩
    rw [← hgen ((N : ℤ) + (m.1 : ℤ)) (by omega) (by omega)]
    exact hR ((N : ℤ) + (m.1 : ℤ)) (by omega) (by omega)
  · rintro ⟨hgen, hsys⟩
    refine ⟨fun k hk1 hk2 => ?_, fun ℓ hℓ1 hℓ2 => ?_, ?_⟩
    · rw [hgen k hk1 (by omega)]; exact symEval_of_nonpos T c _ hk2
    · let m : Fin T.maxStepNat := ⟨(ℓ - (N : ℤ)).toNat, by omega⟩
      have hℓeq : (N : ℤ) + (m.1 : ℤ) = ℓ := by dsimp [m]; omega
      rw [hgen ℓ (by omega) hℓ2, ← hℓeq]; exact hsys m
    · rw [shifted_rec_iff]
      intro x hx1 hx2
      have hx_lo : T.minStep + 1 ≤ x := by omega
      have hx_hi : x ≤ (N : ℤ) + T.maxStep - 1 := by omega
      rw [hgen x hx_lo hx_hi, hgen (x - T.maxStep) (by omega) (by omega)]
      have hsum : (∑ i : Fin (r - 1), T.probs ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ *
          f (x + T.steps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ - T.maxStep)) =
          ∑ i : Fin (r - 1), T.probs ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ *
            symEval T c (fun j => f ((j.1 : ℤ) + 1))
              (x + T.steps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩ - T.maxStep) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hdom := shifted_index_mem_domain T N (by omega) hx_hi i
        dsimp only at hdom; rw [hgen _ hdom.1 hdom.2.2.1]
      rw [hsum]; exact symEval_of_gt T c _ hx1

/-- Main 1D winning-probability symbolic reduction theorem: `f` solves the two-sided boundary
value problem on `[a₁ + 1, N + aᵣ - 1]` if and only if `f` is generated on `[a₁ + 1, N + aᵣ - 1]`
by `probSymCoeff` from `d j = f (j + 1)` and `d` solves the `aᵣ × aᵣ` linear system
`∑ j, probSymCoeff T (N + m) j * d j = 1` for `0 ≤ m < aᵣ`. -/
theorem gen1DProb_iff_reduced_system {r : ℕ} (T : OneDimStepTable r) (N : ℕ) (f : ℤ → ℝ) :
    (HasLeftZeroBoundary T f ∧ HasRightOneBoundary T N f ∧ SatisfiesGen1DProbRec T N f) ↔
      (∀ x : ℤ, T.minStep + 1 ≤ x → x ≤ (N : ℤ) + T.maxStep - 1 →
        f x = ∑ j : Fin T.maxStepNat, probSymCoeff T x j * f ((j.1 : ℤ) + 1)) ∧
      (∀ m : Fin T.maxStepNat,
        ∑ j : Fin T.maxStepNat,
          probSymCoeff T ((N : ℤ) + (m.1 : ℤ)) j * f ((j.1 : ℤ) + 1) = 1) := by
  simpa [HasRightOneBoundary, SatisfiesGen1DProbRec, symEval] using reduced_system_iff T N f 0 1

/-- Main 1D expected-duration symbolic reduction theorem: `g` solves the two-sided boundary
value problem on `[a₁ + 1, N + aᵣ - 1]` if and only if `g` is generated on `[a₁ + 1, N + aᵣ - 1]`
by `expSymConst` and `probSymCoeff` from `d j = g (j + 1)` and `d` solves the `aᵣ × aᵣ`
inhomogeneous linear system `expSymConst T (N + m) + ∑ j, probSymCoeff T (N + m) j * d j = 0`. -/
theorem gen1DExp_iff_reduced_system {r : ℕ} (T : OneDimStepTable r) (N : ℕ) (g : ℤ → ℝ) :
    (HasLeftZeroBoundary T g ∧ HasRightZeroBoundary T N g ∧ SatisfiesGen1DExpRec T N g) ↔
      (∀ x : ℤ, T.minStep + 1 ≤ x → x ≤ (N : ℤ) + T.maxStep - 1 →
        g x = expSymConst T x +
          ∑ j : Fin T.maxStepNat, probSymCoeff T x j * g ((j.1 : ℤ) + 1)) ∧
      (∀ m : Fin T.maxStepNat,
        expSymConst T ((N : ℤ) + (m.1 : ℤ)) +
          ∑ j : Fin T.maxStepNat,
            probSymCoeff T ((N : ℤ) + (m.1 : ℤ)) j * g ((j.1 : ℤ) + 1) = 0) := by
  simpa [HasRightZeroBoundary, SatisfiesGen1DExpRec, symEval] using reduced_system_iff T N g 1 0

/-! ### Section 2.4: Probability Generating Function & Variance -/

/-- Left absorbing boundary condition `F(k) = 1` for `a₁ + 1 ≤ k ≤ 0` on the duration PGF. -/
def HasLeftOnePGFBoundary {r : ℕ} (T : OneDimStepTable r) (F : ℤ → PowerSeries ℝ) : Prop :=
  ∀ k : ℤ, T.minStep + 1 ≤ k → k ≤ 0 → F k = 1

/-- Right absorbing boundary condition `F(ℓ) = 1` for `N ≤ ℓ ≤ N + aᵣ - 1` on the duration
PGF. -/
def HasRightOnePGFBoundary {r : ℕ} (T : OneDimStepTable r) (N : ℕ)
    (F : ℤ → PowerSeries ℝ) : Prop :=
  ∀ ℓ : ℤ, (N : ℤ) ≤ ℓ → ℓ ≤ (N : ℤ) + T.maxStep - 1 → F ℓ = 1

/-- Probability generating function recurrence `F(x, t) = t ∑ i, pᵢ F(x + aᵢ, t)` for
`0 < x < N` with boundary values `1` on `[a₁ + 1, 0]` and `[N, N + aᵣ - 1]`. -/
def SatisfiesGen1DPGFRec {r : ℕ} (T : OneDimStepTable r) (N : ℕ)
    (F : ℤ → PowerSeries ℝ) : Prop :=
  HasLeftOnePGFBoundary T F ∧ HasRightOnePGFBoundary T N F ∧
    ∀ x : ℤ, 0 < x → x < (N : ℤ) →
      F x = PowerSeries.X * ∑ i : Fin r, T.probs i • F (x + T.steps i)

/-- Probability `gen1DExitAtProb T N k x` that a walk starting at `x` exits `(0, N)` into
`[a₁ + 1, 0] ∪ [N, N + aᵣ - 1]` in exact duration `k` steps. -/
def gen1DExitAtProb {r : ℕ} (T : OneDimStepTable r) (N : ℕ) : ℕ → ℤ → ℝ
  | 0, x =>
      if (T.minStep + 1 ≤ x ∧ x ≤ 0) ∨ ((N : ℤ) ≤ x ∧ x ≤ (N : ℤ) + T.maxStep - 1) then 1
      else 0
  | k + 1, x =>
      if 0 < x ∧ x < (N : ℤ) then
        ∑ i : Fin r, T.probs i * gen1DExitAtProb T N k (x + T.steps i)
      else 0

/-- Canonical formal power series probability generating function
`F(x, t) = ∑_{k ≥ 0} ℙ_x(τ = k) t^k` of the 1D exit duration. -/
noncomputable def gen1DPGF {r : ℕ} (T : OneDimStepTable r) (N : ℕ) (x : ℤ) :
    PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ gen1DExitAtProb T N k x

/-- `gen1DPGF T N` satisfies the 1D duration PGF boundary-value recurrence for every step
table `T` and target `N`. -/
theorem gen1DPGF_satisfies {r : ℕ} (T : OneDimStepTable r) (N : ℕ) :
    SatisfiesGen1DPGFRec T N (gen1DPGF T N) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk1 hk2
    ext n
    rcases n with _ | n
    · simp [gen1DPGF, gen1DExitAtProb, hk1, hk2]
    · simp [gen1DPGF, gen1DExitAtProb, PowerSeries.coeff_one,
        show ¬(0 < k ∧ k < (N : ℤ)) by omega]
  · intro ℓ hℓ1 hℓ2
    ext n
    rcases n with _ | n
    · simp [gen1DPGF, gen1DExitAtProb, hℓ1, hℓ2]
    · simp [gen1DPGF, gen1DExitAtProb, PowerSeries.coeff_one,
        show ¬(0 < ℓ ∧ ℓ < (N : ℤ)) by omega]
  · intro x hx1 hx2
    ext n
    rcases n with _ | n
    · simp [gen1DPGF, gen1DExitAtProb, PowerSeries.coeff_zero_X_mul, show ¬(x ≤ 0) by omega,
        show ¬((N : ℤ) ≤ x) by omega]
    · simp [gen1DPGF, gen1DExitAtProb, PowerSeries.coeff_succ_X_mul, map_sum, smul_eq_mul,
        hx1, hx2]

/-- Shifted duration PGF recurrence `G(x, z) = (1 + z) ∑ i, pᵢ G(x + aᵢ, z)` (`main.tex:341`,
obtained from `t ↦ z + 1`) with boundary values `1` on `[a₁ + 1, 0]` and `[N, N + aᵣ - 1]`. -/
def SatisfiesGen1DShiftedPGFRec {r : ℕ} (T : OneDimStepTable r) (N : ℕ)
    (G : ℤ → PowerSeries ℝ) : Prop :=
  HasLeftOnePGFBoundary T G ∧ HasRightOnePGFBoundary T N G ∧
    ∀ x : ℤ, 0 < x → x < (N : ℤ) →
      G x = (1 + PowerSeries.X) * ∑ i : Fin r, T.probs i • G (x + T.steps i)

private lemma pgf_sum_coeff_zero {r : ℕ} (T : OneDimStepTable r) (N : ℕ) {G : ℤ → PowerSeries ℝ}
    (h0 : ∀ y : ℤ, T.minStep + 1 ≤ y → y ≤ (N : ℤ) + T.maxStep - 1 →
      PowerSeries.coeff 0 (G y) = 1)
    {x : ℤ} (hx1 : 0 < x) (hx2 : x < (N : ℤ)) :
    PowerSeries.coeff 0 (∑ i : Fin r, T.probs i • G (x + T.steps i)) = 1 := by
  rw [map_sum]
  calc _ = ∑ i : Fin r, T.probs i * 1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [PowerSeries.coeff_smul, smul_eq_mul]
          have hmin := T.minStep_le_step i
          have hmax : T.steps i ≤ T.maxStep :=
            T.strictMono.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2))
          rw [h0 (x + T.steps i) (by omega) (by omega)]
    _ = (∑ i : Fin r, T.probs i) * 1 := by rw [Finset.sum_mul]
    _ = 1 := by rw [T.sum_probs, mul_one]

/-- Under `t ↦ z + 1`, the constant coefficient `PowerSeries.coeff 0 (G x)` equals `1` on
`0 < x < N` when `PowerSeries.coeff 0 (G y) = 1` on `[a₁ + 1, N + aᵣ - 1]`. -/
theorem shiftedGen1DPGF_coeff_zero_rec {r : ℕ} (T : OneDimStepTable r) (N : ℕ)
    {G : ℤ → PowerSeries ℝ} (hG : SatisfiesGen1DShiftedPGFRec T N G)
    (h0 : ∀ y : ℤ, T.minStep + 1 ≤ y → y ≤ (N : ℤ) + T.maxStep - 1 →
      PowerSeries.coeff 0 (G y) = 1)
    {x : ℤ} (hx1 : 0 < x) (hx2 : x < (N : ℤ)) :
    PowerSeries.coeff 0 (G x) = 1 := by
  rw [hG.2.2 x hx1 hx2, add_mul, one_mul, map_add, PowerSeries.coeff_zero_X_mul, add_zero,
    pgf_sum_coeff_zero T N h0 hx1 hx2]

/-- The linear coefficient `g(x) = PowerSeries.coeff 1 (G x)` of the shifted PGF solves
the expected-duration recurrence `SatisfiesGen1DExpRec` with zero boundary conditions on
`[a₁ + 1, 0]` and `[N, N + aᵣ - 1]`. -/
theorem shiftedGen1DPGF_coeff_one_rec {r : ℕ} (T : OneDimStepTable r) (N : ℕ)
    {G : ℤ → PowerSeries ℝ} (hG : SatisfiesGen1DShiftedPGFRec T N G)
    (h0 : ∀ y : ℤ, T.minStep + 1 ≤ y → y ≤ (N : ℤ) + T.maxStep - 1 →
      PowerSeries.coeff 0 (G y) = 1) :
    let g : ℤ → ℝ := fun x => PowerSeries.coeff 1 (G x)
    HasLeftZeroBoundary T g ∧ HasRightZeroBoundary T N g ∧ SatisfiesGen1DExpRec T N g := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk1 hk2; simp [hG.1 k hk1 hk2, PowerSeries.coeff_one]
  · intro ℓ hℓ1 hℓ2; simp [hG.2.1 ℓ hℓ1 hℓ2, PowerSeries.coeff_one]
  · intro x hx1 hx2; dsimp only
    rw [hG.2.2 x hx1 hx2, add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
      pgf_sum_coeff_zero T N h0 hx1 hx2, map_sum]
    simp_rw [PowerSeries.coeff_smul, smul_eq_mul]

/-- Extracting the `z^2` coefficient of `G(x, z)` shows that the second factorial moment
`h(x) = 2 * PowerSeries.coeff 2 (G x)` satisfies
`h(x) - ∑ i, pᵢ h(x + aᵢ) = 2 ∑ i, pᵢ g(x + aᵢ)` with zero boundary conditions. -/
theorem gen1D_second_factorial_moment_rec {r : ℕ} (T : OneDimStepTable r) (N : ℕ)
    {G : ℤ → PowerSeries ℝ} (hG : SatisfiesGen1DShiftedPGFRec T N G) :
    let g : ℤ → ℝ := fun x => PowerSeries.coeff 1 (G x)
    let h : ℤ → ℝ := fun x => 2 * PowerSeries.coeff 2 (G x)
    HasLeftZeroBoundary T h ∧ HasRightZeroBoundary T N h ∧
      ∀ x : ℤ, 0 < x → x < (N : ℤ) →
        h x - ∑ i : Fin r, T.probs i * h (x + T.steps i) =
          2 * ∑ i : Fin r, T.probs i * g (x + T.steps i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk1 hk2; simp [hG.1 k hk1 hk2, PowerSeries.coeff_one]
  · intro ℓ hℓ1 hℓ2; simp [hG.2.1 ℓ hℓ1 hℓ2, PowerSeries.coeff_one]
  · intro x hx1 hx2; dsimp only
    rw [hG.2.2 x hx1 hx2, add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, map_sum,
      map_sum]
    simp_rw [PowerSeries.coeff_smul, smul_eq_mul]
    have hmul : (∑ i : Fin r, T.probs i * (2 * PowerSeries.coeff 2 (G (x + T.steps i)))) =
        2 * ∑ i : Fin r, T.probs i * PowerSeries.coeff 2 (G (x + T.steps i)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hmul]; ring

/-- Variance `V(x) = g(x) + h(x) - g(x)^2` from the first and second factorial moments. -/
def gen1DVariance (g h : ℤ → ℝ) (x : ℤ) : ℝ := g x + h x - (g x) ^ 2

/-- Unfolding lemma for `gen1DVariance`. -/
theorem gen1DVariance_def (g h : ℤ → ℝ) (x : ℤ) : gen1DVariance g h x = g x + h x - (g x) ^ 2 := rfl

/-- Expression of `gen1DVariance` in terms of the Taylor coefficients of `G(x, z)`. -/
theorem gen1DVariance_of_pgf (G : ℤ → PowerSeries ℝ) (x : ℤ) :
    gen1DVariance (fun y => PowerSeries.coeff 1 (G y))
      (fun y => 2 * PowerSeries.coeff 2 (G y)) x =
      PowerSeries.coeff 1 (G x) + 2 * PowerSeries.coeff 2 (G x) -
        (PowerSeries.coeff 1 (G x)) ^ 2 := rfl

/-! ### Examples 2.1–2.3 and Appendix A (`GGR1d.txt`) Verification -/

/-- Probability table `P = [[-2, 1/2], [1, 1/4], [2, 1/4]]` from Example 2.1. -/
noncomputable def example21Table : OneDimStepTable 3 where
  hr := by norm_num
  steps := ![(-2 : ℤ), 1, 2]
  probs := ![(1 / 2 : ℝ), 1 / 4, 1 / 4]
  strictMono := by decide
  first_neg := by simp
  last_pos := by simp
  sum_probs := by simp [Fin.sum_univ_three]; norm_num
  last_prob_ne_zero := by simp

private lemma sum_fin_one {n : ℕ} (hn : n = 1) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ := by subst hn; simp

private lemma sum_fin_two {n : ℕ} (hn : n = 2) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn; exact Fin.sum_univ_two (f := f)

private lemma example21_step_rec {x : ℤ} (hx : 2 < x) (j : Fin example21Table.maxStepNat) :
    probSymCoeff example21Table x j =
      4 * probSymCoeff example21Table (x - 2) j -
        2 * probSymCoeff example21Table (x - 4) j -
        probSymCoeff example21Table (x - 1) j := by
  rw [probSymCoeff_of_gt example21Table hx, Fin.sum_univ_two]
  change (1 / (1 / 4 : ℝ)) * probSymCoeff example21Table (x - 2) j -
      (1 / (1 / 4 : ℝ)) * ((1 / 2 : ℝ) * probSymCoeff example21Table (x + (-2) - 2) j +
        (1 / 4 : ℝ) * probSymCoeff example21Table (x + 1 - 2) j) = _
  have h1 : x + (-2) - 2 = x - 4 := by omega
  have h2 : x + 1 - 2 = x - 1 := by omega
  rw [h1, h2]; ring

/-- Direct `4 × 4` solution for `N = 5` and `P = [[-2, 1/2], [1, 1/4], [2, 1/4]]` from
Example 2.2: `f(1) = 1/5`, `f(2) = 13/45`, `f(3) = 23/45`, `f(4) = 29/45`. -/
theorem example22_direct_solution {f : ℤ → ℝ}
    (hL : HasLeftZeroBoundary example21Table f) (hR : HasRightOneBoundary example21Table 5 f)
    (hP : SatisfiesGen1DProbRec example21Table 5 f) :
    f 1 = 1 / 5 ∧ f 2 = 13 / 45 ∧ f 3 = 23 / 45 ∧ f 4 = 29 / 45 := by
  have hm1 := hL (-1) (by decide) (by decide); have h0 := hL 0 (by decide) (by decide)
  have h5 := hR 5 (by decide) (by decide); have h6 := hR 6 (by decide) (by decide)
  have e1 := hP 1 (by decide) (by decide); have e2 := hP 2 (by decide) (by decide)
  have e3 := hP 3 (by decide) (by decide); have e4 := hP 4 (by decide) (by decide)
  rw [Fin.sum_univ_three] at e1 e2 e3 e4
  change f 1 = (1 / 2) * f (-1) + (1 / 4) * f 2 + (1 / 4) * f 3 at e1
  change f 2 = (1 / 2) * f 0 + (1 / 4) * f 3 + (1 / 4) * f 4 at e2
  change f 3 = (1 / 2) * f 1 + (1 / 4) * f 4 + (1 / 4) * f 5 at e3
  change f 4 = (1 / 2) * f 2 + (1 / 4) * f 5 + (1 / 4) * f 6 at e4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Reduced `2 × 2` linear system `18 d₁ - 9 d₂ = 1` and `-34 d₁ + 27 d₂ = 1` for `N = 5` and
`P = [[-2, 1/2], [1, 1/4], [2, 1/4]]` from Example 2.3, uniquely solved by `d₁ = 1/5` and
`d₂ = 13/45`. -/
theorem example23_reduced_system (d : Fin 2 → ℝ) :
    ((∑ j : Fin example21Table.maxStepNat,
        probSymCoeff example21Table 5 j * d ⟨j.1, j.2⟩ = 1) ∧
      (∑ j : Fin example21Table.maxStepNat,
        probSymCoeff example21Table 6 j * d ⟨j.1, j.2⟩ = 1)) ↔
      (d 0 = 1 / 5 ∧ d 1 = 13 / 45) := by
  let j0 : Fin example21Table.maxStepNat := ⟨0, by decide⟩
  let j1 : Fin example21Table.maxStepNat := ⟨1, by decide⟩
  have hcm1 : ∀ j, probSymCoeff example21Table (-1) j = 0 :=
    fun j => probSymCoeff_of_nonpos example21Table (by decide) j
  have hc0 : ∀ j, probSymCoeff example21Table 0 j = 0 :=
    fun j => probSymCoeff_of_nonpos example21Table (by decide) j
  have hc10 : probSymCoeff example21Table 1 j0 = 1 :=
    (probSymCoeff_of_mem_Icc example21Table (by decide) (by decide) j0).trans (ite_eq_left rfl)
  have hc11 : probSymCoeff example21Table 1 j1 = 0 :=
    (probSymCoeff_of_mem_Icc example21Table (by decide) (by decide) j1).trans
      (ite_eq_right (by decide))
  have hc20 : probSymCoeff example21Table 2 j0 = 0 :=
    (probSymCoeff_of_mem_Icc example21Table (by decide) (by decide) j0).trans
      (ite_eq_right (by decide))
  have hc21 : probSymCoeff example21Table 2 j1 = 1 :=
    (probSymCoeff_of_mem_Icc example21Table (by decide) (by decide) j1).trans (ite_eq_left rfl)
  have hc30 : probSymCoeff example21Table 3 j0 = 4 := by
    rw [example21_step_rec (by decide)]; norm_num [hcm1, hc10, hc20]
  have hc31 : probSymCoeff example21Table 3 j1 = -1 := by
    rw [example21_step_rec (by decide)]; norm_num [hcm1, hc11, hc21]
  have hc40 : probSymCoeff example21Table 4 j0 = -4 := by
    rw [example21_step_rec (by decide)]; norm_num [hc20, hc0, hc30]
  have hc41 : probSymCoeff example21Table 4 j1 = 5 := by
    rw [example21_step_rec (by decide)]; norm_num [hc21, hc0, hc31]
  have hc50 : probSymCoeff example21Table 5 j0 = 18 := by
    rw [example21_step_rec (by decide)]; norm_num [hc30, hc10, hc40]
  have hc51 : probSymCoeff example21Table 5 j1 = -9 := by
    rw [example21_step_rec (by decide)]; norm_num [hc31, hc11, hc41]
  have hc60 : probSymCoeff example21Table 6 j0 = -34 := by
    rw [example21_step_rec (by decide)]; norm_num [hc40, hc20, hc50]
  have hc61 : probSymCoeff example21Table 6 j1 = 27 := by
    rw [example21_step_rec (by decide)]; norm_num [hc41, hc21, hc51]
  rw [sum_fin_two (rfl : example21Table.maxStepNat = 2),
    sum_fin_two (rfl : example21Table.maxStepNat = 2), hc50, hc51, hc60, hc61]
  change 18 * d 0 + -9 * d 1 = 1 ∧ -34 * d 0 + 27 * d 1 = 1 ↔ _
  exact ⟨fun ⟨h5, h6⟩ => ⟨by linarith, by linarith⟩, fun ⟨hd0, hd1⟩ => ⟨by linarith, by linarith⟩⟩

/-- Counterexample verifying that the typographical slip `18 d₁ - 9 d₁ = 1` printed in
Example 2.3 (`main.tex:279`) fails at the true solution `d₁ = 1/5`. -/
theorem example23_display_typo_counterexample :
    18 * (1 / 5 : ℝ) - 9 * (1 / 5 : ℝ) ≠ 1 := by
  norm_num

/-- Classical fair-coin probability table `P = [[-1, 1/2], [1, 1/2]]` from Appendix A
(`GGR1d.txt`). -/
noncomputable def fairCoinTable : OneDimStepTable 2 where
  hr := by norm_num
  steps := ![(-1 : ℤ), 1]
  probs := ![(1 / 2 : ℝ), 1 / 2]
  strictMono := by decide
  first_neg := by simp
  last_pos := by simp
  sum_probs := by simp [Fin.sum_univ_two]; norm_num
  last_prob_ne_zero := by simp

private lemma fairCoin_probSymCoeff_nat (k : ℕ) :
    probSymCoeff fairCoinTable (k : ℤ) ⟨0, by decide⟩ = (k : ℝ) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | k
    · rw [probSymCoeff_of_nonpos fairCoinTable (by decide)]; simp
    · rw [probSymCoeff_of_mem_Icc fairCoinTable (by decide) (by decide)]; simp
    · rw [probSymCoeff_of_gt fairCoinTable (by change (1 : ℤ) < (k + 1 + 1 : ℕ); omega),
        sum_fin_one rfl]
      change (1 / (1 / 2 : ℝ)) *
          probSymCoeff fairCoinTable (((k + 1 + 1 : ℕ) : ℤ) - 1) ⟨0, by decide⟩ -
        (1 / (1 / 2 : ℝ)) * ((1 / 2 : ℝ) *
          probSymCoeff fairCoinTable (((k + 1 + 1 : ℕ) : ℤ) + (-1) - 1) ⟨0, by decide⟩) = _
      rw [show ((k + 1 + 1 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) by omega,
        show ((k + 1 + 1 : ℕ) : ℤ) + (-1) - 1 = (k : ℤ) by omega,
        ih (k + 1) (by omega), ih k (by omega)]
      push_cast; ring

private lemma fairCoin_expSymConst_nat (k : ℕ) :
    expSymConst fairCoinTable (k : ℤ) = -((k : ℝ) * ((k : ℝ) - 1)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | k
    · rw [expSymConst_of_le fairCoinTable (by decide)]; simp
    · rw [expSymConst_of_le fairCoinTable (by decide)]; simp
    · rw [expSymConst_of_gt fairCoinTable (by change (1 : ℤ) < (k + 1 + 1 : ℕ); omega),
        sum_fin_one rfl]
      change (1 / (1 / 2 : ℝ)) * expSymConst fairCoinTable (((k + 1 + 1 : ℕ) : ℤ) - 1) -
        (1 / (1 / 2 : ℝ)) * ((1 / 2 : ℝ) *
          expSymConst fairCoinTable (((k + 1 + 1 : ℕ) : ℤ) + (-1) - 1)) - (1 / (1 / 2 : ℝ)) = _
      rw [show ((k + 1 + 1 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) by omega,
        show ((k + 1 + 1 : ℕ) : ℤ) + (-1) - 1 = (k : ℤ) by omega,
        ih (k + 1) (by omega), ih k (by omega)]
      push_cast; ring

/-- Verification of Appendix A (`GR1dPG` / `NewGR1dPG` on `N = 10`, `P = [[-1, 1/2], [1, 1/2]]`):
the `1 × 1` reduced system gives `d 0 = 1 / 10` and `f(k) = k / 10` for `0 ≤ k ≤ 10`. -/
theorem ggr1d_fair_coin_prob_system {f : ℤ → ℝ}
    (hL : HasLeftZeroBoundary fairCoinTable f) (hR : HasRightOneBoundary fairCoinTable 10 f)
    (hP : SatisfiesGen1DProbRec fairCoinTable 10 f) :
    f 1 = 1 / 10 ∧ ∀ k : ℕ, k ≤ 10 → f (k : ℤ) = (k : ℝ) / 10 := by
  obtain ⟨hgen, hsys⟩ := (gen1DProb_iff_reduced_system fairCoinTable 10 f).mp ⟨hL, hR, hP⟩
  have hm := hsys ⟨0, by decide⟩
  rw [sum_fin_one (rfl : fairCoinTable.maxStepNat = 1),
    show (10 : ℕ) + (0 : ℕ) = ((10 : ℕ) : ℤ) by decide, fairCoin_probSymCoeff_nat 10] at hm
  have hd : f 1 = 1 / 10 := by norm_num at hm; linarith
  refine ⟨hd, fun k hk => ?_⟩
  rw [hgen (k : ℤ) (by change (-1 : ℤ) + 1 ≤ k; omega) (by change (k : ℤ) ≤ 10 + 1 - 1; omega),
    sum_fin_one (rfl : fairCoinTable.maxStepNat = 1)]
  change probSymCoeff fairCoinTable (k : ℤ) ⟨0, by decide⟩ * f 1 = (k : ℝ) / 10
  rw [fairCoin_probSymCoeff_nat k, hd]; ring

/-- Verification of Appendix A (`GR1dLG` / `NewGR1dLG` on `N = 10`, `P = [[-1, 1/2], [1, 1/2]]`):
the `1 × 1` reduced system gives `d 0 = 9` and `g(k) = k * (10 - k)` for `0 ≤ k ≤ 10`. -/
theorem ggr1d_fair_coin_exp_system {g : ℤ → ℝ}
    (hL : HasLeftZeroBoundary fairCoinTable g) (hR : HasRightZeroBoundary fairCoinTable 10 g)
    (hE : SatisfiesGen1DExpRec fairCoinTable 10 g) :
    g 1 = 9 ∧ ∀ k : ℕ, k ≤ 10 → g (k : ℤ) = (k : ℝ) * (10 - (k : ℝ)) := by
  obtain ⟨hgen, hsys⟩ := (gen1DExp_iff_reduced_system fairCoinTable 10 g).mp ⟨hL, hR, hE⟩
  have hm := hsys ⟨0, by decide⟩
  rw [sum_fin_one (rfl : fairCoinTable.maxStepNat = 1),
    show (10 : ℕ) + (0 : ℕ) = ((10 : ℕ) : ℤ) by decide, fairCoin_expSymConst_nat 10,
    fairCoin_probSymCoeff_nat 10] at hm
  have hd : g 1 = 9 := by norm_num at hm; linarith
  refine ⟨hd, fun k hk => ?_⟩
  rw [hgen (k : ℤ) (by change (-1 : ℤ) + 1 ≤ k; omega) (by change (k : ℤ) ≤ 10 + 1 - 1; omega),
    sum_fin_one (rfl : fairCoinTable.maxStepNat = 1)]
  change expSymConst fairCoinTable (k : ℤ) +
      probSymCoeff fairCoinTable (k : ℤ) ⟨0, by decide⟩ * g 1 = (k : ℝ) * (10 - (k : ℝ))
  rw [fairCoin_expSymConst_nat k, fairCoin_probSymCoeff_nat k, hd]; ring

end Papers.arxiv_2412_07667

end
