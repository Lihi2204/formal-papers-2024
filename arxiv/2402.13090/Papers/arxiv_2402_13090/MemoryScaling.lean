module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Schmitz, Manuel Schaller, Matthias
   Voigt, Karl Worthmann, "Fast and memory-efficient optimization for large-scale data-driven
   predictive control", arXiv:2402.13090 (v1), https://arxiv.org/abs/2402.13090. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Persistency-of-Excitation Dimensions and Dense-vs-Trajectory Memory Scaling

This module formalizes the minimal persistency-of-excitation signal-length and decision-dimension
formulas together with the dense-Hessian versus data-trajectory storage comparison from Section 2
(`\label{rm:length}` and `\label{tab:mem_cons}`, `main.tex`, lines 140–143 and 177–203) of Philipp
Schmitz, Manuel Schaller, Matthias Voigt, and Karl Worthmann, *"Fast and memory-efficient
optimization for large-scale data-driven predictive control"* (`arXiv:2402.13090v1`):

1. **Minimal persistency-of-excitation dimensions**: `minPESignalLength` ($(m + 1)(L + n) - 1$),
   `minPEDecisionDim` ($(L + n)m + n$), exact `ℕ`-subtraction-guarded identity
   `minPESignalLength_sub_add_one` (and iff characterization `minPESignalLength_sub_add_one_iff`),
   and linear growth bounds in $n$, $m$, and $L$.
2. **Dense-matrix versus trajectory storage scaling**: `denseMatrixEntryCount` ($(N - L + 1)^2$) and
   `trajectoryEntryCount` ($N(n + m)$), proving the lower bound
   `minPEDecisionDim_sq_le_denseMatrixEntryCount`, pointwise trajectory memory dominance
   `trajectoryEntryCount_minPESignalLength_le_denseMatrixEntryCount`, and strict asymptotic storage
   advantage `trajectoryEntryCount_isLittleO_denseMatrixEntryCount_horizon` (`=o[Filter.atTop]`) as
   the prediction horizon $L \to \infty$ whenever $1 \le m$.

## Main declarations

- `Papers.«arxiv-2402.13090».minPESignalLength`, `Papers.«arxiv-2402.13090».minPEDecisionDim`,
  `Papers.«arxiv-2402.13090».denseMatrixEntryCount`,
  `Papers.«arxiv-2402.13090».trajectoryEntryCount`.
- `Papers.«arxiv-2402.13090».minPESignalLength_sub_add_one_iff`,
  `Papers.«arxiv-2402.13090».minPESignalLength_sub_add_one`,
  `Papers.«arxiv-2402.13090».minPEDecisionDim_sq_le_denseMatrixEntryCount`,
  `Papers.«arxiv-2402.13090».trajectoryEntryCount_minPESignalLength_le_denseMatrixEntryCount`,
  `Papers.«arxiv-2402.13090».trajectoryEntryCount_isLittleO_denseMatrixEntryCount_horizon`.

## Source correspondence

In `main.tex` (`arXiv:2402.13090v1`):
- Persistency-of-excitation signal-length bound (`\label{rm:length}`, `main.tex:140–143`):
  `minPESignalLength`, `minPEDecisionDim`, `minPESignalLength_add_one`,
  `minPESignalLength_sub_add_one`.
- Dense-Hessian versus data-trajectory storage (`\label{tab:mem_cons}`, `main.tex:177–203`):
  `denseMatrixEntryCount`, `trajectoryEntryCount`, `minPEDecisionDim_sq_le_denseMatrixEntryCount`,
  `trajectoryEntryCount_minPESignalLength_le_denseMatrixEntryCount`,
  `trajectoryEntryCount_isLittleO_denseMatrixEntryCount_horizon`.
-/

@[expose] public section

namespace Papers.arxiv_2402_13090

/-! ### 1. Minimal persistency-of-excitation dimensions -/

/-- Minimal data-trajectory length `(m + 1) * (L + n) - 1` required for persistency of excitation
of order `L + n` in a discrete-time linear system with state dimension `n`, input dimension `m`,
and prediction horizon `L`. -/
def minPESignalLength (n m L : ℕ) : ℕ :=
  (m + 1) * (L + n) - 1

/-- Minimal column dimension `(L + n) * m + n` of the Hankel predictor and quadratic-program
decision variable `z` at the minimal persistently exciting signal length. -/
def minPEDecisionDim (n m L : ℕ) : ℕ :=
  (L + n) * m + n

/-- Number of scalar entries `(N - L + 1) ^ 2` required to store the dense square `(N - L + 1)`
DeePC Hessian matrix `S` for data length `N` and horizon `L`. -/
def denseMatrixEntryCount (N L : ℕ) : ℕ :=
  (N - L + 1) ^ 2

/-- Number of scalar entries `N * (n + m)` required to store a state-input data trajectory of
length `N` in `ℝ^n × ℝ^m`. -/
def trajectoryEntryCount (N n m : ℕ) : ℕ :=
  N * (n + m)

/-- Definitional unfolding of `minPESignalLength`. -/
theorem minPESignalLength_def (n m L : ℕ) :
    minPESignalLength n m L = (m + 1) * (L + n) - 1 :=
  rfl

/-- Definitional unfolding of `minPEDecisionDim`. -/
theorem minPEDecisionDim_def (n m L : ℕ) :
    minPEDecisionDim n m L = (L + n) * m + n :=
  rfl

/-- Definitional unfolding of `denseMatrixEntryCount`. -/
theorem denseMatrixEntryCount_def (N L : ℕ) :
    denseMatrixEntryCount N L = (N - L + 1) ^ 2 :=
  rfl

/-- Definitional unfolding of `trajectoryEntryCount`. -/
theorem trajectoryEntryCount_def (N n m : ℕ) :
    trajectoryEntryCount N n m = N * (n + m) :=
  rfl

@[simp, grind =]
theorem minPESignalLength_zero_input (n L : ℕ) :
    minPESignalLength n 0 L = L + n - 1 := by
  simp [minPESignalLength]

@[simp, grind =]
theorem minPESignalLength_zero_state_zero_horizon (m : ℕ) :
    minPESignalLength 0 m 0 = 0 := by
  simp [minPESignalLength]

@[simp, grind =]
theorem minPEDecisionDim_zero_input (n L : ℕ) :
    minPEDecisionDim n 0 L = n := by
  simp [minPEDecisionDim]

@[simp, grind =]
theorem minPEDecisionDim_zero_state (m L : ℕ) :
    minPEDecisionDim 0 m L = L * m := by
  simp [minPEDecisionDim]

@[simp, grind =]
theorem minPEDecisionDim_zero_horizon (n m : ℕ) :
    minPEDecisionDim n m 0 = n * m + n := by
  simp [minPEDecisionDim]

@[simp, grind =]
theorem denseMatrixEntryCount_self (L : ℕ) :
    denseMatrixEntryCount L L = 1 := by
  simp [denseMatrixEntryCount]

@[simp, grind =]
theorem trajectoryEntryCount_zero_left (n m : ℕ) :
    trajectoryEntryCount 0 n m = 0 := by
  simp [trajectoryEntryCount]

@[simp, grind =]
theorem trajectoryEntryCount_zero_zero (N : ℕ) :
    trajectoryEntryCount N 0 0 = 0 := by
  simp [trajectoryEntryCount]

/-- Exact additive decomposition `(L + n) * m + n + L = (m + 1) * (L + n)` before subtraction. -/
theorem minPEDecisionDim_add_horizon (n m L : ℕ) :
    minPEDecisionDim n m L + L = (m + 1) * (L + n) := by
  rw [minPEDecisionDim_def]
  ring

/-- Adding `1` to `minPESignalLength n m L` recovers `(m + 1) * (L + n)` whenever `1 ≤ L + n`. -/
theorem minPESignalLength_add_one {n m L : ℕ} (hLn : 1 ≤ L + n) :
    minPESignalLength n m L + 1 = (m + 1) * (L + n) := by
  rw [minPESignalLength_def]
  have hprod : 1 ≤ (m + 1) * (L + n) := Nat.mul_le_mul (Nat.le_add_left 1 m) hLn
  omega

/-- For `1 ≤ L`, the input dimension `m` is bounded above by `minPEDecisionDim n m L`. -/
theorem input_le_minPEDecisionDim {n m L : ℕ} (hL : 1 ≤ L) :
    m ≤ minPEDecisionDim n m L := by
  rw [minPEDecisionDim_def]
  calc
    m = 1 * m := (one_mul m).symm
    _ ≤ (L + n) * m := Nat.mul_le_mul_right m (by omega)
    _ ≤ (L + n) * m + n := Nat.le_add_right _ _

/-- For `1 ≤ m`, the prediction horizon `L` is bounded above by `minPEDecisionDim n m L`. -/
theorem horizon_le_minPEDecisionDim {n m L : ℕ} (hm : 1 ≤ m) :
    L ≤ minPEDecisionDim n m L := by
  rw [minPEDecisionDim_def]
  calc
    L ≤ (L + n) * 1 := by omega
    _ ≤ (L + n) * m := Nat.mul_le_mul_left (L + n) hm
    _ ≤ (L + n) * m + n := Nat.le_add_right _ _

/-- Linear upper bound on `minPEDecisionDim n m L` in the state dimension `n` when `L ≤ n`. -/
theorem minPEDecisionDim_le_mul_state {n m L : ℕ} (hLn : L ≤ n) :
    minPEDecisionDim n m L ≤ (2 * m + 1) * n := by
  rw [minPEDecisionDim_def]
  have hadd : L + n ≤ 2 * n := by omega
  calc
    (L + n) * m + n ≤ (2 * n) * m + n := Nat.add_le_add_right (Nat.mul_le_mul_right m hadd) n
    _ = (2 * m + 1) * n := by ring

/-- Linear upper bound on `minPEDecisionDim n m L` in the input dimension `m` when `n ≤ m`. -/
theorem minPEDecisionDim_le_mul_input {n m L : ℕ} (hnm : n ≤ m) :
    minPEDecisionDim n m L ≤ (L + n + 1) * m := by
  rw [minPEDecisionDim_def]
  calc
    (L + n) * m + n ≤ (L + n) * m + m := Nat.add_le_add_left hnm _
    _ = (L + n + 1) * m := by ring

/-- Linear upper bound on `minPEDecisionDim n m L` in the horizon `L` when `1 ≤ L`. -/
theorem minPEDecisionDim_le_mul_horizon {n m L : ℕ} (hL : 1 ≤ L) :
    minPEDecisionDim n m L ≤ (m + n * m + n) * L := by
  rw [minPEDecisionDim_def]
  calc
    (L + n) * m + n = m * L + (n * m + n) * 1 := by ring
    _ ≤ m * L + (n * m + n) * L := Nat.add_le_add_left (Nat.mul_le_mul_left _ hL) _
    _ = (m + n * m + n) * L := by ring

/-- Linear upper bound on `minPESignalLength n m L` in the state dimension `n` when `1 ≤ n`. -/
theorem minPESignalLength_le_mul_state {n m L : ℕ} (hn : 1 ≤ n) :
    minPESignalLength n m L ≤ (m + 1) * (L + 1) * n := by
  rw [minPESignalLength_def]
  have hLn : L + n ≤ (L + 1) * n := by
    calc
      L + n ≤ L * n + n := Nat.add_le_add_right (Nat.le_mul_of_pos_right L hn) n
      _ = (L + 1) * n := by ring
  calc
    (m + 1) * (L + n) - 1 ≤ (m + 1) * (L + n) := Nat.sub_le _ _
    _ ≤ (m + 1) * ((L + 1) * n) := Nat.mul_le_mul_left (m + 1) hLn
    _ = (m + 1) * (L + 1) * n := by ring

/-- For `1 ≤ n + m` and `1 ≤ L`, the minimal decision dimension `(L + n) * m + n` is positive. -/
theorem minPEDecisionDim_pos {n m L : ℕ} (hnm : 1 ≤ n + m) (hL : 1 ≤ L) :
    0 < minPEDecisionDim n m L := by
  rw [minPEDecisionDim_def]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · omega
  · exact Nat.add_pos_left (Nat.mul_pos (by omega) hm) n

/-- For `1 ≤ n`, `1 ≤ m`, and `1 ≤ L`, the minimal decision dimension is at least `3`. -/
theorem three_le_minPEDecisionDim {n m L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L) :
    3 ≤ minPEDecisionDim n m L := by
  rw [minPEDecisionDim_def]
  have hmul : 2 ≤ (L + n) * m := by
    calc
      2 = 2 * 1 := by ring
      _ ≤ (L + n) * m := Nat.mul_le_mul (by omega) hm
  omega

/-- Whenever `1 ≤ n + m` and `1 ≤ L`, the minimal persistently exciting length is at least `L`, so
the `ℕ` subtraction `minPESignalLength n m L - L` does not truncate. -/
theorem le_minPESignalLength {n m L : ℕ} (hnm : 1 ≤ n + m) (hL : 1 ≤ L) :
    L ≤ minPESignalLength n m L := by
  have hpos : 1 ≤ minPEDecisionDim n m L := minPEDecisionDim_pos hnm hL
  have hsum : minPEDecisionDim n m L + L = (m + 1) * (L + n) := minPEDecisionDim_add_horizon n m L
  rw [minPESignalLength_def, ← hsum]
  omega

/-- Any data length `N ≥ minPESignalLength n m L` satisfies `L ≤ N` when `1 ≤ n + m` and `1 ≤ L`,
ensuring `N - L` in `denseMatrixEntryCount N L` does not truncate. -/
theorem le_of_minPESignalLength_le {n m L N : ℕ} (hnm : 1 ≤ n + m) (hL : 1 ≤ L)
    (hN : minPESignalLength n m L ≤ N) :
    L ≤ N :=
  (le_minPESignalLength hnm hL).trans hN

/-- Exact characterization of when `minPESignalLength n m L - L + 1` equals `minPEDecisionDim n m L`
in `ℕ` arithmetic: equality holds if and only if `1 ≤ minPEDecisionDim n m L` (avoiding `ℕ`
truncation at `minPEDecisionDim n m L = 0`, where `(L - 1) - L + 1 = 1 ≠ 0`). -/
theorem minPESignalLength_sub_add_one_iff (n m L : ℕ) :
    minPESignalLength n m L - L + 1 = minPEDecisionDim n m L ↔ 1 ≤ minPEDecisionDim n m L := by
  have hsum : minPEDecisionDim n m L + L = (m + 1) * (L + n) := minPEDecisionDim_add_horizon n m L
  rw [minPESignalLength_def, ← hsum]
  omega

/-- At the minimal persistently exciting signal length, the Hankel column count `N - L + 1` equals
`minPEDecisionDim n m L = (L + n) * m + n` whenever `1 ≤ n + m` and `1 ≤ L`. -/
theorem minPESignalLength_sub_add_one {n m L : ℕ} (hnm : 1 ≤ n + m) (hL : 1 ≤ L) :
    minPESignalLength n m L - L + 1 = minPEDecisionDim n m L :=
  (minPESignalLength_sub_add_one_iff n m L).mpr (minPEDecisionDim_pos hnm hL)

/-- Under persistency-of-excitation length `minPESignalLength n m L ≤ N` with `1 ≤ L`, the Hankel
column dimension `N - L + 1` is at least `minPEDecisionDim n m L = (L + n) * m + n`. -/
theorem minPEDecisionDim_le_sub_add_one {n m L N : ℕ} (hL : 1 ≤ L)
    (hN : minPESignalLength n m L ≤ N) :
    minPEDecisionDim n m L ≤ N - L + 1 := by
  rcases Nat.eq_zero_or_pos (n + m) with hzero | hnm
  · have hn : n = 0 := by omega
    have hm : m = 0 := by omega
    simp [hn, hm]
  · rw [← minPESignalLength_sub_add_one hnm hL]
    exact Nat.add_le_add_right (Nat.sub_le_sub_right hN L) 1

/-! ### 2. Dense-matrix versus trajectory memory scaling -/

/-- Under persistency-of-excitation length `minPESignalLength n m L ≤ N` with `1 ≤ L`, storing the
dense `(N - L + 1) × (N - L + 1)` matrix `S` requires at least `((L + n) * m + n) ^ 2` entries. -/
theorem minPEDecisionDim_sq_le_denseMatrixEntryCount {n m L N : ℕ} (hL : 1 ≤ L)
    (hN : minPESignalLength n m L ≤ N) :
    minPEDecisionDim n m L ^ 2 ≤ denseMatrixEntryCount N L := by
  rw [denseMatrixEntryCount_def]
  exact Nat.pow_le_pow_left (minPEDecisionDim_le_sub_add_one hL hN) 2

/-- At `N = minPESignalLength n m L`, the dense entry count equals `minPEDecisionDim n m L ^ 2`
whenever `1 ≤ n + m` and `1 ≤ L`. -/
theorem denseMatrixEntryCount_minPESignalLength {n m L : ℕ} (hnm : 1 ≤ n + m) (hL : 1 ≤ L) :
    denseMatrixEntryCount (minPESignalLength n m L) L = minPEDecisionDim n m L ^ 2 := by
  rw [denseMatrixEntryCount_def, minPESignalLength_sub_add_one hnm hL]

/-- For `1 ≤ m` and `1 ≤ L`, `minPEDecisionDim n m L ≤ minPESignalLength n m L`. -/
theorem minPEDecisionDim_le_minPESignalLength {n m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) :
    minPEDecisionDim n m L ≤ minPESignalLength n m L := by
  have hsum : minPEDecisionDim n m L + L = (m + 1) * (L + n) := minPEDecisionDim_add_horizon n m L
  rw [minPESignalLength_def, ← hsum]
  have hpos : 1 ≤ minPEDecisionDim n m L := minPEDecisionDim_pos (by omega) hL
  omega

/-- For `1 ≤ m` and `1 ≤ L`, `minPESignalLength n m L ≤ 2 * minPEDecisionDim n m L`. -/
theorem minPESignalLength_le_two_mul_minPEDecisionDim {n m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) :
    minPESignalLength n m L ≤ 2 * minPEDecisionDim n m L := by
  have hsum : minPEDecisionDim n m L + L = (m + 1) * (L + n) := minPEDecisionDim_add_horizon n m L
  have hLD : L ≤ minPEDecisionDim n m L := horizon_le_minPEDecisionDim hm
  rw [minPESignalLength_def, ← hsum]
  omega

/-- For `1 ≤ m` and `1 ≤ L`, the trajectory entry count at `minPESignalLength n m L` never exceeds
the dense matrix entry count of `S`. -/
theorem trajectoryEntryCount_minPESignalLength_le_denseMatrixEntryCount {n m L : ℕ}
    (hm : 1 ≤ m) (hL : 1 ≤ L) :
    trajectoryEntryCount (minPESignalLength n m L) n m ≤
      denseMatrixEntryCount (minPESignalLength n m L) L := by
  rw [denseMatrixEntryCount_minPESignalLength (by omega) hL, trajectoryEntryCount_def,
    minPESignalLength_def, minPEDecisionDim_def]
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le hL
  have hexpand : (1 + m' + 1) * (1 + L' + n) - 1 = 1 + m' + (2 + m') * (L' + n) := by
    have hmul : (1 + m' + 1) * (1 + L' + n) = (1 + m' + (2 + m') * (L' + n)) + 1 := by ring
    omega
  rw [hexpand]
  have hdiff :
      ((1 + L' + n) * (1 + m') + n) ^ 2 =
        (1 + m' + (2 + m') * (L' + n)) * (n + (1 + m')) +
          (m' * (1 + m') * L' + (1 + m') ^ 2 * L' ^ 2 + (1 + m') ^ 2 * n +
            (1 + 2 * m') * (2 + m') * L' * n + (1 + m') * (2 + m') * n ^ 2) := by
    ring
  omega

private lemma isBigO_of_eventually_nonneg_le {f g : ℕ → ℝ} (c : ℝ) (N₀ : ℕ)
    (hf : ∀ k ≥ N₀, 0 ≤ f k) (hg : ∀ k ≥ N₀, 0 ≤ g k) (hle : ∀ k ≥ N₀, f k ≤ c * g k) :
    f =O[Filter.atTop] g := by
  refine Asymptotics.IsBigO.of_bound c (Filter.eventually_atTop.mpr ⟨N₀, fun k hk ↦ ?_⟩)
  rw [Real.norm_of_nonneg (hf k hk), Real.norm_of_nonneg (hg k hk)]
  exact hle k hk

private lemma natCast_isLittleO_sq :
    (fun k : ℕ ↦ (k : ℝ)) =o[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  refine Filter.eventually_atTop.mpr ⟨⌈c⁻¹⌉₊ + 1, fun k hk ↦ ?_⟩
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [Real.norm_of_nonneg hk_nonneg, Real.norm_of_nonneg (sq_nonneg (k : ℝ))]
  have hcinv : c⁻¹ ≤ (k : ℝ) :=
    (Nat.le_ceil c⁻¹).trans (by exact_mod_cast (Nat.le_add_right ⌈c⁻¹⌉₊ 1).trans hk)
  have hone : 1 ≤ c * (k : ℝ) := by
    calc
      1 = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
      _ ≤ c * (k : ℝ) := mul_le_mul_of_nonneg_left hcinv hc.le
  calc
    (k : ℝ) = 1 * (k : ℝ) := (one_mul _).symm
    _ ≤ (c * (k : ℝ)) * (k : ℝ) := mul_le_mul_of_nonneg_right hone hk_nonneg
    _ = c * (k : ℝ) ^ 2 := by ring

/-- For `1 ≤ m`, storing the generating trajectory at `minPESignalLength n m L` requires strictly
asymptotically fewer scalar entries (`=o[Filter.atTop]`) than storing the dense matrix `S` as the
prediction horizon `L → ∞`. -/
theorem trajectoryEntryCount_isLittleO_denseMatrixEntryCount_horizon {n m : ℕ} (hm : 1 ≤ m) :
    (fun L : ℕ ↦ (trajectoryEntryCount (minPESignalLength n m L) n m : ℝ)) =o[Filter.atTop]
      (fun L : ℕ ↦ (denseMatrixEntryCount (minPESignalLength n m L) L : ℝ)) := by
  have htraj :
      (fun L : ℕ ↦ (trajectoryEntryCount (minPESignalLength n m L) n m : ℝ)) =O[Filter.atTop]
        (fun L : ℕ ↦ (L : ℝ)) := by
    refine isBigO_of_eventually_nonneg_le ((m + 1) * (n + 1) * (n + m) : ℕ) 1
      (fun L _ ↦ Nat.cast_nonneg _) (fun L _ ↦ Nat.cast_nonneg _)
      (fun L hL ↦ ?_)
    have hN : minPESignalLength n m L ≤ (m + 1) * (n + 1) * L := by
      rw [minPESignalLength_def]
      have hLn : L + n ≤ (n + 1) * L := by
        calc
          L + n ≤ L + n * L := Nat.add_le_add_left (Nat.le_mul_of_pos_right n hL) L
          _ = (n + 1) * L := by ring
      calc
        (m + 1) * (L + n) - 1 ≤ (m + 1) * (L + n) := Nat.sub_le _ _
        _ ≤ (m + 1) * ((n + 1) * L) := Nat.mul_le_mul_left (m + 1) hLn
        _ = (m + 1) * (n + 1) * L := by ring
    have hnat :
        trajectoryEntryCount (minPESignalLength n m L) n m ≤
          (m + 1) * (n + 1) * (n + m) * L := by
      rw [trajectoryEntryCount_def]
      calc
        minPESignalLength n m L * (n + m) ≤ ((m + 1) * (n + 1) * L) * (n + m) :=
          Nat.mul_le_mul_right (n + m) hN
        _ = (m + 1) * (n + 1) * (n + m) * L := by ring
    exact_mod_cast hnat
  have hdense :
      (fun L : ℕ ↦ (L : ℝ) ^ 2) =O[Filter.atTop]
        (fun L : ℕ ↦ (denseMatrixEntryCount (minPESignalLength n m L) L : ℝ)) := by
    refine isBigO_of_eventually_nonneg_le 1 1
      (fun L _ ↦ sq_nonneg (L : ℝ)) (fun L _ ↦ Nat.cast_nonneg _)
      (fun L hL ↦ ?_)
    rw [one_mul, denseMatrixEntryCount_minPESignalLength (by omega) hL]
    have hsq : L ^ 2 ≤ minPEDecisionDim n m L ^ 2 :=
      Nat.pow_le_pow_left (horizon_le_minPEDecisionDim hm) 2
    exact_mod_cast hsq
  exact (htraj.trans_isLittleO natCast_isLittleO_sq).trans_isBigO hdense

end Papers.arxiv_2402_13090
