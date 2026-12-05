module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman R. Goswami, "Revisiting Fekete's
   Lemma, Subadditive and Periodic Sequences", arXiv:2410.21437,
   https://arxiv.org/abs/2410.21437. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_21437/README.md.
-/

public import PaperLib.Analysis.Subadditive.PositiveFekete
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2410_21437.FeketeHille

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Real

/-!
# Approximate Periodicity, Hyers--Ulam Stability, and Continuous Periodic Interpolation

This module formalizes Section 4 of Angshuman R. Goswami, *Revisiting Fekete's Lemma, Subadditive
and Periodic Sequences* (`arXiv:2410.21437`, lines 390--450), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Finite-horizon and infinite $\varepsilon$-periodicity (`E104`)**:
   `IsPeriodicOn`, `IsEpsPeriodicOn`, and `IsEpsPeriodic`, together with their definitional
   equations, `@[simp, grind =]` unfolding equivalences, monotonicity in $\varepsilon$,
   equivalence at $\varepsilon = 0$ with ordinary positive-index periodicity
   (`isEpsPeriodicOn_zero_iff`, `isEpsPeriodic_zero_iff`), and the unit-period constancy
   characterization (`L = 1`).
2. **Finite Hyers--Ulam stability (`T103`)**:
   explicit midpoint construction `periodicMidpoint`, its periodicity
   (`isPeriodicOn_periodicMidpoint`), the $\varepsilon/2$ approximation bound
   (`exists_isPeriodicOn_abs_sub_le_half`), the triangle-inequality converse
   (`isEpsPeriodicOn_of_isPeriodicOn_abs_sub_le_half`), and the combined equivalence
   `isEpsPeriodicOn_iff_exists_isPeriodicOn`.
3. **Infinite $\varepsilon$-periodic stability generalization (lines 398--399)**:
   the orbit-midpoint construction `periodicOrbitMidpoint`, its exact $L$-periodicity
   (`periodicOrbitMidpoint_add`), the $\varepsilon/2$ approximation theorem
   (`exists_isPeriodic_abs_sub_le_half`), and the combined equivalence
   `isEpsPeriodic_iff_exists_isPeriodic`.
4. **Continuous periodic interpolation (`P101`)**:
   global continuity `continuous_linearInterpolate` of `TauCeti.linearInterpolate`, exact
   interpolation `linearInterpolate_posZeroExtend_natCast` on positive integers, $L$-periodicity
   on $[1, \infty)$ (`linearInterpolate_posZeroExtend_add_period`,
   `linearInterpolate_posZeroExtend_add_zsmul`), and `exists_continuousOn_periodic_interp`.
5. **Witnesses and sharpness checks**:
   non-vacuity and sharpness of the $\varepsilon/2$ stability constant on the alternating sequence
   $u_n = (-1)^n$, unbounded counterexample $u_n = n$, and explicit continuous periodic
   interpolation checks.

## Main declarations

* `Papers.arxiv_2410_21437.IsPeriodicOn`, `IsEpsPeriodicOn`, `IsEpsPeriodic`: finite-horizon
  and infinite periodicity and $\varepsilon$-periodicity predicates.
* `Papers.arxiv_2410_21437.isEpsPeriodic_zero_iff`: equivalence between $0$-periodicity and
  $u(n + L) = u(n)$ for all $n \ge 1$.
* `Papers.arxiv_2410_21437.periodicMidpoint`,
  `Papers.arxiv_2410_21437.exists_isPeriodicOn_abs_sub_le_half`,
  `Papers.arxiv_2410_21437.isEpsPeriodicOn_iff_exists_isPeriodicOn`: finite Hyers--Ulam
  stability theorem.
* `Papers.arxiv_2410_21437.periodicOrbitMidpoint`,
  `Papers.arxiv_2410_21437.exists_isPeriodic_abs_sub_le_half`,
  `Papers.arxiv_2410_21437.isEpsPeriodic_iff_exists_isPeriodic`: infinite Hyers--Ulam
  stability theorem for $\varepsilon$-periodic sequences.
* `Papers.arxiv_2410_21437.continuous_linearInterpolate`,
  `Papers.arxiv_2410_21437.exists_continuousOn_periodic_interp`: continuous periodic
  piecewise-linear interpolation on $[1, \infty)$ of any positive-index periodic sequence.

## Source correspondence

Reference: `main.tex` (`\section{On Approximately periodic
Sequences}`, lines 390--450).

* `\label{E104}` (lines 391--396) --- `IsPeriodicOn`, `IsEpsPeriodicOn`, `IsEpsPeriodic`,
  `isEpsPeriodicOn_zero_iff`, `isEpsPeriodic_zero_iff`.
* `\label{T103}` / `\label{E105}` (lines 399--434) --- `periodicMidpoint`,
  `isPeriodicOn_periodicMidpoint`, `abs_sub_periodicMidpoint_le`,
  `exists_isPeriodicOn_abs_sub_le_half`, `isEpsPeriodicOn_of_isPeriodicOn_abs_sub_le_half`,
  `isEpsPeriodicOn_iff_exists_isPeriodicOn`.
* Infinite generalization (lines 398--399) --- `periodicOrbitMidpoint`,
  `periodicOrbitMidpoint_add`, `abs_sub_periodicOrbitMidpoint_le`,
  `exists_isPeriodic_abs_sub_le_half`, `isEpsPeriodic_of_isPeriodic_abs_sub_le_half`,
  `isEpsPeriodic_iff_exists_isPeriodic`.
* Unit-period remark (line 435) --- `isPeriodicOn_one_iff_const`, `isPeriodic_one_iff_const`.
* `\label{P101}` (lines 436--450) --- `continuous_linearInterpolate`,
  `linearInterpolate_posZeroExtend_natCast`, `linearInterpolate_posZeroExtend_add_period`,
  `linearInterpolate_posZeroExtend_add_zsmul`, `exists_continuousOn_periodic_interp`,
  `exists_continuous_periodic_interp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_21437

open scoped Topology

/-! ### 1. Finite-horizon and infinite $\varepsilon$-periodicity -/

section Definitions

/-- A sequence $u : \mathbb{N} \to \mathbb{R}$ is *periodic on $\{1, \dots, n\}$ with period $L$*
if $0 < L$ and $u(i + k L) = u(i)$ whenever $i \in \{1, \dots, n\}$, $k \in \mathbb{Z}$, and
$1 \le i + k L \le n$. -/
def IsPeriodicOn (u : ℕ → ℝ) (n L : ℕ) : Prop :=
  0 < L ∧ ∀ i ∈ Finset.Icc 1 n, ∀ k : ℤ,
    1 ≤ (i : ℤ) + k * (L : ℤ) → (i : ℤ) + k * (L : ℤ) ≤ n →
      u ((i : ℤ) + k * (L : ℤ)).toNat = u i

/-- Definitional expansion of `IsPeriodicOn`. -/
theorem isPeriodicOn_def (u : ℕ → ℝ) (n L : ℕ) :
    IsPeriodicOn u n L = (0 < L ∧ ∀ i ∈ Finset.Icc 1 n, ∀ k : ℤ,
      1 ≤ (i : ℤ) + k * (L : ℤ) → (i : ℤ) + k * (L : ℤ) ≤ n →
        u ((i : ℤ) + k * (L : ℤ)).toNat = u i) := rfl

/-- Unfolding equivalence for `IsPeriodicOn`. -/
@[simp, grind =] theorem isPeriodicOn_iff {u : ℕ → ℝ} {n L : ℕ} :
    IsPeriodicOn u n L ↔ 0 < L ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ k : ℤ,
      1 ≤ (i : ℤ) + k * (L : ℤ) → (i : ℤ) + k * (L : ℤ) ≤ n →
        u ((i : ℤ) + k * (L : ℤ)).toNat = u i := by
  simp only [IsPeriodicOn, Finset.mem_Icc, and_imp]

/-- Characterization of `IsPeriodicOn u n L` via forward shifts $i \mapsto i + L$ within
$\{1, \dots, n\}$. -/
theorem isPeriodicOn_iff_add_period {u : ℕ → ℝ} {n L : ℕ} :
    IsPeriodicOn u n L ↔ 0 < L ∧ ∀ i : ℕ, 1 ≤ i → i + L ≤ n → u (i + L) = u i := by
  refine ⟨fun ⟨hL, hper⟩ ↦ ⟨hL, fun i hi hin ↦ ?_⟩, fun ⟨hL, hstep⟩ ↦ ?_⟩
  · have hmem : i ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hi, by omega⟩
    have h1 : 1 ≤ (i : ℤ) + 1 * (L : ℤ) := by omega
    have h2 : (i : ℤ) + 1 * (L : ℤ) ≤ n := by omega
    have heq := hper i hmem 1 h1 h2
    have hcast : (i : ℤ) + 1 * (L : ℤ) = ((i + L : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, Int.toNat_natCast] at heq
    exact heq
  · have hnat_step : ∀ m : ℕ, ∀ j : ℕ, 1 ≤ j → j + m * L ≤ n → u (j + m * L) = u j := by
      intro m
      induction m with
      | zero => intro j _ _; simp
      | succ m ih =>
        intro j hj hjm
        have hmul : (m + 1) * L = m * L + L := Nat.succ_mul m L
        have hstep1 : u (j + m * L + L) = u (j + m * L) :=
          hstep (j + m * L) (by omega) (by omega)
        have hstep2 : u (j + m * L) = u j := ih j hj (by omega)
        have hassoc : j + (m + 1) * L = j + m * L + L := by ring
        rw [hassoc, hstep1, hstep2]
    refine isPeriodicOn_iff.mpr ⟨hL, fun i hi hin k hk1 hkn ↦ ?_⟩
    rcases le_or_gt 0 k with hk0 | hk0
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
      have hcast : (i : ℤ) + (m : ℤ) * (L : ℤ) = ((i + m * L : ℕ) : ℤ) := by push_cast; ring
      rw [hcast, Int.toNat_natCast]
      exact hnat_step m i hi (by rw [← Int.ofNat_le]; rw [← hcast]; exact hkn)
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
      have hk_eq : k = -(m : ℤ) := by omega
      set j : ℕ := ((i : ℤ) + k * (L : ℤ)).toNat
      have hj1 : 1 ≤ j := by omega
      have hj_eq : (j : ℤ) = (i : ℤ) + -(m : ℤ) * (L : ℤ) := by
        simpa [j, hk_eq] using Int.toNat_of_nonneg (show 0 ≤ (i : ℤ) + k * (L : ℤ) by omega)
      have hsum : j + m * L = i := by
        zify
        rw [hj_eq]
        ring
      have hjm : j + m * L ≤ n := by omega
      have heq := hnat_step m j hj1 hjm
      rw [hsum] at heq
      exact heq.symm

/-- A sequence is periodic on $\{1, \dots, n\}$ with period $1$ if and only if it is constant on
$\{1, \dots, n\}$. -/
theorem isPeriodicOn_one_iff_const {u : ℕ → ℝ} {n : ℕ} :
    IsPeriodicOn u n 1 ↔ ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, u i = u j := by
  refine ⟨fun hper i hi j hj ↦ ?_, fun hconst ↦ ?_⟩
  · rw [Finset.mem_Icc] at hi hj
    have h1 : 1 ≤ (i : ℤ) + ((j : ℤ) - (i : ℤ)) * ((1 : ℕ) : ℤ) := by omega
    have h2 : (i : ℤ) + ((j : ℤ) - (i : ℤ)) * ((1 : ℕ) : ℤ) ≤ n := by omega
    have heq := hper.2 i (Finset.mem_Icc.mpr hi) ((j : ℤ) - (i : ℤ)) h1 h2
    have hcast : (i : ℤ) + ((j : ℤ) - (i : ℤ)) * ((1 : ℕ) : ℤ) = (j : ℤ) := by norm_num
    rw [hcast, Int.toNat_natCast] at heq
    exact heq.symm
  · refine isPeriodicOn_iff.mpr ⟨Nat.zero_lt_one, fun i hi hin k hk1 hkn ↦ ?_⟩
    refine hconst _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) i (Finset.mem_Icc.mpr ⟨hi, hin⟩)

/-- A sequence $u : \mathbb{N} \to \mathbb{R}$ is *$\varepsilon$-periodic on $\{1, \dots, n\}$
with period $L$* if $0 < L$ and $|u(i + k L) - u(i)| \le \varepsilon$ whenever
$i \in \{1, \dots, n\}$, $k \in \mathbb{Z}$, and $1 \le i + k L \le n$. -/
def IsEpsPeriodicOn (u : ℕ → ℝ) (n L : ℕ) (ε : ℝ) : Prop :=
  0 < L ∧ ∀ i ∈ Finset.Icc 1 n, ∀ k : ℤ,
    1 ≤ (i : ℤ) + k * (L : ℤ) → (i : ℤ) + k * (L : ℤ) ≤ n →
      |u ((i : ℤ) + k * (L : ℤ)).toNat - u i| ≤ ε

/-- Definitional expansion of `IsEpsPeriodicOn`. -/
theorem isEpsPeriodicOn_def (u : ℕ → ℝ) (n L : ℕ) (ε : ℝ) :
    IsEpsPeriodicOn u n L ε = (0 < L ∧ ∀ i ∈ Finset.Icc 1 n, ∀ k : ℤ,
      1 ≤ (i : ℤ) + k * (L : ℤ) → (i : ℤ) + k * (L : ℤ) ≤ n →
        |u ((i : ℤ) + k * (L : ℤ)).toNat - u i| ≤ ε) := rfl

/-- Unfolding equivalence for `IsEpsPeriodicOn`. -/
@[simp, grind =] theorem isEpsPeriodicOn_iff {u : ℕ → ℝ} {n L : ℕ} {ε : ℝ} :
    IsEpsPeriodicOn u n L ε ↔ 0 < L ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ k : ℤ,
      1 ≤ (i : ℤ) + k * (L : ℤ) → (i : ℤ) + k * (L : ℤ) ≤ n →
        |u ((i : ℤ) + k * (L : ℤ)).toNat - u i| ≤ ε := by
  simp only [IsEpsPeriodicOn, Finset.mem_Icc, and_imp]

/-- Finite-horizon $0$-periodicity coincides with ordinary periodicity on $\{1, \dots, n\}$. -/
theorem isEpsPeriodicOn_zero_iff {u : ℕ → ℝ} {n L : ℕ} :
    IsEpsPeriodicOn u n L 0 ↔ IsPeriodicOn u n L := by
  simp only [isEpsPeriodicOn_iff, isPeriodicOn_iff, abs_nonpos_iff, sub_eq_zero]

/-- Finite-horizon $\varepsilon$-periodicity is monotone in $\varepsilon$. -/
theorem IsEpsPeriodicOn.mono {u : ℕ → ℝ} {n L : ℕ} {ε₁ ε₂ : ℝ}
    (hu : IsEpsPeriodicOn u n L ε₁) (hε : ε₁ ≤ ε₂) : IsEpsPeriodicOn u n L ε₂ :=
  ⟨hu.1, fun i hi k hk1 hkn ↦ (hu.2 i hi k hk1 hkn).trans hε⟩

/-- Any periodic sequence on $\{1, \dots, n\}$ is $\varepsilon$-periodic for all $\varepsilon \ge
0$. -/
theorem IsPeriodicOn.isEpsPeriodicOn {u : ℕ → ℝ} {n L : ℕ} {ε : ℝ}
    (hu : IsPeriodicOn u n L) (hε : 0 ≤ ε) : IsEpsPeriodicOn u n L ε :=
  (isEpsPeriodicOn_zero_iff.mpr hu).mono hε

/-- A sequence $u : \mathbb{N} \to \mathbb{R}$ is *$\varepsilon$-periodic with period $L$* on all
positive indices if $0 < L$ and $|u(i + k L) - u(i)| \le \varepsilon$ whenever $1 \le i$,
$k \in \mathbb{Z}$, and $1 \le i + k L$. -/
def IsEpsPeriodic (u : ℕ → ℝ) (L : ℕ) (ε : ℝ) : Prop :=
  0 < L ∧ ∀ i : ℕ, 1 ≤ i → ∀ k : ℤ,
    1 ≤ (i : ℤ) + k * (L : ℤ) → |u ((i : ℤ) + k * (L : ℤ)).toNat - u i| ≤ ε

/-- Definitional expansion of `IsEpsPeriodic`. -/
theorem isEpsPeriodic_def (u : ℕ → ℝ) (L : ℕ) (ε : ℝ) :
    IsEpsPeriodic u L ε = (0 < L ∧ ∀ i : ℕ, 1 ≤ i → ∀ k : ℤ,
      1 ≤ (i : ℤ) + k * (L : ℤ) → |u ((i : ℤ) + k * (L : ℤ)).toNat - u i| ≤ ε) := rfl

/-- Unfolding equivalence for `IsEpsPeriodic`. -/
@[simp, grind =] theorem isEpsPeriodic_iff {u : ℕ → ℝ} {L : ℕ} {ε : ℝ} :
    IsEpsPeriodic u L ε ↔ 0 < L ∧ ∀ i : ℕ, 1 ≤ i → ∀ k : ℤ,
      1 ≤ (i : ℤ) + k * (L : ℤ) → |u ((i : ℤ) + k * (L : ℤ)).toNat - u i| ≤ ε := Iff.rfl

/-- Every infinite $\varepsilon$-periodic sequence restricts to a finite-horizon
$\varepsilon$-periodic sequence on $\{1, \dots, n\}$ for every $n$. -/
theorem IsEpsPeriodic.isEpsPeriodicOn {u : ℕ → ℝ} {L : ℕ} {ε : ℝ}
    (hu : IsEpsPeriodic u L ε) (n : ℕ) : IsEpsPeriodicOn u n L ε :=
  ⟨hu.1, fun i hi k hk1 _ ↦ hu.2 i (Finset.mem_Icc.mp hi).1 k hk1⟩

/-- Global $\varepsilon$-periodicity is monotone in $\varepsilon$. -/
theorem IsEpsPeriodic.mono {u : ℕ → ℝ} {L : ℕ} {ε₁ ε₂ : ℝ}
    (hu : IsEpsPeriodic u L ε₁) (hε : ε₁ ≤ ε₂) : IsEpsPeriodic u L ε₂ :=
  ⟨hu.1, fun i hi k hk1 ↦ (hu.2 i hi k hk1).trans hε⟩

/-- Global $\varepsilon$-periodicity forces $\varepsilon \ge 0$. -/
theorem IsEpsPeriodic.nonneg {u : ℕ → ℝ} {L : ℕ} {ε : ℝ}
    (hu : IsEpsPeriodic u L ε) : 0 ≤ ε := by
  have h1 := hu.2 1 le_rfl 0 (by omega)
  simpa using h1

/-- Global $0$-periodicity coincides with ordinary positive-index $L$-periodicity
$u(n + L) = u(n)$ for all $n \ge 1$. -/
theorem isEpsPeriodic_zero_iff {u : ℕ → ℝ} {L : ℕ} :
    IsEpsPeriodic u L 0 ↔ 0 < L ∧ ∀ n : ℕ, 1 ≤ n → u (n + L) = u n := by
  refine ⟨fun ⟨hL, hper⟩ ↦ ⟨hL, fun n hn ↦ ?_⟩, fun ⟨hL, hstep⟩ ↦ ?_⟩
  · have h0 := hper n hn 1 (by omega)
    have hcast : (n : ℤ) + 1 * (L : ℤ) = ((n + L : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, Int.toNat_natCast, abs_nonpos_iff, sub_eq_zero] at h0
    exact h0
  · have hnat_step : ∀ m : ℕ, ∀ j : ℕ, 1 ≤ j → u (j + m * L) = u j := by
      intro m
      induction m with
      | zero => intro j _; simp
      | succ m ih =>
        intro j hj
        have h1 : u (j + m * L + L) = u (j + m * L) := hstep (j + m * L) (by omega)
        have h2 : u (j + m * L) = u j := ih j hj
        have hassoc : j + (m + 1) * L = j + m * L + L := by ring
        rw [hassoc, h1, h2]
    refine ⟨hL, fun i hi k hk1 ↦ ?_⟩
    rw [abs_nonpos_iff, sub_eq_zero]
    rcases le_or_gt 0 k with hk0 | hk0
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
      have hcast : (i : ℤ) + (m : ℤ) * (L : ℤ) = ((i + m * L : ℕ) : ℤ) := by push_cast; ring
      rw [hcast, Int.toNat_natCast]
      exact hnat_step m i hi
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
      have hk_eq : k = -(m : ℤ) := by omega
      set j : ℕ := ((i : ℤ) + k * (L : ℤ)).toNat
      have hj1 : 1 ≤ j := by omega
      have hj_eq : (j : ℤ) = (i : ℤ) + -(m : ℤ) * (L : ℤ) := by
        simpa [j, hk_eq] using Int.toNat_of_nonneg (show 0 ≤ (i : ℤ) + k * (L : ℤ) by omega)
      have hsum : j + m * L = i := by
        zify
        rw [hj_eq]
        ring
      have heq := hnat_step m j hj1
      rw [hsum] at heq
      exact heq.symm

/-- A positive-index sequence has period $1$ if and only if it is constant on all positive indices
$n \ge 1$. -/
theorem isPeriodic_one_iff_const {u : ℕ → ℝ} :
    (∀ n : ℕ, 1 ≤ n → u (n + 1) = u n) ↔ ∀ n : ℕ, 1 ≤ n → u n = u 1 := by
  refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · induction n, hn using Nat.le_induction with
    | base => rfl
    | succ m hm ih => rw [h m hm, ih]
  · rw [h (n + 1) (by omega), h n hn]

end Definitions

/-! ### 2. Finite Hyers--Ulam stability for $\varepsilon$-periodic sequences -/

section FiniteStability

/-- Midpoint construction for the finite Hyers--Ulam stability theorem: for each index $i$, the
average of the supremum and infimum of $u(i + k L)$ over all shifts $k \in \mathbb{Z}$ keeping
$i + k L \in \{1, \dots, n\}$. -/
noncomputable def periodicMidpoint (u : ℕ → ℝ) (n L i : ℕ) : ℝ :=
  let S : Set ℝ :=
    { x : ℝ | ∃ k : ℤ, 1 ≤ (i : ℤ) + k * (L : ℤ) ∧ (i : ℤ) + k * (L : ℤ) ≤ n ∧
      x = u ((i : ℤ) + k * (L : ℤ)).toNat }
  (sSup S + sInf S) / 2

/-- Definitional expansion of `periodicMidpoint`. -/
theorem periodicMidpoint_def (u : ℕ → ℝ) (n L i : ℕ) :
    periodicMidpoint u n L i =
      let S : Set ℝ :=
        { x : ℝ | ∃ k : ℤ, 1 ≤ (i : ℤ) + k * (L : ℤ) ∧ (i : ℤ) + k * (L : ℤ) ≤ n ∧
          x = u ((i : ℤ) + k * (L : ℤ)).toNat }
      (sSup S + sInf S) / 2 := rfl

private theorem periodicMidpoint_shift (u : ℕ → ℝ) (n L i : ℕ) {k' : ℤ}
    (hk' : 1 ≤ (i : ℤ) + k' * (L : ℤ)) :
    periodicMidpoint u n L ((i : ℤ) + k' * (L : ℤ)).toNat = periodicMidpoint u n L i := by
  set j : ℕ := ((i : ℤ) + k' * (L : ℤ)).toNat
  have hj : (j : ℤ) = (i : ℤ) + k' * (L : ℤ) := Int.toNat_of_nonneg (by omega)
  have hS :
      { x : ℝ | ∃ k : ℤ, 1 ≤ (j : ℤ) + k * (L : ℤ) ∧ (j : ℤ) + k * (L : ℤ) ≤ n ∧
        x = u ((j : ℤ) + k * (L : ℤ)).toNat } =
      { x : ℝ | ∃ k : ℤ, 1 ≤ (i : ℤ) + k * (L : ℤ) ∧ (i : ℤ) + k * (L : ℤ) ≤ n ∧
        x = u ((i : ℤ) + k * (L : ℤ)).toNat } := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk1, hkn, rfl⟩
      have heq : (j : ℤ) + k * (L : ℤ) = (i : ℤ) + (k + k') * (L : ℤ) := by rw [hj]; ring
      refine ⟨k + k', ?_, ?_, ?_⟩
      · linarith
      · linarith
      · rw [heq]
    · rintro ⟨k, hk1, hkn, rfl⟩
      have heq : (i : ℤ) + k * (L : ℤ) = (j : ℤ) + (k - k') * (L : ℤ) := by rw [hj]; ring
      refine ⟨k - k', ?_, ?_, ?_⟩
      · linarith
      · linarith
      · rw [heq]
  simp only [periodicMidpoint_def, hS]

/-- Whenever $0 < L$, the sequence `periodicMidpoint u n L` is periodic on $\{1, \dots, n\}$ with
period $L$. -/
theorem isPeriodicOn_periodicMidpoint (u : ℕ → ℝ) (n : ℕ) {L : ℕ} (hL : 0 < L) :
    IsPeriodicOn (periodicMidpoint u n L) n L :=
  ⟨hL, fun i _ _ hk1 _ ↦ periodicMidpoint_shift u n L i hk1⟩

/-- If $u$ is $\varepsilon$-periodic on $\{1, \dots, n\}$ with period $L$, then
`periodicMidpoint u n L` approximates $u$ within $\varepsilon / 2$ at every
$i \in \{1, \dots, n\}$. -/
theorem abs_sub_periodicMidpoint_le {u : ℕ → ℝ} {n L : ℕ} {ε : ℝ}
    (hu : IsEpsPeriodicOn u n L ε) :
    ∀ i ∈ Finset.Icc 1 n, |u i - periodicMidpoint u n L i| ≤ ε / 2 := by
  intro i hi
  have hi_bounds : 1 ≤ i ∧ i ≤ n := Finset.mem_Icc.mp hi
  set S : Set ℝ :=
    { x : ℝ | ∃ k : ℤ, 1 ≤ (i : ℤ) + k * (L : ℤ) ∧ (i : ℤ) + k * (L : ℤ) ≤ n ∧
      x = u ((i : ℤ) + k * (L : ℤ)).toNat }
  have hsub : S ⊆ ↑((Finset.Icc 1 n).image u) := by
    rintro x ⟨k, hk1, hkn, rfl⟩
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩)
    · omega
    · omega
  have hbddA : BddAbove S := ((Finset.Icc 1 n).image u).bddAbove.mono hsub
  have hbddB : BddBelow S := ((Finset.Icc 1 n).image u).bddBelow.mono hsub
  have hui : u i ∈ S := ⟨0, by omega, by omega, by simp⟩
  have hne : S.Nonempty := ⟨u i, hui⟩
  have hinf_le : sInf S ≤ u i := csInf_le hbddB hui
  have hle_sup : u i ≤ sSup S := le_csSup hbddA hui
  have hmem_bounds : ∀ x ∈ S, u i - ε ≤ x ∧ x ≤ u i + ε := by
    rintro x ⟨k, hk1, hkn, rfl⟩
    have h := abs_sub_le_iff.mp (hu.2 i hi k hk1 hkn)
    exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  have hle_inf : u i - ε ≤ sInf S := le_csInf hne fun x hx ↦ (hmem_bounds x hx).1
  have hsup_le : sSup S ≤ u i + ε := csSup_le hne fun x hx ↦ (hmem_bounds x hx).2
  rw [periodicMidpoint_def]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Forward finite Hyers--Ulam stability theorem: every $\varepsilon$-periodic sequence on
$\{1, \dots, n\}$ with period $L$ lies within $\varepsilon / 2$ of a sequence that is periodic on
$\{1, \dots, n\}$ with period $L$. -/
theorem exists_isPeriodicOn_abs_sub_le_half {u : ℕ → ℝ} {n L : ℕ} {ε : ℝ}
    (hu : IsEpsPeriodicOn u n L ε) :
    ∃ v : ℕ → ℝ, IsPeriodicOn v n L ∧ ∀ i ∈ Finset.Icc 1 n, |u i - v i| ≤ ε / 2 :=
  ⟨periodicMidpoint u n L, isPeriodicOn_periodicMidpoint u n hu.1,
    abs_sub_periodicMidpoint_le hu⟩

/-- Converse finite Hyers--Ulam stability theorem: if a sequence $u$ lies within $\varepsilon / 2$
on $\{1, \dots, n\}$ of a sequence $v$ that is periodic on $\{1, \dots, n\}$ with period $L$, then
$u$ is $\varepsilon$-periodic on $\{1, \dots, n\}$ with period $L$. -/
theorem isEpsPeriodicOn_of_isPeriodicOn_abs_sub_le_half {u v : ℕ → ℝ} {n L : ℕ} {ε : ℝ}
    (hv : IsPeriodicOn v n L) (huv : ∀ i ∈ Finset.Icc 1 n, |u i - v i| ≤ ε / 2) :
    IsEpsPeriodicOn u n L ε := by
  refine ⟨hv.1, fun i hi k hk1 hkn ↦ ?_⟩
  set j : ℕ := ((i : ℤ) + k * (L : ℤ)).toNat
  have hj_mem : j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hv_eq : v j = v i := hv.2 i hi k hk1 hkn
  have h1 : |u j - v j| ≤ ε / 2 := huv j hj_mem
  have h2 : |u i - v i| ≤ ε / 2 := huv i hi
  calc
    |u j - u i| = |(u j - v j) + (v i - u i)| := by rw [hv_eq]; ring_nf
    _ ≤ |u j - v j| + |v i - u i| := abs_add_le _ _
    _ = |u j - v j| + |u i - v i| := by rw [abs_sub_comm (v i) (u i)]
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

/-- Equivalence characterization of finite-horizon $\varepsilon$-periodicity: $u$ is
$\varepsilon$-periodic on $\{1, \dots, n\}$ with period $L$ if and only if $u$ lies within
$\varepsilon / 2$ of a periodic sequence on $\{1, \dots, n\}$ with period $L$. -/
theorem isEpsPeriodicOn_iff_exists_isPeriodicOn {u : ℕ → ℝ} {n L : ℕ} {ε : ℝ} :
    IsEpsPeriodicOn u n L ε ↔
      ∃ v : ℕ → ℝ, IsPeriodicOn v n L ∧ ∀ i ∈ Finset.Icc 1 n, |u i - v i| ≤ ε / 2 :=
  ⟨exists_isPeriodicOn_abs_sub_le_half, fun ⟨_, hv, huv⟩ ↦
    isEpsPeriodicOn_of_isPeriodicOn_abs_sub_le_half hv huv⟩

end FiniteStability

/-! ### 3. Infinite $\varepsilon$-periodic stability generalization -/

section InfiniteStability

/-- Orbit-midpoint construction for infinite $\varepsilon$-periodic sequences: for each index $i$,
the average of the supremum and infimum of $u(i + k L)$ over all shifts $k \in \mathbb{Z}$ with
$1 \le i + k L$. -/
noncomputable def periodicOrbitMidpoint (u : ℕ → ℝ) (L i : ℕ) : ℝ :=
  let S : Set ℝ :=
    { x : ℝ | ∃ k : ℤ, 1 ≤ (i : ℤ) + k * (L : ℤ) ∧ x = u ((i : ℤ) + k * (L : ℤ)).toNat }
  (sSup S + sInf S) / 2

/-- Definitional expansion of `periodicOrbitMidpoint`. -/
theorem periodicOrbitMidpoint_def (u : ℕ → ℝ) (L i : ℕ) :
    periodicOrbitMidpoint u L i =
      let S : Set ℝ :=
        { x : ℝ | ∃ k : ℤ, 1 ≤ (i : ℤ) + k * (L : ℤ) ∧ x = u ((i : ℤ) + k * (L : ℤ)).toNat }
      (sSup S + sInf S) / 2 := rfl

/-- The orbit-midpoint sequence `periodicOrbitMidpoint u L` is $L$-periodic at all indices. -/
theorem periodicOrbitMidpoint_add (u : ℕ → ℝ) (L i : ℕ) :
    periodicOrbitMidpoint u L (i + L) = periodicOrbitMidpoint u L i := by
  have hS :
      { x : ℝ | ∃ k : ℤ, 1 ≤ ((i + L : ℕ) : ℤ) + k * (L : ℤ) ∧
        x = u (((i + L : ℕ) : ℤ) + k * (L : ℤ)).toNat } =
      { x : ℝ | ∃ k : ℤ, 1 ≤ (i : ℤ) + k * (L : ℤ) ∧
        x = u ((i : ℤ) + k * (L : ℤ)).toNat } := by
    ext x
    simp only [Set.mem_ofPred_eq, Nat.cast_add]
    constructor
    · rintro ⟨k, hk1, rfl⟩
      have heq : (i : ℤ) + (L : ℤ) + k * (L : ℤ) = (i : ℤ) + (k + 1) * (L : ℤ) := by ring
      refine ⟨k + 1, ?_, ?_⟩
      · linarith
      · rw [heq]
    · rintro ⟨k, hk1, rfl⟩
      have heq : (i : ℤ) + k * (L : ℤ) = (i : ℤ) + (L : ℤ) + (k - 1) * (L : ℤ) := by ring
      refine ⟨k - 1, ?_, ?_⟩
      · linarith
      · rw [heq]
  simp only [periodicOrbitMidpoint_def, hS]

/-- If $u$ is $\varepsilon$-periodic with period $L$, then `periodicOrbitMidpoint u L` approximates
$u$ within $\varepsilon / 2$ at every positive index $i \ge 1$. -/
theorem abs_sub_periodicOrbitMidpoint_le {u : ℕ → ℝ} {L : ℕ} {ε : ℝ}
    (hu : IsEpsPeriodic u L ε) :
    ∀ i : ℕ, 1 ≤ i → |u i - periodicOrbitMidpoint u L i| ≤ ε / 2 := by
  intro i hi
  set S : Set ℝ :=
    { x : ℝ | ∃ k : ℤ, 1 ≤ (i : ℤ) + k * (L : ℤ) ∧ x = u ((i : ℤ) + k * (L : ℤ)).toNat }
  have hui : u i ∈ S := ⟨0, by omega, by simp⟩
  have hne : S.Nonempty := ⟨u i, hui⟩
  have hmem_bounds : ∀ x ∈ S, u i - ε ≤ x ∧ x ≤ u i + ε := by
    rintro x ⟨k, hk1, rfl⟩
    have h := abs_sub_le_iff.mp (hu.2 i hi k hk1)
    exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  have hbddA : BddAbove S := ⟨u i + ε, fun x hx ↦ (hmem_bounds x hx).2⟩
  have hbddB : BddBelow S := ⟨u i - ε, fun x hx ↦ (hmem_bounds x hx).1⟩
  have hinf_le : sInf S ≤ u i := csInf_le hbddB hui
  have hle_sup : u i ≤ sSup S := le_csSup hbddA hui
  have hle_inf : u i - ε ≤ sInf S := le_csInf hne fun x hx ↦ (hmem_bounds x hx).1
  have hsup_le : sSup S ≤ u i + ε := csSup_le hne fun x hx ↦ (hmem_bounds x hx).2
  rw [periodicOrbitMidpoint_def]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Forward infinite Hyers--Ulam stability theorem: every $\varepsilon$-periodic sequence $u$ with
period $L$ lies within $\varepsilon / 2$ on all positive indices of an $L$-periodic sequence $v$. -/
theorem exists_isPeriodic_abs_sub_le_half {u : ℕ → ℝ} {L : ℕ} {ε : ℝ}
    (hu : IsEpsPeriodic u L ε) :
    ∃ v : ℕ → ℝ, (0 < L ∧ ∀ i : ℕ, 1 ≤ i → v (i + L) = v i) ∧
      ∀ i : ℕ, 1 ≤ i → |u i - v i| ≤ ε / 2 :=
  ⟨periodicOrbitMidpoint u L, ⟨hu.1, fun i _ ↦ periodicOrbitMidpoint_add u L i⟩,
    abs_sub_periodicOrbitMidpoint_le hu⟩

/-- Converse infinite Hyers--Ulam stability theorem: if $u$ lies within $\varepsilon / 2$ on all
positive indices of a positive-index $L$-periodic sequence $v$, then $u$ is $\varepsilon$-periodic
with period $L$. -/
theorem isEpsPeriodic_of_isPeriodic_abs_sub_le_half {u v : ℕ → ℝ} {L : ℕ} {ε : ℝ}
    (hL : 0 < L) (hv : ∀ i : ℕ, 1 ≤ i → v (i + L) = v i)
    (huv : ∀ i : ℕ, 1 ≤ i → |u i - v i| ≤ ε / 2) :
    IsEpsPeriodic u L ε := by
  have hv0 : IsEpsPeriodic v L 0 := isEpsPeriodic_zero_iff.mpr ⟨hL, hv⟩
  refine ⟨hL, fun i hi k hk1 ↦ ?_⟩
  set j : ℕ := ((i : ℤ) + k * (L : ℤ)).toNat
  have hj1 : 1 ≤ j := by omega
  have hv_eq : v j = v i := by
    have h0 := hv0.2 i hi k hk1
    rwa [abs_nonpos_iff, sub_eq_zero] at h0
  have h1 : |u j - v j| ≤ ε / 2 := huv j hj1
  have h2 : |u i - v i| ≤ ε / 2 := huv i hi
  calc
    |u j - u i| = |(u j - v j) + (v i - u i)| := by rw [hv_eq]; ring_nf
    _ ≤ |u j - v j| + |v i - u i| := abs_add_le _ _
    _ = |u j - v j| + |u i - v i| := by rw [abs_sub_comm (v i) (u i)]
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

/-- Equivalence characterization of infinite $\varepsilon$-periodicity: $u$ is
$\varepsilon$-periodic with period $L$ if and only if $u$ lies within $\varepsilon / 2$ on all
positive indices of a positive-index $L$-periodic sequence $v$. -/
theorem isEpsPeriodic_iff_exists_isPeriodic {u : ℕ → ℝ} {L : ℕ} {ε : ℝ} :
    IsEpsPeriodic u L ε ↔
      ∃ v : ℕ → ℝ, (0 < L ∧ ∀ i : ℕ, 1 ≤ i → v (i + L) = v i) ∧
        ∀ i : ℕ, 1 ≤ i → |u i - v i| ≤ ε / 2 :=
  ⟨exists_isPeriodic_abs_sub_le_half, fun ⟨_, ⟨hL, hv⟩, huv⟩ ↦
    isEpsPeriodic_of_isPeriodic_abs_sub_le_half hL hv huv⟩

end InfiniteStability

/-! ### 4. Continuous periodic interpolation -/

section PeriodicInterpolation

private theorem linearInterpolate_def (g : ℕ → ℝ) (x : ℝ) :
    TauCeti.linearInterpolate g x =
      g ⌊x⌋₊ + (x - (⌊x⌋₊ : ℝ)) * (g (⌊x⌋₊ + 1) - g ⌊x⌋₊) := rfl

private theorem linearInterpolate_natCast (g : ℕ → ℝ) (n : ℕ) :
    TauCeti.linearInterpolate g (n : ℝ) = g n := by
  simp [TauCeti.linearInterpolate]

private theorem linearInterpolate_of_mem_Icc (g : ℕ → ℝ) {k : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1)) :
    TauCeti.linearInterpolate g x = g k + (x - (k : ℝ)) * (g (k + 1) - g k) := by
  rcases hx.2.lt_or_eq with hlt | rfl
  · have hfl : ⌊x⌋₊ = k := (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hx.1)).mpr ⟨hx.1, hlt⟩
    rw [TauCeti.linearInterpolate, hfl]
  · rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, linearInterpolate_natCast]
    push_cast
    ring

private theorem posZeroExtend_of_pos (u : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Subadditive.posZeroExtend u n = u n := by
  rw [Subadditive.posZeroExtend_def, ite_eq_right (by omega)]

/-- The canonical piecewise-linear interpolation `TauCeti.linearInterpolate g` of any real sequence
$g : \mathbb{N} \to \mathbb{R}$ is continuous on all of $\mathbb{R}$. -/
theorem continuous_linearInterpolate (g : ℕ → ℝ) :
    Continuous (TauCeti.linearInterpolate g) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_or_ge x 1 with hx1 | hx1
  · have h_eq : ∀ y ∈ Set.Iio (1 : ℝ),
        TauCeti.linearInterpolate g y = g 0 + y * (g 1 - g 0) := by
      intro y hy
      rw [linearInterpolate_def, Nat.floor_eq_zero.mpr hy]
      simp
    have hcont : ContinuousAt (fun y : ℝ ↦ g 0 + y * (g 1 - g 0)) x :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
    exact hcont.congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Iio 1, Iio_mem_nhds hx1, fun y hy ↦ (h_eq y hy).symm⟩)
  · set m : ℕ := ⌊x⌋₊ - 1
    have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx1)
    have hm1 : m + 1 = ⌊x⌋₊ := Nat.sub_add_cancel hfl1
    have hxm_lt : (m : ℝ) < x := by
      have h1 : ((m : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
      have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by positivity)
      rw [hm1] at h1
      linarith
    have hxm_hi : x < (m : ℝ) + 2 := by
      have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : (⌊x⌋₊ : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hm1.symm
      linarith
    have hcont_seg : ∀ k : ℕ, ContinuousOn (TauCeti.linearInterpolate g)
        (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
      intro k
      have haff : ContinuousOn (fun y : ℝ ↦ g k + (y - (k : ℝ)) * (g (k + 1) - g k))
          (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
        (continuous_const.add ((continuous_id.sub continuous_const).mul
          continuous_const)).continuousOn
      exact haff.congr fun y hy ↦ linearInterpolate_of_mem_Icc g hy
    have hcont_left : ContinuousOn (TauCeti.linearInterpolate g)
        (Set.Icc (m : ℝ) ((m : ℝ) + 1)) := hcont_seg m
    have hcont_right : ContinuousOn (TauCeti.linearInterpolate g)
        (Set.Icc ((m : ℝ) + 1) ((m : ℝ) + 2)) := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hcont_seg (m + 1)
    have hcont_union : ContinuousOn (TauCeti.linearInterpolate g)
        (Set.Icc (m : ℝ) ((m : ℝ) + 1) ∪ Set.Icc ((m : ℝ) + 1) ((m : ℝ) + 2)) :=
      hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Icc
    have hsub : Set.Icc (m : ℝ) ((m : ℝ) + 2) ⊆
        Set.Icc (m : ℝ) ((m : ℝ) + 1) ∪ Set.Icc ((m : ℝ) + 1) ((m : ℝ) + 2) := by
      intro y hy
      rcases le_or_gt y ((m : ℝ) + 1) with hy1 | hy1
      · exact Or.inl ⟨hy.1, hy1⟩
      · exact Or.inr ⟨hy1.le, hy.2⟩
    exact (hcont_union.mono hsub).continuousAt (Icc_mem_nhds hxm_lt hxm_hi)

/-- On the half-line $[1, \infty)$, the piecewise-linear interpolation of the zero extension of any
sequence is continuous. -/
theorem continuousOn_linearInterpolate_Ici (u : ℕ → ℝ) :
    ContinuousOn (TauCeti.linearInterpolate (Subadditive.posZeroExtend u)) (Set.Ici (1 : ℝ)) :=
  (continuous_linearInterpolate (Subadditive.posZeroExtend u)).continuousOn

/-- On positive integers $n \ge 1$, the piecewise-linear interpolation of
`Subadditive.posZeroExtend u` recovers $u(n)$. -/
theorem linearInterpolate_posZeroExtend_natCast (u : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.linearInterpolate (Subadditive.posZeroExtend u) (n : ℝ) = u n := by
  rw [linearInterpolate_natCast, posZeroExtend_of_pos u hn]

/-- For a positive-index $L$-periodic sequence $u$, its piecewise-linear interpolation on
$[1, \infty)$ is invariant under forward translation by $L$. -/
theorem linearInterpolate_posZeroExtend_add_period {u : ℕ → ℝ} {L : ℕ}
    (hu : ∀ n : ℕ, 1 ≤ n → u (n + L) = u n) {x : ℝ} (hx : x ∈ Set.Ici (1 : ℝ)) :
    TauCeti.linearInterpolate (Subadditive.posZeroExtend u) (x + (L : ℝ)) =
      TauCeti.linearInterpolate (Subadditive.posZeroExtend u) x := by
  set n : ℕ := ⌊x⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor (by simpa using hx)
  have hx_mem : x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) :=
    ⟨Nat.floor_le (by linarith [Set.mem_Ici.mp hx]), (Nat.lt_floor_add_one x).le⟩
  have hxL_mem : x + (L : ℝ) ∈ Set.Icc ((n + L : ℕ) : ℝ) (((n + L : ℕ) : ℝ) + 1) := by
    push_cast
    exact ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩
  rw [linearInterpolate_of_mem_Icc _ hxL_mem,
    linearInterpolate_of_mem_Icc _ hx_mem]
  have h1 : Subadditive.posZeroExtend u (n + L) = u n := by
    rw [posZeroExtend_of_pos u (by omega), hu n hn1]
  have h2 : Subadditive.posZeroExtend u (n + L + 1) = u (n + 1) := by
    rw [posZeroExtend_of_pos u (by omega), show n + L + 1 = (n + 1) + L by omega,
      hu (n + 1) (by omega)]
  have h3 : Subadditive.posZeroExtend u n = u n := posZeroExtend_of_pos u hn1
  have h4 : Subadditive.posZeroExtend u (n + 1) = u (n + 1) :=
    posZeroExtend_of_pos u (by omega)
  rw [h1, h2, h3, h4]
  push_cast
  ring

/-- For a positive-index $L$-periodic sequence $u$, its piecewise-linear interpolation on
$[1, \infty)$ is invariant under all integer shifts $x \mapsto x + k L$ keeping both points in
$[1, \infty)$. -/
theorem linearInterpolate_posZeroExtend_add_zsmul {u : ℕ → ℝ} {L : ℕ}
    (hu : ∀ n : ℕ, 1 ≤ n → u (n + L) = u n) {x : ℝ} (hx : x ∈ Set.Ici (1 : ℝ)) {k : ℤ}
    (hxk : x + (k : ℝ) * (L : ℝ) ∈ Set.Ici (1 : ℝ)) :
    TauCeti.linearInterpolate (Subadditive.posZeroExtend u) (x + (k : ℝ) * (L : ℝ)) =
      TauCeti.linearInterpolate (Subadditive.posZeroExtend u) x := by
  have hnat : ∀ m : ℕ, ∀ y : ℝ, y ∈ Set.Ici (1 : ℝ) →
      TauCeti.linearInterpolate (Subadditive.posZeroExtend u) (y + (m : ℝ) * (L : ℝ)) =
        TauCeti.linearInterpolate (Subadditive.posZeroExtend u) y := by
    intro m
    induction m with
    | zero => intro y _; simp
    | succ m ih =>
      intro y hy
      have hy_shift : y + (L : ℝ) ∈ Set.Ici (1 : ℝ) := by
        simp only [Set.mem_Ici] at hy ⊢
        linarith [Nat.cast_nonneg (α := ℝ) L]
      have hadd : y + ((m + 1 : ℕ) : ℝ) * (L : ℝ) = (y + (L : ℝ)) + (m : ℝ) * (L : ℝ) := by
        push_cast; ring
      rw [hadd, ih (y + (L : ℝ)) hy_shift, linearInterpolate_posZeroExtend_add_period hu hy]
  rcases le_or_gt 0 k with hk0 | hk0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    simpa using hnat m x hx
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
    have hk_eq : k = -(m : ℤ) := by omega
    have hback : (x + (k : ℝ) * (L : ℝ)) + (m : ℝ) * (L : ℝ) = x := by
      rw [hk_eq]
      push_cast
      ring
    calc
      TauCeti.linearInterpolate (Subadditive.posZeroExtend u) (x + (k : ℝ) * (L : ℝ))
          = TauCeti.linearInterpolate (Subadditive.posZeroExtend u)
              ((x + (k : ℝ) * (L : ℝ)) + (m : ℝ) * (L : ℝ)) := (hnat m _ hxk).symm
      _ = TauCeti.linearInterpolate (Subadditive.posZeroExtend u) x := by rw [hback]

/-- Continuous periodic interpolation on $[1, \infty)$: every positive-index $L$-periodic sequence
$u$ admits a continuous function $f : \mathbb{R} \to \mathbb{R}$ on $[1, \infty)$ interpolating
$u$ at all positive integers and invariant under all integer-multiple shifts by $L$ remaining in
$[1, \infty)$. -/
theorem exists_continuousOn_periodic_interp {u : ℕ → ℝ} {L : ℕ}
    (hu : 0 < L ∧ ∀ n : ℕ, 1 ≤ n → u (n + L) = u n) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Set.Ici 1) ∧ (∀ n : ℕ, 1 ≤ n → f n = u n) ∧
      (∀ x ∈ Set.Ici (1 : ℝ), ∀ k : ℤ, x + (k : ℝ) * (L : ℝ) ∈ Set.Ici (1 : ℝ) →
        f (x + (k : ℝ) * (L : ℝ)) = f x) :=
  ⟨TauCeti.linearInterpolate (Subadditive.posZeroExtend u),
    continuousOn_linearInterpolate_Ici u,
    fun _ hn ↦ linearInterpolate_posZeroExtend_natCast u hn,
    fun _ hx _ hxk ↦ linearInterpolate_posZeroExtend_add_zsmul hu.2 hx hxk⟩

/-- Global continuity variant of the periodic interpolation theorem: the interpolant
$f : \mathbb{R} \to \mathbb{R}$ is globally continuous on $\mathbb{R}$, interpolates $u$ on
positive integers, and is $L$-periodic on $[1, \infty)$. -/
theorem exists_continuous_periodic_interp {u : ℕ → ℝ} {L : ℕ}
    (hu : 0 < L ∧ ∀ n : ℕ, 1 ≤ n → u (n + L) = u n) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ n : ℕ, 1 ≤ n → f n = u n) ∧
      (∀ x ∈ Set.Ici (1 : ℝ), ∀ k : ℤ, x + (k : ℝ) * (L : ℝ) ∈ Set.Ici (1 : ℝ) →
        f (x + (k : ℝ) * (L : ℝ)) = f x) :=
  ⟨TauCeti.linearInterpolate (Subadditive.posZeroExtend u),
    continuous_linearInterpolate (Subadditive.posZeroExtend u),
    fun _ hn ↦ linearInterpolate_posZeroExtend_natCast u hn,
    fun _ hx _ hxk ↦ linearInterpolate_posZeroExtend_add_zsmul hu.2 hx hxk⟩

end PeriodicInterpolation

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive and sharpness witness for Hyers--Ulam $\varepsilon$-periodicity: the alternating
sequence $u_n = (-1)^n$ has exact period $2$, is $2$-periodic with period $1$ (witnessed by
$v_n = 0$ with deviation $1 = 2 / 2$), and fails to be $\varepsilon$-periodic with period $1$ for
every $\varepsilon < 2$, even on finite prefixes of length $n \ge 2$. -/
theorem alternating_isEpsPeriodic_witness :
    let u : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n
    IsEpsPeriodic u 2 0 ∧
    IsEpsPeriodic u 1 2 ∧
    (∀ i : ℕ, 1 ≤ i → periodicOrbitMidpoint u 1 i = 0) ∧
    (∀ ε < 2, ¬ IsEpsPeriodic u 1 ε) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ ε < 2, ¬ IsEpsPeriodicOn u n 1 ε) := by
  intro u
  have hu2 : IsEpsPeriodic u 2 0 := by
    refine isEpsPeriodic_zero_iff.mpr ⟨by norm_num, fun n _ ↦ ?_⟩
    dsimp only [u]
    rw [pow_add]
    norm_num
  have hu12 : IsEpsPeriodic u 1 2 := by
    refine ⟨by norm_num, fun i _ k _ ↦ ?_⟩
    set j : ℕ := ((i : ℤ) + k * ((1 : ℕ) : ℤ)).toNat
    have hj_abs : |u j| = 1 := by
      dsimp only [u]
      rw [abs_pow, abs_neg, abs_one, one_pow]
    have hi_abs : |u i| = 1 := by
      dsimp only [u]
      rw [abs_pow, abs_neg, abs_one, one_pow]
    calc
      |u j - u i| ≤ |u j| + |u i| := abs_sub _ _
      _ = 2 := by linarith [hj_abs, hi_abs]
  have hmid : ∀ i : ℕ, 1 ≤ i → periodicOrbitMidpoint u 1 i = 0 := by
    intro i hi
    set S : Set ℝ :=
      { x : ℝ | ∃ k : ℤ, 1 ≤ (i : ℤ) + k ∧ x = u ((i : ℤ) + k).toNat }
    have hS : S = {-1, 1} := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, _, rfl⟩
        dsimp only [u]
        rcases Nat.even_or_odd ((i : ℤ) + k).toNat with he | ho
        · right; exact he.neg_one_pow
        · left; exact ho.neg_one_pow
      · rintro (rfl | rfl)
        · refine ⟨1 - (i : ℤ), by omega, ?_⟩
          have h1 : (i : ℤ) + (1 - (i : ℤ)) = ((1 : ℕ) : ℤ) := by norm_num
          rw [h1, Int.toNat_natCast]
          norm_num [u]
        · refine ⟨2 - (i : ℤ), by omega, ?_⟩
          have h2 : (i : ℤ) + (2 - (i : ℤ)) = ((2 : ℕ) : ℤ) := by norm_num
          rw [h2, Int.toNat_natCast]
          norm_num [u]
    simp only [periodicOrbitMidpoint_def, Nat.cast_one, mul_one]
    change (sSup S + sInf S) / 2 = 0
    rw [hS]
    have hsup : sSup ({-1, 1} : Set ℝ) = 1 := by
      apply le_antisymm
      · refine csSup_le (by simp) ?_
        rintro x (rfl | rfl) <;> norm_num
      · exact le_csSup (Set.Finite.bddAbove (by simp)) (by simp)
    have hinf : sInf ({-1, 1} : Set ℝ) = -1 := by
      apply le_antisymm
      · exact csInf_le (Set.Finite.bddBelow (by simp)) (by simp)
      · refine le_csInf (by simp) ?_
        rintro x (rfl | rfl) <;> norm_num
    rw [hsup, hinf]
    norm_num
  have hsharp_inf : ∀ ε < 2, ¬ IsEpsPeriodic u 1 ε := by
    intro ε hε hu
    have h2 : ((1 : ℕ) : ℤ) + 1 * ((1 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) := by norm_num
    have h12 := hu.2 1 le_rfl 1 (by rw [h2]; omega)
    rw [h2, Int.toNat_natCast] at h12
    norm_num [u] at h12
    linarith
  have hsharp_fin : ∀ n : ℕ, 2 ≤ n → ∀ ε < 2, ¬ IsEpsPeriodicOn u n 1 ε := by
    intro n hn ε hε hu
    have h2 : ((1 : ℕ) : ℤ) + 1 * ((1 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) := by norm_num
    have h12 := hu.2 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) 1 (by rw [h2]; omega)
      (by rw [h2]; omega)
    rw [h2, Int.toNat_natCast] at h12
    norm_num [u] at h12
    linarith
  exact ⟨hu2, hu12, hmid, hsharp_inf, hsharp_fin⟩

/-- Non-tautology witness: the unbounded linear sequence $n \mapsto n$ is not
$\varepsilon$-periodic for any period $L$ or error bound $\varepsilon$. -/
theorem natCast_not_isEpsPeriodic (L : ℕ) (ε : ℝ) :
    ¬ IsEpsPeriodic (fun n : ℕ ↦ (n : ℝ)) L ε := by
  intro h
  obtain ⟨k, hk⟩ := exists_nat_gt ε
  have hcast : ((1 : ℕ) : ℤ) + (k : ℤ) * (L : ℤ) = ((1 + k * L : ℕ) : ℤ) := by
    push_cast; ring
  have hk_shift := h.2 1 le_rfl (k : ℤ) (by rw [hcast]; omega)
  rw [hcast, Int.toNat_natCast] at hk_shift
  have hL : 1 ≤ L := h.1
  have hkl : (k : ℝ) ≤ (k : ℝ) * (L : ℝ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg k) (by exact_mod_cast hL)
  dsimp only at hk_shift
  push_cast at hk_shift
  rw [abs_of_nonneg (by linarith)] at hk_shift
  linarith

/-- Concrete non-vacuity check for continuous periodic interpolation: the piecewise-linear
interpolant of $u_n = (-1)^n$ on $[1, \infty)$ is continuous, satisfies $f(1) = -1$, $f(2) = 1$,
$f(3/2) = 0$, and is $2$-periodic on $[1, \infty)$. -/
theorem alternating_periodic_interp_witness :
    let u : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n
    let f : ℝ → ℝ := TauCeti.linearInterpolate (Subadditive.posZeroExtend u)
    ContinuousOn f (Set.Ici 1) ∧ f 1 = -1 ∧ f 2 = 1 ∧ f (3 / 2 : ℝ) = 0 ∧
      (∀ x ∈ Set.Ici (1 : ℝ), ∀ k : ℤ, x + (k : ℝ) * (2 : ℝ) ∈ Set.Ici (1 : ℝ) →
        f (x + (k : ℝ) * (2 : ℝ)) = f x) := by
  intro u f
  have hu : 0 < 2 ∧ ∀ n : ℕ, 1 ≤ n → u (n + 2) = u n := by
    refine ⟨by norm_num, fun n _ ↦ ?_⟩
    dsimp only [u]
    rw [pow_add]
    norm_num
  have hf1 : f 1 = -1 := by
    have heq := linearInterpolate_posZeroExtend_natCast u (n := 1) le_rfl
    dsimp only [f, u] at heq ⊢
    simpa using heq
  have hf2 : f 2 = 1 := by
    have heq := linearInterpolate_posZeroExtend_natCast u (n := 2) (by norm_num)
    dsimp only [f, u] at heq ⊢
    simpa using heq
  have hf_mid : f (3 / 2 : ℝ) = 0 := by
    have hmem : (3 / 2 : ℝ) ∈ Set.Icc ((1 : ℕ) : ℝ) (((1 : ℕ) : ℝ) + 1) := by norm_num
    dsimp only [f]
    rw [linearInterpolate_of_mem_Icc _ hmem]
    rw [posZeroExtend_of_pos u le_rfl,
      posZeroExtend_of_pos u (by norm_num)]
    norm_num [u]
  exact ⟨continuousOn_linearInterpolate_Ici u, hf1, hf2, hf_mid,
    fun _ hx _ hxk ↦ linearInterpolate_posZeroExtend_add_zsmul hu.2 hx hxk⟩

end Witnesses

end Papers.arxiv_2410_21437
