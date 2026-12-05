module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhiram Gorle, "Stability and
   Synchronization of Kuramoto Oscillators", arXiv:2411.17925, https://arxiv.org/abs/2411.17925.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Necessary Critical Coupling Gain for Synchronization in the All-to-All Kuramoto Model

This module formalizes the necessary critical coupling threshold $K_c$ for the onset of
synchronization in the all-to-all Kuramoto model with non-identical natural frequencies:

1. **Phase-difference dynamics**: the all-to-all Kuramoto vector field `allToAllKuramotoRHS`, the
   pairwise phase-difference identity `phase_diff_rhs_eq`, and the time-derivative formula
   `hasDerivAt_phase_diff` along solutions.
2. **Pairwise coupling objective and global maximization**: the pairwise objective
   `pairCouplingObj`, its unrestricted-sum representation `pairCouplingObj_eq_sum`, the optimal
   half-angle cosine `optHalfAngleCos`, optimal phase difference `optPhaseDiff`, and exact global
   maximum `maxPairCouplingObj`, together with the quadratic characterization
   `quad_optHalfAngleCos`, algebraic formula `maxPairCouplingObj_eq_alg`, global upper bound
   `pairCouplingObj_le_maxPairCouplingObj`, and attainment witness
   `exists_pairCouplingObj_eq_maxPairCouplingObj`.
3. **Strict improvement over $K_L$ and impossibility of synchronization for $K < K_c$**: the strict
   inequality `maxPairCouplingObj_lt_two_mul_pred` ($E_{\max}(N) < 2(N - 1)$ for $N \ge 3$), the
   critical gain `criticalCoupling` ($K_c$) and independent-phase bound `linearCouplingBound`
   ($K_L$), the strict improvement `linearCouplingBound_lt_criticalCoupling` ($K_L < K_c$ for
   $N \ge 3$ and $\omega_{\min} < \omega_{\max}$), and impossibility of asymptotic frequency
   synchronization and equilibria for $0 < K < K_c$
   (`no_asymptoticFrequencySync_of_lt_criticalCoupling`,
   `no_equilibrium_of_lt_criticalCoupling`, and their global `sup'`/`inf'` corollaries).

## Main declarations

- `Papers.«arxiv-2411.17925».allToAllKuramotoRHS`,
  `Papers.«arxiv-2411.17925».phase_diff_rhs_eq`,
  `Papers.«arxiv-2411.17925».hasDerivAt_phase_diff`
- `Papers.«arxiv-2411.17925».pairCouplingObj`,
  `Papers.«arxiv-2411.17925».pairCouplingObj_eq_sum`,
  `Papers.«arxiv-2411.17925».optHalfAngleCos`,
  `Papers.«arxiv-2411.17925».optPhaseDiff`,
  `Papers.«arxiv-2411.17925».maxPairCouplingObj`,
  `Papers.«arxiv-2411.17925».optHalfAngleCos_mem_Ioo`,
  `Papers.«arxiv-2411.17925».quad_optHalfAngleCos`,
  `Papers.«arxiv-2411.17925».maxPairCouplingObj_eq_alg`,
  `Papers.«arxiv-2411.17925».maxPairCouplingObj_pos`,
  `Papers.«arxiv-2411.17925».pairCouplingObj_le_maxPairCouplingObj`,
  `Papers.«arxiv-2411.17925».exists_pairCouplingObj_eq_maxPairCouplingObj`
- `Papers.«arxiv-2411.17925».maxPairCouplingObj_lt_two_mul_pred`,
  `Papers.«arxiv-2411.17925».criticalCoupling`,
  `Papers.«arxiv-2411.17925».linearCouplingBound`,
  `Papers.«arxiv-2411.17925».linearCouplingBound_lt_criticalCoupling`,
  `Papers.«arxiv-2411.17925».no_asymptoticFrequencySync_of_lt_criticalCoupling`,
  `Papers.«arxiv-2411.17925».no_asymptoticFrequencySync_of_lt_criticalCoupling_sup`,
  `Papers.«arxiv-2411.17925».no_equilibrium_of_lt_criticalCoupling`,
  `Papers.«arxiv-2411.17925».no_equilibrium_of_lt_criticalCoupling_sup`

## Source correspondence

- `main.tex` (`arXiv:2411.17925`, Section 3.3,
  "Onset of Synchronization: (for non-identical oscillators)", lines 946–1025).
  In the intermediate display for $E$, the source omits the $k \neq i, j$ restriction on the
  summation symbol while retaining the leading $2\sin(\theta_j - \theta_i)$ term; the subsequent
  derivation and $E_{\max}$ formula use the $k \neq i, j$ sum (`pairCouplingObj`), which equals
  $\sum_k (\sin(\theta_k - \theta_i) + \sin(\theta_j - \theta_k))$ for $i \neq j$
  (`pairCouplingObj_eq_sum`).
-/

@[expose] public section

namespace Papers.arxiv_2411_17925

/-! ### Phase-difference dynamics -/

/-- Right-hand side of the all-to-all Kuramoto phase oscillator ODE on a finite vertex set `V`:
$\dot{\theta}_i = \omega_i + \frac{K}{|V|} \sum_{j \in V} \sin(\theta_j - \theta_i)$. -/
noncomputable def allToAllKuramotoRHS {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ)
    (θ : V → ℝ) (i : V) : ℝ :=
  ω i + (K / Fintype.card V) * ∑ j : V, Real.sin (θ j - θ i)

theorem allToAllKuramotoRHS_def {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ)
    (θ : V → ℝ) (i : V) :
    allToAllKuramotoRHS ω K θ i =
      ω i + (K / Fintype.card V) * ∑ j : V, Real.sin (θ j - θ i) :=
  rfl

/-- Pairwise phase-difference right-hand side identity for the all-to-all Kuramoto model: for any
oscillators $i, j \in V$, the velocity difference $\dot{\theta}_i - \dot{\theta}_j$ separates
$-2\sin(\theta_i - \theta_j)$ from the remaining sum over $k \neq i, j$. -/
theorem phase_diff_rhs_eq {V : Type*} [Fintype V] [DecidableEq V]
    (ω : V → ℝ) (K : ℝ) (θ : V → ℝ) (i j : V) :
    allToAllKuramotoRHS ω K θ i - allToAllKuramotoRHS ω K θ j =
      ω i - ω j + (K / Fintype.card V) * (-2 * Real.sin (θ i - θ j) +
        ∑ k ∈ (Finset.univ.erase j).erase i,
          (Real.sin (θ k - θ i) + Real.sin (θ j - θ k))) := by
  rw [allToAllKuramotoRHS_def, allToAllKuramotoRHS_def]
  by_cases hij : i = j
  · subst hij
    have hsum :
        ∑ k ∈ (Finset.univ.erase i).erase i,
          (Real.sin (θ k - θ i) + Real.sin (θ i - θ k)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hneg : θ i - θ k = -(θ k - θ i) := by ring
      rw [hneg, Real.sin_neg, add_neg_cancel]
    simp only [sub_self, Real.sin_zero, hsum, mul_zero, add_zero]
  · set S := (Finset.univ.erase j).erase i
    have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have hsum_i :
        ∑ k : V, Real.sin (θ k - θ i) =
          -Real.sin (θ i - θ j) + ∑ k ∈ S, Real.sin (θ k - θ i) := by
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ Real.sin (θ k - θ i)) (Finset.mem_univ j)]
      rw [← Finset.add_sum_erase (Finset.univ.erase j) (fun k ↦ Real.sin (θ k - θ i)) hi_mem]
      have hneg : θ j - θ i = -(θ i - θ j) := by ring
      rw [sub_self, Real.sin_zero, hneg, Real.sin_neg]
      ring
    have hsum_j :
        ∑ k : V, Real.sin (θ k - θ j) =
          Real.sin (θ i - θ j) + ∑ k ∈ S, Real.sin (θ k - θ j) := by
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ Real.sin (θ k - θ j)) (Finset.mem_univ j)]
      rw [← Finset.add_sum_erase (Finset.univ.erase j) (fun k ↦ Real.sin (θ k - θ j)) hi_mem]
      rw [sub_self, Real.sin_zero]
      ring
    have hsum_diff :
        (∑ k : V, Real.sin (θ k - θ i)) - (∑ k : V, Real.sin (θ k - θ j)) =
          -2 * Real.sin (θ i - θ j) +
            ∑ k ∈ S, (Real.sin (θ k - θ i) + Real.sin (θ j - θ k)) := by
      rw [hsum_i, hsum_j]
      have hsub :
          (∑ k ∈ S, Real.sin (θ k - θ i)) - (∑ k ∈ S, Real.sin (θ k - θ j)) =
            ∑ k ∈ S, (Real.sin (θ k - θ i) + Real.sin (θ j - θ k)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hneg : θ j - θ k = -(θ k - θ j) := by ring
        rw [hneg, Real.sin_neg, sub_eq_add_neg]
      linarith
    calc
      ω i + (K / Fintype.card V) * ∑ k : V, Real.sin (θ k - θ i) -
          (ω j + (K / Fintype.card V) * ∑ k : V, Real.sin (θ k - θ j))
        = ω i - ω j + (K / Fintype.card V) *
            ((∑ k : V, Real.sin (θ k - θ i)) - (∑ k : V, Real.sin (θ k - θ j))) := by ring
      _ = ω i - ω j + (K / Fintype.card V) * (-2 * Real.sin (θ i - θ j) +
            ∑ k ∈ S, (Real.sin (θ k - θ i) + Real.sin (θ j - θ k))) := by rw [hsum_diff]

/-- Time derivative of the pairwise phase difference $\theta_i(t) - \theta_j(t)$ along a
solution $\theta$ of the all-to-all Kuramoto model. -/
theorem hasDerivAt_phase_diff {V : Type*} [Fintype V] [DecidableEq V]
    (ω : V → ℝ) (K : ℝ) (θ : ℝ → V → ℝ)
    (hθ : ∀ t u, HasDerivAt (fun s ↦ θ s u) (allToAllKuramotoRHS ω K (θ t) u) t)
    (t : ℝ) (i j : V) :
    HasDerivAt (fun s ↦ θ s i - θ s j)
      (ω i - ω j + (K / Fintype.card V) * (-2 * Real.sin (θ t i - θ t j) +
        ∑ k ∈ (Finset.univ.erase j).erase i,
          (Real.sin (θ t k - θ t i) + Real.sin (θ t j - θ t k)))) t := by
  rw [← phase_diff_rhs_eq ω K (θ t) i j]
  exact (hθ t i).sub (hθ t j)

/-! ### Pairwise coupling objective and global maximization -/

/-- Pairwise coupling objective
$E_{ij}(\theta) = 2\sin(\theta_j - \theta_i) + \sum_{k \neq i, j} (\sin(\theta_k - \theta_i) +
\sin(\theta_j - \theta_k))$ governing the sustainable frequency separation. -/
noncomputable def pairCouplingObj {V : Type*} [Fintype V] [DecidableEq V]
    (i j : V) (θ : V → ℝ) : ℝ :=
  2 * Real.sin (θ j - θ i) +
    ∑ k ∈ (Finset.univ.erase j).erase i, (Real.sin (θ k - θ i) + Real.sin (θ j - θ k))

theorem pairCouplingObj_def {V : Type*} [Fintype V] [DecidableEq V]
    (i j : V) (θ : V → ℝ) :
    pairCouplingObj i j θ =
      2 * Real.sin (θ j - θ i) +
        ∑ k ∈ (Finset.univ.erase j).erase i, (Real.sin (θ k - θ i) + Real.sin (θ j - θ k)) :=
  rfl

private theorem phase_diff_rhs_eq_pairCouplingObj {V : Type*} [Fintype V] [DecidableEq V]
    (ω : V → ℝ) (K : ℝ) (θ : V → ℝ) (i j : V) :
    allToAllKuramotoRHS ω K θ i - allToAllKuramotoRHS ω K θ j =
      ω i - ω j + (K / Fintype.card V) * pairCouplingObj i j θ := by
  rw [phase_diff_rhs_eq, pairCouplingObj_def]
  have hneg : θ j - θ i = -(θ i - θ j) := by ring
  rw [hneg, Real.sin_neg]
  ring

private theorem pairCouplingObj_neg {V : Type*} [Fintype V] [DecidableEq V]
    (i j : V) (θ : V → ℝ) :
    pairCouplingObj i j (-θ) = -pairCouplingObj i j θ := by
  rw [pairCouplingObj_def, pairCouplingObj_def]
  have h1 : (-θ) j - (-θ) i = -(θ j - θ i) := by
    rw [Pi.neg_apply, Pi.neg_apply]
    ring
  rw [h1, Real.sin_neg]
  have hsum :
      ∑ k ∈ (Finset.univ.erase j).erase i,
          (Real.sin ((-θ) k - (-θ) i) + Real.sin ((-θ) j - (-θ) k)) =
        -(∑ k ∈ (Finset.univ.erase j).erase i,
          (Real.sin (θ k - θ i) + Real.sin (θ j - θ k))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : (-θ) k - (-θ) i = -(θ k - θ i) := by
      rw [Pi.neg_apply, Pi.neg_apply]
      ring
    have hk2 : (-θ) j - (-θ) k = -(θ j - θ k) := by
      rw [Pi.neg_apply, Pi.neg_apply]
      ring
    rw [hk1, hk2, Real.sin_neg, Real.sin_neg]
    ring
  rw [hsum]
  ring

/-- For distinct oscillators $i \neq j$, the pairwise coupling objective equals the full vertex
sum $\sum_{k \in V} (\sin(\theta_k - \theta_i) + \sin(\theta_j - \theta_k))$. -/
theorem pairCouplingObj_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (i j : V) (hij : i ≠ j) (θ : V → ℝ) :
    pairCouplingObj i j θ = ∑ k : V, (Real.sin (θ k - θ i) + Real.sin (θ j - θ k)) := by
  rw [pairCouplingObj_def]
  let f : V → ℝ := fun k ↦ Real.sin (θ k - θ i) + Real.sin (θ j - θ k)
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  change 2 * Real.sin (θ j - θ i) + ∑ k ∈ (Finset.univ.erase j).erase i, f k = ∑ k : V, f k
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)]
  rw [← Finset.add_sum_erase (Finset.univ.erase j) f hi_mem]
  have hfi : f i = Real.sin (θ j - θ i) := by simp [f]
  have hfj : f j = Real.sin (θ j - θ i) := by simp [f]
  rw [hfi, hfj]
  ring

/-- Optimal half-angle cosine $c^* = \frac{-(N - 2) + \sqrt{(N - 2)^2 + 32}}{8}$ maximizing the
pairwise coupling objective over all phase configurations on $N$ oscillators. -/
noncomputable def optHalfAngleCos (N : ℕ) : ℝ :=
  (-(N - 2 : ℝ) + Real.sqrt ((N - 2 : ℝ) ^ 2 + 32)) / 8

theorem optHalfAngleCos_def (N : ℕ) :
    optHalfAngleCos N = (-(N - 2 : ℝ) + Real.sqrt ((N - 2 : ℝ) ^ 2 + 32)) / 8 :=
  rfl

/-- Optimal phase difference $\Delta^* = 2 \arccos(c^*)$ between the extreme-frequency
oscillators. -/
noncomputable def optPhaseDiff (N : ℕ) : ℝ :=
  2 * Real.arccos (optHalfAngleCos N)

theorem optPhaseDiff_def (N : ℕ) :
    optPhaseDiff N = 2 * Real.arccos (optHalfAngleCos N) :=
  rfl

/-- Maximum value $E_{\max}(N) = 2\sin(\Delta^*) + 2(N - 2)\sin(\Delta^* / 2)$ of the pairwise
coupling objective over $N$ oscillators. -/
noncomputable def maxPairCouplingObj (N : ℕ) : ℝ :=
  2 * Real.sin (optPhaseDiff N) + 2 * (N - 2 : ℝ) * Real.sin (optPhaseDiff N / 2)

theorem maxPairCouplingObj_def (N : ℕ) :
    maxPairCouplingObj N =
      2 * Real.sin (optPhaseDiff N) + 2 * (N - 2 : ℝ) * Real.sin (optPhaseDiff N / 2) :=
  rfl

/-- For $N \ge 2$, the optimal half-angle cosine satisfies $c^* \le \frac{\sqrt{2}}{2}$. -/
theorem optHalfAngleCos_le_sqrt_two_div_two (N : ℕ) (hN : 2 ≤ N) :
    optHalfAngleCos N ≤ Real.sqrt 2 / 2 := by
  rw [optHalfAngleCos_def]
  set m : ℝ := (N : ℝ) - 2
  have hm : 0 ≤ m := by
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hsqrt_nonneg : 0 ≤ m + 4 * Real.sqrt 2 := by positivity
  have hsq : m ^ 2 + 32 ≤ (m + 4 * Real.sqrt 2) ^ 2 := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
    calc
      m ^ 2 + 32 ≤ m ^ 2 + 8 * m * Real.sqrt 2 + 32 := by
        have hmul : 0 ≤ 8 * m * Real.sqrt 2 := by positivity
        linarith
      _ = m ^ 2 + 8 * m * Real.sqrt 2 + 16 * (Real.sqrt 2) ^ 2 := by rw [h2]; ring
      _ = (m + 4 * Real.sqrt 2) ^ 2 := by ring
  have hle : Real.sqrt (m ^ 2 + 32) ≤ m + 4 * Real.sqrt 2 :=
    Real.sqrt_le_left hsqrt_nonneg |>.mpr hsq
  linarith

/-- For $N \ge 2$, the optimal half-angle cosine lies strictly in $(0, 1)$. -/
theorem optHalfAngleCos_mem_Ioo (N : ℕ) (hN : 2 ≤ N) :
    optHalfAngleCos N ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [optHalfAngleCos_def]
    set m : ℝ := (N : ℝ) - 2
    have hlt : m < Real.sqrt (m ^ 2 + 32) := Real.lt_sqrt_of_sq_lt (by linarith)
    linarith
  · have hle := optHalfAngleCos_le_sqrt_two_div_two N hN
    have hsqrt2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith

/-- For $N \ge 2$, the optimal half-angle cosine $c^*$ satisfies the quadratic equation
$4(c^*)^2 + (N - 2)c^* - 2 = 0$. -/
theorem quad_optHalfAngleCos (N : ℕ) (hN : 2 ≤ N) :
    4 * (optHalfAngleCos N) ^ 2 + (N - 2 : ℝ) * optHalfAngleCos N - 2 = 0 := by
  rw [optHalfAngleCos_def]
  have hm : (N - 2 : ℝ) = ((N - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hN]
    norm_num
  rw [hm]
  set m : ℝ := ((N - 2 : ℕ) : ℝ)
  set s : ℝ := Real.sqrt (m ^ 2 + 32)
  have hs : s ^ 2 = m ^ 2 + 32 := Real.sq_sqrt (by positivity)
  calc
    4 * ((-m + s) / 8) ^ 2 + m * ((-m + s) / 8) - 2
      = (s ^ 2 - (m ^ 2 + 32)) / 16 := by ring
    _ = 0 := by rw [hs]; ring

/-- Algebraic expression for the maximum pairwise coupling objective for $N \ge 2$:
$E_{\max}(N) = (4 c^* + 2(N - 2))\sqrt{1 - (c^*)^2}$. -/
theorem maxPairCouplingObj_eq_alg (N : ℕ) (hN : 2 ≤ N) :
    maxPairCouplingObj N =
      (4 * optHalfAngleCos N + 2 * (N - 2 : ℝ)) * Real.sqrt (1 - (optHalfAngleCos N) ^ 2) := by
  rw [maxPairCouplingObj_def, optPhaseDiff_def]
  set c := optHalfAngleCos N
  obtain ⟨hc_pos, hc_lt⟩ := optHalfAngleCos_mem_Ioo N hN
  have hc_ge : -1 ≤ c := by linarith
  have hc_le : c ≤ 1 := by linarith
  have hdiv : 2 * Real.arccos c / 2 = Real.arccos c := by ring
  rw [hdiv, Real.sin_two_mul, Real.cos_arccos hc_ge hc_le, Real.sin_arccos]
  ring

/-- For $N \ge 2$, the maximum pairwise coupling objective $E_{\max}(N)$ is strictly positive. -/
theorem maxPairCouplingObj_pos (N : ℕ) (hN : 2 ≤ N) :
    0 < maxPairCouplingObj N := by
  rw [maxPairCouplingObj_eq_alg N hN]
  obtain ⟨hc_pos, hc_lt⟩ := optHalfAngleCos_mem_Ioo N hN
  have hN' : (0 : ℝ) ≤ (N - 2 : ℝ) := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h1 : 0 < 4 * optHalfAngleCos N + 2 * (N - 2 : ℝ) := by linarith
  have h2 : 0 < Real.sqrt (1 - (optHalfAngleCos N) ^ 2) := by
    refine Real.sqrt_pos.mpr ?_
    nlinarith
  exact mul_pos h1 h2

private theorem card_univ_erase_erase {V : Type*} [Fintype V] [DecidableEq V]
    (i j : V) (hij : i ≠ j) :
    ((Finset.univ.erase j).erase i).card = Fintype.card V - 2 := by
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  rw [Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ]
  omega

/-- Global maximization theorem: for any finite oscillator set $V$ with $|V| \ge 2$, any
distinct oscillators $i \neq j$, and any phase configuration $\theta : V \to \mathbb{R}$,
the pairwise coupling objective satisfies $E_{ij}(\theta) \le E_{\max}(|V|)$. -/
theorem pairCouplingObj_le_maxPairCouplingObj {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) (i j : V) (hij : i ≠ j) (θ : V → ℝ) :
    pairCouplingObj i j θ ≤ maxPairCouplingObj (Fintype.card V) := by
  set N := Fintype.card V
  set S := (Finset.univ.erase j).erase i
  set Δ := θ j - θ i
  set μ := (θ i + θ j) / 2
  have htrig :
      pairCouplingObj i j θ =
        4 * Real.cos (Δ / 2) * Real.sin (Δ / 2) +
          2 * Real.sin (Δ / 2) * ∑ k ∈ S, Real.cos (θ k - μ) := by
    rw [pairCouplingObj_def]
    have h1 : 2 * Real.sin Δ = 4 * Real.cos (Δ / 2) * Real.sin (Δ / 2) := by
      have hΔ : Δ = 2 * (Δ / 2) := by ring
      conv_lhs => rw [hΔ, Real.sin_two_mul]
      ring
    have h2 :
        ∑ k ∈ S, (Real.sin (θ k - θ i) + Real.sin (θ j - θ k)) =
          2 * Real.sin (Δ / 2) * ∑ k ∈ S, Real.cos (θ k - μ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.sin_add_sin]
      have ha : ((θ k - θ i) + (θ j - θ k)) / 2 = Δ / 2 := by ring
      have hb : ((θ k - θ i) - (θ j - θ k)) / 2 = θ k - μ := by ring
      rw [ha, hb]
    rw [h1, h2]
  set c := |Real.cos (Δ / 2)|
  have hc_nonneg : 0 ≤ c := abs_nonneg _
  have hc_le_one : c ≤ 1 := Real.abs_cos_le_one _
  have hsin_sq : Real.sin (Δ / 2) ^ 2 = 1 - c ^ 2 := by
    have hsq := Real.sin_sq_add_cos_sq (Δ / 2)
    have habs : c ^ 2 = Real.cos (Δ / 2) ^ 2 := sq_abs _
    linarith
  have habs_sin : |Real.sin (Δ / 2)| = Real.sqrt (1 - c ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs, hsin_sq]
  have hsum_bound : |∑ k ∈ S, Real.cos (θ k - μ)| ≤ (N - 2 : ℝ) := by
    calc
      |∑ k ∈ S, Real.cos (θ k - μ)|
        ≤ ∑ k ∈ S, |Real.cos (θ k - μ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ S, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ Real.abs_cos_le_one _
      _ = (S.card : ℝ) := by simp
      _ = (N - 2 : ℝ) := by
        rw [card_univ_erase_erase i j hij, Nat.cast_sub hV]
        norm_num
  have hbound_c :
      pairCouplingObj i j θ ≤ (4 * c + 2 * (N - 2 : ℝ)) * Real.sqrt (1 - c ^ 2) := by
    calc
      pairCouplingObj i j θ
        ≤ |pairCouplingObj i j θ| := le_abs_self _
      _ = |4 * Real.cos (Δ / 2) * Real.sin (Δ / 2) +
            2 * Real.sin (Δ / 2) * ∑ k ∈ S, Real.cos (θ k - μ)| := by rw [htrig]
      _ ≤ |4 * Real.cos (Δ / 2) * Real.sin (Δ / 2)| +
            |2 * Real.sin (Δ / 2) * ∑ k ∈ S, Real.cos (θ k - μ)| := abs_add_le _ _
      _ = 4 * c * |Real.sin (Δ / 2)| +
            2 * |Real.sin (Δ / 2)| * |∑ k ∈ S, Real.cos (θ k - μ)| := by
        rw [abs_mul, abs_mul, abs_mul]
        norm_num [c]
      _ ≤ 4 * c * |Real.sin (Δ / 2)| + 2 * |Real.sin (Δ / 2)| * (N - 2 : ℝ) := by
        gcongr
      _ = (4 * c + 2 * (N - 2 : ℝ)) * Real.sqrt (1 - c ^ 2) := by
        rw [habs_sin]
        ring
  set m : ℝ := (N - 2 : ℝ)
  have hm_nonneg : 0 ≤ m := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hV
    linarith
  set c_star := optHalfAngleCos N
  obtain ⟨hc_star_pos, hc_star_lt⟩ := optHalfAngleCos_mem_Ioo N hV
  have hq : 4 * c_star ^ 2 + m * c_star - 2 = 0 := quad_optHalfAngleCos N hV
  have hpoly :
      (2 * c_star + m) ^ 2 * (1 - c_star ^ 2) - (2 * c + m) ^ 2 * (1 - c ^ 2) =
        (c - c_star) ^ 2 *
          (4 * c ^ 2 + 4 * (2 * c_star + m) * c +
            (4 * c_star ^ 2 + 6 * m * c_star + m ^ 2)) := by
    linear_combination 2 * (c ^ 2 - c_star ^ 2 + m * (c - c_star)) * hq
  have hpoly_nonneg :
      0 ≤ (2 * c_star + m) ^ 2 * (1 - c_star ^ 2) - (2 * c + m) ^ 2 * (1 - c ^ 2) := by
    rw [hpoly]
    positivity
  have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
  have h1cs : 0 ≤ 1 - c_star ^ 2 := by nlinarith
  have hsq_le :
      ((4 * c + 2 * m) * Real.sqrt (1 - c ^ 2)) ^ 2 ≤
        ((4 * c_star + 2 * m) * Real.sqrt (1 - c_star ^ 2)) ^ 2 := by
    calc
      ((4 * c + 2 * m) * Real.sqrt (1 - c ^ 2)) ^ 2
        = 4 * ((2 * c + m) ^ 2 * (Real.sqrt (1 - c ^ 2)) ^ 2) := by ring
      _ = 4 * ((2 * c + m) ^ 2 * (1 - c ^ 2)) := by rw [Real.sq_sqrt h1c]
      _ ≤ 4 * ((2 * c_star + m) ^ 2 * (1 - c_star ^ 2)) := by linarith
      _ = 4 * ((2 * c_star + m) ^ 2 * (Real.sqrt (1 - c_star ^ 2)) ^ 2) := by
        rw [Real.sq_sqrt h1cs]
      _ = ((4 * c_star + 2 * m) * Real.sqrt (1 - c_star ^ 2)) ^ 2 := by ring
  have hrhs_nonneg : 0 ≤ (4 * c_star + 2 * m) * Real.sqrt (1 - c_star ^ 2) := by positivity
  have halg_le :
      (4 * c + 2 * m) * Real.sqrt (1 - c ^ 2) ≤
        (4 * c_star + 2 * m) * Real.sqrt (1 - c_star ^ 2) :=
    (abs_le_of_sq_le_sq' hsq_le hrhs_nonneg).2
  rw [maxPairCouplingObj_eq_alg N hV]
  exact hbound_c.trans halg_le

/-- Sharpness of the global maximum: for any finite oscillator set $V$ with $|V| \ge 2$ and
distinct $i \neq j$, there exists a phase configuration $\theta : V \to \mathbb{R}$ achieving
$E_{ij}(\theta) = E_{\max}(|V|)$. -/
theorem exists_pairCouplingObj_eq_maxPairCouplingObj {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) (i j : V) (hij : i ≠ j) :
    ∃ θ : V → ℝ, pairCouplingObj i j θ = maxPairCouplingObj (Fintype.card V) := by
  set N := Fintype.card V
  set Δ := optPhaseDiff N
  refine ⟨fun k ↦ if k = i then 0 else if k = j then Δ else Δ / 2, ?_⟩
  rw [pairCouplingObj_def, maxPairCouplingObj_def]
  have hji : j ≠ i := hij.symm
  have hsum :
      ∑ k ∈ (Finset.univ.erase j).erase i,
          (Real.sin ((if k = i then 0 else if k = j then Δ else Δ / 2) - 0) +
            Real.sin (Δ - (if k = i then 0 else if k = j then Δ else Δ / 2))) =
        2 * (N - 2 : ℝ) * Real.sin (Δ / 2) := by
    have hcongr :
        ∑ k ∈ (Finset.univ.erase j).erase i,
            (Real.sin ((if k = i then 0 else if k = j then Δ else Δ / 2) - 0) +
              Real.sin (Δ - (if k = i then 0 else if k = j then Δ else Δ / 2))) =
          ∑ _k ∈ (Finset.univ.erase j).erase i, (2 * Real.sin (Δ / 2)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp only [hki, hkj, ↓reduceIte, sub_zero]
      have hhalf : Δ - Δ / 2 = Δ / 2 := by ring
      rw [hhalf]
      ring
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_univ_erase_erase i j hij, Nat.cast_sub hV]
    norm_num
    ring
  simp only [↓reduceIte, hji]
  rw [sub_zero, hsum]

/-! ### Strict improvement over $K_L$ and impossibility of synchronization for $K < K_c$ -/

/-- For $N \ge 3$, the optimal pairwise coupling objective satisfies $E_{\max}(N) < 2(N - 1)$,
reflecting the geometric coupling constraint among phase differences on the circle. -/
theorem maxPairCouplingObj_lt_two_mul_pred (N : ℕ) (hN : 3 ≤ N) :
    maxPairCouplingObj N < 2 * (N - 1 : ℝ) := by
  rw [maxPairCouplingObj_def]
  set Δ := optPhaseDiff N
  have hsin1 : Real.sin Δ ≤ 1 := Real.sin_le_one Δ
  have hsin2 : Real.sin (Δ / 2) ≤ 1 := Real.sin_le_one (Δ / 2)
  have hN_sub : (0 : ℝ) < (N - 2 : ℝ) := by
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hle : 2 * Real.sin Δ + 2 * (N - 2 : ℝ) * Real.sin (Δ / 2) ≤ 2 * (N - 1 : ℝ) := by
    have hmul : 2 * (N - 2 : ℝ) * Real.sin (Δ / 2) ≤ 2 * (N - 2 : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hsin2 (by linarith)
    linarith
  by_contra hnot
  have hge : 2 * (N - 1 : ℝ) ≤ 2 * Real.sin Δ + 2 * (N - 2 : ℝ) * Real.sin (Δ / 2) :=
    le_of_not_gt hnot
  have hmul_le : 2 * (N - 2 : ℝ) * Real.sin (Δ / 2) ≤ 2 * (N - 2 : ℝ) := by
    have hmul : 2 * (N - 2 : ℝ) * Real.sin (Δ / 2) ≤ 2 * (N - 2 : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hsin2 (by linarith)
    linarith
  have h1 : Real.sin Δ = 1 := by linarith
  have h2_le : 2 * (N - 2 : ℝ) ≤ 2 * (N - 2 : ℝ) * Real.sin (Δ / 2) := by linarith
  have h2 : Real.sin (Δ / 2) = 1 :=
    le_antisymm hsin2 ((le_mul_iff_one_le_right (by linarith)).mp h2_le)
  have hcos_sq : Real.cos (Δ / 2) ^ 2 = 0 := by
    have hsq := Real.sin_sq_add_cos_sq (Δ / 2)
    rw [h2] at hsq
    linarith
  have hcos : Real.cos (Δ / 2) = 0 := sq_eq_zero_iff.mp hcos_sq
  have hsin_zero : Real.sin Δ = 0 := by
    have hΔ : Δ = 2 * (Δ / 2) := by ring
    rw [hΔ, Real.sin_two_mul, hcos]
    ring
  linarith

/-- Necessary critical coupling gain $K_c = \frac{(\omega_{\max} - \omega_{\min}) N}{E_{\max}(N)}$
for synchronization in the all-to-all Kuramoto model. -/
noncomputable def criticalCoupling (ω_max ω_min : ℝ) (N : ℕ) : ℝ :=
  (ω_max - ω_min) * N / maxPairCouplingObj N

theorem criticalCoupling_def (ω_max ω_min : ℝ) (N : ℕ) :
    criticalCoupling ω_max ω_min N = (ω_max - ω_min) * N / maxPairCouplingObj N :=
  rfl

/-- Classical linear coupling bound $K_L = \frac{(\omega_{\max} - \omega_{\min}) N}{2(N - 1)}$
obtained by bounding each pairwise sine independently by $1$. -/
noncomputable def linearCouplingBound (ω_max ω_min : ℝ) (N : ℕ) : ℝ :=
  (ω_max - ω_min) * N / (2 * (N - 1 : ℝ))

theorem linearCouplingBound_def (ω_max ω_min : ℝ) (N : ℕ) :
    linearCouplingBound ω_max ω_min N = (ω_max - ω_min) * N / (2 * (N - 1 : ℝ)) :=
  rfl

/-- Strict improvement over the independent-phase bound: for $N \ge 3$ and
$\omega_{\min} < \omega_{\max}$, $K_L < K_c$. -/
theorem linearCouplingBound_lt_criticalCoupling (ω_max ω_min : ℝ) (N : ℕ)
    (hN : 3 ≤ N) (hω : ω_min < ω_max) :
    linearCouplingBound ω_max ω_min N < criticalCoupling ω_max ω_min N := by
  rw [linearCouplingBound_def, criticalCoupling_def]
  have hE_pos : 0 < maxPairCouplingObj N := maxPairCouplingObj_pos N (by omega)
  have hE_lt : maxPairCouplingObj N < 2 * (N - 1 : ℝ) := maxPairCouplingObj_lt_two_mul_pred N hN
  have hnum_pos : 0 < (ω_max - ω_min) * N := by
    have h1 : 0 < ω_max - ω_min := sub_pos.mpr hω
    have h2 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    exact mul_pos h1 h2
  exact div_lt_div_of_pos_left hnum_pos hE_pos hE_lt

private theorem sub_pos_le_allToAllKuramotoRHS_sub {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (ω : V → ℝ) (i j : V) (hω : ω j < ω i)
    (K : ℝ) (hK_pos : 0 < K)
    (hK_lt : K < (ω i - ω j) * Fintype.card V / maxPairCouplingObj (Fintype.card V)) :
    ∃ δ > 0, ∀ θ : V → ℝ,
      δ ≤ allToAllKuramotoRHS ω K θ i - allToAllKuramotoRHS ω K θ j := by
  classical
  have hij : i ≠ j := ne_of_apply_ne ω (ne_of_gt hω)
  set N := Fintype.card V
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hE_pos : 0 < maxPairCouplingObj N := maxPairCouplingObj_pos N hV
  have hmul : K * maxPairCouplingObj N < (ω i - ω j) * N := (lt_div_iff₀ hE_pos).mp hK_lt
  have hKN : (K / N) * maxPairCouplingObj N < ω i - ω j := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hN_pos]
    exact hmul
  refine ⟨(ω i - ω j) - (K / N) * maxPairCouplingObj N, sub_pos.mpr hKN, fun θ ↦ ?_⟩
  rw [phase_diff_rhs_eq_pairCouplingObj]
  have hneg : -maxPairCouplingObj N ≤ pairCouplingObj i j θ := by
    have h := pairCouplingObj_le_maxPairCouplingObj hV i j hij (-θ)
    rw [pairCouplingObj_neg] at h
    linarith
  have hKN_nonneg : 0 ≤ K / N := div_nonneg hK_pos.le hN_pos.le
  have hmul_le : (K / N) * (-maxPairCouplingObj N) ≤ (K / N) * pairCouplingObj i j θ :=
    mul_le_mul_of_nonneg_left hneg hKN_nonneg
  linarith

/-- Impossibility of asymptotic phase-velocity synchronization ($\dot{\theta}_i - \dot{\theta}_j
\to 0$ as $t \to \infty$) for $0 < K < K_c$ in terms of time derivatives. -/
theorem not_tendsto_deriv_phase_diff_of_lt_criticalCoupling {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (ω : V → ℝ) (i j : V) (hω : ω j < ω i)
    (K : ℝ) (hK_pos : 0 < K)
    (hK_lt : K < (ω i - ω j) * Fintype.card V / maxPairCouplingObj (Fintype.card V))
    (θ : ℝ → V → ℝ)
    (hθ : ∀ t u, HasDerivAt (fun s ↦ θ s u) (allToAllKuramotoRHS ω K (θ t) u) t) :
    ¬ Filter.Tendsto (fun t ↦ deriv (fun s ↦ θ s i - θ s j) t) Filter.atTop (nhds 0) := by
  obtain ⟨δ, hδ_pos, hδ_le⟩ :=
    sub_pos_le_allToAllKuramotoRHS_sub hV ω i j hω K hK_pos hK_lt
  intro hTendsto
  have hle : ∀ t, δ ≤ deriv (fun s ↦ θ s i - θ s j) t := by
    intro t
    have hderiv :
        deriv (fun s ↦ θ s i - θ s j) t =
          allToAllKuramotoRHS ω K (θ t) i - allToAllKuramotoRHS ω K (θ t) j :=
      ((hθ t i).sub (hθ t j)).deriv
    rw [hderiv]
    exact hδ_le (θ t)
  have hlim : δ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hTendsto (Filter.Eventually.of_forall hle)
  linarith

/-- Impossibility of asymptotic frequency synchronization for $0 < K < K_c$: no trajectory
$\theta(t)$ of the all-to-all Kuramoto model can have $\dot{\theta}_i(t) - \dot{\theta}_j(t) \to 0$
as $t \to \infty$ when $K < \frac{(\omega_i - \omega_j) N}{E_{\max}(N)}$. -/
theorem no_asymptoticFrequencySync_of_lt_criticalCoupling {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (ω : V → ℝ) (i j : V) (hω : ω j < ω i)
    (K : ℝ) (hK_pos : 0 < K)
    (hK_lt : K < (ω i - ω j) * Fintype.card V / maxPairCouplingObj (Fintype.card V))
    (θ : ℝ → V → ℝ)
    (hθ : ∀ t u, HasDerivAt (fun s ↦ θ s u) (allToAllKuramotoRHS ω K (θ t) u) t) :
    ¬ Filter.Tendsto
      (fun t ↦ allToAllKuramotoRHS ω K (θ t) i - allToAllKuramotoRHS ω K (θ t) j)
      Filter.atTop (nhds 0) := by
  intro hTendsto
  apply not_tendsto_deriv_phase_diff_of_lt_criticalCoupling hV ω i j hω K hK_pos hK_lt θ hθ
  refine hTendsto.congr fun t ↦ ?_
  exact ((hθ t i).sub (hθ t j)).deriv.symm

/-- Global critical-coupling impossibility of asymptotic frequency synchronization: when
$\omega_{\min} < \omega_{\max}$ over $V$ and $0 < K < K_c(\omega_{\max}, \omega_{\min}, |V|)$,
no trajectory of the all-to-all Kuramoto model achieves $\dot{\theta}_i(t) - \dot{\theta}_j(t)
\to 0$ as $t \to \infty$ for all pairs $i, j \in V$. -/
theorem no_asymptoticFrequencySync_of_lt_criticalCoupling_sup {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (ω : V → ℝ)
    (hω : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr
        (Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hV))) ω <
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr
        (Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hV))) ω)
    (K : ℝ) (hK_pos : 0 < K)
    (hK_lt : K < criticalCoupling
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr
        (Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hV))) ω)
      (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr
        (Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hV))) ω)
      (Fintype.card V))
    (θ : ℝ → V → ℝ)
    (hθ : ∀ t u, HasDerivAt (fun s ↦ θ s u) (allToAllKuramotoRHS ω K (θ t) u) t) :
    ¬ ∀ i j : V, Filter.Tendsto
      (fun t ↦ allToAllKuramotoRHS ω K (θ t) i - allToAllKuramotoRHS ω K (θ t) j)
      Filter.atTop (nhds 0) := by
  set hne : (Finset.univ : Finset V).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hV))
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne ω
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' hne ω
  change Finset.univ.inf' hne ω < Finset.univ.sup' hne ω at hω
  change K < criticalCoupling (Finset.univ.sup' hne ω) (Finset.univ.inf' hne ω)
    (Fintype.card V) at hK_lt
  rw [hi, hj] at hω
  rw [hi, hj, criticalCoupling_def] at hK_lt
  intro hSync
  exact no_asymptoticFrequencySync_of_lt_criticalCoupling hV ω i j hω K hK_pos hK_lt θ hθ
    (hSync i j)

/-- Impossibility of frequency-locked states for $0 < K < K_c$: no configuration $\theta$
can make all oscillator velocities equal to a common synchronization frequency $c$. -/
theorem no_frequencyLocked_of_lt_criticalCoupling {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (ω : V → ℝ) (i j : V) (hω : ω j < ω i)
    (K : ℝ) (hK_pos : 0 < K)
    (hK_lt : K < (ω i - ω j) * Fintype.card V / maxPairCouplingObj (Fintype.card V)) :
    ¬ ∃ (θ : V → ℝ) (c : ℝ), ∀ u, allToAllKuramotoRHS ω K θ u = c := by
  obtain ⟨δ, hδ_pos, hδ_le⟩ :=
    sub_pos_le_allToAllKuramotoRHS_sub hV ω i j hω K hK_pos hK_lt
  rintro ⟨θ, c, hθ⟩
  have hle := hδ_le θ
  rw [hθ i, hθ j, sub_self] at hle
  linarith

/-- Impossibility of equilibria for $0 < K < K_c$: no configuration $\theta : V \to \mathbb{R}$
satisfies $\dot{\theta}_u = 0$ for all $u \in V$. -/
theorem no_equilibrium_of_lt_criticalCoupling {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (ω : V → ℝ) (i j : V) (hω : ω j < ω i)
    (K : ℝ) (hK_pos : 0 < K)
    (hK_lt : K < (ω i - ω j) * Fintype.card V / maxPairCouplingObj (Fintype.card V)) :
    ¬ ∃ θ : V → ℝ, ∀ u, allToAllKuramotoRHS ω K θ u = 0 := by
  rintro ⟨θ, hθ⟩
  exact no_frequencyLocked_of_lt_criticalCoupling hV ω i j hω K hK_pos hK_lt ⟨θ, 0, hθ⟩

/-- Global critical-coupling impossibility of equilibria: when $\omega_{\min} < \omega_{\max}$
over $V$ and $0 < K < K_c(\omega_{\max}, \omega_{\min}, |V|)$, the all-to-all Kuramoto model
admits no equilibrium $\theta : V \to \mathbb{R}$. -/
theorem no_equilibrium_of_lt_criticalCoupling_sup {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (ω : V → ℝ)
    (hω : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr
        (Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hV))) ω <
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr
        (Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hV))) ω)
    (K : ℝ) (hK_pos : 0 < K)
    (hK_lt : K < criticalCoupling
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr
        (Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hV))) ω)
      (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr
        (Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hV))) ω)
      (Fintype.card V)) :
    ¬ ∃ θ : V → ℝ, ∀ u, allToAllKuramotoRHS ω K θ u = 0 := by
  set hne : (Finset.univ : Finset V).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hV))
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne ω
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' hne ω
  change Finset.univ.inf' hne ω < Finset.univ.sup' hne ω at hω
  change K < criticalCoupling (Finset.univ.sup' hne ω) (Finset.univ.inf' hne ω)
    (Fintype.card V) at hK_lt
  rw [hi, hj] at hω
  rw [hi, hj, criticalCoupling_def] at hK_lt
  exact no_equilibrium_of_lt_criticalCoupling hV ω i j hω K hK_pos hK_lt

/-! ### Benchmark evaluations for $N = 2$ and $N = 4$ -/

/-- Exact value $c^*(2) = \frac{\sqrt{2}}{2}$ for two oscillators. -/
theorem optHalfAngleCos_two : optHalfAngleCos 2 = Real.sqrt 2 / 2 := by
  rw [optHalfAngleCos_def]
  have h32 : Real.sqrt ((((2 : ℕ) : ℝ) - 2) ^ 2 + 32) = 4 * Real.sqrt 2 := by
    have h1 : (((2 : ℕ) : ℝ) - 2) ^ 2 + 32 = 4 ^ 2 * 2 := by norm_num
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h32]
  norm_num
  ring

/-- Exact value $E_{\max}(2) = 2$ for two oscillators, matching $2(N - 1) = 2$. -/
theorem maxPairCouplingObj_two : maxPairCouplingObj 2 = 2 := by
  rw [maxPairCouplingObj_eq_alg 2 (by omega), optHalfAngleCos_two]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 - (Real.sqrt 2 / 2) ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
    calc
      1 - (Real.sqrt 2 / 2) ^ 2 = 1 - Real.sqrt 2 ^ 2 / 4 := by ring
      _ = 1 - 2 / 4 := by rw [h2]
      _ = Real.sqrt 2 ^ 2 / 4 := by rw [h2]; norm_num
      _ = (Real.sqrt 2 / 2) ^ 2 := by ring
  rw [h1, Real.sqrt_sq (by positivity)]
  calc
    (4 * (Real.sqrt 2 / 2) + 2 * (((2 : ℕ) : ℝ) - 2)) * (Real.sqrt 2 / 2) =
        Real.sqrt 2 ^ 2 := by ring
    _ = 2 := h2

/-- Exact value $c^*(4) = \frac{1}{2}$ for four oscillators. -/
theorem optHalfAngleCos_four : optHalfAngleCos 4 = 1 / 2 := by
  rw [optHalfAngleCos_def]
  have h36 : Real.sqrt ((((4 : ℕ) : ℝ) - 2) ^ 2 + 32) = 6 := by
    have h1 : (((4 : ℕ) : ℝ) - 2) ^ 2 + 32 = 6 ^ 2 := by norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
  rw [h36]
  norm_num

/-- Exact value $E_{\max}(4) = 3\sqrt{3}$ for four oscillators, strictly below $2(4 - 1) = 6$. -/
theorem maxPairCouplingObj_four : maxPairCouplingObj 4 = 3 * Real.sqrt 3 := by
  rw [maxPairCouplingObj_eq_alg 4 (by omega), optHalfAngleCos_four]
  have h3 : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
    have h1 : 1 - (1 / 2 : ℝ) ^ 2 = 3 / 2 ^ 2 := by norm_num
    rw [h1, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h3]
  ring

end Papers.arxiv_2411_17925
