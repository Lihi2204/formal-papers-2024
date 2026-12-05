module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhen Qin, Ahmed El-Gazzar,
   Danielle S. Bassett, Fabio Pasqualetti, and Marcel van Gerven, "Analytical Characterization
   of Epileptic Dynamics in a Bistable System", arXiv:2404.03409 (v1),
   https://arxiv.org/abs/2404.03409v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2404_03409.LimitCycles

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Coupled Bistable Oscillator Networks: Coupling Forms and Modal Subspace Reductions

This module formalizes the all-to-all coupled network ODE `\eqref{network}`, the quadratic
network Lyapunov derivative identity and bounds, and the exact synchronous and anti-synchronous
2D invariant subspace reductions from Section IV of Yuzhen Qin, Ahmed El-Gazzar, Danielle S.
Bassett, Fabio Pasqualetti, and Marcel van Gerven, *"Analytical Characterization of Epileptic
Dynamics in a Bistable System"* (`arXiv:2404.03409v1`):

1. **Network state space and coupled vector field `\eqref{network}`** (`NetworkState`,
   `networkVectorField`): $n$ homogeneous planar bistable oscillators coupled by an all-to-all
   additive network of coupling strength $C / n$ on
   `PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2))`, with trajectories modeled by
   `ODE.IsGlobalForwardODESol`.
2. **Coupling quadratic form and Lyapunov derivative bounds** (`networkLyapunov`,
   `inner_self_networkVectorField`, `sum_erase_inner_eq`, `inner_self_networkVectorField_le`,
   `inner_self_networkVectorField_le_sub_div`): exact identity
   $\sum_{k=1}^n \sum_{\ell \ne k} \langle z_k, z_\ell \rangle = \|\sum_k z_k\|^2 - \|z\|^2$ and
   the sharp dissipation inequality retaining the $-\frac{|C|}{n}\|z\|^2$ coupling margin.
3. **Invariant synchronous and anti-synchronous subspace reductions** (`syncState`, `syncStateCLM`,
   `isGlobalForwardODESol_syncState_bistableFlow`, `antiSyncState`, `antiSyncCLM`,
   `isGlobalForwardODESol_antiSyncState_bistableFlow`): exact reduction of `\eqref{network}` on
   the synchronous subspace to a single bistable oscillator with shifted excitability
   $\sigma + \frac{n - 1}{n} C$, and on the zero-sum pairwise anti-synchronous subspace ($n \ge 2$)
   to a single bistable oscillator with shifted excitability $\sigma - \frac{C}{n}$.

## Main declarations (in `Papers.arxiv_2404_03409`)

* `NetworkState`, `networkVectorField`
* `networkLyapunov`, `inner_self_networkVectorField`, `sum_erase_inner_eq`,
  `norm_sum_sq_le_card_mul_norm_sq`, `abs_sum_erase_inner_le`, `mul_div_sum_erase_inner_le`,
  `inner_self_networkVectorField_le`, `inner_self_networkVectorField_le_sub_div`
* `syncState`, `syncStateCLM`, `networkVectorField_syncState`,
  `isGlobalForwardODESol_syncState_bistableFlow`
* `antiSyncState`, `antiSyncCLM`, `sum_antiSyncState`, `norm_antiSyncState_sq`,
  `networkVectorField_antiSyncState`, `isGlobalForwardODESol_antiSyncState_bistableFlow`

## Source correspondence (`main.tex`, `arXiv:2404.03409v1`)

* Section IV, Equations `\eqref{network}` (7a)–(7b) (lines 332–345):
  `NetworkState`, `networkVectorField`, `networkVectorField_apply_zero`,
  `networkVectorField_apply_one`, `networkVectorField_zero`.
* Section IV, Coupling inner-product calculations in the proof of Theorem 3(i) (lines 362–379):
  `networkLyapunov`, `inner_self_networkVectorField`, `sum_erase_inner_eq`,
  `norm_sum_sq_le_card_mul_norm_sq`, `inner_self_networkVectorField_le`.

## Formalization Notes

None (Theorem 3 statement discrepancies are recorded in `NetworkOscillators.lean` and
`NetworkInstability.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2404_03409

open Filter Function Metric Real Set
open scoped NNReal Topology InnerProductSpace RealInnerProductSpace

/-! ## 1. Network State Space $\mathbb{R}^{2n}$ and Network Vector Field -/

/-- Network state space $\mathbb{R}^{2n}$ of $n$ planar neuronal oscillators
$z = (z_1, \dots, z_n)$ with $z_k = \mathrm{col}(x_k, y_k) \in \mathbb{R}^2$, equipped with the
Euclidean $L^2$ norm $\|z\|^2 = \sum_{k=1}^n \|z_k\|^2$. -/
abbrev NetworkState (n : ℕ) : Type := PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2))

/-- Squared Euclidean norm of a network state `z : NetworkState n`:
$\|z\|^2 = \sum_{k=1}^n \|z_k\|^2$. -/
theorem networkState_norm_sq {n : ℕ} (z : NetworkState n) :
    ‖z‖ ^ 2 = ∑ k : Fin n, ‖z k‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ z

/-- Real inner product on `NetworkState n`:
$\langle z, w \rangle = \sum_{k=1}^n \langle z_k, w_k \rangle$. -/
theorem networkState_inner {n : ℕ} (z w : NetworkState n) :
    ⟪z, w⟫_ℝ = ∑ k : Fin n, ⟪z k, w k⟫_ℝ :=
  PiLp.inner_apply z w

/-- Each node's squared norm is bounded by the total squared network norm: `‖z k‖ ^ 2 ≤ ‖z‖ ^ 2`.
-/
theorem norm_component_sq_le_norm_sq {n : ℕ} (z : NetworkState n) (k : Fin n) :
    ‖z k‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [networkState_norm_sq]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖z i‖) (Finset.mem_univ k)

/-- Each node's norm is bounded by the total network norm: `‖z k‖ ≤ ‖z‖`. -/
theorem norm_component_le_norm {n : ℕ} (z : NetworkState n) (k : Fin n) : ‖z k‖ ≤ ‖z‖ :=
  PiLp.norm_apply_le z k

/-- Vector field of $n$ homogeneous planar bistable oscillators coupled on a complete graph with
additive coupling strength $C / n$. -/
noncomputable def networkVectorField {n : ℕ} (ω a b σ C : ℝ) (z : NetworkState n) :
    NetworkState n :=
  (WithLp.equiv 2 _).symm fun k ↦
    bistableVectorField ω a b σ (z k) + (C / (n : ℝ)) • ∑ l ∈ Finset.univ.erase k, z l

/-- Defining equality for `networkVectorField`. -/
theorem networkVectorField_def {n : ℕ} (ω a b σ C : ℝ) (z : NetworkState n) :
    networkVectorField ω a b σ C z =
      (WithLp.equiv 2 _).symm fun k ↦
        bistableVectorField ω a b σ (z k) + (C / (n : ℝ)) • ∑ l ∈ Finset.univ.erase k, z l := rfl

@[simp, grind =]
theorem networkVectorField_apply {n : ℕ} (ω a b σ C : ℝ) (z : NetworkState n) (k : Fin n) :
    networkVectorField ω a b σ C z k =
      bistableVectorField ω a b σ (z k) + (C / (n : ℝ)) • ∑ l ∈ Finset.univ.erase k, z l := rfl

/-- First coordinate ($x_k$-component) of `networkVectorField` at node `k`. -/
theorem networkVectorField_apply_zero {n : ℕ} (ω a b σ C : ℝ) (z : NetworkState n) (k : Fin n) :
    networkVectorField ω a b σ C z k 0 =
      -ω * z k 1 +
        z k 0 * (σ + 2 * a * b * (z k 0 ^ 2 + z k 1 ^ 2) - b * (z k 0 ^ 2 + z k 1 ^ 2) ^ 2) +
        (C / (n : ℝ)) * ∑ l ∈ Finset.univ.erase k, z l 0 := by
  simp [networkVectorField_apply, PiLp.add_apply, PiLp.smul_apply]

/-- Second coordinate ($y_k$-component) of `networkVectorField` at node `k`. -/
theorem networkVectorField_apply_one {n : ℕ} (ω a b σ C : ℝ) (z : NetworkState n) (k : Fin n) :
    networkVectorField ω a b σ C z k 1 =
      ω * z k 0 +
        z k 1 * (σ + 2 * a * b * (z k 0 ^ 2 + z k 1 ^ 2) - b * (z k 0 ^ 2 + z k 1 ^ 2) ^ 2) +
        (C / (n : ℝ)) * ∑ l ∈ Finset.univ.erase k, z l 1 := by
  simp [networkVectorField_apply, PiLp.add_apply, PiLp.smul_apply]

/-- The origin `0 : NetworkState n` is an equilibrium of `networkVectorField ω a b σ C`. -/
@[simp]
theorem networkVectorField_zero {n : ℕ} (ω a b σ C : ℝ) :
    networkVectorField ω a b σ C (0 : NetworkState n) = 0 := by
  ext k i
  simp [networkVectorField_apply]

/-! ## 2. Coupling Quadratic Form and Network Lyapunov Derivative -/

/-- Quadratic network Lyapunov candidate $V(z) = \frac{1}{2} \|z\|^2$. -/
noncomputable def networkLyapunov {n : ℕ} (z : NetworkState n) : ℝ := (1 / 2) * ‖z‖ ^ 2

/-- Defining equality for `networkLyapunov`. -/
theorem networkLyapunov_def {n : ℕ} (z : NetworkState n) :
    networkLyapunov z = (1 / 2) * ‖z‖ ^ 2 := rfl

@[grind =]
theorem networkLyapunov_apply {n : ℕ} (z : NetworkState n) :
    networkLyapunov z = (1 / 2) * ‖z‖ ^ 2 := rfl

@[simp]
theorem networkLyapunov_zero (n : ℕ) : networkLyapunov (0 : NetworkState n) = 0 := by
  rw [networkLyapunov_def]
  simp

/-- Nonnegativity of `networkLyapunov z`. -/
theorem networkLyapunov_nonneg {n : ℕ} (z : NetworkState n) : 0 ≤ networkLyapunov z := by
  rw [networkLyapunov_def]
  positivity

/-- Exact inner-product identity for `networkVectorField`:
$$\langle z, \mathrm{networkVectorField}(\omega, a, b, \sigma, C, z) \rangle
  = \sum_{k=1}^n \|z_k\|^2 f(\|z_k\|^2)
    + \frac{C}{n} \sum_{k=1}^n \sum_{\ell \ne k} \langle z_k, z_\ell \rangle.$$ -/
theorem inner_self_networkVectorField {n : ℕ} (ω a b σ C : ℝ) (z : NetworkState n) :
    ⟪z, networkVectorField ω a b σ C z⟫_ℝ =
      (∑ k : Fin n, ‖z k‖ ^ 2 * radialGain a b σ (‖z k‖ ^ 2)) +
        (C / (n : ℝ)) * ∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, ⟪z k, z l⟫_ℝ := by
  rw [networkState_inner]
  have hterm : ∀ k : Fin n,
      ⟪z k, networkVectorField ω a b σ C z k⟫_ℝ =
        ‖z k‖ ^ 2 * radialGain a b σ (‖z k‖ ^ 2) +
          (C / (n : ℝ)) * ∑ l ∈ Finset.univ.erase k, ⟪z k, z l⟫_ℝ := fun k ↦ by
    rw [networkVectorField_apply, inner_add_right, inner_self_bistableVectorField,
      inner_smul_right, inner_sum]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Along any curve `z` with derivative `networkVectorField ω a b σ C (z t)` within `s` at `t`,
the squared norm `u ↦ ‖z u‖ ^ 2` has derivative
`2 * ⟪z t, networkVectorField ω a b σ C (z t)⟫_ℝ` within `s` at `t`. -/
theorem hasDerivWithinAt_norm_sq_of_network_ode {n : ℕ} {ω a b σ C : ℝ}
    {z : ℝ → NetworkState n} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z (networkVectorField ω a b σ C (z t)) s t) :
    HasDerivWithinAt (fun u ↦ ‖z u‖ ^ 2)
      (2 * ⟪z t, networkVectorField ω a b σ C (z t)⟫_ℝ) s t := by
  have hsq : HasDerivWithinAt (fun u ↦ ‖z u‖ ^ 2)
      (⟪z t, networkVectorField ω a b σ C (z t)⟫_ℝ +
        ⟪networkVectorField ω a b σ C (z t), z t⟫_ℝ) s t := by
    simpa only [real_inner_self_eq_norm_sq] using HasDerivWithinAt.inner ℝ hz hz
  refine hsq.congr_deriv ?_
  rw [real_inner_comm (networkVectorField ω a b σ C (z t)) (z t), two_mul]

/-- Along any curve `z` with derivative `networkVectorField ω a b σ C (z t)` within `s` at `t`,
`u ↦ networkLyapunov (z u)` has derivative `⟪z t, networkVectorField ω a b σ C (z t)⟫_ℝ` within
`s` at `t`. -/
theorem hasDerivWithinAt_networkLyapunov_of_network_ode {n : ℕ} {ω a b σ C : ℝ}
    {z : ℝ → NetworkState n} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z (networkVectorField ω a b σ C (z t)) s t) :
    HasDerivWithinAt (fun u ↦ networkLyapunov (z u))
      ⟪z t, networkVectorField ω a b σ C (z t)⟫_ℝ s t := by
  have heq : (fun u ↦ networkLyapunov (z u)) = fun u ↦ (1 / 2 : ℝ) * ‖z u‖ ^ 2 := by
    ext u
    exact networkLyapunov_def (z u)
  rw [heq]
  exact ((hasDerivWithinAt_norm_sq_of_network_ode hz).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)

/-- Exact identity for the off-diagonal coupling quadratic form:
$$\sum_{k=1}^n \sum_{\ell \ne k} \langle z_k, z_\ell \rangle
  = \left\|\sum_{k=1}^n z_k\right\|^2 - \|z\|^2.$$ -/
theorem sum_erase_inner_eq {n : ℕ} (z : NetworkState n) :
    (∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, ⟪z k, z l⟫_ℝ) =
      ‖∑ k : Fin n, z k‖ ^ 2 - ‖z‖ ^ 2 := by
  have htot : ‖∑ k : Fin n, z k‖ ^ 2 = ∑ k : Fin n, ∑ l : Fin n, ⟪z k, z l⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_sum]
  have hsplit : ∀ k : Fin n,
      (∑ l : Fin n, ⟪z k, z l⟫_ℝ) =
        ‖z k‖ ^ 2 + ∑ l ∈ Finset.univ.erase k, ⟪z k, z l⟫_ℝ := fun k ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun l ↦ ⟪z k, z l⟫_ℝ) (Finset.mem_univ k),
      real_inner_self_eq_norm_sq]
  rw [htot]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← networkState_norm_sq]
  ring

/-- The off-diagonal coupling quadratic form is bounded below by `-‖z‖ ^ 2`. -/
theorem neg_norm_sq_le_sum_erase_inner {n : ℕ} (z : NetworkState n) :
    -‖z‖ ^ 2 ≤ ∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, ⟪z k, z l⟫_ℝ := by
  rw [sum_erase_inner_eq]
  linarith [sq_nonneg ‖∑ k : Fin n, z k‖]

/-- Cauchy–Schwarz bound for the squared norm of the sum of oscillator states:
$$\left\|\sum_{k=1}^n z_k\right\|^2 \le n \|z\|^2.$$ -/
theorem norm_sum_sq_le_card_mul_norm_sq {n : ℕ} (z : NetworkState n) :
    ‖∑ k : Fin n, z k‖ ^ 2 ≤ (n : ℝ) * ‖z‖ ^ 2 := by
  have htot : ‖∑ k : Fin n, z k‖ ^ 2 = ∑ k : Fin n, ∑ l : Fin n, ⟪z k, z l⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_sum]
  have hpair : ∀ k l : Fin n, ⟪z k, z l⟫_ℝ ≤ (‖z k‖ ^ 2 + ‖z l‖ ^ 2) / 2 := fun k l ↦ by
    linarith [norm_sub_sq_real (z k) (z l), sq_nonneg ‖z k - z l‖]
  have hsum_le : (∑ k : Fin n, ∑ l : Fin n, ⟪z k, z l⟫_ℝ) ≤
      ∑ k : Fin n, ∑ l : Fin n, (‖z k‖ ^ 2 + ‖z l‖ ^ 2) / 2 :=
    Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hpair k l
  have hsum_eq : (∑ k : Fin n, ∑ l : Fin n, (‖z k‖ ^ 2 + ‖z l‖ ^ 2) / 2) =
      (n : ℝ) * ‖z‖ ^ 2 := by
    simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← networkState_norm_sq]
    ring
  rw [htot]
  exact hsum_le.trans_eq hsum_eq

/-- Sharp upper bound for the off-diagonal coupling quadratic form:
$$\sum_{k=1}^n \sum_{\ell \ne k} \langle z_k, z_\ell \rangle \le (n - 1) \|z\|^2.$$ -/
theorem sum_erase_inner_le_sub_one_mul_norm_sq {n : ℕ} (z : NetworkState n) :
    (∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, ⟪z k, z l⟫_ℝ) ≤ ((n : ℝ) - 1) * ‖z‖ ^ 2 := by
  rw [sum_erase_inner_eq]
  linarith [norm_sum_sq_le_card_mul_norm_sq z]

/-- Upper bound $\sum_{k=1}^n \sum_{\ell \ne k} \langle z_k, z_\ell \rangle \le n \|z\|^2$. -/
theorem sum_erase_inner_le_card_mul_norm_sq {n : ℕ} (z : NetworkState n) :
    (∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, ⟪z k, z l⟫_ℝ) ≤ (n : ℝ) * ‖z‖ ^ 2 :=
  (sum_erase_inner_le_sub_one_mul_norm_sq z).trans (by nlinarith [sq_nonneg ‖z‖])

/-- Two-sided absolute-value bound on the off-diagonal coupling quadratic form:
$$\left|\sum_{k=1}^n \sum_{\ell \ne k} \langle z_k, z_\ell \rangle\right| \le n \|z\|^2.$$ -/
theorem abs_sum_erase_inner_le {n : ℕ} (z : NetworkState n) :
    |∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, ⟪z k, z l⟫_ℝ| ≤ (n : ℝ) * ‖z‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine abs_le.mpr ⟨?_, sum_erase_inner_le_card_mul_norm_sq z⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [neg_norm_sq_le_sum_erase_inner z, sq_nonneg ‖z‖]

/-- Uniform coupling bound for arbitrary sign of $C$:
$$\frac{C}{n} \sum_{k=1}^n \sum_{\ell \ne k} \langle z_k, z_\ell \rangle \le |C| \|z\|^2.$$ -/
theorem mul_div_sum_erase_inner_le {n : ℕ} (C : ℝ) (z : NetworkState n) :
    (C / (n : ℝ)) * (∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, ⟪z k, z l⟫_ℝ) ≤
      |C| * ‖z‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mul_nonneg (abs_nonneg C) (sq_nonneg ‖z‖)]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    calc (C / (n : ℝ)) * (∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, ⟪z k, z l⟫_ℝ)
        ≤ |(C / (n : ℝ)) * (∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, ⟪z k, z l⟫_ℝ)| :=
          le_abs_self _
      _ = (|C| / (n : ℝ)) * |∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, ⟪z k, z l⟫_ℝ| := by
          rw [abs_mul, abs_div, abs_of_pos hn_pos]
      _ ≤ (|C| / (n : ℝ)) * ((n : ℝ) * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (abs_sum_erase_inner_le z)
            (div_nonneg (abs_nonneg C) hn_pos.le)
      _ = |C| * ‖z‖ ^ 2 := by field_simp [hn_pos.ne']

/-- Sharper coupling bound valid for every `1 ≤ n` and every `C : ℝ`:
$$\frac{C}{n} \sum_{k=1}^n \sum_{\ell \ne k} \langle z_k, z_\ell \rangle
  \le \frac{n - 1}{n} |C| \|z\|^2 = \left(|C| - \frac{|C|}{n}\right) \|z\|^2.$$ -/
theorem mul_div_sum_erase_inner_le_sub_one_div {n : ℕ} (hn : 1 ≤ n) (C : ℝ)
    (z : NetworkState n) :
    (C / (n : ℝ)) * (∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, ⟪z k, z l⟫_ℝ) ≤
      (((n : ℝ) - 1) / (n : ℝ)) * |C| * ‖z‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · rcases le_or_gt 0 C with hC | hC
    · rw [abs_of_nonneg hC]
      calc (C / (n : ℝ)) * (∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, ⟪z k, z l⟫_ℝ)
          ≤ (C / (n : ℝ)) * (((n : ℝ) - 1) * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_erase_inner_le_sub_one_mul_norm_sq z)
              (div_nonneg hC hn_pos.le)
        _ = (((n : ℝ) - 1) / (n : ℝ)) * C * ‖z‖ ^ 2 := by ring
    · have hC_abs : |C| = -C := abs_of_neg hC
      have hCn_le : C / (n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hC.le hn_pos.le
      have h1 : (C / (n : ℝ)) * (∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, ⟪z k, z l⟫_ℝ) ≤
          (1 / (n : ℝ)) * |C| * ‖z‖ ^ 2 := by
        calc (C / (n : ℝ)) * (∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, ⟪z k, z l⟫_ℝ)
            ≤ (C / (n : ℝ)) * (-‖z‖ ^ 2) :=
              mul_le_mul_of_nonpos_left (neg_norm_sq_le_sum_erase_inner z) hCn_le
          _ = (1 / (n : ℝ)) * |C| * ‖z‖ ^ 2 := by rw [hC_abs]; ring
      have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hfrac : 1 / (n : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hn_pos.le
      exact h1.trans (by nlinarith [mul_nonneg (abs_nonneg C) (sq_nonneg ‖z‖)])

/-- Network Lyapunov derivative upper bound:
$$\langle z, \mathrm{networkVectorField}(\omega, a, b, \sigma, C, z) \rangle
  \le \sum_{k=1}^n \|z_k\|^2 \left(f(\|z_k\|^2) + |C|\right).$$ -/
theorem inner_self_networkVectorField_le {n : ℕ} (ω a b σ C : ℝ) (z : NetworkState n) :
    ⟪z, networkVectorField ω a b σ C z⟫_ℝ ≤
      ∑ k : Fin n, ‖z k‖ ^ 2 * (radialGain a b σ (‖z k‖ ^ 2) + |C|) := by
  have h1 := inner_self_networkVectorField ω a b σ C z
  have h2 := mul_div_sum_erase_inner_le C z
  have hsum : (∑ k : Fin n, ‖z k‖ ^ 2 * (radialGain a b σ (‖z k‖ ^ 2) + |C|)) =
      (∑ k : Fin n, ‖z k‖ ^ 2 * radialGain a b σ (‖z k‖ ^ 2)) + |C| * ‖z‖ ^ 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib, mul_comm _ |C|, ← Finset.mul_sum,
      ← networkState_norm_sq]
  linarith

/-- Sharper network Lyapunov derivative upper bound retaining the $-\frac{|C|}{n} \|z\|^2$
off-diagonal coupling margin for `1 ≤ n`:
$$\langle z, \mathrm{networkVectorField}(\omega, a, b, \sigma, C, z) \rangle
  \le \sum_{k=1}^n \|z_k\|^2 \left(f(\|z_k\|^2) + |C|\right) - \frac{|C|}{n} \|z\|^2.$$ -/
theorem inner_self_networkVectorField_le_sub_div {n : ℕ} (hn : 1 ≤ n) (ω a b σ C : ℝ)
    (z : NetworkState n) :
    ⟪z, networkVectorField ω a b σ C z⟫_ℝ ≤
      (∑ k : Fin n, ‖z k‖ ^ 2 * (radialGain a b σ (‖z k‖ ^ 2) + |C|)) -
        (|C| / (n : ℝ)) * ‖z‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 := inner_self_networkVectorField ω a b σ C z
  have h2 := mul_div_sum_erase_inner_le_sub_one_div hn C z
  have hsplit : (((n : ℝ) - 1) / (n : ℝ)) * |C| * ‖z‖ ^ 2 =
      |C| * ‖z‖ ^ 2 - (|C| / (n : ℝ)) * ‖z‖ ^ 2 := by field_simp [hn_pos.ne']
  have hsum : (∑ k : Fin n, ‖z k‖ ^ 2 * (radialGain a b σ (‖z k‖ ^ 2) + |C|)) =
      (∑ k : Fin n, ‖z k‖ ^ 2 * radialGain a b σ (‖z k‖ ^ 2)) + |C| * ‖z‖ ^ 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib, mul_comm _ |C|, ← Finset.mul_sum,
      ← networkState_norm_sq]
  linarith

/-! ## 3. Synchronous and Anti-Synchronous Invariant Subspaces -/

/-- Synchronous network state placing the same planar vector `w` at every node `k : Fin n`. -/
def syncState (n : ℕ) (w : EuclideanSpace ℝ (Fin 2)) : NetworkState n :=
  (WithLp.equiv 2 _).symm (fun _ ↦ w)

/-- Defining equality for `syncState`. -/
theorem syncState_def (n : ℕ) (w : EuclideanSpace ℝ (Fin 2)) :
    syncState n w = (WithLp.equiv 2 _).symm (fun _ ↦ w) := rfl

@[simp, grind =]
theorem syncState_apply (n : ℕ) (w : EuclideanSpace ℝ (Fin 2)) (k : Fin n) :
    syncState n w k = w := rfl

@[simp]
theorem syncState_zero (n : ℕ) : syncState n 0 = 0 := by
  ext k i
  simp

/-- Addition compatibility for `syncState`. -/
theorem syncState_add (n : ℕ) (v w : EuclideanSpace ℝ (Fin 2)) :
    syncState n (v + w) = syncState n v + syncState n w := by
  ext k i
  simp

/-- Subtraction compatibility for `syncState`. -/
theorem syncState_sub (n : ℕ) (v w : EuclideanSpace ℝ (Fin 2)) :
    syncState n (v - w) = syncState n v - syncState n w := by
  ext k i
  simp

/-- Scalar multiplication compatibility for `syncState`. -/
theorem syncState_smul (n : ℕ) (c : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    syncState n (c • w) = c • syncState n w := by
  ext k i
  simp

/-- Squared norm of `syncState n w`: `‖syncState n w‖ ^ 2 = (n : ℝ) * ‖w‖ ^ 2`. -/
theorem norm_syncState_sq (n : ℕ) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖syncState n w‖ ^ 2 = (n : ℝ) * ‖w‖ ^ 2 := by
  rw [networkState_norm_sq]
  simp

/-- Norm of `syncState n w`: `‖syncState n w‖ = √(n : ℝ) * ‖w‖`. -/
theorem norm_syncState (n : ℕ) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖syncState n w‖ = √(n : ℝ) * ‖w‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (syncState n w)), norm_syncState_sq,
    Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg w)]

/-- Inner product of two synchronous states: `⟪syncState n v, syncState n w⟫_ℝ = n * ⟪v, w⟫_ℝ`. -/
theorem inner_syncState (n : ℕ) (v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪syncState n v, syncState n w⟫_ℝ = (n : ℝ) * ⟪v, w⟫_ℝ := by
  rw [networkState_inner]
  simp

/-- Synchronous embedding `w ↦ syncState n w` as a continuous linear map. -/
noncomputable def syncStateCLM (n : ℕ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] NetworkState n :=
  LinearMap.mkContinuous
    { toFun := syncState n, map_add' := syncState_add n, map_smul' := syncState_smul n }
    √(n : ℝ) (fun w ↦ by change ‖syncState n w‖ ≤ √(n : ℝ) * ‖w‖; exact (norm_syncState n w).le)

@[simp]
theorem syncStateCLM_apply (n : ℕ) (w : EuclideanSpace ℝ (Fin 2)) :
    syncStateCLM n w = syncState n w := rfl

/-- Additive shift of the excitability parameter $\sigma$ in `radialGain`. -/
theorem radialGain_add_sigma (a b σ c η : ℝ) :
    radialGain a b (σ + c) η = radialGain a b σ η + c := by
  rw [radialGain_def, radialGain_def]
  ring

/-- Additive shift of the excitability parameter $\sigma$ in `bistableVectorField`. -/
theorem bistableVectorField_add_sigma (ω a b σ c : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    bistableVectorField ω a b (σ + c) w = bistableVectorField ω a b σ w + c • w := by
  rw [bistableVectorField_eq_rot_add_radialGain, bistableVectorField_eq_rot_add_radialGain,
    radialGain_add_sigma, add_smul, add_assoc]

/-- On the synchronous subspace (`1 ≤ n`), `networkVectorField ω a b σ C` reduces to a single
planar bistable oscillator with shifted parameter $\sigma + \frac{n - 1}{n} C$. -/
theorem networkVectorField_syncState {n : ℕ} (hn : 1 ≤ n) (ω a b σ C : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    networkVectorField ω a b σ C (syncState n w) =
      syncState n (bistableVectorField ω a b (σ + (((n : ℝ) - 1) / (n : ℝ)) * C) w) := by
  refine PiLp.ext fun k ↦ ?_
  have hsum : (∑ l ∈ Finset.univ.erase k, syncState n w l) = ((n : ℝ) - 1) • w := by
    simp only [syncState_apply]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_sub hn, Nat.cast_one]
  rw [networkVectorField_apply, syncState_apply, syncState_apply, hsum, smul_smul,
    bistableVectorField_add_sigma]
  congr 2
  ring

/-- Lifting a single-oscillator ODE solution with shifted parameter $\sigma + \frac{n - 1}{n} C$
via `syncState n` yields a network ODE solution (`HasDerivAt`). -/
theorem hasDerivAt_syncState_of_bistable_ode {n : ℕ} (hn : 1 ≤ n) {ω a b σ C : ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hw : HasDerivAt w
      (bistableVectorField ω a b (σ + (((n : ℝ) - 1) / (n : ℝ)) * C) (w t)) t) :
    HasDerivAt (fun s ↦ syncState n (w s))
      (networkVectorField ω a b σ C (syncState n (w t))) t := by
  rw [networkVectorField_syncState hn]
  exact (syncStateCLM n).hasFDerivAt.comp_hasDerivAt t hw

/-- Lifting a single-oscillator ODE solution with shifted parameter $\sigma + \frac{n - 1}{n} C$
via `syncState n` yields a network ODE solution (`HasDerivWithinAt`). -/
theorem hasDerivWithinAt_syncState_of_bistable_ode {n : ℕ} (hn : 1 ≤ n) {ω a b σ C : ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (hw : HasDerivWithinAt w
      (bistableVectorField ω a b (σ + (((n : ℝ) - 1) / (n : ℝ)) * C) (w t)) s t) :
    HasDerivWithinAt (fun u ↦ syncState n (w u))
      (networkVectorField ω a b σ C (syncState n (w t))) s t := by
  rw [networkVectorField_syncState hn]
  exact (syncStateCLM n).hasFDerivAt.comp_hasDerivWithinAt t hw

/-- For `1 ≤ n`, `0 < a`, and `0 < b`, lifting `bistableFlow` with shifted parameter
$\sigma + \frac{n - 1}{n} C$ via `syncState n` yields a global forward network ODE solution on
`[0, ∞)`. -/
theorem isGlobalForwardODESol_syncState_bistableFlow {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (ω σ C : ℝ) (ha : 0 < a) (hb : 0 < b) (w₀ : EuclideanSpace ℝ (Fin 2)) :
    ODE.IsGlobalForwardODESol (networkVectorField ω a b σ C) univ (syncState n w₀)
      (fun t ↦ syncState n
        (bistableFlow ω a b (σ + (((n : ℝ) - 1) / (n : ℝ)) * C) t w₀)) :=
  ⟨by simp, fun _ _ ↦ trivial, fun _ ht ↦ hasDerivWithinAt_syncState_of_bistable_ode hn
    (hasDerivWithinAt_bistableFlow ω _ ha hb w₀ ht)⟩

/-- Pairwise anti-synchronous network state for `2 ≤ n`, placing `v` at node `0`, `-v` at node `1`,
and `0` at all other nodes. -/
def antiSyncState {n : ℕ} (hn : 2 ≤ n) (v : EuclideanSpace ℝ (Fin 2)) : NetworkState n :=
  (WithLp.equiv 2 _).symm fun k ↦
    if k = ⟨0, by omega⟩ then v else if k = ⟨1, by omega⟩ then -v else 0

/-- Defining equality for `antiSyncState`. -/
theorem antiSyncState_def {n : ℕ} (hn : 2 ≤ n) (v : EuclideanSpace ℝ (Fin 2)) :
    antiSyncState hn v =
      (WithLp.equiv 2 _).symm fun k ↦
        if k = ⟨0, by omega⟩ then v else if k = ⟨1, by omega⟩ then -v else 0 := rfl

@[grind =]
theorem antiSyncState_apply {n : ℕ} (hn : 2 ≤ n) (v : EuclideanSpace ℝ (Fin 2)) (k : Fin n) :
    antiSyncState hn v k =
      if k = ⟨0, by omega⟩ then v else if k = ⟨1, by omega⟩ then -v else 0 := rfl

@[simp]
theorem antiSyncState_apply_zero {n : ℕ} (hn : 2 ≤ n) (v : EuclideanSpace ℝ (Fin 2)) :
    antiSyncState hn v ⟨0, by omega⟩ = v := by
  simp [antiSyncState_apply]

@[simp]
theorem antiSyncState_apply_one {n : ℕ} (hn : 2 ≤ n) (v : EuclideanSpace ℝ (Fin 2)) :
    antiSyncState hn v ⟨1, by omega⟩ = -v := by
  have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h ↦ by
    have : (1 : ℕ) = 0 := congr_arg Fin.val h
    omega
  simp [antiSyncState_apply, h10]

/-- Off nodes `0` and `1`, `antiSyncState hn v k = 0`. -/
theorem antiSyncState_apply_of_ne {n : ℕ} (hn : 2 ≤ n) (v : EuclideanSpace ℝ (Fin 2))
    {k : Fin n} (hk0 : k ≠ ⟨0, by omega⟩) (hk1 : k ≠ ⟨1, by omega⟩) :
    antiSyncState hn v k = 0 := by
  simp [antiSyncState_apply, hk0, hk1]

@[simp]
theorem antiSyncState_zero {n : ℕ} (hn : 2 ≤ n) : antiSyncState hn 0 = 0 := by
  ext k i
  rw [antiSyncState_apply]
  split_ifs <;> simp

/-- Addition compatibility for `antiSyncState`. -/
theorem antiSyncState_add {n : ℕ} (hn : 2 ≤ n) (v w : EuclideanSpace ℝ (Fin 2)) :
    antiSyncState hn (v + w) = antiSyncState hn v + antiSyncState hn w := by
  ext k i
  simp only [PiLp.add_apply, antiSyncState_apply]
  split_ifs <;> simp [add_comm]

/-- Subtraction compatibility for `antiSyncState`. -/
theorem antiSyncState_sub {n : ℕ} (hn : 2 ≤ n) (v w : EuclideanSpace ℝ (Fin 2)) :
    antiSyncState hn (v - w) = antiSyncState hn v - antiSyncState hn w := by
  ext k i
  simp only [PiLp.sub_apply, antiSyncState_apply]
  split_ifs <;> simp [sub_eq_add_neg, add_comm]

/-- Scalar multiplication compatibility for `antiSyncState`. -/
theorem antiSyncState_smul {n : ℕ} (hn : 2 ≤ n) (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    antiSyncState hn (c • v) = c • antiSyncState hn v := by
  ext k i
  simp only [PiLp.smul_apply, antiSyncState_apply]
  split_ifs <;> simp

/-- The sum of all oscillator states in `antiSyncState hn v` is `0`. -/
theorem sum_antiSyncState {n : ℕ} (hn : 2 ≤ n) (v : EuclideanSpace ℝ (Fin 2)) :
    (∑ k : Fin n, antiSyncState hn v k) = 0 := by
  let k0 : Fin n := ⟨0, by omega⟩
  let k1 : Fin n := ⟨1, by omega⟩
  have hk10 : k1 ≠ k0 := fun h ↦ by have : (1 : ℕ) = 0 := congr_arg Fin.val h; omega
  rw [← Finset.add_sum_erase Finset.univ (fun k ↦ antiSyncState hn v k) (Finset.mem_univ k0),
    ← Finset.add_sum_erase (Finset.univ.erase k0) (fun k ↦ antiSyncState hn v k)
      (Finset.mem_erase.mpr ⟨hk10, Finset.mem_univ k1⟩)]
  have hrest : (∑ k ∈ (Finset.univ.erase k0).erase k1, antiSyncState hn v k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : k ≠ k1 := (Finset.mem_erase.mp hk).1
    have hk0 : k ≠ k0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    exact antiSyncState_apply_of_ne hn v hk0 hk1
  rw [antiSyncState_apply_zero, antiSyncState_apply_one, hrest, add_zero, add_neg_cancel]

/-- Squared norm of `antiSyncState hn v`: `‖antiSyncState hn v‖ ^ 2 = 2 * ‖v‖ ^ 2`. -/
theorem norm_antiSyncState_sq {n : ℕ} (hn : 2 ≤ n) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖antiSyncState hn v‖ ^ 2 = 2 * ‖v‖ ^ 2 := by
  let k0 : Fin n := ⟨0, by omega⟩
  let k1 : Fin n := ⟨1, by omega⟩
  have hk10 : k1 ≠ k0 := fun h ↦ by have : (1 : ℕ) = 0 := congr_arg Fin.val h; omega
  rw [networkState_norm_sq,
    ← Finset.add_sum_erase Finset.univ (fun k ↦ ‖antiSyncState hn v k‖ ^ 2) (Finset.mem_univ k0),
    ← Finset.add_sum_erase (Finset.univ.erase k0) (fun k ↦ ‖antiSyncState hn v k‖ ^ 2)
      (Finset.mem_erase.mpr ⟨hk10, Finset.mem_univ k1⟩)]
  have hrest : (∑ k ∈ (Finset.univ.erase k0).erase k1, ‖antiSyncState hn v k‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : k ≠ k1 := (Finset.mem_erase.mp hk).1
    have hk0 : k ≠ k0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [antiSyncState_apply_of_ne hn v hk0 hk1]
  rw [antiSyncState_apply_zero, antiSyncState_apply_one, norm_neg, hrest, add_zero, two_mul]

/-- Norm of `antiSyncState hn v`: `‖antiSyncState hn v‖ = √2 * ‖v‖`. -/
theorem norm_antiSyncState {n : ℕ} (hn : 2 ≤ n) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖antiSyncState hn v‖ = √2 * ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (antiSyncState hn v)), norm_antiSyncState_sq hn v,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg v)]

/-- Pairwise anti-synchronous embedding `v ↦ antiSyncState hn v` as a continuous linear map. -/
noncomputable def antiSyncCLM {n : ℕ} (hn : 2 ≤ n) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] NetworkState n :=
  LinearMap.mkContinuous
    { toFun := antiSyncState hn
      map_add' := antiSyncState_add hn
      map_smul' := antiSyncState_smul hn }
    √2 (fun v ↦ by change ‖antiSyncState hn v‖ ≤ √2 * ‖v‖; exact (norm_antiSyncState hn v).le)

@[simp]
theorem antiSyncCLM_apply {n : ℕ} (hn : 2 ≤ n) (v : EuclideanSpace ℝ (Fin 2)) :
    antiSyncCLM hn v = antiSyncState hn v := rfl

/-- On the anti-synchronous subspace (`2 ≤ n`), `networkVectorField ω a b σ C` reduces to a
single planar bistable oscillator with shifted parameter $\sigma - C / n$. -/
theorem networkVectorField_antiSyncState {n : ℕ} (hn : 2 ≤ n) (ω a b σ C : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    networkVectorField ω a b σ C (antiSyncState hn v) =
      antiSyncState hn (bistableVectorField ω a b (σ - C / (n : ℝ)) v) := by
  refine PiLp.ext fun k ↦ ?_
  have herase : (∑ l ∈ Finset.univ.erase k, antiSyncState hn v l) = -antiSyncState hn v k := by
    have hadd := Finset.add_sum_erase Finset.univ (fun l ↦ antiSyncState hn v l)
      (Finset.mem_univ k)
    rw [sum_antiSyncState hn v] at hadd
    exact eq_neg_of_add_eq_zero_right hadd
  rw [networkVectorField_apply, herase]
  let k0 : Fin n := ⟨0, by omega⟩
  let k1 : Fin n := ⟨1, by omega⟩
  by_cases hk0 : k = k0
  · subst hk0
    rw [antiSyncState_apply_zero, antiSyncState_apply_zero, sub_eq_add_neg,
      bistableVectorField_add_sigma, neg_smul, smul_neg]
  · by_cases hk1 : k = k1
    · subst hk1
      rw [antiSyncState_apply_one, antiSyncState_apply_one, bistableVectorField_neg, neg_neg,
        sub_eq_add_neg, bistableVectorField_add_sigma, neg_smul, neg_add, neg_neg]
    · rw [antiSyncState_apply_of_ne hn v hk0 hk1,
        antiSyncState_apply_of_ne hn _ hk0 hk1, bistableVectorField_zero, neg_zero, smul_zero,
        add_zero]

/-- Lifting a single-oscillator ODE solution with shifted parameter $\sigma - C / n$ via
`antiSyncState hn` yields a network ODE solution (`HasDerivAt`). -/
theorem hasDerivAt_antiSyncState_of_bistable_ode {n : ℕ} (hn : 2 ≤ n) {ω a b σ C : ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hw : HasDerivAt w
      (bistableVectorField ω a b (σ - C / (n : ℝ)) (w t)) t) :
    HasDerivAt (fun s ↦ antiSyncState hn (w s))
      (networkVectorField ω a b σ C (antiSyncState hn (w t))) t := by
  rw [networkVectorField_antiSyncState hn]
  exact (antiSyncCLM hn).hasFDerivAt.comp_hasDerivAt t hw

/-- Lifting a single-oscillator ODE solution with shifted parameter $\sigma - C / n$ via
`antiSyncState hn` yields a network ODE solution (`HasDerivWithinAt`). -/
theorem hasDerivWithinAt_antiSyncState_of_bistable_ode {n : ℕ} (hn : 2 ≤ n) {ω a b σ C : ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (hw : HasDerivWithinAt w
      (bistableVectorField ω a b (σ - C / (n : ℝ)) (w t)) s t) :
    HasDerivWithinAt (fun u ↦ antiSyncState hn (w u))
      (networkVectorField ω a b σ C (antiSyncState hn (w t))) s t := by
  rw [networkVectorField_antiSyncState hn]
  exact (antiSyncCLM hn).hasFDerivAt.comp_hasDerivWithinAt t hw

/-- For `2 ≤ n`, `0 < a`, and `0 < b`, lifting `bistableFlow` with shifted parameter
$\sigma - C / n$ via `antiSyncState hn` yields a global forward network ODE solution on `[0, ∞)`.
-/
theorem isGlobalForwardODESol_antiSyncState_bistableFlow {n : ℕ} (hn : 2 ≤ n) {a b : ℝ}
    (ω σ C : ℝ) (ha : 0 < a) (hb : 0 < b) (w₀ : EuclideanSpace ℝ (Fin 2)) :
    ODE.IsGlobalForwardODESol (networkVectorField ω a b σ C) univ (antiSyncState hn w₀)
      (fun t ↦ antiSyncState hn (bistableFlow ω a b (σ - C / (n : ℝ)) t w₀)) :=
  ⟨by simp, fun _ _ ↦ trivial, fun _ ht ↦ hasDerivWithinAt_antiSyncState_of_bistable_ode hn
    (hasDerivWithinAt_bistableFlow ω _ ha hb w₀ ht)⟩

end Papers.arxiv_2404_03409
