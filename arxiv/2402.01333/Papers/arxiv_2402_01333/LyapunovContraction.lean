module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Athreya, Frank den Hollander, Adrian
   Röllin, "The Moran model with random resampling rates", arXiv:2402.01333 (v1),
   https://arxiv.org/abs/2402.01333, DOI: https://doi.org/10.1214/25-aap2159. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01333.ProjectionBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

/-!
# Lyapunov Contraction and Uniform Convergence of the First Two Error Terms

This module formalizes the weighted quadratic Lyapunov family, the inverse-empirical-weight
Lyapunov function `lyapunovFun`, its exact macroscopic generator action and contraction inequality
on `inStateBox`, the Kolmogorov ODE integrating-factor bound, and quenched almost-sure
uniform-on-compacts convergence on `(0, ∞)` of the first and second `ℓ²` error terms in *The Moran
model with random resampling rates* (`arXiv:2402.01333v1`) under standard Lean axioms. By publicly
importing `ProjectionBounds`, this module also re-exports the state-box Taylor expansion,
drift-aligned projection geometry, Figure 1 witness, and third error term.

## Main declarations

* `Papers.arxiv_2402_01333.weightedLyapunov`, `Papers.arxiv_2402_01333.lyapunovFun`,
  `Papers.arxiv_2402_01333.lyapunovFun_le_one`,
  `Papers.arxiv_2402_01333.macroGenerator_weightedLyapunov`,
  `Papers.arxiv_2402_01333.macroGenerator_lyapunovFun`,
  `Papers.arxiv_2402_01333.macroGenerator_lyapunovFun_le`: weighted quadratic Lyapunov family,
  diagonal weight identity, exact generator action, and contraction inequality.
* `Papers.arxiv_2402_01333.integral_lyapunovFun_moranCoordProcess_le`,
  `Papers.arxiv_2402_01333.integral_lyapunovFun_moranCoordProcess_le_add_exp`,
  `Papers.arxiv_2402_01333.integral_norm_configCoordLp_sub_massProjLp_sq_le`,
  `Papers.arxiv_2402_01333.ae_tendstoUniformlyOn_term1_sq`,
  `Papers.arxiv_2402_01333.ae_tendstoUniformlyOn_term1`: finite-`N` Lyapunov expectation bounds
  and uniform-on-compacts convergence of the first error term.
* `Papers.arxiv_2402_01333.integral_norm_totalMass_sub_driftAligned_sq_le_lyapunov`,
  `Papers.arxiv_2402_01333.integral_norm_totalMass_sub_driftAligned_sq_le`,
  `Papers.arxiv_2402_01333.ae_tendstoUniformlyOn_term2_sq`,
  `Papers.arxiv_2402_01333.ae_tendstoUniformlyOn_term2`: finite-`N` expectation bounds and
  uniform-on-compacts convergence of the second error term.

## Source correspondence

`main.tex`, Sections 3.2 and 3.3:
* `\label{sec:L1}`, `\label{eq:nkykb}`: `weightedLyapunov`, `lyapunovFun`,
  `deriv_weightedLyapunov_coord`, `deriv2_weightedLyapunov_coord`,
  `macroGenerator_weightedLyapunov`, `sum_inv_empWeight_mul_sq_kron_sub`,
  `macroGenerator_lyapunovFun`, `macroGenerator_lyapunovFun_le`, `lyapunovFun_le_one`,
  `integral_lyapunovFun_moranCoordProcess_le`, `ae_tendstoUniformlyOn_term1_sq`,
  `ae_tendstoUniformlyOn_term1`.
* `\label{sec:L2}`, `\label{estterm2a}`:
  `integral_norm_totalMass_sub_driftAligned_sq_le_lyapunov`,
  `integral_norm_totalMass_sub_driftAligned_sq_le`, `ae_tendstoUniformlyOn_term2_sq`,
  `ae_tendstoUniformlyOn_term2`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_01333

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

/-! ### 1. Lyapunov contraction and uniform convergence of the first error term -/

section LyapunovTermOne

/-- Weighted quadratic deviation `∑_{m ∈ N_R} c_m (Δ^N_m(y))^2`. -/
def weightedLyapunov (c : ℕ → ℝ) (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) : ℝ :=
  ∑ m ∈ activeSupport r N R, c m * (coordDev r N R y m) ^ 2

/-- Definitional expansion of `weightedLyapunov`. -/
theorem weightedLyapunov_def (c : ℕ → ℝ) (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) :
    weightedLyapunov c r N R y = ∑ m ∈ activeSupport r N R, c m * (coordDev r N R y m) ^ 2 := by
  rfl

/-- Nonnegativity of `weightedLyapunov` for nonnegative active weights `c`. -/
theorem weightedLyapunov_nonneg {c r : ℕ → ℝ} {N : ℕ} {R : ℕ → ℝ}
    (hc : ∀ m ∈ activeSupport r N R, 0 ≤ c m) (y : ℕ → ℝ) :
    0 ≤ weightedLyapunov c r N R y := by
  rw [weightedLyapunov_def]; exact Finset.sum_nonneg fun m hm ↦ mul_nonneg (hc m hm) (sq_nonneg _)

private lemma coordDev_update_active {r : ℕ → ℝ} {N k : ℕ} {R : ℕ → ℝ}
    (hk : k ∈ activeSupport r N R) (y : ℕ → ℝ) (u : ℝ) (m : ℕ) :
    coordDev r N R (Function.update y k (y k + u)) m =
      coordDev r N R y m + ((if m = k then (1 : ℝ) else 0) - empWeight r N R m) * u := by
  classical
  have htot : totalMass r N R (Function.update y k (y k + u)) = totalMass r N R y + u := by
    rw [totalMass_def, totalMass_def, ← Finset.add_sum_erase _ _ hk,
      ← Finset.add_sum_erase _ _ hk, Function.update_self]
    rw [Finset.sum_congr rfl fun l hl ↦ Function.update_of_ne (Finset.mem_erase.mp hl).1 _ _]; ring
  rw [coordDev_def, coordDev_def, htot]
  by_cases hmk : m = k <;> [subst hmk; skip] <;> simp [*] <;> ring

private lemma weightedLyapunov_update_active (c r : ℕ → ℝ) {N k : ℕ} {R : ℕ → ℝ}
    (hk : k ∈ activeSupport r N R) (y : ℕ → ℝ) (u : ℝ) :
    weightedLyapunov c r N R (Function.update y k (y k + u)) =
      weightedLyapunov c r N R y +
        u * (2 * ∑ m ∈ activeSupport r N R,
          c m * ((if m = k then (1 : ℝ) else 0) - empWeight r N R m) * coordDev r N R y m) +
        u ^ 2 * ∑ m ∈ activeSupport r N R,
          c m * ((if m = k then (1 : ℝ) else 0) - empWeight r N R m) ^ 2 := by
  rw [weightedLyapunov_def, weightedLyapunov_def]
  simp_rw [coordDev_update_active hk y u]
  have hpt (m : ℕ) :
      c m * (coordDev r N R y m + ((if m = k then (1 : ℝ) else 0) - empWeight r N R m) * u) ^ 2 =
        c m * (coordDev r N R y m) ^ 2 +
          u * (2 * (c m * ((if m = k then (1 : ℝ) else 0) - empWeight r N R m) *
            coordDev r N R y m)) +
          u ^ 2 * (c m * ((if m = k then (1 : ℝ) else 0) - empWeight r N R m) ^ 2) := by ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- First coordinate partial derivative of `weightedLyapunov` along an active direction `k`. -/
theorem deriv_weightedLyapunov_coord (c r : ℕ → ℝ) {N k : ℕ} {R : ℕ → ℝ}
    (hk : k ∈ activeSupport r N R) (y : ℕ → ℝ) :
    deriv (fun u ↦ weightedLyapunov c r N R (Function.update y k (y k + u))) 0 =
      2 * ∑ m ∈ activeSupport r N R,
        c m * ((if m = k then (1 : ℝ) else 0) - empWeight r N R m) * coordDev r N R y m := by
  set A := 2 * ∑ m ∈ activeSupport r N R,
    c m * ((if m = k then (1 : ℝ) else 0) - empWeight r N R m) * coordDev r N R y m
  set B := ∑ m ∈ activeSupport r N R,
    c m * ((if m = k then (1 : ℝ) else 0) - empWeight r N R m) ^ 2
  rw [show (fun u ↦ weightedLyapunov c r N R (Function.update y k (y k + u))) =
      fun u ↦ weightedLyapunov c r N R y + u * A + u ^ 2 * B from
    funext fun u ↦ weightedLyapunov_update_active c r hk y u]
  exact ((((hasDerivAt_const (0 : ℝ) (weightedLyapunov c r N R y)).add
    ((hasDerivAt_id' (0 : ℝ)).mul_const A)).add
    (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const B)).congr_deriv (by ring)).deriv

/-- Mixed second partial derivative of `weightedLyapunov` along active directions `k` and `k'`. -/
theorem deriv2_weightedLyapunov_coord (c r : ℕ → ℝ) {N k k' : ℕ} {R : ℕ → ℝ}
    (hk : k ∈ activeSupport r N R) (hk' : k' ∈ activeSupport r N R) (y : ℕ → ℝ) :
    deriv (fun v ↦ deriv (fun u ↦ weightedLyapunov c r N R
      (Function.update (Function.update y k' (y k' + v)) k
        (Function.update y k' (y k' + v) k + u))) 0) 0 =
      2 * ∑ m ∈ activeSupport r N R,
        c m * ((if m = k then (1 : ℝ) else 0) - empWeight r N R m) *
          ((if m = k' then (1 : ℝ) else 0) - empWeight r N R m) := by
  set C₀ := 2 * ∑ m ∈ activeSupport r N R,
    c m * ((if m = k then (1 : ℝ) else 0) - empWeight r N R m) * coordDev r N R y m
  set C₁ := 2 * ∑ m ∈ activeSupport r N R,
    c m * ((if m = k then (1 : ℝ) else 0) - empWeight r N R m) *
      ((if m = k' then (1 : ℝ) else 0) - empWeight r N R m)
  have hinner (v : ℝ) :
      deriv (fun u ↦ weightedLyapunov c r N R
        (Function.update (Function.update y k' (y k' + v)) k
          (Function.update y k' (y k' + v) k + u))) 0 = C₀ + v * C₁ := by
    rw [deriv_weightedLyapunov_coord c r hk]
    simp_rw [coordDev_update_active hk' y v, mul_add, Finset.sum_add_distrib, mul_add]
    dsimp only [C₀, C₁]; congr 1; simp_rw [← mul_assoc, ← Finset.sum_mul]; ring
  simp_rw [hinner]
  exact (((hasDerivAt_const (0 : ℝ) C₀).add
    ((hasDerivAt_id' (0 : ℝ)).mul_const C₁)).congr_deriv (by ring)).deriv

/-- Exact algebraic action of `macroGenerator` on `weightedLyapunov` for `N ≥ 1`. -/
theorem macroGenerator_weightedLyapunov (c r : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) (R : ℕ → ℝ)
    (y : ℕ → ℝ) :
    macroGenerator r N R (weightedLyapunov c r N R) y =
      -2 * (N : ℝ) * (∑ k ∈ activeSupport r N R, c k * r k * (coordDev r N R y k) ^ 2) +
        2 * (N : ℝ) * (∑ k ∈ activeSupport r N R, r k * coordDev r N R y k) *
          (∑ m ∈ activeSupport r N R, c m * empWeight r N R m * coordDev r N R y m) +
        ∑ k ∈ activeSupport r N R,
          r k * (y k - 2 * y k * totalMass r N R y + empWeight r N R k * totalMass r N R y) *
            ∑ m ∈ activeSupport r N R,
              c m * ((if m = k then (1 : ℝ) else 0) - empWeight r N R m) ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [macroGenerator_def]
  have hterm (k : ℕ) (hk : k ∈ activeSupport r N R) :
      (rateUp r N R k y * (weightedLyapunov c r N R (shiftCoord N k 1 y) -
          weightedLyapunov c r N R y) +
        rateDown r N R k y * (weightedLyapunov c r N R (shiftCoord N k (-1) y) -
          weightedLyapunov c r N R y)) * (N : ℝ) ^ 2 =
        (-2 * (N : ℝ)) * (c k * r k * (coordDev r N R y k) ^ 2) +
          (2 * (N : ℝ) * (r k * coordDev r N R y k)) *
            (∑ m ∈ activeSupport r N R, c m * empWeight r N R m * coordDev r N R y m) +
          r k * (y k - 2 * y k * totalMass r N R y + empWeight r N R k * totalMass r N R y) *
            ∑ m ∈ activeSupport r N R,
              c m * ((if m = k then (1 : ℝ) else 0) - empWeight r N R m) ^ 2 := by
    have hsplit_first :
        ∑ m ∈ activeSupport r N R,
            c m * ((if m = k then (1 : ℝ) else 0) - empWeight r N R m) * coordDev r N R y m =
          c k * coordDev r N R y k -
            ∑ m ∈ activeSupport r N R, c m * empWeight r N R m * coordDev r N R y m := by
      have hpt (m : ℕ) :
          c m * ((if m = k then (1 : ℝ) else 0) - empWeight r N R m) * coordDev r N R y m =
            (if m = k then c m * coordDev r N R y m else 0) -
              c m * empWeight r N R m * coordDev r N R y m := by split_ifs <;> ring
      simp_rw [hpt, Finset.sum_sub_distrib]
      rw [Finset.sum_ite_eq' (activeSupport r N R) k (fun m ↦ c m * coordDev r N R y m),
        ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    rw [shiftCoord_def, shiftCoord_def, weightedLyapunov_update_active c r hk y (1 / (N : ℝ)),
      weightedLyapunov_update_active c r hk y ((-1 : ℝ) / (N : ℝ)), hsplit_first]
    set S₁ := ∑ m ∈ activeSupport r N R, c m * empWeight r N R m * coordDev r N R y m
    set S₂ := ∑ m ∈ activeSupport r N R,
      c m * ((if m = k then (1 : ℝ) else 0) - empWeight r N R m) ^ 2
    have hstep :
        (rateUp r N R k y *
            (weightedLyapunov c r N R y +
              1 / (N : ℝ) * (2 * (c k * coordDev r N R y k - S₁)) +
              (1 / (N : ℝ)) ^ 2 * S₂ - weightedLyapunov c r N R y) +
          rateDown r N R k y *
            (weightedLyapunov c r N R y +
              (-1 : ℝ) / (N : ℝ) * (2 * (c k * coordDev r N R y k - S₁)) +
              ((-1 : ℝ) / (N : ℝ)) ^ 2 * S₂ - weightedLyapunov c r N R y)) * (N : ℝ) ^ 2 =
        2 * (N : ℝ) * (c k * coordDev r N R y k - S₁) *
            (rateUp r N R k y - rateDown r N R k y) +
          (rateUp r N R k y + rateDown r N R k y) * S₂ := by
      field_simp [hN0]; ring
    rw [hstep, rateUp_sub_rateDown, rateUp_add_rateDown]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Inverse-empirical-weight Lyapunov function `h(y) = ∑_{m ∈ N_R} (n^N_m)⁻¹ (Δ^N_m(y))^2`. -/
def lyapunovFun (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) : ℝ :=
  weightedLyapunov (fun m ↦ (empWeight r N R m)⁻¹) r N R y

/-- Definitional expansion of `lyapunovFun`. -/
theorem lyapunovFun_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) :
    lyapunovFun r N R y = weightedLyapunov (fun m ↦ (empWeight r N R m)⁻¹) r N R y := by rfl

/-- Sum expansion of `lyapunovFun` over `activeSupport r N R`. -/
theorem lyapunovFun_eq_sum (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) :
    lyapunovFun r N R y =
      ∑ m ∈ activeSupport r N R, (empWeight r N R m)⁻¹ * (coordDev r N R y m) ^ 2 := by
  rw [lyapunovFun_def, weightedLyapunov_def]

/-- `lyapunovFun` is nonnegative everywhere. -/
theorem lyapunovFun_nonneg (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) :
    0 ≤ lyapunovFun r N R y :=
  weightedLyapunov_nonneg (fun m _ ↦ inv_nonneg.mpr (empWeight_nonneg r N R m)) y

/-- Active squared coordinate deviations are dominated by `lyapunovFun` when `r` is injective. -/
theorem sum_coordDev_sq_le_lyapunovFun {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) :
    ∑ k ∈ activeSupport r N R, (coordDev r N R y k) ^ 2 ≤ lyapunovFun r N R y := by
  rw [lyapunovFun_eq_sum]
  refine Finset.sum_le_sum fun k hk ↦ le_mul_of_one_le_left (sq_nonneg _) ?_
  exact (one_le_inv₀ (empWeight_pos_of_mem_activeSupport hr_inj hk)).mpr (empWeight_le_one r N R k)

/-- Exact `ℓ²` squared distance between `configCoordLp` and `massProjLp`. -/
theorem norm_configCoordLp_sub_massProjLp_sq {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) :
    ‖configCoordLp hr_inj N R σ - massProjLp hr_inj N R (configCoord r N R σ)‖ ^ 2 =
      ∑ k ∈ activeSupport r N R, (coordDev r N R (configCoord r N R σ) k) ^ 2 := by
  rw [lp2_norm_sq, tsum_eq_sum fun k hk ↦ by
    rw [lp.coeFn_sub, Pi.sub_apply, configCoordLp_apply, massProjLp_apply, sub_massProj_apply,
      coordDev_def, configCoord_eq_zero_of_not_mem_activeSupport hr_inj σ hk,
      empWeight_eq_zero_of_not_mem_activeSupport hr_inj hk]
    ring]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [lp.coeFn_sub, Pi.sub_apply, configCoordLp_apply, massProjLp_apply, sub_massProj_apply]

/-- `‖configCoordLp - massProjLp‖ ^ 2 ≤ lyapunovFun` for every configuration `σ`. -/
theorem norm_configCoordLp_sub_massProjLp_sq_le_lyapunovFun {r : ℕ → ℝ}
    (hr_inj : Function.Injective r) (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) :
    ‖configCoordLp hr_inj N R σ - massProjLp hr_inj N R (configCoord r N R σ)‖ ^ 2 ≤
      lyapunovFun r N R (configCoord r N R σ) := by
  rw [norm_configCoordLp_sub_massProjLp_sq]
  exact sum_coordDev_sq_le_lyapunovFun hr_inj N R (configCoord r N R σ)

/-- On `inStateBox`, `lyapunovFun r N R y ≤ 1`. -/
theorem lyapunovFun_le_one {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) {y : ℕ → ℝ}
    (hy : inStateBox r N R y) : lyapunovFun r N R y ≤ 1 := by
  rw [lyapunovFun_eq_sum]
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans_eq (sum_empWeight_activeSupport hr_inj hN hR)
  have hpos := empWeight_pos_of_mem_activeSupport hr_inj hk
  have habs := abs_coordDev_le_empWeight hr_inj hN hR hy k
  have hsq : (coordDev r N R y k) ^ 2 ≤ (empWeight r N R k) ^ 2 := by
    rw [← sq_abs (coordDev r N R y k), ← sq_abs (empWeight r N R k), abs_of_pos hpos]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  calc (empWeight r N R k)⁻¹ * (coordDev r N R y k) ^ 2
      ≤ (empWeight r N R k)⁻¹ * (empWeight r N R k) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hpos.le)
    _ = empWeight r N R k := by field_simp [hpos.ne']

/-- Active diagonal weight identity `∑_{m ∈ N_R} (n^N_m)⁻¹ (δ_{mk} - n^N_m)^2 = (1 - n^N_k)/n^N_k`.
-/
theorem sum_inv_empWeight_mul_sq_kron_sub {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r)
    {k : ℕ} (hk : k ∈ activeSupport r N R) :
    ∑ m ∈ activeSupport r N R,
        (empWeight r N R m)⁻¹ * ((if m = k then (1 : ℝ) else 0) - empWeight r N R m) ^ 2 =
      (1 - empWeight r N R k) / empWeight r N R k := by
  classical
  have hnk_pos := empWeight_pos_of_mem_activeSupport hr_inj hk
  rw [← Finset.add_sum_erase _ _ hk, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have herase : ∑ m ∈ (activeSupport r N R).erase k,
        (empWeight r N R m)⁻¹ * ((if m = k then (1 : ℝ) else 0) - empWeight r N R m) ^ 2 =
      ∑ m ∈ (activeSupport r N R).erase k, empWeight r N R m :=
    Finset.sum_congr rfl fun m hm ↦ by
      have hnm_pos := empWeight_pos_of_mem_activeSupport hr_inj (Finset.mem_erase.mp hm).2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hm).1]
      field_simp [hnm_pos.ne']; ring
  have htot := sum_empWeight_activeSupport hr_inj hN hR
  rw [← Finset.add_sum_erase _ _ hk] at htot
  rw [herase, show ∑ m ∈ (activeSupport r N R).erase k, empWeight r N R m =
      1 - empWeight r N R k by linarith]
  field_simp [hnk_pos.ne']; ring

/-- Exact algebraic generator identity for `lyapunovFun`. -/
theorem macroGenerator_lyapunovFun {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) (y : ℕ → ℝ) :
    macroGenerator r N R (lyapunovFun r N R) y =
      -2 * (N : ℝ) * ∑ k ∈ activeSupport r N R,
          (r k / empWeight r N R k) * (coordDev r N R y k) ^ 2 +
        ∑ k ∈ activeSupport r N R,
          (r k / empWeight r N R k) *
            (y k * (1 - totalMass r N R y) +
              (empWeight r N R k - y k) * totalMass r N R y) *
            (1 - empWeight r N R k) := by
  rw [show lyapunovFun r N R = weightedLyapunov (fun m ↦ (empWeight r N R m)⁻¹) r N R from
    funext (lyapunovFun_def r N R), macroGenerator_weightedLyapunov _ r hN R y]
  have hvanish : ∑ m ∈ activeSupport r N R,
      (empWeight r N R m)⁻¹ * empWeight r N R m * coordDev r N R y m = 0 := by
    rw [Finset.sum_congr rfl fun m hm ↦ by
      rw [inv_mul_cancel₀ (empWeight_pos_of_mem_activeSupport hr_inj hm).ne', one_mul]]
    exact sum_coordDev_activeSupport hr_inj hN hR y
  rw [hvanish, mul_zero, add_zero]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  · exact Finset.sum_congr rfl fun k hk ↦ by
      rw [sum_inv_empWeight_mul_sq_kron_sub hr_inj hN hR hk]; ring

/-- Contraction inequality for `macroGenerator` on `lyapunovFun` over `inStateBox`. -/
theorem macroGenerator_lyapunovFun_le {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) {y : ℕ → ℝ} (hy : inStateBox r N R y) :
    macroGenerator r N R (lyapunovFun r N R) y ≤
      -2 * (N : ℝ) * minRate r N R * lyapunovFun r N R y + 2 * sumRate r N R := by
  rw [macroGenerator_lyapunovFun hr_inj hN hR y]
  have hle_sum : minRate r N R * lyapunovFun r N R y ≤
      ∑ k ∈ activeSupport r N R, (r k / empWeight r N R k) * (coordDev r N R y k) ^ 2 := by
    rw [lyapunovFun_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_right (minRate_le hk)
      (mul_nonneg (inv_nonneg.mpr (empWeight_nonneg r N R k)) (sq_nonneg _))
  have hfirst : -2 * (N : ℝ) * ∑ k ∈ activeSupport r N R,
        (r k / empWeight r N R k) * (coordDev r N R y k) ^ 2 ≤
      -2 * (N : ℝ) * minRate r N R * lyapunovFun r N R y := by
    have hN_nn : (0 : ℝ) ≤ 2 * (N : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_left hle_sum hN_nn]
  have hsecond : ∑ k ∈ activeSupport r N R,
        (r k / empWeight r N R k) *
          (y k * (1 - totalMass r N R y) + (empWeight r N R k - y k) * totalMass r N R y) *
          (1 - empWeight r N R k) ≤
      2 * sumRate r N R := by
    rw [sumRate_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hnk_pos := empWeight_pos_of_mem_activeSupport hr_inj hk
    have hyk := inStateBox_iff.mp hy k
    have hs := totalMass_mem_Icc_of_inStateBox hr_inj hN hR hy
    have hmid_le : y k * (1 - totalMass r N R y) +
        (empWeight r N R k - y k) * totalMass r N R y ≤ 2 * empWeight r N R k := by
      have h1 : y k * (1 - totalMass r N R y) ≤ empWeight r N R k := by
        nlinarith [hyk.1, hyk.2, hs.1, hs.2]
      have h2 : (empWeight r N R k - y k) * totalMass r N R y ≤ empWeight r N R k := by
        nlinarith [hyk.1, hyk.2, hs.1, hs.2]
      linarith
    have h1mn : 0 ≤ 1 - empWeight r N R k ∧ 1 - empWeight r N R k ≤ 1 :=
      ⟨sub_nonneg.mpr (empWeight_le_one r N R k), sub_le_self 1 hnk_pos.le⟩
    calc (r k / empWeight r N R k) *
          (y k * (1 - totalMass r N R y) + (empWeight r N R k - y k) * totalMass r N R y) *
          (1 - empWeight r N R k)
        ≤ (r k / empWeight r N R k) * (2 * empWeight r N R k) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmid_le (div_nonneg (hr_pos k).le hnk_pos.le))
            h1mn.2 h1mn.1 (mul_nonneg (div_nonneg (hr_pos k).le hnk_pos.le) (by positivity))
      _ = 2 * r k := by field_simp [hnk_pos.ne']
  linarith

private lemma integral_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : Ω → ℝ} (hφ : Integrable φ P)
    (hφ2 : Integrable (fun ω ↦ (φ ω) ^ 2) P) :
    ∫ ω, φ ω ∂P ≤ Real.sqrt (∫ ω, (φ ω) ^ 2 ∂P) := by
  apply Real.le_sqrt_of_sq_le
  set m : ℝ := ∫ ω, φ ω ∂P
  have hnn : 0 ≤ ∫ ω, (φ ω - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (φ ω - m) ^ 2) = fun ω ↦ ((φ ω) ^ 2 - 2 * m * φ ω) + m ^ 2 :=
    funext fun _ ↦ by ring
  have hd : Integrable (fun ω ↦ (φ ω) ^ 2 - 2 * m * φ ω) P := hφ2.sub (hφ.const_mul (2 * m))
  have hc : ∫ _ : Ω, m ^ 2 ∂P = m ^ 2 := by simp
  rw [hexp, integral_add hd (integrable_const (m ^ 2)),
    integral_sub hφ2 (hφ.const_mul (2 * m)), integral_const_mul, hc] at hnn
  change m ^ 2 ≤ ∫ ω, (φ ω) ^ 2 ∂P; nlinarith

private lemma exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ x⁻¹ := by
  rw [Real.exp_neg]; exact inv_anti₀ hx (by linarith [Real.add_one_le_exp x])

private lemma tendstoUniformlyOn_moran_of_sq {R : ℕ → ℝ} (hR_nn : ∀ i, 0 ≤ R i)
    (μ₀ : ∀ N, Measure (MoranConfig N)) [∀ N, IsProbabilityMeasure (μ₀ N)]
    (φ : ∀ N, ℝ≥0 → MoranConfig N → ℝ) (hφ_nn : ∀ N t σ, 0 ≤ φ N t σ) {K : Set ℝ≥0}
    (hsq : TendstoUniformlyOn
      (fun N t ↦ ∫ ω, (φ N t (moranPath N t ω)) ^ 2 ∂(moranLaw N R (μ₀ N)))
      (fun _ ↦ 0) atTop K) :
    TendstoUniformlyOn
      (fun N t ↦ ∫ ω, φ N t (moranPath N t ω) ∂(moranLaw N R (μ₀ N)))
      (fun _ ↦ 0) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at hsq ⊢
  intro ε hε
  filter_upwards [hsq (ε ^ 2) (sq_pos_of_pos hε)] with N hlt t htK
  have hRN : ∀ i < N, 0 ≤ R i := fun i _ ↦ hR_nn i
  have _ : IsProbabilityMeasure (moranLaw N R (μ₀ N)) := isProbabilityMeasure_moranLaw hRN (μ₀ N)
  have h1 := integral_le_sqrt_integral_sq (integrable_comp_moranPath hRN (μ₀ N) (φ N t) t)
    (integrable_comp_moranPath hRN (μ₀ N) (fun σ ↦ (φ N t σ) ^ 2) t)
  have h2 := hlt t htK
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h2
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (integral_nonneg fun _ ↦ hφ_nn N t _)]
  exact lt_of_le_of_lt h1 ((Real.sqrt_lt_sqrt (integral_nonneg fun _ ↦ sq_nonneg _) h2).trans_eq
    (Real.sqrt_sq hε.le))

/-- Finite-`N` Lyapunov expectation bound solved from the forward Kolmogorov differential
inequality via an exponential integrating factor. -/
theorem integral_lyapunovFun_moranCoordProcess_le {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (μ₀ : Measure (MoranConfig N)) [IsProbabilityMeasure μ₀]
    (t : ℝ≥0) :
    ∫ ω, lyapunovFun r N R (moranCoordProcess r N R t ω) ∂(moranLaw N R μ₀) ≤
      sumRate r N R / ((N : ℝ) * minRate r N R) +
        ((∫ ω, lyapunovFun r N R (moranCoordProcess r N R 0 ω) ∂(moranLaw N R μ₀)) -
          sumRate r N R / ((N : ℝ) * minRate r N R)) *
          Real.exp (-2 * (N : ℝ) * minRate r N R * (t : ℝ)) := by
  have hR_nn : ∀ i < N, 0 ≤ R i := fun i hi ↦ let ⟨k, hk⟩ := hR i hi; hk ▸ (hr_pos k).le
  set Q := moranGenerator N R
  have hQ : Q.IsMarkovGenerator := isMarkovGenerator_moranGenerator hR_nn
  set P := uniformizedCTMCLaw Q hQ μ₀
  have hlaw : moranLaw N R μ₀ = P := moranLaw_of_nonneg hR_nn μ₀
  set H : MoranConfig N → ℝ := fun σ ↦ lyapunovFun r N R (configCoord r N R σ)
  set g : ℝ → ℝ := fun u ↦ ∫ ω, H (uniformizedCTMC u.toNNReal ω) ∂P
  set α : ℝ := 2 * (N : ℝ) * minRate r N R
  set c : ℝ := sumRate r N R / ((N : ℝ) * minRate r N R)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hm_pos : 0 < minRate r N R := minRate_pos hr_pos hN hR
  have hαc : α * c = 2 * sumRate r N R := by simp only [α, c]; field_simp [hNpos.ne', hm_pos.ne']
  have hgt : ∫ ω, lyapunovFun r N R (moranCoordProcess r N R t ω) ∂(moranLaw N R μ₀) = g (t : ℝ) :=
    by simp only [hlaw, g, H, moranCoordProcess_def, moranPath_def, Real.toNNReal_coe]
  have hg0 : ∫ ω, lyapunovFun r N R (moranCoordProcess r N R 0 ω) ∂(moranLaw N R μ₀) = g 0 := by
    simp only [hlaw, g, H, moranCoordProcess_def, moranPath_def, Real.toNNReal_zero]
  rw [hgt, hg0]
  rcases eq_or_lt_of_le (NNReal.coe_nonneg t) with ht0 | ht_pos
  · rw [← ht0]; simp
  · set F : ℝ → ℝ := fun u ↦ Real.exp (α * u) * (g u - c)
    have hF_cont : ContinuousOn F (Icc 0 (t : ℝ)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (((continuousOn_integral_uniformizedCTMC Q hQ μ₀ H).mono Icc_subset_Ici_self).sub
          continuousOn_const)
    have hF_deriv_le (u : ℝ) (hu : u ∈ Ioo 0 (t : ℝ)) :
        HasDerivAt (-F)
          (-(Real.exp (α * u) *
            ((∫ ω, (Q.mulVec H) (uniformizedCTMC u.toNNReal ω) ∂P) + α * g u - α * c))) u ∧
        0 ≤ -(Real.exp (α * u) *
            ((∫ ω, (Q.mulVec H) (uniformizedCTMC u.toNNReal ω) ∂P) + α * g u - α * c)) := by
      have hgd := hasDerivAt_integral_uniformizedCTMC Q hQ μ₀ H hu.1
      have hexpd : HasDerivAt (fun x ↦ Real.exp (α * x)) (Real.exp (α * u) * α) u :=
        (((hasDerivAt_id' u).const_mul α).exp).congr_deriv (by ring)
      have hFd : HasDerivAt F
          (Real.exp (α * u) *
            ((∫ ω, (Q.mulVec H) (uniformizedCTMC u.toNNReal ω) ∂P) + α * g u - α * c)) u :=
        (hexpd.mul (hgd.sub_const c)).congr_deriv (by dsimp only [g, P]; ring)
      refine ⟨hFd.neg, neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_)⟩
      have hpt_le (σ : MoranConfig N) : (Q.mulVec H) σ ≤ -α * H σ + 2 * sumRate r N R := by
        rw [moranGenerator_mulVec_comp_configCoord hr_inj hN hR (lyapunovFun r N R) σ]
        have hle := macroGenerator_lyapunovFun_le hr_pos hr_inj hN hR
          (inStateBox_configCoord r N R σ)
        dsimp only [α, H]; linarith
      have hint_QH : Integrable (fun ω ↦ (Q.mulVec H) (uniformizedCTMC u.toNNReal ω)) P := by
        simpa only [← hlaw, moranPath_def] using
          integrable_comp_moranPath hR_nn μ₀ (Q.mulVec H) u.toNNReal
      have hint_H : Integrable (fun ω ↦ H (uniformizedCTMC u.toNNReal ω)) P := by
        simpa only [← hlaw, moranPath_def] using
          integrable_comp_moranPath hR_nn μ₀ H u.toNNReal
      have hint_rhs : Integrable (fun ω ↦ -α * H (uniformizedCTMC u.toNNReal ω)) P :=
        hint_H.const_mul (-α)
      have hint_ineq : ∫ ω, (Q.mulVec H) (uniformizedCTMC u.toNNReal ω) ∂P ≤
          -α * g u + 2 * sumRate r N R := by
        refine (integral_mono hint_QH (hint_rhs.add (integrable_const (2 * sumRate r N R)))
          fun _ ↦ hpt_le _).trans_eq ?_
        change ∫ ω, -α * H (uniformizedCTMC u.toNNReal ω) + 2 * sumRate r N R ∂P =
          -α * g u + 2 * sumRate r N R
        rw [integral_add hint_rhs (integrable_const _), integral_const_mul]
        simp [P, g]
      linarith [hαc]
    have hmono : MonotoneOn (-F) (Icc 0 (t : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (t : ℝ)) hF_cont.neg
        (fun u hu ↦ by
          rw [interior_Icc] at hu
          exact (hF_deriv_le u hu).1.differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          rw [interior_Icc] at hu
          rw [(hF_deriv_le u hu).1.deriv]; exact (hF_deriv_le u hu).2)
    have hF_le : F (t : ℝ) ≤ g 0 - c := by
      have hle := hmono ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
      simp only [Pi.neg_apply, F, mul_zero, Real.exp_zero, one_mul] at hle
      linarith
    have hmul := mul_le_mul_of_nonneg_left hF_le (Real.exp_pos (-α * (t : ℝ))).le
    have hexp_mul : Real.exp (-α * (t : ℝ)) * F (t : ℝ) = g (t : ℝ) - c := by
      simp only [F, ← mul_assoc, ← Real.exp_add, show -α * (t : ℝ) + α * (t : ℝ) = 0 by ring,
        Real.exp_zero, one_mul]
    rw [hexp_mul] at hmul
    rw [show -2 * (N : ℝ) * minRate r N R * (t : ℝ) = -α * (t : ℝ) by simp only [α]; ring]
    linarith

/-- Simplified finite-`N` Lyapunov expectation bound using `g(0) ≤ 1`. -/
theorem integral_lyapunovFun_moranCoordProcess_le_add_exp {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (μ₀ : Measure (MoranConfig N)) [IsProbabilityMeasure μ₀]
    (t : ℝ≥0) :
    ∫ ω, lyapunovFun r N R (moranCoordProcess r N R t ω) ∂(moranLaw N R μ₀) ≤
      sumRate r N R / ((N : ℝ) * minRate r N R) +
        Real.exp (-2 * (N : ℝ) * minRate r N R * (t : ℝ)) := by
  have hR_nn : ∀ i < N, 0 ≤ R i := fun i hi ↦ let ⟨k, hk⟩ := hR i hi; hk ▸ (hr_pos k).le
  have _ : IsProbabilityMeasure (moranLaw N R μ₀) := isProbabilityMeasure_moranLaw hR_nn μ₀
  have hg0_le : ∫ ω, lyapunovFun r N R (moranCoordProcess r N R 0 ω) ∂(moranLaw N R μ₀) ≤ 1 := by
    have hint : Integrable (fun ω ↦ lyapunovFun r N R (moranCoordProcess r N R 0 ω))
        (moranLaw N R μ₀) := by
      simpa only [moranCoordProcess_def] using
        integrable_comp_moranPath hR_nn μ₀ (fun σ ↦ lyapunovFun r N R (configCoord r N R σ)) 0
    refine (integral_mono hint (integrable_const 1) fun ω ↦
      lyapunovFun_le_one hr_inj hN hR (inStateBox_moranCoordProcess r N R 0 ω)).trans_eq (by simp)
  have hquot_nn : 0 ≤ sumRate r N R / ((N : ℝ) * minRate r N R) :=
    div_nonneg (sumRate_nonneg (fun k ↦ (hr_pos k).le) N R)
      (mul_nonneg (Nat.cast_nonneg N) (minRate_pos hr_pos hN hR).le)
  refine (integral_lyapunovFun_moranCoordProcess_le hr_pos hr_inj hN hR μ₀ t).trans ?_
  linarith [mul_le_of_le_one_left (Real.exp_pos (-2 * (N : ℝ) * minRate r N R * (t : ℝ))).le
    (show (∫ ω, lyapunovFun r N R (moranCoordProcess r N R 0 ω) ∂(moranLaw N R μ₀)) -
      sumRate r N R / ((N : ℝ) * minRate r N R) ≤ 1 by linarith)]

/-- Finite-`N` squared `ℓ²` deviation bound between `configCoordLp` and `totalMassProcess • n^N`. -/
theorem integral_norm_configCoordLp_sub_massProjLp_sq_le {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (μ₀ : Measure (MoranConfig N)) [IsProbabilityMeasure μ₀]
    (t : ℝ≥0) :
    ∫ ω, ‖configCoordLp hr_inj N R (moranPath N t ω) -
        totalMassProcess r N R t ω • empWeightLp hr_inj N R‖ ^ 2 ∂(moranLaw N R μ₀) ≤
      sumRate r N R / ((N : ℝ) * minRate r N R) +
        ((∫ ω, lyapunovFun r N R (moranCoordProcess r N R 0 ω) ∂(moranLaw N R μ₀)) -
          sumRate r N R / ((N : ℝ) * minRate r N R)) *
          Real.exp (-2 * (N : ℝ) * minRate r N R * (t : ℝ)) := by
  have hR_nn : ∀ i < N, 0 ≤ R i := fun i hi ↦ let ⟨k, hk⟩ := hR i hi; hk ▸ (hr_pos k).le
  have hint1 : Integrable (fun ω ↦ ‖configCoordLp hr_inj N R (moranPath N t ω) -
      totalMassProcess r N R t ω • empWeightLp hr_inj N R‖ ^ 2) (moranLaw N R μ₀) := by
    simpa only [totalMassProcess_def, moranCoordProcess_def, ← massProjLp_def] using
      integrable_comp_moranPath hR_nn μ₀
        (fun σ ↦ ‖configCoordLp hr_inj N R σ - massProjLp hr_inj N R (configCoord r N R σ)‖ ^ 2) t
  have hint2 : Integrable (fun ω ↦ lyapunovFun r N R (moranCoordProcess r N R t ω))
      (moranLaw N R μ₀) := by
    simpa only [moranCoordProcess_def] using
      integrable_comp_moranPath hR_nn μ₀ (fun σ ↦ lyapunovFun r N R (configCoord r N R σ)) t
  refine (integral_mono hint1 hint2 fun ω ↦ ?_).trans
    (integral_lyapunovFun_moranCoordProcess_le hr_pos hr_inj hN hR μ₀ t)
  simpa only [totalMassProcess_def, moranCoordProcess_def, ← massProjLp_def] using
    norm_configCoordLp_sub_massProjLp_sq_le_lyapunovFun hr_inj N R (moranPath N t ω)

/-- Under `AssumptionOne μ r`, almost surely the squared `ℓ²` expectation of the first error term
converges to `0` uniformly on every compact `K ⊆ (0, ∞)`. -/
theorem ae_tendstoUniformlyOn_term1_sq {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r,
      ∀ (μ₀ : ∀ N, Measure (MoranConfig N)) [∀ N, IsProbabilityMeasure (μ₀ N)]
        {K : Set ℝ≥0}, IsCompact K → K ⊆ Set.Ioi (0 : ℝ≥0) →
        TendstoUniformlyOn
          (fun N t ↦ ∫ ω, ‖configCoordLp h.injective N R (moranPath N t ω) -
            totalMassProcess r N R t ω • empWeightLp h.injective N R‖ ^ 2 ∂(moranLaw N R (μ₀ N)))
          (fun _ ↦ 0) atTop K := by
  have hr_pos := h.pos
  have hr_inj := h.injective
  filter_upwards [ae_mem_range_disorderLaw μ r, ae_tendsto_sumRate_div_mul_minRate h,
    ae_tendsto_atTop_mul_minRate h] with R hR_range hsum_div hmin_atTop
  intro μ₀ _ K hK hK_pos
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · rw [Metric.tendstoUniformlyOn_iff]; simp
  · obtain ⟨t₀, ht₀_mem, ht₀_le⟩ := hK.exists_isLeast hK_ne
    have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := NNReal.coe_pos.mpr (hK_pos ht₀_mem)
    set B : ℕ → ℝ := fun N ↦
      sumRate r N R / ((N : ℝ) * minRate r N R) +
        (2 * ((N : ℝ) * minRate r N R) * (t₀ : ℝ))⁻¹
    have hB_tend : Tendsto B atTop (𝓝 0) := by
      have hlin : Tendsto (fun N : ℕ ↦ (2 * (t₀ : ℝ)) * ((N : ℝ) * minRate r N R))
          atTop atTop := Filter.Tendsto.const_mul_atTop (by positivity) hmin_atTop
      have hexp_part : Tendsto (fun N : ℕ ↦ (2 * ((N : ℝ) * minRate r N R) * (t₀ : ℝ))⁻¹)
          atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp hlin).congr fun N ↦ by dsimp only [Function.comp_apply]; ring
      simpa only [add_zero] using hsum_div.add hexp_part
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop 1, hB_tend.eventually (gt_mem_nhds hε)] with N hN hBN t htK
    have hR_N : ∀ i < N, R i ∈ Set.range r := fun i _ ↦ hR_range i
    have hR_nn : ∀ i < N, 0 ≤ R i := fun i _ ↦ let ⟨k, hk⟩ := hR_range i; hk ▸ (hr_pos k).le
    have hint_nn : 0 ≤ ∫ ω, ‖configCoordLp hr_inj N R (moranPath N t ω) -
        totalMassProcess r N R t ω • empWeightLp hr_inj N R‖ ^ 2 ∂(moranLaw N R (μ₀ N)) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have ht_ge : (t₀ : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr (ht₀_le htK)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hm_pos : 0 < minRate r N R := minRate_pos hr_pos hN hR_N
    have hexp_le : Real.exp (-2 * (N : ℝ) * minRate r N R * (t : ℝ)) ≤
        (2 * ((N : ℝ) * minRate r N R) * (t₀ : ℝ))⁻¹ :=
      (Real.exp_le_exp.mpr (by nlinarith [mul_pos hN_pos hm_pos])).trans
        (exp_neg_le_inv (by positivity))
    have hint1 : Integrable (fun ω ↦ ‖configCoordLp hr_inj N R (moranPath N t ω) -
        totalMassProcess r N R t ω • empWeightLp hr_inj N R‖ ^ 2) (moranLaw N R (μ₀ N)) := by
      simpa only [totalMassProcess_def, moranCoordProcess_def, ← massProjLp_def] using
        integrable_comp_moranPath hR_nn (μ₀ N)
          (fun σ ↦ ‖configCoordLp hr_inj N R σ -
            massProjLp hr_inj N R (configCoord r N R σ)‖ ^ 2) t
    have hint2 : Integrable (fun ω ↦ lyapunovFun r N R (moranCoordProcess r N R t ω))
        (moranLaw N R (μ₀ N)) := by
      simpa only [moranCoordProcess_def] using
        integrable_comp_moranPath hR_nn (μ₀ N)
          (fun σ ↦ lyapunovFun r N R (configCoord r N R σ)) t
    have hval_le : ∫ ω, ‖configCoordLp hr_inj N R (moranPath N t ω) -
          totalMassProcess r N R t ω • empWeightLp hr_inj N R‖ ^ 2 ∂(moranLaw N R (μ₀ N)) ≤
        B N := by
      refine (integral_mono hint1 hint2 fun ω ↦ ?_).trans
        ((integral_lyapunovFun_moranCoordProcess_le_add_exp hr_pos hr_inj hN hR_N (μ₀ N) t).trans
          (add_le_add le_rfl hexp_le))
      simpa only [totalMassProcess_def, moranCoordProcess_def, ← massProjLp_def] using
        norm_configCoordLp_sub_massProjLp_sq_le_lyapunovFun hr_inj N R (moranPath N t ω)
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hint_nn]
    exact lt_of_le_of_lt hval_le hBN

/-- **First term of the four-term decomposition**: under `AssumptionOne μ r`, almost surely the
expected `ℓ²` distance between `Y^N(t)` and `S^N(t) n^N` tends to `0` uniformly on every compact
subset of `(0, ∞)`. -/
theorem ae_tendstoUniformlyOn_term1 {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r,
      ∀ (μ₀ : ∀ N, Measure (MoranConfig N)) [∀ N, IsProbabilityMeasure (μ₀ N)]
        {K : Set ℝ≥0}, IsCompact K → K ⊆ Set.Ioi (0 : ℝ≥0) →
        TendstoUniformlyOn
          (fun N t ↦ ∫ ω, ‖configCoordLp h.injective N R (moranPath N t ω) -
            totalMassProcess r N R t ω • empWeightLp h.injective N R‖ ∂(moranLaw N R (μ₀ N)))
          (fun _ ↦ 0) atTop K := by
  filter_upwards [ae_mem_range_disorderLaw μ r, ae_tendstoUniformlyOn_term1_sq h] with R hR_range
    hsq μ₀ _ K hK hK_pos
  have hR_nn : ∀ i, 0 ≤ R i := fun i ↦ let ⟨k, hk⟩ := hR_range i; hk ▸ (h.pos k).le
  simpa only [totalMassProcess_def, moranCoordProcess_def, ← massProjLp_def] using
    tendstoUniformlyOn_moran_of_sq hR_nn μ₀
      (fun N _ σ ↦ ‖configCoordLp h.injective N R σ -
        massProjLp h.injective N R (configCoord r N R σ)‖)
      (fun _ _ _ ↦ norm_nonneg _) (by
        simpa only [totalMassProcess_def, moranCoordProcess_def, ← massProjLp_def] using
          hsq μ₀ hK hK_pos)

end LyapunovTermOne

/-! ### 2. Lyapunov expectation bounds and uniform convergence of the second error term -/

section LyapunovTermTwo

private lemma norm_massProjLp_sub_driftProjLp_sq_le {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (σ : MoranConfig N) :
    ‖massProjLp hr_inj N R (configCoord r N R σ) -
        driftProjLp hr_inj N R (configCoord r N R σ)‖ ^ 2 ≤
      ((empDiffusionConst r N R) ^ 2 * sumInvSqRate r N R) *
        lyapunovFun r N R (configCoord r N R σ) := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (norm_massProjLp_sub_driftProjLp_le hr_pos hr_inj hN hR (configCoord r N R σ)) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (sumInvSqRate_nonneg r N R),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_left
    (sum_coordDev_sq_le_lyapunovFun hr_inj N R (configCoord r N R σ))
    (mul_nonneg (sq_nonneg _) (sumInvSqRate_nonneg r N R)))

/-- Expectation bound for the squared second error term in terms of the initial Lyapunov
expectation. -/
theorem integral_norm_totalMass_sub_driftAligned_sq_le_lyapunov {r : ℕ → ℝ}
    (hr_pos : ∀ k, 0 < r k) (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (μ₀ : Measure (MoranConfig N)) [IsProbabilityMeasure μ₀]
    (t : ℝ≥0) :
    ∫ ω, ‖totalMassProcess r N R t ω • empWeightLp hr_inj N R -
        driftAlignedProcess r N R t ω • empWeightLp hr_inj N R‖ ^ 2 ∂(moranLaw N R μ₀) ≤
      (empDiffusionConst r N R) ^ 2 * sumInvSqRate r N R *
        (sumRate r N R / ((N : ℝ) * minRate r N R) +
          ((∫ ω, lyapunovFun r N R (moranCoordProcess r N R 0 ω) ∂(moranLaw N R μ₀)) -
            sumRate r N R / ((N : ℝ) * minRate r N R)) *
            Real.exp (-2 * (N : ℝ) * minRate r N R * (t : ℝ))) := by
  have hR_nn : ∀ i < N, 0 ≤ R i := fun i hi ↦ let ⟨k, hk⟩ := hR i hi; hk ▸ (hr_pos k).le
  set C : ℝ := (empDiffusionConst r N R) ^ 2 * sumInvSqRate r N R
  have hC_nn : 0 ≤ C := mul_nonneg (sq_nonneg _) (sumInvSqRate_nonneg r N R)
  have hint_lhs : Integrable (fun ω ↦ ‖totalMassProcess r N R t ω • empWeightLp hr_inj N R -
      driftAlignedProcess r N R t ω • empWeightLp hr_inj N R‖ ^ 2) (moranLaw N R μ₀) := by
    simpa only [totalMassProcess_def, driftAlignedProcess_def, moranCoordProcess_def,
      ← massProjLp_def, ← driftProjLp_def] using
      integrable_comp_moranPath hR_nn μ₀
        (fun σ ↦ ‖massProjLp hr_inj N R (configCoord r N R σ) -
          driftProjLp hr_inj N R (configCoord r N R σ)‖ ^ 2) t
  have hint_lyap : Integrable (fun ω ↦ lyapunovFun r N R (moranCoordProcess r N R t ω))
      (moranLaw N R μ₀) := by
    simpa only [moranCoordProcess_def] using
      integrable_comp_moranPath hR_nn μ₀ (fun σ ↦ lyapunovFun r N R (configCoord r N R σ)) t
  refine (integral_mono hint_lhs (hint_lyap.const_mul C) fun ω ↦ ?_).trans ?_
  · simpa only [C, totalMassProcess_def, driftAlignedProcess_def, moranCoordProcess_def,
      ← massProjLp_def, ← driftProjLp_def] using
      norm_massProjLp_sub_driftProjLp_sq_le hr_pos hr_inj hN hR (moranPath N t ω)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_lyapunovFun_moranCoordProcess_le hr_pos hr_inj hN hR μ₀ t) hC_nn

/-- Clean finite-`N` expectation bound for the squared second error term in terms of
`assumptionRatio` and `sumInvSqRate * exp (-2 N M^-_N t)`. -/
theorem integral_norm_totalMass_sub_driftAligned_sq_le {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (μ₀ : Measure (MoranConfig N)) [IsProbabilityMeasure μ₀]
    (t : ℝ≥0) :
    ∫ ω, ‖totalMassProcess r N R t ω • empWeightLp hr_inj N R -
        driftAlignedProcess r N R t ω • empWeightLp hr_inj N R‖ ^ 2 ∂(moranLaw N R μ₀) ≤
      (empDiffusionConst r N R) ^ 2 *
        (assumptionRatio r N R +
          sumInvSqRate r N R * Real.exp (-2 * (N : ℝ) * minRate r N R * (t : ℝ))) := by
  have hR_nn : ∀ i < N, 0 ≤ R i := fun i hi ↦ let ⟨k, hk⟩ := hR i hi; hk ▸ (hr_pos k).le
  set C : ℝ := (empDiffusionConst r N R) ^ 2 * sumInvSqRate r N R
  have hC_nn : 0 ≤ C := mul_nonneg (sq_nonneg _) (sumInvSqRate_nonneg r N R)
  have hint_lhs : Integrable (fun ω ↦ ‖totalMassProcess r N R t ω • empWeightLp hr_inj N R -
      driftAlignedProcess r N R t ω • empWeightLp hr_inj N R‖ ^ 2) (moranLaw N R μ₀) := by
    simpa only [totalMassProcess_def, driftAlignedProcess_def, moranCoordProcess_def,
      ← massProjLp_def, ← driftProjLp_def] using
      integrable_comp_moranPath hR_nn μ₀
        (fun σ ↦ ‖massProjLp hr_inj N R (configCoord r N R σ) -
          driftProjLp hr_inj N R (configCoord r N R σ)‖ ^ 2) t
  have hint_lyap : Integrable (fun ω ↦ lyapunovFun r N R (moranCoordProcess r N R t ω))
      (moranLaw N R μ₀) := by
    simpa only [moranCoordProcess_def] using
      integrable_comp_moranPath hR_nn μ₀ (fun σ ↦ lyapunovFun r N R (configCoord r N R σ)) t
  refine (integral_mono hint_lhs (hint_lyap.const_mul C) fun ω ↦ ?_).trans ?_
  · simpa only [C, totalMassProcess_def, driftAlignedProcess_def, moranCoordProcess_def,
      ← massProjLp_def, ← driftProjLp_def] using
      norm_massProjLp_sub_driftProjLp_sq_le hr_pos hr_inj hN hR (moranPath N t ω)
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left
      (integral_lyapunovFun_moranCoordProcess_le_add_exp hr_pos hr_inj hN hR μ₀ t) hC_nn).trans_eq
      ?_
    simp only [C, assumptionRatio_def]; ring

/-- Under `AssumptionOne μ r`, almost surely the squared `ℓ²` expectation of the second error term
converges to `0` uniformly on every compact `K ⊆ (0, ∞)`. -/
theorem ae_tendstoUniformlyOn_term2_sq {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r,
      ∀ (μ₀ : ∀ N, Measure (MoranConfig N)) [∀ N, IsProbabilityMeasure (μ₀ N)]
        {K : Set ℝ≥0}, IsCompact K → K ⊆ Set.Ioi (0 : ℝ≥0) →
        TendstoUniformlyOn
          (fun N t ↦ ∫ ω, ‖totalMassProcess r N R t ω • empWeightLp h.injective N R -
            driftAlignedProcess r N R t ω • empWeightLp h.injective N R‖ ^ 2 ∂(moranLaw N R (μ₀ N)))
          (fun _ ↦ 0) atTop K := by
  have hr_pos := h.pos
  have hr_inj := h.injective
  filter_upwards [ae_mem_range_disorderLaw μ r, ae_tendsto_empDiffusionConst h,
    (assumptionOne_iff.mp h).2.2.2] with R hR_range hDN hratio
  intro μ₀ _ K hK hK_pos
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · rw [Metric.tendstoUniformlyOn_iff]; simp
  · obtain ⟨t₀, ht₀_mem, ht₀_le⟩ := hK.exists_isLeast hK_ne
    have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := NNReal.coe_pos.mpr (hK_pos ht₀_mem)
    obtain ⟨k₀, hk₀⟩ := hR_range 0
    have hR0_pos : 0 < R 0 := hk₀ ▸ hr_pos k₀
    set B : ℕ → ℝ := fun N ↦
      (empDiffusionConst r N R) ^ 2 * (1 + (2 * R 0 * (t₀ : ℝ))⁻¹) * assumptionRatio r N R
    have hB_tend : Tendsto B atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (((hDN.pow 2).mul_const (1 + (2 * R 0 * (t₀ : ℝ))⁻¹)).mul hratio)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop 1, hB_tend.eventually (gt_mem_nhds hε)] with N hN hBN t htK
    have hR_N : ∀ i < N, R i ∈ Set.range r := fun i _ ↦ hR_range i
    have hint_nn : 0 ≤ ∫ ω, ‖totalMassProcess r N R t ω • empWeightLp hr_inj N R -
        driftAlignedProcess r N R t ω • empWeightLp hr_inj N R‖ ^ 2 ∂(moranLaw N R (μ₀ N)) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have ht_ge : (t₀ : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr (ht₀_le htK)
    have hm_pos := minRate_pos hr_pos hN hR_N
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsum_ge : R 0 ≤ sumRate r N R := by
      rw [← hk₀, sumRate_def]
      exact Finset.single_le_sum (fun k _ ↦ (hr_pos k).le)
        (mem_activeSupport_of_eq hr_inj hN hk₀.symm)
    have hsum_pos : 0 < sumRate r N R := lt_of_lt_of_le hR0_pos hsum_ge
    have hexp_term_le :
        sumInvSqRate r N R * Real.exp (-2 * (N : ℝ) * minRate r N R * (t : ℝ)) ≤
          (2 * R 0 * (t₀ : ℝ))⁻¹ * assumptionRatio r N R := by
      have hexp_le : Real.exp (-2 * (N : ℝ) * minRate r N R * (t : ℝ)) ≤
          (2 * ((N : ℝ) * minRate r N R) * (t₀ : ℝ))⁻¹ :=
        (Real.exp_le_exp.mpr (by nlinarith [mul_pos hN_pos hm_pos])).trans
          (exp_neg_le_inv (by positivity))
      calc sumInvSqRate r N R * Real.exp (-2 * (N : ℝ) * minRate r N R * (t : ℝ))
          ≤ sumInvSqRate r N R * (2 * ((N : ℝ) * minRate r N R) * (t₀ : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left hexp_le (sumInvSqRate_nonneg r N R)
        _ = (2 * sumRate r N R * (t₀ : ℝ))⁻¹ * assumptionRatio r N R := by
            rw [assumptionRatio_def]
            field_simp [hsum_pos.ne', hN_pos.ne', hm_pos.ne', ht₀_pos.ne']
        _ ≤ (2 * R 0 * (t₀ : ℝ))⁻¹ * assumptionRatio r N R := by
            refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by nlinarith)) ?_
            rw [assumptionRatio_def]
            exact div_nonneg (mul_nonneg hsum_pos.le (sumInvSqRate_nonneg r N R)) (by positivity)
    have hval_le : ∫ ω, ‖totalMassProcess r N R t ω • empWeightLp hr_inj N R -
          driftAlignedProcess r N R t ω • empWeightLp hr_inj N R‖ ^ 2 ∂(moranLaw N R (μ₀ N)) ≤
        B N := by
      refine (integral_norm_totalMass_sub_driftAligned_sq_le hr_pos hr_inj hN hR_N (μ₀ N) t).trans
        ?_
      calc (empDiffusionConst r N R) ^ 2 *
            (assumptionRatio r N R +
              sumInvSqRate r N R * Real.exp (-2 * (N : ℝ) * minRate r N R * (t : ℝ)))
          ≤ (empDiffusionConst r N R) ^ 2 *
              (assumptionRatio r N R + (2 * R 0 * (t₀ : ℝ))⁻¹ * assumptionRatio r N R) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hexp_term_le) (sq_nonneg _)
        _ = B N := by simp only [B]; ring
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hint_nn]
    exact lt_of_le_of_lt hval_le hBN

/-- **Second term of the four-term decomposition**: under `AssumptionOne μ r`, almost surely the
expected `ℓ²` distance between `S^N(t) n^N` and `Š^N(t) n^N` tends to `0` uniformly on every
compact subset of `(0, ∞)`. -/
theorem ae_tendstoUniformlyOn_term2 {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r,
      ∀ (μ₀ : ∀ N, Measure (MoranConfig N)) [∀ N, IsProbabilityMeasure (μ₀ N)]
        {K : Set ℝ≥0}, IsCompact K → K ⊆ Set.Ioi (0 : ℝ≥0) →
        TendstoUniformlyOn
          (fun N t ↦ ∫ ω, ‖totalMassProcess r N R t ω • empWeightLp h.injective N R -
            driftAlignedProcess r N R t ω • empWeightLp h.injective N R‖ ∂(moranLaw N R (μ₀ N)))
          (fun _ ↦ 0) atTop K := by
  filter_upwards [ae_mem_range_disorderLaw μ r, ae_tendstoUniformlyOn_term2_sq h] with R hR_range
    hsq μ₀ _ K hK hK_pos
  have hR_nn : ∀ i, 0 ≤ R i := fun i ↦ let ⟨k, hk⟩ := hR_range i; hk ▸ (h.pos k).le
  simpa only [totalMassProcess_def, driftAlignedProcess_def, moranCoordProcess_def,
    ← massProjLp_def, ← driftProjLp_def] using
    tendstoUniformlyOn_moran_of_sq hR_nn μ₀
      (fun N _ σ ↦ ‖massProjLp h.injective N R (configCoord r N R σ) -
        driftProjLp h.injective N R (configCoord r N R σ)‖)
      (fun _ _ _ ↦ norm_nonneg _) (by
        simpa only [totalMassProcess_def, driftAlignedProcess_def, moranCoordProcess_def,
          ← massProjLp_def, ← driftProjLp_def] using hsq μ₀ hK hK_pos)

end LyapunovTermTwo

end Papers.arxiv_2402_01333
