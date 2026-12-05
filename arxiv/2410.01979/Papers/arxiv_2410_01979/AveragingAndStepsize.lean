module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanghui Lan, Tianjiao Li,
   "Auto-conditioned primal-dual hybrid gradient method and alternating direction method of
   multipliers", arXiv:2410.01979v1, https://arxiv.org/abs/2410.01979. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2410_01979.Proximal
import Mathlib.Analysis.Convex.Jensen

/-!
# Ergodic Averages and Unified Adaptive Stepsize Policy for Auto-Conditioned PDHG and ADMM

Shared ergodic averaging, auxiliary dual averaging, Jensen inequalities, and the unified
adaptive stepsize policy for Lan and Li (`arXiv:2410.01979v1`):

1. **Ergodic averages and Jensen inequalities**: shifted/unshifted cumulative step sums
   `shiftedStepSum` and `unshiftedStepSum`, `ergodicIterate`, normalized and unnormalized dual
   auxiliary averages `dualTildeIterate` and `dualTildeIterateUnnorm`, and smooth-acceleration
   telescoping convex combinations.
2. **Unified adaptive stepsize policy**: division-by-zero-safe ratio caps `capByRatioFour` and
   `capByInvFour`, unified recurrences `adaptiveEta`, `adaptiveTau`, `adaptiveTauTilde`, running
   maximum `adaptiveMaxEst`, inductive step lower bounds, and cumulative step-sum lower bounds.

## Source correspondence

- Ergodic averages and Jensen bounds:
  `\label{def_hat_x_k_y_k}`, `\label{eq_final_acce}`.
- Unified adaptive stepsize recurrences and inductive lower bounds:
  `\label{def_eta_t}`, `\label{def_eta_t_admm_acce}`.

## Formalization Notes

Both normalized `dualTildeIterate` (matching the proof's Jensen step) and literal unnormalized
`dualTildeIterateUnnorm` (matching the displayed denominator without `\mu_d`), as well as both
`shiftedStepSum` (`\sum_{t=1}^k \eta_{t+1}`) and `unshiftedStepSum` (`\sum_{t=1}^k \eta_t`), are
provided so downstream modules can state both the proved theorems and exact compiled-source
counterexamples. See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_01979

/-! ### 4. Ergodic Averages, Auxiliary Dual Averages, and Jensen Inequalities -/

section ErgodicAndJensen

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Shifted cumulative step-size sum `\sum_{t=1}^k \eta_{t+1}` appearing in the ergodic
weights of AC-PDHG, AC-ADMM, AC-APDHG, and AC-AADMM. -/
def shiftedStepSum (η : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 k, η (t + 1)

/-- Defining formula for `shiftedStepSum`. -/
theorem shiftedStepSum_def (η : ℕ → ℝ) (k : ℕ) :
    shiftedStepSum η k = ∑ t ∈ Finset.Icc 1 k, η (t + 1) := rfl

/-- Unshifted cumulative step-size sum `\sum_{t=1}^k \eta_t` appearing in the literal source
theorem statements. -/
def unshiftedStepSum (η : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 k, η t

/-- Defining formula for `unshiftedStepSum`. -/
theorem unshiftedStepSum_def (η : ℕ → ℝ) (k : ℕ) :
    unshiftedStepSum η k = ∑ t ∈ Finset.Icc 1 k, η t := rfl

/-- Positivity of `shiftedStepSum η k` when `1 ≤ k` and all `η (t + 1) > 0` for `t ∈ Icc 1 k`. -/
theorem shiftedStepSum_pos {η : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hη : ∀ t ∈ Finset.Icc 1 k, 0 < η (t + 1)) : 0 < shiftedStepSum η k :=
  Finset.sum_pos hη ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hk⟩⟩

/-- Ergodic weighted average `(\sum_{t=1}^k \eta_{t+1})^{-1} \sum_{t=1}^k \eta_{t+1} u_t`. -/
noncomputable def ergodicIterate (η : ℕ → ℝ) (u : ℕ → E) (k : ℕ) : E :=
  (shiftedStepSum η k)⁻¹ • ∑ t ∈ Finset.Icc 1 k, η (t + 1) • u t

/-- Defining formula for `ergodicIterate`. -/
theorem ergodicIterate_def (η : ℕ → ℝ) (u : ℕ → E) (k : ℕ) :
    ergodicIterate η u k =
      (shiftedStepSum η k)⁻¹ • ∑ t ∈ Finset.Icc 1 k, η (t + 1) • u t := rfl

/-- `ergodicIterate` equals `Finset.centerMass` on `Icc 1 k` with weights `t ↦ η (t + 1)`. -/
theorem ergodicIterate_eq_centerMass (η : ℕ → ℝ) (u : ℕ → E) (k : ℕ) :
    ergodicIterate η u k = (Finset.Icc 1 k).centerMass (fun t ↦ η (t + 1)) u := rfl

/-- Convex-set membership of `ergodicIterate η u k`. -/
theorem ergodicIterate_mem {S : Set E} (hS : Convex ℝ S) {η : ℕ → ℝ} {u : ℕ → E} {k : ℕ}
    (hη_nn : ∀ t ∈ Finset.Icc 1 k, 0 ≤ η (t + 1)) (hsum : 0 < shiftedStepSum η k)
    (hu : ∀ t ∈ Finset.Icc 1 k, u t ∈ S) :
    ergodicIterate η u k ∈ S :=
  hS.centerMass_mem hη_nn hsum hu

/-- Commutation of a continuous linear map `A : E →L[ℝ] F` with `ergodicIterate`. -/
theorem map_ergodicIterate (A : E →L[ℝ] F) (η : ℕ → ℝ) (u : ℕ → E) (k : ℕ) :
    A (ergodicIterate η u k) = ergodicIterate η (fun t ↦ A (u t)) k := by
  simp only [ergodicIterate_def, map_smul, map_sum]

/-- Commutation of inner products with `ergodicIterate` on the left. -/
theorem inner_ergodicIterate_left (η : ℕ → ℝ) (u : ℕ → F) (y : F) (k : ℕ) :
    ⟪ergodicIterate η u k, y⟫_ℝ =
      (shiftedStepSum η k)⁻¹ * ∑ t ∈ Finset.Icc 1 k, η (t + 1) * ⟪u t, y⟫_ℝ := by
  simp only [ergodicIterate_def, real_inner_smul_left, sum_inner]

/-- Jensen's inequality for `ergodicIterate` and any `ConvexOn ℝ S φ`. -/
theorem shiftedStepSum_mul_le_ergodicIterate {S : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ S φ)
    {η : ℕ → ℝ} {u : ℕ → E} {k : ℕ}
    (hη_nn : ∀ t ∈ Finset.Icc 1 k, 0 ≤ η (t + 1)) (hsum : 0 < shiftedStepSum η k)
    (hu : ∀ t ∈ Finset.Icc 1 k, u t ∈ S) :
    shiftedStepSum η k * φ (ergodicIterate η u k) ≤ ∑ t ∈ Finset.Icc 1 k, η (t + 1) * φ (u t) := by
  have hj := hφ.map_centerMass_le hη_nn hsum hu
  rw [← ergodicIterate_eq_centerMass] at hj
  simp only [Finset.centerMass, Function.comp_apply, smul_eq_mul, ← shiftedStepSum_def] at hj
  exact (le_inv_mul_iff₀ hsum).1 hj

/-- Quadratic norm-squared Jensen inequality for `ergodicIterate`. -/
theorem shiftedStepSum_mul_norm_sub_sq_le_ergodicIterate {η : ℕ → ℝ} {u : ℕ → E} {k : ℕ}
    (hη_nn : ∀ t ∈ Finset.Icc 1 k, 0 ≤ η (t + 1)) (hsum : 0 < shiftedStepSum η k) (u₀ : E) :
    shiftedStepSum η k * ‖u₀ - ergodicIterate η u k‖ ^ 2 ≤
      ∑ t ∈ Finset.Icc 1 k, η (t + 1) * ‖u₀ - u t‖ ^ 2 := by
  have hconv : ConvexOn ℝ Set.univ (fun v : E ↦ ‖u₀ - v‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hsub : u₀ - (a • x + b • y) = a • (u₀ - x) + b • (u₀ - y) := by
      calc u₀ - (a • x + b • y)
          = (a + b) • u₀ - (a • x + b • y) := by rw [hab, one_smul]
        _ = a • (u₀ - x) + b • (u₀ - y) := by module
    change ‖u₀ - (a • x + b • y)‖ ^ 2 ≤ a * ‖u₀ - x‖ ^ 2 + b * ‖u₀ - y‖ ^ 2
    rw [hsub, norm_combo_sq hab]
    have hnn : 0 ≤ a * b * ‖(u₀ - x) - (u₀ - y)‖ ^ 2 := by positivity
    linarith
  exact shiftedStepSum_mul_le_ergodicIterate hconv hη_nn hsum (fun _ _ ↦ Set.mem_univ _)

/-- Normalized auxiliary dual average `\widetilde y_k` (divided by `\mu_d * \sum_{t=1}^k \eta_{t+1}`
so that the weights form a true convex combination summing to `1`). -/
noncomputable def dualTildeIterate (μ_d : ℝ) (η τ : ℕ → ℝ) (y : ℕ → F) (k : ℕ) : F :=
  (μ_d * shiftedStepSum η k)⁻¹ •
    ((∑ t ∈ Finset.Icc 1 (k - 1), (η (t + 1) * (μ_d + τ t) - η (t + 2) * τ (t + 1)) • y t) +
      (η (k + 1) * (μ_d + τ k)) • y k)

/-- Defining formula for `dualTildeIterate`. -/
theorem dualTildeIterate_def (μ_d : ℝ) (η τ : ℕ → ℝ) (y : ℕ → F) (k : ℕ) :
    dualTildeIterate μ_d η τ y k =
      (μ_d * shiftedStepSum η k)⁻¹ •
        ((∑ t ∈ Finset.Icc 1 (k - 1),
          (η (t + 1) * (μ_d + τ t) - η (t + 2) * τ (t + 1)) • y t) +
          (η (k + 1) * (μ_d + τ k)) • y k) := rfl

/-- Literal unnormalized auxiliary vector from the paper's display (dividing by
`\sum_{t=1}^k \eta_{t+1}` without the factor `\mu_d`). -/
noncomputable def dualTildeIterateUnnorm (μ_d : ℝ) (η τ : ℕ → ℝ) (y : ℕ → F) (k : ℕ) : F :=
  (shiftedStepSum η k)⁻¹ •
    ((∑ t ∈ Finset.Icc 1 (k - 1), (η (t + 1) * (μ_d + τ t) - η (t + 2) * τ (t + 1)) • y t) +
      (η (k + 1) * (μ_d + τ k)) • y k)

/-- Relation `dualTildeIterateUnnorm = μ_d • dualTildeIterate` when `μ_d ≠ 0`. -/
theorem dualTildeIterateUnnorm_eq_smul {μ_d : ℝ} (hμ : μ_d ≠ 0) (η τ : ℕ → ℝ) (y : ℕ → F)
    (k : ℕ) :
    dualTildeIterateUnnorm μ_d η τ y k = μ_d • dualTildeIterate μ_d η τ y k := by
  rw [dualTildeIterateUnnorm, dualTildeIterate_def, smul_smul, mul_inv_rev]
  congr 1
  field_simp [hμ]

/-- Scalar weight sequence for the convex-combination representation of `dualTildeIterate`. -/
def dualTildeWeight (μ_d : ℝ) (η τ : ℕ → ℝ) (k t : ℕ) : ℝ :=
  if t = k then η (k + 1) * (μ_d + τ k) else η (t + 1) * (μ_d + τ t) - η (t + 2) * τ (t + 1)

/-- Telescoping sum of `dualTildeWeight`: when `1 ≤ k` and `τ 1 = 0`, the weights over `Icc 1 k`
sum exactly to `μ_d * shiftedStepSum η k`. -/
theorem sum_dualTildeWeight (μ_d : ℝ) (η τ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (hτ₁ : τ 1 = 0) :
    ∑ t ∈ Finset.Icc 1 k, dualTildeWeight μ_d η τ k t = μ_d * shiftedStepSum η k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hIco : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hsplit := Finset.sum_Icc_succ_top (f := fun t ↦ dualTildeWeight μ_d η τ (m + 1) t)
    (Nat.le_add_left 1 m)
  simp only [dualTildeWeight, ↓reduceIte] at hsplit
  have hlt : ∑ t ∈ Finset.Icc 1 m, (if t = m + 1 then η (m + 1 + 1) * (μ_d + τ (m + 1))
      else η (t + 1) * (μ_d + τ t) - η (t + 2) * τ (t + 1)) =
      ∑ t ∈ Finset.Ico 1 (m + 1),
        (η (t + 1) * μ_d + (η (t + 1) * τ t - η (t + 2) * τ (t + 1))) := by
    rw [← hIco]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hne : t ≠ m + 1 := by have := (Finset.mem_Icc.1 ht).2; omega
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h hne)]; ring
  rw [hlt, Finset.sum_add_distrib] at hsplit
  have htele : ∀ n : ℕ,
      ∑ t ∈ Finset.Ico 1 (n + 1), (η (t + 1) * τ t - η (t + 2) * τ (t + 1)) =
        η 2 * τ 1 - η (n + 2) * τ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ r ihr =>
      rw [Finset.sum_Ico_succ_top (by omega), ihr]
      ring
  have hterm0 : η 2 * τ 1 = 0 := by rw [hτ₁, mul_zero]
  have htop : η (m + 1 + 1) * (μ_d + τ (m + 1)) =
      η (m + 1 + 1) * μ_d + η (m + 1 + 1) * τ (m + 1) := by ring
  have hsum_step : (∑ t ∈ Finset.Ico 1 (m + 1), η (t + 1) * μ_d) + η (m + 1 + 1) * μ_d =
      μ_d * shiftedStepSum η (m + 1) := by
    have hs := Finset.sum_Icc_succ_top (f := fun t ↦ η (t + 1) * μ_d) (Nat.le_add_left 1 m)
    rw [hIco] at hs
    rw [← hs, ← Finset.sum_mul, mul_comm, shiftedStepSum_def]
  have hsub_eq := htele m
  change ∑ t ∈ Finset.Icc 1 (m + 1),
      (if t = m + 1 then η (m + 1 + 1) * (μ_d + τ (m + 1)) else
        η (t + 1) * (μ_d + τ t) - η (t + 2) * τ (t + 1)) = μ_d * shiftedStepSum η (m + 1)
  rw [hsplit]
  have hm2 : m + 1 + 1 = m + 2 := by ring
  rw [hm2] at htop hsum_step ⊢
  linarith

/-- Expressing `dualTildeIterate` as `Finset.centerMass` over `Icc 1 k` with `dualTildeWeight`. -/
theorem dualTildeIterate_eq_centerMass (μ_d : ℝ) (η τ : ℕ → ℝ) (y : ℕ → F) {k : ℕ}
    (hk : 1 ≤ k) (hτ₁ : τ 1 = 0) :
    dualTildeIterate μ_d η τ y k =
      (Finset.Icc 1 k).centerMass (dualTildeWeight μ_d η τ k) y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsplit_sum := Finset.sum_Icc_succ_top (f := fun t ↦ dualTildeWeight μ_d η τ (m + 1) t • y t)
    (Nat.le_add_left 1 m)
  simp only [dualTildeWeight, ↓reduceIte] at hsplit_sum
  have hcongr : ∑ t ∈ Finset.Icc 1 m,
      (if t = m + 1 then η (m + 1 + 1) * (μ_d + τ (m + 1)) else
        η (t + 1) * (μ_d + τ t) - η (t + 2) * τ (t + 1)) • y t =
      ∑ t ∈ Finset.Icc 1 m,
        (η (t + 1) * (μ_d + τ t) - η (t + 2) * τ (t + 1)) • y t := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hne : t ≠ m + 1 := by have := (Finset.mem_Icc.1 ht).2; omega
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h hne)]
  have hsum_eq : ∑ i ∈ Finset.Icc 1 (m + 1), dualTildeWeight μ_d η τ (m + 1) i • y i =
      (∑ t ∈ Finset.Icc 1 m, (η (t + 1) * (μ_d + τ t) - η (t + 2) * τ (t + 1)) • y t) +
        (η (m + 1 + 1) * (μ_d + τ (m + 1))) • y (m + 1) := by
    simpa only [dualTildeWeight] using hsplit_sum.trans (congrArg (· + _) hcongr)
  rw [Finset.centerMass, sum_dualTildeWeight μ_d η τ (Nat.le_add_left 1 m) hτ₁, hsum_eq,
    dualTildeIterate_def]
  simp only [Nat.add_sub_cancel]

/-- Jensen's quadratic dual-term inequality for `dualTildeIterate`. -/
theorem shiftedStepSum_mul_dual_reg_le (μ_d : ℝ) (η τ : ℕ → ℝ) (y : ℕ → F) {k : ℕ}
    (hk : 1 ≤ k) (hμ : 0 < μ_d) (hsum : 0 < shiftedStepSum η k)
    (hτ₁ : τ 1 = 0) (hτk : 0 ≤ τ k) (hηk : 0 ≤ η (k + 1))
    (hstep : ∀ t ∈ Finset.Icc 1 (k - 1), η (t + 2) * τ (t + 1) ≤ η (t + 1) * (μ_d + τ t))
    (yRef : F) :
    shiftedStepSum η k * ((μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - yRef‖ ^ 2) ≤
      ((η (k + 1) * (μ_d + τ k)) / 2) * ‖y k - yRef‖ ^ 2 +
        ∑ t ∈ Finset.Icc 1 (k - 1),
          ((η (t + 1) * (μ_d + τ t) - η (t + 2) * τ (t + 1)) / 2) * ‖y t - yRef‖ ^ 2 := by
  have hw_nn : ∀ t ∈ Finset.Icc 1 k, 0 ≤ dualTildeWeight μ_d η τ k t := fun t ht ↦ by
    dsimp only [dualTildeWeight]
    split_ifs with htk
    · exact mul_nonneg hηk (by linarith)
    · have ht1 : 1 ≤ t := (Finset.mem_Icc.1 ht).1
      have htk' : t ≤ k - 1 := by have := (Finset.mem_Icc.1 ht).2; omega
      exact sub_nonneg.2 (hstep t (Finset.mem_Icc.2 ⟨ht1, htk'⟩))
  have hw_sum : 0 < ∑ t ∈ Finset.Icc 1 k, dualTildeWeight μ_d η τ k t := by
    rw [sum_dualTildeWeight μ_d η τ hk hτ₁]; exact mul_pos hμ hsum
  have hconv : ConvexOn ℝ Set.univ (fun v : F ↦ ‖v - yRef‖ ^ 2) := by
    refine ⟨convex_univ, fun a _ b _ p q hp hq hpq ↦ ?_⟩
    have heq : (p • a + q • b) - yRef = p • (a - yRef) + q • (b - yRef) := by
      calc (p • a + q • b) - yRef
          = (p • a + q • b) - (p + q) • yRef := by rw [hpq, one_smul]
        _ = p • (a - yRef) + q • (b - yRef) := by module
    change ‖(p • a + q • b) - yRef‖ ^ 2 ≤ p * ‖a - yRef‖ ^ 2 + q * ‖b - yRef‖ ^ 2
    rw [heq, norm_combo_sq hpq]
    have hnn : 0 ≤ p * q * ‖(a - yRef) - (b - yRef)‖ ^ 2 := by positivity
    linarith
  have hj := ConvexOn.map_centerMass_le (p := y) hconv hw_nn hw_sum
    (fun _ _ ↦ Set.mem_univ _)
  rw [← dualTildeIterate_eq_centerMass μ_d η τ y hk hτ₁] at hj
  simp only [Finset.centerMass, Function.comp_apply, smul_eq_mul,
    sum_dualTildeWeight μ_d η τ hk hτ₁] at hj
  have hmul : (μ_d * shiftedStepSum η k) * ‖dualTildeIterate μ_d η τ y k - yRef‖ ^ 2 ≤
      ∑ t ∈ Finset.Icc 1 k, dualTildeWeight μ_d η τ k t * ‖y t - yRef‖ ^ 2 :=
    (le_inv_mul_iff₀ (mul_pos hμ hsum)).1 hj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsplit := Finset.sum_Icc_succ_top
    (f := fun t ↦ dualTildeWeight μ_d η τ (m + 1) t * ‖y t - yRef‖ ^ 2) (Nat.le_add_left 1 m)
  simp only [dualTildeWeight, ↓reduceIte] at hsplit
  have hcongr : ∑ t ∈ Finset.Icc 1 m,
      (if t = m + 1 then η (m + 1 + 1) * (μ_d + τ (m + 1)) else
        η (t + 1) * (μ_d + τ t) - η (t + 2) * τ (t + 1)) * ‖y t - yRef‖ ^ 2 =
      ∑ t ∈ Finset.Icc 1 (m + 1 - 1),
        (η (t + 1) * (μ_d + τ t) - η (t + 2) * τ (t + 1)) * ‖y t - yRef‖ ^ 2 := by
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hne : t ≠ m + 1 := by have := (Finset.mem_Icc.1 ht).2; omega
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h hne)]
  have hsum_eq : ∑ t ∈ Finset.Icc 1 (m + 1), dualTildeWeight μ_d η τ (m + 1) t * ‖y t - yRef‖ ^ 2 =
      (∑ t ∈ Finset.Icc 1 (m + 1 - 1),
        (η (t + 1) * (μ_d + τ t) - η (t + 2) * τ (t + 1)) * ‖y t - yRef‖ ^ 2) +
        η (m + 1 + 1) * (μ_d + τ (m + 1)) * ‖y (m + 1) - yRef‖ ^ 2 := by
    simpa only [dualTildeWeight] using hsplit.trans (congrArg (· + _) hcongr)
  rw [hsum_eq] at hmul
  have hdiv : shiftedStepSum η (m + 1) *
      ((μ_d / 2) * ‖dualTildeIterate μ_d η τ y (m + 1) - yRef‖ ^ 2) ≤
      (η (m + 1 + 1) * (μ_d + τ (m + 1)) * ‖y (m + 1) - yRef‖ ^ 2 +
        ∑ t ∈ Finset.Icc 1 (m + 1 - 1),
          (η (t + 1) * (μ_d + τ t) - η (t + 2) * τ (t + 1)) * ‖y t - yRef‖ ^ 2) / 2 := by
    linarith
  refine hdiv.trans_eq ?_
  rw [add_div, Finset.sum_div]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- Telescoping convex combination of `{xTilde t}` equal to `ergodicIterate η x k` when
`(1 + τTilde t) • xTilde t = x t + τTilde t • xTilde (t - 1)` and `τTilde 1 = 0`. -/
theorem ergodicIterate_eq_sum_xTilde {η τTilde : ℕ → ℝ} {x xTilde : ℕ → E} {k : ℕ}
    (hk : 1 ≤ k) (hτ₁ : τTilde 1 = 0)
    (hxTilde : ∀ t ∈ Finset.Icc 1 k, (1 + τTilde t) • xTilde t = x t + τTilde t • xTilde (t - 1)) :
    ergodicIterate η x k =
      (shiftedStepSum η k)⁻¹ •
        ((∑ t ∈ Finset.Icc 1 (k - 1),
          ((τTilde t + 1) * η (t + 1) - τTilde (t + 1) * η (t + 2)) • xTilde t) +
          ((τTilde k + 1) * η (k + 1)) • xTilde k) := by
  rw [ergodicIterate_def]
  congr 1
  have hxt : ∑ t ∈ Finset.Icc 1 k, η (t + 1) • x t =
      ∑ t ∈ Finset.Icc 1 k,
        ((η (t + 1) * (τTilde t + 1)) • xTilde t - (η (t + 1) * τTilde t) • xTilde (t - 1)) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hrec := hxTilde t ht
    have hxt_eq : x t = (τTilde t + 1) • xTilde t - τTilde t • xTilde (t - 1) := by
      rw [add_comm (τTilde t) 1, hrec]; module
    rw [hxt_eq, smul_sub, smul_smul, smul_smul]
  rw [hxt, Finset.sum_sub_distrib]
  have hshift_sum : ∑ t ∈ Finset.Icc 1 k, (η (t + 1) * τTilde t) • xTilde (t - 1) =
      ∑ t ∈ Finset.Icc 1 (k - 1), (τTilde (t + 1) * η (t + 2)) • xTilde t := by
    have hIcc : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
      ext t; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h1_not : 1 ∉ Finset.Icc 2 k := by simp
    rw [hIcc, Finset.sum_insert h1_not, hτ₁, mul_zero, zero_smul, zero_add]
    have hIcc_image : Finset.Icc 2 k = (Finset.Icc 1 (k - 1)).image (· + 1) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_image]; constructor
      · intro ⟨ht2, htk⟩; exact ⟨t - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨s, ⟨hs1, hsk⟩, rfl⟩; omega
    rw [hIcc_image, Finset.sum_image (fun a _ b _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Nat.add_sub_cancel, mul_comm]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsplit_first := Finset.sum_Icc_succ_top
    (f := fun t ↦ (η (t + 1) * (τTilde t + 1)) • xTilde t) (Nat.le_add_left 1 m)
  simp only [Nat.add_sub_cancel] at hshift_sum ⊢
  rw [hsplit_first, hshift_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← sub_smul, mul_comm (η (t + 1)) (τTilde t + 1)]
  · rw [mul_comm (η (m + 1 + 1)) (τTilde (m + 1) + 1)]

/-- Smooth-acceleration Jensen inequality linking `ergodicIterate` to the telescoping
convex combination of `xTilde`. -/
theorem shiftedStepSum_mul_sub_le_xTilde_sum {X : Set E} {f : E → ℝ} (hf : ConvexOn ℝ X f)
    {η τTilde : ℕ → ℝ} {x xTilde : ℕ → E} {k : ℕ} (hk : 1 ≤ k)
    (hsum : 0 < shiftedStepSum η k) (hτ₁ : τTilde 1 = 0) (hτk : 0 ≤ τTilde k)
    (hηk : 0 ≤ η (k + 1))
    (hstep : ∀ t ∈ Finset.Icc 1 (k - 1), η (t + 2) * τTilde (t + 1) ≤ η (t + 1) * (τTilde t + 1))
    (hxTilde : ∀ t ∈ Finset.Icc 1 k, (1 + τTilde t) • xTilde t = x t + τTilde t • xTilde (t - 1))
    (hxTilde_mem : ∀ t ∈ Finset.Icc 1 k, xTilde t ∈ X) (xRef : E) :
    shiftedStepSum η k * (f (ergodicIterate η x k) - f xRef) ≤
      (∑ t ∈ Finset.Icc 1 (k - 1),
        ((τTilde t + 1) * η (t + 1) - τTilde (t + 1) * η (t + 2)) * (f (xTilde t) - f xRef)) +
        ((τTilde k + 1) * η (k + 1)) * (f (xTilde k) - f xRef) := by
  let w : ℕ → ℝ := fun t ↦
    if t = k then (τTilde k + 1) * η (k + 1)
    else (τTilde t + 1) * η (t + 1) - τTilde (t + 1) * η (t + 2)
  have hw_nn : ∀ t ∈ Finset.Icc 1 k, 0 ≤ w t := fun t ht ↦ by
    dsimp only [w]
    split_ifs with htk
    · exact mul_nonneg (by linarith) hηk
    · have ht1 : 1 ≤ t := (Finset.mem_Icc.1 ht).1
      have htk' : t ≤ k - 1 := by have := (Finset.mem_Icc.1 ht).2; omega
      have hst := hstep t (Finset.mem_Icc.2 ⟨ht1, htk'⟩)
      linarith
  have hw_sum : ∑ t ∈ Finset.Icc 1 k, w t = shiftedStepSum η k := by
    have h := sum_dualTildeWeight 1 η τTilde hk hτ₁
    rw [one_mul] at h
    refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans h
    dsimp only [w, dualTildeWeight]
    split_ifs <;> ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hcm : ergodicIterate η x (m + 1) = (Finset.Icc 1 (m + 1)).centerMass w xTilde := by
    rw [ergodicIterate_eq_sum_xTilde (Nat.le_add_left 1 m) hτ₁ hxTilde, Finset.centerMass, hw_sum]
    congr 1
    have hsplit := Finset.sum_Icc_succ_top (f := fun t ↦ w t • xTilde t) (Nat.le_add_left 1 m)
    rw [hsplit, Nat.add_sub_cancel]
    congr 1
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hne : t ≠ m + 1 := by have := (Finset.mem_Icc.1 ht).2; omega
      simp [w, hne]
    · simp [w]
  have hj := hf.map_centerMass_le hw_nn (hw_sum.symm ▸ hsum) hxTilde_mem
  rw [← hcm] at hj
  simp only [Finset.centerMass, hw_sum, Function.comp_apply, smul_eq_mul] at hj
  have hmul : shiftedStepSum η (m + 1) * f (ergodicIterate η x (m + 1)) ≤
      ∑ t ∈ Finset.Icc 1 (m + 1), w t * f (xTilde t) := (le_inv_mul_iff₀ hsum).1 hj
  have hsub : shiftedStepSum η (m + 1) * (f (ergodicIterate η x (m + 1)) - f xRef) ≤
      ∑ t ∈ Finset.Icc 1 (m + 1), w t * (f (xTilde t) - f xRef) := by
    calc shiftedStepSum η (m + 1) * (f (ergodicIterate η x (m + 1)) - f xRef)
        = shiftedStepSum η (m + 1) * f (ergodicIterate η x (m + 1)) -
            shiftedStepSum η (m + 1) * f xRef := by ring
      _ ≤ (∑ t ∈ Finset.Icc 1 (m + 1), w t * f (xTilde t)) -
            (∑ t ∈ Finset.Icc 1 (m + 1), w t) * f xRef := by
          rw [hw_sum]; linarith
      _ = ∑ t ∈ Finset.Icc 1 (m + 1), w t * (f (xTilde t) - f xRef) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ ↦ by ring
  refine hsub.trans_eq ?_
  have hsplit := Finset.sum_Icc_succ_top (f := fun t ↦ w t * (f (xTilde t) - f xRef))
    (Nat.le_add_left 1 m)
  rw [hsplit, Nat.add_sub_cancel]
  congr 1
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hne : t ≠ m + 1 := by have := (Finset.mem_Icc.1 ht).2; omega
    simp [w, hne]
  · simp [w]

end ErgodicAndJensen

/-! ### 5. Unified Adaptive Stepsize Policy & Inductive Lower Bounds -/

section AdaptiveStepsize

/-- Division-by-zero-safe upper cap `min bound (num / (4 * denom))` implementing the paper's
`num / 0 = +∞` convention when `denom = 0`. -/
noncomputable def capByRatioFour (bound num denom : ℝ) : ℝ :=
  if denom = 0 then bound else min bound (num / (4 * denom))

/-- Defining formula for `capByRatioFour`. -/
theorem capByRatioFour_def (bound num denom : ℝ) :
    capByRatioFour bound num denom =
      if denom = 0 then bound else min bound (num / (4 * denom)) := rfl

/-- Specialization `capByInvFour bound denom := capByRatioFour bound 1 denom`. -/
noncomputable def capByInvFour (bound denom : ℝ) : ℝ :=
  capByRatioFour bound 1 denom

/-- Defining formula for `capByInvFour`. -/
theorem capByInvFour_def (bound denom : ℝ) :
    capByInvFour bound denom = capByRatioFour bound 1 denom := rfl

/-- Unfolding `capByRatioFour` when `denom = 0`. -/
@[simp, grind =]
theorem capByRatioFour_zero (bound num : ℝ) : capByRatioFour bound num 0 = bound := by
  simp [capByRatioFour_def]

/-- Unfolding `capByRatioFour` when `denom ≠ 0`. -/
theorem capByRatioFour_of_ne_zero {bound num denom : ℝ} (h : denom ≠ 0) :
    capByRatioFour bound num denom = min bound (num / (4 * denom)) := by
  simp [capByRatioFour_def, h]

/-- `capByRatioFour bound num denom ≤ bound` unconditionally. -/
theorem capByRatioFour_le_left (bound num denom : ℝ) :
    capByRatioFour bound num denom ≤ bound := by
  rw [capByRatioFour_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- `4 * denom * capByRatioFour bound num denom ≤ num` whenever `0 ≤ denom`. -/
theorem four_mul_denom_mul_capByRatioFour_le {bound num denom : ℝ} (hnum : 0 ≤ num)
    (hdenom : 0 ≤ denom) :
    4 * denom * capByRatioFour bound num denom ≤ num := by
  rw [capByRatioFour_def]
  split_ifs with h0
  · rw [h0, mul_zero, zero_mul]; exact hnum
  · have hpos : 0 < denom := lt_of_le_of_ne hdenom (Ne.symm h0)
    calc 4 * denom * min bound (num / (4 * denom))
        ≤ 4 * denom * (num / (4 * denom)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = num := by field_simp [hpos.ne']

/-- Positivity of `capByRatioFour bound num denom` when `0 < bound`, `0 < num`, and `0 ≤ denom`. -/
theorem capByRatioFour_pos {bound num denom : ℝ} (hb : 0 < bound) (hnum : 0 < num)
    (hdenom : 0 ≤ denom) :
    0 < capByRatioFour bound num denom := by
  rw [capByRatioFour_def]
  split_ifs with h0
  · exact hb
  · exact lt_min hb (div_pos hnum (mul_pos (by norm_num) (lt_of_le_of_ne hdenom (Ne.symm h0))))

/-- Monotonicity lower bound on `capByRatioFour` against a running maximum `Mhat ≥ denom`. -/
theorem capByRatioFour_ge_of_le {bound num denom c Mhat : ℝ}
    (hc : c ≤ bound) (hnum : 0 < num) (hdenom : 0 ≤ denom) (hcM : c ≤ num / (4 * Mhat))
    (hMhat : denom ≤ Mhat) :
    c ≤ capByRatioFour bound num denom := by
  rw [capByRatioFour_def]
  split_ifs with h0
  · exact hc
  · refine le_min hc ?_
    have hpos : 0 < denom := lt_of_le_of_ne hdenom (Ne.symm h0)
    exact hcM.trans (div_le_div_of_nonneg_left hnum.le (by positivity) (by linarith))

/-- Unified adaptive stepsize pair `(η_t, τ_t)` parameterized by `μ_d`, `β`, `α`, `η₁`, and
an estimator sequence `M : ℕ → ℝ` (`M t = L_{A,t}^2 / μ_d`, `L_{K,t}^2 / μ_d`,
`L_{A,t}^2 / μ_d + L_{f,t}`, or `L_{K,t}^2 / μ_d + L_{F,t}`). -/
noncomputable def adaptivePair (μ_d β α η₁ : ℝ) (M : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (η₁, 0)
  | 1 => (η₁, 0)
  | 2 => (capByInvFour ((1 - β) * η₁) (M 1), μ_d)
  | n + 3 =>
    let prev := adaptivePair μ_d β α η₁ M (n + 2)
    let prevPrev := adaptivePair μ_d β α η₁ M (n + 1)
    let ηPrev := prev.1
    let τPrev := prev.2
    let τPrev2 := prevPrev.2
    let bound := min ((4 / 3) * ηPrev) (((τPrev2 + μ_d) / τPrev) * ηPrev)
    let ηCurr := capByRatioFour bound (τPrev / μ_d) (M (n + 2))
    let τCurr := τPrev + (μ_d / 2) * (α + (1 - α) * ηCurr * (4 * μ_d * M (n + 2) / τPrev))
    (ηCurr, τCurr)

/-- Unified adaptive primal stepsize `η_t`. -/
noncomputable def adaptiveEta (μ_d β α η₁ : ℝ) (M : ℕ → ℝ) (t : ℕ) : ℝ :=
  (adaptivePair μ_d β α η₁ M t).1

/-- Unified adaptive dual proximal weight `τ_t`. -/
noncomputable def adaptiveTau (μ_d β α η₁ : ℝ) (M : ℕ → ℝ) (t : ℕ) : ℝ :=
  (adaptivePair μ_d β α η₁ M t).2

/-- Unified accelerated primal smoothing weight `\widetilde τ_t := τ_t / μ_d`. -/
noncomputable def adaptiveTauTilde (μ_d β α η₁ : ℝ) (M : ℕ → ℝ) (t : ℕ) : ℝ :=
  adaptiveTau μ_d β α η₁ M t / μ_d

/-- Running maximum estimator `\widehat M_t = max({1 / (4 (1 - β) η₁)} ∪ {M 1, ..., M t})`. -/
noncomputable def adaptiveMaxEst (β η₁ : ℝ) (M : ℕ → ℝ) (t : ℕ) : ℝ :=
  (Finset.Icc 1 t).fold max (1 / (4 * (1 - β) * η₁)) M

/-- Defining formula for `adaptiveTauTilde`. -/
theorem adaptiveTauTilde_def (μ_d β α η₁ : ℝ) (M : ℕ → ℝ) (t : ℕ) :
    adaptiveTauTilde μ_d β α η₁ M t = adaptiveTau μ_d β α η₁ M t / μ_d := rfl

/-- Defining formula for `adaptiveMaxEst`. -/
theorem adaptiveMaxEst_def (β η₁ : ℝ) (M : ℕ → ℝ) (t : ℕ) :
    adaptiveMaxEst β η₁ M t = (Finset.Icc 1 t).fold max (1 / (4 * (1 - β) * η₁)) M := rfl

@[simp, grind =]
theorem adaptiveEta_zero (μ_d β α η₁ : ℝ) (M : ℕ → ℝ) :
    adaptiveEta μ_d β α η₁ M 0 = η₁ := rfl

@[simp, grind =]
theorem adaptiveEta_one (μ_d β α η₁ : ℝ) (M : ℕ → ℝ) :
    adaptiveEta μ_d β α η₁ M 1 = η₁ := rfl

@[simp, grind =]
theorem adaptiveEta_two (μ_d β α η₁ : ℝ) (M : ℕ → ℝ) :
    adaptiveEta μ_d β α η₁ M 2 = capByInvFour ((1 - β) * η₁) (M 1) := rfl

@[simp, grind =]
theorem adaptiveTau_zero (μ_d β α η₁ : ℝ) (M : ℕ → ℝ) :
    adaptiveTau μ_d β α η₁ M 0 = 0 := rfl

@[simp, grind =]
theorem adaptiveTau_one (μ_d β α η₁ : ℝ) (M : ℕ → ℝ) :
    adaptiveTau μ_d β α η₁ M 1 = 0 := rfl

@[simp, grind =]
theorem adaptiveTau_two (μ_d β α η₁ : ℝ) (M : ℕ → ℝ) :
    adaptiveTau μ_d β α η₁ M 2 = μ_d := rfl

@[simp, grind =]
theorem adaptiveTauTilde_one (μ_d β α η₁ : ℝ) (M : ℕ → ℝ) :
    adaptiveTauTilde μ_d β α η₁ M 1 = 0 := by
  simp [adaptiveTauTilde]

@[simp, grind =]
theorem adaptiveTauTilde_two {μ_d : ℝ} (hμ : μ_d ≠ 0) (β α η₁ : ℝ) (M : ℕ → ℝ) :
    adaptiveTauTilde μ_d β α η₁ M 2 = 1 := by
  simp [adaptiveTauTilde, div_self hμ]

/-- Step-`t + 3` recurrence equation for `adaptiveEta`. -/
theorem adaptiveEta_add_three (μ_d β α η₁ : ℝ) (M : ℕ → ℝ) (n : ℕ) :
    adaptiveEta μ_d β α η₁ M (n + 3) =
      capByRatioFour
        (min ((4 / 3) * adaptiveEta μ_d β α η₁ M (n + 2))
          (((adaptiveTau μ_d β α η₁ M (n + 1) + μ_d) / adaptiveTau μ_d β α η₁ M (n + 2)) *
            adaptiveEta μ_d β α η₁ M (n + 2)))
        (adaptiveTau μ_d β α η₁ M (n + 2) / μ_d) (M (n + 2)) := rfl

/-- Step-`t + 3` recurrence equation for `adaptiveTau`. -/
theorem adaptiveTau_add_three (μ_d β α η₁ : ℝ) (M : ℕ → ℝ) (n : ℕ) :
    adaptiveTau μ_d β α η₁ M (n + 3) =
      adaptiveTau μ_d β α η₁ M (n + 2) +
        (μ_d / 2) * (α + (1 - α) * adaptiveEta μ_d β α η₁ M (n + 3) *
          (4 * μ_d * M (n + 2) / adaptiveTau μ_d β α η₁ M (n + 2))) := rfl

/-- Base value of `adaptiveMaxEst` at `t = 0`. -/
@[simp, grind =]
theorem adaptiveMaxEst_zero (β η₁ : ℝ) (M : ℕ → ℝ) :
    adaptiveMaxEst β η₁ M 0 = 1 / (4 * (1 - β) * η₁) := by
  simp [adaptiveMaxEst]

/-- Recurrence `adaptiveMaxEst β η₁ M (t + 1) = max (adaptiveMaxEst β η₁ M t) (M (t + 1))`. -/
theorem adaptiveMaxEst_succ (β η₁ : ℝ) (M : ℕ → ℝ) (t : ℕ) :
    adaptiveMaxEst β η₁ M (t + 1) = max (adaptiveMaxEst β η₁ M t) (M (t + 1)) := by
  rw [adaptiveMaxEst, adaptiveMaxEst]
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext s; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hnot : t + 1 ∉ Finset.Icc 1 t := by simp
  rw [hIcc, Finset.fold_insert hnot, max_comm]

/-- Monotonicity of `adaptiveMaxEst` in `t`. -/
theorem adaptiveMaxEst_mono (β η₁ : ℝ) (M : ℕ → ℝ) : Monotone (adaptiveMaxEst β η₁ M) :=
  monotone_nat_of_le_succ fun t ↦ by rw [adaptiveMaxEst_succ]; exact le_max_left _ _

/-- Base lower bound `1 / (4 * (1 - β) * η₁) ≤ adaptiveMaxEst β η₁ M t`. -/
theorem inv_four_le_adaptiveMaxEst (β η₁ : ℝ) (M : ℕ → ℝ) (t : ℕ) :
    1 / (4 * (1 - β) * η₁) ≤ adaptiveMaxEst β η₁ M t := by
  simpa using adaptiveMaxEst_mono β η₁ M (Nat.zero_le t)

/-- Index upper bound `M i ≤ adaptiveMaxEst β η₁ M t` for `1 ≤ i ≤ t`. -/
theorem le_adaptiveMaxEst (β η₁ : ℝ) (M : ℕ → ℝ) {i t : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) :
    M i ≤ adaptiveMaxEst β η₁ M t := by
  have hmem : i ∈ Finset.Icc 1 t := Finset.mem_Icc.2 ⟨hi, hit⟩
  have h1 : M i ≤ M i ⊔ adaptiveMaxEst β η₁ M t := le_max_left _ _
  have h2 : M i ⊔ adaptiveMaxEst β η₁ M t = adaptiveMaxEst β η₁ M t := by
    have hfold : max (M i) ((Finset.Icc 1 t).fold max (1 / (4 * (1 - β) * η₁)) M) =
        (insert i (Finset.Icc 1 t)).fold max (1 / (4 * (1 - β) * η₁)) M :=
      (Finset.fold_insert_idem (op := max) (b := 1 / (4 * (1 - β) * η₁)) (f := M)
        (s := Finset.Icc 1 t) (a := i)).symm
    rw [adaptiveMaxEst, hfold, Finset.insert_eq_of_mem hmem]
  linarith

/-- Positivity of `adaptiveMaxEst β η₁ M t` when `β < 1` and `0 < η₁`. -/
theorem adaptiveMaxEst_pos {β η₁ : ℝ} (hβ1 : β < 1) (hη₁ : 0 < η₁) (M : ℕ → ℝ) (t : ℕ) :
    0 < adaptiveMaxEst β η₁ M t :=
  lt_of_lt_of_le (by positivity [show 0 < 1 - β by linarith]) (inv_four_le_adaptiveMaxEst β η₁ M t)

/-- The parameter condition `β ≤ 1 - √6 / 3` implies `2 * (1 - β) ^ 2 ≥ 4 / 3`. -/
theorem four_thirds_le_two_mul_one_sub_sq {β : ℝ} (hβ : β ≤ 1 - Real.sqrt 6 / 3) :
    4 / 3 ≤ 2 * (1 - β) ^ 2 := by
  have h1β : Real.sqrt 6 / 3 ≤ 1 - β := by linarith
  have hsq : (Real.sqrt 6 / 3) ^ 2 ≤ (1 - β) ^ 2 := by nlinarith [Real.sqrt_nonneg 6]
  rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
  linarith

/-- Joint positivity and step-condition satisfaction for `adaptiveEta` and `adaptiveTau`:
for `t ≥ 1`, `0 < adaptiveEta ... t`, and for `t ≥ 2`, `μ_d ≤ adaptiveTau ... t` and
`adaptiveTau ... t ≤ adaptiveTau ... (t - 1) + μ_d / 2` (for `t ≥ 3`) and
`adaptiveTau ... t ≤ (t : ℝ) * μ_d / 2`. -/
theorem adaptive_pos_and_tau_bounds {μ_d β α η₁ : ℝ} {M : ℕ → ℝ}
    (hμ : 0 < μ_d) (hβ1 : β < 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hη₁ : 0 < η₁) (hM : ∀ t, 0 ≤ M t) :
    (∀ t ≥ 1, 0 < adaptiveEta μ_d β α η₁ M t) ∧
    (∀ t ≥ 2, μ_d ≤ adaptiveTau μ_d β α η₁ M t ∧
      adaptiveTau μ_d β α η₁ M t ≤ (t : ℝ) * μ_d / 2) ∧
    (∀ t ≥ 3, adaptiveTau μ_d β α η₁ M t ≤ adaptiveTau μ_d β α η₁ M (t - 1) + μ_d / 2 ∧
      4 * μ_d * M (t - 1) * adaptiveEta μ_d β α η₁ M t ≤ adaptiveTau μ_d β α η₁ M (t - 1)) := by
  have h2 : 0 < adaptiveEta μ_d β α η₁ M 2 := by
    rw [adaptiveEta_two, capByInvFour_def]
    exact capByRatioFour_pos (mul_pos (by linarith) hη₁) zero_lt_one (hM 1)
  have h3_ind : ∀ n : ℕ, 0 < adaptiveEta μ_d β α η₁ M (n + 2) ∧
      μ_d ≤ adaptiveTau μ_d β α η₁ M (n + 2) ∧
      adaptiveTau μ_d β α η₁ M (n + 2) ≤ ((n + 2 : ℕ) : ℝ) * μ_d / 2 ∧
      (1 ≤ n →
        adaptiveTau μ_d β α η₁ M (n + 2) ≤ adaptiveTau μ_d β α η₁ M (n + 1) + μ_d / 2 ∧
        4 * μ_d * M (n + 1) * adaptiveEta μ_d β α η₁ M (n + 2) ≤
          adaptiveTau μ_d β α η₁ M (n + 1)) ∧
      0 ≤ adaptiveTau μ_d β α η₁ M (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨h2, by simp, ?_, fun h ↦ absurd h (by norm_num), by simp⟩
      rw [adaptiveTau_two]
      push_cast; linarith
    | succ m ih =>
      obtain ⟨ihη, ihτ_lo, ihτ_hi, _, _ihτ_prev_nn⟩ := ih
      have hτ_prev_pos : 0 < adaptiveTau μ_d β α η₁ M (m + 2) := lt_of_lt_of_le hμ ihτ_lo
      have hτ_prev2_nn : 0 ≤ adaptiveTau μ_d β α η₁ M (m + 1) := by
        cases m with
        | zero => simp
        | succ m' => exact _ihτ_prev_nn
      have hratio_pos : 0 < (adaptiveTau μ_d β α η₁ M (m + 1) + μ_d) /
          adaptiveTau μ_d β α η₁ M (m + 2) := by positivity
      have hbound_pos : 0 < min ((4 / 3) * adaptiveEta μ_d β α η₁ M (m + 2))
          (((adaptiveTau μ_d β α η₁ M (m + 1) + μ_d) / adaptiveTau μ_d β α η₁ M (m + 2)) *
            adaptiveEta μ_d β α η₁ M (m + 2)) :=
        lt_min (mul_pos (by norm_num) ihη) (mul_pos hratio_pos ihη)
      have hη_succ : 0 < adaptiveEta μ_d β α η₁ M (m + 3) := by
        rw [adaptiveEta_add_three]
        exact capByRatioFour_pos hbound_pos (div_pos hτ_prev_pos hμ) (hM (m + 2))
      have hcap : 4 * M (m + 2) * adaptiveEta μ_d β α η₁ M (m + 3) ≤
          adaptiveTau μ_d β α η₁ M (m + 2) / μ_d := by
        rw [adaptiveEta_add_three]
        exact four_mul_denom_mul_capByRatioFour_le (div_pos hτ_prev_pos hμ).le (hM (m + 2))
      have hcap_mul : 4 * μ_d * M (m + 2) * adaptiveEta μ_d β α η₁ M (m + 3) ≤
          adaptiveTau μ_d β α η₁ M (m + 2) := by
        have h1 := (le_div_iff₀ hμ).1 hcap
        linarith
      have hratio_le1 : adaptiveEta μ_d β α η₁ M (m + 3) *
          (4 * μ_d * M (m + 2) / adaptiveTau μ_d β α η₁ M (m + 2)) ≤ 1 := by
        rw [mul_div_assoc', div_le_one hτ_prev_pos]
        linarith
      have hratio_nn : 0 ≤ adaptiveEta μ_d β α η₁ M (m + 3) *
          (4 * μ_d * M (m + 2) / adaptiveTau μ_d β α η₁ M (m + 2)) := by
        have := hM (m + 2); positivity
      have h1α : 0 ≤ 1 - α := sub_nonneg.2 hα1
      have hprod_le1 : (1 - α) * (adaptiveEta μ_d β α η₁ M (m + 3) *
          (4 * μ_d * M (m + 2) / adaptiveTau μ_d β α η₁ M (m + 2))) ≤ 1 - α :=
        mul_le_of_le_one_right h1α hratio_le1
      have hprod_nn : 0 ≤ (1 - α) * (adaptiveEta μ_d β α η₁ M (m + 3) *
          (4 * μ_d * M (m + 2) / adaptiveTau μ_d β α η₁ M (m + 2))) :=
        mul_nonneg h1α hratio_nn
      have hstep_le : adaptiveTau μ_d β α η₁ M (m + 3) ≤
          adaptiveTau μ_d β α η₁ M (m + 2) + μ_d / 2 := by
        rw [adaptiveTau_add_three]
        have hbr : α + (1 - α) * (adaptiveEta μ_d β α η₁ M (m + 3) *
            (4 * μ_d * M (m + 2) / adaptiveTau μ_d β α η₁ M (m + 2))) ≤ 1 := by
          linarith
        have hbr' : α + (1 - α) * adaptiveEta μ_d β α η₁ M (m + 3) *
            (4 * μ_d * M (m + 2) / adaptiveTau μ_d β α η₁ M (m + 2)) ≤ 1 := by
          linarith
        nlinarith
      have hstep_ge : adaptiveTau μ_d β α η₁ M (m + 2) + (μ_d / 2) * α ≤
          adaptiveTau μ_d β α η₁ M (m + 3) := by
        rw [adaptiveTau_add_three]
        have hbr' : α ≤ α + (1 - α) * adaptiveEta μ_d β α η₁ M (m + 3) *
            (4 * μ_d * M (m + 2) / adaptiveTau μ_d β α η₁ M (m + 2)) := by
          linarith
        nlinarith
      refine ⟨hη_succ, by nlinarith, ?_, fun _ ↦ ⟨hstep_le, hcap_mul⟩, hτ_prev_pos.le⟩
      push_cast at ihτ_hi ⊢
      linarith
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases eq_or_lt_of_le ht with rfl | ht2
    · simpa using hη₁
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht2
      exact (h3_ind n).1
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact ⟨(h3_ind n).2.1, (h3_ind n).2.2.1⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact (h3_ind (n + 1)).2.2.2.1 (Nat.succ_le_succ (Nat.zero_le n))

/-- Lower bound `adaptiveTau μ_d β α η₁ M t ≥ μ_d + α * ((t : ℝ) - 2) * μ_d / 2` for `t ≥ 2`. -/
theorem adaptiveTau_ge {μ_d β α η₁ : ℝ} {M : ℕ → ℝ}
    (hμ : 0 < μ_d) (hβ1 : β < 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hη₁ : 0 < η₁) (hM : ∀ t, 0 ≤ M t) :
    ∀ t : ℕ, 2 ≤ t → μ_d + α * ((t : ℝ) - 2) * μ_d / 2 ≤ adaptiveTau μ_d β α η₁ M t := by
  have hpos := adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hM
  intro t (ht : 2 ≤ t)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction n with
  | zero => simp
  | succ m ih =>
    have hη_succ := hpos.1 (m + 3) (by omega)
    have hτ_prev := (hpos.2.1 (m + 2) (by omega)).1
    have hτ_pos : 0 < adaptiveTau μ_d β α η₁ M (m + 2) := lt_of_lt_of_le hμ hτ_prev
    have hratio_nn : 0 ≤ adaptiveEta μ_d β α η₁ M (m + 3) *
        (4 * μ_d * M (m + 2) / adaptiveTau μ_d β α η₁ M (m + 2)) := by
      have := hM (m + 2); positivity
    have hstep : adaptiveTau μ_d β α η₁ M (m + 2) + α * μ_d / 2 ≤
        adaptiveTau μ_d β α η₁ M (m + 3) := by
      rw [adaptiveTau_add_three]
      have h1α : 0 ≤ 1 - α := sub_nonneg.2 hα1
      have hmul_nn : 0 ≤ (1 - α) * (adaptiveEta μ_d β α η₁ M (m + 3) *
          (4 * μ_d * M (m + 2) / adaptiveTau μ_d β α η₁ M (m + 2))) := mul_nonneg h1α hratio_nn
      nlinarith
    have ih' : μ_d + α * (((m + 2 : ℕ) : ℝ) - 2) * μ_d / 2 ≤ adaptiveTau μ_d β α η₁ M (m + 2) :=
      ih (by omega)
    change μ_d + α * (((m + 1 + 2 : ℕ) : ℝ) - 2) * μ_d / 2 ≤
      adaptiveTau μ_d β α η₁ M (m + 3)
    push_cast at ih' ⊢
    linarith

/-- Ratio lower bound `(adaptiveTau ... (t - 1) + μ_d) / adaptiveTau ... t ≥ ((t : ℝ) + 1) / t`
for `t ≥ 3`. -/
theorem adaptiveTau_ratio_ge {μ_d β α η₁ : ℝ} {M : ℕ → ℝ}
    (hμ : 0 < μ_d) (hβ1 : β < 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hη₁ : 0 < η₁) (hM : ∀ t, 0 ≤ M t) {t : ℕ} (ht : 3 ≤ t) :
    ((t : ℝ) + 1) / (t : ℝ) ≤
      (adaptiveTau μ_d β α η₁ M (t - 1) + μ_d) / adaptiveTau μ_d β α η₁ M t := by
  have hbounds := adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hM
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hτ_pos : 0 < adaptiveTau μ_d β α η₁ M t :=
    lt_of_lt_of_le hμ (hbounds.2.1 t (by omega)).1
  have hτ_hi : adaptiveTau μ_d β α η₁ M t ≤ (t : ℝ) * μ_d / 2 :=
    (hbounds.2.1 t (by omega)).2
  have hτ_step : adaptiveTau μ_d β α η₁ M t ≤ adaptiveTau μ_d β α η₁ M (t - 1) + μ_d / 2 :=
    (hbounds.2.2 t ht).1
  have h1 : (adaptiveTau μ_d β α η₁ M t + μ_d / 2) / adaptiveTau μ_d β α η₁ M t ≤
      (adaptiveTau μ_d β α η₁ M (t - 1) + μ_d) / adaptiveTau μ_d β α η₁ M t :=
    div_le_div_of_nonneg_right (by linarith) hτ_pos.le
  refine le_trans ?_ h1
  rw [div_le_div_iff₀ ht_pos hτ_pos]
  nlinarith

/-- Verification of all general primal-dual stepsize conditions for the unified adaptive stepsize
policy. -/
theorem adaptive_satisfies_step_conditions {μ_d β α η₁ : ℝ} {M : ℕ → ℝ}
    (hμ : 0 < μ_d) (hβ_le : β ≤ 1 - Real.sqrt 6 / 3) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hη₁ : 0 < η₁) (hM : ∀ t, 0 ≤ M t) :
    adaptiveTau μ_d β α η₁ M 1 = 0 ∧
    adaptiveEta μ_d β α η₁ M 2 ≤ (1 - β) * adaptiveEta μ_d β α η₁ M 1 ∧
    4 * M 1 * adaptiveEta μ_d β α η₁ M 2 ≤ 1 ∧
    (∀ t ≥ 3,
      adaptiveEta μ_d β α η₁ M t ≤ 2 * (1 - β) ^ 2 * adaptiveEta μ_d β α η₁ M (t - 1) ∧
      adaptiveEta μ_d β α η₁ M t ≤
        ((adaptiveTau μ_d β α η₁ M (t - 2) + μ_d) / adaptiveTau μ_d β α η₁ M (t - 1)) *
          adaptiveEta μ_d β α η₁ M (t - 1) ∧
      4 * μ_d * M (t - 1) * adaptiveEta μ_d β α η₁ M t ≤ adaptiveTau μ_d β α η₁ M (t - 1)) := by
  have hsqrt6 : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)
  have hβ1 : β < 1 := lt_of_le_of_lt hβ_le (by linarith)
  have h43 : 4 / 3 ≤ 2 * (1 - β) ^ 2 := four_thirds_le_two_mul_one_sub_sq hβ_le
  have hbounds := adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hM
  refine ⟨rfl, ?_, ?_, fun t ht ↦ ?_⟩
  · rw [adaptiveEta_two, adaptiveEta_one, capByInvFour_def]
    exact capByRatioFour_le_left _ _ _
  · rw [adaptiveEta_two, capByInvFour_def]
    exact four_mul_denom_mul_capByRatioFour_le zero_le_one (hM 1)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have hη_prev_nn : 0 ≤ adaptiveEta μ_d β α η₁ M (n + 2) := (hbounds.1 (n + 2) (by omega)).le
    have hcap := capByRatioFour_le_left
      (min ((4 / 3) * adaptiveEta μ_d β α η₁ M (n + 2))
        (((adaptiveTau μ_d β α η₁ M (n + 1) + μ_d) / adaptiveTau μ_d β α η₁ M (n + 2)) *
          adaptiveEta μ_d β α η₁ M (n + 2)))
      (adaptiveTau μ_d β α η₁ M (n + 2) / μ_d) (M (n + 2))
    rw [← adaptiveEta_add_three] at hcap
    have h1 : adaptiveEta μ_d β α η₁ M (n + 3) ≤ (4 / 3) * adaptiveEta μ_d β α η₁ M (n + 2) :=
      hcap.trans (min_le_left _ _)
    have h2 : adaptiveEta μ_d β α η₁ M (n + 3) ≤
        ((adaptiveTau μ_d β α η₁ M (n + 1) + μ_d) / adaptiveTau μ_d β α η₁ M (n + 2)) *
          adaptiveEta μ_d β α η₁ M (n + 2) :=
      hcap.trans (min_le_right _ _)
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right h43 hη_prev_nn), h2,
      (hbounds.2.2 (n + 3) (by omega)).2⟩

private lemma adaptiveEta_ge_from_three {μ_d β α η₁ : ℝ} {M : ℕ → ℝ}
    (hμ : 0 < μ_d) (hβ1 : β < 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hη₁ : 0 < η₁) (hM : ∀ t, 0 ≤ M t)
    (hbase3 : 1 / (4 * adaptiveMaxEst β η₁ M 2) ≤ adaptiveEta μ_d β α η₁ M 3) :
    ∀ k : ℕ,
      (3 + α * (((k + 3 : ℕ) : ℝ) - 3)) / (12 * adaptiveMaxEst β η₁ M (k + 2)) ≤
        adaptiveEta μ_d β α η₁ M (k + 3) := by
  have hMhat_pos : ∀ j, 0 < adaptiveMaxEst β η₁ M j := adaptiveMaxEst_pos hβ1 hη₁ M
  intro k
  induction k with
  | zero =>
    refine le_trans ?_ hbase3
    rw [div_le_div_iff₀ (by positivity [hMhat_pos 2]) (by positivity [hMhat_pos 2])]
    push_cast; linarith [hMhat_pos 2]
  | succ m ihm =>
    set t' : ℕ := m + 3
    have ht'_ge3 : 3 ≤ t' := by omega
    have hih' : (3 + α * ((t' : ℝ) - 3)) / (12 * adaptiveMaxEst β η₁ M (t' - 1)) ≤
        adaptiveEta μ_d β α η₁ M t' := ihm
    have hηt'_nn : 0 ≤ adaptiveEta μ_d β α η₁ M t' :=
      (adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hM).1 t' (by omega) |>.le
    have hτ_ratio := adaptiveTau_ratio_ge hμ hβ1 hα0 hα1 hη₁ hM ht'_ge3
    have ht'_43 : ((t' : ℝ) + 1) / (t' : ℝ) ≤ 4 / 3 := by
      have ht'_real : (3 : ℝ) ≤ (t' : ℝ) := by exact_mod_cast ht'_ge3
      rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 3)]
      linarith
    have hmin_ratio : ((t' : ℝ) + 1) / (t' : ℝ) * adaptiveEta μ_d β α η₁ M t' ≤
        min ((4 / 3) * adaptiveEta μ_d β α η₁ M t')
          (((adaptiveTau μ_d β α η₁ M (t' - 1) + μ_d) / adaptiveTau μ_d β α η₁ M t') *
            adaptiveEta μ_d β α η₁ M t') :=
      le_min (mul_le_mul_of_nonneg_right ht'_43 hηt'_nn)
        (mul_le_mul_of_nonneg_right hτ_ratio hηt'_nn)
    have hnum_step : 3 + α * ((t' : ℝ) - 2) ≤
        (((t' : ℝ) + 1) / (t' : ℝ)) * (3 + α * ((t' : ℝ) - 3)) := by
      have ht'_real : (3 : ℝ) ≤ (t' : ℝ) := by exact_mod_cast ht'_ge3
      have ht'_pos : (0 : ℝ) < (t' : ℝ) := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ ht'_pos]
      nlinarith
    have hleft_branch : (3 + α * (((t' + 1 : ℕ) : ℝ) - 3)) /
        (12 * adaptiveMaxEst β η₁ M t') ≤
        min ((4 / 3) * adaptiveEta μ_d β α η₁ M t')
          (((adaptiveTau μ_d β α η₁ M (t' - 1) + μ_d) / adaptiveTau μ_d β α η₁ M t') *
            adaptiveEta μ_d β α η₁ M t') := by
      refine le_trans ?_ hmin_ratio
      have hmono' : adaptiveMaxEst β η₁ M (t' - 1) ≤ adaptiveMaxEst β η₁ M t' :=
        adaptiveMaxEst_mono β η₁ M (Nat.sub_le t' 1)
      have hstep_div : (3 + α * ((t' : ℝ) - 2)) / (12 * adaptiveMaxEst β η₁ M t') ≤
          (((t' : ℝ) + 1) / (t' : ℝ)) *
            ((3 + α * ((t' : ℝ) - 3)) / (12 * adaptiveMaxEst β η₁ M (t' - 1))) := by
        have hpos_m : 0 < 12 * adaptiveMaxEst β η₁ M (t' - 1) := by positivity [hMhat_pos (t' - 1)]
        calc (3 + α * ((t' : ℝ) - 2)) / (12 * adaptiveMaxEst β η₁ M t')
            ≤ (((t' : ℝ) + 1) / (t' : ℝ) * (3 + α * ((t' : ℝ) - 3))) /
                (12 * adaptiveMaxEst β η₁ M t') :=
              div_le_div_of_nonneg_right hnum_step (by positivity [hMhat_pos t'])
          _ = ((t' : ℝ) + 1) / (t' : ℝ) *
                ((3 + α * ((t' : ℝ) - 3)) / (12 * adaptiveMaxEst β η₁ M t')) := by ring
          _ ≤ ((t' : ℝ) + 1) / (t' : ℝ) *
                ((3 + α * ((t' : ℝ) - 3)) / (12 * adaptiveMaxEst β η₁ M (t' - 1))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine div_le_div_of_nonneg_left ?_ hpos_m (by linarith)
              have ht'_real : (3 : ℝ) ≤ (t' : ℝ) := by exact_mod_cast ht'_ge3
              nlinarith
      push_cast
      refine (le_trans (by ring_nf; exact le_rfl) hstep_div).trans ?_
      exact mul_le_mul_of_nonneg_left hih' (by positivity)
    have hτt' : 1 + α * ((t' : ℝ) - 2) / 2 ≤ adaptiveTau μ_d β α η₁ M t' / μ_d := by
      have hge := adaptiveTau_ge hμ hβ1 hα0 hα1 hη₁ hM t' (by omega)
      rw [le_div_iff₀ hμ]
      linarith
    have hright_branch : (3 + α * (((t' + 1 : ℕ) : ℝ) - 3)) /
        (12 * adaptiveMaxEst β η₁ M t') ≤
        (adaptiveTau μ_d β α η₁ M t' / μ_d) / (4 * adaptiveMaxEst β η₁ M t') := by
      rw [div_le_div_iff₀ (by positivity [hMhat_pos t']) (by positivity [hMhat_pos t'])]
      have ht'_real : (3 : ℝ) ≤ (t' : ℝ) := by exact_mod_cast ht'_ge3
      push_cast
      have hpoly : 3 + α * ((t' : ℝ) + 1 - 3) ≤ 3 * (1 + α * ((t' : ℝ) - 2) / 2) := by
        nlinarith
      have hscale : (3 + α * ((t' : ℝ) + 1 - 3)) * (4 * adaptiveMaxEst β η₁ M t') ≤
          (3 * (adaptiveTau μ_d β α η₁ M t' / μ_d)) * (4 * adaptiveMaxEst β η₁ M t') :=
        mul_le_mul_of_nonneg_right (hpoly.trans (by linarith)) (by positivity [hMhat_pos t'])
      linarith
    have hτ_div_pos : 0 < adaptiveTau μ_d β α η₁ M t' / μ_d := by
      have := (adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hM).2.1 t' (by omega) |>.1
      exact div_pos (lt_of_lt_of_le hμ this) hμ
    have heta_eq : adaptiveEta μ_d β α η₁ M (m + 1 + 3) =
        capByRatioFour
          (min ((4 / 3) * adaptiveEta μ_d β α η₁ M t')
            (((adaptiveTau μ_d β α η₁ M (t' - 1) + μ_d) / adaptiveTau μ_d β α η₁ M t') *
              adaptiveEta μ_d β α η₁ M t'))
          (adaptiveTau μ_d β α η₁ M t' / μ_d) (M t') := by
      rw [adaptiveEta_add_three]; rfl
    change (3 + α * (((t' + 1 : ℕ) : ℝ) - 3)) / (12 * adaptiveMaxEst β η₁ M t') ≤
      adaptiveEta μ_d β α η₁ M (m + 1 + 3)
    rw [heta_eq]
    exact capByRatioFour_ge_of_le hleft_branch hτ_div_pos (hM t') hright_branch
      (le_adaptiveMaxEst β η₁ M (by omega) le_rfl)

/-- Core inductive lower bound on the adaptive stepsize: for all `t ≥ 2`,
`adaptiveEta μ_d β α η₁ M t ≥ (3 + α * ((t : ℝ) - 3)) / (12 * adaptiveMaxEst β η₁ M (t - 1))`. -/
theorem adaptiveEta_ge {μ_d β α η₁ : ℝ} {M : ℕ → ℝ}
    (hμ : 0 < μ_d) (hβ1 : β < 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hη₁ : 0 < η₁) (hM : ∀ t, 0 ≤ M t) :
    ∀ t : ℕ, 2 ≤ t →
      (3 + α * ((t : ℝ) - 3)) / (12 * adaptiveMaxEst β η₁ M (t - 1)) ≤
        adaptiveEta μ_d β α η₁ M t := by
  have hMhat_pos : ∀ k, 0 < adaptiveMaxEst β η₁ M k := adaptiveMaxEst_pos hβ1 hη₁ M
  have hbase2 : 1 / (4 * adaptiveMaxEst β η₁ M 1) ≤ adaptiveEta μ_d β α η₁ M 2 := by
    rw [adaptiveEta_two, capByInvFour_def]
    refine capByRatioFour_ge_of_le ?_ zero_lt_one (hM 1) le_rfl
      (le_adaptiveMaxEst β η₁ M le_rfl le_rfl)
    have hinv := inv_four_le_adaptiveMaxEst β η₁ M 1
    rw [div_le_iff₀ (mul_pos (by norm_num) (hMhat_pos 1))]
    have hpos1 : 0 < 4 * (1 - β) * η₁ := by positivity [show 0 < 1 - β by linarith]
    have hmul := (div_le_iff₀ hpos1).1 hinv
    linarith
  have hbase3 : 1 / (4 * adaptiveMaxEst β η₁ M 2) ≤ adaptiveEta μ_d β α η₁ M 3 := by
    have hbound3 : 1 / (4 * adaptiveMaxEst β η₁ M 2) ≤
        min ((4 / 3) * adaptiveEta μ_d β α η₁ M 2)
          (((adaptiveTau μ_d β α η₁ M 1 + μ_d) / adaptiveTau μ_d β α η₁ M 2) *
            adaptiveEta μ_d β α η₁ M 2) := by
      have hmono : adaptiveMaxEst β η₁ M 1 ≤ adaptiveMaxEst β η₁ M 2 :=
        adaptiveMaxEst_mono β η₁ M (by omega)
      have h1div : 1 / (4 * adaptiveMaxEst β η₁ M 2) ≤ 1 / (4 * adaptiveMaxEst β η₁ M 1) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity [hMhat_pos 1]) (by linarith)
      have h2' : 1 / (4 * adaptiveMaxEst β η₁ M 2) ≤ adaptiveEta μ_d β α η₁ M 2 :=
        h1div.trans hbase2
      have hτeq : (adaptiveTau μ_d β α η₁ M 1 + μ_d) / adaptiveTau μ_d β α η₁ M 2 = 1 := by
        simp [div_self hμ.ne']
      rw [hτeq, one_mul]
      have hpos2 : 0 < 1 / (4 * adaptiveMaxEst β η₁ M 2) := by positivity [hMhat_pos 2]
      exact le_min (by linarith) h2'
    change 1 / (4 * adaptiveMaxEst β η₁ M 2) ≤ adaptiveEta μ_d β α η₁ M (0 + 3)
    rw [adaptiveEta_add_three]
    have hratio : adaptiveTau μ_d β α η₁ M 2 / μ_d = 1 := by simp [div_self hμ.ne']
    rw [hratio]
    exact capByRatioFour_ge_of_le hbound3 zero_lt_one (hM 2) le_rfl
      (le_adaptiveMaxEst β η₁ M (by norm_num) (by norm_num))
  intro t (ht : 2 ≤ t)
  rcases eq_or_lt_of_le ht with rfl | ht3
  · refine le_trans ?_ hbase2
    rw [show (2 - 1 : ℕ) = 1 from rfl, div_le_div_iff₀ (by positivity [hMhat_pos 1])
      (by positivity [hMhat_pos 1])]
    push_cast
    nlinarith [hMhat_pos 1]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht3
    have hge := adaptiveEta_ge_from_three hμ hβ1 hα0 hα1 hη₁ hM hbase3 k
    simpa [Nat.add_sub_cancel] using hge

/-- Closed-form sum `\sum_{t=1}^k (3 + α * ((t : ℝ) - 2)) = (6 * k + α * k * (k - 3)) / 2`. -/
theorem sum_three_add_alpha_mul (α : ℝ) (k : ℕ) :
    ∑ t ∈ Finset.Icc 1 k, (3 + α * ((t : ℝ) - 2)) =
      (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)) / 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih]
    push_cast
    ring

/-- Cumulative shifted step-size lower bound for the unified adaptive stepsize policy:
`shiftedStepSum (adaptiveEta μ_d β α η₁ M) k ≥ (6k + αk(k - 3)) / (24 * adaptiveMaxEst β η₁ M k)`.
-/
theorem shiftedStepSum_adaptiveEta_ge {μ_d β α η₁ : ℝ} {M : ℕ → ℝ}
    (hμ : 0 < μ_d) (hβ1 : β < 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hη₁ : 0 < η₁) (hM : ∀ t, 0 ≤ M t) (k : ℕ) :
    (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)) / (24 * adaptiveMaxEst β η₁ M k) ≤
      shiftedStepSum (adaptiveEta μ_d β α η₁ M) k := by
  have hMhat_pos := adaptiveMaxEst_pos hβ1 hη₁ M k
  have hterm : ∀ t ∈ Finset.Icc 1 k,
      (3 + α * ((t : ℝ) - 2)) / (12 * adaptiveMaxEst β η₁ M k) ≤
        adaptiveEta μ_d β α η₁ M (t + 1) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.1 ht).1
    have htk : t ≤ k := (Finset.mem_Icc.1 ht).2
    have hge := adaptiveEta_ge hμ hβ1 hα0 hα1 hη₁ hM (t + 1) (by omega)
    have hmono : adaptiveMaxEst β η₁ M t ≤ adaptiveMaxEst β η₁ M k :=
      adaptiveMaxEst_mono β η₁ M htk
    have hnum_nn : 0 ≤ 3 + α * ((t : ℝ) - 2) := by
      have ht_real : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      nlinarith
    have hcast : ((t + 1 : ℕ) : ℝ) - 3 = (t : ℝ) - 2 := by push_cast; ring
    have hsub : (t + 1) - 1 = t := Nat.add_sub_cancel t 1
    rw [hcast, hsub] at hge
    refine le_trans ?_ hge
    exact div_le_div_of_nonneg_left hnum_nn (by positivity [adaptiveMaxEst_pos hβ1 hη₁ M t])
      (by linarith)
  have hsum_le := Finset.sum_le_sum hterm
  rw [← Finset.sum_div, sum_three_add_alpha_mul, ← shiftedStepSum_def] at hsum_le
  refine hsum_le.trans_eq' ?_
  ring

/-- Positivity of `6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)` for `k ≥ 1` and `0 < α ≤ 1`. -/
theorem six_mul_add_alpha_mul_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    0 < 6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : (k : ℝ) * ((k : ℝ) - 3) ≥ -2 * (k : ℝ) := by nlinarith
  nlinarith

/-- Dividing a nonnegative bound `0 ≤ R` by `shiftedStepSum (adaptiveEta ...) k` yields the
explicit `1 / k^2` upper bound `(24 * adaptiveMaxEst β η₁ M k / (6k + αk(k - 3))) * R`. -/
theorem div_shiftedStepSum_adaptiveEta_le {μ_d β α η₁ : ℝ} {M : ℕ → ℝ}
    (hμ : 0 < μ_d) (hβ1 : β < 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hη₁ : 0 < η₁) (hM : ∀ t, 0 ≤ M t) {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 ≤ R) :
    R / shiftedStepSum (adaptiveEta μ_d β α η₁ M) k ≤
      (24 * adaptiveMaxEst β η₁ M k / (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) * R := by
  have hMhat_pos := adaptiveMaxEst_pos hβ1 hη₁ M k
  have hden_pos := six_mul_add_alpha_mul_pos hα0 hα1 hk
  have hsum_ge := shiftedStepSum_adaptiveEta_ge hμ hβ1 hα0 hα1 hη₁ hM k
  rw [div_eq_mul_inv, mul_comm R _]
  refine mul_le_mul_of_nonneg_right ?_ hR
  calc (shiftedStepSum (adaptiveEta μ_d β α η₁ M) k)⁻¹
      ≤ ((6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)) / (24 * adaptiveMaxEst β η₁ M k))⁻¹ :=
        inv_anti₀ (div_pos hden_pos (by positivity)) hsum_ge
    _ = 24 * adaptiveMaxEst β η₁ M k / (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)) :=
        inv_div _ _

end AdaptiveStepsize


end Papers.arxiv_2410_01979
