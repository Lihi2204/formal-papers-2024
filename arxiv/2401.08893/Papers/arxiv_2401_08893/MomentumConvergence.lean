module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaan Ozkara, Can Karakus, Parameswaran
   Raman, Mingyi Hong, Shoham Sabach, Branislav Kveton, Volkan Cevher, "MADA: Meta-Adaptive
   Optimizers through hyper-gradient Descent", arXiv:2401.08893 (v3),
   https://arxiv.org/abs/2401.08893. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08893.InterpolatedConvergence
public import Papers.arxiv_2401_08893.MomentumDescent

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Convergence of AVGrad with Momentum and Intended-Domain Witness

This module formalizes the random-stopping convergence theorem for AVGrad with first-order momentum
($\beta_1 \in [0, 1)$) from Appendix B / B.2 (Theorem 3) of *MADA: Meta-Adaptive Optimizers
through hyper-gradient Descent* (`arXiv:2401.08893v3`), cross-module trajectory bridges between
the momentum and interpolated analyses at $\beta_1 = 0$, a smooth 1D counterexample to the
unadjusted prefactor $R$ when $\epsilon$ is large, and a concrete 2D trigonometric non-convex
optimization witness jointly satisfying all hypotheses of the paper's convergence theorems under
standard Lean axioms. See `README.md` (`## Formalization Notes`) for notes on Theorem 3.

## Main declarations

- `Papers.arxiv_2401_08893.avgradMomWeight`, `Papers.arxiv_2401_08893.avgradMomTildeT`,
  `Papers.arxiv_2401_08893.sum_avgradMomWeight_ge_tildeT`,
  `Papers.arxiv_2401_08893.avgradMomRandomGradSq`: random-stopping weights
  $1 - \beta_1^{T-j}$, effective horizon $\tilde{T} = T - \frac{\beta_1}{1-\beta_1}$, and
  weighted expected squared gradient norm $\mathbb{E}[\|\nabla F(x_\tau)\|^2]$.
- `Papers.arxiv_2401_08893.thm2_avgrad_momentum_repaired`,
  `Papers.arxiv_2401_08893.thm2_avgrad_momentum_of_sq_add_eps_le`: repaired non-asymptotic
  convergence rate with $R_\epsilon = \sqrt{R^2 + \epsilon(1-\beta_2)}$ and literal-$R$ rate under
  $(\nabla_i f(\omega, x))^2 + \epsilon(1-\beta_2) \le R^2$.
- `Papers.arxiv_2401_08893.avgradMomExpect_eq_expectPrefix`,
  `Papers.arxiv_2401_08893.avgradMomX_zero_beta1_eq_interpX`,
  `Papers.arxiv_2401_08893.expectPrefix_eq_integral_pi`,
  `Papers.arxiv_2401_08893.avgradMomExpect_eq_integral_pi`,
  `Papers.arxiv_2401_08893.avgradMomRandomGradSq_indep_baseline`: exact bridges identifying
  `avgradMomExpect` with `expectPrefix` and with the $T$-fold product-measure Bochner integral
  $\int \cdot \, \mathrm{d}\mu^{\otimes T}$, identifying `avgradMomX` at $\beta_1 = 0$ with
  `interpX` at $\rho = 0$, and establishing baseline-sequence independence of all horizon-$T$
  trajectory expectations.
- `Papers.arxiv_2401_08893.exists_thm2_large_eps_counterexample`,
  `Papers.arxiv_2401_08893.exists_avgrad_intended_domain_witness`: smooth 1D large-$\epsilon$
  counterexample for the unadjusted prefactor $R$ and joint 2D non-convex trigonometric
  intended-domain witness.

## Source correspondence

- Appendix B / B.2 (Theorem 3):
  `avgradMomWeight`, `avgradMomTildeT`, `sum_avgradMomWeight_ge_tildeT`,
  `avgradMomRandomGradSq`, `thm2_avgrad_momentum_repaired`,
  `thm2_avgrad_momentum_of_sq_add_eps_le`, `exists_thm2_large_eps_counterexample`.
-/

public section

namespace Papers.arxiv_2401_08893

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

/-! ### Convergence of AVGrad with Momentum -/

/-- Random-stopping weight $w_{T,j} = 1 - \beta_1^{T - j}$ on iterate $x_j$ ($0 \le j < T$). -/
noncomputable def avgradMomWeight (β₁ : ℝ) (T j : ℕ) : ℝ :=
  1 - β₁ ^ (T - j)

theorem avgradMomWeight_def (β₁ : ℝ) (T j : ℕ) :
    avgradMomWeight β₁ T j = 1 - β₁ ^ (T - j) := by rfl

@[simp, grind =]
theorem avgradMomWeight_self (β₁ : ℝ) (T : ℕ) :
    avgradMomWeight β₁ T T = 0 := by simp [avgradMomWeight]

/-- Effective horizon $\tilde{T} = T - \frac{\beta_1}{1 - \beta_1}$ for momentum parameter
  $\beta_1$. -/
noncomputable def avgradMomTildeT (β₁ : ℝ) (T : ℕ) : ℝ :=
  (T : ℝ) - β₁ / (1 - β₁)

theorem avgradMomTildeT_def (β₁ : ℝ) (T : ℕ) :
    avgradMomTildeT β₁ T = (T : ℝ) - β₁ / (1 - β₁) := by rfl

@[simp, grind =]
theorem avgradMomTildeT_zero_beta (T : ℕ) :
    avgradMomTildeT 0 T = (T : ℝ) := by simp [avgradMomTildeT]

/-- Lower bound on the total random-stopping weight: for $0 \le \beta_1 < 1$ and $T \in \mathbb{N}$,
  $\sum_{j=0}^{T-1} (1 - \beta_1^{T-j}) \ge T - \frac{\beta_1}{1 - \beta_1} = \tilde{T}$. -/
theorem sum_avgradMomWeight_ge_tildeT {β₁ : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (T : ℕ) :
    avgradMomTildeT β₁ T ≤ ∑ j ∈ Finset.range T, avgradMomWeight β₁ T j := by
  have href : ∑ j ∈ Finset.range T, β₁ ^ (T - j) = β₁ * ∑ k ∈ Finset.range T, β₁ ^ k := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ, Nat.sub_zero, mul_add, ← ih, ← pow_succ']
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.succ_sub_succ]
  have hsum_pow : ∑ j ∈ Finset.range T, β₁ ^ (T - j) ≤ β₁ / (1 - β₁) := by
    rw [href, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (sum_pow_le hβ₁₀ hβ₁₁ T) hβ₁₀
  have hsplit : ∑ j ∈ Finset.range T, avgradMomWeight β₁ T j =
      (T : ℝ) - ∑ j ∈ Finset.range T, β₁ ^ (T - j) := by
    dsimp [avgradMomWeight]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hsplit, avgradMomTildeT_def]; linarith

/-- Expected squared gradient norm $\mathbb{E}\left[\|\nabla F(x_\tau)\|^2\right]$ at the random
  stopping index $\tau \in \{0, \dots, T-1\}$ distributed proportionally to
  $1 - \beta_1^{T-j}$. -/
noncomputable def avgradMomRandomGradSq {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α ε β₁ β₂ : ℝ) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T : ℕ) (ξ : ℕ → Ξ) : ℝ :=
  (∑ j ∈ Finset.range T, avgradMomWeight β₁ T j *
      avgradMomExpect μ T (fun ξ' ↦ ‖gradF (avgradMomX x₀ α ε β₁ β₂ gradf j ξ')‖ ^ 2) ξ) /
    (∑ j ∈ Finset.range T, avgradMomWeight β₁ T j)

theorem avgradMomRandomGradSq_def {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α ε β₁ β₂ : ℝ) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T : ℕ) (ξ : ℕ → Ξ) :
    avgradMomRandomGradSq μ x₀ gradF α ε β₁ β₂ gradf T ξ =
      (∑ j ∈ Finset.range T, avgradMomWeight β₁ T j *
          avgradMomExpect μ T (fun ξ' ↦ ‖gradF (avgradMomX x₀ α ε β₁ β₂ gradf j ξ')‖ ^ 2) ξ) /
        (∑ j ∈ Finset.range T, avgradMomWeight β₁ T j) := by rfl

private theorem sum_range_sum_Icc_swap (f g : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), f k * (∑ l ∈ Finset.Icc 1 k, g l) =
      ∑ l ∈ Finset.Icc 1 m, g l * (∑ k ∈ Finset.Icc l m, f k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos m),
      mul_add, Finset.mul_sum, Finset.sum_Icc_succ_top (Nat.succ_pos m), Finset.Icc_self,
      Finset.sum_singleton, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.sum_Icc_succ_top ((Finset.mem_Icc.mp hl).2.trans (Nat.le_succ m))]; ring
    · ring

private theorem sum_range_pow_sub (β₁ : ℝ) (G : ℕ → ℝ) (T : ℕ) :
    ∑ k ∈ Finset.range (T + 1), β₁ ^ k * G (T - k) =
      ∑ j ∈ Finset.range (T + 1), β₁ ^ (T - j) * G j := by
  rw [← Finset.sum_range_reflect (fun j ↦ β₁ ^ (T - j) * G j) (T + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hlt : k < T + 1 := Finset.mem_range.mp hk
  rw [show T + 1 - 1 - k = T - k by omega, show T - (T - k) = k by omega]

private theorem mul_sum_Icc_sum_range_pow_mul (β₁ : ℝ) (G : ℕ → ℝ) (T : ℕ) :
    (1 - β₁) * ∑ t ∈ Finset.Icc 1 T, ∑ k ∈ Finset.range t, β₁ ^ k * G (t - 1 - k) =
      ∑ j ∈ Finset.range T, avgradMomWeight β₁ T j * G j := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos T), mul_add, ih, Nat.add_sub_cancel,
      sum_range_pow_sub, Finset.sum_range_succ, Finset.sum_range_succ,
      Nat.sub_self, pow_zero, one_mul, avgradMomWeight_def,
      show T + 1 - T = 1 by omega, pow_one, mul_add, Finset.mul_sum, ← add_assoc,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hlt : j < T := Finset.mem_range.mp hj
    rw [avgradMomWeight_def, avgradMomWeight_def,
      show T + 1 - j = (T - j) + 1 by omega, pow_succ']
    ring

private theorem sum_Icc_sum_range_pow_mul {β₁ : ℝ} (hβ₁ : β₁ ≠ 1) (G : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, ∑ k ∈ Finset.range t, β₁ ^ k * G (t - 1 - k) =
      (1 / (1 - β₁)) * ∑ j ∈ Finset.range T, avgradMomWeight β₁ T j * G j := by
  have h1 : 1 - β₁ ≠ 0 := sub_ne_zero.mpr hβ₁.symm
  rw [← mul_sum_Icc_sum_range_pow_mul, ← mul_assoc, one_div_mul_cancel h1, one_mul]

private theorem sum_Icc_sum_range_sub_step (f A : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 (T + 1), ∑ k ∈ Finset.range t, f k * A (t - k) =
      f 0 * (∑ τ ∈ Finset.Icc 1 (T + 1), A τ) +
        ∑ s ∈ Finset.Icc 1 T, ∑ k ∈ Finset.range s, f (k + 1) * A (s - k) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hlhs : ∑ t ∈ Finset.Icc 1 (T + 1 + 1), ∑ k ∈ Finset.range t, f k * A (t - k) =
        (∑ t ∈ Finset.Icc 1 (T + 1), ∑ k ∈ Finset.range t, f k * A (t - k)) +
          ((∑ k ∈ Finset.range (T + 1), f (k + 1) * A (T + 1 - k)) + f 0 * A (T + 1 + 1)) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ T + 1 + 1), Finset.sum_range_succ', Nat.sub_zero]
      congr 2
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.succ_sub_succ]
    rw [hlhs, ih]
    have hrhs1 : ∑ τ ∈ Finset.Icc 1 (T + 1 + 1), A τ =
        (∑ τ ∈ Finset.Icc 1 (T + 1), A τ) + A (T + 1 + 1) :=
      Finset.sum_Icc_succ_top (by omega : 1 ≤ T + 1 + 1) A
    have hrhs2 : ∑ s ∈ Finset.Icc 1 (T + 1), ∑ k ∈ Finset.range s, f (k + 1) * A (s - k) =
        (∑ s ∈ Finset.Icc 1 T, ∑ k ∈ Finset.range s, f (k + 1) * A (s - k)) +
          ∑ k ∈ Finset.range (T + 1), f (k + 1) * A (T + 1 - k) :=
      Finset.sum_Icc_succ_top (Nat.succ_pos T) _
    rw [hrhs1, hrhs2]
    ring

private theorem sum_Icc_sum_range_sub_le {f A : ℕ → ℝ}
    (hf : ∀ k, 0 ≤ f k) (hA : ∀ τ, 0 ≤ A τ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, ∑ k ∈ Finset.range t, f k * A (t - k) ≤
      (∑ k ∈ Finset.range T, f k) * (∑ τ ∈ Finset.Icc 1 T, A τ) := by
  induction T generalizing f with
  | zero => simp
  | succ T ih =>
    rw [sum_Icc_sum_range_sub_step, Finset.sum_range_succ', add_comm _ (f 0), add_mul]
    refine add_le_add le_rfl ((ih fun k ↦ hf (k + 1)).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun k _ ↦ hf (k + 1))
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos T)]
    exact le_add_of_nonneg_right (hA (T + 1))

private theorem sum_Icc_one_eq_sum_range (g : ℕ → ℝ) (s : ℕ) :
    ∑ l ∈ Finset.Icc 1 s, g l = ∑ m ∈ Finset.range s, g (m + 1) := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos s), Finset.sum_range_succ, ih]

private theorem sum_Icc_sub_telescope (Φ : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (Φ (t - 1) - Φ t) = Φ 0 - Φ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos T), ih, Nat.add_sub_cancel]; ring

private theorem thm2_sum_u_U_bounds {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℝ) {ε β₁ β₂ R : ℝ}
    {gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hε : 0 < ε) (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hgradf_meas : ∀ i, Measurable (fun p : Ξ × (Fin d → ℝ) ↦ gradf p.1 (WithLp.toLp 2 p.2) i))
    (hgradf_bound : ∀ ω x i, |gradf ω x i| ≤ R) (T : ℕ) (ξ₀ : ℕ → Ξ) :
    (∑ t ∈ Finset.Icc 1 T,
        avgradMomExpect μ T (fun ξ ↦ ‖avgradMomBigU x₀ α ε β₁ β₂ gradf t ξ‖ ^ 2) ξ₀ ≤
      (d : ℝ) * Real.log (1 + R ^ 2 * (T : ℝ) / (ε * (1 - β₂)))) ∧
    (∑ t ∈ Finset.Icc 1 T,
        avgradMomExpect μ T (fun ξ ↦ ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf t ξ‖ ^ 2) ξ₀ ≤
      ((d : ℝ) / (1 - β₁) ^ 2) * Real.log (1 + R ^ 2 * (T : ℝ) / (ε * (1 - β₂)))) := by
  let Llog : ℝ := Real.log (1 + R ^ 2 * (T : ℝ) / (ε * (1 - β₂)))
  have hsq_g : ∀ ξ i j, (avgradMomGrad x₀ α ε β₁ β₂ gradf j ξ i) ^ 2 ≤ R ^ 2 := fun ξ i j ↦ by
    cases j with
    | zero => simp only [avgradMomGrad_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]; exact sq_nonneg R
    | succ j =>
      rw [avgradMomGrad_succ, ← sq_abs (gradf _ _ _), sq, sq]
      exact mul_self_le_mul_self (abs_nonneg _) (hgradf_bound _ _ _)
  have hU_pt : ∀ ξ, ∑ t ∈ Finset.Icc 1 T, ‖avgradMomBigU x₀ α ε β₁ β₂ gradf t ξ‖ ^ 2 ≤
      (d : ℝ) * Llog := fun ξ ↦ by
    simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun _ ↦ Llog) fun i _ ↦ ?_).trans ?_
    · have hcoord : ∑ t ∈ Finset.Icc 1 T, (avgradMomBigU x₀ α ε β₁ β₂ gradf t ξ i) ^ 2 =
          ∑ t ∈ Finset.Icc 1 T, (avgradMomGrad x₀ α ε β₁ β₂ gradf t ξ i) ^ 2 /
            (ε + cumEmaSum β₂ (fun j ↦ (avgradMomGrad x₀ α ε β₁ β₂ gradf j ξ i) ^ 2) t) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [avgradMomBigU_apply, avgradMomVSum_def, div_pow,
          Real.sq_sqrt (add_nonneg hε.le (cumEmaSum_nonneg hβ₂₀ (fun _ ↦ sq_nonneg _) t))]
      rw [hcoord]
      exact sum_div_add_cumEmaSum_le_log hε hβ₂₀ hβ₂₁ (fun _ ↦ sq_nonneg _) (hsq_g ξ i) T
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hu_pt : ∀ ξ, ∑ t ∈ Finset.Icc 1 T, ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf t ξ‖ ^ 2 ≤
      ((d : ℝ) / (1 - β₁) ^ 2) * Llog := fun ξ ↦ by
    simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 / (1 - β₁) ^ 2) * Llog) fun i _ ↦ ?_).trans ?_
    · have hcoord : ∑ t ∈ Finset.Icc 1 T, (avgradMomSmallU x₀ α ε β₁ β₂ gradf t ξ i) ^ 2 =
          ∑ t ∈ Finset.Icc 1 T, (emaSum β₁ (fun j ↦ avgradMomGrad x₀ α ε β₁ β₂ gradf j ξ i) t) ^ 2 /
            (ε + cumEmaSum β₂ (fun j ↦ (avgradMomGrad x₀ α ε β₁ β₂ gradf j ξ i) ^ 2) t) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [avgradMomSmallU_apply, avgradMomM_def, avgradMomVSum_def, div_pow,
          Real.sq_sqrt (add_nonneg hε.le (cumEmaSum_nonneg hβ₂₀ (fun _ ↦ sq_nonneg _) t))]
      rw [hcoord]
      have hlem4 := lemma4_sum_sq_div_le hβ₁₀ hβ₁₁ hβ₂₀ hε
        (fun j ↦ avgradMomGrad x₀ α ε β₁ β₂ gradf j ξ i) T
      have hbT := cumEmaSum_le_div hβ₂₀ hβ₂₁ T
        (a := fun j ↦ (avgradMomGrad x₀ α ε β₁ β₂ gradf j ξ i) ^ 2) (fun j _ ↦ hsq_g ξ i j)
      have hbT_nonneg := cumEmaSum_nonneg hβ₂₀
        (fun j ↦ sq_nonneg (avgradMomGrad x₀ α ε β₁ β₂ gradf j ξ i)) T
      have hdiv_le : cumEmaSum β₂ (fun j ↦ (avgradMomGrad x₀ α ε β₁ β₂ gradf j ξ i) ^ 2) T / ε ≤
          R ^ 2 * (T : ℝ) / (ε * (1 - β₂)) := by
        rw [mul_comm ε (1 - β₂), ← div_div]; exact div_le_div_of_nonneg_right hbT hε.le
      have hlog_le : Real.log (1 +
          cumEmaSum β₂ (fun j ↦ (avgradMomGrad x₀ α ε β₁ β₂ gradf j ξ i) ^ 2) T / ε) ≤
          Llog := Real.log_le_log (by positivity) (by linarith)
      exact hlem4.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring_nf; exact le_rfl
  have hU_bm : ∀ t, IsBddMeas (fun ξ ↦ ‖avgradMomBigU x₀ α ε β₁ β₂ gradf t ξ‖ ^ 2) := fun t ↦ by
    have : (fun ξ ↦ ‖avgradMomBigU x₀ α ε β₁ β₂ gradf t ξ‖ ^ 2) =
        fun ξ ↦ ∑ i : Fin d, (avgradMomBigU x₀ α ε β₁ β₂ gradf t ξ i) ^ 2 := by
      ext ξ; simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [this]; exact IsBddMeas.sum Finset.univ fun i _ ↦
      (isBddMeas_avgradMomBigU_apply x₀ α β₁ hε hβ₂₀ hgradf_meas hgradf_bound t i).sq
  have hu_bm : ∀ t, IsBddMeas (fun ξ ↦ ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf t ξ‖ ^ 2) := fun t ↦ by
    have : (fun ξ ↦ ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf t ξ‖ ^ 2) =
        fun ξ ↦ ∑ i : Fin d, (avgradMomSmallU x₀ α ε β₁ β₂ gradf t ξ i) ^ 2 := by
      ext ξ; simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [this]; exact IsBddMeas.sum Finset.univ fun i _ ↦
      (isBddMeas_avgradMomSmallU_apply x₀ α β₁ hε hβ₂₀ hgradf_meas hgradf_bound t i).sq
  constructor
  · have hmono := condExpAfter_mono (μ := μ) 0 T
      (IsBddMeas.sum (Finset.Icc 1 T) fun t _ ↦ hU_bm t)
      (IsBddMeas.const ((d : ℝ) * Llog)) hU_pt ξ₀
    rw [condExpAfter_sum 0 T (Finset.Icc 1 T) (fun t _ ↦ hU_bm t),
      condExpAfter_const] at hmono
    simpa only [avgradMomExpect_def] using hmono
  · have hmono := condExpAfter_mono (μ := μ) 0 T
      (IsBddMeas.sum (Finset.Icc 1 T) fun t _ ↦ hu_bm t)
      (IsBddMeas.const (((d : ℝ) / (1 - β₁) ^ 2) * Llog)) hu_pt ξ₀
    rw [condExpAfter_sum 0 T (Finset.Icc 1 T) (fun t _ ↦ hu_bm t),
      condExpAfter_const] at hmono
    simpa only [avgradMomExpect_def] using hmono

private theorem thm2_one_step_smoothness_expect {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {α ε β₁ β₂ R L : ℝ}
    (hL : TauCeti.HasLipschitzGrad L F gradF)
    (hε : 0 < ε) (hβ₂₀ : 0 ≤ β₂)
    (hgradf_meas : ∀ i, Measurable (fun p : Ξ × (Fin d → ℝ) ↦ gradf p.1 (WithLp.toLp 2 p.2) i))
    (hgradf_bound : ∀ ω x i, |gradf ω x i| ≤ R)
    {t T : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) (ξ₀ : ℕ → Ξ) :
    α * ∑ i : Fin d, avgradMomExpect μ t (fun ξ ↦
        gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ) i *
          avgradMomSmallU x₀ α ε β₁ β₂ gradf t ξ i) ξ₀ ≤
      avgradMomExpect μ T (fun ξ ↦ F (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ)) ξ₀ -
        avgradMomExpect μ T (fun ξ ↦ F (avgradMomX x₀ α ε β₁ β₂ gradf t ξ)) ξ₀ +
        (α ^ 2 * L / 2) *
          avgradMomExpect μ T (fun ξ ↦ ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf t ξ‖ ^ 2) ξ₀ := by
  let Ft : (ℕ → Ξ) → ℝ := fun ξ ↦ F (avgradMomX x₀ α ε β₁ β₂ gradf t ξ)
  let Ft1 : (ℕ → Ξ) → ℝ := fun ξ ↦ F (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ)
  let Inn : (ℕ → Ξ) → ℝ := fun ξ ↦
    ∑ i : Fin d, gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ) i *
      avgradMomSmallU x₀ α ε β₁ β₂ gradf t ξ i
  let Usq : (ℕ → Ξ) → ℝ := fun ξ ↦ ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf t ξ‖ ^ 2
  have hpt : ∀ ξ, α * Inn ξ ≤ Ft1 ξ - Ft ξ + (α ^ 2 * L / 2) * Usq ξ := fun ξ ↦ by
    have hquad := hL.apply_le_add_inner_add_div_norm_sq
      (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ)
      (avgradMomX x₀ α ε β₁ β₂ gradf t ξ)
    have hdiff : avgradMomX x₀ α ε β₁ β₂ gradf t ξ -
        avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ =
        -(α • avgradMomSmallU x₀ α ε β₁ β₂ gradf t ξ) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, avgradMomX_succ,
        show t - 1 + 1 = t by omega, sub_sub_cancel_left]
    rw [hdiff, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs] at hquad
    have hinn_eq : ⟪gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ),
        avgradMomSmallU x₀ α ε β₁ β₂ gradf t ξ⟫ = Inn ξ := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hinn_eq] at hquad
    dsimp [Ft, Ft1, Usq]; linarith
  have hFt_bm : IsBddMeas Ft :=
    isBddMeas_F_avgradMomX x₀ α β₁ hL hε hβ₂₀ hgradf_meas hgradf_bound t
  have hFt1_bm : IsBddMeas Ft1 :=
    isBddMeas_F_avgradMomX x₀ α β₁ hL hε hβ₂₀ hgradf_meas hgradf_bound (t - 1)
  have hInn_bm : IsBddMeas Inn :=
    IsBddMeas.sum Finset.univ fun i _ ↦
      (isBddMeas_gradF_avgradMomX x₀ α β₁ hL hε hβ₂₀ hgradf_meas hgradf_bound (t - 1) i).mul
        (isBddMeas_avgradMomSmallU_apply x₀ α β₁ hε hβ₂₀ hgradf_meas hgradf_bound t i)
  have hUsq_bm : IsBddMeas Usq := by
    have : Usq = fun ξ ↦ ∑ i : Fin d, (avgradMomSmallU x₀ α ε β₁ β₂ gradf t ξ i) ^ 2 := by
      ext ξ; simp only [Usq, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [this]; exact IsBddMeas.sum Finset.univ fun i _ ↦
      (isBddMeas_avgradMomSmallU_apply x₀ α β₁ hε hβ₂₀ hgradf_meas hgradf_bound t i).sq
  have hmono := condExpAfter_mono (μ := μ) 0 t (hInn_bm.const_mul α)
    ((hFt1_bm.sub hFt_bm).add (hUsq_bm.const_mul (α ^ 2 * L / 2))) hpt ξ₀
  rw [condExpAfter_const_mul,
    condExpAfter_add_fn 0 t (hFt1_bm.sub hFt_bm) (hUsq_bm.const_mul (α ^ 2 * L / 2)),
    condExpAfter_sub_fn 0 t hFt1_bm hFt_bm,
    condExpAfter_const_mul,
    condExpAfter_sum 0 t Finset.univ (fun i _ ↦
      (isBddMeas_gradF_avgradMomX x₀ α β₁ hL hε hβ₂₀ hgradf_meas hgradf_bound (t - 1) i).mul
        (isBddMeas_avgradMomSmallU_apply x₀ α β₁ hε hβ₂₀ hgradf_meas hgradf_bound t i))] at hmono
  have hFt_eq : avgradMomExpect μ T Ft ξ₀ = avgradMomCondExpAfter μ 0 t Ft ξ₀ :=
    (dependsUpTo_F_avgradMomX x₀ α ε β₁ β₂ F gradf t).expect_eq_of_le htT ξ₀
  have hFt1_eq : avgradMomExpect μ T Ft1 ξ₀ = avgradMomCondExpAfter μ 0 t Ft1 ξ₀ :=
    ((dependsUpTo_F_avgradMomX x₀ α ε β₁ β₂ F gradf (t - 1)).mono (by omega)).expect_eq_of_le htT ξ₀
  have hUsq_dep : DependsUpTo t Usq := by
    have : Usq = fun ξ ↦ ∑ i : Fin d, (avgradMomSmallU x₀ α ε β₁ β₂ gradf t ξ i) ^ 2 := by
      ext ξ; simp only [Usq, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [this]
    exact DependsUpTo.sum Finset.univ fun i _ ↦
      (dependsUpTo_avgradMomSmallU_apply x₀ α ε β₁ β₂ gradf t i).comp (· ^ 2)
  have hUsq_eq : avgradMomExpect μ T Usq ξ₀ = avgradMomCondExpAfter μ 0 t Usq ξ₀ :=
    hUsq_dep.expect_eq_of_le htT ξ₀
  simp_rw [avgradMomExpect_def] at hFt1_eq hFt_eq hUsq_eq ⊢
  change α * ∑ i : Fin d, avgradMomCondExpAfter μ 0 t _ ξ₀ ≤
    avgradMomCondExpAfter μ 0 T Ft1 ξ₀ - avgradMomCondExpAfter μ 0 T Ft ξ₀ +
      (α ^ 2 * L / 2) * avgradMomCondExpAfter μ 0 T Usq ξ₀
  rw [hFt1_eq, hFt_eq, hUsq_eq]
  exact hmono

private theorem thm2_avgrad_momentum_core {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F_inf α ε β₁ β₂ R R_denom L : ℝ}
    (hL : TauCeti.HasLipschitzGrad L F gradF)
    (hF_low : ∀ x, F_inf ≤ F x)
    (hα : 0 < α) (hε : 0 < ε) (hR : 0 < R) (hR_denom : 0 < R_denom)
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hgradf_meas : ∀ i, Measurable (fun p : Ξ × (Fin d → ℝ) ↦ gradf p.1 (WithLp.toLp 2 p.2) i))
    (hgradf_unbiased : ∀ x i, ∫ ω, gradf ω x i ∂μ = gradF x i)
    (hgradf_bound : ∀ ω x i, |gradf ω x i| ≤ R)
    {T : ℕ} (hT : 0 < avgradMomTildeT β₁ T)
    (hvt_bound : ∀ t ∈ Finset.Icc 1 T, ∀ k ∈ Finset.range t, ∀ ξ i,
      ε + avgradMomVTildeSum μ x₀ α ε β₁ β₂ gradf t (k + 1) ξ i ≤
        R_denom ^ 2 * (T : ℝ) / (1 - β₂))
    (ξ₀ : ℕ → Ξ) :
    let C_core :=
      α * R_denom * L / (Real.sqrt (1 - β₂) * (1 - β₁)) +
      2 * β₁ * α ^ 2 * L ^ 2 * R_denom / (R * (1 - β₂) * (1 - β₁) ^ 3) +
      12 * R * R_denom / ((1 - β₂) * (1 - β₁))
    avgradMomRandomGradSq μ x₀ gradF α ε β₁ β₂ gradf T ξ₀ ≤
      2 * (F x₀ - F_inf) * R_denom * (1 - β₁) * Real.sqrt (T : ℝ) /
          (α * Real.sqrt (1 - β₂) * avgradMomTildeT β₁ T) +
        (d : ℝ) * Real.sqrt (T : ℝ) / avgradMomTildeT β₁ T * C_core *
          Real.log (1 + R ^ 2 * (T : ℝ) / (ε * (1 - β₂))) := by
  intro C_core
  have h1β₁ : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂₁
  have hT_pos : 0 < (T : ℝ) := by
    have : 0 ≤ β₁ / (1 - β₁) := div_nonneg hβ₁₀ h1β₁.le
    rw [avgradMomTildeT_def] at hT; linarith
  have hT_ge1 : 1 ≤ T := by
    by_contra hlt; push Not at hlt
    have hT0 : T = 0 := by omega
    subst hT0; norm_num at hT_pos
  let G : ℕ → ℝ := fun j ↦
    avgradMomExpect μ T (fun ξ ↦ ‖gradF (avgradMomX x₀ α ε β₁ β₂ gradf j ξ)‖ ^ 2) ξ₀
  let uSq : ℕ → ℝ := fun m ↦
    avgradMomExpect μ T (fun ξ ↦ ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf m ξ‖ ^ 2) ξ₀
  let USq : ℕ → ℝ := fun m ↦
    avgradMomExpect μ T (fun ξ ↦ ‖avgradMomBigU x₀ α ε β₁ β₂ gradf m ξ‖ ^ 2) ξ₀
  let Φ : ℕ → ℝ := fun m ↦
    avgradMomExpect μ T (fun ξ ↦ F (avgradMomX x₀ α ε β₁ β₂ gradf m ξ)) ξ₀
  let fB : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Icc (m + 1) (T - 1), β₁ ^ k * Real.sqrt (k : ℝ)
  let fD : ℕ → ℝ := fun k ↦ Real.sqrt ((k : ℝ) + 1) * β₁ ^ k
  have hG_nonneg : ∀ j, 0 ≤ G j := fun j ↦ by
    have hbm : IsBddMeas (fun ξ ↦ ‖gradF (avgradMomX x₀ α ε β₁ β₂ gradf j ξ)‖ ^ 2) := by
      have : (fun ξ ↦ ‖gradF (avgradMomX x₀ α ε β₁ β₂ gradf j ξ)‖ ^ 2) =
          fun ξ ↦ ∑ i : Fin d, (gradF (avgradMomX x₀ α ε β₁ β₂ gradf j ξ) i) ^ 2 := by
        ext ξ; simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      rw [this]; exact IsBddMeas.sum Finset.univ fun i _ ↦
        (isBddMeas_gradF_avgradMomX x₀ α β₁ hL hε hβ₂₀ hgradf_meas hgradf_bound j i).sq
    dsimp [G]; rw [avgradMomExpect_def]
    exact condExpAfter_nonneg 0 T hbm (fun _ ↦ sq_nonneg _) ξ₀
  have huSq_nonneg : ∀ m, 0 ≤ uSq m := fun m ↦ by
    have hbm : IsBddMeas (fun ξ ↦ ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf m ξ‖ ^ 2) := by
      have : (fun ξ ↦ ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf m ξ‖ ^ 2) =
          fun ξ ↦ ∑ i : Fin d, (avgradMomSmallU x₀ α ε β₁ β₂ gradf m ξ i) ^ 2 := by
        ext ξ; simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      rw [this]; exact IsBddMeas.sum Finset.univ fun i _ ↦
        (isBddMeas_avgradMomSmallU_apply x₀ α β₁ hε hβ₂₀ hgradf_meas hgradf_bound m i).sq
    dsimp [uSq]; rw [avgradMomExpect_def]
    exact condExpAfter_nonneg 0 T hbm (fun _ ↦ sq_nonneg _) ξ₀
  have hUSq_nonneg : ∀ m, 0 ≤ USq m := fun m ↦ by
    have hbm : IsBddMeas (fun ξ ↦ ‖avgradMomBigU x₀ α ε β₁ β₂ gradf m ξ‖ ^ 2) := by
      have : (fun ξ ↦ ‖avgradMomBigU x₀ α ε β₁ β₂ gradf m ξ‖ ^ 2) =
          fun ξ ↦ ∑ i : Fin d, (avgradMomBigU x₀ α ε β₁ β₂ gradf m ξ i) ^ 2 := by
        ext ξ; simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      rw [this]; exact IsBddMeas.sum Finset.univ fun i _ ↦
        (isBddMeas_avgradMomBigU_apply x₀ α β₁ hε hβ₂₀ hgradf_meas hgradf_bound m i).sq
    dsimp [USq]; rw [avgradMomExpect_def]
    exact condExpAfter_nonneg 0 T hbm (fun _ ↦ sq_nonneg _) ξ₀
  have hstep_t : ∀ t ∈ Finset.Icc 1 T,
      (α * Real.sqrt (1 - β₂) / (2 * R_denom * Real.sqrt (T : ℝ))) *
          ∑ k ∈ Finset.range t, β₁ ^ k * G (t - 1 - k) ≤
        (Φ (t - 1) - Φ t) + (α ^ 2 * L / 2) * uSq t +
          (α ^ 3 * L ^ 2 * Real.sqrt (1 - β₁) / (4 * R * Real.sqrt (1 - β₂))) *
            ∑ m ∈ Finset.range (t - 1), fB m * uSq (t - 1 - m) +
          (3 * α * R / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁))) *
            ∑ k ∈ Finset.range t, fD k * USq (t - k) := by
    intro t ht_mem
    rcases Finset.mem_Icc.mp ht_mem with ⟨ht1, htT⟩
    have hsm := thm2_one_step_smoothness_expect μ x₀ (α := α) (β₁ := β₁) hL hε hβ₂₀
      hgradf_meas hgradf_bound ht1 htT ξ₀
    have hlem3 := mul_le_mul_of_nonneg_left
      (lemma3_approx_descent_repaired μ x₀ α hL hε hR hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁
        hgradf_meas hgradf_unbiased hgradf_bound ht1 ξ₀) hα.le
    have hA_low : (Real.sqrt (1 - β₂) / (R_denom * Real.sqrt (T : ℝ))) *
        ∑ k ∈ Finset.range t, β₁ ^ k * G (t - 1 - k) ≤
        ∑ i : Fin d, ∑ k ∈ Finset.range t, β₁ ^ k *
          avgradMomExpect μ t (fun ξ ↦
            (gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ) i) ^ 2 /
              Real.sqrt (ε + avgradMomVTildeSum μ x₀ α ε β₁ β₂ gradf t (k + 1) ξ i)) ξ₀ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkt : k < t := Finset.mem_range.mp hk
      rw [← Finset.mul_sum, mul_left_comm _ (β₁ ^ k)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ₁₀ k)
      have hG_eq : G (t - 1 - k) =
          ∑ i : Fin d, avgradMomExpect μ t
            (fun ξ ↦ (gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ) i) ^ 2) ξ₀ := by
        dsimp [G]
        have hnorm : (fun ξ ↦ ‖gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ)‖ ^ 2) =
            fun ξ ↦ ∑ i : Fin d, (gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ) i) ^ 2 := by
          ext ξ; simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        have h1 := ((DependsUpTo.sum Finset.univ fun i _ ↦
          (dependsUpTo_gradF_avgradMomX x₀ α ε β₁ β₂ gradF gradf (t - 1 - k) i).comp
            (· ^ 2)).mono (by omega : t - 1 - k ≤ t)).expect_eq_of_le (μ := μ) htT ξ₀
        rw [hnorm, h1, avgradMomExpect_def, condExpAfter_sum 0 t Finset.univ fun i _ ↦
          (isBddMeas_gradF_avgradMomX x₀ α β₁ hL hε hβ₂₀
            hgradf_meas hgradf_bound (t - 1 - k) i).sq]
        exact Finset.sum_congr rfl fun i _ ↦ (avgradMomExpect_def _ _ _ _).symm
      rw [hG_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [avgradMomExpect_def, avgradMomExpect_def,
        ← congrFun (condExpAfter_const_mul μ 0 t _ _) ξ₀]
      have hvt_bm : IsBddMeas
          (fun ξ ↦ avgradMomVTildeSum μ x₀ α ε β₁ β₂ gradf t (k + 1) ξ i) := by
        simp_rw [avgradMomVTildeSum_def]
        exact ((isBddMeas_avgradMomTraj x₀ α β₁ hε hβ₂₀
          hgradf_meas hgradf_bound t).2.2.2 i).condExpAfter (t - (k + 1)) (k + 1)
      have hvt_nonneg : ∀ ξ, 0 ≤ avgradMomVTildeSum μ x₀ α ε β₁ β₂ gradf t (k + 1) ξ i :=
        fun ξ ↦ by
          rw [avgradMomVTildeSum_def]
          exact condExpAfter_nonneg (t - (k + 1)) (k + 1)
            ((isBddMeas_avgradMomTraj x₀ α β₁ hε hβ₂₀ hgradf_meas hgradf_bound t).2.2.2 i)
            (fun ξ' ↦ avgradMomVSum_nonneg hβ₂₀ t ξ' i) ξ
      have hG_i_bm := (isBddMeas_gradF_avgradMomX x₀ α β₁ hL hε hβ₂₀
        hgradf_meas hgradf_bound (t - 1 - k) i).sq
      have hdiv_bm : IsBddMeas (fun ξ ↦
          (gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ) i) ^ 2 /
            Real.sqrt (ε + avgradMomVTildeSum μ x₀ α ε β₁ β₂ gradf t (k + 1) ξ i)) := by
        refine hG_i_bm.div_of_ge_pos ?_ (Real.sqrt_pos.mpr hε) fun ξ ↦
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (hvt_nonneg ξ))
        exact Real.continuous_sqrt.measurable.comp (measurable_const.add hvt_bm.measurable)
      refine condExpAfter_mono (μ := μ) 0 t
        (hG_i_bm.const_mul (Real.sqrt (1 - β₂) / (R_denom * Real.sqrt (T : ℝ))))
        hdiv_bm (fun ξ ↦ ?_) ξ₀
      have hsqrt_le : Real.sqrt (ε + avgradMomVTildeSum μ x₀ α ε β₁ β₂ gradf t (k + 1) ξ i) ≤
          R_denom * Real.sqrt (T : ℝ) / Real.sqrt (1 - β₂) := by
        have h1 := Real.sqrt_le_sqrt (hvt_bound t ht_mem k hk ξ i)
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg R_denom),
          Real.sqrt_sq hR_denom.le] at h1
        exact h1
      have hsqrt_pos : 0 < Real.sqrt (ε + avgradMomVTildeSum μ x₀ α ε β₁ β₂ gradf t (k + 1) ξ i) :=
        Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hε (hvt_nonneg ξ))
      have hinv := one_div_le_one_div_of_le hsqrt_pos hsqrt_le
      rw [one_div_div] at hinv
      have hmul := mul_le_mul_of_nonneg_right hinv
        (sq_nonneg (gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ) i))
      simpa only [one_div_mul_eq_div] using hmul
    have hB_up : ∑ l ∈ Finset.Icc 1 (t - 1),
        avgradMomExpect μ t (fun ξ ↦ ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - l) ξ‖ ^ 2) ξ₀ *
          (∑ k ∈ Finset.Icc l (t - 1), β₁ ^ k * Real.sqrt (k : ℝ)) ≤
        ∑ m ∈ Finset.range (t - 1), fB m * uSq (t - 1 - m) := by
      rw [sum_Icc_one_eq_sum_range]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hdep_u : DependsUpTo t
          (fun ξ ↦ ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - (m + 1)) ξ‖ ^ 2) := by
        have : (fun ξ ↦ ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - (m + 1)) ξ‖ ^ 2) =
            fun ξ ↦ ∑ i : Fin d, (avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - (m + 1)) ξ i) ^ 2 := by
          ext ξ; simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        rw [this]
        exact (DependsUpTo.sum Finset.univ fun i _ ↦
          (dependsUpTo_avgradMomSmallU_apply x₀ α ε β₁ β₂ gradf (t - (m + 1)) i).comp
            (· ^ 2)).mono (by omega)
      have hu_eq' : avgradMomExpect μ t
          (fun ξ ↦ ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - (m + 1)) ξ‖ ^ 2) ξ₀ =
          uSq (t - 1 - m) := by
        dsimp [uSq]
        rw [show t - 1 - m = t - (m + 1) by omega, hdep_u.expect_eq_of_le htT ξ₀]
      rw [hu_eq', mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (huSq_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (by omega)) fun k _ _ ↦ by positivity
    have hD_eq : ∑ k ∈ Finset.range t, Real.sqrt ((k : ℝ) + 1) * β₁ ^ k *
        avgradMomExpect μ t (fun ξ ↦ ‖avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ‖ ^ 2) ξ₀ =
        ∑ k ∈ Finset.range t, fD k * USq (t - k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [fD, USq]
      have hdep_U : DependsUpTo t
          (fun ξ ↦ ‖avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ‖ ^ 2) := by
        have : (fun ξ ↦ ‖avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ‖ ^ 2) =
            fun ξ ↦ ∑ i : Fin d, (avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ i) ^ 2 := by
          ext ξ; simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        rw [this]
        exact (DependsUpTo.sum Finset.univ fun i _ ↦
          (dependsUpTo_avgradMomBigU_apply x₀ α ε β₁ β₂ gradf (t - k) i).comp
            (· ^ 2)).mono (by omega)
      rw [hdep_U.expect_eq_of_le htT ξ₀]
    rw [hD_eq, mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc] at hlem3
    have hA_mul := mul_le_mul_of_nonneg_left hA_low (by positivity : 0 ≤ α * (1 / 2))
    have hB_mul := mul_le_mul_of_nonneg_left hB_up
      (by positivity : 0 ≤ α * (α ^ 2 * L ^ 2 * Real.sqrt (1 - β₁) / (4 * R * Real.sqrt (1 - β₂))))
    change α * ∑ i : Fin d, avgradMomExpect μ t
        (fun ξ ↦ gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ) i *
          avgradMomSmallU x₀ α ε β₁ β₂ gradf t ξ i) ξ₀ ≤
      Φ (t - 1) - Φ t + (α ^ 2 * L / 2) * uSq t at hsm
    rw [show α * (1 / 2) * ((Real.sqrt (1 - β₂) / (R_denom * Real.sqrt (T : ℝ))) *
        ∑ k ∈ Finset.range t, β₁ ^ k * G (t - 1 - k)) =
      (α * Real.sqrt (1 - β₂) / (2 * R_denom * Real.sqrt (T : ℝ))) *
        ∑ k ∈ Finset.range t, β₁ ^ k * G (t - 1 - k) by ring] at hA_mul
    rw [show α * (α ^ 2 * L ^ 2 * Real.sqrt (1 - β₁) / (4 * R * Real.sqrt (1 - β₂))) =
      α ^ 3 * L ^ 2 * Real.sqrt (1 - β₁) / (4 * R * Real.sqrt (1 - β₂)) by ring] at hB_mul hlem3
    rw [show α * (3 * R / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁))) =
      3 * α * R / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁)) by ring] at hlem3
    linarith
  have hsum_t := Finset.sum_le_sum hstep_t
  rw [← Finset.mul_sum, sum_Icc_sum_range_pow_mul hβ₁₁.ne G T] at hsum_t
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_t
  have hPhi_bound : ∑ t ∈ Finset.Icc 1 T, (Φ (t - 1) - Φ t) ≤ F x₀ - F_inf := by
    rw [sum_Icc_sub_telescope]
    have hPhi0 : Φ 0 = F x₀ := by
      dsimp [Φ]; rw [avgradMomExpect_def]
      simpa using congrFun (condExpAfter_const μ 0 T (F x₀)) ξ₀
    have hPhiT : F_inf ≤ Φ T := by
      dsimp [Φ]; rw [avgradMomExpect_def]
      have hmono := condExpAfter_mono (μ := μ) 0 T (IsBddMeas.const F_inf)
        (isBddMeas_F_avgradMomX x₀ α β₁ hL hε hβ₂₀ hgradf_meas hgradf_bound T)
        (fun ξ ↦ hF_low _) ξ₀
      rwa [condExpAfter_const] at hmono
    linarith
  rcases thm2_sum_u_U_bounds μ x₀ α hε hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hgradf_meas hgradf_bound T ξ₀ with
    ⟨hU_sum_le, hu_sum_le⟩
  let Llog : ℝ := Real.log (1 + R ^ 2 * (T : ℝ) / (ε * (1 - β₂)))
  have hLlog_nonneg : 0 ≤ Llog := Real.log_nonneg (by
    have : 0 ≤ R ^ 2 * (T : ℝ) / (ε * (1 - β₂)) := by positivity
    linarith)
  have hD_sum_le : ∑ t ∈ Finset.Icc 1 T, ∑ k ∈ Finset.range t, fD k * USq (t - k) ≤
      (2 / ((1 - β₁) * Real.sqrt (1 - β₁))) * ((d : ℝ) * Llog) := by
    refine (sum_Icc_sum_range_sub_le (fun k ↦ by dsimp [fD]; positivity) hUSq_nonneg T).trans ?_
    have hfD_le : ∑ k ∈ Finset.range T, fD k ≤ 2 / ((1 - β₁) * Real.sqrt (1 - β₁)) := by
      have heq : ∑ k ∈ Finset.range T, fD k =
          ∑ k ∈ Finset.range T, β₁ ^ k * Real.sqrt ((k : ℝ) + 1) :=
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [heq]; exact fact_sum_pow_mul_sqrt_succ_le_mul_sqrt hβ₁₀ hβ₁₁ T
    exact mul_le_mul hfD_le hU_sum_le
      (Finset.sum_nonneg fun t _ ↦ hUSq_nonneg t) (by positivity)
  have hB_sum_le : ∑ t ∈ Finset.Icc 1 T, ∑ m ∈ Finset.range (t - 1), fB m * uSq (t - 1 - m) ≤
      (4 * β₁ / ((1 - β₁) ^ 2 * Real.sqrt (1 - β₁))) * (((d : ℝ) / (1 - β₁) ^ 2) * Llog) := by
    have hshift : ∑ t ∈ Finset.Icc 1 T, ∑ m ∈ Finset.range (t - 1), fB m * uSq (t - 1 - m) =
        ∑ s ∈ Finset.Icc 1 (T - 1), ∑ m ∈ Finset.range s, fB m * uSq (s - m) := by
      rw [sum_Icc_one_eq_sum_range (fun t ↦ ∑ m ∈ Finset.range (t - 1), fB m * uSq (t - 1 - m)) T]
      conv_lhs => rw [show T = (T - 1) + 1 by omega]
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_cancel, Finset.range_zero, Finset.sum_empty, add_zero]
      rw [← sum_Icc_one_eq_sum_range (fun s ↦ ∑ m ∈ Finset.range s, fB m * uSq (s - m)) (T - 1)]
    rw [hshift]
    have hfB_nonneg : ∀ m, 0 ≤ fB m := fun m ↦ Finset.sum_nonneg fun k _ ↦ by positivity
    refine (sum_Icc_sum_range_sub_le hfB_nonneg huSq_nonneg (T - 1)).trans ?_
    have hfB_sum_le : ∑ m ∈ Finset.range (T - 1), fB m ≤
        4 * β₁ / ((1 - β₁) ^ 2 * Real.sqrt (1 - β₁)) := by
      have h1 : ∑ m ∈ Finset.range (T - 1), fB m =
          ∑ l ∈ Finset.Icc 1 (T - 1),
            1 * (∑ k ∈ Finset.Icc l (T - 1), β₁ ^ k * Real.sqrt (k : ℝ)) := by
        rw [sum_Icc_one_eq_sum_range]; exact Finset.sum_congr rfl fun m _ ↦ (one_mul _).symm
      rw [h1, ← sum_range_sum_Icc_swap, show (T - 1) + 1 = T by omega]
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
        (fact_sum_pow_mul_sqrt_mul_succ_le_mul_sqrt hβ₁₀ hβ₁₁ T)
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hu_sub : ∑ τ ∈ Finset.Icc 1 (T - 1), uSq τ ≤ ((d : ℝ) / (1 - β₁) ^ 2) * Llog :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
        fun τ _ _ ↦ huSq_nonneg τ).trans hu_sum_le
    exact mul_le_mul hfB_sum_le hu_sub
      (Finset.sum_nonneg fun τ _ ↦ huSq_nonneg τ) (by positivity)
  have hW_ge : avgradMomTildeT β₁ T ≤ ∑ j ∈ Finset.range T, avgradMomWeight β₁ T j :=
    sum_avgradMomWeight_ge_tildeT hβ₁₀ hβ₁₁ T
  have hW_pos : 0 < ∑ j ∈ Finset.range T, avgradMomWeight β₁ T j := hT.trans_le hW_ge
  have hgrad_sum_nonneg : 0 ≤ ∑ j ∈ Finset.range T, avgradMomWeight β₁ T j * G j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (by
      rw [avgradMomWeight_def, sub_nonneg]; exact pow_le_one₀ hβ₁₀ hβ₁₁.le) (hG_nonneg j)
  have hrand_le : avgradMomRandomGradSq μ x₀ gradF α ε β₁ β₂ gradf T ξ₀ ≤
      (∑ j ∈ Finset.range T, avgradMomWeight β₁ T j * G j) / avgradMomTildeT β₁ T :=
    div_le_div_of_nonneg_left hgrad_sum_nonneg hT hW_ge
  have hL0 : 0 ≤ L := hL.nonneg
  have htotal_rhs : (α * Real.sqrt (1 - β₂) / (2 * R_denom * Real.sqrt (T : ℝ))) *
      (1 / (1 - β₁) * ∑ j ∈ Finset.range T, avgradMomWeight β₁ T j * G j) ≤
      (F x₀ - F_inf) +
        (α ^ 2 * L / 2) * (((d : ℝ) / (1 - β₁) ^ 2) * Llog) +
        (α ^ 3 * L ^ 2 * Real.sqrt (1 - β₁) / (4 * R * Real.sqrt (1 - β₂))) *
          ((4 * β₁ / ((1 - β₁) ^ 2 * Real.sqrt (1 - β₁))) *
            (((d : ℝ) / (1 - β₁) ^ 2) * Llog)) +
        (3 * α * R / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁))) *
          ((2 / ((1 - β₁) * Real.sqrt (1 - β₁))) * ((d : ℝ) * Llog)) := by
    have hmul_u := mul_le_mul_of_nonneg_left hu_sum_le (by positivity : 0 ≤ α ^ 2 * L / 2)
    have hmul_B := mul_le_mul_of_nonneg_left hB_sum_le
      (by positivity : 0 ≤ α ^ 3 * L ^ 2 * Real.sqrt (1 - β₁) / (4 * R * Real.sqrt (1 - β₂)))
    have hmul_D := mul_le_mul_of_nonneg_left hD_sum_le
      (by positivity : 0 ≤ 3 * α * R / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁)))
    linarith
  have halg : ((F x₀ - F_inf) +
        (α ^ 2 * L / 2) * (((d : ℝ) / (1 - β₁) ^ 2) * Llog) +
        (α ^ 3 * L ^ 2 * Real.sqrt (1 - β₁) / (4 * R * Real.sqrt (1 - β₂))) *
          ((4 * β₁ / ((1 - β₁) ^ 2 * Real.sqrt (1 - β₁))) *
            (((d : ℝ) / (1 - β₁) ^ 2) * Llog)) +
        (3 * α * R / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁))) *
          ((2 / ((1 - β₁) * Real.sqrt (1 - β₁))) * ((d : ℝ) * Llog))) *
      (2 * R_denom * (1 - β₁) * Real.sqrt (T : ℝ) /
        (α * Real.sqrt (1 - β₂) * avgradMomTildeT β₁ T)) =
      2 * (F x₀ - F_inf) * R_denom * (1 - β₁) * Real.sqrt (T : ℝ) /
          (α * Real.sqrt (1 - β₂) * avgradMomTildeT β₁ T) +
        (d : ℝ) * Real.sqrt (T : ℝ) / avgradMomTildeT β₁ T * C_core * Llog := by
    dsimp [C_core]
    have hs1β₁_ne : Real.sqrt (1 - β₁) ≠ 0 := (Real.sqrt_pos.mpr h1β₁).ne'
    have hs1β₂_ne : Real.sqrt (1 - β₂) ≠ 0 := (Real.sqrt_pos.mpr h1β₂).ne'
    have h1β₁_ne : 1 - β₁ ≠ 0 := h1β₁.ne'
    have h1β₂_ne : 1 - β₂ ≠ 0 := h1β₂.ne'
    have hα_ne : α ≠ 0 := hα.ne'
    have hR_ne : R ≠ 0 := hR.ne'
    have hT_ne : avgradMomTildeT β₁ T ≠ 0 := hT.ne'
    field_simp
    ring_nf
    rw [Real.sq_sqrt h1β₁.le, Real.sq_sqrt h1β₂.le]
    ring
  have hmul_scale := mul_le_mul_of_nonneg_right htotal_rhs
    (by positivity : 0 ≤ 2 * R_denom * (1 - β₁) * Real.sqrt (T : ℝ) /
      (α * Real.sqrt (1 - β₂) * avgradMomTildeT β₁ T))
  have hlhs_cancel : (α * Real.sqrt (1 - β₂) / (2 * R_denom * Real.sqrt (T : ℝ))) *
      (1 / (1 - β₁) * ∑ j ∈ Finset.range T, avgradMomWeight β₁ T j * G j) *
      (2 * R_denom * (1 - β₁) * Real.sqrt (T : ℝ) /
        (α * Real.sqrt (1 - β₂) * avgradMomTildeT β₁ T)) =
      (∑ j ∈ Finset.range T, avgradMomWeight β₁ T j * G j) / avgradMomTildeT β₁ T := by
    have hs1β₂_ne : Real.sqrt (1 - β₂) ≠ 0 := (Real.sqrt_pos.mpr h1β₂).ne'
    have hsT_ne : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
    have h1β₁_ne : 1 - β₁ ≠ 0 := h1β₁.ne'
    have hα_ne : α ≠ 0 := hα.ne'
    have hRd_ne : R_denom ≠ 0 := hR_denom.ne'
    have hT_ne : avgradMomTildeT β₁ T ≠ 0 := hT.ne'
    field_simp
  rw [hlhs_cancel, halg] at hmul_scale
  exact hrand_le.trans hmul_scale

/-- Repaired non-asymptotic convergence bound for AVGrad with first-order momentum
  $\beta_1 \in [0, 1)$ and second-moment parameter $\beta_2 \in [0, 1)$, retaining the additive
  stabilization constant $\epsilon$ via $R_\epsilon = \sqrt{R^2 + \epsilon(1 - \beta_2)}$. -/
theorem thm2_avgrad_momentum_repaired {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F_inf α ε β₁ β₂ R L : ℝ}
    (hL : TauCeti.HasLipschitzGrad L F gradF)
    (hF_low : ∀ x, F_inf ≤ F x)
    (hα : 0 < α) (hε : 0 < ε) (hR : 0 < R)
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hgradf_meas : ∀ i, Measurable (fun p : Ξ × (Fin d → ℝ) ↦ gradf p.1 (WithLp.toLp 2 p.2) i))
    (hgradf_unbiased : ∀ x i, ∫ ω, gradf ω x i ∂μ = gradF x i)
    (hgradf_bound : ∀ ω x i, |gradf ω x i| ≤ R)
    {T : ℕ} (hT : 0 < avgradMomTildeT β₁ T) (ξ₀ : ℕ → Ξ) :
    let R_ε := Real.sqrt (R ^ 2 + ε * (1 - β₂))
    let C_rep :=
      α * R_ε * L / (Real.sqrt (1 - β₂) * (1 - β₁)) +
      2 * β₁ * α ^ 2 * L ^ 2 * R_ε / (R * (1 - β₂) * (1 - β₁) ^ 3) +
      12 * R * R_ε / ((1 - β₂) * (1 - β₁))
    avgradMomRandomGradSq μ x₀ gradF α ε β₁ β₂ gradf T ξ₀ ≤
      2 * (F x₀ - F_inf) * R_ε * (1 - β₁) * Real.sqrt (T : ℝ) /
          (α * Real.sqrt (1 - β₂) * avgradMomTildeT β₁ T) +
        (d : ℝ) * Real.sqrt (T : ℝ) / avgradMomTildeT β₁ T * C_rep *
          Real.log (1 + R ^ 2 * (T : ℝ) / (ε * (1 - β₂))) := by
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂₁
  let R_ε := Real.sqrt (R ^ 2 + ε * (1 - β₂))
  have hR_ε : 0 < R_ε := Real.sqrt_pos.mpr (by positivity)
  refine thm2_avgrad_momentum_core μ x₀ hL hF_low hα hε hR hR_ε
    hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hgradf_meas hgradf_unbiased hgradf_bound hT (fun t ht k _ ξ i ↦ ?_) ξ₀
  rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht1.trans htT
  have hv_le : ∀ ξ', avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ' i ≤ R ^ 2 * (T : ℝ) / (1 - β₂) :=
    fun ξ' ↦ by
      have hsq : ∀ j ∈ Finset.Icc 1 t,
          (avgradMomGrad x₀ α ε β₁ β₂ gradf j ξ' i) ^ 2 ≤ R ^ 2 := fun j _ ↦ by
        cases j with
        | zero => simp only [avgradMomGrad_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]; exact sq_nonneg R
        | succ j =>
          rw [avgradMomGrad_succ, ← sq_abs (gradf _ _ _), sq, sq]
          exact mul_self_le_mul_self (abs_nonneg _) (hgradf_bound _ _ _)
      rw [avgradMomVSum_def]
      refine (cumEmaSum_le_div hβ₂₀ hβ₂₁ t hsq).trans ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast htT) (sq_nonneg R)) h1β₂.le
  have hvt_le : avgradMomVTildeSum μ x₀ α ε β₁ β₂ gradf t (k + 1) ξ i ≤
      R ^ 2 * (T : ℝ) / (1 - β₂) := by
    rw [avgradMomVTildeSum_def]
    have hmono := condExpAfter_mono (μ := μ) (t - (k + 1)) (k + 1)
      ((isBddMeas_avgradMomTraj x₀ α β₁ hε hβ₂₀ hgradf_meas hgradf_bound t).2.2.2 i)
      (IsBddMeas.const (R ^ 2 * (T : ℝ) / (1 - β₂))) hv_le ξ
    rwa [condExpAfter_const] at hmono
  dsimp [R_ε]
  rw [Real.sq_sqrt (by positivity)]
  have hrew : (R ^ 2 + ε * (1 - β₂)) * (T : ℝ) / (1 - β₂) =
      ε * (T : ℝ) + R ^ 2 * (T : ℝ) / (1 - β₂) := by field_simp; ring
  rw [hrew]; nlinarith

/-- Literal-$R$ convergence bound for AVGrad with momentum $\beta_1 \in [0, 1)$ and
  $\beta_2 \in [0, 1)$ under the strengthened gradient bound
  $(\nabla_i f(\omega, x))^2 + \epsilon(1 - \beta_2) \le R^2$. -/
theorem thm2_avgrad_momentum_of_sq_add_eps_le {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F_inf α ε β₁ β₂ R L : ℝ}
    (hL : TauCeti.HasLipschitzGrad L F gradF)
    (hF_low : ∀ x, F_inf ≤ F x)
    (hα : 0 < α) (hε : 0 < ε) (hR : 0 < R)
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hgradf_meas : ∀ i, Measurable (fun p : Ξ × (Fin d → ℝ) ↦ gradf p.1 (WithLp.toLp 2 p.2) i))
    (hgradf_unbiased : ∀ x i, ∫ ω, gradf ω x i ∂μ = gradF x i)
    (hgradf_sq_eps : ∀ ω x i, (gradf ω x i) ^ 2 + ε * (1 - β₂) ≤ R ^ 2)
    {T : ℕ} (hT : 0 < avgradMomTildeT β₁ T) (ξ₀ : ℕ → Ξ) :
    let C_R :=
      α * R * L / (Real.sqrt (1 - β₂) * (1 - β₁)) +
      2 * β₁ * α ^ 2 * L ^ 2 / ((1 - β₂) * (1 - β₁) ^ 3) +
      12 * R ^ 2 / ((1 - β₂) * (1 - β₁))
    avgradMomRandomGradSq μ x₀ gradF α ε β₁ β₂ gradf T ξ₀ ≤
      2 * (F x₀ - F_inf) * R * (1 - β₁) * Real.sqrt (T : ℝ) /
          (α * Real.sqrt (1 - β₂) * avgradMomTildeT β₁ T) +
        (d : ℝ) * Real.sqrt (T : ℝ) / avgradMomTildeT β₁ T * C_R *
          Real.log (1 + R ^ 2 * (T : ℝ) / (ε * (1 - β₂))) := by
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂₁
  have hgradf_bound : ∀ ω x i, |gradf ω x i| ≤ R := fun ω x i ↦ by
    rw [← Real.sqrt_sq hR.le, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [hgradf_sq_eps ω x i, mul_pos hε h1β₂])
  have hvt_bd : ∀ t ∈ Finset.Icc 1 T, ∀ k ∈ Finset.range t, ∀ ξ i,
      ε + avgradMomVTildeSum μ x₀ α ε β₁ β₂ gradf t (k + 1) ξ i ≤
        R ^ 2 * (T : ℝ) / (1 - β₂) := fun t ht k _ ξ i ↦ by
    rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
    have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht1.trans htT
    have hR_sub_nonneg : 0 ≤ R ^ 2 - ε * (1 - β₂) := by
      have h0 := hgradf_sq_eps (ξ₀ 0) x₀ i
      linarith [sq_nonneg (gradf (ξ₀ 0) x₀ i)]
    let R0 : ℝ := Real.sqrt (R ^ 2 - ε * (1 - β₂))
    have hR0_sq : R0 ^ 2 = R ^ 2 - ε * (1 - β₂) := Real.sq_sqrt hR_sub_nonneg
    have hv_le : ∀ ξ', avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ' i ≤ R0 ^ 2 * (T : ℝ) / (1 - β₂) :=
      fun ξ' ↦ by
        have hsq : ∀ j ∈ Finset.Icc 1 t,
            (avgradMomGrad x₀ α ε β₁ β₂ gradf j ξ' i) ^ 2 ≤ R0 ^ 2 := fun j _ ↦ by
          cases j with
          | zero => simp only [avgradMomGrad_zero, ne_eq, OfNat.ofNat_ne_zero,
              not_false_eq_true, zero_pow]; exact sq_nonneg R0
          | succ j =>
            rw [hR0_sq, avgradMomGrad_succ]
            have hstep := hgradf_sq_eps (ξ' (j + 1)) (avgradMomX x₀ α ε β₁ β₂ gradf j ξ') i
            linarith
        rw [avgradMomVSum_def]
        refine (cumEmaSum_le_div hβ₂₀ hβ₂₁ t hsq).trans ?_
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast htT) (sq_nonneg R0)) h1β₂.le
    have hvt_le : avgradMomVTildeSum μ x₀ α ε β₁ β₂ gradf t (k + 1) ξ i ≤
        R0 ^ 2 * (T : ℝ) / (1 - β₂) := by
      rw [avgradMomVTildeSum_def]
      have hmono := condExpAfter_mono (μ := μ) (t - (k + 1)) (k + 1)
        ((isBddMeas_avgradMomTraj x₀ α β₁ hε hβ₂₀ hgradf_meas hgradf_bound t).2.2.2 i)
        (IsBddMeas.const (R0 ^ 2 * (T : ℝ) / (1 - β₂))) hv_le ξ
      rwa [condExpAfter_const] at hmono
    rw [hR0_sq] at hvt_le
    have hrew : R ^ 2 * (T : ℝ) / (1 - β₂) =
        ε * (T : ℝ) + (R ^ 2 - ε * (1 - β₂)) * (T : ℝ) / (1 - β₂) := by field_simp; ring
    rw [hrew]; nlinarith
  have hcore := thm2_avgrad_momentum_core μ x₀ hL hF_low hα hε hR hR
    hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hgradf_meas hgradf_unbiased hgradf_bound hT hvt_bd ξ₀
  refine hcore.trans (le_of_eq ?_)
  have hR_ne : R ≠ 0 := hR.ne'
  have h1β₂_ne : 1 - β₂ ≠ 0 := h1β₂.ne'
  have h1β₁_ne : 1 - β₁ ≠ 0 := (sub_pos.mpr hβ₁₁).ne'
  congr 2; congr 1; field_simp

/-! ### Non-Vacuity: Concrete 2D Trigonometric Intended-Domain Witness -/

/-- Concrete $2$-dimensional non-convex trigonometric optimization witness on
  `EuclideanSpace ℝ (Fin 2)` with a two-point stochastic gradient oracle on `Bool`
  (`F(x) = 1 - cos(x₀)`, `gradF(x) = (sin(x₀), 0)`, `gradf(b, x) = (sin(x₀) ± 1/2, 0)`),
  simultaneously satisfying all standing and strengthened hypotheses of the interpolated and
  momentum convergence theorems. -/
theorem exists_avgrad_intended_domain_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (gradf : Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (F_inf α ε β₁ β₂ ρ R L : ℝ) (T : ℕ),
      TauCeti.HasLipschitzGrad L F gradF ∧
      (∀ x, F_inf ≤ F x) ∧
      F (WithLp.toLp 2 fun _ ↦ Real.pi) ≠ F x₀ ∧
      gradf true x₀ ≠ gradf false x₀ ∧
      0 < α ∧ 0 < ε ∧ 0 < R ∧ 0 < L ∧
      0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < ρ ∧ ρ < 1 ∧
      0 < avgradMomTildeT β₁ T ∧
      (∀ i, Measurable (fun p : Bool × (Fin 2 → ℝ) ↦ gradf p.1 (WithLp.toLp 2 p.2) i)) ∧
      (∀ x i, ∫ ω, gradf ω x i ∂μ = gradF x i) ∧
      (∀ ω x i, |gradf ω x i| ≤ R) ∧
      (∀ ω x i, (gradf ω x i) ^ 2 + ε * (1 - β₂) ≤ R ^ 2) := by
  let μ : Measure Bool := bernoulliMeasure (1 / 2) (1 / 2)
  have h12_ne : (1 / 2 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_bernoulliMeasure (by
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)])
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = 0 then (1 : ℝ) else 0)
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - Real.cos (x 0)
  let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ if i = 0 then Real.sin (x 0) else 0)
  let gradf : Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun b x ↦ WithLp.toLp 2
      (fun i ↦ if i = 0 then Real.sin (x 0) + (if b then (1 / 2 : ℝ) else -1 / 2) else 0)
  have he0_inner : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪e₀, x⟫ = x 0 := fun x ↦ by
    simp [e₀, PiLp.inner_apply]
  refine ⟨μ, hprob, 0, F, gradF, gradf, 0, 1 / 10, 1 / 4, 1 / 2, 1 / 2, 1 / 2, 2, 1, 2,
    ?_, ?_, ?_, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [avgradMomTildeT_def]; norm_num,
    ?_, ?_, ?_, ?_⟩
  · refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (0 - (-Real.sin ⟪e₀, x⟫)) ⟪e₀, x⟫ :=
        (hasDerivAt_const ⟪e₀, x⟫ (1 : ℝ)).sub (Real.hasDerivAt_cos ⟪e₀, x⟫)
      have h2 := h1.comp_hasFDerivAt x (innerSL ℝ e₀).hasFDerivAt
      have hF_eq : F = (fun t : ℝ ↦ 1 - Real.cos t) ∘ innerSL ℝ e₀ := by
        ext z; simp [F, he0_inner]
      rw [hF_eq]
      refine h2.congr_fderiv ?_
      ext v
      simp [e₀, gradF, PiLp.inner_apply, he0_inner, mul_comm]
    · rw [one_mul, ← Real.sqrt_sq (norm_nonneg (gradF x - gradF y)),
        ← Real.sqrt_sq (norm_nonneg (x - y)),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Real.sqrt_le_sqrt ?_
      simp only [Fin.sum_univ_two, PiLp.sub_apply, gradF, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide, sub_self, Real.norm_eq_abs, abs_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have hsin : |Real.sin (x 0) - Real.sin (y 0)| ≤ |x 0 - y 0| :=
        Real.abs_sin_sub_sin_le (x 0) (y 0)
      have hsq : |Real.sin (x 0) - Real.sin (y 0)| ^ 2 ≤ |x 0 - y 0| ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self (abs_nonneg _) hsin
      linarith [sq_nonneg |x 1 - y 1|]
  · intro x; dsimp [F]; linarith [Real.cos_le_one (x 0)]
  · dsimp [F]; norm_num [Real.cos_pi]
  · intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    dsimp [gradf] at h0; norm_num at h0
  · intro i
    by_cases hi : i = 0
    · have : (fun p : Bool × (Fin 2 → ℝ) ↦ gradf p.1 (WithLp.toLp 2 p.2) i) =
          fun p : Bool × (Fin 2 → ℝ) ↦
            Real.sin (p.2 0) +
              ((fun b : Bool ↦ if b then (1 / 2 : ℝ) else -1 / 2) ∘ Prod.fst) p := by
        ext p; simp [gradf, hi]
      rw [this]
      exact (Real.continuous_sin.comp ((continuous_apply 0).comp continuous_snd)).measurable.add
        (continuous_of_discreteTopology.comp continuous_fst).measurable
    · have : (fun p : Bool × (Fin 2 → ℝ) ↦ gradf p.1 (WithLp.toLp 2 p.2) i) = fun _ ↦ 0 := by
        ext p; simp [gradf, hi]
      rw [this]; exact measurable_const
  · intro x i
    rw [integral_bernoulliMeasure (1 / 2) (1 / 2) h12_ne h12_ne,
      show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num]
    by_cases hi : i = 0 <;> simp [gradf, gradF, hi]; ring
  · intro ω x i
    by_cases hi : i = 0
    · cases ω <;> simp only [gradf, hi, ↓reduceIte, Bool.false_eq_true] <;>
        linarith [abs_add_le (Real.sin (x 0)) (1 / 2 : ℝ),
          abs_add_le (Real.sin (x 0)) (-1 / 2 : ℝ),
          Real.abs_sin_le_one (x 0),
          show |(1 / 2 : ℝ)| = 1 / 2 by norm_num,
          show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
    · simp only [gradf, hi, ↓reduceIte]; norm_num
  · intro ω x i
    have h1 : |gradf ω x i| ≤ 3 / 2 := by
      by_cases hi : i = 0
      · cases ω <;> simp only [gradf, hi, ↓reduceIte, Bool.false_eq_true] <;>
          linarith [abs_add_le (Real.sin (x 0)) (1 / 2 : ℝ),
            abs_add_le (Real.sin (x 0)) (-1 / 2 : ℝ),
            Real.abs_sin_le_one (x 0),
            show |(1 / 2 : ℝ)| = 1 / 2 by norm_num,
            show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
      · simp only [gradf, hi, ↓reduceIte]; norm_num
    have h2 : (gradf ω x i) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs (gradf ω x i), sq, sq]
      exact mul_self_le_mul_self (abs_nonneg _) h1
    linarith


/-! ### Cross-Module Trajectory Bridges and Smooth Large-$\epsilon$ Counterexample -/

/-- Windowed conditional expectation after step $0$ coincides with the recursive prefix
  expectation `expectPrefix`. -/
theorem avgradMomCondExpAfter_zero_eq_expectPrefix {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) (T : ℕ) (H : (ℕ → Ξ) → ℝ) :
    avgradMomCondExpAfter μ 0 T H = expectPrefix μ T H := by
  induction T generalizing H with
  | zero => simp
  | succ T ih =>
    have hstep : (fun ξ ↦ ∫ ω : Ξ, H (Function.update ξ (T + 1) ω) ∂μ) =
        condExpStep μ (T + 1) H := by ext ξ; rw [condExpStep_def]
    rw [avgradMomCondExpAfter_succ, zero_add, hstep, expectPrefix_succ, ih]

/-- Total horizon-$T$ expectation `avgradMomExpect` agrees identically with `expectPrefix`. -/
theorem avgradMomExpect_eq_expectPrefix {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) (T : ℕ) (H : (ℕ → Ξ) → ℝ) (ξ : ℕ → Ξ) :
    avgradMomExpect μ T H ξ = expectPrefix μ T H ξ := by
  rw [avgradMomExpect_def, avgradMomCondExpAfter_zero_eq_expectPrefix]

/-- At zero first-order momentum ($\beta_1 = 0$), the AVGrad-with-momentum iterate `avgradMomX`
  coincides identically with the unnormalized interpolated trajectory `interpX` at $\rho = 0$. -/
theorem avgradMomX_zero_beta1_eq_interpX {Ξ : Type*} {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) :
    avgradMomX x₀ α ε 0 β₂ gradf t ξ = interpX x₀ α ε β₂ 0 gradf t ξ := by
  have hrec : ∀ n : ℕ,
      avgradMomX x₀ α ε 0 β₂ gradf n ξ = interpX x₀ α ε β₂ 0 gradf n ξ ∧
      (∀ i, avgradMomV x₀ α ε 0 β₂ gradf n ξ i = interpV x₀ α ε β₂ 0 gradf n ξ i) ∧
      (∀ i, avgradMomVSum x₀ α ε 0 β₂ gradf n ξ i = interpVSum x₀ α ε β₂ 0 gradf n ξ i) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rcases ih with ⟨hx, hv, hvs⟩
      have hg : ∀ i, avgradMomGrad x₀ α ε 0 β₂ gradf (n + 1) ξ i =
          interpGrad x₀ α ε β₂ 0 gradf (n + 1) ξ i := fun i ↦ by
        rw [avgradMomGrad_succ, interpGrad_succ, hx]
      have hm : ∀ i, avgradMomM x₀ α ε 0 β₂ gradf (n + 1) ξ i =
          interpGrad x₀ α ε β₂ 0 gradf (n + 1) ξ i := fun i ↦ by
        rw [avgradMomM_succ, zero_mul, zero_add, hg]
      have hv' : ∀ i, avgradMomV x₀ α ε 0 β₂ gradf (n + 1) ξ i =
          interpV x₀ α ε β₂ 0 gradf (n + 1) ξ i := fun i ↦ by
        rw [avgradMomV_succ, interpV_succ, hv i, hg i]
      have hvs' : ∀ i, avgradMomVSum x₀ α ε 0 β₂ gradf (n + 1) ξ i =
          interpVSum x₀ α ε β₂ 0 gradf (n + 1) ξ i := fun i ↦ by
        rw [avgradMomVSum_succ, interpVSum_succ, hvs i, hv' i]
      have hu' : avgradMomSmallU x₀ α ε 0 β₂ gradf (n + 1) ξ =
          interpU x₀ α ε β₂ 0 gradf (n + 1) ξ := by
        ext i
        rw [avgradMomSmallU_apply, interpU_apply, interpPsiBar_eq, zero_mul, sub_zero, one_mul,
          zero_add, hm i, hvs' i]
      exact ⟨by rw [avgradMomX_succ, interpX_succ, hx, hu'], hv', hvs'⟩
  exact (hrec t).1

/-- Splice a finite tuple of minibatch draws $\omega : \mathrm{Fin}\, T \to \Xi$ into coordinates
  $1, \dots, T$ of a baseline sample path $\xi_0 : \mathbb{N} \to \Xi$. -/
def seqOfPrefix {Ξ : Type*} (T : ℕ) (ξ₀ : ℕ → Ξ) (ω : Fin T → Ξ) (k : ℕ) : Ξ :=
  if h : 1 ≤ k ∧ k ≤ T then ω ⟨k - 1, by omega⟩ else ξ₀ k

/-- Unfolding definition of `seqOfPrefix`. -/
theorem seqOfPrefix_def {Ξ : Type*} (T : ℕ) (ξ₀ : ℕ → Ξ) (ω : Fin T → Ξ) (k : ℕ) :
    seqOfPrefix T ξ₀ ω k =
      if h : 1 ≤ k ∧ k ≤ T then ω ⟨k - 1, by omega⟩ else ξ₀ k := by rfl

/-- At horizon $T = 0$, `seqOfPrefix` returns the baseline path $\xi_0$. -/
@[simp]
theorem seqOfPrefix_zero {Ξ : Type*} (ξ₀ : ℕ → Ξ) (ω : Fin 0 → Ξ) :
    seqOfPrefix 0 ξ₀ ω = ξ₀ := by
  ext k; rw [seqOfPrefix_def]; split_ifs with h
  · omega
  · rfl

private theorem measurable_seqOfPrefix {Ξ : Type*} [MeasurableSpace Ξ] (T : ℕ) (ξ₀ : ℕ → Ξ) :
    Measurable (seqOfPrefix T ξ₀) := by
  rw [measurable_pi_iff]
  intro k
  by_cases h : 1 ≤ k ∧ k ≤ T
  · have hfun : (fun ω : Fin T → Ξ ↦ seqOfPrefix T ξ₀ ω k) = fun ω ↦ ω ⟨k - 1, by omega⟩ := by
      ext ω; simp [seqOfPrefix, h]
    rw [hfun]
    exact measurable_pi_apply _
  · have hfun : (fun ω : Fin T → Ξ ↦ seqOfPrefix T ξ₀ ω k) = fun _ ↦ ξ₀ k := by
      ext ω; simp [seqOfPrefix, h]
    rw [hfun]
    exact measurable_const

private theorem seqOfPrefix_succ {Ξ : Type*} (T : ℕ) (ξ₀ : ℕ → Ξ) (ω : Fin (T + 1) → Ξ) :
    seqOfPrefix (T + 1) ξ₀ ω =
      Function.update (seqOfPrefix T ξ₀ (fun j : Fin T ↦ ω j.castSucc)) (T + 1)
        (ω (Fin.last T)) := by
  ext k
  by_cases hlast : k = T + 1
  · subst hlast
    rw [Function.update_self, seqOfPrefix_def]
    have h : 1 ≤ T + 1 ∧ T + 1 ≤ T + 1 := by omega
    simp [h, Fin.last]
  · rw [Function.update_of_ne hlast, seqOfPrefix_def, seqOfPrefix_def]
    by_cases h : 1 ≤ k ∧ k ≤ T
    · have h' : 1 ≤ k ∧ k ≤ T + 1 := by omega
      simp [h, h']
    · have h' : ¬ (1 ≤ k ∧ k ≤ T + 1) := by omega
      simp [h, h']

private theorem measurable_update_prod_pi {Ξ : Type*} [MeasurableSpace Ξ] (t : ℕ) :
    Measurable (fun p : (ℕ → Ξ) × Ξ ↦ Function.update p.1 t p.2) := by
  rw [measurable_pi_iff]
  intro k
  by_cases hkt : k = t
  · subst hkt; simpa [Function.update_self] using measurable_snd
  · have hfun : (fun p : (ℕ → Ξ) × Ξ ↦ Function.update p.1 t p.2 k) = fun p ↦ p.1 k := by
      ext p; exact Function.update_of_ne hkt _ _
    rw [hfun]
    exact (measurable_pi_apply k).comp measurable_fst

/-- Canonical i.i.d. product-measure identity: for any bounded measurable functional
  $H : (\mathbb{N} \to \Xi) \to \mathbb{R}$, the iterated prefix expectation `expectPrefix μ T H ξ₀`
  equals the Bochner integral against the $T$-fold product probability measure
  $\mu^{\otimes T} = \mathrm{Measure.pi}\,(\mathrm{fun}\; \_ : \mathrm{Fin}\, T \mapsto \mu)$. -/
theorem expectPrefix_eq_integral_pi {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    [IsProbabilityMeasure μ] (T : ℕ) {H : (ℕ → Ξ) → ℝ} (hH_meas : Measurable H)
    {M : ℝ} (hH_bdd : ∀ ξ, |H ξ| ≤ M) (ξ₀ : ℕ → Ξ) :
    expectPrefix μ T H ξ₀ =
      ∫ ω : Fin T → Ξ, H (seqOfPrefix T ξ₀ ω) ∂(Measure.pi fun _ : Fin T ↦ μ) := by
  induction T generalizing H M with
  | zero =>
    simp [seqOfPrefix_zero]
  | succ T ih =>
    have hstep_meas : Measurable (condExpStep μ (T + 1) H) := by
      have hcomp : StronglyMeasurable (fun p : (ℕ → Ξ) × Ξ ↦ H (Function.update p.1 (T + 1) p.2)) :=
        (hH_meas.comp (measurable_update_prod_pi (T + 1))).stronglyMeasurable
      exact hcomp.integral_prod_right'.measurable
    have hstep_bdd : ∀ ξ, |condExpStep μ (T + 1) H ξ| ≤ max M 0 := fun ξ ↦ by
      rw [condExpStep_apply, ← Real.norm_eq_abs]
      have hle := norm_integral_le_of_norm_le
        (f := fun ω : Ξ ↦ H (Function.update ξ (T + 1) ω))
        (integrable_const (μ := μ) (max M 0))
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact (hH_bdd _).trans (le_max_left M 0))
      simpa using hle
    rw [expectPrefix_succ, ih hstep_meas hstep_bdd]
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) ↦ μ) (Fin.last T)
    let f : Ξ × (Fin T → Ξ) → ℝ := fun p ↦ H (Function.update (seqOfPrefix T ξ₀ p.2) (T + 1) p.1)
    have hf_meas : Measurable f := by
      refine hH_meas.comp ?_
      rw [measurable_pi_iff]
      intro k
      by_cases hkt : k = T + 1
      · subst hkt; simpa [Function.update_self] using measurable_fst
      · have hfun : (fun p : Ξ × (Fin T → Ξ) ↦
            Function.update (seqOfPrefix T ξ₀ p.2) (T + 1) p.1 k) =
            fun p ↦ seqOfPrefix T ξ₀ p.2 k := by
          ext p; exact Function.update_of_ne hkt _ _
        rw [hfun]
        exact ((measurable_pi_apply k).comp (measurable_seqOfPrefix T ξ₀)).comp measurable_snd
    have hf_int : Integrable f (μ.prod (Measure.pi fun _ : Fin T ↦ μ)) :=
      Integrable.of_bound hf_meas.aestronglyMeasurable M
        (Filter.Eventually.of_forall fun p ↦ by simpa only [Real.norm_eq_abs] using hH_bdd _)
    have hcomp :
        (fun ω : Fin (T + 1) → Ξ ↦ H (seqOfPrefix (T + 1) ξ₀ ω)) =
          fun ω ↦ f (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) ↦ Ξ) (Fin.last T) ω) := by
      ext ω
      dsimp only [f]
      rw [seqOfPrefix_succ]
      have he1 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) ↦ Ξ) (Fin.last T) ω).1 =
          ω (Fin.last T) := rfl
      have he2 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) ↦ Ξ) (Fin.last T) ω).2 =
          fun j : Fin T ↦ ω j.castSucc := by
        ext j
        change ω ((Fin.last T).succAbove j) = ω j.castSucc
        rw [Fin.succAbove_last]
      rw [he1, he2]
    rw [hcomp, hmp.integral_comp' f, integral_prod_symm f hf_int]
    rfl

/-- Canonical i.i.d. product-measure identity for `avgradMomExpect`: for any bounded measurable
  functional $H$, `avgradMomExpect μ T H ξ₀` equals the Bochner integral against the $T$-fold
  product probability measure $\mu^{\otimes T}$. -/
theorem avgradMomExpect_eq_integral_pi {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    [IsProbabilityMeasure μ] (T : ℕ) {H : (ℕ → Ξ) → ℝ} (hH_meas : Measurable H)
    {M : ℝ} (hH_bdd : ∀ ξ, |H ξ| ≤ M) (ξ₀ : ℕ → Ξ) :
    avgradMomExpect μ T H ξ₀ =
      ∫ ω : Fin T → Ξ, H (seqOfPrefix T ξ₀ ω) ∂(Measure.pi fun _ : Fin T ↦ μ) := by
  rw [avgradMomExpect_eq_expectPrefix, expectPrefix_eq_integral_pi μ T hH_meas hH_bdd ξ₀]

/-- If $H : (\mathbb{N} \to \Xi) \to \mathbb{R}$ depends only on minibatch coordinates
  $1, \dots, T$, then `expectPrefix μ T H ξ₀` is completely independent of the baseline sequence
  $\xi_0$. -/
theorem expectPrefix_indep_baseline {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) (T : ℕ)
    {H : (ℕ → Ξ) → ℝ}
    (hH : ∀ ξ₁ ξ₂ : ℕ → Ξ, (∀ k, 1 ≤ k → k ≤ T → ξ₁ k = ξ₂ k) → H ξ₁ = H ξ₂)
    (ξ₀ ξ₁ : ℕ → Ξ) :
    expectPrefix μ T H ξ₀ = expectPrefix μ T H ξ₁ := by
  induction T generalizing H with
  | zero => exact hH ξ₀ ξ₁ (fun _ h1 h0 ↦ by omega)
  | succ T ih =>
    rw [expectPrefix_succ]
    refine ih (fun η₁ η₂ hη ↦ ?_)
    rw [condExpStep_apply, condExpStep_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ hH _ _ fun k h1 hk ↦ ?_)
    by_cases hkt : k = T + 1
    · subst hkt; simp
    · simp only [Function.update_of_ne hkt]
      exact hη k h1 (by omega)

/-- If $H : (\mathbb{N} \to \Xi) \to \mathbb{R}$ depends only on minibatch coordinates
  $1, \dots, T$, then `avgradMomExpect μ T H ξ₀` is independent of the baseline sequence $\xi_0$. -/
theorem avgradMomExpect_indep_baseline {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) (T : ℕ)
    {H : (ℕ → Ξ) → ℝ}
    (hH : ∀ ξ₁ ξ₂ : ℕ → Ξ, (∀ k, 1 ≤ k → k ≤ T → ξ₁ k = ξ₂ k) → H ξ₁ = H ξ₂)
    (ξ₀ ξ₁ : ℕ → Ξ) :
    avgradMomExpect μ T H ξ₀ = avgradMomExpect μ T H ξ₁ := by
  rw [avgradMomExpect_eq_expectPrefix, avgradMomExpect_eq_expectPrefix]
  exact expectPrefix_indep_baseline μ T hH ξ₀ ξ₁

/-- The interpolated trajectory iterate `interpX ... t ξ` depends only on minibatch coordinates
  $1, \dots, t$ (and in particular never reads $\xi(0)$ or $\xi(k)$ for $k > t$). -/
theorem interpX_eq_of_agree_Icc {Ξ : Type*} {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) {ξ₁ ξ₂ : ℕ → Ξ} (hξ : ∀ k, 1 ≤ k → k ≤ t → ξ₁ k = ξ₂ k) :
    interpX x₀ α ε β₂ ρ gradf t ξ₁ = interpX x₀ α ε β₂ ρ gradf t ξ₂ := by
  have hrec : ∀ n : ℕ, (∀ k, 1 ≤ k → k ≤ n → ξ₁ k = ξ₂ k) →
      interpX x₀ α ε β₂ ρ gradf n ξ₁ = interpX x₀ α ε β₂ ρ gradf n ξ₂ ∧
      (∀ i, interpV x₀ α ε β₂ ρ gradf n ξ₁ i = interpV x₀ α ε β₂ ρ gradf n ξ₂ i) ∧
      (∀ i, interpVSum x₀ α ε β₂ ρ gradf n ξ₁ i = interpVSum x₀ α ε β₂ ρ gradf n ξ₂ i) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rcases ih (fun k h1 hk ↦ hn k h1 (by omega)) with ⟨hx, hv, hvs⟩
      have hgn : interpGrad x₀ α ε β₂ ρ gradf (n + 1) ξ₁ =
          interpGrad x₀ α ε β₂ ρ gradf (n + 1) ξ₂ := by
        ext i; rw [interpGrad_succ, interpGrad_succ, hx, hn (n + 1) (by omega) le_rfl]
      have hv' : ∀ i, interpV x₀ α ε β₂ ρ gradf (n + 1) ξ₁ i =
          interpV x₀ α ε β₂ ρ gradf (n + 1) ξ₂ i := fun i ↦ by
        rw [interpV_succ, interpV_succ, hv i, hgn]
      have hvs' : ∀ i, interpVSum x₀ α ε β₂ ρ gradf (n + 1) ξ₁ i =
          interpVSum x₀ α ε β₂ ρ gradf (n + 1) ξ₂ i := fun i ↦ by
        rw [interpVSum_succ, interpVSum_succ, hvs i, hv' i]
      have hu' : interpU x₀ α ε β₂ ρ gradf (n + 1) ξ₁ =
          interpU x₀ α ε β₂ ρ gradf (n + 1) ξ₂ := by
        ext i
        rw [interpU_apply, interpU_apply, interpPsiBar_eq, interpPsiBar_eq, hgn, hv' i, hvs' i]
      exact ⟨by rw [interpX_succ, interpX_succ, hx, hu'], hv', hvs'⟩
  exact (hrec t hξ).1

/-- The AVGrad-with-momentum iterate `avgradMomX ... t ξ` depends only on minibatch coordinates
  $1, \dots, t$ (and in particular never reads $\xi(0)$ or $\xi(k)$ for $k > t$). -/
theorem avgradMomX_eq_of_agree_Icc {Ξ : Type*} {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) {ξ₁ ξ₂ : ℕ → Ξ} (hξ : ∀ k, 1 ≤ k → k ≤ t → ξ₁ k = ξ₂ k) :
    avgradMomX x₀ α ε β₁ β₂ gradf t ξ₁ = avgradMomX x₀ α ε β₁ β₂ gradf t ξ₂ := by
  have hrec : ∀ n : ℕ, (∀ k, 1 ≤ k → k ≤ n → ξ₁ k = ξ₂ k) →
      avgradMomX x₀ α ε β₁ β₂ gradf n ξ₁ = avgradMomX x₀ α ε β₁ β₂ gradf n ξ₂ ∧
      (∀ i, avgradMomM x₀ α ε β₁ β₂ gradf n ξ₁ i = avgradMomM x₀ α ε β₁ β₂ gradf n ξ₂ i) ∧
      (∀ i, avgradMomV x₀ α ε β₁ β₂ gradf n ξ₁ i = avgradMomV x₀ α ε β₁ β₂ gradf n ξ₂ i) ∧
      (∀ i, avgradMomVSum x₀ α ε β₁ β₂ gradf n ξ₁ i =
        avgradMomVSum x₀ α ε β₁ β₂ gradf n ξ₂ i) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rcases ih (fun k h1 hk ↦ hn k h1 (by omega)) with ⟨hx, hm, hv, hvs⟩
      have hgn : avgradMomGrad x₀ α ε β₁ β₂ gradf (n + 1) ξ₁ =
          avgradMomGrad x₀ α ε β₁ β₂ gradf (n + 1) ξ₂ := by
        ext i; rw [avgradMomGrad_succ, avgradMomGrad_succ, hx, hn (n + 1) (by omega) le_rfl]
      have hm' : ∀ i, avgradMomM x₀ α ε β₁ β₂ gradf (n + 1) ξ₁ i =
          avgradMomM x₀ α ε β₁ β₂ gradf (n + 1) ξ₂ i := fun i ↦ by
        rw [avgradMomM_succ, avgradMomM_succ, hm i, hgn]
      have hv' : ∀ i, avgradMomV x₀ α ε β₁ β₂ gradf (n + 1) ξ₁ i =
          avgradMomV x₀ α ε β₁ β₂ gradf (n + 1) ξ₂ i := fun i ↦ by
        rw [avgradMomV_succ, avgradMomV_succ, hv i, hgn]
      have hvs' : ∀ i, avgradMomVSum x₀ α ε β₁ β₂ gradf (n + 1) ξ₁ i =
          avgradMomVSum x₀ α ε β₁ β₂ gradf (n + 1) ξ₂ i := fun i ↦ by
        rw [avgradMomVSum_succ, avgradMomVSum_succ, hvs i, hv' i]
      have hu' : avgradMomSmallU x₀ α ε β₁ β₂ gradf (n + 1) ξ₁ =
          avgradMomSmallU x₀ α ε β₁ β₂ gradf (n + 1) ξ₂ := by
        ext i
        rw [avgradMomSmallU_apply, avgradMomSmallU_apply, hm' i, hvs' i]
      exact ⟨by rw [avgradMomX_succ, avgradMomX_succ, hx, hu'], hm', hv', hvs'⟩
  exact (hrec t hξ).1

/-- Baseline-sequence independence for the interpolated expected squared gradient norms appearing
  in Theorems 1 and 2: for every $t \le T$, the horizon-$T$ expectation of $\|\nabla F(x_t)\|^2$
  does not depend on $\xi_0$. -/
theorem interpGradSq_expectPrefix_indep_baseline {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {t T : ℕ} (htT : t ≤ T) (ξ₀ ξ₁ : ℕ → Ξ) :
    expectPrefix μ T (fun ξ ↦ ‖gradF (interpX x₀ α ε β₂ ρ gradf t ξ)‖ ^ 2) ξ₀ =
      expectPrefix μ T (fun ξ ↦ ‖gradF (interpX x₀ α ε β₂ ρ gradf t ξ)‖ ^ 2) ξ₁ :=
  expectPrefix_indep_baseline μ T
    (fun _ _ hξ ↦ by
      rw [interpX_eq_of_agree_Icc x₀ α ε β₂ ρ gradf t fun k h1 hk ↦ hξ k h1 (hk.trans htT)])
    ξ₀ ξ₁

/-- Baseline-sequence independence for `avgradMomRandomGradSq` appearing in Theorem 3: the
  random-stopping expected squared gradient norm $\mathbb{E}[\|\nabla F(x_\tau)\|^2]$ does not
  depend on the baseline sequence $\xi_0$. -/
theorem avgradMomRandomGradSq_indep_baseline {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T : ℕ) (ξ₀ ξ₁ : ℕ → Ξ) :
    avgradMomRandomGradSq μ x₀ gradF α ε β₁ β₂ gradf T ξ₀ =
      avgradMomRandomGradSq μ x₀ gradF α ε β₁ β₂ gradf T ξ₁ := by
  rw [avgradMomRandomGradSq_def, avgradMomRandomGradSq_def]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjT : j ≤ T := le_of_lt (Finset.mem_range.mp hj)
  congr 1
  exact avgradMomExpect_indep_baseline μ T
    (fun _ _ hξ ↦ by
      rw [avgradMomX_eq_of_agree_Icc x₀ α ε β₁ β₂ gradf j fun k h1 hk ↦ hξ k h1 (hk.trans hjT)])
    ξ₀ ξ₁

/-- Concrete $1$-dimensional smooth non-convex counterexample showing that when $\epsilon > 0$ is
  large relative to $R^2 / (1 - \beta_2)$, with strict $0 < \beta_1 < 1$, strict $0 < \beta_2 < 1$,
  and positive effective horizon $\tilde{T} = 1/2 > 0$ ($T = 1$, $\beta_1 = 1/3$, $\beta_2 = 3/4$,
  $\alpha = 16$, $\epsilon = 40000$, $F(x) = 1 - \cos x_0$ at $x_0 = \pi / 2$), both the printed
  momentum bound (with $12 R^2 / \sqrt{1 - \beta_1}$) and the unadjusted-$R$ bound (with
  $12 R^2 / ((1 - \beta_2)(1 - \beta_1))$) strictly underestimate `avgradMomRandomGradSq`,
  justifying the repaired prefactor $R_\epsilon = \sqrt{R^2 + \epsilon(1 - \beta_2)}$. -/
theorem exists_thm2_large_eps_counterexample :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ)
      (x₀ : EuclideanSpace ℝ (Fin 1)) (F : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (gradf : Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (F_inf α ε β₁ β₂ R L : ℝ) (T : ℕ) (ξ₀ : ℕ → Unit),
      TauCeti.HasLipschitzGrad L F gradF ∧
      (∀ x, F_inf ≤ F x) ∧
      0 < α ∧ 0 < ε ∧ 0 < R ∧
      0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧
      0 < avgradMomTildeT β₁ T ∧
      (∀ i, Measurable (fun p : Unit × (Fin 1 → ℝ) ↦ gradf p.1 (WithLp.toLp 2 p.2) i)) ∧
      (∀ x i, ∫ ω, gradf ω x i ∂μ = gradF x i) ∧
      (∀ ω x i, |gradf ω x i| ≤ R) ∧
      (let C_printed :=
          α * R * L / (Real.sqrt (1 - β₂) * (1 - β₁)) +
          2 * β₁ * α ^ 2 * L ^ 2 / ((1 - β₂) * (1 - β₁) ^ 3) +
          12 * R ^ 2 / Real.sqrt (1 - β₁)
        let C_R :=
          α * R * L / (Real.sqrt (1 - β₂) * (1 - β₁)) +
          2 * β₁ * α ^ 2 * L ^ 2 / ((1 - β₂) * (1 - β₁) ^ 3) +
          12 * R ^ 2 / ((1 - β₂) * (1 - β₁))
        2 * (F x₀ - F_inf) * R * (1 - β₁) * Real.sqrt (T : ℝ) /
            (α * Real.sqrt (1 - β₂) * avgradMomTildeT β₁ T) +
          (1 : ℝ) * Real.sqrt (T : ℝ) / avgradMomTildeT β₁ T * C_printed *
            Real.log (1 + R ^ 2 * (T : ℝ) / (ε * (1 - β₂))) ≤
        2 * (F x₀ - F_inf) * R * (1 - β₁) * Real.sqrt (T : ℝ) /
            (α * Real.sqrt (1 - β₂) * avgradMomTildeT β₁ T) +
          (1 : ℝ) * Real.sqrt (T : ℝ) / avgradMomTildeT β₁ T * C_R *
            Real.log (1 + R ^ 2 * (T : ℝ) / (ε * (1 - β₂))) ∧
        2 * (F x₀ - F_inf) * R * (1 - β₁) * Real.sqrt (T : ℝ) /
            (α * Real.sqrt (1 - β₂) * avgradMomTildeT β₁ T) +
          (1 : ℝ) * Real.sqrt (T : ℝ) / avgradMomTildeT β₁ T * C_R *
            Real.log (1 + R ^ 2 * (T : ℝ) / (ε * (1 - β₂))) <
        avgradMomRandomGradSq μ x₀ gradF α ε β₁ β₂ gradf T ξ₀) := by
  let μ : Measure Unit := Measure.dirac ()
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ Real.pi / 2)
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - Real.cos (x 0)
  let gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ WithLp.toLp 2 (fun _ ↦ Real.sin (x 0))
  let gradf : Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ gradF
  have hL : TauCeti.HasLipschitzGrad 1 F gradF := by
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · set e₀ : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 (0 : Fin 1) (1 : ℝ)
      have he₀ : ∀ y : EuclideanSpace ℝ (Fin 1), innerSL ℝ e₀ y = y 0 := fun y ↦ by
        simp [e₀, PiLp.inner_apply]
      have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) (innerSL ℝ e₀) x := by
        have h := (innerSL ℝ e₀).hasFDerivAt (x := x)
        rwa [show ⇑(innerSL ℝ e₀) = fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 from funext he₀] at h
      have htrig : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos s) (Real.sin (x 0)) (x 0) := by
        simpa using (Real.hasDerivAt_cos (x 0)).const_sub 1
      refine (htrig.comp_hasFDerivAt x hproj).congr_fderiv ?_
      ext v; simp [gradF, e₀, PiLp.inner_apply, mul_comm]
    · rw [one_mul, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      change |Real.sin (x 0) - Real.sin (y 0)| ≤ |x 0 - y 0|
      rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |Real.sin ((x 0 - y 0) / 2)| ≤ |(x 0 - y 0) / 2| := Real.abs_sin_le_abs
      have h2 : |Real.cos ((x 0 + y 0) / 2)| ≤ 1 := Real.abs_cos_le_one _
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      nlinarith [abs_nonneg (Real.sin ((x 0 - y 0) / 2))]
  refine ⟨μ, inferInstance, x₀, F, gradF, gradf, 0, 16, 40000, 1 / 3, 3 / 4, 1, 1, 1,
    fun _ ↦ (), hL, fun x ↦ sub_nonneg.mpr (Real.cos_le_one (x 0)),
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [avgradMomTildeT_def]; norm_num,
    fun i ↦ ?_, fun x i ↦ by simp [μ, gradf], fun _ x _ ↦ Real.abs_sin_le_one (x 0), ?_⟩
  · have : (fun p : Unit × (Fin 1 → ℝ) ↦ gradf p.1 (WithLp.toLp 2 p.2) i) =
        fun p ↦ Real.sin (p.2 0) := by rfl
    rw [this]
    exact (Real.continuous_sin.comp ((continuous_apply 0).comp continuous_snd)).measurable
  · have hFx0 : F x₀ = 1 := by dsimp [F, x₀]; rw [Real.cos_pi_div_two, sub_zero]
    have hTilde : avgradMomTildeT (1 / 3) 1 = 1 / 2 := by rw [avgradMomTildeT_def]; norm_num
    have hs1β₂ : Real.sqrt (1 - (3 / 4 : ℝ)) = 1 / 2 := by
      rw [show (1 - (3 / 4 : ℝ)) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hrand : avgradMomRandomGradSq μ x₀ gradF 16 40000 (1 / 3) (3 / 4) gradf 1
        (fun _ ↦ ()) = 1 := by
      rw [avgradMomRandomGradSq_def]
      simp only [Finset.range_one, Finset.sum_singleton, avgradMomX_zero]
      have hnorm : ‖gradF x₀‖ ^ 2 = 1 := by
        simp [EuclideanSpace.norm_sq_eq, gradF, x₀, Real.sin_pi_div_two]
      have hexp : avgradMomExpect μ 1 (fun _ ↦ ‖gradF x₀‖ ^ 2) (fun _ ↦ ()) = 1 := by
        rw [hnorm, avgradMomExpect_def, congrFun (condExpAfter_const μ 0 1 1) _]
      have hw : avgradMomWeight (1 / 3) 1 0 = 2 / 3 := by rw [avgradMomWeight_def]; norm_num
      rw [hexp, hw]; norm_num
    have hlog_nonneg : 0 ≤ Real.log (1 + 1 ^ 2 * (1 : ℝ) / (40000 * (1 - 3 / 4))) :=
      Real.log_nonneg (by norm_num)
    have hlog_le : Real.log (1 + 1 ^ 2 * (1 : ℝ) / (40000 * (1 - 3 / 4))) ≤ 1 / 10000 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 10000)
      ring_nf at h ⊢; linarith
    have hsqrt23 : (1 / 6 : ℝ) ≤ Real.sqrt (1 - 1 / 3) := by
      rw [show (1 / 6 : ℝ) = Real.sqrt ((1 / 6 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hdiv_le : 12 * (1 : ℝ) ^ 2 / Real.sqrt (1 - 1 / 3) ≤
        12 * (1 : ℝ) ^ 2 / ((1 - 3 / 4) * (1 - 1 / 3)) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) ?_
      linarith
    dsimp only
    rw [hFx0, hTilde, hs1β₂, hrand, Nat.cast_one, Real.sqrt_one]
    constructor
    · nlinarith
    · norm_num at hlog_le ⊢; linarith

end Papers.arxiv_2401_08893
