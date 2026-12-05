module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changxiao Cai and Jiacheng Zhang, "Minimax-optimal trust-aware multi-armed bandits",
arXiv:2410.03651 (v1), https://arxiv.org/abs/2410.03651. Original paper copyright (c) 2024
Changxiao Cai and Jiacheng Zhang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.Martingale.Transform.Basic

import PaperLib.Probability.Martingale.Concentration

/-!
# Concentration, Divergence, and Harmonic Sum Lemmas for Trust-Aware Bandits

This module formalizes the supporting probability concentration inequalities, Bernoulli
Kullback–Leibler divergence bounds, and elementary logarithmic and harmonic sum inequalities used
in Appendices A, B, and C of Changxiao Cai and Jiacheng Zhang, *"Minimax-optimal trust-aware
multi-armed bandits"* (`arXiv:2410.03651v1`):

1. **Lemma 1: Freedman's inequality** (`proof-lb.tex:102–115`):
   - Finite-horizon exponential tail bound Eq. (17) (`proof-lb.tex:109`):
     `Papers.arxiv_2410_03651.freedman_max_ge_and_quadVar_le_exp`,
     `Papers.arxiv_2410_03651.freedman_max_gt_and_quadVar_le_exp`,
     `Papers.arxiv_2410_03651.Martingale.freedman_max_ge_and_quadVar_le_exp`, and
     `Papers.arxiv_2410_03651.Martingale.freedman_max_gt_and_quadVar_le_exp`.
   - Quantile tail bound Eq. (18) (`proof-lb.tex:113`):
     `Papers.arxiv_2410_03651.freedman_exp_le_delta`,
     `Papers.arxiv_2410_03651.freedman_max_ge_quantile_and_quadVar_le_delta`,
     `Papers.arxiv_2410_03651.freedman_max_gt_quantile_and_quadVar_le_delta`,
     `Papers.arxiv_2410_03651.Martingale.freedman_max_ge_quantile_and_quadVar_le_delta`, and
     `Papers.arxiv_2410_03651.Martingale.freedman_max_gt_quantile_and_quadVar_le_delta`.
2. **Lemma 2: Bernoulli KL divergence upper bounds** (`proof-minimax-lb.tex:35–45`):
   - General chi-squared bound Eq. (53) (`proof-minimax-lb.tex:37`):
     `Papers.arxiv_2410_03651.binaryKL_le_ofReal_sq_sub_div` and
     `Papers.arxiv_2410_03651.toReal_binaryKL_le_sq_sub_div`.
   - Quadratic bound on `[1/4, 3/4]` Eq. (54) (`proof-minimax-lb.tex:42`):
     `Papers.arxiv_2410_03651.binaryKL_le_ofReal_eight_mul_sq_sub` and
     `Papers.arxiv_2410_03651.toReal_binaryKL_le_eight_mul_sq_sub`.
3. **Elementary logarithmic and harmonic sum comparison inequalities** (`proof-lb.tex` and
   `proof-ub.tex`):
   - Logarithmic increment bounds `1 / (x + 1) ≤ log (x + 1) - log x ≤ 1 / x` for `x > 0`
     (`Papers.arxiv_2410_03651.one_div_add_one_le_log_add_one_sub_log`,
     `Papers.arxiv_2410_03651.log_add_one_sub_log_le_one_div`).
   - Telescoping harmonic and shifted-harmonic sum bounds
     (`Papers.arxiv_2410_03651.sum_Ico_one_div_add_one_le_log_div`,
     `Papers.arxiv_2410_03651.sum_Ico_one_div_add_add_one_le_log_sub_log`,
     `Papers.arxiv_2410_03651.log_sub_log_le_sum_Ico_one_div_add`).
   - Linear bounds `x / 2 ≤ log (1 + x) ≤ x` on `[0, 1]` (`proof-ub.tex:90, 110, 158`,
     `Papers.arxiv_2410_03651.half_mul_le_log_one_add`,
     `Papers.arxiv_2410_03651.div_two_le_log_one_add`,
     `Papers.arxiv_2410_03651.log_one_add_le`).

## Main declarations

* `Papers.arxiv_2410_03651.freedman_max_ge_and_quadVar_le_exp`,
  `Papers.arxiv_2410_03651.freedman_max_gt_and_quadVar_le_exp`,
  `Papers.arxiv_2410_03651.Martingale.freedman_max_ge_and_quadVar_le_exp`,
  `Papers.arxiv_2410_03651.Martingale.freedman_max_gt_and_quadVar_le_exp`: finite-horizon
  Freedman exponential tail inequality (Lemma 1, Eq. (17), `proof-lb.tex:109`).
* `Papers.arxiv_2410_03651.freedman_exp_le_delta`,
  `Papers.arxiv_2410_03651.freedman_max_ge_quantile_and_quadVar_le_delta`,
  `Papers.arxiv_2410_03651.freedman_max_gt_quantile_and_quadVar_le_delta`,
  `Papers.arxiv_2410_03651.Martingale.freedman_max_ge_quantile_and_quadVar_le_delta`,
  `Papers.arxiv_2410_03651.Martingale.freedman_max_gt_quantile_and_quadVar_le_delta`:
  finite-horizon Freedman quantile tail inequality (Lemma 1, Eq. (18), `proof-lb.tex:113`).
* `Papers.arxiv_2410_03651.binaryKL_le_ofReal_sq_sub_div`,
  `Papers.arxiv_2410_03651.toReal_binaryKL_le_sq_sub_div`: Bernoulli KL divergence upper bound by
  `(a - b)^2 / (b (1 - b))` (Lemma 2, Eq. (53), `proof-minimax-lb.tex:37`).
* `Papers.arxiv_2410_03651.binaryKL_le_ofReal_eight_mul_sq_sub`,
  `Papers.arxiv_2410_03651.toReal_binaryKL_le_eight_mul_sq_sub`: Bernoulli KL divergence upper
  bound by `8 (a - b)^2` when `|b - 1/2| ≤ 1/4` (Lemma 2, Eq. (54), `proof-minimax-lb.tex:42`).
* `Papers.arxiv_2410_03651.one_div_add_one_le_log_add_one_sub_log`,
  `Papers.arxiv_2410_03651.log_add_one_sub_log_le_one_div`,
  `Papers.arxiv_2410_03651.sum_Ico_one_div_add_one_le_log_div`,
  `Papers.arxiv_2410_03651.sum_Ico_one_div_add_add_one_le_log_sub_log`,
  `Papers.arxiv_2410_03651.log_sub_log_le_sum_Ico_one_div_add`,
  `Papers.arxiv_2410_03651.div_two_le_log_one_add`,
  `Papers.arxiv_2410_03651.half_mul_le_log_one_add`,
  `Papers.arxiv_2410_03651.log_one_add_le`: logarithmic and harmonic sum inequalities for
  Appendices A–B.

## Source correspondence

* Lemma 1 (`proof-lb.tex:102–115`):
  - Eq. (17) (`proof-lb.tex:109`): `Papers.arxiv_2410_03651.freedman_max_gt_and_quadVar_le_exp`,
    `Papers.arxiv_2410_03651.Martingale.freedman_max_gt_and_quadVar_le_exp`,
    `Papers.arxiv_2410_03651.freedman_max_ge_and_quadVar_le_exp`,
    `Papers.arxiv_2410_03651.Martingale.freedman_max_ge_and_quadVar_le_exp`.
  - Eq. (18) (`proof-lb.tex:113`): `Papers.arxiv_2410_03651.freedman_exp_le_delta`,
    `Papers.arxiv_2410_03651.freedman_max_gt_quantile_and_quadVar_le_delta`,
    `Papers.arxiv_2410_03651.Martingale.freedman_max_gt_quantile_and_quadVar_le_delta`,
    `Papers.arxiv_2410_03651.freedman_max_ge_quantile_and_quadVar_le_delta`,
    `Papers.arxiv_2410_03651.Martingale.freedman_max_ge_quantile_and_quadVar_le_delta`.
* Lemma 2 (`proof-minimax-lb.tex:35–45`):
  - Eq. (53) (`proof-minimax-lb.tex:37`):
    `Papers.arxiv_2410_03651.binaryKL_le_ofReal_sq_sub_div`,
    `Papers.arxiv_2410_03651.toReal_binaryKL_le_sq_sub_div`.
  - Eq. (54) (`proof-minimax-lb.tex:42`):
    `Papers.arxiv_2410_03651.binaryKL_le_ofReal_eight_mul_sq_sub`,
    `Papers.arxiv_2410_03651.toReal_binaryKL_le_eight_mul_sq_sub`.
* Harmonic sum and logarithmic inequalities (`proof-lb.tex:182, 232`
  and `proof-ub.tex:39, 60, 90, 110, 158`):
  `Papers.arxiv_2410_03651.one_div_add_one_le_log_add_one_sub_log`,
  `Papers.arxiv_2410_03651.log_add_one_sub_log_le_one_div`,
  `Papers.arxiv_2410_03651.sum_Ico_one_div_add_one_le_log_div`,
  `Papers.arxiv_2410_03651.sum_Ico_one_div_add_add_one_le_log_sub_log`,
  `Papers.arxiv_2410_03651.log_sub_log_le_sum_Ico_one_div_add`,
  `Papers.arxiv_2410_03651.div_two_le_log_one_add`,
  `Papers.arxiv_2410_03651.half_mul_le_log_one_add`,
  `Papers.arxiv_2410_03651.log_one_add_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_03651

/-! ### Lemma 1: Freedman's inequality (`proof-lb.tex:102–115`) -/

section Freedman

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private lemma memLp_two_of_ae_abs_increment_le [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : StronglyAdapted ℱ S) (hS0 : S 0 =ᵐ[μ] 0) {R : ℝ}
    (hR : ∀ k, ∀ᵐ ω ∂μ, |S (k + 1) ω - S k ω| ≤ R) (n : ℕ) :
    MemLp (S n) 2 μ := by
  have hbdd : ∀ m, ∀ᵐ ω ∂μ, |S m ω| ≤ m * R := fun m ↦ by
    induction m with
    | zero =>
      filter_upwards [hS0] with ω hω
      simp only [Pi.zero_apply, hω, abs_zero, Nat.cast_zero, zero_mul, le_rfl]
    | succ k ih =>
      filter_upwards [ih, hR k] with ω h1 h2
      have htri : |S (k + 1) ω| ≤ |S k ω| + |S (k + 1) ω - S k ω| := by
        simpa only [add_sub_cancel] using abs_add_le (S k ω) (S (k + 1) ω - S k ω)
      push_cast
      linarith
  refine MemLp.of_bound ((hS n).mono (ℱ.le n)).aestronglyMeasurable (n * R) ?_
  filter_upwards [hbdd n] with ω hω
  simpa only [Real.norm_eq_abs] using hω

/-- **Finite-horizon Freedman inequality (`≤` version of Lemma 1, Eq. (17), `proof-lb.tex:109`)**:
for a square-integrable supermartingale `S` on a probability space with `S 0 =ᵐ[μ] 0` and one-step
increments bounded above by `R ≥ 0` almost surely, for every horizon `n : ℕ`, threshold `τ ≥ 0`,
and variance bound `v > 0`,
`μ.real {ω | (∃ i ≤ n, τ ≤ S i ω) ∧ predictableQuadVariation S ℱ μ n ω ≤ v} ≤
Real.exp (-τ ^ 2 / (2 * (v + R * τ / 3)))`. -/
theorem freedman_max_ge_and_quadVar_le_exp [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : Supermartingale S ℱ μ) (hS0 : S 0 =ᵐ[μ] 0)
    (hL2 : ∀ k, MemLp (S k) 2 μ) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ k, ∀ᵐ ω ∂μ, S (k + 1) ω - S k ω ≤ R) (n : ℕ) {τ v : ℝ}
    (hτ : 0 ≤ τ) (hv : 0 < v) :
    μ.real {ω | (∃ i ≤ n, τ ≤ S i ω) ∧ predictableQuadVariation S ℱ μ n ω ≤ v} ≤
      Real.exp (-τ ^ 2 / (2 * (v + R * τ / 3))) := by
  have hae : ({ω | (∃ i ≤ n, τ ≤ S i ω) ∧ predictableQuadVariation S ℱ μ n ω ≤ v} : Set Ω) ≤ᵐ[μ]
      {ω | ∃ i : ℕ, τ ≤ S i ω ∧ predictableQuadVariation S ℱ μ i ω ≤ v} := by
    filter_upwards [ae_monotone_predictableQuadVariation S ℱ μ] with ω hmono hω
    rcases hω with ⟨⟨i, hin, hτi⟩, hvn⟩
    exact ⟨i, hτi, (hmono hin).trans hvn⟩
  have hmeas :
      μ.real {ω | (∃ i ≤ n, τ ≤ S i ω) ∧ predictableQuadVariation S ℱ μ n ω ≤ v} ≤
        μ.real {ω | ∃ i : ℕ, τ ≤ S i ω ∧ predictableQuadVariation S ℱ μ i ω ≤ v} :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hae)
  exact hmeas.trans
    (hS.measureReal_exists_ge_and_predictableQuadVariation_le hS0 hL2 hR0 hR hτ hv)

/-- **Finite-horizon Freedman inequality (Lemma 1, Eq. (17), `proof-lb.tex:109`)**:
for a square-integrable supermartingale `S` on a probability space with `S 0 =ᵐ[μ] 0` and one-step
increments bounded above by `R ≥ 0` almost surely, for every horizon `n : ℕ`, threshold `τ ≥ 0`,
and variance bound `v > 0`,
`μ.real {ω | (∃ i ∈ Finset.Icc 1 n, τ < S i ω) ∧ predictableQuadVariation S ℱ μ n ω ≤ v} ≤
Real.exp (-τ ^ 2 / (2 * (v + R * τ / 3)))`. -/
theorem freedman_max_gt_and_quadVar_le_exp [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : Supermartingale S ℱ μ) (hS0 : S 0 =ᵐ[μ] 0)
    (hL2 : ∀ k, MemLp (S k) 2 μ) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ k, ∀ᵐ ω ∂μ, S (k + 1) ω - S k ω ≤ R) (n : ℕ) {τ v : ℝ}
    (hτ : 0 ≤ τ) (hv : 0 < v) :
    μ.real {ω | (∃ i ∈ Finset.Icc 1 n, τ < S i ω) ∧ predictableQuadVariation S ℱ μ n ω ≤ v} ≤
      Real.exp (-τ ^ 2 / (2 * (v + R * τ / 3))) := by
  have hsub :
      {ω | (∃ i ∈ Finset.Icc 1 n, τ < S i ω) ∧ predictableQuadVariation S ℱ μ n ω ≤ v} ⊆
        {ω | (∃ i ≤ n, τ ≤ S i ω) ∧ predictableQuadVariation S ℱ μ n ω ≤ v} := by
    rintro ω ⟨⟨i, hi, hτi⟩, hvn⟩
    exact ⟨⟨i, (Finset.mem_Icc.mp hi).2, hτi.le⟩, hvn⟩
  exact (measureReal_mono hsub).trans
    (freedman_max_ge_and_quadVar_le_exp hS hS0 hL2 hR0 hR n hτ hv)

/-- **Finite-horizon Freedman inequality for martingales (`≤` version of Lemma 1, Eq. (17),
`proof-lb.tex:109`)**: for a martingale `S` on a probability space with `S 0 =ᵐ[μ] 0` and two-sided
bounded increments `|S (k + 1) - S k| ≤ R` almost surely (`R ≥ 0`), for every horizon `n : ℕ`,
threshold `τ ≥ 0`, and variance bound `v > 0`,
`μ.real {ω | (∃ i ≤ n, τ ≤ S i ω) ∧ predictableQuadVariation S ℱ μ n ω ≤ v} ≤
Real.exp (-τ ^ 2 / (2 * (v + R * τ / 3)))`. -/
theorem Martingale.freedman_max_ge_and_quadVar_le_exp [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : MeasureTheory.Martingale S ℱ μ) (hS0 : S 0 =ᵐ[μ] 0)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ k, ∀ᵐ ω ∂μ, |S (k + 1) ω - S k ω| ≤ R)
    (n : ℕ) {τ v : ℝ} (hτ : 0 ≤ τ) (hv : 0 < v) :
    μ.real {ω | (∃ i ≤ n, τ ≤ S i ω) ∧ predictableQuadVariation S ℱ μ n ω ≤ v} ≤
      Real.exp (-τ ^ 2 / (2 * (v + R * τ / 3))) := by
  have hL2 : ∀ k, MemLp (S k) 2 μ :=
    memLp_two_of_ae_abs_increment_le hS.stronglyAdapted hS0 hR
  have hR_upper : ∀ k, ∀ᵐ ω ∂μ, S (k + 1) ω - S k ω ≤ R := fun k ↦ by
    filter_upwards [hR k] with ω hω using (le_abs_self _).trans hω
  exact Papers.arxiv_2410_03651.freedman_max_ge_and_quadVar_le_exp
    hS.supermartingale hS0 hL2 hR0 hR_upper n hτ hv

/-- **Finite-horizon Freedman inequality for martingales (Lemma 1, Eq. (17), `proof-lb.tex:109`)**:
for a martingale `S` on a probability space with `S 0 =ᵐ[μ] 0` and two-sided bounded increments
`|S (k + 1) - S k| ≤ R` almost surely (`R ≥ 0`), for every horizon `n : ℕ`, threshold `τ ≥ 0`,
and variance bound `v > 0`,
`μ.real {ω | (∃ i ∈ Finset.Icc 1 n, τ < S i ω) ∧ predictableQuadVariation S ℱ μ n ω ≤ v} ≤
Real.exp (-τ ^ 2 / (2 * (v + R * τ / 3)))`. -/
theorem Martingale.freedman_max_gt_and_quadVar_le_exp [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : MeasureTheory.Martingale S ℱ μ) (hS0 : S 0 =ᵐ[μ] 0)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ k, ∀ᵐ ω ∂μ, |S (k + 1) ω - S k ω| ≤ R)
    (n : ℕ) {τ v : ℝ} (hτ : 0 ≤ τ) (hv : 0 < v) :
    μ.real {ω | (∃ i ∈ Finset.Icc 1 n, τ < S i ω) ∧ predictableQuadVariation S ℱ μ n ω ≤ v} ≤
      Real.exp (-τ ^ 2 / (2 * (v + R * τ / 3))) := by
  have hL2 : ∀ k, MemLp (S k) 2 μ :=
    memLp_two_of_ae_abs_increment_le hS.stronglyAdapted hS0 hR
  have hR_upper : ∀ k, ∀ᵐ ω ∂μ, S (k + 1) ω - S k ω ≤ R := fun k ↦ by
    filter_upwards [hR k] with ω hω using (le_abs_self _).trans hω
  exact Papers.arxiv_2410_03651.freedman_max_gt_and_quadVar_le_exp
    hS.supermartingale hS0 hL2 hR0 hR_upper n hτ hv

/-- Algebraic quantile comparison for Freedman's inequality (Lemma 1, Eq. (17) $\Rightarrow$
Eq. (18), `proof-lb.tex:109–114`): for `R ≥ 0`, `v > 0`, `0 < δ < 1`, and any threshold
`τ ≥ max (3 * R * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ)))`,
`Real.exp (-τ ^ 2 / (2 * (v + R * τ / 3))) ≤ δ`. -/
theorem freedman_exp_le_delta {R v δ τ : ℝ} (hR : 0 ≤ R) (hv : 0 < v)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ : max (3 * R * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) ≤ τ) :
    Real.exp (-τ ^ 2 / (2 * (v + R * τ / 3))) ≤ δ := by
  set L : ℝ := Real.log (1 / δ)
  have h1δ : 1 < 1 / δ := one_lt_one_div hδ0 hδ1
  have hL : 0 < L := Real.log_pos h1δ
  have hτ1 : 3 * R * L ≤ τ := (le_max_left _ _).trans hτ
  have hτ2 : √(3 * v * L) ≤ τ := (le_max_right _ _).trans hτ
  have hτ0 : 0 ≤ τ := (Real.sqrt_nonneg _).trans hτ2
  have hvL_sq : 3 * v * L ≤ τ ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hτ2 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hRL_sq : 3 * R * L * τ ≤ τ ^ 2 := by
    simpa only [sq] using mul_le_mul_of_nonneg_right hτ1 hτ0
  have hD : 0 < 2 * (v + R * τ / 3) := by positivity
  have hDL : 2 * (v + R * τ / 3) * L ≤ τ ^ 2 := by
    nlinarith [sq_nonneg τ]
  have hquot : -τ ^ 2 / (2 * (v + R * τ / 3)) ≤ -L := by
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hD]
    linarith
  have hexpL : Real.exp (-L) = δ := by
    dsimp [L]
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
  exact (Real.exp_le_exp.mpr hquot).trans_eq hexpL

/-- **Quantile form of Freedman's inequality (`≤` version of Lemma 1, Eq. (18),
`proof-lb.tex:113`)**: for a square-integrable supermartingale `S` on a probability space with
`S 0 =ᵐ[μ] 0` and one-step increments bounded above by `R ≥ 0` almost surely, for every `n : ℕ`,
`v > 0`, and `δ ∈ Set.Ioo (0 : ℝ) 1`,
`μ.real {ω | (∃ i ≤ n, max (3 * R * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) ≤ S i ω) ∧
predictableQuadVariation S ℱ μ n ω ≤ v} ≤ δ`. -/
theorem freedman_max_ge_quantile_and_quadVar_le_delta [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : Supermartingale S ℱ μ) (hS0 : S 0 =ᵐ[μ] 0)
    (hL2 : ∀ k, MemLp (S k) 2 μ) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ k, ∀ᵐ ω ∂μ, S (k + 1) ω - S k ω ≤ R) (n : ℕ) {v δ : ℝ}
    (hv : 0 < v) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    μ.real {ω | (∃ i ≤ n,
        max (3 * R * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) ≤ S i ω) ∧
      predictableQuadVariation S ℱ μ n ω ≤ v} ≤ δ := by
  have hτ0 : 0 ≤ max (3 * R * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) :=
    (Real.sqrt_nonneg _).trans (le_max_right _ _)
  exact (freedman_max_ge_and_quadVar_le_exp hS hS0 hL2 hR0 hR n hτ0 hv).trans
    (freedman_exp_le_delta hR0 hv hδ.1 hδ.2 le_rfl)

/-- **Quantile form of Freedman's inequality (Lemma 1, Eq. (18), `proof-lb.tex:113`)**:
for a square-integrable supermartingale `S` on a probability space with `S 0 =ᵐ[μ] 0` and one-step
increments bounded above by `R ≥ 0` almost surely, for every `n : ℕ`, `v > 0`, and
`δ ∈ Set.Ioo (0 : ℝ) 1`,
`μ.real {ω | (∃ i ∈ Finset.Icc 1 n, max (3 * R * Real.log (1 / δ))
(√(3 * v * Real.log (1 / δ))) < S i ω) ∧ predictableQuadVariation S ℱ μ n ω ≤ v} ≤ δ`. -/
theorem freedman_max_gt_quantile_and_quadVar_le_delta [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : Supermartingale S ℱ μ) (hS0 : S 0 =ᵐ[μ] 0)
    (hL2 : ∀ k, MemLp (S k) 2 μ) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ k, ∀ᵐ ω ∂μ, S (k + 1) ω - S k ω ≤ R) (n : ℕ) {v δ : ℝ}
    (hv : 0 < v) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    μ.real {ω | (∃ i ∈ Finset.Icc 1 n,
        max (3 * R * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) < S i ω) ∧
      predictableQuadVariation S ℱ μ n ω ≤ v} ≤ δ := by
  have hτ0 : 0 ≤ max (3 * R * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) :=
    (Real.sqrt_nonneg _).trans (le_max_right _ _)
  exact (freedman_max_gt_and_quadVar_le_exp hS hS0 hL2 hR0 hR n hτ0 hv).trans
    (freedman_exp_le_delta hR0 hv hδ.1 hδ.2 le_rfl)

/-- **Quantile form of Freedman's inequality for martingales (`≤` version of Lemma 1, Eq. (18),
`proof-lb.tex:113`)**: for a martingale `S` on a probability space with `S 0 =ᵐ[μ] 0` and two-sided
bounded increments `|S (k + 1) - S k| ≤ R` almost surely (`R ≥ 0`), for every `n : ℕ`, `v > 0`,
and `δ ∈ Set.Ioo (0 : ℝ) 1`,
`μ.real {ω | (∃ i ≤ n, max (3 * R * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) ≤ S i ω) ∧
predictableQuadVariation S ℱ μ n ω ≤ v} ≤ δ`. -/
theorem Martingale.freedman_max_ge_quantile_and_quadVar_le_delta [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : MeasureTheory.Martingale S ℱ μ) (hS0 : S 0 =ᵐ[μ] 0)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ k, ∀ᵐ ω ∂μ, |S (k + 1) ω - S k ω| ≤ R)
    (n : ℕ) {v δ : ℝ} (hv : 0 < v) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    μ.real {ω | (∃ i ≤ n,
        max (3 * R * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) ≤ S i ω) ∧
      predictableQuadVariation S ℱ μ n ω ≤ v} ≤ δ := by
  have hτ0 : 0 ≤ max (3 * R * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) :=
    (Real.sqrt_nonneg _).trans (le_max_right _ _)
  exact (Martingale.freedman_max_ge_and_quadVar_le_exp hS hS0 hR0 hR n hτ0 hv).trans
    (freedman_exp_le_delta hR0 hv hδ.1 hδ.2 le_rfl)

/-- **Quantile form of Freedman's inequality for martingales (Lemma 1, Eq. (18),
`proof-lb.tex:113`)**: for a martingale `S` on a probability space with `S 0 =ᵐ[μ] 0` and two-sided
bounded increments `|S (k + 1) - S k| ≤ R` almost surely (`R ≥ 0`), for every `n : ℕ`, `v > 0`,
and `δ ∈ Set.Ioo (0 : ℝ) 1`,
`μ.real {ω | (∃ i ∈ Finset.Icc 1 n, max (3 * R * Real.log (1 / δ))
(√(3 * v * Real.log (1 / δ))) < S i ω) ∧ predictableQuadVariation S ℱ μ n ω ≤ v} ≤ δ`. -/
theorem Martingale.freedman_max_gt_quantile_and_quadVar_le_delta [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : MeasureTheory.Martingale S ℱ μ) (hS0 : S 0 =ᵐ[μ] 0)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ k, ∀ᵐ ω ∂μ, |S (k + 1) ω - S k ω| ≤ R)
    (n : ℕ) {v δ : ℝ} (hv : 0 < v) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    μ.real {ω | (∃ i ∈ Finset.Icc 1 n,
        max (3 * R * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) < S i ω) ∧
      predictableQuadVariation S ℱ μ n ω ≤ v} ≤ δ := by
  have hτ0 : 0 ≤ max (3 * R * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) :=
    (Real.sqrt_nonneg _).trans (le_max_right _ _)
  exact (Martingale.freedman_max_gt_and_quadVar_le_exp hS hS0 hR0 hR n hτ0 hv).trans
    (freedman_exp_le_delta hR0 hv hδ.1 hδ.2 le_rfl)

end Freedman

/-! ### Lemma 2: Bernoulli KL divergence bounds (`proof-minimax-lb.tex`) -/

section BernoulliKL

private lemma mul_log_div_le_sub_add_sq_div {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p * Real.log (p / q) ≤ p - q + (p - q) ^ 2 / q := by
  rcases hp.eq_or_lt with rfl | hp
  · have h0 : (0 : ℝ) - q + (0 - q) ^ 2 / q = 0 := by
      field_simp
      ring
    linarith
  · have hlog : Real.log (p / q) ≤ p / q - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hp hq)
    have hmul : p * Real.log (p / q) ≤ p * (p / q - 1) :=
      mul_le_mul_of_nonneg_left hlog hp.le
    have hident : p * (p / q - 1) = p - q + (p - q) ^ 2 / q := by
      field_simp
      ring
    linarith

/-- **Bernoulli KL divergence chi-squared upper bound in `ℝ≥0∞` (Lemma 2, Eq. (53),
`proof-minimax-lb.tex:37`)**: for any `a, b : unitInterval` with
`0 < (b : ℝ)` and `(b : ℝ) < 1`,
`InformationTheory.binaryKL a b ≤ ENNReal.ofReal (((a : ℝ) - b) ^ 2 / ((b : ℝ) * (1 - b)))`. -/
theorem binaryKL_le_ofReal_sq_sub_div (a b : unitInterval)
    (hb0 : 0 < (b : ℝ)) (hb1 : (b : ℝ) < 1) :
    InformationTheory.binaryKL a b ≤
      ENNReal.ofReal (((a : ℝ) - b) ^ 2 / ((b : ℝ) * (1 - b))) := by
  rw [InformationTheory.binaryKL_of_pos_of_lt_one a hb0 hb1]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb1' : 0 < 1 - (b : ℝ) := sub_pos.mpr hb1
  have h1 := mul_log_div_le_sub_add_sq_div (unitInterval.nonneg a) hb0
  have h2 := mul_log_div_le_sub_add_sq_div (unitInterval.one_sub_nonneg a) hb1'
  have hsum : ((a : ℝ) - b) + ((a : ℝ) - b) ^ 2 / (b : ℝ) +
      ((1 - (a : ℝ)) - (1 - (b : ℝ)) + ((1 - (a : ℝ)) - (1 - (b : ℝ))) ^ 2 / (1 - (b : ℝ))) =
      ((a : ℝ) - b) ^ 2 / ((b : ℝ) * (1 - b)) := by
    field_simp
    ring
  linarith

/-- **Bernoulli KL divergence chi-squared upper bound in `ℝ` (Lemma 2, Eq. (53),
`proof-minimax-lb.tex:37`)**: for any `a, b : unitInterval` with
`0 < (b : ℝ)` and `(b : ℝ) < 1`,
`(InformationTheory.binaryKL a b).toReal ≤ ((a : ℝ) - b) ^ 2 / ((b : ℝ) * (1 - b))`. -/
theorem toReal_binaryKL_le_sq_sub_div (a b : unitInterval)
    (hb0 : 0 < (b : ℝ)) (hb1 : (b : ℝ) < 1) :
    (InformationTheory.binaryKL a b).toReal ≤
      ((a : ℝ) - b) ^ 2 / ((b : ℝ) * (1 - b)) := by
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (binaryKL_le_ofReal_sq_sub_div a b hb0 hb1)
  have hnonneg : 0 ≤ ((a : ℝ) - b) ^ 2 / ((b : ℝ) * (1 - b)) :=
    div_nonneg (sq_nonneg _) (mul_nonneg hb0.le (sub_pos.mpr hb1).le)
  rwa [ENNReal.toReal_ofReal hnonneg] at hle

/-- **Bernoulli KL divergence quadratic upper bound on `[1/4, 3/4]` in `ℝ≥0∞` (Lemma 2, Eq. (54),
`proof-minimax-lb.tex:42`)**: for any `a, b : unitInterval` with
`|(b : ℝ) - 1 / 2| ≤ 1 / 4`,
`InformationTheory.binaryKL a b ≤ ENNReal.ofReal (8 * ((a : ℝ) - b) ^ 2)`. -/
theorem binaryKL_le_ofReal_eight_mul_sq_sub (a b : unitInterval)
    (hb : |(b : ℝ) - 1 / 2| ≤ 1 / 4) :
    InformationTheory.binaryKL a b ≤ ENNReal.ofReal (8 * ((a : ℝ) - b) ^ 2) := by
  have hbounds := abs_sub_le_iff.mp hb
  have hb_ge : (1 : ℝ) / 4 ≤ (b : ℝ) := by linarith
  have hb_le : (b : ℝ) ≤ 3 / 4 := by linarith
  have hb0 : 0 < (b : ℝ) := by linarith
  have hb1 : (b : ℝ) < 1 := by linarith
  have hprod : (1 : ℝ) / 8 ≤ (b : ℝ) * (1 - b) := by nlinarith
  have hdiv : ((a : ℝ) - b) ^ 2 / ((b : ℝ) * (1 - b)) ≤ 8 * ((a : ℝ) - b) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((a : ℝ) - b)]
  exact (binaryKL_le_ofReal_sq_sub_div a b hb0 hb1).trans (ENNReal.ofReal_le_ofReal hdiv)

/-- **Bernoulli KL divergence quadratic upper bound on `[1/4, 3/4]` in `ℝ` (Lemma 2, Eq. (54),
`proof-minimax-lb.tex:42`)**: for any `a, b : unitInterval` with
`|(b : ℝ) - 1 / 2| ≤ 1 / 4`,
`(InformationTheory.binaryKL a b).toReal ≤ 8 * ((a : ℝ) - b) ^ 2`. -/
theorem toReal_binaryKL_le_eight_mul_sq_sub (a b : unitInterval)
    (hb : |(b : ℝ) - 1 / 2| ≤ 1 / 4) :
    (InformationTheory.binaryKL a b).toReal ≤ 8 * ((a : ℝ) - b) ^ 2 := by
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (binaryKL_le_ofReal_eight_mul_sq_sub a b hb)
  rwa [ENNReal.toReal_ofReal (by positivity)] at hle

end BernoulliKL

/-! ### Elementary logarithmic and harmonic sum comparison inequalities (Appendices A and B) -/

section HarmonicAndLogBounds

/-- For every `x > 0`, `1 / (x + 1) ≤ Real.log (x + 1) - Real.log x`. -/
theorem one_div_add_one_le_log_add_one_sub_log {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x := by
  have hx1 : 0 < x + 1 := by linarith
  have hlog : Real.log (x / (x + 1)) ≤ x / (x + 1) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hx hx1)
  rw [Real.log_div hx.ne' hx1.ne'] at hlog
  have hident : x / (x + 1) - 1 = -(1 / (x + 1)) := by
    field_simp
    ring
  linarith

/-- For every `x > 0`, `Real.log (x + 1) - Real.log x ≤ 1 / x`. -/
theorem log_add_one_sub_log_le_one_div {x : ℝ} (hx : 0 < x) :
    Real.log (x + 1) - Real.log x ≤ 1 / x := by
  have hx1 : 0 < x + 1 := by linarith
  have hlog : Real.log ((x + 1) / x) ≤ (x + 1) / x - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hx1 hx)
  rw [Real.log_div hx1.ne' hx.ne'] at hlog
  have hident : (x + 1) / x - 1 = 1 / x := by
    field_simp
    ring
  linarith

private lemma sum_Ico_sub (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (f (j + 1) - f j) = f b - f a := by
  rw [Finset.sum_Ico_eq_sub _ hab, Finset.sum_range_sub, Finset.sum_range_sub]
  ring

/-- Shifted harmonic sum upper bound by telescoping logarithms: for `a ≤ b` and `0 < c + a`,
`∑ j ∈ Finset.Ico a b, (1 / (c + (j : ℝ) + 1)) ≤ Real.log (c + b) - Real.log (c + a)`. -/
theorem sum_Ico_one_div_add_add_one_le_log_sub_log {a b : ℕ} {c : ℝ}
    (hab : a ≤ b) (hca : 0 < c + a) :
    ∑ j ∈ Finset.Ico a b, (1 / (c + (j : ℝ) + 1)) ≤
      Real.log (c + b) - Real.log (c + a) := by
  calc ∑ j ∈ Finset.Ico a b, (1 / (c + (j : ℝ) + 1))
      ≤ ∑ j ∈ Finset.Ico a b, (Real.log (c + ((j + 1 : ℕ) : ℝ)) - Real.log (c + (j : ℝ))) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hja : (a : ℝ) ≤ j := Nat.cast_le.mpr (Finset.mem_Ico.mp hj).1
        have hcj : 0 < c + j := by linarith
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
          one_div_add_one_le_log_add_one_sub_log hcj
    _ = Real.log (c + b) - Real.log (c + a) :=
        sum_Ico_sub (fun j : ℕ ↦ Real.log (c + (j : ℝ))) hab

/-- Shifted harmonic sum lower bound by telescoping logarithms: for `a ≤ b` and `0 < c + a`,
`Real.log (c + b) - Real.log (c + a) ≤ ∑ j ∈ Finset.Ico a b, (1 / (c + (j : ℝ)))`. -/
theorem log_sub_log_le_sum_Ico_one_div_add {a b : ℕ} {c : ℝ}
    (hab : a ≤ b) (hca : 0 < c + a) :
    Real.log (c + b) - Real.log (c + a) ≤
      ∑ j ∈ Finset.Ico a b, (1 / (c + (j : ℝ))) := by
  calc Real.log (c + b) - Real.log (c + a)
      = ∑ j ∈ Finset.Ico a b, (Real.log (c + ((j + 1 : ℕ) : ℝ)) - Real.log (c + (j : ℝ))) :=
        (sum_Ico_sub (fun j : ℕ ↦ Real.log (c + (j : ℝ))) hab).symm
    _ ≤ ∑ j ∈ Finset.Ico a b, (1 / (c + (j : ℝ))) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hja : (a : ℝ) ≤ j := Nat.cast_le.mpr (Finset.mem_Ico.mp hj).1
        have hcj : 0 < c + j := by linarith
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
          log_add_one_sub_log_le_one_div hcj

/-- Harmonic sum upper bound (`proof-lb.tex:182, 232` and `proof-ub.tex:39`): for `1 ≤ a` and
`a ≤ b`, `∑ j ∈ Finset.Ico a b, (1 / ((j : ℝ) + 1)) ≤ Real.log ((b : ℝ) / a)`. -/
theorem sum_Ico_one_div_add_one_le_log_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (1 / ((j : ℝ) + 1)) ≤ Real.log ((b : ℝ) / a) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp ha))
  have hb_pos : (0 : ℝ) < b := ha_pos.trans_le (Nat.cast_le.mpr hab)
  have hle := sum_Ico_one_div_add_add_one_le_log_sub_log (c := 0) hab (by simpa using ha_pos)
  simpa only [zero_add, Real.log_div hb_pos.ne' ha_pos.ne'] using hle

/-- Elementary upper bound `Real.log (1 + x) ≤ x` for `x > -1` (`proof-ub.tex:110`). -/
theorem log_one_add_le {x : ℝ} (hx : -1 < x) :
    Real.log (1 + x) ≤ x := by
  have h1x : 0 < 1 + x := by linarith
  have hlog := Real.log_le_sub_one_of_pos h1x
  linarith

/-- Elementary lower bound `x / 2 ≤ Real.log (1 + x)` for `x ∈ [0, 1]`
(`proof-ub.tex:90, 158`). -/
theorem div_two_le_log_one_add {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x / 2 ≤ Real.log (1 + x) := by
  rcases hx with ⟨hx0, hx1⟩
  have h1x : 0 < 1 + x := by linarith
  have hlog : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) :=
    Real.one_sub_inv_le_log_of_pos h1x
  have hident : 1 - (1 + x)⁻¹ = x / (1 + x) := by
    field_simp
    ring
  have hrat : x / 2 ≤ 1 - (1 + x)⁻¹ := by
    rw [hident]
    exact div_le_div_of_nonneg_left hx0 h1x (by linarith)
  exact hrat.trans hlog

/-- Elementary lower bound `(1 / 2) * x ≤ Real.log (1 + x)` for `0 ≤ x` and `x ≤ 1`
(`proof-ub.tex:90, 158`). -/
theorem half_mul_le_log_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 / 2 : ℝ) * x ≤ Real.log (1 + x) := by
  simpa only [one_div_mul_eq_div] using div_two_le_log_one_add ⟨hx0, hx1⟩

end HarmonicAndLogBounds

end Papers.arxiv_2410_03651

end
