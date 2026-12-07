module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Levi, "A Simple Model of Inference
   Scaling Laws", arXiv:2410.16377 (v2), https://arxiv.org/abs/2410.16377. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.EulerMaclaurinZeta
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues

/-!
# Correlated Trials and Effective Number of Attempts

This module formalizes the correlated-trials inference scaling model from Section 3.3 of
Noam Levi, *A Simple Model of Inference Scaling Laws* (`arXiv:2410.16377v2`).

## Main declarations

- `effectiveTrials`: the effective number of independent trials
  $H_k(\kappa) = \sum_{i=1}^{k} i^{-\kappa}$ for $k \in \mathbb{N}$ and power-law decay exponent
  $\kappa \in \mathbb{R}$.
- `effectiveTrialsAsymp`: the Euler–Maclaurin asymptotic expression
  $\left(\frac{1}{2} - \frac{k}{\kappa - 1}\right) k^{-\kappa} + \zeta(\kappa)$.
- `corrPassAtK`, `corrHomogPassAtK`, and `corrHomogPassAtKAsymp`: the correlated-trial
  $\mathrm{pass@}k$ coverage functions (heterogeneous, homogeneous, and asymptotic).
- `effectiveTrials_pos`, `effectiveTrials_nonneg`, `effectiveTrials_le_self`,
  `effectiveTrials_strictMono_in_k`, `effectiveTrials_anti_in_kappa`,
  `effectiveTrials_strictAnti_in_kappa`, `corrHomogPassAtK_le_indep`: positivity, bounds, and
  strict monotonicity/antitonicity of effective trials and correlated coverage.
- `effectiveTrials_sub_asymp_zero`, `exists_abs_effectiveTrials_sub_asymp_le`,
  `tendsto_effectiveTrials_sub_asymp_atTop`, `effectiveTrials_isEquivalent_rpow`,
  `effectiveTrials_isEquivalent_atTop`: order-3 Euler–Maclaurin error bound $O(k^{-\kappa-1})$
  and asymptotic equivalence of $H_k(\kappa)$ for $\kappa \ge 0$, $\kappa \ne 1$.
- `corrHomogFailure_isEquivalent_atTop`, `tendsto_corrHomogPassAtK_sub_asymp_atTop`,
  `tendsto_effectiveTrials_atTop_of_le_one`, `tendsto_corrHomogPassAtK_atTop_of_le_one`,
  `tendsto_effectiveTrials_atTop_of_one_lt`, `tendsto_corrHomogPassAtK_atTop_of_one_lt`,
  `corrHomogPassAtK_lt_of_one_lt`: asymptotic equivalence and the phase-transition dichotomy
  between full asymptotic coverage $A$ ($\kappa \le 1$) and strict saturation strictly below $A$
  ($\kappa > 1$).
- `CorrelatedFitParams`, `llama3CorrelatedFit`, `gemma2CorrelatedFit`, `pythia28CorrelatedFit`,
  `quadraticDecayCorrelatedFit`: concrete LLM fit witnesses and $\kappa = 2$ saturation witness.

## Source correspondence

- `effectiveTrials` and `effectiveTrialsAsymp`: `main.tex`,
  Section 3.3, `\label{eq:keff}`.
- `corrPassAtK`, `corrHomogPassAtK`, and `corrHomogPassAtKAsymp`:
  `main.tex`, Section 3.3, `\label{eq:pass@k}`.
- Empirical LLM fit parameters (`llama3CorrelatedFit`, `gemma2CorrelatedFit`,
  `pythia28CorrelatedFit`) and saturating regime (`quadraticDecayCorrelatedFit`):
  `main.tex`, Figure 1 and Section 4.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology

open scoped Asymptotics

namespace Papers.arxiv_2410_16377

/-! ### Core Definitions -/

/-- Effective number of independent trials $H_k(\kappa) = \sum_{i=1}^{k} i^{-\kappa}$ under
power-law decay of trial correlation eigenvalues with exponent `κ`. -/
noncomputable def effectiveTrials (k : ℕ) (κ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) ^ (-κ)

/-- Large-$k$ Euler–Maclaurin approximation
$\left(\frac{1}{2} - \frac{k}{\kappa - 1}\right) k^{-\kappa} + \zeta(\kappa)$ to the effective
number of independent trials. -/
noncomputable def effectiveTrialsAsymp (k : ℕ) (κ : ℝ) : ℝ :=
  (1 / 2 - (k : ℝ) / (κ - 1)) * (k : ℝ) ^ (-κ) + (riemannZeta (κ : ℂ)).re

/-- Heterogeneous correlated-trials coverage $\mathrm{pass@}k$ across $n$ samples with maximal
achievable coverage `A`, per-sample baseline failure probabilities `p`, trial count `k`, and
correlation decay exponent `κ`. -/
noncomputable def corrPassAtK {n : ℕ} (A : ℝ) (p : Fin n → ℝ) (k : ℕ) (κ : ℝ) : ℝ :=
  A * (1 - (∑ i : Fin n, p i ^ effectiveTrials k κ) / (n : ℝ))

/-- Homogeneous correlated-trials coverage $\mathrm{pass@}k$ with uniform baseline failure
probability `p`, maximal ceiling `A`, trial count `k`, and decay exponent `κ`. -/
noncomputable def corrHomogPassAtK (A p : ℝ) (k : ℕ) (κ : ℝ) : ℝ :=
  A * (1 - p ^ effectiveTrials k κ)

/-- Asymptotic homogeneous correlated-trials coverage $\mathrm{pass@}k$ obtained by replacing
`effectiveTrials k κ` with `effectiveTrialsAsymp k κ`. -/
noncomputable def corrHomogPassAtKAsymp (A p : ℝ) (k : ℕ) (κ : ℝ) : ℝ :=
  A * (1 - p ^ effectiveTrialsAsymp k κ)

/-! ### Definitional and Simplification Lemmas -/

/-- Unfolding identity for `effectiveTrials`. -/
theorem effectiveTrials_def (k : ℕ) (κ : ℝ) :
    effectiveTrials k κ = ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) ^ (-κ) := rfl

/-- Zero trials yield zero effective independent trials. -/
@[simp]
theorem effectiveTrials_zero (κ : ℝ) : effectiveTrials 0 κ = 0 := by
  simp [effectiveTrials_def]

/-- Recurrence relation incrementing the trial count by one in `effectiveTrials`. -/
theorem effectiveTrials_succ (k : ℕ) (κ : ℝ) :
    effectiveTrials (k + 1) κ = effectiveTrials k κ + ((k + 1 : ℕ) : ℝ) ^ (-κ) := by
  simp [effectiveTrials_def, Finset.sum_range_succ]

/-- A single trial yields one effective independent trial for every exponent `κ`. -/
@[simp]
theorem effectiveTrials_one (κ : ℝ) : effectiveTrials 1 κ = 1 := by
  simp [effectiveTrials_succ]

/-- When `κ = 0` (uncorrelated trials), `effectiveTrials k 0` reduces to `k`. -/
@[simp]
theorem effectiveTrials_kappa_zero (k : ℕ) : effectiveTrials k 0 = (k : ℝ) := by
  simp [effectiveTrials_def]

/-- Unfolding identity for `effectiveTrialsAsymp`. -/
theorem effectiveTrialsAsymp_def (k : ℕ) (κ : ℝ) :
    effectiveTrialsAsymp k κ =
      (1 / 2 - (k : ℝ) / (κ - 1)) * (k : ℝ) ^ (-κ) + (riemannZeta (κ : ℂ)).re := rfl

/-- When `κ = 0`, the asymptotic expression `effectiveTrialsAsymp k 0` evaluates to `k`. -/
@[simp]
theorem effectiveTrialsAsymp_kappa_zero (k : ℕ) : effectiveTrialsAsymp k 0 = (k : ℝ) := by
  rw [effectiveTrialsAsymp_def]
  simp only [Complex.ofReal_zero, riemannZeta_zero, neg_zero, Real.rpow_zero]
  norm_num
  ring

/-- Unfolding identity for `corrPassAtK`. -/
theorem corrPassAtK_def {n : ℕ} (A : ℝ) (p : Fin n → ℝ) (k : ℕ) (κ : ℝ) :
    corrPassAtK A p k κ = A * (1 - (∑ i : Fin n, p i ^ effectiveTrials k κ) / (n : ℝ)) := rfl

/-- With zero trials and a nonempty dataset (`NeZero n`), `corrPassAtK` vanishes. -/
@[simp]
theorem corrPassAtK_zero_trials {n : ℕ} [NeZero n] (A : ℝ) (p : Fin n → ℝ) (κ : ℝ) :
    corrPassAtK A p 0 κ = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp [corrPassAtK_def, hn]

/-- For uncorrelated trials (`κ = 0`), `corrPassAtK` reduces to the independent-trials formula. -/
@[simp]
theorem corrPassAtK_kappa_zero {n : ℕ} (A : ℝ) (p : Fin n → ℝ) (k : ℕ) :
    corrPassAtK A p k 0 = A * (1 - (∑ i : Fin n, p i ^ k) / (n : ℝ)) := by
  simp [corrPassAtK_def, Real.rpow_natCast]

/-- On a nonempty dataset with constant failure probability `q`, `corrPassAtK` coincides with
`corrHomogPassAtK`. -/
theorem corrPassAtK_const {n : ℕ} [NeZero n] (A q : ℝ) (k : ℕ) (κ : ℝ) :
    corrPassAtK A (fun _ : Fin n ↦ q) k κ = corrHomogPassAtK A q k κ := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp [corrPassAtK_def, corrHomogPassAtK, hn]

/-- Unfolding identity for `corrHomogPassAtK`. -/
theorem corrHomogPassAtK_def (A p : ℝ) (k : ℕ) (κ : ℝ) :
    corrHomogPassAtK A p k κ = A * (1 - p ^ effectiveTrials k κ) := rfl

/-- Homogeneous correlated coverage vanishes at zero trials. -/
@[simp]
theorem corrHomogPassAtK_zero (A p κ : ℝ) : corrHomogPassAtK A p 0 κ = 0 := by
  simp [corrHomogPassAtK_def]

/-- At a single trial (`k = 1`), homogeneous correlated coverage equals `A * (1 - p)`. -/
@[simp]
theorem corrHomogPassAtK_one (A p κ : ℝ) : corrHomogPassAtK A p 1 κ = A * (1 - p) := by
  simp [corrHomogPassAtK_def]

/-- For uncorrelated trials (`κ = 0`), `corrHomogPassAtK` equals `A * (1 - p ^ k)`. -/
@[simp]
theorem corrHomogPassAtK_kappa_zero (A p : ℝ) (k : ℕ) :
    corrHomogPassAtK A p k 0 = A * (1 - p ^ k) := by
  simp [corrHomogPassAtK_def, Real.rpow_natCast]

/-- Unfolding identity for `corrHomogPassAtKAsymp`. -/
theorem corrHomogPassAtKAsymp_def (A p : ℝ) (k : ℕ) (κ : ℝ) :
    corrHomogPassAtKAsymp A p k κ = A * (1 - p ^ effectiveTrialsAsymp k κ) := rfl

/-- At `κ = 0`, `corrHomogPassAtKAsymp` equals `A * (1 - p ^ k)`. -/
@[simp]
theorem corrHomogPassAtKAsymp_kappa_zero (A p : ℝ) (k : ℕ) :
    corrHomogPassAtKAsymp A p k 0 = A * (1 - p ^ k) := by
  simp [corrHomogPassAtKAsymp_def, Real.rpow_natCast]

/-! ### Positivity, Bounds, and Monotonicity -/

/-- For any `k ≥ 1` and any exponent `κ : ℝ`, `effectiveTrials k κ` is strictly positive. -/
theorem effectiveTrials_pos {k : ℕ} (hk : 1 ≤ k) (κ : ℝ) : 0 < effectiveTrials k κ := by
  rw [effectiveTrials_def]
  exact Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
    ⟨0, Finset.mem_range.mpr hk⟩

/-- For all `k : ℕ` and `κ : ℝ`, `effectiveTrials k κ` is non-negative. -/
theorem effectiveTrials_nonneg (k : ℕ) (κ : ℝ) : 0 ≤ effectiveTrials k κ := by
  rw [effectiveTrials_def]
  exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- For `κ ≥ 0`, correlations reduce the effective number of trials: `effectiveTrials k κ ≤ k`. -/
theorem effectiveTrials_le_self (k : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    effectiveTrials k κ ≤ (k : ℝ) := by
  rw [effectiveTrials_def]
  calc ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) ^ (-κ)
      ≤ ∑ _i ∈ Finset.range k, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i + 1)
        simpa using Real.rpow_le_rpow_of_exponent_le hi (neg_nonpos.mpr hκ)
    _ = (k : ℝ) := by simp

/-- For any exponent `κ : ℝ`, `effectiveTrials k κ` is strictly increasing in `k`. -/
theorem effectiveTrials_strictMono_in_k (κ : ℝ) :
    StrictMono (fun k : ℕ ↦ effectiveTrials k κ) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [effectiveTrials_succ]
  exact lt_add_of_pos_right _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) _)

/-- For any fixed trial count `k`, `effectiveTrials k κ` is antitone in the decay exponent `κ`. -/
theorem effectiveTrials_anti_in_kappa (k : ℕ) : Antitone (effectiveTrials k) := by
  intro κ₁ κ₂ hκ
  rw [effectiveTrials_def, effectiveTrials_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i + 1)
  exact Real.rpow_le_rpow_of_exponent_le hi (neg_le_neg hκ)

/-- For `k ≥ 2`, `effectiveTrials k κ` is strictly antitone in the decay exponent `κ`. -/
theorem effectiveTrials_strictAnti_in_kappa {k : ℕ} (hk : 2 ≤ k) :
    StrictAnti (effectiveTrials k) := by
  intro κ₁ κ₂ hκ
  rw [effectiveTrials_def, effectiveTrials_def]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨1, Finset.mem_range.mpr hk, ?_⟩
  · have hi : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i + 1)
    exact Real.rpow_le_rpow_of_exponent_le hi (neg_le_neg hκ.le)
  · have h2 : (1 : ℝ) < ((1 + 1 : ℕ) : ℝ) := by norm_num
    exact Real.rpow_lt_rpow_of_exponent_lt h2 (neg_lt_neg hκ)

private lemma rpow_natCast_le_rpow_of_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {x : ℝ} (hx0 : 0 ≤ x) {k : ℕ} (hxk : x ≤ (k : ℝ)) :
    p ^ k ≤ p ^ x := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · rcases k with _ | k <;> simp
    · have hk_pos : 0 < k := by
        by_contra! hk0
        have : (k : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero hk0
        linarith
      rw [zero_pow hk_pos.ne', Real.zero_rpow hx_pos.ne']
  · rw [← Real.rpow_natCast p k]
    exact Real.rpow_le_rpow_of_exponent_ge hp_pos hp1 hxk

/-- For `A ≥ 0`, `p ∈ [0, 1]`, and `κ ≥ 0`, correlated trials never exceed independent-trial
coverage: `corrHomogPassAtK A p k κ ≤ A * (1 - p ^ k)`. -/
theorem corrHomogPassAtK_le_indep {A p : ℝ} (hA : 0 ≤ A) (hp : p ∈ Set.Icc 0 1)
    (k : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    corrHomogPassAtK A p k κ ≤ A * (1 - p ^ k) := by
  rw [corrHomogPassAtK_def]
  have hpow : p ^ k ≤ p ^ effectiveTrials k κ :=
    rpow_natCast_le_rpow_of_le hp.1 hp.2 (effectiveTrials_nonneg k κ)
      (effectiveTrials_le_self k hκ)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hpow 1) hA

/-- For `A ≥ 0`, `p i ∈ [0, 1]` for all `i`, and `κ ≥ 0`, heterogeneous correlated coverage never
exceeds independent-trial coverage. -/
theorem corrPassAtK_le_indep {n : ℕ} {A : ℝ} (hA : 0 ≤ A) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (k : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    corrPassAtK A p k κ ≤ A * (1 - (∑ i : Fin n, p i ^ k) / (n : ℝ)) := by
  rw [corrPassAtK_def]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) hA
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg n)
  exact rpow_natCast_le_rpow_of_le (hp i).1 (hp i).2 (effectiveTrials_nonneg k κ)
    (effectiveTrials_le_self k hκ)

/-! ### Euler–Maclaurin Asymptotic Formula for `H_k(κ)` -/

/-- At `κ = 0` and `k ≥ 1`, `effectiveTrials k 0` coincides exactly with
`effectiveTrialsAsymp k 0`. -/
theorem effectiveTrials_sub_asymp_zero {k : ℕ} (hk : 1 ≤ k) :
    effectiveTrials k 0 = effectiveTrialsAsymp k 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [effectiveTrials_kappa_zero, effectiveTrialsAsymp_def, Real.rpow_def_of_pos hk_pos]
  simp only [Complex.ofReal_zero, riemannZeta_zero, neg_zero, mul_zero, Real.exp_zero]
  norm_num
  ring

private lemma natCast_cpow_ofReal (n : ℕ) (x : ℝ) :
    ((n : ℂ) ^ (x : ℂ)) = (((n : ℝ) ^ x : ℝ) : ℂ) := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]

private lemma zetaEM3_ofReal_re {k : ℕ} (hk : 1 ≤ k) (κ : ℝ) :
    (Nat.ExplicitPrimeAbundancy.zetaEM3 k (κ : ℂ)).re =
      effectiveTrials k κ - (1 / 2 - (k : ℝ) / (κ - 1)) * (k : ℝ) ^ (-κ) +
        (κ / 12) * (k : ℝ) ^ (-κ - 1) -
        (κ * (κ + 1) * (κ + 2) / 720) * (k : ℝ) ^ (-κ - 3) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [Nat.ExplicitPrimeAbundancy.zetaEM3_def]
  have hsum : (∑ n ∈ Finset.Icc 1 k, (n : ℂ) ^ (-(κ : ℂ))).re = effectiveTrials k κ := by
    rw [Complex.re_sum, effectiveTrials_def]
    have hcongr : ∑ n ∈ Finset.Icc 1 k, ((n : ℂ) ^ (-(κ : ℂ))).re =
        ∑ n ∈ Finset.Icc 1 k, (n : ℝ) ^ (-κ) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Complex.ofReal_neg, natCast_cpow_ofReal, Complex.ofReal_re]
    rw [hcongr]
    change (∑ n ∈ Finset.Ico 1 (k + 1), (n : ℝ) ^ (-κ)) = _
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, add_comm 1]
  have ht1 : ((k : ℂ) ^ (1 - (κ : ℂ)) / ((κ : ℂ) - 1)).re =
      ((k : ℝ) / (κ - 1)) * (k : ℝ) ^ (-κ) := by
    rw [show (1 : ℂ) - (κ : ℂ) = ((1 - κ : ℝ) : ℂ) by push_cast; ring,
      show (κ : ℂ) - 1 = ((κ - 1 : ℝ) : ℂ) by push_cast; ring,
      natCast_cpow_ofReal, ← Complex.ofReal_div, Complex.ofReal_re,
      show (1 : ℝ) - κ = -κ + 1 by ring, Real.rpow_add hk_pos, Real.rpow_one]
    ring
  have ht2 : ((1 / 2 : ℂ) * (k : ℂ) ^ (-(κ : ℂ))).re = (1 / 2) * (k : ℝ) ^ (-κ) := by
    rw [← Complex.ofReal_neg, natCast_cpow_ofReal,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]
  have ht3 : (((κ : ℂ) / 12) * (k : ℂ) ^ (-(κ : ℂ) - 1)).re =
      (κ / 12) * (k : ℝ) ^ (-κ - 1) := by
    rw [show -(κ : ℂ) - 1 = ((-κ - 1 : ℝ) : ℂ) by push_cast; ring, natCast_cpow_ofReal,
      show (κ : ℂ) / 12 = ((κ / 12 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have ht4 : (((κ : ℂ) * ((κ : ℂ) + 1) * ((κ : ℂ) + 2) / 720) *
      (k : ℂ) ^ (-(κ : ℂ) - 3)).re =
      (κ * (κ + 1) * (κ + 2) / 720) * (k : ℝ) ^ (-κ - 3) := by
    rw [show -(κ : ℂ) - 3 = ((-κ - 3 : ℝ) : ℂ) by push_cast; ring, natCast_cpow_ofReal,
      show (κ : ℂ) * ((κ : ℂ) + 1) * ((κ : ℂ) + 2) / 720 =
        ((κ * (κ + 1) * (κ + 2) / 720 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [Complex.sub_re, Complex.add_re, hsum, ht1, ht2, ht3, ht4]
  ring

/-- Order-3 Euler–Maclaurin error bound: for every `κ ≥ 0` with `κ ≠ 1`, there exists `C ≥ 0`
such that `|effectiveTrials k κ - effectiveTrialsAsymp k κ| ≤ C * (k : ℝ) ^ (-κ - 1)` for all
`k ≥ 1`. -/
theorem exists_abs_effectiveTrials_sub_asymp_le {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≠ 1) :
    ∃ C ≥ 0, ∀ k : ℕ, 1 ≤ k →
      |effectiveTrials k κ - effectiveTrialsAsymp k κ| ≤ C * (k : ℝ) ^ (-κ - 1) := by
  rcases eq_or_lt_of_le hκ0 with rfl | hκ_pos
  · exact ⟨0, le_rfl, fun k hk ↦ by rw [effectiveTrials_sub_asymp_zero hk, sub_self, abs_zero,
      zero_mul]⟩
  · set s : ℂ := (κ : ℂ)
    set C : ℝ := κ / 12 + κ * (κ + 1) * (κ + 2) / 720 +
      (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖) / (4000 * (κ + 4))
    refine ⟨C, by positivity, fun k hk ↦ ?_⟩
    have hs_re : 0 < s.re := by simpa [s] using hκ_pos
    have hs_ne : s ≠ 1 := fun h ↦ hκ1 (by simpa [s] using congrArg Complex.re h)
    have hrem_norm := Nat.ExplicitPrimeAbundancy.norm_riemannZeta_sub_zetaEM3_le hk hs_re hs_ne
    have hre_sub : (riemannZeta s - Nat.ExplicitPrimeAbundancy.zetaEM3 k s).re =
        (riemannZeta s).re - (Nat.ExplicitPrimeAbundancy.zetaEM3 k s).re := Complex.sub_re _ _
    have hdiff_eq : effectiveTrials k κ - effectiveTrialsAsymp k κ =
        -(κ / 12) * (k : ℝ) ^ (-κ - 1) +
          (κ * (κ + 1) * (κ + 2) / 720) * (k : ℝ) ^ (-κ - 3) -
          (riemannZeta s - Nat.ExplicitPrimeAbundancy.zetaEM3 k s).re := by
      rw [effectiveTrialsAsymp_def, hre_sub, zetaEM3_ofReal_re hk κ]
      ring
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hp3 : (k : ℝ) ^ (-κ - 3) ≤ (k : ℝ) ^ (-κ - 1) :=
      Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith)
    have hp4 : (k : ℝ) ^ (-κ - 4) ≤ (k : ℝ) ^ (-κ - 1) :=
      Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith)
    have hb1 : |-(κ / 12) * (k : ℝ) ^ (-κ - 1)| = (κ / 12) * (k : ℝ) ^ (-κ - 1) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity),
        abs_of_nonneg (Real.rpow_nonneg hk_pos.le _)]
    have hb2 : |(κ * (κ + 1) * (κ + 2) / 720) * (k : ℝ) ^ (-κ - 3)| ≤
        (κ * (κ + 1) * (κ + 2) / 720) * (k : ℝ) ^ (-κ - 1) := by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (Real.rpow_nonneg hk_pos.le _)]
      exact mul_le_mul_of_nonneg_left hp3 (by positivity)
    have hb3 : |(riemannZeta s - Nat.ExplicitPrimeAbundancy.zetaEM3 k s).re| ≤
        ((‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖) / (4000 * (κ + 4))) *
          (k : ℝ) ^ (-κ - 1) := by
      refine (Complex.abs_re_le_norm _).trans (hrem_norm.trans ?_)
      have hsre_eq : s.re = κ := rfl
      have hexp : -(κ + 4) = -κ - 4 := by ring
      rw [hsre_eq, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hk_pos.le, hexp, ← mul_assoc,
        ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hp4 (by positivity)
    have hC_eq : C * (k : ℝ) ^ (-κ - 1) =
        (κ / 12) * (k : ℝ) ^ (-κ - 1) +
          (κ * (κ + 1) * (κ + 2) / 720) * (k : ℝ) ^ (-κ - 1) +
          ((‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖) / (4000 * (κ + 4))) *
            (k : ℝ) ^ (-κ - 1) := by
      dsimp [C]
      ring
    rw [hdiff_eq]
    calc |-(κ / 12) * (k : ℝ) ^ (-κ - 1) +
          (κ * (κ + 1) * (κ + 2) / 720) * (k : ℝ) ^ (-κ - 3) -
          (riemannZeta s - Nat.ExplicitPrimeAbundancy.zetaEM3 k s).re|
        ≤ |-(κ / 12) * (k : ℝ) ^ (-κ - 1) +
            (κ * (κ + 1) * (κ + 2) / 720) * (k : ℝ) ^ (-κ - 3)| +
            |(riemannZeta s - Nat.ExplicitPrimeAbundancy.zetaEM3 k s).re| := abs_sub _ _
      _ ≤ (|-(κ / 12) * (k : ℝ) ^ (-κ - 1)| +
            |(κ * (κ + 1) * (κ + 2) / 720) * (k : ℝ) ^ (-κ - 3)|) +
            |(riemannZeta s - Nat.ExplicitPrimeAbundancy.zetaEM3 k s).re| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ C * (k : ℝ) ^ (-κ - 1) := by
          rw [hC_eq]
          linarith

/-- For every `κ ≥ 0` with `κ ≠ 1`, the Euler–Maclaurin approximation error
`effectiveTrials k κ - effectiveTrialsAsymp k κ` converges to `0` as `k → ∞`. -/
theorem tendsto_effectiveTrials_sub_asymp_atTop {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≠ 1) :
    Tendsto (fun k : ℕ ↦ effectiveTrials k κ - effectiveTrialsAsymp k κ) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_abs_effectiveTrials_sub_asymp_le hκ0 hκ1
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hlim : Tendsto (fun k : ℕ ↦ C * (k : ℝ) ^ (-κ - 1)) atTop (𝓝 0) := by
    have hp : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-(κ + 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < κ + 1)).comp tendsto_natCast_atTop_atTop
    have hfun : (fun k : ℕ ↦ C * (k : ℝ) ^ (-κ - 1)) =
        fun k : ℕ ↦ C * (k : ℝ) ^ (-(κ + 1)) := by
      ext k
      ring_nf
    rw [hfun]
    simpa using hp.const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (eventually_atTop.mpr ⟨1, hC⟩)

/-- For `0 ≤ κ < 1`, `effectiveTrials k κ` is asymptotically equivalent to
`k ^ (1 - κ) / (1 - κ)` as `k → ∞`. -/
theorem effectiveTrials_isEquivalent_rpow {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    (fun k : ℕ ↦ effectiveTrials k κ) ~[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (1 - κ) / (1 - κ)) := by
  let g : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (1 - κ) / (1 - κ)
  have hg_top : Tendsto g atTop atTop :=
    ((tendsto_rpow_atTop (by linarith : 0 < 1 - κ)).comp
      tendsto_natCast_atTop_atTop).atTop_div_const (by linarith : 0 < 1 - κ)
  have hasymp_equiv : (fun k : ℕ ↦ effectiveTrialsAsymp k κ) ~[atTop] g := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hrem : ∃ L : ℝ, Tendsto
        (fun k : ℕ ↦ (1 / 2) * (k : ℝ) ^ (-κ) + (riemannZeta (κ : ℂ)).re) atTop (𝓝 L) := by
      rcases eq_or_lt_of_le hκ0 with rfl | hκ_pos
      · refine ⟨0, ?_⟩
        have hzero : (fun k : ℕ ↦ (1 / 2 : ℝ) * (k : ℝ) ^ (-(0 : ℝ)) +
            (riemannZeta ((0 : ℝ) : ℂ)).re) = fun _ ↦ 0 := by
          ext k
          simp only [Complex.ofReal_zero, riemannZeta_zero, neg_zero, Real.rpow_zero]
          norm_num
        rw [hzero]
        exact tendsto_const_nhds
      · refine ⟨(riemannZeta (κ : ℂ)).re, ?_⟩
        have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (k : ℝ) ^ (-κ)) atTop (𝓝 0) := by
          simpa using ((tendsto_rpow_neg_atTop hκ_pos).comp
            tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ)
        simpa using h0.add tendsto_const_nhds
    obtain ⟨L, hL⟩ := hrem
    have hdiv_zero : Tendsto
        (fun k : ℕ ↦ ((1 / 2) * (k : ℝ) ^ (-κ) + (riemannZeta (κ : ℂ)).re) / g k)
        atTop (𝓝 0) := hL.div_atTop hg_top
    have h1 : Tendsto
        (fun k : ℕ ↦ 1 + ((1 / 2) * (k : ℝ) ^ (-κ) + (riemannZeta (κ : ℂ)).re) / g k)
        atTop (𝓝 1) := by simpa using tendsto_const_nhds.add hdiv_zero
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have h1κ : (1 : ℝ) - κ ≠ 0 := by linarith
    have hg_ne : g k ≠ 0 := div_ne_zero (Real.rpow_pos_of_pos hk_pos _).ne' h1κ
    have hpow : (k : ℝ) ^ (1 - κ) = (k : ℝ) * (k : ℝ) ^ (-κ) := by
      rw [show (1 : ℝ) - κ = 1 + (-κ) by ring, Real.rpow_add hk_pos, Real.rpow_one]
    have heq : effectiveTrialsAsymp k κ =
        g k + ((1 / 2) * (k : ℝ) ^ (-κ) + (riemannZeta (κ : ℂ)).re) := by
      rw [effectiveTrialsAsymp_def, show κ - 1 = -(1 - κ) by ring]
      dsimp [g]
      rw [hpow]
      field_simp [h1κ]
      ring
    dsimp only [Pi.div_apply]
    rw [heq]
    field_simp [hg_ne]
  have hdiff_littleO : (fun k : ℕ ↦ effectiveTrials k κ - effectiveTrialsAsymp k κ) =o[atTop] g :=
    Asymptotics.isLittleO_of_tendsto'
      (hg_top.eventually_ne_atTop 0 |>.mono fun k hk h ↦ absurd h hk)
      ((tendsto_effectiveTrials_sub_asymp_atTop hκ0 hκ1.ne).div_atTop hg_top)
  exact (hasymp_equiv.add_isLittleO hdiff_littleO).congr_left
    (Eventually.of_forall fun k ↦ add_sub_cancel _ _)

/-- For `0 ≤ κ < 1`, `effectiveTrials k κ` is asymptotically equivalent to
`effectiveTrialsAsymp k κ` as `k → ∞`. -/
theorem effectiveTrials_isEquivalent_atTop {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    (fun k : ℕ ↦ effectiveTrials k κ) ~[atTop] (fun k : ℕ ↦ effectiveTrialsAsymp k κ) := by
  have heq : (fun k : ℕ ↦ effectiveTrialsAsymp k κ) ~[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (1 - κ) / (1 - κ)) := by
    have h1 := effectiveTrials_isEquivalent_rpow hκ0 hκ1
    have hdiff : (fun k : ℕ ↦ effectiveTrialsAsymp k κ - effectiveTrials k κ) =o[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (1 - κ) / (1 - κ)) := by
      have hg_top : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (1 - κ) / (1 - κ)) atTop atTop :=
        ((tendsto_rpow_atTop (by linarith : 0 < 1 - κ)).comp
          tendsto_natCast_atTop_atTop).atTop_div_const (by linarith : 0 < 1 - κ)
      have hneg : Tendsto (fun k : ℕ ↦ effectiveTrialsAsymp k κ - effectiveTrials k κ)
          atTop (𝓝 0) := by
        simpa using (tendsto_effectiveTrials_sub_asymp_atTop hκ0 hκ1.ne).neg
      exact Asymptotics.isLittleO_of_tendsto'
        (hg_top.eventually_ne_atTop 0 |>.mono fun k hk h ↦ absurd h hk)
        (hneg.div_atTop hg_top)
    exact (h1.add_isLittleO hdiff).congr_left (Eventually.of_forall fun k ↦ add_sub_cancel _ _)
  exact (effectiveTrials_isEquivalent_rpow hκ0 hκ1).trans heq.symm

/-! ### Correlated Pass@k Asymptotics and Saturation Dichotomy -/

/-- For `0 < p` and `κ ≥ 0` with `κ ≠ 1`, `p ^ effectiveTrials k κ` is asymptotically equivalent
to `p ^ effectiveTrialsAsymp k κ` as `k → ∞`. -/
theorem corrHomogFailure_isEquivalent_atTop {p : ℝ} (hp0 : 0 < p)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≠ 1) :
    (fun k : ℕ ↦ p ^ effectiveTrials k κ) ~[atTop] (fun k : ℕ ↦ p ^ effectiveTrialsAsymp k κ) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hsub := tendsto_effectiveTrials_sub_asymp_atTop hκ0 hκ1
  have hcont : ContinuousAt (fun x : ℝ ↦ p ^ x) 0 := Real.continuousAt_const_rpow hp0.ne'
  have hlim : Tendsto (fun k : ℕ ↦ p ^ (effectiveTrials k κ - effectiveTrialsAsymp k κ))
      atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.rpow_zero] using hcont.tendsto.comp hsub
  refine hlim.congr fun k ↦ ?_
  exact Real.rpow_sub hp0 _ _

/-- For `0 ≤ κ ≤ 1`, the effective number of trials `effectiveTrials k κ` diverges to `+∞` as
`k → ∞`. -/
theorem tendsto_effectiveTrials_atTop_of_le_one {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    Tendsto (fun k : ℕ ↦ effectiveTrials k κ) atTop atTop := by
  rcases eq_or_lt_of_le hκ1 with rfl | hκ_lt
  · have hnonneg : ∀ i : ℕ, 0 ≤ ((i + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := fun i ↦
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hnotsum : ¬ Summable (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) ^ (-1 : ℝ)) := by
      intro hs
      have hs' : Summable (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ)⁻¹) :=
        hs.congr fun i ↦ Real.rpow_neg_one _
      exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hs')
    simpa [effectiveTrials_def] using
      (not_summable_iff_tendsto_nat_atTop_of_nonneg hnonneg).mp hnotsum
  · have hg_top : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (1 - κ) / (1 - κ)) atTop atTop :=
      ((tendsto_rpow_atTop (by linarith : 0 < 1 - κ)).comp
        tendsto_natCast_atTop_atTop).atTop_div_const (by linarith : 0 < 1 - κ)
    exact (effectiveTrials_isEquivalent_rpow hκ0 hκ_lt).symm.tendsto_atTop hg_top

private lemma tendsto_rpow_atTop_of_nonneg_lt_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun k : ℕ ↦ p ^ f k) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hf.eventually_gt_atTop 0] with k hk
    exact (Real.zero_rpow hk.ne').symm
  · have hlog : Real.log p < 0 := Real.log_neg hp_pos hp1
    have hexp : Tendsto (fun y : ℝ ↦ Real.exp (Real.log p * y)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hlog tendsto_id)
    have hrpow : Tendsto (fun y : ℝ ↦ p ^ y) atTop (𝓝 0) :=
      hexp.congr fun y ↦ (Real.rpow_def_of_pos hp_pos y).symm
    exact hrpow.comp hf

/-- In the slow-correlation regime `0 ≤ κ ≤ 1` with `0 ≤ p < 1`, homogeneous correlated
coverage converges to the full ceiling `A` as `k → ∞`. -/
theorem tendsto_corrHomogPassAtK_atTop_of_le_one (A : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    Tendsto (fun k : ℕ ↦ corrHomogPassAtK A p k κ) atTop (𝓝 A) := by
  have hpow := tendsto_rpow_atTop_of_nonneg_lt_one hp0 hp1
    (tendsto_effectiveTrials_atTop_of_le_one hκ0 hκ1)
  have hsub : Tendsto (fun k : ℕ ↦ A * (1 - p ^ effectiveTrials k κ)) atTop (𝓝 (A * (1 - 0))) :=
    (tendsto_const_nhds.sub hpow).const_mul A
  simpa [corrHomogPassAtK_def] using hsub

/-- In the slow-correlation regime `0 ≤ κ ≤ 1` on a nonempty dataset with `0 ≤ p i < 1` for
all `i`, heterogeneous correlated coverage converges to `A` as `k → ∞`. -/
theorem tendsto_corrPassAtK_atTop_of_le_one {n : ℕ} [NeZero n] (A : ℝ) {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i < 1) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    Tendsto (fun k : ℕ ↦ corrPassAtK A p k κ) atTop (𝓝 A) := by
  have heff := tendsto_effectiveTrials_atTop_of_le_one hκ0 hκ1
  have hsum : Tendsto (fun k : ℕ ↦ ∑ i : Fin n, p i ^ effectiveTrials k κ)
      atTop (𝓝 (∑ _i : Fin n, (0 : ℝ))) :=
    tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_rpow_atTop_of_nonneg_lt_one (hp0 i) (hp1 i) heff
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hdiv : Tendsto (fun k : ℕ ↦ (∑ i : Fin n, p i ^ effectiveTrials k κ) / (n : ℝ))
      atTop (𝓝 0) := by
    simpa using hsum.div_const (n : ℝ)
  have hsub : Tendsto (fun k : ℕ ↦ A * (1 - (∑ i : Fin n, p i ^ effectiveTrials k κ) / (n : ℝ)))
      atTop (𝓝 (A * (1 - 0))) :=
    (tendsto_const_nhds.sub hdiv).const_mul A
  simpa [corrPassAtK_def] using hsub

private lemma hasSum_effectiveTrials_of_one_lt {κ : ℝ} (hκ : 1 < κ) :
    HasSum (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) ^ (-κ)) (riemannZeta (κ : ℂ)).re := by
  have hs_re : 1 < (κ : ℂ).re := by simpa using hκ
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow hs_re
  have hsumm : Summable (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) ^ (-κ)) := by
    have h1 : Summable (fun i : ℕ ↦ (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ κ) := by
      simpa [add_comm 1] using (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_rpow.mpr hκ)
    refine h1.congr fun i ↦ ?_
    rw [one_div, Real.rpow_neg (Nat.cast_nonneg _)]
  have htsum_eq : (riemannZeta (κ : ℂ)).re = ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-κ) := by
    have hc : (fun i : ℕ ↦ 1 / ((i : ℂ) + 1) ^ (κ : ℂ)) =
        fun i : ℕ ↦ ((((i + 1 : ℕ) : ℝ) ^ (-κ) : ℝ) : ℂ) := by
      ext i
      rw [show (i : ℂ) + 1 = ((i + 1 : ℕ) : ℂ) by push_cast; ring, natCast_cpow_ofReal,
        ← Complex.ofReal_one, ← Complex.ofReal_div, one_div,
        ← Real.rpow_neg (Nat.cast_nonneg _)]
    rw [hzeta, hc, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [htsum_eq]
  exact hsumm.hasSum

/-- For `1 < κ`, `effectiveTrials k κ` converges to `(riemannZeta (κ : ℂ)).re` as `k → ∞`. -/
theorem tendsto_effectiveTrials_atTop_of_one_lt {κ : ℝ} (hκ : 1 < κ) :
    Tendsto (fun k : ℕ ↦ effectiveTrials k κ) atTop (𝓝 (riemannZeta (κ : ℂ)).re) := by
  simpa [effectiveTrials_def] using (hasSum_effectiveTrials_of_one_lt hκ).tendsto_sum_nat

/-- For `1 < κ`, `effectiveTrials k κ` is bounded above by `(riemannZeta (κ : ℂ)).re` for every
trial count `k`. -/
theorem effectiveTrials_le_riemannZeta_of_one_lt {κ : ℝ} (hκ : 1 < κ) (k : ℕ) :
    effectiveTrials k κ ≤ (riemannZeta (κ : ℂ)).re := by
  rw [effectiveTrials_def]
  have hhas := hasSum_effectiveTrials_of_one_lt hκ
  exact (hhas.summable.sum_le_tsum (Finset.range k) fun i _ ↦
    Real.rpow_nonneg (Nat.cast_nonneg _) _).trans_eq hhas.tsum_eq

/-- For `1 < κ`, `(riemannZeta (κ : ℂ)).re` is strictly greater than `1`. -/
theorem one_lt_riemannZeta_of_one_lt {κ : ℝ} (hκ : 1 < κ) :
    1 < (riemannZeta (κ : ℂ)).re := by
  have h2 : (1 : ℝ) < effectiveTrials 2 κ := by
    rw [effectiveTrials_succ, effectiveTrials_one]
    have hpos : (0 : ℝ) < ((1 + 1 : ℕ) : ℝ) ^ (-κ) :=
      Real.rpow_pos_of_pos (by norm_num) _
    linarith
  exact h2.trans_le (effectiveTrials_le_riemannZeta_of_one_lt hκ 2)

/-- For `0 < p ≤ 1` and `κ ≥ 0` with `κ ≠ 1`, the difference between exact and asymptotic
homogeneous correlated coverage vanishes as `k → ∞`. -/
theorem tendsto_corrHomogPassAtK_sub_asymp_atTop (A : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≠ 1) :
    Tendsto (fun k : ℕ ↦ corrHomogPassAtK A p k κ - corrHomogPassAtKAsymp A p k κ)
      atTop (𝓝 0) := by
  have hdiff_pow : Tendsto
      (fun k : ℕ ↦ p ^ effectiveTrialsAsymp k κ - p ^ effectiveTrials k κ) atTop (𝓝 0) := by
    rcases lt_trichotomy κ 1 with hlt | rfl | hgt
    · rcases eq_or_lt_of_le hp1 with rfl | hp_lt
      · simp
      · have heff := tendsto_effectiveTrials_atTop_of_le_one hκ0 hlt.le
        have hasymp : Tendsto (fun k : ℕ ↦ effectiveTrialsAsymp k κ) atTop atTop :=
          (effectiveTrials_isEquivalent_atTop hκ0 hlt).tendsto_atTop heff
        have h1 := tendsto_rpow_atTop_of_nonneg_lt_one hp0.le hp_lt heff
        have h2 := tendsto_rpow_atTop_of_nonneg_lt_one hp0.le hp_lt hasymp
        simpa using h2.sub h1
    · exact absurd rfl hκ1
    · have heff := tendsto_effectiveTrials_atTop_of_one_lt hgt
      have hasymp : Tendsto (fun k : ℕ ↦ effectiveTrialsAsymp k κ)
          atTop (𝓝 (riemannZeta (κ : ℂ)).re) := by
        have hsub := tendsto_effectiveTrials_sub_asymp_atTop hκ0 hκ1
        simpa using heff.sub hsub
      have hcont : ContinuousAt (fun x : ℝ ↦ p ^ x) (riemannZeta (κ : ℂ)).re :=
        Real.continuousAt_const_rpow hp0.ne'
      have h1 := hcont.tendsto.comp heff
      have h2 := hcont.tendsto.comp hasymp
      simpa using h2.sub h1
  have hmul : Tendsto
      (fun k : ℕ ↦ A * (p ^ effectiveTrialsAsymp k κ - p ^ effectiveTrials k κ)) atTop (𝓝 0) := by
    simpa using hdiff_pow.const_mul A
  refine hmul.congr fun k ↦ ?_
  rw [corrHomogPassAtK_def, corrHomogPassAtKAsymp_def]
  ring

/-- In the fast-correlation-decay regime `1 < κ` with `0 < p`, homogeneous correlated coverage
converges to `A * (1 - p ^ (riemannZeta (κ : ℂ)).re)` as `k → ∞`. -/
theorem tendsto_corrHomogPassAtK_atTop_of_one_lt (A : ℝ) {p : ℝ} (hp0 : 0 < p)
    {κ : ℝ} (hκ : 1 < κ) :
    Tendsto (fun k : ℕ ↦ corrHomogPassAtK A p k κ) atTop
      (𝓝 (A * (1 - p ^ (riemannZeta (κ : ℂ)).re))) := by
  have heff := tendsto_effectiveTrials_atTop_of_one_lt hκ
  have hcont : ContinuousAt (fun x : ℝ ↦ p ^ x) (riemannZeta (κ : ℂ)).re :=
    Real.continuousAt_const_rpow hp0.ne'
  have hpow := hcont.tendsto.comp heff
  simpa [corrHomogPassAtK_def] using (tendsto_const_nhds.sub hpow).const_mul A

/-- For `A ≥ 0`, `0 < p ≤ 1`, and `1 < κ`, homogeneous correlated coverage is bounded above for
all `k : ℕ` by its asymptotic saturation ceiling `A * (1 - p ^ (riemannZeta (κ : ℂ)).re)`. -/
theorem corrHomogPassAtK_le_saturation_of_one_lt {A p : ℝ} (hA : 0 ≤ A) (hp0 : 0 < p)
    (hp1 : p ≤ 1) {κ : ℝ} (hκ : 1 < κ) (k : ℕ) :
    corrHomogPassAtK A p k κ ≤ A * (1 - p ^ (riemannZeta (κ : ℂ)).re) := by
  have hle := effectiveTrials_le_riemannZeta_of_one_lt hκ k
  have hpow := Real.rpow_le_rpow_of_exponent_ge hp0 hp1 hle
  rw [corrHomogPassAtK_def]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hpow 1) hA

/-- For `A > 0`, `0 < p < 1`, and `1 < κ`, homogeneous correlated coverage stays strictly below
the ceiling `A` for all `k : ℕ`, bounded above by its saturation limit. -/
theorem corrHomogPassAtK_lt_of_one_lt {A p : ℝ} (hA : 0 < A) (hp0 : 0 < p) (hp1 : p < 1)
    {κ : ℝ} (hκ : 1 < κ) (k : ℕ) :
    corrHomogPassAtK A p k κ < A := by
  have hle := corrHomogPassAtK_le_saturation_of_one_lt hA.le hp0 hp1.le hκ k
  have hpow_pos : 0 < p ^ (riemannZeta (κ : ℂ)).re := Real.rpow_pos_of_pos hp0 _
  have hceil_lt : A * (1 - p ^ (riemannZeta (κ : ℂ)).re) < A :=
    mul_lt_of_lt_one_right hA (by linarith)
  exact hle.trans_lt hceil_lt

/-- In the fast-correlation-decay regime `1 < κ` on a dataset with `0 < p i` for all `i`,
heterogeneous correlated coverage converges to
`A * (1 - (∑ i : Fin n, p i ^ (riemannZeta (κ : ℂ)).re) / n)` as `k → ∞`. -/
theorem tendsto_corrPassAtK_atTop_of_one_lt {n : ℕ} (A : ℝ) {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 < p i) {κ : ℝ} (hκ : 1 < κ) :
    Tendsto (fun k : ℕ ↦ corrPassAtK A p k κ) atTop
      (𝓝 (A * (1 - (∑ i : Fin n, p i ^ (riemannZeta (κ : ℂ)).re) / (n : ℝ)))) := by
  have heff := tendsto_effectiveTrials_atTop_of_one_lt hκ
  have hsum : Tendsto (fun k : ℕ ↦ ∑ i : Fin n, p i ^ effectiveTrials k κ)
      atTop (𝓝 (∑ i : Fin n, p i ^ (riemannZeta (κ : ℂ)).re)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦
      (Real.continuousAt_const_rpow (hp0 i).ne').tendsto.comp heff
  simpa [corrPassAtK_def] using (tendsto_const_nhds.sub (hsum.div_const (n : ℝ))).const_mul A

/-! ### Concrete LLM Fits and Quadratic-Decay Saturation Witness -/

/-- Parameter bundle for a correlated-trials inference scaling curve, recording the asymptotic
ceiling `A ∈ (0, 1]`, baseline failure probability `p ∈ (0, 1)`, and correlation decay exponent
`κ ≥ 0`. -/
@[ext]
public structure CorrelatedFitParams where
  /-- Maximal achievable pass@k ceiling `A`. -/
  A : ℝ
  /-- Baseline single-trial failure probability `p`. -/
  p : ℝ
  /-- Power-law correlation decay exponent `κ`. -/
  κ : ℝ
  /-- Positivity of the ceiling `A`. -/
  hA_pos : 0 < A
  /-- Upper bound `A ≤ 1` on normalized coverage. -/
  hA_le : A ≤ 1
  /-- Positivity of the failure probability `p`. -/
  hp_pos : 0 < p
  /-- Strict sub-unit failure probability `p < 1`. -/
  hp_lt : p < 1
  /-- Non-negativity of the correlation decay exponent `κ`. -/
  hκ_nonneg : 0 ≤ κ

/-- Any `CorrelatedFitParams` is bounded above by the independent-trial curve `A * (1 - p ^ k)`. -/
theorem CorrelatedFitParams.le_indep (fit : CorrelatedFitParams) (k : ℕ) :
    corrHomogPassAtK fit.A fit.p k fit.κ ≤ fit.A * (1 - fit.p ^ k) :=
  corrHomogPassAtK_le_indep fit.hA_pos.le ⟨fit.hp_pos.le, fit.hp_lt.le⟩ k fit.hκ_nonneg

/-- Any `CorrelatedFitParams` with `κ ≤ 1` achieves full asymptotic ceiling `A` as `k → ∞`. -/
theorem CorrelatedFitParams.tendsto_of_kappa_le_one (fit : CorrelatedFitParams) (hκ : fit.κ ≤ 1) :
    Tendsto (fun k : ℕ ↦ corrHomogPassAtK fit.A fit.p k fit.κ) atTop (𝓝 fit.A) :=
  tendsto_corrHomogPassAtK_atTop_of_le_one fit.A fit.hp_pos.le fit.hp_lt fit.hκ_nonneg hκ

/-- Any `CorrelatedFitParams` with `1 < κ` remains strictly below `fit.A` for all `k`. -/
theorem CorrelatedFitParams.lt_of_one_lt (fit : CorrelatedFitParams) (hκ : 1 < fit.κ) (k : ℕ) :
    corrHomogPassAtK fit.A fit.p k fit.κ < fit.A :=
  corrHomogPassAtK_lt_of_one_lt fit.hA_pos fit.hp_pos fit.hp_lt hκ k

/-- Empirical correlated-trials parameters fitted to Llama-3-8B on MATH (`A = 95/100`,
`p = 84/100`, `κ = 8/10`). -/
noncomputable def llama3CorrelatedFit : CorrelatedFitParams where
  A := 95 / 100
  p := 84 / 100
  κ := 8 / 10
  hA_pos := by norm_num
  hA_le := by norm_num
  hp_pos := by norm_num
  hp_lt := by norm_num
  hκ_nonneg := by norm_num

/-- Empirical correlated-trials parameters fitted to Gemma-2B on MATH (`A = 92/100`,
`p = 89/100`, `κ = 7/10`). -/
noncomputable def gemma2CorrelatedFit : CorrelatedFitParams where
  A := 92 / 100
  p := 89 / 100
  κ := 7 / 10
  hA_pos := by norm_num
  hA_le := by norm_num
  hp_pos := by norm_num
  hp_lt := by norm_num
  hκ_nonneg := by norm_num

/-- Empirical correlated-trials parameters fitted to Pythia-2.8B on MATH (`A = 8/10`,
`p = 95/100`, `κ = 62/100`). -/
noncomputable def pythia28CorrelatedFit : CorrelatedFitParams where
  A := 8 / 10
  p := 95 / 100
  κ := 62 / 100
  hA_pos := by norm_num
  hA_le := by norm_num
  hp_pos := by norm_num
  hp_lt := by norm_num
  hκ_nonneg := by norm_num

/-- Concrete parameter witness in the fast-decay saturating regime `κ = 2 > 1` (`A = 9/10`,
`p = 1/2`, `κ = 2`). -/
noncomputable def quadraticDecayCorrelatedFit : CorrelatedFitParams where
  A := 9 / 10
  p := 1 / 2
  κ := 2
  hA_pos := by norm_num
  hA_le := by norm_num
  hp_pos := by norm_num
  hp_lt := by norm_num
  hκ_nonneg := by norm_num

/-- Single-trial correlated coverage for the Llama-3-8B fit evaluates to `19 / 125`. -/
theorem llama3CorrelatedFit_eval_one :
    corrHomogPassAtK llama3CorrelatedFit.A llama3CorrelatedFit.p 1 llama3CorrelatedFit.κ =
      19 / 125 := by
  rw [corrHomogPassAtK_one]
  dsimp [llama3CorrelatedFit]
  norm_num

/-- Correlated coverage for the Llama-3-8B fit converges to `95 / 100` as `k → ∞`. -/
theorem llama3CorrelatedFit_tendsto :
    Tendsto (fun k : ℕ ↦
      corrHomogPassAtK llama3CorrelatedFit.A llama3CorrelatedFit.p k llama3CorrelatedFit.κ)
      atTop (𝓝 (95 / 100)) :=
  llama3CorrelatedFit.tendsto_of_kappa_le_one (by dsimp [llama3CorrelatedFit]; norm_num)

/-- Single-trial correlated coverage for the Gemma-2B fit evaluates to `253 / 2500`. -/
theorem gemma2CorrelatedFit_eval_one :
    corrHomogPassAtK gemma2CorrelatedFit.A gemma2CorrelatedFit.p 1 gemma2CorrelatedFit.κ =
      253 / 2500 := by
  rw [corrHomogPassAtK_one]
  dsimp [gemma2CorrelatedFit]
  norm_num

/-- Correlated coverage for the Gemma-2B fit converges to `92 / 100` as `k → ∞`. -/
theorem gemma2CorrelatedFit_tendsto :
    Tendsto (fun k : ℕ ↦
      corrHomogPassAtK gemma2CorrelatedFit.A gemma2CorrelatedFit.p k gemma2CorrelatedFit.κ)
      atTop (𝓝 (92 / 100)) :=
  gemma2CorrelatedFit.tendsto_of_kappa_le_one (by dsimp [gemma2CorrelatedFit]; norm_num)

/-- Single-trial correlated coverage for the Pythia-2.8B fit evaluates to `1 / 25`. -/
theorem pythia28CorrelatedFit_eval_one :
    corrHomogPassAtK pythia28CorrelatedFit.A pythia28CorrelatedFit.p 1 pythia28CorrelatedFit.κ =
      1 / 25 := by
  rw [corrHomogPassAtK_one]
  dsimp [pythia28CorrelatedFit]
  norm_num

/-- Correlated coverage for the Pythia-2.8B fit converges to `8 / 10` as `k → ∞`. -/
theorem pythia28CorrelatedFit_tendsto :
    Tendsto (fun k : ℕ ↦
      corrHomogPassAtK pythia28CorrelatedFit.A pythia28CorrelatedFit.p k pythia28CorrelatedFit.κ)
      atTop (𝓝 (8 / 10)) :=
  pythia28CorrelatedFit.tendsto_of_kappa_le_one (by dsimp [pythia28CorrelatedFit]; norm_num)

/-- Real part of `riemannZeta 2` equals `π ^ 2 / 6` (Basel problem). -/
theorem riemannZeta_two_re : (riemannZeta (2 : ℂ)).re = Real.pi ^ 2 / 6 := by
  have hzeta := zeta_nat_eq_tsum_of_gt_one (by decide : 1 < 2)
  have hsum := hasSum_zeta_two.tsum_eq
  have hc : (∑' n : ℕ, 1 / (n : ℂ) ^ 2) = (((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_tsum]
    congr 1 with n
    push_cast
    ring
  have h2 : (2 : ℂ) = ((2 : ℕ) : ℂ) := by norm_num
  rw [h2, hzeta, hc, hsum, Complex.ofReal_re]

/-- At `k = 2` and `κ = 2`, the effective number of trials equals `5 / 4`. -/
theorem effectiveTrials_two_two : effectiveTrials 2 2 = 5 / 4 := by
  rw [effectiveTrials_succ, effectiveTrials_one]
  norm_num

/-- For `κ = 2`, the effective number of trials is bounded above by `π ^ 2 / 6` for all `k`. -/
theorem effectiveTrials_kappa_two_le (k : ℕ) : effectiveTrials k 2 ≤ Real.pi ^ 2 / 6 := by
  have h := effectiveTrials_le_riemannZeta_of_one_lt (by norm_num : (1 : ℝ) < 2) k
  simpa [riemannZeta_two_re] using h

/-- For `κ = 2`, `A = 9/10`, and `p = 1/2`, homogeneous correlated coverage saturates at
`(9 / 10) * (1 - (1 / 2) ^ (π ^ 2 / 6))` and remains strictly below `9 / 10` for all `k`. -/
theorem quadraticDecayCorrelatedFit_saturation :
    Tendsto (fun k : ℕ ↦ corrHomogPassAtK quadraticDecayCorrelatedFit.A
        quadraticDecayCorrelatedFit.p k quadraticDecayCorrelatedFit.κ)
      atTop (𝓝 ((9 / 10) * (1 - (1 / 2 : ℝ) ^ (Real.pi ^ 2 / 6)))) ∧
    ∀ k : ℕ, corrHomogPassAtK quadraticDecayCorrelatedFit.A
        quadraticDecayCorrelatedFit.p k quadraticDecayCorrelatedFit.κ < 9 / 10 := by
  refine ⟨?_, fun k ↦ quadraticDecayCorrelatedFit.lt_of_one_lt
    (by dsimp [quadraticDecayCorrelatedFit]; norm_num) k⟩
  simpa [quadraticDecayCorrelatedFit, riemannZeta_two_re] using
    tendsto_corrHomogPassAtK_atTop_of_one_lt (9 / 10) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 : ℝ) < 2)

end Papers.arxiv_2410_16377
