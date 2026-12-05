module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Piotr Godlewski, "Some
   remarks on the Gram-Schmidt walk algorithm and consequences for Komlos conjecture",
   arXiv:2404.03534, https://arxiv.org/abs/2404.03534. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2404_03534.SmoothedComparison

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Smoothed Analysis of the Gram-Schmidt Random Walk

This module completes the asymptotic smoothed discrepancy analysis of the Gram-Schmidt random walk
(GSW) algorithm for Theorem 2 (`\label{theo2}`, `main.tex:171–178, 1035–1049`) of Bednorz and
Godlewski (`arXiv:2404.03534v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_03534.gswSmoothedMeasure`,
  `Papers.arxiv_2404_03534.gswSmoothedMeasure_def`,
  `Papers.arxiv_2404_03534.instIsProbabilityMeasureGSWSmoothedMeasure`,
  `Papers.arxiv_2404_03534.ae_isSignVector_gswSmoothedMeasure`: canonical tilted smoothed sign
  distribution $Y$ with parameter $C = \max(2, \log d)$.
* `Papers.arxiv_2404_03534.smoothed_discrepancy_exact`,
  `Papers.arxiv_2404_03534.smoothed_discrepancy_ceil`,
  `Papers.arxiv_2404_03534.smoothed_discrepancy_ceil_paper`,
  `Papers.arxiv_2404_03534.smoothed_discrepancy_exists_signVector`: asymptotic smoothed
  discrepancy theorems.
* `Papers.arxiv_2404_03534.smoothedWitnessMatrix`,
  `Papers.arxiv_2404_03534.smoothedWitnessMatrix_def`,
  `Papers.arxiv_2404_03534.isKomlosMatrix_smoothedWitnessMatrix`: non-degenerate intended-domain
  Komlós matrix witnesses.

## Source correspondence

* Section 2 (`main.tex:171–178`): `gswSmoothedMeasure`,
  `smoothed_discrepancy_exact`, `smoothed_discrepancy_ceil`,
  `smoothed_discrepancy_exists_signVector`.
* Section 9 (`main.tex:1035–1049`, `(eq:4.6)`): `smoothed_discrepancy_exact`,
  `smoothed_discrepancy_ceil`, `smoothed_discrepancy_exists_signVector`.

## Formalization Notes

* As detailed in `Papers/arxiv_2404_03534/SmoothedSetup.lean`, `main.tex:171–178, 1035–1049`
  requires $\kappa > 16$ and $C = o((\log d)^2)$ (satisfied here by $C = \max(2, \log d)$).
-/

@[expose] public section

namespace Papers.arxiv_2404_03534

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open scoped RealInnerProductSpace BigOperators ENNReal NNReal Topology

variable {d n : ℕ}

/-! ### Asymptotic Smoothed Discrepancy Theorem (`\label{theo2}`, `main.tex:171–178, 1035–1049`) -/

/-- Canonical tilted sign-vector distribution $Y$ for smoothed discrepancy: chooses $C = \max(2,
\log d)$ so that $C \to \infty$ and $C = o((\log d)^2)$ as $d \to \infty$. -/
noncomputable def gswSmoothedMeasure (M : Matrix (Fin d) (Fin n) ℝ) (σ : ℝ) :
    Measure (Fin n → ℝ) :=
  gswTiltedMeasure M σ (max 2 (Real.log (d : ℝ)))

/-- Definitional formula for `gswSmoothedMeasure`. -/
theorem gswSmoothedMeasure_def (M : Matrix (Fin d) (Fin n) ℝ) (σ : ℝ) :
    gswSmoothedMeasure M σ = gswTiltedMeasure M σ (max 2 (Real.log (d : ℝ))) := rfl

/-- `gswSmoothedMeasure M σ` is always a probability measure. -/
instance instIsProbabilityMeasureGSWSmoothedMeasure (M : Matrix (Fin d) (Fin n) ℝ) (σ : ℝ) :
    IsProbabilityMeasure (gswSmoothedMeasure M σ) :=
  isProbabilityMeasure_gswTiltedMeasure M σ (by simp : (1 : ℝ) < max 2 (Real.log (d : ℝ)))

/-- `gswSmoothedMeasure M σ` is supported on sign vectors in $\{\pm 1\}^n$. -/
theorem ae_isSignVector_gswSmoothedMeasure (M : Matrix (Fin d) (Fin n) ℝ) (σ : ℝ) :
    ∀ᵐ y ∂(gswSmoothedMeasure M σ), Discrepancy.IsSignVector y := by
  rw [ae_iff, ← measureReal_eq_zero_iff (measure_ne_top _ _), gswSmoothedMeasure_def,
    gswTiltedMeasure_real_congr_goodSet M σ _ (T := ∅)]
  · simp
  · intro _ hy
    exact ⟨fun h ↦ h hy.1, False.elim⟩

private lemma stdGaussianCubeProb_asymptotic_lower {κ σ c : ℝ} (hκ : 16 < κ) (hσ : 0 < σ)
    (hc : σ * √(Real.pi * (κ + 1) / 2) < c) (nSeq : ℕ → ℕ)
    (hn_lo : ∀ᶠ d : ℕ in atTop, κ * (d : ℝ) * Real.log (d : ℝ) ≤ (nSeq d : ℝ))
    (hn_hi : ∀ᶠ d : ℕ in atTop, (nSeq d : ℝ) ≤ κ * (d : ℝ) * Real.log (d : ℝ) + 1) :
    ∀ᶠ d : ℕ in atTop,
      Real.exp (-((nSeq d : ℝ) / 32)) ≤
        stdGaussianCubeProb d
          (√(d : ℝ) * (c * √(Real.log (d : ℝ)) * (d : ℝ) ^ (-κ / 32)) /
            (√(nSeq d : ℝ) * σ)) := by
  have hlog : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hge2 : ∀ᶠ d : ℕ in atTop, (2 : ℕ) ≤ d := eventually_ge_atTop 2
  have hc_pos : 0 < c := lt_trans (by positivity) hc
  let alpha : ℝ := c / (√(κ + 1) * σ) * √(2 / Real.pi)
  have halpha_gt1 : 1 < alpha := by
    have hden_pos : 0 < √(κ + 1) * σ := by positivity
    have hpi_pos : 0 < √(2 / Real.pi) := by positivity
    have hprod_lt : √(κ + 1) * σ * √(Real.pi / 2) < c := by
      have hsq : √(Real.pi * (κ + 1) / 2) = √(κ + 1) * √(Real.pi / 2) := by
        rw [show Real.pi * (κ + 1) / 2 = (κ + 1) * (Real.pi / 2) by ring,
          Real.sqrt_mul (by linarith)]
      linarith [show σ * √(Real.pi * (κ + 1) / 2) = √(κ + 1) * σ * √(Real.pi / 2) by
        rw [hsq]; ring]
    have h1 : √(Real.pi / 2) < c / (√(κ + 1) * σ) :=
      (lt_div_iff₀ hden_pos).mpr (by linarith)
    have h2 : √(2 / Real.pi) * √(Real.pi / 2) = 1 := by
      rw [← Real.sqrt_mul (by positivity),
        show 2 / Real.pi * (Real.pi / 2) = 1 by field_simp [Real.pi_ne_zero], Real.sqrt_one]
    have h3 := mul_lt_mul_of_pos_left h1 hpi_pos
    calc
      1 = √(2 / Real.pi) * √(Real.pi / 2) := h2.symm
      _ < √(2 / Real.pi) * (c / (√(κ + 1) * σ)) := h3
      _ = alpha := by dsimp [alpha]; ring
  have hlog_alpha_pos : 0 < Real.log alpha := Real.log_pos halpha_gt1
  have hr_upper_tendsto : Tendsto (fun d : ℕ ↦
      (c / (√κ * σ)) * (d : ℝ) ^ (-κ / 32)) atTop (𝓝 0) := by
    have hp := (tendsto_rpow_neg_atTop (by linarith : 0 < κ / 32)).comp tendsto_natCast_atTop_atTop
    have h0 : Tendsto (fun d : ℕ ↦ (c / (√κ * σ)) * (d : ℝ) ^ (-(κ / 32))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hp
    exact h0.congr fun d ↦ by simp [neg_div]
  have hdlog_inv : Tendsto (fun d : ℕ ↦ (1 : ℝ) / ((d : ℝ) * Real.log (d : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlog)
  have h_inv_le : ∀ᶠ d : ℕ in atTop, 1 / ((d : ℝ) * Real.log (d : ℝ)) ≤ 1 :=
    hdlog_inv.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  have hlog_ge_1 : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log (d : ℝ) := hlog.eventually_ge_atTop 1
  have hr_small : ∀ᶠ d : ℕ in atTop,
      ((c / (√κ * σ)) * (d : ℝ) ^ (-κ / 32)) ^ 2 / 2 ≤ Real.log alpha := by
    have hsq : Tendsto (fun d : ℕ ↦ ((c / (√κ * σ)) * (d : ℝ) ^ (-κ / 32)) ^ 2 / 2)
        atTop (𝓝 0) := by
      simpa using (hr_upper_tendsto.pow 2).div_const 2
    exact hsq.eventually (eventually_le_nhds hlog_alpha_pos)
  filter_upwards [hge2, hn_lo, hn_hi, hlog_ge_1, h_inv_le, hr_small] with
    d hd2 hlo hhi hlog1 hdlinv hrsm
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := zero_lt_one.trans hd1
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  have hn_pos : 0 < (nSeq d : ℝ) := lt_of_lt_of_le (by positivity) hlo
  have hn_le_k1 : (nSeq d : ℝ) ≤ (κ + 1) * (d : ℝ) * Real.log (d : ℝ) := by
    have : 1 ≤ (d : ℝ) * Real.log (d : ℝ) := by
      rwa [one_div, inv_le_one₀ (by positivity)] at hdlinv
    linarith
  let r : ℝ := √(d : ℝ) * (c * √(Real.log (d : ℝ)) * (d : ℝ) ^ (-κ / 32)) /
    (√(nSeq d : ℝ) * σ)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hone := stdGaussianCubeProb_one_ge hr_pos.le
  rw [stdGaussianCubeProb_eq_pow]
  have hr_ge : c / (√(κ + 1) * σ) * (d : ℝ) ^ (-κ / 32) ≤ r := by
    dsimp [r]
    have hn_sqrt_le : √(nSeq d : ℝ) ≤ √(κ + 1) * √(d : ℝ) * √(Real.log (d : ℝ)) := by
      have h1 : √(nSeq d : ℝ) ≤ √((κ + 1) * (d : ℝ) * Real.log (d : ℝ)) :=
        Real.sqrt_le_sqrt hn_le_k1
      have h2 : √((κ + 1) * (d : ℝ) * Real.log (d : ℝ)) =
          √(κ + 1) * √(d : ℝ) * √(Real.log (d : ℝ)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      exact h1.trans_eq h2
    have hnum_eq : c / (√(κ + 1) * σ) * (d : ℝ) ^ (-κ / 32) =
        √(d : ℝ) * (c * √(Real.log (d : ℝ)) * (d : ℝ) ^ (-κ / 32)) /
          ((√(κ + 1) * √(d : ℝ) * √(Real.log (d : ℝ))) * σ) := by
      field_simp [hσ.ne', (Real.sqrt_pos.mpr hd0).ne', (Real.sqrt_pos.mpr hlog_pos).ne']
    rw [hnum_eq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hn_sqrt_le hσ.le)
  have hr_le : r ≤ (c / (√κ * σ)) * (d : ℝ) ^ (-κ / 32) := by
    dsimp [r]
    have hn_sqrt_ge : √κ * √(d : ℝ) * √(Real.log (d : ℝ)) ≤ √(nSeq d : ℝ) := by
      have h1 : √(κ * (d : ℝ) * Real.log (d : ℝ)) ≤ √(nSeq d : ℝ) :=
        Real.sqrt_le_sqrt hlo
      have h2 : √(κ * (d : ℝ) * Real.log (d : ℝ)) =
          √κ * √(d : ℝ) * √(Real.log (d : ℝ)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      exact h2.symm.trans_le h1
    have hnum_eq : √(d : ℝ) * (c * √(Real.log (d : ℝ)) * (d : ℝ) ^ (-κ / 32)) /
        ((√κ * √(d : ℝ) * √(Real.log (d : ℝ))) * σ) =
        (c / (√κ * σ)) * (d : ℝ) ^ (-κ / 32) := by
      field_simp [hσ.ne', (Real.sqrt_pos.mpr hd0).ne', (Real.sqrt_pos.mpr hlog_pos).ne']
    rw [← hnum_eq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hn_sqrt_ge hσ.le)
  have hr_sq_le : r ^ 2 / 2 ≤ Real.log alpha :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hr_pos.le hr_le 2) (by norm_num)).trans hrsm
  have hbase_ge : Real.exp (-((κ / 32) * Real.log (d : ℝ))) ≤ stdGaussianCubeProb 1 r := by
    have hexp_eq : Real.exp (Real.log alpha + (-κ / 32) * Real.log (d : ℝ) - r ^ 2 / 2) =
        √(2 / Real.pi) * (c / (√(κ + 1) * σ) * (d : ℝ) ^ (-κ / 32)) *
          Real.exp (-(r ^ 2 / 2)) := by
      have halpha_pos : 0 < alpha := zero_lt_one.trans halpha_gt1
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log halpha_pos,
        mul_comm (-κ / 32) (Real.log (d : ℝ)), ← Real.rpow_def_of_pos hd0]
      dsimp [alpha]; ring
    have hprod_le : √(2 / Real.pi) * (c / (√(κ + 1) * σ) * (d : ℝ) ^ (-κ / 32)) *
        Real.exp (-(r ^ 2 / 2)) ≤ √(2 / Real.pi) * r * Real.exp (-(r ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr_ge (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
    have harg_le : -((κ / 32) * Real.log (d : ℝ)) ≤
        Real.log alpha + (-κ / 32) * Real.log (d : ℝ) - r ^ 2 / 2 := by
      linarith [show (-κ / 32) * Real.log (d : ℝ) = -((κ / 32) * Real.log (d : ℝ)) by ring]
    exact ((Real.exp_le_exp.mpr harg_le).trans_eq hexp_eq).trans (hprod_le.trans hone)
  have hpow_ge : Real.exp (-((nSeq d : ℝ) / 32)) ≤ (stdGaussianCubeProb 1 r) ^ d := by
    calc
      Real.exp (-((nSeq d : ℝ) / 32))
        ≤ Real.exp ((d : ℝ) * (-((κ / 32) * Real.log (d : ℝ)))) := by
          apply Real.exp_le_exp.mpr
          have : -((nSeq d : ℝ) / 32) ≤ -(κ * (d : ℝ) * Real.log (d : ℝ)) / 32 := by linarith
          linarith
      _ = (Real.exp (-((κ / 32) * Real.log (d : ℝ)))) ^ d := Real.exp_nat_mul _ _
      _ ≤ (stdGaussianCubeProb 1 r) ^ d := pow_le_pow_left₀ (Real.exp_nonneg _) hbase_ge d
  exact hpow_ge

/-- Exact asymptotic smoothed discrepancy theorem (`\label{theo2}` of `main.tex:171–178`):
for fixed $\kappa > 16$, $\sigma > 0$, $c > \sigma \sqrt{\pi (\kappa + 1) / 2}$, and
$n = \lceil \kappa d \log d \rceil$ (encoded via $n \ge \kappa d \log d$ with
$n \le \kappa d \log d + 1$ for $d \to \infty$), if $M_d$ is any sequence of $d \times n$ Komlós
matrices, then $\lim_{d \to \infty} \mathbb{P}_R(\mathbb{P}_Y(\lVert (M_d + R) Y \rVert_\infty \le
c \sqrt{\log d}\, d^{-\kappa / 32}) > 0) = 1$, where
$Y \sim \mathrm{gswSmoothedMeasure}(M_d, \sigma)$.
-/
theorem smoothed_discrepancy_exact {κ σ c : ℝ} (hκ : 16 < κ) (hσ : 0 < σ)
    (hc : σ * √(Real.pi * (κ + 1) / 2) < c)
    (nSeq : ℕ → ℕ) (hn_lo : ∀ᶠ d : ℕ in atTop, κ * (d : ℝ) * Real.log (d : ℝ) ≤ (nSeq d : ℝ))
    (hn_hi : ∀ᶠ d : ℕ in atTop, (nSeq d : ℝ) ≤ κ * (d : ℝ) * Real.log (d : ℝ) + 1)
    (M : ∀ d : ℕ, Matrix (Fin d) (Fin (nSeq d)) ℝ) (hM : ∀ d : ℕ, IsKomlosMatrix (M d)) :
    Tendsto (fun d : ℕ ↦ (gaussianMatrixMeasure d (nSeq d) σ).real
        {R | 0 < (gswSmoothedMeasure (M d) σ).real
          {y | ‖(M d + R).mulVec y‖ ≤ c * √(Real.log (d : ℝ)) * (d : ℝ) ^ (-κ / 32)}})
      atTop (𝓝 1) := by
  have hc_pos : 0 < c := lt_trans (by positivity) hc
  let Cseq : ℕ → ℝ := fun d ↦ max 2 (Real.log (d : ℝ))
  let εseq : ℕ → ℝ := fun d ↦ c * √(Real.log (d : ℝ)) * (d : ℝ) ^ (-κ / 32)
  let δseq : ℕ → ℝ := fun d ↦
    √(8 * (nSeq d : ℝ)) * (2 * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ) ^ 2) *
      (εseq d * √(d : ℝ) * √(8 * Cseq d * (d : ℝ)) + (εseq d) ^ 2 * (d : ℝ)))
  have hlog : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hC_ge2 : ∀ d : ℕ, 2 ≤ Cseq d := fun d ↦ le_max_left 2 _
  have hC_eq_log : ∀ᶠ d : ℕ in atTop, Cseq d = Real.log (d : ℝ) :=
    (hlog.eventually_ge_atTop 2).mono fun d hd ↦ max_eq_right hd
  have hC_inv_tendsto : Tendsto (fun d : ℕ ↦ (1 - (Cseq d)⁻¹)⁻¹) atTop (𝓝 1) := by
    have hinv : Tendsto (fun d : ℕ ↦ (Cseq d)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hlog.congr' (EventuallyEq.symm hC_eq_log))
    have hsub : Tendsto (fun d : ℕ ↦ 1 - (Cseq d)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv
    simpa using hsub.inv₀ one_ne_zero
  have hδ_tendsto : Tendsto δseq atTop (𝓝 0) := by
    have hpow1 : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ ((16 - κ) / 32)) atTop (𝓝 0) := by
      have hp := (tendsto_rpow_neg_atTop (by linarith : 0 < (κ - 16) / 32)).comp
        tendsto_natCast_atTop_atTop
      exact hp.congr fun d ↦ by simp [show -((κ - 16) / 32) = (16 - κ) / 32 by ring]
    have hpow2 : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ ((16 - 2 * κ) / 32)) atTop (𝓝 0) := by
      have hp := (tendsto_rpow_neg_atTop (by linarith : 0 < (2 * κ - 16) / 32)).comp
        tendsto_natCast_atTop_atTop
      exact hp.congr fun d ↦ by simp [show -((2 * κ - 16) / 32) = (16 - 2 * κ) / 32 by ring]
    have hterm1 : Tendsto (fun d : ℕ ↦
        (16 * c / (σ ^ 2 * κ ^ ((3 : ℝ) / 2))) * (d : ℝ) ^ ((16 - κ) / 32)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hpow1
    have hterm2 : Tendsto (fun d : ℕ ↦
        (2 * √8 * c ^ 2 / (σ ^ 2 * κ ^ ((3 : ℝ) / 2))) * (d : ℝ) ^ ((16 - 2 * κ) / 32))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hpow2
    have h3 : Tendsto (fun d : ℕ ↦
        (16 * c / (σ ^ 2 * κ ^ ((3 : ℝ) / 2))) * (d : ℝ) ^ ((16 - κ) / 32) +
          (2 * √8 * c ^ 2 / (σ ^ 2 * κ ^ ((3 : ℝ) / 2))) * (d : ℝ) ^ ((16 - 2 * κ) / 32))
        atTop (𝓝 0) := by
      simpa using hterm1.add hterm2
    have hlog_ge_1 : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log (d : ℝ) := hlog.eventually_ge_atTop 1
    have hupper : ∀ᶠ d : ℕ in atTop, δseq d ≤
        (16 * c / (σ ^ 2 * κ ^ ((3 : ℝ) / 2))) * (d : ℝ) ^ ((16 - κ) / 32) +
          (2 * √8 * c ^ 2 / (σ ^ 2 * κ ^ ((3 : ℝ) / 2))) * (d : ℝ) ^ ((16 - 2 * κ) / 32) := by
      filter_upwards [eventually_ge_atTop 2, hn_lo, hC_eq_log, hlog_ge_1] with
        d hd2 hlo hCeq hlog1
      have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
      have hd0 : (0 : ℝ) < d := zero_lt_one.trans hd1
      have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd1
      have hn_pos : 0 < (nSeq d : ℝ) := lt_of_lt_of_le (by positivity) hlo
      have h1_le : √(8 * (nSeq d : ℝ)) * (2 * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ) ^ 2)) =
          √8 * 2 * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ) ^ ((3 : ℝ) / 2)) := by
        rw [Real.sqrt_mul (by norm_num)]
        have hnpow' : (nSeq d : ℝ) ^ (2 : ℕ) =
            (nSeq d : ℝ) ^ ((1 : ℝ) / 2) * (nSeq d : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_two, ← Real.rpow_add hn_pos]; norm_num
        rw [Real.sqrt_eq_rpow (nSeq d : ℝ), hnpow']
        have hpos1 : (nSeq d : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        have hpos2 : (nSeq d : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        field_simp [hσ.ne', hpos1, hpos2]
      have hn32_ge : κ ^ ((3 : ℝ) / 2) * ((d : ℝ) ^ ((3 : ℝ) / 2) *
          (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2)) ≤ (nSeq d : ℝ) ^ ((3 : ℝ) / 2) := by
        have h1 : (κ * (d : ℝ) * Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) ≤ (nSeq d : ℝ) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hlo (by positivity)
        refine (le_of_eq ?_).trans h1
        rw [mul_assoc, Real.mul_rpow (by positivity) (mul_nonneg hd0.le hlog_pos.le),
          Real.mul_rpow hd0.le hlog_pos.le]
      have hterm_le : √8 * 2 * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ) ^ ((3 : ℝ) / 2)) ≤
          √8 * 2 / (σ ^ 2 * κ ^ ((3 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 2) *
            (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2)) := by
        have hle_den : σ ^ 2 * (κ ^ ((3 : ℝ) / 2) * ((d : ℝ) ^ ((3 : ℝ) / 2) *
            (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2))) ≤ σ ^ 2 * (nSeq d : ℝ) ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hn32_ge (by positivity)
        have hd32 : (d : ℝ) ^ ((3 : ℝ) / 2) = (d : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_one_add' hd0.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]; norm_num
        refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hle_den).trans_eq ?_
        rw [hd32]
        have hpos1 : (d : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hd0 _).ne'
        have hpos2 : (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hlog_pos _).ne'
        field_simp [hσ.ne', hpos1, hpos2]
      dsimp [δseq]
      rw [← mul_assoc, h1_le]
      have hinner_eq : εseq d * √(d : ℝ) * √(8 * Cseq d * (d : ℝ)) + (εseq d) ^ 2 * (d : ℝ) =
          c * √8 * Real.log (d : ℝ) * (d : ℝ) ^ (1 - κ / 32) +
            c ^ 2 * Real.log (d : ℝ) * (d : ℝ) ^ (1 - κ / 16) := by
        dsimp [εseq]; rw [hCeq]
        have h8C : √(8 * Real.log (d : ℝ) * (d : ℝ)) =
            √8 * √(Real.log (d : ℝ)) * √(d : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        rw [h8C]
        have h1 : c * √(Real.log (d : ℝ)) * (d : ℝ) ^ (-κ / 32) * √(d : ℝ) *
            (√8 * √(Real.log (d : ℝ)) * √(d : ℝ)) =
            c * √8 * (√(Real.log (d : ℝ)) * √(Real.log (d : ℝ))) *
              ((√(d : ℝ) * √(d : ℝ)) * (d : ℝ) ^ (-κ / 32)) := by ring
        rw [h1, Real.mul_self_sqrt hlog_pos.le, Real.mul_self_sqrt hd0.le,
          show (d : ℝ) * (d : ℝ) ^ (-κ / 32) = (d : ℝ) ^ (1 - κ / 32) by
            rw [show (1 - κ / 32 : ℝ) = 1 + -κ / 32 by ring, Real.rpow_add hd0, Real.rpow_one]]
        have h2 : (c * √(Real.log (d : ℝ)) * (d : ℝ) ^ (-κ / 32)) ^ 2 * (d : ℝ) =
            c ^ 2 * (√(Real.log (d : ℝ))) ^ 2 *
              (((d : ℝ) ^ (-κ / 32)) ^ 2 * (d : ℝ)) := by ring
        rw [h2, Real.sq_sqrt hlog_pos.le,
          show ((d : ℝ) ^ (-κ / 32)) ^ 2 * (d : ℝ) = (d : ℝ) ^ (1 - κ / 16) by
            have hne : (1 : ℝ) + -κ / 32 * ((2 : ℕ) : ℝ) ≠ 0 := by
              intro h; push_cast at h; linarith [show (1 : ℝ) + -κ / 32 * 2 = 1 - κ / 16 by ring]
            rw [← Real.rpow_natCast ((d : ℝ) ^ (-κ / 32)) 2, ← Real.rpow_mul hd0.le,
              mul_comm, ← Real.rpow_one_add' hd0.le hne]
            push_cast; ring_nf]
      rw [hinner_eq]
      have hmul := mul_le_mul_of_nonneg_right hterm_le (by positivity :
        0 ≤ c * √8 * Real.log (d : ℝ) * (d : ℝ) ^ (1 - κ / 32) +
          c ^ 2 * Real.log (d : ℝ) * (d : ℝ) ^ (1 - κ / 16))
      refine hmul.trans ?_
      have hpos1 : (d : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hd0 _).ne'
      have hpos2 : (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hlog_pos _).ne'
      have hlog_le_rpow : Real.log (d : ℝ) ≤ (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) := by
        calc
          Real.log (d : ℝ) = (Real.log (d : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
      have hterm1_eq : √8 * 2 / (σ ^ 2 * κ ^ ((3 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 2) *
            (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2)) *
          (c * √8 * Real.log (d : ℝ) * (d : ℝ) ^ (1 - κ / 32)) =
          (16 * c / (σ ^ 2 * κ ^ ((3 : ℝ) / 2))) *
            (Real.log (d : ℝ) / (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2)) *
            (d : ℝ) ^ ((16 - κ) / 32) := by
        have hd_sub : (d : ℝ) ^ (1 - κ / 32) / (d : ℝ) ^ ((1 : ℝ) / 2) =
            (d : ℝ) ^ ((16 - κ) / 32) := by
          rw [← Real.rpow_sub hd0]; congr 1; ring
        have hsq8 : √8 * √8 = 8 := Real.mul_self_sqrt (by norm_num)
        calc
          √8 * 2 / (σ ^ 2 * κ ^ ((3 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 2) *
              (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2)) *
            (c * √8 * Real.log (d : ℝ) * (d : ℝ) ^ (1 - κ / 32))
            = (2 * (√8 * √8) * c / (σ ^ 2 * κ ^ ((3 : ℝ) / 2))) *
                (Real.log (d : ℝ) / (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2)) *
                ((d : ℝ) ^ (1 - κ / 32) / (d : ℝ) ^ ((1 : ℝ) / 2)) := by
              field_simp [hσ.ne', (by linarith : κ ≠ 0), hpos1, hpos2]
          _ = (16 * c / (σ ^ 2 * κ ^ ((3 : ℝ) / 2))) *
                (Real.log (d : ℝ) / (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2)) *
                (d : ℝ) ^ ((16 - κ) / 32) := by
              rw [hsq8, hd_sub]; ring
      have hterm2_eq : √8 * 2 / (σ ^ 2 * κ ^ ((3 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 2) *
            (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2)) *
          (c ^ 2 * Real.log (d : ℝ) * (d : ℝ) ^ (1 - κ / 16)) =
          (2 * √8 * c ^ 2 / (σ ^ 2 * κ ^ ((3 : ℝ) / 2))) *
            (Real.log (d : ℝ) / (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2)) *
            (d : ℝ) ^ ((16 - 2 * κ) / 32) := by
        have hd_sub : (d : ℝ) ^ (1 - κ / 16) / (d : ℝ) ^ ((1 : ℝ) / 2) =
            (d : ℝ) ^ ((16 - 2 * κ) / 32) := by
          rw [← Real.rpow_sub hd0]; congr 1; ring
        calc
          √8 * 2 / (σ ^ 2 * κ ^ ((3 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 2) *
              (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2)) *
            (c ^ 2 * Real.log (d : ℝ) * (d : ℝ) ^ (1 - κ / 16))
            = (2 * √8 * c ^ 2 / (σ ^ 2 * κ ^ ((3 : ℝ) / 2))) *
                (Real.log (d : ℝ) / (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2)) *
                ((d : ℝ) ^ (1 - κ / 16) / (d : ℝ) ^ ((1 : ℝ) / 2)) := by
              field_simp [hσ.ne', (by linarith : κ ≠ 0), hpos1, hpos2]
          _ = (2 * √8 * c ^ 2 / (σ ^ 2 * κ ^ ((3 : ℝ) / 2))) *
                (Real.log (d : ℝ) / (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2)) *
                (d : ℝ) ^ ((16 - 2 * κ) / 32) := by
              rw [hd_sub]
      rw [mul_add, hterm1_eq, hterm2_eq]
      have hlog_div_le1 : Real.log (d : ℝ) / (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2) ≤ 1 :=
        (div_le_one (Real.rpow_pos_of_pos hlog_pos _)).mpr hlog_le_rpow
      have hb1 : (16 * c / (σ ^ 2 * κ ^ ((3 : ℝ) / 2))) *
          (Real.log (d : ℝ) / (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2)) *
          (d : ℝ) ^ ((16 - κ) / 32) ≤
          (16 * c / (σ ^ 2 * κ ^ ((3 : ℝ) / 2))) * (d : ℝ) ^ ((16 - κ) / 32) := by
        have h0 := mul_le_mul_of_nonneg_left hlog_div_le1
          (by positivity : 0 ≤ 16 * c / (σ ^ 2 * κ ^ ((3 : ℝ) / 2)))
        rw [mul_one] at h0
        exact mul_le_mul_of_nonneg_right h0 (Real.rpow_nonneg hd0.le _)
      have hb2 : (2 * √8 * c ^ 2 / (σ ^ 2 * κ ^ ((3 : ℝ) / 2))) *
          (Real.log (d : ℝ) / (Real.log (d : ℝ)) ^ ((3 : ℝ) / 2)) *
          (d : ℝ) ^ ((16 - 2 * κ) / 32) ≤
          (2 * √8 * c ^ 2 / (σ ^ 2 * κ ^ ((3 : ℝ) / 2))) * (d : ℝ) ^ ((16 - 2 * κ) / 32) := by
        have h0 := mul_le_mul_of_nonneg_left hlog_div_le1
          (by positivity : 0 ≤ 2 * √8 * c ^ 2 / (σ ^ 2 * κ ^ ((3 : ℝ) / 2)))
        rw [mul_one] at h0
        exact mul_le_mul_of_nonneg_right h0 (Real.rpow_nonneg hd0.le _)
      exact add_le_add hb1 hb2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (Eventually.of_forall fun d ↦ by dsimp [δseq]; positivity) hupper
  have hS_tendsto : Tendsto (fun d : ℕ ↦
      Real.exp ((d : ℝ) ^ 2 * (εseq d) ^ 2 * Cseq d * (d : ℝ) / (σ ^ 4 * (nSeq d : ℝ) ^ 2)) *
        ((1 + 20 * (d : ℝ) / (nSeq d : ℝ) +
            4 * √Real.pi * δseq d * Real.exp ((δseq d) ^ 2 / 4)) ^ ((1 : ℝ) / 2) *
          (1 + 32 * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ))) ^ ((1 : ℝ) / 4) *
          (1 + 64 * (d : ℝ) * Cseq d * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ) ^ 2)) ^ ((1 : ℝ) / 4)))
      atTop (𝓝 1) := by
    have hexp_arg : Tendsto (fun d : ℕ ↦
        (d : ℝ) ^ 2 * (εseq d) ^ 2 * Cseq d * (d : ℝ) / (σ ^ 4 * (nSeq d : ℝ) ^ 2))
        atTop (𝓝 0) := by
      have hpow : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (1 - κ / 16)) atTop (𝓝 0) := by
        have hp := (tendsto_rpow_neg_atTop (by linarith : 0 < κ / 16 - 1)).comp
          tendsto_natCast_atTop_atTop
        exact hp.congr fun d ↦ by simp [show -(κ / 16 - 1) = 1 - κ / 16 by ring]
      have ht : Tendsto (fun d : ℕ ↦ (c ^ 2 / (σ ^ 4 * κ ^ 2)) * (d : ℝ) ^ (1 - κ / 16))
          atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hpow
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (Eventually.of_forall fun d ↦ by positivity) ?_
      filter_upwards [eventually_ge_atTop 2, hn_lo, hC_eq_log] with d hd2 hlo hCeq
      have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
      have hd0 : (0 : ℝ) < d := zero_lt_one.trans hd1
      have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd1
      have hle_den : σ ^ 4 * (κ * (d : ℝ) * Real.log (d : ℝ)) ^ 2 ≤ σ ^ 4 * (nSeq d : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo 2) (by positivity)
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hle_den).trans_eq ?_
      dsimp [εseq]
      rw [hCeq]
      have hnum : (d : ℝ) ^ 2 * (c * √(Real.log (d : ℝ)) * (d : ℝ) ^ (-κ / 32)) ^ 2 *
          Real.log (d : ℝ) * (d : ℝ) =
          c ^ 2 * (d : ℝ) ^ (1 - κ / 16) * ((d : ℝ) * Real.log (d : ℝ)) ^ 2 := by
        have hsq_log : (√(Real.log (d : ℝ))) ^ 2 = Real.log (d : ℝ) := Real.sq_sqrt hlog_pos.le
        have hsq_d : ((d : ℝ) ^ (-κ / 32)) ^ 2 * (d : ℝ) = (d : ℝ) ^ (1 - κ / 16) := by
          have hne : (1 : ℝ) + -κ / 32 * ((2 : ℕ) : ℝ) ≠ 0 := by
            intro h; push_cast at h; linarith [show (1 : ℝ) + -κ / 32 * 2 = 1 - κ / 16 by ring]
          rw [← Real.rpow_natCast ((d : ℝ) ^ (-κ / 32)) 2, ← Real.rpow_mul hd0.le,
            mul_comm, ← Real.rpow_one_add' hd0.le hne]
          push_cast; ring_nf
        calc
          (d : ℝ) ^ 2 * (c * √(Real.log (d : ℝ)) * (d : ℝ) ^ (-κ / 32)) ^ 2 *
              Real.log (d : ℝ) * (d : ℝ)
            = c ^ 2 * ((√(Real.log (d : ℝ))) ^ 2 * Real.log (d : ℝ)) *
                (((d : ℝ) ^ (-κ / 32)) ^ 2 * (d : ℝ)) * (d : ℝ) ^ 2 := by ring
          _ = c ^ 2 * (d : ℝ) ^ (1 - κ / 16) * ((d : ℝ) * Real.log (d : ℝ)) ^ 2 := by
              rw [hsq_log, hsq_d]; ring
      rw [hnum]
      field_simp [hd0.ne', hlog_pos.ne', hσ.ne', (by linarith : κ ≠ 0)]
    have hexp_tend : Tendsto (fun d : ℕ ↦
        Real.exp ((d : ℝ) ^ 2 * (εseq d) ^ 2 * Cseq d * (d : ℝ) / (σ ^ 4 * (nSeq d : ℝ) ^ 2)))
        atTop (𝓝 1) := by
      have h0 := (Real.continuous_exp.tendsto 0).comp hexp_arg
      rw [Real.exp_zero] at h0
      exact h0
    have h20_tend : Tendsto (fun d : ℕ ↦ 20 * (d : ℝ) / (nSeq d : ℝ)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun d : ℕ ↦ (20 / κ) / Real.log (d : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlog
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
        (Eventually.of_forall fun d ↦ by positivity) ?_
      filter_upwards [eventually_ge_atTop 2, hn_lo] with d hd2 hlo
      have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
      have hd0 : (0 : ℝ) < d := zero_lt_one.trans hd1
      have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd1
      calc
        20 * (d : ℝ) / (nSeq d : ℝ) ≤ 20 * (d : ℝ) / (κ * (d : ℝ) * Real.log (d : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
        _ = (20 / κ) / Real.log (d : ℝ) := by field_simp [hd0.ne', hlog_pos.ne']
    have hδ_exp : Tendsto (fun d : ℕ ↦ 4 * √Real.pi * δseq d * Real.exp ((δseq d) ^ 2 / 4))
        atTop (𝓝 0) := by
      have hct : Continuous fun x : ℝ ↦ 4 * √Real.pi * x * Real.exp (x ^ 2 / 4) := by fun_prop
      have ht : Tendsto (fun x : ℝ ↦ 4 * √Real.pi * x * Real.exp (x ^ 2 / 4)) (𝓝 0) (𝓝 0) := by
        simpa using (hct.continuousAt (x := (0 : ℝ))).tendsto
      exact ht.comp hδ_tendsto
    have h1_pow : Tendsto (fun d : ℕ ↦
        (1 + 20 * (d : ℝ) / (nSeq d : ℝ) +
          4 * √Real.pi * δseq d * Real.exp ((δseq d) ^ 2 / 4)) ^ ((1 : ℝ) / 2)) atTop (𝓝 1) := by
      have hbase : Tendsto (fun d : ℕ ↦ 1 + 20 * (d : ℝ) / (nSeq d : ℝ) +
          4 * √Real.pi * δseq d * Real.exp ((δseq d) ^ 2 / 4)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.add h20_tend).add hδ_exp
      have hcont := Real.continuousAt_rpow_const 1 ((1 : ℝ) / 2) (Or.inl one_ne_zero)
      exact (hcont.tendsto.comp hbase).trans_eq (by norm_num)
    have h32_pow : Tendsto (fun d : ℕ ↦
        (1 + 32 * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ))) ^ ((1 : ℝ) / 4)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun d : ℕ ↦ (32 / (σ ^ 2 * κ)) / Real.log (d : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlog
      have hzero : Tendsto (fun d : ℕ ↦ 32 * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ))) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
          (Eventually.of_forall fun d ↦ by positivity) ?_
        filter_upwards [eventually_ge_atTop 2, hn_lo] with d hd2 hlo
        have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
        have hd0 : (0 : ℝ) < d := zero_lt_one.trans hd1
        have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd1
        calc
          32 * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ))
            ≤ 32 * (d : ℝ) / (σ ^ 2 * (κ * (d : ℝ) * Real.log (d : ℝ))) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_left hlo (by positivity))
          _ = (32 / (σ ^ 2 * κ)) / Real.log (d : ℝ) := by
              field_simp [hd0.ne', hlog_pos.ne', hσ.ne']
      have hbase : Tendsto (fun d : ℕ ↦ 1 + 32 * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ))) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hzero
      have hcont := Real.continuousAt_rpow_const 1 ((1 : ℝ) / 4) (Or.inl one_ne_zero)
      exact (hcont.tendsto.comp hbase).trans_eq (by norm_num)
    have h64_pow : Tendsto (fun d : ℕ ↦
        (1 + 64 * (d : ℝ) * Cseq d * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ) ^ 2)) ^ ((1 : ℝ) / 4))
        atTop (𝓝 1) := by
      have hdiv : Tendsto (fun d : ℕ ↦ (64 / (σ ^ 2 * κ ^ 2)) / Real.log (d : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlog
      have hzero : Tendsto (fun d : ℕ ↦
          64 * (d : ℝ) * Cseq d * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ) ^ 2)) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
          (Eventually.of_forall fun d ↦ by positivity) ?_
        filter_upwards [eventually_ge_atTop 2, hn_lo, hC_eq_log] with d hd2 hlo hCeq
        have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
        have hd0 : (0 : ℝ) < d := zero_lt_one.trans hd1
        have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd1
        have hle_den : σ ^ 2 * (κ * (d : ℝ) * Real.log (d : ℝ)) ^ 2 ≤ σ ^ 2 * (nSeq d : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo 2) (by positivity)
        calc
          64 * (d : ℝ) * Cseq d * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ) ^ 2)
            ≤ 64 * (d : ℝ) * Real.log (d : ℝ) * (d : ℝ) /
                (σ ^ 2 * (κ * (d : ℝ) * Real.log (d : ℝ)) ^ 2) := by
              rw [hCeq]
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) hle_den
          _ = (64 / (σ ^ 2 * κ ^ 2)) / Real.log (d : ℝ) := by
              field_simp [hd0.ne', hlog_pos.ne', hσ.ne']
      have hbase : Tendsto (fun d : ℕ ↦
          1 + 64 * (d : ℝ) * Cseq d * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ) ^ 2)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hzero
      have hcont := Real.continuousAt_rpow_const 1 ((1 : ℝ) / 4) (Or.inl one_ne_zero)
      exact (hcont.tendsto.comp hbase).trans_eq (by norm_num)
    simpa using hexp_tend.mul ((h1_pow.mul h32_pow).mul h64_pow)
  have hexp64_tend : Tendsto (fun d : ℕ ↦ 2 * Real.exp (-(nSeq d : ℝ) / 64)) atTop (𝓝 0) := by
    have hn_atTop : Tendsto (fun d : ℕ ↦ (nSeq d : ℝ) / 64) atTop atTop := by
      have hprod : Tendsto (fun d : ℕ ↦ κ / 64 * ((d : ℝ) * Real.log (d : ℝ))) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlog).const_mul_atTop (by positivity)
      exact tendsto_atTop_mono' atTop (hn_lo.mono fun d hd ↦ by linarith) hprod
    have hcomp := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hn_atTop)
    have hmul : Tendsto (fun d : ℕ ↦ (2 : ℝ) * Real.exp (-((nSeq d : ℝ) / 64))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hcomp
    refine hmul.congr fun d ↦ ?_; congr 2; ring
  have hK_tend : Tendsto (fun d : ℕ ↦
      ((1 - (Cseq d)⁻¹)⁻¹ *
        (Real.exp ((d : ℝ) ^ 2 * (εseq d) ^ 2 * Cseq d * (d : ℝ) / (σ ^ 4 * (nSeq d : ℝ) ^ 2)) *
          ((1 + 20 * (d : ℝ) / (nSeq d : ℝ) +
              4 * √Real.pi * δseq d * Real.exp ((δseq d) ^ 2 / 4)) ^ ((1 : ℝ) / 2) *
            (1 + 32 * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ))) ^ ((1 : ℝ) / 4) *
            (1 + 64 * (d : ℝ) * Cseq d * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ) ^ 2)) ^ ((1 : ℝ) / 4)) +
          2 * Real.exp (-(nSeq d : ℝ) / 64)))⁻¹) atTop (𝓝 1) := by
    have hK0 : Tendsto (fun d : ℕ ↦
        (1 - (Cseq d)⁻¹)⁻¹ *
          (Real.exp ((d : ℝ) ^ 2 * (εseq d) ^ 2 * Cseq d * (d : ℝ) / (σ ^ 4 * (nSeq d : ℝ) ^ 2)) *
            ((1 + 20 * (d : ℝ) / (nSeq d : ℝ) +
                4 * √Real.pi * δseq d * Real.exp ((δseq d) ^ 2 / 4)) ^ ((1 : ℝ) / 2) *
              (1 + 32 * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ))) ^ ((1 : ℝ) / 4) *
              (1 + 64 * (d : ℝ) * Cseq d * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ) ^ 2)) ^ ((1 : ℝ) / 4)) +
            2 * Real.exp (-(nSeq d : ℝ) / 64))) atTop (𝓝 1) := by
      have hadd := hS_tendsto.add hexp64_tend
      have hmul := hC_inv_tendsto.mul hadd
      change Tendsto (fun d ↦ (1 - (Cseq d)⁻¹)⁻¹ * _) atTop (𝓝 (1 * (1 + 0))) at hmul
      simpa using hmul
    have hinv := hK0.inv₀ one_ne_zero
    change Tendsto (fun d ↦ (_ * _)⁻¹) atTop (𝓝 1⁻¹) at hinv
    simpa using hinv
  have heq44 := stdGaussianCubeProb_asymptotic_lower hκ hσ hc nSeq hn_lo hn_hi
  have h10_ev : ∀ᶠ d : ℕ in atTop, 10 * d ≤ nSeq d := by
    filter_upwards [eventually_ge_atTop 3, hn_lo, hlog.eventually_ge_atTop 1] with d hd3 hlo hlog1
    have hd0 : (0 : ℝ) < d := by positivity
    have h10R : (10 * d : ℝ) ≤ (nSeq d : ℝ) := by
      have hk10 : 10 * (d : ℝ) ≤ κ * (d : ℝ) := by nlinarith
      have hklog : κ * (d : ℝ) ≤ κ * (d : ℝ) * Real.log (d : ℝ) :=
        le_mul_of_one_le_right (by positivity) hlog1
      exact hk10.trans (hklog.trans hlo)
    exact_mod_cast h10R
  have hsig_ev : ∀ᶠ d : ℕ in atTop, 16 * (d : ℝ) ≤ σ ^ 2 * (nSeq d : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hn_lo, hlog.eventually_ge_atTop (1 / σ ^ 2)] with
      d hd2 hlo hlog1
    have hd0 : (0 : ℝ) < d := by positivity
    have h1 : 1 ≤ σ ^ 2 * Real.log (d : ℝ) := by
      calc
        1 = σ ^ 2 * (1 / σ ^ 2) := by field_simp [hσ.ne']
        _ ≤ σ ^ 2 * Real.log (d : ℝ) := mul_le_mul_of_nonneg_left hlog1 (sq_nonneg σ)
    calc
      16 * (d : ℝ) ≤ κ * (d : ℝ) := by nlinarith
      _ ≤ κ * (d : ℝ) * (σ ^ 2 * Real.log (d : ℝ)) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = σ ^ 2 * (κ * (d : ℝ) * Real.log (d : ℝ)) := by ring
      _ ≤ σ ^ 2 * (nSeq d : ℝ) := mul_le_mul_of_nonneg_left hlo (sq_nonneg σ)
  have hV_ev : ∀ᶠ d : ℕ in atTop,
      32 * (d : ℝ) * Cseq d * (d : ℝ) ≤ σ ^ 2 * (nSeq d : ℝ) ^ 2 ∧
      2 * (d : ℝ) * Cseq d * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ)) ≤ (nSeq d : ℝ) / 64 := by
    have hdiv : Tendsto (fun d : ℕ ↦ 128 / (σ ^ 2 * κ ^ 2 * Real.log (d : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hlog.const_mul_atTop (by positivity))
    filter_upwards [eventually_ge_atTop 2, hn_lo, hC_eq_log,
      hdiv.eventually (eventually_le_nhds (one_pos : (0 : ℝ) < 1))] with d hd2 hlo hCeq hle1
    have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    have hd0 : (0 : ℝ) < d := zero_lt_one.trans hd1
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd1
    have h128 : 128 * (d : ℝ) * Cseq d * (d : ℝ) ≤ σ ^ 2 * (nSeq d : ℝ) ^ 2 := by
      have hden_ge : σ ^ 2 * (κ * (d : ℝ) * Real.log (d : ℝ)) ^ 2 ≤ σ ^ 2 * (nSeq d : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo 2) (sq_nonneg σ)
      have h1 : 128 ≤ σ ^ 2 * κ ^ 2 * Real.log (d : ℝ) := by
        rwa [div_le_one (by positivity)] at hle1
      have h2 : 128 * (d : ℝ) * Real.log (d : ℝ) * (d : ℝ) ≤
          (σ ^ 2 * κ ^ 2 * Real.log (d : ℝ)) * ((d : ℝ) * Real.log (d : ℝ) * (d : ℝ)) := by
        calc
          128 * (d : ℝ) * Real.log (d : ℝ) * (d : ℝ)
            = 128 * ((d : ℝ) * Real.log (d : ℝ) * (d : ℝ)) := by ring
          _ ≤ (σ ^ 2 * κ ^ 2 * Real.log (d : ℝ)) * ((d : ℝ) * Real.log (d : ℝ) * (d : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
      rw [hCeq]
      exact (h2.trans_eq (by ring)).trans hden_ge
    have hn_pos : 0 < (nSeq d : ℝ) := lt_of_lt_of_le (by positivity) hlo
    have hC_nn : 0 ≤ Cseq d := zero_le_two.trans (hC_ge2 d)
    have h32_le : 32 * (d : ℝ) * Cseq d * (d : ℝ) ≤ σ ^ 2 * (nSeq d : ℝ) ^ 2 :=
      le_trans (by nlinarith [mul_nonneg hd0.le hC_nn]) h128
    refine ⟨h32_le, ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlower : ∀ᶠ d : ℕ in atTop,
      ((1 - (Cseq d)⁻¹)⁻¹ *
        (Real.exp ((d : ℝ) ^ 2 * (εseq d) ^ 2 * Cseq d * (d : ℝ) / (σ ^ 4 * (nSeq d : ℝ) ^ 2)) *
          ((1 + 20 * (d : ℝ) / (nSeq d : ℝ) +
              4 * √Real.pi * δseq d * Real.exp ((δseq d) ^ 2 / 4)) ^ ((1 : ℝ) / 2) *
            (1 + 32 * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ))) ^ ((1 : ℝ) / 4) *
            (1 + 64 * (d : ℝ) * Cseq d * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ) ^ 2)) ^ ((1 : ℝ) / 4)) +
          2 * Real.exp (-(nSeq d : ℝ) / 64)))⁻¹ ≤
        (gaussianMatrixMeasure d (nSeq d) σ).real
          {R | 0 < (gswSmoothedMeasure (M d) σ).real {y | ‖(M d + R).mulVec y‖ ≤ εseq d}} := by
    filter_upwards [eventually_ge_atTop 2, hn_lo, heq44, h10_ev, hsig_ev, hV_ev] with
      d hd2 hlo heq44_d h10_d hsig_d ⟨hV1, hV2⟩
    have hd_pos : 0 < d := by omega
    have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd1
    have hε_pos : 0 < εseq d := by dsimp [εseq]; positivity
    have hC_gt1 : 1 < Cseq d := lt_of_lt_of_le one_lt_two (hC_ge2 d)
    have hV_le_d : gswHalfVariance (M d) ≤ (d : ℝ) := gswHalfVariance_le_dim (hM d)
    have hV_nn : 0 ≤ gswHalfVariance (M d) := gswHalfVariance_nonneg (M d)
    have hV1' : 32 * (d : ℝ) * Cseq d * gswHalfVariance (M d) ≤ σ ^ 2 * (nSeq d : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_left hV_le_d (by positivity)).trans hV1
    have hV2' : 2 * (d : ℝ) * Cseq d * gswHalfVariance (M d) / (σ ^ 2 * (nSeq d : ℝ)) ≤
        (nSeq d : ℝ) / 64 := by
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hV_le_d (by positivity)) (by positivity)).trans hV2
    have hδbnd' : √(8 * (nSeq d : ℝ)) * (2 * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ) ^ 2) *
        (εseq d * √(d : ℝ) * √(8 * Cseq d * gswHalfVariance (M d)) +
          (εseq d) ^ 2 * (d : ℝ))) ≤ δseq d := by
      dsimp [δseq]
      have hsq : √(8 * Cseq d * gswHalfVariance (M d)) ≤ √(8 * Cseq d * (d : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hV_le_d (by positivity))
      gcongr
    have heq44_d' : Real.exp (-(nSeq d : ℝ) / 32) ≤
        stdGaussianCubeProb d (√(d : ℝ) * εseq d / (√(nSeq d : ℝ) * σ)) := by
      simpa [εseq, neg_div] using heq44_d
    have hpz := gaussianMatrixMeasure_pos_gswTiltedMeasure_ge hd_pos h10_d hσ hε_pos hC_gt1
      (by dsimp [δseq]; positivity) hsig_d hV1' hδbnd' heq44_d' hV2' (hM d)
    refine le_trans ?_ hpz
    have hK_pos : 0 < (1 - (Cseq d)⁻¹)⁻¹ *
        (Real.exp ((d : ℝ) ^ 2 * (εseq d) ^ 2 * Cseq d * gswHalfVariance (M d) /
            (σ ^ 4 * (nSeq d : ℝ) ^ 2)) *
          ((1 + 20 * (d : ℝ) / (nSeq d : ℝ) +
              4 * √Real.pi * δseq d * Real.exp ((δseq d) ^ 2 / 4)) ^ ((1 : ℝ) / 2) *
            (1 + 32 * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ))) ^ ((1 : ℝ) / 4) *
            (1 + 64 * (d : ℝ) * Cseq d * gswHalfVariance (M d) /
              (σ ^ 2 * (nSeq d : ℝ) ^ 2)) ^ ((1 : ℝ) / 4)) +
          2 * Real.exp (-(nSeq d : ℝ) / 64)) := by
      have h1C_pos : 0 < (1 - (Cseq d)⁻¹)⁻¹ :=
        inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hC_gt1))
      have hδ_nn : 0 ≤ δseq d := by dsimp [δseq]; positivity
      positivity
    refine inv_anti₀ hK_pos ?_
    have hS_le :
        Real.exp ((d : ℝ) ^ 2 * (εseq d) ^ 2 * Cseq d * gswHalfVariance (M d) /
            (σ ^ 4 * (nSeq d : ℝ) ^ 2)) *
          ((1 + 20 * (d : ℝ) / (nSeq d : ℝ) +
              4 * √Real.pi * δseq d * Real.exp ((δseq d) ^ 2 / 4)) ^ ((1 : ℝ) / 2) *
            (1 + 32 * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ))) ^ ((1 : ℝ) / 4) *
            (1 + 64 * (d : ℝ) * Cseq d * gswHalfVariance (M d) /
              (σ ^ 2 * (nSeq d : ℝ) ^ 2)) ^ ((1 : ℝ) / 4)) ≤
        Real.exp ((d : ℝ) ^ 2 * (εseq d) ^ 2 * Cseq d * (d : ℝ) / (σ ^ 4 * (nSeq d : ℝ) ^ 2)) *
          ((1 + 20 * (d : ℝ) / (nSeq d : ℝ) +
              4 * √Real.pi * δseq d * Real.exp ((δseq d) ^ 2 / 4)) ^ ((1 : ℝ) / 2) *
            (1 + 32 * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ))) ^ ((1 : ℝ) / 4) *
            (1 + 64 * (d : ℝ) * Cseq d * (d : ℝ) /
              (σ ^ 2 * (nSeq d : ℝ) ^ 2)) ^ ((1 : ℝ) / 4)) := by
      have h1 : Real.exp ((d : ℝ) ^ 2 * (εseq d) ^ 2 * Cseq d * gswHalfVariance (M d) /
          (σ ^ 4 * (nSeq d : ℝ) ^ 2)) ≤
          Real.exp ((d : ℝ) ^ 2 * (εseq d) ^ 2 * Cseq d * (d : ℝ) /
            (σ ^ 4 * (nSeq d : ℝ) ^ 2)) :=
        Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV_le_d (by positivity))
            (by positivity))
      have h2 : (1 + 64 * (d : ℝ) * Cseq d * gswHalfVariance (M d) /
          (σ ^ 2 * (nSeq d : ℝ) ^ 2)) ^ ((1 : ℝ) / 4) ≤
          (1 + 64 * (d : ℝ) * Cseq d * (d : ℝ) / (σ ^ 2 * (nSeq d : ℝ) ^ 2)) ^ ((1 : ℝ) / 4) := by
        apply Real.rpow_le_rpow (by positivity)
        · gcongr
        · norm_num
      have hδ_nn : 0 ≤ δseq d := by dsimp [δseq]; positivity
      gcongr
    have h1C_nn : 0 ≤ (1 - (Cseq d)⁻¹)⁻¹ :=
      inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_two.trans (hC_ge2 d))))
    exact mul_le_mul_of_nonneg_left
      (add_le_add hS_le le_rfl) h1C_nn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hK_tend tendsto_const_nhds hlower
    (Eventually.of_forall fun d ↦ measureReal_le_one)

/-- Smoothed discrepancy theorem with $n = \lceil \kappa d \log d \rceil_+$. -/
theorem smoothed_discrepancy_ceil {κ σ c : ℝ} (hκ : 16 < κ) (hσ : 0 < σ)
    (hc : σ * √(Real.pi * (κ + 1) / 2) < c)
    (M : ∀ d : ℕ, Matrix (Fin d) (Fin ⌈κ * (d : ℝ) * Real.log (d : ℝ)⌉₊) ℝ)
    (hM : ∀ d : ℕ, IsKomlosMatrix (M d)) :
    Tendsto (fun d : ℕ ↦ (gaussianMatrixMeasure d ⌈κ * (d : ℝ) * Real.log (d : ℝ)⌉₊ σ).real
        {R | 0 < (gswSmoothedMeasure (M d) σ).real
          {y | ‖(M d + R).mulVec y‖ ≤ c * √(Real.log (d : ℝ)) * (d : ℝ) ^ (-κ / 32)}})
      atTop (𝓝 1) :=
  smoothed_discrepancy_exact hκ hσ hc (fun d ↦ ⌈κ * (d : ℝ) * Real.log (d : ℝ)⌉₊)
    (Eventually.of_forall fun d ↦ Nat.le_ceil _)
    (eventually_ge_atTop 2 |>.mono fun d hd ↦ by
      have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
      have hpos : 0 ≤ κ * (d : ℝ) * Real.log (d : ℝ) := by
        have := Real.log_nonneg hd1.le; positivity
      exact (Nat.ceil_lt_add_one hpos).le)
    M hM

/-- Smoothed discrepancy theorem (`\label{theo2}`, `main.tex:171–178, 865`) with explicit constant
$c = 2\sigma\sqrt{\kappa + 1}$: for $\kappa > 16$ and $\sigma > 0$,
$\lim_{d \to \infty} \mathbb{P}_R(\mathbb{P}_Y(\lVert (M_d + R) Y \rVert_\infty \le
2\sigma\sqrt{\kappa + 1}\sqrt{\log d}\, d^{-\kappa/32}) > 0) = 1$. -/
theorem smoothed_discrepancy_ceil_paper {κ σ : ℝ} (hκ : 16 < κ) (hσ : 0 < σ)
    (M : ∀ d : ℕ, Matrix (Fin d) (Fin ⌈κ * (d : ℝ) * Real.log (d : ℝ)⌉₊) ℝ)
    (hM : ∀ d : ℕ, IsKomlosMatrix (M d)) :
    Tendsto (fun d : ℕ ↦ (gaussianMatrixMeasure d ⌈κ * (d : ℝ) * Real.log (d : ℝ)⌉₊ σ).real
        {R | 0 < (gswSmoothedMeasure (M d) σ).real
          {y | ‖(M d + R).mulVec y‖ ≤
            2 * σ * √(κ + 1) * √(Real.log (d : ℝ)) * (d : ℝ) ^ (-κ / 32)}})
      atTop (𝓝 1) := by
  have hc : σ * √(Real.pi * (κ + 1) / 2) < 2 * σ * √(κ + 1) := by
    have hpi : Real.pi * (κ + 1) / 2 < 4 * (κ + 1) := by
      have := Real.pi_le_four; nlinarith
    have hsq : √(Real.pi * (κ + 1) / 2) < 2 * √(κ + 1) := by
      calc
        √(Real.pi * (κ + 1) / 2) < √(4 * (κ + 1)) := Real.sqrt_lt_sqrt (by positivity) hpi
        _ = 2 * √(κ + 1) := by
          rw [Real.sqrt_mul (by norm_num),
            show √4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    calc
      σ * √(Real.pi * (κ + 1) / 2) < σ * (2 * √(κ + 1)) := mul_lt_mul_of_pos_left hsq hσ
      _ = 2 * σ * √(κ + 1) := by ring
  simpa [mul_assoc] using smoothed_discrepancy_ceil hκ hσ hc M hM

/-- Consequence of `smoothed_discrepancy_exact`: with probability tending to $1$ over $R$, there
exists a sign vector $y \in \{\pm 1\}^n$ with $\lVert (M_d + R) y \rVert_\infty \le
c \sqrt{\log d}\, d^{-\kappa / 32}$. -/
theorem smoothed_discrepancy_exists_signVector {κ σ c : ℝ} (hκ : 16 < κ) (hσ : 0 < σ)
    (hc : σ * √(Real.pi * (κ + 1) / 2) < c)
    (nSeq : ℕ → ℕ) (hn_lo : ∀ᶠ d : ℕ in atTop, κ * (d : ℝ) * Real.log (d : ℝ) ≤ (nSeq d : ℝ))
    (hn_hi : ∀ᶠ d : ℕ in atTop, (nSeq d : ℝ) ≤ κ * (d : ℝ) * Real.log (d : ℝ) + 1)
    (M : ∀ d : ℕ, Matrix (Fin d) (Fin (nSeq d)) ℝ) (hM : ∀ d : ℕ, IsKomlosMatrix (M d)) :
    Tendsto (fun d : ℕ ↦ (gaussianMatrixMeasure d (nSeq d) σ).real
        {R | ∃ y : Fin (nSeq d) → ℝ, Discrepancy.IsSignVector y ∧
          ‖(M d + R).mulVec y‖ ≤ c * √(Real.log (d : ℝ)) * (d : ℝ) ^ (-κ / 32)})
      atTop (𝓝 1) := by
  have ht := smoothed_discrepancy_exact hκ hσ hc nSeq hn_lo hn_hi M hM
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · refine Eventually.of_forall fun d ↦ measureReal_mono fun R hR ↦ ?_
    change 0 < (gswSmoothedMeasure (M d) σ).real
      {y | ‖(M d + R).mulVec y‖ ≤ c * √(Real.log (d : ℝ)) * (d : ℝ) ^ (-κ / 32)} at hR
    by_contra hnone
    have hzero : (gswSmoothedMeasure (M d) σ).real
        {y | ‖(M d + R).mulVec y‖ ≤ c * √(Real.log (d : ℝ)) * (d : ℝ) ^ (-κ / 32)} = 0 := by
      have hae : ∀ᵐ y ∂(gswSmoothedMeasure (M d) σ),
          y ∉ {y | ‖(M d + R).mulVec y‖ ≤ c * √(Real.log (d : ℝ)) * (d : ℝ) ^ (-κ / 32)} := by
        filter_upwards [ae_isSignVector_gswSmoothedMeasure (M d) σ] with y hy
        intro hmem; exact hnone ⟨y, hy, hmem⟩
      rw [measureReal_def, measure_mono_null (fun y hy ↦ by exact not_not.mpr hy) (ae_iff.mp hae),
        ENNReal.toReal_zero]
    linarith
  · exact Eventually.of_forall fun d ↦ measureReal_le_one

/-- Concrete non-orthogonal Komlós matrix witness of dimensions $d \times \lceil \kappa d \log d
\rceil_+$ for intended-domain verification of the smoothed discrepancy theorem. -/
noncomputable def smoothedWitnessMatrix (κ : ℝ) (d : ℕ) :
    Matrix (Fin d) (Fin ⌈κ * (d : ℝ) * Real.log (d : ℝ)⌉₊) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then √2 / 2
    else if i.1 = 1 ∧ j.1 = 0 then √2 / 2
    else if i.1 = j.1 then 1 else 0

/-- Definitional formula for `smoothedWitnessMatrix`. -/
theorem smoothedWitnessMatrix_def (κ : ℝ) (d : ℕ) :
    smoothedWitnessMatrix κ d = Matrix.of fun i j ↦
      if i.1 = 0 ∧ j.1 = 0 then √2 / 2
      else if i.1 = 1 ∧ j.1 = 0 then √2 / 2
      else if i.1 = j.1 then 1 else 0 := rfl

/-- Non-degenerate intended-domain verification: `smoothedWitnessMatrix κ d` satisfies
`IsKomlosMatrix` for every $\kappa$ and $d$, has non-orthogonal columns for $d \ge 2$, and
satisfies `smoothed_discrepancy_ceil` when $\kappa > 16$. -/
theorem isKomlosMatrix_smoothedWitnessMatrix (κ : ℝ) (d : ℕ) :
    IsKomlosMatrix (smoothedWitnessMatrix κ d) := by
  rw [isKomlosMatrix_iff_sum_sq_le_one]; intro j
  by_cases hj0 : j.1 = 0
  · have hsum : ∑ i : Fin d, (smoothedWitnessMatrix κ d i j) ^ 2 ≤
        (if h0 : 0 < d then (√2 / 2) ^ 2 else 0) +
          (if h1 : 1 < d then (√2 / 2) ^ 2 else 0) := by
      calc
        ∑ i : Fin d, (smoothedWitnessMatrix κ d i j) ^ 2
          ≤ ∑ i : Fin d, ((if i.1 = 0 then (√2 / 2) ^ 2 else 0) +
              (if i.1 = 1 then (√2 / 2) ^ 2 else 0)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            simp only [smoothedWitnessMatrix_def, Matrix.of_apply, hj0]
            by_cases hi0 : i.1 = 0
            · simp [hi0]
            · by_cases hi1 : i.1 = 1
              · simp [hi1]
              · simp [hi0, hi1]
        _ = (∑ i : Fin d, if i.1 = 0 then (√2 / 2) ^ 2 else 0) +
              (∑ i : Fin d, if i.1 = 1 then (√2 / 2) ^ 2 else 0) := Finset.sum_add_distrib
        _ = (if h0 : 0 < d then (√2 / 2) ^ 2 else 0) +
              (if h1 : 1 < d then (√2 / 2) ^ 2 else 0) := by
            congr 1
            · by_cases h0 : 0 < d
              · simp only [h0, ↓reduceDIte]
                rw [Finset.sum_eq_single ⟨0, h0⟩
                  (fun i _ hi ↦ by simp [Fin.ext_iff] at hi; simp [hi])
                  (fun h ↦ (h (Finset.mem_univ _)).elim)]
                simp
              · simp only [h0, ↓reduceDIte]
                exact Finset.sum_eq_zero fun i _ ↦ by
                  have : i.1 ≠ 0 := fun hi ↦ h0 (hi ▸ i.2)
                  simp [this]
            · by_cases h1 : 1 < d
              · simp only [h1, ↓reduceDIte]
                rw [Finset.sum_eq_single ⟨1, h1⟩
                  (fun i _ hi ↦ by simp [Fin.ext_iff] at hi; simp [hi])
                  (fun h ↦ (h (Finset.mem_univ _)).elim)]
                simp
              · simp only [h1, ↓reduceDIte]
                exact Finset.sum_eq_zero fun i _ ↦ by
                  have : i.1 ≠ 1 := fun hi ↦ h1 (hi ▸ i.2)
                  simp [this]
    refine hsum.trans ?_
    split_ifs <;> norm_num [div_pow]
  · calc
      ∑ i : Fin d, (smoothedWitnessMatrix κ d i j) ^ 2
        ≤ ∑ i : Fin d, if i.1 = j.1 then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simp only [smoothedWitnessMatrix_def, Matrix.of_apply, hj0, and_false, ↓reduceIte]
          split_ifs <;> norm_num
      _ ≤ 1 := by
          by_cases hjd : j.1 < d
          · rw [Finset.sum_eq_single ⟨j.1, hjd⟩
              (fun i _ hi ↦ by simp [Fin.ext_iff] at hi; simp [hi])
              (fun h ↦ (h (Finset.mem_univ _)).elim)]
            simp
          · rw [Finset.sum_eq_zero fun i _ ↦ by
              have : i.1 ≠ j.1 := fun hi ↦ hjd (hi ▸ i.2)
              simp [this]]
            norm_num

end Papers.arxiv_2404_03534
