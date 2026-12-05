/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umut Şimşekli, Mert Gürbüzbalaban, Sinan
   Yıldırım, Lingjiong Zhu, "Privacy of SGD under Gaussian or Heavy-Tailed Noise: Guarantees
   without Gradient Clipping", arXiv:2403.02051 (v1), https://arxiv.org/abs/2403.02051. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02051.Dynkin

import all Papers.arxiv_2403_02051.Assumptions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Large-`p` Foster–Lyapunov Drift Bounds for Heavy-Tailed GD and SGD (Lemma 9 and Lemma 19)

Establishes the Foster–Lyapunov drift inequalities $(P V_p)(\theta) \le \beta_p V_p(\theta) + H_p$
for $p \in [1, \alpha)$ and $\alpha \in (1, 2)$ on stationary minibatch kernels, full-batch noisy
GD (Lemma 9, with and without `HasUniversalStablePoint`), and minibatch noisy SGD (Lemma 19),
plus the $O(d^{(\alpha + 1) / 2})$ dimension-scaling bound on $H_{1 + p}$ (`arXiv:2403.02051v1`).

## Main declarations

* `Papers.«arxiv-2403.02051».gdLargePBeta`, `Papers.«arxiv-2403.02051».gdLargePB1`,
  `Papers.«arxiv-2403.02051».gdLargePC1`, `Papers.«arxiv-2403.02051».gdLargePDriftConst`:
  explicit constants $\beta_p$, $\mathsf{B}_1$, $\mathsf{C}_1$, and $H_p$ (Lemma 9).
* `Papers.«arxiv-2403.02051».minibatch_stepKernel_lyapunovV_drift_large_p`,
  `Papers.«arxiv-2403.02051».lem_erg_new_p2_stationary`,
  `Papers.«arxiv-2403.02051».lem_erg_new_p2`: Lemma 9.
* `Papers.«arxiv-2403.02051».sgdKernel_def`,
  `Papers.«arxiv-2403.02051».sgdKernel_lyapunovV_drift_large_p`,
  `Papers.«arxiv-2403.02051».lem_lyapunov_sgd`: Lemma 19.
* `Papers.«arxiv-2403.02051».gdLargePDimScaleConst`,
  `Papers.«arxiv-2403.02051».gdLargePDriftConst_dimension_scaling`: explicit $d$-independent
  prefactor and $H_{1 + p} \le C \cdot d^{(\alpha + 1) / 2}$ bound (`main.tex` lines 544–556).

## Source correspondence

* Lemma 9 (`main.tex` lines 500–512, 1225–1371): `gdLargePBeta`, `gdLargePB1`, `gdLargePC1`,
  `gdLargePDriftConst`, `minibatch_stepKernel_lyapunovV_drift_large_p`,
  `lem_erg_new_p2_stationary`, `lem_erg_new_p2`.
* Dimension scaling of $H_{1 + p}$ (`main.tex` lines 544–556): `gdLargePDimScaleConst`,
  `gdLargePDriftConst_dimension_scaling`.
* Lemma 19 (`main.tex` lines 1576–1595): `sgdKernel_lyapunovV_drift_large_p`, `lem_lyapunov_sgd`.

## Formalization notes

* In `arXiv:2403.02051v1` (`main.tex` lines 1348–1350), $\mathsf{B}_1$ is written with exponent
  $p - 1$ on $4 / (m p)$ and $\mathsf{B}_2 = \frac{m p}{4} \|\theta - \vartheta_\star\|$, while
  Young's inequality on $(\mathsf{B}_1, \mathsf{B}_2^{p - 1})$ with exponents $(p, p / (p - 1))$
  claims $(\mathsf{B}_2^{p - 1})^{p / (p - 1)} / (p / (p - 1)) = \frac{m (p - 1)}{4}
  \|\theta - \vartheta_\star\|^p$. Algebraically this requires $\mathsf{B}_2 = (m p / 4)^{1 / p}
  \|\theta - \vartheta_\star\|$ and $\mathsf{B}_1 = \frac{(\sigma^\alpha / \eta) \mathsf{C} p}
  {\alpha - 1} (4 / (m p))^{(p - 1) / p}$: in $\mathsf{B}_1^p$, $((4 / (m p))^{(p - 1) / p})^p =
  (4 / (m p))^{p - 1}$, and at $p = 1$ we retain $\eta \mathsf{B}_1^1 / 1 = \frac{\mathsf{C}}
  {\alpha - 1} \sigma^\alpha$, so the drift bound holds uniformly for all $p \in [1, \alpha)$.
  (In line 546, $\mathsf{B}_1^{1 + p}$ likewise scales as $(\Gamma((d + \alpha) / 2) /
  \Gamma(d / 2))^{1 + p} = O(d^{\alpha (1 + p) / 2})$, which still satisfies $\alpha (1 + p) / 2 <
  (\alpha + 1) / 2$ for $\alpha < 2$ and $p < 1 / 2$, preserving $H_{1 + p} = O(d^{(\alpha+1)/2})$.)
* In Lemma 19 (`arXiv:2403.02051v1`, `main.tex` line 1578), the statement assumes
  $\eta < \min\{m / K_1^2, 1 / m\}$ and leaves $\alpha \in (1, 2)$ implicit via Lemma 9's
  constants $\beta_p, H_p$, while lines 1592–1594 invoke the proof of Lemma 9 (which used
  $\eta \le m / (2 K_1^2)$ and $\eta \le 1$ at lines 1258 and 1296). `lem_lyapunov_sgd` proves
  the inequality over the full stated step-size range $\eta < \min\{m / K_1^2, 1 / m\}$ (with
  standing $\alpha \in (1, 2)$ and $1 \le b \le n$) via concavity of $t \mapsto t^{p / 2}$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2403_02051

/-! ### 1. Explicit Constants for the Large-`p` Lyapunov Drift (Lemma 9) -/

section Constants

/-- Contraction coefficient $\beta_p = 1 - m p \eta / 4$ (Lemma 9, `main.tex` line 510). -/
def gdLargePBeta (m p η : ℝ) : ℝ := 1 - m * p * η / 4

/-- Definitional unfolding for `gdLargePBeta`. -/
theorem gdLargePBeta_def (m p η : ℝ) : gdLargePBeta m p η = 1 - m * p * η / 4 := by rfl

/-- Positivity of `gdLargePBeta m p η` when $0 < m$, $1 \le p < 2$, and $0 < \eta < 1 / m$. -/
theorem gdLargePBeta_pos {m p η : ℝ} (hm : 0 < m) (hp1 : 1 ≤ p) (hp2 : p < 2) (hη0 : 0 < η)
    (hη : η < 1 / m) : 0 < gdLargePBeta m p η := by
  have hmpη := mul_lt_mul'' (mul_lt_mul_of_pos_left hp2 hm) hη
    (mul_nonneg hm.le (zero_le_one.trans hp1)) hη0.le
  rw [show (m * 2) * (1 / m) = 2 by field_simp [hm.ne']] at hmpη; rw [gdLargePBeta_def]; linarith

/-- Strict upper bound $\beta_p < 1$ when $0 < m$, $1 \le p$, and $0 < \eta$. -/
theorem gdLargePBeta_lt_one {m p η : ℝ} (hm : 0 < m) (hp1 : 1 ≤ p) (hη0 : 0 < η) :
    gdLargePBeta m p η < 1 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  rw [gdLargePBeta_def]; linarith [show 0 < m * p * η / 4 by positivity]

/-- Auxiliary Young-inequality constant $\mathsf{B}_1 = \frac{(\sigma^\alpha / \eta) \mathsf{C} p}
{\alpha - 1} (4 / (m p))^{(p - 1) / p}$ (`main.tex` line 1348, corrected exponent). -/
def gdLargePB1 (d : ℕ) (α σ η m p : ℝ) : ℝ :=
  ((σ ^ α / η) * fracLapConst d α * p / (α - 1)) * (4 / (m * p)) ^ ((p - 1) / p)

/-- Definitional unfolding for `gdLargePB1`. -/
theorem gdLargePB1_def (d : ℕ) (α σ η m p : ℝ) : gdLargePB1 d α σ η m p =
    ((σ ^ α / η) * fracLapConst d α * p / (α - 1)) * (4 / (m * p)) ^ ((p - 1) / p) := by rfl

/-- Constant $\mathsf{C}_1$ bounding the fractional-Laplacian remainder (`main.tex` line 1361). -/
def gdLargePC1 (d : ℕ) (α σ η m K p : ℝ) : ℝ :=
  η * (gdLargePB1 d α σ η m p ^ p / p) + fracLapConst d α * σ ^ α *
      (p * (Real.sqrt d + 2) / (2 - α) + p * (2 * η * K) ^ ((p - 1) / 2) / (α - 1) + 1 / (α - p)) +
    (fracLapConst d α * p / (α - 1)) * ((2 : ℝ) ^ (p - 1) * α * σ ^ (α + p - 1) / (α + p - 1)) *
      (Real.Gamma (1 - (p - 1) / α) * Real.Gamma (((d : ℝ) + p - 1) / 2) /
        (Real.Gamma (1 - (p - 1) / 2) * Real.Gamma ((d : ℝ) / 2)))

/-- Definitional unfolding for `gdLargePC1`. -/
theorem gdLargePC1_def (d : ℕ) (α σ η m K p : ℝ) : gdLargePC1 d α σ η m K p =
    η * (gdLargePB1 d α σ η m p ^ p / p) + fracLapConst d α * σ ^ α *
      (p * (Real.sqrt d + 2) / (2 - α) + p * (2 * η * K) ^ ((p - 1) / 2) / (α - 1) + 1 / (α - p)) +
    (fracLapConst d α * p / (α - 1)) * ((2 : ℝ) ^ (p - 1) * α * σ ^ (α + p - 1) / (α + p - 1)) *
      (Real.Gamma (1 - (p - 1) / α) * Real.Gamma (((d : ℝ) + p - 1) / 2) /
        (Real.Gamma (1 - (p - 1) / 2) * Real.Gamma ((d : ℝ) / 2))) := by rfl

/-- Additive Foster–Lyapunov drift constant $H_p$ (`main.tex` lines 1367–1368). -/
def gdLargePDriftConst (d : ℕ) (α σ η m K p : ℝ) : ℝ :=
  η * (p * (m / 2 + K) + m * (2 * K) ^ (p / 2)) + gdLargePC1 d α σ η m K p

/-- Definitional unfolding for `gdLargePDriftConst`. -/
theorem gdLargePDriftConst_def (d : ℕ) (α σ η m K p : ℝ) : gdLargePDriftConst d α σ η m K p =
    η * (p * (m / 2 + K) + m * (2 * K) ^ (p / 2)) + gdLargePC1 d α σ η m K p := by rfl

/-- Strict positivity of `gdLargePC1` under the hypotheses of Lemma 9. -/
theorem gdLargePC1_pos {d : ℕ} (hd : 1 ≤ d) {α σ η m K p : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hp1 : 1 ≤ p) (hpα : p < α) (hm : 0 < m) (hK : 0 ≤ K) (hη : 0 < η) (hσ : 0 < σ) :
    0 < gdLargePC1 d α σ η m K p := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hα0 : 0 < α := zero_lt_one.trans hα1; have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have := fracLapConst_pos hd hα0 hα2; have : 0 < gdLargePB1 d α σ η m p := by
    rw [gdLargePB1_def]; positivity
  have : 0 < α - 1 := sub_pos.mpr hα1; have : 0 < 2 - α := sub_pos.mpr hα2
  have : 0 < α - p := sub_pos.mpr hpα; have : 0 < α + p - 1 := by linarith
  have : 0 ≤ (2 * η * K) ^ ((p - 1) / 2) := Real.rpow_nonneg (by positivity) _
  have : 0 < Real.Gamma (1 - (p - 1) / α) :=
    Real.Gamma_pos_of_pos (by rw [sub_pos, div_lt_one hα0]; linarith)
  have : 0 < Real.Gamma (((d : ℝ) + p - 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have : 0 < Real.Gamma (1 - (p - 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (half_pos hd_pos)
  rw [gdLargePC1_def]; positivity

/-- Strict positivity of `gdLargePDriftConst` under the hypotheses of Lemma 9. -/
theorem gdLargePDriftConst_pos {d : ℕ} (hd : 1 ≤ d) {α σ η m K p : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hp1 : 1 ≤ p) (hpα : p < α) (hm : 0 < m) (hK : 0 ≤ K) (hη : 0 < η) (hσ : 0 < σ) :
    0 < gdLargePDriftConst d α σ η m K p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have := gdLargePC1_pos hd hα1 hα2 hp1 hpα hm hK hη hσ
  have : 0 ≤ (2 * K) ^ (p / 2) := Real.rpow_nonneg (by positivity) _
  rw [gdLargePDriftConst_def]; positivity

/-- Nonnegativity of `gdLargePDriftConst` under the hypotheses of Lemma 9. -/
theorem gdLargePDriftConst_nonneg {d : ℕ} (hd : 1 ≤ d) {α σ η m K p : ℝ} (hα1 : 1 < α)
    (hα2 : α < 2) (hp1 : 1 ≤ p) (hpα : p < α) (hm : 0 < m) (hK : 0 ≤ K) (hη : 0 < η) (hσ : 0 < σ) :
    0 ≤ gdLargePDriftConst d α σ η m K p :=
  (gdLargePDriftConst_pos hd hα1 hα2 hp1 hpα hm hK hη hσ).le

end Constants

/-! ### 2. Core Drift Lemma for Stationary Minibatch Kernels (`main.tex` lines 1225–1370) -/

section CoreDrift

private lemma sq_rpow_half_eq {x : ℝ} (hx : 0 ≤ x) (q : ℝ) : (x ^ 2) ^ (q / 2) = x ^ q := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx, show (2 : ℕ) * (q / 2) = q by push_cast; ring]

private lemma minibatch_neg_grad_bounds {X : Type*} [PseudoMetricSpace X] {n d : ℕ}
    {K₁ K₂ B m K : ℝ} {f : EuclideanSpace ℝ (Fin d) → X → ℝ} (hf1 : IsPseudoLipschitzGrad f K₁ K₂)
    (hf2 : IsDissipativeLoss f B m K) {X_n : Fin n → X} {Ω : Finset (Fin n)} (hΩ : Ω.Nonempty)
    {θstar : EuclideanSpace ℝ (Fin d)} (hstat : minibatchGrad f θstar X_n Ω = 0)
    (θ : EuclideanSpace ℝ (Fin d)) :
    let b := -minibatchGrad f θ X_n Ω
    ⟪θ - θstar, b⟫ ≤ -m * ‖θ - θstar‖ ^ 2 + K ∧ ‖b‖ ^ 2 ≤ K₁ ^ 2 * ‖θ - θstar‖ ^ 2 := by
  intro b; have hcard : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr hΩ.card_pos
  have hb_diff : b = -(Ω.card : ℝ)⁻¹ •
      ∑ i ∈ Ω, (gradient (fun w ↦ f w (X_n i)) θ - gradient (fun w ↦ f w (X_n i)) θstar) := by
    dsimp only [b]; rw [show minibatchGrad f θ X_n Ω =
      minibatchGrad f θ X_n Ω - minibatchGrad f θstar X_n Ω by rw [hstat, sub_zero],
      minibatchGrad_def, minibatchGrad_def, ← smul_sub, ← Finset.sum_sub_distrib, neg_smul]
  refine ⟨?_, ?_⟩
  · have hsum : (Ω.card : ℝ) * (m * ‖θ - θstar‖ ^ 2 - K) ≤ ∑ i ∈ Ω,
        ⟪θ - θstar, gradient (fun w ↦ f w (X_n i)) θ - gradient (fun w ↦ f w (X_n i)) θstar⟫ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i _ ↦ by rw [real_inner_comm]; exact hf2.dissipative θ θstar _
    have hinner : ⟪θ - θstar, b⟫ = -(Ω.card : ℝ)⁻¹ * ∑ i ∈ Ω,
        ⟪θ - θstar, gradient (fun w ↦ f w (X_n i)) θ - gradient (fun w ↦ f w (X_n i)) θstar⟫ := by
      rw [hb_diff, real_inner_smul_right, inner_sum]
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)
    rw [inv_mul_cancel_left₀ hcard.ne'] at hmul; linarith
  · have hle1 : ‖∑ i ∈ Ω, (gradient (fun w ↦ f w (X_n i)) θ -
        gradient (fun w ↦ f w (X_n i)) θstar)‖ ≤ ∑ _ ∈ Ω, (K₁ * ‖θ - θstar‖) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        simpa [dist_self] using hf1.norm_gradient_sub_le θ θstar (X_n i) (X_n i))
    have hnorm_le : ‖b‖ ≤ K₁ * ‖θ - θstar‖ := by
      rw [hb_diff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hcard)]
      exact (mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hcard.le)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard.ne'])
    exact (pow_le_pow_left₀ (norm_nonneg b) hnorm_le 2).trans_eq (mul_pow K₁ ‖θ - θstar‖ 2)

private lemma norm_drift_step_sq_le {d : ℕ} {K₁ m K r : ℝ} (hK₁ : 0 < K₁) (hr0 : 0 ≤ r)
    (hr : r ≤ m / K₁ ^ 2) {θ θstar b : EuclideanSpace ℝ (Fin d)}
    (hb_in : ⟪θ - θstar, b⟫ ≤ -m * ‖θ - θstar‖ ^ 2 + K)
    (hb_sq : ‖b‖ ^ 2 ≤ K₁ ^ 2 * ‖θ - θstar‖ ^ 2) :
    ‖θ + r • b - θstar‖ ^ 2 ≤ (1 - r * m) * ‖θ - θstar‖ ^ 2 + 2 * r * K := by
  have hrK : r * K₁ ^ 2 ≤ m := by
    have h1 := mul_le_mul_of_nonneg_right hr (sq_nonneg K₁)
    rwa [div_mul_cancel₀ _ (sq_pos_of_pos hK₁).ne'] at h1
  have hexp : ‖θ + r • b - θstar‖ ^ 2 =
      ‖θ - θstar‖ ^ 2 + 2 * r * ⟪θ - θstar, b⟫ + r ^ 2 * ‖b‖ ^ 2 := by
    rw [show θ + r • b - θstar = (θ - θstar) + r • b by abel, norm_add_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have h3 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hr0 (by linarith : r * K₁ ^ 2 - m ≤ 0))
    (sq_nonneg ‖θ - θstar‖)
  nlinarith [mul_le_mul_of_nonneg_left hb_in (by positivity : 0 ≤ 2 * r),
    mul_le_mul_of_nonneg_left hb_sq (sq_nonneg r)]

private lemma lyapunovV_deterministic_drift_le {d : ℕ} {p K₁ m K η : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    (hK₁ : 0 < K₁) (hm : 0 < m) (hK : 0 ≤ K) (hη0 : 0 < η) (hη_k1 : η ≤ m / K₁ ^ 2)
    (hη_m : η ≤ 1 / m) {θ θstar b : EuclideanSpace ℝ (Fin d)}
    (hb_in : ⟪θ - θstar, b⟫ ≤ -m * ‖θ - θstar‖ ^ 2 + K)
    (hb_sq : ‖b‖ ^ 2 ≤ K₁ ^ 2 * ‖θ - θstar‖ ^ 2) :
    lyapunovV θstar p (θ + η • b) ≤ (1 - m * p * η / 2) * lyapunovV θstar p θ +
      η * (p * (m / 2 + K) + m * (2 * K) ^ (p / 2)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  set q : ℝ := p / 2
  have hq0 : 0 < q := half_pos hp0
  have hq1 : q < 1 := by dsimp only [q]; linarith
  set t : ℝ := ‖θ - θstar‖ ^ 2
  have ht0 : 0 ≤ t := sq_nonneg _
  have hηm : η * m ≤ 1 := (le_div_iff₀ hm).mp hη_m
  set u : ℝ := 1 + (1 - η * m) * t
  set v : ℝ := 1 + t
  have hu1 : 1 ≤ u := by dsimp only [u]; nlinarith [sub_nonneg.mpr hηm]
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  have hv1 : 1 ≤ v := by dsimp only [v]; linarith
  have hv_pos : 0 < v := zero_lt_one.trans_le hv1
  have hsq_le : 1 + ‖θ + η • b - θstar‖ ^ 2 ≤ u + 2 * η * K := by
    dsimp only [u, t]
    linarith [norm_drift_step_sq_le hK₁ hη0.le hη_k1 hb_in hb_sq]
  have hVp_le : lyapunovV θstar p (θ + η • b) ≤ (u + 2 * η * K) ^ q := by
    rw [lyapunovV_def]
    exact Real.rpow_le_rpow (by positivity) hsq_le hq0.le
  have hrpow_cont : ∀ a c : ℝ, 0 < a → a ≤ c →
      ContinuousOn (fun x : ℝ ↦ x ^ q) (Icc a c) := fun a c ha _ ↦
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (lt_of_lt_of_le ha hx.1).ne'
  have hrpow_deriv : ∀ a c : ℝ, 0 < a → ∀ x ∈ Ioo a c,
      HasDerivAt (fun y : ℝ ↦ y ^ q) (q * x ^ (q - 1)) x := fun a _ ha x hx ↦
    Real.hasDerivAt_rpow_const (Or.inl (ha.trans hx.1).ne')
  have hstep1 : (u + 2 * η * K) ^ q ≤ u ^ q + η * p * K := by
    rcases eq_or_lt_of_le (by positivity : 0 ≤ 2 * η * K) with hΔ0 | hΔ_pos
    · rw [← hΔ0, add_zero]; linarith [show 0 ≤ η * p * K by positivity]
    · have hu_lt : u < u + 2 * η * K := by linarith
      obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ q)
        (fun x : ℝ ↦ q * x ^ (q - 1)) hu_lt (hrpow_cont u (u + 2 * η * K) hu_pos hu_lt.le)
        (hrpow_deriv u (u + 2 * η * K) hu_pos)
      have hc1 : 1 ≤ c := hu1.trans hc.1.le
      have hc_le1 : c ^ (q - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hc1 (by linarith : q - 1 ≤ 0)
      have hslope : ((u + 2 * η * K) ^ q - u ^ q) / (2 * η * K) ≤ q := by
        rw [show u + 2 * η * K - u = 2 * η * K by ring] at hc_eq
        rw [← hc_eq]; exact mul_le_of_le_one_right hq0.le hc_le1
      have hmul := (div_le_iff₀ hΔ_pos).mp hslope
      dsimp only [q] at hmul; linarith
  have hstep2 : u ^ q ≤ (1 - m * p * η / 2) * v ^ q + η * p * (m / 2) := by
    rcases eq_or_lt_of_le ht0 with ht0' | ht_pos
    · have huv1 : u = 1 ∧ v = 1 := by dsimp only [u, v]; rw [← ht0']; norm_num
      rw [huv1.1, huv1.2, Real.one_rpow]; ring_nf; exact le_rfl
    · have huv : u < v := by
        dsimp only [u, v]; nlinarith [mul_pos hη0 hm]
      obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ q)
        (fun x : ℝ ↦ q * x ^ (q - 1)) huv (hrpow_cont u v hu_pos huv.le)
        (hrpow_deriv u v hu_pos)
      have hc_pos : 0 < c := hu_pos.trans hc.1
      have hcv : v ^ (q - 1) ≤ c ^ (q - 1) :=
        Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith : q - 1 ≤ 0)
      have hvu_pos : 0 < v - u := sub_pos.mpr huv
      have hslope : q * v ^ (q - 1) ≤ (v ^ q - u ^ q) / (v - u) := by
        rw [← hc_eq]; exact mul_le_mul_of_nonneg_left hcv hq0.le
      have hmul := (le_div_iff₀ hvu_pos).mp hslope
      have hvu_eq : v - u = η * m * (v - 1) := by dsimp only [u, v]; ring
      have hv_pow : v ^ (q - 1) * v = v ^ q := by
        nth_rw 2 [← Real.rpow_one v]
        rw [← Real.rpow_add hv_pos, show q - 1 + 1 = q by ring]
      have hv_le1 : v ^ (q - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hv1 (by linarith : q - 1 ≤ 0)
      have hqm_nn : 0 ≤ q * η * m := by positivity
      have hexp : q * v ^ (q - 1) * (v - u) =
          q * η * m * v ^ q - q * η * m * v ^ (q - 1) := by
        rw [hvu_eq]; linear_combination (q * η * m) * hv_pow
      rw [hexp] at hmul
      have h1 : u ^ q ≤ (1 - q * η * m) * v ^ q + q * η * m * v ^ (q - 1) := by linarith
      have h2 := mul_le_mul_of_nonneg_left hv_le1 hqm_nn
      dsimp only [q] at h1 h2; linarith
  have hK_nn : 0 ≤ η * m * (2 * K) ^ (p / 2) :=
    mul_nonneg (mul_nonneg hη0.le hm.le) (Real.rpow_nonneg (by positivity) _)
  rw [show lyapunovV θstar p θ = v ^ q by rw [lyapunovV_def]]
  linarith

private lemma young_rpow_norm_lyapunovV_le {d : ℕ} (hd : 1 ≤ d) {α σ η m p : ℝ} (hα1 : 1 < α)
    (hα2 : α < 2) (hp1 : 1 ≤ p) (hm : 0 < m) (hη : 0 < η) (hσ : 0 < σ)
    (θ θstar : EuclideanSpace ℝ (Fin d)) :
    (fracLapConst d α * p / (α - 1)) * σ ^ α * ‖θ - θstar‖ ^ (p - 1) ≤
      η * (m * (p - 1) / 4) * lyapunovV θstar p θ + η * (gdLargePB1 d α σ η m p ^ p / p) := by
  rcases hp1.eq_or_lt with rfl | hp_gt1
  · simp only [gdLargePB1_def, sub_self, Real.rpow_zero, mul_one, Real.rpow_one, div_one]
    exact le_of_eq (by field_simp [hη.ne', (sub_pos.mpr hα1).ne']; ring)
  · have hp0 : 0 < p := zero_lt_one.trans hp_gt1; have hp_sub : 0 < p - 1 := sub_pos.mpr hp_gt1
    have hα_sub : 0 < α - 1 := sub_pos.mpr hα1
    have hC : 0 < fracLapConst d α := fracLapConst_pos hd (zero_lt_one.trans hα1) hα2
    set q : ℝ := p / (p - 1); set a : ℝ := gdLargePB1 d α σ η m p
    set b : ℝ := (m * p / 4) ^ ((p - 1) / p) * ‖θ - θstar‖ ^ (p - 1)
    have hpq : p.HolderConjugate q :=
      ⟨by dsimp only [q]; field_simp [hp0.ne', hp_sub.ne']; ring, hp0, div_pos hp0 hp_sub⟩
    have ha_nn : 0 ≤ a := by dsimp only [a]; rw [gdLargePB1_def]; positivity
    have hb_nn : 0 ≤ b :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (norm_nonneg _) _)
    have hab_eq : (fracLapConst d α * p / (α - 1)) * σ ^ α * ‖θ - θstar‖ ^ (p - 1) =
        η * (a * b) := by
      have hcancel : (4 / (m * p)) ^ ((p - 1) / p) * (m * p / 4) ^ ((p - 1) / p) = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          show (4 / (m * p)) * (m * p / 4) = 1 by field_simp [hm.ne', hp0.ne'], Real.one_rpow]
      dsimp only [a, b]; rw [gdLargePB1_def]
      calc (fracLapConst d α * p / (α - 1)) * σ ^ α * ‖θ - θstar‖ ^ (p - 1)
          = η * (((σ ^ α / η) * fracLapConst d α * p / (α - 1)) * 1 * ‖θ - θstar‖ ^ (p - 1)) := by
            field_simp [hη.ne', hα_sub.ne']
        _ = η * (((σ ^ α / η) * fracLapConst d α * p / (α - 1)) *
              ((4 / (m * p)) ^ ((p - 1) / p) * (m * p / 4) ^ ((p - 1) / p)) *
              ‖θ - θstar‖ ^ (p - 1)) := by rw [hcancel]
        _ = _ := by ring
    have hbq_eq : b ^ q / q = (m * (p - 1) / 4) * ‖θ - θstar‖ ^ p := by
      dsimp only [b]
      rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (norm_nonneg _),
        show ((p - 1) / p) * q = 1 by dsimp only [q]; field_simp [hp0.ne', hp_sub.ne'],
        show (p - 1) * q = p by dsimp only [q]; field_simp [hp_sub.ne'], Real.rpow_one]
      dsimp only [q]; field_simp [hp0.ne', hp_sub.ne']
    have hnorm_le_Vp : ‖θ - θstar‖ ^ p ≤ lyapunovV θstar p θ := by
      rw [← sq_rpow_half_eq (norm_nonneg _) p, lyapunovV_def]
      exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)
    have hyoung := Real.young_inequality_of_nonneg ha_nn hb_nn hpq; rw [hbq_eq] at hyoung
    have hle := hyoung.trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hnorm_le_Vp (by positivity)) _)
    rw [hab_eq]; nlinarith [mul_le_mul_of_nonneg_left hle hη.le]

private lemma lyapunovV_noise_generator_le {d : ℕ} (hd : 1 ≤ d) {α p σ K₁ m K η : ℝ} (hα1 : 1 < α)
    (hα2 : α < 2) (hp1 : 1 ≤ p) (hpα : p < α) (hK₁ : 0 < K₁) (hm : 0 < m) (hK : 0 ≤ K)
    (hσ : 0 < σ) (hη0 : 0 < η) (hη_k1 : η ≤ m / K₁ ^ 2) {θ θstar b : EuclideanSpace ℝ (Fin d)}
    (hb_in : ⟪θ - θstar, b⟫ ≤ -m * ‖θ - θstar‖ ^ 2 + K)
    (hb_sq : ‖b‖ ^ 2 ≤ K₁ ^ 2 * ‖θ - θstar‖ ^ 2) :
    (∫ ξ, lyapunovV θstar p (θ + η • b + ξ) ∂(scaledNoiseLaw d α σ)) -
        lyapunovV θstar p (θ + η • b) ≤
      η * (m * (p - 1) / 4) * lyapunovV θstar p θ + gdLargePC1 d α σ η m K p := by
  have hα0 : 0 < α := zero_lt_one.trans hα1; have hp_sub_nn : 0 ≤ p - 1 := sub_nonneg.mpr hp1
  have hp_div_nn : 0 ≤ (p - 1) / α := div_nonneg hp_sub_nn hα0.le
  have hp_sub_α : p - 1 < α := by linarith
  have hC_pos : 0 < fracLapConst d α := fracLapConst_pos hd hα0 hα2
  set z : EuclideanSpace ℝ (Fin d) := θ + η • b
  have hz_sq : ‖z - θstar‖ ^ 2 ≤ ‖θ - θstar‖ ^ 2 + 2 * η * K := by
    have hle := norm_drift_step_sq_le hK₁ hη0.le hη_k1 hb_in hb_sq
    have hnm : 0 ≤ η * m * ‖θ - θstar‖ ^ 2 := by positivity
    dsimp only [z]; linarith
  have hz_norm : ‖z - θstar‖ ^ (p - 1) ≤ ‖θ - θstar‖ ^ (p - 1) + (2 * η * K) ^ ((p - 1) / 2) :=
    (sq_rpow_half_eq (norm_nonneg _) _).symm.trans_le
      ((Real.rpow_le_rpow (sq_nonneg _) hz_sq (by positivity)).trans
        ((Real.rpow_add_le_add_rpow (sq_nonneg _) (by positivity)
          (by positivity) (by linarith)).trans_eq (by rw [sq_rpow_half_eq (norm_nonneg _)])))
  set c_base : ℝ := fracLapConst d α * (p * (Real.sqrt d + 2) / (2 - α) +
    p / (α - 1) * (‖θ - θstar‖ ^ (p - 1) + (2 * η * K) ^ ((p - 1) / 2)) + 1 / (α - p))
  set c_w : ℝ := fracLapConst d α * p / (α - 1)
  set M_w : ℝ := (2 : ℝ) ^ (p - 1) * Real.Gamma (1 - (p - 1) / α) *
    Real.Gamma (((d : ℝ) + (p - 1)) / 2) /
    (Real.Gamma (1 - (p - 1) / 2) * Real.Gamma ((d : ℝ) / 2))
  have hc_base_nn : 0 ≤ c_base := by
    dsimp only [c_base]; have := sub_pos.mpr hα2; have := sub_pos.mpr hα1; have := sub_pos.mpr hpα
    have := Real.rpow_nonneg (by positivity : 0 ≤ 2 * η * K) ((p - 1) / 2); positivity
  have hc_w_nn : 0 ≤ c_w := by dsimp only [c_w]; have := sub_pos.mpr hα1; positivity
  let absGen : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun w ↦ |fracLaplacianGenerator α (lyapunovV θstar p) (z + w)|
  have hpt_w : ∀ w, absGen w ≤ c_base + c_w * ‖w‖ ^ (p - 1) := fun w ↦ by
    have htri : ‖z + w - θstar‖ ≤ ‖z - θstar‖ + ‖w‖ :=
      (congrArg norm (by abel : z + w - θstar = (z - θstar) + w)).trans_le (norm_add_le _ _)
    have hzw := (Real.rpow_le_rpow (norm_nonneg _) htri hp_sub_nn).trans
      ((Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hp_sub_nn
        (by linarith)).trans (add_le_add_left hz_norm _))
    have : 0 < α - 1 := sub_pos.mpr hα1
    exact (lem_fraclap hd hα1 hα2 hp1 hpα θstar (z + w)).trans
      ((mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_right
        (mul_le_mul_of_nonneg_left hzw (by positivity)) _) _) hC_pos.le).trans_eq
        (by dsimp only [c_base, c_w]; ring))
  have hslice_r : ∀ r ∈ Ioc (0 : ℝ) (σ ^ α),
      (∫ w, absGen w ∂(isotropicStableLaw d α r)) ≤ c_base + (c_w * M_w) * r ^ ((p - 1) / α) :=
    fun r hr ↦ by
      have hw_int := integrable_rpow_norm_isotropicStableLaw hd hα0 hα2 hr.1 hp_sub_nn hp_sub_α
      have hmono_w : (∫ w, absGen w ∂(isotropicStableLaw d α r)) ≤
          ∫ w, (c_base + c_w * ‖w‖ ^ (p - 1)) ∂(isotropicStableLaw d α r) := by
        by_cases hint : Integrable absGen (isotropicStableLaw d α r)
        · exact integral_mono hint ((integrable_const c_base).add (hw_int.const_mul _)) hpt_w
        · rw [integral_undef hint]
          exact integral_nonneg fun w ↦ by positivity [Real.rpow_nonneg (norm_nonneg w) (p - 1)]
      refine hmono_w.trans_eq ?_
      rw [integral_add (integrable_const c_base) (hw_int.const_mul c_w), integral_const,
        probReal_univ, one_smul, integral_const_mul,
        integral_rpow_norm_isotropicStableLaw hd hα0 hα2 hr.1 hp_sub_nn hp_sub_α]
      dsimp only [M_w]; ring
  set T : ℝ := σ ^ α; have hT_pos : 0 < T := Real.rpow_pos_of_pos hσ α
  have hr_ii : IntervalIntegrable (fun r : ℝ ↦ (c_w * M_w) * r ^ ((p - 1) / α)) volume 0 T :=
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hp_div_nn)).intervalIntegrable
      0 T
  have houter_le : (∫ r in Ioc (0 : ℝ) T, ∫ w, absGen w ∂(isotropicStableLaw d α r)) ≤
      T * c_base + (c_w * M_w) * (α * σ ^ (α + p - 1) / (α + p - 1)) := by
    refine (setIntegral_mono_on
      (integrableOn_integral_abs_fracLaplacianGenerator_lyapunovV hd hα1 hα2 hp1 hpα θstar z)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).mp
        (intervalIntegrable_const.add hr_ii)) measurableSet_Ioc hslice_r).trans_eq ?_
    rw [← intervalIntegral.integral_of_le hT_pos.le,
      intervalIntegral.integral_add intervalIntegrable_const hr_ii,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < (p - 1) / α)),
      Real.zero_rpow (by linarith : (p - 1) / α + 1 ≠ 0)]
    simp only [sub_zero, smul_eq_mul]; congr 2; dsimp only [T]
    rw [← Real.rpow_mul hσ.le,
      show α * ((p - 1) / α + 1) = α + p - 1 by field_simp [hα0.ne']; ring]
    field_simp [hα0.ne', (by linarith : α + p - 1 ≠ 0)]; ring
  have hdynkin := (le_abs_self _).trans
    (abs_integral_scaledNoiseLaw_lyapunovV_sub_le hd hα1 hα2 hσ hp1 hpα θstar z)
  have hyoung := young_rpow_norm_lyapunovV_le hd hα1 hα2 hp1 hm hη0 hσ θ θstar
  have hrearr : T * c_base + (c_w * M_w) * (α * σ ^ (α + p - 1) / (α + p - 1)) =
      (fracLapConst d α * p / (α - 1)) * σ ^ α * ‖θ - θstar‖ ^ (p - 1) +
        (gdLargePC1 d α σ η m K p - η * (gdLargePB1 d α σ η m p ^ p / p)) := by
    dsimp only [T, c_base, c_w, M_w]
    rw [gdLargePC1_def, show (d : ℝ) + (p - 1) = (d : ℝ) + p - 1 by ring]; ring
  dsimp only [absGen] at houter_le; linarith

/-- Core large-$p$ Foster–Lyapunov drift bound (`main.tex` lines 1225–1370) for any nonempty
minibatch $\Omega$ with $\nabla F_\Omega(\vartheta_\star, X_n) = 0$. -/
theorem minibatch_stepKernel_lyapunovV_drift_large_p {X : Type*} [PseudoMetricSpace X] {n d : ℕ}
    (hd : 1 ≤ d) {α p σ K₁ K₂ B m K η : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hp1 : 1 ≤ p)
    (hpα : p < α) (hσ : 0 < σ) {f : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hf1 : IsPseudoLipschitzGrad f K₁ K₂) (hf2 : IsDissipativeLoss f B m K) (hη0 : 0 < η)
    (hη : η < min (m / K₁ ^ 2) (1 / m)) {X_n : Fin n → X} {Ω : Finset (Fin n)}
    (hΩ : Ω.Nonempty) {θstar : EuclideanSpace ℝ (Fin d)} (hstat : minibatchGrad f θstar X_n Ω = 0)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (lyapunovV θstar p)
        (stepKernel (minibatchDrift f X_n Ω η)
          (measurable_minibatchDrift f hf1.differentiable X_n Ω η) (scaledNoiseLaw d α σ) θ) ∧
      ∫ y, lyapunovV θstar p y ∂
          (stepKernel (minibatchDrift f X_n Ω η)
            (measurable_minibatchDrift f hf1.differentiable X_n Ω η) (scaledNoiseLaw d α σ) θ) ≤
        gdLargePBeta m p η * lyapunovV θstar p θ + gdLargePDriftConst d α σ η m K p := by
  have hα0 : 0 < α := zero_lt_one.trans hα1; have hp0 : 0 ≤ p := zero_le_one.trans hp1
  have hp2 : p < 2 := hpα.trans hα2; have hη_k1 : η ≤ m / K₁ ^ 2 := (lt_min_iff.mp hη).1.le
  have hη_m : η ≤ 1 / m := (lt_min_iff.mp hη).2.le
  refine ⟨(integrable_stepKernel_iff (measurable_lyapunovV θstar p).aestronglyMeasurable).mpr
    (integrable_lyapunovV_add_scaledNoiseLaw hd hα0 hα2.le hp0 hpα θstar _), ?_⟩
  rw [integral_stepKernel (measurable_lyapunovV θstar p).aestronglyMeasurable]
  set b : EuclideanSpace ℝ (Fin d) := -minibatchGrad f θ X_n Ω
  rw [show minibatchDrift f X_n Ω η θ = θ + η • b by
    rw [minibatchDrift_def, smul_neg, sub_eq_add_neg]]
  obtain ⟨hb_in, hb_sq⟩ := minibatch_neg_grad_bounds hf1 hf2 hΩ hstat θ
  have hpartA := lyapunovV_deterministic_drift_le hp1 hp2 hf1.k1_pos hf2.m_pos hf2.k_nonneg
    hη0 hη_k1 hη_m hb_in hb_sq
  have hpartB := lyapunovV_noise_generator_le hd hα1 hα2 hp1 hpα hf1.k1_pos hf2.m_pos
    hf2.k_nonneg hσ hη0 hη_k1 hb_in hb_sq
  have hbeta_diff : (1 - m * p * η / 2 + η * (m * (p - 1) / 4)) * lyapunovV θstar p θ ≤
      gdLargePBeta m p η * lyapunovV θstar p θ :=
    mul_le_mul_of_nonneg_right (by rw [gdLargePBeta_def]; nlinarith [hf2.m_pos])
      (lyapunovV_nonneg θstar p θ)
  rw [gdLargePDriftConst_def]; linarith

end CoreDrift

/-! ### 3. Paper Lemmas (Lemma 9, Lemma 19) and Dimension Scaling of $H_{1 + p}$ -/

section PaperLemmas

/-- Stationary-point version of **Lemma 9** (for Subsection 4.1 without
`HasUniversalStablePoint`): if $\nabla F(\vartheta_\star, X_n) = 0$, then
$(P V_p)(\theta) \le \beta_p V_p(\theta) + H_p$. -/
theorem lem_erg_new_p2_stationary {X : Type*} [PseudoMetricSpace X] {n d : ℕ} (hd : 1 ≤ d)
    (hn : 1 ≤ n) {α p σ K₁ K₂ B m K η : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hp1 : 1 ≤ p)
    (hpα : p < α) (hσ : 0 < σ) (hη0 : 0 < η) (hη : η < min (m / (2 * K₁ ^ 2)) (min (1 / m) 1))
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} (hf1 : IsPseudoLipschitzGrad f K₁ K₂)
    (hf2 : IsDissipativeLoss f B m K) (X_n : Fin n → X) {θstar : EuclideanSpace ℝ (Fin d)}
    (hstat : ermGrad f θstar X_n = 0) (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (lyapunovV θstar p) (gdKernel f hf1.differentiable X_n η σ α θ) ∧
      ∫ y, lyapunovV θstar p y ∂(gdKernel f hf1.differentiable X_n η σ α θ) ≤
        gdLargePBeta m p η * lyapunovV θstar p θ + gdLargePDriftConst d α σ η m K p := by
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hstat_univ : minibatchGrad f θstar X_n Finset.univ = 0 := by rwa [minibatchGrad_univ]
  have hη_k1 : η < m / K₁ ^ 2 := (lt_min_iff.mp hη).1.trans_le
    (div_le_div_of_nonneg_left hf2.m_pos.le (sq_pos_of_pos hf1.k1_pos)
      (by nlinarith [sq_pos_of_pos hf1.k1_pos]))
  have hη_small : η < min (m / K₁ ^ 2) (1 / m) :=
    lt_min hη_k1 (lt_min_iff.mp (lt_min_iff.mp hη).2).1
  rw [show gdKernel f hf1.differentiable X_n η σ α θ =
      stepKernel (minibatchDrift f X_n Finset.univ η)
        (measurable_minibatchDrift f hf1.differentiable X_n Finset.univ η)
        (scaledNoiseLaw d α σ) θ by rw [gdKernel_apply, stepKernel_apply, minibatchDrift_univ]]
  exact minibatch_stepKernel_lyapunovV_drift_large_p hd hα1 hα2 hp1 hpα hσ hf1 hf2
    hη0 hη_small huniv_ne hstat_univ θ

/-- **Lemma 9** (`main.tex` lines 500–512 of `arXiv:2403.02051v1`): under
`IsPseudoLipschitzGrad`, `IsDissipativeLoss`, and `HasUniversalStablePoint`, both noisy GD
kernels $P$ (on $X_n$) and $\hat{P}$ (on $\hat{X}_n$) satisfy
$(P V_p)(\theta) \le \beta_p V_p(\theta) + H_p$ for all $p \in [1, \alpha)$. -/
theorem lem_erg_new_p2 {X : Type*} [PseudoMetricSpace X] {n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {α p σ K₁ K₂ B m K η : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hp1 : 1 ≤ p) (hpα : p < α)
    (hσ : 0 < σ) (hη0 : 0 < η) (hη : η < min (m / (2 * K₁ ^ 2)) (min (1 / m) 1))
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} (hf1 : IsPseudoLipschitzGrad f K₁ K₂)
    (hf2 : IsDissipativeLoss f B m K) {θstar : EuclideanSpace ℝ (Fin d)}
    (hstar : HasUniversalStablePoint f θstar) (X_n Xhat_n : Fin n → X)
    (θ : EuclideanSpace ℝ (Fin d)) :
    (Integrable (lyapunovV θstar p) (gdKernel f hf1.differentiable X_n η σ α θ) ∧
      ∫ y, lyapunovV θstar p y ∂(gdKernel f hf1.differentiable X_n η σ α θ) ≤
        gdLargePBeta m p η * lyapunovV θstar p θ + gdLargePDriftConst d α σ η m K p) ∧
    (Integrable (lyapunovV θstar p) (gdKernel f hf1.differentiable Xhat_n η σ α θ) ∧
      ∫ y, lyapunovV θstar p y ∂(gdKernel f hf1.differentiable Xhat_n η σ α θ) ≤
        gdLargePBeta m p η * lyapunovV θstar p θ + gdLargePDriftConst d α σ η m K p) := by
  rw [hasUniversalStablePoint_iff] at hstar
  have herm : ∀ S : Fin n → X, ermGrad f θstar S = 0 := fun S ↦ by simp [ermGrad_def, hstar]
  exact ⟨lem_erg_new_p2_stationary hd hn hα1 hα2 hp1 hpα hσ hη0 hη hf1 hf2 X_n (herm X_n) θ,
    lem_erg_new_p2_stationary hd hn hα1 hα2 hp1 hpα hσ hη0 hη hf1 hf2 Xhat_n (herm Xhat_n) θ⟩

/-- Definitional unfolding for `sgdKernel` (Eq. (2)). -/
theorem sgdKernel_def {X : Type*} {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (hf : ∀ x : X, Differentiable ℝ (fun θ ↦ f θ x)) (X_n : Fin n → X) (b : ℕ) (η σ α : ℝ) :
    sgdKernel f hf X_n b η σ α =
      if 1 ≤ b ∧ b ≤ n then
        finsetAvgKernel (Finset.powersetCard b Finset.univ) fun Ω ↦
          stepKernel (minibatchDrift f X_n Ω η)
            (measurable_minibatchDrift f hf X_n Ω η) (scaledNoiseLaw d α σ)
      else gdKernel f hf X_n η σ α := by rfl

/-- Single-dataset Foster–Lyapunov drift bound for `sgdKernel` when $1 \le b \le n$ and
`HasUniversalStablePoint f θstar` holds. -/
theorem sgdKernel_lyapunovV_drift_large_p {X : Type*} [PseudoMetricSpace X] {n d b : ℕ}
    (hd : 1 ≤ d) (hb1 : 1 ≤ b) (hbn : b ≤ n) {α p σ K₁ K₂ B m K η : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hp1 : 1 ≤ p) (hpα : p < α) (hσ : 0 < σ)
    (hη0 : 0 < η) (hη : η < min (m / K₁ ^ 2) (1 / m))
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} (hf1 : IsPseudoLipschitzGrad f K₁ K₂)
    (hf2 : IsDissipativeLoss f B m K) {θstar : EuclideanSpace ℝ (Fin d)}
    (hstar : HasUniversalStablePoint f θstar) (X_n : Fin n → X) (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (lyapunovV θstar p) (sgdKernel f hf1.differentiable X_n b η σ α θ) ∧
      ∫ y, lyapunovV θstar p y ∂(sgdKernel f hf1.differentiable X_n b η σ α θ) ≤
        gdLargePBeta m p η * lyapunovV θstar p θ + gdLargePDriftConst d α σ η m K p := by
  rw [sgdKernel_def, ite_eq_left ⟨hb1, hbn⟩]; rw [hasUniversalStablePoint_iff] at hstar
  set s : Finset (Finset (Fin n)) := Finset.powersetCard b Finset.univ
  let κ : Finset (Fin n) → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    fun Ω ↦ stepKernel (minibatchDrift f X_n Ω η)
      (measurable_minibatchDrift f hf1.differentiable X_n Ω η) (scaledNoiseLaw d α σ)
  have hs_ne : s.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hbn)
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs_ne.card_pos
  have hbatch : ∀ Ω ∈ s, Integrable (lyapunovV θstar p) (κ Ω θ) ∧
      ∫ y, lyapunovV θstar p y ∂(κ Ω θ) ≤
        gdLargePBeta m p η * lyapunovV θstar p θ + gdLargePDriftConst d α σ η m K p := fun Ω hΩ ↦ by
    have hΩ_card : Ω.card = b := (Finset.mem_powersetCard.mp hΩ).2
    exact minibatch_stepKernel_lyapunovV_drift_large_p hd hα1 hα2 hp1 hpα hσ hf1 hf2
      hη0 hη (Finset.card_pos.mp (by omega)) (by simp [minibatchGrad_def, hstar]) θ
  refine ⟨(integrable_finsetAvgKernel_iff s hs_ne κ).mpr fun Ω hΩ ↦ (hbatch Ω hΩ).1, ?_⟩
  rw [integral_finsetAvgKernel s κ fun Ω hΩ ↦ (hbatch Ω hΩ).1, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Ω hΩ ↦ (hbatch Ω hΩ).2)
    (inv_nonneg.mpr hcard.le)).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard.ne'])

/-- **Lemma 19** (`main.tex` lines 1576–1595 of `arXiv:2403.02051v1`): under
`IsPseudoLipschitzGrad`, `IsDissipativeLoss`, `HasUniversalStablePoint`, $1 \le d$,
$1 \le b \le n$, $\alpha \in (1, 2)$, $p \in [1, \alpha)$, $\sigma > 0$, and
$0 < \eta < \min(m / K_1^2, 1 / m)$, both minibatch noisy SGD kernels $P$ (on $X_n$) and $\hat{P}$
(on $\hat{X}_n$) satisfy the large-$p$ Lyapunov drift inequality with the exact Lemma 9 constants
$\beta_p$ and $H_p$. -/
theorem lem_lyapunov_sgd {X : Type*} [PseudoMetricSpace X] {n d b : ℕ} (hd : 1 ≤ d) (hb1 : 1 ≤ b)
    (hbn : b ≤ n) {α p σ K₁ K₂ B m K η : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hp1 : 1 ≤ p)
    (hpα : p < α) (hσ : 0 < σ) (hη0 : 0 < η) (hη : η < min (m / K₁ ^ 2) (1 / m))
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} (hf1 : IsPseudoLipschitzGrad f K₁ K₂)
    (hf2 : IsDissipativeLoss f B m K) {θstar : EuclideanSpace ℝ (Fin d)}
    (hstar : HasUniversalStablePoint f θstar) (X_n Xhat_n : Fin n → X)
    (θ : EuclideanSpace ℝ (Fin d)) :
    (Integrable (lyapunovV θstar p) (sgdKernel f hf1.differentiable X_n b η σ α θ) ∧
      ∫ y, lyapunovV θstar p y ∂(sgdKernel f hf1.differentiable X_n b η σ α θ) ≤
        gdLargePBeta m p η * lyapunovV θstar p θ + gdLargePDriftConst d α σ η m K p) ∧
    (Integrable (lyapunovV θstar p) (sgdKernel f hf1.differentiable Xhat_n b η σ α θ) ∧
      ∫ y, lyapunovV θstar p y ∂(sgdKernel f hf1.differentiable Xhat_n b η σ α θ) ≤
        gdLargePBeta m p η * lyapunovV θstar p θ + gdLargePDriftConst d α σ η m K p) :=
  ⟨sgdKernel_lyapunovV_drift_large_p hd hb1 hbn hα1 hα2 hp1 hpα hσ hη0 hη hf1 hf2 hstar X_n θ,
    sgdKernel_lyapunovV_drift_large_p hd hb1 hbn hα1 hα2 hp1 hpα hσ hη0 hη hf1 hf2 hstar Xhat_n θ⟩

/-- Closed-form $d$-independent prefactor $C(\alpha, \sigma, \eta, m, K, p)$ for
$H_{1 + p} \le C \cdot d^{(\alpha + 1) / 2}$ (`main.tex` lines 544–556). -/
def gdLargePDimScaleConst (α σ η m K p : ℝ) : ℝ :=
  let cLap := α * (2 : ℝ) ^ α / Real.Gamma (1 - α / 2) * (3 / 2 : ℝ) ^ (α / 2)
  let b1Scale := ((σ ^ α / η) * cLap * (1 + p) / (α - 1)) * (4 / (m * (1 + p))) ^ (p / (1 + p))
  η * ((1 + p) * (m / 2 + K) + m * (2 * K) ^ ((1 + p) / 2)) + η * (b1Scale ^ (1 + p) / (1 + p)) +
    cLap * σ ^ α *
      (3 * (1 + p) / (2 - α) + (1 + p) * (2 * η * K) ^ (p / 2) / (α - 1) + 1 / (α - 1 - p)) +
    (cLap * (1 + p) / (α - 1)) * ((2 : ℝ) ^ p * α * σ ^ (α + p) / (α + p)) *
      (Real.Gamma (1 - p / α) / Real.Gamma (1 - p / 2)) * (3 / 2 : ℝ) ^ (p / 2)

/-- Definitional unfolding for `gdLargePDimScaleConst`. -/
theorem gdLargePDimScaleConst_def (α σ η m K p : ℝ) :
    gdLargePDimScaleConst α σ η m K p =
      let cLap := α * (2 : ℝ) ^ α / Real.Gamma (1 - α / 2) * (3 / 2 : ℝ) ^ (α / 2)
      let b1Scale := ((σ ^ α / η) * cLap * (1 + p) / (α - 1)) * (4 / (m * (1 + p))) ^ (p / (1 + p))
      η * ((1 + p) * (m / 2 + K) + m * (2 * K) ^ ((1 + p) / 2)) +
        η * (b1Scale ^ (1 + p) / (1 + p)) +
        cLap * σ ^ α *
          (3 * (1 + p) / (2 - α) + (1 + p) * (2 * η * K) ^ (p / 2) / (α - 1) + 1 / (α - 1 - p)) +
        (cLap * (1 + p) / (α - 1)) * ((2 : ℝ) ^ p * α * σ ^ (α + p) / (α + p)) *
          (Real.Gamma (1 - p / α) / Real.Gamma (1 - p / 2)) * (3 / 2 : ℝ) ^ (p / 2) := by rfl

/-- Strict positivity of `gdLargePDimScaleConst` for $1 < \alpha < 2$ and
$0 < p < \min(1 / 2, \alpha - 1)$. -/
theorem gdLargePDimScaleConst_pos {α σ η m K p : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hp0 : 0 < p)
    (hp : p < min (1 / 2) (α - 1)) (hm : 0 < m) (hK : 0 ≤ K) (hη : 0 < η) (hσ : 0 < σ) :
    0 < gdLargePDimScaleConst α σ η m K p := by
  have hα0 : 0 < α := zero_lt_one.trans hα1; have hp_α1 : p < α - 1 := (lt_min_iff.mp hp).2
  have : 0 < α - 1 := sub_pos.mpr hα1; have : 0 < 2 - α := sub_pos.mpr hα2
  have : 0 < α - 1 - p := sub_pos.mpr hp_α1
  have : 0 < Real.Gamma (1 - α / 2) := Real.Gamma_pos_of_pos (by linarith)
  have : 0 < Real.Gamma (1 - p / α) :=
    Real.Gamma_pos_of_pos (by rw [sub_pos, div_lt_one hα0]; linarith)
  have : 0 < Real.Gamma (1 - p / 2) := Real.Gamma_pos_of_pos (by linarith [(lt_min_iff.mp hp).1])
  have : 0 ≤ (2 * K) ^ ((1 + p) / 2) := Real.rpow_nonneg (by positivity) _
  have : 0 ≤ (2 * η * K) ^ (p / 2) := Real.rpow_nonneg (by positivity) _
  rw [gdLargePDimScaleConst_def]; dsimp only; positivity

private lemma gamma_dim_scale_le {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq0 : 0 ≤ q) (hq2 : q ≤ 2) :
    Real.Gamma (((d : ℝ) + q) / 2) / Real.Gamma ((d : ℝ) / 2) ≤
      (3 / 2 : ℝ) ^ (q / 2) * (d : ℝ) ^ (q / 2) := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  exact (gamma_half_dim_ratio_le hd hq0 hq2).trans
    ((Real.rpow_le_rpow (by positivity) (by linarith : ((d : ℝ) + 2) / 2 ≤ (3 / 2) * d)
      (by positivity)).trans_eq (Real.mul_rpow (by positivity) (by positivity)))

/-- Explicit $O(d^{(\alpha + 1) / 2})$ dimension-scaling bound on $H_{1 + p}$ (`main.tex`
lines 544–556 of `arXiv:2403.02051v1`). -/
theorem gdLargePDriftConst_dimension_scaling {α σ η m K p : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hp0 : 0 < p) (hp : p < min (1 / 2) (α - 1)) (hm : 0 < m) (hK : 0 ≤ K) (hη : 0 < η)
    (hσ : 0 < σ) :
    0 < gdLargePDimScaleConst α σ η m K p ∧
      ∀ {d : ℕ}, 1 ≤ d →
        gdLargePDriftConst d α σ η m K (1 + p) ≤
          gdLargePDimScaleConst α σ η m K p * (d : ℝ) ^ ((α + 1) / 2) := by
  refine ⟨gdLargePDimScaleConst_pos hα1 hα2 hp0 hp hm hK hη hσ, fun {d} hd ↦ ?_⟩
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; have hd_pos : (0 : ℝ) < d := by linarith
  have hα0 : 0 < α := zero_lt_one.trans hα1; have hα_sub1 : 0 < α - 1 := sub_pos.mpr hα1
  have hp_half : p < 1 / 2 := (lt_min_iff.mp hp).1; have hp_α1 : p < α - 1 := (lt_min_iff.mp hp).2
  set cLap : ℝ := α * (2 : ℝ) ^ α / Real.Gamma (1 - α / 2) * (3 / 2 : ℝ) ^ (α / 2)
  have hGα : 0 < Real.Gamma (1 - α / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hcLap_pos : 0 < cLap := by dsimp only [cLap]; positivity
  have hC_pos : 0 < fracLapConst d α := fracLapConst_pos hd hα0 hα2
  have hC_le : fracLapConst d α ≤ cLap * (d : ℝ) ^ (α / 2) := by
    rw [fracLapConst_def, show α * (2 : ℝ) ^ α * Real.Gamma (((d : ℝ) + α) / 2) /
          (Real.Gamma (1 - α / 2) * Real.Gamma ((d : ℝ) / 2)) =
        (α * (2 : ℝ) ^ α / Real.Gamma (1 - α / 2)) *
          (Real.Gamma (((d : ℝ) + α) / 2) / Real.Gamma ((d : ℝ) / 2)) by ring]
    exact (mul_le_mul_of_nonneg_left (gamma_dim_scale_le hd hα0.le hα2.le)
      (by positivity)).trans_eq (by dsimp only [cLap]; ring)
  set D_top : ℝ := (d : ℝ) ^ ((α + 1) / 2)
  rw [gdLargePDriftConst_def, gdLargePC1_def, gdLargePDimScaleConst_def]; dsimp only
  change _ ≤ (_ + _ + _ + _) * D_top
  refine (fun {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ} (h0 : a₀ ≤ b₀ * D_top) (h1 : a₁ ≤ b₁ * D_top)
      (h2 : a₂ ≤ b₂ * D_top) (h3 : a₃ ≤ b₃ * D_top) ↦
    (by linarith : a₀ + (a₁ + a₂ + a₃) ≤ (b₀ + b₁ + b₂ + b₃) * D_top)) ?_ ?_ ?_ ?_
  · have := Real.rpow_nonneg (by positivity : 0 ≤ 2 * K) ((1 + p) / 2)
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hd1 (by positivity))
  · set b1Scale : ℝ := ((σ ^ α / η) * cLap * (1 + p) / (α - 1)) *
      (4 / (m * (1 + p))) ^ (p / (1 + p))
    have hB1_pos : 0 ≤ gdLargePB1 d α σ η m (1 + p) := by rw [gdLargePB1_def]; positivity
    have hB1_le : gdLargePB1 d α σ η m (1 + p) ≤ b1Scale * (d : ℝ) ^ (α / 2) := by
      rw [gdLargePB1_def, show 1 + p - 1 = p by ring]
      exact (by ring : ((σ ^ α / η) * fracLapConst d α * (1 + p) / (α - 1)) *
            (4 / (m * (1 + p))) ^ (p / (1 + p)) =
          fracLapConst d α * (((σ ^ α / η) * (1 + p) / (α - 1)) *
            (4 / (m * (1 + p))) ^ (p / (1 + p)))).trans_le
        ((mul_le_mul_of_nonneg_right hC_le (by positivity)).trans_eq
          (by dsimp only [b1Scale]; ring))
    have hb1S_nn : 0 ≤ b1Scale := by dsimp only [b1Scale]; positivity
    have hd_exp : ((d : ℝ) ^ (α / 2)) ^ (1 + p) ≤ D_top :=
      (Real.rpow_mul hd_pos.le _ _).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le hd1 (by nlinarith))
    have hpow_le := (Real.rpow_le_rpow hB1_pos hB1_le (by positivity)).trans
      ((Real.mul_rpow hb1S_nn (Real.rpow_nonneg hd_pos.le _)).trans_le
        (mul_le_mul_of_nonneg_left hd_exp (Real.rpow_nonneg hb1S_nn _)))
    exact (by ring : η * (gdLargePB1 d α σ η m (1 + p) ^ (1 + p) / (1 + p)) =
        (η / (1 + p)) * gdLargePB1 d α σ η m (1 + p) ^ (1 + p)).trans_le
      ((mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq
        (by dsimp only [b1Scale, cLap]; ring))
  · have : 0 < 2 - α := sub_pos.mpr hα2; have : 0 < α - 1 - p := sub_pos.mpr hp_α1
    have hd_half_ge1 : 1 ≤ (d : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hd1 (by positivity)
    have hsqrt_le : Real.sqrt d + 2 ≤ 3 * (d : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]; linarith
    have hK_nn := Real.rpow_nonneg (by positivity : 0 ≤ 2 * η * K) (p / 2)
    rw [show (1 + p) - 1 = p by ring, show α - (1 + p) = α - 1 - p by ring]
    have ht1 := (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 1 + p))
      (by positivity : 0 ≤ 2 - α)).trans_eq
        (by ring : (1 + p) * (3 * (d : ℝ) ^ (1 / 2 : ℝ)) / (2 - α) =
          (3 * (1 + p) / (2 - α)) * (d : ℝ) ^ (1 / 2 : ℝ))
    have ht2 := le_mul_of_one_le_right
      (by positivity : 0 ≤ (1 + p) * (2 * η * K) ^ (p / 2) / (α - 1) + 1 / (α - 1 - p)) hd_half_ge1
    have hinner_le : (1 + p) * (Real.sqrt d + 2) / (2 - α) +
          (1 + p) * (2 * η * K) ^ (p / 2) / (α - 1) + 1 / (α - 1 - p) ≤
        (3 * (1 + p) / (2 - α) + (1 + p) * (2 * η * K) ^ (p / 2) / (α - 1) + 1 / (α - 1 - p)) *
          (d : ℝ) ^ (1 / 2 : ℝ) := by linarith
    have hd_prod : (d : ℝ) ^ (α / 2) * (d : ℝ) ^ (1 / 2 : ℝ) = D_top := by
      dsimp only [D_top]; rw [← Real.rpow_add hd_pos, show α / 2 + 1 / 2 = (α + 1) / 2 by ring]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hC_le (by positivity : 0 ≤ σ ^ α))
      hinner_le (by positivity) (by positivity)).trans_eq
        (by dsimp only [cLap]; rw [← hd_prod]; ring)
  · have : 0 < Real.Gamma (1 - p / α) :=
      Real.Gamma_pos_of_pos (by rw [sub_pos, div_lt_one hα0]; linarith)
    have : 0 < Real.Gamma (1 - p / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hGd : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (half_pos hd_pos)
    have hGdp : 0 < Real.Gamma (((d : ℝ) + p) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hd_ap : (d : ℝ) ^ (α / 2) * (d : ℝ) ^ (p / 2) ≤ D_top := by
      rw [← Real.rpow_add hd_pos]; exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
    set K₃ : ℝ := ((1 + p) / (α - 1)) * ((2 : ℝ) ^ p * α * σ ^ (α + p) / (α + p)) *
      (Real.Gamma (1 - p / α) / Real.Gamma (1 - p / 2))
    have hprod_le : fracLapConst d α *
          (Real.Gamma (((d : ℝ) + p) / 2) / Real.Gamma ((d : ℝ) / 2)) ≤
        (cLap * (3 / 2 : ℝ) ^ (p / 2)) * D_top :=
      (mul_le_mul hC_le (gamma_dim_scale_le hd hp0.le (by linarith))
        (div_nonneg hGdp.le hGd.le) (by positivity)).trans
        ((by ring : (cLap * (d : ℝ) ^ (α / 2)) * ((3 / 2 : ℝ) ^ (p / 2) * (d : ℝ) ^ (p / 2)) =
            (cLap * (3 / 2 : ℝ) ^ (p / 2)) * ((d : ℝ) ^ (α / 2) * (d : ℝ) ^ (p / 2))).trans_le
          (mul_le_mul_of_nonneg_left hd_ap (by positivity)))
    rw [show (1 + p) - 1 = p by ring, show α + (1 + p) - 1 = α + p by ring,
      show (d : ℝ) + (1 + p) - 1 = (d : ℝ) + p by ring,
      show (fracLapConst d α * (1 + p) / (α - 1)) *
            ((2 : ℝ) ^ p * α * σ ^ (α + p) / (α + p)) *
            (Real.Gamma (1 - p / α) * Real.Gamma (((d : ℝ) + p) / 2) /
              (Real.Gamma (1 - p / 2) * Real.Gamma ((d : ℝ) / 2))) =
          K₃ * (fracLapConst d α *
            (Real.Gamma (((d : ℝ) + p) / 2) / Real.Gamma ((d : ℝ) / 2))) by dsimp only [K₃]; ring]
    exact (mul_le_mul_of_nonneg_left hprod_le (by dsimp only [K₃]; positivity)).trans_eq
      (by dsimp only [cLap, K₃]; ring)

end PaperLemmas

end Papers.arxiv_2403_02051

end
