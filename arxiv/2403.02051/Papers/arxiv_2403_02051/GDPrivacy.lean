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

public import Papers.arxiv_2403_02051.GDContraction
public import Papers.arxiv_2403_02051.LargePLyapunov
public import Papers.arxiv_2403_02051.Perturbation
public import Papers.arxiv_2403_02051.RegressionExamples

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Differential Privacy Guarantees for Heavy-Tailed Noisy Gradient Descent

Formalizes `(0, δ)`-differential privacy for Gaussian and heavy-tailed noisy gradient descent in
`arXiv:2403.02051v1`, under `HasUniversalStablePoint` (`thm_dp_gd`) and without it
(`lem_gamma_gd_withoutasmp`, `exists_ermGrad_eq_zero`, `thm_dp_gd_withoutasmp`), with $d = 2$
non-vacuity witnesses.

## Main declarations

* `gdDPDelta`, `thm_dp_gd`: `(0, δ)`-DP bound (Eq. (17) and Theorem 10).
* `integrable_lyapunovV_of_le`, `two_le_gdLargePDriftConst_div_one_sub_beta`: `lyapunovV`
  integrability monotonicity and $2 \le H_q / (1 - \beta_q)$.
* `gdStationaryRadius`, `gdGammaWithoutInterpC7`, `gdGammaWithoutInterpConst`,
  `gdDPDeltaWithoutInterp`: stationary radius and DP constants without `HasUniversalStablePoint`.
* `lem_gamma_gd_withoutasmp`, `exists_ermGrad_eq_zero`, `thm_dp_gd_withoutasmp`: one-step
  sensitivity, ERM stationary points, and `(0, δ)`-DP without `HasUniversalStablePoint`.
* `thm_dp_gd_d2_nonvacuity`, `thm_dp_gd_withoutasmp_d2_nonvacuity`: $d = 2$ non-vacuity witnesses.

## Source correspondence

* Theorem 10, Eq. (17) (`main.tex` lines 532–542, 1373–1401): `gdDPDelta`, `thm_dp_gd`.
* Subsection 4.1, Lemma 11 (`main.tex` lines 562–588, 1404–1526): `gdStationaryRadius`,
  `gdGammaWithoutInterpC7`, `gdGammaWithoutInterpConst`, `lem_gamma_gd_withoutasmp`,
  `exists_ermGrad_eq_zero`, `thm_dp_gd_withoutasmp`.

## Formalization notes

* `main.tex` line 580 (Lemma 11) copy-pastes Assumption 3, whereas lines 565–577 and 1406–1526
  drop `HasUniversalStablePoint` via `lem_nonconvex_minimizer`.
* `main.tex` line 1494 uses $(1 - 2\eta m + \eta^2 K_1^2)^p \le 1$, valid for $\eta \le 2m/K_1^2$.
  `gdGammaWithoutInterpC7` uses $\max(1, (1 - 2\eta m + \eta^2 K_1^2)^{p/2})$ for all $\eta > 0$
  and simplifies to $1$ when $\eta \le 2 m / K_1^2$ (`gdGammaWithoutInterpC7_eq_of_le`).
-/

public section
noncomputable section
open Filter InformationTheory MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2403_02051

/-! ### 1. Differential Privacy Bound for Noisy GD (Theorem 10) -/
section GDPrivacyWithStablePoint
/-- Explicit $(0, \delta)$-DP bound (Eq. (17)) for $k$-step noisy GD. -/
def gdDPDelta (d n : ℕ) (α p K₁ K₂ m K D η σ : ℝ) (θstar : EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  (1 / (n : ℝ)) * (gdErgodicConst d α p m K η σ * (1 - gdErgodicRate d α p m K η σ ^ k) *
    gdGammaConst d α p K₁ K₂ m K D η σ θstar * gdLargePDriftConst d α σ η m K (1 + p) /
    (2 * (1 - gdErgodicRate d α p m K η σ) * (1 - gdLargePBeta m (1 + p) η)))
theorem gdDPDelta_def (d n : ℕ) (α p K₁ K₂ m K D η σ : ℝ) (θstar : EuclideanSpace ℝ (Fin d))
    (k : ℕ) : gdDPDelta d n α p K₁ K₂ m K D η σ θstar k = (1 / (n : ℝ)) *
      (gdErgodicConst d α p m K η σ * (1 - gdErgodicRate d α p m K η σ ^ k) *
        gdGammaConst d α p K₁ K₂ m K D η σ θstar * gdLargePDriftConst d α σ η m K (1 + p) /
        (2 * (1 - gdErgodicRate d α p m K η σ) * (1 - gdLargePBeta m (1 + p) η))) := by rfl
private lemma dpDelta_nonneg_aux {d : ℕ} (n : ℕ) (hd : 1 ≤ d) {α p K₁ m K η σ Cγ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hp0 : 0 < p) (hp : p < min (1 / 2) (α - 1)) (hK₁ : 0 < K₁)
    (hm : 0 < m) (hmK : m ≤ K₁) (hK : 0 ≤ K) (hη0 : 0 < η) (hη : η < min (m / K₁ ^ 2) (1 / m))
    (hσ : 0 < σ) (hCγ : 0 ≤ Cγ) (k : ℕ) :
    0 ≤ (1 / (n : ℝ)) * (gdErgodicConst d α p m K η σ * (1 - gdErgodicRate d α p m K η σ ^ k) *
      Cγ * gdLargePDriftConst d α σ η m K (1 + p) /
      (2 * (1 - gdErgodicRate d α p m K η σ) * (1 - gdLargePBeta m (1 + p) η))) := by
  have hα0 := zero_lt_one.trans hα1; have hp1 := (lt_min_iff.mp hp).1
  have hp2 := (lt_min_iff.mp hp).2; have hρ := gdErgodicRate_mem_Ioo (K := K) hd hm hK₁ hmK hK
    hα0 hα2.le hp0 (by linarith) (by linarith) hη0 hη hσ
  have := gdErgodicConst_pos (K := K) hd hm hK hα0 hα2.le hp0 (by linarith) hη0 hσ
  have := gdLargePDriftConst_nonneg hd hα1 hα2 (by linarith : 1 ≤ 1 + p) (by linarith) hm hK hη0 hσ
  have := sub_pos.mpr hρ.2; have := sub_nonneg.mpr (pow_le_one₀ (n := k) hρ.1.le hρ.2.le)
  have := sub_pos.mpr (gdLargePBeta_lt_one hm (by linarith : 1 ≤ 1 + p) hη0); positivity
/-- Nonnegativity of `gdDPDelta` under the standing noisy GD hypotheses. -/
theorem gdDPDelta_nonneg {d : ℕ} (n : ℕ) (hd : 1 ≤ d) {α p K₁ K₂ m K D η σ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hp0 : 0 < p) (hp : p < min (1 / 2) (α - 1)) (hK₁ : 0 < K₁)
    (hm : 0 < m) (hmK : m ≤ K₁) (hK₂ : 0 ≤ K₂) (hK : 0 ≤ K) (hD : 0 ≤ D) (hη0 : 0 < η)
    (hη : η < min (m / K₁ ^ 2) (1 / m)) (hσ : 0 < σ) (θstar : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    0 ≤ gdDPDelta d n α p K₁ K₂ m K D η σ θstar k := by
  have hp1 := (lt_min_iff.mp hp).1; have hp2 := (lt_min_iff.mp hp).2; rw [gdDPDelta_def]
  exact dpDelta_nonneg_aux n hd hα1 hα2 hp0 hp hK₁ hm hmK hK hη0 hη hσ (gdGammaConst_nonneg
    (p := p) θstar (zero_lt_one.trans hα1) (by linarith) hm.le hmK hK₂ hK hD hη0.le hσ
    (by linarith)) k
/-- Monotonicity of `Integrable (lyapunovV θstar ·) μ` in the exponent $p_1 \le p_2$. -/
theorem integrable_lyapunovV_of_le {d : ℕ} {θstar : EuclideanSpace ℝ (Fin d)} {p₁ p₂ : ℝ}
    (hp : p₁ ≤ p₂) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hInt : Integrable (lyapunovV θstar p₂) μ) : Integrable (lyapunovV θstar p₁) μ := by
  refine hInt.mono' (measurable_lyapunovV θstar p₁).aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (lyapunovV_nonneg θstar p₁ θ), lyapunovV_def, lyapunovV_def]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖θ - θstar‖]) (by linarith)
/-- Universal lower bound $2 \le H_q / (1 - \beta_q)$ for all $q \in [1, \alpha)$. -/
theorem two_le_gdLargePDriftConst_div_one_sub_beta {d : ℕ} (hd : 1 ≤ d) {α σ η m K q : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hq1 : 1 ≤ q) (hqα : q < α) (hm : 0 < m) (hK : 0 ≤ K)
    (hη : 0 < η) (hσ : 0 < σ) :
    2 ≤ gdLargePDriftConst d α σ η m K q / (1 - gdLargePBeta m q η) := by
  have hden : 0 < 1 - gdLargePBeta m q η := by
    rw [gdLargePBeta_def]; linarith [show 0 < m * q * η / 4 by positivity]
  have := gdLargePC1_pos hd hα1 hα2 hq1 hqα hm hK hη hσ
  have hKpow : 0 ≤ (2 * K) ^ (q / 2) := Real.rpow_nonneg (by positivity) _
  rw [le_div_iff₀ hden, gdLargePDriftConst_def, gdLargePBeta_def]
  nlinarith [mul_nonneg hη.le (mul_nonneg (zero_lt_one.trans_le hq1).le hK),
    mul_nonneg hη.le (mul_nonneg hm.le hKpow)]
private lemma paperTV_iterLaw_le_of_perturb {n d : ℕ} (hd : 1 ≤ d) {α p m K η σ Cγ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hp0 : 0 < p) (hp_lt : p < min (1 / 2) (α - 1)) (hm : 0 < m)
    (hK : 0 ≤ K) (hη0 : 0 < η) (hη_m : η < 1 / m) (hσ : 0 < σ) (hCγ : 0 ≤ Cγ)
    {P Phat : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel P]
    [IsMarkovKernel Phat] {π p₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure p₀]
    {θstar θhatstar : EuclideanSpace ℝ (Fin d)}
    (hErg : IsVUniformlyErgodic P π (lyapunovV θstar p) (gdErgodicConst d α p m K η σ)
      (gdErgodicRate d α p m K η σ))
    (hDrift : ∀ θ, Integrable (lyapunovV θhatstar (1 + p)) (Phat θ) ∧
      ∫ y, lyapunovV θhatstar (1 + p) y ∂(Phat θ) ≤ gdLargePBeta m (1 + p) η *
        lyapunovV θhatstar (1 + p) θ + gdLargePDriftConst d α σ η m K (1 + p))
    (hp₀_int : Integrable (lyapunovV θhatstar (1 + p)) p₀)
    (hp₀_V : Integrable (lyapunovV θstar p) p₀)
    (hp₀_le : ∫ θ, lyapunovV θhatstar (1 + p) θ ∂p₀ ≤
      gdLargePDriftConst d α σ η m K (1 + p) / (1 - gdLargePBeta m (1 + p) η))
    (hVP : ∀ θ, Integrable (lyapunovV θstar p) (P θ))
    (hVPhat : ∀ θ, Integrable (lyapunovV θstar p) (Phat θ))
    (hGamma : ∀ θ, weightedTVDist (lyapunovV θstar p) (P θ) (Phat θ) ≤
      (Cγ / n) * lyapunovV θhatstar (1 + p) θ) (k : ℕ) :
    paperTV (iterLaw P p₀ k) (iterLaw Phat p₀ k) ≤ (1 / (n : ℝ)) *
      (gdErgodicConst d α p m K η σ * (1 - gdErgodicRate d α p m K η σ ^ k) * Cγ *
        gdLargePDriftConst d α σ η m K (1 + p) /
        (2 * (1 - gdErgodicRate d α p m K η σ) * (1 - gdLargePBeta m (1 + p) η))) := by
  have hp_half := (lt_min_iff.mp hp_lt).1; have hp_α1 := (lt_min_iff.mp hp_lt).2
  obtain ⟨hIntP, hIntPhat, _, hWbd⟩ := lem_perturb_new_with_integrability hErg
    (measurable_lyapunovV θhatstar (1 + p)) (one_le_lyapunovV θhatstar (by linarith))
    (gdLargePBeta_pos hm (by linarith) (by linarith) hη0 hη_m)
    (gdLargePBeta_lt_one hm (by linarith) hη0)
    (gdLargePDriftConst_pos hd hα1 hα2 (by linarith) (by linarith) hm hK hη0 hσ) hDrift hp₀_V
    hp₀_V hp₀_int hVP hVPhat (div_nonneg hCγ (Nat.cast_nonneg n)) hGamma k
  rw [weightedTVDist_self, mul_zero, zero_add, max_eq_right hp₀_le] at hWbd
  refine (paperTV_le_half_weightedTVDist (one_le_lyapunovV θstar hp0.le) hIntP hIntPhat).trans
    ((mul_le_mul_of_nonneg_left hWbd (by positivity)).trans_eq ?_)
  simp only [div_eq_mul_inv, mul_inv]; ring
/-- Privacy guarantee (Theorem 10) for $k$-step Gaussian or heavy-tailed noisy GD under
`IsPseudoLipschitzGrad`, `IsDissipativeLoss`, `HasUniversalStablePoint`, bounded data diameter `D`,
step size $\eta < \min(m / (2 K_1^2), 1 / m, 1)$, and initial moment
$p_0(V_{1 + p}) \le H_{1 + p} / (1 - \beta_{1 + p})$. -/
theorem thm_dp_gd {X : Type*} [PseudoMetricSpace X] {n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {α p K₁ K₂ B m K D η σ : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hp0 : 0 < p)
    (hp : p < min (1 / 2) (α - 1)) (hη0 : 0 < η) (hη : η < min (m / (2 * K₁ ^ 2)) (min (1 / m) 1))
    (hσ : 0 < σ) (hD0 : 0 ≤ D) (hD : ∀ x x' : X, dist x x' ≤ D)
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} (hf1 : IsPseudoLipschitzGrad f K₁ K₂)
    (hf2 : IsDissipativeLoss f B m K) {θstar : EuclideanSpace ℝ (Fin d)}
    (hstar : HasUniversalStablePoint f θstar) (p₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure p₀] (hp₀_int : Integrable (lyapunovV θstar (1 + p)) p₀)
    (hp₀_le : ∫ θ, lyapunovV θstar (1 + p) θ ∂p₀ ≤
      gdLargePDriftConst d α σ η m K (1 + p) / (1 - gdLargePBeta m (1 + p) η)) (k : ℕ) :
    (∀ {X_n Xhat_n : Fin n → X}, AdjacentDatasets X_n Xhat_n →
      paperTV (iterLaw (gdKernel f hf1.differentiable X_n η σ α) p₀ k)
        (iterLaw (gdKernel f hf1.differentiable Xhat_n η σ α) p₀ k) ≤
        gdDPDelta d n α p K₁ K₂ m K D η σ θstar k) ∧
      InformationTheory.IsDifferentiallyPrivate
        (fun X_n : Fin n → X ↦ iterLaw (gdKernel f hf1.differentiable X_n η σ α) p₀ k)
        0 (gdDPDelta d n α p K₁ K₂ m K D η σ θstar k) := by
  have hα0 := zero_lt_one.trans hα1; have hp_half := (lt_min_iff.mp hp).1
  have hp_α1 := (lt_min_iff.mp hp).2; have hη_k1 := (lt_min_iff.mp hη).1
  have hη_m := (lt_min_iff.mp (lt_min_iff.mp hη).2).1
  have hη_erg : η < min (m / K₁ ^ 2) (1 / m) := lt_min (hη_k1.trans (div_lt_div_of_pos_left
    hf2.m_pos (sq_pos_of_pos hf1.k1_pos) (by linarith [sq_pos_of_pos hf1.k1_pos]))) hη_m
  have hTV : ∀ {X_n Xhat_n : Fin n → X}, AdjacentDatasets X_n Xhat_n →
      paperTV (iterLaw (gdKernel f hf1.differentiable X_n η σ α) p₀ k)
        (iterLaw (gdKernel f hf1.differentiable Xhat_n η σ α) p₀ k) ≤
        gdDPDelta d n α p K₁ K₂ m K D η σ θstar k := fun {X_n Xhat_n} hadj ↦ by
    have : Nonempty X := ⟨X_n ⟨0, hn⟩⟩
    obtain ⟨π, ⟨_, _, hErg⟩, _⟩ := lem_erg hd hn hf1 hf2 hstar hα0 hα2.le hσ hp0
      (by linarith) (by linarith) hη0 hη_erg X_n
    have h2 := lem_erg_new_p2 hd hn hα1 hα2 (p := 1 + p) (by linarith) (by linarith) hσ hη0 hη
      hf1 hf2 hstar X_n Xhat_n
    refine (paperTV_iterLaw_le_of_perturb hd hα1 hα2 hp0 hp hf2.m_pos hf2.k_nonneg hη0 hη_m hσ
      (gdGammaConst_nonneg (p := p) θstar hα0 (by linarith) hf2.m_pos.le
        (pseudoLipschitz_m_le_K1 hd hf1 hf2) hf1.k2_pos.le hf2.k_nonneg hD0 hη0.le hσ
        (by linarith)) hErg (fun θ ↦ (h2 θ).2) hp₀_int
      (integrable_lyapunovV_of_le (p₂ := 1 + p) (by linarith) hp₀_int) hp₀_le
      (fun θ ↦ integrable_lyapunovV_of_le (p₂ := 1 + p) (by linarith) (h2 θ).1.1)
      (fun θ ↦ integrable_lyapunovV_of_le (p₂ := 1 + p) (by linarith) (h2 θ).2.1)
      (fun θ ↦ (div_le_iff₀ (lyapunovV_pos θstar (1 + p) θ)).mp
        (lem_gamma_gd_new hd hn hf1 hf2 hstar hD0 hD hα1 hα2 hp0 hp hη0 hσ hadj θ)) k).trans_eq
      (gdDPDelta_def ..).symm
  refine ⟨hTV, ?_⟩; by_cases hX : Nonempty X
  · exact (prop_tv_dp _ (gdDPDelta_nonneg n hd hα1 hα2 hp0 hp hf1.k1_pos hf2.m_pos
      (pseudoLipschitz_m_le_K1 hd hf1 hf2) hf1.k2_pos.le hf2.k_nonneg hD0 hη0 hη_erg hσ θstar
      k)).mp fun _ _ hadj ↦ hTV hadj
  · rw [isDifferentiallyPrivate_iff]; intro S _ _; exact absurd ⟨S ⟨0, hn⟩⟩ hX
end GDPrivacyWithStablePoint

/-! ### 2. Differential Privacy Guarantees without `HasUniversalStablePoint` -/
section GDPrivacyWithoutStablePoint
/-- Stationary-point norm bound $\hat{C} = (B + \sqrt{B^2 + 4 m K}) / (2 m)$. -/
def gdStationaryRadius (B m K : ℝ) : ℝ := (B + Real.sqrt (B ^ 2 + 4 * m * K)) / (2 * m)
theorem gdStationaryRadius_def (B m K : ℝ) :
    gdStationaryRadius B m K = (B + Real.sqrt (B ^ 2 + 4 * m * K)) / (2 * m) := by rfl
/-- Nonnegativity of `gdStationaryRadius` for $0 \le B$ and $0 < m$. -/
theorem gdStationaryRadius_nonneg {B m K : ℝ} (hB : 0 ≤ B) (hm : 0 < m) :
    0 ≤ gdStationaryRadius B m K := by rw [gdStationaryRadius_def]; positivity
/-- Scaled numerator $n \hat{C}_7$ without `HasUniversalStablePoint`. -/
def gdGammaWithoutInterpC7 (d : ℕ) (α p K₁ K₂ B m K D η σ : ℝ) : ℝ :=
  gdGammaC7 d α p K₂ K D η σ + (4 * K₂ * D * η / σ) *
    ((2 / Real.sqrt Real.pi) * Real.Gamma (1 + 1 / α)) *
    (Real.sqrt 2 * max 1 ((1 - 2 * η * m + η ^ 2 * K₁ ^ 2) ^ (p / 2)) *
      gdStationaryRadius B m K ^ p)
theorem gdGammaWithoutInterpC7_def (d : ℕ) (α p K₁ K₂ B m K D η σ : ℝ) :
    gdGammaWithoutInterpC7 d α p K₁ K₂ B m K D η σ = gdGammaC7 d α p K₂ K D η σ +
      (4 * K₂ * D * η / σ) * ((2 / Real.sqrt Real.pi) * Real.Gamma (1 + 1 / α)) *
        (Real.sqrt 2 * max 1 ((1 - 2 * η * m + η ^ 2 * K₁ ^ 2) ^ (p / 2)) *
          gdStationaryRadius B m K ^ p) := by rfl
/-- Simplification of `gdGammaWithoutInterpC7` for $m \le K_1$ and $0 \le \eta \le 2 m / K_1^2$. -/
theorem gdGammaWithoutInterpC7_eq_of_le (d : ℕ) {α p K₁ K₂ B m K D η σ : ℝ}
    (hK₁ : 0 < K₁) (hm : 0 ≤ m) (hmK : m ≤ K₁) (hp : 0 ≤ p) (hη0 : 0 ≤ η)
    (hη_le : η ≤ 2 * m / K₁ ^ 2) :
    gdGammaWithoutInterpC7 d α p K₁ K₂ B m K D η σ = gdGammaC7 d α p K₂ K D η σ +
      (4 * K₂ * D * η / σ) * ((2 / Real.sqrt Real.pi) * Real.Gamma (1 + 1 / α)) *
        (Real.sqrt 2 * gdStationaryRadius B m K ^ p) := by
  have hηK := (le_div_iff₀ (sq_pos_of_pos hK₁)).mp hη_le
  rw [gdGammaWithoutInterpC7_def, max_eq_left (Real.rpow_le_one
    (one_sub_two_mul_add_sq_nonneg hmK hm) (by nlinarith) (by positivity)), mul_one]
/-- One-step sensitivity constant $\hat{C}_\gamma$ without `HasUniversalStablePoint`. -/
def gdGammaWithoutInterpConst (d : ℕ) (α p K₁ K₂ B m K D η σ : ℝ) : ℝ :=
  (gdGammaC6 α p K₁ K₂ m D η σ + gdGammaWithoutInterpC7 d α p K₁ K₂ B m K D η σ) *
    (2 + gdStationaryRadius B m K)
theorem gdGammaWithoutInterpConst_def (d : ℕ) (α p K₁ K₂ B m K D η σ : ℝ) :
    gdGammaWithoutInterpConst d α p K₁ K₂ B m K D η σ =
      (gdGammaC6 α p K₁ K₂ m D η σ + gdGammaWithoutInterpC7 d α p K₁ K₂ B m K D η σ) *
        (2 + gdStationaryRadius B m K) := by rfl
private lemma gdGammaC6_nonneg_local {α p K₁ K₂ m D η σ : ℝ} (hα0 : 0 < α) (hm0 : 0 ≤ m)
    (hmK : m ≤ K₁) (hK₂ : 0 ≤ K₂) (hD : 0 ≤ D) (hη : 0 ≤ η) (hσ : 0 < σ) :
    0 ≤ gdGammaC6 α p K₁ K₂ m D η σ := by
  have := one_sub_two_mul_add_sq_nonneg (η := η) hmK hm0
  have := Real.Gamma_pos_of_pos (by positivity : 0 < 1 + 1 / α); rw [gdGammaC6_def]; positivity
/-- Nonnegativity of `gdGammaWithoutInterpConst`. -/
theorem gdGammaWithoutInterpConst_nonneg (d : ℕ) {α p K₁ K₂ B m K D η σ : ℝ}
    (hα0 : 0 < α) (hp3 : p < 3) (hm : 0 < m) (hmK : m ≤ K₁) (hK₂ : 0 ≤ K₂) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hη : 0 ≤ η) (hσ : 0 < σ) (hαp : p < 1 + α) :
    0 ≤ gdGammaWithoutInterpConst d α p K₁ K₂ B m K D η σ := by
  have := gdGammaC6_nonneg_local (p := p) hα0 hm.le hmK hK₂ hD hη hσ
  have := Real.Gamma_pos_of_pos (by positivity : 0 < 1 + 1 / α)
  have := Real.Gamma_pos_of_pos (div_pos (by linarith) hα0 : 0 < (1 + α - p) / α)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < (3 - p) / 2)
  have := gdStationaryRadius_nonneg hB hm (K := K)
  have := le_trans zero_le_one (le_max_left 1 ((1 - 2 * η * m + η ^ 2 * K₁ ^ 2) ^ (p / 2)))
  have : 0 ≤ gdGammaWithoutInterpC7 d α p K₁ K₂ B m K D η σ := by
    rw [gdGammaWithoutInterpC7_def, gdGammaC7_def]; positivity
  rw [gdGammaWithoutInterpConst_def]; positivity
/-- Strict positivity of `gdGammaWithoutInterpConst`. -/
theorem gdGammaWithoutInterpConst_pos {d : ℕ} (hd : 1 ≤ d) {α p K₁ K₂ B m K D η σ : ℝ}
    (hα1 : 1 < α) (hp0 : 0 < p) (hp1 : p < 1) (hm : 0 < m) (hmK : m ≤ K₁) (hK₂ : 0 < K₂)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hD : 0 < D) (hη : 0 < η) (hσ : 0 < σ) :
    0 < gdGammaWithoutInterpConst d α p K₁ K₂ B m K D η σ := by
  have hα0 := zero_lt_one.trans hα1; have := Real.Gamma_pos_of_pos (by positivity : 0 < 1 + 1 / α)
  have := Real.Gamma_pos_of_pos (div_pos (by linarith) hα0 : 0 < (1 + α - p) / α)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < (3 - p) / 2)
  have := gaussMomentConst_pos hd (by linarith [(Nat.cast_pos.mpr hd : (0 : ℝ) < d)] :
    -(d : ℝ) / 2 < p)
  have := gdGammaC6_nonneg_local (p := p) hα0 hm.le hmK hK₂.le hD.le hη.le hσ
  have hc7 : 0 < gdGammaC7 d α p K₂ K D η σ := by rw [gdGammaC7_def]; positivity
  have := gdStationaryRadius_nonneg hB hm (K := K)
  have := le_trans zero_le_one (le_max_left 1 ((1 - 2 * η * m + η ^ 2 * K₁ ^ 2) ^ (p / 2)))
  rw [gdGammaWithoutInterpConst_def, gdGammaWithoutInterpC7_def]; positivity
/-- Explicit $(0, \delta)$-DP bound for $k$-step noisy GD without `HasUniversalStablePoint`. -/
def gdDPDeltaWithoutInterp (d n : ℕ) (α p K₁ K₂ B m K D η σ : ℝ) (k : ℕ) : ℝ :=
  (1 / (n : ℝ)) * (gdErgodicConst d α p m K η σ * (1 - gdErgodicRate d α p m K η σ ^ k) *
    gdGammaWithoutInterpConst d α p K₁ K₂ B m K D η σ * gdLargePDriftConst d α σ η m K (1 + p) /
    (2 * (1 - gdErgodicRate d α p m K η σ) * (1 - gdLargePBeta m (1 + p) η)))
theorem gdDPDeltaWithoutInterp_def (d n : ℕ) (α p K₁ K₂ B m K D η σ : ℝ) (k : ℕ) :
    gdDPDeltaWithoutInterp d n α p K₁ K₂ B m K D η σ k = (1 / (n : ℝ)) *
      (gdErgodicConst d α p m K η σ * (1 - gdErgodicRate d α p m K η σ ^ k) *
        gdGammaWithoutInterpConst d α p K₁ K₂ B m K D η σ *
        gdLargePDriftConst d α σ η m K (1 + p) /
        (2 * (1 - gdErgodicRate d α p m K η σ) * (1 - gdLargePBeta m (1 + p) η))) := by rfl
/-- Nonnegativity of `gdDPDeltaWithoutInterp`. -/
theorem gdDPDeltaWithoutInterp_nonneg {d : ℕ} (n : ℕ) (hd : 1 ≤ d) {α p K₁ K₂ B m K D η σ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hp0 : 0 < p) (hp : p < min (1 / 2) (α - 1))
    (hK₁ : 0 < K₁) (hm : 0 < m) (hmK : m ≤ K₁) (hK₂ : 0 ≤ K₂) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hD : 0 ≤ D) (hη0 : 0 < η) (hη : η < min (m / K₁ ^ 2) (1 / m)) (hσ : 0 < σ) (k : ℕ) :
    0 ≤ gdDPDeltaWithoutInterp d n α p K₁ K₂ B m K D η σ k := by
  have hp1 := (lt_min_iff.mp hp).1; have hp2 := (lt_min_iff.mp hp).2
  rw [gdDPDeltaWithoutInterp_def]; exact dpDelta_nonneg_aux n hd hα1 hα2 hp0 hp hK₁ hm hmK hK hη0
    hη hσ (gdGammaWithoutInterpConst_nonneg d (p := p) (zero_lt_one.trans hα1) (by linarith) hm hmK
      hK₂ hB hK hD hη0.le hσ (by linarith)) k
private lemma sqrt_rpow_eq_local {x p : ℝ} (hx : 0 ≤ x) : Real.sqrt (x ^ p) = x ^ (p / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; congr 1; ring
private lemma sqrt_add_le_local {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
    nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]⟩
private lemma two_factor_lyapunovV_ratio_le_radius {d : ℕ} (θhat : EuclideanSpace ℝ (Fin d))
    {p C₆ C₇ s : ℝ} (hp0 : 0 < p) (hC₆ : 0 ≤ C₆) (hC₇ : 0 ≤ C₇) (hs0 : 0 ≤ s)
    (θ : EuclideanSpace ℝ (Fin d)) :
    (C₆ * ‖θ - θhat‖ ^ p + C₇) * ((1 + ‖θ - θhat‖) + s) ≤
      (C₆ + C₇) * (2 + s) * lyapunovV θhat (1 + p) θ := by
  set r : ℝ := ‖θ - θhat‖; have hr0 : 0 ≤ r := norm_nonneg _
  have hV1 := one_le_lyapunovV θhat (by linarith : 0 ≤ 1 + p) θ
  rcases le_or_gt r 1 with hr1 | hr1
  · exact (mul_le_mul (by nlinarith [Real.rpow_le_one hr0 hr1 hp0.le]) (by linarith)
      (by positivity) (by positivity)).trans
      (le_mul_of_one_le_right (mul_nonneg (add_nonneg hC₆ hC₇) (by positivity)) hV1)
  · have hr_v := norm_sub_rpow_le_lyapunovV θhat (by linarith : 0 ≤ 1 + p) θ
    have hrp_le := (Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith : p ≤ 1 + p)).trans hr_v
    have hr_le : r ≤ lyapunovV θhat (1 + p) θ := by simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith : (1 : ℝ) ≤ 1 + p)).trans hr_v
    have hr_mul : r ^ p * r = r ^ (1 + p) := by
      nth_rw 2 [← Real.rpow_one r]; rw [← Real.rpow_add (zero_lt_one.trans hr1), add_comm]
    calc (C₆ * r ^ p + C₇) * ((1 + r) + s)
        = C₆ * (1 + s) * r ^ p + C₆ * r ^ (1 + p) + C₇ * r + C₇ * (1 + s) * 1 := by
          rw [← hr_mul]; ring
      _ ≤ C₆ * (1 + s) * lyapunovV θhat (1 + p) θ + C₆ * lyapunovV θhat (1 + p) θ +
            C₇ * lyapunovV θhat (1 + p) θ + C₇ * (1 + s) * lyapunovV θhat (1 + p) θ := by gcongr
      _ = (C₆ + C₇) * (2 + s) * lyapunovV θhat (1 + p) θ := by ring
private lemma gdKernel_subordinator_weightedTVDist_le {X : Type*} {n d : ℕ} (hd : 1 ≤ d)
    (f : EuclideanSpace ℝ (Fin d) → X → ℝ) (hf : ∀ x : X, Differentiable ℝ (fun θ ↦ f θ x))
    (X_n Xhat_n : Fin n → X) (θstar θ : EuclideanSpace ℝ (Fin d))
    {η α p σ a R₁ c₀ b c : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hp0 : 0 < p) (hp_half : p < 1 / 2)
    (hσ : 0 < σ) (ha : 0 ≤ a) (hR₁ : 0 ≤ R₁) (hc₀ : 0 ≤ c₀)
    (hT : ‖gdDrift f X_n η θ - gdDrift f Xhat_n η θ‖ ≤ a * σ)
    (hM₁ : ∀ φ > 0, ∫ y, lyapunovV θstar p y ^ 2 ∂(mvnStep σ (gdDrift f X_n η θ) φ) ≤
      R₁ + φ ^ p * c₀)
    (hM₂ : ∀ φ > 0, ∫ y, lyapunovV θstar p y ^ 2 ∂(mvnStep σ (gdDrift f Xhat_n η θ) φ) ≤
      R₁ + φ ^ p * c₀) (hsR₁ : Real.sqrt R₁ ≤ b) (hsc₀ : Real.sqrt c₀ ≤ c) :
    weightedTVDist (lyapunovV θstar p) (gdKernel f hf X_n η σ α θ)
        (gdKernel f hf Xhat_n η σ α θ) ≤
      (2 * a * b) * ((2 / Real.sqrt Real.pi) * Real.Gamma (1 + 1 / α)) +
        (2 * a * c) * (Real.Gamma ((1 + α - p) / α) / Real.Gamma ((3 - p) / 2)) := by
  have hα0 := zero_lt_one.trans hα1; set T₁ := gdDrift f X_n η; set T₂ := gdDrift f Xhat_n η
  set A₀ : ℝ := 2 * a * b; set B₀ : ℝ := 2 * a * c
  let Fsub : ℝ → ℝ := fun φ ↦ Real.sqrt (2 * (∫ y, lyapunovV θstar p y ^ 2 ∂(mvnStep σ (T₁ θ) φ) +
      ∫ y, lyapunovV θstar p y ^ 2 ∂(mvnStep σ (T₂ θ) φ)) *
    (klDiv (mvnStep σ (T₁ θ) φ) (mvnStep σ (T₂ θ) φ)).toReal)
  have hpt : ∀ φ > 0, Fsub φ ≤ A₀ * φ ^ (-(1 / 2 : ℝ)) + B₀ * φ ^ ((p - 1) / 2) := fun φ hφ ↦ by
    have hkl : (klDiv (mvnStep σ (T₁ θ) φ) (mvnStep σ (T₂ θ) φ)).toReal ≤
        (a / (2 * Real.sqrt φ)) ^ 2 := by
      rw [toReal_klDiv_mvnStep hσ hφ]; refine (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hT 2) (by positivity)).trans_eq ?_
      rw [div_pow, mul_pow 2, Real.sq_sqrt hφ.le]; field_simp [hσ.ne', hφ.ne']; ring
    have hprod := mul_le_mul (by linarith [hM₁ φ hφ, hM₂ φ hφ] :
      2 * (∫ y, lyapunovV θstar p y ^ 2 ∂(mvnStep σ (T₁ θ) φ) +
        ∫ y, lyapunovV θstar p y ^ 2 ∂(mvnStep σ (T₂ θ) φ)) ≤ 4 * (R₁ + φ ^ p * c₀))
      hkl ENNReal.toReal_nonneg (by positivity)
    have hstep1 : Fsub φ ≤ a * φ ^ (-(1 / 2 : ℝ)) * Real.sqrt (R₁ + φ ^ p * c₀) :=
      (Real.sqrt_le_sqrt hprod).trans_eq (by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_four, show (4 : ℝ) = 2 ^ 2 by
          norm_num, Real.sqrt_sq zero_le_two, Real.sqrt_sq (by positivity), ← show
          (Real.sqrt φ)⁻¹ = φ ^ (-(1 / 2 : ℝ)) by rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hφ.le]]
        field_simp [(Real.sqrt_pos.mpr hφ).ne'])
    have h2x : Fsub φ ≤ 2 * a * φ ^ (-(1 / 2 : ℝ)) * Real.sqrt (R₁ + φ ^ p * c₀) := by
      linarith [show 0 ≤ a * φ ^ (-(1 / 2 : ℝ)) * Real.sqrt (R₁ + φ ^ p * c₀) by positivity]
    have hsqrt_M : Real.sqrt (R₁ + φ ^ p * c₀) ≤ b + φ ^ (p / 2) * c := by
      have h1 := sqrt_add_le_local hR₁ (mul_nonneg (Real.rpow_nonneg hφ.le p) hc₀)
      rw [Real.sqrt_mul (Real.rpow_nonneg hφ.le p), sqrt_rpow_eq_local hφ.le] at h1
      nlinarith [Real.rpow_nonneg hφ.le (p / 2)]
    refine (h2x.trans (mul_le_mul_of_nonneg_left hsqrt_M (by positivity))).trans_eq ?_
    rw [← show φ ^ (-(1 / 2 : ℝ)) * φ ^ (p / 2) = φ ^ ((p - 1) / 2) by
      rw [← Real.rpow_add hφ]; congr 1; ring]; dsimp only [A₀, B₀]; ring
  have heq_dom : (fun φ ↦ (A₀ * φ ^ (-(1 / 2 : ℝ)) + B₀ * φ ^ ((p - 1) / 2)) *
        stableSubDensity α 1 φ) = fun φ ↦ A₀ * (φ ^ (-(1 / 2 : ℝ)) * stableSubDensity α 1 φ) +
        B₀ * (φ ^ ((p - 1) / 2) * stableSubDensity α 1 φ) := funext fun _ ↦ by ring
  have hi1 := (integrableOn_rpow_neg_stableSubDensity hα0 hα2 one_pos
    (by norm_num : (0 : ℝ) < 1 / 2)).const_mul A₀
  have hi2 : IntegrableOn (fun φ ↦ B₀ * (φ ^ ((p - 1) / 2) * stableSubDensity α 1 φ)) (Ioi 0)
      volume := by rw [show (p - 1) / 2 = -((1 - p) / 2) by ring]; exact
        (integrableOn_rpow_neg_stableSubDensity hα0 hα2 one_pos (by linarith)).const_mul B₀
  have hdom_int : IntegrableOn (fun φ ↦ (A₀ * φ ^ (-(1 / 2 : ℝ)) + B₀ * φ ^ ((p - 1) / 2)) *
      stableSubDensity α 1 φ) (Ioi (0 : ℝ)) volume := heq_dom ▸ hi1.add hi2
  have hm_mvn : ∀ m, Measurable (fun φ ↦ ∫ y, lyapunovV θstar p y ^ 2 ∂(mvnStep σ m φ)) :=
    fun m ↦ ((measurable_lyapunovV θstar p).pow_const 2).stronglyMeasurable.integral_kernel
      (κ := ⟨mvnStep σ m, measurable_mvnStep σ m⟩).measurable
  have hm_alt : Measurable (fun φ : ℝ ↦ Real.sqrt (2 *
      (∫ y, lyapunovV θstar p y ^ 2 ∂(mvnStep σ (T₁ θ) φ) +
        ∫ y, lyapunovV θstar p y ^ 2 ∂(mvnStep σ (T₂ θ) φ)) *
      (‖T₁ θ - T₂ θ‖ ^ 2 / (4 * φ * σ ^ 2))) * stableSubDensity α 1 φ) :=
    ((((hm_mvn (T₁ θ)).add (hm_mvn (T₂ θ))).const_mul 2).mul (by fun_prop)).sqrt.mul
      (measurable_stableSubDensity α 1)
  have hRHS_int : IntegrableOn (fun φ ↦ Fsub φ * stableSubDensity α 1 φ) (Ioi 0) volume :=
    hdom_int.mono' (hm_alt.aestronglyMeasurable.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with φ hφ
      dsimp only [Fsub]; rw [toReal_klDiv_mvnStep hσ hφ])) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with φ hφ
      rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (stableSubDensity_nonneg α 1 φ))]
      exact mul_le_mul_of_nonneg_right (hpt φ hφ) (stableSubDensity_nonneg α 1 φ))
  have hint_V (Y_n : Fin n → X) : Integrable (lyapunovV θstar p) (gdKernel f hf Y_n η σ α θ) := by
    rw [gdKernel_apply, ← stepKernel_apply (gdDrift f Y_n η) (measurable_gdDrift f hf Y_n η)
      (scaledNoiseLaw d α σ) θ]
    exact integrable_lyapunovV_stepKernel_small_p hd _ _ θstar hα0 hα2.le hp0.le (by linarith)
      (by linarith) θ
  have hm_sq := fun m {φ : ℝ} (hφ : 0 < φ) ↦
    (integrable_and_integral_sq_lyapunovV_mvnStep_le hd θstar m hσ hφ hp0.le hp_half.le).1
  refine (lem_v_norm_cond f hf X_n Xhat_n (measurable_lyapunovV θstar p)
    (one_le_lyapunovV θstar hp0.le) hα1 hα2 hσ θ (hint_V X_n) (hint_V Xhat_n)
    (fun _ hφ ↦ hm_sq (T₁ θ) hφ) (fun _ hφ ↦ hm_sq (T₂ θ) hφ) hRHS_int).trans
      ((setIntegral_mono_on hRHS_int hdom_int measurableSet_Ioi fun φ hφ ↦
        mul_le_mul_of_nonneg_right (hpt φ hφ) (stableSubDensity_nonneg α 1 φ)).trans_eq ?_)
  rw [heq_dom, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    integral_neg_half_stableSubDensity hα0 hα2,
    integral_sub_half_stableSubDensity hα0 hα2 ⟨hp0, by linarith⟩]
/-- One-step $V_p$-norm kernel sensitivity bound (Lemma 11) without
assuming `HasUniversalStablePoint`. -/
theorem lem_gamma_gd_withoutasmp {X : Type*} [PseudoMetricSpace X] {n d : ℕ} (hd : 1 ≤ d)
    (hn : 1 ≤ n) {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {K₁ K₂ B m K D η σ α p : ℝ}
    (hf1 : IsPseudoLipschitzGrad f K₁ K₂) (hf2 : IsDissipativeLoss f B m K) (hD0 : 0 ≤ D)
    (hD : ∀ x x' : X, dist x x' ≤ D) (hα1 : 1 < α) (hα2 : α < 2) (hp0 : 0 < p)
    (hp_lt : p < min (1 / 2) (α - 1)) (hη : 0 < η) (hσ : 0 < σ) {X_n Xhat_n : Fin n → X}
    (hadj : AdjacentDatasets X_n Xhat_n) {θstar θhatstar : EuclideanSpace ℝ (Fin d)}
    (hθ : gradient (fun θ ↦ ermLoss f θ X_n) θstar = 0)
    (hθhat : gradient (fun θ ↦ ermLoss f θ Xhat_n) θhatstar = 0) (θ : EuclideanSpace ℝ (Fin d)) :
    weightedTVDist (lyapunovV θstar p) (gdKernel f hf1.differentiable X_n η σ α θ)
        (gdKernel f hf1.differentiable Xhat_n η σ α θ) /
      lyapunovV θhatstar (1 + p) θ ≤ gdGammaWithoutInterpConst d α p K₁ K₂ B m K D η σ / n := by
  obtain ⟨i₀, hi₀⟩ := (adjacentDatasets_iff X_n Xhat_n).mp hadj
  have : Nonempty X := ⟨X_n i₀⟩; have hmK := pseudoLipschitz_m_le_K1 hd hf1 hf2
  have hα0 := zero_lt_one.trans hα1; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp_half := (lt_min_iff.mp hp_lt).1; have hp_α1 := (lt_min_iff.mp hp_lt).2
  have hK₂_pos := hf1.k2_pos; have hK_nn := hf2.k_nonneg
  have herm_X : ermGrad f θstar X_n = 0 := by rwa [← gradient_ermLoss hf1.differentiable]
  have herm_Xhat : ermGrad f θhatstar Xhat_n = 0 := by rwa [← gradient_ermLoss hf1.differentiable]
  obtain ⟨hθ_bd, hθhat_bd⟩ := lem_nonconvex_minimizer hn hf2 hθ hθhat
  change ‖θstar‖ ≤ gdStationaryRadius B m K at hθ_bd
  change ‖θhatstar‖ ≤ gdStationaryRadius B m K at hθhat_bd
  have hC_hat_nn := gdStationaryRadius_nonneg hf2.b_nonneg hf2.m_pos (K := K)
  set Sθ : ℝ := (1 + ‖θ - θhatstar‖) + gdStationaryRadius B m K
  set a : ℝ := (2 * K₂ * D * η / (n * σ)) * Sθ
  have hT_bd : ‖gdDrift f X_n η θ - gdDrift f Xhat_n η θ‖ ≤ a * σ := by
    have hsub : gdDrift f X_n η θ - gdDrift f Xhat_n η θ = (η * (n : ℝ)⁻¹) •
        (gradient (fun w ↦ f w (Xhat_n i₀)) θ - gradient (fun w ↦ f w (X_n i₀)) θ) := by
      rw [gdDrift_def, gdDrift_def, sub_sub_sub_cancel_left, ← smul_sub, ermGrad_def, ermGrad_def,
        ← smul_sub, smul_smul, ← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
      · intro i _ hi; simp [hi₀ i hi]
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    have hlip := hf1.norm_gradient_sub_le θ θ (Xhat_n i₀) (X_n i₀)
    rw [sub_self, norm_zero, mul_zero, zero_add] at hlip
    have hg_bd := hlip.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hD _ _) hK₂_pos.le)
      (by linarith [norm_nonneg θ] : ‖θ‖ + ‖θ‖ + 1 ≤ 2 * ‖θ‖ + 2) (by positivity) (by positivity))
    have hθ_le : ‖θ‖ ≤ ‖θ - θhatstar‖ + ‖θhatstar‖ := by
      simpa only [sub_add_cancel] using norm_add_le (θ - θhatstar) θhatstar
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hg_bd (by positivity)).trans ?_
    rw [show η * (n : ℝ)⁻¹ * (K₂ * D * (2 * ‖θ‖ + 2)) = (2 * K₂ * D * η / (n * σ) * (1 + ‖θ‖)) * σ
      by field_simp [hn_pos.ne', hσ.ne']; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by dsimp [Sθ]; linarith)
      (by positivity)) hσ.le
  set qη : ℝ := 1 - 2 * η * m + η ^ 2 * K₁ ^ 2
  have hqη_nn := one_sub_two_mul_add_sq_nonneg (η := η) hmK hf2.m_pos.le
  set M_q : ℝ := max 1 (qη ^ (p / 2)); have hMq_ge1 : 1 ≤ M_q := le_max_left _ _
  have hqp_le_Mq : qη ^ p ≤ M_q ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hqη_nn _) (le_max_right 1 (qη ^ (p / 2))) 2
    rwa [← Real.rpow_natCast (qη ^ (p / 2)) 2, ← Real.rpow_mul hqη_nn,
      show (p / 2) * (2 : ℕ) = p by push_cast; ring] at hsq
  have hhat_diff : ‖θhatstar - θstar‖ ^ (2 * p) ≤ 2 * gdStationaryRadius B m K ^ (2 * p) := by
    have h2p := (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 2 * p ≤ 1)).trans_eq
      (Real.rpow_one 2)
    refine ((Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le θhatstar θstar).trans
      (by linarith : ‖θhatstar‖ + ‖θstar‖ ≤ 2 * gdStationaryRadius B m K)) (by positivity)).trans
      ?_).trans (mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hC_hat_nn _))
    rw [Real.mul_rpow zero_le_two hC_hat_nn]
  have htri_rpow (u v : EuclideanSpace ℝ (Fin d)) :
      ‖u - v‖ ^ (2 * p) ≤ ‖u - θhatstar‖ ^ (2 * p) + ‖θhatstar - v‖ ^ (2 * p) :=
    (Real.rpow_le_rpow (norm_nonneg _) (by simpa only [sub_add_sub_cancel] using
      (norm_add_le (u - θhatstar) (θhatstar - v))) (by positivity)).trans
      (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) (by positivity) (by linarith))
  have hdr_all : ∀ {Y_n : Fin n → X} {c : EuclideanSpace ℝ (Fin d)}, ermGrad f c Y_n = 0 →
      ‖gdDrift f Y_n η θ - c‖ ^ (2 * p) ≤ qη ^ p * ‖θ - c‖ ^ (2 * p) + (2 * η * K) ^ p :=
    fun {Y_n c} hc ↦ by
      simpa only [mul_div_cancel_left₀ p two_ne_zero, minibatchDrift_univ] using
        norm_sub_minibatchDrift_rpow_le (⟨⟨0, hn⟩, Finset.mem_univ _⟩ :
          (Finset.univ : Finset (Fin n)).Nonempty) hmK hf1 hf2 (by simpa using hc) hη.le
          (by linarith : 0 < 2 * p) (by linarith) θ
  have hdr_T₁ : ‖gdDrift f X_n η θ - θstar‖ ^ (2 * p) ≤ qη ^ p * ‖θ - θhatstar‖ ^ (2 * p) +
      (2 * η * K) ^ p + 2 * M_q ^ 2 * gdStationaryRadius B m K ^ (2 * p) := by
    have h3 : qη ^ p * ‖θhatstar - θstar‖ ^ (2 * p) ≤
        2 * M_q ^ 2 * gdStationaryRadius B m K ^ (2 * p) :=
      (mul_le_mul_of_nonneg_left hhat_diff (Real.rpow_nonneg hqη_nn _)).trans
        ((mul_le_mul_of_nonneg_right hqp_le_Mq (by positivity)).trans_eq (by ring))
    nlinarith [hdr_all herm_X, htri_rpow θ θstar, Real.rpow_nonneg hqη_nn p]
  have hdr_T₂ : ‖gdDrift f Xhat_n η θ - θstar‖ ^ (2 * p) ≤ qη ^ p * ‖θ - θhatstar‖ ^ (2 * p) +
      (2 * η * K) ^ p + 2 * M_q ^ 2 * gdStationaryRadius B m K ^ (2 * p) := by
    nlinarith [hdr_all herm_Xhat, htri_rpow (gdDrift f Xhat_n η θ) θstar,
      show 1 ≤ M_q ^ 2 by nlinarith, Real.rpow_nonneg hC_hat_nn (2 * p)]
  set R₁ : ℝ := 1 + qη ^ p * ‖θ - θhatstar‖ ^ (2 * p) + (2 * η * K) ^ p +
    2 * M_q ^ 2 * gdStationaryRadius B m K ^ (2 * p)
  set c₀ : ℝ := 2 ^ p * σ ^ (2 * p) * gaussMomentConst d p
  set b : ℝ := Real.sqrt 2 + qη ^ (p / 2) * ‖θ - θhatstar‖ ^ p + (2 * η * K) ^ (p / 2) +
    Real.sqrt 2 * M_q * gdStationaryRadius B m K ^ p
  set c : ℝ := Real.sqrt 2 * σ ^ p * Real.sqrt (gaussMomentConst d p)
  have := gaussMomentConst_pos hd (by linarith [(Nat.cast_pos.mpr hd : (0 : ℝ) < d)] :
    -(d : ℝ) / 2 < p)
  have hsR₁ : Real.sqrt R₁ ≤ b := by
    have ha' : 0 ≤ qη ^ p * ‖θ - θhatstar‖ ^ (2 * p) := by positivity
    have hb' : 0 ≤ (2 * η * K) ^ p := by positivity
    have hc' : 0 ≤ 2 * M_q ^ 2 * gdStationaryRadius B m K ^ (2 * p) := by positivity
    have h4 : Real.sqrt R₁ ≤ Real.sqrt 1 + Real.sqrt (qη ^ p * ‖θ - θhatstar‖ ^ (2 * p)) +
        Real.sqrt ((2 * η * K) ^ p) +
        Real.sqrt (2 * M_q ^ 2 * gdStationaryRadius B m K ^ (2 * p)) := by
      dsimp only [R₁]; linarith [sqrt_add_le_local (add_nonneg (add_nonneg zero_le_one ha') hb')
        hc', sqrt_add_le_local (add_nonneg zero_le_one ha') hb', sqrt_add_le_local zero_le_one ha']
    have hs2 : Real.sqrt (qη ^ p * ‖θ - θhatstar‖ ^ (2 * p)) = qη ^ (p / 2) * ‖θ - θhatstar‖ ^ p :=
      by rw [Real.sqrt_mul (Real.rpow_nonneg hqη_nn p), sqrt_rpow_eq_local hqη_nn,
          sqrt_rpow_eq_local (norm_nonneg _), mul_div_cancel_left₀ p two_ne_zero]
    have hs5 : Real.sqrt (2 * M_q ^ 2 * gdStationaryRadius B m K ^ (2 * p)) =
        Real.sqrt 2 * M_q * gdStationaryRadius B m K ^ p := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two,
        Real.sqrt_sq (le_trans zero_le_one hMq_ge1), sqrt_rpow_eq_local hC_hat_nn,
        mul_div_cancel_left₀ p two_ne_zero]
    rw [Real.sqrt_one, hs2, sqrt_rpow_eq_local (by positivity : 0 ≤ 2 * η * K), hs5] at h4
    dsimp [b]; linarith [Real.sqrt_one ▸ Real.sqrt_le_sqrt one_le_two]
  have hsc₀ : Real.sqrt c₀ ≤ c := by
    dsimp [c₀, c]; rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      sqrt_rpow_eq_local two_pos.le, sqrt_rpow_eq_local hσ.le, mul_div_cancel_left₀ p two_ne_zero]
    have := Real.sqrt_eq_rpow 2 ▸ Real.rpow_le_rpow_of_exponent_le one_le_two
      (by linarith : p / 2 ≤ 1 / 2); gcongr
  have hw := gdKernel_subordinator_weightedTVDist_le hd f hf1.differentiable X_n Xhat_n θstar θ
    hα1 hα2 hp0 hp_half hσ (by dsimp [a, Sθ]; positivity) (by dsimp [R₁]; positivity)
    (by dsimp [c₀]; positivity) hT_bd
    (fun φ hφ ↦ (integrable_and_integral_sq_lyapunovV_mvnStep_le hd θstar _ hσ hφ hp0.le
      hp_half.le).2.trans (by dsimp [R₁, c₀]; linarith))
    (fun φ hφ ↦ (integrable_and_integral_sq_lyapunovV_mvnStep_le hd θstar _ hσ hφ hp0.le
      hp_half.le).2.trans (by dsimp [R₁, c₀]; linarith)) hsR₁ hsc₀
  have hmatch : (2 * a * b) * ((2 / Real.sqrt Real.pi) * Real.Gamma (1 + 1 / α)) +
      (2 * a * c) * (Real.Gamma ((1 + α - p) / α) / Real.Gamma ((3 - p) / 2)) =
      (gdGammaC6 α p K₁ K₂ m D η σ / n * ‖θ - θhatstar‖ ^ p +
        gdGammaWithoutInterpC7 d α p K₁ K₂ B m K D η σ / n) * Sθ := by
    rw [gdGammaC6_def, gdGammaWithoutInterpC7_def, gdGammaC7_def]
    dsimp only [a, b, c, M_q, qη]; field_simp [hn_pos.ne', hσ.ne']; ring
  have hC6_nn := div_nonneg (gdGammaC6_nonneg_local (p := p) hα0 hf2.m_pos.le hmK hK₂_pos.le
    hD0 hη.le hσ) hn_pos.le
  have hC7_nn : 0 ≤ gdGammaWithoutInterpC7 d α p K₁ K₂ B m K D η σ / n := by
    have := Real.Gamma_pos_of_pos (by positivity : 0 < 1 + 1 / α)
    have := Real.Gamma_pos_of_pos (div_pos (by linarith) hα0 : 0 < (1 + α - p) / α)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < (3 - p) / 2)
    rw [gdGammaWithoutInterpC7_def, gdGammaC7_def]; positivity
  rw [div_le_iff₀ (lyapunovV_pos θhatstar (1 + p) θ)]
  refine (hw.trans_eq hmatch).trans ((two_factor_lyapunovV_ratio_le_radius θhatstar hp0 hC6_nn
    hC7_nn hC_hat_nn θ).trans_eq (by rw [gdGammaWithoutInterpConst_def]; ring))
/-- Existence of a bounded ERM stationary point $\nabla F(\theta_\star, X_n) = 0$ with
$\|\theta_\star\| \le \hat{C}$ for every dataset $X_n$. -/
theorem exists_ermGrad_eq_zero {X : Type*} [PseudoMetricSpace X] {n d : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {K₁ K₂ B m K : ℝ}
    (hf1 : IsPseudoLipschitzGrad f K₁ K₂) (hf2 : IsDissipativeLoss f B m K) (X_n : Fin n → X) :
    ∃ θstar : EuclideanSpace ℝ (Fin d),
      gradient (fun θ ↦ ermLoss f θ X_n) θstar = 0 ∧ ‖θstar‖ ≤ gdStationaryRadius B m K := by
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦ ermLoss f θ X_n
  have hg : Differentiable ℝ g := fun θ ↦ by
    rw [show g = fun w ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f w (X_n i) from funext fun w ↦ ermLoss_def f w _]
    exact ((Differentiable.fun_sum fun i _ ↦ hf1.differentiable (X_n i)).const_mul
      _).differentiableAt
  have hg_grad : ∀ w, gradient g w = ermGrad f w X_n := fun w ↦
    gradient_ermLoss hf1.differentiable w X_n
  have hnorm0 : ‖ermGrad f 0 X_n‖ ≤ B := by
    rw [ermGrad_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
      hf2.norm_gradient_zero_le (X_n i))) (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']
  have hcont_grad : Continuous (gradient g) := LipschitzWith.continuous (K := ⟨K₁, hf1.k1_pos.le⟩)
    (LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ by
      rw [dist_eq_norm, hg_grad, hg_grad, ← minibatchGrad_univ, ← minibatchGrad_univ]
      exact norm_minibatchGrad_sub_le huniv hf1 θ₁ θ₂)
  set M : ℝ := K + B + m + K₁; let R₀ : ℝ := max 1 (2 * M / m + 1)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall 0 R₀ :=
    Metric.mem_closedBall_self (by positivity)
  obtain ⟨θstar, _, hθstar_min⟩ :=
    (isCompact_closedBall 0 R₀).exists_isMinOn ⟨0, h0_mem⟩ hg.continuous.continuousOn
  have hmin : IsLocalMin g θstar := Eventually.of_forall fun θ ↦ by
    by_cases hball : ‖θ‖ ≤ R₀
    · exact hθstar_min (by simpa only [Metric.mem_closedBall, dist_zero_right] using hball)
    · have hθR := not_le.mp hball; set R : ℝ := ‖θ‖
      have hR_pos : 0 < R := zero_lt_one.trans (lt_of_le_of_lt (le_max_left _ _) hθR)
      set u : EuclideanSpace ℝ (Fin d) := R⁻¹ • θ
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_cancel₀ hR_pos.ne']
      have hRu : R • u = θ := by rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
      let dray : ℝ → ℝ := fun t ↦ ⟪gradient g (t • u), u⟫
      have hray_d : ∀ t : ℝ, HasDerivAt (fun s ↦ g (s • u)) (dray t) t := fun t ↦ by
        have hl : HasDerivAt (fun s : ℝ ↦ s • u) u t := by
          simpa using (hasDerivAt_id t).smul_const u
        simpa only [dray, Function.comp_def, ← inner_gradient_left] using
          (hg (t • u)).hasFDerivAt.comp_hasDerivAt t hl
      have hdray_c : Continuous dray :=
        (hcont_grad.comp (continuous_id.smul continuous_const)).inner continuous_const
      have hdray_lb : ∀ t ∈ Icc 0 R, m * t - M ≤ dray t := fun t ht ↦ by
        dsimp only [dray]; rw [hg_grad]; rcases lt_or_ge t 1 with ht1 | ht1
        · have h1 := norm_minibatchGrad_sub_le (X_n := X_n) huniv hf1 (t • u) 0
          rw [minibatchGrad_univ, minibatchGrad_univ, sub_zero, norm_smul,
            Real.norm_of_nonneg ht.1, hu, mul_one] at h1
          have h2 := (norm_sub_norm_le (ermGrad f (t • u) X_n) (ermGrad f 0 X_n)).trans h1
          have hcs := neg_le_of_abs_le ((abs_real_inner_le_norm (ermGrad f (t • u) X_n) u).trans_eq
            (by rw [hu, mul_one]))
          nlinarith [hf2.m_pos, hf2.k_nonneg, hf1.k1_pos]
        · have hdiss := dissipative_minibatchGrad (X_n := X_n) huniv hf2 (t • u) 0
          rw [minibatchGrad_univ, minibatchGrad_univ, sub_zero, norm_smul,
            Real.norm_of_nonneg (zero_le_one.trans ht1), hu, mul_one] at hdiss
          have hsp : t * ⟪ermGrad f (t • u) X_n, u⟫ =
              ⟪ermGrad f (t • u) X_n - ermGrad f 0 X_n, t • u⟫ + t * ⟪ermGrad f 0 X_n, u⟫ := by
            rw [inner_sub_left, real_inner_smul_right _ u, real_inner_smul_right _ u]; ring
          have hcs := neg_le_of_abs_le ((abs_real_inner_le_norm (ermGrad f 0 X_n) u).trans_eq
            (by rw [hu, mul_one]))
          nlinarith [hf2.m_pos, hf2.k_nonneg, hf1.k1_pos]
      have hF_d : ∀ t : ℝ, HasDerivAt (fun s ↦ (m / 2) * s ^ 2 - M * s) (m * t - M) t := fun t ↦ by
        have h := ((hasDerivAt_pow 2 t).const_mul (m / 2)).sub ((hasDerivAt_id t).const_mul M)
        exact (show (fun s : ℝ ↦ (m / 2) * s ^ 2 - M * s) = _ from rfl) ▸
          (show m * t - M = m / 2 * ((2 : ℕ) * t ^ (2 - 1)) - M * 1 by push_cast; ring) ▸ h
      have hlin_int : IntervalIntegrable (fun t ↦ m * t - M) volume 0 R :=
        ((continuous_const.mul continuous_id).sub continuous_const).intervalIntegrable 0 R
      have hftc_g : g θ - g 0 = ∫ t in (0 : ℝ)..R, dray t := by
        simpa only [zero_smul, hRu] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ hray_d t) (hdray_c.intervalIntegrable 0 R)).symm
      have hftc_F : (m / 2) * R ^ 2 - M * R = ∫ t in (0 : ℝ)..R, (m * t - M) := by
        simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_d t)
          hlin_int).symm
      have hint_le := intervalIntegral.integral_mono_on (μ := volume) hR_pos.le hlin_int
        (hdray_c.intervalIntegrable 0 R) hdray_lb
      have hMR := (div_lt_iff₀ hf2.m_pos).mp
        (by linarith [lt_of_le_of_lt (le_max_right _ _) hθR] : 2 * M / m < R - 1)
      exact (hθstar_min h0_mem).trans (by nlinarith [hftc_g, hftc_F, hint_le, hf2.m_pos])
  have hgrad0 : gradient g θstar = 0 := by rw [gradient, hmin.fderiv_eq_zero, map_zero]
  refine ⟨θstar, hgrad0, ?_⟩; rw [gradient_ermLoss hf1.differentiable] at hgrad0
  exact norm_le_of_ermGrad_eq_zero hn hf2 hgrad0
/-- $(0, \delta)$-DP of $k$-step noisy GD **without** `HasUniversalStablePoint`, under
`IsPseudoLipschitzGrad`, `IsDissipativeLoss`, bounded diameter `D`,
$\eta < \min(m / (2 K_1^2), 1 / m, 1)$, and uniform initial $(1 + p)$-moment bound on
`Metric.closedBall 0 (gdStationaryRadius B m K)`. -/
theorem thm_dp_gd_withoutasmp {X : Type*} [PseudoMetricSpace X] {n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {α p K₁ K₂ B m K D η σ : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hp0 : 0 < p)
    (hp : p < min (1 / 2) (α - 1)) (hη0 : 0 < η) (hη : η < min (m / (2 * K₁ ^ 2)) (min (1 / m) 1))
    (hσ : 0 < σ) (hD0 : 0 ≤ D) (hD : ∀ x x' : X, dist x x' ≤ D)
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} (hf1 : IsPseudoLipschitzGrad f K₁ K₂)
    (hf2 : IsDissipativeLoss f B m K) (p₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure p₀] (hp₀ : ∀ θhat : EuclideanSpace ℝ (Fin d),
      ‖θhat‖ ≤ gdStationaryRadius B m K → Integrable (lyapunovV θhat (1 + p)) p₀ ∧
        ∫ θ, lyapunovV θhat (1 + p) θ ∂p₀ ≤
          gdLargePDriftConst d α σ η m K (1 + p) / (1 - gdLargePBeta m (1 + p) η)) (k : ℕ) :
    InformationTheory.IsDifferentiallyPrivate
      (fun X_n : Fin n → X ↦ iterLaw (gdKernel f hf1.differentiable X_n η σ α) p₀ k)
      0 (gdDPDeltaWithoutInterp d n α p K₁ K₂ B m K D η σ k) := by
  have hα0 := zero_lt_one.trans hα1; have hp_half := (lt_min_iff.mp hp).1
  have hp_α1 := (lt_min_iff.mp hp).2; have hη_k1 := (lt_min_iff.mp hη).1
  have hη_m := (lt_min_iff.mp (lt_min_iff.mp hη).2).1
  have hη_erg : η < min (m / K₁ ^ 2) (1 / m) := lt_min (hη_k1.trans (div_lt_div_of_pos_left
    hf2.m_pos (sq_pos_of_pos hf1.k1_pos) (by linarith [sq_pos_of_pos hf1.k1_pos]))) hη_m
  by_cases hX : Nonempty X
  · have hmK := pseudoLipschitz_m_le_K1 hd hf1 hf2
    refine (prop_tv_dp _ (gdDPDeltaWithoutInterp_nonneg n hd hα1 hα2 hp0 hp hf1.k1_pos hf2.m_pos
      hmK hf1.k2_pos.le hf2.b_nonneg hf2.k_nonneg hD0 hη0 hη_erg hσ k)).mp fun X_n Xhat_n hadj ↦ ?_
    obtain ⟨θstar, hθ_grad, hθ_norm⟩ := exists_ermGrad_eq_zero hn hf1 hf2 X_n
    obtain ⟨θhatstar, hθhat_grad, hθhat_norm⟩ := exists_ermGrad_eq_zero hn hf1 hf2 Xhat_n
    have herm_X : ermGrad f θstar X_n = 0 := by rwa [← gradient_ermLoss hf1.differentiable]
    have herm_Xhat : ermGrad f θhatstar Xhat_n = 0 := by rwa [← gradient_ermLoss hf1.differentiable]
    obtain ⟨π, ⟨_, _, hErg⟩, _⟩ := gdKernel_ergodic_of_ermGrad_eq_zero hd hn hf1 hf2 herm_X hα0
      hα2.le hσ hp0 (by linarith) (by linarith) hη0 hη_erg
    obtain ⟨hp₀_int, hp₀_le⟩ := hp₀ θhatstar hθhat_norm
    refine (paperTV_iterLaw_le_of_perturb hd hα1 hα2 hp0 hp hf2.m_pos hf2.k_nonneg hη0 hη_m hσ
      (gdGammaWithoutInterpConst_nonneg d (p := p) hα0 (by linarith) hf2.m_pos hmK hf1.k2_pos.le
        hf2.b_nonneg hf2.k_nonneg hD0 hη0.le hσ (by linarith)) hErg
      (fun θ ↦ lem_erg_new_p2_stationary hd hn hα1 hα2 (by linarith) (by linarith) hσ hη0 hη hf1
        hf2 Xhat_n herm_Xhat θ) hp₀_int
      (integrable_lyapunovV_of_le (p₂ := 1 + p) (by linarith) (hp₀ θstar hθ_norm).1) hp₀_le
      (fun θ ↦ integrable_lyapunovV_of_le (p₂ := 1 + p) (by linarith)
        (lem_erg_new_p2_stationary hd hn hα1 hα2 (p := 1 + p) (by linarith) (by linarith) hσ hη0
          hη hf1 hf2 X_n herm_X θ).1)
      (fun θ ↦ by
        rw [gdKernel_apply, ← stepKernel_apply (gdDrift f Xhat_n η)
          (measurable_gdDrift f hf1.differentiable Xhat_n η) (scaledNoiseLaw d α σ) θ]
        exact integrable_lyapunovV_stepKernel_small_p hd _ _ θstar hα0 hα2.le hp0.le (by linarith)
          (by linarith) θ)
      (fun θ ↦ (div_le_iff₀ (lyapunovV_pos θhatstar (1 + p) θ)).mp (lem_gamma_gd_withoutasmp hd hn
        hf1 hf2 hD0 hD hα1 hα2 hp0 hp hη0 hσ hadj hθ_grad hθhat_grad θ)) k).trans_eq
      (gdDPDeltaWithoutInterp_def ..).symm
  · rw [isDifferentiallyPrivate_iff]; intro S _ _; exact absurd ⟨S ⟨0, hn⟩⟩ hX
end GDPrivacyWithoutStablePoint

/-! ### 3. Concrete `d = 2` Non-Vacuity Witnesses -/
section NonVacuity
private lemma dirac_zero_lyapunovV_le {d : ℕ} (hd : 1 ≤ d) {θhat : EuclideanSpace ℝ (Fin d)}
    (hθhat : ‖θhat‖ ≤ 1) {α σ η m : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hq : 1 + 1 / 4 < α)
    (hm : 0 < m) (hη : 0 < η) (hσ : 0 < σ) :
    Integrable (lyapunovV θhat (1 + 1 / 4)) (Measure.dirac 0) ∧
      ∫ θ, lyapunovV θhat (1 + 1 / 4) θ ∂(Measure.dirac 0) ≤
        gdLargePDriftConst d α σ η m 0 (1 + 1 / 4) / (1 - gdLargePBeta m (1 + 1 / 4) η) := by
  refine ⟨integrable_dirac' (measurable_lyapunovV θhat _).stronglyMeasurable (by simp), ?_⟩
  rw [integral_dirac' _ 0 (measurable_lyapunovV θhat _).stronglyMeasurable, lyapunovV_def,
    zero_sub, norm_neg]
  exact ((Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖θhat‖])
    (by norm_num : ((1 + 1 / 4 : ℝ) / 2) ≤ 1)).trans
    (by simpa only [Real.rpow_one] using (show 1 + ‖θhat‖ ^ 2 ≤ 2 by nlinarith [norm_nonneg θhat]))
    ).trans (two_le_gdLargePDriftConst_div_one_sub_beta hd hα1 hα2 (by norm_num) hq hm le_rfl hη hσ)
/-- Concrete $d = 2$ non-vacuity witness for `thm_dp_gd`. -/
theorem thm_dp_gd_d2_nonvacuity :
    let f : EuclideanSpace ℝ (Fin 2) → RealizableRidgeBall 2 0 1 → ℝ := fun θ x ↦ ridgeLoss 1 θ x.1
    ∃ (hf1 : IsPseudoLipschitzGrad f (1 ^ 2 + 1) (2 * 1))
      (X_n Xhat_n : Fin 4 → RealizableRidgeBall 2 0 1),
      X_n ≠ Xhat_n ∧ AdjacentDatasets X_n Xhat_n ∧ ∀ k : ℕ,
        paperTV (iterLaw (gdKernel f hf1.differentiable X_n (1 / 16) 1 (3 / 2)) (Measure.dirac 0) k)
          (iterLaw (gdKernel f hf1.differentiable Xhat_n (1 / 16) 1 (3 / 2)) (Measure.dirac 0) k) ≤
          gdDPDelta 2 4 (3 / 2) (1 / 4) (1 ^ 2 + 1) (2 * 1) 1 0 (2 * 1) (1 / 16) 1 0 k ∧
        InformationTheory.IsDifferentiallyPrivate
          (fun Y_n : Fin 4 → RealizableRidgeBall 2 0 1 ↦
            iterLaw (gdKernel f hf1.differentiable Y_n (1 / 16) 1 (3 / 2)) (Measure.dirac 0) k)
          0 (gdDPDelta 2 4 (3 / 2) (1 / 4) (1 ^ 2 + 1) (2 * 1) 1 0 (2 * 1) (1 / 16) 1 0 k) := by
  intro f; obtain ⟨⟨x₀, x₁, hx01⟩, hD, hf1, hf2, hstar⟩ := realizableRidge_d2_nonvacuity (lam := 1)
    (R := 1) (K := 0) one_pos one_pos le_rfl
  let X_n : Fin 4 → RealizableRidgeBall 2 0 1 := fun _ ↦ x₀
  let Xhat_n : Fin 4 → RealizableRidgeBall 2 0 1 := fun i ↦ if i = 0 then x₁ else x₀
  have hadj := (adjacentDatasets_iff X_n Xhat_n).mpr ⟨0, fun i hi ↦ by simp [X_n, Xhat_n, hi]⟩
  obtain ⟨hp₀_int, hp₀_le⟩ := dirac_zero_lyapunovV_le (d := 2) (θhat := 0) (α := 3 / 2) (σ := 1)
    (η := 1 / 16) (m := 1) (by decide) (by simp) (by norm_num) (by norm_num) (by norm_num)
    one_pos (by norm_num) one_pos
  refine ⟨hf1, X_n, Xhat_n, fun h ↦ hx01 (by simpa [X_n, Xhat_n] using congrFun h 0), hadj,
    fun k ↦ ?_⟩
  obtain ⟨hTV, hDP⟩ := thm_dp_gd (d := 2) (n := 4) (D := 2 * 1) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hD hf1 hf2 hstar (Measure.dirac 0) hp₀_int hp₀_le k
  exact ⟨hTV hadj, hDP⟩
/-- Concrete $d = 2$ non-vacuity witness for `thm_dp_gd_withoutasmp`, refuting
`HasUniversalStablePoint`. -/
theorem thm_dp_gd_withoutasmp_d2_nonvacuity :
    let X := Metric.closedBall (0 : RidgeData 2) (1 / 2)
    let f : EuclideanSpace ℝ (Fin 2) → X → ℝ := fun θ x ↦ ridgeLoss 1 θ x.1
    ¬ (∃ θstar : EuclideanSpace ℝ (Fin 2), HasUniversalStablePoint f θstar) ∧
      ∃ (hf1 : IsPseudoLipschitzGrad f ((1 / 2) ^ 2 + 1) (2 * (1 / 2)))
        (X_n Xhat_n : Fin 4 → X), X_n ≠ Xhat_n ∧ AdjacentDatasets X_n Xhat_n ∧ ∀ k : ℕ,
          InformationTheory.IsDifferentiallyPrivate
            (fun Y_n : Fin 4 → X ↦
              iterLaw (gdKernel f hf1.differentiable Y_n (1 / 8) 1 (3 / 2)) (Measure.dirac 0) k)
            0 (gdDPDeltaWithoutInterp 2 4 (3 / 2) (1 / 4) ((1 / 2) ^ 2 + 1) (2 * (1 / 2))
              ((1 / 2) ^ 2) 1 0 1 (1 / 8) 1 k) := by
  intro X f; obtain ⟨hf1, hf2⟩ := prop_ridge_regression_bounded (d := 2) (lam := 1) (R_p := 1 / 2)
    (K := 0) one_pos (by norm_num) le_rfl
  let x₁ : RidgeData 2 := WithLp.toLp 2 (0, (1 / 2 : ℝ))
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let x₂ : RidgeData 2 := WithLp.toLp 2 ((1 / 4 : ℝ) • e₀, (1 / 4 : ℝ))
  have hx₁ : x₁ ∈ X := by rw [Metric.mem_closedBall, dist_zero_right, ridgeData_norm_eq]; simp [x₁]
  have hx₂ : x₂ ∈ X := by
    rw [Metric.mem_closedBall, dist_zero_right, ridgeData_norm_eq]; simp only [x₂, norm_smul, he₀,
      mul_one, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
  have hno_interp : ¬ (∃ θstar : EuclideanSpace ℝ (Fin 2), HasUniversalStablePoint f θstar) := by
    rintro ⟨θstar, hstar⟩; rw [hasUniversalStablePoint_iff] at hstar
    have h1 := hstar ⟨x₁, hx₁⟩; have h2 := hstar ⟨x₂, hx₂⟩
    dsimp only [f] at h1 h2; rw [gradient_ridgeLoss] at h1 h2
    simp only [x₁, inner_zero_right, zero_sub, smul_zero, zero_add, one_smul] at h1; subst h1
    simp only [x₂, inner_zero_left, zero_sub, one_smul, add_zero, smul_smul] at h2
    have hnorm := congrArg norm h2; rw [norm_smul, he₀, mul_one, norm_zero] at hnorm
    norm_num at hnorm
  have hD : ∀ x x' : X, dist x x' ≤ 1 := fun x x' ↦ by
    rw [Subtype.dist_eq, dist_eq_norm]
    linarith [norm_sub_le x.1 x'.1, mem_closedBall_zero_iff.mp x.2, mem_closedBall_zero_iff.mp x'.2]
  have hp₀ : ∀ θhat : EuclideanSpace ℝ (Fin 2), ‖θhat‖ ≤ gdStationaryRadius ((1 / 2) ^ 2) 1 0 →
      Integrable (lyapunovV θhat (1 + 1 / 4)) (Measure.dirac 0) ∧
        ∫ θ, lyapunovV θhat (1 + 1 / 4) θ ∂(Measure.dirac 0) ≤
          gdLargePDriftConst 2 (3 / 2) 1 (1 / 8) 1 0 (1 + 1 / 4) /
            (1 - gdLargePBeta 1 (1 + 1 / 4) (1 / 8)) := fun θhat hθhat ↦ by
    have : gdStationaryRadius ((1 / 2) ^ 2) 1 0 = 1 / 4 := by
      rw [gdStationaryRadius_def, mul_zero, add_zero, Real.sqrt_sq (by norm_num)]; norm_num
    exact dirac_zero_lyapunovV_le (by decide) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) one_pos (by norm_num) one_pos
  let X_n : Fin 4 → X := fun _ ↦ ⟨x₁, hx₁⟩
  let Xhat_n : Fin 4 → X := fun i ↦ if i = 0 then ⟨x₂, hx₂⟩ else ⟨x₁, hx₁⟩
  have hne : X_n ≠ Xhat_n := fun h ↦ by
    have h0 := congrArg (fun z : X ↦ (WithLp.ofLp z.1).2) (congrFun h 0)
    simp [X_n, Xhat_n, x₁, x₂] at h0
  refine ⟨hno_interp, hf1, X_n, Xhat_n, hne,
    (adjacentDatasets_iff X_n Xhat_n).mpr ⟨0, fun i hi ↦ by simp [X_n, Xhat_n, hi]⟩, fun k ↦
    thm_dp_gd_withoutasmp (d := 2) (n := 4) (D := 1) (by decide) (by decide) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      zero_le_one hD hf1 hf2 (Measure.dirac 0) hp₀ k⟩
end NonVacuity

end Papers.arxiv_2403_02051
end
