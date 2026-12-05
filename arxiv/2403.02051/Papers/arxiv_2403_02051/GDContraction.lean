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

public import Papers.arxiv_2403_02051.GDOneStep

import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Small-$p$ Foster–Lyapunov Contraction and $V_p$-Uniform Ergodicity for Noisy (S)GD

Proves small-$p$ Foster–Lyapunov contraction (Lemma 16), uniform small-set Doeblin minorization,
and dataset-independent $V_p$-uniform ergodicity (Lemma 8, Lemma 18) for Gaussian and heavy-tailed
noisy GD and minibatch SGD in `arXiv:2403.02051v1` (re-exporting `GDOneStep`).

## Formalization notes

* Lemma 16 (`main.tex` line 1059) prints linear $\sigma$ instead of $\sigma^p$ in $H_p$ (cf.
  $\mathbb{E}\|\xi\|^p = \sigma^p \mathbb{E}\|Z\|^p$ in lines 1091–1095); `gdSmallPDriftConst`
  uses $\sigma^p$ and `lem_erg_new_p_linear_sigma_counterexample` refutes the linear-$\sigma$
  bound for small $\sigma > 0$.
-/

public section
noncomputable section
open Filter InformationTheory MeasureTheory Metric ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2403_02051

/-! ### 1. Small-$p$ Foster–Lyapunov Contraction (Lemma 16) & Linear-$\sigma$ Counterexample -/
section SmallPLyapunov
/-- Corrected additive drift constant $H_p$ from Lemma 16. -/
def gdSmallPDriftConst (d : ℕ) (α p η K σ : ℝ) : ℝ :=
  1 + (2 * η * K) ^ (p / 2) + σ ^ p * 2 ^ p * Real.Gamma (1 - p / α) *
    Real.Gamma (((d : ℝ) + p) / 2) / (Real.Gamma (1 - p / 2) * Real.Gamma ((d : ℝ) / 2))
theorem gdSmallPDriftConst_def (d : ℕ) (α p η K σ : ℝ) :
    gdSmallPDriftConst d α p η K σ = 1 + (2 * η * K) ^ (p / 2) +
      σ ^ p * 2 ^ p * Real.Gamma (1 - p / α) * Real.Gamma (((d : ℝ) + p) / 2) /
        (Real.Gamma (1 - p / 2) * Real.Gamma ((d : ℝ) / 2)) := by rfl
theorem one_le_gdSmallPDriftConst {d : ℕ} (hd : 1 ≤ d) {α p η K σ : ℝ} (hα0 : 0 < α)
    (hp0 : 0 ≤ p) (hp2 : p < 2) (hpα : p < α) (hη : 0 ≤ η) (hK : 0 ≤ K) (hσ : 0 ≤ σ) :
    1 ≤ gdSmallPDriftConst d α p η K σ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have := Real.Gamma_pos_of_pos (by rw [sub_pos, div_lt_one hα0]; exact hpα)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < ((d : ℝ) + p) / 2)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - p / 2)
  have := Real.Gamma_pos_of_pos (half_pos hd_pos); rw [gdSmallPDriftConst_def]
  linarith [Real.rpow_nonneg (by positivity : 0 ≤ 2 * η * K) (p / 2), show 0 ≤ σ ^ p * 2 ^ p *
    Real.Gamma (1 - p / α) * Real.Gamma (((d : ℝ) + p) / 2) /
      (Real.Gamma (1 - p / 2) * Real.Gamma ((d : ℝ) / 2)) by positivity]
theorem gdSmallPDriftConst_pos {d : ℕ} (hd : 1 ≤ d) {α p η K σ : ℝ} (hα0 : 0 < α)
    (hp0 : 0 ≤ p) (hp2 : p < 2) (hpα : p < α) (hη : 0 ≤ η) (hK : 0 ≤ K) (hσ : 0 ≤ σ) :
    0 < gdSmallPDriftConst d α p η K σ :=
  zero_lt_one.trans_le (one_le_gdSmallPDriftConst hd hα0 hp0 hp2 hpα hη hK hσ)
/-- General one-step Lyapunov bound on `lyapunovV θstar p` ($0 < p \le 1$) for `stepKernel`. -/
theorem stepKernel_lyapunovV_drift_small_p {d : ℕ} (hd : 1 ≤ d)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hT : Measurable T)
    (θstar : EuclideanSpace ℝ (Fin d)) {α σ p β c₀ : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hσ : 0 ≤ σ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hpα : p < α) (hβ : 0 ≤ β) {θ : EuclideanSpace ℝ (Fin d)}
    (hdrift : ‖T θ - θstar‖ ^ p ≤ β * ‖θ - θstar‖ ^ p + c₀) :
    ∫ y, lyapunovV θstar p y ∂(stepKernel T hT (scaledNoiseLaw d α σ) θ) ≤
      β * lyapunovV θstar p θ + (1 + c₀ + σ ^ p * 2 ^ p * Real.Gamma (1 - p / α) *
        Real.Gamma (((d : ℝ) + p) / 2) / (Real.Gamma (1 - p / 2) * Real.Gamma ((d : ℝ) / 2))) := by
  have hint_ξ := integrable_rpow_norm_scaledNoiseLaw (σ := σ) hd hα0 hα2 hp0.le hpα
  have hint_map := (integrable_stepKernel_iff (measurable_lyapunovV θstar p).aestronglyMeasurable
    ).mp (integrable_lyapunovV_stepKernel_small_p (σ := σ) hd T hT θstar hα0 hα2 hp0.le hp1 hpα θ)
  have hdom : Integrable (fun ξ ↦ (1 + ‖T θ - θstar‖ ^ p) + ‖ξ‖ ^ p) (scaledNoiseLaw d α σ) :=
    (integrable_const _).add hint_ξ
  rw [integral_stepKernel (measurable_lyapunovV θstar p).aestronglyMeasurable]
  have hle := integral_mono hint_map hdom fun ξ ↦ by
    have h1 : lyapunovV θstar p (T θ + ξ) ≤ 1 + ‖(T θ - θstar) + ξ‖ ^ p := by
      rw [← add_sub_right_comm]; exact lyapunovV_le_one_add_norm_rpow θstar hp0.le (by linarith) _
    linarith [(Real.rpow_le_rpow (norm_nonneg _) (norm_add_le (T θ - θstar) ξ) hp0.le).trans
      (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hp0.le hp1)]
  rw [integral_add (integrable_const _) hint_ξ, integral_const, probReal_univ, one_smul,
    integral_rpow_norm_scaledNoiseLaw hd hα0 hα2 hσ hp0.le hpα] at hle
  nlinarith [mul_le_mul_of_nonneg_left (norm_sub_rpow_le_lyapunovV θstar hp0.le θ) hβ]
/-- Small-$p$ Foster–Lyapunov drift for a nonempty minibatch under `minibatchGrad = 0`. -/
theorem minibatch_stepKernel_lyapunovV_drift_small_p {X : Type*} [PseudoMetricSpace X] {n d : ℕ}
    (hd : 1 ≤ d) {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {K₁ K₂ B m K η σ α p : ℝ}
    {X_n : Fin n → X} {Ω : Finset (Fin n)} {θstar : EuclideanSpace ℝ (Fin d)} (hΩ : Ω.Nonempty)
    (hf1 : IsPseudoLipschitzGrad f K₁ K₂) (hf2 : IsDissipativeLoss f B m K)
    (h0 : minibatchGrad f θstar X_n Ω = 0) (hα0 : 0 < α) (hα2 : α ≤ 2) (hσ : 0 ≤ σ) (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hpα : p < α) (hη0 : 0 < η) (hη : η < min (m / K₁ ^ 2) (1 / m))
    (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (lyapunovV θstar p) (stepKernel (minibatchDrift f X_n Ω η)
        (measurable_minibatchDrift f hf1.differentiable X_n Ω η) (scaledNoiseLaw d α σ) θ) ∧
      ∫ y, lyapunovV θstar p y ∂(stepKernel (minibatchDrift f X_n Ω η)
        (measurable_minibatchDrift f hf1.differentiable X_n Ω η) (scaledNoiseLaw d α σ) θ) ≤
      (1 - η * m * p / 2) * lyapunovV θstar p θ + gdSmallPDriftConst d α p η K σ := by
  have : Nonempty X := ⟨X_n hΩ.choose⟩; have hmK : m ≤ K₁ := pseudoLipschitz_m_le_K1 hd hf1 hf2
  obtain ⟨hbern, hβ_pos⟩ := one_sub_two_mul_add_sq_rpow_le hf2.m_pos hf1.k1_pos hmK hη0 hη hp0 hp1
  have hdr := (norm_sub_minibatchDrift_rpow_le hΩ hmK hf1 hf2 h0 hη0.le hp0 (by linarith) θ).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hbern (Real.rpow_nonneg (norm_nonneg _) p)) _)
  exact ⟨integrable_lyapunovV_stepKernel_small_p (σ := σ) hd _ _ θstar hα0 hα2 hp0.le hp1 hpα θ,
    by simpa only [gdSmallPDriftConst_def, add_assoc] using
      stepKernel_lyapunovV_drift_small_p hd _ _ θstar hα0 hα2 hσ hp0 hp1 hpα hβ_pos.le hdr⟩
/-- Small-$p$ Foster–Lyapunov drift for uniform size-$b$ minibatch SGD (Lemma 18). -/
theorem minibatchMixture_lyapunovV_drift_small_p {X : Type*} [PseudoMetricSpace X] {n d b : ℕ}
    (hd : 1 ≤ d) (hb : 1 ≤ b) (hbn : b ≤ n) {f : EuclideanSpace ℝ (Fin d) → X → ℝ}
    {K₁ K₂ B m K η σ α p : ℝ} {θstar : EuclideanSpace ℝ (Fin d)}
    (hf1 : IsPseudoLipschitzGrad f K₁ K₂) (hf2 : IsDissipativeLoss f B m K)
    (hstar : HasUniversalStablePoint f θstar) (hα0 : 0 < α) (hα2 : α ≤ 2) (hσ : 0 ≤ σ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hpα : p < α) (hη0 : 0 < η) (hη : η < min (m / K₁ ^ 2) (1 / m))
    (X_n : Fin n → X) (θ : EuclideanSpace ℝ (Fin d)) :
    let κ := finsetAvgKernel (Finset.powersetCard b (Finset.univ : Finset (Fin n)))
      (fun Ω ↦ stepKernel (minibatchDrift f X_n Ω η)
        (measurable_minibatchDrift f hf1.differentiable X_n Ω η) (scaledNoiseLaw d α σ))
    Integrable (lyapunovV θstar p) (κ θ) ∧ ∫ y, lyapunovV θstar p y ∂(κ θ) ≤
      (1 - η * m * p / 2) * lyapunovV θstar p θ + gdSmallPDriftConst d α p η K σ := by
  intro κ; let s := Finset.powersetCard b (Finset.univ : Finset (Fin n))
  have hs : s.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hbn)
  have hbatch := fun Ω (hΩ : Ω ∈ s) ↦ minibatch_stepKernel_lyapunovV_drift_small_p (σ := σ) hd
    (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hΩ).2]; omega)) hf1 hf2
    (minibatchGrad_eq_zero_of_universalStablePoint hstar X_n Ω) hα0 hα2 hσ hp0 hp1 hpα hη0 hη θ
  refine ⟨(integrable_finsetAvgKernel_iff s hs _).mpr fun Ω hΩ ↦ (hbatch Ω hΩ).1, ?_⟩
  rw [integral_finsetAvgKernel s _ fun Ω hΩ ↦ (hbatch Ω hΩ).1, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Ω hΩ ↦ (hbatch Ω hΩ).2)
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  field_simp [show (s.card : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hs.card_pos.ne']
/-- Small-$p$ Foster–Lyapunov drift for `gdKernel` under `ermGrad f θstar X_n = 0`. -/
theorem gdKernel_lyapunovV_drift_small_p_of_ermGrad_eq_zero {X : Type*} [PseudoMetricSpace X]
    {n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {f : EuclideanSpace ℝ (Fin d) → X → ℝ}
    {K₁ K₂ B m K η σ α p : ℝ} {X_n : Fin n → X} {θstar : EuclideanSpace ℝ (Fin d)}
    (hf1 : IsPseudoLipschitzGrad f K₁ K₂) (hf2 : IsDissipativeLoss f B m K)
    (h0 : ermGrad f θstar X_n = 0) (hα0 : 0 < α) (hα2 : α ≤ 2) (hσ : 0 ≤ σ) (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hpα : p < α) (hη0 : 0 < η) (hη : η < min (m / K₁ ^ 2) (1 / m))
    (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (lyapunovV θstar p) (gdKernel f hf1.differentiable X_n η σ α θ) ∧
      ∫ y, lyapunovV θstar p y ∂(gdKernel f hf1.differentiable X_n η σ α θ) ≤
        (1 - η * m * p / 2) * lyapunovV θstar p θ + gdSmallPDriftConst d α p η K σ := by
  have hgd : gdKernel f hf1.differentiable X_n η σ α θ = stepKernel
      (minibatchDrift f X_n Finset.univ η) (measurable_minibatchDrift f hf1.differentiable X_n
        Finset.univ η) (scaledNoiseLaw d α σ) θ := by
    rw [gdKernel_apply, stepKernel_apply, minibatchDrift_univ]
  rw [hgd]; exact minibatch_stepKernel_lyapunovV_drift_small_p hd
    (Finset.card_pos.mp (by simp; omega)) hf1 hf2 (by simpa using h0) hα0 hα2 hσ hp0 hp1 hpα hη0
    hη θ

/-- **Lemma 16** of `arXiv:2403.02051v1`: small-$p$ Foster–Lyapunov
contraction $(P V_p)(\theta) \le (1 - \eta m p / 2) V_p(\theta) + H_p$. -/
theorem lem_erg_new_p {X : Type*} [PseudoMetricSpace X] {n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {K₁ K₂ B m K η σ α p : ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} (hf1 : IsPseudoLipschitzGrad f K₁ K₂)
    (hf2 : IsDissipativeLoss f B m K) (hstar : HasUniversalStablePoint f θstar) (hα0 : 0 < α)
    (hα2 : α ≤ 2) (hσ : 0 ≤ σ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hpα : p < α) (hη0 : 0 < η)
    (hη : η < min (m / K₁ ^ 2) (1 / m)) (X_n : Fin n → X) (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (lyapunovV θstar p) (gdKernel f hf1.differentiable X_n η σ α θ) ∧
      ∫ y, lyapunovV θstar p y ∂(gdKernel f hf1.differentiable X_n η σ α θ) ≤
        (1 - η * m * p / 2) * lyapunovV θstar p θ + gdSmallPDriftConst d α p η K σ :=
  gdKernel_lyapunovV_drift_small_p_of_ermGrad_eq_zero hd hn hf1 hf2
    (ermGrad_eq_zero_of_universalStablePoint hstar X_n) hα0 hα2 hσ hp0 hp1 hpα hη0 hη θ
private lemma gamma_unit_bounds {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    1 / (2 * s) < Real.Gamma s ∧ Real.Gamma s < 1 / s := by
  obtain ⟨hg1, hg2⟩ := gautschi_inequality one_pos hs; have hs0 : 0 < s := hs.1
  have hGs : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs0
  rw [show (1 : ℝ) + 1 = 2 by ring, Real.Gamma_two, add_comm 1 s, Real.Gamma_add_one hs0.ne']
    at hg1 hg2
  have hu := hg2.trans (by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : 1 - s < 1))
  rw [lt_div_iff₀ (by positivity), Real.one_rpow] at hg1; rw [div_lt_iff₀ (by positivity)] at hu
  exact ⟨(div_lt_iff₀ (by positivity)).mpr (by linarith), (lt_div_iff₀ hs0).mpr (by linarith)⟩

/-- **Counterexample to Erratum #2 (`main.tex` line 1059)**: disproves linear-$\sigma$ $H_p$. -/
theorem lem_erg_new_p_linear_sigma_counterexample :
    ∃ (d : ℕ) (_ : 1 ≤ d) (f : EuclideanSpace ℝ (Fin d) → Unit → ℝ)
      (hf1 : IsPseudoLipschitzGrad f 1 1),
      let θ₀ : EuclideanSpace ℝ (Fin d) := 0; let X_n : Fin 1 → Unit := fun _ ↦ ()
      let η : ℝ := 1 / 2; let α : ℝ := 3 / 2; let p : ℝ := 1 / 4; let σ : ℝ := 1 / 16
      IsDissipativeLoss f 1 1 1 ∧ HasUniversalStablePoint f θ₀ ∧ 0 < η ∧
      η < min (1 / (1 : ℝ) ^ 2) (1 / 1) ∧ ¬ (∫ y, lyapunovV θ₀ p y
        ∂(gdKernel f hf1.differentiable X_n η σ α θ₀) ≤ (1 - η * 1 * p / 2) * lyapunovV θ₀ p θ₀ +
          (1 + (2 * η * 1) ^ (p / 2) + σ * 2 ^ p * Real.Gamma (1 - p / α) *
            Real.Gamma (((d : ℝ) + p) / 2) /
              (Real.Gamma (1 - p / 2) * Real.Gamma ((d : ℝ) / 2)))) := by
  obtain ⟨d, hd, hdx⟩ : ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) / 2 = (16 : ℝ) ^ 8 - 1 :=
    ⟨2 * (16 ^ 8 - 1), by norm_num, by push_cast; norm_num⟩
  let f : EuclideanSpace ℝ (Fin d) → Unit → ℝ := fun θ _ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2
  have hgrad : ∀ (x : Unit) (θ : EuclideanSpace ℝ (Fin d)), gradient (fun w ↦ f w x) θ = θ :=
    fun _ θ ↦ by simpa [f] using (TauCeti.hasGradientAt_mul_norm_sq_add 1 0 θ).gradient
  have hdiff : ∀ x : Unit, Differentiable ℝ (fun θ ↦ f θ x) :=
    fun _ θ ↦ by simpa [f] using (TauCeti.hasGradientAt_mul_norm_sq_add 1 0 θ).differentiableAt
  have hf1 : IsPseudoLipschitzGrad f 1 1 := (isPseudoLipschitzGrad_iff f 1 1).mpr ⟨zero_lt_one,
    zero_lt_one, hdiff, fun θ θ' x x' ↦ by rw [hgrad x θ, hgrad x' θ', dist_self]; ring_nf; rfl⟩
  have hf2 : IsDissipativeLoss f 1 1 1 := (isDissipativeLoss_iff f 1 1 1).mpr ⟨zero_le_one,
    zero_lt_one, zero_le_one, hdiff, fun x ↦ by simp [hgrad x 0], fun θ₁ θ₂ x ↦ by
      rw [hgrad x θ₁, hgrad x θ₂, real_inner_self_eq_norm_sq]; linarith⟩
  refine ⟨d, hd, f, hf1, hf2, (hasUniversalStablePoint_iff f 0).mpr fun x ↦ by simp [hgrad x 0],
    by norm_num, by norm_num, ?_⟩
  let X_n : Fin 1 → Unit := fun _ ↦ (); set M : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ) *
    Real.Gamma (1 - (1 / 4 : ℝ) / (3 / 2 : ℝ)) * Real.Gamma (((d : ℝ) + (1 / 4 : ℝ)) / 2) /
      (Real.Gamma (1 - (1 / 4 : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2))
  have hdr0 : gdDrift f X_n (1 / 2) 0 = 0 := by simp [gdDrift_def, ermGrad_def, hgrad () 0]
  have hint_map := (integrable_stepKernel_iff (measurable_lyapunovV 0 (1 / 4)).aestronglyMeasurable
    ).mp (integrable_lyapunovV_stepKernel_small_p (σ := 1 / 16) hd (gdDrift f X_n (1 / 2))
      (measurable_gdDrift f hf1.differentiable X_n (1 / 2)) 0 (by norm_num : (0 : ℝ) < 3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0)
  have hlhs_ge : (1 / 2 : ℝ) * M ≤ ∫ y, lyapunovV 0 (1 / 4) y
    ∂(gdKernel f hf1.differentiable X_n (1 / 2) (1 / 16) (3 / 2) 0) := by
    rw [show gdKernel f hf1.differentiable X_n (1 / 2) (1 / 16) (3 / 2) 0 = stepKernel
        (gdDrift f X_n (1 / 2)) (measurable_gdDrift f hf1.differentiable X_n (1 / 2))
        (scaledNoiseLaw d (3 / 2) (1 / 16)) 0 by rw [gdKernel_apply, stepKernel_apply],
      integral_stepKernel (measurable_lyapunovV 0 (1 / 4)).aestronglyMeasurable]
    have hmono := integral_mono (integrable_rpow_norm_scaledNoiseLaw (α := 3 / 2) (σ := 1 / 16)
      (p := 1 / 4) hd (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hint_map fun ξ ↦ by
      rw [hdr0, zero_add]; simpa only [sub_zero] using norm_sub_rpow_le_lyapunovV 0 (by norm_num) ξ
    rw [integral_rpow_norm_scaledNoiseLaw hd (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), show ((1 / 16 : ℝ) ^ (1 / 4 : ℝ)) = 1 / 2 by
        rw [show (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num)]; norm_num] at hmono
    exact (by dsimp only [M]; ring_nf : (1 / 2 : ℝ) * M = _).le.trans hmono
  have hG56 : (3 / 5 : ℝ) < Real.Gamma (5 / 6 : ℝ) := by
    linarith [(gamma_unit_bounds (show (5 / 6 : ℝ) ∈ Ioo (0 : ℝ) 1 by constructor <;> norm_num)).1]
  have hG78 : Real.Gamma (7 / 8 : ℝ) < 8 / 7 := by
    linarith [(gamma_unit_bounds (show (7 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 by constructor <;> norm_num)).2]
  have hGd : (15 : ℝ) < Real.Gamma (((d : ℝ) + 1 / 4) / 2) / Real.Gamma ((d : ℝ) / 2) := by
    set x : ℝ := (d : ℝ) / 2; have hx_pos : 0 < x := by rw [show x = _ from hdx]; norm_num
    have hg := (gautschi_inequality hx_pos
      (show (1 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 by constructor <;> norm_num)).2
    have hGx := Real.Gamma_pos_of_pos hx_pos
    rw [Real.Gamma_add_one hx_pos.ne', show (x + 1) ^ (1 - (1 / 8 : ℝ)) = (16 : ℝ) ^ 7 by
      rw [show x = _ from hdx, sub_add_cancel, show (16 : ℝ) ^ 8 = (16 : ℝ) ^ (8 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]; norm_num,
      div_lt_iff₀ (Real.Gamma_pos_of_pos (by linarith))] at hg
    rw [show ((d : ℝ) + 1 / 4) / 2 = x + 1 / 8 by dsimp [x]; ring, lt_div_iff₀ hGx]
    nlinarith [mul_lt_mul_of_pos_right (by rw [show x = _ from hdx]; norm_num :
      15 * (16 : ℝ) ^ 7 < x) hGx]
  have hM_gt : 7 < M := by
    have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow one_le_two (by norm_num)
    have hrat1 : (21 / 40 : ℝ) < Real.Gamma (5 / 6 : ℝ) / Real.Gamma (7 / 8 : ℝ) := by
      rw [lt_div_iff₀ (Real.Gamma_pos_of_pos (by norm_num))]; nlinarith
    rw [show M = (2 : ℝ) ^ (1 / 4 : ℝ) * (Real.Gamma (5 / 6 : ℝ) / Real.Gamma (7 / 8 : ℝ)) *
      (Real.Gamma (((d : ℝ) + 1 / 4) / 2) / Real.Gamma ((d : ℝ) / 2)) by dsimp [M]; norm_num; ring]
    nlinarith [show (21 / 40 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) *
      (Real.Gamma (5 / 6 : ℝ) / Real.Gamma (7 / 8 : ℝ)) by nlinarith]
  have hV0 : lyapunovV (0 : EuclideanSpace ℝ (Fin d)) (1 / 4) 0 = 1 := by simp [lyapunovV_def]
  intro hbad; linarith [hbad.trans_eq (by rw [hV0]; dsimp only [M]; norm_num; ring :
    _ = (47 / 16 : ℝ) + (1 / 16 : ℝ) * M)]
end SmallPLyapunov

/-! ### 2. Uniform Small-Set Doeblin Minorization and $V_p$-Uniform Ergodicity (`lem:erg`) -/
section DoeblinAndErgodicity
/-- Uniform lower bound on the density of `mvnStep σ m φ` on `Metric.ball θstar 1`. -/
def gaussBallDensityLower (d : ℕ) (σ M_drift : ℝ) : ℝ :=
  (8 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-(1 + M_drift) ^ 2 / (4 * σ ^ 2))
/-- Subordinator mass factor on `[1, 2]` (`1` at $\alpha = 2$, $\mu_{\alpha, 1}([1, 2])$ else). -/
def subordinatorMassFactor (α : ℝ) : ℝ :=
  if α = 2 then 1 else (stableSubMeasure α 1).real (Icc 1 2)

/-- Uniform small-set Doeblin minorization weight for `stepKernel T hT (scaledNoiseLaw d α σ)`. -/
def stepMinorizationEps (d : ℕ) (α σ M_drift : ℝ) : ℝ :=
  gaussBallDensityLower d σ M_drift * subordinatorMassFactor α *
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
theorem stepMinorizationEps_def (d : ℕ) (α σ M_drift : ℝ) :
    stepMinorizationEps d α σ M_drift = gaussBallDensityLower d σ M_drift *
      subordinatorMassFactor α *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by rfl
/-- Uniform probability measure on `Metric.ball θstar 1` used as the Doeblin reference measure. -/
def ballUniformMeasure {d : ℕ} (θstar : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume (Metric.ball θstar 1))⁻¹ • volume.restrict (Metric.ball θstar 1)
instance instIsProbabilityMeasureBallUniformMeasure {d : ℕ} (θstar : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (ballUniformMeasure θstar) := ⟨by
  rw [ballUniformMeasure, smul_apply, Measure.restrict_apply .univ, univ_inter, smul_eq_mul,
    ENNReal.inv_mul_cancel (Metric.measure_ball_pos volume θstar zero_lt_one).ne'
      measure_ball_lt_top.ne]⟩
private lemma subordinatorMassFactor_pos {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    0 < subordinatorMassFactor α := by
  rw [subordinatorMassFactor]; rcases hα2.eq_or_lt with rfl | hαlt
  · simp
  · simp only [hαlt.ne, ↓reduceIte]
    have : IsProbabilityMeasure (stableSubMeasure α 1) :=
      isProbabilityMeasure_stableSubMeasure hα0 hαlt 1
    obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr one_le_two)
      (continuous_stableSubDensity α 1).continuousOn
    have hc := (stableSubDensity_pos_iff hα0 hαlt one_pos).mpr (zero_lt_one.trans_le hs₀.1)
    have hmeas_pos : 0 < stableSubMeasure α 1 (Icc 1 2) := by
      rw [stableSubMeasure_eq_withDensity hα0 hαlt one_pos, withDensity_apply _ measurableSet_Icc]
      exact lt_of_lt_of_le (b := ∫⁻ _ in Icc (1 : ℝ) 2, ENNReal.ofReal (stableSubDensity α 1 s₀))
        (by rw [setLIntegral_const, Real.volume_Icc]; norm_num; exact hc)
        (setLIntegral_mono (measurable_stableSubDensity α 1).ennreal_ofReal fun s hs ↦
          ENNReal.ofReal_le_ofReal (hmin hs))
    exact ENNReal.toReal_pos hmeas_pos.ne' (measure_ne_top _ _)
theorem stepMinorizationEps_pos (d : ℕ) {α σ M_drift : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hσ : 0 < σ) : 0 < stepMinorizationEps d α σ M_drift := by
  rw [stepMinorizationEps_def]
  exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _))
    (subordinatorMassFactor_pos hα0 hα2))
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne)
private lemma mvnStep_ball_lower {d : ℕ} {σ M_drift φ : ℝ} {θstar m : EuclideanSpace ℝ (Fin d)}
    (hσ : 0 < σ) (hm_le : ‖m - θstar‖ ≤ M_drift) (hφ1 : 1 ≤ φ) (hφ2 : φ ≤ 2)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    ENNReal.ofReal (gaussBallDensityLower d σ M_drift) * volume (B ∩ Metric.ball θstar 1) ≤
      mvnStep σ m φ B := by
  set v : ℝ := 2 * φ * σ ^ 2
  have hv_lo : 2 * σ ^ 2 ≤ v := by dsimp [v]; nlinarith [sq_pos_of_pos hσ]
  have hv_hi : v ≤ 4 * σ ^ 2 := by dsimp [v]; nlinarith [sq_pos_of_pos hσ]
  have hv_pos : 0 < v := by positivity
  have hS : (v • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hv_pos
  have hinv : (v • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = v⁻¹ • 1 := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul,
      Matrix.mul_one])
  have hU : MeasurableSet (B ∩ Metric.ball θstar 1) := hB.inter Metric.isOpen_ball.measurableSet
  have hpdf : ∀ y ∈ B ∩ Metric.ball θstar 1, ENNReal.ofReal (gaussBallDensityLower d σ M_drift) ≤
      TauCeti.Probability.multivariateGaussianPDF m (v • 1) y := fun y hy ↦ by
    rw [TauCeti.Probability.multivariateGaussianPDF_def]; dsimp only
    refine ENNReal.ofReal_le_ofReal ?_
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
    rw [Fintype.card_fin, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, hinv,
      map_smul, LinearMap.smul_apply, real_inner_smul_right,
      show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (y - m) = y - m by ext i; simp,
      real_inner_self_eq_norm_sq, ← Real.rpow_natCast v d, ← Real.rpow_mul hv_pos.le,
      show (d : ℝ) * (-1 / 2) = -((d : ℝ) / 2) by ring,
      show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, ← Real.mul_rpow (by positivity) hv_pos.le]
    have hpre : (8 * Real.pi * σ ^ 2) ^ (-((d : ℝ) / 2)) ≤ (2 * Real.pi * v) ^ (-((d : ℝ) / 2)) :=
      by rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]; exact inv_anti₀
          (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by positivity))
    have hdist : ‖y - m‖ ≤ 1 + M_drift := by
      have hy_lt : ‖y - θstar‖ < 1 := by simpa [dist_eq_norm] using hy.2
      have hsub := norm_add_le (y - θstar) (θstar - m); rw [sub_add_sub_cancel] at hsub
      linarith [norm_sub_rev m θstar]
    have hexp : Real.exp (-(1 + M_drift) ^ 2 / (4 * σ ^ 2)) ≤
        Real.exp (-(v⁻¹ * ‖y - m‖ ^ 2) / 2) := Real.exp_le_exp.mpr (by
      have hdiv := div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hdist 2)
        (by positivity : 0 < 4 * σ ^ 2) (by linarith : 4 * σ ^ 2 ≤ 2 * v)
      rw [show -(v⁻¹ * ‖y - m‖ ^ 2) / 2 = -(‖y - m‖ ^ 2 / (2 * v)) by field_simp [hv_pos.ne'],
        neg_div]; linarith)
    rw [gaussBallDensityLower, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring]
    exact mul_le_mul hpre hexp (Real.exp_pos _).le (by positivity)
  refine (setLIntegral_const _ _).symm.trans_le ((setLIntegral_mono' hU hpdf).trans ?_)
  rw [← withDensity_apply _ hU, ← TauCeti.Probability.multivariateGaussian_eq_withDensity hS,
    ← mvnStep_def σ m φ]; exact measure_mono inter_subset_left
private lemma stepKernel_scaledNoiseLaw_two_eq_mvnStep {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hT : Measurable T)
    (σ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    stepKernel T hT (scaledNoiseLaw d 2 σ) θ = mvnStep σ (T θ) 1 := by
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [stepKernel_apply, scaledNoiseLaw_two, charFun_apply, integral_map (by fun_prop) (by fun_prop),
    mvnStep_def, charFun_multivariateGaussian (Matrix.PosDef.one.posSemidef.smul (by positivity)) u]
  have hsplit : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (((⟪T θ + ξ, u⟫ : ℝ) : ℂ) * Complex.I)) = fun ξ ↦
    Complex.exp (((⟪T θ, u⟫ : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((⟪ξ, u⟫ : ℝ) : ℂ) * Complex.I) := funext fun ξ ↦ by
    rw [inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [hsplit, integral_const_mul, ← charFun_apply,
    charFun_multivariateGaussian (Matrix.PosDef.one.posSemidef.smul (by positivity)) u]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, mul_one, ← Complex.exp_add]
  congr 1; rw [real_inner_comm (T θ) u]; ring

/-- Uniform small-set Doeblin minorization for `stepKernel T hT (scaledNoiseLaw d α σ)` on `C`. -/
theorem isSmallSetDoeblinMinorized_stepKernel_of_norm_le {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hT : Measurable T)
    (θstar : EuclideanSpace ℝ (Fin d)) {C : Set (EuclideanSpace ℝ (Fin d))} {α σ M_drift : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hσ : 0 < σ) (hC : ∀ θ ∈ C, ‖T θ - θstar‖ ≤ M_drift) :
    IsSmallSetDoeblinMinorized (stepKernel T hT (scaledNoiseLaw d α σ)) C
      (stepMinorizationEps d α σ M_drift) (ballUniformMeasure θstar) := by
  refine isSmallSetDoeblinMinorized_iff.mpr
    ⟨(stepMinorizationEps_pos d hα0 hα2 hσ).le, inferInstance, fun θ hθ B hB ↦ ?_⟩
  have hvol_eq : ENNReal.ofReal (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) *
      (ballUniformMeasure θstar B) = volume (B ∩ Metric.ball θstar 1) := by
    rw [ofReal_measureReal, ← Measure.addHaar_ball_center volume θstar 1, ballUniformMeasure,
      smul_apply, Measure.restrict_apply hB, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (Metric.measure_ball_pos volume θstar zero_lt_one).ne'
        measure_ball_lt_top.ne, one_mul]
  have hg_nn : 0 ≤ gaussBallDensityLower d σ M_drift :=
    (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)).le
  rw [stepMinorizationEps_def, ENNReal.ofReal_mul (mul_nonneg hg_nn
    (subordinatorMassFactor_pos hα0 hα2).le), ENNReal.ofReal_mul hg_nn, mul_assoc, mul_assoc,
    hvol_eq]
  rcases hα2.eq_or_lt with rfl | hαlt
  · simp only [subordinatorMassFactor, ↓reduceIte, ENNReal.ofReal_one, one_mul,
      stepKernel_scaledNoiseLaw_two_eq_mvnStep]
    exact mvnStep_ball_lower hσ (hC θ hθ) le_rfl one_le_two hB
  · have : IsProbabilityMeasure (stableSubMeasure α 1) :=
      isProbabilityMeasure_stableSubMeasure hα0 hαlt 1
    simp only [subordinatorMassFactor, hαlt.ne, ↓reduceIte]
    rw [ofReal_measureReal, stepKernel_scaledNoiseLaw_eq_bind T hT hα0 hαlt σ θ,
      Measure.bind_apply hB (measurable_mvnStep σ (T θ)).aemeasurable]
    refine (?_ : _ = ∫⁻ _ in Icc (1 : ℝ) 2, (ENNReal.ofReal (gaussBallDensityLower d σ M_drift) *
        volume (B ∩ Metric.ball θstar 1)) ∂(stableSubMeasure α 1)).trans_le
      ((setLIntegral_mono' measurableSet_Icc fun φ hφ ↦
        mvnStep_ball_lower hσ (hC θ hθ) hφ.1 hφ.2 hB).trans (setLIntegral_le_lintegral _ _))
    rw [setLIntegral_const]; ring
/-- Small-set Doeblin minorization is preserved by `finsetAvgKernel`. -/
theorem isSmallSetDoeblinMinorized_finsetAvgKernel {S ι : Type*} [MeasurableSpace S]
    (s : Finset ι) (hs : s.Nonempty) (κ : ι → Kernel S S) {C : Set S} {ε : ℝ} {ν : Measure S}
    (hmin : ∀ i ∈ s, IsSmallSetDoeblinMinorized (κ i) C ε ν) :
    IsSmallSetDoeblinMinorized (finsetAvgKernel s κ) C ε ν := by
  have ⟨i₀, hi₀⟩ := hs; refine isSmallSetDoeblinMinorized_iff.mpr
    ⟨(hmin i₀ hi₀).eps_nonneg, (hmin i₀ hi₀).isProbabilityMeasure, fun x hx B hB ↦ ?_⟩
  rw [finsetAvgKernel_apply, smul_apply, smul_eq_mul,
    show (∑ i ∈ s, κ i x) B = ∑ i ∈ s, κ i x B by simp]
  refine (?_ : _ = (s.card : ℝ≥0∞)⁻¹ * ∑ _i ∈ s, (ENNReal.ofReal ε * ν B)).trans_le
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ (hmin i hi).le_apply hx hB)
      (by positivity))
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne') (ENNReal.natCast_ne_top _),
    one_mul]
/-- Explicit geometric rate $\rho \in (0, 1)$ in Hairer–Mattingly's discrete-time contraction. -/
def hairerMattinglyRate (γ H ε : ℝ) : ℝ :=
  let R₀ := 2 * H / (1 - γ) + 1; let β₀ := ε / (2 * (H + 1)); let γbar := γ + 2 * H / R₀
  max ((2 + β₀ * γbar * R₀) / (2 + β₀ * R₀)) (max (1 - ε / 2) γ)
/-- Explicit prefactor $c > 0$ in Hairer–Mattingly's $V$-uniform ergodicity bound. -/
def hairerMattinglyConst (γ H ε : ℝ) : ℝ :=
  let β₀ := ε / (2 * (H + 1)); (min 1 β₀)⁻¹ * (max 1 β₀ + (1 + β₀ * (H / (1 - γ))))
theorem hairerMattinglyRate_mem_Ioo {γ H ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hH0 : 0 ≤ H)
    (hε0 : 0 < ε) : hairerMattinglyRate γ H ε ∈ Ioo (0 : ℝ) 1 := by
  dsimp only [hairerMattinglyRate]
  set R₀ := 2 * H / (1 - γ) + 1; set β₀ := ε / (2 * (H + 1)); set γbar := γ + 2 * H / R₀
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hR₀_gt : 2 * H / (1 - γ) < R₀ := by dsimp [R₀]; linarith
  have hR₀_pos : 0 < R₀ := lt_of_le_of_lt (div_nonneg (by linarith) h1γ.le) hR₀_gt
  have hβ_pos : 0 < β₀ := div_pos hε0 (by linarith)
  have hγbar0 : 0 ≤ γbar := add_nonneg hγ0 (div_nonneg (by linarith) hR₀_pos.le)
  have h1 : 2 * H < R₀ * (1 - γ) := (div_lt_iff₀ h1γ).mp hR₀_gt
  have hγbar1 : γbar < 1 := by
    have h2 : 2 * H / R₀ < 1 - γ := (div_lt_iff₀ hR₀_pos).mpr (by linarith); dsimp [γbar]; linarith
  exact ⟨lt_of_lt_of_le (div_pos (by nlinarith [mul_nonneg (mul_pos hβ_pos hR₀_pos).le hγbar0])
    (by positivity)) (le_max_left _ _), max_lt ((div_lt_one (by positivity)).mpr
      (by nlinarith [mul_pos hβ_pos hR₀_pos])) (max_lt (by linarith) hγ1)⟩
theorem hairerMattinglyConst_pos {γ H ε : ℝ} (hγ1 : γ < 1) (hH0 : 0 ≤ H) (hε0 : 0 < ε) :
    0 < hairerMattinglyConst γ H ε := by
  dsimp only [hairerMattinglyConst]; have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hβ_pos : 0 < ε / (2 * (H + 1)) := div_pos hε0 (by linarith)
  exact mul_pos (inv_pos.mpr (lt_min zero_lt_one hβ_pos)) (by
    linarith [le_max_left 1 (ε / (2 * (H + 1))), mul_nonneg hβ_pos.le (div_nonneg hH0 h1γ.le)])
private lemma integrable_comp_of_drift_local {S : Type*} [MeasurableSpace S] {κ : Kernel S S}
    {V₀ : S → ℝ} (hV₀ : Measurable V₀) (hV0 : ∀ x, 0 ≤ V₀ x) {γ H : ℝ}
    (hdrift : ∀ x, Integrable V₀ (κ x) ∧ ∫ y, V₀ y ∂(κ x) ≤ γ * V₀ x + H)
    {μ : Measure S} [IsFiniteMeasure μ] (hVμ : Integrable V₀ μ) : Integrable V₀ (κ ∘ₘ μ) := by
  refine (Measure.integrable_comp_iff hV₀.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun x ↦ (hdrift x).1, ((hVμ.const_mul γ).add (integrable_const H)).mono'
      hV₀.norm.stronglyMeasurable.integral_kernel.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)⟩
  have hnorm_eq : (∫ y, ‖V₀ y‖ ∂κ x) = ∫ y, V₀ y ∂κ x :=
    integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [Real.norm_of_nonneg (hV0 y)])
  rw [Real.norm_eq_abs, hnorm_eq, abs_of_nonneg (integral_nonneg hV0)]; exact (hdrift x).2
private lemma weightedTVDist_bind_contraction_local {S : Type*} [MeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {V₀ : S → ℝ} (hV₀ : Measurable V₀) (hV0 : ∀ x, 0 ≤ V₀ x)
    {γ H ε : ℝ} {ν : Measure S} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hH0 : 0 ≤ H) (hε0 : 0 < ε)
    (hdrift : ∀ x, Integrable V₀ (κ x) ∧ ∫ y, V₀ y ∂(κ x) ≤ γ * V₀ x + H)
    (hmin : IsSmallSetDoeblinMinorized κ {x | V₀ x ≤ 2 * H / (1 - γ) + 1} ε ν)
    {μ₁ μ₂ : Measure S} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hV1 : Integrable V₀ μ₁) (hV2 : Integrable V₀ μ₂) :
    let β₀ := ε / (2 * (H + 1))
    weightedTVDist (fun z ↦ 1 + β₀ * V₀ z) (μ₁.bind κ) (μ₂.bind κ) ≤
      hairerMattinglyRate γ H ε * weightedTVDist (fun z ↦ 1 + β₀ * V₀ z) μ₁ μ₂ := by
  intro β₀; set R₀ := 2 * H / (1 - γ) + 1; set γbar := γ + 2 * H / R₀
  set ρ := hairerMattinglyRate γ H ε; have hρ_mem := hairerMattinglyRate_mem_Ioo hγ0 hγ1 hH0 hε0
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1; have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  have hβ_pos : 0 < β₀ := div_pos hε0 (by linarith)
  have hβH : β₀ * H ≤ ε / 2 := by
    have hH1 : 0 < H + 1 := by linarith
    rw [show β₀ * H = (ε / 2) * (H / (H + 1)) by dsimp [β₀]; field_simp [hH1.ne']]
    nlinarith [(div_le_one hH1).mpr (by linarith : H ≤ H + 1)]
  have hγbar1 : γbar < 1 := by
    have h1 : 2 * H < R₀ * (1 - γ) := (div_lt_iff₀ h1γ).mp (by dsimp [R₀]; linarith)
    have h2 : 2 * H / R₀ < 1 - γ := (div_lt_iff₀ hR₀_pos).mpr (by linarith); dsimp [γbar]; linarith
  set W : S → ℝ := fun z ↦ 1 + β₀ * V₀ z
  have hWm : Measurable W := measurable_const.add (hV₀.const_mul β₀)
  have hW0 : ∀ z, 0 ≤ W z := fun z ↦ by dsimp [W]; linarith [mul_nonneg hβ_pos.le (hV0 z)]
  have hpt : ∀ x y : S, weightedTVDist W (κ x) (κ y) ≤ ρ * (W x + W y) := fun x y ↦ by
    have hVx := (hdrift x).1; have hVy := (hdrift y).1
    have hW_eq := weightedTVDist_one_add_mul (μ := κ x) (ν := κ y) hV₀ hV0 hβ_pos.le hVx hVy
    have hV_le : weightedTVDist V₀ (κ x) (κ y) ≤ γ * (V₀ x + V₀ y) + 2 * H := by
      rw [weightedTVDist_eq_integral_sub_inf hV₀ hV0 hVx hVy]
      linarith [integral_mono_measure (μ := κ x - κ x ⊓ κ y) Measure.sub_le (ae_of_all _ hV0) hVx,
        integral_mono_measure (μ := κ y - κ x ⊓ κ y) Measure.sub_le (ae_of_all _ hV0) hVy,
        (hdrift x).2, (hdrift y).2]
    by_cases hC : V₀ x ≤ R₀ ∧ V₀ y ≤ R₀
    · have htv := hmin.tvDist_le hC.1 hC.2; have hρ2 : max (1 - ε / 2) γ ≤ ρ := le_max_right _ _
      have h1a : 1 - ε / 2 ≤ ρ := (le_max_left _ _).trans hρ2
      have hγρ : γ ≤ ρ := (le_max_right _ _).trans hρ2
      change weightedTVDist (fun z ↦ 1 + β₀ * V₀ z) _ _ ≤ ρ * ((1 + β₀ * V₀ x) + (1 + β₀ * V₀ y))
      rw [hW_eq]; nlinarith [mul_nonneg hβ_pos.le (add_nonneg (hV0 x) (hV0 y))]
    · have hSge : R₀ ≤ V₀ x + V₀ y := by
        rcases not_and_or.mp hC with hx | hy <;> linarith [hV0 x, hV0 y]
      have htv2 : tvDist (κ x) (κ y) ≤ 2 := tvDist_le_add.trans_eq
        (by norm_num [Measure.real, measure_univ])
      have hγS : γ * (V₀ x + V₀ y) + 2 * H ≤ γbar * (V₀ x + V₀ y) := by
        have h2H : 2 * H ≤ (2 * H / R₀) * (V₀ x + V₀ y) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hR₀_pos]; nlinarith
        dsimp [γbar]; nlinarith
      have hmain : 2 + β₀ * γbar * (V₀ x + V₀ y) ≤
          ((2 + β₀ * γbar * R₀) / (2 + β₀ * R₀)) * (2 + β₀ * (V₀ x + V₀ y)) := by
        have hdiff_ge : 0 ≤ 2 * β₀ * (1 - γbar) * (V₀ x + V₀ y - R₀) :=
          mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hβ_pos.le) (by linarith)) (by linarith)
        exact ((le_div_iff₀ (by positivity)).mpr (by nlinarith)).trans_eq
          (div_mul_eq_mul_div _ _ _).symm
      change weightedTVDist (fun z ↦ 1 + β₀ * V₀ z) _ _ ≤ ρ * ((1 + β₀ * V₀ x) + (1 + β₀ * V₀ y))
      rw [hW_eq]; refine (by nlinarith : tvDist (κ x) (κ y) + β₀ * weightedTVDist V₀ (κ x) (κ y) ≤
        2 + β₀ * γbar * (V₀ x + V₀ y)).trans (hmain.trans ?_)
      rw [show 2 + β₀ * (V₀ x + V₀ y) = (1 + β₀ * V₀ x) + (1 + β₀ * V₀ y) by ring]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg (hW0 x) (hW0 y))
  have hW1 : Integrable W μ₁ := (integrable_const 1).add (hV1.const_mul β₀)
  have hW2 : Integrable W μ₂ := (integrable_const 1).add (hV2.const_mul β₀)
  have hW_comp : ∀ (μ : Measure S) [IsFiniteMeasure μ], Integrable V₀ μ → Integrable W (κ ∘ₘ μ) :=
    fun _ _ hμ ↦ (integrable_const 1).add ((integrable_comp_of_drift_local hV₀ hV0 hdrift
      hμ).const_mul β₀)
  set σm : Measure S := μ₁ ⊓ μ₂; set P : Measure S := μ₁ - σm; set N : Measure S := μ₂ - σm
  have : IsFiniteMeasure σm := isFiniteMeasure_of_le μ₁ inf_le_left
  have : IsFiniteMeasure P := isFiniteMeasure_of_le μ₁ Measure.sub_le
  have : IsFiniteMeasure N := isFiniteMeasure_of_le μ₂ Measure.sub_le
  have hμ₁_eq : σm + P = μ₁ := add_comm σm P ▸ Measure.sub_add_cancel_of_le inf_le_left
  have hμ₂_eq : σm + N = μ₂ := add_comm σm N ▸ Measure.sub_add_cancel_of_le inf_le_right
  have hπ : IsCoupling ((P univ)⁻¹ • P.prod N) P N :=
    isCoupling_inv_smul_prod (sub_inf_univ_eq (by simp))
  refine (weightedTVDist_le_iff (hW_comp μ₁ hV1) (hW_comp μ₂ hV2)
    (mul_nonneg hρ_mem.1.le (weightedTVDist_nonneg W μ₁ μ₂))).mpr fun h hm hle ↦ ?_
  have hhk : ∀ (μ : Measure S) [IsFiniteMeasure μ], Integrable V₀ μ → Integrable h (κ ∘ₘ μ) :=
    fun μ _ hμ ↦ (hW_comp μ hμ).mono' hm.aestronglyMeasurable (ae_of_all _ hle)
  have hhσk := hhk σm (hV1.mono_measure inf_le_left)
  have hhPk := hhk P (hV1.mono_measure Measure.sub_le)
  have hhNk := hhk N (hV2.mono_measure Measure.sub_le); let g : S → ℝ := fun x ↦ ∫ z, h z ∂κ x
  have hgm : StronglyMeasurable g := hm.stronglyMeasurable.integral_kernel
  have hint_c : ∀ {μ : Measure S}, Integrable h (κ ∘ₘ μ) → Integrable g μ ∧
      ∫ z, h z ∂(κ ∘ₘ μ) = ∫ x, g x ∂μ := fun {μ} hh ↦ by
    have h' : Integrable h ((κ ∘ₖ Kernel.const Unit μ) ()) := by
      rwa [← Measure.comp_eq_comp_const_apply]
    exact ⟨by simpa [g, Kernel.const_apply] using h'.integral_comp, by
      rw [Measure.comp_eq_comp_const_apply]; simpa [g, Kernel.const_apply] using
        Kernel.integral_comp h'⟩
  have hdiff : ∫ z, h z ∂(κ ∘ₘ μ₁) - ∫ z, h z ∂(κ ∘ₘ μ₂) = ∫ x, g x ∂P - ∫ y, g y ∂N := by
    rw [← hμ₁_eq, ← hμ₂_eq, Measure.comp_add, Measure.comp_add, integral_add_measure hhσk hhPk,
      integral_add_measure hhσk hhNk, (hint_c hhPk).2, (hint_c hhNk).2]; ring
  have hg1π := hπ.integrable_comp_fst (hint_c hhPk).1
  have hg2π := hπ.integrable_comp_snd (hint_c hhNk).1
  have hW1π := hπ.integrable_comp_fst (hW1.mono_measure Measure.sub_le)
  have hW2π := hπ.integrable_comp_snd (hW2.mono_measure Measure.sub_le)
  change |∫ z, h z ∂(κ ∘ₘ μ₁) - ∫ z, h z ∂(κ ∘ₘ μ₂)| ≤ _
  rw [hdiff, ← hπ.integral_comp_fst hgm.aestronglyMeasurable,
    ← hπ.integral_comp_snd hgm.aestronglyMeasurable, ← integral_sub hg1π hg2π]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hg1π.sub hg2π).norm
    (show Integrable (fun p : S × S ↦ ρ * (W p.1 + W p.2)) _ from (hW1π.add hW2π).const_mul ρ)
    fun p ↦ (abs_integral_sub_le_weightedTVDist
      ((integrable_const 1).add ((hdrift p.1).1.const_mul β₀))
      ((integrable_const 1).add ((hdrift p.2).1.const_mul β₀)) hm hle).trans
      (hpt p.1 p.2)).trans_eq ?_)
  rw [integral_const_mul, integral_add hW1π hW2π, hπ.integral_comp_fst hWm.aestronglyMeasurable,
    hπ.integral_comp_snd hWm.aestronglyMeasurable,
    weightedTVDist_eq_integral_sub_inf hWm hW0 hW1 hW2]

/-- **Explicit Uniform $V$-Uniform Ergodicity Theorem** under Foster–Lyapunov drift and Doeblin
minorization on `{x | V x ≤ 2 * H / (1 - γ) + 2}`. -/
theorem uniform_isVUniformlyErgodic_of_drift_minorization {S : Type*} [MeasurableSpace S]
    [Nonempty S] {κ : Kernel S S} [IsMarkovKernel κ] {V : S → ℝ} (hV : Measurable V)
    (hV1 : ∀ x, 1 ≤ V x) {γ H ε : ℝ} {ν : Measure S} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hH0 : 0 ≤ H)
    (hε0 : 0 < ε) (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + H)
    (hmin : IsSmallSetDoeblinMinorized κ {x | V x ≤ 2 * H / (1 - γ) + 2} ε ν) :
    ∃! π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π ∧
      IsVUniformlyErgodic κ π V (hairerMattinglyConst γ H ε) (hairerMattinglyRate γ H ε) := by
  let V₀ : S → ℝ := fun x ↦ V x - 1; have hV₀_m : Measurable V₀ := hV.sub measurable_const
  have hV₀_0 : ∀ x, 0 ≤ V₀ x := fun x ↦ sub_nonneg.mpr (hV1 x)
  have hV_eq : ∀ x, V x = 1 + V₀ x := fun x ↦ by dsimp [V₀]; ring
  have hdrift₀ : ∀ x, Integrable V₀ (κ x) ∧ ∫ y, V₀ y ∂(κ x) ≤ γ * V₀ x + H := fun x ↦ by
    refine ⟨(hdrift x).1.sub (integrable_const 1), ?_⟩
    rw [integral_sub (hdrift x).1 (integrable_const 1), integral_const, probReal_univ, one_smul]
    dsimp [V₀]; linarith [(hdrift x).2]
  have hset_eq : {x : S | V₀ x ≤ 2 * H / (1 - γ) + 1} = {x : S | V x ≤ 2 * H / (1 - γ) + 2} := by
    ext x; dsimp [V₀]; constructor <;> intro hx <;> linarith
  have hmin₀ : IsSmallSetDoeblinMinorized κ {x | V₀ x ≤ 2 * H / (1 - γ) + 1} ε ν := hset_eq ▸ hmin
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  obtain ⟨π, ⟨hπ_prob, hπ_inv⟩, hπ_uniq⟩ := existsUnique_invariant_of_drift_minorization
    hV₀_m hV₀_0 hγ0 hγ1 hH0 (by linarith : 2 * H / (1 - γ) < 2 * H / (1 - γ) + 1) hε0 hdrift₀ hmin₀
  refine ⟨π, ⟨hπ_prob, hπ_inv, ?_⟩, fun π' ⟨h1, h2, _⟩ ↦ hπ_uniq π' ⟨h1, h2⟩⟩
  obtain ⟨hV₀_π, hV₀_π_le⟩ :=
    integrable_and_integral_le_of_drift_invariant hV₀_m hV₀_0 hγ1 hH0 hdrift₀ hπ_inv
  have hV_π : Integrable V π := (funext hV_eq) ▸ (integrable_const 1).add hV₀_π
  have hV₀_pow : ∀ (x : S) (k : ℕ), Integrable V₀ ((κ ^ k) x) := fun x k ↦ by
    induction k with
    | zero =>
      rw [pow_zero, Kernel.one_def, Kernel.id_apply]
      exact integrable_dirac' hV₀_m.stronglyMeasurable (by simp)
    | succ k ih =>
      rw [show (κ ^ (k + 1) : Kernel S S) x = κ ∘ₘ ((κ ^ k) x) by
        rw [pow_succ']; exact Kernel.comp_apply κ (κ ^ k) x]
      exact integrable_comp_of_drift_local hV₀_m hV₀_0 hdrift₀ ih
  have hV_pow : ∀ (x : S) (k : ℕ), Integrable V ((κ ^ k) x) := fun x k ↦
    (funext hV_eq) ▸ (integrable_const 1).add (hV₀_pow x k)
  have hρ_mem := hairerMattinglyRate_mem_Ioo hγ0 hγ1 hH0 hε0
  refine (isVUniformlyErgodic_iff κ π V _ _).mpr ⟨hπ_prob, hπ_inv, hV, hV1, hV_π, hV_pow,
    hairerMattinglyConst_pos hγ1 hH0 hε0, hρ_mem.1.le, hρ_mem.2, fun x k ↦ ?_⟩
  set β₀ := ε / (2 * (H + 1)); set ρ := hairerMattinglyRate γ H ε
  have hβ_pos : 0 < β₀ := div_pos hε0 (by linarith); have hcβ : 0 < min 1 β₀ :=
    lt_min zero_lt_one hβ_pos
  have hW_int : ∀ {μ : Measure S} [IsFiniteMeasure μ], Integrable V₀ μ →
      Integrable (fun y ↦ 1 + β₀ * V₀ y) μ := fun hμ ↦ (integrable_const 1).add (hμ.const_mul β₀)
  have hpow : weightedTVDist (fun y ↦ 1 + β₀ * V₀ y) ((κ ^ k : Kernel S S) ∘ₘ Measure.dirac x)
      ((κ ^ k : Kernel S S) ∘ₘ π) ≤
      ρ ^ k * weightedTVDist (fun y ↦ 1 + β₀ * V₀ y) (Measure.dirac x) π := by
    induction k with
    | zero => rw [pow_zero, Kernel.one_def, Measure.id_comp, Measure.id_comp, pow_zero, one_mul]
    | succ k ih =>
      have hk_x : Integrable V₀ ((κ ^ k : Kernel S S) ∘ₘ Measure.dirac x) := by
        rw [Measure.dirac_bind (κ ^ k).measurable x]; exact hV₀_pow x k
      have hk_π : Integrable V₀ ((κ ^ k : Kernel S S) ∘ₘ π) := by
        rw [hπ_inv.pow_comp k]; exact hV₀_π
      have hpow_eq : (κ ^ (k + 1) : Kernel S S) = κ ∘ₖ (κ ^ k) := pow_succ' κ k
      rw [hpow_eq, ← Measure.comp_assoc, ← Measure.comp_assoc, pow_succ']
      exact (weightedTVDist_bind_contraction_local hV₀_m hV₀_0 hγ0 hγ1 hH0 hε0 hdrift₀ hmin₀ hk_x
        hk_π).trans ((mul_le_mul_of_nonneg_left ih hρ_mem.1.le).trans_eq (mul_assoc _ _ _).symm)
  rw [Measure.dirac_bind (κ ^ k).measurable x, hπ_inv.pow_comp k] at hpow
  have hcmp := weightedTVDist_le_inv_mul_of_mul_le hcβ (hV_pow x k) hV_π
    (hW_int (hV₀_pow x k)) (hW_int hV₀_π) fun y ↦ by
      rw [hV_eq y]; nlinarith [min_le_left 1 β₀, min_le_right 1 β₀, hV₀_0 y]
  have hinit : weightedTVDist (fun y ↦ 1 + β₀ * V₀ y) (Measure.dirac x) π ≤
      (max 1 β₀ + (1 + β₀ * (H / (1 - γ)))) * V x := by
    refine (weightedTVDist_le_add_integral (fun y ↦ by linarith [mul_nonneg hβ_pos.le (hV₀_0 y)])
      (hW_int (integrable_dirac' hV₀_m.stronglyMeasurable (by simp))) (hW_int hV₀_π)).trans ?_
    rw [integral_dirac' (fun y ↦ 1 + β₀ * V₀ y) x
        (measurable_const.add (hV₀_m.const_mul β₀)).stronglyMeasurable,
      integral_add (integrable_const 1) (hV₀_π.const_mul β₀), integral_const, integral_const_mul,
      probReal_univ, one_smul, hV_eq x]
    nlinarith [le_max_left 1 β₀, le_max_right 1 β₀, hV₀_0 x,
      mul_nonneg hβ_pos.le (div_nonneg hH0 h1γ.le)]
  refine hcmp.trans ((mul_le_mul_of_nonneg_left
    (hpow.trans (mul_le_mul_of_nonneg_left hinit (pow_nonneg hρ_mem.1.le k)))
      (inv_nonneg.mpr hcβ.le)).trans_eq ?_)
  dsimp only [hairerMattinglyConst, β₀, ρ]; ring
/-- Dataset- and batch-independent Doeblin drift radius on the Hairer–Mattingly small set. -/
def gdSmallSetDriftRadius (d : ℕ) (α p m K η σ : ℝ) : ℝ :=
  let γ := 1 - η * m * p / 2; let H := gdSmallPDriftConst d α p η K σ
  Real.sqrt (((2 * H / (1 - γ) + 2) ^ (1 / p)) ^ 2 + 2 * η * K)
/-- Dataset- and batch-independent geometric convergence rate $\rho \in (0, 1)$ for noisy (S)GD. -/
def gdErgodicRate (d : ℕ) (α p m K η σ : ℝ) : ℝ :=
  hairerMattinglyRate (1 - η * m * p / 2) (gdSmallPDriftConst d α p η K σ)
    (stepMinorizationEps d α σ (gdSmallSetDriftRadius d α p m K η σ))
/-- Dataset- and batch-independent ergodic prefactor $c > 0$ for noisy (S)GD. -/
def gdErgodicConst (d : ℕ) (α p m K η σ : ℝ) : ℝ :=
  hairerMattinglyConst (1 - η * m * p / 2) (gdSmallPDriftConst d α p η K σ)
    (stepMinorizationEps d α σ (gdSmallSetDriftRadius d α p m K η σ))
theorem gdErgodicRate_mem_Ioo {d : ℕ} (hd : 1 ≤ d) {α p m K₁ K η σ : ℝ} (hm : 0 < m)
    (hK₁ : 0 < K₁) (hmK : m ≤ K₁) (hK : 0 ≤ K) (hα0 : 0 < α) (hα2 : α ≤ 2) (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hpα : p < α) (hη0 : 0 < η) (hη : η < min (m / K₁ ^ 2) (1 / m)) (hσ : 0 < σ) :
    gdErgodicRate d α p m K η σ ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨_, hβ_pos⟩ := one_sub_two_mul_add_sq_rpow_le hm hK₁ hmK hη0 hη hp0 hp1
  exact hairerMattinglyRate_mem_Ioo hβ_pos.le (by linarith [mul_pos (mul_pos hη0 hm) hp0])
    (gdSmallPDriftConst_pos hd hα0 hp0.le (by linarith) hpα hη0.le hK hσ.le).le
    (stepMinorizationEps_pos d hα0 hα2 hσ)
theorem gdErgodicConst_pos {d : ℕ} (hd : 1 ≤ d) {α p m K η σ : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hp0 : 0 < p) (hpα : p < α) (hη0 : 0 < η) (hσ : 0 < σ) :
    0 < gdErgodicConst d α p m K η σ :=
  hairerMattinglyConst_pos (by linarith [mul_pos (mul_pos hη0 hm) hp0])
    (gdSmallPDriftConst_pos hd hα0 hp0.le (by linarith) hpα hη0.le hK hσ.le).le
    (stepMinorizationEps_pos d hα0 hα2 hσ)
private lemma norm_sub_minibatchDrift_le_smallSetRadius {X : Type*} [PseudoMetricSpace X] {n d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {K₁ K₂ B m K η σ α p : ℝ} {X_n : Fin n → X}
    {Ω : Finset (Fin n)} {θstar : EuclideanSpace ℝ (Fin d)} (hΩ : Ω.Nonempty)
    (hf1 : IsPseudoLipschitzGrad f K₁ K₂) (hf2 : IsDissipativeLoss f B m K)
    (h0 : minibatchGrad f θstar X_n Ω = 0) (hp0 : 0 < p) (hη0 : 0 < η)
    (hη : η < min (m / K₁ ^ 2) (1 / m)) {θ : EuclideanSpace ℝ (Fin d)}
    (hV_le : lyapunovV θstar p θ ≤
      2 * gdSmallPDriftConst d α p η K σ / (1 - (1 - η * m * p / 2)) + 2) :
    ‖minibatchDrift f X_n Ω η θ - θstar‖ ≤ gdSmallSetDriftRadius d α p m K η σ := by
  set R_rhs := 2 * gdSmallPDriftConst d α p η K σ / (1 - (1 - η * m * p / 2)) + 2
  have hnorm_p := (norm_sub_rpow_le_lyapunovV θstar hp0.le θ).trans hV_le
  have hnorm_le : ‖θ - θstar‖ ≤ R_rhs ^ (1 / p) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hnorm_p
      (one_div_nonneg.mpr hp0.le)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
  have hK_mul : η * K₁ ^ 2 < m := (lt_div_iff₀ (sq_pos_of_pos hf1.k1_pos)).mp (lt_min_iff.mp hη).1
  have hsq := (norm_sub_minibatchDrift_sq_le hΩ hf1 hf2 h0 hη0.le θ).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (by nlinarith : 1 - 2 * η * m + η ^ 2 * K₁ ^ 2 ≤ 1)
      (sq_nonneg _)) _)
  rw [one_mul] at hsq
  simpa only [Real.sqrt_sq (norm_nonneg _), gdSmallSetDriftRadius] using Real.sqrt_le_sqrt
    (hsq.trans (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2) _))
private lemma ergodic_of_smallP_drift_and_minorized {d : ℕ} (hd : 1 ≤ d)
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel κ]
    {θstar : EuclideanSpace ℝ (Fin d)} {K₁ m K η σ α p : ℝ} (hm : 0 < m) (hK₁ : 0 < K₁)
    (hmK : m ≤ K₁) (hK : 0 ≤ K) (hα0 : 0 < α) (hα2 : α ≤ 2) (hσ : 0 < σ) (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hpα : p < α) (hη0 : 0 < η) (hη : η < min (m / K₁ ^ 2) (1 / m))
    (hdrift : ∀ θ, Integrable (lyapunovV θstar p) (κ θ) ∧ ∫ y, lyapunovV θstar p y ∂(κ θ) ≤
      (1 - η * m * p / 2) * lyapunovV θstar p θ + gdSmallPDriftConst d α p η K σ)
    (hmin : IsSmallSetDoeblinMinorized κ {θ | lyapunovV θstar p θ ≤
      2 * gdSmallPDriftConst d α p η K σ / (1 - (1 - η * m * p / 2)) + 2}
      (stepMinorizationEps d α σ (gdSmallSetDriftRadius d α p m K η σ))
      (ballUniformMeasure θstar)) :
    ∃! π : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure π ∧ κ.Invariant π ∧ IsVUniformlyErgodic κ π (lyapunovV θstar p)
        (gdErgodicConst d α p m K η σ) (gdErgodicRate d α p m K η σ) := by
  obtain ⟨_, hβ_pos⟩ := one_sub_two_mul_add_sq_rpow_le hm hK₁ hmK hη0 hη hp0 hp1
  exact uniform_isVUniformlyErgodic_of_drift_minorization (measurable_lyapunovV θstar p)
    (one_le_lyapunovV θstar hp0.le) hβ_pos.le (by linarith [mul_pos (mul_pos hη0 hm) hp0])
    (gdSmallPDriftConst_pos hd hα0 hp0.le (by linarith) hpα hη0.le hK hσ.le).le
    (stepMinorizationEps_pos d hα0 hα2 hσ) hdrift hmin

/-- Uniform $V_p$-ergodicity for `gdKernel` under `ermGrad f θstar X_n = 0`. -/
theorem gdKernel_ergodic_of_ermGrad_eq_zero {X : Type*} [PseudoMetricSpace X] {n d : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {K₁ K₂ B m K η σ α p : ℝ}
    {X_n : Fin n → X} {θstar : EuclideanSpace ℝ (Fin d)} (hf1 : IsPseudoLipschitzGrad f K₁ K₂)
    (hf2 : IsDissipativeLoss f B m K) (h0 : ermGrad f θstar X_n = 0) (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hσ : 0 < σ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hpα : p < α) (hη0 : 0 < η)
    (hη : η < min (m / K₁ ^ 2) (1 / m)) :
    ∃! π : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure π ∧ (gdKernel f hf1.differentiable X_n η σ α).Invariant π ∧
      IsVUniformlyErgodic (gdKernel f hf1.differentiable X_n η σ α) π (lyapunovV θstar p)
        (gdErgodicConst d α p m K η σ) (gdErgodicRate d α p m K η σ) := by
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := Finset.card_pos.mp (by simp; omega)
  have : Nonempty X := ⟨X_n ⟨0, by omega⟩⟩
  have hgd_eq : gdKernel f hf1.differentiable X_n η σ α = stepKernel
      (minibatchDrift f X_n Finset.univ η) (measurable_minibatchDrift f hf1.differentiable X_n
        Finset.univ η) (scaledNoiseLaw d α σ) := by
    ext θ A hA; rw [gdKernel_apply, stepKernel_apply, minibatchDrift_univ]
  exact ergodic_of_smallP_drift_and_minorized hd hf2.m_pos hf1.k1_pos
    (pseudoLipschitz_m_le_K1 hd hf1 hf2) hf2.k_nonneg hα0 hα2 hσ hp0 hp1 hpα hη0 hη
    (gdKernel_lyapunovV_drift_small_p_of_ermGrad_eq_zero hd hn hf1 hf2 h0 hα0 hα2 hσ.le hp0 hp1
      hpα hη0 hη)
    (hgd_eq ▸ isSmallSetDoeblinMinorized_stepKernel_of_norm_le _ _ θstar hα0 hα2 hσ fun _ hθ ↦
      norm_sub_minibatchDrift_le_smallSetRadius huniv hf1 hf2 (by simpa using h0) hp0 hη0 hη hθ)

/-- Uniform $V_p$-ergodicity for uniform size-$b$ minibatch SGD (Lemma 18). -/
theorem minibatchMixture_ergodic {X : Type*} [PseudoMetricSpace X] {n d b : ℕ} (hd : 1 ≤ d)
    (hb : 1 ≤ b) (hbn : b ≤ n) {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {K₁ K₂ B m K η σ α p : ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} (hf1 : IsPseudoLipschitzGrad f K₁ K₂)
    (hf2 : IsDissipativeLoss f B m K) (hstar : HasUniversalStablePoint f θstar) (hα0 : 0 < α)
    (hα2 : α ≤ 2) (hσ : 0 < σ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hpα : p < α) (hη0 : 0 < η)
    (hη : η < min (m / K₁ ^ 2) (1 / m)) (X_n : Fin n → X) :
    let κ := finsetAvgKernel (Finset.powersetCard b (Finset.univ : Finset (Fin n)))
      (fun Ω ↦ stepKernel (minibatchDrift f X_n Ω η)
        (measurable_minibatchDrift f hf1.differentiable X_n Ω η) (scaledNoiseLaw d α σ))
    ∃! π : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure π ∧ κ.Invariant π ∧ IsVUniformlyErgodic κ π (lyapunovV θstar p)
        (gdErgodicConst d α p m K η σ) (gdErgodicRate d α p m K η σ) := by
  intro κ; let s := Finset.powersetCard b (Finset.univ : Finset (Fin n))
  have hs : s.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hbn)
  have : IsMarkovKernel κ := isMarkovKernel_finsetAvgKernel s hs _
  have : Nonempty X := ⟨X_n ⟨0, by omega⟩⟩
  exact ergodic_of_smallP_drift_and_minorized hd hf2.m_pos hf1.k1_pos
    (pseudoLipschitz_m_le_K1 hd hf1 hf2) hf2.k_nonneg hα0 hα2 hσ hp0 hp1 hpα hη0 hη
    (minibatchMixture_lyapunovV_drift_small_p hd hb hbn hf1 hf2 hstar hα0 hα2 hσ.le hp0 hp1 hpα
      hη0 hη X_n)
    (isSmallSetDoeblinMinorized_finsetAvgKernel s hs _ fun Ω hΩ ↦
      isSmallSetDoeblinMinorized_stepKernel_of_norm_le _ _ θstar hα0 hα2 hσ fun _ hθ ↦
        norm_sub_minibatchDrift_le_smallSetRadius
          (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hΩ).2]; omega)) hf1 hf2
          (minibatchGrad_eq_zero_of_universalStablePoint hstar X_n Ω) hp0 hη0 hη hθ)

/-- **Lemma 8** of `arXiv:2403.02051v1`: $V_p$-uniform ergodicity of GD. -/
theorem lem_erg {X : Type*} [PseudoMetricSpace X] {n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {K₁ K₂ B m K η σ α p : ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} (hf1 : IsPseudoLipschitzGrad f K₁ K₂)
    (hf2 : IsDissipativeLoss f B m K) (hstar : HasUniversalStablePoint f θstar) (hα0 : 0 < α)
    (hα2 : α ≤ 2) (hσ : 0 < σ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hpα : p < α) (hη0 : 0 < η)
    (hη : η < min (m / K₁ ^ 2) (1 / m)) (X_n : Fin n → X) :
    ∃! π : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure π ∧ (gdKernel f hf1.differentiable X_n η σ α).Invariant π ∧
      IsVUniformlyErgodic (gdKernel f hf1.differentiable X_n η σ α) π (lyapunovV θstar p)
        (gdErgodicConst d α p m K η σ) (gdErgodicRate d α p m K η σ) :=
  gdKernel_ergodic_of_ermGrad_eq_zero hd hn hf1 hf2
    (ermGrad_eq_zero_of_universalStablePoint hstar X_n) hα0 hα2 hσ hp0 hp1 hpα hη0 hη
end DoeblinAndErgodicity
end Papers.arxiv_2403_02051
end
