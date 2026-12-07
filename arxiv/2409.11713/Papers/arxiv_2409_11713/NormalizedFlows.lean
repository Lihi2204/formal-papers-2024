module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim K. Ozaslan, Mihailo R. Jovanović,
   "From exponential to finite/fixed-time stability: Applications to optimization",
   arXiv:2409.11713, https://arxiv.org/abs/2409.11713. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2409_11713.StabilityDefs

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite- and Fixed-Time Stabilization via State-Dependent Scaling (Section 3)

Formalization of Section 3 of Ozaslan and Jovanović (`arXiv:2409.11713`):

1. **Normalized dynamics and scaling laws** (`normalizedField`, `finScaling`,
   `HasLowerGrowthBound`, `fxdScaling` corresponding to equations `(10)`–`(13)`).
2. **Global finite-time stabilization** (`theorem_fin`, Theorem 1,
   equation `(14)`).
3. **Global fixed-time stabilization** (`theorem_fxd_unsimplified` and `theorem_fxd`, Theorem 2,
   equation `(16)` under $k_2 \ge 1$, together with the counterexample
   `theorem_fxd_counterexample_small_k2` for $0 < k_2 < 1$).
4. **Lipschitz-gradient sufficient condition** (`grad_lower_of_lipschitzGrad_lyapunov`, Remark 2).
5. **Global existence and uniqueness of normalized trajectories** (`lemma_exst_uni_fin`,
   `lemma_exst_uni_fxd`, Lemma 4).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2409_11713

/-! ### 1. Normalized Vector Fields and Scaling Factors (Equations `(10)`–`(13)`) -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **State-dependent scaled (normalized) dynamics** $\dot{x} = \sigma(x) F(x)$
(equation `(10)`). -/
@[expose] def normalizedField (σ : E → ℝ) (F : E → E) (x : E) : E :=
  σ x • F x

@[simp]
theorem normalizedField_apply (σ : E → ℝ) (F : E → E) (x : E) :
    normalizedField σ F x = σ x • F x :=
  rfl

theorem normalizedField_def (σ : E → ℝ) (F : E → E) (x : E) :
    normalizedField σ F x = σ x • F x :=
  rfl

/-- **Finite-time scaling factor** (equation `(11)`):
$\sigma(x) = 0$ if $F(x) = 0$ and $\sigma(x) = \eta \|F(x)\|^{-\lambda}$ otherwise. -/
@[expose] noncomputable def finScaling (F : E → E) (η lam : ℝ) (x : E) : ℝ := by
  classical exact if F x = 0 then 0 else η * ‖F x‖ ^ (-lam)

omit [NormedSpace ℝ E] in
theorem finScaling_def (F : E → E) (η lam : ℝ) (x : E) :
    finScaling F η lam x = by classical exact if F x = 0 then 0 else η * ‖F x‖ ^ (-lam) :=
  rfl

omit [NormedSpace ℝ E] in
@[simp]
theorem finScaling_apply_zero (F : E → E) (η lam : ℝ) {x : E} (hx : F x = 0) :
    finScaling F η lam x = 0 := by
  classical simp [finScaling, hx]

omit [NormedSpace ℝ E] in
theorem finScaling_apply_of_ne_zero (F : E → E) (η lam : ℝ) {x : E} (hx : F x ≠ 0) :
    finScaling F η lam x = η * ‖F x‖ ^ (-lam) := by
  classical simp [finScaling, hx]

omit [NormedSpace ℝ E] in
theorem finScaling_nonneg (F : E → E) {η : ℝ} (hη : 0 ≤ η) (lam : ℝ) (x : E) :
    0 ≤ finScaling F η lam x := by
  by_cases hx : F x = 0
  · simp [hx]
  · rw [finScaling_apply_of_ne_zero F η lam hx]
    exact mul_nonneg hη (Real.rpow_nonneg (norm_nonneg _) _)

/-- **Polynomial lower growth bound** $\|F(x)\| \ge m \|x\|^\beta$
(equation `(12)`). -/
@[expose] def HasLowerGrowthBound (F : E → E) (m β : ℝ) : Prop :=
  ∀ x : E, m * ‖x‖ ^ β ≤ ‖F x‖

omit [NormedSpace ℝ E] in
theorem hasLowerGrowthBound_def (F : E → E) (m β : ℝ) :
    HasLowerGrowthBound F m β = ∀ x : E, m * ‖x‖ ^ β ≤ ‖F x‖ :=
  rfl

omit [NormedSpace ℝ E] in
theorem hasLowerGrowthBound_iff {F : E → E} {m β : ℝ} :
    HasLowerGrowthBound F m β ↔ ∀ x : E, m * ‖x‖ ^ β ≤ ‖F x‖ :=
  Iff.rfl

/-- **Fixed-time scaling factor** (equation `(13)`):
$\sigma(x) = 0$ if $F(x) = 0$ and $\sigma(x) = \eta_1 \|F(x)\|^{-\lambda_1} +
\eta_2 \|F(x)\|^{\lambda_2}$ otherwise. -/
@[expose] noncomputable def fxdScaling (F : E → E) (η₁ η₂ lam₁ lam₂ : ℝ) (x : E) : ℝ := by
  classical exact if F x = 0 then 0 else η₁ * ‖F x‖ ^ (-lam₁) + η₂ * ‖F x‖ ^ lam₂

omit [NormedSpace ℝ E] in
theorem fxdScaling_def (F : E → E) (η₁ η₂ lam₁ lam₂ : ℝ) (x : E) :
    fxdScaling F η₁ η₂ lam₁ lam₂ x = by
      classical exact if F x = 0 then 0 else η₁ * ‖F x‖ ^ (-lam₁) + η₂ * ‖F x‖ ^ lam₂ :=
  rfl

omit [NormedSpace ℝ E] in
@[simp]
theorem fxdScaling_apply_zero (F : E → E) (η₁ η₂ lam₁ lam₂ : ℝ) {x : E} (hx : F x = 0) :
    fxdScaling F η₁ η₂ lam₁ lam₂ x = 0 := by
  classical simp [fxdScaling, hx]

omit [NormedSpace ℝ E] in
theorem fxdScaling_apply_of_ne_zero (F : E → E) (η₁ η₂ lam₁ lam₂ : ℝ) {x : E} (hx : F x ≠ 0) :
    fxdScaling F η₁ η₂ lam₁ lam₂ x = η₁ * ‖F x‖ ^ (-lam₁) + η₂ * ‖F x‖ ^ lam₂ := by
  classical simp [fxdScaling, hx]

omit [NormedSpace ℝ E] in
theorem fxdScaling_nonneg (F : E → E) {η₁ η₂ : ℝ} (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂)
    (lam₁ lam₂ : ℝ) (x : E) :
    0 ≤ fxdScaling F η₁ η₂ lam₁ lam₂ x := by
  by_cases hx : F x = 0
  · simp [hx]
  · rw [fxdScaling_apply_of_ne_zero F η₁ η₂ lam₁ lam₂ hx]
    exact add_nonneg (mul_nonneg hη₁ (Real.rpow_nonneg (norm_nonneg _) _))
      (mul_nonneg hη₂ (Real.rpow_nonneg (norm_nonneg _) _))

end Definitions

/-! ### 2. Auxiliary Bounds for Quadratic Lyapunov Functions and Scaling Factors -/

section AuxiliaryBounds

private lemma ne_zero_of_quadraticLyapunov {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → E} {V : E → ℝ} {k₁ k₂ k₃ : ℝ}
    (hlyap : IsQuadraticLyapunov F V k₁ k₂ k₃) {z : E} (hz : z ≠ 0) :
    F z ≠ 0 := by
  intro hFz
  rw [isQuadraticLyapunov_iff] at hlyap
  obtain ⟨_, _, _, hk₃, _, _, hdec⟩ := hlyap
  have hle := hdec z
  rw [hFz, map_zero] at hle
  have hpos : 0 < k₃ * ‖z‖ ^ 2 := mul_pos hk₃ (sq_pos_of_pos (norm_pos_iff.mpr hz))
  linarith

private lemma fin_lyapunov_deriv_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {V : E → ℝ} {k₁ k₂ k₃ L η lam : ℝ}
    (hlyap : IsQuadraticLyapunov F V k₁ k₂ k₃) (hF0 : F 0 = 0)
    (hL : 0 < L) (hLip : ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hη : 0 < η) (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    {z : E} (hz : z ≠ 0) :
    fderiv ℝ V z (normalizedField (finScaling F η lam) F z) ≤
      -(k₃ * η / (L ^ lam * k₂ ^ (1 - lam / 2))) * (V z) ^ (1 - lam / 2) := by
  have hFz : F z ≠ 0 := ne_zero_of_quadraticLyapunov hlyap hz
  rw [isQuadraticLyapunov_iff] at hlyap
  obtain ⟨_, hk₁, hk₂, hk₃, _, hquad, hdec⟩ := hlyap
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hFz_pos : 0 < ‖F z‖ := norm_pos_iff.mpr hFz
  have hFz_le : ‖F z‖ ≤ L * ‖z‖ := by
    simpa [hF0] using hLip z 0
  have hrpow_ge : (L * ‖z‖) ^ (-lam) ≤ ‖F z‖ ^ (-lam) :=
    Real.rpow_le_rpow_of_nonpos hFz_pos hFz_le (by linarith)
  have hsplit : (L * ‖z‖) ^ (-lam) = L ^ (-lam) * ‖z‖ ^ (-lam) :=
    Real.mul_rpow hL.le hz_pos.le
  have hsig_ge : η * L ^ (-lam) * ‖z‖ ^ (-lam) ≤ finScaling F η lam z := by
    rw [finScaling_apply_of_ne_zero F η lam hFz]
    nlinarith [mul_le_mul_of_nonneg_left (hsplit ▸ hrpow_ge) hη.le]
  have hsig_nn : 0 ≤ finScaling F η lam z := finScaling_nonneg F hη.le lam z
  have hstep1 : fderiv ℝ V z (normalizedField (finScaling F η lam) F z) ≤
      -(k₃ * η / L ^ lam) * ‖z‖ ^ (2 - lam) := by
    rw [normalizedField_apply, map_smul, smul_eq_mul]
    have h1 : finScaling F η lam z * fderiv ℝ V z (F z) ≤
        finScaling F η lam z * (-k₃ * ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hdec z) hsig_nn
    have h2 : (η * L ^ (-lam) * ‖z‖ ^ (-lam)) * (k₃ * ‖z‖ ^ 2) ≤
        finScaling F η lam z * (k₃ * ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hsig_ge (by positivity)
    have hpow : ‖z‖ ^ (-lam) * ‖z‖ ^ (2 : ℝ) = ‖z‖ ^ (2 - lam) := by
      rw [← Real.rpow_add hz_pos]; congr 1; ring
    have hpow2 : ‖z‖ ^ (2 : ℝ) = ‖z‖ ^ (2 : ℕ) := Real.rpow_natCast ‖z‖ 2
    rw [div_eq_mul_inv]
    calc finScaling F η lam z * fderiv ℝ V z (F z)
        ≤ finScaling F η lam z * (-k₃ * ‖z‖ ^ 2) := h1
      _ = -(finScaling F η lam z * (k₃ * ‖z‖ ^ 2)) := by ring
      _ ≤ -((η * L ^ (-lam) * ‖z‖ ^ (-lam)) * (k₃ * ‖z‖ ^ 2)) := neg_le_neg h2
      _ = -(k₃ * η * (L ^ lam)⁻¹) * (‖z‖ ^ (-lam) * ‖z‖ ^ (2 : ℝ)) := by
          rw [Real.rpow_neg hL.le, hpow2]; ring
      _ = -(k₃ * η * (L ^ lam)⁻¹) * ‖z‖ ^ (2 - lam) := by rw [hpow]
  have hα_pos : 0 < 1 - lam / 2 := by linarith
  have hV_le : (V z) ^ (1 - lam / 2) ≤ k₂ ^ (1 - lam / 2) * ‖z‖ ^ (2 - lam) := by
    have h1 : (V z) ^ (1 - lam / 2) ≤ (k₂ * ‖z‖ ^ 2) ^ (1 - lam / 2) :=
      Real.rpow_le_rpow ((mul_nonneg hk₁.le (sq_nonneg _)).trans (hquad z).1)
        (hquad z).2 hα_pos.le
    rw [Real.mul_rpow hk₂.le (sq_nonneg _), ← Real.rpow_natCast ‖z‖ 2,
      ← Real.rpow_mul hz_pos.le] at h1
    simpa [show (2 : ℝ) * (1 - lam / 2) = 2 - lam by ring] using h1
  have hk₂_pos : 0 < k₂ ^ (1 - lam / 2) := Real.rpow_pos_of_pos hk₂ _
  have hL_pos : 0 < L ^ lam := Real.rpow_pos_of_pos hL _
  have hstep2 : (k₃ * η / (L ^ lam * k₂ ^ (1 - lam / 2))) * (V z) ^ (1 - lam / 2) ≤
      (k₃ * η / L ^ lam) * ‖z‖ ^ (2 - lam) := by
    calc (k₃ * η / (L ^ lam * k₂ ^ (1 - lam / 2))) * (V z) ^ (1 - lam / 2)
        ≤ (k₃ * η / (L ^ lam * k₂ ^ (1 - lam / 2))) * (k₂ ^ (1 - lam / 2) * ‖z‖ ^ (2 - lam)) :=
            mul_le_mul_of_nonneg_left hV_le (by positivity)
      _ = (k₃ * η / L ^ lam) * ‖z‖ ^ (2 - lam) := by
            field_simp [hL_pos.ne', hk₂_pos.ne']
  linarith

private lemma fxd_lyapunov_deriv_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {V : E → ℝ} {k₁ k₂ k₃ L m β η₁ η₂ lam₁ lam₂ : ℝ}
    (hlyap : IsQuadraticLyapunov F V k₁ k₂ k₃) (hF0 : F 0 = 0)
    (hL : 0 < L) (hLip : ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hm : 0 < m) (hβ : 0 < β) (hlow : HasLowerGrowthBound F m β)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hlam₁₀ : 0 < lam₁) (hlam₁₁ : lam₁ < 1) (hlam₂ : 0 < lam₂)
    {z : E} (hz : z ≠ 0) :
    fderiv ℝ V z (normalizedField (fxdScaling F η₁ η₂ lam₁ lam₂) F z) ≤
      -(k₃ * η₁ / (L ^ lam₁ * k₂ ^ (1 - lam₁ / 2))) * (V z) ^ (1 - lam₁ / 2) -
        (k₃ * η₂ * m ^ lam₂ / k₂ ^ (1 + β * lam₂ / 2)) * (V z) ^ (1 + β * lam₂ / 2) := by
  have hFz : F z ≠ 0 := ne_zero_of_quadraticLyapunov hlyap hz
  rw [isQuadraticLyapunov_iff] at hlyap
  obtain ⟨_, hk₁, hk₂, hk₃, _, hquad, hdec⟩ := hlyap
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hFz_pos : 0 < ‖F z‖ := norm_pos_iff.mpr hFz
  have hFz_le : ‖F z‖ ≤ L * ‖z‖ := by simpa [hF0] using hLip z 0
  have hrpow1 : L ^ (-lam₁) * ‖z‖ ^ (-lam₁) ≤ ‖F z‖ ^ (-lam₁) := by
    rw [← Real.mul_rpow hL.le hz_pos.le]
    exact Real.rpow_le_rpow_of_nonpos hFz_pos hFz_le (by linarith)
  have hrpow2 : m ^ lam₂ * ‖z‖ ^ (β * lam₂) ≤ ‖F z‖ ^ lam₂ := by
    rw [Real.rpow_mul hz_pos.le, ← Real.mul_rpow hm.le (Real.rpow_nonneg hz_pos.le _)]
    exact Real.rpow_le_rpow (by positivity) (hlow z) hlam₂.le
  have hsig_ge :
      η₁ * L ^ (-lam₁) * ‖z‖ ^ (-lam₁) + η₂ * m ^ lam₂ * ‖z‖ ^ (β * lam₂) ≤
        fxdScaling F η₁ η₂ lam₁ lam₂ z := by
    rw [fxdScaling_apply_of_ne_zero F η₁ η₂ lam₁ lam₂ hFz]
    have h1 := mul_le_mul_of_nonneg_left hrpow1 hη₁.le
    have h2 := mul_le_mul_of_nonneg_left hrpow2 hη₂.le
    linarith
  have hsig_nn : 0 ≤ fxdScaling F η₁ η₂ lam₁ lam₂ z :=
    fxdScaling_nonneg F hη₁.le hη₂.le lam₁ lam₂ z
  have hpow_nat : ‖z‖ ^ (2 : ℝ) = ‖z‖ ^ (2 : ℕ) := Real.rpow_natCast ‖z‖ 2
  have hpow1 : ‖z‖ ^ (-lam₁) * ‖z‖ ^ (2 : ℝ) = ‖z‖ ^ (2 - lam₁) := by
    rw [← Real.rpow_add hz_pos]; congr 1; ring
  have hpow2 : ‖z‖ ^ (β * lam₂) * ‖z‖ ^ (2 : ℝ) = ‖z‖ ^ (2 + β * lam₂) := by
    rw [← Real.rpow_add hz_pos]; congr 1; ring
  have hstep1 : fderiv ℝ V z (normalizedField (fxdScaling F η₁ η₂ lam₁ lam₂) F z) ≤
      -(k₃ * η₁ / L ^ lam₁) * ‖z‖ ^ (2 - lam₁) -
        (k₃ * η₂ * m ^ lam₂) * ‖z‖ ^ (2 + β * lam₂) := by
    rw [normalizedField_apply, map_smul, smul_eq_mul]
    have h1 : fxdScaling F η₁ η₂ lam₁ lam₂ z * fderiv ℝ V z (F z) ≤
        fxdScaling F η₁ η₂ lam₁ lam₂ z * (-k₃ * ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hdec z) hsig_nn
    have h2 : (η₁ * L ^ (-lam₁) * ‖z‖ ^ (-lam₁) + η₂ * m ^ lam₂ * ‖z‖ ^ (β * lam₂)) *
        (k₃ * ‖z‖ ^ 2) ≤ fxdScaling F η₁ η₂ lam₁ lam₂ z * (k₃ * ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hsig_ge (by positivity)
    calc fxdScaling F η₁ η₂ lam₁ lam₂ z * fderiv ℝ V z (F z)
        ≤ fxdScaling F η₁ η₂ lam₁ lam₂ z * (-k₃ * ‖z‖ ^ 2) := h1
      _ = -(fxdScaling F η₁ η₂ lam₁ lam₂ z * (k₃ * ‖z‖ ^ 2)) := by ring
      _ ≤ -((η₁ * L ^ (-lam₁) * ‖z‖ ^ (-lam₁) + η₂ * m ^ lam₂ * ‖z‖ ^ (β * lam₂)) *
            (k₃ * ‖z‖ ^ 2)) := neg_le_neg h2
      _ = -(k₃ * η₁ * (L ^ lam₁)⁻¹) * (‖z‖ ^ (-lam₁) * ‖z‖ ^ (2 : ℝ)) -
            (k₃ * η₂ * m ^ lam₂) * (‖z‖ ^ (β * lam₂) * ‖z‖ ^ (2 : ℝ)) := by
          rw [Real.rpow_neg hL.le, hpow_nat]; ring
      _ = -(k₃ * η₁ / L ^ lam₁) * ‖z‖ ^ (2 - lam₁) -
            (k₃ * η₂ * m ^ lam₂) * ‖z‖ ^ (2 + β * lam₂) := by
          rw [hpow1, hpow2, div_eq_mul_inv]
  have hα₁_pos : 0 < 1 - lam₁ / 2 := by linarith
  have hα₂_pos : 0 < 1 + β * lam₂ / 2 := by positivity
  have hV_nn : 0 ≤ V z :=
    (mul_nonneg hk₁.le (sq_nonneg _)).trans (hquad z).1
  have hV1 : (V z) ^ (1 - lam₁ / 2) ≤ k₂ ^ (1 - lam₁ / 2) * ‖z‖ ^ (2 - lam₁) := by
    have h1 : (V z) ^ (1 - lam₁ / 2) ≤ (k₂ * ‖z‖ ^ 2) ^ (1 - lam₁ / 2) :=
      Real.rpow_le_rpow hV_nn (hquad z).2 hα₁_pos.le
    rw [Real.mul_rpow hk₂.le (sq_nonneg _), ← hpow_nat, ← Real.rpow_mul hz_pos.le] at h1
    simpa [show (2 : ℝ) * (1 - lam₁ / 2) = 2 - lam₁ by ring] using h1
  have hV2 : (V z) ^ (1 + β * lam₂ / 2) ≤ k₂ ^ (1 + β * lam₂ / 2) * ‖z‖ ^ (2 + β * lam₂) := by
    have h1 : (V z) ^ (1 + β * lam₂ / 2) ≤ (k₂ * ‖z‖ ^ 2) ^ (1 + β * lam₂ / 2) :=
      Real.rpow_le_rpow hV_nn (hquad z).2 hα₂_pos.le
    rw [Real.mul_rpow hk₂.le (sq_nonneg _), ← hpow_nat, ← Real.rpow_mul hz_pos.le] at h1
    simpa [show (2 : ℝ) * (1 + β * lam₂ / 2) = 2 + β * lam₂ by ring] using h1
  have hL_pos : 0 < L ^ lam₁ := Real.rpow_pos_of_pos hL _
  have hk₂₁_pos : 0 < k₂ ^ (1 - lam₁ / 2) := Real.rpow_pos_of_pos hk₂ _
  have hk₂₂_pos : 0 < k₂ ^ (1 + β * lam₂ / 2) := Real.rpow_pos_of_pos hk₂ _
  have hb1 : (k₃ * η₁ / (L ^ lam₁ * k₂ ^ (1 - lam₁ / 2))) * (V z) ^ (1 - lam₁ / 2) ≤
      (k₃ * η₁ / L ^ lam₁) * ‖z‖ ^ (2 - lam₁) := by
    calc (k₃ * η₁ / (L ^ lam₁ * k₂ ^ (1 - lam₁ / 2))) * (V z) ^ (1 - lam₁ / 2)
        ≤ (k₃ * η₁ / (L ^ lam₁ * k₂ ^ (1 - lam₁ / 2))) *
            (k₂ ^ (1 - lam₁ / 2) * ‖z‖ ^ (2 - lam₁)) :=
          mul_le_mul_of_nonneg_left hV1 (by positivity)
      _ = (k₃ * η₁ / L ^ lam₁) * ‖z‖ ^ (2 - lam₁) := by
          field_simp [hL_pos.ne', hk₂₁_pos.ne']
  have hb2 : (k₃ * η₂ * m ^ lam₂ / k₂ ^ (1 + β * lam₂ / 2)) * (V z) ^ (1 + β * lam₂ / 2) ≤
      (k₃ * η₂ * m ^ lam₂) * ‖z‖ ^ (2 + β * lam₂) := by
    calc (k₃ * η₂ * m ^ lam₂ / k₂ ^ (1 + β * lam₂ / 2)) * (V z) ^ (1 + β * lam₂ / 2)
        ≤ (k₃ * η₂ * m ^ lam₂ / k₂ ^ (1 + β * lam₂ / 2)) *
            (k₂ ^ (1 + β * lam₂ / 2) * ‖z‖ ^ (2 + β * lam₂)) :=
          mul_le_mul_of_nonneg_left hV2 (by positivity)
      _ = (k₃ * η₂ * m ^ lam₂) * ‖z‖ ^ (2 + β * lam₂) := by
          field_simp [hk₂₂_pos.ne']
  linarith

end AuxiliaryBounds

/-! ### 3. Main Stabilization Theorems (Theorems 1 and 2) and Counterexample -/

section MainTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]

/-- **Theorem 1** (Section 3, equation `(14)`): if the origin is globally exponentially
stable for $\dot{x} = F(x)$ with quadratic Lyapunov function $V$ and parameters $(k_1, k_2, k_3)$,
and $F$ is globally $L$-Lipschitz ($L > 0$) with $F(0) = 0$, then the origin is globally
finite-time stable for $\dot{x} = \sigma(x) F(x)$ with scaling `(11)`, and for every trajectory $x$,
$$T(x(0)) \le \frac{2 k_2 L^\lambda}{k_3 \eta \lambda} \|x(0)\|^\lambda.$$ -/
theorem theorem_fin {F : H → H} {V : H → ℝ} {k₁ k₂ k₃ L η lam : ℝ}
    (hlyap : IsQuadraticLyapunov F V k₁ k₂ k₃) (hF0 : F 0 = 0)
    (hL : 0 < L) (hLip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hη : 0 < η) (hlam₀ : 0 < lam) (hlam₁ : lam < 1) :
    IsGloballyFiniteTimeStable (normalizedField (finScaling F η lam) F) ∧
      ∀ x : ℝ → H, ODE.IsGlobalForwardODESol (normalizedField (finScaling F η lam) F)
          Set.univ (x 0) x →
        (∀ t ≥ (2 * k₂ * L ^ lam / (k₃ * η * lam)) * ‖x 0‖ ^ lam, x t = 0) ∧
        settlingTime x 0 ≤ (2 * k₂ * L ^ lam / (k₃ * η * lam)) * ‖x 0‖ ^ lam := by
  rw [isQuadraticLyapunov_iff] at hlyap
  obtain ⟨hV_cd, hk₁, hk₂, hk₃, hV0, hquad, _⟩ := hlyap
  let α : ℝ := 1 - lam / 2
  let c : ℝ := k₃ * η / (L ^ lam * k₂ ^ α)
  have hα₀ : 0 < α := by dsimp [α]; linarith
  have hα₁ : α < 1 := by dsimp [α]; linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have hfin := lemma_fin (F := normalizedField (finScaling F η lam) F) (V := V) hc hα₀ hα₁
    (hV_cd.continuous)
    ⟨hV0, fun z hz ↦ lt_of_lt_of_le
      (mul_pos hk₁ (sq_pos_of_pos (norm_pos_iff.mpr hz))) (hquad z).1⟩
    (fun R ↦ ⟨Real.sqrt (max R 0 / k₁) + 1, by positivity, fun z hz ↦ by
      have h1 : Real.sqrt (max R 0 / k₁) ≤ ‖z‖ := by linarith
      have h2 : max R 0 / k₁ ≤ ‖z‖ ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt (by positivity)] at this
      have h3 : max R 0 ≤ k₁ * ‖z‖ ^ 2 := by linarith [(div_le_iff₀ hk₁).mp h2]
      exact (le_max_left R 0).trans (h3.trans (hquad z).1)⟩)
    (fun z hz ↦ ⟨fderiv ℝ V z, (hV_cd.differentiable one_ne_zero z).hasFDerivAt,
      fin_lyapunov_deriv_bound ⟨hV_cd, hk₁, hk₂, hk₃, hV0, hquad, ‹_›⟩
        hF0 hL hLip hη hlam₀ hlam₁ hz⟩)
  refine ⟨hfin.1, fun x hx ↦ ?_⟩
  obtain ⟨hvan, hsettle⟩ := hfin.2 x hx
  have hbound_le : V (x 0) ^ (1 - α) / (c * (1 - α)) ≤
      (2 * k₂ * L ^ lam / (k₃ * η * lam)) * ‖x 0‖ ^ lam := by
    have h1α : 1 - α = lam / 2 := by dsimp [α]; ring
    have hV_nn : 0 ≤ V (x 0) := (mul_nonneg hk₁.le (sq_nonneg _)).trans (hquad (x 0)).1
    have hV_rpow : V (x 0) ^ (lam / 2) ≤ k₂ ^ (lam / 2) * ‖x 0‖ ^ lam := by
      have h1 : V (x 0) ^ (lam / 2) ≤ (k₂ * ‖x 0‖ ^ 2) ^ (lam / 2) :=
        Real.rpow_le_rpow hV_nn (hquad (x 0)).2 (by linarith)
      rcases eq_or_ne (x 0) 0 with hx0 | hx0
      · simp [hx0, hV0, Real.zero_rpow (by linarith : lam / 2 ≠ 0), Real.zero_rpow hlam₀.ne']
      · have hx0_pos : 0 < ‖x 0‖ := norm_pos_iff.mpr hx0
        rw [Real.mul_rpow hk₂.le (sq_nonneg _), ← Real.rpow_natCast ‖x 0‖ 2,
          ← Real.rpow_mul hx0_pos.le] at h1
        simpa [show (2 : ℝ) * (lam / 2) = lam by ring] using h1
    have hL_pos : 0 < L ^ lam := Real.rpow_pos_of_pos hL _
    have hk₂α_pos : 0 < k₂ ^ α := Real.rpow_pos_of_pos hk₂ _
    have hk₂_split : k₂ ^ α * k₂ ^ (lam / 2) = k₂ := by
      rw [← Real.rpow_add hk₂]
      simp [α]
    rw [h1α]
    dsimp [c]
    calc V (x 0) ^ (lam / 2) / (k₃ * η / (L ^ lam * k₂ ^ α) * (lam / 2))
        = (2 * k₂ ^ α * L ^ lam / (k₃ * η * lam)) * V (x 0) ^ (lam / 2) := by
            field_simp [hk₃.ne', hη.ne', hlam₀.ne', hL_pos.ne', hk₂α_pos.ne']
      _ ≤ (2 * k₂ ^ α * L ^ lam / (k₃ * η * lam)) * (k₂ ^ (lam / 2) * ‖x 0‖ ^ lam) :=
            mul_le_mul_of_nonneg_left hV_rpow (by positivity)
      _ = (2 * (k₂ ^ α * k₂ ^ (lam / 2)) * L ^ lam / (k₃ * η * lam)) * ‖x 0‖ ^ lam := by ring
      _ = (2 * k₂ * L ^ lam / (k₃ * η * lam)) * ‖x 0‖ ^ lam := by rw [hk₂_split]
  exact ⟨fun t ht ↦ hvan t (hbound_le.trans ht), hsettle.trans hbound_le⟩

/-- **Theorem 2 (exact unsimplified bound)** (Section 3, intermediate bound in proof):
for all $k_2 > 0$, the origin is globally fixed-time stable for $\dot{x} = \sigma(x) F(x)$ with
scaling `(13)` and uniform settling-time bound
$$\bar{T} < \frac{2 L^{\lambda_1} k_2^{1 - \lambda_1/2}}{k_3 \eta_1 \lambda_1} +
\frac{2 k_2^{1 + \beta\lambda_2/2}}{k_3 \eta_2 m^{\lambda_2} \beta \lambda_2}.$$ -/
theorem theorem_fxd_unsimplified {F : H → H} {V : H → ℝ} {k₁ k₂ k₃ L m β η₁ η₂ lam₁ lam₂ : ℝ}
    (hlyap : IsQuadraticLyapunov F V k₁ k₂ k₃) (hF0 : F 0 = 0)
    (hL : 0 < L) (hLip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hm : 0 < m) (hβ : 0 < β) (hlow : HasLowerGrowthBound F m β)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hlam₁₀ : 0 < lam₁) (hlam₁₁ : lam₁ < 1) (hlam₂ : 0 < lam₂) :
    IsGloballyFixedTimeStable (normalizedField (fxdScaling F η₁ η₂ lam₁ lam₂) F) ∧
      ∃ Tbar ≥ (0 : ℝ),
        Tbar < 2 * L ^ lam₁ * k₂ ^ (1 - lam₁ / 2) / (k₃ * η₁ * lam₁) +
          2 * k₂ ^ (1 + β * lam₂ / 2) / (k₃ * η₂ * m ^ lam₂ * β * lam₂) ∧
        (∀ x : ℝ → H, ODE.IsGlobalForwardODESol
            (normalizedField (fxdScaling F η₁ η₂ lam₁ lam₂) F) Set.univ (x 0) x →
          (∀ t ≥ Tbar, x t = 0) ∧ settlingTime x 0 ≤ Tbar) ∧
        (∀ sol : H → ℝ → H,
          (∀ x₀ : H, ODE.IsGlobalForwardODESol
            (normalizedField (fxdScaling F η₁ η₂ lam₁ lam₂) F) Set.univ x₀ (sol x₀)) →
          sSup (Set.range fun x₀ : H ↦ settlingTime (sol x₀) 0) <
            2 * L ^ lam₁ * k₂ ^ (1 - lam₁ / 2) / (k₃ * η₁ * lam₁) +
              2 * k₂ ^ (1 + β * lam₂ / 2) / (k₃ * η₂ * m ^ lam₂ * β * lam₂)) := by
  rw [isQuadraticLyapunov_iff] at hlyap
  obtain ⟨hV_cd, hk₁, hk₂, hk₃, hV0, hquad, _⟩ := hlyap
  let α₁ : ℝ := 1 - lam₁ / 2
  let α₂ : ℝ := 1 + β * lam₂ / 2
  let c₁ : ℝ := k₃ * η₁ / (L ^ lam₁ * k₂ ^ α₁)
  let c₂ : ℝ := k₃ * η₂ * m ^ lam₂ / k₂ ^ α₂
  have hα₁₀ : 0 < α₁ := by dsimp [α₁]; linarith
  have hα₁₁ : α₁ < 1 := by dsimp [α₁]; linarith
  have hα₂ : 1 < α₂ := by dsimp [α₂]; linarith [mul_pos hβ hlam₂]
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  have hfxd := lemma_fxd (F := normalizedField (fxdScaling F η₁ η₂ lam₁ lam₂) F) (V := V)
    hc₁ hc₂ hα₁₀ hα₁₁ hα₂ hV_cd.continuous
    ⟨hV0, fun z hz ↦ lt_of_lt_of_le
      (mul_pos hk₁ (sq_pos_of_pos (norm_pos_iff.mpr hz))) (hquad z).1⟩
    (fun R ↦ ⟨Real.sqrt (max R 0 / k₁) + 1, by positivity, fun z hz ↦ by
      have h1 : Real.sqrt (max R 0 / k₁) ≤ ‖z‖ := by linarith
      have h2 : max R 0 / k₁ ≤ ‖z‖ ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt (by positivity)] at this
      have h3 : max R 0 ≤ k₁ * ‖z‖ ^ 2 := by linarith [(div_le_iff₀ hk₁).mp h2]
      exact (le_max_left R 0).trans (h3.trans (hquad z).1)⟩)
    (fun z hz ↦ ⟨fderiv ℝ V z, (hV_cd.differentiable one_ne_zero z).hasFDerivAt,
      fxd_lyapunov_deriv_bound ⟨hV_cd, hk₁, hk₂, hk₃, hV0, hquad, ‹_›⟩
        hF0 hL hLip hm hβ hlow hη₁ hη₂ hlam₁₀ hlam₁₁ hlam₂ hz⟩)
  have hL_pos : 0 < L ^ lam₁ := Real.rpow_pos_of_pos hL _
  have hm_pos : 0 < m ^ lam₂ := Real.rpow_pos_of_pos hm _
  have hk₂₁_pos : 0 < k₂ ^ α₁ := Real.rpow_pos_of_pos hk₂ _
  have hk₂₂_pos : 0 < k₂ ^ α₂ := Real.rpow_pos_of_pos hk₂ _
  have hrhs : 1 / (c₁ * (1 - α₁)) + 1 / (c₂ * (α₂ - 1)) =
      2 * L ^ lam₁ * k₂ ^ (1 - lam₁ / 2) / (k₃ * η₁ * lam₁) +
        2 * k₂ ^ (1 + β * lam₂ / 2) / (k₃ * η₂ * m ^ lam₂ * β * lam₂) := by
    have h1 : 1 - α₁ = lam₁ / 2 := by dsimp [α₁]; ring
    have h2 : α₂ - 1 = β * lam₂ / 2 := by dsimp [α₂]; ring
    rw [h1, h2]
    dsimp [c₁, c₂, α₁, α₂]
    congr 1
    · field_simp [hk₃.ne', hη₁.ne', hlam₁₀.ne', hL_pos.ne', hk₂₁_pos.ne']
    · field_simp [hk₃.ne', hη₂.ne', hm_pos.ne', hβ.ne', hlam₂.ne', hk₂₂_pos.ne']
  obtain ⟨hstab, Tbar, hTbar_nn, hTbar_lt, htraj, hsup⟩ := hfxd
  refine ⟨hstab, Tbar, hTbar_nn, ?_, htraj, ?_⟩
  · rwa [hrhs] at hTbar_lt
  · intro sol hsol
    rw [← hrhs]
    exact hsup sol hsol

/-- **Theorem 2** (Section 3, equation `(16)`): under $k_2 \ge 1$ (always achievable
without loss of generality by rescaling $V$), the uniform settling time of
$\dot{x} = \sigma_{\mathrm{fxd}}(x) F(x)$ satisfies
$$\bar{T} \le \frac{2 k_2^{1 + \beta\lambda_2/2}}{k_3}
\left(\frac{2 L^{\lambda_1}}{\eta_1 \lambda_1} +
\frac{1}{\eta_2 m^{\lambda_2} \beta \lambda_2}\right).$$ -/
theorem theorem_fxd {F : H → H} {V : H → ℝ} {k₁ k₂ k₃ L m β η₁ η₂ lam₁ lam₂ : ℝ}
    (hlyap : IsQuadraticLyapunov F V k₁ k₂ k₃) (hF0 : F 0 = 0) (hk₂_ge : 1 ≤ k₂)
    (hL : 0 < L) (hLip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hm : 0 < m) (hβ : 0 < β) (hlow : HasLowerGrowthBound F m β)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hlam₁₀ : 0 < lam₁) (hlam₁₁ : lam₁ < 1) (hlam₂ : 0 < lam₂) :
    IsGloballyFixedTimeStable (normalizedField (fxdScaling F η₁ η₂ lam₁ lam₂) F) ∧
      ∃ Tbar ≥ (0 : ℝ),
        Tbar ≤ (2 * k₂ ^ (1 + β * lam₂ / 2) / k₃) *
          (2 * L ^ lam₁ / (η₁ * lam₁) + 1 / (η₂ * m ^ lam₂ * β * lam₂)) ∧
        (∀ x : ℝ → H, ODE.IsGlobalForwardODESol
            (normalizedField (fxdScaling F η₁ η₂ lam₁ lam₂) F) Set.univ (x 0) x →
          (∀ t ≥ Tbar, x t = 0) ∧ settlingTime x 0 ≤ Tbar) := by
  obtain ⟨hstab, Tbar, hTbar_nn, hTbar_lt, htraj, _⟩ :=
    theorem_fxd_unsimplified hlyap hF0 hL hLip hm hβ hlow hη₁ hη₂ hlam₁₀ hlam₁₁ hlam₂
  rw [isQuadraticLyapunov_iff] at hlyap
  obtain ⟨_, _, _, hk₃, _, _, _⟩ := hlyap
  have hα_le : 1 - lam₁ / 2 ≤ 1 + β * lam₂ / 2 := by
    have : 0 < β * lam₂ / 2 := by positivity
    linarith
  have hk₂_pow : k₂ ^ (1 - lam₁ / 2) ≤ k₂ ^ (1 + β * lam₂ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hk₂_ge hα_le
  have hterm1 : 2 * L ^ lam₁ * k₂ ^ (1 - lam₁ / 2) / (k₃ * η₁ * lam₁) ≤
      (2 * k₂ ^ (1 + β * lam₂ / 2) / k₃) * (2 * L ^ lam₁ / (η₁ * lam₁)) := by
    have hL_pos : 0 < L ^ lam₁ := Real.rpow_pos_of_pos hL _
    have hk₂_pos : 0 ≤ k₂ ^ (1 + β * lam₂ / 2) :=
      Real.rpow_nonneg (zero_le_one.trans hk₂_ge) _
    have h1 : 2 * L ^ lam₁ * k₂ ^ (1 - lam₁ / 2) / (k₃ * η₁ * lam₁) ≤
        2 * L ^ lam₁ * k₂ ^ (1 + β * lam₂ / 2) / (k₃ * η₁ * lam₁) := by gcongr
    have h2 : 2 * L ^ lam₁ * k₂ ^ (1 + β * lam₂ / 2) / (k₃ * η₁ * lam₁) ≤
        4 * L ^ lam₁ * k₂ ^ (1 + β * lam₂ / 2) / (k₃ * η₁ * lam₁) := by gcongr; norm_num
    calc 2 * L ^ lam₁ * k₂ ^ (1 - lam₁ / 2) / (k₃ * η₁ * lam₁)
        ≤ 4 * L ^ lam₁ * k₂ ^ (1 + β * lam₂ / 2) / (k₃ * η₁ * lam₁) := h1.trans h2
      _ = (2 * k₂ ^ (1 + β * lam₂ / 2) / k₃) * (2 * L ^ lam₁ / (η₁ * lam₁)) := by ring
  have hterm2 : 2 * k₂ ^ (1 + β * lam₂ / 2) / (k₃ * η₂ * m ^ lam₂ * β * lam₂) =
      (2 * k₂ ^ (1 + β * lam₂ / 2) / k₃) * (1 / (η₂ * m ^ lam₂ * β * lam₂)) := by ring
  refine ⟨hstab, Tbar, hTbar_nn, ?_, htraj⟩
  linarith [show (2 * k₂ ^ (1 + β * lam₂ / 2) / k₃) *
      (2 * L ^ lam₁ / (η₁ * lam₁) + 1 / (η₂ * m ^ lam₂ * β * lam₂)) =
    (2 * k₂ ^ (1 + β * lam₂ / 2) / k₃) * (2 * L ^ lam₁ / (η₁ * lam₁)) +
      (2 * k₂ ^ (1 + β * lam₂ / 2) / k₃) * (1 / (η₂ * m ^ lam₂ * β * lam₂)) by ring]

/-- **Counterexample to unscaled formula `(16)` when $0 < k_2 < 1$**
(`README.md#formalization-notes`):
on $\mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`) with $F(x) = -x$, $V(x) = 10^{-4}\|x\|^2$,
$(k_1, k_2, k_3) = (10^{-4}, 10^{-4}, 2\cdot 10^{-4})$, $(L, m, \beta) = (1, 1, 1)$, and
$(\eta_1, \eta_2, \lambda_1, \lambda_2) = (1, 1, 1/2, 2)$, every hypothesis of Theorem 2 holds,
formula `(16)` evaluates to $T_{\mathrm{eq16}} = 4.5 \times 10^{-4}$, yet any trajectory starting
at $\|x(0)\| = 1$ satisfies $x(t) \ne 0$ at $t = T_{\mathrm{eq16}}$. -/
theorem theorem_fxd_counterexample_small_k2 :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let F : E1 → E1 := fun x ↦ -x
    let V : E1 → ℝ := fun x ↦ (1 / 10000 : ℝ) * ‖x‖ ^ 2
    let k₁ : ℝ := 1 / 10000
    let k₂ : ℝ := 1 / 10000
    let k₃ : ℝ := 2 / 10000
    let L : ℝ := 1
    let m : ℝ := 1
    let β : ℝ := 1
    let η₁ : ℝ := 1
    let η₂ : ℝ := 1
    let lam₁ : ℝ := 1 / 2
    let lam₂ : ℝ := 2
    let T_eq16 : ℝ := (2 * k₂ ^ (1 + β * lam₂ / 2) / k₃) *
      (2 * L ^ lam₁ / (η₁ * lam₁) + 1 / (η₂ * m ^ lam₂ * β * lam₂))
    IsQuadraticLyapunov F V k₁ k₂ k₃ ∧ F 0 = 0 ∧
      (∀ x y : E1, ‖F x - F y‖ ≤ L * ‖x - y‖) ∧ HasLowerGrowthBound F m β ∧
      T_eq16 = 9 / 20000 ∧
      ∀ x : ℝ → E1,
        ODE.IsGlobalForwardODESol (normalizedField (fxdScaling F η₁ η₂ lam₁ lam₂) F)
          Set.univ (x 0) x →
        ‖x 0‖ = 1 → x T_eq16 ≠ 0 := by
  dsimp only
  have hV_cd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 10000 : ℝ) * ‖x‖ ^ 2) :=
    contDiff_const.mul (contDiff_id.norm_sq ℝ)
  have hV_fderiv : ∀ x : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 10000 : ℝ) * ‖y‖ ^ 2) x =
        (1 / 10000 : ℝ) •
          ((2 : ℕ) • innerSL ℝ x ∘SL ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) :=
    fun x ↦ (((hasFDerivAt_id x).norm_sq).const_smul (1 / 10000 : ℝ)).fderiv
  have hlyap : IsQuadraticLyapunov (fun x : EuclideanSpace ℝ (Fin 1) ↦ -x)
      (fun x ↦ (1 / 10000 : ℝ) * ‖x‖ ^ 2) (1 / 10000) (1 / 10000) (2 / 10000) := by
    rw [isQuadraticLyapunov_iff]
    refine ⟨hV_cd, by norm_num, by norm_num, by norm_num, by simp,
      fun x ↦ ⟨le_rfl, le_rfl⟩, fun x ↦ ?_⟩
    rw [hV_fderiv]
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
      inner_neg_right, real_inner_self_eq_norm_sq]
    linarith
  have hTeq : (2 * (1 / 10000 : ℝ) ^ ((1 : ℝ) + 1 * 2 / 2) / (2 / 10000)) *
      (2 * (1 : ℝ) ^ (1 / 2 : ℝ) / (1 * (1 / 2)) + 1 / (1 * (1 : ℝ) ^ (2 : ℝ) * 1 * 2)) =
      9 / 20000 := by
    have hp1 : (1 / 10000 : ℝ) ^ ((1 : ℝ) + 1 * 2 / 2) = (1 / 10000 : ℝ) ^ (2 : ℕ) := by
      rw [show (1 : ℝ) + 1 * 2 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    rw [hp1, Real.one_rpow, Real.one_rpow]
    norm_num
  refine ⟨hlyap, neg_zero, fun x y ↦ by rw [one_mul, neg_sub_neg, norm_sub_rev],
    fun x ↦ by rw [one_mul, Real.rpow_one, norm_neg], hTeq, fun x hx hx0 hzero ↦ ?_⟩
  rw [hTeq] at hzero
  have hmono : ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ 1 := fun t ht ↦ by
    have hV_anti : AntitoneOn
        ((fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 10000 : ℝ) * ‖y‖ ^ 2) ∘ x) (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (hV_cd.continuous.comp_continuousOn hx.continuousOn) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Ici] at hs
        exact ((hV_cd.differentiable one_ne_zero (x s)).hasFDerivAt.comp_hasDerivAt s
          (hx.hasDerivAt hs)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at hs
        have hd := ((hV_cd.differentiable one_ne_zero (x s)).hasFDerivAt.comp_hasDerivAt s
          (hx.hasDerivAt hs)).deriv
        rw [hd, normalizedField_apply, map_smul, smul_eq_mul]
        have hsig_nn : 0 ≤ fxdScaling (fun y : EuclideanSpace ℝ (Fin 1) ↦ -y) 1 1 (1 / 2) 2 (x s) :=
          fxdScaling_nonneg _ zero_le_one zero_le_one _ _ _
        have hdec : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 10000 : ℝ) * ‖y‖ ^ 2)
            (x s) (-x s) ≤ -(2 / 10000) * ‖x s‖ ^ 2 := by
          rw [isQuadraticLyapunov_iff] at hlyap
          exact hlyap.2.2.2.2.2.2 (x s)
        nlinarith [sq_nonneg ‖x s‖]
    have hV_le := hV_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    dsimp [Function.comp_def] at hV_le
    rw [hx0, one_pow, mul_one] at hV_le
    have hsq_le : ‖x t‖ ^ 2 ≤ 1 := by linarith
    nlinarith [norm_nonneg (x t)]
  have hv_bound : ∀ t ∈ Icc (0 : ℝ) (9 / 20000),
      ‖normalizedField (fxdScaling (fun y : EuclideanSpace ℝ (Fin 1) ↦ -y) 1 1 (1 / 2) 2)
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ -y) (x t)‖ ≤ 2 := fun t ht ↦ by
    have hxt_le : ‖x t‖ ≤ 1 := hmono t ht.1
    by_cases hxt : x t = 0
    · simp [normalizedField, hxt]
    · have hFxt : -(x t) ≠ 0 := neg_ne_zero.mpr hxt
      rw [normalizedField_apply, fxdScaling_apply_of_ne_zero _ _ _ _ _ hFxt, norm_smul, norm_neg,
        Real.norm_of_nonneg (by positivity)]
      have h1 : ‖x t‖ ^ (-1 / 2 : ℝ) * ‖x t‖ = ‖x t‖ ^ (1 / 2 : ℝ) := by
        calc ‖x t‖ ^ (-1 / 2 : ℝ) * ‖x t‖
            = ‖x t‖ ^ (-1 / 2 : ℝ) * ‖x t‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ‖x t‖ ^ ((-1 / 2 : ℝ) + 1) :=
              (Real.rpow_add (norm_pos_iff.mpr hxt) (-1 / 2 : ℝ) 1).symm
          _ = ‖x t‖ ^ (1 / 2 : ℝ) := by norm_num
      have h2 : ‖x t‖ ^ (2 : ℝ) * ‖x t‖ ≤ 1 := by
        norm_num
        nlinarith [norm_nonneg (x t), sq_nonneg ‖x t‖]
      have h3 : ‖x t‖ ^ (1 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one (norm_nonneg _) hxt_le (by norm_num)
      have heq : (1 * ‖x t‖ ^ (-(1 / 2 : ℝ)) + 1 * ‖x t‖ ^ (2 : ℝ)) * ‖x t‖ =
          ‖x t‖ ^ (-1 / 2 : ℝ) * ‖x t‖ + ‖x t‖ ^ (2 : ℝ) * ‖x t‖ := by
        rw [show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
        ring
      rw [heq, h1]
      linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := x)
    (f' := fun t ↦ normalizedField
      (fxdScaling (fun y : EuclideanSpace ℝ (Fin 1) ↦ -y) 1 1 (1 / 2) 2)
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ -y) (x t))
    (s := Icc (0 : ℝ) (9 / 20000))
    (fun t ht ↦ (hx.2.2 t ht.1).mono Icc_subset_Ici_self)
    hv_bound (convex_Icc 0 (9 / 20000)) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
  rw [hzero, zero_sub, norm_neg, hx0, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 20000 - 0)]
    at hmvt
  linarith

end MainTheorems

/-! ### 4. Lipschitz-Gradient Sufficient Condition (Remark 2) -/

section RemarkTwo

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- **Remark 2** (footnote 2): if $V$ has $\ell$-Lipschitz gradient $\nabla V$ ($\ell > 0$) and
satisfies $k_1 \|x\|^2 \le V(x) \le k_2 \|x\|^2$ and $\langle \nabla V(x), F(x) \rangle \le
-k_3 \|x\|^2$, then $F$ satisfies the lower growth bound `(12)` with $m = k_3 / \ell$ and
$\beta = 1$. -/
theorem grad_lower_of_lipschitzGrad_lyapunov {F : H → H} {V : H → ℝ} {gradV : H → H}
    {k₁ k₂ k₃ ℓ : ℝ} (hk₁ : 0 < k₁) (hk₃ : 0 < k₃) (hℓ : 0 < ℓ)
    (hV_grad : TauCeti.HasLipschitzGrad ℓ V gradV)
    (hquad : ∀ x : H, k₁ * ‖x‖ ^ 2 ≤ V x ∧ V x ≤ k₂ * ‖x‖ ^ 2)
    (hdec : ∀ x : H, inner ℝ (gradV x) (F x) ≤ -k₃ * ‖x‖ ^ 2) :
    HasLowerGrowthBound F (k₃ / ℓ) 1 := by
  have _ := hk₃
  have hV0 : V 0 = 0 := by
    have := hquad 0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    linarith
  have hgradV0 : gradV 0 = 0 := by
    by_contra hne
    have hd : HasDerivAt (fun t : ℝ ↦ V (t • (-gradV 0)))
        (inner ℝ (gradV 0) (-gradV 0)) 0 := by
      have hf : HasFDerivAt V (innerSL ℝ (gradV 0)) ((0 : ℝ) • (-gradV 0)) := by
        simpa using hV_grad.2.1 0
      have hl : HasDerivAt (fun t : ℝ ↦ t • (-gradV 0)) (-gradV 0) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (-gradV 0)
      have hc := hf.comp_hasDerivAt 0 hl
      simpa [Function.comp_def, innerSL_apply_apply] using hc
    have hmin : IsLocalMin (fun t : ℝ ↦ V (t • (-gradV 0))) 0 := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      simp only [zero_smul, hV0]
      exact (mul_nonneg hk₁.le (sq_nonneg _)).trans (hquad _).1
    have h0 := hmin.hasDerivAt_eq_zero hd
    rw [inner_neg_right, real_inner_self_eq_norm_sq, neg_eq_zero] at h0
    exact hne (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  intro x
  rw [Real.rpow_one]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hgrad_le : ‖gradV x‖ ≤ ℓ * ‖x‖ := by
      simpa [hgradV0] using hV_grad.2.2 x 0
    have hcs : k₃ * ‖x‖ ^ 2 ≤ ‖gradV x‖ * ‖F x‖ := by
      have h1 : k₃ * ‖x‖ ^ 2 ≤ -inner ℝ (gradV x) (F x) := by linarith [hdec x]
      have h2 : -inner ℝ (gradV x) (F x) ≤ |inner ℝ (gradV x) (F x)| := neg_le_abs _
      exact h1.trans (h2.trans (abs_real_inner_le_norm _ _))
    have hmul : k₃ * ‖x‖ ^ 2 ≤ (ℓ * ‖x‖) * ‖F x‖ :=
      hcs.trans (mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg _))
    have hdiv : (k₃ / ℓ) * ‖x‖ ≤ ‖F x‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hℓ]
      nlinarith
    exact hdiv

end RemarkTwo

/-! ### 5. Global Existence and Uniqueness of Normalized Trajectories (Lemma 4) -/

section ExistenceAndUniqueness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]

private lemma eq_zero_of_expStable {F : H → H} (hexp : IsGloballyExpStable F)
    {L : ℝ} (hL : 0 < L) (hLip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) :
    F 0 = 0 := by
  obtain ⟨M, ρ, _, _, hbound⟩ := hexp
  have hF_lip : LipschitzWith ⟨L, hL.le⟩ F :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by rw [dist_eq_norm, dist_eq_norm]; exact hLip x y
  let φ := TauCeti.flowOfLipschitz F hF_lip
  have hsol : ODE.IsGlobalForwardODESol F Set.univ ((fun t ↦ φ t 0) 0) (fun t ↦ φ t 0) :=
    ⟨rfl, fun _ _ ↦ mem_univ _,
      fun t _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hF_lip 0 t).hasDerivWithinAt⟩
  have hzero : ∀ t ≥ (0 : ℝ), φ t 0 = 0 := fun t ht ↦ by
    have h1 := hbound (fun s ↦ φ s 0) hsol t ht
    rw [Flow.map_zero_apply, norm_zero, mul_zero] at h1
    exact norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _))
  have hd_flow : HasDerivWithinAt (fun t ↦ φ t 0) (F 0) (Ici 0) 0 := by
    simpa [Flow.map_zero_apply] using
      (TauCeti.hasDerivAt_flowOfLipschitz hF_lip 0 0).hasDerivWithinAt (s := Ici (0 : ℝ))
  have hd_zero : HasDerivWithinAt (fun _ : ℝ ↦ (0 : H)) 0 (Ici 0) 0 :=
    hasDerivWithinAt_const 0 (Ici 0) (0 : H)
  have heq : (fun t ↦ φ t 0) =ᶠ[𝓝[Ici (0 : ℝ)] 0] fun _ ↦ (0 : H) :=
    eventually_nhdsWithin_of_forall fun t ht ↦ hzero t ht
  exact (hd_flow.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
    ((hd_zero.congr_of_eventuallyEq heq (hzero 0 le_rfl)).derivWithin (uniqueDiffWithinAt_Ici 0))

omit [ProperSpace H] in
private lemma ne_zero_of_expStable {F : H → H} (hexp : IsGloballyExpStable F)
    {z : H} (hz : z ≠ 0) : F z ≠ 0 := by
  intro hFz
  obtain ⟨M, ρ, _, hρ, hbound⟩ := hexp
  have hsol : ODE.IsGlobalForwardODESol F Set.univ z (fun _ ↦ z) :=
    ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ by
      simpa [hFz] using hasDerivWithinAt_const t (Ici 0) z⟩
  have hlim : Tendsto (fun t : ℝ ↦ M * Real.exp (-ρ * t) * ‖z‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -ρ * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hρ) tendsto_id
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-ρ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using (tendsto_const_nhds.mul h2).mul tendsto_const_nhds
  have hle : ‖z‖ ≤ 0 :=
    ge_of_tendsto hlim ((eventually_ge_atTop 0).mono fun t ht ↦ hbound (fun _ ↦ z) hsol t ht)
  exact hz (norm_eq_zero.mp (le_antisymm hle (norm_nonneg z)))

omit [ProperSpace H] [InnerProductSpace ℝ H] in
private lemma continuous_of_norm_lip {F : H → H} {L : ℝ}
    (hL : 0 < L) (hLip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) :
    Continuous F :=
  LipschitzWith.continuous (K := ⟨L, hL.le⟩)
    (LipschitzWith.of_dist_le_mul fun x y ↦ by rw [dist_eq_norm, dist_eq_norm]; exact hLip x y)

private lemma continuous_normalizedField_fin {F : H → H} {L η lam : ℝ}
    (hexp : IsGloballyExpStable F)
    (hL : 0 < L) (hLip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hη : 0 < η) (hlam₁ : lam < 1) :
    Continuous (normalizedField (finScaling F η lam) F) := by
  have hF0 : F 0 = 0 := eq_zero_of_expStable hexp hL hLip
  have hF_cont : Continuous F := continuous_of_norm_lip hL hLip
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, normalizedField_apply, finScaling_apply_zero F η lam hF0, zero_smul,
      tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun y : H ↦ η * (L * ‖y‖) ^ (1 - lam)) (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun y : H ↦ L * ‖y‖) (𝓝 0) (𝓝 0) := by
        simpa using tendsto_const_nhds.mul tendsto_norm_zero
      have h2 : Tendsto (fun r : ℝ ↦ η * r ^ (1 - lam)) (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun r : ℝ ↦ η * r ^ (1 - lam)) :=
          continuous_const.mul Real.continuous_rpow_const
        simpa [Real.zero_rpow (by linarith : 1 - lam ≠ 0)] using hc.tendsto 0
      exact h2.comp h1
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) hdom
    by_cases hFy : F y = 0
    · simp only [normalizedField_apply, hFy, smul_zero, norm_zero]; positivity
    · rw [normalizedField_apply, finScaling_apply_of_ne_zero F η lam hFy, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have hFy_pos : 0 < ‖F y‖ := norm_pos_iff.mpr hFy
      have hFy_le : ‖F y‖ ≤ L * ‖y‖ := by simpa [hF0] using hLip y 0
      have hpow : ‖F y‖ ^ (-lam) * ‖F y‖ = ‖F y‖ ^ (1 - lam) := by
        calc ‖F y‖ ^ (-lam) * ‖F y‖
            = ‖F y‖ ^ (-lam) * ‖F y‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ‖F y‖ ^ ((-lam) + 1) := (Real.rpow_add hFy_pos (-lam) 1).symm
          _ = ‖F y‖ ^ (1 - lam) := by congr 1; ring
      calc η * ‖F y‖ ^ (-lam) * ‖F y‖
          = η * (‖F y‖ ^ (-lam) * ‖F y‖) := by ring
        _ = η * ‖F y‖ ^ (1 - lam) := by rw [hpow]
        _ ≤ η * (L * ‖y‖) ^ (1 - lam) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hFy_pos.le hFy_le (by linarith)) hη.le
  · have hFx : F x ≠ 0 := ne_zero_of_expStable hexp hx
    have hev : (fun y : H ↦ normalizedField (finScaling F η lam) F y) =ᶠ[𝓝 x]
        fun y ↦ (η * ‖F y‖ ^ (-lam)) • F y := by
      have hne : ∀ᶠ y in 𝓝 x, F y ≠ 0 := hF_cont.continuousAt.eventually_ne hFx
      exact hne.mono fun y hy ↦ by
        dsimp only
        rw [normalizedField_apply, finScaling_apply_of_ne_zero F η lam hy]
    refine ContinuousAt.congr ?_ hev.symm
    have hnorm_cont : ContinuousAt (fun y : H ↦ ‖F y‖) x := hF_cont.continuousAt.norm
    have hrpow_cont : ContinuousAt (fun r : ℝ ↦ r ^ (-lam)) ‖F x‖ :=
      Real.continuousAt_rpow_const ‖F x‖ (-lam) (Or.inl (norm_ne_zero_iff.mpr hFx))
    exact ((continuousAt_const.mul
      (hrpow_cont.comp (f := fun y : H ↦ ‖F y‖) hnorm_cont)).smul hF_cont.continuousAt)

private lemma continuous_normalizedField_fxd {F : H → H}
    {L η₁ η₂ lam₁ lam₂ : ℝ}
    (hexp : IsGloballyExpStable F)
    (hL : 0 < L) (hLip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hlam₁₁ : lam₁ < 1) (hlam₂ : 0 < lam₂) :
    Continuous (normalizedField (fxdScaling F η₁ η₂ lam₁ lam₂) F) := by
  have hF0 : F 0 = 0 := eq_zero_of_expStable hexp hL hLip
  have hF_cont : Continuous F := continuous_of_norm_lip hL hLip
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, normalizedField_apply, fxdScaling_apply_zero F η₁ η₂ lam₁ lam₂ hF0,
      zero_smul, tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun y : H ↦
        η₁ * (L * ‖y‖) ^ (1 - lam₁) + η₂ * (L * ‖y‖) ^ (1 + lam₂)) (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun y : H ↦ L * ‖y‖) (𝓝 0) (𝓝 0) := by
        simpa using tendsto_const_nhds.mul tendsto_norm_zero
      have h2 : Tendsto (fun r : ℝ ↦ η₁ * r ^ (1 - lam₁) + η₂ * r ^ (1 + lam₂)) (𝓝 0) (𝓝 0) := by
        have ha : Continuous (fun r : ℝ ↦ η₁ * r ^ (1 - lam₁)) :=
          continuous_const.mul Real.continuous_rpow_const
        have hb : Continuous (fun r : ℝ ↦ η₂ * r ^ (1 + lam₂)) :=
          continuous_const.mul Real.continuous_rpow_const
        simpa [Real.zero_rpow (by linarith : 1 - lam₁ ≠ 0),
          Real.zero_rpow (by linarith : 1 + lam₂ ≠ 0)] using (ha.tendsto 0).add (hb.tendsto 0)
      exact h2.comp h1
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) hdom
    by_cases hFy : F y = 0
    · simp only [normalizedField_apply, hFy, smul_zero, norm_zero]; positivity
    · rw [normalizedField_apply, fxdScaling_apply_of_ne_zero F η₁ η₂ lam₁ lam₂ hFy, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have hFy_pos : 0 < ‖F y‖ := norm_pos_iff.mpr hFy
      have hFy_le : ‖F y‖ ≤ L * ‖y‖ := by simpa [hF0] using hLip y 0
      have hp1 : ‖F y‖ ^ (-lam₁) * ‖F y‖ = ‖F y‖ ^ (1 - lam₁) := by
        calc ‖F y‖ ^ (-lam₁) * ‖F y‖
            = ‖F y‖ ^ (-lam₁) * ‖F y‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ‖F y‖ ^ ((-lam₁) + 1) := (Real.rpow_add hFy_pos (-lam₁) 1).symm
          _ = ‖F y‖ ^ (1 - lam₁) := by congr 1; ring
      have hp2 : ‖F y‖ ^ lam₂ * ‖F y‖ = ‖F y‖ ^ (1 + lam₂) := by
        calc ‖F y‖ ^ lam₂ * ‖F y‖
            = ‖F y‖ ^ lam₂ * ‖F y‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ‖F y‖ ^ (lam₂ + 1) := (Real.rpow_add hFy_pos lam₂ 1).symm
          _ = ‖F y‖ ^ (1 + lam₂) := by congr 1; ring
      calc (η₁ * ‖F y‖ ^ (-lam₁) + η₂ * ‖F y‖ ^ lam₂) * ‖F y‖
          = η₁ * (‖F y‖ ^ (-lam₁) * ‖F y‖) + η₂ * (‖F y‖ ^ lam₂ * ‖F y‖) := by ring
        _ = η₁ * ‖F y‖ ^ (1 - lam₁) + η₂ * ‖F y‖ ^ (1 + lam₂) := by rw [hp1, hp2]
        _ ≤ η₁ * (L * ‖y‖) ^ (1 - lam₁) + η₂ * (L * ‖y‖) ^ (1 + lam₂) := by gcongr
  · have hFx : F x ≠ 0 := ne_zero_of_expStable hexp hx
    have hev : (fun y : H ↦ normalizedField (fxdScaling F η₁ η₂ lam₁ lam₂) F y) =ᶠ[𝓝 x]
        fun y ↦ (η₁ * ‖F y‖ ^ (-lam₁) + η₂ * ‖F y‖ ^ lam₂) • F y := by
      have hne : ∀ᶠ y in 𝓝 x, F y ≠ 0 := hF_cont.continuousAt.eventually_ne hFx
      exact hne.mono fun y hy ↦ by
        dsimp only
        rw [normalizedField_apply, fxdScaling_apply_of_ne_zero F η₁ η₂ lam₁ lam₂ hy]
    refine ContinuousAt.congr ?_ hev.symm
    have hnorm_cont : ContinuousAt (fun y : H ↦ ‖F y‖) x := hF_cont.continuousAt.norm
    have hr1 : ContinuousAt (fun r : ℝ ↦ r ^ (-lam₁)) ‖F x‖ :=
      Real.continuousAt_rpow_const ‖F x‖ (-lam₁) (Or.inl (norm_ne_zero_iff.mpr hFx))
    have hr2 : ContinuousAt (fun r : ℝ ↦ r ^ lam₂) ‖F x‖ :=
      Real.continuousAt_rpow_const ‖F x‖ lam₂ (Or.inl (norm_ne_zero_iff.mpr hFx))
    exact (((continuousAt_const.mul (hr1.comp (f := fun y : H ↦ ‖F y‖) hnorm_cont)).add
      (continuousAt_const.mul (hr2.comp (f := fun y : H ↦ ‖F y‖) hnorm_cont))).smul
        hF_cont.continuousAt)

private lemma lipschitzOnWith_rpow_Icc {c M p : ℝ} (hc : 0 < c) :
    LipschitzOnWith ⟨|p| * max (c ^ (p - 1)) (M ^ (p - 1)), by
        have := le_max_of_le_left (Real.rpow_nonneg hc.le (p - 1)) (c := M ^ (p - 1))
        positivity⟩
      (fun r : ℝ ↦ r ^ p) (Icc c M) := by
  refine (convex_Icc c M).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun r hr ↦ (Real.hasDerivAt_rpow_const
      (Or.inl (hc.trans_le hr.1).ne')).hasDerivWithinAt)
    (fun r hr ↦ ?_)
  change |p * r ^ (p - 1)| ≤ |p| * max (c ^ (p - 1)) (M ^ (p - 1))
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hc.trans_le hr.1).le _)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg p)
  rcases le_total 0 (p - 1) with hp | hp
  · exact (Real.rpow_le_rpow (hc.trans_le hr.1).le hr.2 hp).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hc hr.1 hp).trans (le_max_left _ _)

omit [ProperSpace H] in
private lemma locallyLipschitzOn_compl_zero_of_rpow_sum {F : H → H} {σ : H → ℝ}
    {L η₁ η₂ p₁ p₂ : ℝ}
    (hexp : IsGloballyExpStable F)
    (hL : 0 < L) (hLip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂)
    (hσ_eq : ∀ z : H, F z ≠ 0 → σ z = η₁ * ‖F z‖ ^ p₁ + η₂ * ‖F z‖ ^ p₂) :
    LocallyLipschitzOn ({0}ᶜ : Set H) (normalizedField σ F) := by
  have hF_lip : LipschitzWith ⟨L, hL.le⟩ F :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by rw [dist_eq_norm, dist_eq_norm]; exact hLip x y
  intro z hz
  have hFz : F z ≠ 0 := ne_zero_of_expStable hexp (mem_compl_singleton_iff.mp hz)
  let c : ℝ := ‖F z‖ / 2
  have hc : 0 < c := half_pos (norm_pos_iff.mpr hFz)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hF_lip.continuous.continuousAt.norm.preimage_mem_nhds
      (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hFz))))
  let M_F : ℝ := ‖F z‖ + L * δ
  let g_s : ℝ → ℝ := fun r ↦ η₁ * r ^ p₁ + η₂ * r ^ p₂
  let K_r : ℝ := η₁ * (|p₁| * max (c ^ (p₁ - 1)) (M_F ^ (p₁ - 1))) +
    η₂ * (|p₂| * max (c ^ (p₂ - 1)) (M_F ^ (p₂ - 1)))
  have hK_r_nn : 0 ≤ K_r := by
    dsimp [K_r]
    have h1 := le_max_of_le_left (Real.rpow_nonneg hc.le (p₁ - 1)) (c := M_F ^ (p₁ - 1))
    have h2 := le_max_of_le_left (Real.rpow_nonneg hc.le (p₂ - 1)) (c := M_F ^ (p₂ - 1))
    positivity
  let B_s : ℝ := η₁ * max (c ^ p₁) (M_F ^ p₁) + η₂ * max (c ^ p₂) (M_F ^ p₂)
  have hB_s : 0 ≤ B_s := by
    dsimp [B_s]
    have h1 := mul_nonneg hη₁ (le_max_of_le_left (Real.rpow_nonneg hc.le p₁) (c := M_F ^ p₁))
    have h2 := mul_nonneg hη₂ (le_max_of_le_left (Real.rpow_nonneg hc.le p₂) (c := M_F ^ p₂))
    positivity
  refine ⟨⟨K_r * L * M_F + B_s * L, by positivity⟩, ball z δ,
    nhdsWithin_le_nhds (ball_mem_nhds z hδ), ?_⟩
  have hpow1_lip := lipschitzOnWith_rpow_Icc (c := c) (M := M_F) (p := p₁) hc
  have hpow2_lip := lipschitzOnWith_rpow_Icc (c := c) (M := M_F) (p := p₂) hc
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hFx_gt : c < ‖F x‖ := hball hx
  have hFy_gt : c < ‖F y‖ := hball hy
  have hFx_ne : F x ≠ 0 := norm_ne_zero_iff.mp (hc.trans hFx_gt).ne'
  have hFy_ne : F y ≠ 0 := norm_ne_zero_iff.mp (hc.trans hFy_gt).ne'
  have hFx_le : ‖F x‖ ≤ M_F := by
    have hd := hLip x z
    have hxz : ‖x - z‖ ≤ δ := dist_eq_norm x z ▸ (mem_ball.mp hx).le
    have htri : ‖F x‖ ≤ ‖F z‖ + ‖F x - F z‖ := by simpa using norm_add_le (F z) (F x - F z)
    dsimp [M_F]; nlinarith
  have hFy_le : ‖F y‖ ≤ M_F := by
    have hd := hLip y z
    have hyz : ‖y - z‖ ≤ δ := dist_eq_norm y z ▸ (mem_ball.mp hy).le
    have htri : ‖F y‖ ≤ ‖F z‖ + ‖F y - F z‖ := by simpa using norm_add_le (F z) (F y - F z)
    dsimp [M_F]; nlinarith
  have hσ_lip : |g_s ‖F x‖ - g_s ‖F y‖| ≤ K_r * L * ‖x - y‖ := by
    have hd1 := hpow1_lip.dist_le_mul ‖F x‖ ⟨hFx_gt.le, hFx_le⟩ ‖F y‖ ⟨hFy_gt.le, hFy_le⟩
    have hd2 := hpow2_lip.dist_le_mul ‖F x‖ ⟨hFx_gt.le, hFx_le⟩ ‖F y‖ ⟨hFy_gt.le, hFy_le⟩
    rw [Real.dist_eq, Real.dist_eq] at hd1 hd2
    change |‖F x‖ ^ p₁ - ‖F y‖ ^ p₁| ≤
      |p₁| * max (c ^ (p₁ - 1)) (M_F ^ (p₁ - 1)) * |‖F x‖ - ‖F y‖| at hd1
    change |‖F x‖ ^ p₂ - ‖F y‖ ^ p₂| ≤
      |p₂| * max (c ^ (p₂ - 1)) (M_F ^ (p₂ - 1)) * |‖F x‖ - ‖F y‖| at hd2
    have hnorm_lip : |‖F x‖ - ‖F y‖| ≤ L * ‖x - y‖ :=
      (abs_norm_sub_norm_le _ _).trans (hLip x y)
    have htri : |g_s ‖F x‖ - g_s ‖F y‖| ≤
        η₁ * |‖F x‖ ^ p₁ - ‖F y‖ ^ p₁| + η₂ * |‖F x‖ ^ p₂ - ‖F y‖ ^ p₂| := by
      dsimp [g_s]
      calc |(η₁ * ‖F x‖ ^ p₁ + η₂ * ‖F x‖ ^ p₂) - (η₁ * ‖F y‖ ^ p₁ + η₂ * ‖F y‖ ^ p₂)|
          = |η₁ * (‖F x‖ ^ p₁ - ‖F y‖ ^ p₁) + η₂ * (‖F x‖ ^ p₂ - ‖F y‖ ^ p₂)| := by ring_nf
        _ ≤ |η₁ * (‖F x‖ ^ p₁ - ‖F y‖ ^ p₁)| + |η₂ * (‖F x‖ ^ p₂ - ‖F y‖ ^ p₂)| := abs_add_le _ _
        _ = η₁ * |‖F x‖ ^ p₁ - ‖F y‖ ^ p₁| + η₂ * |‖F x‖ ^ p₂ - ‖F y‖ ^ p₂| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hη₁, abs_of_nonneg hη₂]
    calc |g_s ‖F x‖ - g_s ‖F y‖|
        ≤ η₁ * |‖F x‖ ^ p₁ - ‖F y‖ ^ p₁| + η₂ * |‖F x‖ ^ p₂ - ‖F y‖ ^ p₂| := htri
      _ ≤ η₁ * ((|p₁| * max (c ^ (p₁ - 1)) (M_F ^ (p₁ - 1))) * |‖F x‖ - ‖F y‖|) +
            η₂ * ((|p₂| * max (c ^ (p₂ - 1)) (M_F ^ (p₂ - 1))) * |‖F x‖ - ‖F y‖|) := by
          gcongr
      _ = K_r * |‖F x‖ - ‖F y‖| := by dsimp [K_r]; ring
      _ ≤ K_r * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left hnorm_lip hK_r_nn
      _ = K_r * L * ‖x - y‖ := by ring
  have hσy_le : |g_s ‖F y‖| ≤ B_s := by
    dsimp [g_s, B_s]
    have h1 : 0 ≤ η₁ * ‖F y‖ ^ p₁ := mul_nonneg hη₁ (Real.rpow_nonneg (norm_nonneg _) _)
    have h2 : 0 ≤ η₂ * ‖F y‖ ^ p₂ := mul_nonneg hη₂ (Real.rpow_nonneg (norm_nonneg _) _)
    rw [abs_of_nonneg (add_nonneg h1 h2)]
    have hb1 : ‖F y‖ ^ p₁ ≤ max (c ^ p₁) (M_F ^ p₁) := by
      rcases le_total 0 p₁ with hneg | hneg
      · exact (Real.rpow_le_rpow (norm_nonneg _) hFy_le hneg).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hc hFy_gt.le hneg).trans (le_max_left _ _)
    have hb2 : ‖F y‖ ^ p₂ ≤ max (c ^ p₂) (M_F ^ p₂) := by
      rcases le_total 0 p₂ with hneg | hneg
      · exact (Real.rpow_le_rpow (norm_nonneg _) hFy_le hneg).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hc hFy_gt.le hneg).trans (le_max_left _ _)
    exact add_le_add (mul_le_mul_of_nonneg_left hb1 hη₁) (mul_le_mul_of_nonneg_left hb2 hη₂)
  rw [normalizedField_apply, normalizedField_apply, hσ_eq x hFx_ne, hσ_eq y hFy_ne]
  have hsplit : g_s ‖F x‖ • F x - g_s ‖F y‖ • F y =
      (g_s ‖F x‖ - g_s ‖F y‖) • F x + g_s ‖F y‖ • (F x - F y) := by
    rw [sub_smul, smul_sub]; abel
  change ‖g_s ‖F x‖ • F x - g_s ‖F y‖ • F y‖ ≤ _
  rw [hsplit]
  calc ‖(g_s ‖F x‖ - g_s ‖F y‖) • F x + g_s ‖F y‖ • (F x - F y)‖
      ≤ ‖(g_s ‖F x‖ - g_s ‖F y‖) • F x‖ + ‖g_s ‖F y‖ • (F x - F y)‖ := norm_add_le _ _
    _ = |g_s ‖F x‖ - g_s ‖F y‖| * ‖F x‖ + |g_s ‖F y‖| * ‖F x - F y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (K_r * L * ‖x - y‖) * M_F + B_s * (L * ‖x - y‖) :=
        add_le_add (mul_le_mul hσ_lip hFx_le (norm_nonneg _) (by positivity))
          (mul_le_mul hσy_le (hLip x y) (norm_nonneg _) hB_s)
    _ = (K_r * L * M_F + B_s * L) * ‖x - y‖ := by ring

omit [ProperSpace H] in
private lemma locallyLipschitzOn_compl_zero_fin {F : H → H} {L η lam : ℝ}
    (hexp : IsGloballyExpStable F)
    (hL : 0 < L) (hLip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hη : 0 < η) :
    LocallyLipschitzOn ({0}ᶜ : Set H) (normalizedField (finScaling F η lam) F) :=
  locallyLipschitzOn_compl_zero_of_rpow_sum hexp hL hLip hη.le le_rfl (p₁ := -lam) (p₂ := 0)
    fun z hz ↦ by rw [finScaling_apply_of_ne_zero F η lam hz]; ring

omit [ProperSpace H] in
private lemma locallyLipschitzOn_compl_zero_fxd {F : H → H}
    {L η₁ η₂ lam₁ lam₂ : ℝ}
    (hexp : IsGloballyExpStable F)
    (hL : 0 < L) (hLip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    LocallyLipschitzOn ({0}ᶜ : Set H) (normalizedField (fxdScaling F η₁ η₂ lam₁ lam₂) F) :=
  locallyLipschitzOn_compl_zero_of_rpow_sum hexp hL hLip hη₁.le hη₂.le
    fun _ hz ↦ fxdScaling_apply_of_ne_zero F η₁ η₂ lam₁ lam₂ hz

private lemma norm_le_mul_of_scaled_sol_compl_zero
    {F : H → H} {σ : H → ℝ} {M ρ L : ℝ}
    (hM : 0 < M) (hρ : 0 < ρ)
    (hbound : ∀ y : ℝ → H, ODE.IsGlobalForwardODESol F Set.univ (y 0) y →
      ∀ t ≥ (0 : ℝ), ‖y t‖ ≤ M * Real.exp (-ρ * t) * ‖y 0‖)
    (hL : 0 < L) (hLip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hσ_cont : ContinuousOn σ ({0}ᶜ : Set H))
    (hσ_pos : ∀ z : H, z ≠ 0 → 0 < σ z)
    {a b : ℝ} (hab : a ≤ b) {x : ℝ → H}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_ne : ∀ t ∈ Icc a b, x t ≠ 0)
    (hx_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt x (σ (x t) • F (x t)) (Icc a b) t) :
    ‖x b‖ ≤ M * ‖x a‖ := by
  have hF_lip : LipschitzWith ⟨L, hL.le⟩ F :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by rw [dist_eq_norm, dist_eq_norm]; exact hLip u v
  let φ := TauCeti.flowOfLipschitz F hF_lip
  have hφ_sol : ∀ x₀ : H,
      ODE.IsGlobalForwardODESol F Set.univ ((fun r ↦ φ r x₀) 0) (fun r ↦ φ r x₀) := fun x₀ ↦
    ⟨rfl, fun _ _ ↦ mem_univ _, fun r _ ↦
      (TauCeti.hasDerivAt_flowOfLipschitz hF_lip x₀ r).hasDerivWithinAt⟩
  have hM_ge : 1 ≤ M := by
    have hxa_pos : 0 < ‖x a‖ := norm_pos_iff.mpr (hx_ne a ⟨le_rfl, hab⟩)
    have h0 := hbound (fun r ↦ φ r (x a)) (hφ_sol (x a)) 0 le_rfl
    simp only [Flow.map_zero_apply, mul_zero, Real.exp_zero, mul_one] at h0
    exact (le_mul_iff_one_le_left hxa_pos).mp h0
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact le_mul_of_one_le_left (norm_nonneg _) hM_ge
  · have hσx_cont : ContinuousOn (fun y ↦ σ (x y)) (Icc a b) :=
      ContinuousOn.comp hσ_cont hx_cont fun y hy ↦ mem_compl_singleton_iff.mpr (hx_ne y hy)
    obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨a, left_mem_Icc.mpr hab⟩ hσx_cont
    let c_min : ℝ := σ (x t_min)
    have hc_min : 0 < c_min := hσ_pos _ (hx_ne t_min ht_min_mem)
    let g : ℝ → ℝ := fun t ↦ σ (x (projIcc a b hab t : ℝ))
    have hg_cont : Continuous g := by
      refine hσx_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t ↦ ?_
      exact (projIcc a b hab t).2
    have hg_pos : ∀ t : ℝ, 0 < g t := fun t ↦ hσ_pos _ (hx_ne _ (projIcc a b hab t).2)
    have hg_ge : ∀ t : ℝ, c_min ≤ g t := fun t ↦ ht_min (projIcc a b hab t).2
    let s : ℝ → ℝ := fun t ↦ ∫ u in a..t, g u
    have hs_deriv : ∀ t : ℝ, HasDerivAt s (g t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable a t)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
    have hs_cont : Continuous s := continuous_iff_continuousAt.mpr fun t ↦ (hs_deriv t).continuousAt
    have hs_sub : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → c_min * (t₂ - t₁) ≤ s t₂ - s t₁ := fun t₁ t₂ hle ↦ by
      have hdiff : s t₂ - s t₁ = ∫ u in t₁..t₂, g u := by
        dsimp [s]
        exact intervalIntegral.integral_interval_sub_left (hg_cont.intervalIntegrable a t₂)
          (hg_cont.intervalIntegrable a t₁)
      rw [hdiff]
      have hmono := intervalIntegral.integral_mono_on hle (intervalIntegrable_const (μ := volume))
        (hg_cont.intervalIntegrable t₁ t₂) fun u _ ↦ hg_ge u
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm c_min] using hmono
    have hs_mono : StrictMono s := fun t₁ t₂ hlt ↦ by
      have := hs_sub t₁ t₂ hlt.le
      have hpos : 0 < c_min * (t₂ - t₁) := mul_pos hc_min (sub_pos.mpr hlt)
      linarith
    have hs_surj : Function.Surjective s := fun r ↦ by
      let t_lo : ℝ := min a (a + (r - s a) / c_min - 1)
      let t_hi : ℝ := max a (a + (r - s a) / c_min + 1)
      have ht_lo_le : t_lo ≤ a := min_le_left _ _
      have ht_hi_ge : a ≤ t_hi := le_max_left _ _
      have hs_lo : s t_lo ≤ r := by
        have h1 := hs_sub t_lo a ht_lo_le
        have h2 : t_lo ≤ a + (r - s a) / c_min - 1 := min_le_right _ _
        have h3 : c_min * (1 - (r - s a) / c_min) ≤ c_min * (a - t_lo) :=
          mul_le_mul_of_nonneg_left (by linarith) hc_min.le
        have h4 : c_min * (1 - (r - s a) / c_min) = c_min - (r - s a) := by
          field_simp [hc_min.ne']
        linarith
      have hs_hi : r ≤ s t_hi := by
        have h1 := hs_sub a t_hi ht_hi_ge
        have h2 : a + (r - s a) / c_min + 1 ≤ t_hi := le_max_right _ _
        have h3 : c_min * ((r - s a) / c_min + 1) ≤ c_min * (t_hi - a) :=
          mul_le_mul_of_nonneg_left (by linarith) hc_min.le
        have h4 : c_min * ((r - s a) / c_min + 1) = (r - s a) + c_min := by
          field_simp [hc_min.ne']
        linarith
      obtain ⟨t, _, rfl⟩ := intermediate_value_Icc (ht_lo_le.trans ht_hi_ge)
        hs_cont.continuousOn ⟨hs_lo, hs_hi⟩
      exact ⟨t, rfl⟩
    let e : ℝ ≃o ℝ := hs_mono.orderIsoOfSurjective s hs_surj
    let τ : ℝ → ℝ := e.symm
    have hτ_cont : Continuous τ := e.symm.continuous
    have hτ_deriv : ∀ r : ℝ, HasDerivAt τ (g (τ r))⁻¹ r := fun r ↦
      (hs_deriv (τ r)).of_local_left_inverse hτ_cont.continuousAt (hg_pos (τ r)).ne'
        (Filter.Eventually.of_forall fun y ↦ e.apply_symm_apply y)
    have hs_a : s a = 0 := intervalIntegral.integral_same
    have hτ_a : τ 0 = a := by simpa [τ, e, hs_a] using e.symm_apply_apply a
    let S_b : ℝ := s b
    have hS_b : 0 < S_b := by simpa [S_b, hs_a] using hs_mono hab_lt
    have hτ_b : τ S_b = b := e.symm_apply_apply b
    have hmaps : MapsTo τ (Icc 0 S_b) (Icc a b) := fun r hr ↦
      ⟨hτ_a ▸ e.symm.monotone hr.1, hτ_b ▸ e.symm.monotone hr.2⟩
    let y : ℝ → H := fun r ↦ x (τ r)
    have hy_sol : ODE.IsLocalForwardODESol F Set.univ (x a) S_b y := by
      refine ⟨hS_b.le, by simp [y, hτ_a], fun _ _ ↦ mem_univ _, fun r hr ↦ ?_⟩
      have hτr_mem : τ r ∈ Icc a b := hmaps hr
      have hd_x : HasDerivWithinAt x (σ (x (τ r)) • F (x (τ r))) (Icc a b) (τ r) :=
        hx_deriv (τ r) hτr_mem
      have hd_τ : HasDerivWithinAt τ (g (τ r))⁻¹ (Icc 0 S_b) r :=
        (hτ_deriv r).hasDerivWithinAt
      have hc := hd_x.scomp r hd_τ hmaps
      have hg_eq : g (τ r) = σ (x (τ r)) := by
        dsimp [g]
        have hproj : (projIcc a b hab (τ r) : ℝ) = τ r := by
          rw [Set.projIcc_of_mem hab hτr_mem]
        rw [hproj]
      rw [hg_eq, smul_smul, inv_mul_cancel₀ (hσ_pos _ (hx_ne _ hτr_mem)).ne', one_smul] at hc
      exact hc
    have hF_loc : LocallyLipschitzOn Set.univ F := fun z _ ↦
      ⟨⟨L, hL.le⟩, Set.univ, Filter.univ_mem, hF_lip.lipschitzOnWith⟩
    have hφ_loc : ODE.IsLocalForwardODESol F Set.univ (x a) S_b (fun r ↦ φ r (x a)) := by
      simpa [Flow.map_zero_apply] using (hφ_sol (x a)).restrict_Icc hS_b.le
    have heq_y : EqOn y (fun r ↦ φ r (x a)) (Icc 0 S_b) :=
      ODE.eqOn_Icc_of_locallyLipschitzOn hF_loc hy_sol hφ_loc
    have hxb : x b = φ S_b (x a) := by
      have h1 := heq_y ⟨hS_b.le, le_rfl⟩
      simpa [y, hτ_b] using h1
    have hdec := hbound (fun r ↦ φ r (x a)) (hφ_sol (x a)) S_b hS_b.le
    have hexp_le : Real.exp (-ρ * S_b) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hρ.le, hS_b.le])
    rw [hxb]
    calc ‖φ S_b (x a)‖
        ≤ M * Real.exp (-ρ * S_b) * ‖(fun r ↦ φ r (x a)) 0‖ := hdec
      _ = M * Real.exp (-ρ * S_b) * ‖x a‖ := by simp [Flow.map_zero_apply]
      _ ≤ M * 1 * ‖x a‖ := by gcongr
      _ = M * ‖x a‖ := by ring

private lemma existsUnique_globalForward_of_scaled_expStable
    {F : H → H} {σ : H → ℝ} {L : ℝ}
    (hexp : IsGloballyExpStable F)
    (hL : 0 < L) (hLip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hσ_cont : ContinuousOn σ ({0}ᶜ : Set H))
    (hσ_pos : ∀ z : H, z ≠ 0 → 0 < σ z)
    (hv_cont : Continuous (normalizedField σ F))
    (hv_loc : LocallyLipschitzOn ({0}ᶜ : Set H) (normalizedField σ F)) :
    ∀ x₀ : H,
      (∃ x : ℝ → H, ODE.IsGlobalForwardODESol (normalizedField σ F) Set.univ x₀ x) ∧
      (∀ x₁ x₂ : ℝ → H,
        ODE.IsGlobalForwardODESol (normalizedField σ F) Set.univ x₀ x₁ →
        ODE.IsGlobalForwardODESol (normalizedField σ F) Set.univ x₀ x₂ →
        ∀ t ≥ (0 : ℝ), x₁ t = x₂ t) := by
  let v : H → H := normalizedField σ F
  have hF0 : F 0 = 0 := eq_zero_of_expStable hexp hL hLip
  have hv0 : normalizedField σ F 0 = 0 := by simp [normalizedField_apply, hF0]
  obtain ⟨M, ρ, hM, hρ, hbound⟩ := hexp
  intro x₀
  refine ⟨?_, ?_⟩
  · by_cases hx₀ : x₀ = 0
    · refine ⟨fun _ ↦ 0, hx₀.symm, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
      dsimp only
      rw [hv0]
      exact hasDerivWithinAt_const t (Ici 0) (0 : H)
    · rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_compl_singleton hv_loc
          (mem_compl_singleton_iff.mpr hx₀) with
        ⟨x, hx, _⟩ | ⟨T_max, hT_max, x, _, hx_ico, _, hexit⟩
      · exact ⟨x, hx.mono_domain (subset_univ _)⟩
      · have hx_bdd : ∀ t ∈ Ico 0 T_max, ‖x t‖ ≤ M * ‖x₀‖ := fun t ht ↦ by
          have hx_icc := hx_ico.restrict_Icc ht.1 ht.2
          have hle := norm_le_mul_of_scaled_sol_compl_zero hM hρ hbound hL hLip hσ_cont hσ_pos
            ht.1 hx_icc.continuousOn
            (fun s hs ↦ mem_compl_singleton_iff.mp (hx_icc.mem_domain hs))
            (fun s hs ↦ hx_icc.hasDerivWithinAt hs)
          simpa [hx_ico.apply_zero] using hle
        have hx_tendsto : Tendsto x (𝓝[<] T_max) (𝓝 0) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          let K : Set H := closedBall (0 : H) (M * ‖x₀‖) \ ball (0 : H) ε
          have hK_comp : IsCompact K :=
            isCompact_of_isClosed_isBounded (isClosed_closedBall.sdiff isOpen_ball)
              (isBounded_closedBall.subset Set.sdiff_subset)
          have hK_sub : K ⊆ ({0}ᶜ : Set H) := fun z hz h0 ↦
            hz.2 (by rw [h0]; exact mem_ball_self hε)
          obtain ⟨t₀, ht₀, hnot_mem⟩ := hexit K hK_comp hK_sub
          have hev_out : ∀ᶠ t in 𝓝[<] T_max, x t ∉ K :=
            ODE.eventually_not_mem_of_compact_exit ⟨t₀, ht₀, hnot_mem⟩
          have hev_ico : ∀ᶠ t in 𝓝[<] T_max, t ∈ Ico 0 T_max := by
            filter_upwards [Ico_mem_nhdsLT hT_max] with t ht
            exact ht
          filter_upwards [hev_out, hev_ico] with t hnot ht
          have hcb : x t ∈ closedBall (0 : H) (M * ‖x₀‖) := by
            rw [mem_closedBall, dist_zero_right]
            exact hx_bdd t ht
          have hball : x t ∈ ball (0 : H) ε := by
            by_contra hnb
            exact hnot ⟨hcb, hnb⟩
          simpa [mem_ball, dist_zero_right] using hball
        let x_ext : ℝ → H := fun t ↦ if t < T_max then x t else 0
        have hx_ext_lt : ∀ {t : ℝ}, t < T_max → x_ext t = x t := fun ht ↦ by simp [x_ext, ht]
        have hx_ext_ge : ∀ {t : ℝ}, T_max ≤ t → x_ext t = 0 :=
          fun ht ↦ by simp [x_ext, not_lt.mpr ht]
        refine ⟨x_ext, hx_ext_lt hT_max ▸ hx_ico.apply_zero, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
        rcases lt_trichotomy t T_max with hlt | h_eq | hgt
        · have hev : x_ext =ᶠ[𝓝[Ici 0] t] x :=
            eventually_nhdsWithin_of_eventually_nhds
              (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ hx_ext_lt hs)
          have hmem_nhds : Ico 0 T_max ∈ 𝓝[Ici (0 : ℝ)] t :=
            inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hlt)
          have hd_x : HasDerivWithinAt x (v (x t)) (Ici 0) t :=
            (hx_ico.hasDerivWithinAt ⟨ht, hlt⟩).mono_of_mem_nhdsWithin hmem_nhds
          rw [hx_ext_lt hlt]
          exact hd_x.congr_of_eventuallyEq hev (hx_ext_lt hlt)
        · have hd_T : HasDerivAt x_ext 0 T_max := by
            rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
            intro ε hε
            have hv_nhds : ∀ᶠ z in 𝓝 (0 : H), ‖v z‖ ≤ ε := by
              filter_upwards [hv_cont.continuousAt.tendsto
                (hv0 ▸ ball_mem_nhds (0 : H) hε)] with z hz
              rw [mem_preimage, mem_ball, hv0, dist_zero_right] at hz
              exact hz.le
            obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
              Metric.mem_nhdsWithin_iff.mp (hx_tendsto.eventually hv_nhds)
            rw [Metric.eventually_nhds_iff]
            refine ⟨min δ₁ T_max, lt_min hδ₁ hT_max, fun h hh ↦ ?_⟩
            rw [dist_zero_right, Real.norm_eq_abs] at hh
            rw [hx_ext_ge le_rfl, smul_zero, sub_zero, sub_zero, Real.norm_eq_abs]
            rcases le_or_gt 0 h with hh_nn | hh_neg
            · rw [hx_ext_ge (by linarith), norm_zero]
              exact mul_nonneg hε.le (abs_nonneg h)
            · have hle_T : T_max + h < T_max := by linarith
              have hnn_T : 0 ≤ T_max + h := by
                have h1 : |h| < T_max := hh.trans_le (min_le_right _ _)
                rw [abs_of_neg hh_neg] at h1
                linarith
              have h_sub_δ₁ : -h < δ₁ := by
                have h1 : |h| < δ₁ := hh.trans_le (min_le_left _ _)
                rwa [abs_of_neg hh_neg] at h1
              have h_r_le : ∀ r ∈ Ioo (T_max + h) T_max, ‖x r - x (T_max + h)‖ ≤ ε * |h| := by
                intro r hr
                have hsub : Icc (T_max + h) r ⊆ Ico 0 T_max := fun s hs ↦
                  ⟨hnn_T.trans hs.1, hs.2.trans_lt hr.2⟩
                have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
                  (fun s hs ↦ (hx_ico.hasDerivWithinAt (hsub hs)).mono hsub)
                  (fun s hs ↦ hδ₁_spec ⟨by
                    rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr (hsub hs).2)]
                    linarith [hs.1], (hsub hs).2⟩)
                  (convex_Icc _ _) ⟨le_rfl, hr.1.le⟩ ⟨hr.1.le, le_rfl⟩
                rw [Real.norm_of_nonneg (sub_nonneg.mpr hr.1.le)] at hmvt
                have hlen : r - (T_max + h) ≤ |h| := by
                  rw [abs_of_neg hh_neg]; linarith [hr.2]
                exact hmvt.trans (mul_le_mul_of_nonneg_left hlen hε.le)
              have htend : Tendsto (fun r ↦ ‖x r - x (T_max + h)‖) (𝓝[<] T_max)
                  (𝓝 ‖(0 : H) - x (T_max + h)‖) :=
                (hx_tendsto.sub_const _).norm
              have hlim : ‖(0 : H) - x (T_max + h)‖ ≤ ε * |h| :=
                le_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsLT hle_T) h_r_le)
              rw [zero_sub, norm_neg] at hlim
              rwa [hx_ext_lt hle_T]
          rw [h_eq, hx_ext_ge le_rfl, hv0]
          exact hd_T.hasDerivWithinAt
        · have hev : x_ext =ᶠ[𝓝[Ici 0] t] fun _ ↦ (0 : H) :=
            eventually_nhdsWithin_of_eventually_nhds
              (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ hx_ext_ge hs.le)
          rw [hx_ext_ge hgt.le, hv0]
          exact (hasDerivWithinAt_const t (Ici 0) (0 : H)).congr_of_eventuallyEq hev
            (hx_ext_ge hgt.le)
  · have hstay_zero : ∀ x : ℝ → H, ODE.IsGlobalForwardODESol v Set.univ x₀ x →
        ∀ {s : ℝ}, 0 ≤ s → x s = 0 → ∀ t ≥ s, x t = 0 := fun x hx {s} hs hxs t ht ↦ by
      by_contra hxt
      let A : Set ℝ := {u ∈ Icc s t | x u = 0}
      have hA_closed : IsClosed A :=
        (hx.continuousOn.mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs))).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_singleton
      have hA_ne : A.Nonempty := ⟨s, ⟨le_rfl, ht⟩, hxs⟩
      have hA_bdd : BddAbove A := ⟨t, fun _ hu ↦ hu.1.2⟩
      let u₀ : ℝ := sSup A
      have hu₀ : u₀ ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
      have hu₀_lt : u₀ < t := lt_of_le_of_ne hu₀.1.2 fun h ↦ hxt (h ▸ hu₀.2)
      have hne_ioc : ∀ u ∈ Ioc u₀ t, x u ≠ 0 := fun u hu hxu ↦
        not_le_of_gt hu.1 (le_csSup hA_bdd ⟨⟨hu₀.1.1.trans hu.1.le, hu.2⟩, hxu⟩)
      have hbound_ioc : ∀ a ∈ Ioc u₀ t, ‖x t‖ ≤ M * ‖x a‖ := fun a ha ↦ by
        have hsub_ici : Icc a t ⊆ Ici 0 :=
          Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (hs.trans (hu₀.1.1.trans ha.1.le)))
        exact norm_le_mul_of_scaled_sol_compl_zero hM hρ hbound hL hLip hσ_cont hσ_pos ha.2
          (hx.continuousOn.mono hsub_ici)
          (fun u hu ↦ hne_ioc u ⟨ha.1.trans_le hu.1, hu.2⟩)
          (fun u hu ↦ (hx.2.2 u (hsub_ici hu)).mono hsub_ici)
      have htend : Tendsto (fun a : ℝ ↦ M * ‖x a‖) (𝓝[>] u₀) (𝓝 0) := by
        have hxc : ContinuousWithinAt x (Ioi u₀) u₀ :=
          (hx.continuousOn u₀ (mem_Ici.mpr (hs.trans hu₀.1.1))).mono
            (Ioi_subset_Ici (hs.trans hu₀.1.1))
        simpa [hu₀.2] using tendsto_const_nhds.mul hxc.norm.tendsto
      have hxt_le : ‖x t‖ ≤ 0 := by
        refine ge_of_tendsto htend ?_
        filter_upwards [Ioc_mem_nhdsGT hu₀_lt] with a ha
        exact hbound_ioc a ha
      exact hxt (norm_eq_zero.mp (le_antisymm hxt_le (norm_nonneg _)))
    intro x₁ x₂ hx₁ hx₂ t ht
    by_contra hne
    let S : Set ℝ := {s ∈ Ici (0 : ℝ) | x₁ s ≠ x₂ s}
    have hS_ne : S.Nonempty := ⟨t, ht, hne⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1⟩
    let tStar : ℝ := sInf S
    have htStar_nn : 0 ≤ tStar := le_csInf hS_ne fun _ hs ↦ hs.1
    have htStar_eq : x₁ tStar = x₂ tStar := by
      by_contra hdiff
      rcases eq_or_lt_of_le htStar_nn with h0 | hpos
      · exact hdiff (by rw [← h0, hx₁.apply_zero, hx₂.apply_zero])
      · have hx₁_ca : ContinuousAt x₁ tStar :=
          (hx₁.continuousOn tStar (mem_Ici.mpr htStar_nn)).continuousAt (Ici_mem_nhds hpos)
        have hx₂_ca : ContinuousAt x₂ tStar :=
          (hx₂.continuousOn tStar (mem_Ici.mpr htStar_nn)).continuousAt (Ici_mem_nhds hpos)
        have hnhds : ∀ᶠ s in 𝓝 tStar, x₁ s ≠ x₂ s :=
          (hx₁_ca.prodMk hx₂_ca).preimage_mem_nhds
            ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hdiff)
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
        let ε : ℝ := min (δ / 2) (tStar / 2)
        have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos hpos)
        have hmem_S : tStar - ε ∈ S := by
          have hneg : tStar - ε - tStar < 0 := by linarith
          refine ⟨?_, hball ?_⟩
          · change 0 ≤ tStar - min (δ / 2) (tStar / 2)
            linarith [min_le_right (δ / 2) (tStar / 2)]
          · rw [mem_ball, Real.dist_eq, abs_of_neg hneg]
            change -(tStar - min (δ / 2) (tStar / 2) - tStar) < δ
            linarith [min_le_left (δ / 2) (tStar / 2)]
        have hle_inf : tStar ≤ tStar - ε := csInf_le hS_bdd hmem_S
        linarith
    by_cases hzero : x₁ tStar = 0
    · have hzero₂ : x₂ tStar = 0 := htStar_eq ▸ hzero
      have h1t : x₁ t = 0 := hstay_zero x₁ hx₁ htStar_nn hzero t (csInf_le hS_bdd ⟨ht, hne⟩)
      have h2t : x₂ t = 0 := hstay_zero x₂ hx₂ htStar_nn hzero₂ t (csInf_le hS_bdd ⟨ht, hne⟩)
      exact hne (h1t.trans h2t.symm)
    · have hzStar : x₁ tStar ∈ ({0}ᶜ : Set H) := mem_compl_singleton_iff.mpr hzero
      have hcont₁ : ContinuousWithinAt (fun r : ℝ ↦ x₁ (tStar + r)) (Ici 0) 0 := by
        have hc1 : ContinuousWithinAt x₁ (Ici 0) (tStar + 0) := by
          simpa using hx₁.continuousOn tStar (mem_Ici.mpr htStar_nn)
        have hc2 : ContinuousWithinAt (fun r : ℝ ↦ tStar + r) (Ici 0) 0 :=
          ((continuous_const.add continuous_id).continuousAt).continuousWithinAt
        exact hc1.comp hc2 fun r hr ↦ by simp only [mem_Ici] at hr ⊢; linarith
      have hcont₂ : ContinuousWithinAt (fun r : ℝ ↦ x₂ (tStar + r)) (Ici 0) 0 := by
        have hc1 : ContinuousWithinAt x₂ (Ici 0) (tStar + 0) := by
          simpa using hx₂.continuousOn tStar (mem_Ici.mpr htStar_nn)
        have hc2 : ContinuousWithinAt (fun r : ℝ ↦ tStar + r) (Ici 0) 0 :=
          ((continuous_const.add continuous_id).continuousAt).continuousWithinAt
        exact hc1.comp hc2 fun r hr ↦ by simp only [mem_Ici] at hr ⊢; linarith
      have hev₁ : ∀ᶠ r in 𝓝[Ici (0 : ℝ)] 0, x₁ (tStar + r) ∈ ({0}ᶜ : Set H) :=
        hcont₁.preimage_mem_nhdsWithin (isOpen_compl_singleton.mem_nhds (by simpa using hzStar))
      have hev₂ : ∀ᶠ r in 𝓝[Ici (0 : ℝ)] 0, x₂ (tStar + r) ∈ ({0}ᶜ : Set H) :=
        hcont₂.preimage_mem_nhdsWithin
          (isOpen_compl_singleton.mem_nhds (by simpa [htStar_eq] using hzStar))
      obtain ⟨δ, hδ_pos, hδ_mem⟩ := Metric.mem_nhdsWithin_iff.mp (hev₁.and hev₂)
      have hy₁ : ODE.IsForwardODESolIco v ({0}ᶜ : Set H) (x₁ tStar) δ
          (fun r ↦ x₁ (tStar + r)) := by
        refine ⟨hδ_pos, by simp, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
        · refine (hδ_mem ⟨?_, hr.1⟩).1
          rw [mem_ball, dist_zero_right, Real.norm_of_nonneg hr.1]
          exact hr.2
        · have hd1 : HasDerivWithinAt (fun u : ℝ ↦ tStar + u) 1 (Ico 0 δ) r :=
            ((hasDerivAt_id r).const_add tStar).hasDerivWithinAt
          have hd2 : HasDerivWithinAt x₁ (v (x₁ (tStar + r))) (Ici 0) (tStar + r) :=
            hx₁.2.2 (tStar + r) (mem_Ici.mpr (by linarith [hr.1]))
          have hmaps : MapsTo (fun u : ℝ ↦ tStar + u) (Ico 0 δ) (Ici 0) := fun u hu ↦ by
            simp only [mem_Ici]; linarith [hu.1]
          simpa [Function.comp_def] using hd2.scomp r hd1 hmaps
      have hy₂ : ODE.IsForwardODESolIco v ({0}ᶜ : Set H) (x₁ tStar) δ
          (fun r ↦ x₂ (tStar + r)) := by
        refine ⟨hδ_pos, by simp [htStar_eq], fun r hr ↦ ?_, fun r hr ↦ ?_⟩
        · refine (hδ_mem ⟨?_, hr.1⟩).2
          rw [mem_ball, dist_zero_right, Real.norm_of_nonneg hr.1]
          exact hr.2
        · have hd1 : HasDerivWithinAt (fun u : ℝ ↦ tStar + u) 1 (Ico 0 δ) r :=
            ((hasDerivAt_id r).const_add tStar).hasDerivWithinAt
          have hd2 : HasDerivWithinAt x₂ (v (x₂ (tStar + r))) (Ici 0) (tStar + r) :=
            hx₂.2.2 (tStar + r) (mem_Ici.mpr (by linarith [hr.1]))
          have hmaps : MapsTo (fun u : ℝ ↦ tStar + u) (Ico 0 δ) (Ici 0) := fun u hu ↦ by
            simp only [mem_Ici]; linarith [hu.1]
          simpa [Function.comp_def] using hd2.scomp r hd1 hmaps
      have heq_ico : EqOn (fun r ↦ x₁ (tStar + r)) (fun r ↦ x₂ (tStar + r)) (Ico 0 δ) :=
        ODE.eqOn_Ico_of_locallyLipschitzOn hv_loc hy₁ hy₂
      have hge_delta : tStar + δ ≤ tStar := by
        refine le_csInf hS_ne fun s hs ↦ ?_
        by_contra hlt
        push Not at hlt
        have htStar_le : tStar ≤ s := csInf_le hS_bdd hs
        have hdiff_eq := heq_ico ⟨sub_nonneg.mpr htStar_le, sub_lt_iff_lt_add'.mpr hlt⟩
        simp only [add_sub_cancel] at hdiff_eq
        exact hs.2 hdiff_eq
      linarith

/-- **Lemma 4 (finite-time scaling)**: for any initial condition
$x(0) \in H$, the normalized system $\dot{x} = \sigma_{\mathrm{fin}}(x) F(x)$ admits a unique
global forward solution on $[0, \infty)$. -/
theorem lemma_exst_uni_fin {F : H → H} {L η lam : ℝ}
    (hexp : IsGloballyExpStable F)
    (hL : 0 < L) (hLip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hη : 0 < η) (hlam₁ : lam < 1) (x₀ : H) :
    (∃ x : ℝ → H, ODE.IsGlobalForwardODESol (normalizedField (finScaling F η lam) F)
      Set.univ x₀ x) ∧
    (∀ x₁ x₂ : ℝ → H,
      ODE.IsGlobalForwardODESol (normalizedField (finScaling F η lam) F) Set.univ x₀ x₁ →
      ODE.IsGlobalForwardODESol (normalizedField (finScaling F η lam) F) Set.univ x₀ x₂ →
      ∀ t ≥ (0 : ℝ), x₁ t = x₂ t) := by
  have hcont := continuous_normalizedField_fin hexp hL hLip hη hlam₁
  have hloc := locallyLipschitzOn_compl_zero_fin (lam := lam) hexp hL hLip hη
  have hF_cont : Continuous F := continuous_of_norm_lip hL hLip
  have hσ_cont : ContinuousOn (finScaling F η lam) ({0}ᶜ : Set H) := fun z hz ↦ by
    have hFz : F z ≠ 0 := ne_zero_of_expStable hexp (mem_compl_singleton_iff.mp hz)
    have hev : finScaling F η lam =ᶠ[𝓝 z] fun y ↦ η * ‖F y‖ ^ (-lam) := by
      have hne : ∀ᶠ y in 𝓝 z, F y ≠ 0 := hF_cont.continuousAt.eventually_ne hFz
      exact hne.mono fun y hy ↦ finScaling_apply_of_ne_zero F η lam hy
    have hrpow : ContinuousAt (fun r : ℝ ↦ r ^ (-lam)) ‖F z‖ :=
      Real.continuousAt_rpow_const ‖F z‖ (-lam) (Or.inl (norm_ne_zero_iff.mpr hFz))
    exact (((continuousAt_const.mul
      (hrpow.comp (f := fun y : H ↦ ‖F y‖) hF_cont.continuousAt.norm)).congr
        hev.symm).continuousWithinAt)
  have hσ_pos : ∀ z : H, z ≠ 0 → 0 < finScaling F η lam z := fun z hz ↦ by
    have hFz : F z ≠ 0 := ne_zero_of_expStable hexp hz
    rw [finScaling_apply_of_ne_zero F η lam hFz]
    exact mul_pos hη (Real.rpow_pos_of_pos (norm_pos_iff.mpr hFz) _)
  exact existsUnique_globalForward_of_scaled_expStable hexp hL hLip hσ_cont hσ_pos hcont hloc x₀

/-- **Lemma 4 (fixed-time scaling)**: for any initial condition
$x(0) \in H$, the normalized system $\dot{x} = \sigma_{\mathrm{fxd}}(x) F(x)$ admits a unique
global forward solution on $[0, \infty)$. -/
theorem lemma_exst_uni_fxd {F : H → H} {L η₁ η₂ lam₁ lam₂ : ℝ}
    (hexp : IsGloballyExpStable F)
    (hL : 0 < L) (hLip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hlam₁₁ : lam₁ < 1) (hlam₂ : 0 < lam₂) (x₀ : H) :
    (∃ x : ℝ → H, ODE.IsGlobalForwardODESol (normalizedField (fxdScaling F η₁ η₂ lam₁ lam₂) F)
      Set.univ x₀ x) ∧
    (∀ x₁ x₂ : ℝ → H,
      ODE.IsGlobalForwardODESol (normalizedField (fxdScaling F η₁ η₂ lam₁ lam₂) F) Set.univ x₀ x₁ →
      ODE.IsGlobalForwardODESol (normalizedField (fxdScaling F η₁ η₂ lam₁ lam₂) F) Set.univ x₀ x₂ →
      ∀ t ≥ (0 : ℝ), x₁ t = x₂ t) := by
  have hcont := continuous_normalizedField_fxd hexp hL hLip hη₁ hη₂ hlam₁₁ hlam₂
  have hloc := locallyLipschitzOn_compl_zero_fxd (lam₁ := lam₁) (lam₂ := lam₂) hexp hL hLip hη₁ hη₂
  have hF_cont : Continuous F := continuous_of_norm_lip hL hLip
  have hσ_cont : ContinuousOn (fxdScaling F η₁ η₂ lam₁ lam₂) ({0}ᶜ : Set H) := fun z hz ↦ by
    have hFz : F z ≠ 0 := ne_zero_of_expStable hexp (mem_compl_singleton_iff.mp hz)
    have hev : fxdScaling F η₁ η₂ lam₁ lam₂ =ᶠ[𝓝 z]
        fun y ↦ η₁ * ‖F y‖ ^ (-lam₁) + η₂ * ‖F y‖ ^ lam₂ := by
      have hne : ∀ᶠ y in 𝓝 z, F y ≠ 0 := hF_cont.continuousAt.eventually_ne hFz
      exact hne.mono fun y hy ↦ fxdScaling_apply_of_ne_zero F η₁ η₂ lam₁ lam₂ hy
    have hr1 : ContinuousAt (fun r : ℝ ↦ r ^ (-lam₁)) ‖F z‖ :=
      Real.continuousAt_rpow_const ‖F z‖ (-lam₁) (Or.inl (norm_ne_zero_iff.mpr hFz))
    have hr2 : ContinuousAt (fun r : ℝ ↦ r ^ lam₂) ‖F z‖ :=
      Real.continuousAt_rpow_const ‖F z‖ lam₂ (Or.inl (norm_ne_zero_iff.mpr hFz))
    have hnorm : ContinuousAt (fun y : H ↦ ‖F y‖) z := hF_cont.continuousAt.norm
    exact (((continuousAt_const.mul (hr1.comp (f := fun y : H ↦ ‖F y‖) hnorm)).add
      (continuousAt_const.mul (hr2.comp (f := fun y : H ↦ ‖F y‖) hnorm))).congr
        hev.symm).continuousWithinAt
  have hσ_pos : ∀ z : H, z ≠ 0 → 0 < fxdScaling F η₁ η₂ lam₁ lam₂ z := fun z hz ↦ by
    have hFz : F z ≠ 0 := ne_zero_of_expStable hexp hz
    rw [fxdScaling_apply_of_ne_zero F η₁ η₂ lam₁ lam₂ hFz]
    have h1 : 0 < η₁ * ‖F z‖ ^ (-lam₁) :=
      mul_pos hη₁ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hFz) _)
    have h2 : 0 ≤ η₂ * ‖F z‖ ^ lam₂ := mul_nonneg hη₂.le (Real.rpow_nonneg (norm_nonneg _) _)
    linarith
  exact existsUnique_globalForward_of_scaled_expStable hexp hL hLip hσ_cont hσ_pos hcont hloc x₀

end ExistenceAndUniqueness

/-! ### 6. Non-Vacuity and Nonzero Evaluation Witnesses -/

section Witnesses

/-- Nonzero evaluation witness for `finScaling` and `fxdScaling`, and non-degenerate (`Fin 2`)
witness for `HasLowerGrowthBound`, `theorem_fin`, `theorem_fxd_unsimplified`, `theorem_fxd`,
`lemma_exst_uni_fin`, and `lemma_exst_uni_fxd`. -/
theorem normalizedFlows_fin2_witness :
    let E2 := EuclideanSpace ℝ (Fin 2); let F : E2 → E2 := fun x ↦ -x
    let x₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
    finScaling F 1 (1 / 2) x₀ = 1 ∧ fxdScaling F 1 1 (1 / 2) 2 x₀ = 2 ∧
      HasLowerGrowthBound F 1 1 ∧
      IsGloballyFiniteTimeStable (normalizedField (finScaling F 1 (1 / 2)) F) ∧
      IsGloballyFixedTimeStable (normalizedField (fxdScaling F 1 1 (1 / 2) 2) F) ∧
      (∃ x : ℝ → E2, ODE.IsGlobalForwardODESol
        (normalizedField (finScaling F 1 (1 / 2)) F) Set.univ x₀ x) ∧
      (∃ x : ℝ → E2, ODE.IsGlobalForwardODESol
        (normalizedField (fxdScaling F 1 1 (1 / 2) 2) F) Set.univ x₀ x) := by
  dsimp only
  obtain ⟨hlyap, hexp, _⟩ := stabilityDefs_fin2_witness
  have hLip : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖(-x) - (-y)‖ ≤ 1 * ‖x - y‖ := fun x y ↦ by
    rw [one_mul, neg_sub_neg, norm_sub_rev]
  have hlow : HasLowerGrowthBound (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) 1 1 := fun _ ↦ by simp
  have hne : -(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h ↦ by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at this
  have hnorm : ‖-(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [norm_neg]; simp [PiLp.norm_single]
  have _ := (theorem_fxd_unsimplified hlyap neg_zero zero_lt_one hLip zero_lt_one zero_lt_one
    hlow zero_lt_one zero_lt_one (lam₁ := 1 / 2) (lam₂ := 2) (by norm_num) (by norm_num)
    (by norm_num)).1
  refine ⟨?_, ?_, hlow,
    (theorem_fin hlyap neg_zero zero_lt_one hLip zero_lt_one (lam := 1 / 2)
      (by norm_num) (by norm_num)).1,
    (theorem_fxd hlyap neg_zero le_rfl zero_lt_one hLip zero_lt_one zero_lt_one hlow zero_lt_one
      zero_lt_one (lam₁ := 1 / 2) (lam₂ := 2) (by norm_num) (by norm_num) (by norm_num)).1,
    (lemma_exst_uni_fin hexp zero_lt_one hLip zero_lt_one (lam := 1 / 2) (by norm_num) _).1,
    (lemma_exst_uni_fxd hexp zero_lt_one hLip zero_lt_one zero_lt_one (lam₁ := 1 / 2) (lam₂ := 2)
      (by norm_num) (by norm_num) _).1⟩
  · rw [finScaling_apply_of_ne_zero _ _ _ hne, hnorm]; norm_num
  · rw [fxdScaling_apply_of_ne_zero _ _ _ _ _ hne, hnorm]; norm_num

end Witnesses

end Papers.arxiv_2409_11713
