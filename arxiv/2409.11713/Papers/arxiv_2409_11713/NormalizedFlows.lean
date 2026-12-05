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

/-!
# Finite- and Fixed-Time Stabilization via State-Dependent Scaling (Section 3)

Formalization of Section 3 of Ozaslan and Jovanović (`arXiv:2409.11713`):

1. **Normalized dynamics and scaling laws** (`normalizedField`, `finScaling`,
   `HasLowerGrowthBound`, `fxdScaling` corresponding to equations `(8)`–`(11)`).
2. **Global finite-time stabilization** (`theorem_fin`, Theorem 1,
   equation `(12)`).
3. **Global fixed-time stabilization** (`theorem_fxd_unsimplified` and `theorem_fxd`, Theorem 2,
equation `(14)` under $k_2 \ge 1$, together with the counterexample
   `theorem_fxd_counterexample_small_k2` for $0 < k_2 < 1$).
4. **Lipschitz-gradient sufficient condition** (`grad_lower_of_lipschitzGrad_lyapunov`, Remark 2).
5. **Global existence and uniqueness of normalized trajectories** (`lemma_exst_uni_fin`,
   `lemma_exst_uni_fxd`, Lemma 4).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2409_11713

/-! ### 1. Normalized Vector Fields and Scaling Factors (Equations `(8)`–`(11)`) -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **State-dependent scaled (normalized) dynamics** $\dot{x} = \sigma(x) F(x)$
(equation `(8)`). -/
@[expose] def normalizedField (σ : E → ℝ) (F : E → E) (x : E) : E :=
  σ x • F x

@[simp]
theorem normalizedField_apply (σ : E → ℝ) (F : E → E) (x : E) :
    normalizedField σ F x = σ x • F x :=
  rfl

theorem normalizedField_def (σ : E → ℝ) (F : E → E) (x : E) :
    normalizedField σ F x = σ x • F x :=
  rfl

/-- **Finite-time scaling factor** (equation `(9)`):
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
(equation `(10)`). -/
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

/-- **Fixed-time scaling factor** (equation `(11)`):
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

/-- **Theorem 1** (`\label{theorem.fin}`, equation `(12)`): if the origin is globally exponentially
stable for $\dot{x} = F(x)$ with quadratic Lyapunov function $V$ and parameters $(k_1, k_2, k_3)$,
and $F$ is globally $L$-Lipschitz ($L > 0$) with $F(0) = 0$, then the origin is globally
finite-time stable for $\dot{x} = \sigma(x) F(x)$ with scaling `(9)`, and for every trajectory $x$,
$$T(x(0)) \le \frac{2 k_2 L^\lambda}{k_3 \eta \lambda} \|x(0)\|^\lambda.$$ -/
theorem theorem_fin {F : H → H} {V : H → ℝ} {k₁ k₂ k₃ L η lam : ℝ}
    (hlyap : IsQuadraticLyapunov F V k₁ k₂ k₃) (hF0 : F 0 = 0)
    (hL : 0 < L) (hLip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hη : 0 < η) (hlam₀ : 0 < lam) (hlam₁ : lam < 1) :
    IsGloballyFiniteTimeStable (normalizedField (finScaling F η lam) F) ∧
      ∀ x : ℝ → H, ODE.IsGlobalForwardODESol (normalizedField (finScaling F η lam) F)
          Set.univ (x 0) x →
        (∀ t ≥ (2 * k₂ * L ^ lam / (k₃ * η * lam)) * ‖x 0‖ ^ lam, x t = 0) ∧
        ODE.settlingTime x 0 ≤ (2 * k₂ * L ^ lam / (k₃ * η * lam)) * ‖x 0‖ ^ lam := by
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

/-- **Theorem 2 (exact unsimplified bound)** (`\label{theorem.fxd}`, equation `(15)` in proof):
for all $k_2 > 0$, the origin is globally fixed-time stable for $\dot{x} = \sigma(x) F(x)$ with
scaling `(11)` and uniform settling-time bound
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
          (∀ t ≥ Tbar, x t = 0) ∧ ODE.settlingTime x 0 ≤ Tbar) ∧
        (∀ sol : H → ℝ → H,
          (∀ x₀ : H, ODE.IsGlobalForwardODESol
            (normalizedField (fxdScaling F η₁ η₂ lam₁ lam₂) F) Set.univ x₀ (sol x₀)) →
          sSup (Set.range fun x₀ : H ↦ ODE.settlingTime (sol x₀) 0) <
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

/-- **Theorem 2** (`\label{theorem.fxd}`, equation `(14)`): under $k_2 \ge 1$ (always achievable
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
          (∀ t ≥ Tbar, x t = 0) ∧ ODE.settlingTime x 0 ≤ Tbar) := by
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

/-- **Counterexample to unscaled formula `(14)` when $0 < k_2 < 1$**
(`README.md#formalization-notes`):
on $\mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`) with $F(x) = -x$, $V(x) = 10^{-4}\|x\|^2$,
$(k_1, k_2, k_3) = (10^{-4}, 10^{-4}, 2\cdot 10^{-4})$, $(L, m, \beta) = (1, 1, 1)$, and
$(\eta_1, \eta_2, \lambda_1, \lambda_2) = (1, 1, 1/2, 2)$, every hypothesis of Theorem 2 holds,
formula `(14)` evaluates to $T_{\mathrm{eq14}} = 4.5 \times 10^{-4}$, yet any trajectory starting
at $\|x(0)\| = 1$ satisfies $x(t) \ne 0$ at $t = T_{\mathrm{eq14}}$. -/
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
    let T_eq14 : ℝ := (2 * k₂ ^ (1 + β * lam₂ / 2) / k₃) *
      (2 * L ^ lam₁ / (η₁ * lam₁) + 1 / (η₂ * m ^ lam₂ * β * lam₂))
    IsQuadraticLyapunov F V k₁ k₂ k₃ ∧ F 0 = 0 ∧
      (∀ x y : E1, ‖F x - F y‖ ≤ L * ‖x - y‖) ∧ HasLowerGrowthBound F m β ∧
      T_eq14 = 9 / 20000 ∧
      ∀ x : ℝ → E1,
        ODE.IsGlobalForwardODESol (normalizedField (fxdScaling F η₁ η₂ lam₁ lam₂) F)
          Set.univ (x 0) x →
        ‖x 0‖ = 1 → x T_eq14 ≠ 0 := by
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
/-- **Remark 2** (footnote 3): if $V$ has $\ell$-Lipschitz gradient $\nabla V$ ($\ell > 0$) and
satisfies $k_1 \|x\|^2 \le V(x) \le k_2 \|x\|^2$ and $\langle \nabla V(x), F(x) \rangle \le
-k_3 \|x\|^2$, then $F$ satisfies the lower growth bound `(10)` with $m = k_3 / \ell$ and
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

omit [ProperSpace H] in
private lemma continuous_normalizedField_fin {F : H → H} {V : H → ℝ} {k₁ k₂ k₃ L η lam : ℝ}
    (hlyap : IsQuadraticLyapunov F V k₁ k₂ k₃) (hF0 : F 0 = 0)
    (hL : 0 < L) (hLip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hη : 0 < η) (hlam₁ : lam < 1) :
    Continuous (normalizedField (finScaling F η lam) F) := by
  have hF_cont : Continuous F := by
    refine LipschitzWith.continuous (K := ⟨L, hL.le⟩)
      (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm]
    exact hLip x y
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
  · have hFx : F x ≠ 0 := ne_zero_of_quadraticLyapunov hlyap hx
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

omit [ProperSpace H] in
private lemma continuous_normalizedField_fxd {F : H → H} {V : H → ℝ}
    {k₁ k₂ k₃ L η₁ η₂ lam₁ lam₂ : ℝ}
    (hlyap : IsQuadraticLyapunov F V k₁ k₂ k₃) (hF0 : F 0 = 0)
    (hL : 0 < L) (hLip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hlam₁₁ : lam₁ < 1) (hlam₂ : 0 < lam₂) :
    Continuous (normalizedField (fxdScaling F η₁ η₂ lam₁ lam₂) F) := by
  have hF_cont : Continuous F := by
    refine LipschitzWith.continuous (K := ⟨L, hL.le⟩)
      (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm]
    exact hLip x y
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
  · have hFx : F x ≠ 0 := ne_zero_of_quadraticLyapunov hlyap hx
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
private lemma locallyLipschitzOn_compl_zero_fin {F : H → H} {V : H → ℝ} {k₁ k₂ k₃ L η lam : ℝ}
    (hlyap : IsQuadraticLyapunov F V k₁ k₂ k₃)
    (hL : 0 < L) (hLip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hη : 0 < η) :
    LocallyLipschitzOn ({0}ᶜ : Set H) (normalizedField (finScaling F η lam) F) := by
  have hF_lip : LipschitzWith ⟨L, hL.le⟩ F :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by rw [dist_eq_norm, dist_eq_norm]; exact hLip x y
  intro z hz
  have hFz : F z ≠ 0 := ne_zero_of_quadraticLyapunov hlyap (mem_compl_singleton_iff.mp hz)
  let c : ℝ := ‖F z‖ / 2
  have hc : 0 < c := half_pos (norm_pos_iff.mpr hFz)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hF_lip.continuous.continuousAt.norm.preimage_mem_nhds
      (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hFz))))
  let M_F : ℝ := ‖F z‖ + L * δ
  let K_r : ℝ := η * (|-lam| * max (c ^ (-lam - 1)) (M_F ^ (-lam - 1)))
  have hK_r_nn : 0 ≤ K_r := by
    dsimp [K_r]
    have := le_max_of_le_left (Real.rpow_nonneg hc.le (-lam - 1)) (c := M_F ^ (-lam - 1))
    positivity
  refine ⟨⟨K_r * L * M_F + η * max (c ^ (-lam)) (M_F ^ (-lam)) * L, by
    have := le_max_of_le_left (Real.rpow_nonneg hc.le (-lam)) (c := M_F ^ (-lam))
    positivity⟩, ball z δ, nhdsWithin_le_nhds (ball_mem_nhds z hδ), ?_⟩
  have hpow_lip := lipschitzOnWith_rpow_Icc (c := c) (M := M_F) (p := -lam) hc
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
  have hσ_lip : |η * ‖F x‖ ^ (-lam) - η * ‖F y‖ ^ (-lam)| ≤ K_r * L * ‖x - y‖ := by
    have hd := hpow_lip.dist_le_mul ‖F x‖ ⟨hFx_gt.le, hFx_le⟩ ‖F y‖ ⟨hFy_gt.le, hFy_le⟩
    rw [Real.dist_eq, Real.dist_eq] at hd
    have hnorm_lip : |‖F x‖ - ‖F y‖| ≤ L * ‖x - y‖ :=
      (abs_norm_sub_norm_le _ _).trans (hLip x y)
    calc |η * ‖F x‖ ^ (-lam) - η * ‖F y‖ ^ (-lam)|
        = η * |‖F x‖ ^ (-lam) - ‖F y‖ ^ (-lam)| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg hη.le]
      _ ≤ η * ((|-lam| * max (c ^ (-lam - 1)) (M_F ^ (-lam - 1))) * |‖F x‖ - ‖F y‖|) :=
            mul_le_mul_of_nonneg_left hd hη.le
      _ ≤ η * ((|-lam| * max (c ^ (-lam - 1)) (M_F ^ (-lam - 1))) * (L * ‖x - y‖)) := by
            gcongr
      _ = K_r * L * ‖x - y‖ := by dsimp [K_r]; ring
  have hσy_le : |η * ‖F y‖ ^ (-lam)| ≤ η * max (c ^ (-lam)) (M_F ^ (-lam)) := by
    rw [abs_mul, abs_of_nonneg hη.le, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    refine mul_le_mul_of_nonneg_left ?_ hη.le
    rcases le_total 0 (-lam) with hneg | hneg
    · exact (Real.rpow_le_rpow (norm_nonneg _) hFy_le hneg).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hc hFy_gt.le hneg).trans (le_max_left _ _)
  rw [normalizedField_apply, normalizedField_apply, finScaling_apply_of_ne_zero F η lam hFx_ne,
    finScaling_apply_of_ne_zero F η lam hFy_ne]
  have hsplit : (η * ‖F x‖ ^ (-lam)) • F x - (η * ‖F y‖ ^ (-lam)) • F y =
      (η * ‖F x‖ ^ (-lam) - η * ‖F y‖ ^ (-lam)) • F x +
        (η * ‖F y‖ ^ (-lam)) • (F x - F y) := by
    rw [sub_smul, smul_sub]; abel
  rw [hsplit]
  calc ‖(η * ‖F x‖ ^ (-lam) - η * ‖F y‖ ^ (-lam)) • F x +
          (η * ‖F y‖ ^ (-lam)) • (F x - F y)‖
      ≤ ‖(η * ‖F x‖ ^ (-lam) - η * ‖F y‖ ^ (-lam)) • F x‖ +
          ‖(η * ‖F y‖ ^ (-lam)) • (F x - F y)‖ := norm_add_le _ _
    _ = |η * ‖F x‖ ^ (-lam) - η * ‖F y‖ ^ (-lam)| * ‖F x‖ +
          |η * ‖F y‖ ^ (-lam)| * ‖F x - F y‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
            Real.norm_eq_abs]
    _ ≤ (K_r * L * ‖x - y‖) * M_F +
          (η * max (c ^ (-lam)) (M_F ^ (-lam))) * (L * ‖x - y‖) :=
        add_le_add (mul_le_mul hσ_lip hFx_le (norm_nonneg _) (by positivity))
          (mul_le_mul hσy_le (hLip x y) (norm_nonneg _)
            (mul_nonneg hη.le (le_max_of_le_left (Real.rpow_nonneg hc.le (-lam)))))
    _ = (K_r * L * M_F + η * max (c ^ (-lam)) (M_F ^ (-lam)) * L) * ‖x - y‖ := by ring

omit [ProperSpace H] in
private lemma locallyLipschitzOn_compl_zero_fxd {F : H → H} {V : H → ℝ}
    {k₁ k₂ k₃ L η₁ η₂ lam₁ lam₂ : ℝ}
    (hlyap : IsQuadraticLyapunov F V k₁ k₂ k₃)
    (hL : 0 < L) (hLip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    LocallyLipschitzOn ({0}ᶜ : Set H) (normalizedField (fxdScaling F η₁ η₂ lam₁ lam₂) F) := by
  have hF_lip : LipschitzWith ⟨L, hL.le⟩ F :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by rw [dist_eq_norm, dist_eq_norm]; exact hLip x y
  intro z hz
  have hFz : F z ≠ 0 := ne_zero_of_quadraticLyapunov hlyap (mem_compl_singleton_iff.mp hz)
  let c : ℝ := ‖F z‖ / 2
  have hc : 0 < c := half_pos (norm_pos_iff.mpr hFz)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hF_lip.continuous.continuousAt.norm.preimage_mem_nhds
      (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hFz))))
  let M_F : ℝ := ‖F z‖ + L * δ
  let g_s : ℝ → ℝ := fun r ↦ η₁ * r ^ (-lam₁) + η₂ * r ^ lam₂
  let K_r : ℝ := η₁ * (|-lam₁| * max (c ^ (-lam₁ - 1)) (M_F ^ (-lam₁ - 1))) +
    η₂ * (|lam₂| * max (c ^ (lam₂ - 1)) (M_F ^ (lam₂ - 1)))
  have hK_r_nn : 0 ≤ K_r := by
    dsimp [K_r]
    have h1 := le_max_of_le_left (Real.rpow_nonneg hc.le (-lam₁ - 1)) (c := M_F ^ (-lam₁ - 1))
    have h2 := le_max_of_le_left (Real.rpow_nonneg hc.le (lam₂ - 1)) (c := M_F ^ (lam₂ - 1))
    positivity
  let B_s : ℝ := η₁ * max (c ^ (-lam₁)) (M_F ^ (-lam₁)) + η₂ * max (c ^ lam₂) (M_F ^ lam₂)
  have hB_s : 0 ≤ B_s := by
    dsimp [B_s]
    have h1 := mul_nonneg hη₁.le
      (le_max_of_le_left (Real.rpow_nonneg hc.le (-lam₁)) (c := M_F ^ (-lam₁)))
    have h2 := mul_nonneg hη₂.le
      (le_max_of_le_left (Real.rpow_nonneg hc.le lam₂) (c := M_F ^ lam₂))
    positivity
  refine ⟨⟨K_r * L * M_F + B_s * L, by positivity⟩, ball z δ,
    nhdsWithin_le_nhds (ball_mem_nhds z hδ), ?_⟩
  have hpow1_lip := lipschitzOnWith_rpow_Icc (c := c) (M := M_F) (p := -lam₁) hc
  have hpow2_lip := lipschitzOnWith_rpow_Icc (c := c) (M := M_F) (p := lam₂) hc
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
    change |‖F x‖ ^ (-lam₁) - ‖F y‖ ^ (-lam₁)| ≤
      |-lam₁| * max (c ^ (-lam₁ - 1)) (M_F ^ (-lam₁ - 1)) * |‖F x‖ - ‖F y‖| at hd1
    change |‖F x‖ ^ lam₂ - ‖F y‖ ^ lam₂| ≤
      |lam₂| * max (c ^ (lam₂ - 1)) (M_F ^ (lam₂ - 1)) * |‖F x‖ - ‖F y‖| at hd2
    have hnorm_lip : |‖F x‖ - ‖F y‖| ≤ L * ‖x - y‖ :=
      (abs_norm_sub_norm_le _ _).trans (hLip x y)
    have htri : |g_s ‖F x‖ - g_s ‖F y‖| ≤
        η₁ * |‖F x‖ ^ (-lam₁) - ‖F y‖ ^ (-lam₁)| + η₂ * |‖F x‖ ^ lam₂ - ‖F y‖ ^ lam₂| := by
      dsimp [g_s]
      calc |(η₁ * ‖F x‖ ^ (-lam₁) + η₂ * ‖F x‖ ^ lam₂) -
              (η₁ * ‖F y‖ ^ (-lam₁) + η₂ * ‖F y‖ ^ lam₂)|
          = |η₁ * (‖F x‖ ^ (-lam₁) - ‖F y‖ ^ (-lam₁)) +
              η₂ * (‖F x‖ ^ lam₂ - ‖F y‖ ^ lam₂)| := by ring_nf
        _ ≤ |η₁ * (‖F x‖ ^ (-lam₁) - ‖F y‖ ^ (-lam₁))| +
              |η₂ * (‖F x‖ ^ lam₂ - ‖F y‖ ^ lam₂)| := abs_add_le _ _
        _ = η₁ * |‖F x‖ ^ (-lam₁) - ‖F y‖ ^ (-lam₁)| +
              η₂ * |‖F x‖ ^ lam₂ - ‖F y‖ ^ lam₂| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hη₁.le, abs_of_nonneg hη₂.le]
    calc |g_s ‖F x‖ - g_s ‖F y‖|
        ≤ η₁ * |‖F x‖ ^ (-lam₁) - ‖F y‖ ^ (-lam₁)| + η₂ * |‖F x‖ ^ lam₂ - ‖F y‖ ^ lam₂| := htri
      _ ≤ η₁ * ((|-lam₁| * max (c ^ (-lam₁ - 1)) (M_F ^ (-lam₁ - 1))) * |‖F x‖ - ‖F y‖|) +
            η₂ * ((|lam₂| * max (c ^ (lam₂ - 1)) (M_F ^ (lam₂ - 1))) * |‖F x‖ - ‖F y‖|) := by
          gcongr
      _ = K_r * |‖F x‖ - ‖F y‖| := by dsimp [K_r]; ring
      _ ≤ K_r * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left hnorm_lip hK_r_nn
      _ = K_r * L * ‖x - y‖ := by ring
  have hσy_le : |g_s ‖F y‖| ≤ B_s := by
    dsimp [g_s, B_s]
    have h1 : 0 ≤ η₁ * ‖F y‖ ^ (-lam₁) := mul_nonneg hη₁.le (Real.rpow_nonneg (norm_nonneg _) _)
    have h2 : 0 ≤ η₂ * ‖F y‖ ^ lam₂ := mul_nonneg hη₂.le (Real.rpow_nonneg (norm_nonneg _) _)
    rw [abs_of_nonneg (add_nonneg h1 h2)]
    have hb1 : ‖F y‖ ^ (-lam₁) ≤ max (c ^ (-lam₁)) (M_F ^ (-lam₁)) := by
      rcases le_total 0 (-lam₁) with hneg | hneg
      · exact (Real.rpow_le_rpow (norm_nonneg _) hFy_le hneg).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hc hFy_gt.le hneg).trans (le_max_left _ _)
    have hb2 : ‖F y‖ ^ lam₂ ≤ max (c ^ lam₂) (M_F ^ lam₂) := by
      rcases le_total 0 lam₂ with hneg | hneg
      · exact (Real.rpow_le_rpow (norm_nonneg _) hFy_le hneg).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hc hFy_gt.le hneg).trans (le_max_left _ _)
    exact add_le_add (mul_le_mul_of_nonneg_left hb1 hη₁.le) (mul_le_mul_of_nonneg_left hb2 hη₂.le)
  rw [normalizedField_apply, normalizedField_apply,
    fxdScaling_apply_of_ne_zero F η₁ η₂ lam₁ lam₂ hFx_ne,
    fxdScaling_apply_of_ne_zero F η₁ η₂ lam₁ lam₂ hFy_ne]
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

private lemma existsUnique_globalForward_of_scaledLyapunov {v : H → H} {V : H → ℝ} {k₁ : ℝ}
    (hv_cont : Continuous v) (hv_loc : LocallyLipschitzOn ({0}ᶜ : Set H) v)
    (hV_cd : ContDiff ℝ 1 V) (hk₁ : 0 < k₁) (hV0 : V 0 = 0)
    (hquad : ∀ x : H, k₁ * ‖x‖ ^ 2 ≤ V x)
    (hdec_nonpos : ∀ x : H, fderiv ℝ V x (v x) ≤ 0) :
    ∀ x₀ : H,
      (∃ x : ℝ → H, ODE.IsGlobalForwardODESol v Set.univ x₀ x) ∧
      (∀ x₁ x₂ : ℝ → H,
        ODE.IsGlobalForwardODESol v Set.univ x₀ x₁ →
        ODE.IsGlobalForwardODESol v Set.univ x₀ x₂ →
        ∀ t ≥ (0 : ℝ), x₁ t = x₂ t) := by
  intro x₀
  refine ⟨?_, ?_⟩
  · have hK : IsCompact {x : H | (0 : H →L[ℝ] ℝ) x = (0 : H →L[ℝ] ℝ) x₀ ∧ V x ≤ V x₀} := by
      have heq : {x : H | (0 : H →L[ℝ] ℝ) x = (0 : H →L[ℝ] ℝ) x₀ ∧ V x ≤ V x₀} =
          {x : H | V x ≤ V x₀} := by ext x; simp
      rw [heq]
      refine Metric.isCompact_of_isClosed_isBounded
        (isClosed_le hV_cd.continuous continuous_const) ?_
      rw [isBounded_iff_forall_norm_le]
      refine ⟨Real.sqrt (max (V x₀) 0 / k₁), fun x hx ↦ ?_⟩
      have h1 : k₁ * ‖x‖ ^ 2 ≤ max (V x₀) 0 := (hquad x).trans (hx.trans (le_max_left _ _))
      have h2 : ‖x‖ ^ 2 ≤ max (V x₀) 0 / k₁ := (le_div_iff₀ hk₁).mpr (by linarith)
      have h3 := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq (norm_nonneg x)] at h3
    obtain ⟨γ, hγ0, hγ⟩ := ODE.exists_globalForward_of_continuous_lyapunov hv_cont
      (fun x ↦ (hV_cd.differentiable one_ne_zero x).hasFDerivAt)
      hdec_nonpos (0 : H →L[ℝ] ℝ) (fun _ ↦ rfl) hK
    exact ⟨γ, hγ0, fun _ _ ↦ mem_univ _, fun t ht ↦ (hγ t ht).2.2.1⟩
  · have hV_anti : ∀ x : ℝ → H, ODE.IsGlobalForwardODESol v Set.univ x₀ x →
        AntitoneOn (V ∘ x) (Ici 0) := fun x hx ↦ by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (hV_cd.continuous.comp_continuousOn hx.continuousOn) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Ici] at hs
        exact ((hV_cd.differentiable one_ne_zero (x s)).hasFDerivAt.comp_hasDerivAt s
          (hx.hasDerivAt hs)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at hs
        have hd := ((hV_cd.differentiable one_ne_zero (x s)).hasFDerivAt.comp_hasDerivAt s
          (hx.hasDerivAt hs)).deriv
        rw [hd]
        exact hdec_nonpos (x s)
    have hstay_zero : ∀ x : ℝ → H, ODE.IsGlobalForwardODESol v Set.univ x₀ x →
        ∀ {s : ℝ}, 0 ≤ s → x s = 0 → ∀ t ≥ s, x t = 0 := fun x hx {s} hs hxs t ht ↦ by
      have hle := hV_anti x hx (mem_Ici.mpr hs) (mem_Ici.mpr (hs.trans ht)) ht
      dsimp [Function.comp_def] at hle
      rw [hxs, hV0] at hle
      have hsq0 : ‖x t‖ ^ 2 ≤ 0 := by nlinarith [hquad (x t)]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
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
theorem lemma_exst_uni_fin {F : H → H} {V : H → ℝ} {k₁ k₂ k₃ L η lam : ℝ}
    (hlyap : IsQuadraticLyapunov F V k₁ k₂ k₃) (hF0 : F 0 = 0)
    (hL : 0 < L) (hLip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hη : 0 < η) (hlam₁ : lam < 1) (x₀ : H) :
    (∃ x : ℝ → H, ODE.IsGlobalForwardODESol (normalizedField (finScaling F η lam) F)
      Set.univ x₀ x) ∧
    (∀ x₁ x₂ : ℝ → H,
      ODE.IsGlobalForwardODESol (normalizedField (finScaling F η lam) F) Set.univ x₀ x₁ →
      ODE.IsGlobalForwardODESol (normalizedField (finScaling F η lam) F) Set.univ x₀ x₂ →
      ∀ t ≥ (0 : ℝ), x₁ t = x₂ t) := by
  have hcont := continuous_normalizedField_fin hlyap hF0 hL hLip hη hlam₁
  have hloc := locallyLipschitzOn_compl_zero_fin (lam := lam) hlyap hL hLip hη
  rw [isQuadraticLyapunov_iff] at hlyap
  obtain ⟨hV_cd, hk₁, _, hk₃, hV0, hquad, hdec⟩ := hlyap
  refine existsUnique_globalForward_of_scaledLyapunov hcont hloc
    hV_cd hk₁ hV0 (fun x ↦ (hquad x).1) (fun z ↦ ?_) x₀
  rw [normalizedField_apply, map_smul, smul_eq_mul]
  have hsig_nn : 0 ≤ finScaling F η lam z := finScaling_nonneg F hη.le lam z
  have hdec_z : fderiv ℝ V z (F z) ≤ 0 :=
    (hdec z).trans (by nlinarith [sq_nonneg ‖z‖])
  exact mul_nonpos_of_nonneg_of_nonpos hsig_nn hdec_z

/-- **Lemma 4 (fixed-time scaling)**: for any initial condition
$x(0) \in H$, the normalized system $\dot{x} = \sigma_{\mathrm{fxd}}(x) F(x)$ admits a unique
global forward solution on $[0, \infty)$. -/
theorem lemma_exst_uni_fxd {F : H → H} {V : H → ℝ} {k₁ k₂ k₃ L η₁ η₂ lam₁ lam₂ : ℝ}
    (hlyap : IsQuadraticLyapunov F V k₁ k₂ k₃) (hF0 : F 0 = 0)
    (hL : 0 < L) (hLip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hlam₁₁ : lam₁ < 1) (hlam₂ : 0 < lam₂) (x₀ : H) :
    (∃ x : ℝ → H, ODE.IsGlobalForwardODESol (normalizedField (fxdScaling F η₁ η₂ lam₁ lam₂) F)
      Set.univ x₀ x) ∧
    (∀ x₁ x₂ : ℝ → H,
      ODE.IsGlobalForwardODESol (normalizedField (fxdScaling F η₁ η₂ lam₁ lam₂) F) Set.univ x₀ x₁ →
      ODE.IsGlobalForwardODESol (normalizedField (fxdScaling F η₁ η₂ lam₁ lam₂) F) Set.univ x₀ x₂ →
      ∀ t ≥ (0 : ℝ), x₁ t = x₂ t) := by
  have hcont := continuous_normalizedField_fxd hlyap hF0 hL hLip hη₁ hη₂ hlam₁₁ hlam₂
  have hloc := locallyLipschitzOn_compl_zero_fxd (lam₁ := lam₁) (lam₂ := lam₂) hlyap hL hLip hη₁ hη₂
  rw [isQuadraticLyapunov_iff] at hlyap
  obtain ⟨hV_cd, hk₁, _, hk₃, hV0, hquad, hdec⟩ := hlyap
  refine existsUnique_globalForward_of_scaledLyapunov hcont hloc
    hV_cd hk₁ hV0 (fun x ↦ (hquad x).1) (fun z ↦ ?_) x₀
  rw [normalizedField_apply, map_smul, smul_eq_mul]
  have hsig_nn : 0 ≤ fxdScaling F η₁ η₂ lam₁ lam₂ z :=
    fxdScaling_nonneg F hη₁.le hη₂.le lam₁ lam₂ z
  have hdec_z : fderiv ℝ V z (F z) ≤ 0 :=
    (hdec z).trans (by nlinarith [sq_nonneg ‖z‖])
  exact mul_nonpos_of_nonneg_of_nonpos hsig_nn hdec_z

end ExistenceAndUniqueness

end Papers.arxiv_2409_11713
