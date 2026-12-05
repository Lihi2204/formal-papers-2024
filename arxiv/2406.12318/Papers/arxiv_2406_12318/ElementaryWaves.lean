module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka, M. Zafar, "Intrinsic phenomena of
   delta shock waves in a more realistic Chaplygin Aw-Rascle model", arXiv:2406.12318,
   https://arxiv.org/abs/2406.12318, DOI: https://doi.org/10.1080/00036811.2025.2537681.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12318.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-Similar Characteristic System, Elementary Waves, and Rankine–Hugoniot Relations

This module formalizes Section 2.1 and Section 2.2 of Priyanka and M. Zafar (`arXiv:2406.12318`),
covering the self-similar ODE system `\eqref{p6}` / `\eqref{p2.4}`, constant states, rarefaction
wave curves `\eqref{p9}`, contact discontinuities `\eqref{p8}` / `\eqref{p12}`, Rankine–Hugoniot
jump relations `\eqref{p10}`–`\eqref{p11}`, their complete algebraic classification, and the
strict Lax entropy inequalities for 1-shocks.

## Main declarations

* `Papers.arxiv_2406_12318.IsSelfSimilarSmoothSol`,
  `Papers.arxiv_2406_12318.isSelfSimilarSmoothSol_iff`,
  `Papers.arxiv_2406_12318.isSelfSimilarSmoothSol_const_of_deriv_eq_zero`,
  `Papers.arxiv_2406_12318.isSelfSimilarSmoothSol_eigenvalue_trichotomy`: self-similar smooth
  system `(dF - \zeta I) U_\zeta = O` (`\eqref{p6}`, `\eqref{p2.4}`) and its decomposition into
  constant states, rarefaction curves, and contact discontinuities.
* `Papers.arxiv_2406_12318.rarefactionVel`, `Papers.arxiv_2406_12318.rarefactionCharSpeed`,
  `Papers.arxiv_2406_12318.hasDerivAt_rarefactionCharSpeed`,
  `Papers.arxiv_2406_12318.deriv_rarefactionCharSpeed_neg`,
  `Papers.arxiv_2406_12318.strictAntiOn_rarefactionCharSpeed`,
  `Papers.arxiv_2406_12318.IsRarefactionWave`: rarefaction wave curve `\eqref{p9}`, strict
  negativity of $\frac{d\lambda_1}{d\varrho}$, and monotonicity of characteristic speed along $R$.
* `Papers.arxiv_2406_12318.IsContactDiscontinuity`: contact discontinuity `\eqref{p8}` /
  `\eqref{p12}` with speed $\sigma_2 = \upsilon_l = \upsilon_r$.
* `Papers.arxiv_2406_12318.SatisfiesAwRascleRH`,
  `Papers.arxiv_2406_12318.satisfiesAwRascleRH_classification`,
  `Papers.arxiv_2406_12318.shockSpeedOne`,
  `Papers.arxiv_2406_12318.shockSpeedOne_eq_right`,
  `Papers.arxiv_2406_12318.IsShockWave`,
  `Papers.arxiv_2406_12318.isShockWave_laxEntropy`: Rankine–Hugoniot relations `\eqref{p10}`,
  complete classification into $J$ and 1-waves, dual shock-speed identity `\eqref{p11}`, and
  strict Lax entropy inequalities $\lambda_1(\varrho_r, \upsilon_r) < \sigma_1 <
  \lambda_1(\varrho_l, \upsilon_l)$ and $\sigma_1 < \lambda_2(\varrho_r, \upsilon_r)$.

## Source correspondence

* `Aw_Rascle_Delta_Shock.tex` (`arXiv:2406.12318`):
  * `\eqref{p6}`, `\eqref{p2.4}`–`\eqref{p2.5}`: `IsSelfSimilarSmoothSol`,
    `isSelfSimilarSmoothSol_iff`, `isSelfSimilarSmoothSol_const_of_deriv_eq_zero`,
    `isSelfSimilarSmoothSol_eigenvalue_trichotomy`.
  * `\eqref{p9}`: `rarefactionVel`, `rarefactionCharSpeed`, `hasDerivAt_rarefactionCharSpeed`,
    `deriv_rarefactionCharSpeed_neg`, `strictAntiOn_rarefactionCharSpeed`, `IsRarefactionWave`.
  * `\eqref{p8}`, `\eqref{p12}`: `IsContactDiscontinuity`.
  * `\eqref{p10}`–`\eqref{p11}`: `SatisfiesAwRascleRH`, `satisfiesAwRascleRH_classification`,
    `shockSpeedOne`, `shockSpeedOne_eq_right`, `IsShockWave`, `isShockWave_laxEntropy`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_12318

open Filter Set Topology

private lemma hasDerivAt_congr_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (hf : ∀ y, f y = g y) (hd : f' = g') :
    HasDerivAt g g' x := by
  have hfun : f = g := funext hf
  exact hfun ▸ hd ▸ h

/-! ### 1. Self-Similar Smooth Solutions and Characteristic Decomposition -/

section SelfSimilarSmooth

/-- Smooth self-similar solution $(\varrho(\zeta), \upsilon(\zeta))$ on an interval $I$ solving
$(dF(\varrho, \upsilon) - \zeta I) U_\zeta = O$ (`\eqref{p6}`, `\eqref{p2.4}`). -/
def IsSelfSimilarSmoothSol (P : ModelParams) (ρ v ρ' v' : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ ζ ∈ I, 0 < ρ ζ ∧ P.a * ρ ζ < 1 ∧
    HasDerivAt ρ (ρ' ζ) ζ ∧ HasDerivAt v (v' ζ) ζ ∧
    (awRascleJacobian P (ρ ζ) (v ζ) - ζ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec
      ![ρ' ζ, v' ζ] = 0

theorem isSelfSimilarSmoothSol_def (P : ModelParams) (ρ v ρ' v' : ℝ → ℝ) (I : Set ℝ) :
    IsSelfSimilarSmoothSol P ρ v ρ' v' I =
      (∀ ζ ∈ I, 0 < ρ ζ ∧ P.a * ρ ζ < 1 ∧
        HasDerivAt ρ (ρ' ζ) ζ ∧ HasDerivAt v (v' ζ) ζ ∧
        (awRascleJacobian P (ρ ζ) (v ζ) - ζ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec
          ![ρ' ζ, v' ζ] = 0) := rfl

/-- Componentwise equivalence between `(dF - \zeta I) U_\zeta = O` (`\eqref{p2.4}`) and the scalar
self-similar system `\eqref{p6}`. -/
theorem isSelfSimilarSmoothSol_iff (P : ModelParams) (ρ v ρ' v' : ℝ → ℝ) (I : Set ℝ) :
    IsSelfSimilarSmoothSol P ρ v ρ' v' I ↔
      ∀ ζ ∈ I, 0 < ρ ζ ∧ P.a * ρ ζ < 1 ∧
        HasDerivAt ρ (ρ' ζ) ζ ∧ HasDerivAt v (v' ζ) ζ ∧
        (v ζ - ζ) * ρ' ζ + ρ ζ * v' ζ = 0 ∧
        (charSpeedOne P (ρ ζ) (v ζ) - ζ) * v' ζ = 0 := by
  refine forall₂_congr fun ζ _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero,
      sub_zero, awRascleJacobian_zero_zero, awRascleJacobian_zero_one,
      awRascleJacobian_one_zero, awRascleJacobian_one_one, zero_mul, zero_add,
      Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    exact ⟨h0, by simpa [charSpeedOne_def] using h1⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
        awRascleJacobian_def] using h0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
        awRascleJacobian_def, charSpeedOne_def] using h1

/-- Case (i) of Section 2.1: if $U_\zeta \equiv O$ on a convex interval $I$, then
$(\varrho, \upsilon)$ is constant on $I$. -/
theorem isSelfSimilarSmoothSol_const_of_deriv_eq_zero {P : ModelParams} {ρ v ρ' v' : ℝ → ℝ}
    {I : Set ℝ} (hconv : Convex ℝ I) (hsol : IsSelfSimilarSmoothSol P ρ v ρ' v' I)
    (hρ' : ∀ ζ ∈ I, ρ' ζ = 0) (hv' : ∀ ζ ∈ I, v' ζ = 0)
    {ζ₁ ζ₂ : ℝ} (hζ₁ : ζ₁ ∈ I) (hζ₂ : ζ₂ ∈ I) :
    ρ ζ₁ = ρ ζ₂ ∧ v ζ₁ = v ζ₂ := by
  have hρ_eq : ρ ζ₂ = ρ ζ₁ := by
    have hle := hconv.norm_image_sub_le_of_norm_deriv_le (C := 0)
      (fun ζ hζ ↦ (hsol ζ hζ).2.2.1.differentiableAt)
      (fun ζ hζ ↦ by rw [(hsol ζ hζ).2.2.1.deriv, hρ' ζ hζ, norm_zero]) hζ₁ hζ₂
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
    exact hle
  have hv_eq : v ζ₂ = v ζ₁ := by
    have hle := hconv.norm_image_sub_le_of_norm_deriv_le (C := 0)
      (fun ζ hζ ↦ (hsol ζ hζ).2.2.2.1.differentiableAt)
      (fun ζ hζ ↦ by rw [(hsol ζ hζ).2.2.2.1.deriv, hv' ζ hζ, norm_zero]) hζ₁ hζ₂
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
    exact hle
  exact ⟨hρ_eq.symm, hv_eq.symm⟩

/-- Case (ii) of Section 2.1: at any point $\zeta \in I$ with $U_\zeta \ne O$, either
$\zeta = \lambda_1(\varrho, \upsilon)$ with $\upsilon'(\zeta) = -p'(\varrho(\zeta))\varrho'(\zeta)$
(rarefaction wave) or $\zeta = \lambda_2(\varrho, \upsilon)$ with $\upsilon'(\zeta) = 0$
(contact discontinuity). -/
theorem isSelfSimilarSmoothSol_eigenvalue_trichotomy {P : ModelParams} {ρ v ρ' v' : ℝ → ℝ}
    {I : Set ℝ} (hsol : IsSelfSimilarSmoothSol P ρ v ρ' v' I)
    {ζ : ℝ} (hζ : ζ ∈ I) (hne : ρ' ζ ≠ 0 ∨ v' ζ ≠ 0) :
    (ζ = charSpeedOne P (ρ ζ) (v ζ) ∧ v' ζ = -chaplyginPressureDeriv P (ρ ζ) * ρ' ζ) ∨
      (ζ = charSpeedTwo (v ζ) ∧ v' ζ = 0) := by
  obtain ⟨hρ_pos, _, _, _, h0, h1⟩ := (isSelfSimilarSmoothSol_iff P ρ v ρ' v' I).mp hsol ζ hζ
  rcases mul_eq_zero.mp h1 with hlam1 | hv'0
  · have hζ1 : ζ = charSpeedOne P (ρ ζ) (v ζ) := (sub_eq_zero.mp hlam1).symm
    have hdiff : v ζ - ζ = ρ ζ * chaplyginPressureDeriv P (ρ ζ) := by
      have hsub : v ζ - charSpeedOne P (ρ ζ) (v ζ) = ρ ζ * chaplyginPressureDeriv P (ρ ζ) := by
        rw [charSpeedOne_def]
        ring
      exact (congrArg (v ζ - ·) hζ1).trans hsub
    rw [hdiff] at h0
    have heq : ρ ζ * (v' ζ + chaplyginPressureDeriv P (ρ ζ) * ρ' ζ) = 0 := by linarith
    rcases mul_eq_zero.mp heq with hρ0 | hsum
    · exact absurd hρ0 hρ_pos.ne'
    · exact Or.inl ⟨hζ1, by linarith⟩
  · have hρ'ne : ρ' ζ ≠ 0 := hne.resolve_right (not_not.mpr hv'0)
    rw [hv'0, mul_zero, add_zero] at h0
    rcases mul_eq_zero.mp h0 with hvζ | hρ'0
    · exact Or.inr ⟨(sub_eq_zero.mp hvζ).symm, hv'0⟩
    · exact absurd hρ'0 hρ'ne

end SelfSimilarSmooth

/-! ### 2. Rarefaction Wave Curve and Contact Discontinuity -/

section RarefactionAndContact

/-- Velocity along the 1-rarefaction / 1-shock curve through $(\varrho_l, \upsilon_l)$:
$\upsilon(\varrho) = \upsilon_l + p(\varrho_l) - p(\varrho)$ (`\eqref{p9}`). -/
def rarefactionVel (P : ModelParams) (ρₗ vₗ ρ : ℝ) : ℝ :=
  vₗ + chaplyginPressure P ρₗ - chaplyginPressure P ρ

theorem rarefactionVel_def (P : ModelParams) (ρₗ vₗ ρ : ℝ) :
    rarefactionVel P ρₗ vₗ ρ = vₗ + chaplyginPressure P ρₗ - chaplyginPressure P ρ := rfl

@[simp, grind =]
theorem rarefactionVel_self (P : ModelParams) (ρₗ vₗ : ℝ) :
    rarefactionVel P ρₗ vₗ ρₗ = vₗ := by
  simp [rarefactionVel_def]

/-- First characteristic speed evaluated along the 1-wave curve through $(\varrho_l, \upsilon_l)$:
$\tilde{\lambda}_1(\varrho) = \lambda_1(\varrho, \upsilon(\varrho)) = \upsilon(\varrho) -
\varrho p'(\varrho)$ (`\eqref{p9}`). -/
def rarefactionCharSpeed (P : ModelParams) (ρₗ vₗ ρ : ℝ) : ℝ :=
  charSpeedOne P ρ (rarefactionVel P ρₗ vₗ ρ)

theorem rarefactionCharSpeed_def (P : ModelParams) (ρₗ vₗ ρ : ℝ) :
    rarefactionCharSpeed P ρₗ vₗ ρ =
      rarefactionVel P ρₗ vₗ ρ - ρ * chaplyginPressureDeriv P ρ := rfl

/-- Exact derivative of $\lambda_1$ along the rarefaction wave curve $R$ (`\eqref{p9}`):
$\frac{d\lambda_1}{d\varrho} = -\frac{(\Gamma^2 + \Gamma)A\varrho^{\Gamma - 1}}
{(1 - a\varrho)^{\Gamma + 2}} + \frac{(\kappa^2 - \kappa)B}{\varrho^{\kappa + 1}}$. -/
theorem hasDerivAt_rarefactionCharSpeed (P : ModelParams) (ρₗ vₗ : ℝ) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : P.a * ρ < 1) :
    HasDerivAt (rarefactionCharSpeed P ρₗ vₗ)
      (-((P.Γ ^ 2 + P.Γ) * P.A * ρ ^ (P.Γ - 1) / (1 - P.a * ρ) ^ (P.Γ + 2)) +
        (P.κ ^ 2 - P.κ) * P.B / ρ ^ (P.κ + 1)) ρ := by
  have hv : HasDerivAt (rarefactionVel P ρₗ vₗ) (-chaplyginPressureDeriv P ρ) ρ :=
    hasDerivAt_congr_eq
      ((hasDerivAt_const ρ (vₗ + chaplyginPressure P ρₗ)).sub
        (hasDerivAt_chaplyginPressure P hρ_pos hρ_lt))
      (fun _ ↦ rfl) (by ring)
  have hprod : HasDerivAt (fun x : ℝ ↦ x * chaplyginPressureDeriv P x)
      (1 * chaplyginPressureDeriv P ρ + ρ * chaplyginPressureSecondDeriv P ρ) ρ :=
    (hasDerivAt_id ρ).mul (hasDerivAt_chaplyginPressureDeriv P hρ_pos hρ_lt)
  refine hasDerivAt_congr_eq (hv.sub hprod) (fun _ ↦ rfl) ?_
  rw [← directional_deriv_charSpeedOne_eq P hρ_pos hρ_lt]
  ring

/-- Strict negativity $\frac{d\lambda_1}{d\varrho} < 0$ along the rarefaction curve
(`\eqref{p9}`). -/
theorem deriv_rarefactionCharSpeed_neg (P : ModelParams) (ρₗ vₗ : ℝ) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : P.a * ρ < 1) :
    deriv (rarefactionCharSpeed P ρₗ vₗ) ρ < 0 := by
  rw [(hasDerivAt_rarefactionCharSpeed P ρₗ vₗ hρ_pos hρ_lt).deriv,
    ← directional_deriv_charSpeedOne_eq P hρ_pos hρ_lt]
  exact genuine_nonlinearity_one P hρ_pos hρ_lt

/-- Strict monotonicity (decreasing in $\varrho$) of $\lambda_1$ along the rarefaction curve on
$(0, 1/a)$. -/
theorem strictAntiOn_rarefactionCharSpeed (P : ModelParams) (ρₗ vₗ : ℝ) :
    StrictAntiOn (rarefactionCharSpeed P ρₗ vₗ) (Ioo 0 (1 / P.a)) :=
  strictAntiOn_of_deriv_neg (convex_Ioo 0 (1 / P.a))
    (fun ρ hρ ↦ (hasDerivAt_rarefactionCharSpeed P ρₗ vₗ
      hρ.1 ((P.lt_inv_a_iff).mp hρ.2)).continuousAt.continuousWithinAt)
    fun ρ hρ ↦ by
      rw [interior_Ioo] at hρ
      exact deriv_rarefactionCharSpeed_neg P ρₗ vₗ hρ.1 ((P.lt_inv_a_iff).mp hρ.2)

/-- Predicate stating that right state $(\varrho_r, \upsilon_r)$ is connected to left state
$(\varrho_l, \upsilon_l)$ by a 1-rarefaction wave $R$ (`\eqref{p9}`). -/
def IsRarefactionWave (P : ModelParams) (ρₗ vₗ ρᵣ vᵣ : ℝ) : Prop :=
  0 < ρᵣ ∧ ρᵣ ≤ ρₗ ∧ P.a * ρₗ < 1 ∧ vᵣ = rarefactionVel P ρₗ vₗ ρᵣ

theorem isRarefactionWave_def (P : ModelParams) (ρₗ vₗ ρᵣ vᵣ : ℝ) :
    IsRarefactionWave P ρₗ vₗ ρᵣ vᵣ =
      (0 < ρᵣ ∧ ρᵣ ≤ ρₗ ∧ P.a * ρₗ < 1 ∧ vᵣ = rarefactionVel P ρₗ vₗ ρᵣ) := rfl

/-- Along a 1-rarefaction wave $R$, velocities satisfy $\upsilon_l \le \upsilon_r$ and
characteristic speeds satisfy $\lambda_1(\varrho_l, \upsilon_l) \le
\lambda_1(\varrho_r, \upsilon_r)$ (`\eqref{p9}`). -/
theorem isRarefactionWave_vel_and_speed_le {P : ModelParams} {ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hR : IsRarefactionWave P ρₗ vₗ ρᵣ vᵣ) :
    vₗ ≤ vᵣ ∧ charSpeedOne P ρₗ vₗ ≤ charSpeedOne P ρᵣ vᵣ := by
  obtain ⟨hρᵣ_pos, hρ_le, hρₗ_lt, hvᵣ⟩ := hR
  have hρₗ_pos : 0 < ρₗ := lt_of_lt_of_le hρᵣ_pos hρ_le
  have hρᵣ_lt : P.a * ρᵣ < 1 := by nlinarith [P.ha]
  have hp_le : chaplyginPressure P ρᵣ ≤ chaplyginPressure P ρₗ :=
    (strictMonoOn_chaplyginPressure P).monotoneOn
      ⟨hρᵣ_pos, (P.lt_inv_a_iff).mpr hρᵣ_lt⟩ ⟨hρₗ_pos, (P.lt_inv_a_iff).mpr hρₗ_lt⟩ hρ_le
  have hvel : vₗ ≤ vᵣ := by
    rw [hvᵣ, rarefactionVel_def]
    linarith
  have hspeed : charSpeedOne P ρₗ vₗ ≤ charSpeedOne P ρᵣ vᵣ := by
    have h1 : charSpeedOne P ρₗ vₗ = rarefactionCharSpeed P ρₗ vₗ ρₗ := by
      simp [rarefactionCharSpeed]
    have h2 : charSpeedOne P ρᵣ vᵣ = rarefactionCharSpeed P ρₗ vₗ ρᵣ := by
      rw [hvᵣ, rarefactionCharSpeed]
    rw [h1, h2]
    exact (strictAntiOn_rarefactionCharSpeed P ρₗ vₗ).antitoneOn
      ⟨hρᵣ_pos, (P.lt_inv_a_iff).mpr hρᵣ_lt⟩ ⟨hρₗ_pos, (P.lt_inv_a_iff).mpr hρₗ_lt⟩ hρ_le
  exact ⟨hvel, hspeed⟩

/-- Predicate stating that $(\varrho_l, \upsilon_l)$ and $(\varrho_r, \upsilon_r)$ are connected
by a contact discontinuity $J$ of speed $\sigma$ (`\eqref{p8}`, `\eqref{p12}`). -/
def IsContactDiscontinuity (P : ModelParams) (ρₗ vₗ ρᵣ vᵣ σ : ℝ) : Prop :=
  0 < ρₗ ∧ P.a * ρₗ < 1 ∧ 0 < ρᵣ ∧ P.a * ρᵣ < 1 ∧ vₗ = vᵣ ∧ σ = vₗ

theorem isContactDiscontinuity_def (P : ModelParams) (ρₗ vₗ ρᵣ vᵣ σ : ℝ) :
    IsContactDiscontinuity P ρₗ vₗ ρᵣ vᵣ σ =
      (0 < ρₗ ∧ P.a * ρₗ < 1 ∧ 0 < ρᵣ ∧ P.a * ρᵣ < 1 ∧ vₗ = vᵣ ∧ σ = vₗ) := rfl

end RarefactionAndContact

/-! ### 3. Rankine–Hugoniot Jump Relations, Classification, and Lax Entropy Condition -/

section RankineHugoniotAndShock

/-- Rankine–Hugoniot jump relations `\eqref{p10}` across a discontinuity of speed $\sigma$
connecting left state $(\varrho_l, \upsilon_l)$ to right state $(\varrho_r, \upsilon_r)$. -/
def SatisfiesAwRascleRH (P : ModelParams) (ρₗ vₗ ρᵣ vᵣ σ : ℝ) : Prop :=
  -σ * (ρₗ - ρᵣ) + (ρₗ * vₗ - ρᵣ * vᵣ) = 0 ∧
  -σ * (ρₗ * (vₗ + chaplyginPressure P ρₗ) - ρᵣ * (vᵣ + chaplyginPressure P ρᵣ)) +
    (ρₗ * vₗ * (vₗ + chaplyginPressure P ρₗ) - ρᵣ * vᵣ * (vᵣ + chaplyginPressure P ρᵣ)) = 0

theorem satisfiesAwRascleRH_def (P : ModelParams) (ρₗ vₗ ρᵣ vᵣ σ : ℝ) :
    SatisfiesAwRascleRH P ρₗ vₗ ρᵣ vᵣ σ =
      (-σ * (ρₗ - ρᵣ) + (ρₗ * vₗ - ρᵣ * vᵣ) = 0 ∧
        -σ * (ρₗ * (vₗ + chaplyginPressure P ρₗ) - ρᵣ * (vᵣ + chaplyginPressure P ρᵣ)) +
          (ρₗ * vₗ * (vₗ + chaplyginPressure P ρₗ) -
            ρᵣ * vᵣ * (vᵣ + chaplyginPressure P ρᵣ)) = 0) := rfl

/-- First-family jump speed $\sigma_1 = \upsilon_l -
\frac{\varrho_r(p_r - p_l)}{\varrho_r - \varrho_l}$ from `\eqref{p11}`. -/
def shockSpeedOne (P : ModelParams) (ρₗ vₗ ρᵣ : ℝ) : ℝ :=
  vₗ - ρᵣ * (chaplyginPressure P ρᵣ - chaplyginPressure P ρₗ) / (ρᵣ - ρₗ)

theorem shockSpeedOne_def (P : ModelParams) (ρₗ vₗ ρᵣ : ℝ) :
    shockSpeedOne P ρₗ vₗ ρᵣ =
      vₗ - ρᵣ * (chaplyginPressure P ρᵣ - chaplyginPressure P ρₗ) / (ρᵣ - ρₗ) := rfl

/-- Equivalent right-state expression $\sigma_1 = \upsilon_r -
\frac{\varrho_l(p_r - p_l)}{\varrho_r - \varrho_l}$ from `\eqref{p11}` when
$\upsilon_r + p_r = \upsilon_l + p_l$. -/
theorem shockSpeedOne_eq_right (P : ModelParams) {ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hne : ρᵣ ≠ ρₗ)
    (hcurve : vᵣ + chaplyginPressure P ρᵣ = vₗ + chaplyginPressure P ρₗ) :
    shockSpeedOne P ρₗ vₗ ρᵣ =
      vᵣ - ρₗ * (chaplyginPressure P ρᵣ - chaplyginPressure P ρₗ) / (ρᵣ - ρₗ) := by
  have hsub : ρᵣ - ρₗ ≠ 0 := sub_ne_zero.mpr hne
  rw [shockSpeedOne_def]
  have hmul : (ρᵣ - ρₗ) * (vₗ - ρᵣ * (chaplyginPressure P ρᵣ - chaplyginPressure P ρₗ) /
      (ρᵣ - ρₗ)) =
      (ρᵣ - ρₗ) * (vᵣ - ρₗ * (chaplyginPressure P ρᵣ - chaplyginPressure P ρₗ) /
        (ρᵣ - ρₗ)) := by
    simp only [mul_sub, mul_div_cancel₀ _ hsub]
    linear_combination -(ρᵣ - ρₗ) * hcurve
  exact mul_left_cancel₀ hsub hmul

/-- Complete algebraic classification of Rankine–Hugoniot jump solutions `\eqref{p10}`:
any discontinuity between two distinct states $(\varrho_l, \upsilon_l) \ne (\varrho_r, \upsilon_r)$
with $\varrho_l, \varrho_r > 0$ is either a contact discontinuity ($\upsilon_l = \upsilon_r$,
$\sigma = \upsilon_l$) or a 1-wave jump ($\varrho_l \ne \varrho_r$,
$\upsilon_r + p_r = \upsilon_l + p_l$, $\sigma = \sigma_1$). -/
theorem satisfiesAwRascleRH_classification (P : ModelParams) {ρₗ vₗ ρᵣ vᵣ σ : ℝ}
    (hρₗ : 0 < ρₗ) (hρᵣ : 0 < ρᵣ) (hne_state : ρₗ ≠ ρᵣ ∨ vₗ ≠ vᵣ) :
    SatisfiesAwRascleRH P ρₗ vₗ ρᵣ vᵣ σ ↔
      (vₗ = vᵣ ∧ σ = vₗ) ∨
      (ρₗ ≠ ρᵣ ∧ vᵣ + chaplyginPressure P ρᵣ = vₗ + chaplyginPressure P ρₗ ∧
        σ = shockSpeedOne P ρₗ vₗ ρᵣ) := by
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hv : vₗ = vᵣ
    · subst hv
      have hρne : ρₗ ≠ ρᵣ := hne_state.resolve_right (not_not.mpr rfl)
      have hσ : (ρₗ - ρᵣ) * (σ - vₗ) = 0 := by linarith
      have hσv : σ = vₗ :=
        sub_eq_zero.mp ((mul_eq_zero.mp hσ).resolve_left (sub_ne_zero.mpr hρne))
      exact Or.inl ⟨rfl, hσv⟩
    · have hρne : ρₗ ≠ ρᵣ := by
        rintro rfl
        have h1' : ρₗ * (vₗ - vᵣ) = 0 := by linarith
        rcases mul_eq_zero.mp h1' with h0 | hv0
        · exact hρₗ.ne' h0
        · exact hv (sub_eq_zero.mp hv0)
      have hsub : ρᵣ - ρₗ ≠ 0 := sub_ne_zero.mpr hρne.symm
      set pₗ := chaplyginPressure P ρₗ
      set pᵣ := chaplyginPressure P ρᵣ
      have hσ_eq : σ = (ρᵣ * vᵣ - ρₗ * vₗ) / (ρᵣ - ρₗ) := by
        rw [eq_div_iff hsub]
        linarith
      have hprod : (vₗ - vᵣ) * (vᵣ + pᵣ - (vₗ + pₗ)) = 0 := by
        have h2' : (ρᵣ - ρₗ) * (-σ * (ρₗ * (vₗ + pₗ) - ρᵣ * (vᵣ + pᵣ)) +
            (ρₗ * vₗ * (vₗ + pₗ) - ρᵣ * vᵣ * (vᵣ + pᵣ))) = 0 := by rw [h2, mul_zero]
        rw [hσ_eq] at h2'
        field_simp [hsub] at h2'
        have hfac : ρₗ * ρᵣ * ((vₗ - vᵣ) * (vᵣ + pᵣ - (vₗ + pₗ))) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h0 | hres
        · exact absurd h0 (mul_pos hρₗ hρᵣ).ne'
        · exact hres
      have hcurve : vᵣ + pᵣ = vₗ + pₗ :=
        sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hv))
      have hσ1 : σ = shockSpeedOne P ρₗ vₗ ρᵣ := by
        rw [hσ_eq, shockSpeedOne_def]
        have hmul : (ρᵣ - ρₗ) * ((ρᵣ * vᵣ - ρₗ * vₗ) / (ρᵣ - ρₗ)) =
            (ρᵣ - ρₗ) * (vₗ - ρᵣ * (pᵣ - pₗ) / (ρᵣ - ρₗ)) := by
          simp only [mul_sub, mul_div_cancel₀ _ hsub]
          linear_combination ρᵣ * hcurve
        exact mul_left_cancel₀ hsub hmul
      exact Or.inr ⟨hρne, hcurve, hσ1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hρne, hcurve, rfl⟩)
    · exact ⟨by ring, by ring⟩
    · have hsub : ρᵣ - ρₗ ≠ 0 := sub_ne_zero.mpr hρne.symm
      set pₗ := chaplyginPressure P ρₗ
      set pᵣ := chaplyginPressure P ρᵣ
      have hdiv : (ρᵣ - ρₗ) * (vₗ - ρᵣ * (pᵣ - pₗ) / (ρᵣ - ρₗ)) =
          (ρᵣ - ρₗ) * vₗ - ρᵣ * (pᵣ - pₗ) := by
        rw [mul_sub, mul_div_cancel₀ _ hsub]
      rw [satisfiesAwRascleRH_def, shockSpeedOne_def]
      refine ⟨?_, ?_⟩
      · have hmul : (ρᵣ - ρₗ) * (-(vₗ - ρᵣ * (pᵣ - pₗ) / (ρᵣ - ρₗ)) * (ρₗ - ρᵣ) +
            (ρₗ * vₗ - ρᵣ * vᵣ)) = (ρᵣ - ρₗ) * 0 := by
          calc
            (ρᵣ - ρₗ) * (-(vₗ - ρᵣ * (pᵣ - pₗ) / (ρᵣ - ρₗ)) * (ρₗ - ρᵣ) +
                (ρₗ * vₗ - ρᵣ * vᵣ))
                = -(((ρᵣ - ρₗ) * (vₗ - ρᵣ * (pᵣ - pₗ) / (ρᵣ - ρₗ))) * (ρₗ - ρᵣ)) +
                  (ρᵣ - ρₗ) * (ρₗ * vₗ - ρᵣ * vᵣ) := by ring
            _ = -(((ρᵣ - ρₗ) * vₗ - ρᵣ * (pᵣ - pₗ)) * (ρₗ - ρᵣ)) +
                  (ρᵣ - ρₗ) * (ρₗ * vₗ - ρᵣ * vᵣ) := by rw [hdiv]
            _ = -ρᵣ * (ρᵣ - ρₗ) * (vᵣ + pᵣ - (vₗ + pₗ)) := by ring
            _ = (ρᵣ - ρₗ) * 0 := by rw [sub_eq_zero.mpr hcurve]; ring
        exact mul_left_cancel₀ hsub hmul
      · have hmul : (ρᵣ - ρₗ) * (-(vₗ - ρᵣ * (pᵣ - pₗ) / (ρᵣ - ρₗ)) *
            (ρₗ * (vₗ + pₗ) - ρᵣ * (vᵣ + pᵣ)) +
            (ρₗ * vₗ * (vₗ + pₗ) - ρᵣ * vᵣ * (vᵣ + pᵣ))) = (ρᵣ - ρₗ) * 0 := by
          calc
            (ρᵣ - ρₗ) * (-(vₗ - ρᵣ * (pᵣ - pₗ) / (ρᵣ - ρₗ)) *
                (ρₗ * (vₗ + pₗ) - ρᵣ * (vᵣ + pᵣ)) +
                (ρₗ * vₗ * (vₗ + pₗ) - ρᵣ * vᵣ * (vᵣ + pᵣ)))
                = -(((ρᵣ - ρₗ) * (vₗ - ρᵣ * (pᵣ - pₗ) / (ρᵣ - ρₗ))) *
                    (ρₗ * (vₗ + pₗ) - ρᵣ * (vᵣ + pᵣ))) +
                  (ρᵣ - ρₗ) * (ρₗ * vₗ * (vₗ + pₗ) - ρᵣ * vᵣ * (vᵣ + pᵣ)) := by ring
            _ = -(((ρᵣ - ρₗ) * vₗ - ρᵣ * (pᵣ - pₗ)) *
                    (ρₗ * (vₗ + pₗ) - ρᵣ * (vᵣ + pᵣ))) +
                  (ρᵣ - ρₗ) * (ρₗ * vₗ * (vₗ + pₗ) - ρᵣ * vᵣ * (vᵣ + pᵣ)) := by rw [hdiv]
            _ = (ρᵣ - ρₗ) * 0 := by
                  have hvₗ_eq : vₗ = vᵣ + pᵣ - pₗ := by linarith
                  rw [hvₗ_eq]
                  ring
        exact mul_left_cancel₀ hsub hmul

/-- Predicate stating that right state $(\varrho_r, \upsilon_r)$ is connected to left state
$(\varrho_l, \upsilon_l)$ by a compressive 1-shock wave $S$ of speed $\sigma$ (`\eqref{p11}`). -/
def IsShockWave (P : ModelParams) (ρₗ vₗ ρᵣ vᵣ σ : ℝ) : Prop :=
  0 < ρₗ ∧ ρₗ < ρᵣ ∧ P.a * ρᵣ < 1 ∧
    vᵣ + chaplyginPressure P ρᵣ = vₗ + chaplyginPressure P ρₗ ∧
    σ = shockSpeedOne P ρₗ vₗ ρᵣ

theorem isShockWave_def (P : ModelParams) (ρₗ vₗ ρᵣ vᵣ σ : ℝ) :
    IsShockWave P ρₗ vₗ ρᵣ vᵣ σ =
      (0 < ρₗ ∧ ρₗ < ρᵣ ∧ P.a * ρᵣ < 1 ∧
        vᵣ + chaplyginPressure P ρᵣ = vₗ + chaplyginPressure P ρₗ ∧
        σ = shockSpeedOne P ρₗ vₗ ρᵣ) := rfl

/-- Any 1-shock satisfies the Rankine–Hugoniot jump relations `\eqref{p10}`. -/
theorem isShockWave_satisfiesRH {P : ModelParams} {ρₗ vₗ ρᵣ vᵣ σ : ℝ}
    (hS : IsShockWave P ρₗ vₗ ρᵣ vᵣ σ) :
    SatisfiesAwRascleRH P ρₗ vₗ ρᵣ vᵣ σ := by
  obtain ⟨hρₗ, hlt, _, hcurve, hσ⟩ := hS
  exact (satisfiesAwRascleRH_classification P hρₗ (hρₗ.trans hlt) (Or.inl hlt.ne)).2
    (Or.inr ⟨hlt.ne, hcurve, hσ⟩)

/-- **Lax entropy inequalities for 1-shocks (`\eqref{p11}`)**: across any compressive 1-shock
($\varrho_l < \varrho_r$), the shock speed $\sigma_1$ satisfies
$\lambda_1(\varrho_r, \upsilon_r) < \sigma_1 < \lambda_1(\varrho_l, \upsilon_l)$ and
$\sigma_1 < \lambda_2(\varrho_r, \upsilon_r)$. -/
theorem isShockWave_laxEntropy {P : ModelParams} {ρₗ vₗ ρᵣ vᵣ σ : ℝ}
    (hS : IsShockWave P ρₗ vₗ ρᵣ vᵣ σ) :
    charSpeedOne P ρᵣ vᵣ < σ ∧ σ < charSpeedOne P ρₗ vₗ ∧ σ < charSpeedTwo vᵣ := by
  obtain ⟨hρₗ_pos, hlt, hρᵣ_lt, hcurve, rfl⟩ := hS
  have hρᵣ_pos : 0 < ρᵣ := hρₗ_pos.trans hlt
  have hρₗ_lt : P.a * ρₗ < 1 := by nlinarith [P.ha]
  have hsub_pos : 0 < ρᵣ - ρₗ := sub_pos.mpr hlt
  have hsub_ne : ρᵣ - ρₗ ≠ 0 := hsub_pos.ne'
  -- 1. Left Lax inequality: σ₁ < λ₁(ρₗ, vₗ)
  let hL : ℝ → ℝ := fun ρ ↦
    ρₗ * chaplyginPressureDeriv P ρₗ * (ρ - ρₗ) -
      ρ * (chaplyginPressure P ρ - chaplyginPressure P ρₗ)
  have hhL_deriv : ∀ ρ ∈ Ioo ρₗ ρᵣ,
      HasDerivAt hL (rarefactionCharSpeed P ρₗ vₗ ρ - rarefactionCharSpeed P ρₗ vₗ ρₗ) ρ := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := hρₗ_pos.trans hρ.1
    have hρ_lt : P.a * ρ < 1 := by nlinarith [P.ha, hρ.2]
    have hd1 : HasDerivAt (fun x : ℝ ↦ ρₗ * chaplyginPressureDeriv P ρₗ * (x - ρₗ))
        (ρₗ * chaplyginPressureDeriv P ρₗ) ρ :=
      hasDerivAt_congr_eq
        (((hasDerivAt_id ρ).sub (hasDerivAt_const ρ ρₗ)).const_mul
          (ρₗ * chaplyginPressureDeriv P ρₗ))
        (fun _ ↦ rfl) (by ring)
    have hdiff_p : HasDerivAt (fun x : ℝ ↦ chaplyginPressure P x - chaplyginPressure P ρₗ)
        (chaplyginPressureDeriv P ρ) ρ :=
      hasDerivAt_congr_eq
        ((hasDerivAt_chaplyginPressure P hρ_pos hρ_lt).sub
          (hasDerivAt_const ρ (chaplyginPressure P ρₗ)))
        (fun _ ↦ rfl) (by ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ x * (chaplyginPressure P x - chaplyginPressure P ρₗ))
        (1 * (chaplyginPressure P ρ - chaplyginPressure P ρₗ) +
          ρ * chaplyginPressureDeriv P ρ) ρ :=
      (hasDerivAt_id ρ).mul hdiff_p
    refine hasDerivAt_congr_eq (hd1.sub hd2) (fun _ ↦ rfl) ?_
    simp only [rarefactionCharSpeed, rarefactionVel, charSpeedOne_def]
    ring
  have hhL_cont : ContinuousOn hL (Icc ρₗ ρᵣ) := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := hρₗ_pos.trans_le hρ.1
    have hρ_lt : P.a * ρ < 1 := by nlinarith [P.ha, hρ.2]
    have hp_cont : ContinuousAt (chaplyginPressure P) ρ :=
      (hasDerivAt_chaplyginPressure P hρ_pos hρ_lt).continuousAt
    exact ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).sub
      (continuousAt_id.mul (hp_cont.sub continuousAt_const))).continuousWithinAt
  have hhL_anti : StrictAntiOn hL (Icc ρₗ ρᵣ) :=
    strictAntiOn_of_deriv_neg (convex_Icc ρₗ ρᵣ) hhL_cont fun ρ hρ ↦ by
      rw [interior_Icc] at hρ
      have hρ_pos : 0 < ρ := hρₗ_pos.trans hρ.1
      have hρ_lt : P.a * ρ < 1 := by nlinarith [P.ha, hρ.2]
      rw [(hhL_deriv ρ hρ).deriv, sub_neg]
      exact strictAntiOn_rarefactionCharSpeed P ρₗ vₗ
        ⟨hρₗ_pos, (P.lt_inv_a_iff).mpr hρₗ_lt⟩ ⟨hρ_pos, (P.lt_inv_a_iff).mpr hρ_lt⟩ hρ.1
  have hhL_lt : hL ρᵣ < 0 := by
    have h0 : hL ρₗ = 0 := by simp [hL]
    rw [← h0]
    exact hhL_anti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  have h_left_lax : shockSpeedOne P ρₗ vₗ ρᵣ < charSpeedOne P ρₗ vₗ := by
    rw [shockSpeedOne_def, charSpeedOne_def]
    have hdiv : hL ρᵣ / (ρᵣ - ρₗ) < 0 := div_neg_of_neg_of_pos hhL_lt hsub_pos
    have heq : vₗ - ρᵣ * (chaplyginPressure P ρᵣ - chaplyginPressure P ρₗ) / (ρᵣ - ρₗ) -
        (vₗ - ρₗ * chaplyginPressureDeriv P ρₗ) = hL ρᵣ / (ρᵣ - ρₗ) := by
      dsimp only [hL]
      field_simp [hsub_ne]
      ring
    linarith
  -- 2. Right Lax inequality: λ₁(ρᵣ, vᵣ) < σ₁
  let hR : ℝ → ℝ := fun ρ ↦
    ρ * (chaplyginPressure P ρᵣ - chaplyginPressure P ρ) -
      ρᵣ * chaplyginPressureDeriv P ρᵣ * (ρᵣ - ρ)
  have hhR_deriv : ∀ ρ ∈ Ioo ρₗ ρᵣ,
      HasDerivAt hR (rarefactionCharSpeed P ρₗ vₗ ρ - rarefactionCharSpeed P ρₗ vₗ ρᵣ) ρ := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := hρₗ_pos.trans hρ.1
    have hρ_lt : P.a * ρ < 1 := by nlinarith [P.ha, hρ.2]
    have hdiff_p : HasDerivAt (fun x : ℝ ↦ chaplyginPressure P ρᵣ - chaplyginPressure P x)
        (-chaplyginPressureDeriv P ρ) ρ :=
      hasDerivAt_congr_eq
        ((hasDerivAt_const ρ (chaplyginPressure P ρᵣ)).sub
          (hasDerivAt_chaplyginPressure P hρ_pos hρ_lt))
        (fun _ ↦ rfl) (by ring)
    have hd1 : HasDerivAt (fun x : ℝ ↦ x * (chaplyginPressure P ρᵣ - chaplyginPressure P x))
        (1 * (chaplyginPressure P ρᵣ - chaplyginPressure P ρ) +
          ρ * (-chaplyginPressureDeriv P ρ)) ρ :=
      (hasDerivAt_id ρ).mul hdiff_p
    have hd2 : HasDerivAt (fun x : ℝ ↦ ρᵣ * chaplyginPressureDeriv P ρᵣ * (ρᵣ - x))
        (-(ρᵣ * chaplyginPressureDeriv P ρᵣ)) ρ :=
      hasDerivAt_congr_eq
        (((hasDerivAt_const ρ ρᵣ).sub (hasDerivAt_id ρ)).const_mul
          (ρᵣ * chaplyginPressureDeriv P ρᵣ))
        (fun _ ↦ rfl) (by ring)
    refine hasDerivAt_congr_eq (hd1.sub hd2) (fun _ ↦ rfl) ?_
    simp only [rarefactionCharSpeed, rarefactionVel, charSpeedOne_def]
    ring
  have hhR_cont : ContinuousOn hR (Icc ρₗ ρᵣ) := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := hρₗ_pos.trans_le hρ.1
    have hρ_lt : P.a * ρ < 1 := by nlinarith [P.ha, hρ.2]
    have hp_cont : ContinuousAt (chaplyginPressure P) ρ :=
      (hasDerivAt_chaplyginPressure P hρ_pos hρ_lt).continuousAt
    exact ((continuousAt_id.mul (continuousAt_const.sub hp_cont)).sub
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))).continuousWithinAt
  have hhR_mono : StrictMonoOn hR (Icc ρₗ ρᵣ) :=
    strictMonoOn_of_deriv_pos (convex_Icc ρₗ ρᵣ) hhR_cont fun ρ hρ ↦ by
      rw [interior_Icc] at hρ
      have hρ_pos : 0 < ρ := hρₗ_pos.trans hρ.1
      have hρ_lt : P.a * ρ < 1 := by nlinarith [P.ha, hρ.2]
      rw [(hhR_deriv ρ hρ).deriv, sub_pos]
      exact strictAntiOn_rarefactionCharSpeed P ρₗ vₗ
        ⟨hρ_pos, (P.lt_inv_a_iff).mpr hρ_lt⟩ ⟨hρᵣ_pos, (P.lt_inv_a_iff).mpr hρᵣ_lt⟩ hρ.2
  have hhR_lt : hR ρₗ < 0 := by
    have h0 : hR ρᵣ = 0 := by simp [hR]
    rw [← h0]
    exact hhR_mono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  have h_right_lax : charSpeedOne P ρᵣ vᵣ < shockSpeedOne P ρₗ vₗ ρᵣ := by
    rw [shockSpeedOne_eq_right P hlt.ne' hcurve, charSpeedOne_def]
    have hdiv : hR ρₗ / (ρᵣ - ρₗ) < 0 := div_neg_of_neg_of_pos hhR_lt hsub_pos
    have heq : (vᵣ - ρᵣ * chaplyginPressureDeriv P ρᵣ) -
        (vᵣ - ρₗ * (chaplyginPressure P ρᵣ - chaplyginPressure P ρₗ) / (ρᵣ - ρₗ)) =
          hR ρₗ / (ρᵣ - ρₗ) := by
      dsimp only [hR]
      field_simp [hsub_ne]
      ring
    linarith
  -- 3. Separation from second characteristic speed: σ₁ < λ₂(ρᵣ, vᵣ)
  have h_two_lax : shockSpeedOne P ρₗ vₗ ρᵣ < charSpeedTwo vᵣ := by
    rw [shockSpeedOne_eq_right P hlt.ne' hcurve, charSpeedTwo_def]
    have hp_lt : chaplyginPressure P ρₗ < chaplyginPressure P ρᵣ :=
      strictMonoOn_chaplyginPressure P
        ⟨hρₗ_pos, (P.lt_inv_a_iff).mpr hρₗ_lt⟩ ⟨hρᵣ_pos, (P.lt_inv_a_iff).mpr hρᵣ_lt⟩ hlt
    have hpos : 0 < ρₗ * (chaplyginPressure P ρᵣ - chaplyginPressure P ρₗ) / (ρᵣ - ρₗ) :=
      div_pos (mul_pos hρₗ_pos (sub_pos.mpr hp_lt)) hsub_pos
    linarith
  exact ⟨h_right_lax, h_left_lax, h_two_lax⟩

end RankineHugoniotAndShock

end Papers.arxiv_2406_12318
