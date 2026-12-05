module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Schild, Mario Räth, Klaus Hallatschek,
   Katharina Kormann, "Convergence of Splitting Methods on Rotating Grids for the Magnetized
   Vlasov Equation", arXiv:2406.09941, https://arxiv.org/abs/2406.09941, DOI:
   https://doi.org/10.1137/24m1659327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SemiLagrangian.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fourth-Order Yoshida Splitting and Equidistant 1-D Interpolators (`arXiv:2406.09941`)

Formalizes the fourth-order Yoshida/Kraus triple-jump composition (`yoshidaGamma1`,
`yoshidaGamma2`, `yoshidaS4Auto`, `yoshidaS4Nonauto`), the logarithmic empirical convergence-order
estimator `empiricalConvRate`, and the one-dimensional equidistant Lagrange and periodic
`Real.sinc` trigonometric interpolation formulas of Appendix A bridged to
`PaperLib.NumericalAnalysis.SemiLagrangian.Trigonometric`.

## Main declarations

- `yoshidaDenom`, `yoshidaGamma1`, `yoshidaGamma2`, `yoshidaGamma_sum_eq_one`,
  `yoshidaGamma_cube_sum_eq_zero`, `yoshidaS4Auto`, `yoshidaS4Nonauto`,
  `yoshidaS4_error_cancellation`, `norm_yoshidaS4Auto_sub_flow_le`.
- `empiricalConvRate`, `empiricalConvRate_rpow`, `empiricalConvRate_pow`,
  `paper_stepSizes_log_diff`.
- `centeredLagrangeStencil_odd_eq`, `centeredLagrangeStencil_even_neg_eq`,
  `centeredLagrangeStencil_even_pos_eq`, `stencilLagrangeInterp_poly_exact`,
  `paperAppendixTrigInterp`, `paperAppendixTrigInterp_eq_periodicTrigInterpOne_of_mem_Ioo`,
  `paperAppendixTrigInterp_zero_discrepancy`.

## Source correspondence

- `Paper.tex` (`arXiv:2406.09941`): Section 4.2 (lines 1134–1158)
  and Appendix A (`\label{app:InterpolationMethods}`, lines 1310–1355).

-/

@[expose] public section

noncomputable section
open NumericalAnalysis

namespace Papers.arxiv_2406_09941

/-! ### Part 3: Fourth-Order Yoshida / Kraus Splitting and Empirical Convergence Rate -/

section YoshidaAndConvergence

/-- Yoshida 4th-order triple-jump denominator `2 - 2^{1/3}`. -/
def yoshidaDenom : ℝ := 2 - (2 : ℝ) ^ (1 / 3 : ℝ)

/-- First Yoshida 4th-order triple-jump weight `γ₁ = 1 / (2 - 2^{1/3})`. -/
def yoshidaGamma1 : ℝ := 1 / yoshidaDenom

/-- Second Yoshida 4th-order triple-jump weight `γ₂ = -2^{1/3} / (2 - 2^{1/3})`. -/
def yoshidaGamma2 : ℝ := -(2 : ℝ) ^ (1 / 3 : ℝ) / yoshidaDenom

lemma yoshidaDenom_def : yoshidaDenom = 2 - (2 : ℝ) ^ (1 / 3 : ℝ) := rfl
lemma yoshidaGamma1_def : yoshidaGamma1 = 1 / yoshidaDenom := rfl
lemma yoshidaGamma2_def : yoshidaGamma2 = -(2 : ℝ) ^ (1 / 3 : ℝ) / yoshidaDenom := rfl

private lemma two_rpow_one_third_cube : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
  have h := Real.rpow_inv_natCast_pow (x := (2 : ℝ)) (n := 3) (by norm_num) (by decide)
  norm_num at h; exact h

/-- Positivity `0 < 2 - 2^{1/3}` of `yoshidaDenom`. -/
theorem yoshidaDenom_pos : 0 < yoshidaDenom := by
  have hlt : (2 : ℝ) ^ (1 / 3 : ℝ) < 2 := by
    have hpow : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 < (2 : ℝ) ^ 3 := by
      rw [two_rpow_one_third_cube]; norm_num
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 3 : ℝ),
      sq_nonneg ((2 : ℝ) ^ (1 / 3 : ℝ) - 2)]
  dsimp only [yoshidaDenom]; linarith

/-- Strict lower bound `1 < yoshidaGamma1`. -/
theorem one_lt_yoshidaGamma1 : 1 < yoshidaGamma1 := by
  have h1 : (1 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  exact (one_lt_div yoshidaDenom_pos).mpr (by dsimp only [yoshidaDenom]; linarith)

/-- Strict upper bound `yoshidaGamma2 < -1` (confirming the negative backward middle substep). -/
theorem yoshidaGamma2_lt_neg_one : yoshidaGamma2 < -1 := by
  have h1 : (1 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  dsimp only [yoshidaGamma2]; rw [div_lt_iff₀ yoshidaDenom_pos]; dsimp only [yoshidaDenom]; linarith

/-- First-order consistency of Yoshida triple-jump weights: `2 * γ₁ + γ₂ = 1`. -/
theorem yoshidaGamma_sum_eq_one : 2 * yoshidaGamma1 + yoshidaGamma2 = 1 := by
  have hne : yoshidaDenom ≠ 0 := yoshidaDenom_pos.ne'
  dsimp only [yoshidaGamma1, yoshidaGamma2]; field_simp; dsimp only [yoshidaDenom]; ring

/-- Third-order annihilation identity of Yoshida triple-jump weights: `2 * γ₁^3 + γ₂^3 = 0`. -/
theorem yoshidaGamma_cube_sum_eq_zero : 2 * yoshidaGamma1 ^ 3 + yoshidaGamma2 ^ 3 = 0 := by
  have hne : yoshidaDenom ≠ 0 := yoshidaDenom_pos.ne'
  dsimp only [yoshidaGamma1, yoshidaGamma2]
  have hcube : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := two_rpow_one_third_cube
  field_simp; linear_combination -hcube

/-- Autonomous Yoshida / Kraus 4th-order triple-jump composition. -/
def yoshidaS4Auto {Z : Type*} (Φ : ℝ → Z → Z) (h : ℝ) (z : Z) : Z :=
  Φ (yoshidaGamma1 * h) (Φ (yoshidaGamma2 * h) (Φ (yoshidaGamma1 * h) z))

lemma yoshidaS4Auto_def {Z : Type*} (Φ : ℝ → Z → Z) (h : ℝ) :
    yoshidaS4Auto Φ h =
      fun z ↦ Φ (yoshidaGamma1 * h) (Φ (yoshidaGamma2 * h) (Φ (yoshidaGamma1 * h) z)) := rfl

@[simp, grind =] lemma yoshidaS4Auto_apply {Z : Type*} (Φ : ℝ → Z → Z) (h : ℝ) (z : Z) :
    yoshidaS4Auto Φ h z =
      Φ (yoshidaGamma1 * h) (Φ (yoshidaGamma2 * h) (Φ (yoshidaGamma1 * h) z)) := rfl

/-- Non-autonomous two-time Yoshida / Kraus 4th-order triple-jump composition. -/
def yoshidaS4Nonauto {Z : Type*} (Ψ : ℝ → ℝ → Z → Z) (t₀ h : ℝ) (z : Z) : Z :=
  Ψ (t₀ + h) (t₀ + (yoshidaGamma1 + yoshidaGamma2) * h)
    (Ψ (t₀ + (yoshidaGamma1 + yoshidaGamma2) * h) (t₀ + yoshidaGamma1 * h)
      (Ψ (t₀ + yoshidaGamma1 * h) t₀ z))

lemma yoshidaS4Nonauto_def {Z : Type*} (Ψ : ℝ → ℝ → Z → Z) (t₀ h : ℝ) :
    yoshidaS4Nonauto Ψ t₀ h = fun z ↦
      Ψ (t₀ + h) (t₀ + (yoshidaGamma1 + yoshidaGamma2) * h)
        (Ψ (t₀ + (yoshidaGamma1 + yoshidaGamma2) * h) (t₀ + yoshidaGamma1 * h)
          (Ψ (t₀ + yoshidaGamma1 * h) t₀ z)) := rfl

@[simp, grind =] lemma yoshidaS4Nonauto_apply {Z : Type*} (Ψ : ℝ → ℝ → Z → Z) (t₀ h : ℝ)
    (z : Z) :
    yoshidaS4Nonauto Ψ t₀ h z =
      Ψ (t₀ + h) (t₀ + (yoshidaGamma1 + yoshidaGamma2) * h)
        (Ψ (t₀ + (yoshidaGamma1 + yoshidaGamma2) * h) (t₀ + yoshidaGamma1 * h)
          (Ψ (t₀ + yoshidaGamma1 * h) t₀ z)) := rfl

/-- Specialization of `yoshidaS4Nonauto` to a time-translation-invariant propagator. -/
theorem yoshidaS4Nonauto_of_auto {Z : Type*} (Φ : ℝ → Z → Z) (t₀ h : ℝ) (z : Z) :
    yoshidaS4Nonauto (fun t₁ t₂ ↦ Φ (t₁ - t₂)) t₀ h z = yoshidaS4Auto Φ h z := by
  have h1 : t₀ + (yoshidaGamma1 + yoshidaGamma2) * h - (t₀ + yoshidaGamma1 * h) =
      yoshidaGamma2 * h := by ring
  have h2 : t₀ + h - (t₀ + (yoshidaGamma1 + yoshidaGamma2) * h) = yoshidaGamma1 * h := by
    linear_combination -h * yoshidaGamma_sum_eq_one
  simp only [yoshidaS4Nonauto_apply, yoshidaS4Auto_apply, add_sub_cancel_left, h1, h2]

/-- Time-symmetry preservation for `yoshidaS4Auto`. -/
theorem yoshidaS4Auto_time_symmetric {Z : Type*} {Φ : ℝ → Z → Z}
    (hsym : ∀ s : ℝ, ∀ z : Z, Φ (-s) (Φ s z) = z) (h : ℝ) (z : Z) :
    yoshidaS4Auto Φ (-h) (yoshidaS4Auto Φ h z) = z := by
  simp only [yoshidaS4Auto_apply, mul_neg, hsym]

/-- Two-time symmetry preservation for `yoshidaS4Nonauto`. -/
theorem yoshidaS4Nonauto_time_symmetric {Z : Type*} {Ψ : ℝ → ℝ → Z → Z}
    (hsym : ∀ a b : ℝ, ∀ z : Z, Ψ a b (Ψ b a z) = z) (t₀ h : ℝ) (z : Z) :
    yoshidaS4Nonauto Ψ t₀ (-h) (yoshidaS4Nonauto Ψ (t₀ - h) h z) = z := by
  have hsum := yoshidaGamma_sum_eq_one
  have ha : t₀ + -h = t₀ - h := by ring
  have hb : t₀ + (yoshidaGamma1 + yoshidaGamma2) * -h = (t₀ - h) + yoshidaGamma1 * h := by
    linear_combination -h * hsum
  have hc : t₀ + yoshidaGamma1 * -h = (t₀ - h) + (yoshidaGamma1 + yoshidaGamma2) * h := by
    linear_combination -h * hsum
  simp only [yoshidaS4Nonauto_apply, ha, hb, hc, sub_add_cancel, hsym]

/-- Algebraic 3rd-order coefficient cancellation for Yoshida triple-jump composition. -/
theorem yoshidaS4_error_cancellation {E : Type*} [AddCommGroup E] [Module ℝ E] (c₃ : E) :
    (yoshidaGamma1 ^ 3) • c₃ + (yoshidaGamma2 ^ 3) • c₃ + (yoshidaGamma1 ^ 3) • c₃ = 0 := by
  have hcoef : (yoshidaGamma1 ^ 3) • c₃ + (yoshidaGamma2 ^ 3) • c₃ + (yoshidaGamma1 ^ 3) • c₃ =
      (2 * yoshidaGamma1 ^ 3 + yoshidaGamma2 ^ 3) • c₃ := by
    rw [← add_smul, ← add_smul]; congr 1; ring
  rw [hcoef, yoshidaGamma_cube_sum_eq_zero, zero_smul]

/-- Fourth-order remainder cancellation for Yoshida triple-jump `yoshidaS4Auto Φ h z`. -/
theorem norm_yoshidaS4Auto_sub_flow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ exact : ℝ → E → E} {c₃ : E → E} {K_ex L_c₃ R H : ℝ}
    (hH : 0 ≤ H) (hK_ex : 0 ≤ K_ex) (hL_c₃ : 0 ≤ L_c₃) (hR : 0 ≤ R)
    (hex_add : ∀ s₁ s₂ z, exact s₂ (exact s₁ z) = exact (s₂ + s₁) z)
    (hex_near_id : ∀ s z₁ z₂, |s| ≤ 2 * (|yoshidaGamma1| + |yoshidaGamma2|) * H →
      ‖(exact s z₁ - exact s z₂) - (z₁ - z₂)‖ ≤ K_ex * |s| * ‖z₁ - z₂‖)
    (hc₃_lip : ∀ z₁ z₂, ‖c₃ z₁ - c₃ z₂‖ ≤ L_c₃ * ‖z₁ - z₂‖)
    (hc₃_flow : ∀ s z, |s| ≤ 2 * (|yoshidaGamma1| + |yoshidaGamma2|) * H →
      ‖c₃ (exact s z) - c₃ z‖ ≤ L_c₃ * |s|)
    (hΦ_exp : ∀ s z, |s| ≤ (|yoshidaGamma1| + |yoshidaGamma2|) * H →
      ‖Φ s z - exact s z - s ^ 3 • c₃ z‖ ≤ R * |s| ^ 4)
    (hc₃_bd : ∀ z, ‖c₃ z‖ ≤ R) :
    ∃ C ≥ 0, ∀ h z, |h| ≤ H → ‖yoshidaS4Auto Φ h z - exact h z‖ ≤ C * |h| ^ 4 := by
  let M := |yoshidaGamma1| + |yoshidaGamma2|
  have hM : 0 ≤ M := by positivity
  have hM1 : |yoshidaGamma1| ≤ M := le_add_of_nonneg_right (abs_nonneg _)
  have hM2 : |yoshidaGamma2| ≤ M := le_add_of_nonneg_left (abs_nonneg _)
  have hMge : 1 ≤ M := by linarith [lt_of_lt_of_le one_lt_yoshidaGamma1 (le_abs_self yoshidaGamma1)]
  let C₃ := R * (M * H) + R; let B₁ := K_ex * M * C₃ * M ^ 3 + R * M ^ 4
  let B₂ := R * M ^ 4 + L_c₃ * H ^ 2 * M ^ 6 * C₃ + L_c₃ * M ^ 4 + B₁
  let D₂ := R * M * H * M ^ 3 + R * M ^ 3 + K_ex * M * H * C₃ * M ^ 3 + C₃ * M ^ 3
  let B₃ := K_ex * M * D₂ * M ^ 3 + B₂
  let Ctot := R * M ^ 4 + L_c₃ * H ^ 2 * M ^ 6 * D₂ + L_c₃ * 2 * M ^ 4 + B₃
  refine ⟨Ctot, by positivity, fun h z hh ↦ ?_⟩
  let s₁ := yoshidaGamma1 * h; let s₂ := yoshidaGamma2 * h
  have hs₁_b : |s₁| ≤ M * |h| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hM1 (abs_nonneg h)
  have hs₂_b : |s₂| ≤ M * |h| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hM2 (abs_nonneg h)
  have hs₁ : |s₁| ≤ M * H := hs₁_b.trans (mul_le_mul_of_nonneg_left hh hM)
  have hs₂ : |s₂| ≤ M * H := hs₂_b.trans (mul_le_mul_of_nonneg_left hh hM)
  have hs₁_2 : |s₁| ≤ 2 * M * H := hs₁.trans (by nlinarith)
  have hs₂_2 : |s₂| ≤ 2 * M * H := hs₂.trans (by nlinarith)
  have hs₁₂_b : |s₁ + s₂| ≤ 2 * M * |h| := (abs_add_le s₁ s₂).trans (by linarith)
  have hs₁₂_2 : |s₁ + s₂| ≤ 2 * M * H := hs₁₂_b.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  have hs₁_p3 : |s₁| ^ 3 ≤ M ^ 3 * |h| ^ 3 :=
    (pow_le_pow_left₀ (abs_nonneg _) hs₁_b 3).trans_eq (mul_pow M |h| 3)
  have hs₂_p3 : |s₂| ^ 3 ≤ M ^ 3 * |h| ^ 3 :=
    (pow_le_pow_left₀ (abs_nonneg _) hs₂_b 3).trans_eq (mul_pow M |h| 3)
  have hs₁_p4 : |s₁| ^ 4 ≤ M ^ 4 * |h| ^ 4 :=
    (pow_le_pow_left₀ (abs_nonneg _) hs₁_b 4).trans_eq (mul_pow M |h| 4)
  have hs₂_p4 : |s₂| ^ 4 ≤ M ^ 4 * |h| ^ 4 :=
    (pow_le_pow_left₀ (abs_nonneg _) hs₂_b 4).trans_eq (mul_pow M |h| 4)
  have hh2 : |h| ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (abs_nonneg h) hh 2
  have hM3ge : 1 ≤ M ^ 3 := one_le_pow₀ hMge
  let z₀ := z; let z₁ := Φ s₁ z₀; let e₁ := exact s₁ z₀
  let z₂ := Φ s₂ z₁; let e₂ := exact s₂ e₁; let z₃ := Φ s₁ z₂; let e₃ := exact s₁ e₂
  have he₃_eq : e₃ = exact h z := by
    simp only [e₃, e₂, e₁, z₀, hex_add]; congr 1
    dsimp only [s₁, s₂]; linear_combination h * yoshidaGamma_sum_eq_one
  have hsum4 : ∀ u₁ u₂ u₃ u₄ : E, ‖u₁ + u₂ + u₃ + u₄‖ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ + ‖u₄‖ :=
    fun u₁ u₂ u₃ u₄ ↦ by
      have := norm_add_le u₁ u₂; have := norm_add_le (u₁ + u₂) u₃
      have := norm_add_le (u₁ + u₂ + u₃) u₄; linarith
  have hrem₁ : ‖z₁ - e₁ - s₁ ^ 3 • c₃ z₀‖ ≤ R * |s₁| ^ 4 := hΦ_exp s₁ z₀ hs₁
  have hz₁_e₁_h3 : ‖z₁ - e₁‖ ≤ C₃ * M ^ 3 * |h| ^ 3 := by
    have htri : z₁ - e₁ = (z₁ - e₁ - s₁ ^ 3 • c₃ z₀) + s₁ ^ 3 • c₃ z₀ := by abel
    have hsc : ‖s₁ ^ 3 • c₃ z₀‖ ≤ R * |s₁| ^ 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (hc₃_bd z₀) (pow_nonneg (abs_nonneg s₁) 3)
    have h4 : R * |s₁| ^ 4 ≤ R * (M * H) * |s₁| ^ 3 := by
      rw [show |s₁| ^ 4 = |s₁| * |s₁| ^ 3 by ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs₁ hR)
        (pow_nonneg (abs_nonneg s₁) 3)
    have hle : ‖z₁ - e₁‖ ≤ C₃ * |s₁| ^ 3 := (htri ▸ norm_add_le _ _).trans
      ((add_le_add (hrem₁.trans h4) hsc).trans_eq (by dsimp only [C₃]; ring))
    exact hle.trans ((mul_le_mul_of_nonneg_left hs₁_p3 (by positivity)).trans_eq (by ring))
  have hd₂_lin : ‖exact s₂ z₁ - e₂ - s₁ ^ 3 • c₃ z₀‖ ≤ B₁ * |h| ^ 4 := by
    have htri : exact s₂ z₁ - e₂ - s₁ ^ 3 • c₃ z₀ =
        ((exact s₂ z₁ - exact s₂ e₁) - (z₁ - e₁)) + (z₁ - e₁ - s₁ ^ 3 • c₃ z₀) := by abel
    have h1 : ‖(exact s₂ z₁ - exact s₂ e₁) - (z₁ - e₁)‖ ≤ K_ex * M * C₃ * M ^ 3 * |h| ^ 4 :=
      (hex_near_id s₂ z₁ e₁ hs₂_2).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hs₂_b hK_ex)
        hz₁_e₁_h3 (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have h2 : ‖z₁ - e₁ - s₁ ^ 3 • c₃ z₀‖ ≤ R * M ^ 4 * |h| ^ 4 :=
      hrem₁.trans ((mul_le_mul_of_nonneg_left hs₁_p4 hR).trans_eq (by ring))
    exact (htri ▸ norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [B₁]; ring))
  have hz₂_split : ‖z₂ - e₂ - (s₁ ^ 3 + s₂ ^ 3) • c₃ z₀‖ ≤ B₂ * |h| ^ 4 := by
    have htri : z₂ - e₂ - (s₁ ^ 3 + s₂ ^ 3) • c₃ z₀ =
        (z₂ - exact s₂ z₁ - s₂ ^ 3 • c₃ z₁) + s₂ ^ 3 • (c₃ z₁ - c₃ e₁) +
          s₂ ^ 3 • (c₃ e₁ - c₃ z₀) + (exact s₂ z₁ - e₂ - s₁ ^ 3 • c₃ z₀) := by
      simp only [smul_sub, add_smul]; abel
    have ha : ‖z₂ - exact s₂ z₁ - s₂ ^ 3 • c₃ z₁‖ ≤ R * M ^ 4 * |h| ^ 4 :=
      (hΦ_exp s₂ z₁ hs₂).trans ((mul_le_mul_of_nonneg_left hs₂_p4 hR).trans_eq (by ring))
    have hb : ‖s₂ ^ 3 • (c₃ z₁ - c₃ e₁)‖ ≤ L_c₃ * H ^ 2 * M ^ 6 * C₃ * |h| ^ 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      have hlip := (hc₃_lip z₁ e₁).trans (mul_le_mul_of_nonneg_left hz₁_e₁_h3 hL_c₃)
      exact (mul_le_mul hs₂_p3 hlip (norm_nonneg _) (by positivity)).trans
        ((by ring : (M ^ 3 * |h| ^ 3) * (L_c₃ * (C₃ * M ^ 3 * |h| ^ 3)) =
          L_c₃ * |h| ^ 2 * M ^ 6 * C₃ * |h| ^ 4) ▸ by gcongr)
    have hc : ‖s₂ ^ 3 • (c₃ e₁ - c₃ z₀)‖ ≤ L_c₃ * M ^ 4 * |h| ^ 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      have hf := (hc₃_flow s₁ z₀ hs₁_2).trans (mul_le_mul_of_nonneg_left hs₁_b hL_c₃)
      exact (mul_le_mul hs₂_p3 hf (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact htri ▸ (hsum4 _ _ _ _).trans
      ((add_le_add (add_le_add (add_le_add ha hb) hc) hd₂_lin).trans_eq (by dsimp [B₂]; ring))
  have hz₂_e₂_h3 : ‖z₂ - e₂‖ ≤ D₂ * |h| ^ 3 := by
    have htri2 : z₂ - e₂ = (z₂ - exact s₂ z₁ - s₂ ^ 3 • c₃ z₁) + s₂ ^ 3 • c₃ z₁ +
        ((exact s₂ z₁ - exact s₂ e₁) - (z₁ - e₁)) + (z₁ - e₁) := by abel
    have h_a : ‖z₂ - exact s₂ z₁ - s₂ ^ 3 • c₃ z₁‖ ≤ R * M * H * M ^ 3 * |h| ^ 3 := by
      have h4le : R * |s₂| ^ 4 ≤ R * (M * H) * (M ^ 3 * |h| ^ 3) := by
        rw [show |s₂| ^ 4 = |s₂| * |s₂| ^ 3 by ring, ← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hs₂ hR) hs₂_p3 (by positivity) (by positivity)
      exact (hΦ_exp s₂ z₁ hs₂).trans (h4le.trans_eq (by ring))
    have h_b : ‖s₂ ^ 3 • c₃ z₁‖ ≤ R * M ^ 3 * |h| ^ 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]
      exact (mul_le_mul_of_nonneg_right (hc₃_bd z₁) (pow_nonneg (abs_nonneg s₂) 3)).trans
        ((mul_le_mul_of_nonneg_left hs₂_p3 hR).trans_eq (by ring))
    have h_c : ‖(exact s₂ z₁ - exact s₂ e₁) - (z₁ - e₁)‖ ≤ K_ex * M * H * C₃ * M ^ 3 * |h| ^ 3 :=
      (hex_near_id s₂ z₁ e₁ hs₂_2).trans ((mul_le_mul
        (mul_le_mul_of_nonneg_left hs₂ hK_ex) hz₁_e₁_h3 (norm_nonneg _) (by positivity)).trans_eq
        (by ring))
    exact htri2 ▸ (hsum4 _ _ _ _).trans
      ((add_le_add (add_le_add (add_le_add h_a h_b) h_c) hz₁_e₁_h3).trans_eq
        (by dsimp [D₂]; ring))
  have hd₃_lin : ‖exact s₁ z₂ - e₃ - (s₁ ^ 3 + s₂ ^ 3) • c₃ z₀‖ ≤ B₃ * |h| ^ 4 := by
    have htri : exact s₁ z₂ - e₃ - (s₁ ^ 3 + s₂ ^ 3) • c₃ z₀ =
        ((exact s₁ z₂ - exact s₁ e₂) - (z₂ - e₂)) +
          (z₂ - e₂ - (s₁ ^ 3 + s₂ ^ 3) • c₃ z₀) := by abel
    have h1_le := (hex_near_id s₁ z₂ e₂ hs₁_2).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hs₁_b hK_ex) hz₂_e₂_h3 (norm_nonneg _) (by positivity))
    have h1_b : ‖(exact s₁ z₂ - exact s₁ e₂) - (z₂ - e₂)‖ ≤ K_ex * M * D₂ * M ^ 3 * |h| ^ 4 :=
      h1_le.trans ((by ring : K_ex * (M * |h|) * (D₂ * |h| ^ 3) =
        (K_ex * M * D₂) * 1 * |h| ^ 4) ▸ (by gcongr : (K_ex * M * D₂) * 1 * |h| ^ 4 ≤
        (K_ex * M * D₂) * M ^ 3 * |h| ^ 4).trans_eq (by ring))
    exact (htri ▸ norm_add_le _ _).trans
      ((add_le_add h1_b hz₂_split).trans_eq (by dsimp [B₃]; ring))
  have hcancel : (s₁ ^ 3 + s₂ ^ 3 + s₁ ^ 3) • c₃ z₀ = (0 : E) := by
    rw [show s₁ ^ 3 + s₂ ^ 3 + s₁ ^ 3 = h ^ 3 * (2 * yoshidaGamma1 ^ 3 + yoshidaGamma2 ^ 3) by
      dsimp only [s₁, s₂]; ring, yoshidaGamma_cube_sum_eq_zero, mul_zero, zero_smul]
  have hfinal : z₃ - e₃ = (z₃ - exact s₁ z₂ - s₁ ^ 3 • c₃ z₂) + s₁ ^ 3 • (c₃ z₂ - c₃ e₂) +
      s₁ ^ 3 • (c₃ e₂ - c₃ z₀) + (exact s₁ z₂ - e₃ - (s₁ ^ 3 + s₂ ^ 3) • c₃ z₀) := by
    have h0 : z₃ - exact s₁ z₂ - s₁ ^ 3 • c₃ z₂ + s₁ ^ 3 • (c₃ z₂ - c₃ e₂) +
        s₁ ^ 3 • (c₃ e₂ - c₃ z₀) + (exact s₁ z₂ - e₃ - (s₁ ^ 3 + s₂ ^ 3) • c₃ z₀) =
        z₃ - e₃ - (s₁ ^ 3 + s₂ ^ 3 + s₁ ^ 3) • c₃ z₀ := by simp only [smul_sub, add_smul]; abel
    rw [h0, hcancel, sub_zero]
  have ha : ‖z₃ - exact s₁ z₂ - s₁ ^ 3 • c₃ z₂‖ ≤ R * M ^ 4 * |h| ^ 4 :=
    (hΦ_exp s₁ z₂ hs₁).trans ((mul_le_mul_of_nonneg_left hs₁_p4 hR).trans_eq (by ring))
  have hb : ‖s₁ ^ 3 • (c₃ z₂ - c₃ e₂)‖ ≤ L_c₃ * H ^ 2 * M ^ 6 * D₂ * |h| ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    have hlip := (hc₃_lip z₂ e₂).trans (mul_le_mul_of_nonneg_left hz₂_e₂_h3 hL_c₃)
    exact (mul_le_mul hs₁_p3 hlip (norm_nonneg _) (by positivity)).trans
      ((by ring : (M ^ 3 * |h| ^ 3) * (L_c₃ * (D₂ * |h| ^ 3)) =
        L_c₃ * |h| ^ 2 * (M ^ 3 * 1) * D₂ * |h| ^ 4) ▸
        (by gcongr : L_c₃ * |h| ^ 2 * (M ^ 3 * 1) * D₂ * |h| ^ 4 ≤
          L_c₃ * H ^ 2 * (M ^ 3 * M ^ 3) * D₂ * |h| ^ 4).trans_eq (by ring))
  have hc : ‖s₁ ^ 3 • (c₃ e₂ - c₃ z₀)‖ ≤ L_c₃ * 2 * M ^ 4 * |h| ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    have he₂_eq : e₂ = exact (s₁ + s₂) z₀ := by dsimp only [e₂, e₁, z₀]; rw [hex_add, add_comm]
    have hf := (hc₃_flow (s₁ + s₂) z₀ hs₁₂_2).trans (mul_le_mul_of_nonneg_left hs₁₂_b hL_c₃)
    rw [← he₂_eq] at hf
    exact (mul_le_mul hs₁_p3 hf (norm_nonneg _) (by positivity)).trans_eq (by ring)
  change ‖z₃ - exact h z‖ ≤ Ctot * |h| ^ 4
  rw [← he₃_eq, hfinal]
  exact (hsum4 _ _ _ _).trans
    ((add_le_add (add_le_add (add_le_add ha hb) hc) hd₃_lin).trans_eq (by dsimp [Ctot]; ring))

/-- Empirical log-log convergence rate `(log(err h₁) - log(err h₂)) / (log h₁ - log h₂)`. -/
def empiricalConvRate (err : ℝ → ℝ) (h₁ h₂ : ℝ) : ℝ :=
  (Real.log (err h₁) - Real.log (err h₂)) / (Real.log h₁ - Real.log h₂)

lemma empiricalConvRate_def (err : ℝ → ℝ) (h₁ h₂ : ℝ) :
    empiricalConvRate err h₁ h₂ =
      (Real.log (err h₁) - Real.log (err h₂)) / (Real.log h₁ - Real.log h₂) := rfl

@[simp, grind =] lemma empiricalConvRate_apply (err : ℝ → ℝ) (h₁ h₂ : ℝ) :
    empiricalConvRate err h₁ h₂ =
      (Real.log (err h₁) - Real.log (err h₂)) / (Real.log h₁ - Real.log h₂) := rfl

/-- Exact recovery of real power-law order `p : ℝ` (`0 < C`, `0 < h₁`, `0 < h₂`, `h₁ ≠ h₂`). -/
theorem empiricalConvRate_rpow {C p h₁ h₂ : ℝ} (hC : 0 < C) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hne : h₁ ≠ h₂) : empiricalConvRate (fun h ↦ C * h ^ p) h₁ h₂ = p := by
  have hlog_ne : Real.log h₁ - Real.log h₂ ≠ 0 := fun h0 ↦
    hne (Real.log_injOn_pos hh₁ hh₂ (sub_eq_zero.mp h0))
  rw [empiricalConvRate_apply, Real.log_mul hC.ne' (Real.rpow_pos_of_pos hh₁ p).ne',
    Real.log_mul hC.ne' (Real.rpow_pos_of_pos hh₂ p).ne', Real.log_rpow hh₁ p, Real.log_rpow hh₂ p]
  have hnum : (Real.log C + p * Real.log h₁) - (Real.log C + p * Real.log h₂) =
      p * (Real.log h₁ - Real.log h₂) := by ring
  rw [hnum, mul_div_cancel_right₀ p hlog_ne]

/-- Exact recovery of natural-number power-law order `p : ℕ` (`0 < C`, `0 < h₁`, `0 < h₂`,
`h₁ ≠ h₂`). -/
theorem empiricalConvRate_pow {C h₁ h₂ : ℝ} (p : ℕ) (hC : 0 < C) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hne : h₁ ≠ h₂) : empiricalConvRate (fun h ↦ C * h ^ p) h₁ h₂ = p := by
  rw [show (fun h : ℝ ↦ C * h ^ p) = fun h : ℝ ↦ C * h ^ (p : ℝ) by ext h; rw [Real.rpow_natCast]]
  exact empiricalConvRate_rpow hC hh₁ hh₂ hne

/-- Logarithmic step-size denominator `log 0.2 - log 0.025 = 3 log 2 > 0`. -/
theorem paper_stepSizes_log_diff :
    Real.log (0.2 : ℝ) - Real.log (0.025 : ℝ) = 3 * Real.log 2 ∧
      0 < Real.log (0.2 : ℝ) - Real.log (0.025 : ℝ) := by
  have heq : Real.log (0.2 : ℝ) - Real.log (0.025 : ℝ) = 3 * Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num),
      show (0.2 : ℝ) / (0.025 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; norm_num
  refine ⟨heq, ?_⟩; rw [heq]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

end YoshidaAndConvergence

/-! ### Part 4: Appendix A Equidistant Lagrange and Trigonometric Interpolation -/

section AppendixAInterpolation

/-- For odd stencil width `q`, `centeredLagrangeStencil q j α` equals the symmetric integer
interval `{j - (q - 1)/2, ..., j + (q - 1)/2}`. -/
theorem centeredLagrangeStencil_odd_eq {q : ℕ} (hodd : Odd q) (j : ℤ) (α : ℝ) :
    centeredLagrangeStencil q j α =
      Finset.Icc (j - (((q - 1) / 2 : ℕ) : ℤ)) (j + (((q - 1) / 2 : ℕ) : ℤ)) := by
  obtain ⟨m, rfl⟩ := hodd
  have hne : 2 * m + 1 ≠ 0 := by omega
  have h1 : (2 * m + 1) / 2 = m := by omega
  have h2 : (2 * m + 1 - 1) / 2 = m := by omega
  rw [centeredLagrangeStencil_def]; simp only [hne, ↓reduceIte]
  rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ⟨m, rfl⟩)), h1, h2]

/-- For positive even stencil width `q` and negative displacement `α < 0`,
`centeredLagrangeStencil q j α` equals `{j - q / 2, ..., j + q / 2 - 1}`. -/
theorem centeredLagrangeStencil_even_neg_eq {q : ℕ} (hq : q ≠ 0) (heven : Even q)
    (j : ℤ) {α : ℝ} (hα : α < 0) :
    centeredLagrangeStencil q j α =
      Finset.Icc (j - ((q / 2 : ℕ) : ℤ)) (j + ((q / 2 : ℕ) : ℤ) - 1) := by
  have hnodd : ¬ Odd q := Nat.not_odd_iff_even.mpr heven
  rw [centeredLagrangeStencil_def]
  simp only [hq, ↓reduceIte, hnodd, hα.le, evenLagrangeStencilLeft_apply]

/-- For positive even stencil width `q` and positive displacement `0 < α`,
`centeredLagrangeStencil q j α` equals `{j - q / 2 + 1, ..., j + q / 2}`. -/
theorem centeredLagrangeStencil_even_pos_eq {q : ℕ} (hq : q ≠ 0) (heven : Even q)
    (j : ℤ) {α : ℝ} (hα : 0 < α) :
    centeredLagrangeStencil q j α =
      Finset.Icc (j - ((q / 2 : ℕ) : ℤ) + 1) (j + ((q / 2 : ℕ) : ℤ)) := by
  have hnodd : ¬ Odd q := Nat.not_odd_iff_even.mpr heven
  have hnle : ¬ α ≤ 0 := not_le.mpr hα
  rw [centeredLagrangeStencil_def]
  simp only [hq, ↓reduceIte, hnodd, hnle, evenLagrangeStencilRight_apply]

open scoped Polynomial in
/-- Exact polynomial reproduction up to degree `q - 1` for the uniform-grid stencil Lagrange
interpolator `stencilLagrangeInterp` (`dx ≠ 0`, `1 ≤ q`). -/
theorem stencilLagrangeInterp_poly_exact {dx : ℝ} (hdx : dx ≠ 0) {q : ℕ} (hq : 1 ≤ q)
    {P : ℝ[X]} (hdeg : P.degree ≤ ((q - 1 : ℕ) : WithBot ℕ)) (j : ℤ) (α : ℝ) :
    stencilLagrangeInterp dx q (sampleUniformGrid dx (fun y ↦ P.eval y)) j α =
      P.eval (uniformGridNode dx j + α) :=
  stencilLagrangeInterp_eval_poly_eq hdx hq hdeg j α

/-- Closed-form `Real.sinc`-quotient trigonometric interpolant on the $2\pi$-periodic
one-based grid `x_j = periodicGridNodeOne (2 * Real.pi) N j`. -/
def paperAppendixTrigInterp (N : ℕ) (W : Fin N → ℝ) (x : ℝ) : ℝ :=
  if Even N then
    ∑ j : Fin N,
      (Real.sinc ((N : ℝ) * (x - periodicGridNodeOne (2 * Real.pi) N j) / 2) /
        Real.sinc ((x - periodicGridNodeOne (2 * Real.pi) N j) / 2)) *
        Real.cos ((x - periodicGridNodeOne (2 * Real.pi) N j) / 2) * W j
  else
    ∑ j : Fin N,
      (Real.sinc ((N : ℝ) * (x - periodicGridNodeOne (2 * Real.pi) N j) / 2) /
        Real.sinc ((x - periodicGridNodeOne (2 * Real.pi) N j) / 2)) * W j

lemma paperAppendixTrigInterp_def (N : ℕ) (W : Fin N → ℝ) (x : ℝ) :
    paperAppendixTrigInterp N W x =
      if Even N then
        ∑ j : Fin N,
          (Real.sinc ((N : ℝ) * (x - periodicGridNodeOne (2 * Real.pi) N j) / 2) /
            Real.sinc ((x - periodicGridNodeOne (2 * Real.pi) N j) / 2)) *
            Real.cos ((x - periodicGridNodeOne (2 * Real.pi) N j) / 2) * W j
      else
        ∑ j : Fin N,
          (Real.sinc ((N : ℝ) * (x - periodicGridNodeOne (2 * Real.pi) N j) / 2) /
            Real.sinc ((x - periodicGridNodeOne (2 * Real.pi) N j) / 2)) * W j := rfl

@[simp, grind =] lemma paperAppendixTrigInterp_even {N : ℕ} (heven : Even N)
    (W : Fin N → ℝ) (x : ℝ) :
    paperAppendixTrigInterp N W x =
      ∑ j : Fin N,
        (Real.sinc ((N : ℝ) * (x - periodicGridNodeOne (2 * Real.pi) N j) / 2) /
          Real.sinc ((x - periodicGridNodeOne (2 * Real.pi) N j) / 2)) *
          Real.cos ((x - periodicGridNodeOne (2 * Real.pi) N j) / 2) * W j := by
  simp [paperAppendixTrigInterp_def, heven]

@[simp, grind =] lemma paperAppendixTrigInterp_odd {N : ℕ} (hodd : Odd N)
    (W : Fin N → ℝ) (x : ℝ) :
    paperAppendixTrigInterp N W x =
      ∑ j : Fin N,
        (Real.sinc ((N : ℝ) * (x - periodicGridNodeOne (2 * Real.pi) N j) / 2) /
          Real.sinc ((x - periodicGridNodeOne (2 * Real.pi) N j) / 2)) * W j := by
  simp [paperAppendixTrigInterp_def, Nat.not_even_iff_odd.mpr hodd]

/-- On `(0, 2π)` (`1 ≤ N`), `paperAppendixTrigInterp` agrees with `periodicTrigInterpOne`. -/
theorem paperAppendixTrigInterp_eq_periodicTrigInterpOne_of_mem_Ioo {N : ℕ} (hN : 1 ≤ N)
    (W : Fin N → ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (2 * Real.pi)) :
    paperAppendixTrigInterp N W x = periodicTrigInterpOne (2 * Real.pi) W x := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [periodicTrigInterpOne_eq_sum_trigSincKernel h2pi hN W hx]
  have hN0 : N ≠ 0 := by omega
  have hphase : ∀ j : Fin N,
      2 * Real.pi * (x - periodicGridNodeOne (2 * Real.pi) N j) / (2 * Real.pi) =
        x - periodicGridNodeOne (2 * Real.pi) N j := fun j ↦ by field_simp
  have hker := trigSincKernel_def N
  by_cases heven : Even N
  · have hnodd : ¬ Odd N := Nat.not_odd_iff_even.mpr heven
    rw [paperAppendixTrigInterp_even heven]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hphase j, hker, ite_eq_right_iff.mpr (fun h ↦ False.elim (hN0 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hnodd h))]
    ring
  · have hodd : Odd N := Nat.not_even_iff_odd.mp heven
    rw [paperAppendixTrigInterp_odd hodd]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hphase j, hker, ite_eq_right_iff.mpr (fun h ↦ False.elim (hN0 h)),
      ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hodd))]
    ring

/-- Boundary removable-singularity discrepancy at `x = 0`. -/
theorem paperAppendixTrigInterp_zero_discrepancy {N : ℕ} (hN : 1 ≤ N) :
    let W : Fin N → ℝ := Pi.single ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ 1
    paperAppendixTrigInterp N W 0 = 0 ∧
      periodicTrigInterpOne (2 * Real.pi) W 0 = 1 := by
  intro W; have hN0 : N ≠ 0 := by omega
  let j₀ : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hnode : periodicGridNodeOne (2 * Real.pi) N j₀ = 2 * Real.pi := by
    rw [periodicGridNodeOne_apply]
    have hval : ((j₀.val + 1 : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast (by dsimp only [j₀]; omega : j₀.val + 1 = N)
    rw [hval]; have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0; field_simp
  have hsinc_neg_pi : Real.sinc (-Real.pi) = 0 := by
    rw [Real.sinc_neg, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]
  have hW_zero : ∀ j : Fin N, j ≠ j₀ → W j = 0 := fun j hj ↦ by
    dsimp only [W]; rw [Pi.single_apply, ite_eq_right_iff]; exact fun h ↦ False.elim (hj h)
  constructor
  · by_cases heven : Even N
    · rw [paperAppendixTrigInterp_even heven]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j = j₀
      · subst hj; rw [hnode, zero_sub, show -(2 * Real.pi) / 2 = -Real.pi by ring,
          hsinc_neg_pi, div_zero, zero_mul, zero_mul]
      · rw [hW_zero j hj, mul_zero]
    · have hodd : Odd N := Nat.not_even_iff_odd.mp heven
      rw [paperAppendixTrigInterp_odd hodd]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j = j₀
      · subst hj; rw [hnode, zero_sub, show -(2 * Real.pi) / 2 = -Real.pi by ring,
          hsinc_neg_pi, div_zero, zero_mul]
      · rw [hW_zero j hj, mul_zero]
  · rw [periodicTrigInterpOne_apply]
    have hsum : ∑ j : Fin N,
        W j * trigCardinalKernel N (2 * Real.pi * (0 - periodicGridNodeOne (2 * Real.pi) N j) /
          (2 * Real.pi)) =
        W j₀ * trigCardinalKernel N (2 * Real.pi * (0 - periodicGridNodeOne (2 * Real.pi) N j₀) /
          (2 * Real.pi)) := by
      refine Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ _)))
      rw [hW_zero j hj, zero_mul]
    rw [hsum, show W j₀ = 1 by simp [W, j₀], one_mul, hnode, zero_sub,
      show 2 * Real.pi * -(2 * Real.pi) / (2 * Real.pi) = -2 * Real.pi by field_simp,
      trigCardinalKernel_neg_two_pi hN]

end AppendixAInterpolation

end Papers.arxiv_2406_09941
