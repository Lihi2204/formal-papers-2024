/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renebeth B. Payod, Vasil A. Saroka, "On a
   solution to the Dirac equation with a triangular potential well", arXiv:2409.04595,
   https://arxiv.org/abs/2409.04595, DOI: https://doi.org/10.1063/5.0214567. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Airy
public import Papers.arxiv_2409_04595.RVFunctions

/-!
# Comparison of the $R$ and $V$ Functions with Airy Functions

Formalization of Section III.D and Figure 2
of `manuscript.tex`: Abramowitz–Stegun §10.4 fundamental Airy
solutions `airyF` and `airyG`, exact linear relations with `TauCeti.airyAi` and `TauCeti.airyBi`,
Airy ODEs and Maclaurin series, simplified three-term recurrence at `(μ, ν, λ) = (0, 0, -1)`,
$C_3$ rotational symmetry (`rvR_c3_symm`, `rvV_c3_symm`), and non-membership of `rvR`, `rvV`,
and their first derivatives in the `ℂ`-linear span of Airy functions.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Finset Complex
open scoped Nat Topology

namespace Papers.arxiv_2409_04595
/-! ### Paper Airy functions -/

/-- Recursive power-series coefficients for solutions of the Airy equation $y'' - z y = 0$,
corresponding to `\label{eq:RecurrenceRelationsAiryFunctions}` with `a₂ = 0`. -/
def airyCoeff (a₀ a₁ : ℂ) : ℕ → ℂ
  | 0 => a₀
  | 1 => a₁
  | 2 => 0
  | n + 3 => airyCoeff a₀ a₁ n / (((n : ℂ) + 3) * ((n : ℂ) + 2))

/-- Definitional unfolding of `airyCoeff`. -/
theorem airyCoeff_def (a₀ a₁ : ℂ) :
    airyCoeff a₀ a₁ = fun
      | 0 => a₀
      | 1 => a₁
      | 2 => 0
      | n + 3 => airyCoeff a₀ a₁ n / (((n : ℂ) + 3) * ((n : ℂ) + 2)) := by
  ext n; rcases n with _ | _ | _ | n <;> rfl

@[simp]
theorem airyCoeff_zero (a₀ a₁ : ℂ) : airyCoeff a₀ a₁ 0 = a₀ := rfl

@[simp]
theorem airyCoeff_one (a₀ a₁ : ℂ) : airyCoeff a₀ a₁ 1 = a₁ := rfl

@[simp]
theorem airyCoeff_two (a₀ a₁ : ℂ) : airyCoeff a₀ a₁ 2 = 0 := rfl

@[simp]
theorem airyCoeff_succ_add_two (a₀ a₁ : ℂ) (n : ℕ) :
    airyCoeff a₀ a₁ (n + 3) = airyCoeff a₀ a₁ n / (((n : ℂ) + 3) * ((n : ℂ) + 2)) := rfl

/-- Every coefficient `airyCoeff a₀ a₁ (3 * m + 2)` vanishes. -/
theorem airyCoeff_three_mul_add_two_eq_zero (a₀ a₁ : ℂ) (m : ℕ) :
    airyCoeff a₀ a₁ (3 * m + 2) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) + 2 = (3 * m + 2) + 3 by omega, airyCoeff_succ_add_two, ih, zero_div]

/-- Abramowitz–Stegun §10.4 Airy solution `f(z) = Γ(2/3) ₀F̃₁(; 2/3; z³/9)`, denoted `Ai` in
`\label{eq:OurAiryAi}`. -/
def airyF (z : ℂ) : ℂ :=
  Gamma (2 / 3 : ℂ) * regularizedHGFun 0 {(2 / 3 : ℂ)} (z ^ 3 / 9)

/-- Definitional unfolding of `airyF`. -/
theorem airyF_def (z : ℂ) :
    airyF z = Gamma (2 / 3 : ℂ) * regularizedHGFun 0 {(2 / 3 : ℂ)} (z ^ 3 / 9) := rfl

/-- Abramowitz–Stegun §10.4 Airy solution `g(z) = Γ(4/3) z ₀F̃₁(; 4/3; z³/9)`, denoted `Bi` in
`\label{eq:OurAiryBi}`. -/
def airyG (z : ℂ) : ℂ :=
  Gamma (4 / 3 : ℂ) * z * regularizedHGFun 0 {(4 / 3 : ℂ)} (z ^ 3 / 9)

/-- Definitional unfolding of `airyG`. -/
theorem airyG_def (z : ℂ) :
    airyG z = Gamma (4 / 3 : ℂ) * z * regularizedHGFun 0 {(4 / 3 : ℂ)} (z ^ 3 / 9) := rfl

/-- Exact representation of `TauCeti.airyAi` in the `{airyF, airyG}` basis. -/
theorem airyAi_eq_mul_airyF_sub_mul_airyG (z : ℂ) :
    TauCeti.airyAi z =
      ((3 : ℂ) ^ (-2 / 3 : ℂ) / Gamma (2 / 3 : ℂ)) * airyF z -
        ((3 : ℂ) ^ (-4 / 3 : ℂ) / Gamma (4 / 3 : ℂ)) * airyG z := by
  have hG2 : Gamma (2 / 3 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hG4 : Gamma (4 / 3 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  rw [TauCeti.airyAi_def, airyF_def, airyG_def]; field_simp [hG2, hG4]

/-- Exact representation of `TauCeti.airyBi` in the `{airyF, airyG}` basis. -/
theorem airyBi_eq_mul_airyF_add_mul_airyG (z : ℂ) :
    TauCeti.airyBi z =
      ((3 : ℂ) ^ (-1 / 6 : ℂ) / Gamma (2 / 3 : ℂ)) * airyF z +
        ((3 : ℂ) ^ (-5 / 6 : ℂ) / Gamma (4 / 3 : ℂ)) * airyG z := by
  have hG2 : Gamma (2 / 3 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hG4 : Gamma (4 / 3 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  rw [TauCeti.airyBi_def, airyF_def, airyG_def]; field_simp [hG2, hG4]

private lemma three_cpow_comb_aux :
    (3 : ℂ) ^ (-1 / 2 : ℂ) * (3 : ℂ) ^ (-1 / 6 : ℂ) = (3 : ℂ) ^ (-2 / 3 : ℂ) ∧
    (3 : ℂ) ^ (-1 / 2 : ℂ) * (3 : ℂ) ^ (-5 / 6 : ℂ) = (3 : ℂ) ^ (-4 / 3 : ℂ) :=
  ⟨by rw [← Complex.cpow_add _ _ (by norm_num)]; congr 1; norm_num,
   by rw [← Complex.cpow_add _ _ (by norm_num)]; congr 1; norm_num⟩

/-- Exact representation of `airyF` in terms of `TauCeti.airyAi` and `TauCeti.airyBi`. -/
theorem airyF_eq_mul_airyAi_add_airyBi (z : ℂ) :
    airyF z =
      ((3 : ℂ) ^ (2 / 3 : ℂ) * Gamma (2 / 3 : ℂ) / 2) *
        (TauCeti.airyAi z + (3 : ℂ) ^ (-1 / 2 : ℂ) * TauCeti.airyBi z) := by
  obtain ⟨h1, h2⟩ := three_cpow_comb_aux
  have h3 : (3 : ℂ) ^ (2 / 3 : ℂ) * (3 : ℂ) ^ (-2 / 3 : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ (by norm_num),
      show (2 / 3 : ℂ) + (-2 / 3 : ℂ) = 0 by norm_num, Complex.cpow_zero]
  have hcomb : TauCeti.airyAi z + (3 : ℂ) ^ (-1 / 2 : ℂ) * TauCeti.airyBi z =
      2 * (3 : ℂ) ^ (-2 / 3 : ℂ) * regularizedHGFun 0 {(2 / 3 : ℂ)} (z ^ 3 / 9) := by
    rw [TauCeti.airyAi_def, TauCeti.airyBi_def]
    linear_combination regularizedHGFun 0 {(2 / 3 : ℂ)} (z ^ 3 / 9) * h1 +
      z * regularizedHGFun 0 {(4 / 3 : ℂ)} (z ^ 3 / 9) * h2
  rw [hcomb, airyF_def]
  linear_combination Gamma (2 / 3 : ℂ) * regularizedHGFun 0 {(2 / 3 : ℂ)} (z ^ 3 / 9) * h3.symm

/-- Exact representation of `airyG` in terms of `TauCeti.airyAi` and `TauCeti.airyBi`. -/
theorem airyG_eq_mul_airyBi_sub_airyAi (z : ℂ) :
    airyG z =
      ((3 : ℂ) ^ (4 / 3 : ℂ) * Gamma (4 / 3 : ℂ) / 2) *
        ((3 : ℂ) ^ (-1 / 2 : ℂ) * TauCeti.airyBi z - TauCeti.airyAi z) := by
  obtain ⟨h1, h2⟩ := three_cpow_comb_aux
  have h3 : (3 : ℂ) ^ (4 / 3 : ℂ) * (3 : ℂ) ^ (-4 / 3 : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ (by norm_num),
      show (4 / 3 : ℂ) + (-4 / 3 : ℂ) = 0 by norm_num, Complex.cpow_zero]
  have hcomb : (3 : ℂ) ^ (-1 / 2 : ℂ) * TauCeti.airyBi z - TauCeti.airyAi z =
      2 * (3 : ℂ) ^ (-4 / 3 : ℂ) * z * regularizedHGFun 0 {(4 / 3 : ℂ)} (z ^ 3 / 9) := by
    rw [TauCeti.airyAi_def, TauCeti.airyBi_def]
    linear_combination regularizedHGFun 0 {(2 / 3 : ℂ)} (z ^ 3 / 9) * h1 +
      z * regularizedHGFun 0 {(4 / 3 : ℂ)} (z ^ 3 / 9) * h2
  rw [hcomb, airyG_def]
  linear_combination Gamma (4 / 3 : ℂ) * z * regularizedHGFun 0 {(4 / 3 : ℂ)} (z ^ 3 / 9) * h3.symm

/-- `airyF` is differentiable on `ℂ`. -/
@[fun_prop]
theorem differentiable_airyF : Differentiable ℂ airyF := by
  rw [show airyF = fun z ↦ ((3 : ℂ) ^ (2 / 3 : ℂ) * Gamma (2 / 3 : ℂ) / 2) *
      (TauCeti.airyAi z + (3 : ℂ) ^ (-1 / 2 : ℂ) * TauCeti.airyBi z)
    from funext airyF_eq_mul_airyAi_add_airyBi]
  fun_prop

/-- `airyG` is differentiable on `ℂ`. -/
@[fun_prop]
theorem differentiable_airyG : Differentiable ℂ airyG := by
  rw [show airyG = fun z ↦ ((3 : ℂ) ^ (4 / 3 : ℂ) * Gamma (4 / 3 : ℂ) / 2) *
      ((3 : ℂ) ^ (-1 / 2 : ℂ) * TauCeti.airyBi z - TauCeti.airyAi z)
    from funext airyG_eq_mul_airyBi_sub_airyAi]
  fun_prop

/-- `airyF` is complex-analytic at every `z : ℂ`. -/
@[fun_prop]
theorem analyticAt_airyF (z : ℂ) : AnalyticAt ℂ airyF z :=
  (differentiable_airyF.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)

/-- `airyG` is complex-analytic at every `z : ℂ`. -/
@[fun_prop]
theorem analyticAt_airyG (z : ℂ) : AnalyticAt ℂ airyG z :=
  (differentiable_airyG.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)

/-- Evaluation of `airyF` at the origin: `airyF 0 = 1`. -/
@[simp]
theorem airyF_zero : airyF 0 = 1 := by
  have hG2 : Gamma (2 / 3 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  rw [airyF_def]; simp [hG2]

/-- Evaluation of `airyG` at the origin: `airyG 0 = 0`. -/
@[simp]
theorem airyG_zero : airyG 0 = 0 := by rw [airyG_def]; simp

@[simp]
theorem deriv_airyF_zero : deriv airyF 0 = 0 := by
  have hd : HasDerivAt (fun z : ℂ ↦ regularizedHGFun 0 {(2 / 3 : ℂ)} (z ^ 3 / 9)) 0 0 := by
    simpa [Function.comp_def] using
      (Complex.hasDerivAt_regularizedHGFun_zero_singleton (2 / 3 : ℂ) ((0 : ℂ) ^ 3 / 9)).comp 0
        ((hasDerivAt_pow 3 (0 : ℂ)).div_const (9 : ℂ))
  rw [show airyF = fun z ↦ Gamma (2 / 3 : ℂ) * regularizedHGFun 0 {(2 / 3 : ℂ)} (z ^ 3 / 9)
    from funext airyF_def]
  simpa using (hd.const_mul (Gamma (2 / 3 : ℂ))).deriv

@[simp]
theorem deriv_airyG_zero : deriv airyG 0 = 1 := by
  have hG4 : Gamma (4 / 3 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hd1 : HasDerivAt (fun z : ℂ ↦ regularizedHGFun 0 {(4 / 3 : ℂ)} (z ^ 3 / 9)) 0 0 := by
    simpa [Function.comp_def] using
      (Complex.hasDerivAt_regularizedHGFun_zero_singleton (4 / 3 : ℂ) ((0 : ℂ) ^ 3 / 9)).comp 0
        ((hasDerivAt_pow 3 (0 : ℂ)).div_const (9 : ℂ))
  rw [show airyG = fun z ↦ Gamma (4 / 3 : ℂ) * (z * regularizedHGFun 0 {(4 / 3 : ℂ)} (z ^ 3 / 9))
    from funext fun z ↦ by rw [airyG_def]; ring]
  simpa [hG4] using (((hasDerivAt_id' (0 : ℂ)).fun_mul hd1).const_mul (Gamma (4 / 3 : ℂ))).deriv

private lemma differentiable_deriv_airyAi_and_Bi :
    Differentiable ℂ (deriv TauCeti.airyAi) ∧ Differentiable ℂ (deriv TauCeti.airyBi) := by
  have hAux : ∀ c : ℂ, Differentiable ℂ
      (fun u : ℂ ↦ Complex.regularizedHGFun 0 {c} (u ^ 3 / 9)) := fun c u ↦
    (Complex.analyticAt_regularizedHGFun_zero _).differentiableAt.comp u (by fun_prop)
  refine ⟨?_, ?_⟩
  · rw [funext TauCeti.deriv_airyAi]; intro w
    have := hAux (5 / 3) w; have := hAux (1 / 3) w; fun_prop
  · rw [funext TauCeti.deriv_airyBi]; intro w
    have := hAux (5 / 3) w; have := hAux (1 / 3) w; fun_prop

private lemma deriv_airyF_eq (w : ℂ) :
    deriv airyF w = ((3 : ℂ) ^ (2 / 3 : ℂ) * Gamma (2 / 3 : ℂ) / 2) *
      (deriv TauCeti.airyAi w + (3 : ℂ) ^ (-1 / 2 : ℂ) * deriv TauCeti.airyBi w) := by
  rw [show airyF = fun u ↦ ((3 : ℂ) ^ (2 / 3 : ℂ) * Gamma (2 / 3 : ℂ) / 2) *
      (TauCeti.airyAi u + (3 : ℂ) ^ (-1 / 2 : ℂ) * TauCeti.airyBi u)
    from funext airyF_eq_mul_airyAi_add_airyBi]
  exact (((TauCeti.differentiable_airyAi w).hasDerivAt.fun_add
    ((TauCeti.differentiable_airyBi w).hasDerivAt.const_mul
      ((3 : ℂ) ^ (-1 / 2 : ℂ)))).const_mul _).deriv

private lemma deriv_airyG_eq (w : ℂ) :
    deriv airyG w = ((3 : ℂ) ^ (4 / 3 : ℂ) * Gamma (4 / 3 : ℂ) / 2) *
      ((3 : ℂ) ^ (-1 / 2 : ℂ) * deriv TauCeti.airyBi w - deriv TauCeti.airyAi w) := by
  rw [show airyG = fun u ↦ ((3 : ℂ) ^ (4 / 3 : ℂ) * Gamma (4 / 3 : ℂ) / 2) *
      ((3 : ℂ) ^ (-1 / 2 : ℂ) * TauCeti.airyBi u - TauCeti.airyAi u)
    from funext airyG_eq_mul_airyBi_sub_airyAi]
  exact ((((TauCeti.differentiable_airyBi w).hasDerivAt.const_mul
      ((3 : ℂ) ^ (-1 / 2 : ℂ))).fun_sub
    (TauCeti.differentiable_airyAi w).hasDerivAt).const_mul _).deriv

/-- **Complex Airy ODE for `airyF`**: `f''(z) = z * f(z)` for every `z : ℂ`. -/
theorem deriv_deriv_airyF (z : ℂ) : deriv (deriv airyF) z = z * airyF z := by
  obtain ⟨hdAi, hdBi⟩ := differentiable_deriv_airyAi_and_Bi
  rw [funext deriv_airyF_eq]
  have hd2 := (((hdAi z).hasDerivAt.fun_add
    ((hdBi z).hasDerivAt.const_mul ((3 : ℂ) ^ (-1 / 2 : ℂ)))).const_mul
    ((3 : ℂ) ^ (2 / 3 : ℂ) * Gamma (2 / 3 : ℂ) / 2)).deriv
  rw [hd2, TauCeti.deriv_deriv_airyAi, TauCeti.deriv_deriv_airyBi, airyF_eq_mul_airyAi_add_airyBi]
  ring

/-- **Complex Airy ODE for `airyG`**: `g''(z) = z * g(z)` for every `z : ℂ`. -/
theorem deriv_deriv_airyG (z : ℂ) : deriv (deriv airyG) z = z * airyG z := by
  obtain ⟨hdAi, hdBi⟩ := differentiable_deriv_airyAi_and_Bi
  rw [funext deriv_airyG_eq]
  have hd2 := ((((hdBi z).hasDerivAt.const_mul ((3 : ℂ) ^ (-1 / 2 : ℂ))).fun_sub
    (hdAi z).hasDerivAt).const_mul
    ((3 : ℂ) ^ (4 / 3 : ℂ) * Gamma (4 / 3 : ℂ) / 2)).deriv
  rw [hd2, TauCeti.deriv_deriv_airyAi, TauCeti.deriv_deriv_airyBi, airyG_eq_mul_airyBi_sub_airyAi]
  ring

private lemma airy_prod_step (a : ℂ) (n : ℕ) :
    (9 : ℂ) ^ n * (n ! : ℂ) * (∏ k ∈ Finset.range n, (a / 3 + k)) =
      ∏ k ∈ Finset.range n, ((3 * (k : ℂ) + 3) * (3 * (k : ℂ) + a)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.factorial_succ, Finset.prod_range_succ, Finset.prod_range_succ]; push_cast
    calc _ = ((9 : ℂ) ^ n * (n ! : ℂ) * ∏ k ∈ Finset.range n, (a / 3 + k)) *
            ((3 * (n : ℂ) + 3) * (3 * (n : ℂ) + a)) := by ring
      _ = _ := by rw [ih]

private lemma airyCoeff_R_three_mul (n : ℕ) :
    airyCoeff 1 0 (3 * n) =
      (∏ k ∈ Finset.range n, ((3 * (k : ℂ) + 3) * (3 * (k : ℂ) + 2)))⁻¹ ∧
    airyCoeff 1 0 (3 * n + 1) = 0 ∧ airyCoeff 1 0 (3 * n + 2) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨ih0, ih1, ih2⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [show 3 * (n + 1) = 3 * n + 3 by omega, airyCoeff_succ_add_two, ih0,
        Finset.prod_range_succ]; push_cast; rw [mul_inv, div_eq_mul_inv]
    · rw [show 3 * (n + 1) + 1 = (3 * n + 1) + 3 by omega, airyCoeff_succ_add_two, ih1, zero_div]
    · rw [show 3 * (n + 1) + 2 = (3 * n + 2) + 3 by omega, airyCoeff_succ_add_two, ih2, zero_div]

private lemma airyCoeff_G_three_mul (n : ℕ) :
    airyCoeff 0 1 (3 * n) = 0 ∧
    airyCoeff 0 1 (3 * n + 1) =
      (∏ k ∈ Finset.range n, ((3 * (k : ℂ) + 4) * (3 * (k : ℂ) + 3)))⁻¹ ∧
    airyCoeff 0 1 (3 * n + 2) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨ih0, ih1, ih2⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [show 3 * (n + 1) = 3 * n + 3 by omega, airyCoeff_succ_add_two, ih0, zero_div]
    · rw [show 3 * (n + 1) + 1 = (3 * n + 1) + 3 by omega, airyCoeff_succ_add_two, ih1,
        Finset.prod_range_succ]; push_cast; rw [mul_inv, div_eq_mul_inv]; ring
    · rw [show 3 * (n + 1) + 2 = (3 * n + 2) + 3 by omega, airyCoeff_succ_add_two, ih2, zero_div]

private lemma gamma_pos_add_nat_eq_prod {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Gamma ((b : ℂ) + n) = (∏ k ∈ Finset.range n, ((b : ℂ) + k)) * Gamma (b : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Nat.cast_succ, ← add_assoc, Gamma_add_one _ (fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [add_re, ofReal_re, natCast_re, zero_re] at hre
      linarith [hb, Nat.cast_nonneg (α := ℝ) n]), ih]
    ring

private lemma prod_pos_add_nat_ne_zero {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (∏ k ∈ Finset.range n, ((b : ℂ) + k)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro k _ h0
  have hre := congrArg Complex.re h0
  simp only [add_re, ofReal_re, natCast_re, zero_re] at hre
  linarith [hb, Nat.cast_nonneg (α := ℝ) k]

/-- Maclaurin series of `airyF` matching `\label{eq:OurAiryAi}`:
`f(z) = ∑' n, z^(3n) / ∏_{k < n} (3k + 3)(3k + 2)`. -/
theorem hasSum_airyF_triple (z : ℂ) :
    HasSum (fun n : ℕ ↦
      z ^ (3 * n) / ∏ k ∈ Finset.range n, ((3 * (k : ℂ) + 3) * (3 * (k : ℂ) + 2))) (airyF z) := by
  have hs := (hasSum_regularizedHGFun (a := 0) (b := {(2 / 3 : ℂ)}) (by simp) (z ^ 3 / 9)).mul_left
    (Gamma (2 / 3 : ℂ))
  rw [← airyF_def] at hs
  refine hs.congr_fun fun n ↦ ?_
  have hG : Gamma ((2 / 3 : ℂ) + n) =
      (∏ k ∈ Finset.range n, ((2 / 3 : ℂ) + k)) * Gamma (2 / 3 : ℂ) := by
    simpa using gamma_pos_add_nat_eq_prod (by norm_num : (0 : ℝ) < 2 / 3) n
  have hG2 : Gamma (2 / 3 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hprod_ne : (∏ k ∈ Finset.range n, ((2 / 3 : ℂ) + k)) ≠ 0 := by
    have h := prod_pos_add_nat_ne_zero (by norm_num : (0 : ℝ) < 2 / 3) n
    push_cast at h; exact h
  simp only [regularizedHGFunCoeff_zero_singleton, hG]
  rw [← airy_prod_step 2 n, div_pow, ← pow_mul, mul_comm 3 n]
  field_simp [hG2, hprod_ne, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

/-- Full Maclaurin power series of `airyF` in terms of `airyCoeff 1 0`. -/
theorem hasSum_airyF (z : ℂ) :
    HasSum (fun n : ℕ ↦ airyCoeff 1 0 n * z ^ n) (airyF z) := by
  have hinj : Function.Injective (fun n : ℕ ↦ 3 * n) := fun a b h ↦ by
    have : 3 * a = 3 * b := h; omega
  rw [← hinj.hasSum_iff]
  · refine (hasSum_airyF_triple z).congr_fun fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [(airyCoeff_R_three_mul n).1, div_eq_mul_inv, mul_comm]
  · intro m hm
    have h0 : m % 3 ≠ 0 := fun h ↦ hm ⟨m / 3, by simp only; omega⟩
    have hmod : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hmod with h1 | h2
    · rw [show m = 3 * (m / 3) + 1 by omega, (airyCoeff_R_three_mul (m / 3)).2.1, zero_mul]
    · rw [show m = 3 * (m / 3) + 2 by omega, (airyCoeff_R_three_mul (m / 3)).2.2, zero_mul]

/-- Maclaurin series of `airyG` matching `\label{eq:OurAiryBi}`:
`g(z) = ∑' n, z^(3n+1) / ∏_{k < n} (3k + 4)(3k + 3)`. -/
theorem hasSum_airyG_triple (z : ℂ) :
    HasSum (fun n : ℕ ↦
      z ^ (3 * n + 1) / ∏ k ∈ Finset.range n, ((3 * (k : ℂ) + 4) * (3 * (k : ℂ) + 3)))
      (airyG z) := by
  have hs := (hasSum_regularizedHGFun (a := 0) (b := {(4 / 3 : ℂ)}) (by simp) (z ^ 3 / 9)).mul_left
    (Gamma (4 / 3 : ℂ) * z)
  rw [← airyG_def] at hs
  refine hs.congr_fun fun n ↦ ?_
  have hG : Gamma ((4 / 3 : ℂ) + n) =
      (∏ k ∈ Finset.range n, ((4 / 3 : ℂ) + k)) * Gamma (4 / 3 : ℂ) := by
    simpa using gamma_pos_add_nat_eq_prod (by norm_num : (0 : ℝ) < 4 / 3) n
  have hG4 : Gamma (4 / 3 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hprod_ne : (∏ k ∈ Finset.range n, ((4 / 3 : ℂ) + k)) ≠ 0 := by
    have h := prod_pos_add_nat_ne_zero (by norm_num : (0 : ℝ) < 4 / 3) n
    push_cast at h; exact h
  simp only [regularizedHGFunCoeff_zero_singleton, hG]
  have hp4 : ∏ k ∈ Finset.range n, (3 * (k : ℂ) + 3) * (3 * (k : ℂ) + 4) =
      ∏ k ∈ Finset.range n, (3 * (k : ℂ) + 4) * (3 * (k : ℂ) + 3) :=
    Finset.prod_congr rfl fun k _ ↦ mul_comm _ _
  rw [← hp4, ← airy_prod_step 4 n, div_pow, pow_succ, ← pow_mul, mul_comm 3 n]
  field_simp [hG4, hprod_ne, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

/-- Full Maclaurin power series of `airyG` in terms of `airyCoeff 0 1`. -/
theorem hasSum_airyG (z : ℂ) :
    HasSum (fun n : ℕ ↦ airyCoeff 0 1 n * z ^ n) (airyG z) := by
  have hinj : Function.Injective (fun n : ℕ ↦ 3 * n + 1) := fun a b h ↦ by
    have : 3 * a + 1 = 3 * b + 1 := h; omega
  rw [← hinj.hasSum_iff]
  · refine (hasSum_airyG_triple z).congr_fun fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [(airyCoeff_G_three_mul n).2.1, div_eq_mul_inv, mul_comm]
  · intro m hm
    have h1 : m % 3 ≠ 1 := fun h ↦ hm ⟨m / 3, by simp only; omega⟩
    have hmod : m % 3 = 0 ∨ m % 3 = 2 := by omega
    rcases hmod with h0 | h2
    · rw [show m = 3 * (m / 3) by omega, (airyCoeff_G_three_mul (m / 3)).1, zero_mul]
    · rw [show m = 3 * (m / 3) + 2 by omega, (airyCoeff_G_three_mul (m / 3)).2.2, zero_mul]

/-! ### Comparison at `(μ, ν, λ) = (0, 0, -1)` and non-reducibility to Airy functions -/

/-- Simplified three-term recurrence `\label{eq:RecurrenceRelationsRVsimpl}` at
`(μ, ν, λ) = (0, 0, -1)`. -/
theorem rvCoeff_zero_zero_neg_one_rec (a₀ a₂ : ℂ) (n : ℕ) :
    rvCoeff 0 0 (-1) a₀ a₂ (n + 3) =
      rvCoeff 0 0 (-1) a₀ a₂ n / (((n : ℂ) + 3) * ((n : ℂ) + 1)) := by
  rw [rvCoeff_succ_add_two]; ring

/-- Vanishing of every `z^{3m+1}` coefficient of `rvCoeff 0 0 (-1) a₀ a₂`, contrasting with
`airyCoeff_three_mul_add_two_eq_zero`. -/
theorem rvCoeff_three_mul_add_one_eq_zero (a₀ a₂ : ℂ) (m : ℕ) :
    rvCoeff 0 0 (-1) a₀ a₂ (3 * m + 1) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) + 1 = (3 * m + 1) + 3 by omega, rvCoeff_zero_zero_neg_one_rec, ih,
      zero_div]

private lemma rvCoeff_R_neg_one_mod3 (m : ℕ) :
    rvCoeff 0 0 (-1) 1 0 (3 * m + 1) = 0 ∧ rvCoeff 0 0 (-1) 1 0 (3 * m + 2) = 0 := by
  refine ⟨rvCoeff_three_mul_add_one_eq_zero 1 0 m, ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) + 2 = (3 * m + 2) + 3 by omega, rvCoeff_zero_zero_neg_one_rec, ih,
      zero_div]

private lemma rvCoeff_V_neg_one_mod3 (m : ℕ) :
    rvCoeff 0 0 (-1) 0 1 (3 * m) = 0 ∧ rvCoeff 0 0 (-1) 0 1 (3 * m + 1) = 0 := by
  refine ⟨?_, rvCoeff_three_mul_add_one_eq_zero 0 1 m⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 3 by omega, rvCoeff_zero_zero_neg_one_rec, ih, zero_div]

/-- $C_3$ rotational invariance of `R(z, 0, 0, -1)`:
`R(ω z, 0, 0, -1) = R(z, 0, 0, -1)` whenever `ω ^ 3 = 1`. -/
theorem rvR_c3_symm {ω : ℂ} (hω : ω ^ 3 = 1) (z : ℂ) :
    rvR (ω * z) 0 0 (-1) = rvR z 0 0 (-1) := by
  rw [rvR_def, rvR_def]
  refine (hasSum_rvSeries 0 0 (-1) 1 0 (ω * z)).unique
    ((hasSum_rvSeries 0 0 (-1) 1 0 z).congr_fun fun n ↦ ?_)
  have hmod : rvCoeff 0 0 (-1) 1 0 n * ω ^ n = rvCoeff 0 0 (-1) 1 0 n := by
    have hc : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hc with h0 | h1 | h2
    · rw [show n = 3 * (n / 3) by omega, pow_mul, hω, one_pow, mul_one]
    · rw [show n = 3 * (n / 3) + 1 by omega, (rvCoeff_R_neg_one_mod3 (n / 3)).1, zero_mul]
    · rw [show n = 3 * (n / 3) + 2 by omega, (rvCoeff_R_neg_one_mod3 (n / 3)).2, zero_mul]
  rw [mul_pow]; calc rvCoeff 0 0 (-1) 1 0 n * (ω ^ n * z ^ n)
      = (rvCoeff 0 0 (-1) 1 0 n * ω ^ n) * z ^ n := by ring
    _ = rvCoeff 0 0 (-1) 1 0 n * z ^ n := by rw [hmod]

/-- $C_3$ rotational equivariance of `V(z, 0, 0, -1)`:
`V(ω z, 0, 0, -1) = ω ^ 2 * V(z, 0, 0, -1)` whenever `ω ^ 3 = 1`. -/
theorem rvV_c3_symm {ω : ℂ} (hω : ω ^ 3 = 1) (z : ℂ) :
    rvV (ω * z) 0 0 (-1) = ω ^ 2 * rvV z 0 0 (-1) := by
  rw [rvV_def, rvV_def]
  refine (hasSum_rvSeries 0 0 (-1) 0 1 (ω * z)).unique
    (((hasSum_rvSeries 0 0 (-1) 0 1 z).mul_left (ω ^ 2)).congr_fun fun n ↦ ?_)
  have hmod : rvCoeff 0 0 (-1) 0 1 n * ω ^ n = ω ^ 2 * rvCoeff 0 0 (-1) 0 1 n := by
    have hc : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hc with h0 | h1 | h2
    · rw [show n = 3 * (n / 3) by omega, (rvCoeff_V_neg_one_mod3 (n / 3)).1, zero_mul, mul_zero]
    · rw [show n = 3 * (n / 3) + 1 by omega, (rvCoeff_V_neg_one_mod3 (n / 3)).2, zero_mul,
        mul_zero]
    · rw [show n = 3 * (n / 3) + 2 by omega, pow_add, pow_mul, hω, one_pow, one_mul, mul_comm]
  rw [mul_pow]; calc rvCoeff 0 0 (-1) 0 1 n * (ω ^ n * z ^ n)
      = (rvCoeff 0 0 (-1) 0 1 n * ω ^ n) * z ^ n := by ring
    _ = (ω ^ 2 * rvCoeff 0 0 (-1) 0 1 n) * z ^ n := by rw [hmod]
    _ = ω ^ 2 * (rvCoeff 0 0 (-1) 0 1 n * z ^ n) := by ring

private lemma deriv_deriv_deriv_airyF_zero :
    deriv (deriv (deriv airyF)) 0 = 1 := by
  rw [show deriv (deriv airyF) = fun z ↦ z * airyF z from funext deriv_deriv_airyF]
  simpa using ((hasDerivAt_id' (0 : ℂ)).fun_mul (differentiable_airyF 0).hasDerivAt).deriv

private lemma deriv_deriv_deriv_rvR_zero_zero_neg_one :
    deriv (deriv (deriv (fun z ↦ rvR z 0 0 (-1)))) 0 = 2 := by
  have hd1 : deriv (fun z ↦ rvR z 0 0 (-1)) = fun z ↦ z * rvDerivDivZ 0 0 (-1) 1 0 z :=
    funext fun z ↦ by simpa only [rvR_def] using deriv_rvSeries_eq_mul_rvDerivDivZ 0 0 (-1) 1 0 z
  have hd2 : deriv (deriv (fun z ↦ rvR z 0 0 (-1))) = fun z ↦
      rvDerivDivZ 0 0 (-1) 1 0 z + z * deriv (rvDerivDivZ 0 0 (-1) 1 0) z := by
    ext z; rw [hd1]
    simpa [one_mul] using
      ((hasDerivAt_id' z).fun_mul (differentiable_rvDerivDivZ 0 0 (-1) 1 0 z).hasDerivAt).deriv
  have hdd : Differentiable ℂ (deriv (rvDerivDivZ 0 0 (-1) 1 0)) := by
    have hfun : deriv (rvDerivDivZ 0 0 (-1) 1 0) = fun z ↦
        -((0 * z + 0) * rvDerivDivZ 0 0 (-1) 1 0 z + (-1) * rvSeries 0 0 (-1) 1 0 z) := by
      ext z; linear_combination rvDerivDivZ_ode 0 0 (-1) 1 0 z
    rw [hfun]; fun_prop
  rw [hd2]
  have h3 := ((differentiable_rvDerivDivZ 0 0 (-1) 1 0 0).hasDerivAt.fun_add
    ((hasDerivAt_id' (0 : ℂ)).fun_mul (hdd 0).hasDerivAt)).deriv
  rw [h3]; simp; norm_num

/-- `rvR · 0 0 (-1)` does not lie in the `ℂ`-linear span of `{airyF, airyG}`. -/
theorem rvR_not_in_span_airyFG :
    ¬ ∃ c₁ c₂ : ℂ, ∀ z : ℂ, rvR z 0 0 (-1) = c₁ * airyF z + c₂ * airyG z := by
  rintro ⟨c₁, c₂, h⟩
  have hc1 : c₁ = 1 := by simpa using (h 0).symm
  have hd1 : deriv (fun z ↦ rvR z 0 0 (-1)) =
      fun z ↦ c₁ * deriv airyF z + c₂ * deriv airyG z := by
    ext z; rw [funext h]
    exact (((differentiable_airyF z).hasDerivAt.const_mul c₁).add
      ((differentiable_airyG z).hasDerivAt.const_mul c₂)).deriv
  have hc2 : c₂ = 0 := by simpa using (congrFun hd1 0).symm
  subst hc1 hc2
  have hR_eq : (fun z ↦ rvR z 0 0 (-1)) = airyF := funext fun z ↦ by simpa using h z
  have h3 := congrArg (fun f : ℂ → ℂ ↦ deriv (deriv (deriv f)) 0) hR_eq
  rw [deriv_deriv_deriv_rvR_zero_zero_neg_one, deriv_deriv_deriv_airyF_zero] at h3
  norm_num at h3

/-- `rvV · 0 0 (-1)` does not lie in the `ℂ`-linear span of `{airyF, airyG}`. -/
theorem rvV_not_in_span_airyFG :
    ¬ ∃ c₁ c₂ : ℂ, ∀ z : ℂ, rvV z 0 0 (-1) = c₁ * airyF z + c₂ * airyG z := by
  rintro ⟨c₁, c₂, h⟩
  have hd1 : deriv (fun z ↦ rvV z 0 0 (-1)) =
      fun z ↦ c₁ * deriv airyF z + c₂ * deriv airyG z := by
    ext z; rw [funext h]
    exact (((differentiable_airyF z).hasDerivAt.const_mul c₁).add
      ((differentiable_airyG z).hasDerivAt.const_mul c₂)).deriv
  obtain ⟨hdAi, hdBi⟩ := differentiable_deriv_airyAi_and_Bi
  have hdf : Differentiable ℂ (deriv airyF) := by rw [funext deriv_airyF_eq]; fun_prop
  have hdg : Differentiable ℂ (deriv airyG) := by rw [funext deriv_airyG_eq]; fun_prop
  have h20 : deriv (deriv (fun z ↦ rvV z 0 0 (-1))) 0 =
      c₁ * deriv (deriv airyF) 0 + c₂ * deriv (deriv airyG) 0 := by
    rw [hd1]
    exact (((hdf 0).hasDerivAt.const_mul c₁).add ((hdg 0).hasDerivAt.const_mul c₂)).deriv
  rw [deriv_deriv_rvV_zero, deriv_deriv_airyF, deriv_deriv_airyG] at h20
  norm_num at h20

private lemma not_in_span_airy_of_not_in_span_airyFG {f : ℂ → ℂ}
    (hf : ¬ ∃ c₁ c₂ : ℂ, ∀ z : ℂ, f z = c₁ * airyF z + c₂ * airyG z) :
    ¬ ∃ c₁ c₂ : ℂ, ∀ z : ℂ, f z = c₁ * TauCeti.airyAi z + c₂ * TauCeti.airyBi z := by
  rintro ⟨c₁, c₂, h⟩
  apply hf
  refine ⟨c₁ * ((3 : ℂ) ^ (-2 / 3 : ℂ) / Gamma (2 / 3 : ℂ)) +
      c₂ * ((3 : ℂ) ^ (-1 / 6 : ℂ) / Gamma (2 / 3 : ℂ)),
    -(c₁ * ((3 : ℂ) ^ (-4 / 3 : ℂ) / Gamma (4 / 3 : ℂ))) +
      c₂ * ((3 : ℂ) ^ (-5 / 6 : ℂ) / Gamma (4 / 3 : ℂ)), fun z ↦ ?_⟩
  rw [h z, airyAi_eq_mul_airyF_sub_mul_airyG, airyBi_eq_mul_airyF_add_mul_airyG]; ring

/-- `rvR · 0 0 (-1)` does not lie in the `ℂ`-linear span of `{TauCeti.airyAi, TauCeti.airyBi}`. -/
theorem rvR_not_in_span_airy :
    ¬ ∃ c₁ c₂ : ℂ, ∀ z : ℂ,
      rvR z 0 0 (-1) = c₁ * TauCeti.airyAi z + c₂ * TauCeti.airyBi z :=
  not_in_span_airy_of_not_in_span_airyFG rvR_not_in_span_airyFG

/-- `rvV · 0 0 (-1)` does not lie in the `ℂ`-linear span of `{TauCeti.airyAi, TauCeti.airyBi}`. -/
theorem rvV_not_in_span_airy :
    ¬ ∃ c₁ c₂ : ℂ, ∀ z : ℂ,
      rvV z 0 0 (-1) = c₁ * TauCeti.airyAi z + c₂ * TauCeti.airyBi z :=
  not_in_span_airy_of_not_in_span_airyFG rvV_not_in_span_airyFG


/-! ## Non-reducibility of derivatives of $R$ and $V$ to Airy functions -/

private lemma deriv_airyG_eq_hypergeom (z : ℂ) :
    deriv airyG z = ((3 : ℂ) ^ (4 / 3 : ℂ) * Gamma (4 / 3 : ℂ) / 2) *
      ((3 : ℂ) ^ (-1 / 2 : ℂ) * deriv TauCeti.airyBi z - deriv TauCeti.airyAi z) := by
  rw [show airyG = fun w ↦ ((3 : ℂ) ^ (4 / 3 : ℂ) * Gamma (4 / 3 : ℂ) / 2) *
      ((3 : ℂ) ^ (-1 / 2 : ℂ) * TauCeti.airyBi w - TauCeti.airyAi w)
    from funext airyG_eq_mul_airyBi_sub_airyAi]
  exact ((((TauCeti.differentiable_airyBi z).hasDerivAt.const_mul ((3 : ℂ) ^ (-1 / 2 : ℂ))).fun_sub
    (TauCeti.differentiable_airyAi z).hasDerivAt).const_mul _).deriv
private lemma differentiable_deriv_airyG : Differentiable ℂ (deriv airyG) := by
  have hAux : ∀ c : ℂ, Differentiable ℂ (fun u : ℂ ↦ regularizedHGFun 0 {c} (u ^ 3 / 9)) :=
    fun c u ↦
      (analyticAt_regularizedHGFun_zero _).differentiableAt.comp u (by fun_prop)
  have hAi : Differentiable ℂ (deriv TauCeti.airyAi) := by
    rw [funext TauCeti.deriv_airyAi]; intro w; have := hAux (5 / 3) w; have := hAux (1 / 3) w
    fun_prop
  have hBi : Differentiable ℂ (deriv TauCeti.airyBi) := by
    rw [funext TauCeti.deriv_airyBi]; intro w; have := hAux (5 / 3) w; have := hAux (1 / 3) w
    fun_prop
  rw [funext deriv_airyG_eq_hypergeom]; fun_prop
private lemma deriv_rvSeries_second_deriv_eq (μ ν lam a₀ a₂ z : ℂ) :
    deriv (deriv (rvSeries μ ν lam a₀ a₂)) z =
      rvDerivDivZ μ ν lam a₀ a₂ z + z * deriv (rvDerivDivZ μ ν lam a₀ a₂) z := by
  rw [show deriv (rvSeries μ ν lam a₀ a₂) = fun w ↦ w * rvDerivDivZ μ ν lam a₀ a₂ w from
    funext (deriv_rvSeries_eq_mul_rvDerivDivZ μ ν lam a₀ a₂)]
  simpa [one_mul] using
    ((hasDerivAt_id' z).fun_mul (differentiable_rvDerivDivZ μ ν lam a₀ a₂ z).hasDerivAt).deriv
private lemma deriv_rvDerivDivZ_neg_one (a₀ a₂ : ℂ) :
    deriv (rvDerivDivZ 0 0 (-1) a₀ a₂) = fun z ↦ rvSeries 0 0 (-1) a₀ a₂ z := by
  ext z
  by_cases hz : z = 0
  · subst hz; simp
  · have hode := deriv_deriv_rvSeries_eq_zero 0 0 (-1) a₀ a₂ z
    rw [deriv_rvSeries_second_deriv_eq, deriv_rvSeries_eq_mul_rvDerivDivZ] at hode
    have h1 : z ^ 2 * (deriv (rvDerivDivZ 0 0 (-1) a₀ a₂) z - rvSeries 0 0 (-1) a₀ a₂ z) = 0 := by
      linear_combination hode
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hz))
private lemma not_in_span_airy_of_not_in_span_airyFG_deriv {f : ℂ → ℂ}
    (hf : ¬ ∃ c₁ c₂ : ℂ, ∀ z : ℂ, f z = c₁ * airyF z + c₂ * airyG z) :
    ¬ ∃ c₁ c₂ : ℂ, ∀ z : ℂ, f z = c₁ * TauCeti.airyAi z + c₂ * TauCeti.airyBi z := by
  rintro ⟨c₁, c₂, h⟩; apply hf
  refine ⟨c₁ * ((3 : ℂ) ^ (-2 / 3 : ℂ) / Gamma (2 / 3 : ℂ)) +
      c₂ * ((3 : ℂ) ^ (-1 / 6 : ℂ) / Gamma (2 / 3 : ℂ)),
    -(c₁ * ((3 : ℂ) ^ (-4 / 3 : ℂ) / Gamma (4 / 3 : ℂ))) +
      c₂ * ((3 : ℂ) ^ (-5 / 6 : ℂ) / Gamma (4 / 3 : ℂ)), fun z ↦ ?_⟩
  rw [h z, airyAi_eq_mul_airyF_sub_mul_airyG, airyBi_eq_mul_airyF_add_mul_airyG]; ring
/-- The derivative `z ↦ deriv (fun w ↦ rvR w 0 0 (-1)) z` does not lie in the `ℂ`-linear span of
`{airyF, airyG}` (`manuscript.tex`, Section III.C). -/
theorem deriv_rvR_not_in_span_airyFG :
    ¬ ∃ c₁ c₂ : ℂ, ∀ z : ℂ,
      deriv (fun w ↦ rvR w 0 0 (-1)) z = c₁ * airyF z + c₂ * airyG z := by
  rintro ⟨c₁, c₂, h⟩
  have hc1 : c₁ = 0 := by simpa using (h 0).symm
  subst hc1
  have hfun : deriv (fun w ↦ rvR w 0 0 (-1)) = fun z ↦ c₂ * airyG z :=
    funext fun z ↦ by simpa using h z
  have hd2_0 : deriv (deriv (fun w ↦ rvR w 0 0 (-1))) 0 = c₂ * deriv airyG 0 := by
    rw [hfun]; exact ((differentiable_airyG 0).hasDerivAt.const_mul c₂).deriv
  have hc2 : c₂ = 0 := by
    rw [deriv_deriv_rvR_zero, deriv_airyG_zero, mul_one] at hd2_0; exact hd2_0.symm
  subst hc2
  have h3 := congrArg (fun f : ℂ → ℂ ↦ deriv (deriv f) 0)
    (show deriv (fun w ↦ rvR w 0 0 (-1)) = 0 from funext fun z ↦ by simp [h z])
  have hd2 : deriv (deriv (fun z ↦ rvR z 0 0 (-1))) = fun z ↦
      rvDerivDivZ 0 0 (-1) 1 0 z + z * rvSeries 0 0 (-1) 1 0 z := funext fun z ↦ by
    simpa only [rvR_def, deriv_rvDerivDivZ_neg_one] using
    deriv_rvSeries_second_deriv_eq 0 0 (-1) 1 0 z
  have hd3 : deriv (deriv (deriv (fun w ↦ rvR w 0 0 (-1)))) 0 = 2 := by
    rw [hd2, ((differentiable_rvDerivDivZ 0 0 (-1) 1 0 0).hasDerivAt.fun_add
      ((hasDerivAt_id' (0 : ℂ)).fun_mul (differentiable_rvSeries 0 0 (-1) 1 0 0).hasDerivAt)).deriv]
    simp; norm_num
  change deriv (deriv (deriv (fun w ↦ rvR w 0 0 (-1)))) 0 = deriv (deriv (0 : ℂ → ℂ)) 0 at h3
  rw [hd3] at h3; simp at h3
/-- The derivative `z ↦ deriv (fun w ↦ rvV w 0 0 (-1)) z` does not lie in the `ℂ`-linear span of
`{airyF, airyG}` (`manuscript.tex`, Section III.C). -/
theorem deriv_rvV_not_in_span_airyFG :
    ¬ ∃ c₁ c₂ : ℂ, ∀ z : ℂ,
      deriv (fun w ↦ rvV w 0 0 (-1)) z = c₁ * airyF z + c₂ * airyG z := by
  rintro ⟨c₁, c₂, h⟩
  have hc1 : c₁ = 0 := by simpa using (h 0).symm
  subst hc1
  have hfun : deriv (fun w ↦ rvV w 0 0 (-1)) = fun z ↦ c₂ * airyG z :=
    funext fun z ↦ by simpa using h z
  have hd2_0 : deriv (deriv (fun w ↦ rvV w 0 0 (-1))) 0 = c₂ * deriv airyG 0 := by
    rw [hfun]; exact ((differentiable_airyG 0).hasDerivAt.const_mul c₂).deriv
  have hc2 : c₂ = 2 := by
    rw [deriv_deriv_rvV_zero, deriv_airyG_zero, mul_one] at hd2_0; exact hd2_0.symm
  subst hc2
  have hd3_rhs : deriv (deriv (deriv (fun w ↦ rvV w 0 0 (-1)))) =
      fun z ↦ (2 : ℂ) * (z * airyG z) := funext fun z ↦ by
    rw [show deriv (deriv (fun w ↦ rvV w 0 0 (-1))) = fun w ↦ (2 : ℂ) * deriv airyG w from
      funext fun w ↦ by rw [hfun]; exact ((differentiable_airyG w).hasDerivAt.const_mul 2).deriv,
      ((differentiable_deriv_airyG z).hasDerivAt.const_mul 2).deriv, deriv_deriv_airyG]
  have hd4_rhs : deriv (deriv (deriv (deriv (fun w ↦ rvV w 0 0 (-1))))) =
      fun z ↦ (2 : ℂ) * (airyG z + z * deriv airyG z) := funext fun z ↦ by
    rw [hd3_rhs]; simpa [one_mul] using
      (((hasDerivAt_id' z).fun_mul (differentiable_airyG z).hasDerivAt).const_mul 2).deriv
  have hd5_rhs : deriv (deriv (deriv (deriv (deriv (fun w ↦ rvV w 0 0 (-1)))))) 0 = 4 := by
    rw [hd4_rhs, (((differentiable_airyG 0).hasDerivAt.fun_add ((hasDerivAt_id' (0 : ℂ)).fun_mul
      (differentiable_deriv_airyG 0).hasDerivAt)).const_mul 2).deriv]
    simp [deriv_airyG_zero]; norm_num
  have hds : Differentiable ℂ (deriv (rvSeries 0 0 (-1) 0 1)) := by
    rw [show deriv (rvSeries 0 0 (-1) 0 1) = fun z ↦ z * rvDerivDivZ 0 0 (-1) 0 1 z from
      funext (deriv_rvSeries_eq_mul_rvDerivDivZ 0 0 (-1) 0 1)]; fun_prop
  have hd2s : Differentiable ℂ (deriv (deriv (rvSeries 0 0 (-1) 0 1))) := by
    rw [show deriv (deriv (rvSeries 0 0 (-1) 0 1)) = fun z ↦
      rvDerivDivZ 0 0 (-1) 0 1 z + z * deriv (rvDerivDivZ 0 0 (-1) 0 1) z from
      funext (deriv_rvSeries_second_deriv_eq 0 0 (-1) 0 1), deriv_rvDerivDivZ_neg_one]; fun_prop
  have hd3_V : deriv (deriv (deriv (fun w ↦ rvV w 0 0 (-1)))) =
      fun z ↦ (2 : ℂ) * rvSeries 0 0 (-1) 0 1 z + z * deriv (rvSeries 0 0 (-1) 0 1) z :=
    funext fun z ↦ by
      rw [show deriv (deriv (fun w ↦ rvV w 0 0 (-1))) = fun w ↦
          rvDerivDivZ 0 0 (-1) 0 1 w + w * rvSeries 0 0 (-1) 0 1 w from funext fun w ↦ by
        simpa only [rvV_def, deriv_rvDerivDivZ_neg_one] using
          deriv_rvSeries_second_deriv_eq 0 0 (-1) 0 1 w,
        ((differentiable_rvDerivDivZ 0 0 (-1) 0 1 z).hasDerivAt.fun_add
          ((hasDerivAt_id' z).fun_mul (differentiable_rvSeries 0 0 (-1) 0 1 z).hasDerivAt)).deriv,
        deriv_rvDerivDivZ_neg_one]; ring
  have hd4_V : deriv (deriv (deriv (deriv (fun w ↦ rvV w 0 0 (-1))))) = fun z ↦
      (3 : ℂ) * deriv (rvSeries 0 0 (-1) 0 1) z + z * deriv (deriv (rvSeries 0 0 (-1) 0 1)) z :=
    funext fun z ↦ by
      rw [hd3_V, (((differentiable_rvSeries 0 0 (-1) 0 1 z).hasDerivAt.const_mul 2).fun_add
        ((hasDerivAt_id' z).fun_mul (hds z).hasDerivAt)).deriv]; ring
  have hd5_lhs : deriv (deriv (deriv (deriv (deriv (fun w ↦ rvV w 0 0 (-1)))))) 0 = 8 := by
    rw [hd4_V, (((hds 0).hasDerivAt.const_mul 3).fun_add
      ((hasDerivAt_id' (0 : ℂ)).fun_mul (hd2s 0).hasDerivAt)).deriv]; simp; norm_num
  rw [hd5_lhs] at hd5_rhs; norm_num at hd5_rhs
/-- The derivative `z ↦ deriv (fun w ↦ rvR w 0 0 (-1)) z` does not lie in the `ℂ`-linear span of
`{TauCeti.airyAi, TauCeti.airyBi}` (`manuscript.tex`, Sec. III.C). -/
theorem deriv_rvR_not_in_span_airy : ¬ ∃ c₁ c₂ : ℂ, ∀ z : ℂ,
    deriv (fun w ↦ rvR w 0 0 (-1)) z = c₁ * TauCeti.airyAi z + c₂ * TauCeti.airyBi z :=
  not_in_span_airy_of_not_in_span_airyFG_deriv deriv_rvR_not_in_span_airyFG
/-- The derivative `z ↦ deriv (fun w ↦ rvV w 0 0 (-1)) z` does not lie in the `ℂ`-linear span of
`{TauCeti.airyAi, TauCeti.airyBi}` (`manuscript.tex`, Sec. III.C). -/
theorem deriv_rvV_not_in_span_airy : ¬ ∃ c₁ c₂ : ℂ, ∀ z : ℂ,
    deriv (fun w ↦ rvV w 0 0 (-1)) z = c₁ * TauCeti.airyAi z + c₂ * TauCeti.airyBi z :=
  not_in_span_airy_of_not_in_span_airyFG_deriv deriv_rvV_not_in_span_airyFG


end Papers.arxiv_2409_04595

end
