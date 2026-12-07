module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seewoo Lee, "Algebraic proof of modular
   form inequalities for optimal sphere packings", arXiv:2406.14659,
   https://arxiv.org/abs/2406.14659v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14659.Dim8Inequalities
public import Papers.arxiv_2406_14659.ExtremalDepthTwo
public import Papers.arxiv_2406_14659.JacobiThetaIdentities
public import Papers.arxiv_2406_14659.PositiveQuasiModular

/-!
# `24`-Dimensional Easy and Hard Modular Form Inequalities (`\varphi`, `\psi_S`, `F`, `G`)

Formalizes Sections 6.1 and 6.2, Appendix B.5, and Eqs. (7) and (8)
of Theorem 1.2 of `arXiv:2406.14659v4`: `\varphi`, `\psi_S`, `F = -\Delta^2 \varphi`,
`G = -\Delta^2 \psi_S`, `\mathcal{L}_{1, 0}`, `\mathcal{L}_{2, 0}`, Lemma B.4 (`lem_F16identity`),
the leading `q`-expansion of `F`, Lemma 6.1 (`lem_serrederF16`), Corollary 6.2 (`cor_F16pos`),
Proposition 6.4 (`prop_d24limit`), the second-order Serre ODEs `d24ssf` and `d24ssg` and `L_{2, 14}`
action, Proposition 6.5 (`prop_d24decrease`), and `d24ineq1new`, `d24ineq1`, `d24ineq2new`, and
`d24ineq2`.
-/

public section

open UpperHalfPlane hiding I σ
open Real Complex Filter Topology Asymptotics ArithmeticFunction Derivative
open scoped MatrixGroups ModularForm Manifold

namespace Papers.arxiv_2406_14659

/-! ### 1. Definitions and Quasimodular Memberships -/

private lemma isImagAxisPos_ofReal_smul {F : ℍ → ℂ} (hF : IsImagAxisPos F) {c : ℝ} (hc : 0 < c) :
    IsImagAxisPos ((c : ℂ) • F) := fun t ht ↦
  let ⟨x, hx, hxp⟩ := (hF.const_smul hc) t ht; ⟨x, hx, by simpa [Complex.real_smul] using hxp⟩

private lemma mdiff_qm {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ} {A : ℍ → ℂ}
    (h : A ∈ ModularForm.quasiModularSubmodule Γ w s) : MDiff A :=
  mdifferentiable_of_mem_quasiModularSubmodule h

private lemma analyticAt_top {w : ℤ} {s : ℕ} {A : ℍ → ℂ}
    (h : A ∈ ModularForm.quasiModularSubmodule ⊤ w s) : AnalyticAt ℂ (cuspFunction 1 A) 0 :=
  analyticAt_cuspFunction_of_mem_quasiModularSubmodule (by trivial) h

/-- Quasimodular rational function `\varphi` in weight `16` divided by `\Delta^2`. -/
@[nolint defsWithUnderscore]
noncomputable def varphi_d24 (z : ℍ) : ℂ :=
  -(49 * EisensteinSeries.E2 z ^ 2 * ModularForm.E₄ z ^ 3 -
    25 * EisensteinSeries.E2 z ^ 2 * ModularForm.E₆ z ^ 2 -
    48 * EisensteinSeries.E2 z * ModularForm.E₄ z ^ 2 * ModularForm.E₆ z -
    25 * ModularForm.E₄ z ^ 4 + 49 * ModularForm.E₄ z * ModularForm.E₆ z ^ 2) /
    ModularForm.discriminant z ^ 2
theorem varphi_d24_def : varphi_d24 = fun z : ℍ ↦
    -(49 * EisensteinSeries.E2 z ^ 2 * ModularForm.E₄ z ^ 3 -
      25 * EisensteinSeries.E2 z ^ 2 * ModularForm.E₆ z ^ 2 -
      48 * EisensteinSeries.E2 z * ModularForm.E₄ z ^ 2 * ModularForm.E₆ z -
      25 * ModularForm.E₄ z ^ 4 + 49 * ModularForm.E₄ z * ModularForm.E₆ z ^ 2) /
      ModularForm.discriminant z ^ 2 := (rfl)
@[simp] theorem varphi_d24_apply (z : ℍ) : varphi_d24 z =
    -(49 * EisensteinSeries.E2 z ^ 2 * ModularForm.E₄ z ^ 3 -
      25 * EisensteinSeries.E2 z ^ 2 * ModularForm.E₆ z ^ 2 -
      48 * EisensteinSeries.E2 z * ModularForm.E₄ z ^ 2 * ModularForm.E₆ z -
      25 * ModularForm.E₄ z ^ 4 + 49 * ModularForm.E₄ z * ModularForm.E₆ z ^ 2) /
      ModularForm.discriminant z ^ 2 := (rfl)

/-- Level-`2` modular function `\psi_S = -\Theta_2^{20} (2\Theta_2^8 + 7\Theta_2^4 \Theta_4^4 +
7\Theta_4^8) / \Delta^2`. -/
@[nolint defsWithUnderscore]
noncomputable def psiS_d24 (z : ℍ) : ℂ :=
  -(theta2 z ^ 20 * (2 * theta2 z ^ 8 + 7 * theta2 z ^ 4 * theta4 z ^ 4 + 7 * theta4 z ^ 8)) /
    ModularForm.discriminant z ^ 2
theorem psiS_d24_def : psiS_d24 = fun z : ℍ ↦
    -(theta2 z ^ 20 * (2 * theta2 z ^ 8 + 7 * theta2 z ^ 4 * theta4 z ^ 4 + 7 * theta4 z ^ 8)) /
      ModularForm.discriminant z ^ 2 := (rfl)
@[simp] theorem psiS_d24_apply (z : ℍ) : psiS_d24 z =
    -(theta2 z ^ 20 * (2 * theta2 z ^ 8 + 7 * theta2 z ^ 4 * theta4 z ^ 4 + 7 * theta4 z ^ 8)) /
      ModularForm.discriminant z ^ 2 := (rfl)

/-- Weight-`16`, depth-`2` quasimodular numerator `F = -\Delta^2 \varphi`. -/
@[nolint defsWithUnderscore]
noncomputable def F_d24 : ℍ → ℂ :=
  (49 : ℂ) • (EisensteinSeries.E2 ^ 2 * (ModularForm.E₄ : ℍ → ℂ) ^ 3) -
    (25 : ℂ) • (EisensteinSeries.E2 ^ 2 * (ModularForm.E₆ : ℍ → ℂ) ^ 2) -
    (48 : ℂ) • (EisensteinSeries.E2 * (ModularForm.E₄ : ℍ → ℂ) ^ 2 * (ModularForm.E₆ : ℍ → ℂ)) -
    (25 : ℂ) • (ModularForm.E₄ : ℍ → ℂ) ^ 4 +
    (49 : ℂ) • ((ModularForm.E₄ : ℍ → ℂ) * (ModularForm.E₆ : ℍ → ℂ) ^ 2)
theorem F_d24_def : F_d24 =
    (49 : ℂ) • (EisensteinSeries.E2 ^ 2 * (ModularForm.E₄ : ℍ → ℂ) ^ 3) -
      (25 : ℂ) • (EisensteinSeries.E2 ^ 2 * (ModularForm.E₆ : ℍ → ℂ) ^ 2) -
      (48 : ℂ) • (EisensteinSeries.E2 * (ModularForm.E₄ : ℍ → ℂ) ^ 2 * (ModularForm.E₆ : ℍ → ℂ)) -
      (25 : ℂ) • (ModularForm.E₄ : ℍ → ℂ) ^ 4 +
      (49 : ℂ) • ((ModularForm.E₄ : ℍ → ℂ) * (ModularForm.E₆ : ℍ → ℂ) ^ 2) := (rfl)
@[simp] theorem F_d24_apply (z : ℍ) : F_d24 z =
    49 * (EisensteinSeries.E2 z ^ 2 * ModularForm.E₄ z ^ 3) -
      25 * (EisensteinSeries.E2 z ^ 2 * ModularForm.E₆ z ^ 2) -
      48 * (EisensteinSeries.E2 z * ModularForm.E₄ z ^ 2 * ModularForm.E₆ z) -
      25 * ModularForm.E₄ z ^ 4 + 49 * (ModularForm.E₄ z * ModularForm.E₆ z ^ 2) := (rfl)

/-- Level-`\Gamma(2)` weight-`14` form `G = H_2^5 (2 H_2^2 + 7 H_2 H_4 + 7 H_4^2)`. -/
@[nolint defsWithUnderscore]
noncomputable def G_d24 : ℍ → ℂ :=
  H2 ^ 5 * ((2 : ℂ) • H2 ^ 2 + (7 : ℂ) • (H2 * H4) + (7 : ℂ) • H4 ^ 2)
theorem G_d24_def :
    G_d24 = H2 ^ 5 * ((2 : ℂ) • H2 ^ 2 + (7 : ℂ) • (H2 * H4) + (7 : ℂ) • H4 ^ 2) := (rfl)
@[simp] theorem G_d24_apply (z : ℍ) :
    G_d24 z = H2 z ^ 5 * (2 * H2 z ^ 2 + 7 * (H2 z * H4 z) + 7 * H4 z ^ 2) := (rfl)

/-- Weight-`32` Wronskian `\mathcal{L}_{1, 0} = D F \cdot G - F \cdot D G`. -/
@[nolint defsWithUnderscore]
noncomputable def L10_d24 : ℍ → ℂ := D F_d24 * G_d24 - F_d24 * D G_d24
theorem L10_d24_def : L10_d24 = D F_d24 * G_d24 - F_d24 * D G_d24 := (rfl)
@[simp] theorem L10_d24_apply (z : ℍ) : L10_d24 z = D F_d24 z * G_d24 z - F_d24 z * D G_d24 z :=
  (rfl)

/-- Weight-`34` Serre derivative `\mathcal{L}_{2, 0} = \partial_{30} \mathcal{L}_{1, 0}`. -/
@[nolint defsWithUnderscore]
noncomputable def L20_d24 : ℍ → ℂ := serreDerivative 30 L10_d24
theorem L20_d24_def : L20_d24 = serreDerivative 30 L10_d24 := (rfl)
@[simp] theorem L20_d24_apply (z : ℍ) : L20_d24 z = serreDerivative 30 L10_d24 z := (rfl)

/-- Discriminant normalization `F(z) = -\Delta(z)^2 \varphi(z)`. -/
theorem F_d24_eq_neg_discriminant_sq_mul_varphi_d24 (z : ℍ) :
    F_d24 z = -ModularForm.discriminant z ^ 2 * varphi_d24 z := by
  rw [varphi_d24_apply, F_d24_apply]; field_simp [ModularForm.discriminant_ne_zero z]

/-- Quotient expression `\varphi(z) = -F(z) / \Delta(z)^2`. -/
theorem varphi_d24_eq_neg_F_d24_div_discriminant_sq (z : ℍ) :
    varphi_d24 z = -F_d24 z / ModularForm.discriminant z ^ 2 := by
  rw [F_d24_eq_neg_discriminant_sq_mul_varphi_d24]; field_simp [ModularForm.discriminant_ne_zero z]

/-- Discriminant normalization `G(z) = -\Delta(z)^2 \psi_S(z)`. -/
theorem G_d24_eq_neg_discriminant_sq_mul_psiS_d24 (z : ℍ) :
    G_d24 z = -ModularForm.discriminant z ^ 2 * psiS_d24 z := by
  rw [psiS_d24_apply, G_d24_apply, H2_def, H4_def]; field_simp [ModularForm.discriminant_ne_zero z]

/-- Quotient expression `\psi_S(z) = -G(z) / \Delta(z)^2`. -/
theorem psiS_d24_eq_neg_G_d24_div_discriminant_sq (z : ℍ) :
    psiS_d24 z = -G_d24 z / ModularForm.discriminant z ^ 2 := by
  rw [G_d24_eq_neg_discriminant_sq_mul_psiS_d24]; field_simp [ModularForm.discriminant_ne_zero z]

/-- Algebraic decomposition `F = 2 \cdot 7^2 \cdot 12^5 (X_{8, 1}^2 - \Delta X_{4, 2})`. -/
theorem lem_F16identity :
    F_d24 = ((2 * 7 ^ 2 * 12 ^ 5 : ℕ) : ℂ) • (X8_1 ^ 2 - ModularForm.discriminant * X4_2) := by
  ext z; simp only [F_d24_apply, Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply,
    X8_1_apply, X4_2_apply, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, smul_eq_mul]
  push_cast; ring

private lemma X4_2_X6_1_X8_1_discriminant_mem :
    X4_2 ∈ ModularForm.quasiModularSubmodule ⊤ 4 2 ∧
    X6_1 ∈ ModularForm.quasiModularSubmodule ⊤ 6 1 ∧
    X8_1 ∈ ModularForm.quasiModularSubmodule ⊤ 8 1 ∧
    (ModularForm.discriminant : ℍ → ℂ) ∈ ModularForm.quasiModularSubmodule ⊤ 12 0 :=
  ⟨(isCompletelyPosQuasiModular_iff.mp lem_lowpos.1.2).1,
    (isCompletelyPosQuasiModular_iff.mp lem_lowpos.2.1.2).1,
    (isCompletelyPosQuasiModular_iff.mp lem_lowpos.2.2.2).1,
    (isPosQuasiModular_iff.mp discriminant_posQuasiModular_not_completelyPos.1).1⟩

/-- Membership `F \in \QM_{16}^2(\mathrm{SL}_2(\mathbb{Z}))`. -/
theorem F_d24_mem_quasiModularSubmodule : F_d24 ∈ ModularForm.quasiModularSubmodule ⊤ 16 2 := by
  obtain ⟨h4, _, h8, hΔ⟩ := X4_2_X6_1_X8_1_discriminant_mem
  rw [lem_F16identity]; refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
  · simpa [pow_two] using ModularForm.mul_mem_quasiModularSubmodule h8 h8
  · simpa using ModularForm.mul_mem_quasiModularSubmodule hΔ h4

/-- Membership `G \in \QM_{14}^0(\Gamma(2))`. -/
theorem G_d24_mem_quasiModularSubmodule :
    G_d24 ∈ ModularForm.quasiModularSubmodule (CongruenceSubgroup.Gamma 2) 14 0 := by
  have h2 := H2_mem_quasiModularSubmodule; have h4 := H4_mem_quasiModularSubmodule
  have h2_2 := pow_two H2 ▸ ModularForm.mul_mem_quasiModularSubmodule h2 h2
  have h2_4 := (show (4 : ℕ) = 2 + 2 from rfl) ▸ pow_add H2 2 2 ▸
    ModularForm.mul_mem_quasiModularSubmodule h2_2 h2_2
  have h2_5 := pow_succ H2 4 ▸ ModularForm.mul_mem_quasiModularSubmodule h2_4 h2
  have h4_2 := pow_two H4 ▸ ModularForm.mul_mem_quasiModularSubmodule h4 h4
  rw [G_d24_def]; exact ModularForm.mul_mem_quasiModularSubmodule h2_5 (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ h2_2)
      (Submodule.smul_mem _ _ (ModularForm.mul_mem_quasiModularSubmodule h2 h4)))
    (Submodule.smul_mem _ _ h4_2))

/-- Serre Wronskian form `\mathcal{L}_{1, 0} = (\partial_{14} F) G - F (\partial_{14} G)`. -/
theorem L10_d24_eq_serreDerivative :
    L10_d24 = serreDerivative 14 F_d24 * G_d24 - F_d24 * serreDerivative 14 G_d24 := by
  rw [L10_d24_def, wronskian_eq_serreDerivative 14]

/-- Membership `\mathcal{L}_{1, 0} \in \QM_{32}^2(\Gamma(2))`. -/
theorem L10_d24_mem_quasiModularSubmodule :
    L10_d24 ∈ ModularForm.quasiModularSubmodule (CongruenceSubgroup.Gamma 2) 32 2 := by
  have hle : CongruenceSubgroup.Gamma 2 ≤ ⊤ := le_top
  have hSF : serreDerivative 14 F_d24 ∈ ModularForm.quasiModularSubmodule ⊤ 18 2 := by
    have h := ModularForm.serreDerivative_mem_quasiModularSubmodule F_d24_mem_quasiModularSubmodule
    rwa [show ((16 : ℤ) : ℂ) - (((2 : ℕ) : ℤ) : ℂ) = 14 by norm_num,
      show (16 : ℤ) + 2 = 18 by norm_num] at h
  have hSG : serreDerivative 14 G_d24 ∈
      ModularForm.quasiModularSubmodule (CongruenceSubgroup.Gamma 2) 16 0 := by
    have h := ModularForm.serreDerivative_mem_quasiModularSubmodule G_d24_mem_quasiModularSubmodule
    rwa [show ((14 : ℤ) : ℂ) - (((0 : ℕ) : ℤ) : ℂ) = 14 by norm_num,
      show (14 : ℤ) + 2 = 16 by norm_num] at h
  rw [L10_d24_eq_serreDerivative]; exact Submodule.sub_mem _
    (ModularForm.mul_mem_quasiModularSubmodule
      (quasiModularSubmodule_antitone hle 18 2 hSF) G_d24_mem_quasiModularSubmodule)
    (ModularForm.mul_mem_quasiModularSubmodule
      (quasiModularSubmodule_antitone hle 16 2 F_d24_mem_quasiModularSubmodule) hSG)

/-- Membership `\mathcal{L}_{2, 0} \in \QM_{34}^2(\Gamma(2))`. -/
theorem L20_d24_mem_quasiModularSubmodule :
    L20_d24 ∈ ModularForm.quasiModularSubmodule (CongruenceSubgroup.Gamma 2) 34 2 := by
  rw [L20_d24_def]
  have h := ModularForm.serreDerivative_mem_quasiModularSubmodule L10_d24_mem_quasiModularSubmodule
  rwa [show ((32 : ℤ) : ℂ) - (((2 : ℕ) : ℤ) : ℂ) = 30 by norm_num,
    show (32 : ℤ) + 2 = 34 by norm_num] at h

/-- Positivity of `G` along the positive imaginary axis (`G(it) > 0`). -/
theorem isImagAxisPos_G_d24 : IsImagAxisPos G_d24 := by
  rw [G_d24_def, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, show (7 : ℂ) = ((7 : ℝ) : ℂ) by norm_num]
  exact (isImagAxisPos_H2.pow 5).mul
    (((isImagAxisPos_ofReal_smul (isImagAxisPos_H2.pow 2) (by positivity)).add
      (isImagAxisPos_ofReal_smul (isImagAxisPos_H2.mul isImagAxisPos_H4) (by positivity))).add
      (isImagAxisPos_ofReal_smul (isImagAxisPos_H4.pow 2) (by positivity)))

/-- Positivity of `-\psi_S` along the positive imaginary axis (`\psi_S(it) < 0`). -/
theorem isImagAxisPos_neg_psiS_d24 : IsImagAxisPos (-psiS_d24) := by
  rw [show -psiS_d24 = G_d24 / ModularForm.discriminant ^ 2 by
    ext z; rw [Pi.neg_apply, Pi.div_apply, Pi.pow_apply, psiS_d24_eq_neg_G_d24_div_discriminant_sq]
    ring]
  exact isImagAxisPos_G_d24.div (isImagAxisPos_discriminant.pow 2)

/-! ### 2. Leading `q`-Expansion, Lemma 6.1, Corollary 6.2, and Easy Inequality -/

private lemma qExpansion_mul_coeffs_of_coeff_zero {A B : ℍ → ℂ}
    (hA : AnalyticAt ℂ (cuspFunction 1 A) 0) (hB : AnalyticAt ℂ (cuspFunction 1 B) 0)
    (hA0 : (qExpansion 1 A).coeff 0 = 0) (hB0 : (qExpansion 1 B).coeff 0 = 0) :
    (qExpansion 1 (A * B)).coeff 0 = 0 ∧ (qExpansion 1 (A * B)).coeff 1 = 0 ∧
    (qExpansion 1 (A * B)).coeff 2 = (qExpansion 1 A).coeff 1 * (qExpansion 1 B).coeff 1 ∧
    (qExpansion 1 (A * B)).coeff 3 = (qExpansion 1 A).coeff 1 * (qExpansion 1 B).coeff 2 +
      (qExpansion 1 A).coeff 2 * (qExpansion 1 B).coeff 1 ∧
    (qExpansion 1 (A * B)).coeff 4 = (qExpansion 1 A).coeff 1 * (qExpansion 1 B).coeff 3 +
      (qExpansion 1 A).coeff 2 * (qExpansion 1 B).coeff 2 +
      (qExpansion 1 A).coeff 3 * (qExpansion 1 B).coeff 1 := by
  rw [UpperHalfPlane.qExpansion_mul hA hB]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, hA0, hB0,
        zero_mul, mul_zero, zero_add, add_zero]

/-- Leading `q`-expansion `X_{8, 1}^2 - \Delta X_{4, 2} = 150 (q^3 + 38 q^4 + O(q^5))`. -/
theorem qExpansion_X8_1_sq_sub_discriminant_mul_X4_2_coeffs :
    (∀ m < 3, (qExpansion 1 (X8_1 ^ 2 - ModularForm.discriminant * X4_2)).coeff m = 0) ∧
      (qExpansion 1 (X8_1 ^ 2 - ModularForm.discriminant * X4_2)).coeff 3 = 150 ∧
      (qExpansion 1 (X8_1 ^ 2 - ModularForm.discriminant * X4_2)).coeff 4 = 150 * 38 := by
  obtain ⟨h4, _, h8, hΔ⟩ := X4_2_X6_1_X8_1_discriminant_mem
  have han8_sq := analyticAt_top (pow_two X8_1 ▸ ModularForm.mul_mem_quasiModularSubmodule h8 h8)
  have hanΔ4 := analyticAt_top (ModularForm.mul_mem_quasiModularSubmodule hΔ h4)
  have c8 := X8_1_eq_neg_deriv_E6.2.2; have c4 := X4_2_eq_neg_deriv_E2.2.2
  set f8 := qExpansion 1 X8_1; set f4 := qExpansion 1 X4_2
  have h8_1 : f8.coeff 1 = 1 := by rw [c8 0, show sigma 5 1 = 1 by decide]; norm_num
  have h8_2 : f8.coeff 2 = 66 := by rw [c8 1, show sigma 5 2 = 33 by decide]; norm_num
  have h8_3 : f8.coeff 3 = 732 := by rw [c8 2, show sigma 5 3 = 244 by decide]; norm_num
  have h4_1 : f4.coeff 1 = 1 := by rw [c4 0, show sigma 1 1 = 1 by decide]; norm_num
  have h4_2 : f4.coeff 2 = 6 := by rw [c4 1, show sigma 1 2 = 3 by decide]; norm_num
  have h4_3 : f4.coeff 3 = 12 := by rw [c4 2, show sigma 1 3 = 4 by decide]; norm_num
  have hp1 := pow_two X8_1 ▸ qExpansion_mul_coeffs_of_coeff_zero (analyticAt_top h8)
    (analyticAt_top h8) X8_1_eq_neg_deriv_E6.2.1 X8_1_eq_neg_deriv_E6.2.1
  have hp2 := qExpansion_mul_coeffs_of_coeff_zero (analyticAt_top hΔ) (analyticAt_top h4)
    TauCeti.ModularForm.discriminant_qExpansion_coeff_zero X4_2_eq_neg_deriv_E2.2.1
  have hsub (n : ℕ) : (qExpansion 1 (X8_1 ^ 2 - ModularForm.discriminant * X4_2)).coeff n =
      (qExpansion 1 (X8_1 ^ 2)).coeff n -
        (qExpansion 1 (ModularForm.discriminant * X4_2)).coeff n := by
    rw [UpperHalfPlane.qExpansion_sub han8_sq hanΔ4, map_sub]
  refine ⟨fun m hm ↦ ?_, ?_, ?_⟩
  · interval_cases m
    · rw [hsub 0, hp1.1, hp2.1, sub_zero]
    · rw [hsub 1, hp1.2.1, hp2.2.1, sub_zero]
    · rw [hsub 2, hp1.2.2.1, hp2.2.2.1, h8_1, ModularForm.discriminant_qExpansion_coeff_one, h4_1]
      norm_num
  · rw [hsub 3, hp1.2.2.2.1, hp2.2.2.2.1, h8_1, h8_2, ModularForm.discriminant_qExpansion_coeff_one,
      TauCeti.ModularForm.discriminant_qExpansion_coeff_two, h4_1, h4_2]; norm_num
  · rw [hsub 4, hp1.2.2.2.2, hp2.2.2.2.2, h8_1, h8_2, h8_3,
      ModularForm.discriminant_qExpansion_coeff_one,
      TauCeti.ModularForm.discriminant_qExpansion_coeff_two,
      TauCeti.ModularForm.discriminant_qExpansion_coeff_three, h4_1, h4_2, h4_3]; norm_num

/-- Real Fourier coefficients and leading terms `F = 3657830400 q^3 + 138997555200 q^4 + O(q^5)`. -/
theorem qExpansion_F_d24_coeffs :
    (∀ n : ℕ, ((qExpansion 1 F_d24).coeff n).im = 0) ∧ (∀ m < 3, (qExpansion 1 F_d24).coeff m = 0) ∧
      (qExpansion 1 F_d24).coeff 3 = 3657830400 ∧ (qExpansion 1 F_d24).coeff 4 = 138997555200 := by
  obtain ⟨h4, _, _, hΔ⟩ := X4_2_X6_1_X8_1_discriminant_mem
  have h8_sq_cp : IsCompletelyPosQuasiModular ⊤ 16 2 (X8_1 ^ 2) := by
    simpa [pow_two] using lem_lowpos.2.2.2.mul (by trivial) lem_lowpos.2.2.2
  have h8_sq_mem := (isCompletelyPosQuasiModular_iff.mp h8_sq_cp).1
  have hΔ4_mem := ModularForm.mul_mem_quasiModularSubmodule hΔ h4
  have hcoeff (n : ℕ) : (qExpansion 1 F_d24).coeff n = ((2 * 7 ^ 2 * 12 ^ 5 : ℕ) : ℂ) *
      (qExpansion 1 (X8_1 ^ 2 - ModularForm.discriminant * X4_2)).coeff n := by
    rw [lem_F16identity, UpperHalfPlane.qExpansion_smul
      (analyticAt_top (Submodule.sub_mem _ h8_sq_mem hΔ4_mem)), PowerSeries.coeff_smul, smul_eq_mul]
  obtain ⟨hvan, hc3, hc4⟩ := qExpansion_X8_1_sq_sub_discriminant_mul_X4_2_coeffs
  refine ⟨fun n ↦ ?_, fun m hm ↦ by rw [hcoeff m, hvan m hm, mul_zero],
    by rw [hcoeff 3, hc3]; norm_num, by rw [hcoeff 4, hc4]; norm_num⟩
  have him8 :=
    ((hasNonnegFourierCoeffs_iff _).mp (isCompletelyPosQuasiModular_iff.mp h8_sq_cp).2 n).1
  have himΔ4 : ((qExpansion 1 (ModularForm.discriminant * X4_2)).coeff n).im = 0 := by
    rw [UpperHalfPlane.qExpansion_mul (analyticAt_top hΔ) (analyticAt_top h4),
      PowerSeries.coeff_mul, Complex.im_sum]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    obtain ⟨m, hm⟩ := TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast p.1
    rw [hm]; simp [((hasNonnegFourierCoeffs_iff _).mp
      (isCompletelyPosQuasiModular_iff.mp lem_lowpos.1.2).2 p.2).1]
  rw [hcoeff n, UpperHalfPlane.qExpansion_sub (analyticAt_top h8_sq_mem) (analyticAt_top hΔ4_mem),
    map_sub]; simp [him8, himΔ4]

private lemma serreDerivative_seven_X8_1 :
    serreDerivative 7 X8_1 = (5 / 12 : ℂ) • ((ModularForm.E₄ : ℍ → ℂ) * X6_1) := by
  have hode := sub_eq_zero.mp (oded1serre (w := 6) (le_refl 6) (dvd_refl 6))
  have hd1 := d1rec1 (w := 6) (le_refl 6) (dvd_refl 6)
  rw [show 6 + 2 = 8 from rfl, show ((6 : ℕ) : ℂ) + 1 = 7 by norm_num,
    show ((6 : ℕ) : ℂ) - 1 = 5 by norm_num, X_depth1_six_eq, X_depth1_eight_eq] at hd1
  have hs5 : serreDerivative 5 X6_1 = (7 / 12 : ℂ) • X8_1 := by rw [hd1, smul_smul]; norm_num
  rw [X_depth1_six_eq, iteratedSerreDerivative_two, show ((6 : ℕ) : ℂ) - 1 + 2 = 7 by norm_num,
    show ((6 : ℕ) : ℂ) - 1 = 5 by norm_num, hs5,
    serreDerivative_smul 7 _ (mdiff_qm X4_2_X6_1_X8_1_discriminant_mem.2.2.1),
    show (((6 : ℕ) : ℂ) ^ 2 - 1) / 144 = (35 / 144 : ℂ) by norm_num] at hode
  ext z; have hz := congrFun hode z; simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at hz ⊢
  linear_combination (12 / 7 : ℂ) * hz

private lemma serreDerivative_two_X4_2 : serreDerivative 2 X4_2 = (5 / 6 : ℂ) • X6_1 := by
  have hE4 : MDiff (ModularForm.E₄ : ℍ → ℂ) := ModularForm.E₄.holo'
  have h : serreDerivative 2 X4_2 = D X4_2 - (2 * 12⁻¹ : ℂ) • (EisensteinSeries.E2 * X4_2) := by
    ext z; simp [serreDerivative_apply, smul_eq_mul, mul_assoc]
  rw [h, X4_2_def, pow_two,
    normalizedDerivOfComplex_smul _ _ (hE4.sub (E2_mdifferentiable.mul E2_mdifferentiable)),
    normalizedDerivOfComplex_sub _ _ hE4 (E2_mdifferentiable.mul E2_mdifferentiable),
    normalizedDerivOfComplex_mul _ _ E2_mdifferentiable E2_mdifferentiable,
    normalizedDerivOfComplex_E₂, normalizedDerivOfComplex_E₄]
  ext z; simp [X6_1_apply, pow_two]; ring

/-- Normalized Serre-derivative identity `\partial_{14} (X_{8, 1}^2 - \Delta X_{4, 2}) =
5^2 \cdot 11 X_{6, 1} X_{12, 1}`. -/
theorem serreDerivative_fourteen_X8_1_sq_sub_discriminant_mul_X4_2 :
    serreDerivative 14 (X8_1 ^ 2 - ModularForm.discriminant * X4_2) =
      ((5 ^ 2 * 11 : ℕ) : ℂ) • (X6_1 * X_depth1 12) := by
  obtain ⟨h4, _, h8, hΔ⟩ := X4_2_X6_1_X8_1_discriminant_mem
  have hsq : serreDerivative 14 (X8_1 ^ 2) = (2 : ℂ) • (X8_1 * serreDerivative 7 X8_1) := by
    rw [show (14 : ℂ) = 7 + 7 by norm_num, pow_two,
      serreDerivative_mul 7 7 (mdiff_qm h8) (mdiff_qm h8)]; ext z; simp; ring
  have hΔ4 := serreDerivative_discriminant_mul 14 (mdiff_qm h4)
  rw [show (14 : ℂ) - 12 = 2 by norm_num, serreDerivative_two_X4_2] at hΔ4
  rw [serreDerivative_sub 14 ((mdiff_qm h8).pow 2) ((mdiff_qm hΔ).mul (mdiff_qm h4)), hsq,
    serreDerivative_seven_X8_1, hΔ4, X_depth1_twelve_eq]
  ext z; simp [X6_1_apply, X8_1_apply, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]; ring

/-- Weight-`14` Serre derivative `\partial_{14} F = 6706022400 X_{6, 1} X_{12, 1}`. -/
theorem serreDerivative_fourteen_F_d24 :
    serreDerivative 14 F_d24 = (6706022400 : ℂ) • (X6_1 * X_depth1 12) := by
  obtain ⟨h4, _, h8, hΔ⟩ := X4_2_X6_1_X8_1_discriminant_mem
  rw [lem_F16identity, serreDerivative_smul 14 _
    (((mdiff_qm h8).pow 2).sub ((mdiff_qm hΔ).mul (mdiff_qm h4))),
    serreDerivative_fourteen_X8_1_sq_sub_discriminant_mul_X4_2, smul_smul]; norm_num

/-- Formula and complete positivity of `\partial_{14} F`:
`\partial_{14} F = 6706022400 X_{6, 1} X_{12, 1} \in \QM_{18}^{2, ++}`. -/
theorem lem_serrederF16 :
    serreDerivative 14 F_d24 = (6706022400 : ℂ) • (X6_1 * X_depth1 12) ∧
      IsCompletelyPosQuasiModular ⊤ 18 2 (serreDerivative 14 F_d24) := by
  refine ⟨serreDerivative_fourteen_F_d24, ?_⟩
  have hprod : IsCompletelyPosQuasiModular ⊤ 18 2 (X6_1 * X_depth1 12) := by
    simpa using lem_lowpos.2.1.2.mul (by trivial) (cor_kkd1 (w := 12) ⟨6, rfl⟩ (by decide))
  have hscaled := hprod.const_smul (by trivial) (c := (6706022400 : ℝ)) (by positivity)
  rwa [show ((6706022400 : ℝ) : ℂ) = (6706022400 : ℂ) by norm_num,
    ← serreDerivative_fourteen_F_d24] at hscaled

/-- Positivity of `F` in `\QM_{16}^{2, +}(\mathrm{SL}_2(\mathbb{Z}))` (`F(it) > 0` for `t > 0`). -/
theorem cor_F16pos : IsPosQuasiModular ⊤ 16 2 F_d24 := by
  obtain ⟨hreal, hvan, hc3, _⟩ := qExpansion_F_d24_coeffs
  have hF := F_d24_mem_quasiModularSubmodule
  have hne : serreDerivative 14 F_d24 ≠ 0 := fun h0 ↦ by
    have hc := qExpansion_one_serreDerivative_coeff
      (periodic_one_of_mem_quasiModularSubmodule (by trivial) hF) (mdiff_qm hF)
      (isBoundedAtImInfty_of_mem_quasiModularSubmodule (by trivial) hF) 14 3
    rw [h0, UpperHalfPlane.qExpansion_zero, _root_.map_zero, hc3, Finset.sum_eq_zero fun m hm ↦ by
      rw [Finset.mem_Icc] at hm; rw [hvan (3 - m) (by omega), mul_zero]] at hc
    norm_num at hc
  have hserre_pos : IsImagAxisPos (serreDerivative ((14 : ℝ) : ℂ) F_d24) := by
    rw [show ((14 : ℝ) : ℂ) = 14 by norm_num]
    exact (isPosQuasiModular_iff.mp
      (lem_serrederF16.2.isPosQuasiModular_of_ne_zero (by trivial) hne)).2
  exact cor_serrepos_of_leading_coeff_pos (by trivial) hF hreal hvan (by rw [hc3]; norm_num)
    hserre_pos

/-- Positivity of `F` along the positive imaginary axis (`F(it) > 0`). -/
theorem isImagAxisPos_F_d24 : IsImagAxisPos F_d24 := (isPosQuasiModular_iff.mp cor_F16pos).2

/-- Positivity of `-\varphi` along the positive imaginary axis (`\varphi(it) < 0`). -/
theorem isImagAxisPos_neg_varphi_d24 : IsImagAxisPos (-varphi_d24) := by
  rw [show -varphi_d24 = F_d24 / ModularForm.discriminant ^ 2 by
    ext z
    rw [Pi.neg_apply, Pi.div_apply, Pi.pow_apply, varphi_d24_eq_neg_F_d24_div_discriminant_sq]
    ring]
  exact isImagAxisPos_F_d24.div (isImagAxisPos_discriminant.pow 2)

private lemma re_eq_neg_sq_mul_re_of_eq {A B : ℍ → ℂ} {t d : ℝ} (ht : 0 < t)
    (hd : ModularForm.discriminant (imagAxis t ht) = (d : ℂ))
    (hAB : A (imagAxis t ht) = -ModularForm.discriminant (imagAxis t ht) ^ 2 * B (imagAxis t ht)) :
    (A (imagAxis t ht)).re = -d ^ 2 * (B (imagAxis t ht)).re := by
  have h := congrArg Complex.re hAB
  rwa [hd, show -(d : ℂ) ^ 2 * B (imagAxis t ht) = ((-d ^ 2 : ℝ) : ℂ) * B (imagAxis t ht) by
    push_cast; ring, Complex.re_ofReal_mul] at h

/-- Normalized first `24`-dimensional inequality `0 < F(it) + (432 / \pi^2) G(it)` for `t > 0`. -/
theorem d24ineq1new {t : ℝ} (ht : 0 < t) :
    0 < (F_d24 (imagAxis t ht)).re + (432 / Real.pi ^ 2) * (G_d24 (imagAxis t ht)).re :=
  add_pos (isImagAxisPos_F_d24.re_pos t ht)
    (mul_pos (by positivity) (isImagAxisPos_G_d24.re_pos t ht))

/-- Reality and first `24`-dimensional inequality `\varphi(it) + (432 / \pi^2) \psi_S(it) < 0`
for all `t > 0`. -/
theorem d24ineq1 {t : ℝ} (ht : 0 < t) :
    (varphi_d24 (imagAxis t ht)).im = 0 ∧ (psiS_d24 (imagAxis t ht)).im = 0 ∧
      (varphi_d24 (imagAxis t ht)).re +
        (432 / Real.pi ^ 2) * (psiS_d24 (imagAxis t ht)).re < 0 := by
  have him_φ : (varphi_d24 (imagAxis t ht)).im = 0 := by
    have h := isImagAxisPos_neg_varphi_d24.im_eq_zero t ht
    rwa [Pi.neg_apply, Complex.neg_im, neg_eq_zero] at h
  have him_ψ : (psiS_d24 (imagAxis t ht)).im = 0 := by
    have h := isImagAxisPos_neg_psiS_d24.im_eq_zero t ht
    rwa [Pi.neg_apply, Complex.neg_im, neg_eq_zero] at h
  obtain ⟨d, hd_pos, hd_eq⟩ := isImagAxisPos_discriminant t ht; have h1 := d24ineq1new ht
  rw [re_eq_neg_sq_mul_re_of_eq ht hd_eq (F_d24_eq_neg_discriminant_sq_mul_varphi_d24 _),
    re_eq_neg_sq_mul_re_of_eq ht hd_eq (G_d24_eq_neg_discriminant_sq_mul_psiS_d24 _)] at h1
  exact ⟨him_φ, him_ψ, by nlinarith [sq_pos_of_pos hd_pos]⟩

/-! ### 3. `S`-Inversions and Quotient Limit as `t \to 0^+` (Proposition 6.4) -/

/-- Imaginary-axis `S`-inversion formula for `F`. -/
theorem F_d24_imagAxis_inv (t : ℝ) (ht : 0 < t) :
    F_d24 (imagAxis (1 / t) (one_div_pos.mpr ht)) = (t : ℂ) ^ 16 * F_d24 (imagAxis t ht) -
      (12 * (t : ℂ) ^ 15 / Real.pi) *
        (49 * EisensteinSeries.E2 (imagAxis t ht) * ModularForm.E₄ (imagAxis t ht) ^ 3 -
          25 * EisensteinSeries.E2 (imagAxis t ht) * ModularForm.E₆ (imagAxis t ht) ^ 2 -
          24 * ModularForm.E₄ (imagAxis t ht) ^ 2 * ModularForm.E₆ (imagAxis t ht)) +
      (36 * (t : ℂ) ^ 14 / (Real.pi : ℂ) ^ 2) *
        (49 * ModularForm.E₄ (imagAxis t ht) ^ 3 - 25 * ModularForm.E₆ (imagAxis t ht) ^ 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [F_d24_apply, F_d24_apply, E2_imagAxis_inv t ht, E4_imagAxis_inv t ht, E6_imagAxis_inv t ht]
  field_simp; ring

/-- Weight-`14` `S`-slash `G \mid_{14} S = -H_4^5 (7 H_2^2 + 7 H_2 H_4 + 2 H_4^2)`. -/
theorem G_d24_slash_S : (G_d24 ∣[(14 : ℤ)] ModularGroup.S) =
    -H4 ^ 5 * ((7 : ℂ) • H2 ^ 2 + (7 : ℂ) • (H2 * H4) + (2 : ℂ) • H4 ^ 2) := by
  ext z; have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
  have h2 := congrFun H2_slash_S z; have h4 := congrFun H4_slash_S z
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S, Pi.neg_apply,
    show (z : ℂ) ^ (-(2 : ℤ)) = ((z : ℂ) ^ 2)⁻¹ by rw [zpow_neg]; norm_cast] at h2 h4
  have hH2S : H2 (ModularGroup.S • z) = -H4 z * (z : ℂ) ^ 2 :=
    mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 2 hz0))
      (by rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hz0), mul_one, h2])
  have hH4S : H4 (ModularGroup.S • z) = -H2 z * (z : ℂ) ^ 2 :=
    mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 2 hz0))
      (by rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hz0), mul_one, h4])
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S, G_d24_apply, hH2S, hH4S,
    show (z : ℂ) ^ (-(14 : ℤ)) = ((z : ℂ) ^ 14)⁻¹ by rw [zpow_neg]; norm_cast]
  simp only [Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp; ring

/-- Imaginary-axis `S`-inversion formula for `G`. -/
theorem G_d24_imagAxis_inv (t : ℝ) (ht : 0 < t) :
    G_d24 (imagAxis (1 / t) (one_div_pos.mpr ht)) = (t : ℂ) ^ 14 * H4 (imagAxis t ht) ^ 5 *
      (2 * H4 (imagAxis t ht) ^ 2 + 7 * H4 (imagAxis t ht) * H2 (imagAxis t ht) +
        7 * H2 (imagAxis t ht) ^ 2) := by
  rw [G_d24_apply, H2_imagAxis_inv t ht, H4_imagAxis_inv t ht]; ring

private lemma tendsto_E2_E4_E6_H2_H4_imagAxis_atTop :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then EisensteinSeries.E2 (imagAxis t ht) else 0)
      atTop (𝓝 1) ∧
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then (ModularForm.E₄ (imagAxis t ht) : ℂ) else 0)
      atTop (𝓝 1) ∧
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then (ModularForm.E₆ (imagAxis t ht) : ℂ) else 0)
      atTop (𝓝 1) ∧
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then H2 (imagAxis t ht) else 0) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then H4 (imagAxis t ht) else 0) atTop (𝓝 1) := by
  have toAxis {A : ℍ → ℂ} {c : ℂ} (h : Tendsto A atImInfty (𝓝 c)) :
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then A (imagAxis t ht) else 0) atTop (𝓝 c) :=
    (h.comp tendsto_imagAxis_atImInfty).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; simp [ht])
  have hexp0 : Tendsto (fun z : ℍ ↦ Real.exp (-2 * Real.pi * z.im)) atImInfty (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) Filter.tendsto_comap)
  exact ⟨toAxis (by simpa using (isBigO_exp_E2_sub_one.trans_tendsto hexp0).add_const (1 : ℂ)),
    toAxis (by simpa using (isBigO_exp_E4_sub_one.trans_tendsto hexp0).add_const (1 : ℂ)),
    toAxis (by simpa using (isBigO_exp_E6_sub_one.trans_tendsto hexp0).add_const (1 : ℂ)),
    toAxis tendsto_H2_atImInfty, toAxis tendsto_H4_atImInfty⟩

/-- Complex-valued `t \to 0^+` quotient limit `\lim_{t \to 0^+} F(it) / G(it) = 432 / \pi^2`. -/
theorem prop_d24limit_complex :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then F_d24 (imagAxis t ht) / G_d24 (imagAxis t ht) else 0)
      (𝓝[>] 0) (𝓝 ((432 / Real.pi ^ 2 : ℝ) : ℂ)) := by
  obtain ⟨_, _, h8, hΔ⟩ := X4_2_X6_1_X8_1_discriminant_mem
  have hF_t2 := tendsto_pow_mul_cusp_quasiModular_atTop (by trivial)
    F_d24_mem_quasiModularSubmodule (qExpansion_F_d24_coeffs.2.1 0 (by decide)) 2
  have hΔ_t1 := tendsto_pow_mul_cusp_quasiModular_atTop (by trivial) hΔ
    TauCeti.ModularForm.discriminant_qExpansion_coeff_zero 1
  have h8_t1 := tendsto_pow_mul_cusp_quasiModular_atTop (by trivial) h8 X8_1_eq_neg_deriv_E6.2.1 1
  obtain ⟨hE2, hE4, hE6, hH2, hH4⟩ := tendsto_E2_E4_E6_H2_H4_imagAxis_atTop
  have hmid := ((hE2.mul hΔ_t1).const_mul (49 * 1728 : ℂ)).sub
    ((hE6.mul h8_t1).const_mul (24 * 1008 : ℂ))
  have hnum := (hF_t2.sub (hmid.const_mul (12 / (Real.pi : ℂ)))).add
    ((((hE4.pow 3).const_mul 49).sub ((hE6.pow 2).const_mul 25)).const_mul
      (36 / (Real.pi : ℂ) ^ 2))
  have hden := (hH4.pow 5).mul ((((hH4.pow 2).const_mul 2).add ((hH4.mul hH2).const_mul 7)).add
    ((hH2.pow 2).const_mul 7))
  have hquot_inv : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      F_d24 (imagAxis (1 / t) (one_div_pos.mpr ht)) /
        G_d24 (imagAxis (1 / t) (one_div_pos.mpr ht)) else 0)
      atTop (𝓝 ((432 / Real.pi ^ 2 : ℝ) : ℂ)) := by
    have hdiv := hnum.div hden (by norm_num)
    rw [show ((0 : ℂ) - 12 / (Real.pi : ℂ) * ((49 * 1728 : ℂ) * (1 * 0) - (24 * 1008 : ℂ) *
        (1 * 0)) + 36 / (Real.pi : ℂ) ^ 2 * (49 * 1 ^ 3 - 25 * 1 ^ 2)) /
        (1 ^ 5 * (2 * 1 ^ 2 + 7 * (1 * 0) + 7 * 0 ^ 2)) = ((432 / Real.pi ^ 2 : ℝ) : ℂ) by
      push_cast; ring] at hdiv
    refine hdiv.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Pi.div_apply, ht, ↓reduceDIte, F_d24_imagAxis_inv t ht, G_d24_imagAxis_inv t ht,
      X8_1_apply, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    rw [← mul_div_mul_left _ _ (pow_ne_zero 14 (Complex.ofReal_ne_zero.mpr ht.ne'))]
    congr 1; · simp only [div_eq_mul_inv]; ring
    · ring
  refine (hquot_inv.comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  simp [Function.comp_apply, hu, inv_pos.mpr hu]

/-- Quotient limit `\lim_{t \to 0^+} Re(F(it)) / Re(G(it)) = 432 / \pi^2`. -/
theorem prop_d24limit :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      (F_d24 (imagAxis t ht)).re / (G_d24 (imagAxis t ht)).re else 0)
      (𝓝[>] 0) (𝓝 (432 / Real.pi ^ 2)) := by
  have hc := Complex.continuous_re.continuousAt.tendsto.comp prop_d24limit_complex
  rw [Complex.ofReal_re] at hc; refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  obtain ⟨f, _, hf⟩ := isImagAxisPos_F_d24 t ht; obtain ⟨g, _, hg⟩ := isImagAxisPos_G_d24 t ht
  simp only [Function.comp_apply, ht, ↓reduceDIte, hf, hg]; norm_cast

/-! ### 4. Second-Order Serre ODEs, `\mathcal{L}_{2, 0}`, Proposition 6.5, and Hard Inequality -/

/-- Auxiliary cubic identity `7 E_4 X_{8, 1}^2 - 2 E_6 X_{6, 1} X_{8, 1} - 5 E_4^2 X_{6, 1}^2 =
864 \Delta X_{8, 2}`. -/
theorem d24_cubic_auxidentity :
    (7 : ℂ) • ((ModularForm.E₄ : ℍ → ℂ) * X8_1 ^ 2) -
      (2 : ℂ) • ((ModularForm.E₆ : ℍ → ℂ) * X6_1 * X8_1) -
      (5 : ℂ) • ((ModularForm.E₄ : ℍ → ℂ) ^ 2 * X6_1 ^ 2) =
      (864 : ℂ) • (ModularForm.discriminant * X8_2) := by
  rw [X8_2_eq]; ext z
  simp [X6_1_apply, X8_1_apply, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]; ring

/-- Second-order Serre ODE
`\partial_{14}^2 F = (14 / 9) E_4 F + (2^{11} \cdot 3^7 \cdot 5^2 \cdot 7^2) \Delta X_{8, 2}`. -/
theorem d24ssf : iteratedSerreDerivative 14 2 F_d24 =
    (14 / 9 : ℂ) • ((ModularForm.E₄ : ℍ → ℂ) * F_d24) +
      ((2 ^ 11 * 3 ^ 7 * 5 ^ 2 * 7 ^ 2 : ℕ) : ℂ) • (ModularForm.discriminant * X8_2) := by
  have hm6 := mdiff_qm X4_2_X6_1_X8_1_discriminant_mem.2.1
  have hm12 := mdiff_qm (X_depth1_mem_quasiModularSubmodule (w := 12) ⟨6, rfl⟩ (by decide))
  have hs5 : serreDerivative 5 X6_1 = (7 / 12 : ℂ) • X8_1 := by
    have h := d1rec1 (w := 6) (le_refl 6) (dvd_refl 6)
    rw [show 6 + 2 = 8 from rfl, show ((6 : ℕ) : ℂ) + 1 = 7 by norm_num,
      show ((6 : ℕ) : ℂ) - 1 = 5 by norm_num, X_depth1_six_eq, X_depth1_eight_eq] at h
    rw [h, smul_smul]; norm_num
  have hs11 : serreDerivative 11 (X_depth1 12) = (13 / 12 : ℂ) • X_depth1 14 := by
    have h := d1rec1 (w := 12) (by omega) ⟨2, by ring⟩
    rw [show 12 + 2 = 14 from rfl, show ((12 : ℕ) : ℂ) + 1 = 13 by norm_num,
      show ((12 : ℕ) : ℂ) - 1 = 11 by norm_num] at h
    ext z; have hz := congrFun h z; simp only [Pi.smul_apply, smul_eq_mul] at hz ⊢
    linear_combination -(13 / 12 : ℂ) * hz
  rw [iteratedSerreDerivative_two, show (14 : ℂ) + 2 = 5 + 11 by norm_num,
    serreDerivative_fourteen_F_d24, serreDerivative_smul _ _ (hm6.mul hm12),
    serreDerivative_mul 5 11 hm6 hm12, hs5, hs11, X_depth1_twelve_eq, X_depth1_fourteen_eq, X8_2_eq]
  ext z; simp [F_d24_apply, X6_1_apply, X8_1_apply, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

private lemma serreDerivative_H2_H4 (a b : ℕ) (w : ℂ) (hw : w = 2 * a + 2 * b) :
    serreDerivative w (H2 ^ a * H4 ^ b) =
      (1 / 6 : ℂ) • (H2 ^ a * H4 ^ b * (((a : ℂ) - 2 * b) • H2 + (2 * (a : ℂ) - b) • H4)) :=
  hw ▸ serreDerivative_H2_pow_mul_H4_pow a b

/-- First weight-`14` Serre derivative
`\partial_{14} G = (7 / 3) H_2^5 (H_2^3 + 4 H_2^2 H_4 + 6 H_2 H_4^2 + 4 H_4^3)`. -/
theorem serreDerivative_fourteen_G_d24 : serreDerivative 14 G_d24 =
    (7 / 3 : ℂ) • (H2 ^ 5 * (H2 ^ 3 + (4 : ℂ) • (H2 ^ 2 * H4) +
      (6 : ℂ) • (H2 * H4 ^ 2) + (4 : ℂ) • H4 ^ 3)) := by
  have hm (a b : ℕ) : MDiff (H2 ^ a * H4 ^ b) := (mdifferentiable_H2.pow a).mul
    (mdifferentiable_H4.pow b)
  rw [show G_d24 = (2 : ℂ) • (H2 ^ 7 * H4 ^ 0) + (7 : ℂ) • (H2 ^ 6 * H4 ^ 1) +
      (7 : ℂ) • (H2 ^ 5 * H4 ^ 2) by ext z; simp; ring,
    serreDerivative_add 14 (((hm 7 0).const_smul _).add ((hm 6 1).const_smul _))
      ((hm 5 2).const_smul _),
    serreDerivative_add 14 ((hm 7 0).const_smul _) ((hm 6 1).const_smul _),
    serreDerivative_smul 14 _ (hm 7 0), serreDerivative_smul 14 _ (hm 6 1),
    serreDerivative_smul 14 _ (hm 5 2), serreDerivative_H2_H4 7 0 14 (by norm_num),
    serreDerivative_H2_H4 6 1 14 (by norm_num), serreDerivative_H2_H4 5 2 14 (by norm_num)]
  ext z; simp; ring

/-- Second-order Serre ODE `\partial_{14}^2 G = (14 / 9) E_4 G`. -/
theorem d24ssg : iteratedSerreDerivative 14 2 G_d24 =
    (14 / 9 : ℂ) • ((ModularForm.E₄ : ℍ → ℂ) * G_d24) := by
  have hm (a b : ℕ) : MDiff (H2 ^ a * H4 ^ b) := (mdifferentiable_H2.pow a).mul
    (mdifferentiable_H4.pow b)
  let Q : ℍ → ℂ := H2 ^ 8 * H4 ^ 0 + (4 : ℂ) • (H2 ^ 7 * H4 ^ 1) +
    (6 : ℂ) • (H2 ^ 6 * H4 ^ 2) + (4 : ℂ) • (H2 ^ 5 * H4 ^ 3)
  have hQ_md : MDiff Q :=
    (((hm 8 0).add ((hm 7 1).const_smul _)).add ((hm 6 2).const_smul _)).add
      ((hm 5 3).const_smul _)
  rw [iteratedSerreDerivative_two, show (14 : ℂ) + 2 = 16 by norm_num,
    serreDerivative_fourteen_G_d24, show H2 ^ 5 * (H2 ^ 3 + (4 : ℂ) • (H2 ^ 2 * H4) +
      (6 : ℂ) • (H2 * H4 ^ 2) + (4 : ℂ) • H4 ^ 3) = Q by ext z; simp [Q]; ring,
    serreDerivative_smul 16 _ hQ_md]; dsimp only [Q]
  rw [serreDerivative_add 16
      (((hm 8 0).add ((hm 7 1).const_smul _)).add ((hm 6 2).const_smul _)) ((hm 5 3).const_smul _),
    serreDerivative_add 16 ((hm 8 0).add ((hm 7 1).const_smul _)) ((hm 6 2).const_smul _),
    serreDerivative_add 16 (hm 8 0) ((hm 7 1).const_smul _),
    serreDerivative_smul 16 _ (hm 7 1), serreDerivative_smul 16 _ (hm 6 2),
    serreDerivative_smul 16 _ (hm 5 3), serreDerivative_H2_H4 8 0 16 (by norm_num),
    serreDerivative_H2_H4 7 1 16 (by norm_num), serreDerivative_H2_H4 6 2 16 (by norm_num),
    serreDerivative_H2_H4 5 3 16 (by norm_num), E4_eq_H2_H4]; ext z; simp [G_d24_apply]; ring

/-- Action of `L_{2, 14}` on `F`: `L_{2, 14} F > 0` on the positive imaginary axis. -/
theorem isImagAxisPos_mldoL2_F_d24 : IsImagAxisPos (mldoL2 14 F_d24) := by
  rw [show mldoL2 14 F_d24 =
      (((2 ^ 11 * 3 ^ 7 * 5 ^ 2 * 7 ^ 2 : ℕ) : ℝ) : ℂ) • (ModularForm.discriminant * X8_2) by
    ext z; have hd := congrFun d24ssf z
    simp only [mldoL2_apply, Int.cast_ofNat, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul, Complex.ofReal_natCast] at hd ⊢; rw [hd]; ring]
  exact isImagAxisPos_ofReal_smul (isImagAxisPos_discriminant.mul isImagAxisPos_X8_2)
    (by positivity)

/-- Vanishing of the second-order operator `L_{2, 14} G = 0`. -/
theorem mldoL2_G_d24 : mldoL2 14 G_d24 = 0 := by
  ext z; have hd := congrFun d24ssg z
  simp only [mldoL2_apply, Int.cast_ofNat, Pi.smul_apply, Pi.mul_apply, Pi.zero_apply,
    smul_eq_mul] at hd ⊢; rw [hd]; ring

/-- Second-order Wronskian `\mathcal{L}_{2, 0} = (\partial_{14}^2 F) G - F (\partial_{14}^2 G)`. -/
theorem L20_d24_eq_iteratedSerreDerivative :
    L20_d24 = iteratedSerreDerivative 14 2 F_d24 * G_d24 -
      F_d24 * iteratedSerreDerivative 14 2 G_d24 := by
  rw [L20_d24_def, L10_d24_def, show (30 : ℂ) = 2 * 14 + 2 by norm_num,
    serreDerivative_wronskian 14 (mdiff_qm F_d24_mem_quasiModularSubmodule)
      (mdiff_qm G_d24_mem_quasiModularSubmodule)]

/-- Factorization `\mathcal{L}_{2, 0} =
(2^{11} \cdot 3^7 \cdot 5^2 \cdot 7^2) \Delta X_{8, 2} G`. -/
theorem d24L20 : L20_d24 =
    ((2 ^ 11 * 3 ^ 7 * 5 ^ 2 * 7 ^ 2 : ℕ) : ℂ) • (ModularForm.discriminant * X8_2 * G_d24) := by
  rw [L20_d24_eq_iteratedSerreDerivative, d24ssf, d24ssg]; ext z; simp; ring

/-- Positivity of `\mathcal{L}_{2, 0}` along the positive imaginary axis. -/
theorem isImagAxisPos_L20_d24 : IsImagAxisPos L20_d24 := by
  rw [d24L20, show ((2 ^ 11 * 3 ^ 7 * 5 ^ 2 * 7 ^ 2 : ℕ) : ℂ) =
      (((2 ^ 11 * 3 ^ 7 * 5 ^ 2 * 7 ^ 2 : ℕ) : ℝ) : ℂ) by norm_num]
  exact isImagAxisPos_ofReal_smul
    ((isImagAxisPos_discriminant.mul isImagAxisPos_X8_2).mul isImagAxisPos_G_d24) (by positivity)

private lemma tendsto_re_div_of_tendsto_div {F G : ℍ → ℂ} (hG : IsImagAxisPos G) {c : ℝ}
    (h : Tendsto (fun t : ℝ ↦ if ht : 0 < t then F (imagAxis t ht) / G (imagAxis t ht) else 0)
      atTop (𝓝 (c : ℂ))) : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      (F (imagAxis t ht)).re / (G (imagAxis t ht)).re else 0) atTop (𝓝 c) := by
  have hc := Complex.continuous_re.continuousAt.tendsto.comp h; rw [Complex.ofReal_re] at hc
  refine hc.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  obtain ⟨g, _, hg⟩ := hG t ht
  simp only [Function.comp_apply, ht, ↓reduceDIte, hg, div_eq_mul_inv, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Logarithmic derivative cusp limit `\lim_{t \to +\infty} Re(D F(it)) / Re(F(it)) = 3`. -/
theorem tendsto_deriv_div_F_d24_atTop :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      (D F_d24 (imagAxis t ht)).re / (F_d24 (imagAxis t ht)).re else 0) atTop (𝓝 3) := by
  refine tendsto_re_div_of_tendsto_div isImagAxisPos_F_d24 ?_
  obtain ⟨_, hvan, hc3, _⟩ := qExpansion_F_d24_coeffs
  have hF_mem := F_d24_mem_quasiModularSubmodule
  have hDF_coeff := qExpansion_one_normalizedDerivOfComplex_coeff
    (periodic_one_of_mem_quasiModularSubmodule (by trivial) hF_mem) (mdiff_qm hF_mem)
    (isBoundedAtImInfty_of_mem_quasiModularSubmodule (by trivial) hF_mem)
  have hF_lim :=
    tendsto_exp_mul_imagAxis_qExpansion_leading_coeff (by trivial) hF_mem (n₀ := 3) hvan
  have hDF_lim := tendsto_exp_mul_imagAxis_qExpansion_leading_coeff (by trivial)
    (ModularForm.normalizedDerivOfComplex_mem_quasiModularSubmodule hF_mem) (n₀ := 3)
    fun m hm ↦ by rw [hDF_coeff m, hvan m hm, mul_zero]
  rw [hDF_coeff 3, hc3] at hDF_lim; rw [hc3] at hF_lim
  have hdiv := hDF_lim.div hF_lim (by norm_num)
  rw [show ((3 : ℕ) * (3657830400 : ℂ)) / 3657830400 = ((3 : ℝ) : ℂ) by norm_num] at hdiv
  refine hdiv.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Pi.div_apply, ht, ↓reduceDIte]
  field_simp [isImagAxisPos_F_d24.ne_zero t ht,
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (2 * Real.pi * (3 : ℕ) * t))]

/-- Logarithmic derivative cusp limit `\lim_{t \to +\infty} Re(D G(it)) / Re(G(it)) = 5 / 2`. -/
theorem tendsto_deriv_div_G_d24_atTop :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      (D G_d24 (imagAxis t ht)).re / (G_d24 (imagAxis t ht)).re else 0) atTop (𝓝 (5 / 2)) := by
  refine tendsto_re_div_of_tendsto_div isImagAxisPos_G_d24 ?_
  obtain ⟨hE2, _, _, hH2, hH4⟩ := tendsto_E2_E4_E6_H2_H4_imagAxis_atTop
  have hnum := ((((hH2.pow 3).add (((hH2.pow 2).mul hH4).const_mul 4)).add
    ((hH2.mul (hH4.pow 2)).const_mul 6)).add ((hH4.pow 3).const_mul 4)).const_mul (7 / 3 : ℂ)
  have hden := (((hH2.pow 2).const_mul 2).add ((hH2.mul hH4).const_mul 7)).add
    ((hH4.pow 2).const_mul 7)
  have hd := (hE2.const_mul (7 / 6 : ℂ)).add
    (hnum.div hden (by norm_num : (2 * (0 : ℂ) ^ 2 + 7 * (0 * 1) + 7 * (1 : ℂ) ^ 2) ≠ 0))
  rw [show (7 / 6 : ℂ) * 1 + (7 / 3 : ℂ) *
      ((0 : ℂ) ^ 3 + 4 * ((0 : ℂ) ^ 2 * 1) + 6 * ((0 : ℂ) * (1 : ℂ) ^ 2) + 4 * (1 : ℂ) ^ 3) /
      (2 * (0 : ℂ) ^ 2 + 7 * ((0 : ℂ) * 1) + 7 * (1 : ℂ) ^ 2) = ((5 / 2 : ℝ) : ℂ) by norm_num] at hd
  refine hd.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Pi.div_apply, ht, ↓reduceDIte]
  have hs := congrFun serreDerivative_fourteen_G_d24 (imagAxis t ht)
  rw [serreDerivative_apply] at hs
  simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, Pi.add_apply, smul_eq_mul] at hs
  have hDG : D G_d24 (imagAxis t ht) = (7 / 6 : ℂ) * EisensteinSeries.E2 (imagAxis t ht) *
      G_d24 (imagAxis t ht) + (7 / 3 : ℂ) * (H2 (imagAxis t ht) ^ 5 * (H2 (imagAxis t ht) ^ 3 +
        4 * (H2 (imagAxis t ht) ^ 2 * H4 (imagAxis t ht)) +
        6 * (H2 (imagAxis t ht) * H4 (imagAxis t ht) ^ 2) + 4 * H4 (imagAxis t ht) ^ 3)) := by
    linear_combination hs
  symm; rw [hDG, add_div, mul_div_cancel_right₀ _ (isImagAxisPos_G_d24.ne_zero t ht), G_d24_apply]
  congr 1; symm; rw [← mul_div_mul_left _ _ (pow_ne_zero 5 (H2_ne_zero (imagAxis t ht)))]
  congr 1; simp only [div_eq_mul_inv]; ring

/-- Asymptotic positivity `0 < Re(\mathcal{L}_{1, 0}(it))` for large `t > 0` from `3 > 5 / 2`. -/
theorem eventually_L10_d24_re_pos_atTop :
    ∀ᶠ t : ℝ in atTop, ∀ ht : 0 < t, 0 < (L10_d24 (imagAxis t ht)).re := by
  have hdiff := tendsto_deriv_div_F_d24_atTop.sub tendsto_deriv_div_G_d24_atTop
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hdiff.eventually (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 3 - 5 / 2))] with t _ hgt ht
  have h1 : 0 < (D F_d24 (imagAxis t ht)).re / (F_d24 (imagAxis t ht)).re -
      (D G_d24 (imagAxis t ht)).re / (G_d24 (imagAxis t ht)).re := by simpa [ht] using hgt
  have hFre := isImagAxisPos_F_d24.re_pos t ht; have hGre := isImagAxisPos_G_d24.re_pos t ht
  have hmul := mul_pos h1 (mul_pos hFre hGre)
  rw [div_sub_div _ _ hFre.ne' hGre.ne',
    div_mul_cancel₀ _ (mul_ne_zero hFre.ne' hGre.ne')] at hmul
  rw [L10_d24_apply, Complex.sub_re, Complex.mul_re, Complex.mul_re,
    isImagAxisPos_F_d24.im_eq_zero t ht, isImagAxisPos_G_d24.im_eq_zero t ht]; linarith

private lemma normalizedDerivOfComplex_im_eq_zero {F : ℍ → ℂ} (hF : MDiff F)
    (him : ∀ u : ℝ, (hu : 0 < u) → (F (imagAxis u hu)).im = 0) {t : ℝ} (ht : 0 < t) :
    (D F (imagAxis t ht)).im = 0 := by
  have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 t]
      fun u : ℝ ↦ if hu : 0 < u then (F (imagAxis u hu)).im else 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u); simp [hu, him u hu]
  exact (mul_eq_zero.mp (((hasDerivAt_im_comp_imagAxis hF ht).congr_of_eventuallyEq hev).unique
    (hasDerivAt_const t (0 : ℝ)))).resolve_left (by nlinarith [Real.pi_pos])

/-- Anti-Serre positivity `\mathcal{L}_{1, 0} \in \QM_{32}^{2, +}(\Gamma(2))` via `cor_serrepos`. -/
theorem isPosQuasiModular_L10_d24 :
    IsPosQuasiModular (CongruenceSubgroup.Gamma 2) 32 2 L10_d24 := by
  have hserre : IsImagAxisPos (serreDerivative ((30 : ℝ) : ℂ) L10_d24) := by
    rw [show ((30 : ℝ) : ℂ) = 30 by norm_num, ← L20_d24_def]; exact isImagAxisPos_L20_d24
  refine cor_serrepos (k := 30) L10_d24_mem_quasiModularSubmodule hserre ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_L10_d24_re_pos_atTop] with t ht hre
  have hDF := normalizedDerivOfComplex_im_eq_zero (mdiff_qm F_d24_mem_quasiModularSubmodule)
    isImagAxisPos_F_d24.im_eq_zero ht
  have hDG := normalizedDerivOfComplex_im_eq_zero (mdiff_qm G_d24_mem_quasiModularSubmodule)
    isImagAxisPos_G_d24.im_eq_zero ht
  have him : (L10_d24 (imagAxis t ht)).im = 0 := by
    rw [L10_d24_apply]; simp only [Complex.sub_im, Complex.mul_im, hDF, hDG,
      isImagAxisPos_F_d24.im_eq_zero t ht, isImagAxisPos_G_d24.im_eq_zero t ht, mul_zero, zero_mul,
      add_zero, sub_zero]
  exact ⟨ht, (L10_d24 (imagAxis t ht)).re, hre ht,
    Complex.ext (Complex.ofReal_re _).symm (him.trans (Complex.ofReal_im _).symm)⟩

/-- Positivity `\mathcal{L}_{1, 0}(it) > 0` on the positive imaginary axis. -/
theorem isImagAxisPos_L10_d24 : IsImagAxisPos L10_d24 :=
  (isPosQuasiModular_iff.mp isPosQuasiModular_L10_d24).2

/-- Strict monotonicity: `t \mapsto Re(F(it)) / Re(G(it))` is strictly decreasing on
`(0, \infty)`. -/
theorem prop_d24decrease :
    StrictAntiOn (fun t : ℝ ↦ if ht : 0 < t then
      (F_d24 (imagAxis t ht)).re / (G_d24 (imagAxis t ht)).re else 0) (Set.Ioi 0) :=
  strictAntiOn_re_div_comp_imagAxis (mdiff_qm F_d24_mem_quasiModularSubmodule)
    (mdiff_qm G_d24_mem_quasiModularSubmodule) isImagAxisPos_F_d24.im_eq_zero isImagAxisPos_G_d24
    (L10_d24_def ▸ isImagAxisPos_L10_d24)

/-- Normalized second `24`-dimensional inequality `F(it) - (432 / \pi^2) G(it) < 0` for `t > 0`. -/
theorem d24ineq2new {t : ℝ} (ht : 0 < t) :
    (F_d24 (imagAxis t ht)).re - (432 / Real.pi ^ 2) * (G_d24 (imagAxis t ht)).re < 0 := by
  have hlt := lt_of_strictAntiOn_of_tendsto_nhdsGT_zero prop_d24decrease prop_d24limit ht
  simp only [ht, ↓reduceDIte] at hlt
  exact sub_neg.mpr ((div_lt_iff₀ (isImagAxisPos_G_d24.re_pos t ht)).mp hlt)

/-- Reality and second `24`-dimensional inequality `0 < \varphi(it) - (432 / \pi^2) \psi_S(it)`
for all `t > 0`. -/
theorem d24ineq2 {t : ℝ} (ht : 0 < t) :
    (varphi_d24 (imagAxis t ht)).im = 0 ∧ (psiS_d24 (imagAxis t ht)).im = 0 ∧
      0 < (varphi_d24 (imagAxis t ht)).re -
        (432 / Real.pi ^ 2) * (psiS_d24 (imagAxis t ht)).re := by
  obtain ⟨d, hd_pos, hd_eq⟩ := isImagAxisPos_discriminant t ht; have h2 := d24ineq2new ht
  rw [re_eq_neg_sq_mul_re_of_eq ht hd_eq (F_d24_eq_neg_discriminant_sq_mul_varphi_d24 _),
    re_eq_neg_sq_mul_re_of_eq ht hd_eq (G_d24_eq_neg_discriminant_sq_mul_psiS_d24 _)] at h2
  exact ⟨(d24ineq1 ht).1, (d24ineq1 ht).2.1, by nlinarith [sq_pos_of_pos hd_pos]⟩

end Papers.arxiv_2406_14659
