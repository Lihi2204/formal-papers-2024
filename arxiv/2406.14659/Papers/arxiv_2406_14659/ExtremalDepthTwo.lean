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

public import Papers.arxiv_2406_14659.ExtremalDepthOne

/-!
# Extremal Quasimodular Forms and Exceptional Positivity in Depth `2`

Constructs `X_{w, 2}` (`X_depth2`, `X8_2 := X_depth2 8`) of normalized depth-`2` extremal level-one
quasimodular forms (`w ≥ 4` even, `w ≠ 6`), proves Grabner's recurrences and third-order ODEs,
cusp vanishing order `w / 4`, leading/subleading Fourier coefficients, normalized extremality,
uniqueness on `\QM_w^2`, Table 1 Eisenstein formulas, and Proposition 4.6 (`w ≤ 14`).

## Main declarations

- `extremalDepthTwoFourBlock`, `X_depth2`, `X8_2`, `X_depth2_four_eq`, `d2eq1`, `d2eq2`, `d2eq3`,
  `d2eq1_grabner_uncorrected_coeff_two`, `X_depth2_mem_quasiModularSubmodule`, `d2ode_serre`,
  `d2ode2`, `X_depth2_qExpansion_vanish_and_lead`, `X_depth2_qExpansion_subleading_coeff`,
  `X_depth2_notMem_quasiModularSubmodule_depth_one`, `X_depth2_isNormalizedExtremal`,
  `eq_zero_of_mem_quasiModularSubmodule_depth_two_of_qExpansion_vanish`,
  `eq_X_depth2_of_isNormalizedExtremal`, `X8_2_eq_eisenstein`, `X8_2_eq`, `smul_7560_X8_2_eq`,
  `X10_2_eq_eisenstein`, `X12_2_eq_eisenstein`, `X14_2_eq_eisenstein`, `dx82`, `dx102`, `dx122`,
  `dx142`, `prop_d2extposexceptional`, `prop_d2extposexceptional_normalized`, `X8_2_completelyPos`,
  `X8_2_mem_quasiModularSubmodule`, `X8_2_posQuasiModular`, `isImagAxisPos_X8_2`.
- Source: §4.3, §6.3, App. B.2, and App. C (depth `2`) of `arXiv:2406.14659v4`.
-/

public section

open UpperHalfPlane hiding I σ
open Real Complex Filter Topology Asymptotics ArithmeticFunction Derivative
open scoped MatrixGroups ModularForm Manifold

namespace Papers.arxiv_2406_14659

private abbrev QM (w : ℤ) (s : ℕ) := ModularForm.quasiModularSubmodule ⊤ w s
private abbrev ICP (w : ℤ) (s : ℕ) (F : ℍ → ℂ) := IsCompletelyPosQuasiModular ⊤ w s F
private noncomputable abbrev E₂f : ℍ → ℂ := EisensteinSeries.E2
private noncomputable abbrev E₄f : ℍ → ℂ := ModularForm.E₄
private noncomputable abbrev E₆f : ℍ → ℂ := ModularForm.E₆
private abbrev D_add := normalizedDerivOfComplex_add
private abbrev D_sub := normalizedDerivOfComplex_sub
private abbrev D_mul := normalizedDerivOfComplex_mul
private abbrev D_smul := normalizedDerivOfComplex_smul
private abbrev S_add := @serreDerivative_add
private abbrev S_sub := @serreDerivative_sub
private abbrev S_smul := @serreDerivative_smul
private abbrev nDiff := @normalizedDerivOfComplex_mdifferentiable
private abbrev sDiff := @serreDerivative_mdifferentiable
private abbrev dMem := @ModularForm.normalizedDerivOfComplex_mem_quasiModularSubmodule
private abbrev mMem := @ModularForm.mul_mem_quasiModularSubmodule

/-! ### 1. Recursive Construction of `X_{w, 2}` and Grabner Recurrences (`d2eq1`, `d2eq2`) -/

/-- Recursive block `k ↦ X_{4(k + 1), 2}` of normalized depth-`2` extremal forms (`4 ∣ w`). -/
@[nolint defsWithUnderscore]
noncomputable def extremalDepthTwoFourBlock : ℕ → (ℍ → ℂ)
  | 0 => X4_2
  | k + 1 =>
    let w₀ : ℕ := 4 * (k + 1); let Xw := extremalDepthTwoFourBlock k
    ((3 * ((w₀ + 4 : ℂ) ^ 2)) / (16 * (w₀ + 1 : ℂ) * ((w₀ + 2 : ℂ) ^ 2) * (w₀ + 3 : ℂ))) •
      ((((w₀ : ℂ) * (w₀ + 1 : ℂ)) / 36) • ((ModularForm.E₄ : ℍ → ℂ) * Xw) -
        iteratedSerreDerivative ((w₀ : ℂ) - 2) 2 Xw)
theorem extremalDepthTwoFourBlock_def (n : ℕ) : extremalDepthTwoFourBlock n = match n with
    | 0 => X4_2
    | k + 1 =>
      let w₀ : ℕ := 4 * (k + 1); let Xw := extremalDepthTwoFourBlock k
      ((3 * ((w₀ + 4 : ℂ) ^ 2)) / (16 * (w₀ + 1 : ℂ) * ((w₀ + 2 : ℂ) ^ 2) * (w₀ + 3 : ℂ))) •
        ((((w₀ : ℂ) * (w₀ + 1 : ℂ)) / 36) • ((ModularForm.E₄ : ℍ → ℂ) * Xw) -
          iteratedSerreDerivative ((w₀ : ℂ) - 2) 2 Xw) := by cases n <;> rfl
@[simp] theorem extremalDepthTwoFourBlock_zero : extremalDepthTwoFourBlock 0 = X4_2 := (rfl)
theorem extremalDepthTwoFourBlock_succ (k : ℕ) : extremalDepthTwoFourBlock (k + 1) =
    let w₀ : ℕ := 4 * (k + 1); let Xw := extremalDepthTwoFourBlock k
    ((3 * ((w₀ + 4 : ℂ) ^ 2)) / (16 * (w₀ + 1 : ℂ) * ((w₀ + 2 : ℂ) ^ 2) * (w₀ + 3 : ℂ))) •
      ((((w₀ : ℂ) * (w₀ + 1 : ℂ)) / 36) • ((ModularForm.E₄ : ℍ → ℂ) * Xw) -
        iteratedSerreDerivative ((w₀ : ℂ) - 2) 2 Xw) := (rfl)
theorem extremalDepthTwoFourBlock_apply (n : ℕ) (τ : ℍ) : extremalDepthTwoFourBlock n τ =
    (match n with
      | 0 => X4_2
      | k + 1 =>
        let w₀ : ℕ := 4 * (k + 1); let Xw := extremalDepthTwoFourBlock k
        ((3 * ((w₀ + 4 : ℂ) ^ 2)) / (16 * (w₀ + 1 : ℂ) * ((w₀ + 2 : ℂ) ^ 2) * (w₀ + 3 : ℂ))) •
          ((((w₀ : ℂ) * (w₀ + 1 : ℂ)) / 36) • ((ModularForm.E₄ : ℍ → ℂ) * Xw) -
            iteratedSerreDerivative ((w₀ : ℂ) - 2) 2 Xw)) τ :=
  congrFun (extremalDepthTwoFourBlock_def n) τ
/-- Recursive family `X_{w, 2}` of normalized depth-`2` extremal forms (`w ≥ 4` even, `w ≠ 6`). -/
@[nolint defsWithUnderscore]
noncomputable def X_depth2 (w : ℕ) : ℍ → ℂ :=
  if w < 4 ∨ w = 6 ∨ ¬ (2 ∣ w) then 0 else if w % 4 = 0 then extremalDepthTwoFourBlock (w / 4 - 1)
  else (6 / (((4 * (w / 4) : ℕ) : ℂ) + 1)) •
    serreDerivative (((4 * (w / 4) : ℕ) : ℂ) - 2) (extremalDepthTwoFourBlock (w / 4 - 1))
theorem X_depth2_def (w : ℕ) : X_depth2 w =
    if w < 4 ∨ w = 6 ∨ ¬ (2 ∣ w) then 0 else if w % 4 = 0 then extremalDepthTwoFourBlock (w / 4 - 1)
    else (6 / (((4 * (w / 4) : ℕ) : ℂ) + 1)) •
      serreDerivative (((4 * (w / 4) : ℕ) : ℂ) - 2) (extremalDepthTwoFourBlock (w / 4 - 1)) := (rfl)
theorem X_depth2_apply (w : ℕ) (τ : ℍ) : X_depth2 w τ =
    (if w < 4 ∨ w = 6 ∨ ¬ (2 ∣ w) then (0 : ℍ → ℂ)
    else if w % 4 = 0 then extremalDepthTwoFourBlock (w / 4 - 1)
    else (6 / (((4 * (w / 4) : ℕ) : ℂ) + 1)) •
      serreDerivative (((4 * (w / 4) : ℕ) : ℂ) - 2)
        (extremalDepthTwoFourBlock (w / 4 - 1))) τ := (rfl)
/-- Normalized weight-`8`, depth-`2` extremal quasimodular form `X_{8, 2} = X_depth2 8`. -/
noncomputable def X8_2 : ℍ → ℂ := X_depth2 8
theorem X8_2_def : X8_2 = X_depth2 8 := (rfl)
@[simp] theorem X8_2_apply (τ : ℍ) : X8_2 τ = X_depth2 8 τ := (rfl)
/-- At weight `4`, `X_depth2 4` coincides with `X_{4, 2}`. -/
theorem X_depth2_four_eq : X_depth2 4 = X4_2 := by rw [X_depth2_def]; norm_num
private lemma X_depth2_eq_fourBlock_of_dvd {w : ℕ} (hw : 4 ≤ w) (h4 : 4 ∣ w) :
    X_depth2 w = extremalDepthTwoFourBlock (w / 4 - 1) := by
  rw [X_depth2_def]; simp [show ¬ w < 4 by omega, show w ≠ 6 by omega, show 2 ∣ w by omega,
    show w % 4 = 0 by omega]
/-- First depth-`2` Grabner recurrence for `X_{w + 4, 2}` when `4 ≤ w` and `4 ∣ w`. -/
theorem d2eq1 {w : ℕ} (hw : 4 ≤ w) (h4 : 4 ∣ w) : X_depth2 (w + 4) =
    ((3 * ((w + 4 : ℂ) ^ 2)) / (16 * (w + 1 : ℂ) * ((w + 2 : ℂ) ^ 2) * (w + 3 : ℂ))) •
      ((((w : ℂ) * (w + 1 : ℂ)) / 36) • ((ModularForm.E₄ : ℍ → ℂ) * X_depth2 w) -
        iteratedSerreDerivative ((w : ℂ) - 2) 2 (X_depth2 w)) := by
  obtain ⟨m, rfl⟩ := h4; obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  rw [X_depth2_eq_fourBlock_of_dvd (by omega) ⟨k + 2, by ring⟩,
    X_depth2_eq_fourBlock_of_dvd hw ⟨k + 1, rfl⟩, show (4 * (k + 1) + 4) / 4 - 1 = k + 1 by omega,
    show 4 * (k + 1) / 4 - 1 = k by omega, extremalDepthTwoFourBlock_succ]
/-- Second Grabner recurrence `X_{w+2,2} = (6/(w+1)) \partial_{w-2} X_{w,2}` (`8 ≤ w`, `4 ∣ w`). -/
theorem d2eq2 {w : ℕ} (hw : 8 ≤ w) (h4 : 4 ∣ w) :
    X_depth2 (w + 2) = (6 / ((w : ℂ) + 1)) • serreDerivative ((w : ℂ) - 2) (X_depth2 w) := by
  rw [X_depth2_def (w + 2), X_depth2_eq_fourBlock_of_dvd (by omega) h4]
  simp [show ¬ w + 2 < 4 by omega, show w + 2 ≠ 6 by omega, show 2 ∣ w + 2 by omega,
    show (w + 2) % 4 ≠ 0 by omega, show (w + 2) / 4 = w / 4 by omega, show 4 * (w / 4) = w by omega]

/-! ### 2. Membership in `\QM_w^2`, Serre ODE, `d2eq3`, and Ramanujan ODE (`d2ode2`) -/

private lemma E4_mdiff : MDiff E₄f := ModularForm.E₄.holo'
private lemma E6_mdiff : MDiff E₆f := ModularForm.E₆.holo'
private lemma E4_mem : E₄f ∈ QM 4 0 := ModularForm.mem_quasiModularSubmodule_zero_iff.mpr
  ⟨ModularForm.E₄.mcast rfl (MonoidHom.range_eq_map _).symm, rfl⟩
private lemma X4_2_mem : X4_2 ∈ QM 4 2 := (isCompletelyPosQuasiModular_iff.mp lem_lowpos.1.2).1
private lemma X6_1_mem : X6_1 ∈ QM 6 1 := (isCompletelyPosQuasiModular_iff.mp lem_lowpos.2.1.2).1
private lemma w_denoms (w : ℕ) : (w : ℂ) + 1 ≠ 0 ∧ (w : ℂ) + 2 ≠ 0 ∧ (w : ℂ) + 3 ≠ 0 ∧
    (w : ℂ) + 4 ≠ 0 ∧ (w : ℂ) + 5 ≠ 0 := by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_cast
private lemma serre_mem_depth2 {w : ℕ} {F : ℍ → ℂ} (hF : F ∈ QM w 2) :
    serreDerivative ((w : ℂ) - 2) F ∈ QM ((w : ℤ) + 2) 2 := by
  simpa using ModularForm.serreDerivative_mem_quasiModularSubmodule hF
private lemma iterSerre2_mem_depth2 {w : ℕ} {F : ℍ → ℂ} (hF : F ∈ QM w 2) :
    iteratedSerreDerivative ((w : ℂ) - 2) 2 F ∈ QM ((w : ℤ) + 4) 2 := by
  have h1 : serreDerivative ((w : ℂ) - 2) F ∈ QM ((w + 2 : ℕ) : ℤ) 2 := by
    simpa [Nat.cast_add] using serre_mem_depth2 hF
  rw [iteratedSerreDerivative_two]; convert serre_mem_depth2 h1 using 2 <;> (push_cast; ring)
private lemma extremalDepthTwoFourBlock_mem (k : ℕ) :
    extremalDepthTwoFourBlock k ∈ QM (4 * (k + 1) : ℕ) 2 := by
  induction k with
  | zero => simpa using X4_2_mem
  | succ k ih =>
    rw [extremalDepthTwoFourBlock_succ]; set w₀ : ℕ := 4 * (k + 1); have ht1 := mMem E4_mem ih
    have ht2 := iterSerre2_mem_depth2 ih
    rw [show (4 : ℤ) + (w₀ : ℤ) = ((4 * (k + 2) : ℕ) : ℤ) by dsimp [w₀]; omega, zero_add] at ht1
    rw [show (w₀ : ℤ) + 4 = ((4 * (k + 2) : ℕ) : ℤ) by dsimp [w₀]; omega] at ht2
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ ht1) ht2)
/-- Membership `X_{w, 2} ∈ \QM_w^2` for all even weights `w ≥ 4` with `w ≠ 6`. -/
theorem X_depth2_mem_quasiModularSubmodule {w : ℕ} (hw_even : Even w) (hw : 4 ≤ w)
    (hne6 : w ≠ 6) : X_depth2 w ∈ ModularForm.quasiModularSubmodule ⊤ w 2 := by
  obtain ⟨r, rfl⟩ := hw_even; by_cases h4 : (r + r) % 4 = 0
  · rw [X_depth2_eq_fourBlock_of_dvd hw (Nat.dvd_of_mod_eq_zero h4)]
    have hm := extremalDepthTwoFourBlock_mem ((r + r) / 4 - 1)
    rwa [show 4 * (((r + r) / 4 - 1) + 1) = r + r by omega] at hm
  · have h4w : 4 ∣ 4 * ((r + r) / 4) := ⟨(r + r) / 4, rfl⟩
    rw [show r + r = 4 * ((r + r) / 4) + 2 by omega, d2eq2 (by omega) h4w,
      X_depth2_eq_fourBlock_of_dvd (by omega) h4w,
      show 4 * ((r + r) / 4) / 4 - 1 = (r + r) / 4 - 1 by omega]
    have hm := extremalDepthTwoFourBlock_mem ((r + r) / 4 - 1)
    rw [show 4 * (((r + r) / 4 - 1) + 1) = 4 * ((r + r) / 4) by omega] at hm
    have hs := serre_mem_depth2 hm
    rw [show ((4 * ((r + r) / 4) : ℕ) : ℤ) + 2 = ((4 * ((r + r) / 4) + 2 : ℕ) : ℤ) by omega] at hs
    exact Submodule.smul_mem _ _ hs
private lemma mdiff_X2 (w : ℕ) : MDiff (X_depth2 w) := by
  if hw : Even w ∧ 4 ≤ w ∧ w ≠ 6 then
    exact mdifferentiable_of_mem_quasiModularSubmodule
      (X_depth2_mem_quasiModularSubmodule hw.1 hw.2.1 hw.2.2)
  else
    have hc : w < 4 ∨ w = 6 ∨ ¬ (2 ∣ w) := by
      by_contra h; push Not at h; exact hw ⟨even_iff_two_dvd.mpr h.2.2, h.1, h.2.1⟩
    rw [(X_depth2_def w).trans (ite_eq_left_iff.mpr fun h ↦ (h hc).elim)]
    exact mdifferentiable_const
private lemma serre_eq_D_sub (k : ℂ) (F : ℍ → ℂ) :
    serreDerivative k F = D F - (k * 12⁻¹) • (E₂f * F) := by
  ext τ; simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, serreDerivative_apply,
    smul_eq_mul]; ring
private lemma D_serre (k : ℂ) {F : ℍ → ℂ} (hF : MDiff F) :
    D (serreDerivative k F) = D (D F) - (k * 12⁻¹) • (D E₂f * F + E₂f * D F) := by
  rw [serre_eq_D_sub, D_sub _ _ (nDiff hF) ((E2_mdifferentiable.mul hF).const_smul _),
    D_smul _ _ (E2_mdifferentiable.mul hF), D_mul _ _ E2_mdifferentiable hF]
private lemma mdiff_pow_mul (a b c : ℕ) : MDiff (E₂f ^ a * E₄f ^ b * E₆f ^ c) :=
  ((E2_mdifferentiable.pow a).mul (E4_mdiff.pow b)).mul (E6_mdiff.pow c)
private lemma deriv_pow_aux {F : ℍ → ℂ} (hF : MDiff F) (n : ℕ) :
    D (F ^ n) = (n : ℂ) • (F ^ (n - 1) * D F) := by induction n with
  | zero => rw [show F ^ 0 = fun _ ↦ (1 : ℂ) by ext; simp, normalizedDerivOfComplex_const]; simp
  | succ n ih =>
    rcases n with _ | m; · simp
    rw [pow_succ, D_mul _ _ (hF.pow (m + 1)) hF, ih]; ext τ; simp [pow_succ]; ring
private lemma deriv_eisenstein_monomial (a b c : ℕ) : D (E₂f ^ a * E₄f ^ b * E₆f ^ c) =
    ((a : ℂ) / 12) • (E₂f ^ (a - 1) * (E₂f ^ 2 - E₄f) * E₄f ^ b * E₆f ^ c) +
    ((b : ℂ) / 3) • (E₂f ^ a * E₄f ^ (b - 1) * (E₂f * E₄f - E₆f) * E₆f ^ c) +
    ((c : ℂ) / 2) • (E₂f ^ a * E₄f ^ b * E₆f ^ (c - 1) * (E₂f * E₆f - E₄f ^ 2)) := by
  rw [D_mul _ _ ((E2_mdifferentiable.pow a).mul (E4_mdiff.pow b)) (E6_mdiff.pow c),
    D_mul _ _ (E2_mdifferentiable.pow a) (E4_mdiff.pow b), deriv_pow_aux E2_mdifferentiable a,
    deriv_pow_aux E4_mdiff b, deriv_pow_aux E6_mdiff c, normalizedDerivOfComplex_E₂,
    normalizedDerivOfComplex_E₄, normalizedDerivOfComplex_E₆]; ext τ; simp; ring
private lemma deriv_four_monomials (c₁ c₂ c₃ c₄ : ℂ) (a₁ b₁ d₁ a₂ b₂ d₂ a₃ b₃ d₃ a₄ b₄ d₄ : ℕ)
    {F : ℍ → ℂ} (hF : F = c₁ • (E₂f ^ a₁ * E₄f ^ b₁ * E₆f ^ d₁) +
      c₂ • (E₂f ^ a₂ * E₄f ^ b₂ * E₆f ^ d₂) + c₃ • (E₂f ^ a₃ * E₄f ^ b₃ * E₆f ^ d₃) +
      c₄ • (E₂f ^ a₄ * E₄f ^ b₄ * E₆f ^ d₄)) :
    D F = c₁ • D (E₂f ^ a₁ * E₄f ^ b₁ * E₆f ^ d₁) + c₂ • D (E₂f ^ a₂ * E₄f ^ b₂ * E₆f ^ d₂) +
      c₃ • D (E₂f ^ a₃ * E₄f ^ b₃ * E₆f ^ d₃) + c₄ • D (E₂f ^ a₄ * E₄f ^ b₄ * E₆f ^ d₄) := by
  subst hF; have hm1 := (mdiff_pow_mul a₁ b₁ d₁).const_smul c₁
  have hm2 := (mdiff_pow_mul a₂ b₂ d₂).const_smul c₂
  have hm3 := (mdiff_pow_mul a₃ b₃ d₃).const_smul c₃
  rw [D_add _ _ ((hm1.add hm2).add hm3) ((mdiff_pow_mul a₄ b₄ d₄).const_smul c₄),
    D_add _ _ (hm1.add hm2) hm3, D_add _ _ hm1 hm2, D_smul _ _ (mdiff_pow_mul a₁ b₁ d₁),
    D_smul _ _ (mdiff_pow_mul a₂ b₂ d₂), D_smul _ _ (mdiff_pow_mul a₃ b₃ d₃),
    D_smul _ _ (mdiff_pow_mul a₄ b₄ d₄)]
private lemma serreDerivative_eight_E4_sq :
    serreDerivative 8 (E₄f ^ 2) = (-2 / 3 : ℂ) • (E₄f * E₆f) := by
  rw [show (8 : ℂ) = 4 + 4 by norm_num, pow_two, serreDerivative_mul 4 4 E4_mdiff E4_mdiff,
    serreDerivative_E₄]; ext τ; simp; ring
private lemma serre_two_X4_2 : serreDerivative 2 X4_2 = (1 / 864 : ℂ) • (E₂f * E₄f - E₆f) := by
  rw [serre_eq_D_sub 2 X4_2, X4_2_def, pow_two,
    D_smul _ _ (E4_mdiff.sub (E2_mdifferentiable.mul E2_mdifferentiable)),
    D_sub _ _ E4_mdiff (E2_mdifferentiable.mul E2_mdifferentiable),
    D_mul _ _ E2_mdifferentiable E2_mdifferentiable, normalizedDerivOfComplex_E₂,
    normalizedDerivOfComplex_E₄]; ext τ; simp; ring
private lemma serre_four_two_X4_2 : serreDerivative 4 (serreDerivative 2 X4_2) =
    (1 / 10368 : ℂ) • (E₂f ^ 2 * E₄f - (6 : ℂ) • (E₂f * E₆f) + (5 : ℂ) • E₄f ^ 2) := by
  rw [serre_two_X4_2, S_smul 4 _ ((E2_mdifferentiable.mul E4_mdiff).sub E6_mdiff),
    serre_eq_D_sub 4 (E₂f * E₄f - E₆f), D_sub _ _ (E2_mdifferentiable.mul E4_mdiff) E6_mdiff,
    D_mul _ _ E2_mdifferentiable E4_mdiff, normalizedDerivOfComplex_E₂, normalizedDerivOfComplex_E₄,
    normalizedDerivOfComplex_E₆]; ext τ; simp; ring
private lemma ih_unfold {w : ℕ} {R : ℍ → ℂ}
    (ih : iteratedSerreDerivative ((w : ℂ) - 2) 3 (X_depth2 w) = R) :
    serreDerivative ((w : ℂ) + 2) (iteratedSerreDerivative ((w : ℂ) - 2) 2 (X_depth2 w)) = R := by
  rwa [iteratedSerreDerivative_succ _ 2, Nat.cast_ofNat,
    show (w : ℂ) - 2 + 2 * 2 = (w : ℂ) + 2 by ring] at ih
private lemma serre_X_depth2_add_four_of_ih {w : ℕ} (hw : 4 ≤ w) (h4 : 4 ∣ w)
    (ih : iteratedSerreDerivative ((w : ℂ) - 2) 3 (X_depth2 w) =
      ((3 * (w : ℂ) ^ 2 - 4) / 144) • (E₄f * serreDerivative ((w : ℂ) - 2) (X_depth2 w)) +
        (((w : ℂ) + 1) * ((w : ℂ) - 2) ^ 2 / 864) • (E₆f * X_depth2 w)) :
    serreDerivative ((w : ℂ) + 2) (X_depth2 (w + 4)) =
      (((w : ℂ) + 4) ^ 2 / (768 * ((w : ℂ) + 1) * ((w : ℂ) + 3))) •
        (E₄f * serreDerivative ((w : ℂ) - 2) (X_depth2 w) -
          (((w : ℂ) + 1) / 6) • (E₆f * X_depth2 w)) := by
  obtain ⟨hw1, hw2, hw3, _, _⟩ := w_denoms w; have hX := mdiff_X2 w
  have hS1 := sDiff ((w : ℂ) - 2) hX
  have hS2 : MDiff (iteratedSerreDerivative ((w : ℂ) - 2) 2 (X_depth2 w)) := by
    rw [iteratedSerreDerivative_two]; exact sDiff _ hS1
  have ht1 := serreDerivative_E4_mul ((w : ℂ) + 2) hX
  rw [show (w : ℂ) + 2 - 4 = (w : ℂ) - 2 by ring] at ht1
  rw [d2eq1 hw h4, S_smul _ _ (((E4_mdiff.mul hX).const_smul _).sub hS2),
    S_sub _ ((E4_mdiff.mul hX).const_smul _) hS2, S_smul _ _ (E4_mdiff.mul hX), ht1, ih_unfold ih]
  ext τ; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul]
  field_simp; ring
/-- Third-order Serre ODE for `X_{w, 2}` when `4 ∣ w`. -/
theorem d2ode_serre {w : ℕ} (hw : 4 ≤ w) (h4 : 4 ∣ w) :
    iteratedSerreDerivative ((w : ℂ) - 2) 3 (X_depth2 w) = ((3 * (w : ℂ) ^ 2 - 4) / 144) •
      ((ModularForm.E₄ : ℍ → ℂ) * serreDerivative ((w : ℂ) - 2) (X_depth2 w)) +
      (((w : ℂ) + 1) * ((w : ℂ) - 2) ^ 2 / 864) • ((ModularForm.E₆ : ℍ → ℂ) * X_depth2 w) := by
  obtain ⟨m, rfl⟩ := h4; obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  clear hw; induction k with
  | zero =>
    rw [show 4 * (0 + 1) = 4 from rfl, X_depth2_four_eq, show ((4 : ℕ) : ℂ) - 2 = 2 by norm_num,
      iteratedSerreDerivative_succ 2 2, Nat.cast_ofNat, show (2 : ℂ) + 2 * 2 = 6 by norm_num,
      iteratedSerreDerivative_two, show (2 : ℂ) + 2 = 4 by norm_num, serre_four_two_X4_2,
      serre_two_X4_2, serre_eq_D_sub 6, deriv_four_monomials (1 / 10368) (-6 / 10368) (5 / 10368) 0
        2 1 0 1 0 1 0 2 0 0 0 0 (by ext τ; simp; ring)]
    simp only [deriv_eisenstein_monomial]; ext τ; simp [X4_2_apply]; ring
  | succ k ih =>
    set w := 4 * (k + 1); have hw_ge : 4 ≤ w := (by omega); have hw_4 : 4 ∣ w := ⟨k + 1, rfl⟩
    obtain ⟨hw1, hw2, hw3, _, _⟩ := w_denoms w; rw [show 4 * (k + 1 + 1) = w + 4 by ring]
    have hX := mdiff_X2 w; have hS1 := sDiff ((w : ℂ) - 2) hX
    have hS2 : MDiff (iteratedSerreDerivative ((w : ℂ) - 2) 2 (X_depth2 w)) := by
      rw [iteratedSerreDerivative_two]; exact sDiff _ hS1
    have hIS2 : serreDerivative ((w : ℂ) + 4) (serreDerivative ((w : ℂ) + 2) (X_depth2 (w + 4))) =
        (((w : ℂ) + 4) ^ 2 / (768 * ((w : ℂ) + 1) * ((w : ℂ) + 3))) •
          (E₄f * iteratedSerreDerivative ((w : ℂ) - 2) 2 (X_depth2 w) -
            (((w : ℂ) + 3) / 6) • (E₆f * serreDerivative ((w : ℂ) - 2) (X_depth2 w)) +
            (((w : ℂ) + 1) / 12) • (E₄f ^ 2 * X_depth2 w)) := by
      have ht1 := serreDerivative_E4_mul ((w : ℂ) + 4) hS1
      have ht2 := serreDerivative_E6_mul ((w : ℂ) + 4) hX
      rw [show (w : ℂ) + 4 - 4 = (w : ℂ) by ring] at ht1
      rw [show (w : ℂ) + 4 - 6 = (w : ℂ) - 2 by ring] at ht2
      rw [serre_X_depth2_add_four_of_ih hw_ge hw_4 ih,
        S_smul _ _ ((E4_mdiff.mul hS1).sub ((E6_mdiff.mul hX).const_smul _)),
        S_sub _ (E4_mdiff.mul hS1) ((E6_mdiff.mul hX).const_smul _), S_smul _ _ (E6_mdiff.mul hX),
        ht1, ht2, iteratedSerreDerivative_two, show (w : ℂ) - 2 + 2 = (w : ℂ) by ring]
      ext τ; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply,
        smul_eq_mul]; ring
    have hu1 := serreDerivative_E4_mul ((w : ℂ) + 6) hS2
    rw [show (w : ℂ) + 6 - 4 = (w : ℂ) + 2 by ring, ih_unfold ih] at hu1
    have hu2 := serreDerivative_E6_mul ((w : ℂ) + 6) hS1
    rw [show (w : ℂ) + 6 - 6 = (w : ℂ) by ring] at hu2
    have hu3 : serreDerivative ((w : ℂ) + 6) (E₄f ^ 2 * X_depth2 w) = (-2 / 3 : ℂ) • (E₄f * E₆f) *
        X_depth2 w + E₄f ^ 2 * serreDerivative ((w : ℂ) - 2) (X_depth2 w) := by
      rw [show (w : ℂ) + 6 = 8 + ((w : ℂ) - 2) by ring,
        serreDerivative_mul 8 ((w : ℂ) - 2) (E4_mdiff.pow 2) hX, serreDerivative_eight_E4_sq]
    have hB1 := (E4_mdiff.mul hS2).sub ((E6_mdiff.mul hS1).const_smul (((w : ℂ) + 3) / 6))
    have hB2 := ((E4_mdiff.pow 2).mul hX).const_smul (((w : ℂ) + 1) / 12)
    rw [iteratedSerreDerivative_succ _ 2, Nat.cast_ofNat,
      show ((w + 4 : ℕ) : ℂ) - 2 + 2 * 2 = (w : ℂ) + 6 by push_cast; ring,
      iteratedSerreDerivative_two, show ((w + 4 : ℕ) : ℂ) - 2 + 2 = (w : ℂ) + 4 by push_cast; ring,
      show ((w + 4 : ℕ) : ℂ) - 2 = (w : ℂ) + 2 by push_cast; ring, hIS2, S_smul _ _ (hB1.add hB2),
      S_add _ hB1 hB2, S_sub _ (E4_mdiff.mul hS2) ((E6_mdiff.mul hS1).const_smul _),
      S_smul _ _ (E6_mdiff.mul hS1), S_smul _ _ ((E4_mdiff.pow 2).mul hX), hu1, hu2, hu3,
      serre_X_depth2_add_four_of_ih hw_ge hw_4 ih, d2eq1 hw_ge hw_4,
      iteratedSerreDerivative_two, show (w : ℂ) - 2 + 2 = (w : ℂ) by ring]
    ext τ; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply,
      smul_eq_mul, Nat.cast_add, Nat.cast_ofNat]; field_simp; ring
/-- Third depth-`2` Grabner recurrence for `X_{w + 2, 2}` in terms of `X_{w - 2, 2}` (`12 ≤ w`,
`4 ∣ w`). -/
theorem d2eq3 {w : ℕ} (hw : 12 ≤ w) (h4 : 4 ∣ w) : X_depth2 (w + 2) =
    ((3 * (w : ℂ) ^ 2) / (16 * ((w : ℂ) ^ 2 - 1) * ((w : ℂ) - 6) ^ 2)) •
      (((((w : ℂ) - 4) * ((w : ℂ) - 5)) / 36) • ((ModularForm.E₄ : ℍ → ℂ) * X_depth2 (w - 2)) -
        iteratedSerreDerivative ((w : ℂ) - 4) 2 (X_depth2 (w - 2))) := by
  set w₀ := w - 4; have hw₀_ge : 8 ≤ w₀ := (by omega); have hw₀_4 : 4 ∣ w₀ := (by omega)
  obtain ⟨hw0_1, _, hw0_3, _, hw0_5⟩ := w_denoms w₀
  have hw0_m2 : (w₀ : ℂ) - 2 ≠ 0 := fun h ↦ absurd
    (Nat.cast_injective (R := ℂ) (by simpa using sub_eq_zero.mp h : (w₀ : ℂ) = (2 : ℕ))) (by omega)
  have hS1 := sDiff ((w₀ : ℂ) - 2) (mdiff_X2 w₀)
  have hS2 : MDiff (iteratedSerreDerivative ((w₀ : ℂ) - 2) 2 (X_depth2 w₀)) := by
    rw [iteratedSerreDerivative_two]; exact sDiff _ hS1
  have hode := d2ode_serre (by omega : 4 ≤ w₀) hw₀_4; have hd2_wm2 := d2eq2 hw₀_ge hw₀_4
  have hd2_w := d2eq2 (by omega : 8 ≤ w₀ + 4) (by omega : 4 ∣ w₀ + 4)
  rw [show ((w₀ + 4 : ℕ) : ℂ) - 2 = (w₀ : ℂ) + 2 by push_cast; ring,
    show ((w₀ + 4 : ℕ) : ℂ) + 1 = (w₀ : ℂ) + 5 by push_cast; ring,
    serre_X_depth2_add_four_of_ih (by omega : 4 ≤ w₀) hw₀_4 hode] at hd2_w
  have hiter_wm2 : iteratedSerreDerivative (((w₀ + 4 : ℕ) : ℂ) - 4) 2 (X_depth2 (w₀ + 2)) =
      (6 / ((w₀ : ℂ) + 1)) • iteratedSerreDerivative ((w₀ : ℂ) - 2) 3 (X_depth2 w₀) := by
    rw [show ((w₀ + 4 : ℕ) : ℂ) - 4 = (w₀ : ℂ) by push_cast; ring, hd2_wm2,
      iteratedSerreDerivative_two, S_smul _ _ hS1,
      show serreDerivative (w₀ : ℂ) (serreDerivative ((w₀ : ℂ) - 2) (X_depth2 w₀)) =
        iteratedSerreDerivative ((w₀ : ℂ) - 2) 2 (X_depth2 w₀) by
          rw [iteratedSerreDerivative_two]; congr 1; ring,
      S_smul _ _ hS2, iteratedSerreDerivative_succ _ 2, Nat.cast_ofNat,
      show (w₀ : ℂ) - 2 + 2 * 2 = (w₀ : ℂ) + 2 by ring]
  rw [show w - 2 = w₀ + 2 by omega, show w = w₀ + 4 by omega, hd2_w, hiter_wm2, hode, hd2_wm2,
    show ((w₀ + 4 : ℕ) : ℂ) - 6 = (w₀ : ℂ) - 2 by push_cast; ring,
    show ((w₀ + 4 : ℕ) : ℂ) ^ 2 - 1 = ((w₀ : ℂ) + 3) * ((w₀ : ℂ) + 5) by push_cast; ring]
  ext τ; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul,
    Nat.cast_add, Nat.cast_ofNat]; field_simp; ring
/-- Third-order Ramanujan ODE satisfied by `X_{w, 2}` for `4 ≤ w` with `4 ∣ w`. -/
theorem d2ode2 {w : ℕ} (hw : 4 ≤ w) (h4 : 4 ∣ w) :
    D (D (D (X_depth2 w))) - ((w : ℂ) / 4) • (EisensteinSeries.E2 * D (D (X_depth2 w))) +
      (((w : ℂ) * ((w : ℂ) - 1)) / 4) • (D EisensteinSeries.E2 * D (X_depth2 w)) -
      (((w : ℂ) * ((w : ℂ) - 1) * ((w : ℂ) - 2)) / 24) •
        (D (D EisensteinSeries.E2) * X_depth2 w) = 0 := by
  have hX := mdiff_X2 w; have hDX := nDiff hX; have hDE2 := nDiff E2_mdifferentiable
  have hD2E2 : D (D E₂f) = (12⁻¹ : ℂ) • ((2 : ℂ) • (E₂f * ((12⁻¹ : ℂ) • (E₂f ^ 2 - E₄f))) -
      (3⁻¹ : ℂ) • (E₂f * E₄f - E₆f)) := by
    rw [normalizedDerivOfComplex_E₂, pow_two,
      D_smul _ _ ((E2_mdifferentiable.mul E2_mdifferentiable).sub E4_mdiff),
      D_sub _ _ (E2_mdifferentiable.mul E2_mdifferentiable) E4_mdiff,
      D_mul _ _ E2_mdifferentiable E2_mdifferentiable, normalizedDerivOfComplex_E₂,
      normalizedDerivOfComplex_E₄]; ext τ; simp [pow_two]; ring
  set S₁ := serreDerivative ((w : ℂ) - 2) (X_depth2 w); set S₂ := serreDerivative (w : ℂ) S₁
  have hS1_eq : S₁ = _ := serre_eq_D_sub _ _; have hDS1 : D S₁ = _ := D_serre ((w : ℂ) - 2) hX
  have hS2_eq : S₂ = _ := serre_eq_D_sub _ _; have hDS2 : D S₂ = _ := D_serre (w : ℂ) (sDiff _ hX)
  have hD2S1 : D (D S₁) = D (D (D (X_depth2 w))) - (((w : ℂ) - 2) * 12⁻¹) •
      ((D (D E₂f) * X_depth2 w + D E₂f * D (X_depth2 w)) +
        (D E₂f * D (X_depth2 w) + E₂f * D (D (X_depth2 w)))) := by
    rw [hDS1, D_sub _ _ (nDiff hDX) (((hDE2.mul hX).add (E2_mdifferentiable.mul hDX)).const_smul _),
      D_smul _ _ ((hDE2.mul hX).add (E2_mdifferentiable.mul hDX)),
      D_add _ _ (hDE2.mul hX) (E2_mdifferentiable.mul hDX),
      D_mul _ _ hDE2 hX, D_mul _ _ E2_mdifferentiable hDX]
  have hode := ih_unfold (d2ode_serre hw h4)
  rw [iteratedSerreDerivative_two, show (w : ℂ) - 2 + 2 = (w : ℂ) by ring] at hode
  ext τ; have hτ := congrFun hode τ
  change serreDerivative ((w : ℂ) + 2) S₂ τ = (((3 * (w : ℂ) ^ 2 - 4) / 144) • (E₄f * S₁) +
    (((w : ℂ) + 1) * ((w : ℂ) - 2) ^ 2 / 864) • (E₆f * X_depth2 w)) τ at hτ
  rw [serreDerivative_apply, hDS2, hD2S1, hS2_eq, hDS1, hS1_eq, hD2E2,
    normalizedDerivOfComplex_E₂] at hτ; rw [hD2E2, normalizedDerivOfComplex_E₂]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, Pi.zero_apply,
    smul_eq_mul] at hτ ⊢; linear_combination hτ

/-! ### 3. Vanishing Order, Subleading Coefficient, Extremality, and Uniqueness -/

private lemma qAn {w : ℤ} {s : ℕ} {F : ℍ → ℂ} (hF : F ∈ QM w s) :
    AnalyticAt ℂ (cuspFunction 1 F) 0 :=
  analyticAt_cuspFunction_of_mem_quasiModularSubmodule (by trivial) hF
private lemma qAn_smul {F : ℍ → ℂ} (hF : AnalyticAt ℂ (cuspFunction 1 F) 0) (c : ℂ) :
    AnalyticAt ℂ (cuspFunction 1 (c • F)) 0 := by
  rw [UpperHalfPlane.cuspFunction_smul hF.continuousAt]; exact (analyticAt_const (v := c)).smul hF
private lemma qAn_add {F G : ℍ → ℂ} (hF : AnalyticAt ℂ (cuspFunction 1 F) 0)
    (hG : AnalyticAt ℂ (cuspFunction 1 G) 0) : AnalyticAt ℂ (cuspFunction 1 (F + G)) 0 := by
  rw [UpperHalfPlane.cuspFunction_add hF.continuousAt hG.continuousAt]; exact hF.add hG
private lemma qAn_sub {F G : ℍ → ℂ} (hF : AnalyticAt ℂ (cuspFunction 1 F) 0)
    (hG : AnalyticAt ℂ (cuspFunction 1 G) 0) : AnalyticAt ℂ (cuspFunction 1 (F - G)) 0 := by
  rw [UpperHalfPlane.cuspFunction_sub hF.continuousAt hG.continuousAt]; exact hF.sub hG
private lemma qCoeff_smul {F : ℍ → ℂ} (hF : AnalyticAt ℂ (cuspFunction 1 F) 0) (c : ℂ) (n : ℕ) :
    (qExpansion 1 (c • F)).coeff n = c * (qExpansion 1 F).coeff n := by
  rw [UpperHalfPlane.qExpansion_smul hF, PowerSeries.coeff_smul, smul_eq_mul]
private lemma qCoeff_add {F G : ℍ → ℂ} (hF : AnalyticAt ℂ (cuspFunction 1 F) 0)
    (hG : AnalyticAt ℂ (cuspFunction 1 G) 0) (n : ℕ) :
    (qExpansion 1 (F + G)).coeff n = (qExpansion 1 F).coeff n + (qExpansion 1 G).coeff n := by
  rw [UpperHalfPlane.qExpansion_add hF hG, map_add]
private lemma qCoeff_sub {F G : ℍ → ℂ} (hF : AnalyticAt ℂ (cuspFunction 1 F) 0)
    (hG : AnalyticAt ℂ (cuspFunction 1 G) 0) (n : ℕ) :
    (qExpansion 1 (F - G)).coeff n = (qExpansion 1 F).coeff n - (qExpansion 1 G).coeff n := by
  rw [UpperHalfPlane.qExpansion_sub hF hG, map_sub]
private lemma qCoeff_D {w : ℤ} {s : ℕ} {F : ℍ → ℂ} (hF : F ∈ QM w s) (n : ℕ) :
    (qExpansion 1 (D F)).coeff n = (n : ℂ) * (qExpansion 1 F).coeff n :=
  qExpansion_one_normalizedDerivOfComplex_coeff
    (periodic_one_of_mem_quasiModularSubmodule (by trivial) hF)
    (mdifferentiable_of_mem_quasiModularSubmodule hF)
    (isBoundedAtImInfty_of_mem_quasiModularSubmodule (by trivial) hF) n
private lemma D_van {w : ℤ} {s m : ℕ} {F : ℍ → ℂ} (hF : F ∈ QM w s)
    (hv : ∀ j < m, (qExpansion 1 F).coeff j = 0) : ∀ j < m, (qExpansion 1 (D F)).coeff j = 0 :=
  fun j hj ↦ by rw [qCoeff_D hF, hv j hj, mul_zero]
private lemma qExpansion_E4_zero_one :
    (qExpansion 1 E₄f).coeff 0 = 1 ∧ (qExpansion 1 E₄f).coeff 1 = 240 := by
  refine ⟨?_, ?_⟩
  · rw [TauCeti.ModularForm.qExpansion_E₄_eq]; simp only [map_add, map_mul, map_one, map_ofNat,
      PowerSeries.coeff_one, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_map,
      TauCeti.coeff_divisorSumSeries]; simp
  · rw [TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero one_ne_zero]
    simp [show sigma 3 1 = 1 by decide]
private lemma mul_coeff_of_vanish {w₁ w₂ : ℤ} {s₁ s₂ m : ℕ} {A B : ℍ → ℂ}
    (hA : A ∈ QM w₁ s₁) (hB : B ∈ QM w₂ s₂) (hB_van : ∀ j < m, (qExpansion 1 B).coeff j = 0) :
    (∀ j < m, (qExpansion 1 (A * B)).coeff j = 0) ∧
      (qExpansion 1 (A * B)).coeff m = (qExpansion 1 A).coeff 0 * (qExpansion 1 B).coeff m ∧
      (qExpansion 1 (A * B)).coeff (m + 1) = (qExpansion 1 A).coeff 0 *
        (qExpansion 1 B).coeff (m + 1) + (qExpansion 1 A).coeff 1 * (qExpansion 1 B).coeff m := by
  rw [UpperHalfPlane.qExpansion_mul (qAn hA) (qAn hB)]; refine ⟨fun j hj ↦ ?_, ?_, ?_⟩
  · rw [PowerSeries.coeff_mul]; exact Finset.sum_eq_zero fun p hp ↦ by
      rw [Finset.mem_antidiagonal] at hp; rw [hB_van p.2 (by omega), mul_zero]
  · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, m)]
    · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
      rcases Nat.eq_zero_or_pos p.1 with h0 | _
      · exact absurd (Prod.ext h0 (by omega)) hne
      · rw [hB_van p.2 (by omega), mul_zero]
    · simp
  · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; dsimp only
    rcases m with _ | m'; · simp [Finset.sum_range_succ]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : (∑ k ∈ Finset.range (m' + 1), (qExpansion 1 A).coeff (k + 1 + 1) *
        (qExpansion 1 B).coeff (m' + 1 + 1 - (k + 1 + 1))) = 0 := Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_range] at hk; rw [hB_van _ (by omega), mul_zero]
    rw [hrest, zero_add, tsub_zero, Nat.add_sub_cancel_right]; ring
private lemma serre_coeff_of_vanish {w : ℤ} {s m : ℕ} {F : ℍ → ℂ} (hF : F ∈ QM w s)
    (hF_van : ∀ j < m, (qExpansion 1 F).coeff j = 0) (k : ℂ) :
    (∀ j < m, (qExpansion 1 (serreDerivative k F)).coeff j = 0) ∧
      (qExpansion 1 (serreDerivative k F)).coeff m = ((m : ℂ) - k / 12) * (qExpansion 1 F).coeff m ∧
      (qExpansion 1 (serreDerivative k F)).coeff (m + 1) = ((m + 1 : ℂ) - k / 12) *
        (qExpansion 1 F).coeff (m + 1) + 2 * k * (qExpansion 1 F).coeff m := by
  have hqs := qExpansion_one_serreDerivative_coeff
    (periodic_one_of_mem_quasiModularSubmodule (by trivial) hF)
    (mdifferentiable_of_mem_quasiModularSubmodule hF)
    (isBoundedAtImInfty_of_mem_quasiModularSubmodule (by trivial) hF) k
  refine ⟨fun j hj ↦ ?_, ?_, ?_⟩
  · rw [hqs, hF_van j hj, mul_zero, zero_add, Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; rw [hF_van (j - i) (by omega), mul_zero], mul_zero]
  · rw [hqs, Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; rw [hF_van (m - i) (by omega), mul_zero], mul_zero, add_zero]
  · rw [hqs, Finset.sum_eq_single 1]; · simp [show sigma 1 1 = 1 by decide]
    · intro i hi hne; rw [Finset.mem_Icc] at hi; rw [hF_van (m + 1 - i) (by omega), mul_zero]
    · intro h1; exact (h1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).elim
private lemma subleading_coeff_of_d2ode2 {w : ℕ} (hw : 4 ≤ w) (h4 : 4 ∣ w)
    (hvan : ∀ j < w / 4, (qExpansion 1 (X_depth2 w)).coeff j = 0)
    (hlead : (qExpansion 1 (X_depth2 w)).coeff (w / 4) = 1) :
    (qExpansion 1 (X_depth2 w)).coeff (w / 4 + 1) =
      (2 * (w : ℂ) * ((w : ℂ) ^ 2 + 12 * (w : ℂ) - 16)) / ((w : ℂ) + 4) ^ 2 := by
  obtain ⟨m, rfl⟩ := h4; rw [show 4 * m / 4 = m by omega] at hvan hlead ⊢
  have hX : X_depth2 (4 * m) ∈ QM (4 * m : ℕ) 2 :=
    X_depth2_mem_quasiModularSubmodule ⟨2 * m, by ring⟩ hw (by omega)
  have hDX := dMem hX; have hD2X := dMem hDX; have hD3X := dMem hD2X
  have hE2 := ModularForm.E2_mem_quasiModularSubmodule ⊤; have hDE2 := dMem hE2
  have hD2E2 := dMem hDE2
  have hE2_0 : (qExpansion 1 E₂f).coeff 0 = 1 := by simp [qExpansion_one_E2_coeff 0]
  have hE2_1 : (qExpansion 1 E₂f).coeff 1 = -24 := by
    simp [qExpansion_one_E2_coeff 1, show sigma 1 1 = 1 by decide]
  have hp1 := (mul_coeff_of_vanish hE2 hD2X (D_van hDX (D_van hX hvan))).2.2
  have hp2 := (mul_coeff_of_vanish hDE2 hDX (D_van hX hvan)).2.2
  have hp3 := (mul_coeff_of_vanish hD2E2 hX hvan).2.2
  rw [hE2_0, hE2_1, qCoeff_D hDX (m + 1), qCoeff_D hX (m + 1), qCoeff_D hDX m, qCoeff_D hX m,
    hlead] at hp1
  rw [qCoeff_D hE2 0, qCoeff_D hE2 1, hE2_1, qCoeff_D hX (m + 1), qCoeff_D hX m, hlead] at hp2
  rw [qCoeff_D hDE2 0, qCoeff_D hDE2 1, qCoeff_D hE2 1, hE2_1, hlead] at hp3
  have ha1 := qAn (mMem hE2 hD2X); have ha2 := qAn (mMem hDE2 hDX); have ha3 := qAn (mMem hD2E2 hX)
  have hzero := congrArg (fun G ↦ (qExpansion 1 G).coeff (m + 1)) (d2ode2 hw ⟨m, rfl⟩)
  rw [qCoeff_sub (qAn_add (qAn_sub (qAn hD3X) (qAn_smul ha1 _)) (qAn_smul ha2 _)) (qAn_smul ha3 _),
    qCoeff_add (qAn_sub (qAn hD3X) (qAn_smul ha1 _)) (qAn_smul ha2 _),
    qCoeff_sub (qAn hD3X) (qAn_smul ha1 _), UpperHalfPlane.qExpansion_zero, _root_.map_zero,
    qCoeff_D hD2X, qCoeff_D hDX, qCoeff_D hX, qCoeff_smul ha1, qCoeff_smul ha2, qCoeff_smul ha3,
    hp1, hp2, hp3] at hzero
  obtain ⟨_, _, _, hw4_ne, _⟩ := w_denoms (4 * m)
  push_cast at hw4_ne hzero ⊢; field_simp [hw4_ne]; linear_combination (4 : ℂ) * hzero
private lemma vanish_and_lead_mul4 {w : ℕ} (hw : 4 ≤ w) (h4 : 4 ∣ w) :
    (∀ j < w / 4, (qExpansion 1 (X_depth2 w)).coeff j = 0) ∧
      (qExpansion 1 (X_depth2 w)).coeff (w / 4) = 1 := by
  obtain ⟨m, rfl⟩ := h4; obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  clear hw; induction k with
  | zero =>
    rw [show 4 * (0 + 1) = 4 from rfl, show 4 / 4 = 1 from rfl, X_depth2_four_eq]
    exact ⟨fun j hj ↦ Nat.lt_one_iff.mp hj ▸ X4_2_eq_neg_deriv_E2.2.1,
      by simpa using X4_2_eq_neg_deriv_E2.2.2 0⟩
  | succ k ih =>
    set w := 4 * (k + 1); have hw_ge : 4 ≤ w := (by omega); have hw_4 : 4 ∣ w := ⟨k + 1, rfl⟩
    have hc1 := subleading_coeff_of_d2ode2 hw_ge hw_4 ih.1 ih.2
    rw [show w / 4 = k + 1 by omega] at ih hc1; obtain ⟨hvan, hlead⟩ := ih
    rw [show 4 * (k + 1 + 1) = w + 4 by ring, show (w + 4) / 4 = k + 1 + 1 by omega]
    have hX : X_depth2 w ∈ QM w 2 :=
      X_depth2_mem_quasiModularSubmodule ⟨2 * (k + 1), by dsimp [w]; ring⟩ hw_ge (by omega)
    have hS2_an : AnalyticAt ℂ (cuspFunction 1
        (serreDerivative (w : ℂ) (serreDerivative ((w : ℂ) - 2) (X_depth2 w)))) 0 := by
      have hm := qAn (iterSerre2_mem_depth2 hX)
      rwa [iteratedSerreDerivative_two, show (w : ℂ) - 2 + 2 = (w : ℂ) by ring] at hm
    have hE4X_an := qAn (mMem E4_mem hX); have hE4X_c := mul_coeff_of_vanish E4_mem hX hvan
    have hS1_c := serre_coeff_of_vanish hX hvan ((w : ℂ) - 2)
    have hS2_c := serre_coeff_of_vanish (serre_mem_depth2 hX) hS1_c.1 (w : ℂ)
    have hFormula (n : ℕ) := by
      have h := congrArg (fun G ↦ (qExpansion 1 G).coeff n) (d2eq1 hw_ge hw_4)
      rwa [iteratedSerreDerivative_two, show (w : ℂ) - 2 + 2 = (w : ℂ) by ring,
        qCoeff_smul (qAn_sub (qAn_smul hE4X_an _) hS2_an), qCoeff_sub (qAn_smul hE4X_an _) hS2_an,
        qCoeff_smul hE4X_an] at h
    have hw_cast : (w : ℂ) = 4 * ((k : ℂ) + 1) := by dsimp [w]; push_cast; rfl
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · rw [hFormula j, hE4X_c.1 j hlt, hS2_c.1 j hlt, mul_zero, sub_zero, mul_zero]
      · rw [hFormula (k + 1), hE4X_c.2.1, qExpansion_E4_zero_one.1, hlead, one_mul, mul_one,
          hS2_c.2.1, hS1_c.2.1, hlead, hw_cast]; push_cast; ring
    · obtain ⟨hw1, hw2, hw3, _, _⟩ := w_denoms w; obtain ⟨_, hk2, _, _, _⟩ := w_denoms k
      rw [hFormula (k + 1 + 1), hE4X_c.2.2, qExpansion_E4_zero_one.1, qExpansion_E4_zero_one.2,
        hlead, hS2_c.2.2, hS1_c.2.2, hS1_c.2.1, hlead, hc1, hw_cast]; rw [hw_cast] at hw1 hw2 hw3
      rw [show 4 * ((k : ℂ) + 1) + 4 = 4 * ((k : ℂ) + 2) by ring]; push_cast; field_simp; ring
/-- Cusp vanishing order `w / 4` and leading coefficient `1` of `X_{w, 2}` (`w ≥ 4`, `w ≠ 6`). -/
theorem X_depth2_qExpansion_vanish_and_lead {w : ℕ} (hw_even : Even w) (hw : 4 ≤ w)
    (hne6 : w ≠ 6) : (∀ j < w / 4, (qExpansion 1 (X_depth2 w)).coeff j = 0) ∧
      (qExpansion 1 (X_depth2 w)).coeff (w / 4) = 1 := by
  obtain ⟨r, rfl⟩ := hw_even; by_cases h4 : (r + r) % 4 = 0
  · exact vanish_and_lead_mul4 hw (Nat.dvd_of_mod_eq_zero h4)
  · set w₀ := 4 * ((r + r) / 4); have hw₀_ge : 8 ≤ w₀ := (by omega)
    have hw₀_4 : 4 ∣ w₀ := ⟨(r + r) / 4, rfl⟩
    obtain ⟨hv, hl⟩ := vanish_and_lead_mul4 (by omega : 4 ≤ w₀) hw₀_4
    have hX₀ : X_depth2 w₀ ∈ QM w₀ 2 := X_depth2_mem_quasiModularSubmodule
      ⟨2 * ((r + r) / 4), by dsimp [w₀]; ring⟩ (by omega) (by omega)
    have hS1 := qAn (serre_mem_depth2 hX₀); have hsc := serre_coeff_of_vanish hX₀ hv ((w₀ : ℂ) - 2)
    rw [show r + r = w₀ + 2 by omega, show (w₀ + 2) / 4 = w₀ / 4 by omega]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rw [d2eq2 hw₀_ge hw₀_4, qCoeff_smul hS1, hsc.1 j hj, mul_zero]
    · obtain ⟨hw0_1, _, _, _, _⟩ := w_denoms w₀
      have hw0_div : (w₀ : ℂ) = 4 * ((w₀ / 4 : ℕ) : ℂ) := by
        exact_mod_cast (show w₀ = 4 * (w₀ / 4) by omega)
      rw [d2eq2 hw₀_ge hw₀_4, qCoeff_smul hS1, hsc.2.1, hl, mul_one]
      rw [hw0_div] at hw0_1 ⊢; field_simp [hw0_1]; ring
/-- Subleading `(w / 4 + 1)`-st Fourier coefficient of `X_{w, 2}` for `4 ≤ w` with `4 ∣ w`. -/
theorem X_depth2_qExpansion_subleading_coeff {w : ℕ} (hw : 4 ≤ w) (h4 : 4 ∣ w) :
    (qExpansion 1 (X_depth2 w)).coeff (w / 4 + 1) =
      (2 * (w : ℂ) * ((w : ℂ) ^ 2 + 12 * (w : ℂ) - 16)) / ((w : ℂ) + 4) ^ 2 :=
  let ⟨hv, hl⟩ := vanish_and_lead_mul4 hw h4; subleading_coeff_of_d2ode2 hw h4 hv hl
/-- Replacing `(w + 4)²` by `w²` in the depth-`2` weight-`(w + 4)` recurrence at `w = 4` yields
`q²`-coefficient `1 / 4 ≠ 1`. -/
theorem d2eq1_grabner_uncorrected_coeff_two :
    (qExpansion 1 (((3 * ((4 : ℂ) ^ 2)) / (16 * (4 + 1 : ℂ) * ((4 + 2 : ℂ) ^ 2) * (4 + 3 : ℂ))) •
      ((((4 : ℂ) * (4 + 1 : ℂ)) / 36) • ((ModularForm.E₄ : ℍ → ℂ) * X_depth2 4) -
        iteratedSerreDerivative ((4 : ℂ) - 2) 2 (X_depth2 4)))).coeff 2 = 1 / 4 := by
  trans (qExpansion 1 ((1 / 4 : ℂ) • X_depth2 8)).coeff 2
  · congr 2; have hd := d2eq1 (w := 4) (le_refl 4) (dvd_refl 4)
    rw [show 4 + 4 = 8 from rfl] at hd; push_cast at hd; rw [hd, smul_smul]; congr 1; norm_num
  · have hmem := qAn (X_depth2_mem_quasiModularSubmodule (w := 8) ⟨4, rfl⟩ (by decide) (by decide))
    have hl := (X_depth2_qExpansion_vanish_and_lead (w := 8) ⟨4, rfl⟩ (by decide) (by decide)).2
    norm_num at hl; rw [qCoeff_smul hmem, hl, mul_one]
/-- Strict depth `X_{w, 2} ∉ \QM_w^1` for all even weights `w ≥ 4` with `w ≠ 6`. -/
theorem X_depth2_notMem_quasiModularSubmodule_depth_one {w : ℕ} (hw_even : Even w) (hw : 4 ≤ w)
    (hne6 : w ≠ 6) : X_depth2 w ∉ ModularForm.quasiModularSubmodule ⊤ w 1 := by
  by_cases hw4 : w = 4
  · subst hw4; rw [X_depth2_four_eq]; exact (notMemLowerDepth_succ 4 1 X4_2).mp
      (isExtremalQuasiModular_iff.mp (isNormalizedExtremalQuasiModular_iff.mp lem_lowpos.1.1).1).2.1
  · obtain ⟨r, hr⟩ := hw_even; intro hmem1
    obtain ⟨hvan, hlead⟩ := X_depth2_qExpansion_vanish_and_lead ⟨r, hr⟩ hw hne6
    have hX1 := X_depth1_mem_quasiModularSubmodule ⟨r, hr⟩ (by omega)
    obtain ⟨hvan1, hlead1⟩ := X_depth1_qExpansion_vanish_and_lead ⟨r, hr⟩ (by omega)
    set G := X_depth2 w + X_depth1 w
    have hG_van : ∀ j < w / 6, (qExpansion 1 G).coeff j = 0 := fun j hj ↦ by
      rw [qCoeff_add (qAn hmem1) (qAn hX1), hvan j (by omega), hvan1 j hj, add_zero]
    have hG_lead : (qExpansion 1 G).coeff (w / 6) = 1 := by
      rw [qCoeff_add (qAn hmem1) (qAn hX1), hvan (w / 6) (by omega), hlead1, zero_add]
    have hG_not0 : G ∉ QM w 0 := fun hm0 ↦ by
      obtain ⟨g, hg⟩ := ModularForm.mem_quasiModularSubmodule_zero_iff.mp hm0
      let f : ModularForm 𝒮ℒ w := g.mcast rfl (MonoidHom.range_eq_map _)
      have hf_eq : (f : ℍ → ℂ) = G := hg
      have hf0 : f = 0 := ModularForm.sturm_bound_levelOne_nat (lt_of_lt_of_le
        (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self (w / 12)))
        (PowerSeries.nat_le_order _ (w / 12 + 1) fun j hj ↦ hf_eq ▸ hG_van j (by omega)))
      exact one_ne_zero (hG_lead.symm.trans (by rw [← hf_eq]; simp [hf0, qExpansion_zero]))
    have hG_norm : IsNormalizedExtremalQuasiModular w 1 G := by
      rw [isNormalizedExtremalQuasiModular_iff, isExtremalQuasiModular_iff,
        finrank_quasiModularSubmodule_depth_one ⟨r, hr⟩ (by omega)]
      simp only [Nat.add_sub_cancel, notMemLowerDepth_succ]
      exact ⟨⟨Submodule.add_mem _ hmem1 hX1, hG_not0, hG_van, hG_lead ▸ one_ne_zero⟩, hG_lead⟩
    have hX2_0 : X_depth2 w = 0 := by
      ext τ; have h := congrFun (cor_kkd1_normalized ⟨r, hr⟩ (by omega) hG_norm).1 τ
      dsimp [G] at h; simp at h ⊢; linear_combination h
    rw [hX2_0, UpperHalfPlane.qExpansion_zero, _root_.map_zero] at hlead; exact zero_ne_one hlead
private lemma exists_unitriangular_basis_depth_two {w : ℕ} (hw_even : Even w) (hw : 4 ≤ w) :
    ∃ B : Fin (w / 4 + 1) → (ℍ → ℂ), (∀ i, B i ∈ QM w 2) ∧
      (∀ i j : Fin (w / 4 + 1), j < i → (qExpansion 1 (B i)).coeff j = 0) ∧
      (∀ i : Fin (w / 4 + 1), (qExpansion 1 (B i)).coeff i ≠ 0) := by
  let B : Fin (w / 4 + 1) → (ℍ → ℂ) := fun i ↦
    if (i : ℕ) = 0 then eisensteinMonomialConstOne w else if w = 6 then X6_1
    else if (i : ℕ) = w / 4 then X_depth2 w
    else eisensteinMonomialConstOne (w - 4 * (i : ℕ)) * X_depth2 (4 * (i : ℕ))
  have hB (i : Fin (w / 4 + 1)) : B i ∈ QM w 2 ∧
      (∀ j < (i : ℕ), (qExpansion 1 (B i)).coeff j = 0) ∧ (qExpansion 1 (B i)).coeff i = 1 := by
    by_cases hi0 : (i : ℕ) = 0
    · obtain ⟨hm, hc⟩ := eisensteinMonomialConstOne_mem_and_coeff_zero hw_even (by omega)
      dsimp only [B]; simp only [hi0, ↓reduceIte]
      exact ⟨ModularForm.mono_depth_quasiModularSubmodule (by omega : 0 ≤ 2) hm,
        fun _ hj ↦ absurd hj (Nat.not_lt_zero _), hc⟩
    · by_cases hw6 : w = 6
      · subst hw6; dsimp only [B]; simp only [hi0, ↓reduceIte]; rw [show (i : ℕ) = 1 by omega]
        exact ⟨ModularForm.mono_depth_quasiModularSubmodule (by omega : 1 ≤ 2) X6_1_mem,
          fun j hj ↦ Nat.lt_one_iff.mp hj ▸ X6_1_eq_deriv_E4.2.1,
          by simpa using X6_1_eq_deriv_E4.2.2 0⟩
      · by_cases hit : (i : ℕ) = w / 4
        · dsimp only [B]; simp only [hi0, ↓reduceIte]; simp only [hw6, hit, ↓reduceIte]
          exact ⟨X_depth2_mem_quasiModularSubmodule hw_even hw hw6,
            X_depth2_qExpansion_vanish_and_lead hw_even hw hw6⟩
        · obtain ⟨r, hr⟩ := hw_even; have he_4i : Even (4 * (i : ℕ)) := ⟨2 * (i : ℕ), by omega⟩
          obtain ⟨hm1, hc1⟩ := eisensteinMonomialConstOne_mem_and_coeff_zero
            (k := w - 4 * (i : ℕ)) ⟨r - 2 * (i : ℕ), by omega⟩ (by omega)
          have hm2 := X_depth2_mem_quasiModularSubmodule he_4i (by omega) (by omega)
          obtain ⟨hv2, hl2⟩ := X_depth2_qExpansion_vanish_and_lead he_4i (by omega) (by omega)
          rw [show 4 * (i : ℕ) / 4 = (i : ℕ) by omega] at hv2 hl2
          have hp := mul_coeff_of_vanish hm1 hm2 hv2; have hmul := mMem hm1 hm2
          rw [show ((w - 4 * (i : ℕ) : ℕ) : ℤ) + ((4 * (i : ℕ) : ℕ) : ℤ) = (w : ℤ) by omega,
            zero_add] at hmul
          dsimp only [B]; simp only [hi0, hw6, hit, ↓reduceIte]
          exact ⟨hmul, hp.1, by rw [hp.2.1, hc1, hl2, one_mul]⟩
  exact ⟨B, fun i ↦ (hB i).1, fun i j hji ↦ (hB i).2.1 j hji, fun i ↦ (hB i).2.2 ▸ one_ne_zero⟩
/-- Vanishing of any `F ∈ \QM_w^2` (`w ≥ 4` even) whose `q`-coefficients vanish up to `w / 4`. -/
theorem eq_zero_of_mem_quasiModularSubmodule_depth_two_of_qExpansion_vanish {w : ℕ}
    (hw_even : Even w) (hw : 4 ≤ w) {F : ℍ → ℂ} (hF : F ∈ ModularForm.quasiModularSubmodule ⊤ w 2)
    (hvan : ∀ j ≤ w / 4, (qExpansion 1 F).coeff j = 0) : F = 0 := by
  obtain ⟨B, hB_mem, hB_lt, hB_diag⟩ := exists_unitriangular_basis_depth_two hw_even hw
  exact eq_zero_of_qExpansion_coeffs_eq_zero_of_unitriangular
    (finrank_quasiModularSubmodule_depth_two hw_even hw) hB_mem hB_lt hB_diag hF
    fun j hj ↦ hvan j (Nat.le_of_lt_succ hj)
/-- Normalized extremality `IsNormalizedExtremalQuasiModular w 2 (X_depth2 w)` (`w ≠ 6`). -/
theorem X_depth2_isNormalizedExtremal {w : ℕ} (hw_even : Even w) (hw : 4 ≤ w) (hne6 : w ≠ 6) :
    IsNormalizedExtremalQuasiModular w 2 (X_depth2 w) := by
  obtain ⟨hvan, hlead⟩ := X_depth2_qExpansion_vanish_and_lead hw_even hw hne6
  rw [isNormalizedExtremalQuasiModular_iff, isExtremalQuasiModular_iff,
    finrank_quasiModularSubmodule_depth_two hw_even hw]
  simp only [Nat.add_sub_cancel, notMemLowerDepth_succ]
  exact ⟨⟨X_depth2_mem_quasiModularSubmodule hw_even hw hne6,
    X_depth2_notMem_quasiModularSubmodule_depth_one hw_even hw hne6,
    hvan, hlead ▸ one_ne_zero⟩, hlead⟩
/-- Uniqueness of normalized extremal quasimodular forms of depth `2` for even `w ≥ 4`, `w ≠ 6`. -/
theorem eq_X_depth2_of_isNormalizedExtremal {w : ℕ} (hw_even : Even w) (hw : 4 ≤ w)
    (hne6 : w ≠ 6) {F : ℍ → ℂ} (hF : IsNormalizedExtremalQuasiModular w 2 F) : F = X_depth2 w := by
  obtain ⟨B, hB_mem, hB_lt, hB_diag⟩ := exists_unitriangular_basis_depth_two hw_even hw
  exact IsNormalizedExtremalQuasiModular.unique_of_unitriangular
    (finrank_quasiModularSubmodule_depth_two hw_even hw) hB_mem hB_lt hB_diag
    hF (X_depth2_isNormalizedExtremal hw_even hw hne6)

/-! ### 4. Explicit Eisenstein Formulas (Table 1) and Derivative Positivity -/

/-- Explicit Eisenstein formula `X_{8, 2} = (-7 E₂² E₄ + 2 E₂ E₆ + 5 E₄²) / 362880`. -/
theorem X8_2_eq_eisenstein : X_depth2 8 = (1 / 362880 : ℂ) •
    (-7 • (EisensteinSeries.E2 ^ 2 * (ModularForm.E₄ : ℍ → ℂ)) +
      2 • (EisensteinSeries.E2 * (ModularForm.E₆ : ℍ → ℂ)) + 5 • (ModularForm.E₄ : ℍ → ℂ) ^ 2) := by
  have hd := d2eq1 (w := 4) (le_refl 4) (dvd_refl 4); rw [show 4 + 4 = 8 from rfl] at hd
  push_cast at hd; rw [X_depth2_four_eq, show (4 : ℂ) - 2 = 2 by norm_num,
    iteratedSerreDerivative_two, show (2 : ℂ) + 2 = 4 by norm_num, serre_four_two_X4_2] at hd
  rw [hd]; ext τ; simp [X4_2_apply]; ring
/-- Explicit Eisenstein formula `X8_2 = (-7 E₂² E₄ + 2 E₂ E₆ + 5 E₄²) / 362880`. -/
theorem X8_2_eq : X8_2 = (1 / 362880 : ℂ) •
    (-7 • (EisensteinSeries.E2 ^ 2 * (ModularForm.E₄ : ℍ → ℂ)) +
      2 • (EisensteinSeries.E2 * (ModularForm.E₆ : ℍ → ℂ)) + 5 • (ModularForm.E₄ : ℍ → ℂ) ^ 2) :=
  X8_2_def.trans X8_2_eq_eisenstein
/-- Rescaled identity `7560 X_{8, 2} = (-7 E₂² E₄ + 2 E₂ E₆ + 5 E₄²) / 48`. -/
theorem smul_7560_X8_2_eq : (7560 : ℂ) • X8_2 = (1 / 48 : ℂ) •
    (-7 • (EisensteinSeries.E2 ^ 2 * (ModularForm.E₄ : ℍ → ℂ)) +
      2 • (EisensteinSeries.E2 * (ModularForm.E₆ : ℍ → ℂ)) + 5 • (ModularForm.E₄ : ℍ → ℂ) ^ 2) := by
  rw [X8_2_eq, smul_smul]; congr 1; norm_num
/-- Derivative identity `D X_{8, 2} = 2 X_{4, 2} X_{6, 1}`. -/
theorem dx82 : D (X_depth2 8) = 2 • (X4_2 * X6_1) := by
  rw [deriv_four_monomials (-7 / 362880) (2 / 362880) (5 / 362880) 0 2 1 0 1 0 1 0 2 0 0 0 0
    (by rw [X8_2_eq_eisenstein]; ext τ; simp; ring)]
  simp only [deriv_eisenstein_monomial]; ext τ; simp [X4_2_apply, X6_1_apply]; ring
/-- Explicit Eisenstein formula `X_{10, 2} = (5 E₂² E₆ + 2 E₂ E₄² - 7 E₄ E₆) / 1088640`. -/
theorem X10_2_eq_eisenstein : X_depth2 10 = (1 / 1088640 : ℂ) •
    (5 • (EisensteinSeries.E2 ^ 2 * (ModularForm.E₆ : ℍ → ℂ)) +
      2 • (EisensteinSeries.E2 * (ModularForm.E₄ : ℍ → ℂ) ^ 2) -
      7 • ((ModularForm.E₄ : ℍ → ℂ) * (ModularForm.E₆ : ℍ → ℂ))) := by
  have hd := d2eq2 (w := 8) (le_refl 8) ⟨2, by ring⟩; rw [show 8 + 2 = 10 from rfl] at hd
  push_cast at hd; rw [serre_eq_D_sub, dx82, X8_2_eq_eisenstein] at hd
  rw [hd]; ext τ; simp [X4_2_apply, X6_1_apply]; ring
/-- Derivative identity `D X_{10, 2} = (8/9) X_{4, 2} X_{8, 1} + (10/9) X_{6, 1}²`. -/
theorem dx102 : D (X_depth2 10) = (8 / 9 : ℂ) • (X4_2 * X8_1) + (10 / 9 : ℂ) • X6_1 ^ 2 := by
  rw [deriv_four_monomials (5 / 1088640) (2 / 1088640) (-7 / 1088640) 0 2 0 1 1 2 0 0 1 1 0 0 0
    (by rw [X10_2_eq_eisenstein]; ext τ; simp; ring)]
  simp only [deriv_eisenstein_monomial]; ext τ; simp [X4_2_apply, X6_1_apply, X8_1_apply]; ring
/-- Formula `X_{12, 2} = (-77 E₂² E₄² + 34 E₂ E₄ E₆ + 50 E₄³ - 7 E₆²) / 798336000`. -/
theorem X12_2_eq_eisenstein : X_depth2 12 = (1 / 798336000 : ℂ) •
    (-77 • (EisensteinSeries.E2 ^ 2 * (ModularForm.E₄ : ℍ → ℂ) ^ 2) +
      34 • (EisensteinSeries.E2 * (ModularForm.E₄ : ℍ → ℂ) * (ModularForm.E₆ : ℍ → ℂ)) +
      50 • (ModularForm.E₄ : ℍ → ℂ) ^ 3 - 7 • (ModularForm.E₆ : ℍ → ℂ) ^ 2) := by
  have hd1 := d2eq1 (w := 8) (by omega) ⟨2, by ring⟩
  have hd2 := d2eq2 (w := 8) (le_refl 8) ⟨2, by ring⟩
  rw [show 8 + 4 = 12 from rfl] at hd1; rw [show 8 + 2 = 10 from rfl] at hd2; push_cast at hd1 hd2
  have hs6 : serreDerivative ((8 : ℂ) - 2) (X_depth2 8) = (3 / 2 : ℂ) • X_depth2 10 := by
    rw [hd2, smul_smul]; norm_num
  have hiter : iteratedSerreDerivative ((8 : ℂ) - 2) 2 (X_depth2 8) =
      (3 / 2 : ℂ) • (D (X_depth2 10) - (8 * 12⁻¹ : ℂ) • (E₂f * X_depth2 10)) := by
    rw [iteratedSerreDerivative_two, show (8 : ℂ) - 2 + 2 = 8 by norm_num, hs6,
      S_smul 8 _ (mdiff_X2 10), serre_eq_D_sub]
  rw [hiter, dx102, X8_2_eq_eisenstein, X10_2_eq_eisenstein] at hd1
  rw [hd1]; ext τ; simp [X4_2_apply, X6_1_apply, X8_1_apply]; ring
/-- Derivative identity `D X_{12, 2} = 3 X_{6, 1} X_{8, 2}`. -/
theorem dx122 : D (X_depth2 12) = 3 • (X6_1 * X_depth2 8) := by
  rw [deriv_four_monomials (-77 / 798336000) (34 / 798336000) (50 / 798336000) (-7 / 798336000)
    2 2 0 1 1 1 0 3 0 0 0 2 (by rw [X12_2_eq_eisenstein]; ext τ; simp; ring), X8_2_eq_eisenstein]
  simp only [deriv_eisenstein_monomial]; ext τ; simp [X6_1_apply]; ring
/-- Formula `X_{14, 2} = (13 E₂² E₄ E₆ + E₂ E₄³ - 3 E₂ E₆² - 11 E₄² E₆) / 415134720`. -/
theorem X14_2_eq_eisenstein : X_depth2 14 = (1 / 415134720 : ℂ) •
    (13 • (EisensteinSeries.E2 ^ 2 * (ModularForm.E₄ : ℍ → ℂ) * (ModularForm.E₆ : ℍ → ℂ)) +
      EisensteinSeries.E2 * (ModularForm.E₄ : ℍ → ℂ) ^ 3 -
      3 • (EisensteinSeries.E2 * (ModularForm.E₆ : ℍ → ℂ) ^ 2) -
      11 • ((ModularForm.E₄ : ℍ → ℂ) ^ 2 * (ModularForm.E₆ : ℍ → ℂ))) := by
  have hd := d2eq2 (w := 12) (by omega) ⟨3, by ring⟩; rw [show 12 + 2 = 14 from rfl] at hd
  push_cast at hd; rw [serre_eq_D_sub, dx122, X8_2_eq_eisenstein, X12_2_eq_eisenstein] at hd
  rw [hd]; ext τ; simp [X6_1_apply]; ring
/-- Derivative identity `D X_{14, 2} = 3 X_{4, 2} X_{12, 1}`. -/
theorem dx142 : D (X_depth2 14) = 3 • (X4_2 * X_depth1 12) := by
  rw [deriv_four_monomials (13 / 415134720) (1 / 415134720) (-3 / 415134720) (-11 / 415134720)
    2 1 1 1 3 0 1 0 2 0 2 1 (by rw [X14_2_eq_eisenstein]; ext τ; simp; ring), X_depth1_twelve_eq]
  simp only [deriv_eisenstein_monomial]; ext τ; simp [X4_2_apply]; ring
private lemma cp_of_deriv_cp (w : ℕ) (hw_even : Even w) (hw : 4 ≤ w) (hne6 : w ≠ 6)
    (hD : ICP ((w : ℤ) + 2) 3 (D (X_depth2 w))) : ICP w 2 (X_depth2 w) :=
  have hmem := X_depth2_mem_quasiModularSubmodule hw_even hw hne6
  (prop_dercompletepos hmem ((isZeroAtImInfty_iff_qExpansion_coeff_zero (by trivial) hmem).mpr
    ((X_depth2_qExpansion_vanish_and_lead hw_even hw hne6).1 0 (by omega)))).mpr hD
private lemma cp_mul_smul {w₁ w₂ : ℤ} {s₁ s₂ : ℕ} {A B : ℍ → ℂ} (hA : ICP w₁ s₁ A)
    (hB : ICP w₂ s₂ B) (hs : s₁ + s₂ ≤ 3) (c : ℝ) (hc : 0 ≤ c) :
    ICP (w₁ + w₂) 3 ((c : ℂ) • (A * B)) :=
  let hm := (hA.mul (by trivial) hB).const_smul (by trivial) (c := c) hc
  isCompletelyPosQuasiModular_iff.mpr
    ⟨ModularForm.mono_depth_quasiModularSubmodule hs (isCompletelyPosQuasiModular_iff.mp hm).1,
     (isCompletelyPosQuasiModular_iff.mp hm).2⟩
private lemma cp_of_deriv_mul {w : ℕ} {w₁ w₂ : ℤ} {s₁ s₂ : ℕ} {A B : ℍ → ℂ} (hw_even : Even w)
    (hw : 4 ≤ w) (hne6 : w ≠ 6) (hA : ICP w₁ s₁ A) (hB : ICP w₂ s₂ B)
    (hw_sum : w₁ + w₂ = (w : ℤ) + 2) (hs : s₁ + s₂ ≤ 3) (c : ℝ) (hc : 0 ≤ c)
    (hD : D (X_depth2 w) = (c : ℂ) • (A * B)) : ICP w 2 (X_depth2 w) := by
  refine cp_of_deriv_cp w hw_even hw hne6 ?_
  have hm := cp_mul_smul hA hB hs c hc; rwa [hw_sum, ← hD] at hm
/-- Complete positivity `IsCompletelyPosQuasiModular ⊤ 8 2 X8_2`. -/
theorem X8_2_completelyPos : IsCompletelyPosQuasiModular ⊤ 8 2 X8_2 := by
  rw [X8_2_def]; exact cp_of_deriv_mul ⟨4, rfl⟩ (by decide) (by decide) lem_lowpos.1.2
    lem_lowpos.2.1.2 rfl (by decide) 2 (by positivity) (by rw [dx82]; ext τ; simp)
/-- Quasimodular membership `X_{8, 2} ∈ \QM_8^2`. -/
theorem X8_2_mem_quasiModularSubmodule : X8_2 ∈ ModularForm.quasiModularSubmodule ⊤ 8 2 :=
  (isCompletelyPosQuasiModular_iff.mp X8_2_completelyPos).1
/-- Imaginary-axis positivity `IsPosQuasiModular ⊤ 8 2 X8_2` of `X_{8, 2}`. -/
theorem X8_2_posQuasiModular : IsPosQuasiModular ⊤ 8 2 X8_2 :=
  X8_2_completelyPos.isPosQuasiModular_of_ne_zero (by trivial) fun h0 ↦ by
    have hl := (X_depth2_qExpansion_vanish_and_lead (w := 8) ⟨4, rfl⟩ (by decide) (by decide)).2
    rw [← X8_2_def, h0, UpperHalfPlane.qExpansion_zero, _root_.map_zero] at hl; exact zero_ne_one hl
/-- Positivity of `X_{8, 2}` along the positive imaginary axis (`IsImagAxisPos X8_2`). -/
theorem isImagAxisPos_X8_2 : IsImagAxisPos X8_2 :=
  (isPosQuasiModular_iff.mp X8_2_posQuasiModular).2
/-- Complete positivity `X_{w, 2} ∈ \QM_w^{2, ++}` for even weights `4 ≤ w ≤ 14` (`w ≠ 6`). -/
theorem prop_d2extposexceptional {w : ℕ} (hw_even : Even w) (hw4 : 4 ≤ w) (hw14 : w ≤ 14)
    (hne6 : w ≠ 6) : IsCompletelyPosQuasiModular ⊤ w 2 (X_depth2 w) := by
  obtain ⟨r, hr⟩ := hw_even
  rcases (by omega : w = 4 ∨ w = 8 ∨ w = 10 ∨ w = 12 ∨ w = 14) with rfl | rfl | rfl | rfl | rfl
  · exact X_depth2_four_eq ▸ lem_lowpos.1.2
  · exact X8_2_def ▸ X8_2_completelyPos
  · refine cp_of_deriv_cp 10 ⟨5, rfl⟩ (by decide) (by decide) ?_
    have hsum := (cp_mul_smul lem_lowpos.1.2 lem_lowpos.2.2.2 (by decide) (8 / 9)
      (by positivity)).add (by trivial)
      (cp_mul_smul lem_lowpos.2.1.2 lem_lowpos.2.1.2 (by decide) (10 / 9) (by positivity))
    have heq : (((8 / 9 : ℝ) : ℂ) • (X4_2 * X8_1) + ((10 / 9 : ℝ) : ℂ) • (X6_1 * X6_1)) =
        D (X_depth2 10) := by rw [dx102, pow_two]; push_cast; rfl
    rw [heq] at hsum; simpa using hsum
  · exact cp_of_deriv_mul ⟨6, rfl⟩ (by decide) (by decide) lem_lowpos.2.1.2
      (X8_2_def ▸ X8_2_completelyPos) rfl (by decide) 3 (by positivity) (by rw [dx122]; ext τ; simp)
  · exact cp_of_deriv_mul ⟨7, rfl⟩ (by decide) (by decide) lem_lowpos.1.2
      (cor_kkd1 (w := 12) ⟨6, rfl⟩ (by decide)) rfl (by decide) 3 (by positivity)
      (by rw [dx142]; ext τ; simp)
/-- Uniqueness and complete positivity of normalized depth-`2` extremal forms (`4 ≤ w ≤ 14`). -/
theorem prop_d2extposexceptional_normalized {w : ℕ} (hw_even : Even w) (hw4 : 4 ≤ w)
    (hw14 : w ≤ 14) (hne6 : w ≠ 6) {F : ℍ → ℂ} (hF : IsNormalizedExtremalQuasiModular w 2 F) :
    F = X_depth2 w ∧ IsCompletelyPosQuasiModular ⊤ w 2 F := by
  have heq := eq_X_depth2_of_isNormalizedExtremal hw_even hw4 hne6 hF
  exact ⟨heq, heq ▸ prop_d2extposexceptional hw_even hw4 hw14 hne6⟩

end Papers.arxiv_2406_14659
