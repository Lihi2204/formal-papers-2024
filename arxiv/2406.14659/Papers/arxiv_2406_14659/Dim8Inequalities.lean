module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seewoo Lee, "Algebraic proof of modular
   form inequalities for optimal sphere packings", arXiv:2406.14659,
   https://arxiv.org/abs/2406.14659v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14659.ExtremalDepthOne
public import Papers.arxiv_2406_14659.JacobiThetaIdentities
public import Papers.arxiv_2406_14659.PositiveQuasiModular

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# `8`-Dimensional Modular Form Inequalities (`\phi_0`, `\psi_S`, `F`, `G`, `\mathcal{L}_{1, 0}`)

Formalizes the `8`-dimensional sphere packing modular form inequalities of `arXiv:2406.14659`
(Theorem 1.1, Section 5, Appendix B.3, and Appendix B.4): `\phi_0`, `\psi_S`, `F = \Delta \phi_0`,
`G = -2 \Delta \psi_S`, polynomial-times-cusp-form decay at `+∞`, the `t → 0^+` ratio limit
`18 / \pi^2`, both proofs of positivity of `\mathcal{L}_{1, 0} = D F \cdot G - F \cdot D G` (via
second-order Serre ODEs, `L_{2, k}`, and cusp-order comparison `2 > 3 / 2`, and via the explicit
`\Gamma(2)` factorization), strict decrease of `t ↦ F(it) / G(it)` on `(0, ∞)`, and Theorem 1.1.

Statement note on Eq. (4) (`main.tex` line 100): the displayed formula prints `> 0`,
whereas `F = \Delta \phi_0`, `G = -2 \Delta \psi_S`, `\Delta(it) > 0`, and
`F(it) - (18 / \pi^2) G(it) < 0` (Eq. (53), line 681) yield
`\phi_0(it) + (36 / \pi^2) \psi_S(it) < 0` (`thm_d8ineq`; `> 0` refuted at `t = 1` in
`thm_d8ineq2_literal_false_at_one`).
-/

public section

open UpperHalfPlane hiding I σ
open Real Complex Filter Topology Asymptotics ArithmeticFunction Derivative
open scoped MatrixGroups ModularForm Manifold

namespace Papers.arxiv_2406_14659

/-! ### 1. General Quasimodular Wronskian, Cusp-Decay, and Monotone-Quotient Helpers -/

/-- Subgroup contravariance: `Γ₁ ≤ Γ₂` implies `\QM_k^p(Γ₂) ≤ \QM_k^p(Γ₁)`. -/
theorem quasiModularSubmodule_antitone {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (h : Γ₁ ≤ Γ₂) (k : ℤ) (p : ℕ) :
    ModularForm.quasiModularSubmodule Γ₂ k p ≤ ModularForm.quasiModularSubmodule Γ₁ k p := by
  rintro f hmem; obtain ⟨F, hF⟩ := ModularForm.mem_quasiModularSubmodule_iff.mp hmem
  rw [ModularForm.isQuasiModularWitness_iff] at hF
  exact ModularForm.mem_quasiModularSubmodule_iff.mpr ⟨F, ModularForm.isQuasiModularWitness_iff.mpr
    ⟨hF.1, fun m _ hc ↦ hF.2.1 m (hc.mono (Subgroup.map_mono h)), fun γ hγ τ ↦ hF.2.2 γ (h hγ) τ⟩⟩

/-- Cancellation of the `E₂` connection term in a Serre Wronskian. -/
theorem wronskian_eq_serreDerivative (k : ℂ) (F G : ℍ → ℂ) :
    D F * G - F * D G = serreDerivative k F * G - F * serreDerivative k G := by
  ext z; simp only [Pi.sub_apply, Pi.mul_apply, serreDerivative_apply]; ring

/-- Weight-`(2k + 2)` Serre derivative of a homogeneous Wronskian. -/
theorem serreDerivative_wronskian (k : ℂ) {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G) :
    serreDerivative (2 * k + 2) (D F * G - F * D G) =
      iteratedSerreDerivative k 2 F * G - F * iteratedSerreDerivative k 2 G := by
  have hFk := serreDerivative_mdifferentiable k hF; have hGk := serreDerivative_mdifferentiable k hG
  rw [wronskian_eq_serreDerivative k F G, serreDerivative_sub (2 * k + 2) (hFk.mul hG) (hF.mul hGk),
    show (2 * k + 2 : ℂ) = (k + 2) + k by ring, serreDerivative_mul (k + 2) k hFk hG,
    show (k + 2) + k = k + (k + 2) by ring, serreDerivative_mul k (k + 2) hF hGk,
    ← iteratedSerreDerivative_two, ← iteratedSerreDerivative_two]
  ext z; simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]; ring

/-- Polynomial-times-cusp-form decay: if `A ∈ \QM_w^s(Γ)` (`T ∈ Γ`) has `(qExpansion 1 A).coeff 0`
equal to `0`, then `t ^ k * A(it) → 0` as `t → +∞`. -/
theorem tendsto_pow_mul_cusp_quasiModular_atTop {Γ : Subgroup SL(2, ℤ)} (hT : ModularGroup.T ∈ Γ)
    {w : ℤ} {s : ℕ} {A : ℍ → ℂ} (hA : A ∈ ModularForm.quasiModularSubmodule Γ w s)
    (hA0 : (qExpansion 1 A).coeff 0 = 0) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then (t : ℂ) ^ k * A (imagAxis t ht) else 0)
      atTop (𝓝 0) := by
  have hlead := tendsto_exp_mul_imagAxis_qExpansion_leading_coeff hT hA (n₀ := 1)
    (fun m hm ↦ Nat.lt_one_iff.mp hm ▸ hA0)
  have hexp_O : (fun z : ℍ ↦ (Real.exp (-2 * Real.pi * z.im) : ℂ)) =O[atImInfty]
      fun z : ℍ ↦ Real.exp (-(2 * Real.pi) * z.im) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, neg_mul])
  have hpow : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      (t : ℂ) ^ k * (Real.exp (-2 * Real.pi * t) : ℂ) else 0) atTop (𝓝 0) :=
    ((tendsto_im_pow_mul_atImInfty_of_isBigO_exp (by positivity : 0 < 2 * Real.pi) hexp_O k).comp
      tendsto_imagAxis_atImInfty).congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; simp [ht])
  have hprod := hpow.mul hlead; rw [zero_mul] at hprod; refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; simp only [ht, ↓reduceDIte]
  have hcancel : (Real.exp (-2 * Real.pi * t) : ℂ) *
      (Real.exp (2 * Real.pi * (1 : ℕ) * t) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add,
      show -2 * Real.pi * t + 2 * Real.pi * (1 : ℕ) * t = 0 by push_cast; ring,
      Real.exp_zero, Complex.ofReal_one]
  linear_combination (t : ℂ) ^ k * A (imagAxis t ht) * hcancel

/-- Real-part polynomial-times-cusp-form decay `t ^ k * Re(A(it)) → 0` as `t → +∞`. -/
theorem tendsto_pow_mul_cusp_quasiModular_re_atTop {Γ : Subgroup SL(2, ℤ)}
    (hT : ModularGroup.T ∈ Γ) {w : ℤ} {s : ℕ} {A : ℍ → ℂ}
    (hA : A ∈ ModularForm.quasiModularSubmodule Γ w s) (hA0 : (qExpansion 1 A).coeff 0 = 0)
    (k : ℕ) : Tendsto (fun t : ℝ ↦ if ht : 0 < t then t ^ k * (A (imagAxis t ht)).re else 0)
      atTop (𝓝 0) := by
  have hc := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_pow_mul_cusp_quasiModular_atTop hT hA hA0 k)
  rw [Complex.zero_re] at hc; refine hc.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp [Function.comp_apply, ht, ← Complex.ofReal_pow]

/-- Strict decrease on `(0, ∞)` of `t ↦ Re(F(it)) / Re(G(it))` when `F(it)` is real, `G(it) > 0`,
and `D F * G - F * D G` is positive on the imaginary axis. -/
theorem strictAntiOn_re_div_comp_imagAxis {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G)
    (hF_im : ∀ t : ℝ, (ht : 0 < t) → (F (imagAxis t ht)).im = 0)
    (hG_pos : IsImagAxisPos G) (hL_pos : IsImagAxisPos (D F * G - F * D G)) :
    StrictAntiOn (fun t : ℝ ↦ if ht : 0 < t then
      (F (imagAxis t ht)).re / (G (imagAxis t ht)).re else 0) (Set.Ioi 0) := by
  set f : ℝ → ℝ := fun u ↦ if hu : 0 < u then (F (imagAxis u hu)).re else 0
  set g : ℝ → ℝ := fun u ↦ if hu : 0 < u then (G (imagAxis u hu)).re else 0
  rw [show (fun t : ℝ ↦ if ht : 0 < t then
      (F (imagAxis t ht)).re / (G (imagAxis t ht)).re else 0) = fun t ↦ f t / g t by
    ext t; by_cases ht : 0 < t <;> simp [f, g, ht]]
  have hcont : ContinuousOn (fun t ↦ f t / g t) (Set.Ioi 0) :=
    (contDiffOn_re_comp_imagAxis hF).continuousOn.div (contDiffOn_re_comp_imagAxis hG).continuousOn
      fun u (hu : 0 < u) ↦ by simp only [g, hu, ↓reduceDIte]; exact (hG_pos.re_pos u hu).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont fun t ht ↦ ?_
  have ht0 : 0 < t := by simpa [interior_Ioi] using ht
  have hg_pos : 0 < g t := by simp only [g, ht0, ↓reduceDIte]; exact hG_pos.re_pos t ht0
  change deriv (f / g) t < 0
  rw [((hasDerivAt_re_comp_imagAxis hF ht0).div (hasDerivAt_re_comp_imagAxis hG ht0)
    hg_pos.ne').deriv]
  have hLre : (D F (imagAxis t ht0)).re * g t - f t * (D G (imagAxis t ht0)).re =
      ((D F * G - F * D G) (imagAxis t ht0)).re := by
    simp only [f, g, ht0, ↓reduceDIte, Pi.sub_apply, Pi.mul_apply, Complex.sub_re, Complex.mul_re,
      hF_im t ht0, hG_pos.im_eq_zero t ht0, mul_zero, zero_mul, sub_zero]
  rw [show -2 * Real.pi * (D F (imagAxis t ht0)).re * g t -
      f t * (-2 * Real.pi * (D G (imagAxis t ht0)).re) =
      -2 * Real.pi * ((D F * G - F * D G) (imagAxis t ht0)).re by
    linear_combination -2 * Real.pi * hLre]
  exact div_neg_of_neg_of_pos
    (by nlinarith [Real.pi_pos, hL_pos.re_pos t ht0]) (sq_pos_of_pos hg_pos)

/-- Upper bound `q t < c` on `(0, ∞)` from `StrictAntiOn q` and `q(u) → c` as `u → 0^+`. -/
theorem lt_of_strictAntiOn_of_tendsto_nhdsGT_zero {q : ℝ → ℝ} {c : ℝ}
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hlim : Tendsto q (𝓝[>] 0) (𝓝 c))
    {t : ℝ} (ht : 0 < t) : q t < c := by
  have ht2 : 0 < t / 2 := half_pos ht
  refine (hanti ht2 ht (half_lt_self ht)).trans_le (ge_of_tendsto hlim ?_)
  filter_upwards [Ioo_mem_nhdsGT ht2] with u hu using (hanti hu.1 ht2 hu.2).le

private lemma isImagAxisPos_ofReal_smul {F : ℍ → ℂ} (hF : IsImagAxisPos F) {c : ℝ} (hc : 0 < c) :
    IsImagAxisPos ((c : ℂ) • F) := fun t ht ↦
  let ⟨x, hx, hxp⟩ := (hF.const_smul hc) t ht; ⟨x, hx, by simpa [Complex.real_smul] using hxp⟩

/-! ### 2. Definitions of `\phi_0`, `\psi_S`, `F`, `G`, and `\mathcal{L}_{1, 0}` and Positivity -/

/-- Quasimodular rational function `\phi_0 = 1728 (E_2 E_4 - E_6)^2 / (E_4^3 - E_6^2)`. -/
@[nolint defsWithUnderscore]
noncomputable def phi0_d8 (z : ℍ) : ℂ :=
  1728 * (EisensteinSeries.E2 z * ModularForm.E₄ z - ModularForm.E₆ z) ^ 2 /
    (ModularForm.E₄ z ^ 3 - ModularForm.E₆ z ^ 2)
theorem phi0_d8_def :
    phi0_d8 = fun z : ℍ ↦ 1728 * (EisensteinSeries.E2 z * ModularForm.E₄ z - ModularForm.E₆ z) ^ 2 /
      (ModularForm.E₄ z ^ 3 - ModularForm.E₆ z ^ 2) := (rfl)
@[simp] theorem phi0_d8_apply (z : ℍ) :
    phi0_d8 z = 1728 * (EisensteinSeries.E2 z * ModularForm.E₄ z - ModularForm.E₆ z) ^ 2 /
      (ModularForm.E₄ z ^ 3 - ModularForm.E₆ z ^ 2) := (rfl)

/-- Level-`2` modular function `\psi_S = -128 ((\Theta_3^4 + \Theta_2^4)/\Theta_4^8 +
(\Theta_2^4 - \Theta_4^4)/\Theta_3^8)`. -/
@[nolint defsWithUnderscore]
noncomputable def psiS_d8 (z : ℍ) : ℂ :=
  -128 * ((theta3 z ^ 4 + theta2 z ^ 4) / theta4 z ^ 8 +
    (theta2 z ^ 4 - theta4 z ^ 4) / theta3 z ^ 8)
theorem psiS_d8_def :
    psiS_d8 = fun z : ℍ ↦ -128 * ((theta3 z ^ 4 + theta2 z ^ 4) / theta4 z ^ 8 +
      (theta2 z ^ 4 - theta4 z ^ 4) / theta3 z ^ 8) := (rfl)
@[simp] theorem psiS_d8_apply (z : ℍ) :
    psiS_d8 z = -128 * ((theta3 z ^ 4 + theta2 z ^ 4) / theta4 z ^ 8 +
      (theta2 z ^ 4 - theta4 z ^ 4) / theta3 z ^ 8) := (rfl)

/-- Weight-`12`, depth-`2` quasimodular numerator `F = (E_2 E_4 - E_6)^2`. -/
@[nolint defsWithUnderscore]
noncomputable def F_d8 : ℍ → ℂ :=
  (EisensteinSeries.E2 * (ModularForm.E₄ : ℍ → ℂ) - (ModularForm.E₆ : ℍ → ℂ)) ^ 2
theorem F_d8_def :
    F_d8 = (EisensteinSeries.E2 * (ModularForm.E₄ : ℍ → ℂ) - (ModularForm.E₆ : ℍ → ℂ)) ^ 2 := (rfl)
@[simp] theorem F_d8_apply (z : ℍ) :
    F_d8 z = (EisensteinSeries.E2 z * ModularForm.E₄ z - ModularForm.E₆ z) ^ 2 := (rfl)

/-- Level-`\Gamma(2)` weight-`10` form `G = H_2^3 (2 H_2^2 + 5 H_2 H_4 + 5 H_4^2)`. -/
@[nolint defsWithUnderscore]
noncomputable def G_d8 : ℍ → ℂ :=
  H2 ^ 3 * ((2 : ℂ) • H2 ^ 2 + (5 : ℂ) • (H2 * H4) + (5 : ℂ) • H4 ^ 2)
theorem G_d8_def :
    G_d8 = H2 ^ 3 * ((2 : ℂ) • H2 ^ 2 + (5 : ℂ) • (H2 * H4) + (5 : ℂ) • H4 ^ 2) := (rfl)
@[simp] theorem G_d8_apply (z : ℍ) :
    G_d8 z = H2 z ^ 3 * (2 * H2 z ^ 2 + 5 * (H2 z * H4 z) + 5 * H4 z ^ 2) := (rfl)

/-- Weight-`24` Wronskian `\mathcal{L}_{1, 0} = D F \cdot G - F \cdot D G`. -/
@[nolint defsWithUnderscore]
noncomputable def L10_d8 : ℍ → ℂ := D F_d8 * G_d8 - F_d8 * D G_d8
theorem L10_d8_def : L10_d8 = D F_d8 * G_d8 - F_d8 * D G_d8 := (rfl)
@[simp] theorem L10_d8_apply (z : ℍ) : L10_d8 z = D F_d8 z * G_d8 z - F_d8 z * D G_d8 z := (rfl)

/-- Serre Wronskian form `\mathcal{L}_{1, 0} = (\partial_{10} F) G - F (\partial_{10} G)`. -/
theorem L10_d8_eq_serreDerivative :
    L10_d8 = serreDerivative 10 F_d8 * G_d8 - F_d8 * serreDerivative 10 G_d8 := by
  rw [L10_d8_def, wronskian_eq_serreDerivative 10]

/-- Identities `F = 720^2 X_{6, 1}^2` and `F = 9 (D E_4)^2`. -/
theorem F_d8_eq_X6_1_sq :
    F_d8 = (720 ^ 2 : ℂ) • X6_1 ^ 2 ∧ F_d8 = (9 : ℂ) • D (ModularForm.E₄ : ℍ → ℂ) ^ 2 :=
  ⟨by ext z; simp only [F_d8_apply, Pi.smul_apply, Pi.pow_apply, X6_1_apply, smul_eq_mul]; ring,
    by ext z; simp only [F_d8_apply, Pi.smul_apply, Pi.pow_apply, normalizedDerivOfComplex_E₄,
      Pi.sub_apply, Pi.mul_apply, smul_eq_mul]; ring⟩

/-- Discriminant normalization `F(z) = \Delta(z) \phi_0(z)`. -/
theorem F_d8_eq_discriminant_mul_phi0_d8 (z : ℍ) :
    F_d8 z = ModularForm.discriminant z * phi0_d8 z := by
  have hΔ : ModularForm.discriminant z ≠ 0 := ModularForm.discriminant_ne_zero z
  have hsub : ModularForm.E₄ z ^ 3 - ModularForm.E₆ z ^ 2 = 1728 * ModularForm.discriminant z := by
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z]; ring
  rw [phi0_d8_apply, F_d8_apply, hsub]; field_simp

/-- Quotient expression `\phi_0(z) = F(z) / \Delta(z)`. -/
theorem phi0_d8_eq_F_d8_div_discriminant (z : ℍ) :
    phi0_d8 z = F_d8 z / ModularForm.discriminant z := by
  rw [F_d8_eq_discriminant_mul_phi0_d8, mul_div_cancel_left₀ _ (ModularForm.discriminant_ne_zero z)]

/-- Discriminant normalization `G(z) = -2 \Delta(z) \psi_S(z)`. -/
theorem G_d8_eq_neg_two_mul_discriminant_mul_psiS_d8 (z : ℍ) :
    G_d8 z = -2 * ModularForm.discriminant z * psiS_d8 z := by
  have h3 : H3 z ≠ 0 := H3_ne_zero z; have h4 : H4 z ≠ 0 := H4_ne_zero z
  have hdisc := congrFun discriminant_eq_H2_H3_H4 z
  simp only [Pi.smul_apply, Pi.pow_apply, Pi.mul_apply, smul_eq_mul] at hdisc
  have hjac := congrFun jacobi_theta_fourth_identity z; rw [Pi.add_apply] at hjac
  rw [psiS_d8_apply, G_d8_apply, show theta3 z ^ 8 = (theta3 z ^ 4) ^ 2 by ring,
    show theta4 z ^ 8 = (theta4 z ^ 4) ^ 2 by ring, ← H2_def, ← H3_def, ← H4_def, hdisc]
  field_simp [h3, h4]; rw [hjac]; ring

/-- Quotient expression `\psi_S(z) = -G(z) / (2 \Delta(z))`. -/
theorem psiS_d8_eq_neg_G_d8_div_two_mul_discriminant (z : ℍ) :
    psiS_d8 z = -G_d8 z / (2 * ModularForm.discriminant z) := by
  rw [G_d8_eq_neg_two_mul_discriminant_mul_psiS_d8]; field_simp [ModularForm.discriminant_ne_zero z]

/-- Complete positivity `F \in \QM_{12}^{2, ++}(\mathrm{SL}_2(\mathbb{Z}))`. -/
theorem isCompletelyPos_F_d8 : IsCompletelyPosQuasiModular ⊤ 12 2 F_d8 := by
  have hX6 := lem_lowpos.2.1.2
  have hsq : IsCompletelyPosQuasiModular ⊤ 12 2 (X6_1 ^ 2) := by
    simpa [pow_two] using hX6.mul (by trivial) hX6
  have hscaled := hsq.const_smul (by trivial) (c := (720 ^ 2 : ℝ)) (by positivity)
  rwa [show ((720 ^ 2 : ℝ) : ℂ) = (720 ^ 2 : ℂ) by norm_num, ← F_d8_eq_X6_1_sq.1] at hscaled

/-- Membership `F \in \QM_{12}^2(\mathrm{SL}_2(\mathbb{Z}))`. -/
theorem F_d8_mem_quasiModularSubmodule : F_d8 ∈ ModularForm.quasiModularSubmodule ⊤ 12 2 :=
  (isCompletelyPosQuasiModular_iff.mp isCompletelyPos_F_d8).1

/-- Membership `G \in \QM_{10}^0(\Gamma(2))`. -/
theorem G_d8_mem_quasiModularSubmodule :
    G_d8 ∈ ModularForm.quasiModularSubmodule (CongruenceSubgroup.Gamma 2) 10 0 := by
  have h2 := H2_mem_quasiModularSubmodule; have h4 := H4_mem_quasiModularSubmodule
  have h2_2 := pow_two H2 ▸ ModularForm.mul_mem_quasiModularSubmodule h2 h2
  have h2_3 := pow_succ H2 2 ▸ ModularForm.mul_mem_quasiModularSubmodule h2_2 h2
  have h4_2 := pow_two H4 ▸ ModularForm.mul_mem_quasiModularSubmodule h4 h4
  rw [G_d8_def]
  exact ModularForm.mul_mem_quasiModularSubmodule h2_3 (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ h2_2)
      (Submodule.smul_mem _ _ (ModularForm.mul_mem_quasiModularSubmodule h2 h4)))
    (Submodule.smul_mem _ _ h4_2))

/-- Membership `\mathcal{L}_{1, 0} \in \QM_{24}^2(\Gamma(2))`. -/
theorem L10_d8_mem_quasiModularSubmodule :
    L10_d8 ∈ ModularForm.quasiModularSubmodule (CongruenceSubgroup.Gamma 2) 24 2 := by
  have hle : CongruenceSubgroup.Gamma 2 ≤ ⊤ := le_top
  have hSF_top : serreDerivative 10 F_d8 ∈ ModularForm.quasiModularSubmodule ⊤ 14 2 := by
    have h := ModularForm.serreDerivative_mem_quasiModularSubmodule F_d8_mem_quasiModularSubmodule
    rwa [show ((12 : ℤ) : ℂ) - (((2 : ℕ) : ℤ) : ℂ) = 10 by norm_num,
      show (12 : ℤ) + 2 = 14 by norm_num] at h
  have hSG_G2 : serreDerivative 10 G_d8 ∈
      ModularForm.quasiModularSubmodule (CongruenceSubgroup.Gamma 2) 12 0 := by
    have h := ModularForm.serreDerivative_mem_quasiModularSubmodule G_d8_mem_quasiModularSubmodule
    rwa [show ((10 : ℤ) : ℂ) - (((0 : ℕ) : ℤ) : ℂ) = 10 by norm_num,
      show (10 : ℤ) + 2 = 12 by norm_num] at h
  rw [L10_d8_eq_serreDerivative]
  exact Submodule.sub_mem _
    (ModularForm.mul_mem_quasiModularSubmodule
      (quasiModularSubmodule_antitone hle 14 2 hSF_top) G_d8_mem_quasiModularSubmodule)
    (ModularForm.mul_mem_quasiModularSubmodule
      (quasiModularSubmodule_antitone hle 12 2 F_d8_mem_quasiModularSubmodule) hSG_G2)

private lemma isImagAxisPos_X4_2_and_X6_1 : IsImagAxisPos X4_2 ∧ IsImagAxisPos X6_1 := by
  have h1 : (qExpansion 1 X4_2).coeff 1 = 1 := by simpa using X4_2_eq_neg_deriv_E2.2.2 0
  have hne4 : X4_2 ≠ 0 := fun h0 ↦ by rw [h0, UpperHalfPlane.qExpansion_zero] at h1; simp at h1
  have h2 : (qExpansion 1 X6_1).coeff 1 = 1 := by simpa using X6_1_eq_deriv_E4.2.2 0
  have hne6 : X6_1 ≠ 0 := fun h0 ↦ by rw [h0, UpperHalfPlane.qExpansion_zero] at h2; simp at h2
  exact ⟨(isPosQuasiModular_iff.mp
      (lem_lowpos.1.2.isPosQuasiModular_of_ne_zero (by trivial) hne4)).2,
    (isPosQuasiModular_iff.mp
      (lem_lowpos.2.1.2.isPosQuasiModular_of_ne_zero (by trivial) hne6)).2⟩

/-- Positivity of `F` along the positive imaginary axis (`F(it) > 0`). -/
theorem isImagAxisPos_F_d8 : IsImagAxisPos F_d8 := by
  rw [F_d8_eq_X6_1_sq.1, show (720 ^ 2 : ℂ) = ((720 ^ 2 : ℝ) : ℂ) by norm_num]
  exact isImagAxisPos_ofReal_smul (isImagAxisPos_X4_2_and_X6_1.2.pow 2) (by positivity)

/-- Positivity of `G` along the positive imaginary axis (`G(it) > 0`). -/
theorem isImagAxisPos_G_d8 : IsImagAxisPos G_d8 := by
  rw [G_d8_def, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num]
  exact (isImagAxisPos_H2.pow 3).mul
    (((isImagAxisPos_ofReal_smul (isImagAxisPos_H2.pow 2) (by positivity)).add
      (isImagAxisPos_ofReal_smul (isImagAxisPos_H2.mul isImagAxisPos_H4) (by positivity))).add
      (isImagAxisPos_ofReal_smul (isImagAxisPos_H4.pow 2) (by positivity)))

/-- Positivity of `\phi_0` along the positive imaginary axis (`\phi_0(it) > 0`). -/
theorem isImagAxisPos_phi0_d8 : IsImagAxisPos phi0_d8 := by
  rw [show phi0_d8 = F_d8 / ModularForm.discriminant from funext phi0_d8_eq_F_d8_div_discriminant]
  exact isImagAxisPos_F_d8.div isImagAxisPos_discriminant

/-- Positivity of `-\psi_S` along the positive imaginary axis (`\psi_S(it) < 0`). -/
theorem isImagAxisPos_neg_psiS_d8 : IsImagAxisPos (-psiS_d8) := by
  rw [show -psiS_d8 = ((1 / 2 : ℝ) : ℂ) • (G_d8 / ModularForm.discriminant) by
    ext z; rw [Pi.neg_apply, Pi.smul_apply, Pi.div_apply, smul_eq_mul,
      psiS_d8_eq_neg_G_d8_div_two_mul_discriminant]; push_cast; ring]
  exact isImagAxisPos_ofReal_smul (isImagAxisPos_G_d8.div isImagAxisPos_discriminant)
    (by positivity)

/-! ### 3. `S`-Inversions and Quotient Limit as `t → 0^+` (Proposition 5.1) -/

/-- Imaginary-axis `S`-inversion of `F`. -/
theorem F_d8_imagAxis_inv (t : ℝ) (ht : 0 < t) :
    F_d8 (imagAxis (1 / t) (one_div_pos.mpr ht)) = (t : ℂ) ^ 12 * F_d8 (imagAxis t ht) -
      (12 * (t : ℂ) ^ 11 / Real.pi) *
        (EisensteinSeries.E2 (imagAxis t ht) * ModularForm.E₄ (imagAxis t ht) -
          ModularForm.E₆ (imagAxis t ht)) * ModularForm.E₄ (imagAxis t ht) +
      (36 * (t : ℂ) ^ 10 / (Real.pi : ℂ) ^ 2) * ModularForm.E₄ (imagAxis t ht) ^ 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [F_d8_apply, F_d8_apply, E2_imagAxis_inv t ht, E4_imagAxis_inv t ht, E6_imagAxis_inv t ht]
  field_simp; ring

/-- Imaginary-axis `S`-inversion of `G`. -/
theorem G_d8_imagAxis_inv (t : ℝ) (ht : 0 < t) :
    G_d8 (imagAxis (1 / t) (one_div_pos.mpr ht)) = (t : ℂ) ^ 10 * H4 (imagAxis t ht) ^ 3 *
      (2 * H4 (imagAxis t ht) ^ 2 + 5 * H4 (imagAxis t ht) * H2 (imagAxis t ht) +
        5 * H2 (imagAxis t ht) ^ 2) := by
  rw [G_d8_apply, H2_imagAxis_inv t ht, H4_imagAxis_inv t ht]; ring

private lemma tendsto_E2_E4_H2_H4_imagAxis_atTop :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then EisensteinSeries.E2 (imagAxis t ht) else 0)
      atTop (𝓝 1) ∧
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then (ModularForm.E₄ (imagAxis t ht) : ℂ) else 0)
      atTop (𝓝 1) ∧
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then H2 (imagAxis t ht) else 0) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then H4 (imagAxis t ht) else 0) atTop (𝓝 1) := by
  have toAxis : ∀ {A : ℍ → ℂ} {c : ℂ}, Tendsto A atImInfty (𝓝 c) →
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then A (imagAxis t ht) else 0) atTop (𝓝 c) := fun h ↦
    (h.comp tendsto_imagAxis_atImInfty).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; simp [ht])
  have hexp0 : Tendsto (fun z : ℍ ↦ Real.exp (-2 * Real.pi * z.im)) atImInfty (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) Filter.tendsto_comap)
  exact ⟨toAxis (by simpa using (isBigO_exp_E2_sub_one.trans_tendsto hexp0).add_const (1 : ℂ)),
    toAxis (by simpa using (isBigO_exp_E4_sub_one.trans_tendsto hexp0).add_const (1 : ℂ)),
    toAxis tendsto_H2_atImInfty, toAxis tendsto_H4_atImInfty⟩

/-- Complex-valued `t → 0^+` quotient limit `\lim_{t → 0^+} F(it) / G(it) = 18 / \pi^2`. -/
theorem prop_d8limit_complex :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then F_d8 (imagAxis t ht) / G_d8 (imagAxis t ht) else 0)
      (𝓝[>] 0) (𝓝 ((18 / Real.pi ^ 2 : ℝ) : ℂ)) := by
  have hX6_t1 := tendsto_pow_mul_cusp_quasiModular_atTop (by trivial)
    (isCompletelyPosQuasiModular_iff.mp lem_lowpos.2.1.2).1 X6_1_eq_deriv_E4.2.1 1
  obtain ⟨_, hE4, hH2, hH4⟩ := tendsto_E2_E4_H2_H4_imagAxis_atTop
  have hnum := (((hX6_t1.const_mul (720 : ℂ)).pow 2).sub
    (((hX6_t1.const_mul (720 : ℂ)).const_mul (12 / (Real.pi : ℂ))).mul hE4)).add
    ((hE4.pow 2).const_mul (36 / (Real.pi : ℂ) ^ 2))
  have hden := (hH4.pow 3).mul ((((hH4.pow 2).const_mul 2).add ((hH4.mul hH2).const_mul 5)).add
    ((hH2.pow 2).const_mul 5))
  have hquot_inv : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      F_d8 (imagAxis (1 / t) (one_div_pos.mpr ht)) /
        G_d8 (imagAxis (1 / t) (one_div_pos.mpr ht)) else 0)
      atTop (𝓝 ((18 / Real.pi ^ 2 : ℝ) : ℂ)) := by
    have hdiv := hnum.div hden (by norm_num)
    rw [show (((720 : ℂ) * 0) ^ 2 - 12 / (Real.pi : ℂ) * ((720 : ℂ) * 0) * 1 +
        36 / (Real.pi : ℂ) ^ 2 * 1 ^ 2) /
        (1 ^ 3 * (2 * 1 ^ 2 + 5 * (1 * 0) + 5 * 0 ^ 2)) = ((18 / Real.pi ^ 2 : ℝ) : ℂ) by
      push_cast; ring] at hdiv
    refine hdiv.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Pi.div_apply, ht, ↓reduceDIte, F_d8_imagAxis_inv t ht, G_d8_imagAxis_inv t ht,
      F_d8_apply, X6_1_apply]
    rw [← mul_div_mul_left _ _ (pow_ne_zero 10 (Complex.ofReal_ne_zero.mpr ht.ne'))]
    congr 1; · simp only [div_eq_mul_inv]; ring
    · ring
  refine (hquot_inv.comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  simp [Function.comp_apply, hu, inv_pos.mpr hu]

/-- Real-valued `t → 0^+` quotient limit `\lim_{t → 0^+} Re(F(it)) / Re(G(it)) = 18 / \pi^2`. -/
theorem prop_d8limit :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      (F_d8 (imagAxis t ht)).re / (G_d8 (imagAxis t ht)).re else 0)
      (𝓝[>] 0) (𝓝 (18 / Real.pi ^ 2)) := by
  have hc := Complex.continuous_re.continuousAt.tendsto.comp prop_d8limit_complex
  rw [Complex.ofReal_re] at hc; refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  obtain ⟨f, _, hf⟩ := isImagAxisPos_F_d8 t ht; obtain ⟨g, _, hg⟩ := isImagAxisPos_G_d8 t ht
  simp only [Function.comp_apply, ht, ↓reduceDIte, hf, hg]; norm_cast

/-! ### 4. Second-Order Serre ODEs, `L_{2, k}`, and Anti-Serre Proof of `\mathcal{L}_{1, 0} > 0` -/

private lemma serreDerivative_five_X6_1_eq : serreDerivative 5 X6_1 = (7 / 12 : ℂ) • X8_1 := by
  have h := d1rec1 (w := 6) (le_refl 6) (dvd_refl 6)
  rw [show 6 + 2 = 8 from rfl, show ((6 : ℕ) : ℂ) + 1 = 7 by norm_num,
    show ((6 : ℕ) : ℂ) - 1 = 5 by norm_num, X_depth1_six_eq, X_depth1_eight_eq] at h
  rw [h, smul_smul]; norm_num

private lemma serreDerivative_ten_X6_1_sq :
    serreDerivative 10 (X6_1 ^ 2) = (2 : ℂ) • (X6_1 * serreDerivative 5 X6_1) := by
  have hX6 := mdifferentiable_of_mem_quasiModularSubmodule
    (isCompletelyPosQuasiModular_iff.mp lem_lowpos.2.1.2).1
  rw [show (10 : ℂ) = 5 + 5 by norm_num, pow_two, serreDerivative_mul 5 5 hX6 hX6]
  ext z; simp; ring

/-- Normalized ODE
`\partial_{10}^2 X_{6, 1}^2 = (5 / 6) E_4 X_{6, 1}^2 + (1 / 3) \Delta X_{4, 2}`. -/
theorem d8ssf2 : iteratedSerreDerivative 10 2 (X6_1 ^ 2) =
    (5 / 6 : ℂ) • ((ModularForm.E₄ : ℍ → ℂ) * X6_1 ^ 2) +
      (1 / 3 : ℂ) • (ModularForm.discriminant * X4_2) := by
  have hX6 := mdifferentiable_of_mem_quasiModularSubmodule
    (isCompletelyPosQuasiModular_iff.mp lem_lowpos.2.1.2).1
  have hode6 := sub_eq_zero.mp (oded1serre (w := 6) (le_refl 6) (dvd_refl 6))
  rw [X_depth1_six_eq, show ((6 : ℕ) : ℂ) - 1 = 5 by norm_num,
    show (((6 : ℕ) : ℂ) ^ 2 - 1) / 144 = (35 / 144 : ℂ) by norm_num,
    iteratedSerreDerivative_two, show (5 : ℂ) + 2 = 7 by norm_num] at hode6
  have h12 : iteratedSerreDerivative 10 2 (X6_1 ^ 2) = (2 : ℂ) •
      (serreDerivative 5 X6_1 ^ 2 + X6_1 * serreDerivative 7 (serreDerivative 5 X6_1)) := by
    rw [iteratedSerreDerivative_two, show (10 : ℂ) + 2 = 5 + 7 by norm_num,
      serreDerivative_ten_X6_1_sq,
      serreDerivative_smul _ _ (hX6.mul (serreDerivative_mdifferentiable 5 hX6)),
      serreDerivative_mul 5 7 hX6 (serreDerivative_mdifferentiable 5 hX6)]; ext z; simp; ring
  rw [h12, hode6, serreDerivative_five_X6_1_eq, ← lem_auxidentity]; ext z; simp; ring

/-- Second-order Serre ODE
`\partial_{10}^2 F = (5 / 6) E_4 F + (12^3 \cdot 100) \Delta X_{4, 2}`. -/
theorem d8ssf : iteratedSerreDerivative 10 2 F_d8 =
    (5 / 6 : ℂ) • ((ModularForm.E₄ : ℍ → ℂ) * F_d8) +
      ((12 ^ 3 * 100 : ℕ) : ℂ) • (ModularForm.discriminant * X4_2) := by
  have hX6 := mdifferentiable_of_mem_quasiModularSubmodule
    (isCompletelyPosQuasiModular_iff.mp lem_lowpos.2.1.2).1
  rw [F_d8_eq_X6_1_sq.1, iteratedSerreDerivative_two, serreDerivative_smul 10 _ (hX6.pow 2),
    serreDerivative_smul _ _ (serreDerivative_mdifferentiable 10 (hX6.pow 2)),
    ← iteratedSerreDerivative_two, d8ssf2]; ext z; simp; ring

/-- First weight-`10` Serre derivative
`\partial_{10} F = (5 / 6) (E_2 E_4 - E_6) (E_4^2 - E_2 E_6)`. -/
theorem serreDerivative_ten_F_d8 :
    serreDerivative 10 F_d8 =
      (5 / 6 : ℂ) • ((EisensteinSeries.E2 * (ModularForm.E₄ : ℍ → ℂ) - (ModularForm.E₆ : ℍ → ℂ)) *
        ((ModularForm.E₄ : ℍ → ℂ) ^ 2 - EisensteinSeries.E2 * (ModularForm.E₆ : ℍ → ℂ))) := by
  have hX6 := mdifferentiable_of_mem_quasiModularSubmodule
    (isCompletelyPosQuasiModular_iff.mp lem_lowpos.2.1.2).1
  rw [F_d8_eq_X6_1_sq.1, serreDerivative_smul 10 _ (hX6.pow 2), serreDerivative_ten_X6_1_sq,
    serreDerivative_five_X6_1_eq]; ext z; simp [X6_1_apply, X8_1_apply]; ring

private lemma serreDerivative_H2_H4 (a b : ℕ) (w : ℂ) (hw : w = 2 * a + 2 * b) :
    serreDerivative w (H2 ^ a * H4 ^ b) =
      (1 / 6 : ℂ) • (H2 ^ a * H4 ^ b * (((a : ℂ) - 2 * b) • H2 + (2 * (a : ℂ) - b) • H4)) :=
  hw ▸ serreDerivative_H2_pow_mul_H4_pow a b

/-- First weight-`10` Serre derivative `\partial_{10} G = (5 / 3) H_2^3 (H_2 + 2 H_4) E_4`. -/
theorem serreDerivative_ten_G_d8 : serreDerivative 10 G_d8 =
    (5 / 3 : ℂ) • (H2 ^ 3 * (H2 + (2 : ℂ) • H4) * (ModularForm.E₄ : ℍ → ℂ)) := by
  have hm50 := (mdifferentiable_H2.pow 5).mul (mdifferentiable_H4.pow 0)
  have hm41 := (mdifferentiable_H2.pow 4).mul (mdifferentiable_H4.pow 1)
  have hm32 := (mdifferentiable_H2.pow 3).mul (mdifferentiable_H4.pow 2)
  rw [show G_d8 = (2 : ℂ) • (H2 ^ 5 * H4 ^ 0) + (5 : ℂ) • (H2 ^ 4 * H4 ^ 1) +
      (5 : ℂ) • (H2 ^ 3 * H4 ^ 2) by ext z; simp; ring,
    serreDerivative_add 10 ((hm50.const_smul _).add (hm41.const_smul _)) (hm32.const_smul _),
    serreDerivative_add 10 (hm50.const_smul _) (hm41.const_smul _),
    serreDerivative_smul 10 _ hm50, serreDerivative_smul 10 _ hm41, serreDerivative_smul 10 _ hm32,
    serreDerivative_H2_H4 5 0 10 (by norm_num), serreDerivative_H2_H4 4 1 10 (by norm_num),
    serreDerivative_H2_H4 3 2 10 (by norm_num), E4_eq_H2_H4]; ext z; simp; ring

/-- Second-order Serre ODE `\partial_{10}^2 G = (5 / 6) E_4 G - 640 \Delta H_2`. -/
theorem d8ssg : iteratedSerreDerivative 10 2 G_d8 =
    (5 / 6 : ℂ) • ((ModularForm.E₄ : ℍ → ℂ) * G_d8) -
      (640 : ℂ) • (ModularForm.discriminant * H2) := by
  have hE4_md : MDiff (ModularForm.E₄ : ℍ → ℂ) := ModularForm.E₄.holo'
  have hm40 := (mdifferentiable_H2.pow 4).mul (mdifferentiable_H4.pow 0)
  have hm31 := (mdifferentiable_H2.pow 3).mul (mdifferentiable_H4.pow 1)
  let Q : ℍ → ℂ := H2 ^ 4 * H4 ^ 0 + (2 : ℂ) • (H2 ^ 3 * H4 ^ 1)
  have hQ_md : MDiff Q := hm40.add (hm31.const_smul (2 : ℂ))
  have hQ_der : serreDerivative 8 Q = (1 / 3 : ℂ) • G_d8 := by
    dsimp only [Q]
    rw [serreDerivative_add 8 hm40 (hm31.const_smul _), serreDerivative_smul 8 _ hm31,
      serreDerivative_H2_H4 4 0 8 (by norm_num), serreDerivative_H2_H4 3 1 8 (by norm_num)]
    ext z; simp; ring
  rw [iteratedSerreDerivative_two, show (10 : ℂ) + 2 = 12 by norm_num, serreDerivative_ten_G_d8,
    show H2 ^ 3 * (H2 + (2 : ℂ) • H4) = Q by ext z; simp [Q]; ring,
    serreDerivative_smul 12 _ (hQ_md.mul hE4_md), show (12 : ℂ) = 8 + 4 by norm_num,
    serreDerivative_mul 8 4 hQ_md hE4_md, hQ_der, serreDerivative_E₄]
  ext z; have hE4 := congrFun E4_eq_H2_H4 z; have hE6 := congrFun E6_eq_H2_H4 z
  have hΔ := congrFun discriminant_eq_H2_H4 z
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul,
    G_d8_apply, Q, pow_zero, pow_one, mul_one] at hE4 hE6 hΔ ⊢; rw [hE6, hΔ, hE4]; ring

/-- Weight-`22` Serre derivative `\partial_{22} \mathcal{L}_{1, 0} =
\Delta ((12^3 \cdot 100) X_{4, 2} G + 640 H_2 F)`. -/
theorem serreDerivative_L10_d8 : serreDerivative 22 L10_d8 = ModularForm.discriminant *
    (((12 ^ 3 * 100 : ℕ) : ℂ) • (X4_2 * G_d8) + (640 : ℂ) • (H2 * F_d8)) := by
  rw [L10_d8_def, show (22 : ℂ) = 2 * 10 + 2 by norm_num,
    serreDerivative_wronskian 10
      (mdifferentiable_of_mem_quasiModularSubmodule F_d8_mem_quasiModularSubmodule)
      (mdifferentiable_of_mem_quasiModularSubmodule G_d8_mem_quasiModularSubmodule), d8ssf, d8ssg]
  ext z; simp; ring

/-- Positivity of `\partial_{22} \mathcal{L}_{1, 0}` on the positive imaginary axis. -/
theorem isImagAxisPos_serreDerivative_L10_d8 : IsImagAxisPos (serreDerivative 22 L10_d8) := by
  rw [serreDerivative_L10_d8, show ((12 ^ 3 * 100 : ℕ) : ℂ) = (((12 ^ 3 * 100 : ℕ) : ℝ) : ℂ) by
    norm_num, show (640 : ℂ) = ((640 : ℝ) : ℂ) by norm_num]
  exact isImagAxisPos_discriminant.mul
    ((isImagAxisPos_ofReal_smul (isImagAxisPos_X4_2_and_X6_1.1.mul isImagAxisPos_G_d8)
      (by positivity)).add
      (isImagAxisPos_ofReal_smul (isImagAxisPos_H2.mul isImagAxisPos_F_d8) (by positivity)))

/-- Operator `L_{2, k}(F) = \partial_k^2 F - (k (k + 2) / 144) E_4 F`. -/
@[nolint defsWithUnderscore]
noncomputable def mldoL2 (k : ℤ) (F : ℍ → ℂ) : ℍ → ℂ :=
  iteratedSerreDerivative k 2 F - (((k : ℂ) * ((k : ℂ) + 2)) / 144) • ((ModularForm.E₄ : ℍ → ℂ) * F)
theorem mldoL2_def (k : ℤ) (F : ℍ → ℂ) :
    mldoL2 k F = iteratedSerreDerivative k 2 F -
      (((k : ℂ) * ((k : ℂ) + 2)) / 144) • ((ModularForm.E₄ : ℍ → ℂ) * F) := (rfl)
@[simp] theorem mldoL2_apply (k : ℤ) (F : ℍ → ℂ) (z : ℍ) :
    mldoL2 k F z = iteratedSerreDerivative k 2 F z -
      (((k : ℂ) * ((k : ℂ) + 2)) / 144) * (ModularForm.E₄ z * F z) := (rfl)

/-- Action of `L_{2, 10}` on `F`: `L_{2, 10} F > 0` on the imaginary axis. -/
theorem isImagAxisPos_mldoL2_F_d8 : IsImagAxisPos (mldoL2 10 F_d8) := by
  rw [show mldoL2 10 F_d8 = (((12 ^ 3 * 100 : ℕ) : ℝ) : ℂ) • (ModularForm.discriminant * X4_2) by
    ext z; have hd := congrFun d8ssf z
    simp only [mldoL2_apply, Int.cast_ofNat, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul, Complex.ofReal_natCast] at hd ⊢; rw [hd]; ring]
  exact isImagAxisPos_ofReal_smul
    (isImagAxisPos_discriminant.mul isImagAxisPos_X4_2_and_X6_1.1) (by positivity)

/-- Action of `L_{2, 10}` on `G`: `-L_{2, 10} G > 0` (`L_{2, 10} G < 0`) on the imaginary axis. -/
theorem isImagAxisPos_neg_mldoL2_G_d8 : IsImagAxisPos (-mldoL2 10 G_d8) := by
  rw [show -mldoL2 10 G_d8 = ((640 : ℝ) : ℂ) • (ModularForm.discriminant * H2) by
    ext z; have hd := congrFun d8ssg z
    simp only [Pi.neg_apply, mldoL2_apply, Int.cast_ofNat, Pi.sub_apply, Pi.smul_apply,
      Pi.mul_apply, smul_eq_mul, Complex.ofReal_ofNat] at hd ⊢; rw [hd]; ring]
  exact isImagAxisPos_ofReal_smul (isImagAxisPos_discriminant.mul isImagAxisPos_H2) (by positivity)

private lemma tendsto_re_div_of_tendsto_div {F G : ℍ → ℂ} (hG : IsImagAxisPos G) {c : ℝ}
    (h : Tendsto (fun t : ℝ ↦ if ht : 0 < t then F (imagAxis t ht) / G (imagAxis t ht) else 0)
      atTop (𝓝 (c : ℂ))) : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      (F (imagAxis t ht)).re / (G (imagAxis t ht)).re else 0) atTop (𝓝 c) := by
  have hc := Complex.continuous_re.continuousAt.tendsto.comp h; rw [Complex.ofReal_re] at hc
  refine hc.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  obtain ⟨g, _, hg⟩ := hG t ht
  simp only [Function.comp_apply, ht, ↓reduceDIte, hg, div_eq_mul_inv, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Logarithmic derivative cusp limit `\lim_{t → +∞} Re(D F(it)) / Re(F(it)) = 2`. -/
theorem tendsto_deriv_div_F_d8_atTop :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      (D F_d8 (imagAxis t ht)).re / (F_d8 (imagAxis t ht)).re else 0) atTop (𝓝 2) := by
  refine tendsto_re_div_of_tendsto_div isImagAxisPos_F_d8 ?_
  have hX6_mem := (isCompletelyPosQuasiModular_iff.mp lem_lowpos.2.1.2).1
  have hX6 := mdifferentiable_of_mem_quasiModularSubmodule hX6_mem
  have hc0 : (qExpansion 1 X6_1).coeff 0 = 0 := X6_1_eq_deriv_E4.2.1
  have hc1 : (qExpansion 1 X6_1).coeff 1 = 1 := by simpa using X6_1_eq_deriv_E4.2.2 0
  have hDX_coeff := qExpansion_one_normalizedDerivOfComplex_coeff
    (periodic_one_of_mem_quasiModularSubmodule (by trivial) hX6_mem) hX6
    (isBoundedAtImInfty_of_mem_quasiModularSubmodule (by trivial) hX6_mem)
  have hX_lim := tendsto_exp_mul_imagAxis_qExpansion_leading_coeff (by trivial) hX6_mem (n₀ := 1)
    fun m hm ↦ Nat.lt_one_iff.mp hm ▸ hc0
  have hDX_lim := tendsto_exp_mul_imagAxis_qExpansion_leading_coeff (by trivial)
    (ModularForm.normalizedDerivOfComplex_mem_quasiModularSubmodule hX6_mem) (n₀ := 1)
    fun m hm ↦ by rw [Nat.lt_one_iff.mp hm, hDX_coeff 0, hc0, mul_zero]
  rw [hDX_coeff 1, hc1] at hDX_lim; rw [hc1] at hX_lim
  have hdiv := (hDX_lim.div hX_lim (by norm_num)).const_mul (2 : ℂ)
  have hlim2 : (2 : ℂ) * (((1 : ℕ) * (1 : ℂ)) / 1) = ((2 : ℝ) : ℂ) := by norm_num
  rw [hlim2] at hdiv; refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; simp only [Pi.div_apply, ht, ↓reduceDIte]
  have hsz := congrFun (show serreDerivative 10 F_d8 =
      (720 ^ 2 : ℂ) • (2 : ℂ) • (X6_1 * serreDerivative 5 X6_1) by
    rw [F_d8_eq_X6_1_sq.1, serreDerivative_smul 10 _ (hX6.pow 2), serreDerivative_ten_X6_1_sq])
    (imagAxis t ht)
  rw [serreDerivative_apply, congrFun F_d8_eq_X6_1_sq.1 (imagAxis t ht)] at hsz
  simp only [serreDerivative_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul] at hsz
  have hDF : D F_d8 (imagAxis t ht) =
      2 * 720 ^ 2 * X6_1 (imagAxis t ht) * D X6_1 (imagAxis t ht) := by linear_combination hsz
  rw [hDF, congrFun F_d8_eq_X6_1_sq.1 (imagAxis t ht), Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
  field_simp [isImagAxisPos_X4_2_and_X6_1.2.ne_zero t ht,
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (2 * Real.pi * (1 : ℕ) * t))]

/-- Logarithmic derivative cusp limit `\lim_{t → +∞} Re(D G(it)) / Re(G(it)) = 3 / 2`. -/
theorem tendsto_deriv_div_G_d8_atTop :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      (D G_d8 (imagAxis t ht)).re / (G_d8 (imagAxis t ht)).re else 0) atTop (𝓝 (3 / 2)) := by
  refine tendsto_re_div_of_tendsto_div isImagAxisPos_G_d8 ?_
  obtain ⟨hE2, hE4, hH2, hH4⟩ := tendsto_E2_E4_H2_H4_imagAxis_atTop
  have hnum := ((hH2.add (hH4.const_mul 2)).mul hE4).const_mul (5 / 3 : ℂ)
  have hden := (((hH2.pow 2).const_mul 2).add ((hH2.mul hH4).const_mul 5)).add
    ((hH4.pow 2).const_mul 5)
  have hd := (hE2.const_mul (5 / 6 : ℂ)).add
    (hnum.div hden (by norm_num : (2 * (0 : ℂ) ^ 2 + 5 * (0 * 1) + 5 * (1 : ℂ) ^ 2) ≠ 0))
  have hlim_c : (5 / 6 : ℂ) * 1 + (5 / 3 : ℂ) * (((0 : ℂ) + 2 * 1) * 1) /
      (2 * (0 : ℂ) ^ 2 + 5 * ((0 : ℂ) * 1) + 5 * (1 : ℂ) ^ 2) = ((3 / 2 : ℝ) : ℂ) := by norm_num
  rw [hlim_c] at hd; refine hd.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; simp only [Pi.div_apply, ht, ↓reduceDIte]
  have hs := congrFun serreDerivative_ten_G_d8 (imagAxis t ht); rw [serreDerivative_apply] at hs
  simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, Pi.add_apply, smul_eq_mul] at hs
  have hDG : D G_d8 (imagAxis t ht) =
      (5 / 6 : ℂ) * EisensteinSeries.E2 (imagAxis t ht) * G_d8 (imagAxis t ht) +
        (5 / 3 : ℂ) * (H2 (imagAxis t ht) ^ 3 *
          (H2 (imagAxis t ht) + 2 * H4 (imagAxis t ht)) * ModularForm.E₄ (imagAxis t ht)) := by
    linear_combination hs
  symm; rw [hDG, add_div, mul_div_cancel_right₀ _ (isImagAxisPos_G_d8.ne_zero t ht), G_d8_apply]
  congr 1; symm; rw [← mul_div_mul_left _ _ (pow_ne_zero 3 (H2_ne_zero (imagAxis t ht)))]
  congr 1; simp only [div_eq_mul_inv]; ring

/-- Asymptotic positivity `0 < Re(\mathcal{L}_{1, 0}(it))` for large `t > 0` from `2 > 3 / 2`. -/
theorem eventually_L10_d8_re_pos_atTop :
    ∀ᶠ t : ℝ in atTop, ∀ ht : 0 < t, 0 < (L10_d8 (imagAxis t ht)).re := by
  have hdiff := tendsto_deriv_div_F_d8_atTop.sub tendsto_deriv_div_G_d8_atTop
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hdiff.eventually (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 2 - 3 / 2))] with t _ hgt ht
  have h1 : 0 < (D F_d8 (imagAxis t ht)).re / (F_d8 (imagAxis t ht)).re -
      (D G_d8 (imagAxis t ht)).re / (G_d8 (imagAxis t ht)).re := by simpa [ht] using hgt
  have hFre := isImagAxisPos_F_d8.re_pos t ht; have hGre := isImagAxisPos_G_d8.re_pos t ht
  have hmul := mul_pos h1 (mul_pos hFre hGre)
  rw [show ((D F_d8 (imagAxis t ht)).re / (F_d8 (imagAxis t ht)).re -
      (D G_d8 (imagAxis t ht)).re / (G_d8 (imagAxis t ht)).re) *
      ((F_d8 (imagAxis t ht)).re * (G_d8 (imagAxis t ht)).re) =
      (D F_d8 (imagAxis t ht)).re * (G_d8 (imagAxis t ht)).re -
        (F_d8 (imagAxis t ht)).re * (D G_d8 (imagAxis t ht)).re by
    field_simp [hFre.ne', hGre.ne']] at hmul
  rw [L10_d8_apply, Complex.sub_re, Complex.mul_re, Complex.mul_re,
    isImagAxisPos_F_d8.im_eq_zero t ht, isImagAxisPos_G_d8.im_eq_zero t ht]; linarith

private lemma normalizedDerivOfComplex_im_eq_zero {F : ℍ → ℂ} (hF : MDiff F)
    (him : ∀ u : ℝ, (hu : 0 < u) → (F (imagAxis u hu)).im = 0) {t : ℝ} (ht : 0 < t) :
    (D F (imagAxis t ht)).im = 0 := by
  have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 t]
      fun u : ℝ ↦ if hu : 0 < u then (F (imagAxis u hu)).im else 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u)
    simp only [hu, ↓reduceDIte, him u hu]
  exact (mul_eq_zero.mp (((hasDerivAt_im_comp_imagAxis hF ht).congr_of_eventuallyEq hev).unique
    (hasDerivAt_const t (0 : ℝ)))).resolve_left (by nlinarith [Real.pi_pos])

/-- Anti-Serre positivity proof `\mathcal{L}_{1, 0} \in \QM_{24}^{2, +}(\Gamma(2))` via
`cor_serrepos` at weight `k = 22` and cusp vanishing-order comparison. -/
theorem isPosQuasiModular_L10_d8 :
    IsPosQuasiModular (CongruenceSubgroup.Gamma 2) 24 2 L10_d8 := by
  refine cor_serrepos (k := 22) L10_d8_mem_quasiModularSubmodule
    (by simpa using isImagAxisPos_serreDerivative_L10_d8) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_L10_d8_re_pos_atTop] with t ht hre
  have hDF := normalizedDerivOfComplex_im_eq_zero
    (mdifferentiable_of_mem_quasiModularSubmodule F_d8_mem_quasiModularSubmodule)
    isImagAxisPos_F_d8.im_eq_zero ht
  have hDG := normalizedDerivOfComplex_im_eq_zero
    (mdifferentiable_of_mem_quasiModularSubmodule G_d8_mem_quasiModularSubmodule)
    isImagAxisPos_G_d8.im_eq_zero ht
  have him : (L10_d8 (imagAxis t ht)).im = 0 := by
    rw [L10_d8_apply]; simp only [Complex.sub_im, Complex.mul_im, hDF, hDG,
      isImagAxisPos_F_d8.im_eq_zero t ht, isImagAxisPos_G_d8.im_eq_zero t ht,
      mul_zero, zero_mul, add_zero, sub_zero]
  exact ⟨ht, (L10_d8 (imagAxis t ht)).re, hre ht,
    Complex.ext (Complex.ofReal_re _).symm (him.trans (Complex.ofReal_im _).symm)⟩

/-! ### 5. Explicit `\Gamma(2)` Factorization Proof (Appendix B.4) and Proposition 5.2 -/

/-- Auxiliary quasimodular factor `L = E_4 - (1 / 2) E_2 (H_2 + 2 H_4)`. -/
@[nolint defsWithUnderscore]
noncomputable def L_d8 : ℍ → ℂ :=
  (ModularForm.E₄ : ℍ → ℂ) - (1 / 2 : ℂ) • (EisensteinSeries.E2 * (H2 + (2 : ℂ) • H4))
theorem L_d8_def : L_d8 = (ModularForm.E₄ : ℍ → ℂ) -
    (1 / 2 : ℂ) • (EisensteinSeries.E2 * (H2 + (2 : ℂ) • H4)) := (rfl)
@[simp] theorem L_d8_apply (z : ℍ) :
    L_d8 z = ModularForm.E₄ z - (1 / 2 : ℂ) * (EisensteinSeries.E2 z * (H2 z + 2 * H4 z)) := (rfl)

/-- Decomposition `L = (3 / 4) H_2^2 + (1 / 4) (H_2 + 2 H_4) (H_2 + 2 H_4 - 2 E_2)`. -/
theorem L_d8_eq_decomp : L_d8 = (3 / 4 : ℂ) • H2 ^ 2 +
    (1 / 4 : ℂ) • ((H2 + (2 : ℂ) • H4) * (H2 + (2 : ℂ) • H4 - (2 : ℂ) • EisensteinSeries.E2)) := by
  ext z; have hE4 := congrFun E4_eq_H2_H4 z
  simp only [L_d8_apply, Pi.add_apply, Pi.smul_apply, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply,
    smul_eq_mul] at hE4 ⊢; rw [hE4]; ring

/-- Positivity of `L = E_4 - (1 / 2) E_2 (H_2 + 2 H_4)` on the imaginary axis. -/
theorem lem_L_d8_pos : IsImagAxisPos L_d8 := by
  have hdiff_pos : IsImagAxisPos (H2 + (2 : ℂ) • H4 - (2 : ℂ) • EisensteinSeries.E2) := by
    intro t ht; set r : ℝ := Real.exp (-2 * Real.pi * t); have hr_pos : 0 < r := Real.exp_pos _
    have ofReal_tsum_pnat (a : ℕ+ → ℕ) : (∑' n : ℕ+, (a n : ℂ) * (r : ℂ) ^ (n : ℕ)) =
        ((∑' n : ℕ+, (a n : ℝ) * r ^ (n : ℕ) : ℝ) : ℂ) :=
      (tsum_congr fun _ ↦ by push_cast; rfl).trans (Complex.ofReal_tsum _).symm
    have h1 := H2_add_two_mul_H4_sub_two_q_expansion (imagAxis t ht)
    rw [cexp_two_pi_I_imagAxis t ht, ofReal_tsum_pnat fun n ↦ r4 (2 * n)] at h1
    have h2 := E2_eq_tsum (imagAxis t ht)
    rw [cexp_two_pi_I_imagAxis t ht, ofReal_tsum_pnat fun n ↦ sigma 1 n] at h2
    have hsum_sig : Summable fun n : ℕ+ ↦ (sigma 1 n : ℝ) * r ^ (n : ℕ) :=
      (Complex.reCLM.summable (summable_sigma_mul_cexp_pnat (le_refl 1) (imagAxis t ht))).congr
        fun n ↦ by rw [Complex.reCLM_apply, cexp_two_pi_I_imagAxis t ht, ← Complex.ofReal_pow,
          ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsig1 : sigma 1 1 = 1 := by decide
    have hsig_pos : 0 < ∑' n : ℕ+, (sigma 1 n : ℝ) * r ^ (n : ℕ) :=
      lt_of_lt_of_le (by simp [hsig1, hr_pos] : 0 < (sigma 1 (1 : ℕ+) : ℝ) * r ^ ((1 : ℕ+) : ℕ))
        (hsum_sig.le_tsum 1 fun n _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_pos.le _))
    have hr4_nn : 0 ≤ ∑' n : ℕ+, (r4 (2 * n) : ℝ) * r ^ (n : ℕ) :=
      tsum_nonneg fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_pos.le _)
    refine ⟨2 * ∑' n : ℕ+, (r4 (2 * n) : ℝ) * r ^ (n : ℕ) +
      48 * ∑' n : ℕ+, (sigma 1 n : ℝ) * r ^ (n : ℕ), by linarith, ?_⟩
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]; linear_combination h1 - 2 * h2
  rw [L_d8_eq_decomp, show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num,
    show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num]
  have hJ : IsImagAxisPos (H2 + (2 : ℂ) • H4) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
    exact isImagAxisPos_H2.add (isImagAxisPos_ofReal_smul isImagAxisPos_H4 (by positivity))
  exact (isImagAxisPos_ofReal_smul (isImagAxisPos_H2.pow 2) (by positivity)).add
    (isImagAxisPos_ofReal_smul (hJ.mul hdiff_pos) (by positivity))

/-- Explicit `\Gamma(2)` factorization
`\mathcal{L}_{1, 0} = (15 / 2) H_2^3 (H_2 + H_4)^2 H_4^2 (E_2 E_4 - E_6) L`. -/
theorem lem_d8ineqfactor : L10_d8 = (15 / 2 : ℂ) • (H2 ^ 3 * (H2 + H4) ^ 2 * H4 ^ 2 *
    (EisensteinSeries.E2 * (ModularForm.E₄ : ℍ → ℂ) - (ModularForm.E₆ : ℍ → ℂ)) * L_d8) := by
  rw [L10_d8_eq_serreDerivative, serreDerivative_ten_F_d8, serreDerivative_ten_G_d8]
  ext z; have hE4 := congrFun E4_eq_H2_H4 z; have hE6 := congrFun E6_eq_H2_H4 z
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.add_apply, smul_eq_mul,
    F_d8_apply, G_d8_apply, L_d8_apply] at hE4 hE6 ⊢; rw [hE6, hE4]; ring

/-- Second independent proof of imaginary-axis positivity `IsImagAxisPos L10_d8` via the `Γ(2)`
factorization. -/
theorem isImagAxisPos_L10_d8_of_factor : IsImagAxisPos L10_d8 := by
  have hE2E4_sub_E6 : IsImagAxisPos
      (EisensteinSeries.E2 * (ModularForm.E₄ : ℍ → ℂ) - (ModularForm.E₆ : ℍ → ℂ)) := by
    rw [show EisensteinSeries.E2 * (ModularForm.E₄ : ℍ → ℂ) - (ModularForm.E₆ : ℍ → ℂ) =
      ((720 : ℝ) : ℂ) • X6_1 by ext z; simp [X6_1_apply]]
    exact isImagAxisPos_ofReal_smul isImagAxisPos_X4_2_and_X6_1.2 (by positivity)
  rw [lem_d8ineqfactor, show (15 / 2 : ℂ) = ((15 / 2 : ℝ) : ℂ) by norm_num]
  exact isImagAxisPos_ofReal_smul
    (((((isImagAxisPos_H2.pow 3).mul ((isImagAxisPos_H2.add isImagAxisPos_H4).pow 2)).mul
      (isImagAxisPos_H4.pow 2)).mul hE2E4_sub_E6).mul lem_L_d8_pos) (by positivity)

/-- Strict decrease of `t ↦ Re(F(it)) / Re(G(it))` on `(0, ∞)`. -/
theorem prop_d8decrease : StrictAntiOn (fun t : ℝ ↦ if ht : 0 < t then
    (F_d8 (imagAxis t ht)).re / (G_d8 (imagAxis t ht)).re else 0) (Set.Ioi 0) :=
  strictAntiOn_re_div_comp_imagAxis
    (mdifferentiable_of_mem_quasiModularSubmodule F_d8_mem_quasiModularSubmodule)
    (mdifferentiable_of_mem_quasiModularSubmodule G_d8_mem_quasiModularSubmodule)
    isImagAxisPos_F_d8.im_eq_zero isImagAxisPos_G_d8
    (L10_d8_def ▸ (isPosQuasiModular_iff.mp isPosQuasiModular_L10_d8).2)

/-! ### 6. Main `8`-Dimensional Modular Form Inequalities (Theorem 1.1) -/

/-- Normalized first inequality `0 < F(it) + (18 / \pi^2) G(it)` for `t > 0`. -/
theorem d8ineq1new {t : ℝ} (ht : 0 < t) :
    0 < (F_d8 (imagAxis t ht)).re + (18 / Real.pi ^ 2) * (G_d8 (imagAxis t ht)).re :=
  add_pos (isImagAxisPos_F_d8.re_pos t ht)
    (mul_pos (by positivity) (isImagAxisPos_G_d8.re_pos t ht))

/-- Normalized second inequality `F(it) - (18 / \pi^2) G(it) < 0` for `t > 0`. -/
theorem d8ineq2new {t : ℝ} (ht : 0 < t) :
    (F_d8 (imagAxis t ht)).re - (18 / Real.pi ^ 2) * (G_d8 (imagAxis t ht)).re < 0 := by
  have hlt := lt_of_strictAntiOn_of_tendsto_nhdsGT_zero prop_d8decrease prop_d8limit ht
  simp only [ht, ↓reduceDIte] at hlt
  exact sub_neg.mpr ((div_lt_iff₀ (isImagAxisPos_G_d8.re_pos t ht)).mp hlt)

/-- Modular form inequalities in dimension `8`: for every `t > 0`, `\phi_0(it)` and `\psi_S(it)`
are real and satisfy `0 < \phi_0(it) - (36 / \pi^2) \psi_S(it)` and
`\phi_0(it) + (36 / \pi^2) \psi_S(it) < 0`. -/
theorem thm_d8ineq (t : ℝ) (ht : 0 < t) :
    (phi0_d8 (imagAxis t ht)).im = 0 ∧ (psiS_d8 (imagAxis t ht)).im = 0 ∧
      0 < (phi0_d8 (imagAxis t ht)).re - (36 / Real.pi ^ 2) * (psiS_d8 (imagAxis t ht)).re ∧
      (phi0_d8 (imagAxis t ht)).re + (36 / Real.pi ^ 2) * (psiS_d8 (imagAxis t ht)).re < 0 := by
  have him_psi : (psiS_d8 (imagAxis t ht)).im = 0 := by
    have h := isImagAxisPos_neg_psiS_d8.im_eq_zero t ht
    rwa [Pi.neg_apply, Complex.neg_im, neg_eq_zero] at h
  set a := (phi0_d8 (imagAxis t ht)).re; set b := (psiS_d8 (imagAxis t ht)).re
  obtain ⟨d, hd_pos, hd_eq⟩ := isImagAxisPos_discriminant t ht
  have hF_re : (F_d8 (imagAxis t ht)).re = d * a := by
    rw [F_d8_eq_discriminant_mul_phi0_d8, hd_eq, Complex.re_ofReal_mul]
  have hG_re : (G_d8 (imagAxis t ht)).re = -2 * d * b := by
    have h := congrArg Complex.re (G_d8_eq_neg_two_mul_discriminant_mul_psiS_d8 (imagAxis t ht))
    rwa [hd_eq, show -2 * (d : ℂ) * psiS_d8 (imagAxis t ht) =
      ((-2 * d : ℝ) : ℂ) * psiS_d8 (imagAxis t ht) by push_cast; ring, Complex.re_ofReal_mul] at h
  have h1 := d8ineq1new ht; have h2 := d8ineq2new ht; rw [hF_re, hG_re] at h1 h2
  rw [show d * a + 18 / Real.pi ^ 2 * (-2 * d * b) = d * (a - 36 / Real.pi ^ 2 * b) by ring] at h1
  rw [show d * a - 18 / Real.pi ^ 2 * (-2 * d * b) = d * (a + 36 / Real.pi ^ 2 * b) by ring] at h2
  exact ⟨isImagAxisPos_phi0_d8.im_eq_zero t ht, him_psi,
    pos_of_mul_pos_right h1 hd_pos.le, neg_of_mul_neg_right h2 hd_pos.le⟩

/-- Refutation at `t = 1` of the strict positive inequality
`0 < \phi_0(i) + (36 / \pi^2) \psi_S(i)`. -/
theorem thm_d8ineq2_literal_false_at_one :
    ¬ (0 < (phi0_d8 (imagAxis 1 one_pos)).re +
      (36 / Real.pi ^ 2) * (psiS_d8 (imagAxis 1 one_pos)).re) :=
  not_lt.mpr (thm_d8ineq 1 one_pos).2.2.2.le

end Papers.arxiv_2406_14659
