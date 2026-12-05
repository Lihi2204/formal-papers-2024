module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pintu Bhunia, Raj Kumar Nayak, "Numerical
   Radius Inequalities via Orlicz function", arXiv:2408.12848, https://arxiv.org/abs/2408.12848.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_12848/README.md.
-/

public import Papers.arxiv_2408_12848.OrliczPrelims

/-!
# Orlicz Numerical Radius Bounds for Bounded Linear Operators

This module formalizes the main Orlicz-function numerical radius inequalities and their power,
exponential, and classical specializations from Section 2 (Theorems 2.14–2.26) of Pintu Bhunia and
Raj Kumar Nayak, *Numerical Radius Inequalities via Orlicz function* (`arXiv:2408.12848`).

## Main declarations

- `Papers.arxiv_2408_12848.orlicz_numericalRadius_sq_le_general_mixed`,
  `Papers.arxiv_2408_12848.numericalRadius_sq_le_general_mixed`,
  `Papers.arxiv_2408_12848.numericalRadius_sq_le_third_modulus`: Theorem 2.14 and Corollaries
  2.15–2.16 via Kato's mixed Schwarz inequality, Buzano's inequality, and sub-multiplicative Orlicz
  functions.
- `Papers.arxiv_2408_12848.orlicz_numericalRadius_sq_le_convex_combination_first`,
  `Papers.arxiv_2408_12848.orlicz_numericalRadius_sq_le_convex_combination_second`: Theorem 2.17
  generalizing the Bhunia–Paul convex-combination numerical radius inequalities to Orlicz functions.
- `Papers.arxiv_2408_12848.orlicz_numericalRadius_sq_le_mixed_convex_first`,
  `Papers.arxiv_2408_12848.orlicz_numericalRadius_sq_le_mixed_convex_second`,
  `Papers.arxiv_2408_12848.orlicz_numericalRadius_sq_le_half_opNorm_sq_add`: Theorem 2.18 and
  Corollary 2.19.
- `Papers.arxiv_2408_12848.orlicz_numericalRadius_sq_le_modulus_add_I_mul`,
  `Papers.arxiv_2408_12848.orlicz_numericalRadius_le_half_opNorm_modulus_add`: Theorem 2.20 and
  Corollary 2.21.
- `Papers.arxiv_2408_12848.orlicz_numericalRadius_sq_le_min_half`,
  `Papers.arxiv_2408_12848.rpow_numericalRadius_sq_le_min_half`,
  `Papers.arxiv_2408_12848.orlicz_numericalRadius_sq_le_min_half_outside`,
  `Papers.arxiv_2408_12848.exp_numericalRadius_sq_le_sq`,
  `Papers.arxiv_2408_12848.exp_numericalRadius_sq_le_modulus_prod`,
  `Papers.arxiv_2408_12848.exp_numericalRadius_pow_four_le`: Theorem 2.22, Remark 2.23, Theorem
  2.24, and Corollaries 2.25–2.26.

## Source correspondence

Read against `main.tex` (`arXiv:2408.12848`):
- Theorem 2.14: `orlicz_numericalRadius_sq_le_general_mixed`.
- Corollary 2.15 & Corollary 2.16: `numericalRadius_sq_le_general_mixed`,
  `numericalRadius_sq_le_third_modulus`.
- Theorem 2.17: `orlicz_numericalRadius_sq_le_convex_combination_first`,
  `orlicz_numericalRadius_sq_le_convex_combination_second`.
- Theorem 2.18 & Corollary 2.19:
  `orlicz_numericalRadius_sq_le_mixed_convex_first`,
  `orlicz_numericalRadius_sq_le_mixed_convex_second`,
  `orlicz_numericalRadius_sq_le_half_opNorm_sq_add`.
- Theorem 2.20 & Corollary 2.21: `orlicz_numericalRadius_sq_le_modulus_add_I_mul`,
  `orlicz_numericalRadius_le_half_opNorm_modulus_add`.
- Theorem 2.22 & Remark 2.23: `orlicz_numericalRadius_sq_le_min_half`,
  `rpow_numericalRadius_sq_le_min_half`.
- Theorem 2.24, Corollary 2.25 & Corollary 2.26:
  `orlicz_numericalRadius_sq_le_min_half_outside`, `exp_numericalRadius_sq_le_sq`,
  `exp_numericalRadius_sq_le_modulus_prod`, `exp_numericalRadius_pow_four_le`.

## Formalization Notes

- In Theorem 2.17 (`\label{th 3}`, line 381 of `main.tex`), the second displayed inequality prints
  a stray `w` before
  `\left\|\frac{\alpha}{4}\phi(|T^*|^2) + (1-\frac{3\alpha}{4})\phi(|T|^2)\right\|`; line 401
  proves the norm bound stated in `orlicz_numericalRadius_sq_le_convex_combination_second` by
  replacing $T$ with $T^*$.
-/

@[expose] public section

open Filter Topology Set
open scoped InnerProduct InnerProductSpace ComplexConjugate ComplexStarModule NNReal

namespace Papers.arxiv_2408_12848

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma re_inner_real_smul_right (a : ℝ) (T : E →L[ℂ] E) (x : E) :
    RCLike.re ⟪x, (a • T) x⟫_ℂ = a * RCLike.re ⟪x, T x⟫_ℂ := by
  rw [← Complex.coe_smul, smul_apply, inner_smul_right,
    RCLike.re_to_complex, Complex.re_ofReal_mul, RCLike.re_to_complex]

variable [CompleteSpace E]

private lemma cfc_nonneg_of_nonneg_fun {f : ℝ → ℝ} (hf : ∀ t ≥ 0, 0 ≤ f t) {A : E →L[ℂ] E}
    (hA : 0 ≤ A) : 0 ≤ cfc f A :=
  cfc_nonneg fun t ht ↦ hf t (spectrum_nonneg_of_nonneg hA ht)

private lemma inner_selfAdjoint_eq_ofReal {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (x : E) :
    ⟪x, A x⟫_ℂ = (RCLike.re ⟪x, A x⟫_ℂ : ℂ) := by
  have him : (⟪x, A x⟫_ℂ).im = 0 := by
    refine Complex.conj_eq_iff_im.mp ?_
    rw [inner_conj_symm]
    exact hA.isSymmetric.apply_clm x x
  rw [Complex.ext_iff]
  simp [RCLike.re_to_complex, him]

private lemma norm_cfc_apply_sq_eq_re_inner {A : E →L[ℂ] E} {h : ℝ → ℝ}
    (hh : ContinuousOn h (spectrum ℝ A)) (z : E) :
    ‖cfc h A z‖ ^ 2 = RCLike.re ⟪z, cfc (fun t ↦ h t ^ 2) A z⟫_ℂ := by
  have hsa : IsSelfAdjoint (cfc h A) := cfc_predicate h A
  have hmul : cfc h A ∘L cfc h A = cfc (fun t ↦ h t ^ 2) A := by
    rw [← ContinuousLinearMap.mul_def, ← cfc_mul h h A hh hh]
    exact cfc_congr fun r _ ↦ (sq (h r)).symm
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hsa.isSymmetric.apply_clm _ _,
    ← ContinuousLinearMap.comp_apply (f := cfc h A), hmul, inner_re_symm]

private lemma cfc_id_eq_self {A : E →L[ℂ] E} (hA : 0 ≤ A) :
    cfc OrliczFunction.id A = A :=
  cfc_id' ℝ A (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).isSelfAdjoint

private lemma cfc_sqrt_sq_eq_self {A : E →L[ℂ] E} (hA : 0 ≤ A) :
    cfc (fun s ↦ Real.sqrt s ^ 2) A = A := by
  have hspec : spectrum ℝ A ⊆ Ici 0 := fun _ hr ↦ spectrum_nonneg_of_nonneg hA hr
  calc cfc (fun s ↦ Real.sqrt s ^ 2) A
      = cfc (fun s : ℝ ↦ s) A := cfc_congr fun s hs ↦ Real.sq_sqrt (hspec hs)
    _ = A := cfc_id' ℝ A (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).isSelfAdjoint

private lemma cfc_sqrt_pow_four_eq_sq {A : E →L[ℂ] E} (hA : 0 ≤ A) :
    cfc (fun s ↦ Real.sqrt s ^ 4) A = A ^ 2 := by
  have hspec : spectrum ℝ A ⊆ Ici 0 := fun _ hr ↦ spectrum_nonneg_of_nonneg hA hr
  have hAsa : IsSelfAdjoint A := (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).isSelfAdjoint
  calc cfc (fun s ↦ Real.sqrt s ^ 4) A
      = cfc (fun s : ℝ ↦ s ^ 2) A := cfc_congr fun s hs ↦ by
          rw [show Real.sqrt s ^ 4 = (Real.sqrt s ^ 2) ^ 2 by ring, Real.sq_sqrt (hspec hs)]
    _ = A ^ 2 := by rw [cfc_pow (fun s : ℝ ↦ s) 2 A (by fun_prop), cfc_id' ℝ A hAsa]

private lemma modulus_sq_eq_adjoint_comp (T : E →L[ℂ] E) :
    T.modulus ^ 2 = (T†) ∘L T := by
  have hsa : IsSelfAdjoint (T.modulus ^ 2 - (T†) ∘L T) :=
    (T.isSelfAdjoint_modulus.pow 2).sub
      (ContinuousLinearMap.isPositive_adjoint_comp_self T).isSelfAdjoint
  rw [← sub_eq_zero, ← ContinuousLinearMap.coe_inj, ContinuousLinearMap.toLinearMap_zero]
  refine hsa.isSymmetric.inner_map_self_eq_zero.mp fun x ↦ ?_
  rw [ContinuousLinearMap.toLinearMap_sub, LinearMap.sub_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, inner_sub_left,
    (T.isSelfAdjoint_modulus.pow 2).isSymmetric.apply_clm x x,
    inner_selfAdjoint_eq_ofReal (T.isSelfAdjoint_modulus.pow 2) x,
    re_inner_modulus_sq_eq_norm_sq, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  exact sub_self ((‖T x‖ : ℂ) ^ 2)

private lemma modulus_sq_nonneg (T : E →L[ℂ] E) : 0 ≤ T.modulus ^ 2 := by
  rw [modulus_sq_eq_adjoint_comp]
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self T)

private lemma norm_inner_sq_le_re_inner_modulus_mul (T : E →L[ℂ] E) (x : E) :
    ‖⟪x, T x⟫_ℂ‖ ^ 2 ≤ RCLike.re ⟪x, T.modulus x⟫_ℂ * RCLike.re ⟪x, (T†).modulus x⟫_ℂ := by
  rw [norm_inner_symm]
  have hraw := kato_mixed_schwarz T Real.continuous_sqrt.continuousOn
    Real.continuous_sqrt.continuousOn (fun s hs ↦ Real.mul_self_sqrt hs) x x
  have hspec_T : spectrum ℝ T.modulus ⊆ Ici 0 := fun _ hr ↦
    spectrum_nonneg_of_nonneg T.modulus_nonneg hr
  have hspec_Ta : spectrum ℝ (T†).modulus ⊆ Ici 0 := fun _ hr ↦
    spectrum_nonneg_of_nonneg (T†).modulus_nonneg hr
  calc ‖⟪T x, x⟫_ℂ‖ ^ 2
      ≤ (‖cfc Real.sqrt T.modulus x‖ * ‖cfc Real.sqrt (T†).modulus x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hraw 2
    _ = ‖cfc Real.sqrt T.modulus x‖ ^ 2 * ‖cfc Real.sqrt (T†).modulus x‖ ^ 2 := by ring
    _ = RCLike.re ⟪x, T.modulus x⟫_ℂ * RCLike.re ⟪x, (T†).modulus x⟫_ℂ := by
        rw [norm_cfc_apply_sq_eq_re_inner (Real.continuous_sqrt.continuousOn.mono hspec_T) x,
          norm_cfc_apply_sq_eq_re_inner (Real.continuous_sqrt.continuousOn.mono hspec_Ta) x,
          cfc_sqrt_sq_eq_self T.modulus_nonneg, cfc_sqrt_sq_eq_self (T†).modulus_nonneg]

private lemma re_inner_modulus_nonneg (T : E →L[ℂ] E) (x : E) :
    0 ≤ RCLike.re ⟪x, T.modulus x⟫_ℂ :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp T.modulus_nonneg).re_inner_nonneg_right x

private lemma re_inner_adjoint_modulus_nonneg (T : E →L[ℂ] E) (x : E) :
    0 ≤ RCLike.re ⟪x, (T†).modulus x⟫_ℂ :=
  re_inner_modulus_nonneg (T†) x

private lemma numericalRadius_modulus_comp_adjoint_modulus_comm (T : E →L[ℂ] E) :
    (T.modulus ∘L (T†).modulus).numericalRadius =
      ((T†).modulus ∘L T.modulus).numericalRadius := by
  have hadj : ((T.modulus ∘L (T†).modulus)†) = (T†).modulus ∘L T.modulus := by
    rw [ContinuousLinearMap.adjoint_comp, T.isSelfAdjoint_modulus.adjoint_eq,
      (T†).isSelfAdjoint_modulus.adjoint_eq]
  rw [← hadj, ContinuousLinearMap.numericalRadius_adjoint]

private lemma numericalRadius_modulus_comp_adjoint_modulus_le (T : E →L[ℂ] E) :
    (T.modulus ∘L (T†).modulus).numericalRadius ≤
      (1 / 2) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ := by
  rw [ContinuousLinearMap.numericalRadius_le_iff (by positivity)]
  intro x hx
  have hinner : ⟪x, (T.modulus ∘L (T†).modulus) x⟫_ℂ = ⟪T.modulus x, (T†).modulus x⟫_ℂ := by
    rw [ContinuousLinearMap.comp_apply, T.isSelfAdjoint_modulus.isSymmetric.apply_clm]
  have ham : ‖T.modulus x‖ * ‖(T†).modulus x‖ ≤
      (‖T.modulus x‖ ^ 2 + ‖(T†).modulus x‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖T.modulus x‖ - ‖(T†).modulus x‖)]
  have hquad : RCLike.re ⟪x, (T.modulus ^ 2 + (T†).modulus ^ 2) x⟫_ℂ =
      ‖T.modulus x‖ ^ 2 + ‖(T†).modulus x‖ ^ 2 := by
    rw [add_apply, inner_add_right, map_add, re_inner_modulus_sq_eq_norm_sq,
      re_inner_adjoint_modulus_sq_eq_norm_sq, T.norm_modulus_apply x, (T†).norm_modulus_apply x]
  rw [hinner]
  calc ‖⟪T.modulus x, (T†).modulus x⟫_ℂ‖
      ≤ ‖T.modulus x‖ * ‖(T†).modulus x‖ := norm_inner_le_norm _ _
    _ ≤ (‖T.modulus x‖ ^ 2 + ‖(T†).modulus x‖ ^ 2) / 2 := ham
    _ = (1 / 2) * RCLike.re ⟪x, (T.modulus ^ 2 + (T†).modulus ^ 2) x⟫_ℂ := by rw [hquad]; ring
    _ ≤ (1 / 2) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ :=
        mul_le_mul_of_nonneg_left (re_inner_le_opNorm_of_unit _ hx) (by norm_num)

private lemma numericalRadius_sq_op_le (T : E →L[ℂ] E) :
    (T ^ 2).numericalRadius ≤ (1 / 2) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ := by
  rw [ContinuousLinearMap.numericalRadius_le_iff (by positivity)]
  intro x hx
  have hinner : ⟪x, (T ^ 2) x⟫_ℂ = ⟪(T†) x, T x⟫_ℂ := by
    rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left]
  have ham : ‖(T†) x‖ * ‖T x‖ ≤ (‖(T†) x‖ ^ 2 + ‖T x‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖(T†) x‖ - ‖T x‖)]
  have hquad : RCLike.re ⟪x, (T.modulus ^ 2 + (T†).modulus ^ 2) x⟫_ℂ =
      ‖(T†) x‖ ^ 2 + ‖T x‖ ^ 2 := by
    rw [add_apply, inner_add_right, map_add, re_inner_modulus_sq_eq_norm_sq,
      re_inner_adjoint_modulus_sq_eq_norm_sq, add_comm]
  rw [hinner]
  calc ‖⟪(T†) x, T x⟫_ℂ‖
      ≤ ‖(T†) x‖ * ‖T x‖ := norm_inner_le_norm _ _
    _ ≤ (‖(T†) x‖ ^ 2 + ‖T x‖ ^ 2) / 2 := ham
    _ = (1 / 2) * RCLike.re ⟪x, (T.modulus ^ 2 + (T†).modulus ^ 2) x⟫_ℂ := by rw [hquad]; ring
    _ ≤ (1 / 2) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ :=
        mul_le_mul_of_nonneg_left (re_inner_le_opNorm_of_unit _ hx) (by norm_num)

private lemma norm_inner_sq_le_half_re_inner_add_sq (T : E →L[ℂ] E) {x : E} (hx : ‖x‖ = 1) :
    ‖⟪x, (T ^ 2) x⟫_ℂ‖ ^ 2 ≤ (1 / 2) * ‖T.modulus ^ 4 + (T†).modulus ^ 4‖ := by
  have hinner : ⟪x, (T ^ 2) x⟫_ℂ = ⟪(T†) x, T x⟫_ℂ := by
    rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left]
  have hcs : ‖⟪x, (T ^ 2) x⟫_ℂ‖ ^ 2 ≤ ‖(T†) x‖ ^ 2 * ‖T x‖ ^ 2 := by
    rw [hinner, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  have ham : ‖(T†) x‖ ^ 2 * ‖T x‖ ^ 2 ≤ (‖(T†) x‖ ^ 4 + ‖T x‖ ^ 4) / 2 := by
    nlinarith [sq_nonneg (‖(T†) x‖ ^ 2 - ‖T x‖ ^ 2)]
  have hp4_T : ‖T x‖ ^ 4 ≤ RCLike.re ⟪x, (T.modulus ^ 4) x⟫_ℂ := by
    have hm := mccarthy_unit_vector (modulus_sq_nonneg T) (by norm_num : (1 : ℝ) ≤ 2) hx
    rw [re_inner_modulus_sq_eq_norm_sq, Real.rpow_two, ← pow_mul] at hm
    have hpow : (T.modulus ^ 2) ^ (2 : ℝ) = T.modulus ^ 4 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        CFC.rpow_natCast (T.modulus ^ 2) 2 (modulus_sq_nonneg T), ← pow_mul]
    rwa [hpow] at hm
  have hp4_Ta : ‖(T†) x‖ ^ 4 ≤ RCLike.re ⟪x, ((T†).modulus ^ 4) x⟫_ℂ := by
    have hm := mccarthy_unit_vector (modulus_sq_nonneg (T†)) (by norm_num : (1 : ℝ) ≤ 2) hx
    rw [re_inner_adjoint_modulus_sq_eq_norm_sq, Real.rpow_two, ← pow_mul] at hm
    have hpow : ((T†).modulus ^ 2) ^ (2 : ℝ) = (T†).modulus ^ 4 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        CFC.rpow_natCast ((T†).modulus ^ 2) 2 (modulus_sq_nonneg (T†)), ← pow_mul]
    rwa [hpow] at hm
  have hsum_le : (‖(T†) x‖ ^ 4 + ‖T x‖ ^ 4) / 2 ≤
      (1 / 2) * RCLike.re ⟪x, (T.modulus ^ 4 + (T†).modulus ^ 4) x⟫_ℂ := by
    rw [add_apply, inner_add_right, map_add]
    linarith
  exact hcs.trans <| ham.trans <| hsum_le.trans <|
    mul_le_mul_of_nonneg_left (re_inner_le_opNorm_of_unit _ hx) (by norm_num)

end Helpers

/-! ### Theorem 2.14 and Corollaries 2.15–2.16 -/

section Theorem2_14

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Theorem 2.14**: for `T : E →L[ℂ] E`, non-negative continuous functions `g, h` on `[0, ∞)`
satisfying `g s * h s = s`, a non-negative function `f` on `(0, 1)`, `t ∈ (0, 1)`, and a
sub-multiplicative Orlicz function `φ`, `φ (T.numericalRadius ^ 2)` is bounded above by the weighted
sum of `‖cfc φ (cfc (fun s ↦ g s ^ 4) T.modulus) + cfc φ (cfc (fun s ↦ h s ^ 4) (T†).modulus)‖`,
`φ (((cfc (fun s ↦ h s ^ 2) (T†).modulus) ∘L (cfc (fun s ↦ g s ^ 2) T.modulus)).numericalRadius)`,
and `φ T.numericalRadius * ‖cfc φ (cfc (fun s ↦ g s ^ 2) T.modulus) +
cfc φ (cfc (fun s ↦ h s ^ 2) (T†).modulus)‖`. -/
theorem orlicz_numericalRadius_sq_le_general_mixed (T : E →L[ℂ] E) {g h : ℝ → ℝ}
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hh_nn : ∀ s ≥ 0, 0 ≤ h s)
    (hg : ContinuousOn g (Ici 0)) (hh : ContinuousOn h (Ici 0))
    (hgh : ∀ s ≥ 0, g s * h s = s)
    {f : ℝ → ℝ} (hf : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ f s) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (φ : OrliczFunction) (hφ : φ.IsSubmultiplicative) :
    φ (T.numericalRadius ^ 2) ≤
      (f t / (4 * (1 + f t))) *
        ‖cfc φ (cfc (fun s ↦ g s ^ 4) T.modulus) + cfc φ (cfc (fun s ↦ h s ^ 4) (T†).modulus)‖ +
      (f t / (2 * (1 + f t))) *
        φ (((cfc (fun s ↦ h s ^ 2) (T†).modulus) ∘L
          (cfc (fun s ↦ g s ^ 2) T.modulus)).numericalRadius) +
      (1 / (2 * (1 + f t))) * φ T.numericalRadius *
        ‖cfc φ (cfc (fun s ↦ g s ^ 2) T.modulus) + cfc φ (cfc (fun s ↦ h s ^ 2) (T†).modulus)‖ := by
  have _ := hg_nn 0 le_rfl
  have _ := hh_nn 0 le_rfl
  have hft : 0 ≤ f t := hf t ht
  have hden : 0 < 1 + f t := by linarith
  set w1 : ℝ := f t / (1 + f t)
  set w2 : ℝ := 1 / (1 + f t)
  have hw1 : 0 ≤ w1 := div_nonneg hft hden.le
  have hw2 : 0 ≤ w2 := div_nonneg zero_le_one hden.le
  have hw_sum : w1 + w2 = 1 := by
    dsimp only [w1, w2]; rw [← add_div, add_comm, div_self hden.ne']
  set G2 : E →L[ℂ] E := cfc (fun s ↦ g s ^ 2) T.modulus
  set H2 : E →L[ℂ] E := cfc (fun s ↦ h s ^ 2) (T†).modulus
  set G4 : E →L[ℂ] E := cfc (fun s ↦ g s ^ 4) T.modulus
  set H4 : E →L[ℂ] E := cfc (fun s ↦ h s ^ 4) (T†).modulus
  have hG2_nn : 0 ≤ G2 := cfc_nonneg_of_nonneg_fun (fun _ _ ↦ sq_nonneg _) T.modulus_nonneg
  have hH2_nn : 0 ≤ H2 := cfc_nonneg_of_nonneg_fun (fun _ _ ↦ sq_nonneg _) (T†).modulus_nonneg
  have hG4_nn : 0 ≤ G4 := cfc_nonneg_of_nonneg_fun (fun _ _ ↦ by positivity) T.modulus_nonneg
  have hH4_nn : 0 ≤ H4 := cfc_nonneg_of_nonneg_fun (fun _ _ ↦ by positivity) (T†).modulus_nonneg
  have hG2_sa : IsSelfAdjoint G2 := cfc_predicate _ _
  have hH2_sa : IsSelfAdjoint H2 := cfc_predicate _ _
  have hspec_T : spectrum ℝ T.modulus ⊆ Ici 0 := fun _ hr ↦
    spectrum_nonneg_of_nonneg T.modulus_nonneg hr
  have hspec_Ta : spectrum ℝ (T†).modulus ⊆ Ici 0 := fun _ hr ↦
    spectrum_nonneg_of_nonneg (T†).modulus_nonneg hr
  have hC_nn : 0 ≤
      (f t / (4 * (1 + f t))) * ‖cfc φ G4 + cfc φ H4‖ +
      (f t / (2 * (1 + f t))) * φ ((H2 ∘L G2).numericalRadius) +
      (1 / (2 * (1 + f t))) * φ T.numericalRadius * ‖cfc φ G2 + cfc φ H2‖ :=
    add_nonneg
      (add_nonneg (mul_nonneg (by positivity) (norm_nonneg _))
        (mul_nonneg (by positivity) (φ.nonneg (H2 ∘L G2).numericalRadius_nonneg)))
      (mul_nonneg (mul_nonneg (by positivity) (φ.nonneg T.numericalRadius_nonneg)) (norm_nonneg _))
  refine phi_numericalRadius_pow_le_of_forall φ T (by norm_num) hC_nn fun x hx ↦ ?_
  set a : ℝ := RCLike.re ⟪x, G2 x⟫_ℂ
  set b : ℝ := RCLike.re ⟪x, H2 x⟫_ℂ
  have ha_nn : 0 ≤ a :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hG2_nn).re_inner_nonneg_right x
  have hb_nn : 0 ≤ b :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hH2_nn).re_inner_nonneg_right x
  have hkato_raw := kato_mixed_schwarz T hg hh hgh x x
  have hkato_sq : ‖⟪x, T x⟫_ℂ‖ ^ 2 ≤ a * b := by
    rw [norm_inner_symm]
    calc ‖⟪T x, x⟫_ℂ‖ ^ 2
        ≤ (‖cfc g T.modulus x‖ * ‖cfc h (T†).modulus x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hkato_raw 2
      _ = ‖cfc g T.modulus x‖ ^ 2 * ‖cfc h (T†).modulus x‖ ^ 2 := by ring
      _ = a * b := by
          rw [norm_cfc_apply_sq_eq_re_inner (hg.mono hspec_T) x,
            norm_cfc_apply_sq_eq_re_inner (hh.mono hspec_Ta) x]
  have hkato_sqrt : ‖⟪x, T x⟫_ℂ‖ ≤ Real.sqrt (a * b) :=
    Real.le_sqrt_of_sq_le hkato_sq
  have hstep1 : φ (‖⟪x, T x⟫_ℂ‖ ^ 2) ≤
      w1 * φ (a * b) + w2 * φ (‖⟪x, T x⟫_ℂ‖ * Real.sqrt (a * b)) := by
    have hsplit : φ (‖⟪x, T x⟫_ℂ‖ ^ 2) = w1 * φ (‖⟪x, T x⟫_ℂ‖ ^ 2) + w2 * φ (‖⟪x, T x⟫_ℂ‖ ^ 2) := by
      calc φ (‖⟪x, T x⟫_ℂ‖ ^ 2)
          = (w1 + w2) * φ (‖⟪x, T x⟫_ℂ‖ ^ 2) := by rw [hw_sum, one_mul]
        _ = w1 * φ (‖⟪x, T x⟫_ℂ‖ ^ 2) + w2 * φ (‖⟪x, T x⟫_ℂ‖ ^ 2) := by ring
    have hsq_le : ‖⟪x, T x⟫_ℂ‖ ^ 2 ≤ ‖⟪x, T x⟫_ℂ‖ * Real.sqrt (a * b) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hkato_sqrt (norm_nonneg _)
    rw [hsplit]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (φ.le_of_le (sq_nonneg _) hkato_sq) hw1)
      (mul_le_mul_of_nonneg_left (φ.le_of_le (sq_nonneg _) hsq_le) hw2)
  have hbuz_ab : a * b ≤ (‖G2 x‖ * ‖H2 x‖ + ‖⟪x, (H2 ∘L G2) x⟫_ℂ‖) / 2 := by
    have ha_inner : ⟪G2 x, x⟫_ℂ = (a : ℂ) := by
      rw [← inner_conj_symm, inner_selfAdjoint_eq_ofReal hG2_sa x, Complex.conj_ofReal]
    have hb_inner : ⟪x, H2 x⟫_ℂ = (b : ℂ) := inner_selfAdjoint_eq_ofReal hH2_sa x
    have hab_norm : a * b = ‖⟪G2 x, x⟫_ℂ * ⟪x, H2 x⟫_ℂ‖ := by
      rw [ha_inner, hb_inner, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg ha_nn hb_nn)]
    have hinner_norm : ‖⟪G2 x, H2 x⟫_ℂ‖ = ‖⟪x, (H2 ∘L G2) x⟫_ℂ‖ := by
      rw [ContinuousLinearMap.comp_apply, (hH2_sa.isSymmetric.apply_clm (G2 x) x).symm,
        norm_inner_symm (𝕜 := ℂ) (H2 (G2 x)) x]
    rw [hab_norm, ← hinner_norm]
    exact buzano_unit_vector (G2 x) (H2 x) x hx
  have hnorm_prod_le : ‖G2 x‖ * ‖H2 x‖ ≤
      (RCLike.re ⟪x, G4 x⟫_ℂ + RCLike.re ⟪x, H4 x⟫_ℂ) / 2 := by
    have ham : ‖G2 x‖ * ‖H2 x‖ ≤ (‖G2 x‖ ^ 2 + ‖H2 x‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖G2 x‖ - ‖H2 x‖)]
    have hG2_sq : ‖G2 x‖ ^ 2 = RCLike.re ⟪x, G4 x⟫_ℂ := by
      have hsq := norm_cfc_apply_sq_eq_re_inner ((hg.pow 2).mono hspec_T) x
      have hfun : cfc (fun t ↦ (g ^ 2) t ^ 2) T.modulus = G4 :=
        cfc_congr fun t _ ↦ by simp only [Pi.pow_apply]; ring
      rwa [hfun] at hsq
    have hH2_sq : ‖H2 x‖ ^ 2 = RCLike.re ⟪x, H4 x⟫_ℂ := by
      have hsq := norm_cfc_apply_sq_eq_re_inner ((hh.pow 2).mono hspec_Ta) x
      have hfun : cfc (fun t ↦ (h ^ 2) t ^ 2) (T†).modulus = H4 :=
        cfc_congr fun t _ ↦ by simp only [Pi.pow_apply]; ring
      rwa [hfun] at hsq
    linarith
  have hterm1 : φ (a * b) ≤
      (1 / 4) * ‖cfc φ G4 + cfc φ H4‖ + (1 / 2) * φ ((H2 ∘L G2).numericalRadius) := by
    have h1 := φ.le_of_le (mul_nonneg ha_nn hb_nn) hbuz_ab
    have h2 := φ.map_midpoint_le
      (mul_nonneg (norm_nonneg (G2 x)) (norm_nonneg (H2 x))) (norm_nonneg ⟪x, (H2 ∘L G2) x⟫_ℂ)
    have h3 := φ.le_of_le
      (mul_nonneg (norm_nonneg (G2 x)) (norm_nonneg (H2 x))) hnorm_prod_le
    have h4 := φ.map_midpoint_le
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hG4_nn).re_inner_nonneg_right x)
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hH4_nn).re_inner_nonneg_right x)
    have hjG4 := operator_jensen_nonneg hG4_nn φ.convexOn φ.continuousOn hx
    have hjH4 := operator_jensen_nonneg hH4_nn φ.convexOn φ.continuousOn hx
    have hquad4 : RCLike.re ⟪x, cfc φ G4 x⟫_ℂ + RCLike.re ⟪x, cfc φ H4 x⟫_ℂ ≤
        ‖cfc φ G4 + cfc φ H4‖ := by
      have := re_inner_le_opNorm_of_unit (cfc φ G4 + cfc φ H4) hx
      rwa [add_apply, inner_add_right, map_add] at this
    have hwHG := φ.le_of_le (norm_nonneg _) (norm_inner_le_numericalRadius_of_unit (H2 ∘L G2) hx)
    linarith
  have hterm2 : φ (‖⟪x, T x⟫_ℂ‖ * Real.sqrt (a * b)) ≤
      (1 / 2) * φ T.numericalRadius * ‖cfc φ G2 + cfc φ H2‖ := by
    have hsub := hφ (norm_nonneg ⟪x, T x⟫_ℂ) (Real.sqrt_nonneg (a * b))
    have hsqrt_am : Real.sqrt (a * b) ≤ (a + b) / 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      nlinarith [sq_nonneg (a - b)]
    have hφ_sqrt : φ (Real.sqrt (a * b)) ≤ (1 / 2) * ‖cfc φ G2 + cfc φ H2‖ := by
      have h1 := φ.le_of_le (Real.sqrt_nonneg _) hsqrt_am
      have h2 := φ.map_midpoint_le ha_nn hb_nn
      have hjG2 := operator_jensen_nonneg hG2_nn φ.convexOn φ.continuousOn hx
      have hjH2 := operator_jensen_nonneg hH2_nn φ.convexOn φ.continuousOn hx
      have hquad2 : RCLike.re ⟪x, cfc φ G2 x⟫_ℂ + RCLike.re ⟪x, cfc φ H2 x⟫_ℂ ≤
          ‖cfc φ G2 + cfc φ H2‖ := by
        have := re_inner_le_opNorm_of_unit (cfc φ G2 + cfc φ H2) hx
        rwa [add_apply, inner_add_right, map_add] at this
      linarith
    have hφ_T : φ ‖⟪x, T x⟫_ℂ‖ ≤ φ T.numericalRadius :=
      φ.le_of_le (norm_nonneg _) (norm_inner_le_numericalRadius_of_unit T hx)
    calc φ (‖⟪x, T x⟫_ℂ‖ * Real.sqrt (a * b))
        ≤ φ ‖⟪x, T x⟫_ℂ‖ * φ (Real.sqrt (a * b)) := hsub
      _ ≤ φ T.numericalRadius * ((1 / 2) * ‖cfc φ G2 + cfc φ H2‖) :=
          mul_le_mul hφ_T hφ_sqrt (φ.nonneg (Real.sqrt_nonneg _))
            (φ.nonneg T.numericalRadius_nonneg)
      _ = (1 / 2) * φ T.numericalRadius * ‖cfc φ G2 + cfc φ H2‖ := by ring
  have hw1_prod :
      w1 * ((1 / 4) * ‖cfc φ G4 + cfc φ H4‖ + (1 / 2) * φ ((H2 ∘L G2).numericalRadius)) =
      (f t / (4 * (1 + f t))) * ‖cfc φ G4 + cfc φ H4‖ +
        (f t / (2 * (1 + f t))) * φ ((H2 ∘L G2).numericalRadius) := by
    dsimp only [w1]; field_simp
  have hw2_prod :
      w2 * ((1 / 2) * φ T.numericalRadius * ‖cfc φ G2 + cfc φ H2‖) =
      (1 / (2 * (1 + f t))) * φ T.numericalRadius * ‖cfc φ G2 + cfc φ H2‖ := by
    dsimp only [w2]; field_simp
  calc φ (‖⟪x, T x⟫_ℂ‖ ^ 2)
      ≤ w1 * φ (a * b) + w2 * φ (‖⟪x, T x⟫_ℂ‖ * Real.sqrt (a * b)) := hstep1
    _ ≤ w1 * ((1 / 4) * ‖cfc φ G4 + cfc φ H4‖ + (1 / 2) * φ ((H2 ∘L G2).numericalRadius)) +
          w2 * ((1 / 2) * φ T.numericalRadius * ‖cfc φ G2 + cfc φ H2‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hterm1 hw1) (mul_le_mul_of_nonneg_left hterm2 hw2)
    _ = _ := by rw [hw1_prod, hw2_prod]

/-- **Corollary 2.15**: specialization of Theorem 2.14 to the identity Orlicz function
`φ(t) = t`. -/
theorem numericalRadius_sq_le_general_mixed (T : E →L[ℂ] E) {g h : ℝ → ℝ}
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hh_nn : ∀ s ≥ 0, 0 ≤ h s)
    (hg : ContinuousOn g (Ici 0)) (hh : ContinuousOn h (Ici 0))
    (hgh : ∀ s ≥ 0, g s * h s = s)
    {f : ℝ → ℝ} (hf : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ f s) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    T.numericalRadius ^ 2 ≤
      (f t / (4 * (1 + f t))) *
        ‖cfc (fun s ↦ g s ^ 4) T.modulus + cfc (fun s ↦ h s ^ 4) (T†).modulus‖ +
      (f t / (2 * (1 + f t))) *
        ((cfc (fun s ↦ h s ^ 2) (T†).modulus) ∘L
          (cfc (fun s ↦ g s ^ 2) T.modulus)).numericalRadius +
      (1 / (2 * (1 + f t))) * T.numericalRadius *
        ‖cfc (fun s ↦ g s ^ 2) T.modulus + cfc (fun s ↦ h s ^ 2) (T†).modulus‖ := by
  have hmain := orlicz_numericalRadius_sq_le_general_mixed T hg_nn hh_nn hg hh hgh hf ht
    OrliczFunction.id OrliczFunction.isSubmultiplicative_id
  have hG4 : cfc OrliczFunction.id (cfc (fun s ↦ g s ^ 4) T.modulus) =
      cfc (fun s ↦ g s ^ 4) T.modulus :=
    cfc_id_eq_self (cfc_nonneg_of_nonneg_fun (fun _ _ ↦ by positivity) T.modulus_nonneg)
  have hH4 : cfc OrliczFunction.id (cfc (fun s ↦ h s ^ 4) (T†).modulus) =
      cfc (fun s ↦ h s ^ 4) (T†).modulus :=
    cfc_id_eq_self (cfc_nonneg_of_nonneg_fun (fun _ _ ↦ by positivity) (T†).modulus_nonneg)
  have hG2 : cfc OrliczFunction.id (cfc (fun s ↦ g s ^ 2) T.modulus) =
      cfc (fun s ↦ g s ^ 2) T.modulus :=
    cfc_id_eq_self (cfc_nonneg_of_nonneg_fun (fun _ _ ↦ sq_nonneg _) T.modulus_nonneg)
  have hH2 : cfc OrliczFunction.id (cfc (fun s ↦ h s ^ 2) (T†).modulus) =
      cfc (fun s ↦ h s ^ 2) (T†).modulus :=
    cfc_id_eq_self (cfc_nonneg_of_nonneg_fun (fun _ _ ↦ sq_nonneg _) (T†).modulus_nonneg)
  simpa only [OrliczFunction.id_apply, hG4, hH4, hG2, hH2] using hmain

/-- **Corollary 2.16**: specializing Corollary 2.15 to `g = h = Real.sqrt` and `f ≡ 1 / 2` yields
`T.numericalRadius ^ 2 ≤ (1 / 12) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ +
(1 / 6) * ((T†).modulus ∘L T.modulus).numericalRadius +
(1 / 3) * T.numericalRadius * ‖T.modulus + (T†).modulus‖`, refining the classical bound of
Kittaneh et al. -/
theorem numericalRadius_sq_le_third_modulus (T : E →L[ℂ] E) :
    T.numericalRadius ^ 2 ≤
      (1 / 12) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ +
      (1 / 6) * ((T†).modulus ∘L T.modulus).numericalRadius +
      (1 / 3) * T.numericalRadius * ‖T.modulus + (T†).modulus‖ ∧
    (1 / 12) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ +
      (1 / 6) * ((T†).modulus ∘L T.modulus).numericalRadius +
      (1 / 3) * T.numericalRadius * ‖T.modulus + (T†).modulus‖ ≤
      (1 / 6) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ +
      (1 / 3) * T.numericalRadius * ‖T.modulus + (T†).modulus‖ := by
  have h1 : T.numericalRadius ^ 2 ≤
      (1 / 12) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ +
      (1 / 6) * ((T†).modulus ∘L T.modulus).numericalRadius +
      (1 / 3) * T.numericalRadius * ‖T.modulus + (T†).modulus‖ := by
    have hbase := numericalRadius_sq_le_general_mixed T
      (fun _ _ ↦ Real.sqrt_nonneg _) (fun _ _ ↦ Real.sqrt_nonneg _)
      Real.continuous_sqrt.continuousOn Real.continuous_sqrt.continuousOn
      (fun s hs ↦ Real.mul_self_sqrt hs)
      (f := fun _ ↦ (1 / 2 : ℝ)) (fun _ _ ↦ by norm_num) (t := (1 / 2 : ℝ)) (by norm_num)
    rw [cfc_sqrt_pow_four_eq_sq T.modulus_nonneg,
      cfc_sqrt_pow_four_eq_sq (T†).modulus_nonneg,
      cfc_sqrt_sq_eq_self T.modulus_nonneg,
      cfc_sqrt_sq_eq_self (T†).modulus_nonneg] at hbase
    norm_num at hbase
    exact hbase
  refine ⟨h1, ?_⟩
  have hdrag : ((T†).modulus ∘L T.modulus).numericalRadius ≤
      (1 / 2) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ := by
    rw [← numericalRadius_modulus_comp_adjoint_modulus_comm]
    exact numericalRadius_modulus_comp_adjoint_modulus_le T
  linarith

end Theorem2_14

/-! ### Theorem 2.17: Orlicz Generalization of Bhunia–Paul Convex-Combination Bounds -/

section Theorem2_17

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Theorem 2.17 (first inequality)**: for any Orlicz function `φ` and `α ∈ [0, 1]`,
`φ (T.numericalRadius ^ 2) ≤ (α / 2) * φ ((T ^ 2).numericalRadius) +
‖(α / 4) • cfc φ (T.modulus ^ 2) + (1 - 3 * α / 4) • cfc φ ((T†).modulus ^ 2)‖`. -/
theorem orlicz_numericalRadius_sq_le_convex_combination_first (T : E →L[ℂ] E)
    (φ : OrliczFunction) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    φ (T.numericalRadius ^ 2) ≤
      (α / 2) * φ ((T ^ 2).numericalRadius) +
      ‖(α / 4) • cfc φ (T.modulus ^ 2) + (1 - 3 * α / 4) • cfc φ ((T†).modulus ^ 2)‖ := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have h3α : 0 ≤ 1 - 3 * α / 4 := by linarith [hα.2]
  set M1 : E →L[ℂ] E := T.modulus ^ 2
  set M2 : E →L[ℂ] E := (T†).modulus ^ 2
  have hM1_nn : 0 ≤ M1 := modulus_sq_nonneg T
  have hM2_nn : 0 ≤ M2 := modulus_sq_nonneg (T†)
  set B : E →L[ℂ] E := (α / 4) • cfc φ M1 + (1 - 3 * α / 4) • cfc φ M2
  have hC_nn : 0 ≤ (α / 2) * φ ((T ^ 2).numericalRadius) + ‖B‖ :=
    add_nonneg
      (mul_nonneg (div_nonneg hα.1 (by norm_num)) (φ.nonneg (T ^ 2).numericalRadius_nonneg))
      (norm_nonneg _)
  refine phi_numericalRadius_pow_le_of_forall φ T (by norm_num) hC_nn fun x hx ↦ ?_
  have hbuz : ‖⟪x, T x⟫_ℂ‖ ^ 2 ≤ (‖⟪x, (T ^ 2) x⟫_ℂ‖ + ‖T x‖ * ‖(T†) x‖) / 2 := by
    have h1 : ‖⟪x, T x⟫_ℂ‖ ^ 2 = ‖⟪T x, x⟫_ℂ * ⟪x, (T†) x⟫_ℂ‖ := by
      rw [norm_mul, norm_inner_symm, ContinuousLinearMap.adjoint_inner_right, sq]
    have h2 : ‖⟪T x, (T†) x⟫_ℂ‖ = ‖⟪x, (T ^ 2) x⟫_ℂ‖ := by
      rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right, norm_inner_symm (𝕜 := ℂ) (T (T x)) x]
    rw [h1]
    refine (buzano_unit_vector (T x) ((T†) x) x hx).trans ?_
    rw [h2, add_comm]
  have hTa_sq : ‖⟪x, T x⟫_ℂ‖ ^ 2 ≤ RCLike.re ⟪x, M2 x⟫_ℂ := by
    rw [re_inner_adjoint_modulus_sq_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left T x x]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [hx] using norm_inner_le_norm ((T†) x) x) 2
  have hsplit : φ (‖⟪x, T x⟫_ℂ‖ ^ 2) =
      α * φ (‖⟪x, T x⟫_ℂ‖ ^ 2) + (1 - α) * φ (‖⟪x, T x⟫_ℂ‖ ^ 2) := by
    calc φ (‖⟪x, T x⟫_ℂ‖ ^ 2)
        = (α + (1 - α)) * φ (‖⟪x, T x⟫_ℂ‖ ^ 2) := by ring
      _ = α * φ (‖⟪x, T x⟫_ℂ‖ ^ 2) + (1 - α) * φ (‖⟪x, T x⟫_ℂ‖ ^ 2) := by ring
  have ham_quad : ‖T x‖ * ‖(T†) x‖ ≤ (RCLike.re ⟪x, M1 x⟫_ℂ + RCLike.re ⟪x, M2 x⟫_ℂ) / 2 := by
    rw [re_inner_modulus_sq_eq_norm_sq, re_inner_adjoint_modulus_sq_eq_norm_sq]
    nlinarith [sq_nonneg (‖T x‖ - ‖(T†) x‖)]
  have hterm_α : φ (‖⟪x, T x⟫_ℂ‖ ^ 2) ≤
      (1 / 2) * φ ((T ^ 2).numericalRadius) +
      (1 / 4) * (RCLike.re ⟪x, cfc φ M1 x⟫_ℂ + RCLike.re ⟪x, cfc φ M2 x⟫_ℂ) := by
    have h1 := φ.le_of_le (sq_nonneg _) hbuz
    have h2 := φ.map_midpoint_le
      (norm_nonneg ⟪x, (T ^ 2) x⟫_ℂ) (mul_nonneg (norm_nonneg (T x)) (norm_nonneg ((T†) x)))
    have h3 := φ.le_of_le
      (mul_nonneg (norm_nonneg (T x)) (norm_nonneg ((T†) x))) ham_quad
    have h4 := φ.map_midpoint_le
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hM1_nn).re_inner_nonneg_right x)
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hM2_nn).re_inner_nonneg_right x)
    have hjM1 := operator_jensen_nonneg hM1_nn φ.convexOn φ.continuousOn hx
    have hjM2 := operator_jensen_nonneg hM2_nn φ.convexOn φ.continuousOn hx
    have hwT2 := φ.le_of_le (norm_nonneg _) (norm_inner_le_numericalRadius_of_unit (T ^ 2) hx)
    linarith
  have hterm_1α : φ (‖⟪x, T x⟫_ℂ‖ ^ 2) ≤ RCLike.re ⟪x, cfc φ M2 x⟫_ℂ :=
    (φ.le_of_le (sq_nonneg _) hTa_sq).trans
      (operator_jensen_nonneg hM2_nn φ.convexOn φ.continuousOn hx)
  have hB_quad :
      (α / 4) * RCLike.re ⟪x, cfc φ M1 x⟫_ℂ + (1 - 3 * α / 4) * RCLike.re ⟪x, cfc φ M2 x⟫_ℂ =
      RCLike.re ⟪x, B x⟫_ℂ := by
    dsimp only [B]
    rw [add_apply, inner_add_right, map_add,
      re_inner_real_smul_right, re_inner_real_smul_right]
  have hB_le : RCLike.re ⟪x, B x⟫_ℂ ≤ ‖B‖ := re_inner_le_opNorm_of_unit B hx
  rw [hsplit]
  calc α * φ (‖⟪x, T x⟫_ℂ‖ ^ 2) + (1 - α) * φ (‖⟪x, T x⟫_ℂ‖ ^ 2)
      ≤ α * ((1 / 2) * φ ((T ^ 2).numericalRadius) +
          (1 / 4) * (RCLike.re ⟪x, cfc φ M1 x⟫_ℂ + RCLike.re ⟪x, cfc φ M2 x⟫_ℂ)) +
          (1 - α) * RCLike.re ⟪x, cfc φ M2 x⟫_ℂ :=
        add_le_add (mul_le_mul_of_nonneg_left hterm_α hα.1)
          (mul_le_mul_of_nonneg_left hterm_1α h1α)
    _ = (α / 2) * φ ((T ^ 2).numericalRadius) +
          ((α / 4) * RCLike.re ⟪x, cfc φ M1 x⟫_ℂ +
            (1 - 3 * α / 4) * RCLike.re ⟪x, cfc φ M2 x⟫_ℂ) := by ring
    _ ≤ (α / 2) * φ ((T ^ 2).numericalRadius) + ‖B‖ := by linarith [hB_quad, hB_le]

/-- **Theorem 2.17 (second inequality)**: adjoint counterpart obtained by replacing `T` with `T†`
in `orlicz_numericalRadius_sq_le_convex_combination_first`. -/
theorem orlicz_numericalRadius_sq_le_convex_combination_second (T : E →L[ℂ] E)
    (φ : OrliczFunction) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    φ (T.numericalRadius ^ 2) ≤
      (α / 2) * φ ((T ^ 2).numericalRadius) +
      ‖(α / 4) • cfc φ ((T†).modulus ^ 2) + (1 - 3 * α / 4) • cfc φ (T.modulus ^ 2)‖ := by
  have h := orlicz_numericalRadius_sq_le_convex_combination_first (T†) φ hα
  have hadj_sq : ((T†) ^ 2).numericalRadius = (T ^ 2).numericalRadius := by
    have hpow : (T†) ^ 2 = (T ^ 2)† := by
      rw [sq, sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ← ContinuousLinearMap.adjoint_comp]
    rw [hpow, ContinuousLinearMap.numericalRadius_adjoint]
  simpa only [ContinuousLinearMap.numericalRadius_adjoint, ContinuousLinearMap.adjoint_adjoint,
    hadj_sq] using h

end Theorem2_17

/-! ### Theorem 2.18 and Corollary 2.19 -/

section Theorem2_18

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Theorem 2.18 (first inequality)**: for non-negative continuous functions `g, h` on `[0, ∞)`
with `g s * h s = s`, any Orlicz function `φ`, and `α ∈ [0, 1]`,
`φ (T.numericalRadius ^ 2) ≤ ‖(α / 2) • (cfc φ (cfc (fun s ↦ g s ^ 4) T.modulus) +
cfc φ (cfc (fun s ↦ h s ^ 4) (T†).modulus)) + (1 - α) • cfc φ (T.modulus ^ 2)‖`. -/
theorem orlicz_numericalRadius_sq_le_mixed_convex_first (T : E →L[ℂ] E) {g h : ℝ → ℝ}
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hh_nn : ∀ s ≥ 0, 0 ≤ h s)
    (hg : ContinuousOn g (Ici 0)) (hh : ContinuousOn h (Ici 0))
    (hgh : ∀ s ≥ 0, g s * h s = s)
    (φ : OrliczFunction) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    φ (T.numericalRadius ^ 2) ≤
      ‖(α / 2) • (cfc φ (cfc (fun s ↦ g s ^ 4) T.modulus) +
        cfc φ (cfc (fun s ↦ h s ^ 4) (T†).modulus)) +
        (1 - α) • cfc φ (T.modulus ^ 2)‖ := by
  have _ := hg_nn 0 le_rfl
  have _ := hh_nn 0 le_rfl
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  set G4 : E →L[ℂ] E := cfc (fun s ↦ g s ^ 4) T.modulus
  set H4 : E →L[ℂ] E := cfc (fun s ↦ h s ^ 4) (T†).modulus
  set M1 : E →L[ℂ] E := T.modulus ^ 2
  have hG4_nn : 0 ≤ G4 := cfc_nonneg_of_nonneg_fun (fun _ _ ↦ by positivity) T.modulus_nonneg
  have hH4_nn : 0 ≤ H4 := cfc_nonneg_of_nonneg_fun (fun _ _ ↦ by positivity) (T†).modulus_nonneg
  have hM1_nn : 0 ≤ M1 := modulus_sq_nonneg T
  have hspec_T : spectrum ℝ T.modulus ⊆ Ici 0 := fun _ hr ↦
    spectrum_nonneg_of_nonneg T.modulus_nonneg hr
  have hspec_Ta : spectrum ℝ (T†).modulus ⊆ Ici 0 := fun _ hr ↦
    spectrum_nonneg_of_nonneg (T†).modulus_nonneg hr
  set B : E →L[ℂ] E := (α / 2) • (cfc φ G4 + cfc φ H4) + (1 - α) • cfc φ M1
  refine phi_numericalRadius_pow_le_of_forall φ T (by norm_num) (norm_nonneg _) fun x hx ↦ ?_
  have hkato_raw := kato_mixed_schwarz T hg hh hgh x x
  have hkato_four : ‖⟪x, T x⟫_ℂ‖ ^ 2 ≤ (RCLike.re ⟪x, G4 x⟫_ℂ + RCLike.re ⟪x, H4 x⟫_ℂ) / 2 := by
    have hsq : ‖⟪x, T x⟫_ℂ‖ ^ 2 ≤
        RCLike.re ⟪x, cfc (fun s ↦ g s ^ 2) T.modulus x⟫_ℂ *
        RCLike.re ⟪x, cfc (fun s ↦ h s ^ 2) (T†).modulus x⟫_ℂ := by
      rw [norm_inner_symm]
      calc ‖⟪T x, x⟫_ℂ‖ ^ 2
          ≤ (‖cfc g T.modulus x‖ * ‖cfc h (T†).modulus x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hkato_raw 2
        _ = ‖cfc g T.modulus x‖ ^ 2 * ‖cfc h (T†).modulus x‖ ^ 2 := by ring
        _ = _ := by
            rw [norm_cfc_apply_sq_eq_re_inner (hg.mono hspec_T) x,
              norm_cfc_apply_sq_eq_re_inner (hh.mono hspec_Ta) x]
    have ham :
        RCLike.re ⟪x, cfc (fun s ↦ g s ^ 2) T.modulus x⟫_ℂ *
        RCLike.re ⟪x, cfc (fun s ↦ h s ^ 2) (T†).modulus x⟫_ℂ ≤
        (RCLike.re ⟪x, cfc (fun s ↦ g s ^ 2) T.modulus x⟫_ℂ ^ 2 +
          RCLike.re ⟪x, cfc (fun s ↦ h s ^ 2) (T†).modulus x⟫_ℂ ^ 2) / 2 := by
      nlinarith [sq_nonneg (RCLike.re ⟪x, cfc (fun s ↦ g s ^ 2) T.modulus x⟫_ℂ -
        RCLike.re ⟪x, cfc (fun s ↦ h s ^ 2) (T†).modulus x⟫_ℂ)]
    have hg4 : RCLike.re ⟪x, cfc (fun s ↦ g s ^ 2) T.modulus x⟫_ℂ ^ 2 ≤
        RCLike.re ⟪x, G4 x⟫_ℂ := by
      have hsq2 : ‖cfc (fun s ↦ g s ^ 2) T.modulus x‖ ^ 2 = RCLike.re ⟪x, G4 x⟫_ℂ := by
        have hsq' := norm_cfc_apply_sq_eq_re_inner ((hg.pow 2).mono hspec_T) x
        have hfun : cfc (fun t ↦ (g ^ 2) t ^ 2) T.modulus = G4 :=
          cfc_congr fun t _ ↦ by simp only [Pi.pow_apply]; ring
        rwa [hfun] at hsq'
      have hre_nn : 0 ≤ RCLike.re ⟪x, cfc (fun s ↦ g s ^ 2) T.modulus x⟫_ℂ :=
        (ContinuousLinearMap.nonneg_iff_isPositive.mp
          (cfc_nonneg_of_nonneg_fun (fun _ _ ↦ sq_nonneg _)
            T.modulus_nonneg)).re_inner_nonneg_right x
      have hnorm_le : ‖⟪x, cfc (fun s ↦ g s ^ 2) T.modulus x⟫_ℂ‖ ≤
          ‖cfc (fun s ↦ g s ^ 2) T.modulus x‖ := by
        simpa [hx] using norm_inner_le_norm (𝕜 := ℂ) x (cfc (fun s ↦ g s ^ 2) T.modulus x)
      calc RCLike.re ⟪x, cfc (fun s ↦ g s ^ 2) T.modulus x⟫_ℂ ^ 2
          ≤ ‖⟪x, cfc (fun s ↦ g s ^ 2) T.modulus x⟫_ℂ‖ ^ 2 :=
            pow_le_pow_left₀ hre_nn (RCLike.re_le_norm _) 2
        _ ≤ ‖cfc (fun s ↦ g s ^ 2) T.modulus x‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ = RCLike.re ⟪x, G4 x⟫_ℂ := hsq2
    have hh4 : RCLike.re ⟪x, cfc (fun s ↦ h s ^ 2) (T†).modulus x⟫_ℂ ^ 2 ≤
        RCLike.re ⟪x, H4 x⟫_ℂ := by
      have hsq2 : ‖cfc (fun s ↦ h s ^ 2) (T†).modulus x‖ ^ 2 = RCLike.re ⟪x, H4 x⟫_ℂ := by
        have hsq' := norm_cfc_apply_sq_eq_re_inner ((hh.pow 2).mono hspec_Ta) x
        have hfun : cfc (fun t ↦ (h ^ 2) t ^ 2) (T†).modulus = H4 :=
          cfc_congr fun t _ ↦ by simp only [Pi.pow_apply]; ring
        rwa [hfun] at hsq'
      have hre_nn : 0 ≤ RCLike.re ⟪x, cfc (fun s ↦ h s ^ 2) (T†).modulus x⟫_ℂ :=
        (ContinuousLinearMap.nonneg_iff_isPositive.mp
          (cfc_nonneg_of_nonneg_fun (fun _ _ ↦ sq_nonneg _)
            (T†).modulus_nonneg)).re_inner_nonneg_right x
      have hnorm_le : ‖⟪x, cfc (fun s ↦ h s ^ 2) (T†).modulus x⟫_ℂ‖ ≤
          ‖cfc (fun s ↦ h s ^ 2) (T†).modulus x‖ := by
        simpa [hx] using norm_inner_le_norm (𝕜 := ℂ) x (cfc (fun s ↦ h s ^ 2) (T†).modulus x)
      calc RCLike.re ⟪x, cfc (fun s ↦ h s ^ 2) (T†).modulus x⟫_ℂ ^ 2
          ≤ ‖⟪x, cfc (fun s ↦ h s ^ 2) (T†).modulus x⟫_ℂ‖ ^ 2 :=
            pow_le_pow_left₀ hre_nn (RCLike.re_le_norm _) 2
        _ ≤ ‖cfc (fun s ↦ h s ^ 2) (T†).modulus x‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ = RCLike.re ⟪x, H4 x⟫_ℂ := hsq2
    linarith
  have hT_sq : ‖⟪x, T x⟫_ℂ‖ ^ 2 ≤ RCLike.re ⟪x, M1 x⟫_ℂ := by
    rw [re_inner_modulus_sq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [hx] using norm_inner_le_norm x (T x)) 2
  have hsplit : φ (‖⟪x, T x⟫_ℂ‖ ^ 2) =
      α * φ (‖⟪x, T x⟫_ℂ‖ ^ 2) + (1 - α) * φ (‖⟪x, T x⟫_ℂ‖ ^ 2) := by
    calc φ (‖⟪x, T x⟫_ℂ‖ ^ 2)
        = (α + (1 - α)) * φ (‖⟪x, T x⟫_ℂ‖ ^ 2) := by ring
      _ = α * φ (‖⟪x, T x⟫_ℂ‖ ^ 2) + (1 - α) * φ (‖⟪x, T x⟫_ℂ‖ ^ 2) := by ring
  have hterm_α : φ (‖⟪x, T x⟫_ℂ‖ ^ 2) ≤
      (1 / 2) * (RCLike.re ⟪x, cfc φ G4 x⟫_ℂ + RCLike.re ⟪x, cfc φ H4 x⟫_ℂ) := by
    have h1 := φ.le_of_le (sq_nonneg _) hkato_four
    have h2 := φ.map_midpoint_le
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hG4_nn).re_inner_nonneg_right x)
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hH4_nn).re_inner_nonneg_right x)
    have hjG4 := operator_jensen_nonneg hG4_nn φ.convexOn φ.continuousOn hx
    have hjH4 := operator_jensen_nonneg hH4_nn φ.convexOn φ.continuousOn hx
    linarith
  have hterm_1α : φ (‖⟪x, T x⟫_ℂ‖ ^ 2) ≤ RCLike.re ⟪x, cfc φ M1 x⟫_ℂ :=
    (φ.le_of_le (sq_nonneg _) hT_sq).trans
      (operator_jensen_nonneg hM1_nn φ.convexOn φ.continuousOn hx)
  have hB_quad :
      (α / 2) * (RCLike.re ⟪x, cfc φ G4 x⟫_ℂ + RCLike.re ⟪x, cfc φ H4 x⟫_ℂ) +
        (1 - α) * RCLike.re ⟪x, cfc φ M1 x⟫_ℂ =
      RCLike.re ⟪x, B x⟫_ℂ := by
    dsimp only [B]
    rw [add_apply, inner_add_right, map_add,
      re_inner_real_smul_right, re_inner_real_smul_right,
      add_apply, inner_add_right, map_add]
  rw [hsplit]
  calc α * φ (‖⟪x, T x⟫_ℂ‖ ^ 2) + (1 - α) * φ (‖⟪x, T x⟫_ℂ‖ ^ 2)
      ≤ α * ((1 / 2) * (RCLike.re ⟪x, cfc φ G4 x⟫_ℂ + RCLike.re ⟪x, cfc φ H4 x⟫_ℂ)) +
          (1 - α) * RCLike.re ⟪x, cfc φ M1 x⟫_ℂ :=
        add_le_add (mul_le_mul_of_nonneg_left hterm_α hα.1)
          (mul_le_mul_of_nonneg_left hterm_1α h1α)
    _ = RCLike.re ⟪x, B x⟫_ℂ := by linarith [hB_quad]
    _ ≤ ‖B‖ := re_inner_le_opNorm_of_unit B hx

/-- **Theorem 2.18 (second inequality)**: adjoint counterpart obtained by replacing `T` with `T†`
in `orlicz_numericalRadius_sq_le_mixed_convex_first`. -/
theorem orlicz_numericalRadius_sq_le_mixed_convex_second (T : E →L[ℂ] E) {g h : ℝ → ℝ}
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hh_nn : ∀ s ≥ 0, 0 ≤ h s)
    (hg : ContinuousOn g (Ici 0)) (hh : ContinuousOn h (Ici 0))
    (hgh : ∀ s ≥ 0, g s * h s = s)
    (φ : OrliczFunction) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    φ (T.numericalRadius ^ 2) ≤
      ‖(α / 2) • (cfc φ (cfc (fun s ↦ g s ^ 4) (T†).modulus) +
        cfc φ (cfc (fun s ↦ h s ^ 4) T.modulus)) +
        (1 - α) • cfc φ ((T†).modulus ^ 2)‖ := by
  have h := orlicz_numericalRadius_sq_le_mixed_convex_first (T†) hg_nn hh_nn hg hh hgh φ hα
  simpa only [ContinuousLinearMap.numericalRadius_adjoint, ContinuousLinearMap.adjoint_adjoint]
    using h

/-- **Corollary 2.19**: specializing Theorem 2.18 to `g = h = Real.sqrt` and `α = 1` gives
`φ (T.numericalRadius ^ 2) ≤ (1 / 2) * ‖cfc φ (T.modulus ^ 2) + cfc φ ((T†).modulus ^ 2)‖`. -/
theorem orlicz_numericalRadius_sq_le_half_opNorm_sq_add (T : E →L[ℂ] E) (φ : OrliczFunction) :
    φ (T.numericalRadius ^ 2) ≤
      (1 / 2) * ‖cfc φ (T.modulus ^ 2) + cfc φ ((T†).modulus ^ 2)‖ := by
  have h := orlicz_numericalRadius_sq_le_mixed_convex_first T
    (fun _ _ ↦ Real.sqrt_nonneg _) (fun _ _ ↦ Real.sqrt_nonneg _)
    Real.continuous_sqrt.continuousOn Real.continuous_sqrt.continuousOn
    (fun s hs ↦ Real.mul_self_sqrt hs) φ (α := 1) (by norm_num)
  rw [cfc_sqrt_pow_four_eq_sq T.modulus_nonneg, cfc_sqrt_pow_four_eq_sq (T†).modulus_nonneg] at h
  simp only [sub_self, zero_smul, add_zero, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
  simpa only [one_div] using h

end Theorem2_18

/-! ### Theorem 2.20 and Corollary 2.21 -/

section Theorem2_20

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Theorem 2.20**: for `T : E →L[ℂ] E` and any Orlicz function `φ`,
`φ (T.numericalRadius ^ 2) ≤
(1 / 2) * φ ((1 / 2) * ((T.modulus + Complex.I • (T†).modulus).numericalRadius ^ 2)) +
(1 / 4) * φ ((T.modulus ∘L (T†).modulus).numericalRadius) +
(1 / 8) * ‖cfc φ (T.modulus ^ 2) + cfc φ ((T†).modulus ^ 2)‖`. -/
theorem orlicz_numericalRadius_sq_le_modulus_add_I_mul (T : E →L[ℂ] E) (φ : OrliczFunction) :
    φ (T.numericalRadius ^ 2) ≤
      (1 / 2) * φ ((1 / 2) * ((T.modulus + Complex.I • (T†).modulus).numericalRadius ^ 2)) +
      (1 / 4) * φ ((T.modulus ∘L (T†).modulus).numericalRadius) +
      (1 / 8) * ‖cfc φ (T.modulus ^ 2) + cfc φ ((T†).modulus ^ 2)‖ := by
  set M1 : E →L[ℂ] E := T.modulus ^ 2
  set M2 : E →L[ℂ] E := (T†).modulus ^ 2
  have hM1_nn : 0 ≤ M1 := modulus_sq_nonneg T
  have hM2_nn : 0 ≤ M2 := modulus_sq_nonneg (T†)
  set K : E →L[ℂ] E := T.modulus + Complex.I • (T†).modulus
  have hC_nn : 0 ≤
      (1 / 2) * φ ((1 / 2) * (K.numericalRadius ^ 2)) +
      (1 / 4) * φ ((T.modulus ∘L (T†).modulus).numericalRadius) +
      (1 / 8) * ‖cfc φ M1 + cfc φ M2‖ :=
    add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) (φ.nonneg (by positivity)))
        (mul_nonneg (by norm_num) (φ.nonneg (T.modulus ∘L (T†).modulus).numericalRadius_nonneg)))
      (mul_nonneg (by norm_num) (norm_nonneg _))
  refine phi_numericalRadius_pow_le_of_forall φ T (by norm_num) hC_nn fun x hx ↦ ?_
  set a : ℝ := RCLike.re ⟪x, T.modulus x⟫_ℂ
  set b : ℝ := RCLike.re ⟪x, (T†).modulus x⟫_ℂ
  have ha_nn : 0 ≤ a := re_inner_modulus_nonneg T x
  have hb_nn : 0 ≤ b := re_inner_adjoint_modulus_nonneg T x
  have hkato_ab : ‖⟪x, T x⟫_ℂ‖ ^ 2 ≤ a * b := norm_inner_sq_le_re_inner_modulus_mul T x
  have ha_inner : ⟪x, T.modulus x⟫_ℂ = (a : ℂ) :=
    inner_selfAdjoint_eq_ofReal T.isSelfAdjoint_modulus x
  have hb_inner : ⟪x, (T†).modulus x⟫_ℂ = (b : ℂ) :=
    inner_selfAdjoint_eq_ofReal (T†).isSelfAdjoint_modulus x
  have hK_sq : ‖⟪x, K x⟫_ℂ‖ ^ 2 = a ^ 2 + b ^ 2 := by
    have hKx : ⟪x, K x⟫_ℂ = (a : ℂ) + Complex.I * (b : ℂ) := by
      dsimp only [K]
      rw [add_apply, smul_apply, inner_add_right, inner_smul_right, ha_inner, hb_inner]
    rw [hKx, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  have hab_buz : a * b ≤
      (‖T.modulus x‖ * ‖(T†).modulus x‖ + (T.modulus ∘L (T†).modulus).numericalRadius) / 2 := by
    have hab_norm : a * b = ‖⟪T.modulus x, x⟫_ℂ * ⟪x, (T†).modulus x⟫_ℂ‖ := by
      rw [← inner_conj_symm, ha_inner, hb_inner, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha_nn hb_nn)]
    have hinner_comp : ‖⟪T.modulus x, (T†).modulus x⟫_ℂ‖ ≤
        (T.modulus ∘L (T†).modulus).numericalRadius := by
      have hnorm : ‖⟪T.modulus x, (T†).modulus x⟫_ℂ‖ =
          ‖⟪x, ((T†).modulus ∘L T.modulus) x⟫_ℂ‖ := by
        rw [ContinuousLinearMap.comp_apply,
          ((T†).isSelfAdjoint_modulus.isSymmetric.apply_clm (T.modulus x) x).symm,
          norm_inner_symm]
      rw [hnorm, numericalRadius_modulus_comp_adjoint_modulus_comm]
      exact norm_inner_le_numericalRadius_of_unit ((T†).modulus ∘L T.modulus) hx
    rw [hab_norm]
    exact (buzano_unit_vector (T.modulus x) ((T†).modulus x) x hx).trans
      (div_le_div_of_nonneg_right (add_le_add_right hinner_comp _) (by norm_num))
  have hsq_le : ‖⟪x, T x⟫_ℂ‖ ^ 2 ≤
      (1 / 2) * ((1 / 2) * ‖⟪x, K x⟫_ℂ‖ ^ 2) +
      (1 / 4) * (‖T.modulus x‖ * ‖(T†).modulus x‖) +
      (1 / 4) * (T.modulus ∘L (T†).modulus).numericalRadius := by
    have ham_ab : a * b ≤ ((a + b) / 2) ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have hsplit_ab : ((a + b) / 2) ^ 2 = (a ^ 2 + b ^ 2) / 4 + (a * b) / 2 := by ring
    linarith [hkato_ab, ham_ab, hK_sq, hab_buz]
  have hconv3 :
      φ ((1 / 2) * ((1 / 2) * ‖⟪x, K x⟫_ℂ‖ ^ 2) +
          (1 / 4) * (‖T.modulus x‖ * ‖(T†).modulus x‖) +
          (1 / 4) * (T.modulus ∘L (T†).modulus).numericalRadius) ≤
      (1 / 2) * φ ((1 / 2) * ‖⟪x, K x⟫_ℂ‖ ^ 2) +
      (1 / 4) * φ (‖T.modulus x‖ * ‖(T†).modulus x‖) +
      (1 / 4) * φ ((T.modulus ∘L (T†).modulus).numericalRadius) := by
    set u1 : ℝ := (1 / 2) * ‖⟪x, K x⟫_ℂ‖ ^ 2
    set u2 : ℝ := ‖T.modulus x‖ * ‖(T†).modulus x‖
    set u3 : ℝ := (T.modulus ∘L (T†).modulus).numericalRadius
    have hu1 : 0 ≤ u1 := by positivity
    have hu2 : 0 ≤ u2 := by positivity
    have hu3 : 0 ≤ u3 := (T.modulus ∘L (T†).modulus).numericalRadius_nonneg
    have h1 := φ.map_convex_le hu1 (by positivity : 0 ≤ (1 / 2 : ℝ) * u2 + (1 / 2 : ℝ) * u3)
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have h2 := φ.map_convex_le hu2 hu3 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)
    have hrew1 : (1 / 2 : ℝ) * u1 + (1 / 2 : ℝ) * ((1 / 2 : ℝ) * u2 + (1 / 2 : ℝ) * u3) =
        (1 / 2 : ℝ) * u1 + (1 / 4 : ℝ) * u2 + (1 / 4 : ℝ) * u3 := by ring
    rw [hrew1] at h1
    linarith
  have hterm_K : φ ((1 / 2) * ‖⟪x, K x⟫_ℂ‖ ^ 2) ≤ φ ((1 / 2) * (K.numericalRadius ^ 2)) := by
    refine φ.le_of_le (by positivity) ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_numericalRadius_of_unit K hx) 2)
      (by norm_num)
  have hterm_M : φ (‖T.modulus x‖ * ‖(T†).modulus x‖) ≤
      (1 / 2) * ‖cfc φ M1 + cfc φ M2‖ := by
    have ham_M : ‖T.modulus x‖ * ‖(T†).modulus x‖ ≤
        (RCLike.re ⟪x, M1 x⟫_ℂ + RCLike.re ⟪x, M2 x⟫_ℂ) / 2 := by
      have hsq_sum : RCLike.re ⟪x, M1 x⟫_ℂ + RCLike.re ⟪x, M2 x⟫_ℂ =
          ‖T.modulus x‖ ^ 2 + ‖(T†).modulus x‖ ^ 2 := by
        rw [re_inner_modulus_sq_eq_norm_sq, re_inner_adjoint_modulus_sq_eq_norm_sq,
          T.norm_modulus_apply x, (T†).norm_modulus_apply x]
      nlinarith [sq_nonneg (‖T.modulus x‖ - ‖(T†).modulus x‖)]
    have h1 := φ.le_of_le (by positivity) ham_M
    have h2 := φ.map_midpoint_le
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hM1_nn).re_inner_nonneg_right x)
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hM2_nn).re_inner_nonneg_right x)
    have hjM1 := operator_jensen_nonneg hM1_nn φ.convexOn φ.continuousOn hx
    have hjM2 := operator_jensen_nonneg hM2_nn φ.convexOn φ.continuousOn hx
    have hquadM : RCLike.re ⟪x, cfc φ M1 x⟫_ℂ + RCLike.re ⟪x, cfc φ M2 x⟫_ℂ ≤
        ‖cfc φ M1 + cfc φ M2‖ := by
      have := re_inner_le_opNorm_of_unit (cfc φ M1 + cfc φ M2) hx
      rwa [add_apply, inner_add_right, map_add] at this
    linarith
  calc φ (‖⟪x, T x⟫_ℂ‖ ^ 2)
      ≤ φ ((1 / 2) * ((1 / 2) * ‖⟪x, K x⟫_ℂ‖ ^ 2) +
          (1 / 4) * (‖T.modulus x‖ * ‖(T†).modulus x‖) +
          (1 / 4) * (T.modulus ∘L (T†).modulus).numericalRadius) :=
        φ.le_of_le (sq_nonneg _) hsq_le
    _ ≤ (1 / 2) * φ ((1 / 2) * ‖⟪x, K x⟫_ℂ‖ ^ 2) +
          (1 / 4) * φ (‖T.modulus x‖ * ‖(T†).modulus x‖) +
          (1 / 4) * φ ((T.modulus ∘L (T†).modulus).numericalRadius) := hconv3
    _ ≤ (1 / 2) * φ ((1 / 2) * (K.numericalRadius ^ 2)) +
          (1 / 4) * ((1 / 2) * ‖cfc φ M1 + cfc φ M2‖) +
          (1 / 4) * φ ((T.modulus ∘L (T†).modulus).numericalRadius) := by
        linarith [hterm_K, hterm_M]
    _ = _ := by ring

/-- **Corollary 2.21**: for `T : E →L[ℂ] E` and any Orlicz function `φ`,
`φ T.numericalRadius ≤ (1 / 2) * ‖cfc φ T.modulus + cfc φ (T†).modulus‖`. -/
theorem orlicz_numericalRadius_le_half_opNorm_modulus_add (T : E →L[ℂ] E) (φ : OrliczFunction) :
    φ T.numericalRadius ≤ (1 / 2) * ‖cfc φ T.modulus + cfc φ (T†).modulus‖ := by
  have h1 := phi_numericalRadius_pow_le_of_forall φ T (k := 1) le_rfl
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (norm_nonneg (cfc φ T.modulus + cfc φ (T†).modulus))) fun x hx ↦ ?_
  · simpa only [pow_one] using h1
  set a : ℝ := RCLike.re ⟪x, T.modulus x⟫_ℂ
  set b : ℝ := RCLike.re ⟪x, (T†).modulus x⟫_ℂ
  have ha_nn : 0 ≤ a := re_inner_modulus_nonneg T x
  have hb_nn : 0 ≤ b := re_inner_adjoint_modulus_nonneg T x
  have hkato_ab : ‖⟪x, T x⟫_ℂ‖ ≤ (a + b) / 2 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp ?_
    calc ‖⟪x, T x⟫_ℂ‖ ^ 2
        ≤ a * b := norm_inner_sq_le_re_inner_modulus_mul T x
      _ ≤ ((a + b) / 2) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h1 := φ.le_of_le (norm_nonneg _) hkato_ab
  have h2 := φ.map_midpoint_le ha_nn hb_nn
  have hjT := operator_jensen_nonneg T.modulus_nonneg φ.convexOn φ.continuousOn hx
  have hjTa := operator_jensen_nonneg (T†).modulus_nonneg φ.convexOn φ.continuousOn hx
  have hquad : RCLike.re ⟪x, cfc φ T.modulus x⟫_ℂ + RCLike.re ⟪x, cfc φ (T†).modulus x⟫_ℂ ≤
      ‖cfc φ T.modulus + cfc φ (T†).modulus‖ := by
    have := re_inner_le_opNorm_of_unit (cfc φ T.modulus + cfc φ (T†).modulus) hx
    rwa [add_apply, inner_add_right, map_add] at this
  rw [pow_one]
  linarith

end Theorem2_20

/-! ### Theorems 2.22 and 2.24, Remark 2.23, and Corollaries 2.25–2.26 -/

section Theorem2_22

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma phi_norm_inner_sq_le_branches (T : E →L[ℂ] E) (φ : OrliczFunction) {x : E}
    (hx : ‖x‖ = 1) :
    φ (‖⟪x, T x⟫_ℂ‖ ^ 2) ≤
      (1 / 2) * φ ((T.modulus ∘L (T†).modulus).numericalRadius) +
        (1 / 2) * φ (RCLike.re ⟪x, ((1 / 2 : ℝ) • (T.modulus ^ 2 + (T†).modulus ^ 2)) x⟫_ℂ) ∧
    φ (‖⟪x, T x⟫_ℂ‖ ^ 2) ≤
      (1 / 2) * φ ((T ^ 2).numericalRadius) +
        (1 / 2) * φ (RCLike.re ⟪x, ((1 / 2 : ℝ) • (T.modulus ^ 2 + (T†).modulus ^ 2)) x⟫_ℂ) := by
  set M1 : E →L[ℂ] E := T.modulus ^ 2
  set M2 : E →L[ℂ] E := (T†).modulus ^ 2
  set Mavg : E →L[ℂ] E := (1 / 2 : ℝ) • (M1 + M2)
  have hMavg_nn : 0 ≤ Mavg := smul_nonneg (by norm_num)
    (add_nonneg (modulus_sq_nonneg T) (modulus_sq_nonneg (T†)))
  have hMavg_quad : RCLike.re ⟪x, Mavg x⟫_ℂ =
      (RCLike.re ⟪x, M1 x⟫_ℂ + RCLike.re ⟪x, M2 x⟫_ℂ) / 2 := by
    dsimp only [Mavg]
    rw [re_inner_real_smul_right, add_apply, inner_add_right, map_add]
    ring
  constructor
  · set a : ℝ := RCLike.re ⟪x, T.modulus x⟫_ℂ
    set b : ℝ := RCLike.re ⟪x, (T†).modulus x⟫_ℂ
    have ha_nn : 0 ≤ a := re_inner_modulus_nonneg T x
    have hb_nn : 0 ≤ b := re_inner_adjoint_modulus_nonneg T x
    have hkato_ab : ‖⟪x, T x⟫_ℂ‖ ^ 2 ≤ a * b := norm_inner_sq_le_re_inner_modulus_mul T x
    have ha_inner : ⟪T.modulus x, x⟫_ℂ = (a : ℂ) := by
      rw [← inner_conj_symm, inner_selfAdjoint_eq_ofReal T.isSelfAdjoint_modulus x,
        Complex.conj_ofReal]
    have hb_inner : ⟪x, (T†).modulus x⟫_ℂ = (b : ℂ) :=
      inner_selfAdjoint_eq_ofReal (T†).isSelfAdjoint_modulus x
    have hab_norm : a * b = ‖⟪T.modulus x, x⟫_ℂ * ⟪x, (T†).modulus x⟫_ℂ‖ := by
      rw [ha_inner, hb_inner, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg ha_nn hb_nn)]
    have hinner_comp : ‖⟪T.modulus x, (T†).modulus x⟫_ℂ‖ ≤
        (T.modulus ∘L (T†).modulus).numericalRadius := by
      have hnorm : ‖⟪T.modulus x, (T†).modulus x⟫_ℂ‖ =
          ‖⟪x, ((T†).modulus ∘L T.modulus) x⟫_ℂ‖ := by
        rw [ContinuousLinearMap.comp_apply,
          ((T†).isSelfAdjoint_modulus.isSymmetric.apply_clm (T.modulus x) x).symm,
          norm_inner_symm]
      rw [hnorm, numericalRadius_modulus_comp_adjoint_modulus_comm]
      exact norm_inner_le_numericalRadius_of_unit ((T†).modulus ∘L T.modulus) hx
    have hab_buz : a * b ≤
        ((T.modulus ∘L (T†).modulus).numericalRadius + RCLike.re ⟪x, Mavg x⟫_ℂ) / 2 := by
      have ham_M : ‖T.modulus x‖ * ‖(T†).modulus x‖ ≤ RCLike.re ⟪x, Mavg x⟫_ℂ := by
        have hsq_sum : RCLike.re ⟪x, M1 x⟫_ℂ + RCLike.re ⟪x, M2 x⟫_ℂ =
            ‖T.modulus x‖ ^ 2 + ‖(T†).modulus x‖ ^ 2 := by
          rw [re_inner_modulus_sq_eq_norm_sq, re_inner_adjoint_modulus_sq_eq_norm_sq,
            T.norm_modulus_apply x, (T†).norm_modulus_apply x]
        rw [hMavg_quad]
        nlinarith [sq_nonneg (‖T.modulus x‖ - ‖(T†).modulus x‖)]
      rw [hab_norm, add_comm ((T.modulus ∘L (T†).modulus).numericalRadius)]
      exact (buzano_unit_vector (T.modulus x) ((T†).modulus x) x hx).trans
        (div_le_div_of_nonneg_right (add_le_add ham_M hinner_comp) (by norm_num))
    have h1 := φ.le_of_le (sq_nonneg _) (hkato_ab.trans hab_buz)
    have h2 := φ.map_midpoint_le (T.modulus ∘L (T†).modulus).numericalRadius_nonneg
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hMavg_nn).re_inner_nonneg_right x)
    linarith
  · have hbuz : ‖⟪x, T x⟫_ℂ‖ ^ 2 ≤ ((T ^ 2).numericalRadius + RCLike.re ⟪x, Mavg x⟫_ℂ) / 2 := by
      have h1 : ‖⟪x, T x⟫_ℂ‖ ^ 2 = ‖⟪T x, x⟫_ℂ * ⟪x, (T†) x⟫_ℂ‖ := by
        rw [norm_mul, norm_inner_symm, ContinuousLinearMap.adjoint_inner_right, sq]
      have h2 : ‖⟪T x, (T†) x⟫_ℂ‖ = ‖⟪x, (T ^ 2) x⟫_ℂ‖ := by
        rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.adjoint_inner_right, norm_inner_symm (𝕜 := ℂ)]
      have ham_M : ‖T x‖ * ‖(T†) x‖ ≤ RCLike.re ⟪x, Mavg x⟫_ℂ := by
        rw [hMavg_quad, re_inner_modulus_sq_eq_norm_sq, re_inner_adjoint_modulus_sq_eq_norm_sq]
        nlinarith [sq_nonneg (‖T x‖ - ‖(T†) x‖)]
      rw [h1, add_comm ((T ^ 2).numericalRadius)]
      refine (buzano_unit_vector (T x) ((T†) x) x hx).trans ?_
      rw [h2]
      exact div_le_div_of_nonneg_right
        (add_le_add ham_M (norm_inner_le_numericalRadius_of_unit (T ^ 2) hx)) (by norm_num)
    have h1 := φ.le_of_le (sq_nonneg _) hbuz
    have h2 := φ.map_midpoint_le (T ^ 2).numericalRadius_nonneg
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hMavg_nn).re_inner_nonneg_right x)
    linarith

/-- **Theorem 2.22**: for `T : E →L[ℂ] E` and any Orlicz function `φ`,
`φ (T.numericalRadius ^ 2) ≤ (1 / 2) * min (φ ((T.modulus ∘L (T†).modulus).numericalRadius))
(φ ((T ^ 2).numericalRadius)) + (1 / 4) * ‖cfc φ (T.modulus ^ 2) + cfc φ ((T†).modulus ^ 2)‖`. -/
theorem orlicz_numericalRadius_sq_le_min_half (T : E →L[ℂ] E) (φ : OrliczFunction) :
    φ (T.numericalRadius ^ 2) ≤
      (1 / 2) * min (φ ((T.modulus ∘L (T†).modulus).numericalRadius))
        (φ ((T ^ 2).numericalRadius)) +
      (1 / 4) * ‖cfc φ (T.modulus ^ 2) + cfc φ ((T†).modulus ^ 2)‖ := by
  set M1 : E →L[ℂ] E := T.modulus ^ 2
  set M2 : E →L[ℂ] E := (T†).modulus ^ 2
  have hM1_nn : 0 ≤ M1 := modulus_sq_nonneg T
  have hM2_nn : 0 ≤ M2 := modulus_sq_nonneg (T†)
  have hMavg_bound : ∀ x : E, ‖x‖ = 1 →
      (1 / 2) * φ (RCLike.re ⟪x, ((1 / 2 : ℝ) • (M1 + M2)) x⟫_ℂ) ≤
        (1 / 4) * ‖cfc φ M1 + cfc φ M2‖ := by
    intro x hx
    have hquad : RCLike.re ⟪x, ((1 / 2 : ℝ) • (M1 + M2)) x⟫_ℂ =
        (RCLike.re ⟪x, M1 x⟫_ℂ + RCLike.re ⟪x, M2 x⟫_ℂ) / 2 := by
      rw [re_inner_real_smul_right, add_apply, inner_add_right, map_add]
      ring
    have hmid := φ.map_midpoint_le
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hM1_nn).re_inner_nonneg_right x)
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hM2_nn).re_inner_nonneg_right x)
    have hj1 := operator_jensen_nonneg hM1_nn φ.convexOn φ.continuousOn hx
    have hj2 := operator_jensen_nonneg hM2_nn φ.convexOn φ.continuousOn hx
    have hnorm : RCLike.re ⟪x, cfc φ M1 x⟫_ℂ + RCLike.re ⟪x, cfc φ M2 x⟫_ℂ ≤
        ‖cfc φ M1 + cfc φ M2‖ := by
      have := re_inner_le_opNorm_of_unit (cfc φ M1 + cfc φ M2) hx
      rwa [add_apply, inner_add_right, map_add] at this
    rw [hquad]
    linarith
  have hC1_nn : 0 ≤
      (1 / 2) * φ ((T.modulus ∘L (T†).modulus).numericalRadius) +
        (1 / 4) * ‖cfc φ M1 + cfc φ M2‖ :=
    add_nonneg
      (mul_nonneg (by norm_num) (φ.nonneg (T.modulus ∘L (T†).modulus).numericalRadius_nonneg))
      (mul_nonneg (by norm_num) (norm_nonneg _))
  have hC2_nn : 0 ≤
      (1 / 2) * φ ((T ^ 2).numericalRadius) + (1 / 4) * ‖cfc φ M1 + cfc φ M2‖ :=
    add_nonneg (mul_nonneg (by norm_num) (φ.nonneg (T ^ 2).numericalRadius_nonneg))
      (mul_nonneg (by norm_num) (norm_nonneg _))
  have hb1 : φ (T.numericalRadius ^ 2) ≤
      (1 / 2) * φ ((T.modulus ∘L (T†).modulus).numericalRadius) +
        (1 / 4) * ‖cfc φ M1 + cfc φ M2‖ := by
    refine phi_numericalRadius_pow_le_of_forall φ T (by norm_num) hC1_nn fun x hx ↦ ?_
    linarith [(phi_norm_inner_sq_le_branches T φ hx).1, hMavg_bound x hx]
  have hb2 : φ (T.numericalRadius ^ 2) ≤
      (1 / 2) * φ ((T ^ 2).numericalRadius) + (1 / 4) * ‖cfc φ M1 + cfc φ M2‖ := by
    refine phi_numericalRadius_pow_le_of_forall φ T (by norm_num) hC2_nn fun x hx ↦ ?_
    linarith [(phi_norm_inner_sq_le_branches T φ hx).2, hMavg_bound x hx]
  have hmin : min ((1 / 2) * φ ((T.modulus ∘L (T†).modulus).numericalRadius) +
        (1 / 4) * ‖cfc φ M1 + cfc φ M2‖)
      ((1 / 2) * φ ((T ^ 2).numericalRadius) + (1 / 4) * ‖cfc φ M1 + cfc φ M2‖) =
      (1 / 2) * min (φ ((T.modulus ∘L (T†).modulus).numericalRadius))
        (φ ((T ^ 2).numericalRadius)) +
      (1 / 4) * ‖cfc φ M1 + cfc φ M2‖ := by
    rw [min_add_add_right, ← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact hmin ▸ le_min hb1 hb2

/-- **Remark 2.23 (Eq. 2.11)**: specializing Theorem 2.22 to `φ(t) = t ^ r` (`r ≥ 1`) gives
`T.numericalRadius ^ (2 * r) ≤ (1 / 2) * min ((T.modulus ∘L (T†).modulus).numericalRadius ^ r)
((T ^ 2).numericalRadius ^ r) + (1 / 4) * ‖T.modulus ^ (2 * r) + (T†).modulus ^ (2 * r)‖`. -/
theorem rpow_numericalRadius_sq_le_min_half (T : E →L[ℂ] E) {r : ℝ} (hr : 1 ≤ r) :
    T.numericalRadius ^ (2 * r) ≤
      (1 / 2) * min ((T.modulus ∘L (T†).modulus).numericalRadius ^ r)
        ((T ^ 2).numericalRadius ^ r) +
      (1 / 4) * ‖T.modulus ^ (2 * r) + (T†).modulus ^ (2 * r)‖ := by
  have h := orlicz_numericalRadius_sq_le_min_half T (OrliczFunction.rpow r hr)
  have hcfc_rpow : ∀ {A : E →L[ℂ] E}, 0 ≤ A →
      cfc (OrliczFunction.rpow r hr) (A ^ 2) = A ^ (2 * r) := by
    intro A hA
    have hAsa : IsSelfAdjoint A := (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).isSelfAdjoint
    have hspec : spectrum ℝ A ⊆ Ici 0 := fun _ ht ↦ spectrum_nonneg_of_nonneg hA ht
    have hA2 : A ^ 2 = cfc (fun s : ℝ ↦ s ^ 2) A := by
      rw [cfc_pow (fun s : ℝ ↦ s) 2 A (by fun_prop), cfc_id' ℝ A hAsa]
    change cfc (fun s : ℝ ↦ s ^ r) (A ^ 2) = A ^ (2 * r)
    rw [CFC.rpow_eq_cfc_real hA, hA2, ← cfc_comp (fun s : ℝ ↦ s ^ r) (fun s : ℝ ↦ s ^ 2) A]
    refine cfc_congr fun s hs ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul (hspec hs), Nat.cast_ofNat]
  have hw_pow : (T.numericalRadius ^ 2) ^ r = T.numericalRadius ^ (2 * r) := by
    rw [← Real.rpow_natCast T.numericalRadius 2,
      ← Real.rpow_mul T.numericalRadius_nonneg, Nat.cast_ofNat]
  simpa only [OrliczFunction.rpow_apply, hw_pow, hcfc_rpow T.modulus_nonneg,
    hcfc_rpow (T†).modulus_nonneg] using h

/-- **Theorem 2.24**: for `T : E →L[ℂ] E` and any Orlicz function `φ`,
`φ (T.numericalRadius ^ 2) ≤ (1 / 2) * min (φ ((T.modulus ∘L (T†).modulus).numericalRadius))
(φ ((T ^ 2).numericalRadius)) + (1 / 2) * φ ((1 / 2) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖)`. -/
theorem orlicz_numericalRadius_sq_le_min_half_outside (T : E →L[ℂ] E) (φ : OrliczFunction) :
    φ (T.numericalRadius ^ 2) ≤
      (1 / 2) * min (φ ((T.modulus ∘L (T†).modulus).numericalRadius))
        (φ ((T ^ 2).numericalRadius)) +
      (1 / 2) * φ ((1 / 2) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖) := by
  set M1 : E →L[ℂ] E := T.modulus ^ 2
  set M2 : E →L[ℂ] E := (T†).modulus ^ 2
  set Mavg : E →L[ℂ] E := (1 / 2 : ℝ) • (M1 + M2)
  have hMavg_nn : 0 ≤ Mavg := smul_nonneg (by norm_num)
    (add_nonneg (modulus_sq_nonneg T) (modulus_sq_nonneg (T†)))
  have hMavg_norm : ‖Mavg‖ = (1 / 2) * ‖M1 + M2‖ := by
    dsimp only [Mavg]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hMavg_bound : ∀ x : E, ‖x‖ = 1 →
      φ (RCLike.re ⟪x, Mavg x⟫_ℂ) ≤ φ ((1 / 2) * ‖M1 + M2‖) := fun x hx ↦
    hMavg_norm ▸ φ.le_of_le
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hMavg_nn).re_inner_nonneg_right x)
      (re_inner_le_opNorm_of_unit Mavg hx)
  have hC1_nn : 0 ≤
      (1 / 2) * φ ((T.modulus ∘L (T†).modulus).numericalRadius) +
        (1 / 2) * φ ((1 / 2) * ‖M1 + M2‖) :=
    add_nonneg
      (mul_nonneg (by norm_num) (φ.nonneg (T.modulus ∘L (T†).modulus).numericalRadius_nonneg))
      (mul_nonneg (by norm_num) (φ.nonneg (by positivity)))
  have hC2_nn : 0 ≤
      (1 / 2) * φ ((T ^ 2).numericalRadius) + (1 / 2) * φ ((1 / 2) * ‖M1 + M2‖) :=
    add_nonneg (mul_nonneg (by norm_num) (φ.nonneg (T ^ 2).numericalRadius_nonneg))
      (mul_nonneg (by norm_num) (φ.nonneg (by positivity)))
  have hb1 : φ (T.numericalRadius ^ 2) ≤
      (1 / 2) * φ ((T.modulus ∘L (T†).modulus).numericalRadius) +
        (1 / 2) * φ ((1 / 2) * ‖M1 + M2‖) := by
    refine phi_numericalRadius_pow_le_of_forall φ T (by norm_num) hC1_nn fun x hx ↦ ?_
    linarith [(phi_norm_inner_sq_le_branches T φ hx).1, hMavg_bound x hx]
  have hb2 : φ (T.numericalRadius ^ 2) ≤
      (1 / 2) * φ ((T ^ 2).numericalRadius) + (1 / 2) * φ ((1 / 2) * ‖M1 + M2‖) := by
    refine phi_numericalRadius_pow_le_of_forall φ T (by norm_num) hC2_nn fun x hx ↦ ?_
    linarith [(phi_norm_inner_sq_le_branches T φ hx).2, hMavg_bound x hx]
  have hmin : min ((1 / 2) * φ ((T.modulus ∘L (T†).modulus).numericalRadius) +
        (1 / 2) * φ ((1 / 2) * ‖M1 + M2‖))
      ((1 / 2) * φ ((T ^ 2).numericalRadius) + (1 / 2) * φ ((1 / 2) * ‖M1 + M2‖)) =
      (1 / 2) * min (φ ((T.modulus ∘L (T†).modulus).numericalRadius))
        (φ ((T ^ 2).numericalRadius)) +
      (1 / 2) * φ ((1 / 2) * ‖M1 + M2‖) := by
    rw [min_add_add_right, ← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact hmin ▸ le_min hb1 hb2

/-- **Corollary 2.25 (Eq. 2.12)**: specializing Theorem 2.24 to `φ(t) = e^t - 1` yields
`T.numericalRadius ^ 2 ≤ Real.log ((1 / 2) * Real.exp ((T ^ 2).numericalRadius) +
(1 / 2) * Real.exp ((1 / 2) * ‖(T†) ∘L T + T ∘L (T†)‖)) ≤ (1 / 2) * ‖(T†) ∘L T + T ∘L (T†)‖`. -/
theorem exp_numericalRadius_sq_le_sq (T : E →L[ℂ] E) :
    T.numericalRadius ^ 2 ≤
      Real.log ((1 / 2) * Real.exp ((T ^ 2).numericalRadius) +
        (1 / 2) * Real.exp ((1 / 2) * ‖(T†) ∘L T + T ∘L (T†)‖)) ∧
    Real.log ((1 / 2) * Real.exp ((T ^ 2).numericalRadius) +
        (1 / 2) * Real.exp ((1 / 2) * ‖(T†) ∘L T + T ∘L (T†)‖)) ≤
      (1 / 2) * ‖(T†) ∘L T + T ∘L (T†)‖ := by
  have h := orlicz_numericalRadius_sq_le_min_half_outside T OrliczFunction.expSubOne
  have h2 : OrliczFunction.expSubOne (T.numericalRadius ^ 2) ≤
      (1 / 2) * OrliczFunction.expSubOne ((T ^ 2).numericalRadius) +
      (1 / 2) * OrliczFunction.expSubOne ((1 / 2) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖) := by
    linarith [min_le_right (OrliczFunction.expSubOne ((T.modulus ∘L (T†).modulus).numericalRadius))
      (OrliczFunction.expSubOne ((T ^ 2).numericalRadius))]
  simp only [OrliczFunction.expSubOne_apply, modulus_sq_eq_adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint] at h2
  set C : ℝ := (1 / 2) * ‖(T†) ∘L T + T ∘L (T†)‖
  have hexp_le : Real.exp (T.numericalRadius ^ 2) ≤
      (1 / 2) * Real.exp ((T ^ 2).numericalRadius) + (1 / 2) * Real.exp C := by linarith
  have h1 : T.numericalRadius ^ 2 ≤
      Real.log ((1 / 2) * Real.exp ((T ^ 2).numericalRadius) + (1 / 2) * Real.exp C) := by
    rw [← Real.log_exp (T.numericalRadius ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  refine ⟨h1, ?_⟩
  have hw2_le : (T ^ 2).numericalRadius ≤ C := by
    simpa only [C, modulus_sq_eq_adjoint_comp, ContinuousLinearMap.adjoint_adjoint] using
      numericalRadius_sq_op_le T
  have hsum_le : (1 / 2) * Real.exp ((T ^ 2).numericalRadius) + (1 / 2) * Real.exp C ≤
      Real.exp C := by
    linarith [Real.exp_le_exp.mpr hw2_le]
  calc Real.log ((1 / 2) * Real.exp ((T ^ 2).numericalRadius) + (1 / 2) * Real.exp C)
      ≤ Real.log (Real.exp C) := Real.log_le_log (by positivity) hsum_le
    _ = C := Real.log_exp C

/-- **Corollary 2.25 (Eq. 2.13)**: specializing Theorem 2.24 to `φ(t) = e^t - 1` yields
`T.numericalRadius ^ 2 ≤
Real.log ((1 / 2) * Real.exp ((T.modulus ∘L (T†).modulus).numericalRadius) +
(1 / 2) * Real.exp ((1 / 2) * ‖(T†) ∘L T + T ∘L (T†)‖)) ≤ (1 / 2) * ‖(T†) ∘L T + T ∘L (T†)‖`. -/
theorem exp_numericalRadius_sq_le_modulus_prod (T : E →L[ℂ] E) :
    T.numericalRadius ^ 2 ≤
      Real.log ((1 / 2) * Real.exp ((T.modulus ∘L (T†).modulus).numericalRadius) +
        (1 / 2) * Real.exp ((1 / 2) * ‖(T†) ∘L T + T ∘L (T†)‖)) ∧
    Real.log ((1 / 2) * Real.exp ((T.modulus ∘L (T†).modulus).numericalRadius) +
        (1 / 2) * Real.exp ((1 / 2) * ‖(T†) ∘L T + T ∘L (T†)‖)) ≤
      (1 / 2) * ‖(T†) ∘L T + T ∘L (T†)‖ := by
  have h := orlicz_numericalRadius_sq_le_min_half_outside T OrliczFunction.expSubOne
  have h1' : OrliczFunction.expSubOne (T.numericalRadius ^ 2) ≤
      (1 / 2) * OrliczFunction.expSubOne ((T.modulus ∘L (T†).modulus).numericalRadius) +
      (1 / 2) * OrliczFunction.expSubOne ((1 / 2) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖) := by
    linarith [min_le_left (OrliczFunction.expSubOne ((T.modulus ∘L (T†).modulus).numericalRadius))
      (OrliczFunction.expSubOne ((T ^ 2).numericalRadius))]
  simp only [OrliczFunction.expSubOne_apply, modulus_sq_eq_adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint] at h1'
  set C : ℝ := (1 / 2) * ‖(T†) ∘L T + T ∘L (T†)‖
  have hexp_le : Real.exp (T.numericalRadius ^ 2) ≤
      (1 / 2) * Real.exp ((T.modulus ∘L (T†).modulus).numericalRadius) + (1 / 2) * Real.exp C := by
    linarith
  have h1 : T.numericalRadius ^ 2 ≤
      Real.log ((1 / 2) * Real.exp ((T.modulus ∘L (T†).modulus).numericalRadius) +
        (1 / 2) * Real.exp C) := by
    rw [← Real.log_exp (T.numericalRadius ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  refine ⟨h1, ?_⟩
  have hw_mod_le : (T.modulus ∘L (T†).modulus).numericalRadius ≤ C := by
    simpa only [C, modulus_sq_eq_adjoint_comp, ContinuousLinearMap.adjoint_adjoint] using
      numericalRadius_modulus_comp_adjoint_modulus_le T
  have hsum_le : (1 / 2) * Real.exp ((T.modulus ∘L (T†).modulus).numericalRadius) +
      (1 / 2) * Real.exp C ≤ Real.exp C := by
    linarith [Real.exp_le_exp.mpr hw_mod_le]
  calc Real.log ((1 / 2) * Real.exp ((T.modulus ∘L (T†).modulus).numericalRadius) +
        (1 / 2) * Real.exp C)
      ≤ Real.log (Real.exp C) := Real.log_le_log (by positivity) hsum_le
    _ = C := Real.log_exp C

/-- **Corollary 2.26 (Eq. 2.14)**: applying `φ(t) = e^{t^2} - 1` with Buzano's inequality yields
`T.numericalRadius ^ 4 ≤ Real.log ((1 / 2) * Real.exp ((T ^ 2).numericalRadius ^ 2) +
(1 / 2) * Real.exp ((1 / 2) * ‖T.modulus ^ 4 + (T†).modulus ^ 4‖)) ≤
(1 / 2) * ‖T.modulus ^ 4 + (T†).modulus ^ 4‖`. -/
theorem exp_numericalRadius_pow_four_le (T : E →L[ℂ] E) :
    T.numericalRadius ^ 4 ≤
      Real.log ((1 / 2) * Real.exp ((T ^ 2).numericalRadius ^ 2) +
        (1 / 2) * Real.exp ((1 / 2) * ‖T.modulus ^ 4 + (T†).modulus ^ 4‖)) ∧
    Real.log ((1 / 2) * Real.exp ((T ^ 2).numericalRadius ^ 2) +
        (1 / 2) * Real.exp ((1 / 2) * ‖T.modulus ^ 4 + (T†).modulus ^ 4‖)) ≤
      (1 / 2) * ‖T.modulus ^ 4 + (T†).modulus ^ 4‖ := by
  set C : ℝ := (1 / 2) * ‖T.modulus ^ 4 + (T†).modulus ^ 4‖
  set B : ℝ := (1 / 2) * (Real.exp ((T ^ 2).numericalRadius ^ 2) - 1) +
    (1 / 2) * (Real.exp C - 1)
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    have h1 : 1 ≤ Real.exp ((T ^ 2).numericalRadius ^ 2) := Real.one_le_exp (sq_nonneg _)
    have h2 : 1 ≤ Real.exp C := Real.one_le_exp (by positivity)
    linarith
  have hunit : ∀ x : E, ‖x‖ = 1 → OrliczFunction.expSqSubOne (‖⟪x, T x⟫_ℂ‖ ^ 2) ≤ B := by
    intro x hx
    have hbuz : ‖⟪x, T x⟫_ℂ‖ ^ 2 ≤ (‖T x‖ * ‖(T†) x‖ + ‖⟪x, (T ^ 2) x⟫_ℂ‖) / 2 := by
      have h1 : ‖⟪x, T x⟫_ℂ‖ ^ 2 = ‖⟪T x, x⟫_ℂ * ⟪x, (T†) x⟫_ℂ‖ := by
        rw [norm_mul, norm_inner_symm, ContinuousLinearMap.adjoint_inner_right, sq]
      have h2 : ‖⟪T x, (T†) x⟫_ℂ‖ = ‖⟪x, (T ^ 2) x⟫_ℂ‖ := by
        rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.adjoint_inner_right, norm_inner_symm (𝕜 := ℂ) (T (T x)) x]
      rw [h1]
      exact (buzano_unit_vector (T x) ((T†) x) x hx).trans_eq (by rw [h2])
    have hp4 : ‖T x‖ ^ 2 * ‖(T†) x‖ ^ 2 ≤ C := by
      have ham : ‖T x‖ ^ 2 * ‖(T†) x‖ ^ 2 ≤ (‖T x‖ ^ 4 + ‖(T†) x‖ ^ 4) / 2 := by
        nlinarith [sq_nonneg (‖T x‖ ^ 2 - ‖(T†) x‖ ^ 2)]
      have hp4_T : ‖T x‖ ^ 4 ≤ RCLike.re ⟪x, (T.modulus ^ 4) x⟫_ℂ := by
        have hm := mccarthy_unit_vector (modulus_sq_nonneg T) (by norm_num : (1 : ℝ) ≤ 2) hx
        rw [re_inner_modulus_sq_eq_norm_sq, Real.rpow_two, ← pow_mul] at hm
        have hpow : (T.modulus ^ 2) ^ (2 : ℝ) = T.modulus ^ 4 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            CFC.rpow_natCast (T.modulus ^ 2) 2 (modulus_sq_nonneg T), ← pow_mul]
        rwa [hpow] at hm
      have hp4_Ta : ‖(T†) x‖ ^ 4 ≤ RCLike.re ⟪x, ((T†).modulus ^ 4) x⟫_ℂ := by
        have hm := mccarthy_unit_vector (modulus_sq_nonneg (T†))
          (by norm_num : (1 : ℝ) ≤ 2) hx
        rw [re_inner_adjoint_modulus_sq_eq_norm_sq, Real.rpow_two, ← pow_mul] at hm
        have hpow : ((T†).modulus ^ 2) ^ (2 : ℝ) = (T†).modulus ^ 4 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            CFC.rpow_natCast ((T†).modulus ^ 2) 2 (modulus_sq_nonneg (T†)), ← pow_mul]
        rwa [hpow] at hm
      have hquad : RCLike.re ⟪x, (T.modulus ^ 4) x⟫_ℂ + RCLike.re ⟪x, ((T†).modulus ^ 4) x⟫_ℂ ≤
          ‖T.modulus ^ 4 + (T†).modulus ^ 4‖ := by
        have := re_inner_le_opNorm_of_unit (T.modulus ^ 4 + (T†).modulus ^ 4) hx
        rwa [add_apply, inner_add_right, map_add] at this
      dsimp only [C]
      linarith
    have h1 := OrliczFunction.expSqSubOne.le_of_le (sq_nonneg _) hbuz
    have h2 := OrliczFunction.expSqSubOne.map_midpoint_le
      (mul_nonneg (norm_nonneg (T x)) (norm_nonneg ((T†) x))) (norm_nonneg ⟪x, (T ^ 2) x⟫_ℂ)
    have h3 : OrliczFunction.expSqSubOne (‖T x‖ * ‖(T†) x‖) ≤
        OrliczFunction.expSqSubOne.toFun (Real.sqrt C) := by
      simp only [OrliczFunction.expSqSubOne_apply, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ C)]
      exact sub_le_sub_right (Real.exp_le_exp.mpr hp4) 1
    have h4 : OrliczFunction.expSqSubOne ‖⟪x, (T ^ 2) x⟫_ℂ‖ ≤
        OrliczFunction.expSqSubOne ((T ^ 2).numericalRadius) :=
      OrliczFunction.expSqSubOne.le_of_le (norm_nonneg _)
        (norm_inner_le_numericalRadius_of_unit (T ^ 2) hx)
    simp only [OrliczFunction.expSqSubOne_apply,
      Real.sq_sqrt (by positivity : 0 ≤ C)] at h1 h2 h3 h4
    simp only [OrliczFunction.expSqSubOne_apply]
    dsimp only [B]
    linarith
  have hsup := phi_numericalRadius_pow_le_of_forall OrliczFunction.expSqSubOne T
    (by norm_num) hB_nn hunit
  simp only [OrliczFunction.expSqSubOne_apply, ← pow_mul] at hsup
  norm_num at hsup
  have hexp_le : Real.exp (T.numericalRadius ^ 4) ≤
      (1 / 2) * Real.exp ((T ^ 2).numericalRadius ^ 2) + (1 / 2) * Real.exp C := by
    dsimp only [B] at hsup; linarith
  have h1 : T.numericalRadius ^ 4 ≤
      Real.log ((1 / 2) * Real.exp ((T ^ 2).numericalRadius ^ 2) + (1 / 2) * Real.exp C) := by
    rw [← Real.log_exp (T.numericalRadius ^ 4)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  refine ⟨h1, ?_⟩
  have hw2_sq_le : (T ^ 2).numericalRadius ^ 2 ≤ C := by
    have hsq := phi_numericalRadius_pow_le_of_forall OrliczFunction.id (T ^ 2)
      (k := 2) (C := C) (by norm_num) (by positivity) fun x hx ↦ by
        simp only [OrliczFunction.id_apply]
        exact norm_inner_sq_le_half_re_inner_add_sq T hx
    simpa only [OrliczFunction.id_apply] using hsq
  have hsum_le : (1 / 2) * Real.exp ((T ^ 2).numericalRadius ^ 2) + (1 / 2) * Real.exp C ≤
      Real.exp C := by
    linarith [Real.exp_le_exp.mpr hw2_sq_le]
  calc Real.log ((1 / 2) * Real.exp ((T ^ 2).numericalRadius ^ 2) + (1 / 2) * Real.exp C)
      ≤ Real.log (Real.exp C) := Real.log_le_log (by positivity) hsum_le
    _ = C := Real.log_exp C

end Theorem2_22

end Papers.arxiv_2408_12848
