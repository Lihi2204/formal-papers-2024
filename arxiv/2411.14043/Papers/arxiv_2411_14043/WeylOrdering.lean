module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Lo Giudice, Lorenzo Leone, Fedele
   Lizzi, "From classical probability densities to quantum states: quantization of Gaussians for
   arbitrary orderings", arXiv:2411.14043 (v2), https://arxiv.org/abs/2411.14043. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14043.QuantizationMaps

/-!
# Baker-Campbell-Hausdorff Factorization and Weyl Operator Ordering

This module formalizes the Baker-Campbell-Hausdorff factorizations for `SymmetricFock.weylOp`
along phase-space quadrature directions (`weylOp_weylVec_bch_pos`, `weylOp_weylVec_bch_neg`),
the mixed partial derivative generating `γ`-ordered Weyl quantization of `q p`
(`weylOrdering_mixed_deriv`), and the explicit counterexample
(`weylOrdering_mixed_deriv_ne_source_claim`) refuting the swapped sign `γ ↔ -γ` in
`submission.tex:276, 286`, verified under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_14043

open Complex Filter PaperLib
open scoped ComplexConjugate InnerProductSpace

/-- Baker-Campbell-Hausdorff factorization:
`W(y / √2) W(-i x / √2) = exp (i x y / 2) W((y - i x) / √2)`. -/
theorem weylOp_weylVec_bch_pos (x y : ℝ) (Ψ : SymmetricFock.SymFock ℂ) :
    SymmetricFock.weylOp ((y : ℂ) / Real.sqrt 2)
        (SymmetricFock.weylOp (-Complex.I * (x : ℂ) / Real.sqrt 2) Ψ) =
      Complex.exp (Complex.I * ((x * y / 2 : ℝ) : ℂ)) •
        SymmetricFock.weylOp (weylVec x y) Ψ := by
  rw [SymmetricFock.weylOp_comp_apply]
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  have hs2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
  have hinner :
      ⟪(y : ℂ) / Real.sqrt 2, -Complex.I * (x : ℂ) / Real.sqrt 2⟫_ℂ =
        -Complex.I * ((x * y / 2 : ℝ) : ℂ) := by
    rw [RCLike.inner_apply]; simp only [map_div₀, Complex.conj_ofReal]
    push_cast; field_simp [hs2_ne]; rw [hs2]; ring
  have him : (⟪(y : ℂ) / Real.sqrt 2, -Complex.I * (x : ℂ) / Real.sqrt 2⟫_ℂ).im =
      -(x * y / 2) := by rw [hinner]; simp
  have hsum : (y : ℂ) / Real.sqrt 2 + (-Complex.I * (x : ℂ) / Real.sqrt 2) = weylVec x y := by
    rw [weylVec_apply]; ring
  rw [him, hsum]; congr 2; push_cast; ring

/-- Reverse Baker-Campbell-Hausdorff factorization:
`W(-i x / √2) W(y / √2) = exp (-i x y / 2) W((y - i x) / √2)`. -/
theorem weylOp_weylVec_bch_neg (x y : ℝ) (Ψ : SymmetricFock.SymFock ℂ) :
    SymmetricFock.weylOp (-Complex.I * (x : ℂ) / Real.sqrt 2)
        (SymmetricFock.weylOp ((y : ℂ) / Real.sqrt 2) Ψ) =
      Complex.exp (-Complex.I * ((x * y / 2 : ℝ) : ℂ)) •
        SymmetricFock.weylOp (weylVec x y) Ψ := by
  rw [SymmetricFock.weylOp_comp_apply]
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  have hs2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
  have hinner :
      ⟪-Complex.I * (x : ℂ) / Real.sqrt 2, (y : ℂ) / Real.sqrt 2⟫_ℂ =
        Complex.I * ((x * y / 2 : ℝ) : ℂ) := by
    rw [RCLike.inner_apply]
    simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    push_cast; field_simp [hs2_ne]; rw [hs2]; ring
  have him : (⟪-Complex.I * (x : ℂ) / Real.sqrt 2, (y : ℂ) / Real.sqrt 2⟫_ℂ).im =
      x * y / 2 := by rw [hinner]; simp
  have hsum : (-Complex.I * (x : ℂ) / Real.sqrt 2) + (y : ℂ) / Real.sqrt 2 = weylVec x y := by
    rw [weylVec_apply]; ring
  rw [him, hsum]

private lemma antiFieldOp_neg_I_div_sqrt_two {Ψ : SymmetricFock.SymFock ℂ}
    (hΨ : Ψ ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain) :
    SymmetricFock.antiFieldOp (-Complex.I / Real.sqrt 2) ⟨Ψ, hΨ⟩ =
      -Complex.I • qHat ⟨Ψ, qHat_domain.symm ▸ hΨ⟩ := by
  have hfield :
      SymmetricFock.fieldOp (1 : ℂ) ⟨Ψ, (SymmetricFock.fieldOp_domain (1 : ℂ)).symm ▸ hΨ⟩ =
        SymmetricFock.createOp (1 : ℂ) ⟨Ψ, (SymmetricFock.createOp_domain (1 : ℂ)).symm ▸ hΨ⟩ +
          SymmetricFock.annihilOp (1 : ℂ)
            ⟨Ψ, (SymmetricFock.annihilOp_domain (1 : ℂ)).symm ▸ hΨ⟩ :=
    SymmetricFock.fieldOp_apply (1 : ℂ) ⟨Ψ, hΨ⟩
  have hc : SymmetricFock.createOp (1 : ℂ)
      ⟨Ψ, (SymmetricFock.createOp_domain (1 : ℂ)).symm ▸ hΨ⟩ =
      SymmetricFock.createOp (1 : ℂ) ⟨Ψ, hΨ⟩ := rfl
  have ha : SymmetricFock.annihilOp (1 : ℂ)
      ⟨Ψ, (SymmetricFock.annihilOp_domain (1 : ℂ)).symm ▸ hΨ⟩ =
      SymmetricFock.annihilOp (1 : ℂ) ⟨Ψ, hΨ⟩ := rfl
  rw [antiFieldOp_smul_scalar (-Complex.I / Real.sqrt 2) hΨ, qHat_apply, hfield, hc, ha]
  have hst : star (-Complex.I / (Real.sqrt 2 : ℂ)) = Complex.I / (Real.sqrt 2 : ℂ) := by
    simp only [Complex.star_def, map_div₀, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  have hc1 : (-Complex.I / (Real.sqrt 2 : ℂ)) = -Complex.I * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) := by
    simp [div_eq_mul_inv]
  have hc2 : -(Complex.I / (Real.sqrt 2 : ℂ)) = -Complex.I * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) := by
    simp [div_eq_mul_inv]
  rw [hst, smul_add, smul_add, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul, hc1, hc2]

private lemma antiFieldOp_neg_one_div_sqrt_two {Ψ : SymmetricFock.SymFock ℂ}
    (hΨ : Ψ ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain) :
    SymmetricFock.antiFieldOp (-(1 : ℂ) / Real.sqrt 2) ⟨Ψ, hΨ⟩ =
      Complex.I • pHat ⟨Ψ, pHat_domain.symm ▸ hΨ⟩ := by
  have haf :
      SymmetricFock.antiFieldOp (1 : ℂ)
          ⟨Ψ, (SymmetricFock.antiFieldOp_domain (1 : ℂ)).symm ▸ hΨ⟩ =
        SymmetricFock.createOp (1 : ℂ) ⟨Ψ, (SymmetricFock.createOp_domain (1 : ℂ)).symm ▸ hΨ⟩ -
          SymmetricFock.annihilOp (1 : ℂ)
            ⟨Ψ, (SymmetricFock.annihilOp_domain (1 : ℂ)).symm ▸ hΨ⟩ :=
    SymmetricFock.antiFieldOp_apply (1 : ℂ) ⟨Ψ, hΨ⟩
  have hc : SymmetricFock.createOp (1 : ℂ)
      ⟨Ψ, (SymmetricFock.createOp_domain (1 : ℂ)).symm ▸ hΨ⟩ =
      SymmetricFock.createOp (1 : ℂ) ⟨Ψ, hΨ⟩ := rfl
  have ha : SymmetricFock.annihilOp (1 : ℂ)
      ⟨Ψ, (SymmetricFock.annihilOp_domain (1 : ℂ)).symm ▸ hΨ⟩ =
      SymmetricFock.annihilOp (1 : ℂ) ⟨Ψ, hΨ⟩ := rfl
  rw [antiFieldOp_smul_scalar (-(1 : ℂ) / Real.sqrt 2) hΨ, pHat_apply, haf, hc, ha, smul_smul,
    smul_sub]
  have hst : star (-(1 : ℂ) / (Real.sqrt 2 : ℂ)) = -(1 : ℂ) / (Real.sqrt 2 : ℂ) := by
    simp only [Complex.star_def, map_div₀, map_neg, map_one, Complex.conj_ofReal]
  have hI2 : Complex.I * (Complex.I / (Real.sqrt 2 : ℂ)) = -(1 : ℂ) / Real.sqrt 2 := by
    rw [mul_div_assoc', Complex.I_mul_I, neg_div]
  rw [hst, hI2, ← smul_sub]

/-- Mixed partial derivative generating the `γ`-ordered Weyl quantization of `q p`:
`-(d/dy|_{0} d/dx|_{0} e^{i γ x y / 2} ⟨Φ, W((y - i x)/√2) Ψ⟩)` equals
`((1 - γ) / 2) ⟨q̂ Φ, p̂ Ψ⟩ + ((1 + γ) / 2) ⟨p̂ Φ, q̂ Ψ⟩`
(`submission.tex:276, 286`, `README.md#formalization-notes §2`). -/
theorem weylOrdering_mixed_deriv (γ : ℝ) {Φ Ψ : SymmetricFock.SymFock ℂ}
    (hΦ : Φ ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain)
    (hΨ : Ψ ∈ (SymmetricFock.numberOp (H := ℂ)).domain) :
    -(deriv (fun y : ℝ ↦ deriv (fun x : ℝ ↦
        Complex.exp (Complex.I * ((γ * x * y / 2 : ℝ) : ℂ)) *
          ⟪Φ, SymmetricFock.weylOp (weylVec x y) Ψ⟫_ℂ) 0) 0) =
      (((1 - γ) / 2 : ℝ) : ℂ) *
          ⟪qHat ⟨Φ, qHat_domain.symm ▸ hΦ⟩,
            pHat ⟨Ψ, pHat_domain.symm ▸
              SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΨ⟩⟫_ℂ +
        (((1 + γ) / 2 : ℝ) : ℂ) *
          ⟪pHat ⟨Φ, pHat_domain.symm ▸ hΦ⟩,
            qHat ⟨Ψ, qHat_domain.symm ▸
              SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΨ⟩⟫_ℂ := by
  have hΨ_ns : Ψ ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain :=
    SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΨ
  let f₀ : ℂ := -Complex.I / Real.sqrt 2
  let f₁ : ℂ := -(1 : ℂ) / Real.sqrt 2
  have hofReal : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have hrew : ∀ y x : ℝ,
      Complex.exp (Complex.I * ((γ * x * y / 2 : ℝ) : ℂ)) *
          ⟪Φ, SymmetricFock.weylOp (weylVec x y) Ψ⟫_ℂ =
        Complex.exp (Complex.I * (((γ - 1) * x * y / 2 : ℝ) : ℂ)) *
          ⟪SymmetricFock.weylOp ((y : ℂ) • f₁) Φ,
            SymmetricFock.weylOp ((x : ℂ) • f₀) Ψ⟫_ℂ := by
    intro y x
    have hf₀ : (x : ℂ) • f₀ = -Complex.I * (x : ℂ) / Real.sqrt 2 := by dsimp [f₀]; ring
    have hf₁ : (y : ℂ) • f₁ = -((y : ℂ) / Real.sqrt 2) := by dsimp [f₁]; ring
    rw [hf₀, hf₁, ← inner_weylOp_symm ((y : ℂ) / Real.sqrt 2), weylOp_weylVec_bch_pos x y Ψ,
      inner_smul_right, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hx_deriv : ∀ y : ℝ,
      deriv (fun x : ℝ ↦
        Complex.exp (Complex.I * (((γ - 1) * x * y / 2 : ℝ) : ℂ)) *
          ⟪SymmetricFock.weylOp ((y : ℂ) • f₁) Φ,
            SymmetricFock.weylOp ((x : ℂ) • f₀) Ψ⟫_ℂ) 0 =
        Complex.I * (((γ - 1) * y / 2 : ℝ) : ℂ) *
            ⟪SymmetricFock.weylOp ((y : ℂ) • f₁) Φ, Ψ⟫_ℂ -
          Complex.I * ⟪SymmetricFock.weylOp ((y : ℂ) • f₁) Φ,
            qHat ⟨Ψ, qHat_domain.symm ▸ hΨ_ns⟩⟫_ℂ := by
    intro y
    let Φy := SymmetricFock.weylOp ((y : ℂ) • f₁) Φ
    let cy : ℂ := Complex.I * (((γ - 1) * y / 2 : ℝ) : ℂ)
    have harg : HasDerivAt (fun x : ℝ ↦ Complex.I * (((γ - 1) * x * y / 2 : ℝ) : ℂ)) cy 0 := by
      convert hofReal.const_mul cy using 1
      · funext x; dsimp [cy]; push_cast; ring
      · rw [mul_one]
    have hu : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (((γ - 1) * x * y / 2 : ℝ) : ℂ)))
        cy 0 := by convert harg.cexp using 1; simp
    have hv : HasDerivAt (fun x : ℝ ↦ ⟪Φy, SymmetricFock.weylOp ((x : ℂ) • f₀) Ψ⟫_ℂ)
        ⟪Φy, SymmetricFock.antiFieldOp f₀ ⟨Ψ, hΨ_ns⟩⟫_ℂ 0 := by
      simpa only [Complex.ofReal_zero, zero_smul, SymmetricFock.weylOp_zero,
        LinearIsometryEquiv.coe_refl, id_eq] using hasDerivAt_inner_weylOp_line f₀ Φy hΨ_ns 0
    have hderiv := (hu.mul hv).deriv
    change deriv (fun x : ℝ ↦
        Complex.exp (Complex.I * (((γ - 1) * x * y / 2 : ℝ) : ℂ)) *
          ⟪Φy, SymmetricFock.weylOp ((x : ℂ) • f₀) Ψ⟫_ℂ) 0 = _ at hderiv
    rw [hderiv]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, zero_smul,
      SymmetricFock.weylOp_zero, LinearIsometryEquiv.coe_refl, id_eq, one_mul]
    dsimp only [f₀]
    rw [antiFieldOp_neg_I_div_sqrt_two hΨ_ns, inner_smul_right]
    dsimp [cy, Φy]; ring
  have hfun_y : (fun y : ℝ ↦ deriv (fun x : ℝ ↦
      Complex.exp (Complex.I * ((γ * x * y / 2 : ℝ) : ℂ)) *
        ⟪Φ, SymmetricFock.weylOp (weylVec x y) Ψ⟫_ℂ) 0) =
      fun y : ℝ ↦ Complex.I * (((γ - 1) * y / 2 : ℝ) : ℂ) *
          ⟪SymmetricFock.weylOp ((y : ℂ) • f₁) Φ, Ψ⟫_ℂ -
        Complex.I * ⟪SymmetricFock.weylOp ((y : ℂ) • f₁) Φ,
          qHat ⟨Ψ, qHat_domain.symm ▸ hΨ_ns⟩⟫_ℂ := by
    ext y
    have hxy : (fun x : ℝ ↦
        Complex.exp (Complex.I * ((γ * x * y / 2 : ℝ) : ℂ)) *
          ⟪Φ, SymmetricFock.weylOp (weylVec x y) Ψ⟫_ℂ) =
        fun x : ℝ ↦ Complex.exp (Complex.I * (((γ - 1) * x * y / 2 : ℝ) : ℂ)) *
          ⟪SymmetricFock.weylOp ((y : ℂ) • f₁) Φ,
            SymmetricFock.weylOp ((x : ℂ) • f₀) Ψ⟫_ℂ := funext (hrew y)
    rw [hxy, hx_deriv y]
  have hleft_deriv : ∀ χ : SymmetricFock.SymFock ℂ,
      HasDerivAt (fun y : ℝ ↦ ⟪SymmetricFock.weylOp ((y : ℂ) • f₁) Φ, χ⟫_ℂ)
        ⟪SymmetricFock.antiFieldOp f₁ ⟨Φ, hΦ⟩, χ⟫_ℂ 0 := fun χ ↦ by
    have h2 : HasDerivAt (fun y : ℝ ↦ ⟪χ, SymmetricFock.weylOp ((y : ℂ) • f₁) Φ⟫_ℂ)
        ⟪χ, SymmetricFock.antiFieldOp f₁ ⟨Φ, hΦ⟩⟫_ℂ 0 := by
      simpa only [Complex.ofReal_zero, zero_smul, SymmetricFock.weylOp_zero,
        LinearIsometryEquiv.coe_refl, id_eq] using hasDerivAt_inner_weylOp_line f₁ χ hΦ 0
    have h3 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt 0 h2
    convert h3 using 1
    · funext y; exact (inner_conj_symm _ _).symm
    · exact (inner_conj_symm _ _).symm
  have ht1 : HasDerivAt (fun y : ℝ ↦
      Complex.I * (((γ - 1) * y / 2 : ℝ) : ℂ) * ⟪SymmetricFock.weylOp ((y : ℂ) • f₁) Φ, Ψ⟫_ℂ)
      (Complex.I * (((γ - 1) / 2 : ℝ) : ℂ) * ⟪Φ, Ψ⟫_ℂ) 0 := by
    have hc : HasDerivAt (fun y : ℝ ↦ Complex.I * (((γ - 1) * y / 2 : ℝ) : ℂ))
        (Complex.I * (((γ - 1) / 2 : ℝ) : ℂ)) 0 := by
      convert hofReal.const_mul (Complex.I * (((γ - 1) / 2 : ℝ) : ℂ)) using 1
      · funext y; push_cast; ring
      · rw [mul_one]
    convert hc.mul (hleft_deriv Ψ) using 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_div, zero_smul,
      SymmetricFock.weylOp_zero, LinearIsometryEquiv.coe_refl, id_eq, add_zero]
  have ht2 : HasDerivAt (fun y : ℝ ↦
      Complex.I * ⟪SymmetricFock.weylOp ((y : ℂ) • f₁) Φ,
        qHat ⟨Ψ, qHat_domain.symm ▸ hΨ_ns⟩⟫_ℂ)
      ⟪pHat ⟨Φ, pHat_domain.symm ▸ hΦ⟩, qHat ⟨Ψ, qHat_domain.symm ▸ hΨ_ns⟩⟫_ℂ 0 := by
    convert (hleft_deriv (qHat ⟨Ψ, qHat_domain.symm ▸ hΨ_ns⟩)).const_mul Complex.I using 1
    dsimp only [f₁]
    rw [antiFieldOp_neg_one_div_sqrt_two hΦ, inner_smul_left, starRingEnd_apply, Complex.star_def,
      Complex.conj_I, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have hderiv_y := (ht1.sub ht2).deriv
  change deriv (fun y : ℝ ↦
      Complex.I * (((γ - 1) * y / 2 : ℝ) : ℂ) * ⟪SymmetricFock.weylOp ((y : ℂ) • f₁) Φ, Ψ⟫_ℂ -
        Complex.I * ⟪SymmetricFock.weylOp ((y : ℂ) • f₁) Φ,
          qHat ⟨Ψ, qHat_domain.symm ▸ hΨ_ns⟩⟫_ℂ) 0 = _ at hderiv_y
  rw [hfun_y, hderiv_y]
  have hI_val : Complex.I * ⟪Φ, Ψ⟫_ℂ =
      ⟪qHat ⟨Φ, qHat_domain.symm ▸ hΦ⟩, pHat ⟨Ψ, pHat_domain.symm ▸ hΨ_ns⟩⟫_ℂ -
        ⟪pHat ⟨Φ, pHat_domain.symm ▸ hΦ⟩, qHat ⟨Ψ, qHat_domain.symm ▸ hΨ_ns⟩⟫_ℂ := by
    rw [qHat_isSymmetric ⟨Φ, qHat_domain.symm ▸ hΦ⟩ ⟨pHat ⟨Ψ, pHat_domain.symm ▸ hΨ_ns⟩,
        pHat_mem_qHat_domain hΨ⟩,
      pHat_isSymmetric ⟨Φ, pHat_domain.symm ▸ hΦ⟩ ⟨qHat ⟨Ψ, qHat_domain.symm ▸ hΨ_ns⟩,
        qHat_mem_pHat_domain hΨ⟩,
      ← inner_sub_right, qHat_pHat_comm hΨ, inner_smul_right]
  push_cast
  linear_combination ((1 - γ) / 2 : ℂ) * hI_val

/-- Explicit counterexample on `Φ = Ψ = fockKet 0` refuting the swapped ordering sign in
`submission.tex:276, 286` for every `γ ≠ 0`: `weylOrdering_mixed_deriv` equals `-(γ * i) / 2`,
whereas `((1 + γ) / 2) ⟨q̂ |0⟩, p̂ |0⟩⟩ + ((1 - γ) / 2) ⟨p̂ |0⟩, q̂ |0⟩⟩` equals `(γ * i) / 2`
(`README.md#formalization-notes §2`). -/
theorem weylOrdering_mixed_deriv_ne_source_claim {γ : ℝ} (hγ : γ ≠ 0) :
    -(deriv (fun y : ℝ ↦ deriv (fun x : ℝ ↦
        Complex.exp (Complex.I * ((γ * x * y / 2 : ℝ) : ℂ)) *
          ⟪fockKet 0, SymmetricFock.weylOp (weylVec x y) (fockKet 0)⟫_ℂ) 0) 0) ≠
      (((1 + γ) / 2 : ℝ) : ℂ) *
          ⟪qHat ⟨fockKet 0, qHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain 0⟩,
            pHat ⟨fockKet 0, pHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain 0⟩⟫_ℂ +
        (((1 - γ) / 2 : ℝ) : ℂ) *
          ⟪pHat ⟨fockKet 0, pHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain 0⟩,
            qHat ⟨fockKet 0, qHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain 0⟩⟫_ℂ := by
  rw [weylOrdering_mixed_deriv γ (fockKet_mem_numberOpSqrt_domain 0)
    (fockKet_mem_numberOp_domain 0)]
  have hqp :
      ⟪qHat ⟨fockKet 0, qHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain 0⟩,
          pHat ⟨fockKet 0, pHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain 0⟩⟫_ℂ =
        Complex.I / 2 := by
    rw [qHat_fockKet_zero, pHat_fockKet_zero, inner_smul_left, inner_smul_right, inner_fockKet]
    simp only [↓reduceIte, mul_one, map_inv₀, Complex.conj_ofReal]
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
    have hs2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
    field_simp [hs2_ne]; rw [hs2]
  have hpq :
      ⟪pHat ⟨fockKet 0, pHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain 0⟩,
          qHat ⟨fockKet 0, qHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain 0⟩⟫_ℂ =
        -Complex.I / 2 := by
    rw [← inner_conj_symm, hqp, map_div₀, Complex.conj_I, map_ofNat, neg_div]
  have hL :
      (((1 - γ) / 2 : ℝ) : ℂ) * ⟪qHat ⟨fockKet 0, qHat_domain.symm ▸
            fockKet_mem_numberOpSqrt_domain 0⟩,
          pHat ⟨fockKet 0, pHat_domain.symm ▸
            SymmetricFock.numberOp_domain_le_numberOpSqrt_domain
              (fockKet_mem_numberOp_domain 0)⟩⟫_ℂ +
        (((1 + γ) / 2 : ℝ) : ℂ) * ⟪pHat ⟨fockKet 0, pHat_domain.symm ▸
            fockKet_mem_numberOpSqrt_domain 0⟩,
          qHat ⟨fockKet 0, qHat_domain.symm ▸
            SymmetricFock.numberOp_domain_le_numberOpSqrt_domain
              (fockKet_mem_numberOp_domain 0)⟩⟫_ℂ =
      (((1 - γ) / 2 : ℝ) : ℂ) * (Complex.I / 2) +
        (((1 + γ) / 2 : ℝ) : ℂ) * (-Complex.I / 2) := by
    rw [hqp, hpq]
  rw [hL, hqp, hpq]
  intro heq
  have hdiff : (γ : ℂ) * Complex.I = 0 := by push_cast at heq; linear_combination -heq
  have him := congrArg Complex.im hdiff
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.zero_im] at him
  exact hγ him

end Papers.arxiv_2411_14043
