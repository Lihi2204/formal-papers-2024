module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vilma D'Souza, Shantha Kumari Kurumujji,
   Arjun K. Rathie, "On the Distributions of Product and Quotient of two Independent
   $\hat{I}$-function variates", arXiv:2407.14554, https://arxiv.org/abs/2407.14554. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2407_14554.ProductQuotient
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Section 5 Corollaries and Exponential Non-Vacuity Instantiation (`arXiv:2407.14554`)

This module formalizes Section 5 of D'Souza, Kurumujji, and Rathie (`arXiv:2407.14554v1`):

1. **Corollary 1 (`\label{productrv1H}`, `\label{quotientrv1H}`, eqs. `(39)`–`(40)`)**:
   specialization of Theorems 1 and 2 when all exponents $A_j = B_j = A'_j = B'_j = 1$, reducing the
   product and quotient probability density functions to Fox's $H$-function (`foxH_product_pdf`
   and `foxH_quotient_pdf`).
2. **Corollary 2 (`\label{quotientrvcor2}`, eq. `(44)`)**: specialization of Theorem 2 to two
   independent $\hat{I}$-function variates sharing the same parameter bundle $P$ and scale
   $\sigma = \mu = r > 0$, $z_1 = z_2 = z > 0$, simplifying the quotient density via identities
   `(10)` and `(11)` to
   $$g(y) = r y^{-s_2 - 1} \phi(s_1) \phi(s_2)
     \hat{I}\!\left[y^r \;\middle|\; \text{selfQuotParams } P\, r\, s_1\, s_2\right]$$
   (`self_quotient_hatIPDF`), together with its Mathai–Saxena (1969) Fox $H$-function specialization
   (`self_quotient_foxH_pdf`).
3. **Intended-domain non-vacuity**: explicit realization of the Exponential distribution
   (`ProbabilityTheory.gammaMeasure 1 λ` for $\lambda > 0$) as an $\hat{I}$-function variate
   (`expParams`), proving jointly that all hypotheses of Theorems 1 and 2 hold simultaneously on
   independent Exponential random variables (`exp_prod_and_quot_nonvacuous`).
-/

@[expose] public section

namespace Papers.arxiv_2407_14554

open Complex MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

section Corollaries

/-! ### Corollary 1: Fox $H$-Function Product and Quotient Distributions (Eqs. `(39)`–`(40)`) -/

/-- `prodParams` preserves the Fox $H$-function condition `IsFoxH`. -/
theorem IsFoxH.prodParams {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    {P₁ : RathieParams p₁ q₁ m₁ n₁} {P₂ : RathieParams p₂ q₂ m₂ n₂}
    (hP₁ : P₁.IsFoxH) (hP₂ : P₂.IsFoxH)
    {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (s₁ s₂ : ℝ) :
    (P₁.prodParams P₂ hσ hμ s₁ s₂).IsFoxH :=
  (hP₁.shift _ |>.scaleDiv _).concat (hP₂.shift _ |>.scaleDiv _)

/-- `quotParams` preserves the Fox $H$-function condition `IsFoxH`. -/
theorem IsFoxH.quotParams {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    {P₁ : RathieParams p₁ q₁ m₁ n₁} {P₂ : RathieParams p₂ q₂ m₂ n₂}
    (hP₁ : P₁.IsFoxH) (hP₂ : P₂.IsFoxH)
    {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (s₁ s₂ : ℝ) :
    (P₁.quotParams P₂ hσ hμ s₁ s₂).IsFoxH :=
  (hP₁.shift _ |>.scaleDiv _).concat ((hP₂.shift _ |>.reflect).scaleDiv _)

/-- **Corollary 1, Part 1 (`\label{productrv1H}`, eq. `(39)`)**: when $X_1$ and $X_2$ are
independent Fox $H$-function variates (`IsFoxH`), the product $Y = X_1 X_2$ has Fox $H$-function
density `foxHFunction (P₁.prodParams P₂ hσ hμ s₁ s₂)`. -/
theorem foxH_product_pdf {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {X₁ X₂ : Ω → ℝ} (hIndep : IndepFun X₁ X₂ ℙ)
    {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    {P₁ : RathieParams p₁ q₁ m₁ n₁} {P₂ : RathieParams p₂ q₂ m₂ n₂}
    (hP₁ : P₁.IsFoxH) (hP₂ : P₂.IsFoxH)
    (hdelta₁ : 0 < P₁.delta) (hdelta₂ : 0 < P₂.delta)
    {c₁ c₂ σ μ z₁ z₂ s₁ s₂ c₀ c_prod : ℝ}
    (hc₁ : P₁.IsValidAbscissa c₁) (hc₂ : P₂.IsValidAbscissa c₂)
    (hσ : 0 < σ) (hμ : 0 < μ) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hX₁ : IsHatIDistributed ℙ X₁ P₁ c₁ σ z₁ s₁)
    (hX₂ : IsHatIDistributed ℙ X₂ P₂ c₂ μ z₂ s₂)
    (hc₀₁ : (P₁.scaleDiv hσ).IsValidAbscissa (s₁ - 1 + c₀))
    (hc₀₂ : (P₂.scaleDiv hμ).IsValidAbscissa (s₂ - 1 + c₀))
    (hc_prod : (P₁.prodParams P₂ hσ hμ s₁ s₂).IsValidAbscissa c_prod)
    (hs_prod : ((P₁.prodParams P₂ hσ hμ s₁ s₂).scaleDiv (mul_pos hμ hσ)).IsValidAbscissa
      (c₀ - 1))
    (hreal_prod : ∀ y : ℝ, 0 < y →
      (((σ * μ / y : ℝ) : ℂ) * hatIPhi P₁ σ s₁ * hatIPhi P₂ μ s₂ *
        foxHFunction (P₁.prodParams P₂ hσ hμ s₁ s₂) c_prod
          (z₁ ^ μ * z₂ ^ σ * y ^ (μ * σ))).im = 0)
    (hconv_cont : ContinuousOn (hatIMulConv P₁ P₂ c₁ c₂ σ μ z₁ z₂ s₁ s₂) (Ioi 0)) :
    HasPDF (X₁ * X₂) ℙ volume ∧
      pdf (X₁ * X₂) ℙ volume =ᵐ[volume]
        fun y : ℝ ↦
          ENNReal.ofReal (if 0 < y then
            (((σ * μ / y : ℝ) : ℂ) * hatIPhi P₁ σ s₁ * hatIPhi P₂ μ s₂ *
              foxHFunction (P₁.prodParams P₂ hσ hμ s₁ s₂) c_prod
                (z₁ ^ μ * z₂ ^ σ * y ^ (μ * σ))).re
          else 0) := by
  have hP_prod := IsFoxH.prodParams hP₁ hP₂ hσ hμ s₁ s₂
  have hreal' : ∀ y : ℝ, 0 < y →
      (((σ * μ / y : ℝ) : ℂ) * hatIPhi P₁ σ s₁ * hatIPhi P₂ μ s₂ *
        hatIFunction (P₁.prodParams P₂ hσ hμ s₁ s₂) c_prod
          (z₁ ^ μ * z₂ ^ σ * y ^ (μ * σ))).im = 0 := by
    intro y hy
    rw [← foxHFunction_eq_hatIFunction hP_prod]
    exact hreal_prod y hy
  obtain ⟨hpdf, hae⟩ := pdf_mul_eq_hatIPDF hIndep hP₁.isHatI hP₂.isHatI hdelta₁ hdelta₂
    hc₁ hc₂ hσ hμ hz₁ hz₂ hX₁ hX₂ hc₀₁ hc₀₂ hc_prod hs_prod hreal' hconv_cont
  refine ⟨hpdf, hae.trans (Filter.Eventually.of_forall fun y ↦ ?_)⟩
  by_cases hy : 0 < y
  · simp only [hy, ↓reduceIte, foxHFunction_eq_hatIFunction hP_prod]
  · simp [hy]

/-- **Corollary 1, Part 2 (`\label{quotientrv1H}`, eq. `(40)`)**: when $X_1$ and $X_2$ are
independent Fox $H$-function variates (`IsFoxH`), the quotient $Y = X_1 / X_2$ has Fox $H$-function
density `foxHFunction (P₁.quotParams P₂ hσ hμ s₁ s₂)`. -/
theorem foxH_quotient_pdf {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {X₁ X₂ : Ω → ℝ} (hIndep : IndepFun X₁ X₂ ℙ)
    {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    {P₁ : RathieParams p₁ q₁ m₁ n₁} {P₂ : RathieParams p₂ q₂ m₂ n₂}
    (hP₁ : P₁.IsFoxH) (hP₂ : P₂.IsFoxH)
    (hdelta₁ : 0 < P₁.delta) (hdelta₂ : 0 < P₂.delta)
    {c₁ c₂ σ μ z₁ z₂ s₁ s₂ c₀ c_quot : ℝ}
    (hc₁ : P₁.IsValidAbscissa c₁) (hc₂ : P₂.IsValidAbscissa c₂)
    (hσ : 0 < σ) (hμ : 0 < μ) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hX₁ : IsHatIDistributed ℙ X₁ P₁ c₁ σ z₁ s₁)
    (hX₂ : IsHatIDistributed ℙ X₂ P₂ c₂ μ z₂ s₂)
    (hc₀₁ : (P₁.scaleDiv hσ).IsValidAbscissa (s₁ - 1 + c₀))
    (hc₀₂ : (P₂.reflect.scaleDiv hμ).IsValidAbscissa (-s₂ - 1 + c₀))
    (hc_quot : (P₁.quotParams P₂ hσ hμ s₁ s₂).IsValidAbscissa c_quot)
    (hs_quot : ((P₁.quotParams P₂ hσ hμ s₁ s₂).scaleDiv (mul_pos hμ hσ)).IsValidAbscissa
      (c₀ - 1))
    (hreal_quot : ∀ y : ℝ, 0 < y →
      (((σ * μ / y : ℝ) : ℂ) * hatIPhi P₁ σ s₁ * hatIPhi P₂ μ s₂ *
        foxHFunction (P₁.quotParams P₂ hσ hμ s₁ s₂) c_quot
          (z₁ ^ μ * z₂ ^ (-σ) * y ^ (μ * σ))).im = 0)
    (hconv_cont : ContinuousOn (hatIMulConv P₁ P₂.reflect c₁ (-c₂) σ μ z₁ z₂⁻¹ s₁ (-s₂)) (Ioi 0)) :
    HasPDF (X₁ / X₂) ℙ volume ∧
      pdf (X₁ / X₂) ℙ volume =ᵐ[volume]
        fun y : ℝ ↦
          ENNReal.ofReal (if 0 < y then
            (((σ * μ / y : ℝ) : ℂ) * hatIPhi P₁ σ s₁ * hatIPhi P₂ μ s₂ *
              foxHFunction (P₁.quotParams P₂ hσ hμ s₁ s₂) c_quot
                (z₁ ^ μ * z₂ ^ (-σ) * y ^ (μ * σ))).re
          else 0) := by
  have hP_quot := IsFoxH.quotParams hP₁ hP₂ hσ hμ s₁ s₂
  have hreal' : ∀ y : ℝ, 0 < y →
      (((σ * μ / y : ℝ) : ℂ) * hatIPhi P₁ σ s₁ * hatIPhi P₂ μ s₂ *
        hatIFunction (P₁.quotParams P₂ hσ hμ s₁ s₂) c_quot
          (z₁ ^ μ * z₂ ^ (-σ) * y ^ (μ * σ))).im = 0 := by
    intro y hy
    rw [← foxHFunction_eq_hatIFunction hP_quot]
    exact hreal_quot y hy
  obtain ⟨hpdf, hae⟩ := pdf_div_eq_hatIPDF hIndep hP₁.isHatI hP₂.isHatI hdelta₁ hdelta₂
    hc₁ hc₂ hσ hμ hz₁ hz₂ hX₁ hX₂ hc₀₁ hc₀₂ hc_quot hs_quot hreal' hconv_cont
  refine ⟨hpdf, hae.trans (Filter.Eventually.of_forall fun y ↦ ?_)⟩
  by_cases hy : 0 < y
  · simp only [hy, ↓reduceIte, foxHFunction_eq_hatIFunction hP_quot]
  · simp [hy]

/-! ### Corollary 2: Quotient of Equal-Parameter $\hat{I}$-Function Variates (Eq. `(44)`) -/

/-- Swapping the two concatenated parameter blocks leaves `hatIKernel` unchanged (matching the
block ordering written in eq. `(44)` of `arXiv:2407.14554`). -/
private lemma hatIKernel_concat_comm {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    (Q₁ : RathieParams p₁ q₁ m₁ n₁) (Q₂ : RathieParams p₂ q₂ m₂ n₂) (u : ℂ) :
    hatIKernel (Q₁.concat Q₂) u = hatIKernel (Q₂.concat Q₁) u := by
  rw [← neg_neg u, hatIKernel_concat_neg Q₁ Q₂ (-u), hatIKernel_concat_neg Q₂ Q₁ (-u), mul_comm]

/-- Swapping the two concatenated parameter blocks leaves `hatIFunction` unchanged. -/
private lemma hatIFunction_concat_comm {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    (Q₁ : RathieParams p₁ q₁ m₁ n₁) (Q₂ : RathieParams p₂ q₂ m₂ n₂) (c x : ℝ) :
    hatIFunction (Q₁.concat Q₂) c x = hatIFunction (Q₂.concat Q₁) c x := by
  simp only [hatIFunction_apply, mellinInv, hatIKernel_concat_comm]

/-- Parameter-bundle identity linking `(P.selfQuotParams r s₁ s₂).shift ((-s₂ / r : ℝ) : ℂ)` to
`(P.quotParams P hr hr s₁ s₂).scaleDiv hr`. -/
theorem selfQuotParams_shift_eq_quotParams_scaleDiv {p q m n : ℕ} (P : RathieParams p q m n)
    {r : ℝ} (hr : 0 < r) (s₁ s₂ : ℝ) :
    (P.selfQuotParams r s₁ s₂).shift (((-s₂ / r : ℝ) : ℂ)) =
      (P.quotParams P hr hr s₁ s₂).scaleDiv hr := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
  dsimp only [RathieParams.selfQuotParams, RathieParams.quotParams, RathieParams.concat]
  simp only [RathieParams.shift, RathieParams.scaleDiv, RathieParams.mk.injEq]
  refine ⟨?_, ?_, rfl, ?_, ?_, rfl⟩
  · ext j
    rcases RathieParams.blockSplitEquiv P.hn P.hm j with i | k
    · dsimp only [Sum.elim_inl]; push_cast; field_simp [hr_c]; ring
    · dsimp only [Sum.elim_inr, RathieParams.reflect]; push_cast; field_simp [hr_c]; ring
  · ext j
    rcases RathieParams.blockSplitEquiv P.hn P.hm j with i | k
    · dsimp only [Sum.elim_inl]
      change P.e i = P.e i / r⁻¹ / r
      rw [div_inv_eq_mul, mul_div_cancel_right₀ _ hr_ne]
    · dsimp only [Sum.elim_inr, RathieParams.reflect]
      change P.f k = P.f k / r⁻¹ / r
      rw [div_inv_eq_mul, mul_div_cancel_right₀ _ hr_ne]
  · ext j
    rcases RathieParams.blockSplitEquiv P.hm P.hn j with i | k
    · dsimp only [Sum.elim_inl]; push_cast; field_simp [hr_c]; ring
    · dsimp only [Sum.elim_inr, RathieParams.reflect]; push_cast; field_simp [hr_c]; ring
  · ext j
    rcases RathieParams.blockSplitEquiv P.hm P.hn j with i | k
    · dsimp only [Sum.elim_inl]
      change P.f i = P.f i / r⁻¹ / r
      rw [div_inv_eq_mul, mul_div_cancel_right₀ _ hr_ne]
    · dsimp only [Sum.elim_inr, RathieParams.reflect]
      change P.e k = P.e k / r⁻¹ / r
      rw [div_inv_eq_mul, mul_div_cancel_right₀ _ hr_ne]

/-- **Corollary 2 (`\label{quotientrvcor2}`, eq. `(44)`)**: if $X_1$ and $X_2$ are independent
$\hat{I}$-function variates sharing the parameter bundle $P$, scale $\sigma = \mu = r > 0$, and
argument $z_1 = z_2 = z > 0$ (with shape parameters $s_1, s_2$), then $Y = X_1 / X_2$ has
probability density function
$$g(y) = r y^{-s_2 - 1} \phi(s_1) \phi(s_2)
  \hat{I}\!\left[y^r \;\middle|\; \text{selfQuotParams } P\, r\, s_1\, s_2\right]$$
on $(0, \infty)$. -/
theorem self_quotient_hatIPDF {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ]
    {X₁ X₂ : Ω → ℝ} (hIndep : IndepFun X₁ X₂ ℙ)
    {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) (hdelta : 0 < P.delta)
    {c₁ c₂ r z s₁ s₂ c₀ c_self : ℝ}
    (hc₁ : P.IsValidAbscissa c₁) (hc₂ : P.IsValidAbscissa c₂)
    (hr : 0 < r) (hz : 0 < z)
    (hX₁ : IsHatIDistributed ℙ X₁ P c₁ r z s₁)
    (hX₂ : IsHatIDistributed ℙ X₂ P c₂ r z s₂)
    (hc₀₁ : (P.scaleDiv hr).IsValidAbscissa (s₁ - 1 + c₀))
    (hc₀₂ : (P.reflect.scaleDiv hr).IsValidAbscissa (-s₂ - 1 + c₀))
    (hc_self : (P.selfQuotParams r s₁ s₂).IsValidAbscissa c_self)
    (hs_quot : ((P.quotParams P hr hr s₁ s₂).scaleDiv (mul_pos hr hr)).IsValidAbscissa
      (c₀ - 1))
    (hreal_self : ∀ y : ℝ, 0 < y →
      (((r : ℂ) * ((y ^ (-s₂ - 1 : ℝ) : ℝ) : ℂ)) * hatIPhi P r s₁ * hatIPhi P r s₂ *
        hatIFunction (P.selfQuotParams r s₁ s₂) c_self (y ^ r)).im = 0)
    (hconv_cont : ContinuousOn (hatIMulConv P P.reflect c₁ (-c₂) r r z z⁻¹ s₁ (-s₂)) (Ioi 0)) :
    HasPDF (X₁ / X₂) ℙ volume ∧
      pdf (X₁ / X₂) ℙ volume =ᵐ[volume]
        fun y : ℝ ↦
          ENNReal.ofReal (if 0 < y then
            (((r : ℂ) * ((y ^ (-s₂ - 1 : ℝ) : ℝ) : ℂ)) * hatIPhi P r s₁ * hatIPhi P r s₂ *
              hatIFunction (P.selfQuotParams r s₁ s₂) c_self (y ^ r)).re
          else 0) := by
  let c_quot : ℝ := (c_self + s₂ / r) / r
  have hr_ne : r ≠ 0 := hr.ne'
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
  have hshift_eq := selfQuotParams_shift_eq_quotParams_scaleDiv P hr s₁ s₂
  have hc_quot : (P.quotParams P hr hr s₁ s₂).IsValidAbscissa c_quot := by
    let Q := P.quotParams P hr hr s₁ s₂
    let S := P.selfQuotParams r s₁ s₂
    obtain ⟨h1, h2, h3, h4⟩ := hc_self
    have heq_a : ∀ j, (S.shift (((-s₂ / r : ℝ) : ℂ))).a j = (Q.scaleDiv hr).a j := fun j ↦ by
      rw [hshift_eq]
    have heq_b : ∀ j, (S.shift (((-s₂ / r : ℝ) : ℂ))).b j = (Q.scaleDiv hr).b j := fun j ↦ by
      rw [hshift_eq]
    have heq_e : ∀ j, (S.shift (((-s₂ / r : ℝ) : ℂ))).e j = (Q.scaleDiv hr).e j := fun j ↦ by
      rw [hshift_eq]
    have heq_f : ∀ j, (S.shift (((-s₂ / r : ℝ) : ℂ))).f j = (Q.scaleDiv hr).f j := fun j ↦ by
      rw [hshift_eq]
    have heq_A : ∀ j, (S.shift (((-s₂ / r : ℝ) : ℂ))).A j = (Q.scaleDiv hr).A j := fun j ↦ by
      rw [hshift_eq]
    have heq_B : ∀ j, (S.shift (((-s₂ / r : ℝ) : ℂ))).B j = (Q.scaleDiv hr).B j := fun j ↦ by
      rw [hshift_eq]
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hbj : -((S.b j).re) / S.f j < c_self := h1 j hj
      have hb_id : (Q.b j).re = (S.b j).re - (s₂ / r) * S.f j := by
        have h := congr_arg Complex.re (heq_b j)
        simp only [RathieParams.shift, RathieParams.scaleDiv, Complex.add_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, neg_div] at h
        linarith
      have hf_id : S.f j = Q.f j / r := heq_f j
      change -((Q.b j).re) / Q.f j < c_quot
      dsimp only [c_quot]
      rw [div_lt_div_iff₀ (Q.hf j) hr, neg_mul]
      have hmul : -((S.b j).re) < c_self * S.f j := (div_lt_iff₀ (S.hf j)).mp hbj
      have hQf : Q.f j = S.f j * r := by field_simp [hr_ne] at hf_id; linarith
      rw [hQf, hb_id]
      nlinarith [S.hf j]
    · have haj : c_self < (1 - (S.a j).re) / S.e j := h2 j hj
      have ha_id : (Q.a j).re = (S.a j).re - (s₂ / r) * S.e j := by
        have h := congr_arg Complex.re (heq_a j)
        simp only [RathieParams.shift, RathieParams.scaleDiv, Complex.add_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, neg_div] at h
        linarith
      have he_id : S.e j = Q.e j / r := heq_e j
      change c_quot < (1 - (Q.a j).re) / Q.e j
      dsimp only [c_quot]
      rw [div_lt_div_iff₀ hr (Q.he j)]
      have hmul : c_self * S.e j < 1 - (S.a j).re := (lt_div_iff₀ (S.he j)).mp haj
      have hQe : Q.e j = S.e j * r := by field_simp [hr_ne] at he_id; linarith
      rw [hQe, ha_id]
      nlinarith [S.he j]
    · rcases h3 j hj with hB1 | hbj
      · exact Or.inl hB1
      · refine Or.inr ?_
        have hbj' : c_self < (1 - (S.b j).re) / S.f j := hbj
        have hb_id : (Q.b j).re = (S.b j).re - (s₂ / r) * S.f j := by
          have h := congr_arg Complex.re (heq_b j)
          simp only [RathieParams.shift, RathieParams.scaleDiv, Complex.add_re,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, neg_div] at h
          linarith
        have hf_id : S.f j = Q.f j / r := heq_f j
        change c_quot < (1 - (Q.b j).re) / Q.f j
        dsimp only [c_quot]
        rw [div_lt_div_iff₀ hr (Q.hf j)]
        have hmul : c_self * S.f j < 1 - (S.b j).re := (lt_div_iff₀ (S.hf j)).mp hbj'
        have hQf : Q.f j = S.f j * r := by field_simp [hr_ne] at hf_id; linarith
        rw [hQf, hb_id]
        nlinarith [S.hf j]
    · rcases h4 j hj with hA1 | haj
      · exact Or.inl hA1
      · refine Or.inr ?_
        have haj' : -((S.a j).re) / S.e j < c_self := haj
        have ha_id : (Q.a j).re = (S.a j).re - (s₂ / r) * S.e j := by
          have h := congr_arg Complex.re (heq_a j)
          simp only [RathieParams.shift, RathieParams.scaleDiv, Complex.add_re,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, neg_div] at h
          linarith
        have he_id : S.e j = Q.e j / r := heq_e j
        change -((Q.a j).re) / Q.e j < c_quot
        dsimp only [c_quot]
        rw [div_lt_div_iff₀ (Q.he j) hr, neg_mul]
        have hmul : -((S.a j).re) < c_self * S.e j := (div_lt_iff₀ (S.he j)).mp haj'
        have hQe : Q.e j = S.e j * r := by field_simp [hr_ne] at he_id; linarith
        rw [hQe, ha_id]
        nlinarith [S.he j]
  have hreduce : ∀ y : ℝ, 0 < y →
      (((r * r / y : ℝ) : ℂ) * hatIPhi P r s₁ * hatIPhi P r s₂ *
        hatIFunction (P.quotParams P hr hr s₁ s₂) c_quot
          (z ^ r * z ^ (-r) * y ^ (r * r))) =
      (((r : ℂ) * ((y ^ (-s₂ - 1 : ℝ) : ℝ) : ℂ)) * hatIPhi P r s₁ * hatIPhi P r s₂ *
        hatIFunction (P.selfQuotParams r s₁ s₂) c_self (y ^ r)) := by
    intro y hy
    have hz_cancel : z ^ r * z ^ (-r) * y ^ (r * r) = (y ^ r) ^ r := by
      rw [← Real.rpow_add hz, add_neg_cancel, Real.rpow_zero, one_mul,
        ← Real.rpow_mul hy.le]
    have hyr_pos : 0 < y ^ r := Real.rpow_pos_of_pos hy r
    rw [hz_cancel, hatIFunction_rpow (P.quotParams P hr hr s₁ s₂) c_quot hr hyr_pos]
    have h_absc_eq : c_quot * r = c_self - (-s₂ / r) := by
      dsimp only [c_quot]
      field_simp [hr_ne]
      ring
    rw [h_absc_eq, ← hshift_eq,
      ← rpow_mul_hatIFunction (P.selfQuotParams r s₁ s₂) c_self (-s₂ / r) hyr_pos]
    have hy_pow : ((y ^ (-s₂ - 1 : ℝ) : ℝ) : ℂ) =
        ((y⁻¹ : ℝ) : ℂ) * (((y ^ r) ^ (-s₂ / r) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [← Real.rpow_neg_one y, ← Real.rpow_mul hy.le, ← Real.rpow_add hy]
      congr 1
      field_simp [hr_ne]
      ring
    rw [hy_pow]
    push_cast
    field_simp [hr_c]
  have hreal_quot : ∀ y : ℝ, 0 < y →
      (((r * r / y : ℝ) : ℂ) * hatIPhi P r s₁ * hatIPhi P r s₂ *
        hatIFunction (P.quotParams P hr hr s₁ s₂) c_quot
          (z ^ r * z ^ (-r) * y ^ (r * r))).im = 0 := by
    intro y hy
    rw [hreduce y hy]
    exact hreal_self y hy
  obtain ⟨hpdf, hae⟩ := pdf_div_eq_hatIPDF hIndep hP hP hdelta hdelta hc₁ hc₂ hr hr hz hz hX₁ hX₂
    hc₀₁ hc₀₂ hc_quot hs_quot hreal_quot hconv_cont
  refine ⟨hpdf, hae.trans (Filter.Eventually.of_forall fun y ↦ ?_)⟩
  by_cases hy : 0 < y
  · simp only [hy, ↓reduceIte, hreduce y hy]
  · simp [hy]

/-- **Corollary 2 (Mathai–Saxena Fox $H$-function specialization, `main.tex` line 373)**: when
$P$ satisfies `IsFoxH`, `self_quotient_hatIPDF` specializes to Fox's $H$-function
`foxHFunction (P.selfQuotParams r s₁ s₂)`. -/
theorem self_quotient_foxH_pdf {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ]
    {X₁ X₂ : Ω → ℝ} (hIndep : IndepFun X₁ X₂ ℙ)
    {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsFoxH) (hdelta : 0 < P.delta)
    {c₁ c₂ r z s₁ s₂ c₀ c_self : ℝ}
    (hc₁ : P.IsValidAbscissa c₁) (hc₂ : P.IsValidAbscissa c₂)
    (hr : 0 < r) (hz : 0 < z)
    (hX₁ : IsHatIDistributed ℙ X₁ P c₁ r z s₁)
    (hX₂ : IsHatIDistributed ℙ X₂ P c₂ r z s₂)
    (hc₀₁ : (P.scaleDiv hr).IsValidAbscissa (s₁ - 1 + c₀))
    (hc₀₂ : (P.reflect.scaleDiv hr).IsValidAbscissa (-s₂ - 1 + c₀))
    (hc_self : (P.selfQuotParams r s₁ s₂).IsValidAbscissa c_self)
    (hs_quot : ((P.quotParams P hr hr s₁ s₂).scaleDiv (mul_pos hr hr)).IsValidAbscissa
      (c₀ - 1))
    (hreal_self : ∀ y : ℝ, 0 < y →
      (((r : ℂ) * ((y ^ (-s₂ - 1 : ℝ) : ℝ) : ℂ)) * hatIPhi P r s₁ * hatIPhi P r s₂ *
        foxHFunction (P.selfQuotParams r s₁ s₂) c_self (y ^ r)).im = 0)
    (hconv_cont : ContinuousOn (hatIMulConv P P.reflect c₁ (-c₂) r r z z⁻¹ s₁ (-s₂)) (Ioi 0)) :
    HasPDF (X₁ / X₂) ℙ volume ∧
      pdf (X₁ / X₂) ℙ volume =ᵐ[volume]
        fun y : ℝ ↦
          ENNReal.ofReal (if 0 < y then
            (((r : ℂ) * ((y ^ (-s₂ - 1 : ℝ) : ℝ) : ℂ)) * hatIPhi P r s₁ * hatIPhi P r s₂ *
              foxHFunction (P.selfQuotParams r s₁ s₂) c_self (y ^ r)).re
          else 0) := by
  have hP_self : (P.selfQuotParams r s₁ s₂).IsFoxH := (hP.shift _).concat hP.reflect
  have hreal' : ∀ y : ℝ, 0 < y →
      (((r : ℂ) * ((y ^ (-s₂ - 1 : ℝ) : ℝ) : ℂ)) * hatIPhi P r s₁ * hatIPhi P r s₂ *
        hatIFunction (P.selfQuotParams r s₁ s₂) c_self (y ^ r)).im = 0 := by
    intro y hy
    rw [← foxHFunction_eq_hatIFunction hP_self]
    exact hreal_self y hy
  obtain ⟨hpdf, hae⟩ := self_quotient_hatIPDF hIndep hP.isHatI hdelta hc₁ hc₂ hr hz hX₁ hX₂
    hc₀₁ hc₀₂ hc_self hs_quot hreal' hconv_cont
  refine ⟨hpdf, hae.trans (Filter.Eventually.of_forall fun y ↦ ?_)⟩
  by_cases hy : 0 < y
  · simp only [hy, ↓reduceIte, foxHFunction_eq_hatIFunction hP_self]
  · simp [hy]

end Corollaries

/-! ### Intended-Domain Non-Vacuity Instantiation: Exponential Distribution -/

section NonVacuity

/-- Canonical parameter bundle `expParams` with $(p, q, m, n) = (0, 1, 1, 0)$ and
$(b_1, f_1, B_1) = (0, 1, 1)$, realizing the exponential function
$$\hat{I}_{0,1}^{1,0}\!\left[u \;\middle|\; \begin{array}{c} - \\ (0, 1, 1) \end{array}\right]
  = \frac{1}{2\pi i}\int_{c - i\infty}^{c + i\infty} \Gamma(s) u^{-s}\,ds = e^{-u}$$
for $c > 0$ and $u > 0$. -/
def expParams : RathieParams 0 1 1 0 where
  hm := le_rfl
  hn := le_rfl
  a := Fin.elim0
  e := Fin.elim0
  A := Fin.elim0
  b := fun _ ↦ 0
  f := fun _ ↦ 1
  B := fun _ ↦ 1
  he := fun i ↦ Fin.elim0 i
  hf := fun _ ↦ zero_lt_one
  hA := fun i ↦ Fin.elim0 i
  hB := fun _ ↦ zero_lt_one

theorem expParams_isFoxH : expParams.IsFoxH :=
  ⟨fun i ↦ Fin.elim0 i, fun _ ↦ rfl⟩

theorem expParams_isHatI : expParams.IsHatI :=
  expParams_isFoxH.isHatI

theorem expParams_delta : expParams.delta = 1 := by
  rw [expParams.delta_eq_hatIDelta expParams_isHatI]
  simp [expParams]

theorem expParams_isValidAbscissa {c : ℝ} (hc : 0 < c) : expParams.IsValidAbscissa c := by
  refine ⟨fun j _ ↦ ?_, fun i _ ↦ Fin.elim0 i, fun j hj ↦ ?_, fun i _ ↦ Fin.elim0 i⟩
  · simpa [expParams] using hc
  · exact Or.inl rfl

theorem hatIKernel_expParams_neg (u : ℂ) :
    hatIKernel expParams (-u) = Complex.Gamma u := by
  rw [hatIKernel_neg]
  simp [expParams]

/-- Exact evaluation $\hat{I}_{0,1}^{1,0}[u \mid -; (0,1,1)] = e^{-u}$ for $c > 0$ and $u > 0$,
via Mellin inversion of the Gamma function (`Complex.mellinInv_Gamma`). -/
theorem hatIFunction_expParams {c : ℝ} (hc : 0 < c) {u : ℝ} (hu : 0 < u) :
    hatIFunction expParams c u = ((Real.exp (-u) : ℝ) : ℂ) := by
  rw [hatIFunction_apply]
  have hker : (fun s : ℂ ↦ hatIKernel expParams (-s)) = Complex.Gamma :=
    funext hatIKernel_expParams_neg
  rw [hker, Complex.mellinInv_Gamma hc hu]

theorem hatIPhi_expParams : hatIPhi expParams 1 1 = 1 := by
  rw [hatIPhi_eq_inv_hatIKernel_neg expParams_isHatI]
  simp [hatIKernel_expParams_neg]

theorem hatIPDFComplex_expParams {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) {x : ℝ} (hx : 0 < x) :
    hatIPDFComplex expParams c 1 lam 1 x = ((lam * Real.exp (-(lam * x)) : ℝ) : ℂ) := by
  simp only [hatIPDFComplex, hatIPhi_expParams, one_div, inv_one, Real.rpow_one, sub_self,
    Complex.ofReal_one, Complex.ofReal_zero, Complex.cpow_one, Complex.cpow_zero,
    one_mul, mul_one, hatIFunction_expParams hc (mul_pos hlam hx)]
  push_cast
  ring

/-- Almost everywhere on $\mathbb{R}$, `hatIPDF expParams c 1 lam 1` coincides with Mathlib's
canonical Gamma/Exponential density `ProbabilityTheory.gammaPDFReal 1 lam`. -/
theorem hatIPDF_expParams_ae_eq_gammaPDFReal {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    hatIPDF expParams c 1 lam 1 =ᵐ[volume] ProbabilityTheory.gammaPDFReal 1 lam := by
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hne] with x hx0
  by_cases hx : 0 < x
  · rw [hatIPDF_of_pos _ _ _ _ _ hx, hatIPDFComplex_expParams hc hlam hx, Complex.ofReal_re]
    simp [ProbabilityTheory.gammaPDFReal, not_lt.mpr hx.le]
  · have hxlt : x < 0 := lt_of_le_of_ne (not_lt.mp hx) hx0
    rw [hatIPDF_of_nonpos _ _ _ _ _ hxlt.le]
    simp [ProbabilityTheory.gammaPDFReal, hxlt]

/-- Every Exponential distribution `ProbabilityTheory.gammaMeasure 1 lam` ($\lambda > 0$) is a
genuine `IsHatIDistributed` variate with parameters `expParams`, $\sigma = 1$, $z = \lambda$,
and $s_1 = 1$. -/
theorem isHatIDistributed_gammaMeasure_one {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    IsHatIDistributed (ProbabilityTheory.gammaMeasure 1 lam) id expParams c 1 lam 1 where
  isHatI := expParams_isHatI
  valid_c := expParams_isValidAbscissa hc
  hasPDF := MeasureTheory.hasPDF_of_map_eq_withDensity (f := ProbabilityTheory.gammaPDF 1 lam)
    measurable_id.aemeasurable
    (by unfold ProbabilityTheory.gammaPDF; fun_prop)
    (by rw [Measure.map_id, ProbabilityTheory.gammaMeasure])
  pdf_ae := by
    have hpdf : pdf (id : ℝ → ℝ) (ProbabilityTheory.gammaMeasure 1 lam) volume =ᵐ[volume]
        ProbabilityTheory.gammaPDF 1 lam := by
      dsimp only [pdf]
      rw [Measure.map_id, ProbabilityTheory.gammaMeasure]
      exact Measure.rnDeriv_withDensity _ (by unfold ProbabilityTheory.gammaPDF; fun_prop)
    refine hpdf.trans ?_
    filter_upwards [hatIPDF_expParams_ae_eq_gammaPDFReal hc hlam] with x hx
    simp [ProbabilityTheory.gammaPDF, hx]
  complex_im_zero := fun x hx ↦ by
    rw [hatIPDFComplex_expParams hc hlam hx, Complex.ofReal_im]
  pdf_nonneg := fun x hx ↦ by
    rw [hatIPDF_of_pos _ _ _ _ _ hx, hatIPDFComplex_expParams hc hlam hx, Complex.ofReal_re]
    positivity

/-- When a Fox $H$-function parameter bundle `P` (`IsFoxH`) has real shift parameters
(`(P.a j).im = 0` and `(P.b j).im = 0`), the Mellin-Barnes contour integral `hatIFunction P c u`
is real-valued (`im = 0`) for every $u > 0$ along any vertical line $\mathrm{Re}(s) = c$. -/
theorem hatIFunction_im_eq_zero_of_foxH_real {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsFoxH) (ha : ∀ j : Fin p, (P.a j).im = 0) (hb : ∀ j : Fin q, (P.b j).im = 0)
    (c : ℝ) {u : ℝ} (hu : 0 < u) :
    (hatIFunction P c u).im = 0 := by
  simp only [hatIFunction_apply, mellinInv, real_smul, smul_eq_mul]
  have hker_conj : ∀ t : ℝ,
      starRingEnd ℂ (hatIKernel P (-((c : ℂ) + (t : ℂ) * Complex.I))) =
        hatIKernel P (-((c : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) := by
    intro t
    rw [hatIKernel_neg, hatIKernel_neg]
    simp only [hP.1, hP.2, gammaPow_one, map_div₀, map_mul, map_prod, ← Complex.Gamma_conj]
    congr 2
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1; apply Complex.ext <;> simp [hb j]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1; apply Complex.ext <;> simp [ha j]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1; apply Complex.ext <;> simp [hb j]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1; apply Complex.ext <;> simp [ha j]
  have hint_conj : starRingEnd ℂ
      (∫ t : ℝ, (u : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
        hatIKernel P (-((c : ℂ) + (t : ℂ) * Complex.I))) =
      ∫ t : ℝ, (u : ℂ) ^ (-((c : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) *
        hatIKernel P (-((c : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) := by
    rw [← integral_conj]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    rw [map_mul, hker_conj t, Complex.cpow_def_of_ne_zero hu_ne,
      Complex.cpow_def_of_ne_zero hu_ne, ← Complex.exp_conj, map_mul,
      ← Complex.ofReal_log hu.le, Complex.conj_ofReal]
    congr 3
    apply Complex.ext <;> simp
  rw [← Complex.conj_eq_iff_im, map_mul, Complex.conj_ofReal, hint_conj]
  congr 1
  exact integral_neg_eq_self (fun t : ℝ ↦
    (u : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) * hatIKernel P (-((c : ℂ) + (t : ℂ) * Complex.I)))
    volume

/-- Closed-form evaluation `hatIPDF expParams c 1 lam 1 x = lam * Real.exp (-(lam * x))`
for `c > 0`, `lam > 0`, and `x > 0`. -/
theorem hatIPDF_expParams_pos {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) {x : ℝ} (hx : 0 < x) :
    hatIPDF expParams c 1 lam 1 x = lam * Real.exp (-(lam * x)) := by
  rw [hatIPDF_of_pos expParams c 1 lam 1 hx, hatIPDFComplex_expParams hc hlam hx, Complex.ofReal_re]

/-- **Joint intended-domain non-vacuity of Theorems 1 and 2**: on the product probability space
`(ProbabilityTheory.gammaMeasure 1 lam₁).prod (ProbabilityTheory.gammaMeasure 1 lam₂)` ($\lambda_1,
\lambda_2 > 0$), the coordinate projections `Prod.fst` and `Prod.snd` are independent
$\hat{I}$-function variates (`IsHatIDistributed`), and **every single hypothesis** of Theorem 1
(`pdf_mul_eq_hatIPDF`) and Theorem 2 (`pdf_div_eq_hatIPDF`) holds simultaneously, yielding
non-trivial closed-form $\hat{I}$-function densities for both $X_1 X_2$ and $X_1 / X_2$. -/
theorem exp_prod_and_quot_nonvacuous {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    let ℙ := (ProbabilityTheory.gammaMeasure 1 lam₁).prod (ProbabilityTheory.gammaMeasure 1 lam₂)
    HasPDF (Prod.fst * Prod.snd) ℙ volume ∧ HasPDF (Prod.fst / Prod.snd) ℙ volume := by
  intro ℙ
  have hprob1 : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure 1 lam₁) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure zero_lt_one hlam₁
  have hprob2 : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure 1 lam₂) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure zero_lt_one hlam₂
  have h1 : IsHatIDistributed (ProbabilityTheory.gammaMeasure 1 lam₁) id expParams 1 1 lam₁ 1 :=
    isHatIDistributed_gammaMeasure_one zero_lt_one hlam₁
  have h2 : IsHatIDistributed (ProbabilityTheory.gammaMeasure 1 lam₂) id expParams 1 1 lam₂ 1 :=
    isHatIDistributed_gammaMeasure_one zero_lt_one hlam₂
  have hIndep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd ℙ :=
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable).mpr (by
        dsimp only [ℙ]
        rw [Measure.map_fst_prod, Measure.map_snd_prod,
          hprob1.measure_univ, hprob2.measure_univ, one_smul, one_smul]
        exact Measure.map_id)
  have hmap1 : Measure.map (Prod.fst : ℝ × ℝ → ℝ) ℙ =
      Measure.map id (ProbabilityTheory.gammaMeasure 1 lam₁) := by
    dsimp only [ℙ]
    rw [Measure.map_fst_prod, hprob2.measure_univ, one_smul, Measure.map_id]
  have hmap2 : Measure.map (Prod.snd : ℝ × ℝ → ℝ) ℙ =
      Measure.map id (ProbabilityTheory.gammaMeasure 1 lam₂) := by
    dsimp only [ℙ]
    rw [Measure.map_snd_prod, hprob1.measure_univ, one_smul, Measure.map_id]
  have hX₁ : IsHatIDistributed ℙ (Prod.fst : ℝ × ℝ → ℝ) expParams 1 1 lam₁ 1 := by
    refine ⟨h1.isHatI, h1.valid_c, ?_, ?_, h1.complex_im_zero, h1.pdf_nonneg⟩
    · exact MeasureTheory.hasPDF_of_map_eq_withDensity (f := ProbabilityTheory.gammaPDF 1 lam₁)
        measurable_fst.aemeasurable
        (by unfold ProbabilityTheory.gammaPDF; fun_prop)
        (by rw [hmap1, Measure.map_id, ProbabilityTheory.gammaMeasure])
    · dsimp only [pdf]
      rw [hmap1]
      exact h1.pdf_ae
  have hX₂ : IsHatIDistributed ℙ (Prod.snd : ℝ × ℝ → ℝ) expParams 1 1 lam₂ 1 := by
    refine ⟨h2.isHatI, h2.valid_c, ?_, ?_, h2.complex_im_zero, h2.pdf_nonneg⟩
    · exact MeasureTheory.hasPDF_of_map_eq_withDensity (f := ProbabilityTheory.gammaPDF 1 lam₂)
        measurable_snd.aemeasurable
        (by unfold ProbabilityTheory.gammaPDF; fun_prop)
        (by rw [hmap2, Measure.map_id, ProbabilityTheory.gammaMeasure])
    · dsimp only [pdf]
      rw [hmap2]
      exact h2.pdf_ae
  have hdelta : 0 < expParams.delta := by rw [expParams_delta]; exact zero_lt_one
  have hc1 : expParams.IsValidAbscissa 1 := expParams_isValidAbscissa zero_lt_one
  have hc₀₁ : (expParams.scaleDiv zero_lt_one).IsValidAbscissa (1 - 1 + 1) := by
    refine ⟨fun j _ ↦ ?_, fun i _ ↦ Fin.elim0 i, fun j _ ↦ Or.inl rfl, fun i _ ↦ Fin.elim0 i⟩
    simp [expParams, RathieParams.scaleDiv]
  have hc₀₂ : (expParams.scaleDiv zero_lt_one).IsValidAbscissa (1 - 1 + 1) := hc₀₁
  have hc_prod :
      (expParams.prodParams expParams zero_lt_one zero_lt_one 1 1).IsValidAbscissa 1 := by
    refine ⟨fun j _ ↦ ?_, fun i _ ↦ ?_, fun j _ ↦ Or.inl ?_, fun i _ ↦ ?_⟩
    · simp only [RathieParams.prodParams, RathieParams.concat, RathieParams.scaleDiv,
        RathieParams.shift, expParams, inv_one, div_one]
      cases RathieParams.blockSplitEquiv (le_rfl : 1 ≤ 1) le_rfl j <;> norm_num
    · have : (0 + 0 : ℕ) = 0 := rfl
      exact Fin.elim0 (this ▸ i)
    · simp only [RathieParams.prodParams, RathieParams.concat, RathieParams.scaleDiv,
        RathieParams.shift, expParams]
      cases RathieParams.blockSplitEquiv (le_rfl : 1 ≤ 1) le_rfl j <;> rfl
    · have : (0 + 0 : ℕ) = 0 := rfl
      exact Fin.elim0 (this ▸ i)
  have hs_prod : ((expParams.prodParams expParams zero_lt_one zero_lt_one 1 1).scaleDiv
      (mul_pos zero_lt_one zero_lt_one)).IsValidAbscissa (1 - 1) := by
    refine ⟨fun j _ ↦ ?_, fun i _ ↦ ?_, fun j _ ↦ Or.inl ?_, fun i _ ↦ ?_⟩
    · simp only [RathieParams.prodParams, RathieParams.concat, RathieParams.scaleDiv,
        RathieParams.shift, expParams, inv_one, div_one, mul_one]
      cases RathieParams.blockSplitEquiv (le_rfl : 1 ≤ 1) le_rfl j <;> norm_num
    · have : (0 + 0 : ℕ) = 0 := rfl
      exact Fin.elim0 (this ▸ i)
    · simp only [RathieParams.prodParams, RathieParams.concat, RathieParams.scaleDiv,
        RathieParams.shift, expParams]
      cases RathieParams.blockSplitEquiv (le_rfl : 1 ≤ 1) le_rfl j <;> rfl
    · have : (0 + 0 : ℕ) = 0 := rfl
      exact Fin.elim0 (this ▸ i)
  have hint_exp1 : IntegrableOn (fun x : ℝ ↦ lam₁ * Real.exp (-(lam₁ * x))) (Ioi 0) volume := by
    have hs1 : (expParams.scaleDiv zero_lt_one).IsValidAbscissa (1 - 1 + (1 : ℂ).re) := by
      refine ⟨fun j _ ↦ ?_, fun i _ ↦ Fin.elim0 i, fun j _ ↦ Or.inl rfl, fun i _ ↦ Fin.elim0 i⟩
      simp [RathieParams.scaleDiv, expParams]
    have hm1 := (hasMellin_hatIPDF expParams_isHatI hdelta hc1 zero_lt_one hlam₁
      (fun x hx ↦ by rw [hatIPDFComplex_expParams zero_lt_one hlam₁ hx, Complex.ofReal_im]) hs1).1
    refine IntegrableOn.congr_fun hm1.norm (fun x hx ↦ ?_) measurableSet_Ioi
    have hx0 : 0 < x := hx
    dsimp only
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re, Complex.one_re,
      sub_self, Real.rpow_zero, one_mul, Complex.norm_real,
      hatIPDF_expParams_pos zero_lt_one hlam₁ hx0, Real.norm_of_nonneg (by positivity)]
  have hint_exp2 :
      IntegrableOn (fun x : ℝ ↦ x * (lam₁ * Real.exp (-(lam₁ * x)))) (Ioi 0) volume := by
    have hs2 : (expParams.scaleDiv zero_lt_one).IsValidAbscissa (1 - 1 + (2 : ℂ).re) := by
      refine ⟨fun j _ ↦ ?_, fun i _ ↦ Fin.elim0 i, fun j _ ↦ Or.inl rfl, fun i _ ↦ Fin.elim0 i⟩
      simp [RathieParams.scaleDiv, expParams]
    have hm2 := (hasMellin_hatIPDF expParams_isHatI hdelta hc1 zero_lt_one hlam₁
      (fun x hx ↦ by rw [hatIPDFComplex_expParams zero_lt_one hlam₁ hx, Complex.ofReal_im]) hs2).1
    refine IntegrableOn.congr_fun hm2.norm (fun x hx ↦ ?_) measurableSet_Ioi
    have hx0 : 0 < x := hx
    dsimp only
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re, Complex.one_re,
      show (2 : ℂ).re - 1 = 1 by norm_num, Real.rpow_one, Complex.norm_real,
      hatIPDF_expParams_pos zero_lt_one hlam₁ hx0, Real.norm_of_nonneg (by positivity)]
  have hreal_prod : ∀ y : ℝ, 0 < y →
      (((1 * 1 / y : ℝ) : ℂ) * hatIPhi expParams 1 1 * hatIPhi expParams 1 1 *
        hatIFunction (expParams.prodParams expParams zero_lt_one zero_lt_one 1 1) 1
          (lam₁ ^ (1 : ℝ) * lam₂ ^ (1 : ℝ) * y ^ (1 * 1 : ℝ))).im = 0 := by
    intro y hy
    have him := hatIFunction_im_eq_zero_of_foxH_real
      (IsFoxH.prodParams expParams_isFoxH expParams_isFoxH zero_lt_one zero_lt_one 1 1)
      (fun i ↦ by have : (0 + 0 : ℕ) = 0 := rfl; exact Fin.elim0 (this ▸ i))
      (fun j ↦ by
        simp only [RathieParams.prodParams, RathieParams.concat, RathieParams.scaleDiv,
          RathieParams.shift, expParams, inv_one, div_one]
        cases RathieParams.blockSplitEquiv (le_rfl : 1 ≤ 1) le_rfl j <;> simp)
      1 (by positivity : 0 < lam₁ ^ (1 : ℝ) * lam₂ ^ (1 : ℝ) * y ^ (1 * 1 : ℝ))
    rw [hatIPhi_expParams, mul_one, mul_one, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, him]
    ring
  have hconv_cont_prod : ContinuousOn
      (hatIMulConv expParams expParams 1 1 1 1 lam₁ lam₂ 1 1) (Ioi 0) := by
    have heq : EqOn (hatIMulConv expParams expParams 1 1 1 1 lam₁ lam₂ 1 1)
        (fun y : ℝ ↦ ∫ x : ℝ in Ioi 0,
          (lam₁ * Real.exp (-(lam₁ * x))) * (lam₂ * Real.exp (-(lam₂ * (y / x)))) * x⁻¹)
        (Ioi 0) := by
      intro y hy
      have hy0 : 0 < y := hy
      simp only [hatIMulConv, hy0, ↓reduceIte]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := hx
      rw [hatIPDF_expParams_pos zero_lt_one hlam₁ hx0,
        hatIPDF_expParams_pos zero_lt_one hlam₂ (div_pos hy0 hx0)]
    refine ContinuousOn.congr ?_ heq
    refine continuousOn_of_forall_continuousAt fun y₀ hy₀ ↦ ?_
    have hy₀_pos : 0 < y₀ := hy₀
    have ha : y₀ / 2 < y₀ := half_lt_self hy₀_pos
    have ha_pos : 0 < y₀ / 2 := half_pos hy₀_pos
    refine continuousAt_of_dominated
      (bound := fun x : ℝ ↦ (2 / y₀) * (lam₁ * Real.exp (-(lam₁ * x)))) ?_ ?_
      (hint_exp1.const_mul (2 / y₀)) ?_
    · filter_upwards [eventually_gt_nhds ha] with y _
      exact (by fun_prop : Measurable fun x : ℝ ↦
        (lam₁ * Real.exp (-(lam₁ * x))) *
          (lam₂ * Real.exp (-(lam₂ * (y / x)))) * x⁻¹).aestronglyMeasurable
    · filter_upwards [eventually_gt_nhds ha] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      have hy_pos : 0 < y := lt_trans ha_pos hy
      have hnn : 0 ≤ (lam₁ * Real.exp (-(lam₁ * x))) *
          (lam₂ * Real.exp (-(lam₂ * (y / x)))) * x⁻¹ := by positivity
      rw [Real.norm_of_nonneg hnn]
      have hexp_le : Real.exp (-(lam₂ * (y / x))) ≤ x / (lam₂ * y) := by
        have h1 : lam₂ * (y / x) + 1 ≤ Real.exp (lam₂ * (y / x)) := Real.add_one_le_exp _
        have h2 : lam₂ * (y / x) ≤ Real.exp (lam₂ * (y / x)) := by linarith
        rw [Real.exp_neg]
        calc (Real.exp (lam₂ * (y / x)))⁻¹ ≤ (lam₂ * (y / x))⁻¹ := inv_anti₀ (by positivity) h2
          _ = x / (lam₂ * y) := by field_simp [hlam₂.ne', hy_pos.ne', hx0.ne']
      calc (lam₁ * Real.exp (-(lam₁ * x))) * (lam₂ * Real.exp (-(lam₂ * (y / x)))) * x⁻¹
          ≤ (lam₁ * Real.exp (-(lam₁ * x))) * (lam₂ * (x / (lam₂ * y))) * x⁻¹ := by gcongr
        _ = (1 / y) * (lam₁ * Real.exp (-(lam₁ * x))) := by
            field_simp [hlam₁.ne', hlam₂.ne', hy_pos.ne', hx0.ne']
        _ ≤ (2 / y₀) * (lam₁ * Real.exp (-(lam₁ * x))) := by
            have hinv : 1 / y ≤ 2 / y₀ := by rw [div_le_div_iff₀ hy_pos hy₀_pos]; linarith
            gcongr
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      fun_prop
  have hthm1 := pdf_mul_eq_hatIPDF hIndep expParams_isHatI expParams_isHatI hdelta hdelta
    hc1 hc1 zero_lt_one zero_lt_one hlam₁ hlam₂ hX₁ hX₂ hc₀₁ hc₀₂ hc_prod hs_prod
    hreal_prod hconv_cont_prod
  have hc₀₂_quot : (expParams.reflect.scaleDiv zero_lt_one).IsValidAbscissa (-1 - 1 + 1) := by
    refine ⟨fun i _ ↦ Fin.elim0 i, fun j _ ↦ ?_, fun i _ ↦ Fin.elim0 i, fun j _ ↦ Or.inl rfl⟩
    simp [expParams, RathieParams.reflect, RathieParams.scaleDiv]
  have hc_quot :
      (expParams.quotParams expParams zero_lt_one zero_lt_one 1 1).IsValidAbscissa 0 := by
    refine ⟨fun j _ ↦ ?_, fun i _ ↦ ?_, fun j _ ↦ Or.inl ?_, fun i _ ↦ Or.inl ?_⟩
    · simp only [RathieParams.quotParams, RathieParams.concat, RathieParams.scaleDiv,
        RathieParams.shift, RathieParams.reflect, expParams, inv_one, div_one]
      cases RathieParams.blockSplitEquiv (le_rfl : 1 ≤ 1) (le_rfl : 0 ≤ 0) j with
      | inl k => norm_num
      | inr k => exact Fin.elim0 k
    · simp only [RathieParams.quotParams, RathieParams.concat, RathieParams.scaleDiv,
        RathieParams.shift, RathieParams.reflect, expParams, inv_one, div_one]
      cases RathieParams.blockSplitEquiv (le_rfl : 0 ≤ 0) (le_rfl : 1 ≤ 1) i with
      | inl k => exact Fin.elim0 k
      | inr k => norm_num
    · simp only [RathieParams.quotParams, RathieParams.concat, RathieParams.scaleDiv,
        RathieParams.shift, RathieParams.reflect, expParams]
      cases RathieParams.blockSplitEquiv (le_rfl : 1 ≤ 1) (le_rfl : 0 ≤ 0) j with
      | inl k => rfl
      | inr k => exact Fin.elim0 k
    · simp only [RathieParams.quotParams, RathieParams.concat, RathieParams.scaleDiv,
        RathieParams.shift, RathieParams.reflect, expParams]
      cases RathieParams.blockSplitEquiv (le_rfl : 0 ≤ 0) (le_rfl : 1 ≤ 1) i with
      | inl k => exact Fin.elim0 k
      | inr k => rfl
  have hs_quot : ((expParams.quotParams expParams zero_lt_one zero_lt_one 1 1).scaleDiv
      (mul_pos zero_lt_one zero_lt_one)).IsValidAbscissa (1 - 1) := by
    simpa [RathieParams.scaleDiv] using hc_quot
  have hreal_quot : ∀ y : ℝ, 0 < y →
      (((1 * 1 / y : ℝ) : ℂ) * hatIPhi expParams 1 1 * hatIPhi expParams 1 1 *
        hatIFunction (expParams.quotParams expParams zero_lt_one zero_lt_one 1 1) 0
          (lam₁ ^ (1 : ℝ) * lam₂ ^ (-(1 : ℝ)) * y ^ (1 * 1 : ℝ))).im = 0 := by
    intro y hy
    have him := hatIFunction_im_eq_zero_of_foxH_real
      (IsFoxH.quotParams expParams_isFoxH expParams_isFoxH zero_lt_one zero_lt_one 1 1)
      (fun i ↦ by
        simp only [RathieParams.quotParams, RathieParams.concat, RathieParams.scaleDiv,
          RathieParams.shift, RathieParams.reflect, expParams, inv_one, div_one]
        cases RathieParams.blockSplitEquiv (le_rfl : 0 ≤ 0) (le_rfl : 1 ≤ 1) i with
        | inl k => exact Fin.elim0 k
        | inr k => simp)
      (fun j ↦ by
        simp only [RathieParams.quotParams, RathieParams.concat, RathieParams.scaleDiv,
          RathieParams.shift, RathieParams.reflect, expParams, inv_one, div_one]
        cases RathieParams.blockSplitEquiv (le_rfl : 1 ≤ 1) (le_rfl : 0 ≤ 0) j with
        | inl k => simp
        | inr k => exact Fin.elim0 k)
      0 (by positivity : 0 < lam₁ ^ (1 : ℝ) * lam₂ ^ (-(1 : ℝ)) * y ^ (1 * 1 : ℝ))
    rw [hatIPhi_expParams, mul_one, mul_one, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, him]
    ring
  have hconv_cont_quot : ContinuousOn
      (hatIMulConv expParams expParams.reflect 1 (-1) 1 1 lam₁ lam₂⁻¹ 1 (-1)) (Ioi 0) := by
    have hrefl_pdf : ∀ v : ℝ, 0 < v →
        hatIPDF expParams.reflect (-1) 1 lam₂⁻¹ (-1) v =
          v⁻¹ ^ 2 * (lam₂ * Real.exp (-(lam₂ * v⁻¹))) := by
      intro v hv
      rw [hatIPDF_of_pos expParams.reflect (-1) 1 lam₂⁻¹ (-1) hv,
        ← hatIPDFComplex_inv expParams_isHatI 1 1 lam₂ 1 hv hlam₂,
        hatIPDFComplex_expParams zero_lt_one hlam₂ (inv_pos.mpr hv)]
      norm_cast
    have heq : EqOn (hatIMulConv expParams expParams.reflect 1 (-1) 1 1 lam₁ lam₂⁻¹ 1 (-1))
        (fun y : ℝ ↦ ∫ x : ℝ in Ioi 0,
          (lam₁ * Real.exp (-(lam₁ * x))) *
            ((y / x)⁻¹ ^ 2 * (lam₂ * Real.exp (-(lam₂ * (y / x)⁻¹)))) * x⁻¹) (Ioi 0) := by
      intro y hy
      have hy0 : 0 < y := hy
      simp only [hatIMulConv, hy0, ↓reduceIte]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := hx
      rw [hatIPDF_expParams_pos zero_lt_one hlam₁ hx0,
        hrefl_pdf (y / x) (div_pos hy0 hx0)]
    refine ContinuousOn.congr ?_ heq
    refine continuousOn_of_forall_continuousAt fun y₀ hy₀ ↦ ?_
    have hy₀_pos : 0 < y₀ := hy₀
    have ha : y₀ / 2 < y₀ := half_lt_self hy₀_pos
    have ha_pos : 0 < y₀ / 2 := half_pos hy₀_pos
    refine continuousAt_of_dominated
      (bound := fun x : ℝ ↦ (lam₂ * (2 / y₀) ^ 2) * (x * (lam₁ * Real.exp (-(lam₁ * x))))) ?_ ?_
      (hint_exp2.const_mul _) ?_
    · filter_upwards [eventually_gt_nhds ha] with y _
      exact (by fun_prop : Measurable fun x : ℝ ↦
        (lam₁ * Real.exp (-(lam₁ * x))) *
          ((y / x)⁻¹ ^ 2 * (lam₂ * Real.exp (-(lam₂ * (y / x)⁻¹)))) * x⁻¹).aestronglyMeasurable
    · filter_upwards [eventually_gt_nhds ha] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      have hy_pos : 0 < y := lt_trans ha_pos hy
      have hnn : 0 ≤ (lam₁ * Real.exp (-(lam₁ * x))) *
          ((y / x)⁻¹ ^ 2 * (lam₂ * Real.exp (-(lam₂ * (y / x)⁻¹)))) * x⁻¹ := by
        positivity
      rw [Real.norm_of_nonneg hnn]
      have hexp_le1 : Real.exp (-(lam₂ * (y / x)⁻¹)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hinv_y : y⁻¹ ^ 2 ≤ (2 / y₀) ^ 2 := by
        gcongr
        rw [← one_div, div_le_div_iff₀ hy_pos hy₀_pos]
        linarith
      calc (lam₁ * Real.exp (-(lam₁ * x))) *
            ((y / x)⁻¹ ^ 2 * (lam₂ * Real.exp (-(lam₂ * (y / x)⁻¹)))) * x⁻¹
          ≤ (lam₁ * Real.exp (-(lam₁ * x))) * ((y / x)⁻¹ ^ 2 * (lam₂ * 1)) * x⁻¹ := by gcongr
        _ = (lam₂ * y⁻¹ ^ 2) * (x * (lam₁ * Real.exp (-(lam₁ * x)))) := by
            field_simp [hlam₁.ne', hy_pos.ne', hx0.ne']
        _ ≤ (lam₂ * (2 / y₀) ^ 2) * (x * (lam₁ * Real.exp (-(lam₁ * x)))) := by gcongr
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_ne : x ≠ 0 := hx.ne'
      have hy₀_ne : y₀ ≠ 0 := hy₀_pos.ne'
      have hdiv_ne : y₀ / x ≠ 0 := div_ne_zero hy₀_ne hx_ne
      fun_prop (disch := assumption)
  have hthm2 := pdf_div_eq_hatIPDF hIndep expParams_isHatI expParams_isHatI hdelta hdelta
    hc1 hc1 zero_lt_one zero_lt_one hlam₁ hlam₂ hX₁ hX₂ hc₀₁ hc₀₂_quot hc_quot hs_quot
    hreal_quot hconv_cont_quot
  exact ⟨hthm1.1, hthm2.1⟩

end NonVacuity

end Papers.arxiv_2407_14554
