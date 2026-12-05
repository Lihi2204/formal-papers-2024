module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tvrtko Tadić, Cassiano Becker, Jennifer
   Neville, "Node Similarities under Random Projections: Limits and Pathological Cases",
   arXiv:2404.10148 (v1), https://arxiv.org/abs/2404.10148. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.JohnsonLindenstrauss
public import Papers.arxiv_2404_10148.Defs
public import Papers.arxiv_2404_10148.Rotation
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import PaperLib.Probability.GaussianTail.MillsRatio
import Papers.arxiv_2404_10148.SubGammaAppendix

/-!
# Finite-Sample Cosine Similarity Concentration and JL Theorems (`arXiv:2404.10148v1`)

Formalizes Appendix §A.4.3–§A.4.5 and §1.1 (`propo:cosineSimilairty` (b)) of `arXiv:2404.10148v1`
on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, including Errata #3–#5.
-/

public section

namespace Papers.arxiv_2404_10148

open Filter MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability (chiSquaredMeasure chiSquaredPDF chiSquaredPDFReal
  chiSquaredPDFReal_of_nonneg chiSquaredPDF_eq_ofReal chiSquaredMeasure_eq_withDensity
  mgf_id_chiSquaredMeasure ae_pos_chiSquaredMeasure isProbabilityMeasure_chiSquaredMeasure
  integrableExpSet_id_chiSquaredMeasure)
open scoped ENNReal NNReal RealInnerProductSpace

private lemma exp_one_le_four : exp 1 ≤ 4 := by
  have h : (1 / 2 : ℝ) ≤ exp (-(1 / 2 : ℝ)) := by linarith [add_one_le_exp (-(1 / 2 : ℝ))]
  have hh : exp (1 / 2 : ℝ) ≤ 2 := by simpa [exp_neg] using inv_anti₀ (by norm_num) h
  rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by ring, exp_add]; nlinarith only [hh, (exp_pos (1 / 2)).le]

/-! ### 1. Ratio tail bounds (`lemma:tailBound1`, `lemma:tailBound2`, `cor:sumConcetration`) -/
section TailBounds

private lemma gaussianReal_zero_one_map_neg :
    (gaussianReal (0 : ℝ) 1).map (-·) = gaussianReal 0 1 := by
  rw [show (-· : ℝ → ℝ) = ((-1 : ℝ) * ·) by ext; ring, gaussianReal_map_const_mul]
  exact congrArg₂ gaussianReal (by ring) (NNReal.coe_injective (by norm_num))

private lemma hasLaw_neg_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) : HasLaw (-X) (gaussianReal 0 1) P :=
  (⟨measurable_neg.aemeasurable, gaussianReal_zero_one_map_neg⟩ :
    HasLaw (-· : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1)).comp hX

private lemma chiSquared_integrable_exp {k t : ℝ} (hk : 0 < k) (ht : t < 2⁻¹) :
    Integrable (fun x : ℝ ↦ exp (t * x)) (chiSquaredMeasure k) := by
  have hm : t ∈ integrableExpSet id (chiSquaredMeasure k) := by
    rw [integrableExpSet_id_chiSquaredMeasure hk, mem_Iio]; simpa using ht
  simpa [integrableExpSet] using hm

private lemma gaussianReal_Ici_sqrt_le {a y : ℝ} (ha : 0 ≤ a) (hy : 0 < y) :
    gaussianReal (0 : ℝ) 1 (Ici (a * √y)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * exp (-(a ^ 2 / 2) * y)) := by
  let _ := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := 1) one_ne_zero
  rw [← measure_congr (Ioi_ae_eq_Ici (μ := gaussianReal (0 : ℝ) 1) (a := a * √y)),
    ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    ← gaussianQ_eq_measureReal_Ioi]
  exact ENNReal.ofReal_le_ofReal (by
    simpa [mul_pow, sq_sqrt hy.le, show -(a ^ 2 * y) / 2 = -(a ^ 2 / 2) * y by ring] using
      gaussianQ_le_half_mul_exp_neg_sq_div_two (mul_nonneg ha (sqrt_nonneg y)))

private lemma gaussian_cond_le {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure α} [IsProbabilityMeasure ν]
    {M₀ : Ω → ℝ} {Z : Ω → α} (hM₀ : HasLaw M₀ (gaussianReal 0 1) P) (hZ : HasLaw Z ν P)
    (hInd : IndepFun M₀ Z P) {S : Set (ℝ × α)} (hS : MeasurableSet S) {g : α → ℝ}
    (hg_int : Integrable g ν) (hg_nn : ∀ z, 0 ≤ g z)
    (hsec : ∀ᵐ z ∂ν,
      gaussianReal (0 : ℝ) 1 ((fun x ↦ (x, z)) ⁻¹' S) ≤ ENNReal.ofReal ((1 / 2 : ℝ) * g z))
    {A : Set Ω} (hA : A ≤ᵐ[P] (fun ω ↦ (M₀ ω, Z ω)) ⁻¹' S) :
    P.real A ≤ (1 / 2 : ℝ) * ∫ z, g z ∂ν := by
  have hpair := hInd.hasLaw_prod hM₀ hZ
  have h1 : P.real A ≤ ((gaussianReal (0 : ℝ) 1).prod ν).real S := by
    rw [measureReal_def, measureReal_def, ← hpair.map_eq,
      Measure.map_apply_of_aemeasurable hpair.aemeasurable hS]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hA)
  refine h1.trans (measureReal_def _ _ ▸ ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (by norm_num) (integral_nonneg hg_nn)) ?_)
  rw [Measure.prod_apply_symm hS]; refine (lintegral_mono_ae hsec).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hg_int.const_mul (1 / 2 : ℝ))
    (.of_forall fun z ↦ mul_nonneg (by norm_num) (hg_nn z)), integral_const_mul]

private lemma tailBound1_symm {q : ℕ} (hq : 2 ≤ q) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M₀ Bsq : Ω → ℝ}
    (hM₀ : HasLaw M₀ (gaussianReal 0 1) P) (hB : HasLaw Bsq (chiSquaredMeasure ((q : ℝ) - 1)) P)
    (hInd : IndepFun M₀ Bsq P) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    P.real ((fun ω ↦ (M₀ ω, Bsq ω)) ⁻¹' S) = P.real ((fun ω ↦ ((-M₀) ω, Bsq ω)) ⁻¹' S) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  let _ := isProbabilityMeasure_chiSquaredMeasure (k := (q : ℝ) - 1) (by linarith)
  have hmap {f : Ω → ℝ × ℝ}
      (hf : HasLaw f ((gaussianReal (0 : ℝ) 1).prod (chiSquaredMeasure ((q : ℝ) - 1))) P) :
      P.real (f ⁻¹' S) =
        ((gaussianReal (0 : ℝ) 1).prod (chiSquaredMeasure ((q : ℝ) - 1))).real S := by
    rw [measureReal_def, measureReal_def, ← hf.map_eq,
      Measure.map_apply_of_aemeasurable hf.aemeasurable hS]
  exact (hmap (hInd.hasLaw_prod hM₀ hB)).trans
    (hmap ((hInd.comp measurable_neg measurable_id).hasLaw_prod
      (hasLaw_neg_gaussian hM₀) hB)).symm

private lemma tailBound1_half_ge {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (hε : 0 ≤ ε)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M₀ Bsq : Ω → ℝ} (hM₀ : HasLaw M₀ (gaussianReal 0 1) P)
    (hB : HasLaw Bsq (chiSquaredMeasure ((q : ℝ) - 1)) P) (hInd : IndepFun M₀ Bsq P) :
    P.real {ω | ε ≤ M₀ ω / √(Bsq ω)} = P.real {ω | M₀ ω / √(Bsq ω) ≤ -ε} ∧
      P.real {ω | M₀ ω / √(Bsq ω) ≤ -ε} ≤ (1 / 2) * (1 + ε ^ 2) ^ (-(((q : ℝ) - 1) / 2)) := by
  let S : Set (ℝ × ℝ) := {p | ε ≤ p.1 / √p.2}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (measurable_fst.div measurable_snd.sqrt)
  rw [show {ω | ε ≤ M₀ ω / √(Bsq ω)} = (fun ω ↦ (M₀ ω, Bsq ω)) ⁻¹' S from rfl,
    show {ω | M₀ ω / √(Bsq ω) ≤ -ε} = (fun ω ↦ ((-M₀) ω, Bsq ω)) ⁻¹' S by
      ext ω; simp [S, Pi.neg_apply, neg_div, le_neg]]
  refine ⟨tailBound1_symm hq hM₀ hB hInd hS, ?_⟩
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < q - 1 := by linarith
  let _ := isProbabilityMeasure_chiSquaredMeasure hq1.le
  have hsec : ∀ᵐ y ∂chiSquaredMeasure ((q : ℝ) - 1),
      gaussianReal (0 : ℝ) 1 ((fun x ↦ (x, y)) ⁻¹' S) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * exp (-(ε ^ 2 / 2) * y)) :=
    (ae_pos_chiSquaredMeasure hq1).mono fun y hy ↦ by
      rw [show (fun x ↦ (x, y)) ⁻¹' S = Ici (ε * √y) by
        ext x; simp [S, le_div_iff₀ (sqrt_pos.mpr hy)]]
      exact gaussianReal_Ici_sqrt_le hε hy
  have ht_lt : -(ε ^ 2 / 2) < 2⁻¹ := by nlinarith only [sq_nonneg ε]
  have hle := gaussian_cond_le (hasLaw_neg_gaussian hM₀) hB
    (hInd.comp measurable_neg measurable_id) hS (chiSquared_integrable_exp hq1 ht_lt)
    (fun _ ↦ (exp_pos _).le) hsec .rfl
  have hmgf := mgf_id_chiSquaredMeasure hq1.le ht_lt
  simp only [mgf, id_eq] at hmgf; rwa [hmgf, show 1 - 2 * -(ε ^ 2 / 2) = 1 + ε ^ 2 by ring] at hle

/-- **Ratio tail bound (`lemma:tailBound1`)**: for `2 ≤ q`, `0 ≤ ε`, and independent
`M₀ ~ N(0, 1)`, `Bsq ~ χ²(q - 1)`,
`P(M₀ / √Bsq > ε) = P(M₀ / √Bsq < -ε) ≤ (1 + ε ^ 2) ^ (-((q - 1) / 2))`. -/
theorem lemma_tailBound1 {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (hε : 0 ≤ ε)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M₀ Bsq : Ω → ℝ} (hM₀ : HasLaw M₀ (gaussianReal 0 1) P)
    (hB : HasLaw Bsq (TauCeti.Probability.chiSquaredMeasure ((q : ℝ) - 1)) P)
    (hInd : IndepFun M₀ Bsq P) :
    P.real {ω | ε < M₀ ω / √(Bsq ω)} = P.real {ω | M₀ ω / √(Bsq ω) < -ε} ∧
      P.real {ω | M₀ ω / √(Bsq ω) < -ε} ≤ (1 + ε ^ 2) ^ (-(((q : ℝ) - 1) / 2)) := by
  let S : Set (ℝ × ℝ) := {p | ε < p.1 / √p.2}
  refine ⟨?_, (measureReal_mono (s₂ := {ω | M₀ ω / √(Bsq ω) ≤ -ε}) fun _ h ↦ by
    simp only [mem_ofPred_eq] at h ⊢; exact h.le).trans
    ((tailBound1_half_ge hq hε hM₀ hB hInd).2.trans
      (by linarith [show (0 : ℝ) ≤ (1 + ε ^ 2) ^ (-(((q : ℝ) - 1) / 2)) by positivity]))⟩
  rw [show {ω | ε < M₀ ω / √(Bsq ω)} = (fun ω ↦ (M₀ ω, Bsq ω)) ⁻¹' S from rfl,
    show {ω | M₀ ω / √(Bsq ω) < -ε} = (fun ω ↦ ((-M₀) ω, Bsq ω)) ⁻¹' S by
      ext ω; simp [S, Pi.neg_apply, neg_div, lt_neg]]
  exact tailBound1_symm hq hM₀ hB hInd
    (measurableSet_lt measurable_const (measurable_fst.div measurable_snd.sqrt))

private lemma tailBound2_prod_le {q : ℕ} (hq : 2 ≤ q) {t₁ t₂ : ℝ}
    (ht₁ : t₁ < 2⁻¹) (ht₂ : t₂ < 2⁻¹)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → EuclideanSpace ℝ (Fin q)} {Bsq : Ω → ℝ}
    (hN : HasLaw N (multivariateGaussian 0 1) P)
    (hB : HasLaw Bsq (chiSquaredMeasure ((q : ℝ) - 1)) P) (hInd : IndepFun N Bsq P)
    {A : Set Ω} (hA : A ≤ᵐ[P] {ω | 1 ≤ exp (t₁ * ‖N ω‖ ^ 2) * exp (t₂ * Bsq ω)}) :
    P.real A ≤ √(1 - 2 * t₂) * ((1 - 2 * t₁) * (1 - 2 * t₂)) ^ (-(q : ℝ) / 2) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < q - 1 := by linarith
  let _ := isProbabilityMeasure_chiSquaredMeasure hq0.le
  let _ := isProbabilityMeasure_chiSquaredMeasure hq1.le
  have hpair := (hInd.comp (continuous_norm.pow 2).measurable measurable_id).hasLaw_prod
    (hasLaw_norm_sq_of_multivariateGaussian hN) hB
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun _ : ℝ × ℝ ↦ mul_nonneg (exp_pos _).le (exp_pos _).le)
    (Integrable.mul_prod (f := fun x ↦ exp (t₁ * x)) (g := fun y ↦ exp (t₂ * y))
      (chiSquared_integrable_exp hq0 ht₁) (chiSquared_integrable_exp hq1 ht₂)) 1
  rw [one_mul, integral_prod_mul (fun x ↦ exp (t₁ * x)) (fun y ↦ exp (t₂ * y))] at hmarkov
  have hmgf₁ := mgf_id_chiSquaredMeasure hq0.le ht₁
  have hmgf₂ := mgf_id_chiSquaredMeasure hq1.le ht₂
  simp only [mgf, id_eq] at hmgf₁ hmgf₂; rw [hmgf₁, hmgf₂] at hmarkov
  have hPA : P.real A ≤ ((chiSquaredMeasure (q : ℝ)).prod (chiSquaredMeasure ((q : ℝ) - 1))).real
      {p : ℝ × ℝ | 1 ≤ exp (t₁ * p.1) * exp (t₂ * p.2)} := by
    rw [measureReal_def, measureReal_def, ← hpair.map_eq,
      Measure.map_apply_of_aemeasurable hpair.aemeasurable (by measurability)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hA)
  refine (hPA.trans hmarkov).trans_eq ?_
  rw [show -((q : ℝ) / 2) = -(q : ℝ) / 2 by ring,
    show -(((q : ℝ) - 1) / 2) = (1 / 2 : ℝ) + -(q : ℝ) / 2 by ring,
    rpow_add (by linarith : 0 < 1 - 2 * t₂), ← sqrt_eq_rpow, mul_left_comm,
    ← mul_rpow (by linarith : 0 ≤ 1 - 2 * t₁) (by linarith : 0 ≤ 1 - 2 * t₂)]

private lemma tailBound2_le {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (hε : 0 < ε)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → EuclideanSpace ℝ (Fin q)} {Bsq : Ω → ℝ}
    (hN : HasLaw N (multivariateGaussian 0 1) P)
    (hB : HasLaw Bsq (chiSquaredMeasure ((q : ℝ) - 1)) P) (hInd : IndepFun N Bsq P) :
    P.real {ω | √(1 + ε) ≤ ‖N ω‖ / √(Bsq ω)} ≤
        √(1 + ε / 2) * (1 + ε ^ 2 / (4 * (1 + ε))) ^ (-(q : ℝ) / 2) ∧
      (ε < 1 → P.real {ω | ‖N ω‖ / √(Bsq ω) ≤ √(1 - ε)} ≤
        √(1 - ε / 2) * (1 + ε ^ 2 / (4 * (1 - ε))) ^ (-(q : ℝ) / 2)) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hBpos : ∀ᵐ ω ∂P, 0 < Bsq ω :=
    (hB.ae_iff measurableSet_Ioi.mem).mpr (ae_pos_chiSquaredMeasure (by linarith))
  refine ⟨?_, fun hε1 ↦ ?_⟩
  · let lam := ε / (4 * (1 + ε))
    have hlam : 0 < lam := div_pos hε (by positivity)
    have ht₁ : lam < 2⁻¹ := by dsimp [lam]; rw [div_lt_iff₀ (by positivity)]; linarith
    have hA : {ω | √(1 + ε) ≤ ‖N ω‖ / √(Bsq ω)} ≤ᵐ[P]
        {ω | 1 ≤ exp (lam * ‖N ω‖ ^ 2) * exp (-(lam * (1 + ε)) * Bsq ω)} :=
      hBpos.mono fun ω hBω hω ↦ by
        simp only [mem_ofPred_eq] at hω ⊢
        have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ √(1 + ε) * √(Bsq ω))
          ((le_div_iff₀ (sqrt_pos.mpr hBω)).mp hω) 2
        rw [mul_pow, sq_sqrt (by linarith), sq_sqrt hBω.le] at h2
        rw [← exp_add, one_le_exp_iff]
        linarith only [mul_nonneg hlam.le (by linarith : 0 ≤ ‖N ω‖ ^ 2 - (1 + ε) * Bsq ω)]
    refine (tailBound2_prod_le hq ht₁ (by nlinarith only [hε, hlam]) hN hB hInd hA).trans_eq ?_
    rw [show 1 - 2 * -(lam * (1 + ε)) = 1 + ε / 2 by dsimp [lam]; field_simp; ring,
      show (1 - 2 * lam) * (1 + ε / 2) = 1 + ε ^ 2 / (4 * (1 + ε)) by
        dsimp [lam]; field_simp; ring]
  · have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
    let lam := ε / (4 * (1 - ε))
    have hlam : 0 < lam := div_pos hε (by positivity)
    have ht₂ : lam * (1 - ε) < 2⁻¹ := by
      rw [show lam * (1 - ε) = ε / 4 by dsimp [lam]; field_simp]; linarith
    have hA : {ω | ‖N ω‖ / √(Bsq ω) ≤ √(1 - ε)} ≤ᵐ[P]
        {ω | 1 ≤ exp (-lam * ‖N ω‖ ^ 2) * exp (lam * (1 - ε) * Bsq ω)} :=
      hBpos.mono fun ω hBω hω ↦ by
        simp only [mem_ofPred_eq] at hω ⊢
        have h2 := pow_le_pow_left₀ (norm_nonneg (N ω)) ((div_le_iff₀ (sqrt_pos.mpr hBω)).mp hω) 2
        rw [mul_pow, sq_sqrt h1ε.le, sq_sqrt hBω.le] at h2
        rw [← exp_add, one_le_exp_iff]
        linarith only [mul_nonneg hlam.le (by linarith : 0 ≤ (1 - ε) * Bsq ω - ‖N ω‖ ^ 2)]
    refine (tailBound2_prod_le hq (by linarith) ht₂ hN hB hInd hA).trans_eq ?_
    rw [show 1 - 2 * (lam * (1 - ε)) = 1 - ε / 2 by dsimp [lam]; field_simp; ring,
      show (1 - 2 * -lam) * (1 - ε / 2) = 1 + ε ^ 2 / (4 * (1 - ε)) by
        dsimp [lam]; field_simp; ring]

/-- **Norm-to-tail ratio bounds (`lemma:tailBound2`)**: for `2 ≤ q` and independent
`N ~ N(0, I_q)`, `Bsq ~ χ²(q - 1)`, upper and lower tail bounds for `‖N‖ / √Bsq`. -/
theorem lemma_tailBound2 {q : ℕ} (hq : 2 ≤ q)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → EuclideanSpace ℝ (Fin q)} {Bsq : Ω → ℝ}
    (hN : HasLaw N (multivariateGaussian 0 1) P)
    (hB : HasLaw Bsq (TauCeti.Probability.chiSquaredMeasure ((q : ℝ) - 1)) P)
    (hInd : IndepFun N Bsq P) :
    (∀ {ε : ℝ}, 0 < ε → P.real {ω | √(1 + ε) < ‖N ω‖ / √(Bsq ω)} ≤
      √(1 + ε / 2) * (1 + ε ^ 2 / (4 * (1 + ε))) ^ (-(q : ℝ) / 2)) ∧
    (∀ {ε : ℝ}, ε ∈ Ioo 0 1 → P.real {ω | ‖N ω‖ / √(Bsq ω) < √(1 - ε)} ≤
      √(1 - ε / 2) * (1 + ε ^ 2 / (4 * (1 - ε))) ^ (-(q : ℝ) / 2)) :=
  ⟨fun {ε} hε ↦ (measureReal_mono (s₂ := {ω | √(1 + ε) ≤ ‖N ω‖ / √(Bsq ω)})
      fun _ h ↦ by simp only [mem_ofPred_eq] at h ⊢; exact h.le).trans
      (tailBound2_le hq hε hN hB hInd).1,
   fun {ε} hε ↦ (measureReal_mono (s₂ := {ω | ‖N ω‖ / √(Bsq ω) ≤ √(1 - ε)})
      fun _ h ↦ by simp only [mem_ofPred_eq] at h ⊢; exact h.le).trans
      ((tailBound2_le hq hε.1 hN hB hInd).2 hε.2)⟩

private lemma cor_sumConcentration_le {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (hε : ε ∈ Ioo 0 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → EuclideanSpace ℝ (Fin q)} {Bsq : Ω → ℝ}
    (hN : HasLaw N (multivariateGaussian 0 1) P)
    (hB : HasLaw Bsq (chiSquaredMeasure ((q : ℝ) - 1)) P) (hInd : IndepFun N Bsq P) :
    P.real {ω | √(1 + ε) ≤ ‖N ω‖ / √(Bsq ω)} + P.real {ω | ‖N ω‖ / √(Bsq ω) ≤ √(1 - ε)} ≤
      2 * (1 + ε ^ 2 / (4 * (1 + ε))) ^ (-(q : ℝ) / 2) := by
  have hε0 : 0 < ε := hε.1; have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  set a := (1 + ε ^ 2 / (4 * (1 + ε))) ^ (-(q : ℝ) / 2)
  have hb_le_a : (1 + ε ^ 2 / (4 * (1 - ε))) ^ (-(q : ℝ) / 2) ≤ a :=
    rpow_le_rpow_of_nonpos (by positivity) (by gcongr; linarith only [hε0])
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg q)) (by norm_num))
  have hs_sum : √(1 + ε / 2) + √(1 - ε / 2) ≤ 2 := by
    nlinarith only [sq_nonneg (√(1 + ε / 2) - √(1 - ε / 2)),
      sq_sqrt (by linarith [hε0] : 0 ≤ 1 + ε / 2), sq_sqrt (by linarith [hε.2] : 0 ≤ 1 - ε / 2),
      sqrt_nonneg (1 + ε / 2), sqrt_nonneg (1 - ε / 2)]
  have h2 := tailBound2_le hq hε0 hN hB hInd
  nlinarith only [h2.1, h2.2 hε.2, hb_le_a, hs_sum, (rpow_nonneg (by positivity) _ : 0 ≤ a),
    sqrt_nonneg (1 - ε / 2)]

/-- **Two-sided norm-to-tail sum concentration (`cor:sumConcetration`)**. -/
theorem cor_sumConcentration {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (hε : ε ∈ Ioo 0 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → EuclideanSpace ℝ (Fin q)} {Bsq : Ω → ℝ}
    (hN : HasLaw N (multivariateGaussian 0 1) P)
    (hB : HasLaw Bsq (TauCeti.Probability.chiSquaredMeasure ((q : ℝ) - 1)) P)
    (hInd : IndepFun N Bsq P) :
    P.real {ω | √(1 + ε) < ‖N ω‖ / √(Bsq ω)} +
        P.real {ω | ‖N ω‖ / √(Bsq ω) < √(1 - ε)} ≤
      2 * (1 + ε ^ 2 / (4 * (1 + ε))) ^ (-(q : ℝ) / 2) :=
  le_trans (add_le_add
    (measureReal_mono (s₂ := {ω | √(1 + ε) ≤ ‖N ω‖ / √(Bsq ω)})
      fun _ h ↦ by simp only [mem_ofPred_eq] at h ⊢; exact h.le)
    (measureReal_mono (s₂ := {ω | ‖N ω‖ / √(Bsq ω) ≤ √(1 - ε)})
      fun _ h ↦ by simp only [mem_ofPred_eq] at h ⊢; exact h.le))
    (cor_sumConcentration_le hq hε hN hB hInd)

private lemma joint_head_tail_normSq_le {q : ℕ} (hq : 2 ≤ q) {a b lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam : lam * (1 - b) - a ^ 2 / 2 < 2⁻¹)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M₀ Bsq Nsq : Ω → ℝ} (hM₀ : HasLaw M₀ (gaussianReal 0 1) P)
    (hB : HasLaw Bsq (chiSquaredMeasure ((q : ℝ) - 1)) P)
    (hN : HasLaw Nsq (chiSquaredMeasure q) P)
    (hIndBN : IndepFun Bsq Nsq P) (hIndM : IndepFun M₀ (fun ω ↦ (Bsq ω, Nsq ω)) P) :
    P.real {ω | M₀ ω / √(Bsq ω) ≤ -a ∧ Nsq ω ≤ (1 - b) * Bsq ω} ≤
      (1 / 2) * (1 + a ^ 2 - 2 * lam * (1 - b)) ^ (-(((q : ℝ) - 1) / 2)) *
        (1 + 2 * lam) ^ (-(q : ℝ) / 2) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < q - 1 := by linarith
  let ν₁ := chiSquaredMeasure ((q : ℝ) - 1); let ν₂ := chiSquaredMeasure (q : ℝ)
  let _ := isProbabilityMeasure_chiSquaredMeasure hq1.le
  let _ := isProbabilityMeasure_chiSquaredMeasure hq0.le
  let S : Set (ℝ × (ℝ × ℝ)) := {z | a * √z.2.1 ≤ z.1 ∧ z.2.2 ≤ (1 - b) * z.2.1}
  have hsub : {ω | M₀ ω / √(Bsq ω) ≤ -a ∧ Nsq ω ≤ (1 - b) * Bsq ω} ≤ᵐ[P]
      (fun ω ↦ ((-M₀) ω, (Bsq ω, Nsq ω))) ⁻¹' S :=
    ((hB.ae_iff measurableSet_Ioi.mem).mpr (ae_pos_chiSquaredMeasure hq1)).mono
      fun ω hBω ⟨hm, hn⟩ ↦
        ⟨(le_div_iff₀ (sqrt_pos.mpr hBω)).mp (by simpa [neg_div] using neg_le_neg hm), hn⟩
  let t₁ : ℝ := lam * (1 - b) - a ^ 2 / 2; let t₂ : ℝ := -lam
  have hsec : ∀ᵐ y ∂(ν₁.prod ν₂), gaussianReal (0 : ℝ) 1 ((fun x ↦ (x, y)) ⁻¹' S) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * (exp (t₁ * y.1) * exp (t₂ * y.2))) := by
    refine (((measurePreserving_fst (μ := ν₁) (ν := ν₂)).hasLaw.ae_iff
      measurableSet_Ioi.mem).mpr (ae_pos_chiSquaredMeasure hq1)).mono fun y hy ↦ ?_
    by_cases hy2 : y.2 ≤ (1 - b) * y.1
    · rw [show (fun x ↦ (x, y)) ⁻¹' S = Ici (a * √y.1) by ext x; simp [S, hy2]]
      refine (gaussianReal_Ici_sqrt_le ha hy).trans (ENNReal.ofReal_le_ofReal ?_)
      have hexp1 : 1 ≤ exp (lam * (1 - b) * y.1 - lam * y.2) :=
        one_le_exp_iff.mpr (by nlinarith only [hlam0, hy2])
      have heq : exp (-(a ^ 2 / 2) * y.1) * exp (lam * (1 - b) * y.1 - lam * y.2) =
          exp (t₁ * y.1) * exp (t₂ * y.2) := by
        rw [← exp_add, ← exp_add]; congr 1; dsimp [t₁, t₂]; ring
      nlinarith only [heq, le_mul_of_one_le_right (exp_pos (-(a ^ 2 / 2) * y.1)).le hexp1]
    · rw [show (fun x ↦ (x, y)) ⁻¹' S = ∅ by ext x; simp [S, hy2], measure_empty]; exact bot_le
  have hle := gaussian_cond_le (hasLaw_neg_gaussian hM₀) (hIndBN.hasLaw_prod hB hN)
    (hIndM.comp measurable_neg measurable_id) (by measurability)
    (Integrable.mul_prod (f := fun x ↦ exp (t₁ * x)) (g := fun y ↦ exp (t₂ * y))
      (chiSquared_integrable_exp hq1 hlam) (chiSquared_integrable_exp hq0 (by linarith)))
    (fun _ ↦ mul_nonneg (exp_pos _).le (exp_pos _).le) hsec hsub
  rw [integral_prod_mul (fun x ↦ exp (t₁ * x)) (fun y ↦ exp (t₂ * y))] at hle
  have hmgf₁ := mgf_id_chiSquaredMeasure hq1.le hlam
  have hmgf₂ := mgf_id_chiSquaredMeasure hq0.le (by linarith : -lam < 2⁻¹)
  simp only [mgf, id_eq] at hmgf₁ hmgf₂; dsimp only [t₁, t₂] at hle; refine hle.trans_eq ?_
  rw [hmgf₁, hmgf₂, show 1 - 2 * (lam * (1 - b) - a ^ 2 / 2) = 1 + a ^ 2 - 2 * lam * (1 - b)
    by ring, show 1 - 2 * (-lam) = 1 + 2 * lam by ring,
    show -((q : ℝ) / 2) = -(q : ℝ) / 2 by ring]; ring

end TailBounds

/-! ### 2. Deterministic cosine concentration and erratum #5 (`lemma:cosineConcentration`) -/
section DeterministicCosine

private lemma psi_ratio_eq {ρ m₀ nNorm bSq : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hb : 0 < bSq) :
    let t := ρ / √(1 - ρ ^ 2); let s := √bSq
    (ρ * nNorm + m₀ * √(1 - ρ ^ 2)) /
        √((ρ * nNorm + m₀ * √(1 - ρ ^ 2)) ^ 2 + (1 - ρ ^ 2) * bSq) =
      psi (t * (nNorm / s) + m₀ / s) ∧ psi t = ρ := by
  intro t s; have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith only [hρ0, hρ1]
  have hr : 0 < √(1 - ρ ^ 2) := sqrt_pos.mpr h1ρ; have hs : 0 < s := sqrt_pos.mpr hb
  have hrs : 0 < s * √(1 - ρ ^ 2) := mul_pos hs hr
  have harg : t * (nNorm / s) + m₀ / s =
      (ρ * nNorm + m₀ * √(1 - ρ ^ 2)) / (s * √(1 - ρ ^ 2)) := by
    dsimp [t]; field_simp [hs.ne', hr.ne']
  have hden : (ρ * nNorm + m₀ * √(1 - ρ ^ 2)) ^ 2 + (1 - ρ ^ 2) * bSq =
      (s * √(1 - ρ ^ 2)) ^ 2 * (1 + (t * (nNorm / s) + m₀ / s) ^ 2) := by
    rw [harg, mul_pow, div_pow, mul_pow, sq_sqrt hb.le, sq_sqrt h1ρ.le]
    field_simp [hb.ne', h1ρ.ne']; ring
  refine ⟨?_, ?_⟩
  · rw [psi_apply, hden, sqrt_mul (sq_nonneg _), sqrt_sq hrs.le, harg]
    field_simp [hrs.ne', (sqrt_pos.mpr (by positivity :
      0 < 1 + ((ρ * nNorm + m₀ * √(1 - ρ ^ 2)) / (s * √(1 - ρ ^ 2))) ^ 2)).ne']
  · rw [psi_apply, show 1 + t ^ 2 = (1 - ρ ^ 2)⁻¹ by
      dsimp [t]; rw [div_pow, sq_sqrt h1ρ.le]; field_simp [h1ρ.ne']; ring, sqrt_inv]
    dsimp [t]; field_simp [hr.ne']

/-- **Erratum #5 (`lemma:cosineConcentration`)**: the literal deterministic inequality
`|(ρ*‖N‖ + m₀√(1-ρ²)) / √(...) - ρ| ≤ (ε / √2)(1 - ρ²)` under `|m₀ / √bSq| < ε / 2` and
`√(1 - ε) < ‖N‖ / √bSq < √(1 + ε)` is false at `ρ = 1 / √2` for every `ε ∈ (0, 0.08]`. -/
theorem lemma_cosineConcentration_counterexample :
    ∀ ε ∈ Ioc 0 (0.08 : ℝ),
      ∃ ρ ∈ Icc (-1 : ℝ) 1, ∃ m₀ nNorm bSq : ℝ,
        0 < bSq ∧ |m₀ / √bSq| < ε / 2 ∧
        √(1 - ε) < nNorm / √bSq ∧ nNorm / √bSq < √(1 + ε) ∧
        (ε / √2) * (1 - ρ ^ 2) <
          |(ρ * nNorm + m₀ * √(1 - ρ ^ 2)) /
            √((ρ * nNorm + m₀ * √(1 - ρ ^ 2)) ^ 2 + (1 - ρ ^ 2) * bSq) - ρ| := by
  intro ε hε; have hs2_pos : 0 < √2 := sqrt_pos.mpr two_pos
  have hs2 : (1 : ℝ) < √2 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  refine ⟨1 / √2, ⟨by linarith [div_pos one_pos hs2_pos], (div_le_one hs2_pos).mpr hs2.le⟩,
    -(ε / 2) * (1 - ε / 8), 1 - ε / 2, 1, one_pos, ?_, ?_, ?_, ?_⟩
  · simp [abs_mul, abs_of_pos (by linarith [hε.1] : 0 < ε / 2),
      abs_of_pos (by linarith [hε.2] : 0 < 1 - ε / 8)]; nlinarith only [hε.1]
  · rw [sqrt_one, div_one, sqrt_lt' (by linarith [hε.2])]; nlinarith only [sq_pos_of_pos hε.1]
  · rw [sqrt_one, div_one, lt_sqrt (by linarith [hε.2])]; nlinarith only [hε.1, hε.2]
  · have h1ρ : 1 - (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, sq_sqrt two_pos.le]; norm_num
    have hs1ρ : √(1 - (1 / √2 : ℝ) ^ 2) = 1 / √2 := by rw [h1ρ, sqrt_div zero_le_one, sqrt_one]
    set u := 1 - ε + ε ^ 2 / 16
    have hu_pos : 0 < u := by dsimp [u]; nlinarith only [hε.1, hε.2, sq_nonneg ε]
    have hnum : (1 / √2 : ℝ) * (1 - ε / 2) + -(ε / 2) * (1 - ε / 8) * √(1 - (1 / √2 : ℝ) ^ 2) =
        u / √2 := by rw [hs1ρ]; dsimp [u]; ring
    have hden : √((u / √2) ^ 2 + (1 - (1 / √2 : ℝ) ^ 2) * 1) = √(1 + u ^ 2) / √2 := by
      rw [h1ρ, div_pow, sq_sqrt two_pos.le, show u ^ 2 / 2 + 1 / 2 * 1 = (1 + u ^ 2) / 2 by ring,
        sqrt_div (by positivity)]
    have hpoly : 0 < (1 - ε / 2) ^ 2 * (1 + u ^ 2) - 2 * u ^ 2 := by
      rw [show (1 - ε / 2) ^ 2 * (1 + u ^ 2) - 2 * u ^ 2 =
        ε ^ 2 * ((11 / 8 - 3 * ε / 2) + ε ^ 2 * (103 / 256 - 9 * ε / 256) + ε ^ 4 / 1024) by
        dsimp [u]; ring]
      exact mul_pos (sq_pos_of_pos hε.1) (by nlinarith only [hε.1, hε.2, pow_nonneg hε.1.le 4])
    have hlt : u / √(1 + u ^ 2) < (1 - ε / 2) / √2 := by
      rw [div_lt_div_iff₀ (sqrt_pos.mpr (by positivity)) hs2_pos,
        ← sqrt_sq (mul_nonneg hu_pos.le hs2_pos.le),
        ← sqrt_sq (mul_nonneg (by linarith [hε.2]) (sqrt_nonneg (1 + u ^ 2)))]
      refine sqrt_lt_sqrt (by positivity) ?_
      rw [mul_pow, mul_pow, sq_sqrt two_pos.le, sq_sqrt (by positivity)]; linarith only [hpoly]
    rw [hnum, hden, div_div_div_cancel_right₀ hs2_pos.ne', h1ρ]
    exact (by rw [show (ε / √2) * (1 / 2) = (ε / 2) / √2 by ring]; linarith only [hlt,
      show 1 / √2 - (ε / 2) / √2 = (1 - ε / 2) / √2 by ring] :
      (ε / √2) * (1 / 2) < 1 / √2 - u / √(1 + u ^ 2)).trans_le (le_abs.mpr (Or.inr (by linarith)))

private lemma psi_sub_psi_le {a b : ℝ} (hab : a ≤ b) : psi b - psi a ≤ b - a := by
  rcases hab.eq_or_lt with rfl | hlt; · simp
  obtain ⟨c, _, hs⟩ := exists_hasDerivAt_eq_slope psi _ hlt
    (fun x _ ↦ (hasDerivAt_psi x).continuousAt.continuousWithinAt) fun x _ ↦ hasDerivAt_psi x
  have hp : (1 + c ^ 2) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg c]) (by norm_num)
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hs; nlinarith only [hs, hp, hlt]

private lemma cos_upper_bound_det {ε ρ m₀ nNorm bSq : ℝ}
    (hε0 : 0 < ε) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hb : 0 < bSq)
    (hm : m₀ / √bSq < ε / √2) (hn : nNorm / √bSq < √(1 + ε * √2)) :
    (ρ * nNorm + m₀ * √(1 - ρ ^ 2)) /
        √((ρ * nNorm + m₀ * √(1 - ρ ^ 2)) ^ 2 + (1 - ρ ^ 2) * bSq) - ρ < ε * (1 - ρ ^ 2) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith only [hρ0, hρ1]
  have hr : 0 < √(1 - ρ ^ 2) := sqrt_pos.mpr h1ρ
  set s := √bSq; set t := ρ / √(1 - ρ ^ 2); set ε' := ε * √2
  have ht0 : 0 ≤ t := div_nonneg hρ0 hr.le
  obtain ⟨hrep, hpsit⟩ := psi_ratio_eq hρ0 hρ1 hb (m₀ := m₀) (nNorm := nNorm)
  have h2 : ε / √2 = ε' / 2 := by
    dsimp [ε']; rw [div_eq_div_iff (sqrt_ne_zero'.mpr two_pos) (by norm_num),
      mul_assoc, mul_self_sqrt two_pos.le]
  have hhi_arg : t * (nNorm / s) + m₀ / s < t * √(1 + ε') + ε' / 2 := by
    linarith [mul_le_mul_of_nonneg_left hn.le ht0]
  have hlt_t : t < t * √(1 + ε') + ε' / 2 := by
    have h1 : 1 ≤ √(1 + ε') := (le_sqrt (by norm_num) (by positivity)).mpr
      (by linarith [mul_pos hε0 (sqrt_pos.mpr two_pos)])
    nlinarith only [ht0, h1, mul_pos hε0 (sqrt_pos.mpr two_pos)]
  have h1t : (1 + t ^ 2) ^ (-(3 / 2 : ℝ)) = (1 - ρ ^ 2) * √(1 - ρ ^ 2) := by
    rw [show 1 + t ^ 2 = (1 - ρ ^ 2)⁻¹ by
      dsimp [t]; rw [div_pow, sq_sqrt h1ρ.le]; field_simp [h1ρ.ne']; ring,
      inv_rpow h1ρ.le, rpow_neg h1ρ.le, inv_inv, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      rpow_add h1ρ, rpow_one, sqrt_eq_rpow]
  have hsq_add : √(1 + ε') - 1 ≤ ε' / 2 :=
    sub_le_iff_le_add'.mpr (sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [sq_nonneg ε']⟩)
  have hrt2 : ρ + √(1 - ρ ^ 2) ≤ √2 := le_sqrt_of_sq_le (by
    rw [add_sq, sq_sqrt h1ρ.le]; nlinarith only [sq_nonneg (ρ - √(1 - ρ ^ 2)), sq_sqrt h1ρ.le])
  have hub : psi (t * √(1 + ε') + ε' / 2) - psi t ≤ ε * (1 - ρ ^ 2) :=
    calc psi (t * √(1 + ε') + ε' / 2) - psi t
        ≤ (1 + t ^ 2) ^ (-(3 / 2 : ℝ)) * (t * √(1 + ε') + ε' / 2 - t) :=
            lemma_meanValue_a ht0 hlt_t
      _ ≤ (1 - ρ ^ 2) * √(1 - ρ ^ 2) * (t * (ε' / 2) + ε' / 2) :=
          h1t ▸ mul_le_mul_of_nonneg_left (by nlinarith only [ht0, hsq_add]) (by positivity)
      _ = (1 - ρ ^ 2) * ε' * (ρ + √(1 - ρ ^ 2)) / 2 := by dsimp [t]; field_simp [hr.ne']
      _ ≤ (1 - ρ ^ 2) * ε' * √2 / 2 := by gcongr
      _ = ε * (1 - ρ ^ 2) := by
          dsimp [ε']; rw [mul_assoc, mul_assoc, mul_self_sqrt two_pos.le]; ring
  have hlt := (sub_lt_sub_right (strictMono_psi hhi_arg) (psi t)).trans_le hub
  rwa [← hrep, hpsit] at hlt

private lemma cos_lower_strip_large_rho {ε ρ α β C sb : ℝ}
    (hε0 : 0 < ε) (hε_hi : ε < 57 / 1000) (hρ_lo : 1 / 10 < ρ) (hρ1 : ρ < 1)
    (hr : 0 < √(1 - ρ ^ 2)) (hα0 : 0 ≤ α) (hα : α ≤ 3 / 4) (hβ0 : 0 ≤ β) (hC0 : 0 ≤ C)
    (hsb95 : 95 / 100 < sb) (hsb_lb : 1 - β * ε ≤ sb)
    (hcs : α ^ 2 + β ^ 2 ≤ C ^ 2) (hgap : (11 / 20 + β + α / 2) * (57 / 1000) + C < 1) :
    ρ - ε * (1 - ρ ^ 2) ≤ psi (ρ / √(1 - ρ ^ 2) * sb - α * ε) := by
  set r := √(1 - ρ ^ 2)
  have hsq_sum : ρ ^ 2 + r ^ 2 = 1 := by rw [sq_sqrt (by nlinarith only [hρ_lo, hρ1])]; ring
  set c := ρ - ε * r ^ 2
  have hc_pos : 0 < c := by nlinarith only [hρ_lo, hε_hi, hsq_sum, sq_nonneg ρ]
  have hr1 : r ≤ 1 := sqrt_le_one.mpr (by linarith only [sq_nonneg ρ])
  have hu_pos : 0 < ρ / r * sb - α * ε := by
    rw [show ρ / r * sb - α * ε = (ρ * sb - α * ε * r) / r by field_simp [hr.ne']]
    exact div_pos (by nlinarith only [mul_lt_mul hρ_lo hsb95.le (by positivity) (by positivity),
      (by gcongr : α * ε * r ≤ (3 / 4) * (57 / 1000) * 1)]) hr
  have hcs_ineq : β * ρ + α * r ≤ C := by
    have h1 : (β * ρ + α * r) ^ 2 ≤ (α ^ 2 + β ^ 2) * (ρ ^ 2 + r ^ 2) := by
      nlinarith only [sq_nonneg (α * ρ - β * r)]
    rw [hsq_sum, mul_one] at h1; nlinarith only [h1, hcs, sq_nonneg (β * ρ + α * r - C), hC0]
  have hβC : β ≤ C := by
    by_contra hlt; push Not at hlt; nlinarith only [hlt, hcs, sq_nonneg α, hC0, hβ0]
  have hlin_pos : 0 ≤ ρ * (1 - β * ε) - α * ε * r := by
    have h1 : α * ε * r ≤ (3 / 4) * (57 / 1000) * 1 := by gcongr
    have h2 : β * ε ≤ 1 * (57 / 1000) :=
      mul_le_mul (by linarith only [hβC, hgap, hα0, hβ0]) hε_hi.le hε0.le (by norm_num)
    nlinarith only [h1, h2, hρ_lo]
  have hprod_ge : c ≤ (1 + ρ * ε - (11 / 20 : ℝ) * ε ^ 2) * (ρ * (1 - β * ε) - α * ε * r) := by
    have h1 : β * ρ ^ 2 + α * ρ * r ≤ β + α / 2 := by
      nlinarith only [hβ0, hα0, hsq_sum, sq_nonneg r, sq_nonneg (ρ - r)]
    have hid : (1 + ρ * ε - (11 / 20 : ℝ) * ε ^ 2) * (ρ * (1 - β * ε) - α * ε * r) - c =
        ε * ((1 - (β * ρ + α * r)) - ε * ((11 / 20) * ρ + β * ρ ^ 2 + α * ρ * r) +
          (11 / 20) * ε ^ 2 * (β * ρ + α * r)) := by dsimp [c]; linear_combination ε * hsq_sum
    have h2 : ε * ((11 / 20) * ρ + β * ρ ^ 2 + α * ρ * r) ≤ (57 / 1000) * (11 / 20 + β + α / 2) :=
      mul_le_mul hε_hi.le (by linarith only [hρ1, h1]) (by positivity) (by norm_num)
    linarith only [hid, mul_nonneg hε0.le (by linarith only [hcs_ineq, h2, hgap,
      (by positivity : 0 ≤ (11 / 20 : ℝ) * ε ^ 2 * (β * ρ + α * r))] :
      0 ≤ (1 - (β * ρ + α * r)) - ε * ((11 / 20) * ρ + β * ρ ^ 2 + α * ρ * r) +
        (11 / 20) * ε ^ 2 * (β * ρ + α * r))]
  have hsqrt_fac : (1 + ρ * ε - (11 / 20 : ℝ) * ε ^ 2) ^ 2 ≤ 1 + 2 * ρ * ε - ε ^ 2 * r ^ 2 := by
    have hd : (1 + 2 * ρ * ε - ε ^ 2 * r ^ 2) - (1 + ρ * ε - (11 / 20 : ℝ) * ε ^ 2) ^ 2 =
        ε ^ 2 * ((1 / 10 : ℝ) + (11 / 10 : ℝ) * ρ * ε - (121 / 400 : ℝ) * ε ^ 2) := by
      linear_combination -ε ^ 2 * hsq_sum
    linarith only [hd, mul_nonneg (sq_nonneg ε) (by nlinarith only [hε0, hε_hi, hρ_lo] :
      0 ≤ (1 / 10 : ℝ) + (11 / 10 : ℝ) * ρ * ε - (121 / 400 : ℝ) * ε ^ 2)]
  have hsq3 : c ^ 2 ≤ (1 + 2 * ρ * ε - ε ^ 2 * r ^ 2) * (ρ * sb - α * ε * r) ^ 2 :=
    ((pow_le_pow_left₀ hc_pos.le hprod_ge 2).trans_eq (mul_pow _ _ 2)).trans (mul_le_mul hsqrt_fac
      (pow_le_pow_left₀ hlin_pos (by nlinarith only [hsb_lb, hρ_lo]) 2) (sq_nonneg _)
      (le_trans (sq_nonneg _) hsqrt_fac))
  have h1c : 1 - c ^ 2 = r ^ 2 * (1 + 2 * ρ * ε - ε ^ 2 * r ^ 2) := by
    dsimp [c]; linear_combination -hsq_sum
  set u := ρ / r * sb - α * ε
  have hsq_u : c ^ 2 * (1 + u ^ 2) ≤ u ^ 2 := by
    have hmul := div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hsq3 (sq_nonneg r)).trans_eq (by rw [← mul_assoc, ← h1c]))
      (sq_pos_of_pos hr).le
    rw [mul_div_cancel_left₀ _ (sq_pos_of_pos hr).ne', mul_div_assoc, ← div_pow,
      show (ρ * sb - α * ε * r) / r = u by dsimp [u]; field_simp [hr.ne']] at hmul
    linarith only [hmul]
  rw [show 1 - ρ ^ 2 = r ^ 2 by linarith only [hsq_sum]]
  refine (psi_apply u ▸ le_div_iff₀ (sqrt_pos.mpr (by positivity))).mpr ?_
  calc c * √(1 + u ^ 2) = √(c ^ 2 * (1 + u ^ 2)) := by
        conv_lhs => rw [← sqrt_sq hc_pos.le, ← sqrt_mul (sq_nonneg c)]
    _ ≤ u := sqrt_le_iff.mpr ⟨hu_pos.le, hsq_u⟩

private lemma cos_lower_strip_det {ε ρ m₀ nNorm bSq α β b C : ℝ}
    (hε : ε ∈ Ioo 0 (57 / 1000 : ℝ)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hb : 0 < bSq)
    (hm : -(α * ε) < m₀ / √bSq) (hn : √(1 - b) < nNorm / √bSq)
    (hα0 : 0 ≤ α) (hα : α ≤ 3 / 4) (hβ0 : 0 ≤ β) (hb0 : 0 ≤ b) (hb_hi : b ≤ ε * √2)
    (hsqrt_lb : 1 - β * ε ≤ √(1 - b)) (hcs : α ^ 2 + β ^ 2 ≤ C ^ 2) (hC0 : 0 ≤ C)
    (hgap : (11 / 20 + β + α / 2) * (57 / 1000 : ℝ) + C < 1) :
    ρ - ε * (1 - ρ ^ 2) <
      (ρ * nNorm + m₀ * √(1 - ρ ^ 2)) /
        √((ρ * nNorm + m₀ * √(1 - ρ ^ 2)) ^ 2 + (1 - ρ ^ 2) * bSq) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith only [hρ0, hρ1]
  have hr : 0 < √(1 - ρ ^ 2) := sqrt_pos.mpr h1ρ; set s := √bSq; set t := ρ / √(1 - ρ ^ 2)
  have ht0 : 0 ≤ t := div_nonneg hρ0 hr.le
  obtain ⟨hrep, hpsit⟩ := psi_ratio_eq hρ0 hρ1 hb (m₀ := m₀) (nNorm := nNorm)
  have hlo_arg : t * √(1 - b) - α * ε < t * (nNorm / s) + m₀ / s := by
    linarith only [mul_le_mul_of_nonneg_left hn.le ht0, hm]
  have hs2 : √2 < (1415 / 1000 : ℝ) := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hb_num : b < 85 / 1000 := hb_hi.trans_lt (by nlinarith only [hε.1, hε.2, hs2])
  suffices hsuff : ρ - ε * (1 - ρ ^ 2) ≤ psi (t * √(1 - b) - α * ε) by
    rw [hrep]; exact hsuff.trans_lt (strictMono_psi hlo_arg)
  by_cases hρ_small : ρ ≤ 1 / 10
  · have hr_ge : (99 / 100 : ℝ) ≤ √(1 - ρ ^ 2) :=
      le_sqrt_of_sq_le (by nlinarith only [hρ0, hρ_small])
    have ht_le : t ≤ 11 / 100 := by
      dsimp [t]; rw [div_le_iff₀ hr]
      linarith only [hρ_small, mul_le_mul_of_nonneg_left hr_ge (by norm_num : (0 : ℝ) ≤ 11 / 100)]
    have hs1b_ge : (95 / 100 : ℝ) ≤ √(1 - b) := le_sqrt_of_sq_le (by linarith only [hb_num])
    have h1m : 1 - √(1 - b) ≤ (52 / 100 : ℝ) * b := by
      have hp : 0 < 1 + √(1 - b) := by positivity
      rw [show 1 - √(1 - b) = b / (1 + √(1 - b)) by
          rw [eq_div_iff hp.ne']
          linear_combination -sq_sqrt (by linarith only [hb_num] : 0 ≤ 1 - b),
        div_le_iff₀ hp]
      nlinarith only [hs1b_ge, hb0]
    have hmv := psi_sub_psi_le (by
      nlinarith only [ht0, sqrt_le_one.mpr (by linarith only [hb0] : 1 - b ≤ 1), hα0, hε.1] :
      t * √(1 - b) - α * ε ≤ t)
    have hprod : t * (1 - √(1 - b)) ≤ (11 / 100) * ((52 / 100) * (1415 / 1000 * ε)) :=
      mul_le_mul ht_le (by nlinarith only [h1m, hε.1, hs2, hb_hi])
        (sub_nonneg.mpr (sqrt_le_one.mpr (by linarith only [hb0]))) (by norm_num)
    have hfin : psi t - psi (t * √(1 - b) - α * ε) ≤ ε * (1 - ρ ^ 2) := by
      linarith only [hmv, hprod, mul_le_mul_of_nonneg_right hα hε.1.le, hε.1,
        mul_le_mul_of_nonneg_left (by nlinarith only [hρ0, hρ_small] :
          (99 / 100 : ℝ) ≤ 1 - ρ ^ 2) hε.1.le,
        show t - (t * √(1 - b) - α * ε) = t * (1 - √(1 - b)) + α * ε by ring]
    rw [hpsit] at hfin; linarith only [hfin]
  · push Not at hρ_small
    exact cos_lower_strip_large_rho hε.1 hε.2 hρ_small hρ1 hr hα0 hα hβ0 hC0
      ((lt_sqrt (by norm_num)).mpr (by linarith only [hb_num])) hsqrt_lb hcs hgap

private lemma lemma_cosineConcentration_lt {ε ρ m₀ nNorm bSq : ℝ}
    (hε : ε ∈ Ioo 0 (57 / 1000 : ℝ)) (hρ : |ρ| < 1) (hb : 0 < bSq)
    (hm_hi : (if 0 ≤ ρ then m₀ else -m₀) / √bSq < ε / √2)
    (hm_lo : -((3 / 4 : ℝ) * ε) < (if 0 ≤ ρ then m₀ else -m₀) / √bSq)
    (hstrip : √(1 - ε) < nNorm / √bSq ∨ -(ε / 2) < (if 0 ≤ ρ then m₀ else -m₀) / √bSq)
    (hn1 : √(1 - ε * √2) < nNorm / √bSq) (hn2 : nNorm / √bSq < √(1 + ε * √2)) :
    |(ρ * nNorm + m₀ * √(1 - ρ ^ 2)) /
        √((ρ * nNorm + m₀ * √(1 - ρ ^ 2)) ^ 2 + (1 - ρ ^ 2) * bSq) - ρ| < ε * (1 - ρ ^ 2) := by
  have hnonneg : ∀ {ρ' m₀' : ℝ}, 0 ≤ ρ' → ρ' < 1 → m₀' / √bSq < ε / √2 →
      -((3 / 4 : ℝ) * ε) < m₀' / √bSq → (√(1 - ε) < nNorm / √bSq ∨ -(ε / 2) < m₀' / √bSq) →
      |(ρ' * nNorm + m₀' * √(1 - ρ' ^ 2)) /
          √((ρ' * nNorm + m₀' * √(1 - ρ' ^ 2)) ^ 2 + (1 - ρ' ^ 2) * bSq) - ρ'| <
        ε * (1 - ρ' ^ 2) := fun {ρ' m₀'} h0 h1 hhi hlo hst ↦ by
    have hub := cos_upper_bound_det hε.1 h0 h1 hb hhi hn2
    have hs2 : √2 < (1415 / 1000 : ℝ) := (sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hlb : ρ' - ε * (1 - ρ' ^ 2) < (ρ' * nNorm + m₀' * √(1 - ρ' ^ 2)) /
        √((ρ' * nNorm + m₀' * √(1 - ρ' ^ 2)) ^ 2 + (1 - ρ' ^ 2) * bSq) := by
      rcases hst with h1s | h2s
      · exact cos_lower_strip_det (α := 3 / 4) (β := 52 / 100) (C := 913 / 1000) hε h0 h1 hb hlo
          h1s (by norm_num) (by norm_num) (by norm_num) hε.1.le (le_mul_of_one_le_right hε.1.le
          ((le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)))
          (le_sqrt_of_sq_le (by nlinarith only [hε.1, hε.2]))
          (by norm_num) (by norm_num) (by norm_num)
      · exact cos_lower_strip_det (α := 1 / 2) (β := 73 / 100) (C := 885 / 1000) hε h0 h1 hb
          (by linarith) hn1 (by norm_num) (by norm_num) (by norm_num)
          (mul_nonneg hε.1.le (sqrt_nonneg 2)) le_rfl
          (le_sqrt_of_sq_le (by nlinarith only [hε.1, hε.2, hs2]))
          (by norm_num) (by norm_num) (by norm_num)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  rcases le_or_gt 0 ρ with hρ0 | hρ0
  · simp only [hρ0, ↓reduceIte] at hm_hi hm_lo hstrip
    exact hnonneg hρ0 (abs_lt.mp hρ).2 hm_hi hm_lo hstrip
  · simp only [not_le.mpr hρ0, ↓reduceIte] at hm_hi hm_lo hstrip
    have hlt := hnonneg (neg_pos.mpr hρ0).le (by linarith [(abs_lt.mp hρ).1]) hm_hi hm_lo hstrip
    have hsym : (-ρ * nNorm + -m₀ * √(1 - (-ρ) ^ 2)) /
          √((-ρ * nNorm + -m₀ * √(1 - (-ρ) ^ 2)) ^ 2 + (1 - (-ρ) ^ 2) * bSq) - -ρ =
        -((ρ * nNorm + m₀ * √(1 - ρ ^ 2)) /
          √((ρ * nNorm + m₀ * √(1 - ρ ^ 2)) ^ 2 + (1 - ρ ^ 2) * bSq) - ρ) := by
      rw [show -ρ * nNorm + -m₀ * √(1 - (-ρ) ^ 2) = -(ρ * nNorm + m₀ * √(1 - ρ ^ 2)) by
        rw [neg_sq]; ring, neg_sq, neg_sq, neg_div]; ring
    rwa [hsym, abs_neg, neg_sq] at hlt

/-- **Repaired deterministic cosine concentration (`lemma:cosineConcentration`)**: for all
`ε ∈ (0, 0.08]` and `ρ ∈ [-1, 1]`, using the two-strip condition
`√(1 - ε / √2) < nNorm / √bSq ∨ -(1/2) * (ε / √2) < m_signed / √bSq`. -/
theorem lemma_cosineConcentration {ε ρ m₀ nNorm bSq : ℝ}
    (hε : ε ∈ Ioc 0 (0.08 : ℝ)) (hρ : ρ ∈ Icc (-1 : ℝ) 1) (hb : 0 < bSq)
    (hm_hi : (if 0 ≤ ρ then m₀ else -m₀) / √bSq < ε / 2)
    (hm_lo : -((3 / 4 : ℝ) * (ε / √2)) < (if 0 ≤ ρ then m₀ else -m₀) / √bSq)
    (hstrip : √(1 - ε / √2) < nNorm / √bSq ∨
      -((1 / 2 : ℝ) * (ε / √2)) < (if 0 ≤ ρ then m₀ else -m₀) / √bSq)
    (hn1 : √(1 - ε) < nNorm / √bSq) (hn2 : nNorm / √bSq < √(1 + ε)) :
    |(ρ * nNorm + m₀ * √(1 - ρ ^ 2)) /
        √((ρ * nNorm + m₀ * √(1 - ρ ^ 2)) ^ 2 + (1 - ρ ^ 2) * bSq) - ρ| ≤
      (ε / √2) * (1 - ρ ^ 2) := by
  have hs2 : 0 < √2 := sqrt_pos.mpr two_pos
  have hs2_lt : (80 : ℝ) < 57 * √2 := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 80), ← sqrt_sq (by positivity : (0 : ℝ) ≤ 57 * √2),
      mul_pow, sq_sqrt two_pos.le]; exact sqrt_lt_sqrt (by positivity) (by norm_num)
  have hε' : ε / √2 ∈ Ioo 0 (57 / 1000 : ℝ) :=
    ⟨div_pos hε.1 hs2, (div_lt_iff₀ hs2).mpr (by linarith [hε.2, hs2_lt])⟩
  have hn_pos : 0 < nNorm := (div_pos_iff_of_pos_right (sqrt_pos.mpr hb)).mp
    ((sqrt_pos.mpr (by linarith [hε.2])).trans hn1)
  rcases eq_or_lt_of_le (abs_le.mpr hρ) with hρ_eq | hρ_lt
  · have h1ρ : 1 - ρ ^ 2 = 0 := by rw [← sq_abs ρ, hρ_eq, one_pow, sub_self]
    have hden : √((ρ * nNorm + m₀ * √(1 - ρ ^ 2)) ^ 2 + (1 - ρ ^ 2) * bSq) = nNorm := by
      rw [h1ρ, sqrt_zero, mul_zero, add_zero, zero_mul, add_zero, sqrt_sq_eq_abs, abs_mul, hρ_eq,
        one_mul, abs_of_pos hn_pos]
    rw [hden, h1ρ, sqrt_zero, mul_zero, add_zero, mul_div_cancel_right₀ ρ hn_pos.ne', sub_self,
      abs_zero, mul_zero]
  · rw [← show (ε / √2) / √2 = ε / 2 by rw [div_div, mul_self_sqrt two_pos.le]] at hm_hi
    rw [← div_mul_cancel₀ ε hs2.ne'] at hn1 hn2
    exact (lemma_cosineConcentration_lt hε' hρ_lt hb hm_hi hm_lo
      (hstrip.imp_right fun h ↦ by linarith) hn1 hn2).le

end DeterministicCosine

/-! ### 3. Cosine concentration and JL (`thm:cosineConcentration`, `thm:cosineSimilairtyJL`) -/
section CosineConcentrationAndJL

private lemma measurable_cosineSimilarity_proj {q n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    Measurable fun Q : Fin q → Fin n → ℝ ↦
      cosineSimilarity (gaussianProjectionLinearMap Q x) (gaussianProjectionLinearMap Q y) :=
  (show Measurable fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) ↦
      cosineSimilarity p.1 p.2 from by simp_rw [cosineSimilarity_def]; measurability).comp
    ((measurable_gaussianProjectionLinearMap x).prodMk (measurable_gaussianProjectionLinearMap y))

/-- **Erratum #3 (`thm:cosineConcentration`)**: the literal `≥ ε * (1 - ρ ^ 2)` statement fails
when `|ρ| = 1` (`q = 10000`, `n = 2`, `x = y = e₀`, `ε = 1 / 20`). -/
theorem thm_cosineConcentration_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let ε : ℝ := 1 / 20
    let ρ := cosineSimilarity x y
    x ≠ 0 ∧ y ≠ 0 ∧ ε ∈ Ioo 0 (0.055 : ℝ) ∧
      (4 + ε ^ 2) * (1 + ε ^ 2 / (2 * (1 + ε * √2))) ^ (-((10000 : ℕ) : ℝ) / 2) <
        (jlGaussianMatrixMeasure 10000 2).real
          {Q | ε * (1 - ρ ^ 2) ≤
            |cosineSimilarity (gaussianProjectionLinearMap Q x)
              (gaussianProjectionLinearMap Q y) - ρ|} := by
  intro x y ε ρ
  have hx : x ≠ 0 := fun h ↦ by simpa [x] using congrArg (fun v : _ ↦ v 0) h
  have hρ : ρ = 1 := cosineSimilarity_self_of_ne_zero hx
  have hlhs : (jlGaussianMatrixMeasure 10000 2).real {Q | ε * (1 - ρ ^ 2) ≤
      |cosineSimilarity (gaussianProjectionLinearMap Q x)
        (gaussianProjectionLinearMap Q y) - ρ|} = 1 := by
    rw [show {Q : Fin 10000 → Fin 2 → ℝ | ε * (1 - ρ ^ 2) ≤
        |cosineSimilarity (gaussianProjectionLinearMap Q x)
          (gaussianProjectionLinearMap Q y) - ρ|} = univ by ext Q; simp [hρ, abs_nonneg],
      probReal_univ]
  set c : ℝ := ε ^ 2 / (2 * (1 + ε * √2))
  have hs2 : √2 < (3 / 2 : ℝ) := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hc : 1 / 880 < c := by dsimp [c, ε]; rw [lt_div_iff₀ (by positivity)]; nlinarith [hs2]
  have hpow : (5 : ℝ) < (1 + c) ^ 5000 :=
    calc (5 : ℝ) < 1 + (5000 : ℕ) * (1 / 880 : ℝ) := by norm_num
      _ ≤ (1 + (1 / 880 : ℝ)) ^ 5000 := one_add_mul_le_pow (by norm_num) 5000
      _ ≤ (1 + c) ^ 5000 := pow_le_pow_left₀ (by norm_num) (by linarith) 5000
  have hrpow : (1 + c) ^ (-((10000 : ℕ) : ℝ) / 2) < 1 / 5 := by
    rw [show (-((10000 : ℕ) : ℝ) / 2) = -((5000 : ℕ) : ℝ) by norm_num, rpow_neg (by positivity),
      rpow_natCast]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; exact hpow)
  exact ⟨hx, hx, ⟨by dsimp [ε]; norm_num, by dsimp [ε]; norm_num⟩, by
    rw [hlhs]; nlinarith only [hrpow, show (0 : ℝ) < 4 + ε ^ 2 by dsimp [ε]; norm_num,
      show 4 + ε ^ 2 < 5 by dsimp [ε]; norm_num]⟩

private lemma cosineConcentration_ext_good {q n : ℕ} (hq : 2 ≤ q)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0)
    {ε : ℝ} (hε : ε ∈ Ioo 0 (0.055 : ℝ)) :
    let ρ := cosineSimilarity x y
    let good : Set (Fin q → Fin n → ℝ) := {Q |
      |cosineSimilarity (gaussianProjectionLinearMap Q x)
        (gaussianProjectionLinearMap Q y) - ρ| < ε * (1 - ρ ^ 2) ∨
      (|ρ| = 1 ∧ cosineSimilarity (gaussianProjectionLinearMap Q x)
        (gaussianProjectionLinearMap Q y) = ρ)}
    (jlGaussianMatrixMeasure q n).real goodᶜ ≤
      (4 + ε ^ 2) * (1 + ε ^ 2 / (2 * (1 + ε * √2))) ^ (-(q : ℝ) / 2) := by
  intro ρ good; have hε0 : 0 < ε := hε.1; have hq0 : 0 < q := by omega
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < q - 1 := by linarith
  obtain ⟨hM, hN, _, hpair, _, _, hae_cos⟩ := representationTheorem hq0 hx hy
  set M := rotVecM hq0 x y (q := q); set N := rotVecN y (q := q); set P := extProjMeasure q n
  let _ := isProbabilityMeasure_chiSquaredMeasure hq1.le
  let _ := isProbabilityMeasure_chiSquaredMeasure (Nat.cast_pos.mpr hq0).le
  have hmc := measurable_cosineSimilarity_proj (q := q) x y
  have hfst : (jlGaussianMatrixMeasure q n).real goodᶜ = P.real (Prod.fst ⁻¹' goodᶜ) := by
    have hgm : MeasurableSet good :=
      ((continuous_abs.measurable.comp (hmc.sub measurable_const)) measurableSet_Iio).union
        ((MeasurableSet.const (|ρ| = 1)).inter (hmc (measurableSet_singleton ρ)))
    rw [measureReal_def, measureReal_def,
      ← (measurePreserving_fst_extProjMeasure q n).measure_preimage hgm.compl.nullMeasurableSet]
  rw [hfst]
  rcases (abs_cosineSimilarity_le_one x y).eq_or_lt with hρ_eq | hρ_lt
  · have hnull : P (Prod.fst ⁻¹' goodᶜ) = 0 := by
      refine measure_mono_null ?_
        (ae_iff.mp (hae_cos.and (ae_ne_zero_of_multivariateGaussian hq0 hN)))
      intro p hp ⟨hcos_eq, hN0⟩; refine hp (Or.inr ⟨hρ_eq, ?_⟩)
      have h1ρ : 1 - ρ ^ 2 = 0 := by rw [← sq_abs ρ, hρ_eq, one_pow, sub_self]
      rw [cosineSimilarity_gaussianProjectionLinearMap hq0, hcos_eq, h1ρ, sqrt_zero, mul_zero,
        add_zero, zero_mul, add_zero, sqrt_sq_eq_abs, abs_mul, hρ_eq, one_mul,
        abs_of_pos (norm_pos_iff.mpr hN0), mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hN0)]
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact mul_nonneg (by positivity) (rpow_nonneg (add_nonneg zero_le_one
      (div_nonneg (sq_nonneg ε) (by nlinarith only [hε0, sqrt_nonneg 2]))) _)
  · let M₀ := fun p ↦ M p ⟨0, hq0⟩; let Bsq := fun p ↦ subvecTailNormSq (M p)
    let M_s := fun p ↦ if 0 ≤ ρ then M₀ p else -M₀ p
    have hM₀ := hasLaw_head_of_multivariateGaussian hq0 hM
    have hB := hasLaw_subvecTailNormSq_of_multivariateGaussian hq0 hM
    have hIndMB := indepFun_head_subvecTailNormSq_of_multivariateGaussian hq0 hM
    have hNsq := hasLaw_norm_sq_of_multivariateGaussian hN
    have hIndBN := indepFun_subvecTailNormSq_normSq hq0 hpair
    have hIndMN : IndepFun M₀ (fun p ↦ (Bsq p, ‖N p‖ ^ 2)) P :=
      (indepFun_head_with_tail_N hq0 hpair).comp measurable_id
        (measurable_fst.prodMk ((continuous_norm.pow 2).measurable.comp measurable_snd))
    have ⟨hMs, hIndMsB, hIndMsBN⟩ : HasLaw M_s (gaussianReal 0 1) P ∧ IndepFun M_s Bsq P ∧
        IndepFun M_s (fun p ↦ (Bsq p, ‖N p‖ ^ 2)) P := by
      rcases le_or_gt 0 ρ with hρ0 | hρ0
      · simp only [M_s, hρ0, ↓reduceIte]; exact ⟨hM₀, hIndMB, hIndMN⟩
      · simp only [M_s, not_le.mpr hρ0, ↓reduceIte]
        exact ⟨hasLaw_neg_gaussian hM₀, hIndMB.comp measurable_neg measurable_id,
          hIndMN.comp measurable_neg measurable_id⟩
    have hIndNB : IndepFun N Bsq P :=
      (indepFun_head_tail_with_N hq0 hpair).symm.comp measurable_id measurable_snd
    let E₁ := {p | ε / √2 ≤ M_s p / √(Bsq p)}
    let E₂ := {p | M_s p / √(Bsq p) ≤ -((3 / 4 : ℝ) * ε)}
    let E₃ := {p | √(1 + ε * √2) ≤ ‖N p‖ / √(Bsq p) ∨ ‖N p‖ / √(Bsq p) ≤ √(1 - ε * √2)}
    let E₄ := {p | M_s p / √(Bsq p) ≤ -(ε / 2) ∧ ‖N p‖ ^ 2 ≤ (1 - ε) * Bsq p}
    have hsub : Prod.fst ⁻¹' goodᶜ ≤ᵐ[P] E₁ ∪ E₂ ∪ E₃ ∪ E₄ := by
      refine (hae_cos.and ((hB.ae_iff measurableSet_Ioi.mem).mpr
        (ae_pos_chiSquaredMeasure hq1))).mono fun p ⟨hcos_eq, hB_pos⟩ hbad ↦ ?_
      by_contra hnot
      simp only [E₁, E₂, E₃, E₄, mem_union, mem_ofPred_eq, not_or, not_le, not_and] at hnot
      rcases hnot with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have hstrip : √(1 - ε) < ‖N p‖ / √(Bsq p) ∨ -(ε / 2) < M_s p / √(Bsq p) := by
        by_cases hm : -(ε / 2) < M_s p / √(Bsq p); · exact Or.inr hm
        · left; push Not at hm; rw [lt_div_iff₀ (sqrt_pos.mpr hB_pos)]
          have hsq := sqrt_lt_sqrt (mul_nonneg (by linarith [hε.2]) hB_pos.le) (h4 hm)
          rwa [sqrt_mul (by linarith [hε.2]), sqrt_sq (norm_nonneg _)] at hsq
      dsimp only [M_s, M₀, Bsq] at h1 h2 h3 hstrip
      simp only [subvecTailNormSq_def] at h1 h2 h3 hstrip
      apply hbad; left; rw [cosineSimilarity_gaussianProjectionLinearMap hq0, hcos_eq]
      exact lemma_cosineConcentration_lt ⟨hε0, hε.2.trans (by norm_num)⟩ hρ_lt
        (subvecTailNormSq_def (M p) ▸ hB_pos) h1 h2 hstrip h3.2 h3.1
    have hE₁ : P.real E₁ ≤ (1 / 2) * (1 + ε ^ 2 / 2) ^ (-(((q : ℝ) - 1) / 2)) := by
      have h := tailBound1_half_ge hq (div_nonneg hε0.le (sqrt_nonneg 2)) hMs hB hIndMsB
      rw [← h.1] at h; exact h.2.trans_eq (by rw [div_pow, sq_sqrt two_pos.le])
    have hE₂ : P.real E₂ ≤ (1 / 2) * (1 + ε ^ 2 / 2) ^ (-(((q : ℝ) - 1) / 2)) :=
      (tailBound1_half_ge hq (mul_nonneg (by norm_num) hε0.le) hMs hB hIndMsB).2.trans
        (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity)
          (by nlinarith only [sq_nonneg ε]) (by linarith)) (by norm_num))
    have hs2_lt : √2 < 3 / 2 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hE₃ : P.real E₃ ≤ 2 * (1 + ε ^ 2 / (2 * (1 + ε * √2))) ^ (-(q : ℝ) / 2) := by
      have hε' : ε * √2 ∈ Ioo 0 1 :=
        ⟨mul_pos hε0 (sqrt_pos.mpr two_pos), by nlinarith only [hε0, hε.2, hs2_lt]⟩
      have heq : (ε * √2) ^ 2 / (4 * (1 + ε * √2)) = ε ^ 2 / (2 * (1 + ε * √2)) := by
        rw [mul_pow, sq_sqrt two_pos.le]
        field_simp [show (1 : ℝ) + ε * √2 ≠ 0 by nlinarith only [hε0, sqrt_nonneg 2]]; ring
      exact (measureReal_union_le _ _).trans
        ((cor_sumConcentration_le hq hε' hN hB hIndNB).trans_eq (by rw [heq]))
    have hE₄ : P.real E₄ ≤ (1 / 2) * (1 + ε ^ 2 / 2) ^ (-(((q : ℝ) - 1) / 2)) := by
      refine (joint_head_tail_normSq_le hq (a := ε / 2) (b := ε) (lam := ε / 4)
        (by linarith [hε0]) (by linarith [hε0]) (by nlinarith only [hε0, hε.2])
        hMs hB hNsq hIndBN hIndMsBN).trans ?_
      rw [show 1 + (ε / 2) ^ 2 - 2 * (ε / 4) * (1 - ε) = 1 - ε / 2 + 3 / 4 * ε ^ 2 by ring,
        show 1 + 2 * (ε / 4) = 1 + ε / 2 by ring,
        show -(q : ℝ) / 2 = -(((q : ℝ) - 1) / 2) + -(1 / 2 : ℝ) by ring,
        rpow_add (by linarith [hε0] : 0 < 1 + ε / 2)]
      have hp1 : (1 + ε / 2) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        rpow_le_one_of_one_le_of_nonpos (by linarith [hε0]) (by norm_num)
      have hnn1 : 0 ≤ 1 - ε / 2 + 3 / 4 * ε ^ 2 := by nlinarith only [hε0, hε.2]
      have hprod : (1 - ε / 2 + 3 / 4 * ε ^ 2) ^ (-(((q : ℝ) - 1) / 2)) *
          (1 + ε / 2) ^ (-(((q : ℝ) - 1) / 2)) ≤ (1 + ε ^ 2 / 2) ^ (-(((q : ℝ) - 1) / 2)) := by
        rw [← mul_rpow hnn1 (by linarith [hε0] : 0 ≤ 1 + ε / 2)]
        exact rpow_le_rpow_of_nonpos (by positivity)
          (by nlinarith only [pow_nonneg hε0.le 3]) (by linarith)
      have hmul_le := (mul_le_of_le_one_right (mul_nonneg (rpow_nonneg hnn1 _)
        (rpow_nonneg (by linarith [hε0]) _)) hp1).trans hprod
      nlinarith only [hmul_le]
    have hfront : (2 : ℝ) * (1 + ε ^ 2 / 2) ^ (-(((q : ℝ) - 1) / 2)) ≤
        (2 + ε ^ 2) * (1 + ε ^ 2 / (2 * (1 + ε * √2))) ^ (-(q : ℝ) / 2) := by
      have h12 : (1 + ε ^ 2 / 2) ^ (1 / 2 : ℝ) ≤ 1 + ε ^ 2 / 2 := by
        simpa using rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ε])
          (by norm_num : (1 / 2 : ℝ) ≤ 1)
      have hbase : (1 + ε ^ 2 / 2) ^ (-(q : ℝ) / 2) ≤
          (1 + ε ^ 2 / (2 * (1 + ε * √2))) ^ (-(q : ℝ) / 2) := by
        refine rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
        gcongr; exact le_mul_of_one_le_right zero_le_two (by nlinarith only [hε0, sqrt_nonneg 2])
      rw [show -(((q : ℝ) - 1) / 2) = (1 / 2 : ℝ) + -(q : ℝ) / 2 by ring,
        rpow_add (by positivity : 0 < 1 + ε ^ 2 / 2)]
      nlinarith only [h12, hbase, (by positivity : 0 ≤ (1 + ε ^ 2 / 2) ^ (-(q : ℝ) / 2)),
        (by positivity : 0 ≤ (1 + ε ^ 2 / 2))]
    have hP_sub : P.real (Prod.fst ⁻¹' goodᶜ) ≤ P.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄) := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    linarith only [hP_sub, measureReal_union_le (μ := P) (E₁ ∪ E₂ ∪ E₃) E₄,
      measureReal_union_le (μ := P) (E₁ ∪ E₂) E₃, measureReal_union_le (μ := P) E₁ E₂,
      hE₁, hE₂, hE₃, hE₄, hfront,
      (by positivity : (0 : ℝ) ≤ (1 + ε ^ 2 / 2) ^ (-(((q : ℝ) - 1) / 2)))]

private lemma one_le_cosine_rhs {q : ℕ} (hq : q < 2) {ε : ℝ} (hε : ε ∈ Ioo 0 (0.055 : ℝ)) :
    1 ≤ (4 + ε ^ 2) * (1 + ε ^ 2 / (2 * (1 + ε * √2))) ^ (-(q : ℝ) / 2) := by
  have hε0 : 0 < ε := hε.1
  have hden : 2 ≤ 2 * (1 + ε * √2) := by nlinarith only [hε0, sqrt_nonneg 2]
  have hr1 : 1 ≤ 1 + ε ^ 2 / (2 * (1 + ε * √2)) :=
    le_add_of_nonneg_right (div_nonneg (sq_nonneg ε) (by linarith))
  have hdiv_le : ε ^ 2 / (2 * (1 + ε * √2)) ≤ 1 / 2 :=
    (div_le_div_of_nonneg_left (sq_nonneg ε) (by norm_num) hden).trans
      (by nlinarith only [hε0, hε.2])
  have hr4 : 1 + ε ^ 2 / (2 * (1 + ε * √2)) ≤ 4 + ε ^ 2 := by linarith only [hdiv_le, sq_nonneg ε]
  have hpow : (1 + ε ^ 2 / (2 * (1 + ε * √2))) ^ (-1 : ℝ) ≤
      (1 + ε ^ 2 / (2 * (1 + ε * √2))) ^ (-(q : ℝ) / 2) :=
    rpow_le_rpow_of_exponent_le hr1 (by
      have : (q : ℝ) ≤ 1 := by exact_mod_cast (by omega : q ≤ 1)
      linarith)
  rw [rpow_neg_one] at hpow
  exact (le_mul_inv_iff₀ (by linarith)).mpr (by linarith) |>.trans
    (mul_le_mul_of_nonneg_left hpow (by positivity))

/-- **Strict-deviation finite-sample cosine concentration (`thm:cosineConcentration`)**:
holds for all `q, n`, nonzero `x, y`, and `ε ∈ (0, 0.055)` (including `|ρ| = 1`). -/
theorem thm_cosineConcentration_lt {q n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) {ε : ℝ} (hε : ε ∈ Ioo 0 (0.055 : ℝ)) :
    let ρ := cosineSimilarity x y
    (jlGaussianMatrixMeasure q n).real
        {Q | ε * (1 - ρ ^ 2) <
          |cosineSimilarity (gaussianProjectionLinearMap Q x)
            (gaussianProjectionLinearMap Q y) - ρ|} ≤
      (4 + ε ^ 2) * (1 + ε ^ 2 / (2 * (1 + ε * √2))) ^ (-(q : ℝ) / 2) := by
  intro ρ
  rcases le_or_gt 2 q with hq2 | hq2
  · refine (measureReal_mono fun Q hQ ↦ ?_).trans (cosineConcentration_ext_good hq2 hx hy hε)
    simp only [mem_compl_iff, mem_ofPred_eq, not_or, not_lt, not_and] at hQ ⊢
    refine ⟨hQ.le, fun h1 heq ↦ ?_⟩
    rw [heq, sub_self, abs_zero, show 1 - ρ ^ 2 = 0 by rw [← sq_abs ρ, h1, one_pow, sub_self],
      mul_zero] at hQ; exact lt_irrefl 0 hQ
  · let _ := isProbabilityMeasure_jlGaussianMatrixMeasure q n
    exact measureReal_le_one.trans (one_le_cosine_rhs hq2 hε)

/-- **Non-strict finite-sample cosine concentration (`thm:cosineConcentration`, `|ρ| < 1`)**. -/
theorem thm_cosineConcentration {q n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) (hρ : |cosineSimilarity x y| < 1)
    {ε : ℝ} (hε : ε ∈ Ioo 0 (0.055 : ℝ)) :
    let ρ := cosineSimilarity x y
    (jlGaussianMatrixMeasure q n).real
        {Q | ε * (1 - ρ ^ 2) ≤
          |cosineSimilarity (gaussianProjectionLinearMap Q x)
            (gaussianProjectionLinearMap Q y) - ρ|} ≤
      (4 + ε ^ 2) * (1 + ε ^ 2 / (2 * (1 + ε * √2))) ^ (-(q : ℝ) / 2) := by
  intro ρ
  rcases le_or_gt 2 q with hq2 | hq2
  · refine (measureReal_mono fun Q hQ ↦ ?_).trans (cosineConcentration_ext_good hq2 hx hy hε)
    simp only [mem_compl_iff, mem_ofPred_eq, not_or, not_lt, not_and]
    exact ⟨hQ, fun h1 _ ↦ absurd h1 hρ.ne⟩
  · let _ := isProbabilityMeasure_jlGaussianMatrixMeasure q n
    exact measureReal_le_one.trans (one_le_cosine_rhs hq2 hε)

/-- **Cosine similarity Johnson–Lindenstrauss theorem (`thm:cosineSimilairtyJL`)**:
for `ε ∈ (0, 0.05]`, `δ ∈ (0, 1)`, and nonzero `p₁, …, pₖ : ℝ^n`, whenever `q` meets
the sample-complexity bound `ineq:cosp`, all pairwise `i < j` cosine similarities are
simultaneously preserved within `ε(1 - ρᵢⱼ²)` with probability at least `1 - δ`. -/
theorem thm_cosineSimilarityJL {k n q : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin n))
    (hp : ∀ i, p i ≠ 0) {ε δ : ℝ} (hε : ε ∈ Ioc 0 (0.05 : ℝ)) (hδ : δ ∈ Ioo 0 1)
    (hq : 2 * Real.log (2 * (k : ℝ) * ((k : ℝ) - 1) * (1 + ε ^ 2 / 4) / δ) /
      Real.log (1 + ε ^ 2 / (2 * (1 + ε * √2))) ≤ (q : ℝ)) :
    1 - δ ≤ (jlGaussianMatrixMeasure q n).real
      {Q | ∀ i j : Fin k, i < j →
        |⟪gaussianProjectionLinearMap Q (p j), gaussianProjectionLinearMap Q (p i)⟫ /
            (‖gaussianProjectionLinearMap Q (p j)‖ * ‖gaussianProjectionLinearMap Q (p i)‖) -
          ⟪p j, p i⟫ / (‖p j‖ * ‖p i‖)| ≤
          ε * (1 - (⟪p j, p i⟫ / (‖p j‖ * ‖p i‖)) ^ 2)} := by
  simp_rw [← cosineSimilarity_def]
  by_cases hk : k ≤ 1
  · rw [show {Q : Fin q → Fin n → ℝ | ∀ i j : Fin k, i < j →
        |cosineSimilarity (gaussianProjectionLinearMap Q (p j))
          (gaussianProjectionLinearMap Q (p i)) - cosineSimilarity (p j) (p i)| ≤
        ε * (1 - cosineSimilarity (p j) (p i) ^ 2)} = univ by
      ext Q; simp only [mem_ofPred_eq, mem_univ, iff_true]; intro i j hij; omega, probReal_univ]
    linarith [hδ.1]
  · have hk2 : 2 ≤ k := by omega
    let pairs := Finset.univ.filter fun ij : Fin k × Fin k ↦ ij.1 < ij.2
    let B (ij : Fin k × Fin k) : Set (Fin q → Fin n → ℝ) := {Q |
      ε * (1 - cosineSimilarity (p ij.2) (p ij.1) ^ 2) <
        |cosineSimilarity (gaussianProjectionLinearMap Q (p ij.2))
          (gaussianProjectionLinearMap Q (p ij.1)) - cosineSimilarity (p ij.2) (p ij.1)|}
    let bad : Set (Fin q → Fin n → ℝ) := ⋃ ij ∈ pairs, B ij
    have hbm : MeasurableSet bad := Finset.measurableSet_biUnion pairs fun ij _ ↦
      (continuous_abs.measurable.comp ((measurable_cosineSimilarity_proj (p ij.2) (p ij.1)).sub
        measurable_const)) measurableSet_Ioi
    have hcomp : badᶜ = {Q | ∀ i j : Fin k, i < j →
        |cosineSimilarity (gaussianProjectionLinearMap Q (p j))
          (gaussianProjectionLinearMap Q (p i)) - cosineSimilarity (p j) (p i)| ≤
        ε * (1 - cosineSimilarity (p j) (p i) ^ 2)} := by
      ext Q; simp only [bad, B, pairs, mem_compl_iff, mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, mem_ofPred_eq, not_exists, not_lt]
      exact ⟨fun h i j hij ↦ h (i, j) hij, fun h ij hij ↦ h ij.1 ij.2 hij⟩
    have hcard : 2 * pairs.card ≤ k * (k - 1) := by
      have hu := Finset.card_le_card (Finset.union_subset
        (fun ij h ↦ Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
          (Finset.mem_filter.mp h).2.ne⟩)
        (fun ij h ↦ by
          rcases Finset.mem_image.mp h with ⟨ab, hab, rfl⟩
          exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
            (Finset.mem_filter.mp hab).2.ne'⟩) :
        pairs ∪ pairs.image Prod.swap ⊆ Finset.univ.offDiag)
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun ij h1' h2' ↦ by
          rcases Finset.mem_image.mp h2' with ⟨cd, hcd, rfl⟩
          exact lt_asymm (Finset.mem_filter.mp h1').2 (Finset.mem_filter.mp hcd).2),
        Finset.card_image_of_injective _ Prod.swap_injective, Finset.offDiag_card,
        Finset.card_univ, Fintype.card_fin, ← Nat.mul_sub_one k k] at hu; omega
    have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hkk_pos : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
    have h1ε4 : 0 < 1 + ε ^ 2 / 4 := by positivity
    set b := ε ^ 2 / (2 * (1 + ε * √2))
    have hb_pos : 0 < b := div_pos (sq_pos_of_pos hε.1) (by nlinarith only [hε.1, sqrt_nonneg 2])
    have hpow_le : (1 + b) ^ (-(q : ℝ) / 2) ≤
        δ / (2 * (k : ℝ) * ((k : ℝ) - 1) * (1 + ε ^ 2 / 4)) := by
      have h1 : log (2 * (k : ℝ) * ((k : ℝ) - 1) * (1 + ε ^ 2 / 4) / δ) ≤
          (q : ℝ) / 2 * log (1 + b) := by
        linarith only [(div_le_iff₀ (log_pos (by linarith [hb_pos]))).mp hq]
      rwa [rpow_def_of_pos (by linarith [hb_pos]),
        ← exp_log (div_pos hδ.1 (by nlinarith only [hkk_pos, h1ε4])), exp_le_exp,
        show log (1 + b) * (-(q : ℝ) / 2) = -((q : ℝ) / 2 * log (1 + b)) by ring,
        neg_le, ← log_inv, inv_div]
    have hcr : (pairs.card : ℝ) * 2 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      have hc : ((pairs.card * 2 : ℕ) : ℝ) ≤ ((k * (k - 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast [show 1 ≤ k by omega] at hc; exact hc
    have hnn : 0 ≤ (1 + ε ^ 2 / 4) * (1 + b) ^ (-(q : ℝ) / 2) :=
      mul_nonneg h1ε4.le (rpow_nonneg (by linarith [hb_pos]) _)
    have hterm : ∀ ij ∈ pairs, (jlGaussianMatrixMeasure q n).real (B ij) ≤
        4 * (1 + ε ^ 2 / 4) * (1 + b) ^ (-(q : ℝ) / 2) := fun ij _ ↦
      (thm_cosineConcentration_lt (hp ij.2) (hp ij.1)
        ⟨hε.1, hε.2.trans_lt (by norm_num)⟩).trans_eq (by dsimp [b]; ring)
    have hbad : (jlGaussianMatrixMeasure q n).real bad ≤ δ :=
      calc (jlGaussianMatrixMeasure q n).real bad
          ≤ ∑ ij ∈ pairs, (jlGaussianMatrixMeasure q n).real (B ij) :=
            measureReal_biUnion_finset_le pairs B
        _ ≤ (pairs.card : ℝ) * (4 * (1 + ε ^ 2 / 4) * (1 + b) ^ (-(q : ℝ) / 2)) :=
            (Finset.sum_le_sum hterm).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
        _ ≤ (k : ℝ) * ((k : ℝ) - 1) * (2 * (1 + ε ^ 2 / 4) * (1 + b) ^ (-(q : ℝ) / 2)) := by
            nlinarith only [hcr, hnn]
        _ ≤ (k : ℝ) * ((k : ℝ) - 1) * (2 * (1 + ε ^ 2 / 4) *
              (δ / (2 * (k : ℝ) * ((k : ℝ) - 1) * (1 + ε ^ 2 / 4)))) := by gcongr
        _ = δ := by
            field_simp [show (k : ℝ) ≠ 0 by linarith, show (k : ℝ) - 1 ≠ 0 by linarith,
              h1ε4.ne']
    rw [← hcomp, probReal_compl_eq_one_sub hbm]; linarith

/-- **Summary Proposition `propo:cosineSimilairty` part (b)**: cosine-similarity form of
`thm_cosineSimilarityJL` matching §1.1 of the appendix. -/
theorem propo_cosineSimilarity_jl {k n q : ℕ}
    (p : Fin k → EuclideanSpace ℝ (Fin n)) (hp : ∀ i, p i ≠ 0)
    {ε δ : ℝ} (hε : ε ∈ Ioc 0 (0.05 : ℝ)) (hδ : δ ∈ Ioo 0 1)
    (hq : 2 * Real.log (2 * (k : ℝ) * ((k : ℝ) - 1) * (1 + ε ^ 2 / 4) / δ) /
      Real.log (1 + ε ^ 2 / (2 * (1 + ε * √2))) ≤ (q : ℝ)) :
    1 - δ ≤ (jlGaussianMatrixMeasure q n).real
      {Q | ∀ i j : Fin k, i < j →
        |cosineSimilarity (gaussianProjectionLinearMap Q (p j))
            (gaussianProjectionLinearMap Q (p i)) -
          cosineSimilarity (p j) (p i)| ≤
          ε * (1 - cosineSimilarity (p j) (p i) ^ 2)} := by
  simpa only [cosineSimilarity_def] using thm_cosineSimilarityJL p hp hε hδ hq

end CosineConcentrationAndJL

/-! ### 4. Comparison with Arpit et al. Lemma 5 (`subsec:resultsComparisonCosSim`) -/
section ComparisonAnalysis

/-- **Erratum #4a (`cosine_similarity_comparable lemma`)**: the literal typo `β² - β²` in the
stated probability bound collapses `1 - 8 * exp (-(q / 4) * (β ^ 2 - β ^ 2))` to `-7 < 0`. -/
theorem cosineSimilarityComparableLemma_literal_vacuous (q n : ℕ) (β : ℝ)
    (S : Set (Fin q → Fin n → ℝ)) :
    1 - 8 * Real.exp (-(q : ℝ) / 4 * (β ^ 2 - β ^ 2)) = -7 ∧ (-7 : ℝ) < 0 ∧
      1 - 8 * Real.exp (-(q : ℝ) / 4 * (β ^ 2 - β ^ 2)) ≤
        (jlGaussianMatrixMeasure q n).real S := by
  have hval : 1 - 8 * exp (-(q : ℝ) / 4 * (β ^ 2 - β ^ 2)) = -7 := by
    rw [sub_self, mul_zero, exp_zero]; norm_num
  exact ⟨hval, by norm_num, hval ▸ le_trans (by norm_num) ENNReal.toReal_nonneg⟩

private lemma factorial_le_pow_exp (k : ℕ) :
    (k.factorial : ℝ) ≤ (k + 1 : ℝ) ^ (k + 1) * exp (-(k : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : (1 : ℝ) ≤ log (((k : ℝ) + 2) / ((k : ℝ) + 1)) * ((k : ℝ) + 2) := by
      rw [← inv_div ((k : ℝ) + 1) ((k : ℝ) + 2), log_inv]
      nlinarith [log_le_sub_one_of_pos (by positivity : 0 < ((k : ℝ) + 1) / ((k : ℝ) + 2)),
        (by field_simp; ring : (((k : ℝ) + 1) / ((k : ℝ) + 2) - 1) * ((k : ℝ) + 2) = -1)]
    have hexp : exp 1 ≤ (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (k + 2) := by
      rw [← rpow_natCast, rpow_def_of_pos (by positivity)]; push_cast; exact exp_le_exp.mpr h1
    rw [Nat.factorial_succ, Nat.cast_mul]
    calc ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)
        ≤ ((k : ℝ) + 1) * (((k : ℝ) + 1) ^ (k + 1) * exp (-(k : ℝ))) := by push_cast; gcongr
      _ = ((k : ℝ) + 1) ^ (k + 2) * exp 1 * exp (-((k + 1 : ℕ) : ℝ)) := by
          rw [← mul_assoc, ← pow_succ', mul_assoc, ← exp_add]; congr 2; push_cast; ring
      _ ≤ ((k : ℝ) + 1) ^ (k + 2) * ((((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (k + 2)) *
            exp (-((k + 1 : ℕ) : ℝ)) := by gcongr
      _ = ((k + 1 : ℕ) + 1 : ℝ) ^ (k + 1 + 1) * exp (-((k + 1 : ℕ) : ℝ)) := by
          rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hk.ne')]
          simp only [Nat.cast_add, Nat.cast_one]; ring

private lemma chiSq_even_band_lower {k : ℕ} (hk : 1 ≤ k) {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbound : ∀ t ∈ Icc (a - 1) (b - 1), -C ≤ (k : ℝ) * (log (1 + t) - t)) :
    let x₀ : ℝ := 2 * (k : ℝ)
    (b - a) * x₀ / (8 * ((k : ℝ) + 1)) * exp (-C) ≤
      (chiSquaredMeasure (2 * ((k : ℝ) + 1))).real (Icc (a * x₀) (b * x₀)) := by
  intro x₀; have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hx₀_pos : 0 < x₀ := by dsimp [x₀]; positivity
  have hm_pos : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
  let _ := isProbabilityMeasure_chiSquaredMeasure hm_pos.le
  set c₀ := chiSquaredPDFReal (2 * ((k : ℝ) + 1)) x₀
  have hc₀_val : c₀ = (x₀ ^ k * exp (-(k : ℝ))) / ((2 : ℝ) ^ (k + 1) * (k.factorial : ℝ)) := by
    dsimp [c₀]; rw [chiSquaredPDFReal_of_nonneg hx₀_pos.le,
      show 2 * ((k : ℝ) + 1) / 2 = (k : ℝ) + 1 by ring, add_sub_cancel_right, rpow_natCast,
      Gamma_nat_eq_factorial, ← rpow_natCast (2 : ℝ) (k + 1),
      show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring,
      show -x₀ / 2 = -(k : ℝ) by dsimp [x₀]; ring]
  have hc₀_lb : 1 / (8 * ((k : ℝ) + 1)) ≤ c₀ := by
    have hrat_ub : (((k : ℝ) + 1) / (k : ℝ)) ^ k ≤ exp 1 :=
      (pow_le_pow_left₀ (by positivity) ((add_one_le_exp (1 / (k : ℝ))).trans_eq'
        (by field_simp; ring)) k).trans_eq (by rw [← exp_nat_mul]; congr 1; field_simp)
    have hrat_lb : (1 / 4 : ℝ) ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ k := by
      rw [← inv_div ((k : ℝ) + 1) (k : ℝ), inv_pow]
      exact (inv_anti₀ (by positivity) (hrat_ub.trans exp_one_le_four)).trans_eq' (by norm_num)
    rw [hc₀_val]
    calc 1 / (8 * ((k : ℝ) + 1)) = (1 / 4 : ℝ) / (2 * ((k : ℝ) + 1)) := by field_simp; ring
      _ ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ k / (2 * ((k : ℝ) + 1)) := by gcongr
      _ = ((2 : ℝ) ^ k * (k : ℝ) ^ k * exp (-(k : ℝ))) /
            ((2 : ℝ) ^ (k + 1) * (((k : ℝ) + 1) ^ (k + 1) * exp (-(k : ℝ)))) := by
          rw [div_pow, pow_succ' 2 k, pow_succ' ((k : ℝ) + 1) k]
          field_simp [pow_ne_zero k hk_pos.ne', (exp_pos (-(k : ℝ))).ne']
      _ ≤ (x₀ ^ k * exp (-(k : ℝ))) / ((2 : ℝ) ^ (k + 1) * (k.factorial : ℝ)) := by
          rw [show x₀ = 2 * (k : ℝ) from rfl, mul_pow]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (factorial_le_pow_exp k) (by positivity))
  have hc₀_nn : 0 ≤ c₀ := le_trans (by positivity) hc₀_lb
  have hband_pdf : ∀ x ∈ Icc (a * x₀) (b * x₀),
      c₀ * exp (-C) ≤ chiSquaredPDFReal (2 * ((k : ℝ) + 1)) x := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le (mul_pos ha hx₀_pos) hx.1
    have hlog := exp_le_exp.mpr (hbound (x / x₀ - 1)
      ⟨by linarith [(le_div_iff₀ hx₀_pos).mpr hx.1],
        by linarith [(div_le_iff₀ hx₀_pos).mpr hx.2]⟩)
    rw [show 1 + (x / x₀ - 1) = x / x₀ by ring, mul_sub, exp_sub, mul_comm (k : ℝ) (log _),
      ← rpow_def_of_pos (div_pos hx_pos hx₀_pos), rpow_natCast,
      show (k : ℝ) * (x / x₀ - 1) = (x - x₀) / 2 by dsimp [x₀]; field_simp, div_eq_mul_inv,
      ← exp_neg, show -((x - x₀) / 2) = -(x - x₀) / 2 by ring] at hlog
    rw [chiSquaredPDFReal_of_nonneg hx_pos.le, show 2 * ((k : ℝ) + 1) / 2 = (k : ℝ) + 1 by ring,
      add_sub_cancel_right, rpow_natCast, Gamma_nat_eq_factorial,
      show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, rpow_natCast, hc₀_val,
      show exp (-x / 2) = exp (-(k : ℝ)) * exp (-(x - x₀) / 2) by
        rw [← exp_add]; congr 1; dsimp [x₀]; ring]
    exact (by rw [div_pow]; field_simp [hx₀_pos.ne'] : (x₀ ^ k * exp (-(k : ℝ))) /
        ((2 : ℝ) ^ (k + 1) * (k.factorial : ℝ)) * ((x / x₀) ^ k * exp (-(x - x₀) / 2)) =
        x ^ k * (exp (-(k : ℝ)) * exp (-(x - x₀) / 2)) /
          ((2 : ℝ) ^ (k + 1) * (k.factorial : ℝ))) ▸
      mul_le_mul_of_nonneg_left hlog (by positivity)
  have hmeas_band : ENNReal.ofReal ((b - a) * x₀ * (c₀ * exp (-C))) ≤
      (chiSquaredMeasure (2 * ((k : ℝ) + 1))) (Icc (a * x₀) (b * x₀)) := by
    rw [chiSquaredMeasure_eq_withDensity hm_pos, withDensity_apply _ measurableSet_Icc]
    calc ENNReal.ofReal ((b - a) * x₀ * (c₀ * exp (-C)))
        = ∫⁻ _ in Icc (a * x₀) (b * x₀), ENNReal.ofReal (c₀ * exp (-C)) := by
          rw [setLIntegral_const, volume_Icc, show b * x₀ - a * x₀ = (b - a) * x₀ by ring,
            mul_comm, ← ENNReal.ofReal_mul (mul_nonneg hc₀_nn (exp_pos _).le)]
      _ ≤ ∫⁻ x in Icc (a * x₀) (b * x₀), chiSquaredPDF (2 * ((k : ℝ) + 1)) x :=
          setLIntegral_mono' measurableSet_Icc fun x hx ↦
            chiSquaredPDF_eq_ofReal (2 * ((k : ℝ) + 1)) x ▸
              ENNReal.ofReal_le_ofReal (hband_pdf x hx)
  have hreal := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hmeas_band
  rw [← measureReal_def] at hreal
  exact ((mul_le_mul_of_nonneg_left hc₀_lb
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) hx₀_pos.le)
      (exp_pos (-C)).le)).trans_eq' (by ring)).trans (hreal.trans_eq' (by ring))

private lemma gaussianReal_Iic_zero_ge : (1 / 2 : ℝ) ≤ (gaussianReal (0 : ℝ) 1).real (Iic 0) := by
  let μ := gaussianReal (0 : ℝ) 1
  have hsym : μ.real (Iic 0) = μ.real (Ici 0) := by
    rw [measureReal_def, measureReal_def, show Iic (0 : ℝ) = (-·) ⁻¹' Ici 0 by ext x; simp,
      ← Measure.map_apply measurable_neg measurableSet_Ici, gaussianReal_zero_one_map_neg]
  have huniv : μ.real univ ≤ μ.real (Iic 0) + μ.real (Ici 0) :=
    (show (univ : Set ℝ) = Iic 0 ∪ Ici 0 by ext x; simp) ▸ measureReal_union_le (μ := μ) _ _
  rw [probReal_univ] at huniv; linarith

private lemma gaussianReal_abs_le_one_ge :
    (1 / 3 : ℝ) ≤ (gaussianReal (0 : ℝ) 1).real (Icc (-1) 1) := by
  let μ := gaussianReal (0 : ℝ) 1
  have hsym : μ.real (Iio (-1)) = μ.real (Ioi 1) := by
    rw [measureReal_def, measureReal_def,
      show Iio (-1 : ℝ) = (-·) ⁻¹' Ioi 1 by ext x; simp [lt_neg],
      ← Measure.map_apply measurable_neg measurableSet_Ioi, gaussianReal_zero_one_map_neg]
  have htail : μ.real (Ioi 1) ≤ 1 / 3 := by
    rw [← gaussianQ_eq_measureReal_Ioi]
    have hexp : exp (-(1 : ℝ) ^ 2 / 2) ≤ 2 / 3 := by
      rw [show -(1 : ℝ) ^ 2 / 2 = -(1 / 2 : ℝ) by ring, exp_neg]
      exact (inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (1 / 2 : ℝ)] :
        (3 / 2 : ℝ) ≤ exp (1 / 2 : ℝ))).trans_eq (by norm_num)
    linarith [gaussianQ_le_half_mul_exp_neg_sq_div_two (x := (1 : ℝ)) zero_le_one]
  have h0 := measureReal_mono (μ := μ) (s₁ := (univ : Set ℝ))
    (s₂ := (Iio (-1 : ℝ) ∪ Icc (-1) 1) ∪ Ioi 1) fun x _ ↦ by
      rcases lt_or_ge x (-1) with h | h; exacts [Or.inl (Or.inl h),
        (le_or_gt x 1).elim (fun h2 ↦ Or.inl (Or.inr ⟨h, h2⟩)) Or.inr]
  rw [probReal_univ] at h0
  linarith only [h0, measureReal_union_le (μ := μ) (Iio (-1 : ℝ) ∪ Icc (-1) 1) (Ioi 1),
    measureReal_union_le (μ := μ) (Iio (-1 : ℝ)) (Icc (-1) 1), hsym, htail]

private lemma unbound_eps_pair_props :
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![49 / 50, √(1 - (49 / 50 : ℝ) ^ 2)]
    x ≠ 0 ∧ y ≠ 0 ∧ cosineSimilarity x y = 49 / 50 := by
  intro x y; have hx : x ≠ 0 := fun h ↦ by simpa [x] using congrArg (fun v : _ ↦ v 0) h
  have hynorm : ‖y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [y, Real.norm_eq_abs, sq_abs, sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 - (49 / 50 : ℝ) ^ 2)]
  refine ⟨hx, fun h ↦ by simp [h] at hynorm, ?_⟩
  rw [cosineSimilarity_def, show ‖x‖ = 1 by simp [x],
    show ‖y‖ = 1 by rw [← sqrt_sq (norm_nonneg y), hynorm, sqrt_one],
    mul_one, div_one, show ⟪x, y⟫ = 49 / 50 by simp [x, y, EuclideanSpace.inner_single_left]]

private lemma unbound_eps_ext_lower :
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![49 / 50, √(1 - (49 / 50 : ℝ) ^ 2)]
    8 * exp (-((120001 : ℕ) : ℝ) / 4 * ((1 / 10 : ℝ) ^ 2 - (1 / 10 : ℝ) ^ 3)) <
      (jlGaussianMatrixMeasure 120001 2).real
        {Q | cosineSimilarity (gaussianProjectionLinearMap Q x)
          (gaussianProjectionLinearMap Q y) < 44 / 45} := by
  intro x y; obtain ⟨hx, hy, hρ⟩ := unbound_eps_pair_props
  let k : ℕ := 59999; let q : ℕ := 120001; have hq0 : 0 < q := by decide
  obtain ⟨_, _, _, hpair, _, _, hae_cos⟩ :=
    representationTheorem_of_two_le hq0 (by decide : 2 ≤ 2) hx hy
  set M := rotVecM_of_two_le hq0 (by decide : 2 ≤ 2) hx hy (q := q)
  set N := rotVecN_of_two_le y (q := q); set P := jlGaussianMatrixMeasure q 2
  let μ₀ := gaussianReal (0 : ℝ) 1; let ν₁ := chiSquaredMeasure ((q : ℝ) - 1)
  let _ := isProbabilityMeasure_chiSquaredMeasure
    (sub_nonneg.mpr (by exact_mod_cast hq0 : (1 : ℝ) ≤ q))
  let φ : EuclideanSpace ℝ (Fin q) → ℝ × ℝ := fun v ↦ (v ⟨0, hq0⟩, subvecTailNormSq v)
  have hmpφ : MeasurePreserving φ (multivariateGaussian 0 1) (μ₀.prod ν₁) :=
    (hasLaw_head_subvecTailNormSq_of_multivariateGaussian hq0
      (MeasurePreserving.id _).hasLaw).measurePreserving
      ((PiLp.continuous_apply 2 _ ⟨0, hq0⟩).measurable.prodMk measurable_subvecTailNormSq)
  have hjoint : HasLaw (fun Q ↦ (φ (M Q), φ (N Q))) ((μ₀.prod ν₁).prod (μ₀.prod ν₁)) P :=
    (hmpφ.prod hmpφ).hasLaw.comp hpair
  set x₀ : ℝ := 2 * (k : ℝ)
  let A_M := Iic (0 : ℝ) ×ˢ Icc ((1055 / 1000 : ℝ) * x₀) ((1056 / 1000 : ℝ) * x₀)
  let A_N := Icc (-1 : ℝ) 1 ×ˢ Icc ((944 / 1000 : ℝ) * x₀) ((945 / 1000 : ℝ) * x₀)
  let goodBox : Set (Fin q → Fin 2 → ℝ) := (fun Q ↦ (φ (M Q), φ (N Q))) ⁻¹' (A_M ×ˢ A_N)
  have hsub : goodBox ≤ᵐ[P] {Q | cosineSimilarity (gaussianProjectionLinearMap Q x)
      (gaussianProjectionLinearMap Q y) < 44 / 45} := hae_cos.mono fun Q hcos_eq hQ ↦ by
    simp only [goodBox, mem_preimage, mem_prod, A_M, A_N, mem_Iic, mem_Icc, φ] at hQ
    rcases hQ with ⟨⟨hM0, hB_lo, _⟩, ⟨⟨hN0_lo, hN0_hi⟩, _, hTN_hi⟩⟩
    have hx₀_val : x₀ = 119998 := by norm_num [x₀, k]
    have hNsq : ‖N Q‖ ^ 2 ≤ 1 + (945 / 1000 : ℝ) * x₀ := by
      rw [norm_sq_eq_head_add_subvecTailNormSq hq0 (N Q)]; nlinarith only [hN0_lo, hN0_hi, hTN_hi]
    have hratio : 89 * (49 / 50 : ℝ) ^ 2 * ‖N Q‖ ^ 2 <
        44 ^ 2 * (1 - (49 / 50 : ℝ) ^ 2) * subvecTailNormSq (M Q) := by
      nlinarith only [hNsq, hB_lo, hx₀_val]
    rw [mem_ofPred_eq, cosineSimilarity_gaussianProjectionLinearMap hq0, hcos_eq, hρ]
    set A := (49 / 50 : ℝ) * ‖N Q‖ + M Q ⟨0, hq0⟩ * √(1 - (49 / 50 : ℝ) ^ 2)
    set D := √(A ^ 2 + (1 - (49 / 50 : ℝ) ^ 2) * ∑ j : Fin q, if j.1 = 0 then 0 else M Q j ^ 2)
    have hD_pos : 0 < D := sqrt_pos.mpr (by
      rw [← subvecTailNormSq_def]
      linarith only [hB_lo, hx₀_val, sq_nonneg A,
        show (0 : ℝ) < 1 - (49 / 50 : ℝ) ^ 2 by norm_num])
    rw [div_lt_div_iff₀ hD_pos (by norm_num)]
    rcases le_or_gt A 0 with hA | hA; · linarith only [hA, hD_pos]
    · have hA_le : A ≤ (49 / 50 : ℝ) * ‖N Q‖ :=
        add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hM0 (sqrt_nonneg _))
      have hsq : (45 * A) ^ 2 < (44 * D) ^ 2 := by
        rw [mul_pow, mul_pow, sq_sqrt (by positivity), ← subvecTailNormSq_def]
        nlinarith only [pow_le_pow_left₀ hA.le hA_le 2, hratio]
      have hlt := sqrt_lt_sqrt (sq_nonneg _) hsq
      rw [sqrt_sq (by linarith), sqrt_sq (by positivity)] at hlt; linarith only [hlt]
  have hP_box : P.real goodBox ≤ (jlGaussianMatrixMeasure q 2).real
      {Q | cosineSimilarity (gaussianProjectionLinearMap Q x)
        (gaussianProjectionLinearMap Q y) < 44 / 45} := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have hbox_eq : P.real goodBox =
      μ₀.real (Iic 0) * ν₁.real (Icc ((1055 / 1000 : ℝ) * x₀) ((1056 / 1000 : ℝ) * x₀)) *
      (μ₀.real (Icc (-1) 1) * ν₁.real (Icc ((944 / 1000 : ℝ) * x₀) ((945 / 1000 : ℝ) * x₀))) := by
    have hm_good : MeasurableSet (A_M ×ˢ A_N) :=
      (measurableSet_Iic (a := (0 : ℝ)).prod measurableSet_Icc).prod
        (measurableSet_Icc.prod measurableSet_Icc)
    rw [measureReal_def, show P goodBox = P.map (fun Q ↦ (φ (M Q), φ (N Q))) (A_M ×ˢ A_N) by
        rw [Measure.map_apply_of_aemeasurable hjoint.aemeasurable hm_good],
      hjoint.map_eq, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]; rfl
  have hk_val : (k : ℝ) = 59999 := by norm_num [k]
  have hq_sub : ((q : ℝ) - 1) = 2 * ((k : ℝ) + 1) := by norm_num [q, k]
  have hB_band : (119998 / 480000000 : ℝ) * exp (-101) ≤
      ν₁.real (Icc ((1055 / 1000 : ℝ) * x₀) ((1056 / 1000 : ℝ) * x₀)) := by
    have hbd := chiSq_even_band_lower (k := k) (by decide) (a := 1055 / 1000) (b := 1056 / 1000)
      (C := 101) (by norm_num) (by norm_num) fun t ht ↦ by
        have hs := lemma_inequality1_nonpos (show -t ≤ 0 by linarith [ht.1])
        rw [show (1 : ℝ) - -t = 1 + t by ring, sub_neg_eq_add, neg_sq] at hs; rw [hk_val]
        linarith only [hs, (by nlinarith only [ht.1, ht.2] : t ^ 2 / 2 ≤ (56 / 1000 : ℝ) ^ 2 / 2)]
    change _ ≤ (chiSquaredMeasure ((q : ℝ) - 1)).real _
    rw [hq_sub]; refine le_trans ?_ hbd; rw [hk_val]; norm_num
  have hN_band : (119998 / 480000000 : ℝ) * exp (-101) ≤
      ν₁.real (Icc ((944 / 1000 : ℝ) * x₀) ((945 / 1000 : ℝ) * x₀)) := by
    have hbd := chiSq_even_band_lower (k := k) (by decide) (a := 944 / 1000) (b := 945 / 1000)
      (C := 101) (by norm_num) (by norm_num) fun t ht ↦ by
        have hs := lemma_inequality1_nonneg (s := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rw [show (1 : ℝ) - -t = 1 + t by ring, sub_neg_eq_add, neg_sq] at hs
        have htsq : t ^ 2 / (2 * (1 + t)) ≤ (56 / 1000 : ℝ) ^ 2 / (2 * (944 / 1000)) :=
          (div_le_div_of_nonneg_right (by nlinarith only [ht.1, ht.2]) (by linarith [ht.1])).trans
            (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [ht.1]))
        rw [hk_val]; linarith only [hs, htsq]
    change _ ≤ (chiSquaredMeasure ((q : ℝ) - 1)).real _
    rw [hq_sub]; refine le_trans ?_ hbd; rw [hk_val]; norm_num
  have hprod_lb : (1 / 120000000 : ℝ) * exp (-202) ≤ P.real goodBox := by
    rw [hbox_eq]
    refine le_trans ?_ (mul_le_mul
      (mul_le_mul gaussianReal_Iic_zero_ge hB_band (by positivity) (by norm_num))
      (mul_le_mul gaussianReal_abs_le_one_ge hN_band (by positivity) (by norm_num))
      (by positivity) (by positivity))
    rw [show (1 / 2 * ((119998 / 480000000 : ℝ) * exp (-101))) *
        (1 / 3 * ((119998 / 480000000 : ℝ) * exp (-101))) =
        (119998 * 119998 / (6 * 480000000 * 480000000)) * (exp (-101) * exp (-101)) by ring,
      ← exp_add, show (-101 : ℝ) + -101 = -202 by ring]; nlinarith only [exp_pos (-202 : ℝ)]
  have hexp68 : (2 : ℝ) ^ 68 ≤ exp 68 := by
    simpa [exp_nat_mul] using pow_le_pow_left₀ (by norm_num)
      (by linarith [add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ exp 1) 68
  have hrhs_lt : 8 * exp (-(q : ℝ) / 4 * ((1 / 10 : ℝ) ^ 2 - (1 / 10 : ℝ) ^ 3)) <
      (1 / 120000000 : ℝ) * exp (-202) := by
    have h270 : exp (-(q : ℝ) / 4 * ((1 / 10 : ℝ) ^ 2 - (1 / 10 : ℝ) ^ 3)) ≤ exp (-270) :=
      exp_le_exp.mpr (by norm_num [q])
    have h68 : exp (-270 : ℝ) * exp 68 = exp (-202) := by rw [← exp_add]; norm_num
    nlinarith only [h270, lt_of_lt_of_le (by norm_num : (8 : ℝ) * 120000000 < 2 ^ 68) hexp68, h68,
      exp_pos (-270 : ℝ)]
  exact hrhs_lt.trans_le (hprod_lb.trans hP_box)

/-- **Erratum #4b (`cosine_similarity_comparable lemma`)**: even after replacing `β² - β²` with
`β² - β³`, the literal lemma with unbound `ε` is false when `ε > β` (`q = 120001`, `n = 2`,
`ρ = 49 / 50`, `β = 1 / 10`, `ε = 99 / 100`). -/
theorem cosineSimilarityComparableLemma_unbound_eps_false :
    ¬ (∀ (q n : ℕ), 1 ≤ q → 1 ≤ n → ∀ (x y : EuclideanSpace ℝ (Fin n)), x ≠ 0 → y ≠ 0 →
      ∀ β ∈ Ioo (0 : ℝ) (1 / 2), ∀ ε ∈ Ioo (0 : ℝ) 1,
        let ρ := cosineSimilarity x y
        let cR := fun Q ↦ cosineSimilarity (gaussianProjectionLinearMap Q x)
          (gaussianProjectionLinearMap Q y)
        1 - 8 * Real.exp (-(q : ℝ) / 4 * (β ^ 2 - β ^ 3)) ≤ (jlGaussianMatrixMeasure q n).real
          {Q | (ρ ≤ -ε → -(β / (1 - β)) * (1 - ρ) ≤ cR Q - ρ ∧
                 cR Q - ρ ≤ (β / (1 + β)) * (1 - ρ)) ∧
               (-ε ≤ ρ ∧ ρ ≤ ε → -(β / (1 - β)) * (1 - ρ) ≤ cR Q - ρ ∧
                 cR Q - ρ ≤ (β / (1 - β)) * (1 + ρ)) ∧
               (ε ≤ ρ → -(β / (1 + β)) * (1 + ρ) ≤ cR Q - ρ ∧
                 cR Q - ρ ≤ (β / (1 - β)) * (1 + ρ))}) := by
  intro H
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![49 / 50, √(1 - (49 / 50 : ℝ) ^ 2)]
  obtain ⟨hx, hy, hρ⟩ := unbound_eps_pair_props
  have hgood := H 120001 2 (by norm_num) (by norm_num) x y hx hy (1 / 10)
    ⟨by norm_num, by norm_num⟩ (99 / 100) ⟨by norm_num, by norm_num⟩
  have hbad := unbound_eps_ext_lower
  dsimp only at hgood hbad; rw [hρ] at hgood
  let B : Set (Fin 120001 → Fin 2 → ℝ) := {Q |
    cosineSimilarity (gaussianProjectionLinearMap Q x)
      (gaussianProjectionLinearMap Q y) < 44 / 45}
  have hBmeas : MeasurableSet B := (measurable_cosineSimilarity_proj x y) measurableSet_Iio
  have hle := hgood.trans (measureReal_mono (s₂ := Bᶜ) fun Q hQ hBQ ↦ by
    simp only [B, mem_ofPred_eq] at hQ hBQ
    linarith only [(hQ.2.1 ⟨by norm_num, by norm_num⟩).1, hBQ])
  have hbad' : 8 * exp (-((120001 : ℕ) : ℝ) / 4 * ((1 / 10 : ℝ) ^ 2 - (1 / 10 : ℝ) ^ 3)) <
      (jlGaussianMatrixMeasure 120001 2).real B := hbad
  have hbc := (probReal_compl_eq_one_sub hBmeas (μ := jlGaussianMatrixMeasure 120001 2)).le
  linarith only [hle, hbad', hbc]

/-- **Repaired Arpit et al. Lemma 5 (`cosine_similarity_comparable lemma`)**: setting `ε := β` and
replacing `β² - β²` with `β² - β³` gives a valid bound via the 4-vector JL union bound on
`{unitVec x, unitVec y, unitVec x + unitVec y, unitVec x - unitVec y}`. -/
theorem cosineSimilarityComparableLemma {q n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) {β : ℝ} (hβ : β ∈ Ioo 0 (1 / 2 : ℝ)) :
    let ρ := cosineSimilarity x y
    let cR := fun Q ↦ cosineSimilarity (gaussianProjectionLinearMap Q x)
      (gaussianProjectionLinearMap Q y)
    1 - 8 * Real.exp (-(q : ℝ) / 4 * (β ^ 2 - β ^ 3)) ≤ (jlGaussianMatrixMeasure q n).real
      {Q | (ρ ≤ -β → -(β / (1 - β)) * (1 - ρ) ≤ cR Q - ρ ∧
             cR Q - ρ ≤ (β / (1 + β)) * (1 - ρ)) ∧
           (-β ≤ ρ ∧ ρ ≤ β → -(β / (1 - β)) * (1 - ρ) ≤ cR Q - ρ ∧
             cR Q - ρ ≤ (β / (1 - β)) * (1 + ρ)) ∧
           (β ≤ ρ → -(β / (1 + β)) * (1 + ρ) ≤ cR Q - ρ ∧
             cR Q - ρ ≤ (β / (1 - β)) * (1 + ρ))} := by
  intro ρ cR; rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [CharP.cast_eq_zero, neg_zero, zero_div, zero_mul, exp_zero, mul_one]
    exact le_trans (by norm_num) ENNReal.toReal_nonneg
  · set u := unitVec x; set v := unitVec y
    have hu : ‖u‖ = 1 := norm_unitVec_of_ne_zero hx
    have hv : ‖v‖ = 1 := norm_unitVec_of_ne_zero hy
    have huv : ⟪u, v⟫ = ρ := inner_unitVec_eq_cosineSimilarity x y
    let B (w : EuclideanSpace ℝ (Fin n)) : Set (Fin q → Fin n → ℝ) := {Q |
      ‖gaussianProjectionLinearMap Q w‖ ^ 2 < (1 - β) * ‖w‖ ^ 2 ∨
      (1 + β) * ‖w‖ ^ 2 < ‖gaussianProjectionLinearMap Q w‖ ^ 2}
    have hBm (w : EuclideanSpace ℝ (Fin n)) : MeasurableSet (B w) :=
      (measurableSet_lt ((measurable_gaussianProjectionLinearMap w).norm.pow_const 2)
        measurable_const).union (measurableSet_lt measurable_const
          ((measurable_gaussianProjectionLinearMap w).norm.pow_const 2))
    let bad := B u ∪ B v ∪ B (u + v) ∪ B (u - v)
    have hbad_meas : MeasurableSet bad := (((hBm u).union (hBm v)).union (hBm _)).union (hBm _)
    have hB_bd (w : EuclideanSpace ℝ (Fin n)) :
        (jlGaussianMatrixMeasure q n).real (B w) ≤ 2 * exp (-(q : ℝ) / 4 * (β ^ 2 - β ^ 3)) :=
      (measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le hq hβ.1.le
        (by linarith [hβ.2]) w).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (by nlinarith [mul_nonneg (Nat.cast_nonneg q) (pow_nonneg hβ.1.le 3)])) (by norm_num))
    have hbad_bd : (jlGaussianMatrixMeasure q n).real bad ≤
        8 * exp (-(q : ℝ) / 4 * (β ^ 2 - β ^ 3)) := by
      let μ := jlGaussianMatrixMeasure q n
      linarith [measureReal_union_le (μ := μ) (B u ∪ B v ∪ B (u + v)) (B (u - v)),
        measureReal_union_le (μ := μ) (B u ∪ B v) (B (u + v)),
        measureReal_union_le (μ := μ) (B u) (B v), hB_bd u, hB_bd v, hB_bd (u + v), hB_bd (u - v)]
    have hgood_sub : badᶜ ⊆ {Q | (ρ ≤ -β → -(β / (1 - β)) * (1 - ρ) ≤ cR Q - ρ ∧
          cR Q - ρ ≤ (β / (1 + β)) * (1 - ρ)) ∧
        (-β ≤ ρ ∧ ρ ≤ β → -(β / (1 - β)) * (1 - ρ) ≤ cR Q - ρ ∧
          cR Q - ρ ≤ (β / (1 - β)) * (1 + ρ)) ∧
        (β ≤ ρ → -(β / (1 + β)) * (1 + ρ) ≤ cR Q - ρ ∧
          cR Q - ρ ≤ (β / (1 - β)) * (1 + ρ))} := fun Q hQ ↦ by
      simp only [bad, mem_compl_iff, mem_union, not_or, B, mem_ofPred_eq, not_lt] at hQ
      rcases hQ with ⟨⟨⟨⟨hu_lo, hu_hi⟩, ⟨hv_lo, hv_hi⟩⟩, ⟨hp_lo, hp_hi⟩⟩, ⟨hm_lo, hm_hi⟩⟩
      rw [hu, one_pow, mul_one] at hu_lo hu_hi; rw [hv, one_pow, mul_one] at hv_lo hv_hi
      rw [show ‖u + v‖ ^ 2 = 2 * (1 + ρ) by
        rw [norm_add_sq_real, hu, hv, huv]; ring] at hp_lo hp_hi
      rw [show ‖u - v‖ ^ 2 = 2 * (1 - ρ) by
        rw [norm_sub_sq_real, hu, hv, huv]; ring] at hm_lo hm_hi
      let φ := gaussianProjectionLinearMap Q
      have hcR : cR Q = ⟪φ u, φ v⟫ / (‖φ u‖ * ‖φ v‖) := by
        dsimp [cR, φ, u, v]
        rw [unitVec_def, unitVec_def, map_smul, map_smul, ← cosineSimilarity_def,
          cosineSimilarity_smul_left_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
          cosineSimilarity_smul_right_pos (inv_pos.mpr (norm_pos_iff.mpr hy))]
      set d := ⟪φ u, φ v⟫; set s := ‖φ u‖ * ‖φ v‖
      have h1β : 0 < 1 - β := by linarith [hβ.2]
      have h1βp : 0 < 1 + β := by linarith [hβ.1]
      have hs_lo : 1 - β ≤ s := (mul_self_sqrt h1β.le).symm.trans_le (mul_le_mul
        (sqrt_le_iff.mpr ⟨norm_nonneg _, hu_lo⟩) (sqrt_le_iff.mpr ⟨norm_nonneg _, hv_lo⟩)
        (sqrt_nonneg _) (norm_nonneg _))
      have hs_hi : s ≤ 1 + β := (mul_le_mul (le_sqrt_of_sq_le hu_hi) (le_sqrt_of_sq_le hv_hi)
        (norm_nonneg _) (sqrt_nonneg _)).trans_eq (mul_self_sqrt h1βp.le)
      have hs_pos : 0 < s := lt_of_lt_of_le h1β hs_lo
      have hpol : 4 * d = ‖φ (u + v)‖ ^ 2 - ‖φ (u - v)‖ ^ 2 := by
        dsimp [d]; rw [map_add, map_sub, norm_add_sq_real, norm_sub_sq_real]; ring
      have hd_lo : ρ - β ≤ d := by linarith only [hpol, hp_lo, hm_hi]
      have hd_hi : d ≤ ρ + β := by linarith only [hpol, hp_hi, hm_lo]
      dsimp only [mem_ofPred_eq]; rw [hcR]
      have hlb_sub : ρ - β ≤ 0 → -(β / (1 - β)) * (1 - ρ) ≤ d / s - ρ := fun ha ↦ by
        have h1 : (ρ - β) / (1 - β) ≤ d / s :=
          (div_le_div_iff₀ h1β hs_pos).mpr (by nlinarith only [hs_lo, h1β, hd_lo, ha])
        linarith only [h1,
          (by field_simp [h1β.ne']; ring : (ρ - β) / (1 - β) - ρ = -(β / (1 - β)) * (1 - ρ))]
      have hub_add : 0 ≤ ρ + β → d / s - ρ ≤ (β / (1 - β)) * (1 + ρ) := fun ha ↦ by
        have h1 : d / s ≤ (ρ + β) / (1 - β) :=
          (div_le_div_iff₀ hs_pos h1β).mpr (by nlinarith only [hs_lo, h1β, hd_hi, ha])
        linarith only [h1,
          (by field_simp [h1β.ne']; ring : (ρ + β) / (1 - β) - ρ = (β / (1 - β)) * (1 + ρ))]
      refine ⟨fun h ↦ ⟨hlb_sub (by linarith [hβ.1]), ?_⟩,
        fun ⟨h1, h2⟩ ↦ ⟨hlb_sub (by linarith), hub_add (by linarith)⟩,
        fun h ↦ ⟨?_, hub_add (by linarith [hβ.1])⟩⟩
      · have h1 : d / s ≤ (ρ + β) / (1 + β) :=
          (div_le_div_iff₀ hs_pos h1βp).mpr (by nlinarith only [hs_hi, h1βp, hd_hi, h])
        linarith only [h1,
          (by field_simp [h1βp.ne']; ring : (ρ + β) / (1 + β) - ρ = (β / (1 + β)) * (1 - ρ))]
      · have h1 : (ρ - β) / (1 + β) ≤ d / s :=
          (div_le_div_iff₀ h1βp hs_pos).mpr (by nlinarith only [hs_hi, h1βp, hd_lo, h])
        linarith only [h1,
          (by field_simp [h1βp.ne']; ring : (ρ - β) / (1 + β) - ρ = -(β / (1 + β)) * (1 + ρ))]
    exact (by rw [probReal_compl_eq_one_sub hbad_meas]; linarith only [hbad_bd] :
      1 - 8 * exp (-(q : ℝ) / 4 * (β ^ 2 - β ^ 3)) ≤
        (jlGaussianMatrixMeasure q n).real badᶜ).trans (measureReal_mono hgood_sub)

/-- **Comparison with Arpit et al. (`inq:cosine_known_result`)**:
(a) for `ε ∈ (0, 0.055)`, our bound beats Arpit's `1 - 8 exp(-q/4 * ε²/(1+ε)²)`
via `lemma_appLogLemma`; (b) setting `β := ε / (1 + ε)` in `cosineSimilarityComparableLemma`
yields `1 - 8 exp(-q/4 * ε²/(1+ε)³)` for all `ε ∈ (0, 1)`. -/
theorem inq_cosine_known_result {q n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    (∀ ε ∈ Ioo (0 : ℝ) (0.055 : ℝ),
      1 - 8 * Real.exp (-(q : ℝ) / 4 * (ε ^ 2 / (1 + ε) ^ 2)) ≤
        1 - (4 + ε ^ 2) * (1 + ε ^ 2 / (2 * (1 + ε * √2))) ^ (-(q : ℝ) / 2) ∧
      1 - (4 + ε ^ 2) * (1 + ε ^ 2 / (2 * (1 + ε * √2))) ^ (-(q : ℝ) / 2) ≤
        (jlGaussianMatrixMeasure q n).real
          {Q | |cosineSimilarity (gaussianProjectionLinearMap Q x)
            (gaussianProjectionLinearMap Q y) - cosineSimilarity x y| ≤
            ε * (1 + |cosineSimilarity x y|)}) ∧
    (∀ ε ∈ Ioo (0 : ℝ) 1,
      1 - 8 * Real.exp (-(q : ℝ) / 4 * (ε ^ 2 / (1 + ε) ^ 3)) ≤
        (jlGaussianMatrixMeasure q n).real
          {Q | |cosineSimilarity (gaussianProjectionLinearMap Q x)
            (gaussianProjectionLinearMap Q y) - cosineSimilarity x y| ≤
            ε * (1 + |cosineSimilarity x y|)}) := by
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · have hlog := lemma_appLogLemma ⟨hε.1, hε.2.trans (by norm_num)⟩ (Nat.cast_nonneg q)
    rw [show -((q : ℝ) / 2) = -(q : ℝ) / 2 by ring, show -((q : ℝ) / 4) * (ε ^ 2 / (1 + ε) ^ 2) =
      -(q : ℝ) / 4 * (ε ^ 2 / (1 + ε) ^ 2) by ring] at hlog
    have hpow0 : 0 ≤ (1 + ε ^ 2 / (2 * (1 + ε * √2))) ^ (-(q : ℝ) / 2) :=
      rpow_nonneg (by have := hε.1; positivity) _
    have h1 : (4 + ε ^ 2) * (1 + ε ^ 2 / (2 * (1 + ε * √2))) ^ (-(q : ℝ) / 2) ≤
        8 * exp (-(q : ℝ) / 4 * (ε ^ 2 / (1 + ε) ^ 2)) :=
      (mul_le_mul_of_nonneg_right (by nlinarith only [hε.1, hε.2] : 4 + ε ^ 2 ≤ 8) hpow0).trans
        (by gcongr)
    refine ⟨by linarith, ?_⟩
    set ρ := cosineSimilarity x y
    let bad : Set (Fin q → Fin n → ℝ) := {Q | ε * (1 - ρ ^ 2) <
      |cosineSimilarity (gaussianProjectionLinearMap Q x) (gaussianProjectionLinearMap Q y) - ρ|}
    have hm : MeasurableSet bad := (continuous_abs.measurable.comp
      ((measurable_cosineSimilarity_proj x y).sub measurable_const)) measurableSet_Ioi
    have hc : badᶜ ⊆ {Q | |cosineSimilarity (gaussianProjectionLinearMap Q x)
        (gaussianProjectionLinearMap Q y) - ρ| ≤ ε * (1 + |ρ|)} := fun Q hQ ↦ by
      simp only [bad, mem_compl_iff, mem_ofPred_eq, not_lt] at hQ ⊢
      exact hQ.trans (mul_le_mul_of_nonneg_left
        (by nlinarith only [sq_nonneg ρ, abs_nonneg ρ]) hε.1.le)
    refine le_trans ?_ (measureReal_mono hc)
    rw [probReal_compl_eq_one_sub hm]; linarith only [thm_cosineConcentration_lt (q := q) hx hy hε]
  · set β := ε / (1 + ε); have h1ε : 0 < 1 + ε := by linarith [hε.1]
    have hβ : β ∈ Ioo 0 (1 / 2 : ℝ) :=
      ⟨div_pos hε.1 h1ε, (div_lt_iff₀ h1ε).mpr (by linarith [hε.2])⟩
    have hβ3 : β ^ 2 - β ^ 3 = ε ^ 2 / (1 + ε) ^ 3 := by dsimp [β]; field_simp [h1ε.ne']; ring
    have hrat1 : β / (1 - β) = ε := by dsimp [β]; field_simp [h1ε.ne']; ring
    have hrat2 : β / (1 + β) ≤ ε :=
      hrat1 ▸ div_le_div_of_nonneg_left hβ.1.le (by linarith [hβ.2]) (by linarith [hβ.1])
    have hlem := cosineSimilarityComparableLemma (q := q) hx hy hβ
    rw [hβ3] at hlem; refine hlem.trans (measureReal_mono fun Q hQ ↦ ?_)
    simp only [mem_ofPred_eq] at hQ ⊢; set ρ := cosineSimilarity x y
    have h1m : 1 - ρ ≤ 1 + |ρ| := by linarith [neg_le_abs ρ]
    have h1p : 1 + ρ ≤ 1 + |ρ| := by linarith [le_abs_self ρ]
    have hρ_le := abs_le.mp (abs_cosineSimilarity_le_one x y)
    exact abs_le.mpr (by
      rcases le_total ρ (-β) with h1 | h1
      · rcases hQ.1 h1 with ⟨hl, hu⟩; rw [hrat1] at hl
        exact ⟨by nlinarith only [hl, h1m, hε.1],
          hu.trans (mul_le_mul hrat2 h1m (by linarith [hρ_le.2]) hε.1.le)⟩
      · rcases le_total ρ β with h2 | h2
        · rcases hQ.2.1 ⟨h1, h2⟩ with ⟨hl, hu⟩; rw [hrat1] at hl hu
          exact ⟨by nlinarith only [hl, h1m, hε.1], by nlinarith only [hu, h1p, hε.1]⟩
        · rcases hQ.2.2 h2 with ⟨hl, hu⟩; rw [hrat1] at hu
          exact ⟨by linarith only [hl, mul_le_mul hrat2 h1p (by linarith [hρ_le.1]) hε.1.le],
            by nlinarith only [hu, h1p, hε.1]⟩)

end ComparisonAnalysis

end Papers.arxiv_2404_10148
