module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kushpel, "Optimal linear
   approximation and isometric extensions", arXiv:2402.05475v1, https://arxiv.org/abs/2402.05475.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.05475/README.md.
-/

public import Papers.arxiv_2402_05475.MultiplierClasses

import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Circle Reflection, Fourier Uniqueness, and Harmonic Block Operators

Fourier-analytic infrastructure on `CircleHaarLp p` (`AddCircle (2 * Real.pi)` with normalized
Haar measure `AddCircle.haarAddCircle`) supporting the multiplier duality and Section 3 width
estimates of Alexander Kushpel, *"Optimal linear approximation and isometric extensions"*
(`arXiv:2402.05475v1`), proved under standard Lean axioms:

1. **Circle reflection and shift-sign symmetry**: `reflectHaarLp`, `realCosCoeff_reflectHaarLp`,
   `realSinCoeff_reflectHaarLp`, `isShiftedMultiplierOf_reflectHaarLp_iff`,
   `reflectHaarLp_image_multiplierClassHaar`, and `kolmogorovWidth_multiplierClassHaar_neg_shift`.
2. **Real Fourier integral pairings, orthogonality, and `L^p` uniqueness**:
   `realCosCoeff_eq_two_mul_integral`, `realSinCoeff_eq_two_mul_integral`,
   `ext_realCosSinCoeff_Lp`, `realCosCoeff_one`, `realSinCoeff_one`, and orthogonality of
   `AddCircle.realFourierCos` / `AddCircle.realFourierSin`.
3. **Continuous coefficient functionals, harmonic blocks, and partial sums**:
   `realCosCoeffCLM`, `realSinCoeffCLM`, `harmBlockLpCLM`, `realFourierPartialSumLpCLM`,
   `rank_realFourierPartialSumLpCLM_le`, and `realFourierPartialSumLpCLM_self_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2402_05475

local instance instFactPosTwoPiBlocks : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma integrable_of_continuous_haar {E : Type*} [NormedAddCommGroup E]
    {f : AddCircle (2 * Real.pi) → E} (hf : Continuous f) :
    Integrable f (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma fourierCoeff_ofReal_neg_circle (f : AddCircle (2 * Real.pi) → ℝ) (k : ℤ) :
    fourierCoeff (fun y : AddCircle (2 * Real.pi) ↦ (f y : ℂ)) (-k) =
      star (fourierCoeff (fun y : AddCircle (2 * Real.pi) ↦ (f y : ℂ)) k) := by
  simp only [fourierCoeff, smul_eq_mul, RCLike.star_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [map_mul, ← fourier_neg, neg_neg, Complex.conj_ofReal]

/-! ### 1. Circle Reflection and Shift-Sign Symmetry -/

section CircleReflection

/-- Isometric circle-reflection equivalence `f ↦ (x ↦ f (-x))` on `CircleHaarLp p`. -/
noncomputable def reflectHaarLp (p : ℝ≥0∞) [Fact (1 ≤ p)] : CircleHaarLp p ≃ₗᵢ[ℝ] CircleHaarLp p :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ
    (Measure.measurePreserving_neg (AddCircle.haarAddCircle (T := 2 * Real.pi)))
    (Measure.measurePreserving_neg (AddCircle.haarAddCircle (T := 2 * Real.pi)))
    (Eventually.of_forall fun x ↦ neg_neg x)

/-- Almost-everywhere evaluation of `reflectHaarLp`. -/
theorem coeFn_reflectHaarLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : CircleHaarLp p) :
    (reflectHaarLp p f : AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ f (-x) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ _ _ _ f

/-- Cosine Fourier coefficients are invariant under circle reflection `x ↦ -x`. -/
theorem realCosCoeff_reflectHaarLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : CircleHaarLp p) (k : ℕ) :
    AddCircle.realCosCoeff (reflectHaarLp p f) k = AddCircle.realCosCoeff f k := by
  have h1 :
      (fun x : AddCircle (2 * Real.pi) ↦ (reflectHaarLp p f x : ℂ)) =ᵐ[AddCircle.haarAddCircle]
        fun x ↦ (f (-x) : ℂ) := by
    filter_upwards [coeFn_reflectHaarLp p f] with x hx; rw [hx]
  have hfc := congr_fun (fourierCoeff_congr_ae h1) (k : ℤ)
  rw [AddCircle.realCosCoeff_def, hfc,
    TauCeti.fourierCoeff_comp_neg (fun y : AddCircle (2 * Real.pi) ↦ (f y : ℂ)) (k : ℤ),
    fourierCoeff_ofReal_neg_circle, RCLike.star_def, Complex.conj_re, AddCircle.realCosCoeff_def]

/-- Sine Fourier coefficients negate under circle reflection `x ↦ -x`. -/
theorem realSinCoeff_reflectHaarLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : CircleHaarLp p) (k : ℕ) :
    AddCircle.realSinCoeff (reflectHaarLp p f) k = -AddCircle.realSinCoeff f k := by
  have h1 :
      (fun x : AddCircle (2 * Real.pi) ↦ (reflectHaarLp p f x : ℂ)) =ᵐ[AddCircle.haarAddCircle]
        fun x ↦ (f (-x) : ℂ) := by
    filter_upwards [coeFn_reflectHaarLp p f] with x hx; rw [hx]
  have hfc := congr_fun (fourierCoeff_congr_ae h1) (k : ℤ)
  rw [AddCircle.realSinCoeff_def, hfc,
    TauCeti.fourierCoeff_comp_neg (fun y : AddCircle (2 * Real.pi) ↦ (f y : ℂ)) (k : ℤ),
    fourierCoeff_ofReal_neg_circle, RCLike.star_def, Complex.conj_im, AddCircle.realSinCoeff_def]
  ring

/-- Circle reflection conjugates `IsShiftedMultiplierOf lam (-β)` into
`IsShiftedMultiplierOf lam β`. -/
theorem isShiftedMultiplierOf_reflectHaarLp_iff {lam : ℕ → ℝ} {β : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (φ : CircleHaarLp p) (f : CircleHaarLp q) :
    IsShiftedMultiplierOf lam (-β) φ f ↔
      IsShiftedMultiplierOf lam β (reflectHaarLp p φ) (reflectHaarLp q f) := by
  simp only [isShiftedMultiplierOf_iff, realCosCoeff_reflectHaarLp, realSinCoeff_reflectHaarLp,
    neg_mul, neg_div, Real.cos_neg, Real.sin_neg]
  refine and_congr Iff.rfl (forall₂_congr fun k _ ↦ ?_)
  constructor
  · rintro ⟨hc, hs⟩; exact ⟨by linear_combination hc, by linear_combination -hs⟩
  · rintro ⟨hc, hs⟩; exact ⟨by linear_combination hc, by linear_combination -hs⟩

/-- Image of `multiplierClassHaar lam (-β) p q` under `reflectHaarLp q` equals
`multiplierClassHaar lam β p q`. -/
theorem reflectHaarLp_image_multiplierClassHaar (lam : ℕ → ℝ) (β : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    reflectHaarLp q '' multiplierClassHaar lam (-β) p q = multiplierClassHaar lam β p q := by
  ext g; simp only [Set.mem_image, mem_multiplierClassHaar_iff]
  constructor
  · rintro ⟨f, ⟨φ, hφ, hmult⟩, rfl⟩
    exact ⟨reflectHaarLp p φ, by rwa [(reflectHaarLp p).norm_map],
      (isShiftedMultiplierOf_reflectHaarLp_iff φ f).mp hmult⟩
  · rintro ⟨ψ, hψ, hmult⟩
    refine ⟨(reflectHaarLp q).symm g, ⟨(reflectHaarLp p).symm ψ,
      by rwa [(reflectHaarLp p).symm.norm_map], ?_⟩, (reflectHaarLp q).apply_symm_apply g⟩
    rw [isShiftedMultiplierOf_reflectHaarLp_iff, (reflectHaarLp p).apply_symm_apply,
      (reflectHaarLp q).apply_symm_apply]
    exact hmult

/-- Kolmogorov $n$-width invariance of `multiplierClassHaar` under negation of the shift `β`. -/
theorem kolmogorovWidth_multiplierClassHaar_neg_shift (lam : ℕ → ℝ) (β : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (n : ℕ) :
    Metric.kolmogorovWidth ℝ (multiplierClassHaar lam (-β) p q) n =
      Metric.kolmogorovWidth ℝ (multiplierClassHaar lam β p q) n := by
  rw [← reflectHaarLp_image_multiplierClassHaar lam β p q,
    kolmogorovWidth_image_linearIsometryEquiv]

/-- Kolmogorov $n$-width invariance of `multiplierClass` on Lebesgue `volume` under negation of
the shift `β`. -/
theorem kolmogorovWidth_multiplierClass_neg_shift (lam : ℕ → ℝ) (β : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hbdd : Bornology.IsBounded (multiplierClassHaar lam β p q))
    (n : ℕ) :
    Metric.kolmogorovWidth ℝ (multiplierClass lam (-β) p q) n =
      Metric.kolmogorovWidth ℝ (multiplierClass lam β p q) n := by
  have hbdd_neg : Bornology.IsBounded (multiplierClassHaar lam (-β) p q) := by
    have hpre : multiplierClassHaar lam (-β) p q =
        (reflectHaarLp q).symm '' multiplierClassHaar lam β p q := by
      rw [← reflectHaarLp_image_multiplierClassHaar lam β p q, ← Set.image_comp]
      ext x; simp
    rw [hpre]
    exact (reflectHaarLp q).symm.lipschitzWith.isBounded_image hbdd
  rw [kolmogorovWidth_multiplierClass_eq_haar hbdd_neg n,
    kolmogorovWidth_multiplierClass_eq_haar hbdd n, kolmogorovWidth_multiplierClassHaar_neg_shift]

end CircleReflection

/-! ### 2. Real Fourier Integral Pairings, Orthogonality, and Uniqueness -/

section FourierOrthogonality

/-- Integral representation `realCosCoeff f k = 2 * ∫ x, f x * realFourierCos (2π) k x`. -/
theorem realCosCoeff_eq_two_mul_integral {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f AddCircle.haarAddCircle) (k : ℕ) :
    AddCircle.realCosCoeff f k =
      2 * ∫ x : AddCircle (2 * Real.pi), f x * AddCircle.realFourierCos (2 * Real.pi) k x
        ∂AddCircle.haarAddCircle := by
  have hfC : Integrable (fun x : AddCircle (2 * Real.pi) ↦ (f x : ℂ)) AddCircle.haarAddCircle :=
    Complex.ofRealCLM.integrable_comp hf
  have hre : (fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (f x : ℂ)) (k : ℤ)).re =
      ∫ x : AddCircle (2 * Real.pi),
        (fourier (-(k : ℤ)) x • (f x : ℂ)).re ∂AddCircle.haarAddCircle := by
    rw [fourierCoeff]; exact (Complex.reCLM.integral_comp_comm (hfC.fourier_smul (-(k : ℤ)))).symm
  rw [AddCircle.realCosCoeff_def, hre]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change (fourier (T := 2 * Real.pi) (-(k : ℤ)) x * (f x : ℂ)).re =
    f x * AddCircle.realFourierCos (2 * Real.pi) k x
  rw [AddCircle.realFourierCos_apply, fourier_neg]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  ring

/-- Integral representation `realSinCoeff f k = 2 * ∫ x, f x * realFourierSin (2π) k x`. -/
theorem realSinCoeff_eq_two_mul_integral {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f AddCircle.haarAddCircle) (k : ℕ) :
    AddCircle.realSinCoeff f k =
      2 * ∫ x : AddCircle (2 * Real.pi), f x * AddCircle.realFourierSin (2 * Real.pi) k x
        ∂AddCircle.haarAddCircle := by
  have hfC : Integrable (fun x : AddCircle (2 * Real.pi) ↦ (f x : ℂ)) AddCircle.haarAddCircle :=
    Complex.ofRealCLM.integrable_comp hf
  have him : (fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (f x : ℂ)) (k : ℤ)).im =
      ∫ x : AddCircle (2 * Real.pi),
        (fourier (-(k : ℤ)) x • (f x : ℂ)).im ∂AddCircle.haarAddCircle := by
    rw [fourierCoeff]; exact (Complex.imCLM.integral_comp_comm (hfC.fourier_smul (-(k : ℤ)))).symm
  rw [AddCircle.realSinCoeff_def, him,
    show -2 * ∫ x : AddCircle (2 * Real.pi),
        (fourier (-(k : ℤ)) x • (f x : ℂ)).im ∂AddCircle.haarAddCircle =
      2 * ∫ x : AddCircle (2 * Real.pi),
        -((fourier (-(k : ℤ)) x • (f x : ℂ)).im) ∂AddCircle.haarAddCircle by
      rw [integral_neg]; ring]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change -((fourier (T := 2 * Real.pi) (-(k : ℤ)) x * (f x : ℂ)).im) =
    f x * AddCircle.realFourierSin (2 * Real.pi) k x
  rw [AddCircle.realFourierSin_apply, fourier_neg]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add]
  ring

/-- Real Fourier-coefficient extensionality on `CircleHaarLp p` (`1 ≤ p ≤ ∞`). -/
theorem ext_realCosSinCoeff_Lp {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g : CircleHaarLp p}
    (h0 : AddCircle.realCosCoeff f 0 = AddCircle.realCosCoeff g 0)
    (hcos : ∀ k : ℕ, 1 ≤ k → AddCircle.realCosCoeff f k = AddCircle.realCosCoeff g k)
    (hsin : ∀ k : ℕ, 1 ≤ k → AddCircle.realSinCoeff f k = AddCircle.realSinCoeff g k) : f = g := by
  let fℂ : Lp ℂ p (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    Complex.ofRealCLM.compLpL p (AddCircle.haarAddCircle (T := 2 * Real.pi)) f
  let gℂ : Lp ℂ p (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    Complex.ofRealCLM.compLpL p (AddCircle.haarAddCircle (T := 2 * Real.pi)) g
  have hf_eq (m : ℤ) :
      fourierCoeff fℂ m = fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (f x : ℂ)) m :=
    congr_fun (fourierCoeff_congr_ae (Complex.ofRealCLM.coeFn_compLpL f)) m
  have hg_eq (m : ℤ) :
      fourierCoeff gℂ m = fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (g x : ℂ)) m :=
    congr_fun (fourierCoeff_congr_ae (Complex.ofRealCLM.coeFn_compLpL g)) m
  have hnat (k : ℕ) : fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (f x : ℂ)) (k : ℤ) =
      fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (g x : ℂ)) (k : ℤ) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hre : (fourierCoeff (fun x ↦ (f x : ℂ)) 0).re =
          (fourierCoeff (fun x ↦ (g x : ℂ)) 0).re := by
        simp only [AddCircle.realCosCoeff_def, Nat.cast_zero] at h0; linarith
      have him : (fourierCoeff (fun x ↦ (f x : ℂ)) 0).im =
          (fourierCoeff (fun x ↦ (g x : ℂ)) 0).im := by
        have h1 := AddCircle.realSinCoeff_zero f
        have h2 := AddCircle.realSinCoeff_zero g
        simp only [AddCircle.realSinCoeff_def, Nat.cast_zero] at h1 h2; linarith
      exact Complex.ext hre him
    · have hc := hcos k hk; have hs := hsin k hk
      simp only [AddCircle.realCosCoeff_def] at hc
      simp only [AddCircle.realSinCoeff_def] at hs
      exact Complex.ext (by linarith) (by linarith)
  have hℂ : fℂ = gℂ := AddCircle.ext_fourierCoeff_Lp fun m ↦ by
    rw [hf_eq, hg_eq]
    rcases le_or_gt 0 m with hm | hm
    · simpa [Int.natAbs_of_nonneg hm] using hnat m.natAbs
    · rw [← show (-((m.natAbs : ℕ) : ℤ)) = m by omega,
        fourierCoeff_ofReal_neg_circle, fourierCoeff_ofReal_neg_circle, hnat m.natAbs]
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL f, Complex.ofRealCLM.coeFn_compLpL g,
    Lp.ext_iff.mp hℂ] with x hfx hgx heq
  have hcx : (Complex.ofRealCLM (f x) : ℂ) = Complex.ofRealCLM (g x) := by
    rw [← hfx, ← hgx, heq]
  exact Complex.ofReal_injective hcx

private lemma ofReal_realFourierCos_eq (m : ℕ) (x : AddCircle (2 * Real.pi)) :
    (AddCircle.realFourierCos (2 * Real.pi) m x : ℂ) =
      (1 / 2 : ℂ) • fourier (m : ℤ) x + (1 / 2 : ℂ) • fourier (-(m : ℤ)) x := by
  rw [AddCircle.realFourierCos_apply, fourier_neg, smul_eq_mul, smul_eq_mul]
  apply Complex.ext <;> simp; ring

private lemma ofReal_realFourierSin_eq (m : ℕ) (x : AddCircle (2 * Real.pi)) :
    (AddCircle.realFourierSin (2 * Real.pi) m x : ℂ) =
      (1 / (2 * Complex.I)) • fourier (m : ℤ) x +
        (-(1 / (2 * Complex.I))) • fourier (-(m : ℤ)) x := by
  rw [AddCircle.realFourierSin_apply, fourier_neg, smul_eq_mul, smul_eq_mul]
  have hinv : (1 / (2 * Complex.I)) = -(1 / 2 : ℂ) * Complex.I := by
    field_simp [Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]
  rw [hinv]; apply Complex.ext <;> simp; ring

private lemma fourierCoeff_fourier_eq_ite (a k : ℤ) :
    fourierCoeff (fourier (T := 2 * Real.pi) a) k = if k = a then 1 else 0 := by
  rw [fourierCoeff_fourier]
  split_ifs with h
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

private lemma fourierCoeff_smul_fourier_add_neg (a b : ℂ) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦
        a • fourier (m : ℤ) x + b • fourier (-(m : ℤ)) x) (k : ℤ) =
      if k = m then a else 0 := by
  change fourierCoeff ((a • (fourier (m : ℤ) : AddCircle (2 * Real.pi) → ℂ)) +
      (b • (fourier (-(m : ℤ)) : AddCircle (2 * Real.pi) → ℂ))) (k : ℤ) = _
  rw [congr_fun (fourierCoeff.add ((integrable_of_continuous_haar (by fun_prop)).smul _)
      ((integrable_of_continuous_haar (by fun_prop)).smul _)) (k : ℤ),
    Pi.add_apply, fourierCoeff.const_smul, fourierCoeff.const_smul,
    fourierCoeff_fourier_eq_ite, fourierCoeff_fourier_eq_ite]
  have hne : (k : ℤ) ≠ -(m : ℤ) := by omega
  by_cases hkm : k = m
  · subst hkm; simp [hne]
  · simp [hkm, hne]

/-- Real Fourier cosine coefficient of `1`. -/
theorem realCosCoeff_one (k : ℕ) :
    AddCircle.realCosCoeff (1 : AddCircle (2 * Real.pi) → ℝ) k = if k = 0 then 2 else 0 := by
  have h1 : (fun x : AddCircle (2 * Real.pi) ↦ ((1 : AddCircle (2 * Real.pi) → ℝ) x : ℂ)) =
      (fourier (0 : ℤ) : AddCircle (2 * Real.pi) → ℂ) := by
    ext x; simp
  rw [AddCircle.realCosCoeff_def, h1, fourierCoeff_fourier_eq_ite]
  by_cases hk : k = 0 <;> simp [hk]

/-- Real Fourier sine coefficient of `1`. -/
theorem realSinCoeff_one (k : ℕ) :
    AddCircle.realSinCoeff (1 : AddCircle (2 * Real.pi) → ℝ) k = 0 := by
  have h1 : (fun x : AddCircle (2 * Real.pi) ↦ ((1 : AddCircle (2 * Real.pi) → ℝ) x : ℂ)) =
      (fourier (0 : ℤ) : AddCircle (2 * Real.pi) → ℂ) := by
    ext x; simp
  rw [AddCircle.realSinCoeff_def, h1, fourierCoeff_fourier_eq_ite]
  split_ifs <;> simp

/-- Real Fourier cosine coefficient of `realFourierCos (2π) m` (`1 ≤ m`). -/
theorem realCosCoeff_realFourierCos {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    AddCircle.realCosCoeff (AddCircle.realFourierCos (2 * Real.pi) m) k =
      if k = m then 1 else 0 := by
  rw [AddCircle.realCosCoeff_def, funext (ofReal_realFourierCos_eq m),
    fourierCoeff_smul_fourier_add_neg (1 / 2) (1 / 2) hm k]
  split_ifs <;> simp

/-- Real Fourier sine coefficient of `realFourierCos (2π) m` (`1 ≤ m`). -/
theorem realSinCoeff_realFourierCos {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    AddCircle.realSinCoeff (AddCircle.realFourierCos (2 * Real.pi) m) k = 0 := by
  rw [AddCircle.realSinCoeff_def, funext (ofReal_realFourierCos_eq m),
    fourierCoeff_smul_fourier_add_neg (1 / 2) (1 / 2) hm k]
  split_ifs <;> simp

/-- Real Fourier cosine coefficient of `realFourierSin (2π) m` (`1 ≤ m`). -/
theorem realCosCoeff_realFourierSin {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    AddCircle.realCosCoeff (AddCircle.realFourierSin (2 * Real.pi) m) k = 0 := by
  rw [AddCircle.realCosCoeff_def, funext (ofReal_realFourierSin_eq m),
    fourierCoeff_smul_fourier_add_neg (1 / (2 * Complex.I)) (-(1 / (2 * Complex.I))) hm k]
  split_ifs <;> simp

/-- Real Fourier sine coefficient of `realFourierSin (2π) m` (`1 ≤ m`). -/
theorem realSinCoeff_realFourierSin {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    AddCircle.realSinCoeff (AddCircle.realFourierSin (2 * Real.pi) m) k =
      if k = m then 1 else 0 := by
  rw [AddCircle.realSinCoeff_def, funext (ofReal_realFourierSin_eq m),
    fourierCoeff_smul_fourier_add_neg (1 / (2 * Complex.I)) (-(1 / (2 * Complex.I))) hm k]
  split_ifs <;> simp

end FourierOrthogonality

/-! ### 3. Continuous Coefficient Functionals, Harmonic Blocks, and Partial Sums -/

section HarmonicBlockOperators

private lemma integral_norm_le_lp_norm (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (f : CircleHaarLp p) :
    ∫ x : AddCircle (2 * Real.pi), ‖f x‖ ∂AddCircle.haarAddCircle ≤ ‖f‖ := by
  have he := eLpNorm_le_eLpNorm_of_exponent_le (f := (f : AddCircle (2 * Real.pi) → ℝ))
    (μ := AddCircle.haarAddCircle (T := 2 * Real.pi)) hp.out
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
    ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp f).integrable hp.out)] at he
  have hfin : eLpNorm (f : AddCircle (2 * Real.pi) → ℝ) p AddCircle.haarAddCircle ≠ ∞ :=
    (Lp.memLp f).eLpNorm_ne_top
  have htoReal := ENNReal.toReal_mono hfin he
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ← Lp.norm_def] at htoReal

private lemma norm_realCosCoeff_le_two (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (f : CircleHaarLp p)
    (k : ℕ) : |AddCircle.realCosCoeff f k| ≤ 2 * ‖f‖ := by
  rw [realCosCoeff_eq_two_mul_integral ((Lp.memLp f).integrable hp.out), abs_mul,
    abs_of_pos zero_lt_two]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have hint : |∫ x : AddCircle (2 * Real.pi), f x * AddCircle.realFourierCos (2 * Real.pi) k x
        ∂AddCircle.haarAddCircle| ≤
      ∫ x : AddCircle (2 * Real.pi), ‖f x‖ ∂AddCircle.haarAddCircle := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all _ fun x ↦ norm_nonneg (f x * AddCircle.realFourierCos (2 * Real.pi) k x))
      ((Lp.memLp f).integrable hp.out).norm ?_)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have hcos1 : |AddCircle.realFourierCos (2 * Real.pi) k x| ≤ 1 := by
      rw [AddCircle.realFourierCos_apply]
      calc |(fourier (T := 2 * Real.pi) (k : ℤ) x).re|
          ≤ ‖fourier (T := 2 * Real.pi) (k : ℤ) x‖ := Complex.abs_re_le_norm _
        _ = 1 := by simp
    exact mul_le_of_le_one_right (abs_nonneg _) hcos1
  exact hint.trans (integral_norm_le_lp_norm p f)

private lemma norm_realSinCoeff_le_two (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (f : CircleHaarLp p)
    (k : ℕ) : |AddCircle.realSinCoeff f k| ≤ 2 * ‖f‖ := by
  rw [realSinCoeff_eq_two_mul_integral ((Lp.memLp f).integrable hp.out), abs_mul,
    abs_of_pos zero_lt_two]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have hint : |∫ x : AddCircle (2 * Real.pi), f x * AddCircle.realFourierSin (2 * Real.pi) k x
        ∂AddCircle.haarAddCircle| ≤
      ∫ x : AddCircle (2 * Real.pi), ‖f x‖ ∂AddCircle.haarAddCircle := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all _ fun x ↦ norm_nonneg (f x * AddCircle.realFourierSin (2 * Real.pi) k x))
      ((Lp.memLp f).integrable hp.out).norm ?_)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have hsin1 : |AddCircle.realFourierSin (2 * Real.pi) k x| ≤ 1 := by
      rw [AddCircle.realFourierSin_apply]
      calc |(fourier (T := 2 * Real.pi) (k : ℤ) x).im|
          ≤ ‖fourier (T := 2 * Real.pi) (k : ℤ) x‖ := Complex.abs_im_le_norm _
        _ = 1 := by simp
    exact mul_le_of_le_one_right (abs_nonneg _) hsin1
  exact hint.trans (integral_norm_le_lp_norm p f)

/-- Continuous linear functional `f ↦ a_k(f)` on `CircleHaarLp p`. -/
noncomputable def realCosCoeffCLM (k : ℕ) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] :
    StrongDual ℝ (CircleHaarLp p) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ AddCircle.realCosCoeff f k
      map_add' := fun f g ↦ by
        rw [AddCircle.realCosCoeff_congr_ae (Lp.coeFn_add f g)]
        exact AddCircle.realCosCoeff_add ((Lp.memLp f).integrable hp.out)
          ((Lp.memLp g).integrable hp.out) k
      map_smul' := fun c f ↦ by
        rw [AddCircle.realCosCoeff_congr_ae (Lp.coeFn_smul c f)]
        exact AddCircle.realCosCoeff_smul c f k }
    2 fun f ↦ by simpa [Real.norm_eq_abs] using norm_realCosCoeff_le_two p f k

@[simp]
theorem realCosCoeffCLM_apply (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : CircleHaarLp p) :
    realCosCoeffCLM k p f = AddCircle.realCosCoeff f k := by rfl

/-- Continuous linear functional `f ↦ b_k(f)` on `CircleHaarLp p`. -/
noncomputable def realSinCoeffCLM (k : ℕ) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] :
    StrongDual ℝ (CircleHaarLp p) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ AddCircle.realSinCoeff f k
      map_add' := fun f g ↦ by
        rw [AddCircle.realSinCoeff_congr_ae (Lp.coeFn_add f g)]
        exact AddCircle.realSinCoeff_add ((Lp.memLp f).integrable hp.out)
          ((Lp.memLp g).integrable hp.out) k
      map_smul' := fun c f ↦ by
        rw [AddCircle.realSinCoeff_congr_ae (Lp.coeFn_smul c f)]
        exact AddCircle.realSinCoeff_smul c f k }
    2 fun f ↦ by simpa [Real.norm_eq_abs] using norm_realSinCoeff_le_two p f k

@[simp]
theorem realSinCoeffCLM_apply (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : CircleHaarLp p) :
    realSinCoeffCLM k p f = AddCircle.realSinCoeff f k := by rfl

/-- The `k`-th real harmonic block operator `CircleHaarLp p →L[ℝ] CircleHaarLp q` for `1 ≤ k`,
defined by `f ↦ a_k(f) cos(kx) + b_k(f) sin(kx)`. -/
noncomputable def harmBlockLpCLM (k : ℕ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    CircleHaarLp p →L[ℝ] CircleHaarLp q :=
  (realCosCoeffCLM k p).smulRight
      (ContinuousMap.toLp q AddCircle.haarAddCircle ℝ (AddCircle.realFourierCos (2 * Real.pi) k)) +
    (realSinCoeffCLM k p).smulRight
      (ContinuousMap.toLp q AddCircle.haarAddCircle ℝ (AddCircle.realFourierSin (2 * Real.pi) k))

/-- Almost-everywhere evaluation of `harmBlockLpCLM k p q` (`1 ≤ k`). -/
theorem coeFn_harmBlockLpCLM {k : ℕ} (hk : 1 ≤ k) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f : CircleHaarLp p) :
    (harmBlockLpCLM k p q f : AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle]
      AddCircle.harmBlock k f := by
  let cCos : CircleHaarLp q := ContinuousMap.toLp q (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
    (AddCircle.realFourierCos (2 * Real.pi) k)
  let cSin : CircleHaarLp q := ContinuousMap.toLp q (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
    (AddCircle.realFourierSin (2 * Real.pi) k)
  filter_upwards [Lp.coeFn_add (AddCircle.realCosCoeff f k • cCos)
      (AddCircle.realSinCoeff f k • cSin),
    Lp.coeFn_smul (AddCircle.realCosCoeff f k) cCos,
    Lp.coeFn_smul (AddCircle.realSinCoeff f k) cSin,
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := q) (AddCircle.haarAddCircle (T := 2 * Real.pi))
      (AddCircle.realFourierCos (2 * Real.pi) k),
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := q) (AddCircle.haarAddCircle (T := 2 * Real.pi))
      (AddCircle.realFourierSin (2 * Real.pi) k)] with x hadd hs1 hs2 hc hs
  have hk0 : k ≠ 0 := by omega
  change (AddCircle.realCosCoeff f k • cCos + AddCircle.realSinCoeff f k • cSin :
      CircleHaarLp q) x = _
  rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    hc, hs, AddCircle.harmBlock_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]

/-- When `p = q` and `1 ≤ k`, `harmBlockLpCLM k p p f` agrees with `AddCircle.harmBlockLp k f`. -/
theorem harmBlockLpCLM_self_eq {k : ℕ} (hk : 1 ≤ k) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : CircleHaarLp p) : harmBlockLpCLM k p p f = AddCircle.harmBlockLp k f :=
  Lp.ext ((coeFn_harmBlockLpCLM hk p p f).trans (AddCircle.coeFn_harmBlockLp k f).symm)

/-- Real cosine Fourier coefficients of `harmBlockLpCLM k p q f` (`1 ≤ k`). -/
theorem realCosCoeff_harmBlockLpCLM {k : ℕ} (hk : 1 ≤ k) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f : CircleHaarLp p) (j : ℕ) :
    AddCircle.realCosCoeff (harmBlockLpCLM k p q f) j =
      if j = k then AddCircle.realCosCoeff f k else 0 := by
  rw [AddCircle.realCosCoeff_congr_ae (coeFn_harmBlockLpCLM hk p q f)]
  have hk0 : k ≠ 0 := by omega
  have hfn : AddCircle.harmBlock k (f : AddCircle (2 * Real.pi) → ℝ) =
      (AddCircle.realCosCoeff f k • (AddCircle.realFourierCos (2 * Real.pi) k : _ → ℝ)) +
        (AddCircle.realSinCoeff f k • (AddCircle.realFourierSin (2 * Real.pi) k : _ → ℝ)) := by
    ext x; simp [AddCircle.harmBlock_apply, hk0]
  rw [hfn, AddCircle.realCosCoeff_add ((integrable_of_continuous_haar (by fun_prop)).smul _)
    ((integrable_of_continuous_haar (by fun_prop)).smul _),
    AddCircle.realCosCoeff_smul, AddCircle.realCosCoeff_smul,
    realCosCoeff_realFourierCos hk j, realCosCoeff_realFourierSin hk j]
  by_cases hjk : j = k <;> simp [hjk]

/-- Real sine Fourier coefficients of `harmBlockLpCLM k p q f` (`1 ≤ k`). -/
theorem realSinCoeff_harmBlockLpCLM {k : ℕ} (hk : 1 ≤ k) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f : CircleHaarLp p) (j : ℕ) :
    AddCircle.realSinCoeff (harmBlockLpCLM k p q f) j =
      if j = k then AddCircle.realSinCoeff f k else 0 := by
  rw [AddCircle.realSinCoeff_congr_ae (coeFn_harmBlockLpCLM hk p q f)]
  have hk0 : k ≠ 0 := by omega
  have hfn : AddCircle.harmBlock k (f : AddCircle (2 * Real.pi) → ℝ) =
      (AddCircle.realCosCoeff f k • (AddCircle.realFourierCos (2 * Real.pi) k : _ → ℝ)) +
        (AddCircle.realSinCoeff f k • (AddCircle.realFourierSin (2 * Real.pi) k : _ → ℝ)) := by
    ext x; simp [AddCircle.harmBlock_apply, hk0]
  rw [hfn, AddCircle.realSinCoeff_add ((integrable_of_continuous_haar (by fun_prop)).smul _)
    ((integrable_of_continuous_haar (by fun_prop)).smul _),
    AddCircle.realSinCoeff_smul, AddCircle.realSinCoeff_smul,
    realSinCoeff_realFourierCos hk j, realSinCoeff_realFourierSin hk j]
  by_cases hjk : j = k <;> simp [hjk]

/-- Real trigonometric Fourier partial sum operator `S_N : CircleHaarLp p →L[ℝ] CircleHaarLp q`
for `1 ≤ p, q ≤ ∞` (`\label{sum}`, `main.tex:214-215`). -/
noncomputable def realFourierPartialSumLpCLM (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (N : ℕ) : CircleHaarLp p →L[ℝ] CircleHaarLp q :=
  ∑ k ∈ Finset.Icc 1 N, harmBlockLpCLM k p q

/-- Rank bound `rank (realFourierPartialSumLpCLM p q N) ≤ 2 * N`. -/
theorem rank_realFourierPartialSumLpCLM_le (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (N : ℕ) :
    Module.rank ℝ (LinearMap.range ((realFourierPartialSumLpCLM p q N :
      CircleHaarLp p →L[ℝ] CircleHaarLp q) : CircleHaarLp p →ₗ[ℝ] CircleHaarLp q)) ≤
      (2 * N : ℕ) := by
  classical
  let S : Finset (CircleHaarLp q) :=
    (Finset.Icc 1 N).image (fun k ↦ ContinuousMap.toLp q AddCircle.haarAddCircle ℝ
      (AddCircle.realFourierCos (2 * Real.pi) k)) ∪
    (Finset.Icc 1 N).image (fun k ↦ ContinuousMap.toLp q AddCircle.haarAddCircle ℝ
      (AddCircle.realFourierSin (2 * Real.pi) k))
  have hsub : LinearMap.range ((realFourierPartialSumLpCLM p q N :
        CircleHaarLp p →L[ℝ] CircleHaarLp q) : CircleHaarLp p →ₗ[ℝ] CircleHaarLp q) ≤
      Submodule.span ℝ (S : Set (CircleHaarLp q)) := by
    rintro _ ⟨f, rfl⟩
    change (realFourierPartialSumLpCLM p q N f) ∈ Submodule.span ℝ (S : Set _)
    rw [realFourierPartialSumLpCLM, sum_apply]
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.add_mem _ ?_ ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨k, hk, rfl⟩)))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨k, hk, rfl⟩)))
  have hcard : S.card ≤ 2 * N := by
    calc S.card ≤ ((Finset.Icc 1 N).image (fun k ↦ ContinuousMap.toLp q AddCircle.haarAddCircle ℝ
          (AddCircle.realFourierCos (2 * Real.pi) k))).card +
        ((Finset.Icc 1 N).image (fun k ↦ ContinuousMap.toLp q AddCircle.haarAddCircle ℝ
          (AddCircle.realFourierSin (2 * Real.pi) k))).card := Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 N).card + (Finset.Icc 1 N).card :=
          add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * (Finset.Icc 1 N).card := by ring
      _ ≤ 2 * N := by simp [Nat.card_Icc]
  exact (Submodule.rank_mono hsub).trans ((rank_span_finset_le S).trans (by exact_mod_cast hcard))

/-- Real cosine Fourier coefficients of `realFourierPartialSumLpCLM p q N f`. -/
theorem realCosCoeff_realFourierPartialSumLpCLM (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (N : ℕ) (f : CircleHaarLp p) (j : ℕ) :
    AddCircle.realCosCoeff (realFourierPartialSumLpCLM p q N f) j =
      if j ∈ Finset.Icc 1 N then AddCircle.realCosCoeff f j else 0 := by
  change realCosCoeffCLM j q (realFourierPartialSumLpCLM p q N f) = _
  rw [realFourierPartialSumLpCLM, sum_apply, map_sum]
  simp only [realCosCoeffCLM_apply]
  have hsum : (∑ k ∈ Finset.Icc 1 N, AddCircle.realCosCoeff (harmBlockLpCLM k p q f) j) =
      ∑ k ∈ Finset.Icc 1 N, if j = k then AddCircle.realCosCoeff f k else 0 :=
    Finset.sum_congr rfl fun k hk ↦ realCosCoeff_harmBlockLpCLM (Finset.mem_Icc.mp hk).1 p q f j
  rw [hsum]
  split_ifs with hj
  · exact (Finset.sum_eq_single j
      (fun k _ hkj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkj)
      (fun h ↦ absurd hj h)).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
  · exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h.symm ▸ hk) hj

/-- Real sine Fourier coefficients of `realFourierPartialSumLpCLM p q N f`. -/
theorem realSinCoeff_realFourierPartialSumLpCLM (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (N : ℕ) (f : CircleHaarLp p) (j : ℕ) :
    AddCircle.realSinCoeff (realFourierPartialSumLpCLM p q N f) j =
      if j ∈ Finset.Icc 1 N then AddCircle.realSinCoeff f j else 0 := by
  change realSinCoeffCLM j q (realFourierPartialSumLpCLM p q N f) = _
  rw [realFourierPartialSumLpCLM, sum_apply, map_sum]
  simp only [realSinCoeffCLM_apply]
  have hsum : (∑ k ∈ Finset.Icc 1 N, AddCircle.realSinCoeff (harmBlockLpCLM k p q f) j) =
      ∑ k ∈ Finset.Icc 1 N, if j = k then AddCircle.realSinCoeff f k else 0 :=
    Finset.sum_congr rfl fun k hk ↦ realSinCoeff_harmBlockLpCLM (Finset.mem_Icc.mp hk).1 p q f j
  rw [hsum]
  split_ifs with hj
  · exact (Finset.sum_eq_single j
      (fun k _ hkj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkj)
      (fun h ↦ absurd hj h)).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
  · exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h.symm ▸ hk) hj

/-- Almost-everywhere evaluation of `realFourierPartialSumLpCLM p q N f` agrees with
`AddCircle.realFourierPartialSum (2 * Real.pi) N f`. -/
theorem coeFn_realFourierPartialSumLpCLM (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (N : ℕ) (f : CircleHaarLp p) :
    (realFourierPartialSumLpCLM p q N f : AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle]
      AddCircle.realFourierPartialSum (2 * Real.pi) N f := by
  have hsum_ae : ∀ (s : Finset ℕ), (∀ k ∈ s, 1 ≤ k) →
      ((∑ k ∈ s, harmBlockLpCLM k p q f : CircleHaarLp q) : AddCircle (2 * Real.pi) → ℝ)
        =ᵐ[AddCircle.haarAddCircle] fun x ↦ ∑ k ∈ s, AddCircle.harmBlock k f x := by
    intro s hs
    classical
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℝ q AddCircle.haarAddCircle
    | @insert k s hks ih =>
      have hk1 : 1 ≤ k := hs k (Finset.mem_insert_self k s)
      have ih' := ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm)
      rw [Finset.sum_insert hks]
      filter_upwards [Lp.coeFn_add (harmBlockLpCLM k p q f) (∑ m ∈ s, harmBlockLpCLM m p q f),
        coeFn_harmBlockLpCLM hk1 p q f, ih'] with x hadd hhead htail
      rw [hadd, Pi.add_apply, hhead, htail, Finset.sum_insert hks]
  have hfn : (fun x : AddCircle (2 * Real.pi) ↦ ∑ k ∈ Finset.Icc 1 N, AddCircle.harmBlock k f x) =
      AddCircle.realFourierPartialSum (2 * Real.pi) N f := by
    ext x
    rw [AddCircle.realFourierPartialSum_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp [AddCircle.harmBlock_apply, hk0]
  rw [realFourierPartialSumLpCLM, sum_apply, ← hfn]
  exact hsum_ae (Finset.Icc 1 N) fun k hk ↦ (Finset.mem_Icc.mp hk).1

/-- When `1 < p < ∞`, `realFourierPartialSumLpCLM p p N` agrees with
`AddCircle.realFourierPartialSumLp (2 * Real.pi) p hp1 hp_top N`. -/
theorem realFourierPartialSumLpCLM_self_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (N : ℕ) :
    realFourierPartialSumLpCLM p p N =
      AddCircle.realFourierPartialSumLp (2 * Real.pi) p hp1 hp_top N := by
  ext f
  exact (coeFn_realFourierPartialSumLpCLM p p N f).trans
    (AddCircle.coeFn_realFourierPartialSumLp p hp1 hp_top N f).symm

end HarmonicBlockOperators

end Papers.arxiv_2402_05475
