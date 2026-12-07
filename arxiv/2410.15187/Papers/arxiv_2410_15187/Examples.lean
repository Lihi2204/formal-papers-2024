module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v2), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2410_15187.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Section 2 Examples: Weight Functions and Polyspectral Means (`arXiv:2410.15187v2`)

Formalizes Section 2 Examples 1–5 (`\label{exam:g1}`–`\label{exam:g4}`) of `arXiv:2410.15187v2`
under standard Lean axioms: lag weights (`lagWeight`, `lagWeight1`), `k = 1` sample reduction,
4th-order cumulant identity (`autocumulant_three_eq`), WCOB (`wcob`), band indicators
(`rectBandWeight`, `annularBandWeight`), and Bartlett weights (`bartlettWeight`,
`bartlettFourierCoeff`, 1D FTC and 2D Fubini integrals).
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Examples 1 & 2: Lag Weights, Finite-Sample Reduction, and 4th-Order Cumulant Identity -/
section Examples1And2

/-- Fourier lag weight `g(θ) = (2π)⁻ᵏ exp(i ∑_{j=1}^k h_j θ_j)` (`\eqref{exam:g1}`,
`\eqref{exam:g2}`). -/
noncomputable def lagWeight {k : ℕ} (h : Fin k → ℤ) (θ : Fin k → ℝ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ k)⁻¹ * Complex.exp (Complex.I * ∑ j : Fin k, (h j : ℂ) * (θ j : ℂ))
theorem lagWeight_def {k : ℕ} (h : Fin k → ℤ) : lagWeight h = fun θ : Fin k → ℝ ↦
    ((2 * Real.pi : ℂ) ^ k)⁻¹ * Complex.exp (Complex.I * ∑ j, (h j : ℂ) * (θ j : ℂ)) := rfl
theorem lagWeight_apply {k : ℕ} (h : Fin k → ℤ) (θ : Fin k → ℝ) : lagWeight h θ =
    ((2 * Real.pi : ℂ) ^ k)⁻¹ * Complex.exp (Complex.I * ∑ j, (h j : ℂ) * (θ j : ℂ)) := rfl

/-- Univariate (`k = 1`) Fourier lag weight `g(λ₁) = (2π)⁻¹ exp(i h₁ λ₁)` (`\eqref{exam:g1}`). -/
noncomputable def lagWeight1 (h₁ : ℤ) (θ : Fin 1 → ℝ) : ℂ :=
  ((2 * Real.pi : ℂ))⁻¹ * Complex.exp (Complex.I * (h₁ : ℂ) * (θ 0 : ℂ))
theorem lagWeight1_def (h₁ : ℤ) : lagWeight1 h₁ = fun θ : Fin 1 → ℝ ↦
    ((2 * Real.pi : ℂ))⁻¹ * Complex.exp (Complex.I * (h₁ : ℂ) * (θ 0 : ℂ)) := rfl
theorem lagWeight1_apply (h₁ : ℤ) (θ : Fin 1 → ℝ) : lagWeight1 h₁ θ =
    ((2 * Real.pi : ℂ))⁻¹ * Complex.exp (Complex.I * (h₁ : ℂ) * (θ 0 : ℂ)) := rfl
theorem lagWeight1_eq_lagWeight (h₁ : ℤ) : lagWeight1 h₁ = lagWeight (k := 1) ![h₁] := by
  ext θ; simp [lagWeight1_apply, lagWeight_apply, mul_assoc]

private lemma norm_lagWeight {k : ℕ} (h : Fin k → ℤ) (θ : Fin k → ℝ) :
    ‖lagWeight h θ‖ = ((2 * Real.pi) ^ k)⁻¹ := by
  rw [lagWeight_apply, norm_mul, norm_inv, norm_pow, norm_mul, norm_ofNat, norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, show Complex.I * ∑ j, (h j : ℂ) * (θ j : ℂ) =
      ((∑ j, (h j : ℝ) * θ j : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma norm_cexp_I_sub_le (u v : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - Complex.exp (Complex.I * (v : ℂ))‖ ≤ |u - v| := by
  let d : ℝ := (u - v) / 2
  have hs : 2 * Complex.I * (Real.sin d : ℂ) = Complex.exp ((d : ℂ) * Complex.I) -
      Complex.exp (((-d : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]; ring
  rw [show Complex.exp (Complex.I * (u : ℂ)) - Complex.exp (Complex.I * (v : ℂ)) =
      Complex.exp (((v + d : ℝ) : ℂ) * Complex.I) * (2 * Complex.I * (Real.sin d : ℂ)) by
    rw [hs, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> (congr 1; dsimp [d]; push_cast; ring), norm_mul, Complex.norm_exp_ofReal_mul_I,
    one_mul, norm_mul, norm_mul, norm_ofNat, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)).trans_eq
    (by dsimp [d]; rw [abs_div, Nat.abs_ofNat]; ring)

theorem isHermitianWeight_lagWeight {k : ℕ} (h : Fin k → ℤ) : IsHermitianWeight (lagWeight h) :=
  (isHermitianWeight_def _).mpr fun θ ↦ by
    simp only [lagWeight_apply, map_mul, map_inv₀, map_pow, conj_ofReal, conj_ofNat,
      ← Complex.exp_conj, Complex.conj_I, map_sum, map_intCast, Pi.neg_apply, ofReal_neg, map_neg]
    congr 2; simp [Finset.sum_neg_distrib]
theorem isBoundedOnTorus_lagWeight {k : ℕ} (h : Fin k → ℤ) : IsBoundedOnTorus (lagWeight h) :=
  (isBoundedOnTorus_def _).mpr ⟨((2 * Real.pi) ^ k)⁻¹, fun θ _ ↦ (norm_lagWeight h θ).le⟩
theorem isAEContinuousOnTorus_lagWeight {k : ℕ} (h : Fin k → ℤ) :
    IsAEContinuousOnTorus (lagWeight h) :=
  IsAEContinuousOnTorus.of_continuous (by rw [lagWeight_def]; fun_prop)

theorem hasDiscretizationRate_lagWeight {k : ℕ} (h : Fin k → ℤ) :
    HasDiscretizationRate (lagWeight h) := by
  let B : ℝ := ((2 * Real.pi) ^ k)⁻¹; let L : ℝ := B * ∑ i : Fin k, |(h i : ℝ)|
  refine (hasDiscretizationRate_of_lipschitz (g := lagWeight h) (B := B) (L := L) (by positivity)
    (fun x _ ↦ (norm_lagWeight h x).le) fun x y _ _ ↦ ?_).2.2
  rw [lagWeight_apply, lagWeight_apply, ← mul_sub, norm_mul, norm_inv, norm_pow, norm_mul,
    norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hsub := norm_cexp_I_sub_le (∑ j : Fin k, (h j : ℝ) * x j) (∑ j : Fin k, (h j : ℝ) * y j)
  have hlin : |∑ j : Fin k, (h j : ℝ) * x j - ∑ j : Fin k, (h j : ℝ) * y j| ≤
      (∑ i : Fin k, |(h i : ℝ)|) * ∑ j : Fin k, |x j - y j| := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j hj ↦ by
      rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
        (f := fun i : Fin k ↦ |(h i : ℝ)|) (fun _ _ ↦ abs_nonneg _) hj) (abs_nonneg _)
  push_cast at hsub
  exact (mul_le_mul_of_nonneg_left (hsub.trans hlin) (by positivity)).trans_eq (by dsimp [L]; ring)

/-- Exact evaluation `M_g(f_k) = γ_k(h)` for `g = lagWeight h` (`\eqref{exam:g1}`,
`\eqref{exam:g2}`). -/
theorem polyspectralMean_lagWeight {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    {P : Measure Ω} (hsum : Summable fun h' : Fin k → ℤ ↦ |autocumulant X P h'|)
    (h : Fin k → ℤ) : polyspectralMean X P (lagWeight h) = (autocumulant X P h : ℂ) := by
  rw [polyspectralMean_def, torusBox_def, torusMeasure_def]
  simp_rw [lagWeight_apply, ← mul_assoc, mul_comm _ ((2 * Real.pi : ℂ) ^ k)⁻¹, mul_assoc]
  rw [integral_const_mul, setIntegral_polyspectralDensity_mul_cexp hsum h, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero k (by simp [Real.pi_ne_zero])), one_mul]

/-- Univariate (`k = 1`) polyspectral mean evaluation `M_g(f₁) = γ₁(h₁)` (`\eqref{exam:g1}`). -/
theorem polyspectralMean_lagWeight1 {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    {P : Measure Ω} (hsum : Summable fun h' : Fin 1 → ℤ ↦ |autocumulant X P h'|) (h₁ : ℤ) :
    polyspectralMean X P (lagWeight1 h₁) = (autocumulant X P ![h₁] : ℂ) := by
  rw [lagWeight1_eq_lagWeight]; exact polyspectralMean_lagWeight hsum ![h₁]

private lemma isNonResonantFreq_fin_one_iff {T : ℕ} (hT : 1 ≤ T) {a : ℝ}
    (ha : a ∈ angularFourierGrid T) : isNonResonantFreq (fun _ : Fin 1 ↦ a) ↔ a ≠ 0 := by
  rw [isNonResonantFreq_def]
  refine ⟨fun h ha0 ↦ h Finset.univ Finset.univ_nonempty ⟨0, by simp [ha0]⟩, fun ha0 J hJ h ↦ ?_⟩
  obtain ⟨m, hm⟩ := h
  obtain rfl : J = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ by
    rcases hJ with ⟨y, hy⟩; rwa [Fin.eq_zero x, ← Fin.eq_zero y]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul] at hm
  have haI := ((mem_angularFourierGrid_iff hT).mp ha).1; rw [hm, Set.mem_Ioc] at haI
  have hm0 : (-1 : ℤ) < 2 * m ∧ 2 * m ≤ (1 : ℤ) :=
    ⟨by exact_mod_cast (by nlinarith [Real.pi_pos, haI.1] : (-1 : ℝ) < 2 * (m : ℝ)),
     by exact_mod_cast (by nlinarith [Real.pi_pos, haI.2] : 2 * (m : ℝ) ≤ (1 : ℝ))⟩
  obtain rfl : m = 0 := by omega
  exact ha0 (by simpa using hm)

/-- Finite-sample `k = 1` identity (`\eqref{exam:g1}`): separating `θ = 0` killed by
`nonResonantIndicator` reduces `polyspectralMeanEst T X (lagWeight (k := 1) ![h₁])` via
character orthogonality to circular-lag covariance minus the squared sample mean. -/
theorem polyspectralMeanEst_lagWeight_one {Ω : Type*} {T : ℕ} (hT : 1 ≤ T) (X : ℤ → Ω → ℝ)
    (h₁ : ℤ) (ω : Ω) :
    polyspectralMeanEst T X (lagWeight (k := 1) ![h₁]) ω =
      (((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
          X (t : ℤ) ω * X (((t : ℤ) + h₁ - 1) % (T : ℤ) + 1) ω -
        ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, X (t : ℤ) ω) ^ 2 : ℝ) : ℂ) := by
  have hT_ne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  let F a := higherPeriodogram T 1 X (fun _ ↦ a) ω * lagWeight (k := 1) ![h₁] (fun _ ↦ a)
  have hfin1 : (∑ θ ∈ Fintype.piFinset (fun _ : Fin 1 ↦ angularFourierGrid T),
      higherPeriodogram T 1 X θ ω * lagWeight (k := 1) ![h₁] θ * (nonResonantIndicator θ : ℂ)) =
      (∑ a ∈ angularFourierGrid T, F a) - F 0 := by
    trans ∑ a ∈ angularFourierGrid T, if a = 0 then (0 : ℂ) else F a
    · refine Finset.sum_bij (fun θ _ ↦ θ 0) (fun _ hθ ↦ Fintype.mem_piFinset.mp hθ 0)
        (fun _ _ _ _ hEq ↦ funext fun j ↦ Fin.eq_zero j ▸ hEq)
        (fun a ha ↦ ⟨fun _ ↦ a, Fintype.mem_piFinset.mpr fun _ ↦ ha, rfl⟩) fun θ hθ ↦ ?_
      have hnr := isNonResonantFreq_fin_one_iff hT (Fintype.mem_piFinset.mp hθ 0)
      rw [← show (fun _ : Fin 1 ↦ θ 0) = θ from funext fun j ↦ Fin.eq_zero j ▸ rfl]
      by_cases ha0 : θ 0 = 0
      · rw [nonResonantIndicator_of_neg (mt hnr.mp (not_not.mpr ha0))]; simp [F, ha0]
      · rw [nonResonantIndicator_of_pos (hnr.mpr ha0)]; simp [F, ha0]
    · rw [← Finset.add_sum_erase _ _ (zero_mem_angularFourierGrid hT), ite_eq_left rfl, zero_add,
        Finset.sum_congr rfl fun a ha ↦ ite_eq_right (Finset.ne_of_mem_erase ha),
        ← Finset.add_sum_erase _ F (zero_mem_angularFourierGrid hT), add_sub_cancel_left]
  have hF0 : (2 * (Real.pi : ℂ) / (T : ℂ)) * F 0 =
      ((T : ℂ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (X (t : ℤ) ω : ℂ)) ^ 2 := by
    simp only [F, higherPeriodogram_eq_mul_last, lagWeight_apply, Fin.prod_univ_one,
      Fin.sum_univ_one, pow_one, ofReal_zero, neg_zero, mul_zero, zero_mul, Complex.exp_zero,
      mul_one, sampleDFT_def]; field_simp [hT_ne, h2pi_ne]
  have hterm (a : ℝ) : (2 * (Real.pi : ℂ) / (T : ℂ)) * F a = ((T : ℂ)⁻¹) ^ 2 *
      ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 T, (X (t : ℤ) ω : ℂ) * (X (s : ℤ) ω : ℂ) *
        Complex.exp (Complex.I * (a : ℂ) * (((t : ℤ) - (s : ℤ) + h₁ : ℤ) : ℂ)) := by
    dsimp only [F]; rw [higherPeriodogram_eq_mul_last, lagWeight_apply]
    simp only [Fin.prod_univ_one, Fin.sum_univ_one, Matrix.cons_val_zero, pow_one]
    rw [show 2 * (Real.pi : ℂ) / (T : ℂ) * ((T : ℂ)⁻¹ * sampleDFT T X a ω *
        sampleDFT T X (-a) ω * ((2 * (Real.pi : ℂ))⁻¹ *
        Complex.exp (Complex.I * ((h₁ : ℂ) * (a : ℂ))))) = ((T : ℂ)⁻¹) ^ 2 *
        (sampleDFT T X a ω * sampleDFT T X (-a) ω *
          Complex.exp (Complex.I * ((h₁ : ℂ) * (a : ℂ)))) by field_simp [hT_ne, h2pi_ne],
      sampleDFT_def, sampleDFT_def, Finset.sum_mul_sum, Finset.sum_comm]
    simp_rw [Finset.sum_mul]; refine congrArg _ <| Finset.sum_congr rfl fun t _ ↦
      Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mul_mul_mul_comm, mul_comm (X (s : ℤ) ω : ℂ), mul_assoc ((X (t : ℤ) ω : ℂ) * _),
      ← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
  have hT0 : (0 : ℤ) < (T : ℤ) := by exact_mod_cast hT
  have hfull : (2 * (Real.pi : ℂ) / (T : ℂ)) * ∑ a ∈ angularFourierGrid T, F a =
      ((T : ℂ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
        (X (t : ℤ) ω : ℂ) * (X (((t : ℤ) + h₁ - 1) % (T : ℤ) + 1) ω : ℂ)) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun a _ ↦ hterm a, ← Finset.mul_sum, Finset.sum_comm,
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm,
      Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm,
      Finset.sum_congr rfl fun t ht ↦ ?_, ← Finset.mul_sum]; · field_simp [hT_ne]
    let r : ℤ := ((t : ℤ) + h₁ - 1) % (T : ℤ); let c : ℕ := (r + 1).toNat
    have hr : 0 ≤ r ∧ r < (T : ℤ) := ⟨Int.emod_nonneg _ hT0.ne', Int.emod_lt_of_pos _ hT0⟩
    have hcv : (c : ℤ) = r + 1 := by dsimp [c]; omega
    refine (Finset.sum_eq_single c (fun s hs _ ↦ ?_)
      (fun hnc ↦ absurd (Finset.mem_Icc.mpr (by omega)) hnc)).trans ?_
    · rw [sum_angularFourierGrid_cexp hT, ite_eq_right fun ⟨q, hq⟩ ↦ by
        rw [Finset.mem_Icc] at hs
        have hsr : ((s : ℤ) - 1) = r := by
          dsimp [r]; rw [show (t : ℤ) + h₁ - 1 = (s : ℤ) - 1 + (T : ℤ) * q by linarith,
            Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        omega, mul_zero]
    · rw [sum_angularFourierGrid_cexp hT, ite_eq_left ⟨((t : ℤ) + h₁ - 1) / (T : ℤ), by
        have := Int.emod_add_mul_ediv ((t : ℤ) + h₁ - 1) (T : ℤ); omega⟩, hcv]; ring
  rw [polyspectralMeanEst_def, hfin1, pow_one]; push_cast; rw [mul_sub, hfull, hF0]

/-- Sample-variance specialization of `polyspectralMeanEst_lagWeight_one` at lag `h₁ = 0`
(`\eqref{exam:g1}`). -/
theorem polyspectralMeanEst_lagWeight_one_zero {Ω : Type*} {T : ℕ} (hT : 1 ≤ T) (X : ℤ → Ω → ℝ)
    (ω : Ω) :
    polyspectralMeanEst T X (lagWeight (k := 1) ![0]) ω =
      (((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (X (t : ℤ) ω) ^ 2 -
        ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, X (t : ℤ) ω) ^ 2 : ℝ) : ℂ) := by
  rw [polyspectralMeanEst_lagWeight_one hT X 0 ω]
  refine congrArg Complex.ofReal <| congrArg (· - _) <| congrArg _ <|
    Finset.sum_congr rfl fun t ht ↦ by
      rw [Finset.mem_Icc] at ht
      rw [add_zero, Int.emod_eq_of_lt (by omega) (by omega), sub_add_cancel, sq]

/-- Fourth-order cumulant–moment identity (`\eqref{exam:g2}`): for a zero-mean 4th-order
stationary process `X`, `γ_3(h₀, h₁, h₂)` equals `E[X_0 X_{h₀} X_{h₁} X_{h₂}]` minus the three
paired autocovariance products. -/
theorem autocumulant_three_eq {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hmean : IsZeroMean X P) (hX : IsMomentStationaryUpTo 4 X P) (h : Fin 3 → ℤ) :
    autocumulant X P h = (∫ ω, X 0 ω * X (h 0) ω * X (h 1) ω * X (h 2) ω ∂P) -
      (autocovariance X P (h 0) * autocovariance X P (h 2 - h 1) +
       autocovariance X P (h 1) * autocovariance X P (h 0 - h 2) +
       autocovariance X P (h 2) * autocovariance X P (h 1 - h 0)) := by
  let u : Fin 4 → ℤ := Fin.cons 0 h; let Z : Fin 4 → Ω → ℝ := fun j ω ↦ X (u j) ω
  have hcov (a b : ℤ) : ∫ ω, X a ω * X b ω ∂P = autocovariance X P (a - b) := by
    have hs := hX.integral_prod_shift (m := 2) (by omega) (by omega) ![a - b, 0] b
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, add_sub_cancel, add_zero] at hs
    rw [hs, autocovariance_apply, covariance]; simp [hmean (a - b), hmean 0]
  have heven (d : ℤ) : autocovariance X P (-d) = autocovariance X P d := by
    rw [← zero_sub d, ← hcov 0 d]; simp_rw [mul_comm]; rw [hcov d 0, sub_zero]
  have hpair {i j : Fin 4} (hij : i ≠ j) :
      setCumulant {i, j} (jointMomentSetFun Z P) = autocovariance X P (u i - u j) := by
    rw [← jointCumulant_def, jointCumulant_pair hij, hmean (u i), hmean (u j), mul_zero, sub_zero]
    exact hcov (u i) (u j)
  have hmom := eq_sum_finpartition_prod_setCumulant (Finset.univ_nonempty (α := Fin 4))
    (jointMomentSetFun Z P)
  rw [show jointMomentSetFun Z P Finset.univ = ∫ ω, X 0 ω * X (h 0) ω * X (h 1) ω * X (h 2) ω ∂P
    from by rw [jointMomentSetFun_def]; exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only [Z, u]; rw [Fin.prod_univ_four]; rfl)] at hmom
  set S : Finset (Fin 4) := Finset.univ
  let mk2 (A B : Finset (Fin 4)) (hc : Disjoint A B ∧ A ∪ B = S ∧ A ≠ ∅ ∧ B ≠ ∅) :
      Finpartition S := ⟨{A, B}, Set.PairwiseDisjoint.supIndep
    (by simp [Set.pairwiseDisjoint_insert, hc.1]),
    by simpa [Finset.sup_insert, Finset.sup_singleton] using hc.2.1, by simp [eq_comm, hc.2.2]⟩
  let P₀ : Finpartition S := Finpartition.indiscrete Finset.univ_nonempty.ne_empty
  let P₁ := mk2 {0, 1} {2, 3} (by decide); let P₂ := mk2 {0, 2} {1, 3} (by decide)
  let P₃ := mk2 {0, 3} {1, 2} (by decide)
  have hp₀ : P₀.parts = {S} := rfl; have hp₁ : P₁.parts = {{0, 1}, {2, 3}} := rfl
  have hp₂ : P₂.parts = {{0, 2}, {1, 3}} := rfl; have hp₃ : P₃.parts = {{0, 3}, {1, 2}} := rfl
  have hne {A B : Finpartition S} (h : A.parts ≠ B.parts) : A ≠ B := ne_of_apply_ne _ h
  have hclass (Q : Finpartition S) (hns : ∀ B ∈ Q.parts, B.card ≠ 1) :
      Q = P₀ ∨ Q = P₁ ∨ Q = P₂ ∨ Q = P₃ := by
    have hge2 {B} (hB : B ∈ Q.parts) : 2 ≤ B.card := by
      have := Finset.one_le_card.mpr (Q.nonempty_of_mem_parts hB); have := hns B hB; omega
    have hsum : ∑ B ∈ Q.parts, B.card = 4 := Q.sum_card_parts.trans (by decide : S.card = 4)
    have hle2 : 2 * Q.parts.card ≤ 4 := by simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using
      (Finset.sum_le_sum fun B hB ↦ hge2 hB).trans_eq hsum
    have hne1 : 1 ≤ Q.parts.card := Finset.one_le_card.mpr (Q.parts_nonempty (by decide))
    rcases (by omega : Q.parts.card = 1 ∨ Q.parts.card = 2) with h1 | h2
    · obtain ⟨A, hA⟩ := Finset.card_eq_one.mp h1
      exact Or.inl <| Finpartition.ext <| by
        rw [hA, show A = S by simpa [hA, id_eq] using Q.biUnion_parts, hp₀]
    · let B₀ := Q.part 0; have hB₀m : B₀ ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ 0)
      obtain ⟨B₁, hB₁⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hB₀m, h2])
      have hne01 : B₁ ≠ B₀ := fun h ↦ Finset.notMem_erase B₀ Q.parts (by simp [hB₁, h])
      have hB₁m : B₁ ∈ Q.parts := Finset.erase_subset B₀ Q.parts (by simp [hB₁])
      have hcov : Q.parts = {B₀, B₁} := by rw [← Finset.insert_erase hB₀m, hB₁]
      have hB₀2 : B₀.card = 2 := by
        have hsum2 : B₀.card + B₁.card = 4 := by
          simpa [hcov, Finset.sum_pair hne01.symm] using hsum
        have := hge2 hB₀m; have := hge2 hB₁m; omega
      have h0B₀ : (0 : Fin 4) ∈ B₀ := Q.mem_part_self.mpr (Finset.mem_univ 0)
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem h0B₀, hB₀2])
      have hw0 : w ≠ 0 := fun h ↦ Finset.notMem_erase 0 B₀ (by simp [hw, h])
      have hB₀_eq : B₀ = {0, w} := by rw [← Finset.insert_erase h0B₀, hw, Finset.pair_comm]
      have hB₁_eq : B₁ = S \ {0, w} := (Finset.union_sdiff_cancel_left
        (Q.disjoint hB₀m hB₁m hne01.symm)).symm.trans (by
          have hU : B₀ ∪ B₁ = S := by simpa [hcov, id_eq] using Q.biUnion_parts
          dsimp only [id_eq]; rw [hU, hB₀_eq])
      have hfin {P : Finpartition S} (hP : {{0, w}, S \ {0, w}} = P.parts) : Q = P :=
        Finpartition.ext (by rw [hcov, hB₀_eq, hB₁_eq, hP])
      fin_cases w <;> [exact absurd rfl hw0; exact Or.inr (Or.inl (hfin (by rw [hp₁]; decide)));
        exact Or.inr (Or.inr (Or.inl (hfin (by rw [hp₂]; decide))));
        exact Or.inr (Or.inr (Or.inr (hfin (by rw [hp₃]; decide))))]
  have h2p {a b c d : Fin 4} (hab : a ≠ b) (hcd : c ≠ d) (hdis : ({a, b} : Finset _) ≠ {c, d}) :
      ∏ I ∈ ({({a, b} : Finset (Fin 4)), {c, d}} : Finset _),
        setCumulant I (jointMomentSetFun Z P) =
      autocovariance X P (u a - u b) * autocovariance X P (u c - u d) := by
    rw [Finset.prod_pair hdis, hpair hab, hpair hcd]
  rw [← Finset.sum_subset (s₁ := {P₀, P₁, P₂, P₃}) (Finset.subset_univ _)] at hmom
  · rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact
        ⟨hne (by rw [hp₀, hp₁]; decide), hne (by rw [hp₀, hp₂]; decide),
         hne (by rw [hp₀, hp₃]; decide)⟩),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact
        ⟨hne (by rw [hp₁, hp₂]; decide), hne (by rw [hp₁, hp₃]; decide)⟩),
      Finset.sum_pair (hne (by rw [hp₂, hp₃]; decide)), hp₀, hp₁, hp₂, hp₃, Finset.prod_singleton,
      show setCumulant S (jointMomentSetFun Z P) = autocumulant X P h from by
        rw [autocumulant_def, jointCumulant_def],
      h2p (by decide) (by decide) (by decide), h2p (by decide) (by decide) (by decide),
      h2p (by decide) (by decide) (by decide)] at hmom
    have hu : u 0 = 0 ∧ u 1 = h 0 ∧ u 2 = h 1 ∧ u 3 = h 2 := ⟨rfl, rfl, rfl, rfl⟩
    have h0i (x : ℤ) : autocovariance X P (0 - x) = autocovariance X P x := by rw [zero_sub, heven]
    have hsw (a b : ℤ) : autocovariance X P (a - b) = autocovariance X P (b - a) := by
      rw [← neg_sub b a, heven]
    rw [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, h0i, h0i, h0i, hsw (h 1) (h 2), hsw (h 0) (h 1)] at hmom
    linarith
  · intro Q _ hQnot
    obtain ⟨B, hB, hB1⟩ : ∃ B ∈ Q.parts, B.card = 1 := by
      by_contra hall; push Not at hall
      rcases hclass Q hall with rfl | rfl | rfl | rfl <;> simp at hQnot
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hB1
    exact Finset.prod_eq_zero hB (by rw [← jointCumulant_def, jointCumulant_singleton, hmean (u j)])

/-- Trispectral mean evaluation `M_g(f₃)` matching Example 2 (`\eqref{exam:g2}`). -/
theorem polyspectralMean_lagWeight_three {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    {P : Measure Ω} (hmean : IsZeroMean X P) (hX : IsMomentStationaryUpTo 4 X P)
    (hsum : Summable fun h' : Fin 3 → ℤ ↦ |autocumulant X P h'|) (h : Fin 3 → ℤ) :
    polyspectralMean X P (lagWeight (k := 3) h) =
      (((∫ ω, X 0 ω * X (h 0) ω * X (h 1) ω * X (h 2) ω ∂P) -
        (autocovariance X P (h 0) * autocovariance X P (h 2 - h 1) +
         autocovariance X P (h 1) * autocovariance X P (h 0 - h 2) +
         autocovariance X P (h 2) * autocovariance X P (h 1 - h 0)) : ℝ) : ℂ) := by
  rw [polyspectralMean_lagWeight hsum h, autocumulant_three_eq hmean hX h]

end Examples1And2

/-! ### 2. Example 3: Weighted Center of Bispectrum (`\label{exam:g5}`) -/
section Example3WCOB

/-- Numerator coordinate weight `g(λ₁, λ₂) = λ_j` (`j ∈ Fin 2`) for WCOB (`\label{exam:g5}`). -/
noncomputable def wcobCoordWeight (j : Fin 2) (θ : Fin 2 → ℝ) : ℂ := (θ j : ℂ)
theorem wcobCoordWeight_def (j : Fin 2) : wcobCoordWeight j = fun θ ↦ (θ j : ℂ) := rfl
theorem wcobCoordWeight_apply (j : Fin 2) (θ : Fin 2 → ℝ) : wcobCoordWeight j θ = (θ j : ℂ) := rfl

/-- Constant denominator weight `g(λ₁, λ₂) = 1` for WCOB (`\label{exam:g5}`). -/
noncomputable def wcobDenomWeight (_θ : Fin 2 → ℝ) : ℂ := 1
theorem wcobDenomWeight_def : wcobDenomWeight = fun _ : Fin 2 → ℝ ↦ (1 : ℂ) := rfl
theorem wcobDenomWeight_apply (θ : Fin 2 → ℝ) : wcobDenomWeight θ = 1 := rfl

/-- `j`-th coordinate of the Weighted Center of Bispectrum `c_j = M_{λ_j}(f₂) / M_1(f₂)`
(`\label{exam:g5}`). -/
noncomputable def wcob {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (j : Fin 2) : ℂ :=
  polyspectralMean X P (wcobCoordWeight j) / polyspectralMean X P wcobDenomWeight
theorem wcob_def {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (P : Measure Ω) (j : Fin 2) :
    wcob X P j =
      polyspectralMean X P (wcobCoordWeight j) / polyspectralMean X P wcobDenomWeight := rfl

/-- `wcobCoordWeight` fails Hermitian symmetry `\eqref{eq:sym-g}` (`g(-θ) = -g(θ) ≠ conj(g(θ))`).
-/
theorem not_isHermitianWeight_wcobCoordWeight (j : Fin 2) :
    ¬ IsHermitianWeight (wcobCoordWeight j) := fun h ↦ by
  have h1 := (isHermitianWeight_def _).mp h (fun _ ↦ 1)
  simp only [wcobCoordWeight_apply, Pi.neg_apply, ofReal_one] at h1; norm_num at h1
theorem isBoundedOnTorus_wcobCoordWeight (j : Fin 2) : IsBoundedOnTorus (wcobCoordWeight j) :=
  (isBoundedOnTorus_def _).mpr ⟨Real.pi, fun θ hθ ↦ by
    rw [torusBox_def] at hθ; rw [wcobCoordWeight_apply, norm_real, Real.norm_eq_abs]
    exact abs_le.mpr (hθ j trivial)⟩
theorem isAEContinuousOnTorus_wcobCoordWeight (j : Fin 2) :
    IsAEContinuousOnTorus (wcobCoordWeight j) :=
  IsAEContinuousOnTorus.of_continuous (by rw [wcobCoordWeight_def]; fun_prop)
theorem hasDiscretizationRate_wcobCoordWeight (j : Fin 2) :
    HasDiscretizationRate (wcobCoordWeight j) := by
  refine (hasDiscretizationRate_of_lipschitz (k := 2) (g := wcobCoordWeight j) (B := Real.pi)
    (L := 1) zero_le_one (fun x hx ↦ by
      rw [torusBox_def] at hx; rw [wcobCoordWeight_apply, norm_real, Real.norm_eq_abs]
      exact abs_le.mpr (hx j trivial)) fun x y _ _ ↦ ?_).2.2
  rw [wcobCoordWeight_apply, wcobCoordWeight_apply, ← ofReal_sub, norm_real, Real.norm_eq_abs,
    one_mul]
  exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i - y i)) (Finset.mem_univ j)

theorem isHermitianWeight_wcobDenomWeight : IsHermitianWeight wcobDenomWeight :=
  (isHermitianWeight_def _).mpr fun _ ↦ by
    rw [wcobDenomWeight_apply, wcobDenomWeight_apply, map_one]
theorem isBoundedOnTorus_wcobDenomWeight : IsBoundedOnTorus wcobDenomWeight :=
  (isBoundedOnTorus_def _).mpr ⟨1, fun _ _ ↦ by rw [wcobDenomWeight_apply, norm_one]⟩
theorem isAEContinuousOnTorus_wcobDenomWeight : IsAEContinuousOnTorus wcobDenomWeight :=
  IsAEContinuousOnTorus.of_continuous (by rw [wcobDenomWeight_def]; fun_prop)
theorem hasDiscretizationRate_wcobDenomWeight : HasDiscretizationRate wcobDenomWeight :=
  (hasDiscretizationRate_of_lipschitz (k := 2) (g := wcobDenomWeight) (B := 1) (L := 0) le_rfl
    (fun _ _ ↦ by rw [wcobDenomWeight_apply, norm_one])
    fun _ _ _ _ ↦ by simp [wcobDenomWeight_apply]).2.2

/-- Unlike Hermitian weights `\eqref{eq:sym-g}` (which yield real `M_g`), `wcobCoordWeight j` is
real and odd (`g(-θ) = -g(θ)`) while `f₂` is Hermitian, so `M_{λ_j}(f₂)` satisfies
`conj(M_{λ_j}(f₂)) = -M_{λ_j}(f₂)` and has zero real part (`\label{exam:g5}`). -/
theorem polyspectralMean_wcobCoordWeight_re_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (j : Fin 2) :
    (polyspectralMean X P (wcobCoordWeight j)).re = 0 := by
  have hconj : conj (polyspectralMean X P (wcobCoordWeight j)) =
      -polyspectralMean X P (wcobCoordWeight j) := by
    rw [polyspectralMean_def, ← integral_conj]
    have hmp : MeasurePreserving (fun θ : Fin 2 → ℝ ↦ -θ) (torusMeasure 2) (torusMeasure 2) :=
      measurePreserving_pi _ _ fun _ ↦ Measure.measurePreserving_neg volume
    rw [(hmp.setIntegral_preimage_emb (MeasurableEquiv.neg (Fin 2 → ℝ)).measurableEmbedding
        (fun θ ↦ conj (polyspectralDensity X P θ * wcobCoordWeight j θ)) (torusBox 2)).symm,
      torusBox_neg_preimage, ← integral_neg]
    refine setIntegral_congr_fun (measurableSet_torusBox 2) fun θ _ ↦ ?_
    rw [map_mul, conj_polyspectralDensity, neg_neg, wcobCoordWeight_apply, wcobCoordWeight_apply,
      Pi.neg_apply, ofReal_neg, map_neg, conj_ofReal]; ring
  have hre := congrArg Complex.re hconj; simp only [conj_re, neg_re] at hre; linarith

/-- The full-torus WCOB `wcob X P j` is purely imaginary (`(wcob X P j).re = 0`): its odd
coordinate numerator has zero real part while its constant denominator is real (`\label{exam:g5}`).
-/
theorem wcob_re_eq_zero {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (j : Fin 2) : (wcob X P j).re = 0 := by
  simp [wcob_def, Complex.div_re, polyspectralMean_wcobCoordWeight_re_eq_zero X P j,
    polyspectralMean_im_eq_zero X P isHermitianWeight_wcobDenomWeight]

end Example3WCOB

/-! ### 3. Example 4: Rectangular and Annular Spectral Band Indicators (`\label{exam:g3}`) -/
section Example4BandWeights

/-- Rectangular spectral band indicator `g(λ₁, λ₂) = 𝟏(λ₁ ∈ (-μ₁, μ₁), λ₂ ∈ (-μ₂, μ₂))`
(`\label{exam:g3}`). -/
noncomputable def rectBandWeight (μ₁ μ₂ : ℝ) (θ : Fin 2 → ℝ) : ℂ := by
  classical exact if θ 0 ∈ Set.Ioo (-μ₁) μ₁ ∧ θ 1 ∈ Set.Ioo (-μ₂) μ₂ then 1 else 0
theorem rectBandWeight_def (μ₁ μ₂ : ℝ) : rectBandWeight μ₁ μ₂ = fun θ : Fin 2 → ℝ ↦
    by classical exact if θ 0 ∈ Set.Ioo (-μ₁) μ₁ ∧ θ 1 ∈ Set.Ioo (-μ₂) μ₂ then 1 else 0 := rfl
theorem rectBandWeight_apply (μ₁ μ₂ : ℝ) (θ : Fin 2 → ℝ) : rectBandWeight μ₁ μ₂ θ =
    by classical exact if θ 0 ∈ Set.Ioo (-μ₁) μ₁ ∧ θ 1 ∈ Set.Ioo (-μ₂) μ₂ then 1 else 0 := rfl

/-- Annular spectral band indicator `g(λ₁, λ₂) = 𝟏(r₁ ≤ λ₁² + λ₂² ≤ r₂)` (`\label{exam:g3}`). -/
noncomputable def annularBandWeight (r₁ r₂ : ℝ) (θ : Fin 2 → ℝ) : ℂ := by
  classical exact if r₁ ≤ θ 0 ^ 2 + θ 1 ^ 2 ∧ θ 0 ^ 2 + θ 1 ^ 2 ≤ r₂ then 1 else 0
theorem annularBandWeight_def (r₁ r₂ : ℝ) : annularBandWeight r₁ r₂ = fun θ : Fin 2 → ℝ ↦
    by classical exact if r₁ ≤ θ 0 ^ 2 + θ 1 ^ 2 ∧ θ 0 ^ 2 + θ 1 ^ 2 ≤ r₂ then 1 else 0 := rfl
theorem annularBandWeight_apply (r₁ r₂ : ℝ) (θ : Fin 2 → ℝ) : annularBandWeight r₁ r₂ θ =
    by classical exact if r₁ ≤ θ 0 ^ 2 + θ 1 ^ 2 ∧ θ 0 ^ 2 + θ 1 ^ 2 ≤ r₂ then 1 else 0 := rfl

theorem isHermitianWeight_rectBandWeight (μ₁ μ₂ : ℝ) :
    IsHermitianWeight (rectBandWeight μ₁ μ₂) := (isHermitianWeight_def _).mpr fun θ ↦ by
  classical
  have h {a b : ℝ} : (-a < -b ∧ -b < a) ↔ (-a < b ∧ b < a) :=
    ⟨fun ⟨x, y⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨x, y⟩ ↦ ⟨by linarith, by linarith⟩⟩
  simp only [rectBandWeight_apply, Pi.neg_apply, Set.mem_Ioo, h]; split_ifs <;> simp
theorem isBoundedOnTorus_rectBandWeight (μ₁ μ₂ : ℝ) :
    IsBoundedOnTorus (rectBandWeight μ₁ μ₂) := (isBoundedOnTorus_def _).mpr
  ⟨1, fun θ _ ↦ by classical rw [rectBandWeight_apply]; split_ifs <;> simp⟩

theorem isAEContinuousOnTorus_rectBandWeight (μ₁ μ₂ : ℝ) :
    IsAEContinuousOnTorus (rectBandWeight μ₁ μ₂) := by
  rw [isAEContinuousOnTorus_def]
  let S : Set (Fin 2 → ℝ) :=
    (fun θ : Fin 2 → ℝ ↦ θ 0) ⁻¹' {-μ₁, μ₁} ∪ (fun θ : Fin 2 → ℝ ↦ θ 1) ⁻¹' {-μ₂, μ₂}
  let U (μ x : ℝ) : Set ℝ :=
    if x ∈ Set.Ioo (-μ) μ then Set.Ioo (-μ) μ else Set.Iio (-μ) ∪ Set.Ioi μ
  have hS0 : torusMeasure 2 S = 0 := by
    rw [torusMeasure_def]
    exact measure_union_null (Measure.pi_eval_preimage_null _ ((Set.toFinite _).measure_zero _))
      (Measure.pi_eval_preimage_null _ ((Set.toFinite _).measure_zero _))
  refine (ae_iff.mpr <| le_antisymm ((Measure.restrict_apply_le _ _).trans <| by
      simpa using hS0.le) bot_le).mono fun θ (hθ : θ ∉ S) ↦ ?_
  have hU {μ x : ℝ} (hne : x ≠ -μ ∧ x ≠ μ) : IsOpen (U μ x) ∧ x ∈ U μ x ∧
      ∀ y ∈ U μ x, (y ∈ Set.Ioo (-μ) μ ↔ x ∈ Set.Ioo (-μ) μ) := by
    dsimp only [U]; split_ifs with hm
    · exact ⟨isOpen_Ioo, hm, fun _ hy ↦ iff_of_true hy hm⟩
    · refine ⟨isOpen_Iio.union isOpen_Ioi, (lt_or_gt_of_ne hne.1).elim Or.inl fun h ↦ Or.inr
          (lt_of_le_of_ne (not_lt.mp fun hr ↦ hm ⟨h, hr⟩) hne.2.symm),
        fun _ hy ↦ iff_of_false (fun h ↦ hy.elim (fun a ↦ a.not_gt h.1) (fun a ↦ a.not_gt h.2)) hm⟩
  simp only [S, Set.mem_union, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff,
    not_or] at hθ
  obtain ⟨hO0, hx0, hI0⟩ := hU hθ.1; obtain ⟨hO1, hx1, hI1⟩ := hU hθ.2
  exact (continuousAt_const (y := rectBandWeight μ₁ μ₂ θ)).congr (eventually_nhds_iff.mpr
    ⟨(fun φ ↦ φ 0) ⁻¹' U μ₁ (θ 0) ∩ (fun φ ↦ φ 1) ⁻¹' U μ₂ (θ 1),
      fun φ ⟨h0, h1⟩ ↦ by classical simp [rectBandWeight_apply, hI0 _ h0, hI1 _ h1],
      (hO0.preimage (continuous_apply 0)).inter (hO1.preimage (continuous_apply 1)), ⟨hx0, hx1⟩⟩)

private lemma exists_gridFreq_mem_Ioc_local {T : ℕ} (hT : 1 ≤ T) {ω : ℝ}
    (hω : ω ∈ Set.Ioc (-Real.pi + 2 * Real.pi / (T : ℝ)) Real.pi) :
    ∃ x ∈ angularFourierGrid T, ω ∈ Set.Ioc x (x + 2 * Real.pi / (T : ℝ)) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  let z : ℝ := ω * (T : ℝ) / (2 * Real.pi); let ℓ : ℤ := ⌈z⌉ - 1
  have h1 : angularFourierFreq T ℓ < ω := by
    rw [angularFourierFreq_def, div_lt_iff₀ hT0]; linarith [(lt_div_iff₀ Real.two_pi_pos).mp
      (by dsimp [ℓ]; push_cast; linarith [Int.ceil_lt_add_one z] : (ℓ : ℝ) < z)]
  have h2 : ω ≤ angularFourierFreq T ℓ + 2 * Real.pi / (T : ℝ) := by
    rw [angularFourierFreq_def, ← add_div, le_div_iff₀ hT0]; linarith [(div_le_iff₀
      Real.two_pi_pos).mp (by dsimp [ℓ]; push_cast; linarith [Int.le_ceil z] : z ≤ (ℓ : ℝ) + 1)]
  exact ⟨angularFourierFreq T ℓ,
    (mem_angularFourierGrid_iff hT).2 ⟨⟨by linarith [hω.1], h1.le.trans hω.2⟩, ℓ, rfl⟩, ⟨h1, h2⟩⟩

/-- Explicit `O(T⁻¹)` step-discretization rate for `rectBandWeight`
(`\label{exam:g3}`, `\eqref{eq:g-cond}`). -/
theorem hasDiscretizationRate_rectBandWeight (μ₁ μ₂ : ℝ) :
    HasDiscretizationRate (rectBandWeight μ₁ μ₂) := (hasDiscretizationRate_def _).mpr <| by
  refine ⟨48 * Real.pi ^ 2, by positivity, fun T hT ↦ ?_⟩
  let h : ℝ := 2 * Real.pi / (T : ℝ); have hh : 0 ≤ h := by positivity
  let B (μ : ℝ) : Set ℝ :=
    Set.Ioc (-Real.pi) (-Real.pi + h) ∪ Set.Ioc (-μ) (-μ + h) ∪ Set.Ico μ (μ + h)
  have hBm (μ : ℝ) : MeasurableSet (B μ) :=
    (measurableSet_Ioc.union measurableSet_Ioc).union measurableSet_Ico
  have hBvol (μ : ℝ) : (volume : Measure ℝ) (B μ) ≤ ENNReal.ofReal (3 * h) := by
    refine (measure_union_le _ _).trans ((add_le_add (measure_union_le _ _) le_rfl).trans_eq ?_)
    simp only [Real.volume_Ioc, Real.volume_Ico, add_sub_cancel_left]
    rw [← ENNReal.ofReal_add hh hh, ← ENNReal.ofReal_add (by positivity) hh]; ring_nf
  let S₀ : Set (Fin 2 → ℝ) := Set.pi Set.univ ![B μ₁, Set.Ioc (-Real.pi) Real.pi]
  let S₁ : Set (Fin 2 → ℝ) := Set.pi Set.univ ![Set.Ioc (-Real.pi) Real.pi, B μ₂]
  have hS_le {A C : Set ℝ} {a c : ℝ} (ha : 0 ≤ a) (hA : (volume : Measure ℝ) A ≤ ENNReal.ofReal a)
      (hC : (volume : Measure ℝ) C ≤ ENNReal.ofReal c) :
      torusMeasure 2 (Set.pi Set.univ ![A, C]) ≤ ENNReal.ofReal (a * c) := by
    rw [torusMeasure_def, Measure.pi_pi, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact (mul_le_mul' hA hC).trans_eq (ENNReal.ofReal_mul ha).symm
  have hSvol : torusMeasure 2 (S₀ ∪ S₁) ≤ ENNReal.ofReal (24 * Real.pi ^ 2 / (T : ℝ)) := by
    have hpi : (volume : Measure ℝ) (Set.Ioc (-Real.pi) Real.pi) ≤
        ENNReal.ofReal (2 * Real.pi) := by rw [Real.volume_Ioc]; exact le_of_eq (by congr 1; ring)
    refine (measure_union_le S₀ S₁).trans ((add_le_add
      (hS_le (by positivity) (hBvol μ₁) hpi) (hS_le (by positivity) hpi (hBvol μ₂))).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; dsimp [h]; ring
  have hcoord (w μ : ℝ) (hwI : w ∈ Set.Ioc (-Real.pi) Real.pi) (hnB : w ∉ B μ) :
      ∃ x ∈ angularFourierGrid T, w ∈ Set.Ioc x (x + h) ∧
        (w ∈ Set.Ioo (-μ) μ ↔ x ∈ Set.Ioo (-μ) μ) := by
    obtain ⟨x, hxm, hx⟩ := exists_gridFreq_mem_Ioc_local hT
      ⟨by_contra fun hlt ↦ hnB (Or.inl (Or.inl ⟨hwI.1, not_lt.mp hlt⟩)), hwI.2⟩
    exact ⟨x, hxm, hx, fun ⟨hl, hr⟩ ↦ ⟨by_contra fun hle ↦
        hnB (Or.inl (Or.inr ⟨hl, by linarith [not_lt.mp hle, hx.2]⟩)), hx.1.trans hr⟩,
      fun ⟨hl, hr⟩ ↦ ⟨hl.trans hx.1, by_contra fun hle ↦
        hnB (Or.inr ⟨not_lt.mp hle, by linarith [hx.2]⟩)⟩⟩
  have h1 (x : Fin 2 → ℝ) : ‖rectBandWeight μ₁ μ₂ x‖ ≤ 1 := by
    classical rw [rectBandWeight_apply]; split_ifs <;> simp
  have hpt : ∀ ω ∈ torusIocBox 2, ‖rectBandWeight μ₁ μ₂ ω -
      torusStepApprox T (rectBandWeight μ₁ μ₂) ω‖ ≤ (S₀ ∪ S₁).indicator (fun _ ↦ (2 : ℝ)) ω := by
    intro ω hω; rw [torusIocBox_def] at hω; by_cases hbad : ω ∈ S₀ ∪ S₁
    · rw [Set.indicator_of_mem hbad]
      have hst := torusStepApprox_norm_le T (rectBandWeight μ₁ μ₂) zero_le_one (fun x _ ↦ h1 x) ω
      exact (norm_sub_le _ _).trans (by linarith [h1 ω])
    · rw [Set.indicator_of_notMem hbad]
      obtain ⟨x0, hx0m, hx0, he0⟩ := hcoord (ω 0) μ₁ (hω 0 trivial) fun h0 ↦
        hbad (Or.inl (Set.mem_univ_pi.mpr (Fin.forall_fin_two.mpr ⟨h0, hω 1 trivial⟩)))
      obtain ⟨x1, hx1m, hx1, he1⟩ := hcoord (ω 1) μ₂ (hω 1 trivial) fun h1 ↦
        hbad (Or.inr (Set.mem_univ_pi.mpr (Fin.forall_fin_two.mpr ⟨hω 0 trivial, h1⟩)))
      rw [torusStepApprox_eq_of_mem hT (rectBandWeight μ₁ μ₂) (x := ![x0, x1])
        (Fintype.mem_piFinset.mpr (Fin.forall_fin_two.mpr ⟨hx0m, hx1m⟩))
        (Fin.forall_fin_two.mpr ⟨hx0, hx1⟩)]
      classical simp [rectBandWeight_apply, he0, he1]
  have hUm : MeasurableSet (S₀ ∪ S₁) :=
    (MeasurableSet.pi (Set.to_countable _) fun j _ ↦ by
      fin_cases j <;> simp [hBm μ₁, measurableSet_Ioc]).union
    (MeasurableSet.pi (Set.to_countable _) fun j _ ↦ by
      fin_cases j <;> simp [hBm μ₂, measurableSet_Ioc])
  have hintR : Integrable ((S₀ ∪ S₁).indicator (fun _ ↦ (2 : ℝ))) (torusMeasure 2) :=
    (integrable_indicator_iff hUm).mpr
      (integrableOn_const (hSvol.trans_lt ENNReal.ofReal_lt_top).ne)
  refine (setIntegral_mono_on ((integrableOn_torusIocBox_of_isBoundedOnTorus_isAEContinuousOnTorus
    (isBoundedOnTorus_rectBandWeight μ₁ μ₂) (isAEContinuousOnTorus_rectBandWeight μ₁ μ₂)).sub
      (integrableOn_torusStepApprox T (rectBandWeight μ₁ μ₂))).norm hintR.integrableOn
      (measurableSet_torusIocBox 2) hpt).trans ((setIntegral_le_integral hintR
        (ae_of_all _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) _)).trans ?_)
  rw [integral_indicator hUm, setIntegral_const, smul_eq_mul, measureReal_def]
  exact (mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal (by positivity) hSvol)
    (by norm_num)).trans_eq (by ring)

theorem isHermitianWeight_annularBandWeight (r₁ r₂ : ℝ) :
    IsHermitianWeight (annularBandWeight r₁ r₂) := (isHermitianWeight_def _).mpr fun θ ↦ by
  classical simp only [annularBandWeight_apply, Pi.neg_apply, neg_sq]; split_ifs <;> simp
theorem isBoundedOnTorus_annularBandWeight (r₁ r₂ : ℝ) :
    IsBoundedOnTorus (annularBandWeight r₁ r₂) := (isBoundedOnTorus_def _).mpr
  ⟨1, fun θ _ ↦ by classical rw [annularBandWeight_apply]; split_ifs <;> simp⟩

theorem isAEContinuousOnTorus_annularBandWeight (r₁ r₂ : ℝ) :
    IsAEContinuousOnTorus (annularBandWeight r₁ r₂) := by
  rw [isAEContinuousOnTorus_def]
  let N : (Fin 2 → ℝ) → ℝ := fun θ ↦ θ 0 ^ 2 + θ 1 ^ 2; have hNcont : Continuous N := by fun_prop
  have hcircle (r : ℝ) : torusMeasure 2 {θ : Fin 2 → ℝ | N θ = r} = 0 := by
    let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = r}
    have hEm : MeasurableSet E := (isClosed_eq (by fun_prop) continuous_const).measurableSet
    have hslice (x : ℝ) : (volume : Measure ℝ) (Prod.mk x ⁻¹' E) = 0 :=
      measure_mono_null (t := {Real.sqrt (r - x ^ 2), -Real.sqrt (r - x ^ 2)})
        (fun y (hy : x ^ 2 + y ^ 2 = r) ↦ sq_eq_sq_iff_eq_or_eq_neg.mp <| by
          rw [Real.sq_sqrt (by nlinarith [sq_nonneg y])]; linarith)
        ((Set.toFinite _).measure_zero volume)
    rw [torusMeasure_def, show {θ : Fin 2 → ℝ | N θ = r} = MeasurableEquiv.finTwoArrow ⁻¹' E by
        ext θ; simp [N, E], (measurePreserving_finTwoArrow (volume : Measure ℝ)).measure_preimage
        hEm.nullMeasurableSet, Measure.prod_apply hEm]; simp [hslice]
  refine (ae_iff.mpr (le_antisymm ((Measure.restrict_apply_le _ _).trans <| by
      simpa only [not_and_or, not_not, Set.ofPred_or] using
        (measure_union_null (hcircle r₁) (hcircle r₂)).le) bot_le)).mono
    fun θ (⟨h1, h2⟩ : N θ ≠ r₁ ∧ N θ ≠ r₂) ↦ ?_
  by_cases hm : r₁ ≤ N θ ∧ N θ ≤ r₂
  · refine (continuousAt_const (y := annularBandWeight r₁ r₂ θ)).congr
      ((hNcont.continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨lt_of_le_of_ne hm.1 h1.symm,
        lt_of_le_of_ne hm.2 h2⟩)).mono fun φ hφ ↦ by
        classical simp [annularBandWeight_apply, N, hm, hφ.1.le, hφ.2.le])
  · refine (continuousAt_const (y := annularBandWeight r₁ r₂ θ)).congr
      ((hNcont.continuousAt.eventually ((isOpen_Iio.union isOpen_Ioi).mem_nhds <| by
        rw [not_and_or, not_le] at hm
        exact hm.elim Or.inl fun h ↦ Or.inr (lt_of_not_ge h))).mono fun φ hφ ↦ by
        have hnot : ¬ (r₁ ≤ N φ ∧ N φ ≤ r₂) := fun ⟨a, b⟩ ↦
          hφ.elim (fun h ↦ (h.trans_le a).false) (fun h ↦ (b.trans_lt h).false)
        classical simp [annularBandWeight_apply, N, hm, hnot])

end Example4BandWeights

/-! ### 4. Example 5: Bartlett-Type Bispectral Weight (`\label{exam:g4}`) -/
section Example5Bartlett

/-- Bartlett-type triangular bispectral weight `g(λ₁, λ₂) = (π - |λ₁|)(π - |λ₂|)`
(`\label{exam:g4}`). -/
noncomputable def bartlettWeight (θ : Fin 2 → ℝ) : ℂ :=
  (((Real.pi - |θ 0|) * (Real.pi - |θ 1|) : ℝ) : ℂ)
theorem bartlettWeight_def : bartlettWeight = fun θ : Fin 2 → ℝ ↦
    (((Real.pi - |θ 0|) * (Real.pi - |θ 1|) : ℝ) : ℂ) := rfl
theorem bartlettWeight_apply (θ : Fin 2 → ℝ) : bartlettWeight θ =
    (((Real.pi - |θ 0|) * (Real.pi - |θ 1|) : ℝ) : ℂ) := rfl

/-- Exact 1D Fourier coefficient `c_h = ∫_{-π}^π (π - |λ|) e^{-i h λ} dλ` (`\label{exam:g4}`):
`c_0 = π²` and `c_h = (2 - 2 cos(π h)) / h²` for `h ≠ 0`. -/
noncomputable def bartlettFourierCoeff (h : ℤ) : ℝ :=
  if h = 0 then Real.pi ^ 2 else (2 - 2 * Real.cos (Real.pi * (h : ℝ))) / (h : ℝ) ^ 2
theorem bartlettFourierCoeff_def (h : ℤ) : bartlettFourierCoeff h =
    if h = 0 then Real.pi ^ 2 else (2 - 2 * Real.cos (Real.pi * (h : ℝ))) / (h : ℝ) ^ 2 := rfl
@[simp] theorem bartlettFourierCoeff_zero : bartlettFourierCoeff 0 = Real.pi ^ 2 := by
  simp [bartlettFourierCoeff_def]
theorem bartlettFourierCoeff_of_ne_zero {h : ℤ} (hh : h ≠ 0) :
    bartlettFourierCoeff h = (2 - 2 * Real.cos (Real.pi * (h : ℝ))) / (h : ℝ) ^ 2 := by
  simp [bartlettFourierCoeff_def, hh]
@[simp] theorem bartlettFourierCoeff_neg (h : ℤ) :
    bartlettFourierCoeff (-h) = bartlettFourierCoeff h := by
  by_cases hh : h = 0; · subst hh; simp
  · simp [bartlettFourierCoeff_of_ne_zero, neg_ne_zero.mpr hh, hh, Real.cos_neg]

private lemma norm_bartlettWeight_le {θ : Fin 2 → ℝ} (hθ : θ ∈ torusBox 2) :
    ‖bartlettWeight θ‖ ≤ Real.pi ^ 2 := by
  rw [torusBox_def] at hθ; rw [bartlettWeight_apply, norm_real, Real.norm_eq_abs]
  have hb (j : Fin 2) : 0 ≤ Real.pi - |θ j| ∧ Real.pi - |θ j| ≤ Real.pi :=
    ⟨sub_nonneg.mpr (abs_le.mpr (hθ j trivial)), sub_le_self _ (abs_nonneg _)⟩
  rw [abs_of_nonneg (mul_nonneg (hb 0).1 (hb 1).1)]
  exact (mul_le_mul (hb 0).2 (hb 1).2 (hb 1).1 Real.pi_pos.le).trans_eq (sq Real.pi).symm

theorem isHermitianWeight_bartlettWeight : IsHermitianWeight bartlettWeight :=
  (isHermitianWeight_def _).mpr fun θ ↦ by simp [bartlettWeight_apply, abs_neg]
theorem isBoundedOnTorus_bartlettWeight : IsBoundedOnTorus bartlettWeight :=
  (isBoundedOnTorus_def _).mpr ⟨Real.pi ^ 2, fun _ hθ ↦ norm_bartlettWeight_le hθ⟩
theorem isAEContinuousOnTorus_bartlettWeight : IsAEContinuousOnTorus bartlettWeight :=
  IsAEContinuousOnTorus.of_continuous (by rw [bartlettWeight_def]; fun_prop)

theorem hasDiscretizationRate_bartlettWeight : HasDiscretizationRate bartlettWeight := by
  refine (hasDiscretizationRate_of_lipschitz (g := bartlettWeight) (B := Real.pi ^ 2)
    (L := Real.pi) Real.pi_pos.le (fun _ hx ↦ norm_bartlettWeight_le hx) fun x y hx hy ↦ ?_).2.2
  rw [torusBox_def] at hx hy; rw [bartlettWeight_apply, bartlettWeight_apply, ← ofReal_sub,
    norm_real, Real.norm_eq_abs, Fin.sum_univ_two, show (Real.pi - |x 0|) * (Real.pi - |x 1|) -
      (Real.pi - |y 0|) * (Real.pi - |y 1|) = (Real.pi - |x 0|) * (|y 1| - |x 1|) +
      (|y 0| - |x 0|) * (Real.pi - |y 1|) by ring]
  have hpi {a : ℝ} (ha : a ∈ Set.Icc (-Real.pi) Real.pi) : abs (Real.pi - |a|) ≤ Real.pi :=
    abs_le.mpr ⟨by linarith [abs_le.mpr ha, Real.pi_pos], by linarith [abs_nonneg a]⟩
  have hd (j : Fin 2) : abs (|y j| - |x j|) ≤ |x j - y j| :=
    abs_sub_comm (x j) (y j) ▸ abs_abs_sub_abs_le_abs_sub _ _
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  linarith [mul_le_mul (hpi (hx 0 trivial)) (hd 1) (abs_nonneg _) Real.pi_pos.le,
    mul_le_mul (hd 0) (hpi (hy 1 trivial)) (abs_nonneg _) (abs_nonneg _)]

/-- Exact 1D Bartlett integral `∫_{-π}^π (π - |λ|) e^{-i h λ} dλ = c_h` (`\label{exam:g4}`). -/
theorem integral_pi_sub_abs_mul_cexp (h : ℤ) :
    ∫ x in Set.Icc (-Real.pi) Real.pi,
        ((Real.pi - |x| : ℝ) : ℂ) * Complex.exp (-Complex.I * (h : ℂ) * (x : ℂ)) =
      (bartlettFourierCoeff h : ℂ) := by
  have hcont : Continuous fun x : ℝ ↦
      ((Real.pi - |x| : ℝ) : ℂ) * Complex.exp (-Complex.I * (h : ℂ) * (x : ℂ)) := by fun_prop
  have hseg (a b : ℝ) (hab : a ≤ b) (s : ℝ)
      (hs : ∀ x ∈ Set.Icc a b, Real.pi - |x| = Real.pi + s * x) :
      ∫ x in a..b, ((Real.pi - |x| : ℝ) : ℂ) * Complex.exp (-Complex.I * (h : ℂ) * (x : ℂ)) =
      ∫ x in a..b, ((Real.pi + s * x : ℝ) : ℂ) * Complex.exp (-Complex.I * (h : ℂ) * (x : ℂ)) :=
    intervalIntegral.integral_congr fun x hx ↦ by rw [hs x (Set.uIcc_of_le hab ▸ hx)]
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-Real.pi) 0)
      (hcont.intervalIntegrable 0 Real.pi),
    hseg (-Real.pi) 0 (neg_nonpos.mpr Real.pi_pos.le) 1 (fun _ hx ↦ by
      rw [abs_of_nonpos hx.2]; ring),
    hseg 0 Real.pi Real.pi_pos.le (-1) (fun _ hx ↦ by rw [abs_of_nonneg hx.1]; ring)]
  by_cases hh : h = 0
  · subst hh; simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      bartlettFourierCoeff_zero, one_mul, neg_one_mul, intervalIntegral.integral_ofReal,
      ← ofReal_add]; congr 1
    rw [show (fun x : ℝ ↦ Real.pi + x) = fun x ↦ Real.pi + -(-x) from funext fun _ ↦ by ring,
      intervalIntegral.integral_comp_neg (fun x : ℝ ↦ Real.pi + -x), neg_zero, neg_neg, ← two_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ Real.pi * t - t ^ 2 / 2)
        (fun x _ ↦ (((hasDerivAt_id x).const_mul Real.pi).fun_sub
          ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring))
        (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring
  · rw [bartlettFourierCoeff_of_ne_zero hh]
    let c : ℂ := -Complex.I * (h : ℂ)
    have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Int.cast_ne_zero.mpr hh)
    have hint (s p q : ℝ) : ∫ x in p..q, ((Real.pi + s * x : ℝ) : ℂ) * Complex.exp (c * (x : ℂ)) =
        (((Real.pi + s * q : ℝ) : ℂ) / c - (s : ℂ) / c ^ 2) * Complex.exp (c * (q : ℂ)) -
        (((Real.pi + s * p : ℝ) : ℂ) / c - (s : ℂ) / c ^ 2) * Complex.exp (c * (p : ℂ)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦
          (((Real.pi + s * t : ℝ) : ℂ) / c - (s : ℂ) / c ^ 2) * Complex.exp (c * (t : ℂ)))
        (fun x _ ↦
          let h1 : HasDerivAt (fun t : ℝ ↦ ((Real.pi + s * t : ℝ) : ℂ) / c - (s : ℂ) / c ^ 2)
              ((s : ℂ) / c) x := by
            simpa only [ofReal_add, ofReal_mul, ofRealCLM_apply, ofReal_one, mul_one] using
              ((((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (s : ℂ)).const_add
                (Real.pi : ℂ)).div_const c).sub_const ((s : ℂ) / c ^ 2)
          let h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
              (Complex.exp (c * (x : ℂ)) * c) x := by
            simpa only [ofRealCLM_apply, ofReal_one, mul_one] using
              ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c).cexp
          (h1.mul h2).congr_deriv (by push_cast; field_simp [hc]; ring))
        (Continuous.intervalIntegrable (by fun_prop) p q)
    have hsin : Real.sin (Real.pi * (h : ℝ)) = 0 :=
      mul_comm Real.pi (h : ℝ) ▸ Real.sin_int_mul_pi h
    have hep : Complex.exp (c * (Real.pi : ℂ)) = (Real.cos (Real.pi * (h : ℝ)) : ℂ) := by
      rw [show c * (Real.pi : ℂ) = ((-(Real.pi * (h : ℝ)) : ℝ) : ℂ) * Complex.I by
          dsimp [c]; push_cast; ring, Complex.exp_mul_I, ofReal_neg, Complex.cos_neg,
        Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hsin]; simp
    have hem : Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) = (Real.cos (Real.pi * (h : ℝ)) : ℂ) := by
      rw [show c * ((-Real.pi : ℝ) : ℂ) = ((Real.pi * (h : ℝ) : ℝ) : ℂ) * Complex.I by
          dsimp [c]; push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, hsin]; simp
    simp only [show ∀ x : ℝ, -Complex.I * (h : ℂ) * (x : ℂ) = c * (x : ℂ) from fun _ ↦ rfl]
    rw [hint 1 (-Real.pi) 0, hint (-1) 0 Real.pi, hep, hem,
      show Real.pi + 1 * (-Real.pi) = 0 by ring, show Real.pi + (-1) * Real.pi = 0 by ring]
    simp only [mul_zero, add_zero, ofReal_zero, Complex.exp_zero, mul_one, zero_div]
    rw [show c ^ 2 = -((h : ℂ) ^ 2) by dsimp [c]; rw [mul_pow, neg_sq, Complex.I_sq]; ring]
    push_cast; have hhC : (h : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.mpr hh)
    field_simp [hc, hhC]; ring

/-- 2D Fubini integral of `bartlettWeight` against `e^{-i(h₀ θ₀ + h₁ θ₁)}` on `[-π, π]²`
(`\label{exam:g4}`). -/
theorem integral_bartlettWeight_mul_cexp (h : Fin 2 → ℤ) :
    ∫ θ in torusBox 2, bartlettWeight θ *
        Complex.exp (-Complex.I * ∑ j : Fin 2, (h j : ℂ) * (θ j : ℂ)) ∂(torusMeasure 2) =
      (bartlettFourierCoeff (h 0) * bartlettFourierCoeff (h 1) : ℂ) := by
  rw [torusBox_def, torusMeasure_def, Measure.restrict_pi_pi (fun _ ↦ volume) _,
    show (fun θ : Fin 2 → ℝ ↦ bartlettWeight θ *
          Complex.exp (-Complex.I * ∑ j : Fin 2, (h j : ℂ) * (θ j : ℂ))) =
        fun θ ↦ ∏ j : Fin 2, (((Real.pi - |θ j| : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (h j : ℂ) * (θ j : ℂ))) from funext fun θ ↦ by
      rw [Fin.prod_univ_two, bartlettWeight_apply, Fin.sum_univ_two, show -Complex.I *
        ((h 0 : ℂ) * (θ 0 : ℂ) + (h 1 : ℂ) * (θ 1 : ℂ)) = (-Complex.I * (h 0 : ℂ) * (θ 0 : ℂ)) +
        (-Complex.I * (h 1 : ℂ) * (θ 1 : ℂ)) by ring, Complex.exp_add]; push_cast; ring,
    integral_fintype_prod_eq_prod (f := fun j (x : ℝ) ↦ ((Real.pi - |x| : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (h j : ℂ) * (x : ℂ))), Fin.prod_univ_two,
    integral_pi_sub_abs_mul_cexp (h 0), integral_pi_sub_abs_mul_cexp (h 1), ← ofReal_mul]

end Example5Bartlett

end Papers.arxiv_2410_15187
