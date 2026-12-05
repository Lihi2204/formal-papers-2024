module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kirch, Alexander Meier, Renate
   Meyer, Yifu Tang, "Asymptotic considerations in a Bayesian linear model with
   nonparametrically modelled time series innovations", arXiv:2409.16207 (v1),
   https://arxiv.org/abs/2409.16207. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16207.SpectralSpace

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Stationary Spectral Regularity, Orthogonal Real DFT, and Whittle Laws

This module proves the Fourier inversion and `(a - 1)`-Hölder derivative regularity under the
stationary spectral model assumption `IsSpectralModelAssump`, together with orthogonality of the
real discrete Fourier transform matrix `F_n`, eigenvalue bounds for `D_n(f)`, and the equivalence
and density formulas for the time- and frequency-domain Whittle Gaussian laws in Claudia Kirch,
Alexander Meier, Renate Meyer, and Yifu Tang, *"Asymptotic considerations in a Bayesian linear
model with nonparametrically modelled time series innovations"* (`arXiv:2409.16207v1`), proved
under standard Lean axioms.

## Main declarations

- **Fourier inversion and `(a - 1)`-Hölder derivative regularity**:
  `evenExtendSpec_eq_fourierSeries_int`, `evenExtendSpec_eq_fourierSeries_nat`,
  `IsSpectralModelAssump.exists_holder_deriv`, `IsSpectralModelAssump.isSpecC1`,
  `IsSpectralModelAssump.hasBoundedSpecSlope`.
- **Orthogonal real DFT and Whittle laws**:
  `transpose_mul_realDFTMatrix`, `realDFTMatrix_mul_transpose`, `det_realDFTMatrix_abs`,
  `norm_freqObs`, `freqDesign_transpose_mul_self`, `isHermitian_whittleDiag`,
  `whittleDiag_posDef`, `whittleDiag_inv`, `le_minEigenvalue_whittleDiag`,
  `maxEigenvalue_whittleDiag_le`, `le_minEigenvalue_whittleDiag_of_mem_specTruncSet`,
  `maxEigenvalue_whittleDiag_le_of_mem_specTruncSet`, `map_freqObs_whittleLinearLaw`,
  `whittleLinearLaw_eq_withDensity`, `whittleFreqLaw_eq_map_pi_gaussianReal`.

## Source correspondence

- `BvM.tex` (`arXiv:2409.16207v1`):
  - `\label{ass:fModel}` (L163–172): Fourier series inversion and `C^{1, a - 1}` regularity.
  - `\label{eq:whittleLinearModel}`–`\label{eq_formular_Fn}` (L236–259): orthogonality of `F_n`,
    norm and Gram preservation, `D_n(f)` spectrum, and equivalence of Whittle laws and density.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16207

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 4. Fourier Series Inversion and `(a - 1)`-Hölder Regularity -/

private theorem summable_int_of_even_nat {u : ℤ → ℝ}
    (heven : ∀ k : ℤ, u (-k) = u k) (hu : Summable (fun h : ℕ ↦ |u (h : ℤ)|)) : Summable u := by
  have hnat : Summable (fun n : ℕ ↦ u (n : ℤ)) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hu)
  exact Summable.of_nat_of_neg hnat (by simpa only [heven] using hnat)

private theorem tsum_int_of_even {u : ℤ → ℝ}
    (heven : ∀ k : ℤ, u (-k) = u k) (hu : Summable (fun h : ℕ ↦ |u (h : ℤ)|)) :
    (∑' k : ℤ, u k) = u 0 + 2 * ∑' h : ℕ, if h = 0 then 0 else u (h : ℤ) := by
  have hnat : Summable (fun n : ℕ ↦ u (n : ℤ)) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hu)
  have hite : Summable (fun h : ℕ ↦ if h = 0 then (0 : ℝ) else u (h : ℤ)) :=
    Summable.of_norm <| hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun h ↦ by
      split_ifs <;> simp [Real.norm_eq_abs]
  rw [hnat.tsum_of_nat_of_neg (by simpa only [heven] using hnat)]
  simp only [heven]
  rw [hnat.tsum_eq_zero_add, hite.tsum_eq_zero_add]; simp only [↓reduceIte, zero_add,
    Nat.add_eq_zero_iff, one_ne_zero, and_false]; ring

private theorem hasSum_evenExtendSpec_fourier_of_summable {f₀ : SpecFun}
    (hsum : Summable (fun h : ℕ ↦ |specAutocov f₀ (h : ℤ)|)) (ω : ℝ) :
    HasSum (fun k : ℤ ↦ (2 * Real.pi)⁻¹ * specAutocov f₀ k * Real.cos ((k : ℝ) * ω))
      (evenExtendSpec f₀ ω) := by
  set T : ℝ := 2 * Real.pi; have hT_pos : 0 < T := by positivity
  let : Fact (0 < T) := ⟨hT_pos⟩
  have hperC : Function.Periodic (fun x : ℝ ↦ (evenExtendSpec f₀ x : ℂ)) T := fun x ↦
    congrArg Complex.ofReal (evenExtendSpec_periodic f₀ x)
  set G : C(AddCircle T, ℂ) := ⟨hperC.lift, isQuotientMap_quotient_mk'.continuous_iff.mpr
    (Complex.continuous_ofReal.comp (continuous_evenExtendSpec f₀))⟩
  have harg_eq : ∀ (k : ℤ) (x : ℝ), (2 : ℂ) * ↑Real.pi * Complex.I * ↑k * ↑x / ↑T =
      (((k : ℝ) * x : ℝ) : ℂ) * Complex.I := fun k x ↦ by
    have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT_pos.ne'
    simp only [T, Complex.ofReal_mul, Complex.ofReal_ofNat] at hT_ne ⊢; push_cast; field_simp
  have hcoeff : ∀ k : ℤ, fourierCoeff G k = (((2 * Real.pi)⁻¹ * specAutocov f₀ k : ℝ) : ℂ) :=
    fun k ↦ by
      rw [fourierCoeff_eq_intervalIntegral G k 0, zero_add]
      have hsin_zero : ∫ x in (0 : ℝ)..T, evenExtendSpec f₀ x * Real.sin ((k : ℝ) * x) = 0 := by
        have hper_sin : Function.Periodic
            (fun x ↦ evenExtendSpec f₀ x * Real.sin ((k : ℝ) * x)) T := fun x ↦ by
          have hs : Real.sin ((k : ℝ) * (x + T)) = Real.sin ((k : ℝ) * x) := by
            rw [show (k : ℝ) * (x + T) = (k : ℝ) * x + (k : ℝ) * (2 * Real.pi) by
              simp only [T]; ring]
            exact Real.sin_add_int_mul_two_pi _ k
          simp only [T] at hs ⊢; rw [evenExtendSpec_add_two_pi, hs]
        have hshift := hper_sin.intervalIntegral_add_eq 0 (-Real.pi)
        rw [zero_add, show -Real.pi + T = Real.pi by simp only [T]; ring] at hshift
        rw [hshift]
        have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
          (fun x ↦ evenExtendSpec f₀ x * Real.sin ((k : ℝ) * x))
        rw [neg_neg, show (fun x ↦ evenExtendSpec f₀ (-x) * Real.sin ((k : ℝ) * -x)) =
            fun x ↦ -(evenExtendSpec f₀ x * Real.sin ((k : ℝ) * x)) by
          ext x; rw [evenExtendSpec_neg, mul_neg, Real.sin_neg, mul_neg],
          intervalIntegral.integral_neg] at hcomp
        linarith
      have hfn : (fun x : ℝ ↦ @fourier T (-k) x • G x) =
          fun x : ℝ ↦ ((evenExtendSpec f₀ x * Real.cos ((k : ℝ) * x) : ℝ) : ℂ) -
            ((evenExtendSpec f₀ x * Real.sin ((k : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
        ext x; change @fourier T (-k) (x : AddCircle T) * (evenExtendSpec f₀ x : ℂ) = _
        rw [fourier_coe_apply, harg_eq (-k) x, Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin, Int.cast_neg, neg_mul, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      have hcI : IntervalIntegrable
          (fun x ↦ ((evenExtendSpec f₀ x * Real.cos ((k : ℝ) * x) : ℝ) : ℂ)) volume 0 T :=
        (Complex.continuous_ofReal.comp ((continuous_evenExtendSpec f₀).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 T
      have hsI : IntervalIntegrable
          (fun x ↦ ((evenExtendSpec f₀ x * Real.sin ((k : ℝ) * x) : ℝ) : ℂ) * Complex.I)
          volume 0 T :=
        ((Complex.continuous_ofReal.comp ((continuous_evenExtendSpec f₀).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).mul
          continuous_const).intervalIntegrable 0 T
      rw [hfn, intervalIntegral.integral_sub hcI hsI, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hsin_zero,
        Complex.ofReal_zero, zero_mul, sub_zero, specAutocov_apply, Complex.real_smul, one_div,
        Complex.ofReal_mul, Complex.ofReal_inv]
  have hsum_coeff : Summable (fourierCoeff G) := Summable.of_norm <| by
    rw [show (fun k : ℤ ↦ ‖fourierCoeff G k‖) = fun k : ℤ ↦ (2 * Real.pi)⁻¹ * |specAutocov f₀ k|
      from funext fun k ↦ by
        rw [hcoeff k, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_pos (inv_pos.mpr hT_pos)]]
    exact Summable.mul_left _ <| summable_int_of_even_nat
      (fun k ↦ by simp only [specAutocov_neg]) (by simpa only [abs_abs] using hsum)
  have hre := Complex.reCLM.hasSum
    (has_pointwise_sum_fourier_series_of_summable hsum_coeff (ω : AddCircle T))
  rw [show Complex.reCLM (G (ω : AddCircle T)) = evenExtendSpec f₀ ω
    from Complex.ofReal_re _] at hre
  refine hre.congr_fun fun k ↦ Eq.symm ?_
  change (fourierCoeff G k * @fourier T k (ω : AddCircle T)).re = _
  rw [hcoeff k, fourier_coe_apply, harg_eq k ω, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]; ring

private theorem summable_specAutocov_of_assump {f₀ : SpecFun} {a : ℝ}
    (hf₀ : IsSpectralModelAssump f₀ a) :
    Summable (fun h : ℕ ↦ |specAutocov f₀ (h : ℤ)|) ∧
      Summable (fun h : ℕ ↦ |specAutocov f₀ (h : ℤ)| * (h : ℝ)) := by
  obtain ⟨_, ha1, _, hsum⟩ := isSpectralModelAssump_iff.mp hf₀
  refine ⟨(summable_nat_add_iff 1).mp <| ((summable_nat_add_iff 1).mpr hsum).of_nonneg_of_le
      (fun _ ↦ abs_nonneg _) fun n ↦ le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_rpow (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)) (by linarith)),
    (summable_nat_add_iff 1).mp <| ((summable_nat_add_iff 1).mpr hsum).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) fun n ↦ mul_le_mul_of_nonneg_left
        (by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n) : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
            ha1.le)
        (abs_nonneg _)⟩

/-- Bilateral Fourier series inversion `evenExtendSpec f₀ ω = (2π)⁻¹ ∑_{h ∈ ℤ} γ₀(h) cos(h ω)`
under `IsSpectralModelAssump f₀ a`. -/
theorem evenExtendSpec_eq_fourierSeries_int {f₀ : SpecFun} {a : ℝ}
    (hf₀ : IsSpectralModelAssump f₀ a) (ω : ℝ) :
    evenExtendSpec f₀ ω =
      (2 * Real.pi)⁻¹ * ∑' h : ℤ, specAutocov f₀ h * Real.cos ((h : ℝ) * ω) := by
  rw [← (hasSum_evenExtendSpec_fourier_of_summable
    (summable_specAutocov_of_assump hf₀).1 ω).tsum_eq, ← tsum_mul_left]
  congr 1; ext k; ring

/-- One-sided cosine series inversion
`evenExtendSpec f₀ ω = (2π)⁻¹ (γ₀(0) + 2 ∑_{h ≥ 1} γ₀(h) cos(h ω))` under
`IsSpectralModelAssump f₀ a`. -/
theorem evenExtendSpec_eq_fourierSeries_nat {f₀ : SpecFun} {a : ℝ}
    (hf₀ : IsSpectralModelAssump f₀ a) (ω : ℝ) :
    evenExtendSpec f₀ ω =
      (2 * Real.pi)⁻¹ * (specAutocov f₀ 0 +
        2 * ∑' h : ℕ, if h = 0 then 0 else specAutocov f₀ (h : ℤ) * Real.cos ((h : ℝ) * ω)) := by
  rw [evenExtendSpec_eq_fourierSeries_int hf₀ ω]; congr 1
  set u : ℤ → ℝ := fun k ↦ specAutocov f₀ k * Real.cos ((k : ℝ) * ω)
  have hts := tsum_int_of_even (u := u)
    (fun k ↦ by dsimp only [u]; rw [specAutocov_neg, Int.cast_neg, neg_mul, Real.cos_neg])
    ((summable_specAutocov_of_assump hf₀).1.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun h ↦ by
      dsimp only [u]; rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  simpa only [u, Int.cast_zero, zero_mul, Real.cos_zero, mul_one, Int.cast_natCast] using hts

private theorem abs_sin_sub_sin_le_two_mul_rpow {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (x y : ℝ) : |Real.sin x - Real.sin y| ≤ 2 * |x - y| ^ α := by
  set d : ℝ := |x - y|
  rcases eq_or_lt_of_le (abs_nonneg (x - y)) with hd0 | hd_pos
  · simp [d, sub_eq_zero.mp (abs_eq_zero.mp hd0.symm), Real.zero_rpow hα₀.ne']
  · rcases le_or_gt d 1 with hd_le1 | hd_gt1
    · have hmvt : |Real.sin x - Real.sin y| ≤ d := by
        rw [Real.sin_sub_sin, abs_mul, abs_mul, Nat.abs_ofNat]
        calc 2 * |Real.sin ((x - y) / 2)| * |Real.cos ((x + y) / 2)|
            ≤ 2 * |(x - y) / 2| * 1 := mul_le_mul (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs
              zero_le_two) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
          _ = d := by simp only [d, abs_div, Nat.abs_ofNat]; ring
      have hrpow : d ≤ d ^ α := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le1 hα₁
      linarith [Real.rpow_nonneg hd_pos.le α]
    · have h2 : |Real.sin x - Real.sin y| ≤ 2 :=
        (abs_sub _ _).trans ((add_le_add (Real.abs_sin_le_one x) (Real.abs_sin_le_one y)).trans_eq
          (by norm_num))
      linarith [Real.one_le_rpow hd_gt1.le hα₀.le]

/-- Under `IsSpectralModelAssump f₀ a`, `f₀` is continuously differentiable on `[0, π]` and its
derivative `f₀'` is `(a - 1)`-Hölder continuous. -/
theorem IsSpectralModelAssump.exists_holder_deriv {f₀ : SpecFun} {a : ℝ}
    (hf₀ : IsSpectralModelAssump f₀ a) :
    ∃ (f₀' : SpecFun) (L : ℝ), 0 ≤ L ∧
      (∀ ω : SpecDom, HasDerivWithinAt (Set.IccExtend Real.pi_pos.le f₀) (f₀' ω)
        (Set.Icc (0 : ℝ) Real.pi) (ω : ℝ)) ∧
      ∀ ω₁ ω₂ : SpecDom, |f₀' ω₁ - f₀' ω₂| ≤ L * |(ω₁ : ℝ) - (ω₂ : ℝ)| ^ (a - 1) := by
  obtain ⟨_, ha1, ha2, hsum_a⟩ := isSpectralModelAssump_iff.mp hf₀
  obtain ⟨hsum0, hsum1⟩ := summable_specAutocov_of_assump hf₀
  set gTerm : ℕ → ℝ → ℝ := fun h x ↦ if h = 0 then (2 * Real.pi)⁻¹ * specAutocov f₀ 0
    else Real.pi⁻¹ * specAutocov f₀ (h : ℤ) * Real.cos ((h : ℝ) * x)
  set gDeriv : ℕ → ℝ → ℝ := fun h x ↦ if h = 0 then 0
    else -Real.pi⁻¹ * specAutocov f₀ (h : ℤ) * (h : ℝ) * Real.sin ((h : ℝ) * x)
  set uBound : ℕ → ℝ := fun h ↦ Real.pi⁻¹ * (|specAutocov f₀ (h : ℤ)| * (h : ℝ))
  have hu_sum : Summable uBound := hsum1.mul_left Real.pi⁻¹
  have hg_deriv : ∀ h : ℕ, ∀ x : ℝ, HasDerivAt (gTerm h) (gDeriv h x) x := fun h x ↦ by
    dsimp only [gTerm, gDeriv]; split_ifs with hh
    · exact hasDerivAt_const x _
    · exact (((((hasDerivAt_id' x).const_mul (h : ℝ)).cos.const_mul
        (Real.pi⁻¹ * specAutocov f₀ (h : ℤ)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hg'_le : ∀ h : ℕ, ∀ x : ℝ, ‖gDeriv h x‖ ≤ uBound h := fun h x ↦ by
    dsimp only [gDeriv, uBound]; rw [Real.norm_eq_abs]; split_ifs with hh
    · subst hh; simp
    · rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr Real.pi_pos),
        abs_of_nonneg (a := (h : ℝ)) (Nat.cast_nonneg h)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans_eq (by ring)
  have hg_sum : ∀ x : ℝ, Summable (fun h : ℕ ↦ gTerm h x) := fun x ↦
    Summable.of_norm <|
      (hsum0.mul_left Real.pi⁻¹).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun h ↦ by
        dsimp only [gTerm]; rw [Real.norm_eq_abs]; split_ifs with hh
        · subst hh; rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ Real.pi_pos (by linarith [Real.pi_pos]))
            (abs_nonneg _)
        · rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have htsum_eq : ∀ x : ℝ, evenExtendSpec f₀ x = ∑' h : ℕ, gTerm h x := fun x ↦ by
    rw [(hg_sum x).tsum_eq_zero_add, evenExtendSpec_eq_fourierSeries_nat hf₀ x]
    set sIte : ℕ → ℝ := fun h ↦
      if h = 0 then 0 else specAutocov f₀ (h : ℤ) * Real.cos ((h : ℝ) * x)
    have hsIte : Summable sIte :=
      Summable.of_norm <| hsum0.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun h ↦ by
        dsimp only [sIte]; rw [Real.norm_eq_abs]; split_ifs
        · simp
        · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    rw [hsIte.tsum_eq_zero_add,
      show (∑' n : ℕ, gTerm (n + 1) x) = Real.pi⁻¹ * ∑' n : ℕ, sIte (n + 1) by
        rw [← tsum_mul_left]; congr 1; ext n
        simp only [gTerm, sIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          mul_assoc]]
    simp only [gTerm, sIte, ↓reduceIte, zero_add]
    set S : ℝ := ∑' n : ℕ,
      if n + 1 = 0 then 0 else specAutocov f₀ ↑(n + 1) * Real.cos (↑(n + 1) * x)
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  set dFun : ℝ → ℝ := fun x ↦ ∑' h : ℕ, gDeriv h x
  set L : ℝ := 2 * Real.pi⁻¹ * ∑' h : ℕ, |specAutocov f₀ (h : ℤ)| * (h : ℝ) ^ a
  have hL_nonneg : 0 ≤ L :=
    mul_nonneg (by positivity) (tsum_nonneg fun h ↦ mul_nonneg (abs_nonneg _) (by positivity))
  have hholder : ∀ x y : ℝ, |dFun x - dFun y| ≤ L * |x - y| ^ (a - 1) := fun x y ↦ by
    have hd_sum : ∀ z : ℝ, Summable (fun h : ℕ ↦ gDeriv h z) := fun z ↦
      Summable.of_norm (hu_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun h ↦ hg'_le h z)
    dsimp only [dFun]; rw [← (hd_sum x).tsum_sub (hd_sum y), ← Real.norm_eq_abs]
    set bTerm : ℕ → ℝ := fun h ↦
      2 * Real.pi⁻¹ * (|specAutocov f₀ (h : ℤ)| * (h : ℝ) ^ a) * |x - y| ^ (a - 1)
    have hb_sum : Summable bTerm :=
      (hsum_a.mul_left (2 * Real.pi⁻¹)).mul_right (|x - y| ^ (a - 1))
    have hterm_le : ∀ h : ℕ, ‖gDeriv h x - gDeriv h y‖ ≤ bTerm h := fun h ↦ by
      dsimp only [gDeriv, bTerm]; rw [Real.norm_eq_abs]; split_ifs with hh
      · subst hh; simp [Real.zero_rpow (by linarith : a ≠ 0)]
      · have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hh)
        rw [show -Real.pi⁻¹ * specAutocov f₀ (h : ℤ) * (h : ℝ) * Real.sin ((h : ℝ) * x) -
            -Real.pi⁻¹ * specAutocov f₀ (h : ℤ) * (h : ℝ) * Real.sin ((h : ℝ) * y) =
            -(Real.pi⁻¹ * specAutocov f₀ (h : ℤ) * (h : ℝ)) *
              (Real.sin ((h : ℝ) * x) - Real.sin ((h : ℝ) * y)) by ring,
          abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos),
          abs_of_pos hh_pos]
        have hsin := abs_sin_sub_sin_le_two_mul_rpow (by linarith : 0 < a - 1)
          (by linarith : a - 1 ≤ 1) ((h : ℝ) * x) ((h : ℝ) * y)
        rw [← mul_sub, abs_mul, abs_of_pos hh_pos, Real.mul_rpow hh_pos.le (abs_nonneg _)] at hsin
        have hpow : (h : ℝ) * (h : ℝ) ^ (a - 1) = (h : ℝ) ^ a := by
          have := (Real.rpow_add hh_pos 1 (a - 1)).symm
          rwa [Real.rpow_one, add_sub_cancel] at this
        calc Real.pi⁻¹ * |specAutocov f₀ (h : ℤ)| * (h : ℝ) *
              |Real.sin ((h : ℝ) * x) - Real.sin ((h : ℝ) * y)|
            ≤ Real.pi⁻¹ * |specAutocov f₀ (h : ℤ)| * (h : ℝ) *
                (2 * ((h : ℝ) ^ (a - 1) * |x - y| ^ (a - 1))) :=
              mul_le_mul_of_nonneg_left hsin (by positivity)
          _ = 2 * Real.pi⁻¹ * (|specAutocov f₀ (h : ℤ)| * ((h : ℝ) * (h : ℝ) ^ (a - 1))) *
                |x - y| ^ (a - 1) := by ring
          _ = _ := by rw [hpow]
    have hnorm_sum := hb_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans <|
      (Summable.tsum_le_tsum hterm_le hnorm_sum hb_sum).trans_eq <| by
        simp only [bTerm, L, tsum_mul_right, tsum_mul_left]
  have hd_cont : Continuous dFun := Metric.continuous_iff.mpr fun x ε hε ↦ by
    have ha_pos : 0 < a - 1 := by linarith
    set r : ℝ := (ε / (L + 1)) ^ ((a - 1)⁻¹)
    refine ⟨r, Real.rpow_pos_of_pos (div_pos hε (by linarith)) _, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢; rw [abs_sub_comm]
    have hy_rpow : |x - y| ^ (a - 1) ≤ ε / (L + 1) := by
      rw [abs_sub_comm, ← show r ^ (a - 1) = ε / (L + 1) by
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ ha_pos.ne', Real.rpow_one]]
      exact Real.rpow_le_rpow (abs_nonneg _) hy.le ha_pos.le
    calc |dFun x - dFun y| ≤ L * (ε / (L + 1)) :=
          (hholder x y).trans (mul_le_mul_of_nonneg_left hy_rpow hL_nonneg)
      _ < (L + 1) * (ε / (L + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one L) (div_pos hε (by linarith))
      _ = ε := mul_div_cancel₀ ε (by linarith)
  refine ⟨⟨fun ω : SpecDom ↦ dFun (ω : ℝ), hd_cont.comp continuous_subtype_val⟩, L, hL_nonneg,
    fun ω ↦ ?_, fun ω₁ ω₂ ↦ hholder (ω₁ : ℝ) (ω₂ : ℝ)⟩
  refine ((hasDerivAt_tsum hu_sum hg_deriv hg'_le (hg_sum 0) (ω : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall htsum_eq)).hasDerivWithinAt.congr (fun x hx ↦ ?_)
    (by rw [Set.IccExtend_val, evenExtendSpec_coe])
  rw [Set.IccExtend_of_mem _ _ hx, evenExtendSpec_apply]
  congr 1; ext; exact (coe_foldToSpecDom_of_mem hx).symm

/-- Under `IsSpectralModelAssump f₀ a`, `IsSpecC1 f₀` holds. -/
theorem IsSpectralModelAssump.isSpecC1 {f₀ : SpecFun} {a : ℝ}
    (hf₀ : IsSpectralModelAssump f₀ a) : IsSpecC1 f₀ := by
  obtain ⟨f₀', _, _, hf₀', _⟩ := hf₀.exists_holder_deriv
  exact isSpecC1_iff.mpr ⟨f₀', hf₀'⟩

/-- Under `IsSpectralModelAssump f₀ a`, `HasBoundedSpecSlope f₀` holds. -/
theorem IsSpectralModelAssump.hasBoundedSpecSlope {f₀ : SpecFun} {a : ℝ}
    (hf₀ : IsSpectralModelAssump f₀ a) : HasBoundedSpecSlope f₀ :=
  hf₀.isSpecC1.hasBoundedSpecSlope

/-! ### 5. Real Orthogonal DFT `F_n` and Whittle Frequency- and Time-Domain Laws -/

private theorem sum_pow_exp_two_pi_I_div_nat {n : ℕ} (hn : 0 < n) (t s : Fin n) :
    (∑ m ∈ Finset.range n,
      Complex.exp (2 * Real.pi * Complex.I * (((t.1 : ℂ) - (s.1 : ℂ)) / (n : ℂ))) ^ m) =
      if t = s then (n : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((t.1 : ℂ) - (s.1 : ℂ)) / (n : ℂ)))
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  by_cases hts : t = s
  · subst hts; simp [ζ]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hts]
    have hζ_ne1 : ζ ≠ 1 := fun h1 ↦ by
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have him : 2 * Real.pi * (((t.1 : ℝ) - (s.1 : ℝ)) / (n : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
        have h := congrArg Complex.im hk
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (((t.1 : ℂ) - (s.1 : ℂ)) / (n : ℂ)) =
              ((2 * Real.pi * (((t.1 : ℝ) - (s.1 : ℝ)) / (n : ℝ)) : ℝ) : ℂ) * Complex.I by
              push_cast; ring,
            show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
              (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring] at h
        simpa [Complex.mul_im] using h
      have hsub : (t.1 : ℝ) - (s.1 : ℝ) = (k : ℝ) * (n : ℝ) :=
        (div_eq_iff (Nat.cast_ne_zero.mpr hn.ne')).mp
          (mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith))
      have habs : |(t.1 : ℝ) - (s.1 : ℝ)| < (n : ℝ) :=
        abs_sub_lt_iff.mpr
          ⟨by linarith [(Nat.cast_lt (α := ℝ)).mpr t.2, Nat.cast_nonneg (α := ℝ) s.1],
           by linarith [(Nat.cast_lt (α := ℝ)).mpr s.2, Nat.cast_nonneg (α := ℝ) t.1]⟩
      have hk0 : k = 0 := by
        by_contra hk_ne
        have hprod : (n : ℝ) ≤ |(k : ℝ) * (n : ℝ)| := by
          rw [abs_mul, abs_of_pos (a := (n : ℝ)) (Nat.cast_pos.mpr hn)]
          exact le_mul_of_one_le_left (Nat.cast_nonneg n) (by exact_mod_cast Int.one_le_abs hk_ne)
        linarith [hsub ▸ habs]
      subst hk0; simp only [Int.cast_zero, zero_mul] at hsub
      exact hts (Fin.ext (Nat.cast_injective (by linarith : (t.1 : ℝ) = (s.1 : ℝ))))
    have hζn : ζ ^ n = 1 := by
      rw [← Complex.exp_nat_mul, show (n : ℂ) *
        (2 * Real.pi * Complex.I * (((t.1 : ℂ) - (s.1 : ℂ)) / (n : ℂ))) =
        (((t.1 : ℤ) - (s.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [geom_sum_eq hζ_ne1, hζn, sub_self, zero_div]

private theorem realDFT_pair_add_eq {n : ℕ} (hn : 0 < n) (t s : Fin n) (j : ℕ)
    (hj0 : 1 ≤ j) (hj : 2 * j < n) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((t.1 : ℂ) - (s.1 : ℂ)) / (n : ℂ)))
    ((realDFTMatrix n ⟨2 * j - 1, by omega⟩ t * realDFTMatrix n ⟨2 * j - 1, by omega⟩ s +
      realDFTMatrix n ⟨2 * j, by omega⟩ t * realDFTMatrix n ⟨2 * j, by omega⟩ s : ℝ) : ℂ) =
      (n : ℂ)⁻¹ * (ζ ^ j + ζ ^ (n - j)) := by
  intro ζ
  have h1_ne0 : 2 * j - 1 ≠ 0 := by omega
  have h1_nl : ¬ (Even n ∧ 2 * j - 1 = n - 1) := by intro ⟨_, h⟩; omega
  have h1_odd : Odd (2 * j - 1) := ⟨j - 1, by omega⟩
  have h1_div : (2 * j - 1 + 1) / 2 = j := by
    rw [show 2 * j - 1 + 1 = 2 * j by omega]; exact Nat.mul_div_cancel_left j two_pos
  have h2_ne0 : 2 * j ≠ 0 := by omega
  have h2_nl : ¬ (Even n ∧ 2 * j = n - 1) := by rintro ⟨⟨m, hm⟩, h⟩; omega
  have h2_no : ¬ Odd (2 * j) := Nat.not_odd_iff_even.mpr ⟨j, by omega⟩
  have h2_div : (2 * j + 1) / 2 = j := by omega
  have hr1 : ∀ u : Fin n, realDFTMatrix n ⟨2 * j - 1, by omega⟩ u =
      Real.sqrt (2 / (n : ℝ)) *
        Real.cos (2 * Real.pi * (j : ℝ) * ((u.1 + 1 : ℕ) : ℝ) / (n : ℝ)) :=
    fun u ↦ by rw [realDFTMatrix_apply]; simp only [h1_ne0, h1_nl, h1_odd, h1_div, ↓reduceIte]
  have hr2 : ∀ u : Fin n, realDFTMatrix n ⟨2 * j, by omega⟩ u =
      -Real.sqrt (2 / (n : ℝ)) *
        Real.sin (2 * Real.pi * (j : ℝ) * ((u.1 + 1 : ℕ) : ℝ) / (n : ℝ)) :=
    fun u ↦ by rw [realDFTMatrix_apply]; simp only [h2_ne0, h2_nl, h2_no, h2_div, ↓reduceIte]
  set θ : ℝ := 2 * Real.pi * (j : ℝ) * ((t.1 : ℝ) - (s.1 : ℝ)) / (n : ℝ)
  have hreal : realDFTMatrix n ⟨2 * j - 1, by omega⟩ t * realDFTMatrix n ⟨2 * j - 1, by omega⟩ s +
      realDFTMatrix n ⟨2 * j, by omega⟩ t * realDFTMatrix n ⟨2 * j, by omega⟩ s =
      (2 / (n : ℝ)) * Real.cos θ := by
    rw [hr1 t, hr1 s, hr2 t, hr2 s, show θ =
      2 * Real.pi * (j : ℝ) * ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ) -
      2 * Real.pi * (j : ℝ) * ((s.1 + 1 : ℕ) : ℝ) / (n : ℝ) by simp only [θ]; push_cast; ring,
      Real.cos_sub]
    have hsq : Real.sqrt (2 / (n : ℝ)) * Real.sqrt (2 / (n : ℝ)) = 2 / (n : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    trans (Real.sqrt (2 / (n : ℝ)) * Real.sqrt (2 / (n : ℝ))) *
        (Real.cos (2 * Real.pi * (j : ℝ) * ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ)) *
          Real.cos (2 * Real.pi * (j : ℝ) * ((s.1 + 1 : ℕ) : ℝ) / (n : ℝ)) +
         Real.sin (2 * Real.pi * (j : ℝ) * ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ)) *
          Real.sin (2 * Real.pi * (j : ℝ) * ((s.1 + 1 : ℕ) : ℝ) / (n : ℝ)))
    · ring
    · rw [hsq]
  rw [hreal]
  have hζj : ζ ^ j = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; simp only [θ]; push_cast; ring
  have hζnj : ζ ^ (n - j) = Complex.exp (-(θ : ℂ) * Complex.I) := by
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hζn : ζ ^ n = 1 := by
      rw [← Complex.exp_nat_mul, show (n : ℂ) *
        (2 * Real.pi * Complex.I * (((t.1 : ℂ) - (s.1 : ℂ)) / (n : ℂ))) =
        (((t.1 : ℤ) - (s.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I _
    have hmul : ζ ^ j * ζ ^ (n - j) = 1 := by rw [← pow_add, Nat.add_sub_of_le (by omega), hζn]
    have hinv : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (by rw [← hζj, hmul, hζj, hinv])
  rw [hζj, hζnj, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  push_cast; rw [← Complex.ofReal_cos θ]; ring

private theorem sum_range_two_mul_add_one {α : Type*} [AddCommMonoid α] (a : ℕ → α) (m : ℕ) :
    (∑ k ∈ Finset.range (2 * m + 1), a k) =
      a 0 + ∑ j ∈ Finset.range m, (a (2 * (j + 1) - 1) + a (2 * (j + 1))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    simp only [add_assoc]

/-- Column orthonormality of the real DFT matrix: `F_nᵀ F_n = I_n`. -/
theorem transpose_mul_realDFTMatrix (n : ℕ) : (realDFTMatrix n)ᵀ * realDFTMatrix n = 1 := by
  ext t s
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 t
  rw [Matrix.mul_apply, Matrix.one_apply]; simp only [Matrix.transpose_apply]
  suffices hC : ((∑ k : Fin n, realDFTMatrix n k t * realDFTMatrix n k s : ℝ) : ℂ) =
      ((if t = s then (1 : ℝ) else 0 : ℝ) : ℂ) from Complex.ofReal_injective hC
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((t.1 : ℂ) - (s.1 : ℂ)) / (n : ℂ)))
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← show (n : ℂ)⁻¹ * ∑ m ∈ Finset.range n, ζ ^ m = ((if t = s then (1 : ℝ) else 0 : ℝ) : ℂ) by
    rw [sum_pow_exp_two_pi_I_div_nat hn t s]; split_ifs <;> simp [inv_mul_cancel₀ hnC]]
  set a : ℕ → ℂ := fun k ↦ if hk : k < n then
    ((realDFTMatrix n ⟨k, hk⟩ t * realDFTMatrix n ⟨k, hk⟩ s : ℝ) : ℂ) else 0
  rw [show ((∑ k : Fin n, realDFTMatrix n k t * realDFTMatrix n k s : ℝ) : ℂ) =
      ∑ k ∈ Finset.range n, a k by
    rw [Complex.ofReal_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [a, k.2]]
  have ha0 : a 0 = (n : ℂ)⁻¹ * ζ ^ 0 := by
    simp only [a, hn, ↓reduceDIte, realDFTMatrix_apply, ↓reduceIte, pow_zero, mul_one]
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]; push_cast; rfl
  have hapair : ∀ j : ℕ, 2 * (j + 1) < n →
      a (2 * (j + 1) - 1) + a (2 * (j + 1)) = (n : ℂ)⁻¹ * (ζ ^ (j + 1) + ζ ^ (n - (j + 1))) :=
    fun j hj ↦ by
      simp only [a, show 2 * (j + 1) - 1 < n by omega, hj, ↓reduceDIte, ← Complex.ofReal_add]
      exact realDFT_pair_add_eq hn t s (j + 1) (by omega) hj
  rcases Nat.even_or_odd n with ⟨M, hM⟩ | ⟨M, hM⟩
  · have hM_pos : 0 < M := by omega
    have h2M : n = 2 * M := by omega
    have han : a (n - 1) = (n : ℂ)⁻¹ * ζ ^ M := by
      have hr : ∀ u : Fin n,
          realDFTMatrix n ⟨n - 1, by omega⟩ u = (Real.sqrt (n : ℝ))⁻¹ * (-1 : ℝ) ^ (u.1 + 1) :=
        fun u ↦ by
          simp only [realDFTMatrix_apply]
          rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨⟨M, hM⟩, trivial⟩ h)]
      simp only [a, show n - 1 < n by omega, ↓reduceDIte, hr t, hr s]
      have hsq : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
      have hpow : (-1 : ℝ) ^ (t.1 + 1) * (-1 : ℝ) ^ (s.1 + 1) = (-1 : ℝ) ^ (t.1 + s.1) := by
        rw [← pow_add, show t.1 + 1 + (s.1 + 1) = t.1 + s.1 + 2 by omega, pow_add]; norm_num
      rw [show (Real.sqrt (n : ℝ))⁻¹ * (-1 : ℝ) ^ (t.1 + 1) *
          ((Real.sqrt (n : ℝ))⁻¹ * (-1 : ℝ) ^ (s.1 + 1)) = (n : ℝ)⁻¹ * (-1 : ℝ) ^ (t.1 + s.1) by
        rw [← hsq, ← hpow]; ring]
      have hζM : ζ ^ M = (((-1 : ℝ) ^ (t.1 + s.1) : ℝ) : ℂ) := by
        have h2MC : (n : ℂ) = 2 * (M : ℂ) := by exact_mod_cast h2M
        have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
        rw [← Complex.exp_nat_mul, show (M : ℂ) *
          (2 * Real.pi * Complex.I * (((t.1 : ℂ) - (s.1 : ℂ)) / (n : ℂ))) =
          (((((t.1 : ℤ) - (s.1 : ℤ) : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I by
            rw [h2MC]; push_cast; field_simp,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.sin_int_mul_pi, Complex.ofReal_zero, zero_mul, add_zero, Real.cos_int_mul_pi]
        congr 1
        rw [← zpow_natCast, show ((t.1 + s.1 : ℕ) : ℤ) = (t.1 : ℤ) + (s.1 : ℤ) by push_cast; rfl,
          show ((t.1 : ℤ) - (s.1 : ℤ)) = ((t.1 : ℤ) + (s.1 : ℤ)) - 2 * (s.1 : ℤ) by ring,
          zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
          show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, div_one]
      rw [hζM]; push_cast; rfl
    have hsplit_a : (∑ k ∈ Finset.range n, a k) = (n : ℂ)⁻¹ *
        (ζ ^ 0 + ζ ^ M + ∑ j ∈ Finset.range (M - 1), (ζ ^ (j + 1) + ζ ^ (n - (j + 1)))) := by
      conv_lhs => rw [show n = (2 * (M - 1) + 1) + 1 by omega, Finset.sum_range_succ,
        sum_range_two_mul_add_one]
      rw [show 2 * (M - 1) + 1 = n - 1 by omega, ha0, han, show
        (∑ j ∈ Finset.range (M - 1), (a (2 * (j + 1) - 1) + a (2 * (j + 1)))) =
        (n : ℂ)⁻¹ * ∑ j ∈ Finset.range (M - 1), (ζ ^ (j + 1) + ζ ^ (n - (j + 1))) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦
            hapair j (by have := Finset.mem_range.mp hj; omega)]
      ring
    rw [hsplit_a]; congr 1
    have h2 : (∑ m ∈ Finset.range M, ζ ^ m) =
        ζ ^ 0 + ∑ j ∈ Finset.range (M - 1), ζ ^ (j + 1) := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ']
      simp only [pow_zero, pow_succ']; ring
    have h3 : (∑ m ∈ Finset.range M, ζ ^ (M + m)) =
        ζ ^ M + ∑ j ∈ Finset.range (M - 1), ζ ^ (n - (j + 1)) := by
      have hM_eq : M = (M - 1) + 1 := by omega
      calc (∑ m ∈ Finset.range M, ζ ^ (M + m))
          = ∑ m ∈ Finset.range ((M - 1) + 1), ζ ^ (M + m) := by rw [← hM_eq]
        _ = ζ ^ M + ∑ j ∈ Finset.range (M - 1), ζ ^ (M + (j + 1)) := by
            rw [Finset.sum_range_succ', add_zero, add_comm]
        _ = ζ ^ M + ∑ j ∈ Finset.range (M - 1), ζ ^ (n - (j + 1)) := by
            congr 1; rw [← Finset.sum_range_reflect (fun j ↦ ζ ^ (M + (j + 1))) (M - 1)]
            exact Finset.sum_congr rfl fun j hj ↦ by
              congr 1; have := Finset.mem_range.mp hj; omega
    rw [Finset.sum_add_distrib]
    conv_rhs => rw [h2M, two_mul, Finset.sum_range_add, h2, h3]
    ring
  · have hsplit_a : (∑ k ∈ Finset.range n, a k) =
        (n : ℂ)⁻¹ * (ζ ^ 0 + ∑ j ∈ Finset.range M, (ζ ^ (j + 1) + ζ ^ (n - (j + 1)))) := by
      rw [show (∑ k ∈ Finset.range n, a k) =
          a 0 + ∑ j ∈ Finset.range M, (a (2 * (j + 1) - 1) + a (2 * (j + 1))) by
            rw [hM]; exact sum_range_two_mul_add_one a M,
        ha0, show (∑ j ∈ Finset.range M, (a (2 * (j + 1) - 1) + a (2 * (j + 1)))) =
          (n : ℂ)⁻¹ * ∑ j ∈ Finset.range M, (ζ ^ (j + 1) + ζ ^ (n - (j + 1))) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦
              hapair j (by have := Finset.mem_range.mp hj; omega)]
      ring
    rw [hsplit_a]; congr 1
    have h1 : (∑ m ∈ Finset.range n, ζ ^ m) =
        ζ ^ 0 + ∑ m ∈ Finset.range (2 * M), ζ ^ (m + 1) := by
      rw [hM, Finset.sum_range_succ']; ring
    rw [h1, two_mul, Finset.sum_range_add, show (∑ j ∈ Finset.range M, ζ ^ (M + j + 1)) =
        ∑ j ∈ Finset.range M, ζ ^ (n - (j + 1)) by
      rw [← Finset.sum_range_reflect (fun j ↦ ζ ^ (M + j + 1)) M]
      exact Finset.sum_congr rfl fun j hj ↦ by congr 1; have := Finset.mem_range.mp hj; omega,
      Finset.sum_add_distrib]

/-- Row orthonormality of the real DFT matrix: `F_n F_nᵀ = I_n`. -/
theorem realDFTMatrix_mul_transpose (n : ℕ) : realDFTMatrix n * (realDFTMatrix n)ᵀ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin n))).mp (transpose_mul_realDFTMatrix n)

/-- Unimodularity of the real DFT matrix: `|det(F_n)| = 1`. -/
theorem det_realDFTMatrix_abs (n : ℕ) : |(realDFTMatrix n).det| = 1 := by
  have h := congrArg Matrix.det (transpose_mul_realDFTMatrix n)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rw [← Real.sqrt_sq_eq_abs,
    show (realDFTMatrix n).det ^ 2 = 1 by simpa [sq] using h, Real.sqrt_one]

/-- The real DFT preserves Euclidean norms: `‖F_n z‖ = ‖z‖`. -/
theorem norm_freqObs {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : ‖freqObs z‖ = ‖z‖ := by
  rw [freqObs_apply]
  have hsq : ‖(realDFTMatrix n).toEuclideanLin z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, transpose_mul_realDFTMatrix] using
      (realDFTMatrix n).inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) z
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Orthogonality of `F_n` preserves the design Gram matrix:
`\tilde X_nᵀ \tilde X_n = X_nᵀ X_n`. -/
theorem freqDesign_transpose_mul_self {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) :
    (freqDesign X)ᵀ * freqDesign X = Xᵀ * X := by
  rw [freqDesign_def, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (realDFTMatrix n)ᵀ, transpose_mul_realDFTMatrix, Matrix.one_mul]

/-- `whittleDiag n f` is Hermitian (real symmetric). -/
theorem isHermitian_whittleDiag (n : ℕ) (f : SpecFun) : (whittleDiag n f).IsHermitian := by
  rw [whittleDiag_def]; exact Matrix.isHermitian_diagonal _

/-- `whittleDiag n f` is positive definite whenever `f > 0` on `[0, π]`. -/
theorem whittleDiag_posDef (n : ℕ) {f : SpecFun} (hf : ∀ ω : SpecDom, 0 < f ω) :
    (whittleDiag n f).PosDef := by
  rw [whittleDiag_def, Matrix.posDef_diagonal_iff]
  exact fun k ↦ mul_pos (by positivity) (hf (whittleFreq n k))

/-- Explicit diagonal inverse formula for `whittleDiag n f` when `f > 0` on `[0, π]`. -/
theorem whittleDiag_inv (n : ℕ) {f : SpecFun} (hf : ∀ ω : SpecDom, 0 < f ω) :
    (whittleDiag n f)⁻¹ =
      Matrix.diagonal fun k : Fin n ↦ (2 * Real.pi * f (whittleFreq n k))⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [whittleDiag_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with k
  exact mul_inv_cancel₀ (mul_pos (by positivity) (hf (whittleFreq n k))).ne'

/-- Lower eigenvalue bound `2π m ≤ λ_min(D_n(f))` when `m ≤ f(ω)` on `[0, π]`. -/
theorem le_minEigenvalue_whittleDiag {n : ℕ} [NeZero n] {f : SpecFun} {m : ℝ}
    (hm : ∀ ω : SpecDom, m ≤ f ω) :
    2 * Real.pi * m ≤ (isHermitian_whittleDiag n f).minEigenvalue := by
  have hH := Matrix.isHermitian_diagonal fun k : Fin n ↦ 2 * Real.pi * f (whittleFreq n k)
  rw [(isHermitian_whittleDiag n f).minEigenvalue_congr (whittleDiag_def n f) hH,
    hH.minEigenvalue_eq_eigenvalues₀_last]
  exact Matrix.le_eigenvalues₀_last_diagonal fun k ↦
    mul_le_mul_of_nonneg_left (hm (whittleFreq n k)) (by positivity)

/-- Upper eigenvalue bound `λ_max(D_n(f)) ≤ 2π M` when `f(ω) ≤ M` on `[0, π]`. -/
theorem maxEigenvalue_whittleDiag_le {n : ℕ} [NeZero n] {f : SpecFun} {M : ℝ}
    (hM : ∀ ω : SpecDom, f ω ≤ M) :
    (isHermitian_whittleDiag n f).maxEigenvalue ≤ 2 * Real.pi * M := by
  have hH := Matrix.isHermitian_diagonal fun k : Fin n ↦ 2 * Real.pi * f (whittleFreq n k)
  have hcongr : (isHermitian_whittleDiag n f).maxEigenvalue = hH.maxEigenvalue := by
    have := (isHermitian_whittleDiag n f).neg.minEigenvalue_congr
      (congrArg Neg.neg (whittleDiag_def n f)) hH.neg
    rw [(isHermitian_whittleDiag n f).minEigenvalue_neg, hH.minEigenvalue_neg] at this; linarith
  rw [hcongr, hH.maxEigenvalue_def]
  exact Matrix.eigenvalues₀_zero_diagonal_le fun k ↦
    mul_le_mul_of_nonneg_left (hM (whittleFreq n k)) (by positivity)

/-- For `f ∈ specTruncSet τ₀ τ₁`, `2π τ₀ ≤ λ_min(D_n(f))`. -/
theorem le_minEigenvalue_whittleDiag_of_mem_specTruncSet {n : ℕ} [NeZero n] {τ₀ τ₁ : ℝ}
    {f : SpecFun} (hf : f ∈ specTruncSet τ₀ τ₁) :
    2 * Real.pi * τ₀ ≤ (isHermitian_whittleDiag n f).minEigenvalue :=
  le_minEigenvalue_whittleDiag (mem_specTruncSet_iff.mp hf).2.1

/-- For `f ∈ specTruncSet τ₀ τ₁`, `λ_max(D_n(f)) ≤ 2π τ₁`. -/
theorem maxEigenvalue_whittleDiag_le_of_mem_specTruncSet {n : ℕ} [NeZero n] {τ₀ τ₁ : ℝ}
    {f : SpecFun} (hf : f ∈ specTruncSet τ₀ τ₁) :
    (isHermitian_whittleDiag n f).maxEigenvalue ≤ 2 * Real.pi * τ₁ :=
  maxEigenvalue_whittleDiag_le fun ω ↦
    (le_abs_self (f ω)).trans <| (Real.norm_eq_abs (f ω) ▸ f.norm_coe_le_norm ω).trans <|
      (norm_le_specLipNorm f).trans (mem_specTruncSet_iff.mp hf).2.2

private theorem toEuclideanLin_mul_apply {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Pushforward of the time-domain Whittle law under `freqObs` equals the frequency-domain Whittle
law `whittleFreqLaw X θ f`. -/
theorem map_freqObs_whittleLinearLaw {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ : EuclideanSpace ℝ (Fin r)) (f : SpecFun) :
    (whittleLinearLaw X θ f).map freqObs = whittleFreqLaw X θ f := by
  rw [whittleLinearLaw_def, whittleFreqLaw_def]
  set F := realDFTMatrix n; set D := whittleDiag n f
  have hF_mean : freqObs (X.toEuclideanLin θ) = (freqDesign X).toEuclideanLin θ := by
    rw [freqObs_apply, freqDesign_def, toEuclideanLin_mul_apply]
  have hmeas : Measurable (freqObs (n := n)) := by
    rw [show (freqObs (n := n)) = Matrix.toEuclideanCLM (𝕜 := ℝ) F by
      ext z i; rw [freqObs_apply, Matrix.toEuclideanCLM_apply]]
    fun_prop
  have hconj : F * ((Fᵀ * D * F) * Fᵀ) = D := by
    calc F * ((Fᵀ * D * F) * Fᵀ) = (F * Fᵀ) * D * (F * Fᵀ) := by simp [Matrix.mul_assoc]
      _ = D := by rw [realDFTMatrix_mul_transpose, Matrix.one_mul, Matrix.mul_one]
  have hpsd_iff : (Fᵀ * D * F).PosSemidef ↔ D.PosSemidef :=
    ⟨fun h ↦ by
      have h1 := h.conjTranspose_mul_mul_same Fᵀ
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
        Matrix.mul_assoc, hconj] at h1
      exact h1,
     fun h ↦ by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
       h.conjTranspose_mul_mul_same F⟩
  by_cases hD : D.PosSemidef
  · have hFDF : (Fᵀ * D * F).PosSemidef := hpsd_iff.mpr hD
    have : IsProbabilityMeasure
        ((ProbabilityTheory.multivariateGaussian (X.toEuclideanLin θ) (Fᵀ * D * F)).map
          freqObs) :=
      (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [ProbabilityTheory.charFun_multivariateGaussian hD, charFun_apply,
      integral_map hmeas.aemeasurable (by fun_prop)]
    have hinner : ∀ z : EuclideanSpace ℝ (Fin n), ⟪freqObs z, t⟫ = ⟪z, Fᵀ.toEuclideanLin t⟫ :=
      fun z ↦ by rw [freqObs_apply, ← Matrix.conjTranspose_eq_transpose_of_trivial F,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    simp_rw [hinner, ← charFun_apply, ProbabilityTheory.charFun_multivariateGaussian hFDF]
    congr 1; congr 1
    · congr 1; rw [← hF_mean, real_inner_comm (X.toEuclideanLin θ) (Fᵀ.toEuclideanLin t),
        ← hinner (X.toEuclideanLin θ), real_inner_comm]
    · congr 1; congr 1
      have hFt : (Fᵀ.toEuclideanLin t).ofLp = Fᵀ.mulVec t.ofLp := by
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) Fᵀ t
      rw [hFt, Matrix.mulVec_mulVec, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, hconj]
  · rw [ProbabilityTheory.multivariateGaussian_of_not_posSemidef _ (mt hpsd_iff.mp hD),
      ProbabilityTheory.multivariateGaussian_of_not_posSemidef _ hD,
      Measure.map_dirac' hmeas, hF_mean]

/-- Lebesgue density presentation of the time-domain Whittle law when `f > 0` on `[0, π]`. -/
theorem whittleLinearLaw_eq_withDensity {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ : EuclideanSpace ℝ (Fin r)) {f : SpecFun} (hf : ∀ ω : SpecDom, 0 < f ω) :
    whittleLinearLaw X θ f =
      volume.withDensity (fun z ↦ ENNReal.ofReal (whittleLinearPDFReal X θ f z)) := by
  set F := realDFTMatrix n; set D := whittleDiag n f
  have hD_pd : D.PosDef := whittleDiag_posDef n hf
  have hFDF_pd : (Fᵀ * D * F).PosDef := by
    have hF_inj : Function.Injective F.mulVec := fun x y hxy ↦ by
      have h1 := congrArg Fᵀ.mulVec hxy
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, transpose_mul_realDFTMatrix,
        Matrix.one_mulVec, Matrix.one_mulVec] at h1
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hD_pd.conjTranspose_mul_mul_same hF_inj
  rw [whittleLinearLaw_def, TauCeti.Probability.multivariateGaussian_eq_withDensity hFDF_pd]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [TauCeti.Probability.multivariateGaussianPDF_def, whittleLinearPDFReal_apply,
    TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only; congr 1
  have hdet : (Fᵀ * D * F).det = D.det := by
    have hFsq : F.det * F.det = 1 := by
      have := congrArg (· ^ 2) (det_realDFTMatrix_abs n); rwa [sq_abs, one_pow, sq] at this
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm, hFsq, one_mul]
  have hinv : (Fᵀ * D * F)⁻¹ = Fᵀ * D⁻¹ * F := Matrix.inv_eq_right_inv <| by
    have hD_inv := Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hD_pd.det_pos.ne')
    calc (Fᵀ * D * F) * (Fᵀ * D⁻¹ * F)
        = Fᵀ * (D * ((F * Fᵀ) * D⁻¹)) * F := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [realDFTMatrix_mul_transpose, Matrix.one_mul, hD_inv, Matrix.mul_one,
          transpose_mul_realDFTMatrix]
  rw [hdet,
    show ⟪z - X.toEuclideanLin θ, (Fᵀ * D * F)⁻¹.toEuclideanLin (z - X.toEuclideanLin θ)⟫ =
      ⟪freqObs z - (freqDesign X).toEuclideanLin θ,
        D⁻¹.toEuclideanLin (freqObs z - (freqDesign X).toEuclideanLin θ)⟫ by
    rw [show freqObs z - (freqDesign X).toEuclideanLin θ =
        F.toEuclideanLin (z - X.toEuclideanLin θ)
      by rw [map_sub, freqObs_apply, freqDesign_def, toEuclideanLin_mul_apply], hinv]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (F.inner_toEuclideanLin_toEuclideanLin D⁻¹ (z - X.toEuclideanLin θ)).symm]

/-- Product-Gaussian presentation of the frequency-domain Whittle law when `f > 0` on `[0, π]`. -/
theorem whittleFreqLaw_eq_map_pi_gaussianReal {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ : EuclideanSpace ℝ (Fin r)) {f : SpecFun} (hf : ∀ ω : SpecDom, 0 < f ω) :
    whittleFreqLaw X θ f =
      (Measure.pi fun j : Fin n ↦
        gaussianReal (((freqDesign X).toEuclideanLin θ) j)
          (Real.toNNReal (2 * Real.pi * f (whittleFreq n j)))).map (WithLp.toLp 2) := by
  rw [whittleFreqLaw_def]
  have : IsProbabilityMeasure
      ((Measure.pi fun j : Fin n ↦
        gaussianReal (((freqDesign X).toEuclideanLin θ) j)
          (Real.toNNReal (2 * Real.pi * f (whittleFreq n j)))).map (WithLp.toLp 2)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [ProbabilityTheory.charFun_multivariateGaussian (whittleDiag_posDef n hf).posSemidef,
    MeasureTheory.charFun_pi]
  simp_rw [ProbabilityTheory.charFun_gaussianReal, ← Complex.exp_sum]; congr 1
  have hinner : (⟪t, (freqDesign X).toEuclideanLin θ⟫ : ℂ) * Complex.I =
      ∑ j : Fin n, (t j : ℂ) * (((freqDesign X).toEuclideanLin θ) j : ℂ) * Complex.I := by
    rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]; ring
  have hquad : ((t.ofLp ⬝ᵥ (whittleDiag n f) *ᵥ t.ofLp : ℝ) : ℂ) / 2 =
      ∑ j : Fin n, (((Real.toNNReal (2 * Real.pi * f (whittleFreq n j)) : ℝ≥0) : ℝ) : ℂ) *
        (t j : ℂ) ^ 2 / 2 := by
    rw [show t.ofLp ⬝ᵥ (whittleDiag n f) *ᵥ t.ofLp =
        ∑ j : Fin n, (2 * Real.pi * f (whittleFreq n j)) * (t j) ^ 2 by
      rw [whittleDiag_def, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mulVec_diagonal]; ring,
      Complex.ofReal_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.coe_toNNReal _ (mul_nonneg (by positivity) (hf _).le)]; push_cast; rfl
  rw [hinner, hquad, ← Finset.sum_sub_distrib]

end Papers.arxiv_2409_16207
