module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mikhail Moklyachuk, "Prediction
   problem for continuous time stochastic processes with periodically correlated increments
   observed with noise", arXiv:2401.08642v1, https://arxiv.org/abs/2401.08642. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2401_08642.Defs

import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Periodically Correlated Processes and Periodically Correlated Increments

Formalization of Sections 1 and 2 (Part A) of Maksym Luz and Mikhail Moklyachuk, *Prediction
problem for continuous time stochastic processes with periodically correlated increments observed
with noise*, `arXiv:2401.08642v1` (`main.tex`, L177–401).

## Main declarations

- **Gladyshev basis**: `gladyshevBasisFun`, `integral_gladyshevBasisFun_mul_star`,
  `integral_gladyshevBasisFun_mul`, `gladyshevHilbertBasis`, `gladyshevHilbertBasis_apply`,
  `gladyshevHilbertBasis_repr`.
- **PC processes & sequences**: `correlationFun`, `correlationFun_eq_integral`,
  `IsPeriodicallyCorrelated`, `periodSlice`, `sliceCorrelation`,
  `IsPeriodicallyCorrelated.sliceCorrelation_eq_sub`,
  `IsPeriodicallyCorrelated.sliceCorrelation_zero_re_nonneg`, `generatedCoord`,
  `IsPeriodicallyCorrelated.integral_generatedCoord_eq_zero`,
  `IsPeriodicallyCorrelated.inner_generatedCoord_shift`,
  `IsPeriodicallyCorrelated.tsum_norm_sq_generatedCoord_eq`, `HasOpSpectralDensity`,
  `HasOpSpectralDensity.tsum_trace_eq`.
- **Increments & spectral density**: `structuralFun`, `HasPeriodicallyCorrelatedIncrements`,
  `HasPeriodicallyCorrelatedIncrements.isPeriodicallyCorrelated_nthIncrement`,
  `generatedIncrementSeq`, `seqNthIncrement`, `incrementWeight`, `incrementWeight_natCast`,
  `incrementFactor`, `incrementFactor_natCast`, `norm_sq_incrementFactor_eq`,
  `incrementFactor_mul_star`, `HasOpIncrementSpectralDensity`,
  `HasOpIncrementSpectralDensity.tsum_weighted_trace_eq`,
  `hasOpIncrementSpectralDensity_add_of_uncorrelated`.
- **Witness on `Bool`**: `boolUniformMeasure`, `boolRademacherLp`, `boolPCProcess`,
  `isPeriodicallyCorrelated_boolPCProcess`, `hasPeriodicallyCorrelatedIncrements_boolPCProcess`,
  `correlationFun_boolPCProcess_zero`, `correlationFun_boolPCProcess_quarter`.

## Source correspondence & errata

- `main.tex`: Section 1 (`\label{section_PC_process}`, L177–256),
  Section 2 (`\label{section_PCI_c}`, L260–400, `\label{OznPeriodProc2_cont}`, `\label{P1}`),
  and Appendix eq. (25) (`\label{peretv}`, L2236–2239).
- Errata: Definition 2.1 L283 prints `v_2 T` for `\tau_2 T`, and Appendix L2239 lists
  `l = 2, 3, \dots` instead of `l = 1, 2, \dots` for conjugate pairs `(2l+1, 2l)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08642

open MeasureTheory Set Filter TopologicalSpace
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal Real

/-! ### 1. Gladyshev orthonormal basis on `[0, T)` -/

section GladyshevBasis

/-- Complex exponential basis function on `[0, T)` indexed by Gladyshev frequencies. -/
def gladyshevBasisFun (T : ℝ) (k : ℕ) (u : ℝ) : ℂ :=
  (Real.sqrt T : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (gladyshevFreq k : ℂ) * (u / T))

theorem gladyshevBasisFun_def (T : ℝ) (k : ℕ) (u : ℝ) :
    gladyshevBasisFun T k u = (Real.sqrt T : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * (gladyshevFreq k : ℂ) * (u / T)) := by rfl

/-- Continuity of each Gladyshev basis function `u ↦ gladyshevBasisFun T k u`. -/
@[fun_prop] theorem continuous_gladyshevBasisFun (T : ℝ) (k : ℕ) :
    Continuous (gladyshevBasisFun T k) := by unfold gladyshevBasisFun; fun_prop

/-- Identification of `gladyshevBasisFun` with the scaled circle character `fourier`. -/
theorem gladyshevBasisFun_eq_fourier {T : ℝ} (k : ℕ) (u : ℝ) :
    gladyshevBasisFun T k u =
      (Real.sqrt T : ℂ)⁻¹ * fourier (T := T) (gladyshevFreq k) (u : AddCircle T) := by
  rw [gladyshevBasisFun, fourier_coe_apply]; congr 2; ring

private lemma intervalIntegral_inv_T_fourier {T : ℝ} (hT : 0 < T) (n : ℤ) :
    have : Fact (0 < T) := ⟨hT⟩
    (T : ℂ)⁻¹ * ∫ u in (0 : ℝ)..T, fourier (T := T) n (u : AddCircle T) =
      if n = 0 then 1 else 0 := by
  have hTf : Fact (0 < T) := ⟨hT⟩
  have h3 := orthonormal_iff_ite.mp (orthonormal_fourier (T := T)) 0 n
  rw [ContinuousMap.inner_toLp (@AddCircle.haarAddCircle T hTf)] at h3
  simp_rw [fourier_zero, map_one, mul_one] at h3
  rw [show ∫ u in (0 : ℝ)..T, fourier (T := T) n (u : AddCircle T) =
      ∫ x : AddCircle T, fourier (T := T) n x from (by
    simpa only [zero_add] using AddCircle.intervalIntegral_preimage T 0 (fourier (T := T) n)),
    ← Complex.ofReal_inv, ← Complex.real_smul, ← AddCircle.integral_haarAddCircle, h3]
  simp [eq_comm]

private lemma inv_sqrt_mul_inv_sqrt {T : ℝ} (hT : 0 < T) :
    (Real.sqrt T : ℂ)⁻¹ * (Real.sqrt T : ℂ)⁻¹ = (T : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hT.le]

/-- Orthonormality of the Gladyshev basis functions in `L²([0, T], ℂ)` for `0 < T`. -/
theorem integral_gladyshevBasisFun_mul_star {T : ℝ} (hT : 0 < T) (j k : ℕ) :
    ∫ u in (0 : ℝ)..T, gladyshevBasisFun T j u * star (gladyshevBasisFun T k u) =
      if j = k then 1 else 0 := by
  have : Fact (0 < T) := ⟨hT⟩
  rw [show (fun u : ℝ ↦ gladyshevBasisFun T j u * star (gladyshevBasisFun T k u)) =
      fun u : ℝ ↦
        (T : ℂ)⁻¹ * fourier (T := T) (gladyshevFreq j - gladyshevFreq k) (u : AddCircle T)
    from funext fun u ↦ by
      rw [gladyshevBasisFun_eq_fourier, gladyshevBasisFun_eq_fourier, star_mul', star_inv₀,
        Complex.star_def, Complex.conj_ofReal, ← fourier_neg, mul_mul_mul_comm,
        inv_sqrt_mul_inv_sqrt hT, ← fourier_add, ← sub_eq_add_neg],
    intervalIntegral.integral_const_mul, intervalIntegral_inv_T_fourier hT]
  simp only [sub_eq_zero, gladyshevFreq_injective.eq_iff]

/-- Bilinear pairing of Gladyshev basis functions on `[0, T]` selects `gladyshevSwap j`. -/
theorem integral_gladyshevBasisFun_mul {T : ℝ} (hT : 0 < T) (j k : ℕ) :
    ∫ u in (0 : ℝ)..T, gladyshevBasisFun T j u * gladyshevBasisFun T k u =
      if k = gladyshevSwap j then 1 else 0 := by
  have : Fact (0 < T) := ⟨hT⟩
  rw [show (fun u : ℝ ↦ gladyshevBasisFun T j u * gladyshevBasisFun T k u) =
      fun u : ℝ ↦
        (T : ℂ)⁻¹ * fourier (T := T) (gladyshevFreq j + gladyshevFreq k) (u : AddCircle T)
    from funext fun u ↦ by
      rw [gladyshevBasisFun_eq_fourier, gladyshevBasisFun_eq_fourier, mul_mul_mul_comm,
        inv_sqrt_mul_inv_sqrt hT, ← fourier_add],
    intervalIntegral.integral_const_mul, intervalIntegral_inv_T_fourier hT]
  simp only [gladyshevFreq_add_eq_zero_iff]

/-- Gladyshev Hilbert basis on `L²(ℝ / Tℤ, ℂ)` reindexed from `fourierBasis`. -/
def gladyshevHilbertBasis (T : ℝ) [Fact (0 < T)] :
    HilbertBasis ℕ ℂ (Lp ℂ 2 (@AddCircle.haarAddCircle T _)) :=
  HilbertBasis.mk
    ((orthonormal_fourier (T := T)).comp gladyshevFreqEquiv gladyshevFreqEquiv.injective)
    (by
      rw [gladyshevFreqEquiv.surjective.range_comp (fourierLp (T := T) 2)]
      exact (span_fourierLp_closure_eq_top (T := T) (by simp)).ge)

@[simp] theorem gladyshevHilbertBasis_apply (T : ℝ) [Fact (0 < T)] (k : ℕ) :
    gladyshevHilbertBasis T k = fourierLp (T := T) 2 (gladyshevFreq k) := by
  simp [gladyshevHilbertBasis]

/-- The `k`-th coordinate in `gladyshevHilbertBasis T` equals `fourierCoeff f (gladyshevFreq k)`. -/
theorem gladyshevHilbertBasis_repr (T : ℝ) [Fact (0 < T)]
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle T _)) (k : ℕ) :
    (gladyshevHilbertBasis T).repr f k = fourierCoeff f (gladyshevFreq k) := by
  rw [HilbertBasis.repr_apply_apply, gladyshevHilbertBasis_apply, ← coe_fourierBasis,
    ← HilbertBasis.repr_apply_apply, fourierBasis_repr]

end GladyshevBasis

/-! ### 2. Periodically correlated processes & generated vector stationary sequences -/

section PeriodicallyCorrelated

private lemma inner_self_complex_re {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x : H) : (inner ℂ x x).re = ‖x‖ ^ 2 := by
  simpa only [RCLike.re_eq_complex_re] using (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

private lemma inner_intervalIntegral_right {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : ℝ} {f : ℝ → Lp ℂ 2 μ} (hf : IntervalIntegrable f volume a b) (x : Lp ℂ 2 μ) :
    inner ℂ x (∫ u in a..b, f u) = ∫ u in a..b, inner ℂ x (f u) := by
  simpa only [innerSL_apply_apply] using ((innerSL ℂ x).intervalIntegral_comp_comm hf).symm

private lemma intervalIntegral_complex_re {f : ℝ → ℂ} {a b : ℝ}
    (h : IntervalIntegrable f volume a b) : (∫ x in a..b, f x).re = ∫ x in a..b, (f x).re := by
  simpa only [Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm h).symm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Correlation function `K_η(t, s) = E[η(t) conj(η(s))] = inner ℂ (η s) (η t)`. -/
def correlationFun (η : ℝ → Lp ℂ 2 μ) (t s : ℝ) : ℂ := inner ℂ (η s) (η t)

theorem correlationFun_def (η : ℝ → Lp ℂ 2 μ) (t s : ℝ) :
    correlationFun η t s = inner ℂ (η s) (η t) := by rfl

/-- Integral formula `K_η(t, s) = ∫ ω, η(t)(ω) * conj(η(s)(ω)) ∂μ`. -/
theorem correlationFun_eq_integral (η : ℝ → Lp ℂ 2 μ) (t s : ℝ) :
    correlationFun η t s = ∫ ω, (η t : Ω → ℂ) ω * star ((η s : Ω → ℂ) ω) ∂μ := by
  rw [correlationFun, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (ae_of_all μ fun _ ↦ by simp)

/-- Joint continuity of `(t, s) ↦ K_η(t, s)` for a mean-square continuous process `η`. -/
theorem continuous_correlationFun {η : ℝ → Lp ℂ 2 μ} (hη : Continuous η) :
    Continuous (fun p : ℝ × ℝ ↦ correlationFun η p.1 p.2) :=
  (hη.comp continuous_snd).inner (hη.comp continuous_fst)

/-- A mean-square continuous centered process `η : ℝ → Lp ℂ 2 μ` is periodically correlated
with period `T > 0` if `K_η(t + T, s + T) = K_η(t, s)` for all `t, s ∈ ℝ`. -/
structure IsPeriodicallyCorrelated (T : ℝ) (η : ℝ → Lp ℂ 2 μ) : Prop where
  /-- Positivity of the period `T`. -/
  period_pos : 0 < T
  /-- Mean-square continuity of `η`. -/
  continuous : Continuous η
  /-- Zero-mean condition `E[η(t)] = 0` for all `t ∈ ℝ`. -/
  integral_eq_zero : ∀ t, ∫ ω, (η t : Ω → ℂ) ω ∂μ = 0
  /-- `T`-periodicity `K_η(t + T, s + T) = K_η(t, s)`. -/
  correlationFun_periodic : ∀ t s, correlationFun η (t + T) (s + T) = correlationFun η t s

theorem isPeriodicallyCorrelated_iff (T : ℝ) (η : ℝ → Lp ℂ 2 μ) :
    IsPeriodicallyCorrelated T η ↔ 0 < T ∧ Continuous η ∧
      (∀ t, ∫ ω, (η t : Ω → ℂ) ω ∂μ = 0) ∧
      (∀ t s, correlationFun η (t + T) (s + T) = correlationFun η t s) := by
  exact ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Period-slice `η_j(u) = η(u + jT)` of a continuous-time process `η` on `[0, T)`. -/
def periodSlice (T : ℝ) (η : ℝ → Lp ℂ 2 μ) (j : ℤ) (u : ℝ) : Lp ℂ 2 μ := η (u + j * T)

theorem periodSlice_def (T : ℝ) (η : ℝ → Lp ℂ 2 μ) (j : ℤ) (u : ℝ) :
    periodSlice T η j u = η (u + j * T) := by rfl

/-- Slice correlation `B_η(l, j) = ∫_0^T K_η(u + lT, u + jT) du`. -/
def sliceCorrelation (T : ℝ) (η : ℝ → Lp ℂ 2 μ) (l j : ℤ) : ℂ :=
  ∫ u in (0 : ℝ)..T, correlationFun η (u + l * T) (u + j * T)

theorem sliceCorrelation_def (T : ℝ) (η : ℝ → Lp ℂ 2 μ) (l j : ℤ) :
    sliceCorrelation T η l j =
      ∫ u in (0 : ℝ)..T, correlationFun η (u + l * T) (u + j * T) := by rfl

/-- `k`-th Gladyshev coordinate `η_{kj} = ∫_0^T conj(e_k(u)) • η(u + jT) du`. -/
def generatedCoord (T : ℝ) (η : ℝ → Lp ℂ 2 μ) (k : ℕ) (j : ℤ) : Lp ℂ 2 μ :=
  ∫ u in (0 : ℝ)..T, (star (gladyshevBasisFun T k u)) • η (u + j * T)

theorem generatedCoord_def (T : ℝ) (η : ℝ → Lp ℂ 2 μ) (k : ℕ) (j : ℤ) :
    generatedCoord T η k j =
      ∫ u in (0 : ℝ)..T, (star (gladyshevBasisFun T k u)) • η (u + j * T) := by rfl

private lemma intervalIntegrable_generatedCoordIntegrand (T : ℝ) {η : ℝ → Lp ℂ 2 μ}
    (hη : Continuous η) (k : ℕ) (j : ℤ) :
    IntervalIntegrable (fun u : ℝ ↦ star (gladyshevBasisFun T k u) • η (u + j * T)) volume 0 T :=
  ((continuous_star.comp (continuous_gladyshevBasisFun T k)).smul
    (hη.comp (continuous_id.add continuous_const))).intervalIntegrable 0 T

/-- Integer-period shift invariance `K_η(t + mT, s + mT) = K_η(t, s)` for `m ∈ ℤ`. -/
theorem IsPeriodicallyCorrelated.correlationFun_add_zsmul {T : ℝ} {η : ℝ → Lp ℂ 2 μ}
    (hη : IsPeriodicallyCorrelated T η) (t s : ℝ) (m : ℤ) :
    correlationFun η (t + m * T) (s + m * T) = correlationFun η t s := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [show t + ((m + 1 : ℤ) : ℝ) * T = (t + (m : ℤ) * T) + T by push_cast; ring,
      show s + ((m + 1 : ℤ) : ℝ) * T = (s + (m : ℤ) * T) + T by push_cast; ring,
      hη.correlationFun_periodic, ih]
  | pred m ih =>
    rw [← hη.correlationFun_periodic (t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * T)
        (s + ((-(m : ℤ) - 1 : ℤ) : ℝ) * T),
      show t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * T + T = t + (-(m : ℤ) : ℤ) * T by push_cast; ring,
      show s + ((-(m : ℤ) - 1 : ℤ) : ℝ) * T + T = s + (-(m : ℤ) : ℤ) * T by push_cast; ring, ih]

/-- Stationarity of the slice correlation: `B_η(l, j) = B_η(l - j, 0)`. -/
theorem IsPeriodicallyCorrelated.sliceCorrelation_eq_sub {T : ℝ} {η : ℝ → Lp ℂ 2 μ}
    (hη : IsPeriodicallyCorrelated T η) (l j : ℤ) :
    sliceCorrelation T η l j = sliceCorrelation T η (l - j) 0 := by
  simp only [sliceCorrelation, Int.cast_zero, zero_mul, add_zero]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [show u + (l : ℝ) * T = (u + ((l - j : ℤ) : ℝ) * T) + (j : ℝ) * T by push_cast; ring,
    hη.correlationFun_add_zsmul _ u j]

/-- Real part of the zero-lag slice correlation equals `∫_0^T ‖η(u)‖² du`. -/
theorem IsPeriodicallyCorrelated.sliceCorrelation_zero_eq_integral_norm_sq {T : ℝ}
    {η : ℝ → Lp ℂ 2 μ} (hη : IsPeriodicallyCorrelated T η) :
    (sliceCorrelation T η 0 0).re = ∫ u in (0 : ℝ)..T, ‖η u‖ ^ 2 := by
  simp only [sliceCorrelation, correlationFun, Int.cast_zero, zero_mul, add_zero]
  rw [intervalIntegral_complex_re ((hη.continuous.inner hη.continuous).intervalIntegrable 0 T)]
  exact intervalIntegral.integral_congr fun u _ ↦ inner_self_complex_re (η u)

/-- Nonnegativity of `Re B_η(0, 0)`. -/
theorem IsPeriodicallyCorrelated.sliceCorrelation_zero_re_nonneg {T : ℝ} {η : ℝ → Lp ℂ 2 μ}
    (hη : IsPeriodicallyCorrelated T η) : 0 ≤ (sliceCorrelation T η 0 0).re := by
  rw [hη.sliceCorrelation_zero_eq_integral_norm_sq]
  exact intervalIntegral.integral_nonneg hη.period_pos.le fun _ _ ↦ sq_nonneg _

/-- Every coordinate `η_{kj}` of the generated sequence has zero expectation. -/
theorem IsPeriodicallyCorrelated.integral_generatedCoord_eq_zero [IsFiniteMeasure μ]
    {T : ℝ} {η : ℝ → Lp ℂ 2 μ} (hη : IsPeriodicallyCorrelated T η) (k : ℕ) (j : ℤ) :
    ∫ ω, (generatedCoord T η k j : Ω → ℂ) ω ∂μ = 0 := by
  let oneLp : Lp ℂ 2 μ :=
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℂ)
  have hcomm : ∀ f : Lp ℂ 2 μ, ∫ ω, (f : Ω → ℂ) ω ∂μ = inner ℂ oneLp f := fun f ↦ by
    rw [← setIntegral_univ, MeasureTheory.L2.inner_indicatorConstLp_one]
  rw [hcomm, generatedCoord,
    inner_intervalIntegral_right (intervalIntegrable_generatedCoordIntegrand T hη.continuous k j)]
  simp_rw [inner_smul_right, ← hcomm, hη.integral_eq_zero, mul_zero, intervalIntegral.integral_zero]

/-- Double-integral representation of the cross-correlation `E[η_{kl} conj(η_{nj})]`. -/
theorem IsPeriodicallyCorrelated.inner_generatedCoord_eq_intervalIntegral {T : ℝ}
    {η : ℝ → Lp ℂ 2 μ} (hη : IsPeriodicallyCorrelated T η) (k n : ℕ) (l j : ℤ) :
    inner ℂ (generatedCoord T η n j) (generatedCoord T η k l) =
      ∫ u in (0 : ℝ)..T, ∫ v in (0 : ℝ)..T,
        star (gladyshevBasisFun T k u) * gladyshevBasisFun T n v *
          correlationFun η (u + l * T) (v + j * T) := by
  rw [show generatedCoord T η k l =
      ∫ u in (0 : ℝ)..T, star (gladyshevBasisFun T k u) • η (u + l * T) from rfl,
    inner_intervalIntegral_right (intervalIntegrable_generatedCoordIntegrand T hη.continuous k l)]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [inner_smul_right, generatedCoord, ← inner_conj_symm,
    inner_intervalIntegral_right (intervalIntegrable_generatedCoordIntegrand T hη.continuous n j),
    ← intervalIntegral.intervalIntegral_conj, ← intervalIntegral.integral_const_mul (μ := volume)]
  exact intervalIntegral.integral_congr fun v _ ↦ by
    rw [inner_smul_right, map_mul, inner_conj_symm, ← Complex.star_def, star_involutive,
      correlationFun]; ring

/-- Wide-sense stationarity `E[η_{k, l+m} conj(η_{n, j+m})] = E[η_{k, l} conj(η_{n, j})]`. -/
theorem IsPeriodicallyCorrelated.inner_generatedCoord_shift {T : ℝ} {η : ℝ → Lp ℂ 2 μ}
    (hη : IsPeriodicallyCorrelated T η) (k n : ℕ) (l j m : ℤ) :
    inner ℂ (generatedCoord T η n (j + m)) (generatedCoord T η k (l + m)) =
      inner ℂ (generatedCoord T η n j) (generatedCoord T η k l) := by
  rw [hη.inner_generatedCoord_eq_intervalIntegral, hη.inner_generatedCoord_eq_intervalIntegral]
  refine intervalIntegral.integral_congr fun u _ ↦ intervalIntegral.integral_congr fun v _ ↦ ?_
  rw [show u + ((l + m : ℤ) : ℝ) * T = (u + (l : ℝ) * T) + (m : ℝ) * T by push_cast; ring,
    show v + ((j + m : ℤ) : ℝ) * T = (v + (j : ℝ) * T) + (m : ℝ) * T by push_cast; ring,
    hη.correlationFun_add_zsmul]

private lemma summable_and_tsum_eq_of_tsum_ofReal_eq {α : Type*} {f : α → ℝ}
    (hf_nn : ∀ a, 0 ≤ f a) {C : ℝ} (hC_nn : 0 ≤ C)
    (h : ∑' a, ENNReal.ofReal (f a) = ENNReal.ofReal C) : Summable f ∧ ∑' a, f a = C := by
  let g : α → ℝ≥0 := fun a ↦ ⟨f a, hf_nn a⟩
  have hg : Summable g := ENNReal.tsum_coe_ne_top_iff_summable.mp (by
    rw [show (fun a ↦ (g a : ℝ≥0∞)) = fun a ↦ ENNReal.ofReal (f a) from
      funext fun a ↦ (ENNReal.ofReal_eq_coe_nnreal (hf_nn a)).symm, h]
    exact ENNReal.ofReal_ne_top)
  have hsum : Summable f := (NNReal.summable_coe.mpr hg).congr fun _ ↦ rfl
  refine ⟨hsum, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hf_nn hsum] at h
  have h1 := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_ofReal (tsum_nonneg hf_nn), ENNReal.toReal_ofReal hC_nn] at h1

private lemma hasSum_norm_sq_gladyshev_complex {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℂ}
    (hψ : Continuous ψ) :
    HasSum (fun k : ℕ ↦ ‖∫ u in (0 : ℝ)..T, star (gladyshevBasisFun T k u) * ψ u‖ ^ 2)
      (∫ u in (0 : ℝ)..T, ‖ψ u‖ ^ 2) := by
  have : Fact (0 < T) := ⟨hT⟩
  have hL2 : MemLp ψ 2 (volume.restrict (Ioc 0 T)) :=
    (memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable.restrict).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
        ((hψ.norm.pow 2).intervalIntegrable 0 T))
  have hterm : ∀ k : ℕ, ‖∫ u in (0 : ℝ)..T, star (gladyshevBasisFun T k u) * ψ u‖ ^ 2 =
      T * ‖fourierCoeffOn hT ψ (gladyshevFreq k)‖ ^ 2 := fun k ↦ by
    rw [show (fun u : ℝ ↦ star (gladyshevBasisFun T k u) * ψ u) = fun u : ℝ ↦
        (Real.sqrt T : ℂ)⁻¹ * (fourier (T := T) (-gladyshevFreq k) (u : AddCircle T) • ψ u)
      from funext fun u ↦ by rw [gladyshevBasisFun_eq_fourier, star_mul', star_inv₀,
        Complex.star_def, Complex.conj_ofReal, ← fourier_neg, smul_eq_mul, mul_assoc],
      intervalIntegral.integral_const_mul, fourierCoeffOn_eq_integral, sub_zero, one_div,
      Complex.real_smul, Complex.ofReal_inv, norm_mul, norm_mul, norm_inv, norm_inv,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg T),
      Real.norm_of_nonneg hT.le, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hT.le]
    field_simp [hT.ne']
  simp_rw [hterm]
  have hp := (hasSum_sq_fourierCoeffOn hT hL2).mul_left T
  rw [sub_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul] at hp
  simpa only [Function.comp_def, gladyshevFreqEquiv_apply] using
    (gladyshevFreqEquiv.hasSum_iff).mpr hp

private lemma tsum_norm_sq_gladyshev_Lp {T : ℝ} (hT : 0 < T) {φ : ℝ → Lp ℂ 2 μ}
    (hφ : Continuous φ) :
    Summable (fun k : ℕ ↦ ‖∫ u in (0 : ℝ)..T, star (gladyshevBasisFun T k u) • φ u‖ ^ 2) ∧
      ∑' k : ℕ, ‖∫ u in (0 : ℝ)..T, star (gladyshevBasisFun T k u) • φ u‖ ^ 2 =
        ∫ u in (0 : ℝ)..T, ‖φ u‖ ^ 2 := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  let c : ℕ → Lp ℂ 2 μ := fun k ↦ ∫ u in (0 : ℝ)..T, star (gladyshevBasisFun T k u) • φ u
  let W : Set w := ⋃ q : ℚ, {i : w | inner ℂ (b i) (φ q) ≠ 0}
  have hcount : Countable W := (Set.countable_iUnion fun q : ℚ ↦
    (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (b.repr (φ q))).summable (by norm_num) :
        Summable fun i : w ↦ ‖b.repr (φ q) i‖ ^ 2).countable_support.mono fun i hi ↦ by
      simpa [Function.mem_support, HilbertBasis.repr_apply_apply] using hi).to_subtype
  have hzero : ∀ i : w, i ∉ W → ∀ u : ℝ, inner ℂ (b i) (φ u) = 0 := fun i hi u ↦
    congrFun ((continuous_const.inner hφ).ext_on Rat.denseRange_cast continuous_const
      (by rintro _ ⟨q, rfl⟩; by_contra hne; exact hi (Set.mem_iUnion.mpr ⟨q, hne⟩))) u
  have hnorm : ∀ v : Lp ℂ 2 μ, (∀ i : w, i ∉ W → inner ℂ (b i) v = 0) →
      ENNReal.ofReal (‖v‖ ^ 2) = ∑' i : W, ENNReal.ofReal (‖inner ℂ (b i) v‖ ^ 2) := fun v hv ↦ by
    have hs : HasSum (fun i : w ↦ ‖inner ℂ (b i) v‖ ^ 2) (‖v‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr.norm_map v,
        HilbertBasis.repr_apply_apply] using lp.hasSum_norm (p := 2) (by norm_num) (b.repr v)
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs.summable]
    exact (tsum_subtype_eq_of_support_subset (s := W) fun i hi ↦ by
      by_contra hiW; simp [hv i hiW] at hi).symm
  have hc_in : ∀ (k : ℕ) (i : w), inner ℂ (b i) (c k) =
      ∫ u in (0 : ℝ)..T, star (gladyshevBasisFun T k u) * inner ℂ (b i) (φ u) := fun k i ↦ by
    have hint : IntervalIntegrable (fun u : ℝ ↦ star (gladyshevBasisFun T k u) • φ u) volume 0 T :=
      ((continuous_star.comp (continuous_gladyshevBasisFun T k)).smul hφ).intervalIntegrable 0 T
    rw [show c k = ∫ u in (0 : ℝ)..T, star (gladyshevBasisFun T k u) • φ u from rfl,
      inner_intervalIntegral_right hint]; simp_rw [inner_smul_right]
  have hci : ∀ i : W, Continuous (fun u : ℝ ↦ inner ℂ (b i) (φ u)) :=
    fun _ ↦ continuous_const.inner hφ
  have hcalc : ∑' k : ℕ, ENNReal.ofReal (‖c k‖ ^ 2) =
      ENNReal.ofReal (∫ u in (0 : ℝ)..T, ‖φ u‖ ^ 2) := calc
    _ = ∑' k : ℕ, ∑' i : W, ENNReal.ofReal (‖inner ℂ (b i) (c k)‖ ^ 2) :=
      tsum_congr fun k ↦ hnorm (c k) fun i hiW ↦ by
        rw [hc_in, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ))
          (fun u _ ↦ by simp [hzero i hiW u]), intervalIntegral.integral_zero]
    _ = ∑' i : W, ∑' k : ℕ, ENNReal.ofReal (‖inner ℂ (b i) (c k)‖ ^ 2) := tsum_comm
    _ = ∑' i : W, ENNReal.ofReal (∫ u in (0 : ℝ)..T, ‖inner ℂ (b i) (φ u)‖ ^ 2) :=
      tsum_congr fun i ↦ by
        have h1d := hasSum_norm_sq_gladyshev_complex hT (hci i); simp_rw [hc_in]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) h1d.summable, h1d.tsum_eq]
    _ = ∑' i : W, ∫⁻ u in Ioc 0 T, ENNReal.ofReal (‖inner ℂ (b i) (φ u)‖ ^ 2) :=
      tsum_congr fun i ↦ by
        have hi : IntegrableOn (fun u : ℝ ↦ ‖inner ℂ (b i) (φ u)‖ ^ 2) (Ioc 0 T) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
            (((hci i).norm.pow 2).intervalIntegrable 0 T)
        rw [intervalIntegral.integral_of_le hT.le,
          ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _)]
    _ = ∫⁻ u in Ioc 0 T, ∑' i : W, ENNReal.ofReal (‖inner ℂ (b i) (φ u)‖ ^ 2) :=
      (@lintegral_tsum _ _ _ _ hcount _ fun i ↦
        (ENNReal.continuous_ofReal.comp ((hci i).norm.pow 2)).measurable.aemeasurable).symm
    _ = ∫⁻ u in Ioc 0 T, ENNReal.ofReal (‖φ u‖ ^ 2) :=
      lintegral_congr fun u ↦ (hnorm (φ u) (fun i hi ↦ hzero i hi u)).symm
    _ = ENNReal.ofReal (∫ u in (0 : ℝ)..T, ‖φ u‖ ^ 2) := by
      have hφi : IntegrableOn (fun u : ℝ ↦ ‖φ u‖ ^ 2) (Ioc 0 T) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
          ((hφ.norm.pow 2).intervalIntegrable 0 T)
      rw [intervalIntegral.integral_of_le hT.le,
        ← ofReal_integral_eq_lintegral_ofReal hφi (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact summable_and_tsum_eq_of_tsum_ofReal_eq (fun _ ↦ sq_nonneg _)
    (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _) hcalc

/-- Square-summability of the generated sequence coordinates `k ↦ ‖η_{kj}‖²`. -/
theorem IsPeriodicallyCorrelated.summable_norm_sq_generatedCoord {T : ℝ} {η : ℝ → Lp ℂ 2 μ}
    (hη : IsPeriodicallyCorrelated T η) (j : ℤ) :
    Summable (fun k : ℕ ↦ ‖generatedCoord T η k j‖ ^ 2) :=
  (tsum_norm_sq_gladyshev_Lp hη.period_pos
    (hη.continuous.comp (continuous_id.add continuous_const))).1

/-- Parseval identity `∑' k, ‖η_{kj}‖² = ∫_0^T ‖η(u + jT)‖² du` for the generated sequence. -/
theorem IsPeriodicallyCorrelated.tsum_norm_sq_generatedCoord_eq {T : ℝ} {η : ℝ → Lp ℂ 2 μ}
    (hη : IsPeriodicallyCorrelated T η) (j : ℤ) :
    ∑' k : ℕ, ‖generatedCoord T η k j‖ ^ 2 = ∫ u in (0 : ℝ)..T, ‖η (u + j * T)‖ ^ 2 :=
  (tsum_norm_sq_gladyshev_Lp hη.period_pos
    (hη.continuous.comp (continuous_id.add continuous_const))).2

/-- Energy equality `∑' k, ‖η_{kj}‖² = Re B_η(0, 0)`. -/
theorem IsPeriodicallyCorrelated.tsum_norm_sq_generatedCoord_eq_sliceCorrelation {T : ℝ}
    {η : ℝ → Lp ℂ 2 μ} (hη : IsPeriodicallyCorrelated T η) (j : ℤ) :
    ∑' k : ℕ, ‖generatedCoord T η k j‖ ^ 2 = (sliceCorrelation T η 0 0).re := by
  rw [hη.tsum_norm_sq_generatedCoord_eq j, hη.sliceCorrelation_zero_eq_integral_norm_sq]
  exact intervalIntegral.integral_congr fun u _ ↦ by
    simpa only [correlationFun, inner_self_complex_re] using
      congrArg Complex.re (hη.correlationFun_add_zsmul u u j)

/-- Operator-valued spectral density `g : ℝ → HOp ℕ` of a stationary `ℓ²`-valued
stochastic sequence `X : ℕ → ℤ → Lp ℂ 2 μ`. -/
structure HasOpSpectralDensity (X : ℕ → ℤ → Lp ℂ 2 μ) (g : ℝ → HOp ℕ) : Prop where
  /-- Positivity of `g(λ)` for almost all `λ ∈ (-π, π]`. -/
  ae_isPositive : ∀ᵐ lam ∂(volume.restrict (Ioc (-Real.pi) Real.pi)), (g lam).IsPositive
  /-- Interval integrability of each matrix entry `opEntry (g λ) k n` on `[-π, π]`. -/
  intervalIntegrable_entry :
    ∀ n k : ℕ, IntervalIntegrable (fun lam ↦ opEntry (g lam) k n) volume (-Real.pi) Real.pi
  /-- Almost-everywhere trace finiteness of `g(λ)` on `(-π, π]`. -/
  trace_ae_summable : ∀ᵐ lam ∂(volume.restrict (Ioc (-Real.pi) Real.pi)), HasFiniteTrace (g lam)
  /-- Interval integrability of the trace `opTrace (g λ)` on `[-π, π]`. -/
  trace_intervalIntegrable :
    IntervalIntegrable (fun lam ↦ opTrace (g lam)) volume (-Real.pi) Real.pi
  /-- Spectral representation of the correlation matrix entries. -/
  spectral_repr : ∀ (n k : ℕ) (j : ℤ), inner ℂ (X n 0) (X k j) = (2 * Real.pi : ℂ)⁻¹ *
    ∫ lam in (-Real.pi)..Real.pi, Complex.exp (Complex.I * j * lam) * opEntry (g lam) k n

private lemma norm_sq_eq_inv_two_pi_integral {X : ℕ → ℤ → Lp ℂ 2 μ} {g : ℝ → HOp ℕ}
    (hX : HasOpSpectralDensity X g) (k : ℕ) :
    ‖X k 0‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (opEntry (g lam) k k).re := by
  have h0 := congrArg Complex.re (hX.spectral_repr k k 0)
  rw [inner_self_complex_re] at h0
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] at h0
  rw [show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, intervalIntegral_complex_re (hX.intervalIntegrable_entry k k)] at h0
  exact h0

private lemma HasOpSpectralDensity.diag_trace_summary {X : ℕ → ℤ → Lp ℂ 2 μ} {g : ℝ → HOp ℕ}
    (hX : HasOpSpectralDensity X g) :
    Summable (fun k ↦ ∫ lam in (-Real.pi)..Real.pi, (opEntry (g lam) k k).re) ∧
      ∑' k, ∫ lam in (-Real.pi)..Real.pi, (opEntry (g lam) k k).re =
        ∫ lam in (-Real.pi)..Real.pi, opTrace (g lam) := by
  let d : ℕ → ℝ → ℝ := fun k lam ↦ (opEntry (g lam) k k).re
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hd_nn : ∀ k, ∀ᵐ lam ∂(volume.restrict (Ioc (-Real.pi) Real.pi)), 0 ≤ d k lam := fun k ↦
    hX.ae_isPositive.mono fun _ h ↦ by
      dsimp only [d]; rw [opEntry_def]; exact h.re_inner_nonneg_right (stdBasis k)
  have hall := ae_all_iff.mpr hd_nn
  have htr_nn : ∀ᵐ lam ∂(volume.restrict (Ioc (-Real.pi) Real.pi)), 0 ≤ opTrace (g lam) :=
    hall.mono fun _ h ↦ by rw [opTrace_def]; exact tsum_nonneg h
  have hIoc : ∀ k, IntegrableOn (d k) (Ioc (-Real.pi) Real.pi) volume := fun k ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp
      ⟨Complex.reCLM.integrable_comp (hX.intervalIntegrable_entry k k).1,
       Complex.reCLM.integrable_comp (hX.intervalIntegrable_entry k k).2⟩
  have htrIoc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hX.trace_intervalIntegrable
  have heq : ∑' k, ENNReal.ofReal (∫ lam in (-Real.pi)..Real.pi, d k lam) =
      ENNReal.ofReal (∫ lam in (-Real.pi)..Real.pi, opTrace (g lam)) := by
    simp_rw [intervalIntegral.integral_of_le hle]
    rw [ofReal_integral_eq_lintegral_ofReal htrIoc htr_nn, lintegral_congr_ae (by
        filter_upwards [hall, hX.trace_ae_summable] with lam h1 h2
        exact (opTrace_def (g lam) ▸
          ENNReal.ofReal_tsum_of_nonneg h1 ((hasFiniteTrace_iff (g lam)).mp h2))),
      lintegral_tsum fun k ↦ (hIoc k).aemeasurable.ennreal_ofReal]
    exact tsum_congr fun k ↦ ofReal_integral_eq_lintegral_ofReal (hIoc k) (hd_nn k)
  have hd_int_nn : ∀ k, 0 ≤ ∫ lam in (-Real.pi)..Real.pi, d k lam := fun k ↦ by
    rw [intervalIntegral.integral_of_le hle]
    exact setIntegral_nonneg_ae measurableSet_Ioc
      ((ae_restrict_iff' measurableSet_Ioc).mp (hd_nn k))
  have htr_int_nn : 0 ≤ ∫ lam in (-Real.pi)..Real.pi, opTrace (g lam) := by
    rw [intervalIntegral.integral_of_le hle]
    exact setIntegral_nonneg_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp htr_nn)
  exact summable_and_tsum_eq_of_tsum_ofReal_eq hd_int_nn htr_int_nn heq

/-- Summability of coordinate second moments `∑' k, ‖X k 0‖²` from trace integrability of `g`. -/
theorem HasOpSpectralDensity.summable_norm_sq {X : ℕ → ℤ → Lp ℂ 2 μ} {g : ℝ → HOp ℕ}
    (hX : HasOpSpectralDensity X g) : Summable (fun k : ℕ ↦ ‖X k 0‖ ^ 2) := by
  simpa [norm_sq_eq_inv_two_pi_integral hX] using hX.diag_trace_summary.1.mul_left (2 * Real.pi)⁻¹

/-- Kernel-norm / trace-integrability identity:
`∑' k, (2π)⁻¹ ∫_{-π}^π Re (opEntry (g λ) k k) dλ = ∑' k, ‖X k 0‖²`. -/
theorem HasOpSpectralDensity.tsum_trace_eq {X : ℕ → ℤ → Lp ℂ 2 μ} {g : ℝ → HOp ℕ}
    (hX : HasOpSpectralDensity X g) :
    ∑' k : ℕ, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (opEntry (g lam) k k).re =
      ∑' k : ℕ, ‖X k 0‖ ^ 2 :=
  tsum_congr fun k ↦ (norm_sq_eq_inv_two_pi_integral hX k).symm

/-- Integral of the pointwise spectral trace equals `∑' k, ‖X k 0‖²`. -/
theorem HasOpSpectralDensity.integral_trace_eq_tsum_norm_sq {X : ℕ → ℤ → Lp ℂ 2 μ} {g : ℝ → HOp ℕ}
    (hX : HasOpSpectralDensity X g) :
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, opTrace (g lam) =
      ∑' k : ℕ, ‖X k 0‖ ^ 2 := by
  rw [← hX.diag_trace_summary.2, ← tsum_mul_left, hX.tsum_trace_eq]

end PeriodicallyCorrelated

/-! ### 3. Stochastic `d`-th increments & periodically correlated increments -/

section PeriodicallyCorrelatedIncrements

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Structural function `D^{(d)}(t, s; τ₁, τ₂) = E[ξ^{(d)}(t, τ₁) conj(ξ^{(d)}(s, τ₂))]`. -/
def structuralFun (d : ℕ) (ξ : ℝ → Lp ℂ 2 μ) (t s τ₁ τ₂ : ℝ) : ℂ :=
  inner ℂ (nthIncrement d ξ s τ₂) (nthIncrement d ξ t τ₁)

theorem structuralFun_def (d : ℕ) (ξ : ℝ → Lp ℂ 2 μ) (t s τ₁ τ₂ : ℝ) :
    structuralFun d ξ t s τ₁ τ₂ =
      inner ℂ (nthIncrement d ξ s τ₂) (nthIncrement d ξ t τ₁) := by rfl

/-- A mean-square continuous stochastic process `ξ : ℝ → Lp ℂ 2 μ` has periodically correlated
`d`-th increments with period `T > 0` and integer steps `τ ∈ ℤ` if the increment mean and
structural function are `T`-periodic in `(t, s)` for all `τ₁, τ₂ ∈ ℤ`. -/
structure HasPeriodicallyCorrelatedIncrements (d : ℕ) (T : ℝ) (ξ : ℝ → Lp ℂ 2 μ) : Prop where
  /-- Positivity of the period `T`. -/
  period_pos : 0 < T
  /-- Mean-square continuity of `ξ`. -/
  continuous : Continuous ξ
  /-- `T`-periodicity of the `d`-th increment mean `E[ξ^{(d)}(t, τT)]`. -/
  mean_periodic : ∀ (t : ℝ) (τ : ℤ),
    ∫ ω, ((nthIncrement d ξ (t + T) (τ * T) : Lp ℂ 2 μ) : Ω → ℂ) ω ∂μ =
      ∫ ω, ((nthIncrement d ξ t (τ * T) : Lp ℂ 2 μ) : Ω → ℂ) ω ∂μ
  /-- `T`-periodicity of the structural function `D^{(d)}(t, s; τ₁T, τ₂T)`. -/
  structuralFun_periodic : ∀ (t s : ℝ) (τ₁ τ₂ : ℤ),
    structuralFun d ξ (t + T) (s + T) (τ₁ * T) (τ₂ * T) =
      structuralFun d ξ t s (τ₁ * T) (τ₂ * T)

/-- When the `d`-th increment with integer step `τ` has zero mean, `t ↦ ξ^{(d)}(t, τT)` is
periodically correlated with period `T`. -/
theorem HasPeriodicallyCorrelatedIncrements.isPeriodicallyCorrelated_nthIncrement
    {d : ℕ} {T : ℝ} {ξ : ℝ → Lp ℂ 2 μ} (hξ : HasPeriodicallyCorrelatedIncrements d T ξ)
    {τ : ℤ} (hmean : ∀ t, ∫ ω, ((nthIncrement d ξ t (τ * T) : Lp ℂ 2 μ) : Ω → ℂ) ω ∂μ = 0) :
    IsPeriodicallyCorrelated T (fun t ↦ nthIncrement d ξ t (τ * T)) where
  period_pos := hξ.period_pos
  continuous := continuous_nthIncrement_left hξ.continuous d (τ * T)
  integral_eq_zero := hmean
  correlationFun_periodic t s := hξ.structuralFun_periodic t s τ τ

/-- Every periodically correlated process with period `T` has periodically correlated `d`-th
increments of period `T` for every order `d : ℕ`. -/
theorem IsPeriodicallyCorrelated.hasPeriodicallyCorrelatedIncrements [IsFiniteMeasure μ]
    (d : ℕ) {T : ℝ} {η : ℝ → Lp ℂ 2 μ} (hη : IsPeriodicallyCorrelated T η) :
    HasPeriodicallyCorrelatedIncrements d T η where
  period_pos := hη.period_pos
  continuous := hη.continuous
  mean_periodic t τ := by
    let oneLp : Lp ℂ 2 μ :=
      indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℂ)
    have hcomm : ∀ f : Lp ℂ 2 μ, ∫ ω, (f : Ω → ℂ) ω ∂μ = inner ℂ oneLp f := fun f ↦ by
      rw [← setIntegral_univ, MeasureTheory.L2.inner_indicatorConstLp_one]
    have hzero : ∀ s : ℝ, ∫ ω, ((nthIncrement d η s (τ * T) : Lp ℂ 2 μ) : Ω → ℂ) ω ∂μ = 0 :=
      fun s ↦ by
        rw [hcomm, nthIncrement_def, inner_sum]
        exact Finset.sum_eq_zero fun _ _ ↦ by
          rw [inner_smul_right, ← hcomm, hη.integral_eq_zero, mul_zero]
    rw [hzero (t + T), hzero t]
  structuralFun_periodic t s τ₁ τ₂ := by
    simp only [structuralFun, nthIncrement_def, inner_sum, sum_inner, inner_smul_left,
      inner_smul_right]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
    congr 2
    rw [show t + T - (l₁ : ℝ) * (τ₁ * T) = (t - (l₁ : ℝ) * (τ₁ * T)) + T by ring,
      show s + T - (l₂ : ℝ) * (τ₂ * T) = (s - (l₂ : ℝ) * (τ₂ * T)) + T by ring]
    exact hη.correlationFun_periodic _ _

/-- Coordinate `ξ^{(d)}_{kj}(τ) = ∫_0^T conj(e_k(u)) • ξ^{(d)}(u + jT, τT) du`. -/
def generatedIncrementSeq (d : ℕ) (T : ℝ) (ξ : ℝ → Lp ℂ 2 μ) (τ : ℤ) (k : ℕ) (j : ℤ) : Lp ℂ 2 μ :=
  generatedCoord T (fun t ↦ nthIncrement d ξ t (τ * T)) k j

theorem generatedIncrementSeq_def (d : ℕ) (T : ℝ) (ξ : ℝ → Lp ℂ 2 μ) (τ : ℤ) (k : ℕ) (j : ℤ) :
    generatedIncrementSeq d T ξ τ k j =
      generatedCoord T (fun t ↦ nthIncrement d ξ t (τ * T)) k j := by rfl

/-- Discrete `d`-th difference `(1 - B_τ)^d Y_k(j)` on an `ℓ²`-indexed sequence `Y`. -/
def seqNthIncrement {E : Type*} [AddCommGroup E] [Module ℂ E]
    (d : ℕ) (Y : ℕ → ℤ → E) (τ : ℤ) (k : ℕ) (j : ℤ) : E :=
  ∑ l ∈ Finset.range (d + 1), ((-1 : ℂ) ^ l * (Nat.choose d l : ℂ)) • Y k (j - l * τ)

theorem seqNthIncrement_def {E : Type*} [AddCommGroup E] [Module ℂ E]
    (d : ℕ) (Y : ℕ → ℤ → E) (τ : ℤ) (k : ℕ) (j : ℤ) :
    seqNthIncrement d Y τ k j =
      ∑ l ∈ Finset.range (d + 1), ((-1 : ℂ) ^ l * (Nat.choose d l : ℂ)) • Y k (j - l * τ) := by rfl

/-- Commutation between `generatedCoord` and taking `d`-th increments with integer step `τ`. -/
theorem generatedIncrementSeq_eq_seqNthIncrement {d : ℕ} {T : ℝ} {η : ℝ → Lp ℂ 2 μ}
    (hη : Continuous η) (τ : ℤ) (k : ℕ) (j : ℤ) :
    generatedIncrementSeq d T η τ k j =
      seqNthIncrement d (fun k' j' ↦ generatedCoord T η k' j') τ k j := by
  simp only [generatedIncrementSeq, generatedCoord, seqNthIncrement, nthIncrement_def]
  have hint : ∀ l ∈ Finset.range (d + 1), IntervalIntegrable
      (fun u : ℝ ↦ star (gladyshevBasisFun T k u) •
        (((-1 : ℂ) ^ l * (Nat.choose d l : ℂ)) • η (u + j * T - l * (τ * T)))) volume 0 T :=
    fun l _ ↦ (show Continuous (fun u : ℝ ↦ star (gladyshevBasisFun T k u) •
        (((-1 : ℂ) ^ l * (Nat.choose d l : ℂ)) • η (u + j * T - l * (τ * T)))) by
      fun_prop).intervalIntegrable 0 T
  rw [show (fun u : ℝ ↦ star (gladyshevBasisFun T k u) • ∑ l ∈ Finset.range (d + 1),
      ((-1 : ℂ) ^ l * (Nat.choose d l : ℂ)) • η (u + j * T - l * (τ * T))) =
      fun u : ℝ ↦ ∑ l ∈ Finset.range (d + 1), star (gladyshevBasisFun T k u) •
        (((-1 : ℂ) ^ l * (Nat.choose d l : ℂ)) • η (u + j * T - l * (τ * T))) from
      funext fun _ ↦ Finset.smul_sum, intervalIntegral.integral_finsetSum hint]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have harg : ∀ u : ℝ, u + (j : ℝ) * T - (l : ℝ) * ((τ : ℝ) * T) =
      u + ((j - l * τ : ℤ) : ℝ) * T := fun u ↦ by push_cast; ring
  simp_rw [harg, smul_comm (star (gladyshevBasisFun T k _)), intervalIntegral.integral_smul]

/-- Additivity of `generatedIncrementSeq` for continuous processes. -/
theorem generatedIncrementSeq_add {d : ℕ} {T : ℝ} {ξ η : ℝ → Lp ℂ 2 μ}
    (hξ : Continuous ξ) (hη : Continuous η) (τ : ℤ) (k : ℕ) (j : ℤ) :
    generatedIncrementSeq d T (ξ + η) τ k j =
      generatedIncrementSeq d T ξ τ k j + generatedIncrementSeq d T η τ k j := by
  simp only [generatedIncrementSeq, generatedCoord]
  rw [← intervalIntegral.integral_add
    (intervalIntegrable_generatedCoordIntegrand T
      (continuous_nthIncrement_left hξ d (τ * T)) k j)
    (intervalIntegrable_generatedCoordIntegrand T
      (continuous_nthIncrement_left hη d (τ * T)) k j)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [nthIncrement_add, smul_add]

/-- Real spectral weight `‖1 - e^{i λ τ}‖^(2d) / λ^(2d)` for `d`-th increments (`τ : ℤ`). -/
def incrementWeight (d : ℕ) (τ : ℤ) (lam : ℝ) : ℝ :=
  ‖(1 : ℂ) - Complex.exp (Complex.I * lam * τ)‖ ^ (2 * d) / lam ^ (2 * d)

theorem incrementWeight_def (d : ℕ) (τ : ℤ) (lam : ℝ) :
    incrementWeight d τ lam =
      ‖(1 : ℂ) - Complex.exp (Complex.I * lam * τ)‖ ^ (2 * d) / lam ^ (2 * d) := by rfl

@[simp] theorem incrementWeight_natCast (d τ : ℕ) (lam : ℝ) :
    incrementWeight d (τ : ℤ) lam = incWeight d τ lam := by
  rw [incrementWeight, incWeight_def, Int.cast_natCast]

/-- Complex spectral factor `(1 - e^{-i λ τ})^d / (i λ)^d` for `d`-th increments (`τ : ℤ`). -/
def incrementFactor (d : ℕ) (τ : ℤ) (lam : ℝ) : ℂ :=
  (1 - Complex.exp (-Complex.I * lam * τ)) ^ d / (Complex.I * lam) ^ d

theorem incrementFactor_def (d : ℕ) (τ : ℤ) (lam : ℝ) :
    incrementFactor d τ lam =
      (1 - Complex.exp (-Complex.I * lam * τ)) ^ d / (Complex.I * lam) ^ d := by rfl

@[simp] theorem incrementFactor_natCast (d τ : ℕ) (lam : ℝ) :
    incrementFactor d (τ : ℤ) lam = incFactor d τ lam := by
  rw [incrementFactor, incFactor_def, Int.cast_natCast]

/-- Squared modulus of `incrementFactor` equals `incrementWeight`. -/
theorem norm_sq_incrementFactor_eq (d : ℕ) (τ : ℤ) (lam : ℝ) :
    ‖incrementFactor d τ lam‖ ^ 2 = incrementWeight d τ lam := by
  have habs : |lam| ^ (2 * d) = lam ^ (2 * d) := by rw [pow_mul, sq_abs, ← pow_mul]
  have hstar : star ((1 : ℂ) - Complex.exp (Complex.I * lam * τ)) =
      1 - Complex.exp (-Complex.I * lam * τ) := by
    rw [star_sub, star_one, Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_ofReal]
  rw [incrementFactor, incrementWeight, norm_div, norm_pow, norm_pow, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, div_pow, ← pow_mul, ← pow_mul, mul_comm d 2,
    Real.norm_eq_abs, habs, ← hstar, norm_star]

/-- Product of `incrementFactor` and its conjugate at steps `τ₁, τ₂`. -/
theorem incrementFactor_mul_star (d : ℕ) (τ₁ τ₂ : ℤ) (lam : ℝ) :
    incrementFactor d τ₁ lam * star (incrementFactor d τ₂ lam) =
      (1 - Complex.exp (-Complex.I * lam * τ₁)) ^ d *
        (1 - Complex.exp (Complex.I * lam * τ₂)) ^ d / (lam : ℂ) ^ (2 * d) := by
  have hnum : star ((1 : ℂ) - Complex.exp (-Complex.I * lam * τ₂)) =
      1 - Complex.exp (Complex.I * lam * τ₂) := by
    rw [star_sub, star_one, Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_ofReal]
  have hden : (Complex.I * (lam : ℂ)) * star (Complex.I * (lam : ℂ)) = (lam : ℂ) ^ 2 := by
    rw [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    calc Complex.I * (lam : ℂ) * (-Complex.I * (lam : ℂ))
      _ = -(Complex.I * Complex.I) * (lam : ℂ) ^ 2 := by ring
      _ = (lam : ℂ) ^ 2 := by simp
  rw [incrementFactor, incrementFactor, star_div₀, div_mul_div_comm, star_pow, hnum,
    star_pow, ← mul_pow (Complex.I * (lam : ℂ)), hden, ← pow_mul]

/-- Diagonal specialization `incrementFactor d τ λ * conj(incrementFactor d τ λ) = weight`. -/
theorem incrementFactor_mul_star_self (d : ℕ) (τ : ℤ) (lam : ℝ) :
    incrementFactor d τ lam * star (incrementFactor d τ lam) = (incrementWeight d τ lam : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_sq_incrementFactor_eq]

/-- Operator-valued spectral density `f : ℝ → HOp ℕ` of a generated `d`-th increment
sequence `X : ℤ → ℕ → ℤ → Lp ℂ 2 μ`. -/
structure HasOpIncrementSpectralDensity (d : ℕ) (X : ℤ → ℕ → ℤ → Lp ℂ 2 μ)
    (f : ℝ → HOp ℕ) : Prop where
  /-- Positivity of `f(λ)` for almost all `λ ∈ (-π, π]`. -/
  ae_isPositive : ∀ᵐ lam ∂(volume.restrict (Ioc (-Real.pi) Real.pi)), (f lam).IsPositive
  /-- Weighted interval integrability of each matrix entry on `[-π, π]`. -/
  intervalIntegrable_weighted : ∀ (τ₁ τ₂ : ℤ) (n k : ℕ), IntervalIntegrable
    (fun lam ↦ incrementFactor d τ₁ lam * star (incrementFactor d τ₂ lam) * opEntry (f lam) k n)
    volume (-Real.pi) Real.pi
  /-- Almost-everywhere summability of the weighted trace on `(-π, π]`. -/
  weighted_trace_ae_summable : ∀ τ : ℤ,
    ∀ᵐ lam ∂(volume.restrict (Ioc (-Real.pi) Real.pi)),
      Summable (fun k ↦ incrementWeight d τ lam * (opEntry (f lam) k k).re)
  /-- Interval integrability of the weighted trace on `[-π, π]`. -/
  weighted_trace_intervalIntegrable : ∀ τ : ℤ, IntervalIntegrable
    (fun lam ↦ ∑' k, incrementWeight d τ lam * (opEntry (f lam) k k).re)
    volume (-Real.pi) Real.pi
  /-- Structural spectral representation of `⟨X(τ₁, k, j), X(τ₂, n, 0)⟩`. -/
  structural_repr : ∀ (τ₁ τ₂ : ℤ) (n k : ℕ) (j : ℤ), inner ℂ (X τ₂ n 0) (X τ₁ k j) =
    (2 * Real.pi : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, Complex.exp (Complex.I * j * lam) *
      (incrementFactor d τ₁ lam * star (incrementFactor d τ₂ lam)) * opEntry (f lam) k n

/-- Weighted kernel-norm trace identity for a generated increment sequence with density `f`. -/
theorem HasOpIncrementSpectralDensity.tsum_weighted_trace_eq {d : ℕ}
    {X : ℤ → ℕ → ℤ → Lp ℂ 2 μ} {f : ℝ → HOp ℕ}
    (hX : HasOpIncrementSpectralDensity d X f) (τ : ℤ) :
    ∑' k : ℕ, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      incrementWeight d τ lam * (opEntry (f lam) k k).re =
      ∑' k : ℕ, ‖X τ k 0‖ ^ 2 := by
  refine tsum_congr fun k ↦ Eq.symm ?_
  have h0 := congrArg Complex.re (hX.structural_repr τ τ k k 0)
  rw [inner_self_complex_re] at h0
  have hint' : IntervalIntegrable
      (fun lam ↦ (incrementWeight d τ lam : ℂ) * opEntry (f lam) k k) volume (-Real.pi) Real.pi :=
    (hX.intervalIntegrable_weighted τ τ k k).congr fun lam _ ↦ by
      rw [← incrementFactor_mul_star_self d τ lam]
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    incrementFactor_mul_star_self] at h0
  rw [show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, intervalIntegral_complex_re hint'] at h0
  simpa [Complex.re_ofReal_mul] using h0

private lemma ae_ne_zero : ∀ᵐ lam : ℝ ∂volume, lam ≠ 0 := by rw [ae_iff]; simp [measure_singleton]

private lemma sum_binom_exp (d : ℕ) (z : ℂ) :
    ∑ l ∈ Finset.range (d + 1), ((-1 : ℂ) ^ l * (Nat.choose d l : ℂ)) * Complex.exp ((l : ℂ) * z) =
      (1 - Complex.exp z) ^ d := by
  rw [sub_eq_add_neg, add_comm (1 : ℂ), add_pow]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [neg_pow, Complex.exp_nat_mul, one_pow, mul_one]; ring

private lemma weighted_diag_smul_pow {d : ℕ} {τ : ℤ} {lam : ℝ} (hlam : lam ≠ 0)
    (A : HOp ℕ) (k : ℕ) :
    incrementWeight d τ lam * (opEntry ((lam : ℂ) ^ (2 * d) • A) k k).re =
      ‖(1 : ℂ) - Complex.exp (Complex.I * lam * τ)‖ ^ (2 * d) * (opEntry A k k).re := by
  rw [opEntry_smul, ← Complex.ofReal_pow, Complex.re_ofReal_mul, incrementWeight]
  field_simp [pow_ne_zero (2 * d) hlam]

/-- Taking the `d`-th difference of a stationary sequence with spectral density `g` yields an
increment sequence with increment spectral density `λ ↦ λ^(2d) • g(λ)`. -/
theorem HasOpSpectralDensity.hasOpIncrementSpectralDensity_seqNthIncrement (d : ℕ)
    {Y : ℕ → ℤ → Lp ℂ 2 μ} {g : ℝ → HOp ℕ}
    (hYstat : ∀ (k n : ℕ) (j l m : ℤ),
      inner ℂ (Y n (l + m)) (Y k (j + m)) = inner ℂ (Y n l) (Y k j))
    (hY : HasOpSpectralDensity Y g) :
    HasOpIncrementSpectralDensity d (seqNthIncrement d Y)
      (fun lam ↦ (lam : ℂ) ^ (2 * d) • g lam) where
  ae_isPositive := hY.ae_isPositive.mono fun lam hlam ↦ hlam.smul_of_nonneg (by
    rw [← Complex.ofReal_pow]; exact Complex.zero_le_real.mpr ((even_two_mul d).pow_nonneg lam))
  intervalIntegrable_weighted τ₁ τ₂ n k := by
    have hc : Continuous (fun lam : ℝ ↦ (1 - Complex.exp (-Complex.I * lam * τ₁)) ^ d *
        (1 - Complex.exp (Complex.I * lam * τ₂)) ^ d) := by fun_prop
    refine ((hY.intervalIntegrable_entry n k).continuousOn_mul hc.continuousOn).congr_ae ?_
    rw [uIoc_of_le (by linarith [Real.pi_pos])]
    filter_upwards [ae_restrict_of_ae ae_ne_zero] with lam hlam
    rw [opEntry_smul, incrementFactor_mul_star]
    field_simp [pow_ne_zero (2 * d) (Complex.ofReal_ne_zero.mpr hlam)]
  weighted_trace_ae_summable τ := by
    filter_upwards [ae_restrict_of_ae ae_ne_zero, hY.trace_ae_summable] with lam hlam hsum
    simp_rw [weighted_diag_smul_pow hlam]
    exact ((hasFiniteTrace_iff (g lam)).mp hsum).mul_left _
  weighted_trace_intervalIntegrable τ := by
    have hc : Continuous (fun lam : ℝ ↦
        ‖(1 : ℂ) - Complex.exp (Complex.I * lam * τ)‖ ^ (2 * d)) := by fun_prop
    refine (hY.trace_intervalIntegrable.continuousOn_mul hc.continuousOn).congr_ae ?_
    rw [uIoc_of_le (by linarith [Real.pi_pos])]
    filter_upwards [ae_restrict_of_ae ae_ne_zero] with _ hlam
    simp_rw [weighted_diag_smul_pow hlam, tsum_mul_left, ← opTrace_def]
  structural_repr τ₁ τ₂ n k j := by
    let c : ℕ → ℂ := fun l ↦ (-1 : ℂ) ^ l * (Nat.choose d l : ℂ)
    let G : ℝ → ℂ := fun lam ↦ opEntry (g lam) k n
    let F : ℕ → ℕ → ℝ → ℂ := fun l₁ l₂ lam ↦
      c l₁ * c l₂ * (Complex.exp (Complex.I * ↑(j - l₁ * τ₁ + l₂ * τ₂) * lam) * G lam)
    have hLHS : inner ℂ (seqNthIncrement d Y τ₂ n 0) (seqNthIncrement d Y τ₁ k j) =
        (2 * Real.pi : ℂ)⁻¹ * ∑ l₁ ∈ Finset.range (d + 1), ∑ l₂ ∈ Finset.range (d + 1),
          ∫ lam in (-Real.pi)..Real.pi, F l₁ l₂ lam := by
      simp only [seqNthIncrement, inner_sum, sum_inner, inner_smul_left, inner_smul_right]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
      have hconj : (starRingEnd ℂ) (c l₂) = c l₂ := by simp [c]
      have hsh := hYstat k n (j - l₁ * τ₁) (0 - l₂ * τ₂) (l₂ * τ₂)
      simp only [sub_add_cancel] at hsh
      rw [hconj, ← hsh, hY.spectral_repr]
      change c l₁ * (c l₂ * ((2 * Real.pi : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, _)) = _
      rw [← mul_assoc, mul_left_comm _ ((2 * Real.pi : ℂ)⁻¹), ← intervalIntegral.integral_const_mul]
    have hintF : ∀ l₁ l₂, IntervalIntegrable (F l₁ l₂) volume (-Real.pi) Real.pi := fun _ _ ↦
      ((hY.intervalIntegrable_entry n k).continuousOn_mul (by fun_prop)).const_mul _
    have hintF' : ∀ l₁, IntervalIntegrable
        (fun lam ↦ ∑ l₂ ∈ Finset.range (d + 1), F l₁ l₂ lam) volume (-Real.pi) Real.pi := fun l₁ ↦
      (IntervalIntegrable.sum (Finset.range (d + 1)) fun l₂ _ ↦ hintF l₁ l₂).congr fun _ _ ↦ by simp
    have hswap : ∑ l₁ ∈ Finset.range (d + 1), ∑ l₂ ∈ Finset.range (d + 1),
          ∫ lam in (-Real.pi)..Real.pi, F l₁ l₂ lam =
        ∫ lam in (-Real.pi)..Real.pi,
          ∑ l₁ ∈ Finset.range (d + 1), ∑ l₂ ∈ Finset.range (d + 1), F l₁ l₂ lam :=
      (Finset.sum_congr rfl fun l₁ _ ↦
        (intervalIntegral.integral_finsetSum fun l₂ _ ↦ hintF l₁ l₂).symm).trans
        (intervalIntegral.integral_finsetSum fun l₁ _ ↦ hintF' l₁).symm
    rw [hLHS, hswap]
    refine congrArg ((2 * (Real.pi : ℂ))⁻¹ * ·) (intervalIntegral.integral_congr_ae ?_)
    filter_upwards [ae_ne_zero] with lam hlam _
    rw [opEntry_smul, incrementFactor_mul_star]
    have hexp : ∀ l₁ l₂ : ℕ, Complex.exp (Complex.I * ↑(j - l₁ * τ₁ + l₂ * τ₂) * lam) =
        Complex.exp (Complex.I * j * lam) * Complex.exp ((l₁ : ℂ) * (-Complex.I * lam * τ₁)) *
          Complex.exp ((l₂ : ℂ) * (Complex.I * lam * τ₂)) := fun l₁ l₂ ↦ by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc ∑ l₁ ∈ Finset.range (d + 1), ∑ l₂ ∈ Finset.range (d + 1), F l₁ l₂ lam
      _ = (∑ l₁ ∈ Finset.range (d + 1),
            c l₁ * Complex.exp ((l₁ : ℂ) * (-Complex.I * lam * τ₁))) *
          (∑ l₂ ∈ Finset.range (d + 1),
            c l₂ * Complex.exp ((l₂ : ℂ) * (Complex.I * lam * τ₂))) *
          Complex.exp (Complex.I * j * lam) * G lam := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, F, hexp]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by
        simp only [c, G, sum_binom_exp]
        field_simp [pow_ne_zero (2 * d) (Complex.ofReal_ne_zero.mpr hlam)]

/-- Sequence-level sum spectral density theorem for an increment sequence `X` plus the `d`-th
difference of an uncorrelated stationary sequence `Y`. -/
theorem HasOpIncrementSpectralDensity.add_uncorrelated {d : ℕ} {X : ℤ → ℕ → ℤ → Lp ℂ 2 μ}
    {Y : ℕ → ℤ → Lp ℂ 2 μ} {f g : ℝ → HOp ℕ}
    (hX : HasOpIncrementSpectralDensity d X f)
    (hYstat : ∀ (k n : ℕ) (j l m : ℤ),
      inner ℂ (Y n (l + m)) (Y k (j + m)) = inner ℂ (Y n l) (Y k j))
    (hY : HasOpSpectralDensity Y g)
    (huncorr : ∀ (τ : ℤ) (k n : ℕ) (j m : ℤ), inner ℂ (X τ k j) (Y n m) = 0) :
    HasOpIncrementSpectralDensity d (fun τ k j ↦ X τ k j + seqNthIncrement d Y τ k j)
      (fun lam ↦ f lam + (lam : ℂ) ^ (2 * d) • g lam) := by
  have hYd := hY.hasOpIncrementSpectralDensity_seqNthIncrement d hYstat
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hX.ae_isPositive, hYd.ae_isPositive] with _ hf hg; exact hf.add hg
  · exact fun τ₁ τ₂ n k ↦ ((hX.intervalIntegrable_weighted τ₁ τ₂ n k).add
      (hYd.intervalIntegrable_weighted τ₁ τ₂ n k)).congr fun _ _ ↦ by simp [opEntry_add, mul_add]
  · intro τ
    filter_upwards [hX.weighted_trace_ae_summable τ, hYd.weighted_trace_ae_summable τ] with _ hf hg
    exact (hf.add hg).congr fun _ ↦ by simp [opEntry_add, mul_add]
  · intro τ
    refine ((hX.weighted_trace_intervalIntegrable τ).add
      (hYd.weighted_trace_intervalIntegrable τ)).congr_ae ?_
    rw [uIoc_of_le (by linarith [Real.pi_pos])]
    filter_upwards [hX.weighted_trace_ae_summable τ, hYd.weighted_trace_ae_summable τ] with _ hf hg
    rw [← hf.tsum_add hg]; exact tsum_congr fun _ ↦ by simp [opEntry_add, mul_add]
  · intro τ₁ τ₂ n k j
    have hu1 : inner ℂ (X τ₂ n 0) (seqNthIncrement d Y τ₁ k j) = 0 := by
      simp only [seqNthIncrement, inner_sum, inner_smul_right]
      exact Finset.sum_eq_zero fun l _ ↦ by rw [huncorr τ₂ n k 0 (j - l * τ₁), mul_zero]
    have hu2 : inner ℂ (seqNthIncrement d Y τ₂ n 0) (X τ₁ k j) = 0 := by
      simp only [seqNthIncrement, sum_inner, inner_smul_left]
      exact Finset.sum_eq_zero fun l _ ↦ by rw [← inner_conj_symm, huncorr, map_zero, mul_zero]
    have hexp : Continuous (fun lam : ℝ ↦ Complex.exp (Complex.I * j * lam)) := by fun_prop
    have h1 := ((hX.intervalIntegrable_weighted τ₁ τ₂ n k).continuousOn_mul
      hexp.continuousOn).congr (g := fun lam ↦ Complex.exp (Complex.I * j * lam) *
        (incrementFactor d τ₁ lam * star (incrementFactor d τ₂ lam)) *
        opEntry (f lam) k n) fun _ _ ↦ by ring
    have h2 := ((hYd.intervalIntegrable_weighted τ₁ τ₂ n k).continuousOn_mul
      hexp.continuousOn).congr (g := fun lam ↦ Complex.exp (Complex.I * j * lam) *
        (incrementFactor d τ₁ lam * star (incrementFactor d τ₂ lam)) *
        opEntry ((lam : ℂ) ^ (2 * d) • g lam) k n) fun _ _ ↦ by ring
    rw [inner_add_left, inner_add_right, inner_add_right, hu1, hu2, add_zero, zero_add,
      hX.structural_repr τ₁ τ₂ n k j, hYd.structural_repr τ₁ τ₂ n k j, ← mul_add,
      ← intervalIntegral.integral_add h1 h2]
    exact congrArg ((2 * (Real.pi : ℂ))⁻¹ * ·)
      (intervalIntegral.integral_congr fun _ _ ↦ by simp [opEntry_add, mul_add])

/-- Sum spectral density theorem for `ζ(t) = ξ(t) + η(t)`: if the generated increment sequence
of `ξ` has increment spectral density `f`, the stationary sequence generated by the PC noise `η`
has spectral density `g`, and `η` is uncorrelated with `ξ^{(d)}`, then the generated increment
sequence of `ξ + η` has increment spectral density `p(λ) = f(λ) + λ^(2d) • g(λ)`. -/
theorem hasOpIncrementSpectralDensity_add_of_uncorrelated {d : ℕ} {T : ℝ} {ξ η : ℝ → Lp ℂ 2 μ}
    {f g : ℝ → HOp ℕ}
    (hξ_cont : Continuous ξ) (hη : IsPeriodicallyCorrelated T η)
    (hξ : HasOpIncrementSpectralDensity d (generatedIncrementSeq d T ξ) f)
    (hη_spec : HasOpSpectralDensity (fun k j ↦ generatedCoord T η k j) g)
    (huncorr : ∀ (t s : ℝ) (τ : ℤ), inner ℂ (nthIncrement d ξ t (τ * T)) (η s) = 0) :
    HasOpIncrementSpectralDensity d (generatedIncrementSeq d T (ξ + η))
      (fun lam ↦ f lam + (lam : ℂ) ^ (2 * d) • g lam) := by
  have huncorr_seq : ∀ (τ : ℤ) (k n : ℕ) (j m : ℤ),
      inner ℂ (generatedIncrementSeq d T ξ τ k j) (generatedCoord T η n m) = 0 := by
    intro τ k n j m
    simp only [generatedIncrementSeq, generatedCoord]
    rw [inner_intervalIntegral_right
      (intervalIntegrable_generatedCoordIntegrand T hη.continuous n m),
      intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) fun v _ ↦ ?_,
      intervalIntegral.integral_zero]
    rw [inner_smul_right, ← inner_conj_symm, inner_intervalIntegral_right
      (intervalIntegrable_generatedCoordIntegrand T
        (continuous_nthIncrement_left hξ_cont d (τ * T)) k j),
      intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) fun u _ ↦ ?_,
      intervalIntegral.integral_zero, map_zero, mul_zero]
    rw [inner_smul_right, ← inner_conj_symm, huncorr, map_zero, mul_zero]
  have heq : generatedIncrementSeq d T (ξ + η) =
      fun τ k j ↦ generatedIncrementSeq d T ξ τ k j +
        seqNthIncrement d (fun k' j' ↦ generatedCoord T η k' j') τ k j :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by
      rw [generatedIncrementSeq_add hξ_cont hη.continuous,
        generatedIncrementSeq_eq_seqNthIncrement hη.continuous]
  rw [heq]; exact hξ.add_uncorrelated hη.inner_generatedCoord_shift hη_spec huncorr_seq

end PeriodicallyCorrelatedIncrements

/-! ### 4. Concrete non-degenerate witness on `Bool` -/

section BoolWitness

/-- Uniform probability measure on `Bool` assigning probability `1/2` to each outcome. -/
def boolUniformMeasure : Measure Bool := Measure.uniformOfFinset (Finset.univ : Finset Bool)

/-- `boolUniformMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBoolUniformMeasure : IsProbabilityMeasure boolUniformMeasure where
  measure_univ := by rw [boolUniformMeasure, Measure.uniformOfFinset_apply]; simp [ENNReal.div_self]

/-- Centered unit-variance Rademacher random variable `b ↦ ±1` on `Bool`. -/
def boolRademacherFun (b : Bool) : ℂ := if b then 1 else -1

/-- Square-integrability of `boolRademacherFun` under `boolUniformMeasure`. -/
theorem boolRademacherFun_memLp : MemLp boolRademacherFun 2 boolUniformMeasure :=
  MemLp.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
    (ae_of_all _ fun b ↦ by cases b <;> simp [boolRademacherFun])

/-- `L²` class of the Rademacher random variable on `(Bool, boolUniformMeasure)`. -/
def boolRademacherLp : Lp ℂ 2 boolUniformMeasure :=
  boolRademacherFun_memLp.toLp boolRademacherFun

private lemma integral_boolUniformMeasure (φ : Bool → ℂ) :
    ∫ b, φ b ∂boolUniformMeasure = (2⁻¹ : ℂ) * (φ true + φ false) := by
  rw [integral_fintype Integrable.of_finite]
  simp only [boolUniformMeasure, Measure.real_def, Measure.uniformOfFinset_apply_singleton,
    Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, Complex.real_smul, Fintype.sum_bool]
  push_cast; ring

/-- The Rademacher variable `boolRademacherLp` has zero expectation. -/
theorem integral_boolRademacherLp :
    ∫ b, (boolRademacherLp : Bool → ℂ) b ∂boolUniformMeasure = 0 := by
  have hae : (boolRademacherLp : Bool → ℂ) =ᵐ[boolUniformMeasure] boolRademacherFun :=
    MemLp.coeFn_toLp boolRademacherFun_memLp
  rw [integral_congr_ae hae, integral_boolUniformMeasure]; simp [boolRademacherFun]

/-- The Rademacher variable `boolRademacherLp` has unit second moment. -/
theorem norm_sq_boolRademacherLp : ‖boolRademacherLp‖ ^ 2 = 1 := by
  have hae : (boolRademacherLp : Bool → ℂ) =ᵐ[boolUniformMeasure] boolRademacherFun :=
    MemLp.coeFn_toLp boolRademacherFun_memLp
  have h0 : inner ℂ boolRademacherLp boolRademacherLp = 1 := by
    rw [MeasureTheory.L2.inner_def, integral_congr_ae (hae.mono fun _ hb ↦ by rw [hb]),
      integral_boolUniformMeasure]
    simp only [boolRademacherFun, ↓reduceIte, Bool.false_eq_true, inner_self_eq_norm_sq_to_K,
      norm_one, norm_neg]; norm_num
  have hre := congrArg Complex.re h0; rwa [inner_self_complex_re, Complex.one_re] at hre

/-- Concrete continuous-time periodically correlated process `t ↦ cos(2πt) • X₀` with period `1`
on `(Bool, boolUniformMeasure)`. -/
def boolPCProcess (t : ℝ) : Lp ℂ 2 boolUniformMeasure :=
  Complex.cos (2 * Real.pi * t) • boolRademacherLp

/-- `boolPCProcess` is periodically correlated with period `1`. -/
theorem isPeriodicallyCorrelated_boolPCProcess : IsPeriodicallyCorrelated 1 boolPCProcess where
  period_pos := zero_lt_one
  continuous := by unfold boolPCProcess; fun_prop
  integral_eq_zero t := by
    rw [boolPCProcess, integral_congr_ae (Lp.coeFn_smul _ _)]
    simp_rw [Pi.smul_apply, smul_eq_mul, integral_const_mul, integral_boolRademacherLp, mul_zero]
  correlationFun_periodic t s := by
    have hcos : ∀ r : ℝ, Complex.cos (2 * Real.pi * ↑(r + 1)) = Complex.cos (2 * Real.pi * r) :=
      fun r ↦ by
        rw [show 2 * (Real.pi : ℂ) * ((r + 1 : ℝ) : ℂ) =
          2 * (Real.pi : ℂ) * (r : ℂ) + 2 * (Real.pi : ℂ) by push_cast; ring,
          Complex.cos_add_two_pi]
    simp only [correlationFun, boolPCProcess, hcos t, hcos s]

/-- `boolPCProcess` has periodically correlated first-order increments with period `1`. -/
theorem hasPeriodicallyCorrelatedIncrements_boolPCProcess :
    HasPeriodicallyCorrelatedIncrements 1 1 boolPCProcess :=
  isPeriodicallyCorrelated_boolPCProcess.hasPeriodicallyCorrelatedIncrements 1

/-- Non-degeneracy: `boolPCProcess` has nonzero correlation `K(0, 0) = 1`. -/
theorem correlationFun_boolPCProcess_zero : correlationFun boolPCProcess 0 0 = 1 := by
  rw [correlationFun, boolPCProcess]
  simp only [Complex.ofReal_zero, mul_zero, Complex.cos_zero, one_smul, inner_self_eq_norm_sq_to_K]
  norm_cast; rw [norm_sq_boolRademacherLp]; norm_num

/-- Genuine cyclostationarity: `boolPCProcess` has `K(1/4, 1/4) = 0 ≠ K(0, 0)`. -/
theorem correlationFun_boolPCProcess_quarter :
    correlationFun boolPCProcess (1 / 4) (1 / 4) = 0 := by
  have hpi : (2 * (Real.pi : ℂ) * ((1 / 4 : ℝ) : ℂ)) = (Real.pi : ℂ) / 2 := by push_cast; ring
  rw [correlationFun, boolPCProcess, hpi, Complex.cos_pi_div_two, zero_smul, inner_zero_left]

end BoolWitness

end Papers.arxiv_2401_08642
