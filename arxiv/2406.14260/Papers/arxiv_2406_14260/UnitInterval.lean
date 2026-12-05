module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Elias Zikkos, "On exact systems
{t^α · e^{2πint}}_{n ∈ ℤ \ A} in L^2(0,1) which are not Schauder Bases and their
generalizations", arXiv:2406.14260 (v1), https://arxiv.org/abs/2406.14260v1. Original paper
copyright (c) 2024 Elias Zikkos, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See Papers/arxiv_2406_14260/README.md.
-/

public import PaperLib.Analysis.Fourier.KadecQuarter
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Complex Exponentials, Power Weights, and Kadec Riesz Bases on $L^2(0, 1)$

This module constructs the canonical $L^2(0, 1)$ complex exponential family, the standard
trigonometric orthonormal `HilbertBasis`, the bounded power-weight multiplication operator
$f(t) \mapsto t^\alpha f(t)$ for $\alpha \ge 0$ together with the sharp singular
square-integrability threshold $\alpha > -1/2$, and an explicit nonharmonic exponential Riesz basis
witness on $L^2(0, 1)$ transferred from Kadec's $1/4$-theorem on $L^2([-\pi, \pi], \mathbb{C})$ in
standard Lean axioms.

## Main declarations

- Canonical $L^2(0, 1)$ exponentials (`Fourier`): `L2Unit`, `memLp_expIoo01`, `expUnitLp`,
  `expUnitLp_def`, `coeFn_expUnitLp`, `inner_expUnitLp_eq_integral`,
  `inner_right_expUnitLp_eq_integral`, `norm_expUnitLp`, `norm_expUnitLp_sq`, `expUnitLp_ne_zero`,
  `norm_expUnitLp_sub_le`, `lipschitzWith_expUnitLp`, `continuous_expUnitLp`.
- Trigonometric orthonormal `HilbertBasis` on $L^2(0, 1)$ (`Fourier`): `trigExpUnitLp`,
  `trigExpUnitLp_def`, `coeFn_trigExpUnitLp`, `inner_trigExpUnitLp`, `orthonormal_trigExpUnitLp`,
  `hasSum_norm_inner_trigExpUnitLp_sq`, `trigHilbertBasis`, `trigHilbertBasis_apply`,
  `coe_trigHilbertBasis`.
- Power-weight multiplication operator $t \mapsto t^\alpha$ & singular threshold (`Fourier`):
  `memLp_rpow_mul_of_memLp`, `eLpNorm_rpow_mul_le`, `weightMulCLM`, `weightMulCLM_def`,
  `coeFn_weightMulCLM`, `norm_weightMulCLM_apply_le`, `norm_weightMulCLM_le_one`,
  `inner_weightMulCLM_left`, `injective_weightMulCLM`, `weightMulCLM_zero`,
  `norm_weightMulCLM_expUnitLp_sq`, `norm_weightMulCLM_trigExpUnitLp_sq`,
  `norm_weightMulCLM_trigExpUnitLp_pos`, `memLp_rpow_mul_exp_iff`.
- Affine unitary equivalence & Kadec nonharmonic Riesz basis witness on $L^2(0, 1)$ (`Fourier`):
  `piToUnitIntervalIso`, `unitIntervalToPiIso`, `coeFn_piToUnitIntervalIso`,
  `coeFn_unitIntervalToPiIso`, `piToUnitIntervalIso_expIccPiLp`, `unitIntervalToPiIso_expUnitLp`,
  `isRieszBasis_expUnitLp_of_isRieszBasis_expIccPiLp`, `isRieszBasis_expUnitLp_kadec_quarter`,
  `kadecUnitFreqSeq`, `kadecUnitFreqSeq_def`, `kadecUnitFreqSeq_zero`,
  `kadecUnitFreqSeq_of_ne_zero`, `kadecUnitFreqSeq_zero_ne_zero`, `kadecUnitFreqSeq_ne_harmonic`,
  `isRieszBasis_expUnitLp_kadecUnitFreqSeq`, `exists_rieszBasis_expUnitLp_kadecUnitFreqSeq`.

## Source correspondence

From `main.tex`:

- `\label{system}` & `\label{system1}` (ambient $L^2(0, 1)$ exponential and trigonometric carriers,
  power-weight operator $t_\alpha(t) = t^\alpha$, and nonharmonic Riesz basis witness):
  `expUnitLp`, `trigExpUnitLp`, `trigHilbertBasis`, `weightMulCLM`, `memLp_rpow_mul_exp_iff`,
  `piToUnitIntervalIso`, `unitIntervalToPiIso`, `kadecUnitFreqSeq`,
  `exists_rieszBasis_expUnitLp_kadecUnitFreqSeq`.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2406_14260

open _root_.Fourier (expIccPiLp coeFn_expIccPiLp isRieszBasis_kadec_quarter)

namespace Fourier

/-! ### Canonical `L²(0, 1)` complex exponential carriers -/

section UnitExponentials

/-- Canonical complex Hilbert space `L²((0, 1), ℂ)` equipped with restricted Lebesgue measure. -/
abbrev L2Unit : Type :=
  Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))

private lemma isFiniteMeasure_ioo01 :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  ⟨by simp⟩

private lemma norm_exp_I_mul_ofReal_mul (ξ t : ℝ) :
    ‖Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))‖ = 1 := by
  rw [show Complex.I * (ξ : ℂ) * (t : ℂ) = ((ξ * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_I_mul_ofReal_sub_one_le (a : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - 1‖ ≤ |a| := by
  have hsq : ‖Complex.exp (Complex.I * (a : ℂ)) - 1‖ ^ 2 = (2 * Real.sin (a / 2)) ^ 2 := by
    rw [show Complex.I * (a : ℂ) = (a : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.normSq_eq_norm_sq,
      show ((Real.cos a : ℂ) + (Real.sin a : ℂ) * Complex.I - 1) =
        ((Real.cos a - 1 : ℝ) : ℂ) + (Real.sin a : ℂ) * Complex.I by push_cast; ring,
      Complex.normSq_add_mul_I]
    have h1 : (Real.cos a - 1) ^ 2 + Real.sin a ^ 2 = 2 - 2 * Real.cos a := by
      linear_combination Real.cos_sq_add_sin_sq a
    have hcos : Real.cos a = 1 - 2 * Real.sin (a / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (a / 2)
      rw [show 2 * (a / 2) = a by ring, Real.cos_sq'] at h2
      linarith
    rw [h1, hcos]
    ring
  have habs : ‖Complex.exp (Complex.I * (a : ℂ)) - 1‖ = |2 * Real.sin (a / 2)| := by
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using congrArg Real.sqrt hsq
  rw [habs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  calc 2 * |Real.sin (a / 2)|
      ≤ 2 * |a / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
    _ = |a| := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring

private lemma norm_lp_le_of_ae_bound_ioo01
    {f : Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ‖f t‖ ≤ C) :
    ‖f‖ ≤ C := by
  have := isFiniteMeasure_ioo01
  have hnorm_sq : ‖f‖ ^ 2 ≤ C ^ 2 := by
    have hre := congrArg (RCLike.re (K := ℂ)) (MeasureTheory.L2.inner_def f f)
    rw [← integral_re (MeasureTheory.L2.integrable_inner f f), inner_self_eq_norm_sq] at hre
    have hint_le : ∫ t in Set.Ioo (0 : ℝ) 1, RCLike.re (K := ℂ) ⟪f t, f t⟫_ℂ ≤
        ∫ _ in Set.Ioo (0 : ℝ) 1, C ^ 2 := by
      refine integral_mono_ae ((MeasureTheory.L2.integrable_inner f f).re)
        (integrableOn_const measure_Ioo_lt_top.ne) ?_
      filter_upwards [hbound] with t ht
      rw [inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) ht 2
    have hconst : ∫ _ in Set.Ioo (0 : ℝ) 1, C ^ 2 = C ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le zero_le_one, sub_zero, one_mul]
    linarith
  exact le_of_sq_le_sq hnorm_sq hC

/-- Square-integrability of `t ↦ exp (i ξ t)` on `(0, 1)`. -/
theorem memLp_expIoo01 (ξ : ℝ) :
    MemLp (fun t : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have := isFiniteMeasure_ioo01
  exact MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
    (.of_forall fun t ↦ (norm_exp_I_mul_ofReal_mul ξ t).le)

/-- The complex exponential `t ↦ exp (i ξ t)` as an element of
`Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))`. -/
def expUnitLp (ξ : ℝ) : Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (memLp_expIoo01 ξ).toLp _

/-- Definitional equation for `Fourier.expUnitLp`. -/
theorem expUnitLp_def (ξ : ℝ) :
    expUnitLp ξ =
      (memLp_expIoo01 ξ).toLp (fun t : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) := by
  rfl

/-- Almost-everywhere evaluation of `Fourier.expUnitLp` on `(0, 1)`. -/
theorem coeFn_expUnitLp (ξ : ℝ) :
    (expUnitLp ξ : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) :=
  (memLp_expIoo01 ξ).coeFn_toLp

/-- Left inner product formula `⟪expUnitLp ξ, f⟫_ℂ = ∫ t in (0, 1), exp (-i ξ t) * f t`. -/
theorem inner_expUnitLp_eq_integral (ξ : ℝ)
    (f : Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ⟪expUnitLp ξ, f⟫_ℂ =
      ∫ t in Set.Ioo (0 : ℝ) 1, Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * f t := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_expUnitLp ξ] with t ht
  rw [ht, RCLike.inner_apply, ← Complex.exp_conj]
  simp [mul_comm]

/-- Right inner product formula `⟪f, expUnitLp ξ⟫_ℂ = ∫ t in (0, 1), conj (f t) * exp (i ξ t)`. -/
theorem inner_right_expUnitLp_eq_integral
    (f : Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) (ξ : ℝ) :
    ⟪f, expUnitLp ξ⟫_ℂ =
      ∫ t in Set.Ioo (0 : ℝ) 1, conj (f t) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_expUnitLp ξ] with t ht
  rw [ht, RCLike.inner_apply, mul_comm]

/-- Squared `L²(0, 1)` norm `‖expUnitLp ξ‖ ^ 2 = 1`. -/
theorem norm_expUnitLp_sq (ξ : ℝ) : ‖expUnitLp ξ‖ ^ 2 = 1 := by
  have hre : ‖expUnitLp ξ‖ ^ 2 = RCLike.re ⟪expUnitLp ξ, expUnitLp ξ⟫_ℂ :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) (expUnitLp ξ)).symm
  rw [hre, inner_expUnitLp_eq_integral]
  have hint :
      (∫ t in Set.Ioo (0 : ℝ) 1,
        Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * (expUnitLp ξ) t) =
      ∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_expUnitLp ξ] with t ht
    rw [ht, ← Complex.exp_add,
      show -Complex.I * (ξ : ℂ) * (t : ℂ) + Complex.I * (ξ : ℂ) * (t : ℂ) = 0 by ring,
      Complex.exp_zero]
  rw [hint, setIntegral_const, Complex.real_smul, mul_one,
    Real.volume_real_Ioo_of_le zero_le_one, sub_zero, Complex.ofReal_one, RCLike.one_re]

/-- Unit `L²(0, 1)` norm `‖expUnitLp ξ‖ = 1`. -/
@[simp, grind =]
theorem norm_expUnitLp (ξ : ℝ) : ‖expUnitLp ξ‖ = 1 := by
  have hsq := norm_expUnitLp_sq ξ
  nlinarith [norm_nonneg (expUnitLp ξ)]

/-- Every complex exponential `expUnitLp ξ` is nonzero in `L²(0, 1)`. -/
theorem expUnitLp_ne_zero (ξ : ℝ) : expUnitLp ξ ≠ 0 := fun h ↦ by
  simpa [h] using norm_expUnitLp ξ

/-- `1`-Lipschitz bound `‖expUnitLp ξ - expUnitLp η‖ ≤ |ξ - η|` in `L²(0, 1)`. -/
theorem norm_expUnitLp_sub_le (ξ η : ℝ) :
    ‖expUnitLp ξ - expUnitLp η‖ ≤ |ξ - η| := by
  refine norm_lp_le_of_ae_bound_ioo01 (abs_nonneg _) ?_
  filter_upwards [Lp.coeFn_sub (expUnitLp ξ) (expUnitLp η), coeFn_expUnitLp ξ, coeFn_expUnitLp η,
    ae_restrict_mem measurableSet_Ioo] with t hsub hξ hη ht
  rw [hsub, Pi.sub_apply, hξ, hη]
  have hfac : Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) -
      Complex.exp (Complex.I * (η : ℂ) * (t : ℂ)) =
      Complex.exp (Complex.I * (η : ℂ) * (t : ℂ)) *
        (Complex.exp (Complex.I * (((ξ - η) * t : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfac, norm_mul, norm_exp_I_mul_ofReal_mul, one_mul]
  calc ‖Complex.exp (Complex.I * (((ξ - η) * t : ℝ) : ℂ)) - 1‖
      ≤ |(ξ - η) * t| := norm_exp_I_mul_ofReal_sub_one_le _
    _ = |ξ - η| * t := by rw [abs_mul, abs_of_pos ht.1]
    _ ≤ |ξ - η| * 1 := mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg _)
    _ = |ξ - η| := mul_one _

/-- The frequency-to-vector map `ξ ↦ expUnitLp ξ` is `1`-Lipschitz from `ℝ` to `L²(0, 1)`. -/
theorem lipschitzWith_expUnitLp : LipschitzWith 1 expUnitLp :=
  LipschitzWith.of_dist_le_mul fun ξ η ↦ by
    simpa [dist_eq_norm, Real.dist_eq] using norm_expUnitLp_sub_le ξ η

/-- Continuity of the complex exponential family `ξ ↦ expUnitLp ξ` in `L²(0, 1)`. -/
theorem continuous_expUnitLp : Continuous expUnitLp :=
  lipschitzWith_expUnitLp.continuous

end UnitExponentials

/-! ### Standard trigonometric orthonormal `HilbertBasis` on `L²(0, 1)` -/

section TrigHilbertBasis

private lemma restrict_ioo01_eq_ioc01 :
    (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1) =
      (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioo_ae_eq_Ioc

/-- The `n`-th harmonic exponential `t ↦ exp (2π i n t)` in `L²(0, 1)`. -/
def trigExpUnitLp (n : ℤ) : Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  expUnitLp (2 * Real.pi * (n : ℝ))

/-- Definitional equation for `Fourier.trigExpUnitLp`. -/
theorem trigExpUnitLp_def (n : ℤ) :
    trigExpUnitLp n = expUnitLp (2 * Real.pi * (n : ℝ)) := by
  rfl

/-- Almost-everywhere evaluation of `Fourier.trigExpUnitLp` on `(0, 1)`. -/
theorem coeFn_trigExpUnitLp (n : ℤ) :
    (trigExpUnitLp n : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)) := by
  filter_upwards [coeFn_expUnitLp (2 * Real.pi * (n : ℝ))] with t ht
  rw [trigExpUnitLp_def, ht]
  congr 1
  push_cast
  ring

/-- Orthonormality inner product formula for `{trigExpUnitLp n : n ∈ ℤ}` on `L²(0, 1)`. -/
theorem inner_trigExpUnitLp (m n : ℤ) :
    ⟪trigExpUnitLp m, trigExpUnitLp n⟫_ℂ = if m = n then 1 else 0 := by
  by_cases hmn : m = n
  · subst hmn
    simp [inner_self_eq_norm_sq_to_K, trigExpUnitLp_def]
  · simp only [hmn, ↓reduceIte, trigExpUnitLp_def]
    rw [inner_expUnitLp_eq_integral]
    set k : ℤ := n - m
    let ω : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
    have hae : (fun t : ℝ ↦
        Complex.exp (-Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
          (expUnitLp (2 * Real.pi * (n : ℝ))) t) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun t : ℝ ↦ Complex.exp (ω * (t : ℂ)) := by
      filter_upwards [coeFn_expUnitLp (2 * Real.pi * (n : ℝ))] with t ht
      rw [ht, ← Complex.exp_add]
      congr 1
      simp only [ω, k]
      push_cast
      ring
    rw [integral_congr_ae hae, restrict_ioo01_eq_ioc01,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hk0 : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hmn))
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hω : ω ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi0) Complex.I_ne_zero) hk0
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Complex.exp (ω * (s : ℂ)) / ω)
          (Complex.exp (ω * (t : ℂ))) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ ω * (s : ℂ)) ω t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ω
      convert h1.cexp.div_const ω using 1
      field_simp [hω]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hexp1 : Complex.exp ω = 1 := by
      rw [show ω = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by simp only [ω]; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    simp [hexp1]

/-- The harmonic exponentials `{trigExpUnitLp n : n ∈ ℤ}` are orthonormal in `L²(0, 1)`. -/
theorem orthonormal_trigExpUnitLp : Orthonormal ℂ trigExpUnitLp :=
  orthonormal_iff_ite.mpr inner_trigExpUnitLp

/-- **Parseval's identity on `L²(0, 1)`**: for every `f ∈ L²(0, 1)`,
`∑'_{n ∈ ℤ} ‖⟪trigExpUnitLp n, f⟫_ℂ‖ ^ 2 = ‖f‖ ^ 2`. -/
theorem hasSum_norm_inner_trigExpUnitLp_sq
    (f : Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    HasSum (fun n : ℤ ↦ ‖⟪trigExpUnitLp n, f⟫_ℂ‖ ^ 2) (‖f‖ ^ 2) := by
  have hfL2 : MemLp (f : ℝ → ℂ) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    rw [← restrict_ioo01_eq_ioc01]
    exact Lp.memLp f
  have hparseval := hasSum_sq_fourierCoeffOn zero_lt_one hfL2
  have hcoeff : ∀ n : ℤ, fourierCoeffOn zero_lt_one (f : ℝ → ℂ) n = ⟪trigExpUnitLp n, f⟫_ℂ :=
    fun n ↦ by
      rw [fourierCoeffOn_eq_integral, trigExpUnitLp_def, inner_expUnitLp_eq_integral,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        sub_zero, div_one, one_smul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [fourier_coe_apply, smul_eq_mul]
      congr 2
      push_cast
      ring
  have hnorm_sq : ∫ t in (0 : ℝ)..1, ‖(f : ℝ → ℂ) t‖ ^ 2 = ‖f‖ ^ 2 := by
    have hre := congrArg (RCLike.re (K := ℂ)) (MeasureTheory.L2.inner_def f f)
    rw [← integral_re (MeasureTheory.L2.integrable_inner f f), inner_self_eq_norm_sq] at hre
    rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc, hre]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ (inner_self_eq_norm_sq (f t)).symm)
  simpa [hcoeff, hnorm_sq] using hparseval

/-- Standard trigonometric `HilbertBasis` `{e^{2π i n t} : n ∈ ℤ}` of `L²(0, 1)`. -/
def trigHilbertBasis : HilbertBasis ℤ ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_trigExpUnitLp <| by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have hzero : ∀ n : ℤ, ⟪trigExpUnitLp n, f⟫_ℂ = 0 := fun n ↦
      (Submodule.mem_orthogonal _ f).mp hf (trigExpUnitLp n)
        (Submodule.subset_span ⟨n, rfl⟩)
    have hsum := hasSum_norm_inner_trigExpUnitLp_sq f
    simp only [hzero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsum
    have hnorm0 : ‖f‖ ^ 2 = 0 := hsum.unique hasSum_zero
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)

/-- Evaluation of `Fourier.trigHilbertBasis` at `n : ℤ`. -/
@[simp, grind =]
theorem trigHilbertBasis_apply (n : ℤ) : trigHilbertBasis n = trigExpUnitLp n := by
  rw [trigHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Coercion of `Fourier.trigHilbertBasis` to a function `ℤ → L²(0, 1)`. -/
theorem coe_trigHilbertBasis :
    (trigHilbertBasis : ℤ → Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) = trigExpUnitLp :=
  funext trigHilbertBasis_apply

end TrigHilbertBasis

/-! ### Power-weight multiplication operator `t ↦ t ^ α` on `L²(0, 1)` and singular threshold -/

section PowerWeight

private lemma aestronglyMeasurable_ofReal_rpow (α : ℝ) :
    AEStronglyMeasurable (fun t : ℝ ↦ ((t ^ α : ℝ) : ℂ))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const α)).aestronglyMeasurable

private lemma norm_ofReal_rpow_le_one_on_ioo01 {α t : ℝ} (hα : 0 ≤ α)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ‖((t ^ α : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le α)]
  exact Real.rpow_le_one ht.1.le ht.2.le hα

/-- Multiplication by `t ^ α` (`0 ≤ α`) preserves `L²(0, 1)` membership. -/
theorem memLp_rpow_mul_of_memLp {α : ℝ} (hα : 0 ≤ α)
    (f : Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    MemLp (fun t : ℝ ↦ ((t ^ α : ℝ) : ℂ) * f t) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  refine (Lp.memLp f).of_le
    ((aestronglyMeasurable_ofReal_rpow α).mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (norm_ofReal_rpow_le_one_on_ioo01 hα ht)
    (norm_nonneg _)).trans_eq (one_mul _)

/-- `eLpNorm` contraction bound `eLpNorm (t ↦ t ^ α * f t) ≤ eLpNorm f` on `(0, 1)` for `0 ≤ α`. -/
theorem eLpNorm_rpow_mul_le {α : ℝ} (hα : 0 ≤ α)
    (f : Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    eLpNorm (fun t : ℝ ↦ ((t ^ α : ℝ) : ℂ) * f t) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤
      eLpNorm f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  refine eLpNorm_mono_ae
    ((aestronglyMeasurable_ofReal_rpow α).mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (norm_ofReal_rpow_le_one_on_ioo01 hα ht)
    (norm_nonneg _)).trans_eq (one_mul _)

/-- Bounded `ℂ`-linear multiplication operator `f ↦ (t ↦ t ^ α * f t)` on `L²(0, 1)` for `0 ≤ α`. -/
def weightMulCLM (α : ℝ) (hα : 0 ≤ α) :
    Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) →L[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_rpow_mul_of_memLp hα f).toLp (fun t : ℝ ↦ ((t ^ α : ℝ) : ℂ) * f t)
      map_add' := fun f g ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_rpow_mul_of_memLp hα (f + g)).coeFn_toLp,
          Lp.coeFn_add
            ((memLp_rpow_mul_of_memLp hα f).toLp (fun t : ℝ ↦ ((t ^ α : ℝ) : ℂ) * f t))
            ((memLp_rpow_mul_of_memLp hα g).toLp (fun t : ℝ ↦ ((t ^ α : ℝ) : ℂ) * g t)),
          (memLp_rpow_mul_of_memLp hα f).coeFn_toLp,
          (memLp_rpow_mul_of_memLp hα g).coeFn_toLp,
          Lp.coeFn_add f g] with t hfg hadd hf hg hfg_in
        rw [hfg, hadd, Pi.add_apply, hf, hg, hfg_in, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, Lp.ext_iff]
        filter_upwards [(memLp_rpow_mul_of_memLp hα (c • f)).coeFn_toLp,
          Lp.coeFn_smul c
            ((memLp_rpow_mul_of_memLp hα f).toLp (fun t : ℝ ↦ ((t ^ α : ℝ) : ℂ) * f t)),
          (memLp_rpow_mul_of_memLp hα f).coeFn_toLp,
          Lp.coeFn_smul c f] with t hcf hsmul hf hcf_in
        rw [hcf, hsmul, Pi.smul_apply, hf, hcf_in, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_left_comm] }
    1
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_rpow_mul_le hα f))

/-- Definitional equation for `Fourier.weightMulCLM`. -/
theorem weightMulCLM_def (α : ℝ) (hα : 0 ≤ α)
    (f : Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    weightMulCLM α hα f =
      (memLp_rpow_mul_of_memLp hα f).toLp (fun t : ℝ ↦ ((t ^ α : ℝ) : ℂ) * f t) := by
  rfl

/-- Almost-everywhere evaluation of `weightMulCLM α hα f` on `(0, 1)`. -/
theorem coeFn_weightMulCLM (α : ℝ) (hα : 0 ≤ α)
    (f : Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    (weightMulCLM α hα f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ ((t ^ α : ℝ) : ℂ) * f t :=
  (memLp_rpow_mul_of_memLp hα f).coeFn_toLp

/-- Pointwise `L²(0, 1)` norm contraction `‖weightMulCLM α hα f‖ ≤ ‖f‖`. -/
theorem norm_weightMulCLM_apply_le (α : ℝ) (hα : 0 ≤ α)
    (f : Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ‖weightMulCLM α hα f‖ ≤ ‖f‖ := by
  rw [weightMulCLM_def, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_rpow_mul_le hα f)

/-- Operator norm bound `‖weightMulCLM α hα‖ ≤ 1` for `0 ≤ α`. -/
theorem norm_weightMulCLM_le_one (α : ℝ) (hα : 0 ≤ α) :
    ‖weightMulCLM α hα‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Symmetry of the real-valued power-weight multiplication operator with respect to the
`L²(0, 1)` inner product: `⟪weightMulCLM α hα f, g⟫_ℂ = ⟪f, weightMulCLM α hα g⟫_ℂ`. -/
theorem inner_weightMulCLM_left (α : ℝ) (hα : 0 ≤ α)
    (f g : Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ⟪weightMulCLM α hα f, g⟫_ℂ = ⟪f, weightMulCLM α hα g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_weightMulCLM α hα f, coeFn_weightMulCLM α hα g] with t hf hg
  rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- Injectivity of `weightMulCLM α hα` on `L²(0, 1)` (since `t ^ α > 0` for all `t ∈ (0, 1)`). -/
theorem injective_weightMulCLM (α : ℝ) (hα : 0 ≤ α) :
    Function.Injective (weightMulCLM α hα) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  rw [Lp.ext_iff] at hf ⊢
  filter_upwards [coeFn_weightMulCLM α hα f, hf,
    Lp.coeFn_zero ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)),
    ae_restrict_mem measurableSet_Ioo] with t hmul hzero h0 ht
  rw [hmul, h0, Pi.zero_apply] at hzero
  have hpos : (t ^ α : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht.1 α).ne'
  have hc : ((t ^ α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos
  rw [h0, Pi.zero_apply]
  exact (mul_eq_zero.mp hzero).resolve_left hc

/-- At `α = 0`, `weightMulCLM 0 hα` is the identity continuous linear map on `L²(0, 1)`. -/
@[simp]
theorem weightMulCLM_zero (hα : (0 : ℝ) ≤ 0) :
    weightMulCLM 0 hα =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  ext f : 1
  rw [ContinuousLinearMap.id_apply, Lp.ext_iff]
  filter_upwards [coeFn_weightMulCLM 0 hα f] with t ht
  rw [ht, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- Exact squared `L²(0, 1)` norm of a power-weighted exponential:
`‖weightMulCLM α hα (expUnitLp ξ)‖ ^ 2 = (2 * α + 1)⁻¹`. -/
theorem norm_weightMulCLM_expUnitLp_sq (α : ℝ) (hα : 0 ≤ α) (ξ : ℝ) :
    ‖weightMulCLM α hα (expUnitLp ξ)‖ ^ 2 = (2 * α + 1)⁻¹ := by
  set w := weightMulCLM α hα (expUnitLp ξ)
  have hre : ‖w‖ ^ 2 = RCLike.re ⟪w, w⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) w).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner w w)]
  have hae : (fun t : ℝ ↦ RCLike.re ⟪w t, w t⟫_ℂ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ t ^ (2 * α) := by
    filter_upwards [coeFn_weightMulCLM α hα (expUnitLp ξ), coeFn_expUnitLp ξ,
      ae_restrict_mem measurableSet_Ioo] with t hw hξ ht
    rw [inner_self_eq_norm_sq, hw, hξ, norm_mul, norm_exp_I_mul_ofReal_mul, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le α),
      ← Real.rpow_natCast (t ^ α) 2, ← Real.rpow_mul ht.1.le]
    congr 1
    ring
  rw [integral_congr_ae hae, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith : -1 < 2 * α)), Real.one_rpow,
    Real.zero_rpow (by positivity : 2 * α + 1 ≠ 0), sub_zero, one_div]

/-- Exact squared `L²(0, 1)` norm on the trigonometric basis:
`‖weightMulCLM α hα (trigExpUnitLp n)‖ ^ 2 = (2 * α + 1)⁻¹`. -/
theorem norm_weightMulCLM_trigExpUnitLp_sq (α : ℝ) (hα : 0 ≤ α) (n : ℤ) :
    ‖weightMulCLM α hα (trigExpUnitLp n)‖ ^ 2 = (2 * α + 1)⁻¹ :=
  norm_weightMulCLM_expUnitLp_sq α hα (2 * Real.pi * (n : ℝ))

/-- Strict positivity `0 < ‖weightMulCLM α hα (trigExpUnitLp n)‖` for `0 ≤ α` and all `n : ℤ`. -/
theorem norm_weightMulCLM_trigExpUnitLp_pos (α : ℝ) (hα : 0 ≤ α) (n : ℤ) :
    0 < ‖weightMulCLM α hα (trigExpUnitLp n)‖ := by
  have hsq : 0 < ‖weightMulCLM α hα (trigExpUnitLp n)‖ ^ 2 := by
    rw [norm_weightMulCLM_trigExpUnitLp_sq]
    positivity
  exact lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by
    rw [← h0, zero_pow two_ne_zero] at hsq
    exact lt_irrefl 0 hsq

/-- **Sharp square-integrability threshold on `(0, 1)`**: for arbitrary `α, ξ : ℝ`,
`t ↦ t ^ α * exp (i ξ t)` belongs to `L²(0, 1)` if and only if `-1 / 2 < α`. -/
theorem memLp_rpow_mul_exp_iff (α ξ : ℝ) :
    MemLp (fun t : ℝ ↦ ((t ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) ↔ -1 / 2 < α := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ ((t ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (aestronglyMeasurable_ofReal_rpow α).mul (Continuous.aestronglyMeasurable (by fun_prop))
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hae : (fun t : ℝ ↦
      ‖((t ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))‖ ^ 2) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)] fun t : ℝ ↦ t ^ (2 * α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_mul, norm_exp_I_mul_ofReal_mul, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le α),
      ← Real.rpow_natCast (t ^ α) 2, ← Real.rpow_mul ht.1.le]
    congr 1
    ring
  rw [integrable_congr hae, ← IntegrableOn,
    intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end PowerWeight

/-! ### Affine unitary equivalence `L²([-π, π]) ≃ₗᵢ[ℂ] L²(0, 1)` and Kadec witness -/

section KadecUnitInterval

private lemma measurePreserving_affine_ioo01_to_iccPi :
    MeasurePreserving (fun t : ℝ ↦ 2 * Real.pi * t - Real.pi)
      (volume.restrict (Set.Ioo (0 : ℝ) 1))
      (ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Icc (-Real.pi) Real.pi)) := by
  let φ : ℝ → ℝ := fun t ↦ 2 * Real.pi * t - Real.pi
  have hφ_meas : Measurable φ := by fun_prop
  refine ⟨hφ_meas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hφ_meas hs, Measure.restrict_congr_set Ioo_ae_eq_Icc,
    Measure.restrict_apply (hs.preimage hφ_meas)]
  have hset : φ ⁻¹' s ∩ Set.Icc (0 : ℝ) 1 = φ ⁻¹' (s ∩ Set.Icc (-Real.pi) Real.pi) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, φ]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨h0, h1⟩ ↦ ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩,
        fun ⟨h0, h1⟩ ↦ ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩⟩
  have hcomp : φ = (fun u : ℝ ↦ u + (-Real.pi)) ∘ (fun t : ℝ ↦ (2 * Real.pi) * t) := by
    funext t
    simp [φ, sub_eq_add_neg]
  rw [hset, hcomp, Set.preimage_comp,
    Real.volume_preimage_mul_left (by positivity : (2 * Real.pi : ℝ) ≠ 0),
    measure_preimage_add_right, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹),
    ← Measure.restrict_apply hs, smul_apply, smul_eq_mul]

private lemma measurePreserving_affine_iccPi_to_ioo01 :
    MeasurePreserving (fun s : ℝ ↦ (s + Real.pi) / (2 * Real.pi))
      (volume.restrict (Set.Icc (-Real.pi) Real.pi))
      (ENNReal.ofReal (2 * Real.pi) • volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  let φ : ℝ → ℝ := fun t ↦ 2 * Real.pi * t - Real.pi
  let ψ : ℝ → ℝ := fun s ↦ (s + Real.pi) / (2 * Real.pi)
  have hψ_meas : Measurable ψ := by fun_prop
  have hφ_meas : Measurable φ := by fun_prop
  have hcomp : ψ ∘ φ = id := by
    funext t
    simp only [Function.comp_apply, id_eq, ψ, φ]
    field_simp [Real.pi_ne_zero]
    ring
  refine ⟨hψ_meas, ?_⟩
  have hmap := congrArg (Measure.map ψ) measurePreserving_affine_ioo01_to_iccPi.map_eq
  rw [Measure.map_map hψ_meas hφ_meas, hcomp, Measure.map_id,
    Measure.map_smul _ hψ_meas.aemeasurable] at hmap
  have hsmul := congrArg (fun ν : Measure ℝ ↦ ENNReal.ofReal (2 * Real.pi) • ν) hmap.symm
  rw [smul_smul, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), ENNReal.ofReal_one, one_smul] at hsmul
  exact hsmul

private lemma memLp_piToUnitInterval
    (g : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))) :
    MemLp (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ) * g (2 * Real.pi * t - Real.pi)) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (((Lp.memLp g).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
    measurePreserving_affine_ioo01_to_iccPi).const_mul (Real.sqrt (2 * Real.pi) : ℂ)

private lemma memLp_unitIntervalToPi
    (f : Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    MemLp (fun s : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * f ((s + Real.pi) / (2 * Real.pi))) 2
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
  (((Lp.memLp f).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
    measurePreserving_affine_iccPi_to_ioo01).const_mul ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)

private lemma norm_toLp_piToUnitInterval
    (g : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))) :
    ‖(memLp_piToUnitInterval g).toLp
      (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ) * g (2 * Real.pi * t - Real.pi))‖ = ‖g‖ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc0 : ENNReal.ofReal (2 * Real.pi)⁻¹ ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr h2pi)
  have hcomp_m := ((Lp.memLp g).smul_measure
    (c := ENNReal.ofReal (2 * Real.pi)⁻¹) ENNReal.ofReal_ne_top)
  rw [Lp.norm_toLp, Lp.norm_def]
  congr 1
  rw [show (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ) * g (2 * Real.pi * t - Real.pi)) =
      (Real.sqrt (2 * Real.pi) : ℂ) • ((g : ℝ → ℂ) ∘ (fun t : ℝ ↦ 2 * Real.pi * t - Real.pi)) by
      rfl,
    eLpNorm_const_smul,
    eLpNorm_comp_measurePreserving hcomp_m.aestronglyMeasurable
      measurePreserving_affine_ioo01_to_iccPi,
    eLpNorm_smul_measure_of_ne_zero hc0, smul_eq_mul, ← mul_assoc]
  have hprod : ‖(Real.sqrt (2 * Real.pi) : ℂ)‖ₑ *
      ENNReal.ofReal (2 * Real.pi)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal = 1 := by
    have hnorm : ‖(Real.sqrt (2 * Real.pi) : ℂ)‖ₑ = ENNReal.ofReal (Real.sqrt (2 * Real.pi)) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hhalf : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    have hrpow : ENNReal.ofReal (2 * Real.pi)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) := by
      rw [hhalf, Real.sqrt_eq_rpow, ← Real.inv_rpow h2pi.le,
        ENNReal.ofReal_rpow_of_pos (inv_pos.mpr h2pi)]
    rw [hnorm, hrpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      mul_inv_cancel₀ (Real.sqrt_pos.mpr h2pi).ne', ENNReal.ofReal_one]
  rw [hprod, one_mul]

/-- Canonical affine unitary equivalence `L²([-π, π], ℂ) ≃ₗᵢ[ℂ] L²((0, 1), ℂ)` sending
`g` to `t ↦ √(2π) · g(2π t - π)`. -/
def piToUnitIntervalIso :
    Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) where
  toFun g := (memLp_piToUnitInterval g).toLp
    (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ) * g (2 * Real.pi * t - Real.pi))
  invFun f := (memLp_unitIntervalToPi f).toLp
    (fun s : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * f ((s + Real.pi) / (2 * Real.pi)))
  map_add' g₁ g₂ := by
    have hae_add := Measure.ae_smul_measure (Lp.coeFn_add g₁ g₂) (ENNReal.ofReal (2 * Real.pi)⁻¹)
    have hpull := measurePreserving_affine_ioo01_to_iccPi.quasiMeasurePreserving.ae_eq_comp hae_add
    rw [Lp.ext_iff]
    filter_upwards [(memLp_piToUnitInterval (g₁ + g₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_piToUnitInterval g₁).toLp _) ((memLp_piToUnitInterval g₂).toLp _),
      (memLp_piToUnitInterval g₁).coeFn_toLp, (memLp_piToUnitInterval g₂).coeFn_toLp,
      hpull] with t h12 hadd h1 h2 hp
    dsimp only [Function.comp_apply] at hp
    rw [h12, hadd, Pi.add_apply, h1, h2, hp, Pi.add_apply, mul_add]
  map_smul' c g := by
    have hae_smul := Measure.ae_smul_measure (Lp.coeFn_smul c g) (ENNReal.ofReal (2 * Real.pi)⁻¹)
    have hpull := measurePreserving_affine_ioo01_to_iccPi.quasiMeasurePreserving.ae_eq_comp hae_smul
    rw [RingHom.id_apply, Lp.ext_iff]
    filter_upwards [(memLp_piToUnitInterval (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_piToUnitInterval g).toLp _),
      (memLp_piToUnitInterval g).coeFn_toLp, hpull] with t hcg hsm hg hp
    dsimp only [Function.comp_apply] at hp
    rw [hcg, hsm, Pi.smul_apply, hg, hp, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
  left_inv g := by
    let F := (memLp_piToUnitInterval g).toLp
      (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ) * g (2 * Real.pi * t - Real.pi))
    have hae_F := Measure.ae_smul_measure ((memLp_piToUnitInterval g).coeFn_toLp)
      (ENNReal.ofReal (2 * Real.pi))
    have hpull := measurePreserving_affine_iccPi_to_ioo01.quasiMeasurePreserving.ae_eq_comp hae_F
    have hsqrt0 : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [Lp.ext_iff]
    filter_upwards [(memLp_unitIntervalToPi F).coeFn_toLp, hpull] with s hinv hp
    dsimp only [Function.comp_apply] at hp
    rw [hinv, hp,
      show 2 * Real.pi * ((s + Real.pi) / (2 * Real.pi)) - Real.pi = s by
        field_simp [Real.pi_ne_zero]; ring,
      inv_mul_cancel_left₀ hsqrt0]
  right_inv f := by
    let G := (memLp_unitIntervalToPi f).toLp
      (fun s : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * f ((s + Real.pi) / (2 * Real.pi)))
    have hae_G := Measure.ae_smul_measure ((memLp_unitIntervalToPi f).coeFn_toLp)
      (ENNReal.ofReal (2 * Real.pi)⁻¹)
    have hpull := measurePreserving_affine_ioo01_to_iccPi.quasiMeasurePreserving.ae_eq_comp hae_G
    have hsqrt0 : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [Lp.ext_iff]
    filter_upwards [(memLp_piToUnitInterval G).coeFn_toLp, hpull] with t hto hp
    dsimp only [Function.comp_apply] at hp
    rw [hto, hp,
      show (2 * Real.pi * t - Real.pi + Real.pi) / (2 * Real.pi) = t by
        field_simp [Real.pi_ne_zero]; ring,
      mul_inv_cancel_left₀ hsqrt0]
  norm_map' := norm_toLp_piToUnitInterval

/-- Inverse affine unitary equivalence `L²((0, 1), ℂ) ≃ₗᵢ[ℂ] L²([-π, π], ℂ)` sending
`f` to `s ↦ (√(2π))⁻¹ · f((s + π) / (2π))`. -/
def unitIntervalToPiIso :
    Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
  piToUnitIntervalIso.symm

/-- Almost-everywhere evaluation of `piToUnitIntervalIso g` on `(0, 1)`. -/
theorem coeFn_piToUnitIntervalIso
    (g : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))) :
    (piToUnitIntervalIso g : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ) * g (2 * Real.pi * t - Real.pi) :=
  (memLp_piToUnitInterval g).coeFn_toLp

/-- Almost-everywhere evaluation of `unitIntervalToPiIso f` on `[-π, π]`. -/
theorem coeFn_unitIntervalToPiIso
    (f : Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    (unitIntervalToPiIso f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)]
      fun s : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * f ((s + Real.pi) / (2 * Real.pi)) :=
  (memLp_unitIntervalToPi f).coeFn_toLp

/-- Action of `piToUnitIntervalIso` on a complex exponential `expIccPiLp μ`:
`piToUnitIntervalIso (expIccPiLp μ) = (√(2π) · e^{-i μ π}) • expUnitLp (2π μ)`. -/
theorem piToUnitIntervalIso_expIccPiLp (μ : ℝ) :
    piToUnitIntervalIso (expIccPiLp μ) =
      ((Real.sqrt (2 * Real.pi) : ℂ) *
        Complex.exp (-Complex.I * (μ : ℂ) * (Real.pi : ℂ))) •
      expUnitLp (2 * Real.pi * μ) := by
  have hae_exp := Measure.ae_smul_measure (coeFn_expIccPiLp μ) (ENNReal.ofReal (2 * Real.pi)⁻¹)
  have hpull := measurePreserving_affine_ioo01_to_iccPi.quasiMeasurePreserving.ae_eq_comp hae_exp
  rw [Lp.ext_iff]
  filter_upwards [coeFn_piToUnitIntervalIso (expIccPiLp μ), hpull,
    Lp.coeFn_smul ((Real.sqrt (2 * Real.pi) : ℂ) *
      Complex.exp (-Complex.I * (μ : ℂ) * (Real.pi : ℂ))) (expUnitLp (2 * Real.pi * μ)),
    coeFn_expUnitLp (2 * Real.pi * μ)] with t hto hp hsm hu
  dsimp only [Function.comp_apply] at hp
  rw [hto, hp, hsm, Pi.smul_apply, hu, smul_eq_mul, mul_assoc (Real.sqrt (2 * Real.pi) : ℂ),
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Action of `unitIntervalToPiIso` on a complex exponential `expUnitLp ξ`. -/
theorem unitIntervalToPiIso_expUnitLp (ξ : ℝ) :
    unitIntervalToPiIso (expUnitLp ξ) =
      (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        Complex.exp (Complex.I * ((ξ / (2 * Real.pi) : ℝ) : ℂ) * (Real.pi : ℂ))) •
      expIccPiLp (ξ / (2 * Real.pi)) := by
  apply piToUnitIntervalIso.injective
  rw [show piToUnitIntervalIso (unitIntervalToPiIso (expUnitLp ξ)) = expUnitLp ξ from
      piToUnitIntervalIso.apply_symm_apply _,
    map_smul, piToUnitIntervalIso_expIccPiLp,
    show 2 * Real.pi * (ξ / (2 * Real.pi)) = ξ by field_simp [Real.pi_ne_zero],
    smul_smul]
  have hsqrt0 : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hunit : (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      Complex.exp (Complex.I * ((ξ / (2 * Real.pi) : ℝ) : ℂ) * (Real.pi : ℂ))) *
      ((Real.sqrt (2 * Real.pi) : ℂ) *
        Complex.exp (-Complex.I * ((ξ / (2 * Real.pi) : ℝ) : ℂ) * (Real.pi : ℂ))) = 1 := by
    rw [show (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
          Complex.exp (Complex.I * ((ξ / (2 * Real.pi) : ℝ) : ℂ) * (Real.pi : ℂ)) *
          ((Real.sqrt (2 * Real.pi) : ℂ) *
            Complex.exp (-Complex.I * ((ξ / (2 * Real.pi) : ℝ) : ℂ) * (Real.pi : ℂ))) =
        ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (Real.sqrt (2 * Real.pi) : ℂ)) *
          (Complex.exp (Complex.I * ((ξ / (2 * Real.pi) : ℝ) : ℂ) * (Real.pi : ℂ)) *
            Complex.exp (-Complex.I * ((ξ / (2 * Real.pi) : ℝ) : ℂ) * (Real.pi : ℂ))) by ring,
      inv_mul_cancel₀ hsqrt0, one_mul, ← Complex.exp_add,
      show Complex.I * ((ξ / (2 * Real.pi) : ℝ) : ℂ) * (Real.pi : ℂ) +
        -Complex.I * ((ξ / (2 * Real.pi) : ℝ) : ℂ) * (Real.pi : ℂ) = 0 by ring,
      Complex.exp_zero]
  rw [hunit, one_smul]

private lemma isRieszBasis_smul_of_norm_eq {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v : ι → H} {α : ι → ℂ} {r A B : ℝ} (hr : 0 < r)
    (hα : ∀ i, ‖α i‖ = r) (hb : InnerProductSpace.IsRieszBasis ℂ v A B) :
    InnerProductSpace.IsRieszBasis ℂ (fun i ↦ α i • v i) (r ^ 2 * A) (r ^ 2 * B) := by
  rw [InnerProductSpace.isRieszBasis_iff] at hb ⊢
  obtain ⟨hseq, hdense⟩ := hb
  rw [InnerProductSpace.isRieszSequence_iff_finset] at hseq ⊢
  obtain ⟨hA, hAB, hfin⟩ := hseq
  refine ⟨⟨mul_pos (sq_pos_of_pos hr) hA,
    mul_le_mul_of_nonneg_left hAB (sq_nonneg r), fun s c ↦ ?_⟩, ?_⟩
  · have hsum_vec : ∑ i ∈ s, c i • (α i • v i) = ∑ i ∈ s, (c i * α i) • v i :=
      Finset.sum_congr rfl fun i _ ↦ smul_smul (c i) (α i) (v i)
    have hsum_norm : ∑ i ∈ s, ‖c i * α i‖ ^ 2 = r ^ 2 * ∑ i ∈ s, ‖c i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_mul, hα i, mul_pow, mul_comm]
    obtain ⟨hlow, hup⟩ := hfin s (fun i ↦ c i * α i)
    rw [← hsum_vec, hsum_norm] at hlow hup
    exact ⟨by linarith, by linarith⟩
  · refine hdense.mono ?_
    change (Submodule.span ℂ (Set.range v) : Set H) ⊆
      (Submodule.span ℂ (Set.range fun i ↦ α i • v i) : Set H)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hα0 : α i ≠ 0 := fun h0 ↦ hr.ne' (by simpa [h0] using (hα i).symm)
    have hv : v i = (α i)⁻¹ • (α i • v i) := by rw [smul_smul, inv_mul_cancel₀ hα0, one_smul]
    rw [hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Transfer of exponential Riesz bases from `L²([-π, π], ℂ)` to `L²(0, 1)`**:
if `{expIccPiLp (μ j)}` is an `(A, B)`-Riesz basis of `L²([-π, π], ℂ)`, then
`{expUnitLp (2π μ j)}` is a `((2π)⁻¹ A, (2π)⁻¹ B)`-Riesz basis of `L²(0, 1)`. -/
theorem isRieszBasis_expUnitLp_of_isRieszBasis_expIccPiLp {ι : Type*} {μ : ι → ℝ} {A B : ℝ}
    (hb : InnerProductSpace.IsRieszBasis ℂ (fun j ↦ expIccPiLp (μ j)) A B) :
    InnerProductSpace.IsRieszBasis ℂ (fun j ↦ expUnitLp (2 * Real.pi * μ j))
      ((2 * Real.pi)⁻¹ * A) ((2 * Real.pi)⁻¹ * B) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmap : InnerProductSpace.IsRieszBasis ℂ
      (fun j ↦ piToUnitIntervalIso (expIccPiLp (μ j))) A B :=
    (InnerProductSpace.isRieszBasis_map_linearIsometryEquiv_iff piToUnitIntervalIso).mpr hb
  let α : ι → ℂ := fun j ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
    Complex.exp (Complex.I * (μ j : ℂ) * (Real.pi : ℂ))
  have hα_norm : ∀ j, ‖α j‖ = (Real.sqrt (2 * Real.pi))⁻¹ := fun j ↦ by
    simp only [α, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_exp_I_mul_ofReal_mul, mul_one]
  have hscaled := isRieszBasis_smul_of_norm_eq
    (inv_pos.mpr (Real.sqrt_pos.mpr h2pi)) hα_norm hmap
  have hvec : (fun j ↦ α j • piToUnitIntervalIso (expIccPiLp (μ j))) =
      fun j ↦ expUnitLp (2 * Real.pi * μ j) := by
    funext j
    rw [piToUnitIntervalIso_expIccPiLp, smul_smul]
    have hsqrt0 : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h2pi).ne'
    have hprod : α j * ((Real.sqrt (2 * Real.pi) : ℂ) *
        Complex.exp (-Complex.I * (μ j : ℂ) * (Real.pi : ℂ))) = 1 := by
      simp only [α]
      rw [show (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
          Complex.exp (Complex.I * (μ j : ℂ) * (Real.pi : ℂ)) *
          ((Real.sqrt (2 * Real.pi) : ℂ) *
            Complex.exp (-Complex.I * (μ j : ℂ) * (Real.pi : ℂ))) =
        ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (Real.sqrt (2 * Real.pi) : ℂ)) *
          (Complex.exp (Complex.I * (μ j : ℂ) * (Real.pi : ℂ)) *
            Complex.exp (-Complex.I * (μ j : ℂ) * (Real.pi : ℂ))) by ring,
        inv_mul_cancel₀ hsqrt0, one_mul, ← Complex.exp_add,
        show Complex.I * (μ j : ℂ) * (Real.pi : ℂ) +
          -Complex.I * (μ j : ℂ) * (Real.pi : ℂ) = 0 by ring,
        Complex.exp_zero]
    rw [hprod, one_smul]
  have hsq : ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2 = (2 * Real.pi)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt h2pi.le]
  rwa [hvec, hsq] at hscaled

/-- **Kadec's `1 / 4`-theorem on `L²(0, 1)`**: if `μ : ℤ → ℝ` satisfies `|μ n - n| ≤ δ < 1 / 4`
for all `n : ℤ`, then `{expUnitLp (2π μ n)}` is a Riesz basis of `L²(0, 1)` with bounds
`(cos(δπ) - sin(δπ))²` and `(2 - cos(δπ) + sin(δπ))²`. -/
theorem isRieszBasis_expUnitLp_kadec_quarter {μ : ℤ → ℝ} {δ : ℝ} (hδ : δ < 1 / 4)
    (hμ : ∀ n : ℤ, |μ n - (n : ℝ)| ≤ δ) :
    InnerProductSpace.IsRieszBasis ℂ (fun n : ℤ ↦ expUnitLp (2 * Real.pi * μ n))
      ((Real.cos (δ * Real.pi) - Real.sin (δ * Real.pi)) ^ 2)
      ((2 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi)) ^ 2) := by
  have h := isRieszBasis_expUnitLp_of_isRieszBasis_expIccPiLp (isRieszBasis_kadec_quarter hδ hμ)
  have h2pi0 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rwa [inv_mul_cancel_left₀ h2pi0, inv_mul_cancel_left₀ h2pi0] at h

/-- Explicit nonharmonic Kadec frequency sequence `λ_n = 2π (n + 1/8 · δ_{n,0})` on `(0, 1)`. -/
def kadecUnitFreqSeq (n : ℤ) : ℝ :=
  2 * Real.pi * ((n : ℝ) + if n = 0 then (1 / 8 : ℝ) else 0)

/-- Definitional equation for `Fourier.kadecUnitFreqSeq`. -/
theorem kadecUnitFreqSeq_def (n : ℤ) :
    kadecUnitFreqSeq n = 2 * Real.pi * ((n : ℝ) + if n = 0 then (1 / 8 : ℝ) else 0) := by
  rfl

/-- Evaluation of `kadecUnitFreqSeq` at `0`: `kadecUnitFreqSeq 0 = π / 4`. -/
@[simp, grind =]
theorem kadecUnitFreqSeq_zero : kadecUnitFreqSeq 0 = Real.pi / 4 := by
  rw [kadecUnitFreqSeq_def]
  simp only [↓reduceIte, Int.cast_zero, zero_add]
  ring

/-- For `n ≠ 0`, `kadecUnitFreqSeq n = 2π n`. -/
theorem kadecUnitFreqSeq_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    kadecUnitFreqSeq n = 2 * Real.pi * (n : ℝ) := by
  simp [kadecUnitFreqSeq_def, hn]

/-- Nonvanishing `kadecUnitFreqSeq 0 ≠ 0`, witnessing a genuine perturbation of the zero mode. -/
theorem kadecUnitFreqSeq_zero_ne_zero : kadecUnitFreqSeq 0 ≠ 0 := by
  rw [kadecUnitFreqSeq_zero]
  positivity

/-- `kadecUnitFreqSeq` is genuinely nonharmonic (`kadecUnitFreqSeq ≠ fun n ↦ 2π n`). -/
theorem kadecUnitFreqSeq_ne_harmonic :
    kadecUnitFreqSeq ≠ fun n : ℤ ↦ 2 * Real.pi * (n : ℝ) := fun h ↦
  kadecUnitFreqSeq_zero_ne_zero (by simpa using congrFun h 0)

/-- `{expUnitLp (kadecUnitFreqSeq n) : n ∈ ℤ}` forms a Riesz basis of `L²(0, 1)` with explicit
Kadec bounds at displacement `δ = 1 / 8`. -/
theorem isRieszBasis_expUnitLp_kadecUnitFreqSeq :
    InnerProductSpace.IsRieszBasis ℂ (fun n : ℤ ↦ expUnitLp (kadecUnitFreqSeq n))
      ((Real.cos ((1 / 8 : ℝ) * Real.pi) - Real.sin ((1 / 8 : ℝ) * Real.pi)) ^ 2)
      ((2 - Real.cos ((1 / 8 : ℝ) * Real.pi) + Real.sin ((1 / 8 : ℝ) * Real.pi)) ^ 2) :=
  isRieszBasis_expUnitLp_kadec_quarter (μ := fun n : ℤ ↦ (n : ℝ) + if n = 0 then 1 / 8 else 0)
    (by norm_num) fun n ↦ by
      simp only [add_sub_cancel_left]
      split_ifs <;> norm_num

/-- Non-vacuity witness on `L²(0, 1)`: the nonharmonic exponential sequence
`{expUnitLp (kadecUnitFreqSeq n) : n ∈ ℤ}` is a Riesz basis of `L²(0, 1)`. -/
theorem exists_rieszBasis_expUnitLp_kadecUnitFreqSeq :
    ∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ
      (fun n : ℤ ↦ expUnitLp (kadecUnitFreqSeq n)) A B :=
  ⟨_, _, isRieszBasis_expUnitLp_kadecUnitFreqSeq⟩

end KadecUnitInterval

end Fourier

end Papers.arxiv_2406_14260
