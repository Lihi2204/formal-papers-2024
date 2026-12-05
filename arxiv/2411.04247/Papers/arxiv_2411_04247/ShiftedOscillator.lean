module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagarello, Sergiusz Kuzel, "On
   Positive Vectors in Indefinite Inner Product Spaces", arXiv:2411.04247,
   https://arxiv.org/abs/2411.04247. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_04247/README.md.
-/

public import Papers.arxiv_2411_04247.Defs
public import Papers.arxiv_2411_04247.PositiveOperators
public import Papers.arxiv_2411_04247.ExamplesSchwartz
public import Papers.arxiv_2411_04247.ExamplesOscillator
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-!
# Complex-Shifted Hermite Functions and PT-Form (Section 4.3a)

Formalization of the analytic continuation, complex-shifted Hermite functions
`\phi_n(x) = f_n(x + i a)`, Cauchy-rectangle contour shift, span `\mathcal{H}`, and `\mathcal{PT}`
orthogonality `[\phi_n, \phi_m] = (-1)^n \delta_{nm}` in Subsection `\ref{4.3a}`
(`main.tex:1082-1093`) of Bagarello--Kużel, *"On Positive Vectors in Indefinite Inner Product
Spaces"* (`arXiv:2411.04247v1`), under standard Lean axioms.

## Main declarations

- `hermiteEntire`, `hermiteEntire_polyFactor`, `hermiteEntire_neg`,
  `hermiteEntire_oscillator`: analytic continuation of Hermite functions `f_n` to entire functions
  on `ℂ`.
- `modulateSchwartz`, `shiftedHermiteSchwartz`, `shiftedHermiteSchwartz_apply`,
  `shiftedHermiteSchwartz_oscillator`: complex-shifted Hermite functions `\phi_n(x) = f_n(x + ia)`
  in `𝓢(ℝ, ℂ)` solving `-\phi_n'' + (x^2 + 2iax)\phi_n = (2n + 1 + a^2)\phi_n`.
- `integral_poly_cexp_shift`, `integral_shiftedHermite_cexp_mul`: Cauchy-rectangle contour shift
  for polynomial times Gaussian integrands and shifted Hermite exponential integrals.
- `shiftedSpace`, `shiftedHermiteVec`, `shiftedSpace_eq_map_modulate`, `ptShiftedForm`,
  `ptShiftedForm_hermite`, `ptShiftedForm_isIndefinite`, `ptShiftedForm_isNondegenerate`: the span
  `\mathcal{H} = \mathrm{span}\{\phi_n\}` and `[\phi_n, \phi_m] = (-1)^n \delta_{nm}`.
-/

public section

noncomputable section

open Complex InnerProductSpace MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace SchwartzMap Topology Real

namespace Papers.arxiv_2411_04247

section EntireAndShiftedHermite

private noncomputable def hermitePolyFactorC (n : ℕ) : Polynomial ℂ :=
  Polynomial.C (((Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ : ℝ) : ℂ) *
    (TauCeti.hermiteDilated n).map (algebraMap ℝ ℂ)

private lemma hermitePolyFactorC_eval (n : ℕ) (x : ℝ) :
    (hermitePolyFactorC n).eval (x : ℂ) =
      (((TauCeti.hermiteDilated n).eval x /
        Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) : ℝ) : ℂ) := by
  have hev : ((TauCeti.hermiteDilated n).map (algebraMap ℝ ℂ)).eval (x : ℂ) =
      (((TauCeti.hermiteDilated n).eval x : ℝ) : ℂ) := by
    rw [Polynomial.eval_map]
    exact (Polynomial.hom_eval₂ (TauCeti.hermiteDilated n) (RingHom.id ℝ)
      (algebraMap ℝ ℂ) x).symm
  rw [hermitePolyFactorC, Polynomial.eval_mul, Polynomial.eval_C, hev]
  push_cast
  ring

private lemma hermitePolyFactorC_eval_conj (n : ℕ) (z : ℂ) :
    (hermitePolyFactorC n).eval (starRingEnd ℂ z) =
      starRingEnd ℂ ((hermitePolyFactorC n).eval z) := by
  have hev : ((TauCeti.hermiteDilated n).map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) =
      starRingEnd ℂ (((TauCeti.hermiteDilated n).map (algebraMap ℝ ℂ)).eval z) := by
    rw [Polynomial.eval_map, Polynomial.eval_map]
    have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
      ext r
      simp
    have hhom := Polynomial.hom_eval₂ (TauCeti.hermiteDilated n) (algebraMap ℝ ℂ)
      (starRingEnd ℂ) z
    rw [hcomp] at hhom
    exact hhom.symm
  rw [hermitePolyFactorC, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_C, hev, map_mul, Complex.conj_ofReal]

private lemma hermitePolyFactorC_natDegree (n : ℕ) : (hermitePolyFactorC n).natDegree = n := by
  have hc : (((Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero n))
  have hd : ((TauCeti.hermiteDilated n).map (algebraMap ℝ ℂ)).natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)),
      Polynomial.natDegree_eq_of_degree_eq_some (TauCeti.degree_hermiteDilated n)]
  rw [hermitePolyFactorC, Polynomial.natDegree_C_mul hc, hd]

private lemma hermitePolyFactorC_ne_zero (n : ℕ) : hermitePolyFactorC n ≠ 0 := by
  have hc : Polynomial.C (((Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ : ℝ) : ℂ) ≠
      0 :=
    Polynomial.C_ne_zero.mpr
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero (TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero n)))
  have hhd : (TauCeti.hermiteDilated n).map (algebraMap ℝ ℂ) ≠ 0 := by
    intro h0
    have hd := congrArg Polynomial.degree h0
    rw [Polynomial.degree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)),
      TauCeti.degree_hermiteDilated n, Polynomial.degree_zero] at hd
    cases hd
  exact mul_ne_zero hc hhd

/-- Entire extension `z ↦ f_n(z)` of the `n`-th normalized Hermite function to `ℂ`. -/
def hermiteEntire (n : ℕ) (z : ℂ) : ℂ :=
  (hermitePolyFactorC n).eval z * Complex.exp (-(z ^ 2 / 2))

private theorem hermiteEntire_def (n : ℕ) (z : ℂ) :
    hermiteEntire n z = (hermitePolyFactorC n).eval z * Complex.exp (-(z ^ 2 / 2)) := by
  rw [hermiteEntire]

theorem hermiteEntire_polyFactor (n : ℕ) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree = n ∧
      ∀ z : ℂ, hermiteEntire n z = P.eval z * Complex.exp (-(z ^ 2 / 2)) :=
  ⟨hermitePolyFactorC n, hermitePolyFactorC_ne_zero n, hermitePolyFactorC_natDegree n,
    hermiteEntire_def n⟩

theorem differentiable_hermiteEntire (n : ℕ) : Differentiable ℂ (hermiteEntire n) := by
  have hfun : hermiteEntire n =
      fun z : ℂ ↦ (hermitePolyFactorC n).eval z * Complex.exp (-(z ^ 2 / 2)) :=
    funext (hermiteEntire_def n)
  rw [hfun]
  exact (hermitePolyFactorC n).differentiable.mul
    ((((differentiable_id.pow 2).div_const 2).neg).cexp)

theorem hermiteEntire_ofReal (n : ℕ) (x : ℝ) :
    hermiteEntire n (x : ℂ) = hermiteSchwartzMapC n x := by
  rw [hermiteEntire_def, hermitePolyFactorC_eval, hermiteSchwartzMapC_apply,
    TauCeti.hermiteFunction_def, ← TauCeti.eval_hermiteDilated]
  have hexp : Complex.exp (-((x : ℂ) ^ 2 / 2)) = (Real.exp (-(x ^ 2 / 2)) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hexp]
  push_cast
  ring

theorem hermiteEntire_conj (n : ℕ) (z : ℂ) :
    hermiteEntire n (starRingEnd ℂ z) = starRingEnd ℂ (hermiteEntire n z) := by
  rw [hermiteEntire_def, hermiteEntire_def, hermitePolyFactorC_eval_conj, map_mul,
    ← Complex.exp_conj]
  congr 2
  simp [map_div₀, map_pow, map_ofNat]

private theorem analyticOnNhd_univ_eq_zero_of_ofReal {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hr : ∀ x : ℝ, f (x : ℂ) = 0) : ∀ z : ℂ, f z = 0 := by
  have ha : AnalyticOnNhd ℂ f Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hf
  have h0 : (0 : ℂ) ∈ closure ({z : ℂ | f z = 0} \ {(0 : ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((ε / 2 : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
    · exact hr (ε / 2)
    · simp [Complex.ofReal_eq_zero]; linarith
    · rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
  exact fun z ↦ ha.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_univ (Set.mem_univ 0)
    h0 (Set.mem_univ z)

theorem hermiteEntire_neg (n : ℕ) (z : ℂ) :
    hermiteEntire n (-z) = (-1 : ℂ) ^ n * hermiteEntire n z := by
  let g : ℂ → ℂ := fun w ↦ hermiteEntire n (-w) - (-1 : ℂ) ^ n * hermiteEntire n w
  have hg : Differentiable ℂ g :=
    ((differentiable_hermiteEntire n).comp differentiable_neg).sub
      ((differentiable_hermiteEntire n).const_mul _)
  have hreal : ∀ x : ℝ, g (x : ℂ) = 0 := fun x ↦ by
    change hermiteEntire n (-(x : ℂ)) - (-1 : ℂ) ^ n * hermiteEntire n (x : ℂ) = 0
    rw [← Complex.ofReal_neg, hermiteEntire_ofReal, hermiteEntire_ofReal, hermiteSchwartzMapC_neg,
      sub_self]
  exact sub_eq_zero.mp (analyticOnNhd_univ_eq_zero_of_ofReal hg hreal z)

theorem hermiteEntire_oscillator (n : ℕ) (z : ℂ) :
    -deriv (deriv (hermiteEntire n)) z + z ^ 2 * hermiteEntire n z =
      ((2 * n + 1 : ℝ) : ℂ) * hermiteEntire n z := by
  have hd1 := differentiable_hermiteEntire n
  have hd2 : Differentiable ℂ (deriv (hermiteEntire n)) := hd1.deriv
  let g : ℂ → ℂ := fun w ↦ -deriv (deriv (hermiteEntire n)) w +
    w ^ 2 * hermiteEntire n w - ((2 * n + 1 : ℝ) : ℂ) * hermiteEntire n w
  have hg : Differentiable ℂ g :=
    ((hd2.deriv.neg).add ((differentiable_id.pow 2).mul hd1)).sub (hd1.const_mul _)
  have hreal : ∀ x : ℝ, g (x : ℂ) = 0 := fun x ↦ by
    have hr1 : ∀ y : ℝ, deriv (hermiteEntire n) (y : ℂ) = deriv (hermiteSchwartzMapC n) y := by
      intro y
      have h1 : HasDerivAt (fun t : ℝ ↦ hermiteEntire n (t : ℂ))
          (deriv (hermiteEntire n) (y : ℂ)) y :=
        (hd1 (y : ℂ)).hasDerivAt.comp_ofReal
      have hfun : (fun t : ℝ ↦ hermiteEntire n (t : ℂ)) = fun t : ℝ ↦ hermiteSchwartzMapC n t :=
        funext (hermiteEntire_ofReal n)
      rw [hfun] at h1
      exact h1.deriv.symm
    have hr2 : deriv (deriv (hermiteEntire n)) (x : ℂ) =
        deriv (deriv (hermiteSchwartzMapC n)) x := by
      have h2 : HasDerivAt (fun y : ℝ ↦ deriv (hermiteEntire n) (y : ℂ))
          (deriv (deriv (hermiteEntire n)) (x : ℂ)) x :=
        (hd2 (x : ℂ)).hasDerivAt.comp_ofReal
      rw [show (fun y : ℝ ↦ deriv (hermiteEntire n) (y : ℂ)) =
          deriv (hermiteSchwartzMapC n) from funext hr1] at h2
      exact h2.deriv.symm
    change -deriv (deriv (hermiteEntire n)) (x : ℂ) +
        (x : ℂ) ^ 2 * hermiteEntire n (x : ℂ) -
        ((2 * n + 1 : ℝ) : ℂ) * hermiteEntire n (x : ℂ) = 0
    rw [hr2, hermiteEntire_ofReal]
    have hosc := hermiteSchwartzMapC_oscillator_pointwise n x
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_pow] at hosc ⊢
    exact sub_eq_zero.mpr hosc
  exact sub_eq_zero.mp (analyticOnNhd_univ_eq_zero_of_ofReal hg hreal z)

private noncomputable def gaussianSchwartz : 𝓢(ℝ, ℂ) :=
  ((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) • hermiteSchwartzMapC 0

@[simp]
private lemma gaussianSchwartz_apply (x : ℝ) :
    gaussianSchwartz x = Complex.exp (-(x ^ 2 / 2 : ℝ)) := by
  rw [gaussianSchwartz, smul_apply, smul_eq_mul, hermiteSchwartzMapC_apply,
    TauCeti.hermiteFunction_zero, ← Complex.ofReal_mul]
  have hpos : Real.sqrt (Real.sqrt Real.pi) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hpos, Complex.ofReal_exp]
  push_cast
  rfl

/-- Plane-wave modulation `(M_c f)(x) = exp (i * c * x) * f x` on `𝓢(ℝ, ℂ)`. -/
def modulateSchwartz (c : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ Complex.exp ((c : ℂ) * (x : ℂ) * Complex.I))

theorem modulateSchwartz_def (c : ℝ) :
    modulateSchwartz c =
      SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ Complex.exp ((c : ℂ) * (x : ℂ) * Complex.I)) := by
  rw [modulateSchwartz]

private lemma hasTemperateGrowth_exp_mul_I (c : ℝ) :
    Function.HasTemperateGrowth (fun x : ℝ ↦ Complex.exp ((c : ℂ) * (x : ℂ) * Complex.I)) := by
  have hlin : Function.HasTemperateGrowth (fun x : ℝ ↦ c * x) :=
    (Function.HasTemperateGrowth.const c).mul Function.HasTemperateGrowth.id'
  have hcomp := Complex.hasTemperateGrowth_exp_mul_I.comp hlin
  convert hcomp using 1
  ext x
  simp only [Function.comp_apply, Complex.ofReal_mul, mul_assoc]

@[simp]
theorem modulateSchwartz_apply (c : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    modulateSchwartz c f x = Complex.exp ((c : ℂ) * (x : ℂ) * Complex.I) * f x := by
  rw [modulateSchwartz_def, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_exp_mul_I c),
    smul_eq_mul]

@[simp]
theorem modulateSchwartz_zero :
    modulateSchwartz 0 = ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  ext f x
  simp

theorem modulateSchwartz_add (c₁ c₂ : ℝ) :
    modulateSchwartz (c₁ + c₂) = (modulateSchwartz c₁).comp (modulateSchwartz c₂) := by
  ext f x
  simp only [ContinuousLinearMap.comp_apply, modulateSchwartz_apply, Complex.ofReal_add, add_mul,
    Complex.exp_add, mul_assoc]

private lemma hasTemperateGrowth_poly_eval (P : Polynomial ℂ) :
    Function.HasTemperateGrowth (fun x : ℝ ↦ P.eval (x : ℂ)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    convert hP.add hQ using 1
    ext x
    simp
  | monomial n c =>
    have hm : Function.HasTemperateGrowth
        ((fun _ : ℝ ↦ c) * (fun x : ℝ ↦ (x : ℂ)) ^ n) :=
      (Function.HasTemperateGrowth.const c).mul (Complex.hasTemperateGrowth_ofReal.pow n)
    convert hm using 1
    ext x
    simp

private noncomputable def shiftedPolyFactorC (a : ℝ) (n : ℕ) : Polynomial ℂ :=
  Polynomial.C (Complex.exp ((a ^ 2 / 2 : ℝ) : ℂ)) *
    (hermitePolyFactorC n).comp (Polynomial.X + Polynomial.C ((a : ℂ) * Complex.I))

private lemma shiftedPolyFactorC_natDegree (a : ℝ) (n : ℕ) :
    (shiftedPolyFactorC a n).natDegree = n := by
  have hc : Complex.exp ((a ^ 2 / 2 : ℝ) : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hlin : (Polynomial.X + Polynomial.C ((a : ℂ) * Complex.I)).natDegree = 1 := by
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_X]
  rw [shiftedPolyFactorC, Polynomial.natDegree_C_mul hc, Polynomial.natDegree_comp, hlin, mul_one,
    hermitePolyFactorC_natDegree]

private lemma shiftedPolyFactorC_ne_zero (a : ℝ) (n : ℕ) : shiftedPolyFactorC a n ≠ 0 := by
  have hcomp :
      (hermitePolyFactorC n).comp (Polynomial.X + Polynomial.C ((a : ℂ) * Complex.I)) ≠ 0 := by
    intro h0
    have hcomp2 := congrArg (·.comp (Polynomial.X - Polynomial.C ((a : ℂ) * Complex.I))) h0
    rw [Polynomial.zero_comp, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X] at hcomp2
    exact hermitePolyFactorC_ne_zero n hcomp2
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Complex.exp_ne_zero _)) hcomp

private lemma poly_mem_span_shiftedPolyFactorC (a : ℝ) :
    ∀ d : ℕ, ∀ P : Polynomial ℂ, P.natDegree ≤ d →
      P ∈ Submodule.span ℂ (Set.range (shiftedPolyFactorC a)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro P hdeg
    by_cases hP0 : P = 0
    · subst hP0; exact Submodule.zero_mem _
    · set n := P.natDegree
      have hQn_deg : (shiftedPolyFactorC a n).degree = P.degree := by
        rw [Polynomial.degree_eq_natDegree (shiftedPolyFactorC_ne_zero a n),
          Polynomial.degree_eq_natDegree hP0, shiftedPolyFactorC_natDegree a n]
      let c : ℂ := P.leadingCoeff / (shiftedPolyFactorC a n).leadingCoeff
      have hQlc : (shiftedPolyFactorC a n).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (shiftedPolyFactorC_ne_zero a n)
      have hcne : c ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP0) hQlc
      let Q : Polynomial ℂ := c • shiftedPolyFactorC a n
      have hQ_deg : Q.degree = P.degree := by
        rw [show Q = c • shiftedPolyFactorC a n from rfl, Polynomial.smul_eq_C_mul,
          Polynomial.degree_C_mul hcne, hQn_deg]
      have hQ_lc : Q.leadingCoeff = P.leadingCoeff := by
        rw [show Q = c • shiftedPolyFactorC a n from rfl, Polynomial.smul_eq_C_mul,
          Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, div_mul_cancel₀ _ hQlc]
      have hsub_lt : (P - Q).degree < P.degree :=
        Polynomial.degree_sub_lt_left hQ_deg.symm hP0 hQ_lc.symm
      have hsub_mem : P - Q ∈ Submodule.span ℂ (Set.range (shiftedPolyFactorC a)) := by
        by_cases hsub0 : P - Q = 0
        · rw [hsub0]; exact Submodule.zero_mem _
        · have hsub_nat : (P - Q).natDegree < n := by
            rw [Polynomial.degree_eq_natDegree hsub0, Polynomial.degree_eq_natDegree hP0] at hsub_lt
            exact Nat.cast_lt.mp hsub_lt
          exact ih (P - Q).natDegree (lt_of_lt_of_le hsub_nat hdeg) (P - Q) le_rfl
      have hQ_mem : Q ∈ Submodule.span ℂ (Set.range (shiftedPolyFactorC a)) :=
        Submodule.smul_mem _ c (Submodule.subset_span ⟨n, rfl⟩)
      simpa only [sub_add_cancel] using Submodule.add_mem _ hsub_mem hQ_mem

private noncomputable def shiftedPolySchwartz (a : ℝ) (n : ℕ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (shiftedPolyFactorC a n).eval (x : ℂ)) gaussianSchwartz

private lemma shiftedPolySchwartz_apply (a : ℝ) (n : ℕ) (x : ℝ) :
    shiftedPolySchwartz a n x =
      (shiftedPolyFactorC a n).eval (x : ℂ) * Complex.exp (-(x ^ 2 / 2 : ℝ)) := by
  rw [shiftedPolySchwartz,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_poly_eval _), smul_eq_mul,
    gaussianSchwartz_apply]

/-- The complex-shifted Hermite function `\phi_n(x) = f_n(x + i a)` as a Schwartz function
in `𝓢(ℝ, ℂ)` (`\label{4.3a}`, `main.tex:1084-1086`). -/
def shiftedHermiteSchwartz (a : ℝ) (n : ℕ) : 𝓢(ℝ, ℂ) :=
  modulateSchwartz (-a) (shiftedPolySchwartz a n)

private theorem shiftedHermiteSchwartz_def (a : ℝ) (n : ℕ) :
    shiftedHermiteSchwartz a n = modulateSchwartz (-a) (shiftedPolySchwartz a n) := by
  rw [shiftedHermiteSchwartz]

@[simp]
theorem shiftedHermiteSchwartz_apply (a : ℝ) (n : ℕ) (x : ℝ) :
    shiftedHermiteSchwartz a n x = hermiteEntire n ((x : ℂ) + (a : ℂ) * Complex.I) := by
  rw [shiftedHermiteSchwartz_def, modulateSchwartz_apply, shiftedPolySchwartz_apply,
    shiftedPolyFactorC, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, hermiteEntire_def]
  have hexp :
      Complex.exp (((-a : ℝ) : ℂ) * (x : ℂ) * Complex.I) *
          (Complex.exp ((a ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (-(x ^ 2 / 2 : ℝ))) =
        Complex.exp (-(((x : ℂ) + (a : ℂ) * Complex.I) ^ 2 / 2)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  calc
    Complex.exp (((-a : ℝ) : ℂ) * (x : ℂ) * Complex.I) *
        (Complex.exp ((a ^ 2 / 2 : ℝ) : ℂ) *
            (hermitePolyFactorC n).eval ((x : ℂ) + (a : ℂ) * Complex.I) *
          Complex.exp (-(x ^ 2 / 2 : ℝ))) =
        (hermitePolyFactorC n).eval ((x : ℂ) + (a : ℂ) * Complex.I) *
          (Complex.exp (((-a : ℝ) : ℂ) * (x : ℂ) * Complex.I) *
            (Complex.exp ((a ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (-(x ^ 2 / 2 : ℝ)))) := by ring
    _ = (hermitePolyFactorC n).eval ((x : ℂ) + (a : ℂ) * Complex.I) *
          Complex.exp (-(((x : ℂ) + (a : ℂ) * Complex.I) ^ 2 / 2)) := by rw [hexp]

@[simp]
theorem shiftedHermiteSchwartz_zero (n : ℕ) :
    shiftedHermiteSchwartz 0 n = hermiteSchwartzMapC n := by
  ext x
  simp [hermiteEntire_ofReal]

/-- Shifted harmonic oscillator differential eigen-equation (`main.tex:1127-1129`):
`-\phi_n''(x) + (x^2 + 2iax)\phi_n(x) = (2n + 1 + a^2)\phi_n(x)`. -/
theorem shiftedHermiteSchwartz_oscillator (a : ℝ) (n : ℕ) (x : ℝ) :
    -deriv (deriv (shiftedHermiteSchwartz a n)) x +
        ((x : ℂ) ^ 2 + 2 * Complex.I * (a : ℂ) * (x : ℂ)) * shiftedHermiteSchwartz a n x =
      ((2 * n + 1 + a ^ 2 : ℝ) : ℂ) * shiftedHermiteSchwartz a n x := by
  have hd1 := differentiable_hermiteEntire n
  have hd2 : Differentiable ℂ (deriv (hermiteEntire n)) := hd1.deriv
  have hshift1 : ∀ y : ℝ, deriv (shiftedHermiteSchwartz a n) y =
      deriv (hermiteEntire n) ((y : ℂ) + (a : ℂ) * Complex.I) := fun y ↦ by
    have harg : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (a : ℂ) * Complex.I) 1 y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).add_const ((a : ℂ) * Complex.I)
    have hcomp := (hd1 ((y : ℂ) + (a : ℂ) * Complex.I)).hasDerivAt.scomp y harg
    have hfun : (hermiteEntire n ∘ fun t : ℝ ↦ (t : ℂ) + (a : ℂ) * Complex.I) =
        shiftedHermiteSchwartz a n :=
      funext fun t ↦ (shiftedHermiteSchwartz_apply a n t).symm
    rw [hfun] at hcomp
    simpa only [smul_eq_mul, one_mul] using hcomp.deriv
  have hshift2 : deriv (deriv (shiftedHermiteSchwartz a n)) x =
      deriv (deriv (hermiteEntire n)) ((x : ℂ) + (a : ℂ) * Complex.I) := by
    have harg : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (a : ℂ) * Complex.I) 1 x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((a : ℂ) * Complex.I)
    have hcomp := (hd2 ((x : ℂ) + (a : ℂ) * Complex.I)).hasDerivAt.scomp x harg
    have hfun : (deriv (hermiteEntire n) ∘ fun t : ℝ ↦ (t : ℂ) + (a : ℂ) * Complex.I) =
        deriv (shiftedHermiteSchwartz a n) := funext fun t ↦ (hshift1 t).symm
    rw [hfun] at hcomp
    simpa only [smul_eq_mul, one_mul] using hcomp.deriv
  rw [hshift2, shiftedHermiteSchwartz_apply]
  have hosc := hermiteEntire_oscillator n ((x : ℂ) + (a : ℂ) * Complex.I)
  have hsq : ((x : ℂ) + (a : ℂ) * Complex.I) ^ 2 =
      ((x : ℂ) ^ 2 + 2 * Complex.I * (a : ℂ) * (x : ℂ)) - ((a ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hsq] at hosc
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_pow] at hosc ⊢
  linear_combination hosc

end EntireAndShiftedHermite

section ContourShiftAndForm

private lemma norm_poly_le_const_mul_one_add_pow (P : Polynomial ℂ) :
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ z : ℂ, ‖P.eval z‖ ≤ C * (1 + ‖z‖) ^ d := by
  refine ⟨∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖, P.natDegree,
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun z ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc
    ‖∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * z ^ k‖
        ≤ ∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k * z ^ k‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖ * ‖z‖ ^ k := by
        simp only [norm_mul, norm_pow]
    _ ≤ ∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖ * (1 + ‖z‖) ^ P.natDegree := by
        refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hk' : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        calc
          ‖z‖ ^ k ≤ (1 + ‖z‖) ^ k :=
            pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg z]) k
          _ ≤ (1 + ‖z‖) ^ P.natDegree :=
            pow_le_pow_right₀ (by linarith [norm_nonneg z]) hk'
    _ = (∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖) * (1 + ‖z‖) ^ P.natDegree :=
        (Finset.sum_mul _ _ _).symm

private lemma norm_cexp_poly_shift_le (P : Polynomial ℂ) {b : ℂ} (hb : 0 < b.re) (w : ℂ)
    (M : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ, |y| ≤ M →
      ‖P.eval ((x : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (-b * ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 +
            w * ((x : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        K * Real.exp (-(b.re / 4) * x ^ 2) := by
  obtain ⟨C, d, hC, hP⟩ := norm_poly_le_const_mul_one_add_pow P
  let A₁ : ℝ := 2 * |b.im| * |M| + ‖w‖
  let A₀ : ℝ := |b.re| * M ^ 2 + ‖w‖ * |M|
  let B₀ : ℝ := A₁ ^ 2 / (2 * b.re) + A₀
  have hexp_bnd : ∀ x y : ℝ, |y| ≤ M →
      ‖Complex.exp (-b * ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 +
          w * ((x : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        Real.exp B₀ * Real.exp (-(b.re / 2) * x ^ 2) := fun x y hy ↦ by
    have hM0 : 0 ≤ M := (abs_nonneg y).trans hy
    have hysq : y ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs y]
      exact (sq_le_sq₀ (abs_nonneg y) hM0).mpr hy
    have hre1 : (-b * ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2).re =
        -(b.re * x ^ 2 - 2 * b.im * x * y - b.re * y ^ 2) := by
      simp only [neg_mul, Complex.neg_re, sq, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hre2 : (w * ((x : ℂ) + (y : ℂ) * Complex.I)).re ≤
        ‖w‖ * |x| + ‖w‖ * |M| := by
      have hle : (w * ((x : ℂ) + (y : ℂ) * Complex.I)).re ≤
          ‖w * ((x : ℂ) + (y : ℂ) * Complex.I)‖ := Complex.re_le_norm _
      have htri : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ |x| + |M| := by
        calc
          ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ :=
            norm_add_le _ _
          _ = |x| + |y| := by simp [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ |x| + |M| := by linarith [abs_of_nonneg hM0]
      calc
        (w * ((x : ℂ) + (y : ℂ) * Complex.I)).re
            ≤ ‖w‖ * ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := hle.trans (by rw [norm_mul])
        _ ≤ ‖w‖ * (|x| + |M|) := mul_le_mul_of_nonneg_left htri (norm_nonneg w)
        _ = ‖w‖ * |x| + ‖w‖ * |M| := by ring
    have hquad : 2 * b.im * x * y ≤ 2 * |b.im| * |M| * |x| := by
      calc
        2 * b.im * x * y ≤ |2 * b.im * x * y| := le_abs_self _
        _ = 2 * |b.im| * |y| * |x| := by simp [abs_mul]; ring
        _ ≤ 2 * |b.im| * |M| * |x| := by
            have hy' : |y| ≤ |M| := by rwa [abs_of_nonneg hM0]
            gcongr
    have hcomp : A₁ * |x| ≤ (b.re / 2) * x ^ 2 + A₁ ^ 2 / (2 * b.re) := by
      have hsq_nonneg : 0 ≤ (Real.sqrt (b.re / 2) * |x| - A₁ / (2 * Real.sqrt (b.re / 2))) ^ 2 :=
        sq_nonneg _
      have hs : Real.sqrt (b.re / 2) ^ 2 = b.re / 2 := Real.sq_sqrt (by linarith)
      have hsne : Real.sqrt (b.re / 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have hmid :
          2 * (Real.sqrt (b.re / 2) * |x|) * (A₁ / (2 * Real.sqrt (b.re / 2))) = A₁ * |x| := by
        field_simp [hsne]
      nlinarith [sq_abs x,
        show (A₁ / (2 * Real.sqrt (b.re / 2))) ^ 2 = A₁ ^ 2 / (2 * b.re) by
          rw [div_pow, mul_pow, hs]; ring]
    rw [Complex.norm_exp, Complex.add_re, hre1, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hby : b.re * y ^ 2 ≤ |b.re| * M ^ 2 :=
      mul_le_mul (le_abs_self b.re) hysq (sq_nonneg y) (abs_nonneg b.re)
    linarith
  have hpoly_exp : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ x : ℝ,
      C * (1 + |x| + |M|) ^ d * Real.exp (-(b.re / 4) * x ^ 2) ≤ K₁ := by
    let F : ℝ → ℝ := fun x ↦ C * (1 + |x| + |M|) ^ d * Real.exp (-(b.re / 4) * x ^ 2)
    have hcont : Continuous F := by fun_prop
    have htend : Tendsto F (cocompact ℝ) (𝓝 0) := by
      have hsub : ∀ x : ℝ, ‖F x‖ ≤
          C * ((2 * (1 + |M|)) ^ d * (Real.exp (-(b.re / 4) * x ^ 2)) +
            2 ^ d * (|x| ^ d * Real.exp (-(b.re / 4) * x ^ 2))) := fun x ↦ by
        have h1 : (1 + |x| + |M|) ^ d ≤ 2 ^ d * (1 + |M|) ^ d + 2 ^ d * |x| ^ d := by
          have hmax : (1 + |M|) + |x| ≤ 2 * max (1 + |M|) |x| := by
            linarith [le_max_left (1 + |M|) |x|, le_max_right (1 + |M|) |x|]
          calc
            (1 + |x| + |M|) ^ d = ((1 + |M|) + |x|) ^ d := by ring_nf
            _ ≤ (2 * max (1 + |M|) |x|) ^ d := pow_le_pow_left₀ (by positivity) hmax d
            _ = 2 ^ d * max (1 + |M|) |x| ^ d := by rw [mul_pow]
            _ ≤ 2 ^ d * ((1 + |M|) ^ d + |x| ^ d) := by
                gcongr
                rcases max_choice (1 + |M|) |x| with hm | hm
                · rw [hm]; linarith [pow_nonneg (abs_nonneg x) d]
                · rw [hm]; linarith [pow_nonneg (by positivity : 0 ≤ 1 + |M|) d]
            _ = 2 ^ d * (1 + |M|) ^ d + 2 ^ d * |x| ^ d := by ring
        rw [Real.norm_of_nonneg (by positivity)]
        calc
          C * (1 + |x| + |M|) ^ d * Real.exp (-(b.re / 4) * x ^ 2)
              ≤ C * (2 ^ d * (1 + |M|) ^ d + 2 ^ d * |x| ^ d) *
                  Real.exp (-(b.re / 4) * x ^ 2) := by gcongr
          _ = C * ((2 * (1 + |M|)) ^ d * Real.exp (-(b.re / 4) * x ^ 2) +
                2 ^ d * (|x| ^ d * Real.exp (-(b.re / 4) * x ^ 2))) := by rw [mul_pow]; ring
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun x ↦ norm_nonneg (F x)) hsub
      have ha4 : 0 < b.re / 4 := by linarith
      have ht1 : Tendsto (fun x : ℝ ↦ Real.exp (-(b.re / 4) * x ^ 2)) (cocompact ℝ) (𝓝 0) := by
        simpa using tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact ha4 0
      have ht2 : Tendsto (fun x : ℝ ↦ |x| ^ d * Real.exp (-(b.re / 4) * x ^ 2))
          (cocompact ℝ) (𝓝 0) := by
        simpa [Real.rpow_natCast] using tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact ha4 d
      simpa using ((ht1.const_mul _).add (ht2.const_mul _)).const_mul C
    obtain ⟨K₁, hK₁⟩ := isBounded_iff_forall_norm_le.mp
      ((htend.isCompact_insert_range_of_cocompact hcont).isBounded.subset
        (Set.subset_insert 0 (Set.range F)))
    refine ⟨max 0 K₁, le_max_left _ _, fun x ↦ ?_⟩
    exact (le_abs_self (F x)).trans ((hK₁ (F x) ⟨x, rfl⟩).trans (le_max_right _ _))
  obtain ⟨K₁, hK₁, hK₁_le⟩ := hpoly_exp
  refine ⟨K₁ * Real.exp B₀, mul_nonneg hK₁ (Real.exp_pos _).le, fun x y hy ↦ ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg y).trans hy
  have hnorm_z : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ |x| + |M| := by
    calc
      ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |x| + |y| := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |x| + |M| := by linarith [abs_of_nonneg hM0]
  have h1z : 1 + ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1 + |x| + |M| := by linarith [hnorm_z]
  have hp_le : ‖P.eval ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * (1 + |x| + |M|) ^ d :=
    (hP _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1z d) hC)
  have hcomb : Real.exp (-(b.re / 2) * x ^ 2) =
      Real.exp (-(b.re / 4) * x ^ 2) * Real.exp (-(b.re / 4) * x ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [norm_mul]
  calc
    ‖P.eval ((x : ℂ) + (y : ℂ) * Complex.I)‖ *
        ‖Complex.exp (-b * ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 +
          w * ((x : ℂ) + (y : ℂ) * Complex.I))‖
        ≤ (C * (1 + |x| + |M|) ^ d) * (Real.exp B₀ * Real.exp (-(b.re / 2) * x ^ 2)) :=
          mul_le_mul hp_le (hexp_bnd x y hy) (norm_nonneg _) (by positivity)
    _ = (C * (1 + |x| + |M|) ^ d * Real.exp (-(b.re / 4) * x ^ 2)) *
          (Real.exp B₀ * Real.exp (-(b.re / 4) * x ^ 2)) := by
        rw [hcomb]; ring
    _ ≤ K₁ * (Real.exp B₀ * Real.exp (-(b.re / 4) * x ^ 2)) :=
        mul_le_mul_of_nonneg_right (hK₁_le x) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = K₁ * Real.exp B₀ * Real.exp (-(b.re / 4) * x ^ 2) := by ring

/-- Cauchy rectangle contour-shift identity for a complex polynomial times a Gaussian:
shifting `x ↦ x + a * i` leaves the real-line integral unchanged whenever `0 < b.re`. -/
theorem integral_poly_cexp_shift (P : Polynomial ℂ) {b : ℂ} (hb : 0 < b.re) (w : ℂ) (a : ℝ) :
    ∫ x : ℝ, P.eval ((x : ℂ) + (a : ℂ) * Complex.I) *
        Complex.exp (-b * ((x : ℂ) + (a : ℂ) * Complex.I) ^ 2 +
          w * ((x : ℂ) + (a : ℂ) * Complex.I)) =
      ∫ x : ℝ, P.eval (x : ℂ) * Complex.exp (-b * (x : ℂ) ^ 2 + w * (x : ℂ)) := by
  let g : ℂ → ℂ := fun z ↦ P.eval z * Complex.exp (-b * z ^ 2 + w * z)
  have hg_diff : Differentiable ℂ g :=
    P.differentiable.mul
      ((((differentiable_id.pow 2).const_mul (-b)).add (differentiable_id.const_mul w)).cexp)
  obtain ⟨K, hK, hKbnd⟩ := norm_cexp_poly_shift_le P hb w |a|
  have hint_shift : Integrable (fun x : ℝ ↦ g ((x : ℂ) + (a : ℂ) * Complex.I)) volume := by
    refine ((integrable_exp_neg_mul_sq (by linarith : 0 < b.re / 4)).const_mul K).mono' ?_ ?_
    · exact (hg_diff.continuous.comp (by fun_prop)).aestronglyMeasurable
    · refine Eventually.of_forall fun x ↦ ?_
      exact hKbnd x a le_rfl
  have hint_real : Integrable (fun x : ℝ ↦ g (x : ℂ)) volume := by
    refine ((integrable_exp_neg_mul_sq (by linarith : 0 < b.re / 4)).const_mul K).mono' ?_ ?_
    · exact (hg_diff.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
    · refine Eventually.of_forall fun x ↦ ?_
      have h0 := hKbnd x 0 (by simpa only [abs_zero] using abs_nonneg a)
      dsimp only [g]
      simpa only [Complex.ofReal_zero, zero_mul, add_zero, neg_mul] using h0
  let I₁ : ℝ → ℂ := fun T ↦ ∫ x in (-T)..T, g ((x : ℂ) + (a : ℂ) * Complex.I)
  let I₂ : ℝ → ℂ := fun T ↦ ∫ x in (-T)..T, g (x : ℂ)
  let V : ℝ → ℂ := fun T ↦ Complex.I *
    ((∫ y in (0 : ℝ)..a, g ((T : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y in (0 : ℝ)..a, g ((-T : ℂ) + (y : ℂ) * Complex.I)))
  have hrect : ∀ T : ℝ, I₁ T = I₂ T + V T := fun T ↦ by
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g (-T)
      ((T : ℂ) + (a : ℂ) * Complex.I) hg_diff.differentiableOn
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
      Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, mul_one, zero_add, Complex.ofReal_zero, zero_mul,
      smul_eq_mul, Complex.ofReal_neg] at hcauchy
    have h1 : I₂ T - I₁ T + V T = 0 := by
      change (∫ x in (-T)..T, g (x : ℂ)) - (∫ x in (-T)..T, g ((x : ℂ) + (a : ℂ) * Complex.I)) +
          Complex.I * ((∫ y in (0 : ℝ)..a, g ((T : ℂ) + (y : ℂ) * Complex.I)) -
            (∫ y in (0 : ℝ)..a, g ((-T : ℂ) + (y : ℂ) * Complex.I))) = 0
      linear_combination hcauchy
    exact eq_add_of_sub_eq (sub_eq_zero.mp (by linear_combination -h1))
  have htV : Tendsto V atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hV_bnd : ∀ T : ℝ, ‖V T‖ ≤ 2 * |a| * K * Real.exp (-(b.re / 4) * T ^ 2) := fun T ↦ by
      have hpos : ∀ y ∈ Set.uIoc (0 : ℝ) a,
          ‖g ((T : ℂ) + (y : ℂ) * Complex.I)‖ ≤ K * Real.exp (-(b.re / 4) * T ^ 2) :=
        fun y hy ↦ by
          have habs : |y| ≤ |a| := by
            rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hy) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              exact abs_le.mpr
                ⟨by linarith [abs_nonneg a, neg_abs_le a],
                  by linarith [abs_nonneg a, le_abs_self a]⟩
          exact hKbnd T y habs
      have hneg : ∀ y ∈ Set.uIoc (0 : ℝ) a,
          ‖g ((-T : ℂ) + (y : ℂ) * Complex.I)‖ ≤ K * Real.exp (-(b.re / 4) * T ^ 2) :=
        fun y hy ↦ by
          have habs : |y| ≤ |a| := by
            rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hy) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              exact abs_le.mpr
                ⟨by linarith [abs_nonneg a, neg_abs_le a],
                  by linarith [abs_nonneg a, le_abs_self a]⟩
          simpa only [Complex.ofReal_neg, neg_sq] using hKbnd (-T) y habs
      have hb1 := intervalIntegral.norm_integral_le_of_norm_le_const hpos
      have hb2 := intervalIntegral.norm_integral_le_of_norm_le_const hneg
      rw [sub_zero] at hb1 hb2
      change ‖Complex.I * ((∫ y in (0 : ℝ)..a, g ((T : ℂ) + (y : ℂ) * Complex.I)) -
          (∫ y in (0 : ℝ)..a, g ((-T : ℂ) + (y : ℂ) * Complex.I)))‖ ≤ _
      rw [norm_mul, Complex.norm_I, one_mul]
      calc
        ‖(∫ y in (0 : ℝ)..a, g ((T : ℂ) + (y : ℂ) * Complex.I)) -
            (∫ y in (0 : ℝ)..a, g ((-T : ℂ) + (y : ℂ) * Complex.I))‖
            ≤ ‖∫ y in (0 : ℝ)..a, g ((T : ℂ) + (y : ℂ) * Complex.I)‖ +
              ‖∫ y in (0 : ℝ)..a, g ((-T : ℂ) + (y : ℂ) * Complex.I)‖ := norm_sub_le _ _
        _ ≤ (K * Real.exp (-(b.re / 4) * T ^ 2)) * |a| +
              (K * Real.exp (-(b.re / 4) * T ^ 2)) * |a| := add_le_add hb1 hb2
        _ = 2 * |a| * K * Real.exp (-(b.re / 4) * T ^ 2) := by ring
    have hexp_lim : Tendsto (fun T : ℝ ↦ 2 * |a| * K * Real.exp (-(b.re / 4) * T ^ 2))
        atTop (𝓝 0) := by
      have ha4 : 0 < b.re / 4 := by linarith
      have ht := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact ha4 0
      have ht_top := ht.mono_left (atTop_le_cocompact : atTop ≤ cocompact ℝ)
      simpa using ht_top.const_mul (2 * |a| * K)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_lim
      (fun _ ↦ norm_nonneg _) hV_bnd
  have ht1 : Tendsto I₁ atTop (𝓝 (∫ x : ℝ, g ((x : ℂ) + (a : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hint_shift tendsto_neg_atTop_atBot tendsto_id
  have ht2 : Tendsto I₂ atTop (𝓝 (∫ x : ℝ, g (x : ℂ))) :=
    intervalIntegral_tendsto_integral hint_real tendsto_neg_atTop_atBot tendsto_id
  have ht1' : Tendsto I₁ atTop (𝓝 (∫ x : ℝ, g (x : ℂ))) := by
    rw [funext hrect]
    simpa only [add_zero] using ht2.add htV
  exact tendsto_nhds_unique ht1 ht1'

/-- Contour-shift exponential integral identity for `shiftedHermiteSchwartz a n`:
`∫ exp(w (x + i a)) \phi_n(x) dx = ∫ exp(w x) f_n(x) dx`. -/
theorem integral_shiftedHermite_cexp_mul (a : ℝ) (n : ℕ) (w : ℂ) :
    ∫ x : ℝ, Complex.exp (w * ((x : ℂ) + (a : ℂ) * Complex.I)) *
        shiftedHermiteSchwartz a n x =
      ∫ x : ℝ, Complex.exp (w * (x : ℂ)) * hermiteSchwartzMapC n x := by
  have h1 :
      (fun x : ℝ ↦
          Complex.exp (w * ((x : ℂ) + (a : ℂ) * Complex.I)) * shiftedHermiteSchwartz a n x) =
        fun x : ℝ ↦
          (hermitePolyFactorC n).eval ((x : ℂ) + (a : ℂ) * Complex.I) *
            Complex.exp (-(1 / 2 : ℂ) * ((x : ℂ) + (a : ℂ) * Complex.I) ^ 2 +
              w * ((x : ℂ) + (a : ℂ) * Complex.I)) := by
    ext x
    rw [shiftedHermiteSchwartz_apply, hermiteEntire_def]
    calc
      Complex.exp (w * ((x : ℂ) + (a : ℂ) * Complex.I)) *
          ((hermitePolyFactorC n).eval ((x : ℂ) + (a : ℂ) * Complex.I) *
            Complex.exp (-(((x : ℂ) + (a : ℂ) * Complex.I) ^ 2 / 2))) =
          (hermitePolyFactorC n).eval ((x : ℂ) + (a : ℂ) * Complex.I) *
            (Complex.exp (-(((x : ℂ) + (a : ℂ) * Complex.I) ^ 2 / 2)) *
              Complex.exp (w * ((x : ℂ) + (a : ℂ) * Complex.I))) := by ring
      _ = (hermitePolyFactorC n).eval ((x : ℂ) + (a : ℂ) * Complex.I) *
            Complex.exp (-(1 / 2 : ℂ) * ((x : ℂ) + (a : ℂ) * Complex.I) ^ 2 +
              w * ((x : ℂ) + (a : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add]; congr 2; ring
  have h2 :
      (fun x : ℝ ↦
          (hermitePolyFactorC n).eval (x : ℂ) *
            Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2 + w * (x : ℂ))) =
        fun x : ℝ ↦ Complex.exp (w * (x : ℂ)) * hermiteSchwartzMapC n x := by
    ext x
    rw [← hermiteEntire_ofReal, hermiteEntire_def]
    calc
      (hermitePolyFactorC n).eval (x : ℂ) *
          Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2 + w * (x : ℂ)) =
          (hermitePolyFactorC n).eval (x : ℂ) *
            Complex.exp (-((x : ℂ) ^ 2 / 2) + w * (x : ℂ)) := by congr 2; ring
      _ = Complex.exp (w * (x : ℂ)) *
            ((hermitePolyFactorC n).eval (x : ℂ) * Complex.exp (-((x : ℂ) ^ 2 / 2))) := by
          rw [Complex.exp_add]; ring
  rw [h1, integral_poly_cexp_shift (hermitePolyFactorC n)
    (by norm_num : (0 : ℂ).re < (1 / 2 : ℂ).re) w a, h2]

/-- The linear span `\mathcal{H} = \mathrm{span}\{\phi_n\}_{n=0}^\infty` of complex-shifted
Hermite functions inside `𝓢(ℝ, ℂ)` (`main.tex:1089-1091`). -/
def shiftedSpace (a : ℝ) : Submodule ℂ 𝓢(ℝ, ℂ) :=
  Submodule.span ℂ (Set.range (shiftedHermiteSchwartz a))

theorem shiftedSpace_def (a : ℝ) :
    shiftedSpace a = Submodule.span ℂ (Set.range (shiftedHermiteSchwartz a)) := by
  rw [shiftedSpace]

/-- The `n`-th complex-shifted Hermite function viewed as a vector in `shiftedSpace a`. -/
def shiftedHermiteVec (a : ℝ) (n : ℕ) : shiftedSpace a :=
  ⟨shiftedHermiteSchwartz a n, by rw [shiftedSpace_def]; exact Submodule.subset_span ⟨n, rfl⟩⟩

@[simp]
theorem shiftedHermiteVec_coe (a : ℝ) (n : ℕ) :
    (shiftedHermiteVec a n : 𝓢(ℝ, ℂ)) = shiftedHermiteSchwartz a n := by
  rw [shiftedHermiteVec]

theorem span_range_shiftedHermiteVec_eq_top (a : ℝ) :
    Submodule.span ℂ (Set.range (shiftedHermiteVec a)) = ⊤ := by
  rw [eq_top_iff]; rintro ⟨f, hf⟩ _
  rw [shiftedSpace_def, Finsupp.mem_span_range_iff_exists_finsupp] at hf
  obtain ⟨c, hc⟩ := hf
  have hsum : (⟨f, by
      rw [shiftedSpace_def, ← hc, Finsupp.sum]
      exact Submodule.sum_mem _ fun n _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)⟩ : shiftedSpace a) =
      ∑ n ∈ c.support, c n • shiftedHermiteVec a n := by
    ext x
    simpa [Finsupp.sum] using (congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g x) hc).symm
  rw [hsum]
  exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

theorem shiftedSpace_eq_map_modulate (a : ℝ) :
    shiftedSpace a = Submodule.map (modulateSchwartz (-a)).toLinearMap polyGaussianSpace := by
  let S : Submodule ℂ 𝓢(ℝ, ℂ) := Submodule.span ℂ (Set.range (shiftedPolySchwartz a))
  have hS : S = polyGaussianSpace := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      rw [SetLike.mem_coe, mem_polyGaussianSpace_iff_poly_mul_gaussian]
      exact ⟨shiftedPolyFactorC a n, shiftedPolySchwartz_apply a n⟩
    · intro f hf
      obtain ⟨P, hP⟩ := (mem_polyGaussianSpace_iff_poly_mul_gaussian f).mp hf
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
        (poly_mem_span_shiftedPolyFactorC a P.natDegree P le_rfl)
      have hfeq : f = ∑ n ∈ c.support, c n • shiftedPolySchwartz a n := by
        ext x
        rw [hP x, ← hc, Finsupp.sum, ← Polynomial.coe_evalRingHom (x : ℂ),
          map_sum (Polynomial.evalRingHom (x : ℂ))]
        simp only [Polynomial.coe_evalRingHom, Finset.sum_mul, sum_apply,
          smul_apply, smul_eq_mul, Polynomial.eval_smul, shiftedPolySchwartz_apply,
          mul_assoc]
      rw [hfeq]
      exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  rw [← hS, shiftedSpace_def, Submodule.map_span]
  congr 1
  rw [← Set.range_comp]
  congr 1

theorem modulateSchwartz_mem_shiftedSpace_iff (a : ℝ) (f : 𝓢(ℝ, ℂ)) :
    modulateSchwartz (-a) f ∈ shiftedSpace a ↔ f ∈ polyGaussianSpace := by
  rw [shiftedSpace_eq_map_modulate, Submodule.mem_map]
  constructor
  · rintro ⟨g, hg, hfg⟩
    have hinj : modulateSchwartz (-a) g = modulateSchwartz (-a) f := hfg
    have h0 : g = f := by
      ext x
      have hx := congrArg (fun u : 𝓢(ℝ, ℂ) ↦ u x) hinj
      simp only [modulateSchwartz_apply] at hx
      exact mul_left_cancel₀ (Complex.exp_ne_zero _) hx
    exact h0 ▸ hg
  · intro hf
    exact ⟨f, hf, rfl⟩

/-- Restriction of the `\mathcal{PT}`-form to `shiftedSpace a`. -/
def ptShiftedForm (a : ℝ) : shiftedSpace a →ₗ⋆[ℂ] shiftedSpace a →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun f g ↦ ptSchwartzForm f.1 g.1)
    (fun _ _ _ ↦ by rw [Submodule.coe_add, map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [Submodule.coe_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul])
    (fun _ _ _ ↦ map_add _ _ _)
    (fun _ _ _ ↦ by simp only [Submodule.coe_smul, map_smul, smul_eq_mul, RingHom.id_apply])

theorem ptShiftedForm_apply (a : ℝ) (f g : shiftedSpace a) :
    ptShiftedForm a f g = ptSchwartzForm f.1 g.1 := by
  rw [ptShiftedForm]; rfl

theorem ptShiftedForm_isSymm (a : ℝ) : (ptShiftedForm a).IsSymm :=
  ⟨fun f g ↦ by simp only [ptShiftedForm_apply, ptSchwartzForm_isSymm.eq]⟩

/-- Cauchy contour orthogonality `[\phi_n, \phi_m] = (-1)^n \delta_{nm}` (`main.tex:1092`). -/
@[simp]
theorem ptShiftedForm_hermite (a : ℝ) (n m : ℕ) :
    ptShiftedForm a (shiftedHermiteVec a n) (shiftedHermiteVec a m) =
      if n = m then (-1 : ℂ) ^ n else 0 := by
  rw [ptShiftedForm_apply, shiftedHermiteVec_coe, shiftedHermiteVec_coe, ptSchwartzForm_apply]
  have hint :
      (fun x : ℝ ↦
          starRingEnd ℂ (shiftedHermiteSchwartz a n (-x)) * shiftedHermiteSchwartz a m x) =
        fun x : ℝ ↦
          (-1 : ℂ) ^ n *
            ((hermitePolyFactorC n * hermitePolyFactorC m).eval ((x : ℂ) + (a : ℂ) * Complex.I) *
              Complex.exp (-1 * ((x : ℂ) + (a : ℂ) * Complex.I) ^ 2 +
                0 * ((x : ℂ) + (a : ℂ) * Complex.I))) := by
    ext x
    rw [shiftedHermiteSchwartz_apply, shiftedHermiteSchwartz_apply]
    have hneg : ((-x : ℝ) : ℂ) + (a : ℂ) * Complex.I = -((x : ℂ) - (a : ℂ) * Complex.I) := by
      push_cast; ring
    have hstar : starRingEnd ℂ ((x : ℂ) - (a : ℂ) * Complex.I) =
        (x : ℂ) + (a : ℂ) * Complex.I := by
      simp [map_sub, map_mul]
    rw [hneg, hermiteEntire_neg, map_mul, show starRingEnd ℂ ((-1 : ℂ) ^ n) = (-1 : ℂ) ^ n by
        rw [map_pow, map_neg, map_one], ← hermiteEntire_conj, hstar,
      hermiteEntire_def, hermiteEntire_def, Polynomial.eval_mul, neg_one_mul, zero_mul, add_zero]
    calc
      (-1 : ℂ) ^ n *
            ((hermitePolyFactorC n).eval ((x : ℂ) + (a : ℂ) * Complex.I) *
              Complex.exp (-(((x : ℂ) + (a : ℂ) * Complex.I) ^ 2 / 2))) *
          ((hermitePolyFactorC m).eval ((x : ℂ) + (a : ℂ) * Complex.I) *
            Complex.exp (-(((x : ℂ) + (a : ℂ) * Complex.I) ^ 2 / 2))) =
          (-1 : ℂ) ^ n *
            (((hermitePolyFactorC n).eval ((x : ℂ) + (a : ℂ) * Complex.I) *
                (hermitePolyFactorC m).eval ((x : ℂ) + (a : ℂ) * Complex.I)) *
              (Complex.exp (-(((x : ℂ) + (a : ℂ) * Complex.I) ^ 2 / 2)) *
                Complex.exp (-(((x : ℂ) + (a : ℂ) * Complex.I) ^ 2 / 2)))) := by ring
      _ = (-1 : ℂ) ^ n *
            (((hermitePolyFactorC n).eval ((x : ℂ) + (a : ℂ) * Complex.I) *
                (hermitePolyFactorC m).eval ((x : ℂ) + (a : ℂ) * Complex.I)) *
              Complex.exp (-((x : ℂ) + (a : ℂ) * Complex.I) ^ 2)) := by
          rw [← Complex.exp_add]
          congr 3
          ring
  rw [hint, integral_const_mul,
    integral_poly_cexp_shift (hermitePolyFactorC n * hermitePolyFactorC m)
      (by norm_num : (0 : ℂ).re < (1 : ℂ).re) 0 a]
  have hreal :
      (∫ x : ℝ, (hermitePolyFactorC n * hermitePolyFactorC m).eval (x : ℂ) *
          Complex.exp (-1 * (x : ℂ) ^ 2 + 0 * (x : ℂ))) =
        ⟪(hermiteSchwartzMapC n).toLp 2 (volume : Measure ℝ),
          (hermiteSchwartzMapC m).toLp 2 (volume : Measure ℝ)⟫_ℂ := by
    rw [SchwartzMap.inner_toL2_toL2_eq (hermiteSchwartzMapC n) (hermiteSchwartzMapC m)
      (volume : Measure ℝ)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, ← hermiteEntire_ofReal, ← hermiteEntire_ofReal,
      ← hermiteEntire_conj, Complex.conj_ofReal, hermiteEntire_def, hermiteEntire_def,
      Polynomial.eval_mul, neg_one_mul, zero_mul, add_zero]
    calc
      (hermitePolyFactorC n).eval (x : ℂ) * (hermitePolyFactorC m).eval (x : ℂ) *
            Complex.exp (-((x : ℂ) ^ 2)) =
          (hermitePolyFactorC n).eval (x : ℂ) * (hermitePolyFactorC m).eval (x : ℂ) *
            (Complex.exp (-((x : ℂ) ^ 2 / 2)) * Complex.exp (-((x : ℂ) ^ 2 / 2))) := by
          rw [← Complex.exp_add]
          congr 2
          ring
      _ = (hermitePolyFactorC m).eval (x : ℂ) * Complex.exp (-((x : ℂ) ^ 2 / 2)) *
            ((hermitePolyFactorC n).eval (x : ℂ) * Complex.exp (-((x : ℂ) ^ 2 / 2))) := by ring
  rw [hreal, hermiteSchwartzMapC_toLp, hermiteSchwartzMapC_toLp, TauCeti.inner_hermiteFunctionLp]
  by_cases hnm : n = m <;> simp [hnm]

theorem ptShiftedForm_isIndefinite (a : ℝ) : IsIndefiniteForm (ptShiftedForm a) := by
  rw [isIndefiniteForm_iff]
  refine ⟨⟨shiftedHermiteVec a 0, ?_⟩, ⟨shiftedHermiteVec a 1, ?_⟩⟩ <;>
    simp [mem_posVecSet_iff, mem_negVecSet_iff]

theorem ptShiftedForm_orth (a : ℝ) :
    ∀ n m : ℕ, n ≠ m →
      ptShiftedForm a (shiftedHermiteVec a n) (shiftedHermiteVec a m) = 0 :=
  fun n m hnm ↦ by rw [ptShiftedForm_hermite]; simp [hnm]

theorem ptShiftedForm_unit_norm (a : ℝ) :
    ∀ n : ℕ, |(ptShiftedForm a (shiftedHermiteVec a n) (shiftedHermiteVec a n)).re| = 1 :=
  fun n ↦ by
    rw [ptShiftedForm_hermite]
    simp only [↓reduceIte]
    have hre : ((-1 : ℂ) ^ n).re = (-1 : ℝ) ^ n := by norm_cast
    rw [hre, abs_pow, abs_neg, abs_one, one_pow]

theorem ptShiftedForm_isNondegenerate (a : ℝ) : IsNondegenerateForm (ptShiftedForm a) :=
  isNondegenerateForm_of_orthogonal_span (ptShiftedForm a) (ptShiftedForm_orth a)
    (ptShiftedForm_unit_norm a) (span_range_shiftedHermiteVec_eq_top a)

end ContourShiftAndForm

end Papers.arxiv_2411_04247

end
