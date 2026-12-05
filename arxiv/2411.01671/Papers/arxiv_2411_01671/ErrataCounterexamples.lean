module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaume de Haro, Llibert Aresté Saló, Supriya
   Pan, "Gravitational reheating formulas and bounds in oscillating backgrounds",
   arXiv:2411.01671 (v1), https://arxiv.org/abs/2411.01671. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2411_01671.Defs
public import Papers.arxiv_2411_01671.FieldAndBogoliubov
public import Papers.arxiv_2411_01671.ReheatingFormulas

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for Source Discrepancies in arXiv:2411.01671v1

Explicit, genuine-carrier counterexamples and repairs for the seven discrepancies identified in
`main.tex` (`arXiv:2411.01671v1`, "Gravitational reheating formulas
and bounds in oscillating backgrounds" by J. de Haro, L. Aresté Saló, and S. Pan), verified under
standard Lean axioms:

1. **Erratum 1 (`main.tex:222–230`, Eq. `(13)`)**: literal printed exponential signs `exp(-2i ∫)`
   in `α̇_k` and `exp(+2i ∫)` in `β̇_k` contradict Eqs. `(10)–(12)`, the mode equation
   `χ'' + ω² χ = 0`, and Eqs. `(93a)–(93b)` (`+2i / -2i`), falsified both generally and on an
   explicit de Sitter witness `a(t) = exp t`, `mχ = 1`, `k = 0`.
2. **Erratum 2 (`main.tex:465–476`, Eqs. `(38)–(39)` and line `475`)**: `4 Θ₂²` vs `4 Θ₂ Θ₁²` in
   `G_∞` and `T_reh(∞)`, and `G₃(Θ₁ Θ₂⁻³)` vs `G₃(Θ₂ Θ₁⁻³)`.
3. **Erratum 3 (`main.tex:677, 705, 709–717`, §III.B, Eqs. `(63)`, `(68)–(70)`)**: `M_pl` vs
   `M_pl⁴` in Eq. `(63)`, `sinh²(2 φ_END / (√6 M_pl)) = 2 n² / 9` (`ε = 6 ≠ 1`) vs `4 n² / 3`
   (`ε = 1`) in Eq. `(68)`, and the resulting factor in Eqs. `(69)–(70)`.
4. **Erratum 4 (`main.tex:1180`, Eq. `(113)`)**: missing factor of `2` in the denominator of the
   exponent `-(n (n + 1)) / (n - 1)` vs `-(n (n + 1)) / (2 (n - 1))`.
5. **Erratum 5 (`main.tex:516`, Eq. `(44)`)**: `3 π² × 10^{-9} (1 - 0.96)² = 4.8 π² × 10^{-12} ≠`
   `3 π² × 10^{-12}`.
6. **Erratum 6 (`main.tex:1160`, Eq. `(111)`)**: missing factor of `3` in `λ`
   (`9 π² (1 - n_s)² × 10^{-9}` vs printed `3 π² (1 - n_s)² × 10^{-9}`).
7. **Erratum 7 (`main.tex:578, 936`)**: Eq. `(107)` at `n = 3`, `λ = 5 × 10^{-11}` gives
   `2.3 × 10^{-6} M_pl < H_END < 2.4 × 10^{-6} M_pl` vs printed `H_END ≈ 9 × 10^{-7} M_pl`.
-/

public section

namespace Papers.arxiv_2411_01671

open Complex Filter intervalIntegral Set Topology

/-! ### 1. Erratum 1: Exponential Signs in Eq. (13) (`main.tex:222–230`) -/

section Erratum1BogoliubovSigns

/-- Literal printed cosmic-time derivative RHS for `α̇_k(t)` in Eq. `(13)` (`main.tex:224`),
featuring the `-2i` phase factor. -/
@[expose] noncomputable def printedBogoliubovCosmicAlphaDeriv (k mχ : ℝ) (a : ℝ → ℝ) (t_i t : ℝ)
    (β : ℝ → ℂ) : ℂ :=
  ↑(deriv (modeFreq k mχ a) t / (2 * modeFreq k mχ a t)) *
    Complex.exp (-2 * Complex.I * ↑(∫ τ in t_i..t, modeFreq k mχ a τ / a τ)) * β t

/-- Function-level unfolding of `printedBogoliubovCosmicAlphaDeriv`. -/
lemma printedBogoliubovCosmicAlphaDeriv_def (k mχ : ℝ) (a : ℝ → ℝ) (t_i t : ℝ) :
    printedBogoliubovCosmicAlphaDeriv k mχ a t_i t = fun β ↦
      ↑(deriv (modeFreq k mχ a) t / (2 * modeFreq k mχ a t)) *
        Complex.exp (-2 * Complex.I * ↑(∫ τ in t_i..t, modeFreq k mχ a τ / a τ)) * β t := rfl

/-- Pointwise evaluation of `printedBogoliubovCosmicAlphaDeriv`. -/
@[simp, grind =]
lemma printedBogoliubovCosmicAlphaDeriv_apply (k mχ : ℝ) (a : ℝ → ℝ) (t_i t : ℝ)
    (β : ℝ → ℂ) :
    printedBogoliubovCosmicAlphaDeriv k mχ a t_i t β =
      ↑(deriv (modeFreq k mχ a) t / (2 * modeFreq k mχ a t)) *
        Complex.exp (-2 * Complex.I * ↑(∫ τ in t_i..t, modeFreq k mχ a τ / a τ)) * β t := rfl

/-- Literal printed conformal-time derivative RHS for `α'_k(η)` corresponding to Eq. `(13)`,
featuring the `-2i` phase factor. -/
@[expose] noncomputable def printedBogoliubovConformalAlphaDeriv (ω : ℝ → ℝ) (ηi η : ℝ)
    (β : ℝ → ℂ) : ℂ :=
  ↑(deriv ω η / (2 * ω η)) * Complex.exp (-2 * Complex.I * ↑(∫ τ in ηi..η, ω τ)) * β η

/-- Function-level unfolding of `printedBogoliubovConformalAlphaDeriv`. -/
lemma printedBogoliubovConformalAlphaDeriv_def (ω : ℝ → ℝ) (ηi η : ℝ) :
    printedBogoliubovConformalAlphaDeriv ω ηi η = fun β ↦
      ↑(deriv ω η / (2 * ω η)) *
        Complex.exp (-2 * Complex.I * ↑(∫ τ in ηi..η, ω τ)) * β η := rfl

/-- Pointwise evaluation of `printedBogoliubovConformalAlphaDeriv`. -/
@[simp, grind =]
lemma printedBogoliubovConformalAlphaDeriv_apply (ω : ℝ → ℝ) (ηi η : ℝ) (β : ℝ → ℂ) :
    printedBogoliubovConformalAlphaDeriv ω ηi η β =
      ↑(deriv ω η / (2 * ω η)) *
        Complex.exp (-2 * Complex.I * ↑(∫ τ in ηi..η, ω τ)) * β η := rfl

private lemma exp_two_mul_I_sub_neg (θ : ℝ) :
    Complex.exp (2 * Complex.I * ↑θ) - Complex.exp (-2 * Complex.I * ↑θ) =
      2 * Complex.I * ↑(Real.sin (2 * θ)) := by
  rw [show (2 : ℂ) * Complex.I * ↑θ = ↑(2 * θ) * Complex.I by push_cast; ring,
    show (-2 : ℂ) * Complex.I * ↑θ = ↑(-(2 * θ)) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- General incompatibility of literal printed Eq. `(13)` with Eqs. `(10)–(12)` and the mode
equation `χ'' + ω² χ = 0` whenever `ω' ≠ 0`, `sin(2 ∫ ω) ≠ 0`, and `β η ≠ 0`. -/
theorem bogoliubov_printed_eq13_incompatible {ω : ℝ → ℝ} {ηi η ω' : ℝ} {χ α β : ℝ → ℂ}
    {α' β' : ℂ} (hω_cont : Continuous ω) (hω_pos : 0 < ω η) (hω' : HasDerivAt ω ω' η)
    (hω'_ne : ω' ≠ 0) (hsin : Real.sin (2 * ∫ τ in ηi..η, ω τ) ≠ 0) (hβ_ne : β η ≠ 0)
    (hα : HasDerivAt α α' η) (hβ : HasDerivAt β β' η)
    (h10 : ∀ᶠ s in 𝓝 η,
      χ s = α s * adiabaticModePlus ω ηi s + β s * adiabaticModeMinus ω ηi s)
    (h12 : ∀ᶠ s in 𝓝 η,
      HasDerivAt χ (-Complex.I * ↑(ω s) *
        (α s * adiabaticModePlus ω ηi s - β s * adiabaticModeMinus ω ηi s)) s)
    (hmode : iteratedDeriv 2 χ η + (ω η : ℂ) ^ 2 * χ η = 0) :
    α' ≠ printedBogoliubovConformalAlphaDeriv ω ηi η β := by
  obtain ⟨hαeq, _⟩ :=
    (bogoliubov_ode_iff hω_cont hω_pos hω' hα hβ h10 h12).mp hmode
  intro hprinted
  rw [printedBogoliubovConformalAlphaDeriv_apply, hω'.deriv, hαeq] at hprinted
  have hdiff : ↑(ω' / (2 * ω η)) *
      (Complex.exp (2 * Complex.I * ↑(∫ τ in ηi..η, ω τ)) -
        Complex.exp (-2 * Complex.I * ↑(∫ τ in ηi..η, ω τ))) * β η = 0 := by
    calc ↑(ω' / (2 * ω η)) *
          (Complex.exp (2 * Complex.I * ↑(∫ τ in ηi..η, ω τ)) -
            Complex.exp (-2 * Complex.I * ↑(∫ τ in ηi..η, ω τ))) * β η
        = ↑(ω' / (2 * ω η)) * Complex.exp (2 * Complex.I * ↑(∫ τ in ηi..η, ω τ)) * β η -
            ↑(ω' / (2 * ω η)) * Complex.exp (-2 * Complex.I * ↑(∫ τ in ηi..η, ω τ)) * β η := by
          ring
      _ = 0 := sub_eq_zero.mpr hprinted
  rw [exp_two_mul_I_sub_neg] at hdiff
  have hr_ne : (↑(ω' / (2 * ω η)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero hω'_ne (mul_ne_zero two_ne_zero hω_pos.ne'))
  have hsin_ne : (2 * Complex.I * ↑(Real.sin (2 * ∫ τ in ηi..η, ω τ)) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hsin)
  exact hβ_ne ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hr_ne hsin_ne))

private lemma exp_neg_one_gt_tenth : (1 / 10 : ℝ) < Real.exp (-1) := by
  have hexp1 : Real.exp 1 < 10 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
  linarith

private lemma desitter_bogoliubov_witness_derivs :
    let μ : ℝ := Real.sqrt 3 / 2
    let αCosm : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ↑t) *
      (↑(Real.cos (μ * t)) - Complex.I * ↑(Real.sin (μ * t) / μ))
    let βCosm : ℝ → ℂ := fun t ↦
      Complex.exp (-Complex.I * ↑t) * ↑(Real.sin (μ * t) / Real.sqrt 3)
    (∀ t : ℝ, HasDerivAt αCosm (↑(1 / 2 : ℝ) * Complex.exp (2 * Complex.I * ↑t) * βCosm t) t) ∧
      (∀ t : ℝ,
        HasDerivAt βCosm (↑(1 / 2 : ℝ) * Complex.exp (-2 * Complex.I * ↑t) * αCosm t) t) := by
  intro μ αCosm βCosm
  have hμ_ne : μ ≠ 0 := by positivity
  have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hcoeff : (1 / μ - μ) = 1 / (2 * Real.sqrt 3) := by
    dsimp [μ]; field_simp [hsq3]; rw [Real.sq_sqrt (by norm_num)]; ring
  constructor
  · intro t
    have hE : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ↑s))
        (Complex.exp (Complex.I * ↑t) * Complex.I) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul Complex.I).cexp
    have hlin : HasDerivAt (fun s : ℝ ↦ μ * s) μ t := by
      simpa using (hasDerivAt_id t).const_mul μ
    have hc : HasDerivAt (fun s : ℝ ↦ (Real.cos (μ * s) : ℂ))
        (↑(-Real.sin (μ * t) * μ)) t :=
      ((Real.hasDerivAt_cos (μ * t)).comp t hlin).ofReal_comp
    have hs : HasDerivAt (fun s : ℝ ↦ ((Real.sin (μ * s) / μ : ℝ) : ℂ))
        (↑(Real.cos (μ * t) * μ / μ)) t :=
      (((Real.hasDerivAt_sin (μ * t)).comp t hlin).div_const μ).ofReal_comp
    refine (hE.fun_mul (hc.fun_sub (hs.const_mul Complex.I))).congr_deriv ?_
    have hexp_eq : Complex.exp (2 * Complex.I * ↑t) * Complex.exp (-Complex.I * ↑t) =
        Complex.exp (Complex.I * ↑t) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hcm : Real.cos (μ * t) * μ / μ = Real.cos (μ * t) := by field_simp [hμ_ne]
    have htrig : Complex.I * (↑(Real.cos (μ * t)) - Complex.I * ↑(Real.sin (μ * t) / μ)) +
        (↑(-Real.sin (μ * t) * μ) - Complex.I * ↑(Real.cos (μ * t) * μ / μ)) =
        ↑(1 / (2 * Real.sqrt 3)) * ↑(Real.sin (μ * t)) := by
      rw [hcm]
      have hI2 : -Complex.I * Complex.I = (1 : ℂ) := by
        rw [neg_mul, Complex.I_mul_I, neg_neg]
      calc Complex.I * (↑(Real.cos (μ * t)) - Complex.I * ↑(Real.sin (μ * t) / μ)) +
            (↑(-Real.sin (μ * t) * μ) - Complex.I * ↑(Real.cos (μ * t)))
          = (-Complex.I * Complex.I) * ↑(Real.sin (μ * t) / μ) +
              ↑(-Real.sin (μ * t) * μ) := by ring
        _ = ↑(Real.sin (μ * t) / μ) + ↑(-Real.sin (μ * t) * μ) := by rw [hI2, one_mul]
        _ = ↑((1 / μ - μ) * Real.sin (μ * t)) := by
              rw [← Complex.ofReal_add]; congr 1; ring
        _ = ↑(1 / (2 * Real.sqrt 3) * Real.sin (μ * t)) := by rw [hcoeff]
        _ = ↑(1 / (2 * Real.sqrt 3)) * ↑(Real.sin (μ * t)) := Complex.ofReal_mul _ _
    calc Complex.exp (Complex.I * ↑t) * Complex.I *
            (↑(Real.cos (μ * t)) - Complex.I * ↑(Real.sin (μ * t) / μ)) +
          Complex.exp (Complex.I * ↑t) *
            (↑(-Real.sin (μ * t) * μ) - Complex.I * ↑(Real.cos (μ * t) * μ / μ))
        = Complex.exp (Complex.I * ↑t) *
            (Complex.I * (↑(Real.cos (μ * t)) - Complex.I * ↑(Real.sin (μ * t) / μ)) +
              (↑(-Real.sin (μ * t) * μ) - Complex.I * ↑(Real.cos (μ * t) * μ / μ))) := by ring
      _ = Complex.exp (Complex.I * ↑t) * (↑(1 / (2 * Real.sqrt 3)) * ↑(Real.sin (μ * t))) := by
          rw [htrig]
      _ = Complex.exp (Complex.I * ↑t) *
            (↑(1 / 2 : ℝ) * ↑(Real.sin (μ * t) / Real.sqrt 3)) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
            show (1 / (2 * Real.sqrt 3) : ℝ) * Real.sin (μ * t) =
              (1 / 2 : ℝ) * (Real.sin (μ * t) / Real.sqrt 3) by ring]
      _ = ↑(1 / 2 : ℝ) * Complex.exp (2 * Complex.I * ↑t) * βCosm t := by
          dsimp [βCosm]; rw [← hexp_eq]; ring
  · intro t
    have hE : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * ↑s))
        (Complex.exp (-Complex.I * ↑t) * (-Complex.I)) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (-Complex.I)).cexp
    have hlin : HasDerivAt (fun s : ℝ ↦ μ * s) μ t := by
      simpa using (hasDerivAt_id t).const_mul μ
    have hs : HasDerivAt (fun s : ℝ ↦ ((Real.sin (μ * s) / Real.sqrt 3 : ℝ) : ℂ))
        (↑(Real.cos (μ * t) * μ / Real.sqrt 3)) t :=
      (((Real.hasDerivAt_sin (μ * t)).comp t hlin).div_const (Real.sqrt 3)).ofReal_comp
    refine (hE.fun_mul hs).congr_deriv ?_
    have hexp_eq : Complex.exp (-2 * Complex.I * ↑t) * Complex.exp (Complex.I * ↑t) =
        Complex.exp (-Complex.I * ↑t) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hcos_eq : Real.cos (μ * t) * μ / Real.sqrt 3 = (1 / 2 : ℝ) * Real.cos (μ * t) := by
      dsimp [μ]; field_simp [hsq3]
    have hsin_eq : Real.sin (μ * t) / Real.sqrt 3 = (1 / 2 : ℝ) * (Real.sin (μ * t) / μ) := by
      dsimp [μ]; field_simp [hsq3]
    calc Complex.exp (-Complex.I * ↑t) * (-Complex.I) * ↑(Real.sin (μ * t) / Real.sqrt 3) +
          Complex.exp (-Complex.I * ↑t) * ↑(Real.cos (μ * t) * μ / Real.sqrt 3)
        = Complex.exp (-Complex.I * ↑t) *
            (↑(1 / 2 : ℝ) * (↑(Real.cos (μ * t)) - Complex.I * ↑(Real.sin (μ * t) / μ))) := by
          rw [hcos_eq, hsin_eq, Complex.ofReal_mul, Complex.ofReal_mul]; ring
      _ = ↑(1 / 2 : ℝ) * Complex.exp (-2 * Complex.I * ↑t) * αCosm t := by
          dsimp [αCosm]; rw [← hexp_eq]; ring

/-- Concrete non-vacuous counterexample to the literal printed exponential signs in Eq. `(13)`
(`main.tex:222–230`) on flat 4D de Sitter spacetime `aCosm(t) = exp t`, `mχ = 1`, `k = 0`:
1. `(aCosm, aConf, tConf)` satisfies conformal-to-cosmic consistency on `η ∈ (-∞, -1/10)`,
2. `(αCosm, βCosm)` satisfies the repaired `+2i / -2i` cosmic-time Bogoliubov ODEs, `αCosm 0 = 1`,
   `βCosm 0 = 0`, Wronskian normalization `‖αCosm t‖² - ‖βCosm t‖² = 1`, and Eqs. `(93a)–(93b)`,
3. `χConf = αConf φ_+ + βConf φ_-` satisfies Eqs. `(10)–(12)` and `χ'' + ω² χ = 0` on
   `η ∈ (-∞, -1/10)`,
4. At `t = 1` (`η₁ = -exp(-1)`), `β ≠ 0` and BOTH the cosmic-time and conformal-time literal
   printed Eq. `(13)` fail. -/
theorem erratum_bogoliubov_eq13_sign_false :
    let aCosm : ℝ → ℝ := Real.exp
    let aConf : ℝ → ℝ := fun η ↦ (max (-η) (1 / 10 : ℝ))⁻¹
    let tConf : ℝ → ℝ := fun η ↦ -Real.log (-η)
    let ωCosm : ℝ → ℝ := modeFreq 0 1 aCosm
    let ωConf : ℝ → ℝ := modeFreq 0 1 aConf
    let μ : ℝ := Real.sqrt 3 / 2
    let αCosm : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ↑t) *
      (↑(Real.cos (μ * t)) - Complex.I * ↑(Real.sin (μ * t) / μ))
    let βCosm : ℝ → ℂ := fun t ↦
      Complex.exp (-Complex.I * ↑t) * ↑(Real.sin (μ * t) / Real.sqrt 3)
    let αConf : ℝ → ℂ := fun η ↦ αCosm (tConf η)
    let βConf : ℝ → ℂ := fun η ↦ βCosm (tConf η)
    let χConf : ℝ → ℂ := fun η ↦
      αConf η * adiabaticModePlus ωConf (-1) η + βConf η * adiabaticModeMinus ωConf (-1) η
    let η₁ : ℝ := -Real.exp (-1)
    (∀ t, 0 < aCosm t) ∧ (∀ η, 0 < aConf η) ∧
    (∀ η ∈ Iio (-1 / 10 : ℝ), aCosm (tConf η) = aConf η ∧ HasDerivAt tConf (aConf η) η) ∧
    (αCosm 0 = 1 ∧ βCosm 0 = 0 ∧ ∀ t, ‖αCosm t‖ ^ 2 - ‖βCosm t‖ ^ 2 = 1) ∧
    (∀ t, HasDerivAt αCosm
        (↑(deriv ωCosm t / (2 * ωCosm t)) *
          Complex.exp (2 * Complex.I * ↑(∫ τ in (0 : ℝ)..t, ωCosm τ / aCosm τ)) * βCosm t) t ∧
      HasDerivAt βCosm
        (↑(deriv ωCosm t / (2 * ωCosm t)) *
          Complex.exp (-2 * Complex.I * ↑(∫ τ in (0 : ℝ)..t, ωCosm τ / aCosm τ)) * αCosm t) t) ∧
    (∀ t, iteratedDeriv 2 αCosm t =
        (Complex.ofReal ((deriv (fun s ↦ deriv aCosm s / aCosm s) t * ωCosm t ^ 2 +
            2 * (deriv aCosm t / aCosm t) ^ 2 * 0 ^ 2) /
            ((deriv aCosm t / aCosm t) * ωCosm t ^ 2)) +
          2 * Complex.I * Complex.ofReal (ωCosm t / aCosm t)) * deriv αCosm t +
          Complex.ofReal
            (((deriv aCosm t / aCosm t) * (ωCosm t ^ 2 - 0 ^ 2) / (2 * ωCosm t ^ 2)) ^ 2) *
            αCosm t) ∧
    (∀ η ∈ Iio (-1 / 10 : ℝ), iteratedDeriv 2 χConf η + (ωConf η : ℂ) ^ 2 * χConf η = 0) ∧
    (η₁ ∈ Iio (-1 / 10 : ℝ) ∧ tConf η₁ = 1 ∧ βCosm 1 ≠ 0 ∧ βConf η₁ ≠ 0) ∧
    (deriv αCosm 1 ≠ printedBogoliubovCosmicAlphaDeriv 0 1 aCosm 0 1 βCosm ∧
      deriv αConf η₁ ≠ printedBogoliubovConformalAlphaDeriv ωConf (-1) η₁ βConf) := by
  intro aCosm aConf tConf ωCosm ωConf μ αCosm βCosm αConf βConf χConf η₁
  have haCosm_pos : ∀ t, 0 < aCosm t := Real.exp_pos
  have hmax_pos : ∀ η, 0 < max (-η) (1 / 10 : ℝ) := fun η ↦ lt_of_lt_of_le (by norm_num)
    (le_max_right _ _)
  have haConf_pos : ∀ η, 0 < aConf η := fun η ↦ inv_pos.mpr (hmax_pos η)
  have hωCosm_eq : ∀ t, ωCosm t = Real.exp t := fun t ↦ by
    simp [ωCosm, modeFreq_apply, aCosm, Real.sqrt_sq (Real.exp_pos t).le]
  have hωCosm_div : ∀ t, ωCosm t / aCosm t = 1 := fun t ↦ by
    dsimp only [aCosm]; rw [hωCosm_eq, div_self (Real.exp_pos t).ne']
  have hωCosm_rate : ∀ t, deriv ωCosm t / (2 * ωCosm t) = 1 / 2 := fun t ↦ by
    have hd : deriv ωCosm t = Real.exp t := by
      rw [show ωCosm = Real.exp from funext hωCosm_eq, Real.deriv_exp]
    rw [hd, hωCosm_eq]; field_simp [(Real.exp_pos t).ne']
  have hint_cosm : ∀ t : ℝ, ∫ τ in (0 : ℝ)..t, ωCosm τ / aCosm τ = t := fun t ↦ by
    simp [hωCosm_div]
  obtain ⟨hdαCosm, hdβCosm⟩ := desitter_bogoliubov_witness_derivs
  have hα0 : αCosm 0 = 1 := by simp [αCosm]
  have hβ0 : βCosm 0 = 0 := by simp [βCosm]
  have hwronsk : ∀ t, ‖αCosm t‖ ^ 2 - ‖βCosm t‖ ^ 2 = 1 := fun t ↦
    bogoliubov_normSq_invariant (r := fun _ ↦ 1 / 2) (θ := fun s ↦ 2 * s)
      (fun s ↦ (hdαCosm s).congr_deriv (by congr 2; push_cast; ring))
      (fun s ↦ (hdβCosm s).congr_deriv (by congr 2; push_cast; ring)) hα0 hβ0 t
  have hode_cosm : ∀ t,
      HasDerivAt αCosm (↑(deriv ωCosm t / (2 * ωCosm t)) *
        Complex.exp (2 * Complex.I * ↑(∫ τ in (0 : ℝ)..t, ωCosm τ / aCosm τ)) * βCosm t) t ∧
      HasDerivAt βCosm (↑(deriv ωCosm t / (2 * ωCosm t)) *
        Complex.exp (-2 * Complex.I * ↑(∫ τ in (0 : ℝ)..t, ωCosm τ / aCosm τ)) * αCosm t) t :=
    fun t ↦ by
      rw [hωCosm_rate, hint_cosm]
      exact ⟨hdαCosm t, hdβCosm t⟩
  have h93a : ∀ t, iteratedDeriv 2 αCosm t =
      (Complex.ofReal ((deriv (fun s ↦ deriv aCosm s / aCosm s) t * ωCosm t ^ 2 +
          2 * (deriv aCosm t / aCosm t) ^ 2 * 0 ^ 2) /
          ((deriv aCosm t / aCosm t) * ωCosm t ^ 2)) +
        2 * Complex.I * Complex.ofReal (ωCosm t / aCosm t)) * deriv αCosm t +
        Complex.ofReal
          (((deriv aCosm t / aCosm t) * (ωCosm t ^ 2 - 0 ^ 2) / (2 * ωCosm t ^ 2)) ^ 2) *
          αCosm t := fun t ↦ by
    have hH_ne : deriv aCosm t / aCosm t ≠ 0 := by
      simp [aCosm, (Real.exp_pos t).ne']
    exact secondOrderBogoliubov_alpha_eq Real.continuous_exp haCosm_pos
      Real.contDiff_exp.contDiffAt one_ne_zero hH_ne
      (Eventually.of_forall fun s ↦ (hode_cosm s).1) (hode_cosm t).2
  have haConf_on : ∀ η ∈ Iio (-1 / 10 : ℝ), aConf η = -η⁻¹ := fun η hη ↦ by
    have hle : (1 / 10 : ℝ) ≤ -η := by linarith [mem_Iio.mp hη]
    dsimp only [aConf]; rw [max_eq_left hle, inv_neg]
  have hωConf_on : ∀ η ∈ Iio (-1 / 10 : ℝ), ωConf η = -η⁻¹ := fun η hη ↦ by
    have hneg : η < 0 := lt_trans (mem_Iio.mp hη) (by norm_num)
    have hpos : 0 ≤ -η⁻¹ := by rw [← inv_neg]; exact (inv_pos.mpr (neg_pos.mpr hneg)).le
    dsimp only [ωConf]
    rw [modeFreq_apply, haConf_on η hη,
      show (0 : ℝ) ^ 2 + 1 ^ 2 * (-η⁻¹) ^ 2 = (-η⁻¹) ^ 2 by ring, Real.sqrt_sq hpos]
  have hω_pos_on : ∀ η ∈ Iio (-1 / 10 : ℝ), 0 < ωConf η := fun η hη ↦ by
    rw [hωConf_on η hη, ← inv_neg]; exact inv_pos.mpr (by linarith [mem_Iio.mp hη])
  have hconsist : ∀ η ∈ Iio (-1 / 10 : ℝ),
      aCosm (tConf η) = aConf η ∧ HasDerivAt tConf (aConf η) η := fun η hη ↦ by
    have hη_neg : η < 0 := lt_trans (mem_Iio.mp hη) (by norm_num)
    have hlog := ((hasDerivAt_id η).neg.log (neg_ne_zero.mpr hη_neg.ne)).neg
    rw [haConf_on η hη]
    refine ⟨?_, hlog.congr_deriv (by dsimp; field_simp [hη_neg.ne])⟩
    dsimp only [aCosm, tConf]
    rw [Real.exp_neg, Real.exp_log (neg_pos.mpr hη_neg), inv_neg]
  have hωConf_cont : Continuous ωConf := by
    have ha_cont : Continuous aConf :=
      (continuous_neg.max continuous_const).inv₀ fun η ↦ (hmax_pos η).ne'
    exact (continuous_const.add (continuous_const.mul (ha_cont.pow 2))).sqrt
  have hωConf_deriv : ∀ η ∈ Iio (-1 / 10 : ℝ),
      HasDerivAt ωConf (η ^ (-2 : ℤ)) η := fun η hη ↦ by
    have hη_neg : η < 0 := lt_trans (mem_Iio.mp hη) (by norm_num)
    have hinv : HasDerivAt (fun x ↦ -x⁻¹) (η ^ (-2 : ℤ)) η :=
      (hasDerivAt_inv hη_neg.ne).neg.congr_deriv (by rw [zpow_neg, zpow_two, neg_neg, sq])
    exact hinv.congr_of_eventuallyEq ((isOpen_Iio.eventually_mem hη).mono hωConf_on)
  have hint_conf : ∀ η ∈ Iio (-1 / 10 : ℝ), ∫ τ in (-1 : ℝ)..η, ωConf τ = tConf η := fun η hη ↦ by
    have hsub : uIcc (-1 : ℝ) η ⊆ Iio (-1 / 10 : ℝ) := fun τ hτ ↦ mem_Iio.mpr <| by
      rcases mem_uIcc.mp hτ with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith [mem_Iio.mp hη]
    have hd : ∀ τ ∈ uIcc (-1 : ℝ) η, HasDerivAt tConf (ωConf τ) τ := fun τ hτ ↦ by
      have hcons := (hconsist τ (hsub hτ)).2
      rwa [haConf_on τ (hsub hτ), ← hωConf_on τ (hsub hτ)] at hcons
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hωConf_cont.intervalIntegrable (-1) η)]
    simp [tConf]
  have hode_conf : ∀ η ∈ Iio (-1 / 10 : ℝ),
      HasDerivAt αConf
        (↑(deriv ωConf η / (2 * ωConf η)) *
          Complex.exp (2 * Complex.I * ↑(∫ τ in (-1 : ℝ)..η, ωConf τ)) * βConf η) η ∧
      HasDerivAt βConf
        (↑(deriv ωConf η / (2 * ωConf η)) *
          Complex.exp (-2 * Complex.I * ↑(∫ τ in (-1 : ℝ)..η, ωConf τ)) * αConf η) η :=
    fun η hη ↦ by
      have hη_neg : η < 0 := lt_trans (mem_Iio.mp hη) (by norm_num)
      have hrate : deriv ωConf η / (2 * ωConf η) = (1 / 2 : ℝ) * aConf η := by
        rw [(hωConf_deriv η hη).deriv, hωConf_on η hη, haConf_on η hη, zpow_neg]
        norm_cast; field_simp [hη_neg.ne]
      have ht := (hconsist η hη).2
      rw [hint_conf η hη, hrate]
      exact ⟨((hdαCosm (tConf η)).scomp η ht).congr_deriv (by
          rw [Complex.real_smul, Complex.ofReal_mul]; dsimp [βConf, βCosm, μ]; ring),
        ((hdβCosm (tConf η)).scomp η ht).congr_deriv (by
          rw [Complex.real_smul, Complex.ofReal_mul]; dsimp [αConf, αCosm, μ]; ring)⟩
  have hmode_conf : ∀ η ∈ Iio (-1 / 10 : ℝ),
      iteratedDeriv 2 χConf η + (ωConf η : ℂ) ^ 2 * χConf η = 0 := fun η hη ↦
    modeEq_of_bogoliubov hωConf_cont (hω_pos_on η hη)
      ((isOpen_Iio.eventually_mem hη).mono fun s hs ↦
        (hωConf_deriv s hs).congr_deriv (hωConf_deriv s hs).deriv.symm)
      (Eventually.of_forall fun _ ↦ rfl)
      ((isOpen_Iio.eventually_mem hη).mono fun s hs ↦ (hode_conf s hs).1)
      ((isOpen_Iio.eventually_mem hη).mono fun s hs ↦ (hode_conf s hs).2)
  have hη₁_mem : η₁ ∈ Iio (-1 / 10 : ℝ) := by
    rw [mem_Iio]; dsimp [η₁]; linarith [exp_neg_one_gt_tenth]
  have ht₁ : tConf η₁ = 1 := by
    dsimp [tConf, η₁]; rw [neg_neg, Real.log_exp]; ring
  have hμ_pos : 0 < μ := by positivity
  have hμ_lt_pi : μ < Real.pi := by
    have h3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    dsimp [μ]; linarith [Real.pi_gt_three]
  have hsinμ : Real.sin μ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hμ_pos hμ_lt_pi).ne'
  have hβ1_ne : βCosm 1 ≠ 0 := by
    dsimp [βCosm]
    refine mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr ?_)
    have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    simpa [mul_one] using div_ne_zero hsinμ hsq3
  have hβη₁_ne : βConf η₁ ≠ 0 := by dsimp [βConf]; rw [ht₁]; exact hβ1_ne
  have hsin2 : Real.sin 2 ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])).ne'
  have hconformal_ne :
      deriv αConf η₁ ≠ printedBogoliubovConformalAlphaDeriv ωConf (-1) η₁ βConf := by
    have hω'_ne : η₁ ^ (-2 : ℤ) ≠ 0 :=
      zpow_ne_zero (-2) (by dsimp [η₁]; exact neg_ne_zero.mpr (Real.exp_ne_zero _))
    have h12 : ∀ᶠ s in 𝓝 η₁, HasDerivAt χConf (-Complex.I * ↑(ωConf s) *
        (αConf s * adiabaticModePlus ωConf (-1) s -
          βConf s * adiabaticModeMinus ωConf (-1) s)) s := by
      filter_upwards [isOpen_Iio.eventually_mem hη₁_mem] with s hs
      have hsω_pos : 0 < ωConf s := hω_pos_on s hs
      have hφp := hasDerivAt_adiabaticModePlus (ηi := -1) hωConf_cont hsω_pos (hωConf_deriv s hs)
      have hφm := hasDerivAt_adiabaticModeMinus (ηi := -1) hωConf_cont hsω_pos (hωConf_deriv s hs)
      have hmp : Complex.exp (2 * Complex.I * ↑(∫ τ in (-1 : ℝ)..s, ωConf τ)) *
          adiabaticModePlus ωConf (-1) s = adiabaticModeMinus ωConf (-1) s := by
        rw [← adiabaticModeMinus_div_adiabaticModePlus hsω_pos,
          div_mul_cancel₀ _ (adiabaticModePlus_ne_zero hsω_pos)]
      have hpm : Complex.exp (-2 * Complex.I * ↑(∫ τ in (-1 : ℝ)..s, ωConf τ)) *
          adiabaticModeMinus ωConf (-1) s = adiabaticModePlus ωConf (-1) s := by
        rw [← adiabaticModePlus_div_adiabaticModeMinus hsω_pos,
          div_mul_cancel₀ _ (adiabaticModeMinus_ne_zero hsω_pos)]
      refine (((hode_conf s hs).1.mul hφp).add ((hode_conf s hs).2.mul hφm)).congr_deriv ?_
      rw [(hωConf_deriv s hs).deriv]
      linear_combination ↑(s ^ (-2 : ℤ) / (2 * ωConf s)) * βConf s * hmp +
        ↑(s ^ (-2 : ℤ) / (2 * ωConf s)) * αConf s * hpm
    have hdα := (hode_conf η₁ hη₁_mem).1
    have hneq := bogoliubov_printed_eq13_incompatible hωConf_cont (hω_pos_on η₁ hη₁_mem)
      (hωConf_deriv η₁ hη₁_mem) hω'_ne
      (by rw [hint_conf η₁ hη₁_mem, ht₁, mul_one]; exact hsin2) hβη₁_ne
      hdα (hode_conf η₁ hη₁_mem).2 (Eventually.of_forall fun _ ↦ rfl) h12
      (hmode_conf η₁ hη₁_mem)
    rw [hdα.deriv]; exact hneq
  have hcosmic_ne :
      deriv αCosm 1 ≠ printedBogoliubovCosmicAlphaDeriv 0 1 aCosm 0 1 βCosm := by
    rw [(hode_cosm 1).1.deriv, printedBogoliubovCosmicAlphaDeriv_apply, hωCosm_rate, hint_cosm]
    intro heq
    have hdiff : ↑(1 / 2 : ℝ) *
        (Complex.exp (2 * Complex.I * ↑(1 : ℝ)) - Complex.exp (-2 * Complex.I * ↑(1 : ℝ))) *
          βCosm 1 = 0 := by linear_combination heq
    rw [exp_two_mul_I_sub_neg] at hdiff
    have hne : (↑(1 / 2 : ℝ) : ℂ) * (2 * Complex.I * ↑(Real.sin (2 * 1))) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num))
        (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
          (Complex.ofReal_ne_zero.mpr (by simpa using hsin2)))
    exact hβ1_ne ((mul_eq_zero.mp hdiff).resolve_left hne)
  exact ⟨haCosm_pos, haConf_pos, hconsist, ⟨hα0, hβ0, hwronsk⟩, hode_cosm, h93a, hmode_conf,
    ⟨hη₁_mem, ht₁, hβ1_ne, hβη₁_ne⟩, ⟨hcosmic_ne, hconformal_ne⟩⟩

end Erratum1BogoliubovSigns

/-! ### 2. Erratum 2: Stiff-Matter Limit and `G_3` Argument (`main.tex:465–476`) -/

section Erratum2StiffLimitAndG3

/-- Literal printed stiff-matter scale-ratio formula `G_∞` in Eq. `(38)` (`main.tex:467`), which
prints `4 Θ₂²` inside the radical instead of `4 Θ₂ Θ₁²`. -/
@[expose] noncomputable def printedScaleRatioAfterInfty (Θ₁ Θ₂ : ℝ) : ℝ :=
  (Real.sqrt (Θ₁ ^ 4 + 4 * Θ₂ ^ 2) - Θ₁ ^ 2) / (2 * Θ₁ ^ 2)

/-- Function-level unfolding of `printedScaleRatioAfterInfty`. -/
lemma printedScaleRatioAfterInfty_def :
    printedScaleRatioAfterInfty =
      fun Θ₁ Θ₂ ↦ (Real.sqrt (Θ₁ ^ 4 + 4 * Θ₂ ^ 2) - Θ₁ ^ 2) / (2 * Θ₁ ^ 2) := rfl

/-- Pointwise evaluation of `printedScaleRatioAfterInfty`. -/
@[simp, grind =]
lemma printedScaleRatioAfterInfty_apply (Θ₁ Θ₂ : ℝ) :
    printedScaleRatioAfterInfty Θ₁ Θ₂ =
      (Real.sqrt (Θ₁ ^ 4 + 4 * Θ₂ ^ 2) - Θ₁ ^ 2) / (2 * Θ₁ ^ 2) := rfl

/-- Literal printed stiff-matter reheating temperature `T_reh(∞)` in Eq. `(39)` (`main.tex:472`),
which prints `4 Θ₂²` inside the radical instead of `4 Θ₂ Θ₁²`. -/
@[expose] noncomputable def printedReheatingTempAfterInfty (gReh Θ₁ Θ₂ H_END Mpl : ℝ) : ℝ :=
  (45 * (Real.sqrt (Θ₁ ^ 4 + 4 * Θ₂ ^ 2) - Θ₁ ^ 2) / (Real.pi ^ 2 * gReh)) ^ ((1 : ℝ) / 4) *
    Real.sqrt (H_END * Mpl)

/-- Function-level unfolding of `printedReheatingTempAfterInfty`. -/
lemma printedReheatingTempAfterInfty_def :
    printedReheatingTempAfterInfty = fun gReh Θ₁ Θ₂ H_END Mpl ↦
      (45 * (Real.sqrt (Θ₁ ^ 4 + 4 * Θ₂ ^ 2) - Θ₁ ^ 2) / (Real.pi ^ 2 * gReh)) ^ ((1 : ℝ) / 4) *
        Real.sqrt (H_END * Mpl) := rfl

/-- Pointwise evaluation of `printedReheatingTempAfterInfty`. -/
@[simp, grind =]
lemma printedReheatingTempAfterInfty_apply (gReh Θ₁ Θ₂ H_END Mpl : ℝ) :
    printedReheatingTempAfterInfty gReh Θ₁ Θ₂ H_END Mpl =
      (45 * (Real.sqrt (Θ₁ ^ 4 + 4 * Θ₂ ^ 2) - Θ₁ ^ 2) / (Real.pi ^ 2 * gReh)) ^ ((1 : ℝ) / 4) *
        Real.sqrt (H_END * Mpl) := rfl

/-- General falsification of Eq. `(38)`: whenever `0 < Θ₁`, `0 < Θ₂`, and `Θ₂ ≠ Θ₁ ^ 2`,
`printedScaleRatioAfterInfty Θ₁ Θ₂` differs from `scaleRatioAfterInfty Θ₁ Θ₂` and fails
`y² + y - Θ₂ Θ₁⁻² = 0`. -/
lemma printedScaleRatioAfterInfty_ne_of_ne_sq {Θ₁ Θ₂ : ℝ} (h₁ : 0 < Θ₁) (h₂ : 0 < Θ₂)
    (hne : Θ₂ ≠ Θ₁ ^ 2) :
    printedScaleRatioAfterInfty Θ₁ Θ₂ ≠ scaleRatioAfterInfty Θ₁ Θ₂ ∧
      printedScaleRatioAfterInfty Θ₁ Θ₂ ^ 2 + printedScaleRatioAfterInfty Θ₁ Θ₂ -
        Θ₂ * Θ₁ ^ (-2 : ℝ) ≠ 0 := by
  have hfail : printedScaleRatioAfterInfty Θ₁ Θ₂ ^ 2 + printedScaleRatioAfterInfty Θ₁ Θ₂ -
      Θ₂ * Θ₁ ^ (-2 : ℝ) ≠ 0 := by
    rw [printedScaleRatioAfterInfty_apply, show (-2 : ℝ) = -(2 : ℝ) by norm_num,
      Real.rpow_neg h₁.le, Real.rpow_two]
    set s := Real.sqrt (Θ₁ ^ 4 + 4 * Θ₂ ^ 2)
    have hs2 : s ^ 2 = Θ₁ ^ 4 + 4 * Θ₂ ^ 2 := Real.sq_sqrt (by positivity)
    have hΘ₁2 : Θ₁ ^ 2 ≠ 0 := (sq_pos_of_pos h₁).ne'
    have hcalc : ((s - Θ₁ ^ 2) / (2 * Θ₁ ^ 2)) ^ 2 + (s - Θ₁ ^ 2) / (2 * Θ₁ ^ 2) -
        Θ₂ * (Θ₁ ^ 2)⁻¹ = (4 * Θ₂ * (Θ₂ - Θ₁ ^ 2)) / (4 * Θ₁ ^ 4) := by
      calc _ = (s ^ 2 - Θ₁ ^ 4 - 4 * Θ₂ * Θ₁ ^ 2) / (4 * Θ₁ ^ 4) := by
            field_simp [hΘ₁2]; ring
        _ = (4 * Θ₂ * (Θ₂ - Θ₁ ^ 2)) / (4 * Θ₁ ^ 4) := by rw [hs2]; ring
    rw [hcalc]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h₂.ne') (sub_ne_zero.mpr hne))
      (by positivity)
  refine ⟨fun heq ↦ hfail ?_, hfail⟩
  rw [heq]; exact scaleRatioAfterInfty_sq_add h₁ h₂.le

/-- Concrete post-domination counterexample to Eq. `(38)` (`main.tex:467`) at `Θ₁ = 1 / 2`,
`Θ₂ = 1 / 8` (`0 < Θ₁ < 1`, `0 < Θ₂ ≤ 2 Θ₁²`): `printedScaleRatioAfterInfty` fails the stiff-matter
Friedmann quadratic `y² + y - Θ₂ Θ₁⁻² = 0` and disagrees with `scaleRatioAfterInfty`. -/
theorem erratum_G_infty_eq38_false :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 8 ∧
      (1 / 8 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ 2 ∧
      printedScaleRatioAfterInfty (1 / 2) (1 / 8) ≠ scaleRatioAfterInfty (1 / 2) (1 / 8) ∧
      printedScaleRatioAfterInfty (1 / 2) (1 / 8) ^ 2 +
        printedScaleRatioAfterInfty (1 / 2) (1 / 8) - (1 / 8) * (1 / 2) ^ (-2 : ℝ) ≠ 0 ∧
      scaleRatioAfterInfty (1 / 2) (1 / 8) ^ 2 + scaleRatioAfterInfty (1 / 2) (1 / 8) -
        (1 / 8) * (1 / 2) ^ (-2 : ℝ) = 0 := by
  obtain ⟨hne, hfail⟩ :=
    printedScaleRatioAfterInfty_ne_of_ne_sq (Θ₁ := 1 / 2) (Θ₂ := 1 / 8) (by norm_num) (by norm_num)
      (by norm_num)
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hne, hfail,
    scaleRatioAfterInfty_sq_add (by norm_num) (by norm_num)⟩

/-- Concrete post-domination counterexample to Eq. `(39)` (`main.tex:472`) at `gReh = gRehSM`,
`Θ₁ = 1 / 2`, `Θ₂ = 1 / 8`, `H_END = 1`, `Mpl = 1`: `printedReheatingTempAfterInfty` disagrees with
the repaired `reheatingTempAfterInfty`. -/
theorem erratum_reheatingTempAfterInfty_eq39_false :
    0 < gRehSM ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 8 ∧
      (1 / 8 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ 2 ∧
      printedReheatingTempAfterInfty gRehSM (1 / 2) (1 / 8) 1 1 ≠
        reheatingTempAfterInfty gRehSM (1 / 2) (1 / 8) 1 1 := by
  refine ⟨gRehSM_pos, by norm_num, by norm_num, by norm_num, by norm_num, fun heq ↦ ?_⟩
  rw [printedReheatingTempAfterInfty_apply, reheatingTempAfterInfty_apply] at heq
  have hrpow :
      (45 * (Real.sqrt ((1 / 2 : ℝ) ^ 4 + 4 * (1 / 8) ^ 2) - (1 / 2) ^ 2) /
          (Real.pi ^ 2 * gRehSM)) ^ ((1 : ℝ) / 4) =
        (45 * (Real.sqrt ((1 / 2 : ℝ) ^ 4 + 4 * (1 / 8) * (1 / 2) ^ 2) - (1 / 2) ^ 2) /
          (Real.pi ^ 2 * gRehSM)) ^ ((1 : ℝ) / 4) :=
    mul_right_cancel₀ (by norm_num : Real.sqrt (1 * 1 : ℝ) ≠ 0) heq
  have hg := gRehSM_pos
  have h1_nn : 0 ≤ 45 * (Real.sqrt ((1 / 2 : ℝ) ^ 4 + 4 * (1 / 8) ^ 2) - (1 / 2) ^ 2) /
      (Real.pi ^ 2 * gRehSM) := by
    refine div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ?_)) (by positivity)
    rw [Real.le_sqrt (by positivity) (by positivity)]; norm_num
  have h2_nn : 0 ≤ 45 * (Real.sqrt ((1 / 2 : ℝ) ^ 4 + 4 * (1 / 8) * (1 / 2) ^ 2) - (1 / 2) ^ 2) /
      (Real.pi ^ 2 * gRehSM) := by
    refine div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ?_)) (by positivity)
    rw [Real.le_sqrt (by positivity) (by positivity)]; norm_num
  have hin := (Real.rpow_left_inj h1_nn h2_nn (by norm_num : (1 : ℝ) / 4 ≠ 0)).mp hrpow
  have hden : Real.pi ^ 2 * gRehSM ≠ 0 := by positivity
  have hs : Real.sqrt ((1 / 2 : ℝ) ^ 4 + 4 * (1 / 8) ^ 2) =
      Real.sqrt ((1 / 2 : ℝ) ^ 4 + 4 * (1 / 8) * (1 / 2) ^ 2) := by
    have hmul := congrArg (· * (Real.pi ^ 2 * gRehSM)) hin
    rw [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at hmul
    linarith
  have hsq : Real.sqrt ((1 / 2 : ℝ) ^ 4 + 4 * (1 / 8) ^ 2) ^ 2 =
      Real.sqrt ((1 / 2 : ℝ) ^ 4 + 4 * (1 / 8) * (1 / 2) ^ 2) ^ 2 := by rw [hs]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  norm_num at hsq

/-- Counterexample to the printed `G_3` argument `Θ₁ Θ₂⁻³` (`main.tex:475`) at `Θ₁ = 1 / 2`,
`Θ₂ = 1 / 8`: `Θ₁ Θ₂⁻³ = 256 ≠ 1 = Θ₂ Θ₁⁻³`, so `scaleRatioAfterThree (Θ₁ Θ₂⁻³)` fails
`friedmannAfterPoly 3 (Θ₂ Θ₁⁻³) y = 0` while `scaleRatioAfterThree (Θ₂ Θ₁⁻³)` solves it. -/
theorem erratum_G3_arg_eq_false :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 8 ∧
      (1 / 8 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (2 * (3 : ℝ) / (3 - 1)) ∧
      (4 : ℝ) / 27 * (1 / 2 : ℝ) ^ 3 ≤ 1 / 8 ∧
      (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (-3 : ℝ) = 256 ∧
      (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (-3 : ℝ) = 1 ∧
      friedmannAfterPoly 3 ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (-3 : ℝ))
        (scaleRatioAfterThree ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (-3 : ℝ))) ≠ 0 ∧
      friedmannAfterPoly 3 ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (-3 : ℝ))
        (scaleRatioAfterThree ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (-3 : ℝ))) = 0 ∧
      scaleRatioAfterThree ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (-3 : ℝ)) ≠
        scaleRatioAfterThree ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (-3 : ℝ)) := by
  have hp : (2 * (3 : ℝ) / (3 - 1)) = (3 : ℕ) := by norm_num
  have h256 : (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (-3 : ℝ) = 256 := by norm_num
  have h1 : (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (-3 : ℝ) = 1 := by norm_num
  have hspec_bad := scaleRatioAfterThree_spec (z := 256) (by norm_num)
  have hspec_good := scaleRatioAfterThree_spec (z := 1) (by norm_num)
  rw [friedmannAfterPoly_apply] at hspec_bad
  have hfail : friedmannAfterPoly 3 ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (-3 : ℝ))
      (scaleRatioAfterThree ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (-3 : ℝ))) ≠ 0 := by
    rw [h256, h1, friedmannAfterPoly_apply]; linarith
  refine ⟨by norm_num, by norm_num, by norm_num, by rw [hp]; norm_num, by norm_num, h256, h1, hfail,
    by rw [h1]; exact hspec_good, fun heq ↦ hfail ?_⟩
  rw [heq, h1]; exact hspec_good

end Erratum2StiffLimitAndG3

/-! ### 3. Erratum 3: `α`-Attractor Prefactor and `ε = 1` Solutions (`main.tex:677, 705, 709`) -/

section Erratum3AlphaAttractors

/-- Literal printed `α`-attractor potential `V_n(φ) = λ M_pl (√6 tanh(φ / (√6 M_pl)))^(2n)` in
Eq. `(63)` (`main.tex:677`), with `M_pl` instead of `M_pl⁴`. -/
@[expose] noncomputable def printedAlphaAttractorPotential (lam Mpl : ℝ) (n : ℕ) (φ : ℝ) : ℝ :=
  lam * Mpl * (Real.sqrt 6 * Real.tanh (φ / (Real.sqrt 6 * Mpl))) ^ (2 * n)

/-- Function-level unfolding of `printedAlphaAttractorPotential`. -/
lemma printedAlphaAttractorPotential_def (lam Mpl : ℝ) (n : ℕ) :
    printedAlphaAttractorPotential lam Mpl n = fun φ ↦
      lam * Mpl * (Real.sqrt 6 * Real.tanh (φ / (Real.sqrt 6 * Mpl))) ^ (2 * n) := rfl

/-- Pointwise evaluation of `printedAlphaAttractorPotential`. -/
@[simp, grind =]
lemma printedAlphaAttractorPotential_apply (lam Mpl : ℝ) (n : ℕ) (φ : ℝ) :
    printedAlphaAttractorPotential lam Mpl n φ =
      lam * Mpl * (Real.sqrt 6 * Real.tanh (φ / (Real.sqrt 6 * Mpl))) ^ (2 * n) := rfl

/-- Literal printed value `(18 + 2 n² - 6 √(9 + 2 n²)) / (2 n²)` for `tanh²(φ_END / (√6 M_pl))`
in `main.tex:709–717`. -/
@[expose] noncomputable def printedAlphaAttractorEndRatio (n : ℝ) : ℝ :=
  (18 + 2 * n ^ 2 - 6 * Real.sqrt (9 + 2 * n ^ 2)) / (2 * n ^ 2)

/-- Function-level unfolding of `printedAlphaAttractorEndRatio`. -/
lemma printedAlphaAttractorEndRatio_def :
    printedAlphaAttractorEndRatio =
      fun n ↦ (18 + 2 * n ^ 2 - 6 * Real.sqrt (9 + 2 * n ^ 2)) / (2 * n ^ 2) := rfl

/-- Pointwise evaluation of `printedAlphaAttractorEndRatio`. -/
@[simp, grind =]
lemma printedAlphaAttractorEndRatio_apply (n : ℝ) :
    printedAlphaAttractorEndRatio n =
      (18 + 2 * n ^ 2 - 6 * Real.sqrt (9 + 2 * n ^ 2)) / (2 * n ^ 2) := rfl

/-- Repaired exact value `(3 + 2 n² - √(9 + 12 n²)) / (2 n²)` for `tanh²(φ_END / (√6 M_pl))`
obtained from `sinh²(2 φ_END / (√6 M_pl)) = 4 n² / 3`. -/
@[expose] noncomputable def repairedAlphaAttractorEndRatio (n : ℝ) : ℝ :=
  (3 + 2 * n ^ 2 - Real.sqrt (9 + 12 * n ^ 2)) / (2 * n ^ 2)

/-- Function-level unfolding of `repairedAlphaAttractorEndRatio`. -/
lemma repairedAlphaAttractorEndRatio_def :
    repairedAlphaAttractorEndRatio =
      fun n ↦ (3 + 2 * n ^ 2 - Real.sqrt (9 + 12 * n ^ 2)) / (2 * n ^ 2) := rfl

/-- Pointwise evaluation of `repairedAlphaAttractorEndRatio`. -/
@[simp, grind =]
lemma repairedAlphaAttractorEndRatio_apply (n : ℝ) :
    repairedAlphaAttractorEndRatio n =
      (3 + 2 * n ^ 2 - Real.sqrt (9 + 12 * n ^ 2)) / (2 * n ^ 2) := rfl

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

/-- Counterexample to Eq. `(63)` (`main.tex:677`): `printedAlphaAttractorPotential` disagrees with
`alphaAttractorPotential` whenever `λ ≠ 0`, `0 < M_pl`, `M_pl ≠ 1`, `0 < φ`, and concretely at
`λ = 1`, `M_pl = 2`, `n = 4`, `φ = 1`. -/
theorem erratum_alphaAttractor_eq63_dim_false :
    (∀ {lam Mpl φ : ℝ} {n : ℕ}, lam ≠ 0 → 0 < Mpl → Mpl ≠ 1 → 0 < φ →
      printedAlphaAttractorPotential lam Mpl n φ ≠ alphaAttractorPotential lam Mpl n φ) ∧
      printedAlphaAttractorPotential 1 2 4 1 ≠ alphaAttractorPotential 1 2 4 1 := by
  have hgen : ∀ {lam Mpl φ : ℝ} {n : ℕ}, lam ≠ 0 → 0 < Mpl → Mpl ≠ 1 → 0 < φ →
      printedAlphaAttractorPotential lam Mpl n φ ≠ alphaAttractorPotential lam Mpl n φ := by
    intro lam Mpl φ n hlam hM_pos hM_ne hφ heq
    rw [printedAlphaAttractorPotential_apply, alphaAttractorPotential_apply] at heq
    have ht : 0 < Real.sqrt 6 * Real.tanh (φ / (Real.sqrt 6 * Mpl)) :=
      mul_pos (Real.sqrt_pos.mpr (by norm_num)) (tanh_pos_of_pos (div_pos hφ (by positivity)))
    have hpow_ne : (Real.sqrt 6 * Real.tanh (φ / (Real.sqrt 6 * Mpl))) ^ (2 * n) ≠ 0 :=
      (pow_pos ht (2 * n)).ne'
    have hM_eq : Mpl = Mpl ^ 4 := mul_left_cancel₀ hlam (by
      simpa [mul_assoc] using mul_right_cancel₀ hpow_ne heq)
    have hdiff : Mpl * (Mpl - 1) * (Mpl ^ 2 + Mpl + 1) = 0 := by nlinarith
    have hquad : Mpl ^ 2 + Mpl + 1 ≠ 0 := by positivity
    exact hM_ne (sub_eq_zero.mp ((mul_eq_zero.mp
      ((mul_eq_zero.mp hdiff).resolve_right hquad)).resolve_left hM_pos.ne'))
  exact ⟨hgen, hgen one_ne_zero (by norm_num) (by norm_num) one_pos⟩

private lemma alphaAttractor_slowRollEpsilon_eq {lam Mpl φ : ℝ} {n : ℕ}
    (hlam : lam ≠ 0) (hM : 0 < Mpl) (hn : 1 ≤ n) (hφ : 0 < φ) :
    slowRollEpsilon Mpl (alphaAttractorPotential lam Mpl n)
        (deriv (alphaAttractorPotential lam Mpl n)) φ =
      4 * (n : ℝ) ^ 2 / (3 * Real.sinh (2 * φ / (Real.sqrt 6 * Mpl)) ^ 2) := by
  let c := Real.sqrt 6 * Mpl
  have hc_pos : 0 < c := by positivity
  let u : ℝ → ℝ := fun x ↦ x / c
  have hu_pos : 0 < u φ := div_pos hφ hc_pos
  have hu_deriv : HasDerivAt u c⁻¹ φ := ((hasDerivAt_id φ).div_const c).congr_deriv (one_div c)
  have hth_at : HasDerivAt Real.tanh (1 / Real.cosh (u φ) ^ 2) (u φ) := by
    have h : HasDerivAt (fun x ↦ Real.sinh x / Real.cosh x)
        ((Real.cosh (u φ) * Real.cosh (u φ) - Real.sinh (u φ) * Real.sinh (u φ)) /
          Real.cosh (u φ) ^ 2) (u φ) :=
      (Real.hasDerivAt_sinh (u φ)).div (Real.hasDerivAt_cosh (u φ)) (Real.cosh_pos (u φ)).ne'
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦
      Real.tanh_eq_sinh_div_cosh x)).congr_deriv ?_
    rw [show Real.cosh (u φ) * Real.cosh (u φ) - Real.sinh (u φ) * Real.sinh (u φ) =
      Real.cosh (u φ) ^ 2 - Real.sinh (u φ) ^ 2 by ring, Real.cosh_sq_sub_sinh_sq]
  have hbase : HasDerivAt (fun x ↦ Real.sqrt 6 * Real.tanh (u x))
      (Real.sqrt 6 * (c⁻¹ / Real.cosh (u φ) ^ 2)) φ :=
    ((hth_at.comp φ hu_deriv).const_mul (Real.sqrt 6)).congr_deriv (by ring)
  have hV_deriv : HasDerivAt (alphaAttractorPotential lam Mpl n)
      (lam * Mpl ^ 4 * ((2 * n : ℝ) * (Real.sqrt 6 * Real.tanh (u φ)) ^ (2 * n - 1) *
        (Real.sqrt 6 * (c⁻¹ / Real.cosh (u φ) ^ 2)))) φ := by
    simpa [alphaAttractorPotential_def, u, c, Nat.cast_mul, Nat.cast_ofNat] using
      (hbase.pow (2 * n)).const_mul (lam * Mpl ^ 4)
  have hV_pos : 0 < Real.sqrt 6 * Real.tanh (u φ) :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (tanh_pos_of_pos hu_pos)
  have hpow_ne : (Real.sqrt 6 * Real.tanh (u φ)) ^ (2 * n) ≠ 0 := (pow_pos hV_pos (2 * n)).ne'
  have hpow_eq : (Real.sqrt 6 * Real.tanh (u φ)) ^ (2 * n - 1) *
      (Real.sqrt 6 * Real.tanh (u φ)) = (Real.sqrt 6 * Real.tanh (u φ)) ^ (2 * n) := by
    have h2n : 2 * n - 1 + 1 = 2 * n := by omega
    rw [← pow_succ, h2n]
  have hratio : deriv (alphaAttractorPotential lam Mpl n) φ /
      alphaAttractorPotential lam Mpl n φ =
      4 * (n : ℝ) / (Real.sqrt 6 * Mpl * Real.sinh (2 * u φ)) := by
    rw [hV_deriv.deriv, alphaAttractorPotential_apply]
    change (lam * Mpl ^ 4 * ((2 * n : ℝ) * (Real.sqrt 6 * Real.tanh (u φ)) ^ (2 * n - 1) *
        (Real.sqrt 6 * (c⁻¹ / Real.cosh (u φ) ^ 2)))) /
      (lam * Mpl ^ 4 * (Real.sqrt 6 * Real.tanh (u φ)) ^ (2 * n)) = _
    have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hch : Real.cosh (u φ) ≠ 0 := (Real.cosh_pos (u φ)).ne'
    have hsh : Real.sinh (u φ) ≠ 0 := (Real.sinh_pos_iff.mpr hu_pos).ne'
    rw [← hpow_eq, Real.sinh_two_mul (u φ)]
    calc _ = (2 * (n : ℝ) * (Real.sqrt 6 * (c⁻¹ / Real.cosh (u φ) ^ 2))) /
          (Real.sqrt 6 * Real.tanh (u φ)) := by field_simp [hlam, hM.ne', hV_pos.ne', hpow_ne]
      _ = 4 * (n : ℝ) / (Real.sqrt 6 * Mpl * (2 * Real.sinh (u φ) * Real.cosh (u φ))) := by
            rw [Real.tanh_eq_sinh_div_cosh (u φ)]; dsimp [c]
            field_simp [hs6, hM.ne', hch, hsh]; ring
  rw [slowRollEpsilon_apply, hratio]
  have hs6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsh2 : Real.sinh (2 * u φ) ≠ 0 := (Real.sinh_pos_iff.mpr (by linarith)).ne'
  rw [show 2 * φ / (Real.sqrt 6 * Mpl) = 2 * u φ by dsimp [u, c]; ring]
  field_simp [hM.ne', hs6, hsh2]
  rw [hs6_sq]; ring

/-- Counterexample to `main.tex:705`: any `φ > 0` satisfying the printed condition
`sinh²(2 φ / (√6 M_pl)) = 2 n² / 9` yields `ε(φ) = 6 ≠ 1`, with an explicit `φ_printed > 0`
witness; meanwhile, the repaired `sinh²(2 φ_END / (√6 M_pl)) = 4 n² / 3` yields `ε(φ_END) = 1`. -/
theorem erratum_alphaAttractor_line705_false {lam Mpl : ℝ} {n : ℕ}
    (hlam : lam ≠ 0) (hM : 0 < Mpl) (hn : 1 ≤ n) :
    (∀ φ > 0, Real.sinh (2 * φ / (Real.sqrt 6 * Mpl)) ^ 2 = 2 * (n : ℝ) ^ 2 / 9 →
      slowRollEpsilon Mpl (alphaAttractorPotential lam Mpl n)
        (deriv (alphaAttractorPotential lam Mpl n)) φ = 6) ∧
    (∃ φ > 0, Real.sinh (2 * φ / (Real.sqrt 6 * Mpl)) ^ 2 = 2 * (n : ℝ) ^ 2 / 9 ∧
      slowRollEpsilon Mpl (alphaAttractorPotential lam Mpl n)
        (deriv (alphaAttractorPotential lam Mpl n)) φ = 6) ∧
    (∃ φ_end > 0, Real.sinh (2 * φ_end / (Real.sqrt 6 * Mpl)) ^ 2 = 4 * (n : ℝ) ^ 2 / 3 ∧
      slowRollEpsilon Mpl (alphaAttractorPotential lam Mpl n)
        (deriv (alphaAttractorPotential lam Mpl n)) φ_end = 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprinted : ∀ φ > 0, Real.sinh (2 * φ / (Real.sqrt 6 * Mpl)) ^ 2 = 2 * (n : ℝ) ^ 2 / 9 →
      slowRollEpsilon Mpl (alphaAttractorPotential lam Mpl n)
        (deriv (alphaAttractorPotential lam Mpl n)) φ = 6 := by
    intro φ hφ hsinh
    rw [alphaAttractor_slowRollEpsilon_eq hlam hM hn hφ, hsinh]
    field_simp [hn_pos.ne']; ring
  let φ_p : ℝ := (Real.sqrt 6 * Mpl / 2) * Real.arsinh (Real.sqrt 2 * n / 3)
  have hφp_pos : 0 < φ_p :=
    mul_pos (by positivity) (Real.arsinh_pos_iff.mpr (show (0 : ℝ) < Real.sqrt 2 * n / 3 by
      positivity))
  have hφp_sinh : Real.sinh (2 * φ_p / (Real.sqrt 6 * Mpl)) ^ 2 = 2 * (n : ℝ) ^ 2 / 9 := by
    have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
    have harg : 2 * φ_p / (Real.sqrt 6 * Mpl) = Real.arsinh (Real.sqrt 2 * n / 3) := by
      dsimp [φ_p]; field_simp [hs6, hM.ne']
    rw [harg, Real.sinh_arsinh, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  let φ_r : ℝ := (Real.sqrt 6 * Mpl / 2) * Real.arsinh (2 * n / Real.sqrt 3)
  have hφr_pos : 0 < φ_r :=
    mul_pos (by positivity) (Real.arsinh_pos_iff.mpr (show (0 : ℝ) < 2 * n / Real.sqrt 3 by
      positivity))
  have hφr_sinh : Real.sinh (2 * φ_r / (Real.sqrt 6 * Mpl)) ^ 2 = 4 * (n : ℝ) ^ 2 / 3 := by
    have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
    have harg : 2 * φ_r / (Real.sqrt 6 * Mpl) = Real.arsinh (2 * n / Real.sqrt 3) := by
      dsimp [φ_r]; field_simp [hs6, hM.ne']
    rw [harg, Real.sinh_arsinh, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hφr_eps : slowRollEpsilon Mpl (alphaAttractorPotential lam Mpl n)
      (deriv (alphaAttractorPotential lam Mpl n)) φ_r = 1 := by
    rw [alphaAttractor_slowRollEpsilon_eq hlam hM hn hφr_pos, hφr_sinh]
    field_simp [hn_pos.ne']
  exact ⟨hprinted, ⟨φ_p, hφp_pos, hφp_sinh, hprinted φ_p hφp_pos hφp_sinh⟩,
    ⟨φ_r, hφr_pos, hφr_sinh, hφr_eps⟩⟩

private lemma tanh_sq_of_sinh_two_mul_sq {u S : ℝ} (hS : 0 < S)
    (hsinh : Real.sinh (2 * u) ^ 2 = S) :
    Real.tanh u ^ 2 = (2 + S - 2 * Real.sqrt (1 + S)) / S := by
  have hch_sq : Real.cosh (2 * u) ^ 2 = 1 + S := by
    linarith [Real.cosh_sq_sub_sinh_sq (2 * u)]
  have hch_eq : Real.cosh (2 * u) = Real.sqrt (1 + S) := by
    rw [← hch_sq, Real.sqrt_sq (Real.cosh_pos (2 * u)).le]
  have hch2_pos : 0 < Real.cosh (2 * u) + 1 := by linarith [Real.cosh_pos (2 * u)]
  have htanh_id : Real.tanh u ^ 2 = (Real.cosh (2 * u) - 1) / (Real.cosh (2 * u) + 1) := by
    have h1 : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
    have hnum : Real.cosh (2 * u) - 1 = 2 * Real.sinh u ^ 2 := by
      rw [Real.cosh_two_mul u]; linarith
    have hden : Real.cosh (2 * u) + 1 = 2 * Real.cosh u ^ 2 := by
      rw [Real.cosh_two_mul u]; linarith
    rw [hnum, hden, Real.tanh_eq_sinh_div_cosh, div_pow]
    field_simp [(Real.cosh_pos u).ne']
  have hsub_ne : Real.cosh (2 * u) - 1 ≠ 0 := by
    intro h0
    have hsq1 : Real.cosh (2 * u) ^ 2 = 1 := by
      linear_combination (Real.cosh (2 * u) + 1) * h0
    linarith [Real.cosh_sq_sub_sinh_sq (2 * u)]
  rw [htanh_id, show (Real.cosh (2 * u) - 1) / (Real.cosh (2 * u) + 1) =
    (Real.cosh (2 * u) - 1) ^ 2 / ((Real.cosh (2 * u) - 1) * (Real.cosh (2 * u) + 1)) by
      field_simp [hsub_ne, hch2_pos.ne'],
    show (Real.cosh (2 * u) - 1) * (Real.cosh (2 * u) + 1) = Real.sinh (2 * u) ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq (2 * u)], hsinh,
    show (Real.cosh (2 * u) - 1) ^ 2 = Real.cosh (2 * u) ^ 2 + 1 - 2 * Real.cosh (2 * u) by ring,
    hch_sq, hch_eq]
  ring

/-- Counterexample to `main.tex:709–717`: for all `n ≥ 1` (and concretely `n = 4`), the printed
ratio `(18 + 2n² - 6√(9 + 2n²)) / (2n²)` from `sinh² = 2n²/9` is strictly smaller than the
repaired ratio `(3 + 2n² - √(9 + 12n²)) / (2n²)` from `sinh² = 4n²/3`, matching `tanh²` in each
case. -/
theorem erratum_alphaAttractor_line709_false :
    (∀ {n : ℝ}, 1 ≤ n → printedAlphaAttractorEndRatio n < repairedAlphaAttractorEndRatio n) ∧
      printedAlphaAttractorEndRatio 4 ≠ repairedAlphaAttractorEndRatio 4 ∧
      (∀ {φ Mpl : ℝ}, 0 < φ → 0 < Mpl →
        Real.sinh (2 * φ / (Real.sqrt 6 * Mpl)) ^ 2 = 2 * (4 : ℝ) ^ 2 / 9 →
        Real.tanh (φ / (Real.sqrt 6 * Mpl)) ^ 2 = printedAlphaAttractorEndRatio 4) ∧
      (∀ {φ Mpl : ℝ}, 0 < φ → 0 < Mpl →
        Real.sinh (2 * φ / (Real.sqrt 6 * Mpl)) ^ 2 = 4 * (4 : ℝ) ^ 2 / 3 →
        Real.tanh (φ / (Real.sqrt 6 * Mpl)) ^ 2 = repairedAlphaAttractorEndRatio 4) := by
  have hlt : ∀ {n : ℝ}, 1 ≤ n →
      printedAlphaAttractorEndRatio n < repairedAlphaAttractorEndRatio n := by
    intro n hn
    rw [printedAlphaAttractorEndRatio_apply, repairedAlphaAttractorEndRatio_apply,
      div_lt_div_iff_of_pos_right (by positivity)]
    have h1 : Real.sqrt (9 + 12 * n ^ 2) < 3 + 2 * n ^ 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      nlinarith [pow_pos (by linarith : 0 < n) 4]
    have h2 : (15 + Real.sqrt (9 + 12 * n ^ 2)) ^ 2 < (6 * Real.sqrt (9 + 2 * n ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc (15 + Real.sqrt (9 + 12 * n ^ 2)) ^ 2
          = 225 + (9 + 12 * n ^ 2) + 30 * Real.sqrt (9 + 12 * n ^ 2) := by
            rw [add_sq, Real.sq_sqrt (by positivity)]; ring
        _ < 234 + 12 * n ^ 2 + 30 * (3 + 2 * n ^ 2) := by linarith
        _ = 6 ^ 2 * (9 + 2 * n ^ 2) := by ring
    have h3 : 15 + Real.sqrt (9 + 12 * n ^ 2) < 6 * Real.sqrt (9 + 2 * n ^ 2) := by
      nlinarith [Real.sqrt_nonneg (9 + 12 * n ^ 2), Real.sqrt_nonneg (9 + 2 * n ^ 2)]
    linarith
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hlt, (hlt (by norm_num : (1 : ℝ) ≤ 4)).ne, ?_, ?_⟩
  · intro φ Mpl _ _ hsinh
    have hsinh' : Real.sinh (2 * (φ / (Real.sqrt 6 * Mpl))) ^ 2 = 32 / 9 := by
      rw [show 2 * (φ / (Real.sqrt 6 * Mpl)) = 2 * φ / (Real.sqrt 6 * Mpl) by ring, hsinh]; norm_num
    rw [tanh_sq_of_sinh_two_mul_sq (S := 32 / 9) (by norm_num) hsinh',
      printedAlphaAttractorEndRatio_apply]
    have hs : Real.sqrt (1 + 32 / 9) = Real.sqrt 41 / 3 := by
      rw [show (1 : ℝ) + 32 / 9 = 41 / 9 by norm_num, Real.sqrt_div (by norm_num), hsqrt9]
    rw [hs]; norm_num; ring
  · intro φ Mpl _ _ hsinh
    have hsinh' : Real.sinh (2 * (φ / (Real.sqrt 6 * Mpl))) ^ 2 = 64 / 3 := by
      rw [show 2 * (φ / (Real.sqrt 6 * Mpl)) = 2 * φ / (Real.sqrt 6 * Mpl) by ring, hsinh]; norm_num
    rw [tanh_sq_of_sinh_two_mul_sq (S := 64 / 3) (by norm_num) hsinh',
      repairedAlphaAttractorEndRatio_apply]
    have hs : Real.sqrt (1 + 64 / 3) = Real.sqrt 201 / 3 := by
      rw [show (1 : ℝ) + 64 / 3 = 201 / 9 by norm_num, Real.sqrt_div (by norm_num), hsqrt9]
    rw [hs]; norm_num; ring

end Erratum3AlphaAttractors

/-! ### 4. Erratum 4: Born T-Model `T_reh^max(n)` Exponent (`main.tex:1180`) -/

section Erratum4BornTModelExponent

/-- Dimensionless ratio `r_n = (2 √3 n - 3) / (4 n² - 3)` appearing in Eqs. `(107)` and `(113)`
(`main.tex:1138–1180`). -/
@[expose] noncomputable def bornTModelRatio (n : ℝ) : ℝ :=
  (2 * Real.sqrt 3 * n - 3) / (4 * n ^ 2 - 3)

/-- Function-level unfolding of `bornTModelRatio`. -/
lemma bornTModelRatio_def :
    bornTModelRatio = fun n ↦ (2 * Real.sqrt 3 * n - 3) / (4 * n ^ 2 - 3) := rfl

/-- Pointwise evaluation of `bornTModelRatio`. -/
@[simp, grind =]
lemma bornTModelRatio_apply (n : ℝ) :
    bornTModelRatio n = (2 * Real.sqrt 3 * n - 3) / (4 * n ^ 2 - 3) := rfl

/-- For all `n ≥ 1`, `0 < bornTModelRatio n < 1` and hence `0 < 1 - bornTModelRatio n < 1`. -/
lemma one_sub_bornTModelRatio_mem_Ioo {n : ℝ} (hn : 1 ≤ n) :
    0 < 1 - bornTModelRatio n ∧ 1 - bornTModelRatio n < 1 := by
  rw [bornTModelRatio_apply]
  have hsqrt3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt3_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hnum_pos : 0 < 2 * Real.sqrt 3 * n - 3 := by nlinarith
  have hden_pos : 0 < 4 * n ^ 2 - 3 := by nlinarith
  have hlt : 2 * Real.sqrt 3 * n - 3 < 4 * n ^ 2 - 3 := by nlinarith
  have hr_pos : 0 < (2 * Real.sqrt 3 * n - 3) / (4 * n ^ 2 - 3) := div_pos hnum_pos hden_pos
  have hr_lt : (2 * Real.sqrt 3 * n - 3) / (4 * n ^ 2 - 3) < 1 := (div_lt_one hden_pos).mpr hlt
  exact ⟨by linarith, by linarith⟩

/-- Exact exponent `-n(n + 1) / (2(n - 1))` obtained when substituting Eqs. `(107)` and `(111)`
(`Θ₁ = C₁ (1 - r_n)^(-2n)`, `H_END = C₂ (1 - r_n)^n`) into `reheatingTempMax`. -/
theorem reheatingTempMax_bornTModel_scaling {gReh C₁ C₂ Mpl n : ℝ}
    (hn : 1 < n) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hM : 0 < Mpl) :
    let r := bornTModelRatio n
    reheatingTempMax gReh (C₁ * (1 - r) ^ (-2 * n)) (C₂ * (1 - r) ^ n) Mpl n =
      reheatingTempPrefactor gReh * C₁ ^ (n / (2 * (n - 1))) * Real.sqrt (C₂ * Mpl) *
        (1 - r) ^ (-(n * (n + 1)) / (2 * (n - 1))) := by
  intro r
  obtain ⟨hr0, _⟩ := one_sub_bornTModelRatio_mem_Ioo hn.le
  have hnm1 : n - 1 ≠ 0 := sub_ne_zero.mpr hn.ne'
  rw [reheatingTempMax_apply,
    Real.mul_rpow hC₁.le (Real.rpow_nonneg hr0.le _),
    ← Real.rpow_mul hr0.le,
    show C₂ * (1 - r) ^ n * Mpl = (C₂ * Mpl) * (1 - r) ^ n by ring,
    Real.sqrt_mul (mul_pos hC₂ hM).le, Real.sqrt_eq_rpow ((1 - r) ^ n),
    ← Real.rpow_mul hr0.le]
  have hexp : (-2 * n) * (n / (2 * (n - 1))) + n * ((1 : ℝ) / 2) =
      -(n * (n + 1)) / (2 * (n - 1)) := by
    field_simp [hnm1]; ring
  calc reheatingTempPrefactor gReh * (C₁ ^ (n / (2 * (n - 1))) *
          (1 - r) ^ (-2 * n * (n / (2 * (n - 1))))) *
        (Real.sqrt (C₂ * Mpl) * (1 - r) ^ (n * (1 / 2)))
      = reheatingTempPrefactor gReh * C₁ ^ (n / (2 * (n - 1))) * Real.sqrt (C₂ * Mpl) *
          ((1 - r) ^ (-2 * n * (n / (2 * (n - 1)))) * (1 - r) ^ (n * (1 / 2))) := by ring
    _ = reheatingTempPrefactor gReh * C₁ ^ (n / (2 * (n - 1))) * Real.sqrt (C₂ * Mpl) *
          (1 - r) ^ (-(n * (n + 1)) / (2 * (n - 1))) := by
        rw [← Real.rpow_add hr0, hexp]

/-- Counterexample to Eq. `(113)` (`main.tex:1180`): for all `n > 1` (and concretely `n = 3`,
where `-6 ≠ -3`), `0 < 1 - bornTModelRatio n < 1`, so the printed power
`(1 - r_n)^(-n(n+1)/(n-1))` is strictly greater than (and hence unequal to) the exact power
`(1 - r_n)^(-n(n+1)/(2(n-1)))` obtained from `reheatingTempMax`. -/
theorem erratum_eq113_exponent_false :
    (∀ {n : ℝ}, 1 < n →
      0 < 1 - bornTModelRatio n ∧ 1 - bornTModelRatio n < 1 ∧
      (1 - bornTModelRatio n) ^ (-(n * (n + 1)) / (2 * (n - 1))) <
        (1 - bornTModelRatio n) ^ (-(n * (n + 1)) / (n - 1)) ∧
      (1 - bornTModelRatio n) ^ (-(n * (n + 1)) / (n - 1)) ≠
        (1 - bornTModelRatio n) ^ (-(n * (n + 1)) / (2 * (n - 1)))) ∧
      (1 - bornTModelRatio 3) ^ (-((3 : ℝ) * (3 + 1)) / (3 - 1)) ≠
        (1 - bornTModelRatio 3) ^ (-((3 : ℝ) * (3 + 1)) / (2 * (3 - 1))) := by
  have hgen : ∀ {n : ℝ}, 1 < n →
      0 < 1 - bornTModelRatio n ∧ 1 - bornTModelRatio n < 1 ∧
      (1 - bornTModelRatio n) ^ (-(n * (n + 1)) / (2 * (n - 1))) <
        (1 - bornTModelRatio n) ^ (-(n * (n + 1)) / (n - 1)) ∧
      (1 - bornTModelRatio n) ^ (-(n * (n + 1)) / (n - 1)) ≠
        (1 - bornTModelRatio n) ^ (-(n * (n + 1)) / (2 * (n - 1))) := by
    intro n hn
    obtain ⟨hr0, hr1⟩ := one_sub_bornTModelRatio_mem_Ioo hn.le
    have hnm1 : 0 < n - 1 := sub_pos.mpr hn
    have hexp_lt : -(n * (n + 1)) / (n - 1) < -(n * (n + 1)) / (2 * (n - 1)) := by
      rw [← sub_pos]
      have hdiff : -(n * (n + 1)) / (2 * (n - 1)) - -(n * (n + 1)) / (n - 1) =
          n * (n + 1) / (2 * (n - 1)) := by field_simp [hnm1.ne']; ring
      rw [hdiff]; positivity
    have hpow_lt := Real.rpow_lt_rpow_of_exponent_gt hr0 hr1 hexp_lt
    exact ⟨hr0, hr1, hpow_lt, hpow_lt.ne'⟩
  exact ⟨hgen, (hgen (by norm_num : (1 : ℝ) < 3)).2.2.2⟩

end Erratum4BornTModelExponent

/-! ### 5. Errata 5–7: Quadratic Mass, Eq. (111) Factor, and `n = 3` Hubble Scale -/

section Erratum5NumericalAndFactorDiscrepancies

/-- Counterexample to the numerical evaluation in `main.tex:516`: for the quadratic potential,
`H_*^2 = mφ^2 φ_*^2 / (6 M_pl^2)`, `H_*^2 / (8 π^2 ε_* M_pl^2) = 2 × 10^{-9}`,
`ε_* = (1 - n_s) / 4`, and `φ_*^2 = 8 M_pl^2 / (1 - n_s)` imply
`mφ^2 = 3 π^2 × 10^{-9} (1 - n_s)^2 M_pl^2`, which at `n_s = 0.96` evaluates to
`4.8 π^2 × 10^{-12} M_pl^2 ≠ 3 π^2 × 10^{-12} M_pl^2`. -/
theorem erratum_line516_quadMass_false :
    (∀ {H_star eps_star mphi phi_star Mpl n_s : ℝ},
      Mpl ≠ 0 → n_s ≠ 1 →
      H_star ^ 2 = mphi ^ 2 * phi_star ^ 2 / (6 * Mpl ^ 2) →
      H_star ^ 2 / (8 * Real.pi ^ 2 * eps_star * Mpl ^ 2) = 2 * (10 : ℝ) ^ (-9 : ℤ) →
      eps_star = (1 - n_s) / 4 →
      phi_star ^ 2 = 8 * Mpl ^ 2 / (1 - n_s) →
      mphi ^ 2 = 3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℤ) * (1 - n_s) ^ 2 * Mpl ^ 2) ∧
    (3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℤ) * (1 - (0.96 : ℝ)) ^ 2 =
      (4.8 : ℝ) * Real.pi ^ 2 * (10 : ℝ) ^ (-12 : ℤ)) ∧
    (∀ {Mpl : ℝ}, Mpl ≠ 0 →
      3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℤ) * (1 - (0.96 : ℝ)) ^ 2 * Mpl ^ 2 ≠
        3 * Real.pi ^ 2 * (10 : ℝ) ^ (-12 : ℤ) * Mpl ^ 2) := by
  have hgen : ∀ {H_star eps_star mphi phi_star Mpl n_s : ℝ},
      Mpl ≠ 0 → n_s ≠ 1 →
      H_star ^ 2 = mphi ^ 2 * phi_star ^ 2 / (6 * Mpl ^ 2) →
      H_star ^ 2 / (8 * Real.pi ^ 2 * eps_star * Mpl ^ 2) = 2 * (10 : ℝ) ^ (-9 : ℤ) →
      eps_star = (1 - n_s) / 4 →
      phi_star ^ 2 = 8 * Mpl ^ 2 / (1 - n_s) →
      mphi ^ 2 = 3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℤ) * (1 - n_s) ^ 2 * Mpl ^ 2 := by
    intro H_star eps_star mphi phi_star Mpl n_s hM hn hH hP heps hphi
    have hns : 1 - n_s ≠ 0 := sub_ne_zero.mpr hn.symm
    rw [hH, hphi, heps] at hP
    field_simp [hM, hns, Real.pi_ne_zero] at hP
    rw [show (10 : ℝ) ^ (-9 : ℤ) = (10 ^ 9 : ℝ)⁻¹ by norm_num]
    linear_combination hP / (4 * 10 ^ 9)
  have heval : 3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℤ) * (1 - (0.96 : ℝ)) ^ 2 =
      (4.8 : ℝ) * Real.pi ^ 2 * (10 : ℝ) ^ (-12 : ℤ) := by
    calc 3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℤ) * (1 - (0.96 : ℝ)) ^ 2
        = Real.pi ^ 2 * (3 * (10 : ℝ) ^ (-9 : ℤ) * (1 - (0.96 : ℝ)) ^ 2) := by ring
      _ = Real.pi ^ 2 * ((4.8 : ℝ) * (10 : ℝ) ^ (-12 : ℤ)) := by norm_num
      _ = (4.8 : ℝ) * Real.pi ^ 2 * (10 : ℝ) ^ (-12 : ℤ) := by ring
  refine ⟨hgen, heval, fun {Mpl} hM heq ↦ ?_⟩
  rw [heval] at heq
  have hpiM : Real.pi ^ 2 * Mpl ^ 2 ≠ 0 :=
    mul_ne_zero (sq_pos_of_pos Real.pi_pos).ne' (pow_ne_zero 2 hM)
  have hcoef : ((4.8 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) - 3 * (10 : ℝ) ^ (-12 : ℤ)) *
      (Real.pi ^ 2 * Mpl ^ 2) = 0 := by linear_combination heq
  have h0 := (mul_eq_zero.mp hcoef).resolve_right hpiM
  norm_num at h0

/-- Counterexample to Eq. `(111)` (`main.tex:1160`): combining `H_*^2 = (λ / 3) M_pl^2`,
`ε_* = 3 (1 - n_s)^2 / 16`, and `H_*^2 / (8 π^2 ε_* M_pl^2) = 2 × 10^{-9}` yields
`λ = 9 π^2 (1 - n_s)^2 × 10^{-9}` rather than the printed `3 π^2 (1 - n_s)^2 × 10^{-9}`
(missing a factor of `3`); at `n_s = 0.96`, `1.4 × 10^{-10} < λ < 1.43 × 10^{-10}` while the
printed formula is `< 5 × 10^{-11}`. -/
theorem erratum_eq111_lambda_factor_false :
    (∀ {H_star eps_star lam Mpl n_s : ℝ},
      Mpl ≠ 0 → n_s ≠ 1 →
      H_star ^ 2 = lam / 3 * Mpl ^ 2 →
      eps_star = 3 / 16 * (1 - n_s) ^ 2 →
      H_star ^ 2 / (8 * Real.pi ^ 2 * eps_star * Mpl ^ 2) = 2 * (10 : ℝ) ^ (-9 : ℤ) →
      lam = 9 * Real.pi ^ 2 * (1 - n_s) ^ 2 * (10 : ℝ) ^ (-9 : ℤ) ∧
        lam ≠ 3 * Real.pi ^ 2 * (1 - n_s) ^ 2 * (10 : ℝ) ^ (-9 : ℤ)) ∧
    ((1.4 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) <
        9 * Real.pi ^ 2 * (1 - (0.96 : ℝ)) ^ 2 * (10 : ℝ) ^ (-9 : ℤ) ∧
      9 * Real.pi ^ 2 * (1 - (0.96 : ℝ)) ^ 2 * (10 : ℝ) ^ (-9 : ℤ) <
        (1.43 : ℝ) * (10 : ℝ) ^ (-10 : ℤ)) ∧
    3 * Real.pi ^ 2 * (1 - (0.96 : ℝ)) ^ 2 * (10 : ℝ) ^ (-9 : ℤ) <
      5 * (10 : ℝ) ^ (-11 : ℤ) := by
  have hgen : ∀ {H_star eps_star lam Mpl n_s : ℝ},
      Mpl ≠ 0 → n_s ≠ 1 →
      H_star ^ 2 = lam / 3 * Mpl ^ 2 →
      eps_star = 3 / 16 * (1 - n_s) ^ 2 →
      H_star ^ 2 / (8 * Real.pi ^ 2 * eps_star * Mpl ^ 2) = 2 * (10 : ℝ) ^ (-9 : ℤ) →
      lam = 9 * Real.pi ^ 2 * (1 - n_s) ^ 2 * (10 : ℝ) ^ (-9 : ℤ) ∧
        lam ≠ 3 * Real.pi ^ 2 * (1 - n_s) ^ 2 * (10 : ℝ) ^ (-9 : ℤ) := by
    intro H_star eps_star lam Mpl n_s hM hn hH heps hP
    have hns : 1 - n_s ≠ 0 := sub_ne_zero.mpr hn.symm
    rw [hH, heps] at hP
    field_simp [hM, hns, Real.pi_ne_zero] at hP
    have hlam : lam = 9 * Real.pi ^ 2 * (1 - n_s) ^ 2 * (10 : ℝ) ^ (-9 : ℤ) := by
      rw [show (10 : ℝ) ^ (-9 : ℤ) = (10 ^ 9 : ℝ)⁻¹ by norm_num]
      linear_combination hP / (16 * 10 ^ 9)
    refine ⟨hlam, fun heq ↦ ?_⟩
    have hpos : 0 < Real.pi ^ 2 * (1 - n_s) ^ 2 * (10 : ℝ) ^ (-9 : ℤ) :=
      mul_pos (mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_ne_zero hns)) (by norm_num)
    nlinarith
  have hpi2_lo : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 :=
    sq_lt_sq' (by linarith [Real.pi_gt_d2]) Real.pi_gt_d2
  have hpi2_hi : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 :=
    sq_lt_sq' (by linarith [Real.pi_pos]) Real.pi_lt_d2
  have hc : (1 - (0.96 : ℝ)) ^ 2 * (10 : ℝ) ^ (-9 : ℤ) = (1.6 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) := by
    norm_num
  refine ⟨hgen, ⟨?_, ?_⟩, ?_⟩
  · calc (1.4 : ℝ) * (10 : ℝ) ^ (-10 : ℤ)
        < 9 * (3.14 : ℝ) ^ 2 * ((1.6 : ℝ) * (10 : ℝ) ^ (-12 : ℤ)) := by norm_num
      _ < 9 * Real.pi ^ 2 * ((1.6 : ℝ) * (10 : ℝ) ^ (-12 : ℤ)) := by
          gcongr
      _ = 9 * Real.pi ^ 2 * (1 - (0.96 : ℝ)) ^ 2 * (10 : ℝ) ^ (-9 : ℤ) := by
          rw [← hc]; ring
  · calc 9 * Real.pi ^ 2 * (1 - (0.96 : ℝ)) ^ 2 * (10 : ℝ) ^ (-9 : ℤ)
        = 9 * Real.pi ^ 2 * ((1.6 : ℝ) * (10 : ℝ) ^ (-12 : ℤ)) := by rw [← hc]; ring
      _ < 9 * (3.15 : ℝ) ^ 2 * ((1.6 : ℝ) * (10 : ℝ) ^ (-12 : ℤ)) := by gcongr
      _ < (1.43 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) := by norm_num
  · calc 3 * Real.pi ^ 2 * (1 - (0.96 : ℝ)) ^ 2 * (10 : ℝ) ^ (-9 : ℤ)
        = 3 * Real.pi ^ 2 * ((1.6 : ℝ) * (10 : ℝ) ^ (-12 : ℤ)) := by rw [← hc]; ring
      _ < 3 * (3.15 : ℝ) ^ 2 * ((1.6 : ℝ) * (10 : ℝ) ^ (-12 : ℤ)) := by gcongr
      _ < 5 * (10 : ℝ) ^ (-11 : ℤ) := by norm_num

/-- Counterexample to `main.tex:578, 936`: evaluating Eq. `(107)` (`H_END = √(λ / 2) (1 - r_3)^3
M_pl`, derived from `tModelPotential`) at `n = 3` and `λ = 5 × 10^{-11}` gives
`2.3 × 10^{-6} M_pl < H_END < 2.4 × 10^{-6} M_pl` (numerically `≈ 2.34 × 10^{-6} M_pl`),
contradicting the printed estimate `H_END ≈ 9 × 10^{-7} M_pl`. -/
theorem erratum_line578_n3_hubble_false {Mpl : ℝ} (hM : 0 < Mpl) :
    let lam : ℝ := 5 * (10 : ℝ) ^ (-11 : ℤ)
    let φ_end : ℝ := -Real.sqrt (3 / 2) * Real.log (bornTModelRatio 3) * Mpl
    let H_end : ℝ := Real.sqrt (tModelPotential lam Mpl 3 φ_end / (2 * Mpl ^ 2))
    H_end = Real.sqrt (lam / 2) * (1 - bornTModelRatio 3) ^ 3 * Mpl ∧
      (2.3 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) * Mpl < H_end ∧
      H_end < (2.4 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) * Mpl ∧
      H_end ≠ 9 * (10 : ℝ) ^ (-7 : ℤ) * Mpl := by
  intro lam φ_end H_end
  obtain ⟨hr0, hr1⟩ := one_sub_bornTModelRatio_mem_Ioo (n := 3) (by norm_num)
  have hr_pos : 0 < bornTModelRatio 3 := by linarith
  have hsq : Real.sqrt (2 / 3) * Real.sqrt (3 / 2) = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have harg : -Real.sqrt (2 / 3) * φ_end / Mpl = Real.log (bornTModelRatio 3) := by
    dsimp only [φ_end]
    calc -Real.sqrt (2 / 3) * (-Real.sqrt (3 / 2) * Real.log (bornTModelRatio 3) * Mpl) / Mpl
        = (Real.sqrt (2 / 3) * Real.sqrt (3 / 2)) * Real.log (bornTModelRatio 3) * (Mpl / Mpl) := by
          ring
      _ = Real.log (bornTModelRatio 3) := by rw [hsq, div_self hM.ne']; ring
  have hV : tModelPotential lam Mpl 3 φ_end = lam * Mpl ^ 4 * (1 - bornTModelRatio 3) ^ 6 := by
    rw [tModelPotential_apply, harg, Real.exp_log hr_pos]
  have hdiv : tModelPotential lam Mpl 3 φ_end / (2 * Mpl ^ 2) =
      (lam / 2) * ((1 - bornTModelRatio 3) ^ 3 * Mpl) ^ 2 := by
    rw [hV]; field_simp [hM.ne']
  have hH : H_end = Real.sqrt (lam / 2) * (1 - bornTModelRatio 3) ^ 3 * Mpl := by
    dsimp only [H_end]
    rw [hdiv, Real.sqrt_mul (by dsimp only [lam]; positivity), Real.sqrt_sq (by positivity),
      mul_assoc]
  have hlam_sqrt : Real.sqrt (lam / 2) = 5 * (10 : ℝ) ^ (-6 : ℤ) := by
    dsimp only [lam]
    rw [show 5 * (10 : ℝ) ^ (-11 : ℤ) / 2 = (5 * (10 : ℝ) ^ (-6 : ℤ)) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsqrt3_lo : (1.73 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt3_hi : Real.sqrt 3 < (1.74 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1mr_lo : (213 : ℝ) / 275 < 1 - bornTModelRatio 3 := by
    rw [bornTModelRatio_apply]; linarith
  have h1mr_hi : 1 - bornTModelRatio 3 < (427 : ℝ) / 550 := by
    rw [bornTModelRatio_apply]; linarith
  have hcube_lo : ((213 : ℝ) / 275) ^ 3 < (1 - bornTModelRatio 3) ^ 3 :=
    pow_lt_pow_left₀ h1mr_lo (by norm_num) (by norm_num)
  have hcube_hi : (1 - bornTModelRatio 3) ^ 3 < ((427 : ℝ) / 550) ^ 3 :=
    pow_lt_pow_left₀ h1mr_hi hr0.le (by norm_num)
  have hH_lo : (2.3 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) * Mpl < H_end := by
    rw [hH, hlam_sqrt]
    calc (2.3 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) * Mpl
        < 5 * (10 : ℝ) ^ (-6 : ℤ) * ((213 : ℝ) / 275) ^ 3 * Mpl := by
          have hc : (2.3 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) <
              5 * (10 : ℝ) ^ (-6 : ℤ) * ((213 : ℝ) / 275) ^ 3 := by norm_num
          nlinarith
      _ < 5 * (10 : ℝ) ^ (-6 : ℤ) * (1 - bornTModelRatio 3) ^ 3 * Mpl := by gcongr
  have hH_hi : H_end < (2.4 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) * Mpl := by
    rw [hH, hlam_sqrt]
    calc 5 * (10 : ℝ) ^ (-6 : ℤ) * (1 - bornTModelRatio 3) ^ 3 * Mpl
        < 5 * (10 : ℝ) ^ (-6 : ℤ) * ((427 : ℝ) / 550) ^ 3 * Mpl := by gcongr
      _ < (2.4 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) * Mpl := by
          have hc : 5 * (10 : ℝ) ^ (-6 : ℤ) * ((427 : ℝ) / 550) ^ 3 <
              (2.4 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) := by norm_num
          nlinarith
  have hne : H_end ≠ 9 * (10 : ℝ) ^ (-7 : ℤ) * Mpl := by
    have hlt : 9 * (10 : ℝ) ^ (-7 : ℤ) * Mpl < (2.3 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) * Mpl := by
      have hc : (9 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) < (2.3 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) := by norm_num
      nlinarith
    exact (lt_trans hlt hH_lo).ne'
  exact ⟨hH, hH_lo, hH_hi, hne⟩

end Erratum5NumericalAndFactorDiscrepancies

end Papers.arxiv_2411_01671
