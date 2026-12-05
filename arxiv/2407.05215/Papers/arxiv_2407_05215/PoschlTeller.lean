module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maxim Olshanii and Danshyl Boodhoo, "Can one hear the full nonlinearity of a PDE from its small
excitations?", arXiv:2407.05215v2 (SciPost Phys. Core 8, 055 (2025),
DOI: 10.21468/SciPostPhysCore.8.3.055), https://arxiv.org/abs/2407.05215v2. Original paper
copyright (c) 2024–2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Pöschl–Teller Worked Examples for Inverse Linearization

This module formalizes the reflectionless Pöschl–Teller potential family
`V_n(x) = -n(n + 1) \mathrm{sech}^2(x)` and its inverse-linearization worked examples, covering the
ground-state kinks for `n = 1, 2, 3, 4` and the `E = 0` Liouville example for `n = 1`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_05215.InverseLinearization`:

* `sech`, `poschlTellerPotential`, `schrodinger_poschlTeller_sech_pow` — the hyperbolic secant,
  Pöschl–Teller potential, and proof that `\mathrm{sech}^n(x)` solves the stationary Schrödinger
  equation with energy `-n^2`.
* `integral_Iic_eq_sub_of_hasDerivAt_of_tendsto_atBot` — improper-integral evaluation on
  `(-∞, x]` for continuous nonnegative derivatives with a finite antiderivative limit at `-∞`.
* `sineGordonKink`, `sineGordon_blankGordon`, `sineGordon_deriv_nonlinearity`,
  `sineGordon_general_AB`, `sineGordon_substitution_counterexample` — the `n = 1` sine-Gordon kink,
  affine `(A, B)` covariance, and counterexample to the paper's misprinted substitution formula.
* `phi4Kink`, `phi4Nonlinearity`, `phi4_blankGordon`, `phi4_deriv_nonlinearity` — the `n = 2`
  `\phi^4` kink and nonlinearity.
* `poschlTeller3Kink`, `poschlTeller3Nonlinearity`, `poschlTeller3_blankGordon`,
  `hasDerivAt_poschlTeller3Nonlinearity` — the `n = 3` kink, its monotonicity and range
  `(0, π / 2)`, and its implicitly defined nonlinearity.
* `poschlTeller4Kink`, `phiAux`, `poschlTeller4Nonlinearity`, `poschlTeller4_blankGordon`,
  `hasDerivAt_poschlTeller4Nonlinearity`, `poschlTeller4_table_kink_counterexample`,
  `poschlTeller4_table_nonlinearity_counterexample` — the amended `n = 4` kink and nonlinearity
  together with explicit counterexamples to the two table misprints.
* `liouvilleKink`, `liouvilleNonlinearity`, `liouville_schrodinger_zero_energy`,
  `liouville_blankGordon`, `liouville_deriv_nonlinearity`, `liouvilleKink_linear_asymptotics`,
  `not_monotone_antiderivative_poschlTeller1_zero_energy` — the `n = 1`, `E = 0` Liouville
  solution, its linear asymptotics and evenness, and proof that no nonconstant monotonic
  antiderivative of an `E = 0` eigenstate exists for `V_1`.

## Source correspondence

Formalized from `arXiv:2407.05215v2` (`main_V02.tex`):
* Section `\label{sec:examples}` (equations `\label{2-PT inverse}`,
  `\label{sin-Gordon Solution}`, and Table `\label{tab:ground_state}` rows 1–4).
* Section `\label{sec:extensions}` (`E = 0` Liouville example and equation `\label{linear_3}`).

See `README.md` (`## Formalization Notes`, Notes 1 and 3–5) for full details of the documented
discrepancies and counterexamples (`sineGordon_substitution_counterexample`,
`poschlTeller4_table_kink_counterexample`, `poschlTeller4_table_nonlinearity_counterexample`, and
`not_monotone_antiderivative_poschlTeller1_zero_energy`).
-/

@[expose] public section

namespace Papers.arxiv_2407_05215.InverseLinearization

open Filter MeasureTheory Set Topology

/-! ### Hyperbolic secant and general Pöschl–Teller ground-state family -/

/-- The real hyperbolic secant `\mathrm{sech}(x) = (\cosh x)^{-1}`. -/
noncomputable def sech (x : ℝ) : ℝ :=
  (Real.cosh x)⁻¹

/-- Definitional unfolding of `sech`. -/
theorem sech_def (x : ℝ) : sech x = (Real.cosh x)⁻¹ :=
  rfl

/-- The hyperbolic secant is everywhere strictly positive. -/
theorem sech_pos (x : ℝ) : 0 < sech x :=
  inv_pos.mpr (Real.cosh_pos x)

/-- The hyperbolic secant is everywhere nonzero. -/
theorem sech_ne_zero (x : ℝ) : sech x ≠ 0 :=
  (sech_pos x).ne'

/-- Pythagorean identity `\mathrm{sech}^2(x) + \tanh^2(x) = 1`. -/
theorem sech_sq_add_tanh_sq (x : ℝ) : sech x ^ 2 + Real.tanh x ^ 2 = 1 := by
  have h := Real.one_sub_tanh_sq x
  rw [sech_def, inv_pow, ← one_div]
  linarith

/-- The derivative of `\mathrm{sech}(x)` is `-\tanh(x) \mathrm{sech}(x)`. -/
theorem hasDerivAt_sech (x : ℝ) : HasDerivAt sech (-Real.tanh x * sech x) x :=
  Real.hasDerivAt_inv_cosh x

/-- `deriv sech x = -Real.tanh x * sech x`. -/
@[simp]
theorem deriv_sech (x : ℝ) : deriv sech x = -Real.tanh x * sech x :=
  (hasDerivAt_sech x).deriv

/-- The Pöschl–Teller potential `V_n(x) = -n(n + 1)\mathrm{sech}^2(x)`. -/
noncomputable def poschlTellerPotential (n : ℝ) (x : ℝ) : ℝ :=
  -(n * (n + 1)) * sech x ^ 2

/-- Definitional unfolding of `poschlTellerPotential`. -/
theorem poschlTellerPotential_def (n x : ℝ) :
    poschlTellerPotential n x = -(n * (n + 1)) * sech x ^ 2 :=
  rfl

/-- The derivative of `x ↦ \mathrm{sech}(x)^n` is `-n \tanh(x) \mathrm{sech}(x)^n`. -/
theorem hasDerivAt_sech_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ sech t ^ n) (-(n : ℝ) * Real.tanh x * sech x ^ n) x := by
  cases n with
  | zero =>
    simpa using hasDerivAt_const x (1 : ℝ)
  | succ k =>
    have h := (hasDerivAt_sech x).pow (k + 1)
    have hd : ((k + 1 : ℕ) : ℝ) * sech x ^ k * (-Real.tanh x * sech x) =
        -((k + 1 : ℕ) : ℝ) * Real.tanh x * sech x ^ (k + 1) := by
      rw [pow_succ]
      ring
    rwa [Nat.add_sub_cancel, hd] at h

/-- The second derivative of `x ↦ \mathrm{sech}(x)^n` is
`(n^2 - n(n + 1)\mathrm{sech}^2(x))\mathrm{sech}(x)^n`. -/
theorem hasDerivAt_deriv_sech_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (fun t ↦ sech t ^ n))
      (((n : ℝ) ^ 2 - (n : ℝ) * ((n : ℝ) + 1) * sech x ^ 2) * sech x ^ n) x := by
  have hd : deriv (fun t ↦ sech t ^ n) = fun t ↦ -(n : ℝ) * Real.tanh t * sech t ^ n :=
    funext fun t ↦ (hasDerivAt_sech_pow n t).deriv
  rw [hd]
  have h1 : HasDerivAt (fun t ↦ -(n : ℝ) * Real.tanh t) (-(n : ℝ) * sech x ^ 2) x := by
    have hcosh : 1 / Real.cosh x ^ 2 = sech x ^ 2 := by rw [sech_def, inv_pow, one_div]
    simpa [hcosh] using (Real.hasDerivAt_tanh x).const_mul (-(n : ℝ))
  have h2 : HasDerivAt (fun t ↦ -(n : ℝ) * Real.tanh t * sech t ^ n)
      (-(n : ℝ) * sech x ^ 2 * sech x ^ n +
        -(n : ℝ) * Real.tanh x * (-(n : ℝ) * Real.tanh x * sech x ^ n)) x :=
    h1.mul (hasDerivAt_sech_pow n x)
  have hsq : Real.tanh x ^ 2 = 1 - sech x ^ 2 := by linarith [sech_sq_add_tanh_sq x]
  have heq : -(n : ℝ) * sech x ^ 2 * sech x ^ n +
      -(n : ℝ) * Real.tanh x * (-(n : ℝ) * Real.tanh x * sech x ^ n) =
      (((n : ℝ) ^ 2 - (n : ℝ) * ((n : ℝ) + 1) * sech x ^ 2) * sech x ^ n) := by
    linear_combination (n : ℝ) ^ 2 * sech x ^ n * hsq
  rwa [heq] at h2

/-- For every `n : ℕ`, `\psi(x) = \mathrm{sech}(x)^n` solves the stationary Schrödinger equation
`-\psi''(x) + V_n(x)\psi(x) = -n^2 \psi(x)` for the Pöschl–Teller potential `V_n`. -/
theorem schrodinger_poschlTeller_sech_pow (n : ℕ) (x : ℝ) :
    -deriv (deriv (fun t ↦ sech t ^ n)) x + poschlTellerPotential n x * sech x ^ n =
      -(n : ℝ) ^ 2 * sech x ^ n := by
  rw [(hasDerivAt_deriv_sech_pow n x).deriv, poschlTellerPotential_def]
  ring

/-- If `F` has continuous nonnegative derivative `f` on `ℝ` and `F(t) → L` as `t → -∞`, then `f` is
integrable on `(-∞, x]` with `∫ t in Iic x, f t = F x - L`. -/
theorem integral_Iic_eq_sub_of_hasDerivAt_of_tendsto_atBot {F f : ℝ → ℝ} {L : ℝ}
    (hderiv : ∀ t, HasDerivAt F (f t) t) (hcont : Continuous f) (hnonneg : ∀ t, 0 ≤ f t)
    (htend : Tendsto F atBot (𝓝 L)) (x : ℝ) :
    IntegrableOn f (Iic x) ∧ ∫ t in Iic x, f t = F x - L := by
  have hint_Ioc : ∀ a : ℝ, IntegrableOn f (Ioc a x) := fun _ ↦
    hcont.integrableOn_Ioc
  have hnorm_tendsto :
      Tendsto (fun a : ℝ ↦ ∫ t in a..x, ‖f t‖) atBot (𝓝 (F x - L)) := by
    refine (htend.const_sub (F x)).congr' ?_
    filter_upwards [Iic_mem_atBot x] with a _
    have hnorm : ∀ t, ‖f t‖ = f t := fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg t)]
    simp_rw [hnorm]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hderiv t) (hcont.intervalIntegrable a x)).symm
  have hint : IntegrableOn f (Iic x) :=
    integrableOn_Iic_of_intervalIntegral_norm_tendsto (F x - L) x hint_Ioc tendsto_id hnorm_tendsto
  exact ⟨hint, integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ ↦ hderiv t) hint htend⟩

private lemma hasDerivAt_two_mul_arctan_exp (x : ℝ) :
    HasDerivAt (fun t ↦ 2 * Real.arctan (Real.exp t)) (sech x) x := by
  have hcomp : HasDerivAt (fun t ↦ Real.arctan (Real.exp t))
      (1 / (1 + Real.exp x ^ 2) * Real.exp x) x :=
    (Real.hasDerivAt_arctan (Real.exp x)).comp x (Real.hasDerivAt_exp x)
  have h := hcomp.const_mul 2
  have hd : 2 * (1 / (1 + Real.exp x ^ 2) * Real.exp x) = sech x := by
    have hexp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    rw [sech_def, Real.cosh_eq, Real.exp_neg]
    field_simp [hexp]
    ring
  rwa [hd] at h

private lemma tendsto_arctan_exp_atBot :
    Tendsto (fun t ↦ Real.arctan (Real.exp t)) atBot (𝓝 0) := by
  have h := (Real.continuous_arctan.tendsto 0).comp Real.tendsto_exp_atBot
  rwa [Real.arctan_zero] at h

/-! ### Row 1 (`n = 1`): sine-Gordon kink and affine covariance -/

/-- The improper integral `∫ t in Iic x, sech t = 2 * arctan (exp x)`. -/
theorem integral_Iic_sech (x : ℝ) :
    ∫ t in Iic x, sech t = 2 * Real.arctan (Real.exp x) := by
  have hcont : Continuous sech := by
    change Continuous (fun t ↦ (Real.cosh t)⁻¹)
    exact Real.continuous_cosh.inv₀ fun t ↦ (Real.cosh_pos t).ne'
  have htend : Tendsto (fun t ↦ 2 * Real.arctan (Real.exp t)) atBot (𝓝 0) := by
    simpa using tendsto_arctan_exp_atBot.const_mul 2
  have h := (integral_Iic_eq_sub_of_hasDerivAt_of_tendsto_atBot
    hasDerivAt_two_mul_arctan_exp hcont (fun t ↦ (sech_pos t).le) htend x).2
  simpa using h

/-- The sine-Gordon kink `u(x) = 4 \arctan(e^x)`. -/
noncomputable def sineGordonKink (x : ℝ) : ℝ :=
  4 * Real.arctan (Real.exp x)

/-- Definitional unfolding of `sineGordonKink`. -/
theorem sineGordonKink_def (x : ℝ) : sineGordonKink x = 4 * Real.arctan (Real.exp x) :=
  rfl

/-- The sine-Gordon kink arises from integrating the `n = 1` ground state with `A = 2, B = 0`. -/
theorem sineGordonKink_eq_integral (x : ℝ) :
    sineGordonKink x = 2 * (0 + ∫ t in Iic x, sech t) := by
  rw [sineGordonKink_def, integral_Iic_sech]
  ring

/-- The derivative of `sineGordonKink` is `2 \mathrm{sech}(x)`. -/
theorem hasDerivAt_sineGordonKink (x : ℝ) :
    HasDerivAt sineGordonKink (2 * sech x) x := by
  have h : sineGordonKink = fun t ↦ 2 * (2 * Real.arctan (Real.exp t)) := by
    funext t
    rw [sineGordonKink_def]
    ring
  rw [h]
  exact (hasDerivAt_two_mul_arctan_exp x).const_mul 2

private lemma sin_four_mul_arctan_exp (x : ℝ) :
    Real.sin (4 * Real.arctan (Real.exp x)) = -2 * Real.tanh x * sech x := by
  set θ := Real.arctan (Real.exp x)
  have hcos : Real.cos θ = 1 / √(1 + Real.exp x ^ 2) := Real.cos_arctan (Real.exp x)
  have hsin : Real.sin θ = Real.exp x / √(1 + Real.exp x ^ 2) := Real.sin_arctan (Real.exp x)
  have h1 : 1 + Real.exp x ^ 2 > 0 := by positivity
  have hsq : √(1 + Real.exp x ^ 2) ^ 2 = 1 + Real.exp x ^ 2 := Real.sq_sqrt h1.le
  have hsqrt_ne : √(1 + Real.exp x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hsin4 : Real.sin (4 * θ) =
      4 * Real.sin θ * Real.cos θ * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
    have h4 : 4 * θ = 2 * (2 * θ) := by ring
    rw [h4, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul']
    ring
  rw [hsin4, hsin, hcos]
  have hexp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  rw [sech_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  field_simp [hsqrt_ne, hexp, hcosh]
  rw [show √(1 + Real.exp x ^ 2) ^ 4 = (√(1 + Real.exp x ^ 2) ^ 2) ^ 2 by ring, hsq]
  ring

/-- The sine-Gordon kink solves `u''(x) = \sin(u(x))`. -/
theorem sineGordon_blankGordon (x : ℝ) :
    deriv (deriv sineGordonKink) x = Real.sin (sineGordonKink x) := by
  have hd : deriv sineGordonKink = fun t ↦ 2 * sech t :=
    funext fun t ↦ (hasDerivAt_sineGordonKink t).deriv
  rw [hd, ((hasDerivAt_sech x).const_mul 2).deriv, sineGordonKink_def, sin_four_mul_arctan_exp]
  ring

/-- The derivative of `\sin` along the sine-Gordon kink equals `V_1(x) - (-1)`. -/
theorem sineGordon_deriv_nonlinearity (x : ℝ) :
    deriv Real.sin (sineGordonKink x) = poschlTellerPotential 1 x - (-1) := by
  set θ := Real.arctan (Real.exp x)
  have hcos : Real.cos θ = 1 / √(1 + Real.exp x ^ 2) := Real.cos_arctan (Real.exp x)
  have hsin : Real.sin θ = Real.exp x / √(1 + Real.exp x ^ 2) := Real.sin_arctan (Real.exp x)
  have h1 : 1 + Real.exp x ^ 2 > 0 := by positivity
  have hsq : √(1 + Real.exp x ^ 2) ^ 2 = 1 + Real.exp x ^ 2 := Real.sq_sqrt h1.le
  have hsqrt_ne : √(1 + Real.exp x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hcos4 : Real.cos (4 * θ) =
      (Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 - 4 * Real.sin θ ^ 2 * Real.cos θ ^ 2 := by
    have h4 : 4 * θ = 2 * (2 * θ) := by ring
    rw [h4, Real.cos_two_mul', Real.cos_two_mul', Real.sin_two_mul]
    ring
  rw [Real.deriv_sin, sineGordonKink_def, hcos4, hsin, hcos, poschlTellerPotential_def, sech_def,
    Real.cosh_eq, Real.exp_neg]
  have hexp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  field_simp [hsqrt_ne, hexp]
  rw [show √(1 + Real.exp x ^ 2) ^ 4 = (√(1 + Real.exp x ^ 2) ^ 2) ^ 2 by ring, hsq]
  ring

/-- For arbitrary `A ≠ 0` and `B`, `\bar{u}(x) = A(B + 2 \arctan(e^x))` satisfies
`\bar{u}''(x) = (A / 2)\sin((2 / A)\bar{u}(x) - 2B)`, and the affine change of variables
`u(x) = (2 / A)\bar{u}(x) - 2B` recovers `sineGordonKink` and solves `u''(x) = \sin(u(x))`. -/
theorem sineGordon_general_AB {A : ℝ} (hA : A ≠ 0) (B : ℝ) :
    let ubar : ℝ → ℝ := fun x ↦ A * (B + 2 * Real.arctan (Real.exp x))
    let u : ℝ → ℝ := fun x ↦ (2 / A) * ubar x - 2 * B
    (∀ x, deriv (deriv ubar) x = (A / 2) * Real.sin ((2 / A) * ubar x - 2 * B)) ∧
      (∀ x, u x = sineGordonKink x) ∧
      (∀ x, deriv (deriv u) x = Real.sin (u x)) := by
  intro ubar u
  have hu_eq : ∀ x, u x = sineGordonKink x := fun x ↦ by
    simp only [u, ubar, sineGordonKink_def]
    field_simp [hA]
    ring
  have hu_fun : u = sineGordonKink := funext hu_eq
  have hubar_eq : ubar = fun x ↦ A * B + (A / 2) * sineGordonKink x := by
    funext x
    simp only [ubar, sineGordonKink_def]
    ring
  refine ⟨fun x ↦ ?_, hu_eq, fun x ↦ by rw [hu_fun]; exact sineGordon_blankGordon x⟩
  have hd1 : ∀ t, HasDerivAt ubar ((A / 2) * (2 * sech t)) t := fun t ↦ by
    rw [hubar_eq]
    have h := (hasDerivAt_const t (A * B)).add ((hasDerivAt_sineGordonKink t).const_mul (A / 2))
    rwa [zero_add] at h
  have hd1_fun : deriv ubar = fun t ↦ (A / 2) * (2 * sech t) := funext fun t ↦ (hd1 t).deriv
  have hd2 : HasDerivAt (deriv ubar) ((A / 2) * (2 * (-Real.tanh x * sech x))) x := by
    rw [hd1_fun]
    exact ((hasDerivAt_sech x).const_mul 2).const_mul (A / 2)
  rw [hd2.deriv, show (2 / A) * ubar x - 2 * B = sineGordonKink x from hu_eq x,
    sineGordonKink_def, sin_four_mul_arctan_exp]
  ring

/-- Counterexample to the misprinted variable change `u_{\mathrm{paper}}(x) = (A / 2)
\sin(2 \bar{u}(x) / A - 2B)`: for `A = 2, B = 0` at `x = \log(\sqrt{3})`,
`(A / 2)\sin((2 / A)\bar{u}(x) - 2B) ≠ \sin(u_{\mathrm{paper}}(x))`. -/
theorem sineGordon_substitution_counterexample :
    let A : ℝ := 2
    let B : ℝ := 0
    let ubar : ℝ → ℝ := fun x ↦ A * (B + 2 * Real.arctan (Real.exp x))
    let uPaper : ℝ → ℝ := fun x ↦ (A / 2) * Real.sin (2 * ubar x / A - 2 * B)
    let x : ℝ := Real.log (√3)
    (A / 2) * Real.sin ((2 / A) * ubar x - 2 * B) ≠ Real.sin (uPaper x) := by
  intro A B ubar uPaper x
  have hsqrt3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hubar : ubar x = 4 * Real.pi / 3 := by
    simp only [ubar, A, B, x]
    rw [Real.exp_log hsqrt3_pos, Real.arctan_sqrt_three]
    ring
  have hsin : Real.sin (4 * Real.pi / 3) = -(√3 / 2) := by
    rw [show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_three]
  have hval : (A / 2) * Real.sin ((2 / A) * ubar x - 2 * B) = -(√3 / 2) := by
    simp only [A, B, hubar]
    rw [show (2 / 2 : ℝ) * (4 * Real.pi / 3) - 2 * 0 = 4 * Real.pi / 3 by ring, hsin]
    ring
  have hup : uPaper x = -(√3 / 2) := by
    simp only [uPaper, A, B, hubar]
    rw [show 2 * (4 * Real.pi / 3) / 2 - 2 * 0 = 4 * Real.pi / 3 by ring, hsin]
    ring
  rw [hval, hup]
  intro heq
  have hne : (-(√3 / 2) : ℝ) ≠ 0 := by linarith
  have hlt := Real.abs_sin_lt_abs hne
  rw [← heq] at hlt
  exact lt_irrefl _ hlt

/-! ### Row 2 (`n = 2`): `\phi^4` model -/

/-- The improper integral `∫ t in Iic x, sech t ^ 2 = tanh x + 1`. -/
theorem integral_Iic_sech_sq (x : ℝ) :
    ∫ t in Iic x, sech t ^ 2 = Real.tanh x + 1 := by
  have hderiv : ∀ t, HasDerivAt Real.tanh (sech t ^ 2) t := fun t ↦ by
    have hcosh : 1 / Real.cosh t ^ 2 = sech t ^ 2 := by rw [sech_def, inv_pow, one_div]
    simpa [hcosh] using Real.hasDerivAt_tanh t
  have hcont : Continuous (fun t ↦ sech t ^ 2) := by
    change Continuous (fun t ↦ (Real.cosh t)⁻¹ ^ 2)
    exact (Real.continuous_cosh.inv₀ fun t ↦ (Real.cosh_pos t).ne').pow 2
  have h := (integral_Iic_eq_sub_of_hasDerivAt_of_tendsto_atBot
    hderiv hcont (fun _ ↦ sq_nonneg _) Real.tendsto_tanh_atBot x).2
  linarith

/-- The `\phi^4` kink `u(x) = \tanh(x)`. -/
noncomputable def phi4Kink (x : ℝ) : ℝ :=
  Real.tanh x

/-- Definitional unfolding of `phi4Kink`. -/
theorem phi4Kink_def (x : ℝ) : phi4Kink x = Real.tanh x :=
  rfl

/-- The `\phi^4` kink arises from integrating the `n = 2` ground state with `A = 1, B = -1`. -/
theorem phi4Kink_eq_integral (x : ℝ) :
    phi4Kink x = 1 * (-1 + ∫ t in Iic x, sech t ^ 2) := by
  rw [phi4Kink_def, integral_Iic_sech_sq]
  ring

/-- The `\phi^4` nonlinearity `F(u) = -2u + 2u^3`. -/
def phi4Nonlinearity (u : ℝ) : ℝ :=
  -2 * u + 2 * u ^ 3

/-- Definitional unfolding of `phi4Nonlinearity`. -/
theorem phi4Nonlinearity_def (u : ℝ) : phi4Nonlinearity u = -2 * u + 2 * u ^ 3 :=
  rfl

/-- The `\phi^4` kink solves `u''(x) = -2u(x) + 2u(x)^3`. -/
theorem phi4_blankGordon (x : ℝ) :
    deriv (deriv phi4Kink) x = phi4Nonlinearity (phi4Kink x) := by
  have hkink : phi4Kink = Real.tanh := rfl
  have hd : deriv phi4Kink = fun t ↦ sech t ^ 2 := by
    funext t
    rw [hkink, Real.deriv_tanh, sech_def, inv_pow, one_div]
  rw [hd, (hasDerivAt_sech_pow 2 x).deriv, phi4Nonlinearity_def, phi4Kink_def]
  have hsq : sech x ^ 2 = 1 - Real.tanh x ^ 2 := by linarith [sech_sq_add_tanh_sq x]
  rw [hsq]
  push_cast
  ring

/-- The derivative of `phi4Nonlinearity` along `phi4Kink` equals `V_2(x) - (-4)`. -/
theorem phi4_deriv_nonlinearity (x : ℝ) :
    deriv phi4Nonlinearity (phi4Kink x) = poschlTellerPotential 2 x - (-4) := by
  set u := phi4Kink x
  have hderiv : HasDerivAt phi4Nonlinearity (-2 + 6 * u ^ 2) u := by
    have h1 : HasDerivAt (fun y : ℝ ↦ -2 * y) (-2) u := by
      simpa using (hasDerivAt_id (𝕜 := ℝ) u).const_mul (-2 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y ^ 3) (6 * u ^ 2) u := by
      have hp := (hasDerivAt_pow 3 u).const_mul (2 : ℝ)
      have hd : (2 : ℝ) * (((3 : ℕ) : ℝ) * u ^ (3 - 1)) = 6 * u ^ 2 := by
        push_cast; ring
      rwa [hd] at hp
    exact h1.add h2
  rw [hderiv.deriv, show u = Real.tanh x from rfl, poschlTellerPotential_def]
  have hsq : Real.tanh x ^ 2 = 1 - sech x ^ 2 := by linarith [sech_sq_add_tanh_sq x]
  rw [hsq]
  ring

/-! ### Row 3 (`n = 3`): non-elementary Pöschl–Teller nonlinearity -/

/-- The `n = 3` Pöschl–Teller kink `\bar{u}(x) = \arctan(e^x) + \sinh(x) / (2 \cosh^2(x))`. -/
noncomputable def poschlTeller3Kink (x : ℝ) : ℝ :=
  Real.arctan (Real.exp x) + Real.sinh x / (2 * Real.cosh x ^ 2)

/-- Definitional unfolding of `poschlTeller3Kink`. -/
theorem poschlTeller3Kink_def (x : ℝ) :
    poschlTeller3Kink x = Real.arctan (Real.exp x) + Real.sinh x / (2 * Real.cosh x ^ 2) :=
  rfl

/-- The derivative of `poschlTeller3Kink` is `\mathrm{sech}^3(x)`. -/
theorem hasDerivAt_poschlTeller3Kink (x : ℝ) :
    HasDerivAt poschlTeller3Kink (sech x ^ 3) x := by
  have h1 : HasDerivAt (fun t ↦ Real.arctan (Real.exp t)) ((1 / 2) * sech x) x := by
    have h := (hasDerivAt_two_mul_arctan_exp x).const_mul (1 / 2 : ℝ)
    have hf : (fun t ↦ (1 / 2 : ℝ) * (2 * Real.arctan (Real.exp t))) =
        fun t ↦ Real.arctan (Real.exp t) := by funext t; ring
    rwa [hf] at h
  have hd_den : HasDerivAt (fun t ↦ 2 * Real.cosh t ^ 2)
      (2 * (((2 : ℕ) : ℝ) * Real.cosh x ^ 1 * Real.sinh x)) x :=
    ((Real.hasDerivAt_cosh x).pow 2).const_mul 2
  have h2 : HasDerivAt (fun t ↦ Real.sinh t / (2 * Real.cosh t ^ 2))
      ((Real.cosh x * (2 * Real.cosh x ^ 2) -
        Real.sinh x * (2 * (((2 : ℕ) : ℝ) * Real.cosh x ^ 1 * Real.sinh x))) /
        (2 * Real.cosh x ^ 2) ^ 2) x :=
    (Real.hasDerivAt_sinh x).div hd_den (by positivity)
  have hsum : HasDerivAt poschlTeller3Kink
      ((1 / 2) * sech x +
        (Real.cosh x * (2 * Real.cosh x ^ 2) -
          Real.sinh x * (2 * (((2 : ℕ) : ℝ) * Real.cosh x ^ 1 * Real.sinh x))) /
          (2 * Real.cosh x ^ 2) ^ 2) x := h1.add h2
  have hd_eq : (1 / 2) * sech x +
      (Real.cosh x * (2 * Real.cosh x ^ 2) -
        Real.sinh x * (2 * (((2 : ℕ) : ℝ) * Real.cosh x ^ 1 * Real.sinh x))) /
        (2 * Real.cosh x ^ 2) ^ 2 = sech x ^ 3 := by
    have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have hpyth : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq x]
    rw [sech_def, inv_pow]
    push_cast
    field_simp [hc]
    linear_combination -2 * hpyth
  rwa [hd_eq] at hsum

private lemma tendsto_sinh_div_two_cosh_sq_atBot :
    Tendsto (fun t ↦ Real.sinh t / (2 * Real.cosh t ^ 2)) atBot (𝓝 0) := by
  have hrewrite : (fun t ↦ Real.sinh t / (2 * Real.cosh t ^ 2)) =
      fun t ↦ Real.tanh t * ((2 * Real.cosh t)⁻¹) := by
    funext t
    rw [Real.tanh_eq_sinh_div_cosh]
    have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    field_simp [hc]
  rw [hrewrite]
  have hinv : Tendsto (fun t ↦ (2 * Real.cosh t)⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_cosh_atBot.const_mul_atTop two_pos)
  simpa using Real.tendsto_tanh_atBot.mul hinv

private lemma tendsto_sinh_div_two_cosh_sq_atTop :
    Tendsto (fun t ↦ Real.sinh t / (2 * Real.cosh t ^ 2)) atTop (𝓝 0) := by
  have hrewrite : (fun t ↦ Real.sinh t / (2 * Real.cosh t ^ 2)) =
      fun t ↦ Real.tanh t * ((2 * Real.cosh t)⁻¹) := by
    funext t
    rw [Real.tanh_eq_sinh_div_cosh]
    have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    field_simp [hc]
  rw [hrewrite]
  have hinv : Tendsto (fun t ↦ (2 * Real.cosh t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_cosh_atTop.const_mul_atTop two_pos)
  simpa using Real.tendsto_tanh_atTop.mul hinv

private lemma tendsto_poschlTeller3Kink_atBot :
    Tendsto poschlTeller3Kink atBot (𝓝 0) := by
  have h := tendsto_arctan_exp_atBot.add tendsto_sinh_div_two_cosh_sq_atBot
  rwa [add_zero] at h

private lemma tendsto_poschlTeller3Kink_atTop :
    Tendsto poschlTeller3Kink atTop (𝓝 (Real.pi / 2)) := by
  have hat : Tendsto (fun t ↦ Real.arctan (Real.exp t)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp Real.tendsto_exp_atTop
  have h := hat.add tendsto_sinh_div_two_cosh_sq_atTop
  rwa [add_zero] at h

/-- The improper integral `∫ t in Iic x, sech t ^ 3 = arctan (exp x) + sinh x / (2 * cosh x ^ 2)`.
-/
theorem integral_Iic_sech_cube (x : ℝ) :
    ∫ t in Iic x, sech t ^ 3 =
      Real.arctan (Real.exp x) + Real.sinh x / (2 * Real.cosh x ^ 2) := by
  have hcont : Continuous (fun t ↦ sech t ^ 3) := by
    change Continuous (fun t ↦ (Real.cosh t)⁻¹ ^ 3)
    exact (Real.continuous_cosh.inv₀ fun t ↦ (Real.cosh_pos t).ne').pow 3
  have h := (integral_Iic_eq_sub_of_hasDerivAt_of_tendsto_atBot
    hasDerivAt_poschlTeller3Kink hcont (fun t ↦ pow_nonneg (sech_pos t).le 3)
    tendsto_poschlTeller3Kink_atBot x).2
  rw [h, sub_zero, poschlTeller3Kink_def]

/-- `poschlTeller3Kink` equals the `A = 1, B = 0` integral of the `n = 3` ground state. -/
theorem poschlTeller3Kink_eq_integral (x : ℝ) :
    poschlTeller3Kink x = 1 * (0 + ∫ t in Iic x, sech t ^ 3) := by
  rw [poschlTeller3Kink_def, integral_Iic_sech_cube]
  ring

/-- `poschlTeller3Kink` is strictly increasing on `ℝ`. -/
theorem strictMono_poschlTeller3Kink : StrictMono poschlTeller3Kink :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_poschlTeller3Kink x).deriv]
    exact pow_pos (sech_pos x) 3

/-- The range of `poschlTeller3Kink` is the open interval `(0, π / 2)`. -/
theorem range_poschlTeller3Kink :
    range poschlTeller3Kink = Ioo 0 (Real.pi / 2) := by
  have hbot := tendsto_poschlTeller3Kink_atBot
  have htop := tendsto_poschlTeller3Kink_atTop
  have hcont : Continuous poschlTeller3Kink :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_poschlTeller3Kink x).continuousAt
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    refine ⟨?_, ?_⟩
    · have hge : 0 ≤ poschlTeller3Kink (x - 1) :=
        le_of_tendsto hbot <| by
          filter_upwards [Iic_mem_atBot (x - 1)] with y hy
          exact strictMono_poschlTeller3Kink.monotone hy
      exact lt_of_le_of_lt hge (strictMono_poschlTeller3Kink (sub_one_lt x))
    · have hlt : poschlTeller3Kink x < poschlTeller3Kink (x + 1) :=
        strictMono_poschlTeller3Kink (lt_add_one x)
      have hle : poschlTeller3Kink (x + 1) ≤ Real.pi / 2 :=
        ge_of_tendsto htop <| by
          filter_upwards [Ici_mem_atTop (x + 1)] with y hy
          exact strictMono_poschlTeller3Kink.monotone hy
      exact lt_of_lt_of_le hlt hle
  · intro y hy
    have h1 : ∀ᶠ t in atBot, poschlTeller3Kink t < y :=
      hbot.eventually (gt_mem_nhds hy.1)
    have h2 : ∀ᶠ t in atTop, y < poschlTeller3Kink t :=
      htop.eventually (lt_mem_nhds hy.2)
    obtain ⟨a, ha⟩ := h1.exists
    obtain ⟨b, hb⟩ := h2.exists
    have hab : a ≤ b := by
      by_contra h
      have hba : b < a := lt_of_not_ge h
      linarith [strictMono_poschlTeller3Kink hba]
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha.le, hb.le⟩
    exact ⟨x, hx⟩

/-- The implicitly defined `n = 3` nonlinearity
`F_3(u) = -3 \mathrm{sech}(\bar{u}_3^{-1}(u))^3 \tanh(\bar{u}_3^{-1}(u))`. -/
noncomputable def poschlTeller3Nonlinearity (u : ℝ) : ℝ :=
  -3 * sech (Function.invFun poschlTeller3Kink u) ^ 3 *
    Real.tanh (Function.invFun poschlTeller3Kink u)

/-- Definitional unfolding of `poschlTeller3Nonlinearity`. -/
theorem poschlTeller3Nonlinearity_def (u : ℝ) :
    poschlTeller3Nonlinearity u =
      -3 * sech (Function.invFun poschlTeller3Kink u) ^ 3 *
        Real.tanh (Function.invFun poschlTeller3Kink u) :=
  rfl

/-- `poschlTeller3Kink` solves the blank-Gordon ODE `u''(x) = F_3(u(x))`. -/
theorem poschlTeller3_blankGordon (x : ℝ) :
    deriv (deriv poschlTeller3Kink) x = poschlTeller3Nonlinearity (poschlTeller3Kink x) := by
  have hd : deriv poschlTeller3Kink = fun t ↦ sech t ^ 3 :=
    funext fun t ↦ (hasDerivAt_poschlTeller3Kink t).deriv
  have hinv : Function.invFun poschlTeller3Kink (poschlTeller3Kink x) = x :=
    Function.leftInverse_invFun strictMono_poschlTeller3Kink.injective x
  rw [hd, (hasDerivAt_sech_pow 3 x).deriv, poschlTeller3Nonlinearity_def, hinv]
  push_cast
  ring

/-- The derivative of `poschlTeller3Nonlinearity` at `poschlTeller3Kink x` is
`V_3(x) - (-9)`. -/
theorem hasDerivAt_poschlTeller3Nonlinearity (x : ℝ) :
    HasDerivAt poschlTeller3Nonlinearity (poschlTellerPotential 3 x - (-9))
      (poschlTeller3Kink x) := by
  set u := poschlTeller3Kink
  set g := Function.invFun u
  have hleft : Function.LeftInverse g u :=
    Function.leftInverse_invFun strictMono_poschlTeller3Kink.injective
  have hright : ∀ y ∈ Ioo 0 (Real.pi / 2), u (g y) = y := by
    intro y hy
    rw [← range_poschlTeller3Kink] at hy
    exact Function.invFun_eq hy
  have hu_mem : u x ∈ Ioo 0 (Real.pi / 2) := by
    rw [← range_poschlTeller3Kink]
    exact mem_range_self x
  have hcont_g : ContinuousAt g (u x) := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hx_lt : u (x - ε / 2) < u x := strictMono_poschlTeller3Kink (by linarith)
    have hlt_x : u x < u (x + ε / 2) := strictMono_poschlTeller3Kink (by linarith)
    have hmem_Ioo : Ioo (u (x - ε / 2)) (u (x + ε / 2)) ∈ 𝓝 (u x) :=
      Ioo_mem_nhds hx_lt hlt_x
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hmem_Ioo
    refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
    have hy_Ioo : y ∈ Ioo (u (x - ε / 2)) (u (x + ε / 2)) := hball hy
    have hy_range : y ∈ Ioo 0 (Real.pi / 2) := by
      have ha : 0 < u (x - ε / 2) := by
        have hmem : u (x - ε / 2) ∈ Ioo 0 (Real.pi / 2) := by
          rw [← range_poschlTeller3Kink]; exact mem_range_self _
        exact hmem.1
      have hb : u (x + ε / 2) < Real.pi / 2 := by
        have hmem : u (x + ε / 2) ∈ Ioo 0 (Real.pi / 2) := by
          rw [← range_poschlTeller3Kink]; exact mem_range_self _
        exact hmem.2
      exact ⟨lt_trans ha hy_Ioo.1, lt_trans hy_Ioo.2 hb⟩
    have hgy_eq : poschlTeller3Kink (g y) = y := hright y hy_range
    have hlo : x - ε / 2 < g y := by
      apply strictMono_poschlTeller3Kink.lt_iff_lt.mp
      rw [hgy_eq]
      exact hy_Ioo.1
    have hhi : g y < x + ε / 2 := by
      apply strictMono_poschlTeller3Kink.lt_iff_lt.mp
      rw [hgy_eq]
      exact hy_Ioo.2
    rw [Real.dist_eq, hleft x, abs_lt]
    constructor <;> linarith
  have hev : ∀ᶠ y in 𝓝 (u x), u (g y) = y := by
    filter_upwards [isOpen_Ioo.mem_nhds hu_mem] with y hy
    exact hright y hy
  have hg_deriv : HasDerivAt g (sech x ^ 3)⁻¹ (u x) := by
    have hu' : HasDerivAt u (sech x ^ 3) (g (u x)) := by
      rw [hleft x]
      exact hasDerivAt_poschlTeller3Kink x
    exact hu'.of_local_left_inverse hcont_g (pow_ne_zero 3 (sech_ne_zero x)) hev
  let hfun : ℝ → ℝ := fun t ↦ -3 * sech t ^ 3 * Real.tanh t
  have hh_deriv : HasDerivAt hfun ((9 - 12 * sech x ^ 2) * sech x ^ 3) (g (u x)) := by
    rw [hleft x]
    have hd_sech3 : HasDerivAt (deriv (fun t ↦ sech t ^ 3))
        (((3 : ℝ) ^ 2 - (3 : ℝ) * ((3 : ℝ) + 1) * sech x ^ 2) * sech x ^ 3) x :=
      hasDerivAt_deriv_sech_pow 3 x
    have hfun_eq : hfun = deriv (fun t ↦ sech t ^ 3) := by
      funext t
      rw [(hasDerivAt_sech_pow 3 t).deriv]
      simp only [hfun]
      push_cast
      ring
    rw [hfun_eq]
    have hnum : ((3 : ℝ) ^ 2 - (3 : ℝ) * ((3 : ℝ) + 1) * sech x ^ 2) * sech x ^ 3 =
        (9 - 12 * sech x ^ 2) * sech x ^ 3 := by ring
    rwa [hnum] at hd_sech3
  have hcomp : HasDerivAt (hfun ∘ g) (((9 - 12 * sech x ^ 2) * sech x ^ 3) * (sech x ^ 3)⁻¹)
      (u x) := hh_deriv.comp (u x) hg_deriv
  have hF_eq : poschlTeller3Nonlinearity = hfun ∘ g := rfl
  rw [hF_eq]
  have hval : ((9 - 12 * sech x ^ 2) * sech x ^ 3) * (sech x ^ 3)⁻¹ =
      poschlTellerPotential 3 x - (-9) := by
    have hs3 : sech x ^ 3 ≠ 0 := pow_ne_zero 3 (sech_ne_zero x)
    rw [mul_assoc, mul_inv_cancel₀ hs3, mul_one, poschlTellerPotential_def]
    ring
  rwa [hval] at hcomp

/-! ### Row 4 (`n = 4`): repaired kink, nonlinearity, and table counterexamples -/

/-- The improper integral
`∫ t in Iic x, sech t ^ 4 = tanh x - (1 / 3) * tanh x ^ 3 + 2 / 3`. -/
theorem integral_Iic_sech_four (x : ℝ) :
    ∫ t in Iic x, sech t ^ 4 = Real.tanh x - (1 / 3) * Real.tanh x ^ 3 + 2 / 3 := by
  let F : ℝ → ℝ := fun t ↦ Real.tanh t - (1 / 3) * Real.tanh t ^ 3
  have hderiv : ∀ t, HasDerivAt F (sech t ^ 4) t := fun t ↦ by
    have hcosh : 1 / Real.cosh t ^ 2 = sech t ^ 2 := by rw [sech_def, inv_pow, one_div]
    have h1 : HasDerivAt Real.tanh (sech t ^ 2) t := by
      simpa [hcosh] using Real.hasDerivAt_tanh t
    have h2 : HasDerivAt (fun s ↦ (1 / 3 : ℝ) * Real.tanh s ^ 3)
        ((1 / 3 : ℝ) * (((3 : ℕ) : ℝ) * Real.tanh t ^ 2 * sech t ^ 2)) t :=
      (h1.pow 3).const_mul (1 / 3 : ℝ)
    have hsub : HasDerivAt F
        (sech t ^ 2 - (1 / 3 : ℝ) * (((3 : ℕ) : ℝ) * Real.tanh t ^ 2 * sech t ^ 2)) t :=
      h1.sub h2
    have hsq : 1 - Real.tanh t ^ 2 = sech t ^ 2 := by linarith [sech_sq_add_tanh_sq t]
    have hd_eq : sech t ^ 2 - (1 / 3 : ℝ) * (((3 : ℕ) : ℝ) * Real.tanh t ^ 2 * sech t ^ 2) =
        sech t ^ 4 := by
      push_cast
      linear_combination sech t ^ 2 * hsq
    rwa [hd_eq] at hsub
  have hcont : Continuous (fun t ↦ sech t ^ 4) := by
    change Continuous (fun t ↦ (Real.cosh t)⁻¹ ^ 4)
    exact (Real.continuous_cosh.inv₀ fun t ↦ (Real.cosh_pos t).ne').pow 4
  have htend : Tendsto F atBot (𝓝 (-(2 / 3))) := by
    have hlim : Tendsto F atBot (𝓝 (-1 - (1 / 3 : ℝ) * (-1) ^ 3)) :=
      Real.tendsto_tanh_atBot.sub ((Real.tendsto_tanh_atBot.pow 3).const_mul (1 / 3 : ℝ))
    have hnum : (-1 : ℝ) - (1 / 3 : ℝ) * (-1) ^ 3 = -(2 / 3) := by norm_num
    rwa [hnum] at hlim
  have h := (integral_Iic_eq_sub_of_hasDerivAt_of_tendsto_atBot
    hderiv hcont (fun t ↦ pow_nonneg (sech_pos t).le 4) htend x).2
  rw [h]
  simp only [F]
  ring

/-- The repaired `n = 4` Pöschl–Teller kink
`\bar{u}(x) = (3 / 2)\tanh(x) - (1 / 2)\tanh^3(x)`. -/
noncomputable def poschlTeller4Kink (x : ℝ) : ℝ :=
  (3 / 2) * Real.tanh x - (1 / 2) * Real.tanh x ^ 3

/-- Definitional unfolding of `poschlTeller4Kink`. -/
theorem poschlTeller4Kink_def (x : ℝ) :
    poschlTeller4Kink x = (3 / 2) * Real.tanh x - (1 / 2) * Real.tanh x ^ 3 :=
  rfl

/-- `poschlTeller4Kink` equals the `A = 3 / 2, B = -2 / 3` integral of `\mathrm{sech}^4`. -/
theorem poschlTeller4Kink_eq_integral (x : ℝ) :
    poschlTeller4Kink x = (3 / 2) * (-(2 / 3) + ∫ t in Iic x, sech t ^ 4) := by
  rw [poschlTeller4Kink_def, integral_Iic_sech_four]
  ring

/-- The derivative of `poschlTeller4Kink` is `(3 / 2)\mathrm{sech}^4(x)`. -/
theorem hasDerivAt_poschlTeller4Kink (x : ℝ) :
    HasDerivAt poschlTeller4Kink ((3 / 2) * sech x ^ 4) x := by
  have hcosh : 1 / Real.cosh x ^ 2 = sech x ^ 2 := by rw [sech_def, inv_pow, one_div]
  have ht : HasDerivAt Real.tanh (sech x ^ 2) x := by
    simpa [hcosh] using Real.hasDerivAt_tanh x
  have h1 : HasDerivAt (fun s ↦ (3 / 2 : ℝ) * Real.tanh s) ((3 / 2 : ℝ) * sech x ^ 2) x :=
    ht.const_mul (3 / 2 : ℝ)
  have h2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Real.tanh s ^ 3)
      ((1 / 2 : ℝ) * (((3 : ℕ) : ℝ) * Real.tanh x ^ 2 * sech x ^ 2)) x :=
    (ht.pow 3).const_mul (1 / 2 : ℝ)
  have hsub : HasDerivAt poschlTeller4Kink
      ((3 / 2 : ℝ) * sech x ^ 2 -
        (1 / 2 : ℝ) * (((3 : ℕ) : ℝ) * Real.tanh x ^ 2 * sech x ^ 2)) x := h1.sub h2
  have hsq : 1 - Real.tanh x ^ 2 = sech x ^ 2 := by linarith [sech_sq_add_tanh_sq x]
  have hd_eq : (3 / 2 : ℝ) * sech x ^ 2 -
      (1 / 2 : ℝ) * (((3 : ℕ) : ℝ) * Real.tanh x ^ 2 * sech x ^ 2) = (3 / 2) * sech x ^ 4 := by
    push_cast
    linear_combination (3 / 2 : ℝ) * sech x ^ 2 * hsq
  rwa [hd_eq] at hsub

/-- The auxiliary function `\varphi(u) = \sin(\arcsin(u) / 3)`. -/
noncomputable def phiAux (u : ℝ) : ℝ :=
  Real.sin (Real.arcsin u / 3)

/-- Definitional unfolding of `phiAux`. -/
theorem phiAux_def (u : ℝ) : phiAux u = Real.sin (Real.arcsin u / 3) :=
  rfl

/-- Exact inversion identity `\tanh(x) = 2\varphi(\bar{u}_4(x))` for the `n = 4` kink. -/
theorem tanh_eq_two_mul_phiAux_poschlTeller4Kink (x : ℝ) :
    Real.tanh x = 2 * phiAux (poschlTeller4Kink x) := by
  set t := Real.tanh x
  set θ := Real.arcsin (t / 2)
  have ht_lo : -1 < t := Real.neg_one_lt_tanh x
  have ht_hi : t < 1 := Real.tanh_lt_one x
  have hsin_θ : Real.sin θ = t / 2 := Real.sin_arcsin (by linarith) (by linarith)
  have hθ_lo : -(Real.pi / 6) ≤ θ := by
    have h : -(1 / 2 : ℝ) ≤ t / 2 := by linarith
    have h' := Real.arcsin_le_arcsin h
    rw [Real.arcsin_neg, show Real.arcsin (1 / 2) = Real.pi / 6 by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]] at h'
    exact h'
  have hθ_hi : θ ≤ Real.pi / 6 := by
    have h : t / 2 ≤ (1 / 2 : ℝ) := by linarith
    have h' := Real.arcsin_le_arcsin h
    rw [show Real.arcsin (1 / 2) = Real.pi / 6 by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]] at h'
    exact h'
  have hsin3 : Real.sin (3 * θ) = poschlTeller4Kink x := by
    rw [Real.sin_three_mul, hsin_θ, poschlTeller4Kink_def]
    ring
  have harcsin : Real.arcsin (poschlTeller4Kink x) = 3 * θ := by
    rw [← hsin3]
    exact Real.arcsin_sin (by linarith) (by linarith)
  rw [phiAux_def, harcsin, show 3 * θ / 3 = θ by ring, hsin_θ]
  ring

/-- The repaired `n = 4` nonlinearity `F_4(u) = -12\varphi(u)(1 - 4\varphi(u)^2)^2`. -/
noncomputable def poschlTeller4Nonlinearity (u : ℝ) : ℝ :=
  -12 * phiAux u * (1 - 4 * phiAux u ^ 2) ^ 2

/-- Definitional unfolding of `poschlTeller4Nonlinearity`. -/
theorem poschlTeller4Nonlinearity_def (u : ℝ) :
    poschlTeller4Nonlinearity u = -12 * phiAux u * (1 - 4 * phiAux u ^ 2) ^ 2 :=
  rfl

/-- The repaired `n = 4` kink solves `u''(x) = F_4(u(x))`. -/
theorem poschlTeller4_blankGordon (x : ℝ) :
    deriv (deriv poschlTeller4Kink) x = poschlTeller4Nonlinearity (poschlTeller4Kink x) := by
  have hd : deriv poschlTeller4Kink = fun t ↦ (3 / 2) * sech t ^ 4 :=
    funext fun t ↦ (hasDerivAt_poschlTeller4Kink t).deriv
  rw [hd, ((hasDerivAt_sech_pow 4 x).const_mul (3 / 2)).deriv, poschlTeller4Nonlinearity_def]
  have hphi : phiAux (poschlTeller4Kink x) = Real.tanh x / 2 := by
    linarith [tanh_eq_two_mul_phiAux_poschlTeller4Kink x]
  have hsq : sech x ^ 2 = 1 - Real.tanh x ^ 2 := by linarith [sech_sq_add_tanh_sq x]
  rw [hphi, show sech x ^ 4 = (sech x ^ 2) ^ 2 by ring, hsq]
  push_cast
  ring

private lemma poschlTeller4Kink_mem_Ioo (x : ℝ) :
    poschlTeller4Kink x ∈ Ioo (-1 : ℝ) 1 := by
  set t := Real.tanh x
  have ht_lo : -1 < t := Real.neg_one_lt_tanh x
  have ht_hi : t < 1 := Real.tanh_lt_one x
  have h1 : 1 - poschlTeller4Kink x = (1 - t) ^ 2 * (2 + t) / 2 := by
    rw [poschlTeller4Kink_def]; ring
  have h2 : poschlTeller4Kink x + 1 = (1 + t) ^ 2 * (2 - t) / 2 := by
    rw [poschlTeller4Kink_def]; ring
  have hp1 : 0 < (1 - t) ^ 2 * (2 + t) / 2 := by
    have : 0 < (1 - t) ^ 2 := sq_pos_of_pos (by linarith)
    have : 0 < 2 + t := by linarith
    positivity
  have hp2 : 0 < (1 + t) ^ 2 * (2 - t) / 2 := by
    have : 0 < (1 + t) ^ 2 := sq_pos_of_pos (by linarith)
    have : 0 < 2 - t := by linarith
    positivity
  exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_phiAux_at_kink (x : ℝ) :
    HasDerivAt phiAux ((1 / 3) * (1 - Real.tanh x ^ 2)⁻¹) (poschlTeller4Kink x) := by
  set u := poschlTeller4Kink x
  have hu := poschlTeller4Kink_mem_Ioo x
  have harcsin : HasDerivAt Real.arcsin (1 / √(1 - u ^ 2)) u :=
    Real.hasDerivAt_arcsin hu.1.ne' hu.2.ne
  have hdiv : HasDerivAt (fun y ↦ Real.arcsin y / 3) ((1 / √(1 - u ^ 2)) / 3) u :=
    harcsin.div_const 3
  have hcomp : HasDerivAt phiAux (Real.cos (Real.arcsin u / 3) * ((1 / √(1 - u ^ 2)) / 3)) u :=
    (Real.hasDerivAt_sin (Real.arcsin u / 3)).comp u hdiv
  set θ := Real.arcsin u / 3
  have hsin_θ : Real.sin θ = Real.tanh x / 2 := by
    have h := tanh_eq_two_mul_phiAux_poschlTeller4Kink x
    rw [phiAux_def] at h
    change Real.tanh x = 2 * Real.sin θ at h
    linarith
  have hθ_abs : -(Real.pi / 2) ≤ θ ∧ θ ≤ Real.pi / 2 := by
    have h1 := Real.neg_pi_div_two_le_arcsin u
    have h2 := Real.arcsin_le_pi_div_two u
    have hθ_def : θ = Real.arcsin u / 3 := rfl
    rw [hθ_def]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_nonneg : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ_abs
  have hcos_sq : Real.cos θ ^ 2 = 1 - Real.tanh x ^ 2 / 4 := by
    have h := Real.sin_sq_add_cos_sq θ
    rw [hsin_θ] at h
    linarith
  have hcos_pos : 0 < Real.cos θ := by
    have ht_sq : Real.tanh x ^ 2 < 1 := by
      rw [sq_lt_one_iff_abs_lt_one, abs_lt]
      exact ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩
    have hcs : 0 < Real.cos θ ^ 2 := by linarith
    exact lt_of_le_of_ne hcos_nonneg (fun h ↦ by rw [← h] at hcs; norm_num at hcs)
  have hu_sq : 1 - u ^ 2 = (1 - Real.tanh x ^ 2) ^ 2 * (1 - Real.tanh x ^ 2 / 4) := by
    simp only [u, poschlTeller4Kink_def]
    ring
  have hsech_pos : 0 < 1 - Real.tanh x ^ 2 := by
    have h := sech_sq_add_tanh_sq x
    have hs : 0 < sech x ^ 2 := sq_pos_of_pos (sech_pos x)
    linarith
  have hsqrt : √(1 - u ^ 2) = (1 - Real.tanh x ^ 2) * Real.cos θ := by
    rw [hu_sq, ← hcos_sq, ← mul_pow, Real.sqrt_sq (mul_nonneg hsech_pos.le hcos_nonneg)]
  have hd_eq : Real.cos (Real.arcsin u / 3) * ((1 / √(1 - u ^ 2)) / 3) =
      (1 / 3) * (1 - Real.tanh x ^ 2)⁻¹ := by
    change Real.cos θ * ((1 / √(1 - u ^ 2)) / 3) = (1 / 3) * (1 - Real.tanh x ^ 2)⁻¹
    rw [hsqrt]
    field_simp [hcos_pos.ne', hsech_pos.ne']
  rwa [hd_eq] at hcomp

/-- The derivative of `poschlTeller4Nonlinearity` at `poschlTeller4Kink x` equals
`V_4(x) - (-16)`. -/
theorem hasDerivAt_poschlTeller4Nonlinearity (x : ℝ) :
    HasDerivAt poschlTeller4Nonlinearity (poschlTellerPotential 4 x - (-16))
      (poschlTeller4Kink x) := by
  let g : ℝ → ℝ := fun p ↦ -12 * p * (1 - 4 * p ^ 2) ^ 2
  have hg : ∀ p, HasDerivAt g (-12 * (1 - 4 * p ^ 2) * (1 - 20 * p ^ 2)) p := fun p ↦ by
    have hg_poly : g = fun q ↦ -12 * q + 96 * q ^ 3 - 192 * q ^ 5 := by
      funext q; simp only [g]; ring
    rw [hg_poly]
    have h1 : HasDerivAt (fun q : ℝ ↦ -12 * q) (-12) p := by
      simpa using (hasDerivAt_id (𝕜 := ℝ) p).const_mul (-12 : ℝ)
    have h2 : HasDerivAt (fun q : ℝ ↦ 96 * q ^ 3)
        ((96 : ℝ) * (((3 : ℕ) : ℝ) * p ^ (3 - 1))) p :=
      (hasDerivAt_pow 3 p).const_mul (96 : ℝ)
    have h3 : HasDerivAt (fun q : ℝ ↦ 192 * q ^ 5)
        ((192 : ℝ) * (((5 : ℕ) : ℝ) * p ^ (5 - 1))) p :=
      (hasDerivAt_pow 5 p).const_mul (192 : ℝ)
    have hsum : HasDerivAt (fun q : ℝ ↦ -12 * q + 96 * q ^ 3 - 192 * q ^ 5)
        (-12 + (96 : ℝ) * (((3 : ℕ) : ℝ) * p ^ (3 - 1)) -
          (192 : ℝ) * (((5 : ℕ) : ℝ) * p ^ (5 - 1))) p :=
      (h1.add h2).sub h3
    have hd_eq : -12 + (96 : ℝ) * (((3 : ℕ) : ℝ) * p ^ (3 - 1)) -
        (192 : ℝ) * (((5 : ℕ) : ℝ) * p ^ (5 - 1)) =
        -12 * (1 - 4 * p ^ 2) * (1 - 20 * p ^ 2) := by
      push_cast; ring
    rwa [hd_eq] at hsum
  have hF_eq : poschlTeller4Nonlinearity = g ∘ phiAux := rfl
  rw [hF_eq]
  have hcomp := (hg (phiAux (poschlTeller4Kink x))).comp (poschlTeller4Kink x)
    (hasDerivAt_phiAux_at_kink x)
  have hphi : phiAux (poschlTeller4Kink x) = Real.tanh x / 2 := by
    linarith [tanh_eq_two_mul_phiAux_poschlTeller4Kink x]
  have hsq : sech x ^ 2 = 1 - Real.tanh x ^ 2 := by linarith [sech_sq_add_tanh_sq x]
  have hne : 1 - Real.tanh x ^ 2 ≠ 0 := by
    rw [← hsq]
    exact pow_ne_zero 2 (sech_ne_zero x)
  have hd_eq : (-12 * (1 - 4 * phiAux (poschlTeller4Kink x) ^ 2) *
      (1 - 20 * phiAux (poschlTeller4Kink x) ^ 2)) *
      ((1 / 3) * (1 - Real.tanh x ^ 2)⁻¹) = poschlTellerPotential 4 x - (-16) := by
    rw [hphi, poschlTellerPotential_def, hsq]
    have hfac : -12 * (1 - 4 * (Real.tanh x / 2) ^ 2) * (1 - 20 * (Real.tanh x / 2) ^ 2) =
        (-4 * (1 - 5 * Real.tanh x ^ 2) * 3) * (1 - Real.tanh x ^ 2) := by ring
    rw [hfac, mul_assoc, show (1 - Real.tanh x ^ 2) * ((1 / 3 : ℝ) * (1 - Real.tanh x ^ 2)⁻¹) =
      1 / 3 by field_simp [hne]]
    ring
  rwa [hd_eq] at hcomp

/-- Counterexample to Table row 4 column 5 (`(3 / 2)\tanh(x) - (1 / 2)\tanh^2(x)`): at
`x = \mathrm{artanh}(1 / 2)`, this function matches neither the `(A, B) = (3 / 2, -2 / 3)`
integral of `\mathrm{sech}^4` nor its derivative `(3 / 2)\mathrm{sech}^4(x)`. -/
theorem poschlTeller4_table_kink_counterexample :
    let uTable : ℝ → ℝ := fun x ↦ (3 / 2) * Real.tanh x - (1 / 2) * Real.tanh x ^ 2
    let x : ℝ := Real.artanh (1 / 2)
    uTable x ≠ (3 / 2) * (-(2 / 3) + ∫ t in Iic x, sech t ^ 4) ∧
      deriv uTable x ≠ (3 / 2) * sech x ^ 4 := by
  intro uTable x
  have hx_mem : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have htanh : Real.tanh x = 1 / 2 := Real.tanh_artanh hx_mem
  have hsech_sq : sech x ^ 2 = 3 / 4 := by
    have h := sech_sq_add_tanh_sq x
    rw [htanh] at h
    linarith
  have hsech4 : sech x ^ 4 = 9 / 16 := by
    rw [show sech x ^ 4 = (sech x ^ 2) ^ 2 by ring, hsech_sq]
    norm_num
  constructor
  · rw [integral_Iic_sech_four]
    simp only [uTable, htanh]
    norm_num
  · have hcosh : 1 / Real.cosh x ^ 2 = sech x ^ 2 := by rw [sech_def, inv_pow, one_div]
    have ht : HasDerivAt Real.tanh (sech x ^ 2) x := by
      simpa [hcosh] using Real.hasDerivAt_tanh x
    have h1 : HasDerivAt (fun s ↦ (3 / 2 : ℝ) * Real.tanh s) ((3 / 2 : ℝ) * sech x ^ 2) x :=
      ht.const_mul (3 / 2 : ℝ)
    have h2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Real.tanh s ^ 2)
        ((1 / 2 : ℝ) * (((2 : ℕ) : ℝ) * Real.tanh x ^ 1 * sech x ^ 2)) x :=
      (ht.pow 2).const_mul (1 / 2 : ℝ)
    have hd : HasDerivAt uTable
        ((3 / 2 : ℝ) * sech x ^ 2 -
          (1 / 2 : ℝ) * (((2 : ℕ) : ℝ) * Real.tanh x ^ 1 * sech x ^ 2)) x := h1.sub h2
    rw [hd.deriv, hsech_sq, hsech4, htanh]
    norm_num

/-- Counterexample to Table row 4 column 6 (`-12\varphi(u)(1 - 4\varphi^2(u))`, missing the
exponent `2`): at `x = \mathrm{artanh}(1 / 2)`, this function fails both the blank-Gordon ODE
`u''(x) = F(u(x))` and the linearization identity `F'(u(x)) = V_4(x) - (-16)`. -/
theorem poschlTeller4_table_nonlinearity_counterexample :
    let fTable : ℝ → ℝ := fun u ↦ -12 * phiAux u * (1 - 4 * phiAux u ^ 2)
    let x : ℝ := Real.artanh (1 / 2)
    deriv (deriv poschlTeller4Kink) x ≠ fTable (poschlTeller4Kink x) ∧
      deriv fTable (poschlTeller4Kink x) ≠ poschlTellerPotential 4 x - (-16) := by
  intro fTable x
  have hx_mem : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have htanh : Real.tanh x = 1 / 2 := Real.tanh_artanh hx_mem
  have hphi : phiAux (poschlTeller4Kink x) = 1 / 4 := by
    have h := tanh_eq_two_mul_phiAux_poschlTeller4Kink x
    rw [htanh] at h
    linarith
  have hsech_sq : sech x ^ 2 = 3 / 4 := by
    have h := sech_sq_add_tanh_sq x
    rw [htanh] at h
    linarith
  constructor
  · rw [poschlTeller4_blankGordon, poschlTeller4Nonlinearity_def]
    simp only [fTable, hphi]
    norm_num
  · set p0 := phiAux (poschlTeller4Kink x)
    let g : ℝ → ℝ := fun p ↦ -12 * p * (1 - 4 * p ^ 2)
    have hg : HasDerivAt g (-12 + 144 * p0 ^ 2) p0 := by
      have hg_eq : g = fun p ↦ -12 * p + 48 * p ^ 3 := by
        funext p; simp only [g]; ring
      rw [hg_eq]
      have h1 : HasDerivAt (fun p : ℝ ↦ -12 * p) (-12) p0 := by
        simpa using (hasDerivAt_id (𝕜 := ℝ) p0).const_mul (-12 : ℝ)
      have h2 : HasDerivAt (fun p : ℝ ↦ 48 * p ^ 3) (144 * p0 ^ 2) p0 := by
        have hp := (hasDerivAt_pow 3 p0).const_mul (48 : ℝ)
        have hd : (48 : ℝ) * (((3 : ℕ) : ℝ) * p0 ^ (3 - 1)) = 144 * p0 ^ 2 := by
          push_cast; ring
        rwa [hd] at hp
      exact h1.add h2
    have hcomp : HasDerivAt (g ∘ phiAux)
        ((-12 + 144 * p0 ^ 2) * ((1 / 3) * (1 - Real.tanh x ^ 2)⁻¹))
        (poschlTeller4Kink x) :=
      hg.comp (poschlTeller4Kink x) (hasDerivAt_phiAux_at_kink x)
    have hf_eq : fTable = g ∘ phiAux := rfl
    rw [hf_eq, hcomp.deriv, show p0 = 1 / 4 from hphi, htanh, poschlTellerPotential_def, hsech_sq]
    norm_num

/-! ### Section 5 (`n = 1`, `E = 0`): Liouville equation and monotonicity analysis -/

/-- The Liouville stationary solution `\bar{u}(x) = -2\log(\cosh x)`. -/
noncomputable def liouvilleKink (x : ℝ) : ℝ :=
  -2 * Real.log (Real.cosh x)

/-- Definitional unfolding of `liouvilleKink`. -/
theorem liouvilleKink_def (x : ℝ) : liouvilleKink x = -2 * Real.log (Real.cosh x) :=
  rfl

/-- The Liouville nonlinearity `F(u) = -2 e^u`. -/
noncomputable def liouvilleNonlinearity (u : ℝ) : ℝ :=
  -2 * Real.exp u

/-- Definitional unfolding of `liouvilleNonlinearity`. -/
theorem liouvilleNonlinearity_def (u : ℝ) : liouvilleNonlinearity u = -2 * Real.exp u :=
  rfl

/-- The derivative of `liouvilleKink` is `-2\tanh(x)`. -/
theorem hasDerivAt_liouvilleKink (x : ℝ) :
    HasDerivAt liouvilleKink (-2 * Real.tanh x) x :=
  (Real.hasDerivAt_log_cosh x).const_mul (-2)

/-- `\psi(x) = \bar{u}'(x) = -2\tanh(x)` is a strictly decreasing `E = 0` eigenstate of the
`n = 1` Pöschl–Teller potential `V_1(x) = -2\mathrm{sech}^2(x)`. -/
theorem liouville_schrodinger_zero_energy :
    (∀ x, deriv liouvilleKink x = -2 * Real.tanh x) ∧
      StrictAnti (deriv liouvilleKink) ∧
      ∀ x, -deriv (deriv (deriv liouvilleKink)) x +
        poschlTellerPotential 1 x * deriv liouvilleKink x = 0 * deriv liouvilleKink x := by
  have hd : deriv liouvilleKink = fun t ↦ -2 * Real.tanh t :=
    funext fun t ↦ (hasDerivAt_liouvilleKink t).deriv
  have hanti : StrictAnti (deriv liouvilleKink) := by
    rw [hd]
    intro a b hab
    have hlt := Real.tanh_strictMono hab
    linarith
  have hd2 : deriv (deriv liouvilleKink) = fun t ↦ -2 * sech t ^ 2 := by
    funext t
    rw [hd, ((Real.hasDerivAt_tanh t).const_mul (-2)).deriv, sech_def, inv_pow, one_div]
  refine ⟨fun x ↦ by rw [hd], hanti, fun x ↦ ?_⟩
  rw [hd2, ((hasDerivAt_sech_pow 2 x).const_mul (-2)).deriv, hd, poschlTellerPotential_def]
  push_cast
  ring

/-- The Liouville solution solves `u''(x) = -2 e^{u(x)}`. -/
theorem liouville_blankGordon (x : ℝ) :
    deriv (deriv liouvilleKink) x = liouvilleNonlinearity (liouvilleKink x) := by
  have hd : deriv liouvilleKink = fun t ↦ -2 * Real.tanh t :=
    funext fun t ↦ (hasDerivAt_liouvilleKink t).deriv
  rw [hd, ((Real.hasDerivAt_tanh x).const_mul (-2)).deriv, liouvilleNonlinearity_def,
    liouvilleKink_def]
  have hlog : Real.exp (-2 * Real.log (Real.cosh x)) = (Real.cosh x ^ 2)⁻¹ := by
    rw [show -2 * Real.log (Real.cosh x) = -(2 * Real.log (Real.cosh x)) by ring, Real.exp_neg,
      show 2 * Real.log (Real.cosh x) = Real.log (Real.cosh x) + Real.log (Real.cosh x) by ring,
      Real.exp_add, Real.exp_log (Real.cosh_pos x), sq]
  rw [hlog, one_div]

/-- The derivative of `liouvilleNonlinearity` along `liouvilleKink` equals `V_1(x)`. -/
theorem liouville_deriv_nonlinearity (x : ℝ) :
    deriv liouvilleNonlinearity (liouvilleKink x) = poschlTellerPotential 1 x := by
  have hd : HasDerivAt liouvilleNonlinearity (-2 * Real.exp (liouvilleKink x)) (liouvilleKink x) :=
    (Real.hasDerivAt_exp (liouvilleKink x)).const_mul (-2)
  rw [hd.deriv, liouvilleKink_def, poschlTellerPotential_def, sech_def, inv_pow]
  have hlog : Real.exp (-2 * Real.log (Real.cosh x)) = (Real.cosh x ^ 2)⁻¹ := by
    rw [show -2 * Real.log (Real.cosh x) = -(2 * Real.log (Real.cosh x)) by ring, Real.exp_neg,
      show 2 * Real.log (Real.cosh x) = Real.log (Real.cosh x) + Real.log (Real.cosh x) by ring,
      Real.exp_add, Real.exp_log (Real.cosh_pos x), sq]
  rw [hlog]
  ring

/-- `liouvilleKink` is spatially even (`\bar{u}(-x) = \bar{u}(x)`) and grows linearly at `±∞`,
with `\bar{u}(x) + 2|x| → 2\log 2` as `x → +∞` and as `x → -∞`. -/
theorem liouvilleKink_linear_asymptotics :
    (∀ x, liouvilleKink (-x) = liouvilleKink x) ∧
      Tendsto (fun x ↦ liouvilleKink x + 2 * |x|) atTop (𝓝 (2 * Real.log 2)) ∧
      Tendsto (fun x ↦ liouvilleKink x + 2 * |x|) atBot (𝓝 (2 * Real.log 2)) := by
  have heven : ∀ x, liouvilleKink (-x) = liouvilleKink x := fun x ↦ by
    simp only [liouvilleKink_def, Real.cosh_neg]
  have htop : Tendsto (fun x ↦ liouvilleKink x + 2 * |x|) atTop (𝓝 (2 * Real.log 2)) := by
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-2 * x)) atTop (𝓝 0) := by
      have h : (fun x : ℝ ↦ Real.exp (-2 * x)) = fun x ↦ Real.exp (-(2 * x)) := by
        funext x; ring_nf
      rw [h]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
    have harg : Tendsto (fun x : ℝ ↦ (1 + Real.exp (-2 * x)) / 2) atTop (𝓝 (1 / 2)) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hexp).div_const (2 : ℝ)
      have hnum : ((1 : ℝ) + 0) / 2 = 1 / 2 := by norm_num
      rwa [hnum] at h
    have hlog : Tendsto (fun x : ℝ ↦ Real.log ((1 + Real.exp (-2 * x)) / 2))
        atTop (𝓝 (Real.log (1 / 2))) :=
      (Real.continuousAt_log (by norm_num : (1 / 2 : ℝ) ≠ 0)).tendsto.comp harg
    have hlim : Tendsto (fun x : ℝ ↦ -2 * Real.log ((1 + Real.exp (-2 * x)) / 2))
        atTop (𝓝 (2 * Real.log 2)) := by
      have hmul := hlog.const_mul (-2 : ℝ)
      have hnum : (-2 : ℝ) * Real.log (1 / 2) = 2 * Real.log 2 := by
        rw [one_div, Real.log_inv]
        ring
      rwa [hnum] at hmul
    refine hlim.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
    rw [abs_of_nonneg hx, liouvilleKink_def]
    have hcosh : Real.cosh x = Real.exp x * ((1 + Real.exp (-2 * x)) / 2) := by
      rw [Real.cosh_eq]
      have hmul : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by
        rw [← Real.exp_add]; ring_nf
      linarith
    have hpos : 0 < (1 + Real.exp (-2 * x)) / 2 := by positivity
    rw [hcosh, Real.log_mul (Real.exp_pos x).ne' hpos.ne', Real.log_exp]
    ring
  have hbot : Tendsto (fun x ↦ liouvilleKink x + 2 * |x|) atBot (𝓝 (2 * Real.log 2)) := by
    have hcomp := htop.comp tendsto_neg_atBot_atTop
    refine hcomp.congr fun x ↦ ?_
    simp only [Function.comp_apply, heven, abs_neg]
  exact ⟨heven, htop, hbot⟩

private lemma hasDerivAt_x_tanh_sub_one (x : ℝ) :
    HasDerivAt (fun t ↦ t * Real.tanh t - 1) (Real.tanh x + x * sech x ^ 2) x := by
  have hcosh : 1 / Real.cosh x ^ 2 = sech x ^ 2 := by rw [sech_def, inv_pow, one_div]
  have ht : HasDerivAt Real.tanh (sech x ^ 2) x := by
    simpa [hcosh] using Real.hasDerivAt_tanh x
  have hprod : HasDerivAt (fun t ↦ t * Real.tanh t) (1 * Real.tanh x + x * sech x ^ 2) x :=
    (hasDerivAt_id (𝕜 := ℝ) x).mul ht
  have hsub : HasDerivAt (fun t ↦ t * Real.tanh t - 1)
      (1 * Real.tanh x + x * sech x ^ 2 - 0) x :=
    hprod.sub (hasDerivAt_const x (1 : ℝ))
  have hd_eq : 1 * Real.tanh x + x * sech x ^ 2 - 0 = Real.tanh x + x * sech x ^ 2 := by ring
  rwa [hd_eq] at hsub

private lemma hasDerivAt_deriv_x_tanh_sub_one (x : ℝ) :
    HasDerivAt (fun t ↦ Real.tanh t + t * sech t ^ 2)
      (-2 * sech x ^ 2 * (x * Real.tanh x - 1)) x := by
  have hcosh : 1 / Real.cosh x ^ 2 = sech x ^ 2 := by rw [sech_def, inv_pow, one_div]
  have h1 : HasDerivAt Real.tanh (sech x ^ 2) x := by
    simpa [hcosh] using Real.hasDerivAt_tanh x
  have h2 : HasDerivAt (fun t ↦ t * sech t ^ 2)
      (1 * sech x ^ 2 + x * (-(2 : ℕ) * Real.tanh x * sech x ^ 2)) x :=
    (hasDerivAt_id (𝕜 := ℝ) x).mul (hasDerivAt_sech_pow 2 x)
  have hsum : HasDerivAt (fun t ↦ Real.tanh t + t * sech t ^ 2)
      (sech x ^ 2 + (1 * sech x ^ 2 + x * (-(2 : ℕ) * Real.tanh x * sech x ^ 2))) x :=
    h1.add h2
  have hd_eq : sech x ^ 2 + (1 * sech x ^ 2 + x * (-(2 : ℕ) * Real.tanh x * sech x ^ 2)) =
      -2 * sech x ^ 2 * (x * Real.tanh x - 1) := by
    push_cast; ring
  rwa [hd_eq] at hsum

private lemma poschlTeller1_zero_energy_basis {ψ : ℝ → ℝ}
    (hdiff' : Differentiable ℝ ψ) (hdiff'' : Differentiable ℝ (deriv ψ))
    (hschr : ∀ x, -deriv (deriv ψ) x + poschlTellerPotential 1 x * ψ x = 0) :
    ∃ c₁ c₂ : ℝ, ∀ t, ψ t = c₁ * Real.tanh t + c₂ * (t * Real.tanh t - 1) := by
  let ψ₁ : ℝ → ℝ := Real.tanh
  let ψ₁' : ℝ → ℝ := fun t ↦ sech t ^ 2
  let ψ₂ : ℝ → ℝ := fun t ↦ t * Real.tanh t - 1
  let ψ₂' : ℝ → ℝ := fun t ↦ Real.tanh t + t * sech t ^ 2
  have hψ₁ : ∀ t, HasDerivAt ψ₁ (ψ₁' t) t := fun t ↦ by
    have hcosh : 1 / Real.cosh t ^ 2 = ψ₁' t := by
      simp only [ψ₁', sech_def, inv_pow, one_div]
    simpa [ψ₁, hcosh] using Real.hasDerivAt_tanh t
  have hψ₁' : ∀ t, HasDerivAt ψ₁' (-2 * sech t ^ 2 * ψ₁ t) t := fun t ↦ by
    have h := hasDerivAt_sech_pow 2 t
    have hd : -(2 : ℕ) * Real.tanh t * sech t ^ 2 = -2 * sech t ^ 2 * ψ₁ t := by
      simp only [ψ₁]; push_cast; ring
    rwa [hd] at h
  have hψ₂ : ∀ t, HasDerivAt ψ₂ (ψ₂' t) t := hasDerivAt_x_tanh_sub_one
  have hψ₂' : ∀ t, HasDerivAt ψ₂' (-2 * sech t ^ 2 * ψ₂ t) t := hasDerivAt_deriv_x_tanh_sub_one
  have hψ_ode : ∀ t, deriv (deriv ψ) t = -2 * sech t ^ 2 * ψ t := fun t ↦ by
    have h := hschr t
    rw [poschlTellerPotential_def] at h
    linarith
  have hW_id : ∀ t, ψ₁ t * ψ₂' t - ψ₁' t * ψ₂ t = 1 := fun t ↦ by
    simp only [ψ₁, ψ₁', ψ₂, ψ₂']
    have hsq : Real.tanh t ^ 2 + sech t ^ 2 = 1 := by linarith [sech_sq_add_tanh_sq t]
    linear_combination hsq
  let W₁ : ℝ → ℝ := fun t ↦ ψ t * ψ₂' t - deriv ψ t * ψ₂ t
  let W₂ : ℝ → ℝ := fun t ↦ ψ₁ t * deriv ψ t - ψ₁' t * ψ t
  have hW₁_deriv : ∀ t, HasDerivAt W₁ 0 t := fun t ↦ by
    have ha : HasDerivAt (fun s ↦ ψ s * ψ₂' s)
        (deriv ψ t * ψ₂' t + ψ t * (-2 * sech t ^ 2 * ψ₂ t)) t :=
      (hdiff' t).hasDerivAt.mul (hψ₂' t)
    have hb : HasDerivAt (fun s ↦ deriv ψ s * ψ₂ s)
        (deriv (deriv ψ) t * ψ₂ t + deriv ψ t * ψ₂' t) t :=
      (hdiff'' t).hasDerivAt.mul (hψ₂ t)
    have hsub := ha.sub hb
    have hd : (deriv ψ t * ψ₂' t + ψ t * (-2 * sech t ^ 2 * ψ₂ t)) -
        (deriv (deriv ψ) t * ψ₂ t + deriv ψ t * ψ₂' t) = 0 := by
      rw [hψ_ode t]; ring
    rwa [hd] at hsub
  have hW₂_deriv : ∀ t, HasDerivAt W₂ 0 t := fun t ↦ by
    have ha : HasDerivAt (fun s ↦ ψ₁ s * deriv ψ s)
        (ψ₁' t * deriv ψ t + ψ₁ t * deriv (deriv ψ) t) t :=
      (hψ₁ t).mul (hdiff'' t).hasDerivAt
    have hb : HasDerivAt (fun s ↦ ψ₁' s * ψ s)
        ((-2 * sech t ^ 2 * ψ₁ t) * ψ t + ψ₁' t * deriv ψ t) t :=
      (hψ₁' t).mul (hdiff' t).hasDerivAt
    have hsub := ha.sub hb
    have hd : (ψ₁' t * deriv ψ t + ψ₁ t * deriv (deriv ψ) t) -
        ((-2 * sech t ^ 2 * ψ₁ t) * ψ t + ψ₁' t * deriv ψ t) = 0 := by
      rw [hψ_ode t]; ring
    rwa [hd] at hsub
  refine ⟨W₁ 0, W₂ 0, fun t ↦ ?_⟩
  have h1 : ψ t * ψ₂' t - deriv ψ t * ψ₂ t = W₁ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hW₁_deriv s).differentiableAt)
      (fun s ↦ (hW₁_deriv s).deriv) t 0
  have h2 : ψ₁ t * deriv ψ t - ψ₁' t * ψ t = W₂ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hW₂_deriv s).differentiableAt)
      (fun s ↦ (hW₂_deriv s).deriv) t 0
  have hW : ψ₁ t * ψ₂' t - ψ₁' t * ψ₂ t = 1 := hW_id t
  change ψ t = W₁ 0 * ψ₁ t + W₂ 0 * ψ₂ t
  linear_combination -ψ t * hW + ψ₁ t * h1 + ψ₂ t * h2

/-- Counterexample to the claim that the `E = 0` eigenstate of a single-bound-state potential
yields a monotonic `\bar{u}`: for `V_1(x) = -2\mathrm{sech}^2(x)`, any `C²` function `\bar{u}`
whose derivative `\psi = \bar{u}'` solves `-\psi'' + V_1 \psi = 0` and which is monotone or
antitone must be constant. -/
theorem not_monotone_antiderivative_poschlTeller1_zero_energy
    {ubar : ℝ → ℝ} (hdiff : Differentiable ℝ ubar)
    (hdiff' : Differentiable ℝ (deriv ubar))
    (hdiff'' : Differentiable ℝ (deriv (deriv ubar)))
    (hschr : ∀ x, -deriv (deriv (deriv ubar)) x +
      poschlTellerPotential 1 x * deriv ubar x = 0)
    (hmono : Monotone ubar ∨ Antitone ubar) :
    ∀ x, ubar x = ubar 0 := by
  set ψ : ℝ → ℝ := deriv ubar
  obtain ⟨c₁, c₂, hψ_form⟩ := poschlTeller1_zero_energy_basis hdiff' hdiff'' hschr
  have hsign : (∀ t, 0 ≤ ψ t) ∨ (∀ t, ψ t ≤ 0) := by
    rcases hmono with hm | ha
    · exact Or.inl fun t ↦ hm.deriv_nonneg
    · exact Or.inr fun t ↦ by
        have h : 0 ≤ deriv (fun s ↦ -ubar s) t := ha.neg.deriv_nonneg
        have hd_neg : deriv (fun s ↦ -ubar s) t = -ψ t := ((hdiff t).hasDerivAt.neg).deriv
        linarith
  have hc₂_zero : c₂ = 0 := by
    have hψ0 : ψ 0 = -c₂ := by
      rw [hψ_form 0]
      simp
    have hlim : Tendsto (fun t ↦ ψ t / t) atTop (𝓝 c₂) := by
      have hrew : ∀ᶠ t : ℝ in atTop, ψ t / t = c₁ * (Real.tanh t / t) +
          c₂ * (Real.tanh t - t⁻¹) := by
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
        rw [hψ_form t]
        field_simp [ht.ne']
      have h1 : Tendsto (fun t : ℝ ↦ Real.tanh t / t) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using Real.tendsto_tanh_atTop.mul tendsto_inv_atTop_zero
      have h2 : Tendsto (fun t : ℝ ↦ Real.tanh t - t⁻¹) atTop (𝓝 1) := by
        simpa using Real.tendsto_tanh_atTop.sub tendsto_inv_atTop_zero
      have hsum : Tendsto (fun t : ℝ ↦ c₁ * (Real.tanh t / t) +
          c₂ * (Real.tanh t - t⁻¹)) atTop (𝓝 c₂) := by
        simpa using (h1.const_mul c₁).add (h2.const_mul c₂)
      exact hsum.congr' (hrew.mono fun _ h ↦ h.symm)
    rcases hsign with hpos | hneg
    · have hle : c₂ ≤ 0 := by linarith [hpos 0]
      have hge : 0 ≤ c₂ := ge_of_tendsto hlim <| by
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
        exact div_nonneg (hpos t) ht.le
      linarith
    · have hge : 0 ≤ c₂ := by linarith [hneg 0]
      have hle : c₂ ≤ 0 := le_of_tendsto hlim <| by
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
        exact div_nonpos_of_nonpos_of_nonneg (hneg t) ht.le
      linarith
  have hc₁_zero : c₁ = 0 := by
    have h1 : ψ 1 = c₁ * Real.tanh 1 := by
      rw [hψ_form 1, hc₂_zero]; simp
    have hm1 : ψ (-1) = -c₁ * Real.tanh 1 := by
      rw [hψ_form (-1), hc₂_zero]; simp [Real.tanh_neg]
    have ht1 : 0 < Real.tanh 1 := by
      simpa [Real.tanh_zero] using Real.tanh_strictMono (zero_lt_one : (0 : ℝ) < 1)
    rcases hsign with hpos | hneg
    · have ha : 0 ≤ c₁ * Real.tanh 1 := h1 ▸ hpos 1
      have hb : 0 ≤ -c₁ * Real.tanh 1 := hm1 ▸ hpos (-1)
      nlinarith
    · have ha : c₁ * Real.tanh 1 ≤ 0 := h1 ▸ hneg 1
      have hb : -c₁ * Real.tanh 1 ≤ 0 := hm1 ▸ hneg (-1)
      nlinarith
  have hψ_zero : ∀ t, deriv ubar t = 0 := fun t ↦ by
    change ψ t = 0
    rw [hψ_form t, hc₁_zero, hc₂_zero]
    ring
  intro x
  exact is_const_of_deriv_eq_zero hdiff hψ_zero x 0

end Papers.arxiv_2407_05215.InverseLinearization

end
