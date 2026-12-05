module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yamen Hamdouni, "Exact lower bound of the
   uncertainty principle product for the harmonic oscillator with position-momentum coupling",
   arXiv:2402.07842 (v1), https://arxiv.org/abs/2402.07842v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07842.Wavefunctions

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Formalization Notes 4–5: Envelope ODE Factor `2` and Hermite Argument Scaling

This module formalizes compiling counterexamples on canonical carriers (`SchwartzL2`,
$\mathcal{S}(\mathbb{R}, \mathbb{C})$, `Polynomial.physicistsHermite`, and
$\mathbb{C}$/$\mathbb{R}$) together with sharp repaired theorems for Errata 4–5 of
`main.tex` (`arXiv:2402.07842v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Missing factor `2` in the envelope ODEs**: Eqs. (9) & (11) (`main.tex` L60, L68) omit a
   factor of $2$ in $\frac{2m\Omega}{\hbar}$, refuted at $n = 2$ and repaired for all
   $n \in \mathbb{N}$ via `physicistsHermite_scaled_ode`.
2. **Swapped ratio $\sqrt{\hbar/m}$ inside $H_n$**: Eqs. (12)–(13) (`main.tex` L72, L76) invert
   $\sqrt{m/\hbar}$ to $\sqrt{\hbar/m}$, refuted at $(m=4,\omega=2,\mu=1,\hbar=1,n=2)$ where
   $\|\psi^{\mathrm{wrong}}_2\|^2 = \frac{227}{512} \ne 1$ and $\psi^{\mathrm{wrong}}_2$ is not
   an eigenstate of $\hat{H}$, and repaired for all $n \in \mathbb{N}$ by `fockState`.

## Main declarations

- `Papers.arxiv_2402_07842.paperEq9LHS`, `Papers.arxiv_2402_07842.paperEq11LHS`,
  `Papers.arxiv_2402_07842.trueEq9LHS`, `Papers.arxiv_2402_07842.trueEq11LHS`:
  unrepaired and repaired envelope differential operators.
- `Papers.arxiv_2402_07842.erratum4_repair_hermite_ode`,
  `Papers.arxiv_2402_07842.erratum4_counterexample`: sharp repair and counterexample for
  Erratum 4.
- `Papers.arxiv_2402_07842.paperEq13Wavefunction`: unrepaired Schwartz wavefunction with the
  inverted $\sqrt{\hbar/m}$ argument.
- `Papers.arxiv_2402_07842.erratum5_counterexample`,
  `Papers.arxiv_2402_07842.fockState_apply_eq_repaired`,
  `Papers.arxiv_2402_07842.erratum5_repair_eigenstate`: norm/eigenvalue refutation and
  repaired Fock eigenstate verification via `fockState`.

## Source correspondence

- `main.tex` (`arXiv:2402.07842v1`):
  - Eqs. (9) & (11) (`main.tex` L60, L68): `paperEq9LHS`, `paperEq11LHS`, `trueEq9LHS`,
    `trueEq11LHS`, `erratum4_repair_hermite_ode`, `erratum4_counterexample`
  - Eqs. (12)–(13) (`main.tex` L72, L76): `paperEq13Wavefunction`, `erratum5_counterexample`,
    `fockState_apply_eq_repaired`, `erratum5_repair_eigenstate`

## Formalization Notes

- Refutes the omitted factor of $2$ in $\frac{2m\Omega}{\hbar}$ in Eqs. (9) and (11) (`main.tex`
  L60, L68) and the inverted $\sqrt{\hbar/m}$ scale inside $H_n$ in Eqs. (12)–(13) (`main.tex`
  L72, L76), proving the repaired Hermite ODE and orthonormal eigenstate relations via `fockState`.
-/

public section

noncomputable section

open MeasureTheory SchwartzMap ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2402_07842

/-! ### Common Calculus and Parameter Helpers -/

private lemma hasDerivAt_cexp_neg_mul_sq (ρ : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (-ρ * (y : ℂ) ^ 2))
      (-2 * ρ * (x : ℂ) * Complex.exp (-ρ * (x : ℂ) ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun y : ℝ ↦ -ρ * (y : ℂ) ^ 2) (-2 * ρ * (x : ℂ)) x := by
    convert ((h1.pow 2).const_mul (-ρ)) using 1; ring
  convert h2.cexp using 1; ring

private lemma effFreq_rpow_quarter {ω μ : ℝ} (hμ : |μ| < ω) :
    (ω ^ 2 - μ ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt (effFreq ω μ) := by
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  rw [← effFreq_sq hμ, Real.sqrt_eq_rpow, ← Real.rpow_natCast (effFreq ω μ) 2,
    ← Real.rpow_mul hΩ.le]
  norm_num

/-! ### Erratum 4: Missing Factor `2` in the Envelope ODEs -/

/-- Unrepaired energy-dependent envelope ODE operator omitting the factor of `2` in
$\frac{2m\Omega}{\hbar}$. -/
def paperEq9LHS (m ω μ ħ E : ℝ) (ξ : ℝ → ℂ) (x : ℝ) : ℂ :=
  deriv (deriv ξ) x + ((m * effFreq ω μ / ħ : ℝ) : ℂ) *
    (((E / (ħ * effFreq ω μ) - 1 / 2 : ℝ) : ℂ) * ξ x - (x : ℂ) * deriv ξ x)

/-- Definitional expansion of `paperEq9LHS`. -/
lemma paperEq9LHS_def (m ω μ ħ E : ℝ) (ξ : ℝ → ℂ) (x : ℝ) :
    paperEq9LHS m ω μ ħ E ξ x = deriv (deriv ξ) x + ((m * effFreq ω μ / ħ : ℝ) : ℂ) *
      (((E / (ħ * effFreq ω μ) - 1 / 2 : ℝ) : ℂ) * ξ x - (x : ℂ) * deriv ξ x) :=
  paperEq9LHS.eq_1 m ω μ ħ E ξ x

/-- Unrepaired quantized envelope ODE operator omitting the factor of `2` in
$\frac{2m\Omega}{\hbar}$. -/
def paperEq11LHS (m ω μ ħ : ℝ) (n : ℕ) (ξ : ℝ → ℂ) (x : ℝ) : ℂ :=
  deriv (deriv ξ) x +
    ((m * effFreq ω μ / ħ : ℝ) : ℂ) * ((n : ℂ) * ξ x - (x : ℂ) * deriv ξ x)

/-- Definitional expansion of `paperEq11LHS`. -/
lemma paperEq11LHS_def (m ω μ ħ : ℝ) (n : ℕ) (ξ : ℝ → ℂ) (x : ℝ) :
    paperEq11LHS m ω μ ħ n ξ x = deriv (deriv ξ) x +
      ((m * effFreq ω μ / ħ : ℝ) : ℂ) * ((n : ℂ) * ξ x - (x : ℂ) * deriv ξ x) :=
  paperEq11LHS.eq_1 m ω μ ħ n ξ x

/-- Repaired energy-dependent envelope ODE operator with the true factor $\frac{2m\Omega}{\hbar}$.
-/
def trueEq9LHS (m ω μ ħ E : ℝ) (ξ : ℝ → ℂ) (x : ℝ) : ℂ :=
  deriv (deriv ξ) x + ((2 * m * effFreq ω μ / ħ : ℝ) : ℂ) *
    (((E / (ħ * effFreq ω μ) - 1 / 2 : ℝ) : ℂ) * ξ x - (x : ℂ) * deriv ξ x)

/-- Definitional expansion of `trueEq9LHS`. -/
lemma trueEq9LHS_def (m ω μ ħ E : ℝ) (ξ : ℝ → ℂ) (x : ℝ) :
    trueEq9LHS m ω μ ħ E ξ x = deriv (deriv ξ) x + ((2 * m * effFreq ω μ / ħ : ℝ) : ℂ) *
      (((E / (ħ * effFreq ω μ) - 1 / 2 : ℝ) : ℂ) * ξ x - (x : ℂ) * deriv ξ x) :=
  trueEq9LHS.eq_1 m ω μ ħ E ξ x

/-- Repaired quantized envelope ODE operator with the true factor $\frac{2m\Omega}{\hbar}$. -/
def trueEq11LHS (m ω μ ħ : ℝ) (n : ℕ) (ξ : ℝ → ℂ) (x : ℝ) : ℂ :=
  deriv (deriv ξ) x +
    ((2 * m * effFreq ω μ / ħ : ℝ) : ℂ) * ((n : ℂ) * ξ x - (x : ℂ) * deriv ξ x)

/-- Definitional expansion of `trueEq11LHS`. -/
lemma trueEq11LHS_def (m ω μ ħ : ℝ) (n : ℕ) (ξ : ℝ → ℂ) (x : ℝ) :
    trueEq11LHS m ω μ ħ n ξ x = deriv (deriv ξ) x +
      ((2 * m * effFreq ω μ / ħ : ℝ) : ℂ) * ((n : ℂ) * ξ x - (x : ℂ) * deriv ξ x) :=
  trueEq11LHS.eq_1 m ω μ ħ n ξ x

/-- **Erratum 4 sharp repair**: for all $m, \hbar > 0$, $|\mu| < \omega$, $n \in \mathbb{N}$,
$\xi_n(x) = H_n(\sqrt{m\Omega/\hbar}\,x)$ solves both repaired envelope ODEs everywhere. -/
theorem erratum4_repair_hermite_ode {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) (x : ℝ) :
    let a : ℝ := Real.sqrt (m * effFreq ω μ / ħ)
    let ξ : ℝ → ℂ := fun y : ℝ ↦
      (Polynomial.aeval (a * y) (Polynomial.physicistsHermite n) : ℂ)
    let E : ℝ := ħ * effFreq ω μ * ((n : ℝ) + 1 / 2)
    trueEq11LHS m ω μ ħ n ξ x = 0 ∧ trueEq9LHS m ω μ ħ E ξ x = 0 := by
  intro a ξ E
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  have h11 : trueEq11LHS m ω μ ħ n ξ x = 0 := by
    rw [trueEq11LHS_def]
    dsimp only [ξ, a]
    simp_rw [← scaleFactor_def m ω μ ħ]
    rw [show ((2 * m * effFreq ω μ / ħ : ℝ) : ℂ) =
        2 * (m : ℂ) * (effFreq ω μ : ℂ) / (ħ : ℂ) by push_cast; ring]
    exact physicistsHermite_scaled_ode hm hħ n x
  have h9 : trueEq9LHS m ω μ ħ E ξ x = 0 := by
    rw [← h11, trueEq9LHS_def, trueEq11LHS_def]
    have hE : E / (ħ * effFreq ω μ) - 1 / 2 = (n : ℝ) := by
      dsimp only [E]; field_simp [hħ.ne', hΩ.ne']; ring
    rw [hE]; push_cast; rfl
  exact ⟨h11, h9⟩

/-- **Erratum 4 counterexample**: at $(m=1,\omega=2,\mu=1,\hbar=1,n=2)$,
$\xi_2(x) = 4\Omega x^2 - 2$ solves the repaired envelope ODEs everywhere, whereas the unrepaired
envelope operators evaluate to $4\Omega \ne 0$ at $x = 0$. -/
theorem erratum4_counterexample :
    let a : ℝ := Real.sqrt (1 * effFreq 2 1 / 1)
    let ξ : ℝ → ℂ := fun y : ℝ ↦
      (Polynomial.aeval (a * y) (Polynomial.physicistsHermite 2) : ℂ)
    let E : ℝ := (5 / 2 : ℝ) * effFreq 2 1
    (∀ x : ℝ, ξ x = ((4 * effFreq 2 1 * x ^ 2 - 2 : ℝ) : ℂ) ∧
        trueEq11LHS 1 2 1 1 2 ξ x = 0 ∧ trueEq9LHS 1 2 1 1 E ξ x = 0) ∧
      paperEq11LHS 1 2 1 1 2 ξ 0 = ((4 * effFreq 2 1 : ℝ) : ℂ) ∧
      paperEq11LHS 1 2 1 1 2 ξ 0 ≠ 0 ∧
      paperEq9LHS 1 2 1 1 E ξ 0 ≠ 0 := by
  intro a ξ E
  have hΩ : 0 < effFreq 2 1 := effFreq_pos (by norm_num)
  have ha2 : a ^ 2 = effFreq 2 1 := by
    simpa [a] using Real.sq_sqrt (by positivity : 0 ≤ 1 * effFreq 2 1 / 1)
  have hξ_eq : ∀ x : ℝ, ξ x = ((4 * effFreq 2 1 * x ^ 2 - 2 : ℝ) : ℂ) := fun x ↦ by
    dsimp only [ξ]; rw [Polynomial.aeval_physicistsHermite_two, mul_pow, ha2]; push_cast; ring
  have hall : ∀ x : ℝ, ξ x = ((4 * effFreq 2 1 * x ^ 2 - 2 : ℝ) : ℂ) ∧
      trueEq11LHS 1 2 1 1 2 ξ x = 0 ∧ trueEq9LHS 1 2 1 1 E ξ x = 0 := fun x ↦ by
    have hr := erratum4_repair_hermite_ode (m := 1) (ω := 2) (μ := 1) (ħ := 1)
      one_pos one_pos (by norm_num) 2 x
    exact ⟨hξ_eq x, hr.1, by convert hr.2 using 2; simp [E]; ring⟩
  have h11_zero : paperEq11LHS 1 2 1 1 2 ξ 0 = ((4 * effFreq 2 1 : ℝ) : ℂ) := by
    rw [paperEq11LHS_def]
    have hξ0 : ξ 0 = -2 := by rw [hξ_eq 0]; norm_num
    have hfn : ξ = fun z : ℝ ↦ 4 * (effFreq 2 1 : ℂ) * (z : ℂ) ^ 2 - 2 := by
      ext z; rw [hξ_eq z]; push_cast; ring
    have hd1 : deriv ξ = fun y : ℝ ↦ (8 * (effFreq 2 1 : ℂ)) * (y : ℂ) := by
      ext y; rw [hfn]
      have h0 : HasDerivAt (fun z : ℝ ↦ (z : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
      have hd := (((h0.pow 2).const_mul (4 * (effFreq 2 1 : ℂ))).sub_const (2 : ℂ)).deriv
      exact hd.trans (by simp; ring)
    have hd2 : deriv (deriv ξ) 0 = 8 * (effFreq 2 1 : ℂ) := by
      rw [hd1]
      simpa using (Complex.ofRealCLM.hasDerivAt.const_mul (8 * (effFreq 2 1 : ℂ))).deriv
    rw [hd2, hξ0]; push_cast; ring
  have hne : ((4 * effFreq 2 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h9_zero : paperEq9LHS 1 2 1 1 E ξ 0 = paperEq11LHS 1 2 1 1 2 ξ 0 := by
    rw [paperEq9LHS_def, paperEq11LHS_def]
    have hE : E / (1 * effFreq 2 1) - 1 / 2 = 2 := by
      dsimp only [E]; field_simp [hΩ.ne']; ring
    rw [hE]; push_cast; rfl
  exact ⟨hall, h11_zero, by rw [h11_zero]; exact hne, by rw [h9_zero, h11_zero]; exact hne⟩

/-! ### Erratum 5: Swapped Ratio $\sqrt{\hbar/m}$ Inside $H_n$ -/

private lemma hasTemperateGrowth_aeval_scale (s : ℝ) (p : Polynomial ℤ) :
    Function.HasTemperateGrowth (fun x : ℝ ↦ (Polynomial.aeval (s * x) p : ℂ)) := by
  have hpoly : ∀ q : Polynomial ℝ,
      Function.HasTemperateGrowth (fun x : ℝ ↦ ((q.eval x : ℝ) : ℂ)) := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => convert hp.add hq using 1; ext x; simp
    | monomial k c =>
      convert (Function.HasTemperateGrowth.const (c : ℂ)).mul
        ((Complex.hasTemperateGrowth_ofReal.comp Function.HasTemperateGrowth.id').pow k) using 1
      ext x; simp
  have hcomp := (hpoly (p.map (Int.castRingHom ℝ))).comp
    ((Function.HasTemperateGrowth.const s).mul Function.HasTemperateGrowth.id')
  convert hcomp using 1; ext x; simp [Polynomial.aeval_def, Polynomial.eval_map]

/-- Unrepaired wavefunction with the erroneous $\sqrt{\hbar/m}$ scale inside $H_n$. -/
def paperEq13Wavefunction (m ω μ ħ : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    𝓢(ℝ, ℂ) :=
  (((Real.sqrt (2 ^ n * (n.factorial : ℝ)))⁻¹ *
      (m * effFreq ω μ / (Real.pi * ħ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) •
    SchwartzMap.smulLeftCLM ℂ
      (fun x : ℝ ↦ (Polynomial.aeval
        (Real.sqrt (ħ / m) * (ω ^ 2 - μ ^ 2) ^ (1 / 4 : ℝ) * x)
        (Polynomial.physicistsHermite n) : ℂ))
      (SchwartzMap.gaussian (V := ℝ) (charParam_re_pos hm hħ hμ))

/-- Definitional expansion of `paperEq13Wavefunction`. -/
lemma paperEq13Wavefunction_def (m ω μ ħ : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω)
    (n : ℕ) :
    paperEq13Wavefunction m ω μ ħ hm hħ hμ n =
      (((Real.sqrt (2 ^ n * (n.factorial : ℝ)))⁻¹ *
          (m * effFreq ω μ / (Real.pi * ħ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) •
        SchwartzMap.smulLeftCLM ℂ
          (fun x : ℝ ↦ (Polynomial.aeval
            (Real.sqrt (ħ / m) * (ω ^ 2 - μ ^ 2) ^ (1 / 4 : ℝ) * x)
            (Polynomial.physicistsHermite n) : ℂ))
          (SchwartzMap.gaussian (V := ℝ) (charParam_re_pos hm hħ hμ)) :=
  paperEq13Wavefunction.eq_1 m ω μ ħ hm hħ hμ n

/-- Pointwise evaluation of `paperEq13Wavefunction`. -/
@[simp]
lemma paperEq13Wavefunction_apply (m ω μ ħ : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω)
    (n : ℕ) (x : ℝ) :
    paperEq13Wavefunction m ω μ ħ hm hħ hμ n x =
      (((Real.sqrt (2 ^ n * (n.factorial : ℝ)))⁻¹ *
          (m * effFreq ω μ / (Real.pi * ħ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        (Polynomial.aeval (Real.sqrt (ħ / m) * (ω ^ 2 - μ ^ 2) ^ (1 / 4 : ℝ) * x)
          (Polynomial.physicistsHermite n) : ℂ) *
        Complex.exp (-charParam m ω μ ħ * (x : ℂ) ^ 2) := by
  rw [paperEq13Wavefunction_def, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_aeval_scale _ _),
    SchwartzMap.gaussian_apply, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs,
    ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  ring

private lemma integral_sq_and_pow4_exp {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) =
        (1 / (2 * b)) * Real.sqrt (Real.pi / b) ∧
      ∫ x : ℝ, x ^ 4 * Real.exp (-b * x ^ 2) =
        (3 / (4 * b ^ 2)) * Real.sqrt (Real.pi / b) := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := ((b / 2 : ℝ) : ℂ))
    (by simpa using half_pos hb)
  have hg_real : ∀ x : ℝ, g x = ((Real.exp (-(b / 2) * x ^ 2) : ℝ) : ℂ) := fun x ↦ by
    dsimp only [g]
    rw [SchwartzMap.gaussian_apply, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs,
      Complex.ofReal_exp]
    congr 1; push_cast; ring
  have hg_sq : ∀ x : ℝ, g x * g x = ((Real.exp (-b * x ^ 2) : ℝ) : ℂ) := fun x ↦ by
    rw [hg_real, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have hg_nsq : ∀ x : ℝ, ‖g x‖ ^ 2 = Real.exp (-b * x ^ 2) := fun x ↦ by
    rw [hg_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      sq (Real.exp _), ← Real.exp_add]; congr 1; ring
  have hg_deriv : ∀ x : ℝ, deriv g x = ((-b * x : ℝ) : ℂ) * g x := fun x ↦ by
    have hfn : ⇑g = fun y : ℝ ↦ Complex.exp (-((b / 2 : ℝ) : ℂ) * (y : ℂ) ^ 2) := by
      ext y; rw [hg_real y, Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hfn, (hasDerivAt_cexp_neg_mul_sq ((b / 2 : ℝ) : ℂ) x).deriv]
    dsimp only; push_cast; ring
  have hint0 : Integrable (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) := integrable_exp_neg_mul_sq hb
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2)) := by
    simpa [Real.norm_eq_abs, sq_abs, hg_nsq] using
      SchwartzMap.integrable_norm_pow_mul_norm_sq (μ := (volume : Measure ℝ)) g 2
  have hint4 : Integrable (fun x : ℝ ↦ x ^ 4 * Real.exp (-b * x ^ 2)) := by
    have h4 : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x ↦ by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    simpa [h4, hg_nsq] using
      SchwartzMap.integrable_norm_pow_mul_norm_sq (μ := (volume : Measure ℝ)) g 4
  have hibp1 := SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul g (xOp g)
  have h1l : (fun x : ℝ ↦ g x * deriv (xOp g) x) =
      fun x : ℝ ↦ ((Real.exp (-b * x ^ 2) - b * (x ^ 2 * Real.exp (-b * x ^ 2)) : ℝ) : ℂ) := by
    ext x
    have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hmul : ⇑(xOp g) = (fun y : ℝ ↦ (y : ℂ)) * ⇑g := funext (xOp_apply_apply g)
    rw [hmul, (h1.mul (g.hasDerivAt x)).deriv, hg_deriv x]
    have hsq := hg_sq x
    push_cast at hsq ⊢
    linear_combination (1 - (b : ℂ) * (x : ℂ) ^ 2) * hsq
  have h1r : (fun x : ℝ ↦ deriv g x * xOp g x) =
      fun x : ℝ ↦ ((-b * (x ^ 2 * Real.exp (-b * x ^ 2)) : ℝ) : ℂ) := by
    ext x; rw [hg_deriv x, xOp_apply_apply]
    have hsq := hg_sq x
    push_cast at hsq ⊢
    linear_combination -((b : ℂ) * (x : ℂ) ^ 2) * hsq
  rw [h1l, h1r, integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_neg,
    Complex.ofReal_inj, integral_sub hint0 (hint2.const_mul b), integral_const_mul,
    integral_const_mul, integral_gaussian] at hibp1
  have hI2 : ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) =
      (1 / (2 * b)) * Real.sqrt (Real.pi / b) := by
    have hbne : b ≠ 0 := hb.ne'
    have h2 : 2 * b * ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) := by
      linarith
    rw [← h2, ← mul_assoc, one_div_mul_cancel (mul_ne_zero two_ne_zero hbne), one_mul]
  let x3g : 𝓢(ℝ, ℂ) := xSqOp (xOp g)
  have hibp2 := SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul g x3g
  have h2l : (fun x : ℝ ↦ g x * deriv x3g x) = fun x : ℝ ↦
      ((3 * (x ^ 2 * Real.exp (-b * x ^ 2)) - b * (x ^ 4 * Real.exp (-b * x ^ 2)) : ℝ) : ℂ) := by
    ext x
    have hfn : ⇑x3g = (fun y : ℝ ↦ (y : ℂ) ^ 3) * ⇑g := by
      ext y; simp [x3g, xSqOp_apply_apply, xOp_apply_apply]; ring
    have h0 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hp3 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ 3) (3 * (x : ℂ) ^ 2) x := by
      convert (h0.pow 3) using 1; simp
    rw [hfn, (hp3.mul (g.hasDerivAt x)).deriv, hg_deriv x]
    have hsq := hg_sq x
    push_cast at hsq ⊢
    linear_combination (3 * (x : ℂ) ^ 2 - (b : ℂ) * (x : ℂ) ^ 4) * hsq
  have h2r : (fun x : ℝ ↦ deriv g x * x3g x) = fun x : ℝ ↦
      ((-b * (x ^ 4 * Real.exp (-b * x ^ 2)) : ℝ) : ℂ) := by
    ext x; simp only [x3g, xSqOp_apply_apply, xOp_apply_apply, hg_deriv x]
    have hsq := hg_sq x
    push_cast at hsq ⊢
    linear_combination -((b : ℂ) * (x : ℂ) ^ 4) * hsq
  rw [h2l, h2r, integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_neg,
    Complex.ofReal_inj, integral_sub (hint2.const_mul 3) (hint4.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul, hI2] at hibp2
  have hI4 : ∫ x : ℝ, x ^ 4 * Real.exp (-b * x ^ 2) =
      (3 / (4 * b ^ 2)) * Real.sqrt (Real.pi / b) := by
    have hbne : b ≠ 0 := hb.ne'
    have h4 : 2 * b * ∫ x : ℝ, x ^ 4 * Real.exp (-b * x ^ 2) =
        3 * ((1 / (2 * b)) * Real.sqrt (Real.pi / b)) := by linarith
    have hrhs : (3 / (4 * b ^ 2)) * Real.sqrt (Real.pi / b) =
        (1 / (2 * b)) * (3 * ((1 / (2 * b)) * Real.sqrt (Real.pi / b))) := by
      field_simp [hbne]; ring
    rw [hrhs, ← h4, ← mul_assoc, one_div_mul_cancel (mul_ne_zero two_ne_zero hbne), one_mul]
  exact ⟨hI2, hI4⟩

/-- **Erratum 5 counterexample**: at $(m=4,\omega=2,\mu=1,\hbar=1,n=2)$,
`ψWrong := paperEq13Wavefunction 4 2 1 1 ... 2` has $\|\psi^{\mathrm{wrong}}_2\|^2 =
\frac{227}{512} \ne 1$ and fails $\hat{H}\psi^{\mathrm{wrong}}_2 = E\psi^{\mathrm{wrong}}_2$ for
every $E \in \mathbb{C}$. -/
theorem erratum5_counterexample :
    let ψWrong : 𝓢(ℝ, ℂ) :=
      paperEq13Wavefunction 4 2 1 1 (by norm_num) (by norm_num) (by norm_num) 2
    ‖toSchwartzL2 ψWrong‖ ^ 2 = 227 / 512 ∧ ‖toSchwartzL2 ψWrong‖ ^ 2 ≠ 1 ∧
      ¬ QuantumInformation.IsNormalizedState (toSchwartzL2 ψWrong) ∧
      (∀ E : ℂ, hamiltonianOp 4 2 1 1 ψWrong ≠ E • ψWrong) ∧
      hamiltonianOp 4 2 1 1 ψWrong ≠ ((5 / 2 * effFreq 2 1 : ℝ) : ℂ) • ψWrong := by
  intro ψWrong
  have hΩ : 0 < effFreq 2 1 := effFreq_pos (by norm_num)
  have hscale_sq : (Real.sqrt (1 / 4) * (2 ^ 2 - 1 ^ 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
      effFreq 2 1 / 4 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), effFreq_rpow_quarter (by norm_num),
      Real.sq_sqrt hΩ.le]; ring
  let pref : ℝ := (Real.sqrt (2 ^ 2 * ((2 : ℕ).factorial : ℝ)))⁻¹ *
    (4 * effFreq 2 1 / (Real.pi * 1)) ^ (1 / 4 : ℝ)
  let ρ : ℂ := charParam 4 2 1 1
  have hpref_sq : pref ^ 2 = (1 / 8 : ℝ) * Real.sqrt (4 * effFreq 2 1 / Real.pi) := by
    have hp1 : (Real.sqrt (2 ^ 2 * ((2 : ℕ).factorial : ℝ)))⁻¹ ^ 2 = 1 / 8 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num [Nat.factorial]
    have hp2 : ((4 * effFreq 2 1 / (Real.pi * 1)) ^ (1 / 4 : ℝ)) ^ 2 =
        Real.sqrt (4 * effFreq 2 1 / Real.pi) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]; norm_num
    dsimp only [pref]; rw [mul_pow, hp1, hp2]
  have hψ_pt : ∀ x : ℝ, ψWrong x =
      ((pref * (effFreq 2 1 * x ^ 2 - 2) : ℝ) : ℂ) * Complex.exp (-ρ * (x : ℂ) ^ 2) :=
    fun x ↦ by
      simp only [ψWrong, paperEq13Wavefunction_apply, Polynomial.aeval_physicistsHermite_two,
        pref, ρ]
      have hpoly : 4 * (Real.sqrt (1 / 4) * (2 ^ 2 - 1 ^ 2 : ℝ) ^ (1 / 4 : ℝ) * x) ^ 2 - 2 =
          effFreq 2 1 * x ^ 2 - 2 := by
        rw [mul_pow, hscale_sq]; ring
      rw [hpoly, ← Complex.ofReal_mul]
  have hnorm_pt : ∀ x : ℝ, ‖ψWrong x‖ ^ 2 =
      pref ^ 2 * (effFreq 2 1 ^ 2 * x ^ 4 - 4 * effFreq 2 1 * x ^ 2 + 4) *
        Real.exp (-(4 * effFreq 2 1) * x ^ 2) := fun x ↦ by
    rw [hψ_pt, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_cexp_neg_mul_sq, sq (Real.exp _), ← Real.exp_add]
    have hre : ρ.re = 2 * effFreq 2 1 := by simp only [ρ, charParam_re]; ring
    rw [hre]; congr 1
    · ring
    · congr 1; ring
  have hmoms := integral_sq_and_pow4_exp (b := 4 * effFreq 2 1) (by positivity)
  have hint0 : Integrable (fun x : ℝ ↦ Real.exp (-(4 * effFreq 2 1) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-(4 * effFreq 2 1) * x ^ 2)) := by
    by_contra h; rw [integral_undef h] at hmoms
    have hp : 0 < 1 / (2 * (4 * effFreq 2 1)) * Real.sqrt (Real.pi / (4 * effFreq 2 1)) := by
      positivity
    linarith [hmoms.1]
  have hint4 : Integrable (fun x : ℝ ↦ x ^ 4 * Real.exp (-(4 * effFreq 2 1) * x ^ 2)) := by
    by_contra h; rw [integral_undef h] at hmoms
    have hp : 0 <
        3 / (4 * (4 * effFreq 2 1) ^ 2) * Real.sqrt (Real.pi / (4 * effFreq 2 1)) := by
      positivity
    linarith [hmoms.2]
  have hnorm_sq : ‖toSchwartzL2 ψWrong‖ ^ 2 = 227 / 512 := by
    rw [norm_sq_toSchwartzL2]
    have hsplit : ∀ x : ℝ, ‖ψWrong x‖ ^ 2 =
        (pref ^ 2 * effFreq 2 1 ^ 2) * (x ^ 4 * Real.exp (-(4 * effFreq 2 1) * x ^ 2)) +
        ((-(pref ^ 2 * 4 * effFreq 2 1)) * (x ^ 2 * Real.exp (-(4 * effFreq 2 1) * x ^ 2)) +
          (pref ^ 2 * 4) * Real.exp (-(4 * effFreq 2 1) * x ^ 2)) := fun x ↦ by
      rw [hnorm_pt]; ring
    simp_rw [hsplit]
    have h20 : Integrable (fun x : ℝ ↦
        (-(pref ^ 2 * 4 * effFreq 2 1)) * (x ^ 2 * Real.exp (-(4 * effFreq 2 1) * x ^ 2)) +
          (pref ^ 2 * 4) * Real.exp (-(4 * effFreq 2 1) * x ^ 2)) :=
      (hint2.const_mul _).add (hint0.const_mul _)
    rw [integral_add (hint4.const_mul _) h20,
      integral_add (hint2.const_mul _) (hint0.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hmoms.1, hmoms.2, integral_gaussian, hpref_sq]
    have hsqrt_prod : Real.sqrt (4 * effFreq 2 1 / Real.pi) *
        Real.sqrt (Real.pi / (4 * effFreq 2 1)) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have h1 : (4 * effFreq 2 1 / Real.pi) * (Real.pi / (4 * effFreq 2 1)) = 1 := by
        field_simp [hΩ.ne', Real.pi_ne_zero]
      rw [h1, Real.sqrt_one]
    calc
      _ = (1 / 8 * effFreq 2 1 ^ 2 * (3 / (4 * (4 * effFreq 2 1) ^ 2)) -
            1 / 8 * 4 * effFreq 2 1 * (1 / (2 * (4 * effFreq 2 1))) + 1 / 8 * 4) *
            (Real.sqrt (4 * effFreq 2 1 / Real.pi) * Real.sqrt (Real.pi / (4 * effFreq 2 1))) := by
          ring
      _ = (227 / 512 : ℝ) * 1 := by rw [hsqrt_prod]; field_simp [hΩ.ne']; ring
      _ = 227 / 512 := mul_one _
  have hnot_norm : ¬ QuantumInformation.IsNormalizedState (toSchwartzL2 ψWrong) := fun h ↦ by
    linarith [h.norm_sq_eq_one]
  have heig : ∀ E : ℂ, hamiltonianOp 4 2 1 1 ψWrong ≠ E • ψWrong := by
    intro E heq
    let x₀ : ℝ := Real.sqrt (2 / effFreq 2 1)
    have hx₀_sq : x₀ ^ 2 = 2 / effFreq 2 1 := Real.sq_sqrt (by positivity)
    have hψ_x₀ : ψWrong x₀ = 0 := by
      rw [hψ_pt, hx₀_sq]
      rw [show effFreq 2 1 * (2 / effFreq 2 1) - 2 = 0 by field_simp [hΩ.ne']; ring,
        mul_zero, Complex.ofReal_zero, zero_mul]
    let ξ : ℝ → ℂ := fun y : ℝ ↦ (pref : ℂ) * ((effFreq 2 1 : ℂ) * (y : ℂ) ^ 2 - 2)
    have hξ_diff : Differentiable ℝ ξ := (differentiable_const _).mul
      (((differentiable_const _).mul (Complex.ofRealCLM.differentiable.pow 2)).sub
        (differentiable_const _))
    have hd_ξ : deriv ξ = fun y : ℝ ↦ (2 * (pref : ℂ) * (effFreq 2 1 : ℂ)) * (y : ℂ) := by
      ext y
      have h0 : HasDerivAt (fun z : ℝ ↦ (z : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
      have h2 :=
        (((h0.pow 2).const_mul (effFreq 2 1 : ℂ)).sub_const (2 : ℂ)).const_mul (pref : ℂ)
      exact h2.deriv.trans (by simp; ring)
    have hξ'_diff : DifferentiableAt ℝ (deriv ξ) x₀ := by
      rw [hd_ξ]; exact (differentiable_const _).mul Complex.ofRealCLM.differentiable x₀
    have hid := repairedEnvelopeODE_general 4 2 1 1 ρ hξ_diff hξ'_diff
    have hψ_fn : ⇑ψWrong = fun y : ℝ ↦ Complex.exp (-ρ * (y : ℂ) ^ 2) * ξ y := by
      ext y; rw [hψ_pt]; dsimp only [ξ]; push_cast; ring
    have hham_x₀ : 2 * (4 : ℂ) * hamiltonianOp 4 2 1 1 ψWrong x₀ =
        Complex.exp (-ρ * (x₀ : ℂ) ^ 2) *
          (-(1 : ℂ) ^ 2 * deriv (deriv ξ) x₀ +
            2 * (2 * (1 : ℂ) ^ 2 * ρ - Complex.I * 1 * 4 * 1) * (x₀ : ℂ) * deriv ξ x₀ +
            (2 * (1 : ℂ) ^ 2 * ρ * (1 - 2 * ρ * (x₀ : ℂ) ^ 2) +
              Complex.I * 1 * 4 * 1 * (4 * ρ * (x₀ : ℂ) ^ 2 - 1) +
              (4 : ℂ) ^ 2 * (2 : ℂ) ^ 2 * (x₀ : ℂ) ^ 2) * ξ x₀) := by
      rw [hamiltonianOp_apply_apply]
      calc
        2 * (4 : ℂ) * (-((1 : ℂ) ^ 2 / (2 * (4 : ℂ))) * deriv (deriv ψWrong) x₀ +
            ((1 / 2 : ℂ) * (4 : ℂ) * (2 : ℂ) ^ 2) * (x₀ : ℂ) ^ 2 * ψWrong x₀ -
            (Complex.I * (1 : ℂ) * (1 : ℂ) / 2) *
              (2 * (x₀ : ℂ) * deriv ψWrong x₀ + ψWrong x₀))
          = -(1 : ℂ) ^ 2 * deriv (deriv ψWrong) x₀ +
              (4 : ℂ) ^ 2 * (2 : ℂ) ^ 2 * (x₀ : ℂ) ^ 2 * ψWrong x₀ -
              Complex.I * (1 : ℂ) * (4 : ℂ) * (1 : ℂ) *
                (2 * (x₀ : ℂ) * deriv ψWrong x₀ + ψWrong x₀) := by ring
        _ = _ := by
          convert hid using 2 <;> simp [hψ_fn]
    have hpt := congrArg (fun f : 𝓢(ℝ, ℂ) ↦ 2 * (4 : ℂ) * f x₀) heq
    rw [smul_apply, smul_eq_mul, hψ_x₀, mul_zero, mul_zero, hham_x₀] at hpt
    have hLHS0 := (mul_eq_zero.mp hpt).resolve_left (Complex.exp_ne_zero _)
    have hd2_ξ : deriv (deriv ξ) x₀ = 2 * (pref : ℂ) * (effFreq 2 1 : ℂ) := by
      rw [hd_ξ]
      simpa using
        (Complex.ofRealCLM.hasDerivAt.const_mul (2 * (pref : ℂ) * (effFreq 2 1 : ℂ))).deriv
    have hξx₀ : ξ x₀ = 0 := by
      dsimp only [ξ]
      rw [show (x₀ : ℂ) ^ 2 = (2 / (effFreq 2 1 : ℂ)) from by exact_mod_cast hx₀_sq]
      field_simp [Complex.ofReal_ne_zero.mpr hΩ.ne']; ring
    have hρ_def : ρ = 2 * (Complex.I + (effFreq 2 1 : ℂ)) := by
      simp only [ρ, charParam_def]; norm_num
    rw [hd2_ξ, hd_ξ, hξx₀, hρ_def, mul_zero, add_zero] at hLHS0
    have hsimpl : -((1 : ℂ) ^ 2) * (2 * (pref : ℂ) * (effFreq 2 1 : ℂ)) +
        2 * (2 * (1 : ℂ) ^ 2 * (2 * (Complex.I + (effFreq 2 1 : ℂ))) -
          Complex.I * 1 * 4 * 1) * (x₀ : ℂ) *
          (2 * (pref : ℂ) * (effFreq 2 1 : ℂ) * (x₀ : ℂ)) =
        30 * (pref : ℂ) * (effFreq 2 1 : ℂ) := by
      have hx₀c : (x₀ : ℂ) ^ 2 = 2 / (effFreq 2 1 : ℂ) := by exact_mod_cast hx₀_sq
      calc
        _ = -2 * (pref : ℂ) * (effFreq 2 1 : ℂ) +
            16 * (pref : ℂ) * (effFreq 2 1 : ℂ) ^ 2 * (x₀ : ℂ) ^ 2 := by ring
        _ = 30 * (pref : ℂ) * (effFreq 2 1 : ℂ) := by
          rw [hx₀c]; field_simp [Complex.ofReal_ne_zero.mpr hΩ.ne']; ring
    rw [hsimpl] at hLHS0
    have hpref_pos : 0 < pref := by dsimp only [pref]; positivity
    exact absurd hLHS0 (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr hpref_pos.ne')) (Complex.ofReal_ne_zero.mpr hΩ.ne'))
  exact ⟨hnorm_sq, by rw [hnorm_sq]; norm_num, hnot_norm, heig, heig _⟩

/-- Explicit pointwise formula for `fockState` showing the repaired $\sqrt{m/\hbar}$ argument
inside $H_n$. -/
theorem fockState_apply_eq_repaired {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) (x : ℝ) :
    fockState m ω μ ħ hm hħ hμ n x =
      (Real.sqrt ((2 : ℝ) ^ n * (n.factorial : ℝ)) : ℂ)⁻¹ *
        (((m * effFreq ω μ / (Real.pi * ħ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-charParam m ω μ ħ * (x : ℂ) ^ 2) *
        (Polynomial.aeval (Real.sqrt (m / ħ) * (ω ^ 2 - μ ^ 2) ^ (1 / 4 : ℝ) * x)
          (Polynomial.physicistsHermite n) : ℂ) := by
  rw [fockState_apply hm hħ hμ n x, scaleFactor_eq hm.le hħ.le hμ.le]

/-- **Erratum 5 sharp repair**: for all $m, \hbar > 0$, $|\mu| < \omega$, and $n \in \mathbb{N}$,
`fockState` is an $L^2$-normalized eigenstate of `hamiltonianOp m ω μ ħ` with eigenvalue
$E_n = \hbar\Omega(n + \frac{1}{2})$. -/
theorem erratum5_repair_eigenstate {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    let ψ := fockState m ω μ ħ hm hħ hμ n
    QuantumInformation.IsNormalizedState (toSchwartzL2 ψ) ∧
      hamiltonianOp m ω μ ħ ψ = ((ħ * effFreq ω μ * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) • ψ := by
  refine ⟨isNormalizedState_fockState hm hħ hμ n, ?_⟩
  simpa only [energyLevel_def] using hamiltonianOp_fockState hm hħ hμ n

end Papers.arxiv_2402_07842
