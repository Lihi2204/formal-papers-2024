module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Darlla, Ö. Yeşiltaş, J. Furtado,
   "Massless fermions in black string spacetime", arXiv:2403.17604 (v1),
   https://arxiv.org/abs/2403.17604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17604.Defs
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.RadialODE
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.RCLike.Sqrt

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Asymptotic (`r → ∞`) Radial Solutions in Lemos Black String Spacetime

Formalizes Section 3.2 (`arXiv:2403.17604v1`, `main.tex`,
lines 268–307) for massless Weyl fermions in the exterior region of the Lemos black string:

* **Asymptotic radial transform `ρ(r)` (`main.tex:272–281`)**: `asympRho`, `asympVeffExact`,
  `asympVeffPrinted`, exact ODE equivalence under `ψ₁(r) = exp(Φ(r)) Y₁(r)` (`Φ' = ρ`), and
  exact discrepancies in `main.tex:280–281`.
* **Large-`r` expansion `V_∞(r)` (`main.tex:285`)**: `asympVInfExact`, `asympVInfPrinted`, explicit
  remainder bound for `4 |μ| / (α³ r³) ≤ 1/2`, `O(r⁻³)` Big-O at `Filter.atTop`, and `√α` vs `α`.
* **Small-`α` substitution `Y₁(r) = r y(r)` (`main.tex:289–293`)**: first-derivative
  cancellation and
  `V_∞(r)` substitution.
* **Laguerre eigenfunctions and energies (`main.tex:297, 301, 305`)**: `asympLaguerreSol`,
  `asympLaguerreSolNeg`, `asympEnergyPos`, `asympEnergyNeg`, threshold `9 k α > 4 (5 + 4 n)²`,
  ODE verification via `Polynomial.radialLaguerrePolyEigenfun_ode`, and `main.tex:293`
  discrepancies.
-/

public section

namespace Papers.arxiv_2403_17604

open Complex Filter
open scoped Topology

noncomputable section

/-! ### Section 1: Asymptotic Radial Transform `ρ(r)` and Exact Effective Potential -/

/-- Asymptotic logarithmic radial weight `ρ(r)` transforming `ψ₁` into `Y₁`. -/
def asympRho (α μ : ℝ) (A A' : ℝ → ℝ) (r : ℝ) : ℝ :=
  (r ^ 3 * α ^ 3 + 2 * μ + 2 * r * α * A r + 2 * r ^ 2 * α * A' r) /
    (4 * α * r ^ 2 * A r)

/-- Definitional expansion of `asympRho`. -/
theorem asympRho_def (α μ : ℝ) (A A' : ℝ → ℝ) (r : ℝ) :
    asympRho α μ A A' r =
      (r ^ 3 * α ^ 3 + 2 * μ + 2 * r * α * A r + 2 * r ^ 2 * α * A' r) /
        (4 * α * r ^ 2 * A r) := by rfl

/-- Exact algebraic relation `ρ(r) = (S(r) + 2 A'(r)) / (4 A(r))`. -/
theorem asympRho_eq_blackStringS (α μ : ℝ) (A A' : ℝ → ℝ) {r : ℝ}
    (hα : α ≠ 0) (hr : r ≠ 0) :
    asympRho α μ A A' r = (blackStringS α μ A r + 2 * A' r) / (4 * A r) := by
  rw [asympRho_def, blackStringS_def]
  by_cases hA : A r = 0
  · simp [hA]
  · field_simp [hα, hr, hA]

/-- Simplified formula for `asympRho` evaluated on `blackStringLapse` and its derivative. -/
theorem asympRho_on_lapse (α μ : ℝ) {r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0) :
    asympRho α μ (blackStringLapse α μ) (blackStringLapseDeriv α μ) r =
      (7 * r ^ 3 * α ^ 3 + 2 * μ) / (4 * α * r ^ 2 * blackStringLapse α μ r) := by
  rw [asympRho_def, blackStringLapse_def, blackStringLapseDeriv_def]
  have hnum : r ^ 3 * α ^ 3 + 2 * μ + 2 * r * α * (α ^ 2 * r ^ 2 - 4 * μ / (α * r)) +
      2 * r ^ 2 * α * (2 * α ^ 2 * r + 4 * μ / (α * r ^ 2)) = 7 * r ^ 3 * α ^ 3 + 2 * μ := by
    field_simp [hα, hr]; ring
  rw [hnum]

/-- Exact cancellation `-2 A² ρ + (1/2 A S - A A') = -2 A A'`. -/
theorem asympRho_first_deriv_coeff (α μ : ℝ) (A A' : ℝ → ℝ) {r : ℝ}
    (hα : α ≠ 0) (hr : r ≠ 0) (hA : A r ≠ 0) :
    -2 * A r ^ 2 * asympRho α μ A A' r + (1 / 2 * A r * blackStringS α μ A r - A r * A' r) =
      -2 * A r * A' r := by
  rw [asympRho_eq_blackStringS α μ A A' hα hr]; field_simp [hA]; ring

/-- Exact effective potential `V_eff(r)` in the transformed radial ODE for `Y₁`. -/
def asympVeffExact (α m k : ℝ) (A A' A'' : ℝ → ℝ) (r : ℝ) : ℂ :=
  -((A' r : ℂ) ^ 2 / 4) -
    ((k - m * α : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (α : ℂ) ^ 2)) * (A r : ℂ) +
    I * ((k - m * α : ℂ) / ((r : ℂ) ^ 2 * (α : ℂ))) * (A r : ℂ) ^ (3 / 2 : ℂ) +
    I * ((-k + m * α : ℂ) / (2 * (r : ℂ) * (α : ℂ))) * (A r : ℂ) ^ (1 / 2 : ℂ) *
      (A' r : ℂ) -
    (1 / 2 : ℂ) * (A r : ℂ) * (A'' r : ℂ)

/-- Definitional expansion of `asympVeffExact`. -/
theorem asympVeffExact_def (α m k : ℝ) (A A' A'' : ℝ → ℝ) (r : ℝ) :
    asympVeffExact α m k A A' A'' r =
      -((A' r : ℂ) ^ 2 / 4) -
        ((k - m * α : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (α : ℂ) ^ 2)) * (A r : ℂ) +
        I * ((k - m * α : ℂ) / ((r : ℂ) ^ 2 * (α : ℂ))) * (A r : ℂ) ^ (3 / 2 : ℂ) +
        I * ((-k + m * α : ℂ) / (2 * (r : ℂ) * (α : ℂ))) * (A r : ℂ) ^ (1 / 2 : ℂ) *
          (A' r : ℂ) -
        (1 / 2 : ℂ) * (A r : ℂ) * (A'' r : ℂ) := by rfl

/-- Printed effective potential `V_eff(r)` as printed in the source paper. -/
def asympVeffPrinted (α m k : ℝ) (A A' A'' : ℝ → ℝ) (r : ℝ) : ℂ :=
  -(1 / 4 : ℂ) * (A' r : ℂ) - ((-k + m * α : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (α : ℂ) ^ 2)) +
    I * ((k - m * α : ℂ) / ((r : ℂ) ^ 2 * (α : ℂ))) * (A r : ℂ) ^ (3 / 2 : ℂ) +
    I * ((-k + m * α : ℂ) / (2 * (r : ℂ) * (α : ℂ))) *
      ((A r * A' r : ℝ) : ℂ) ^ (1 / 2 : ℂ) -
    (1 / 2 : ℂ) * (A r : ℂ) * (A'' r : ℂ)

/-- Definitional expansion of `asympVeffPrinted`. -/
theorem asympVeffPrinted_def (α m k : ℝ) (A A' A'' : ℝ → ℝ) (r : ℝ) :
    asympVeffPrinted α m k A A' A'' r =
      -(1 / 4 : ℂ) * (A' r : ℂ) - ((-k + m * α : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (α : ℂ) ^ 2)) +
        I * ((k - m * α : ℂ) / ((r : ℂ) ^ 2 * (α : ℂ))) * (A r : ℂ) ^ (3 / 2 : ℂ) +
        I * ((-k + m * α : ℂ) / (2 * (r : ℂ) * (α : ℂ))) *
          ((A r * A' r : ℝ) : ℂ) ^ (1 / 2 : ℂ) -
        (1 / 2 : ℂ) * (A r : ℂ) * (A'' r : ℂ) := by rfl

private lemma hasDerivAt_asympRho_on_lapse {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0)
    (hA : blackStringLapse α μ r ≠ 0) :
    HasDerivAt (asympRho α μ (blackStringLapse α μ) (blackStringLapseDeriv α μ))
      (((deriv (blackStringS α μ (blackStringLapse α μ)) r +
          2 * blackStringLapseDeriv2 α μ r) * (4 * blackStringLapse α μ r) -
        (blackStringS α μ (blackStringLapse α μ) r + 2 * blackStringLapseDeriv α μ r) *
          (4 * blackStringLapseDeriv α μ r)) / (4 * blackStringLapse α μ r) ^ 2) r := by
  let A := blackStringLapse α μ; let A' := blackStringLapseDeriv α μ
  let S := blackStringS α μ A
  have hEq : asympRho α μ A A' =ᶠ[𝓝 r] fun t ↦ (S t + 2 * A' t) / (4 * A t) := by
    filter_upwards [eventually_ne_nhds hr] with t ht
    exact asympRho_eq_blackStringS α μ A A' hα ht
  have hS : HasDerivAt S (deriv S r) r := by
    rw [deriv_blackStringS_on_lapse hα hr]; exact hasDerivAt_blackStringS_on_lapse hα hr
  exact ((hS.add ((hasDerivAt_blackStringLapseDeriv hα hr).const_mul 2)).div
    ((hasDerivAt_blackStringLapse hα hr).const_mul 4)
    (mul_ne_zero (by norm_num) hA)).congr_of_eventuallyEq hEq

/-- Exact operator identity under `ψ₁(r) = exp(Φ(r)) Y₁(r)` with `Φ' = asympRho`. -/
theorem asympRho_transform_expr {α μ m k E r : ℝ} {Φ : ℝ → ℝ} {Y₁ ψ₁ : ℝ → ℂ}
    (hα : α ≠ 0) (hr : 0 < r) (hA : 0 < blackStringLapse α μ r)
    (hψ₁ : ∀ᶠ t in 𝓝 r, ψ₁ t = Complex.exp (Φ t : ℂ) * Y₁ t)
    (hΦ : ∀ᶠ t in 𝓝 r,
      HasDerivAt Φ (asympRho α μ (blackStringLapse α μ) (blackStringLapseDeriv α μ) t) t)
    (hY₁ : ∀ᶠ t in 𝓝 r, DifferentiableAt ℝ Y₁ t)
    (hY₁' : DifferentiableAt ℝ (deriv Y₁) r) :
    -(blackStringLapse α μ r : ℂ) ^ 2 * deriv (deriv ψ₁) r +
        ((1 / 2 : ℂ) * (blackStringLapse α μ r : ℂ) *
            (blackStringS α μ (blackStringLapse α μ) r : ℂ) -
          (blackStringLapse α μ r : ℂ) * (blackStringLapseDeriv α μ r : ℂ)) *
          deriv ψ₁ r +
        blackStringV1 m k α (blackStringLapse α μ) (blackStringLapseDeriv α μ)
          (blackStringS α μ (blackStringLapse α μ)) r * ψ₁ r -
        (E : ℂ) ^ 2 * ψ₁ r =
      Complex.exp (Φ r : ℂ) *
        (-(blackStringLapse α μ r : ℂ) ^ 2 * deriv (deriv Y₁) r -
          2 * (blackStringLapse α μ r : ℂ) * (blackStringLapseDeriv α μ r : ℂ) *
            deriv Y₁ r +
          asympVeffExact α m k (blackStringLapse α μ) (blackStringLapseDeriv α μ)
            (blackStringLapseDeriv2 α μ) r * Y₁ r -
          (E : ℂ) ^ 2 * Y₁ r) := by
  let A := blackStringLapse α μ; let A' := blackStringLapseDeriv α μ
  let A'' := blackStringLapseDeriv2 α μ; let S := blackStringS α μ A
  let ρ := asympRho α μ A A'
  let ρ' : ℝ :=
    ((deriv S r + 2 * A'' r) * (4 * A r) - (S r + 2 * A' r) * (4 * A' r)) / (4 * A r) ^ 2
  have hEexp : ∀ᶠ t in 𝓝 r, HasDerivAt (fun s ↦ Complex.exp (Φ s : ℂ))
      ((ρ t : ℂ) * Complex.exp (Φ t : ℂ)) t := by
    filter_upwards [hΦ] with t ht; simpa [mul_comm] using (ht.ofReal_comp).cexp
  have hψDeriv_nhds : ∀ᶠ t in 𝓝 r,
      HasDerivAt ψ₁ (((ρ t : ℂ) * Y₁ t + deriv Y₁ t) * Complex.exp (Φ t : ℂ)) t := by
    filter_upwards [eventually_eventually_nhds.mpr hψ₁, hEexp, hY₁] with t hpt het hyt
    exact ((het.mul hyt.hasDerivAt).congr_of_eventuallyEq hpt).congr_deriv (by ring)
  have hψ1_r : deriv ψ₁ r = ((ρ r : ℂ) * Y₁ r + deriv Y₁ r) * Complex.exp (Φ r : ℂ) :=
    hψDeriv_nhds.self_of_nhds.deriv
  have hψDeriv_eq :
      deriv ψ₁ =ᶠ[𝓝 r] fun t ↦ ((ρ t : ℂ) * Y₁ t + deriv Y₁ t) * Complex.exp (Φ t : ℂ) := by
    filter_upwards [hψDeriv_nhds] with t ht; exact ht.deriv
  have hψ2_deriv : HasDerivAt (deriv ψ₁)
      (Complex.exp (Φ r : ℂ) * (deriv (deriv Y₁) r + 2 * (ρ r : ℂ) * deriv Y₁ r +
        ((ρ' : ℂ) + (ρ r : ℂ) ^ 2) * Y₁ r)) r := by
    have hraw := ((((hasDerivAt_asympRho_on_lapse hα hr.ne' hA.ne').ofReal_comp.mul
      hY₁.self_of_nhds.hasDerivAt).add hY₁'.hasDerivAt).mul
      hEexp.self_of_nhds).congr_of_eventuallyEq hψDeriv_eq
    refine hraw.congr_deriv ?_; simp only [Pi.add_apply, Pi.mul_apply]; ring
  have hρ_r : (ρ r : ℂ) = ((S r : ℂ) + 2 * (A' r : ℂ)) / (4 * (A r : ℂ)) := by
    dsimp only [ρ]; rw [asympRho_eq_blackStringS α μ A A' hα hr.ne']; push_cast; rfl
  rw [hψ₁.self_of_nhds, hψ1_r, hψ2_deriv.deriv, hρ_r, blackStringV1_def, asympVeffExact_def]
  dsimp only [ρ', A, A', A'', S] at hA ⊢; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hα, Complex.ofReal_ne_zero.mpr hr.ne',
    Complex.ofReal_ne_zero.mpr hA.ne']
  ring

/-- Exact ODE equivalence under `ψ₁(r) = exp(Φ(r)) Y₁(r)` with `Φ' = asympRho`. -/
theorem asympRho_transform_iff {α μ m k E r : ℝ} {Φ : ℝ → ℝ} {Y₁ ψ₁ : ℝ → ℂ}
    (hα : α ≠ 0) (hr : 0 < r) (hA : 0 < blackStringLapse α μ r)
    (hψ₁ : ∀ᶠ t in 𝓝 r, ψ₁ t = Complex.exp (Φ t : ℂ) * Y₁ t)
    (hΦ : ∀ᶠ t in 𝓝 r,
      HasDerivAt Φ (asympRho α μ (blackStringLapse α μ) (blackStringLapseDeriv α μ) t) t)
    (hY₁ : ∀ᶠ t in 𝓝 r, DifferentiableAt ℝ Y₁ t)
    (hY₁' : DifferentiableAt ℝ (deriv Y₁) r) :
    (-(blackStringLapse α μ r : ℂ) ^ 2 * deriv (deriv ψ₁) r +
        ((1 / 2 : ℂ) * (blackStringLapse α μ r : ℂ) *
            (blackStringS α μ (blackStringLapse α μ) r : ℂ) -
          (blackStringLapse α μ r : ℂ) * (blackStringLapseDeriv α μ r : ℂ)) *
          deriv ψ₁ r +
        blackStringV1 m k α (blackStringLapse α μ) (blackStringLapseDeriv α μ)
          (blackStringS α μ (blackStringLapse α μ)) r * ψ₁ r =
      (E : ℂ) ^ 2 * ψ₁ r) ↔
      (-(blackStringLapse α μ r : ℂ) ^ 2 * deriv (deriv Y₁) r -
        2 * (blackStringLapse α μ r : ℂ) * (blackStringLapseDeriv α μ r : ℂ) *
          deriv Y₁ r +
        asympVeffExact α m k (blackStringLapse α μ) (blackStringLapseDeriv α μ)
          (blackStringLapseDeriv2 α μ) r * Y₁ r =
        (E : ℂ) ^ 2 * Y₁ r) := by
  have hexpr := asympRho_transform_expr (E := E) (m := m) (k := k) hα hr hA hψ₁ hΦ hY₁ hY₁'
  rw [← sub_eq_zero, hexpr, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _), sub_eq_zero]

/-- Exact discrepancy formula between printed and exact effective potentials `V_eff`. -/
theorem asympVeffPrinted_sub_asympVeffExact (α m k : ℝ) (A A' A'' : ℝ → ℝ) {r : ℝ}
    (hα : α ≠ 0) (hr : r ≠ 0) :
    asympVeffPrinted α m k A A' A'' r - asympVeffExact α m k A A' A'' r =
      (A' r : ℂ) * ((A' r : ℂ) - 1) / 4 +
        ((k - m * α : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (α : ℂ) ^ 2)) * ((A r : ℂ) - 1) +
        I * ((-k + m * α : ℂ) / (2 * (r : ℂ) * (α : ℂ))) *
          (((A r * A' r : ℝ) : ℂ) ^ (1 / 2 : ℂ) - (A r : ℂ) ^ (1 / 2 : ℂ) * (A' r : ℂ)) := by
  rw [asympVeffPrinted_def, asympVeffExact_def]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hα, Complex.ofReal_ne_zero.mpr hr]; ring

/-- Concrete witness that `asympVeffPrinted ≠ asympVeffExact` on exterior parameters. -/
theorem asympVeffPrinted_ne_asympVeffExact_witness :
    asympVeffPrinted 1 0 1 (blackStringLapse 1 1) (blackStringLapseDeriv 1 1)
        (blackStringLapseDeriv2 1 1) 2 ≠
      asympVeffExact 1 0 1 (blackStringLapse 1 1) (blackStringLapseDeriv 1 1)
        (blackStringLapseDeriv2 1 1) 2 := by
  have hA2 : blackStringLapse 1 1 2 = 2 := by rw [blackStringLapse_def]; norm_num
  have hA'2 : blackStringLapseDeriv 1 1 2 = 5 := by rw [blackStringLapseDeriv_def]; norm_num
  have hdiff := asympVeffPrinted_sub_asympVeffExact 1 0 1 (blackStringLapse 1 1)
    (blackStringLapseDeriv 1 1) (blackStringLapseDeriv2 1 1) (r := 2) one_ne_zero (by norm_num)
  have hsq : ∀ {x : ℝ}, 0 ≤ x → (x : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) := fun {x} hx ↦ by
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hx]
  intro heq
  rw [hA2, hA'2, sub_eq_zero.mpr heq, hsq (by norm_num), hsq (by norm_num)] at hdiff
  have hre := congrArg Complex.re hdiff
  simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.div_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat] at hre
  norm_num at hre

/-- Non-vacuity witness instantiating `asympRho_transform_iff` with an explicit antiderivative
`Φ(t) = -(1/8) log t + (5/8) log(t³ - 4)` and `Y₁(t) = 1` at `α = 1, μ = 1, r = 2`. -/
theorem asympRho_transform_witness :
    let A := blackStringLapse 1 1; let A' := blackStringLapseDeriv 1 1
    let A'' := blackStringLapseDeriv2 1 1; let S := blackStringS 1 1 A
    let Φ : ℝ → ℝ := fun t ↦ -(1 / 8) * Real.log t + (5 / 8) * Real.log (t ^ 3 - 4)
    let ψ₁ : ℝ → ℂ := fun t ↦ Complex.exp (Φ t : ℂ)
    (-(A 2 : ℂ) ^ 2 * deriv (deriv ψ₁) 2 +
        ((1 / 2 : ℂ) * (A 2 : ℂ) * (S 2 : ℂ) - (A 2 : ℂ) * (A' 2 : ℂ)) * deriv ψ₁ 2 +
        blackStringV1 0 1 1 A A' S 2 * ψ₁ 2 = 0) ↔
      (asympVeffExact 1 0 1 A A' A'' 2 = 0) := by
  intro A A' A'' S Φ ψ₁
  have hA2 : 0 < blackStringLapse 1 1 2 := by rw [blackStringLapse_def]; norm_num
  have hpos_ev : ∀ᶠ t in 𝓝 (2 : ℝ), 0 < t ∧ 0 < t ^ 3 - 4 := Filter.inter_mem
    (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2))
    ((by fun_prop : ContinuousAt (fun t : ℝ ↦ t ^ 3 - 4) 2).eventually
      (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2 ^ 3 - 4)))
  have hΦ : ∀ᶠ t in 𝓝 (2 : ℝ),
      HasDerivAt Φ (asympRho 1 1 (blackStringLapse 1 1) (blackStringLapseDeriv 1 1) t) t := by
    filter_upwards [hpos_ev] with t ⟨ht0, ht3⟩
    have hlog1 := (Real.hasDerivAt_log ht0.ne').const_mul (-(1 / 8 : ℝ))
    have hlog2 := (((hasDerivAt_pow 3 t).sub_const 4).log ht3.ne').const_mul (5 / 8 : ℝ)
    refine (hlog1.add hlog2).congr_deriv ?_
    rw [asympRho_on_lapse 1 1 one_ne_zero ht0.ne', blackStringLapse_def]
    field_simp [ht0.ne', ht3.ne']; ring
  let Y₁ : ℝ → ℂ := fun _ ↦ 1
  have hdz : deriv Y₁ = fun _ ↦ 0 := by ext t; exact deriv_const t (1 : ℂ)
  have heq := asympRho_transform_iff (E := 0) (m := 0) (k := 1) one_ne_zero
    (by norm_num : (0 : ℝ) < 2) hA2 (Filter.Eventually.of_forall fun _ ↦ (mul_one _).symm) hΦ
    (Filter.Eventually.of_forall fun _ ↦ differentiableAt_const 1)
    (by rw [hdz]; exact differentiableAt_const 0)
  rw [show deriv Y₁ 2 = 0 from deriv_const 2 (1 : ℂ),
    show deriv (deriv Y₁) 2 = 0 by rw [hdz]; exact deriv_const 2 (0 : ℂ)] at heq
  dsimp only [A, A', A'', S, ψ₁] at heq ⊢
  simpa only [Y₁, Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul,
    sub_zero, add_zero, zero_add, neg_zero, mul_one] using heq

/-! ### Section 2: Large-`r` Asymptotic Expansion `V_∞(r)` -/

/-- Exact large-`r` leading asymptotic potential `V_∞(r)`. -/
def asympVInfExact (α m k μ : ℝ) (r : ℝ) : ℂ :=
  -2 * (α : ℂ) ^ 4 * (r : ℂ) ^ 2 - (k - m * α : ℂ) ^ 2 +
    4 * (α : ℂ) * (μ : ℂ) / (r : ℂ) +
    6 * I * (-(k : ℂ) + (m : ℂ) * (α : ℂ)) * (μ : ℂ) / ((α : ℂ) * (r : ℂ) ^ 2)

/-- Definitional expansion of `asympVInfExact`. -/
theorem asympVInfExact_def (α m k μ : ℝ) (r : ℝ) :
    asympVInfExact α m k μ r =
      -2 * (α : ℂ) ^ 4 * (r : ℂ) ^ 2 - (k - m * α : ℂ) ^ 2 +
        4 * (α : ℂ) * (μ : ℂ) / (r : ℂ) +
        6 * I * (-(k : ℂ) + (m : ℂ) * (α : ℂ)) * (μ : ℂ) / ((α : ℂ) * (r : ℂ) ^ 2) := by rfl

/-- Printed large-`r` potential `V_∞(r)` containing `√α` in place of `α` in the `r⁻²` term. -/
def asympVInfPrinted (α m k μ : ℝ) (r : ℝ) : ℂ :=
  -2 * (α : ℂ) ^ 4 * (r : ℂ) ^ 2 - (k - m * α : ℂ) ^ 2 +
    4 * (α : ℂ) * (μ : ℂ) / (r : ℂ) +
    6 * I * (-(k : ℂ) + (m : ℂ) * (α : ℂ)) * (μ : ℂ) /
      ((α : ℂ) ^ (1 / 2 : ℂ) * (r : ℂ) ^ 2)

/-- Definitional expansion of `asympVInfPrinted`. -/
theorem asympVInfPrinted_def (α m k μ : ℝ) (r : ℝ) :
    asympVInfPrinted α m k μ r =
      -2 * (α : ℂ) ^ 4 * (r : ℂ) ^ 2 - (k - m * α : ℂ) ^ 2 +
        4 * (α : ℂ) * (μ : ℂ) / (r : ℂ) +
        6 * I * (-(k : ℂ) + (m : ℂ) * (α : ℂ)) * (μ : ℂ) /
          ((α : ℂ) ^ (1 / 2 : ℂ) * (r : ℂ) ^ 2) := by rfl

/-- Exact remainder `V_eff(r) - V_∞(r)` for `α > 0`, `r > 0`, `4 |μ| / (α³ r³) ≤ 1/2`. -/
theorem asympVeffExact_sub_asympVInfExact_eq {α m k μ r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hu : 4 * |μ| / (α ^ 3 * r ^ 3) ≤ 1 / 2) :
    asympVeffExact α m k (blackStringLapse α μ) (blackStringLapseDeriv α μ)
        (blackStringLapseDeriv2 α μ) r - asympVInfExact α m k μ r =
      ((4 * μ * (k - m * α) ^ 2 / (α ^ 3 * r ^ 3) - 20 * μ ^ 2 / (α ^ 2 * r ^ 4) : ℝ) : ℂ) +
        I * ((6 * (-k + m * α) * μ / (α * r ^ 2) *
          (Real.sqrt (1 - 4 * μ / (α ^ 3 * r ^ 3)) - 1) : ℝ) : ℂ) := by
  let u : ℝ := 4 * μ / (α ^ 3 * r ^ 3)
  have hu_abs : |u| ≤ 1 / 2 := by
    simpa [u, abs_div, abs_mul, abs_of_pos (mul_pos (pow_pos hα 3) (pow_pos hr 3))] using hu
  have hA_fac : blackStringLapse α μ r = (α * r) ^ 2 * (1 - u) := by
    rw [blackStringLapse_def]; dsimp only [u]; field_simp [hα.ne', hr.ne']
  have hA_pos : 0 < blackStringLapse α μ r := by
    rw [hA_fac]; exact mul_pos (sq_pos_of_pos (mul_pos hα hr)) (by linarith [(abs_le.mp hu_abs).2])
  set s : ℝ := Real.sqrt (1 - 4 * μ / (α ^ 3 * r ^ 3))
  have hA_sqrt : Real.sqrt (blackStringLapse α μ r) = α * r * s := by
    rw [hA_fac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hα hr).le]
  have hA_half : (blackStringLapse α μ r : ℂ) ^ (1 / 2 : ℂ) = ((α * r * s : ℝ) : ℂ) := by
    rw [← hA_sqrt, Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hA_pos.le]
  have hAC : (blackStringLapse α μ r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
  have hA_three_halves : (blackStringLapse α μ r : ℂ) ^ (3 / 2 : ℂ) =
      (blackStringLapse α μ r : ℂ) * (blackStringLapse α μ r : ℂ) ^ (1 / 2 : ℂ) := by
    rw [show (3 / 2 : ℂ) = 1 + 1 / 2 by norm_num, Complex.cpow_add _ _ hAC, Complex.cpow_one]
  rw [asympVeffExact_def, asympVInfExact_def, hA_three_halves, hA_half,
    blackStringLapse_def, blackStringLapseDeriv_def, blackStringLapseDeriv2_def]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hα.ne', Complex.ofReal_ne_zero.mpr hr.ne']; ring

/-- Explicit remainder norm bound for `V_eff(r) - V_∞(r)` when `α > 0`, `r > 0`, and
`4 |μ| / (α³ r³) ≤ 1/2`. -/
theorem norm_asympVeffExact_sub_asympVInfExact_le {α m k μ r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hu : 4 * |μ| / (α ^ 3 * r ^ 3) ≤ 1 / 2) :
    ‖asympVeffExact α m k (blackStringLapse α μ) (blackStringLapseDeriv α μ)
        (blackStringLapseDeriv2 α μ) r - asympVInfExact α m k μ r‖ ≤
      4 * |μ| * (k - m * α) ^ 2 / (α ^ 3 * r ^ 3) + 20 * μ ^ 2 / (α ^ 2 * r ^ 4) +
        24 * |k - m * α| * μ ^ 2 / (α ^ 4 * r ^ 5) := by
  let u : ℝ := 4 * μ / (α ^ 3 * r ^ 3)
  have hden3 : 0 < α ^ 3 * r ^ 3 := mul_pos (pow_pos hα 3) (pow_pos hr 3)
  have hu_abs : |u| ≤ 1 / 2 := by simpa [u, abs_div, abs_mul, abs_of_pos hden3] using hu
  have hsqrt_err : |Real.sqrt (1 - u) - 1| ≤ |u| := by
    have hsum_pos : 0 < Real.sqrt (1 - u) + 1 := by linarith [Real.sqrt_nonneg (1 - u)]
    have hsq : (Real.sqrt (1 - u) - 1) * (Real.sqrt (1 - u) + 1) = -u := by
      nlinarith [Real.mul_self_sqrt (by linarith [(abs_le.mp hu_abs).2] : 0 ≤ 1 - u)]
    have hdiv : Real.sqrt (1 - u) - 1 = -u / (Real.sqrt (1 - u) + 1) := by
      field_simp [hsum_pos.ne']; linarith
    rw [hdiv, abs_div, abs_neg, abs_of_pos hsum_pos]
    exact div_le_self (abs_nonneg u) (by linarith [Real.sqrt_nonneg (1 - u)])
  rw [asympVeffExact_sub_asympVInfExact_eq hα hr hu]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hreal : |4 * μ * (k - m * α) ^ 2 / (α ^ 3 * r ^ 3) - 20 * μ ^ 2 / (α ^ 2 * r ^ 4)| ≤
      4 * |μ| * (k - m * α) ^ 2 / (α ^ 3 * r ^ 3) + 20 * μ ^ 2 / (α ^ 2 * r ^ 4) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_of_pos hden3, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_of_nonneg (sq_nonneg (k - m * α)),
      abs_of_nonneg (by positivity : 0 ≤ 20 * μ ^ 2 / (α ^ 2 * r ^ 4))]
  have himag : |6 * (-k + m * α) * μ / (α * r ^ 2) * (Real.sqrt (1 - u) - 1)| ≤
      24 * |k - m * α| * μ ^ 2 / (α ^ 4 * r ^ 5) := by
    rw [abs_mul]
    have hcoef : |6 * (-k + m * α) * μ / (α * r ^ 2)| = 6 * |k - m * α| * |μ| / (α * r ^ 2) := by
      rw [abs_div, abs_of_pos (mul_pos hα (sq_pos_of_pos hr)), abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), show -k + m * α = -(k - m * α) by ring, abs_neg]
    have hprod : 6 * |k - m * α| * |μ| / (α * r ^ 2) * |u| =
        24 * |k - m * α| * μ ^ 2 / (α ^ 4 * r ^ 5) := by
      rw [show |u| = 4 * |μ| / (α ^ 3 * r ^ 3) by
        rw [abs_div, abs_of_pos hden3, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]]
      field_simp [hα.ne', hr.ne']; rw [sq_abs]; ring
    exact (mul_le_mul_of_nonneg_left hsqrt_err (abs_nonneg _)).trans_eq (by rw [hcoef, hprod])
  linarith [hreal, himag]

/-- Rigorous `O(r⁻³)` asymptotic approximation of `asympVeffExact` by `asympVInfExact` as
`r → ∞` for any `α > 0`. -/
theorem asympVeffExact_sub_asympVInfExact_isBigO {α m k μ : ℝ} (hα : 0 < α) :
    (fun r ↦ asympVeffExact α m k (blackStringLapse α μ) (blackStringLapseDeriv α μ)
        (blackStringLapseDeriv2 α μ) r - asympVInfExact α m k μ r) =O[atTop]
      (fun r ↦ r ^ (-3 : ℝ)) := by
  let C : ℝ := 4 * |μ| * (k - m * α) ^ 2 / α ^ 3 + 20 * μ ^ 2 / α ^ 2 +
    24 * |k - m * α| * μ ^ 2 / α ^ 4
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max 1 (8 * |μ| / α ^ 3 + 1))] with r hrR
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hrR
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hu : 4 * |μ| / (α ^ 3 * r ^ 3) ≤ 1 / 2 := by
    have hα3 : 0 < α ^ 3 := pow_pos hα 3
    have h8r : 8 * |μ| < α ^ 3 * r := ((div_lt_iff₀ hα3).mp
      (lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hrR))).trans_eq (mul_comm _ _)
    have h8 : 8 * |μ| ≤ α ^ 3 * r ^ 3 :=
      h8r.le.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hr1 (by norm_num : 3 ≠ 0)) hα3.le)
    rw [div_le_div_iff₀ (mul_pos hα3 (pow_pos hr0 3)) (by norm_num : (0 : ℝ) < 2)]; linarith
  have hbd := norm_asympVeffExact_sub_asympVInfExact_le (m := m) (k := k) hα hr0 hu
  have hinv (n : ℕ) (hn : 3 ≤ n) : (r ^ n)⁻¹ ≤ r ^ (-3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hr0.le]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by simp only [neg_le_neg_iff]; exact_mod_cast hn)
  have hr3 : (r ^ 3)⁻¹ = r ^ (-3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hr0.le]; norm_num
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
  have ht1 : 4 * |μ| * (k - m * α) ^ 2 / (α ^ 3 * r ^ 3) =
      (4 * |μ| * (k - m * α) ^ 2 / α ^ 3) * r ^ (-3 : ℝ) := by rw [← hr3]; ring
  have ht2 : 20 * μ ^ 2 / (α ^ 2 * r ^ 4) ≤ (20 * μ ^ 2 / α ^ 2) * r ^ (-3 : ℝ) := by
    rw [show 20 * μ ^ 2 / (α ^ 2 * r ^ 4) = (20 * μ ^ 2 / α ^ 2) * (r ^ 4)⁻¹ by ring]
    exact mul_le_mul_of_nonneg_left (hinv 4 (by omega)) (by positivity)
  have ht3 : 24 * |k - m * α| * μ ^ 2 / (α ^ 4 * r ^ 5) ≤
      (24 * |k - m * α| * μ ^ 2 / α ^ 4) * r ^ (-3 : ℝ) := by
    rw [show 24 * |k - m * α| * μ ^ 2 / (α ^ 4 * r ^ 5) =
      (24 * |k - m * α| * μ ^ 2 / α ^ 4) * (r ^ 5)⁻¹ by ring]
    exact mul_le_mul_of_nonneg_left (hinv 5 (by omega)) (by positivity)
  linarith [hbd, ht1, ht2, ht3]

/-- Exact discrepancy between printed and exact `V_∞(r)` due to `√α` vs `α` in the `r⁻²` term. -/
theorem asympVInfPrinted_sub_asympVInfExact {α m k μ r : ℝ} (hα : 0 < α) (hr : r ≠ 0) :
    asympVInfPrinted α m k μ r - asympVInfExact α m k μ r =
      6 * I * (-(k : ℂ) + (m : ℂ) * (α : ℂ)) * (μ : ℂ) / (r : ℂ) ^ 2 *
        (1 / (α : ℂ) ^ (1 / 2 : ℂ) - 1 / (α : ℂ)) := by
  rw [asympVInfPrinted_def, asympVInfExact_def]
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hα_half : (α : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr hαC
  field_simp [hαC, hα_half, Complex.ofReal_ne_zero.mpr hr]; ring

/-- `asympVInfPrinted ≠ asympVInfExact` whenever `0 < α`, `α ≠ 1`, `k ≠ m * α`, `μ ≠ 0`, `r ≠ 0`. -/
theorem asympVInfPrinted_ne_asympVInfExact {α m k μ r : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hk : k ≠ m * α) (hμ : μ ≠ 0) (hr : r ≠ 0) :
    asympVInfPrinted α m k μ r ≠ asympVInfExact α m k μ r := by
  intro heq
  have hdiff := asympVInfPrinted_sub_asympVInfExact (m := m) (k := k) (μ := μ) hα hr
  rw [sub_eq_zero.mpr heq] at hdiff
  have hkm : (-(k : ℂ) + (m : ℂ) * (α : ℂ)) ≠ 0 := fun h ↦ hk <| by
    have hre := congrArg Complex.re h; simp at hre; linarith
  have hpre : 6 * I * (-(k : ℂ) + (m : ℂ) * (α : ℂ)) * (μ : ℂ) / (r : ℂ) ^ 2 ≠ 0 := by
    simp [hkm, hμ, hr]
  rcases mul_eq_zero.mp hdiff.symm with hp | hfac
  · exact hpre hp
  · have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have hα_half : (α : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
      (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr hαC
    have hα_eq : (α : ℂ) ^ (1 / 2 : ℂ) = (α : ℂ) := by
      have hsub := sub_eq_zero.mp hfac; field_simp [hαC, hα_half] at hsub; exact hsub.symm
    have hsqrt : Real.sqrt α = α := Complex.ofReal_injective <| by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hα.le,
        show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num, hα_eq]
    apply hα1; nlinarith [Real.sq_sqrt hα.le]

/-! ### Section 3: Small-`α` Radial Substitution `Y₁(r) = r y(r)` -/

/-- Algebraic elimination of `y'` under `Y₁ = r y`, `Y₁' = y + r y'`, `Y₁'' = 2 y' + r y''`. -/
theorem asympSmallAlpha_subst_alg {α μ r : ℝ} (V : ℂ) (E : ℝ) (y y' y'' : ℂ)
    (hα : α ≠ 0) (hμ : μ ≠ 0) (hr : r ≠ 0) :
    -(16 * (μ : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (r : ℂ) ^ 2)) * (2 * y' + (r : ℂ) * y'') +
        32 * (μ : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (r : ℂ) ^ 3) * (y + (r : ℂ) * y') +
        V * ((r : ℂ) * y) - (E : ℂ) ^ 2 * ((r : ℂ) * y) =
      -(16 * (μ : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (r : ℂ))) *
        (y'' + (-(2 : ℂ) / (r : ℂ) ^ 2 +
          (α : ℂ) ^ 2 * (r : ℂ) ^ 2 / (16 * (μ : ℂ) ^ 2) * ((E : ℂ) ^ 2 - V)) * y) := by
  field_simp [Complex.ofReal_ne_zero.mpr hα, Complex.ofReal_ne_zero.mpr hμ,
    Complex.ofReal_ne_zero.mpr hr]
  ring

/-- Derivative-level cancellation of `y'` for `Y₁(t) = t * y(t)` in the small-`α` radial ODE. -/
theorem asympSmallAlpha_subst_eq {α μ E r : ℝ} (V : ℂ) {y : ℝ → ℂ} {y' y'' : ℂ}
    (hα : α ≠ 0) (hμ : μ ≠ 0) (hr : r ≠ 0)
    (hy_nhds : ∀ᶠ t in 𝓝 r, DifferentiableAt ℝ y t)
    (hy' : HasDerivAt y y' r) (hy'' : HasDerivAt (deriv y) y'' r) :
    let Y₁ : ℝ → ℂ := fun t ↦ (t : ℂ) * y t
    (-(16 * (μ : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (r : ℂ) ^ 2)) * deriv (deriv Y₁) r +
        32 * (μ : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (r : ℂ) ^ 3) * deriv Y₁ r +
        V * Y₁ r - (E : ℂ) ^ 2 * Y₁ r) =
      -(16 * (μ : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (r : ℂ))) *
        (y'' + (-(2 : ℂ) / (r : ℂ) ^ 2 +
          (α : ℂ) ^ 2 * (r : ℂ) ^ 2 / (16 * (μ : ℂ) ^ 2) * ((E : ℂ) ^ 2 - V)) * y r) := by
  dsimp only
  let Y₁ : ℝ → ℂ := fun t ↦ (t : ℂ) * y t
  have hY₁_deriv : ∀ᶠ t in 𝓝 r, HasDerivAt Y₁ (y t + (t : ℂ) * deriv y t) t :=
    hy_nhds.mono fun t ht ↦
      ((((hasDerivAt_id t).ofReal_comp).mul ht.hasDerivAt).congr_deriv (by simp))
  have hY₁''_deriv : HasDerivAt (deriv Y₁) (2 * y' + (r : ℂ) * y'') r := by
    refine ((hy'.add (((hasDerivAt_id r).ofReal_comp).mul hy'')).congr_of_eventuallyEq
      (hY₁_deriv.mono fun _ ht ↦ ht.deriv)).congr_deriv ?_
    simp [hy'.deriv]; ring
  rw [hY₁''_deriv.deriv, hY₁_deriv.self_of_nhds.deriv, hy'.deriv]
  exact asympSmallAlpha_subst_alg V E (y r) y' y'' hα hμ hr

/-- Equivalence of the small-`α` transformed equation under `Y₁(t) = t * y(t)`. -/
theorem asympSmallAlpha_subst_iff {α μ E r : ℝ} (V : ℂ) {y : ℝ → ℂ} {y' y'' : ℂ}
    (hα : α ≠ 0) (hμ : μ ≠ 0) (hr : r ≠ 0)
    (hy_nhds : ∀ᶠ t in 𝓝 r, DifferentiableAt ℝ y t)
    (hy' : HasDerivAt y y' r) (hy'' : HasDerivAt (deriv y) y'' r) :
    let Y₁ : ℝ → ℂ := fun t ↦ (t : ℂ) * y t
    (-(16 * (μ : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (r : ℂ) ^ 2)) * deriv (deriv Y₁) r +
        32 * (μ : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (r : ℂ) ^ 3) * deriv Y₁ r +
        V * Y₁ r = (E : ℂ) ^ 2 * Y₁ r) ↔
      (y'' + (-(2 : ℂ) / (r : ℂ) ^ 2 +
        (α : ℂ) ^ 2 * (r : ℂ) ^ 2 / (16 * (μ : ℂ) ^ 2) * ((E : ℂ) ^ 2 - V)) * y r = 0) := by
  dsimp only
  have heq := asympSmallAlpha_subst_eq V (E := E) hα hμ hr hy_nhds hy' hy''
  dsimp only at heq
  rw [← sub_eq_zero, heq, mul_eq_zero,
    or_iff_right (by simp [hα, hμ, hr] : -(16 * (μ : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (r : ℂ))) ≠ 0)]

/-- Substitution of `asympVInfExact` into the small-`α` effective potential coefficient. -/
theorem asympSmallAlpha_coeff_VInfExact {α m k μ E r : ℝ}
    (hα : α ≠ 0) (hμ : μ ≠ 0) (hr : r ≠ 0) :
    -(2 : ℂ) / (r : ℂ) ^ 2 + (α : ℂ) ^ 2 * (r : ℂ) ^ 2 / (16 * (μ : ℂ) ^ 2) *
        ((E : ℂ) ^ 2 - asympVInfExact α m k μ r) =
      ((E : ℂ) ^ 2 + (k - m * α : ℂ) ^ 2) * (α : ℂ) ^ 2 * (r : ℂ) ^ 2 / (16 * (μ : ℂ) ^ 2) -
        2 / (r : ℂ) ^ 2 + 3 * I * ((k : ℂ) - (m : ℂ) * (α : ℂ)) * (α : ℂ) / (8 * (μ : ℂ)) +
        (α : ℂ) ^ 6 * (r : ℂ) ^ 4 / (8 * (μ : ℂ) ^ 2) - (α : ℂ) ^ 3 * (r : ℂ) / (4 * (μ : ℂ)) := by
  rw [asympVInfExact_def]
  field_simp [Complex.ofReal_ne_zero.mpr hα, Complex.ofReal_ne_zero.mpr hμ,
    Complex.ofReal_ne_zero.mpr hr]; ring

/-- Substitution of `asympVInfPrinted` into the small-`α` effective potential coefficient, showing
how the printed `√α` error produces `α ^ (3 / 2)`. -/
theorem asympSmallAlpha_coeff_VInfPrinted {α m k μ E r : ℝ}
    (hα : α ≠ 0) (hμ : μ ≠ 0) (hr : r ≠ 0) :
    -(2 : ℂ) / (r : ℂ) ^ 2 + (α : ℂ) ^ 2 * (r : ℂ) ^ 2 / (16 * (μ : ℂ) ^ 2) *
        ((E : ℂ) ^ 2 - asympVInfPrinted α m k μ r) =
      ((E : ℂ) ^ 2 + (k - m * α : ℂ) ^ 2) * (α : ℂ) ^ 2 * (r : ℂ) ^ 2 / (16 * (μ : ℂ) ^ 2) -
        2 / (r : ℂ) ^ 2 +
        3 * I * ((k : ℂ) - (m : ℂ) * (α : ℂ)) * (α : ℂ) ^ (3 / 2 : ℂ) / (8 * (μ : ℂ)) +
        (α : ℂ) ^ 6 * (r : ℂ) ^ 4 / (8 * (μ : ℂ) ^ 2) - (α : ℂ) ^ 3 * (r : ℂ) / (4 * (μ : ℂ)) := by
  rw [asympVInfPrinted_def]
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hα_half : (α : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr hαC
  have hdiv : (α : ℂ) ^ 2 / (α : ℂ) ^ (1 / 2 : ℂ) = (α : ℂ) ^ (3 / 2 : ℂ) := by
    rw [div_eq_iff hα_half, ← Complex.cpow_add _ _ hαC]; norm_num
  rw [← hdiv]
  field_simp [hαC, hα_half, Complex.ofReal_ne_zero.mpr hμ, Complex.ofReal_ne_zero.mpr hr]; ring

/-! ### Section 4: Laguerre Eigenfunctions, Energy Quantization, and Threshold -/

/-- Asymptotic radial Laguerre eigenfunction `y_n(r)` with `+i` exponential exponent. -/
def asympLaguerreSol (k α μ E : ℝ) (n : ℕ) (r : ℝ) : ℂ :=
  (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
    Polynomial.radialLaguerrePolyEigenfun
      (I * Complex.sqrt ((E ^ 2 + k : ℝ) : ℂ) * (α : ℂ) / (8 * (μ : ℂ))) n r

/-- Definitional expansion of `asympLaguerreSol`. -/
theorem asympLaguerreSol_def (k α μ E : ℝ) (n : ℕ) (r : ℝ) :
    asympLaguerreSol k α μ E n r =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Polynomial.radialLaguerrePolyEigenfun
          (I * Complex.sqrt ((E ^ 2 + k : ℝ) : ℂ) * (α : ℂ) / (8 * (μ : ℂ))) n r := by rfl

/-- Agreement of `asympLaguerreSol` on `r > 0` with `(2^(1/4) / √r) r^(5/2) exp(...) L_n^(3/2)`. -/
theorem asympLaguerreSol_eq_rpow_formula (k α μ E : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    asympLaguerreSol k α μ E n r =
      (((2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt r * r ^ (5 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp
          (I * Complex.sqrt ((E ^ 2 + k : ℝ) : ℂ) * (α : ℂ) * (r : ℂ) ^ 2 / (8 * (μ : ℂ))) *
        (Polynomial.genLaguerre ℂ (3 / 2 : ℂ) n).eval
          (-(I * Complex.sqrt ((E ^ 2 + k : ℝ) : ℂ) * (r : ℂ) ^ 2 * (α : ℂ) / (4 * (μ : ℂ)))) := by
  rw [asympLaguerreSol_def, Polynomial.radialLaguerrePolyEigenfun_def]
  have hpre : (2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt r * r ^ (5 / 2 : ℝ) =
      (2 : ℝ) ^ (1 / 4 : ℝ) * r ^ 2 := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hr.le, mul_assoc, ← Real.rpow_add hr,
      show -(1 / 2 : ℝ) + 5 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpre, show I * Complex.sqrt ((E ^ 2 + k : ℝ) : ℂ) * (α : ℂ) / (8 * (μ : ℂ)) * (r : ℂ) ^ 2 =
      I * Complex.sqrt ((E ^ 2 + k : ℝ) : ℂ) * (α : ℂ) * (r : ℂ) ^ 2 / (8 * (μ : ℂ)) by ring,
    show -2 * (I * Complex.sqrt ((E ^ 2 + k : ℝ) : ℂ) * (α : ℂ) / (8 * (μ : ℂ))) * (r : ℂ) ^ 2 =
      -(I * Complex.sqrt ((E ^ 2 + k : ℝ) : ℂ) * (r : ℂ) ^ 2 * (α : ℂ) / (4 * (μ : ℂ))) by ring]
  push_cast; ring

/-- Sign-flipped asymptotic radial Laguerre eigenfunction `y_n^-(r)` with `-i` exponential
exponent, matching the `+3 i k α^(3/2) / (8 μ)` term. -/
def asympLaguerreSolNeg (k α μ E : ℝ) (n : ℕ) (r : ℝ) : ℂ :=
  (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
    Polynomial.radialLaguerrePolyEigenfun
      (-I * Complex.sqrt ((E ^ 2 + k : ℝ) : ℂ) * (α : ℂ) / (8 * (μ : ℂ))) n r

/-- Definitional expansion of `asympLaguerreSolNeg`. -/
theorem asympLaguerreSolNeg_def (k α μ E : ℝ) (n : ℕ) (r : ℝ) :
    asympLaguerreSolNeg k α μ E n r =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Polynomial.radialLaguerrePolyEigenfun
          (-I * Complex.sqrt ((E ^ 2 + k : ℝ) : ℂ) * (α : ℂ) / (8 * (μ : ℂ))) n r := by rfl

/-- Positive quantized energy branch `E_n^+`. -/
def asympEnergyPos (k α : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt k * Real.sqrt (9 * k * α - 4 * (5 + 4 * (n : ℝ)) ^ 2) / (2 * (5 + 4 * (n : ℝ)))

/-- Definitional expansion of `asympEnergyPos`. -/
theorem asympEnergyPos_def (k α : ℝ) (n : ℕ) :
    asympEnergyPos k α n =
      Real.sqrt k * Real.sqrt (9 * k * α - 4 * (5 + 4 * (n : ℝ)) ^ 2) /
        (2 * (5 + 4 * (n : ℝ))) := by rfl

/-- Negative quantized energy branch `E_n^- = -E_n^+`. -/
def asympEnergyNeg (k α : ℝ) (n : ℕ) : ℝ := -asympEnergyPos k α n

/-- Definitional expansion of `asympEnergyNeg`. -/
theorem asympEnergyNeg_def (k α : ℝ) (n : ℕ) :
    asympEnergyNeg k α n = -asympEnergyPos k α n := by rfl

/-- Energy relation `E² + k = 9 k² α / (4 (5 + 4 n)²)` for `E = asympEnergyPos k α n`. -/
theorem sq_add_k_of_asympEnergyPos {k α : ℝ} (n : ℕ) (hk : 0 ≤ k)
    (hth : 4 * (5 + 4 * (n : ℝ)) ^ 2 ≤ 9 * k * α) :
    asympEnergyPos k α n ^ 2 + k = 9 * k ^ 2 * α / (4 * (5 + 4 * (n : ℝ)) ^ 2) := by
  rw [asympEnergyPos_def, div_pow, mul_pow, Real.sq_sqrt hk, Real.sq_sqrt (sub_nonneg.mpr hth)]
  field_simp [(by positivity : 5 + 4 * (n : ℝ) ≠ 0)]; ring

/-- Energy relation `E² + k = 9 k² α / (4 (5 + 4 n)²)` for `E = asympEnergyNeg k α n`. -/
theorem sq_add_k_of_asympEnergyNeg {k α : ℝ} (n : ℕ) (hk : 0 ≤ k)
    (hth : 4 * (5 + 4 * (n : ℝ)) ^ 2 ≤ 9 * k * α) :
    asympEnergyNeg k α n ^ 2 + k = 9 * k ^ 2 * α / (4 * (5 + 4 * (n : ℝ)) ^ 2) := by
  rw [asympEnergyNeg_def, neg_sq]; exact sq_add_k_of_asympEnergyPos n hk hth

/-- Strict positivity of `asympEnergyPos k α n` under `0 < k` and `4 (5 + 4 n)² < 9 k α`. -/
theorem asympEnergyPos_pos {k α : ℝ} (n : ℕ) (hk : 0 < k)
    (hth : 4 * (5 + 4 * (n : ℝ)) ^ 2 < 9 * k * α) : 0 < asympEnergyPos k α n := by
  rw [asympEnergyPos_def]
  exact div_pos (mul_pos (Real.sqrt_pos.mpr hk) (Real.sqrt_pos.mpr (sub_pos.mpr hth)))
    (by positivity)

/-- Converse real-energy threshold: any real solution `E` to `E² + k = 9 k² α / (4 (5 + 4 n)²)`
with `0 < k` forces `4 (5 + 4 n)² ≤ 9 k α`, `0 < E² ↔ 4 (5 + 4 n)² < 9 k α`, and
`E = asympEnergyPos k α n ∨ E = asympEnergyNeg k α n`. -/
theorem asympEnergy_threshold_of_sq_add_k {k α E : ℝ} (n : ℕ) (hk : 0 < k)
    (hE : E ^ 2 + k = 9 * k ^ 2 * α / (4 * (5 + 4 * (n : ℝ)) ^ 2)) :
    4 * (5 + 4 * (n : ℝ)) ^ 2 ≤ 9 * k * α ∧
      (0 < E ^ 2 ↔ 4 * (5 + 4 * (n : ℝ)) ^ 2 < 9 * k * α) ∧
      (E = asympEnergyPos k α n ∨ E = asympEnergyNeg k α n) := by
  have h5pos : 0 < 4 * (5 + 4 * (n : ℝ)) ^ 2 := by positivity
  have hE2 : E ^ 2 =
      k * (9 * k * α - 4 * (5 + 4 * (n : ℝ)) ^ 2) / (4 * (5 + 4 * (n : ℝ)) ^ 2) := by
    rw [eq_sub_of_add_eq hE]; field_simp [(by positivity : 5 + 4 * (n : ℝ) ≠ 0)]
  have hle : 4 * (5 + 4 * (n : ℝ)) ^ 2 ≤ 9 * k * α := by
    by_contra! hlt
    have : E ^ 2 < 0 := by
      rw [hE2]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk (sub_neg.mpr hlt)) h5pos
    linarith [sq_nonneg E]
  have hiff : 0 < E ^ 2 ↔ 4 * (5 + 4 * (n : ℝ)) ^ 2 < 9 * k * α := by
    rw [hE2, div_pos_iff_of_pos_right h5pos, mul_pos_iff_of_pos_left hk, sub_pos]
  refine ⟨hle, hiff, ?_⟩
  rw [asympEnergyNeg_def]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith [sq_add_k_of_asympEnergyPos n hk.le hle])

private lemma asympLaguerre_signed_ode (s : ℂ) (hs : s ^ 2 = -1) {k α μ E r : ℝ} (n : ℕ)
    (hk : 0 < k) (hα : 0 < α) (hμ : μ ≠ 0) (hr : r ≠ 0)
    (hE : E ^ 2 + k = 9 * k ^ 2 * α / (4 * (5 + 4 * (n : ℝ)) ^ 2)) :
    let a : ℂ := (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)
    let c : ℂ := s * Complex.sqrt ((E ^ 2 + k : ℝ) : ℂ) * (α : ℂ) / (8 * (μ : ℂ))
    let y : ℝ → ℂ := fun t ↦ a * Polynomial.radialLaguerrePolyEigenfun c n t
    deriv (deriv y) r +
        (((E : ℂ) ^ 2 + (k : ℂ)) * (α : ℂ) ^ 2 * (r : ℂ) ^ 2 / (16 * (μ : ℂ) ^ 2) -
          2 / (r : ℂ) ^ 2 - 3 * s * (k : ℂ) * (α : ℂ) ^ (3 / 2 : ℂ) / (8 * (μ : ℂ))) *
          y r = 0 := by
  dsimp only
  let a : ℂ := (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)
  let c : ℂ := s * Complex.sqrt ((E ^ 2 + k : ℝ) : ℂ) * (α : ℂ) / (8 * (μ : ℂ))
  have hd1 : deriv (fun t ↦ a * Polynomial.radialLaguerrePolyEigenfun c n t) =
      fun t ↦ a * deriv (Polynomial.radialLaguerrePolyEigenfun c n) t := funext fun t ↦
    ((Polynomial.differentiable_radialLaguerrePolyEigenfun c n t).hasDerivAt.const_mul a).deriv
  have hd2 : deriv (deriv (fun t ↦ a * Polynomial.radialLaguerrePolyEigenfun c n t)) r =
      a * deriv (deriv (Polynomial.radialLaguerrePolyEigenfun c n)) r := by
    rw [hd1]
    exact ((Polynomial.differentiable_deriv_radialLaguerrePolyEigenfun c n r).hasDerivAt.const_mul
      a).deriv
  rw [hd2, Polynomial.radialLaguerrePolyEigenfun_ode c n hr]
  have hnonneg : 0 ≤ E ^ 2 + k := by rw [hE]; positivity
  have hcs : Complex.sqrt ((E ^ 2 + k : ℝ) : ℂ) ^ 2 = (E : ℂ) ^ 2 + (k : ℂ) := by
    rw [Complex.sqrt_of_nonneg (zero_le_real.mpr hnonneg), Complex.ofReal_re,
      ← Complex.ofReal_pow, Real.sq_sqrt hnonneg]; push_cast; rfl
  have hsq_real : Real.sqrt (E ^ 2 + k) = 3 * k * Real.sqrt α / (2 * (5 + 4 * (n : ℝ))) := by
    rw [hE, show 9 * k ^ 2 * α / (4 * (5 + 4 * (n : ℝ)) ^ 2) =
      (3 * k / (2 * (5 + 4 * (n : ℝ)))) ^ 2 * α by field_simp; ring]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
  have hsqrt : Complex.sqrt ((E ^ 2 + k : ℝ) : ℂ) =
      3 * (k : ℂ) * (α : ℂ) ^ (1 / 2 : ℂ) / (2 * (5 + 4 * (n : ℂ))) := by
    rw [Complex.sqrt_of_nonneg (zero_le_real.mpr hnonneg), Complex.ofReal_re, hsq_real]
    push_cast; rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hα.le,
      show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num]
  have h5 : (5 + 4 * (n : ℂ)) ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr (by positivity : (5 + 4 * (n : ℝ)) ≠ 0)
  have hα32 : (α : ℂ) ^ (1 / 2 : ℂ) * (α : ℂ) = (α : ℂ) ^ (3 / 2 : ℂ) := by
    rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hα.ne'), Complex.cpow_one]
  have hc_sq : 4 * c ^ 2 * (r : ℂ) ^ 2 =
      -(((E : ℂ) ^ 2 + (k : ℂ)) * (α : ℂ) ^ 2 * (r : ℂ) ^ 2 / (16 * (μ : ℂ) ^ 2)) := by
    dsimp only [c]; rw [div_pow, mul_pow, mul_pow, hs, hcs]; ring
  have hc_lin :
      (10 + 8 * (n : ℂ)) * c = 3 * s * (k : ℂ) * (α : ℂ) ^ (3 / 2 : ℂ) / (8 * (μ : ℂ)) := by
    dsimp only [c]; rw [hsqrt, show 10 + 8 * (n : ℂ) = 2 * (5 + 4 * (n : ℂ)) by ring]
    field_simp [Complex.ofReal_ne_zero.mpr hμ, h5]; rw [← hα32]; ring
  rw [hc_sq, hc_lin]; ring

/-- `asympLaguerreSol` satisfies the exact radial ODE with `-3 i k α^(3/2) / (8 μ)` for any
real `E` solving `E² + k = 9 k² α / (4 (5 + 4 n)²)`. -/
theorem asympLaguerreSol_ode_of_sq_add_k {k α μ E r : ℝ} (n : ℕ)
    (hk : 0 < k) (hα : 0 < α) (hμ : μ ≠ 0) (hr : r ≠ 0)
    (hE : E ^ 2 + k = 9 * k ^ 2 * α / (4 * (5 + 4 * (n : ℝ)) ^ 2)) :
    deriv (deriv (asympLaguerreSol k α μ E n)) r +
        (((E : ℂ) ^ 2 + (k : ℂ)) * (α : ℂ) ^ 2 * (r : ℂ) ^ 2 / (16 * (μ : ℂ) ^ 2) -
          2 / (r : ℂ) ^ 2 - 3 * I * (k : ℂ) * (α : ℂ) ^ (3 / 2 : ℂ) / (8 * (μ : ℂ))) *
          asympLaguerreSol k α μ E n r = 0 := by
  rw [funext (asympLaguerreSol_def k α μ E n)]
  exact asympLaguerre_signed_ode I Complex.I_sq n hk hα hμ hr hE

/-- `asympLaguerreSol` satisfies the Laguerre radial ODE at `E = asympEnergyPos` or
`E = asympEnergyNeg` whenever `4 (5 + 4 n)² < 9 k α`. -/
theorem asympLaguerreSol_ode {k α μ E r : ℝ} (n : ℕ)
    (hk : 0 < k) (hα : 0 < α) (hμ : μ ≠ 0) (hr : r ≠ 0)
    (hth : 4 * (5 + 4 * (n : ℝ)) ^ 2 < 9 * k * α)
    (hE : E = asympEnergyPos k α n ∨ E = asympEnergyNeg k α n) :
    deriv (deriv (asympLaguerreSol k α μ E n)) r +
        (((E : ℂ) ^ 2 + (k : ℂ)) * (α : ℂ) ^ 2 * (r : ℂ) ^ 2 / (16 * (μ : ℂ) ^ 2) -
          2 / (r : ℂ) ^ 2 - 3 * I * (k : ℂ) * (α : ℂ) ^ (3 / 2 : ℂ) / (8 * (μ : ℂ))) *
          asympLaguerreSol k α μ E n r = 0 := by
  rcases hE with rfl | rfl
  · exact asympLaguerreSol_ode_of_sq_add_k n hk hα hμ hr (sq_add_k_of_asympEnergyPos n hk.le hth.le)
  · exact asympLaguerreSol_ode_of_sq_add_k n hk hα hμ hr (sq_add_k_of_asympEnergyNeg n hk.le hth.le)

/-- `asympLaguerreSolNeg` satisfies the `α²`-corrected radial ODE with `+3 i k α^(3/2) / (8 μ)`
for any real `E` solving `E² + k = 9 k² α / (4 (5 + 4 n)²)`. -/
theorem asympLaguerreSolNeg_ode_of_sq_add_k {k α μ E r : ℝ} (n : ℕ)
    (hk : 0 < k) (hα : 0 < α) (hμ : μ ≠ 0) (hr : r ≠ 0)
    (hE : E ^ 2 + k = 9 * k ^ 2 * α / (4 * (5 + 4 * (n : ℝ)) ^ 2)) :
    deriv (deriv (asympLaguerreSolNeg k α μ E n)) r +
        (((E : ℂ) ^ 2 + (k : ℂ)) * (α : ℂ) ^ 2 * (r : ℂ) ^ 2 / (16 * (μ : ℂ) ^ 2) -
          2 / (r : ℂ) ^ 2 + 3 * I * (k : ℂ) * (α : ℂ) ^ (3 / 2 : ℂ) / (8 * (μ : ℂ))) *
          asympLaguerreSolNeg k α μ E n r = 0 := by
  rw [funext (asympLaguerreSolNeg_def k α μ E n)]
  simpa only [mul_neg, neg_mul, neg_div, sub_neg_eq_add] using
    asympLaguerre_signed_ode (-I) (by rw [neg_sq, Complex.I_sq]) n hk hα hμ hr hE

/-- `asympLaguerreSolNeg` satisfies the `α²`-corrected radial ODE at `E = asympEnergyPos` or
`E = asympEnergyNeg` whenever `4 (5 + 4 n)² < 9 k α`. -/
theorem asympLaguerreSolNeg_ode {k α μ E r : ℝ} (n : ℕ)
    (hk : 0 < k) (hα : 0 < α) (hμ : μ ≠ 0) (hr : r ≠ 0)
    (hth : 4 * (5 + 4 * (n : ℝ)) ^ 2 < 9 * k * α)
    (hE : E = asympEnergyPos k α n ∨ E = asympEnergyNeg k α n) :
    deriv (deriv (asympLaguerreSolNeg k α μ E n)) r +
        (((E : ℂ) ^ 2 + (k : ℂ)) * (α : ℂ) ^ 2 * (r : ℂ) ^ 2 / (16 * (μ : ℂ) ^ 2) -
          2 / (r : ℂ) ^ 2 + 3 * I * (k : ℂ) * (α : ℂ) ^ (3 / 2 : ℂ) / (8 * (μ : ℂ))) *
          asympLaguerreSolNeg k α μ E n r = 0 := by
  rcases hE with rfl | rfl
  · exact asympLaguerreSolNeg_ode_of_sq_add_k n hk hα hμ hr
      (sq_add_k_of_asympEnergyPos n hk.le hth.le)
  · exact asympLaguerreSolNeg_ode_of_sq_add_k n hk hα hμ hr
      (sq_add_k_of_asympEnergyNeg n hk.le hth.le)

/-- Printed effective coefficient multiplying `y(r)` in the small-`α` equation of the paper. -/
def asympSmallAlphaPrintedCoeff (α μ k E r : ℝ) : ℂ :=
  ((E : ℂ) ^ 2 + (k : ℂ)) * (r : ℂ) ^ 2 / (16 * (μ : ℂ) ^ 2) - 2 / (r : ℂ) ^ 2 +
    3 * I * (k : ℂ) * (α : ℂ) ^ (3 / 2 : ℂ) / (8 * (μ : ℂ))

/-- Definitional expansion of `asympSmallAlphaPrintedCoeff`. -/
theorem asympSmallAlphaPrintedCoeff_def (α μ k E r : ℝ) :
    asympSmallAlphaPrintedCoeff α μ k E r =
      ((E : ℂ) ^ 2 + (k : ℂ)) * (r : ℂ) ^ 2 / (16 * (μ : ℂ) ^ 2) - 2 / (r : ℂ) ^ 2 +
        3 * I * (k : ℂ) * (α : ℂ) ^ (3 / 2 : ℂ) / (8 * (μ : ℂ)) := by rfl

/-- Discrepancy between `asympSmallAlphaPrintedCoeff` and the `asympLaguerreSolNeg` ODE
coefficient (missing `α²` factor on `(E² + k) r² / (16 μ²)`). -/
theorem asympSmallAlphaPrintedCoeff_sub_negCoeff (α μ k E r : ℝ) :
    asympSmallAlphaPrintedCoeff α μ k E r -
        (((E : ℂ) ^ 2 + (k : ℂ)) * (α : ℂ) ^ 2 * (r : ℂ) ^ 2 / (16 * (μ : ℂ) ^ 2) -
          2 / (r : ℂ) ^ 2 + 3 * I * (k : ℂ) * (α : ℂ) ^ (3 / 2 : ℂ) / (8 * (μ : ℂ))) =
      ((E : ℂ) ^ 2 + (k : ℂ)) * (1 - (α : ℂ) ^ 2) * (r : ℂ) ^ 2 / (16 * (μ : ℂ) ^ 2) := by
  rw [asympSmallAlphaPrintedCoeff_def]; ring

/-- Discrepancy between `asympSmallAlphaPrintedCoeff` and the `asympLaguerreSol` ODE
coefficient (missing `α²` factor and opposite sign on `3 i k α^(3/2) / (8 μ)`). -/
theorem asympSmallAlphaPrintedCoeff_sub_posCoeff (α μ k E r : ℝ) :
    asympSmallAlphaPrintedCoeff α μ k E r -
        (((E : ℂ) ^ 2 + (k : ℂ)) * (α : ℂ) ^ 2 * (r : ℂ) ^ 2 / (16 * (μ : ℂ) ^ 2) -
          2 / (r : ℂ) ^ 2 - 3 * I * (k : ℂ) * (α : ℂ) ^ (3 / 2 : ℂ) / (8 * (μ : ℂ))) =
      ((E : ℂ) ^ 2 + (k : ℂ)) * (1 - (α : ℂ) ^ 2) * (r : ℂ) ^ 2 / (16 * (μ : ℂ) ^ 2) +
        3 * I * (k : ℂ) * (α : ℂ) ^ (3 / 2 : ℂ) / (4 * (μ : ℂ)) := by
  rw [asympSmallAlphaPrintedCoeff_def]; ring

/-- Discrepancy at `m = 0` between `asympSmallAlphaPrintedCoeff` and the small-`α`
`V_∞`-substituted coefficient (missing `α²`, `k` vs `k²`, and dropped `O(α³)` terms). -/
theorem asympSmallAlphaPrintedCoeff_sub_VInfPrinted_m0 {α μ k E r : ℝ}
    (hα : α ≠ 0) (hμ : μ ≠ 0) (hr : r ≠ 0) :
    asympSmallAlphaPrintedCoeff α μ k E r -
        (-(2 : ℂ) / (r : ℂ) ^ 2 + (α : ℂ) ^ 2 * (r : ℂ) ^ 2 / (16 * (μ : ℂ) ^ 2) *
          ((E : ℂ) ^ 2 - asympVInfPrinted α 0 k μ r)) =
      ((E : ℂ) ^ 2 * (1 - (α : ℂ) ^ 2) + (k : ℂ) - (k : ℂ) ^ 2 * (α : ℂ) ^ 2) *
          (r : ℂ) ^ 2 / (16 * (μ : ℂ) ^ 2) -
        ((α : ℂ) ^ 6 * (r : ℂ) ^ 4 / (8 * (μ : ℂ) ^ 2) -
          (α : ℂ) ^ 3 * (r : ℂ) / (4 * (μ : ℂ))) := by
  rw [asympSmallAlpha_coeff_VInfPrinted hα hμ hr, asympSmallAlphaPrintedCoeff_def]
  simp only [Complex.ofReal_zero, zero_mul, sub_zero]; ring

/-- Non-vacuity and discrepancy witness at `n = 0, k = 12, α = 1, μ = 1, r = 1` (where
`4 (5 + 0)² = 100 < 108 = 9 k α`), plus `asympVInfPrinted ≠ asympVInfExact` (`α = 4`) and
`asympSmallAlphaPrintedCoeff` discrepancy (`α = 2`). -/
theorem asympLaguerreSol_witness :
    0 < asympEnergyPos 12 1 0 ∧
      asympLaguerreSol 12 1 1 (asympEnergyPos 12 1 0) 0 1 ≠ 0 ∧
      deriv (deriv (asympLaguerreSol 12 1 1 (asympEnergyPos 12 1 0) 0)) 1 +
          (((asympEnergyPos 12 1 0 : ℂ) ^ 2 + 12) * 1 ^ 2 * 1 ^ 2 / 16 - 2 -
            3 * I * 12 * (1 : ℂ) ^ (3 / 2 : ℂ) / 8) *
            asympLaguerreSol 12 1 1 (asympEnergyPos 12 1 0) 0 1 = 0 ∧
      asympVInfPrinted 4 0 1 1 1 ≠ asympVInfExact 4 0 1 1 1 ∧
      asympSmallAlphaPrintedCoeff 2 1 12 1 1 ≠
        (((1 : ℂ) ^ 2 + 12) * (2 : ℂ) ^ 2 * 1 ^ 2 / 16 - 2 +
          3 * I * 12 * (2 : ℂ) ^ (3 / 2 : ℂ) / 8) := by
  have hth : 4 * (5 + 4 * ((0 : ℕ) : ℝ)) ^ 2 < 9 * 12 * 1 := by norm_num
  refine ⟨asympEnergyPos_pos 0 (by norm_num) hth, ?_, ?_, ?_, ?_⟩
  · rw [asympLaguerreSol_def, Polynomial.radialLaguerrePolyEigenfun_zero_order]
    refine mul_ne_zero ?_ (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
  · simpa using asympLaguerreSol_ode 0 (by norm_num : (0 : ℝ) < 12) (by norm_num : (0 : ℝ) < 1)
      one_ne_zero one_ne_zero hth (Or.inl rfl)
  · exact asympVInfPrinted_ne_asympVInfExact (by norm_num) (by norm_num) (by norm_num)
      one_ne_zero one_ne_zero
  · intro heq
    have hdiff := asympSmallAlphaPrintedCoeff_sub_negCoeff 2 1 12 1 1
    rw [heq] at hdiff; push_cast at hdiff
    have h0 : ((1 : ℂ) ^ 2 + 12) * (1 - (2 : ℂ) ^ 2) * 1 ^ 2 / (16 * 1 ^ 2) = 0 := by
      rw [← hdiff]; ring
    norm_num at h0

end

end Papers.arxiv_2403_17604
