module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Baysazan, Tolga Birkandan, Ismail
   Eyuphan Unver, "Analysis of scalar fields with series convolution", arXiv:2405.16986 (v2),
   https://arxiv.org/abs/2405.16986, DOI: https://doi.org/10.1140/epjc/s10052-024-13312-5.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QDifference.HeunODE
public import Papers.arxiv_2405_16986.DCHSeries
public import Papers.arxiv_2405_16986.DDCHSeries
public import Papers.arxiv_2405_16986.NGKMetric

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Radial Coordinate Transformations Between NGK, DDCH, and DCH

Formalization of the radial coordinate transformations in Section 2 and Section 4 (`yardimci`,
`inceleradial`, `defheund`, `A₁..A₆`, and the `c₂ = 0` reduction) of Baysazan, Birkandan, and
Ünver (`arXiv:2405.16986v2`) under standard Lean axioms:

1. **First radial transformation `r = a * sinh x` (`yardimci`)**: `ngkTransformedH`, true and
   printed potentials `ngkTrueCalF` and `ngkPrintedCalF`, ODE equivalence
   `isNGKRadialODESolOn_iff_isNGKXRadialODESolOn` (and pullback
   `isNGKRadialODESolOn_of_isNGKXRadialODESolOn`), and source-erratum counterexamples
   `ngkPrintedCalF_ne_true_witness` for the `L264` typos (`(H(x))³` vs `(H(x))²` and dropped
   `H(x)` factor on `(3/2) q² - μ²`).
2. **Second radial transformation `x = artanh u` (`inceleradial`, `defheund`)**: parameters
   `ngkDDCHA₁`–`ngkDDCHA₆` (with unfolding lemmas `ngkDDCHA₁_def`, `ngkDDCHA₂_def`,
   `ngkDDCHA₃_def`, `ngkDDCHA₄_def`, `ngkDDCHA₅_def`, `ngkDDCHA₆_def`), exact potential identity
   `neg_one_sub_sq_mul_ngkTrueCalF_artanh`, ODE equivalences
   `isNGKXRadialODESolOn_iff_isDDCHODESolOn` and `isNGKRadialODESolOn_iff_isDDCHODESolOn` (and
   pullbacks), source-erratum counterexample `ngkPrintedF1_ne_true_witness` for the `L274` sign
   typo (`-√6 q ω` vs `+√6 q ω`), and `c₂ = 0` reduction
   `isNGKRadialODESolOn_zero_c₂_iff_isDCHODESolOn`.
-/

public section

namespace Papers.arxiv_2405_16986

open Filter Metric PowerSeries Set
open scoped Topology

/-! ### 1. First Radial Coordinate Transformation `r = a * sinh x` (`yardimci`) -/

section RadialSinhTransform

/-- The transformed helicoid harmonic function `H(x) = 1 + a * c₂ * x` under `r = a * sinh x`. -/
def ngkTransformedH (a c₂ x : ℝ) : ℝ := 1 + a * c₂ * x

/-- Definitional unfolding of `ngkTransformedH`. -/
theorem ngkTransformedH_def (a c₂ x : ℝ) :
    ngkTransformedH a c₂ x = 1 + a * c₂ * x := by rfl

/-- When `c₂ = 0`, `ngkTransformedH a 0 x = 1`. -/
@[simp]
theorem ngkTransformedH_zero_c₂ (a x : ℝ) : ngkTransformedH a 0 x = 1 := by
  simp [ngkTransformedH_def]

/-- For `a > 0`, `ngkH a c₂ (a * Real.sinh x) = ngkTransformedH a c₂ x`. -/
theorem ngkH_a_mul_sinh {a : ℝ} (ha : 0 < a) (c₂ x : ℝ) :
    ngkH a c₂ (a * Real.sinh x) = ngkTransformedH a c₂ x := by
  rw [ngkH_def, mul_div_cancel_left₀ _ ha.ne', Real.arsinh_sinh, ngkTransformedH_def]

/-- The true potential `F(x)` in `d²R/dx² + F(x) R(x) = 0` (`yardimci`) obtained from the NGK
radial equation under `r = a * sinh x`. -/
noncomputable def ngkTrueCalF (a c₂ q μ ω m₁ m₂ lam x : ℝ) : ℝ :=
  a ^ 2 / 2 * (m₁ ^ 2 + m₂ ^ 2) - lam - a ^ 2 / 2 * (m₁ ^ 2 + m₂ ^ 2) * Real.cosh (2 * x) +
    a ^ 2 / 2 *
      (Real.sqrt 6 * q * ω * ngkTransformedH a c₂ x ^ 2 +
        ω ^ 2 * ngkTransformedH a c₂ x ^ 3 +
        ((3 / 2 : ℝ) * q ^ 2 - μ ^ 2) * ngkTransformedH a c₂ x) *
      Real.sinh (2 * x)

/-- Definitional unfolding of `ngkTrueCalF`. -/
theorem ngkTrueCalF_def (a c₂ q μ ω m₁ m₂ lam x : ℝ) :
    ngkTrueCalF a c₂ q μ ω m₁ m₂ lam x =
      a ^ 2 / 2 * (m₁ ^ 2 + m₂ ^ 2) - lam - a ^ 2 / 2 * (m₁ ^ 2 + m₂ ^ 2) * Real.cosh (2 * x) +
        a ^ 2 / 2 *
          (Real.sqrt 6 * q * ω * ngkTransformedH a c₂ x ^ 2 +
            ω ^ 2 * ngkTransformedH a c₂ x ^ 3 +
            ((3 / 2 : ℝ) * q ^ 2 - μ ^ 2) * ngkTransformedH a c₂ x) *
          Real.sinh (2 * x) := by rfl

/-- The literal potential expression printed in equation `L264` of the source text, containing the
`(H(x))²` exponent typo for `(H(x))³` and omitting the factor `H(x)` on `(3/2) q² - μ²`. -/
noncomputable def ngkPrintedCalF (a c₂ q μ ω m₁ m₂ lam x : ℝ) : ℝ :=
  a ^ 2 / 2 * (m₁ ^ 2 + m₂ ^ 2) - lam - a ^ 2 / 2 * (m₁ ^ 2 + m₂ ^ 2) * Real.cosh (2 * x) +
    a ^ 2 / 2 *
      (Real.sqrt 6 * q * ω * ngkTransformedH a c₂ x ^ 2 +
        ω ^ 2 * ngkTransformedH a c₂ x ^ 2 + (3 / 2 : ℝ) * q ^ 2 - μ ^ 2) *
      Real.sinh (2 * x)

/-- Definitional unfolding of `ngkPrintedCalF`. -/
theorem ngkPrintedCalF_def (a c₂ q μ ω m₁ m₂ lam x : ℝ) :
    ngkPrintedCalF a c₂ q μ ω m₁ m₂ lam x =
      a ^ 2 / 2 * (m₁ ^ 2 + m₂ ^ 2) - lam - a ^ 2 / 2 * (m₁ ^ 2 + m₂ ^ 2) * Real.cosh (2 * x) +
        a ^ 2 / 2 *
          (Real.sqrt 6 * q * ω * ngkTransformedH a c₂ x ^ 2 +
            ω ^ 2 * ngkTransformedH a c₂ x ^ 2 + (3 / 2 : ℝ) * q ^ 2 - μ ^ 2) *
          Real.sinh (2 * x) := by rfl

/-- Solution predicate for the intermediate `x`-coordinate ODE `d²R/dx² + F(x) R(x) = 0`
(`yardimci`) on `T ⊆ ℝ`. -/
def IsNGKXRadialODESolOn (a c₂ q μ ω m₁ m₂ lam : ℝ) (Rx : ℝ → ℝ) (T : Set ℝ) : Prop :=
  ODE.IsSecondOrderLinearODESolOn (𝕜 := ℝ) (fun _ ↦ 1) (fun _ ↦ 0)
    (fun x ↦ ngkTrueCalF a c₂ q μ ω m₁ m₂ lam x) Rx T

/-- Definitional unfolding of `IsNGKXRadialODESolOn`. -/
theorem isNGKXRadialODESolOn_def (a c₂ q μ ω m₁ m₂ lam : ℝ) (Rx : ℝ → ℝ) (T : Set ℝ) :
    IsNGKXRadialODESolOn a c₂ q μ ω m₁ m₂ lam Rx T =
      ODE.IsSecondOrderLinearODESolOn (𝕜 := ℝ) (fun _ ↦ 1) (fun _ ↦ 0)
        (fun x ↦ ngkTrueCalF a c₂ q μ ω m₁ m₂ lam x) Rx T := by rfl

/-- Pointwise characterization of `IsNGKXRadialODESolOn`. -/
@[simp, grind =]
theorem isNGKXRadialODESolOn_iff (a c₂ q μ ω m₁ m₂ lam : ℝ) (Rx : ℝ → ℝ) (T : Set ℝ) :
    IsNGKXRadialODESolOn a c₂ q μ ω m₁ m₂ lam Rx T ↔
      ∀ x ∈ T, DifferentiableAt ℝ Rx x ∧ DifferentiableAt ℝ (deriv Rx) x ∧
        deriv (deriv Rx) x + ngkTrueCalF a c₂ q μ ω m₁ m₂ lam x * Rx x = 0 := by
  rw [isNGKXRadialODESolOn_def, ODE.isSecondOrderLinearODESolOn_iff]
  simp only [one_mul, zero_mul, add_zero]

/-- Domain monotonicity for `IsNGKXRadialODESolOn`. -/
theorem IsNGKXRadialODESolOn.mono {a c₂ q μ ω m₁ m₂ lam : ℝ} {Rx : ℝ → ℝ} {S T : Set ℝ}
    (h : IsNGKXRadialODESolOn a c₂ q μ ω m₁ m₂ lam Rx T) (hST : S ⊆ T) :
    IsNGKXRadialODESolOn a c₂ q μ ω m₁ m₂ lam Rx S :=
  ODE.IsSecondOrderLinearODESolOn.mono h hST

private lemma cosh_two_mul_eq (x : ℝ) : Real.cosh (2 * x) = 2 * Real.sinh x ^ 2 + 1 := by
  rw [two_mul, Real.cosh_add]
  have h1 := Real.cosh_sq_sub_sinh_sq x
  linear_combination h1

private lemma sinh_two_mul_eq (x : ℝ) : Real.sinh (2 * x) = 2 * Real.sinh x * Real.cosh x := by
  rw [two_mul, Real.sinh_add]
  ring

private lemma ngkRadialPotential_a_mul_sinh {a : ℝ} (ha : 0 < a) (c₂ q μ ω m₁ m₂ lam x : ℝ) :
    ngkRadialPotential a c₂ q μ ω m₁ m₂ (a * Real.sinh x) - lam =
      ngkTrueCalF a c₂ q μ ω m₁ m₂ lam x := by
  have hsqrt : Real.sqrt (a ^ 2 + (a * Real.sinh x) ^ 2) = a * Real.cosh x := by
    have h1 := Real.cosh_sq_sub_sinh_sq x
    have hsq : a ^ 2 + (a * Real.sinh x) ^ 2 = (a * Real.cosh x) ^ 2 := by
      linear_combination -a ^ 2 * h1
    rw [hsq, Real.sqrt_sq (mul_nonneg ha.le (Real.cosh_pos x).le)]
  rw [ngkRadialPotential_def, hsqrt, ngkH_a_mul_sinh ha, ngkTrueCalF_def, cosh_two_mul_eq,
    sinh_two_mul_eq]
  ring

private lemma radial_of_xRadial_deriv_eq {a c₂ q μ ω m₁ m₂ lam : ℝ} (ha : 0 < a)
    {R Rx : ℝ → ℝ}
    (hrel : ∀ x ∈ Set.Ioi (0 : ℝ), Rx x = R (a * Real.sinh x))
    (hR : ∀ r ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ R r ∧ DifferentiableAt ℝ (deriv R) r) :
    IsNGKXRadialODESolOn a c₂ q μ ω m₁ m₂ lam Rx (Set.Ioi 0) ↔
      IsNGKRadialODESolOn a c₂ q μ ω m₁ m₂ (lam : ℂ) (fun r ↦ (R r : ℂ)) (Set.Ioi 0) := by
  rw [isNGKRadialODESolOn_real_iff, isNGKXRadialODESolOn_iff, ODE.isSecondOrderLinearODESolOn_iff]
  have hmap : ∀ x ∈ Set.Ioi (0 : ℝ), a * Real.sinh x ∈ Set.Ioi (0 : ℝ) := fun x hx ↦
    mul_pos ha (Real.sinh_pos_iff.mpr hx)
  have hinv_map : ∀ r ∈ Set.Ioi (0 : ℝ), Real.arsinh (r / a) ∈ Set.Ioi (0 : ℝ) := fun r hr ↦
    Real.arsinh_pos_iff.mpr (div_pos hr ha)
  have hdr_eq : ∀ x ∈ Set.Ioi (0 : ℝ),
      deriv Rx x = a * Real.cosh x * deriv R (a * Real.sinh x) := fun x hx ↦ by
    have hev : Rx =ᶠ[𝓝 x] fun t ↦ R (a * Real.sinh t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact hrel t ht
    have hcomp : HasDerivAt (fun t ↦ R (a * Real.sinh t))
        (deriv R (a * Real.sinh x) * (a * Real.cosh x)) x :=
      (hR (a * Real.sinh x) (hmap x hx)).1.hasDerivAt.comp x
        ((Real.hasDerivAt_sinh x).const_mul a)
    rw [hev.deriv_eq, hcomp.deriv]
    ring
  have hd2_eq : ∀ x ∈ Set.Ioi (0 : ℝ),
      DifferentiableAt ℝ Rx x ∧ DifferentiableAt ℝ (deriv Rx) x ∧
        deriv (deriv Rx) x =
          (a * Real.cosh x) ^ 2 * deriv (deriv R) (a * Real.sinh x) +
            a * Real.sinh x * deriv R (a * Real.sinh x) := fun x hx ↦ by
    have hev1 : Rx =ᶠ[𝓝 x] fun t ↦ R (a * Real.sinh t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact hrel t ht
    have hd1 : DifferentiableAt ℝ Rx x :=
      ((hR _ (hmap x hx)).1.comp x
        ((Real.hasDerivAt_sinh x).const_mul a).differentiableAt).congr_of_eventuallyEq hev1
    have hev2 : deriv Rx =ᶠ[𝓝 x] fun t ↦ a * Real.cosh t * deriv R (a * Real.sinh t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact hdr_eq t ht
    have hd_cosh : HasDerivAt (fun t ↦ a * Real.cosh t) (a * Real.sinh x) x :=
      (Real.hasDerivAt_cosh x).const_mul a
    have hd_dR_raw := (hR (a * Real.sinh x) (hmap x hx)).2.hasDerivAt.comp x
      ((Real.hasDerivAt_sinh x).const_mul a)
    have hd_dR : HasDerivAt (fun t ↦ deriv R (a * Real.sinh t))
        (deriv (deriv R) (a * Real.sinh x) * (a * Real.cosh x)) x :=
      hd_dR_raw
    have hprod : HasDerivAt (fun t ↦ a * Real.cosh t * deriv R (a * Real.sinh t))
        (a * Real.sinh x * deriv R (a * Real.sinh x) +
          a * Real.cosh x * (deriv (deriv R) (a * Real.sinh x) * (a * Real.cosh x))) x :=
      hd_cosh.mul hd_dR
    have hd2 : DifferentiableAt ℝ (deriv Rx) x := hprod.differentiableAt.congr_of_eventuallyEq hev2
    refine ⟨hd1, hd2, ?_⟩
    rw [hev2.deriv_eq, hprod.deriv]
    ring
  constructor
  · intro hxSol r hr
    let x := Real.arsinh (r / a)
    have hx : x ∈ Set.Ioi (0 : ℝ) := hinv_map r hr
    have har : a * Real.sinh x = r := by
      dsimp only [x]
      rw [Real.sinh_arsinh, mul_div_cancel₀ _ ha.ne']
    obtain ⟨_, _, hode⟩ := hxSol x hx
    obtain ⟨_, _, hd2⟩ := hd2_eq x hx
    rw [hd2, hrel x hx, har, ← ngkRadialPotential_a_mul_sinh ha, har] at hode
    have hcosh_sq : (a * Real.cosh x) ^ 2 = a ^ 2 + r ^ 2 := by
      have hc := Real.cosh_sq_sub_sinh_sq x
      rw [← har]
      linear_combination a ^ 2 * hc
    have hpos : 0 < a ^ 2 + r ^ 2 := by positivity
    refine ⟨(hR r hr).1, (hR r hr).2, ?_⟩
    rw [hcosh_sq] at hode
    rw [one_mul]
    field_simp [hpos.ne']
    linear_combination hode
  · intro hrSol x hx
    obtain ⟨_, _, heq⟩ := hrSol (a * Real.sinh x) (hmap x hx)
    obtain ⟨hd1, hd2, hdd⟩ := hd2_eq x hx
    refine ⟨hd1, hd2, ?_⟩
    have hpos : 0 < a ^ 2 + (a * Real.sinh x) ^ 2 := by positivity
    have hcosh_sq : (a * Real.cosh x) ^ 2 = a ^ 2 + (a * Real.sinh x) ^ 2 := by
      have hc := Real.cosh_sq_sub_sinh_sq x
      linear_combination a ^ 2 * hc
    rw [one_mul] at heq
    have hmul := congrArg ((a ^ 2 + (a * Real.sinh x) ^ 2) * ·) heq
    rw [mul_zero] at hmul
    field_simp [hpos.ne'] at hmul
    rw [hdd, hrel x hx, ← ngkRadialPotential_a_mul_sinh ha, hcosh_sq]
    linear_combination hmul

/-- **Equivalence under `r = a * sinh x` (`yardimci`)**: for `a > 0`, a twice-differentiable
function `R` on `(0, ∞)` solves the NGK radial equation `IsNGKRadialODESolOn` on `(0, ∞)` if
and only if `Rx x := R (a * Real.sinh x)` solves `IsNGKXRadialODESolOn` on `(0, ∞)`. -/
theorem isNGKRadialODESolOn_iff_isNGKXRadialODESolOn {a c₂ q μ ω m₁ m₂ lam : ℝ} (ha : 0 < a)
    {R : ℝ → ℝ}
    (hR : ∀ r ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ R r ∧ DifferentiableAt ℝ (deriv R) r) :
    IsNGKRadialODESolOn a c₂ q μ ω m₁ m₂ (lam : ℂ) (fun r ↦ (R r : ℂ)) (Set.Ioi 0) ↔
      IsNGKXRadialODESolOn a c₂ q μ ω m₁ m₂ lam (fun x ↦ R (a * Real.sinh x)) (Set.Ioi 0) :=
  (radial_of_xRadial_deriv_eq ha (fun _ _ ↦ rfl) hR).symm

/-- **Pullback direction under `x = arsinh (r / a)`**: if `Rx` solves `IsNGKXRadialODESolOn` on
`(0, ∞)`, then `R r := Rx (Real.arsinh (r / a))` solves `IsNGKRadialODESolOn` on `(0, ∞)`. -/
theorem isNGKRadialODESolOn_of_isNGKXRadialODESolOn {a c₂ q μ ω m₁ m₂ lam : ℝ} (ha : 0 < a)
    {Rx : ℝ → ℝ} (hRx : IsNGKXRadialODESolOn a c₂ q μ ω m₁ m₂ lam Rx (Set.Ioi 0)) :
    IsNGKRadialODESolOn a c₂ q μ ω m₁ m₂ (lam : ℂ)
      (fun r ↦ (Rx (Real.arsinh (r / a)) : ℂ)) (Set.Ioi 0) := by
  have hRdiff : ∀ r ∈ Set.Ioi (0 : ℝ),
      DifferentiableAt ℝ (fun t ↦ Rx (Real.arsinh (t / a))) r ∧
        DifferentiableAt ℝ (deriv (fun t ↦ Rx (Real.arsinh (t / a)))) r := fun r hr ↦ by
    have hx : Real.arsinh (r / a) ∈ Set.Ioi (0 : ℝ) :=
      Real.arsinh_pos_iff.mpr (div_pos hr ha)
    have hsol := (isNGKXRadialODESolOn_iff _ _ _ _ _ _ _ _ _ _).mp hRx
    have hars : HasDerivAt (fun t ↦ Real.arsinh (t / a))
        ((Real.sqrt (1 + (r / a) ^ 2))⁻¹ * (1 / a)) r := by
      simpa [smul_eq_mul] using ((hasDerivAt_id' r).div_const a).arsinh
    have hd1 : DifferentiableAt ℝ (fun t ↦ Rx (Real.arsinh (t / a))) r :=
      (hsol (Real.arsinh (r / a)) hx).1.comp r hars.differentiableAt
    have hev : deriv (fun t ↦ Rx (Real.arsinh (t / a))) =ᶠ[𝓝 r]
        fun t ↦ deriv Rx (Real.arsinh (t / a)) *
          ((Real.sqrt (1 + (t / a) ^ 2))⁻¹ * (1 / a)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
      have hxt : Real.arsinh (t / a) ∈ Set.Ioi (0 : ℝ) :=
        Real.arsinh_pos_iff.mpr (div_pos ht ha)
      have hart : HasDerivAt (fun s ↦ Real.arsinh (s / a))
          ((Real.sqrt (1 + (t / a) ^ 2))⁻¹ * (1 / a)) t := by
        simpa [smul_eq_mul] using ((hasDerivAt_id' t).div_const a).arsinh
      exact ((hsol (Real.arsinh (t / a)) hxt).1.hasDerivAt.comp t hart).deriv
    have hsq_pos : 0 < 1 + (r / a) ^ 2 := by positivity
    have hpoly_d : DifferentiableAt ℝ (fun t ↦ 1 + (t / a) ^ 2) r :=
      (differentiableAt_const (1 : ℝ)).add ((differentiableAt_id.div_const a).pow 2)
    have hsq_d : DifferentiableAt ℝ
        (fun t ↦ (Real.sqrt (1 + (t / a) ^ 2))⁻¹ * (1 / a)) r :=
      ((hpoly_d.sqrt hsq_pos.ne').inv (Real.sqrt_pos.mpr hsq_pos).ne').mul_const _
    have hd_rx_raw := (hsol (Real.arsinh (r / a)) hx).2.1.comp r hars.differentiableAt
    have hd_rx : DifferentiableAt ℝ (fun t ↦ deriv Rx (Real.arsinh (t / a))) r := hd_rx_raw
    have hd_mul : DifferentiableAt ℝ (fun t ↦ deriv Rx (Real.arsinh (t / a)) *
        ((Real.sqrt (1 + (t / a) ^ 2))⁻¹ * (1 / a))) r :=
      hd_rx.mul hsq_d
    have hd2 : DifferentiableAt ℝ (deriv (fun t ↦ Rx (Real.arsinh (t / a)))) r :=
      hd_mul.congr_of_eventuallyEq hev
    exact ⟨hd1, hd2⟩
  refine (radial_of_xRadial_deriv_eq ha (fun x _ ↦ ?_) hRdiff).mp hRx
  rw [mul_div_cancel_left₀ _ ha.ne', Real.arsinh_sinh]

/-- **Source-erratum counterexample for the `L264` typos**: at intended-domain parameters
`(a, c₂, x) = (1, 1, 1)` where `H(1) = 2`, the printed formula `ngkPrintedCalF` differs strictly
from `ngkTrueCalF` both when `(q, μ, ω) = (0, 0, 1)` (catching the `(H(x))²` exponent typo for
`(H(x))³`) and when `(q, μ, ω) = (2, 0, 0)` (catching the dropped `H(x)` factor on
`(3/2) q² - μ²`). -/
theorem ngkPrintedCalF_ne_true_witness :
    ngkPrintedCalF 1 1 0 0 1 0 0 0 1 ≠ ngkTrueCalF 1 1 0 0 1 0 0 0 1 ∧
      ngkPrintedCalF 1 1 2 0 0 0 0 0 1 ≠ ngkTrueCalF 1 1 2 0 0 0 0 0 1 := by
  have hsinh : Real.sinh 2 ≠ 0 := Real.sinh_ne_zero.mpr two_ne_zero
  refine ⟨?_, ?_⟩
  · intro heq
    have hdiff : ngkPrintedCalF 1 1 0 0 1 0 0 0 1 - ngkTrueCalF 1 1 0 0 1 0 0 0 1 =
        -2 * Real.sinh 2 := by
      rw [ngkPrintedCalF_def, ngkTrueCalF_def, ngkTransformedH_def]
      norm_num
      ring
    rw [heq, sub_self] at hdiff
    exact hsinh (by linarith)
  · intro heq
    have hdiff : ngkPrintedCalF 1 1 2 0 0 0 0 0 1 - ngkTrueCalF 1 1 2 0 0 0 0 0 1 =
        -3 * Real.sinh 2 := by
      rw [ngkPrintedCalF_def, ngkTrueCalF_def, ngkTransformedH_def]
      norm_num
      ring
    rw [heq, sub_self] at hdiff
    exact hsinh (by linarith)

end RadialSinhTransform

/-! ### 2. Second Radial Coordinate Transformation `x = artanh u` (`inceleradial`, `defheund`) -/

section ArtanhTransform

/-- DDCH parameter `A₁ = (m₁² + m₂²) a² - λ` (`L301`). -/
def ngkDDCHA₁ (a m₁ m₂ lam : ℝ) : ℝ := (m₁ ^ 2 + m₂ ^ 2) * a ^ 2 - lam

/-- DDCH parameter `A₂ = -a² (3/2 q² + √6 q ω + ω² - μ²)` (`L302`). -/
noncomputable def ngkDDCHA₂ (a q μ ω : ℝ) : ℝ :=
  -a ^ 2 * ((3 / 2 : ℝ) * q ^ 2 + Real.sqrt 6 * q * ω + ω ^ 2 - μ ^ 2)

/-- DDCH parameter `A₃ = λ` (`L303`). -/
def ngkDDCHA₃ (lam : ℝ) : ℝ := lam

/-- DDCH parameter `A₄ = -a⁵ ω² c₂³` (`L304`). -/
def ngkDDCHA₄ (a c₂ ω : ℝ) : ℝ := -a ^ 5 * ω ^ 2 * c₂ ^ 3

/-- DDCH parameter `A₅ = -a⁴ ω c₂² (√6 q + 3 ω)` (`L305`). -/
noncomputable def ngkDDCHA₅ (a c₂ q ω : ℝ) : ℝ :=
  -a ^ 4 * ω * c₂ ^ 2 * (Real.sqrt 6 * q + 3 * ω)

/-- DDCH parameter `A₆ = -a³ c₂ (2 √6 q ω - μ² + 3/2 q² + 3 ω²)` (`L306`). -/
noncomputable def ngkDDCHA₆ (a c₂ q μ ω : ℝ) : ℝ :=
  -a ^ 3 * c₂ * (2 * Real.sqrt 6 * q * ω - μ ^ 2 + (3 / 2 : ℝ) * q ^ 2 + 3 * ω ^ 2)

/-- Definitional unfolding of `ngkDDCHA₁`. -/
theorem ngkDDCHA₁_def (a m₁ m₂ lam : ℝ) :
    ngkDDCHA₁ a m₁ m₂ lam = (m₁ ^ 2 + m₂ ^ 2) * a ^ 2 - lam := by rfl

/-- Definitional unfolding of `ngkDDCHA₂`. -/
theorem ngkDDCHA₂_def (a q μ ω : ℝ) :
    ngkDDCHA₂ a q μ ω =
      -a ^ 2 * ((3 / 2 : ℝ) * q ^ 2 + Real.sqrt 6 * q * ω + ω ^ 2 - μ ^ 2) := by rfl

/-- Definitional unfolding of `ngkDDCHA₃`. -/
theorem ngkDDCHA₃_def (lam : ℝ) : ngkDDCHA₃ lam = lam := by rfl

/-- Definitional unfolding of `ngkDDCHA₄`. -/
theorem ngkDDCHA₄_def (a c₂ ω : ℝ) : ngkDDCHA₄ a c₂ ω = -a ^ 5 * ω ^ 2 * c₂ ^ 3 := by rfl

/-- Definitional unfolding of `ngkDDCHA₅`. -/
theorem ngkDDCHA₅_def (a c₂ q ω : ℝ) :
    ngkDDCHA₅ a c₂ q ω = -a ^ 4 * ω * c₂ ^ 2 * (Real.sqrt 6 * q + 3 * ω) := by rfl

/-- Definitional unfolding of `ngkDDCHA₆`. -/
theorem ngkDDCHA₆_def (a c₂ q μ ω : ℝ) :
    ngkDDCHA₆ a c₂ q μ ω =
      -a ^ 3 * c₂ * (2 * Real.sqrt 6 * q * ω - μ ^ 2 + (3 / 2 : ℝ) * q ^ 2 + 3 * ω ^ 2) := by
  rfl

/-- At `c₂ = 0`, `ngkDDCHA₄ a 0 ω = 0`. -/
@[simp] theorem ngkDDCHA₄_zero_c₂ (a ω : ℝ) : ngkDDCHA₄ a 0 ω = 0 := by
  simp [ngkDDCHA₄_def]

/-- At `c₂ = 0`, `ngkDDCHA₅ a 0 q ω = 0`. -/
@[simp] theorem ngkDDCHA₅_zero_c₂ (a q ω : ℝ) : ngkDDCHA₅ a 0 q ω = 0 := by
  simp [ngkDDCHA₅_def]

/-- At `c₂ = 0`, `ngkDDCHA₆ a 0 q μ ω = 0`. -/
@[simp] theorem ngkDDCHA₆_zero_c₂ (a q μ ω : ℝ) : ngkDDCHA₆ a 0 q μ ω = 0 := by
  simp [ngkDDCHA₆_def]

/-- The literal `F₁(u)` polynomial printed in equation `L274`, containing `-√6 q ω` in place of
`+√6 q ω`. -/
noncomputable def ngkPrintedF1 (a q μ ω m₁ m₂ lam u : ℝ) : ℝ :=
  ((m₁ ^ 2 + m₂ ^ 2) * a ^ 2 - lam) * u ^ 2 -
    a ^ 2 * ((3 / 2 : ℝ) * q ^ 2 - Real.sqrt 6 * q * ω + ω ^ 2 - μ ^ 2) * u + lam

/-- Definitional unfolding of `ngkPrintedF1`. -/
theorem ngkPrintedF1_def (a q μ ω m₁ m₂ lam u : ℝ) :
    ngkPrintedF1 a q μ ω m₁ m₂ lam u =
      ((m₁ ^ 2 + m₂ ^ 2) * a ^ 2 - lam) * u ^ 2 -
        a ^ 2 * ((3 / 2 : ℝ) * q ^ 2 - Real.sqrt 6 * q * ω + ω ^ 2 - μ ^ 2) * u + lam := by rfl

/-- **Source-erratum counterexample for the `L274` sign typo**: at `(a, q, ω, μ, m₁, m₂, λ, u) =
(1, 1, 1, 0, 0, 0, 0, 1/2)`, `ngkPrintedF1` differs from the true polynomial
`A₁ u² + A₂ u + A₃` by `√6 ≠ 0`. -/
theorem ngkPrintedF1_ne_true_witness :
    ngkPrintedF1 1 1 0 1 0 0 0 (1 / 2) ≠
      ngkDDCHA₁ 1 0 0 0 * (1 / 2 : ℝ) ^ 2 + ngkDDCHA₂ 1 1 0 1 * (1 / 2 : ℝ) +
        ngkDDCHA₃ 0 := by
  rw [ngkPrintedF1_def, ngkDDCHA₁_def, ngkDDCHA₂_def, ngkDDCHA₃_def]
  intro heq
  have hsqrt : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  exact hsqrt (by linarith)

/-- Hyperbolic double-angle identities in `u = tanh x` (`x = artanh u` for `u ∈ (-1, 1)`). -/
private lemma cosh_and_sinh_two_mul_artanh {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.cosh (2 * Real.artanh u) = (1 + u ^ 2) / (1 - u ^ 2) ∧
      Real.sinh (2 * Real.artanh u) = 2 * u / (1 - u ^ 2) := by
  have h1u : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
  have hs := Real.sinh_artanh hu
  have hc := Real.cosh_artanh hu
  have hsq : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by nlinarith [hu.1, hu.2])
  have hsq_ne : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith [hu.1, hu.2])).ne'
  refine ⟨?_, ?_⟩
  · rw [cosh_two_mul_eq, hs]
    field_simp [h1u, hsq_ne]
    rw [hsq]
    ring
  · rw [sinh_two_mul_eq, hs, hc]
    field_simp [h1u, hsq_ne]
    rw [hsq]

/-- **Exact DDCH potential identity (`inceleradial`, `defheund`)**: for `u ∈ (-1, 1)`,
`-(1 - u²) * F(artanh u)` equals `(A₁ u² + A₂ u + A₃) + (A₄ (artanh u)³ + A₅ (artanh u)² +
A₆ (artanh u)) u`. -/
theorem neg_one_sub_sq_mul_ngkTrueCalF_artanh (a c₂ q μ ω m₁ m₂ lam : ℝ) {u : ℝ}
    (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    -(1 - u ^ 2) * ngkTrueCalF a c₂ q μ ω m₁ m₂ lam (Real.artanh u) =
      (ngkDDCHA₁ a m₁ m₂ lam * u ^ 2 + ngkDDCHA₂ a q μ ω * u + ngkDDCHA₃ lam) +
        (ngkDDCHA₄ a c₂ ω * (Real.artanh u) ^ 3 + ngkDDCHA₅ a c₂ q ω * (Real.artanh u) ^ 2 +
          ngkDDCHA₆ a c₂ q μ ω * Real.artanh u) * u := by
  obtain ⟨hc2, hs2⟩ := cosh_and_sinh_two_mul_artanh hu
  have h1u : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
  rw [ngkTrueCalF_def, ngkTransformedH_def, hc2, hs2, ngkDDCHA₁_def, ngkDDCHA₂_def,
    ngkDDCHA₃_def, ngkDDCHA₄_def, ngkDDCHA₅_def, ngkDDCHA₆_def]
  field_simp [h1u]
  ring

/-- Equivalence of the first-derivative rational prefactor between `inceleradial` (`L270`) and
`defheund` (`L291`) away from `u = ±1`. -/
theorem dch_alpha_zero_p1_eq {𝕜 : Type*} [Field 𝕜] {u : 𝕜} (hu1 : u ≠ 1) (hu2 : u ≠ -1) :
    (2 * u ^ 5 - 4 * u ^ 3 + 2 * u) / ((u - 1) ^ 3 * (u + 1) ^ 3) = 2 * u / (u ^ 2 - 1) := by
  have h1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have h2 : u + 1 ≠ 0 := fun h ↦ hu2 (eq_neg_of_add_eq_zero_left h)
  have hu21 : u ^ 2 - 1 ≠ 0 := by
    rw [show u ^ 2 - 1 = (u - 1) * (u + 1) by ring]
    exact mul_ne_zero h1 h2
  have hden : (u - 1) ^ 3 * (u + 1) ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 3 h1) (pow_ne_zero 3 h2)
  field_simp [hu21, hden]
  ring

private lemma xRadial_of_ddch_deriv_eq {a c₂ q μ ω m₁ m₂ lam : ℝ} {Rx Ru : ℝ → ℝ}
    (hrel : ∀ u ∈ Set.Ioo (0 : ℝ) 1, Ru u = Rx (Real.artanh u))
    (hRx : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ Rx x ∧ DifferentiableAt ℝ (deriv Rx) x) :
    IsDDCHODESolOn (ngkDDCHA₁ a m₁ m₂ lam) (ngkDDCHA₂ a q μ ω) (ngkDDCHA₃ lam)
        (ngkDDCHA₄ a c₂ ω) (ngkDDCHA₅ a c₂ q ω) (ngkDDCHA₆ a c₂ q μ ω) Ru (Set.Ioo 0 1) ↔
      IsNGKXRadialODESolOn a c₂ q μ ω m₁ m₂ lam Rx (Set.Ioi 0) := by
  rw [isDDCHODESolOn_iff, isNGKXRadialODESolOn_iff]
  have hmap : ∀ u ∈ Set.Ioo (0 : ℝ) 1, Real.artanh u ∈ Set.Ioi (0 : ℝ) := fun _ hu ↦
    Real.artanh_pos hu
  have hIoo11 : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ∈ Set.Ioo (-1 : ℝ) 1 := fun _ hu ↦
    ⟨by linarith [hu.1], hu.2⟩
  have hdr_eq : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      deriv Ru u = (1 - u ^ 2)⁻¹ * deriv Rx (Real.artanh u) := fun u hu ↦ by
    have hev : Ru =ᶠ[𝓝 u] fun v ↦ Rx (Real.artanh v) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
      exact hrel v hv
    have hcomp : HasDerivAt (fun v ↦ Rx (Real.artanh v))
        (deriv Rx (Real.artanh u) * (1 - u ^ 2)⁻¹) u :=
      (hRx _ (hmap u hu)).1.hasDerivAt.comp u (Real.hasDerivAt_artanh (hIoo11 u hu))
    rw [hev.deriv_eq, hcomp.deriv, mul_comm]
  have hd2_eq : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ Ru u ∧ DifferentiableAt ℝ (deriv Ru) u ∧
        deriv (deriv Ru) u =
          (1 - u ^ 2) ^ (-2 : ℤ) * deriv (deriv Rx) (Real.artanh u) +
            2 * u * (1 - u ^ 2) ^ (-2 : ℤ) * deriv Rx (Real.artanh u) := fun u hu ↦ by
    have hu11 : u ∈ Set.Ioo (-1 : ℝ) 1 := hIoo11 u hu
    have h1u : 1 - u ^ 2 ≠ 0 := by nlinarith [hu11.1, hu11.2]
    have hev1 : Ru =ᶠ[𝓝 u] fun v ↦ Rx (Real.artanh v) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
      exact hrel v hv
    have hd1 : DifferentiableAt ℝ Ru u :=
      ((hRx _ (hmap u hu)).1.comp u (Real.differentiableAt_artanh hu11)).congr_of_eventuallyEq hev1
    have hev2 : deriv Ru =ᶠ[𝓝 u] fun v ↦ (1 - v ^ 2)⁻¹ * deriv Rx (Real.artanh v) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
      exact hdr_eq v hv
    have hd_inv : HasDerivAt (fun v : ℝ ↦ (1 - v ^ 2)⁻¹) (2 * u / (1 - u ^ 2) ^ 2) u := by
      have hd_poly : HasDerivAt (fun v : ℝ ↦ 1 - v ^ 2) (-(2 * u)) u := by
        simpa using ((hasDerivAt_pow 2 u).const_sub (1 : ℝ))
      convert hd_poly.inv h1u using 1
      ring
    have hd_dRx : HasDerivAt (fun v ↦ deriv Rx (Real.artanh v))
        (deriv (deriv Rx) (Real.artanh u) * (1 - u ^ 2)⁻¹) u :=
      (hRx _ (hmap u hu)).2.hasDerivAt.comp u (Real.hasDerivAt_artanh hu11)
    have hprod : HasDerivAt (fun v ↦ (1 - v ^ 2)⁻¹ * deriv Rx (Real.artanh v))
        (2 * u / (1 - u ^ 2) ^ 2 * deriv Rx (Real.artanh u) +
          (1 - u ^ 2)⁻¹ * (deriv (deriv Rx) (Real.artanh u) * (1 - u ^ 2)⁻¹)) u :=
      hd_inv.mul hd_dRx
    have hd2 : DifferentiableAt ℝ (deriv Ru) u := hprod.differentiableAt.congr_of_eventuallyEq hev2
    refine ⟨hd1, hd2, ?_⟩
    rw [hev2.deriv_eq, hprod.deriv]
    rw [show (1 - u ^ 2) ^ (-2 : ℤ) = ((1 - u ^ 2) ^ 2)⁻¹ from zpow_neg (1 - u ^ 2) 2]
    field_simp [h1u]
    ring
  constructor
  · intro huSol x hx
    let u := Real.tanh x
    have hu : u ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by rw [← Real.tanh_zero]; exact Real.tanh_lt_tanh_iff.mpr hx, Real.tanh_lt_one x⟩
    have hu11 : u ∈ Set.Ioo (-1 : ℝ) 1 := hIoo11 u hu
    have h1u : 1 - u ^ 2 ≠ 0 := by nlinarith [hu11.1, hu11.2]
    obtain ⟨_, _, hode⟩ := huSol u hu
    obtain ⟨_, _, hd2⟩ := hd2_eq u hu
    have hart : Real.artanh u = x := Real.artanh_tanh x
    rw [hd2, hdr_eq u hu, hrel u hu, hart] at hode
    have hp0 := neg_one_sub_sq_mul_ngkTrueCalF_artanh a c₂ q μ ω m₁ m₂ lam hu11
    rw [hart] at hp0
    have hzpow : (1 - u ^ 2) ^ (-2 : ℤ) = ((1 - u ^ 2) ^ 2)⁻¹ := zpow_neg (1 - u ^ 2) 2
    rw [hzpow] at hode
    refine ⟨(hRx x hx).1, (hRx x hx).2, ?_⟩
    have hmul : ((1 - u ^ 2) ^ 2)⁻¹ *
        (deriv (deriv Rx) x + ngkTrueCalF a c₂ q μ ω m₁ m₂ lam x * Rx x) = 0 := by
      rw [← hode]
      have hfac : (u - 1) ^ 3 * (u + 1) ^ 3 = -(1 - u ^ 2) ^ 3 := by ring
      rw [hfac, ← hp0]
      field_simp [h1u]
      ring
    exact (mul_eq_zero.mp hmul).resolve_left (inv_ne_zero (pow_ne_zero 2 h1u))
  · intro hxSol u hu
    have hu11 : u ∈ Set.Ioo (-1 : ℝ) 1 := hIoo11 u hu
    have h1u : 1 - u ^ 2 ≠ 0 := by nlinarith [hu11.1, hu11.2]
    have hden : (u - 1) ^ 3 * (u + 1) ^ 3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 (by linarith [hu11.2])) (pow_ne_zero 3 (by linarith [hu11.1]))
    obtain ⟨hd1, hd2, hdd⟩ := hd2_eq u hu
    obtain ⟨_, _, heq⟩ := hxSol (Real.artanh u) (hmap u hu)
    refine ⟨hd1, hd2, ?_⟩
    have hp0 := neg_one_sub_sq_mul_ngkTrueCalF_artanh a c₂ q μ ω m₁ m₂ lam hu11
    have hzpow : (1 - u ^ 2) ^ (-2 : ℤ) = ((1 - u ^ 2) ^ 2)⁻¹ := zpow_neg (1 - u ^ 2) 2
    rw [hdd, hdr_eq u hu, hrel u hu, hzpow]
    have hfac : (u - 1) ^ 3 * (u + 1) ^ 3 = -(1 - u ^ 2) ^ 3 := by ring
    have hp1_eq : 2 * u ^ 5 - 4 * u ^ 3 + 2 * u = 2 * u * (1 - u ^ 2) ^ 2 := by ring
    rw [hfac, hp1_eq, ← hp0]
    field_simp [h1u, hden]
    linear_combination heq

/-- **Equivalence under `x = artanh u` (`inceleradial`, `defheund`)**: a twice-differentiable
function `Rx` on `(0, ∞)` solves `IsNGKXRadialODESolOn` on `(0, ∞)` if and only if
`u ↦ Rx (Real.artanh u)` solves `IsDDCHODESolOn` on `(0, 1)`. -/
theorem isNGKXRadialODESolOn_iff_isDDCHODESolOn {a c₂ q μ ω m₁ m₂ lam : ℝ} {Rx : ℝ → ℝ}
    (hRx : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ Rx x ∧ DifferentiableAt ℝ (deriv Rx) x) :
    IsNGKXRadialODESolOn a c₂ q μ ω m₁ m₂ lam Rx (Set.Ioi 0) ↔
      IsDDCHODESolOn (ngkDDCHA₁ a m₁ m₂ lam) (ngkDDCHA₂ a q μ ω) (ngkDDCHA₃ lam)
        (ngkDDCHA₄ a c₂ ω) (ngkDDCHA₅ a c₂ q ω) (ngkDDCHA₆ a c₂ q μ ω)
        (fun u ↦ Rx (Real.artanh u)) (Set.Ioo 0 1) :=
  (xRadial_of_ddch_deriv_eq (fun _ _ ↦ rfl) hRx).symm

/-- **Pullback direction under `u = tanh x`**: if `Ru` solves `IsDDCHODESolOn` on `(0, 1)`, then
`Rx x := Ru (Real.tanh x)` solves `IsNGKXRadialODESolOn` on `(0, ∞)`. -/
theorem isNGKXRadialODESolOn_of_isDDCHODESolOn {a c₂ q μ ω m₁ m₂ lam : ℝ} {Ru : ℝ → ℝ}
    (hRu : IsDDCHODESolOn (ngkDDCHA₁ a m₁ m₂ lam) (ngkDDCHA₂ a q μ ω) (ngkDDCHA₃ lam)
      (ngkDDCHA₄ a c₂ ω) (ngkDDCHA₅ a c₂ q ω) (ngkDDCHA₆ a c₂ q μ ω) Ru (Set.Ioo 0 1)) :
    IsNGKXRadialODESolOn a c₂ q μ ω m₁ m₂ lam (fun x ↦ Ru (Real.tanh x)) (Set.Ioi 0) := by
  have hsol := (isDDCHODESolOn_iff _ _ _ _ _ _ _ _).mp hRu
  have hRx : ∀ x ∈ Set.Ioi (0 : ℝ),
      DifferentiableAt ℝ (fun t ↦ Ru (Real.tanh t)) x ∧
        DifferentiableAt ℝ (deriv (fun t ↦ Ru (Real.tanh t))) x := fun x hx ↦ by
    have hu : Real.tanh x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by rw [← Real.tanh_zero]; exact Real.tanh_lt_tanh_iff.mpr hx, Real.tanh_lt_one x⟩
    have htanh := Real.hasDerivAt_tanh x
    have hd1 : DifferentiableAt ℝ (fun t ↦ Ru (Real.tanh t)) x :=
      (hsol _ hu).1.comp x htanh.differentiableAt
    have hev : deriv (fun t ↦ Ru (Real.tanh t)) =ᶠ[𝓝 x]
        fun t ↦ deriv Ru (Real.tanh t) * (1 / Real.cosh t ^ 2) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      have hut : Real.tanh t ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by rw [← Real.tanh_zero]; exact Real.tanh_lt_tanh_iff.mpr ht, Real.tanh_lt_one t⟩
      exact ((hsol _ hut).1.hasDerivAt.comp t (Real.hasDerivAt_tanh t)).deriv
    have hcosh_d : DifferentiableAt ℝ (fun t ↦ 1 / Real.cosh t ^ 2) x :=
      differentiableAt_const _ |>.div (Real.differentiableAt_cosh.pow 2)
        (pow_ne_zero 2 (Real.cosh_pos x).ne')
    have hd_mul : DifferentiableAt ℝ
        (fun t ↦ deriv Ru (Real.tanh t) * (1 / Real.cosh t ^ 2)) x :=
      ((hsol _ hu).2.1.comp x htanh.differentiableAt).mul hcosh_d
    have hd2 : DifferentiableAt ℝ (deriv (fun t ↦ Ru (Real.tanh t))) x :=
      hd_mul.congr_of_eventuallyEq hev
    exact ⟨hd1, hd2⟩
  refine (xRadial_of_ddch_deriv_eq (Ru := Ru) (fun u hu ↦ ?_) hRx).mp hRu
  rw [Real.tanh_artanh ⟨by linarith [hu.1], hu.2⟩]

/-- Composite radial coordinate map `r(u) = a * sinh (artanh u)`. -/
noncomputable def ngkRadialCoordOfU (a u : ℝ) : ℝ := a * Real.sinh (Real.artanh u)

/-- Definitional unfolding of `ngkRadialCoordOfU`. -/
theorem ngkRadialCoordOfU_def (a u : ℝ) :
    ngkRadialCoordOfU a u = a * Real.sinh (Real.artanh u) := by rfl

/-- On `u ∈ (-1, 1)`, `ngkRadialCoordOfU a u = a * u / √(1 - u²)`. -/
theorem ngkRadialCoordOfU_eq (a : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    ngkRadialCoordOfU a u = a * u / Real.sqrt (1 - u ^ 2) := by
  rw [ngkRadialCoordOfU_def, Real.sinh_artanh hu, mul_div_assoc']

/-- On `u ∈ (0, 1)` with `a > 0`, `0 < ngkRadialCoordOfU a u`. -/
theorem ngkRadialCoordOfU_pos {a : ℝ} (ha : 0 < a) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ngkRadialCoordOfU a u := by
  rw [ngkRadialCoordOfU_def]
  exact mul_pos ha (Real.sinh_pos_iff.mpr (Real.artanh_pos hu))

/-- **End-to-end radial NGK-to-DDCH equivalence (`radial` ↔ `defheund`)**: for `a > 0` and
twice-differentiable `R : ℝ → ℝ` on `(0, ∞)`, `R` solves the radial NGK equation on `(0, ∞)` if
and only if `u ↦ R (a * sinh (artanh u))` solves `IsDDCHODESolOn` on `(0, 1)`. -/
theorem isNGKRadialODESolOn_iff_isDDCHODESolOn {a c₂ q μ ω m₁ m₂ lam : ℝ} (ha : 0 < a)
    {R : ℝ → ℝ}
    (hR : ∀ r ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ R r ∧ DifferentiableAt ℝ (deriv R) r) :
    IsNGKRadialODESolOn a c₂ q μ ω m₁ m₂ (lam : ℂ) (fun r ↦ (R r : ℂ)) (Set.Ioi 0) ↔
      IsDDCHODESolOn (ngkDDCHA₁ a m₁ m₂ lam) (ngkDDCHA₂ a q μ ω) (ngkDDCHA₃ lam)
        (ngkDDCHA₄ a c₂ ω) (ngkDDCHA₅ a c₂ q ω) (ngkDDCHA₆ a c₂ q μ ω)
        (fun u ↦ R (ngkRadialCoordOfU a u)) (Set.Ioo 0 1) := by
  have hRx : ∀ x ∈ Set.Ioi (0 : ℝ),
      DifferentiableAt ℝ (fun t ↦ R (a * Real.sinh t)) x ∧
        DifferentiableAt ℝ (deriv (fun t ↦ R (a * Real.sinh t))) x := fun x hx ↦ by
    have hr : a * Real.sinh x ∈ Set.Ioi (0 : ℝ) := mul_pos ha (Real.sinh_pos_iff.mpr hx)
    have hs := (Real.hasDerivAt_sinh x).const_mul a
    have hd1 : DifferentiableAt ℝ (fun t ↦ R (a * Real.sinh t)) x :=
      (hR (a * Real.sinh x) hr).1.comp x hs.differentiableAt
    have hev : deriv (fun t ↦ R (a * Real.sinh t)) =ᶠ[𝓝 x]
        fun t ↦ a * Real.cosh t * deriv R (a * Real.sinh t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      have hrt : a * Real.sinh t ∈ Set.Ioi (0 : ℝ) := mul_pos ha (Real.sinh_pos_iff.mpr ht)
      exact (((hR (a * Real.sinh t) hrt).1.hasDerivAt.comp t
        ((Real.hasDerivAt_sinh t).const_mul a)).deriv.trans (mul_comm _ _))
    have hc_d : DifferentiableAt ℝ (fun t ↦ a * Real.cosh t) x :=
      Real.differentiableAt_cosh.const_mul a
    have hd_r_raw := (hR (a * Real.sinh x) hr).2.comp x hs.differentiableAt
    have hd_r : DifferentiableAt ℝ (fun t ↦ deriv R (a * Real.sinh t)) x := hd_r_raw
    have hd_mul : DifferentiableAt ℝ (fun t ↦ a * Real.cosh t * deriv R (a * Real.sinh t)) x :=
      hc_d.mul hd_r
    have hd2 : DifferentiableAt ℝ (deriv (fun t ↦ R (a * Real.sinh t))) x :=
      hd_mul.congr_of_eventuallyEq hev
    exact ⟨hd1, hd2⟩
  exact (isNGKRadialODESolOn_iff_isNGKXRadialODESolOn ha hR).trans
    (isNGKXRadialODESolOn_iff_isDDCHODESolOn hRx)

/-- **End-to-end pullback from DDCH to NGK radial**: if `Ru : ℝ → ℝ` solves `IsDDCHODESolOn` on
`(0, 1)`, then `r ↦ Ru (r / √(a² + r²))` solves `IsNGKRadialODESolOn` on `(0, ∞)`. -/
theorem isNGKRadialODESolOn_of_isDDCHODESolOn {a c₂ q μ ω m₁ m₂ lam : ℝ} (ha : 0 < a)
    {Ru : ℝ → ℝ}
    (hRu : IsDDCHODESolOn (ngkDDCHA₁ a m₁ m₂ lam) (ngkDDCHA₂ a q μ ω) (ngkDDCHA₃ lam)
      (ngkDDCHA₄ a c₂ ω) (ngkDDCHA₅ a c₂ q ω) (ngkDDCHA₆ a c₂ q μ ω) Ru (Set.Ioo 0 1)) :
    IsNGKRadialODESolOn a c₂ q μ ω m₁ m₂ (lam : ℂ)
      (fun r ↦ (Ru (r / Real.sqrt (a ^ 2 + r ^ 2)) : ℂ)) (Set.Ioi 0) := by
  have hrad :=
    isNGKRadialODESolOn_of_isNGKXRadialODESolOn ha (isNGKXRadialODESolOn_of_isDDCHODESolOn hRu)
  rw [isNGKRadialODESolOn_iff] at hrad ⊢
  intro r hr
  have heq : (fun t : ℝ ↦ (Ru (Real.tanh (Real.arsinh (t / a))) : ℂ)) =ᶠ[𝓝 r]
      fun t ↦ (Ru (t / Real.sqrt (a ^ 2 + t ^ 2)) : ℂ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
    have hsq : Real.sqrt (1 + (t / a) ^ 2) = Real.sqrt (a ^ 2 + t ^ 2) / a := by
      have h1 : 1 + (t / a) ^ 2 = (a ^ 2 + t ^ 2) / a ^ 2 := by field_simp [ha.ne']
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
    have htanh : Real.tanh (Real.arsinh (t / a)) = t / Real.sqrt (a ^ 2 + t ^ 2) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_arsinh, Real.cosh_arsinh, hsq]
      field_simp [ha.ne', (Real.sqrt_pos.mpr (by positivity : 0 < a ^ 2 + t ^ 2)).ne']
    rw [htanh]
  obtain ⟨hd1, hd2, heqn⟩ := hrad r hr
  have hd_ev := heq.deriv
  exact ⟨hd1.congr_of_eventuallyEq heq.symm, hd2.congr_of_eventuallyEq hd_ev.symm, by
    rw [← hd_ev.deriv_eq, ← heq.deriv_eq, ← heq.eq_of_nhds]; exact heqn⟩

/-- **`c₂ = 0` reduction to DCH (`L97`, `L182`, `L281-287`, `L310`)**: in the limit `c₂ = 0`, the
radial NGK equation on `(0, ∞)` is equivalent to `IsDCHODESolOn` on `(0, 1)` with `α = 0`,
`β = (m₁² + m₂²) a² - λ`, `γ = -a² (3/2 q² + √6 q ω + ω² - μ²)`, and `δ = λ`. -/
theorem isNGKRadialODESolOn_zero_c₂_iff_isDCHODESolOn {a q μ ω m₁ m₂ lam : ℝ} (ha : 0 < a)
    {R : ℝ → ℝ}
    (hR : ∀ r ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ R r ∧ DifferentiableAt ℝ (deriv R) r) :
    IsNGKRadialODESolOn a 0 q μ ω m₁ m₂ (lam : ℂ) (fun r ↦ (R r : ℂ)) (Set.Ioi 0) ↔
      IsDCHODESolOn (0 : ℝ) (ngkDDCHA₁ a m₁ m₂ lam) (ngkDDCHA₂ a q μ ω) (ngkDDCHA₃ lam)
        (fun u ↦ R (ngkRadialCoordOfU a u)) (Set.Ioo 0 1) := by
  rw [isNGKRadialODESolOn_iff_isDDCHODESolOn ha hR, ngkDDCHA₄_zero_c₂, ngkDDCHA₅_zero_c₂,
    ngkDDCHA₆_zero_c₂, isDDCHODESolOn_of_A4_A5_A6_eq_zero_iff]

end ArtanhTransform

end Papers.arxiv_2405_16986
