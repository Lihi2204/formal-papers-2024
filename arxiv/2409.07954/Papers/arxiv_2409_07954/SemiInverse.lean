module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Grinfeld, Robin
   J. Knops, Marshall Slemrod, "On singular behaviour in a plane linear elastostatics problem",
   arXiv:2409.07954, https://arxiv.org/abs/2409.07954, DOI:
   https://doi.org/10.1177/10812865241305565. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.DSlope
public import Papers.arxiv_2409_07954.DisplacementField

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real Airy Stress Potential, Nonhomogeneous Lamé Parameters, and Strong Ellipticity

This module formalizes in Lean under standard Lean axioms the real semi-inverse elastostatic
construction on the open right half-plane and cusped lens region: the real Airy stress potential
obtained from the imaginary part of the complex Wirtinger solution, its Cartesian and polar stress
components, the smooth real-analytic continuation of the nonhomogeneous Lamé parameters across the
horizontal axis, exact satisfaction of Hooke's constitutive law and the inhomogeneous Navier
equilibrium equations, and the sharp strong-ellipticity dichotomy between `k = 0` and large
positive `k`.

## Main declarations

* `Papers.arxiv_2409_07954.realAiryChi`: the real Airy stress potential
  `2 (x₁² + x₂² - k) arctan(x₂ / x₁) = 2 (r² - k) θ`, bridged on `{x | 0 < x₁}` to
  `complexAiryChi k` via `complexAiryChi_equivRealProd_eq`,
  `complexAiryChi_equivRealProd_eq_mul_I`, and `realAiryChi_eq_im_complexAiryChi`.
* `Papers.arxiv_2409_07954.airyStress_realAiryChi_zero_zero`,
  `Papers.arxiv_2409_07954.airyStress_realAiryChi_one_one`,
  `Papers.arxiv_2409_07954.airyStress_realAiryChi_zero_one`,
  `Papers.arxiv_2409_07954.contDiffOn_airyStress_realAiryChi`,
  `Papers.arxiv_2409_07954.isInEquilibrium_airyStress_realAiryChi`,
  `Papers.arxiv_2409_07954.airy_pde_realAiryChi`:
  Cartesian and polar Airy stress evaluations, `C^n` smoothness on `{x | 0 < x₁}`, zero-body-force
  equilibrium, and real `Λ`-compatibility.
* `Papers.arxiv_2409_07954.semiInverseMu`, `Papers.arxiv_2409_07954.semiInverseLambda`,
  `Papers.arxiv_2409_07954.isotropicDisplacementStress_semiInverse_eq_airyStress`,
  `Papers.arxiv_2409_07954.isInEquilibrium_semiInverse_adDisplacement`,
  `Papers.arxiv_2409_07954.navierOperator_semiInverse_adDisplacement`:
  smooth nonhomogeneous Lamé parameters built via `dslope Real.arctan 0`, polar and circle
  representations, `C^n` smoothness on `{x | 0 < x₁}`, uniform boundedness on `lensRegion c₂ c₁`
  and `omegaDomain R`, and exact satisfaction of Hooke's law and the inhomogeneous Navier PDEs
  across the entire open right half-plane (including `x₂ = 0` and `x₁ = ±x₂`).
* `Papers.arxiv_2409_07954.semiInverseLambda_zero_add_two_mu_nonpos`,
  `Papers.arxiv_2409_07954.semiInverseLambda_zero_add_two_mu_lt_zero_iff`,
  `Papers.arxiv_2409_07954.not_isStronglyEllipticAt_semiInverse_zero`,
  `Papers.arxiv_2409_07954.isStronglyEllipticOn_semiInverse_lensRegion`,
  `Papers.arxiv_2409_07954.isStronglyEllipticOn_semiInverse_omegaDomain`,
  `Papers.arxiv_2409_07954.semiInverse_bvp_solution_omegaDomain`:
  everywhere failure of strong ellipticity at `k = 0`, explicit threshold `k ≥ 4 c₁²` (`k ≥ 4 R²`)
  ensuring `λ + 2 μ > 0` and strong ellipticity on the cusped lens, compressibility `ν ≠ 1 / 2`,
  and the complete displacement boundary-value problem summary with ambiguous origin limits.

## Source correspondence

* Section 5 (`\label{asf}`, lines 694–763 of `main.tex` in `arXiv:2409.07954v1`):
  polar Airy potential `(5.9)` (`\eqref{airypol}`), polar stress components `(5.10)`–`(5.12)`
  (`\eqref{str11}`–`\eqref{str12}`), nonhomogeneous Lamé parameters `(5.16)`–`(5.17)`
  (`\eqref{muexp}`–`\eqref{lambexp}`), longitudinal modulus `(5.18)` (`\eqref{lambmugen}`), `k = 0`
  analysis `(5.19)` (`\eqref{neglam}`), circle identities `(5.20)` (`\eqref{kexpr}`), strong
  ellipticity for large `k > 0` `(5.21)` (`\eqref{poslam}`), and Remark 5.2 (lines 758–760).

## Formalization Notes

* Purely imaginary factor `2 i` in `(5.9)` (`\eqref{airypol}`, `main.tex` line 697) versus the real
  stress components `(5.10)`–`(5.12)` (`\eqref{str11}`–`\eqref{str12}`, lines 702–707): on the
  right half-plane `{0 < x₁}`, the complex logarithmic potential
  `complexAiryChi k (x₁ + i x₂) = (r² - k) (2 i θ)` has zero real part, and at the interior lens
  point `(1 + R, 0) ∈ omegaDomain R` (`1 < R`, `0 ≤ k`) its literal mixed real partial derivative
  `χ_{,12}` has nonzero imaginary part (`complexAiryChi_mixed_fderiv_notMem_ofReal_omegaDomain`).
  Dividing by `i` (taking the imaginary part `realAiryChi k = Im (complexAiryChi k)`) yields the
  real potential `2 (r² - k) θ` whose Airy stress tensor reproduces `(5.10)`–`(5.12)`.
* Horizontal-axis vanishing in `(5.19)` (`\eqref{neglam}`, `main.tex` lines 728–734): for `k = 0`,
  the paper writes `λ + 2 μ < 0` on `-π / 2 ≤ θ < π / 2` by citing `sin θ < θ` (which holds for
  `θ > 0`, whereas `θ < sin θ` for `θ < 0` and `sin 0 = 0`). Along the horizontal symmetry axis
  `x₂ = 0` (`θ = 0`) inside `omegaDomain R` — for example at `(1 + R, 0) ∈ omegaDomain R` — the
  continuous extension satisfies `λ + 2 μ = 0` rather than `< 0`
  (`semiInverseLambda_zero_add_two_mu_midOmegaPoint`). On `{x | 0 < x₁}`, the sharp inequality is
  `λ + 2 μ ≤ 0`, with `λ + 2 μ < 0 ↔ x₂ ≠ 0` and `λ + 2 μ = 0 ↔ x₂ = 0`; strong ellipticity
  `μ (λ + 2 μ) > 0` nevertheless fails at every point of `{x | 0 < x₁}`
  (`not_isStronglyEllipticAt_semiInverse_zero`).
-/

public section
noncomputable section

open Filter Set
open scoped Real Topology ContDiff

namespace Papers.arxiv_2409_07954

/-! ### 1. Real Airy Stress Potential and Bridge to the Complex Wirtinger Solution -/

/-- Real Airy stress potential `χ(x₁, x₂) = 2 (x₁² + x₂² - k) θ` on `ℝ × ℝ`, where
`θ = polarAngle x = arctan(x₂ / x₁)`. -/
def realAiryChi (k : ℝ) (x : ℝ × ℝ) : ℝ :=
  2 * (x.1 ^ 2 + x.2 ^ 2 - k) * polarAngle x

theorem realAiryChi_def (k : ℝ) (x : ℝ × ℝ) :
    realAiryChi k x = 2 * (x.1 ^ 2 + x.2 ^ 2 - k) * polarAngle x := by rfl

private theorem polarRadius_sq (x : ℝ × ℝ) : polarRadius x ^ 2 = x.1 ^ 2 + x.2 ^ 2 := by
  rw [polarRadius_def]
  exact Real.sq_sqrt (by positivity)

private theorem isOpen_rightHalfPlane : IsOpen {x : ℝ × ℝ | 0 < x.1} :=
  isOpen_lt continuous_const continuous_fst

/-- Along the horizontal axis `x₂ = 0`, `polarAngle (x₁, 0) = 0`. -/
@[simp, grind =] theorem polarAngle_snd_zero (x₁ : ℝ) : polarAngle (x₁, 0) = 0 := by
  rw [polarAngle_def]
  simp

/-- Along the horizontal axis `x₂ = 0`, the real Airy potential vanishes identically. -/
@[simp, grind =] theorem realAiryChi_snd_zero (k x₁ : ℝ) : realAiryChi k (x₁, 0) = 0 := by
  rw [realAiryChi_def, polarAngle_snd_zero, mul_zero]

/-- Odd reflection symmetry of `realAiryChi k` across the horizontal axis. -/
theorem realAiryChi_neg_snd (k : ℝ) (x : ℝ × ℝ) :
    realAiryChi k (x.1, -x.2) = -realAiryChi k x := by
  simp only [realAiryChi_def, polarAngle_def, neg_sq, neg_div, Real.arctan_neg]
  ring

/-- Polar coordinate form `realAiryChi k x = 2 (r² - k) θ` valid for every `x : ℝ × ℝ`. -/
theorem realAiryChi_eq_polar (k : ℝ) (x : ℝ × ℝ) :
    realAiryChi k x = 2 * (polarRadius x ^ 2 - k) * polarAngle x := by
  rw [realAiryChi_def, polarRadius_sq]

private theorem norm_sq_equivRealProd_symm (x : ℝ × ℝ) :
    ‖Complex.equivRealProd.symm x‖ ^ 2 = polarRadius x ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, polarRadius_sq]
  simp [sq]

/-- On the open right half-plane `0 < x₁`, evaluating `complexAiryChi k` at `x₁ + i x₂` yields the
purely imaginary polar expression `(r² - k) (2 i θ)`. -/
theorem complexAiryChi_equivRealProd_eq (k : ℝ) {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    complexAiryChi k (Complex.equivRealProd.symm x) =
      (polarRadius x ^ 2 - k) * (2 * Complex.I * polarAngle x) := by
  have hz : 0 < (Complex.equivRealProd.symm x).re := by simpa using hx₁
  rw [complexAiryChi_eq_two_I_arg k hz, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    norm_sq_equivRealProd_symm, ← polarAngle_eq_arg hx₁]

/-- On the open right half-plane `0 < x₁`, `complexAiryChi k (x₁ + i x₂) = realAiryChi k x * i`. -/
theorem complexAiryChi_equivRealProd_eq_mul_I (k : ℝ) {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    complexAiryChi k (Complex.equivRealProd.symm x) = (realAiryChi k x : ℂ) * Complex.I := by
  rw [complexAiryChi_equivRealProd_eq k hx₁, realAiryChi_eq_polar]
  push_cast
  ring

/-- On the open right half-plane `0 < x₁`, `realAiryChi k x` is the imaginary part of
`complexAiryChi k (x₁ + i x₂)`. -/
theorem realAiryChi_eq_im_complexAiryChi (k : ℝ) {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    realAiryChi k x = (complexAiryChi k (Complex.equivRealProd.symm x)).im := by
  rw [complexAiryChi_equivRealProd_eq_mul_I k hx₁, Complex.mul_I_im, Complex.ofReal_re]

/-- On the open right half-plane `0 < x₁`, `complexAiryChi k (x₁ + i x₂)` has zero real part. -/
theorem complexAiryChi_equivRealProd_re_eq_zero (k : ℝ) {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    (complexAiryChi k (Complex.equivRealProd.symm x)).re = 0 :=
  complexAiryChi_re_eq_zero k (by simpa using hx₁)

/-- For `0 < c₂ < c₁`, the horizontal-axis midpoint `(c₂ + c₁, 0)` lies in `lensRegion c₂ c₁`. -/
theorem add_zero_mem_lensRegion {c₂ c₁ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    (c₂ + c₁, (0 : ℝ)) ∈ lensRegion c₂ c₁ := by
  refine (mem_lensRegion_iff_circleParam hc₂ hc).mpr ?_
  have hsum : 0 < c₂ + c₁ := by linarith
  have hparam : circleParam (c₂ + c₁, (0 : ℝ)) = (c₂ + c₁) / 2 := by
    rw [circleParam_def]
    dsimp only
    field_simp
    ring
  rw [hparam]
  exact ⟨hsum, by linarith, by linarith⟩

/-- For `1 < R`, the horizontal-axis point `(1 + R, 0)` lies in `omegaDomain R`. -/
theorem one_add_zero_mem_omegaDomain {R : ℝ} (hR : 1 < R) :
    (1 + R, (0 : ℝ)) ∈ omegaDomain R :=
  add_zero_mem_lensRegion zero_lt_one hR

/-- Concrete interior counterexample on `omegaDomain R` (`1 < R`, `0 ≤ k`) showing that
`complexAiryChi k` is purely imaginary and its literal mixed real partial derivative `χ_{,12}` at
`(1 + R, 0) ∈ omegaDomain R` is purely imaginary with strictly positive imaginary part, hence not a
real number. -/
theorem complexAiryChi_mixed_fderiv_notMem_ofReal_omegaDomain {R k : ℝ} (hR : 1 < R)
    (hk : 0 ≤ k) :
    (1 + R, (0 : ℝ)) ∈ omegaDomain R ∧
      (complexAiryChi k (Complex.equivRealProd.symm (1 + R, (0 : ℝ)))).re = 0 ∧
      (fderiv ℝ (fun w ↦ fderiv ℝ (complexAiryChi k) w 1)
          (Complex.equivRealProd.symm (1 + R, (0 : ℝ))) Complex.I).im =
        2 * ((1 + R) ^ 2 + k) / (1 + R) ^ 2 ∧
      (fderiv ℝ (fun w ↦ fderiv ℝ (complexAiryChi k) w 1)
          (Complex.equivRealProd.symm (1 + R, (0 : ℝ))) Complex.I).im ≠ 0 ∧
      fderiv ℝ (fun w ↦ fderiv ℝ (complexAiryChi k) w 1)
          (Complex.equivRealProd.symm (1 + R, (0 : ℝ))) Complex.I ∉ Set.range Complex.ofReal := by
  let x : ℝ × ℝ := (1 + R, 0)
  let z : ℂ := Complex.equivRealProd.symm x
  have hx₁ : 0 < x.1 := by dsimp [x]; linarith
  have hz_eq : z = ((1 + R : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [z, x]
  have hz_re : 0 < z.re := by simpa [z] using hx₁
  have hz_open : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hcd : ContDiffAt ℝ 2 (complexAiryChi k) z :=
    (contDiffOn_complexAiryChi k 2).contDiffAt (hz_open.mem_nhds hz_re)
  have hz_ne : z ≠ 0 := by
    rw [hz_eq, ne_eq, Complex.ofReal_eq_zero]
    linarith
  have hz_sq_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz_ne
  have hconj : starRingEnd ℂ z = z := by simp [hz_eq]
  have hzz : delZZ (complexAiryChi k) z = airySourceJ k z / z ^ 2 := by
    rw [eq_div_iff hz_sq_ne, mul_comm]
    exact mul_sq_delZZ_complexAiryChi k hz_re
  have hzb : delZBarZBar (complexAiryChi k) z = -airySourceJ k z / z ^ 2 := by
    have h := neg_conj_sq_delZBarZBar_complexAiryChi k hz_re
    rw [hconj] at h
    rw [eq_div_iff hz_sq_ne]
    linear_combination -h
  have hmix : fderiv ℝ (fun w ↦ fderiv ℝ (complexAiryChi k) w 1) z Complex.I =
      (((2 * ((1 + R) ^ 2 + k) / (1 + R) ^ 2 : ℝ) : ℂ) * Complex.I) := by
    rw [fderiv_one_I_eq_I_mul_delZZ_sub_delZBarZBar hcd, hzz, hzb, airySourceJ_def, hconj, hz_eq]
    push_cast
    field_simp [show (1 + R : ℂ) ≠ 0 by exact_mod_cast hx₁.ne']
    ring
  have him : (fderiv ℝ (fun w ↦ fderiv ℝ (complexAiryChi k) w 1) z Complex.I).im =
      2 * ((1 + R) ^ 2 + k) / (1 + R) ^ 2 := by
    rw [hmix, Complex.mul_I_im, Complex.ofReal_re]
  have him_pos : 0 < 2 * ((1 + R) ^ 2 + k) / (1 + R) ^ 2 := by
    have h1R : 0 < 1 + R := by linarith
    positivity
  refine ⟨one_add_zero_mem_omegaDomain hR, complexAiryChi_equivRealProd_re_eq_zero k hx₁,
    him, by rw [him]; exact him_pos.ne', ?_⟩
  rintro ⟨r, hr⟩
  have h0 : (fderiv ℝ (fun w ↦ fderiv ℝ (complexAiryChi k) w 1) z Complex.I).im = 0 := by
    rw [← hr, Complex.ofReal_im]
  linarith [him, him_pos, h0]

/-! ### 2. Smoothness, Partial Derivatives, Airy Stress, Equilibrium, and Compatibility -/

private theorem contDiffOn_polarAngle_ne_zero {n : ℕ∞ω} :
    ContDiffOn ℝ n polarAngle {x : ℝ × ℝ | x.1 ≠ 0} := by
  have hfun : polarAngle = fun x : ℝ × ℝ ↦ Real.arctan (x.2 / x.1) := funext polarAngle_def
  rw [hfun]
  exact Real.contDiff_arctan.comp_contDiffOn
    (contDiffOn_snd.div contDiffOn_fst fun _ hx ↦ hx)

/-- Smoothness (`C^n`, including real analyticity `n = ω`) of `polarAngle` on `{x | 0 < x₁}`. -/
theorem contDiffOn_polarAngle {n : ℕ∞ω} :
    ContDiffOn ℝ n polarAngle {x : ℝ × ℝ | 0 < x.1} :=
  contDiffOn_polarAngle_ne_zero.mono fun _ hx ↦ hx.ne'

private theorem contDiffOn_realAiryChi_ne_zero (k : ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (realAiryChi k) {x : ℝ × ℝ | x.1 ≠ 0} := by
  have hpoly : ContDiffOn ℝ n (fun x : ℝ × ℝ ↦ 2 * (x.1 ^ 2 + x.2 ^ 2 - k))
      {x : ℝ × ℝ | x.1 ≠ 0} :=
    contDiffOn_const.mul (((contDiffOn_fst.pow 2).add (contDiffOn_snd.pow 2)).sub contDiffOn_const)
  exact hpoly.mul contDiffOn_polarAngle_ne_zero

/-- Smoothness (`C^n`, including `n = ∞` and `n = ω`) of `realAiryChi k` on `{x | 0 < x₁}`. -/
theorem contDiffOn_realAiryChi (k : ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (realAiryChi k) {x : ℝ × ℝ | 0 < x.1} :=
  (contDiffOn_realAiryChi_ne_zero k).mono fun _ hx ↦ hx.ne'

/-- Smoothness (`C^n`) of `realAiryChi k` on `lensRegion c₂ c₁` (`0 < c₂ < c₁`). -/
theorem contDiffOn_realAiryChi_lensRegion (k : ℝ) {n : ℕ∞ω} {c₂ c₁ : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    ContDiffOn ℝ n (realAiryChi k) (lensRegion c₂ c₁) :=
  (contDiffOn_realAiryChi k).mono fun _ hx ↦ fst_pos_of_mem_lensRegion hc₂ hc hx

/-- Smoothness (`C^n`) of `realAiryChi k` on `omegaDomain R` (`1 < R`). -/
theorem contDiffOn_realAiryChi_omegaDomain (k : ℝ) {n : ℕ∞ω} {R : ℝ} (hR : 1 < R) :
    ContDiffOn ℝ n (realAiryChi k) (omegaDomain R) :=
  contDiffOn_realAiryChi_lensRegion k zero_lt_one hR

/-- Pointwise `C^n` germ smoothness of `realAiryChi k` at any point with `0 < x₁`. -/
theorem contDiffAt_realAiryChi (k : ℝ) {n : ℕ∞ω} {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    ContDiffAt ℝ n (realAiryChi k) x :=
  (contDiffOn_realAiryChi k).contDiffAt (isOpen_rightHalfPlane.mem_nhds hx₁)

private theorem differentiableAt_polarAngle {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    DifferentiableAt ℝ polarAngle x :=
  ((contDiffOn_polarAngle_ne_zero (n := 1)).contDiffAt
    ((isOpen_ne.preimage continuous_fst).mem_nhds hx₁)).differentiableAt one_ne_zero

private theorem partialDeriv_zero_polarAngle {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    partialDeriv 0 polarAngle x = -x.2 / (x.1 ^ 2 + x.2 ^ 2) := by
  have hfun : polarAngle = Real.arctan ∘ fun y : ℝ × ℝ ↦ y.2 / y.1 := funext polarAngle_def
  have hq : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.2 / y.1) x :=
    ((contDiff_snd.contDiffAt (n := 1)).div (contDiff_fst.contDiffAt (n := 1)) hx₁).differentiableAt
      one_ne_zero
  have hr2 : x.1 ^ 2 + x.2 ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx₁) (sq_nonneg x.2)).ne'
  rw [hfun, partialDeriv_comp_real (Real.differentiableAt_arctan _) hq 0,
    partialDeriv_div differentiable_snd.differentiableAt differentiable_fst.differentiableAt hx₁ 0,
    partialDeriv_zero_snd, partialDeriv_zero_fst, Real.deriv_arctan]
  simp only [smul_eq_mul]
  field_simp [hx₁, hr2]
  ring

private theorem partialDeriv_one_polarAngle {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    partialDeriv 1 polarAngle x = x.1 / (x.1 ^ 2 + x.2 ^ 2) := by
  have hfun : polarAngle = Real.arctan ∘ fun y : ℝ × ℝ ↦ y.2 / y.1 := funext polarAngle_def
  have hq : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.2 / y.1) x :=
    ((contDiff_snd.contDiffAt (n := 1)).div (contDiff_fst.contDiffAt (n := 1)) hx₁).differentiableAt
      one_ne_zero
  have hr2 : x.1 ^ 2 + x.2 ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx₁) (sq_nonneg x.2)).ne'
  rw [hfun, partialDeriv_comp_real (Real.differentiableAt_arctan _) hq 1,
    partialDeriv_div differentiable_snd.differentiableAt differentiable_fst.differentiableAt hx₁ 1,
    partialDeriv_one_snd, partialDeriv_one_fst, Real.deriv_arctan]
  simp only [smul_eq_mul]
  field_simp [hx₁, hr2]
  ring

private theorem partialDeriv_zero_normSq (x : ℝ × ℝ) :
    partialDeriv 0 (fun y : ℝ × ℝ ↦ y.1 ^ 2 + y.2 ^ 2) x = 2 * x.1 := by
  rw [partialDeriv_add (differentiable_fst.differentiableAt.fun_pow 2)
      (differentiable_snd.differentiableAt.fun_pow 2) 0,
    partialDeriv_pow differentiable_fst.differentiableAt 2 0,
    partialDeriv_pow differentiable_snd.differentiableAt 2 0,
    partialDeriv_zero_fst, partialDeriv_zero_snd]
  ring

private theorem partialDeriv_one_normSq (x : ℝ × ℝ) :
    partialDeriv 1 (fun y : ℝ × ℝ ↦ y.1 ^ 2 + y.2 ^ 2) x = 2 * x.2 := by
  rw [partialDeriv_add (differentiable_fst.differentiableAt.fun_pow 2)
      (differentiable_snd.differentiableAt.fun_pow 2) 1,
    partialDeriv_pow differentiable_fst.differentiableAt 2 1,
    partialDeriv_pow differentiable_snd.differentiableAt 2 1,
    partialDeriv_one_fst, partialDeriv_one_snd]
  ring

/-- First Cartesian partial derivative `∂₁ χ` of `realAiryChi k` away from `x₁ = 0`. -/
theorem partialDeriv_zero_realAiryChi (k : ℝ) {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    partialDeriv 0 (realAiryChi k) x =
      4 * x.1 * polarAngle x - 2 * x.2 * (x.1 ^ 2 + x.2 ^ 2 - k) / (x.1 ^ 2 + x.2 ^ 2) := by
  have hd_nsq : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.1 ^ 2 + y.2 ^ 2) x :=
    (differentiable_fst.differentiableAt.fun_pow 2).add
      (differentiable_snd.differentiableAt.fun_pow 2)
  have hd_fac : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ 2 * (y.1 ^ 2 + y.2 ^ 2 - k)) x :=
    (hd_nsq.sub (differentiableAt_const k)).const_mul 2
  have hr2 : x.1 ^ 2 + x.2 ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx₁) (sq_nonneg x.2)).ne'
  change partialDeriv 0 (fun y : ℝ × ℝ ↦ 2 * (y.1 ^ 2 + y.2 ^ 2 - k) * polarAngle y) x = _
  rw [partialDeriv_mul hd_fac (differentiableAt_polarAngle hx₁) 0,
    partialDeriv_const_mul 0 2 (fun y : ℝ × ℝ ↦ y.1 ^ 2 + y.2 ^ 2 - k) x,
    partialDeriv_sub hd_nsq (differentiableAt_const k) 0,
    partialDeriv_zero_normSq, partialDeriv_const, partialDeriv_zero_polarAngle hx₁]
  field_simp [hr2]
  ring

/-- Second Cartesian partial derivative `∂₂ χ` of `realAiryChi k` away from `x₁ = 0`. -/
theorem partialDeriv_one_realAiryChi (k : ℝ) {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    partialDeriv 1 (realAiryChi k) x =
      4 * x.2 * polarAngle x + 2 * x.1 * (x.1 ^ 2 + x.2 ^ 2 - k) / (x.1 ^ 2 + x.2 ^ 2) := by
  have hd_nsq : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.1 ^ 2 + y.2 ^ 2) x :=
    (differentiable_fst.differentiableAt.fun_pow 2).add
      (differentiable_snd.differentiableAt.fun_pow 2)
  have hd_fac : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ 2 * (y.1 ^ 2 + y.2 ^ 2 - k)) x :=
    (hd_nsq.sub (differentiableAt_const k)).const_mul 2
  have hr2 : x.1 ^ 2 + x.2 ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx₁) (sq_nonneg x.2)).ne'
  change partialDeriv 1 (fun y : ℝ × ℝ ↦ 2 * (y.1 ^ 2 + y.2 ^ 2 - k) * polarAngle y) x = _
  rw [partialDeriv_mul hd_fac (differentiableAt_polarAngle hx₁) 1,
    partialDeriv_const_mul 1 2 (fun y : ℝ × ℝ ↦ y.1 ^ 2 + y.2 ^ 2 - k) x,
    partialDeriv_sub hd_nsq (differentiableAt_const k) 1,
    partialDeriv_one_normSq, partialDeriv_const, partialDeriv_one_polarAngle hx₁]
  field_simp [hr2]
  ring

private theorem normSq_ne_zero_of_fst_ne_zero {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    x.1 ^ 2 + x.2 ^ 2 ≠ 0 :=
  (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx₁) (sq_nonneg x.2)).ne'

private theorem differentiableAt_div_normSq {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ 1 f x) (hx₁ : x.1 ≠ 0) :
    DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ f y / (y.1 ^ 2 + y.2 ^ 2)) x := by
  have hc_den : ContDiffAt ℝ 1 (fun y : ℝ × ℝ ↦ y.1 ^ 2 + y.2 ^ 2) x :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt
  exact (hf.div hc_den (normSq_ne_zero_of_fst_ne_zero hx₁)).differentiableAt one_ne_zero

private theorem eventuallyEq_partialDeriv_zero_realAiryChi (k : ℝ) {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    partialDeriv 0 (realAiryChi k) =ᶠ[𝓝 x]
      fun y : ℝ × ℝ ↦ 4 * y.1 * polarAngle y - 2 * y.2 +
        (2 * k * y.2) / (y.1 ^ 2 + y.2 ^ 2) := by
  filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hx₁] with y hy
  have hyr2 := normSq_ne_zero_of_fst_ne_zero hy
  rw [partialDeriv_zero_realAiryChi k hy]
  field_simp [hyr2]
  ring

/-- Pure second Cartesian partial derivative `χ_{,11}` of `realAiryChi k` away from `x₁ = 0`. -/
theorem partialDeriv₂nd_zero_zero_realAiryChi (k : ℝ) {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    partialDeriv₂nd 0 0 (realAiryChi k) x =
      4 * polarAngle x - 4 * x.1 * x.2 * (x.1 ^ 2 + x.2 ^ 2 + k) / (x.1 ^ 2 + x.2 ^ 2) ^ 2 := by
  have hr2 := normSq_ne_zero_of_fst_ne_zero hx₁
  have hd1 : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ 4 * y.1 * polarAngle y) x :=
    (differentiable_fst.differentiableAt.const_mul 4).fun_mul (differentiableAt_polarAngle hx₁)
  have hd2 : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ 2 * y.2) x :=
    differentiable_snd.differentiableAt.const_mul 2
  have hd_num : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ 2 * k * y.2) x :=
    differentiable_snd.differentiableAt.const_mul (2 * k)
  have hd_den : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.1 ^ 2 + y.2 ^ 2) x :=
    (differentiable_fst.differentiableAt.fun_pow 2).add
      (differentiable_snd.differentiableAt.fun_pow 2)
  have hd_q :=
    differentiableAt_div_normSq ((contDiff_const (c := 2 * k)).mul contDiff_snd).contDiffAt hx₁
  rw [partialDeriv₂nd_def,
    partialDeriv_congr_of_eventuallyEq (eventuallyEq_partialDeriv_zero_realAiryChi k hx₁) 0,
    partialDeriv_add (hd1.fun_sub hd2) hd_q 0, partialDeriv_sub hd1 hd2 0,
    partialDeriv_mul (differentiable_fst.differentiableAt.const_mul 4)
      (differentiableAt_polarAngle hx₁) 0,
    partialDeriv_const_mul 0 4 Prod.fst x, partialDeriv_const_mul 0 2 Prod.snd x,
    partialDeriv_div hd_num hd_den hr2 0, partialDeriv_const_mul 0 (2 * k) Prod.snd x,
    partialDeriv_zero_fst, partialDeriv_zero_snd, partialDeriv_zero_polarAngle hx₁,
    partialDeriv_zero_normSq]
  field_simp [hr2]
  ring

/-- Pure second Cartesian partial derivative `χ_{,22}` of `realAiryChi k` away from `x₁ = 0`. -/
theorem partialDeriv₂nd_one_one_realAiryChi (k : ℝ) {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    partialDeriv₂nd 1 1 (realAiryChi k) x =
      4 * polarAngle x + 4 * x.1 * x.2 * (x.1 ^ 2 + x.2 ^ 2 + k) / (x.1 ^ 2 + x.2 ^ 2) ^ 2 := by
  have hr2 := normSq_ne_zero_of_fst_ne_zero hx₁
  have hev : partialDeriv 1 (realAiryChi k) =ᶠ[𝓝 x]
      fun y : ℝ × ℝ ↦ 4 * y.2 * polarAngle y + 2 * y.1 -
        (2 * k * y.1) / (y.1 ^ 2 + y.2 ^ 2) := by
    filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hx₁] with y hy
    have hyr2 := normSq_ne_zero_of_fst_ne_zero hy
    rw [partialDeriv_one_realAiryChi k hy]
    field_simp [hyr2]
    ring
  have hd1 : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ 4 * y.2 * polarAngle y) x :=
    (differentiable_snd.differentiableAt.const_mul 4).fun_mul (differentiableAt_polarAngle hx₁)
  have hd2 : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ 2 * y.1) x :=
    differentiable_fst.differentiableAt.const_mul 2
  have hd_num : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ 2 * k * y.1) x :=
    differentiable_fst.differentiableAt.const_mul (2 * k)
  have hd_den : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.1 ^ 2 + y.2 ^ 2) x :=
    (differentiable_fst.differentiableAt.fun_pow 2).add
      (differentiable_snd.differentiableAt.fun_pow 2)
  have hd_q :=
    differentiableAt_div_normSq ((contDiff_const (c := 2 * k)).mul contDiff_fst).contDiffAt hx₁
  rw [partialDeriv₂nd_def, partialDeriv_congr_of_eventuallyEq hev 1,
    partialDeriv_sub (hd1.fun_add hd2) hd_q 1, partialDeriv_add hd1 hd2 1,
    partialDeriv_mul (differentiable_snd.differentiableAt.const_mul 4)
      (differentiableAt_polarAngle hx₁) 1,
    partialDeriv_const_mul 1 4 Prod.snd x, partialDeriv_const_mul 1 2 Prod.fst x,
    partialDeriv_div hd_num hd_den hr2 1, partialDeriv_const_mul 1 (2 * k) Prod.fst x,
    partialDeriv_one_fst, partialDeriv_one_snd, partialDeriv_one_polarAngle hx₁,
    partialDeriv_one_normSq]
  field_simp [hr2]
  ring

/-- Mixed second Cartesian partial derivative `χ_{,12}` of `realAiryChi k` away from `x₁ = 0`. -/
theorem partialDeriv₂nd_zero_one_realAiryChi (k : ℝ) {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    partialDeriv₂nd 0 1 (realAiryChi k) x =
      2 * (x.1 ^ 2 + x.2 ^ 2 + k) * (x.1 ^ 2 - x.2 ^ 2) / (x.1 ^ 2 + x.2 ^ 2) ^ 2 := by
  have hr2 := normSq_ne_zero_of_fst_ne_zero hx₁
  have hd1 : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ 4 * y.1 * polarAngle y) x :=
    (differentiable_fst.differentiableAt.const_mul 4).fun_mul (differentiableAt_polarAngle hx₁)
  have hd2 : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ 2 * y.2) x :=
    differentiable_snd.differentiableAt.const_mul 2
  have hd_num : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ 2 * k * y.2) x :=
    differentiable_snd.differentiableAt.const_mul (2 * k)
  have hd_den : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.1 ^ 2 + y.2 ^ 2) x :=
    (differentiable_fst.differentiableAt.fun_pow 2).add
      (differentiable_snd.differentiableAt.fun_pow 2)
  have hd_q :=
    differentiableAt_div_normSq ((contDiff_const (c := 2 * k)).mul contDiff_snd).contDiffAt hx₁
  rw [partialDeriv₂nd_def,
    partialDeriv_congr_of_eventuallyEq (eventuallyEq_partialDeriv_zero_realAiryChi k hx₁) 1,
    partialDeriv_add (hd1.fun_sub hd2) hd_q 1, partialDeriv_sub hd1 hd2 1,
    partialDeriv_mul (differentiable_fst.differentiableAt.const_mul 4)
      (differentiableAt_polarAngle hx₁) 1,
    partialDeriv_const_mul 1 4 Prod.fst x, partialDeriv_const_mul 1 2 Prod.snd x,
    partialDeriv_div hd_num hd_den hr2 1, partialDeriv_const_mul 1 (2 * k) Prod.snd x,
    partialDeriv_one_fst, partialDeriv_one_snd, partialDeriv_one_polarAngle hx₁,
    partialDeriv_one_normSq]
  field_simp [hr2]
  ring

/-- Mixed second Cartesian partial derivative `χ_{,21}` of `realAiryChi k` away from `x₁ = 0`. -/
theorem partialDeriv₂nd_one_zero_realAiryChi (k : ℝ) {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    partialDeriv₂nd 1 0 (realAiryChi k) x =
      2 * (x.1 ^ 2 + x.2 ^ 2 + k) * (x.1 ^ 2 - x.2 ^ 2) / (x.1 ^ 2 + x.2 ^ 2) ^ 2 := by
  have hcd : ContDiffAt ℝ 2 (realAiryChi k) x :=
    (contDiffOn_realAiryChi_ne_zero k (n := 2)).contDiffAt
      ((isOpen_ne.preimage continuous_fst).mem_nhds hx₁)
  rw [← partialDeriv₂nd_comm hcd, partialDeriv₂nd_zero_one_realAiryChi k hx₁]

/-- Cartesian formula for the horizontal normal Airy stress component `σ_{11}` of
`realAiryChi k` away from `x₁ = 0`. -/
theorem airyStress_realAiryChi_zero_zero_cartesian (k : ℝ) {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    airyStress (realAiryChi k) x 0 0 =
      -4 * polarAngle x - 4 * x.1 * x.2 * (x.1 ^ 2 + x.2 ^ 2 + k) / (x.1 ^ 2 + x.2 ^ 2) ^ 2 := by
  rw [airyStress_zero_zero, partialDeriv₂nd_one_one_realAiryChi k hx₁]
  ring

/-- Cartesian formula for the vertical normal Airy stress component `σ_{22}` of
`realAiryChi k` away from `x₁ = 0`. -/
theorem airyStress_realAiryChi_one_one_cartesian (k : ℝ) {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    airyStress (realAiryChi k) x 1 1 =
      -4 * polarAngle x + 4 * x.1 * x.2 * (x.1 ^ 2 + x.2 ^ 2 + k) / (x.1 ^ 2 + x.2 ^ 2) ^ 2 := by
  rw [airyStress_one_one, partialDeriv₂nd_zero_zero_realAiryChi k hx₁]
  ring

/-- Cartesian formula for the shear Airy stress component `σ_{12}` of `realAiryChi k` away from
`x₁ = 0`. -/
theorem airyStress_realAiryChi_zero_one_cartesian (k : ℝ) {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    airyStress (realAiryChi k) x 0 1 =
      2 * (x.1 ^ 2 + x.2 ^ 2 + k) * (x.1 ^ 2 - x.2 ^ 2) / (x.1 ^ 2 + x.2 ^ 2) ^ 2 := by
  rw [airyStress_zero_one, partialDeriv₂nd_zero_one_realAiryChi k hx₁]

/-- Cartesian formula for the symmetric shear Airy stress component `σ_{21}` of `realAiryChi k`
away from `x₁ = 0`. -/
theorem airyStress_realAiryChi_one_zero_cartesian (k : ℝ) {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    airyStress (realAiryChi k) x 1 0 =
      2 * (x.1 ^ 2 + x.2 ^ 2 + k) * (x.1 ^ 2 - x.2 ^ 2) / (x.1 ^ 2 + x.2 ^ 2) ^ 2 := by
  rw [airyStress_one_zero, partialDeriv₂nd_zero_one_realAiryChi k hx₁]

private theorem two_mul_fst_mul_snd_div_sq {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    2 * x.1 * x.2 / polarRadius x ^ 2 = Real.sin (2 * polarAngle x) := by
  have hr : polarRadius x ≠ 0 := (polarRadius_pos_of_fst_pos hx₁).ne'
  rw [← polarRadius_mul_cos_polarAngle hx₁, ← polarRadius_mul_sin_polarAngle hx₁,
    Real.sin_two_mul]
  field_simp [hr]

private theorem fst_sq_sub_snd_sq_div_sq {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    (x.1 ^ 2 - x.2 ^ 2) / polarRadius x ^ 2 = Real.cos (2 * polarAngle x) := by
  have hr : polarRadius x ≠ 0 := (polarRadius_pos_of_fst_pos hx₁).ne'
  rw [← polarRadius_mul_cos_polarAngle hx₁, ← polarRadius_mul_sin_polarAngle hx₁,
    Real.cos_two_mul']
  field_simp [hr]

/-- Polar formula `σ_{11} = -2 (2 θ + ((r² + k) / r²) sin(2 θ))` for `airyStress (realAiryChi k)`
on the open right half-plane `0 < x₁`. -/
theorem airyStress_realAiryChi_zero_zero (k : ℝ) {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    airyStress (realAiryChi k) x 0 0 =
      -2 * (2 * polarAngle x +
        ((polarRadius x ^ 2 + k) / polarRadius x ^ 2) * Real.sin (2 * polarAngle x)) := by
  have hr2 : polarRadius x ^ 2 ≠ 0 := pow_ne_zero 2 (polarRadius_pos_of_fst_pos hx₁).ne'
  rw [airyStress_realAiryChi_zero_zero_cartesian k hx₁.ne', ← two_mul_fst_mul_snd_div_sq hx₁,
    ← polarRadius_sq]
  field_simp [hr2]
  ring

/-- Polar formula `σ_{22} = 2 (-2 θ + ((r² + k) / r²) sin(2 θ))` for `airyStress (realAiryChi k)`
on the open right half-plane `0 < x₁`. -/
theorem airyStress_realAiryChi_one_one (k : ℝ) {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    airyStress (realAiryChi k) x 1 1 =
      2 * (-2 * polarAngle x +
        ((polarRadius x ^ 2 + k) / polarRadius x ^ 2) * Real.sin (2 * polarAngle x)) := by
  have hr2 : polarRadius x ^ 2 ≠ 0 := pow_ne_zero 2 (polarRadius_pos_of_fst_pos hx₁).ne'
  rw [airyStress_realAiryChi_one_one_cartesian k hx₁.ne', ← two_mul_fst_mul_snd_div_sq hx₁,
    ← polarRadius_sq]
  field_simp [hr2]
  ring

/-- Polar formula `σ_{12} = 2 ((r² + k) / r²) cos(2 θ)` for `airyStress (realAiryChi k)` on the
open right half-plane `0 < x₁`. -/
theorem airyStress_realAiryChi_zero_one (k : ℝ) {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    airyStress (realAiryChi k) x 0 1 =
      2 * ((polarRadius x ^ 2 + k) / polarRadius x ^ 2) * Real.cos (2 * polarAngle x) := by
  have hr2 : polarRadius x ^ 2 ≠ 0 := pow_ne_zero 2 (polarRadius_pos_of_fst_pos hx₁).ne'
  rw [airyStress_realAiryChi_zero_one_cartesian k hx₁.ne', ← fst_sq_sub_snd_sq_div_sq hx₁,
    ← polarRadius_sq]
  field_simp [hr2]

/-- Polar formula `σ_{21} = 2 ((r² + k) / r²) cos(2 θ)` for `airyStress (realAiryChi k)` on the
open right half-plane `0 < x₁`. -/
theorem airyStress_realAiryChi_one_zero (k : ℝ) {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    airyStress (realAiryChi k) x 1 0 =
      2 * ((polarRadius x ^ 2 + k) / polarRadius x ^ 2) * Real.cos (2 * polarAngle x) := by
  rw [airyStress_one_zero, ← airyStress_zero_one, airyStress_realAiryChi_zero_one k hx₁]

/-- Componentwise `C^n` smoothness (including `n = ∞` and `n = ω`) of `airyStress (realAiryChi k)`
on `{x | 0 < x₁}`. -/
theorem contDiffOn_airyStress_realAiryChi (k : ℝ) {n : ℕ∞ω} (α β : Fin 2) :
    ContDiffOn ℝ n (fun x ↦ airyStress (realAiryChi k) x α β) {x : ℝ × ℝ | 0 < x.1} := by
  have h1 : ∀ γ : Fin 2, ContDiffOn ℝ ω (partialDeriv γ (realAiryChi k))
      {x : ℝ × ℝ | 0 < x.1} := fun γ ↦
    contDiffOn_partialDeriv_of_isOpen (contDiffOn_realAiryChi k (n := ω))
      isOpen_rightHalfPlane le_top γ
  have h2 : ∀ γ δ : Fin 2, ContDiffOn ℝ n (partialDeriv₂nd γ δ (realAiryChi k))
      {x : ℝ × ℝ | 0 < x.1} := fun γ δ ↦ by
    rw [show partialDeriv₂nd γ δ (realAiryChi k) = partialDeriv δ (partialDeriv γ (realAiryChi k))
      from funext (partialDeriv₂nd_def γ δ (realAiryChi k))]
    exact contDiffOn_partialDeriv_of_isOpen (h1 γ) isOpen_rightHalfPlane le_top δ
  fin_cases α <;> fin_cases β
  · change ContDiffOn ℝ n (fun x ↦ airyStress (realAiryChi k) x 0 0) {x : ℝ × ℝ | 0 < x.1}
    simpa only [airyStress_zero_zero] using (h2 1 1).neg
  · change ContDiffOn ℝ n (fun x ↦ airyStress (realAiryChi k) x 0 1) {x : ℝ × ℝ | 0 < x.1}
    simpa only [airyStress_zero_one] using h2 0 1
  · change ContDiffOn ℝ n (fun x ↦ airyStress (realAiryChi k) x 1 0) {x : ℝ × ℝ | 0 < x.1}
    simpa only [airyStress_one_zero] using h2 0 1
  · change ContDiffOn ℝ n (fun x ↦ airyStress (realAiryChi k) x 1 1) {x : ℝ × ℝ | 0 < x.1}
    simpa only [airyStress_one_one] using (h2 0 0).neg

/-- Componentwise `C^n` smoothness of `airyStress (realAiryChi k)` on `lensRegion c₂ c₁`
(`0 < c₂ < c₁`). -/
theorem contDiffOn_airyStress_realAiryChi_lensRegion (k : ℝ) {n : ℕ∞ω} {c₂ c₁ : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (α β : Fin 2) :
    ContDiffOn ℝ n (fun x ↦ airyStress (realAiryChi k) x α β) (lensRegion c₂ c₁) :=
  (contDiffOn_airyStress_realAiryChi k α β).mono fun _ hx ↦ fst_pos_of_mem_lensRegion hc₂ hc hx

/-- Componentwise `C^n` smoothness of `airyStress (realAiryChi k)` on `omegaDomain R` (`1 < R`). -/
theorem contDiffOn_airyStress_realAiryChi_omegaDomain (k : ℝ) {n : ℕ∞ω} {R : ℝ}
    (hR : 1 < R) (α β : Fin 2) :
    ContDiffOn ℝ n (fun x ↦ airyStress (realAiryChi k) x α β) (omegaDomain R) :=
  contDiffOn_airyStress_realAiryChi_lensRegion k zero_lt_one hR α β

/-- Zero-body-force equilibrium of `airyStress (realAiryChi k)` on `{x | 0 < x₁}`. -/
theorem isInEquilibrium_airyStress_realAiryChi (k : ℝ) :
    IsInEquilibrium (airyStress (realAiryChi k)) {x : ℝ × ℝ | 0 < x.1} :=
  isInEquilibrium_airyStress isOpen_rightHalfPlane (contDiffOn_realAiryChi k (n := 3))

/-- Zero-body-force equilibrium of `airyStress (realAiryChi k)` on `lensRegion c₂ c₁`
(`0 < c₂ < c₁`). -/
theorem isInEquilibrium_airyStress_realAiryChi_lensRegion (k : ℝ) {c₂ c₁ : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    IsInEquilibrium (airyStress (realAiryChi k)) (lensRegion c₂ c₁) :=
  (isInEquilibrium_iff _ _).mpr fun x hx ↦
    (isInEquilibrium_iff _ _).mp (isInEquilibrium_airyStress_realAiryChi k) x
      (fst_pos_of_mem_lensRegion hc₂ hc hx)

/-- Zero-body-force equilibrium of `airyStress (realAiryChi k)` on `omegaDomain R` (`1 < R`). -/
theorem isInEquilibrium_airyStress_realAiryChi_omegaDomain (k : ℝ) {R : ℝ} (hR : 1 < R) :
    IsInEquilibrium (airyStress (realAiryChi k)) (omegaDomain R) :=
  isInEquilibrium_airyStress_realAiryChi_lensRegion k zero_lt_one hR

/-- Real hyperbolic Airy compatibility PDE `χ_{,11} - χ_{,22} - Λ χ_{,12} = 0` satisfied by
`realAiryChi k` for `0 < x₁` away from the characteristic lines `x₁² = x₂²`. -/
theorem airy_pde_realAiryChi (k : ℝ) {x : ℝ × ℝ} (hx₁ : 0 < x.1) (hsq : x.1 ^ 2 ≠ x.2 ^ 2) :
    partialDeriv₂nd 0 0 (realAiryChi k) x - partialDeriv₂nd 1 1 (realAiryChi k) x -
      strainRatioLambda (linearStrain adDisplacement) x *
        partialDeriv₂nd 0 1 (realAiryChi k) x = 0 := by
  have hsub : x.1 ^ 2 - x.2 ^ 2 ≠ 0 := sub_ne_zero.mpr hsq
  have hr2 : x.1 ^ 2 + x.2 ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx₁.ne') (sq_nonneg x.2)).ne'
  rw [partialDeriv₂nd_zero_zero_realAiryChi k hx₁.ne',
    partialDeriv₂nd_one_one_realAiryChi k hx₁.ne',
    partialDeriv₂nd_zero_one_realAiryChi k hx₁.ne',
    strainRatioLambda_adDisplacement hx₁.ne' hsq]
  field_simp [hsub, hr2]
  ring

/-- Equality of the Airy stress ratio `Λ_σ` and the Artstein–Dafermos strain ratio `Λ_e` whenever
`0 < x₁`, `x₁² ≠ x₂²`, and `r² + k ≠ 0`. -/
theorem stressRatioLambda_airyStress_realAiryChi {k : ℝ} {x : ℝ × ℝ}
    (hx₁ : 0 < x.1) (hsq : x.1 ^ 2 ≠ x.2 ^ 2) (hrk : polarRadius x ^ 2 + k ≠ 0) :
    stressRatioLambda (airyStress (realAiryChi k)) x =
      strainRatioLambda (linearStrain adDisplacement) x := by
  have hsub : x.1 ^ 2 - x.2 ^ 2 ≠ 0 := sub_ne_zero.mpr hsq
  have hr2 : x.1 ^ 2 + x.2 ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx₁.ne') (sq_nonneg x.2)).ne'
  have hrk' : x.1 ^ 2 + x.2 ^ 2 + k ≠ 0 := by rwa [← polarRadius_sq]
  have h01 : partialDeriv₂nd 0 1 (realAiryChi k) x ≠ 0 := by
    rw [partialDeriv₂nd_zero_one_realAiryChi k hx₁.ne']
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hrk') hsub) (pow_ne_zero 2 hr2)
  exact (stressRatioLambda_airyStress_eq_iff h01).mpr (airy_pde_realAiryChi k hx₁ hsq)

/-- Equality of `stressRatioLambda (airyStress (realAiryChi k)) x` and
`strainRatioLambda (linearStrain adDisplacement) x` for `0 ≤ k`, `0 < x₁`, and `x₁² ≠ x₂²`. -/
theorem stressRatioLambda_airyStress_realAiryChi_of_nonneg {k : ℝ} {x : ℝ × ℝ}
    (hk : 0 ≤ k) (hx₁ : 0 < x.1) (hsq : x.1 ^ 2 ≠ x.2 ^ 2) :
    stressRatioLambda (airyStress (realAiryChi k)) x =
      strainRatioLambda (linearStrain adDisplacement) x :=
  stressRatioLambda_airyStress_realAiryChi hx₁ hsq
    (by linarith [sq_pos_of_pos (polarRadius_pos_of_fst_pos hx₁)])

/-! ### 3. Analytic Arctangent Difference Quotient and Smooth Nonhomogeneous Lamé Parameters -/

private theorem contDiff_dslope_arctan {n : ℕ∞ω} : ContDiff ℝ n (dslope Real.arctan 0) :=
  (((Real.contDiff_arctan (n := ω)).analyticOnNhd (s := Set.univ)).dslope 0).contDiff

private theorem dslope_arctan_zero : dslope Real.arctan 0 0 = 1 := by
  rw [dslope_same, Real.deriv_arctan]; norm_num

private theorem dslope_arctan_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    dslope Real.arctan 0 t = Real.arctan t / t := by
  rw [dslope_of_ne _ ht, slope_def_field, Real.arctan_zero, sub_zero, sub_zero]

@[simp, grind =] private theorem mul_dslope_arctan (t : ℝ) :
    t * dslope Real.arctan 0 t = Real.arctan t := by
  simpa using sub_smul_dslope_of_zero Real.arctan_zero t

private theorem dslope_arctan_neg (t : ℝ) :
    dslope Real.arctan 0 (-t) = dslope Real.arctan 0 t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [dslope_arctan_of_ne_zero (neg_ne_zero.mpr ht), dslope_arctan_of_ne_zero ht,
      Real.arctan_neg, neg_div_neg_eq]

private theorem dslope_arctan_pos (t : ℝ) : 0 < dslope Real.arctan 0 t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [← dslope_arctan_neg, dslope_arctan_of_ne_zero (neg_pos.mpr ht).ne']
    exact div_pos (Real.arctan_pos.mpr (neg_pos.mpr ht)) (neg_pos.mpr ht)
  · simp
  · rw [dslope_arctan_of_ne_zero ht.ne']
    exact div_pos (Real.arctan_pos.mpr ht) ht

private theorem dslope_arctan_lt_one_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    dslope Real.arctan 0 t < 1 := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · rw [← dslope_arctan_neg, dslope_arctan_of_ne_zero (neg_pos.mpr hneg).ne']
    exact (div_lt_one (neg_pos.mpr hneg)).mpr (Real.arctan_lt_self (neg_pos.mpr hneg))
  · rw [dslope_arctan_of_ne_zero hpos.ne']
    exact (div_lt_one hpos).mpr (Real.arctan_lt_self hpos)

private theorem dslope_arctan_le_one (t : ℝ) : dslope Real.arctan 0 t ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · exact (dslope_arctan_lt_one_of_ne_zero ht).le

/-- On `0 < x₁` with `x₂ ≠ 0`, `dslope Real.arctan 0 (x₂ / x₁)` equals `θ cot θ`. -/
theorem dslope_arctan_div_eq_polarAngle_mul_cot {x : ℝ × ℝ} (hx₁ : 0 < x.1) (hx₂ : x.2 ≠ 0) :
    dslope Real.arctan 0 (x.2 / x.1) = polarAngle x * Real.cot (polarAngle x) := by
  have hdiv : x.2 / x.1 ≠ 0 := div_ne_zero hx₂ hx₁.ne'
  have htan : Real.tan (polarAngle x) = x.2 / x.1 := by rw [polarAngle_def, Real.tan_arctan]
  rw [dslope_arctan_of_ne_zero hdiv, ← polarAngle_def, ← htan, div_eq_mul_inv,
    Real.tan_inv_eq_cot]

/-- Nonhomogeneous shear modulus `μ(x₁, x₂) = 4 (x₁² + x₂² + k) x₁² / (x₁² + x₂²)²`. -/
def semiInverseMu (k : ℝ) (x : ℝ × ℝ) : ℝ :=
  4 * (x.1 ^ 2 + x.2 ^ 2 + k) * x.1 ^ 2 / (x.1 ^ 2 + x.2 ^ 2) ^ 2

theorem semiInverseMu_def (k : ℝ) (x : ℝ × ℝ) :
    semiInverseMu k x = 4 * (x.1 ^ 2 + x.2 ^ 2 + k) * x.1 ^ 2 / (x.1 ^ 2 + x.2 ^ 2) ^ 2 := by rfl

/-- Nonhomogeneous first Lamé parameter
`λ(x₁, x₂) = -4 dslope arctan 0 (x₂ / x₁) - semiInverseMu k x`, extending
`-4 θ cot θ - 4 ((r² + k) / r²) cos² θ` real-analytically across `x₂ = 0`. -/
def semiInverseLambda (k : ℝ) (x : ℝ × ℝ) : ℝ :=
  -4 * dslope Real.arctan 0 (x.2 / x.1) - semiInverseMu k x

theorem semiInverseLambda_def (k : ℝ) (x : ℝ × ℝ) :
    semiInverseLambda k x = -4 * dslope Real.arctan 0 (x.2 / x.1) - semiInverseMu k x := by rfl

/-- Polar representation `μ = 4 ((r² + k) / r²) cos² θ` of `semiInverseMu k` on `{x | 0 < x₁}`. -/
theorem semiInverseMu_eq_polar (k : ℝ) {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    semiInverseMu k x = 4 * ((polarRadius x ^ 2 + k) / polarRadius x ^ 2) *
      Real.cos (polarAngle x) ^ 2 := by
  have hr : polarRadius x ≠ 0 := (polarRadius_pos_of_fst_pos hx₁).ne'
  rw [semiInverseMu_def, ← polarRadius_sq, ← polarRadius_mul_cos_polarAngle hx₁]
  field_simp [hr]

/-- Foliation representation `μ = 4 cos² θ + k / c(x)²` of `semiInverseMu k` on `{x | 0 < x₁}` in
terms of `circleParam x = (x₁² + x₂²) / (2 x₁)`. -/
theorem semiInverseMu_eq_circleParam (k : ℝ) {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    semiInverseMu k x = 4 * Real.cos (polarAngle x) ^ 2 + k / circleParam x ^ 2 := by
  have hr : polarRadius x ≠ 0 := (polarRadius_pos_of_fst_pos hx₁).ne'
  have hr2 : x.1 ^ 2 + x.2 ^ 2 ≠ 0 := by rw [← polarRadius_sq]; exact pow_ne_zero 2 hr
  have hcos : Real.cos (polarAngle x) ^ 2 = x.1 ^ 2 / (x.1 ^ 2 + x.2 ^ 2) := by
    rw [← polarRadius_sq, ← polarRadius_mul_cos_polarAngle hx₁]
    field_simp [hr]
  rw [semiInverseMu_def, hcos, circleParam_def]
  field_simp [hx₁.ne', hr2]
  ring

/-- On any punctured circle `circleSet c \ {(0, 0)}` (`0 < c`),
`semiInverseMu k x = 4 cos² θ + k / c²`. -/
theorem semiInverseMu_of_mem_circleSet (k : ℝ) {c : ℝ} {x : ℝ × ℝ}
    (hc : 0 < c) (hx : x ∈ circleSet c \ {(0, 0)}) :
    semiInverseMu k x = 4 * Real.cos (polarAngle x) ^ 2 + k / c ^ 2 := by
  rcases (mem_circleSet_iff_circleParam hx.2 hc).mp hx.1 with ⟨hx₁, hparam⟩
  rw [semiInverseMu_eq_circleParam k hx₁, hparam]

/-- Along the horizontal axis `x₂ = 0` (`x₁ ≠ 0`), `semiInverseMu k (x₁, 0) = 4 (x₁² + k) / x₁²`. -/
theorem semiInverseMu_snd_zero (k : ℝ) {x₁ : ℝ} (hx₁ : x₁ ≠ 0) :
    semiInverseMu k (x₁, 0) = 4 * (x₁ ^ 2 + k) / x₁ ^ 2 := by
  rw [semiInverseMu_def]
  dsimp only
  field_simp [hx₁]
  ring

/-- Polar representation `λ = -4 θ cot θ - 4 ((r² + k) / r²) cos² θ` of `semiInverseLambda k` on
`0 < x₁` with `x₂ ≠ 0`. -/
theorem semiInverseLambda_eq_polar (k : ℝ) {x : ℝ × ℝ} (hx₁ : 0 < x.1) (hx₂ : x.2 ≠ 0) :
    semiInverseLambda k x =
      -4 * polarAngle x * Real.cot (polarAngle x) -
        4 * ((polarRadius x ^ 2 + k) / polarRadius x ^ 2) * Real.cos (polarAngle x) ^ 2 := by
  rw [semiInverseLambda_def, dslope_arctan_div_eq_polarAngle_mul_cot hx₁ hx₂,
    semiInverseMu_eq_polar k hx₁]
  ring

/-- Continuous horizontal-axis evaluation
`semiInverseLambda k (x₁, 0) = -4 - 4 (x₁² + k) / x₁²` for `x₁ ≠ 0`. -/
theorem semiInverseLambda_snd_zero (k : ℝ) {x₁ : ℝ} (hx₁ : x₁ ≠ 0) :
    semiInverseLambda k (x₁, 0) = -4 - 4 * (x₁ ^ 2 + k) / x₁ ^ 2 := by
  rw [semiInverseLambda_def, zero_div, dslope_arctan_zero, mul_one, semiInverseMu_snd_zero k hx₁]

/-- Planar bulk-modulus sum `λ + μ = -4 dslope arctan 0 (x₂ / x₁)` on `{x | 0 < x₁}`, independent
of `k`. -/
theorem semiInverseLambda_add_mu (k : ℝ) {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    semiInverseLambda k x + semiInverseMu k x = -4 * dslope Real.arctan 0 (x.2 / x.1) := by
  rcases eq_or_ne x.2 0 with hx₂ | hx₂
  · rw [← Prod.eta x, hx₂, semiInverseLambda_snd_zero k hx₁.ne', semiInverseMu_snd_zero k hx₁.ne']
    dsimp only
    rw [(div_eq_iff hx₁.ne').mpr (zero_mul x.1).symm, dslope_arctan_zero]
    ring
  · rw [semiInverseLambda_eq_polar k hx₁ hx₂, semiInverseMu_eq_polar k hx₁,
      dslope_arctan_div_eq_polarAngle_mul_cot hx₁ hx₂]
    ring

/-- Strict negativity `λ(x) + μ(x) < 0` for every `k : ℝ` and `x` with `0 < x₁`. -/
theorem semiInverseLambda_add_mu_neg (k : ℝ) {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    semiInverseLambda k x + semiInverseMu k x < 0 := by
  rw [semiInverseLambda_add_mu k hx₁]
  linarith [dslope_arctan_pos (x.2 / x.1)]

/-- Longitudinal-modulus sum `λ + 2 μ = -4 dslope arctan 0 (x₂ / x₁) + semiInverseMu k x` on
`{x | 0 < x₁}`. -/
theorem semiInverseLambda_add_two_mu (k : ℝ) {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    semiInverseLambda k x + 2 * semiInverseMu k x =
      -4 * dslope Real.arctan 0 (x.2 / x.1) + semiInverseMu k x := by
  calc semiInverseLambda k x + 2 * semiInverseMu k x
      = (semiInverseLambda k x + semiInverseMu k x) + semiInverseMu k x := by ring
    _ = -4 * dslope Real.arctan 0 (x.2 / x.1) + semiInverseMu k x := by
        rw [semiInverseLambda_add_mu k hx₁]

/-- Smooth polar longitudinal-modulus formula on ALL of `{x | 0 < x₁}` (including `x₂ = 0`). -/
theorem semiInverseLambda_add_two_mu_eq_dslope_polar (k : ℝ) {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    semiInverseLambda k x + 2 * semiInverseMu k x =
      -4 * dslope Real.arctan 0 (x.2 / x.1) +
        4 * ((polarRadius x ^ 2 + k) / polarRadius x ^ 2) * Real.cos (polarAngle x) ^ 2 := by
  rw [semiInverseLambda_add_two_mu k hx₁, semiInverseMu_eq_polar k hx₁]

/-- Polar longitudinal-modulus formula
`λ + 2 μ = -4 θ cot θ + 4 ((r² + k) / r²) cos² θ` on `0 < x₁` with `x₂ ≠ 0`. -/
theorem semiInverseLambda_add_two_mu_eq_polar (k : ℝ) {x : ℝ × ℝ}
    (hx₁ : 0 < x.1) (hx₂ : x.2 ≠ 0) :
    semiInverseLambda k x + 2 * semiInverseMu k x =
      -4 * polarAngle x * Real.cot (polarAngle x) +
        4 * ((polarRadius x ^ 2 + k) / polarRadius x ^ 2) * Real.cos (polarAngle x) ^ 2 := by
  rw [semiInverseLambda_add_two_mu_eq_dslope_polar k hx₁,
    dslope_arctan_div_eq_polarAngle_mul_cot hx₁ hx₂]
  ring

/-- Away from the shear-strain nodal lines `x₁² = x₂²` (`0 < x₁`), `semiInverseMu k x` agrees with
the inverse Hooke shear formula `σ_{12} / (2 e_{12})`. -/
theorem semiInverseMu_eq_airyStress_div_strain (k : ℝ) {x : ℝ × ℝ}
    (hx₁ : 0 < x.1) (hsq : x.1 ^ 2 ≠ x.2 ^ 2) :
    semiInverseMu k x =
      airyStress (realAiryChi k) x 0 1 / (2 * linearStrain adDisplacement x 0 1) := by
  have hsub : x.1 ^ 2 - x.2 ^ 2 ≠ 0 := sub_ne_zero.mpr hsq
  have hr2 : x.1 ^ 2 + x.2 ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx₁.ne') (sq_nonneg x.2)).ne'
  rw [airyStress_realAiryChi_zero_one_cartesian k hx₁.ne',
    linearStrain_adDisplacement_zero_one hx₁.ne', semiInverseMu_def]
  field_simp [hx₁.ne', hsub, hr2]

/-- Away from the horizontal axis `x₂ = 0` (`0 < x₁`), `semiInverseLambda k x` agrees with the
inverse Hooke Lamé formula `(σ_{22} e_{11} - σ_{11} e_{22}) / (e_{11}² - e_{22}²)`. -/
theorem semiInverseLambda_eq_airyStress_strain (k : ℝ) {x : ℝ × ℝ}
    (hx₁ : 0 < x.1) (hx₂ : x.2 ≠ 0) :
    semiInverseLambda k x =
      (airyStress (realAiryChi k) x 1 1 * linearStrain adDisplacement x 0 0 -
          airyStress (realAiryChi k) x 0 0 * linearStrain adDisplacement x 1 1) /
        (linearStrain adDisplacement x 0 0 ^ 2 - linearStrain adDisplacement x 1 1 ^ 2) := by
  have hdiv : x.2 / x.1 ≠ 0 := div_ne_zero hx₂ hx₁.ne'
  have hr2 : x.1 ^ 2 + x.2 ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx₁.ne') (sq_nonneg x.2)).ne'
  rw [linearStrain_adDisplacement_zero_zero, linearStrain_adDisplacement_one_one hx₁.ne',
    airyStress_realAiryChi_zero_zero_cartesian k hx₁.ne', semiInverseLambda_def,
    dslope_arctan_of_ne_zero hdiv, ← polarAngle_def, semiInverseMu_def]
  field_simp [hx₁.ne', hx₂, hr2]
  ring

/-- Smoothness (`C^n`, including `n = ∞` and `n = ω`) of `semiInverseMu k` on `{x | 0 < x₁}`. -/
theorem contDiffOn_semiInverseMu (k : ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (semiInverseMu k) {x : ℝ × ℝ | 0 < x.1} := by
  have hnum : ContDiffOn ℝ n (fun x : ℝ × ℝ ↦ 4 * (x.1 ^ 2 + x.2 ^ 2 + k) * x.1 ^ 2)
      {x : ℝ × ℝ | 0 < x.1} :=
    (contDiffOn_const.mul (((contDiffOn_fst.pow 2).add (contDiffOn_snd.pow 2)).add
      contDiffOn_const)).mul (contDiffOn_fst.pow 2)
  have hden : ContDiffOn ℝ n (fun x : ℝ × ℝ ↦ (x.1 ^ 2 + x.2 ^ 2) ^ 2)
      {x : ℝ × ℝ | 0 < x.1} :=
    ((contDiffOn_fst.pow 2).add (contDiffOn_snd.pow 2)).pow 2
  exact hnum.div hden fun x hx ↦
    pow_ne_zero 2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg x.2)).ne'

/-- Smoothness (`C^n`, including `n = ∞` and `n = ω`) of `semiInverseLambda k` on
`{x | 0 < x₁}`. -/
theorem contDiffOn_semiInverseLambda (k : ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (semiInverseLambda k) {x : ℝ × ℝ | 0 < x.1} := by
  have hquot : ContDiffOn ℝ n (fun x : ℝ × ℝ ↦ x.2 / x.1) {x : ℝ × ℝ | 0 < x.1} :=
    contDiffOn_snd.div contDiffOn_fst fun _ hx ↦ hx.ne'
  exact (contDiffOn_const.mul (contDiff_dslope_arctan.comp_contDiffOn hquot)).sub
    (contDiffOn_semiInverseMu k)

/-- Smoothness (`C^n`) of `semiInverseMu k` on `lensRegion c₂ c₁` (`0 < c₂ < c₁`). -/
theorem contDiffOn_semiInverseMu_lensRegion (k : ℝ) {n : ℕ∞ω} {c₂ c₁ : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    ContDiffOn ℝ n (semiInverseMu k) (lensRegion c₂ c₁) :=
  (contDiffOn_semiInverseMu k).mono fun _ hx ↦ fst_pos_of_mem_lensRegion hc₂ hc hx

/-- Smoothness (`C^n`) of `semiInverseLambda k` on `lensRegion c₂ c₁` (`0 < c₂ < c₁`). -/
theorem contDiffOn_semiInverseLambda_lensRegion (k : ℝ) {n : ℕ∞ω} {c₂ c₁ : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    ContDiffOn ℝ n (semiInverseLambda k) (lensRegion c₂ c₁) :=
  (contDiffOn_semiInverseLambda k).mono fun _ hx ↦ fst_pos_of_mem_lensRegion hc₂ hc hx

/-- Smoothness (`C^n`) of `semiInverseMu k` on `omegaDomain R` (`1 < R`). -/
theorem contDiffOn_semiInverseMu_omegaDomain (k : ℝ) {n : ℕ∞ω} {R : ℝ} (hR : 1 < R) :
    ContDiffOn ℝ n (semiInverseMu k) (omegaDomain R) :=
  contDiffOn_semiInverseMu_lensRegion k zero_lt_one hR

/-- Smoothness (`C^n`) of `semiInverseLambda k` on `omegaDomain R` (`1 < R`). -/
theorem contDiffOn_semiInverseLambda_omegaDomain (k : ℝ) {n : ℕ∞ω} {R : ℝ} (hR : 1 < R) :
    ContDiffOn ℝ n (semiInverseLambda k) (omegaDomain R) :=
  contDiffOn_semiInverseLambda_lensRegion k zero_lt_one hR

/-- Explicit uniform bound `|semiInverseMu k x| ≤ 4 + |k| / c₂²` on `closedLens c₂ c₁ \ {(0, 0)}`
(`0 < c₂ < c₁`), holding uniformly up to the cusped origin. -/
theorem abs_semiInverseMu_le_of_mem_closedLens_diff_zero (k : ℝ) {c₂ c₁ : ℝ} {x : ℝ × ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hx : x ∈ closedLens c₂ c₁ \ {(0, 0)}) :
    |semiInverseMu k x| ≤ 4 + |k| / c₂ ^ 2 := by
  rcases fst_pos_and_circleParam_mem_Icc_of_mem_closedLens_diff_zero hc₂ hc hx with
    ⟨hx₁, hc_lo, _⟩
  have hcp_pos : 0 < circleParam x := lt_of_lt_of_le hc₂ hc_lo
  have hcsq_le : c₂ ^ 2 ≤ circleParam x ^ 2 := pow_le_pow_left₀ hc₂.le hc_lo 2
  have hcos_le : 4 * Real.cos (polarAngle x) ^ 2 ≤ 4 := by
    nlinarith [Real.cos_sq_le_one (polarAngle x)]
  have hcos_nonneg : 0 ≤ 4 * Real.cos (polarAngle x) ^ 2 := by positivity
  have hk_le : |k / circleParam x ^ 2| ≤ |k| / c₂ ^ 2 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hcp_pos)]
    exact div_le_div_of_nonneg_left (abs_nonneg k) (sq_pos_of_pos hc₂) hcsq_le
  rw [semiInverseMu_eq_circleParam k hx₁]
  calc |4 * Real.cos (polarAngle x) ^ 2 + k / circleParam x ^ 2|
      ≤ |4 * Real.cos (polarAngle x) ^ 2| + |k / circleParam x ^ 2| := abs_add_le _ _
    _ = 4 * Real.cos (polarAngle x) ^ 2 + |k / circleParam x ^ 2| := by
        rw [abs_of_nonneg hcos_nonneg]
    _ ≤ 4 + |k| / c₂ ^ 2 := add_le_add hcos_le hk_le

/-- Explicit uniform bound `|semiInverseMu k x| ≤ 4 + |k| / c₂²` on `lensRegion c₂ c₁`
(`0 < c₂ < c₁`). -/
theorem abs_semiInverseMu_le_of_mem_lensRegion (k : ℝ) {c₂ c₁ : ℝ} {x : ℝ × ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hx : x ∈ lensRegion c₂ c₁) :
    |semiInverseMu k x| ≤ 4 + |k| / c₂ ^ 2 :=
  abs_semiInverseMu_le_of_mem_closedLens_diff_zero k hc₂ hc
    ⟨⟨hx.1.le, hx.2.le⟩, ne_zero_of_mem_lensRegion hc₂ hc hx⟩

/-- Explicit uniform bound `|semiInverseLambda k x| ≤ 8 + |k| / c₂²` on `lensRegion c₂ c₁`
(`0 < c₂ < c₁`). -/
theorem abs_semiInverseLambda_le_of_mem_lensRegion (k : ℝ) {c₂ c₁ : ℝ} {x : ℝ × ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hx : x ∈ lensRegion c₂ c₁) :
    |semiInverseLambda k x| ≤ 8 + |k| / c₂ ^ 2 := by
  have hd_pos : 0 < dslope Real.arctan 0 (x.2 / x.1) := dslope_arctan_pos _
  have hd_le : dslope Real.arctan 0 (x.2 / x.1) ≤ 1 := dslope_arctan_le_one _
  have h1 : |-4 * dslope Real.arctan 0 (x.2 / x.1)| ≤ 4 := by
    rw [abs_mul, abs_of_neg (by norm_num : (-4 : ℝ) < 0), abs_of_pos hd_pos]
    linarith
  have hmu := abs_semiInverseMu_le_of_mem_lensRegion k hc₂ hc hx
  rw [semiInverseLambda_def, sub_eq_add_neg]
  calc |-4 * dslope Real.arctan 0 (x.2 / x.1) + -semiInverseMu k x|
      ≤ |-4 * dslope Real.arctan 0 (x.2 / x.1)| + |-semiInverseMu k x| := abs_add_le _ _
    _ = |-4 * dslope Real.arctan 0 (x.2 / x.1)| + |semiInverseMu k x| := by rw [abs_neg]
    _ ≤ 4 + (4 + |k| / c₂ ^ 2) := add_le_add h1 hmu
    _ = 8 + |k| / c₂ ^ 2 := by ring

/-- Boundedness of the image `semiInverseMu k '' lensRegion c₂ c₁` (`0 < c₂ < c₁`). -/
theorem isBounded_image_semiInverseMu_lensRegion (k : ℝ) {c₂ c₁ : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    Bornology.IsBounded (semiInverseMu k '' lensRegion c₂ c₁) := by
  refine Metric.isBounded_closedBall (x := (0 : ℝ)) (r := 4 + |k| / c₂ ^ 2) |>.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  simpa [Metric.mem_closedBall, Real.dist_eq] using
    abs_semiInverseMu_le_of_mem_lensRegion k hc₂ hc hx

/-- Boundedness of the image `semiInverseLambda k '' lensRegion c₂ c₁` (`0 < c₂ < c₁`). -/
theorem isBounded_image_semiInverseLambda_lensRegion (k : ℝ) {c₂ c₁ : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    Bornology.IsBounded (semiInverseLambda k '' lensRegion c₂ c₁) := by
  refine Metric.isBounded_closedBall (x := (0 : ℝ)) (r := 8 + |k| / c₂ ^ 2) |>.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  simpa [Metric.mem_closedBall, Real.dist_eq] using
    abs_semiInverseLambda_le_of_mem_lensRegion k hc₂ hc hx

/-- Boundedness of the image `semiInverseMu k '' omegaDomain R` (`1 < R`). -/
theorem isBounded_image_semiInverseMu_omegaDomain (k : ℝ) {R : ℝ} (hR : 1 < R) :
    Bornology.IsBounded (semiInverseMu k '' omegaDomain R) :=
  isBounded_image_semiInverseMu_lensRegion k zero_lt_one hR

/-- Boundedness of the image `semiInverseLambda k '' omegaDomain R` (`1 < R`). -/
theorem isBounded_image_semiInverseLambda_omegaDomain (k : ℝ) {R : ℝ} (hR : 1 < R) :
    Bornology.IsBounded (semiInverseLambda k '' omegaDomain R) :=
  isBounded_image_semiInverseLambda_lensRegion k zero_lt_one hR

/-- Exact isotropic Hooke constitutive identity on the entire open right half-plane `{x | 0 < x₁}`
(including the horizontal axis `x₂ = 0` and the shear-nodal lines `x₁ = ±x₂`): the stress generated
by `adDisplacement` with Lamé parameters `(semiInverseLambda k, semiInverseMu k)` equals
`airyStress (realAiryChi k)`. -/
theorem isotropicDisplacementStress_semiInverse_eq_airyStress (k : ℝ) {x : ℝ × ℝ}
    (hx₁ : 0 < x.1) :
    isotropicDisplacementStress (semiInverseLambda k) (semiInverseMu k) adDisplacement x =
      airyStress (realAiryChi k) x := by
  have hr2 : x.1 ^ 2 + x.2 ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hx₁) (sq_nonneg x.2)).ne'
  have hmul_arctan : dslope Real.arctan 0 (x.2 / x.1) * (x.2 / x.1) = polarAngle x := by
    rw [mul_comm, mul_dslope_arctan, polarAngle_def]
  ext α β
  fin_cases α <;> fin_cases β
  · change isotropicDisplacementStress (semiInverseLambda k) (semiInverseMu k) adDisplacement x
        0 0 = airyStress (realAiryChi k) x 0 0
    rw [isotropicDisplacementStress_apply, isotropicStress_zero_zero,
      linearStrain_adDisplacement_zero_zero, linearStrain_adDisplacement_one_one hx₁.ne',
      airyStress_realAiryChi_zero_zero_cartesian k hx₁.ne', semiInverseLambda_def,
      semiInverseMu_def]
    have hcalc : (-4 * dslope Real.arctan 0 (x.2 / x.1) -
          4 * (x.1 ^ 2 + x.2 ^ 2 + k) * x.1 ^ 2 / (x.1 ^ 2 + x.2 ^ 2) ^ 2) * (0 + x.2 / x.1) +
        2 * (4 * (x.1 ^ 2 + x.2 ^ 2 + k) * x.1 ^ 2 / (x.1 ^ 2 + x.2 ^ 2) ^ 2) * 0 =
      -4 * (dslope Real.arctan 0 (x.2 / x.1) * (x.2 / x.1)) -
        4 * x.1 * x.2 * (x.1 ^ 2 + x.2 ^ 2 + k) / (x.1 ^ 2 + x.2 ^ 2) ^ 2 := by
      field_simp [hx₁.ne', hr2]
      ring
    rw [hcalc, hmul_arctan]
  · change isotropicDisplacementStress (semiInverseLambda k) (semiInverseMu k) adDisplacement x
        0 1 = airyStress (realAiryChi k) x 0 1
    rw [isotropicDisplacementStress_apply, isotropicStress_zero_one,
      linearStrain_adDisplacement_zero_one hx₁.ne',
      airyStress_realAiryChi_zero_one_cartesian k hx₁.ne', semiInverseMu_def]
    field_simp [hx₁.ne', hr2]
  · change isotropicDisplacementStress (semiInverseLambda k) (semiInverseMu k) adDisplacement x
        1 0 = airyStress (realAiryChi k) x 1 0
    rw [isotropicDisplacementStress_apply, isotropicStress_one_zero,
      linearStrain_adDisplacement_one_zero hx₁.ne',
      airyStress_realAiryChi_one_zero_cartesian k hx₁.ne', semiInverseMu_def]
    field_simp [hx₁.ne', hr2]
  · change isotropicDisplacementStress (semiInverseLambda k) (semiInverseMu k) adDisplacement x
        1 1 = airyStress (realAiryChi k) x 1 1
    rw [isotropicDisplacementStress_apply, isotropicStress_one_one,
      linearStrain_adDisplacement_zero_zero, linearStrain_adDisplacement_one_one hx₁.ne',
      airyStress_realAiryChi_one_one_cartesian k hx₁.ne', semiInverseLambda_def,
      semiInverseMu_def]
    have hcalc : (-4 * dslope Real.arctan 0 (x.2 / x.1) -
          4 * (x.1 ^ 2 + x.2 ^ 2 + k) * x.1 ^ 2 / (x.1 ^ 2 + x.2 ^ 2) ^ 2) * (0 + x.2 / x.1) +
        2 * (4 * (x.1 ^ 2 + x.2 ^ 2 + k) * x.1 ^ 2 / (x.1 ^ 2 + x.2 ^ 2) ^ 2) * (x.2 / x.1) =
      -4 * (dslope Real.arctan 0 (x.2 / x.1) * (x.2 / x.1)) +
        4 * x.1 * x.2 * (x.1 ^ 2 + x.2 ^ 2 + k) / (x.1 ^ 2 + x.2 ^ 2) ^ 2 := by
      field_simp [hx₁.ne', hr2]
      ring
    rw [hcalc, hmul_arctan]

/-- Zero-body-force equilibrium of `isotropicDisplacementStress (semiInverseLambda k)
(semiInverseMu k) adDisplacement` on `{x | 0 < x₁}`. -/
theorem isInEquilibrium_semiInverse_adDisplacement (k : ℝ) :
    IsInEquilibrium
      (isotropicDisplacementStress (semiInverseLambda k) (semiInverseMu k) adDisplacement)
      {x : ℝ × ℝ | 0 < x.1} := by
  rw [isInEquilibrium_iff]
  intro x hx₁
  have hnhds : {y : ℝ × ℝ | 0 < y.1} ∈ 𝓝 x := isOpen_rightHalfPlane.mem_nhds hx₁
  have hev : ∀ α β : Fin 2,
      (fun y ↦ isotropicDisplacementStress (semiInverseLambda k) (semiInverseMu k)
        adDisplacement y α β) =ᶠ[𝓝 x]
      (fun y ↦ airyStress (realAiryChi k) y α β) := fun α β ↦ by
    filter_upwards [hnhds] with y hy
    rw [isotropicDisplacementStress_semiInverse_eq_airyStress k hy]
  have hdiv : stressDiv
      (isotropicDisplacementStress (semiInverseLambda k) (semiInverseMu k) adDisplacement) x =
      stressDiv (airyStress (realAiryChi k)) x := by
    ext
    · simp only [stressDiv_fst, partialDeriv_congr_of_eventuallyEq (hev 0 0) 0,
        partialDeriv_congr_of_eventuallyEq (hev 0 1) 1]
    · simp only [stressDiv_snd, partialDeriv_congr_of_eventuallyEq (hev 1 0) 0,
        partialDeriv_congr_of_eventuallyEq (hev 1 1) 1]
  rw [hdiv]
  exact (isInEquilibrium_iff _ _).mp (isInEquilibrium_airyStress_realAiryChi k) x hx₁

/-- Zero-body-force equilibrium of the semi-inverse displacement stress on `lensRegion c₂ c₁`
(`0 < c₂ < c₁`). -/
theorem isInEquilibrium_semiInverse_adDisplacement_lensRegion (k : ℝ) {c₂ c₁ : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    IsInEquilibrium
      (isotropicDisplacementStress (semiInverseLambda k) (semiInverseMu k) adDisplacement)
      (lensRegion c₂ c₁) :=
  (isInEquilibrium_iff _ _).mpr fun x hx ↦
    (isInEquilibrium_iff _ _).mp (isInEquilibrium_semiInverse_adDisplacement k) x
      (fst_pos_of_mem_lensRegion hc₂ hc hx)

/-- Zero-body-force equilibrium of the semi-inverse displacement stress on `omegaDomain R`
(`1 < R`). -/
theorem isInEquilibrium_semiInverse_adDisplacement_omegaDomain (k : ℝ) {R : ℝ} (hR : 1 < R) :
    IsInEquilibrium
      (isotropicDisplacementStress (semiInverseLambda k) (semiInverseMu k) adDisplacement)
      (omegaDomain R) :=
  isInEquilibrium_semiInverse_adDisplacement_lensRegion k zero_lt_one hR

/-- Pointwise satisfaction of the inhomogeneous Navier PDEs by `adDisplacement` with Lamé
parameters `(semiInverseLambda k, semiInverseMu k)` at every `x` in `{x | 0 < x₁}`. -/
theorem navierOperator_semiInverse_adDisplacement (k : ℝ) {x : ℝ × ℝ}
    (hx₁ : 0 < x.1) (α : Fin 2) :
    navierOperator (semiInverseLambda k) (semiInverseMu k) adDisplacement x α = 0 :=
  (isInEquilibrium_isotropicDisplacementStress_iff isOpen_rightHalfPlane
    (contDiffOn_semiInverseLambda k (n := 1)) (contDiffOn_semiInverseMu k (n := 1))
    (contDiffOn_adDisplacement_rightHalfPlane (n := 2))).mp
      (isInEquilibrium_semiInverse_adDisplacement k) x hx₁ α

/-- Satisfaction of the inhomogeneous Navier PDEs on `omegaDomain R` (`1 < R`). -/
theorem navierOperator_semiInverse_adDisplacement_omegaDomain (k : ℝ) {R : ℝ} (hR : 1 < R)
    {x : ℝ × ℝ} (hx : x ∈ omegaDomain R) (α : Fin 2) :
    navierOperator (semiInverseLambda k) (semiInverseMu k) adDisplacement x α = 0 :=
  navierOperator_semiInverse_adDisplacement k (fst_pos_of_mem_lensRegion zero_lt_one hR hx) α

/-! ### 4. Strong Ellipticity Dichotomy, Compressibility, and Boundary-Value Problem Summary -/

/-- Strict positivity `0 < semiInverseMu k x` on `{x | 0 < x₁}` whenever `0 ≤ k`. -/
theorem semiInverseMu_pos {k : ℝ} {x : ℝ × ℝ} (hk : 0 ≤ k) (hx₁ : 0 < x.1) :
    0 < semiInverseMu k x := by
  rw [semiInverseMu_def]
  have hr2 : 0 < x.1 ^ 2 + x.2 ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hx₁) (sq_nonneg x.2)
  have hrk : 0 < x.1 ^ 2 + x.2 ^ 2 + k := by linarith
  positivity

/-- At `k = 0`, `semiInverseMu 0 x = 4 cos² θ` on `{x | 0 < x₁}`. -/
theorem semiInverseMu_zero_eq_polar {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    semiInverseMu 0 x = 4 * Real.cos (polarAngle x) ^ 2 := by
  have hr2 : polarRadius x ^ 2 ≠ 0 := pow_ne_zero 2 (polarRadius_pos_of_fst_pos hx₁).ne'
  rw [semiInverseMu_eq_polar 0 hx₁, add_zero, div_self hr2, mul_one]

private theorem polarAngle_eq_zero_iff {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    polarAngle x = 0 ↔ x.2 = 0 := by
  rw [polarAngle_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have htan : Real.tan (Real.arctan (x.2 / x.1)) = Real.tan 0 := congrArg Real.tan h
  rw [Real.tan_arctan, Real.tan_zero, div_eq_zero_iff] at htan
  exact htan.resolve_right hx₁.ne'

private theorem sin_polarAngle_ne_zero {x : ℝ × ℝ} (hx₁ : 0 < x.1) (hx₂ : x.2 ≠ 0) :
    Real.sin (polarAngle x) ≠ 0 := by
  intro hsin
  have h := polarRadius_mul_sin_polarAngle hx₁
  rw [hsin, mul_zero] at h
  exact hx₂ h.symm

private theorem sin_div_lt_one_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    Real.sin u / u < 1 := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · have hpos' : 0 < -u := neg_pos.mpr hneg
    have hdiv : Real.sin u / u = Real.sin (-u) / (-u) := by
      rw [Real.sin_neg, neg_div_neg_eq]
    rw [hdiv]
    exact (div_lt_one hpos').mpr (Real.sin_lt hpos')
  · exact (div_lt_one hpos).mpr (Real.sin_lt hpos)

/-- At `k = 0`, for `0 < x₁` and `x₂ ≠ 0`,
`λ + 2 μ = 4 cos θ (cos θ - θ / sin θ)`. -/
theorem semiInverseLambda_zero_add_two_mu_eq_polar {x : ℝ × ℝ} (hx₁ : 0 < x.1) (hx₂ : x.2 ≠ 0) :
    semiInverseLambda 0 x + 2 * semiInverseMu 0 x =
      4 * Real.cos (polarAngle x) * (Real.cos (polarAngle x) -
        polarAngle x / Real.sin (polarAngle x)) := by
  rw [semiInverseLambda_add_two_mu 0 hx₁, dslope_arctan_div_eq_polarAngle_mul_cot hx₁ hx₂,
    semiInverseMu_zero_eq_polar hx₁, Real.cot_eq_cos_div_sin]
  ring

/-- Trigonometric double-angle factorization
`λ + 2 μ = 4 θ cot θ (sin(2 θ) / (2 θ) - 1)` at `k = 0` for `0 < x₁` and `x₂ ≠ 0`. -/
theorem semiInverseLambda_zero_add_two_mu_eq_cot_sin_two_mul {x : ℝ × ℝ}
    (hx₁ : 0 < x.1) (hx₂ : x.2 ≠ 0) :
    semiInverseLambda 0 x + 2 * semiInverseMu 0 x =
      4 * polarAngle x * Real.cot (polarAngle x) *
        (Real.sin (2 * polarAngle x) / (2 * polarAngle x) - 1) := by
  have hθ : polarAngle x ≠ 0 := mt (polarAngle_eq_zero_iff hx₁).mp hx₂
  have hsin : Real.sin (polarAngle x) ≠ 0 := sin_polarAngle_ne_zero hx₁ hx₂
  rw [semiInverseLambda_zero_add_two_mu_eq_polar hx₁ hx₂, Real.cot_eq_cos_div_sin,
    Real.sin_two_mul]
  field_simp [hθ, hsin]

/-- Strict negativity `semiInverseLambda 0 x + 2 * semiInverseMu 0 x < 0` on `0 < x₁` with
`x₂ ≠ 0`. -/
theorem semiInverseLambda_zero_add_two_mu_neg_of_snd_ne_zero {x : ℝ × ℝ}
    (hx₁ : 0 < x.1) (hx₂ : x.2 ≠ 0) :
    semiInverseLambda 0 x + 2 * semiInverseMu 0 x < 0 := by
  have hθ : polarAngle x ≠ 0 := mt (polarAngle_eq_zero_iff hx₁).mp hx₂
  have hcot_pos : 0 < polarAngle x * Real.cot (polarAngle x) := by
    rw [← dslope_arctan_div_eq_polarAngle_mul_cot hx₁ hx₂]
    exact dslope_arctan_pos _
  have hsin_lt : Real.sin (2 * polarAngle x) / (2 * polarAngle x) - 1 < 0 :=
    sub_neg.mpr (sin_div_lt_one_of_ne_zero (mul_ne_zero two_ne_zero hθ))
  rw [semiInverseLambda_zero_add_two_mu_eq_cot_sin_two_mul hx₁ hx₂]
  have h4pos : 0 < 4 * polarAngle x * Real.cot (polarAngle x) := by linarith
  exact mul_neg_of_pos_of_neg h4pos hsin_lt

/-- Along the horizontal axis `x₂ = 0` (`x₁ ≠ 0`), `semiInverseLambda 0 + 2 * semiInverseMu 0`
vanishes identically. -/
@[simp] theorem semiInverseLambda_zero_add_two_mu_snd_zero {x₁ : ℝ} (hx₁ : x₁ ≠ 0) :
    semiInverseLambda 0 (x₁, 0) + 2 * semiInverseMu 0 (x₁, 0) = 0 := by
  rw [semiInverseLambda_snd_zero 0 hx₁, semiInverseMu_snd_zero 0 hx₁]
  field_simp [hx₁]
  ring

/-- Repaired sign theorem at `k = 0`: on the entire open right half-plane `{x | 0 < x₁}`,
`semiInverseLambda 0 x + 2 * semiInverseMu 0 x ≤ 0`. -/
theorem semiInverseLambda_zero_add_two_mu_nonpos {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    semiInverseLambda 0 x + 2 * semiInverseMu 0 x ≤ 0 := by
  rcases eq_or_ne x.2 0 with hx₂ | hx₂
  · rw [← Prod.eta x, hx₂, semiInverseLambda_zero_add_two_mu_snd_zero hx₁.ne']
  · exact (semiInverseLambda_zero_add_two_mu_neg_of_snd_ne_zero hx₁ hx₂).le

/-- Sharp strict-negativity characterization at `k = 0` on `{x | 0 < x₁}`:
`semiInverseLambda 0 x + 2 * semiInverseMu 0 x < 0` holds if and only if `x₂ ≠ 0`. -/
theorem semiInverseLambda_zero_add_two_mu_lt_zero_iff {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    semiInverseLambda 0 x + 2 * semiInverseMu 0 x < 0 ↔ x.2 ≠ 0 := by
  refine ⟨fun hlt hx₂ ↦ ?_, semiInverseLambda_zero_add_two_mu_neg_of_snd_ne_zero hx₁⟩
  rw [← Prod.eta x, hx₂, semiInverseLambda_zero_add_two_mu_snd_zero hx₁.ne'] at hlt
  exact lt_irrefl 0 hlt

/-- Sharp vanishing characterization at `k = 0` on `{x | 0 < x₁}`:
`semiInverseLambda 0 x + 2 * semiInverseMu 0 x = 0` holds if and only if `x₂ = 0`. -/
theorem semiInverseLambda_zero_add_two_mu_eq_zero_iff {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    semiInverseLambda 0 x + 2 * semiInverseMu 0 x = 0 ↔ x.2 = 0 := by
  refine ⟨fun heq ↦ ?_, fun hx₂ ↦ ?_⟩
  · by_contra hx₂
    exact (semiInverseLambda_zero_add_two_mu_neg_of_snd_ne_zero hx₁ hx₂).ne heq
  · rw [← Prod.eta x, hx₂, semiInverseLambda_zero_add_two_mu_snd_zero hx₁.ne']

/-- Concrete interior counterexample on `omegaDomain R` (`1 < R`) at `k = 0`: the point
`(1 + R, 0) ∈ omegaDomain R` satisfies `λ + 2 μ = 0`, refuting strict negativity `λ + 2 μ < 0`
along the horizontal axis inside `omegaDomain R`. -/
theorem semiInverseLambda_zero_add_two_mu_midOmegaPoint {R : ℝ} (hR : 1 < R) :
    (1 + R, (0 : ℝ)) ∈ omegaDomain R ∧
      semiInverseLambda 0 (1 + R, 0) + 2 * semiInverseMu 0 (1 + R, 0) = 0 ∧
      ¬ (semiInverseLambda 0 (1 + R, 0) + 2 * semiInverseMu 0 (1 + R, 0) < 0) := by
  have hx₁ : (1 + R : ℝ) ≠ 0 := by linarith
  have hz := semiInverseLambda_zero_add_two_mu_snd_zero hx₁
  exact ⟨one_add_zero_mem_omegaDomain hR, hz, by rw [hz]; exact lt_irrefl 0⟩

/-- At `k = 0`, strong ellipticity `0 < μ(x) (λ(x) + 2 μ(x))` fails at every point of the open
right half-plane `{x | 0 < x₁}`. -/
theorem not_isStronglyEllipticAt_semiInverse_zero {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    ¬ IsStronglyEllipticAt (semiInverseLambda 0) (semiInverseMu 0) x := by
  rw [isStronglyEllipticAt_iff, not_lt]
  exact mul_nonpos_of_nonneg_of_nonpos
    (semiInverseMu_pos le_rfl hx₁).le (semiInverseLambda_zero_add_two_mu_nonpos hx₁)

/-- Failure of strong ellipticity on `lensRegion c₂ c₁` (`0 < c₂ < c₁`) at `k = 0`. -/
theorem not_isStronglyEllipticOn_semiInverse_zero_lensRegion {c₂ c₁ : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    ¬ IsStronglyEllipticOn (semiInverseLambda 0) (semiInverseMu 0) (lensRegion c₂ c₁) := by
  intro hse
  have hmem := add_zero_mem_lensRegion hc₂ hc
  exact not_isStronglyEllipticAt_semiInverse_zero (fst_pos_of_mem_lensRegion hc₂ hc hmem)
    ((isStronglyEllipticOn_iff _ _ _).mp hse _ hmem)

/-- Failure of strong ellipticity on `omegaDomain R` (`1 < R`) at `k = 0`. -/
theorem not_isStronglyEllipticOn_semiInverse_zero_omegaDomain {R : ℝ} (hR : 1 < R) :
    ¬ IsStronglyEllipticOn (semiInverseLambda 0) (semiInverseMu 0) (omegaDomain R) :=
  not_isStronglyEllipticOn_semiInverse_zero_lensRegion zero_lt_one hR

/-- Foliation representation of `λ + 2 μ` on `{x | 0 < x₁}` in terms of `circleParam x`. -/
theorem semiInverseLambda_add_two_mu_eq_circleParam (k : ℝ) {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    semiInverseLambda k x + 2 * semiInverseMu k x =
      -4 * dslope Real.arctan 0 (x.2 / x.1) + 4 * Real.cos (polarAngle x) ^ 2 +
        k / circleParam x ^ 2 := by
  rw [semiInverseLambda_add_two_mu k hx₁, semiInverseMu_eq_circleParam k hx₁, add_assoc]

/-- Circle identity `λ + 2 μ = 4 cos θ (cos θ - θ / sin θ) + k / c²` on `circleSet c \ {(0, 0)}`
(`0 < c`, `x₂ ≠ 0`). -/
theorem semiInverseLambda_add_two_mu_of_mem_circleSet_cos (k : ℝ) {c : ℝ} {x : ℝ × ℝ}
    (hc : 0 < c) (hx : x ∈ circleSet c \ {(0, 0)}) (hx₂ : x.2 ≠ 0) :
    semiInverseLambda k x + 2 * semiInverseMu k x =
      4 * Real.cos (polarAngle x) * (Real.cos (polarAngle x) -
        polarAngle x / Real.sin (polarAngle x)) + k / c ^ 2 := by
  rcases (mem_circleSet_iff_circleParam hx.2 hc).mp hx.1 with ⟨hx₁, hparam⟩
  have h0 := semiInverseLambda_zero_add_two_mu_eq_polar hx₁ hx₂
  rw [semiInverseLambda_add_two_mu 0 hx₁, semiInverseMu_zero_eq_polar hx₁] at h0
  rw [semiInverseLambda_add_two_mu_eq_circleParam k hx₁, hparam, h0]

/-- Circle identity `λ + 2 μ = 4 θ cot θ (sin(2 θ) / (2 θ) - 1) + k / c²` on
`circleSet c \ {(0, 0)}` (`0 < c`, `x₂ ≠ 0`). -/
theorem semiInverseLambda_add_two_mu_of_mem_circleSet (k : ℝ) {c : ℝ} {x : ℝ × ℝ}
    (hc : 0 < c) (hx : x ∈ circleSet c \ {(0, 0)}) (hx₂ : x.2 ≠ 0) :
    semiInverseLambda k x + 2 * semiInverseMu k x =
      4 * polarAngle x * Real.cot (polarAngle x) *
        (Real.sin (2 * polarAngle x) / (2 * polarAngle x) - 1) + k / c ^ 2 := by
  rcases (mem_circleSet_iff_circleParam hx.2 hc).mp hx.1 with ⟨hx₁, hparam⟩
  have h0 := semiInverseLambda_zero_add_two_mu_eq_cot_sin_two_mul hx₁ hx₂
  rw [semiInverseLambda_add_two_mu 0 hx₁, semiInverseMu_zero_eq_polar hx₁] at h0
  rw [semiInverseLambda_add_two_mu_eq_circleParam k hx₁, hparam, h0]

/-- Strict lower bound `-4 < -4 dslope arctan 0 (x₂ / x₁) + 4 cos² θ` on `{x | 0 < x₁}`. -/
theorem neg_four_lt_dslope_arctan_add_cos_sq {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    -4 < -4 * dslope Real.arctan 0 (x.2 / x.1) + 4 * Real.cos (polarAngle x) ^ 2 := by
  have hd : -4 ≤ -4 * dslope Real.arctan 0 (x.2 / x.1) := by
    linarith [dslope_arctan_le_one (x.2 / x.1)]
  have hcos : 0 < Real.cos (polarAngle x) :=
    (mul_pos_iff_of_pos_left (polarRadius_pos_of_fst_pos hx₁)).mp
      (by rwa [polarRadius_mul_cos_polarAngle hx₁])
  have hcsq : 0 < 4 * Real.cos (polarAngle x) ^ 2 := by positivity
  linarith

/-- Whenever `0 < x₁`, `circleParam x ≤ c₁` (`0 < c₁`), and `4 c₁² ≤ k`, the longitudinal modulus
satisfies `0 < semiInverseLambda k x + 2 * semiInverseMu k x`. -/
theorem semiInverseLambda_add_two_mu_pos_of_circleParam_le {c₁ k : ℝ} {x : ℝ × ℝ}
    (hx₁ : 0 < x.1) (hc₁_le : circleParam x ≤ c₁) (hk : 4 * c₁ ^ 2 ≤ k) :
    0 < semiInverseLambda k x + 2 * semiInverseMu k x := by
  have hcp_pos : 0 < circleParam x := by
    rw [circleParam_def]
    have hr2 : 0 < x.1 ^ 2 + x.2 ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hx₁) (sq_nonneg x.2)
    positivity
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le hcp_pos hc₁_le
  have hsq_le : circleParam x ^ 2 ≤ c₁ ^ 2 := pow_le_pow_left₀ hcp_pos.le hc₁_le 2
  have hk_nonneg : 0 ≤ k := by nlinarith [sq_nonneg c₁]
  have hk_div : 4 ≤ k / circleParam x ^ 2 := by
    calc (4 : ℝ) = 4 * c₁ ^ 2 / c₁ ^ 2 := by field_simp [hc₁_pos.ne']
      _ ≤ k / c₁ ^ 2 := div_le_div_of_nonneg_right hk (sq_nonneg c₁)
      _ ≤ k / circleParam x ^ 2 :=
          div_le_div_of_nonneg_left hk_nonneg (sq_pos_of_pos hcp_pos) hsq_le
  have hbase := neg_four_lt_dslope_arctan_add_cos_sq hx₁
  rw [semiInverseLambda_add_two_mu_eq_circleParam k hx₁]
  linarith

/-- On the punctured closed lens `closedLens c₂ c₁ \ {(0, 0)}` (`0 < c₂ < c₁`), choosing
`4 c₁² ≤ k` ensures `0 < semiInverseLambda k x + 2 * semiInverseMu k x`. -/
theorem semiInverseLambda_add_two_mu_pos_closedLens_diff_zero {c₂ c₁ k : ℝ} {x : ℝ × ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hk : 4 * c₁ ^ 2 ≤ k)
    (hx : x ∈ closedLens c₂ c₁ \ {(0, 0)}) :
    0 < semiInverseLambda k x + 2 * semiInverseMu k x := by
  rcases fst_pos_and_circleParam_mem_Icc_of_mem_closedLens_diff_zero hc₂ hc hx with
    ⟨hx₁, _, hc_hi⟩
  exact semiInverseLambda_add_two_mu_pos_of_circleParam_le hx₁ hc_hi hk

/-- Strong ellipticity on `closedLens c₂ c₁ \ {(0, 0)}` (`0 < c₂ < c₁`) whenever `4 c₁² ≤ k`. -/
theorem isStronglyEllipticOn_semiInverse_closedLens_diff_zero {c₂ c₁ k : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hk : 4 * c₁ ^ 2 ≤ k) :
    IsStronglyEllipticOn (semiInverseLambda k) (semiInverseMu k)
      (closedLens c₂ c₁ \ {(0, 0)}) := by
  have hk_nonneg : 0 ≤ k := by nlinarith [sq_nonneg c₁]
  rw [isStronglyEllipticOn_iff]
  intro x hx
  rcases fst_pos_and_circleParam_mem_Icc_of_mem_closedLens_diff_zero hc₂ hc hx with ⟨hx₁, _, _⟩
  rw [isStronglyEllipticAt_iff]
  exact mul_pos (semiInverseMu_pos hk_nonneg hx₁)
    (semiInverseLambda_add_two_mu_pos_closedLens_diff_zero hc₂ hc hk hx)

/-- On the open cusped lens `lensRegion c₂ c₁` (`0 < c₂ < c₁`), choosing `4 c₁² ≤ k` ensures
`0 < semiInverseLambda k x + 2 * semiInverseMu k x` everywhere on `lensRegion c₂ c₁`. -/
theorem semiInverseLambda_add_two_mu_pos_lensRegion {c₂ c₁ k : ℝ} {x : ℝ × ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hk : 4 * c₁ ^ 2 ≤ k) (hx : x ∈ lensRegion c₂ c₁) :
    0 < semiInverseLambda k x + 2 * semiInverseMu k x :=
  semiInverseLambda_add_two_mu_pos_closedLens_diff_zero hc₂ hc hk
    ⟨⟨hx.1.le, hx.2.le⟩, ne_zero_of_mem_lensRegion hc₂ hc hx⟩

/-- Strong ellipticity on `lensRegion c₂ c₁` (`0 < c₂ < c₁`) whenever `4 c₁² ≤ k`. -/
theorem isStronglyEllipticOn_semiInverse_lensRegion {c₂ c₁ k : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hk : 4 * c₁ ^ 2 ≤ k) :
    IsStronglyEllipticOn (semiInverseLambda k) (semiInverseMu k) (lensRegion c₂ c₁) :=
  (isStronglyEllipticOn_iff _ _ _).mpr fun x hx ↦
    (isStronglyEllipticOn_iff _ _ _).mp
      (isStronglyEllipticOn_semiInverse_closedLens_diff_zero hc₂ hc hk) x
      ⟨⟨hx.1.le, hx.2.le⟩, ne_zero_of_mem_lensRegion hc₂ hc hx⟩

/-- On `omegaDomain R` (`1 < R`), choosing `4 R² ≤ k` ensures
`0 < semiInverseLambda k x + 2 * semiInverseMu k x` everywhere on `omegaDomain R`. -/
theorem semiInverseLambda_add_two_mu_pos_omegaDomain {R k : ℝ}
    (hR : 1 < R) (hk : 4 * R ^ 2 ≤ k) {x : ℝ × ℝ} (hx : x ∈ omegaDomain R) :
    0 < semiInverseLambda k x + 2 * semiInverseMu k x :=
  semiInverseLambda_add_two_mu_pos_lensRegion zero_lt_one hR hk hx

/-- Strong ellipticity on `omegaDomain R` (`1 < R`) whenever `4 R² ≤ k`. -/
theorem isStronglyEllipticOn_semiInverse_omegaDomain {R k : ℝ}
    (hR : 1 < R) (hk : 4 * R ^ 2 ≤ k) :
    IsStronglyEllipticOn (semiInverseLambda k) (semiInverseMu k) (omegaDomain R) :=
  isStronglyEllipticOn_semiInverse_lensRegion zero_lt_one hR hk

/-- Existence of a positive threshold `K > 0` (`K = 4 R²`) such that for every `k ≥ K`,
`λ + 2 μ > 0` and `(semiInverseLambda k, semiInverseMu k)` is strongly elliptic on
`omegaDomain R` (`1 < R`). -/
theorem exists_pos_threshold_isStronglyEllipticOn_omegaDomain {R : ℝ} (hR : 1 < R) :
    ∃ K > 0, ∀ k ≥ K,
      (∀ x ∈ omegaDomain R, 0 < semiInverseLambda k x + 2 * semiInverseMu k x) ∧
        IsStronglyEllipticOn (semiInverseLambda k) (semiInverseMu k) (omegaDomain R) :=
  ⟨4 * R ^ 2, by positivity, fun _ hk ↦
    ⟨fun _ hx ↦ semiInverseLambda_add_two_mu_pos_omegaDomain hR hk hx,
      isStronglyEllipticOn_semiInverse_omegaDomain hR hk⟩⟩

/-- Compressibility `ν(x) ≠ 1 / 2` of the nonhomogeneous elastic material
`(semiInverseLambda k, semiInverseMu k)` at every point of `{x | 0 < x₁}` for `0 ≤ k`. -/
theorem poissonOfLame_semiInverse_ne_half {k : ℝ} {x : ℝ × ℝ} (hk : 0 ≤ k) (hx₁ : 0 < x.1) :
    poissonOfLame (semiInverseLambda k x) (semiInverseMu k x) ≠ 1 / 2 :=
  poissonOfLame_ne_half (semiInverseMu_pos hk hx₁).ne' (semiInverseLambda_add_mu_neg k hx₁).ne

/-- Whenever `0 ≤ k`, `0 < x₁`, and `(semiInverseLambda k, semiInverseMu k)` is strongly elliptic at
`x`, Poisson's ratio satisfies `1 < poissonOfLame (semiInverseLambda k x) (semiInverseMu k x)`. -/
theorem one_lt_poissonOfLame_semiInverse {k : ℝ} {x : ℝ × ℝ} (hk : 0 ≤ k) (hx₁ : 0 < x.1)
    (hse : IsStronglyEllipticAt (semiInverseLambda k) (semiInverseMu k) x) :
    1 < poissonOfLame (semiInverseLambda k x) (semiInverseMu k x) := by
  have hmu : 0 < semiInverseMu k x := semiInverseMu_pos hk hx₁
  have hlong : 0 < semiInverseLambda k x + 2 * semiInverseMu k x :=
    (mul_pos_iff_of_pos_left hmu).mp ((isStronglyEllipticAt_iff _ _ _).mp hse)
  have hden : 2 * (semiInverseLambda k x + semiInverseMu k x) < 0 := by
    linarith [semiInverseLambda_add_mu_neg k hx₁]
  rw [poissonOfLame_def, lt_div_iff_of_neg hden]
  linarith

/-- Whenever `0 ≤ k`, `0 < x₁`, and `(semiInverseLambda k, semiInverseMu k)` is strongly elliptic at
`x`, Poisson's ratio lies in the strong-ellipticity range `ν < 1 / 2 ∨ 1 < ν`. -/
theorem poissonOfLame_semiInverse_range {k : ℝ} {x : ℝ × ℝ} (hk : 0 ≤ k) (hx₁ : 0 < x.1)
    (hse : IsStronglyEllipticAt (semiInverseLambda k) (semiInverseMu k) x) :
    poissonOfLame (semiInverseLambda k x) (semiInverseMu k x) < 1 / 2 ∨
      1 < poissonOfLame (semiInverseLambda k x) (semiInverseMu k x) :=
  Or.inr (one_lt_poissonOfLame_semiInverse hk hx₁ hse)

/-- Complete semi-inverse boundary-value problem summary on `omegaDomain R` (`1 < R`) for
`4 R² ≤ k`: the nonhomogeneous Lamé parameters `(semiInverseLambda k, semiInverseMu k)` are `C^∞`,
uniformly bounded, compressible (`ν ≠ 1 / 2`), and strongly elliptic on `omegaDomain R`; the
Artstein–Dafermos displacement field `adDisplacement` is `C^∞` on `omegaDomain R`, satisfies
zero-body-force equilibrium and the inhomogeneous Navier equations on `omegaDomain R`, realizes the
distinct rigid-body displacements `circleDisplacement 1` and `circleDisplacement R` along the inner
and outer punctured boundary circles, and exhibits circle-dependent origin limits `(0, c)` for every
`c ∈ [1, R]` with no limit at `(0, 0)` within `omegaDomain R`. -/
theorem semiInverse_bvp_solution_omegaDomain {R k : ℝ} (hR : 1 < R) (hk : 4 * R ^ 2 ≤ k) :
    ContDiffOn ℝ ∞ (semiInverseLambda k) (omegaDomain R) ∧
      ContDiffOn ℝ ∞ (semiInverseMu k) (omegaDomain R) ∧
      Bornology.IsBounded (semiInverseLambda k '' omegaDomain R) ∧
      Bornology.IsBounded (semiInverseMu k '' omegaDomain R) ∧
      IsStronglyEllipticOn (semiInverseLambda k) (semiInverseMu k) (omegaDomain R) ∧
      (∀ x ∈ omegaDomain R,
        poissonOfLame (semiInverseLambda k x) (semiInverseMu k x) ≠ 1 / 2) ∧
      ContDiffOn ℝ ∞ adDisplacement (omegaDomain R) ∧
      IsInEquilibrium
        (isotropicDisplacementStress (semiInverseLambda k) (semiInverseMu k) adDisplacement)
        (omegaDomain R) ∧
      (∀ x ∈ omegaDomain R, ∀ α : Fin 2,
        navierOperator (semiInverseLambda k) (semiInverseMu k) adDisplacement x α = 0) ∧
      (∀ x ∈ circleSet 1 \ {(0, 0)}, adDisplacement x = circleDisplacement 1 x) ∧
      (∀ x ∈ circleSet R \ {(0, 0)}, adDisplacement x = circleDisplacement R x) ∧
      (∀ c ∈ Set.Icc 1 R,
        Tendsto adDisplacement (nhdsWithin (0, 0) (circleSet c \ {(0, 0)})) (nhds (0, c))) ∧
      ¬ ∃ w : ℝ × ℝ, Tendsto adDisplacement (nhdsWithin (0, 0) (omegaDomain R)) (nhds w) := by
  have hk_nonneg : 0 ≤ k := by nlinarith [sq_nonneg R]
  have hR_ne : R ≠ 0 := (zero_lt_one.trans hR).ne'
  refine ⟨contDiffOn_semiInverseLambda_omegaDomain k hR,
    contDiffOn_semiInverseMu_omegaDomain k hR,
    isBounded_image_semiInverseLambda_omegaDomain k hR,
    isBounded_image_semiInverseMu_omegaDomain k hR,
    isStronglyEllipticOn_semiInverse_omegaDomain hR hk,
    fun x hx ↦ poissonOfLame_semiInverse_ne_half hk_nonneg
      (fst_pos_of_mem_lensRegion zero_lt_one hR hx),
    contDiffOn_adDisplacement_omegaDomain hR,
    isInEquilibrium_semiInverse_adDisplacement_omegaDomain k hR,
    fun x hx α ↦ navierOperator_semiInverse_adDisplacement_omegaDomain k hR hx α,
    fun x hx ↦ adDisplacement_eq_circleDisplacement one_ne_zero hx,
    fun x hx ↦ adDisplacement_eq_circleDisplacement hR_ne hx,
    fun c hc ↦ tendsto_adDisplacement_circleSet (zero_lt_one.trans_le hc.1),
    not_exists_tendsto_adDisplacement_omegaDomain hR⟩

end Papers.arxiv_2409_07954

end
