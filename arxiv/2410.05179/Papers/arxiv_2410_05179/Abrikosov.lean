module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mia Kyler, Eugene B. Kolomeisky,
   "Sarma-Bogomol'nyi equations in superconductivity", arXiv:2410.05179 (v2),
   https://arxiv.org/abs/2410.05179v2, DOI: https://doi.org/10.1007/s10948-025-07071-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05179.GinzburgLandau
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Abrikosov Vortex Ansatz, Flux Quantization, and Abrikosov Equations

Formalizes Section III ("Abrikosov equations", `sarma4.tex:103–170`) of Kyler and Kolomeisky,
*Sarma-Bogomol'nyi equations in superconductivity* (`arXiv:2410.05179v2`):

* Cylindrical coordinates $(\rho, \varphi, z)$ and cylindrical basis vectors
  $\mathbf{e}_\varphi, \mathbf{e}_z$ (`cylRadius`, `cylUnitPhi`, `cylUnitZ`).
* Eq. (11) (`\label{single-valuedness}`, `sarma4.tex:112–115`): single-valuedness of
  $\Psi = \sqrt{n_0} e^{i\theta(\varphi)}$ forces
  $\theta(\varphi + 2\pi) - \theta(\varphi) = 2\pi l$ for $l \in \mathbb{Z}$
  (`singleValuedPhase_iff`).
* Eq. (12) (`\label{A_large_rho}`, `sarma4.tex:117–120`): vanishing of the asymptotic flow velocity
  $\mathbf{v} = 0$ yields $\mathbf{A} = \frac{\hbar c}{e} \nabla\theta$
  (`asymptoticVectorPotential_of_flowVelocity_zero`).
* Eq. (13) (`\label{flux_quantization}`, `sarma4.tex:124–128`): contour integral of the asymptotic
  vector potential around a circle yields the quantized magnetic flux
  $\oint \mathbf{A} \cdot d\mathbf{l} = \frac{2\pi\hbar c}{e} l$ (`fluxQuantization_contour`).
* Eq. (14) (`\label{conjecture}`, `sarma4.tex:134–137`): the cylindrically symmetric Abrikosov
  vortex ansatz `abrikosovWaveFunction`, `abrikosovVectorPotential`, and `abrikosovDensity`.
* Eq. (15) (`\label{vortex_velocity}`, `sarma4.tex:141–144`): flow velocity of the vortex ansatz
  $\mathbf{v} = \frac{\hbar l}{m}\frac{F(\rho)}{\rho}\mathbf{e}_\varphi$
  (`abrikosovFlowVelocity_eq`), plus automatic satisfaction of the stationary continuity equation
  $\nabla \cdot (n\mathbf{v}) = 0$ (`abrikosov_stationaryContinuity`, `sarma4.tex:147`).
* Eq. (16) (`\label{magnetic_field}`, `sarma4.tex:150–153`): magnetic field of the vortex ansatz
  $\mathbf{H} = H(\rho)\mathbf{e}_z$ with
  $H(\rho) = -\frac{\hbar c l}{e}\frac{1}{\rho} F'(\rho)$
  (`abrikosovMagneticFieldProfile`, `abrikosov_magneticField_eq`).
* Eq. (17) (`\label{flux_quantization_again}`, `sarma4.tex:155–158`): radial integration of
  $H(\rho)$ bypassing Stokes's theorem gives
  $\int_0^\infty 2\pi\rho H(\rho)\,d\rho = \frac{2\pi\hbar c}{e}l$ (`fluxQuantization_radial`).
* Eqs. (18)–(19) (`\label{A1}`, `sarma4.tex:160–169`): the nonlinear second-order
  Abrikosov ODEs (`AbrikosovEq1`, `AbrikosovEq2`, `AbrikosovBoundaryConditions`) and their
  derivation from the Madelung GL equations (Eqs. 7 and 9) in coherence-length units
  (`abrikosovEq1_of_madelungGL`, `abrikosovEq2_of_madelungAmpere`).

## Main declarations

* `Papers.arxiv_2410_05179.singleValuedPhase_iff`
* `Papers.arxiv_2410_05179.asymptoticVectorPotential_of_flowVelocity_zero`
* `Papers.arxiv_2410_05179.fluxQuantization_contour`
* `Papers.arxiv_2410_05179.abrikosovWaveFunction`
* `Papers.arxiv_2410_05179.abrikosovVectorPotential`
* `Papers.arxiv_2410_05179.abrikosovFlowVelocity_eq`
* `Papers.arxiv_2410_05179.abrikosov_stationaryContinuity`
* `Papers.arxiv_2410_05179.abrikosovMagneticFieldProfile`
* `Papers.arxiv_2410_05179.abrikosov_magneticField_eq`
* `Papers.arxiv_2410_05179.fluxQuantization_radial`
* `Papers.arxiv_2410_05179.AbrikosovEq1`
* `Papers.arxiv_2410_05179.AbrikosovEq2`
* `Papers.arxiv_2410_05179.AbrikosovBoundaryConditions`
* `Papers.arxiv_2410_05179.abrikosovEq1_of_madelungGL`
* `Papers.arxiv_2410_05179.abrikosovEq2_of_madelungAmpere`
-/

public section

namespace Papers.arxiv_2410_05179

open MeasureTheory Complex Real Filter
open scoped Topology

private lemma normSq_exp_I_mul_ofReal_abrikosov (x : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * (x : ℂ))) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal, one_pow]

private lemma continuous_update_slice (r : Fin 3 → ℝ) (i : Fin 3) :
    Continuous (fun t : ℝ => Function.update r i t) := by
  refine continuous_pi (fun j => ?_)
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    exact continuous_id
  · simp only [Function.update_of_ne hj]
    exact continuous_const

private lemma hasDerivAt_sqrt_add_sq_left (x y : ℝ) (hpos : 0 < x ^ 2 + y ^ 2) :
    HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + y ^ 2))
      (x / Real.sqrt (x ^ 2 + y ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
  have h2 := (Real.hasDerivAt_sqrt hpos.ne').comp x h1
  have hne : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine h2.congr_deriv ?_
  field_simp [hne]

private lemma hasDerivAt_sqrt_add_sq_right (x y : ℝ) (hpos : 0 < x ^ 2 + y ^ 2) :
    HasDerivAt (fun t : ℝ => Real.sqrt (x ^ 2 + t ^ 2))
      (y / Real.sqrt (x ^ 2 + y ^ 2)) y := by
  have h1 : HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
  have h2 := (Real.hasDerivAt_sqrt hpos.ne').comp y h1
  have hne : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine h2.congr_deriv ?_
  field_simp [hne]

/-! ### Cylindrical Coordinates and Unit Vectors -/

/-- Cylindrical radial distance $\rho(\mathbf{r}) = \sqrt{x^2 + y^2}$ for $\mathbf{r} = (x, y, z)$.
-/
noncomputable def cylRadius (r : Fin 3 → ℝ) : ℝ :=
  Real.sqrt ((r 0) ^ 2 + (r 1) ^ 2)

theorem cylRadius_def (r : Fin 3 → ℝ) :
    cylRadius r = Real.sqrt ((r 0) ^ 2 + (r 1) ^ 2) := by
  rfl

theorem cylRadius_nonneg (r : Fin 3 → ℝ) : 0 ≤ cylRadius r :=
  Real.sqrt_nonneg _

theorem cylRadius_sq (r : Fin 3 → ℝ) : (cylRadius r) ^ 2 = (r 0) ^ 2 + (r 1) ^ 2 := by
  rw [cylRadius_def, Real.sq_sqrt (by positivity)]

/-- Azimuthal unit vector $\mathbf{e}_\varphi(\mathbf{r}) = (-y/\rho, x/\rho, 0)$ in Cartesian
coordinates (`sarma4.tex:121`). -/
noncomputable def cylUnitPhi (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(r 1) / cylRadius r, (r 0) / cylRadius r, 0]

@[simp]
theorem cylUnitPhi_zero (r : Fin 3 → ℝ) : cylUnitPhi r 0 = -(r 1) / cylRadius r := by
  rfl

@[simp]
theorem cylUnitPhi_one (r : Fin 3 → ℝ) : cylUnitPhi r 1 = (r 0) / cylRadius r := by
  rfl

@[simp]
theorem cylUnitPhi_two (r : Fin 3 → ℝ) : cylUnitPhi r 2 = 0 := by
  rfl

/-- Axial unit vector $\mathbf{e}_z = (0, 0, 1)$ (`sarma4.tex:121`). -/
def cylUnitZ : Fin 3 → ℝ := ![0, 0, 1]

@[simp]
theorem cylUnitZ_zero : cylUnitZ 0 = 0 := by
  rfl

@[simp]
theorem cylUnitZ_one : cylUnitZ 1 = 0 := by
  rfl

@[simp]
theorem cylUnitZ_two : cylUnitZ 2 = 1 := by
  rfl

/-- Squared Euclidean norm of $\mathbf{e}_\varphi$ equals $1$ whenever $\rho(\mathbf{r}) > 0$. -/
theorem dotSq3D_cylUnitPhi {r : Fin 3 → ℝ} (hρ : 0 < cylRadius r) :
    dotSq3D (cylUnitPhi r) = 1 := by
  rw [dotSq3D_def, Fin.sum_univ_three]
  simp only [cylUnitPhi_zero, cylUnitPhi_one, cylUnitPhi_two, sq]
  have hρne : cylRadius r ≠ 0 := hρ.ne'
  have hsq : cylRadius r * cylRadius r = (r 0) ^ 2 + (r 1) ^ 2 := by
    rw [← sq, cylRadius_sq]
  field_simp [hρne]
  linarith [hsq]

/-! ### Single-Valuedness and Magnetic Flux Quantization (Eqs. 11–13) -/

/-- Single-valuedness of $\Psi(\varphi) = \sqrt{n_0} e^{i\theta(\varphi)}$ under
$\varphi \mapsto \varphi + 2\pi$ holds if and only if
$\theta(\varphi + 2\pi) - \theta(\varphi) = 2\pi l$ for some integer $l \in \mathbb{Z}$, Eq. (11)
(`\label{single-valuedness}`, `sarma4.tex:112–115`). -/
theorem singleValuedPhase_iff {n₀ : ℝ} (hn₀ : 0 < n₀) (θ : ℝ → ℝ) (φ : ℝ) :
    (Real.sqrt n₀ : ℂ) * Complex.exp (Complex.I * (θ (φ + 2 * Real.pi) : ℂ)) =
      (Real.sqrt n₀ : ℂ) * Complex.exp (Complex.I * (θ φ : ℂ)) ↔
    ∃ l : ℤ, θ (φ + 2 * Real.pi) - θ φ = 2 * Real.pi * (l : ℝ) := by
  have hsqrt : (Real.sqrt n₀ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn₀).ne'
  rw [mul_right_inj' hsqrt, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l, ?_⟩
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hsub :
        Complex.I * ((θ (φ + 2 * Real.pi) - θ φ : ℝ) : ℂ) =
          Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) := by
      push_cast
      linear_combination hl
    have heq := mul_left_cancel₀ hI hsub
    exact Complex.ofReal_injective heq
  · rintro ⟨l, hl⟩
    refine ⟨l, ?_⟩
    have hC :
        ((θ (φ + 2 * Real.pi) - θ φ : ℝ) : ℂ) = ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) := by
      exact_mod_cast hl
    push_cast at hC
    linear_combination Complex.I * hC

/-- Vanishing of the superconductive flow velocity $\mathbf{v} = 0$ implies the asymptotic vector
potential relation $\mathbf{A} = \frac{\hbar c}{e} \nabla\theta$, Eq. (12)
(`\label{A_large_rho}`, `sarma4.tex:117–120`). -/
theorem asymptoticVectorPotential_of_flowVelocity_zero {ℏ m e c : ℝ}
    (hℏ : ℏ ≠ 0) (hm : m ≠ 0) (he : e ≠ 0) (hc : c ≠ 0)
    (θ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ)
    (hv : ∀ i : Fin 3, flowVelocity3D ℏ m e c θ A r i = 0) :
    ∀ i : Fin 3, A r i = (ℏ * c / e) * grad3D θ r i := by
  intro i
  have hvi := hv i
  rw [flowVelocity3D_apply] at hvi
  rw [grad3D_apply]
  have hℏm : ℏ / m ≠ 0 := div_ne_zero hℏ hm
  have hsub : partialDeriv3D i θ r - e / (ℏ * c) * A r i = 0 :=
    (mul_eq_zero.mp hvi).resolve_left hℏm
  have h1 : e / (ℏ * c) * A r i = partialDeriv3D i θ r := by linarith
  field_simp [hℏ, he, hc] at h1 ⊢
  linarith

/-- Flux quantum $\Phi_0 = \frac{2\pi\hbar c}{e}$ (`sarma4.tex:107, 127`). -/
noncomputable def fluxQuantum (ℏ c e : ℝ) : ℝ :=
  2 * Real.pi * ℏ * c / e

theorem fluxQuantum_def (ℏ c e : ℝ) : fluxQuantum ℏ c e = 2 * Real.pi * ℏ * c / e := by
  rfl

/-- Magnetic flux quantization via the asymptotic contour integral
$\oint \mathbf{A} \cdot d\mathbf{l} = \frac{\hbar c}{e}\int_0^{2\pi} \theta'(\varphi)\,d\varphi
= \frac{2\pi\hbar c}{e} l$, Eq. (13) (`\label{flux_quantization}`, `sarma4.tex:124–128`). -/
theorem fluxQuantization_contour {ℏ c e : ℝ} {l : ℤ} (θ : ℝ → ℝ)
    (hDiff : ∀ φ ∈ Set.uIcc 0 (2 * Real.pi), DifferentiableAt ℝ θ φ)
    (hInt : IntervalIntegrable (deriv θ) volume 0 (2 * Real.pi))
    (hSingle : θ (2 * Real.pi) - θ 0 = 2 * Real.pi * (l : ℝ)) :
    (ℏ * c / e) * ∫ φ in (0 : ℝ)..(2 * Real.pi), deriv θ φ = fluxQuantum ℏ c e * (l : ℝ) := by
  rw [intervalIntegral.integral_deriv_eq_sub hDiff hInt, hSingle, fluxQuantum_def]
  ring

/-! ### Radial Calculus Helpers -/

/-- Partial derivative of $\rho(\mathbf{r}) = \sqrt{x^2 + y^2}$ with respect to $x$:
$\partial_x \rho = x/\rho$ whenever $\rho > 0$. -/
theorem partialDeriv3D_cylRadius_zero {r : Fin 3 → ℝ} (hρ : 0 < cylRadius r) :
    partialDeriv3D 0 cylRadius r = r 0 / cylRadius r := by
  rw [partialDeriv3D_def]
  have hpos : 0 < (r 0) ^ 2 + (r 1) ^ 2 := by
    have hsq := cylRadius_sq r
    nlinarith [hρ]
  have hfun : (fun t : ℝ => cylRadius (Function.update r 0 t)) =
      fun t : ℝ => Real.sqrt (t ^ 2 + (r 1) ^ 2) := by
    ext t; simp [cylRadius_def]
  rw [hfun, (hasDerivAt_sqrt_add_sq_left (r 0) (r 1) hpos).deriv, cylRadius_def]

/-- Partial derivative of $\rho(\mathbf{r}) = \sqrt{x^2 + y^2}$ with respect to $y$:
$\partial_y \rho = y/\rho$ whenever $\rho > 0$. -/
theorem partialDeriv3D_cylRadius_one {r : Fin 3 → ℝ} (hρ : 0 < cylRadius r) :
    partialDeriv3D 1 cylRadius r = r 1 / cylRadius r := by
  rw [partialDeriv3D_def]
  have hpos : 0 < (r 0) ^ 2 + (r 1) ^ 2 := by
    have hsq := cylRadius_sq r
    nlinarith [hρ]
  have hfun : (fun t : ℝ => cylRadius (Function.update r 1 t)) =
      fun t : ℝ => Real.sqrt ((r 0) ^ 2 + t ^ 2) := by
    ext t; simp [cylRadius_def]
  rw [hfun, (hasDerivAt_sqrt_add_sq_right (r 0) (r 1) hpos).deriv, cylRadius_def]

/-- Partial derivative of $\rho(\mathbf{r}) = \sqrt{x^2 + y^2}$ with respect to $z$ is zero. -/
theorem partialDeriv3D_cylRadius_two (r : Fin 3 → ℝ) :
    partialDeriv3D 2 cylRadius r = 0 := by
  rw [partialDeriv3D_def]
  have hfun : (fun t : ℝ => cylRadius (Function.update r 2 t)) =
      fun _ : ℝ => cylRadius r := by
    ext t; simp [cylRadius_def]
  rw [hfun, deriv_const]

/-- Chain rule for a radial scalar field $g(\rho(\mathbf{r}))$ in coordinate $x$:
$\partial_x (g \circ \rho)(\mathbf{r}) = g'(\rho(\mathbf{r})) \cdot (x/\rho)$. -/
theorem partialDeriv3D_radial_zero (g : ℝ → ℝ) {r : Fin 3 → ℝ} (hρ : 0 < cylRadius r)
    (hg : DifferentiableAt ℝ g (cylRadius r)) :
    partialDeriv3D 0 (fun x => g (cylRadius x)) r =
      deriv g (cylRadius r) * (r 0 / cylRadius r) := by
  have hpos : 0 < (r 0) ^ 2 + (r 1) ^ 2 := by
    have hsq := cylRadius_sq r
    nlinarith [hρ]
  have h2 := hasDerivAt_sqrt_add_sq_left (r 0) (r 1) hpos
  have h3 := hg.hasDerivAt.comp (r 0) h2
  rw [partialDeriv3D_def]
  have hfun : (fun t : ℝ => g (cylRadius (Function.update r 0 t))) =
      g ∘ fun t : ℝ => Real.sqrt (t ^ 2 + (r 1) ^ 2) := by
    ext t; simp [cylRadius_def]
  rw [hfun, h3.deriv, cylRadius_def]

/-- Chain rule for a radial scalar field $g(\rho(\mathbf{r}))$ in coordinate $y$:
$\partial_y (g \circ \rho)(\mathbf{r}) = g'(\rho(\mathbf{r})) \cdot (y/\rho)$. -/
theorem partialDeriv3D_radial_one (g : ℝ → ℝ) {r : Fin 3 → ℝ} (hρ : 0 < cylRadius r)
    (hg : DifferentiableAt ℝ g (cylRadius r)) :
    partialDeriv3D 1 (fun x => g (cylRadius x)) r =
      deriv g (cylRadius r) * (r 1 / cylRadius r) := by
  have hpos : 0 < (r 0) ^ 2 + (r 1) ^ 2 := by
    have hsq := cylRadius_sq r
    nlinarith [hρ]
  have h2 := hasDerivAt_sqrt_add_sq_right (r 0) (r 1) hpos
  have h3 := hg.hasDerivAt.comp (r 1) h2
  rw [partialDeriv3D_def]
  have hfun : (fun t : ℝ => g (cylRadius (Function.update r 1 t))) =
      g ∘ fun t : ℝ => Real.sqrt ((r 0) ^ 2 + t ^ 2) := by
    ext t; simp [cylRadius_def]
  rw [hfun, h3.deriv, cylRadius_def]

/-- Chain rule for a radial scalar field $g(\rho(\mathbf{r}))$ in coordinate $z$:
$\partial_z (g \circ \rho)(\mathbf{r}) = 0$. -/
theorem partialDeriv3D_radial_two (g : ℝ → ℝ) (r : Fin 3 → ℝ) :
    partialDeriv3D 2 (fun x => g (cylRadius x)) r = 0 := by
  rw [partialDeriv3D_def]
  have hfun : (fun t : ℝ => g (cylRadius (Function.update r 2 t))) =
      fun _ : ℝ => g (cylRadius r) := by
    ext t; simp [cylRadius_def]
  rw [hfun, deriv_const]

/-- 3D Laplacian of a radial scalar field $g(\rho(\mathbf{r}))$ equals
$g''(\rho) + \frac{1}{\rho} g'(\rho)$ for $\rho > 0$ (`sarma4.tex:159–162`). -/
theorem laplacian3D_radial (g : ℝ → ℝ) {r : Fin 3 → ℝ} (hρ : 0 < cylRadius r)
    (hg_nhds : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ g (cylRadius x))
    (hg' : DifferentiableAt ℝ (deriv g) (cylRadius r)) :
    laplacian3D (fun x => g (cylRadius x)) r =
      deriv (deriv g) (cylRadius r) + deriv g (cylRadius r) / cylRadius r := by
  have hρ_nhds : ∀ᶠ x in 𝓝 r, 0 < cylRadius x := by
    have hcont : Continuous cylRadius := by unfold cylRadius; fun_prop
    exact hcont.continuousAt.eventually (Ioi_mem_nhds hρ)
  have hρ_ne : cylRadius r ≠ 0 := hρ.ne'
  have hpos : 0 < (r 0) ^ 2 + (r 1) ^ 2 := by
    have hsq := cylRadius_sq r
    nlinarith [hρ]
  have hdx_eq :
      partialDeriv3D 0 (partialDeriv3D 0 (fun x => g (cylRadius x))) r =
        deriv (deriv g) (cylRadius r) * (r 0 / cylRadius r) ^ 2 +
          deriv g (cylRadius r) * ((r 1) ^ 2 / (cylRadius r) ^ 3) := by
    have hcont_upd := continuous_update_slice r 0
    have hAt : ContinuousAt (fun t : ℝ => Function.update r 0 t) (r 0) :=
      hcont_upd.continuousAt
    have h1 : ∀ᶠ t in 𝓝 (r 0), 0 < cylRadius (Function.update r 0 t) :=
      hAt.tendsto.eventually (by rw [Function.update_eq_self]; exact hρ_nhds)
    have h2 : ∀ᶠ t in 𝓝 (r 0),
        DifferentiableAt ℝ g (cylRadius (Function.update r 0 t)) :=
      hAt.tendsto.eventually (by rw [Function.update_eq_self]; exact hg_nhds)
    have hev : ∀ᶠ t in 𝓝 (r 0),
        partialDeriv3D 0 (fun x => g (cylRadius x)) (Function.update r 0 t) =
          deriv g (Real.sqrt (t ^ 2 + (r 1) ^ 2)) * (t / Real.sqrt (t ^ 2 + (r 1) ^ 2)) := by
      filter_upwards [h1, h2] with t ht1 ht2
      rw [partialDeriv3D_radial_zero g ht1 ht2]
      simp [cylRadius_def]
    rw [partialDeriv3D_def, Filter.EventuallyEq.deriv_eq hev]
    have hrad_d := hasDerivAt_sqrt_add_sq_left (r 0) (r 1) hpos
    have hdg_d := hg'.hasDerivAt.comp (r 0) hrad_d
    have hdiv_d := (hasDerivAt_id (r 0)).div hrad_d (Real.sqrt_pos.mpr hpos).ne'
    have hprod_d := hdg_d.mul hdiv_d
    have hd_val :
        deriv (fun t : ℝ => deriv g (Real.sqrt (t ^ 2 + (r 1) ^ 2)) *
          (t / Real.sqrt (t ^ 2 + (r 1) ^ 2))) (r 0) =
        deriv (deriv g) (cylRadius r) * (r 0 / cylRadius r) * (r 0 / cylRadius r) +
          deriv g (cylRadius r) *
            ((1 * cylRadius r - r 0 * (r 0 / cylRadius r)) / (cylRadius r) ^ 2) := by
      have hfn :
          ((deriv g ∘ fun t : ℝ => Real.sqrt (t ^ 2 + (r 1) ^ 2)) *
            (id / fun t : ℝ => Real.sqrt (t ^ 2 + (r 1) ^ 2))) =
          (fun t : ℝ => deriv g (Real.sqrt (t ^ 2 + (r 1) ^ 2)) *
            (t / Real.sqrt (t ^ 2 + (r 1) ^ 2))) := rfl
      have h := hprod_d.deriv
      rw [hfn] at h
      simpa [cylRadius_def] using h
    rw [hd_val]
    have hsq_eq : (cylRadius r) ^ 2 = (r 0) ^ 2 + (r 1) ^ 2 := cylRadius_sq r
    field_simp [hρ_ne]
    linear_combination deriv g (cylRadius r) * hsq_eq
  have hdy_eq :
      partialDeriv3D 1 (partialDeriv3D 1 (fun x => g (cylRadius x))) r =
        deriv (deriv g) (cylRadius r) * (r 1 / cylRadius r) ^ 2 +
          deriv g (cylRadius r) * ((r 0) ^ 2 / (cylRadius r) ^ 3) := by
    have hcont_upd := continuous_update_slice r 1
    have hAt : ContinuousAt (fun t : ℝ => Function.update r 1 t) (r 1) :=
      hcont_upd.continuousAt
    have h1 : ∀ᶠ t in 𝓝 (r 1), 0 < cylRadius (Function.update r 1 t) :=
      hAt.tendsto.eventually (by rw [Function.update_eq_self]; exact hρ_nhds)
    have h2 : ∀ᶠ t in 𝓝 (r 1),
        DifferentiableAt ℝ g (cylRadius (Function.update r 1 t)) :=
      hAt.tendsto.eventually (by rw [Function.update_eq_self]; exact hg_nhds)
    have hev : ∀ᶠ t in 𝓝 (r 1),
        partialDeriv3D 1 (fun x => g (cylRadius x)) (Function.update r 1 t) =
          deriv g (Real.sqrt ((r 0) ^ 2 + t ^ 2)) * (t / Real.sqrt ((r 0) ^ 2 + t ^ 2)) := by
      filter_upwards [h1, h2] with t ht1 ht2
      rw [partialDeriv3D_radial_one g ht1 ht2]
      simp [cylRadius_def]
    rw [partialDeriv3D_def, Filter.EventuallyEq.deriv_eq hev]
    have hrad_d := hasDerivAt_sqrt_add_sq_right (r 0) (r 1) hpos
    have hdg_d := hg'.hasDerivAt.comp (r 1) hrad_d
    have hdiv_d := (hasDerivAt_id (r 1)).div hrad_d (Real.sqrt_pos.mpr hpos).ne'
    have hprod_d := hdg_d.mul hdiv_d
    have hd_val :
        deriv (fun t : ℝ => deriv g (Real.sqrt ((r 0) ^ 2 + t ^ 2)) *
          (t / Real.sqrt ((r 0) ^ 2 + t ^ 2))) (r 1) =
        deriv (deriv g) (cylRadius r) * (r 1 / cylRadius r) * (r 1 / cylRadius r) +
          deriv g (cylRadius r) *
            ((1 * cylRadius r - r 1 * (r 1 / cylRadius r)) / (cylRadius r) ^ 2) := by
      have hfn :
          ((deriv g ∘ fun t : ℝ => Real.sqrt ((r 0) ^ 2 + t ^ 2)) *
            (id / fun t : ℝ => Real.sqrt ((r 0) ^ 2 + t ^ 2))) =
          (fun t : ℝ => deriv g (Real.sqrt ((r 0) ^ 2 + t ^ 2)) *
            (t / Real.sqrt ((r 0) ^ 2 + t ^ 2))) := rfl
      have h := hprod_d.deriv
      rw [hfn] at h
      simpa [cylRadius_def] using h
    rw [hd_val]
    have hsq_eq : (cylRadius r) ^ 2 = (r 0) ^ 2 + (r 1) ^ 2 := cylRadius_sq r
    field_simp [hρ_ne]
    linear_combination deriv g (cylRadius r) * hsq_eq
  have hdz_eq :
      partialDeriv3D 2 (partialDeriv3D 2 (fun x => g (cylRadius x))) r = 0 := by
    have hzero : partialDeriv3D 2 (fun x => g (cylRadius x)) = fun _ => 0 := by
      ext x
      exact partialDeriv3D_radial_two g x
    rw [hzero, partialDeriv3D_def, deriv_const]
  rw [laplacian3D_def, Fin.sum_univ_three, hdx_eq, hdy_eq, hdz_eq, add_zero]
  have hsq_eq : (cylRadius r) ^ 2 = (r 0) ^ 2 + (r 1) ^ 2 := cylRadius_sq r
  field_simp [hρ_ne]
  linear_combination
    -(deriv (deriv g) (cylRadius r) * cylRadius r + deriv g (cylRadius r)) * hsq_eq

/-! ### Abrikosov Cylindrical Vortex Ansatz (Eqs. 14–17) -/

/-- Abrikosov cylindrical vortex wave function, Eq. (14) (`\label{conjecture}`, `sarma4.tex:136`):
$\Psi(\mathbf{r}) = \sqrt{n_0} R(\rho) e^{i l \varphi}$. -/
noncomputable def abrikosovWaveFunction (n₀ : ℝ) (l : ℤ) (R : ℝ → ℝ)
    (φ : (Fin 3 → ℝ) → ℝ) (r : Fin 3 → ℝ) : ℂ :=
  (Real.sqrt n₀ : ℂ) * (R (cylRadius r) : ℂ) * Complex.exp (Complex.I * ((l : ℝ) * φ r : ℂ))

@[simp]
theorem abrikosovWaveFunction_apply (n₀ : ℝ) (l : ℤ) (R : ℝ → ℝ)
    (φ : (Fin 3 → ℝ) → ℝ) (r : Fin 3 → ℝ) :
    abrikosovWaveFunction n₀ l R φ r =
      (Real.sqrt n₀ : ℂ) * (R (cylRadius r) : ℂ) *
        Complex.exp (Complex.I * ((l : ℝ) * φ r : ℂ)) := by
  rfl

/-- Superconductive number density $n(\mathbf{r}) = n_0 R(\rho)^2$ for the Abrikosov ansatz,
Eq. (14) (`sarma4.tex:136–138`). -/
noncomputable def abrikosovDensity (n₀ : ℝ) (R : ℝ → ℝ) (r : Fin 3 → ℝ) : ℝ :=
  n₀ * (R (cylRadius r)) ^ 2

@[simp]
theorem abrikosovDensity_apply (n₀ : ℝ) (R : ℝ → ℝ) (r : Fin 3 → ℝ) :
    abrikosovDensity n₀ R r = n₀ * (R (cylRadius r)) ^ 2 := by
  rfl

/-- Abrikosov vector potential ansatz, Eq. (14) (`\label{conjecture}`, `sarma4.tex:136`):
$$\mathbf{A}(\mathbf{r}) = \frac{\hbar c l}{e} \frac{1 - F(\rho)}{\rho} \mathbf{e}_\varphi.$$ -/
noncomputable def abrikosovVectorPotential (ℏ c e : ℝ) (l : ℤ) (F : ℝ → ℝ)
    (r : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (ℏ * c * (l : ℝ) / e) * ((1 - F (cylRadius r)) / cylRadius r) * cylUnitPhi r i

@[simp]
theorem abrikosovVectorPotential_apply (ℏ c e : ℝ) (l : ℤ) (F : ℝ → ℝ)
    (r : Fin 3 → ℝ) (i : Fin 3) :
    abrikosovVectorPotential ℏ c e l F r i =
      (ℏ * c * (l : ℝ) / e) * ((1 - F (cylRadius r)) / cylRadius r) * cylUnitPhi r i := by
  rfl

/-- The squared modulus of the Abrikosov wave function equals $n_0 R(\rho)^2$ for $n_0 \ge 0$. -/
theorem normSq_abrikosovWaveFunction {n₀ : ℝ} (hn₀ : 0 ≤ n₀) (l : ℤ) (R : ℝ → ℝ)
    (φ : (Fin 3 → ℝ) → ℝ) (r : Fin 3 → ℝ) :
    Complex.normSq (abrikosovWaveFunction n₀ l R φ r) = abrikosovDensity n₀ R r := by
  rw [abrikosovWaveFunction_apply, abrikosovDensity_apply, map_mul, map_mul,
    Complex.normSq_ofReal, Complex.normSq_ofReal, Real.mul_self_sqrt hn₀]
  have hcast : ((l : ℝ) * φ r : ℂ) = (((l : ℝ) * φ r : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, normSq_exp_I_mul_ofReal_abrikosov, mul_one, sq]

/-- Superconductive flow velocity of the Abrikosov ansatz, Eq. (15) (`\label{vortex_velocity}`,
`sarma4.tex:141–144`): whenever the local azimuthal angle satisfies $\nabla \varphi =
\frac{1}{\rho}\mathbf{e}_\varphi$, the flow velocity evaluates to
$$\mathbf{v}(\mathbf{r}) = \frac{\hbar l}{m} \frac{F(\rho)}{\rho} \mathbf{e}_\varphi.$$ -/
theorem abrikosovFlowVelocity_eq {ℏ m e c : ℝ} (hℏ : ℏ ≠ 0) (he : e ≠ 0) (hc : c ≠ 0)
    (l : ℤ) (F : ℝ → ℝ) (φ : (Fin 3 → ℝ) → ℝ) (r : Fin 3 → ℝ)
    (hGradφ : ∀ i : Fin 3, partialDeriv3D i φ r = cylUnitPhi r i / cylRadius r)
    (hDiffφ : ∀ i : Fin 3,
      DifferentiableAt ℝ (fun t : ℝ => φ (Function.update r i t)) (r i)) :
    ∀ i : Fin 3,
      flowVelocity3D ℏ m e c (fun x => (l : ℝ) * φ x)
        (abrikosovVectorPotential ℏ c e l F) r i =
        (ℏ * (l : ℝ) / m) * (F (cylRadius r) / cylRadius r) * cylUnitPhi r i := by
  intro i
  rw [flowVelocity3D_apply, abrikosovVectorPotential_apply]
  have hd : partialDeriv3D i (fun x => (l : ℝ) * φ x) r = (l : ℝ) * partialDeriv3D i φ r := by
    rw [partialDeriv3D_def, partialDeriv3D_def]
    exact deriv_const_mul (l : ℝ) (hDiffφ i)
  rw [hd, hGradφ i]
  field_simp [hℏ, he, hc]
  ring

/-- Divergence of a purely azimuthal field $g(\rho) \mathbf{e}_\varphi$ vanishes identically for
$\rho > 0$ (`sarma4.tex:147`), which implies that the Abrikosov ansatz automatically satisfies the
stationary continuity equation $\nabla \cdot (n \mathbf{v}) = 0$ (Eq. 8). -/
theorem div3D_radial_mul_cylUnitPhi (g : ℝ → ℝ) {r : Fin 3 → ℝ} (hρ : 0 < cylRadius r)
    (hg : DifferentiableAt ℝ g (cylRadius r)) :
    div3D (fun x i => g (cylRadius x) * cylUnitPhi x i) r = 0 := by
  rw [div3D_def, Fin.sum_univ_three]
  have hpos : 0 < (r 0) ^ 2 + (r 1) ^ 2 := by
    have hsq := cylRadius_sq r
    nlinarith [hρ]
  have hρ_ne : cylRadius r ≠ 0 := hρ.ne'
  have h0 : partialDeriv3D 0 (fun x => g (cylRadius x) * cylUnitPhi x 0) r =
      -(r 1) * (deriv g (cylRadius r) * (r 0 / cylRadius r) * cylRadius r -
        g (cylRadius r) * (r 0 / cylRadius r)) / (cylRadius r) ^ 2 := by
    rw [partialDeriv3D_def]
    have hfun : (fun t : ℝ => g (cylRadius (Function.update r 0 t)) *
        cylUnitPhi (Function.update r 0 t) 0) =
        fun t : ℝ => -(r 1) * (g (Real.sqrt (t ^ 2 + (r 1) ^ 2)) /
          Real.sqrt (t ^ 2 + (r 1) ^ 2)) := by
      ext t
      simp [cylRadius_def, cylUnitPhi_zero]
      ring
    rw [hfun]
    have hrad_d := hasDerivAt_sqrt_add_sq_left (r 0) (r 1) hpos
    have hg_d := hg.hasDerivAt.comp (r 0) hrad_d
    have hdiv_d := hg_d.div hrad_d (Real.sqrt_pos.mpr hpos).ne'
    have hcm_d := hdiv_d.const_mul (-(r 1))
    have hd_val :
        deriv (fun t : ℝ => -(r 1) * (g (Real.sqrt (t ^ 2 + (r 1) ^ 2)) /
          Real.sqrt (t ^ 2 + (r 1) ^ 2))) (r 0) =
        -(r 1) * ((deriv g (cylRadius r) * (r 0 / cylRadius r) * cylRadius r -
          g (cylRadius r) * (r 0 / cylRadius r)) / (cylRadius r) ^ 2) := by
      simpa [cylRadius_def] using hcm_d.deriv
    rw [hd_val]
    ring
  have h1 : partialDeriv3D 1 (fun x => g (cylRadius x) * cylUnitPhi x 1) r =
      (r 0) * (deriv g (cylRadius r) * (r 1 / cylRadius r) * cylRadius r -
        g (cylRadius r) * (r 1 / cylRadius r)) / (cylRadius r) ^ 2 := by
    rw [partialDeriv3D_def]
    have hfun : (fun t : ℝ => g (cylRadius (Function.update r 1 t)) *
        cylUnitPhi (Function.update r 1 t) 1) =
        fun t : ℝ => (r 0) * (g (Real.sqrt ((r 0) ^ 2 + t ^ 2)) /
          Real.sqrt ((r 0) ^ 2 + t ^ 2)) := by
      ext t
      simp [cylRadius_def, cylUnitPhi_one]
      ring
    rw [hfun]
    have hrad_d := hasDerivAt_sqrt_add_sq_right (r 0) (r 1) hpos
    have hg_d := hg.hasDerivAt.comp (r 1) hrad_d
    have hdiv_d := hg_d.div hrad_d (Real.sqrt_pos.mpr hpos).ne'
    have hcm_d := hdiv_d.const_mul (r 0)
    have hd_val :
        deriv (fun t : ℝ => (r 0) * (g (Real.sqrt ((r 0) ^ 2 + t ^ 2)) /
          Real.sqrt ((r 0) ^ 2 + t ^ 2))) (r 1) =
        (r 0) * ((deriv g (cylRadius r) * (r 1 / cylRadius r) * cylRadius r -
          g (cylRadius r) * (r 1 / cylRadius r)) / (cylRadius r) ^ 2) := by
      simpa [cylRadius_def] using hcm_d.deriv
    rw [hd_val]
    ring
  have h2 : partialDeriv3D 2 (fun x => g (cylRadius x) * cylUnitPhi x 2) r = 0 := by
    rw [partialDeriv3D_def]
    simp [cylUnitPhi_two]
  rw [h0, h1, h2]
  field_simp [hρ_ne]
  ring

/-- The Abrikosov vortex ansatz satisfies the stationary continuity equation $\nabla \cdot (n
\mathbf{v}) = 0$ (Eq. 8) identically for $\rho > 0$ (`sarma4.tex:147`). -/
theorem abrikosov_stationaryContinuity (ℏ m n₀ : ℝ) (l : ℤ) (R F : ℝ → ℝ)
    {r : Fin 3 → ℝ} (hρ : 0 < cylRadius r)
    (hR : DifferentiableAt ℝ R (cylRadius r))
    (hF : DifferentiableAt ℝ F (cylRadius r)) :
    div3D (fun x i =>
      abrikosovDensity n₀ R x *
        ((ℏ * (l : ℝ) / m) * (F (cylRadius x) / cylRadius x) * cylUnitPhi x i)) r = 0 := by
  let g : ℝ → ℝ := fun ρ => n₀ * (R ρ) ^ 2 * ((ℏ * (l : ℝ) / m) * (F ρ / ρ))
  have hg : DifferentiableAt ℝ g (cylRadius r) := by
    have h1 : DifferentiableAt ℝ (fun ρ => n₀ * (R ρ) ^ 2) (cylRadius r) :=
      ((hR.hasDerivAt.pow 2).const_mul n₀).differentiableAt
    have h2 : DifferentiableAt ℝ (fun ρ => (ℏ * (l : ℝ) / m) * (F ρ / ρ)) (cylRadius r) :=
      (hF.div differentiableAt_id hρ.ne').const_mul (ℏ * (l : ℝ) / m)
    exact h1.mul h2
  have heq :
      (fun x i => abrikosovDensity n₀ R x *
        ((ℏ * (l : ℝ) / m) * (F (cylRadius x) / cylRadius x) * cylUnitPhi x i)) =
      (fun x i => g (cylRadius x) * cylUnitPhi x i) := by
    ext x i
    simp [g, abrikosovDensity_apply]
    ring
  rw [heq]
  exact div3D_radial_mul_cylUnitPhi g hρ hg

/-- Magnetic field profile $H(\rho) = -\frac{\hbar c l}{e}\frac{1}{\rho}\frac{dF}{d\rho}$ of the
Abrikosov vortex, Eq. (16) (`\label{magnetic_field}`, `sarma4.tex:150–153`). -/
noncomputable def abrikosovMagneticFieldProfile (ℏ c e : ℝ) (l : ℤ) (F : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  -(ℏ * c * (l : ℝ) / e) * (deriv F ρ / ρ)

theorem abrikosovMagneticFieldProfile_def (ℏ c e : ℝ) (l : ℤ) (F : ℝ → ℝ) (ρ : ℝ) :
    abrikosovMagneticFieldProfile ℏ c e l F ρ =
      -(ℏ * c * (l : ℝ) / e) * (deriv F ρ / ρ) := by
  rfl

/-- The magnetic field $\mathbf{H} = \nabla \times \mathbf{A}$ of the Abrikosov vector potential
(Eq. 14) points along $\mathbf{e}_z$ with profile $H(\rho) = -\frac{\hbar c l}{e}\frac{F'(\rho)}
{\rho}$, Eq. (16) (`\label{magnetic_field}`, `sarma4.tex:150–153`). -/
theorem abrikosov_magneticField_eq (ℏ c e : ℝ) (l : ℤ) (F : ℝ → ℝ)
    {r : Fin 3 → ℝ} (hρ : 0 < cylRadius r)
    (hF : DifferentiableAt ℝ F (cylRadius r)) :
    ∀ i : Fin 3,
      magneticField3D (abrikosovVectorPotential ℏ c e l F) r i =
        abrikosovMagneticFieldProfile ℏ c e l F (cylRadius r) * cylUnitZ i := by
  have hpos : 0 < (r 0) ^ 2 + (r 1) ^ 2 := by
    have hsq := cylRadius_sq r
    nlinarith [hρ]
  have hρ_ne : cylRadius r ≠ 0 := hρ.ne'
  set C : ℝ := ℏ * c * (l : ℝ) / e
  have hAz : ∀ x, abrikosovVectorPotential ℏ c e l F x 2 = 0 := by
    intro x; simp [abrikosovVectorPotential_apply]
  have hdz0 : partialDeriv3D 2 (fun x => abrikosovVectorPotential ℏ c e l F x 0) r = 0 := by
    rw [partialDeriv3D_def]
    have hfun : (fun t : ℝ => abrikosovVectorPotential ℏ c e l F (Function.update r 2 t) 0) =
        fun _ : ℝ => abrikosovVectorPotential ℏ c e l F r 0 := by
      ext t; simp [abrikosovVectorPotential_apply, cylRadius_def, cylUnitPhi_zero]
    rw [hfun, deriv_const]
  have hdz1 : partialDeriv3D 2 (fun x => abrikosovVectorPotential ℏ c e l F x 1) r = 0 := by
    rw [partialDeriv3D_def]
    have hfun : (fun t : ℝ => abrikosovVectorPotential ℏ c e l F (Function.update r 2 t) 1) =
        fun _ : ℝ => abrikosovVectorPotential ℏ c e l F r 1 := by
      ext t; simp [abrikosovVectorPotential_apply, cylRadius_def, cylUnitPhi_one]
    rw [hfun, deriv_const]
  intro i
  fin_cases i
  · change magneticField3D (abrikosovVectorPotential ℏ c e l F) r 0 =
        abrikosovMagneticFieldProfile ℏ c e l F (cylRadius r) * cylUnitZ 0
    simp only [magneticField3D_apply, curl3D_zero, cylUnitZ_zero, mul_zero, hAz, hdz1]
    rw [partialDeriv3D_def, deriv_const, sub_zero]
  · change magneticField3D (abrikosovVectorPotential ℏ c e l F) r 1 =
        abrikosovMagneticFieldProfile ℏ c e l F (cylRadius r) * cylUnitZ 1
    simp only [magneticField3D_apply, curl3D_one, cylUnitZ_one, mul_zero, hAz, hdz0]
    rw [partialDeriv3D_def, deriv_const, sub_zero]
  · change magneticField3D (abrikosovVectorPotential ℏ c e l F) r 2 =
        abrikosovMagneticFieldProfile ℏ c e l F (cylRadius r) * cylUnitZ 2
    simp only [magneticField3D_apply, curl3D_two, cylUnitZ_two, mul_one,
      abrikosovMagneticFieldProfile_def]
    have hdxAy :
        partialDeriv3D 0 (fun x => abrikosovVectorPotential ℏ c e l F x 1) r =
          C * (((1 - F (cylRadius r)) * ((cylRadius r) ^ 2 - 2 * (r 0) ^ 2) -
            deriv F (cylRadius r) * (r 0) ^ 2 * cylRadius r) / (cylRadius r) ^ 4) := by
      rw [partialDeriv3D_def]
      have hfun : (fun t : ℝ => abrikosovVectorPotential ℏ c e l F (Function.update r 0 t) 1) =
          fun t : ℝ => C * ((1 - F (Real.sqrt (t ^ 2 + (r 1) ^ 2))) *
            (t / (t ^ 2 + (r 1) ^ 2))) := by
        ext t
        simp only [abrikosovVectorPotential_apply, cylRadius_def, cylUnitPhi_one,
          Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]
        have hsq : Real.sqrt (t ^ 2 + (r 1) ^ 2) * Real.sqrt (t ^ 2 + (r 1) ^ 2) =
            t ^ 2 + (r 1) ^ 2 := Real.mul_self_sqrt (by positivity)
        calc
          C * ((1 - F (Real.sqrt (t ^ 2 + (r 1) ^ 2))) / Real.sqrt (t ^ 2 + (r 1) ^ 2)) *
              (t / Real.sqrt (t ^ 2 + (r 1) ^ 2)) =
            C * ((1 - F (Real.sqrt (t ^ 2 + (r 1) ^ 2))) *
              (t / (Real.sqrt (t ^ 2 + (r 1) ^ 2) * Real.sqrt (t ^ 2 + (r 1) ^ 2)))) := by ring
          _ = C * ((1 - F (Real.sqrt (t ^ 2 + (r 1) ^ 2))) * (t / (t ^ 2 + (r 1) ^ 2))) := by
            rw [hsq]
      rw [hfun]
      have hsq_d : HasDerivAt (fun t : ℝ => t ^ 2 + (r 1) ^ 2) (2 * r 0) (r 0) := by
        simpa using (hasDerivAt_pow 2 (r 0)).add_const ((r 1) ^ 2)
      have hrad_d := hasDerivAt_sqrt_add_sq_left (r 0) (r 1) hpos
      have h1F_d := (hasDerivAt_const (r 0) (1 : ℝ)).sub (hF.hasDerivAt.comp (r 0) hrad_d)
      have hfrac_d : HasDerivAt (fun t : ℝ => t / (t ^ 2 + (r 1) ^ 2))
          ((1 * ((r 0) ^ 2 + (r 1) ^ 2) - r 0 * (2 * r 0)) /
            ((r 0) ^ 2 + (r 1) ^ 2) ^ 2) (r 0) :=
        (hasDerivAt_id (r 0)).div hsq_d hpos.ne'
      have hprod_d := (h1F_d.mul hfrac_d).const_mul C
      have hd_val :
          deriv (fun t : ℝ => C * ((1 - F (Real.sqrt (t ^ 2 + (r 1) ^ 2))) *
            (t / (t ^ 2 + (r 1) ^ 2)))) (r 0) =
          C * ((0 - deriv F (cylRadius r) * (r 0 / cylRadius r)) *
              (r 0 / ((r 0) ^ 2 + (r 1) ^ 2)) +
            (1 - F (cylRadius r)) *
              ((1 * ((r 0) ^ 2 + (r 1) ^ 2) - r 0 * (2 * r 0)) /
                ((r 0) ^ 2 + (r 1) ^ 2) ^ 2)) := by
        simpa [cylRadius_def] using hprod_d.deriv
      rw [hd_val]
      have hsq_eq : (cylRadius r) ^ 2 = (r 0) ^ 2 + (r 1) ^ 2 := cylRadius_sq r
      rw [← hsq_eq]
      field_simp [hρ_ne]
      ring
    have hdyAx :
        partialDeriv3D 1 (fun x => abrikosovVectorPotential ℏ c e l F x 0) r =
          -C * (((1 - F (cylRadius r)) * ((cylRadius r) ^ 2 - 2 * (r 1) ^ 2) -
            deriv F (cylRadius r) * (r 1) ^ 2 * cylRadius r) / (cylRadius r) ^ 4) := by
      rw [partialDeriv3D_def]
      have hfun : (fun t : ℝ => abrikosovVectorPotential ℏ c e l F (Function.update r 1 t) 0) =
          fun t : ℝ => -C * ((1 - F (Real.sqrt ((r 0) ^ 2 + t ^ 2))) *
            (t / ((r 0) ^ 2 + t ^ 2))) := by
        ext t
        simp only [abrikosovVectorPotential_apply, cylRadius_def, cylUnitPhi_zero,
          Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
        have hsq : Real.sqrt ((r 0) ^ 2 + t ^ 2) * Real.sqrt ((r 0) ^ 2 + t ^ 2) =
            (r 0) ^ 2 + t ^ 2 := Real.mul_self_sqrt (by positivity)
        calc
          C * ((1 - F (Real.sqrt ((r 0) ^ 2 + t ^ 2))) / Real.sqrt ((r 0) ^ 2 + t ^ 2)) *
              (-t / Real.sqrt ((r 0) ^ 2 + t ^ 2)) =
            -C * ((1 - F (Real.sqrt ((r 0) ^ 2 + t ^ 2))) *
              (t / (Real.sqrt ((r 0) ^ 2 + t ^ 2) * Real.sqrt ((r 0) ^ 2 + t ^ 2)))) := by ring
          _ = -C * ((1 - F (Real.sqrt ((r 0) ^ 2 + t ^ 2))) * (t / ((r 0) ^ 2 + t ^ 2))) := by
            rw [hsq]
      rw [hfun]
      have hsq_d : HasDerivAt (fun t : ℝ => (r 0) ^ 2 + t ^ 2) (2 * r 1) (r 1) := by
        simpa using (hasDerivAt_pow 2 (r 1)).const_add ((r 0) ^ 2)
      have hrad_d := hasDerivAt_sqrt_add_sq_right (r 0) (r 1) hpos
      have h1F_d := (hasDerivAt_const (r 1) (1 : ℝ)).sub (hF.hasDerivAt.comp (r 1) hrad_d)
      have hfrac_d : HasDerivAt (fun t : ℝ => t / ((r 0) ^ 2 + t ^ 2))
          ((1 * ((r 0) ^ 2 + (r 1) ^ 2) - r 1 * (2 * r 1)) /
            ((r 0) ^ 2 + (r 1) ^ 2) ^ 2) (r 1) :=
        (hasDerivAt_id (r 1)).div hsq_d hpos.ne'
      have hprod_d := (h1F_d.mul hfrac_d).const_mul (-C)
      have hd_val :
          deriv (fun t : ℝ => -C * ((1 - F (Real.sqrt ((r 0) ^ 2 + t ^ 2))) *
            (t / ((r 0) ^ 2 + t ^ 2)))) (r 1) =
          -C * ((0 - deriv F (cylRadius r) * (r 1 / cylRadius r)) *
              (r 1 / ((r 0) ^ 2 + (r 1) ^ 2)) +
            (1 - F (cylRadius r)) *
              ((1 * ((r 0) ^ 2 + (r 1) ^ 2) - r 1 * (2 * r 1)) /
                ((r 0) ^ 2 + (r 1) ^ 2) ^ 2)) := by
        simpa [cylRadius_def] using hprod_d.deriv
      rw [hd_val]
      have hsq_eq : (cylRadius r) ^ 2 = (r 0) ^ 2 + (r 1) ^ 2 := cylRadius_sq r
      rw [← hsq_eq]
      field_simp [hρ_ne]
      ring
    rw [hdxAy, hdyAx]
    have hsq_eq : (cylRadius r) ^ 2 = (r 0) ^ 2 + (r 1) ^ 2 := cylRadius_sq r
    field_simp [hρ_ne]
    linear_combination
      (2 * C * (1 - F (cylRadius r)) + C * deriv F (cylRadius r) * cylRadius r) * hsq_eq

/-- Magnetic flux quantization bypassing Stokes's theorem, Eq. (17)
(`\label{flux_quantization_again}`, `sarma4.tex:155–158`): for a radial profile $F$ continuous on
$[0, \infty)$ and differentiable on $(0, \infty)$ with $F(0) = 1$ and $F(\rho) \to 0$ as
$\rho \to \infty$,
$$\int_0^\infty 2\pi \rho\, H(\rho)\, d\rho = \frac{2\pi\hbar c}{e} l.$$ -/
theorem fluxQuantization_radial {ℏ c e : ℝ} {l : ℤ} (F : ℝ → ℝ)
    (hCont : ContinuousOn F (Set.Ici 0))
    (hDiff : ∀ ρ ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ F ρ)
    (hInt : IntegrableOn (deriv F) (Set.Ioi 0))
    (hF0 : F 0 = 1)
    (hFinf : Tendsto F atTop (𝓝 0)) :
    ∫ ρ in Set.Ioi (0 : ℝ), 2 * Real.pi * ρ * abrikosovMagneticFieldProfile ℏ c e l F ρ =
      fluxQuantum ℏ c e * (l : ℝ) := by
  have hrew :
      (fun ρ : ℝ => 2 * Real.pi * ρ * abrikosovMagneticFieldProfile ℏ c e l F ρ) =ᶠ[
        ae (volume.restrict (Set.Ioi (0 : ℝ)))]
      (fun ρ : ℝ => -(2 * Real.pi * ℏ * c * (l : ℝ) / e) * deriv F ρ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    rw [Set.mem_Ioi] at hρ
    rw [abrikosovMagneticFieldProfile_def]
    have hρne : ρ ≠ 0 := hρ.ne'
    field_simp [hρne]
  rw [integral_congr_ae hrew, integral_const_mul]
  have hFTC : ∫ ρ in Set.Ioi (0 : ℝ), deriv F ρ = 0 - F 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto (hCont 0 (le_refl 0))
      (fun ρ hρ => (hDiff ρ hρ).hasDerivAt) hInt hFinf
  rw [hFTC, hF0, fluxQuantum_def]
  ring

/-! ### Abrikosov Second-Order Equations (Eqs. 18–19) -/

/-- First Abrikosov equation in coherence-length units, Eq. (18) (`\label{A1}`,
`sarma4.tex:161–164`):
$$R''(\rho) + \frac{1}{\rho} R'(\rho) - l^2 \left(\frac{F(\rho)}{\rho}\right)^2 R(\rho)
  - R(\rho)(R(\rho)^2 - 1) = 0.$$ -/
def AbrikosovEq1 (l : ℤ) (R F : ℝ → ℝ) (ρ : ℝ) : Prop :=
  deriv (deriv R) ρ + deriv R ρ / ρ -
    ((l : ℝ) ^ 2 * (F ρ / ρ) ^ 2) * R ρ - R ρ * ((R ρ) ^ 2 - 1) = 0

@[simp]
theorem abrikosovEq1_iff (l : ℤ) (R F : ℝ → ℝ) (ρ : ℝ) :
    AbrikosovEq1 l R F ρ ↔
      deriv (deriv R) ρ + deriv R ρ / ρ -
        ((l : ℝ) ^ 2 * (F ρ / ρ) ^ 2) * R ρ - R ρ * ((R ρ) ^ 2 - 1) = 0 := by
  rfl

/-- Second Abrikosov equation in coherence-length units, Eq. (19) (`\label{A2}`,
`sarma4.tex:166–168`):
$$F''(\rho) - \frac{1}{\rho} F'(\rho) - \frac{1}{\kappa^2} R(\rho)^2 F(\rho) = 0.$$ -/
def AbrikosovEq2 (κ : ℝ) (R F : ℝ → ℝ) (ρ : ℝ) : Prop :=
  deriv (deriv F) ρ - deriv F ρ / ρ - (1 / κ ^ 2) * (R ρ) ^ 2 * F ρ = 0

@[simp]
theorem abrikosovEq2_iff (κ : ℝ) (R F : ℝ → ℝ) (ρ : ℝ) :
    AbrikosovEq2 κ R F ρ ↔
      deriv (deriv F) ρ - deriv F ρ / ρ - (1 / κ ^ 2) * (R ρ) ^ 2 * F ρ = 0 := by
  rfl

/-- Boundary conditions for an Abrikosov flux line, Eqs. (18)–(19) (`sarma4.tex:163, 167`):
$R(0) = 0$, $R(\infty) = 1$, $F(0) = 1$, $F(\infty) = 0$. -/
def AbrikosovBoundaryConditions (R F : ℝ → ℝ) : Prop :=
  R 0 = 0 ∧ Tendsto R atTop (𝓝 1) ∧ F 0 = 1 ∧ Tendsto F atTop (𝓝 0)

@[simp]
theorem abrikosovBoundaryConditions_iff (R F : ℝ → ℝ) :
    AbrikosovBoundaryConditions R F ↔
      R 0 = 0 ∧ Tendsto R atTop (𝓝 1) ∧ F 0 = 1 ∧ Tendsto F atTop (𝓝 0) := by
  rfl

/-- Derivation of the first Abrikosov equation (Eq. 18) by substituting the Abrikosov
ansatz (Eqs. 14–15) into the first Madelung GL equation (Eq. 7) in dimensionless radial coordinate
$u = \rho / \xi$ (`sarma4.tex:159–164`). -/
theorem abrikosovEq1_of_madelungGL {ℏ m e c n₀ s : ℝ}
    (hℏ : ℏ ≠ 0) (hm : 0 < m) (he : e ≠ 0) (hc : c ≠ 0) (hn₀ : 0 < n₀) (hs : s ≠ 0)
    (l : ℤ) (R F : ℝ → ℝ) (φ : (Fin 3 → ℝ) → ℝ) {r : Fin 3 → ℝ}
    (hρ : 0 < cylRadius r)
    (hRpos : 0 < R (cylRadius r / coherenceLength ℏ m s))
    (hR_nhds : ∀ᶠ x in 𝓝 r,
      0 ≤ R (cylRadius x / coherenceLength ℏ m s) ∧
        DifferentiableAt ℝ R (cylRadius x / coherenceLength ℏ m s))
    (hR' : DifferentiableAt ℝ (deriv R) (cylRadius r / coherenceLength ℏ m s))
    (hGradφ : ∀ i : Fin 3, partialDeriv3D i φ r = cylUnitPhi r i / cylRadius r)
    (hDiffφ : ∀ i : Fin 3,
      DifferentiableAt ℝ (fun t : ℝ => φ (Function.update r i t)) (r i))
    (hGL : MadelungGLEquation3D ℏ m e c n₀ s
      (abrikosovDensity n₀ (fun ρ => R (ρ / coherenceLength ℏ m s)))
      (fun x => (l : ℝ) * φ x)
      (abrikosovVectorPotential ℏ c e l (fun ρ => F (ρ / coherenceLength ℏ m s))) r) :
    AbrikosovEq1 l R F (cylRadius r / coherenceLength ℏ m s) := by
  set ξ : ℝ := coherenceLength ℏ m s
  set u : ℝ := cylRadius r / ξ
  have hξ_pos : 0 < ξ := coherenceLength_pos hℏ hm.ne' hs
  have hξ_ne : ξ ≠ 0 := hξ_pos.ne'
  have hρ_ne : cylRadius r ≠ 0 := hρ.ne'
  have hu_pos : 0 < u := div_pos hρ hξ_pos
  have hu_ne : u ≠ 0 := hu_pos.ne'
  let g : ℝ → ℝ := fun ρ => Real.sqrt n₀ * R (ρ / ξ)
  have hsqrt_ev : ∀ᶠ x in 𝓝 r,
      Real.sqrt (abrikosovDensity n₀ (fun ρ => R (ρ / ξ)) x) = g (cylRadius x) := by
    filter_upwards [hR_nhds] with x hx
    rw [abrikosovDensity_apply, Real.sqrt_mul hn₀.le, Real.sqrt_sq hx.1]
  have hg_nhds : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ g (cylRadius x) := by
    filter_upwards [hR_nhds] with x hx
    have hdiv : DifferentiableAt ℝ (fun ρ : ℝ => ρ / ξ) (cylRadius x) :=
      differentiableAt_id.div_const ξ
    exact (hx.2.comp (cylRadius x) hdiv).const_mul (Real.sqrt n₀)
  have hdg_eq : ∀ᶠ ρ in 𝓝 (cylRadius r), deriv g ρ = (Real.sqrt n₀ / ξ) * deriv R (ρ / ξ) := by
    have hmap : Continuous (fun t : ℝ => (fun i : Fin 3 =>
        if i = 0 then (t / cylRadius r) * r 0
        else if i = 1 then (t / cylRadius r) * r 1
        else r 2)) := by
      refine continuous_pi (fun i => ?_)
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]; fun_prop
      · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]; fun_prop
      · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]; fun_prop
    have hval : (fun i : Fin 3 =>
        if i = 0 then (cylRadius r / cylRadius r) * r 0
        else if i = 1 then (cylRadius r / cylRadius r) * r 1
        else r 2) = r := by
      ext i
      fin_cases i <;> simp [hρ_ne]
    have hAt : ContinuousAt (fun t : ℝ => (fun i : Fin 3 =>
        if i = 0 then (t / cylRadius r) * r 0
        else if i = 1 then (t / cylRadius r) * r 1
        else r 2)) (cylRadius r) := hmap.continuousAt
    have h_ev : ∀ᶠ t in 𝓝 (cylRadius r),
        0 ≤ R (cylRadius (fun i : Fin 3 =>
          if i = 0 then (t / cylRadius r) * r 0
          else if i = 1 then (t / cylRadius r) * r 1
          else r 2) / ξ) ∧
        DifferentiableAt ℝ R (cylRadius (fun i : Fin 3 =>
          if i = 0 then (t / cylRadius r) * r 0
          else if i = 1 then (t / cylRadius r) * r 1
          else r 2) / ξ) :=
      hAt.tendsto.eventually (by rw [hval]; exact hR_nhds)
    have hpos_ev : ∀ᶠ t in 𝓝 (cylRadius r), 0 < t := Ioi_mem_nhds hρ
    have hR_ρ : ∀ᶠ ρ in 𝓝 (cylRadius r), DifferentiableAt ℝ R (ρ / ξ) := by
      filter_upwards [h_ev, hpos_ev] with t ht htpos
      have hrad : cylRadius (fun i : Fin 3 =>
          if i = 0 then (t / cylRadius r) * r 0
          else if i = 1 then (t / cylRadius r) * r 1
          else r 2) = t := by
        rw [cylRadius_def]
        simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
        have hsq : ((t / cylRadius r) * r 0) ^ 2 + ((t / cylRadius r) * r 1) ^ 2 = t ^ 2 := by
          have hsq0 := cylRadius_sq r
          calc
            ((t / cylRadius r) * r 0) ^ 2 + ((t / cylRadius r) * r 1) ^ 2 =
                (t / cylRadius r) ^ 2 * ((r 0) ^ 2 + (r 1) ^ 2) := by ring
            _ = (t / cylRadius r) ^ 2 * (cylRadius r) ^ 2 := by rw [hsq0]
            _ = t ^ 2 := by field_simp [hρ_ne]
        rw [hsq, Real.sqrt_sq htpos.le]
      rw [hrad] at ht
      exact ht.2
    filter_upwards [hR_ρ] with ρ hRρ
    have hdiv : HasDerivAt (fun t : ℝ => t / ξ) (1 / ξ) ρ :=
      (hasDerivAt_id ρ).div_const ξ
    have hcomp := (hRρ.hasDerivAt.comp ρ hdiv).const_mul (Real.sqrt n₀)
    have hd : deriv g ρ = Real.sqrt n₀ * (deriv R (ρ / ξ) * (1 / ξ)) := hcomp.deriv
    rw [hd]
    ring
  have hdg_val : deriv g (cylRadius r) = (Real.sqrt n₀ / ξ) * deriv R u := hdg_eq.self_of_nhds
  have hd2g_val :
      deriv (deriv g) (cylRadius r) = (Real.sqrt n₀ / ξ ^ 2) * deriv (deriv R) u := by
    rw [Filter.EventuallyEq.deriv_eq hdg_eq]
    have hdiv : HasDerivAt (fun t : ℝ => t / ξ) (1 / ξ) (cylRadius r) :=
      (hasDerivAt_id (cylRadius r)).div_const ξ
    have hcomp := (hR'.hasDerivAt.comp (cylRadius r) hdiv).const_mul (Real.sqrt n₀ / ξ)
    have hd : deriv (fun ρ : ℝ => (Real.sqrt n₀ / ξ) * deriv R (ρ / ξ)) (cylRadius r) =
        (Real.sqrt n₀ / ξ) * (deriv (deriv R) u * (1 / ξ)) := hcomp.deriv
    rw [hd]
    ring
  have hg'_diff : DifferentiableAt ℝ (deriv g) (cylRadius r) := by
    have hdiv : DifferentiableAt ℝ (fun t : ℝ => t / ξ) (cylRadius r) :=
      differentiableAt_id.div_const ξ
    have hd : DifferentiableAt ℝ (fun ρ : ℝ => (Real.sqrt n₀ / ξ) * deriv R (ρ / ξ))
        (cylRadius r) :=
      (hR'.comp (cylRadius r) hdiv).const_mul (Real.sqrt n₀ / ξ)
    exact hd.congr_of_eventuallyEq hdg_eq
  have hlap_eq :
      laplacian3D (fun x => Real.sqrt (abrikosovDensity n₀ (fun ρ => R (ρ / ξ)) x)) r =
        (Real.sqrt n₀ / ξ ^ 2) * (deriv (deriv R) u + deriv R u / u) := by
    have hsame_lap :
        laplacian3D (fun x => Real.sqrt (abrikosovDensity n₀ (fun ρ => R (ρ / ξ)) x)) r =
          laplacian3D (fun x => g (cylRadius x)) r := by
      rw [laplacian3D_def, laplacian3D_def]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hpd_ev : ∀ᶠ x in 𝓝 r,
          partialDeriv3D i (fun y => Real.sqrt (abrikosovDensity n₀ (fun ρ => R (ρ / ξ)) y)) x =
            partialDeriv3D i (fun y => g (cylRadius y)) x := by
        filter_upwards [eventually_eventually_nhds.mpr hsqrt_ev] with x hx
        have hAt_x := (continuous_update_slice x i).continuousAt (x := x i)
        have hslice : ∀ᶠ t in 𝓝 (x i),
            Real.sqrt (abrikosovDensity n₀ (fun ρ => R (ρ / ξ)) (Function.update x i t)) =
              g (cylRadius (Function.update x i t)) :=
          hAt_x.tendsto.eventually (by rw [Function.update_eq_self]; exact hx)
        rw [partialDeriv3D_def, partialDeriv3D_def]
        exact Filter.EventuallyEq.deriv_eq hslice
      have hAt_r := (continuous_update_slice r i).continuousAt (x := r i)
      have hslice2 : ∀ᶠ t in 𝓝 (r i),
          partialDeriv3D i (fun y => Real.sqrt (abrikosovDensity n₀ (fun ρ => R (ρ / ξ)) y))
              (Function.update r i t) =
            partialDeriv3D i (fun y => g (cylRadius y)) (Function.update r i t) :=
        hAt_r.tendsto.eventually (by rw [Function.update_eq_self]; exact hpd_ev)
      rw [partialDeriv3D_def, partialDeriv3D_def]
      exact Filter.EventuallyEq.deriv_eq hslice2
    rw [hsame_lap, laplacian3D_radial g hρ hg_nhds hg'_diff, hd2g_val, hdg_val]
    have hu_eq : u = cylRadius r / ξ := rfl
    rw [hu_eq]
    field_simp [hξ_ne, hρ_ne]
  have hv_sq :
      dotSq3D (flowVelocity3D ℏ m e c (fun x => (l : ℝ) * φ x)
        (abrikosovVectorPotential ℏ c e l (fun ρ => F (ρ / ξ))) r) =
      (ℏ * (l : ℝ) / m) ^ 2 * (F u / (u * ξ)) ^ 2 := by
    have hv := abrikosovFlowVelocity_eq (m := m) hℏ he hc l (fun ρ => F (ρ / ξ)) φ r hGradφ hDiffφ
    rw [dotSq3D_def]
    have hsum :
        (∑ i : Fin 3, (flowVelocity3D ℏ m e c (fun x => (l : ℝ) * φ x)
          (abrikosovVectorPotential ℏ c e l (fun ρ => F (ρ / ξ))) r i) ^ 2) =
        ((ℏ * (l : ℝ) / m) * (F u / cylRadius r)) ^ 2 * dotSq3D (cylUnitPhi r) := by
      rw [dotSq3D_def, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hv i]
      ring
    rw [hsum, dotSq3D_cylUnitPhi hρ, mul_one]
    have hρu : cylRadius r = u * ξ := by simp only [u]; field_simp [hξ_ne]
    rw [hρu]
    ring
  rw [madelungGLEquation3D_iff, madelungGLEquationLHS3D_def] at hGL
  rw [hv_sq, hlap_eq] at hGL
  have hsqrt_val :
      Real.sqrt (abrikosovDensity n₀ (fun ρ => R (ρ / ξ)) r) = Real.sqrt n₀ * R u := by
    rw [abrikosovDensity_apply, Real.sqrt_mul hn₀.le, Real.sqrt_sq hRpos.le]
  rw [hsqrt_val, abrikosovDensity_apply] at hGL
  have hξsq : ξ ^ 2 = ℏ ^ 2 / (2 * m ^ 2 * s ^ 2) :=
    (coherenceLength_sq ℏ m s).trans (coherenceLengthSq_def ℏ m s)
  have hsqrt_n₀_ne : Real.sqrt n₀ ≠ 0 := (Real.sqrt_pos.mpr hn₀).ne'
  have hRu_ne : R u ≠ 0 := hRpos.ne'
  have hms2_ne : m * s ^ 2 ≠ 0 := mul_ne_zero hm.ne' (pow_ne_zero 2 hs)
  have h1 :
      (m * ((ℏ * (l : ℝ) / m) ^ 2 * (F u / (u * ξ)) ^ 2) / 2 +
        m * s ^ 2 / n₀ * (n₀ * (R u) ^ 2 - n₀) -
        ℏ ^ 2 / (2 * m) * ((Real.sqrt n₀ / ξ ^ 2 * (deriv (deriv R) u + deriv R u / u)) /
          (Real.sqrt n₀ * R u))) =
      -(m * s ^ 2 / R u) *
        (deriv (deriv R) u + deriv R u / u -
          ((l : ℝ) ^ 2 * (F u / u) ^ 2) * R u - R u * ((R u) ^ 2 - 1)) := by
    have hℏ2_eq : ℏ ^ 2 / (2 * m * ξ ^ 2) = m * s ^ 2 := by
      rw [hξsq]
      field_simp [hℏ, hm.ne', hs]
    have hterm1 :
        m * ((ℏ * (l : ℝ) / m) ^ 2 * (F u / (u * ξ)) ^ 2) / 2 =
          (m * s ^ 2) * ((l : ℝ) ^ 2 * (F u / u) ^ 2) := by
      rw [← hℏ2_eq]
      field_simp [hm.ne', hξ_ne, hu_ne]
    have hterm2 :
        m * s ^ 2 / n₀ * (n₀ * (R u) ^ 2 - n₀) = (m * s ^ 2) * ((R u) ^ 2 - 1) := by
      field_simp [hn₀.ne']
    have hterm3 :
        ℏ ^ 2 / (2 * m) * ((Real.sqrt n₀ / ξ ^ 2 * (deriv (deriv R) u + deriv R u / u)) /
          (Real.sqrt n₀ * R u)) =
          (m * s ^ 2 / R u) * (deriv (deriv R) u + deriv R u / u) := by
      rw [← hℏ2_eq]
      field_simp [hsqrt_n₀_ne, hRu_ne, hm.ne', hξ_ne]
    rw [hterm1, hterm2, hterm3]
    field_simp [hRu_ne]
    ring
  rw [h1] at hGL
  rw [abrikosovEq1_iff]
  have hfac : -(m * s ^ 2 / R u) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hms2_ne hRu_ne)
  exact (mul_eq_zero.mp hGL).resolve_left hfac

/-- Derivation of the second Abrikosov equation (Eq. 19) by substituting the Abrikosov
ansatz (Eqs. 14–16) into Ampère's law in the Madelung representation (Eq. 9) in coherence-length
units $u = \rho / \xi$ (`sarma4.tex:159–168`). -/
theorem abrikosovEq2_of_madelungAmpere {ℏ m e c n₀ s : ℝ}
    (hℏ : ℏ ≠ 0) (hm : 0 < m) (he : e ≠ 0) (hc : c ≠ 0) (hn₀ : 0 < n₀) (hs : s ≠ 0)
    {l : ℤ} (hl : l ≠ 0) (R F : ℝ → ℝ) (φ : (Fin 3 → ℝ) → ℝ) {r : Fin 3 → ℝ}
    (hρ : 0 < cylRadius r)
    (hF_nhds : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ F (cylRadius x / coherenceLength ℏ m s))
    (hF' : DifferentiableAt ℝ (deriv F) (cylRadius r / coherenceLength ℏ m s))
    (hGradφ : ∀ i : Fin 3, partialDeriv3D i φ r = cylUnitPhi r i / cylRadius r)
    (hDiffφ : ∀ i : Fin 3,
      DifferentiableAt ℝ (fun t : ℝ => φ (Function.update r i t)) (r i))
    (hAmpere : MadelungAmpereLaw3D ℏ m e c
      (abrikosovDensity n₀ (fun ρ => R (ρ / coherenceLength ℏ m s)))
      (fun x => (l : ℝ) * φ x)
      (abrikosovVectorPotential ℏ c e l (fun ρ => F (ρ / coherenceLength ℏ m s))) r) :
    AbrikosovEq2 (glParameter ℏ m e c n₀ s) R F (cylRadius r / coherenceLength ℏ m s) := by
  set ξ : ℝ := coherenceLength ℏ m s
  set u : ℝ := cylRadius r / ξ
  have hξ_pos : 0 < ξ := coherenceLength_pos hℏ hm.ne' hs
  have hξ_ne : ξ ≠ 0 := hξ_pos.ne'
  have hρ_ne : cylRadius r ≠ 0 := hρ.ne'
  have hu_pos : 0 < u := div_pos hρ hξ_pos
  have hu_ne : u ≠ 0 := hu_pos.ne'
  let Fξ : ℝ → ℝ := fun ρ => F (ρ / ξ)
  have hFξ_nhds : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ Fξ (cylRadius x) := by
    filter_upwards [hF_nhds] with x hx
    exact hx.comp (cylRadius x) (differentiableAt_id.div_const ξ)
  have hρ_nhds : ∀ᶠ x in 𝓝 r, 0 < cylRadius x := by
    have hcont : Continuous cylRadius := by unfold cylRadius; fun_prop
    exact hcont.continuousAt.eventually (Ioi_mem_nhds hρ)
  have hH_nhds : ∀ᶠ x in 𝓝 r, ∀ i : Fin 3,
      magneticField3D (abrikosovVectorPotential ℏ c e l Fξ) x i =
        abrikosovMagneticFieldProfile ℏ c e l Fξ (cylRadius x) * cylUnitZ i := by
    filter_upwards [hρ_nhds, hFξ_nhds] with x hxρ hxF
    exact abrikosov_magneticField_eq ℏ c e l Fξ hxρ hxF
  let Hprof : ℝ → ℝ := fun ρ => -(ℏ * c * (l : ℝ) / (e * ξ ^ 2)) * (deriv F (ρ / ξ) / (ρ / ξ))
  have hHprof_nhds : ∀ᶠ x in 𝓝 r,
      abrikosovMagneticFieldProfile ℏ c e l Fξ (cylRadius x) = Hprof (cylRadius x) := by
    filter_upwards [hρ_nhds, hF_nhds] with x hxρ hxF
    rw [abrikosovMagneticFieldProfile_def]
    have hd : deriv Fξ (cylRadius x) = deriv F (cylRadius x / ξ) / ξ := by
      have hdiv : HasDerivAt (fun t : ℝ => t / ξ) (1 / ξ) (cylRadius x) :=
        (hasDerivAt_id (cylRadius x)).div_const ξ
      have hcomp := hxF.hasDerivAt.comp (cylRadius x) hdiv
      have h1 : deriv Fξ (cylRadius x) = deriv F (cylRadius x / ξ) * (1 / ξ) := hcomp.deriv
      rw [h1]
      ring
    rw [hd]
    simp only [Hprof]
    have hxρ_ne : cylRadius x ≠ 0 := hxρ.ne'
    field_simp [hξ_ne, hxρ_ne, he]
  have hHprof_diff : DifferentiableAt ℝ Hprof (cylRadius r) := by
    have hdiv : DifferentiableAt ℝ (fun ρ : ℝ => ρ / ξ) (cylRadius r) :=
      differentiableAt_id.div_const ξ
    have h1 : DifferentiableAt ℝ (fun ρ : ℝ => deriv F (ρ / ξ)) (cylRadius r) :=
      DifferentiableAt.comp (f := fun ρ : ℝ => ρ / ξ) (cylRadius r) hF' hdiv
    exact (h1.div hdiv hu_ne).const_mul _
  have hHprof_deriv :
      deriv Hprof (cylRadius r) =
        -(ℏ * c * (l : ℝ) / (e * ξ ^ 3)) * ((deriv (deriv F) u * u - deriv F u) / u ^ 2) := by
    have hdiv : HasDerivAt (fun ρ : ℝ => ρ / ξ) (1 / ξ) (cylRadius r) :=
      (hasDerivAt_id (cylRadius r)).div_const ξ
    have h1 := hF'.hasDerivAt.comp (cylRadius r) hdiv
    have hq := (h1.div hdiv hu_ne).const_mul (-(ℏ * c * (l : ℝ) / (e * ξ ^ 2)))
    have hd :
        deriv Hprof (cylRadius r) =
          -(ℏ * c * (l : ℝ) / (e * ξ ^ 2)) *
            ((deriv (deriv F) u * (1 / ξ) * u - deriv F u * (1 / ξ)) / u ^ 2) :=
      hq.deriv
    rw [hd]
    field_simp [hξ_ne, hu_ne, he]
  have hcurl0 :
      curl3D (magneticField3D (abrikosovVectorPotential ℏ c e l Fξ)) r 0 =
        deriv Hprof (cylRadius r) * (r 1 / cylRadius r) := by
    rw [curl3D_zero]
    have hdyHz :
        partialDeriv3D 1 (fun x => magneticField3D (abrikosovVectorPotential ℏ c e l Fξ) x 2) r =
          partialDeriv3D 1 (fun x => Hprof (cylRadius x)) r := by
      have hAt := (continuous_update_slice r 1).continuousAt (x := r 1)
      have hev1 : ∀ᶠ t in 𝓝 (r 1), ∀ i : Fin 3,
          magneticField3D (abrikosovVectorPotential ℏ c e l Fξ) (Function.update r 1 t) i =
            abrikosovMagneticFieldProfile ℏ c e l Fξ (cylRadius (Function.update r 1 t)) *
              cylUnitZ i :=
        hAt.tendsto.eventually (by rw [Function.update_eq_self]; exact hH_nhds)
      have hev2 : ∀ᶠ t in 𝓝 (r 1),
          abrikosovMagneticFieldProfile ℏ c e l Fξ (cylRadius (Function.update r 1 t)) =
            Hprof (cylRadius (Function.update r 1 t)) :=
        hAt.tendsto.eventually (by rw [Function.update_eq_self]; exact hHprof_nhds)
      rw [partialDeriv3D_def, partialDeriv3D_def]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [hev1, hev2] with t ht1 ht2
      rw [ht1 2, cylUnitZ_two, mul_one, ht2]
    have hdzHy :
        partialDeriv3D 2 (fun x => magneticField3D (abrikosovVectorPotential ℏ c e l Fξ) x 1) r =
          0 := by
      have hAt := (continuous_update_slice r 2).continuousAt (x := r 2)
      have hev1 : ∀ᶠ t in 𝓝 (r 2), ∀ i : Fin 3,
          magneticField3D (abrikosovVectorPotential ℏ c e l Fξ) (Function.update r 2 t) i =
            abrikosovMagneticFieldProfile ℏ c e l Fξ (cylRadius (Function.update r 2 t)) *
              cylUnitZ i :=
        hAt.tendsto.eventually (by rw [Function.update_eq_self]; exact hH_nhds)
      rw [partialDeriv3D_def]
      have heq0 :
          (fun t : ℝ => magneticField3D (abrikosovVectorPotential ℏ c e l Fξ)
            (Function.update r 2 t) 1) =ᶠ[𝓝 (r 2)] fun _ => 0 := by
        filter_upwards [hev1] with t ht1
        rw [ht1 1, cylUnitZ_one, mul_zero]
      rw [heq0.deriv_eq, deriv_const]
    rw [hdyHz, hdzHy, sub_zero, partialDeriv3D_radial_one Hprof hρ hHprof_diff]
  have hcurl1 :
      curl3D (magneticField3D (abrikosovVectorPotential ℏ c e l Fξ)) r 1 =
        -(deriv Hprof (cylRadius r) * (r 0 / cylRadius r)) := by
    rw [curl3D_one]
    have hdzHx :
        partialDeriv3D 2 (fun x => magneticField3D (abrikosovVectorPotential ℏ c e l Fξ) x 0) r =
          0 := by
      have hAt := (continuous_update_slice r 2).continuousAt (x := r 2)
      have hev1 : ∀ᶠ t in 𝓝 (r 2), ∀ i : Fin 3,
          magneticField3D (abrikosovVectorPotential ℏ c e l Fξ) (Function.update r 2 t) i =
            abrikosovMagneticFieldProfile ℏ c e l Fξ (cylRadius (Function.update r 2 t)) *
              cylUnitZ i :=
        hAt.tendsto.eventually (by rw [Function.update_eq_self]; exact hH_nhds)
      rw [partialDeriv3D_def]
      have heq0 :
          (fun t : ℝ => magneticField3D (abrikosovVectorPotential ℏ c e l Fξ)
            (Function.update r 2 t) 0) =ᶠ[𝓝 (r 2)] fun _ => 0 := by
        filter_upwards [hev1] with t ht1
        rw [ht1 0, cylUnitZ_zero, mul_zero]
      rw [heq0.deriv_eq, deriv_const]
    have hdxHz :
        partialDeriv3D 0 (fun x => magneticField3D (abrikosovVectorPotential ℏ c e l Fξ) x 2) r =
          partialDeriv3D 0 (fun x => Hprof (cylRadius x)) r := by
      have hAt := (continuous_update_slice r 0).continuousAt (x := r 0)
      have hev1 : ∀ᶠ t in 𝓝 (r 0), ∀ i : Fin 3,
          magneticField3D (abrikosovVectorPotential ℏ c e l Fξ) (Function.update r 0 t) i =
            abrikosovMagneticFieldProfile ℏ c e l Fξ (cylRadius (Function.update r 0 t)) *
              cylUnitZ i :=
        hAt.tendsto.eventually (by rw [Function.update_eq_self]; exact hH_nhds)
      have hev2 : ∀ᶠ t in 𝓝 (r 0),
          abrikosovMagneticFieldProfile ℏ c e l Fξ (cylRadius (Function.update r 0 t)) =
            Hprof (cylRadius (Function.update r 0 t)) :=
        hAt.tendsto.eventually (by rw [Function.update_eq_self]; exact hHprof_nhds)
      rw [partialDeriv3D_def, partialDeriv3D_def]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [hev1, hev2] with t ht1 ht2
      rw [ht1 2, cylUnitZ_two, mul_one, ht2]
    rw [hdzHx, hdxHz, zero_sub, partialDeriv3D_radial_zero Hprof hρ hHprof_diff]
  rw [madelungAmpereLaw3D_iff] at hAmpere
  have hv := abrikosovFlowVelocity_eq (m := m) hℏ he hc l Fξ φ r hGradφ hDiffφ
  have hA0 := hAmpere 0
  have hA1 := hAmpere 1
  rw [hcurl0, hv 0, abrikosovDensity_apply, cylUnitPhi_zero] at hA0
  rw [hcurl1, hv 1, abrikosovDensity_apply, cylUnitPhi_one] at hA1
  have hscalar :
      -deriv Hprof (cylRadius r) =
        (4 * Real.pi / c) * e * (n₀ * (R u) ^ 2) * ((ℏ * (l : ℝ) / m) * (F u / cylRadius r)) := by
    change deriv Hprof (cylRadius r) * (r 1 / cylRadius r) =
        (4 * Real.pi / c) * e * (n₀ * (R u) ^ 2) *
          ((ℏ * (l : ℝ) / m) * (F u / cylRadius r) * (-(r 1) / cylRadius r)) at hA0
    change -(deriv Hprof (cylRadius r) * (r 0 / cylRadius r)) =
        (4 * Real.pi / c) * e * (n₀ * (R u) ^ 2) *
          ((ℏ * (l : ℝ) / m) * (F u / cylRadius r) * (r 0 / cylRadius r)) at hA1
    by_cases hr1 : r 1 ≠ 0
    · have hmul :
          (-deriv Hprof (cylRadius r)) * (-(r 1) / cylRadius r) =
            ((4 * Real.pi / c) * e * (n₀ * (R u) ^ 2) *
              ((ℏ * (l : ℝ) / m) * (F u / cylRadius r))) * (-(r 1) / cylRadius r) := by
        calc
          (-deriv Hprof (cylRadius r)) * (-(r 1) / cylRadius r) =
              deriv Hprof (cylRadius r) * (r 1 / cylRadius r) := by ring
          _ = (4 * Real.pi / c) * e * (n₀ * (R u) ^ 2) *
                ((ℏ * (l : ℝ) / m) * (F u / cylRadius r) * (-(r 1) / cylRadius r)) := hA0
          _ = ((4 * Real.pi / c) * e * (n₀ * (R u) ^ 2) *
                ((ℏ * (l : ℝ) / m) * (F u / cylRadius r))) * (-(r 1) / cylRadius r) := by ring
      exact mul_right_cancel₀ (div_ne_zero (neg_ne_zero.mpr hr1) hρ_ne) hmul
    · push Not at hr1
      have hr0 : r 0 ≠ 0 := by
        intro h0
        have hsq := cylRadius_sq r
        rw [h0, hr1] at hsq
        nlinarith [hρ]
      have hmul :
          (-deriv Hprof (cylRadius r)) * (r 0 / cylRadius r) =
            ((4 * Real.pi / c) * e * (n₀ * (R u) ^ 2) *
              ((ℏ * (l : ℝ) / m) * (F u / cylRadius r))) * (r 0 / cylRadius r) := by
        calc
          (-deriv Hprof (cylRadius r)) * (r 0 / cylRadius r) =
              -(deriv Hprof (cylRadius r) * (r 0 / cylRadius r)) := by ring
          _ = (4 * Real.pi / c) * e * (n₀ * (R u) ^ 2) *
                ((ℏ * (l : ℝ) / m) * (F u / cylRadius r) * (r 0 / cylRadius r)) := hA1
          _ = ((4 * Real.pi / c) * e * (n₀ * (R u) ^ 2) *
                ((ℏ * (l : ℝ) / m) * (F u / cylRadius r))) * (r 0 / cylRadius r) := by ring
      exact mul_right_cancel₀ (div_ne_zero hr0 hρ_ne) hmul
  rw [hHprof_deriv] at hscalar
  have hρu : cylRadius r = u * ξ := by simp only [u]; field_simp [hξ_ne]
  rw [hρu] at hscalar
  have hlR : (l : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hl
  have hκsq : glParameter ℏ m e c n₀ s ^ 2 =
      (m ^ 3 * s ^ 2 * c ^ 2) / (2 * Real.pi * n₀ * e ^ 2 * ℏ ^ 2) :=
    glParameter_sq hℏ hm he hn₀ hs
  have hξsq : ξ ^ 2 = ℏ ^ 2 / (2 * m ^ 2 * s ^ 2) :=
    (coherenceLength_sq ℏ m s).trans (coherenceLengthSq_def ℏ m s)
  have hκ_pos : 0 < glParameter ℏ m e c n₀ s := glParameter_pos hℏ hm he hc hn₀ hs
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [abrikosovEq2_iff]
  have hcoeff :
      (4 * Real.pi / c) * e * n₀ * (ℏ * (l : ℝ) / m) * (e * ξ ^ 2 / (ℏ * c * (l : ℝ))) =
        1 / glParameter ℏ m e c n₀ s ^ 2 := by
    rw [hκsq, hξsq]
    field_simp [hℏ, hm.ne', he, hc, hn₀.ne', hs, hlR, hpi]
    ring
  have hstep :
      (deriv (deriv F) u * u - deriv F u) / u ^ 2 =
        (1 / glParameter ℏ m e c n₀ s ^ 2) * (R u) ^ 2 * (F u / u) := by
    have hmul :
        (ℏ * c * (l : ℝ) / (e * ξ ^ 3)) * ((deriv (deriv F) u * u - deriv F u) / u ^ 2) =
          (ℏ * c * (l : ℝ) / (e * ξ ^ 3)) *
            ((1 / glParameter ℏ m e c n₀ s ^ 2) * (R u) ^ 2 * (F u / u)) := by
      rw [← hcoeff]
      have hLHS :
          (ℏ * c * (l : ℝ) / (e * ξ ^ 3)) * ((deriv (deriv F) u * u - deriv F u) / u ^ 2) =
            (4 * Real.pi / c) * e * (n₀ * (R u) ^ 2) *
              ((ℏ * (l : ℝ) / m) * (F u / (u * ξ))) := by
        linarith [hscalar]
      rw [hLHS]
      field_simp [hℏ, hm.ne', he, hc, hξ_ne, hlR, hu_ne]
    have hpref : ℏ * c * (l : ℝ) / (e * ξ ^ 3) ≠ 0 := by
      refine div_ne_zero (mul_ne_zero (mul_ne_zero hℏ hc) hlR)
        (mul_ne_zero he (pow_ne_zero 3 hξ_ne))
    exact mul_left_cancel₀ hpref hmul
  have hmul_u :
      u * ((deriv (deriv F) u * u - deriv F u) / u ^ 2) =
        u * ((1 / glParameter ℏ m e c n₀ s ^ 2) * (R u) ^ 2 * (F u / u)) :=
    congrArg (u * ·) hstep
  have hL : u * ((deriv (deriv F) u * u - deriv F u) / u ^ 2) =
      deriv (deriv F) u - deriv F u / u := by
    field_simp [hu_ne]
  have hR : u * ((1 / glParameter ℏ m e c n₀ s ^ 2) * (R u) ^ 2 * (F u / u)) =
      (1 / glParameter ℏ m e c n₀ s ^ 2) * (R u) ^ 2 * F u := by
    field_simp [hu_ne, hκ_pos.ne']
  rw [hL, hR] at hmul_u
  linarith

end Papers.arxiv_2410_05179
