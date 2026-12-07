module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Pham, Florian Faucher, Damien Fournier,
   Hélène Barucq, Laurent Gizon, "Assembling algorithm for Green's tensors and absorbing
   boundary conditions for Galbrun's equation in radial symmetry", arXiv:2401.17080 (v2),
   https://arxiv.org/abs/2401.17080. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2401_17080.Background

/-!
# Spectral Parameters, Buoyancy Wavenumber, and Schrödinger Potential

Formalizes Section 2.2 and the Schrödinger potential definitions of Section 3.1 of Ha Pham,
Florian Faucher, Damien Fournier, Hélène Barucq, and Laurent Gizon, *Assembling algorithm for
Green's tensors and absorbing boundary conditions for Galbrun's equation in radial symmetry*
(`arXiv:2401.17080v2`).

## Main declarations

- `Papers.arxiv_2401_17080.SolarBackground.sigmaSq`, `k0Sq`, `F0`, `frakF`, `Fell`,
  `liouvilleFactor`: Complex frequency, wavenumber, radial factors, and Liouville change of
  variable.
- `Papers.arxiv_2401_17080.SolarBackground.lambFreqSq`, `genLambFreqSq`,
  `IsLambSingularity`: Lamb and generalized Lamb frequencies and Lamb singularities.
- `Papers.arxiv_2401_17080.SolarBackground.buoyancyFreqSq`, `genBuoyancyFreqSq`,
  `kBuoyancySq`, `kBuoyancySq_eq`: Buoyancy frequency and the generalized buoyancy wavenumber
  identity.
- `Papers.arxiv_2401_17080.SolarBackground.potentialV`, `potentialV_eq_scattering`:
  Modal Schrödinger potential $V_\ell(r)$ and the exact equivalence between its cut-off /
  horizontal-wavenumber form and its scattering-theory form for all $\ell \ge 0$.

## Source correspondence

- `sections/2.notations_v3.tex`: Equations `eq:sigma-and-k0`, `sfFell::def`, `unif_inth_ell`,
  `Lambsing::def`, `physfreq::def`, Eq. (2.14) (`kBuoyancySq_eq`), `eq:auxiliary-functions-main`,
  `eq:auxiliary-sch-main`.
- `sections/3.forward.tex`: Equation `Vell::def` and the scattering-theory form of $V_\ell$.

## Formalization Notes

None in the definitions and identities of this module.
-/

@[expose] public section

namespace Papers.arxiv_2401_17080

namespace SolarBackground

variable (B : SolarBackground)

/-! ### Wavenumbers and Liouville factors -/

/-- Squared complex frequency $\sigma^2(r, \omega) = \omega^2 + 2\mathrm{i}\omega\Gamma(\omega, r)$.
-/
noncomputable def sigmaSq (ω r : ℝ) : ℂ :=
  ((ω ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (ω : ℂ) * (B.Gamma ω r : ℂ)

theorem sigmaSq_def (ω r : ℝ) :
    B.sigmaSq ω r = ((ω ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (ω : ℂ) * (B.Gamma ω r : ℂ) :=
  rfl

@[simp]
theorem sigmaSq_re (ω r : ℝ) : (B.sigmaSq ω r).re = ω ^ 2 := by
  simp [sigmaSq, -Complex.ofReal_pow]

@[simp]
theorem sigmaSq_im (ω r : ℝ) : (B.sigmaSq ω r).im = 2 * ω * B.Gamma ω r := by
  simp [sigmaSq, -Complex.ofReal_pow]

/-- Squared dimensionless acoustic wavenumber $k_0^2(r) = R_{\mathrm{S}}^2 \sigma^2(r) / c_0^2(r)$.
-/
noncomputable def k0Sq (ω r : ℝ) : ℂ :=
  ((B.Rsun ^ 2 : ℝ) : ℂ) * (B.sigmaSq ω r / ((B.c0 r ^ 2 : ℝ) : ℂ))

theorem k0Sq_def (ω r : ℝ) :
    B.k0Sq ω r = ((B.Rsun ^ 2 : ℝ) : ℂ) * (B.sigmaSq ω r / ((B.c0 r ^ 2 : ℝ) : ℂ)) :=
  rfl

theorem k0Sq_im (ω r : ℝ) :
    (B.k0Sq ω r).im = B.Rsun ^ 2 * (2 * ω * B.Gamma ω r) / B.c0 r ^ 2 := by
  rw [k0Sq, Complex.im_ofReal_mul, Complex.div_ofReal_im, sigmaSq_im]
  ring

theorem k0Sq_re (ω r : ℝ) :
    (B.k0Sq ω r).re = B.Rsun ^ 2 * ω ^ 2 / B.c0 r ^ 2 := by
  rw [k0Sq, Complex.re_ofReal_mul, Complex.div_ofReal_re, sigmaSq_re]
  ring

/-- Auxiliary radial coefficient $\mathsf{F}_0(r; \omega) = k_0^2(r) r^2 - r E_{\mathrm{he}}(r)$.
-/
noncomputable def F0 (ω r : ℝ) : ℂ :=
  B.k0Sq ω r * (r : ℂ) ^ 2 - (r : ℂ) * (B.Ehe r : ℂ)

theorem F0_def (ω r : ℝ) :
    B.F0 ω r = B.k0Sq ω r * (r : ℂ) ^ 2 - (r : ℂ) * (B.Ehe r : ℂ) :=
  rfl

/-- Auxiliary radial weight $\mathfrak{F}(r; \omega) = c_0^2(r) \rho_0(r) \mathsf{F}_0(r; \omega)$.
-/
noncomputable def frakF (ω r : ℝ) : ℂ :=
  ((B.c0 r ^ 2 * B.rho0 r : ℝ) : ℂ) * B.F0 ω r

theorem frakF_def (ω r : ℝ) :
    B.frakF ω r = ((B.c0 r ^ 2 * B.rho0 r : ℝ) : ℂ) * B.F0 ω r :=
  rfl

theorem frakF_eq_gamma_p0_mul_F0 (ω : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    B.frakF ω r = ((B.gamma r * B.p0 r : ℝ) : ℂ) * B.F0 ω r := by
  rw [frakF, B.adiabatic r hr]

/-- Modal radial coefficient $\mathsf{F}_\ell(r; \omega) = k_0^2 r^2 - r E_{\mathrm{he}} -
\ell(\ell+1)$. -/
noncomputable def Fell (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  B.k0Sq ω r * (r : ℂ) ^ 2 - (r : ℂ) * (B.Ehe r : ℂ) - ((ℓ * (ℓ + 1) : ℕ) : ℂ)

theorem Fell_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.Fell ω ℓ r =
      B.k0Sq ω r * (r : ℂ) ^ 2 - (r : ℂ) * (B.Ehe r : ℂ) - ((ℓ * (ℓ + 1) : ℕ) : ℂ) :=
  rfl

theorem Fell_eq_F0_sub (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.Fell ω ℓ r = B.F0 ω r - ((ℓ * (ℓ + 1) : ℕ) : ℂ) :=
  rfl

@[simp]
theorem Fell_zero (ω r : ℝ) : B.Fell ω 0 r = B.F0 ω r := by
  simp [Fell_eq_F0_sub]

theorem Fell_im (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    (B.Fell ω ℓ r).im = (B.Rsun ^ 2 * (2 * ω * B.Gamma ω r) / B.c0 r ^ 2) * r ^ 2 := by
  rw [Fell_eq_F0_sub, F0]
  have h2 : ((r : ℂ) * (B.Ehe r : ℂ)).im = 0 := by
    rw [← Complex.ofReal_mul]; exact Complex.ofReal_im _
  have h3 : (B.k0Sq ω r * (r : ℂ) ^ 2).im = (B.k0Sq ω r).im * r ^ 2 := by
    rw [← Complex.ofReal_pow, mul_comm, Complex.im_ofReal_mul, mul_comm]
  simp [h2, h3, B.k0Sq_im]

theorem F0_im (ω r : ℝ) :
    (B.F0 ω r).im = (B.Rsun ^ 2 * (2 * ω * B.Gamma ω r) / B.c0 r ^ 2) * r ^ 2 := by
  simpa using B.Fell_im ω 0 r

theorem Fell_im_pos {ω r : ℝ} {ℓ : ℕ} (hω : 0 < ω) (hr : 0 < r) (hΓ : 0 < B.Gamma ω r) :
    0 < (B.Fell ω ℓ r).im := by
  rw [B.Fell_im]
  have hRsun : 0 < B.Rsun := B.Rsun_pos
  have hc0 : 0 < B.c0 r := B.c0_pos r (le_of_lt hr)
  positivity

theorem Fell_ne_zero_of_pos {ω r : ℝ} {ℓ : ℕ} (hω : 0 < ω) (hr : 0 < r)
    (hΓ : 0 < B.Gamma ω r) : B.Fell ω ℓ r ≠ 0 := by
  intro h
  have him := B.Fell_im_pos (ℓ := ℓ) hω hr hΓ
  rw [h, Complex.zero_im] at him
  exact lt_irrefl 0 him

theorem F0_ne_zero_of_pos {ω r : ℝ} (hω : 0 < ω) (hr : 0 < r) (hΓ : 0 < B.Gamma ω r) :
    B.F0 ω r ≠ 0 := by
  simpa using B.Fell_ne_zero_of_pos (ℓ := 0) hω hr hΓ

/-- Squared Lamb frequency $S_\ell^2(r) = \ell(\ell+1) c_0^2(r) / (r^2 R_{\mathrm{S}}^2)$. -/
noncomputable def lambFreqSq (ℓ : ℕ) (r : ℝ) : ℝ :=
  ((ℓ * (ℓ + 1) : ℕ) : ℝ) * (B.c0 r ^ 2 / (r ^ 2 * B.Rsun ^ 2))

theorem lambFreqSq_def (ℓ : ℕ) (r : ℝ) :
    B.lambFreqSq ℓ r = ((ℓ * (ℓ + 1) : ℕ) : ℝ) * (B.c0 r ^ 2 / (r ^ 2 * B.Rsun ^ 2)) :=
  rfl

/-- Squared generalized Lamb frequency
$\mathcal{S}_\ell^2(r) = S_\ell^2(r) + \frac{c_0^2(r)}{R_{\mathrm{S}}^2} \frac{E_{\mathrm{he}}(r)}
{r}$. -/
noncomputable def genLambFreqSq (ℓ : ℕ) (r : ℝ) : ℝ :=
  B.lambFreqSq ℓ r + (B.c0 r ^ 2 / B.Rsun ^ 2) * (B.Ehe r / r)

theorem genLambFreqSq_def (ℓ : ℕ) (r : ℝ) :
    B.genLambFreqSq ℓ r = B.lambFreqSq ℓ r + (B.c0 r ^ 2 / B.Rsun ^ 2) * (B.Ehe r / r) :=
  rfl

theorem genLambFreqSq_eq_lambFreqSq_interior {ℓ : ℕ} {r : ℝ} (hr : r ∈ Set.Icc 0 B.rs) :
    B.genLambFreqSq ℓ r = B.lambFreqSq ℓ r := by
  rw [genLambFreqSq, Ehe_def, B.hydrostatic_interior r hr]
  simp

/-- A Lamb singularity occurs for $\ell > 0$ at $(r; \omega, \ell)$ when
$\mathsf{F}_\ell(r; \omega) = 0$. -/
def IsLambSingularity (ω : ℝ) (ℓ : ℕ) (r : ℝ) : Prop :=
  0 < ℓ ∧ B.Fell ω ℓ r = 0

@[simp]
theorem isLambSingularity_iff (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.IsLambSingularity ω ℓ r ↔ 0 < ℓ ∧ B.Fell ω ℓ r = 0 :=
  Iff.rfl

/-- Factorization $\mathsf{F}_\ell(r; \omega) = \frac{r^2 R_{\mathrm{S}}^2}{c_0^2(r)}
(\sigma^2(r, \omega) - \mathcal{S}_\ell^2(r))$. -/
theorem Fell_eq_factor_sigmaSq_sub_genLambFreqSq (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hr : 0 < r) :
    B.Fell ω ℓ r =
      ((r ^ 2 * B.Rsun ^ 2 / B.c0 r ^ 2 : ℝ) : ℂ) *
        (B.sigmaSq ω r - (B.genLambFreqSq ℓ r : ℂ)) := by
  rw [Fell, k0Sq, genLambFreqSq, lambFreqSq]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  have hRsun : (B.Rsun : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt B.Rsun_pos)
  have hc0 : (B.c0 r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (B.c0_pos r (le_of_lt hr)))
  push_cast
  field_simp [hr0, hRsun, hc0]
  ring

/-- Without attenuation ($\Gamma(\omega, r) = 0$), $\mathsf{F}_\ell(r; \omega) = 0$ holds precisely
when $\omega^2 = \mathcal{S}_\ell^2(r)$. -/
theorem Fell_eq_zero_iff_of_Gamma_zero {ω r : ℝ} {ℓ : ℕ} (hr : 0 < r) (hΓ : B.Gamma ω r = 0) :
    B.Fell ω ℓ r = 0 ↔ ω ^ 2 = B.genLambFreqSq ℓ r := by
  rw [B.Fell_eq_factor_sigmaSq_sub_genLambFreqSq ω ℓ hr]
  have hfac : ((r ^ 2 * B.Rsun ^ 2 / B.c0 r ^ 2 : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    have hRsun : 0 < B.Rsun := B.Rsun_pos
    have hc0 : 0 < B.c0 r := B.c0_pos r (le_of_lt hr)
    positivity
  rw [mul_eq_zero, or_iff_right hfac, sub_eq_zero, sigmaSq, hΓ]
  simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_inj]

/-- Liouville change-of-variable factor
$\mathfrak{I}_\ell(r) = \frac{1}{r c_0 \sqrt{\rho_0}} \frac{\sqrt{\mathsf{F}_\ell}}
{\sqrt{\mathsf{F}_0}}$ using the principal complex square root. -/
noncomputable def liouvilleFactor (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  (1 / ((r * B.c0 r * Real.sqrt (B.rho0 r) : ℝ) : ℂ)) *
    (B.Fell ω ℓ r ^ ((1 : ℂ) / 2) / B.F0 ω r ^ ((1 : ℂ) / 2))

theorem liouvilleFactor_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.liouvilleFactor ω ℓ r =
      (1 / ((r * B.c0 r * Real.sqrt (B.rho0 r) : ℝ) : ℂ)) *
        (B.Fell ω ℓ r ^ ((1 : ℂ) / 2) / B.F0 ω r ^ ((1 : ℂ) / 2)) :=
  rfl

private theorem cpow_half_sq (z : ℂ) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [sq, ← Complex.cpow_add _ _ hz]
    norm_num

private theorem cpow_ofReal_pos_mul {c : ℝ} (hc : 0 < c) (z w : ℂ) (hw : w ≠ 0) :
    ((c : ℂ) * z) ^ w = (c : ℂ) ^ w * z ^ w := by
  by_cases hz : z = 0
  · subst hz
    simp [Complex.zero_cpow hw]
  · have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hc0 hz),
      Complex.cpow_def_of_ne_zero hc0, Complex.cpow_def_of_ne_zero hz,
      ← Complex.exp_add, ← add_mul]
    congr 2
    apply Complex.log_mul hc0 hz
    rw [Complex.arg_ofReal_of_nonneg (le_of_lt hc), zero_add]
    exact ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩

/-- Square of the Liouville factor:
$\mathfrak{I}_\ell^2(r) = \frac{\mathsf{F}_\ell(r)}{r^2 c_0^2(r) \rho_0(r) \mathsf{F}_0(r)}$. -/
theorem liouvilleFactor_sq (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hr : 0 < r) :
    B.liouvilleFactor ω ℓ r ^ 2 =
      B.Fell ω ℓ r / (((r ^ 2 * B.c0 r ^ 2 * B.rho0 r : ℝ) : ℂ) * B.F0 ω r) := by
  rw [liouvilleFactor, mul_pow, div_pow, div_pow, one_pow, cpow_half_sq, cpow_half_sq]
  have hsq : ((r * B.c0 r * Real.sqrt (B.rho0 r) : ℝ) : ℂ) ^ 2 =
      ((r ^ 2 * B.c0 r ^ 2 * B.rho0 r : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow]
    congr 1
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt (B.rho0_pos r (le_of_lt hr)))]
  rw [hsq]
  ring

theorem liouvilleFactor_zero (ω : ℝ) {r : ℝ} (hF0 : B.F0 ω r ≠ 0) :
    B.liouvilleFactor ω 0 r = 1 / ((r * B.c0 r * Real.sqrt (B.rho0 r) : ℝ) : ℂ) := by
  rw [liouvilleFactor, Fell_zero]
  have hne : B.F0 ω r ^ ((1 : ℂ) / 2) ≠ 0 := by
    intro h
    have hsq := cpow_half_sq (B.F0 ω r)
    rw [h] at hsq
    simp at hsq
    exact hF0 hsq.symm
  rw [div_self hne, mul_one]

/-- Equivalent frequency-ratio form of the Liouville factor in terms of $\sigma^2$ and
$\mathcal{S}_\ell^2$. -/
theorem liouvilleFactor_eq_freq_ratio (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hr : 0 < r) :
    B.liouvilleFactor ω ℓ r =
      (1 / ((r * B.c0 r * Real.sqrt (B.rho0 r) : ℝ) : ℂ)) *
        ((B.sigmaSq ω r - (B.genLambFreqSq ℓ r : ℂ)) ^ ((1 : ℂ) / 2) /
          (B.sigmaSq ω r - ((B.Ehe r / r * (B.c0 r ^ 2 / B.Rsun ^ 2) : ℝ) : ℂ)) ^
            ((1 : ℂ) / 2)) := by
  rw [liouvilleFactor]
  congr 1
  set c : ℝ := r ^ 2 * B.Rsun ^ 2 / B.c0 r ^ 2
  have hc_pos : 0 < c := by
    have hRsun : 0 < B.Rsun := B.Rsun_pos
    have hc0 : 0 < B.c0 r := B.c0_pos r (le_of_lt hr)
    positivity
  have hFell : B.Fell ω ℓ r = (c : ℂ) * (B.sigmaSq ω r - (B.genLambFreqSq ℓ r : ℂ)) :=
    B.Fell_eq_factor_sigmaSq_sub_genLambFreqSq ω ℓ hr
  have hF0 : B.F0 ω r =
      (c : ℂ) * (B.sigmaSq ω r - ((B.Ehe r / r * (B.c0 r ^ 2 / B.Rsun ^ 2) : ℝ) : ℂ)) := by
    have h := B.Fell_eq_factor_sigmaSq_sub_genLambFreqSq ω 0 hr
    rw [Fell_zero] at h
    rw [h]
    congr 2
    rw [genLambFreqSq, lambFreqSq]
    simp [mul_comm]
  have hhalf : ((1 : ℂ) / 2) ≠ 0 := by norm_num
  rw [hFell, hF0, cpow_ofReal_pos_mul hc_pos _ _ hhalf, cpow_ofReal_pos_mul hc_pos _ _ hhalf]
  have hcne : (c : ℂ) ^ ((1 : ℂ) / 2) ≠ 0 := by
    intro h
    have hsq := cpow_half_sq (c : ℂ)
    rw [h] at hsq
    simp at hsq
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos) hsq.symm
  exact mul_div_mul_left _ _ hcne

/-! ### Buoyancy frequency and wavenumber -/

/-- Squared Brunt–Väisälä buoyancy frequency
$N^2(r) = \frac{\phi_0'(r)}{R_{\mathrm{S}}^2}(\alpha_{\rho_0}(r) - \alpha_{p_0}(r)/\gamma(r))$. -/
noncomputable def buoyancyFreqSq (r : ℝ) : ℝ :=
  (B.phi0Deriv r / B.Rsun ^ 2) * (invScaleHeight B.rho0 r - invScaleHeight B.p0 r / B.gamma r)

theorem buoyancyFreqSq_def (r : ℝ) :
    B.buoyancyFreqSq r =
      (B.phi0Deriv r / B.Rsun ^ 2) *
        (invScaleHeight B.rho0 r - invScaleHeight B.p0 r / B.gamma r) :=
  rfl

/-- Squared generalized buoyancy frequency $\mathcal{N}^2(r)$ extending $N^2(r)$ into the
non-hydrostatic atmosphere. -/
noncomputable def genBuoyancyFreqSq (r : ℝ) : ℝ :=
  B.buoyancyFreqSq r +
    (B.c0 r ^ 2 / B.Rsun ^ 2) *
      (deriv B.Ehe r -
        B.Ehe r * (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r -
          invScaleHeight B.p0 r / B.gamma r))

theorem genBuoyancyFreqSq_def (r : ℝ) :
    B.genBuoyancyFreqSq r =
      B.buoyancyFreqSq r +
        (B.c0 r ^ 2 / B.Rsun ^ 2) *
          (deriv B.Ehe r -
            B.Ehe r * (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r -
              invScaleHeight B.p0 r / B.gamma r)) :=
  rfl

/-- Squared dimensionless buoyancy wavenumber
$k_{\mathcal{N}}^2(r) := R_{\mathrm{S}}^2 \mathcal{N}^2(r) / c_0^2(r)$. -/
noncomputable def kBuoyancySq (r : ℝ) : ℝ :=
  B.Rsun ^ 2 * (B.genBuoyancyFreqSq r / B.c0 r ^ 2)

theorem kBuoyancySq_def (r : ℝ) :
    B.kBuoyancySq r = B.Rsun ^ 2 * (B.genBuoyancyFreqSq r / B.c0 r ^ 2) :=
  rfl

/-- Identity for the generalized buoyancy wavenumber:
$k_{\mathcal{N}}^2 = \frac{\phi_0''}{c_0^2} - (\frac{\alpha_{p_0}}{\gamma})' +
\frac{\alpha_{p_0}}{\gamma}(\alpha_{\gamma p_0} - \frac{\alpha_{p_0}}{\gamma})$. -/
theorem kBuoyancySq_eq {r : ℝ} (hr : 0 < r) :
    B.kBuoyancySq r =
      deriv B.phi0Deriv r / B.c0 r ^ 2 -
        deriv (fun t ↦ invScaleHeight B.p0 t / B.gamma t) r +
        (invScaleHeight B.p0 r / B.gamma r) *
          (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r - invScaleHeight B.p0 r / B.gamma r) := by
  have hr0 : 0 ≤ r := le_of_lt hr
  have hc0 : B.c0 r ≠ 0 := ne_of_gt (B.c0_pos r hr0)
  have hc0sq : B.c0 r ^ 2 ≠ 0 := pow_ne_zero 2 hc0
  have h1 : DifferentiableAt ℝ (fun t ↦ B.phi0Deriv t / B.c0 t ^ 2) r :=
    (B.differentiableAt_phi0Deriv hr).div (B.differentiableAt_c0_sq hr) hc0sq
  have h2 : DifferentiableAt ℝ (fun t ↦ invScaleHeight B.p0 t / B.gamma t) r :=
    (B.differentiableAt_invScaleHeight_p0 hr).div (B.differentiableAt_gamma hr)
      (ne_of_gt (B.gamma_pos hr0))
  have hdEhe : deriv B.Ehe r =
      deriv B.phi0Deriv r / B.c0 r ^ 2 +
        (B.phi0Deriv r / B.c0 r ^ 2) * invScaleHeight (fun t ↦ B.c0 t ^ 2) r -
        deriv (fun t ↦ invScaleHeight B.p0 t / B.gamma t) r := by
    have hfun : B.Ehe = (fun t ↦ B.phi0Deriv t / B.c0 t ^ 2 -
        invScaleHeight B.p0 t / B.gamma t) := rfl
    rw [hfun, deriv_fun_sub h1 h2,
      deriv_fun_div (B.differentiableAt_phi0Deriv hr) (B.differentiableAt_c0_sq hr) hc0sq,
      invScaleHeight_def]
    field_simp [hc0sq]
    ring
  have hRsun0 : B.Rsun ≠ 0 := ne_of_gt B.Rsun_pos
  have hEhe : B.Ehe r = B.phi0Deriv r / B.c0 r ^ 2 - invScaleHeight B.p0 r / B.gamma r := rfl
  have hadiab_sh := B.invScaleHeight_c0_sq_add_rho0 hr
  rw [kBuoyancySq, genBuoyancyFreqSq, buoyancyFreqSq, hdEhe, hEhe]
  field_simp [hc0, hRsun0]
  linear_combination B.phi0Deriv r * hadiab_sh

/-! ### Schrödinger potential coefficients and equivalence -/

/-- Auxiliary logarithmic-derivative factor $\mathfrak{t}_\ell =
\mathsf{F}_0' / (\mathsf{F}_\ell \mathsf{F}_0)$. -/
noncomputable def frakT (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  deriv (B.F0 ω) r / (B.Fell ω ℓ r * B.F0 ω r)

theorem frakT_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.frakT ω ℓ r = deriv (B.F0 ω) r / (B.Fell ω ℓ r * B.F0 ω r) :=
  rfl

/-- Scale-height combination $\eta(r) = 2\alpha_{p_0}(r)/\gamma(r) - \alpha_{\gamma p_0}(r)$. -/
noncomputable def etaCoeff (r : ℝ) : ℝ :=
  2 * (invScaleHeight B.p0 r / B.gamma r) - invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r

theorem etaCoeff_def (r : ℝ) :
    B.etaCoeff r =
      2 * (invScaleHeight B.p0 r / B.gamma r) - invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r :=
  rfl

/-- Auxiliary coefficient $\mathfrak{w}_\ell$ entering the centrifugal exponent $\nu_\ell^2$. -/
noncomputable def frakW (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  ((r : ℂ) ^ 2 * (B.k0Sq ω r - (B.kBuoyancySq r : ℂ))) / B.F0 ω r +
    2 * B.F0 ω r / (((ℓ * (ℓ + 1) : ℕ) : ℂ) * B.Fell ω ℓ r) +
    (1 - (r : ℂ) * (B.etaCoeff r : ℂ) / 2) *
      ((r : ℂ) * B.frakT ω ℓ r - 2 / B.Fell ω ℓ r) -
    (r : ℂ) ^ 2 * deriv (B.frakT ω ℓ) r / 2

theorem frakW_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.frakW ω ℓ r =
      ((r : ℂ) ^ 2 * (B.k0Sq ω r - (B.kBuoyancySq r : ℂ))) / B.F0 ω r +
        2 * B.F0 ω r / (((ℓ * (ℓ + 1) : ℕ) : ℂ) * B.Fell ω ℓ r) +
        (1 - (r : ℂ) * (B.etaCoeff r : ℂ) / 2) *
          ((r : ℂ) * B.frakT ω ℓ r - 2 / B.Fell ω ℓ r) -
        (r : ℂ) ^ 2 * deriv (B.frakT ω ℓ) r / 2 :=
  rfl

/-- Squared local cut-off angular frequency $\omega_c^2(r)$. -/
noncomputable def cutoffFreqSq (r : ℝ) : ℝ :=
  (B.c0 r ^ 2 / B.Rsun ^ 2) *
    (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r ^ 2 / 4 -
      deriv (invScaleHeight (fun t ↦ B.gamma t * B.p0 t)) r / 2 +
      deriv B.phi0Deriv r / B.c0 r ^ 2 -
      B.etaCoeff r / r +
      2 / r ^ 2)

theorem cutoffFreqSq_def (r : ℝ) :
    B.cutoffFreqSq r =
      (B.c0 r ^ 2 / B.Rsun ^ 2) *
        (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r ^ 2 / 4 -
          deriv (invScaleHeight (fun t ↦ B.gamma t * B.p0 t)) r / 2 +
          deriv B.phi0Deriv r / B.c0 r ^ 2 -
          B.etaCoeff r / r +
          2 / r ^ 2) :=
  rfl

/-- Squared local horizontal wavenumber $k_{\mathrm{h}}^2(r)$ for harmonic degree $\ell$. -/
noncomputable def horizWavenumberSq (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  (((ℓ * (ℓ + 1) : ℕ) : ℂ) / (r : ℂ) ^ 2) *
    (1 + ((r : ℂ) * (B.Ehe r : ℂ) - (r : ℂ) ^ 2 * (B.kBuoyancySq r : ℂ)) / B.F0 ω r -
      (r : ℂ) ^ 2 * (B.etaCoeff r : ℂ) * B.frakT ω ℓ r / 2 +
      (r : ℂ) * B.frakT ω ℓ r -
      (r : ℂ) ^ 2 * deriv (B.frakT ω ℓ) r / 2 +
      ((ℓ * (ℓ + 1) : ℕ) : ℂ) * ((r : ℂ) * B.frakT ω ℓ r) ^ 2 / 4)

theorem horizWavenumberSq_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.horizWavenumberSq ω ℓ r =
      (((ℓ * (ℓ + 1) : ℕ) : ℂ) / (r : ℂ) ^ 2) *
        (1 + ((r : ℂ) * (B.Ehe r : ℂ) - (r : ℂ) ^ 2 * (B.kBuoyancySq r : ℂ)) / B.F0 ω r -
          (r : ℂ) ^ 2 * (B.etaCoeff r : ℂ) * B.frakT ω ℓ r / 2 +
          (r : ℂ) * B.frakT ω ℓ r -
          (r : ℂ) ^ 2 * deriv (B.frakT ω ℓ) r / 2 +
          ((ℓ * (ℓ + 1) : ℕ) : ℂ) * ((r : ℂ) * B.frakT ω ℓ r) ^ 2 / 4) :=
  rfl

/-- Squared modified wavenumber $\mathsf{k}^2(r) = -\alpha_{\gamma p_0}^2/4 +
\alpha_{\gamma p_0}'/2 + k_0^2$. -/
noncomputable def ksfSq (ω r : ℝ) : ℂ :=
  -((invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r ^ 2 / 4 : ℝ) : ℂ) +
    ((deriv (invScaleHeight (fun t ↦ B.gamma t * B.p0 t)) r / 2 : ℝ) : ℂ) +
    B.k0Sq ω r

theorem ksfSq_def (ω r : ℝ) :
    B.ksfSq ω r =
      -((invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r ^ 2 / 4 : ℝ) : ℂ) +
        ((deriv (invScaleHeight (fun t ↦ B.gamma t * B.p0 t)) r / 2 : ℝ) : ℂ) +
        B.k0Sq ω r :=
  rfl

/-- Squared centrifugal index $\nu_\ell^2(r)$ ($\nu_0^2 = 9/4$). -/
noncomputable def nuSq (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  if ℓ = 0 then (9 : ℂ) / 4
  else
    (1 : ℂ) / 4 + ((ℓ * (ℓ + 1) : ℕ) : ℂ) * B.frakW ω ℓ r -
      (r : ℂ) * (B.etaCoeff r : ℂ) * (B.F0 ω r / B.Fell ω ℓ r - 1) +
      (((ℓ * (ℓ + 1) : ℕ) : ℂ) * (r : ℂ) * B.frakT ω ℓ r / 2) ^ 2

@[simp]
theorem nuSq_zero (ω r : ℝ) : B.nuSq ω 0 r = (9 : ℂ) / 4 := by
  simp [nuSq]

theorem nuSq_of_pos (ω : ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) (r : ℝ) :
    B.nuSq ω ℓ r =
      (1 : ℂ) / 4 + ((ℓ * (ℓ + 1) : ℕ) : ℂ) * B.frakW ω ℓ r -
        (r : ℂ) * (B.etaCoeff r : ℂ) * (B.F0 ω r / B.Fell ω ℓ r - 1) +
        (((ℓ * (ℓ + 1) : ℕ) : ℂ) * (r : ℂ) * B.frakT ω ℓ r / 2) ^ 2 := by
  simp [nuSq, Nat.ne_of_gt hℓ]

/-- Radial-mode ($\ell = 0$) Schrödinger potential
$V_0(r) = -(\sigma^2(r) - \omega_c^2(r)) R_{\mathrm{S}}^2 / c_0^2(r)$. -/
noncomputable def potentialV0 (ω r : ℝ) : ℂ :=
  -((B.sigmaSq ω r - (B.cutoffFreqSq r : ℂ)) * ((B.Rsun ^ 2 : ℝ) : ℂ)) / ((B.c0 r ^ 2 : ℝ) : ℂ)

theorem potentialV0_def (ω r : ℝ) :
    B.potentialV0 ω r =
      -((B.sigmaSq ω r - (B.cutoffFreqSq r : ℂ)) * ((B.Rsun ^ 2 : ℝ) : ℂ)) /
        ((B.c0 r ^ 2 : ℝ) : ℂ) :=
  rfl

/-- Modal Schrödinger potential $V_\ell(r)$ ($V_0$ for $\ell = 0$, $V_0 + k_{\mathrm{h}}^2$ for
$\ell > 0$). -/
noncomputable def potentialV (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  if ℓ = 0 then B.potentialV0 ω r else B.potentialV0 ω r + B.horizWavenumberSq ω ℓ r

@[simp]
theorem potentialV_zero (ω r : ℝ) : B.potentialV ω 0 r = B.potentialV0 ω r := by
  simp [potentialV]

theorem potentialV_of_pos (ω : ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) (r : ℝ) :
    B.potentialV ω ℓ r = B.potentialV0 ω r + B.horizWavenumberSq ω ℓ r := by
  simp [potentialV, Nat.ne_of_gt hℓ]

theorem potentialV0_eq_scattering (ω : ℝ) {r : ℝ} (hr : 0 < r) :
    B.potentialV0 ω r =
      -B.ksfSq ω r + ((deriv B.phi0Deriv r / B.c0 r ^ 2 : ℝ) : ℂ) -
        ((B.etaCoeff r / r : ℝ) : ℂ) + (2 : ℂ) / (r : ℂ) ^ 2 := by
  rw [potentialV0, cutoffFreqSq, ksfSq, k0Sq]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  have hRsun : (B.Rsun : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt B.Rsun_pos)
  have hc0 : (B.c0 r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (B.c0_pos r (le_of_lt hr)))
  push_cast
  field_simp [hr0, hRsun, hc0]
  ring

/-- Equivalence of the cut-off/horizontal-wavenumber form and the scattering-theory form of the
modal Schrödinger potential:
$V_\ell(r) = -\mathsf{k}^2(r) + \frac{\phi_0''(r)}{c_0^2(r)} - \frac{\eta(r)}{r} +
\frac{\nu_\ell^2(r) - 1/4}{r^2}$ for all $\ell \ge 0$. -/
theorem potentialV_eq_scattering (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hr : 0 < r)
    (hF0 : B.F0 ω r ≠ 0) (hFell : B.Fell ω ℓ r ≠ 0) :
    B.potentialV ω ℓ r =
      -B.ksfSq ω r + ((deriv B.phi0Deriv r / B.c0 r ^ 2 : ℝ) : ℂ) -
        ((B.etaCoeff r / r : ℝ) : ℂ) + (B.nuSq ω ℓ r - 1 / 4) / (r : ℂ) ^ 2 := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    rw [potentialV_zero, nuSq_zero, B.potentialV0_eq_scattering ω hr]
    norm_num
  · have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero hℓ
    have hL : ((ℓ * (ℓ + 1) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero hℓ (Nat.succ_ne_zero ℓ))
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
    rw [B.potentialV_of_pos ω hℓpos, B.potentialV0_eq_scattering ω hr,
      B.nuSq_of_pos ω hℓpos, horizWavenumberSq, frakW]
    have hF0_eq : B.F0 ω r = B.Fell ω ℓ r + ((ℓ * (ℓ + 1) : ℕ) : ℂ) := by
      rw [Fell_eq_F0_sub]; ring
    have hk0_eq : B.k0Sq ω r * (r : ℂ) ^ 2 = B.F0 ω r + (r : ℂ) * (B.Ehe r : ℂ) := by
      rw [F0]; ring
    have h1 :
        1 + ((r : ℂ) * (B.Ehe r : ℂ) - (r : ℂ) ^ 2 * (B.kBuoyancySq r : ℂ)) / B.F0 ω r =
        (r : ℂ) ^ 2 * (B.k0Sq ω r - (B.kBuoyancySq r : ℂ)) / B.F0 ω r := by
      field_simp [hF0]
      linear_combination -hk0_eq
    rw [h1]
    have hcancel :
        ((ℓ * (ℓ + 1) : ℕ) : ℂ) *
          (2 * B.F0 ω r / (((ℓ * (ℓ + 1) : ℕ) : ℂ) * B.Fell ω ℓ r) +
            (1 - (r : ℂ) * (B.etaCoeff r : ℂ) / 2) * (-2 / B.Fell ω ℓ r)) -
          (r : ℂ) * (B.etaCoeff r : ℂ) * (B.F0 ω r / B.Fell ω ℓ r - 1) = 2 := by
      rw [hF0_eq]
      field_simp [hL, hFell]
      ring
    have hnum :
        2 + ((ℓ * (ℓ + 1) : ℕ) : ℂ) *
          ((r : ℂ) ^ 2 * (B.k0Sq ω r - (B.kBuoyancySq r : ℂ)) / B.F0 ω r -
            (r : ℂ) ^ 2 * (B.etaCoeff r : ℂ) * B.frakT ω ℓ r / 2 +
            (r : ℂ) * B.frakT ω ℓ r -
            (r : ℂ) ^ 2 * deriv (B.frakT ω ℓ) r / 2 +
            ((ℓ * (ℓ + 1) : ℕ) : ℂ) * ((r : ℂ) * B.frakT ω ℓ r) ^ 2 / 4) =
        (1 : ℂ) / 4 + ((ℓ * (ℓ + 1) : ℕ) : ℂ) *
          ((r : ℂ) ^ 2 * (B.k0Sq ω r - (B.kBuoyancySq r : ℂ)) / B.F0 ω r +
            2 * B.F0 ω r / (((ℓ * (ℓ + 1) : ℕ) : ℂ) * B.Fell ω ℓ r) +
            (1 - (r : ℂ) * (B.etaCoeff r : ℂ) / 2) *
              ((r : ℂ) * B.frakT ω ℓ r - 2 / B.Fell ω ℓ r) -
            (r : ℂ) ^ 2 * deriv (B.frakT ω ℓ) r / 2) -
          (r : ℂ) * (B.etaCoeff r : ℂ) * (B.F0 ω r / B.Fell ω ℓ r - 1) +
          (((ℓ * (ℓ + 1) : ℕ) : ℂ) * (r : ℂ) * B.frakT ω ℓ r / 2) ^ 2 - 1 / 4 := by
      linear_combination -hcancel
    have hdiv := congrArg (fun x : ℂ ↦ x / (r : ℂ) ^ 2) hnum
    rw [← hdiv]
    field_simp [hr0]
    ring

end SolarBackground

end Papers.arxiv_2401_17080
