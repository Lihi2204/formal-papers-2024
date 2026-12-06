module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongxiao Zhao, Hussein Aluie, "Calculating
   Spectra by Sequential High-Pass Filtering", arXiv:2412.11891 (v1),
   https://arxiv.org/abs/2412.11891v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Definitions for Sequential High-Pass Filtering Spectra

Foundational definitions and basic identities for periodic Fourier shell spectra, spatial
coarse-graining (low-pass filtering), subscale (high-pass) residuals, and sequential low-pass and
high-pass filtering spectra.

## Main declarations

- `Papers.arxiv_2412_11891.periodicMean`: spatial average $\langle f \rangle$ on the $n$-torus.
- `Papers.arxiv_2412_11891.fourierShellSpectrum`: spherical-shell Fourier energy spectrum
  $E(k)$.
- `Papers.arxiv_2412_11891.plancherel_shell_sum`: Plancherel identity
  $\frac{1}{2}\langle |f|^2 \rangle = \sum_{k=0}^\infty E(k)$.
- `Papers.arxiv_2412_11891.dilatedKernel`: dilated kernel
  $G_\ell(\mathbf{r}) = \ell^{-n} G(\mathbf{r}/\ell)$.
- `Papers.arxiv_2412_11891.lowPassFilter` and `Papers.arxiv_2412_11891.highPassFilter`:
  coarse-grained field $\overline{u}_\ell$ and subscale residual $u'_\ell = u - \overline{u}_\ell$.
- `Papers.arxiv_2412_11891.lowPassSpectrum` and `Papers.arxiv_2412_11891.highPassSpectrum`:
  sequential low-pass spectrum $\overline{E}(k_\ell)$ and high-pass spectrum
  $\overline{E}'(k_\ell)$.

## Source correspondence

- `ex_article.tex`, Section 2,
  equations (1)–(7), and Section 3.3 equation (18).

## Formalization Notes

- None in this module; see `README.md#formalization-notes` for paper-wide notes.
-/

public section

open MeasureTheory Set Filter Topology
open scoped FourierTransform ComplexConjugate ENNReal

namespace Papers.arxiv_2412_11891

/-- Normalized Haar probability measure on the unit circle `ℝ / ℤ`, matching
`UnitAddTorus.hasSum_sq_mFourierCoeff`. -/
@[nolint defsWithUnderscore]
noncomputable local instance instUnitAddCircleMeasureSpace : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

private instance instUnitAddCircleIsAddHaarMeasure :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

private instance instUnitAddCircleIsProbabilityMeasure :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-! ### Periodic Fourier Representation and Shell Spectrum (Section 2, eqs. 1–4) -/

section PeriodicSpectrum

variable {n : ℕ}

/-- Spatial average $\langle f \rangle = \int_{\mathbb{T}^n} f(\mathbf{x})\,\mathrm{d}\mathbf{x}$
of an integrable field on the normalized $n$-dimensional periodic torus `UnitAddTorus (Fin n)`
(corresponding to $L^{-n} \int_{[-L/2, L/2)^n} f(\mathbf{x})\,\mathrm{d}^n\mathbf{x}$). -/
@[nolint defsWithUnderscore, expose]
noncomputable def periodicMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : UnitAddTorus (Fin n) → E) : E :=
  ∫ x : UnitAddTorus (Fin n), f x

theorem periodicMean_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : UnitAddTorus (Fin n) → E) :
    periodicMean f = ∫ x : UnitAddTorus (Fin n), f x :=
  rfl

/-- The zero-mode Fourier coefficient on `UnitAddTorus (Fin n)` equals the spatial average
$\langle f \rangle$ (Section 2, eq. (1) at $\mathbf{k} = \mathbf{0}$). -/
theorem mFourierCoeff_zero_eq_periodicMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : UnitAddTorus (Fin n) → E) :
    UnitAddTorus.mFourierCoeff f 0 = periodicMean f := by
  simp [UnitAddTorus.mFourierCoeff, UnitAddTorus.mFourier_zero, periodicMean]

/-- Euclidean norm $|\mathbf{r}| = \sqrt{\sum_{i=1}^n r_i^2}$ on $\mathbb{R}^n$, computed via
the canonical `EuclideanSpace ℝ (Fin n)` inner-product norm. -/
@[nolint defsWithUnderscore, expose]
noncomputable def euclideanNorm (r : Fin n → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 r : EuclideanSpace ℝ (Fin n))‖

@[simp]
theorem euclideanNorm_nonneg (r : Fin n → ℝ) : 0 ≤ euclideanNorm r :=
  norm_nonneg _

/-- Euclidean wavenumber modulus $|\mathbf{k}| = \sqrt{\sum_{i=1}^n k_i^2}$ of an integer
wavevector $\mathbf{k} \in \mathbb{Z}^n$ (Section 2, eq. (3)). -/
@[nolint defsWithUnderscore, expose]
noncomputable def wavevectorNorm (kvec : Fin n → ℤ) : ℝ :=
  euclideanNorm (fun i : Fin n => (kvec i : ℝ))

@[simp]
theorem wavevectorNorm_nonneg (kvec : Fin n → ℤ) : 0 ≤ wavevectorNorm kvec :=
  euclideanNorm_nonneg _

/-- Spherical shell index $k \in \mathbb{N}$ containing wavevector $\mathbf{k} \in \mathbb{Z}^n$,
determined by $k - \tfrac{1}{2} < |\mathbf{k}| \le k + \tfrac{1}{2}$ (Section 2, eq. (3)). -/
@[nolint defsWithUnderscore, expose]
noncomputable def wavevectorShell (kvec : Fin n → ℤ) : ℕ :=
  Nat.ceil (wavevectorNorm kvec - 1 / 2)

/-- Membership in the spherical shell $k - \tfrac{1}{2} < |\mathbf{k}| \le k + \tfrac{1}{2}$
is equivalent to `wavevectorShell kvec = k` for any $k \in \mathbb{N}$. -/
theorem mem_shell_iff_wavevectorShell_eq (kvec : Fin n → ℤ) (k : ℕ) :
    ((k : ℝ) - 1 / 2 < wavevectorNorm kvec ∧ wavevectorNorm kvec ≤ (k : ℝ) + 1 / 2) ↔
      wavevectorShell kvec = k := by
  rw [wavevectorShell]
  by_cases hk : k = 0
  · subst hk
    rw [Nat.ceil_eq_zero]
    have h0 : (0 : ℝ) - 1 / 2 < wavevectorNorm kvec := by
      linarith [wavevectorNorm_nonneg kvec]
    simp only [Nat.cast_zero, zero_add]
    exact ⟨fun ⟨_, h2⟩ => by linarith, fun h => ⟨h0, by linarith⟩⟩
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    rw [Nat.ceil_eq_iff hk]
    rw [Nat.cast_sub hk1, Nat.cast_one]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩

/-- The Fourier shell spectrum $E(k) = \sum_{k - \frac{1}{2} < |\mathbf{k}| \le k + \frac{1}{2}}
\frac{1}{2} |\hat{f}(\mathbf{k})|^2$ for $k \in \mathbb{N}$ (Section 2, eq. (3)). -/
@[nolint defsWithUnderscore, expose]
noncomputable def fourierShellSpectrum (f : UnitAddTorus (Fin n) → ℂ) (k : ℕ) : ℝ :=
  ∑' kvec : {kvec : Fin n → ℤ // wavevectorShell kvec = k},
    (1 / 2 : ℝ) * ‖UnitAddTorus.mFourierCoeff f kvec.1‖ ^ 2

theorem fourierShellSpectrum_def (f : UnitAddTorus (Fin n) → ℂ) (k : ℕ) :
    fourierShellSpectrum f k =
      ∑' kvec : {kvec : Fin n → ℤ // wavevectorShell kvec = k},
        (1 / 2 : ℝ) * ‖UnitAddTorus.mFourierCoeff f kvec.1‖ ^ 2 :=
  rfl

theorem fourierShellSpectrum_nonneg (f : UnitAddTorus (Fin n) → ℂ) (k : ℕ) :
    0 ≤ fourierShellSpectrum f k :=
  tsum_nonneg fun _ => by positivity

/-- **Plancherel's relation** for the spherical-shell Fourier spectrum (Section 2, eq. (4)):
for any square-integrable field $f \in L^2(\mathbb{T}^n)$,
$$\frac{1}{2}\langle |f(\mathbf{x})|^2 \rangle = \sum_{\mathbf{k}\in\mathbb{Z}^n}
\frac{1}{2}|\hat{f}(\mathbf{k})|^2 = \sum_{k=0}^{\infty} E(k).$$ -/
theorem plancherel_shell_sum (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) :
    HasSum (fourierShellSpectrum f)
      ((1 / 2 : ℝ) * periodicMean (fun x => ‖f x‖ ^ 2)) := by
  have hparseval := (UnitAddTorus.hasSum_sq_mFourierCoeff f).mul_left (1 / 2 : ℝ)
  have hsigma : HasSum (fun p : Σ k : ℕ, {kvec : Fin n → ℤ // wavevectorShell kvec = k} =>
      (1 / 2 : ℝ) * ‖UnitAddTorus.mFourierCoeff f p.2.1‖ ^ 2)
      ((1 / 2 : ℝ) * ∫ t : UnitAddTorus (Fin n), ‖f t‖ ^ 2) :=
    (Equiv.sigmaFiberEquiv wavevectorShell).hasSum_iff.mpr hparseval
  exact hsigma.sigma fun k =>
    (hparseval.summable.subtype (fun kvec : Fin n → ℤ => wavevectorShell kvec = k)).hasSum

end PeriodicSpectrum

/-! ### Spatial Filtering Operators (Section 2.1, eqs. 5–6) -/

section SpatialFiltering

variable {n : ℕ}

/-- Dilated filtering kernel $G_\ell(\mathbf{r}) = \ell^{-n} G(\mathbf{r}/\ell)$ at scale
$\ell > 0$ on $\mathbb{R}^n$ (Section 2.1, eq. (5)). -/
@[nolint defsWithUnderscore, expose]
noncomputable def dilatedKernel (G : (Fin n → ℝ) → ℝ) (ℓ : ℝ) (r : Fin n → ℝ) : ℝ :=
  ℓ ^ (-(n : ℝ)) * G (ℓ⁻¹ • r)

theorem dilatedKernel_def (G : (Fin n → ℝ) → ℝ) (ℓ : ℝ) (r : Fin n → ℝ) :
    dilatedKernel G ℓ r = ℓ ^ (-(n : ℝ)) * G (ℓ⁻¹ • r) :=
  rfl

/-- One-dimensional dilated filtering kernel $G_\ell(x) = \ell^{-1} G(x/\ell)$ at scale
$\ell > 0$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def dilatedKernel1D (G : ℝ → ℝ) (ℓ x : ℝ) : ℝ :=
  ℓ⁻¹ * G (x / ℓ)

theorem dilatedKernel1D_def (G : ℝ → ℝ) (ℓ x : ℝ) :
    dilatedKernel1D G ℓ x = ℓ⁻¹ * G (x / ℓ) :=
  rfl

/-- Low-pass filtered (coarse-grained) field $\overline{u}_\ell(\mathbf{x}) =
\int_{\mathbb{R}^n} G_\ell(\mathbf{x} - \mathbf{r})\, u(\mathbf{r})\,\mathrm{d}^n\mathbf{r}$
(Section 2.1, eq. (5)). -/
@[nolint defsWithUnderscore, expose]
noncomputable def lowPassFilter (G : (Fin n → ℝ) → ℝ) (ℓ : ℝ)
    (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ r : Fin n → ℝ, dilatedKernel G ℓ (x - r) * u r

theorem lowPassFilter_def (G : (Fin n → ℝ) → ℝ) (ℓ : ℝ)
    (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    lowPassFilter G ℓ u x = ∫ r : Fin n → ℝ, dilatedKernel G ℓ (x - r) * u r :=
  rfl

/-- The low-pass filtered field equals the Mathlib convolution $G_\ell \star u$. -/
theorem lowPassFilter_eq_convolution (G : (Fin n → ℝ) → ℝ) (ℓ : ℝ)
    (u : (Fin n → ℝ) → ℝ) :
    lowPassFilter G ℓ u =
      MeasureTheory.convolution (dilatedKernel G ℓ) u
        (ContinuousLinearMap.mul ℝ ℝ) volume := by
  ext x
  rw [lowPassFilter, MeasureTheory.convolution_mul]
  simpa [sub_sub_self] using
    integral_sub_left_eq_self
      (fun r : Fin n → ℝ => dilatedKernel G ℓ r * u (x - r)) volume x

/-- Subscale (high-pass) residual field $u'_\ell(\mathbf{x}) = u(\mathbf{x}) -
\overline{u}_\ell(\mathbf{x})$ (Section 2.1, eq. (6)). -/
@[nolint defsWithUnderscore, expose]
noncomputable def highPassFilter (G : (Fin n → ℝ) → ℝ) (ℓ : ℝ)
    (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  u x - lowPassFilter G ℓ u x

@[simp]
theorem highPassFilter_apply (G : (Fin n → ℝ) → ℝ) (ℓ : ℝ)
    (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    highPassFilter G ℓ u x = u x - lowPassFilter G ℓ u x :=
  rfl

/-- One-dimensional low-pass filtered field $\overline{u}_\ell(x) =
\int_{-\infty}^\infty G_\ell(x - r)\, u(r)\,\mathrm{d}r$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def lowPassFilter1D (G : ℝ → ℝ) (ℓ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ r : ℝ, dilatedKernel1D G ℓ (x - r) * u r

theorem lowPassFilter1D_def (G : ℝ → ℝ) (ℓ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    lowPassFilter1D G ℓ u x = ∫ r : ℝ, dilatedKernel1D G ℓ (x - r) * u r :=
  rfl

/-- One-dimensional subscale (high-pass) residual $u'_\ell(x) = u(x) - \overline{u}_\ell(x)$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def highPassFilter1D (G : ℝ → ℝ) (ℓ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x - lowPassFilter1D G ℓ u x

@[simp]
theorem highPassFilter1D_apply (G : ℝ → ℝ) (ℓ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    highPassFilter1D G ℓ u x = u x - lowPassFilter1D G ℓ u x :=
  rfl

/-- A parent filtering kernel $G : \mathbb{R}^n \to \mathbb{R}$ is normalized and symmetric
(Section 2.1 & Section 3.1): it is integrable, even ($G(-\mathbf{r}) = G(\mathbf{r})$),
normalized ($\int G(\mathbf{r})\,\mathrm{d}^n\mathbf{r} = 1$), and has vanishing first moment
($\int \mathbf{r}\,G(\mathbf{r})\,\mathrm{d}^n\mathbf{r} = \mathbf{0}$). -/
structure IsNormalizedEvenKernel (G : (Fin n → ℝ) → ℝ) : Prop where
  integrable : Integrable G volume
  even : ∀ r, G (-r) = G r
  integral_eq_one : ∫ r, G r = 1
  first_moment_zero : ∫ r, G r • r = 0

/-- Dilation preserves normalization $\int_{\mathbb{R}^n} G_\ell(\mathbf{r})\,\mathrm{d}^n\mathbf{r}
= 1$ for every scale $\ell > 0$ (Section 2.1). -/
theorem integral_dilatedKernel {G : (Fin n → ℝ) → ℝ}
    (hG : IsNormalizedEvenKernel G) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ r : Fin n → ℝ, dilatedKernel G ℓ r = 1 := by
  have hdim : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  have hscale := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin n → ℝ)))
    G ℓ⁻¹ (hR := inv_nonneg.mpr hℓ.le)
  simp only [hdim, inv_pow, inv_inv, smul_eq_mul] at hscale
  calc
    ∫ r : Fin n → ℝ, dilatedKernel G ℓ r
      = ℓ ^ (-(n : ℝ)) * ∫ r : Fin n → ℝ, G (ℓ⁻¹ • r) := by
          simp [dilatedKernel, integral_const_mul]
    _ = ℓ ^ (-(n : ℝ)) * (ℓ ^ n * ∫ r : Fin n → ℝ, G r) := by
          rw [hscale]
    _ = 1 := by
          rw [hG.integral_eq_one, mul_one, ← Real.rpow_natCast,
            ← Real.rpow_add hℓ, neg_add_cancel, Real.rpow_zero]

/-- Dilation preserves evenness $G_\ell(-\mathbf{r}) = G_\ell(\mathbf{r})$. -/
theorem dilatedKernel_neg {G : (Fin n → ℝ) → ℝ}
    (hG : IsNormalizedEvenKernel G) (ℓ : ℝ) (r : Fin n → ℝ) :
    dilatedKernel G ℓ (-r) = dilatedKernel G ℓ r := by
  simp [dilatedKernel, smul_neg, hG.even]

/-- Dilation preserves normalization in 1D: $\int_{-\infty}^\infty G_\ell(x)\,\mathrm{d}x = 1$
for $\ell > 0$. -/
theorem integral_dilatedKernel1D {G : ℝ → ℝ} (hG : ∫ x : ℝ, G x = 1)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ x : ℝ, dilatedKernel1D G ℓ x = 1 := by
  simp only [dilatedKernel1D, integral_const_mul, div_eq_inv_mul]
  rw [Measure.integral_comp_mul_left G]
  simp [abs_of_pos hℓ, inv_mul_cancel₀ hℓ.ne', hG]

end SpatialFiltering

/-! ### Sequential Low-Pass and High-Pass Filtering Spectra (eqs. 7 and 18) -/

section FilteringSpectra

/-- Filtering wavenumber $k_\ell = L / \ell$ associated with characteristic domain length $L > 0$
and filtering scale $\ell > 0$ (Section 2.2, eq. (7)). -/
@[nolint defsWithUnderscore, expose]
noncomputable def filteringWavenumber (L ℓ : ℝ) : ℝ :=
  L / ℓ

@[simp]
theorem filteringWavenumber_def (L ℓ : ℝ) : filteringWavenumber L ℓ = L / ℓ :=
  rfl

/-- Low-pass filtering spectrum $\overline{E}(k_\ell) = \frac{d}{dk_\ell} \mathcal{E}(k_\ell)$,
where $\mathcal{E}(k_\ell) = \frac{1}{2}\langle |\overline{u}_{L/k_\ell}|^2 \rangle$ is the
cumulative low-pass energy at filtering wavenumber $k_\ell$ (Section 2.2, eq. (7)). -/
@[nolint defsWithUnderscore, expose]
noncomputable def lowPassSpectrum (cumulativeLowPassEnergy : ℝ → ℝ) (kℓ : ℝ) : ℝ :=
  deriv cumulativeLowPassEnergy kℓ

theorem lowPassSpectrum_def (cumulativeLowPassEnergy : ℝ → ℝ) (kℓ : ℝ) :
    lowPassSpectrum cumulativeLowPassEnergy kℓ = deriv cumulativeLowPassEnergy kℓ :=
  rfl

/-- High-pass filtering spectrum $\overline{E}'(k_\ell) = -\frac{d}{dk_\ell} \mathcal{E}'(k_\ell)$,
where $\mathcal{E}'(k_\ell) = \frac{1}{2}\langle |u'_{L/k_\ell}|^2 \rangle$ is the cumulative
high-pass energy at filtering wavenumber $k_\ell$ (Section 3.3, eq. (18)). -/
@[nolint defsWithUnderscore, expose]
noncomputable def highPassSpectrum (cumulativeHighPassEnergy : ℝ → ℝ) (kℓ : ℝ) : ℝ :=
  -deriv cumulativeHighPassEnergy kℓ

theorem highPassSpectrum_def (cumulativeHighPassEnergy : ℝ → ℝ) (kℓ : ℝ) :
    highPassSpectrum cumulativeHighPassEnergy kℓ = -deriv cumulativeHighPassEnergy kℓ :=
  rfl

/-- Chain-rule identity for the low-pass filtering spectrum (Section 2.2, eq. (7)):
with $k_\ell = L/\ell$,
$$\overline{E}(L/\ell) = -\frac{\ell^2}{L} \frac{d}{d\ell} \mathcal{E}(L/\ell).$$ -/
theorem lowPassSpectrum_eq_scale_deriv {E_cum : ℝ → ℝ} {L ℓ : ℝ}
    (hL : L ≠ 0) (hℓ : ℓ ≠ 0) (hE : DifferentiableAt ℝ E_cum (L / ℓ)) :
    lowPassSpectrum E_cum (filteringWavenumber L ℓ) =
      -(ℓ ^ 2 / L) * deriv (fun s => E_cum (L / s)) ℓ := by
  have hk : HasDerivAt (fun s => L / s) (-L / ℓ ^ 2) ℓ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hℓ).const_mul L
  have hcomp : HasDerivAt (fun s => E_cum (L / s))
      (deriv E_cum (L / ℓ) * (-L / ℓ ^ 2)) ℓ :=
    hE.hasDerivAt.comp ℓ hk
  rw [lowPassSpectrum, filteringWavenumber_def, hcomp.deriv]
  field_simp

/-- Chain-rule identity for the high-pass filtering spectrum (Section 3.3, eq. (18)):
with $k_\ell = L/\ell$,
$$\overline{E}'(L/\ell) = \frac{\ell^2}{L} \frac{d}{d\ell} \mathcal{E}'(L/\ell).$$ -/
theorem highPassSpectrum_eq_scale_deriv {E_cum' : ℝ → ℝ} {L ℓ : ℝ}
    (hL : L ≠ 0) (hℓ : ℓ ≠ 0) (hE : DifferentiableAt ℝ E_cum' (L / ℓ)) :
    highPassSpectrum E_cum' (filteringWavenumber L ℓ) =
      (ℓ ^ 2 / L) * deriv (fun s => E_cum' (L / s)) ℓ := by
  have hk : HasDerivAt (fun s => L / s) (-L / ℓ ^ 2) ℓ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hℓ).const_mul L
  have hcomp : HasDerivAt (fun s => E_cum' (L / s))
      (deriv E_cum' (L / ℓ) * (-L / ℓ ^ 2)) ℓ :=
    hE.hasDerivAt.comp ℓ hk
  rw [highPassSpectrum, filteringWavenumber_def, hcomp.deriv]
  field_simp

end FilteringSpectra

end Papers.arxiv_2412_11891
