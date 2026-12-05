module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroyasu Koizumi, "Constrained Hamiltonian
   dynamics for electrons in magnetic field and additional forces besides the Lorentz force
   acting on electrons", arXiv:2404.18019 (v1), https://arxiv.org/abs/2404.18019, DOI:
   https://doi.org/10.1088/1751-8121/ad8199. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import Papers.arxiv_2404_18019.VectorCalculusCompat
public import PaperLib.Geometry.Euclidean.AnnularSector
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Superconductivity Applications of Constrained Electron Hamiltonian Dynamics

Formalization of Section 3.3 of Hiroyasu Koizumi, *Constrained Hamiltonian dynamics for
electrons in magnetic field and additional forces besides the Lorentz force acting on
electrons* (`arXiv:2404.18019v1`).

## Main declarations

* `effectiveVortexMagneticField`, `curl_curl_magneticField_london_vortex`,
  `laplacian_magneticField_abrikosov`: London–Abrikosov magnetic field equations in the
  presence of phase vortices (`\ref{breplace}`, `\ref{abrikosov}`).
* `azimuthalPhase`, `azimuthalGradientField`, `gradient_azimuthalPhase`,
  `vecCurl_azimuthalGradientField_eq_zero`, `vecCurl_gradient_azimuthalPhase_eq_zero`,
  `windingNumber_azimuthalPhase_circle`: azimuthal vortex phase
  $\chi(x, y, z) = \mathrm{arctan2}(y, x)$, its curl-free gradient off the vortex line, and unit
  winding number (`\ref{winding}`, `\ref{delta}`).
* `snInterfaceMagneticField`, `snInterface_current`, `snInterface_velocity`,
  `snInterface_force_balance`: Meissner screening and radial kinetic-gradient vs. Lorentz force
  balance at a planar superconducting–normal interface (`\ref{eq11}`–`\ref{eqfb}`).
* `rigidRotationVel`, `vecCurl_rigidRotationVel`, `london_magnetic_field`,
  `rotating_superconductor_force_balance`: London moment magnetic field and equatorial
  centripetal force balance in a rotating superconductor (`\ref{omega}`–`\ref{omega5b}`).
* `closed_loop_gradient_integral_eq_zero`, `faraday_loop_circulation_balance`: vanishing
  circulation of single-valued gradients and Faraday EMF flux-to-loop-current conversion
  (`\ref{Faraday3}`–`\ref{JoulA}`).

## Axioms

All results in this file depend only on the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_18019.Superconductivity

open ContinuousLinearMap EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace
  MeasureTheory Metric Set
open scoped ContDiff Gradient Laplacian RealInnerProductSpace Topology

/-! ### 1. London–Abrikosov vortex equation -/

/-- Effective magnetic field $\mathbf{B}_{\mathrm{eff}} = \mathbf{B} - \frac{\hbar}{2e}
\nabla \times (\nabla \chi)$ appearing in the London–Abrikosov vortex equation. -/
@[expose]
def effectiveVortexMagneticField (B : Vec3 → Vec3) (χ : Vec3 → ℝ) (e hbar : ℝ) (x : Vec3) :
    Vec3 :=
  B x - (hbar / (2 * e)) • vecCurl (∇ χ) x

lemma effectiveVortexMagneticField_def (B : Vec3 → Vec3) (χ : Vec3 → ℝ) (e hbar : ℝ) :
    effectiveVortexMagneticField B χ e hbar =
      fun x ↦ B x - (hbar / (2 * e)) • vecCurl (∇ χ) x :=
  rfl

@[simp]
lemma effectiveVortexMagneticField_apply (B : Vec3 → Vec3) (χ : Vec3 → ℝ) (e hbar : ℝ)
    (x : Vec3) :
    effectiveVortexMagneticField B χ e hbar x = B x - (hbar / (2 * e)) • vecCurl (∇ χ) x :=
  rfl

/-- Double-curl London–Abrikosov vortex equation: combining Ampère's law
$\nabla \times \mathbf{B} = \mu_0 \mathbf{j}$, the supercurrent $\mathbf{j} = -e n_s \mathbf{v}$,
and the velocity field $\mathbf{v} = \frac{e}{m_e}(\mathbf{A} - \frac{\hbar}{2e}\nabla\chi)$
with $\nabla \times \mathbf{A} = \mathbf{B}$ yields
$\nabla \times (\nabla \times \mathbf{B}) = -\frac{e^2 n_s \mu_0}{m_e}
\bigl[\mathbf{B} - \frac{\hbar}{2e}\nabla \times (\nabla \chi)\bigr]$. -/
theorem curl_curl_magneticField_london_vortex
    {A B j v : Vec3 → Vec3} {χ : Vec3 → ℝ} {e m_e hbar μ₀ n_s : ℝ} {x : Vec3}
    (hAmpere : ∀ y, vecCurl B y = μ₀ • j y)
    (hCurrent : ∀ y, j y = (-e * n_s) • v y)
    (hVel : ∀ y, v y = (e / m_e) • (A y - (hbar / (2 * e)) • ∇ χ y))
    (hCurlA : ∀ y, vecCurl A y = B y)
    (hDiffA : DifferentiableAt ℝ A x)
    (hDiffGradChi : DifferentiableAt ℝ (∇ χ) x)
    (hm : m_e ≠ 0) :
    vecCurl (vecCurl B) x =
      -((e ^ 2 * n_s * μ₀) / m_e) • (B x - (hbar / (2 * e)) • vecCurl (∇ χ) x) := by
  have hcurlB :
      vecCurl B = (-((e ^ 2 * n_s * μ₀) / m_e)) • (A - (hbar / (2 * e)) • ∇ χ) := by
    ext y i
    simp only [Pi.smul_apply, Pi.sub_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      hAmpere y, hCurrent y, hVel y]
    field_simp [hm]
  rw [hcurlB, vecCurl_smul, vecCurl_sub hDiffA (hDiffGradChi.const_smul _), hCurlA x, vecCurl_smul]

/-- Abrikosov magnetic field equation: for a divergence-free $C^2$ magnetic field $\mathbf{B}$,
$\nabla^2 \mathbf{B} = \frac{1}{\lambda_L^2}\mathbf{B} -
\frac{\Phi_0}{\lambda_L^2}\frac{1}{2\pi}\nabla \times (\nabla \chi)$
with flux quantum $\Phi_0 = \frac{2\pi\hbar}{2e}$ and London penetration depth
$\lambda_L^2 = \frac{m_e}{\mu_0 n_s e^2}$. -/
theorem laplacian_magneticField_abrikosov
    {A B j v : Vec3 → Vec3} {χ : Vec3 → ℝ} {e m_e hbar μ₀ n_s lambdaL Φ₀ : ℝ} {x : Vec3}
    (hB : ContDiff ℝ 2 B)
    (hdivB : ∀ y, spatialDiv B y = 0)
    (hAmpere : ∀ y, vecCurl B y = μ₀ • j y)
    (hCurrent : ∀ y, j y = (-e * n_s) • v y)
    (hVel : ∀ y, v y = (e / m_e) • (A y - (hbar / (2 * e)) • ∇ χ y))
    (hCurlA : ∀ y, vecCurl A y = B y)
    (hDiffA : DifferentiableAt ℝ A x)
    (hDiffGradChi : DifferentiableAt ℝ (∇ χ) x)
    (he : e ≠ 0) (hm : m_e ≠ 0) (hμ : μ₀ ≠ 0) (hn : n_s ≠ 0) (hlambda_ne : lambdaL ≠ 0)
    (hlambda : lambdaL ^ 2 = m_e / (μ₀ * n_s * e ^ 2))
    (hΦ₀ : Φ₀ = 2 * Real.pi * hbar / (2 * e)) :
    Δ B x =
      (1 / lambdaL ^ 2) • B x - (Φ₀ / lambdaL ^ 2) • ((1 / (2 * Real.pi)) • vecCurl (∇ χ) x) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hc1 : (e ^ 2 * n_s * μ₀) / m_e = 1 / lambdaL ^ 2 := by
    rw [hlambda]
    field_simp [he, hm, hμ, hn]
  have hc2 : ((e ^ 2 * n_s * μ₀) / m_e) * (hbar / (2 * e)) =
      (Φ₀ / lambdaL ^ 2) * (1 / (2 * Real.pi)) := by
    rw [hc1, hΦ₀]
    field_simp [he, hlambda_ne, hpi]
  rw [laplacian_eq_neg_vecCurl_vecCurl hB hdivB x,
    curl_curl_magneticField_london_vortex hAmpere hCurrent hVel hCurlA hDiffA hDiffGradChi hm,
    neg_smul, neg_neg, smul_sub, smul_smul, hc2, hc1, smul_smul]

/-! ### 2. Azimuthal vortex phase and unit winding number -/

/-- Principal branch $\chi(x, y, z) = \mathrm{arctan2}(y, x)$ of the azimuthal phase around a
vortex line along the $z$-axis. -/
@[expose]
def azimuthalPhase (p : Vec3) : ℝ :=
  Real.arctan2 (p 1) (p 0)

lemma azimuthalPhase_def (p : Vec3) :
    azimuthalPhase p = Real.arctan2 (p 1) (p 0) :=
  rfl

@[simp]
lemma azimuthalPhase_apply (p : Vec3) :
    azimuthalPhase p = Real.arctan2 (p 1) (p 0) :=
  rfl

/-- Single-valued azimuthal gradient covector field $\nabla\chi(x, y, z) =
\bigl(-\frac{y}{x^2 + y^2}, \frac{x}{x^2 + y^2}, 0\bigr)$ defined smoothly everywhere off the
$z$-axis $x^2 + y^2 \ne 0$. -/
@[expose]
def azimuthalGradientField (p : Vec3) : Vec3 :=
  WithLp.toLp 2 ![-p 1 / (p 0 ^ 2 + p 1 ^ 2), p 0 / (p 0 ^ 2 + p 1 ^ 2), 0]

lemma azimuthalGradientField_def (p : Vec3) :
    azimuthalGradientField p =
      WithLp.toLp 2 ![-p 1 / (p 0 ^ 2 + p 1 ^ 2), p 0 / (p 0 ^ 2 + p 1 ^ 2), 0] :=
  rfl

@[simp]
lemma azimuthalGradientField_apply_zero (p : Vec3) :
    azimuthalGradientField p 0 = -p 1 / (p 0 ^ 2 + p 1 ^ 2) :=
  rfl

@[simp]
lemma azimuthalGradientField_apply_one (p : Vec3) :
    azimuthalGradientField p 1 = p 0 / (p 0 ^ 2 + p 1 ^ 2) :=
  rfl

@[simp]
lemma azimuthalGradientField_apply_two (p : Vec3) :
    azimuthalGradientField p 2 = 0 :=
  rfl

private def projComplexXY : Vec3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
    ((ContinuousLinearMap.toSpanSingleton ℂ Complex.I).restrictScalars ℝ).comp
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)))

private lemma projComplexXY_apply (p : Vec3) :
    projComplexXY p = (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by
  simp [projComplexXY, mul_comm]

private lemma projComplexXY_mem_slitPlane {p : Vec3} (hp : 0 < p 0 ∨ p 1 ≠ 0) :
    projComplexXY p ∈ Complex.slitPlane := by
  rw [projComplexXY_apply, Complex.slitPlane_eq_union]
  rcases hp with h0 | h1
  · exact Or.inl (by simpa using h0)
  · exact Or.inr (by simpa using h1)

private lemma hasGradientAt_azimuthalPhase {p : Vec3} (hp : 0 < p 0 ∨ p 1 ≠ 0) :
    HasGradientAt azimuthalPhase (azimuthalGradientField p) p := by
  have hslit := projComplexXY_mem_slitPlane hp
  have harg : HasFDerivAt azimuthalPhase
      ((Complex.imCLM.comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (1 / projComplexXY p)).restrictScalars ℝ)).comp
        projComplexXY) p := by
    have h0 := (HasDerivAt.hasFDerivAt_arg (hasDerivAt_id (projComplexXY p)) hslit).comp p
      projComplexXY.hasFDerivAt
    convert h0 using 1
    · ext w
      simp [projComplexXY_apply, Real.arctan2_def]
    · rfl
  rw [hasGradientAt_iff_hasFDerivAt]
  convert harg using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
    projComplexXY_apply, Complex.imCLM_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, one_div]
  have hnorm : Complex.normSq ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) = p 0 ^ 2 + p 1 ^ 2 := by
    rw [Complex.normSq_add_mul_I]
  have hdenom : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by
    rcases hp with h0 | h1 <;> positivity
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [azimuthalGradientField_apply_zero, azimuthalGradientField_apply_one,
    azimuthalGradientField_apply_two, RCLike.inner_apply, conj_trivial, zero_mul, add_zero,
    Complex.inv_def, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, hnorm]
  field_simp [hdenom]
  ring

/-- On the slit domain $x > 0 \lor y \ne 0$ (complement of the branch cut $x \le 0, y = 0$),
the principal azimuthal phase $\chi(x, y, z) = \mathrm{arctan2}(y, x)$ has gradient
$\nabla\chi(x, y, z) = \bigl(-\frac{y}{x^2 + y^2}, \frac{x}{x^2 + y^2}, 0\bigr)$. -/
theorem gradient_azimuthalPhase {p : Vec3} (hp : 0 < p 0 ∨ p 1 ≠ 0) :
    ∇ azimuthalPhase p =
      WithLp.toLp 2 ![-p 1 / (p 0 ^ 2 + p 1 ^ 2), p 0 / (p 0 ^ 2 + p 1 ^ 2), 0] :=
  (hasGradientAt_azimuthalPhase hp).gradient

/-- The azimuthal gradient field $\nabla\chi$ is irrotational ($\nabla \times (\nabla \chi) = 0$)
everywhere off the $z$-axis $x^2 + y^2 \ne 0$. -/
theorem vecCurl_azimuthalGradientField_eq_zero {p : Vec3} (hp : p 0 ^ 2 + p 1 ^ 2 ≠ 0) :
    vecCurl azimuthalGradientField p = 0 := by
  have hdiff0 : DifferentiableAt ℝ (fun q : Vec3 ↦ q 0) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt
  have hdiff1 : DifferentiableAt ℝ (fun q : Vec3 ↦ q 1) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt
  have hdenom_diff : DifferentiableAt ℝ (fun q : Vec3 ↦ q 0 ^ 2 + q 1 ^ 2) p :=
    (hdiff0.pow 2).add (hdiff1.pow 2)
  have hf0 : HasFDerivAt (fun q : Vec3 ↦ azimuthalGradientField q 0)
      ((-p 1) • (-((p 0 ^ 2 + p 1 ^ 2) ^ 2)⁻¹ •
          fderiv ℝ (fun q : Vec3 ↦ q 0 ^ 2 + q 1 ^ 2) p) +
        (p 0 ^ 2 + p 1 ^ 2)⁻¹ • (-fderiv ℝ (fun q : Vec3 ↦ q 1) p)) p := by
    convert HasFDerivAt.mul hdiff1.hasFDerivAt.neg
      ((hasDerivAt_inv hp).comp_hasFDerivAt p hdenom_diff.hasFDerivAt) using 1
    · ext q
      simp [azimuthalGradientField_apply_zero, div_eq_mul_inv]
    · rfl
  have hf1 : HasFDerivAt (fun q : Vec3 ↦ azimuthalGradientField q 1)
      ((p 0) • (-((p 0 ^ 2 + p 1 ^ 2) ^ 2)⁻¹ •
          fderiv ℝ (fun q : Vec3 ↦ q 0 ^ 2 + q 1 ^ 2) p) +
        (p 0 ^ 2 + p 1 ^ 2)⁻¹ • fderiv ℝ (fun q : Vec3 ↦ q 0) p) p := by
    convert HasFDerivAt.mul hdiff0.hasFDerivAt
      ((hasDerivAt_inv hp).comp_hasFDerivAt p hdenom_diff.hasFDerivAt) using 1
    · ext q
      simp [azimuthalGradientField_apply_one, div_eq_mul_inv]
    · rfl
  have hf2 : HasFDerivAt (fun q : Vec3 ↦ azimuthalGradientField q 2) (0 : Vec3 →L[ℝ] ℝ) p := by
    simpa [azimuthalGradientField_apply_two] using (hasFDerivAt_const (0 : ℝ) p)
  have hfd_denom : fderiv ℝ (fun q : Vec3 ↦ q 0 ^ 2 + q 1 ^ 2) p =
      (2 * p 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : Vec3 →L[ℝ] ℝ) +
        (2 * p 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : Vec3 →L[ℝ] ℝ) := by
    have h0 : HasFDerivAt (fun q : Vec3 ↦ q 0 ^ 2 + q 1 ^ 2)
        ((2 * p 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : Vec3 →L[ℝ] ℝ) +
          (2 * p 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : Vec3 →L[ℝ] ℝ)) p := by
      convert (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt.pow 2)) using 1
      · rfl
      · norm_num [PiLp.proj_apply]
    exact h0.fderiv
  have hproj0 : fderiv ℝ (fun q : Vec3 ↦ q 0) p = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).fderiv
  have hproj1 : fderiv ℝ (fun q : Vec3 ↦ q 1) p = EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).fderiv
  ext m
  fin_cases m
  · have hm0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    rw [vecCurl_apply, hm0, curlIndexPair_zero, hf2.fderiv, hf1.fderiv, hfd_denom, hproj0]
    simp only [PiLp.zero_apply, zero_apply, smul_apply, add_apply, PiLp.proj_apply,
      PiLp.single_apply, smul_eq_mul, ↓reduceIte, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide, mul_zero]
    ring
  · have hm1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    rw [vecCurl_apply, hm1, curlIndexPair_one, hf0.fderiv, hf2.fderiv, hfd_denom, hproj1]
    simp only [PiLp.zero_apply, zero_apply, smul_apply, add_apply, neg_apply, PiLp.proj_apply,
      PiLp.single_apply, smul_eq_mul, ↓reduceIte, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide, mul_zero, neg_zero]
    ring
  · have hm2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    rw [vecCurl_apply, hm2, curlIndexPair_two, hf1.fderiv, hf0.fderiv, hfd_denom, hproj0, hproj1]
    simp only [PiLp.zero_apply, smul_apply, add_apply, neg_apply, PiLp.proj_apply,
      PiLp.single_apply, smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero,
      add_zero, zero_add]
    field_simp [hp]
    ring

/-- On the open slit domain $x > 0 \lor y \ne 0$, the curl of the gradient of the principal
azimuthal phase vanishes: $\nabla \times (\nabla \chi) = 0$. -/
theorem vecCurl_gradient_azimuthalPhase_eq_zero {p : Vec3} (hp : 0 < p 0 ∨ p 1 ≠ 0) :
    vecCurl (∇ azimuthalPhase) p = 0 := by
  have hp_ne : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by
    rcases hp with h0 | h1 <;> positivity
  have hopen : IsOpen {q : Vec3 | 0 < q 0 ∨ q 1 ≠ 0} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).union
      (isOpen_ne_fun (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous continuous_const)
  have hev : ∇ azimuthalPhase =ᶠ[𝓝 p] azimuthalGradientField := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact gradient_azimuthalPhase hq
  have hcurl_congr : vecCurl (∇ azimuthalPhase) p = vecCurl azimuthalGradientField p := by
    ext m
    simp only [vecCurl_apply]
    have hc1 : (fun y ↦ ∇ azimuthalPhase y (curlIndexPair m).2) =ᶠ[𝓝 p]
        (fun y ↦ azimuthalGradientField y (curlIndexPair m).2) :=
      hev.mono fun y hy ↦ congr_fun (congr_arg WithLp.ofLp hy) _
    have hc2 : (fun y ↦ ∇ azimuthalPhase y (curlIndexPair m).1) =ᶠ[𝓝 p]
        (fun y ↦ azimuthalGradientField y (curlIndexPair m).1) :=
      hev.mono fun y hy ↦ congr_fun (congr_arg WithLp.ofLp hy) _
    rw [hc1.fderiv_eq, hc2.fderiv_eq]
  rw [hcurl_congr, vecCurl_azimuthalGradientField_eq_zero hp_ne]

/-- Unit topological winding number (`\ref{winding}`, `\ref{delta}`): around any circle
$\gamma(\theta) = (R\cos\theta, R\sin\theta, z_0)$ of radius $R > 0$ encircling the $z$-axis,
$w_C[\chi] = \frac{1}{2\pi} \oint_C \nabla \chi \cdot d\mathbf{r} = 1$. -/
theorem windingNumber_azimuthalPhase_circle {R : ℝ} (hR : 0 < R) (z₀ : ℝ) :
    let γ : ℝ → Vec3 := fun θ ↦ WithLp.toLp 2 ![R * Real.cos θ, R * Real.sin θ, z₀]
    let γ' : ℝ → Vec3 := fun θ ↦ WithLp.toLp 2 ![-R * Real.sin θ, R * Real.cos θ, 0]
    (1 / (2 * Real.pi)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ⟪∇ azimuthalPhase (γ θ), γ' θ⟫_ℝ = 1 := by
  intro γ γ'
  have hae : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
      ⟪∇ azimuthalPhase (γ θ), γ' θ⟫_ℝ = 1 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton Real.pi)] with θ hθ_ne hθ_mem
    have hθ_ne' : θ ≠ Real.pi := by simpa using hθ_ne
    rw [Set.uIoc_of_le (by positivity)] at hθ_mem
    have hslit : 0 < (γ θ) 0 ∨ (γ θ) 1 ≠ 0 := by
      by_cases hsin : Real.sin θ = 0
      · left
        rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
        have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by
          have hk0 : (0 : ℝ) < k := by nlinarith [hθ_mem.1, Real.pi_pos]
          have hk2 : (k : ℝ) ≤ 2 := by nlinarith [hθ_mem.2, Real.pi_pos]
          have hk_int : (0 : ℤ) < k ∧ k ≤ 2 := ⟨by exact_mod_cast hk0, by exact_mod_cast hk2⟩
          omega
        rcases hk_cases with rfl | rfl | rfl
        · simp at hk; linarith [hθ_mem.1]
        · simp at hk; exact absurd hk.symm hθ_ne'
        · rw [← hk]
          simp only [γ, Matrix.cons_val_zero]
          have hcos2 : Real.cos ((2 : ℤ) * Real.pi) = 1 := by
            push_cast
            exact Real.cos_two_pi
          rw [hcos2]
          linarith
      · right
        simp only [γ, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact mul_ne_zero hR.ne' hsin
    rw [gradient_azimuthalPhase hslit, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [γ, γ', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      RCLike.inner_apply, conj_trivial, mul_zero, add_zero]
    have hsq : (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2 = R ^ 2 := by
      calc (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2
          = R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
    calc
      -R * Real.sin θ * (-(R * Real.sin θ) / ((R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2)) +
          R * Real.cos θ * (R * Real.cos θ / ((R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2))
        = (R ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2)) / R ^ 2 := by
            rw [hsq]; field_simp [hR2]
      _ = 1 := by rw [Real.sin_sq_add_cos_sq, mul_one, div_self hR2]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero, mul_one, one_div_mul_cancel (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

/-! ### 3. Superconducting–normal interface force balance -/

/-- Meissner magnetic field $\mathbf{B}(x, y, z) = B_0 e^{x/\lambda_L} \mathbf{e}_z$ in the
superconducting half-space $x \le 0$ adjacent to a normal phase in $x > 0$ (`\ref{eq11}`). -/
@[expose]
def snInterfaceMagneticField (B₀ lambdaL : ℝ) (p : Vec3) : Vec3 :=
  WithLp.toLp 2 ![0, 0, B₀ * Real.exp (p 0 / lambdaL)]

lemma snInterfaceMagneticField_def (B₀ lambdaL : ℝ) (p : Vec3) :
    snInterfaceMagneticField B₀ lambdaL p =
      WithLp.toLp 2 ![0, 0, B₀ * Real.exp (p 0 / lambdaL)] :=
  rfl

@[simp]
lemma snInterfaceMagneticField_apply_zero (B₀ lambdaL : ℝ) (p : Vec3) :
    snInterfaceMagneticField B₀ lambdaL p 0 = 0 :=
  rfl

@[simp]
lemma snInterfaceMagneticField_apply_one (B₀ lambdaL : ℝ) (p : Vec3) :
    snInterfaceMagneticField B₀ lambdaL p 1 = 0 :=
  rfl

@[simp]
lemma snInterfaceMagneticField_apply_two (B₀ lambdaL : ℝ) (p : Vec3) :
    snInterfaceMagneticField B₀ lambdaL p 2 = B₀ * Real.exp (p 0 / lambdaL) :=
  rfl

private lemma vecCurl_snInterfaceMagneticField (B₀ lambdaL : ℝ) (p : Vec3) :
    vecCurl (snInterfaceMagneticField B₀ lambdaL) p =
      WithLp.toLp 2 ![0, -(1 / lambdaL) * B₀ * Real.exp (p 0 / lambdaL), 0] := by
  have h0 : HasFDerivAt (fun q : Vec3 ↦ snInterfaceMagneticField B₀ lambdaL q 0)
      (0 : Vec3 →L[ℝ] ℝ) p := by
    simpa using (hasFDerivAt_const (0 : ℝ) p)
  have h1 : HasFDerivAt (fun q : Vec3 ↦ snInterfaceMagneticField B₀ lambdaL q 1)
      (0 : Vec3 →L[ℝ] ℝ) p := by
    simpa using (hasFDerivAt_const (0 : ℝ) p)
  have hlin : HasFDerivAt (fun q : Vec3 ↦ q 0 / lambdaL)
      (lambdaL⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : Vec3 →L[ℝ] ℝ)) p := by
    convert ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_smul
      lambdaL⁻¹) using 1
    ext q
    simp [div_eq_inv_mul]
  have h2 : HasFDerivAt (fun q : Vec3 ↦ snInterfaceMagneticField B₀ lambdaL q 2)
      ((B₀ * Real.exp (p 0 / lambdaL)) •
        (lambdaL⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : Vec3 →L[ℝ] ℝ))) p := by
    convert ((Real.hasDerivAt_exp (p 0 / lambdaL)).comp_hasFDerivAt p hlin).const_mul B₀ using 1
    · ext q
      simp [snInterfaceMagneticField_apply_two]
    · ext q
      simp [smul_apply, smul_eq_mul, mul_assoc]
  ext m
  fin_cases m
  · have hm0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    rw [vecCurl_apply, hm0, curlIndexPair_zero, h2.fderiv, h1.fderiv]
    simp only [Matrix.cons_val_zero, zero_apply, smul_apply, PiLp.proj_apply, PiLp.single_apply,
      smul_eq_mul, zero_ne_one, ↓reduceIte, mul_zero, sub_self]
  · have hm1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    rw [vecCurl_apply, hm1, curlIndexPair_one, h0.fderiv, h2.fderiv]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_apply, smul_apply,
      PiLp.proj_apply, PiLp.single_apply, smul_eq_mul, ↓reduceIte, mul_one, zero_sub]
    ring
  · have hm2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    rw [vecCurl_apply, hm2, curlIndexPair_two, h1.fderiv, h0.fderiv]
    simp only [Matrix.cons_val_two, zero_apply, sub_self]
    rfl

/-- Screening current density $\mathbf{j} = \frac{1}{\mu_0}\nabla \times \mathbf{B} =
-\frac{B_0}{\mu_0 \lambda_L} e^{x/\lambda_L} \mathbf{e}_y$ at the superconducting–normal
interface. -/
theorem snInterface_current
    {j : Vec3 → Vec3} {B₀ lambdaL μ₀ : ℝ} {p : Vec3}
    (hAmpere : j p = (1 / μ₀) • vecCurl (snInterfaceMagneticField B₀ lambdaL) p) :
    j p = WithLp.toLp 2 ![0, -(1 / (μ₀ * lambdaL)) * B₀ * Real.exp (p 0 / lambdaL), 0] := by
  rw [hAmpere, vecCurl_snInterfaceMagneticField]
  ext m
  fin_cases m <;>
    simp [PiLp.smul_apply, smul_eq_mul]
  ring

/-- Screening electron velocity field $\mathbf{v} = -\frac{1}{e n_s}\mathbf{j} =
\frac{B_0}{n_s e \mu_0 \lambda_L} e^{x/\lambda_L} \mathbf{e}_y$ (`\ref{v1}`). -/
theorem snInterface_velocity
    {j v : Vec3 → Vec3} {B₀ lambdaL μ₀ n_s e : ℝ} {p : Vec3}
    (hAmpere : j p = (1 / μ₀) • vecCurl (snInterfaceMagneticField B₀ lambdaL) p)
    (hCurrent : v p = -(1 / (e * n_s)) • j p) :
    v p =
      WithLp.toLp 2 ![0, (1 / (n_s * e * μ₀ * lambdaL)) * B₀ * Real.exp (p 0 / lambdaL), 0] := by
  rw [hCurrent, snInterface_current hAmpere]
  ext m
  fin_cases m <;>
    simp [PiLp.smul_apply, smul_eq_mul]
  ring

/-- Interface force balance (`\ref{eqfb}`, Fig. `\ref{S-N-inter}`): the kinetic-energy gradient
force $\frac{m_e}{2}\partial_x v^2$ balances the $x$-component of the Lorentz force
$e(\mathbf{v} \times \mathbf{B})_x$, and both equal $\frac{B_0^2}{n_s \mu_0 \lambda_L}
e^{2x/\lambda_L}$. -/
theorem snInterface_force_balance
    {v : Vec3 → Vec3} {B₀ lambdaL μ₀ n_s e m_e : ℝ} {p : Vec3}
    (hv : ∀ y, v y =
      WithLp.toLp 2 ![0, (1 / (n_s * e * μ₀ * lambdaL)) * B₀ * Real.exp (y 0 / lambdaL), 0])
    (he : e ≠ 0) (hm : m_e ≠ 0) (hμ : μ₀ ≠ 0) (hn : n_s ≠ 0) (hlambda_ne : lambdaL ≠ 0)
    (hlambda : lambdaL ^ 2 = m_e / (μ₀ * n_s * e ^ 2)) :
    (m_e / 2) * fderiv ℝ (fun y ↦ ‖v y‖ ^ 2) p (single 0 1) =
        e * crossProduct3D (v p) (snInterfaceMagneticField B₀ lambdaL p) 0 ∧
      e * crossProduct3D (v p) (snInterfaceMagneticField B₀ lambdaL p) 0 =
        (B₀ ^ 2 / (n_s * μ₀ * lambdaL)) * Real.exp (2 * p 0 / lambdaL) := by
  set c : ℝ := (1 / (n_s * e * μ₀ * lambdaL)) * B₀
  have hnorm_sq : (fun y ↦ ‖v y‖ ^ 2) = fun y ↦ c ^ 2 * Real.exp (2 * y 0 / lambdaL) := by
    ext y
    rw [hv y, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, zero_add, add_zero]
    calc
      (c * Real.exp (y 0 / lambdaL)) ^ 2
        = c ^ 2 * (Real.exp (y 0 / lambdaL) * Real.exp (y 0 / lambdaL)) := by ring
      _ = c ^ 2 * Real.exp (y 0 / lambdaL + y 0 / lambdaL) := by rw [← Real.exp_add]
      _ = c ^ 2 * Real.exp (2 * y 0 / lambdaL) := by ring_nf
  have hlin : HasFDerivAt (fun y : Vec3 ↦ 2 * y 0 / lambdaL)
      ((2 / lambdaL) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : Vec3 →L[ℝ] ℝ)) p := by
    convert ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_smul
      (2 / lambdaL)) using 1
    ext y
    simp [div_eq_inv_mul, mul_assoc]
  have hfd : HasFDerivAt (fun y ↦ ‖v y‖ ^ 2)
      ((c ^ 2 * Real.exp (2 * p 0 / lambdaL)) •
        ((2 / lambdaL) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : Vec3 →L[ℝ] ℝ))) p := by
    rw [hnorm_sq]
    convert ((Real.hasDerivAt_exp (2 * p 0 / lambdaL)).comp_hasFDerivAt p hlin).const_mul
      (c ^ 2) using 1
    · rfl
    · ext q
      simp [smul_apply, smul_eq_mul, mul_assoc]
  have hlor : e * crossProduct3D (v p) (snInterfaceMagneticField B₀ lambdaL p) 0 =
      (B₀ ^ 2 / (n_s * μ₀ * lambdaL)) * Real.exp (2 * p 0 / lambdaL) := by
    rw [crossProduct3D_apply_zero, hv p, snInterfaceMagneticField_apply_two,
      snInterfaceMagneticField_apply_one]
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, mul_zero, sub_zero]
    have hexp : Real.exp (p 0 / lambdaL) * Real.exp (p 0 / lambdaL) =
        Real.exp (2 * p 0 / lambdaL) := by
      rw [← Real.exp_add]
      ring_nf
    calc
      e * ((1 / (n_s * e * μ₀ * lambdaL)) * B₀ * Real.exp (p 0 / lambdaL) *
          (B₀ * Real.exp (p 0 / lambdaL)))
        = (e * (1 / (n_s * e * μ₀ * lambdaL)) * B₀ ^ 2) *
            (Real.exp (p 0 / lambdaL) * Real.exp (p 0 / lambdaL)) := by ring
      _ = (B₀ ^ 2 / (n_s * μ₀ * lambdaL)) * Real.exp (2 * p 0 / lambdaL) := by
            rw [hexp]
            field_simp [he, hμ, hn, hlambda_ne]
  have hkin : (m_e / 2) * fderiv ℝ (fun y ↦ ‖v y‖ ^ 2) p (single 0 1) =
      (B₀ ^ 2 / (n_s * μ₀ * lambdaL)) * Real.exp (2 * p 0 / lambdaL) := by
    rw [hfd.fderiv]
    simp only [smul_apply, PiLp.proj_apply, PiLp.single_apply, ↓reduceIte,
      smul_eq_mul, mul_one, c]
    have hm_eq : m_e = lambdaL ^ 2 * (μ₀ * n_s * e ^ 2) := by
      rw [hlambda]
      field_simp [he, hμ, hn]
    rw [hm_eq]
    field_simp [he, hm, hμ, hn, hlambda_ne]
  exact ⟨hkin.trans hlor.symm, hlor⟩

/-! ### 4. London moment and rotating superconductor centripetal force balance -/

/-- Rigid-body velocity field $\mathbf{v}(\mathbf{r}) = \boldsymbol{\omega} \times \mathbf{r}$
of a superconductor rotating with angular velocity $\boldsymbol{\omega}$ (`\ref{omega}`). -/
@[expose]
def rigidRotationVel (angVel r : Vec3) : Vec3 :=
  crossProduct3D angVel r

lemma rigidRotationVel_def (angVel r : Vec3) :
    rigidRotationVel angVel r = crossProduct3D angVel r :=
  rfl

@[simp]
lemma rigidRotationVel_apply (angVel r : Vec3) :
    rigidRotationVel angVel r = crossProduct3D angVel r :=
  rfl

/-- The vorticity of a rigid rotation $\mathbf{v} = \boldsymbol{\omega} \times \mathbf{r}$ is
uniform and equals twice the angular velocity:
$\nabla \times (\boldsymbol{\omega} \times \mathbf{r}) = 2\boldsymbol{\omega}$. -/
theorem vecCurl_rigidRotationVel (angVel r : Vec3) :
    vecCurl (rigidRotationVel angVel) r = (2 : ℝ) • angVel := by
  have h0 : HasFDerivAt (fun y : Vec3 ↦ rigidRotationVel angVel y 0)
      ((angVel 1) • (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ) -
        (angVel 2) • (EuclideanSpace.proj 1 : Vec3 →L[ℝ] ℝ)) r := by
    convert (((EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_smul (angVel 1)).sub
      ((EuclideanSpace.proj 1 : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_smul (angVel 2))) using 1
    ext y
    simp [rigidRotationVel_apply, crossProduct3D_apply_zero]
  have h1 : HasFDerivAt (fun y : Vec3 ↦ rigidRotationVel angVel y 1)
      ((angVel 2) • (EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ) -
        (angVel 0) • (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ)) r := by
    convert (((EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_smul (angVel 2)).sub
      ((EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_smul (angVel 0))) using 1
    ext y
    simp [rigidRotationVel_apply, crossProduct3D_apply_one]
  have h2 : HasFDerivAt (fun y : Vec3 ↦ rigidRotationVel angVel y 2)
      ((angVel 0) • (EuclideanSpace.proj 1 : Vec3 →L[ℝ] ℝ) -
        (angVel 1) • (EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ)) r := by
    convert (((EuclideanSpace.proj 1 : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_smul (angVel 0)).sub
      ((EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_smul (angVel 1))) using 1
    ext y
    simp [rigidRotationVel_apply, crossProduct3D_apply_two]
  ext m
  fin_cases m
  · have hm0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    rw [vecCurl_apply, hm0, curlIndexPair_zero, h2.fderiv, h1.fderiv]
    simp only [PiLp.smul_apply, sub_apply, smul_apply, PiLp.proj_apply, PiLp.single_apply,
      smul_eq_mul, ↓reduceIte, zero_ne_one, show (0 : Fin 3) ≠ 2 by decide, mul_one, mul_zero]
    ring
  · have hm1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    rw [vecCurl_apply, hm1, curlIndexPair_one, h0.fderiv, h2.fderiv]
    simp only [PiLp.smul_apply, sub_apply, smul_apply, PiLp.proj_apply, PiLp.single_apply,
      smul_eq_mul, ↓reduceIte, one_ne_zero, show (1 : Fin 3) ≠ 2 by decide, mul_one, mul_zero,
      sub_zero]
    ring
  · have hm2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    rw [vecCurl_apply, hm2, curlIndexPair_two, h1.fderiv, h0.fderiv]
    simp only [PiLp.smul_apply, sub_apply, smul_apply, PiLp.proj_apply, PiLp.single_apply,
      smul_eq_mul, ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      mul_one, mul_zero, sub_zero]
    ring

/-- London moment magnetic field (`\ref{omega3}`): when $\nabla \times (\boldsymbol{\omega}
\times \mathbf{r}) = \frac{e}{m_e}\mathbf{B}$, the interior magnetic field is
$\mathbf{B} = \frac{2 m_e}{e}\boldsymbol{\omega}$. -/
theorem london_magnetic_field
    {angVel r B : Vec3} {e m_e : ℝ}
    (hcurl : vecCurl (rigidRotationVel angVel) r = (e / m_e) • B)
    (he : e ≠ 0) (hm : m_e ≠ 0) :
    B = ((2 * m_e) / e) • angVel := by
  rw [vecCurl_rigidRotationVel] at hcurl
  have hscale : (m_e / e) • ((2 : ℝ) • angVel) = (m_e / e) • ((e / m_e) • B) :=
    congr_arg ((m_e / e) • ·) hcurl
  rw [smul_smul, smul_smul] at hscale
  have h1 : (m_e / e) * 2 = (2 * m_e) / e := by ring
  have h2 : (m_e / e) * (e / m_e) = 1 := by field_simp [he, hm]
  rw [h1, h2, one_smul] at hscale
  exact hscale.symm

/-- Equatorial centripetal force balance in a rotating superconductor
(`\ref{omega4}`–`\ref{omega5b}`, Fig. `\ref{LondonMoment}`): for
$\langle \boldsymbol{\omega}, \mathbf{r}\rangle = 0$ and
$\mathbf{B} = \frac{2 m_e}{e}\boldsymbol{\omega}$,
* $-e\,\mathbf{v} \times \mathbf{B} = -2 m_e \|\boldsymbol{\omega}\|^2 \mathbf{r}$,
* $\frac{m_e}{2}\nabla v^2 = m_e \|\boldsymbol{\omega}\|^2 \mathbf{r}$,
* $-e\,\mathbf{v} \times \mathbf{B} + \frac{m_e}{2}\nabla v^2 = -m_e \|\boldsymbol{\omega}\|^2
  \mathbf{r}$,
* and for $m_e \ge 0$ and $\|\mathbf{r}\| \ne 0$, the net radial force magnitude equals the
  centripetal force $m_e \|\mathbf{v}\|^2 / \|\mathbf{r}\|$. -/
theorem rotating_superconductor_force_balance
    {angVel r B : Vec3} {e m_e : ℝ}
    (hωr : ⟪angVel, r⟫_ℝ = 0)
    (hB : B = ((2 * m_e) / e) • angVel)
    (he : e ≠ 0) :
    (-e) • crossProduct3D (rigidRotationVel angVel r) B = (-2 * m_e * ‖angVel‖ ^ 2) • r ∧
      (m_e / 2) • ∇ (fun y ↦ ‖rigidRotationVel angVel y‖ ^ 2) r = (m_e * ‖angVel‖ ^ 2) • r ∧
      (-e) • crossProduct3D (rigidRotationVel angVel r) B +
          (m_e / 2) • ∇ (fun y ↦ ‖rigidRotationVel angVel y‖ ^ 2) r =
        (-m_e * ‖angVel‖ ^ 2) • r ∧
      (0 ≤ m_e → ‖r‖ ≠ 0 →
        ‖(-e) • crossProduct3D (rigidRotationVel angVel r) B +
            (m_e / 2) • ∇ (fun y ↦ ‖rigidRotationVel angVel y‖ ^ 2) r‖ =
          m_e * ‖rigidRotationVel angVel r‖ ^ 2 / ‖r‖) := by
  have horth : angVel 0 * r 0 + angVel 1 * r 1 + angVel 2 * r 2 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, mul_comm]
      using hωr
  have hω_sq : ‖angVel‖ ^ 2 = angVel 0 ^ 2 + angVel 1 ^ 2 + angVel 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp [sq]
  have he_cancel : e * ((2 * m_e) / e) = 2 * m_e := by field_simp [he]
  have hlor : (-e) • crossProduct3D (rigidRotationVel angVel r) B =
      (-2 * m_e * ‖angVel‖ ^ 2) • r := by
    rw [hB]
    ext i
    fin_cases i
    · simp only [rigidRotationVel_apply, neg_smul, Fin.zero_eta, Fin.isValue, PiLp.neg_apply,
        PiLp.smul_apply, crossProduct3D_apply_zero, crossProduct3D_apply_one, smul_eq_mul,
        crossProduct3D_apply_two, hω_sq, neg_mul, neg_inj]
      calc
        e * ((angVel 2 * r 0 - angVel 0 * r 2) * ((2 * m_e) / e * angVel 2) -
            (angVel 0 * r 1 - angVel 1 * r 0) * ((2 * m_e) / e * angVel 1))
          = (e * ((2 * m_e) / e)) *
              ((angVel 2 * r 0 - angVel 0 * r 2) * angVel 2 -
                (angVel 0 * r 1 - angVel 1 * r 0) * angVel 1) := by ring
        _ = 2 * m_e * (angVel 0 ^ 2 + angVel 1 ^ 2 + angVel 2 ^ 2) * r 0 := by
              rw [he_cancel]
              linear_combination (-2 * m_e * angVel 0) * horth
    · simp only [rigidRotationVel_apply, neg_smul, Fin.mk_one, Fin.isValue, PiLp.neg_apply,
        PiLp.smul_apply, crossProduct3D_apply_one, crossProduct3D_apply_two, smul_eq_mul,
        crossProduct3D_apply_zero, hω_sq, neg_mul, neg_inj]
      calc
        e * ((angVel 0 * r 1 - angVel 1 * r 0) * ((2 * m_e) / e * angVel 0) -
            (angVel 1 * r 2 - angVel 2 * r 1) * ((2 * m_e) / e * angVel 2))
          = (e * ((2 * m_e) / e)) *
              ((angVel 0 * r 1 - angVel 1 * r 0) * angVel 0 -
                (angVel 1 * r 2 - angVel 2 * r 1) * angVel 2) := by ring
        _ = 2 * m_e * (angVel 0 ^ 2 + angVel 1 ^ 2 + angVel 2 ^ 2) * r 1 := by
              rw [he_cancel]
              linear_combination (-2 * m_e * angVel 1) * horth
    · simp only [rigidRotationVel_apply, neg_smul, Fin.reduceFinMk, PiLp.neg_apply, Fin.isValue,
        PiLp.smul_apply, crossProduct3D_apply_two, crossProduct3D_apply_zero, smul_eq_mul,
        crossProduct3D_apply_one, hω_sq, neg_mul, neg_inj]
      calc
        e * ((angVel 1 * r 2 - angVel 2 * r 1) * ((2 * m_e) / e * angVel 1) -
            (angVel 2 * r 0 - angVel 0 * r 2) * ((2 * m_e) / e * angVel 0))
          = (e * ((2 * m_e) / e)) *
              ((angVel 1 * r 2 - angVel 2 * r 1) * angVel 1 -
                (angVel 2 * r 0 - angVel 0 * r 2) * angVel 0) := by ring
        _ = 2 * m_e * (angVel 0 ^ 2 + angVel 1 ^ 2 + angVel 2 ^ 2) * r 2 := by
              rw [he_cancel]
              linear_combination (-2 * m_e * angVel 2) * horth
  have hgrad : ∇ (fun y ↦ ‖rigidRotationVel angVel y‖ ^ 2) r = (2 * ‖angVel‖ ^ 2) • r := by
    have hv0 : HasFDerivAt (fun y : Vec3 ↦ rigidRotationVel angVel y 0)
        ((angVel 1) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) -
          (angVel 2) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) r := by
      convert (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.const_smul (angVel 1)).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.const_smul (angVel 2))) using 1
      ext y
      simp [rigidRotationVel_apply, crossProduct3D_apply_zero]
    have hv1 : HasFDerivAt (fun y : Vec3 ↦ rigidRotationVel angVel y 1)
        ((angVel 2) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) -
          (angVel 0) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) r := by
      convert (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_smul (angVel 2)).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.const_smul (angVel 0))) using 1
      ext y
      simp [rigidRotationVel_apply, crossProduct3D_apply_one]
    have hv2 : HasFDerivAt (fun y : Vec3 ↦ rigidRotationVel angVel y 2)
        ((angVel 0) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) -
          (angVel 1) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) r := by
      convert (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.const_smul (angVel 0)).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_smul (angVel 1))) using 1
      ext y
      simp [rigidRotationVel_apply, crossProduct3D_apply_two]
    set L : Vec3 →L[ℝ] ℝ :=
      (2 • rigidRotationVel angVel r 0 ^ (2 - 1)) •
          ((angVel 1) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) -
            (angVel 2) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) +
        (2 • rigidRotationVel angVel r 1 ^ (2 - 1)) •
          ((angVel 2) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) -
            (angVel 0) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) +
        (2 • rigidRotationVel angVel r 2 ^ (2 - 1)) •
          ((angVel 0) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) -
            (angVel 1) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)))
    have hfd_sum : HasFDerivAt (fun y ↦ ‖rigidRotationVel angVel y‖ ^ 2) L r := by
      convert ((hv0.pow 2).add (hv1.pow 2)).add (hv2.pow 2) using 1
      ext y
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [sq]
    have hL : L = InnerProductSpace.toDual ℝ Vec3 ((2 * ‖angVel‖ ^ 2) • r) := by
      ext v
      calc
        L v = 2 * (angVel 1 * r 2 - angVel 2 * r 1) * (angVel 1 * v 2 - angVel 2 * v 1) +
            2 * (angVel 2 * r 0 - angVel 0 * r 2) * (angVel 2 * v 0 - angVel 0 * v 2) +
            2 * (angVel 0 * r 1 - angVel 1 * r 0) * (angVel 0 * v 1 - angVel 1 * v 0) := by
              simp [L, rigidRotationVel_apply, crossProduct3D_apply_zero,
                crossProduct3D_apply_one, crossProduct3D_apply_two]
        _ = v 0 * (2 * (angVel 0 ^ 2 + angVel 1 ^ 2 + angVel 2 ^ 2) * r 0) +
            (v 1 * (2 * (angVel 0 ^ 2 + angVel 1 ^ 2 + angVel 2 ^ 2) * r 1) +
              v 2 * (2 * (angVel 0 ^ 2 + angVel 1 ^ 2 + angVel 2 ^ 2) * r 2)) -
            2 * (angVel 0 * v 0 + angVel 1 * v 1 + angVel 2 * v 2) *
              (angVel 0 * r 0 + angVel 1 * r 1 + angVel 2 * r 2) := by ring
        _ = InnerProductSpace.toDual ℝ Vec3 ((2 * ‖angVel‖ ^ 2) • r) v := by
              rw [horth]
              simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
                Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply,
                conj_trivial, hω_sq]
              ring
    have hhg : HasGradientAt (fun y ↦ ‖rigidRotationVel angVel y‖ ^ 2)
        ((2 * ‖angVel‖ ^ 2) • r) r := by
      rw [hasGradientAt_iff_hasFDerivAt, ← hL]
      exact hfd_sum
    exact hhg.gradient
  have hkin : (m_e / 2) • ∇ (fun y ↦ ‖rigidRotationVel angVel y‖ ^ 2) r =
      (m_e * ‖angVel‖ ^ 2) • r := by
    rw [hgrad, smul_smul]
    congr 1
    ring
  have hsum : (-e) • crossProduct3D (rigidRotationVel angVel r) B +
      (m_e / 2) • ∇ (fun y ↦ ‖rigidRotationVel angVel y‖ ^ 2) r = (-m_e * ‖angVel‖ ^ 2) • r := by
    rw [hlor, hkin, ← add_smul]
    congr 1
    ring
  refine ⟨hlor, hkin, hsum, fun hm hr ↦ ?_⟩
  rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by nlinarith [sq_nonneg ‖angVel‖])]
  have hv_sq : ‖rigidRotationVel angVel r‖ ^ 2 = ‖angVel‖ ^ 2 * ‖r‖ ^ 2 := by
    have hr_sq : ‖r‖ ^ 2 = r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [sq]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, hω_sq, hr_sq]
    simp only [rigidRotationVel_apply, crossProduct3D_apply_zero, crossProduct3D_apply_one,
      crossProduct3D_apply_two, Real.norm_eq_abs, sq_abs]
    have horth_sq :
        (angVel 0 * r 0 + angVel 1 * r 1 + angVel 2 * r 2) *
          (angVel 0 * r 0 + angVel 1 * r 1 + angVel 2 * r 2) = 0 := by
      rw [horth, mul_zero]
    linarith [horth_sq, show
      (angVel 1 * r 2 - angVel 2 * r 1) ^ 2 +
        ((angVel 2 * r 0 - angVel 0 * r 2) ^ 2 + (angVel 0 * r 1 - angVel 1 * r 0) ^ 2) =
      (angVel 0 ^ 2 + angVel 1 ^ 2 + angVel 2 ^ 2) * (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) -
        (angVel 0 * r 0 + angVel 1 * r 1 + angVel 2 * r 2) *
          (angVel 0 * r 0 + angVel 1 * r 1 + angVel 2 * r 2) by ring]
  rw [hv_sq]
  field_simp [hr]

/-! ### 5. Faraday EMF and flux-to-loop-current circulation balance -/

/-- Closed-loop circulation of any $C^1$ gradient vanishes: for
$f \in C^1(\mathbb{R}^3, \mathbb{R})$ and a closed $C^1$ curve $\gamma : [a, b] \to \mathbb{R}^3$
with $\gamma(b) = \gamma(a)$,
$\int_a^b \langle \nabla f(\gamma(s)), \gamma'(s) \rangle\,ds = 0$. -/
theorem closed_loop_gradient_integral_eq_zero
    {f : Vec3 → ℝ} {γ : ℝ → Vec3} {a b : ℝ}
    (hf : ContDiff ℝ 1 f)
    (hγ : ContDiff ℝ 1 γ)
    (hclosed : γ b = γ a) :
    ∫ s in a..b, ⟪∇ f (γ s), deriv γ s⟫_ℝ = 0 := by
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hγ_diff : Differentiable ℝ γ := hγ.differentiable one_ne_zero
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (f ∘ γ) ⟪∇ f (γ s), deriv γ s⟫_ℝ s := by
    intro s _
    have hcomp := (hf_diff (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_diff s).hasDerivAt
    rwa [(hf_diff (γ s)).hasGradientAt.fderiv_apply] at hcomp
  have hcont : Continuous (fun s ↦ ⟪∇ f (γ s), deriv γ s⟫_ℝ) := by
    have hf_fd : Continuous (fderiv ℝ f) :=
      (hf.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
    have hgrad_map : ∇ f = fun x ↦ (toDual ℝ Vec3).symm (fderiv ℝ f x) := by
      funext x
      apply (toDual ℝ Vec3).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact ((hf_diff x).hasGradientAt).hasFDerivAt.fderiv.symm
    have hgrad_cont : Continuous (∇ f) := by
      rw [hgrad_map]
      exact (toDual ℝ Vec3).symm.continuous.comp hf_fd
    have hγ_fd : Continuous (fderiv ℝ γ) :=
      (hγ.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
    have hγ'_map : deriv γ = fun s ↦ fderiv ℝ γ s 1 := by
      funext s
      rw [(hγ_diff s).hasDerivAt.hasFDerivAt.fderiv, toSpanSingleton_apply, one_smul]
    have hγ'_cont : Continuous (deriv γ) := by
      rw [hγ'_map]
      exact hγ_fd.clm_apply continuous_const
    exact Continuous.inner (hgrad_cont.comp hγ.continuous) hγ'_cont
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b),
    Function.comp_apply, Function.comp_apply, hclosed, sub_self]

/-- Faraday loop circulation balance and flux-to-loop-current conversion (`\ref{Faraday3}`–
`\ref{JoulA}`): for a time-independent closed loop $\gamma$ and velocity field
$\mathbf{v} = \frac{e}{m_e}\mathbf{A} - \frac{\hbar}{2 m_e}\nabla\chi$,
1. the velocity-circulation rate decomposes linearly as
   $\int_a^b \langle \partial_t\mathbf{v}, \gamma'\rangle =
   \frac{e}{m_e}\int_a^b \langle \partial_t\mathbf{A}, \gamma'\rangle -
   \frac{\hbar}{2 m_e}\int_a^b \langle \partial_t(\nabla\chi), \gamma'\rangle$, and vanishes iff
   $\int_a^b \langle \partial_t\mathbf{A}, \gamma'\rangle =
   \frac{\hbar}{2e}\int_a^b \langle \partial_t(\nabla\chi), \gamma'\rangle$;
2. the Faraday EMF $-\oint_C \partial_t\mathbf{A} \cdot d\mathbf{r}$ (`\ref{Faraday2}`) equals
   the topologically protected loop-current EMF
   $\frac{\hbar}{2e}\oint_C \partial_t(\nabla\chi) \cdot d\mathbf{r}$ (`\ref{Faraday4}`–
   `\ref{Faraday5}`) whenever the local conversion relation
   $\partial_t\mathbf{A} = -\frac{\hbar}{2e}\partial_t(\nabla\chi)$ (`\ref{JoulA}`) holds. -/
theorem faraday_loop_circulation_balance
    {A v : Vec3 → ℝ → Vec3} {χ : Vec3 → ℝ → ℝ} {γ : ℝ → Vec3}
    {e m_e hbar a b t : ℝ}
    (hv : ∀ y τ, v y τ = (e / m_e) • A y τ - (hbar / (2 * m_e)) • ∇ (fun z ↦ χ z τ) y)
    (hAdiff : ∀ y, DifferentiableAt ℝ (fun τ ↦ A y τ) t)
    (hχdiff : ∀ y, DifferentiableAt ℝ (fun τ ↦ ∇ (fun z ↦ χ z τ) y) t)
    (hintA : IntervalIntegrable
      (fun s ↦ ⟪deriv (fun τ ↦ A (γ s) τ) t, deriv γ s⟫_ℝ) volume a b)
    (hintχ : IntervalIntegrable
      (fun s ↦ ⟪deriv (fun τ ↦ ∇ (fun z ↦ χ z τ) (γ s)) t, deriv γ s⟫_ℝ) volume a b)
    (he : e ≠ 0) (hm : m_e ≠ 0) :
    (∫ s in a..b, ⟪deriv (fun τ ↦ v (γ s) τ) t, deriv γ s⟫_ℝ =
        (e / m_e) * (∫ s in a..b, ⟪deriv (fun τ ↦ A (γ s) τ) t, deriv γ s⟫_ℝ) -
          (hbar / (2 * m_e)) *
            (∫ s in a..b, ⟪deriv (fun τ ↦ ∇ (fun z ↦ χ z τ) (γ s)) t, deriv γ s⟫_ℝ)) ∧
      ((∫ s in a..b, ⟪deriv (fun τ ↦ v (γ s) τ) t, deriv γ s⟫_ℝ = 0) ↔
        ((∫ s in a..b, ⟪deriv (fun τ ↦ A (γ s) τ) t, deriv γ s⟫_ℝ) =
          (hbar / (2 * e)) *
            (∫ s in a..b, ⟪deriv (fun τ ↦ ∇ (fun z ↦ χ z τ) (γ s)) t, deriv γ s⟫_ℝ))) ∧
      ((∀ y, deriv (fun τ ↦ A y τ) t =
          -(hbar / (2 * e)) • deriv (fun τ ↦ ∇ (fun z ↦ χ z τ) y) t) →
        -(∫ s in a..b, ⟪deriv (fun τ ↦ A (γ s) τ) t, deriv γ s⟫_ℝ) =
          (hbar / (2 * e)) *
            (∫ s in a..b, ⟪deriv (fun τ ↦ ∇ (fun z ↦ χ z τ) (γ s)) t, deriv γ s⟫_ℝ)) := by
  have hdtv : ∀ y, deriv (fun τ ↦ v y τ) t =
      (e / m_e) • deriv (fun τ ↦ A y τ) t -
        (hbar / (2 * m_e)) • deriv (fun τ ↦ ∇ (fun z ↦ χ z τ) y) t := by
    intro y
    have hfun : (fun τ ↦ v y τ) =
        fun τ ↦ (e / m_e) • A y τ - (hbar / (2 * m_e)) • ∇ (fun z ↦ χ z τ) y :=
      funext (hv y)
    rw [hfun]
    exact (((hAdiff y).hasDerivAt.const_smul (e / m_e)).sub
      ((hχdiff y).hasDerivAt.const_smul (hbar / (2 * m_e)))).deriv
  have hlin : ∫ s in a..b, ⟪deriv (fun τ ↦ v (γ s) τ) t, deriv γ s⟫_ℝ =
      (e / m_e) * (∫ s in a..b, ⟪deriv (fun τ ↦ A (γ s) τ) t, deriv γ s⟫_ℝ) -
        (hbar / (2 * m_e)) *
          (∫ s in a..b, ⟪deriv (fun τ ↦ ∇ (fun z ↦ χ z τ) (γ s)) t, deriv γ s⟫_ℝ) := by
    have hintegrand :
        (fun s ↦ ⟪deriv (fun τ ↦ v (γ s) τ) t, deriv γ s⟫_ℝ) =
          fun s ↦ (e / m_e) * ⟪deriv (fun τ ↦ A (γ s) τ) t, deriv γ s⟫_ℝ -
            (hbar / (2 * m_e)) *
              ⟪deriv (fun τ ↦ ∇ (fun z ↦ χ z τ) (γ s)) t, deriv γ s⟫_ℝ := by
      ext s
      rw [hdtv (γ s), inner_sub_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
    rw [hintegrand,
      intervalIntegral.integral_sub (hintA.const_mul (e / m_e))
        (hintχ.const_mul (hbar / (2 * m_e))),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  refine ⟨hlin, ?_, ?_⟩
  · rw [hlin]
    set IA : ℝ := ∫ s in a..b, ⟪deriv (fun τ ↦ A (γ s) τ) t, deriv γ s⟫_ℝ
    set Iχ : ℝ := ∫ s in a..b, ⟪deriv (fun τ ↦ ∇ (fun z ↦ χ z τ) (γ s)) t, deriv γ s⟫_ℝ
    constructor
    · intro h0
      have hmul : (m_e / e) * ((e / m_e) * IA - (hbar / (2 * m_e)) * Iχ) = 0 := by
        rw [h0, mul_zero]
      have hsimp : IA - (hbar / (2 * e)) * Iχ = 0 := by
        calc
          IA - (hbar / (2 * e)) * Iχ
            = (m_e / e) * ((e / m_e) * IA - (hbar / (2 * m_e)) * Iχ) := by
                field_simp [he, hm]
          _ = 0 := hmul
      linarith
    · intro hconv
      calc
        (e / m_e) * IA - (hbar / (2 * m_e)) * Iχ
          = (e / m_e) * (IA - (hbar / (2 * e)) * Iχ) := by field_simp [he, hm]
        _ = (e / m_e) * 0 := by rw [sub_eq_zero.mpr hconv]
        _ = 0 := mul_zero _
  · intro hlocal
    have hintegrand :
        (fun s ↦ ⟪deriv (fun τ ↦ A (γ s) τ) t, deriv γ s⟫_ℝ) =
          fun s ↦ -(hbar / (2 * e)) *
            ⟪deriv (fun τ ↦ ∇ (fun z ↦ χ z τ) (γ s)) t, deriv γ s⟫_ℝ := by
      ext s
      rw [hlocal (γ s), inner_smul_left, conj_trivial]
    rw [hintegrand, intervalIntegral.integral_const_mul]
    ring

end Papers.arxiv_2404_18019.Superconductivity
