module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Chen Zhao, "Note on Dirac monopole
   theory and Berry geometric phase", arXiv:2409.02144 (v2), https://arxiv.org/abs/2409.02144.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.VectorCalculus
public import PaperLib.Geometry.Sphere.GeographicChart
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2409_02144.Defs
public import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Basic
public import TauCeti.Analysis.Contour.Winding.Number.Basic

import PaperLib.Analysis.Electromagnetism.ParametricStokes
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.PhaseForm
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing

/-!
# Phase Singularities, Winding Numbers, and Punctured Stokes Quantization

Formalizes the abstract phase-singularity vector potential $\mathbf{A}$ (Eq. (3)), its local
exactness and closedness on $\mathbb{C} \setminus \{0\}$, the winding-number correspondence and
$2 m \pi$ quantization of closed-loop line integrals, the parameter-space pullback
`pullbackPhaseOneForm` with homotopy invariance and closed-loop quantization, and the
punctured-sphere Stokes decomposition and Dirac monopole quantization $\mu = m / 2$ (Eq. (5),
Figs. 2 and 3), under standard Lean axioms.

## Main results

* `phaseVectorPotential_orthogonal`, `phaseVectorPotential_norm_sq`: orthogonality
  $(u, v) \cdot \mathbf{A}(u, v) = 0$ and magnitude squared $\|\mathbf{A}(w)\|^2 = \|w\|^{-2}$.
* `hasFDerivAt_arctan_rightHalf`, `hasFDerivAt_arctan_leftHalf`,
  `hasFDerivAt_arctan_add_int_pi_rightHalf`, `hasFDerivAt_arctan_add_int_pi_leftHalf`,
  `hasFDerivAt_neg_arctan_upperHalf`, `hasFDerivAt_neg_arctan_lowerHalf`: local exactness
  $d\phi = \mathbf{A}$ on all four open coordinate half-planes (including $+ n \pi$ branches).
* `phaseOneForm_closed_away_from_zero`, `phaseOneForm_closed_curl`,
  `phaseVectorPotential_curl_eq_zero`: closedness $d(\text{phaseOneForm}) = 0$ away from $0$.
* `pathIntegral_phaseOneForm_eq_im_integral`,
  `pathIntegral_phaseOneForm_eq_two_pi_mul_windingNumber`,
  `pathIntegral_phaseOneForm_closed_quantized`: line integrals as imaginary parts of logarithmic
  integrals, reduction to `2π · Re(windingNumber γ a b 0)`, and `2mπ` quantization for closed
  absolutely continuous loops.
* `pathIntegral_phaseOneForm_circle_enclosing`, `pathIntegral_phaseOneForm_circle_outside`,
  `pathIntegral_phaseOneForm_circle_reversed`, `pathIntegral_phaseOneForm_pow_circle`,
  `pathIntegral_phaseOneForm_zpow_circle`: explicit circle and degree-$m$ ($m \in \mathbb{N}$
  and $m \in \mathbb{Z}$) winding evaluations.
* `pullbackPhaseOneForm`, `pathIntegral_pullbackPhaseOneForm_eq`,
  `pathIntegral_pullbackPhaseOneForm_closed_quantized`, `curl3D_phasePullbackField_eq_zero`,
  `homotopy_pullbackPhaseOneForm_eq`: parameter-space pullback $1$-form, chain-rule path-integral
  reduction, $2 m \pi$ closed-loop quantization away from nodal lines, and $C^2$ homotopy
  invariance via `Electromagnetism.integral_sub_integral_eq_flux_of_homotopy`.
* `sphericalFlux`, `sphericalFlux_eq`, `dirac_quantization_of_flux`: total monopole flux
  $4 \pi \mu$ and Dirac quantization $\mu = m / 2$.
* `sphericalCapUpperFlux`, `sphericalCapLowerFlux`, `sphericalCapUpperFlux_eq`,
  `sphericalCapLowerFlux_eq`, `stokes_eq15_quantized`, `stokes_eq15_upper_vs_lower`: solid-angle
  cap fluxes and Eq. (5) Stokes decomposition with string integer $m = -1$.
* `sphericalCapUpper_circulation_eq_monopole_flux`, `dirac_quantization_via_spherical_stokes`:
  derivation of $\mu = m / 2$ on a punctured sphere via `Electromagnetism.sphericalCapUpper_stokes`
  and `Electromagnetism.sphericalZone_stokes`.
* `pathDifference_two_paths_eq_loop`, `pathDifference_two_paths_curveConcat`,
  `pathDifference_pullbackPhaseOneForm_quantized`: reduction of the phase difference between two
  paths sharing endpoints to a single closed-loop integral, and $2 m \pi$ quantization of the
  two-path phase difference away from nodal lines.

## Source correspondence

Corresponds to `Dirac_and_Berry_MS.tex` (`arXiv:2409.02144v2`):
* Sec. 2, Eq. (3) (`\label{field}`), L65-70: phase vector potential, $+ n \pi$ branches, winding,
  $2m\pi$ quantization, and homotopy invariance away from nodal lines.
* Sec. 2, Eq. (5) (`\label{eq15}`), Fig. 2 (`\label{Fig0}`), Fig. 3 (`\label{Fig2}`), L84-93:
  Stokes decomposition, Dirac string integer $m = 2\mu$, and two-path difference.

## Formalization notes

None in this module's scope; minor derivation and sign notes for other sections of
`Dirac_and_Berry_MS.tex` (`arXiv:2409.02144v2`) are documented in
`Papers/arxiv-2409.02144/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_02144

open Complex EuclideanSpace InnerProductSpace TauCeti
open scoped Manifold RealInnerProductSpace

/-! ### 1. Phase Vector Potential, Local Exactness, and Closedness Away from Zero -/

private lemma normSq_ne_zero_of_ne_zero {w : ℂ} (hw : w ≠ 0) : w.re ^ 2 + w.im ^ 2 ≠ 0 := by
  intro h0
  apply hw
  refine Complex.ext ?_ ?_ <;>
    · simp only [Complex.zero_re, Complex.zero_im]
      nlinarith [sq_nonneg w.re, sq_nonneg w.im]

/-- Orthogonality of the phase vector potential to the radial vector $(u, v)$ in the
$(\mathrm{Re}\,\psi, \mathrm{Im}\,\psi)$ plane. -/
theorem phaseVectorPotential_orthogonal (w : ℂ) :
    w.re * (phaseVectorPotential w).1 + w.im * (phaseVectorPotential w).2 = 0 := by
  simp only [phaseVectorPotential_fst, phaseVectorPotential_snd]
  ring

/-- Squared Euclidean norm $\|\mathbf{A}(w)\|^2 = \|w\|^{-2}$ away from the phase singularity
$w = 0$. -/
theorem phaseVectorPotential_norm_sq {w : ℂ} (hw : w ≠ 0) :
    (phaseVectorPotential w).1 ^ 2 + (phaseVectorPotential w).2 ^ 2 = ‖w‖⁻¹ ^ 2 := by
  have hden : w.re ^ 2 + w.im ^ 2 ≠ 0 := normSq_ne_zero_of_ne_zero hw
  have hnorm_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq w)
  simp only [phaseVectorPotential_fst, phaseVectorPotential_snd]
  have h1 : (-w.im / (w.re ^ 2 + w.im ^ 2)) ^ 2 + (w.re / (w.re ^ 2 + w.im ^ 2)) ^ 2 =
      (w.re ^ 2 + w.im ^ 2)⁻¹ := by
    field_simp [hden]
    ring
  rw [h1, hnorm_sq, inv_pow]

private lemma phaseOneForm_eval (w v : ℂ) :
    (phaseOneForm w : ℂ [⋀^Fin 1]→L[ℝ] ℝ) (fun _ ↦ v) =
      (-w.im * v.re + w.re * v.im) / (w.re ^ 2 + w.im ^ 2) := by
  have h : (fun _ : Fin 1 ↦ v) = ![v] := by ext i; fin_cases i; rfl
  change phaseOneForm w (fun _ : Fin 1 ↦ v) = _
  rw [h]
  erw [phaseOneForm_apply]

/-- Identification of the underlying continuous linear functional of `phaseOneForm w` with the
linear combination of coordinate projections weighted by `phaseVectorPotential w`. -/
theorem phaseOneForm_symm_eq (w : ℂ) :
    (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).symm (phaseOneForm w) =
      (phaseVectorPotential w).1 • Complex.reCLM +
        (phaseVectorPotential w).2 • Complex.imCLM := by
  ext v
  have h0 : ((ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).symm
      (phaseOneForm w)) v = (phaseOneForm w : ℂ [⋀^Fin 1]→L[ℝ] ℝ) (fun _ ↦ v) := by
    erw [ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply]
  rw [h0, phaseOneForm_eval]
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
    phaseVectorPotential_fst, phaseVectorPotential_snd]
  ring

private lemma hasFDerivAt_fun_div {g h : ℂ → ℝ} {g' h' : ℂ →L[ℝ] ℝ} {w : ℂ}
    (hg : HasFDerivAt g g' w) (hh : HasFDerivAt h h' w) (hw : h w ≠ 0) :
    HasFDerivAt (fun z ↦ g z / h z) ((h w)⁻¹ • g' - (g w / h w ^ 2) • h') w := by
  have hinv : HasFDerivAt (fun z ↦ (h z)⁻¹) (-(h w ^ 2)⁻¹ • h') w :=
    (hasDerivAt_inv hw).comp_hasFDerivAt w hh
  convert hg.fun_mul hinv using 1
  · ext z; exact div_eq_mul_inv (g z) (h z)
  · ext v
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    field_simp [hw]
    ring

private lemma hasFDerivAt_arctan_re_ne_zero {w : ℂ} (hw : w.re ≠ 0) :
    HasFDerivAt (fun z : ℂ ↦ Real.arctan (z.im / z.re))
      ((ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).symm (phaseOneForm w)) w := by
  have hquot : HasFDerivAt (fun z : ℂ ↦ z.im / z.re)
      ((w.re)⁻¹ • Complex.imCLM - (w.im / w.re ^ 2) • Complex.reCLM) w :=
    hasFDerivAt_fun_div Complex.imCLM.hasFDerivAt Complex.reCLM.hasFDerivAt hw
  have harctan : HasFDerivAt (fun z : ℂ ↦ Real.arctan (z.im / z.re))
      ((1 / (1 + (w.im / w.re) ^ 2)) •
        ((w.re)⁻¹ • Complex.imCLM - (w.im / w.re ^ 2) • Complex.reCLM)) w := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_arctan (w.im / w.re)).comp_hasFDerivAt w hquot
  have hden : w.re ^ 2 + w.im ^ 2 ≠ 0 := by positivity
  convert harctan using 1
  rw [phaseOneForm_symm_eq]
  ext v
  simp only [add_apply, smul_apply, sub_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    smul_eq_mul, phaseVectorPotential_fst, phaseVectorPotential_snd]
  field_simp [hw, hden]
  ring

private lemma hasFDerivAt_neg_arctan_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) :
    HasFDerivAt (fun z : ℂ ↦ -Real.arctan (z.re / z.im))
      ((ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).symm (phaseOneForm w)) w := by
  have hquot : HasFDerivAt (fun z : ℂ ↦ z.re / z.im)
      ((w.im)⁻¹ • Complex.reCLM - (w.re / w.im ^ 2) • Complex.imCLM) w :=
    hasFDerivAt_fun_div Complex.reCLM.hasFDerivAt Complex.imCLM.hasFDerivAt hw
  have harctan : HasFDerivAt (fun z : ℂ ↦ -Real.arctan (z.re / z.im))
      (-((1 / (1 + (w.re / w.im) ^ 2)) •
        ((w.im)⁻¹ • Complex.reCLM - (w.re / w.im ^ 2) • Complex.imCLM))) w := by
    simpa only [Function.comp_def] using
      ((Real.hasDerivAt_arctan (w.re / w.im)).comp_hasFDerivAt w hquot).fun_neg
  have hden : w.re ^ 2 + w.im ^ 2 ≠ 0 := by positivity
  convert harctan using 1
  rw [phaseOneForm_symm_eq]
  ext v
  simp only [add_apply, smul_apply, neg_apply, sub_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul, phaseVectorPotential_fst, phaseVectorPotential_snd]
  field_simp [hw, hden]
  ring

/-- Local exactness on the right half-plane $\{w \mid \mathrm{Re}\,w > 0\}$: the gradient of
$\arctan(\mathrm{Im}\,z / \mathrm{Re}\,z)$ matches `phaseOneForm`. -/
theorem hasFDerivAt_arctan_rightHalf {w : ℂ} (hw : 0 < w.re) :
    HasFDerivAt (fun z : ℂ ↦ Real.arctan (z.im / z.re))
      ((ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).symm (phaseOneForm w)) w :=
  hasFDerivAt_arctan_re_ne_zero hw.ne'

/-- Local exactness on the left half-plane $\{w \mid \mathrm{Re}\,w < 0\}$. -/
theorem hasFDerivAt_arctan_leftHalf {w : ℂ} (hw : w.re < 0) :
    HasFDerivAt (fun z : ℂ ↦ Real.arctan (z.im / z.re))
      ((ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).symm (phaseOneForm w)) w :=
  hasFDerivAt_arctan_re_ne_zero hw.ne

/-- Local exactness on the right half-plane $\{w \mid \mathrm{Re}\,w > 0\}$ for any branch
$\phi(z) = \arctan(\mathrm{Im}\,z / \mathrm{Re}\,z) +
  n\pi$ ($n \in \mathbb{Z}$, Sec. 2, line 65). -/
theorem hasFDerivAt_arctan_add_int_pi_rightHalf (n : ℤ) {w : ℂ} (hw : 0 < w.re) :
    HasFDerivAt (fun z : ℂ ↦ Real.arctan (z.im / z.re) + (n : ℝ) * Real.pi)
      ((ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).symm (phaseOneForm w)) w := by
  simpa using (hasFDerivAt_arctan_rightHalf hw).add_const ((n : ℝ) * Real.pi)

/-- Local exactness on the left half-plane $\{w \mid \mathrm{Re}\,w < 0\}$ for any branch
$\phi(z) = \arctan(\mathrm{Im}\,z / \mathrm{Re}\,z) +
  n\pi$ ($n \in \mathbb{Z}$, Sec. 2, line 65). -/
theorem hasFDerivAt_arctan_add_int_pi_leftHalf (n : ℤ) {w : ℂ} (hw : w.re < 0) :
    HasFDerivAt (fun z : ℂ ↦ Real.arctan (z.im / z.re) + (n : ℝ) * Real.pi)
      ((ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).symm (phaseOneForm w)) w := by
  simpa using (hasFDerivAt_arctan_leftHalf hw).add_const ((n : ℝ) * Real.pi)

/-- Local exactness on the upper half-plane $\{w \mid \mathrm{Im}\,w > 0\}$ via
$-\arctan(\mathrm{Re}\,z / \mathrm{Im}\,z)$. -/
theorem hasFDerivAt_neg_arctan_upperHalf {w : ℂ} (hw : 0 < w.im) :
    HasFDerivAt (fun z : ℂ ↦ -Real.arctan (z.re / z.im))
      ((ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).symm (phaseOneForm w)) w :=
  hasFDerivAt_neg_arctan_im_ne_zero hw.ne'

/-- Local exactness on the lower half-plane $\{w \mid \mathrm{Im}\,w < 0\}$ via
$-\arctan(\mathrm{Re}\,z / \mathrm{Im}\,z)$. -/
theorem hasFDerivAt_neg_arctan_lowerHalf {w : ℂ} (hw : w.im < 0) :
    HasFDerivAt (fun z : ℂ ↦ -Real.arctan (z.re / z.im))
      ((ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).symm (phaseOneForm w)) w :=
  hasFDerivAt_neg_arctan_im_ne_zero hw.ne

private lemma phaseOneForm_eq_phaseForm :
    (fun z : ℂ ↦ (phaseOneForm z : ℂ [⋀^Fin 1]→L[ℝ] ℝ)) = TauCeti.phaseForm (fun z : ℂ ↦ z) := by
  funext w
  refine ContinuousAlternatingMap.ext fun (v : Fin 1 → ℂ) ↦ ?_
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  have hL : (phaseOneForm w : ℂ [⋀^Fin 1]→L[ℝ] ℝ) v =
      (-w.im * (v 0).re + w.re * (v 0).im) / (w.re ^ 2 + w.im ^ 2) := by
    rw [hv]
    exact phaseOneForm_apply w (v 0)
  have hR : TauCeti.phaseForm (fun z : ℂ ↦ z) w v = (w⁻¹ * v 0).im := by
    simp only [TauCeti.phaseForm_apply, fderiv_fun_id, ContinuousLinearMap.id_apply]
  have hmid :
      (-w.im * (v 0).re + w.re * (v 0).im) / (w.re ^ 2 + w.im ^ 2) = (w⁻¹ * v 0).im := by
    rw [Complex.inv_def, Complex.mul_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
    ring
  exact (hL.trans hmid).trans hR.symm

/-- `phaseOneForm` is Fréchet differentiable at every $w \neq 0$. -/
theorem differentiableAt_phaseOneForm {w : ℂ} (hw : w ≠ 0) :
    DifferentiableAt (F := ℂ [⋀^Fin 1]→L[ℝ] ℝ) ℝ (fun z : ℂ ↦ phaseOneForm z) w := by
  let f : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ := fun z ↦ phaseOneForm z
  have h : DifferentiableAt ℝ f w := by
    rw [show f = TauCeti.phaseForm (fun z : ℂ ↦ z) from phaseOneForm_eq_phaseForm]
    exact (TauCeti.contDiffAt_phaseForm (n := 1) (contDiff_id.contDiffAt (n := 2)) hw
      le_rfl).differentiableAt one_ne_zero
  exact h

/-- Away from $0$, `phaseOneForm` is closed: `extDeriv phaseOneForm w = 0` for all $w \neq 0$. -/
theorem phaseOneForm_closed_away_from_zero {w : ℂ} (hw : w ≠ 0) :
    extDeriv phaseOneForm w = 0 := by
  let f : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ := fun z ↦ phaseOneForm z
  have h : extDeriv f w = 0 := by
    rw [show f = TauCeti.phaseForm (fun z : ℂ ↦ z) from phaseOneForm_eq_phaseForm]
    exact TauCeti.extDeriv_phaseForm contDiff_id.contDiffAt hw
  exact h

/-- The 2D curl evaluation `extDeriv phaseOneForm w ![1, Complex.I]` vanishes for all $w \neq 0$.
-/
theorem phaseOneForm_closed_curl {w : ℂ} (hw : w ≠ 0) :
    extDeriv phaseOneForm w ![1, Complex.I] = 0 := by
  rw [phaseOneForm_closed_away_from_zero hw]
  rfl

/-- Explicit planar 2D curl identity $\partial_u A_2(w) - \partial_v A_1(w) = 0$ for
$w \neq 0$. -/
theorem phaseVectorPotential_curl_eq_zero {w : ℂ} (hw : w ≠ 0) :
    fderiv ℝ (fun z ↦ (phaseVectorPotential z).2) w 1 -
      fderiv ℝ (fun z ↦ (phaseVectorPotential z).1) w Complex.I = 0 := by
  have hden : w.re ^ 2 + w.im ^ 2 ≠ 0 := normSq_ne_zero_of_ne_zero hw
  have hD : HasFDerivAt (fun z : ℂ ↦ z.re ^ 2 + z.im ^ 2)
      ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM) w := by
    have ha : HasFDerivAt (fun z : ℂ ↦ z.re ^ 2) ((2 * w.re) • Complex.reCLM) w := by
      simpa [pow_one, mul_assoc] using (Complex.reCLM.hasFDerivAt.pow 2)
    have hb : HasFDerivAt (fun z : ℂ ↦ z.im ^ 2) ((2 * w.im) • Complex.imCLM) w := by
      simpa [pow_one, mul_assoc] using (Complex.imCLM.hasFDerivAt.pow 2)
    exact ha.add hb
  have h2 : (fun z : ℂ ↦ (phaseVectorPotential z).2) =
      fun z : ℂ ↦ Complex.reCLM z / (z.re ^ 2 + z.im ^ 2) :=
    funext fun z ↦ phaseVectorPotential_snd z
  have h1 : (fun z : ℂ ↦ (phaseVectorPotential z).1) =
      fun z : ℂ ↦ -Complex.imCLM z / (z.re ^ 2 + z.im ^ 2) :=
    funext fun z ↦ phaseVectorPotential_fst z
  rw [h2, h1, (hasFDerivAt_fun_div Complex.reCLM.hasFDerivAt hD hden).fderiv,
    (hasFDerivAt_fun_div Complex.imCLM.hasFDerivAt.fun_neg hD hden).fderiv]
  simp only [sub_apply, add_apply, smul_apply, neg_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul]
  field_simp [hden]
  ring

/-! ### 2. Path Integrals, Winding Numbers, and $2m\pi$ Quantization -/

/-- Pointwise evaluation of `phaseOneForm` as the imaginary part of $w^{-1} v$. -/
theorem phaseOneForm_eq_im_inv_mul (w v : ℂ) :
    phaseOneForm w ![v] = (w⁻¹ * v).im := by
  erw [phaseOneForm_apply]
  rw [Complex.inv_def, Complex.mul_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
  ring

private lemma phaseOneForm_apply_fun_eq_im (w v : ℂ) :
    phaseOneForm w (fun _ ↦ v) = (w⁻¹ * v).im := by
  rw [show phaseOneForm w (fun _ ↦ v) = (phaseOneForm w : ℂ [⋀^Fin 1]→L[ℝ] ℝ) (fun _ ↦ v)
    from rfl, phaseOneForm_eval, Complex.inv_def, Complex.mul_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.normSq_apply]
  ring

private lemma pathIntegral_phaseOneForm_eq_im_integral_aux {γ : ℝ → ℂ} {a b : ℝ}
    (hf_int : IntervalIntegrable (fun t ↦ (γ t)⁻¹ * deriv γ t) MeasureTheory.volume a b) :
    TauCeti.pathIntegral phaseOneForm γ a b = (∫ t in a..b, (γ t)⁻¹ * deriv γ t).im := by
  rw [TauCeti.pathIntegral_def]
  have hcongr : ∫ t in a..b, phaseOneForm (γ t) (fun _ ↦ Manifold.curveVelocity 𝓘(ℝ, ℂ) γ t) =
      ∫ t in a..b, Complex.imCLM ((γ t)⁻¹ * deriv γ t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [TauCeti.Manifold.curveVelocity_eq_deriv, phaseOneForm_apply_fun_eq_im]
    rfl
  rw [hcongr]
  exact Complex.imCLM.intervalIntegral_comp_comm hf_int

/-- For a curve $\gamma$ on $[a, b]$ avoiding $0$ with integrable derivative, the path integral of
`phaseOneForm` equals the imaginary part of the logarithmic integral
$\int_a^b \gamma(t)^{-1} \gamma'(t)\,dt$. -/
theorem pathIntegral_phaseOneForm_eq_im_integral {γ : ℝ → ℂ} {a b : ℝ}
    (hcont : ContinuousOn γ (Set.uIcc a b)) (havoid : ∀ t ∈ Set.uIcc a b, γ t ≠ 0)
    (hderiv : IntervalIntegrable (deriv γ) MeasureTheory.volume a b) :
    TauCeti.pathIntegral phaseOneForm γ a b = (∫ t in a..b, (γ t)⁻¹ * deriv γ t).im := by
  have hf_int : IntervalIntegrable (fun t ↦ (γ t)⁻¹ * deriv γ t) MeasureTheory.volume a b := by
    simpa only [sub_zero] using
      TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hcont havoid hderiv
  exact pathIntegral_phaseOneForm_eq_im_integral_aux hf_int

/-- Along any curve avoiding $0$ on $[a, b]$ with integrable logarithmic derivative, the path
integral of `phaseOneForm` equals $2\pi\,\mathrm{Re}\,n_0(\gamma)$. -/
theorem pathIntegral_phaseOneForm_eq_two_pi_mul_windingNumber {γ : ℝ → ℂ} {a b : ℝ}
    (hcont : ContinuousOn γ (Set.uIcc a b)) (havoid : ∀ t ∈ Set.uIcc a b, γ t ≠ 0)
    (hf_int : IntervalIntegrable (fun t ↦ (γ t)⁻¹ * deriv γ t) MeasureTheory.volume a b) :
    TauCeti.pathIntegral phaseOneForm γ a b =
      2 * Real.pi * (TauCeti.Contour.windingNumber γ a b 0).re := by
  have hw := TauCeti.Contour.windingNumber_eq_integral_of_avoidance (z₀ := 0) hcont havoid
    (by simpa only [sub_zero] using hf_int)
  simp only [sub_zero] at hw
  have hmul : (2 * (Real.pi : ℂ) * Complex.I) * TauCeti.Contour.windingNumber γ a b 0 =
      ∫ t in a..b, (γ t)⁻¹ * deriv γ t := by
    rw [hw, ← mul_assoc, mul_inv_cancel₀ Complex.two_pi_I_ne_zero, one_mul]
  rw [pathIntegral_phaseOneForm_eq_im_integral_aux hf_int, ← hmul]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- Any closed absolutely continuous curve avoiding $0$ has `phaseOneForm` path integral equal to
$2 m \pi$ for an integer $m \in \mathbb{Z}$. -/
theorem pathIntegral_phaseOneForm_closed_quantized {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (havoid : ∀ t ∈ Set.uIcc a b, γ t ≠ 0) :
    ∃ m : ℤ, TauCeti.pathIntegral phaseOneForm γ a b = 2 * Real.pi * (m : ℝ) := by
  have hz : (0 : ℂ) ∉ γ '' Set.uIcc a b := by
    rintro ⟨t, ht, ht0⟩
    exact havoid t ht ht0
  obtain ⟨m, hm⟩ := hγ.exists_int_windingNumber hclosed hz
  have hf_int : IntervalIntegrable (fun t ↦ (γ t)⁻¹ * deriv γ t) MeasureTheory.volume a b := by
    simpa only [sub_zero] using hγ.intervalIntegrable_inv_sub_mul_deriv hz
  refine ⟨m, ?_⟩
  rw [pathIntegral_phaseOneForm_eq_two_pi_mul_windingNumber hγ.continuousOn havoid hf_int, hm]
  simp

/-- Counterclockwise circle enclosing the origin $0$ yields phase integral $2\pi$. -/
theorem pathIntegral_phaseOneForm_circle_enclosing {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hc : dist 0 c < r) :
    TauCeti.pathIntegral phaseOneForm (circleMap c r) 0 (2 * Real.pi) = 2 * Real.pi := by
  have havoid : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), circleMap c r t ≠ 0 := by
    intro t _ heq
    have hdist : dist (circleMap c r t) c = r := by
      simp [circleMap, dist_eq_norm, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]
    rw [heq] at hdist
    linarith
  have hcont : ContinuousOn (circleMap c r) (Set.uIcc 0 (2 * Real.pi)) :=
    (continuous_circleMap c r).continuousOn
  have hf_int : IntervalIntegrable (fun t ↦ (circleMap c r t)⁻¹ * deriv (circleMap c r) t)
      MeasureTheory.volume 0 (2 * Real.pi) := by
    simpa only [sub_zero] using TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hcont havoid
      ((Complex.continuous_deriv_circleMap c r).intervalIntegrable 0 (2 * Real.pi))
  rw [pathIntegral_phaseOneForm_eq_two_pi_mul_windingNumber hcont havoid hf_int,
    TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt hc]
  simp

/-- Circle strictly outside the origin $0$ yields phase integral $0$. -/
theorem pathIntegral_phaseOneForm_circle_outside {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hc : r < dist 0 c) :
    TauCeti.pathIntegral phaseOneForm (circleMap c r) 0 (2 * Real.pi) = 0 := by
  have havoid : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), circleMap c r t ≠ 0 := by
    intro t _ heq
    have hmem : (0 : ℂ) ∈ Metric.closedBall c r := by
      rw [← heq]
      exact circleMap_mem_closedBall c hr t
    exact absurd (Metric.mem_closedBall.mp hmem) (not_le.mpr hc)
  have hcont : ContinuousOn (circleMap c r) (Set.uIcc 0 (2 * Real.pi)) :=
    (continuous_circleMap c r).continuousOn
  have hf_int : IntervalIntegrable (fun t ↦ (circleMap c r t)⁻¹ * deriv (circleMap c r) t)
      MeasureTheory.volume 0 (2 * Real.pi) := by
    simpa only [sub_zero] using TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hcont havoid
      ((Complex.continuous_deriv_circleMap c r).intervalIntegrable 0 (2 * Real.pi))
  rw [pathIntegral_phaseOneForm_eq_two_pi_mul_windingNumber hcont havoid hf_int,
    TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist hr hc]
  simp

/-- Clockwise traversal of a circle enclosing the origin yields $-2\pi$. -/
theorem pathIntegral_phaseOneForm_circle_reversed {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hc : dist 0 c < r) :
    TauCeti.pathIntegral phaseOneForm (fun θ ↦ circleMap c r (2 * Real.pi - θ)) 0 (2 * Real.pi) =
      -(2 * Real.pi) := by
  have havoid : ∀ θ : ℝ, circleMap c r θ ≠ 0 :=
    fun θ ↦ circleMap_ne_mem_ball (Metric.mem_ball.mpr hc) θ
  have hderiv_rev : ∀ θ : ℝ,
      deriv (fun t ↦ circleMap c r (2 * Real.pi - t)) θ =
        -deriv (circleMap c r) (2 * Real.pi - θ) := by
    intro θ
    have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi - t) (-1) θ := by
      simpa using (hasDerivAt_const θ (2 * Real.pi)).fun_sub (hasDerivAt_id θ)
    have hd2 : HasDerivAt (circleMap c r) (deriv (circleMap c r) (2 * Real.pi - θ))
        (2 * Real.pi - θ) := (differentiable_circleMap c r _).hasDerivAt
    simpa [Function.comp_def] using (hd2.scomp θ hd1).deriv
  have hcont_rev : ContinuousOn (fun θ ↦ circleMap c r (2 * Real.pi - θ))
      (Set.uIcc 0 (2 * Real.pi)) :=
    ((continuous_circleMap c r).comp (by fun_prop)).continuousOn
  have hd_cont : Continuous (fun θ ↦ deriv (fun t ↦ circleMap c r (2 * Real.pi - t)) θ) := by
    have hfun : (fun θ ↦ deriv (fun t ↦ circleMap c r (2 * Real.pi - t)) θ) =
        fun θ ↦ -deriv (circleMap c r) (2 * Real.pi - θ) := funext hderiv_rev
    rw [hfun]
    exact ((Complex.continuous_deriv_circleMap c r).comp (by fun_prop)).neg
  rw [pathIntegral_phaseOneForm_eq_im_integral hcont_rev (fun θ _ ↦ havoid (2 * Real.pi - θ))
    (hd_cont.intervalIntegrable 0 (2 * Real.pi))]
  have hsub : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (circleMap c r (2 * Real.pi - θ))⁻¹ * deriv (fun t ↦ circleMap c r (2 * Real.pi - t)) θ =
      -∫ θ in (0 : ℝ)..(2 * Real.pi),
        (circleMap c r θ)⁻¹ * deriv (circleMap c r) θ := by
    have hcongr : (fun θ ↦ (circleMap c r (2 * Real.pi - θ))⁻¹ *
          deriv (fun t ↦ circleMap c r (2 * Real.pi - t)) θ) =
        fun θ ↦ -((circleMap c r (2 * Real.pi - θ))⁻¹ *
          deriv (circleMap c r) (2 * Real.pi - θ)) := by
      ext θ; rw [hderiv_rev, mul_neg]
    rw [hcongr, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left
        (f := fun θ ↦ (circleMap c r θ)⁻¹ * deriv (circleMap c r) θ) (2 * Real.pi)]
    simp
  rw [hsub, Complex.neg_im, ← pathIntegral_phaseOneForm_eq_im_integral
    (continuous_circleMap c r).continuousOn (fun θ _ ↦ havoid θ)
    ((Complex.continuous_deriv_circleMap c r).intervalIntegrable 0 (2 * Real.pi)),
    pathIntegral_phaseOneForm_circle_enclosing hr hc]

/-- Topological charge multiplication under $\psi(\theta) = (r e^{i\theta})^m$: the phase
integral equals $2 m \pi$. -/
theorem pathIntegral_phaseOneForm_pow_circle {r : ℝ} (hr : 0 < r) (m : ℕ) :
    TauCeti.pathIntegral phaseOneForm (fun θ ↦ (circleMap 0 r θ) ^ m) 0 (2 * Real.pi) =
      2 * Real.pi * (m : ℝ) := by
  let γ : ℝ → ℂ := fun θ ↦ (circleMap 0 r θ) ^ m
  have havoid : ∀ θ : ℝ, γ θ ≠ 0 :=
    fun θ ↦ pow_ne_zero m (circleMap_ne_center hr.ne')
  have hderiv : ∀ θ : ℝ, deriv γ θ = (m : ℂ) * γ θ * Complex.I := by
    intro θ
    have hd : HasDerivAt γ ((m : ℂ) * (circleMap 0 r θ) ^ (m - 1) *
        (circleMap 0 r θ * Complex.I)) θ :=
      (hasDerivAt_circleMap 0 r θ).fun_pow m
    rw [hd.deriv]
    cases m with
    | zero => simp [γ]
    | succ k =>
      simp only [Nat.add_sub_cancel, γ, pow_succ]
      ring
  have hcont : ContinuousOn γ (Set.uIcc 0 (2 * Real.pi)) :=
    ((continuous_circleMap 0 r).pow m).continuousOn
  have hd_cont : Continuous (fun θ ↦ deriv γ θ) := by
    have hfun : (fun θ ↦ deriv γ θ) = fun θ ↦ (m : ℂ) * γ θ * Complex.I := funext hderiv
    rw [hfun]
    exact (continuous_const.mul ((continuous_circleMap 0 r).pow m)).mul continuous_const
  rw [pathIntegral_phaseOneForm_eq_im_integral hcont (fun θ _ ↦ havoid θ)
    (hd_cont.intervalIntegrable 0 (2 * Real.pi))]
  have hintegrand : (fun θ ↦ (γ θ)⁻¹ * deriv γ θ) = fun _ ↦ (m : ℂ) * Complex.I := by
    ext θ
    rw [hderiv θ]
    have hne : γ θ ≠ 0 := havoid θ
    field_simp [hne]
  rw [hintegrand, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.natCast_re, Complex.natCast_im]
  ring

/-- Topological charge multiplication under $\psi(\theta) = (r e^{i\theta})^m$ for any
integer $m \in \mathbb{Z}$: the phase integral equals $2 m \pi$. -/
theorem pathIntegral_phaseOneForm_zpow_circle {r : ℝ} (hr : 0 < r) (m : ℤ) :
    TauCeti.pathIntegral phaseOneForm (fun θ ↦ (circleMap 0 r θ) ^ m) 0 (2 * Real.pi) =
      2 * Real.pi * (m : ℝ) := by
  let γ : ℝ → ℂ := fun θ ↦ (circleMap 0 r θ) ^ m
  have havoid : ∀ θ : ℝ, γ θ ≠ 0 :=
    fun θ ↦ zpow_ne_zero m (circleMap_ne_center hr.ne')
  have hderiv : ∀ θ : ℝ, deriv γ θ = (m : ℂ) * γ θ * Complex.I := by
    intro θ
    have hne : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr.ne'
    have hd : HasDerivAt γ
        ((m : ℂ) * (circleMap 0 r θ) ^ (m - 1) * (circleMap 0 r θ * Complex.I)) θ :=
      (hasDerivAt_zpow m (circleMap 0 r θ) (Or.inl hne)).comp θ (hasDerivAt_circleMap 0 r θ)
    rw [hd.deriv]
    have hpow : (circleMap 0 r θ) ^ (m - 1) * circleMap 0 r θ = γ θ := by
      dsimp only [γ]
      simpa [sub_add_cancel] using (zpow_add₀ hne (m - 1) 1).symm
    calc
      (m : ℂ) * (circleMap 0 r θ) ^ (m - 1) * (circleMap 0 r θ * Complex.I)
        = (m : ℂ) * ((circleMap 0 r θ) ^ (m - 1) * circleMap 0 r θ) * Complex.I := by ring
      _ = (m : ℂ) * γ θ * Complex.I := by rw [hpow]
  have hcont_γ : Continuous γ :=
    (continuous_circleMap 0 r).zpow₀ m fun θ ↦ Or.inl (circleMap_ne_center hr.ne')
  have hd_cont : Continuous (fun θ ↦ deriv γ θ) := by
    have hfun : (fun θ ↦ deriv γ θ) = fun θ ↦ (m : ℂ) * γ θ * Complex.I := funext hderiv
    rw [hfun]
    exact (continuous_const.mul hcont_γ).mul continuous_const
  rw [pathIntegral_phaseOneForm_eq_im_integral hcont_γ.continuousOn (fun θ _ ↦ havoid θ)
    (hd_cont.intervalIntegrable 0 (2 * Real.pi))]
  have hintegrand : (fun θ ↦ (γ θ)⁻¹ * deriv γ θ) = fun _ ↦ (m : ℂ) * Complex.I := by
    ext θ
    rw [hderiv θ]
    have hne : γ θ ≠ 0 := havoid θ
    field_simp [hne]
  rw [hintegrand, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.intCast_re, Complex.intCast_im]
  ring

/-- Pullback of `phaseOneForm` along a complex wavefunction $\psi : \mathbb{R}^3 \to \mathbb{C}$. -/
def pullbackPhaseOneForm (ψ : ParamVec → ℂ) : RoughForm 𝓘(ℝ, ParamVec) ParamVec ℝ 1 := fun R ↦
  ContinuousAlternatingMap.ofSubsingleton ℝ ParamVec ℝ (0 : Fin 1)
    (((ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).symm
      (phaseOneForm (ψ R))).comp (fderiv ℝ ψ R))

lemma pullbackPhaseOneForm_def (ψ : ParamVec → ℂ) :
    pullbackPhaseOneForm ψ = fun R ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ ParamVec ℝ (0 : Fin 1)
        (((ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).symm
          (phaseOneForm (ψ R))).comp (fderiv ℝ ψ R)) := (rfl)

@[simp, grind =] lemma pullbackPhaseOneForm_apply (ψ : ParamVec → ℂ) (R v : ParamVec) :
    pullbackPhaseOneForm ψ R ![v] = phaseOneForm (ψ R) ![fderiv ℝ ψ R v] := by
  rw [pullbackPhaseOneForm_def]
  dsimp only
  erw [ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero,
    ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply]
  congr 1
  ext i
  fin_cases i
  rfl

private lemma pullbackPhaseOneForm_single (ψ : ParamVec → ℂ) (R v : ParamVec) :
    pullbackPhaseOneForm ψ R (fun _ ↦ v) = phaseOneForm (ψ R) (fun _ ↦ fderiv ℝ ψ R v) := by
  have hv : (fun _ : Fin 1 ↦ (v : TangentSpace 𝓘(ℝ, ParamVec) R)) = ![v] := by
    ext i; fin_cases i; rfl
  have hfv : (fun _ : Fin 1 ↦ (fderiv ℝ ψ R v : TangentSpace 𝓘(ℝ, ℂ) (ψ R))) =
      ![fderiv ℝ ψ R v] := by
    ext i; fin_cases i; rfl
  change (pullbackPhaseOneForm ψ R : ParamVec [⋀^Fin 1]→L[ℝ] ℝ) (fun _ ↦ v) =
    (phaseOneForm (ψ R) : ℂ [⋀^Fin 1]→L[ℝ] ℝ) (fun _ ↦ fderiv ℝ ψ R v)
  rw [hv, hfv]
  erw [pullbackPhaseOneForm_apply]
  rfl

private lemma pullbackPhaseOneForm_eq_phaseForm (ψ : ParamVec → ℂ) :
    (fun R ↦ (pullbackPhaseOneForm ψ R : ParamVec [⋀^Fin 1]→L[ℝ] ℝ)) =
      TauCeti.phaseForm ψ := by
  funext R
  refine ContinuousAlternatingMap.ext fun (v : Fin 1 → ParamVec) ↦ ?_
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  change (pullbackPhaseOneForm ψ R : ParamVec [⋀^Fin 1]→L[ℝ] ℝ) v = TauCeti.phaseForm ψ R v
  rw [hv]
  erw [pullbackPhaseOneForm_apply]
  rw [phaseOneForm_eq_im_inv_mul, TauCeti.phaseForm_apply]
  rfl

/-- Chain-rule reduction of the path integral of `pullbackPhaseOneForm ψ` along $\gamma$ to the
path integral of `phaseOneForm` along $\psi \circ \gamma$. -/
theorem pathIntegral_pullbackPhaseOneForm_eq {ψ : ParamVec → ℂ} {γ : ℝ → ParamVec} {a b : ℝ}
    (hγ : ∀ t ∈ Set.uIoo a b, DifferentiableAt ℝ γ t)
    (hψ : ∀ t ∈ Set.uIoo a b, DifferentiableAt ℝ ψ (γ t)) :
    TauCeti.pathIntegral (pullbackPhaseOneForm ψ) γ a b =
      TauCeti.pathIntegral phaseOneForm (ψ ∘ γ) a b := by
  rw [TauCeti.pathIntegral_def, TauCeti.pathIntegral_def]
  refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
  have hd : HasDerivAt (ψ ∘ γ) (fderiv ℝ ψ (γ t) (deriv γ t)) t :=
    (hψ t ht).hasFDerivAt.comp_hasDerivAt t (hγ t ht).hasDerivAt
  rw [TauCeti.Manifold.curveVelocity_eq_deriv, TauCeti.Manifold.curveVelocity_eq_deriv,
    pullbackPhaseOneForm_single, hd.deriv]
  rfl

/-- Quantization of closed-loop integrals of `pullbackPhaseOneForm ψ` away from the nodal locus
$\psi^{-1}(\{0\})$ (Sec. 2, line 70): any closed loop $\gamma$ with $\gamma(a) = \gamma(b)$
avoiding $\psi^{-1}(\{0\})$ such that $\psi \circ \gamma$ is absolutely continuous has
path integral $2 m \pi$ for some $m \in \mathbb{Z}$. -/
theorem pathIntegral_pullbackPhaseOneForm_closed_quantized {ψ : ParamVec → ℂ}
    {γ : ℝ → ParamVec} {a b : ℝ}
    (hγ : ∀ t ∈ Set.uIoo a b, DifferentiableAt ℝ γ t)
    (hψ : ∀ t ∈ Set.uIoo a b, DifferentiableAt ℝ ψ (γ t))
    (hac : AbsolutelyContinuousOnInterval (ψ ∘ γ) a b) (hclosed : γ a = γ b)
    (havoid : ∀ t ∈ Set.uIcc a b, γ t ∉ ψ ⁻¹' {0}) :
    ∃ m : ℤ, TauCeti.pathIntegral (pullbackPhaseOneForm ψ) γ a b = 2 * Real.pi * (m : ℝ) := by
  rw [pathIntegral_pullbackPhaseOneForm_eq hγ hψ]
  exact pathIntegral_phaseOneForm_closed_quantized hac (congr_arg ψ hclosed) havoid

private lemma phasePullbackField_inner (ψ : ParamVec → ℂ) (R v : ParamVec) :
    ⟪(WithLp.toLp 2 fun k ↦
        (phaseOneForm (ψ R) ![fderiv ℝ ψ R (EuclideanSpace.single k 1)] : ℝ) : ParamVec), v⟫_ℝ =
      pullbackPhaseOneForm ψ R ![v] := by
  have hv_sum : v = ∑ k : Fin 3, v k • EuclideanSpace.single k (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  let L : ParamVec →L[ℝ] ℝ :=
    ((ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).symm
      (phaseOneForm (ψ R))).comp (fderiv ℝ ψ R)
  have hL : ∀ w : ParamVec,
      L w = (phaseOneForm (ψ R) ![fderiv ℝ ψ R w] : ℝ) := fun w ↦ by
    change ((ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).symm
      (phaseOneForm (ψ R))) (fderiv ℝ ψ R w) = _
    erw [ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply]
    congr 1; ext i; fin_cases i; rfl
  erw [pullbackPhaseOneForm_apply]
  rw [← hL v]
  conv_rhs => rw [hv_sum, map_sum]
  simp_rw [map_smul, smul_eq_mul, hL]
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]

private lemma contDiffAt_phasePullbackField {ψ : ParamVec → ℂ} {R : ParamVec}
    (hψ : ContDiffAt ℝ 2 ψ R) (hψ0 : ψ R ≠ 0) :
    ContDiffAt ℝ 1 (fun x ↦ (WithLp.toLp 2 fun k : Fin 3 ↦
      (phaseOneForm (ψ x) ![fderiv ℝ ψ x (EuclideanSpace.single k 1)] : ℝ) : ParamVec)) R := by
  have hinv : ContDiffAt ℝ 1 (fun x ↦ (ψ x)⁻¹) R :=
    (hψ.of_le one_le_two).inv hψ0
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ ψ) R :=
    hψ.fderiv_right (m := 1) le_rfl
  have hcoord : ∀ k : Fin 3, ContDiffAt ℝ 1 (fun x ↦
      (phaseOneForm (ψ x) ![fderiv ℝ ψ x (EuclideanSpace.single k 1)] : ℝ)) R := by
    intro k
    have heq : (fun x ↦ (phaseOneForm (ψ x) ![fderiv ℝ ψ x (EuclideanSpace.single k 1)] : ℝ)) =
        fun x ↦ ((ψ x)⁻¹ * fderiv ℝ ψ x (EuclideanSpace.single k 1)).im := by
      ext x; exact phaseOneForm_eq_im_inv_mul (ψ x) _
    rw [heq]
    have hmul : ContDiffAt ℝ 1 (fun x ↦ (ψ x)⁻¹ * fderiv ℝ ψ x (EuclideanSpace.single k 1)) R :=
      hinv.mul (hfd.clm_apply contDiffAt_const)
    exact Complex.imCLM.contDiff.contDiffAt.comp R hmul
  have heq_vec : (fun x ↦ (WithLp.toLp 2 fun k : Fin 3 ↦
        (phaseOneForm (ψ x) ![fderiv ℝ ψ x (EuclideanSpace.single k 1)] : ℝ) : ParamVec)) =
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm ∘
        fun x k ↦ (phaseOneForm (ψ x) ![fderiv ℝ ψ x (EuclideanSpace.single k 1)] : ℝ) := rfl
  rw [heq_vec]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.contDiffAt.comp R
    (contDiffAt_pi.mpr fun k ↦ hcoord k)

/-- Vanishing of the 3D curl of the phase-pullback vector field wherever $\psi$ is $C^2$ and
$\psi(\mathbf{R}) \ne 0$. -/
theorem curl3D_phasePullbackField_eq_zero {ψ : ParamVec → ℂ} {R : ParamVec}
    (hψ : ContDiffAt ℝ 2 ψ R) (hψ0 : ψ R ≠ 0) :
    VectorCalculus3D.curl3D (fun x ↦ (WithLp.toLp 2 fun k ↦
      (phaseOneForm (ψ x) ![fderiv ℝ ψ x (EuclideanSpace.single k 1)] : ℝ) : ParamVec)) R = 0 := by
  let ω : ParamVec → ParamVec [⋀^Fin 1]→L[ℝ] ℝ := fun x ↦ pullbackPhaseOneForm ψ x
  have hω_eq : ω = TauCeti.phaseForm ψ := pullbackPhaseOneForm_eq_phaseForm ψ
  have hω_diff : DifferentiableAt ℝ ω R := by
    rw [hω_eq]
    exact (TauCeti.contDiffAt_phaseForm (n := 1) hψ hψ0 le_rfl).differentiableAt one_ne_zero
  have hext : extDeriv ω R = 0 := by
    rw [hω_eq]
    exact TauCeti.extDeriv_phaseForm hψ hψ0
  have hpair : ∀ i j : Fin 3,
      VectorCalculus3D.partialDeriv3D i (fun y ↦
        (phaseOneForm (ψ y) ![fderiv ℝ ψ y (EuclideanSpace.single j 1)] : ℝ)) R -
      VectorCalculus3D.partialDeriv3D j (fun y ↦
        (phaseOneForm (ψ y) ![fderiv ℝ ψ y (EuclideanSpace.single i 1)] : ℝ)) R = 0 := by
    intro i j
    have h0 := congr_arg (fun α : ParamVec [⋀^Fin 2]→L[ℝ] ℝ ↦
      α ![VectorCalculus3D.basisVec3D i, VectorCalculus3D.basisVec3D j]) hext
    rw [TauCeti.extDeriv_apply_pair_of_differentiableAt hω_diff] at h0
    have hfun : ∀ k : Fin 3, (fun y ↦ ω y fun _ ↦ VectorCalculus3D.basisVec3D k) =
        fun y ↦ (phaseOneForm (ψ y) ![fderiv ℝ ψ y (EuclideanSpace.single k 1)] : ℝ) := by
      intro k; ext y
      change pullbackPhaseOneForm ψ y (fun _ ↦ VectorCalculus3D.basisVec3D k) = _
      rw [pullbackPhaseOneForm_single, VectorCalculus3D.basisVec3D_def]
      congr 1; ext a; fin_cases a; rfl
    rw [hfun j, hfun i] at h0
    rw [VectorCalculus3D.partialDeriv3D_apply, VectorCalculus3D.partialDeriv3D_apply]
    exact h0
  ext m
  fin_cases m
  · simp only [Fin.zero_eta, PiLp.zero_apply]
    rw [VectorCalculus3D.curl3D_apply_zero]
    exact hpair 1 2
  · simp only [Fin.mk_one, PiLp.zero_apply]
    rw [VectorCalculus3D.curl3D_apply_one]
    exact hpair 2 0
  · simp only [Fin.reduceFinMk, PiLp.zero_apply]
    rw [VectorCalculus3D.curl3D_apply_two]
    exact hpair 0 1

/-- Homotopy invariance of the path integral of `pullbackPhaseOneForm ψ` (Sec. 2, line 70):
under any $C^2$ homotopy $\sigma : [a_1, b_1] \times [a_2, b_2] \to \mathbb{R}^3$ with fixed
endpoints and image disjoint from the nodal locus $\psi^{-1}(\{0\})$, the initial and terminal
path integrals agree. -/
theorem homotopy_pullbackPhaseOneForm_eq {ψ : ParamVec → ℂ} {σ : ℝ × ℝ → ParamVec}
    {a₁ a₂ b₁ b₂ : ℝ}
    (hψ : ∀ z ∈ Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂, ContDiffAt ℝ 2 ψ (σ z))
    (hσ : ∀ z ∈ Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂, ContDiffAt ℝ 2 σ z)
    (havoid : ∀ z ∈ Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂, σ z ∉ ψ ⁻¹' {0})
    (hside : ∀ t ∈ Set.uIcc a₂ b₂,
      fderiv ℝ σ (a₁, t) (0, 1) = 0 ∧ fderiv ℝ σ (b₁, t) (0, 1) = 0) :
    TauCeti.pathIntegral (pullbackPhaseOneForm ψ) (fun s ↦ σ (s, b₂)) a₁ b₁ =
      TauCeti.pathIntegral (pullbackPhaseOneForm ψ) (fun s ↦ σ (s, a₂)) a₁ b₁ := by
  let Aψ : ParamVec → ParamVec := fun R ↦ (WithLp.toLp 2 fun k ↦
    (phaseOneForm (ψ R) ![fderiv ℝ ψ R (EuclideanSpace.single k 1)] : ℝ) : ParamVec)
  have hreg : ∀ z ∈ Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂,
      ContDiffAt ℝ 1 Aψ (σ z) ∧ ContDiffAt ℝ 2 σ z :=
    fun z hz ↦ ⟨contDiffAt_phasePullbackField (hψ z hz) (havoid z hz), hσ z hz⟩
  have hstokes := Electromagnetism.integral_sub_integral_eq_flux_of_homotopy hreg hside
  have hrhs : (∫ s in a₁..b₁, ∫ t in a₂..b₂,
      ⟪VectorCalculus3D.curl3D Aψ (σ (s, t)),
        VectorCalculus3D.cross3D (fderiv ℝ σ (s, t) (0, 1))
          (fderiv ℝ σ (s, t) (1, 0))⟫_ℝ) = 0 := by
    have hcongr : (∫ s in a₁..b₁, ∫ t in a₂..b₂,
        ⟪VectorCalculus3D.curl3D Aψ (σ (s, t)),
          VectorCalculus3D.cross3D (fderiv ℝ σ (s, t) (0, 1))
            (fderiv ℝ σ (s, t) (1, 0))⟫_ℝ) =
        ∫ s in a₁..b₁, ∫ t in a₂..b₂, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦
        intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [curl3D_phasePullbackField_eq_zero (hψ (s, t) ⟨hs, ht⟩) (havoid (s, t) ⟨hs, ht⟩),
        inner_zero_left]
    rw [hcongr]
    simp only [intervalIntegral.integral_zero]
  have hpath : ∀ y ∈ Set.uIcc a₂ b₂,
      TauCeti.pathIntegral (pullbackPhaseOneForm ψ) (fun s ↦ σ (s, y)) a₁ b₁ =
        ∫ s in a₁..b₁, ⟪Aψ (σ (s, y)), fderiv ℝ (fun u ↦ σ (u, y)) s 1⟫_ℝ := by
    intro y hy
    rw [TauCeti.pathIntegral_def]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hvec : (fun _ : Fin 1 ↦ (Manifold.curveVelocity 𝓘(ℝ, ParamVec)
          (fun u ↦ σ (u, y)) s)) = ![deriv (fun u ↦ σ (u, y)) s] := by
      ext i; fin_cases i; exact TauCeti.Manifold.curveVelocity_eq_deriv
    change (pullbackPhaseOneForm ψ (σ (s, y)) : ParamVec [⋀^Fin 1]→L[ℝ] ℝ)
        (fun _ ↦ Manifold.curveVelocity 𝓘(ℝ, ParamVec) (fun u ↦ σ (u, y)) s) = _
    rw [hvec, fderiv_apply_one_eq_deriv]
    erw [← phasePullbackField_inner]
  rw [hpath b₂ Set.right_mem_uIcc, hpath a₂ Set.left_mem_uIcc]
  linarith

/-! ### 3. Monopole Flux, Dirac Quantization, and Spherical Cap Decomposition (Eq. (5)) -/

/-- Total magnetic flux $\iint_{S_a} \mathbf{B}_\mu(\mathbf{R}) \cdot d\mathbf{S}$ of the
monopole field over the sphere of radius $a$. -/
def sphericalFlux (μ a : ℝ) : ℝ :=
  Geometry.Sphere.sphericalSurfaceIntegral a fun θ φ ↦
    WithLp.ofLp (monopoleField μ (WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ))) ⬝ᵥ
      Geometry.Sphere.unitNormal θ φ

lemma sphericalFlux_def (μ a : ℝ) :
    sphericalFlux μ a =
      Geometry.Sphere.sphericalSurfaceIntegral a fun θ φ ↦
        WithLp.ofLp (monopoleField μ (WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ))) ⬝ᵥ
          Geometry.Sphere.unitNormal θ φ := (rfl)

private lemma norm_toLp_spherePoint {a : ℝ} (ha : 0 < a) (θ φ : ℝ) :
    ‖WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ)‖ = a := by
  have hsq : ‖WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ)‖ ^ 2 = a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial]
    have hdot : Geometry.Sphere.spherePoint a θ φ ⬝ᵥ Geometry.Sphere.spherePoint a θ φ = a ^ 2 :=
      Geometry.Sphere.spherePoint_dot_self a θ φ
    rw [← hdot, Matrix.vec3_dotProduct]
  nlinarith [norm_nonneg (WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ)), ha]

private lemma monopoleField_dot_unitNormal {μ a : ℝ} (ha : 0 < a) (θ φ : ℝ) :
    WithLp.ofLp (monopoleField μ (WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ))) ⬝ᵥ
      Geometry.Sphere.unitNormal θ φ = μ / a ^ 2 := by
  have hnorm : ‖WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ)‖ = a :=
    norm_toLp_spherePoint ha θ φ
  have hdot : (fun i : Fin 3 ↦
      monopoleField μ (WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ)) i) ⬝ᵥ
        Geometry.Sphere.unitNormal θ φ =
      (μ / a ^ 3 * a) * (Geometry.Sphere.unitNormal θ φ ⬝ᵥ Geometry.Sphere.unitNormal θ φ) := by
    rw [Matrix.vec3_dotProduct, Matrix.vec3_dotProduct]
    simp only [monopoleField_apply, hnorm]
    simp only [Geometry.Sphere.spherePoint_def, Pi.smul_apply, smul_eq_mul]
    ring
  change (fun i : Fin 3 ↦
      monopoleField μ (WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ)) i) ⬝ᵥ
        Geometry.Sphere.unitNormal θ φ = μ / a ^ 2
  rw [hdot, Geometry.Sphere.unitNormal_dot_self]
  field_simp [ha.ne']

/-- Total flux of `monopoleField μ` across a sphere of radius $a > 0$ equals $4 \pi \mu$. -/
theorem sphericalFlux_eq (μ : ℝ) {a : ℝ} (ha : 0 < a) :
    sphericalFlux μ a = 4 * Real.pi * μ := by
  rw [sphericalFlux_def]
  have hcongr :
      (fun θ φ ↦ WithLp.ofLp (monopoleField μ (WithLp.toLp 2
          (Geometry.Sphere.spherePoint a θ φ))) ⬝ᵥ Geometry.Sphere.unitNormal θ φ) =
        fun _ _ ↦ μ / a ^ 2 := by
    ext θ φ
    exact monopoleField_dot_unitNormal ha θ φ
  rw [hcongr, Geometry.Sphere.sphericalSurfaceIntegral_const]
  field_simp [ha.ne']

/-- Dirac quantization condition: if the total spherical flux is $2 m \pi$ ($m \in \mathbb{Z}$),
then the monopole charge is quantized as $\mu = m / 2$ (equivalently $2 \mu = m$). -/
theorem dirac_quantization_of_flux {μ a : ℝ} {m : ℤ} (ha : 0 < a)
    (hflux : sphericalFlux μ a = 2 * Real.pi * (m : ℝ)) :
    μ = (m : ℝ) / 2 ∧ 2 * μ = (m : ℝ) := by
  rw [sphericalFlux_eq μ ha] at hflux
  have h2mu : 2 * μ = (m : ℝ) := by
    apply mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0)
    linarith
  exact ⟨by linarith, h2mu⟩

/-- Magnetic flux of `monopoleField μ` through the upper spherical cap $Z \ge z$ on the unit
sphere, parameterized by latitude $\theta \in [\arcsin z, \pi / 2]$. -/
def sphericalCapUpperFlux (μ z : ℝ) : ℝ :=
  ∫ θ in (Real.arcsin z)..(Real.pi / 2),
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (WithLp.ofLp (monopoleField μ (WithLp.toLp 2 (Geometry.Sphere.unitNormal θ φ))) ⬝ᵥ
        Geometry.Sphere.unitNormal θ φ) * Real.cos θ

lemma sphericalCapUpperFlux_def (μ z : ℝ) :
    sphericalCapUpperFlux μ z =
      ∫ θ in (Real.arcsin z)..(Real.pi / 2),
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (WithLp.ofLp (monopoleField μ (WithLp.toLp 2 (Geometry.Sphere.unitNormal θ φ))) ⬝ᵥ
            Geometry.Sphere.unitNormal θ φ) * Real.cos θ := (rfl)

/-- Magnetic flux of `monopoleField μ` through the lower spherical cap $Z \le z$ on the unit
sphere, parameterized by latitude $\theta \in [-\pi / 2, \arcsin z]$. -/
def sphericalCapLowerFlux (μ z : ℝ) : ℝ :=
  ∫ θ in (-Real.pi / 2)..(Real.arcsin z),
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (WithLp.ofLp (monopoleField μ (WithLp.toLp 2 (Geometry.Sphere.unitNormal θ φ))) ⬝ᵥ
        Geometry.Sphere.unitNormal θ φ) * Real.cos θ

lemma sphericalCapLowerFlux_def (μ z : ℝ) :
    sphericalCapLowerFlux μ z =
      ∫ θ in (-Real.pi / 2)..(Real.arcsin z),
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (WithLp.ofLp (monopoleField μ (WithLp.toLp 2 (Geometry.Sphere.unitNormal θ φ))) ⬝ᵥ
            Geometry.Sphere.unitNormal θ φ) * Real.cos θ := (rfl)

private lemma monopoleField_unitNormal_dot (μ θ φ : ℝ) :
    WithLp.ofLp (monopoleField μ (WithLp.toLp 2 (Geometry.Sphere.unitNormal θ φ))) ⬝ᵥ
      Geometry.Sphere.unitNormal θ φ = μ := by
  have hs : Geometry.Sphere.spherePoint 1 θ φ = Geometry.Sphere.unitNormal θ φ := by
    rw [Geometry.Sphere.spherePoint_def, one_smul]
  simpa [hs] using monopoleField_dot_unitNormal (μ := μ) zero_lt_one θ φ

private lemma cap_inner_integral (μ θ : ℝ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      (WithLp.ofLp (monopoleField μ (WithLp.toLp 2 (Geometry.Sphere.unitNormal θ φ))) ⬝ᵥ
        Geometry.Sphere.unitNormal θ φ) * Real.cos θ) = 2 * Real.pi * μ * Real.cos θ := by
  have hfun : (fun φ ↦
      (WithLp.ofLp (monopoleField μ (WithLp.toLp 2 (Geometry.Sphere.unitNormal θ φ))) ⬝ᵥ
        Geometry.Sphere.unitNormal θ φ) * Real.cos θ) = fun _ ↦ μ * Real.cos θ := by
    ext φ; rw [monopoleField_unitNormal_dot]
  rw [hfun, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

private lemma integral_cos_eq (a b : ℝ) :
    ∫ θ in a..b, Real.cos θ = Real.sin b - Real.sin a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_sin x)
    (Real.continuous_cos.intervalIntegrable _ _)

/-- Upper spherical cap flux equals the solid angle $2\pi(1 - z)$ times $\mu$ for
$z \in [-1, 1]$. -/
theorem sphericalCapUpperFlux_eq (μ : ℝ) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    sphericalCapUpperFlux μ z = 2 * Real.pi * μ * (1 - z) := by
  rw [sphericalCapUpperFlux_def]
  simp_rw [cap_inner_integral, mul_assoc, intervalIntegral.integral_const_mul, integral_cos_eq,
    Real.sin_pi_div_two, Real.sin_arcsin' hz]

/-- Lower spherical cap flux equals the solid angle $2\pi(1 + z)$ times $\mu$ for
$z \in [-1, 1]$. -/
theorem sphericalCapLowerFlux_eq (μ : ℝ) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    sphericalCapLowerFlux μ z = 2 * Real.pi * μ * (1 + z) := by
  rw [sphericalCapLowerFlux_def]
  simp_rw [cap_inner_integral, mul_assoc, intervalIntegral.integral_const_mul, integral_cos_eq,
    Real.sin_arcsin' hz, neg_div, Real.sin_neg, Real.sin_pi_div_two]
  ring

/-- Upper and lower spherical cap fluxes sum to the total unit-sphere monopole flux
`sphericalFlux μ 1 = 4πμ`. -/
theorem sphericalCapUpperFlux_add_lowerFlux (μ z : ℝ) :
    sphericalCapUpperFlux μ z + sphericalCapLowerFlux μ z = sphericalFlux μ 1 := by
  rw [sphericalCapUpperFlux_def, sphericalCapLowerFlux_def, add_comm]
  simp_rw [cap_inner_integral]
  have hint : ∀ a b : ℝ,
      IntervalIntegrable (fun θ ↦ 2 * Real.pi * μ * Real.cos θ) MeasureTheory.volume a b :=
    fun a b ↦ (continuous_const.mul Real.continuous_cos).intervalIntegrable a b
  rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
    sphericalFlux_eq μ zero_lt_one]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul, integral_cos_eq,
    Real.sin_pi_div_two, neg_div, Real.sin_neg, Real.sin_pi_div_two]
  ring

/-- General quantized Stokes decomposition (Eq. (5)) for monopole charge $\mu = m / 2$
($m \in \mathbb{Z}$): the upper cap flux matches the negative lower cap flux shifted by the Dirac
string contribution $2 m \pi$. -/
theorem stokes_eq15_quantized (m : ℤ) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    sphericalCapUpperFlux ((m : ℝ) / 2) z =
      -sphericalCapLowerFlux ((m : ℝ) / 2) z + 2 * Real.pi * (m : ℝ) := by
  rw [sphericalCapUpperFlux_eq _ hz, sphericalCapLowerFlux_eq _ hz]
  ring

/-- Eq. (5) Stokes decomposition for the $E_+$ monopole ($\mu = -1/2$, Dirac string integer
$m = 2\mu = -1$): both the punctured upper cap and the string-pierced lower cap yield the same
boundary phase $-\pi (1 - z)$. -/
theorem stokes_eq15_upper_vs_lower {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    sphericalCapUpperFlux (-1 / 2) z = -Real.pi * (1 - z) ∧
      -sphericalCapLowerFlux (-1 / 2) z + 2 * Real.pi * (-1 : ℤ) = -Real.pi * (1 - z) := by
  have hupper := sphericalCapUpperFlux_eq (-1 / 2 : ℝ) hz
  have hstokes := stokes_eq15_quantized (-1 : ℤ) hz
  have hhalf : ((-1 : ℤ) : ℝ) / 2 = -1 / 2 := by norm_num
  rw [hhalf] at hstokes
  refine ⟨by linarith, ?_⟩
  have hupper_val : sphericalCapUpperFlux (-1 / 2) z = -Real.pi * (1 - z) := by linarith
  simpa using hstokes.symm.trans hupper_val

private lemma spherePoint_mem_punctured_of_Ioc {a θ φ : ℝ} (ha : 0 < a)
    (hθ : θ ∈ Set.Ioc (-Real.pi / 2) (Real.pi / 2)) :
    WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ) ∈
      {x : ParamVec | ‖x‖ = a} \ {WithLp.toLp 2 ![0, 0, -a]} := by
  refine ⟨norm_toLp_spherePoint ha θ φ, ?_⟩
  intro heq
  have h2 := congr_arg (fun v : ParamVec ↦ v 2) heq
  simp only [Geometry.Sphere.spherePoint_def, Geometry.Sphere.unitNormal_def, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val] at h2
  have hsin_lt : -1 < Real.sin θ := by
    have hlt := Real.strictMonoOn_sin
      ⟨le_rfl, by linarith [Real.pi_pos]⟩
      ⟨by linarith [hθ.1], hθ.2⟩
      (by linarith [hθ.1])
    simpa [Real.sin_neg, Real.sin_pi_div_two] using hlt
  have : a * Real.sin θ > -a := by nlinarith
  linarith

private lemma berryConnOneForm_eq_electromagnetism_form (A : ParamVec → ParamVec) :
    berryConnOneForm A =
      (fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ VectorCalculus3D.Vec3 ℝ (0 : Fin 1)
        (innerSL ℝ (A x))) := by
  rw [berryConnOneForm_def]

private lemma curl3D_monopoleField_inner_eq {A : ParamVec → ParamVec} {U : Set ParamVec}
    {a μ θ φ : ℝ} (ha : 0 < a)
    (hθ : θ ∈ Set.Ioc (-Real.pi / 2) (Real.pi / 2))
    (hU_sub : {x : ParamVec | ‖x‖ = a} \ {WithLp.toLp 2 ![0, 0, -a]} ⊆ U)
    (hcurl : ∀ x ∈ {x : ParamVec | ‖x‖ = a} ∩ U,
      VectorCalculus3D.curl3D A x = monopoleField μ x) :
    ⟪VectorCalculus3D.curl3D A (WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ)),
        WithLp.toLp 2 (Geometry.Sphere.unitNormal θ φ)⟫_ℝ * (a ^ 2 * Real.cos θ) =
      (WithLp.ofLp (monopoleField μ (WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ))) ⬝ᵥ
        Geometry.Sphere.unitNormal θ φ) * (a ^ 2 * Real.cos θ) := by
  have hmem := spherePoint_mem_punctured_of_Ioc ha hθ (φ := φ)
  rw [hcurl _ ⟨hmem.1, hU_sub hmem⟩]
  congr 1
  rw [PiLp.inner_apply, Matrix.vec3_dotProduct, Fin.sum_univ_three]
  simp only [Fin.isValue, RCLike.inner_apply, conj_trivial]
  ring

private lemma monopole_integrand_eq_mul_cos {μ a θ φ : ℝ} (ha : 0 < a) :
    (WithLp.ofLp (monopoleField μ (WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ))) ⬝ᵥ
      Geometry.Sphere.unitNormal θ φ) * (a ^ 2 * Real.cos θ) = μ * Real.cos θ := by
  rw [monopoleField_dot_unitNormal ha θ φ]
  field_simp [ha.ne']

/-- Counterclockwise circulation of a $C^1$ vector potential $A$ (with $\nabla \times A =
\mathbf{B}_\mu$ on the punctured sphere of radius $a > 0$) along the latitude circle $\theta_1$
equals the outward monopole flux through the upper spherical cap $[\theta_1, \pi/2]$ via
`Electromagnetism.sphericalZone_stokes` and `Electromagnetism.sphericalCapUpper_stokes`. -/
theorem sphericalCapUpper_circulation_eq_monopole_flux
    {A : ParamVec → ParamVec} {U : Set ParamVec} {a μ θ₁ : ℝ}
    (ha : 0 < a) (hθ₁ : θ₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hU : IsOpen U) (hU_sub : {x : ParamVec | ‖x‖ = a} \ {WithLp.toLp 2 ![0, 0, -a]} ⊆ U)
    (hA : ContDiffOn ℝ 1 A U)
    (hcurl : ∀ x ∈ {x : ParamVec | ‖x‖ = a} ∩ U,
      VectorCalculus3D.curl3D A x = monopoleField μ x) :
    TauCeti.pathIntegral (berryConnOneForm A)
        (fun φ ↦ WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ₁ φ)) 0 (2 * Real.pi) =
      ∫ θ in θ₁..(Real.pi / 2), ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (WithLp.ofLp (monopoleField μ (WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ))) ⬝ᵥ
          Geometry.Sphere.unitNormal θ φ) * (a ^ 2 * Real.cos θ) := by
  have hmemU : ∀ θ ∈ Set.Ioc (-Real.pi / 2) (Real.pi / 2), ∀ φ : ℝ,
      WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ) ∈ U :=
    fun θ hθ φ ↦ hU_sub (spherePoint_mem_punctured_of_Ioc ha hθ)
  have hmono_int : ∀ θ : ℝ,
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (WithLp.ofLp (monopoleField μ (WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ))) ⬝ᵥ
          Geometry.Sphere.unitNormal θ φ) * (a ^ 2 * Real.cos θ)) =
      2 * Real.pi * μ * Real.cos θ := by
    intro θ
    simp_rw [monopole_integrand_eq_mul_cos ha]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  by_cases hle : θ₁ ≤ 0
  · have hzone := Electromagnetism.sphericalZone_stokes hle hU hA
      (fun θ hθ φ _ ↦ hmemU θ ⟨by linarith [hθ₁.1, hθ.1], by linarith [hθ.2, Real.pi_pos]⟩ φ)
    have hcap := Electromagnetism.sphericalCapUpper_stokes (z := 0)
      (by constructor <;> norm_num) hU hA (by
        intro θ hθ φ _
        rw [Real.arcsin_zero] at hθ
        exact hmemU θ ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩ φ)
    rw [Real.arcsin_zero] at hcap
    rw [berryConnOneForm_eq_electromagnetism_form]
    have hzone_rhs : (∫ θ in θ₁..0, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ⟪VectorCalculus3D.curl3D A (WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ)),
          WithLp.toLp 2 (Geometry.Sphere.unitNormal θ φ)⟫_ℝ * (a ^ 2 * Real.cos θ)) =
        ∫ θ in θ₁..0, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (WithLp.ofLp (monopoleField μ (WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ))) ⬝ᵥ
            Geometry.Sphere.unitNormal θ φ) * (a ^ 2 * Real.cos θ) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le hle] at hθ
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      exact curl3D_monopoleField_inner_eq ha
        ⟨by linarith [hθ₁.1, hθ.1], by linarith [hθ.2, Real.pi_pos]⟩ hU_sub hcurl
    have hcap_rhs : (∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ⟪VectorCalculus3D.curl3D A (WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ)),
          WithLp.toLp 2 (Geometry.Sphere.unitNormal θ φ)⟫_ℝ * (a ^ 2 * Real.cos θ)) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (WithLp.ofLp (monopoleField μ (WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ))) ⬝ᵥ
            Geometry.Sphere.unitNormal θ φ) * (a ^ 2 * Real.cos θ) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le (by positivity)] at hθ
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      exact curl3D_monopoleField_inner_eq ha ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩ hU_sub hcurl
    have hint1 : IntervalIntegrable (fun θ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (WithLp.ofLp (monopoleField μ (WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ))) ⬝ᵥ
          Geometry.Sphere.unitNormal θ φ) * (a ^ 2 * Real.cos θ)) MeasureTheory.volume θ₁ 0 := by
      simp_rw [hmono_int]
      exact (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun θ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (WithLp.ofLp (monopoleField μ (WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ))) ⬝ᵥ
          Geometry.Sphere.unitNormal θ φ) * (a ^ 2 * Real.cos θ))
        MeasureTheory.volume 0 (Real.pi / 2) := by
      simp_rw [hmono_int]
      exact (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
    have hsum := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    linarith
  · have hsin_mem : Real.sin θ₁ ∈ Set.Ioo (-1 : ℝ) 1 := by
      have h1 : Real.sin (-Real.pi / 2) < Real.sin θ₁ := by
        rw [neg_div]
        exact Real.strictMonoOn_sin ⟨le_rfl, by linarith [Real.pi_pos]⟩
          ⟨by linarith [hθ₁.1], hθ₁.2.le⟩ (by linarith [hθ₁.1])
      have h2 : Real.sin θ₁ < Real.sin (Real.pi / 2) :=
        Real.strictMonoOn_sin ⟨by linarith [hθ₁.1], hθ₁.2.le⟩
          ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ₁.2
      rw [neg_div, Real.sin_neg, Real.sin_pi_div_two] at h1
      rw [Real.sin_pi_div_two] at h2
      exact ⟨h1, h2⟩
    have harc : Real.arcsin (Real.sin θ₁) = θ₁ :=
      Real.arcsin_sin (by linarith [hθ₁.1]) hθ₁.2.le
    have hcap := Electromagnetism.sphericalCapUpper_stokes hsin_mem hU hA (by
      intro θ hθ φ _
      rw [harc] at hθ
      exact hmemU θ ⟨by linarith [hθ₁.1, hθ.1], hθ.2⟩ φ)
    rw [harc] at hcap
    rw [berryConnOneForm_eq_electromagnetism_form, hcap]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le hθ₁.2.le] at hθ
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    exact curl3D_monopoleField_inner_eq ha ⟨by linarith [hθ₁.1, hθ.1], hθ.2⟩ hU_sub hcurl

/-- **Dirac quantization via punctured-sphere Kelvin–Stokes.** If a $C^1$ vector potential $A$
satisfies $\nabla \times A = \mathbf{B}_\mu$ on a neighborhood of the sphere of radius $a > 0$
punctured at the south pole $(0, 0, -a)$, and the counterclockwise circulation around the
shrinking latitude circle at $\theta_1 \to (-\pi / 2)^+$ converges to $2 m \pi$ ($m \in
\mathbb{Z}$),
then the total spherical flux is $2 m \pi$ and $\mu = m / 2$. -/
theorem dirac_quantization_via_spherical_stokes
    {A : ParamVec → ParamVec} {U : Set ParamVec} {a μ : ℝ} {m : ℤ}
    (ha : 0 < a) (hU : IsOpen U)
    (hU_sub : {x : ParamVec | ‖x‖ = a} \ {WithLp.toLp 2 ![0, 0, -a]} ⊆ U)
    (hA : ContDiffOn ℝ 1 A U)
    (hcurl : ∀ x ∈ {x : ParamVec | ‖x‖ = a} ∩ U,
      VectorCalculus3D.curl3D A x = monopoleField μ x)
    (hlim : Filter.Tendsto (fun θ₁ ↦ TauCeti.pathIntegral (berryConnOneForm A)
        (fun φ ↦ WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ₁ φ)) 0 (2 * Real.pi))
      (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)))
      (nhds (2 * Real.pi * (m : ℝ)))) :
    sphericalFlux μ a = 2 * Real.pi * (m : ℝ) ∧ μ = (m : ℝ) / 2 ∧ 2 * μ = (m : ℝ) := by
  have hcap_val : ∀ θ₁ : ℝ,
      (∫ θ in θ₁..(Real.pi / 2), ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (WithLp.ofLp (monopoleField μ (WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ))) ⬝ᵥ
          Geometry.Sphere.unitNormal θ φ) * (a ^ 2 * Real.cos θ)) =
      2 * Real.pi * μ * (1 - Real.sin θ₁) := by
    intro θ₁
    have hinner : ∀ θ : ℝ,
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (WithLp.ofLp (monopoleField μ (WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ))) ⬝ᵥ
            Geometry.Sphere.unitNormal θ φ) * (a ^ 2 * Real.cos θ)) =
        2 * Real.pi * μ * Real.cos θ := by
      intro θ
      simp_rw [monopole_integrand_eq_mul_cos ha]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    simp_rw [hinner, mul_assoc, intervalIntegral.integral_const_mul, integral_cos_eq,
      Real.sin_pi_div_two]
  have hev : (fun θ₁ ↦ TauCeti.pathIntegral (berryConnOneForm A)
        (fun φ ↦ WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ₁ φ)) 0 (2 * Real.pi)) =ᶠ[
      nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2))]
      fun θ₁ ↦ 2 * Real.pi * μ * (1 - Real.sin θ₁) := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : (-Real.pi / 2) < Real.pi / 2)]
      with θ₁ hθ₁
    rw [sphericalCapUpper_circulation_eq_monopole_flux ha hθ₁ hU hU_sub hA hcurl, hcap_val]
  have hrhs_lim : Filter.Tendsto (fun θ₁ ↦ 2 * Real.pi * μ * (1 - Real.sin θ₁))
      (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2))) (nhds (sphericalFlux μ a)) := by
    have hcont : Continuous (fun θ₁ : ℝ ↦ 2 * Real.pi * μ * (1 - Real.sin θ₁)) := by fun_prop
    have hval : 2 * Real.pi * μ * (1 - Real.sin (-Real.pi / 2)) = sphericalFlux μ a := by
      rw [neg_div, Real.sin_neg, Real.sin_pi_div_two, sphericalFlux_eq μ ha]
      ring
    rw [← hval]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hflux : sphericalFlux μ a = 2 * Real.pi * (m : ℝ) :=
    tendsto_nhds_unique hrhs_lim (hlim.congr' hev)
  exact ⟨hflux, dirac_quantization_of_flux ha hflux⟩

/-! ### 4. Two-Path Difference and Closed-Loop Reduction (Fig. 2) -/

private lemma berryConnOneForm_eval_vel (A : ParamVec → ParamVec) (γ : ℝ → ParamVec) (t : ℝ) :
    berryConnOneForm A (γ t) (fun _ ↦ Manifold.curveVelocity 𝓘(ℝ, ParamVec) γ t) =
      ⟪A (γ t), deriv γ t⟫_ℝ := by
  have hv : (fun _ : Fin 1 ↦ Manifold.curveVelocity 𝓘(ℝ, ParamVec) γ t) =
      ![(deriv γ t : TangentSpace 𝓘(ℝ, ParamVec) (γ t))] := by
    ext i; fin_cases i; exact TauCeti.Manifold.curveVelocity_eq_deriv
  rw [hv]
  erw [berryConnOneForm_apply]
  rfl

/-- Algebraic reversal identity for `berryConnOneForm` along a differentiable path $\gamma_2$ on
$(0, 1)$: subtracting the path integral along $\gamma_2$ equals adding the integral along the
time-reversed path $t \mapsto \gamma_2(1 - t)$. -/
theorem pathIntegral_berryConnOneForm_sub_eq_add_rev (A : ParamVec → ParamVec)
    (γ₁ : ℝ → ParamVec) {γ₂ : ℝ → ParamVec} (hγ₂ : DifferentiableOn ℝ γ₂ (Set.Ioo 0 1)) :
    TauCeti.pathIntegral (berryConnOneForm A) γ₁ 0 1 -
        TauCeti.pathIntegral (berryConnOneForm A) γ₂ 0 1 =
      TauCeti.pathIntegral (berryConnOneForm A) γ₁ 0 1 +
        TauCeti.pathIntegral (berryConnOneForm A) (fun t ↦ γ₂ (1 - t)) 0 1 := by
  have hrev : TauCeti.pathIntegral (berryConnOneForm A) (fun t ↦ γ₂ (1 - t)) 0 1 =
      -TauCeti.pathIntegral (berryConnOneForm A) γ₂ 0 1 := by
    rw [TauCeti.pathIntegral_def, TauCeti.pathIntegral_def]
    have hcongr : (Set.uIoo (0 : ℝ) 1).EqOn
        (fun t ↦ berryConnOneForm A (γ₂ (1 - t))
          (fun _ ↦ Manifold.curveVelocity 𝓘(ℝ, ParamVec) (fun s ↦ γ₂ (1 - s)) t))
        (fun t ↦ -berryConnOneForm A (γ₂ (1 - t))
          (fun _ ↦ Manifold.curveVelocity 𝓘(ℝ, ParamVec) γ₂ (1 - t))) := by
      intro t ht
      dsimp only
      rw [Set.uIoo_of_le zero_le_one] at ht
      have ht' : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hd : DifferentiableAt ℝ γ₂ (1 - t) :=
        (hγ₂ (1 - t) ht').differentiableAt (isOpen_Ioo.mem_nhds ht')
      have hd_sub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have hcomp : HasDerivAt (fun s : ℝ ↦ γ₂ (1 - s)) (-deriv γ₂ (1 - t)) t := by
        rw [← neg_one_smul ℝ (deriv γ₂ (1 - t))]
        exact hd.hasDerivAt.scomp t hd_sub
      have hv1 := berryConnOneForm_eval_vel A (fun s ↦ γ₂ (1 - s)) t
      rw [hv1, berryConnOneForm_eval_vel A γ₂ (1 - t), hcomp.deriv, inner_neg_right]
    rw [intervalIntegral.integral_congr_uIoo hcongr, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left
        (f := fun t ↦ berryConnOneForm A (γ₂ t)
          (fun _ ↦ Manifold.curveVelocity 𝓘(ℝ, ParamVec) γ₂ t)) 1]
    simp
  rw [hrev, sub_eq_add_neg]

private lemma continuousOn_deriv_of_contDiffAt_Icc {γ : ℝ → ParamVec}
    (hγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 γ t) :
    ContinuousOn γ (Set.Icc 0 1) ∧ ContinuousOn (deriv γ) (Set.Icc 0 1) ∧
      DifferentiableOn ℝ γ (Set.Ioo 0 1) := by
  refine ⟨fun t ht ↦ (hγ t ht).continuousAt.continuousWithinAt, ?_, ?_⟩
  · intro t ht
    have hfderiv : ContinuousAt (fderiv ℝ γ) t := (hγ t ht).continuousAt_fderiv one_ne_zero
    have hfun : deriv γ = fun s ↦ fderiv ℝ γ s 1 := by
      ext s; rw [fderiv_apply_one_eq_deriv]
    rw [hfun]
    exact ((ContinuousLinearMap.apply ℝ ParamVec (1 : ℝ)).continuous.continuousAt.comp
      hfderiv).continuousWithinAt
  · intro t ht
    exact ((hγ t (Set.Ioo_subset_Icc_self ht)).differentiableAt one_ne_zero)
      |>.differentiableWithinAt

private lemma loopConcat_continuousOn {γ₁ γ₂ : ℝ → ParamVec}
    (hc1 : ContinuousOn γ₁ (Set.Icc 0 1)) (hc2 : ContinuousOn γ₂ (Set.Icc 0 1))
    (h1 : γ₁ 1 = γ₂ 1) :
    ContinuousOn (fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 - 2 * t)) (Set.Icc 0 1) := by
  let ℓ : ℝ → ParamVec := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 - 2 * t)
  have hL : ContinuousOn ℓ (Set.Icc 0 (1 / 2)) :=
    (hc1.comp (by fun_prop : Continuous fun t : ℝ ↦ 2 * t).continuousOn
      (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)).congr
      fun t ht ↦ ite_eq_left_iff.mpr (fun h ↦ absurd ht.2 h)
  have hR : ContinuousOn ℓ (Set.Icc (1 / 2) 1) := by
    refine (hc2.comp (by fun_prop : Continuous fun t : ℝ ↦ 2 - 2 * t).continuousOn
      (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)).congr ?_
    intro t ht
    by_cases hle : t ≤ 1 / 2
    · have ht_eq : t = 1 / 2 := le_antisymm hle ht.1
      rw [ht_eq]; dsimp only [ℓ]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]; norm_num [h1]
    · exact ite_eq_right_iff.mpr (fun h ↦ absurd h hle)
  have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc 0 (1 / 2) ∪ Set.Icc (1 / 2) 1 := by
    ext t; constructor
    · rintro ⟨h0, h1⟩; rcases le_or_gt t (1 / 2) with h | h
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr ⟨h.le, h1⟩
    · rintro (⟨h0, ht⟩ | ⟨ht, h1⟩) <;> exact ⟨by linarith, by linarith⟩
  rw [hunion]
  exact hL.union_of_isClosed hR isClosed_Icc isClosed_Icc

private lemma intervalIntegrable_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume a b)
    (heq : ∀ t ∈ Set.Ioo a b, f t = g t) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hg).congr_fun
    (fun t ht ↦ (heq t ht).symm) measurableSet_Ioo

/-- Two $C^1$ paths $\gamma_1, \gamma_2 : [0, 1] \to \mathbb{R}^3$ sharing endpoints
$\gamma_1(0) = \gamma_2(0)$ and $\gamma_1(1) = \gamma_2(1)$ form a continuous piecewise-$C^1$
closed loop $\ell$ whose `berryConnOneForm` path integral equals the phase difference between
$\gamma_1$ and $\gamma_2$ (Fig. 2). -/
theorem pathDifference_two_paths_eq_loop (A : ParamVec → ParamVec) {γ₁ γ₂ : ℝ → ParamVec}
    (hγ₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 γ₁ t)
    (hγ₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 γ₂ t)
    (h0 : γ₁ 0 = γ₂ 0) (h1 : γ₁ 1 = γ₂ 1)
    (hA : ContinuousOn A (γ₁ '' Set.Icc 0 1 ∪ γ₂ '' Set.Icc 0 1)) :
    ∃ ℓ : ℝ → ParamVec,
      ContinuousOn ℓ (Set.Icc 0 1) ∧ ℓ 0 = ℓ 1 ∧
      Set.MapsTo ℓ (Set.Icc 0 1) (γ₁ '' Set.Icc 0 1 ∪ γ₂ '' Set.Icc 0 1) ∧
      TauCeti.pathIntegral (berryConnOneForm A) ℓ 0 1 =
        TauCeti.pathIntegral (berryConnOneForm A) γ₁ 0 1 -
          TauCeti.pathIntegral (berryConnOneForm A) γ₂ 0 1 ∧
      TauCeti.pathIntegral (berryConnOneForm A) γ₁ 0 1 -
          TauCeti.pathIntegral (berryConnOneForm A) γ₂ 0 1 =
        TauCeti.pathIntegral (berryConnOneForm A) γ₁ 0 1 +
          TauCeti.pathIntegral (berryConnOneForm A) (fun t ↦ γ₂ (1 - t)) 0 1 := by
  obtain ⟨hc1, hdc1, _⟩ := continuousOn_deriv_of_contDiffAt_Icc hγ₁
  obtain ⟨hc2, hdc2, hd2⟩ := continuousOn_deriv_of_contDiffAt_Icc hγ₂
  let ℓ : ℝ → ParamVec := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 - 2 * t)
  have hℓ_closed : ℓ 0 = ℓ 1 := by
    dsimp only [ℓ]
    rw [ite_eq_left_iff.mpr (by norm_num), ite_eq_right_iff.mpr (by norm_num)]
    norm_num [h0]
  have hℓ_maps : Set.MapsTo ℓ (Set.Icc 0 1) (γ₁ '' Set.Icc 0 1 ∪ γ₂ '' Set.Icc 0 1) := by
    intro t ht
    by_cases hle : t ≤ 1 / 2
    · exact Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩,
        (ite_eq_left_iff.mpr (fun h ↦ absurd hle h)).symm⟩
    · exact Or.inr ⟨2 - 2 * t, ⟨by linarith [ht.2], by linarith⟩,
        (ite_eq_right_iff.mpr (fun h ↦ absurd h hle)).symm⟩
  have hsub1 : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      berryConnOneForm A (ℓ t) (fun _ ↦ Manifold.curveVelocity 𝓘(ℝ, ParamVec) ℓ t) =
        2 * ⟪A (γ₁ (2 * t)), deriv γ₁ (2 * t)⟫_ℝ := by
    intro t ht
    have hev : ℓ =ᶠ[nhds t] fun s ↦ γ₁ (2 * s) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)
        fun s hs ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hs.2.le h)
    have hd1 : DifferentiableAt ℝ γ₁ (2 * t) :=
      (hγ₁ (2 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).differentiableAt one_ne_zero
    have hd_mul : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have hder : deriv ℓ t = (2 : ℝ) • deriv γ₁ (2 * t) := by
      rw [hev.deriv_eq]; exact (hd1.hasDerivAt.scomp t hd_mul).deriv
    rw [berryConnOneForm_eval_vel, hev.eq_of_nhds, hder, real_inner_smul_right]
  have hsub2 : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 1,
      berryConnOneForm A (ℓ t) (fun _ ↦ Manifold.curveVelocity 𝓘(ℝ, ParamVec) ℓ t) =
        -(2 * ⟪A (γ₂ (2 - 2 * t)), deriv γ₂ (2 - 2 * t)⟫_ℝ) := by
    intro t ht
    have hev : ℓ =ᶠ[nhds t] fun s ↦ γ₂ (2 - 2 * s) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)
        fun s hs ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs.1))
    have hd2_pt : DifferentiableAt ℝ γ₂ (2 - 2 * t) :=
      (hγ₂ (2 - 2 * t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).differentiableAt one_ne_zero
    have hd_sub : HasDerivAt (fun s : ℝ ↦ 2 - 2 * s) (-2) t := by
      simpa using (hasDerivAt_const t (2 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul 2)
    have hder : deriv ℓ t = (-2 : ℝ) • deriv γ₂ (2 - 2 * t) := by
      rw [hev.deriv_eq]; exact (hd2_pt.hasDerivAt.scomp t hd_sub).deriv
    rw [berryConnOneForm_eval_vel, hev.eq_of_nhds, hder, real_inner_smul_right]; ring
  have hg1_cont : ContinuousOn (fun s ↦ ⟪A (γ₁ s), deriv γ₁ s⟫_ℝ) (Set.Icc 0 1) :=
    (hA.comp hc1 (fun s hs ↦ Or.inl ⟨s, hs, rfl⟩)).inner hdc1
  have hg2_cont : ContinuousOn (fun s ↦ ⟪A (γ₂ s), deriv γ₂ s⟫_ℝ) (Set.Icc 0 1) :=
    (hA.comp hc2 (fun s hs ↦ Or.inr ⟨s, hs, rfl⟩)).inner hdc2
  have h1_int_piece : IntervalIntegrable (fun t ↦ 2 * ⟪A (γ₁ (2 * t)), deriv γ₁ (2 * t)⟫_ℝ)
      MeasureTheory.volume 0 (1 / 2) :=
    ContinuousOn.intervalIntegrable <| by
      rw [Set.uIcc_of_le (by norm_num)]
      exact continuousOn_const.mul (hg1_cont.comp
        (by fun_prop : Continuous fun t : ℝ ↦ 2 * t).continuousOn
        (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  have h2_int_piece : IntervalIntegrable
      (fun t ↦ -(2 * ⟪A (γ₂ (2 - 2 * t)), deriv γ₂ (2 - 2 * t)⟫_ℝ))
      MeasureTheory.volume (1 / 2) 1 :=
    ContinuousOn.intervalIntegrable <| by
      rw [Set.uIcc_of_le (by norm_num)]
      exact (continuousOn_const.mul (hg2_cont.comp
        (by fun_prop : Continuous fun t : ℝ ↦ 2 - 2 * t).continuousOn
        (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩))).neg
  have hℓ_int1 := intervalIntegrable_congr_Ioo (by norm_num) h1_int_piece hsub1
  have hℓ_int2 := intervalIntegrable_congr_Ioo (by norm_num) h2_int_piece hsub2
  have hint_left : TauCeti.pathIntegral (berryConnOneForm A) ℓ 0 (1 / 2) =
      TauCeti.pathIntegral (berryConnOneForm A) γ₁ 0 1 := by
    have hL : ∫ t in (0 : ℝ)..1, ⟪A (γ₁ t), deriv γ₁ t⟫_ℝ =
        TauCeti.pathIntegral (berryConnOneForm A) γ₁ 0 1 := by
      rw [TauCeti.pathIntegral_def]
      exact intervalIntegral.integral_congr fun t _ ↦ (berryConnOneForm_eval_vel A γ₁ t).symm
    have hI : ∫ t in (0 : ℝ)..(1 / 2),
          berryConnOneForm A (ℓ t) (fun _ ↦ Manifold.curveVelocity 𝓘(ℝ, ParamVec) ℓ t) =
        ∫ t in (0 : ℝ)..(1 / 2), 2 * ⟪A (γ₁ (2 * t)), deriv γ₁ (2 * t)⟫_ℝ :=
      intervalIntegral.integral_congr_uIoo fun t ht ↦ by
        rw [Set.uIoo_of_le (by norm_num)] at ht; exact hsub1 t ht
    rw [TauCeti.pathIntegral_def, hI, intervalIntegral.integral_const_mul, ← smul_eq_mul (2 : ℝ),
      intervalIntegral.smul_integral_comp_mul_left
        (f := fun u ↦ ⟪A (γ₁ u), deriv γ₁ u⟫_ℝ) (a := (0 : ℝ)) (b := 1 / 2) 2, ← hL]
    norm_num
  have hint_right : TauCeti.pathIntegral (berryConnOneForm A) ℓ (1 / 2) 1 =
      -TauCeti.pathIntegral (berryConnOneForm A) γ₂ 0 1 := by
    have hR : ∫ t in (0 : ℝ)..1, ⟪A (γ₂ t), deriv γ₂ t⟫_ℝ =
        TauCeti.pathIntegral (berryConnOneForm A) γ₂ 0 1 := by
      rw [TauCeti.pathIntegral_def]
      exact intervalIntegral.integral_congr fun t _ ↦ (berryConnOneForm_eval_vel A γ₂ t).symm
    have hI : ∫ t in (1 / 2 : ℝ)..1,
          berryConnOneForm A (ℓ t) (fun _ ↦ Manifold.curveVelocity 𝓘(ℝ, ParamVec) ℓ t) =
        ∫ t in (1 / 2 : ℝ)..1, -(2 * ⟪A (γ₂ (2 - 2 * t)), deriv γ₂ (2 - 2 * t)⟫_ℝ) :=
      intervalIntegral.integral_congr_uIoo fun t ht ↦ by
        rw [Set.uIoo_of_le (by norm_num)] at ht; exact hsub2 t ht
    rw [TauCeti.pathIntegral_def, hI, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul, ← smul_eq_mul (2 : ℝ),
      intervalIntegral.smul_integral_comp_mul_left
        (f := fun u ↦ ⟪A (γ₂ (2 - u)), deriv γ₂ (2 - u)⟫_ℝ) (a := (1 / 2 : ℝ)) (b := 1) 2,
      intervalIntegral.integral_comp_sub_left (f := fun s ↦ ⟪A (γ₂ s), deriv γ₂ s⟫_ℝ) 2, ← hR]
    norm_num
  refine ⟨ℓ, loopConcat_continuousOn hc1 hc2 h1, hℓ_closed, hℓ_maps, ?_,
    pathIntegral_berryConnOneForm_sub_eq_add_rev A γ₁ hd2⟩
  rw [← TauCeti.pathIntegral_add_adjacent hℓ_int1 hℓ_int2, hint_left, hint_right, sub_eq_add_neg]

/-- Smooth concatenation version of Fig. 2 via `TauCeti.pathIntegral_curveConcat` for two
smooth curves stationary near shared endpoints $x_0$ and $y$. -/
theorem pathDifference_two_paths_curveConcat {A : ParamVec → ParamVec}
    (hA : TauCeti.IsSmoothForm 𝓘(ℝ, ParamVec) 0 (berryConnOneForm A)) {x₀ y : ParamVec}
    {γ₁ γ₂ : ℝ → ParamVec} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ParamVec) 1 γ₁)
    (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ParamVec) 1 γ₂) (h₁₀ : ∀ t ≤ 0, γ₁ t = x₀)
    (h₁₁ : ∀ t, 1 ≤ t → γ₁ t = y) (h₂₀ : ∀ t ≤ 0, γ₂ t = x₀) (h₂₁ : ∀ t, 1 ≤ t → γ₂ t = y) :
    (TauCeti.curveConcat γ₁ (fun t ↦ γ₂ (1 - t))) 0 = x₀ ∧
      (TauCeti.curveConcat γ₁ (fun t ↦ γ₂ (1 - t))) 1 = x₀ ∧
      TauCeti.pathIntegral (berryConnOneForm A)
          (TauCeti.curveConcat γ₁ (fun t ↦ γ₂ (1 - t))) 0 1 =
        TauCeti.pathIntegral (berryConnOneForm A) γ₁ 0 1 -
          TauCeti.pathIntegral (berryConnOneForm A) γ₂ 0 1 := by
  have hrev : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ParamVec) 1 (fun t ↦ γ₂ (1 - t)) :=
    hγ₂.comp (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ 1 - t).contMDiff
  have hrev0 : ∀ t ≤ 0, γ₂ (1 - t) = y := fun t ht ↦ h₂₁ _ (by linarith)
  refine ⟨by rw [TauCeti.curveConcat_of_le (by norm_num), mul_zero, h₁₀ _ le_rfl],
    by rw [TauCeti.curveConcat_of_lt (by norm_num)]; exact h₂₀ _ (by norm_num), ?_⟩
  rw [TauCeti.pathIntegral_curveConcat hA hγ₁ hrev h₁₁ hrev0,
    TauCeti.pathIntegral_comp_sub_left hA hγ₂, sub_self, sub_zero, sub_eq_add_neg]

private lemma pathIntegral_affine_piece {f w : ℝ → ℂ} {a b c d u v : ℝ} (hcd : c ≤ d)
    (hu : a * c + b = u) (hv : a * d + b = v) (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f t)
    (hf0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0) (hmap : ∀ t ∈ Set.Icc c d, a * t + b ∈ Set.Icc 0 1)
    (hEq : ∀ t ∈ Set.Icc c d, w t = f (a * t + b)) :
    AbsolutelyContinuousOnInterval w c d ∧ IntervalIntegrable (fun t ↦ phaseOneForm (w t)
        (fun _ ↦ Manifold.curveVelocity 𝓘(ℝ, ℂ) w t)) MeasureTheory.volume c d ∧
      TauCeti.pathIntegral phaseOneForm w c d = ∫ s in u..v, ((f s)⁻¹ * deriv f s).im := by
  have hIcc : Set.uIcc c d = Set.Icc c d := Set.uIcc_of_le hcd
  have hac := (ContDiffOn.absolutelyContinuousOnInterval fun t ht ↦ ((hf _ (hmap t (hIcc ▸
    ht))).comp t ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffAt).contDiffWithinAt
    ).congr fun t ht ↦ (hEq t (hIcc ▸ ht)).symm
  have hsub : ∀ t ∈ Set.Ioo c d, phaseOneForm (w t) (fun _ ↦ Manifold.curveVelocity 𝓘(ℝ, ℂ) w t) =
      a * ((f (a * t + b))⁻¹ * deriv f (a * t + b)).im := fun t ht ↦ by
    have hev : w =ᶠ[nhds t] fun s ↦ f (a * s + b) := Filter.eventuallyEq_of_mem
      (mem_nhds_iff.mpr ⟨Set.Ioo c d, Set.Ioo_subset_Icc_self, isOpen_Ioo, ht⟩) hEq
    have hft := ((hf _ (hmap t (Set.Ioo_subset_Icc_self ht))).differentiableAt
      one_ne_zero).hasDerivAt.scomp t ((by simpa using ((hasDerivAt_id t).const_mul a).add_const b
        : HasDerivAt (fun s : ℝ ↦ a * s + b) a t))
    rw [TauCeti.Manifold.curveVelocity_eq_deriv, phaseOneForm_apply_fun_eq_im, hev.eq_of_nhds, show
      deriv w t = (a : ℂ) * deriv f (a * t + b) by
        rw [hev.deriv_eq]; simpa [Function.comp_def, Complex.real_smul] using hft.deriv]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hc : ContinuousOn (fun s ↦ ((f s)⁻¹ * deriv f s).im) (Set.Icc 0 1) :=
    Complex.continuous_im.comp_continuousOn ((ContinuousOn.inv₀ (fun t ht ↦ (hf t
      ht).continuousAt.continuousWithinAt) hf0).mul fun t ht ↦ by
      rw [show deriv f = fun s ↦ fderiv ℝ f s 1 by ext; exact fderiv_apply_one_eq_deriv.symm]
      exact ((ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).continuous.continuousAt.comp
        ((hf t ht).continuousAt_fderiv one_ne_zero)).continuousWithinAt)
  have hint : IntervalIntegrable (fun t ↦ a * ((f (a * t + b))⁻¹ * deriv f (a * t + b)).im)
      MeasureTheory.volume c d := ContinuousOn.intervalIntegrable <| by
    rw [hIcc]; exact continuousOn_const.mul (hc.comp
      (by fun_prop : Continuous fun t : ℝ ↦ a * t + b).continuousOn hmap)
  exact ⟨hac, intervalIntegrable_congr_Ioo hcd hint hsub, by
    rw [TauCeti.pathIntegral_def, intervalIntegral.integral_congr_uIoo fun t ht ↦ hsub t (by
      rwa [Set.uIoo_of_le hcd] at ht), intervalIntegral.integral_const_mul, ← smul_eq_mul a,
      intervalIntegral.smul_integral_comp_mul_add (f := fun s ↦ ((f s)⁻¹ * deriv f s).im) a b,
      hu, hv]⟩

/-- Two-$C^1$-path phase difference quantization away from nodal lines (Sec. 2, line 70). -/
theorem pathDifference_pullbackPhaseOneForm_quantized {ψ : ParamVec → ℂ} {γ₁ γ₂ : ℝ → ParamVec}
    (hψ : ∀ R ∉ ψ ⁻¹' {0}, ContDiffAt ℝ 1 ψ R) (hγ₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 γ₁ t)
    (hγ₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 γ₂ t) (h0 : γ₁ 0 = γ₂ 0) (h1 : γ₁ 1 = γ₂ 1)
    (havoid₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₁ t ∉ ψ ⁻¹' {0})
    (havoid₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₂ t ∉ ψ ⁻¹' {0}) : ∃ m : ℤ,
    TauCeti.pathIntegral (pullbackPhaseOneForm ψ) γ₁ 0 1 -
      TauCeti.pathIntegral (pullbackPhaseOneForm ψ) γ₂ 0 1 = 2 * Real.pi * (m : ℝ) := by
  let ℓ : ℝ → ParamVec := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 - 2 * t)
  let w : ℝ → ℂ := fun t ↦ ψ (ℓ t)
  have hp1 := pathIntegral_affine_piece (f := ψ ∘ γ₁) (w := w) (a := 2) (b := 0) (c := 0)
    (d := 1 / 2) (u := 0) (v := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ (hψ _ (havoid₁ t ht)).comp t (hγ₁ t ht)) havoid₁ (fun t ht ↦ ⟨by linarith [ht.1],
      by linarith [ht.2]⟩)
    (fun t ht ↦ by dsimp only [w, ℓ]; split_ifs <;> [norm_num; linarith [ht.2]])
  have hp2 := pathIntegral_affine_piece (f := ψ ∘ γ₂) (w := w) (a := -2) (b := 2) (c := 1 / 2)
    (d := 1) (u := 1) (v := 0) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ (hψ _ (havoid₂ t ht)).comp t (hγ₂ t ht)) havoid₂ (fun t ht ↦ ⟨by linarith [ht.2],
      by linarith [ht.1]⟩) fun t ht ↦ by
      dsimp only [w, ℓ]; split_ifs with hle
      · rw [le_antisymm hle ht.1]; norm_num [h1]
      · dsimp only [Function.comp_apply]; ring_nf
  have hw_avoid : ∀ t ∈ Set.uIcc (0 : ℝ) 1, w t ≠ 0 := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht; dsimp only [w, ℓ]; split_ifs
    · exact havoid₁ _ ⟨by linarith [ht.1], by linarith⟩
    · exact havoid₂ _ ⟨by linarith [ht.2], by linarith⟩
  obtain ⟨m, hm⟩ := pathIntegral_phaseOneForm_closed_quantized (hp1.1.trans hp2.1)
    (by dsimp only [w, ℓ]; split_ifs <;> first | linarith | norm_num [h0]) hw_avoid
  have hp_eq : ∀ {γ : ℝ → ParamVec}, (∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 γ t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ ψ ⁻¹' {0}) → TauCeti.pathIntegral (pullbackPhaseOneForm ψ)
        γ 0 1 = ∫ s in (0 : ℝ)..1, (((ψ ∘ γ) s)⁻¹ * deriv (ψ ∘ γ) s).im := fun hγ hav ↦ by
    rw [pathIntegral_pullbackPhaseOneForm_eq (fun t ht ↦ (hγ t (Set.Ioo_subset_Icc_self (by
      simpa using ht))).differentiableAt one_ne_zero) (fun t ht ↦ (hψ _ (hav t
      (Set.Ioo_subset_Icc_self (by simpa using ht)))).differentiableAt one_ne_zero),
      TauCeti.pathIntegral_def]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [TauCeti.Manifold.curveVelocity_eq_deriv, phaseOneForm_apply_fun_eq_im]
  exact ⟨m, by rw [hp_eq hγ₁ havoid₁, hp_eq hγ₂ havoid₂, ← hm,
    ← TauCeti.pathIntegral_add_adjacent hp1.2.1 hp2.2.1, hp1.2.2, hp2.2.2,
    intervalIntegral.integral_symm 0 1, sub_eq_add_neg]⟩

end Papers.arxiv_2409_02144
