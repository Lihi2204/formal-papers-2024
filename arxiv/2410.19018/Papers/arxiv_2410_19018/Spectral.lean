module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   Domingo Alberto Tarzia, "Bilayer one-dimensional Convection-Diffusion-Reaction-Source
   problem. Analytical and numerical solution", arXiv:2410.19018 (v1),
   https://arxiv.org/abs/2410.19018, DOI: https://doi.org/10.1016/j.ijthermalsci.2024.109471.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19018.Orthogonality
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spatial Eigenfunctions and Transcendental Eigenvalue Equation

Formalization of Sections 3 (eigenvalue problem) and 4 of Guillermo Federico Umbricht,
Diana Rubio, and Domingo Alberto Tarzia, *Bilayer one-dimensional
Convection-Diffusion-Reaction-Source problem. Analytical and numerical solution*,
`arXiv:2410.19018v1` (DOI: `10.1016/j.ijthermalsci.2024.109471`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_19018.PhysicalParams.omega1`,
  `Papers.arxiv_2410_19018.PhysicalParams.omega2`: spatial frequencies `\omega_{1,n}(\lambda)`
  and `\omega_{2,n}(\lambda)` (`\eqref{Omegas}`, `\eqref{Omegasbis}`).
- `Papers.arxiv_2410_19018.PhysicalParams.modalA`,
  `Papers.arxiv_2410_19018.PhysicalParams.modalB`,
  `Papers.arxiv_2410_19018.PhysicalParams.regModalA`: layer-2 modal amplitudes (`\eqref{An}`,
  `\eqref{Bn}`, `\eqref{An2}`, `\eqref{Bn2}`) and their removable-singularity-free form.
- `Papers.arxiv_2410_19018.PhysicalParams.spatialMode1`,
  `Papers.arxiv_2410_19018.PhysicalParams.spatialMode2`,
  `Papers.arxiv_2410_19018.PhysicalParams.regSpatialMode2`: spatial eigenfunctions
  (`\eqref{fs2}`).
- `Papers.arxiv_2410_19018.PhysicalParams.qFun`,
  `Papers.arxiv_2410_19018.PhysicalParams.rFun`,
  `Papers.arxiv_2410_19018.PhysicalParams.charFn`,
  `Papers.arxiv_2410_19018.PhysicalParams.sturmLiouville_iff_tan_eq`: transcendental eigenvalue
  equation `\tan(\omega_2(\lambda)) = r(\lambda)` (`\eqref{Tang}`, `\eqref{Tangbis}`,
  `\eqref{OtroAuxbis}`) and its cleared-denominator characteristic equation.

## Source correspondence

- `Paper_GUDRDT_23Oct2024.tex`:
  - Section 3 (`\eqref{fs}`--`\eqref{Tang}`, lines 430--503): `omega1`, `omega2`, `modalA`,
    `modalB`, `spatialMode1`, `spatialMode2`, `sturmLiouville_iff_tan_eq`.
  - Section 4 (`\eqref{Tangbis}`--`\eqref{OtroAuxbis}`, Case 1, Case 2, Tables `\ref{PPC1}`--
    `\ref{PPC2}`, lines 560--714): `qFun`, `rFun`, `charFn`, `charFn_neg` (see also
    `EigenvalueExistence.lean`).
-/

namespace Papers.arxiv_2410_19018

public section

namespace PhysicalParams

/-! ### Spatial Frequencies (`\eqref{Omegas}`, `\eqref{Omegasbis}`) -/

/-- Layer-1 spatial frequency `\omega_1(\lambda) = \sqrt{(\lambda^2 + \psi_1) / \bar{\alpha}}`
(`\eqref{Omegas}`, `\eqref{Omegasbis}`). -/
@[expose] noncomputable def omega1 (p : PhysicalParams) (lam : ℝ) : ℝ :=
  Real.sqrt ((lam ^ 2 + p.psi1) / p.alphaBar)

/-- Layer-2 spatial frequency `\omega_2(\lambda) = \sqrt{\lambda^2 + \psi_2}`
(`\eqref{Omegas}`, `\eqref{Omegasbis}`). -/
@[expose] noncomputable def omega2 (p : PhysicalParams) (lam : ℝ) : ℝ :=
  Real.sqrt (lam ^ 2 + p.psi2)

/-- Unapplied definition lemma for `omega1`. -/
theorem omega1_def (p : PhysicalParams) (lam : ℝ) :
    p.omega1 lam = Real.sqrt ((lam ^ 2 + p.psi1) / p.alphaBar) := rfl

/-- Unapplied definition lemma for `omega2`. -/
theorem omega2_def (p : PhysicalParams) (lam : ℝ) :
    p.omega2 lam = Real.sqrt (lam ^ 2 + p.psi2) := rfl

/-- Even symmetry `\omega_1(-\lambda) = \omega_1(\lambda)`. -/
@[simp]
theorem omega1_neg (p : PhysicalParams) (lam : ℝ) : p.omega1 (-lam) = p.omega1 lam := by
  simp [omega1_def]

/-- Even symmetry `\omega_2(-\lambda) = \omega_2(\lambda)`. -/
@[simp]
theorem omega2_neg (p : PhysicalParams) (lam : ℝ) : p.omega2 (-lam) = p.omega2 lam := by
  simp [omega2_def]

/-- Strict positivity of `\omega_1(\lambda)` when `\lambda^2 + \psi_1 > 0`. -/
theorem omega1_pos (p : PhysicalParams) {lam : ℝ} (h : 0 < lam ^ 2 + p.psi1) :
    0 < p.omega1 lam :=
  Real.sqrt_pos.mpr (div_pos h p.alphaBar_pos)

/-- Strict positivity of `\omega_2(\lambda)` when `\lambda^2 + \psi_2 > 0`. -/
theorem omega2_pos (p : PhysicalParams) {lam : ℝ} (h : 0 < lam ^ 2 + p.psi2) :
    0 < p.omega2 lam :=
  Real.sqrt_pos.mpr h

/-- Layer-1 dispersion identity `\bar{\alpha} \omega_1(\lambda)^2 = \lambda^2 + \psi_1`
when `\lambda^2 + \psi_1 ≥ 0`. -/
theorem alphaBar_mul_omega1_sq (p : PhysicalParams) {lam : ℝ} (h : 0 ≤ lam ^ 2 + p.psi1) :
    p.alphaBar * p.omega1 lam ^ 2 = lam ^ 2 + p.psi1 := by
  rw [omega1_def, Real.sq_sqrt (div_nonneg h (le_of_lt p.alphaBar_pos))]
  exact mul_div_cancel₀ _ (ne_of_gt p.alphaBar_pos)

/-- Layer-2 dispersion identity `\omega_2(\lambda)^2 = \lambda^2 + \psi_2`
when `\lambda^2 + \psi_2 ≥ 0`. -/
theorem omega2_sq (p : PhysicalParams) {lam : ℝ} (h : 0 ≤ lam ^ 2 + p.psi2) :
    p.omega2 lam ^ 2 = lam ^ 2 + p.psi2 := by
  rw [omega2_def, Real.sq_sqrt h]

/-! ### Modal Amplitudes and Spatial Eigenfunctions (`\eqref{fs2}`, `\eqref{An}`, `\eqref{Bn}`) -/

/-- Interface coupling combination `\phi f_1(\bar{l}) + \mu f_1'(\bar{l})` appearing in
`\eqref{An}` and `\eqref{Bn}`. -/
@[expose] noncomputable def interfaceC0 (p : PhysicalParams) (lam : ℝ) : ℝ :=
  Real.sin (p.omega1 lam * p.lBar) *
      (p.phi * (p.biBar1 / p.omega1 lam) - p.mu * p.omega1 lam) +
    Real.cos (p.omega1 lam * p.lBar) * (p.phi + p.mu * p.biBar1)

/-- Interface flux combination `\eta f_1(\bar{l}) + \varphi f_1'(\bar{l})` appearing in
`\eqref{Bn}`. -/
@[expose] noncomputable def interfaceD0 (p : PhysicalParams) (lam : ℝ) : ℝ :=
  Real.sin (p.omega1 lam * p.lBar) *
      (p.eta * (p.biBar1 / p.omega1 lam) - p.varphi * p.omega1 lam) +
    Real.cos (p.omega1 lam * p.lBar) * (p.eta + p.varphi * p.biBar1)

/-- Layer-2 sine amplitude `B_n(\lambda)` (`\eqref{Bn}`, `\eqref{Bn2}`). -/
@[expose] noncomputable def modalB (p : PhysicalParams) (lam : ℝ) : ℝ :=
  Real.sin (p.omega2 lam * p.lBar) * p.interfaceC0 lam +
    (Real.cos (p.omega2 lam * p.lBar) / p.omega2 lam) * p.interfaceD0 lam

/-- Layer-2 cosine amplitude `A_n(\lambda)` (`\eqref{An}`, `\eqref{An2}`). -/
@[expose] noncomputable def modalA (p : PhysicalParams) (lam : ℝ) : ℝ :=
  (Real.sin (p.omega1 lam * p.lBar) / Real.cos (p.omega2 lam * p.lBar)) *
      (p.phi * (p.biBar1 / p.omega1 lam) - p.mu * p.omega1 lam) +
    (Real.cos (p.omega1 lam * p.lBar) / Real.cos (p.omega2 lam * p.lBar)) *
      (p.phi + p.mu * p.biBar1) -
    Real.tan (p.omega2 lam * p.lBar) * p.modalB lam

/-- Removable-singularity-free representation of `A_n(\lambda)` valid even when
`\cos(\omega_2(\lambda) \bar{l}) = 0`. -/
@[expose] noncomputable def regModalA (p : PhysicalParams) (lam : ℝ) : ℝ :=
  Real.cos (p.omega2 lam * p.lBar) * p.interfaceC0 lam -
    (Real.sin (p.omega2 lam * p.lBar) / p.omega2 lam) * p.interfaceD0 lam

/-- Unapplied definition lemma for `interfaceC0`. -/
theorem interfaceC0_def (p : PhysicalParams) (lam : ℝ) :
    p.interfaceC0 lam =
      Real.sin (p.omega1 lam * p.lBar) *
          (p.phi * (p.biBar1 / p.omega1 lam) - p.mu * p.omega1 lam) +
        Real.cos (p.omega1 lam * p.lBar) * (p.phi + p.mu * p.biBar1) := rfl

/-- Unapplied definition lemma for `interfaceD0`. -/
theorem interfaceD0_def (p : PhysicalParams) (lam : ℝ) :
    p.interfaceD0 lam =
      Real.sin (p.omega1 lam * p.lBar) *
          (p.eta * (p.biBar1 / p.omega1 lam) - p.varphi * p.omega1 lam) +
        Real.cos (p.omega1 lam * p.lBar) * (p.eta + p.varphi * p.biBar1) := rfl

/-- Unapplied definition lemma for `modalB`. -/
theorem modalB_def (p : PhysicalParams) (lam : ℝ) :
    p.modalB lam =
      Real.sin (p.omega2 lam * p.lBar) * p.interfaceC0 lam +
        (Real.cos (p.omega2 lam * p.lBar) / p.omega2 lam) * p.interfaceD0 lam := rfl

/-- Unapplied definition lemma for `modalA`. -/
theorem modalA_def (p : PhysicalParams) (lam : ℝ) :
    p.modalA lam =
      (Real.sin (p.omega1 lam * p.lBar) / Real.cos (p.omega2 lam * p.lBar)) *
          (p.phi * (p.biBar1 / p.omega1 lam) - p.mu * p.omega1 lam) +
        (Real.cos (p.omega1 lam * p.lBar) / Real.cos (p.omega2 lam * p.lBar)) *
          (p.phi + p.mu * p.biBar1) -
        Real.tan (p.omega2 lam * p.lBar) * p.modalB lam := rfl

/-- Away from `\cos(\omega_2(\lambda) \bar{l}) = 0`, `modalA` equals `regModalA`. -/
theorem modalA_eq_regModalA (p : PhysicalParams) {lam : ℝ}
    (hcos : Real.cos (p.omega2 lam * p.lBar) ≠ 0) :
    p.modalA lam = p.regModalA lam := by
  rw [modalA_def, regModalA, modalB_def, interfaceC0, Real.tan_eq_sin_div_cos]
  set s := Real.sin (p.omega2 lam * p.lBar)
  set c := Real.cos (p.omega2 lam * p.lBar)
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  apply (mul_right_inj' hcos).mp
  have h1 :
      c * ((Real.sin (p.omega1 lam * p.lBar) / c) *
          (p.phi * (p.biBar1 / p.omega1 lam) - p.mu * p.omega1 lam) +
        (Real.cos (p.omega1 lam * p.lBar) / c) * (p.phi + p.mu * p.biBar1) -
        (s / c) * (s * (Real.sin (p.omega1 lam * p.lBar) *
            (p.phi * (p.biBar1 / p.omega1 lam) - p.mu * p.omega1 lam) +
          Real.cos (p.omega1 lam * p.lBar) * (p.phi + p.mu * p.biBar1)) +
          (c / p.omega2 lam) * p.interfaceD0 lam)) =
      (1 - s ^ 2) * (Real.sin (p.omega1 lam * p.lBar) *
          (p.phi * (p.biBar1 / p.omega1 lam) - p.mu * p.omega1 lam) +
        Real.cos (p.omega1 lam * p.lBar) * (p.phi + p.mu * p.biBar1)) -
        c * (s / p.omega2 lam * p.interfaceD0 lam) := by
    field_simp
    ring
  rw [h1]
  have hc2 : 1 - s ^ 2 = c ^ 2 := by linarith
  rw [hc2]
  ring

/-- Layer-1 spatial eigenfunction `f_{1,n}(y) = \cos(\omega_1 y) + (\overline{Bi}_1/\omega_1)
\sin(\omega_1 y)` (`\eqref{fs2}` with `A_{1,n} = 1, B_{1,n} = \overline{Bi}_1/\omega_1`). -/
@[expose] noncomputable def spatialMode1 (p : PhysicalParams) (lam y : ℝ) : ℝ :=
  Real.cos (p.omega1 lam * y) + (p.biBar1 / p.omega1 lam) * Real.sin (p.omega1 lam * y)

/-- Layer-2 spatial eigenfunction `f_{2,n}(y) = A_n \cos(\omega_2 y) + B_n \sin(\omega_2 y)`
(`\eqref{fs2}`). -/
@[expose] noncomputable def spatialMode2 (p : PhysicalParams) (lam y : ℝ) : ℝ :=
  p.modalA lam * Real.cos (p.omega2 lam * y) + p.modalB lam * Real.sin (p.omega2 lam * y)

/-- Regularized layer-2 spatial eigenfunction using `regModalA`. -/
@[expose] noncomputable def regSpatialMode2 (p : PhysicalParams) (lam y : ℝ) : ℝ :=
  p.regModalA lam * Real.cos (p.omega2 lam * y) + p.modalB lam * Real.sin (p.omega2 lam * y)

/-- Unapplied definition lemma for `spatialMode1`. -/
theorem spatialMode1_def (p : PhysicalParams) (lam y : ℝ) :
    p.spatialMode1 lam y =
      Real.cos (p.omega1 lam * y) + (p.biBar1 / p.omega1 lam) * Real.sin (p.omega1 lam * y) := rfl

/-- Unapplied definition lemma for `spatialMode2`. -/
theorem spatialMode2_def (p : PhysicalParams) (lam y : ℝ) :
    p.spatialMode2 lam y =
      p.modalA lam * Real.cos (p.omega2 lam * y) + p.modalB lam * Real.sin (p.omega2 lam * y) := rfl

/-- Away from `\cos(\omega_2(\lambda) \bar{l}) = 0`, `spatialMode2` equals `regSpatialMode2`. -/
theorem spatialMode2_eq_regSpatialMode2 (p : PhysicalParams) {lam : ℝ}
    (hcos : Real.cos (p.omega2 lam * p.lBar) ≠ 0) (y : ℝ) :
    p.spatialMode2 lam y = p.regSpatialMode2 lam y := by
  simp only [spatialMode2, regSpatialMode2, p.modalA_eq_regModalA hcos]

/-! ### Derivative and Sturm-Liouville Satisfaction Helpers -/

private lemma contDiff_trig_combo (A B ω : ℝ) :
    ContDiff ℝ 2 (fun y ↦ A * Real.cos (ω * y) + B * Real.sin (ω * y)) := by
  have hlin : ContDiff ℝ 2 (fun y : ℝ ↦ ω * y) := contDiff_const.mul contDiff_id
  exact (contDiff_const.mul (Real.contDiff_cos.comp hlin)).add
    (contDiff_const.mul (Real.contDiff_sin.comp hlin))

private lemma hasDerivAt_trig_combo (A B ω y : ℝ) :
    HasDerivAt (fun y' ↦ A * Real.cos (ω * y') + B * Real.sin (ω * y'))
      (-A * ω * Real.sin (ω * y) + B * ω * Real.cos (ω * y)) y := by
  have hlin : HasDerivAt (fun y' : ℝ ↦ ω * y') ω y := by
    simpa [mul_comm] using (hasDerivAt_id y).const_mul ω
  have h1 := ((Real.hasDerivAt_cos (ω * y)).comp y hlin).const_mul A
  have h2 := ((Real.hasDerivAt_sin (ω * y)).comp y hlin).const_mul B
  dsimp [Function.comp] at h1 h2
  convert h1.add h2 using 1
  ring

private lemma deriv_trig_combo (A B ω y : ℝ) :
    deriv (fun y' ↦ A * Real.cos (ω * y') + B * Real.sin (ω * y')) y =
      -A * ω * Real.sin (ω * y) + B * ω * Real.cos (ω * y) :=
  (hasDerivAt_trig_combo A B ω y).deriv

private lemma deriv2_trig_combo (A B ω y : ℝ) :
    deriv (deriv (fun y' ↦ A * Real.cos (ω * y') + B * Real.sin (ω * y'))) y =
      -ω ^ 2 * (A * Real.cos (ω * y) + B * Real.sin (ω * y)) := by
  have heq : deriv (fun y' ↦ A * Real.cos (ω * y') + B * Real.sin (ω * y')) =
      fun y' ↦ (-A * ω) * Real.sin (ω * y') + (B * ω) * Real.cos (ω * y') := by
    ext y'
    exact deriv_trig_combo A B ω y'
  rw [heq]
  have hlin : HasDerivAt (fun y' : ℝ ↦ ω * y') ω y := by
    simpa [mul_comm] using (hasDerivAt_id y).const_mul ω
  have h1 := ((Real.hasDerivAt_sin (ω * y)).comp y hlin).const_mul (-A * ω)
  have h2 := ((Real.hasDerivAt_cos (ω * y)).comp y hlin).const_mul (B * ω)
  dsimp [Function.comp] at h1 h2
  convert (h1.add h2).deriv using 1
  ring

private lemma spatialMode1_deriv (p : PhysicalParams) (lam y : ℝ) :
    deriv (p.spatialMode1 lam) y =
      -p.omega1 lam * Real.sin (p.omega1 lam * y) +
        (p.biBar1 / p.omega1 lam) * p.omega1 lam * Real.cos (p.omega1 lam * y) := by
  have heq : p.spatialMode1 lam =
      fun y' ↦ 1 * Real.cos (p.omega1 lam * y') +
        (p.biBar1 / p.omega1 lam) * Real.sin (p.omega1 lam * y') := by
    ext y'; simp [spatialMode1]
  rw [heq, deriv_trig_combo]
  ring

private lemma regSpatialMode2_deriv (p : PhysicalParams) (lam y : ℝ) :
    deriv (p.regSpatialMode2 lam) y =
      -p.regModalA lam * p.omega2 lam * Real.sin (p.omega2 lam * y) +
        p.modalB lam * p.omega2 lam * Real.cos (p.omega2 lam * y) :=
  deriv_trig_combo (p.regModalA lam) (p.modalB lam) (p.omega2 lam) y

/-- For any `\lambda` with `\lambda^2 + \psi_1 > 0` and `\lambda^2 + \psi_2 > 0`,
`(spatialMode1, regSpatialMode2)` automatically satisfies smoothness, both Sturm-Liouville
ODEs, the left Robin boundary condition at `y = 0`, and both interface conditions at `y = \bar{l}`.
-/
theorem regSpatialModes_interior_and_interface (p : PhysicalParams) {lam : ℝ}
    (h1 : 0 < lam ^ 2 + p.psi1) (h2 : 0 < lam ^ 2 + p.psi2) :
    ContDiff ℝ 2 (p.spatialMode1 lam) ∧
    ContDiff ℝ 2 (p.regSpatialMode2 lam) ∧
    (∀ y ∈ Set.Ioo 0 p.lBar,
      p.alphaBar * deriv (deriv (p.spatialMode1 lam)) y + p.psi1 * p.spatialMode1 lam y =
        -lam ^ 2 * p.spatialMode1 lam y) ∧
    (∀ y ∈ Set.Ioo p.lBar 1,
      deriv (deriv (p.regSpatialMode2 lam)) y + p.psi2 * p.regSpatialMode2 lam y =
        -lam ^ 2 * p.regSpatialMode2 lam y) ∧
    deriv (p.spatialMode1 lam) 0 = p.biBar1 * p.spatialMode1 lam 0 ∧
    p.regSpatialMode2 lam p.lBar =
      p.phi * p.spatialMode1 lam p.lBar + p.mu * deriv (p.spatialMode1 lam) p.lBar ∧
    deriv (p.regSpatialMode2 lam) p.lBar =
      p.eta * p.spatialMode1 lam p.lBar + p.varphi * deriv (p.spatialMode1 lam) p.lBar := by
  have hω1 : p.omega1 lam ≠ 0 := ne_of_gt (p.omega1_pos h1)
  have hω2 : p.omega2 lam ≠ 0 := ne_of_gt (p.omega2_pos h2)
  have hd1 := p.alphaBar_mul_omega1_sq (le_of_lt h1)
  have hd2 := p.omega2_sq (le_of_lt h2)
  have hf1_eq : p.spatialMode1 lam =
      fun y' ↦ 1 * Real.cos (p.omega1 lam * y') +
        (p.biBar1 / p.omega1 lam) * Real.sin (p.omega1 lam * y') := by
    ext y'; simp [spatialMode1]
  have hf2_eq : p.regSpatialMode2 lam =
      fun y' ↦ p.regModalA lam * Real.cos (p.omega2 lam * y') +
        p.modalB lam * Real.sin (p.omega2 lam * y') := by
    ext y'; simp [regSpatialMode2]
  have hsc2 : Real.sin (p.omega2 lam * p.lBar) ^ 2 + Real.cos (p.omega2 lam * p.lBar) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf1_eq]; exact contDiff_trig_combo _ _ _
  · exact contDiff_trig_combo _ _ _
  · intro y _
    rw [hf1_eq, deriv2_trig_combo]
    dsimp only
    calc
      p.alphaBar * (-p.omega1 lam ^ 2 *
          (1 * Real.cos (p.omega1 lam * y) +
            p.biBar1 / p.omega1 lam * Real.sin (p.omega1 lam * y))) +
        p.psi1 * (1 * Real.cos (p.omega1 lam * y) +
          p.biBar1 / p.omega1 lam * Real.sin (p.omega1 lam * y))
      _ = (-(p.alphaBar * p.omega1 lam ^ 2) + p.psi1) *
            (1 * Real.cos (p.omega1 lam * y) +
              p.biBar1 / p.omega1 lam * Real.sin (p.omega1 lam * y)) := by ring
      _ = -lam ^ 2 * (1 * Real.cos (p.omega1 lam * y) +
            p.biBar1 / p.omega1 lam * Real.sin (p.omega1 lam * y)) := by rw [hd1]; ring
  · intro y _
    rw [hf2_eq, deriv2_trig_combo]
    dsimp only
    calc
      -p.omega2 lam ^ 2 * (p.regModalA lam * Real.cos (p.omega2 lam * y) +
          p.modalB lam * Real.sin (p.omega2 lam * y)) +
        p.psi2 * (p.regModalA lam * Real.cos (p.omega2 lam * y) +
          p.modalB lam * Real.sin (p.omega2 lam * y))
      _ = (-(p.omega2 lam ^ 2) + p.psi2) *
            (p.regModalA lam * Real.cos (p.omega2 lam * y) +
              p.modalB lam * Real.sin (p.omega2 lam * y)) := by ring
      _ = -lam ^ 2 * (p.regModalA lam * Real.cos (p.omega2 lam * y) +
            p.modalB lam * Real.sin (p.omega2 lam * y)) := by rw [hd2]; ring
  · rw [spatialMode1_deriv, spatialMode1]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero]
    field_simp
    ring
  · rw [regSpatialMode2, regModalA, modalB_def, spatialMode1_deriv, spatialMode1]
    set s2 := Real.sin (p.omega2 lam * p.lBar)
    set c2 := Real.cos (p.omega2 lam * p.lBar)
    have hrot :
        (c2 * p.interfaceC0 lam - s2 / p.omega2 lam * p.interfaceD0 lam) * c2 +
          (s2 * p.interfaceC0 lam + c2 / p.omega2 lam * p.interfaceD0 lam) * s2 =
        (s2 ^ 2 + c2 ^ 2) * p.interfaceC0 lam := by
      field_simp
      ring
    rw [hrot, hsc2, one_mul, interfaceC0]
    field_simp
    ring
  · rw [regSpatialMode2_deriv, regModalA, modalB_def, spatialMode1_deriv, spatialMode1]
    set s2 := Real.sin (p.omega2 lam * p.lBar)
    set c2 := Real.cos (p.omega2 lam * p.lBar)
    have hrot :
        -(c2 * p.interfaceC0 lam - s2 / p.omega2 lam * p.interfaceD0 lam) * p.omega2 lam * s2 +
          (s2 * p.interfaceC0 lam + c2 / p.omega2 lam * p.interfaceD0 lam) * p.omega2 lam * c2 =
        (s2 ^ 2 + c2 ^ 2) * p.interfaceD0 lam := by
      field_simp
      ring
    rw [hrot, hsc2, one_mul, interfaceD0]
    field_simp
    ring

/-! ### Transcendental Eigenvalue Equation (`\eqref{Tang}`, `\eqref{Tangbis}`, `\eqref{OtroAuxbis}`)
-/

/-- Left-hand side `q(\lambda) = \tan(\omega_2(\lambda))` of the eigenvalue equation
(`\eqref{OtroAuxbis}`). -/
@[expose] noncomputable def qFun (p : PhysicalParams) (lam : ℝ) : ℝ :=
  Real.tan (p.omega2 lam)

/-- Right-hand side `r(\lambda) = (\omega_2 B - \overline{Bi}_2 A) / (\overline{Bi}_2 B +
\omega_2 A)` of the eigenvalue equation (`\eqref{OtroAuxbis}`). -/
@[expose] noncomputable def rFun (p : PhysicalParams) (lam : ℝ) : ℝ :=
  (p.omega2 lam * p.modalB lam - p.biBar2 * p.modalA lam) /
    (p.biBar2 * p.modalB lam + p.omega2 lam * p.modalA lam)

/-- Cleared-denominator characteristic function `\Phi(\lambda) = \overline{Bi}_2 f_{2,reg}(1) -
f'_{2,reg}(1)` without tangent or interface-cosine poles. -/
@[expose] noncomputable def charFn (p : PhysicalParams) (lam : ℝ) : ℝ :=
  (p.omega2 lam * p.interfaceC0 lam + p.biBar2 * (p.interfaceD0 lam / p.omega2 lam)) *
      Real.sin (p.omega2 lam * (1 - p.lBar)) +
    (p.biBar2 * p.interfaceC0 lam - p.omega2 lam * (p.interfaceD0 lam / p.omega2 lam)) *
      Real.cos (p.omega2 lam * (1 - p.lBar))

/-- Unapplied definition lemma for `qFun`. -/
theorem qFun_def (p : PhysicalParams) (lam : ℝ) : p.qFun lam = Real.tan (p.omega2 lam) := rfl

/-- Unapplied definition lemma for `rFun`. -/
theorem rFun_def (p : PhysicalParams) (lam : ℝ) :
    p.rFun lam =
      (p.omega2 lam * p.modalB lam - p.biBar2 * p.modalA lam) /
        (p.biBar2 * p.modalB lam + p.omega2 lam * p.modalA lam) := rfl

/-- Unapplied definition lemma for `charFn`. -/
theorem charFn_def (p : PhysicalParams) (lam : ℝ) :
    p.charFn lam =
      (p.omega2 lam * p.interfaceC0 lam + p.biBar2 * (p.interfaceD0 lam / p.omega2 lam)) *
          Real.sin (p.omega2 lam * (1 - p.lBar)) +
        (p.biBar2 * p.interfaceC0 lam - p.omega2 lam * (p.interfaceD0 lam / p.omega2 lam)) *
          Real.cos (p.omega2 lam * (1 - p.lBar)) := rfl

/-- Even symmetry `q(-\lambda) = q(\lambda)` (`\eqref{OtroAuxbis}`). -/
@[simp]
theorem qFun_neg (p : PhysicalParams) (lam : ℝ) : p.qFun (-lam) = p.qFun lam := by
  simp [qFun_def]

/-- Even symmetry `r(-\lambda) = r(\lambda)` (`\eqref{OtroAuxbis}`). -/
@[simp]
theorem rFun_neg (p : PhysicalParams) (lam : ℝ) : p.rFun (-lam) = p.rFun lam := by
  simp [rFun_def, modalA_def, modalB_def, interfaceC0, interfaceD0]

/-- Even symmetry `\Phi(-\lambda) = \Phi(\lambda)` of the characteristic function. -/
@[simp]
theorem charFn_neg (p : PhysicalParams) (lam : ℝ) : p.charFn (-lam) = p.charFn lam := by
  simp [charFn_def, interfaceC0, interfaceD0]

/-- Identity `\overline{Bi}_2 f_{2,reg}(1) - f'_{2,reg}(1) = \Phi(\lambda)`. -/
theorem charFn_eq_right_bc_residual (p : PhysicalParams) {lam : ℝ}
    (h2 : 0 < lam ^ 2 + p.psi2) :
    p.biBar2 * p.regSpatialMode2 lam 1 - deriv (p.regSpatialMode2 lam) 1 = p.charFn lam := by
  have hω2 : p.omega2 lam ≠ 0 := ne_of_gt (p.omega2_pos h2)
  have harg : p.omega2 lam - p.omega2 lam * p.lBar = p.omega2 lam * (1 - p.lBar) := by ring
  have hsin : Real.sin (p.omega2 lam * (1 - p.lBar)) =
      Real.sin (p.omega2 lam) * Real.cos (p.omega2 lam * p.lBar) -
        Real.cos (p.omega2 lam) * Real.sin (p.omega2 lam * p.lBar) := by
    rw [← harg, Real.sin_sub]
  have hcos : Real.cos (p.omega2 lam * (1 - p.lBar)) =
      Real.cos (p.omega2 lam) * Real.cos (p.omega2 lam * p.lBar) +
        Real.sin (p.omega2 lam) * Real.sin (p.omega2 lam * p.lBar) := by
    rw [← harg, Real.cos_sub]
  rw [regSpatialMode2, regSpatialMode2_deriv, regModalA, modalB_def, charFn_def, hsin, hcos]
  simp only [mul_one]
  field_simp
  ring

/-- Every root `\Phi(\lambda) = 0` with `\lambda^2 + \psi_1 > 0` and `\lambda^2 + \psi_2 > 0`
yields a genuine Sturm-Liouville eigenpair `(spatialMode1, regSpatialMode2)` of `\eqref{fs}`. -/
theorem isSturmLiouvilleEigenpair_of_charFn_eq_zero (p : PhysicalParams) {lam : ℝ}
    (h1 : 0 < lam ^ 2 + p.psi1) (h2 : 0 < lam ^ 2 + p.psi2) (hroot : p.charFn lam = 0) :
    p.IsSturmLiouvilleEigenpair lam (p.spatialMode1 lam) (p.regSpatialMode2 lam) := by
  rcases p.regSpatialModes_interior_and_interface h1 h2 with
    ⟨hs1, hs2, hode1, hode2, hbc0, hint1, hint2⟩
  have hres := p.charFn_eq_right_bc_residual h2
  rw [hroot] at hres
  exact ⟨hs1, hs2, hode1, hode2, hbc0, by linarith, hint1, hint2⟩

/-- **Section 3 & 4 Transcendental Eigenvalue Equivalence (`\eqref{Tang}`, `\eqref{Tangbis}`,
`\eqref{OtroAuxbis}`)**:
Away from tangent and interface-cosine poles, `(spatialMode1, spatialMode2)` is a coupled
bilayer Sturm-Liouville eigenpair if and only if `\tan(\omega_2(\lambda)) = r(\lambda)`. -/
theorem sturmLiouville_iff_tan_eq (p : PhysicalParams) {lam : ℝ}
    (h1 : 0 < lam ^ 2 + p.psi1) (h2 : 0 < lam ^ 2 + p.psi2)
    (hcosl : Real.cos (p.omega2 lam * p.lBar) ≠ 0)
    (hcos1 : Real.cos (p.omega2 lam) ≠ 0)
    (hden : p.biBar2 * p.modalB lam + p.omega2 lam * p.modalA lam ≠ 0) :
    p.IsSturmLiouvilleEigenpair lam (p.spatialMode1 lam) (p.spatialMode2 lam) ↔
      p.qFun lam = p.rFun lam := by
  have hf2_eq : p.spatialMode2 lam = p.regSpatialMode2 lam := by
    ext y; exact p.spatialMode2_eq_regSpatialMode2 hcosl y
  rw [hf2_eq]
  rcases p.regSpatialModes_interior_and_interface h1 h2 with
    ⟨hs1, hs2, hode1, hode2, hbc0, hint1, hint2⟩
  have hA : p.regModalA lam = p.modalA lam := (p.modalA_eq_regModalA hcosl).symm
  have hres : p.biBar2 * p.regSpatialMode2 lam 1 - deriv (p.regSpatialMode2 lam) 1 =
      (p.biBar2 * p.modalB lam + p.omega2 lam * p.modalA lam) * Real.sin (p.omega2 lam) -
        (p.omega2 lam * p.modalB lam - p.biBar2 * p.modalA lam) * Real.cos (p.omega2 lam) := by
    rw [regSpatialMode2, regSpatialMode2_deriv, hA]
    simp only [mul_one]
    ring
  rw [isSturmLiouvilleEigenpair_def, qFun_def, rFun_def, Real.tan_eq_sin_div_cos,
    div_eq_div_iff hcos1 hden]
  refine ⟨fun ⟨_, _, _, _, _, hbc1, _, _⟩ ↦ ?_,
    fun htan ↦ ⟨hs1, hs2, hode1, hode2, hbc0, ?_, hint1, hint2⟩⟩
  · have h0 : p.biBar2 * p.regSpatialMode2 lam 1 - deriv (p.regSpatialMode2 lam) 1 = 0 := by
      linarith
    rw [hres] at h0
    linarith
  · have h0 : p.biBar2 * p.regSpatialMode2 lam 1 - deriv (p.regSpatialMode2 lam) 1 = 0 := by
      rw [hres]
      linarith
    linarith


end PhysicalParams

end

end Papers.arxiv_2410_19018
