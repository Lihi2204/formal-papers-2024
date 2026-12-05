module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Raghurama Rao, K. S. Shrinath, Ankit
   Ruhi, Veeredhi Vasudeva Rao, "A Flexible Velocity Boltzmann Scheme for Convection-Diffusion
   Equations", arXiv:2409.20101, https://arxiv.org/abs/2409.20101. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20101.FlexibleVelocityMoments

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Kinetic Flux-Difference Splitting, Sub-Characteristic Viscosity, and Stability

Formalizes Sections 3.4, 3.5.1, 3.5.2, 3.6, the Section 9 sonic-point hybrid switch
(lines 1885--1892), and Appendix C (lines 2423--2677) of `arXiv:2409.20101v1`
(`TV-KFDS_V1.1.tex`) under standard Lean axioms on canonical `TauCeti.PDE`,
`NumericalAnalysis.FiniteVolume`, `Matrix`, `Finset`, and `Complex` carriers.

## Main declarations

* `Papers.arxiv_2409_20101.kfdsFluxDiffPos`, `kfdsFluxDiffNeg`, `kfdsMacroFluxDiffPos`,
  `kfdsMacroFluxDiffNeg`, `kfdsStep`
* `Papers.arxiv_2409_20101.chapmanEnskogViscosity`, `maxGridWaveSpeed`,
  `chapmanEnskog_fvEquilibrium_transport`, `chapmanEnskog_vanishing_diffusion_balance`,
  `chapmanEnskog_pde_of_fvbe`, `chapmanEnskog_vanishing_diffusion_witness`
* `Papers.arxiv_2409_20101.shockSpeedPos`, `shockSpeedNeg`, `kfdsPlusSpeed`,
  `kfdsPlusInterfaceFlux`, `kfdsPlusStep`, `IsCompressiveInterface`, `kfdsHybridSpeed`,
  `kfdsHybridStep`
* `Papers.arxiv_2409_20101.kineticKfdsStep`, `kfdsAmplificationFactor`,
  `kineticKfdsStep_fourier_mode`, `fvMoment_sub_fvEquilibrium_zero_implies_not_strict_pos`,
  `vonNeumann_stability_kfdsAmplificationFactor_iff`

## Source correspondence

* `TV-KFDS_V1.1.tex` (`arXiv:2409.20101v1`):
  Sections 3.4 (lines 373--514, `\label{K_update_FVM}`, `\label{2vel_KineticUpdate}`,
  `\label{2Vel_KFDS}`), 3.5.1 & Appendix C (lines 517--533, 2423--2677), 3.5.2 & Section 9
  (lines 534--612, 1885--1892, `\label{RHC}`, `\label{Interface_flux_RHC_1D_convection}`,
  `\label{Interface_flux_1D_KFVSDV}`), and 3.6 (lines 615--705, `\label{start_eqn}`,
  `\label{2DVBE_Simple}`).

## Source discrepancies

* Section 3.5.1, line 530 (`arXiv:2409.20101v1`): $\lambda = \max[a(u)_j]$ omits absolute values
  (`burgersFlux_unabsoluted_max_subcharacteristic_counterexample`), repaired by
  `maxGridWaveSpeed` (`sq_deriv_le_sq_maxGridWaveSpeed`).
* Section 3.6, lines 641--645, 684, and 698 (`arXiv:2409.20101v1`): line 645 prints $\omega < 1$
  and $\omega > 1$ instead of $\omega < 0$ and $\omega > 0$ in $\mathrm{sgn}(\omega)$
  (`line645_printed_sgn_counterexample`), line 684 prints $+ i$ in $\mathrm{RHS}^*$
  (`kfdsAmplificationFactor_ne_star_counterexample`, repaired in `star_kfdsAmplificationFactor`),
  and line 698 prints $\le 0$ in place of $\ge 0$ (`vonNeumann_line698_sign_counterexample`,
  repaired in `normSq_kfdsAmplificationFactor_le_one_iff`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2409_20101

open Set Matrix NumericalAnalysis.FiniteVolume TauCeti.PDE

/-! ### 1. Section 3.4: Flux-Difference Splitting, Macroscopic KFDS Update, and Stability -/

/-- Positive kinetic flux increment $\Lambda^+(\mathbf{f}_R - \mathbf{f}_L)$ (line 426). -/
def kfdsFluxDiffPos (lam : ℝ) (fL fR : Fin 2 → ℝ) : Fin 2 → ℝ := fvVelMatrixPos lam *ᵥ (fR - fL)

/-- Negative kinetic flux increment $\Lambda^-(\mathbf{f}_R - \mathbf{f}_L)$ (line 426). -/
def kfdsFluxDiffNeg (lam : ℝ) (fL fR : Fin 2 → ℝ) : Fin 2 → ℝ := fvVelMatrixNeg lam *ᵥ (fR - fL)

theorem kfdsFluxDiffPos_def (lam : ℝ) (fL fR : Fin 2 → ℝ) :
    kfdsFluxDiffPos lam fL fR = fvVelMatrixPos lam *ᵥ (fR - fL) := rfl
theorem kfdsFluxDiffNeg_def (lam : ℝ) (fL fR : Fin 2 → ℝ) :
    kfdsFluxDiffNeg lam fL fR = fvVelMatrixNeg lam *ᵥ (fR - fL) := rfl
@[simp, grind =] theorem kfdsFluxDiffPos_self (lam : ℝ) (f : Fin 2 → ℝ) :
    kfdsFluxDiffPos lam f f = 0 := by simp [kfdsFluxDiffPos_def]
@[simp, grind =] theorem kfdsFluxDiffNeg_self (lam : ℝ) (f : Fin 2 → ℝ) :
    kfdsFluxDiffNeg lam f f = 0 := by simp [kfdsFluxDiffNeg_def]

/-- Kinetic flux-difference splitting decomposition (`TV-KFDS_V1.1.tex`, Eq. (421)). -/
theorem kfdsKineticFlux_eq_avg_sub_fluxDiff (lam : ℝ) (fL fR : Fin 2 → ℝ) :
    kfdsKineticFlux lam fL fR =
      (1 / 2 : ℝ) • (fvVelMatrix lam *ᵥ fR + fvVelMatrix lam *ᵥ fL) -
        (1 / 2 : ℝ) • (kfdsFluxDiffPos lam fL fR - kfdsFluxDiffNeg lam fL fR) := by
  rw [kfdsFluxDiffPos_def, kfdsFluxDiffNeg_def, ← sub_mulVec, fvVelMatrixPos_sub_fvVelMatrixNeg,
    kfdsKineticFlux_eq_avg_sub_diffusive]

/-- Positive macroscopic flux increment (`TV-KFDS_V1.1.tex`, Eqs. (438)--(439)). -/
def kfdsMacroFluxDiffPos (g : ℝ → ℝ) (lam uL uR : ℝ) : ℝ :=
  (1 / 2) * (g uR - g uL) + (1 / 2) * |lam| * (uR - uL)

/-- Negative macroscopic flux increment (`TV-KFDS_V1.1.tex`, Eqs. (438)--(439)). -/
def kfdsMacroFluxDiffNeg (g : ℝ → ℝ) (lam uL uR : ℝ) : ℝ :=
  (1 / 2) * (g uR - g uL) - (1 / 2) * |lam| * (uR - uL)

theorem kfdsMacroFluxDiffPos_def (g : ℝ → ℝ) (lam uL uR : ℝ) :
    kfdsMacroFluxDiffPos g lam uL uR =
      (1 / 2) * (g uR - g uL) + (1 / 2) * |lam| * (uR - uL) := rfl
theorem kfdsMacroFluxDiffNeg_def (g : ℝ → ℝ) (lam uL uR : ℝ) :
    kfdsMacroFluxDiffNeg g lam uL uR =
      (1 / 2) * (g uR - g uL) - (1 / 2) * |lam| * (uR - uL) := rfl
@[simp, grind =] theorem kfdsMacroFluxDiffPos_self (g : ℝ → ℝ) (lam u : ℝ) :
    kfdsMacroFluxDiffPos g lam u u = 0 := by rw [kfdsMacroFluxDiffPos_def]; ring
@[simp, grind =] theorem kfdsMacroFluxDiffNeg_self (g : ℝ → ℝ) (lam u : ℝ) :
    kfdsMacroFluxDiffNeg g lam u u = 0 := by rw [kfdsMacroFluxDiffNeg_def]; ring

/-- Moment recovery of `kfdsMacroFluxDiffPos` on `fvEquilibrium` (Eq. (438)). -/
theorem fvMoment_kfdsFluxDiffPos_fvEquilibrium (g : ℝ → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (uL uR : ℝ) :
    fvMoment (kfdsFluxDiffPos lam (fvEquilibrium g lam uL) (fvEquilibrium g lam uR)) =
      kfdsMacroFluxDiffPos g lam uL uR := by
  rw [kfdsFluxDiffPos_def, mulVec_sub, fvMoment_sub,
    fvMoment_fvVelMatrixPos_fvEquilibrium g hlam uR,
    fvMoment_fvVelMatrixPos_fvEquilibrium g hlam uL, fvSplitFluxPos_def, fvSplitFluxPos_def,
    kfdsMacroFluxDiffPos_def]; ring

/-- Moment recovery of `kfdsMacroFluxDiffNeg` on `fvEquilibrium` (Eq. (438)). -/
theorem fvMoment_kfdsFluxDiffNeg_fvEquilibrium (g : ℝ → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (uL uR : ℝ) :
    fvMoment (kfdsFluxDiffNeg lam (fvEquilibrium g lam uL) (fvEquilibrium g lam uR)) =
      kfdsMacroFluxDiffNeg g lam uL uR := by
  rw [kfdsFluxDiffNeg_def, mulVec_sub, fvMoment_sub,
    fvMoment_fvVelMatrixNeg_fvEquilibrium g hlam uR,
    fvMoment_fvVelMatrixNeg_fvEquilibrium g hlam uL, fvSplitFluxNeg_def, fvSplitFluxNeg_def,
    kfdsMacroFluxDiffNeg_def]; ring

/-- Macroscopic flux-difference splitting form (`TV-KFDS_V1.1.tex`, Eq. (434)). -/
theorem kfdsInterfaceFlux_eq_avg_sub_macroFluxDiff (g : ℝ → ℝ) (lam uL uR : ℝ) :
    kfdsInterfaceFlux g lam uL uR = (1 / 2) * (g uR + g uL) -
      (1 / 2) * (kfdsMacroFluxDiffPos g lam uL uR - kfdsMacroFluxDiffNeg g lam uL uR) := by
  rw [kfdsInterfaceFlux_def, kfdsMacroFluxDiffPos_def, kfdsMacroFluxDiffNeg_def]; ring

/-- Macroscopic 1D KFDS update with interface-dependent speeds `lamFace` (Eq. (430)). -/
def kfdsStep (g : ℝ → ℝ) (dt dx : ℝ) (lamFace u : ℤ → ℝ) : ℤ → ℝ :=
  conservativeUpdate dt dx u (fun j ↦ kfdsInterfaceFlux g (lamFace j) (u j) (u (j + 1)))

theorem kfdsStep_def (g : ℝ → ℝ) (dt dx : ℝ) (lamFace u : ℤ → ℝ) :
    kfdsStep g dt dx lamFace u =
      conservativeUpdate dt dx u
        (fun j ↦ kfdsInterfaceFlux g (lamFace j) (u j) (u (j + 1))) := rfl
theorem kfdsStep_apply (g : ℝ → ℝ) (dt dx : ℝ) (lamFace u : ℤ → ℝ) (j : ℤ) :
    kfdsStep g dt dx lamFace u j =
      u j - (dt / dx) * (kfdsInterfaceFlux g (lamFace j) (u j) (u (j + 1)) -
        kfdsInterfaceFlux g (lamFace (j - 1)) (u (j - 1)) (u j)) := by
  rw [kfdsStep_def, conservativeUpdate_def, smul_eq_mul, sub_add_cancel]
@[simp] theorem kfdsStep_const (g : ℝ → ℝ) (dt dx : ℝ) (lamFace : ℤ → ℝ) (c : ℝ) :
    kfdsStep g dt dx lamFace (fun _ ↦ c) = fun _ ↦ c := by ext j; simp [kfdsStep_apply]

/-- Discrete conservation of `kfdsStep` on `[jMin, jMax]` for arbitrary interface speeds
`lamFace : ℤ → ℝ` (`TV-KFDS_V1.1.tex`, lines 155 and 417). -/
theorem sum_Icc_kfdsStep (g : ℝ → ℝ) (dt dx : ℝ) (lamFace u : ℤ → ℝ) {jMin jMax : ℤ}
    (h : jMin ≤ jMax) :
    ∑ j ∈ Finset.Icc jMin jMax, kfdsStep g dt dx lamFace u j =
      (∑ j ∈ Finset.Icc jMin jMax, u j) -
        (dt / dx) * (kfdsInterfaceFlux g (lamFace jMax) (u jMax) (u (jMax + 1)) -
          kfdsInterfaceFlux g (lamFace (jMin - 1)) (u (jMin - 1)) (u jMin)) := by
  simpa [kfdsStep_def, smul_eq_mul] using
    sum_Icc_conservativeUpdate dt dx u
      (fun j ↦ kfdsInterfaceFlux g (lamFace j) (u j) (u (j + 1))) h

/-- Exact discrete mass conservation of `kfdsStep` under matching boundary interface fluxes. -/
theorem sum_Icc_kfdsStep_eq_of_periodic (g : ℝ → ℝ) (dt dx : ℝ) (lamFace u : ℤ → ℝ)
    {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (hper : kfdsInterfaceFlux g (lamFace jMax) (u jMax) (u (jMax + 1)) =
      kfdsInterfaceFlux g (lamFace (jMin - 1)) (u (jMin - 1)) (u jMin)) :
    ∑ j ∈ Finset.Icc jMin jMax, kfdsStep g dt dx lamFace u j =
      ∑ j ∈ Finset.Icc jMin jMax, u j := by
  rw [sum_Icc_kfdsStep g dt dx lamFace u h, hper, sub_self, mul_zero, sub_zero]

/-- With uniform speed $\lambda$, `kfdsStep` coincides with Rusanov `conservativeFVStep`. -/
theorem kfdsStep_const_speed_eq_conservativeFVStep (g : ℝ → ℝ) (dt dx lam : ℝ) (u : ℤ → ℝ) :
    kfdsStep g dt dx (fun _ ↦ lam) u = conservativeFVStep (dt / dx) (rusanovFlux g |lam|) u := by
  ext j; simp [kfdsStep_apply, conservativeFVStep_apply, kfdsInterfaceFlux_eq_rusanovFlux]

/-- Preservation of `HasBoundedDiscreteTV` by uniform-speed `kfdsStep`. -/
theorem hasBoundedDiscreteTV_kfdsStep_const_speed {g : ℝ → ℝ} {aMax lam dt dx : ℝ}
    (hg : ∀ a b : ℝ, |g b - g a| ≤ aMax * |b - a|) (hsub : aMax ≤ |lam|)
    (hratio : 0 ≤ dt / dx) (hcfl : (dt / dx) * |lam| ≤ 1) {u : ℤ → ℝ}
    (hu : HasBoundedDiscreteTV u) :
    HasBoundedDiscreteTV (kfdsStep g dt dx (fun _ ↦ lam) u) := by
  rw [kfdsStep_const_speed_eq_conservativeFVStep]
  exact hasBoundedDiscreteTV_conservativeFVStep_rusanovFlux hg hsub hratio hcfl hu

/-- Total variation diminishing (TVD) bound for uniform-speed `kfdsStep`. -/
theorem discreteTotalVariation_kfdsStep_const_speed_le {g : ℝ → ℝ} {aMax lam dt dx : ℝ}
    (hg : ∀ a b : ℝ, |g b - g a| ≤ aMax * |b - a|) (hsub : aMax ≤ |lam|)
    (hratio : 0 ≤ dt / dx) (hcfl : (dt / dx) * |lam| ≤ 1) {u : ℤ → ℝ}
    (hu : HasBoundedDiscreteTV u) :
    discreteTotalVariation (kfdsStep g dt dx (fun _ ↦ lam) u) ≤ discreteTotalVariation u := by
  rw [kfdsStep_const_speed_eq_conservativeFVStep]
  exact discreteTotalVariation_conservativeFVStep_rusanovFlux_le hg hsub hratio hcfl hu

/-- Pointwise discrete maximum principle for uniform-speed `kfdsStep`. -/
theorem kfdsStep_const_speed_bounds {g : ℝ → ℝ} {aMax lam dt dx m M : ℝ}
    (hg : ∀ a b : ℝ, |g b - g a| ≤ aMax * |b - a|) (hsub : aMax ≤ |lam|)
    (hratio : 0 ≤ dt / dx) (hcfl : (dt / dx) * |lam| ≤ 1) {u : ℤ → ℝ}
    (hu_bdd : ∀ k : ℤ, m ≤ u k ∧ u k ≤ M) (j : ℤ) :
    m ≤ kfdsStep g dt dx (fun _ ↦ lam) u j ∧ kfdsStep g dt dx (fun _ ↦ lam) u j ≤ M := by
  rw [kfdsStep_const_speed_eq_conservativeFVStep]
  exact conservativeFVStep_rusanovFlux_bounds hg hsub hratio hcfl hu_bdd j

/-! ### 2. Section 3.5.1 & Appendix C: Chapman--Enskog Expansion and Sub-Characteristic Speed -/

/-- Time and space differentiability of `fvEquilibrium` along `IsQuasilinearTransportSolution`. -/
theorem differentiableAt_fvEquilibrium_of_quasilinear {g : ℝ → ℝ} (lam : ℝ) {I Ω : Set ℝ}
    {u : ℝ × ℝ → ℝ} (hsol : IsQuasilinearTransportSolution g I Ω u) {t x : ℝ}
    (ht : t ∈ I) (hx : x ∈ Ω) (i : Fin 2) :
    DifferentiableAt ℝ (fun s ↦ fvEquilibrium g lam (u (s, x)) i) t ∧
      DifferentiableAt ℝ (fun y ↦ fvEquilibrium g lam (u (t, y)) i) x := by
  obtain ⟨hut, hux, hg, _⟩ := isQuasilinearTransportSolution_iff.mp hsol t ht x hx
  fin_cases i
  · exact ⟨(hut.const_mul _).add ((hg.comp t hut).const_mul _),
      (hux.const_mul _).add ((hg.comp x hux).const_mul _)⟩
  · exact ⟨(hut.const_mul _).sub ((hg.comp t hut).const_mul _),
      (hux.const_mul _).sub ((hg.comp x hux).const_mul _)⟩

/-- First-order Chapman--Enskog transport identity (Appendix C, lines 2501--2544): along any
solution of `IsQuasilinearTransportSolution g I Ω u` with $\lambda \neq 0$,
$\partial_t \mathbf{f}^{\mathrm{eq}} + \Lambda \partial_x \mathbf{f}^{\mathrm{eq}} =
\frac{1}{2} u_x (\lambda^2 - g'(u)^2) [\frac{1}{\lambda}, -\frac{1}{\lambda}]^T$. -/
theorem chapmanEnskog_fvEquilibrium_transport {g : ℝ → ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    {I Ω : Set ℝ} {u : ℝ × ℝ → ℝ} (hsol : IsQuasilinearTransportSolution g I Ω u)
    {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) (i : Fin 2) :
    deriv (fun s ↦ fvEquilibrium g lam (u (s, x)) i) t +
        (fvVelMatrix lam *ᵥ (fun k ↦ deriv (fun y ↦ fvEquilibrium g lam (u (t, y)) k) x)) i =
      ((1 / 2) * deriv (fun y ↦ u (t, y)) x * (lam ^ 2 - (deriv g (u (t, x))) ^ 2)) *
        (![1 / lam, -(1 / lam)] i) := by
  obtain ⟨hut, hux, hg, hpde⟩ := isQuasilinearTransportSolution_iff.mp hsol t ht x hx
  set ut := deriv (fun s ↦ u (s, x)) t; set ux := deriv (fun y ↦ u (t, y)) x
  set a := deriv g (u (t, x)); have hut_eq : ut = -a * ux := by linarith
  have hgt : HasDerivAt (fun s ↦ g (u (s, x))) (a * ut) t := hg.hasDerivAt.comp t hut.hasDerivAt
  have hgx : HasDerivAt (fun y ↦ g (u (t, y))) (a * ux) x := hg.hasDerivAt.comp x hux.hasDerivAt
  have hd0t : deriv (fun s ↦ fvEquilibrium g lam (u (s, x)) 0) t =
      (1 / 2) * ut + (1 / (2 * lam)) * (a * ut) :=
    ((hut.hasDerivAt.const_mul (1 / 2)).add (hgt.const_mul (1 / (2 * lam)))).deriv
  have hd1t : deriv (fun s ↦ fvEquilibrium g lam (u (s, x)) 1) t =
      (1 / 2) * ut - (1 / (2 * lam)) * (a * ut) :=
    ((hut.hasDerivAt.const_mul (1 / 2)).sub (hgt.const_mul (1 / (2 * lam)))).deriv
  have hd0x : deriv (fun y ↦ fvEquilibrium g lam (u (t, y)) 0) x =
      (1 / 2) * ux + (1 / (2 * lam)) * (a * ux) :=
    ((hux.hasDerivAt.const_mul (1 / 2)).add (hgx.const_mul (1 / (2 * lam)))).deriv
  have hd1x : deriv (fun y ↦ fvEquilibrium g lam (u (t, y)) 1) x =
      (1 / 2) * ux - (1 / (2 * lam)) * (a * ux) :=
    ((hux.hasDerivAt.const_mul (1 / 2)).sub (hgx.const_mul (1 / (2 * lam)))).deriv
  fin_cases i
  · simp only [Fin.zero_eta, fvVelMatrix_def, mulVec_diagonal, Matrix.cons_val_zero, hd0t, hd0x,
      hut_eq]; field_simp [hlam]; ring
  · simp only [Fin.mk_one, fvVelMatrix_def, mulVec_diagonal, Matrix.cons_val_one,
      Matrix.cons_val_zero, hd1t, hd1x, hut_eq]; field_simp [hlam]; ring

/-- Effective numerical viscosity $\nu = \varepsilon (\lambda^2 - g'(u)^2)$ (Eq. (2556)). -/
def chapmanEnskogViscosity (g : ℝ → ℝ) (ε lam u : ℝ) : ℝ := ε * (lam ^ 2 - (deriv g u) ^ 2)
theorem chapmanEnskogViscosity_def (g : ℝ → ℝ) (ε lam u : ℝ) :
    chapmanEnskogViscosity g ε lam u = ε * (lam ^ 2 - (deriv g u) ^ 2) := rfl

/-- Substituting `chapmanEnskogViscosity` into `fvChapmanEnskog` recovers
$\mathbf{f}^{\mathrm{eq}} - \varepsilon(\partial_t \mathbf{f}^{\mathrm{eq}} +
\Lambda \partial_x \mathbf{f}^{\mathrm{eq}})$ (`TV-KFDS_V1.1.tex`, Eqs. (2550)--(2570)). -/
theorem fvChapmanEnskog_chapmanEnskogViscosity_eq {g : ℝ → ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    (ε : ℝ) {I Ω : Set ℝ} {u : ℝ × ℝ → ℝ} (hsol : IsQuasilinearTransportSolution g I Ω u)
    {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    fvChapmanEnskog g lam (chapmanEnskogViscosity g ε lam (u (t, x)))
        (u (t, x)) (deriv (fun y ↦ u (t, y)) x) =
      fvEquilibrium g lam (u (t, x)) -
        ε • (fun i ↦ deriv (fun s ↦ fvEquilibrium g lam (u (s, x)) i) t +
          (fvVelMatrix lam *ᵥ
            (fun k ↦ deriv (fun y ↦ fvEquilibrium g lam (u (t, y)) k) x)) i) := by
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    chapmanEnskog_fvEquilibrium_transport hlam hsol ht hx i, fvChapmanEnskog_def,
    fvViscousEquilibrium_def, chapmanEnskogViscosity_def]
  fin_cases i <;> simp <;> ring

/-- First moment of `fvChapmanEnskog` at `chapmanEnskogViscosity` (Eq. (2646)). -/
theorem fvMoment_fvVelMatrix_fvChapmanEnskog_chapmanEnskogViscosity (g : ℝ → ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (ε u ux : ℝ) :
    fvMoment (fvVelMatrix lam *ᵥ
      fvChapmanEnskog g lam (chapmanEnskogViscosity g ε lam u) u ux) =
      g u - ε * (lam ^ 2 - (deriv g u) ^ 2) * ux := by
  rw [fvMoment_fvVelMatrix_fvChapmanEnskog g hlam, chapmanEnskogViscosity_def]

/-- Vanishing-diffusion PDE recovery (Eq. (520) and Appendix C Eqs. (2651)--(2670)). -/
theorem chapmanEnskog_vanishing_diffusion_balance {g : ℝ → ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    (ε : ℝ) {u : ℝ × ℝ → ℝ} {t x : ℝ} (hut : DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (hgx : DifferentiableAt ℝ (fun y ↦ g (u (t, y))) x)
    (hvx : DifferentiableAt ℝ
      (fun y ↦ (lam ^ 2 - (deriv g (u (t, y))) ^ 2) * deriv (fun z ↦ u (t, z)) y) x) :
    let fCE : ℝ × ℝ → Fin 2 → ℝ := fun q ↦
      fvChapmanEnskog g lam (chapmanEnskogViscosity g ε lam (u q)) (u q)
        (deriv (fun z ↦ u (q.1, z)) q.2)
    DifferentiableAt ℝ (fun s ↦ fvMoment (fCE (s, x))) t ∧
      DifferentiableAt ℝ (fun y ↦ fvMoment (fvVelMatrix lam *ᵥ fCE (t, y))) x ∧
      fvMoment (fun i ↦ bgkCollision ε (fCE (t, x) i) (fvEquilibrium g lam (u (t, x)) i)) = 0 ∧
      deriv (fun s ↦ fvMoment (fCE (s, x))) t +
          deriv (fun y ↦ fvMoment (fvVelMatrix lam *ᵥ fCE (t, y))) x =
        deriv (fun s ↦ u (s, x)) t + deriv (fun y ↦ g (u (t, y))) x -
          ε * deriv
            (fun y ↦ (lam ^ 2 - (deriv g (u (t, y))) ^ 2) * deriv (fun z ↦ u (t, z)) y) x := by
  intro fCE
  have hm0 : (fun s ↦ fvMoment (fCE (s, x))) = fun s ↦ u (s, x) :=
    funext fun _ ↦ fvMoment_fvChapmanEnskog _ _ _ _ _
  have hm1 : (fun y ↦ fvMoment (fvVelMatrix lam *ᵥ fCE (t, y))) = fun y ↦ g (u (t, y)) -
      ε * ((lam ^ 2 - (deriv g (u (t, y))) ^ 2) * deriv (fun z ↦ u (t, z)) y) := by
    funext y; rw [fvMoment_fvVelMatrix_fvChapmanEnskog_chapmanEnskogViscosity g hlam]; ring
  have hd1 : HasDerivAt (fun y ↦ g (u (t, y)) -
      ε * ((lam ^ 2 - (deriv g (u (t, y))) ^ 2) * deriv (fun z ↦ u (t, z)) y))
      (deriv (fun y ↦ g (u (t, y))) x -
        ε * deriv (fun y ↦ (lam ^ 2 - (deriv g (u (t, y))) ^ 2) * deriv (fun z ↦ u (t, z)) y) x)
      x := hgx.hasDerivAt.sub (hvx.hasDerivAt.const_mul ε)
  refine ⟨hm0 ▸ hut, hm1 ▸ hd1.differentiableAt, ?_, by rw [hm0, hm1, hd1.deriv]; ring⟩
  have h0 := fvMoment_fvChapmanEnskog g lam (chapmanEnskogViscosity g ε lam (u (t, x)))
    (u (t, x)) (deriv (fun z ↦ u (t, z)) x)
  have h1 := fvMoment_fvEquilibrium g lam (u (t, x))
  rw [fvMoment_apply] at h0 h1; simp only [fvMoment_apply, bgkCollision_def]
  change -(1 / ε) * (fCE (t, x) 0 - fvEquilibrium g lam (u (t, x)) 0) +
    -(1 / ε) * (fCE (t, x) 1 - fvEquilibrium g lam (u (t, x)) 1) = 0
  linear_combination -(1 / ε) * (h0 - h1)

/-- Vanishing-diffusion PDE from the Chapman--Enskog flexible-velocity Boltzmann moment balance
(`TV-KFDS_V1.1.tex`, Eq. (520) and Appendix C Eqs. (2651)--(2670)): if the Chapman--Enskog
distribution `fCE` satisfies the moment balance of the BGK flexible-velocity Boltzmann equation at
`(t, x)`, then `u` satisfies the convection--diffusion equation
$\partial_t u + \partial_x(g(u)) = \varepsilon \partial_x((\lambda^2 - g'(u)^2) \partial_x u)$. -/
theorem chapmanEnskog_pde_of_fvbe {g : ℝ → ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    (ε : ℝ) {u : ℝ × ℝ → ℝ} {t x : ℝ} (hut : DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (hgx : DifferentiableAt ℝ (fun y ↦ g (u (t, y))) x)
    (hvx : DifferentiableAt ℝ
      (fun y ↦ (lam ^ 2 - (deriv g (u (t, y))) ^ 2) * deriv (fun z ↦ u (t, z)) y) x)
    (hbal :
      let fCE : ℝ × ℝ → Fin 2 → ℝ := fun q ↦
        fvChapmanEnskog g lam (chapmanEnskogViscosity g ε lam (u q)) (u q)
          (deriv (fun z ↦ u (q.1, z)) q.2)
      deriv (fun s ↦ fvMoment (fCE (s, x))) t +
          deriv (fun y ↦ fvMoment (fvVelMatrix lam *ᵥ fCE (t, y))) x =
        fvMoment (fun i ↦ bgkCollision ε (fCE (t, x) i) (fvEquilibrium g lam (u (t, x)) i))) :
    deriv (fun s ↦ u (s, x)) t + deriv (fun y ↦ g (u (t, y))) x =
      ε * deriv
        (fun y ↦ (lam ^ 2 - (deriv g (u (t, y))) ^ 2) * deriv (fun z ↦ u (t, z)) y) x := by
  obtain ⟨_, _, hbgk, hdiff⟩ :=
    chapmanEnskog_vanishing_diffusion_balance hlam ε hut hgx hvx
  dsimp only at hbal hbgk hdiff
  linarith

/-- Unconditional non-vacuity witness for `chapmanEnskog_vanishing_diffusion_balance` and
`chapmanEnskogViscosity` on $g(v) = 1 \cdot v$, $u(t, x) = x - 1 \cdot t$, $\lambda = 2$,
$\varepsilon = 1$ at $(t, x) = (0, 0)$. -/
theorem chapmanEnskog_vanishing_diffusion_witness :
    let g : ℝ → ℝ := fun v ↦ (1 : ℝ) * v
    let u : ℝ × ℝ → ℝ := fun q ↦ q.2 - 1 * q.1
    let lam : ℝ := 2
    let ε : ℝ := 1
    let fCE : ℝ × ℝ → Fin 2 → ℝ := fun q ↦
      fvChapmanEnskog g lam (chapmanEnskogViscosity g ε lam (u q)) (u q)
        (deriv (fun z ↦ u (q.1, z)) q.2)
    IsQuasilinearTransportSolution g univ univ u ∧
      chapmanEnskogViscosity g ε lam (u (0, 0)) = 3 ∧
      0 < chapmanEnskogViscosity g ε lam (u (0, 0)) ∧
      DifferentiableAt ℝ (fun s ↦ fvMoment (fCE (s, (0 : ℝ)))) (0 : ℝ) ∧
      DifferentiableAt ℝ (fun y ↦ fvMoment (fvVelMatrix lam *ᵥ fCE ((0 : ℝ), y))) (0 : ℝ) ∧
      fvMoment
        (fun i ↦ bgkCollision ε (fCE ((0 : ℝ), (0 : ℝ)) i)
          (fvEquilibrium g lam (u ((0 : ℝ), (0 : ℝ))) i)) = 0 ∧
      deriv (fun s ↦ fvMoment (fCE (s, (0 : ℝ)))) (0 : ℝ) +
          deriv (fun y ↦ fvMoment (fvVelMatrix lam *ᵥ fCE ((0 : ℝ), y))) (0 : ℝ) =
        deriv (fun s ↦ u (s, (0 : ℝ))) (0 : ℝ) + deriv (fun y ↦ g (u ((0 : ℝ), y))) (0 : ℝ) -
          ε * deriv
            (fun y ↦ (lam ^ 2 - (deriv g (u ((0 : ℝ), y))) ^ 2) *
              deriv (fun z ↦ u ((0 : ℝ), z)) y) (0 : ℝ) := by
  intro g u lam ε fCE
  have hsol : IsQuasilinearTransportSolution g univ univ u :=
    isQuasilinearTransportSolution_linear_travelingWave 1
  have hgderiv : ∀ v : ℝ, deriv g v = 1 := fun v ↦
    (((hasDerivAt_id v).const_mul (1 : ℝ)).congr_deriv (by ring)).deriv
  have hvisc : chapmanEnskogViscosity g ε lam (u (0, 0)) = 3 := by
    rw [chapmanEnskogViscosity_def, hgderiv]
    norm_num [ε, lam]
  have hvisc_pos : 0 < chapmanEnskogViscosity g ε lam (u (0, 0)) := by linarith
  have hpt := isQuasilinearTransportSolution_iff.mp hsol 0 (mem_univ 0) 0 (mem_univ 0)
  have hut : DifferentiableAt ℝ (fun s ↦ u (s, (0 : ℝ))) (0 : ℝ) := hpt.1
  have hgx : DifferentiableAt ℝ (fun y ↦ g (u ((0 : ℝ), y))) (0 : ℝ) :=
    hpt.2.1.const_mul (1 : ℝ)
  have hux_const : ∀ t y : ℝ, deriv (fun z ↦ u (t, z)) y = 1 := fun t y ↦
    (((hasDerivAt_id y).sub_const (1 * t)).congr_deriv (by ring)).deriv
  have hvx_eq :
      (fun y ↦ (lam ^ 2 - (deriv g (u ((0 : ℝ), y))) ^ 2) * deriv (fun z ↦ u ((0 : ℝ), z)) y) =
        fun _ ↦ (3 : ℝ) := by
    funext y
    rw [hgderiv, hux_const]
    norm_num [lam]
  have hvx : DifferentiableAt ℝ
      (fun y ↦ (lam ^ 2 - (deriv g (u ((0 : ℝ), y))) ^ 2) * deriv (fun z ↦ u ((0 : ℝ), z)) y)
      (0 : ℝ) := by
    rw [hvx_eq]
    exact differentiableAt_const (3 : ℝ)
  obtain ⟨h1, h2, h3, h4⟩ :=
    chapmanEnskog_vanishing_diffusion_balance (by norm_num : lam ≠ 0) ε hut hgx hvx
  exact ⟨hsol, hvisc, hvisc_pos, h1, h2, h3, h4⟩

/-- Sub-characteristic squared-speed equivalence (`TV-KFDS_V1.1.tex`, Eqs. (526) and (2674)). -/
theorem chapmanEnskogViscosity_nonneg_iff_sq_le {ε : ℝ} (hε : 0 < ε) (g : ℝ → ℝ) (lam u : ℝ) :
    0 ≤ chapmanEnskogViscosity g ε lam u ↔ (deriv g u) ^ 2 ≤ lam ^ 2 := by
  rw [chapmanEnskogViscosity_def, mul_nonneg_iff_of_pos_left hε, sub_nonneg]

/-- Sub-characteristic absolute-speed equivalence (`TV-KFDS_V1.1.tex`, Eqs. (526) and (2674)). -/
theorem chapmanEnskogViscosity_nonneg_iff_abs_le {ε : ℝ} (hε : 0 < ε) (g : ℝ → ℝ) (lam u : ℝ) :
    0 ≤ chapmanEnskogViscosity g ε lam u ↔ |deriv g u| ≤ |lam| := by
  rw [chapmanEnskogViscosity_nonneg_iff_sq_le hε, sq_le_sq]

/-- Counterexample noting the missing absolute value in Eq. (530) (line 530). -/
theorem burgersFlux_unabsoluted_max_subcharacteristic_counterexample :
    let u : Fin 2 → ℝ := ![-3, 1]
    let lamRaw : ℝ := max (deriv burgersFlux (u 0)) (deriv burgersFlux (u 1))
    lamRaw = 1 ∧ lamRaw ^ 2 - (deriv burgersFlux (u 0)) ^ 2 = -8 ∧
      ¬ (0 ≤ lamRaw ^ 2 - (deriv burgersFlux (u 0)) ^ 2) := by
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, deriv_burgersFlux]; norm_num

/-- Repaired maximum grid wave speed $\max_j |g'(u_j)|$ (`TV-KFDS_V1.1.tex`, line 530). -/
def maxGridWaveSpeed {ι : Type*} [Fintype ι] [Nonempty ι] (g : ℝ → ℝ) (u : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |deriv g (u j)|)
theorem maxGridWaveSpeed_def {ι : Type*} [Fintype ι] [Nonempty ι] (g : ℝ → ℝ) (u : ι → ℝ) :
    maxGridWaveSpeed g u = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |deriv g (u j)|) := rfl
theorem maxGridWaveSpeed_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (g : ℝ → ℝ) (u : ι → ℝ) :
    0 ≤ maxGridWaveSpeed g u := by
  obtain ⟨j0⟩ := ‹Nonempty ι›
  exact (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |deriv g (u j)|) (Finset.mem_univ j0))
theorem abs_deriv_le_maxGridWaveSpeed {ι : Type*} [Fintype ι] [Nonempty ι] (g : ℝ → ℝ)
    (u : ι → ℝ) (j : ι) : |deriv g (u j)| ≤ maxGridWaveSpeed g u :=
  Finset.le_sup' (fun k ↦ |deriv g (u k)|) (Finset.mem_univ j)

/-- Pointwise sub-characteristic bound $(g'(u_j))^2 \le (\mathrm{maxGridWaveSpeed}\;g\;u)^2$. -/
theorem sq_deriv_le_sq_maxGridWaveSpeed {ι : Type*} [Fintype ι] [Nonempty ι] (g : ℝ → ℝ)
    (u : ι → ℝ) (j : ι) : (deriv g (u j)) ^ 2 ≤ (maxGridWaveSpeed g u) ^ 2 :=
  sq_le_sq.mpr ((abs_deriv_le_maxGridWaveSpeed g u j).trans (le_abs_self _))

/-- On the Burgers grid state $u = [-3, 1]$, `maxGridWaveSpeed` evaluates to $3$. -/
theorem maxGridWaveSpeed_burgersFlux_neg_three_one :
    maxGridWaveSpeed burgersFlux ![-3, 1] = 3 := by
  apply le_antisymm
  · rw [maxGridWaveSpeed_def, Finset.sup'_le_iff]; intro j _
    fin_cases j <;> (simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, deriv_burgersFlux]; norm_num)
  · have h := abs_deriv_le_maxGridWaveSpeed burgersFlux ![-3, 1] 0
    simp only [Matrix.cons_val_zero, deriv_burgersFlux] at h; norm_num at h; exact h

/-! ### 3. Section 3.5.2 & Section 9: Rankine--Hugoniot Splitting, KFDS+, and Hybrid Switch -/

/-- Positive split shock speed $s^+ = (s + |s|) / 2$ (`TV-KFDS_V1.1.tex`, Eq. (565)). -/
def shockSpeedPos (s : ℝ) : ℝ := (s + |s|) / 2

/-- Negative split shock speed $s^- = (s - |s|) / 2$ (`TV-KFDS_V1.1.tex`, Eq. (565)). -/
def shockSpeedNeg (s : ℝ) : ℝ := (s - |s|) / 2

theorem shockSpeedPos_def (s : ℝ) : shockSpeedPos s = (s + |s|) / 2 := rfl
theorem shockSpeedNeg_def (s : ℝ) : shockSpeedNeg s = (s - |s|) / 2 := rfl
@[simp, grind =] theorem shockSpeedPos_add_shockSpeedNeg (s : ℝ) :
    shockSpeedPos s + shockSpeedNeg s = s := by rw [shockSpeedPos_def, shockSpeedNeg_def]; ring
@[simp, grind =] theorem shockSpeedPos_sub_shockSpeedNeg (s : ℝ) :
    shockSpeedPos s - shockSpeedNeg s = |s| := by rw [shockSpeedPos_def, shockSpeedNeg_def]; ring

/-- Split Rankine--Hugoniot characterization (`TV-KFDS_V1.1.tex`, Eqs. (575)--(587)). -/
theorem split_rankineHugoniot_iff (uL uR gL gR gI s : ℝ) :
    (gR - gI = shockSpeedPos s * (uR - uL) ∧ gI - gL = shockSpeedNeg s * (uR - uL)) ↔
      (gR - gL = s * (uR - uL) ∧ gI = (1 / 2) * (gL + gR) - (1 / 2) * |s| * (uR - uL)) := by
  rw [shockSpeedPos_def, shockSpeedNeg_def]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1 + h2, by linear_combination -(1 / 2) * h1 + (1 / 2) * h2⟩
  · rintro ⟨hRH, hgI⟩
    exact ⟨by linear_combination (1 / 2) * hRH - hgI, by linear_combination (1 / 2) * hRH + hgI⟩

/-- Rankine--Hugoniot interface speed $|s_I|$ (`TV-KFDS_V1.1.tex`, Eq. (601)). -/
def kfdsPlusSpeed (g : ℝ → ℝ) (uL uR : ℝ) : ℝ := |rankineHugoniotSpeed g uL uR|

/-- Macroscopic KFDS+ cell-interface flux (`TV-KFDS_V1.1.tex`, Eqs. (586) and (601)). -/
def kfdsPlusInterfaceFlux (g : ℝ → ℝ) (uL uR : ℝ) : ℝ :=
  kfdsInterfaceFlux g (kfdsPlusSpeed g uL uR) uL uR

/-- One-step 1D macroscopic KFDS+ finite-volume update (`TV-KFDS_V1.1.tex`, Section 3.5.2). -/
def kfdsPlusStep (g : ℝ → ℝ) (dt dx : ℝ) (u : ℤ → ℝ) : ℤ → ℝ :=
  kfdsStep g dt dx (fun j ↦ kfdsPlusSpeed g (u j) (u (j + 1))) u

theorem kfdsPlusSpeed_def (g : ℝ → ℝ) (uL uR : ℝ) :
    kfdsPlusSpeed g uL uR = |rankineHugoniotSpeed g uL uR| := rfl
theorem kfdsPlusInterfaceFlux_def (g : ℝ → ℝ) (uL uR : ℝ) :
    kfdsPlusInterfaceFlux g uL uR = kfdsInterfaceFlux g (kfdsPlusSpeed g uL uR) uL uR := rfl
theorem kfdsPlusStep_def (g : ℝ → ℝ) (dt dx : ℝ) (u : ℤ → ℝ) :
    kfdsPlusStep g dt dx u = kfdsStep g dt dx (fun j ↦ kfdsPlusSpeed g (u j) (u (j + 1))) u := rfl
@[simp, grind =] theorem kfdsPlusInterfaceFlux_self (g : ℝ → ℝ) (u : ℝ) :
    kfdsPlusInterfaceFlux g u u = g u := by rw [kfdsPlusInterfaceFlux_def, kfdsInterfaceFlux_self]

/-- Burgers specialization of `kfdsPlusSpeed` (`TV-KFDS_V1.1.tex`, Eq. (609)). -/
theorem kfdsPlusSpeed_burgersFlux {uL uR : ℝ} (hne : uL ≠ uR) :
    kfdsPlusSpeed burgersFlux uL uR = |(uL + uR) / 2| := by
  rw [kfdsPlusSpeed_def, rankineHugoniotSpeed_burgersFlux hne]

/-- Across any steady jump $g(u_L) = g(u_R)$, `kfdsPlusInterfaceFlux` equals $g(u_L)$. -/
theorem kfdsPlusInterfaceFlux_of_flux_eq {g : ℝ → ℝ} {uL uR : ℝ} (hg : g uL = g uR) :
    kfdsPlusInterfaceFlux g uL uR = g uL := by
  by_cases h : uL = uR
  · subst h; exact kfdsPlusInterfaceFlux_self g uL
  · rw [kfdsPlusInterfaceFlux_def, kfdsInterfaceFlux_def, kfdsPlusSpeed_def,
      rankineHugoniotSpeed_apply, hg, sub_self, zero_div, abs_zero]; ring

/-- Exact stationary shock capturing by `kfdsPlusStep` (`TV-KFDS_V1.1.tex`, lines 113, 1830,
1887): any discrete two-state step profile with $g(u_L) = g(u_R)$ is an exact fixed point. -/
theorem kfdsPlusStep_steady_jump_stepProfile (g : ℝ → ℝ) (dt dx : ℝ) (j0 : ℤ) {uL uR : ℝ}
    (hg : g uL = g uR) :
    kfdsPlusStep g dt dx (fun j ↦ if j ≤ j0 then uL else uR) =
      fun j ↦ if j ≤ j0 then uL else uR := by
  set u : ℤ → ℝ := fun j ↦ if j ≤ j0 then uL else uR
  have hgu : ∀ k : ℤ, g (u k) = g uL := fun k ↦ by by_cases hk : k ≤ j0 <;> simp [u, hk, hg]
  have hflux : (fun k : ℤ ↦ kfdsInterfaceFlux g (kfdsPlusSpeed g (u k) (u (k + 1)))
      (u k) (u (k + 1))) = fun _ ↦ g uL := funext fun k ↦ by
    rw [← kfdsPlusInterfaceFlux_def,
      kfdsPlusInterfaceFlux_of_flux_eq ((hgu k).trans (hgu (k + 1)).symm), hgu k]
  ext j; rw [kfdsPlusStep_def, kfdsStep_def, hflux, conservativeUpdate_const_flux]

/-- Compressive steady Burgers shock $(1, -1)$: strict Lax shock captured by `kfdsPlusStep`. -/
theorem kfdsPlusStep_burgersFlux_steady_shock (dt dx : ℝ) (j0 : ℤ) :
    IsStrictLaxShock burgersFlux 1 (-1) ∧
      kfdsPlusStep burgersFlux dt dx (fun j ↦ if j ≤ j0 then 1 else -1) =
        fun j ↦ if j ≤ j0 then 1 else -1 :=
  ⟨isStrictLaxShock_burgersFlux_one_neg_one, kfdsPlusStep_steady_jump_stepProfile burgersFlux
    dt dx j0 (by rw [burgersFlux_apply, burgersFlux_apply]; norm_num)⟩

/-- Sonic expansion-shock stationarity (`TV-KFDS_V1.1.tex`, line 1887): across $(-1, 1)$,
`IsStrictLaxShock` is false, yet `kfdsPlusStep` leaves the discontinuity stationary. -/
theorem kfdsPlusStep_burgersFlux_sonic_expansion_shock (dt dx : ℝ) (j0 : ℤ) :
    ¬ IsStrictLaxShock burgersFlux (-1) 1 ∧
      kfdsPlusStep burgersFlux dt dx (fun j ↦ if j ≤ j0 then -1 else 1) =
        fun j ↦ if j ≤ j0 then -1 else 1 :=
  ⟨not_isStrictLaxShock_burgersFlux_neg_one_one, kfdsPlusStep_steady_jump_stepProfile burgersFlux
    dt dx j0 (by rw [burgersFlux_apply, burgersFlux_apply]; norm_num)⟩

/-- Characteristic-convergence shock detector $g'(u_L) > 0 \land g'(u_R) < 0$ (line 1888). -/
def IsCompressiveInterface (g : ℝ → ℝ) (uL uR : ℝ) : Prop := 0 < deriv g uL ∧ deriv g uR < 0
@[simp, grind =] theorem isCompressiveInterface_iff (g : ℝ → ℝ) (uL uR : ℝ) :
    IsCompressiveInterface g uL uR ↔ 0 < deriv g uL ∧ deriv g uR < 0 := Iff.rfl

/-- Hybrid KFDS / KFDS+ interface speed (`TV-KFDS_V1.1.tex`, lines 1888--1890). -/
def kfdsHybridSpeed (g : ℝ → ℝ) (lamCE uL uR : ℝ) : ℝ :=
  if 0 < deriv g uL ∧ deriv g uR < 0 then kfdsPlusSpeed g uL uR else lamCE

/-- One-step 1D finite-volume update using `kfdsHybridSpeed` (lines 1888--1890). -/
def kfdsHybridStep (g : ℝ → ℝ) (dt dx lamCE : ℝ) (u : ℤ → ℝ) : ℤ → ℝ :=
  kfdsStep g dt dx (fun j ↦ kfdsHybridSpeed g lamCE (u j) (u (j + 1))) u

theorem kfdsHybridSpeed_def (g : ℝ → ℝ) (lamCE uL uR : ℝ) :
    kfdsHybridSpeed g lamCE uL uR =
      if 0 < deriv g uL ∧ deriv g uR < 0 then kfdsPlusSpeed g uL uR else lamCE := rfl
theorem kfdsHybridStep_def (g : ℝ → ℝ) (dt dx lamCE : ℝ) (u : ℤ → ℝ) :
    kfdsHybridStep g dt dx lamCE u =
      kfdsStep g dt dx (fun j ↦ kfdsHybridSpeed g lamCE (u j) (u (j + 1))) u := rfl
theorem kfdsHybridSpeed_of_isCompressiveInterface {g : ℝ → ℝ} (lamCE : ℝ) {uL uR : ℝ}
    (h : IsCompressiveInterface g uL uR) :
    kfdsHybridSpeed g lamCE uL uR = kfdsPlusSpeed g uL uR := by
  rw [kfdsHybridSpeed_def]; exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'
theorem kfdsHybridSpeed_of_not_isCompressiveInterface {g : ℝ → ℝ} (lamCE : ℝ) {uL uR : ℝ}
    (h : ¬ IsCompressiveInterface g uL uR) : kfdsHybridSpeed g lamCE uL uR = lamCE := by
  rw [kfdsHybridSpeed_def]; exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h

/-- On the compressive steady Burgers shock $(1, -1)$, `kfdsHybridSpeed` selects
`kfdsPlusSpeed burgersFlux 1 (-1) = 0`, and `kfdsHybridStep` captures the shock exactly. -/
theorem kfdsHybridStep_burgersFlux_steady_shock (dt dx lamCE : ℝ) (j0 : ℤ) :
    IsCompressiveInterface burgersFlux 1 (-1) ∧
      kfdsHybridSpeed burgersFlux lamCE 1 (-1) = kfdsPlusSpeed burgersFlux 1 (-1) ∧
      kfdsHybridSpeed burgersFlux lamCE 1 (-1) = 0 ∧
      kfdsHybridStep burgersFlux dt dx lamCE (fun j ↦ if j ≤ j0 then 1 else -1) =
        fun j ↦ if j ≤ j0 then 1 else -1 := by
  have hcomp : IsCompressiveInterface burgersFlux 1 (-1) := by
    rw [isCompressiveInterface_iff, deriv_burgersFlux, deriv_burgersFlux]; norm_num
  have hspd := kfdsHybridSpeed_of_isCompressiveInterface lamCE hcomp
  have hzero : kfdsPlusSpeed burgersFlux 1 (-1) = 0 := by
    rw [kfdsPlusSpeed_burgersFlux (by norm_num)]; norm_num
  refine ⟨hcomp, hspd, hspd.trans hzero, ?_⟩
  set u : ℤ → ℝ := fun j ↦ if j ≤ j0 then 1 else -1
  have hflux : (fun k : ℤ ↦ kfdsInterfaceFlux burgersFlux
      (kfdsHybridSpeed burgersFlux lamCE (u k) (u (k + 1))) (u k) (u (k + 1))) =
      fun _ ↦ (1 / 2 : ℝ) := funext fun k ↦ by
    dsimp [u]
    by_cases hk1 : k + 1 ≤ j0
    · simp [show k ≤ j0 by omega, hk1, burgersFlux_apply]
    · by_cases hk : k ≤ j0
      · obtain rfl : k = j0 := by omega
        simp only [le_refl, ↓reduceIte, hk1, hspd.trans hzero, kfdsInterfaceFlux_def,
          burgersFlux_apply]; norm_num
      · simp [hk, hk1, burgersFlux_apply]
  ext j; rw [kfdsHybridStep_def, kfdsStep_def, hflux, conservativeUpdate_const_flux]

/-- On the expansive sonic Burgers jump $(-1, 1)$, `kfdsHybridSpeed` selects `lamCE` and
dissolves the sonic jump (`TV-KFDS_V1.1.tex`, lines 1888--1890). -/
theorem kfdsHybridStep_burgersFlux_sonic_jump (dt dx lamCE : ℝ) (j0 : ℤ) :
    ¬ IsCompressiveInterface burgersFlux (-1) 1 ∧
      kfdsHybridSpeed burgersFlux lamCE (-1) 1 = lamCE ∧
      kfdsHybridStep burgersFlux dt dx lamCE (fun j ↦ if j ≤ j0 then -1 else 1) j0 =
        -1 + (dt / dx) * |lamCE| := by
  have hncomp : ¬ IsCompressiveInterface burgersFlux (-1) 1 := by
    rw [isCompressiveInterface_iff, deriv_burgersFlux, deriv_burgersFlux]; norm_num
  have hspd := kfdsHybridSpeed_of_not_isCompressiveInterface lamCE hncomp
  refine ⟨hncomp, hspd, ?_⟩
  simp only [kfdsHybridStep_def, kfdsStep_apply, le_refl, ↓reduceIte, show ¬ j0 + 1 ≤ j0 by omega,
    show j0 - 1 ≤ j0 by omega, sub_add_cancel, kfdsInterfaceFlux_self, hspd,
    kfdsInterfaceFlux_def, burgersFlux_apply]; ring

/-! ### 4. Section 3.6: Kinetic Upwind Stencil and Von Neumann Stability Analysis -/

/-- Kinetic finite-volume KFDS update (`TV-KFDS_V1.1.tex`, Eq. (619)). -/
def kineticKfdsStep (dt dx lam : ℝ) (f feq : ℤ → Fin 2 → ℝ) : ℤ → Fin 2 → ℝ :=
  conservativeUpdate dt dx f (fun j ↦ kfdsKineticFlux lam (feq j) (feq (j + 1)))
theorem kineticKfdsStep_def (dt dx lam : ℝ) (f feq : ℤ → Fin 2 → ℝ) :
    kineticKfdsStep dt dx lam f feq =
      conservativeUpdate dt dx f (fun j ↦ kfdsKineticFlux lam (feq j) (feq (j + 1))) := rfl

/-- Taking `fvMoment` of `kineticKfdsStep` at $\mathbf{f} = \mathbf{f}^{\mathrm{eq}}(u)$ recovers
`kfdsStep`. -/
theorem fvMoment_kineticKfdsStep_fvEquilibrium (g : ℝ → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (dt dx : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    fvMoment (kineticKfdsStep dt dx lam (fun k ↦ fvEquilibrium g lam (u k))
      (fun k ↦ fvEquilibrium g lam (u k)) j) = kfdsStep g dt dx (fun _ ↦ lam) u j := by
  rw [kineticKfdsStep_def, conservativeUpdate_def, fvMoment_sub, fvMoment_smul,
    fvMoment_sub, fvMoment_fvEquilibrium, fvMoment_kfdsKineticFlux_fvEquilibrium g hlam,
    fvMoment_kfdsKineticFlux_fvEquilibrium g hlam, sub_add_cancel, kfdsStep_apply]

/-- Componentwise positive-velocity kinetic update (`TV-KFDS_V1.1.tex`, Eq. (637) first row). -/
theorem kineticKfdsStep_zero_of_nonneg (dt dx : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (f feq : ℤ → Fin 2 → ℝ) (j : ℤ) :
    kineticKfdsStep dt dx lam f feq j 0 =
      f j 0 - (|lam| * dt / dx) * (feq j 0 - feq (j - 1) 0) := by
  simp only [kineticKfdsStep_def, conservativeUpdate_def, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, kfdsKineticFlux_def, fvVelMatrixPos_of_nonneg hlam,
    fvVelMatrixNeg_of_nonneg hlam, Pi.add_apply, mulVec_diagonal, Matrix.cons_val_zero,
    abs_of_nonneg hlam]; ring

/-- Componentwise negative-velocity kinetic update (`TV-KFDS_V1.1.tex`, Eq. (637) second row). -/
theorem kineticKfdsStep_one_of_nonneg (dt dx : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (f feq : ℤ → Fin 2 → ℝ) (j : ℤ) :
    kineticKfdsStep dt dx lam f feq j 1 =
      f j 1 - (|lam| * dt / dx) * (feq j 1 - feq (j + 1) 1) := by
  simp only [kineticKfdsStep_def, conservativeUpdate_def, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, kfdsKineticFlux_def, fvVelMatrixPos_of_nonneg hlam,
    fvVelMatrixNeg_of_nonneg hlam, Pi.add_apply, mulVec_diagonal, Matrix.cons_val_one,
    Matrix.cons_val_zero, abs_of_nonneg hlam, sub_add_cancel]; ring

/-- Complex Fourier amplification factor (`TV-KFDS_V1.1.tex`, Eq. (667)). -/
def kfdsAmplificationFactor (C r sgn θ : ℝ) : ℂ :=
  (1 : ℂ) - (C * r : ℝ) * (1 - Complex.exp (Complex.I * (sgn * θ)))
theorem kfdsAmplificationFactor_def (C r sgn θ : ℝ) :
    kfdsAmplificationFactor C r sgn θ =
      (1 : ℂ) - (C * r : ℝ) * (1 - Complex.exp (Complex.I * (sgn * θ))) := rfl

/-- Fourier eigenmode action (`TV-KFDS_V1.1.tex`, Eqs. (663)--(667)). -/
theorem fourier_mode_kfds_amplification (C r θ : ℝ) (j m : ℤ) :
    Complex.exp (Complex.I * ((j : ℂ) * θ)) -
        (C * r : ℝ) * (Complex.exp (Complex.I * ((j : ℂ) * θ)) -
          Complex.exp (Complex.I * (((j + m : ℤ) : ℂ) * θ))) =
      kfdsAmplificationFactor C r (m : ℝ) θ * Complex.exp (Complex.I * ((j : ℂ) * θ)) := by
  have hexp : Complex.exp (Complex.I * (((j + m : ℤ) : ℂ) * θ)) =
      Complex.exp (Complex.I * ((j : ℂ) * θ)) * Complex.exp (Complex.I * ((m : ℝ) * θ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp, kfdsAmplificationFactor_def]; push_cast; ring

/-- Bridge from the real kinetic update `kineticKfdsStep` to the complex Fourier symbol
`kfdsAmplificationFactor` (`TV-KFDS_V1.1.tex`, Eqs. (637)--(667)): lifting the real and imaginary
components of a plane wave $k \mapsto e^{i k \theta}$ with equilibrium-to-distribution ratio $r$
recovers `kfdsAmplificationFactor C r (-1) θ * e^{i j \theta}` on component `0` and
`kfdsAmplificationFactor C r 1 θ * e^{i j \theta}` on component `1`. -/
theorem kineticKfdsStep_fourier_mode (dt dx : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (r θ : ℝ)
    (j : ℤ) :
    let C : ℝ := |lam| * dt / dx
    let fRe : ℤ → ℝ := fun k ↦ (Complex.exp (Complex.I * ((k : ℂ) * θ))).re
    let fIm : ℤ → ℝ := fun k ↦ (Complex.exp (Complex.I * ((k : ℂ) * θ))).im
    ((kineticKfdsStep dt dx lam (fun k _ ↦ fRe k) (fun k _ ↦ r * fRe k) j 0 : ℝ) : ℂ) +
        Complex.I *
          ((kineticKfdsStep dt dx lam (fun k _ ↦ fIm k) (fun k _ ↦ r * fIm k) j 0 : ℝ) : ℂ) =
      kfdsAmplificationFactor C r (-1) θ * Complex.exp (Complex.I * ((j : ℂ) * θ)) ∧
    ((kineticKfdsStep dt dx lam (fun k _ ↦ fRe k) (fun k _ ↦ r * fRe k) j 1 : ℝ) : ℂ) +
        Complex.I *
          ((kineticKfdsStep dt dx lam (fun k _ ↦ fIm k) (fun k _ ↦ r * fIm k) j 1 : ℝ) : ℂ) =
      kfdsAmplificationFactor C r 1 θ * Complex.exp (Complex.I * ((j : ℂ) * θ)) := by
  intro C fRe fIm
  have hre_im : ∀ k : ℤ,
      ((fRe k : ℝ) : ℂ) + Complex.I * ((fIm k : ℝ) : ℂ) =
        Complex.exp (Complex.I * ((k : ℂ) * θ)) := by
    intro k
    simpa [fRe, fIm, mul_comm] using Complex.re_add_im (Complex.exp (Complex.I * ((k : ℂ) * θ)))
  have hshift : ∀ m : ℤ,
      ((fRe j : ℝ) : ℂ) + Complex.I * ((fIm j : ℝ) : ℂ) -
          (C * r : ℝ) *
            (((fRe j : ℝ) : ℂ) + Complex.I * ((fIm j : ℝ) : ℂ) -
              (((fRe (j + m) : ℝ) : ℂ) + Complex.I * ((fIm (j + m) : ℝ) : ℂ))) =
        kfdsAmplificationFactor C r (m : ℝ) θ * Complex.exp (Complex.I * ((j : ℂ) * θ)) := by
    intro m
    rw [hre_im j, hre_im (j + m)]
    exact fourier_mode_kfds_amplification C r θ j m
  constructor
  · rw [kineticKfdsStep_zero_of_nonneg dt dx hlam, kineticKfdsStep_zero_of_nonneg dt dx hlam]
    have h0 := hshift (-1)
    rw [show ((-1 : ℤ) : ℝ) = -1 by norm_num] at h0
    calc
      ((fRe j - |lam| * dt / dx * (r * fRe j - r * fRe (j - 1)) : ℝ) : ℂ) +
          Complex.I *
            ((fIm j - |lam| * dt / dx * (r * fIm j - r * fIm (j - 1)) : ℝ) : ℂ)
        = ((fRe j : ℝ) : ℂ) + Complex.I * ((fIm j : ℝ) : ℂ) -
            (C * r : ℝ) *
              (((fRe j : ℝ) : ℂ) + Complex.I * ((fIm j : ℝ) : ℂ) -
                (((fRe (j + -1) : ℝ) : ℂ) + Complex.I * ((fIm (j + -1) : ℝ) : ℂ))) := by
          simp only [C, sub_eq_add_neg]; push_cast; ring
      _ = kfdsAmplificationFactor C r (-1) θ * Complex.exp (Complex.I * ((j : ℂ) * θ)) := h0
  · rw [kineticKfdsStep_one_of_nonneg dt dx hlam, kineticKfdsStep_one_of_nonneg dt dx hlam]
    have h1 := hshift 1
    rw [show ((1 : ℤ) : ℝ) = 1 by norm_num] at h1
    calc
      ((fRe j - |lam| * dt / dx * (r * fRe j - r * fRe (j + 1)) : ℝ) : ℂ) +
          Complex.I *
            ((fIm j - |lam| * dt / dx * (r * fIm j - r * fIm (j + 1)) : ℝ) : ℂ)
        = ((fRe j : ℝ) : ℂ) + Complex.I * ((fIm j : ℝ) : ℂ) -
            (C * r : ℝ) *
              (((fRe j : ℝ) : ℂ) + Complex.I * ((fIm j : ℝ) : ℂ) -
                (((fRe (j + 1) : ℝ) : ℂ) + Complex.I * ((fIm (j + 1) : ℝ) : ℂ))) := by
          simp only [C]; push_cast; ring
      _ = kfdsAmplificationFactor C r 1 θ * Complex.exp (Complex.I * ((j : ℂ) * θ)) := h1

/-- Moment conservation implies non-positivity of the non-equilibrium perturbation
(`TV-KFDS_V1.1.tex`, lines 657--660): if `fvMoment f = fvMoment feq` and `feq ≤ f`
componentwise, then `f = feq`. Moreover, for any nonzero viscous perturbation
`fvViscousEquilibrium ν ux lam` (`ν * ux ≠ 0`, `lam ≠ 0`), its two components always have
strictly opposite signs. -/
theorem fvMoment_sub_fvEquilibrium_zero_implies_not_strict_pos :
    (∀ f feq : Fin 2 → ℝ, fvMoment f = fvMoment feq → (∀ i : Fin 2, feq i ≤ f i) → f = feq) ∧
      (∀ ν ux lam : ℝ, ν * ux ≠ 0 → lam ≠ 0 →
        fvViscousEquilibrium ν ux lam 0 * fvViscousEquilibrium ν ux lam 1 < 0) := by
  refine ⟨fun f feq hmom hle ↦ ?_, fun ν ux lam hnu hlam ↦ ?_⟩
  · rw [fvMoment_apply, fvMoment_apply] at hmom
    have h0 := hle 0
    have h1 := hle 1
    ext i
    fin_cases i
    · change f 0 = feq 0; linarith
    · change f 1 = feq 1; linarith
  · simp only [fvViscousEquilibrium_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hq : ((1 / 2 : ℝ) * ν * ux * (1 / lam)) ≠ 0 := by
      have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
      have hinv : (1 / lam) ≠ 0 := one_div_ne_zero hlam
      rw [mul_assoc (1 / 2 : ℝ) ν ux, mul_assoc]
      exact mul_ne_zero hhalf (mul_ne_zero hnu hinv)
    have hsq : 0 < ((1 / 2 : ℝ) * ν * ux * (1 / lam)) ^ 2 := sq_pos_of_ne_zero hq
    linarith [show ((1 / 2 : ℝ) * ν * ux * (1 / lam)) *
        (-((1 / 2 : ℝ) * ν * ux * (1 / lam))) =
      -(((1 / 2 : ℝ) * ν * ux * (1 / lam)) ^ 2) by ring]

/-- Euler expansion of `kfdsAmplificationFactor` for $\mathrm{sgn}^2 = 1$ (Eqs. (671)--(683)). -/
theorem kfdsAmplificationFactor_euler (C r : ℝ) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (θ : ℝ) :
    kfdsAmplificationFactor C r sgn θ =
      ((1 + C * r * Real.cos θ - C * r : ℝ) : ℂ) +
        ((C * r * sgn * Real.sin θ : ℝ) : ℂ) * Complex.I := by
  rw [kfdsAmplificationFactor_def, mul_comm Complex.I, ← Complex.ofReal_mul, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rcases sq_eq_one_iff.mp hsgn with rfl | rfl
  · simp only [one_mul]; push_cast; ring
  · simp only [neg_one_mul, Real.cos_neg, Real.sin_neg]; push_cast; ring

/-- Complex conjugate of `kfdsAmplificationFactor` for $\mathrm{sgn}^2 = 1$ (Eq. (684)). -/
theorem star_kfdsAmplificationFactor (C r : ℝ) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (θ : ℝ) :
    star (kfdsAmplificationFactor C r sgn θ) =
      ((1 + C * r * Real.cos θ - C * r : ℝ) : ℂ) -
        ((C * r * sgn * Real.sin θ : ℝ) : ℂ) * Complex.I := by
  rw [kfdsAmplificationFactor_euler C r hsgn θ, Complex.star_def, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring

/-- Squared-modulus identity (`TV-KFDS_V1.1.tex`, Eq. (694)). -/
theorem normSq_kfdsAmplificationFactor (C r : ℝ) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (θ : ℝ) :
    Complex.normSq (kfdsAmplificationFactor C r sgn θ) =
      1 - 2 * (C * r) * (1 - C * r) * (1 - Real.cos θ) := by
  rw [kfdsAmplificationFactor_euler C r hsgn θ, Complex.normSq_add_mul_I]
  linear_combination (C * r) ^ 2 * Real.cos_sq_add_sin_sq θ + (C * r * Real.sin θ) ^ 2 * hsgn

/-- Repaired single-mode von Neumann inequality (`TV-KFDS_V1.1.tex`, lines 694--698). -/
theorem normSq_kfdsAmplificationFactor_le_one_iff (C : ℝ) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (θ : ℝ) :
    Complex.normSq (kfdsAmplificationFactor C 1 sgn θ) ≤ 1 ↔
      0 ≤ 2 * C * (1 - C) * (1 - Real.cos θ) := by
  rw [normSq_kfdsAmplificationFactor C 1 hsgn θ, mul_one]; constructor <;> intro h <;> linarith

/-- Von Neumann stability for $r \in [0, 1]$ and $C \in [0, 1]$ (lines 660--703). -/
theorem norm_kfdsAmplificationFactor_le_one_of_mem_Icc {C r sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    (hC : C ∈ Icc 0 1) (hr : r ∈ Icc 0 1) (θ : ℝ) :
    ‖kfdsAmplificationFactor C r sgn θ‖ ≤ 1 := by
  have hCr0 : 0 ≤ C * r := mul_nonneg hC.1 hr.1
  have hCr1 : 0 ≤ 1 - C * r := by nlinarith [hC.1, hC.2, hr.1, hr.2]
  have hcos : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
  have hprod : 0 ≤ 2 * (C * r) * (1 - C * r) * (1 - Real.cos θ) := by positivity
  have hnsq : ‖kfdsAmplificationFactor C r sgn θ‖ ^ 2 ≤ 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_kfdsAmplificationFactor C r hsgn θ]; linarith
  exact (le_abs_self _).trans ((sq_le_sq.mp hnsq).trans_eq (abs_of_nonneg zero_le_one))

/-- Exact von Neumann Courant stability equivalence (`TV-KFDS_V1.1.tex`, Eq. (703)). -/
theorem vonNeumann_stability_kfdsAmplificationFactor_iff (C : ℝ) {sgn : ℝ}
    (hsgn : sgn ∈ ({1, -1} : Set ℝ)) :
    (∀ θ : ℝ, ‖kfdsAmplificationFactor C 1 sgn θ‖ ≤ 1) ↔ 0 ≤ C ∧ C ≤ 1 := by
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  constructor
  · intro h
    have hsq : Complex.normSq (kfdsAmplificationFactor C 1 sgn Real.pi) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [h Real.pi, norm_nonneg (kfdsAmplificationFactor C 1 sgn Real.pi)]
    rw [normSq_kfdsAmplificationFactor C 1 hsgn2 Real.pi, Real.cos_pi] at hsq
    constructor <;> nlinarith
  · rintro ⟨hC0, hC1⟩ θ
    exact norm_kfdsAmplificationFactor_le_one_of_mem_Icc hsgn2 ⟨hC0, hC1⟩ ⟨zero_le_one, le_rfl⟩ θ

/-- Courant-number form of the von Neumann stability condition (`TV-KFDS_V1.1.tex`, Eq. (703)). -/
theorem vonNeumann_stability_courant_iff (lam dt dx : ℝ) {sgn : ℝ}
    (hsgn : sgn ∈ ({1, -1} : Set ℝ)) :
    (∀ θ : ℝ, ‖kfdsAmplificationFactor (|lam| * dt / dx) 1 sgn θ‖ ≤ 1) ↔
      0 ≤ |lam| * dt / dx ∧ |lam| * dt / dx ≤ 1 :=
  vonNeumann_stability_kfdsAmplificationFactor_iff (|lam| * dt / dx) hsgn

/-- Counterexample noting the un-conjugated $+ i$ sign in Eq. (684) (line 684). -/
theorem kfdsAmplificationFactor_ne_star_counterexample :
    (((1 + (1 / 2 : ℝ) * Real.cos (Real.pi / 2) - 1 / 2 : ℝ) : ℂ) +
        (((1 / 2 : ℝ) * 1 * Real.sin (Real.pi / 2) : ℝ) : ℂ) * Complex.I) ≠
      star (kfdsAmplificationFactor (1 / 2) 1 1 (Real.pi / 2)) := by
  rw [star_kfdsAmplificationFactor (1 / 2) 1 (by norm_num) (Real.pi / 2), Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  intro h; have him := congrArg Complex.im h; simp at him; norm_num at him

/-- Counterexample noting the reversed inequality sign in Eq. (698) (line 698). -/
theorem vonNeumann_line698_sign_counterexample :
    Complex.normSq (kfdsAmplificationFactor (1 / 2) 1 1 (Real.pi / 2)) = 1 / 2 ∧
      2 * (1 / 2 : ℝ) * (1 - 1 / 2) * (1 - Real.cos (Real.pi / 2)) = 1 / 2 ∧
      ¬ (2 * (1 / 2 : ℝ) * (1 - 1 / 2) * (1 - Real.cos (Real.pi / 2)) ≤ 0) := by
  rw [normSq_kfdsAmplificationFactor (1 / 2) 1 (by norm_num) (Real.pi / 2), Real.cos_pi_div_two]
  norm_num

/-- Counterexample noting the `< 1` / `> 1` typo in Eq. (645) (line 645): evaluating with
threshold `1` instead of `0` yields `-1` at `3/2 - 1 = 1/2` (collapsing both $\alpha = 1, 2$ to
`-1`) and `-1` at `0` instead of `0`, whereas standard `sgn` matches Eq. (637) with components
swapped ($\alpha = 1$ for $f_-$, $\alpha = 2$ for $f_+$). -/
theorem line645_printed_sgn_counterexample :
    let sgnPrinted : ℝ → ℝ := fun w ↦ if w < 1 then -1 else if w = 0 then 0 else 1
    let sgnTrue : ℝ → ℝ := fun w ↦ if w < 0 then -1 else if w = 0 then 0 else 1
    sgnPrinted (3 / 2 - 1) = -1 ∧ sgnPrinted (3 / 2 - 2) = -1 ∧ sgnPrinted 0 = -1 ∧
      ((0 : ℝ) < 1 ∧ (0 : ℝ) = 0) ∧ ¬ ((1 : ℝ) < 1 ∨ (1 : ℝ) = 0 ∨ 1 < (1 : ℝ)) ∧
      sgnTrue (3 / 2 - 1) = 1 ∧ sgnTrue (3 / 2 - 2) = -1 := by
  intro sgnPrinted sgnTrue
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, ?_, ?_⟩ <;>
    simp only [sgnPrinted, sgnTrue] <;> norm_num

end Papers.arxiv_2409_20101
