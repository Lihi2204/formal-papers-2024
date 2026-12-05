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
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver

/-!
# Kinetic Lax--Wendroff, High-Resolution TVD-KFDS, and Convection--Diffusion Schemes

This module formalizes the second-order Kinetic Lax--Wendroff (KLW) method, the minmod-limited
Total Variation Diminishing Kinetic Flux Difference Splitting (TVD-KFDS) method, and the
one-dimensional Chapman--Enskog convection--diffusion schemes of `arXiv:2409.20101v1`
(`TV-KFDS_V1.1.tex`, Sections 4.1, 4.2, 5.1, 5.2, and 5.3) under standard Lean axioms on
canonical `Matrix`, `TauCeti.PDE`, `NumericalAnalysis.FiniteVolume`, and Harten TVD carriers:

1. **Section 4.1 (KLW method)**: `klwKineticFlux`, discrete Taylor / central-difference stencil
   identity, zero-error exactness on quadratic kinetic waves, `klwInterfaceFlux`, `klwStep`,
   moment recovery, discrete conservation, and reduction on linear advection $g(u) = a u$ with
   $\lambda = a$ to `isSecondOrderAdvectionStencil_laxWendroff`.
2. **Section 4.2 (TVD-KFDS method)**: real-scalar homogeneity `minmod_mul` and ratio identity
   `minmod_one_div_mul`, kinetic anti-diffusive split identity, `tvdAntiDiffPos`,
   `tvdAntiDiffNeg`, `tvdKfdsInterfaceFlux`, `tvdKfdsStep`, collinear/linear-flux commutation
   `fvMoment_minmod_smul` paired with a nonlinear `burgersFlux` counterexample, extremum and
   affine reductions, and Harten's incremental TVD and discrete maximum principle theorems with a
   concrete pulse witness.
3. **Sections 5.1--5.3 (Convection--diffusion schemes)**: exact cancellation of kinetic numerical
   dissipation on `fvViscousEquilibrium` under `kfdsKineticFlux` and `klwKineticFlux`, centered
   `viscousInterfaceFlux`, and conservative `viscousKfdsStep`, `viscousKlwStep`,
   `viscousTvdKfdsStep`.

## Main declarations

* `Papers.arxiv_2409_20101.klwKineticFlux`, `klwInterfaceFlux`, `klwStep`,
  `conservativeUpdate_klwKineticFlux_eq_taylor`, `conservativeUpdate_klwKineticFlux_quadratic`,
  `klwStep_linear_eq_laxWendroffStencil`
* `Papers.arxiv_2409_20101.minmod_mul`, `minmod_one_div_mul`, `tvdAntiDiffPos`,
  `tvdAntiDiffNeg`, `tvdKfdsInterfaceFlux`, `tvdKfdsStep`, `fvMoment_minmod_smul`,
  `fvMoment_minmod_burgersFlux_counterexample`, `tvdKfdsStep_linear_harten_coeffs`,
  `discreteTotalVariation_tvdKfdsStep_linear_le`, `tvdKfdsStep_linear_mem_Icc`,
  `tvdKfdsStep_linear_pulse_witness`
* `Papers.arxiv_2409_20101.viscousInterfaceFlux`, `fvMoment_kfdsKineticFlux_fvChapmanEnskog`,
  `fvMoment_klwKineticFlux_fvChapmanEnskog`,
  `fvMoment_conservativeUpdate_kfdsKineticFlux_fvChapmanEnskog`,
  `fvMoment_conservativeUpdate_klwKineticFlux_fvChapmanEnskog`,
  `viscous_line1141_sign_flip_counterexample`, `viscousKfdsStep`, `viscousKlwStep`,
  `viscousTvdKfdsStep`

## Source correspondence

* `TV-KFDS_V1.1.tex` (`arXiv:2409.20101v1`):
  * Section 4.1 (lines 709--792, `\label{KLW_Start}`, `\label{KLW_update_formula}`,
    `\label{KLW_interface_flux}`): `klwKineticFlux`, `klwInterfaceFlux`, `klwStep`,
    `conservativeUpdate_klwKineticFlux_eq_taylor`, `conservativeUpdate_klwKineticFlux_quadratic`,
    `fvMoment_klwKineticFlux_fvEquilibrium`, `klwStep_linear_eq_laxWendroffStencil`.
  * Section 4.2 (lines 793--967, `\label{FVM_update_formulat_for_DVBE}`): `minmod_mul`,
    `minmod_one_div_mul`, `klwKineticFlux_sub_kfdsKineticFlux`, `tvdAntiDiffPos`,
    `tvdAntiDiffNeg`, `tvdKfdsInterfaceFlux`, `tvdKfdsStep`,
    `discreteTotalVariation_tvdKfdsStep_linear_le`, `tvdKfdsStep_linear_mem_Icc`.
  * Sections 5.1--5.3 (lines 971--1283, `\label{DVBE}`, `\label{fCE}`,
    `\label{KLWVisc_update_formula}`, `\label{KLWVisc_interface_flux}`,
    `\label{FVM_update_formulat_for_DVBEvisc}`, `\label{TVD_strat}`): `viscousInterfaceFlux`,
    `fvMoment_kfdsKineticFlux_fvChapmanEnskog`, `fvMoment_klwKineticFlux_fvChapmanEnskog`,
    `fvMoment_conservativeUpdate_kfdsKineticFlux_fvChapmanEnskog`,
    `fvMoment_conservativeUpdate_klwKineticFlux_fvChapmanEnskog`,
    `viscousKfdsStep`, `viscousKlwStep`, `viscousTvdKfdsStep`.

## Source discrepancies

* Section 4.2, line 799 (`\label{FVM_update_formulat_for_DVBE}`) and Section 5.3, lines 1136--1137
  (`\label{FVM_update_formulat_for_DVBEvisc}`) of `arXiv:2409.20101v1` print
  $\mathbf{h}^n_{j+1/2} - \mathbf{h}^n_{j+1/2}$ in place of
  $\mathbf{h}^n_{j+1/2} - \mathbf{h}^n_{j-1/2}$ (used on lines 962 and 1280); recorded in
  `tvdKfdsStep_ne_same_face_typo`.
* Section 4.2, lines 851--855 of `arXiv:2409.20101v1` write strict inequalities $|a| < |b|$ and
  $|b| < |a|$ in the display for $\mathrm{minmod}(a, b)$, omitting $|a| = |b|$ with $a b > 0$
  needed for $\mathrm{minmod}(1, 1) = 1$; canonical `minmod` includes $|a| = |b|$
  (`minmod_one_one_not_strict`).
* Section 5.3, line 1141 of `arXiv:2409.20101v1` prints
  $\mathbf{h}_v = -\Lambda \mathbf{f}^{\mathrm{eq},n}_v$ whereas lines 1150 and 1158 use
  $+\Lambda \mathbf{f}^{\mathrm{eq}}_v$ inside the averaged viscous flux
  $\frac{1}{2}(\Lambda\mathbf{f}^{\mathrm{eq}}_{v,j} + \Lambda\mathbf{f}^{\mathrm{eq}}_{v,j+1})$
  (so line 1141's printed sign flips $+g_v$ to $-g_v$ in the update formula Eq. (1137),
  recorded in `viscous_line1141_sign_flip_counterexample`).
* Section 4.2, lines 877--918 and Section 5.3, lines 1194--1204 of `arXiv:2409.20101v1` pass the
  moment functional $\mathbf{P}$ inside componentwise `minmod`. Commutation holds identically on
  collinear vector increments (`fvMoment_minmod_smul`) and for all linear fluxes
  (`fvMoment_kineticTvdFlux_linear`), whereas for `burgersFlux` at sub-characteristic states
  $(-2, 0, 2)$ with $\lambda = 2$, $\Delta t / \Delta x = 1/4$ the two differ
  (`fvMoment_minmod_burgersFlux_counterexample`); `tvdKfdsInterfaceFlux` formalizes the explicit
  macroscopic formula of lines 897--918 and 1212--1233 directly.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2409_20101

open Matrix NumericalAnalysis.FiniteVolume TauCeti.PDE

/-! ### 1. Section 4.1: Kinetic Lax--Wendroff (KLW) Method -/

/-- Kinetic Lax--Wendroff cell-interface flux (`TV-KFDS_V1.1.tex`, lines 752--760, Eq. (809)). -/
def klwKineticFlux (dt dx lam : ℝ) (fL fR : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (1 / 2 : ℝ) • (fvVelMatrix lam *ᵥ fL + fvVelMatrix lam *ᵥ fR) -
    (1 / 2 : ℝ) • ((dt / dx) • ((fvVelMatrix lam ^ 2) *ᵥ (fR - fL)))

theorem klwKineticFlux_def (dt dx lam : ℝ) (fL fR : Fin 2 → ℝ) :
    klwKineticFlux dt dx lam fL fR =
      (1 / 2 : ℝ) • (fvVelMatrix lam *ᵥ fL + fvVelMatrix lam *ᵥ fR) -
        (1 / 2 : ℝ) • ((dt / dx) • ((fvVelMatrix lam ^ 2) *ᵥ (fR - fL))) := rfl
@[simp, grind =] theorem klwKineticFlux_self (dt dx lam : ℝ) (f : Fin 2 → ℝ) :
    klwKineticFlux dt dx lam f f = fvVelMatrix lam *ᵥ f := by
  rw [klwKineticFlux_def, sub_self, mulVec_zero, smul_zero, smul_zero, sub_zero]
  ext i; simp; ring

/-- Discrete Taylor / central-difference stencil identity for `klwKineticFlux`
(`TV-KFDS_V1.1.tex`, lines 735--750) for $\Delta x \neq 0$. -/
theorem conservativeUpdate_klwKineticFlux_eq_taylor {dx : ℝ} (hdx : dx ≠ 0) (dt lam : ℝ)
    (f : ℤ → Fin 2 → ℝ) (j : ℤ) :
    conservativeUpdate dt dx f (fun k ↦ klwKineticFlux dt dx lam (f k) (f (k + 1))) j =
      f j - dt • (fvVelMatrix lam *ᵥ centralDiff dx f j) + (dt ^ 2 / 2) •
        ((fvVelMatrix lam ^ 2) *ᵥ (dx⁻¹ • (forwardDiff dx f j - backwardDiff dx f j))) := by
  rw [conservativeUpdate_def, klwKineticFlux_def, klwKineticFlux_def, sub_add_cancel,
    centralDiff_def, forwardDiff_def, backwardDiff_def]
  simp only [mulVec_smul, mulVec_sub, smul_sub, smul_add, smul_smul]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hdx]; ring

/-- Exact second-order accuracy of `klwKineticFlux` on quadratic traveling waves
$F(t, x) = (p_+(x - \lambda t), p_-(x + \lambda t))$ for $\Delta x \neq 0$ (`TV-KFDS_V1.1.tex`,
lines 720--750). -/
theorem conservativeUpdate_klwKineticFlux_quadratic {dx : ℝ} (hdx : dx ≠ 0)
    (dt lam t a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) (j : ℤ) :
    let F : ℝ → ℝ → Fin 2 → ℝ := fun s x ↦
      ![a₁ * (x - lam * s) ^ 2 + b₁ * (x - lam * s) + c₁,
        a₂ * (x + lam * s) ^ 2 + b₂ * (x + lam * s) + c₂]
    conservativeUpdate dt dx (fun k ↦ F t (cellCenter dx k))
        (fun k ↦ klwKineticFlux dt dx lam (F t (cellCenter dx k))
          (F t (cellCenter dx (k + 1)))) j = F (t + dt) (cellCenter dx j) := by
  intro F; rw [conservativeUpdate_def, klwKineticFlux_def, klwKineticFlux_def, sub_add_cancel,
    fvVelMatrix_sq, fvVelMatrix_def]
  ext i; fin_cases i <;>
    (simp only [F, cellCenter_def, Int.cast_add, Int.cast_sub, Int.cast_one, Fin.zero_eta,
      Fin.mk_one, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal,
      Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hdx]; ring)

/-- Macroscopic KLW cell-interface flux (`TV-KFDS_V1.1.tex`, Eq. (776),
`\label{KLW_interface_flux}`). -/
def klwInterfaceFlux (g : ℝ → ℝ) (dt dx lam uL uR : ℝ) : ℝ :=
  (1 / 2) * (g uL + g uR) - (1 / 2) * lam ^ 2 * (dt / dx) * (uR - uL)

theorem klwInterfaceFlux_def (g : ℝ → ℝ) (dt dx lam uL uR : ℝ) :
    klwInterfaceFlux g dt dx lam uL uR =
      (1 / 2) * (g uL + g uR) - (1 / 2) * lam ^ 2 * (dt / dx) * (uR - uL) := rfl
@[simp, grind =] theorem klwInterfaceFlux_self (g : ℝ → ℝ) (dt dx lam u : ℝ) :
    klwInterfaceFlux g dt dx lam u u = g u := by rw [klwInterfaceFlux_def]; ring

/-- Macroscopic KLW conservative step on $\mathbb{Z}$ (`TV-KFDS_V1.1.tex`, Eq. (770),
`\label{KLW_update_formula}`). -/
def klwStep (g : ℝ → ℝ) (dt dx : ℝ) (lamFace u : ℤ → ℝ) : ℤ → ℝ :=
  conservativeUpdate dt dx u (fun j ↦ klwInterfaceFlux g dt dx (lamFace j) (u j) (u (j + 1)))

theorem klwStep_def (g : ℝ → ℝ) (dt dx : ℝ) (lamFace u : ℤ → ℝ) (j : ℤ) :
    klwStep g dt dx lamFace u j = conservativeUpdate dt dx u
      (fun k ↦ klwInterfaceFlux g dt dx (lamFace k) (u k) (u (k + 1))) j := rfl

/-- Moment recovery for `klwInterfaceFlux` (`TV-KFDS_V1.1.tex`, lines 764--790) for
$\lambda \neq 0$. -/
theorem fvMoment_klwKineticFlux_fvEquilibrium (g : ℝ → ℝ) (dt dx : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (uL uR : ℝ) :
    fvMoment (klwKineticFlux dt dx lam (fvEquilibrium g lam uL) (fvEquilibrium g lam uR)) =
      klwInterfaceFlux g dt dx lam uL uR := by
  rw [klwKineticFlux_def, fvMoment_sub, fvMoment_smul, fvMoment_smul, fvMoment_add, fvMoment_smul,
    mulVec_sub, fvMoment_sub, fvMoment_fvVelMatrix_fvEquilibrium g hlam uL,
    fvMoment_fvVelMatrix_fvEquilibrium g hlam uR, fvMoment_fvVelMatrix_sq_fvEquilibrium g lam uR,
    fvMoment_fvVelMatrix_sq_fvEquilibrium g lam uL, klwInterfaceFlux_def]; ring

/-- Moment recovery for the KLW update (`TV-KFDS_V1.1.tex`, Eqs. (764)--(773)) for constant
$\lambda \neq 0$. -/
theorem fvMoment_conservativeUpdate_klwKineticFlux (g : ℝ → ℝ) (dt dx : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (u : ℤ → ℝ) (j : ℤ) :
    fvMoment (conservativeUpdate dt dx (fun k ↦ fvEquilibrium g lam (u k))
        (fun k ↦ klwKineticFlux dt dx lam (fvEquilibrium g lam (u k))
          (fvEquilibrium g lam (u (k + 1)))) j) = klwStep g dt dx (fun _ ↦ lam) u j := by
  rw [conservativeUpdate_def, fvMoment_sub, fvMoment_smul, fvMoment_sub, fvMoment_fvEquilibrium,
    fvMoment_klwKineticFlux_fvEquilibrium g dt dx hlam,
    fvMoment_klwKineticFlux_fvEquilibrium g dt dx hlam, klwStep_def, conservativeUpdate_def]
  simp only [smul_eq_mul]

/-- Discrete conservation of `klwStep` over any finite cell interval. -/
theorem sum_Icc_klwStep (g : ℝ → ℝ) (dt dx : ℝ) (lamFace u : ℤ → ℝ) {jMin jMax : ℤ}
    (h : jMin ≤ jMax) :
    ∑ j ∈ Finset.Icc jMin jMax, klwStep g dt dx lamFace u j = (∑ j ∈ Finset.Icc jMin jMax, u j) -
      (dt / dx) * (klwInterfaceFlux g dt dx (lamFace jMax) (u jMax) (u (jMax + 1)) -
        klwInterfaceFlux g dt dx (lamFace (jMin - 1)) (u (jMin - 1)) (u jMin)) := by
  simpa [klwStep, smul_eq_mul, sub_add_cancel] using sum_Icc_conservativeUpdate dt dx u
    (fun j ↦ klwInterfaceFlux g dt dx (lamFace j) (u j) (u (j + 1))) h

/-- Reduction of `klwStep` on linear advection $g(u) = a u$ with $\lambda = a$ to the classical
second-order Lax--Wendroff stencil (`TV-KFDS_V1.1.tex`, lines 791--792). -/
theorem klwStep_linear_eq_laxWendroffStencil (a dt dx : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    let ν := a * (dt / dx)
    let w : ℤ → ℝ := fun k ↦ if k = -1 then (ν + ν ^ 2) / 2
      else if k = 0 then 1 - ν ^ 2 else if k = 1 then (ν ^ 2 - ν) / 2 else 0
    klwStep (fun v ↦ a * v) dt dx (fun _ ↦ a) u j = linearStencilStep {-1, 0, 1} w u j ∧
      IsSecondOrderAdvectionStencil ν {-1, 0, 1} w := by
  intro ν w; refine ⟨?_, isSecondOrderAdvectionStencil_laxWendroff ν⟩
  have hsum : ∑ k ∈ ({(-1 : ℤ), 0, 1} : Finset ℤ), w k * u (j + k) =
      w (-1) * u (j - 1) + w 0 * u j + w 1 * u (j + 1) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring_nf
  rw [klwStep_def, conservativeUpdate_def, klwInterfaceFlux_def, klwInterfaceFlux_def,
    sub_add_cancel, linearStencilStep_def, hsum]
  simp only [w, ν, smul_eq_mul]; norm_num; ring

/-! ### 2. Section 4.2: High-Resolution TVD-KFDS Method and Harten TVD Theory -/

/-- Full real-scalar homogeneity of `minmod` (`TV-KFDS_V1.1.tex`, Eq. (873)). -/
theorem minmod_mul (c a b : ℝ) : minmod (c * a) (c * b) = c * minmod a b := by
  rcases le_or_gt 0 c with hc | hc
  · exact minmod_mul_of_nonneg hc a b
  · have h := minmod_mul_of_nonneg (neg_nonneg.mpr hc.le) a b
    rw [neg_mul, neg_mul, minmod_neg] at h; linarith

/-- Ratio-to-argument limiter identity (`TV-KFDS_V1.1.tex`, Eqs. (861)--(889), $d_R \neq 0$). -/
theorem minmod_one_div_mul {dR : ℝ} (hdR : dR ≠ 0) (dL : ℝ) :
    minmod 1 (dL / dR) * dR = minmod dR dL := by
  rw [mul_comm, ← minmod_mul dR 1 (dL / dR), mul_one, mul_div_cancel₀ dL hdR]

/-- At equal positive arguments $a = b = 1$, canonical `minmod 1 1 = 1` whereas neither strict
inequality $|1| < |1|$ nor $1 \cdot 1 \le 0$ in `TV-KFDS_V1.1.tex` Eqs. (851)--(855) holds. -/
theorem minmod_one_one_not_strict :
    minmod 1 1 = 1 ∧ ¬ (|(1 : ℝ)| < |(1 : ℝ)|) ∧ ¬ ((1 : ℝ) * 1 ≤ 0) := by simp

/-- Kinetic anti-diffusive split decomposition (`TV-KFDS_V1.1.tex`, lines 816--836). -/
theorem klwKineticFlux_sub_kfdsKineticFlux (dt dx lam : ℝ) (fL fR : Fin 2 → ℝ) :
    klwKineticFlux dt dx lam fL fR - kfdsKineticFlux lam fL fR =
      -((1 / 2 : ℝ) • (((1 / 2 : ℝ) • ((dt / dx) • (fvVelMatrix lam ^ 2)) -
          fvVelMatrixPos lam) *ᵥ (fR - fL))) -
        ((1 / 2 : ℝ) • (((1 / 2 : ℝ) • ((dt / dx) • (fvVelMatrix lam ^ 2)) +
          fvVelMatrixNeg lam) *ᵥ (fR - fL))) := by
  rw [klwKineticFlux_def, kfdsKineticFlux_eq_avg_sub_diffusive,
    ← fvVelMatrixPos_sub_fvVelMatrixNeg lam]
  simp only [sub_mulVec, add_mulVec, smul_mulVec]; ext i; simp; ring

/-- Positive-wave macroscopic anti-diffusive increment (`TV-KFDS_V1.1.tex`, Eqs. (899)--(906)). -/
def tvdAntiDiffPos (g : ℝ → ℝ) (dt dx lam uL uR : ℝ) : ℝ :=
  (1 / 2) * (dt / dx) * lam ^ 2 * (uR - uL) - (1 / 2) * |lam| * (uR - uL) -
    (1 / 2) * (g uR - g uL)

/-- Negative-wave macroscopic anti-diffusive increment (`TV-KFDS_V1.1.tex`, Eqs. (909)--(916)). -/
def tvdAntiDiffNeg (g : ℝ → ℝ) (dt dx lam uL uR : ℝ) : ℝ :=
  (1 / 2) * (dt / dx) * lam ^ 2 * (uR - uL) - (1 / 2) * |lam| * (uR - uL) +
    (1 / 2) * (g uR - g uL)

theorem tvdAntiDiffPos_def (g : ℝ → ℝ) (dt dx lam uL uR : ℝ) :
    tvdAntiDiffPos g dt dx lam uL uR = (1 / 2) * (dt / dx) * lam ^ 2 * (uR - uL) -
      (1 / 2) * |lam| * (uR - uL) - (1 / 2) * (g uR - g uL) := rfl
theorem tvdAntiDiffNeg_def (g : ℝ → ℝ) (dt dx lam uL uR : ℝ) :
    tvdAntiDiffNeg g dt dx lam uL uR = (1 / 2) * (dt / dx) * lam ^ 2 * (uR - uL) -
      (1 / 2) * |lam| * (uR - uL) + (1 / 2) * (g uR - g uL) := rfl
@[simp, grind =] theorem tvdAntiDiffPos_self (g : ℝ → ℝ) (dt dx lam u : ℝ) :
    tvdAntiDiffPos g dt dx lam u u = 0 := by rw [tvdAntiDiffPos_def]; ring
@[simp, grind =] theorem tvdAntiDiffNeg_self (g : ℝ → ℝ) (dt dx lam u : ℝ) :
    tvdAntiDiffNeg g dt dx lam u u = 0 := by rw [tvdAntiDiffNeg_def]; ring

/-- Moment of the positive-wave kinetic anti-diffusive vector on `fvEquilibrium` equals
`tvdAntiDiffPos` for $\lambda \neq 0$ (`TV-KFDS_V1.1.tex`, lines 891--906). -/
theorem fvMoment_antiDiffPos_fvEquilibrium (g : ℝ → ℝ) (dt dx : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (uL uR : ℝ) :
    fvMoment (((1 / 2 : ℝ) • ((dt / dx) • (fvVelMatrix lam ^ 2)) - fvVelMatrixPos lam) *ᵥ
        (fvEquilibrium g lam uR - fvEquilibrium g lam uL)) =
      tvdAntiDiffPos g dt dx lam uL uR := by
  rw [sub_mulVec, smul_mulVec, smul_mulVec, mulVec_sub, mulVec_sub, fvMoment_sub, fvMoment_smul,
    fvMoment_smul, fvMoment_sub, fvMoment_sub, fvMoment_fvVelMatrix_sq_fvEquilibrium,
    fvMoment_fvVelMatrix_sq_fvEquilibrium, fvMoment_fvVelMatrixPos_fvEquilibrium g hlam uR,
    fvMoment_fvVelMatrixPos_fvEquilibrium g hlam uL, fvSplitFluxPos_def, fvSplitFluxPos_def,
    tvdAntiDiffPos_def]; ring

/-- Moment of the negative-wave kinetic anti-diffusive vector on `fvEquilibrium` equals
`tvdAntiDiffNeg` for $\lambda \neq 0$ (`TV-KFDS_V1.1.tex`, lines 891--917). -/
theorem fvMoment_antiDiffNeg_fvEquilibrium (g : ℝ → ℝ) (dt dx : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (uL uR : ℝ) :
    fvMoment (((1 / 2 : ℝ) • ((dt / dx) • (fvVelMatrix lam ^ 2)) + fvVelMatrixNeg lam) *ᵥ
        (fvEquilibrium g lam uR - fvEquilibrium g lam uL)) =
      tvdAntiDiffNeg g dt dx lam uL uR := by
  rw [add_mulVec, smul_mulVec, smul_mulVec, mulVec_sub, mulVec_sub, fvMoment_add, fvMoment_smul,
    fvMoment_smul, fvMoment_sub, fvMoment_sub, fvMoment_fvVelMatrix_sq_fvEquilibrium,
    fvMoment_fvVelMatrix_sq_fvEquilibrium, fvMoment_fvVelMatrixNeg_fvEquilibrium g hlam uR,
    fvMoment_fvVelMatrixNeg_fvEquilibrium g hlam uL, fvSplitFluxNeg_def, fvSplitFluxNeg_def,
    tvdAntiDiffNeg_def]; ring

/-- Macroscopic anti-diffusive decomposition of `klwInterfaceFlux - kfdsInterfaceFlux`. -/
theorem klwInterfaceFlux_sub_kfdsInterfaceFlux (g : ℝ → ℝ) (dt dx lam uL uR : ℝ) :
    klwInterfaceFlux g dt dx lam uL uR - kfdsInterfaceFlux g lam uL uR =
      -(1 / 2) * tvdAntiDiffPos g dt dx lam uL uR -
        (1 / 2) * tvdAntiDiffNeg g dt dx lam uL uR := by
  rw [klwInterfaceFlux_def, kfdsInterfaceFlux_def, tvdAntiDiffPos_def, tvdAntiDiffNeg_def]; ring

/-- Macroscopic high-resolution TVD-KFDS cell-interface flux on a four-cell stencil
$(u_{LL}, u_L, u_R, u_{RR})$ (`TV-KFDS_V1.1.tex`, Eqs. (897)--(918) and (1212)--(1233)). -/
def tvdKfdsInterfaceFlux (g : ℝ → ℝ) (dt dx lam uLL uL uR uRR : ℝ) : ℝ :=
  kfdsInterfaceFlux g lam uL uR -
    (1 / 2) * minmod (tvdAntiDiffPos g dt dx lam uL uR) (tvdAntiDiffPos g dt dx lam uLL uL) -
    (1 / 2) * minmod (tvdAntiDiffNeg g dt dx lam uL uR) (tvdAntiDiffNeg g dt dx lam uR uRR)

theorem tvdKfdsInterfaceFlux_def (g : ℝ → ℝ) (dt dx lam uLL uL uR uRR : ℝ) :
    tvdKfdsInterfaceFlux g dt dx lam uLL uL uR uRR = kfdsInterfaceFlux g lam uL uR -
      (1 / 2) * minmod (tvdAntiDiffPos g dt dx lam uL uR) (tvdAntiDiffPos g dt dx lam uLL uL) -
      (1 / 2) * minmod (tvdAntiDiffNeg g dt dx lam uL uR) (tvdAntiDiffNeg g dt dx lam uR uRR) :=
  rfl
@[simp, grind =] theorem tvdKfdsInterfaceFlux_const (g : ℝ → ℝ) (dt dx lam u : ℝ) :
    tvdKfdsInterfaceFlux g dt dx lam u u u u = g u := by rw [tvdKfdsInterfaceFlux_def]; simp

/-- Macroscopic TVD-KFDS conservative finite-volume step on $\mathbb{Z}$ (`TV-KFDS_V1.1.tex`,
Eq. (962)). -/
def tvdKfdsStep (g : ℝ → ℝ) (dt dx : ℝ) (lamFace u : ℤ → ℝ) : ℤ → ℝ :=
  conservativeUpdate dt dx u (fun j ↦
    tvdKfdsInterfaceFlux g dt dx (lamFace j) (u (j - 1)) (u j) (u (j + 1)) (u (j + 2)))

theorem tvdKfdsStep_def (g : ℝ → ℝ) (dt dx : ℝ) (lamFace u : ℤ → ℝ) (j : ℤ) :
    tvdKfdsStep g dt dx lamFace u j = conservativeUpdate dt dx u (fun k ↦
      tvdKfdsInterfaceFlux g dt dx (lamFace k) (u (k - 1)) (u k) (u (k + 1)) (u (k + 2))) j := rfl

/-- Discrete conservation of `tvdKfdsStep` over any finite cell interval. -/
theorem sum_Icc_tvdKfdsStep (g : ℝ → ℝ) (dt dx : ℝ) (lamFace u : ℤ → ℝ) {jMin jMax : ℤ}
    (h : jMin ≤ jMax) :
    ∑ j ∈ Finset.Icc jMin jMax, tvdKfdsStep g dt dx lamFace u j =
      (∑ j ∈ Finset.Icc jMin jMax, u j) - (dt / dx) *
        (tvdKfdsInterfaceFlux g dt dx (lamFace jMax)
            (u (jMax - 1)) (u jMax) (u (jMax + 1)) (u (jMax + 2)) -
          tvdKfdsInterfaceFlux g dt dx (lamFace (jMin - 1))
            (u (jMin - 2)) (u (jMin - 1)) (u jMin) (u (jMin + 1))) := by
  have h1 : jMin - 1 - 1 = jMin - 2 := by omega
  have h2 : jMin - 1 + 1 = jMin := by omega
  have h3 : jMin - 1 + 2 = jMin + 1 := by omega
  simpa [tvdKfdsStep, smul_eq_mul, h1, h2, h3] using sum_Icc_conservativeUpdate dt dx u
    (fun j ↦ tvdKfdsInterfaceFlux g dt dx (lamFace j) (u (j - 1)) (u j) (u (j + 1)) (u (j + 2))) h

/-- Counterexample noting the repeated-subscript typo $\mathbf{h}_{j+1/2} - \mathbf{h}_{j+1/2}$ in
Eq. (799) and Eq. (1136) of `arXiv:2409.20101v1`. -/
theorem tvdKfdsStep_ne_same_face_typo :
    let u : ℤ → ℝ := fun k ↦ (k : ℝ)
    let F0 := tvdKfdsInterfaceFlux id 1 2 1 (u (-1)) (u 0) (u 1) (u 2)
    tvdKfdsStep id 1 2 (fun _ ↦ 1) u 0 = -1 / 2 ∧
      tvdKfdsStep id 1 2 (fun _ ↦ 1) u 0 ≠ u 0 - (1 / 2) * (F0 - F0) := by
  intro u F0
  have hval : tvdKfdsStep id 1 2 (fun _ ↦ 1) u 0 = -1 / 2 := by
    rw [tvdKfdsStep_def, conservativeUpdate_def, tvdKfdsInterfaceFlux_def,
      tvdKfdsInterfaceFlux_def, kfdsInterfaceFlux_def, kfdsInterfaceFlux_def]
    simp only [u, tvdAntiDiffPos_def, tvdAntiDiffNeg_def, id_eq, smul_eq_mul]
    norm_num [minmod_def]
  exact ⟨hval, by rw [hval]; simp [u]⟩

/-- Collinear commutation of `fvMoment` and componentwise `minmod`: for any $\alpha, \beta \in
\mathbb{R}$ and $\mathbf{z} : \mathrm{Fin}\;2 \to \mathbb{R}$,
$\mathbf{P}\,\mathrm{minmod}(\alpha\mathbf{z}, \beta\mathbf{z}) =
\mathrm{minmod}(\mathbf{P}(\alpha\mathbf{z}), \mathbf{P}(\beta\mathbf{z}))$. -/
theorem fvMoment_minmod_smul (α β : ℝ) (z : Fin 2 → ℝ) :
    fvMoment (fun i ↦ minmod ((α • z) i) ((β • z) i)) =
      minmod (fvMoment (α • z)) (fvMoment (β • z)) := by
  have hz : ∀ i : Fin 2, minmod ((α • z) i) ((β • z) i) = z i * minmod α β := fun i ↦ by
    simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using minmod_mul (z i) α β
  rw [fvMoment_apply, hz 0, hz 1, fvMoment_smul, fvMoment_smul, ← add_mul, ← fvMoment_apply]
  simpa [mul_comm] using (minmod_mul (fvMoment z) α β).symm

/-- Proportional-vector corollary: for $\mathbf{w} = r \cdot \mathbf{v}$, `fvMoment` commutes with
componentwise `minmod`. -/
theorem fvMoment_minmod_right_smul (r : ℝ) (v : Fin 2 → ℝ) :
    fvMoment (fun i ↦ minmod (v i) ((r • v) i)) = minmod (fvMoment v) (fvMoment (r • v)) := by
  simpa using fvMoment_minmod_smul 1 r v

/-- For every linear flux $g(u) = a u$ and $\lambda \neq 0$, the moment of the kinetic vector
TVD-KFDS flux (`TV-KFDS_V1.1.tex`, Eqs. (877)--(889) and (1180)--(1191)) equals
`tvdKfdsInterfaceFlux` identically. -/
theorem fvMoment_kineticTvdFlux_linear (a dt dx : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (uLL uL uR uRR : ℝ) :
    let g : ℝ → ℝ := fun v ↦ a * v
    let Mpos := (1 / 2 : ℝ) • ((dt / dx) • (fvVelMatrix lam ^ 2)) - fvVelMatrixPos lam
    let Mneg := (1 / 2 : ℝ) • ((dt / dx) • (fvVelMatrix lam ^ 2)) + fvVelMatrixNeg lam
    let Δf := fun x y ↦ fvEquilibrium g lam y - fvEquilibrium g lam x
    fvMoment (kfdsKineticFlux lam (fvEquilibrium g lam uL) (fvEquilibrium g lam uR) -
        (1 / 2 : ℝ) • (fun i ↦ minmod ((Mpos *ᵥ Δf uL uR) i) ((Mpos *ᵥ Δf uLL uL) i)) -
        (1 / 2 : ℝ) • (fun i ↦ minmod ((Mneg *ᵥ Δf uL uR) i) ((Mneg *ᵥ Δf uR uRR) i))) =
      tvdKfdsInterfaceFlux g dt dx lam uLL uL uR uRR := by
  intro g Mpos Mneg Δf
  have hΔ : ∀ x y : ℝ, Δf x y = (y - x) • fvEquilibrium g lam 1 := fun x y ↦ by
    ext i; fin_cases i <;>
      (simp only [Δf, g, fvEquilibrium_def, Fin.zero_eta, Fin.mk_one, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
  have hp : ∀ x y : ℝ, Mpos *ᵥ Δf x y = (y - x) • (Mpos *ᵥ fvEquilibrium g lam 1) :=
    fun x y ↦ by rw [hΔ x y, mulVec_smul]
  have hn : ∀ x y : ℝ, Mneg *ᵥ Δf x y = (y - x) • (Mneg *ᵥ fvEquilibrium g lam 1) :=
    fun x y ↦ by rw [hΔ x y, mulVec_smul]
  rw [fvMoment_sub, fvMoment_sub, fvMoment_smul, fvMoment_smul,
    fvMoment_kfdsKineticFlux_fvEquilibrium g hlam uL uR, hp uL uR, hp uLL uL,
    fvMoment_minmod_smul, ← hp uL uR, ← hp uLL uL,
    fvMoment_antiDiffPos_fvEquilibrium g dt dx hlam uL uR,
    fvMoment_antiDiffPos_fvEquilibrium g dt dx hlam uLL uL, hn uL uR, hn uR uRR,
    fvMoment_minmod_smul, ← hn uL uR, ← hn uR uRR,
    fvMoment_antiDiffNeg_fvEquilibrium g dt dx hlam uL uR,
    fvMoment_antiDiffNeg_fvEquilibrium g dt dx hlam uR uRR, tvdKfdsInterfaceFlux_def]

/-- Counterexample on `burgersFlux` at $\lambda = 2$, $\Delta t / \Delta x = 1/4$, and
sub-characteristic states $(-2, 0, 2)$ showing `fvMoment` does not commute with componentwise
`minmod` in Eqs. (1194)--(1204) of `arXiv:2409.20101v1`. -/
theorem fvMoment_minmod_burgersFlux_counterexample :
    let Mpos := (1 / 2 : ℝ) • (((1 : ℝ) / 4) • (fvVelMatrix 2 ^ 2)) - fvVelMatrixPos 2
    let v := Mpos *ᵥ (fvEquilibrium burgersFlux 2 2 - fvEquilibrium burgersFlux 2 0)
    let w := Mpos *ᵥ (fvEquilibrium burgersFlux 2 0 - fvEquilibrium burgersFlux 2 (-2))
    (|(-2 : ℝ)| ≤ 2 ∧ |(0 : ℝ)| ≤ 2 ∧ |(2 : ℝ)| ≤ 2) ∧ ((1 : ℝ) / 4) * 2 ≤ 1 ∧
      fvMoment (fun i ↦ minmod (v i) (w i)) = -1 / 2 ∧ minmod (fvMoment v) (fvMoment w) = 0 ∧
      fvMoment (fun i ↦ minmod (v i) (w i)) ≠ minmod (fvMoment v) (fvMoment w) := by
  intro Mpos v w
  have hM : Mpos = Matrix.diagonal ![-3 / 2, 1 / 2] := by
    dsimp only [Mpos]; rw [fvVelMatrix_sq, fvVelMatrixPos_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hv : v = ![-9 / 4, 1 / 4] := by
    ext i; fin_cases i <;>
      (simp only [v, hM, Fin.zero_eta, Fin.mk_one, mulVec_diagonal, Pi.sub_apply,
        fvEquilibrium_zero, fvEquilibrium_one, burgersFlux_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num)
  have hw : w = ![-3 / 4, 3 / 4] := by
    ext i; fin_cases i <;>
      (simp only [w, hM, Fin.zero_eta, Fin.mk_one, mulVec_diagonal, Pi.sub_apply,
        fvEquilibrium_zero, fvEquilibrium_one, burgersFlux_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num)
  have hkin : fvMoment (fun i ↦ minmod (v i) (w i)) = -1 / 2 := by
    rw [fvMoment_apply, hv, hw, minmod_def, minmod_def]; norm_num
  have hmac : minmod (fvMoment v) (fvMoment w) = 0 := by
    rw [fvMoment_apply, fvMoment_apply, hv, hw]; norm_num
  exact ⟨by norm_num, by norm_num, hkin, hmac, by rw [hkin, hmac]; norm_num⟩

/-- Extremum clipping: when adjacent anti-diffusive increments have opposite or zero sign,
`tvdKfdsInterfaceFlux` reduces to `kfdsInterfaceFlux`. -/
theorem tvdKfdsInterfaceFlux_eq_kfds_of_extremum (g : ℝ → ℝ) (dt dx lam uLL uL uR uRR : ℝ)
    (hpos : tvdAntiDiffPos g dt dx lam uL uR * tvdAntiDiffPos g dt dx lam uLL uL ≤ 0)
    (hneg : tvdAntiDiffNeg g dt dx lam uL uR * tvdAntiDiffNeg g dt dx lam uR uRR ≤ 0) :
    tvdKfdsInterfaceFlux g dt dx lam uLL uL uR uRR = kfdsInterfaceFlux g lam uL uR := by
  rw [tvdKfdsInterfaceFlux_def, minmod_eq_zero_of_mul_nonpos hpos,
    minmod_eq_zero_of_mul_nonpos hneg]; ring

/-- Smooth-region accuracy: on affine states $(u_0 - s, u_0, u_0 + s, u_0 + 2 s)$ for linear flux
$g(u) = a u$, `tvdKfdsInterfaceFlux` reduces identically to `klwInterfaceFlux`. -/
theorem tvdKfdsInterfaceFlux_linear_affine (a dt dx lam u₀ s : ℝ) :
    tvdKfdsInterfaceFlux (fun v ↦ a * v) dt dx lam (u₀ - s) u₀ (u₀ + s) (u₀ + 2 * s) =
      klwInterfaceFlux (fun v ↦ a * v) dt dx lam u₀ (u₀ + s) := by
  have hp : tvdAntiDiffPos (fun v ↦ a * v) dt dx lam (u₀ - s) u₀ =
      tvdAntiDiffPos (fun v ↦ a * v) dt dx lam u₀ (u₀ + s) := by
    rw [tvdAntiDiffPos_def, tvdAntiDiffPos_def]; ring
  have hn : tvdAntiDiffNeg (fun v ↦ a * v) dt dx lam (u₀ + s) (u₀ + 2 * s) =
      tvdAntiDiffNeg (fun v ↦ a * v) dt dx lam u₀ (u₀ + s) := by
    rw [tvdAntiDiffNeg_def, tvdAntiDiffNeg_def]; ring
  rw [tvdKfdsInterfaceFlux_def, hp, hn, minmod_self, minmod_self]
  linarith [klwInterfaceFlux_sub_kfdsInterfaceFlux (fun v ↦ a * v) dt dx lam u₀ (u₀ + s)]

private def minmodRatio (x y : ℝ) : ℝ := if y = 0 then 0 else minmod x y / y

private lemma minmodRatio_bounds (x y : ℝ) :
    minmodRatio x y * y = minmod x y ∧ 0 ≤ minmodRatio x y ∧ minmodRatio x y ≤ 1 := by
  unfold minmodRatio; split_ifs with hy
  · simp [hy]
  · refine ⟨div_mul_cancel₀ _ hy, ?_, (le_abs_self _).trans ((abs_div _ _).trans_le
      ((div_le_one (abs_pos.mpr hy)).mpr (abs_minmod_le_right x y)))⟩
    rcases lt_or_gt_of_ne hy with hneg | hpos <;> rw [minmod_comm]
    · exact div_nonneg_of_nonpos (minmod_nonpos_of_nonpos hneg.le) hneg.le
    · exact div_nonneg (minmod_nonneg_of_nonneg hpos.le) hpos.le

/-- Exact Harten incremental decomposition of `tvdKfdsStep` for linear advection $g(u) = a u$
under $\Delta t \ge 0$, $\Delta x > 0$, and $\frac{\Delta t}{\Delta x}\lambda^2 \le |\lambda| -
|a|$. -/
theorem tvdKfdsStep_linear_harten_coeffs {a dt dx lam : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hcfl : (dt / dx) * lam ^ 2 ≤ |lam| - |a|) (u : ℤ → ℝ) :
    ∃ C D : ℤ → ℝ,
      (∀ j : ℤ, tvdKfdsStep (fun v ↦ a * v) dt dx (fun _ ↦ lam) u j =
        u j + C j * (u (j + 1) - u j) - D (j - 1) * (u j - u (j - 1))) ∧
      (∀ j : ℤ, 0 ≤ C j) ∧ (∀ j : ℤ, 0 ≤ D j) ∧ (∀ j m : ℤ, C j + D m ≤ 1) := by
  let ν := dt / dx; let L := |lam|
  have hν : 0 ≤ ν := div_nonneg hdt hdx.le
  have hν_sq : 0 ≤ (dt / dx) * lam ^ 2 := mul_nonneg hν (sq_nonneg lam)
  have hνL : ν * L ≤ 1 := by
    rcases eq_or_lt_of_le (abs_nonneg lam) with hL0 | hLpos
    · simp [L, ← hL0]
    · have hsq : L ^ 2 = lam ^ 2 := sq_abs lam; nlinarith [abs_nonneg a, hcfl]
  let γPos := (1 / 2) * (L + a - ν * lam ^ 2); let γNeg := (1 / 2) * (L - a - ν * lam ^ 2)
  have hγPos : 0 ≤ γPos := by dsimp only [γPos, L, ν]; linarith [neg_abs_le a]
  have hγNeg : 0 ≤ γNeg := by dsimp only [γNeg, L, ν]; linarith [le_abs_self a]
  let APos : ℤ → ℝ := fun k ↦ tvdAntiDiffPos (fun v ↦ a * v) dt dx lam (u k) (u (k + 1))
  let ANeg : ℤ → ℝ := fun k ↦ tvdAntiDiffNeg (fun v ↦ a * v) dt dx lam (u k) (u (k + 1))
  have hAPos : ∀ k : ℤ, APos k = -γPos * (u (k + 1) - u k) := fun k ↦ by
    dsimp only [APos, γPos, L, ν]; rw [tvdAntiDiffPos_def]; ring
  have hANeg : ∀ k : ℤ, ANeg k = -γNeg * (u (k + 1) - u k) := fun k ↦ by
    dsimp only [ANeg, γNeg, L, ν]; rw [tvdAntiDiffNeg_def]; ring
  let sNeg : ℤ → ℝ := fun k ↦
    minmodRatio (ANeg (k + 1)) (ANeg k) - minmodRatio (ANeg (k - 1)) (ANeg k)
  let sPos : ℤ → ℝ := fun k ↦
    minmodRatio (APos (k + 1)) (APos k) - minmodRatio (APos (k - 1)) (APos k)
  have hsNeg : ∀ k : ℤ, -1 ≤ sNeg k ∧ sNeg k ≤ 1 := fun k ↦
    ⟨by linarith [(minmodRatio_bounds (ANeg (k + 1)) (ANeg k)).2.1,
        (minmodRatio_bounds (ANeg (k - 1)) (ANeg k)).2.2],
      by linarith [(minmodRatio_bounds (ANeg (k + 1)) (ANeg k)).2.2,
        (minmodRatio_bounds (ANeg (k - 1)) (ANeg k)).2.1]⟩
  have hsPos : ∀ k : ℤ, -1 ≤ sPos k ∧ sPos k ≤ 1 := fun k ↦
    ⟨by linarith [(minmodRatio_bounds (APos (k + 1)) (APos k)).2.1,
        (minmodRatio_bounds (APos (k - 1)) (APos k)).2.2],
      by linarith [(minmodRatio_bounds (APos (k + 1)) (APos k)).2.2,
        (minmodRatio_bounds (APos (k - 1)) (APos k)).2.1]⟩
  refine ⟨fun k ↦ (ν / 2) * (L - a - γNeg * sNeg k),
    fun k ↦ (ν / 2) * (L + a + γPos * sPos k), fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j m ↦ ?_⟩
  · have hj1 : j - 1 + 1 = j := sub_add_cancel j 1
    have hj2 : j - 1 + 2 = j + 1 := by omega
    have hj3 : j + 1 + 1 = j + 2 := by omega
    have hm1 : minmod (APos j) (APos (j - 1)) =
        minmodRatio (APos (j - 1 + 1)) (APos (j - 1)) * (-γPos * (u j - u (j - 1))) := by
      rw [hj1, ← (minmodRatio_bounds _ _).1, hAPos (j - 1), hj1]
    have hm2 : minmod (APos (j - 1)) (APos (j - 1 - 1)) =
        minmodRatio (APos (j - 1 - 1)) (APos (j - 1)) * (-γPos * (u j - u (j - 1))) := by
      rw [minmod_comm, ← (minmodRatio_bounds _ _).1, hAPos (j - 1), hj1]
    have hm3 : minmod (ANeg j) (ANeg (j + 1)) =
        minmodRatio (ANeg (j + 1)) (ANeg j) * (-γNeg * (u (j + 1) - u j)) := by
      rw [minmod_comm, ← (minmodRatio_bounds _ _).1, hANeg j]
    have hm4 : minmod (ANeg (j - 1)) (ANeg j) =
        minmodRatio (ANeg (j - 1)) (ANeg j) * (-γNeg * (u (j + 1) - u j)) := by
      rw [← (minmodRatio_bounds _ _).1, hANeg j]
    dsimp only [APos, ANeg] at hm1 hm2 hm3 hm4; simp only [sub_add_cancel, hj3] at hm1 hm2 hm3 hm4
    rw [tvdKfdsStep_def, conservativeUpdate_def]
    simp only [tvdKfdsInterfaceFlux_def, kfdsInterfaceFlux_def, hj1, hj2, smul_eq_mul]
    rw [hm1, hm2, hm3, hm4]; dsimp only [sNeg, sPos, APos, ANeg, L, ν]
    simp only [sub_add_cancel, hj3]; ring
  · have hbound : γNeg * sNeg j ≤ γNeg := by nlinarith [(hsNeg j).2]
    have hbase : 0 ≤ L - a - γNeg := by dsimp only [γNeg, L, ν]; linarith [le_abs_self a]
    exact mul_nonneg (div_nonneg hν zero_le_two) (by linarith)
  · have hbound : -γPos ≤ γPos * sPos j := by nlinarith [(hsPos j).1]
    have hbase : 0 ≤ L + a - γPos := by dsimp only [γPos, L, ν]; linarith [neg_abs_le a]
    exact mul_nonneg (div_nonneg hν zero_le_two) (by linarith)
  · have hbN : -(γNeg * sNeg j) ≤ γNeg := by nlinarith [(hsNeg j).1]
    have hbP : γPos * sPos m ≤ γPos := by nlinarith [(hsPos m).2]
    have hsum_in : (L - a - γNeg * sNeg j) + (L + a + γPos * sPos m) ≤ 3 * L - ν * L ^ 2 := by
      have hsum_γ : L - a + γNeg + (L + a + γPos) = 3 * L - ν * L ^ 2 := by
        dsimp only [γNeg, γPos]; rw [← sq_abs lam]; ring
      linarith
    have hmul : (ν / 2) * ((L - a - γNeg * sNeg j) + (L + a + γPos * sPos m)) ≤
        (ν / 2) * (3 * L - ν * L ^ 2) :=
      mul_le_mul_of_nonneg_left hsum_in (div_nonneg hν zero_le_two)
    have hquad : (ν / 2) * (3 * L - ν * L ^ 2) ≤ 1 := by
      have hfac : 1 - (ν / 2) * (3 * L - ν * L ^ 2) =
          (1 / 2) * (1 - ν * L) * (2 - ν * L) := by ring
      nlinarith
    linarith

/-- **TVD-KFDS Total Variation Diminishing Theorem** for linear advection $g(u) = a u$ on
$\mathbb{Z}$ under $\Delta t \ge 0$, $\Delta x > 0$, and
$\frac{\Delta t}{\Delta x}\lambda^2 \le |\lambda| - |a|$. -/
theorem discreteTotalVariation_tvdKfdsStep_linear_le {a dt dx lam : ℝ} (hdt : 0 ≤ dt)
    (hdx : 0 < dx) (hcfl : (dt / dx) * lam ^ 2 ≤ |lam| - |a|) {u : ℤ → ℝ}
    (hu : HasBoundedDiscreteTV u) :
    HasBoundedDiscreteTV (tvdKfdsStep (fun v ↦ a * v) dt dx (fun _ ↦ lam) u) ∧
      discreteTotalVariation (tvdKfdsStep (fun v ↦ a * v) dt dx (fun _ ↦ lam) u) ≤
        discreteTotalVariation u := by
  obtain ⟨C, D, hinc, hC, hD, hCD⟩ := tvdKfdsStep_linear_harten_coeffs hdt hdx hcfl u
  exact ⟨hasBoundedDiscreteTV_of_hartenIncremental hu hinc hC hD (fun j ↦ hCD j j),
    discreteTotalVariation_le_of_hartenIncremental hu hinc hC hD (fun j ↦ hCD j j)⟩

/-- **TVD-KFDS Discrete Maximum Principle** for linear advection $g(u) = a u$ on $\mathbb{Z}$
under $\Delta t \ge 0$, $\Delta x > 0$, and
$\frac{\Delta t}{\Delta x}\lambda^2 \le |\lambda| - |a|$. -/
theorem tvdKfdsStep_linear_mem_Icc {a dt dx lam m M : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hcfl : (dt / dx) * lam ^ 2 ≤ |lam| - |a|) {u : ℤ → ℝ}
    (hu_bdd : ∀ k : ℤ, m ≤ u k ∧ u k ≤ M) (j : ℤ) :
    m ≤ tvdKfdsStep (fun v ↦ a * v) dt dx (fun _ ↦ lam) u j ∧
      tvdKfdsStep (fun v ↦ a * v) dt dx (fun _ ↦ lam) u j ≤ M := by
  obtain ⟨C, D, hinc, hC, hD, hCD⟩ := tvdKfdsStep_linear_harten_coeffs hdt hdx hcfl u
  exact mem_Icc_of_hartenIncremental hinc hC hD (fun k ↦ hCD k (k - 1)) hu_bdd j

/-- Non-vacuity witness for linear-advection Harten TVD and discrete maximum principle at $a = 1$,
$\lambda = 3$, $\Delta t = 1$, $\Delta x = 5$ on the unit pulse $u_j = \mathbf{1}_{j = 0}$
(`discreteTotalVariation u = 2`). -/
theorem tvdKfdsStep_linear_pulse_witness :
    let u : ℤ → ℝ := fun j ↦ if j = 0 then 1 else 0
    let uNext := tvdKfdsStep (fun v ↦ 1 * v) 1 5 (fun _ ↦ 3) u
    ((1 : ℝ) / 5) * (3 : ℝ) ^ 2 ≤ |(3 : ℝ)| - |(1 : ℝ)| ∧ discreteTotalVariation u = 2 ∧
      HasBoundedDiscreteTV uNext ∧ discreteTotalVariation uNext ≤ 2 ∧
      ∀ j : ℤ, 0 ≤ uNext j ∧ uNext j ≤ 1 := by
  intro u uNext
  have hcfl : ((1 : ℝ) / 5) * (3 : ℝ) ^ 2 ≤ |(3 : ℝ)| - |(1 : ℝ)| := by norm_num
  have htvd := discreteTotalVariation_tvdKfdsStep_linear_le (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 5) hcfl hasBoundedDiscreteTV_indicator_zero
  have hbnd : ∀ k : ℤ, 0 ≤ u k ∧ u k ≤ 1 := fun k ↦ by dsimp only [u]; split_ifs <;> norm_num
  exact ⟨hcfl, discreteTotalVariation_indicator_zero, htvd.1,
    htvd.2.trans_eq discreteTotalVariation_indicator_zero, fun j ↦
      tvdKfdsStep_linear_mem_Icc (by norm_num) (by norm_num) hcfl hbnd j⟩

/-! ### 3. Sections 5.1--5.3: 1-D Convection--Diffusion KFDS, KLW, and TVD-KFDS -/

/-- Centered macroscopic viscous cell-interface flux (`TV-KFDS_V1.1.tex`, Eqs. (1060), (1120)). -/
def viscousInterfaceFlux (ν uxL uxR : ℝ) : ℝ := (1 / 2) * (ν * uxL + ν * uxR)

theorem viscousInterfaceFlux_def (ν uxL uxR : ℝ) :
    viscousInterfaceFlux ν uxL uxR = (1 / 2) * (ν * uxL + ν * uxR) := rfl
@[simp, grind =] theorem viscousInterfaceFlux_zero_left (uxL uxR : ℝ) :
    viscousInterfaceFlux 0 uxL uxR = 0 := by rw [viscousInterfaceFlux_def]; ring

/-- Split Chapman--Enskog positive and negative moments (`TV-KFDS_V1.1.tex`, Eq. (1033)) for
$\lambda \neq 0$. -/
theorem fvMoment_fvVelMatrixSplit_fvChapmanEnskog (g : ℝ → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (ν u ux : ℝ) :
    fvMoment (fvVelMatrixPos lam *ᵥ fvChapmanEnskog g lam ν u ux) =
        fvSplitFluxPos g lam u - (1 / 2) * (ν * ux) ∧
      fvMoment (fvVelMatrixNeg lam *ᵥ fvChapmanEnskog g lam ν u ux) =
        fvSplitFluxNeg g lam u - (1 / 2) * (ν * ux) :=
  ⟨by rw [fvChapmanEnskog_def, mulVec_sub, fvMoment_sub,
      fvMoment_fvVelMatrixPos_fvEquilibrium g hlam u,
      fvMoment_fvVelMatrixPos_fvViscousEquilibrium ν ux hlam],
    by rw [fvChapmanEnskog_def, mulVec_sub, fvMoment_sub,
      fvMoment_fvVelMatrixNeg_fvEquilibrium g hlam u,
      fvMoment_fvVelMatrixNeg_fvViscousEquilibrium ν ux hlam]⟩

/-- **Viscous Upwinding Cancellation Theorem** (`TV-KFDS_V1.1.tex`, Section 5.1,
Eqs. (1028)--(1063)): for $\lambda \neq 0$, `kfdsKineticFlux` on `fvChapmanEnskog` cancels all
$|\Lambda|$ numerical dissipation on `fvViscousEquilibrium` and yields `kfdsInterfaceFlux` minus
centered `viscousInterfaceFlux`. -/
theorem fvMoment_kfdsKineticFlux_fvChapmanEnskog (g : ℝ → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (ν uL uxL uR uxR : ℝ) :
    fvMoment (kfdsKineticFlux lam (fvChapmanEnskog g lam ν uL uxL)
        (fvChapmanEnskog g lam ν uR uxR)) =
      kfdsInterfaceFlux g lam uL uR - viscousInterfaceFlux ν uxL uxR := by
  rw [kfdsKineticFlux_def, fvMoment_add,
    (fvMoment_fvVelMatrixSplit_fvChapmanEnskog g hlam ν uL uxL).1,
    (fvMoment_fvVelMatrixSplit_fvChapmanEnskog g hlam ν uR uxR).2,
    kfdsInterfaceFlux_eq_split_sum, viscousInterfaceFlux_def]; ring

/-- Moment of `klwKineticFlux` on `fvViscousEquilibrium` (`TV-KFDS_V1.1.tex`,
Eqs. (1091)--(1130)) for $\lambda \neq 0$: the $\Lambda^2$ dissipation term vanishes via
$\mathbf{P}\Lambda^2\mathbf{f}^{\mathrm{eq}}_v = 0$, leaving `viscousInterfaceFlux`. -/
theorem fvMoment_klwKineticFlux_fvViscousEquilibrium (dt dx : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (ν uxL uxR : ℝ) :
    fvMoment (klwKineticFlux dt dx lam (fvViscousEquilibrium ν uxL lam)
        (fvViscousEquilibrium ν uxR lam)) = viscousInterfaceFlux ν uxL uxR := by
  rw [klwKineticFlux_def, fvMoment_sub, fvMoment_smul, fvMoment_smul, fvMoment_add, fvMoment_smul,
    mulVec_sub, fvMoment_sub, fvMoment_fvVelMatrix_fvViscousEquilibrium ν uxL hlam,
    fvMoment_fvVelMatrix_fvViscousEquilibrium ν uxR hlam,
    fvMoment_fvVelMatrix_sq_fvViscousEquilibrium, fvMoment_fvVelMatrix_sq_fvViscousEquilibrium,
    viscousInterfaceFlux_def]; ring

/-- **Viscous Lax--Wendroff Cancellation Theorem** (`TV-KFDS_V1.1.tex`, Section 5.2,
Eqs. (1101)--(1131)): for $\lambda \neq 0$, `klwKineticFlux` on `fvChapmanEnskog` yields
`klwInterfaceFlux` minus centered `viscousInterfaceFlux`. -/
theorem fvMoment_klwKineticFlux_fvChapmanEnskog (g : ℝ → ℝ) (dt dx : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (ν uL uxL uR uxR : ℝ) :
    fvMoment (klwKineticFlux dt dx lam (fvChapmanEnskog g lam ν uL uxL)
        (fvChapmanEnskog g lam ν uR uxR)) =
      klwInterfaceFlux g dt dx lam uL uR - viscousInterfaceFlux ν uxL uxR := by
  have hlin : klwKineticFlux dt dx lam (fvChapmanEnskog g lam ν uL uxL)
        (fvChapmanEnskog g lam ν uR uxR) =
      klwKineticFlux dt dx lam (fvEquilibrium g lam uL) (fvEquilibrium g lam uR) -
        klwKineticFlux dt dx lam (fvViscousEquilibrium ν uxL lam)
          (fvViscousEquilibrium ν uxR lam) := by
    simp only [fvChapmanEnskog_def, klwKineticFlux_def, mulVec_sub]; ext i; simp; ring
  rw [hlin, fvMoment_sub, fvMoment_klwKineticFlux_fvEquilibrium g dt dx hlam uL uR,
    fvMoment_klwKineticFlux_fvViscousEquilibrium dt dx hlam ν uxL uxR]

/-- First-order KFDS step for 1-D convection--diffusion (`TV-KFDS_V1.1.tex`, Eq. (1044)). -/
def viscousKfdsStep (g : ℝ → ℝ) (ν dt dx : ℝ) (lamFace u ux : ℤ → ℝ) : ℤ → ℝ :=
  conservativeUpdate dt dx u (fun j ↦ kfdsInterfaceFlux g (lamFace j) (u j) (u (j + 1)) -
    viscousInterfaceFlux ν (ux j) (ux (j + 1)))

/-- Second-order KLW step for 1-D convection--diffusion (`TV-KFDS_V1.1.tex`, Eq. (1109),
`\label{KLWVisc_update_formula}`). -/
def viscousKlwStep (g : ℝ → ℝ) (ν dt dx : ℝ) (lamFace u ux : ℤ → ℝ) : ℤ → ℝ :=
  conservativeUpdate dt dx u (fun j ↦ klwInterfaceFlux g dt dx (lamFace j) (u j) (u (j + 1)) -
    viscousInterfaceFlux ν (ux j) (ux (j + 1)))

/-- High-resolution TVD-KFDS step for convection--diffusion (`TV-KFDS_V1.1.tex`, Eq. (1279)). -/
def viscousTvdKfdsStep (g : ℝ → ℝ) (ν dt dx : ℝ) (lamFace u ux : ℤ → ℝ) : ℤ → ℝ :=
  conservativeUpdate dt dx u (fun j ↦
    tvdKfdsInterfaceFlux g dt dx (lamFace j) (u (j - 1)) (u j) (u (j + 1)) (u (j + 2)) -
      viscousInterfaceFlux ν (ux j) (ux (j + 1)))

theorem viscousKfdsStep_def (g : ℝ → ℝ) (ν dt dx : ℝ) (lamFace u ux : ℤ → ℝ) (j : ℤ) :
    viscousKfdsStep g ν dt dx lamFace u ux j = conservativeUpdate dt dx u (fun k ↦
      kfdsInterfaceFlux g (lamFace k) (u k) (u (k + 1)) -
        viscousInterfaceFlux ν (ux k) (ux (k + 1))) j := rfl
theorem viscousKlwStep_def (g : ℝ → ℝ) (ν dt dx : ℝ) (lamFace u ux : ℤ → ℝ) (j : ℤ) :
    viscousKlwStep g ν dt dx lamFace u ux j = conservativeUpdate dt dx u (fun k ↦
      klwInterfaceFlux g dt dx (lamFace k) (u k) (u (k + 1)) -
        viscousInterfaceFlux ν (ux k) (ux (k + 1))) j := rfl
theorem viscousTvdKfdsStep_def (g : ℝ → ℝ) (ν dt dx : ℝ) (lamFace u ux : ℤ → ℝ) (j : ℤ) :
    viscousTvdKfdsStep g ν dt dx lamFace u ux j = conservativeUpdate dt dx u (fun k ↦
      tvdKfdsInterfaceFlux g dt dx (lamFace k) (u (k - 1)) (u k) (u (k + 1)) (u (k + 2)) -
        viscousInterfaceFlux ν (ux k) (ux (k + 1))) j := rfl

/-- Moment recovery for the conservative 1-D convection--diffusion KFDS update (`TV-KFDS_V1.1.tex`,
Section 5.1, Eqs. (1007)--(1046)) for constant $\lambda \neq 0$. -/
theorem fvMoment_conservativeUpdate_kfdsKineticFlux_fvChapmanEnskog (g : ℝ → ℝ) (ν dt dx : ℝ)
    {lam : ℝ} (hlam : lam ≠ 0) (u ux : ℤ → ℝ) (j : ℤ) :
    fvMoment (conservativeUpdate dt dx (fun k ↦ fvChapmanEnskog g lam ν (u k) (ux k))
        (fun k ↦ kfdsKineticFlux lam (fvChapmanEnskog g lam ν (u k) (ux k))
          (fvChapmanEnskog g lam ν (u (k + 1)) (ux (k + 1)))) j) =
      viscousKfdsStep g ν dt dx (fun _ ↦ lam) u ux j := by
  rw [conservativeUpdate_def, fvMoment_sub, fvMoment_smul, fvMoment_sub, fvMoment_fvChapmanEnskog,
    fvMoment_kfdsKineticFlux_fvChapmanEnskog g hlam,
    fvMoment_kfdsKineticFlux_fvChapmanEnskog g hlam, sub_add_cancel, viscousKfdsStep_def,
    conservativeUpdate_def, smul_eq_mul, sub_add_cancel]

/-- Moment recovery for the conservative 1-D convection--diffusion KLW update (`TV-KFDS_V1.1.tex`,
Section 5.2, Eqs. (1102)--(1113)) for constant $\lambda \neq 0$. -/
theorem fvMoment_conservativeUpdate_klwKineticFlux_fvChapmanEnskog (g : ℝ → ℝ) (ν dt dx : ℝ)
    {lam : ℝ} (hlam : lam ≠ 0) (u ux : ℤ → ℝ) (j : ℤ) :
    fvMoment (conservativeUpdate dt dx (fun k ↦ fvChapmanEnskog g lam ν (u k) (ux k))
        (fun k ↦ klwKineticFlux dt dx lam (fvChapmanEnskog g lam ν (u k) (ux k))
          (fvChapmanEnskog g lam ν (u (k + 1)) (ux (k + 1)))) j) =
      viscousKlwStep g ν dt dx (fun _ ↦ lam) u ux j := by
  rw [conservativeUpdate_def, fvMoment_sub, fvMoment_smul, fvMoment_sub, fvMoment_fvChapmanEnskog,
    fvMoment_klwKineticFlux_fvChapmanEnskog g dt dx hlam,
    fvMoment_klwKineticFlux_fvChapmanEnskog g dt dx hlam, sub_add_cancel, viscousKlwStep_def,
    conservativeUpdate_def, smul_eq_mul, sub_add_cancel]

/-- Sign-flip discrepancy on line 1141 of `TV-KFDS_V1.1.tex` (`arXiv:2409.20101v1`): inserting the
printed definition $\mathbf{h}_v = -\Lambda \mathbf{f}^{\mathrm{eq}}_v$ from line 1141 into the
averaged viscous interface flux $\frac{1}{2}(\mathbf{h}_{v,L} + \mathbf{h}_{v,R})$ yields
$-\mathrm{viscousInterfaceFlux}\;\nu\;u_{x,L}\;u_{x,R}$ rather than the positive diffusion flux
$+\mathrm{viscousInterfaceFlux}\;\nu\;u_{x,L}\;u_{x,R}$ of lines 1150 and 1158 (witnessed at
$\nu = 1, \lambda = 1, u_{x,L} = 0, u_{x,R} = 2$, where $1 \neq -1$). -/
theorem viscous_line1141_sign_flip_counterexample :
    (∀ (ν : ℝ) {lam : ℝ}, lam ≠ 0 → ∀ uxL uxR : ℝ,
      fvMoment ((1 / 2 : ℝ) •
          (-(fvVelMatrix lam *ᵥ fvViscousEquilibrium ν uxL lam) +
            -(fvVelMatrix lam *ᵥ fvViscousEquilibrium ν uxR lam))) =
        -viscousInterfaceFlux ν uxL uxR) ∧
    (fvMoment ((1 / 2 : ℝ) •
        ((fvVelMatrix 1 *ᵥ fvViscousEquilibrium 1 0 1) +
          (fvVelMatrix 1 *ᵥ fvViscousEquilibrium 1 2 1))) = 1 ∧
      fvMoment ((1 / 2 : ℝ) •
        (-(fvVelMatrix 1 *ᵥ fvViscousEquilibrium 1 0 1) +
          -(fvVelMatrix 1 *ᵥ fvViscousEquilibrium 1 2 1))) = -1 ∧
      (1 : ℝ) ≠ -1) := by
  have hflip : ∀ (ν : ℝ) {lam : ℝ}, lam ≠ 0 → ∀ uxL uxR : ℝ,
      fvMoment ((1 / 2 : ℝ) •
          (-(fvVelMatrix lam *ᵥ fvViscousEquilibrium ν uxL lam) +
            -(fvVelMatrix lam *ᵥ fvViscousEquilibrium ν uxR lam))) =
        -viscousInterfaceFlux ν uxL uxR := by
    intro ν lam hlam uxL uxR
    have hneg : -(fvVelMatrix lam *ᵥ fvViscousEquilibrium ν uxL lam) +
        -(fvVelMatrix lam *ᵥ fvViscousEquilibrium ν uxR lam) =
        -((fvVelMatrix lam *ᵥ fvViscousEquilibrium ν uxL lam) +
          (fvVelMatrix lam *ᵥ fvViscousEquilibrium ν uxR lam)) := by
      ext i; simp; ring
    have hnegMoment : ∀ f : Fin 2 → ℝ, fvMoment (-f) = -fvMoment f := fun f ↦ by
      simp [fvMoment_apply]; ring
    rw [hneg, smul_neg, hnegMoment, fvMoment_smul, fvMoment_add,
      fvMoment_fvVelMatrix_fvViscousEquilibrium ν uxL hlam,
      fvMoment_fvVelMatrix_fvViscousEquilibrium ν uxR hlam, viscousInterfaceFlux_def]
  have hpos : fvMoment ((1 / 2 : ℝ) •
      ((fvVelMatrix 1 *ᵥ fvViscousEquilibrium 1 0 1) +
        (fvVelMatrix 1 *ᵥ fvViscousEquilibrium 1 2 1))) = 1 := by
    rw [fvMoment_smul, fvMoment_add, fvMoment_fvVelMatrix_fvViscousEquilibrium 1 0 one_ne_zero,
      fvMoment_fvVelMatrix_fvViscousEquilibrium 1 2 one_ne_zero]
    norm_num
  have hnegVal : fvMoment ((1 / 2 : ℝ) •
      (-(fvVelMatrix 1 *ᵥ fvViscousEquilibrium 1 0 1) +
        -(fvVelMatrix 1 *ᵥ fvViscousEquilibrium 1 2 1))) = -1 := by
    rw [hflip 1 one_ne_zero 0 2, viscousInterfaceFlux_def]
    norm_num
  exact ⟨hflip, hpos, hnegVal, by norm_num⟩

/-- Rearranged convective-plus-diffusive form of `viscousTvdKfdsStep` (`TV-KFDS_V1.1.tex`,
Eq. (1279)). -/
theorem viscousTvdKfdsStep_eq_add_viscous (g : ℝ → ℝ) (ν dt dx : ℝ) (lamFace u ux : ℤ → ℝ)
    (j : ℤ) :
    viscousTvdKfdsStep g ν dt dx lamFace u ux j = tvdKfdsStep g dt dx lamFace u j +
      (dt / dx) * (viscousInterfaceFlux ν (ux j) (ux (j + 1)) -
        viscousInterfaceFlux ν (ux (j - 1)) (ux j)) := by
  rw [viscousTvdKfdsStep_def, tvdKfdsStep_def, conservativeUpdate_def, conservativeUpdate_def]
  simp only [sub_add_cancel, smul_eq_mul]; ring

/-- Inviscid limit $\nu = 0$: `viscousKlwStep` and `viscousTvdKfdsStep` reduce to `klwStep` and
`tvdKfdsStep`. -/
theorem viscousSteps_zero_viscosity (g : ℝ → ℝ) (dt dx : ℝ) (lamFace u ux : ℤ → ℝ) :
    viscousKlwStep g 0 dt dx lamFace u ux = klwStep g dt dx lamFace u ∧
      viscousTvdKfdsStep g 0 dt dx lamFace u ux = tvdKfdsStep g dt dx lamFace u := by
  constructor <;> (ext j; simp [viscousKlwStep_def, klwStep_def, viscousTvdKfdsStep_def,
    tvdKfdsStep_def])

/-- Discrete conservation of `viscousKfdsStep`, `viscousKlwStep`, and `viscousTvdKfdsStep` over
any finite cell interval $[j_{\min}, j_{\max}]$. -/
theorem sum_Icc_viscousSteps (g : ℝ → ℝ) (ν dt dx : ℝ) (lamFace u ux : ℤ → ℝ) {jMin jMax : ℤ}
    (h : jMin ≤ jMax) :
    (∑ j ∈ Finset.Icc jMin jMax, viscousKfdsStep g ν dt dx lamFace u ux j =
      (∑ j ∈ Finset.Icc jMin jMax, u j) - (dt / dx) *
        ((kfdsInterfaceFlux g (lamFace jMax) (u jMax) (u (jMax + 1)) -
            viscousInterfaceFlux ν (ux jMax) (ux (jMax + 1))) -
          (kfdsInterfaceFlux g (lamFace (jMin - 1)) (u (jMin - 1)) (u jMin) -
            viscousInterfaceFlux ν (ux (jMin - 1)) (ux jMin)))) ∧
    (∑ j ∈ Finset.Icc jMin jMax, viscousKlwStep g ν dt dx lamFace u ux j =
      (∑ j ∈ Finset.Icc jMin jMax, u j) - (dt / dx) *
        ((klwInterfaceFlux g dt dx (lamFace jMax) (u jMax) (u (jMax + 1)) -
            viscousInterfaceFlux ν (ux jMax) (ux (jMax + 1))) -
          (klwInterfaceFlux g dt dx (lamFace (jMin - 1)) (u (jMin - 1)) (u jMin) -
            viscousInterfaceFlux ν (ux (jMin - 1)) (ux jMin)))) ∧
    (∑ j ∈ Finset.Icc jMin jMax, viscousTvdKfdsStep g ν dt dx lamFace u ux j =
      (∑ j ∈ Finset.Icc jMin jMax, u j) - (dt / dx) *
        ((tvdKfdsInterfaceFlux g dt dx (lamFace jMax)
              (u (jMax - 1)) (u jMax) (u (jMax + 1)) (u (jMax + 2)) -
            viscousInterfaceFlux ν (ux jMax) (ux (jMax + 1))) -
          (tvdKfdsInterfaceFlux g dt dx (lamFace (jMin - 1))
              (u (jMin - 2)) (u (jMin - 1)) (u jMin) (u (jMin + 1)) -
            viscousInterfaceFlux ν (ux (jMin - 1)) (ux jMin)))) := by
  have h1 : jMin - 1 - 1 = jMin - 2 := by omega
  have h2 : jMin - 1 + 1 = jMin := by omega
  have h3 : jMin - 1 + 2 = jMin + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simpa [viscousKfdsStep, smul_eq_mul, sub_add_cancel] using sum_Icc_conservativeUpdate dt dx u
      (fun j ↦ kfdsInterfaceFlux g (lamFace j) (u j) (u (j + 1)) -
        viscousInterfaceFlux ν (ux j) (ux (j + 1))) h
  · simpa [viscousKlwStep, smul_eq_mul, sub_add_cancel] using sum_Icc_conservativeUpdate dt dx u
      (fun j ↦ klwInterfaceFlux g dt dx (lamFace j) (u j) (u (j + 1)) -
        viscousInterfaceFlux ν (ux j) (ux (j + 1))) h
  · simpa [viscousTvdKfdsStep, smul_eq_mul, h1, h2, h3] using sum_Icc_conservativeUpdate dt dx u
      (fun j ↦
        tvdKfdsInterfaceFlux g dt dx (lamFace j) (u (j - 1)) (u j) (u (j + 1)) (u (j + 2)) -
          viscousInterfaceFlux ν (ux j) (ux (j + 1))) h

end Papers.arxiv_2409_20101
