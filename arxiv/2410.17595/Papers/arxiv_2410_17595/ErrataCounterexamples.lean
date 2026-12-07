module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian J. Hindenlang, Gabriel G. Plunk,
   Omar Maj, "Computing MHD equilibria of stellarators with a flexible coordinate frame",
   arXiv:2410.17595 (v3), https://arxiv.org/abs/2410.17595v3. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17595.CoordinateMaps
public import Papers.arxiv_2410_17595.FrameConstructions
public import Papers.arxiv_2410_17595.RotatedEllipse

/-!
# Counterexamples for Verified Source Discrepancies (`arXiv:2410.17595v3`)

This module constructs concrete, compiling counterexamples on genuine geometric and coordinate
carriers satisfying all standing hypotheses of Hindenlang, Plunk, and Maj (`arXiv:2410.17595v3`)
for the four mathematical discrepancies documented in `README.md#formalization-notes`:

1. **Eq. (5) (`\label{eq:energy}`, line 255) magnetic-energy integrand**:
   `erratum_eq5_magnetic_energy_integrand_counterexample` exhibits the periodic cylinder map
   `periodicCylinderMap` ($\det Dh = 1 > 0$) with $\Phi(\rho) = \rho$, $\chi = 0$, $\lambda = 0$
   at $\rho = 1/2 > 0$, where $|\mathbf{B}|^2 \sqrt{g} = 1$ whereas the printed integrand
   $(b^\vartheta g_{\vartheta\zeta} b^\zeta) / \sqrt{g}$ evaluates to $0$.
2. **Section 4.1 (`\label{sec:gff_cosntruction_frenet}`, line 428) discrete grid odd-multiple
   exclusion**:
   `erratum_sec4_1_gridPoint_odd_multiple_counterexample` exhibits $n_p = n_{\mathrm{FP}} = 2$
   (satisfying the standing Section 3.3 divisibility requirement $n_{\mathrm{FP}} \mid n_p$),
   where the first midpoint node $\zeta_1 = \pi / 2$ coincides with the odd multiple
   $\pi / n_{\mathrm{FP}}$.
3. **Appendix B (`\label{app:ellipse}`, eq. (30), line 764) semi-axis ordering when $a < b$**:
   `erratum_appB_semiAxes_order_counterexample` exhibits a centered rotated ellipse with minor
   radius $a = 1 > 0$ and major radius $b = 2 > a$ ($\Gamma_e = 0$, $\vartheta_0 = 0$), where
   $\varepsilon^+_{\mathrm{rec}} + \varepsilon^-_{\mathrm{rec}} = 2 \neq a$ and
   $\varepsilon^+_{\mathrm{rec}} - \varepsilon^-_{\mathrm{rec}} = 1 \neq b$.
4. **Appendix B (`\label{app:ellipse}`, eq. (31), line 769) single-argument $\arctan$ branch**:
   `erratum_appB_arctan_branch_counterexample` and `erratum_appB_arctan_zero_denom_counterexample`
   exhibit $a = 1 < b = 2$ at $\Gamma_e = \pi, \vartheta_0 = 0$ (where
   $\arctan(\dots) = 0 \neq \pi$) and $\Gamma_e = \pi/2, \vartheta_0 = 0$ (where the denominator
   $x^2_s - x^1_c = 0$ vanishes).

## Source correspondence

- `\label{eq:energy}`: `erratum_eq5_magnetic_energy_integrand_counterexample`
- `\label{sec:gff_cosntruction_frenet}`: `erratum_sec4_1_gridPoint_odd_multiple_counterexample`
- `\label{app:ellipse}`: `erratum_appB_semiAxes_order_counterexample`,
  `erratum_appB_arctan_branch_counterexample`, `erratum_appB_arctan_zero_denom_counterexample`

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open InnerProductGeometry Matrix WithLp
open scoped EuclideanSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2410_17595

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section MagneticEnergyIntegrandErratum

/-- **Counterexample to Eq. (5) (`\label{eq:energy}`, line 255)**:
On the periodic cylinder coordinate map $h(q^1, q^2, \zeta) = (q^1, q^2, \zeta)$ (which satisfies
$\det Dh = 1 > 0$) with $\Phi(\rho) = \rho$, $\chi(\rho) = 0$, $\lambda = 0$ at $p = (1/2, 0, 0)$
($\rho = 1/2 > 0$), we have $|\mathbf{B}|^2 \sqrt{g} = 1$, whereas the printed integrand
$(b^\vartheta g_{\vartheta\zeta} b^\zeta) / \sqrt{g}$ vanishes identically because
$g_{\vartheta\zeta} = 0$ and $b^\vartheta = 0$. -/
theorem erratum_eq5_magnetic_energy_integrand_counterexample :
    let f : ℝ³ → ℝ³ := periodicCylinderMap
    let chi : ℝ → ℝ := fun _ ↦ 0
    let phi : ℝ → ℝ := fun ρ ↦ ρ
    let lam : ℝ³ → ℝ := fun _ ↦ 0
    let p : ℝ³ := toLp 2 ![1 / 2, 0, 0]
    0 < p.ofLp 0 ∧
      0 < jacobianDetAt f p ∧
      ‖magFieldVec f chi phi lam p‖ ^ 2 * jacobianDetAt f p = 1 ∧
      (magContravariantTheta chi phi lam p * metricTensorAt f p 1 2 *
          magContravariantZeta phi lam p) / jacobianDetAt f p = 0 := by
  dsimp only
  set f : ℝ³ → ℝ³ := periodicCylinderMap
  set chi : ℝ → ℝ := fun _ ↦ 0
  set phi : ℝ → ℝ := fun ρ ↦ ρ
  set lam : ℝ³ → ℝ := fun _ ↦ 0
  set p : ℝ³ := toLp 2 ![1 / 2, 0, 0]
  have hJ : jacobianDetAt f p = 1 := jacobianDetAt_periodicCylinderMap p
  have hchi : deriv chi (p.ofLp 0) = 0 := by simp [chi]
  have hphi : deriv phi (p.ofLp 0) = 1 := by simp [phi]
  have hlam : fderiv ℝ lam p = 0 := by simp [lam]
  have hb1 : magContravariantTheta chi phi lam p = 0 := by
    simp [magContravariantTheta_def, hchi, hlam]
  have hb2 : magContravariantZeta phi lam p = 1 := by
    simp [magContravariantZeta_def, hphi, hlam]
  have he2 : coordPartDeriv f p 2 = EuclideanSpace.single 2 1 := by
    have hid : f = id := funext periodicCylinderMap_def
    rw [coordPartDeriv_def, hid, fderiv_id, ContinuousLinearMap.id_apply]
  have hg22 : metricTensorAt f p 2 2 = 1 := by
    rw [metricTensorAt_apply, he2, EuclideanSpace.inner_single_right]
    simp
  refine ⟨by norm_num, by rw [hJ]; exact zero_lt_one, ?_, ?_⟩
  · rw [norm_sq_magFieldVec_mul_jacobianDetAt, hb1, hb2, hg22, hJ]
    ring
  · rw [hb1, hb2, hJ]
    ring

end MagneticEnergyIntegrandErratum

section DiscreteGridOddMultipleErratum

/-- **Counterexample to Section 4.1 (`\label{sec:gff_cosntruction_frenet}`, line 428)**:
For $n_p = n_{\mathrm{FP}} = 2$ (satisfying the standing Section 3.3 requirement
$n_{\mathrm{FP}} \mid n_p$ with $m = n_p / n_{\mathrm{FP}} = 1$ odd), the first midpoint node
$\zeta_1 = \frac{1 - 1/2}{2}(2\pi) = \pi/2$ (`gridPoint 2 ⟨0, _⟩`) equals the odd multiple
$(2 \cdot 0 + 1)\pi / n_{\mathrm{FP}}$ where the signed curvature of `N2-12` changes sign. -/
theorem erratum_sec4_1_gridPoint_odd_multiple_counterexample :
    let np : ℕ := 2
    let nfp : ℕ := 2
    0 < nfp ∧ nfp ∣ np ∧
      gridPoint np ⟨0, by norm_num⟩ = (2 * (0 : ℝ) + 1) * Real.pi / (nfp : ℝ) := by
  dsimp only
  refine ⟨by norm_num, dvd_rfl, ?_⟩
  simp only [gridPoint_def, Nat.cast_zero, zero_add, Nat.cast_ofNat]
  ring

end DiscreteGridOddMultipleErratum

section RotatedEllipseErrata

/-- **Counterexample to Appendix B Eq. (30) (`\label{app:ellipse}`, line 764)**:
For a centered rotated ellipse with minor radius $a = 1 > 0$, major radius $b = 2 > a$,
$\Gamma_e = 0$, and $\vartheta_0 = 0$, the nonnegative square-root formulas
$\varepsilon^{(\pm)}_{\mathrm{rec}} = \frac{1}{2}\sqrt{(x^1_c \pm x^2_s)^2 + (x^1_s \mp x^2_c)^2}$
yield $\varepsilon^+_{\mathrm{rec}} + \varepsilon^-_{\mathrm{rec}} = 2 \neq 1 = a$ and
$\varepsilon^+_{\mathrm{rec}} - \varepsilon^-_{\mathrm{rec}} = 1 \neq 2 = b$. -/
theorem erratum_appB_semiAxes_order_counterexample :
    let a : ℝ := 1
    let b : ℝ := 2
    let Γₑ : ℝ := 0
    let ϑ₀ : ℝ := 0
    let epsPlusRec := (1 / 2 : ℝ) *
      Real.sqrt ((rotEllipseX1c a b Γₑ ϑ₀ + rotEllipseX2s a b Γₑ ϑ₀) ^ 2 +
        (rotEllipseX1s a b Γₑ ϑ₀ - rotEllipseX2c a b Γₑ ϑ₀) ^ 2)
    let epsMinusRec := (1 / 2 : ℝ) *
      Real.sqrt ((rotEllipseX1c a b Γₑ ϑ₀ - rotEllipseX2s a b Γₑ ϑ₀) ^ 2 +
        (rotEllipseX1s a b Γₑ ϑ₀ + rotEllipseX2c a b Γₑ ϑ₀) ^ 2)
    0 < a ∧ a < b ∧
      epsPlusRec + epsMinusRec ≠ a ∧
      epsPlusRec - epsMinusRec ≠ b := by
  dsimp only
  have hswap := recover_axes_swapped_of_le (a := 1) (b := 2) (by norm_num) (by norm_num) 0 0
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [hswap.1]
    norm_num
  · rw [hswap.2]
    norm_num

/-- **Counterexample to Appendix B Eq. (31) (`\label{app:ellipse}`, line 769) branch range**:
For $a = 1 < b = 2$, $\Gamma_e = \pi$, and $\vartheta_0 = 0$, we have
$\Gamma_e + \vartheta_0 = \pi$, whereas single-argument
$\arctan\left(\frac{x^1_s + x^2_c}{x^2_s - x^1_c}\right) = \arctan(0) = 0 \neq \pi$. -/
theorem erratum_appB_arctan_branch_counterexample :
    let a : ℝ := 1
    let b : ℝ := 2
    let Γₑ : ℝ := Real.pi
    let ϑ₀ : ℝ := 0
    0 < a ∧ a < b ∧
      Real.arctan
        ((rotEllipseX1s a b Γₑ ϑ₀ + rotEllipseX2c a b Γₑ ϑ₀) /
          (rotEllipseX2s a b Γₑ ϑ₀ - rotEllipseX1c a b Γₑ ϑ₀)) ≠ Γₑ + ϑ₀ := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [rotEllipse_pair_diff_sin, rotEllipse_pair_diff_cos]
  simp only [add_zero, Real.sin_pi, mul_zero, zero_div, Real.arctan_zero]
  exact Real.pi_ne_zero.symm

/-- **Counterexample to Appendix B Eq. (31) (`\label{app:ellipse}`, line 769) zero denominator**:
For $a = 1 < b = 2$, $\Gamma_e = \pi / 2$, and $\vartheta_0 = 0$, the denominator
$x^2_s - x^1_c = (b - a)\cos(\Gamma_e + \vartheta_0)$ vanishes identically. -/
theorem erratum_appB_arctan_zero_denom_counterexample :
    let a : ℝ := 1
    let b : ℝ := 2
    let Γₑ : ℝ := Real.pi / 2
    let ϑ₀ : ℝ := 0
    0 < a ∧ a < b ∧
      rotEllipseX2s a b Γₑ ϑ₀ - rotEllipseX1c a b Γₑ ϑ₀ = 0 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [rotEllipse_pair_diff_cos]
  simp

end RotatedEllipseErrata

end Papers.arxiv_2410_17595
