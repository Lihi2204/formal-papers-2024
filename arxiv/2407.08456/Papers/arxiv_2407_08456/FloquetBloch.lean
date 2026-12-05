module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Touboul, Bruno Lombard, Raphaël
   Assier, Sébastien Guenneau, Richard Craster, "Propagation and non-reciprocity in
   time-modulated diffusion through the lens of high-order homogenization", arXiv:2407.08456
   (v1), https://arxiv.org/abs/2407.08456, DOI: https://doi.org/10.1098/rspa.2024.0513. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Analysis.Complex.Sqrt
public import Papers.arxiv_2407_08456.CellProblemsOrder2
public import Papers.arxiv_2407_08456.FrameTransforms

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Floquet-Bloch Analysis for Bilayered Media and Effective Dispersion Relations

Formalizes Section 3.1 (Floquet-Bloch dispersion analysis in the moving frame for bilayered
media under Model 1 and Model 2), closed-form bilayer periodic cell solutions and integrals
(`\eqref{beta1_2}`), and the second-order effective dispersion relation (`\eqref{eq:DD_order2}`)
from Section 5.3 of `arXiv:2407.08456v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_08456.bloch_phase_moving_frame`,
  `Papers.arxiv_2407_08456.movingFrameOmega`, `Papers.arxiv_2407_08456.blochProfile`:
  moving-frame vs. fixed-frame Bloch phase and frequency link (`\eqref{eq:BF_decompo}`,
  `\eqref{eq:BF_cond}`, `\eqref{link_frequency_MF_FF}`).
* `Papers.arxiv_2407_08456.bilayerStep`, `Papers.arxiv_2407_08456.bilayerCellP`,
  `Papers.arxiv_2407_08456.bilayerCellPDeriv`: $1$-periodic bilayer material profile and
  closed-form leading-order cell corrector $P$, together with closed-form integrals for
  $\langle g \rangle$, $\sigma_0$, $\langle P^2 \rangle$, and $\langle P^2 / \sigma \rangle$
  (`\eqref{beta1_2}`).
* `Papers.arxiv_2407_08456.floquetDeltaModel1`, `Papers.arxiv_2407_08456.floquetRootModel1`,
  `Papers.arxiv_2407_08456.floquetMatrixModel1`, `Papers.arxiv_2407_08456.floquetDeltaModel2`,
  `Papers.arxiv_2407_08456.floquetRootModel2`, `Papers.arxiv_2407_08456.floquetMatrixModel2`:
  Model 1 and Model 2 $4 \times 4$ Floquet-Bloch dispersion matrices (`\eqref{eq:Matrix_M}`,
  `\eqref{roots_BF}`).
* `Papers.arxiv_2407_08456.det_floquetMatrixModel1_eq_model2`,
  `Papers.arxiv_2407_08456.det_floquetMatrixModel1_zero_vm_neg_kappa`,
  `Papers.arxiv_2407_08456.det_floquetMatrixModel1_zero_zero`: single-parameter determinant
  coincidence ($\bar\gamma_A = \bar\gamma_B$), reciprocal symmetry at $v_m = 0$, and
  zero-frequency degeneracy $\det \boldsymbol{M}(0, 0) = 0$.
* `Papers.arxiv_2407_08456.effectiveDispersionPoly`,
  `Papers.arxiv_2407_08456.effectiveDispersionOmega`: second-order effective dispersion
  relation (`\eqref{eq:DD_order2}`), strict temporal decay $\Im(\Omega) > 0$, and odd
  non-reciprocal propagation $\Re(\Omega) \neq 0$.

## Source correspondence

* `Prsa5-HAL.tex` (`arXiv:2407.08456v1`):
  * Section `\ref{Sec:BF}`, Eqs. `\eqref{eq:BF_decompo}`–`\eqref{roots_BF}` (L224–L336).
  * Section 5.2–5.3, Eqs. `\eqref{beta1_2}` and `\eqref{eq:DD_order2}` (L772–L832).

## Formalization Notes

* In `\eqref{roots_BF}` (L266 and L322), the discriminant of $\boldsymbol{M}(\tilde\kappa,
  \tilde\Omega)$ (L241) omits the tilde on the moving-frame angular frequency $\tilde\Omega =
  \Omega - v_m \tilde\kappa$ (`\eqref{link_frequency_MF_FF}`, L246); verified by the exact
  homogeneous-medium dispersion root `det_floquetMatrixModel1_homogeneous_eq_zero`.
* In `\eqref{beta1_2}` (L775), both numerators print `(-1+\varphi^2)` in place of
  `(-1+\varphi)^2 = (1-\varphi)^2` (since `\eqref{def_betas}`, L758, has $\beta_1 =
  \langle P^2 \rangle > 0$ whereas $-1 + \varphi^2 < 0$ for $\varphi \in (0, 1)$).
* At $v_m = 0$, because Rows 1–2 of `\eqref{eq:Matrix_M}` (L254–L255, L312–L313) multiply
  Columns 1–2 by $\mathrm{e}^{-\mathrm{i}\tilde\kappa h}$, reversing $\kappa \mapsto -\kappa$
  multiplies $\det \boldsymbol{M}$ by the non-vanishing unit-modulus factor
  $\mathrm{e}^{2\mathrm{i}\kappa h}$ (`det_floquetMatrixModel1_zero_vm_neg_kappa`), so the
  normalized determinant $\mathrm{e}^{\mathrm{i}\kappa h}\det \boldsymbol{M}$ and dispersion
  zero locus $\det \boldsymbol{M} = 0$ are strictly symmetric under $\kappa \mapsto -\kappa$.
-/

public section

namespace Papers.arxiv_2407_08456

open Filter MeasureTheory Set Topology intervalIntegral

/-! ### 1. Moving-Frame Bloch Decomposition and Frequency Link -/

section MovingFrameBloch

/-- Real moving-frame Bloch phase identity (`\eqref{link_frequency_MF_FF}`, L243–L247):
$\kappa X - \Omega \tau = \kappa (X - v_m \tau) - (\Omega - v_m \kappa) \tau$. -/
theorem bloch_phase_moving_frame (kappa omega vm X tau : ℝ) :
    kappa * X - omega * tau = kappa * (X - vm * tau) - (omega - vm * kappa) * tau := by
  ring

/-- Moving-frame angular frequency $\tilde\Omega = \Omega - v_m \kappa$
(`\eqref{link_frequency_MF_FF}`, L246). -/
def movingFrameOmega (vm kappa : ℝ) (omega : ℂ) : ℂ :=
  omega - vm * kappa

theorem movingFrameOmega_def (vm kappa : ℝ) (omega : ℂ) :
    movingFrameOmega vm kappa omega = omega - vm * kappa := by
  unfold movingFrameOmega; rfl

/-- Complex-frequency moving-frame Bloch phase identity (`\eqref{link_frequency_MF_FF}`). -/
theorem bloch_phase_moving_frame_complex (kappa vm X tau : ℝ) (omega : ℂ) :
    (kappa : ℂ) * X - omega * tau =
      (kappa : ℂ) * (X - vm * tau) - movingFrameOmega vm kappa omega * tau := by
  rw [movingFrameOmega_def]; ring

@[simp]
theorem movingFrameOmega_zero_vm (kappa : ℝ) (omega : ℂ) :
    movingFrameOmega 0 kappa omega = omega := by
  simp [movingFrameOmega_def]

/-- Fixed-frame angular frequency $\Omega = \tilde\Omega + v_m \tilde\kappa$
(`\eqref{link_frequency_MF_FF}`, L246). -/
def fixedFrameOmega (vm kappaTilde : ℝ) (omegaTilde : ℂ) : ℂ :=
  omegaTilde + vm * kappaTilde

theorem fixedFrameOmega_def (vm kappaTilde : ℝ) (omegaTilde : ℂ) :
    fixedFrameOmega vm kappaTilde omegaTilde = omegaTilde + vm * kappaTilde := by
  unfold fixedFrameOmega; rfl

@[simp]
theorem fixedFrameOmega_movingFrameOmega (vm kappa : ℝ) (omega : ℂ) :
    fixedFrameOmega vm kappa (movingFrameOmega vm kappa omega) = omega := by
  rw [fixedFrameOmega_def, movingFrameOmega_def]; ring

@[simp]
theorem movingFrameOmega_fixedFrameOmega (vm kappaTilde : ℝ) (omegaTilde : ℂ) :
    movingFrameOmega vm kappaTilde (fixedFrameOmega vm kappaTilde omegaTilde) = omegaTilde := by
  rw [movingFrameOmega_def, fixedFrameOmega_def]; ring

/-- Spatial Floquet-Bloch mode $u_h(\xi) = \mathrm{e}^{-\mathrm{i}\tilde\kappa\xi}\Phi(\xi)$
(`\eqref{eq:BF_decompo}`, L228). -/
noncomputable def blochProfile (kappaTilde : ℝ) (Φ : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * kappaTilde * ξ) * Φ ξ

theorem blochProfile_def (kappaTilde : ℝ) (Φ : ℝ → ℂ) (ξ : ℝ) :
    blochProfile kappaTilde Φ ξ = Complex.exp (-Complex.I * kappaTilde * ξ) * Φ ξ := by
  unfold blochProfile; rfl

/-- Floquet-Bloch quasi-periodicity condition $u_h(\xi + h) =
\mathrm{e}^{-\mathrm{i}\tilde\kappa h} u_h(\xi)$ (`\eqref{eq:BF_cond}`, L236). -/
theorem blochProfile_add_period {Φ : ℝ → ℂ} {h : ℝ} (hΦ : Function.Periodic Φ h)
    (kappaTilde ξ : ℝ) :
    blochProfile kappaTilde Φ (ξ + h) =
      Complex.exp (-Complex.I * kappaTilde * h) * blochProfile kappaTilde Φ ξ := by
  rw [blochProfile_def, blochProfile_def, hΦ ξ]
  push_cast
  rw [show -Complex.I * ↑kappaTilde * (↑ξ + ↑h) =
      -Complex.I * ↑kappaTilde * ↑h + -Complex.I * ↑kappaTilde * ↑ξ by ring, Complex.exp_add]
  ring

/-- Derivative Floquet-Bloch quasi-periodicity condition
$u_h'(\xi + h) = \mathrm{e}^{-\mathrm{i}\tilde\kappa h} u_h'(\xi)$ (`\eqref{eq:BF_cond}`, L237). -/
theorem blochProfile_deriv_add_period {Φ : ℝ → ℂ} {h : ℝ} (hΦ : Function.Periodic Φ h)
    (kappaTilde ξ : ℝ) :
    deriv (blochProfile kappaTilde Φ) (ξ + h) =
      Complex.exp (-Complex.I * kappaTilde * h) * deriv (blochProfile kappaTilde Φ) ξ := by
  have hcomp : (fun z : ℝ ↦ blochProfile kappaTilde Φ (z + h)) =
      fun z : ℝ ↦ Complex.exp (-Complex.I * kappaTilde * h) * blochProfile kappaTilde Φ z :=
    funext (blochProfile_add_period hΦ kappaTilde)
  calc deriv (blochProfile kappaTilde Φ) (ξ + h)
      = deriv (fun z : ℝ ↦ blochProfile kappaTilde Φ (z + h)) ξ :=
        (deriv_comp_add_const (blochProfile kappaTilde Φ) h ξ).symm
    _ = deriv (fun z : ℝ ↦
          Complex.exp (-Complex.I * kappaTilde * h) * blochProfile kappaTilde Φ z) ξ := by
        rw [hcomp]
    _ = Complex.exp (-Complex.I * kappaTilde * h) * deriv (blochProfile kappaTilde Φ) ξ :=
        deriv_const_mul_field (Complex.exp (-Complex.I * kappaTilde * h))

/-- Right-derivative Floquet-Bloch quasi-periodicity condition
$u_h'((\xi + h)^+) = \mathrm{e}^{-\mathrm{i}\tilde\kappa h} u_h'(\xi^+)$ (`\eqref{eq:BF_cond}`,
L237: $u_h'(h^+) = \mathrm{e}^{-\mathrm{i}\tilde\kappa h} u_h'(0^+)$ at $\xi = 0$). -/
theorem blochProfile_derivWithin_Ioi_add_period {Φ : ℝ → ℂ} {h : ℝ}
    (hΦ : Function.Periodic Φ h) (kappaTilde ξ : ℝ) :
    derivWithin (blochProfile kappaTilde Φ) (Ioi (ξ + h)) (ξ + h) =
      Complex.exp (-Complex.I * kappaTilde * h) *
        derivWithin (blochProfile kappaTilde Φ) (Ioi ξ) ξ := by
  open scoped Pointwise in
  have himg : h +ᵥ Ioi ξ = Ioi (ξ + h) := by
    ext z; simp only [Set.mem_vadd_set, mem_Ioi, vadd_eq_add]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ by linarith, fun hz ↦ ⟨z - h, by linarith, by ring⟩⟩
  open scoped Pointwise in
  have hcomp : (fun z : ℝ ↦ blochProfile kappaTilde Φ (z + h)) =
      fun z : ℝ ↦ Complex.exp (-Complex.I * kappaTilde * h) * blochProfile kappaTilde Φ z :=
    funext (blochProfile_add_period hΦ kappaTilde)
  open scoped Pointwise in
  calc derivWithin (blochProfile kappaTilde Φ) (Ioi (ξ + h)) (ξ + h)
      = derivWithin (blochProfile kappaTilde Φ) (h +ᵥ Ioi ξ) (ξ + h) := by rw [himg]
    _ = derivWithin (fun z : ℝ ↦ blochProfile kappaTilde Φ (z + h)) (Ioi ξ) ξ :=
        (derivWithin_comp_add_const (f := blochProfile kappaTilde Φ) (a := h)
          (s := Ioi ξ) (x := ξ)).symm
    _ = derivWithin (fun z : ℝ ↦
          Complex.exp (-Complex.I * kappaTilde * h) * blochProfile kappaTilde Φ z) (Ioi ξ) ξ := by
        rw [hcomp]
    _ = Complex.exp (-Complex.I * kappaTilde * h) *
          derivWithin (blochProfile kappaTilde Φ) (Ioi ξ) ξ :=
        derivWithin_const_mul_field (Complex.exp (-Complex.I * kappaTilde * h))

/-- Moving-frame Model 2 PDE equivalence (`\eqref{dim_1D_eq_adv}`, L201 & L307). -/
theorem movingFrame_model2_pde_equiv {cBar rhoBar rho0Bar vm dξ dτ fluxDeriv fTilde : ℝ} :
    (cBar * rhoBar * (dτ - vm * dξ) + cBar * (rhoBar - rho0Bar) * vm * dξ =
        fluxDeriv + fTilde) ↔
      (cBar * rhoBar * dτ - cBar * rho0Bar * vm * dξ = fluxDeriv + fTilde) := by
  constructor <;> intro h <;> linarith

end MovingFrameBloch

/-! ### 2. Bilayer Laminate Profile and Closed-Form Cell Integrals -/

section BilayerLaminate

/-- $1$-periodic bilayer laminate function equal to $a$ on $[0, \varphi)$ and $b$ on
$[\varphi, 1)$, extended $1$-periodically via `Int.fract y` (Section 3.1, L242). -/
noncomputable def bilayerStep (a b phi y : ℝ) : ℝ :=
  if Int.fract y < phi then a else b

theorem bilayerStep_def (a b phi y : ℝ) :
    bilayerStep a b phi y = if Int.fract y < phi then a else b := by
  unfold bilayerStep; rfl

@[simp]
theorem bilayerStep_same (a phi y : ℝ) : bilayerStep a a phi y = a := by
  rw [bilayerStep_def, ite_self]

theorem bilayerStep_of_mem_Ico_left {a b phi y : ℝ} (hphi1 : phi ≤ 1) (hy : y ∈ Ico (0 : ℝ) phi) :
    bilayerStep a b phi y = a := by
  rw [bilayerStep_def, Int.fract_eq_self.mpr ⟨hy.1, hy.2.trans_le hphi1⟩,
    ite_eq_left_iff.mpr fun h ↦ absurd hy.2 h]

theorem bilayerStep_of_mem_Ico_right {a b phi y : ℝ} (hphi0 : 0 ≤ phi) (hy : y ∈ Ico phi 1) :
    bilayerStep a b phi y = b := by
  rw [bilayerStep_def, Int.fract_eq_self.mpr ⟨hphi0.trans hy.1, hy.2⟩,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy.1)]

theorem bilayerStep_inv (a b phi y : ℝ) :
    (bilayerStep a b phi y)⁻¹ = bilayerStep a⁻¹ b⁻¹ phi y := by
  rw [bilayerStep_def, bilayerStep_def]; split_ifs <;> rfl

/-- `bilayerStep a b phi` is $1$-periodic for all parameters. -/
theorem bilayerStep_periodic (a b phi : ℝ) :
    Function.Periodic (bilayerStep a b phi) 1 := fun y ↦ by
  rw [bilayerStep_def, bilayerStep_def, Int.fract_add_one]

/-- `bilayerStep a b phi` belongs to `IsPiecewiseReg {phi}`. -/
theorem bilayerStep_isPiecewiseReg (a b phi : ℝ) :
    IsPiecewiseReg {phi} (bilayerStep a b phi) := by
  have hbnd : ∀ y, |bilayerStep a b phi y| ≤ max |a| |b| := fun y ↦ by
    rw [bilayerStep_def]; split_ifs
    · exact le_max_left |a| |b|
    · exact le_max_right |a| |b|
  have hcont : ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ ({phi} : Finset ℝ) →
      ContinuousAt (bilayerStep a b phi) y := by
    intro y hy hyB
    rcases lt_or_gt_of_ne (by simpa using hyB : y ≠ phi) with hlt | hgt
    · have heq : bilayerStep a b phi =ᶠ[𝓝 y] fun _ ↦ a := by
        filter_upwards [Ioo_mem_nhds hy.1 (lt_min hlt hy.2)] with z hz
        rw [bilayerStep_def, Int.fract_eq_self.mpr ⟨hz.1.le, hz.2.trans_le (min_le_right _ _)⟩]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (hz.2.trans_le (min_le_left _ _)) h
      exact continuousAt_const.congr heq.symm
    · have heq : bilayerStep a b phi =ᶠ[𝓝 y] fun _ ↦ b := by
        filter_upwards [Ioo_mem_nhds (max_lt hy.1 hgt) hy.2] with z hz
        rw [bilayerStep_def, Int.fract_eq_self.mpr ⟨(le_max_left 0 phi).trans hz.1.le, hz.2⟩]
        exact ite_eq_right_iff.mpr fun h ↦
          absurd h (not_lt.mpr ((le_max_right 0 phi).trans hz.1.le))
      exact continuousAt_const.congr heq.symm
  have hint : IntervalIntegrable (bilayerStep a b phi) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    set g : ℝ → ℝ := fun z ↦ if z < phi then a else b
    have hg_meas : Measurable g :=
      Measurable.ite measurableSet_Iio measurable_const measurable_const
    have hae_eq : g =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] bilayerStep a b phi := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae ((Set.countable_singleton (1 : ℝ)).ae_notMem volume)] with z hz hz1
      simp only [g, bilayerStep_def, Int.fract_eq_self.mpr ⟨hz.1.le, lt_of_le_of_ne hz.2 hz1⟩]
    exact (integrableOn_const (hs := measure_Ioc_lt_top.ne) :
      IntegrableOn (fun _ : ℝ ↦ max |a| |b|) (Ioc 0 1) volume).mono'
      (hg_meas.aestronglyMeasurable.congr hae_eq)
      (Filter.Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hbnd z)
  exact isPiecewiseReg_iff.mpr ⟨bilayerStep_periodic a b phi, hint, hcont, ⟨max |a| |b|, hbnd⟩⟩

/-- For strictly positive phase values $a, b > 0$, `bilayerStep a b phi` is a positive laminate. -/
theorem bilayerStep_isPositiveLaminate {a b phi : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsPositiveLaminate {phi} (bilayerStep a b phi) := by
  refine isPositiveLaminate_iff.mpr ⟨bilayerStep_isPiecewiseReg a b phi, min a b, lt_min ha hb, ?_⟩
  intro y; rw [bilayerStep_def]; split_ifs
  · exact min_le_left a b
  · exact min_le_right a b

private lemma unitMean_split_Ioo {f g₁ g₂ : ℝ → ℝ} {phi : ℝ}
    (hf : IsPiecewiseReg {phi} f) (hphi0 : 0 ≤ phi) (hphi1 : phi ≤ 1)
    (h₁ : EqOn f g₁ (Ioo 0 phi)) (h₂ : EqOn f g₂ (Ioo phi 1)) :
    unitMean f = (∫ y in (0 : ℝ)..phi, g₁ y) + ∫ y in phi..1, g₂ y := by
  rw [unitMean_def, ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable_any 0 phi) (hf.intervalIntegrable_any phi 1)]
  congr 1
  · rw [intervalIntegral.integral_of_le hphi0, intervalIntegral.integral_of_le hphi0,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo h₁
  · rw [intervalIntegral.integral_of_le hphi1, intervalIntegral.integral_of_le hphi1,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo h₂

/-- Unit-cell average of a bilayer step function:
$\langle g \rangle = \varphi a + (1 - \varphi) b$. -/
theorem unitMean_bilayerStep (a b : ℝ) {phi : ℝ} (hphi0 : 0 ≤ phi) (hphi1 : phi ≤ 1) :
    unitMean (bilayerStep a b phi) = phi * a + (1 - phi) * b := by
  rw [unitMean_split_Ioo (bilayerStep_isPiecewiseReg a b phi) hphi0 hphi1
    (fun y hy ↦ bilayerStep_of_mem_Ico_left hphi1 ⟨hy.1.le, hy.2⟩)
    (fun y hy ↦ bilayerStep_of_mem_Ico_right hphi0 ⟨hy.1.le, hy.2⟩)]
  simp

/-- Harmonic mean effective conductivity $\sigma_0$ of a bilayer laminate
(`\eqref{eq:sigma0_rho1}`). -/
theorem sigma0_bilayerStep (sigmaA sigmaB : ℝ) {phi : ℝ} (hphi0 : 0 ≤ phi) (hphi1 : phi ≤ 1) :
    sigma0 (bilayerStep sigmaA sigmaB phi) = (phi * sigmaA⁻¹ + (1 - phi) * sigmaB⁻¹)⁻¹ := by
  rw [sigma0_def, show (fun y ↦ (bilayerStep sigmaA sigmaB phi y)⁻¹) =
    bilayerStep sigmaA⁻¹ sigmaB⁻¹ phi from funext (bilayerStep_inv sigmaA sigmaB phi),
    unitMean_bilayerStep sigmaA⁻¹ sigmaB⁻¹ hphi0 hphi1]

/-- Rationalized form $\sigma_0 = \frac{\sigma_A \sigma_B}{\sigma_A(1 - \varphi) + \sigma_B\varphi}$
for positive phase conductivities. -/
theorem sigma0_bilayerStep_eq_div {sigmaA sigmaB phi : ℝ} (ha : 0 < sigmaA) (hb : 0 < sigmaB)
    (hphi0 : 0 ≤ phi) (hphi1 : phi ≤ 1) :
    sigma0 (bilayerStep sigmaA sigmaB phi) =
      sigmaA * sigmaB / (sigmaA * (1 - phi) + sigmaB * phi) := by
  rw [sigma0_bilayerStep sigmaA sigmaB hphi0 hphi1]
  have ha0 : sigmaA ≠ 0 := ha.ne'
  have hb0 : sigmaB ≠ 0 := hb.ne'
  field_simp
  ring

/-- Dimensional $h$-periodic bilayer material profile equal to $g_A$ on $[0, \varphi h)$ and
$g_B$ on $[\varphi h, h)$ (`\eqref{eq:bilayer_param}`, L242). -/
noncomputable def bilayerDim (gA gB phi h xi : ℝ) : ℝ :=
  bilayerStep gA gB phi (xi / h)

theorem bilayerDim_def (gA gB phi h xi : ℝ) :
    bilayerDim gA gB phi h xi = bilayerStep gA gB phi (xi / h) := by
  unfold bilayerDim; rfl

/-- `bilayerDim gA gB phi h` is $h$-periodic for $h \neq 0$. -/
theorem bilayerDim_periodic (gA gB phi : ℝ) {h : ℝ} (hh : h ≠ 0) :
    Function.Periodic (bilayerDim gA gB phi h) h := fun xi ↦ by
  rw [bilayerDim_def, bilayerDim_def, show (xi + h) / h = xi / h + 1 by field_simp,
    bilayerStep_periodic gA gB phi (xi / h)]

/-- Unit-cell conductivity rescaling of `bilayerDim` equals `bilayerStep` with phase values
scaled by $\sigma^\star$. -/
theorem DiffusionScaling.sigmaUnit_bilayerDim (p : DiffusionScaling) (gA gB phi : ℝ) :
    p.sigmaUnit (bilayerDim gA gB phi p.h) =
      bilayerStep (gA / p.sigmaStar) (gB / p.sigmaStar) phi := by
  ext y
  rw [p.sigmaUnit_def, bilayerDim_def, mul_div_cancel_left₀ y p.hh.ne',
    bilayerStep_def, bilayerStep_def]
  split_ifs <;> rfl

/-- Unit-cell capacity rescaling of `bilayerDim` equals `bilayerStep` with phase values
scaled by $\gamma^\star$. -/
theorem DiffusionScaling.gammaUnit_bilayerDim (p : DiffusionScaling) (gA gB phi : ℝ) :
    p.gammaUnit (bilayerDim gA gB phi p.h) =
      bilayerStep (gA / p.gammaStar) (gB / p.gammaStar) phi := by
  ext y
  rw [p.gammaUnit_def, bilayerDim_def, mul_div_cancel_left₀ y p.hh.ne',
    bilayerStep_def, bilayerStep_def]
  split_ifs <;> rfl

theorem cellMean_bilayerDim {h phi : ℝ} (hh : 0 < h) (hphi0 : 0 ≤ phi) (hphi1 : phi ≤ 1)
    (gA gB : ℝ) :
    cellMean h (bilayerDim gA gB phi h) = phi * gA + (1 - phi) * gB := by
  have hcomp : (fun y ↦ bilayerDim gA gB phi h (h * y)) = bilayerStep gA gB phi := by
    ext y; rw [bilayerDim_def, mul_div_cancel_left₀ y hh.ne']
  rw [cellMean_eq_unitMean_comp_mul hh, hcomp, unitMean_bilayerStep gA gB hphi0 hphi1]

theorem cellMean_inv_bilayerDim {h phi : ℝ} (hh : 0 < h) (hphi0 : 0 ≤ phi) (hphi1 : phi ≤ 1)
    (gA gB : ℝ) :
    cellMean h (fun xi ↦ (bilayerDim gA gB phi h xi)⁻¹) = phi * gA⁻¹ + (1 - phi) * gB⁻¹ := by
  have heq : (fun xi ↦ (bilayerDim gA gB phi h xi)⁻¹) = bilayerDim gA⁻¹ gB⁻¹ phi h := by
    ext xi; rw [bilayerDim_def, bilayerDim_def, bilayerStep_inv]
  rw [heq, cellMean_bilayerDim hh hphi0 hphi1]

theorem cellMean_div_bilayerDim {h phi : ℝ} (hh : 0 < h) (hphi0 : 0 ≤ phi) (hphi1 : phi ≤ 1)
    (numA numB denA denB : ℝ) :
    cellMean h (fun xi ↦ bilayerDim numA numB phi h xi / bilayerDim denA denB phi h xi) =
      phi * (numA / denA) + (1 - phi) * (numB / denB) := by
  have heq : (fun xi ↦ bilayerDim numA numB phi h xi / bilayerDim denA denB phi h xi) =
      bilayerDim (numA / denA) (numB / denB) phi h := by
    ext xi; simp only [bilayerDim_def, bilayerStep_def]; split_ifs <;> rfl
  rw [heq, cellMean_bilayerDim hh hphi0 hphi1]

private lemma continuous_comp_fract {g : ℝ → ℝ} (hg : Continuous g) (h01 : g 0 = g 1) :
    Continuous (fun y : ℝ ↦ g (Int.fract y)) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  by_cases hf0 : Int.fract y₀ = 0
  · set n : ℤ := ⌊y₀⌋
    have hy₀ : y₀ = (n : ℝ) := by
      have h := Int.floor_add_fract y₀; rw [hf0, add_zero] at h; exact h.symm
    rw [hy₀, continuousAt_iff_continuous_left_right]
    refine ⟨?_, ?_⟩
    · have heq : (fun y : ℝ ↦ g (Int.fract y)) =ᶠ[𝓝[≤] (n : ℝ)] fun y ↦ g (y - n + 1) := by
        filter_upwards [Ioc_mem_nhdsLE (by linarith : (n : ℝ) - 1 < n)] with y hy
        rcases eq_or_lt_of_le hy.2 with rfl | hlt
        · simp [Int.fract_intCast, h01]
        · have hfr : Int.fract y = y - n + 1 := by
            conv_lhs => rw [show y = (y - n + 1) + (n - 1 : ℤ) by push_cast; ring]
            rw [Int.fract_add_intCast]
            exact Int.fract_eq_self.mpr ⟨by linarith [hy.1], by linarith⟩
          rw [hfr]
      exact ((hg.comp ((continuous_id.sub continuous_const).add continuous_const)).continuousAt
        |>.continuousWithinAt).congr_of_eventuallyEq heq (by simp [Int.fract_intCast, h01])
    · have heq : (fun y : ℝ ↦ g (Int.fract y)) =ᶠ[𝓝[≥] (n : ℝ)] fun y ↦ g (y - n) := by
        filter_upwards [Ico_mem_nhdsGE (by linarith : (n : ℝ) < n + 1)] with y hy
        have hfr : Int.fract y = y - n := by
          conv_lhs => rw [show y = (y - n) + n by ring]
          rw [Int.fract_add_intCast]
          exact Int.fract_eq_self.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        rw [hfr]
      exact ((hg.comp (continuous_id.sub continuous_const)).continuousAt
        |>.continuousWithinAt).congr_of_eventuallyEq heq (by simp [Int.fract_intCast])
  · have hpos : 0 < Int.fract y₀ := lt_of_le_of_ne (Int.fract_nonneg y₀) (Ne.symm hf0)
    have hlt1 : Int.fract y₀ < 1 := Int.fract_lt_one y₀
    set n : ℤ := ⌊y₀⌋
    have hy₀ : y₀ = (n : ℝ) + Int.fract y₀ := (Int.floor_add_fract y₀).symm
    have heq : (fun y : ℝ ↦ g (Int.fract y)) =ᶠ[𝓝 y₀] fun y ↦ g (y - n) := by
      filter_upwards [Ioo_mem_nhds (by linarith : (n : ℝ) < y₀) (by linarith : y₀ < n + 1)]
        with y hy
      have hfr : Int.fract y = y - n := by
        conv_lhs => rw [show y = (y - n) + n by ring]
        rw [Int.fract_add_intCast]
        exact Int.fract_eq_self.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [hfr]
    exact ((hg.comp (continuous_id.sub continuous_const)).continuousAt).congr heq.symm

/-- Closed-form $1$-periodic bilayer leading-order cell corrector $P(y)$ (`\eqref{eq:P_rho1}`). -/
noncomputable def bilayerCellP (sigmaA sigmaB phi y : ℝ) : ℝ :=
  let D := sigmaA * (1 - phi) + sigmaB * phi
  let t := Int.fract y
  if t < phi then
    (sigmaA - sigmaB) * (1 - phi) * (phi / 2 - t) / D
  else
    (sigmaA - sigmaB) * phi * (t - (1 + phi) / 2) / D

theorem bilayerCellP_def (sigmaA sigmaB phi y : ℝ) :
    bilayerCellP sigmaA sigmaB phi y =
      if Int.fract y < phi then
        (sigmaA - sigmaB) * (1 - phi) * (phi / 2 - Int.fract y) /
          (sigmaA * (1 - phi) + sigmaB * phi)
      else
        (sigmaA - sigmaB) * phi * (Int.fract y - (1 + phi) / 2) /
          (sigmaA * (1 - phi) + sigmaB * phi) := by
  unfold bilayerCellP; rfl

/-- Closed-form piecewise-constant derivative $P'(y)$ of `bilayerCellP`. -/
noncomputable def bilayerCellPDeriv (sigmaA sigmaB phi y : ℝ) : ℝ :=
  bilayerStep
    (-(sigmaA - sigmaB) * (1 - phi) / (sigmaA * (1 - phi) + sigmaB * phi))
    ((sigmaA - sigmaB) * phi / (sigmaA * (1 - phi) + sigmaB * phi))
    phi y

theorem bilayerCellPDeriv_def (sigmaA sigmaB phi y : ℝ) :
    bilayerCellPDeriv sigmaA sigmaB phi y =
      bilayerStep
        (-(sigmaA - sigmaB) * (1 - phi) / (sigmaA * (1 - phi) + sigmaB * phi))
        ((sigmaA - sigmaB) * phi / (sigmaA * (1 - phi) + sigmaB * phi))
        phi y := by
  unfold bilayerCellPDeriv; rfl

private lemma bilayerCellP_of_mem_Ioo_left {sigmaA sigmaB phi y : ℝ} (hphi1 : phi ≤ 1)
    (hy : y ∈ Ioo (0 : ℝ) phi) :
    bilayerCellP sigmaA sigmaB phi y =
      (sigmaA - sigmaB) * (1 - phi) * (phi / 2 - y) /
        (sigmaA * (1 - phi) + sigmaB * phi) := by
  rw [bilayerCellP_def, Int.fract_eq_self.mpr ⟨hy.1.le, hy.2.trans_le hphi1⟩,
    ite_eq_left_iff.mpr fun h ↦ absurd hy.2 h]

private lemma bilayerCellP_of_mem_Ioo_right {sigmaA sigmaB phi y : ℝ} (hphi0 : 0 ≤ phi)
    (hy : y ∈ Ioo phi 1) :
    bilayerCellP sigmaA sigmaB phi y =
      (sigmaA - sigmaB) * phi * (y - (1 + phi) / 2) /
        (sigmaA * (1 - phi) + sigmaB * phi) := by
  rw [bilayerCellP_def, Int.fract_eq_self.mpr ⟨hphi0.trans hy.1.le, hy.2⟩,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy.1.le)]

private lemma bilayerCellP_continuous (sigmaA sigmaB : ℝ) {phi : ℝ} (hphi0 : 0 ≤ phi)
    (hphi1 : phi ≤ 1) : Continuous (bilayerCellP sigmaA sigmaB phi) := by
  set D : ℝ := sigmaA * (1 - phi) + sigmaB * phi
  set g : ℝ → ℝ := fun t ↦
    ((sigmaA - sigmaB) / D) * (phi * (1 - phi) / 2 - (1 - phi) * t + max 0 (t - phi))
  have hg_eq : bilayerCellP sigmaA sigmaB phi = fun y ↦ g (Int.fract y) := funext fun y ↦ by
    rw [bilayerCellP_def]; simp only [g, D]
    split_ifs with hlt
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; ring
  have hg_cont : Continuous g :=
    continuous_const.mul (((continuous_const.sub (continuous_const.mul continuous_id)).add
      (continuous_const.max (continuous_id.sub continuous_const))))
  have hg01 : g 0 = g 1 := by
    simp only [g, max_eq_left (by linarith : (0 : ℝ) - phi ≤ 0),
      max_eq_right (by linarith : 0 ≤ (1 : ℝ) - phi)]
    ring
  rw [hg_eq]
  exact continuous_comp_fract hg_cont hg01

private lemma integral_sub_midpoint (a b : ℝ) :
    ∫ y in a..b, (y - (a + b) / 2) = 0 := by
  have hd : ∀ y ∈ uIcc a b, HasDerivAt (fun z : ℝ ↦ (z - (a + b) / 2) ^ 2 / 2)
      (y - (a + b) / 2) y := fun y _ ↦ by
    convert (((hasDerivAt_id' y).sub_const ((a + b) / 2)).pow 2).div_const 2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.sub continuous_const).intervalIntegrable a b)]
  ring

private lemma integral_sq_sub_midpoint (a b : ℝ) :
    ∫ y in a..b, (y - (a + b) / 2) ^ 2 = (b - a) ^ 3 / 12 := by
  have hd : ∀ y ∈ uIcc a b, HasDerivAt (fun z : ℝ ↦ (z - (a + b) / 2) ^ 3 / 3)
      ((y - (a + b) / 2) ^ 2) y := fun y _ ↦ by
    convert (((hasDerivAt_id' y).sub_const ((a + b) / 2)).pow 3).div_const 3 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_id.sub continuous_const).pow 2).intervalIntegrable a b)]
  ring

/-- `bilayerCellP` and `bilayerCellPDeriv` solve the leading-order cell problem `IsCellP` for
`bilayerStep sigmaA sigmaB phi`. -/
theorem bilayerCellP_isCellP {sigmaA sigmaB phi : ℝ} (ha : 0 < sigmaA) (hb : 0 < sigmaB)
    (hphi0 : 0 < phi) (hphi1 : phi < 1) :
    IsCellP {phi} (bilayerStep sigmaA sigmaB phi)
      (bilayerCellP sigmaA sigmaB phi) (bilayerCellPDeriv sigmaA sigmaB phi) := by
  set D : ℝ := sigmaA * (1 - phi) + sigmaB * phi
  have hD : 0 < D := add_pos (mul_pos ha (sub_pos.mpr hphi1)) (mul_pos hb hphi0)
  have hper : Function.Periodic (bilayerCellP sigmaA sigmaB phi) 1 := fun y ↦ by
    rw [bilayerCellP_def, bilayerCellP_def, Int.fract_add_one]
  have hcont := bilayerCellP_continuous sigmaA sigmaB hphi0.le hphi1.le
  have hderiv_reg : IsPiecewiseReg {phi} (bilayerCellPDeriv sigmaA sigmaB phi) := by
    rw [show bilayerCellPDeriv sigmaA sigmaB phi = _ from funext
      (bilayerCellPDeriv_def sigmaA sigmaB phi)]
    exact bilayerStep_isPiecewiseReg _ _ phi
  have hderiv : ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ ({phi} : Finset ℝ) →
      HasDerivAt (bilayerCellP sigmaA sigmaB phi) (bilayerCellPDeriv sigmaA sigmaB phi y) y := by
    intro y hy hyB
    rcases lt_or_gt_of_ne (by simpa using hyB : y ≠ phi) with hlt | hgt
    · have heq : bilayerCellP sigmaA sigmaB phi =ᶠ[𝓝 y]
          fun z ↦ (sigmaA - sigmaB) * (1 - phi) * (phi / 2 - z) / D := by
        filter_upwards [Ioo_mem_nhds hy.1 hlt] with z hz
        exact bilayerCellP_of_mem_Ioo_left hphi1.le hz
      have hd : HasDerivAt (fun z ↦ (sigmaA - sigmaB) * (1 - phi) * (phi / 2 - z) / D)
          (-(sigmaA - sigmaB) * (1 - phi) / D) y := by
        convert (((hasDerivAt_const y (phi / 2)).sub (hasDerivAt_id' y)).const_mul
          ((sigmaA - sigmaB) * (1 - phi))).div_const D using 1
        ring
      rw [bilayerCellPDeriv_def, bilayerStep_of_mem_Ico_left hphi1.le ⟨hy.1.le, hlt⟩]
      exact hd.congr_of_eventuallyEq heq
    · have heq : bilayerCellP sigmaA sigmaB phi =ᶠ[𝓝 y]
          fun z ↦ (sigmaA - sigmaB) * phi * (z - (1 + phi) / 2) / D := by
        filter_upwards [Ioo_mem_nhds hgt hy.2] with z hz
        exact bilayerCellP_of_mem_Ioo_right hphi0.le hz
      have hd : HasDerivAt (fun z ↦ (sigmaA - sigmaB) * phi * (z - (1 + phi) / 2) / D)
          ((sigmaA - sigmaB) * phi / D) y := by
        convert (((hasDerivAt_id' y).sub_const ((1 + phi) / 2)).const_mul
          ((sigmaA - sigmaB) * phi)).div_const D using 1
        ring
      rw [bilayerCellPDeriv_def, bilayerStep_of_mem_Ico_right hphi0.le ⟨hgt.le, hy.2⟩]
      exact hd.congr_of_eventuallyEq heq
  have hc1 : IsPiecewiseC1Periodic {phi} (bilayerCellP sigmaA sigmaB phi)
      (bilayerCellPDeriv sigmaA sigmaB phi) :=
    isPiecewiseC1Periodic_iff.mpr ⟨hper, hcont, hderiv_reg, hderiv⟩
  have hmean : unitMean (bilayerCellP sigmaA sigmaB phi) = 0 := by
    rw [unitMean_split_Ioo hc1.toIsPiecewiseReg hphi0.le hphi1.le
      (g₁ := fun y ↦ -((sigmaA - sigmaB) * (1 - phi) / D) * (y - (0 + phi) / 2))
      (g₂ := fun y ↦ ((sigmaA - sigmaB) * phi / D) * (y - (phi + 1) / 2))
      (fun y hy ↦ by dsimp only; rw [bilayerCellP_of_mem_Ioo_left hphi1.le hy]; ring)
      (fun y hy ↦ by dsimp only; rw [bilayerCellP_of_mem_Ioo_right hphi0.le hy]; ring),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sub_midpoint, integral_sub_midpoint, mul_zero, mul_zero, add_zero]
  have hflux_eq : (fun y ↦ bilayerStep sigmaA sigmaB phi y *
      bilayerCellPDeriv sigmaA sigmaB phi y + bilayerStep sigmaA sigmaB phi y) =
      fun _ ↦ sigmaA * sigmaB / D := by
    ext y; rw [bilayerCellPDeriv_def, bilayerStep_def, bilayerStep_def]
    have hD0 : D ≠ 0 := hD.ne'
    split_ifs <;> (dsimp only [D] at hD0 ⊢; field_simp; ring)
  have hflux : IsPiecewiseC1Periodic {phi}
      (fun y ↦ bilayerStep sigmaA sigmaB phi y *
        bilayerCellPDeriv sigmaA sigmaB phi y + bilayerStep sigmaA sigmaB phi y)
      (fun _ ↦ 0) := by
    rw [hflux_eq]; exact isPiecewiseC1Periodic_const {phi} (sigmaA * sigmaB / D)
  exact isCellP_iff.mpr (isCellSol_iff.mpr ⟨hc1, hmean, hflux⟩)

/-- Uniqueness identification: any solution $P$ of `IsCellP` for `bilayerStep sigmaA sigmaB phi`
equals `bilayerCellP sigmaA sigmaB phi` everywhere on $\mathbb{R}$. -/
theorem IsCellP.eq_bilayerCellP {sigmaA sigmaB phi : ℝ} {P P' : ℝ → ℝ}
    (ha : 0 < sigmaA) (hb : 0 < sigmaB) (hphi0 : 0 < phi) (hphi1 : phi < 1)
    (hP : IsCellP {phi} (bilayerStep sigmaA sigmaB phi) P P') (y : ℝ) :
    P y = bilayerCellP sigmaA sigmaB phi y :=
  ((isCellP_iff.mp hP).unique (bilayerStep_isPositiveLaminate ha hb)
    (isCellP_iff.mp (bilayerCellP_isCellP ha hb hphi0 hphi1))).1 y

/-- Orthogonality of `bilayerCellP` against any bilayer step function on the same interface
$\varphi$: $\langle g \cdot P \rangle = 0$. -/
theorem unitMean_bilayerStep_mul_bilayerCellP_eq_zero (a b sigmaA sigmaB : ℝ) {phi : ℝ}
    (hphi0 : 0 < phi) (hphi1 : phi < 1) :
    unitMean (fun y ↦ bilayerStep a b phi y * bilayerCellP sigmaA sigmaB phi y) = 0 := by
  set D : ℝ := sigmaA * (1 - phi) + sigmaB * phi
  have hP_reg : IsPiecewiseReg {phi} (bilayerCellP sigmaA sigmaB phi) :=
    isPiecewiseReg_of_continuous_periodic
      (fun y ↦ by rw [bilayerCellP_def, bilayerCellP_def, Int.fract_add_one])
      (bilayerCellP_continuous sigmaA sigmaB hphi0.le hphi1.le)
  rw [unitMean_split_Ioo ((bilayerStep_isPiecewiseReg a b phi).mul hP_reg) hphi0.le hphi1.le
    (g₁ := fun y ↦ (-a * (sigmaA - sigmaB) * (1 - phi) / D) * (y - (0 + phi) / 2))
    (g₂ := fun y ↦ (b * (sigmaA - sigmaB) * phi / D) * (y - (phi + 1) / 2))
    (fun y hy ↦ by
      dsimp only
      rw [bilayerStep_of_mem_Ico_left hphi1.le ⟨hy.1.le, hy.2⟩,
        bilayerCellP_of_mem_Ioo_left hphi1.le hy]
      ring)
    (fun y hy ↦ by
      dsimp only
      rw [bilayerStep_of_mem_Ico_right hphi0.le ⟨hy.1.le, hy.2⟩,
        bilayerCellP_of_mem_Ioo_right hphi0.le hy]
      ring),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sub_midpoint, integral_sub_midpoint, mul_zero, mul_zero, add_zero]

/-- Closed-form bilayer dispersive coefficient $\beta_1 = \langle P^2 \rangle$
(`\eqref{beta1_2}`, L775, with corrected `(1 - phi)^2` exponent). -/
theorem unitMean_bilayerCellP_sq {sigmaA sigmaB phi : ℝ} (ha : 0 < sigmaA) (hb : 0 < sigmaB)
    (hphi0 : 0 < phi) (hphi1 : phi < 1) :
    unitMean (fun y ↦ bilayerCellP sigmaA sigmaB phi y ^ 2) =
      (sigmaA - sigmaB) ^ 2 * (1 - phi) ^ 2 * phi ^ 2 /
        (12 * (sigmaA * (1 - phi) + sigmaB * phi) ^ 2) := by
  set D : ℝ := sigmaA * (1 - phi) + sigmaB * phi
  have hD : D ≠ 0 := (add_pos (mul_pos ha (sub_pos.mpr hphi1)) (mul_pos hb hphi0)).ne'
  have hP := (isCellP_iff.mp (bilayerCellP_isCellP ha hb hphi0 hphi1)).c1.toIsPiecewiseReg.sq
  rw [unitMean_split_Ioo hP hphi0.le hphi1.le
    (g₁ := fun y ↦ ((sigmaA - sigmaB) * (1 - phi) / D) ^ 2 * (y - (0 + phi) / 2) ^ 2)
    (g₂ := fun y ↦ ((sigmaA - sigmaB) * phi / D) ^ 2 * (y - (phi + 1) / 2) ^ 2)
    (fun y hy ↦ by dsimp only; rw [bilayerCellP_of_mem_Ioo_left hphi1.le hy]; ring)
    (fun y hy ↦ by dsimp only; rw [bilayerCellP_of_mem_Ioo_right hphi0.le hy]; ring),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sq_sub_midpoint, integral_sq_sub_midpoint, sub_zero]
  field_simp; ring

/-- Closed-form $\langle P^2 \rangle$ for any `IsCellP` solution on a bilayer laminate. -/
theorem IsCellP.unitMean_sq_bilayerStep {sigmaA sigmaB phi : ℝ} {P P' : ℝ → ℝ}
    (ha : 0 < sigmaA) (hb : 0 < sigmaB) (hphi0 : 0 < phi) (hphi1 : phi < 1)
    (hP : IsCellP {phi} (bilayerStep sigmaA sigmaB phi) P P') :
    unitMean (fun y ↦ P y ^ 2) =
      (sigmaA - sigmaB) ^ 2 * (1 - phi) ^ 2 * phi ^ 2 /
        (12 * (sigmaA * (1 - phi) + sigmaB * phi) ^ 2) := by
  rw [show (fun y ↦ P y ^ 2) = fun y ↦ bilayerCellP sigmaA sigmaB phi y ^ 2 from
    funext fun y ↦ by rw [hP.eq_bilayerCellP ha hb hphi0 hphi1 y]]
  exact unitMean_bilayerCellP_sq ha hb hphi0 hphi1

/-- Closed-form bilayer dissipative correction $\beta_2 = \langle P^2 / \bar\sigma \rangle$
(`\eqref{beta1_2}`, L775). -/
theorem unitMean_bilayerCellP_sq_mul_inv {sigmaA sigmaB phi : ℝ} (ha : 0 < sigmaA)
    (hb : 0 < sigmaB) (hphi0 : 0 < phi) (hphi1 : phi < 1) :
    unitMean (fun y ↦ bilayerCellP sigmaA sigmaB phi y ^ 2 *
        (bilayerStep sigmaA sigmaB phi y)⁻¹) =
      (sigmaA - sigmaB) ^ 2 * (1 - phi) ^ 2 * phi ^ 2 /
        (12 * sigmaA * sigmaB * (sigmaA * (1 - phi) + sigmaB * phi)) := by
  set D : ℝ := sigmaA * (1 - phi) + sigmaB * phi
  have hD : D ≠ 0 := (add_pos (mul_pos ha (sub_pos.mpr hphi1)) (mul_pos hb hphi0)).ne'
  have ha0 : sigmaA ≠ 0 := ha.ne'
  have hb0 : sigmaB ≠ 0 := hb.ne'
  have hP := (isCellP_iff.mp (bilayerCellP_isCellP ha hb hphi0 hphi1)).c1.toIsPiecewiseReg.sq.mul
    (IsPositiveLaminate.inv_reg (bilayerStep_isPositiveLaminate ha hb))
  rw [unitMean_split_Ioo hP hphi0.le hphi1.le
    (g₁ := fun y ↦ (sigmaA⁻¹ * ((sigmaA - sigmaB) * (1 - phi) / D) ^ 2) * (y - (0 + phi) / 2) ^ 2)
    (g₂ := fun y ↦ (sigmaB⁻¹ * ((sigmaA - sigmaB) * phi / D) ^ 2) * (y - (phi + 1) / 2) ^ 2)
    (fun y hy ↦ by
      dsimp only
      rw [bilayerStep_of_mem_Ico_left hphi1.le ⟨hy.1.le, hy.2⟩,
        bilayerCellP_of_mem_Ioo_left hphi1.le hy]
      ring)
    (fun y hy ↦ by
      dsimp only
      rw [bilayerStep_of_mem_Ico_right hphi0.le ⟨hy.1.le, hy.2⟩,
        bilayerCellP_of_mem_Ioo_right hphi0.le hy]
      ring),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sq_sub_midpoint, integral_sq_sub_midpoint, sub_zero]
  dsimp only [D] at hD ⊢
  field_simp; ring

/-- Closed-form $\langle P^2 / \sigma \rangle$ for any `IsCellP` solution on a bilayer laminate. -/
theorem IsCellP.unitMean_sq_mul_inv_bilayerStep {sigmaA sigmaB phi : ℝ} {P P' : ℝ → ℝ}
    (ha : 0 < sigmaA) (hb : 0 < sigmaB) (hphi0 : 0 < phi) (hphi1 : phi < 1)
    (hP : IsCellP {phi} (bilayerStep sigmaA sigmaB phi) P P') :
    unitMean (fun y ↦ P y ^ 2 * (bilayerStep sigmaA sigmaB phi y)⁻¹) =
      (sigmaA - sigmaB) ^ 2 * (1 - phi) ^ 2 * phi ^ 2 /
        (12 * sigmaA * sigmaB * (sigmaA * (1 - phi) + sigmaB * phi)) := by
  rw [show (fun y ↦ P y ^ 2 * (bilayerStep sigmaA sigmaB phi y)⁻¹) =
    fun y ↦ bilayerCellP sigmaA sigmaB phi y ^ 2 * (bilayerStep sigmaA sigmaB phi y)⁻¹ from
    funext fun y ↦ by rw [hP.eq_bilayerCellP ha hb hphi0 hphi1 y]]
  exact unitMean_bilayerCellP_sq_mul_inv ha hb hphi0 hphi1

/-- Strict positivity $\beta_1 = \langle P^2 \rangle > 0$ for any contrasted bilayer
($\sigma_A \neq \sigma_B$). -/
theorem unitMean_bilayerCellP_sq_pos {sigmaA sigmaB phi : ℝ} (ha : 0 < sigmaA) (hb : 0 < sigmaB)
    (hne : sigmaA ≠ sigmaB) (hphi0 : 0 < phi) (hphi1 : phi < 1) :
    0 < unitMean (fun y ↦ bilayerCellP sigmaA sigmaB phi y ^ 2) := by
  rw [unitMean_bilayerCellP_sq ha hb hphi0 hphi1]
  have hsub : sigmaA - sigmaB ≠ 0 := sub_ne_zero.mpr hne
  have h1p : 0 < 1 - phi := sub_pos.mpr hphi1
  have hD : 0 < sigmaA * (1 - phi) + sigmaB * phi :=
    add_pos (mul_pos ha h1p) (mul_pos hb hphi0)
  positivity

/-- Strict positivity $\beta_2 = \langle P^2 / \bar\sigma \rangle > 0$ for any contrasted bilayer
($\sigma_A \neq \sigma_B$). -/
theorem unitMean_bilayerCellP_sq_mul_inv_pos {sigmaA sigmaB phi : ℝ} (ha : 0 < sigmaA)
    (hb : 0 < sigmaB) (hne : sigmaA ≠ sigmaB) (hphi0 : 0 < phi) (hphi1 : phi < 1) :
    0 < unitMean (fun y ↦ bilayerCellP sigmaA sigmaB phi y ^ 2 *
        (bilayerStep sigmaA sigmaB phi y)⁻¹) := by
  rw [unitMean_bilayerCellP_sq_mul_inv ha hb hphi0 hphi1]
  have hsub : sigmaA - sigmaB ≠ 0 := sub_ne_zero.mpr hne
  have h1p : 0 < 1 - phi := sub_pos.mpr hphi1
  have hD : 0 < sigmaA * (1 - phi) + sigmaB * phi :=
    add_pos (mul_pos ha h1p) (mul_pos hb hphi0)
  positivity

end BilayerLaminate

/-! ### 3. Model 1 and Model 2 $4 \times 4$ Floquet-Bloch Dispersion Matrices -/

section FloquetMatrices

/-- Model 1 discriminant $\Delta_j = (v_m \bar\gamma_j)^2 + 4 \bar\sigma_j \bar\gamma_j
\mathrm{i} \tilde\Omega$ (`\eqref{roots_BF}`, L266). -/
def floquetDeltaModel1 (sigmaJ gammaJ vm : ℝ) (omega : ℂ) : ℂ :=
  ((vm * gammaJ : ℝ) : ℂ) ^ 2 + 4 * sigmaJ * gammaJ * Complex.I * omega

theorem floquetDeltaModel1_def (sigmaJ gammaJ vm : ℝ) (omega : ℂ) :
    floquetDeltaModel1 sigmaJ gammaJ vm omega =
      ((vm * gammaJ : ℝ) : ℂ) ^ 2 + 4 * sigmaJ * gammaJ * Complex.I * omega := by
  unfold floquetDeltaModel1; rfl

/-- Model 1 characteristic root $r_j^\pm = \frac{-v_m \bar\gamma_j \pm \sqrt{\Delta_j}}
{2\bar\sigma_j}$ (`\eqref{roots_BF}`, L266), indexed by `plus : Bool`. -/
noncomputable def floquetRootModel1 (plus : Bool) (sigmaJ gammaJ vm : ℝ) (omega : ℂ) : ℂ :=
  (-(vm * gammaJ : ℂ) + (if plus then 1 else -1) *
      Complex.sqrt (floquetDeltaModel1 sigmaJ gammaJ vm omega)) / (2 * sigmaJ)

theorem floquetRootModel1_def (plus : Bool) (sigmaJ gammaJ vm : ℝ) (omega : ℂ) :
    floquetRootModel1 plus sigmaJ gammaJ vm omega =
      (-(vm * gammaJ : ℂ) + (if plus then 1 else -1) *
          Complex.sqrt (floquetDeltaModel1 sigmaJ gammaJ vm omega)) / (2 * sigmaJ) := by
  unfold floquetRootModel1; rfl

/-- Characteristic quadratic ODE satisfied by `floquetRootModel1` (`\eqref{dim_moving_frame}` &
`\eqref{roots_BF}`): $\bar\sigma_j r^2 + v_m \bar\gamma_j r - \mathrm{i}\bar\gamma_j \tilde\Omega
= 0$. -/
theorem floquetRootModel1_quad (plus : Bool) {sigmaJ : ℝ} (hσ : sigmaJ ≠ 0) (gammaJ vm : ℝ)
    (omega : ℂ) :
    (sigmaJ : ℂ) * floquetRootModel1 plus sigmaJ gammaJ vm omega ^ 2 +
      vm * gammaJ * floquetRootModel1 plus sigmaJ gammaJ vm omega -
      Complex.I * gammaJ * omega = 0 := by
  rw [floquetRootModel1_def]
  set s : ℂ := if plus then 1 else -1
  have hs : s ^ 2 = 1 := by simp only [s]; cases plus <;> norm_num
  have hσc : (sigmaJ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  have hsq : (-(↑vm * ↑gammaJ) + s * (floquetDeltaModel1 sigmaJ gammaJ vm omega).sqrt) ^ 2 =
      (↑vm * ↑gammaJ) ^ 2 - 2 * ↑vm * ↑gammaJ * s *
        (floquetDeltaModel1 sigmaJ gammaJ vm omega).sqrt +
        floquetDeltaModel1 sigmaJ gammaJ vm omega := by
    calc (-(↑vm * ↑gammaJ) + s * (floquetDeltaModel1 sigmaJ gammaJ vm omega).sqrt) ^ 2
        = (↑vm * ↑gammaJ) ^ 2 - 2 * ↑vm * ↑gammaJ * s *
            (floquetDeltaModel1 sigmaJ gammaJ vm omega).sqrt +
            s ^ 2 * (floquetDeltaModel1 sigmaJ gammaJ vm omega).sqrt ^ 2 := by ring
      _ = _ := by rw [hs, one_mul, Complex.sq_sqrt]
  rw [div_pow, hsq, floquetDeltaModel1_def]
  push_cast
  field_simp
  ring

/-- Model 1 $4 \times 4$ Floquet-Bloch matrix $\boldsymbol{M}(\tilde\kappa, \tilde\Omega)$
(`\eqref{eq:Matrix_M}`, L254–L260). -/
noncomputable def floquetMatrixModel1 (sigmaA sigmaB gammaA gammaB vm phi h kappa : ℝ)
    (omega : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let ek := Complex.exp (-Complex.I * kappa * h)
  let rAp := floquetRootModel1 true sigmaA gammaA vm omega
  let rAm := floquetRootModel1 false sigmaA gammaA vm omega
  let rBp := floquetRootModel1 true sigmaB gammaB vm omega
  let rBm := floquetRootModel1 false sigmaB gammaB vm omega
  let eAp := Complex.exp (rAp * phi * h)
  let eAm := Complex.exp (rAm * phi * h)
  let eBp_h := Complex.exp (rBp * h)
  let eBm_h := Complex.exp (rBm * h)
  let eBp_p := Complex.exp (rBp * phi * h)
  let eBm_p := Complex.exp (rBm * phi * h)
  !![ek, ek, -eBp_h, -eBm_h;
     rAp * sigmaA * ek, rAm * sigmaA * ek,
       -eBp_h * (sigmaB * rBp + vm * (gammaB - gammaA)),
       -eBm_h * (sigmaB * rBm + vm * (gammaB - gammaA));
     eAp, eAm, -eBp_p, -eBm_p;
     eAp * (sigmaA * rAp + vm * gammaA), eAm * (sigmaA * rAm + vm * gammaA),
       -eBp_p * (sigmaB * rBp + vm * gammaB), -eBm_p * (sigmaB * rBm + vm * gammaB)]

theorem floquetMatrixModel1_def (sigmaA sigmaB gammaA gammaB vm phi h kappa : ℝ) (omega : ℂ) :
    floquetMatrixModel1 sigmaA sigmaB gammaA gammaB vm phi h kappa omega =
      let ek := Complex.exp (-Complex.I * kappa * h)
      let rAp := floquetRootModel1 true sigmaA gammaA vm omega
      let rAm := floquetRootModel1 false sigmaA gammaA vm omega
      let rBp := floquetRootModel1 true sigmaB gammaB vm omega
      let rBm := floquetRootModel1 false sigmaB gammaB vm omega
      let eAp := Complex.exp (rAp * phi * h)
      let eAm := Complex.exp (rAm * phi * h)
      let eBp_h := Complex.exp (rBp * h)
      let eBm_h := Complex.exp (rBm * h)
      let eBp_p := Complex.exp (rBp * phi * h)
      let eBm_p := Complex.exp (rBm * phi * h)
      !![ek, ek, -eBp_h, -eBm_h;
         rAp * sigmaA * ek, rAm * sigmaA * ek,
           -eBp_h * (sigmaB * rBp + vm * (gammaB - gammaA)),
           -eBm_h * (sigmaB * rBm + vm * (gammaB - gammaA));
         eAp, eAm, -eBp_p, -eBm_p;
         eAp * (sigmaA * rAp + vm * gammaA), eAm * (sigmaA * rAm + vm * gammaA),
           -eBp_p * (sigmaB * rBp + vm * gammaB), -eBm_p * (sigmaB * rBm + vm * gammaB)] := by
  unfold floquetMatrixModel1; rfl

/-- Model 2 discriminant $\Delta_j = (v_m \bar\rho_0 \bar c)^2 +
4 \bar\sigma_j \bar\gamma_j \mathrm{i} \tilde\Omega$ (`\eqref{roots_BF}`, L322), where
$\bar\gamma_0 = \bar\rho_0 \bar c$. -/
def floquetDeltaModel2 (sigmaJ gammaJ gamma0Bar vm : ℝ) (omega : ℂ) : ℂ :=
  ((vm * gamma0Bar : ℝ) : ℂ) ^ 2 + 4 * sigmaJ * gammaJ * Complex.I * omega

theorem floquetDeltaModel2_def (sigmaJ gammaJ gamma0Bar vm : ℝ) (omega : ℂ) :
    floquetDeltaModel2 sigmaJ gammaJ gamma0Bar vm omega =
      ((vm * gamma0Bar : ℝ) : ℂ) ^ 2 + 4 * sigmaJ * gammaJ * Complex.I * omega := by
  unfold floquetDeltaModel2; rfl

/-- Model 2 characteristic root $r_j^\pm = \frac{-v_m \bar\rho_0 \bar c \pm \sqrt{\Delta_j}}
{2\bar\sigma_j}$ (`\eqref{roots_BF}`, L322). -/
noncomputable def floquetRootModel2 (plus : Bool) (sigmaJ gammaJ gamma0Bar vm : ℝ)
    (omega : ℂ) : ℂ :=
  (-(vm * gamma0Bar : ℂ) + (if plus then 1 else -1) *
      Complex.sqrt (floquetDeltaModel2 sigmaJ gammaJ gamma0Bar vm omega)) / (2 * sigmaJ)

theorem floquetRootModel2_def (plus : Bool) (sigmaJ gammaJ gamma0Bar vm : ℝ) (omega : ℂ) :
    floquetRootModel2 plus sigmaJ gammaJ gamma0Bar vm omega =
      (-(vm * gamma0Bar : ℂ) + (if plus then 1 else -1) *
          Complex.sqrt (floquetDeltaModel2 sigmaJ gammaJ gamma0Bar vm omega)) / (2 * sigmaJ) := by
  unfold floquetRootModel2; rfl

/-- Characteristic quadratic ODE satisfied by `floquetRootModel2` (`\eqref{roots_BF}`, L322):
$\bar\sigma_j r^2 + v_m \bar\gamma_0 r - \mathrm{i}\bar\gamma_j \tilde\Omega = 0$. -/
theorem floquetRootModel2_quad (plus : Bool) {sigmaJ : ℝ} (hσ : sigmaJ ≠ 0)
    (gammaJ gamma0Bar vm : ℝ) (omega : ℂ) :
    (sigmaJ : ℂ) * floquetRootModel2 plus sigmaJ gammaJ gamma0Bar vm omega ^ 2 +
      vm * gamma0Bar * floquetRootModel2 plus sigmaJ gammaJ gamma0Bar vm omega -
      Complex.I * gammaJ * omega = 0 := by
  rw [floquetRootModel2_def]
  set s : ℂ := if plus then 1 else -1
  have hs : s ^ 2 = 1 := by simp only [s]; cases plus <;> norm_num
  have hσc : (sigmaJ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  have hsq : (-(↑vm * ↑gamma0Bar) + s *
      (floquetDeltaModel2 sigmaJ gammaJ gamma0Bar vm omega).sqrt) ^ 2 =
      (↑vm * ↑gamma0Bar) ^ 2 - 2 * ↑vm * ↑gamma0Bar * s *
        (floquetDeltaModel2 sigmaJ gammaJ gamma0Bar vm omega).sqrt +
        floquetDeltaModel2 sigmaJ gammaJ gamma0Bar vm omega := by
    calc (-(↑vm * ↑gamma0Bar) + s *
        (floquetDeltaModel2 sigmaJ gammaJ gamma0Bar vm omega).sqrt) ^ 2
        = (↑vm * ↑gamma0Bar) ^ 2 - 2 * ↑vm * ↑gamma0Bar * s *
            (floquetDeltaModel2 sigmaJ gammaJ gamma0Bar vm omega).sqrt +
            s ^ 2 * (floquetDeltaModel2 sigmaJ gammaJ gamma0Bar vm omega).sqrt ^ 2 := by ring
      _ = _ := by rw [hs, one_mul, Complex.sq_sqrt]
  rw [div_pow, hsq, floquetDeltaModel2_def]
  push_cast
  field_simp
  ring

/-- Model 2 $4 \times 4$ Floquet-Bloch matrix $\boldsymbol{M}(\tilde\kappa, \tilde\Omega)$
(`\eqref{eq:Matrix_M}`, L312–L316), with bilayer mean capacity $\bar\rho_0 \bar c =
\varphi \bar\gamma_A + (1 - \varphi) \bar\gamma_B$. -/
noncomputable def floquetMatrixModel2 (sigmaA sigmaB gammaA gammaB vm phi h kappa : ℝ)
    (omega : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let ek := Complex.exp (-Complex.I * kappa * h)
  let gamma0Bar := phi * gammaA + (1 - phi) * gammaB
  let rAp := floquetRootModel2 true sigmaA gammaA gamma0Bar vm omega
  let rAm := floquetRootModel2 false sigmaA gammaA gamma0Bar vm omega
  let rBp := floquetRootModel2 true sigmaB gammaB gamma0Bar vm omega
  let rBm := floquetRootModel2 false sigmaB gammaB gamma0Bar vm omega
  let eAp := Complex.exp (rAp * phi * h)
  let eAm := Complex.exp (rAm * phi * h)
  let eBp_h := Complex.exp (rBp * h)
  let eBm_h := Complex.exp (rBm * h)
  let eBp_p := Complex.exp (rBp * phi * h)
  let eBm_p := Complex.exp (rBm * phi * h)
  !![ek, ek, -eBp_h, -eBm_h;
     rAp * sigmaA * ek, rAm * sigmaA * ek, -sigmaB * rBp * eBp_h, -sigmaB * rBm * eBm_h;
     eAp, eAm, -eBp_p, -eBm_p;
     sigmaA * rAp * eAp, sigmaA * rAm * eAm, -sigmaB * rBp * eBp_p, -sigmaB * rBm * eBm_p]

theorem floquetMatrixModel2_def (sigmaA sigmaB gammaA gammaB vm phi h kappa : ℝ) (omega : ℂ) :
    floquetMatrixModel2 sigmaA sigmaB gammaA gammaB vm phi h kappa omega =
      let ek := Complex.exp (-Complex.I * kappa * h)
      let gamma0Bar := phi * gammaA + (1 - phi) * gammaB
      let rAp := floquetRootModel2 true sigmaA gammaA gamma0Bar vm omega
      let rAm := floquetRootModel2 false sigmaA gammaA gamma0Bar vm omega
      let rBp := floquetRootModel2 true sigmaB gammaB gamma0Bar vm omega
      let rBm := floquetRootModel2 false sigmaB gammaB gamma0Bar vm omega
      let eAp := Complex.exp (rAp * phi * h)
      let eAm := Complex.exp (rAm * phi * h)
      let eBp_h := Complex.exp (rBp * h)
      let eBm_h := Complex.exp (rBm * h)
      let eBp_p := Complex.exp (rBp * phi * h)
      let eBm_p := Complex.exp (rBm * phi * h)
      !![ek, ek, -eBp_h, -eBm_h;
         rAp * sigmaA * ek, rAm * sigmaA * ek, -sigmaB * rBp * eBp_h, -sigmaB * rBm * eBm_h;
         eAp, eAm, -eBp_p, -eBm_p;
         sigmaA * rAp * eAp, sigmaA * rAm * eAm,
           -sigmaB * rBp * eBp_p, -sigmaB * rBm * eBm_p] := by
  unfold floquetMatrixModel2; rfl

end FloquetMatrices

/-! ### 4. Model Coincidence, Reciprocal Symmetry at $v_m = 0$, and Degeneracy -/

section FloquetSymmetries

/-- When $\bar\gamma_A = \bar\gamma_B = \bar\gamma$, the Model 1 and Model 2 discriminants
coincide. -/
@[simp]
theorem floquetDeltaModel2_same (sigmaJ gamma vm : ℝ) (omega : ℂ) :
    floquetDeltaModel2 sigmaJ gamma gamma vm omega =
      floquetDeltaModel1 sigmaJ gamma vm omega := by
  rw [floquetDeltaModel2_def, floquetDeltaModel1_def]

/-- When $\bar\gamma_A = \bar\gamma_B = \bar\gamma$, the Model 1 and Model 2 characteristic roots
coincide. -/
@[simp]
theorem floquetRootModel2_same (plus : Bool) (sigmaJ gamma vm : ℝ) (omega : ℂ) :
    floquetRootModel2 plus sigmaJ gamma gamma vm omega =
      floquetRootModel1 plus sigmaJ gamma vm omega := by
  rw [floquetRootModel2_def, floquetRootModel1_def, floquetDeltaModel2_same]

/-- When $\bar\gamma_A = \bar\gamma_B = \bar\gamma$, `floquetMatrixModel1` is obtained from
`floquetMatrixModel2` by $\mathrm{Row}_3 \mapsto \mathrm{Row}_3 + v_m \bar\gamma \,\mathrm{Row}_2$
(Fig. 3 caption, L303). -/
theorem floquetMatrixModel1_eq_updateRow_model2
    (sigmaA sigmaB gamma vm phi h kappa : ℝ) (omega : ℂ) :
    floquetMatrixModel1 sigmaA sigmaB gamma gamma vm phi h kappa omega =
      let M2 := floquetMatrixModel2 sigmaA sigmaB gamma gamma vm phi h kappa omega
      M2.updateRow 3 (M2 3 + ((vm * gamma : ℝ) : ℂ) • M2 2) := by
  have hg0 : phi * gamma + (1 - phi) * gamma = gamma := by ring
  rw [floquetMatrixModel1_def, floquetMatrixModel2_def]
  simp only [hg0, floquetRootModel2_same]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.updateRow_apply] <;> ring

/-- Exact coincidence of Model 1 and Model 2 dispersion determinants when $\bar\gamma_A =
\bar\gamma_B$ (L303, L860, L937). -/
theorem det_floquetMatrixModel1_eq_model2
    (sigmaA sigmaB gamma vm phi h kappa : ℝ) (omega : ℂ) :
    (floquetMatrixModel1 sigmaA sigmaB gamma gamma vm phi h kappa omega).det =
      (floquetMatrixModel2 sigmaA sigmaB gamma gamma vm phi h kappa omega).det := by
  rw [floquetMatrixModel1_eq_updateRow_model2]
  set M2 := floquetMatrixModel2 sigmaA sigmaB gamma gamma vm phi h kappa omega
  rw [Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul,
    Matrix.det_updateRow_eq_zero (by decide : (2 : Fin 4) ≠ 3), mul_zero, add_zero]

/-- At $v_m = 0$, `floquetMatrixModel1` and `floquetMatrixModel2` coincide entrywise for all
parameters $(\bar\sigma_A, \bar\sigma_B, \bar\gamma_A, \bar\gamma_B)$. -/
theorem floquetMatrixModel1_zero_vm_eq_model2
    (sigmaA sigmaB gammaA gammaB phi h kappa : ℝ) (omega : ℂ) :
    floquetMatrixModel1 sigmaA sigmaB gammaA gammaB 0 phi h kappa omega =
      floquetMatrixModel2 sigmaA sigmaB gammaA gammaB 0 phi h kappa omega := by
  have hr : ∀ b s g g0, floquetRootModel2 b s g g0 0 omega = floquetRootModel1 b s g 0 omega := by
    intro b s g g0
    rw [floquetRootModel1_def, floquetRootModel2_def, floquetDeltaModel1_def,
      floquetDeltaModel2_def]
    simp
  rw [floquetMatrixModel1_def, floquetMatrixModel2_def]
  simp only [hr]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Column-swap invariance of the Floquet-Bloch determinant under simultaneous exchange of the
$+$ and $-$ root branches in both layers via `Equiv.swap 0 1 * Equiv.swap 2 3`. -/
theorem det_submatrix_swap_branches (M : Matrix (Fin 4) (Fin 4) ℂ) :
    (M.submatrix id (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3)).det = M.det := by
  rw [Matrix.det_permute', map_mul, Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide)]
  simp

private lemma det_floquetZeroVm_inv {z a b c sA sB : ℂ}
    (hz : z ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (!![z⁻¹, z⁻¹, -b, -b⁻¹;
        sA * z⁻¹, -sA * z⁻¹, -sB * b, sB * b⁻¹;
        a, a⁻¹, -c, -c⁻¹;
        sA * a, -sA * a⁻¹, -sB * c, sB * c⁻¹] : Matrix (Fin 4) (Fin 4) ℂ).det =
      (z ^ 2)⁻¹ *
        (!![z, z, -b, -b⁻¹;
            sA * z, -sA * z, -sB * b, sB * b⁻¹;
            a, a⁻¹, -c, -c⁻¹;
            sA * a, -sA * a⁻¹, -sB * c, sB * c⁻¹] : Matrix (Fin 4) (Fin 4) ℂ).det := by
  rw [Matrix.det_fin_four, Matrix.det_fin_four]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

/-- At $v_m = 0$, reversing the wavenumber $\kappa \mapsto -\kappa$ multiplies
$\det \boldsymbol{M}(\kappa, \omega)$ by $\mathrm{e}^{2\mathrm{i}\kappa h}$ for Model 1. -/
theorem det_floquetMatrixModel1_zero_vm_neg_kappa
    (sigmaA sigmaB gammaA gammaB phi h kappa : ℝ) (omega : ℂ) :
    (floquetMatrixModel1 sigmaA sigmaB gammaA gammaB 0 phi h (-kappa) omega).det =
      Complex.exp (2 * Complex.I * kappa * h) *
        (floquetMatrixModel1 sigmaA sigmaB gammaA gammaB 0 phi h kappa omega).det := by
  have hr : ∀ s g, floquetRootModel1 false s g 0 omega = -floquetRootModel1 true s g 0 omega := by
    intro s g; rw [floquetRootModel1_def, floquetRootModel1_def]; simp; ring
  set rA : ℂ := floquetRootModel1 true sigmaA gammaA 0 omega
  set rB : ℂ := floquetRootModel1 true sigmaB gammaB 0 omega
  set z : ℂ := Complex.exp (-Complex.I * kappa * h)
  set a : ℂ := Complex.exp (rA * phi * h)
  set b : ℂ := Complex.exp (rB * h)
  set c : ℂ := Complex.exp (rB * phi * h)
  have hz2 : Complex.exp (2 * Complex.I * ↑kappa * ↑h) = (z ^ 2)⁻¹ := by
    rw [show (2 : ℂ) * Complex.I * ↑kappa * ↑h = -((-Complex.I * ↑kappa * ↑h) +
      (-Complex.I * ↑kappa * ↑h)) by ring, Complex.exp_neg, Complex.exp_add, ← sq]
  have hMneg : floquetMatrixModel1 sigmaA sigmaB gammaA gammaB 0 phi h (-kappa) omega =
      !![z⁻¹, z⁻¹, -b, -b⁻¹;
         (sigmaA * rA) * z⁻¹, -(sigmaA * rA) * z⁻¹, -(sigmaB * rB) * b, (sigmaB * rB) * b⁻¹;
         a, a⁻¹, -c, -c⁻¹;
         (sigmaA * rA) * a, -(sigmaA * rA) * a⁻¹, -(sigmaB * rB) * c, (sigmaB * rB) * c⁻¹] := by
    rw [floquetMatrixModel1_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hr, z, a, b, c, rA, rB, Complex.exp_neg] <;> ring
  have hMpos : floquetMatrixModel1 sigmaA sigmaB gammaA gammaB 0 phi h kappa omega =
      !![z, z, -b, -b⁻¹;
         (sigmaA * rA) * z, -(sigmaA * rA) * z, -(sigmaB * rB) * b, (sigmaB * rB) * b⁻¹;
         a, a⁻¹, -c, -c⁻¹;
         (sigmaA * rA) * a, -(sigmaA * rA) * a⁻¹, -(sigmaB * rB) * c, (sigmaB * rB) * c⁻¹] := by
    rw [floquetMatrixModel1_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hr, z, a, b, c, rA, rB, Complex.exp_neg] <;> ring
  rw [hMneg, hMpos, hz2]
  exact det_floquetZeroVm_inv (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

/-- Model 2 reciprocal determinant phase symmetry at $v_m = 0$. -/
theorem det_floquetMatrixModel2_zero_vm_neg_kappa
    (sigmaA sigmaB gammaA gammaB phi h kappa : ℝ) (omega : ℂ) :
    (floquetMatrixModel2 sigmaA sigmaB gammaA gammaB 0 phi h (-kappa) omega).det =
      Complex.exp (2 * Complex.I * kappa * h) *
        (floquetMatrixModel2 sigmaA sigmaB gammaA gammaB 0 phi h kappa omega).det := by
  rw [← floquetMatrixModel1_zero_vm_eq_model2, ← floquetMatrixModel1_zero_vm_eq_model2]
  exact det_floquetMatrixModel1_zero_vm_neg_kappa sigmaA sigmaB gammaA gammaB phi h kappa omega

/-- Normalized phase-balanced determinant $\mathrm{e}^{\mathrm{i}\kappa h}\det\boldsymbol{M}$ is
strictly even in $\kappa$ at $v_m = 0$ (Model 1). -/
theorem normDet_floquetMatrixModel1_zero_vm_even
    (sigmaA sigmaB gammaA gammaB phi h kappa : ℝ) (omega : ℂ) :
    Complex.exp (Complex.I * (-kappa : ℝ) * h) *
        (floquetMatrixModel1 sigmaA sigmaB gammaA gammaB 0 phi h (-kappa) omega).det =
      Complex.exp (Complex.I * kappa * h) *
        (floquetMatrixModel1 sigmaA sigmaB gammaA gammaB 0 phi h kappa omega).det := by
  rw [det_floquetMatrixModel1_zero_vm_neg_kappa, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Reciprocal symmetry of the exact Floquet-Bloch dispersion locus $\det\boldsymbol{M} = 0$ at
$v_m = 0$ (Model 1). -/
theorem det_floquetMatrixModel1_zero_vm_eq_zero_iff
    (sigmaA sigmaB gammaA gammaB phi h kappa : ℝ) (omega : ℂ) :
    (floquetMatrixModel1 sigmaA sigmaB gammaA gammaB 0 phi h (-kappa) omega).det = 0 ↔
      (floquetMatrixModel1 sigmaA sigmaB gammaA gammaB 0 phi h kappa omega).det = 0 := by
  rw [det_floquetMatrixModel1_zero_vm_neg_kappa, mul_eq_zero]
  exact ⟨fun h0 ↦ h0.resolve_left (Complex.exp_ne_zero _), fun h0 ↦ Or.inr h0⟩

/-- Reciprocal symmetry of the exact Floquet-Bloch dispersion locus $\det\boldsymbol{M} = 0$ at
$v_m = 0$ (Model 2). -/
theorem det_floquetMatrixModel2_zero_vm_eq_zero_iff
    (sigmaA sigmaB gammaA gammaB phi h kappa : ℝ) (omega : ℂ) :
    (floquetMatrixModel2 sigmaA sigmaB gammaA gammaB 0 phi h (-kappa) omega).det = 0 ↔
      (floquetMatrixModel2 sigmaA sigmaB gammaA gammaB 0 phi h kappa omega).det = 0 := by
  rw [det_floquetMatrixModel2_zero_vm_neg_kappa, mul_eq_zero]
  exact ⟨fun h0 ↦ h0.resolve_left (Complex.exp_ne_zero _), fun h0 ↦ Or.inr h0⟩

private lemma det_eq_zero_of_col_eq {M : Matrix (Fin 4) (Fin 4) ℂ} {c₁ c₂ : Fin 4}
    (hne : c₁ ≠ c₂) (hcol : ∀ i : Fin 4, M i c₂ = M i c₁) : M.det = 0 := by
  have hupd : M.updateCol c₂ (fun i ↦ M i c₁) = M := by
    ext i j
    by_cases hj : j = c₂
    · subst hj; simp [hcol i]
    · simp [hj]
  rw [← hupd]
  exact Matrix.det_updateCol_eq_zero (i := c₁) (j := c₂) hne

private lemma exp_flux_eq_of_dichotomy {sigmaJ g vm : ℝ} {r : ℂ} (c : ℂ)
    (hd : r = 0 ∨ (sigmaJ : ℂ) * r + vm * g = 0) :
    Complex.exp (r * c) * ((sigmaJ : ℂ) * r + vm * g) = (sigmaJ : ℂ) * r + vm * g := by
  rcases hd with rfl | h0
  · simp
  · rw [h0, mul_zero]

private lemma exp_flux_eq_of_dichotomy2 {sigmaJ g vm : ℝ} {r : ℂ} (c₁ c₂ : ℂ)
    (hd : r = 0 ∨ (sigmaJ : ℂ) * r + vm * g = 0) :
    Complex.exp (r * c₁ * c₂) * ((sigmaJ : ℂ) * r + vm * g) = (sigmaJ : ℂ) * r + vm * g := by
  rw [mul_assoc]
  exact exp_flux_eq_of_dichotomy (c₁ * c₂) hd

/-- Zero-frequency degeneracy $\det\boldsymbol{M}(0, 0) = 0$ for Model 1 at all $v_m$. -/
theorem det_floquetMatrixModel1_zero_zero
    (sigmaA sigmaB gammaA gammaB vm phi h : ℝ) :
    (floquetMatrixModel1 sigmaA sigmaB gammaA gammaB vm phi h 0 0).det = 0 := by
  by_cases hA : sigmaA = 0
  · subst hA
    refine det_eq_zero_of_col_eq (c₁ := 0) (c₂ := 1) (by decide) fun k ↦ ?_
    fin_cases k <;> simp [floquetMatrixModel1_def, floquetRootModel1_def]
  by_cases hB : sigmaB = 0
  · subst hB
    refine det_eq_zero_of_col_eq (c₁ := 2) (c₂ := 3) (by decide) fun k ↦ ?_
    fin_cases k <;> simp [floquetMatrixModel1_def, floquetRootModel1_def]
  set M := floquetMatrixModel1 sigmaA sigmaB gammaA gammaB vm phi h 0 0
  have hd : ∀ plus {s : ℝ}, s ≠ 0 → ∀ g,
      floquetRootModel1 plus s g vm 0 = 0 ∨
        (s : ℂ) * floquetRootModel1 plus s g vm 0 + vm * g = 0 := by
    intro plus s hs g
    exact mul_eq_zero.mp (by linear_combination floquetRootModel1_quad plus hs g vm 0)
  have hrow : M 3 = M 1 + ((vm * gammaA : ℝ) : ℂ) • M 0 := by
    ext j
    have eAp := exp_flux_eq_of_dichotomy2 phi h (hd true hA gammaA)
    have eAm := exp_flux_eq_of_dichotomy2 phi h (hd false hA gammaA)
    have eBp_p := exp_flux_eq_of_dichotomy2 phi h (hd true hB gammaB)
    have eBp_h := exp_flux_eq_of_dichotomy h (hd true hB gammaB)
    have eBm_p := exp_flux_eq_of_dichotomy2 phi h (hd false hB gammaB)
    have eBm_h := exp_flux_eq_of_dichotomy h (hd false hB gammaB)
    fin_cases j
    · simp only [M, floquetMatrixModel1_def]; simp; linear_combination eAp
    · simp only [M, floquetMatrixModel1_def]; simp; linear_combination eAm
    · simp only [M, floquetMatrixModel1_def]; simp; linear_combination eBp_h - eBp_p
    · simp only [M, floquetMatrixModel1_def]; simp; linear_combination eBm_h - eBm_p
  have hupd : M.updateRow 3 (M 1 + ((vm * gammaA : ℝ) : ℂ) • M 0) = M := by
    rw [← hrow, Matrix.updateRow_eq_self]
  rw [← hupd, Matrix.det_updateRow_add,
    Matrix.det_updateRow_eq_zero (by decide : (1 : Fin 4) ≠ 3), Matrix.det_updateRow_smul,
    Matrix.det_updateRow_eq_zero (by decide : (0 : Fin 4) ≠ 3), mul_zero, add_zero]

/-- Zero-frequency degeneracy $\det\boldsymbol{M}(0, 0) = 0$ for Model 2 at all $v_m$. -/
theorem det_floquetMatrixModel2_zero_zero
    (sigmaA sigmaB gammaA gammaB vm phi h : ℝ) :
    (floquetMatrixModel2 sigmaA sigmaB gammaA gammaB vm phi h 0 0).det = 0 := by
  by_cases hA : sigmaA = 0
  · subst hA
    refine det_eq_zero_of_col_eq (c₁ := 0) (c₂ := 1) (by decide) fun k ↦ ?_
    fin_cases k <;> simp [floquetMatrixModel2_def, floquetRootModel2_def]
  by_cases hB : sigmaB = 0
  · subst hB
    refine det_eq_zero_of_col_eq (c₁ := 2) (c₂ := 3) (by decide) fun k ↦ ?_
    fin_cases k <;> simp [floquetMatrixModel2_def, floquetRootModel2_def]
  set M := floquetMatrixModel2 sigmaA sigmaB gammaA gammaB vm phi h 0 0
  set g0 : ℝ := phi * gammaA + (1 - phi) * gammaB
  have hd : ∀ plus {s : ℝ}, s ≠ 0 → ∀ g,
      floquetRootModel2 plus s g g0 vm 0 = 0 ∨
        (s : ℂ) * floquetRootModel2 plus s g g0 vm 0 + vm * g0 = 0 := by
    intro plus s hs g
    exact mul_eq_zero.mp (by linear_combination floquetRootModel2_quad plus hs g g0 vm 0)
  have hrow : M 3 = M 1 + ((vm * g0 : ℝ) : ℂ) • M 0 + (-((vm * g0 : ℝ) : ℂ)) • M 2 := by
    ext j
    have eAp := exp_flux_eq_of_dichotomy2 phi h (hd true hA gammaA)
    have eAm := exp_flux_eq_of_dichotomy2 phi h (hd false hA gammaA)
    have eBp_p := exp_flux_eq_of_dichotomy2 phi h (hd true hB gammaB)
    have eBp_h := exp_flux_eq_of_dichotomy h (hd true hB gammaB)
    have eBm_p := exp_flux_eq_of_dichotomy2 phi h (hd false hB gammaB)
    have eBm_h := exp_flux_eq_of_dichotomy h (hd false hB gammaB)
    fin_cases j
    · simp only [M, floquetMatrixModel2_def, g0] at eAp ⊢
      push_cast at eAp; simp; linear_combination eAp
    · simp only [M, floquetMatrixModel2_def, g0] at eAm ⊢
      push_cast at eAm; simp; linear_combination eAm
    · simp only [M, floquetMatrixModel2_def, g0] at eBp_p eBp_h ⊢
      push_cast at eBp_p eBp_h; simp; linear_combination eBp_h - eBp_p
    · simp only [M, floquetMatrixModel2_def, g0] at eBm_p eBm_h ⊢
      push_cast at eBm_p eBm_h; simp; linear_combination eBm_h - eBm_p
  have hupd : M.updateRow 3 (M 1 + ((vm * g0 : ℝ) : ℂ) • M 0 +
      (-((vm * g0 : ℝ) : ℂ)) • M 2) = M := by
    rw [← hrow, Matrix.updateRow_eq_self]
  rw [← hupd, Matrix.det_updateRow_add, Matrix.det_updateRow_add,
    Matrix.det_updateRow_eq_zero (by decide : (1 : Fin 4) ≠ 3), Matrix.det_updateRow_smul,
    Matrix.det_updateRow_eq_zero (by decide : (0 : Fin 4) ≠ 3), Matrix.det_updateRow_smul,
    Matrix.det_updateRow_eq_zero (by decide : (2 : Fin 4) ≠ 3), mul_zero, mul_zero, add_zero,
    add_zero]

/-- Exact homogeneous-medium dispersion root: when $\bar\sigma_A = \bar\sigma_B = \bar\sigma \neq
0$ and $\bar\gamma_A = \bar\gamma_B = \bar\gamma \neq 0$, the fixed-frame diffusive dispersion law
$\Omega = \mathrm{i}\frac{\bar\sigma}{\bar\gamma}\kappa^2$ satisfies
$\det\boldsymbol{M}(\kappa, \Omega - v_m \kappa) = 0$ for all $v_m, \varphi, h, \kappa$. -/
theorem det_floquetMatrixModel1_homogeneous_eq_zero {sigma gamma : ℝ}
    (hσ : sigma ≠ 0) (hγ : gamma ≠ 0) (vm phi h kappa : ℝ) :
    (floquetMatrixModel1 sigma sigma gamma gamma vm phi h kappa
      (movingFrameOmega vm kappa (Complex.I * (sigma / gamma : ℝ) * kappa ^ 2))).det = 0 := by
  set ωTilde := movingFrameOmega vm kappa (Complex.I * (sigma / gamma : ℝ) * kappa ^ 2)
  have hσc : (sigma : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  have hγc : (gamma : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  have hΔ : floquetDeltaModel1 sigma gamma vm ωTilde =
      (-2 * (sigma : ℂ) * Complex.I * kappa + vm * gamma) ^ 2 := by
    dsimp only [ωTilde]
    rw [floquetDeltaModel1_def, movingFrameOmega_def]
    push_cast; field_simp; ring
  have hsq : Complex.sqrt (floquetDeltaModel1 sigma gamma vm ωTilde) ^ 2 =
      (-2 * (sigma : ℂ) * Complex.I * kappa + vm * gamma) ^ 2 := by
    rw [Complex.sq_sqrt, hΔ]
  set M := floquetMatrixModel1 sigma sigma gamma gamma vm phi h kappa ωTilde
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · have hrp : floquetRootModel1 true sigma gamma vm ωTilde = -Complex.I * kappa := by
      rw [floquetRootModel1_def, hpos]; simp only [↓reduceIte, one_mul]; field_simp; ring
    have hcol : ∀ i : Fin 4, M i 2 = -M i 0 := by
      intro i; fin_cases i <;> simp [M, floquetMatrixModel1_def, hrp]; ring
    have h0 : (M.updateCol 2 ((-1 : ℂ) • fun i ↦ M i 0)).det = M.det := by
      congr 1; ext i j; fin_cases j <;> simp [hcol i]
    rw [← h0, Matrix.det_updateCol_smul,
      Matrix.det_updateCol_eq_zero (i := 0) (j := 2) (by decide), mul_zero]
  · have hrm : floquetRootModel1 false sigma gamma vm ωTilde = -Complex.I * kappa := by
      rw [floquetRootModel1_def, hneg]; simp only [Bool.false_eq_true, ↓reduceIte]; field_simp; ring
    have hcol : ∀ i : Fin 4, M i 3 = -M i 1 := by
      intro i; fin_cases i <;> simp [M, floquetMatrixModel1_def, hrm]; ring
    have h0 : (M.updateCol 3 ((-1 : ℂ) • fun i ↦ M i 1)).det = M.det := by
      congr 1; ext i j; fin_cases j <;> simp [hcol i]
    rw [← h0, Matrix.det_updateCol_smul,
      Matrix.det_updateCol_eq_zero (i := 1) (j := 3) (by decide), mul_zero]

end FloquetSymmetries

/-! ### 5. Second-Order Effective Dispersion Relation (`\eqref{eq:DD_order2}`) -/

section EffectiveDispersion

/-- Second-order effective dispersion polynomial (L815):
$\mathrm{i}\bar\gamma\Omega + (\bar\sigma_0 + h^2 v_m^2 \bar\gamma^2 \beta_2)\kappa^2 -
2 h^2 v_m \bar\gamma \beta_1 \mathrm{i}\kappa^3 + h^2 \bar\gamma \beta_1 \mathrm{i}\Omega\kappa^2$.
-/
def effectiveDispersionPoly (sigma0Bar gammaBar h vm beta1 beta2 kappa : ℝ) (Omega : ℂ) : ℂ :=
  Complex.I * gammaBar * Omega +
    ((sigma0Bar + h ^ 2 * vm ^ 2 * gammaBar ^ 2 * beta2 : ℝ) : ℂ) * kappa ^ 2 -
    2 * h ^ 2 * vm * gammaBar * beta1 * Complex.I * kappa ^ 3 +
    h ^ 2 * gammaBar * beta1 * Complex.I * Omega * kappa ^ 2

theorem effectiveDispersionPoly_def (sigma0Bar gammaBar h vm beta1 beta2 kappa : ℝ)
    (Omega : ℂ) :
    effectiveDispersionPoly sigma0Bar gammaBar h vm beta1 beta2 kappa Omega =
      Complex.I * gammaBar * Omega +
        ((sigma0Bar + h ^ 2 * vm ^ 2 * gammaBar ^ 2 * beta2 : ℝ) : ℂ) * kappa ^ 2 -
        2 * h ^ 2 * vm * gammaBar * beta1 * Complex.I * kappa ^ 3 +
        h ^ 2 * gammaBar * beta1 * Complex.I * Omega * kappa ^ 2 := by
  unfold effectiveDispersionPoly; rfl

/-- Complex frequency $\Omega(\kappa)$ solving `effectiveDispersionPoly = 0`
(`\eqref{eq:DD_order2}`, L820–L825). -/
noncomputable def effectiveDispersionOmega (sigma0Bar gammaBar h vm beta1 beta2 kappa : ℝ) : ℂ :=
  ⟨2 * vm * h ^ 2 * beta1 * kappa ^ 3 / (1 + h ^ 2 * beta1 * kappa ^ 2),
   (sigma0Bar + h ^ 2 * vm ^ 2 * gammaBar ^ 2 * beta2) * kappa ^ 2 /
     (gammaBar + h ^ 2 * gammaBar * beta1 * kappa ^ 2)⟩

theorem effectiveDispersionOmega_def (sigma0Bar gammaBar h vm beta1 beta2 kappa : ℝ) :
    effectiveDispersionOmega sigma0Bar gammaBar h vm beta1 beta2 kappa =
      ⟨2 * vm * h ^ 2 * beta1 * kappa ^ 3 / (1 + h ^ 2 * beta1 * kappa ^ 2),
       (sigma0Bar + h ^ 2 * vm ^ 2 * gammaBar ^ 2 * beta2) * kappa ^ 2 /
         (gammaBar + h ^ 2 * gammaBar * beta1 * kappa ^ 2)⟩ := by
  unfold effectiveDispersionOmega; rfl

@[simp]
theorem effectiveDispersionOmega_re (sigma0Bar gammaBar h vm beta1 beta2 kappa : ℝ) :
    (effectiveDispersionOmega sigma0Bar gammaBar h vm beta1 beta2 kappa).re =
      2 * vm * h ^ 2 * beta1 * kappa ^ 3 / (1 + h ^ 2 * beta1 * kappa ^ 2) := by
  rw [effectiveDispersionOmega_def]

@[simp]
theorem effectiveDispersionOmega_im (sigma0Bar gammaBar h vm beta1 beta2 kappa : ℝ) :
    (effectiveDispersionOmega sigma0Bar gammaBar h vm beta1 beta2 kappa).im =
      (sigma0Bar + h ^ 2 * vm ^ 2 * gammaBar ^ 2 * beta2) * kappa ^ 2 /
        (gammaBar + h ^ 2 * gammaBar * beta1 * kappa ^ 2) := by
  rw [effectiveDispersionOmega_def]

/-- Exact root characterization of `effectiveDispersionPoly = 0` (`\eqref{eq:DD_order2}`,
L815–L826). -/
theorem effectiveDispersionPoly_eq_zero_iff {sigma0Bar gammaBar h vm beta1 beta2 kappa : ℝ}
    (hγ : 0 < gammaBar) (hβ1 : 0 ≤ beta1) (Omega : ℂ) :
    effectiveDispersionPoly sigma0Bar gammaBar h vm beta1 beta2 kappa Omega = 0 ↔
      Omega = effectiveDispersionOmega sigma0Bar gammaBar h vm beta1 beta2 kappa := by
  have hd1 : 0 < 1 + h ^ 2 * beta1 * kappa ^ 2 := by positivity
  have hd2 : 0 < gammaBar + h ^ 2 * gammaBar * beta1 * kappa ^ 2 :=
    add_pos_of_pos_of_nonneg hγ (by positivity)
  have hd1' : 1 + h ^ 2 * beta1 * kappa ^ 2 ≠ 0 := hd1.ne'
  have hd2' : gammaBar + h ^ 2 * gammaBar * beta1 * kappa ^ 2 ≠ 0 := hd2.ne'
  have hcoef_ne : Complex.I * (gammaBar : ℂ) * (1 + h ^ 2 * beta1 * kappa ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hγ.ne'))
      (by exact_mod_cast hd1')
  have hroot : effectiveDispersionPoly sigma0Bar gammaBar h vm beta1 beta2 kappa
      (effectiveDispersionOmega sigma0Bar gammaBar h vm beta1 beta2 kappa) = 0 := by
    rw [effectiveDispersionPoly_def]
    apply Complex.ext
    · simp [← Complex.ofReal_pow]; field_simp; ring
    · simp [← Complex.ofReal_pow]; field_simp; ring
  constructor
  · intro h0
    have hroot' := hroot
    rw [effectiveDispersionPoly_def] at h0 hroot'
    have hdiff : Complex.I * (gammaBar : ℂ) * (1 + h ^ 2 * beta1 * kappa ^ 2) *
        (Omega - effectiveDispersionOmega sigma0Bar gammaBar h vm beta1 beta2 kappa) = 0 := by
      linear_combination h0 - hroot'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hcoef_ne)
  · rintro rfl; exact hroot

/-- Strict temporal attenuation $\Im(\Omega) > 0$ for $\kappa \neq 0$ (`\eqref{eq:DD_order2}`,
L823). -/
theorem effectiveDispersionOmega_im_pos {sigma0Bar gammaBar h vm beta1 beta2 kappa : ℝ}
    (hσ0 : 0 < sigma0Bar) (hγ : 0 < gammaBar) (hβ1 : 0 ≤ beta1) (hβ2 : 0 ≤ beta2)
    (hk : kappa ≠ 0) :
    0 < (effectiveDispersionOmega sigma0Bar gammaBar h vm beta1 beta2 kappa).im := by
  rw [effectiveDispersionOmega_im]
  exact div_pos
    (mul_pos (add_pos_of_pos_of_nonneg hσ0 (by positivity)) (sq_pos_of_ne_zero hk))
    (add_pos_of_pos_of_nonneg hγ (by positivity))

/-- Oddness of $\Re(\Omega)$ under $\kappa \mapsto -\kappa$ (L828). -/
theorem effectiveDispersionOmega_re_neg (sigma0Bar gammaBar h vm beta1 beta2 kappa : ℝ) :
    (effectiveDispersionOmega sigma0Bar gammaBar h vm beta1 beta2 (-kappa)).re =
      -(effectiveDispersionOmega sigma0Bar gammaBar h vm beta1 beta2 kappa).re := by
  rw [effectiveDispersionOmega_re, effectiveDispersionOmega_re]; ring

/-- Evenness of $\Im(\Omega)$ under $\kappa \mapsto -\kappa$. -/
theorem effectiveDispersionOmega_im_neg (sigma0Bar gammaBar h vm beta1 beta2 kappa : ℝ) :
    (effectiveDispersionOmega sigma0Bar gammaBar h vm beta1 beta2 (-kappa)).im =
      (effectiveDispersionOmega sigma0Bar gammaBar h vm beta1 beta2 kappa).im := by
  rw [effectiveDispersionOmega_im, effectiveDispersionOmega_im]; ring

/-- Non-reciprocal propagation $\Re(\Omega) \neq 0$ when $v_m \neq 0$, $h \neq 0$, $\beta_1 > 0$,
and $\kappa \neq 0$ (`\eqref{eq:DD_order2}`, L822 & L828). -/
theorem effectiveDispersionOmega_re_ne_zero {sigma0Bar gammaBar h vm beta1 beta2 kappa : ℝ}
    (hvm : vm ≠ 0) (hh : h ≠ 0) (hβ1 : 0 < beta1) (hk : kappa ≠ 0) :
    (effectiveDispersionOmega sigma0Bar gammaBar h vm beta1 beta2 kappa).re ≠ 0 := by
  rw [effectiveDispersionOmega_re]
  have hd : 0 < 1 + h ^ 2 * beta1 * kappa ^ 2 := by positivity
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hvm) (pow_ne_zero 2 hh))
      hβ1.ne') (pow_ne_zero 3 hk))
    hd.ne'

/-- Group velocity formula for $\Re'(\Omega(\kappa))$ (L828: $\Re'(\Omega)$ has the same sign as
$v_m$ for $\kappa \neq 0$). -/
theorem effectiveDispersionOmega_re_hasDerivAt {sigma0Bar gammaBar h vm beta1 beta2 kappa : ℝ}
    (hβ1 : 0 ≤ beta1) :
    HasDerivAt (fun k ↦ (effectiveDispersionOmega sigma0Bar gammaBar h vm beta1 beta2 k).re)
      (2 * vm * h ^ 2 * beta1 * kappa ^ 2 * (3 + h ^ 2 * beta1 * kappa ^ 2) /
        (1 + h ^ 2 * beta1 * kappa ^ 2) ^ 2)
      kappa := by
  have hd : 1 + h ^ 2 * beta1 * kappa ^ 2 ≠ 0 :=
    (by positivity : 0 < 1 + h ^ 2 * beta1 * kappa ^ 2).ne'
  have hnum : HasDerivAt (fun k : ℝ ↦ 2 * vm * h ^ 2 * beta1 * k ^ 3)
      (2 * vm * h ^ 2 * beta1 * (3 * kappa ^ 2)) kappa := by
    convert ((hasDerivAt_id' kappa).pow 3).const_mul (2 * vm * h ^ 2 * beta1) using 1
    ring
  have hden : HasDerivAt (fun k : ℝ ↦ 1 + h ^ 2 * beta1 * k ^ 2)
      (h ^ 2 * beta1 * (2 * kappa)) kappa := by
    convert (((hasDerivAt_id' kappa).pow 2).const_mul (h ^ 2 * beta1)).const_add 1 using 1
    ring
  rw [show (fun k ↦ (effectiveDispersionOmega sigma0Bar gammaBar h vm beta1 beta2 k).re) =
    fun k ↦ 2 * vm * h ^ 2 * beta1 * k ^ 3 / (1 + h ^ 2 * beta1 * k ^ 2) from
    funext (effectiveDispersionOmega_re sigma0Bar gammaBar h vm beta1 beta2)]
  convert hnum.div hden hd using 1
  field_simp; ring

/-- Leading-order reduction at $h = 0$ (L827): $\Re(\Omega) = 0$ and
$\Im(\Omega) = \frac{\bar\sigma_0}{\bar\gamma}\kappa^2$. -/
theorem effectiveDispersionOmega_zero_h (sigma0Bar : ℝ) {gammaBar : ℝ} (hγ : gammaBar ≠ 0)
    (vm beta1 beta2 kappa : ℝ) :
    (effectiveDispersionOmega sigma0Bar gammaBar 0 vm beta1 beta2 kappa).re = 0 ∧
      (effectiveDispersionOmega sigma0Bar gammaBar 0 vm beta1 beta2 kappa).im =
        sigma0Bar / gammaBar * kappa ^ 2 := by
  rw [effectiveDispersionOmega_re, effectiveDispersionOmega_im]
  refine ⟨by simp, ?_⟩
  field_simp [hγ]; ring

end EffectiveDispersion

end Papers.arxiv_2407_08456
