module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samardhi Yadav, Vishal Vaibhav,
   "Transparent boundary condition and its high frequency approximation for the Schr\"odinger
   equation on a rectangular computational domain", arXiv:2405.16291 (v1),
   https://arxiv.org/abs/2405.16291v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Rectangular Domain, Continuous TBCs, High-Frequency Corner Conditions, and Padé ODEs

Formalizes Sections 1 and 2 of Samardhi Yadav and Vishal Vaibhav, *"Transparent boundary condition
and its high frequency approximation for the Schrödinger equation on a rectangular computational
domain"* (`arXiv:2405.16291v1`), under standard Lean axioms.

## Main declarations

* `RectDomain`, `RectDomain.IsNonDegenerate`, `RectDomain.interiorSet`, `RectDomain.exteriorSet`,
  `RectDomain.gammaL`, `RectDomain.gammaR`, `RectDomain.gammaB`, `RectDomain.gammaT`,
  `RectDomain.cornerRT`, `RectDomain.cornerRB`, `RectDomain.cornerLT`, `RectDomain.cornerLB`,
  `RectDomain.cornerSet`, `RectDomain.normalDerivX1`, `RectDomain.normalDerivX2`,
  `integral_sq_norm_split_rect`: rectangular computational domain
  $\Omega_i = (x_l, x_r) \times (x_b, x_t)$, boundary segments, corners, signed outward normal
  derivatives, and $L^2(\mathbb{R}^2)$ orthogonal integral splitting.
* `phaseNegPiFour`, `phasePosPiFour`, `schrodingerOp2D`, `schrodinger1DKernel`,
  `tbcInvHalfOperator`, `halfTimeIntegral`, `halfTimeDeriv`: phase factors $e^{\mp i\pi/4}$,
  free 2D Schrödinger operator, 1D continuous TBC kernel $\mathcal{G}(s, t)$, nonlocal TBC
  integral operator, and $\mathbb{C}$-linear half-order temporal Riemann–Liouville operators
  $\partial_t^{-1/2}$ and $\partial_t^{1/2}$ built on `MeasureTheory.riemannLiouvilleIntegral` and
  `MeasureTheory.riemannLiouvilleDeriv`.
* `binomNegHalfCoeff`, `binomPosHalfCoeff`, `gamma_three_halves`, `gamma_five_halves`,
  `laplace_rpow_eq_gamma_div`, `one_add_cpow_neg_half_hasFPowerSeriesOnBall`,
  `one_add_cpow_pos_half_hasFPowerSeriesOnBall`, `hfBoundaryOp1`, `hfBoundaryOp2`,
  `hfCornerOp`, `hfCornerElimination`, `hfCornerElimination_corners`,
  `hfBoundaryIntegrationByParts_top_right`: Section 2.1 high-frequency binomial asymptotics,
  Gamma/Laplace evaluations, top-right boundary integration by parts, and exact corner elimination
  yielding the corner condition
  $\partial_{n_1} u + \partial_{n_2} u + \frac{3}{2} e^{-i\pi/4} \partial_t^{1/2} u = 0$.
* `IsTwoTimeTBCField`, `isTwoTimeTBCField_iff`, `isTwoTimeTBCField_zero`:
  Section 2.2 two-time auxiliary field $\varphi(x_1, x_2, \tau_1, \tau_2)$ and corner TBCs.
* `padeTheta`, `padeEta`, `padeB0`, `padeBk`, `padeSqrtApprox`, `padeDk`, `padeD0`,
  `padeInvSqrtApprox`, `padeInvSqrtApprox_eq_div`, `padeAuxIntegral1`, `padeAuxIntegral2`,
  `padeCornerPsi12`, `padeCornerPsi21`, `hasDerivAt_padeAuxIntegral1`,
  `hasDerivAt_padeAuxIntegral2`, `padeCornerPsi_transpose_eq`: Section 2.3 and Section 4.2
  diagonal Padé rational approximants $R_K^{(1/2)}(z)$ and $R_K^{(-1/2)}(z)$, positivity and
  exact evaluations, continuous exponential-convolution auxiliary integrals satisfying the
  first-order Padé ODEs, and the Fubini corner transpose symmetry
  $\psi_{k,k',a_1,a_2}(\tau_1,\tau_2) = \psi_{k',k,a_2,a_1}(\tau_1,\tau_2)$.

## Source correspondence

* `fse2d_sq_lb_v1.tex`, Section 1 & Section 2 (lines 253–830),
  plus reciprocal Padé coefficients `\eqref{eq:sqrt-pade1}` (lines 1298–1305).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Interval Real Topology

namespace Papers.arxiv_2405_16291

/-! ### Section 1 & 2 Preamble: Rectangular Computational Domain and Geometry -/

/-- Rectangular computational domain $\Omega_i = (x_l, x_r) \times (x_b, x_t)$ in $\mathbb{R}^2$
with boundary segments parallel to the coordinate axes. -/
@[ext]
structure RectDomain where
  /-- Left horizontal coordinate $x_l$. -/
  xL : ℝ
  /-- Right horizontal coordinate $x_r$. -/
  xR : ℝ
  /-- Bottom vertical coordinate $x_b$. -/
  xB : ℝ
  /-- Top vertical coordinate $x_t$. -/
  xT : ℝ

/-- Non-degeneracy predicate $x_l < x_r \wedge x_b < x_t$ for a rectangular domain $\Omega_i$. -/
def RectDomain.IsNonDegenerate (d : RectDomain) : Prop :=
  d.xL < d.xR ∧ d.xB < d.xT

@[simp, grind =]
theorem RectDomain.isNonDegenerate_iff (d : RectDomain) :
    d.IsNonDegenerate ↔ d.xL < d.xR ∧ d.xB < d.xT :=
  Iff.rfl

/-- Interior rectangular domain $\Omega_i = (x_l, x_r) \times (x_b, x_t)$. -/
def RectDomain.interiorSet (d : RectDomain) : Set (ℝ × ℝ) :=
  Ioo d.xL d.xR ×ˢ Ioo d.xB d.xT

/-- Closed rectangular domain $\overline{\Omega}_i = [x_l, x_r] \times [x_b, x_t]$. -/
def RectDomain.closedSet (d : RectDomain) : Set (ℝ × ℝ) :=
  Icc d.xL d.xR ×ˢ Icc d.xB d.xT

/-- Exterior domain $\Omega_e = \mathbb{R}^2 \setminus \overline{\Omega}_i$. -/
def RectDomain.exteriorSet (d : RectDomain) : Set (ℝ × ℝ) :=
  (d.closedSet)ᶜ

/-- Left boundary segment $\Gamma_l = \{x_l\} \times [x_b, x_t]$. -/
def RectDomain.gammaL (d : RectDomain) : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | x.1 = d.xL ∧ x.2 ∈ Icc d.xB d.xT}

/-- Right boundary segment $\Gamma_r = \{x_r\} \times [x_b, x_t]$. -/
def RectDomain.gammaR (d : RectDomain) : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | x.1 = d.xR ∧ x.2 ∈ Icc d.xB d.xT}

/-- Bottom boundary segment $\Gamma_b = [x_l, x_r] \times \{x_b\}$. -/
def RectDomain.gammaB (d : RectDomain) : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | x.1 ∈ Icc d.xL d.xR ∧ x.2 = d.xB}

/-- Top boundary segment $\Gamma_t = [x_l, x_r] \times \{x_t\}$. -/
def RectDomain.gammaT (d : RectDomain) : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | x.1 ∈ Icc d.xL d.xR ∧ x.2 = d.xT}

/-- Top-right corner $\Gamma_{rt} = (x_r, x_t)$. -/
def RectDomain.cornerRT (d : RectDomain) : ℝ × ℝ := (d.xR, d.xT)

/-- Bottom-right corner $\Gamma_{rb} = (x_r, x_b)$. -/
def RectDomain.cornerRB (d : RectDomain) : ℝ × ℝ := (d.xR, d.xB)

/-- Top-left corner $\Gamma_{lt} = (x_l, x_t)$. -/
def RectDomain.cornerLT (d : RectDomain) : ℝ × ℝ := (d.xL, d.xT)

/-- Bottom-left corner $\Gamma_{lb} = (x_l, x_b)$. -/
def RectDomain.cornerLB (d : RectDomain) : ℝ × ℝ := (d.xL, d.xB)

/-- Set of all four corners $\Gamma_C = \{\Gamma_{rt}, \Gamma_{rb}, \Gamma_{lt}, \Gamma_{lb}\}$. -/
def RectDomain.cornerSet (d : RectDomain) : Set (ℝ × ℝ) :=
  {d.cornerRT, d.cornerRB, d.cornerLT, d.cornerLB}

@[simp, grind =]
theorem RectDomain.mem_interiorSet_iff (d : RectDomain) (x : ℝ × ℝ) :
    x ∈ d.interiorSet ↔ x.1 ∈ Ioo d.xL d.xR ∧ x.2 ∈ Ioo d.xB d.xT :=
  Iff.rfl

@[simp, grind =]
theorem RectDomain.mem_closedSet_iff (d : RectDomain) (x : ℝ × ℝ) :
    x ∈ d.closedSet ↔ x.1 ∈ Icc d.xL d.xR ∧ x.2 ∈ Icc d.xB d.xT :=
  Iff.rfl

@[simp, grind =]
theorem RectDomain.mem_exteriorSet_iff (d : RectDomain) (x : ℝ × ℝ) :
    x ∈ d.exteriorSet ↔ ¬(x.1 ∈ Icc d.xL d.xR ∧ x.2 ∈ Icc d.xB d.xT) :=
  Iff.rfl

theorem RectDomain.interiorSet_subset_closedSet (d : RectDomain) :
    d.interiorSet ⊆ d.closedSet :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem RectDomain.closedSet_eq_closure_interiorSet (d : RectDomain) (hd : d.IsNonDegenerate) :
    closure d.interiorSet = d.closedSet := by
  rw [RectDomain.interiorSet, RectDomain.closedSet, closure_prod_eq,
    closure_Ioo hd.1.ne, closure_Ioo hd.2.ne]

theorem RectDomain.gammaR_inter_gammaT (d : RectDomain) (hd : d.IsNonDegenerate) :
    d.gammaR ∩ d.gammaT = {d.cornerRT} := by
  ext ⟨x1, x2⟩
  simp only [RectDomain.gammaR, RectDomain.gammaT, RectDomain.cornerRT, mem_inter_iff,
    mem_ofPred_eq, mem_Icc, mem_singleton_iff, Prod.mk.injEq]
  refine ⟨fun ⟨⟨rfl, _⟩, ⟨_, rfl⟩⟩ ↦ ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, hd.2.le, le_rfl⟩, ⟨hd.1.le, le_rfl⟩, rfl⟩

theorem RectDomain.gammaR_inter_gammaB (d : RectDomain) (hd : d.IsNonDegenerate) :
    d.gammaR ∩ d.gammaB = {d.cornerRB} := by
  ext ⟨x1, x2⟩
  simp only [RectDomain.gammaR, RectDomain.gammaB, RectDomain.cornerRB, mem_inter_iff,
    mem_ofPred_eq, mem_Icc, mem_singleton_iff, Prod.mk.injEq]
  refine ⟨fun ⟨⟨rfl, _⟩, ⟨_, rfl⟩⟩ ↦ ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, le_rfl, hd.2.le⟩, ⟨hd.1.le, le_rfl⟩, rfl⟩

theorem RectDomain.gammaL_inter_gammaT (d : RectDomain) (hd : d.IsNonDegenerate) :
    d.gammaL ∩ d.gammaT = {d.cornerLT} := by
  ext ⟨x1, x2⟩
  simp only [RectDomain.gammaL, RectDomain.gammaT, RectDomain.cornerLT, mem_inter_iff,
    mem_ofPred_eq, mem_Icc, mem_singleton_iff, Prod.mk.injEq]
  refine ⟨fun ⟨⟨rfl, _⟩, ⟨_, rfl⟩⟩ ↦ ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, hd.2.le, le_rfl⟩, ⟨le_rfl, hd.1.le⟩, rfl⟩

theorem RectDomain.gammaL_inter_gammaB (d : RectDomain) (hd : d.IsNonDegenerate) :
    d.gammaL ∩ d.gammaB = {d.cornerLB} := by
  ext ⟨x1, x2⟩
  simp only [RectDomain.gammaL, RectDomain.gammaB, RectDomain.cornerLB, mem_inter_iff,
    mem_ofPred_eq, mem_Icc, mem_singleton_iff, Prod.mk.injEq]
  refine ⟨fun ⟨⟨rfl, _⟩, ⟨_, rfl⟩⟩ ↦ ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, le_rfl, hd.2.le⟩, ⟨le_rfl, hd.1.le⟩, rfl⟩

/-- Signed outward normal derivative $\sigma \partial_{x_1} u$ along $x_1$ (`σ = 1` on $\Gamma_r$,
`σ = -1` on $\Gamma_l$). -/
noncomputable def RectDomain.normalDerivX1 (σ : ℝ)
    (u : (ℝ × ℝ) → ℝ → ℂ) (x : ℝ × ℝ) (t : ℝ) : ℂ :=
  (σ : ℂ) * deriv (fun y1 ↦ u (y1, x.2) t) x.1

/-- Explicit unfolding of `RectDomain.normalDerivX1`. -/
theorem RectDomain.normalDerivX1_def (σ : ℝ) (u : (ℝ × ℝ) → ℝ → ℂ) (x : ℝ × ℝ) (t : ℝ) :
    RectDomain.normalDerivX1 σ u x t =
      (σ : ℂ) * deriv (fun y1 ↦ u (y1, x.2) t) x.1 :=
  rfl

@[simp, grind =]
theorem RectDomain.normalDerivX1_one (u : (ℝ × ℝ) → ℝ → ℂ) (x : ℝ × ℝ) (t : ℝ) :
    RectDomain.normalDerivX1 1 u x t = deriv (fun y1 ↦ u (y1, x.2) t) x.1 := by
  simp [RectDomain.normalDerivX1_def]

@[simp, grind =]
theorem RectDomain.normalDerivX1_neg_one (u : (ℝ × ℝ) → ℝ → ℂ) (x : ℝ × ℝ) (t : ℝ) :
    RectDomain.normalDerivX1 (-1) u x t = -deriv (fun y1 ↦ u (y1, x.2) t) x.1 := by
  simp [RectDomain.normalDerivX1_def]

/-- Signed outward normal derivative $\sigma \partial_{x_2} u$ along $x_2$ (`σ = 1` on $\Gamma_t$,
`σ = -1` on $\Gamma_b$). -/
noncomputable def RectDomain.normalDerivX2 (σ : ℝ)
    (u : (ℝ × ℝ) → ℝ → ℂ) (x : ℝ × ℝ) (t : ℝ) : ℂ :=
  (σ : ℂ) * deriv (fun y2 ↦ u (x.1, y2) t) x.2

/-- Explicit unfolding of `RectDomain.normalDerivX2`. -/
theorem RectDomain.normalDerivX2_def (σ : ℝ) (u : (ℝ × ℝ) → ℝ → ℂ) (x : ℝ × ℝ) (t : ℝ) :
    RectDomain.normalDerivX2 σ u x t =
      (σ : ℂ) * deriv (fun y2 ↦ u (x.1, y2) t) x.2 :=
  rfl

@[simp, grind =]
theorem RectDomain.normalDerivX2_one (u : (ℝ × ℝ) → ℝ → ℂ) (x : ℝ × ℝ) (t : ℝ) :
    RectDomain.normalDerivX2 1 u x t = deriv (fun y2 ↦ u (x.1, y2) t) x.2 := by
  simp [RectDomain.normalDerivX2_def]

@[simp, grind =]
theorem RectDomain.normalDerivX2_neg_one (u : (ℝ × ℝ) → ℝ → ℂ) (x : ℝ × ℝ) (t : ℝ) :
    RectDomain.normalDerivX2 (-1) u x t = -deriv (fun y2 ↦ u (x.1, y2) t) x.2 := by
  simp [RectDomain.normalDerivX2_def]

/-- Orthogonal $L^2(\mathbb{R}^2)$ splitting $\int_{\mathbb{R}^2} |u|^2 = \int_{\Omega_i} |u|^2 +
\int_{\Omega_e} |u|^2$ for any function $u$ with $|u|^2$ integrable on $\mathbb{R}^2$. -/
theorem integral_sq_norm_split_rect (d : RectDomain) {u : (ℝ × ℝ) → ℂ}
    (hu : Integrable (fun x : ℝ × ℝ ↦ ‖u x‖ ^ 2) volume) :
    ∫ x : ℝ × ℝ, ‖u x‖ ^ 2 =
      (∫ x in d.interiorSet, ‖u x‖ ^ 2) + ∫ x in d.exteriorSet, ‖u x‖ ^ 2 := by
  have hclosed_meas : MeasurableSet d.closedSet :=
    measurableSet_Icc.prod measurableSet_Icc
  have hsplit : (∫ x in d.closedSet, ‖u x‖ ^ 2) + ∫ x in d.exteriorSet, ‖u x‖ ^ 2 =
      ∫ x : ℝ × ℝ, ‖u x‖ ^ 2 := by
    simpa [RectDomain.exteriorSet] using integral_add_compl hclosed_meas hu
  have h_ae : d.interiorSet =ᵐ[volume] d.closedSet := by
    rw [RectDomain.interiorSet, RectDomain.closedSet, Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  rw [← hsplit, setIntegral_congr_set h_ae]

/-! ### Phase Factors, Free 2D Schrödinger Operator, TBC Kernel, and Half-Order Operators -/

/-- Phase factor $e^{-i\pi/4} = \frac{\sqrt{2}}{2}(1 - i)$ appearing in Schrödinger TBCs. -/
noncomputable def phaseNegPiFour : ℂ :=
  Complex.exp (-Complex.I * Real.pi / 4)

/-- Conjugate phase factor $e^{i\pi/4} = \frac{\sqrt{2}}{2}(1 + i)$. -/
noncomputable def phasePosPiFour : ℂ :=
  Complex.exp (Complex.I * Real.pi / 4)

lemma phaseNegPiFour_def : phaseNegPiFour = Complex.exp (-Complex.I * Real.pi / 4) := rfl

lemma phasePosPiFour_def : phasePosPiFour = Complex.exp (Complex.I * Real.pi / 4) := rfl

@[simp, grind =]
theorem phaseNegPiFour_mul_phasePosPiFour : phaseNegPiFour * phasePosPiFour = 1 := by
  rw [phaseNegPiFour_def, phasePosPiFour_def, ← Complex.exp_add]
  have h0 : -Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 = 0 := by ring
  rw [h0, Complex.exp_zero]

@[simp, grind =]
theorem phasePosPiFour_mul_phaseNegPiFour : phasePosPiFour * phaseNegPiFour = 1 := by
  rw [mul_comm, phaseNegPiFour_mul_phasePosPiFour]

theorem phaseNegPiFour_ne_zero : phaseNegPiFour ≠ 0 :=
  Complex.exp_ne_zero _

theorem phasePosPiFour_ne_zero : phasePosPiFour ≠ 0 :=
  Complex.exp_ne_zero _

@[simp, grind =]
theorem phaseNegPiFour_sq : phaseNegPiFour ^ 2 = -Complex.I := by
  rw [phaseNegPiFour_def, sq, ← Complex.exp_add]
  have harg : -Complex.I * ↑Real.pi / 4 + -Complex.I * ↑Real.pi / 4 =
      (-Real.pi / 2 : ℂ) * Complex.I := by ring
  rw [harg, Complex.exp_neg_pi_div_two_mul_I]

@[simp, grind =]
theorem phasePosPiFour_sq : phasePosPiFour ^ 2 = Complex.I := by
  rw [phasePosPiFour_def, sq, ← Complex.exp_add]
  have harg : Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 =
      (Real.pi / 2 : ℂ) * Complex.I := by ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

theorem phaseNegPiFour_eq_inv_phasePosPiFour : phaseNegPiFour = phasePosPiFour⁻¹ :=
  eq_inv_of_mul_eq_one_left phaseNegPiFour_mul_phasePosPiFour

theorem phasePosPiFour_eq_inv_phaseNegPiFour : phasePosPiFour = phaseNegPiFour⁻¹ :=
  eq_inv_of_mul_eq_one_left phasePosPiFour_mul_phaseNegPiFour

/-- Key algebraic identity in the high-frequency corner derivation:
$i e^{i\pi/4} = -e^{-i\pi/4}$. -/
@[simp, grind =]
theorem I_mul_phasePosPiFour : Complex.I * phasePosPiFour = -phaseNegPiFour := by
  have h := phaseNegPiFour_sq
  calc Complex.I * phasePosPiFour
      = -(phaseNegPiFour ^ 2) * phasePosPiFour := by rw [h]; ring
    _ = -phaseNegPiFour * (phaseNegPiFour * phasePosPiFour) := by ring
    _ = -phaseNegPiFour := by rw [phaseNegPiFour_mul_phasePosPiFour, mul_one]

/-- Dual identity $-i e^{-i\pi/4} = -e^{i\pi/4}$. -/
@[grind =]
theorem neg_I_mul_phaseNegPiFour : -Complex.I * phaseNegPiFour = -phasePosPiFour := by
  have h := phasePosPiFour_sq
  calc -Complex.I * phaseNegPiFour
      = -(phasePosPiFour ^ 2) * phaseNegPiFour := by rw [h]
    _ = -phasePosPiFour * (phasePosPiFour * phaseNegPiFour) := by ring
    _ = -phasePosPiFour := by rw [phasePosPiFour_mul_phaseNegPiFour, mul_one]

/-- Explicit Cartesian form $e^{-i\pi/4} = \frac{\sqrt{2}}{2}(1 - i)$. -/
theorem phaseNegPiFour_eq_sqrt_two_div_two :
    phaseNegPiFour = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I) := by
  rw [phaseNegPiFour_def,
    show -Complex.I * ↑Real.pi / 4 = (((-(Real.pi / 4) : ℝ) : ℂ)) * Complex.I by
      rw [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; ring

/-- Explicit Cartesian form $e^{i\pi/4} = \frac{\sqrt{2}}{2}(1 + i)$. -/
theorem phasePosPiFour_eq_sqrt_two_div_two :
    phasePosPiFour = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
  rw [phasePosPiFour_def,
    show Complex.I * ↑Real.pi / 4 = (((Real.pi / 4 : ℝ) : ℂ)) * Complex.I by
      rw [Complex.ofReal_div, Complex.ofReal_ofNat]; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; ring

/-- Free 2D Schrödinger differential operator $(i\partial_t + \partial_{x_1}^2 +
\partial_{x_2}^2) u(\mathbf{x}, t)$. -/
noncomputable def schrodingerOp2D (u : (ℝ × ℝ) → ℝ → ℂ) (x : ℝ × ℝ) (t : ℝ) : ℂ :=
  Complex.I * deriv (fun τ ↦ u x τ) t +
    (deriv (fun y1 ↦ deriv (fun z1 ↦ u (z1, x.2) t) y1) x.1 +
      deriv (fun y2 ↦ deriv (fun z2 ↦ u (x.1, z2) t) y2) x.2)

/-- Explicit unfolding of `schrodingerOp2D`. -/
theorem schrodingerOp2D_def (u : (ℝ × ℝ) → ℝ → ℂ) (x : ℝ × ℝ) (t : ℝ) :
    schrodingerOp2D u x t =
      Complex.I * deriv (fun τ ↦ u x τ) t +
        (deriv (fun y1 ↦ deriv (fun z1 ↦ u (z1, x.2) t) y1) x.1 +
          deriv (fun y2 ↦ deriv (fun z2 ↦ u (x.1, z2) t) y2) x.2) :=
  rfl

/-- Evaluation rule for `schrodingerOp2D`. -/
@[simp, grind =]
theorem schrodingerOp2D_apply (u : (ℝ × ℝ) → ℝ → ℂ) (x : ℝ × ℝ) (t : ℝ) :
    schrodingerOp2D u x t =
      Complex.I * deriv (fun τ ↦ u x τ) t +
        (deriv (fun y1 ↦ deriv (fun z1 ↦ u (z1, x.2) t) y1) x.1 +
          deriv (fun y2 ↦ deriv (fun z2 ↦ u (x.1, z2) t) y2) x.2) :=
  rfl

/-- 1D free Schrödinger Green kernel $\mathcal{G}(s, t) = \frac{e^{-i\pi/4}}{\sqrt{4\pi t}}
\exp\left(i \frac{s^2}{4t}\right)$, guarded by $0$ when $t \le 0$. -/
noncomputable def schrodinger1DKernel (s t : ℝ) : ℂ :=
  if 0 < t then
    (phaseNegPiFour / ((Real.sqrt (4 * Real.pi * t) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((s ^ 2 / (4 * t) : ℝ) : ℂ))
  else 0

lemma schrodinger1DKernel_of_pos {s t : ℝ} (ht : 0 < t) :
    schrodinger1DKernel s t =
      (phaseNegPiFour / ((Real.sqrt (4 * Real.pi * t) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((s ^ 2 / (4 * t) : ℝ) : ℂ)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

lemma schrodinger1DKernel_of_nonpos {s t : ℝ} (ht : t ≤ 0) :
    schrodinger1DKernel s t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

theorem norm_schrodinger1DKernel {s t : ℝ} (ht : 0 < t) :
    ‖schrodinger1DKernel s t‖ = (Real.sqrt (4 * Real.pi * t))⁻¹ := by
  rw [schrodinger1DKernel_of_pos ht, norm_mul, norm_div]
  have h1 : ‖phaseNegPiFour‖ = 1 := by
    rw [phaseNegPiFour_def,
      show -Complex.I * ↑Real.pi / 4 = (((-(Real.pi / 4) : ℝ) : ℂ)) * Complex.I by
        rw [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]; ring,
      Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖Complex.exp (Complex.I * ((s ^ 2 / (4 * t) : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
  have hsqrt : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  rw [h1, h2, mul_one, Complex.norm_real, Real.norm_of_nonneg hsqrt.le, one_div]

/-- Nonlocal spatio-temporal integral operator
$(\partial_t - i\partial_\xi^2)^{-1/2} f(\xi, t) =
\frac{1}{\sqrt{\pi}} \int_0^t \int_{\mathbb{R}} f(\xi', \tau)
\frac{\mathcal{G}(\xi - \xi', t - \tau)}{\sqrt{t - \tau}}\,\mathrm{d}\xi'\,\mathrm{d}\tau$
from `\eqref{eq:Op-ISP-TBC}`. -/
noncomputable def tbcInvHalfOperator (f : ℝ → ℝ → ℂ) (ξ t : ℝ) : ℂ :=
  (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
    ∫ τ in Ioo 0 t, (∫ ξ' : ℝ, f ξ' τ * schrodinger1DKernel (ξ - ξ') (t - τ)) /
      ((Real.sqrt (t - τ) : ℝ) : ℂ)

lemma tbcInvHalfOperator_def (f : ℝ → ℝ → ℂ) (ξ t : ℝ) :
    tbcInvHalfOperator f ξ t =
      (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
        ∫ τ in Ioo 0 t, (∫ ξ' : ℝ, f ξ' τ * schrodinger1DKernel (ξ - ξ') (t - τ)) /
          ((Real.sqrt (t - τ) : ℝ) : ℂ) :=
  rfl

/-- Half-order left-sided Riemann–Liouville fractional temporal integral $\partial_t^{-1/2} f(t)$
anchored at $t = 0$, built directly on `MeasureTheory.riemannLiouvilleIntegral`. -/
noncomputable def halfTimeIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (t : ℝ) : E :=
  riemannLiouvilleIntegral (1 / 2) 0 f t

/-- Half-order left-sided Riemann–Liouville fractional temporal derivative $\partial_t^{1/2} f(t)
= \frac{\mathrm{d}}{\mathrm{d}t} \partial_t^{-1/2} f(t)$ anchored at $t = 0$, built on
`MeasureTheory.riemannLiouvilleDeriv`. -/
noncomputable def halfTimeDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (t : ℝ) : E :=
  riemannLiouvilleDeriv (1 / 2) 0 f t

lemma halfTimeIntegral_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (t : ℝ) :
    halfTimeIntegral f t = riemannLiouvilleIntegral (1 / 2) 0 f t :=
  rfl

lemma halfTimeDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (t : ℝ) :
    halfTimeDeriv f t = riemannLiouvilleDeriv (1 / 2) 0 f t :=
  rfl

theorem halfTimeDeriv_eq_deriv_halfTimeIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (t : ℝ) :
    halfTimeDeriv f t = deriv (halfTimeIntegral f) t := by
  rw [halfTimeDeriv_def, riemannLiouvilleDeriv_def,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  rfl

@[simp, grind =]
theorem halfTimeIntegral_zero_at_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : halfTimeIntegral f 0 = 0 :=
  riemannLiouvilleIntegral_same (1 / 2) 0 f

@[simp, grind =]
theorem halfTimeIntegral_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℝ) :
    halfTimeIntegral (0 : ℝ → E) t = 0 :=
  riemannLiouvilleIntegral_zero (1 / 2) 0 t

theorem halfTimeIntegral_of_nonpos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (ht : t ≤ 0) (f : ℝ → E) : halfTimeIntegral f t = 0 :=
  riemannLiouvilleIntegral_of_le ht f

theorem halfTimeIntegral_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} {f g : ℝ → E}
    (hf : RiemannLiouvilleIntegrable (1 / 2) 0 f t)
    (hg : RiemannLiouvilleIntegrable (1 / 2) 0 g t) :
    halfTimeIntegral (f + g) t = halfTimeIntegral f t + halfTimeIntegral g t :=
  riemannLiouvilleIntegral_add hf hg

theorem halfTimeIntegral_const_smul_complex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (c : ℂ) (f : ℝ → E) (t : ℝ) :
    halfTimeIntegral (fun s ↦ c • f s) t = c • halfTimeIntegral f t := by
  rw [halfTimeIntegral_def, riemannLiouvilleIntegral_def, halfTimeIntegral_def,
    riemannLiouvilleIntegral_def, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  rw [smul_comm]

theorem halfTimeIntegral_const_mul_complex (c : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    halfTimeIntegral (fun s ↦ c * f s) t = c * halfTimeIntegral f t :=
  halfTimeIntegral_const_mul_complex_aux c f t
where
  halfTimeIntegral_const_mul_complex_aux (c : ℂ) (f : ℝ → ℂ) (t : ℝ) :
      halfTimeIntegral (fun s ↦ c * f s) t = c * halfTimeIntegral f t :=
    halfTimeIntegral_const_smul_complex c f t

theorem halfTimeDeriv_const_smul_complex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (c : ℂ) (f : ℝ → E) (t : ℝ) :
    halfTimeDeriv (fun s ↦ c • f s) t = c • halfTimeDeriv f t := by
  rw [halfTimeDeriv_eq_deriv_halfTimeIntegral, halfTimeDeriv_eq_deriv_halfTimeIntegral]
  have hfun : halfTimeIntegral (fun s ↦ c • f s) = fun s ↦ c • halfTimeIntegral f s :=
    funext fun s ↦ halfTimeIntegral_const_smul_complex c f s
  rw [hfun]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hd : DifferentiableAt ℝ (halfTimeIntegral f) t
    · exact (hd.hasDerivAt.const_smul c).deriv
    · have hnd : ¬DifferentiableAt ℝ (fun s ↦ c • halfTimeIntegral f s) t := by
        intro hcd
        have h1 : DifferentiableAt ℝ (fun s ↦ c⁻¹ • (c • halfTimeIntegral f s)) t :=
          hcd.const_smul c⁻¹
        have h2 : (fun s ↦ c⁻¹ • (c • halfTimeIntegral f s)) = halfTimeIntegral f := by
          ext s; rw [← mul_smul, inv_mul_cancel₀ hc, one_smul]
        rw [h2] at h1; exact hd h1
      rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd,
        smul_zero]

theorem halfTimeDeriv_const_mul_complex (c : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    halfTimeDeriv (fun s ↦ c * f s) t = c * halfTimeDeriv f t :=
  halfTimeDeriv_const_smul_complex c f t

theorem halfTimeDeriv_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} {f g : ℝ → E}
    (hf : ∀ᶠ y in 𝓝 t, RiemannLiouvilleIntegrable (1 / 2) 0 f y)
    (hg : ∀ᶠ y in 𝓝 t, RiemannLiouvilleIntegrable (1 / 2) 0 g y)
    (hfd : DifferentiableAt ℝ (halfTimeIntegral f) t)
    (hgd : DifferentiableAt ℝ (halfTimeIntegral g) t) :
    halfTimeDeriv (f + g) t = halfTimeDeriv f t + halfTimeDeriv g t := by
  rw [halfTimeDeriv_eq_deriv_halfTimeIntegral, halfTimeDeriv_eq_deriv_halfTimeIntegral,
    halfTimeDeriv_eq_deriv_halfTimeIntegral]
  have hev : halfTimeIntegral (f + g) =ᶠ[𝓝 t]
      fun y ↦ halfTimeIntegral f y + halfTimeIntegral g y := by
    filter_upwards [hf, hg] with y hfy hgy
    exact halfTimeIntegral_add hfy hgy
  rw [hev.deriv_eq]
  exact deriv_add hfd hgd

theorem halfTimeDeriv_halfTimeIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {b t : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 b)) (ht : t ∈ Ioo 0 b) :
    halfTimeDeriv (halfTimeIntegral f) t = f t :=
  riemannLiouvilleDeriv_riemannLiouvilleIntegral (by norm_num) (by norm_num) hf ht

theorem halfTimeIntegral_halfTimeIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {b t : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 b)) (ht : t ∈ Icc 0 b) :
    halfTimeIntegral (halfTimeIntegral f) t = ∫ τ in Ioo 0 t, f τ := by
  rw [halfTimeIntegral_def, show halfTimeIntegral f = riemannLiouvilleIntegral (1 / 2) 0 f from rfl,
    riemannLiouvilleIntegral_riemannLiouvilleIntegral (by norm_num) (by norm_num) hf ht]
  norm_num

theorem halfTimeIntegral_deriv_eq_halfTimeDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {b t : ℝ} {f : ℝ → E}
    (hf : ContDiffOn ℝ 1 f (Icc 0 b)) (ht : t ∈ Ioo 0 b) (hf0 : f 0 = 0) :
    halfTimeIntegral (deriv f) t = halfTimeDeriv f t := by
  have h := riemannLiouvilleDeriv_eq_caputoDeriv_add (α := (1 / 2 : ℝ)) (by norm_num) hf ht
  rw [hf0, smul_zero, add_zero, caputoDeriv_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  exact h.symm

/-! ### Section 2.1: High-Frequency Asymptotics, Laplace Identities, and Corner Condition -/

/-- Taylor coefficient of $(1 + w)^{-1/2} = \sum_{n=0}^\infty \binom{-1/2}{n} w^n$. -/
noncomputable def binomNegHalfCoeff (n : ℕ) : ℝ :=
  Ring.choose (-(1 / 2 : ℝ)) n

/-- Taylor coefficient of $(1 + w)^{1/2} = \sum_{n=0}^\infty \binom{1/2}{n} w^n$. -/
noncomputable def binomPosHalfCoeff (n : ℕ) : ℝ :=
  Ring.choose (1 / 2 : ℝ) n

theorem one_add_cpow_neg_half_hasFPowerSeriesOnBall :
    HasFPowerSeriesOnBall (fun w : ℂ ↦ (1 + w) ^ (-(1 / 2 : ℂ)))
      (binomialSeries ℂ (-(1 / 2 : ℂ))) 0 1 :=
  Complex.one_add_cpow_hasFPowerSeriesOnBall_zero

theorem one_add_cpow_pos_half_hasFPowerSeriesOnBall :
    HasFPowerSeriesOnBall (fun w : ℂ ↦ (1 + w) ^ (1 / 2 : ℂ))
      (binomialSeries ℂ (1 / 2 : ℂ)) 0 1 :=
  Complex.one_add_cpow_hasFPowerSeriesOnBall_zero

theorem hasSum_one_add_rpow_neg_half {w : ℝ} (hw : |w| < 1) :
    HasSum (fun n : ℕ ↦ binomNegHalfCoeff n * w ^ n) ((1 + w) ^ (-(1 / 2 : ℝ))) := by
  have hball : w ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact hw
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -(1 / 2 : ℝ))).hasSum hball
  rw [zero_add] at h
  convert h using 1
  ext n
  rw [binomialSeries_apply, smul_eq_mul, List.ofFn_const, List.prod_replicate, binomNegHalfCoeff]

theorem hasSum_one_add_rpow_pos_half {w : ℝ} (hw : |w| < 1) :
    HasSum (fun n : ℕ ↦ binomPosHalfCoeff n * w ^ n) ((1 + w) ^ (1 / 2 : ℝ)) := by
  have hball : w ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact hw
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℝ))).hasSum hball
  rw [zero_add] at h
  convert h using 1
  ext n
  rw [binomialSeries_apply, smul_eq_mul, List.ofFn_const, List.prod_replicate, binomPosHalfCoeff]

@[simp, grind =]
theorem binomNegHalfCoeff_zero : binomNegHalfCoeff 0 = 1 := by
  simp [binomNegHalfCoeff]

@[simp, grind =]
theorem binomNegHalfCoeff_one : binomNegHalfCoeff 1 = -(1 / 2 : ℝ) := by
  simp [binomNegHalfCoeff]

@[simp, grind =]
theorem binomNegHalfCoeff_two : binomNegHalfCoeff 2 = 3 / 8 := by
  rw [binomNegHalfCoeff, Ring.choose_eq_smul, descPochhammer_succ_right, descPochhammer_one]
  simp [Polynomial.smeval_X_mul, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_one]
  norm_num

@[simp, grind =]
theorem binomPosHalfCoeff_zero : binomPosHalfCoeff 0 = 1 := by
  simp [binomPosHalfCoeff]

@[simp, grind =]
theorem binomPosHalfCoeff_one : binomPosHalfCoeff 1 = 1 / 2 := by
  simp [binomPosHalfCoeff]

@[simp, grind =]
theorem binomPosHalfCoeff_two : binomPosHalfCoeff 2 = -(1 / 8 : ℝ) := by
  rw [binomPosHalfCoeff, Ring.choose_eq_smul, descPochhammer_succ_right, descPochhammer_one]
  simp [Polynomial.smeval_X_mul, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_one]
  norm_num

/-- $\Gamma(3/2) = \frac{1}{2}\sqrt{\pi}$. -/
@[simp, grind =]
theorem gamma_three_halves : Real.Gamma (3 / 2) = 1 / 2 * Real.sqrt Real.pi := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]

/-- $\Gamma(5/2) = \frac{3}{4}\sqrt{\pi}$. -/
@[simp, grind =]
theorem gamma_five_halves : Real.Gamma (5 / 2) = 3 / 4 * Real.sqrt Real.pi := by
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_three_halves]
  ring

/-- Laplace transform power formula $\int_0^\infty t^{\alpha - 1} e^{-r t}\,\mathrm{d}t =
\Gamma(\alpha) r^{-\alpha}$ for $\alpha, r > 0$. -/
theorem laplace_rpow_eq_gamma_div {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    ∫ t : ℝ in Ioi 0, t ^ (α - 1) * Real.exp (-(r * t)) = Real.Gamma α * r ^ (-α) := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hα hr, one_div, Real.inv_rpow hr.le,
    Real.rpow_neg hr.le, mul_comm]

/-- High-frequency boundary operator along horizontal normal $\Gamma_r \cup \Gamma_l$:
$\sigma_1 \partial_{x_1} u + e^{-i\pi/4} \partial_t^{1/2} u - \frac{1}{2} e^{i\pi/4}
\partial_{x_2}^2 \partial_t^{-1/2} u$ from `\eqref{eq:ABC-2D-HF-rect}`
(`σ₁ = 1` on $\Gamma_r$, `σ₁ = -1` on $\Gamma_l$). -/
noncomputable def hfBoundaryOp1 (σ1 : ℝ) (u : (ℝ × ℝ) → ℝ → ℂ)
    (x : ℝ × ℝ) (t : ℝ) : ℂ :=
  RectDomain.normalDerivX1 σ1 u x t +
    phaseNegPiFour * halfTimeDeriv (fun s ↦ u x s) t -
    (1 / 2 : ℂ) * phasePosPiFour *
      deriv (fun x2 ↦ deriv (fun y2 ↦ halfTimeIntegral (fun s ↦ u (x.1, y2) s) t) x2) x.2

/-- High-frequency boundary operator along vertical normal $\Gamma_t \cup \Gamma_b$:
$\sigma_2 \partial_{x_2} u + e^{-i\pi/4} \partial_t^{1/2} u - \frac{1}{2} e^{i\pi/4}
\partial_{x_1}^2 \partial_t^{-1/2} u$ from `\eqref{eq:ABC-2D-HF-rect}`
(`σ₂ = 1` on $\Gamma_t$, `σ₂ = -1` on $\Gamma_b$). -/
noncomputable def hfBoundaryOp2 (σ2 : ℝ) (u : (ℝ × ℝ) → ℝ → ℂ)
    (x : ℝ × ℝ) (t : ℝ) : ℂ :=
  RectDomain.normalDerivX2 σ2 u x t +
    phaseNegPiFour * halfTimeDeriv (fun s ↦ u x s) t -
    (1 / 2 : ℂ) * phasePosPiFour *
      deriv (fun x1 ↦ deriv (fun y1 ↦ halfTimeIntegral (fun s ↦ u (y1, x.2) s) t) x1) x.1

/-- Corner high-frequency boundary operator from `\eqref{eq:2D-SE-HF}`:
$\sigma_1 \partial_{x_1} u + \sigma_2 \partial_{x_2} u +
\frac{3}{2} e^{-i\pi/4} \partial_t^{1/2} u$. -/
noncomputable def hfCornerOp (σ1 σ2 : ℝ) (u : (ℝ × ℝ) → ℝ → ℂ)
    (x : ℝ × ℝ) (t : ℝ) : ℂ :=
  RectDomain.normalDerivX1 σ1 u x t +
    RectDomain.normalDerivX2 σ2 u x t +
    (3 / 2 : ℂ) * phaseNegPiFour * halfTimeDeriv (fun s ↦ u x s) t

/-- Exact corner elimination identity (Section 2.1, lines 548–565): summing the two segment HF
boundary operators and adding $\frac{1}{2} e^{i\pi/4}$ times the $\partial_t^{-1/2}$-integrated
Schrödinger equation yields the exact corner operator
$\sigma_1 \partial_{x_1} u + \sigma_2 \partial_{x_2} u +
\frac{3}{2} e^{-i\pi/4} \partial_t^{1/2} u$. -/
theorem hfCornerOp_eq_sum_hfBoundaryOp_add (σ1 σ2 : ℝ) (u : (ℝ × ℝ) → ℝ → ℂ)
    (x : ℝ × ℝ) (t : ℝ) :
    hfCornerOp σ1 σ2 u x t =
      hfBoundaryOp1 σ1 u x t + hfBoundaryOp2 σ2 u x t +
        (1 / 2 : ℂ) * phasePosPiFour *
          (Complex.I * halfTimeDeriv (fun s ↦ u x s) t +
            (deriv (fun x1 ↦ deriv (fun y1 ↦ halfTimeIntegral (fun s ↦ u (y1, x.2) s) t) x1)
              x.1 +
             deriv (fun x2 ↦ deriv (fun y2 ↦ halfTimeIntegral (fun s ↦ u (x.1, y2) s) t) x2)
              x.2)) := by
  simp only [hfCornerOp, hfBoundaryOp1, hfBoundaryOp2]
  have hphase : phasePosPiFour * Complex.I = -phaseNegPiFour := by
    rw [mul_comm, I_mul_phasePosPiFour]
  ring_nf
  rw [mul_assoc _ phasePosPiFour Complex.I, hphase]
  ring

theorem hfCornerElimination {σ1 σ2 : ℝ} {u : (ℝ × ℝ) → ℝ → ℂ}
    {x : ℝ × ℝ} {t : ℝ}
    (hbc1 : hfBoundaryOp1 σ1 u x t = 0)
    (hbc2 : hfBoundaryOp2 σ2 u x t = 0)
    (hpde : Complex.I * halfTimeDeriv (fun s ↦ u x s) t +
      (deriv (fun x1 ↦ deriv (fun y1 ↦ halfTimeIntegral (fun s ↦ u (y1, x.2) s) t) x1) x.1 +
       deriv (fun x2 ↦ deriv (fun y2 ↦ halfTimeIntegral (fun s ↦ u (x.1, y2) s) t) x2) x.2) =
      0) :
    hfCornerOp σ1 σ2 u x t = 0 := by
  rw [hfCornerOp_eq_sum_hfBoundaryOp_add, hbc1, hbc2, hpde]
  ring

/-- Corner specialization of `hfCornerElimination` to all four rectangular corners
$\Gamma_C = \{\Gamma_{rt}, \Gamma_{rb}, \Gamma_{lt}, \Gamma_{lb}\}$ with outward normal signs
$(1, 1)$, $(1, -1)$, $(-1, 1)$, $(-1, -1)$ as in `\eqref{eq:2D-SE-HF}`. -/
theorem hfCornerElimination_corners (d : RectDomain) {u : (ℝ × ℝ) → ℝ → ℂ} {t : ℝ}
    (hbc1 : ∀ x ∈ d.cornerSet,
      (x.1 = d.xR → hfBoundaryOp1 1 u x t = 0) ∧
      (x.1 = d.xL → hfBoundaryOp1 (-1) u x t = 0))
    (hbc2 : ∀ x ∈ d.cornerSet,
      (x.2 = d.xT → hfBoundaryOp2 1 u x t = 0) ∧
      (x.2 = d.xB → hfBoundaryOp2 (-1) u x t = 0))
    (hpde : ∀ x ∈ d.cornerSet, Complex.I * halfTimeDeriv (fun s ↦ u x s) t +
      (deriv (fun x1 ↦ deriv (fun y1 ↦ halfTimeIntegral (fun s ↦ u (y1, x.2) s) t) x1) x.1 +
       deriv (fun x2 ↦ deriv (fun y2 ↦ halfTimeIntegral (fun s ↦ u (x.1, y2) s) t) x2) x.2) =
      0) :
    hfCornerOp 1 1 u d.cornerRT t = 0 ∧
    hfCornerOp 1 (-1) u d.cornerRB t = 0 ∧
    hfCornerOp (-1) 1 u d.cornerLT t = 0 ∧
    hfCornerOp (-1) (-1) u d.cornerLB t = 0 := by
  have hRT : d.cornerRT ∈ d.cornerSet := by simp [RectDomain.cornerSet]
  have hRB : d.cornerRB ∈ d.cornerSet := by simp [RectDomain.cornerSet]
  have hLT : d.cornerLT ∈ d.cornerSet := by simp [RectDomain.cornerSet]
  have hLB : d.cornerLB ∈ d.cornerSet := by simp [RectDomain.cornerSet]
  exact ⟨hfCornerElimination ((hbc1 _ hRT).1 rfl) ((hbc2 _ hRT).1 rfl) (hpde _ hRT),
    hfCornerElimination ((hbc1 _ hRB).1 rfl) ((hbc2 _ hRB).2 rfl) (hpde _ hRB),
    hfCornerElimination ((hbc1 _ hLT).2 rfl) ((hbc2 _ hLT).1 rfl) (hpde _ hLT),
    hfCornerElimination ((hbc1 _ hLB).2 rfl) ((hbc2 _ hLB).2 rfl) (hpde _ hLB)⟩

/-- Top-right boundary integration by parts from Section 2.1 (lines 524–536):
integrating $\psi \partial_{x_2}^2 (\partial_t^{-1/2} u)$ along $[x_b, x_t]$ at $x_1 = x_r$
and $\psi \partial_{x_1}^2 (\partial_t^{-1/2} u)$ along $[x_l, x_r]$ at $x_2 = x_t$
isolates the corner jump $\psi(x_r, x_t) (\partial_{x_2} + \partial_{x_1})\partial_t^{-1/2} u$. -/
theorem hfBoundaryIntegrationByParts_top_right (d : RectDomain)
    {ψ w : (ℝ × ℝ) → ℂ} {ψ_x1 ψ_x2 w_x1x1 w_x2x2 : (ℝ × ℝ) → ℂ}
    (hψ1 : ∀ x1 ∈ [[d.xL, d.xR]], HasDerivAt (fun y1 ↦ ψ (y1, d.xT)) (ψ_x1 (x1, d.xT)) x1)
    (hψ2 : ∀ x2 ∈ [[d.xB, d.xT]], HasDerivAt (fun y2 ↦ ψ (d.xR, y2)) (ψ_x2 (d.xR, x2)) x2)
    (hw11 : ∀ x1 ∈ [[d.xL, d.xR]],
      HasDerivAt (fun y1 ↦ deriv (fun z1 ↦ w (z1, d.xT)) y1) (w_x1x1 (x1, d.xT)) x1)
    (hw22 : ∀ x2 ∈ [[d.xB, d.xT]],
      HasDerivAt (fun y2 ↦ deriv (fun z2 ↦ w (d.xR, z2)) y2) (w_x2x2 (d.xR, x2)) x2)
    (hψ1_int : IntervalIntegrable (fun x1 ↦ ψ_x1 (x1, d.xT)) volume d.xL d.xR)
    (hψ2_int : IntervalIntegrable (fun x2 ↦ ψ_x2 (d.xR, x2)) volume d.xB d.xT)
    (hw11_int : IntervalIntegrable (fun x1 ↦ w_x1x1 (x1, d.xT)) volume d.xL d.xR)
    (hw22_int : IntervalIntegrable (fun x2 ↦ w_x2x2 (d.xR, x2)) volume d.xB d.xT) :
    (∫ x2 in d.xB..d.xT, ψ (d.xR, x2) * w_x2x2 (d.xR, x2)) +
      (∫ x1 in d.xL..d.xR, ψ (x1, d.xT) * w_x1x1 (x1, d.xT)) =
      ψ d.cornerRT *
        (deriv (fun z2 ↦ w (d.cornerRT.1, z2)) d.cornerRT.2 +
          deriv (fun z1 ↦ w (z1, d.cornerRT.2)) d.cornerRT.1) -
        ψ d.cornerRB * deriv (fun z2 ↦ w (d.cornerRB.1, z2)) d.cornerRB.2 -
        ψ d.cornerLT * deriv (fun z1 ↦ w (z1, d.cornerLT.2)) d.cornerLT.1 -
        (∫ x2 in d.xB..d.xT, ψ_x2 (d.xR, x2) * deriv (fun z2 ↦ w (d.xR, z2)) x2) -
        (∫ x1 in d.xL..d.xR, ψ_x1 (x1, d.xT) * deriv (fun z1 ↦ w (z1, d.xT)) x1) := by
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hψ2 hw22 hψ2_int hw22_int
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hψ1 hw11 hψ1_int hw11_int
  rw [hibp2, hibp1]
  simp only [RectDomain.cornerRT, RectDomain.cornerRB, RectDomain.cornerLT]
  ring

/-! ### Section 2.2: Two-Time Auxiliary Field Formulation -/

/-- Continuous two-time auxiliary PDEs, diagonal initial conditions, interior-boundary DtN
maps `\eqref{eq:maps-cq}`, and corner 1D TBCs `\eqref{eq:maps-cq-auxi}` from Section 2.2
relating an interior wavefield $u(\mathbf{x}, t)$ and a two-time auxiliary field
$\varphi(x_1, x_2, \tau_1, \tau_2)$ on a rectangular domain $d$. -/
def IsTwoTimeTBCField (d : RectDomain) (u : (ℝ × ℝ) → ℝ → ℂ)
    (φ : ℝ → ℝ → ℝ → ℝ → ℂ) : Prop :=
  (∀ x ∈ d.interiorSet, ∀ t > 0, schrodingerOp2D u x t = 0) ∧
  (∀ x1 x2 τ, φ x1 x2 τ τ = u (x1, x2) τ) ∧
  (∀ x ∈ d.gammaT ∪ d.gammaB, ∀ τ1 τ2, τ2 < τ1 →
    Complex.I * deriv (fun s ↦ φ x.1 x.2 s τ2) τ1 +
      deriv (fun y1 ↦ deriv (fun z1 ↦ φ z1 x.2 τ1 τ2) y1) x.1 = 0) ∧
  (∀ x ∈ d.gammaL ∪ d.gammaR, ∀ τ1 τ2, τ1 < τ2 →
    Complex.I * deriv (fun s ↦ φ x.1 x.2 τ1 s) τ2 +
      deriv (fun y2 ↦ deriv (fun z2 ↦ φ x.1 z2 τ1 τ2) y2) x.2 = 0) ∧
  (∀ t > 0,
    (∀ x ∈ d.gammaR,
      deriv (fun y1 ↦ u (y1, x.2) t) x.1 =
        -phaseNegPiFour * halfTimeDeriv (fun s ↦ φ x.1 x.2 s t) t) ∧
    (∀ x ∈ d.gammaL,
      deriv (fun y1 ↦ u (y1, x.2) t) x.1 =
        phaseNegPiFour * halfTimeDeriv (fun s ↦ φ x.1 x.2 s t) t) ∧
    (∀ x ∈ d.gammaT,
      deriv (fun y2 ↦ u (x.1, y2) t) x.2 =
        -phaseNegPiFour * halfTimeDeriv (fun s ↦ φ x.1 x.2 t s) t) ∧
    (∀ x ∈ d.gammaB,
      deriv (fun y2 ↦ u (x.1, y2) t) x.2 =
        phaseNegPiFour * halfTimeDeriv (fun s ↦ φ x.1 x.2 t s) t)) ∧
  (∀ τ1 τ2,
    (τ2 < τ1 →
      (∀ c ∈ ({d.cornerRT, d.cornerRB} : Set (ℝ × ℝ)),
        deriv (fun y1 ↦ φ y1 c.2 τ1 τ2) c.1 +
          phaseNegPiFour * halfTimeDeriv (fun s ↦ φ c.1 c.2 s τ2) τ1 = 0) ∧
      (∀ c ∈ ({d.cornerLT, d.cornerLB} : Set (ℝ × ℝ)),
        deriv (fun y1 ↦ φ y1 c.2 τ1 τ2) c.1 -
          phaseNegPiFour * halfTimeDeriv (fun s ↦ φ c.1 c.2 s τ2) τ1 = 0)) ∧
    (τ1 < τ2 →
      (∀ c ∈ ({d.cornerRT, d.cornerLT} : Set (ℝ × ℝ)),
        deriv (fun y2 ↦ φ c.1 y2 τ1 τ2) c.2 +
          phaseNegPiFour * halfTimeDeriv (fun s ↦ φ c.1 c.2 τ1 s) τ2 = 0) ∧
      (∀ c ∈ ({d.cornerRB, d.cornerLB} : Set (ℝ × ℝ)),
        deriv (fun y2 ↦ φ c.1 y2 τ1 τ2) c.2 -
          phaseNegPiFour * halfTimeDeriv (fun s ↦ φ c.1 c.2 τ1 s) τ2 = 0)))

/-- Explicit unfolding of `IsTwoTimeTBCField`. -/
@[simp, grind =]
theorem isTwoTimeTBCField_iff (d : RectDomain) (u : (ℝ × ℝ) → ℝ → ℂ)
    (φ : ℝ → ℝ → ℝ → ℝ → ℂ) :
    IsTwoTimeTBCField d u φ ↔
      (∀ x ∈ d.interiorSet, ∀ t > 0, schrodingerOp2D u x t = 0) ∧
      (∀ x1 x2 τ, φ x1 x2 τ τ = u (x1, x2) τ) ∧
      (∀ x ∈ d.gammaT ∪ d.gammaB, ∀ τ1 τ2, τ2 < τ1 →
        Complex.I * deriv (fun s ↦ φ x.1 x.2 s τ2) τ1 +
          deriv (fun y1 ↦ deriv (fun z1 ↦ φ z1 x.2 τ1 τ2) y1) x.1 = 0) ∧
      (∀ x ∈ d.gammaL ∪ d.gammaR, ∀ τ1 τ2, τ1 < τ2 →
        Complex.I * deriv (fun s ↦ φ x.1 x.2 τ1 s) τ2 +
          deriv (fun y2 ↦ deriv (fun z2 ↦ φ x.1 z2 τ1 τ2) y2) x.2 = 0) ∧
      (∀ t > 0,
        (∀ x ∈ d.gammaR, deriv (fun y1 ↦ u (y1, x.2) t) x.1 =
          -phaseNegPiFour * halfTimeDeriv (fun s ↦ φ x.1 x.2 s t) t) ∧
        (∀ x ∈ d.gammaL, deriv (fun y1 ↦ u (y1, x.2) t) x.1 =
          phaseNegPiFour * halfTimeDeriv (fun s ↦ φ x.1 x.2 s t) t) ∧
        (∀ x ∈ d.gammaT, deriv (fun y2 ↦ u (x.1, y2) t) x.2 =
          -phaseNegPiFour * halfTimeDeriv (fun s ↦ φ x.1 x.2 t s) t) ∧
        (∀ x ∈ d.gammaB, deriv (fun y2 ↦ u (x.1, y2) t) x.2 =
          phaseNegPiFour * halfTimeDeriv (fun s ↦ φ x.1 x.2 t s) t)) ∧
      (∀ τ1 τ2,
        (τ2 < τ1 →
          (∀ c ∈ ({d.cornerRT, d.cornerRB} : Set (ℝ × ℝ)),
            deriv (fun y1 ↦ φ y1 c.2 τ1 τ2) c.1 +
              phaseNegPiFour * halfTimeDeriv (fun s ↦ φ c.1 c.2 s τ2) τ1 = 0) ∧
          (∀ c ∈ ({d.cornerLT, d.cornerLB} : Set (ℝ × ℝ)),
            deriv (fun y1 ↦ φ y1 c.2 τ1 τ2) c.1 -
              phaseNegPiFour * halfTimeDeriv (fun s ↦ φ c.1 c.2 s τ2) τ1 = 0)) ∧
        (τ1 < τ2 →
          (∀ c ∈ ({d.cornerRT, d.cornerLT} : Set (ℝ × ℝ)),
            deriv (fun y2 ↦ φ c.1 y2 τ1 τ2) c.2 +
              phaseNegPiFour * halfTimeDeriv (fun s ↦ φ c.1 c.2 τ1 s) τ2 = 0) ∧
          (∀ c ∈ ({d.cornerRB, d.cornerLB} : Set (ℝ × ℝ)),
            deriv (fun y2 ↦ φ c.1 y2 τ1 τ2) c.2 -
              phaseNegPiFour * halfTimeDeriv (fun s ↦ φ c.1 c.2 τ1 s) τ2 = 0))) :=
  Iff.rfl

/-- Non-vacuity witness: the identically zero field $(0, 0)$ satisfies `IsTwoTimeTBCField`. -/
theorem isTwoTimeTBCField_zero (d : RectDomain) : IsTwoTimeTBCField d 0 0 := by
  have hht : ∀ t : ℝ, halfTimeDeriv (fun _ : ℝ ↦ (0 : ℂ)) t = 0 := fun t ↦ by
    rw [halfTimeDeriv_eq_deriv_halfTimeIntegral,
      show halfTimeIntegral (fun _ : ℝ ↦ (0 : ℂ)) = 0 from funext halfTimeIntegral_zero]
    simp
  simp [IsTwoTimeTBCField, schrodingerOp2D_apply, hht]

/-! ### Section 2.3 & Section 4.2: Diagonal Padé Rational Approximants and Auxiliary ODEs -/

/-- Padé angle $\theta_k = \frac{(k+1)\pi}{2K+1}$ for `k : Fin K` (corresponding to $1 \le k \le K$
in `\eqref{eq:sqrt-pade}`). -/
noncomputable def padeTheta (K : ℕ) (k : Fin K) : ℝ :=
  ((k.val + 1 : ℝ) * Real.pi) / (2 * (K : ℝ) + 1)

/-- Padé pole parameter $\eta_k = \tan \theta_k$ (`\eqref{eq:sqrt-pade}`). -/
noncomputable def padeEta (K : ℕ) (k : Fin K) : ℝ :=
  Real.tan (padeTheta K k)

/-- Leading constant coefficient $b_0 = 2K + 1$ in $R_K^{(1/2)}(z)$ (`\eqref{eq:sqrt-pade}`). -/
noncomputable def padeB0 (K : ℕ) : ℝ :=
  2 * (K : ℝ) + 1

/-- Partial-fraction weight $b_k = \frac{2\eta_k^2(1 + \eta_k^2)}{2K + 1}$
(`\eqref{eq:sqrt-pade}`). -/
noncomputable def padeBk (K : ℕ) (k : Fin K) : ℝ :=
  2 * (padeEta K k) ^ 2 * (1 + (padeEta K k) ^ 2) / (2 * (K : ℝ) + 1)

/-- $K$-th order diagonal Padé approximant $R_K^{(1/2)}(z) = b_0 - \sum_{k=1}^K
\frac{b_k}{z + \eta_k^2}$ for $\sqrt{z}$ (`\eqref{eq:sqrt-pade}`). -/
noncomputable def padeSqrtApprox (K : ℕ) (z : ℂ) : ℂ :=
  (padeB0 K : ℂ) - ∑ k : Fin K, (padeBk K k : ℂ) / (z + ((padeEta K k : ℂ) ^ 2))

/-- Reciprocal Padé partial-fraction coefficient $d_k = -b_k / \eta_k^2$
(`\eqref{eq:sqrt-pade1}`). -/
noncomputable def padeDk (K : ℕ) (k : Fin K) : ℝ :=
  -padeBk K k / (padeEta K k) ^ 2

/-- Reciprocal Padé residue at $0$: $d_0 = b_0 - \sum_{k=1}^K b_k / \eta_k^2$
(`\eqref{eq:sqrt-pade1}`). -/
noncomputable def padeD0 (K : ℕ) : ℝ :=
  padeB0 K - ∑ k : Fin K, padeBk K k / (padeEta K k) ^ 2

/-- Reciprocal diagonal Padé approximant $R_K^{(-1/2)}(z) = \frac{d_0}{z} - \sum_{k=1}^K
\frac{d_k}{z + \eta_k^2}$ for $z^{-1/2}$ (`\eqref{eq:sqrt-pade1}`). -/
noncomputable def padeInvSqrtApprox (K : ℕ) (z : ℂ) : ℂ :=
  (padeD0 K : ℂ) / z - ∑ k : Fin K, (padeDk K k : ℂ) / (z + ((padeEta K k : ℂ) ^ 2))

lemma padeTheta_def (K : ℕ) (k : Fin K) :
    padeTheta K k = ((k.val + 1 : ℝ) * Real.pi) / (2 * (K : ℝ) + 1) := rfl

lemma padeEta_def (K : ℕ) (k : Fin K) : padeEta K k = Real.tan (padeTheta K k) := rfl

lemma padeB0_def (K : ℕ) : padeB0 K = 2 * (K : ℝ) + 1 := rfl

lemma padeBk_def (K : ℕ) (k : Fin K) :
    padeBk K k = 2 * (padeEta K k) ^ 2 * (1 + (padeEta K k) ^ 2) / (2 * (K : ℝ) + 1) := rfl

lemma padeSqrtApprox_def (K : ℕ) (z : ℂ) :
    padeSqrtApprox K z =
      (padeB0 K : ℂ) - ∑ k : Fin K, (padeBk K k : ℂ) / (z + ((padeEta K k : ℂ) ^ 2)) := rfl

lemma padeDk_def (K : ℕ) (k : Fin K) : padeDk K k = -padeBk K k / (padeEta K k) ^ 2 := rfl

lemma padeD0_def (K : ℕ) :
    padeD0 K = padeB0 K - ∑ k : Fin K, padeBk K k / (padeEta K k) ^ 2 := rfl

lemma padeInvSqrtApprox_def (K : ℕ) (z : ℂ) :
    padeInvSqrtApprox K z =
      (padeD0 K : ℂ) / z - ∑ k : Fin K, (padeDk K k : ℂ) / (z + ((padeEta K k : ℂ) ^ 2)) := rfl

theorem padeB0_pos (K : ℕ) : 0 < padeB0 K := by
  rw [padeB0_def]; positivity

theorem padeTheta_pos (K : ℕ) (k : Fin K) : 0 < padeTheta K k := by
  rw [padeTheta_def]; positivity

theorem padeTheta_lt_pi_div_two (K : ℕ) (k : Fin K) : padeTheta K k < Real.pi / 2 := by
  rw [padeTheta_def, div_lt_div_iff₀ (by positivity) two_pos]
  have hk_lt : (k.val + 1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast k.isLt
  nlinarith [Real.pi_pos]

theorem padeEta_pos (K : ℕ) (k : Fin K) : 0 < padeEta K k :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (padeTheta_pos K k) (padeTheta_lt_pi_div_two K k)

theorem padeEta_ne_zero (K : ℕ) (k : Fin K) : padeEta K k ≠ 0 :=
  (padeEta_pos K k).ne'

theorem padeEta_sq_pos (K : ℕ) (k : Fin K) : 0 < (padeEta K k) ^ 2 :=
  sq_pos_of_pos (padeEta_pos K k)

theorem padeBk_pos (K : ℕ) (k : Fin K) : 0 < padeBk K k := by
  rw [padeBk_def]
  have hη : 0 < (padeEta K k) ^ 2 := padeEta_sq_pos K k
  positivity

@[simp, grind =]
theorem padeDk_eq (K : ℕ) (k : Fin K) :
    padeDk K k = -2 * (1 + (padeEta K k) ^ 2) / (2 * (K : ℝ) + 1) := by
  rw [padeDk_def, padeBk_def]
  have hη : padeEta K k ≠ 0 := padeEta_ne_zero K k
  field_simp [hη]

theorem padeDk_neg (K : ℕ) (k : Fin K) : padeDk K k < 0 := by
  rw [padeDk_eq]
  have hden : 0 < 2 * (K : ℝ) + 1 := by positivity
  have hnum : 0 < 2 * (1 + (padeEta K k) ^ 2) := by positivity
  linarith [div_pos hnum hden, show -2 * (1 + (padeEta K k) ^ 2) / (2 * (K : ℝ) + 1) =
    -(2 * (1 + (padeEta K k) ^ 2) / (2 * (K : ℝ) + 1)) by ring]

theorem padeD0_eq_re_padeSqrtApprox_zero (K : ℕ) :
    (padeD0 K : ℂ) = padeSqrtApprox K 0 := by
  rw [padeD0_def, padeSqrtApprox_def]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zero_add]

theorem add_padeEta_sq_ne_zero_of_re_nonneg {K : ℕ} {z : ℂ} (hz : 0 ≤ z.re) (k : Fin K) :
    z + (padeEta K k : ℂ) ^ 2 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  rw [Complex.add_re, Complex.zero_re, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  linarith [padeEta_sq_pos K k]

/-- Exact partial-fraction identity `R_K^{(-1/2)}(z) = R_K^{(1/2)}(z) / z` (`\eqref{eq:sqrt-pade1}`)
for all $z \ne 0$ avoiding the Padé poles $-\eta_k^2$. -/
theorem padeInvSqrtApprox_eq_div {K : ℕ} {z : ℂ} (hz0 : z ≠ 0)
    (hzp : ∀ k : Fin K, z + (padeEta K k : ℂ) ^ 2 ≠ 0) :
    padeInvSqrtApprox K z = padeSqrtApprox K z / z := by
  rw [padeInvSqrtApprox_def, padeSqrtApprox_def, padeD0_def, sub_div]
  push_cast
  rw [sub_div]
  have hsum : ∑ k : Fin K, (padeDk K k : ℂ) / (z + (padeEta K k : ℂ) ^ 2) =
      (∑ k : Fin K, (padeBk K k : ℂ) / (z + (padeEta K k : ℂ) ^ 2)) / z -
        (∑ k : Fin K, (padeBk K k : ℂ) / (padeEta K k : ℂ) ^ 2) / z := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [padeDk_def]
    push_cast
    have hη : (padeEta K k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (padeEta_ne_zero K k)
    have hzk := hzp k
    field_simp [hz0, hη, hzk]
    ring
  rw [hsum, Finset.sum_div]
  ring

theorem padeInvSqrtApprox_eq_div_of_re_nonneg {K : ℕ} {z : ℂ} (hz0 : z ≠ 0) (hz : 0 ≤ z.re) :
    padeInvSqrtApprox K z = padeSqrtApprox K z / z :=
  padeInvSqrtApprox_eq_div hz0 (add_padeEta_sq_ne_zero_of_re_nonneg hz)

/-- Base evaluation at $K = 0$: $R_0^{(1/2)}(z) = 1$ and $d_0 = 1$. -/
@[simp, grind =]
theorem padeSqrtApprox_zero (z : ℂ) : padeSqrtApprox 0 z = 1 := by
  simp [padeSqrtApprox_def, padeB0_def]

@[grind =]
theorem padeD0_zero : padeD0 0 = 1 := by
  simp [padeD0_def, padeB0_def]

/-- Exact evaluation at $K = 1$: $\theta_0 = \pi/3$, $\eta_0^2 = 3$, $b_0 = 3$, $b_0' = 8$,
$d_0 = 1/3$, and $R_1^{(1/2)}(1) = 1$. -/
theorem padeEta_one_sq : (padeEta 1 0) ^ 2 = 3 := by
  rw [padeEta_def, padeTheta_def]
  have harg : (((0 : Fin 1).val + 1 : ℝ) * Real.pi) / (2 * (1 : ℝ) + 1) = Real.pi / 3 := by
    norm_num
  rw [Nat.cast_one, harg, Real.tan_pi_div_three]
  norm_num

theorem padeBk_one : padeBk 1 0 = 8 := by
  rw [padeBk_def, padeEta_one_sq]
  norm_num

theorem padeD0_one : padeD0 1 = 1 / 3 := by
  rw [padeD0_def, Fin.sum_univ_one, padeB0_def, padeBk_one, padeEta_one_sq]
  norm_num

theorem padeSqrtApprox_one (z : ℂ) : padeSqrtApprox 1 z = 3 - 8 / (z + 3) := by
  rw [padeSqrtApprox_def, Fin.sum_univ_one, padeB0_def, padeBk_one]
  have h3 : ((padeEta 1 0 : ℂ) ^ 2) = 3 := by
    exact_mod_cast padeEta_one_sq
  rw [h3]
  norm_num

theorem padeSqrtApprox_one_at_one : padeSqrtApprox 1 1 = 1 := by
  rw [padeSqrtApprox_one]; norm_num

/-- Exact evaluation at $K = 2$: $\sum_{k=1}^2 \eta_k^2 = 10$ and $d_0 = 1/5$. -/
theorem padeEta_two_sq_sum : (padeEta 2 0) ^ 2 + (padeEta 2 1) ^ 2 = 10 := by
  have hcos1 : Real.cos (padeTheta 2 0) = (1 + Real.sqrt 5) / 4 := by
    rw [padeTheta_def,
      show (((0 : Fin 2).val + 1 : ℝ) * Real.pi) / (2 * ((2 : ℕ) : ℝ) + 1) = Real.pi / 5 by
        simp only [Fin.val_zero, Nat.cast_ofNat]; ring]
    exact Real.cos_pi_div_five
  have hcos2 : Real.cos (padeTheta 2 1) = (Real.sqrt 5 - 1) / 4 := by
    rw [padeTheta_def]
    have harg : (((1 : Fin 2).val + 1 : ℝ) * Real.pi) / (2 * ((2 : ℕ) : ℝ) + 1) =
        Real.pi / 2 - Real.pi / 10 := by
      simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat]; ring
    have hcos_sub : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
    have hcos_double : Real.cos (Real.pi / 5) = 1 - 2 * Real.sin (Real.pi / 10) ^ 2 := by
      have h := Real.cos_two_mul (Real.pi / 10)
      rw [show 2 * (Real.pi / 10) = Real.pi / 5 by ring] at h
      linarith [Real.cos_sq_add_sin_sq (Real.pi / 10)]
    have hsin_sq : Real.sin (Real.pi / 10) ^ 2 = (3 - Real.sqrt 5) / 8 := by linarith
    have hsin_pos : 0 ≤ Real.sin (Real.pi / 10) :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).le
    have hsqrt_eq : (Real.sqrt 5 - 1) ^ 2 / 16 = (3 - Real.sqrt 5) / 8 := by
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      linarith
    have hsin_val : Real.sin (Real.pi / 10) = (Real.sqrt 5 - 1) / 4 := by
      have hnonneg : 0 ≤ (Real.sqrt 5 - 1) / 4 := by
        have h1lt : (1 : ℝ) < Real.sqrt 5 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
        linarith
      nlinarith [sq_nonneg (Real.sin (Real.pi / 10) - (Real.sqrt 5 - 1) / 4)]
    rw [harg, Real.cos_pi_div_two_sub, hsin_val]
  have h1 : (padeEta 2 0) ^ 2 = (Real.cos (padeTheta 2 0))⁻¹ ^ 2 - 1 := by
    rw [padeEta_def, Real.tan_eq_sin_div_cos, div_pow, Real.sin_sq]
    have hc : Real.cos (padeTheta 2 0) ≠ 0 := by rw [hcos1]; positivity
    field_simp [hc]
  have h2 : (padeEta 2 1) ^ 2 = (Real.cos (padeTheta 2 1))⁻¹ ^ 2 - 1 := by
    rw [padeEta_def, Real.tan_eq_sin_div_cos, div_pow, Real.sin_sq]
    have hpos : 0 < Real.sqrt 5 - 1 := by
      have h1lt : (1 : ℝ) < Real.sqrt 5 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      linarith
    have hc : Real.cos (padeTheta 2 1) ≠ 0 := by rw [hcos2]; positivity
    field_simp [hc]
  rw [h1, h2, hcos1, hcos2]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne1 : 1 + Real.sqrt 5 ≠ 0 := by positivity
  have hne2 : Real.sqrt 5 - 1 ≠ 0 := by
    have h1lt : (1 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  field_simp [hne1, hne2]
  nlinarith [h5]

theorem padeD0_two : padeD0 2 = 1 / 5 := by
  rw [padeD0_def, Fin.sum_univ_two, padeB0_def]
  have h0 : padeBk 2 0 / (padeEta 2 0) ^ 2 = 2 * (1 + (padeEta 2 0) ^ 2) / 5 := by
    rw [padeBk_def]
    have hη : padeEta 2 0 ≠ 0 := padeEta_ne_zero 2 0
    field_simp [hη]; ring
  have h1 : padeBk 2 1 / (padeEta 2 1) ^ 2 = 2 * (1 + (padeEta 2 1) ^ 2) / 5 := by
    rw [padeBk_def]
    have hη : padeEta 2 1 ≠ 0 := padeEta_ne_zero 2 1
    field_simp [hη]; ring
  rw [h0, h1]
  linarith [padeEta_two_sq_sum]

/-! ### Continuous Novel-Padé Auxiliary Integrals, First-Order ODEs, and Transpose Symmetry -/

/-- Auxiliary first-time Padé exponential convolution
$\varphi_{k, a_1}(\tau_1, \tau_2) = \int_0^{\tau_1} e^{-\eta^2 (\tau_1 - s_1)}
\varphi(s_1, \tau_2)\,\mathrm{d}s_1$ from `\eqref{eq:phi_k}`. -/
noncomputable def padeAuxIntegral1 (η : ℝ) (φ : ℝ → ℝ → ℂ) (τ1 τ2 : ℝ) : ℂ :=
  ∫ s1 in (0 : ℝ)..τ1, Complex.exp (-((η ^ 2 : ℝ) : ℂ) * (τ1 - s1)) * φ s1 τ2

/-- Auxiliary second-time Padé exponential convolution
$\varphi_{k, a_2}(\tau_1, \tau_2) = \int_0^{\tau_2} e^{-\eta^2 (\tau_2 - s_2)}
\varphi(\tau_1, s_2)\,\mathrm{d}s_2$ from `\eqref{eq:phi_k}`. -/
noncomputable def padeAuxIntegral2 (η : ℝ) (φ : ℝ → ℝ → ℂ) (τ1 τ2 : ℝ) : ℂ :=
  ∫ s2 in (0 : ℝ)..τ2, Complex.exp (-((η ^ 2 : ℝ) : ℂ) * (τ2 - s2)) * φ τ1 s2

/-- Corner double-auxiliary function ordered along $\Gamma_{a_1}$ then corner:
$\psi_{k, k', a_1, a_2}(\tau_1, \tau_2) = \int_0^{\tau_2} e^{-\eta_{k'}^2(\tau_2 - s_2)}
(\text{padeAuxIntegral1}\;\eta_k\;\varphi\;\tau_1\;s_2)\,\mathrm{d}s_2$
(`\eqref{eq:ode-auxi-npade2}`). -/
noncomputable def padeCornerPsi12 (ηk ηk' : ℝ) (φ : ℝ → ℝ → ℂ) (τ1 τ2 : ℝ) : ℂ :=
  padeAuxIntegral2 ηk' (padeAuxIntegral1 ηk φ) τ1 τ2

/-- Corner double-auxiliary function ordered along $\Gamma_{a_2}$ then corner:
$\psi_{k', k, a_2, a_1}(\tau_1, \tau_2) = \int_0^{\tau_1} e^{-\eta_k^2(\tau_1 - s_1)}
(\text{padeAuxIntegral2}\;\eta_{k'}\;\varphi\;s_1\;\tau_2)\,\mathrm{d}s_1$
(`\eqref{eq:ode-auxi-npade2}`). -/
noncomputable def padeCornerPsi21 (ηk' ηk : ℝ) (φ : ℝ → ℝ → ℂ) (τ1 τ2 : ℝ) : ℂ :=
  padeAuxIntegral1 ηk (padeAuxIntegral2 ηk' φ) τ1 τ2

lemma padeAuxIntegral1_def (η : ℝ) (φ : ℝ → ℝ → ℂ) (τ1 τ2 : ℝ) :
    padeAuxIntegral1 η φ τ1 τ2 =
      ∫ s1 in (0 : ℝ)..τ1, Complex.exp (-((η ^ 2 : ℝ) : ℂ) * (τ1 - s1)) * φ s1 τ2 := rfl

lemma padeAuxIntegral2_def (η : ℝ) (φ : ℝ → ℝ → ℂ) (τ1 τ2 : ℝ) :
    padeAuxIntegral2 η φ τ1 τ2 =
      ∫ s2 in (0 : ℝ)..τ2, Complex.exp (-((η ^ 2 : ℝ) : ℂ) * (τ2 - s2)) * φ τ1 s2 := rfl

lemma padeCornerPsi12_def (ηk ηk' : ℝ) (φ : ℝ → ℝ → ℂ) (τ1 τ2 : ℝ) :
    padeCornerPsi12 ηk ηk' φ τ1 τ2 = padeAuxIntegral2 ηk' (padeAuxIntegral1 ηk φ) τ1 τ2 := rfl

lemma padeCornerPsi21_def (ηk' ηk : ℝ) (φ : ℝ → ℝ → ℂ) (τ1 τ2 : ℝ) :
    padeCornerPsi21 ηk' ηk φ τ1 τ2 = padeAuxIntegral1 ηk (padeAuxIntegral2 ηk' φ) τ1 τ2 := rfl

@[simp, grind =]
theorem padeAuxIntegral1_zero (η : ℝ) (φ : ℝ → ℝ → ℂ) (τ2 : ℝ) :
    padeAuxIntegral1 η φ 0 τ2 = 0 := by simp [padeAuxIntegral1_def]

@[simp, grind =]
theorem padeAuxIntegral2_zero (η : ℝ) (φ : ℝ → ℝ → ℂ) (τ1 : ℝ) :
    padeAuxIntegral2 η φ τ1 0 = 0 := by simp [padeAuxIntegral2_def]

@[simp, grind =]
theorem padeCornerPsi12_zero_right (ηk ηk' : ℝ) (φ : ℝ → ℝ → ℂ) (τ1 : ℝ) :
    padeCornerPsi12 ηk ηk' φ τ1 0 = 0 := padeAuxIntegral2_zero _ _ _

@[simp, grind =]
theorem padeCornerPsi21_zero_left (ηk' ηk : ℝ) (φ : ℝ → ℝ → ℂ) (τ2 : ℝ) :
    padeCornerPsi21 ηk' ηk φ 0 τ2 = 0 := padeAuxIntegral1_zero _ _ _

private lemma hasDerivAt_exp_conv_1d (η : ℝ) {g : ℝ → ℂ} (hg : Continuous g) (τ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Complex.exp (-((η ^ 2 : ℝ) : ℂ) * (t - s)) * g s)
      (g τ - ((η ^ 2 : ℝ) : ℂ) *
        ∫ s in (0 : ℝ)..τ, Complex.exp (-((η ^ 2 : ℝ) : ℂ) * (τ - s)) * g s) τ := by
  let I : ℝ → ℂ := fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Complex.exp (((η ^ 2 : ℝ) : ℂ) * s) * g s
  have hI_cont : Continuous fun s : ℝ ↦ Complex.exp (((η ^ 2 : ℝ) : ℂ) * s) * g s := by fun_prop
  have hI_deriv : HasDerivAt I (Complex.exp (((η ^ 2 : ℝ) : ℂ) * τ) * g τ) τ :=
    intervalIntegral.integral_hasDerivAt_right (hI_cont.intervalIntegrable 0 τ)
      hI_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hI_cont.continuousAt
  have hE_deriv : HasDerivAt (fun t : ℝ ↦ Complex.exp (-((η ^ 2 : ℝ) : ℂ) * (t : ℂ)))
      (-((η ^ 2 : ℝ) : ℂ) * Complex.exp (-((η ^ 2 : ℝ) : ℂ) * (τ : ℂ))) τ := by
    have hlin0 : HasDerivAt (fun t : ℝ ↦ -((η ^ 2 : ℝ) : ℂ) * (t : ℂ))
        (-((η ^ 2 : ℝ) : ℂ)) τ := by
      have h1 := ((hasDerivAt_id τ).ofReal_comp).const_mul (-((η ^ 2 : ℝ) : ℂ))
      exact h1.congr_deriv (by simp)
    simpa [mul_comm] using hlin0.cexp
  have hprod : HasDerivAt
      (fun t : ℝ ↦ Complex.exp (-((η ^ 2 : ℝ) : ℂ) * (t : ℂ)) * I t)
      (-((η ^ 2 : ℝ) : ℂ) * Complex.exp (-((η ^ 2 : ℝ) : ℂ) * (τ : ℂ)) * I τ +
        Complex.exp (-((η ^ 2 : ℝ) : ℂ) * (τ : ℂ)) *
          (Complex.exp (((η ^ 2 : ℝ) : ℂ) * τ) * g τ)) τ :=
    hE_deriv.mul hI_deriv
  have hfact : (fun t : ℝ ↦ Complex.exp (-((η ^ 2 : ℝ) : ℂ) * (t : ℂ)) * I t) =
      fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Complex.exp (-((η ^ 2 : ℝ) : ℂ) * (t - s)) * g s := by
    ext t
    simp only [I, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; ring
  have hcancel : Complex.exp (-((η ^ 2 : ℝ) : ℂ) * (τ : ℂ)) *
      Complex.exp (((η ^ 2 : ℝ) : ℂ) * (τ : ℂ)) = 1 := by
    rw [← Complex.exp_add, show -((η ^ 2 : ℝ) : ℂ) * τ + ((η ^ 2 : ℝ) : ℂ) * τ = 0 by ring,
      Complex.exp_zero]
  rw [hfact] at hprod
  refine hprod.congr_deriv ?_
  calc -((η ^ 2 : ℝ) : ℂ) * Complex.exp (-((η ^ 2 : ℝ) : ℂ) * τ) * I τ +
        Complex.exp (-((η ^ 2 : ℝ) : ℂ) * τ) * (Complex.exp (((η ^ 2 : ℝ) : ℂ) * τ) * g τ)
      = (Complex.exp (-((η ^ 2 : ℝ) : ℂ) * τ) * Complex.exp (((η ^ 2 : ℝ) : ℂ) * τ)) * g τ -
        ((η ^ 2 : ℝ) : ℂ) * (Complex.exp (-((η ^ 2 : ℝ) : ℂ) * τ) * I τ) := by ring
    _ = g τ - ((η ^ 2 : ℝ) : ℂ) *
          ∫ s in (0 : ℝ)..τ, Complex.exp (-((η ^ 2 : ℝ) : ℂ) * (τ - s)) * g s := by
        rw [hcancel, one_mul, congr_fun hfact τ]

/-- Exact derivative and ODE (`\eqref{eq:ode-auxi-npade1}`) for `padeAuxIntegral1`:
$\partial_{\tau_1}\varphi_{k, a_1}(\tau_1, \tau_2) = \varphi(\tau_1, \tau_2) -
\eta^2 \varphi_{k, a_1}(\tau_1, \tau_2)$. -/
theorem hasDerivAt_padeAuxIntegral1 (η : ℝ) {φ : ℝ → ℝ → ℂ} (τ1 τ2 : ℝ)
    (hφ : Continuous fun s ↦ φ s τ2) :
    HasDerivAt (fun t ↦ padeAuxIntegral1 η φ t τ2)
      (φ τ1 τ2 - ((η ^ 2 : ℝ) : ℂ) * padeAuxIntegral1 η φ τ1 τ2) τ1 :=
  hasDerivAt_exp_conv_1d η hφ τ1

theorem deriv_padeAuxIntegral1_add (η : ℝ) {φ : ℝ → ℝ → ℂ} (τ1 τ2 : ℝ)
    (hφ : Continuous fun s ↦ φ s τ2) :
    deriv (fun t ↦ padeAuxIntegral1 η φ t τ2) τ1 + ((η ^ 2 : ℝ) : ℂ) * padeAuxIntegral1 η φ τ1 τ2 =
      φ τ1 τ2 := by
  rw [(hasDerivAt_padeAuxIntegral1 η τ1 τ2 hφ).deriv]; ring

/-- Exact derivative and ODE (`\eqref{eq:ode-auxi-npade1}`) for `padeAuxIntegral2`:
$\partial_{\tau_2}\varphi_{k, a_2}(\tau_1, \tau_2) = \varphi(\tau_1, \tau_2) -
\eta^2 \varphi_{k, a_2}(\tau_1, \tau_2)$. -/
theorem hasDerivAt_padeAuxIntegral2 (η : ℝ) {φ : ℝ → ℝ → ℂ} (τ1 τ2 : ℝ)
    (hφ : Continuous fun s ↦ φ τ1 s) :
    HasDerivAt (fun t ↦ padeAuxIntegral2 η φ τ1 t)
      (φ τ1 τ2 - ((η ^ 2 : ℝ) : ℂ) * padeAuxIntegral2 η φ τ1 τ2) τ2 :=
  hasDerivAt_exp_conv_1d η hφ τ2

theorem deriv_padeAuxIntegral2_add (η : ℝ) {φ : ℝ → ℝ → ℂ} (τ1 τ2 : ℝ)
    (hφ : Continuous fun s ↦ φ τ1 s) :
    deriv (fun t ↦ padeAuxIntegral2 η φ τ1 t) τ2 + ((η ^ 2 : ℝ) : ℂ) * padeAuxIntegral2 η φ τ1 τ2 =
      φ τ1 τ2 := by
  rw [(hasDerivAt_padeAuxIntegral2 η τ1 τ2 hφ).deriv]; ring

/-- Continuity of `(t1, t2) ↦ padeAuxIntegral1 η φ t1 t2` when `φ` is jointly continuous. -/
theorem continuous_padeAuxIntegral1 (η : ℝ) {φ : ℝ → ℝ → ℂ} (hφ : Continuous (Function.uncurry φ)) :
    Continuous (Function.uncurry (padeAuxIntegral1 η φ)) := by
  rw [continuous_iff_continuousAt]
  intro ⟨t1, t2⟩
  let R : ℝ := |t1| + 2
  have hR_pos : 0 < R := by positivity
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-R) R ×ˢ Icc (t2 - 1) (t2 + 1))).exists_bound_of_continuousOn hφ.continuousOn
  have hM_nn : 0 ≤ M :=
    (norm_nonneg _).trans (hM (0, t2) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
  let C : ℝ := Real.exp (η ^ 2 * (2 * R)) * M
  have hC_nn : 0 ≤ C := mul_nonneg (Real.exp_pos _).le hM_nn
  let U : Set (ℝ × ℝ) := Ioo (t1 - 1) (t1 + 1) ×ˢ Ioo (t2 - 1) (t2 + 1)
  have hU_nhds : U ∈ 𝓝 (t1, t2) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let μ : Measure ℝ := volume.restrict (Icc (-R) R)
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  let K : (ℝ × ℝ) → ℝ → ℂ := fun p s1 ↦
    if 0 ≤ p.1 then (Ioo 0 p.1).indicator (fun s1 ↦
      Complex.exp (-((η ^ 2 : ℝ) : ℂ) * (p.1 - s1)) * φ s1 p.2) s1
    else -(Ioo p.1 0).indicator (fun s1 ↦
      Complex.exp (-((η ^ 2 : ℝ) : ℂ) * (p.1 - s1)) * φ s1 p.2) s1
  have hK_eq : ∀ p ∈ U, padeAuxIntegral1 η φ p.1 p.2 = ∫ s1, K p s1 ∂μ := by
    intro p hp
    have hp1_mem : -R ≤ p.1 ∧ p.1 ≤ R := abs_le.mp (abs_le.mpr
      ⟨by linarith [hp.1.1, neg_abs_le t1], by linarith [hp.1.2, le_abs_self t1]⟩)
    rw [padeAuxIntegral1_def]
    rcases lt_trichotomy p.1 0 with hp_lt | hp_eq | hp_gt
    · have hsub : Ioo p.1 0 ⊆ Icc (-R) R :=
        fun s hs ↦ ⟨hp1_mem.1.trans hs.1.le, hs.2.le.trans hR_pos.le⟩
      rw [intervalIntegral.integral_of_ge hp_lt.le, integral_Ioc_eq_integral_Ioo, ← integral_neg]
      simp only [K, not_le.mpr hp_lt, ↓reduceIte, integral_neg,
        integral_indicator measurableSet_Ioo, μ, Measure.restrict_restrict_of_subset hsub]
    · simp [K, hp_eq]
    · have hsub : Ioo 0 p.1 ⊆ Icc (-R) R := fun s hs ↦ ⟨by linarith [hs.1], hs.2.le.trans hp1_mem.2⟩
      rw [intervalIntegral.integral_of_le hp_gt.le, integral_Ioc_eq_integral_Ioo]
      simp only [K, hp_gt.le, ↓reduceIte, integral_indicator measurableSet_Ioo, μ,
        Measure.restrict_restrict_of_subset hsub]
  have hK_cont : ContinuousAt (fun p : ℝ × ℝ ↦ ∫ s1, K p s1 ∂μ) (t1, t2) := by
    refine continuousAt_of_dominated (F := K) (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
    · filter_upwards [hU_nhds] with p _
      have h1 : Measurable fun s1 : ℝ ↦
          Complex.exp (-((η ^ 2 : ℝ) : ℂ) * (p.1 - s1)) * φ s1 p.2 :=
        ((by fun_prop : Continuous fun s1 : ℝ ↦
          Complex.exp (-((η ^ 2 : ℝ) : ℂ) * (p.1 - s1)) * φ s1 p.2).measurable)
      by_cases hp0 : 0 ≤ p.1
      · simp only [K, hp0, ↓reduceIte]; exact (h1.indicator measurableSet_Ioo).aestronglyMeasurable
      · simp only [K, hp0, ↓reduceIte]
        exact (h1.indicator measurableSet_Ioo).neg.aestronglyMeasurable
    · filter_upwards [hU_nhds] with p hp
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s1 hs1
      have h_integrand : ‖Complex.exp (-((η ^ 2 : ℝ) : ℂ) * (p.1 - s1)) * φ s1 p.2‖ ≤ C := by
        rw [norm_mul,
          show -((η ^ 2 : ℝ) : ℂ) * (p.1 - s1) = ((-η ^ 2 * (p.1 - s1) : ℝ) : ℂ) by
            rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_sub],
          Complex.norm_exp_ofReal]
        have hexp : Real.exp (-η ^ 2 * (p.1 - s1)) ≤ Real.exp (η ^ 2 * (2 * R)) := by
          refine Real.exp_le_exp.mpr ?_
          have hp1_mem : -R ≤ p.1 ∧ p.1 ≤ R := abs_le.mp (abs_le.mpr
            ⟨by linarith [hp.1.1, neg_abs_le t1], by linarith [hp.1.2, le_abs_self t1]⟩)
          have hdiff : -(2 * R) ≤ p.1 - s1 := by linarith [hs1.1, hs1.2]
          nlinarith [sq_nonneg η]
        exact mul_le_mul hexp (hM (s1, p.2) ⟨hs1, Ioo_subset_Icc_self hp.2⟩)
          (norm_nonneg _) (Real.exp_pos _).le
      by_cases hp0 : 0 ≤ p.1
      · by_cases hs1m : s1 ∈ Ioo 0 p.1 <;> [simpa [K, hp0, hs1m] using h_integrand;
          simpa [K, hp0, hs1m] using hC_nn]
      · by_cases hs1m : s1 ∈ Ioo p.1 0 <;> [simpa [K, hp0, hs1m] using h_integrand;
          simpa [K, hp0, hs1m] using hC_nn]
    · have hne0 : ∀ᵐ s1 ∂μ, s1 ≠ 0 := ae_restrict_of_ae (by rw [ae_iff]; simp)
      have hnet1 : ∀ᵐ s1 ∂μ, s1 ≠ t1 := ae_restrict_of_ae (by rw [ae_iff]; simp)
      filter_upwards [hne0, hnet1] with s1 hs0 hst1
      have hbase : ContinuousAt (fun p : ℝ × ℝ ↦
          Complex.exp (-((η ^ 2 : ℝ) : ℂ) * (p.1 - s1)) * φ s1 p.2) (t1, t2) := by
        have hφ2 : Continuous fun p : ℝ × ℝ ↦ φ s1 p.2 :=
          hφ.comp (Continuous.prodMk continuous_const continuous_snd)
        exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (-((η ^ 2 : ℝ) : ℂ) * (p.1 - s1)) * φ s1 p.2).continuousAt
      rcases lt_or_gt_of_ne hs0 with hs_neg | hs_pos
      · rcases lt_or_gt_of_ne hst1 with hs_lt_t1 | hs_gt_t1
        · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
          filter_upwards [((isOpen_Ioi (a := s1)).prod isOpen_univ).mem_nhds
            ⟨hs_lt_t1, mem_univ _⟩] with p hp
          rcases le_or_gt 0 p.1 with h0p | h0p
          · have hnot : s1 ∉ Ioo 0 p.1 := fun h ↦ by linarith [h.1]
            simp [K, h0p, hnot]
          · have hnot : s1 ∉ Ioo p.1 0 := fun h ↦ by linarith [h.1, mem_Ioi.mp hp.1]
            simp [K, not_le.mpr h0p, hnot]
        · refine hbase.neg.congr ?_
          filter_upwards [((isOpen_Iio (a := min s1 0)).prod isOpen_univ).mem_nhds
            ⟨lt_min hs_gt_t1 (hs_gt_t1.trans hs_neg), mem_univ _⟩] with p hp
          have hmem : s1 ∈ Ioo p.1 0 := ⟨(mem_Iio.mp hp.1).trans_le (min_le_left _ _), hs_neg⟩
          simp [K, not_le.mpr ((mem_Iio.mp hp.1).trans_le (min_le_right _ _)), hmem]
      · rcases lt_or_gt_of_ne hst1 with hs_lt_t1 | hs_gt_t1
        · refine hbase.congr ?_
          filter_upwards [((isOpen_Ioi (a := max s1 0)).prod isOpen_univ).mem_nhds
            ⟨max_lt hs_lt_t1 (hs_pos.trans hs_lt_t1), mem_univ _⟩] with p hp
          have hmem : s1 ∈ Ioo 0 p.1 := ⟨hs_pos, (le_max_left _ _).trans_lt (mem_Ioi.mp hp.1)⟩
          simp [K, ((le_max_right _ _).trans_lt (mem_Ioi.mp hp.1)).le, hmem]
        · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
          filter_upwards [((isOpen_Iio (a := s1)).prod isOpen_univ).mem_nhds
            ⟨hs_gt_t1, mem_univ _⟩] with p hp
          rcases le_or_gt 0 p.1 with h0p | h0p
          · have hnot : s1 ∉ Ioo 0 p.1 := fun h ↦ by linarith [h.2, mem_Iio.mp hp.1]
            simp [K, h0p, hnot]
          · have hnot : s1 ∉ Ioo p.1 0 := fun h ↦ by linarith [h.2]
            simp [K, not_le.mpr h0p, hnot]
  exact hK_cont.congr (Filter.eventually_of_mem hU_nhds fun p hp ↦ (hK_eq p hp).symm)

private lemma continuous_padeAuxIntegral2 (η : ℝ) {φ : ℝ → ℝ → ℂ}
    (hφ : Continuous (Function.uncurry φ)) :
    Continuous (Function.uncurry (padeAuxIntegral2 η φ)) := by
  have hφ_swap : Continuous (Function.uncurry fun s2 s1 ↦ φ s1 s2) := hφ.comp continuous_swap
  have hswap : Function.uncurry (padeAuxIntegral2 η φ) =
      (Function.uncurry (padeAuxIntegral1 η (fun s2 s1 ↦ φ s1 s2))) ∘ Prod.swap := by
    ext ⟨a, b⟩; rfl
  rw [hswap]
  exact (continuous_padeAuxIntegral1 η hφ_swap).comp continuous_swap

/-- **Fubini transpose symmetry** of the Padé corner double-auxiliary fields (Section 2.3, lines
785–796, `\eqref{eq:ode-auxi-npade2}` and `\eqref{eq:ode-auxi-npade3}`):
for any jointly continuous boundary field $\varphi$,
$$\psi_{k,k',a_1,a_2}(\tau_1, \tau_2) =
\int_0^{\tau_2} \int_0^{\tau_1} e^{-\eta_{k'}^2(\tau_2 - s_2)} e^{-\eta_k^2(\tau_1 - s_1)}
\varphi(s_1, s_2)\,\mathrm{d}s_1\,\mathrm{d}s_2 = \psi_{k',k,a_2,a_1}(\tau_1, \tau_2).$$ -/
theorem padeCornerPsi_transpose_eq (ηk ηk' : ℝ) {φ : ℝ → ℝ → ℂ}
    (hφ : Continuous (Function.uncurry φ)) (τ1 τ2 : ℝ) :
    padeCornerPsi12 ηk ηk' φ τ1 τ2 = padeCornerPsi21 ηk' ηk φ τ1 τ2 := by
  rw [padeCornerPsi12_def, padeCornerPsi21_def, padeAuxIntegral2_def, padeAuxIntegral1_def]
  have hswap_lhs : (∫ s2 in (0 : ℝ)..τ2, Complex.exp (-((ηk' ^ 2 : ℝ) : ℂ) * (τ2 - s2)) *
      padeAuxIntegral1 ηk φ τ1 s2) =
      ∫ s2 in (0 : ℝ)..τ2, ∫ s1 in (0 : ℝ)..τ1,
        Complex.exp (-((ηk' ^ 2 : ℝ) : ℂ) * (τ2 - s2)) *
          (Complex.exp (-((ηk ^ 2 : ℝ) : ℂ) * (τ1 - s1)) * φ s1 s2) :=
    intervalIntegral.integral_congr fun s2 _ ↦ by
      rw [padeAuxIntegral1_def, ← intervalIntegral.integral_const_mul]
  have hswap_rhs : (∫ s1 in (0 : ℝ)..τ1, Complex.exp (-((ηk ^ 2 : ℝ) : ℂ) * (τ1 - s1)) *
      padeAuxIntegral2 ηk' φ s1 τ2) =
      ∫ s1 in (0 : ℝ)..τ1, ∫ s2 in (0 : ℝ)..τ2,
        Complex.exp (-((ηk' ^ 2 : ℝ) : ℂ) * (τ2 - s2)) *
          (Complex.exp (-((ηk ^ 2 : ℝ) : ℂ) * (τ1 - s1)) * φ s1 s2) :=
    intervalIntegral.integral_congr fun s1 _ ↦ by
      rw [padeAuxIntegral2_def, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s2 _ ↦ by ring
  rw [hswap_lhs, hswap_rhs]
  let F : ℝ → ℝ → ℂ := fun s2 s1 ↦
    Complex.exp (-((ηk' ^ 2 : ℝ) : ℂ) * (τ2 - s2)) *
      (Complex.exp (-((ηk ^ 2 : ℝ) : ℂ) * (τ1 - s1)) * φ s1 s2)
  have hF_cont : Continuous (Function.uncurry F) := by
    change Continuous fun p : ℝ × ℝ ↦
      Complex.exp (-((ηk' ^ 2 : ℝ) : ℂ) * (τ2 - p.1)) *
        (Complex.exp (-((ηk ^ 2 : ℝ) : ℂ) * (τ1 - p.2)) * φ p.2 p.1)
    have hφ' : Continuous fun p : ℝ × ℝ ↦ φ p.2 p.1 := hφ.comp continuous_swap
    fun_prop
  exact MeasureTheory.intervalIntegral_intervalIntegral_swap
    ((hF_cont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))

/-- Corner ODE `\eqref{eq:ode-auxi-npade2}` (first equation):
$(\partial_{\tau_2} + \eta_{k'}^2) \psi_{k,k',a_1,a_2}(\tau_1, \tau_2) =
\varphi_{k,a_1}(\tau_1, \tau_2)$. -/
theorem hasDerivAt_padeCornerPsi12_right (ηk ηk' : ℝ) {φ : ℝ → ℝ → ℂ}
    (hφ : Continuous (Function.uncurry φ)) (τ1 τ2 : ℝ) :
    HasDerivAt (fun t ↦ padeCornerPsi12 ηk ηk' φ τ1 t)
      (padeAuxIntegral1 ηk φ τ1 τ2 - ((ηk' ^ 2 : ℝ) : ℂ) * padeCornerPsi12 ηk ηk' φ τ1 τ2)
      τ2 :=
  hasDerivAt_padeAuxIntegral2 ηk' τ1 τ2
    ((continuous_padeAuxIntegral1 ηk hφ).comp (Continuous.prodMk continuous_const continuous_id))

theorem deriv_padeCornerPsi12_right_add (ηk ηk' : ℝ) {φ : ℝ → ℝ → ℂ}
    (hφ : Continuous (Function.uncurry φ)) (τ1 τ2 : ℝ) :
    deriv (fun t ↦ padeCornerPsi12 ηk ηk' φ τ1 t) τ2 +
      ((ηk' ^ 2 : ℝ) : ℂ) * padeCornerPsi12 ηk ηk' φ τ1 τ2 = padeAuxIntegral1 ηk φ τ1 τ2 := by
  rw [(hasDerivAt_padeCornerPsi12_right ηk ηk' hφ τ1 τ2).deriv]; ring

/-- Corner ODE `\eqref{eq:ode-auxi-npade3}` (first equation, via Fubini transpose symmetry):
$(\partial_{\tau_1} + \eta_k^2) \psi_{k,k',a_1,a_2}(\tau_1, \tau_2) =
\varphi_{k',a_2}(\tau_1, \tau_2)$. -/
theorem hasDerivAt_padeCornerPsi12_left (ηk ηk' : ℝ) {φ : ℝ → ℝ → ℂ}
    (hφ : Continuous (Function.uncurry φ)) (τ1 τ2 : ℝ) :
    HasDerivAt (fun t ↦ padeCornerPsi12 ηk ηk' φ t τ2)
      (padeAuxIntegral2 ηk' φ τ1 τ2 - ((ηk ^ 2 : ℝ) : ℂ) * padeCornerPsi12 ηk ηk' φ τ1 τ2)
      τ1 := by
  have hfun : (fun t ↦ padeCornerPsi12 ηk ηk' φ t τ2) =
      fun t ↦ padeCornerPsi21 ηk' ηk φ t τ2 :=
    funext fun t ↦ padeCornerPsi_transpose_eq ηk ηk' hφ t τ2
  rw [hfun, padeCornerPsi_transpose_eq ηk ηk' hφ τ1 τ2]
  exact hasDerivAt_padeAuxIntegral1 ηk τ1 τ2
    ((continuous_padeAuxIntegral2 ηk' hφ).comp (Continuous.prodMk continuous_id continuous_const))

theorem deriv_padeCornerPsi12_left_add (ηk ηk' : ℝ) {φ : ℝ → ℝ → ℂ}
    (hφ : Continuous (Function.uncurry φ)) (τ1 τ2 : ℝ) :
    deriv (fun t ↦ padeCornerPsi12 ηk ηk' φ t τ2) τ1 +
      ((ηk ^ 2 : ℝ) : ℂ) * padeCornerPsi12 ηk ηk' φ τ1 τ2 = padeAuxIntegral2 ηk' φ τ1 τ2 := by
  rw [(hasDerivAt_padeCornerPsi12_left ηk ηk' hφ τ1 τ2).deriv]; ring

/-- Corner ODE `\eqref{eq:ode-auxi-npade2}` (second equation):
$(\partial_{\tau_1} + \eta_{k'}^2) \psi_{k,k',a_2,a_1}(\tau_1, \tau_2) =
\varphi_{k,a_2}(\tau_1, \tau_2)$. -/
theorem hasDerivAt_padeCornerPsi21_left (ηk ηk' : ℝ) {φ : ℝ → ℝ → ℂ}
    (hφ : Continuous (Function.uncurry φ)) (τ1 τ2 : ℝ) :
    HasDerivAt (fun t ↦ padeCornerPsi21 ηk ηk' φ t τ2)
      (padeAuxIntegral2 ηk φ τ1 τ2 - ((ηk' ^ 2 : ℝ) : ℂ) * padeCornerPsi21 ηk ηk' φ τ1 τ2)
      τ1 :=
  hasDerivAt_padeAuxIntegral1 ηk' τ1 τ2
    ((continuous_padeAuxIntegral2 ηk hφ).comp (Continuous.prodMk continuous_id continuous_const))

theorem deriv_padeCornerPsi21_left_add (ηk ηk' : ℝ) {φ : ℝ → ℝ → ℂ}
    (hφ : Continuous (Function.uncurry φ)) (τ1 τ2 : ℝ) :
    deriv (fun t ↦ padeCornerPsi21 ηk ηk' φ t τ2) τ1 +
      ((ηk' ^ 2 : ℝ) : ℂ) * padeCornerPsi21 ηk ηk' φ τ1 τ2 = padeAuxIntegral2 ηk φ τ1 τ2 := by
  rw [(hasDerivAt_padeCornerPsi21_left ηk ηk' hφ τ1 τ2).deriv]; ring

/-- Corner ODE `\eqref{eq:ode-auxi-npade3}` (second equation):
$(\partial_{\tau_2} + \eta_k^2) \psi_{k,k',a_2,a_1}(\tau_1, \tau_2) =
\varphi_{k',a_1}(\tau_1, \tau_2)$. -/
theorem hasDerivAt_padeCornerPsi21_right (ηk ηk' : ℝ) {φ : ℝ → ℝ → ℂ}
    (hφ : Continuous (Function.uncurry φ)) (τ1 τ2 : ℝ) :
    HasDerivAt (fun t ↦ padeCornerPsi21 ηk ηk' φ τ1 t)
      (padeAuxIntegral1 ηk' φ τ1 τ2 - ((ηk ^ 2 : ℝ) : ℂ) * padeCornerPsi21 ηk ηk' φ τ1 τ2)
      τ2 := by
  have hfun : (fun t ↦ padeCornerPsi21 ηk ηk' φ τ1 t) =
      fun t ↦ padeCornerPsi12 ηk' ηk φ τ1 t :=
    funext fun t ↦ (padeCornerPsi_transpose_eq ηk' ηk hφ τ1 t).symm
  rw [hfun, ← padeCornerPsi_transpose_eq ηk' ηk hφ τ1 τ2]
  exact hasDerivAt_padeCornerPsi12_right ηk' ηk hφ τ1 τ2

theorem deriv_padeCornerPsi21_right_add (ηk ηk' : ℝ) {φ : ℝ → ℝ → ℂ}
    (hφ : Continuous (Function.uncurry φ)) (τ1 τ2 : ℝ) :
    deriv (fun t ↦ padeCornerPsi21 ηk ηk' φ τ1 t) τ2 +
      ((ηk ^ 2 : ℝ) : ℂ) * padeCornerPsi21 ηk ηk' φ τ1 τ2 = padeAuxIntegral1 ηk' φ τ1 τ2 := by
  rw [(hasDerivAt_padeCornerPsi21_right ηk ηk' hφ τ1 τ2).deriv]; ring

end Papers.arxiv_2405_16291
