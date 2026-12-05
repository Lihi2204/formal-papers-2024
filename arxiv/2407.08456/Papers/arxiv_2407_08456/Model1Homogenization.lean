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

public import Papers.arxiv_2407_08456.CellProblemsOrder2
public import Papers.arxiv_2407_08456.FrameTransforms

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# High-Order Homogenization for Model 1

Formalizes Section 4 of `arXiv:2407.08456v1`: two-scale asymptotic homogenization of Model 1
across orders $\eta^{-2}$ through $\eta^2$, leading-order and first-order single-parameter
reciprocity, and the two second-order single-parameter non-reciprocity theorems (capacity-only
modulation $\sigma \equiv 1$ and conductivity-only modulation $\gamma \equiv 1$) under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2407_08456.twoScaleT1`, `twoScaleT2`, `twoScaleT3`, `twoScaleFlux`:
  two-scale ansatz expansions (`\eqref{form_T1}`, `\eqref{form_T2}`, `\eqref{form_T3}`) and
  fluxes (`\eqref{def_aj_mj}`).
* `Papers.arxiv_2407_08456.model1Residual_etam2` through `model1Residual_eta2`: two-scale
  PDE residuals at orders $\eta^{-2}, \eta^{-1}, \eta^0, \eta^1, \eta^2$.
* `Papers.arxiv_2407_08456.order_etam2_eq_const`, `twoScaleT1_solves_etam1`,
  `homog_order0_adim`, `homog_order0_adim_recip_sigma_const`,
  `homog_order0_adim_recip_gamma_const`: leading-order homogenization (`\eqref{homog_order0_adim}`,
  `\eqref{homog_order0_adim_recip}`).
* `Papers.arxiv_2407_08456.twoScaleT2_solves_eta0`, `model1SourceF`, `model1SourceA`,
  `effective_eq_order1`, `effective_eq_order1_sigma1`, `effective_eq_order1_rho1`: first-order
  homogenization (`\eqref{syst:T_2}`, `\eqref{effective_eq_order1}`–
  `\eqref{effective_eq_order1_rho1}`).
* `Papers.arxiv_2407_08456.twoScaleT3_solves_eta1`, `model1SourceE`, `model1SourceB`,
  `effective_eq_order2`: second-order homogenization (`\eqref{syst:T_3}`,
  `\eqref{effective_eq_order2}`–`\eqref{source_term_B}`).
* `Papers.arxiv_2407_08456.nonRecipCoeffGamma`, `model1SourceE_sigma1`,
  `effective_eq_order2_sigma1`, `nonRecipCoeffGamma_eq`, `nonRecipCoeffGamma_ne_zero`,
  `nonRecipCoeffGamma_pos`, `nonRecipCoeffGamma_neg`: capacity-only non-reciprocity theorem
  (`\eqref{effective_eq_order2_sigma1}`–L592).
* `Papers.arxiv_2407_08456.nonRecipCoeffSigma`, `model1SourceE_rho1`,
  `effective_eq_order2_rho1`, `nonRecipCoeffSigma_eq`, `nonRecipCoeffSigma_pos`,
  `nonRecipCoeffSigma_ne_zero`, `nonRecipCoeffSigma_neg`: conductivity-only non-reciprocity
  theorem (`\eqref{effective_eq_order2_rho1}`–`\eqref{eq:nonnulNbeta}`).

## Source correspondence

* `Prsa5-HAL.tex` (`arXiv:2407.08456v1`):
  * Section `\ref{Sec:Homog}` (L338–L641), Eqs. `\eqref{eq:nondimparam}`–`\eqref{eq:nonnulNbeta}`.

## Source notes

* Eq. `\eqref{eq:rhoQ_zero}` (L481) prints `-\frac{1}{c}\langle QQ'\rangle` as a minor
  notational typo for `-\frac{1}{v}\langle QQ'\rangle` (cf. L582 and L586).
* Eq. `\eqref{syst:T_3}` (L500–L507) is algebraically exact as printed when eliminating
  $\partial^2_{xx}\mathcal{T}_1$ (rather than $\partial_t\mathcal{T}_1$) via
  `\eqref{effective_eq_order1}` (machine-verified in `twoScaleT3_solves_eta1`; substituting
  $\gamma_0\partial_t\mathcal{T}_1$ in place of $\gamma\partial_t\mathcal{T}_1$ is avoided since
  $\gamma\partial_t\mathcal{T}_1$ remains intact on L505 while
  $\sigma_0\partial^2_{xx}\mathcal{T}_1$ is eliminated via `\eqref{effective_eq_order1}`). The only
  typo in the second-order cell problems is `W_0/\sigma_0` for `W_0/\gamma_0` in the continuity
  line of `\eqref{cell_pb_N}` (L1131), documented in `CellProblemsOrder2.lean`.
-/

public section

namespace Papers.arxiv_2407_08456

open MeasureTheory Set

private lemma unitMean_self_mul_deriv_eq_zero {B : Finset ℝ} {u u' : ℝ → ℝ}
    (hu : IsPiecewiseC1Periodic B u u') : unitMean (fun y ↦ u y * u' y) = 0 := by
  have hibp := unitMean_mul_deriv_eq_neg hu hu
  have hcomm : (fun y ↦ u' y * u y) = fun y ↦ u y * u' y := by ext y; ring
  rw [hcomm] at hibp; linarith

/-! ### 1. Two-Scale Ansatz Fields, Fluxes, and PDE Residuals -/

section TwoScaleAnsatz

/-- First-order two-scale field decomposition (`\eqref{form_T1}`, L410):
$T_1 = \mathcal{T}_1 + P\partial_x\mathcal{T}_0 + Q\mathcal{T}_0$. -/
def twoScaleT1 (T1Bar T0x T0 : ℝ) (P Q : ℝ → ℝ) (y : ℝ) : ℝ :=
  T1Bar + P y * T0x + Q y * T0

theorem twoScaleT1_def (T1Bar T0x T0 : ℝ) (P Q : ℝ → ℝ) (y : ℝ) :
    twoScaleT1 T1Bar T0x T0 P Q y = T1Bar + P y * T0x + Q y * T0 := by
  unfold twoScaleT1; rfl

@[simp]
theorem twoScaleT1_apply (T1Bar T0x T0 : ℝ) (P Q : ℝ → ℝ) (y : ℝ) :
    twoScaleT1 T1Bar T0x T0 P Q y = T1Bar + P y * T0x + Q y * T0 :=
  twoScaleT1_def T1Bar T0x T0 P Q y

/-- Second-order two-scale field decomposition (`\eqref{form_T2}`, L451–L452):
$T_2 = \mathcal{T}_2 + P\partial_x\mathcal{T}_1 + Q\mathcal{T}_1 + R\partial_x\mathcal{T}_0 +
S\partial_t\mathcal{T}_0 + V\mathcal{T}_0 + A f$. -/
def twoScaleT2 (T2Bar T1x T1Bar T0x T0t T0 f : ℝ)
    (P Q R S V A : ℝ → ℝ) (y : ℝ) : ℝ :=
  T2Bar + P y * T1x + Q y * T1Bar + R y * T0x + S y * T0t + V y * T0 + A y * f

theorem twoScaleT2_def (T2Bar T1x T1Bar T0x T0t T0 f : ℝ)
    (P Q R S V A : ℝ → ℝ) (y : ℝ) :
    twoScaleT2 T2Bar T1x T1Bar T0x T0t T0 f P Q R S V A y =
      T2Bar + P y * T1x + Q y * T1Bar + R y * T0x + S y * T0t + V y * T0 + A y * f := by
  unfold twoScaleT2; rfl

@[simp]
theorem twoScaleT2_apply (T2Bar T1x T1Bar T0x T0t T0 f : ℝ)
    (P Q R S V A : ℝ → ℝ) (y : ℝ) :
    twoScaleT2 T2Bar T1x T1Bar T0x T0t T0 f P Q R S V A y =
      T2Bar + P y * T1x + Q y * T1Bar + R y * T0x + S y * T0t + V y * T0 + A y * f :=
  twoScaleT2_def T2Bar T1x T1Bar T0x T0t T0 f P Q R S V A y

/-- Third-order two-scale field decomposition (`\eqref{form_T3}`, L525–L528):
$T_3 = \mathcal{T}_3 + P\partial_x\mathcal{T}_2 + Q\mathcal{T}_2 + R\partial_x\mathcal{T}_1 +
S\partial_t\mathcal{T}_1 + V\mathcal{T}_1 + L\partial^2_{xx}\mathcal{T}_0 +
M\partial^2_{tx}\mathcal{T}_0 + N\partial_x\mathcal{T}_0 + O\mathcal{T}_0 + B f +
C\partial_x f$. -/
def twoScaleT3 (T3Bar T2x T2Bar T1x T1t T1Bar T0xx T0tx T0x T0 f fx : ℝ)
    (P Q R S V L M N O B C : ℝ → ℝ) (y : ℝ) : ℝ :=
  T3Bar + P y * T2x + Q y * T2Bar + R y * T1x + S y * T1t + V y * T1Bar +
    L y * T0xx + M y * T0tx + N y * T0x + O y * T0 + B y * f + C y * fx

theorem twoScaleT3_def (T3Bar T2x T2Bar T1x T1t T1Bar T0xx T0tx T0x T0 f fx : ℝ)
    (P Q R S V L M N O B C : ℝ → ℝ) (y : ℝ) :
    twoScaleT3 T3Bar T2x T2Bar T1x T1t T1Bar T0xx T0tx T0x T0 f fx P Q R S V L M N O B C y =
      T3Bar + P y * T2x + Q y * T2Bar + R y * T1x + S y * T1t + V y * T1Bar +
        L y * T0xx + M y * T0tx + N y * T0x + O y * T0 + B y * f + C y * fx := by
  unfold twoScaleT3; rfl

@[simp]
theorem twoScaleT3_apply (T3Bar T2x T2Bar T1x T1t T1Bar T0xx T0tx T0x T0 f fx : ℝ)
    (P Q R S V L M N O B C : ℝ → ℝ) (y : ℝ) :
    twoScaleT3 T3Bar T2x T2Bar T1x T1t T1Bar T0xx T0tx T0x T0 f fx P Q R S V L M N O B C y =
      T3Bar + P y * T2x + Q y * T2Bar + R y * T1x + S y * T1t + V y * T1Bar +
        L y * T0xx + M y * T0tx + N y * T0x + O y * T0 + B y * f + C y * fx :=
  twoScaleT3_def T3Bar T2x T2Bar T1x T1t T1Bar T0xx T0tx T0x T0 f fx P Q R S V L M N O B C y

/-- Two-scale flux $a_j = -\sigma(\partial_x T_j + \partial_y T_{j+1})$
(`\eqref{def_aj_mj}`, L375). -/
def twoScaleFlux (σ Tjx Tjp1y : ℝ → ℝ) (y : ℝ) : ℝ :=
  -σ y * (Tjx y + Tjp1y y)

theorem twoScaleFlux_def (σ Tjx Tjp1y : ℝ → ℝ) (y : ℝ) :
    twoScaleFlux σ Tjx Tjp1y y = -σ y * (Tjx y + Tjp1y y) := by
  unfold twoScaleFlux; rfl

@[simp]
theorem twoScaleFlux_apply (σ Tjx Tjp1y : ℝ → ℝ) (y : ℝ) :
    twoScaleFlux σ Tjx Tjp1y y = -σ y * (Tjx y + Tjp1y y) :=
  twoScaleFlux_def σ Tjx Tjp1y y

/-- Order $\eta^{-2}$ PDE balance (`\eqref{eq:identif_etam2}`, L391):
$\partial_y(\sigma \partial_y T_0) = 0$ with continuous $1$-periodic flux. -/
def model1Residual_etam2 (B : Finset ℝ) (σ T0y : ℝ → ℝ) : Prop :=
  IsPiecewiseC1Periodic B (fun y ↦ σ y * T0y y) (fun _ ↦ 0)

@[simp]
theorem model1Residual_etam2_iff {B : Finset ℝ} {σ T0y : ℝ → ℝ} :
    model1Residual_etam2 B σ T0y ↔
      IsPiecewiseC1Periodic B (fun y ↦ σ y * T0y y) (fun _ ↦ 0) := by
  unfold model1Residual_etam2; exact Iff.rfl

/-- Order $\eta^{-1}$ PDE balance (`\eqref{eq:identif_etam1}`, L405):
$\partial_y(-a_0 + v\gamma T_0) = 0$ with continuous $1$-periodic flux. -/
def model1Residual_etam1 (B : Finset ℝ) (σ γ T0 T0x T1y : ℝ → ℝ) (v : ℝ) : Prop :=
  IsPiecewiseC1Periodic B (fun y ↦ -twoScaleFlux σ T0x T1y y + v * γ y * T0 y) (fun _ ↦ 0)

@[simp]
theorem model1Residual_etam1_iff {B : Finset ℝ} {σ γ T0 T0x T1y : ℝ → ℝ} {v : ℝ} :
    model1Residual_etam1 B σ γ T0 T0x T1y v ↔
      IsPiecewiseC1Periodic B (fun y ↦ -twoScaleFlux σ T0x T1y y + v * γ y * T0 y)
        (fun _ ↦ 0) := by
  unfold model1Residual_etam1; exact Iff.rfl

/-- Order $\eta^0$ PDE balance (`\eqref{eq:order_eta0}`, L416):
$\partial_y(-a_1 + v\gamma T_1) = \gamma \partial_t T_0 + \partial_x a_0 - f$. -/
def model1Residual_eta0 (B : Finset ℝ) (σ γ T1 T1x T2y T0t a0x : ℝ → ℝ) (v f : ℝ) : Prop :=
  IsPiecewiseC1Periodic B (fun y ↦ -twoScaleFlux σ T1x T2y y + v * γ y * T1 y)
    (fun y ↦ γ y * T0t y + a0x y - f)

@[simp]
theorem model1Residual_eta0_iff {B : Finset ℝ} {σ γ T1 T1x T2y T0t a0x : ℝ → ℝ} {v f : ℝ} :
    model1Residual_eta0 B σ γ T1 T1x T2y T0t a0x v f ↔
      IsPiecewiseC1Periodic B (fun y ↦ -twoScaleFlux σ T1x T2y y + v * γ y * T1 y)
        (fun y ↦ γ y * T0t y + a0x y - f) := by
  unfold model1Residual_eta0; exact Iff.rfl

/-- Order $\eta^1$ PDE balance (`\eqref{identif:ordereta}`, L459):
$\partial_y(-a_2 + v\gamma T_2) = \gamma \partial_t T_1 + \partial_x a_1$. -/
def model1Residual_eta1 (B : Finset ℝ) (σ γ T2 T2x T3y T1t a1x : ℝ → ℝ) (v : ℝ) : Prop :=
  IsPiecewiseC1Periodic B (fun y ↦ -twoScaleFlux σ T2x T3y y + v * γ y * T2 y)
    (fun y ↦ γ y * T1t y + a1x y)

@[simp]
theorem model1Residual_eta1_iff {B : Finset ℝ} {σ γ T2 T2x T3y T1t a1x : ℝ → ℝ} {v : ℝ} :
    model1Residual_eta1 B σ γ T2 T2x T3y T1t a1x v ↔
      IsPiecewiseC1Periodic B (fun y ↦ -twoScaleFlux σ T2x T3y y + v * γ y * T2 y)
        (fun y ↦ γ y * T1t y + a1x y) := by
  unfold model1Residual_eta1; exact Iff.rfl

/-- Averaged order $\eta^2$ PDE balance (`\eqref{eq:ident_eta2}`, L535):
$\partial_t \langle \gamma T_2 \rangle =
\partial_x \langle \sigma(\partial_x T_2 + \partial_y T_3) \rangle$. -/
def model1Residual_eta2 (σ γ T2t T2xx T3xy : ℝ → ℝ) : Prop :=
  unitMean (fun y ↦ γ y * T2t y) = unitMean (fun y ↦ σ y * (T2xx y + T3xy y))

@[simp]
theorem model1Residual_eta2_iff {σ γ T2t T2xx T3xy : ℝ → ℝ} :
    model1Residual_eta2 σ γ T2t T2xx T3xy ↔
      unitMean (fun y ↦ γ y * T2t y) = unitMean (fun y ↦ σ y * (T2xx y + T3xy y)) := by
  unfold model1Residual_eta2; exact Iff.rfl

/-- Averaging the pointwise order $\eta^2$ flux balance yields `\eqref{eq:ident_eta2}`. -/
theorem model1Residual_eta2_of_flux {B : Finset ℝ} {σ γ T3 T3x T4y T2t T2xx T3xy : ℝ → ℝ} {v : ℝ}
    (h1 : IntervalIntegrable (fun y ↦ γ y * T2t y) volume 0 1)
    (h2 : IntervalIntegrable (fun y ↦ σ y * (T2xx y + T3xy y)) volume 0 1)
    (hbal : IsPiecewiseC1Periodic B
      (fun y ↦ -twoScaleFlux σ T3x T4y y + v * γ y * T3 y)
      (fun y ↦ γ y * T2t y - σ y * (T2xx y + T3xy y))) :
    model1Residual_eta2 σ γ T2t T2xx T3xy := by
  have h0 := unitMean_deriv_eq_zero hbal
  rw [unitMean_sub h1 h2] at h0
  rw [model1Residual_eta2_iff]; linarith

end TwoScaleAnsatz

/-! ### 2. Leading-Order Homogenization (Orders $\eta^{-2}$, $\eta^{-1}$, $\eta^0$) -/

section LeadingOrder

/-- Order $\eta^{-2}$ rigidity (L391–L400): any piecewise-$C^1$ $1$-periodic $T_0$ solving
$\partial_y(\sigma \partial_y T_0) = 0$ is independent of the fast variable $y$. -/
theorem order_etam2_eq_const {B : Finset ℝ} {σ T0 T0y : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hT0 : IsPiecewiseC1Periodic B T0 T0y)
    (hres : model1Residual_etam2 B σ T0y) :
    (∀ y : ℝ, T0 y = T0 0) ∧ (∀ y : ℝ, T0y y = 0) := by
  have hFc := flux_eq_const_of_deriv_eq_zero (model1Residual_etam2_iff.mp hres) fun _ _ _ ↦ rfl
  set q : ℝ := σ 0 * T0y 0
  have hT0y_eq : ∀ y : ℝ, T0y y = q * (σ y)⁻¹ := fun y ↦ by
    have hne : σ y ≠ 0 := IsPositiveLaminate.ne_zero hσ y
    calc T0y y = (σ y * T0y y) * (σ y)⁻¹ := by field_simp
      _ = q * (σ y)⁻¹ := by rw [hFc y]
  have hq0 : q = 0 := by
    have hmean := unitMean_deriv_eq_zero hT0
    rw [show T0y = fun y ↦ q * (σ y)⁻¹ from funext hT0y_eq, unitMean_smul] at hmean
    exact (mul_eq_zero.mp hmean).resolve_right (IsPositiveLaminate.inv_unitMean_pos hσ).ne'
  have hT0y0 : ∀ y : ℝ, T0y y = 0 := fun y ↦ by rw [hT0y_eq y, hq0, zero_mul]
  exact ⟨eq_const_of_isPiecewiseC1Periodic_deriv_eq_zero hT0 fun y _ _ ↦ hT0y0 y, hT0y0⟩

/-- Order $\eta^{-1}$ verification (`\eqref{eq:identif_etam1}` and `\eqref{form_T1}`, L405–L412):
`twoScaleT1` is piecewise-$C^1$ $1$-periodic and solves `model1Residual_etam1`. -/
theorem twoScaleT1_solves_etam1 {B : Finset ℝ} {σ γ P P' Q Q' : ℝ → ℝ} {v : ℝ}
    (hP : IsCellP B σ P P') (hQ : IsCellQ B σ γ v Q Q') (T1Bar T0x T0 : ℝ) :
    IsPiecewiseC1Periodic B (twoScaleT1 T1Bar T0x T0 P Q) (fun y ↦ P' y * T0x + Q' y * T0) ∧
      model1Residual_etam1 B σ γ (fun _ ↦ T0) (fun _ ↦ T0x)
        (fun y ↦ P' y * T0x + Q' y * T0) v := by
  have hP0 := isCellP_iff.mp hP
  have hQ0 := isCellQ_iff.mp hQ
  have hT1_c1 : IsPiecewiseC1Periodic B (twoScaleT1 T1Bar T0x T0 P Q)
      (fun y ↦ P' y * T0x + Q' y * T0) := by
    rw [show twoScaleT1 T1Bar T0x T0 P Q = fun y ↦ (T1Bar + T0x * P y) + T0 * Q y by
          ext y; rw [twoScaleT1_apply]; ring,
        show (fun y ↦ P' y * T0x + Q' y * T0) = fun y ↦ (0 + T0x * P' y) + T0 * Q' y by
          ext y; ring]
    exact ((isPiecewiseC1Periodic_const B T1Bar).add (hP0.c1.const_mul T0x)).add
      (hQ0.c1.const_mul T0)
  refine ⟨hT1_c1, model1Residual_etam1_iff.mpr ?_⟩
  rw [show (fun y ↦ -twoScaleFlux σ (fun _ ↦ T0x) (fun y ↦ P' y * T0x + Q' y * T0) y +
        v * γ y * T0) = fun y ↦ T0x * (σ y * P' y + σ y) + T0 * (σ y * Q' y + v * γ y) by
        ext y; rw [twoScaleFlux_apply]; ring,
      show (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ T0x * 0 + T0 * 0 by ext _; ring]
  exact (hP0.flux_c1.const_mul T0x).add (hQ0.flux_c1.const_mul T0)

/-- Leading-order homogenized equation (`\eqref{homog_order0_adim}`, L427): averaging the order
$\eta^0$ balance `\eqref{eq:order_eta0}` over $y \in [0, 1]$ yields
$\gamma_0 \partial_t\mathcal{T}_0 = \sigma_0 \partial^2_{xx}\mathcal{T}_0 +
W_0 \partial_x\mathcal{T}_0 + f$. -/
theorem homog_order0_adim {B : Finset ℝ} {σ γ P P' Q Q' T1 T1x T2y : ℝ → ℝ}
    {v T0t T0x T0xx f : ℝ}
    (hσ : IsPositiveLaminate B σ) (hγ : IsPiecewiseReg B γ)
    (hP : IsCellP B σ P P') (hQ : IsCellQ B σ γ v Q Q')
    (hres : model1Residual_eta0 B σ γ T1 T1x T2y (fun _ ↦ T0t)
      (fun y ↦ -σ y * ((P' y + 1) * T0xx + Q' y * T0x)) v f) :
    gamma0 γ * T0t = sigma0 σ * T0xx + W0 σ Q' * T0x + f := by
  have hQ0 := isCellQ_iff.mp hQ
  have hmean := unitMean_deriv_eq_zero (model1Residual_eta0_iff.mp hres)
  have h1 : (fun y ↦ γ y * T0t + -σ y * ((P' y + 1) * T0xx + Q' y * T0x) - f) =
      fun y ↦ (T0t * γ y - (sigma0 σ * T0xx + f)) - T0x * (σ y * Q' y) := by
    ext y; linear_combination -T0xx * sigma_mul_P'_add_one_eq_sigma0 hσ hP y
  have hi1 := (hγ.const_mul T0t).intervalIntegrable
  have hi2 : IntervalIntegrable (fun _ : ℝ ↦ sigma0 σ * T0xx + f) volume 0 1 :=
    intervalIntegrable_const
  have hi3 := (((IsPositiveLaminate.reg hσ).mul hQ0.c1.deriv_reg).const_mul T0x).intervalIntegrable
  rw [h1, unitMean_sub (hi1.sub hi2) hi3, unitMean_sub hi1 hi2, unitMean_smul, unitMean_const,
    unitMean_smul, ← gamma0_def, ← W0_def] at hmean
  linarith

/-- Leading-order reciprocity for capacity-only modulation (`\eqref{homog_order0_adim_recip}`,
L434): when $\sigma \equiv c > 0$, $W_0 = 0$ and
$\gamma_0 \partial_t\mathcal{T}_0 = c\,\partial^2_{xx}\mathcal{T}_0 + f$. -/
theorem homog_order0_adim_recip_sigma_const {B : Finset ℝ} {c v T0t T0x T0xx f : ℝ}
    (hc : 0 < c) {γ P P' Q Q' T1 T1x T2y : ℝ → ℝ}
    (hγ : IsPiecewiseReg B γ) (hP : IsCellP B (fun _ ↦ c) P P')
    (hQ : IsCellQ B (fun _ ↦ c) γ v Q Q')
    (hres : model1Residual_eta0 B (fun _ ↦ c) γ T1 T1x T2y (fun _ ↦ T0t)
      (fun y ↦ -c * ((P' y + 1) * T0xx + Q' y * T0x)) v f) :
    W0 (fun _ ↦ c) Q' = 0 ∧ gamma0 γ * T0t = c * T0xx + f := by
  have hW0 := W0_eq_zero_of_sigma_const hc hP hQ
  have h0 := homog_order0_adim (isPositiveLaminate_const B hc) hγ hP hQ hres
  rw [hW0, sigma0_const hc.ne', zero_mul, add_zero] at h0
  exact ⟨hW0, h0⟩

/-- Leading-order reciprocity for conductivity-only modulation (`\eqref{homog_order0_adim_recip}`,
L434): when $\gamma \equiv c$, $W_0 = 0$ and
$c\,\partial_t\mathcal{T}_0 = \sigma_0 \partial^2_{xx}\mathcal{T}_0 + f$. -/
theorem homog_order0_adim_recip_gamma_const {B : Finset ℝ} {c v T0t T0x T0xx f : ℝ}
    {σ P P' Q Q' T1 T1x T2y : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P')
    (hQ : IsCellQ B σ (fun _ ↦ c) v Q Q')
    (hres : model1Residual_eta0 B σ (fun _ ↦ c) T1 T1x T2y (fun _ ↦ T0t)
      (fun y ↦ -σ y * ((P' y + 1) * T0xx + Q' y * T0x)) v f) :
    W0 σ Q' = 0 ∧ c * T0t = sigma0 σ * T0xx + f := by
  obtain ⟨_, _, hW0⟩ := Q_eq_zero_of_gamma_const hσ hP hQ
  have h0 := homog_order0_adim hσ (isPiecewiseReg_const B c) hP hQ hres
  rw [hW0, gamma0_const, zero_mul, add_zero] at h0
  exact ⟨hW0, h0⟩

end LeadingOrder

/-! ### 3. First-Order Homogenization (Order $\eta^1$) -/

section FirstOrder

/-- Verification of the first-order cell PDE `\eqref{syst:T_2}` (L443–L455): given $P, Q, R, S, V,
A$ and `\eqref{homog_order0_adim}`, `twoScaleT2` solves `model1Residual_eta0`. -/
theorem twoScaleT2_solves_eta0 {B : Finset ℝ}
    {σ γ P P' Q Q' R R' S S' V V' A A' : ℝ → ℝ}
    {v T2Bar T1x T1Bar T0xx T0x T0t T0 f : ℝ}
    (hσ : IsPositiveLaminate B σ)
    (hP : IsCellP B σ P P') (hQ : IsCellQ B σ γ v Q Q')
    (hR : IsCellR B σ γ P Q Q' R R' v) (hS : IsCellS B σ γ P S S')
    (hV : IsCellV B σ γ Q V V' v) (hA : IsCellA B σ P A A')
    (h0 : gamma0 γ * T0t = sigma0 σ * T0xx + W0 σ Q' * T0x + f) :
    IsPiecewiseC1Periodic B (twoScaleT2 T2Bar T1x T1Bar T0x T0t T0 f P Q R S V A)
      (fun y ↦ P' y * T1x + Q' y * T1Bar + R' y * T0x + S' y * T0t + V' y * T0 + A' y * f) ∧
    model1Residual_eta0 B σ γ (twoScaleT1 T1Bar T0x T0 P Q)
      (twoScaleT1 T1x T0xx T0x P Q)
      (fun y ↦ P' y * T1x + Q' y * T1Bar + R' y * T0x + S' y * T0t + V' y * T0 + A' y * f)
      (fun _ ↦ T0t) (fun y ↦ -σ y * ((P' y + 1) * T0xx + Q' y * T0x)) v f := by
  have hP0 := isCellP_iff.mp hP; have hQ0 := isCellQ_iff.mp hQ; have hR0 := isCellR_iff.mp hR
  have hS0 := isCellS_iff.mp hS; have hV0 := isCellV_iff.mp hV; have hA0 := isCellA_iff.mp hA
  have hs0 : sigma0 σ ≠ 0 := sigma0_ne_zero hσ
  have hT2_c1 : IsPiecewiseC1Periodic B (twoScaleT2 T2Bar T1x T1Bar T0x T0t T0 f P Q R S V A)
      (fun y ↦ P' y * T1x + Q' y * T1Bar + R' y * T0x + S' y * T0t + V' y * T0 + A' y * f) := by
    rw [show twoScaleT2 T2Bar T1x T1Bar T0x T0t T0 f P Q R S V A =
          fun y ↦ (((((T2Bar + T1x * P y) + T1Bar * Q y) + T0x * R y) +
            T0t * S y) + T0 * V y) + f * A y by ext y; rw [twoScaleT2_apply]; ring,
        show (fun y ↦ P' y * T1x + Q' y * T1Bar + R' y * T0x + S' y * T0t +
            V' y * T0 + A' y * f) =
          fun y ↦ (((((0 + T1x * P' y) + T1Bar * Q' y) + T0x * R' y) +
            T0t * S' y) + T0 * V' y) + f * A' y by ext y; ring]
    exact ((((((isPiecewiseC1Periodic_const B T2Bar).add (hP0.c1.const_mul T1x)).add
      (hQ0.c1.const_mul T1Bar)).add (hR0.c1.const_mul T0x)).add
      (hS0.c1.const_mul T0t)).add (hV0.c1.const_mul T0)).add (hA0.c1.const_mul f)
  have hT0xx : T0xx = (sigma0 σ)⁻¹ * (gamma0 γ * T0t - W0 σ Q' * T0x - f) := by
    calc T0xx = (sigma0 σ)⁻¹ * (sigma0 σ * T0xx) := by field_simp
      _ = _ := by congr 1; linarith
  refine ⟨hT2_c1, model1Residual_eta0_iff.mpr ?_⟩
  rw [show (fun y ↦ -twoScaleFlux σ (twoScaleT1 T1x T0xx T0x P Q)
        (fun y ↦ P' y * T1x + Q' y * T1Bar + R' y * T0x + S' y * T0t + V' y * T0 + A' y * f) y +
        v * γ y * twoScaleT1 T1Bar T0x T0 P Q y) =
      fun y ↦ (((((T1x * (σ y * P' y + σ y) + T1Bar * (σ y * Q' y + v * γ y)) +
        T0x * (σ y * R' y + (v * γ y * P y + σ y * Q y -
          W0 σ Q' / sigma0 σ * (σ y * P y)))) +
        T0t * (σ y * S' y + gamma0 γ / sigma0 σ * (σ y * P y))) +
        T0 * (σ y * V' y + v * γ y * Q y)) +
        f * (σ y * A' y + -(sigma0 σ)⁻¹ * (σ y * P y))) by
        ext y; simp only [twoScaleFlux_apply, twoScaleT1_apply, hT0xx]; field_simp; ring,
      show (fun y ↦ γ y * T0t + -σ y * ((P' y + 1) * T0xx + Q' y * T0x) - f) =
      fun y ↦ (((((T1x * 0 + T1Bar * 0) + T0x * (-σ y * Q' y + W0 σ Q')) +
        T0t * (γ y - gamma0 γ)) + T0 * 0) + f * 0) by
        ext y; linear_combination -T0xx * sigma_mul_P'_add_one_eq_sigma0 hσ hP y + h0]
  exact (((((hP0.flux_c1.const_mul T1x).add (hQ0.flux_c1.const_mul T1Bar)).add
    (hR0.flux_c1.const_mul T0x)).add (hS0.flux_c1.const_mul T0t)).add
    (hV0.flux_c1.const_mul T0)).add (hA0.flux_c1.const_mul f)

/-- First-order homogenized source operator $\mathcal{F}(\mathcal{T}_0)$
(`\eqref{source_term_F}`, L469). -/
noncomputable def model1SourceF (σ γ P Q Q' R' V' : ℝ → ℝ) (T0xx T0x : ℝ) : ℝ :=
  (unitMean (fun y ↦ σ y * (Q y + R' y)) -
      W0 σ Q' / sigma0 σ * unitMean (fun y ↦ σ y * P y) -
        sigma0 σ / gamma0 γ * unitMean (fun y ↦ γ y * Q y)) * T0xx +
    (unitMean (fun y ↦ σ y * V' y) -
      W0 σ Q' / gamma0 γ * unitMean (fun y ↦ γ y * Q y)) * T0x

theorem model1SourceF_def (σ γ P Q Q' R' V' : ℝ → ℝ) (T0xx T0x : ℝ) :
    model1SourceF σ γ P Q Q' R' V' T0xx T0x =
      (unitMean (fun y ↦ σ y * (Q y + R' y)) -
          W0 σ Q' / sigma0 σ * unitMean (fun y ↦ σ y * P y) -
            sigma0 σ / gamma0 γ * unitMean (fun y ↦ γ y * Q y)) * T0xx +
        (unitMean (fun y ↦ σ y * V' y) -
          W0 σ Q' / gamma0 γ * unitMean (fun y ↦ γ y * Q y)) * T0x := by
  unfold model1SourceF; rfl

/-- First-order homogenized forcing operator $\mathcal{A}(f)$ (`\eqref{source_term_A}`, L474). -/
noncomputable def model1SourceA (γ Q : ℝ → ℝ) (f : ℝ) : ℝ :=
  -(gamma0 γ)⁻¹ * unitMean (fun y ↦ γ y * Q y) * f

theorem model1SourceA_def (γ Q : ℝ → ℝ) (f : ℝ) :
    model1SourceA γ Q f = -(gamma0 γ)⁻¹ * unitMean (fun y ↦ γ y * Q y) * f := by
  unfold model1SourceA; rfl

/-- Relationship between `\eqref{source_term_F}` and $\mathcal{C}_1, \mathcal{C}_2$
(`\eqref{def_C_i}`, L515–L516). -/
theorem model1SourceF_eq_coeffC {B : Finset ℝ} {σ γ P P' Q Q' R' V V' : ℝ → ℝ} {v : ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P') (hV : IsCellV B σ γ Q V V' v)
    (T0xx T0x : ℝ) :
    model1SourceF σ γ P Q Q' R' V' T0xx T0x =
      -sigma0 σ * coeffC1 σ γ P Q Q' R' * T0xx -
        sigma0 σ * coeffC2 σ γ P' Q Q' v * T0x := by
  have hs0 : sigma0 σ ≠ 0 := sigma0_ne_zero hσ
  rw [model1SourceF_def, coeffC1_def, coeffC2_def, eq_IPP6 hσ hP hV]
  field_simp; ring

/-- First-order homogenized equation (`\eqref{effective_eq_order1}`, L464): averaging the order
$\eta^1$ balance `\eqref{identif:ordereta}` with `\eqref{form_T1}`, `\eqref{form_T2}`,
`\eqref{homog_order0_adim}`, $\partial_x\eqref{homog_order0_adim}`, `\eqref{eq:IPP4}`, and
`\eqref{eq:IPP8}` yields
$\gamma_0\partial_t\mathcal{T}_1 - \sigma_0\partial^2_{xx}\mathcal{T}_1 -
W_0\partial_x\mathcal{T}_1 = \mathcal{F}(\mathcal{T}_0) + \mathcal{A}(f)$. -/
theorem effective_eq_order1 {B : Finset ℝ}
    {σ γ P P' Q Q' R R' S S' V V' A A' T2 T2x T3y : ℝ → ℝ}
    {v T1t T1xx T1x T0xxx T0xx T0tx T0x T0t f fx : ℝ}
    (hσ : IsPositiveLaminate B σ) (hγ : IsPositiveLaminate B γ)
    (hP : IsCellP B σ P P') (hQ : IsCellQ B σ γ v Q Q')
    (hR : IsCellR B σ γ P Q Q' R R' v) (hS : IsCellS B σ γ P S S')
    (hV : IsCellV B σ γ Q V V' v) (hA : IsCellA B σ P A A')
    (h0 : gamma0 γ * T0t = sigma0 σ * T0xx + W0 σ Q' * T0x + f)
    (h0x : gamma0 γ * T0tx = sigma0 σ * T0xxx + W0 σ Q' * T0xx + fx)
    (hres : model1Residual_eta1 B σ γ T2 T2x T3y
      (twoScaleT1 T1t T0tx T0t P Q)
      (fun y ↦ -σ y * (twoScaleT1 T1xx T0xxx T0xx P Q y +
        (P' y * T1xx + Q' y * T1x + R' y * T0xx + S' y * T0tx + V' y * T0x + A' y * fx))) v) :
    gamma0 γ * T1t - sigma0 σ * T1xx - W0 σ Q' * T1x =
      model1SourceF σ γ P Q Q' R' V' T0xx T0x + model1SourceA γ Q f := by
  have hreg := IsPositiveLaminate.reg hσ; have hgreg := IsPositiveLaminate.reg hγ
  have hP0 := isCellP_iff.mp hP; have hQ0 := isCellQ_iff.mp hQ; have hR0 := isCellR_iff.mp hR
  have hS0 := isCellS_iff.mp hS; have hV0 := isCellV_iff.mp hV; have hA0 := isCellA_iff.mp hA
  have hs0 : sigma0 σ ≠ 0 := sigma0_ne_zero hσ; have hg0 : gamma0 γ ≠ 0 := gamma0_ne_zero hγ
  have hmean := unitMean_deriv_eq_zero (model1Residual_eta1_iff.mp hres)
  have hexp : (fun y ↦ γ y * twoScaleT1 T1t T0tx T0t P Q y +
      -σ y * (twoScaleT1 T1xx T0xxx T0xx P Q y +
        (P' y * T1xx + Q' y * T1x + R' y * T0xx + S' y * T0tx + V' y * T0x + A' y * fx))) =
      fun y ↦ (((((T1t * γ y + T0tx * (γ y * P y)) + T0t * (γ y * Q y)) -
        (sigma0 σ * T1xx + T1x * (σ y * Q' y))) -
        (T0xxx * (σ y * P y) + T0xx * (σ y * (Q y + R' y)))) -
        (T0tx * (σ y * S' y) + T0x * (σ y * V' y))) - fx * (σ y * A' y) := by
    ext y; simp only [twoScaleT1_apply]
    linear_combination -T1xx * sigma_mul_P'_add_one_eq_sigma0 hσ hP y
  have i1 := (hgreg.const_mul T1t).intervalIntegrable
  have i2 := ((hgreg.mul hP0.c1.toIsPiecewiseReg).const_mul T0tx).intervalIntegrable
  have i3 := ((hgreg.mul hQ0.c1.toIsPiecewiseReg).const_mul T0t).intervalIntegrable
  have i4 : IntervalIntegrable (fun _ : ℝ ↦ sigma0 σ * T1xx) volume 0 1 := intervalIntegrable_const
  have i5 := ((hreg.mul hQ0.c1.deriv_reg).const_mul T1x).intervalIntegrable
  have i6 := ((hreg.mul hP0.c1.toIsPiecewiseReg).const_mul T0xxx).intervalIntegrable
  have i7 := ((hreg.mul (hQ0.c1.toIsPiecewiseReg.add hR0.c1.deriv_reg)).const_mul
    T0xx).intervalIntegrable
  have i8 := ((hreg.mul hS0.c1.deriv_reg).const_mul T0tx).intervalIntegrable
  have i9 := ((hreg.mul hV0.c1.deriv_reg).const_mul T0x).intervalIntegrable
  have i10 := ((hreg.mul hA0.c1.deriv_reg).const_mul fx).intervalIntegrable
  rw [hexp,
    unitMean_sub ((((i1.add i2).add i3).sub (i4.add i5)).sub (i6.add i7) |>.sub (i8.add i9)) i10,
    unitMean_sub ((((i1.add i2).add i3).sub (i4.add i5)).sub (i6.add i7)) (i8.add i9),
    unitMean_sub (((i1.add i2).add i3).sub (i4.add i5)) (i6.add i7),
    unitMean_sub ((i1.add i2).add i3) (i4.add i5),
    unitMean_add (i1.add i2) i3, unitMean_add i1 i2, unitMean_add i4 i5, unitMean_add i6 i7,
    unitMean_add i8 i9, unitMean_const, unitMean_smul, unitMean_smul, unitMean_smul,
    unitMean_smul, unitMean_smul, unitMean_smul, unitMean_smul, unitMean_smul, unitMean_smul,
    ← gamma0_def, show unitMean (fun y ↦ σ y * Q' y) = W0 σ Q' from (W0_def σ Q').symm,
    eq_IPP4 hσ hgreg hP hS, eq_IPP8 hσ hP hA] at hmean
  have hT0t : T0t = (gamma0 γ)⁻¹ * (sigma0 σ * T0xx + W0 σ Q' * T0x + f) := by
    calc T0t = (gamma0 γ)⁻¹ * (gamma0 γ * T0t) := by field_simp
      _ = _ := by rw [h0]
  have hT0xxx : T0xxx = (sigma0 σ)⁻¹ * (gamma0 γ * T0tx - W0 σ Q' * T0xx - fx) := by
    calc T0xxx = (sigma0 σ)⁻¹ * (sigma0 σ * T0xxx) := by field_simp
      _ = _ := by congr 1; linarith
  rw [hT0t, hT0xxx] at hmean
  rw [model1SourceF_def, model1SourceA_def]
  have hsub : (gamma0 γ * T1t - sigma0 σ * T1xx - W0 σ Q' * T1x) -
      ((unitMean (fun y ↦ σ y * (Q y + R' y)) -
          W0 σ Q' / sigma0 σ * unitMean (fun y ↦ σ y * P y) -
            sigma0 σ / gamma0 γ * unitMean (fun y ↦ γ y * Q y)) * T0xx +
        (unitMean (fun y ↦ σ y * V' y) -
          W0 σ Q' / gamma0 γ * unitMean (fun y ↦ γ y * Q y)) * T0x +
        -(gamma0 γ)⁻¹ * unitMean (fun y ↦ γ y * Q y) * f) = 0 := by
    rw [← hmean]; field_simp; ring
  linarith

private lemma model1Source_zero_sigma1 {B : Finset ℝ} {γ P P' Q Q' R R' V V' : ℝ → ℝ} {v : ℝ}
    (hγ : IsPositiveLaminate B γ) (hP : IsCellP B (fun _ ↦ 1) P P')
    (hQ : IsCellQ B (fun _ ↦ 1) γ v Q Q') (hR : IsCellR B (fun _ ↦ 1) γ P Q Q' R R' v)
    (hV : IsCellV B (fun _ ↦ 1) γ Q V V' v) (a b g : ℝ) :
    model1SourceF (fun _ ↦ 1) γ P Q Q' R' V' a b = 0 ∧ model1SourceA γ Q g = 0 := by
  have hσ := isPositiveLaminate_const B zero_lt_one
  have hQ0 := isCellQ_iff.mp hQ; have hR0 := isCellR_iff.mp hR
  obtain ⟨_, hP'0⟩ := P_eq_zero_of_sigma_const zero_lt_one hP
  have hW0 := W0_eq_zero_of_sigma_const zero_lt_one hP hQ
  have hγQ := unitMean_gamma_mul_Q_eq_zero (IsPositiveLaminate.reg hγ) hQ
  have hV' : unitMean (fun y ↦ (1 : ℝ) * V' y) = 0 := by
    rw [eq_IPP6 hσ hP hV, show (fun y ↦ γ y * Q y * P' y) = fun _ ↦ 0 by ext y; simp [hP'0 y],
      unitMean_zero, mul_zero]
  have hQR' : unitMean (fun y ↦ (1 : ℝ) * (Q y + R' y)) = 0 := by
    rw [show (fun y ↦ (1 : ℝ) * (Q y + R' y)) = fun y ↦ Q y + R' y by ext y; ring,
      unitMean_add hQ0.c1.toIsPiecewiseReg.intervalIntegrable hR0.c1.deriv_reg.intervalIntegrable,
      hQ0.mean_zero, unitMean_deriv_eq_zero hR0.c1, add_zero]
  exact ⟨by rw [model1SourceF_def, hQR', hW0, hγQ, hV']; ring,
    by rw [model1SourceA_def, hγQ]; ring⟩

private lemma model1Source_zero_rho1 {B : Finset ℝ} {σ P P' Q Q' R R' V V' : ℝ → ℝ} {v : ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P')
    (hQ : IsCellQ B σ (fun _ ↦ 1) v Q Q') (hR : IsCellR B σ (fun _ ↦ 1) P Q Q' R R' v)
    (hV : IsCellV B σ (fun _ ↦ 1) Q V V' v) (a b g : ℝ) :
    model1SourceF σ (fun _ ↦ 1) P Q Q' R' V' a b = 0 ∧ model1SourceA (fun _ ↦ 1) Q g = 0 := by
  have hP0 := isCellP_iff.mp hP
  obtain ⟨hQ0, hQ'0, hW0⟩ := Q_eq_zero_of_gamma_const hσ hP hQ
  have hγQ : unitMean (fun y ↦ (1 : ℝ) * Q y) = 0 := by
    rw [show (fun y ↦ (1 : ℝ) * Q y) = fun _ ↦ 0 by ext y; simp [hQ0 y], unitMean_zero]
  have hV' : unitMean (fun y ↦ σ y * V' y) = 0 := by
    rw [eq_IPP6 hσ hP hV, show (fun y ↦ (1 : ℝ) * Q y * P' y) = fun _ ↦ 0 by ext y; simp [hQ0 y],
      unitMean_zero, mul_zero]
  have hσQ'P : unitMean (fun y ↦ σ y * Q' y * P y) = 0 := by
    rw [unitMean_congr_off_finset B (g := fun _ ↦ (0 : ℝ))
      (fun y hy hyB ↦ by simp [hQ'0 y hy hyB]), unitMean_zero]
  have hR' : unitMean (fun y ↦ σ y * R' y) = 0 := by
    rw [eq_IPP2 hσ (isPiecewiseReg_const B 1) hP hQ hR,
      show (fun y ↦ (1 : ℝ) * P y * P' y) = fun y ↦ P y * P' y by ext y; ring,
      unitMean_self_mul_deriv_eq_zero hP0.c1,
      show (fun y ↦ σ y * Q y * P' y) = fun _ ↦ 0 by ext y; simp [hQ0 y],
      hσQ'P, unitMean_zero, hW0]
    ring
  have hQR' : unitMean (fun y ↦ σ y * (Q y + R' y)) = 0 := by
    rw [show (fun y ↦ σ y * (Q y + R' y)) = fun y ↦ σ y * R' y by ext y; simp [hQ0 y], hR']
  exact ⟨by rw [model1SourceF_def, hQR', hW0, hγQ, hV']; ring,
    by rw [model1SourceA_def, hγQ]; ring⟩

/-- First-order reciprocity for capacity-only modulation (`\eqref{effective_eq_order1_sigma1}`,
L487): when $\sigma \equiv 1$, $\mathcal{F}(\mathcal{T}_0) + \mathcal{A}(f) = 0$ and
$\gamma_0 \partial_t\mathcal{T}_1 - \partial^2_{xx}\mathcal{T}_1 = 0$. -/
theorem effective_eq_order1_sigma1 {B : Finset ℝ}
    {γ P P' Q Q' R R' S S' V V' A A' T2 T2x T3y : ℝ → ℝ}
    {v T1t T1xx T1x T0xxx T0xx T0tx T0x T0t f fx : ℝ}
    (hγ : IsPositiveLaminate B γ)
    (hP : IsCellP B (fun _ ↦ 1) P P') (hQ : IsCellQ B (fun _ ↦ 1) γ v Q Q')
    (hR : IsCellR B (fun _ ↦ 1) γ P Q Q' R R' v) (hS : IsCellS B (fun _ ↦ 1) γ P S S')
    (hV : IsCellV B (fun _ ↦ 1) γ Q V V' v) (hA : IsCellA B (fun _ ↦ 1) P A A')
    (h0 : gamma0 γ * T0t = T0xx + f) (h0x : gamma0 γ * T0tx = T0xxx + fx)
    (hres : model1Residual_eta1 B (fun _ ↦ 1) γ T2 T2x T3y
      (twoScaleT1 T1t T0tx T0t P Q)
      (fun y ↦ -1 * (twoScaleT1 T1xx T0xxx T0xx P Q y +
        (P' y * T1xx + Q' y * T1x + R' y * T0xx + S' y * T0tx + V' y * T0x + A' y * fx))) v) :
    model1SourceF (fun _ ↦ 1) γ P Q Q' R' V' T0xx T0x + model1SourceA γ Q f = 0 ∧
      gamma0 γ * T1t - T1xx = 0 := by
  have hσ := isPositiveLaminate_const B zero_lt_one
  have hW0 := W0_eq_zero_of_sigma_const zero_lt_one hP hQ
  obtain ⟨hF0, hA0⟩ := model1Source_zero_sigma1 hγ hP hQ hR hV T0xx T0x f
  have h0' : gamma0 γ * T0t = sigma0 (fun _ ↦ 1) * T0xx + W0 (fun _ ↦ 1) Q' * T0x + f := by
    rw [sigma0_one, hW0]; linarith
  have h0x' : gamma0 γ * T0tx = sigma0 (fun _ ↦ 1) * T0xxx + W0 (fun _ ↦ 1) Q' * T0xx + fx := by
    rw [sigma0_one, hW0]; linarith
  have heff := effective_eq_order1 hσ hγ hP hQ hR hS hV hA h0' h0x' hres
  rw [hF0, hA0, add_zero, sigma0_one, hW0, one_mul, zero_mul, sub_zero] at heff
  exact ⟨by rw [hF0, hA0, add_zero], heff⟩

/-- First-order reciprocity for conductivity-only modulation (`\eqref{effective_eq_order1_rho1}`,
L492): when $\gamma \equiv 1$, $\mathcal{F}(\mathcal{T}_0) + \mathcal{A}(f) = 0$ and
$\partial_t\mathcal{T}_1 - \sigma_0\partial^2_{xx}\mathcal{T}_1 = 0$. -/
theorem effective_eq_order1_rho1 {B : Finset ℝ}
    {σ P P' Q Q' R R' S S' V V' A A' T2 T2x T3y : ℝ → ℝ}
    {v T1t T1xx T1x T0xxx T0xx T0tx T0x T0t f fx : ℝ}
    (hσ : IsPositiveLaminate B σ)
    (hP : IsCellP B σ P P') (hQ : IsCellQ B σ (fun _ ↦ 1) v Q Q')
    (hR : IsCellR B σ (fun _ ↦ 1) P Q Q' R R' v) (hS : IsCellS B σ (fun _ ↦ 1) P S S')
    (hV : IsCellV B σ (fun _ ↦ 1) Q V V' v) (hA : IsCellA B σ P A A')
    (h0 : T0t = sigma0 σ * T0xx + f) (h0x : T0tx = sigma0 σ * T0xxx + fx)
    (hres : model1Residual_eta1 B σ (fun _ ↦ 1) T2 T2x T3y
      (twoScaleT1 T1t T0tx T0t P Q)
      (fun y ↦ -σ y * (twoScaleT1 T1xx T0xxx T0xx P Q y +
        (P' y * T1xx + Q' y * T1x + R' y * T0xx + S' y * T0tx + V' y * T0x + A' y * fx))) v) :
    model1SourceF σ (fun _ ↦ 1) P Q Q' R' V' T0xx T0x + model1SourceA (fun _ ↦ 1) Q f = 0 ∧
      T1t - sigma0 σ * T1xx = 0 := by
  have hγ := isPositiveLaminate_const B zero_lt_one
  obtain ⟨_, _, hW0⟩ := Q_eq_zero_of_gamma_const hσ hP hQ
  obtain ⟨hF0, hA0⟩ := model1Source_zero_rho1 hσ hP hQ hR hV T0xx T0x f
  have h0' : gamma0 (fun _ ↦ 1) * T0t = sigma0 σ * T0xx + W0 σ Q' * T0x + f := by
    rw [gamma0_const, hW0]; linarith
  have h0x' : gamma0 (fun _ ↦ 1) * T0tx = sigma0 σ * T0xxx + W0 σ Q' * T0xx + fx := by
    rw [gamma0_const, hW0]; linarith
  have heff := effective_eq_order1 hσ hγ hP hQ hR hS hV hA h0' h0x' hres
  rw [hF0, hA0, add_zero, gamma0_const, hW0, one_mul, zero_mul, sub_zero] at heff
  exact ⟨by rw [hF0, hA0, add_zero], heff⟩

end FirstOrder

/-! ### 4. Second-Order Homogenization (Order $\eta^2$) -/

section SecondOrder

/-- Verification of the second-order cell PDE `\eqref{syst:T_3}` (L500–L531): given the cell
solutions $P, Q, R, S, V, A, L, M, N, O, B, C$ together with `\eqref{homog_order0_adim}`,
$\partial_x\eqref{homog_order0_adim}$, and `\eqref{effective_eq_order1}`, `twoScaleT3` solves
`model1Residual_eta1` with interface continuity of $T_3$ and $-a_2 + v\gamma T_2$. -/
theorem twoScaleT3_solves_eta1 {B_set : Finset ℝ}
    {σ γ P P' Q Q' R R' S S' V V' A A' L L' M M' N N' O O' B_sol B' C C' : ℝ → ℝ}
    {v T3Bar T2x T2Bar T1xx T1x T1t T1Bar T0xxx T0xx T0tx T0x T0t T0 f fx : ℝ}
    (hσ : IsPositiveLaminate B_set σ) (hγ : IsPositiveLaminate B_set γ)
    (hP : IsCellP B_set σ P P') (hQ : IsCellQ B_set σ γ v Q Q')
    (hR : IsCellR B_set σ γ P Q Q' R R' v) (hS : IsCellS B_set σ γ P S S')
    (hV : IsCellV B_set σ γ Q V V' v) (hA : IsCellA B_set σ P A A')
    (hL : IsCellL B_set σ γ P Q Q' R R' S L L' v) (hM : IsCellM B_set σ γ P S S' M M')
    (hN : IsCellN B_set σ γ P P' Q Q' R S V V' N N' v) (hO : IsCellO B_set σ γ V O O' v)
    (hB : IsCellB B_set σ γ P Q S A B_sol B' v) (hC : IsCellC B_set σ P A A' C C')
    (h0 : gamma0 γ * T0t = sigma0 σ * T0xx + W0 σ Q' * T0x + f)
    (h0x : gamma0 γ * T0tx = sigma0 σ * T0xxx + W0 σ Q' * T0xx + fx)
    (h1 : gamma0 γ * T1t - sigma0 σ * T1xx - W0 σ Q' * T1x =
      model1SourceF σ γ P Q Q' R' V' T0xx T0x + model1SourceA γ Q f) :
    IsPiecewiseC1Periodic B_set
      (twoScaleT3 T3Bar T2x T2Bar T1x T1t T1Bar T0xx T0tx T0x T0 f fx
        P Q R S V L M N O B_sol C)
      (fun y ↦ P' y * T2x + Q' y * T2Bar + R' y * T1x + S' y * T1t + V' y * T1Bar +
        L' y * T0xx + M' y * T0tx + N' y * T0x + O' y * T0 + B' y * f + C' y * fx) ∧
    model1Residual_eta1 B_set σ γ
      (twoScaleT2 T2Bar T1x T1Bar T0x T0t T0 f P Q R S V A)
      (twoScaleT2 T2x T1xx T1x T0xx T0tx T0x fx P Q R S V A)
      (fun y ↦ P' y * T2x + Q' y * T2Bar + R' y * T1x + S' y * T1t + V' y * T1Bar +
        L' y * T0xx + M' y * T0tx + N' y * T0x + O' y * T0 + B' y * f + C' y * fx)
      (twoScaleT1 T1t T0tx T0t P Q)
      (fun y ↦ -σ y * (twoScaleT1 T1xx T0xxx T0xx P Q y +
        (P' y * T1xx + Q' y * T1x + R' y * T0xx + S' y * T0tx + V' y * T0x + A' y * fx))) v := by
  have hP0 := isCellP_iff.mp hP; have hQ0 := isCellQ_iff.mp hQ; have hR0 := isCellR_iff.mp hR
  have hS0 := isCellS_iff.mp hS; have hV0 := isCellV_iff.mp hV; have hA0 := isCellA_iff.mp hA
  have hL0 := isCellL_iff.mp hL; have hM0 := isCellM_iff.mp hM; have hN0 := isCellN_iff.mp hN
  have hO0 := isCellO_iff.mp hO; have hB0 := isCellB_iff.mp hB; have hC0 := isCellC_iff.mp hC
  have hs0 : sigma0 σ ≠ 0 := sigma0_ne_zero hσ; have hg0 : gamma0 γ ≠ 0 := gamma0_ne_zero hγ
  have hT3_c1 : IsPiecewiseC1Periodic B_set
      (twoScaleT3 T3Bar T2x T2Bar T1x T1t T1Bar T0xx T0tx T0x T0 f fx P Q R S V L M N O B_sol C)
      (fun y ↦ P' y * T2x + Q' y * T2Bar + R' y * T1x + S' y * T1t + V' y * T1Bar +
        L' y * T0xx + M' y * T0tx + N' y * T0x + O' y * T0 + B' y * f + C' y * fx) := by
    rw [show twoScaleT3 T3Bar T2x T2Bar T1x T1t T1Bar T0xx T0tx T0x T0 f fx
          P Q R S V L M N O B_sol C =
        fun y ↦ ((((((((((T3Bar + T2x * P y) + T2Bar * Q y) + T1x * R y) + T1t * S y) +
          T1Bar * V y) + T0xx * L y) + T0tx * M y) + T0x * N y) + T0 * O y) + f * B_sol y) +
          fx * C y by ext y; rw [twoScaleT3_apply]; ring,
        show (fun y ↦ P' y * T2x + Q' y * T2Bar + R' y * T1x + S' y * T1t + V' y * T1Bar +
          L' y * T0xx + M' y * T0tx + N' y * T0x + O' y * T0 + B' y * f + C' y * fx) =
        fun y ↦ ((((((((((0 + T2x * P' y) + T2Bar * Q' y) + T1x * R' y) + T1t * S' y) +
          T1Bar * V' y) + T0xx * L' y) + T0tx * M' y) + T0x * N' y) + T0 * O' y) + f * B' y) +
          fx * C' y by ext y; ring]
    exact (((((((((((isPiecewiseC1Periodic_const B_set T3Bar).add (hP0.c1.const_mul T2x)).add
      (hQ0.c1.const_mul T2Bar)).add (hR0.c1.const_mul T1x)).add (hS0.c1.const_mul T1t)).add
      (hV0.c1.const_mul T1Bar)).add (hL0.c1.const_mul T0xx)).add (hM0.c1.const_mul T0tx)).add
      (hN0.c1.const_mul T0x)).add (hO0.c1.const_mul T0)).add (hB0.c1.const_mul f)).add
      (hC0.c1.const_mul fx)
  have hT0t : T0t = (gamma0 γ)⁻¹ * (sigma0 σ * T0xx + W0 σ Q' * T0x + f) := by
    calc T0t = (gamma0 γ)⁻¹ * (gamma0 γ * T0t) := by field_simp
      _ = _ := by rw [h0]
  have hT0xxx : T0xxx = (sigma0 σ)⁻¹ * (gamma0 γ * T0tx - W0 σ Q' * T0xx - fx) := by
    calc T0xxx = (sigma0 σ)⁻¹ * (sigma0 σ * T0xxx) := by field_simp
      _ = _ := by congr 1; linarith
  have h1' : gamma0 γ * T1t - sigma0 σ * T1xx - W0 σ Q' * T1x =
      -sigma0 σ * coeffC1 σ γ P Q Q' R' * T0xx - sigma0 σ * coeffC2 σ γ P' Q Q' v * T0x -
        (gamma0 γ)⁻¹ * unitMean (fun y ↦ γ y * Q y) * f := by
    rw [h1, model1SourceF_eq_coeffC hσ hP hV, model1SourceA_def]; ring
  have hT1xx : T1xx = (sigma0 σ)⁻¹ * (gamma0 γ * T1t - W0 σ Q' * T1x +
      sigma0 σ * coeffC1 σ γ P Q Q' R' * T0xx + sigma0 σ * coeffC2 σ γ P' Q Q' v * T0x +
      (gamma0 γ)⁻¹ * unitMean (fun y ↦ γ y * Q y) * f) := by
    calc T1xx = (sigma0 σ)⁻¹ * (sigma0 σ * T1xx) := by field_simp
      _ = _ := by congr 1; linarith
  refine ⟨hT3_c1, model1Residual_eta1_iff.mpr ?_⟩
  rw [show (fun y ↦ -twoScaleFlux σ (twoScaleT2 T2x T1xx T1x T0xx T0tx T0x fx P Q R S V A)
        (fun y ↦ P' y * T2x + Q' y * T2Bar + R' y * T1x + S' y * T1t + V' y * T1Bar +
          L' y * T0xx + M' y * T0tx + N' y * T0x + O' y * T0 + B' y * f + C' y * fx) y +
        v * γ y * twoScaleT2 T2Bar T1x T1Bar T0x T0t T0 f P Q R S V A y) =
      fun y ↦ ((((((((((T2x * (σ y * P' y + σ y) + T2Bar * (σ y * Q' y + v * γ y)) +
        T1x * (σ y * R' y + (v * γ y * P y + σ y * Q y - W0 σ Q' / sigma0 σ * (σ y * P y)))) +
        T1t * (σ y * S' y + gamma0 γ / sigma0 σ * (σ y * P y))) +
        T1Bar * (σ y * V' y + v * γ y * Q y)) +
        T0xx * (σ y * L' y + (σ y * R y + sigma0 σ / gamma0 γ * v * γ y * S y +
          coeffC1 σ γ P Q Q' R' * (σ y * P y)))) +
        T0tx * (σ y * M' y + σ y * S y)) +
        T0x * (σ y * N' y + (σ y * (V y + coeffC2 σ γ P' Q Q' v * P y) +
          v * γ y * (R y + W0 σ Q' / gamma0 γ * S y)))) +
        T0 * (σ y * O' y + v * γ y * V y)) +
        f * (σ y * B' y + (σ y * (unitMean (fun z ↦ γ z * Q z) / (gamma0 γ * sigma0 σ) * P y) +
          v * γ y * (A y + (gamma0 γ)⁻¹ * S y)))) + fx * (σ y * C' y + σ y * A y)) by
        ext y; simp only [twoScaleFlux_apply, twoScaleT2_apply, hT0t, hT1xx]; field_simp; ring,
      show (fun y ↦ γ y * twoScaleT1 T1t T0tx T0t P Q y +
        -σ y * (twoScaleT1 T1xx T0xxx T0xx P Q y +
          (P' y * T1xx + Q' y * T1x + R' y * T0xx + S' y * T0tx + V' y * T0x + A' y * fx))) =
      fun y ↦ ((((((((((T2x * 0 + T2Bar * 0) + T1x * (-σ y * Q' y + W0 σ Q')) +
        T1t * (γ y - gamma0 γ)) + T1Bar * 0) +
        T0xx * (-σ y * (Q y + R' y) + W0 σ Q' / sigma0 σ * (σ y * P y) +
          sigma0 σ / gamma0 γ * (γ y * Q y) - sigma0 σ * coeffC1 σ γ P Q Q' R')) +
        T0tx * (-σ y * S' y + γ y * P y - gamma0 γ / sigma0 σ * (σ y * P y))) +
        T0x * (-σ y * V' y + W0 σ Q' / gamma0 γ * (γ y * Q y) -
          sigma0 σ * coeffC2 σ γ P' Q Q' v)) + T0 * 0) +
        f * (γ y / gamma0 γ * Q y - unitMean (fun z ↦ γ z * Q z) / gamma0 γ)) +
        fx * (-σ y * A' y + (sigma0 σ)⁻¹ * (σ y * P y))) by
        ext y
        simp only [twoScaleT1_apply, hT0t, hT0xxx]
        have hsplit : -σ y * (T1xx + P y * ((sigma0 σ)⁻¹ * (gamma0 γ * T0tx - W0 σ Q' * T0xx - fx))
            + Q y * T0xx + (P' y * T1xx + Q' y * T1x + R' y * T0xx + S' y * T0tx + V' y * T0x +
              A' y * fx)) = -sigma0 σ * T1xx - σ y * (P y * ((sigma0 σ)⁻¹ *
            (gamma0 γ * T0tx - W0 σ Q' * T0xx - fx)) + Q y * T0xx + (Q' y * T1x + R' y * T0xx +
              S' y * T0tx + V' y * T0x + A' y * fx)) := by
          linear_combination -T1xx * sigma_mul_P'_add_one_eq_sigma0 hσ hP y
        rw [hsplit, hT1xx]; field_simp; ring]
  exact ((((((((((hP0.flux_c1.const_mul T2x).add (hQ0.flux_c1.const_mul T2Bar)).add
    (hR0.flux_c1.const_mul T1x)).add (hS0.flux_c1.const_mul T1t)).add
    (hV0.flux_c1.const_mul T1Bar)).add (hL0.flux_c1.const_mul T0xx)).add
    (hM0.flux_c1.const_mul T0tx)).add (hN0.flux_c1.const_mul T0x)).add
    (hO0.flux_c1.const_mul T0)).add (hB0.flux_c1.const_mul f)).add (hC0.flux_c1.const_mul fx)

/-- Second-order homogenized source operator $\mathcal{E}(\mathcal{T}_0)$
(`\eqref{source_term_E}`, L546–L547). -/
noncomputable def model1SourceE (σ γ P P' Q Q' R R' S V L' M' N' O' : ℝ → ℝ) (v : ℝ)
    (T0xxx T0txx T0tx T0tt T0xx T0x T0t : ℝ) : ℝ :=
  (unitMean (fun y ↦ σ y * R y) + unitMean (fun y ↦ σ y * L' y) +
      unitMean (fun y ↦ σ y * P y) * coeffC1 σ γ P Q Q' R') * T0xxx +
    (unitMean (fun y ↦ σ y * S y) + unitMean (fun y ↦ σ y * M' y)) * T0txx -
    unitMean (fun y ↦ γ y * R y) * T0tx - unitMean (fun y ↦ γ y * S y) * T0tt +
    (unitMean (fun y ↦ σ y * V y) + unitMean (fun y ↦ σ y * N' y) +
      unitMean (fun y ↦ γ y * Q y) * (sigma0 σ / gamma0 γ) * coeffC1 σ γ P Q Q' R' +
      unitMean (fun y ↦ σ y * P y) * coeffC2 σ γ P' Q Q' v) * T0xx +
    (unitMean (fun y ↦ σ y * O' y) +
      unitMean (fun y ↦ γ y * Q y) * (sigma0 σ / gamma0 γ) * coeffC2 σ γ P' Q Q' v) * T0x -
    unitMean (fun y ↦ γ y * V y) * T0t

theorem model1SourceE_def (σ γ P P' Q Q' R R' S V L' M' N' O' : ℝ → ℝ) (v : ℝ)
    (T0xxx T0txx T0tx T0tt T0xx T0x T0t : ℝ) :
    model1SourceE σ γ P P' Q Q' R R' S V L' M' N' O' v T0xxx T0txx T0tx T0tt T0xx T0x T0t =
      (unitMean (fun y ↦ σ y * R y) + unitMean (fun y ↦ σ y * L' y) +
          unitMean (fun y ↦ σ y * P y) * coeffC1 σ γ P Q Q' R') * T0xxx +
        (unitMean (fun y ↦ σ y * S y) + unitMean (fun y ↦ σ y * M' y)) * T0txx -
        unitMean (fun y ↦ γ y * R y) * T0tx - unitMean (fun y ↦ γ y * S y) * T0tt +
        (unitMean (fun y ↦ σ y * V y) + unitMean (fun y ↦ σ y * N' y) +
          unitMean (fun y ↦ γ y * Q y) * (sigma0 σ / gamma0 γ) * coeffC1 σ γ P Q Q' R' +
          unitMean (fun y ↦ σ y * P y) * coeffC2 σ γ P' Q Q' v) * T0xx +
        (unitMean (fun y ↦ σ y * O' y) +
          unitMean (fun y ↦ γ y * Q y) * (sigma0 σ / gamma0 γ) * coeffC2 σ γ P' Q Q' v) * T0x -
        unitMean (fun y ↦ γ y * V y) * T0t := by
  unfold model1SourceE; rfl

/-- Second-order homogenized forcing operator $\mathcal{B}(f)$ (`\eqref{source_term_B}`, L554). -/
noncomputable def model1SourceB (σ γ P Q A B' C' : ℝ → ℝ) (fxx fx ft f : ℝ) : ℝ :=
  (unitMean (fun y ↦ σ y * A y) + unitMean (fun y ↦ σ y * C' y)) * fxx +
    (unitMean (fun y ↦ σ y * B' y) +
      unitMean (fun y ↦ σ y * P y) * unitMean (fun y ↦ γ y * Q y) / (gamma0 γ * sigma0 σ)) * fx -
    unitMean (fun y ↦ γ y * A y) * ft + (gamma0 γ ^ 2)⁻¹ * unitMean (fun y ↦ γ y * Q y) ^ 2 * f

theorem model1SourceB_def (σ γ P Q A B' C' : ℝ → ℝ) (fxx fx ft f : ℝ) :
    model1SourceB σ γ P Q A B' C' fxx fx ft f =
      (unitMean (fun y ↦ σ y * A y) + unitMean (fun y ↦ σ y * C' y)) * fxx +
        (unitMean (fun y ↦ σ y * B' y) +
          unitMean (fun y ↦ σ y * P y) * unitMean (fun y ↦ γ y * Q y) /
            (gamma0 γ * sigma0 σ)) * fx -
        unitMean (fun y ↦ γ y * A y) * ft +
        (gamma0 γ ^ 2)⁻¹ * unitMean (fun y ↦ γ y * Q y) ^ 2 * f := by
  unfold model1SourceB; rfl

/-- Second-order homogenized equation (`\eqref{effective_eq_order2}`, L540): inserting
`\eqref{form_T2}` and `\eqref{form_T3}` into `\eqref{eq:ident_eta2}` and using `\eqref{eq:IPP4}`,
`\eqref{effective_eq_order1}`, and $\partial_x\eqref{effective_eq_order1}` yields
$\gamma_0\partial_t\mathcal{T}_2 - \sigma_0\partial^2_{xx}\mathcal{T}_2 -
W_0\partial_x\mathcal{T}_2 = \mathcal{F}(\mathcal{T}_1) + \mathcal{E}(\mathcal{T}_0) +
\mathcal{B}(f)$. -/
theorem effective_eq_order2 {B_set : Finset ℝ}
    {σ γ P P' Q Q' R R' S S' V V' A A' L L' M M' N N' O O' B_sol B' C C' : ℝ → ℝ}
    {v T2t T2xx T2x T1xxx T1xx T1tx T1x T1t T0xxx T0txx T0tx T0tt T0xx T0x T0t fxx fx ft f : ℝ}
    (hσ : IsPositiveLaminate B_set σ) (hγ : IsPositiveLaminate B_set γ)
    (hP : IsCellP B_set σ P P') (hQ : IsCellQ B_set σ γ v Q Q')
    (hR : IsCellR B_set σ γ P Q Q' R R' v) (hS : IsCellS B_set σ γ P S S')
    (hV : IsCellV B_set σ γ Q V V' v) (hA : IsCellA B_set σ P A A')
    (hL : IsCellL B_set σ γ P Q Q' R R' S L L' v) (hM : IsCellM B_set σ γ P S S' M M')
    (hN : IsCellN B_set σ γ P P' Q Q' R S V V' N N' v) (hO : IsCellO B_set σ γ V O O' v)
    (hB : IsCellB B_set σ γ P Q S A B_sol B' v) (hC : IsCellC B_set σ P A A' C C')
    (h1 : gamma0 γ * T1t - sigma0 σ * T1xx - W0 σ Q' * T1x =
      model1SourceF σ γ P Q Q' R' V' T0xx T0x + model1SourceA γ Q f)
    (h1x : gamma0 γ * T1tx - sigma0 σ * T1xxx - W0 σ Q' * T1xx =
      model1SourceF σ γ P Q Q' R' V' T0xxx T0xx + model1SourceA γ Q fx)
    (hres : model1Residual_eta2 σ γ
      (twoScaleT2 T2t T1tx T1t T0tx T0tt T0t ft P Q R S V A)
      (twoScaleT2 T2xx T1xxx T1xx T0xxx T0txx T0xx fxx P Q R S V A)
      (fun y ↦ P' y * T2xx + Q' y * T2x + R' y * T1xx + S' y * T1tx + V' y * T1x +
        L' y * T0xxx + M' y * T0txx + N' y * T0xx + O' y * T0x + B' y * fx + C' y * fxx)) :
    gamma0 γ * T2t - sigma0 σ * T2xx - W0 σ Q' * T2x =
      model1SourceF σ γ P Q Q' R' V' T1xx T1x +
        model1SourceE σ γ P P' Q Q' R R' S V L' M' N' O' v T0xxx T0txx T0tx T0tt T0xx T0x T0t +
        model1SourceB σ γ P Q A B' C' fxx fx ft f := by
  have hreg := IsPositiveLaminate.reg hσ; have hgreg := IsPositiveLaminate.reg hγ
  have hP0 := isCellP_iff.mp hP; have hQ0 := isCellQ_iff.mp hQ; have hR0 := isCellR_iff.mp hR
  have hS0 := isCellS_iff.mp hS; have hV0 := isCellV_iff.mp hV; have hA0 := isCellA_iff.mp hA
  have hL0 := isCellL_iff.mp hL; have hM0 := isCellM_iff.mp hM; have hN0 := isCellN_iff.mp hN
  have hO0 := isCellO_iff.mp hO; have hB0 := isCellB_iff.mp hB; have hC0 := isCellC_iff.mp hC
  have hs0 : sigma0 σ ≠ 0 := sigma0_ne_zero hσ; have hg0 : gamma0 γ ≠ 0 := gamma0_ne_zero hγ
  have hbal := model1Residual_eta2_iff.mp hres
  have hlhs_eq : unitMean (fun y ↦ γ y * twoScaleT2 T2t T1tx T1t T0tx T0tt T0t ft P Q R S V A y) =
      T2t * gamma0 γ + T1tx * unitMean (fun y ↦ γ y * P y) + T1t * unitMean (fun y ↦ γ y * Q y) +
        T0tx * unitMean (fun y ↦ γ y * R y) + T0tt * unitMean (fun y ↦ γ y * S y) +
        T0t * unitMean (fun y ↦ γ y * V y) + ft * unitMean (fun y ↦ γ y * A y) := by
    have j1 := (hgreg.const_mul T2t).intervalIntegrable
    have j2 := ((hgreg.mul hP0.c1.toIsPiecewiseReg).const_mul T1tx).intervalIntegrable
    have j3 := ((hgreg.mul hQ0.c1.toIsPiecewiseReg).const_mul T1t).intervalIntegrable
    have j4 := ((hgreg.mul hR0.c1.toIsPiecewiseReg).const_mul T0tx).intervalIntegrable
    have j5 := ((hgreg.mul hS0.c1.toIsPiecewiseReg).const_mul T0tt).intervalIntegrable
    have j6 := ((hgreg.mul hV0.c1.toIsPiecewiseReg).const_mul T0t).intervalIntegrable
    have j7 := ((hgreg.mul hA0.c1.toIsPiecewiseReg).const_mul ft).intervalIntegrable
    rw [show (fun y ↦ γ y * twoScaleT2 T2t T1tx T1t T0tx T0tt T0t ft P Q R S V A y) =
          fun y ↦ (((((T2t * γ y + T1tx * (γ y * P y)) + T1t * (γ y * Q y)) +
            T0tx * (γ y * R y)) + T0tt * (γ y * S y)) + T0t * (γ y * V y)) + ft * (γ y * A y) by
          ext y; rw [twoScaleT2_apply]; ring,
      unitMean_add (((((j1.add j2).add j3).add j4).add j5).add j6) j7,
      unitMean_add ((((j1.add j2).add j3).add j4).add j5) j6,
      unitMean_add (((j1.add j2).add j3).add j4) j5, unitMean_add ((j1.add j2).add j3) j4,
      unitMean_add (j1.add j2) j3, unitMean_add j1 j2, unitMean_smul, unitMean_smul,
      unitMean_smul, unitMean_smul, unitMean_smul, unitMean_smul, unitMean_smul, ← gamma0_def]
  have hrhs_eq : unitMean (fun y ↦ σ y *
        (twoScaleT2 T2xx T1xxx T1xx T0xxx T0txx T0xx fxx P Q R S V A y +
          (P' y * T2xx + Q' y * T2x + R' y * T1xx + S' y * T1tx + V' y * T1x +
            L' y * T0xxx + M' y * T0txx + N' y * T0xx + O' y * T0x + B' y * fx + C' y * fxx))) =
      sigma0 σ * T2xx + T2x * W0 σ Q' + T1xxx * unitMean (fun y ↦ σ y * P y) +
        T1xx * unitMean (fun y ↦ σ y * (Q y + R' y)) + T1tx * unitMean (fun y ↦ σ y * S' y) +
        T1x * unitMean (fun y ↦ σ y * V' y) +
        T0xxx * (unitMean (fun y ↦ σ y * R y) + unitMean (fun y ↦ σ y * L' y)) +
        T0txx * (unitMean (fun y ↦ σ y * S y) + unitMean (fun y ↦ σ y * M' y)) +
        T0xx * (unitMean (fun y ↦ σ y * V y) + unitMean (fun y ↦ σ y * N' y)) +
        T0x * unitMean (fun y ↦ σ y * O' y) + fx * unitMean (fun y ↦ σ y * B' y) +
        fxx * (unitMean (fun y ↦ σ y * A y) + unitMean (fun y ↦ σ y * C' y)) := by
    have k1 : IntervalIntegrable (fun _ : ℝ ↦ sigma0 σ * T2xx) volume 0 1 :=
      intervalIntegrable_const
    have k2 := ((hreg.mul hQ0.c1.deriv_reg).const_mul T2x).intervalIntegrable
    have k3 := ((hreg.mul hP0.c1.toIsPiecewiseReg).const_mul T1xxx).intervalIntegrable
    have k4 := ((hreg.mul (hQ0.c1.toIsPiecewiseReg.add hR0.c1.deriv_reg)).const_mul
      T1xx).intervalIntegrable
    have k5 := ((hreg.mul hS0.c1.deriv_reg).const_mul T1tx).intervalIntegrable
    have k6 := ((hreg.mul hV0.c1.deriv_reg).const_mul T1x).intervalIntegrable
    have k7 := ((hreg.mul hR0.c1.toIsPiecewiseReg).const_mul T0xxx).intervalIntegrable
    have k8 := ((hreg.mul hL0.c1.deriv_reg).const_mul T0xxx).intervalIntegrable
    have k9 := ((hreg.mul hS0.c1.toIsPiecewiseReg).const_mul T0txx).intervalIntegrable
    have k10 := ((hreg.mul hM0.c1.deriv_reg).const_mul T0txx).intervalIntegrable
    have k11 := ((hreg.mul hV0.c1.toIsPiecewiseReg).const_mul T0xx).intervalIntegrable
    have k12 := ((hreg.mul hN0.c1.deriv_reg).const_mul T0xx).intervalIntegrable
    have k13 := ((hreg.mul hO0.c1.deriv_reg).const_mul T0x).intervalIntegrable
    have k14 := ((hreg.mul hB0.c1.deriv_reg).const_mul fx).intervalIntegrable
    have k15 := ((hreg.mul hA0.c1.toIsPiecewiseReg).const_mul fxx).intervalIntegrable
    have k16 := ((hreg.mul hC0.c1.deriv_reg).const_mul fxx).intervalIntegrable
    rw [show (fun y ↦ σ y * (twoScaleT2 T2xx T1xxx T1xx T0xxx T0txx T0xx fxx P Q R S V A y +
          (P' y * T2xx + Q' y * T2x + R' y * T1xx + S' y * T1tx + V' y * T1x + L' y * T0xxx +
            M' y * T0txx + N' y * T0xx + O' y * T0x + B' y * fx + C' y * fxx))) =
        fun y ↦ ((((((((((((((sigma0 σ * T2xx + T2x * (σ y * Q' y)) + T1xxx * (σ y * P y)) +
          T1xx * (σ y * (Q y + R' y))) + T1tx * (σ y * S' y)) + T1x * (σ y * V' y)) +
          T0xxx * (σ y * R y)) + T0xxx * (σ y * L' y)) + T0txx * (σ y * S y)) +
          T0txx * (σ y * M' y)) + T0xx * (σ y * V y)) + T0xx * (σ y * N' y)) +
          T0x * (σ y * O' y)) + fx * (σ y * B' y)) + fxx * (σ y * A y)) + fxx * (σ y * C' y) by
          ext y; rw [twoScaleT2_apply]
          linear_combination T2xx * sigma_mul_P'_add_one_eq_sigma0 hσ hP y,
      unitMean_add (((((((((((((k1.add k2).add k3).add k4).add k5).add k6).add k7).add k8).add
        k9).add k10).add k11).add k12).add k13).add k14 |>.add k15) k16,
      unitMean_add (((((((((((((k1.add k2).add k3).add k4).add k5).add k6).add k7).add k8).add
        k9).add k10).add k11).add k12).add k13).add k14) k15,
      unitMean_add ((((((((((((k1.add k2).add k3).add k4).add k5).add k6).add k7).add k8).add
        k9).add k10).add k11).add k12).add k13) k14,
      unitMean_add (((((((((((k1.add k2).add k3).add k4).add k5).add k6).add k7).add k8).add
        k9).add k10).add k11).add k12) k13,
      unitMean_add ((((((((((k1.add k2).add k3).add k4).add k5).add k6).add k7).add k8).add
        k9).add k10).add k11) k12,
      unitMean_add (((((((((k1.add k2).add k3).add k4).add k5).add k6).add k7).add k8).add
        k9).add k10) k11,
      unitMean_add ((((((((k1.add k2).add k3).add k4).add k5).add k6).add k7).add k8).add k9) k10,
      unitMean_add (((((((k1.add k2).add k3).add k4).add k5).add k6).add k7).add k8) k9,
      unitMean_add ((((((k1.add k2).add k3).add k4).add k5).add k6).add k7) k8,
      unitMean_add (((((k1.add k2).add k3).add k4).add k5).add k6) k7,
      unitMean_add ((((k1.add k2).add k3).add k4).add k5) k6,
      unitMean_add (((k1.add k2).add k3).add k4) k5, unitMean_add ((k1.add k2).add k3) k4,
      unitMean_add (k1.add k2) k3, unitMean_add k1 k2, unitMean_const,
      unitMean_smul, unitMean_smul, unitMean_smul, unitMean_smul, unitMean_smul, unitMean_smul,
      unitMean_smul, unitMean_smul, unitMean_smul, unitMean_smul, unitMean_smul, unitMean_smul,
      unitMean_smul, unitMean_smul, unitMean_smul,
      show unitMean (fun y ↦ σ y * Q' y) = W0 σ Q' from (W0_def σ Q').symm]
    ring
  rw [hlhs_eq, hrhs_eq, eq_IPP4 hσ hgreg hP hS] at hbal
  have h1' : gamma0 γ * T1t - sigma0 σ * T1xx - W0 σ Q' * T1x =
      -sigma0 σ * coeffC1 σ γ P Q Q' R' * T0xx - sigma0 σ * coeffC2 σ γ P' Q Q' v * T0x -
        (gamma0 γ)⁻¹ * unitMean (fun y ↦ γ y * Q y) * f := by
    rw [h1, model1SourceF_eq_coeffC hσ hP hV, model1SourceA_def]; ring
  have h1x' : gamma0 γ * T1tx - sigma0 σ * T1xxx - W0 σ Q' * T1xx =
      -sigma0 σ * coeffC1 σ γ P Q Q' R' * T0xxx - sigma0 σ * coeffC2 σ γ P' Q Q' v * T0xx -
        (gamma0 γ)⁻¹ * unitMean (fun y ↦ γ y * Q y) * fx := by
    rw [h1x, model1SourceF_eq_coeffC hσ hP hV, model1SourceA_def]; ring
  have hT1t : T1t = (gamma0 γ)⁻¹ * (sigma0 σ * T1xx + W0 σ Q' * T1x -
      sigma0 σ * coeffC1 σ γ P Q Q' R' * T0xx - sigma0 σ * coeffC2 σ γ P' Q Q' v * T0x -
      (gamma0 γ)⁻¹ * unitMean (fun y ↦ γ y * Q y) * f) := by
    calc T1t = (gamma0 γ)⁻¹ * (gamma0 γ * T1t) := by field_simp
      _ = _ := by congr 1; linarith
  have hT1xxx : T1xxx = (sigma0 σ)⁻¹ * (gamma0 γ * T1tx - W0 σ Q' * T1xx +
      sigma0 σ * coeffC1 σ γ P Q Q' R' * T0xxx + sigma0 σ * coeffC2 σ γ P' Q Q' v * T0xx +
      (gamma0 γ)⁻¹ * unitMean (fun y ↦ γ y * Q y) * fx) := by
    calc T1xxx = (sigma0 σ)⁻¹ * (sigma0 σ * T1xxx) := by field_simp
      _ = _ := by congr 1; linarith
  rw [hT1t, hT1xxx] at hbal
  rw [model1SourceF_def, model1SourceE_def, model1SourceB_def]
  have hsub : (gamma0 γ * T2t - sigma0 σ * T2xx - W0 σ Q' * T2x) -
      (((unitMean (fun y ↦ σ y * (Q y + R' y)) - W0 σ Q' / sigma0 σ * unitMean (fun y ↦ σ y * P y)
          - sigma0 σ / gamma0 γ * unitMean (fun y ↦ γ y * Q y)) * T1xx +
        (unitMean (fun y ↦ σ y * V' y) - W0 σ Q' / gamma0 γ * unitMean (fun y ↦ γ y * Q y)) * T1x)
      + ((unitMean (fun y ↦ σ y * R y) + unitMean (fun y ↦ σ y * L' y) +
          unitMean (fun y ↦ σ y * P y) * coeffC1 σ γ P Q Q' R') * T0xxx +
        (unitMean (fun y ↦ σ y * S y) + unitMean (fun y ↦ σ y * M' y)) * T0txx -
        unitMean (fun y ↦ γ y * R y) * T0tx - unitMean (fun y ↦ γ y * S y) * T0tt +
        (unitMean (fun y ↦ σ y * V y) + unitMean (fun y ↦ σ y * N' y) +
          unitMean (fun y ↦ γ y * Q y) * (sigma0 σ / gamma0 γ) * coeffC1 σ γ P Q Q' R' +
          unitMean (fun y ↦ σ y * P y) * coeffC2 σ γ P' Q Q' v) * T0xx +
        (unitMean (fun y ↦ σ y * O' y) +
          unitMean (fun y ↦ γ y * Q y) * (sigma0 σ / gamma0 γ) * coeffC2 σ γ P' Q Q' v) * T0x -
        unitMean (fun y ↦ γ y * V y) * T0t) +
      ((unitMean (fun y ↦ σ y * A y) + unitMean (fun y ↦ σ y * C' y)) * fxx +
        (unitMean (fun y ↦ σ y * B' y) + unitMean (fun y ↦ σ y * P y) *
          unitMean (fun y ↦ γ y * Q y) / (gamma0 γ * sigma0 σ)) * fx -
        unitMean (fun y ↦ γ y * A y) * ft +
        (gamma0 γ ^ 2)⁻¹ * unitMean (fun y ↦ γ y * Q y) ^ 2 * f)) = 0 := by
    have hbal0 : (T2t * gamma0 γ + T1tx * unitMean (fun y ↦ γ y * P y) +
        (gamma0 γ)⁻¹ * (sigma0 σ * T1xx + W0 σ Q' * T1x - sigma0 σ * coeffC1 σ γ P Q Q' R' * T0xx
          - sigma0 σ * coeffC2 σ γ P' Q Q' v * T0x -
          (gamma0 γ)⁻¹ * unitMean (fun y ↦ γ y * Q y) * f) * unitMean (fun y ↦ γ y * Q y) +
        T0tx * unitMean (fun y ↦ γ y * R y) + T0tt * unitMean (fun y ↦ γ y * S y) +
        T0t * unitMean (fun y ↦ γ y * V y) + ft * unitMean (fun y ↦ γ y * A y)) -
      (sigma0 σ * T2xx + T2x * W0 σ Q' + (sigma0 σ)⁻¹ * (gamma0 γ * T1tx - W0 σ Q' * T1xx +
          sigma0 σ * coeffC1 σ γ P Q Q' R' * T0xxx + sigma0 σ * coeffC2 σ γ P' Q Q' v * T0xx +
          (gamma0 γ)⁻¹ * unitMean (fun y ↦ γ y * Q y) * fx) * unitMean (fun y ↦ σ y * P y) +
        T1xx * unitMean (fun y ↦ σ y * (Q y + R' y)) + T1tx * (unitMean (fun y ↦ γ y * P y) -
          gamma0 γ / sigma0 σ * unitMean (fun y ↦ σ y * P y)) +
        T1x * unitMean (fun y ↦ σ y * V' y) +
        T0xxx * (unitMean (fun y ↦ σ y * R y) + unitMean (fun y ↦ σ y * L' y)) +
        T0txx * (unitMean (fun y ↦ σ y * S y) + unitMean (fun y ↦ σ y * M' y)) +
        T0xx * (unitMean (fun y ↦ σ y * V y) + unitMean (fun y ↦ σ y * N' y)) +
        T0x * unitMean (fun y ↦ σ y * O' y) + fx * unitMean (fun y ↦ σ y * B' y) +
        fxx * (unitMean (fun y ↦ σ y * A y) + unitMean (fun y ↦ σ y * C' y))) = 0 := by linarith
    rw [← hbal0]; field_simp; ring
  linarith

end SecondOrder

/-! ### 5. Main Theorem 1: Capacity-Only Modulation Non-Reciprocity ($\sigma \equiv 1$) -/

section CapacityOnlyNonReciprocity

/-- Non-reciprocity coefficient $\mathcal{N}_\gamma = -\langle \gamma R \rangle$ for
capacity-only modulation (`\eqref{def_NR_term_sigma1}`, L572). -/
noncomputable def nonRecipCoeffGamma (γ R : ℝ → ℝ) : ℝ :=
  -unitMean (fun y ↦ γ y * R y)

theorem nonRecipCoeffGamma_def (γ R : ℝ → ℝ) :
    nonRecipCoeffGamma γ R = -unitMean (fun y ↦ γ y * R y) := by
  unfold nonRecipCoeffGamma; rfl

/-- Source term reduction (`\eqref{eq:source_E_sigma1}`, L567): when $\sigma \equiv 1$,
$\mathcal{E}(\mathcal{T}_0) = \mathcal{N}_\gamma \partial^2_{tx}\mathcal{T}_0 -
\langle \gamma S \rangle \partial^2_{tt}\mathcal{T}_0 -
\langle \gamma V \rangle \partial_t\mathcal{T}_0$. -/
theorem model1SourceE_sigma1 {B_set : Finset ℝ}
    {γ P P' Q Q' R R' S S' V V' L L' M M' N N' O O' : ℝ → ℝ} {v : ℝ}
    (hγ : IsPositiveLaminate B_set γ)
    (hP : IsCellP B_set (fun _ ↦ 1) P P') (hQ : IsCellQ B_set (fun _ ↦ 1) γ v Q Q')
    (hR : IsCellR B_set (fun _ ↦ 1) γ P Q Q' R R' v) (hS : IsCellS B_set (fun _ ↦ 1) γ P S S')
    (hV : IsCellV B_set (fun _ ↦ 1) γ Q V V' v)
    (hL : IsCellL B_set (fun _ ↦ 1) γ P Q Q' R R' S L L' v)
    (hM : IsCellM B_set (fun _ ↦ 1) γ P S S' M M')
    (hN : IsCellN B_set (fun _ ↦ 1) γ P P' Q Q' R S V V' N N' v)
    (hO : IsCellO B_set (fun _ ↦ 1) γ V O O' v)
    (T0xxx T0txx T0tx T0tt T0xx T0x T0t : ℝ) :
    model1SourceE (fun _ ↦ 1) γ P P' Q Q' R R' S V L' M' N' O' v
        T0xxx T0txx T0tx T0tt T0xx T0x T0t =
      nonRecipCoeffGamma γ R * T0tx - unitMean (fun y ↦ γ y * S y) * T0tt -
        unitMean (fun y ↦ γ y * V y) * T0t := by
  have hP0 := isCellP_iff.mp hP; have hR0 := isCellR_iff.mp hR; have hS0 := isCellS_iff.mp hS
  have hV0 := isCellV_iff.mp hV; have hL0 := isCellL_iff.mp hL; have hM0 := isCellM_iff.mp hM
  have hN0 := isCellN_iff.mp hN; have hO0 := isCellO_iff.mp hO
  have hγQ := unitMean_gamma_mul_Q_eq_zero (IsPositiveLaminate.reg hγ) hQ
  have h1m : ∀ f : ℝ → ℝ, unitMean (fun y ↦ (1 : ℝ) * f y) = unitMean f := fun f ↦ by
    simp [one_mul]
  rw [model1SourceE_def, nonRecipCoeffGamma_def, h1m P, h1m R, h1m S, h1m V,
    h1m L', h1m M', h1m N', h1m O', hP0.mean_zero, hR0.mean_zero, hS0.mean_zero, hV0.mean_zero,
    unitMean_deriv_eq_zero hL0.c1, unitMean_deriv_eq_zero hM0.c1,
    unitMean_deriv_eq_zero hN0.c1, unitMean_deriv_eq_zero hO0.c1, hγQ]
  ring

/-- Second-order effective equation for capacity-only modulation
(`\eqref{effective_eq_order2_sigma1}`, L562): when $\sigma \equiv 1$,
$\gamma_0 \partial_t\mathcal{T}_2 - \partial^2_{xx}\mathcal{T}_2 = \mathcal{E}(\mathcal{T}_0)$. -/
theorem effective_eq_order2_sigma1 {B_set : Finset ℝ}
    {γ P P' Q Q' R R' S S' V V' A A' L L' M M' N N' O O' B_sol B' C C' : ℝ → ℝ}
    {v T2t T2xx T2x T1xxx T1xx T1tx T1x T1t T0xxx T0txx T0tx T0tt T0xx T0x T0t fxx fx ft f : ℝ}
    (hγ : IsPositiveLaminate B_set γ)
    (hP : IsCellP B_set (fun _ ↦ 1) P P') (hQ : IsCellQ B_set (fun _ ↦ 1) γ v Q Q')
    (hR : IsCellR B_set (fun _ ↦ 1) γ P Q Q' R R' v) (hS : IsCellS B_set (fun _ ↦ 1) γ P S S')
    (hV : IsCellV B_set (fun _ ↦ 1) γ Q V V' v) (hA : IsCellA B_set (fun _ ↦ 1) P A A')
    (hL : IsCellL B_set (fun _ ↦ 1) γ P Q Q' R R' S L L' v)
    (hM : IsCellM B_set (fun _ ↦ 1) γ P S S' M M')
    (hN : IsCellN B_set (fun _ ↦ 1) γ P P' Q Q' R S V V' N N' v)
    (hO : IsCellO B_set (fun _ ↦ 1) γ V O O' v)
    (hB : IsCellB B_set (fun _ ↦ 1) γ P Q S A B_sol B' v)
    (hC : IsCellC B_set (fun _ ↦ 1) P A A' C C')
    (h1 : gamma0 γ * T1t - T1xx = 0) (h1x : gamma0 γ * T1tx - T1xxx = 0)
    (hres : model1Residual_eta2 (fun _ ↦ 1) γ
      (twoScaleT2 T2t T1tx T1t T0tx T0tt T0t ft P Q R S V A)
      (twoScaleT2 T2xx T1xxx T1xx T0xxx T0txx T0xx fxx P Q R S V A)
      (fun y ↦ P' y * T2xx + Q' y * T2x + R' y * T1xx + S' y * T1tx + V' y * T1x +
        L' y * T0xxx + M' y * T0txx + N' y * T0xx + O' y * T0x + B' y * fx + C' y * fxx)) :
    gamma0 γ * T2t - T2xx =
      nonRecipCoeffGamma γ R * T0tx - unitMean (fun y ↦ γ y * S y) * T0tt -
        unitMean (fun y ↦ γ y * V y) * T0t := by
  have hσ := isPositiveLaminate_const B_set zero_lt_one
  have hA0 := isCellA_iff.mp hA; have hB0 := isCellB_iff.mp hB; have hC0 := isCellC_iff.mp hC
  obtain ⟨hP0, _⟩ := P_eq_zero_of_sigma_const zero_lt_one hP
  have hW0 := W0_eq_zero_of_sigma_const zero_lt_one hP hQ
  have hγQ := unitMean_gamma_mul_Q_eq_zero (IsPositiveLaminate.reg hγ) hQ
  have hA_zero : ∀ y : ℝ, A y = 0 := by
    have hAt : IsCellA B_set (fun _ ↦ 1) P (fun _ ↦ 0) (fun _ ↦ 0) :=
      isCellA_iff.mpr (isCellSol_iff.mpr ⟨isPiecewiseC1Periodic_const B_set 0, unitMean_zero, by
        rw [show (fun y ↦ (1 : ℝ) * 0 + -(sigma0 (fun _ ↦ 1))⁻¹ * (1 * P y)) = fun _ ↦ 0 by
          ext y; simp [hP0 y]]
        exact isPiecewiseC1Periodic_const B_set 0⟩)
    exact (hA0.unique hσ (isCellA_iff.mp hAt)).1
  have hFA := fun a b g ↦ model1Source_zero_sigma1 hγ hP hQ hR hV a b g
  have h1' : gamma0 γ * T1t - sigma0 (fun _ ↦ 1) * T1xx - W0 (fun _ ↦ 1) Q' * T1x =
      model1SourceF (fun _ ↦ 1) γ P Q Q' R' V' T0xx T0x + model1SourceA γ Q f := by
    rw [sigma0_one, hW0, (hFA T0xx T0x f).1, (hFA T0xx T0x f).2]; linarith
  have h1x' : gamma0 γ * T1tx - sigma0 (fun _ ↦ 1) * T1xxx - W0 (fun _ ↦ 1) Q' * T1xx =
      model1SourceF (fun _ ↦ 1) γ P Q Q' R' V' T0xxx T0xx + model1SourceA γ Q fx := by
    rw [sigma0_one, hW0, (hFA T0xxx T0xx fx).1, (hFA T0xxx T0xx fx).2]; linarith
  have heff := effective_eq_order2 hσ hγ hP hQ hR hS hV hA hL hM hN hO hB hC h1' h1x' hres
  have hB_zero : model1SourceB (fun _ ↦ 1) γ P Q A B' C' fxx fx ft f = 0 := by
    have h1m : ∀ g : ℝ → ℝ, unitMean (fun y ↦ (1 : ℝ) * g y) = unitMean g := fun g ↦ by
      simp [one_mul]
    rw [model1SourceB_def, h1m A, h1m C', h1m B', h1m P, hA0.mean_zero,
      unitMean_deriv_eq_zero hC0.c1, unitMean_deriv_eq_zero hB0.c1,
      show (fun y ↦ γ y * A y) = fun _ ↦ 0 by ext y; simp [hA_zero y], unitMean_zero, hγQ]
    ring
  rw [sigma0_one, hW0, (hFA T1xx T1x f).1, hB_zero,
    model1SourceE_sigma1 hγ hP hQ hR hS hV hL hM hN hO] at heff
  linarith

/-- Explicit quadratic formula (L586): when $\sigma \equiv 1$ and $v \neq 0$,
$\mathcal{N}_\gamma = \frac{2}{v} \langle Q^2 \rangle$. -/
theorem nonRecipCoeffGamma_eq {B : Finset ℝ} {γ P P' Q Q' R R' : ℝ → ℝ} {v : ℝ} (hv : v ≠ 0)
    (hγ : IsPiecewiseReg B γ) (hP : IsCellP B (fun _ ↦ 1) P P')
    (hQ : IsCellQ B (fun _ ↦ 1) γ v Q Q') (hR : IsCellR B (fun _ ↦ 1) γ P Q Q' R R' v) :
    nonRecipCoeffGamma γ R = 2 / v * unitMean (fun y ↦ Q y ^ 2) := by
  have hQ0 := isCellQ_iff.mp hQ; have hR0 := isCellR_iff.mp hR
  rw [nonRecipCoeffGamma_def]
  have hγR : unitMean (fun y ↦ γ y * R y) = -v⁻¹ * unitMean (fun y ↦ Q' y * R y) := by
    rw [show (fun y ↦ γ y * R y) = fun y ↦ (-v⁻¹) * (Q' y * R y) + gamma0 γ * R y by
          ext y; rw [gamma_eq_sub_div_v_Q'_add_gamma0 hv hγ hQ y]; ring,
      unitMean_add ((hQ0.c1.deriv_reg.mul hR0.c1.toIsPiecewiseReg).const_mul _).intervalIntegrable
        (hR0.c1.toIsPiecewiseReg.const_mul _).intervalIntegrable,
      unitMean_smul, unitMean_smul, hR0.mean_zero, mul_zero, add_zero]
  have hibp : unitMean (fun y ↦ Q' y * R y) = -unitMean (fun y ↦ Q y * R' y) := by
    linarith [unitMean_mul_deriv_eq_neg hQ0.c1 hR0.c1]
  have hQR' : unitMean (fun y ↦ Q y * R' y) = -2 * unitMean (fun y ↦ Q y ^ 2) := by
    rw [show (fun y ↦ Q y * R' y) = fun y ↦ (-2) * Q y ^ 2 by
      ext y; rw [R'_eq_neg_two_mul_Q hP hQ hR y]; ring, unitMean_smul]
  rw [hγR, hibp, hQR']; ring

private lemma unitMean_Q_sq_pos_of_gamma_nonconst {B : Finset ℝ} {γ Q Q' : ℝ → ℝ} {v : ℝ}
    (hv : v ≠ 0) (hγ : IsPiecewiseReg B γ)
    (hγ_nonconst : ¬ ∃ c : ℝ, ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → γ y = c)
    (hQ : IsCellQ B (fun _ ↦ 1) γ v Q Q') : 0 < unitMean (fun y ↦ Q y ^ 2) := by
  have hQ0 := isCellQ_iff.mp hQ
  have hnn : 0 ≤ unitMean (fun y ↦ Q y ^ 2) := unitMean_nonneg fun _ _ ↦ sq_nonneg _
  have hne : unitMean (fun y ↦ Q y ^ 2) ≠ 0 := by
    intro hzero
    have hQ'0 := deriv_eq_zero_of_unitMean_sq_eq_zero hQ0.c1 hQ0.mean_zero (fun _ _ _ ↦ rfl) hzero
    apply hγ_nonconst
    exact ⟨gamma0 γ, fun y hy hyB ↦ by
      rw [gamma_eq_sub_div_v_Q'_add_gamma0 hv hγ hQ y, hQ'0 y hy hyB, mul_zero, zero_add]⟩
  exact lt_of_le_of_ne hnn (Ne.symm hne)

/-- Main Theorem 1a (L591): when $\sigma \equiv 1$, $v \neq 0$, and $\gamma$ is non-constant on
$(0, 1) \setminus B$, $\mathcal{N}_\gamma \neq 0$. -/
theorem nonRecipCoeffGamma_ne_zero {B : Finset ℝ} {γ P P' Q Q' R R' : ℝ → ℝ} {v : ℝ} (hv : v ≠ 0)
    (hγ : IsPiecewiseReg B γ)
    (hγ_nonconst : ¬ ∃ c : ℝ, ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → γ y = c)
    (hP : IsCellP B (fun _ ↦ 1) P P') (hQ : IsCellQ B (fun _ ↦ 1) γ v Q Q')
    (hR : IsCellR B (fun _ ↦ 1) γ P Q Q' R R' v) : nonRecipCoeffGamma γ R ≠ 0 := by
  rw [nonRecipCoeffGamma_eq hv hγ hP hQ hR]
  exact mul_ne_zero (div_ne_zero two_ne_zero hv)
    (unitMean_Q_sq_pos_of_gamma_nonconst hv hγ hγ_nonconst hQ).ne'

/-- Main Theorem 1b: under capacity-only modulation with $v > 0$ and non-constant $\gamma$,
$\mathcal{N}_\gamma > 0$. -/
theorem nonRecipCoeffGamma_pos {B : Finset ℝ} {γ P P' Q Q' R R' : ℝ → ℝ} {v : ℝ} (hv : 0 < v)
    (hγ : IsPiecewiseReg B γ)
    (hγ_nonconst : ¬ ∃ c : ℝ, ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → γ y = c)
    (hP : IsCellP B (fun _ ↦ 1) P P') (hQ : IsCellQ B (fun _ ↦ 1) γ v Q Q')
    (hR : IsCellR B (fun _ ↦ 1) γ P Q Q' R R' v) : 0 < nonRecipCoeffGamma γ R := by
  rw [nonRecipCoeffGamma_eq hv.ne' hγ hP hQ hR]
  exact mul_pos (div_pos zero_lt_two hv)
    (unitMean_Q_sq_pos_of_gamma_nonconst hv.ne' hγ hγ_nonconst hQ)

/-- Main Theorem 1c: under capacity-only modulation with $v < 0$ and non-constant $\gamma$,
$\mathcal{N}_\gamma < 0$. -/
theorem nonRecipCoeffGamma_neg {B : Finset ℝ} {γ P P' Q Q' R R' : ℝ → ℝ} {v : ℝ} (hv : v < 0)
    (hγ : IsPiecewiseReg B γ)
    (hγ_nonconst : ¬ ∃ c : ℝ, ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → γ y = c)
    (hP : IsCellP B (fun _ ↦ 1) P P') (hQ : IsCellQ B (fun _ ↦ 1) γ v Q Q')
    (hR : IsCellR B (fun _ ↦ 1) γ P Q Q' R R' v) : nonRecipCoeffGamma γ R < 0 := by
  rw [nonRecipCoeffGamma_eq hv.ne hγ hP hQ hR]
  exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg zero_lt_two hv)
    (unitMean_Q_sq_pos_of_gamma_nonconst hv.ne hγ hγ_nonconst hQ)

end CapacityOnlyNonReciprocity

/-! ### 6. Main Theorem 2: Conductivity-Only Modulation Non-Reciprocity ($\gamma \equiv 1$) -/

section ConductivityOnlyNonReciprocity

/-- Non-reciprocity coefficient
$\mathcal{N}_\sigma = \langle \sigma R \rangle + \langle \sigma L' \rangle -
\frac{1}{\sigma_0}\langle \sigma P \rangle \langle \sigma R' \rangle$
for conductivity-only modulation (`\eqref{def_NR_term_rho1}`, L606). -/
noncomputable def nonRecipCoeffSigma (σ P R L' R' : ℝ → ℝ) : ℝ :=
  unitMean (fun y ↦ σ y * R y) + unitMean (fun y ↦ σ y * L' y) -
    (sigma0 σ)⁻¹ * unitMean (fun y ↦ σ y * P y) * unitMean (fun y ↦ σ y * R' y)

theorem nonRecipCoeffSigma_def (σ P R L' R' : ℝ → ℝ) :
    nonRecipCoeffSigma σ P R L' R' =
      unitMean (fun y ↦ σ y * R y) + unitMean (fun y ↦ σ y * L' y) -
        (sigma0 σ)⁻¹ * unitMean (fun y ↦ σ y * P y) * unitMean (fun y ↦ σ y * R' y) := by
  unfold nonRecipCoeffSigma; rfl

/-- Source term reduction (`\eqref{eq:source_term_E_rho1}`, L601): when $\gamma \equiv 1$,
$\mathcal{E}(\mathcal{T}_0) = \mathcal{N}_\sigma \partial^3_{xxx}\mathcal{T}_0 +
(\langle \sigma S \rangle + \langle \sigma M' \rangle)\partial^3_{txx}\mathcal{T}_0 +
\langle \sigma N' \rangle \partial^2_{xx}\mathcal{T}_0$. -/
theorem model1SourceE_rho1 {B_set : Finset ℝ}
    {σ P P' Q Q' R R' S S' V V' L' M' N' O O' : ℝ → ℝ} {v : ℝ}
    (hσ : IsPositiveLaminate B_set σ) (hP : IsCellP B_set σ P P')
    (hQ : IsCellQ B_set σ (fun _ ↦ 1) v Q Q') (hR : IsCellR B_set σ (fun _ ↦ 1) P Q Q' R R' v)
    (hS : IsCellS B_set σ (fun _ ↦ 1) P S S') (hV : IsCellV B_set σ (fun _ ↦ 1) Q V V' v)
    (hO : IsCellO B_set σ (fun _ ↦ 1) V O O' v)
    (T0xxx T0txx T0tx T0tt T0xx T0x T0t : ℝ) :
    model1SourceE σ (fun _ ↦ 1) P P' Q Q' R R' S V L' M' N' O' v
        T0xxx T0txx T0tx T0tt T0xx T0x T0t =
      nonRecipCoeffSigma σ P R L' R' * T0xxx +
        (unitMean (fun y ↦ σ y * S y) + unitMean (fun y ↦ σ y * M' y)) * T0txx +
        unitMean (fun y ↦ σ y * N' y) * T0xx := by
  have hR0 := isCellR_iff.mp hR; have hS0 := isCellS_iff.mp hS
  have hV0 := isCellV_iff.mp hV; have hO0 := isCellO_iff.mp hO
  obtain ⟨hQ0, _, hW0⟩ := Q_eq_zero_of_gamma_const hσ hP hQ
  have hV_zero : ∀ y : ℝ, V y = 0 := by
    have hVt : IsCellV B_set σ (fun _ ↦ 1) Q (fun _ ↦ 0) (fun _ ↦ 0) v :=
      isCellV_iff.mpr (isCellSol_iff.mpr ⟨isPiecewiseC1Periodic_const B_set 0, unitMean_zero, by
        rw [show (fun y ↦ σ y * (0 : ℝ) + v * 1 * Q y) = fun _ ↦ 0 by ext y; simp [hQ0 y]]
        exact isPiecewiseC1Periodic_const B_set 0⟩)
    exact (hV0.unique hσ (isCellV_iff.mp hVt)).1
  have hO'_zero : ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B_set → O' y = 0 := by
    have hOt : IsCellO B_set σ (fun _ ↦ 1) V (fun _ ↦ 0) (fun _ ↦ 0) v :=
      isCellO_iff.mpr (isCellSol_iff.mpr ⟨isPiecewiseC1Periodic_const B_set 0, unitMean_zero, by
        rw [show (fun y ↦ σ y * (0 : ℝ) + v * 1 * V y) = fun _ ↦ 0 by ext y; simp [hV_zero y]]
        exact isPiecewiseC1Periodic_const B_set 0⟩)
    exact (hO0.unique hσ (isCellO_iff.mp hOt)).2
  have hC1 : coeffC1 σ (fun _ ↦ 1) P Q Q' R' = -(sigma0 σ)⁻¹ * unitMean (fun y ↦ σ y * R' y) := by
    rw [coeffC1_def, hW0,
      show (fun y ↦ σ y * (Q y + R' y)) = fun y ↦ σ y * R' y by ext y; simp [hQ0 y],
      show (fun y ↦ (1 : ℝ) * Q y) = fun _ ↦ 0 by ext y; simp [hQ0 y], unitMean_zero]; ring
  have hC2 : coeffC2 σ (fun _ ↦ 1) P' Q Q' v = 0 := by
    rw [coeffC2_def, hW0,
      show (fun y ↦ (1 : ℝ) * Q y * P' y) = fun _ ↦ 0 by ext y; simp [hQ0 y],
      show (fun y ↦ (1 : ℝ) * Q y) = fun _ ↦ 0 by ext y; simp [hQ0 y], unitMean_zero]; ring
  have hσO' : unitMean (fun y ↦ σ y * O' y) = 0 := by
    rw [unitMean_congr_off_finset B_set (g := fun _ ↦ (0 : ℝ))
      (fun y hy hyB ↦ by simp [hO'_zero y hy hyB]), unitMean_zero]
  have h1m : ∀ g : ℝ → ℝ, unitMean (fun y ↦ (1 : ℝ) * g y) = unitMean g := fun g ↦ by
    simp [one_mul]
  rw [model1SourceE_def, nonRecipCoeffSigma_def, hC1, hC2, hσO', h1m R, h1m S, h1m V, h1m Q,
    hR0.mean_zero, hS0.mean_zero, hV0.mean_zero,
    show (fun y ↦ σ y * V y) = fun _ ↦ 0 by ext y; simp [hV_zero y],
    show Q = fun _ ↦ 0 from funext hQ0, unitMean_zero]
  ring

/-- Second-order effective equation for conductivity-only modulation
(`\eqref{effective_eq_order2_rho1}`, L596): when $\gamma \equiv 1$,
$\partial_t\mathcal{T}_2 - \sigma_0 \partial^2_{xx}\mathcal{T}_2 =
\mathcal{B}(f) + \mathcal{E}(\mathcal{T}_0)$. -/
theorem effective_eq_order2_rho1 {B_set : Finset ℝ}
    {σ P P' Q Q' R R' S S' V V' A A' L L' M M' N N' O O' B_sol B' C C' : ℝ → ℝ}
    {v T2t T2xx T2x T1xxx T1xx T1tx T1x T1t T0xxx T0txx T0tx T0tt T0xx T0x T0t fxx fx ft f : ℝ}
    (hσ : IsPositiveLaminate B_set σ)
    (hP : IsCellP B_set σ P P') (hQ : IsCellQ B_set σ (fun _ ↦ 1) v Q Q')
    (hR : IsCellR B_set σ (fun _ ↦ 1) P Q Q' R R' v) (hS : IsCellS B_set σ (fun _ ↦ 1) P S S')
    (hV : IsCellV B_set σ (fun _ ↦ 1) Q V V' v) (hA : IsCellA B_set σ P A A')
    (hL : IsCellL B_set σ (fun _ ↦ 1) P Q Q' R R' S L L' v)
    (hM : IsCellM B_set σ (fun _ ↦ 1) P S S' M M')
    (hN : IsCellN B_set σ (fun _ ↦ 1) P P' Q Q' R S V V' N N' v)
    (hO : IsCellO B_set σ (fun _ ↦ 1) V O O' v)
    (hB : IsCellB B_set σ (fun _ ↦ 1) P Q S A B_sol B' v)
    (hC : IsCellC B_set σ P A A' C C')
    (h1 : T1t - sigma0 σ * T1xx = 0) (h1x : T1tx - sigma0 σ * T1xxx = 0)
    (hres : model1Residual_eta2 σ (fun _ ↦ 1)
      (twoScaleT2 T2t T1tx T1t T0tx T0tt T0t ft P Q R S V A)
      (twoScaleT2 T2xx T1xxx T1xx T0xxx T0txx T0xx fxx P Q R S V A)
      (fun y ↦ P' y * T2xx + Q' y * T2x + R' y * T1xx + S' y * T1tx + V' y * T1x +
        L' y * T0xxx + M' y * T0txx + N' y * T0xx + O' y * T0x + B' y * fx + C' y * fxx)) :
    T2t - sigma0 σ * T2xx =
      model1SourceB σ (fun _ ↦ 1) P Q A B' C' fxx fx ft f +
        (nonRecipCoeffSigma σ P R L' R' * T0xxx +
          (unitMean (fun y ↦ σ y * S y) + unitMean (fun y ↦ σ y * M' y)) * T0txx +
          unitMean (fun y ↦ σ y * N' y) * T0xx) := by
  have hγ := isPositiveLaminate_const B_set zero_lt_one
  obtain ⟨_, _, hW0⟩ := Q_eq_zero_of_gamma_const hσ hP hQ
  have hFA := fun a b g ↦ model1Source_zero_rho1 hσ hP hQ hR hV a b g
  have h1' : gamma0 (fun _ ↦ 1) * T1t - sigma0 σ * T1xx - W0 σ Q' * T1x =
      model1SourceF σ (fun _ ↦ 1) P Q Q' R' V' T0xx T0x + model1SourceA (fun _ ↦ 1) Q f := by
    rw [gamma0_const, hW0, (hFA T0xx T0x f).1, (hFA T0xx T0x f).2]; linarith
  have h1x' : gamma0 (fun _ ↦ 1) * T1tx - sigma0 σ * T1xxx - W0 σ Q' * T1xx =
      model1SourceF σ (fun _ ↦ 1) P Q Q' R' V' T0xxx T0xx + model1SourceA (fun _ ↦ 1) Q fx := by
    rw [gamma0_const, hW0, (hFA T0xxx T0xx fx).1, (hFA T0xxx T0xx fx).2]; linarith
  have heff := effective_eq_order2 hσ hγ hP hQ hR hS hV hA hL hM hN hO hB hC h1' h1x' hres
  rw [gamma0_const, hW0, (hFA T1xx T1x f).1, model1SourceE_rho1 hσ hP hQ hR hS hV hO] at heff
  linarith

/-- Explicit quadratic formula (`\eqref{eq:nonnulNbeta}`, L637): when $\gamma \equiv 1$,
$\mathcal{N}_\sigma = 2 v \langle P^2 \rangle$. -/
theorem nonRecipCoeffSigma_eq {B : Finset ℝ} {σ P P' Q Q' R R' S S' L L' : ℝ → ℝ} {v : ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P')
    (hQ : IsCellQ B σ (fun _ ↦ 1) v Q Q') (hR : IsCellR B σ (fun _ ↦ 1) P Q Q' R R' v)
    (hS : IsCellS B σ (fun _ ↦ 1) P S S') (hL : IsCellL B σ (fun _ ↦ 1) P Q Q' R R' S L L' v) :
    nonRecipCoeffSigma σ P R L' R' = 2 * v * unitMean (fun y ↦ P y ^ 2) := by
  have hR0 := isCellR_iff.mp hR
  have hs0 : sigma0 σ ≠ 0 := sigma0_ne_zero hσ
  have hcomm : (fun y ↦ σ y * R y * P' y) = fun y ↦ σ y * P' y * R y := by ext y; ring
  rw [nonRecipCoeffSigma_def, eq_IPPL_rho1 hσ hP hQ hR hS hL, hcomm,
    unitMean_sigma_mul_P'_mul_R hσ hP hR0.c1.toIsPiecewiseReg hR0.mean_zero,
    unitMean_sigma_mul_R'_mul_P_rho1 hσ hP hQ hR, unitMean_S'_mul_P_rho1 hσ hP hS]
  field_simp; ring

private lemma unitMean_P_sq_pos_of_sigma_nonconst {B : Finset ℝ} {σ P P' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ)
    (hσ_nonconst : ¬ ∃ c : ℝ, ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → σ y = c)
    (hP : IsCellP B σ P P') : 0 < unitMean (fun y ↦ P y ^ 2) := by
  have hP0 := isCellP_iff.mp hP
  have hnn : 0 ≤ unitMean (fun y ↦ P y ^ 2) := unitMean_nonneg fun _ _ ↦ sq_nonneg _
  have hne : unitMean (fun y ↦ P y ^ 2) ≠ 0 := by
    intro hzero
    have hP'0 := deriv_eq_zero_of_unitMean_sq_eq_zero hP0.c1 hP0.mean_zero (fun _ _ _ ↦ rfl) hzero
    apply hσ_nonconst
    refine ⟨sigma0 σ, fun y hy hyB ↦ ?_⟩
    have hs := sigma_mul_P'_add_one_eq_sigma0 hσ hP y
    rwa [hP'0 y hy hyB, zero_add, mul_one] at hs
  exact lt_of_le_of_ne hnn (Ne.symm hne)

/-- Main Theorem 2 (`\eqref{eq:nonnulNbeta}`, L637): when $\gamma \equiv 1$, $v > 0$, and $\sigma$
is non-constant on $(0, 1) \setminus B$, $\mathcal{N}_\sigma > 0$. -/
theorem nonRecipCoeffSigma_pos {B : Finset ℝ} {σ P P' Q Q' R R' S S' L L' : ℝ → ℝ} {v : ℝ}
    (hv : 0 < v) (hσ : IsPositiveLaminate B σ)
    (hσ_nonconst : ¬ ∃ c : ℝ, ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → σ y = c)
    (hP : IsCellP B σ P P') (hQ : IsCellQ B σ (fun _ ↦ 1) v Q Q')
    (hR : IsCellR B σ (fun _ ↦ 1) P Q Q' R R' v) (hS : IsCellS B σ (fun _ ↦ 1) P S S')
    (hL : IsCellL B σ (fun _ ↦ 1) P Q Q' R R' S L L' v) :
    0 < nonRecipCoeffSigma σ P R L' R' := by
  rw [nonRecipCoeffSigma_eq hσ hP hQ hR hS hL]
  exact mul_pos (mul_pos zero_lt_two hv) (unitMean_P_sq_pos_of_sigma_nonconst hσ hσ_nonconst hP)

/-- Main Theorem 2b: for any $v \neq 0$ and non-constant $\sigma$, $\mathcal{N}_\sigma \neq 0$. -/
theorem nonRecipCoeffSigma_ne_zero {B : Finset ℝ} {σ P P' Q Q' R R' S S' L L' : ℝ → ℝ} {v : ℝ}
    (hv : v ≠ 0) (hσ : IsPositiveLaminate B σ)
    (hσ_nonconst : ¬ ∃ c : ℝ, ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → σ y = c)
    (hP : IsCellP B σ P P') (hQ : IsCellQ B σ (fun _ ↦ 1) v Q Q')
    (hR : IsCellR B σ (fun _ ↦ 1) P Q Q' R R' v) (hS : IsCellS B σ (fun _ ↦ 1) P S S')
    (hL : IsCellL B σ (fun _ ↦ 1) P Q Q' R R' S L L' v) :
    nonRecipCoeffSigma σ P R L' R' ≠ 0 := by
  rw [nonRecipCoeffSigma_eq hσ hP hQ hR hS hL]
  exact mul_ne_zero (mul_ne_zero two_ne_zero hv)
    (unitMean_P_sq_pos_of_sigma_nonconst hσ hσ_nonconst hP).ne'

/-- Main Theorem 2c: for $v < 0$ and non-constant $\sigma$, $\mathcal{N}_\sigma < 0$. -/
theorem nonRecipCoeffSigma_neg {B : Finset ℝ} {σ P P' Q Q' R R' S S' L L' : ℝ → ℝ} {v : ℝ}
    (hv : v < 0) (hσ : IsPositiveLaminate B σ)
    (hσ_nonconst : ¬ ∃ c : ℝ, ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → σ y = c)
    (hP : IsCellP B σ P P') (hQ : IsCellQ B σ (fun _ ↦ 1) v Q Q')
    (hR : IsCellR B σ (fun _ ↦ 1) P Q Q' R R' v) (hS : IsCellS B σ (fun _ ↦ 1) P S S')
    (hL : IsCellL B σ (fun _ ↦ 1) P Q Q' R R' S L L' v) :
    nonRecipCoeffSigma σ P R L' R' < 0 := by
  rw [nonRecipCoeffSigma_eq hσ hP hQ hR hS hL]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg zero_lt_two hv)
    (unitMean_P_sq_pos_of_sigma_nonconst hσ hσ_nonconst hP)

end ConductivityOnlyNonReciprocity

end Papers.arxiv_2407_08456
