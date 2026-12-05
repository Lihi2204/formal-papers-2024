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
public import Papers.arxiv_2407_08456.Model1Homogenization

/-!
# High-Order Homogenization for Model 2 (Modulated Density with Corrective Advection)

Formalizes Section 6 of `arXiv:2407.08456v1`: two-scale homogenization of Model 2 with
corrective advection from $\eta^{-1}$ through $\eta^2$, cell-PDE residual verifications, explicit
corrector derivatives, the master reduction of the non-reciprocal coefficient
$\mathcal{N}_{\mathrm{adv}}$, single-parameter positivity ($\sigma$-only and $\rho$-only
modulation), specialization of `\eqref{eff_order2_adv}` at $\sigma \equiv 1, f = 0$ and classical
$C^3$ dimensionalization to `\eqref{eq:final_eff_eq_adv}`, dispersion relation, and the Section 6.3
bilayer polynomial cancellation analysis under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_08456.gamma0Adv`, `advFieldT1`, `advFieldT2`, `advFieldT3`,
  `model2Residual_etam1`–`model2Residual_eta2`, `advFieldT1_solves_etam1`,
  `advFieldT2_solves_eta0`, `advFieldT3_solves_eta1`, `eff_order0_adv`, `eff_order1_adv`,
  `eff_order2_adv`: Model 2 two-scale hierarchy (`\eqref{eq:eff_order0_adv}`–
  `\eqref{eff_order2_adv}`).
* `Papers.arxiv_2407_08456.rhoAntideriv`, `RAdv'_eq`, `S'_adv_eq`: explicit derivatives of
  $R_{\mathrm{adv}}$ and $S$ in terms of $D(y) = \int_0^y (\rho(z) - \gamma_0\rho)\,dz$.

## Source correspondence

* `Prsa5-HAL.tex` (`arXiv:2407.08456v1`):
  * Section `\ref{Sec:Homog_advection}` (L864–L913): Eqs. `\eqref{non_dim_1D_eq_adv}`–
    `\eqref{eff_order2_adv}`.
  * Appendix `\ref{app:cell_Model2}` (L1176–L1217): `IsCellRAdv`–`IsCellBAdv`.

## Formalization Notes

None in the two-scale derivation and explicit corrector formulas here (see `Model2Analysis.lean`
and `Witnesses.lean` for the Section 6.3 bilayer polynomial analysis).
-/

public section

namespace Papers.arxiv_2407_08456

open MeasureTheory Set

/-! ### 1. Model 2 Two-Scale Expansion and Effective Equations -/

section Model2TwoScale

/-- Leading-order effective capacity $\gamma_0 = c\langle\rho\rangle$ for Model 2
(`\eqref{eff_param_order0_adv}`, L881). -/
noncomputable def gamma0Adv (c : ℝ) (ρ : ℝ → ℝ) : ℝ :=
  c * gamma0 ρ

theorem gamma0Adv_def (c : ℝ) (ρ : ℝ → ℝ) :
    gamma0Adv c ρ = c * gamma0 ρ := by unfold gamma0Adv; rfl

theorem gamma0Adv_eq_gamma0 (c : ℝ) (ρ : ℝ → ℝ) :
    gamma0Adv c ρ = gamma0 (fun y ↦ c * ρ y) := by
  rw [gamma0Adv_def, gamma0_def, gamma0_def, unitMean_smul]

/-- Moving-frame cancellation in Model 2 (`\eqref{non_dim_1D_eq_adv}`, L870): inserting
$\partial_t \mapsto \partial_t - v\eta^{-1}\partial_y$ and
$\partial_x \mapsto \partial_x + \eta^{-1}\partial_y$ into
$c\rho(y)\partial_t T_\eta + c(\rho(y) - \rho_0)v\partial_x T_\eta$ cancels the
$\eta^{-1}\rho(y)$ terms, leaving $-c\rho_0 v \eta^{-1}\partial_y T_\eta$. -/
theorem model2_twoScale_rhs_eq (c ρy ρ0 v η Tx Tt Ty : ℝ) (hη : η ≠ 0) :
    c * ρy * (Tt - v * η⁻¹ * Ty) + c * (ρy - ρ0) * v * (Tx + η⁻¹ * Ty) =
      c * ρy * Tt + c * (ρy - ρ0) * v * Tx - c * ρ0 * v * η⁻¹ * Ty := by
  have _ := hη; ring

/-- First-order field decomposition for Model 2 (`\eqref{adv_field_T1}`, L888):
$T_1(x, y, t) = \mathcal{T}_1(x, t) + P(y)\partial_x\mathcal{T}_0(x, t)$. -/
def advFieldT1 (T1Bar T0x : ℝ) (P : ℝ → ℝ) (y : ℝ) : ℝ :=
  T1Bar + P y * T0x

theorem advFieldT1_def (T1Bar T0x : ℝ) (P : ℝ → ℝ) (y : ℝ) :
    advFieldT1 T1Bar T0x P y = T1Bar + P y * T0x := by unfold advFieldT1; rfl

@[simp]
theorem advFieldT1_apply (T1Bar T0x : ℝ) (P : ℝ → ℝ) (y : ℝ) :
    advFieldT1 T1Bar T0x P y = T1Bar + P y * T0x := by unfold advFieldT1; rfl

/-- Second-order field decomposition for Model 2 (`\eqref{eq:second_order_decompo_adv}`, L899):
$T_2 = \mathcal{T}_2 + P(y)\partial_x\mathcal{T}_1 + R_{\mathrm{adv}}(y)\partial_x\mathcal{T}_0 +
S(y)\partial_t\mathcal{T}_0 + A(y)f$. -/
def advFieldT2 (T2Bar T1x T0x T0t f : ℝ) (P RAdv S A : ℝ → ℝ) (y : ℝ) : ℝ :=
  T2Bar + P y * T1x + RAdv y * T0x + S y * T0t + A y * f

theorem advFieldT2_def (T2Bar T1x T0x T0t f : ℝ) (P RAdv S A : ℝ → ℝ) (y : ℝ) :
    advFieldT2 T2Bar T1x T0x T0t f P RAdv S A y =
      T2Bar + P y * T1x + RAdv y * T0x + S y * T0t + A y * f := by unfold advFieldT2; rfl

@[simp]
theorem advFieldT2_apply (T2Bar T1x T0x T0t f : ℝ) (P RAdv S A : ℝ → ℝ) (y : ℝ) :
    advFieldT2 T2Bar T1x T0x T0t f P RAdv S A y =
      T2Bar + P y * T1x + RAdv y * T0x + S y * T0t + A y * f := by unfold advFieldT2; rfl

/-- Third-order field decomposition for Model 2 (L902, Appendix A.4):
$T_3 = \mathcal{T}_3 + P\partial_x\mathcal{T}_2 + R_{\mathrm{adv}}\partial_x\mathcal{T}_1 +
S\partial_t\mathcal{T}_1 + L_{\mathrm{adv}}\partial^2_{xx}\mathcal{T}_0 +
M\partial^2_{tx}\mathcal{T}_0 + N_{\mathrm{adv}}\partial_x\mathcal{T}_0 +
B_{\mathrm{adv}}f + C\partial_x f$. -/
def advFieldT3 (T3Bar T2x T1x T1t T0xx T0xt T0x f fx : ℝ)
    (P RAdv S LAdv M NAdv BAdv C : ℝ → ℝ) (y : ℝ) : ℝ :=
  T3Bar + P y * T2x + RAdv y * T1x + S y * T1t +
    LAdv y * T0xx + M y * T0xt + NAdv y * T0x + BAdv y * f + C y * fx

theorem advFieldT3_def (T3Bar T2x T1x T1t T0xx T0xt T0x f fx : ℝ)
    (P RAdv S LAdv M NAdv BAdv C : ℝ → ℝ) (y : ℝ) :
    advFieldT3 T3Bar T2x T1x T1t T0xx T0xt T0x f fx P RAdv S LAdv M NAdv BAdv C y =
      T3Bar + P y * T2x + RAdv y * T1x + S y * T1t +
        LAdv y * T0xx + M y * T0xt + NAdv y * T0x + BAdv y * f + C y * fx := by
  unfold advFieldT3; rfl

@[simp]
theorem advFieldT3_apply (T3Bar T2x T1x T1t T0xx T0xt T0x f fx : ℝ)
    (P RAdv S LAdv M NAdv BAdv C : ℝ → ℝ) (y : ℝ) :
    advFieldT3 T3Bar T2x T1x T1t T0xx T0xt T0x f fx P RAdv S LAdv M NAdv BAdv C y =
      T3Bar + P y * T2x + RAdv y * T1x + S y * T1t +
        LAdv y * T0xx + M y * T0xt + NAdv y * T0x + BAdv y * f + C y * fx :=
  advFieldT3_def T3Bar T2x T1x T1t T0xx T0xt T0x f fx P RAdv S LAdv M NAdv BAdv C y

/-- Order $\eta^{-1}$ two-scale PDE balance for Model 2 (`\eqref{non_dim_1D_eq_adv}`, L886):
$\partial_y(\sigma(\partial_x\mathcal{T}_0 + \partial_y T_1) + c\rho_0 v T_0) = 0$ with continuous
$1$-periodic flux $\sigma(\partial_x\mathcal{T}_0 + \partial_y T_1)$ across interfaces. -/
def model2Residual_etam1 (B : Finset ℝ) (σ T0x T1y : ℝ → ℝ) : Prop :=
  IsPiecewiseC1Periodic B (fun y ↦ σ y * (T0x y + T1y y)) (fun _ ↦ 0)

@[simp]
theorem model2Residual_etam1_iff {B : Finset ℝ} {σ T0x T1y : ℝ → ℝ} :
    model2Residual_etam1 B σ T0x T1y ↔
      IsPiecewiseC1Periodic B (fun y ↦ σ y * (T0x y + T1y y)) (fun _ ↦ 0) := by
  unfold model2Residual_etam1; exact Iff.rfl

/-- Order $\eta^0$ two-scale PDE balance for Model 2 (`\eqref{non_dim_1D_eq_adv}`, L870):
$\partial_y(\sigma(\partial_x T_1 + \partial_y T_2) + c\rho_0 v T_1) =
c\rho\partial_t\mathcal{T}_0 + c(\rho - \rho_0)v\partial_x\mathcal{T}_0 + \partial_x a_0 - f$. -/
def model2Residual_eta0 (B : Finset ℝ) (σ ρ T1 T1x T2y T0t T0x a0x : ℝ → ℝ) (c v f : ℝ) : Prop :=
  IsPiecewiseC1Periodic B
    (fun y ↦ -twoScaleFlux σ T1x T2y y + c * gamma0 ρ * v * T1 y)
    (fun y ↦ c * ρ y * T0t y + c * (ρ y - gamma0 ρ) * v * T0x y + a0x y - f)

@[simp]
theorem model2Residual_eta0_iff {B : Finset ℝ} {σ ρ T1 T1x T2y T0t T0x a0x : ℝ → ℝ} {c v f : ℝ} :
    model2Residual_eta0 B σ ρ T1 T1x T2y T0t T0x a0x c v f ↔
      IsPiecewiseC1Periodic B
        (fun y ↦ -twoScaleFlux σ T1x T2y y + c * gamma0 ρ * v * T1 y)
        (fun y ↦ c * ρ y * T0t y + c * (ρ y - gamma0 ρ) * v * T0x y + a0x y - f) := by
  unfold model2Residual_eta0; exact Iff.rfl

/-- Order $\eta^1$ two-scale PDE balance for Model 2 (`\eqref{non_dim_1D_eq_adv}`, L892):
$\partial_y(\sigma(\partial_x T_2 + \partial_y T_3) + c\rho_0 v T_2) =
c\rho\partial_t T_1 + c(\rho - \rho_0)v\partial_x T_1 + \partial_x a_1$. -/
def model2Residual_eta1 (B : Finset ℝ) (σ ρ T2 T2x T3y T1t T1x a1x : ℝ → ℝ) (c v : ℝ) : Prop :=
  IsPiecewiseC1Periodic B
    (fun y ↦ -twoScaleFlux σ T2x T3y y + c * gamma0 ρ * v * T2 y)
    (fun y ↦ c * ρ y * T1t y + c * (ρ y - gamma0 ρ) * v * T1x y + a1x y)

@[simp]
theorem model2Residual_eta1_iff {B : Finset ℝ} {σ ρ T2 T2x T3y T1t T1x a1x : ℝ → ℝ} {c v : ℝ} :
    model2Residual_eta1 B σ ρ T2 T2x T3y T1t T1x a1x c v ↔
      IsPiecewiseC1Periodic B
        (fun y ↦ -twoScaleFlux σ T2x T3y y + c * gamma0 ρ * v * T2 y)
        (fun y ↦ c * ρ y * T1t y + c * (ρ y - gamma0 ρ) * v * T1x y + a1x y) := by
  unfold model2Residual_eta1; exact Iff.rfl

/-- Averaged order $\eta^2$ two-scale PDE balance for Model 2 (L902–L910):
$\langle c\rho\partial_t T_2 + c(\rho - \rho_0)v\partial_x T_2 \rangle =
\langle \sigma(\partial^2_{xx} T_2 + \partial^2_{xy} T_3) \rangle$. -/
def model2Residual_eta2 (σ ρ T2t T2x T2xx T3xy : ℝ → ℝ) (c v : ℝ) : Prop :=
  unitMean (fun y ↦ c * ρ y * T2t y + c * (ρ y - gamma0 ρ) * v * T2x y) =
    unitMean (fun y ↦ σ y * (T2xx y + T3xy y))

@[simp]
theorem model2Residual_eta2_iff {σ ρ T2t T2x T2xx T3xy : ℝ → ℝ} {c v : ℝ} :
    model2Residual_eta2 σ ρ T2t T2x T2xx T3xy c v ↔
      unitMean (fun y ↦ c * ρ y * T2t y + c * (ρ y - gamma0 ρ) * v * T2x y) =
        unitMean (fun y ↦ σ y * (T2xx y + T3xy y)) := by
  unfold model2Residual_eta2; exact Iff.rfl

/-- Averaging the pointwise order $\eta^2$ flux balance yields `model2Residual_eta2`. -/
theorem model2Residual_eta2_of_flux {B : Finset ℝ} {σ ρ T3 T3x T4y T2t T2x T2xx T3xy : ℝ → ℝ}
    {c v : ℝ}
    (h1 : IntervalIntegrable (fun y ↦ c * ρ y * T2t y + c * (ρ y - gamma0 ρ) * v * T2x y)
      volume 0 1)
    (h2 : IntervalIntegrable (fun y ↦ σ y * (T2xx y + T3xy y)) volume 0 1)
    (hbal : IsPiecewiseC1Periodic B
      (fun y ↦ -twoScaleFlux σ T3x T4y y + c * gamma0 ρ * v * T3 y)
      (fun y ↦ c * ρ y * T2t y + c * (ρ y - gamma0 ρ) * v * T2x y - σ y * (T2xx y + T3xy y))) :
    model2Residual_eta2 σ ρ T2t T2x T2xx T3xy c v := by
  have h0 := unitMean_deriv_eq_zero hbal
  rw [unitMean_sub h1 h2] at h0
  rw [model2Residual_eta2_iff]; linarith

/-- Verification of the order $\eta^{-1}$ cell PDE (`\eqref{adv_field_T1}`, L886–L888):
`advFieldT1` is piecewise-$C^1$ $1$-periodic and solves `model2Residual_etam1`. -/
theorem advFieldT1_solves_etam1 {B : Finset ℝ} {σ P P' : ℝ → ℝ}
    (hP : IsCellP B σ P P') (T1Bar T0x : ℝ) :
    IsPiecewiseC1Periodic B (advFieldT1 T1Bar T0x P) (fun y ↦ P' y * T0x) ∧
      model2Residual_etam1 B σ (fun _ ↦ T0x) (fun y ↦ P' y * T0x) := by
  have hP0 := isCellP_iff.mp hP
  have hc1 : IsPiecewiseC1Periodic B (advFieldT1 T1Bar T0x P) (fun y ↦ P' y * T0x) := by
    rw [show advFieldT1 T1Bar T0x P = fun y ↦ T1Bar + T0x * P y by
          ext y; rw [advFieldT1_apply]; ring,
        show (fun y ↦ P' y * T0x) = fun y ↦ 0 + T0x * P' y by ext y; ring]
    exact (isPiecewiseC1Periodic_const B T1Bar).add (hP0.c1.const_mul T0x)
  refine ⟨hc1, model2Residual_etam1_iff.mpr ?_⟩
  rw [show (fun y ↦ σ y * (T0x + P' y * T0x)) = fun y ↦ T0x * (σ y * P' y + σ y) by ext y; ring,
      show (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ T0x * 0 by ext _; ring]
  exact hP0.flux_c1.const_mul T0x

/-- Leading-order homogenized equation for Model 2 (`\eqref{eq:eff_order0_adv}`, L875): averaging
`model2Residual_eta0` over $y \in [0, 1]$ yields
$\gamma_0^{\mathrm{adv}} \partial_t\mathcal{T}_0 = \sigma_0 \partial^2_{xx}\mathcal{T}_0 + f$. -/
theorem eff_order0_adv {B : Finset ℝ} {σ ρ P P' T1 T1x T2y : ℝ → ℝ}
    {c v T0t T0x T0xx f : ℝ}
    (hσ : IsPositiveLaminate B σ) (hρ : IsPiecewiseReg B ρ) (hP : IsCellP B σ P P')
    (hres : model2Residual_eta0 B σ ρ T1 T1x T2y (fun _ ↦ T0t) (fun _ ↦ T0x)
      (fun y ↦ -σ y * (T0xx + P' y * T0xx)) c v f) :
    gamma0Adv c ρ * T0t = sigma0 σ * T0xx + f := by
  have hmean := unitMean_deriv_eq_zero (model2Residual_eta0_iff.mp hres)
  have h1 : (fun y ↦ c * ρ y * T0t + c * (ρ y - gamma0 ρ) * v * T0x +
      -σ y * (T0xx + P' y * T0xx) - f) =
      fun y ↦ ((c * T0t) * ρ y + (c * v * T0x) * (ρ y - gamma0 ρ)) - (sigma0 σ * T0xx + f) := by
    ext y; linear_combination -T0xx * sigma_mul_P'_add_one_eq_sigma0 hσ hP y
  have hi1 := (hρ.const_mul (c * T0t)).intervalIntegrable
  have hi2 := ((hρ.sub (isPiecewiseReg_const B (gamma0 ρ))).const_mul
    (c * v * T0x)).intervalIntegrable
  rw [h1, unitMean_sub (hi1.add hi2) intervalIntegrable_const, unitMean_add hi1 hi2,
    unitMean_smul, unitMean_smul, unitMean_sub hρ.intervalIntegrable intervalIntegrable_const,
    unitMean_const, unitMean_const, gamma0_def, sub_self, mul_zero, add_zero] at hmean
  rw [gamma0Adv_def, gamma0_def]
  linarith

/-- Verification of the order $\eta^0$ cell PDE (`\eqref{eq:second_order_decompo_adv}`, L897–L900):
under `\eqref{eq:eff_order0_adv}`, `advFieldT2` is piecewise-$C^1$ $1$-periodic, solves
`model2Residual_eta0`, and makes the physical flux $\sigma(\partial_x T_1 + \partial_y T_2)$
continuous across $B$. -/
theorem advFieldT2_solves_eta0 {B : Finset ℝ}
    {σ ρ P P' RAdv RAdv' S S' A A' : ℝ → ℝ}
    {c v T2Bar T1x T1Bar T0xx T0x T0t f : ℝ}
    (hσ : IsPositiveLaminate B σ)
    (hP : IsCellP B σ P P') (hRAdv : IsCellRAdv B σ ρ P RAdv RAdv' c v)
    (hS : IsCellS B σ (fun y ↦ c * ρ y) P S S') (hA : IsCellA B σ P A A')
    (h0 : gamma0Adv c ρ * T0t = sigma0 σ * T0xx + f) :
    IsPiecewiseC1Periodic B (advFieldT2 T2Bar T1x T0x T0t f P RAdv S A)
      (fun y ↦ P' y * T1x + RAdv' y * T0x + S' y * T0t + A' y * f) ∧
    Continuous (fun y ↦ σ y * (advFieldT1 T1x T0xx P y +
      (P' y * T1x + RAdv' y * T0x + S' y * T0t + A' y * f))) ∧
    model2Residual_eta0 B σ ρ (advFieldT1 T1Bar T0x P) (advFieldT1 T1x T0xx P)
      (fun y ↦ P' y * T1x + RAdv' y * T0x + S' y * T0t + A' y * f)
      (fun _ ↦ T0t) (fun _ ↦ T0x) (fun y ↦ -σ y * (T0xx + P' y * T0xx)) c v f := by
  have hP0 := isCellP_iff.mp hP; have hR0 := isCellRAdv_iff.mp hRAdv
  have hS0 := isCellS_iff.mp hS; have hA0 := isCellA_iff.mp hA
  have hs0 : sigma0 σ ≠ 0 := sigma0_ne_zero hσ
  have hT2_c1 : IsPiecewiseC1Periodic B (advFieldT2 T2Bar T1x T0x T0t f P RAdv S A)
      (fun y ↦ P' y * T1x + RAdv' y * T0x + S' y * T0t + A' y * f) := by
    rw [show advFieldT2 T2Bar T1x T0x T0t f P RAdv S A =
          fun y ↦ (((T2Bar + T1x * P y) + T0x * RAdv y) + T0t * S y) + f * A y by
          ext y; rw [advFieldT2_apply]; ring,
        show (fun y ↦ P' y * T1x + RAdv' y * T0x + S' y * T0t + A' y * f) =
          fun y ↦ (((0 + T1x * P' y) + T0x * RAdv' y) + T0t * S' y) + f * A' y by ext y; ring]
    exact ((((isPiecewiseC1Periodic_const B T2Bar).add (hP0.c1.const_mul T1x)).add
      (hR0.c1.const_mul T0x)).add (hS0.c1.const_mul T0t)).add (hA0.c1.const_mul f)
  have hT0xx : T0xx = (sigma0 σ)⁻¹ * (gamma0Adv c ρ * T0t - f) := by
    calc T0xx = (sigma0 σ)⁻¹ * (sigma0 σ * T0xx) := by field_simp
      _ = _ := by congr 1; linarith
  have hres : model2Residual_eta0 B σ ρ (advFieldT1 T1Bar T0x P) (advFieldT1 T1x T0xx P)
      (fun y ↦ P' y * T1x + RAdv' y * T0x + S' y * T0t + A' y * f)
      (fun _ ↦ T0t) (fun _ ↦ T0x) (fun y ↦ -σ y * (T0xx + P' y * T0xx)) c v f := by
    rw [model2Residual_eta0_iff,
      show (fun y ↦ -twoScaleFlux σ (advFieldT1 T1x T0xx P)
            (fun y ↦ P' y * T1x + RAdv' y * T0x + S' y * T0t + A' y * f) y +
            c * gamma0 ρ * v * advFieldT1 T1Bar T0x P y) =
          fun y ↦ (((c * gamma0 ρ * v * T1Bar + T1x * (σ y * P' y + σ y)) +
            T0x * (σ y * RAdv' y + v * c * gamma0 ρ * P y)) +
            T0t * (σ y * S' y + gamma0 (fun w ↦ c * ρ w) / sigma0 σ * (σ y * P y))) +
            f * (σ y * A' y + -(sigma0 σ)⁻¹ * (σ y * P y)) by
          ext y; simp only [twoScaleFlux_apply, advFieldT1_apply, ← gamma0Adv_eq_gamma0,
            gamma0Adv_def, hT0xx]
          field_simp; ring,
      show (fun y ↦ c * ρ y * T0t + c * (ρ y - gamma0 ρ) * v * T0x +
            -σ y * (T0xx + P' y * T0xx) - f) =
          fun y ↦ (((0 + T1x * 0) + T0x * ((ρ y - gamma0 ρ) * c * v)) +
            T0t * (c * ρ y - gamma0 (fun w ↦ c * ρ w))) + f * 0 by
          ext y; rw [← gamma0Adv_eq_gamma0]
          linear_combination -T0xx * sigma_mul_P'_add_one_eq_sigma0 hσ hP y + h0]
    exact ((((isPiecewiseC1Periodic_const B (c * gamma0 ρ * v * T1Bar)).add
      (hP0.flux_c1.const_mul T1x)).add (hR0.flux_c1.const_mul T0x)).add
      (hS0.flux_c1.const_mul T0t)).add (hA0.flux_c1.const_mul f)
  have hcont : Continuous (fun y ↦ σ y * (advFieldT1 T1x T0xx P y +
      (P' y * T1x + RAdv' y * T0x + S' y * T0t + A' y * f))) := by
    have heq : (fun y ↦ σ y * (advFieldT1 T1x T0xx P y +
          (P' y * T1x + RAdv' y * T0x + S' y * T0t + A' y * f))) =
        fun y ↦ (-twoScaleFlux σ (advFieldT1 T1x T0xx P)
          (fun y ↦ P' y * T1x + RAdv' y * T0x + S' y * T0t + A' y * f) y +
          c * gamma0 ρ * v * advFieldT1 T1Bar T0x P y) -
          c * gamma0 ρ * v * (T1Bar + P y * T0x) := by
      ext y; simp only [twoScaleFlux_apply, advFieldT1_apply]; ring
    rw [heq]
    exact (model2Residual_eta0_iff.mp hres).continuous.sub
      (continuous_const.mul (continuous_const.add (hP0.c1.continuous.mul continuous_const)))
  exact ⟨hT2_c1, hcont, hres⟩

private lemma unitMean_sigma_mul_RAdv'_eq {B : Finset ℝ} {σ ρ P P' RAdv RAdv' : ℝ → ℝ} {c v : ℝ}
    (hσ : IsPositiveLaminate B σ) (hρ : IsPiecewiseReg B ρ)
    (hP : IsCellP B σ P P') (hRAdv : IsCellRAdv B σ ρ P RAdv RAdv' c v) :
    unitMean (fun y ↦ σ y * RAdv' y) = (c * v) * unitMean (fun y ↦ ρ y * P y) := by
  have hP0 := isCellP_iff.mp hP
  have hPreg := hP0.c1.toIsPiecewiseReg
  have hm := (isCellRAdv_iff.mp hRAdv).unitMean_sigma_mul_deriv_eq hσ hP
  have h1 : unitMean (fun y ↦ (ρ y - gamma0 ρ) * c * v * P y) =
      (c * v) * unitMean (fun y ↦ ρ y * P y) := by
    rw [show (fun y ↦ (ρ y - gamma0 ρ) * c * v * P y) =
        fun y ↦ (c * v) * (ρ y * P y - gamma0 ρ * P y) by ext y; ring,
      unitMean_smul, unitMean_sub (hρ.mul hPreg).intervalIntegrable
        (hPreg.const_mul (gamma0 ρ)).intervalIntegrable,
      unitMean_smul, hP0.mean_zero, mul_zero, sub_zero]
  have h2 : unitMean (fun y ↦ v * c * gamma0 ρ * P y * P' y) = 0 := by
    have hPP' := unitMean_mul_deriv_eq_neg hP0.c1 hP0.c1
    rw [show (fun y ↦ P' y * P y) = fun y ↦ P y * P' y by ext y; ring] at hPP'
    rw [show (fun y ↦ v * c * gamma0 ρ * P y * P' y) =
        fun y ↦ (v * c * gamma0 ρ) * (P y * P' y) by ext y; ring,
      unitMean_smul, show unitMean (fun y ↦ P y * P' y) = 0 by linarith, mul_zero]
  rw [h1, h2, add_zero] at hm
  exact hm

/-- First-order reciprocal effective equation for Model 2 (`\eqref{eq:eff_order1_adv}`, L893):
averaging `model2Residual_eta1` with independent jet variables
$\partial_t\mathcal{T}_1, \partial_x\mathcal{T}_1, \partial^2_{xx}\mathcal{T}_1,
\partial^2_{xx}\mathcal{T}_0, \partial^3_{xxx}\mathcal{T}_0, \partial^2_{tx}\mathcal{T}_0,
\partial_x f$ and $\partial_x\eqref{eq:eff_order0_adv}$ yields
$\gamma_0^{\mathrm{adv}}\partial_t\mathcal{T}_1 = \sigma_0\partial^2_{xx}\mathcal{T}_1$. -/
theorem eff_order1_adv {B : Finset ℝ}
    {σ ρ P P' RAdv RAdv' S S' A A' T2 T2x T3y : ℝ → ℝ}
    {c v T1t T1x T1xx T0xx T0xxx T0xt fx : ℝ}
    (hσ : IsPositiveLaminate B σ) (hρ : IsPiecewiseReg B ρ)
    (hP : IsCellP B σ P P') (hS : IsCellS B σ (fun y ↦ c * ρ y) P S S')
    (hA : IsCellA B σ P A A') (hRAdv : IsCellRAdv B σ ρ P RAdv RAdv' c v)
    (h0x : gamma0Adv c ρ * T0xt = sigma0 σ * T0xxx + fx)
    (hres : model2Residual_eta1 B σ ρ T2 T2x T3y
      (advFieldT1 T1t T0xt P) (advFieldT1 T1x T0xx P)
      (fun y ↦ -σ y * (advFieldT1 T1xx T0xxx P y +
        (P' y * T1xx + RAdv' y * T0xx + S' y * T0xt + A' y * fx))) c v) :
    gamma0Adv c ρ * T1t = sigma0 σ * T1xx := by
  have hP0 := isCellP_iff.mp hP
  have hreg := IsPositiveLaminate.reg hσ
  have hPreg := hP0.c1.toIsPiecewiseReg
  have hIPP4 := eq_IPP4 hσ (hρ.const_mul c) hP hS
  rw [← gamma0Adv_eq_gamma0] at hIPP4
  have hIPP8 := eq_IPP8 hσ hP hA
  have hRAdv_mean := unitMean_sigma_mul_RAdv'_eq hσ hρ hP hRAdv
  have hmean := unitMean_deriv_eq_zero (model2Residual_eta1_iff.mp hres)
  have hρP_sub : unitMean (fun y ↦ (ρ y - gamma0 ρ) * P y) = unitMean (fun y ↦ ρ y * P y) := by
    rw [show (fun y ↦ (ρ y - gamma0 ρ) * P y) =
        fun y ↦ ρ y * P y - gamma0 ρ * P y by ext y; ring,
      unitMean_sub (hρ.mul hPreg).intervalIntegrable
        (hPreg.const_mul (gamma0 ρ)).intervalIntegrable,
      unitMean_smul, hP0.mean_zero, mul_zero, sub_zero]
  have hρsub := hρ.sub (isPiecewiseReg_const B (gamma0 ρ))
  have hlhs : unitMean (fun y ↦ c * ρ y * advFieldT1 T1t T0xt P y +
      c * (ρ y - gamma0 ρ) * v * advFieldT1 T1x T0xx P y) =
      gamma0Adv c ρ * T1t + c * T0xt * unitMean (fun y ↦ ρ y * P y) +
        c * v * T0xx * unitMean (fun y ↦ ρ y * P y) := by
    have hi1 := (hρ.const_mul (c * T1t)).intervalIntegrable
    have hi2 := ((hρ.mul hPreg).const_mul (c * T0xt)).intervalIntegrable
    have hi3 := (hρsub.const_mul (c * v * T1x)).intervalIntegrable
    have hi4 := ((hρsub.mul hPreg).const_mul (c * v * T0xx)).intervalIntegrable
    rw [show (fun y ↦ c * ρ y * advFieldT1 T1t T0xt P y +
        c * (ρ y - gamma0 ρ) * v * advFieldT1 T1x T0xx P y) =
        fun y ↦ ((c * T1t) * ρ y + (c * T0xt) * (ρ y * P y)) +
          ((c * v * T1x) * (ρ y - gamma0 ρ) + (c * v * T0xx) * ((ρ y - gamma0 ρ) * P y)) by
        ext y; simp only [advFieldT1_apply]; ring,
      unitMean_add (hi1.add hi2) (hi3.add hi4), unitMean_add hi1 hi2, unitMean_add hi3 hi4,
      unitMean_smul, unitMean_smul, unitMean_smul, unitMean_smul, hρP_sub,
      unitMean_sub hρ.intervalIntegrable intervalIntegrable_const, unitMean_const, gamma0_def,
      sub_self, mul_zero, zero_add, gamma0Adv_def, gamma0_def]
    ring
  have hrhs : unitMean (fun y ↦ σ y * (advFieldT1 T1xx T0xxx P y +
      (P' y * T1xx + RAdv' y * T0xx + S' y * T0xt + A' y * fx))) =
      sigma0 σ * T1xx + T0xxx * unitMean (fun y ↦ σ y * P y) +
        T0xx * unitMean (fun y ↦ σ y * RAdv' y) +
        T0xt * unitMean (fun y ↦ σ y * S' y) + fx * unitMean (fun y ↦ σ y * A' y) := by
    have h1 : (fun y ↦ σ y * (T1xx + T1xx * P' y)) = fun _ ↦ sigma0 σ * T1xx := by
      ext y; linear_combination T1xx * sigma_mul_P'_add_one_eq_sigma0 hσ hP y
    have hi1 := (hreg.mul ((isPiecewiseReg_const B T1xx).add
      (hP0.c1.deriv_reg.const_mul T1xx))).intervalIntegrable
    have hiP := ((hreg.mul hPreg).const_mul T0xxx).intervalIntegrable
    have hi2 :=
      ((hreg.mul (isCellRAdv_iff.mp hRAdv).c1.deriv_reg).const_mul T0xx).intervalIntegrable
    have hi3 := ((hreg.mul (isCellS_iff.mp hS).c1.deriv_reg).const_mul T0xt).intervalIntegrable
    have hi4 := ((hreg.mul (isCellA_iff.mp hA).c1.deriv_reg).const_mul fx).intervalIntegrable
    rw [show (fun y ↦ σ y * (advFieldT1 T1xx T0xxx P y +
          (P' y * T1xx + RAdv' y * T0xx + S' y * T0xt + A' y * fx))) =
        fun y ↦ (((σ y * (T1xx + T1xx * P' y) + T0xxx * (σ y * P y)) +
          T0xx * (σ y * RAdv' y)) + T0xt * (σ y * S' y)) + fx * (σ y * A' y) by
        ext y; simp only [advFieldT1_apply]; ring,
      unitMean_add (((hi1.add hiP).add hi2).add hi3) hi4,
      unitMean_add ((hi1.add hiP).add hi2) hi3, unitMean_add (hi1.add hiP) hi2,
      unitMean_add hi1 hiP, h1, unitMean_const,
      unitMean_smul, unitMean_smul, unitMean_smul, unitMean_smul]
  have h1_int := ((hρ.const_mul (c * T1t)).add ((hρ.mul hPreg).const_mul (c * T0xt))).add
    ((hρsub.const_mul (c * v * T1x)).add
      ((hρsub.mul hPreg).const_mul (c * v * T0xx)))
  have h2_int := hreg.mul (((isPiecewiseReg_const B T1xx).add (hPreg.const_mul T0xxx)).add
    ((((hP0.c1.deriv_reg.const_mul T1xx).add ((isCellRAdv_iff.mp hRAdv).c1.deriv_reg.const_mul
      T0xx)).add ((isCellS_iff.mp hS).c1.deriv_reg.const_mul T0xt)).add
      ((isCellA_iff.mp hA).c1.deriv_reg.const_mul fx)))
  have hsplit : (fun y ↦ c * ρ y * advFieldT1 T1t T0xt P y +
      c * (ρ y - gamma0 ρ) * v * advFieldT1 T1x T0xx P y +
      -σ y * (advFieldT1 T1xx T0xxx P y +
        (P' y * T1xx + RAdv' y * T0xx + S' y * T0xt + A' y * fx))) =
      fun y ↦ (c * ρ y * advFieldT1 T1t T0xt P y +
        c * (ρ y - gamma0 ρ) * v * advFieldT1 T1x T0xx P y) -
        σ y * (advFieldT1 T1xx T0xxx P y +
          (P' y * T1xx + RAdv' y * T0xx + S' y * T0xt + A' y * fx)) := by ext y; ring
  have h1_int' : IntervalIntegrable (fun y ↦ c * ρ y * advFieldT1 T1t T0xt P y +
      c * (ρ y - gamma0 ρ) * v * advFieldT1 T1x T0xx P y) volume 0 1 := by
    rw [show (fun y ↦ c * ρ y * advFieldT1 T1t T0xt P y +
        c * (ρ y - gamma0 ρ) * v * advFieldT1 T1x T0xx P y) =
      fun y ↦ (c * T1t) * ρ y + (c * T0xt) * (ρ y * P y) +
        ((c * v * T1x) * (ρ y - gamma0 ρ) + (c * v * T0xx) * ((ρ y - gamma0 ρ) * P y)) by
      ext y; simp only [advFieldT1_apply]; ring]
    exact h1_int.intervalIntegrable
  have h2_int' : IntervalIntegrable (fun y ↦ σ y * (advFieldT1 T1xx T0xxx P y +
      (P' y * T1xx + RAdv' y * T0xx + S' y * T0xt + A' y * fx))) volume 0 1 := by
    rw [show (fun y ↦ σ y * (advFieldT1 T1xx T0xxx P y +
        (P' y * T1xx + RAdv' y * T0xx + S' y * T0xt + A' y * fx))) =
      fun y ↦ σ y * (T1xx + T0xxx * P y +
        (((T1xx * P' y + T0xx * RAdv' y) + T0xt * S' y) + fx * A' y)) by
      ext y; simp only [advFieldT1_apply]; ring]
    exact h2_int.intervalIntegrable
  rw [hsplit, unitMean_sub h1_int' h2_int', hlhs, hrhs] at hmean
  have hcρP : unitMean (fun y ↦ c * ρ y * P y) = c * unitMean (fun y ↦ ρ y * P y) := by
    rw [show (fun y ↦ c * ρ y * P y) = fun y ↦ c * (ρ y * P y) by ext y; ring, unitMean_smul]
  have hs0 : sigma0 σ ≠ 0 := sigma0_ne_zero hσ
  have hfx : fx = gamma0Adv c ρ * T0xt - sigma0 σ * T0xxx := by linarith
  rw [hRAdv_mean, hIPP4, hIPP8, hcρP, hfx] at hmean
  field_simp at hmean
  exact mul_right_cancel₀ hs0 (by linarith)

/-- Verification of the order $\eta^1$ cell PDE (Appendix A.4, `\eqref{cell_pb_L_adv}`–
`\eqref{cell_pb_B_adv}`): under `\eqref{eq:eff_order0_adv}`, $\partial_x\eqref{eq:eff_order0_adv}$,
and `\eqref{eq:eff_order1_adv}`, `advFieldT3` is piecewise-$C^1$ $1$-periodic, solves
`model2Residual_eta1`, and makes $\sigma(\partial_x T_2 + \partial_y T_3)$ continuous across $B$. -/
theorem advFieldT3_solves_eta1 {B : Finset ℝ}
    {σ ρ P P' RAdv RAdv' S S' A A' LAdv LAdv' M M' NAdv NAdv' BAdv BAdv' C C' : ℝ → ℝ}
    {c v T3Bar T2x T2Bar T1xx T1x T1t T0xxx T0xx T0xt T0x T0t f fx : ℝ}
    (hc : c ≠ 0) (hσ : IsPositiveLaminate B σ) (hρ : IsPositiveLaminate B ρ)
    (hP : IsCellP B σ P P') (hRAdv : IsCellRAdv B σ ρ P RAdv RAdv' c v)
    (hS : IsCellS B σ (fun y ↦ c * ρ y) P S S') (hA : IsCellA B σ P A A')
    (hLAdv : IsCellLAdv B σ ρ P S RAdv RAdv' LAdv LAdv' c v)
    (hM : IsCellM B σ (fun y ↦ c * ρ y) P S S' M M')
    (hNAdv : IsCellNAdv B σ ρ RAdv NAdv NAdv' c v)
    (hBAdv : IsCellBAdv B σ ρ A' S' BAdv BAdv' c v)
    (hC : IsCellC B σ P A A' C C')
    (h0 : gamma0Adv c ρ * T0t = sigma0 σ * T0xx + f)
    (h0x : gamma0Adv c ρ * T0xt = sigma0 σ * T0xxx + fx)
    (h1 : gamma0Adv c ρ * T1t = sigma0 σ * T1xx) :
    let T3y := fun y ↦ P' y * T2x + RAdv' y * T1x + S' y * T1t +
      LAdv' y * T0xx + M' y * T0xt + NAdv' y * T0x + BAdv' y * f + C' y * fx
    IsPiecewiseC1Periodic B
      (advFieldT3 T3Bar T2x T1x T1t T0xx T0xt T0x f fx P RAdv S LAdv M NAdv BAdv C) T3y ∧
    Continuous (fun y ↦ σ y * (advFieldT2 T2x T1xx T0xx T0xt fx P RAdv S A y + T3y y)) ∧
    model2Residual_eta1 B σ ρ
      (advFieldT2 T2Bar T1x T0x T0t f P RAdv S A)
      (advFieldT2 T2x T1xx T0xx T0xt fx P RAdv S A) T3y
      (advFieldT1 T1t T0xt P) (advFieldT1 T1x T0xx P)
      (fun y ↦ -σ y * (advFieldT1 T1xx T0xxx P y +
        (P' y * T1xx + RAdv' y * T0xx + S' y * T0xt + A' y * fx))) c v := by
  intro T3y
  have hP0 := isCellP_iff.mp hP; have hR0 := isCellRAdv_iff.mp hRAdv
  have hS0 := isCellS_iff.mp hS; have hA0 := isCellA_iff.mp hA
  have hL0 := isCellLAdv_iff.mp hLAdv; have hM0 := isCellM_iff.mp hM
  have hN0 := isCellNAdv_iff.mp hNAdv; have hB0 := isCellBAdv_iff.mp hBAdv
  have hC0 := isCellC_iff.mp hC
  have hs0 : sigma0 σ ≠ 0 := sigma0_ne_zero hσ
  have hg0 : gamma0 ρ ≠ 0 := gamma0_ne_zero hρ
  have hT3_c1 : IsPiecewiseC1Periodic B
      (advFieldT3 T3Bar T2x T1x T1t T0xx T0xt T0x f fx P RAdv S LAdv M NAdv BAdv C) T3y := by
    rw [show advFieldT3 T3Bar T2x T1x T1t T0xx T0xt T0x f fx P RAdv S LAdv M NAdv BAdv C =
          fun y ↦ (((((((T3Bar + T2x * P y) + T1x * RAdv y) + T1t * S y) +
            T0xx * LAdv y) + T0xt * M y) + T0x * NAdv y) + f * BAdv y) + fx * C y by
          ext y; rw [advFieldT3_apply]; ring,
        show T3y = fun y ↦ (((((((0 + T2x * P' y) + T1x * RAdv' y) + T1t * S' y) +
            T0xx * LAdv' y) + T0xt * M' y) + T0x * NAdv' y) + f * BAdv' y) + fx * C' y by
          ext y; dsimp only [T3y]; ring]
    exact ((((((((isPiecewiseC1Periodic_const B T3Bar).add (hP0.c1.const_mul T2x)).add
      (hR0.c1.const_mul T1x)).add (hS0.c1.const_mul T1t)).add
      (hL0.c1.const_mul T0xx)).add (hM0.c1.const_mul T0xt)).add
      (hN0.c1.const_mul T0x)).add (hB0.c1.const_mul f)).add (hC0.c1.const_mul fx)
  have hBAdv_flux : IsPiecewiseC1Periodic B
      (fun y ↦ σ y * BAdv' y + v * (gamma0 ρ * c * A y + S y)) (fun _ ↦ 0) := by
    have hsh : IsPiecewiseC1Periodic B (fun y ↦ v * (gamma0 ρ * c * A y + S y))
        (fun y ↦ v * (gamma0 ρ * c * A' y + S' y)) :=
      ((hA0.c1.const_mul (gamma0 ρ * c)).add hS0.c1).const_mul v
    have hsum := hB0.flux_c1.add hsh
    rwa [show (fun y ↦ (σ y * BAdv' y + 0) + v * (gamma0 ρ * c * A y + S y)) =
          fun y ↦ σ y * BAdv' y + v * (gamma0 ρ * c * A y + S y) by ext y; ring,
        show (fun y ↦ -v * (gamma0 ρ * c * A' y + S' y) + v * (gamma0 ρ * c * A' y + S' y)) =
          fun _ ↦ 0 by ext y; ring] at hsum
  have hT1xx : T1xx = (sigma0 σ)⁻¹ * (c * gamma0 ρ * T1t) := by
    calc T1xx = (sigma0 σ)⁻¹ * (sigma0 σ * T1xx) := by field_simp
      _ = _ := by rw [← h1, gamma0Adv_def]
  have hT0t : T0t = (c * gamma0 ρ)⁻¹ * (sigma0 σ * T0xx + f) := by
    calc T0t = (c * gamma0 ρ)⁻¹ * (gamma0Adv c ρ * T0t) := by rw [gamma0Adv_def]; field_simp
      _ = _ := by rw [h0]
  have hT0xxx : T0xxx = (sigma0 σ)⁻¹ * (c * gamma0 ρ * T0xt - fx) := by
    calc T0xxx = (sigma0 σ)⁻¹ * (sigma0 σ * T0xxx) := by field_simp
      _ = _ := by congr 1; rw [← gamma0Adv_def]; linarith
  have hres : model2Residual_eta1 B σ ρ
      (advFieldT2 T2Bar T1x T0x T0t f P RAdv S A)
      (advFieldT2 T2x T1xx T0xx T0xt fx P RAdv S A) T3y
      (advFieldT1 T1t T0xt P) (advFieldT1 T1x T0xx P)
      (fun y ↦ -σ y * (advFieldT1 T1xx T0xxx P y +
        (P' y * T1xx + RAdv' y * T0xx + S' y * T0xt + A' y * fx))) c v := by
    rw [model2Residual_eta1_iff,
      show (fun y ↦ -twoScaleFlux σ (advFieldT2 T2x T1xx T0xx T0xt fx P RAdv S A) T3y y +
            c * gamma0 ρ * v * advFieldT2 T2Bar T1x T0x T0t f P RAdv S A y) =
          fun y ↦ ((((((((c * gamma0 ρ * v * T2Bar + T2x * (σ y * P' y + σ y)) +
            T1x * (σ y * RAdv' y + v * c * gamma0 ρ * P y)) +
            T1t * (σ y * S' y + gamma0 (fun w ↦ c * ρ w) / sigma0 σ * (σ y * P y))) +
            T0xx * (σ y * LAdv' y + (v * sigma0 σ * S y + σ y * RAdv y))) +
            T0xt * (σ y * M' y + σ y * S y)) +
            T0x * (σ y * NAdv' y + gamma0 ρ * c * v * RAdv y)) +
            f * (σ y * BAdv' y + v * (gamma0 ρ * c * A y + S y))) +
            fx * (σ y * C' y + σ y * A y)) by
          ext y; dsimp only [T3y]
          simp only [twoScaleFlux_apply, advFieldT2_apply, ← gamma0Adv_eq_gamma0,
            gamma0Adv_def, hT1xx, hT0t]
          field_simp; ring,
      show (fun y ↦ c * ρ y * advFieldT1 T1t T0xt P y +
            c * (ρ y - gamma0 ρ) * v * advFieldT1 T1x T0xx P y +
            -σ y * (advFieldT1 T1xx T0xxx P y +
              (P' y * T1xx + RAdv' y * T0xx + S' y * T0xt + A' y * fx))) =
          fun y ↦ ((((((((0 + T2x * 0) + T1x * ((ρ y - gamma0 ρ) * c * v)) +
            T1t * (c * ρ y - gamma0 (fun w ↦ c * ρ w))) +
            T0xx * ((ρ y - gamma0 ρ) * c * v * P y - σ y * RAdv' y)) +
            T0xt * (-σ y * S' y + c * ρ y * P y -
              gamma0 (fun w ↦ c * ρ w) / sigma0 σ * (σ y * P y))) +
            T0x * 0) + f * 0) +
            fx * (-σ y * A' y + (sigma0 σ)⁻¹ * (σ y * P y))) by
          ext y; simp only [advFieldT1_apply, ← gamma0Adv_eq_gamma0, gamma0Adv_def]
          have hp := sigma_mul_P'_add_one_eq_sigma0 hσ hP y
          rw [hT0xxx]
          have h1' : c * gamma0 ρ * T1t = sigma0 σ * T1xx := by rwa [← gamma0Adv_def]
          field_simp
          linear_combination sigma0 σ * (-T1xx * hp + h1')]
    exact ((((((((isPiecewiseC1Periodic_const B (c * gamma0 ρ * v * T2Bar)).add
      (hP0.flux_c1.const_mul T2x)).add (hR0.flux_c1.const_mul T1x)).add
      (hS0.flux_c1.const_mul T1t)).add (hL0.flux_c1.const_mul T0xx)).add
      (hM0.flux_c1.const_mul T0xt)).add (hN0.flux_c1.const_mul T0x)).add
      (hBAdv_flux.const_mul f)).add (hC0.flux_c1.const_mul fx)
  have hcont : Continuous (fun y ↦ σ y *
      (advFieldT2 T2x T1xx T0xx T0xt fx P RAdv S A y + T3y y)) := by
    have heq : (fun y ↦ σ y * (advFieldT2 T2x T1xx T0xx T0xt fx P RAdv S A y + T3y y)) =
        fun y ↦ (-twoScaleFlux σ (advFieldT2 T2x T1xx T0xx T0xt fx P RAdv S A) T3y y +
          c * gamma0 ρ * v * advFieldT2 T2Bar T1x T0x T0t f P RAdv S A y) -
          c * gamma0 ρ * v * (T2Bar + P y * T1x + RAdv y * T0x + S y * T0t + A y * f) := by
      ext y; simp only [twoScaleFlux_apply, advFieldT2_apply]; ring
    rw [heq]
    exact (model2Residual_eta1_iff.mp hres).continuous.sub (continuous_const.mul
      (((((continuous_const.add (hP0.c1.continuous.mul continuous_const)).add
        (hR0.c1.continuous.mul continuous_const)).add
        (hS0.c1.continuous.mul continuous_const)).add
        (hA0.c1.continuous.mul continuous_const))))
  exact ⟨hT3_c1, hcont, hres⟩

/-- Non-reciprocal third-order spatial derivative coefficient $\mathcal{N}_{\mathrm{adv}}$
(`\eqref{eq:Ncoeff_adv}`, L917). -/
noncomputable def nonRecipCoeffAdv (σ ρ RAdv S LAdv' : ℝ → ℝ) (v : ℝ) : ℝ :=
  -(sigma0 σ / gamma0 ρ) * unitMean (fun y ↦ ρ y * RAdv y) -
    v * (sigma0 σ / gamma0 ρ) * unitMean (fun y ↦ ρ y * S y) +
      unitMean (fun y ↦ σ y * RAdv y) +
        unitMean (fun y ↦ σ y * LAdv' y)

theorem nonRecipCoeffAdv_def (σ ρ RAdv S LAdv' : ℝ → ℝ) (v : ℝ) :
    nonRecipCoeffAdv σ ρ RAdv S LAdv' v =
      -(sigma0 σ / gamma0 ρ) * unitMean (fun y ↦ ρ y * RAdv y) -
        v * (sigma0 σ / gamma0 ρ) * unitMean (fun y ↦ ρ y * S y) +
          unitMean (fun y ↦ σ y * RAdv y) +
            unitMean (fun y ↦ σ y * LAdv' y) := by
  unfold nonRecipCoeffAdv; rfl

/-- Right-hand side of the second-order effective equation `\eqref{eff_order2_adv}` (L904–L910)
for $\gamma_0^{\mathrm{adv}}\partial_t\mathcal{T}_2 - \sigma_0\partial^2_{xx}\mathcal{T}_2$. -/
noncomputable def effOrder2AdvRhs (σ ρ RAdv S M' NAdv' LAdv' A C' BAdv' : ℝ → ℝ)
    (c v T0txx T0xx T0xxx ft fxx fx : ℝ) : ℝ :=
  (-(sigma0 σ / gamma0 ρ) * unitMean (fun y ↦ ρ y * S y) +
      unitMean (fun y ↦ σ y * S y) + unitMean (fun y ↦ σ y * M' y)) * T0txx +
    (-c * v * unitMean (fun y ↦ ρ y * RAdv y) + unitMean (fun y ↦ σ y * NAdv' y)) * T0xx +
    nonRecipCoeffAdv σ ρ RAdv S LAdv' v * T0xxx +
    (-(gamma0 ρ)⁻¹ * unitMean (fun y ↦ ρ y * S y) - c * unitMean (fun y ↦ ρ y * A y)) * ft +
    (unitMean (fun y ↦ σ y * C' y) + unitMean (fun y ↦ σ y * A y)) * fxx +
    (-(gamma0 ρ)⁻¹ * unitMean (fun y ↦ ρ y * RAdv y) - c * v * unitMean (fun y ↦ ρ y * A y) +
      unitMean (fun y ↦ σ y * BAdv' y) - (v / gamma0 ρ) * unitMean (fun y ↦ ρ y * S y)) * fx

theorem effOrder2AdvRhs_def (σ ρ RAdv S M' NAdv' LAdv' A C' BAdv' : ℝ → ℝ)
    (c v T0txx T0xx T0xxx ft fxx fx : ℝ) :
    effOrder2AdvRhs σ ρ RAdv S M' NAdv' LAdv' A C' BAdv' c v T0txx T0xx T0xxx ft fxx fx =
      (-(sigma0 σ / gamma0 ρ) * unitMean (fun y ↦ ρ y * S y) +
          unitMean (fun y ↦ σ y * S y) + unitMean (fun y ↦ σ y * M' y)) * T0txx +
        (-c * v * unitMean (fun y ↦ ρ y * RAdv y) + unitMean (fun y ↦ σ y * NAdv' y)) * T0xx +
        nonRecipCoeffAdv σ ρ RAdv S LAdv' v * T0xxx +
        (-(gamma0 ρ)⁻¹ * unitMean (fun y ↦ ρ y * S y) - c * unitMean (fun y ↦ ρ y * A y)) * ft +
        (unitMean (fun y ↦ σ y * C' y) + unitMean (fun y ↦ σ y * A y)) * fxx +
        (-(gamma0 ρ)⁻¹ * unitMean (fun y ↦ ρ y * RAdv y) - c * v * unitMean (fun y ↦ ρ y * A y) +
          unitMean (fun y ↦ σ y * BAdv' y) -
          (v / gamma0 ρ) * unitMean (fun y ↦ ρ y * S y)) * fx := by
  unfold effOrder2AdvRhs; rfl

/-- Second-order homogenized equation for Model 2 (`\eqref{eff_order2_adv}`, L904–L910):
substituting `advFieldT2` and `advFieldT3` into `model2Residual_eta2` and eliminating
$\partial^2_{tx}\mathcal{T}_0$, $\partial^2_{tt}\mathcal{T}_0$, and $\partial^3_{xxx}\mathcal{T}_1$
via $\partial_x\eqref{eq:eff_order0_adv}$, $\partial_t\eqref{eq:eff_order0_adv}$, and
$\partial_x\eqref{eq:eff_order1_adv}$ yields
$\gamma_0^{\mathrm{adv}}\partial_t\mathcal{T}_2 - \sigma_0\partial^2_{xx}\mathcal{T}_2 =
\text{effOrder2AdvRhs}$. -/
theorem eff_order2_adv {B : Finset ℝ}
    {σ ρ P P' RAdv RAdv' S S' A A' LAdv LAdv' M M' NAdv NAdv' BAdv BAdv' C C' : ℝ → ℝ}
    {c v T2t T2x T2xx T1tx T1xx T1xxx T0tt T0txx T0xt T0xxx T0xx ft fx fxx : ℝ}
    (hc : c ≠ 0) (hσ : IsPositiveLaminate B σ) (hρ : IsPositiveLaminate B ρ)
    (hP : IsCellP B σ P P') (hRAdv : IsCellRAdv B σ ρ P RAdv RAdv' c v)
    (hS : IsCellS B σ (fun y ↦ c * ρ y) P S S') (hA : IsCellA B σ P A A')
    (hLAdv : IsCellLAdv B σ ρ P S RAdv RAdv' LAdv LAdv' c v)
    (hM : IsCellM B σ (fun y ↦ c * ρ y) P S S' M M')
    (hNAdv : IsCellNAdv B σ ρ RAdv NAdv NAdv' c v)
    (hBAdv : IsCellBAdv B σ ρ A' S' BAdv BAdv' c v)
    (hC : IsCellC B σ P A A' C C')
    (h0x : gamma0Adv c ρ * T0xt = sigma0 σ * T0xxx + fx)
    (h0t : gamma0Adv c ρ * T0tt = sigma0 σ * T0txx + ft)
    (h1x : gamma0Adv c ρ * T1tx = sigma0 σ * T1xxx)
    (hres : model2Residual_eta2 σ ρ
      (advFieldT2 T2t T1tx T0xt T0tt ft P RAdv S A)
      (advFieldT2 T2x T1xx T0xx T0xt fx P RAdv S A)
      (advFieldT2 T2xx T1xxx T0xxx T0txx fxx P RAdv S A)
      (fun y ↦ P' y * T2xx + RAdv' y * T1xx + S' y * T1tx +
        LAdv' y * T0xxx + M' y * T0txx + NAdv' y * T0xx + BAdv' y * fx + C' y * fxx) c v) :
    gamma0Adv c ρ * T2t - sigma0 σ * T2xx =
      effOrder2AdvRhs σ ρ RAdv S M' NAdv' LAdv' A C' BAdv'
        c v T0txx T0xx T0xxx ft fxx fx := by
  have hP0 := isCellP_iff.mp hP; have hR0 := isCellRAdv_iff.mp hRAdv
  have hS0 := isCellS_iff.mp hS; have hA0 := isCellA_iff.mp hA
  have hL0 := isCellLAdv_iff.mp hLAdv; have hM0 := isCellM_iff.mp hM
  have hN0 := isCellNAdv_iff.mp hNAdv; have hB0 := isCellBAdv_iff.mp hBAdv
  have hC0 := isCellC_iff.mp hC
  have hreg := IsPositiveLaminate.reg hσ; have hρreg := IsPositiveLaminate.reg hρ
  have hs0 : sigma0 σ ≠ 0 := sigma0_ne_zero hσ
  have hg0 : gamma0 ρ ≠ 0 := gamma0_ne_zero hρ
  have hsub_mean : ∀ {u : ℝ → ℝ}, IsPiecewiseReg B u → unitMean u = 0 →
      unitMean (fun y ↦ (ρ y - gamma0 ρ) * u y) = unitMean (fun y ↦ ρ y * u y) := by
    intro u hu hum
    rw [show (fun y ↦ (ρ y - gamma0 ρ) * u y) = fun y ↦ ρ y * u y - gamma0 ρ * u y by ext y; ring,
      unitMean_sub (hρreg.mul hu).intervalIntegrable (hu.const_mul (gamma0 ρ)).intervalIntegrable,
      unitMean_smul, hum, mul_zero, sub_zero]
  have hρsub := hρreg.sub (isPiecewiseReg_const B (gamma0 ρ))
  have hlhs : unitMean (fun y ↦ c * ρ y * advFieldT2 T2t T1tx T0xt T0tt ft P RAdv S A y +
      c * (ρ y - gamma0 ρ) * v * advFieldT2 T2x T1xx T0xx T0xt fx P RAdv S A y) =
      gamma0Adv c ρ * T2t +
        c * T1tx * unitMean (fun y ↦ ρ y * P y) +
        c * T0xt * unitMean (fun y ↦ ρ y * RAdv y) +
        c * T0tt * unitMean (fun y ↦ ρ y * S y) +
        c * ft * unitMean (fun y ↦ ρ y * A y) +
        c * v * T1xx * unitMean (fun y ↦ ρ y * P y) +
        c * v * T0xx * unitMean (fun y ↦ ρ y * RAdv y) +
        c * v * T0xt * unitMean (fun y ↦ ρ y * S y) +
        c * v * fx * unitMean (fun y ↦ ρ y * A y) := by
    have l1 := (hρreg.const_mul (c * T2t)).intervalIntegrable
    have l2 := ((hρreg.mul hP0.c1.toIsPiecewiseReg).const_mul (c * T1tx)).intervalIntegrable
    have l3 := ((hρreg.mul hR0.c1.toIsPiecewiseReg).const_mul (c * T0xt)).intervalIntegrable
    have l4 := ((hρreg.mul hS0.c1.toIsPiecewiseReg).const_mul (c * T0tt)).intervalIntegrable
    have l5 := ((hρreg.mul hA0.c1.toIsPiecewiseReg).const_mul (c * ft)).intervalIntegrable
    have l6 := (hρsub.const_mul (c * v * T2x)).intervalIntegrable
    have l7 := ((hρsub.mul hP0.c1.toIsPiecewiseReg).const_mul (c * v * T1xx)).intervalIntegrable
    have l8 := ((hρsub.mul hR0.c1.toIsPiecewiseReg).const_mul (c * v * T0xx)).intervalIntegrable
    have l9 := ((hρsub.mul hS0.c1.toIsPiecewiseReg).const_mul (c * v * T0xt)).intervalIntegrable
    have l10 := ((hρsub.mul hA0.c1.toIsPiecewiseReg).const_mul (c * v * fx)).intervalIntegrable
    rw [show (fun y ↦ c * ρ y * advFieldT2 T2t T1tx T0xt T0tt ft P RAdv S A y +
          c * (ρ y - gamma0 ρ) * v * advFieldT2 T2x T1xx T0xx T0xt fx P RAdv S A y) =
        fun y ↦ ((((((((c * T2t) * ρ y + (c * T1tx) * (ρ y * P y)) +
          (c * T0xt) * (ρ y * RAdv y)) + (c * T0tt) * (ρ y * S y)) +
          (c * ft) * (ρ y * A y)) + (c * v * T2x) * (ρ y - gamma0 ρ)) +
          (c * v * T1xx) * ((ρ y - gamma0 ρ) * P y)) +
          (c * v * T0xx) * ((ρ y - gamma0 ρ) * RAdv y)) +
          ((c * v * T0xt) * ((ρ y - gamma0 ρ) * S y) +
            (c * v * fx) * ((ρ y - gamma0 ρ) * A y)) by
        ext y; simp only [advFieldT2_apply]; ring,
      unitMean_add (((((((l1.add l2).add l3).add l4).add l5).add l6).add l7).add l8) (l9.add l10),
      unitMean_add ((((((l1.add l2).add l3).add l4).add l5).add l6).add l7) l8,
      unitMean_add (((((l1.add l2).add l3).add l4).add l5).add l6) l7,
      unitMean_add ((((l1.add l2).add l3).add l4).add l5) l6,
      unitMean_add (((l1.add l2).add l3).add l4) l5,
      unitMean_add ((l1.add l2).add l3) l4, unitMean_add (l1.add l2) l3,
      unitMean_add l1 l2, unitMean_add l9 l10,
      unitMean_smul, unitMean_smul, unitMean_smul, unitMean_smul, unitMean_smul,
      unitMean_smul, unitMean_smul, unitMean_smul, unitMean_smul, unitMean_smul,
      hsub_mean hP0.c1.toIsPiecewiseReg hP0.mean_zero,
      hsub_mean hR0.c1.toIsPiecewiseReg hR0.mean_zero,
      hsub_mean hS0.c1.toIsPiecewiseReg hS0.mean_zero,
      hsub_mean hA0.c1.toIsPiecewiseReg hA0.mean_zero,
      unitMean_sub hρreg.intervalIntegrable intervalIntegrable_const, unitMean_const,
      gamma0_def, sub_self, mul_zero,
      gamma0Adv_def, gamma0_def]
    ring
  have hrhs : unitMean (fun y ↦ σ y *
      (advFieldT2 T2xx T1xxx T0xxx T0txx fxx P RAdv S A y +
        (P' y * T2xx + RAdv' y * T1xx + S' y * T1tx +
          LAdv' y * T0xxx + M' y * T0txx + NAdv' y * T0xx + BAdv' y * fx + C' y * fxx))) =
      sigma0 σ * T2xx +
        T1xxx * unitMean (fun y ↦ σ y * P y) +
        T0xxx * unitMean (fun y ↦ σ y * RAdv y) +
        T0txx * unitMean (fun y ↦ σ y * S y) +
        fxx * unitMean (fun y ↦ σ y * A y) +
        T1xx * unitMean (fun y ↦ σ y * RAdv' y) +
        T1tx * unitMean (fun y ↦ σ y * S' y) +
        T0xxx * unitMean (fun y ↦ σ y * LAdv' y) +
        T0txx * unitMean (fun y ↦ σ y * M' y) +
        T0xx * unitMean (fun y ↦ σ y * NAdv' y) +
        fx * unitMean (fun y ↦ σ y * BAdv' y) +
        fxx * unitMean (fun y ↦ σ y * C' y) := by
    have h1 : (fun y ↦ σ y * (T2xx + T2xx * P' y)) = fun _ ↦ sigma0 σ * T2xx := by
      ext y; linear_combination T2xx * sigma_mul_P'_add_one_eq_sigma0 hσ hP y
    have r1 := (hreg.mul ((isPiecewiseReg_const B T2xx).add
      (hP0.c1.deriv_reg.const_mul T2xx))).intervalIntegrable
    have r2 := ((hreg.mul hP0.c1.toIsPiecewiseReg).const_mul T1xxx).intervalIntegrable
    have r3 := ((hreg.mul hR0.c1.toIsPiecewiseReg).const_mul T0xxx).intervalIntegrable
    have r4 := ((hreg.mul hS0.c1.toIsPiecewiseReg).const_mul T0txx).intervalIntegrable
    have r5 := ((hreg.mul hA0.c1.toIsPiecewiseReg).const_mul fxx).intervalIntegrable
    have r6 := ((hreg.mul hR0.c1.deriv_reg).const_mul T1xx).intervalIntegrable
    have r7 := ((hreg.mul hS0.c1.deriv_reg).const_mul T1tx).intervalIntegrable
    have r8 := ((hreg.mul hL0.c1.deriv_reg).const_mul T0xxx).intervalIntegrable
    have r9 := ((hreg.mul hM0.c1.deriv_reg).const_mul T0txx).intervalIntegrable
    have r10 := ((hreg.mul hN0.c1.deriv_reg).const_mul T0xx).intervalIntegrable
    have r11 := ((hreg.mul hB0.c1.deriv_reg).const_mul fx).intervalIntegrable
    have r12 := ((hreg.mul hC0.c1.deriv_reg).const_mul fxx).intervalIntegrable
    rw [show (fun y ↦ σ y *
          (advFieldT2 T2xx T1xxx T0xxx T0txx fxx P RAdv S A y +
            (P' y * T2xx + RAdv' y * T1xx + S' y * T1tx +
              LAdv' y * T0xxx + M' y * T0txx + NAdv' y * T0xx + BAdv' y * fx + C' y * fxx))) =
        fun y ↦ ((((((((((σ y * (T2xx + T2xx * P' y) + T1xxx * (σ y * P y)) +
          T0xxx * (σ y * RAdv y)) + T0txx * (σ y * S y)) + fxx * (σ y * A y)) +
          T1xx * (σ y * RAdv' y)) + T1tx * (σ y * S' y)) + T0xxx * (σ y * LAdv' y)) +
          T0txx * (σ y * M' y)) + T0xx * (σ y * NAdv' y)) + fx * (σ y * BAdv' y)) +
          fxx * (σ y * C' y) by
        ext y; simp only [advFieldT2_apply]; ring,
      unitMean_add ((((((((((r1.add r2).add r3).add r4).add r5).add r6).add r7).add r8).add r9).add
        r10).add r11) r12,
      unitMean_add (((((((((r1.add r2).add r3).add r4).add r5).add r6).add r7).add r8).add r9).add
        r10) r11,
      unitMean_add ((((((((r1.add r2).add r3).add r4).add r5).add r6).add r7).add r8).add r9) r10,
      unitMean_add (((((((r1.add r2).add r3).add r4).add r5).add r6).add r7).add r8) r9,
      unitMean_add ((((((r1.add r2).add r3).add r4).add r5).add r6).add r7) r8,
      unitMean_add (((((r1.add r2).add r3).add r4).add r5).add r6) r7,
      unitMean_add ((((r1.add r2).add r3).add r4).add r5) r6,
      unitMean_add (((r1.add r2).add r3).add r4) r5,
      unitMean_add ((r1.add r2).add r3) r4, unitMean_add (r1.add r2) r3, unitMean_add r1 r2,
      h1, unitMean_const,
      unitMean_smul, unitMean_smul, unitMean_smul, unitMean_smul, unitMean_smul, unitMean_smul,
      unitMean_smul, unitMean_smul, unitMean_smul, unitMean_smul, unitMean_smul]
  have hbal := model2Residual_eta2_iff.mp hres
  rw [hlhs, hrhs] at hbal
  have hIPP4 := eq_IPP4 hσ (hρreg.const_mul c) hP hS
  rw [← gamma0Adv_eq_gamma0, show unitMean (fun y ↦ c * ρ y * P y) =
    c * unitMean (fun y ↦ ρ y * P y) by
    rw [show (fun y ↦ c * ρ y * P y) = fun y ↦ c * (ρ y * P y) by ext y; ring, unitMean_smul]]
    at hIPP4
  have hRAdv_mean := unitMean_sigma_mul_RAdv'_eq hσ hρreg hP hRAdv
  have hT1xxx : T1xxx = (sigma0 σ)⁻¹ * (c * gamma0 ρ * T1tx) := by
    calc T1xxx = (sigma0 σ)⁻¹ * (sigma0 σ * T1xxx) := by field_simp
      _ = _ := by rw [← h1x, gamma0Adv_def]
  have hT0xt : T0xt = (c * gamma0 ρ)⁻¹ * (sigma0 σ * T0xxx + fx) := by
    calc T0xt = (c * gamma0 ρ)⁻¹ * (gamma0Adv c ρ * T0xt) := by rw [gamma0Adv_def]; field_simp
      _ = _ := by rw [h0x]
  have hT0tt : T0tt = (c * gamma0 ρ)⁻¹ * (sigma0 σ * T0txx + ft) := by
    calc T0tt = (c * gamma0 ρ)⁻¹ * (gamma0Adv c ρ * T0tt) := by rw [gamma0Adv_def]; field_simp
      _ = _ := by rw [h0t]
  rw [hRAdv_mean, hIPP4, hT1xxx, hT0xt, hT0tt, gamma0Adv_def] at hbal
  rw [gamma0Adv_def, effOrder2AdvRhs_def, nonRecipCoeffAdv_def]
  field_simp [hc, hg0, hs0] at hbal ⊢
  apply mul_right_cancel₀ hs0
  linear_combination hbal

end Model2TwoScale

/-! ### 2. Explicit Corrector Derivatives `RAdv'` and `S'` -/

section ExplicitCorrectorDerivs

/-- Density fluctuation antiderivative $D(y) = \int_0^y (\rho(z) - \gamma_0\rho)\,\mathrm{d}z$. -/
noncomputable def rhoAntideriv (ρ : ℝ → ℝ) (y : ℝ) : ℝ :=
  cellAntideriv (fun z ↦ ρ z - gamma0 ρ) y

theorem rhoAntideriv_def (ρ : ℝ → ℝ) (y : ℝ) :
    rhoAntideriv ρ y = cellAntideriv (fun z ↦ ρ z - gamma0 ρ) y := by
  unfold rhoAntideriv; rfl

@[simp]
theorem rhoAntideriv_zero (ρ : ℝ → ℝ) : rhoAntideriv ρ 0 = 0 := by
  simp [rhoAntideriv_def]

theorem rhoAntideriv_c1 {B : Finset ℝ} {ρ : ℝ → ℝ} (hρ : IsPiecewiseReg B ρ) :
    IsPiecewiseC1Periodic B (rhoAntideriv ρ) (fun y ↦ ρ y - gamma0 ρ) := by
  have hrhs : IsPiecewiseReg B (fun y ↦ ρ y - gamma0 ρ) :=
    hρ.sub (isPiecewiseReg_const B (gamma0 ρ))
  have hmean : unitMean (fun y ↦ ρ y - gamma0 ρ) = 0 := by
    rw [unitMean_sub hρ.intervalIntegrable intervalIntegrable_const, unitMean_const, gamma0_def,
      sub_self]
  have heq : rhoAntideriv ρ = cellAntideriv (fun z ↦ ρ z - gamma0 ρ) :=
    funext (rhoAntideriv_def ρ)
  rw [heq]
  exact isPiecewiseC1Periodic_iff.mpr
    ⟨cellAntideriv_periodic hrhs hmean, cellAntideriv_continuous hrhs, hrhs,
      fun _ hy hyB ↦ cellAntideriv_hasDerivAt_off hrhs hy hyB⟩

theorem rhoAntideriv_eq_zero_of_const {B : Finset ℝ} {ρ : ℝ → ℝ} (ρ0 : ℝ)
    (hconst : ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → ρ y = ρ0) (hρ : IsPiecewiseReg B ρ) (y : ℝ) :
    rhoAntideriv ρ y = 0 := by
  have hg0 : gamma0 ρ = ρ0 := by
    rw [gamma0_def, unitMean_congr_off_finset B hconst, unitMean_const]
  have hDc1 := rhoAntideriv_c1 hρ
  have hzero : ∀ z ∈ Ioo (0 : ℝ) 1, z ∉ B → ρ z - gamma0 ρ = 0 := fun z hz hzB ↦ by
    rw [hconst z hz hzB, hg0, sub_self]
  have hconstD := eq_const_of_isPiecewiseC1Periodic_deriv_eq_zero hDc1 hzero y
  simpa [rhoAntideriv_zero] using hconstD

/-- Explicit formula for $R_{\mathrm{adv}}'$:
$R_{\mathrm{adv}}'(y) = c v \sigma(y)^{-1}(D(y) - \sigma_0 \langle D / \sigma \rangle -
(\gamma_0\rho) P(y))$. -/
theorem RAdv'_eq {B : Finset ℝ} {σ ρ P P' RAdv RAdv' : ℝ → ℝ} {c v : ℝ}
    (hσ : IsPositiveLaminate B σ) (hρ : IsPiecewiseReg B ρ)
    (hP : IsCellP B σ P P') (hRAdv : IsCellRAdv B σ ρ P RAdv RAdv' c v) (y : ℝ) :
    RAdv' y = c * v * (σ y)⁻¹ *
      (rhoAntideriv ρ y - sigma0 σ * unitMean (fun z ↦ rhoAntideriv ρ z * (σ z)⁻¹) -
        gamma0 ρ * P y) := by
  have hP0 := isCellP_iff.mp hP
  have hDc1 := rhoAntideriv_c1 hρ
  have hdiff_c1 : IsPiecewiseC1Periodic B
      (fun z ↦ (σ z * RAdv' z + v * c * gamma0 ρ * P z) - (c * v) * rhoAntideriv ρ z)
      (fun z ↦ (ρ z - gamma0 ρ) * c * v - (c * v) * (ρ z - gamma0 ρ)) :=
    (isCellRAdv_iff.mp hRAdv).flux_c1.sub (hDc1.const_mul (c * v))
  have hFc := flux_eq_const_of_deriv_eq_zero hdiff_c1 fun _ _ _ ↦ by ring
  set C : ℝ := (σ 0 * RAdv' 0 + v * c * gamma0 ρ * P 0) - (c * v) * rhoAntideriv ρ 0
  have hRAdv'_eq : ∀ z : ℝ, RAdv' z =
      (c * v * rhoAntideriv ρ z + C - v * c * gamma0 ρ * P z) * (σ z)⁻¹ := fun z ↦ by
    have hne : σ z ≠ 0 := IsPositiveLaminate.ne_zero hσ z
    have hz : (σ z * RAdv' z + v * c * gamma0 ρ * P z) - (c * v) * rhoAntideriv ρ z = C := hFc z
    calc RAdv' z = (σ z * RAdv' z) * (σ z)⁻¹ := by field_simp
      _ = (c * v * rhoAntideriv ρ z + C - v * c * gamma0 ρ * P z) * (σ z)⁻¹ := by
          congr 1; linarith
  have hinv := IsPositiveLaminate.inv_reg hσ
  have hDreg := hDc1.toIsPiecewiseReg
  have hPreg := hP0.c1.toIsPiecewiseReg
  have hmean0 : unitMean RAdv' = 0 := unitMean_deriv_eq_zero (isCellRAdv_iff.mp hRAdv).c1
  have hC : C = -c * v * sigma0 σ * unitMean (fun z ↦ rhoAntideriv ρ z * (σ z)⁻¹) := by
    have hi1 := ((hDreg.mul hinv).const_mul (c * v)).intervalIntegrable
    have hi2 := (hinv.const_mul C).intervalIntegrable
    have hmean_eq : unitMean RAdv' =
        (c * v) * unitMean (fun z ↦ rhoAntideriv ρ z * (σ z)⁻¹) +
        C * unitMean (fun z ↦ (σ z)⁻¹) -
        (v * c * gamma0 ρ) * unitMean (fun z ↦ P z * (σ z)⁻¹) := by
      rw [show RAdv' = fun z ↦ (c * v) * (rhoAntideriv ρ z * (σ z)⁻¹) +
          C * (σ z)⁻¹ - (v * c * gamma0 ρ) * (P z * (σ z)⁻¹) by
          ext z; rw [hRAdv'_eq z]; ring,
        unitMean_sub (hi1.add hi2) ((hPreg.mul hinv).const_mul _).intervalIntegrable,
        unitMean_add hi1 hi2, unitMean_smul, unitMean_smul, unitMean_smul]
    rw [hmean0, unitMean_P_mul_inv_sigma_eq_zero hσ hP, mul_zero, sub_zero] at hmean_eq
    have hpos : unitMean (fun z ↦ (σ z)⁻¹) ≠ 0 := (IsPositiveLaminate.inv_unitMean_pos hσ).ne'
    have hmul : C * unitMean (fun z ↦ (σ z)⁻¹) =
        -(c * v * unitMean (fun z ↦ rhoAntideriv ρ z * (σ z)⁻¹)) := by linarith
    rw [sigma0_def, ← mul_inv_cancel_right₀ hpos C, hmul]; ring
  rw [hRAdv'_eq y, hC]; ring

/-- Explicit formula for $S'$ in Model 2 with capacity $c\rho$:
$S'(y) = c\sigma(y)^{-1}(D(y) - \sigma_0\langle D / \sigma \rangle) -
c\frac{\gamma_0\rho}{\sigma_0} P(y)$. -/
theorem S'_adv_eq {B : Finset ℝ} {σ ρ P P' S S' : ℝ → ℝ} {c : ℝ}
    (hσ : IsPositiveLaminate B σ) (hρ : IsPiecewiseReg B ρ)
    (hP : IsCellP B σ P P') (hS : IsCellS B σ (fun y ↦ c * ρ y) P S S') (y : ℝ) :
    S' y = c * (σ y)⁻¹ *
      (rhoAntideriv ρ y - sigma0 σ * unitMean (fun z ↦ rhoAntideriv ρ z * (σ z)⁻¹)) -
      c * (gamma0 ρ / sigma0 σ) * P y := by
  have hP0 := isCellP_iff.mp hP
  have hDc1 := rhoAntideriv_c1 hρ
  have hdiff_c1 : IsPiecewiseC1Periodic B
      (fun z ↦ (σ z * S' z + gamma0 (fun w ↦ c * ρ w) / sigma0 σ * (σ z * P z)) -
        c * rhoAntideriv ρ z)
      (fun z ↦ (c * ρ z - gamma0 (fun w ↦ c * ρ w)) - c * (ρ z - gamma0 ρ)) :=
    (isCellS_iff.mp hS).flux_c1.sub (hDc1.const_mul c)
  have hFc := flux_eq_const_of_deriv_eq_zero hdiff_c1 fun z _ _ ↦ by
    rw [← gamma0Adv_eq_gamma0, gamma0Adv_def]; ring
  set C : ℝ := (σ 0 * S' 0 + gamma0 (fun w ↦ c * ρ w) / sigma0 σ * (σ 0 * P 0)) -
    c * rhoAntideriv ρ 0
  have hS'_eq : ∀ z : ℝ, S' z =
      (c * rhoAntideriv ρ z + C) * (σ z)⁻¹ - c * (gamma0 ρ / sigma0 σ) * P z := fun z ↦ by
    have hne : σ z ≠ 0 := IsPositiveLaminate.ne_zero hσ z
    have hz : (σ z * S' z + gamma0 (fun w ↦ c * ρ w) / sigma0 σ * (σ z * P z)) -
        c * rhoAntideriv ρ z = C := hFc z
    rw [← gamma0Adv_eq_gamma0, gamma0Adv_def] at hz
    calc S' z = (σ z * S' z) * (σ z)⁻¹ := by field_simp
      _ = ((c * rhoAntideriv ρ z + C) - c * gamma0 ρ / sigma0 σ * (σ z * P z)) * (σ z)⁻¹ := by
          congr 1; linarith
      _ = (c * rhoAntideriv ρ z + C) * (σ z)⁻¹ - c * (gamma0 ρ / sigma0 σ) * P z := by
          field_simp
  have hinv := IsPositiveLaminate.inv_reg hσ
  have hDreg := hDc1.toIsPiecewiseReg
  have hPreg := hP0.c1.toIsPiecewiseReg
  have hmean0 : unitMean S' = 0 := unitMean_deriv_eq_zero (isCellS_iff.mp hS).c1
  have hC : C = -c * sigma0 σ * unitMean (fun z ↦ rhoAntideriv ρ z * (σ z)⁻¹) := by
    have hi1 := ((hDreg.mul hinv).const_mul c).intervalIntegrable
    have hi2 := (hinv.const_mul C).intervalIntegrable
    have hmean_eq : unitMean S' =
        c * unitMean (fun z ↦ rhoAntideriv ρ z * (σ z)⁻¹) +
        C * unitMean (fun z ↦ (σ z)⁻¹) -
        (c * (gamma0 ρ / sigma0 σ)) * unitMean P := by
      rw [show S' = fun z ↦ c * (rhoAntideriv ρ z * (σ z)⁻¹) +
          C * (σ z)⁻¹ - (c * (gamma0 ρ / sigma0 σ)) * P z by
          ext z; rw [hS'_eq z]; ring,
        unitMean_sub (hi1.add hi2) (hPreg.const_mul _).intervalIntegrable,
        unitMean_add hi1 hi2, unitMean_smul, unitMean_smul, unitMean_smul]
    rw [hmean0, hP0.mean_zero, mul_zero, sub_zero] at hmean_eq
    have hpos : unitMean (fun z ↦ (σ z)⁻¹) ≠ 0 := (IsPositiveLaminate.inv_unitMean_pos hσ).ne'
    have hmul : C * unitMean (fun z ↦ (σ z)⁻¹) =
        -(c * unitMean (fun z ↦ rhoAntideriv ρ z * (σ z)⁻¹)) := by linarith
    rw [sigma0_def, ← mul_inv_cancel_right₀ hpos C, hmul]; ring
  rw [hS'_eq y, hC]; ring

end ExplicitCorrectorDerivs

end Papers.arxiv_2407_08456
