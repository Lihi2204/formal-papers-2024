module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Menahem Krief, "Piston driven shock waves
   in non-homogeneous planar media", arXiv:2401.05150 (v1), https://arxiv.org/abs/2401.05150,
   DOI: https://doi.org/10.1063/5.0145896. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05150.JumpConditions

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Similarity Shooting, Near-Piston Asymptotics, Trivial Solution, and Sonic Locus

Formalizes Section 5 of Menahem Krief, *Piston driven shock waves in non-homogeneous planar
media* (`arXiv:2401.05150v1`): the shooting root condition for the shock similarity coordinate
$\xi_s$, the near-piston asymptotic specific-volume exponent $q(\omega, \tau)$ and density
regime classification, the exact closed-form constant solution for $\tau = \omega = 0$, and the
sonic-determinant ($\Delta = 0$) analysis together with the corrected power-law exponent $l$.

## Main declarations

- `shootingFunc`, `shootingFunc_eq_zero_iff`
- `asympVolPow`, `asympVolPow_eq`, `finiteDensityOmega`, `asympVolPow_eq_zero_iff`,
  `asympVolPow_pos_iff`, `asympVolPow_neg_iff`,
  `tendsto_xi_mul_deriv_div_self_eq_asympVolPow`, `asympPowerVol`, `asympPowerVol_hasDerivAt`,
  `asympPowerVol_ode`, `tendsto_inv_asympPowerVol_atTop_of_pos`,
  `tendsto_inv_asympPowerVol_zero_of_neg`
- `trivialShockSimVar`, `trivialSimVol`, `trivialSimVel`, `trivialSimPress`,
  `odeDet1_zero_zero`, `odeDet2_zero_zero`, `odeDet3_zero_zero`,
  `trivialSolution_satisfies_simODE`, `trivialSolution_satisfies_dimlessRH`,
  `trivialSolution_unique`
- `sonicPressRel`, `odeDet_eq_zero_iff_sonicPressRel`, `odeDet_tendsto_neg_at_piston`,
  `sonicPowerExp`, `paperSonicPowerExp`, `sonicPowerExp_satisfies_energySimODE_iff`,
  `paperSonicPowerExp_erratum_counterexample`

## Source correspondence

- `manuscript_tex.tex` (`arXiv:2401.05150v1`, Section 5):
  - Shooting condition (`fig:fxsi_s`, $F(\xi_s) = P_{\xi_s}(0) - 1$): `shootingFunc`,
    `shootingFunc_eq_zero_iff`.
  - Eqs. (55)–(58): `asympVolPow`, `asympVolPow_eq`,
    `finiteDensityOmega`, `asympVolPow_eq_zero_iff`, `asympVolPow_pos_iff`,
    `asympVolPow_neg_iff`, `tendsto_xi_mul_deriv_div_self_eq_asympVolPow`, `asympPowerVol`,
    `asympPowerVol_ode`, `tendsto_inv_asympPowerVol_atTop_of_pos`,
    `tendsto_inv_asympPowerVol_zero_of_neg`.
  - Eqs. (59)–(62) (trivial solution for $\tau = \omega = 0$): `trivialShockSimVar`,
    `trivialSimVol`, `trivialSimVel`, `trivialSimPress`, `trivialSolution_satisfies_simODE`,
    `trivialSolution_satisfies_dimlessRH`, `trivialSolution_unique`.
  - Sonic singularity $\Delta(V, P) = 0$ (Eq. 63): `sonicPressRel`,
    `odeDet_eq_zero_iff_sonicPressRel`, `odeDet_tendsto_neg_at_piston`, `sonicPowerExp`,
    `sonicPowerExp_satisfies_energySimODE_iff`.

## Formalization Notes

- Section 5, line 583 of `manuscript_tex.tex` (`arXiv:2401.05150v1`): the sonic-locus power-law
  exponent is printed as $l_{\mathrm{paper}} = \frac{1}{r}(2 + \tau/a) +
  (1 + 1/r)\frac{\omega}{1-\omega}$, whereas substituting $P(\xi) = \frac{a^2 \xi^2 V(\xi)}{1+r}$
  into Eq. (21) yields $l = \frac{1}{r+2}\left(\frac{\tau}{a} - 2 +
  (r+1)\frac{\omega}{1-\omega}\right)$. Formalized in `sonicPowerExp_satisfies_energySimODE_iff`
  and `paperSonicPowerExp_erratum_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2401_05150

open Filter Topology

section ShootingRootCondition

/-- Shooting residual function $F(\xi_s) = P_{\xi_s}(0) - 1$ used to determine the shock
similarity coordinate $\xi_s$ from the piston boundary condition $P(0) = 1$. -/
def shootingFunc (P0 : ℝ → ℝ) (ξs : ℝ) : ℝ := P0 ξs - 1

/-- Definitional unfolding of `shootingFunc`. -/
theorem shootingFunc_def (P0 : ℝ → ℝ) (ξs : ℝ) : shootingFunc P0 ξs = P0 ξs - 1 := rfl

/-- Pointwise evaluation of `shootingFunc`. -/
@[simp, grind =]
theorem shootingFunc_apply (P0 : ℝ → ℝ) (ξs : ℝ) : shootingFunc P0 ξs = P0 ξs - 1 := rfl

/-- Root characterization: $F(\xi_s) = 0$ if and only if the piston boundary condition
$P_{\xi_s}(0) = 1$ holds. -/
theorem shootingFunc_eq_zero_iff (P0 : ℝ → ℝ) (ξs : ℝ) :
    shootingFunc P0 ξs = 0 ↔ P0 ξs = 1 :=
  sub_eq_zero

end ShootingRootCondition

section NearPistonAsymptotics

/-- Near-piston specific-volume asymptotic exponent
$q(\omega, \tau) = \frac{c_3}{b} =
\frac{\tau(2-\omega)}{(r+1)(2+\tau)(1-\omega)} + \frac{\omega}{1-\omega}$ (Eq. 57). -/
noncomputable def asympVolPow (r ω τ : ℝ) : ℝ := odeCoeffC3 r ω τ / odeCoeffB r ω τ

/-- Definitional unfolding of `asympVolPow`. -/
theorem asympVolPow_def (r ω τ : ℝ) :
    asympVolPow r ω τ = odeCoeffC3 r ω τ / odeCoeffB r ω τ := rfl

/-- Pointwise evaluation of `asympVolPow`. -/
@[simp, grind =]
theorem asympVolPow_apply (r ω τ : ℝ) :
    asympVolPow r ω τ = odeCoeffC3 r ω τ / odeCoeffB r ω τ := rfl

/-- Closed-form algebraic expression Eq. (57):
$q(\omega, \tau) = \frac{\tau(2-\omega)}{(r+1)(2+\tau)(1-\omega)} + \frac{\omega}{1-\omega}$
for $r + 1 \ne 0$, $2 + \tau \ne 0$, $1 - \omega \ne 0$, and $2 - \omega \ne 0$. -/
theorem asympVolPow_eq {r ω τ : ℝ} (hr1 : r + 1 ≠ 0) (h2τ : 2 + τ ≠ 0) (h1ω : 1 - ω ≠ 0)
    (h2ω : 2 - ω ≠ 0) :
    asympVolPow r ω τ =
      τ * (2 - ω) / ((r + 1) * (2 + τ) * (1 - ω)) + ω / (1 - ω) := by
  have h1r : 1 + r ≠ 0 := by rw [add_comm]; exact hr1
  rw [asympVolPow_apply, odeCoeffC3_apply, odeCoeffB_apply, odeCoeffA_apply]
  field_simp [hr1, h1r, h2τ, h1ω, h2ω]
  ring

/-- Critical density exponent $\omega(\tau) = \frac{2\tau}{\tau - (r+1)(2+\tau)}$ where
$q(\omega, \tau) = 0$, corresponding to finite density at the piston (Eq. 58). -/
noncomputable def finiteDensityOmega (r τ : ℝ) : ℝ :=
  2 * τ / (τ - (r + 1) * (2 + τ))

/-- Definitional unfolding of `finiteDensityOmega`. -/
theorem finiteDensityOmega_def (r τ : ℝ) :
    finiteDensityOmega r τ = 2 * τ / (τ - (r + 1) * (2 + τ)) := rfl

/-- Pointwise evaluation of `finiteDensityOmega`. -/
@[simp, grind =]
theorem finiteDensityOmega_apply (r τ : ℝ) :
    finiteDensityOmega r τ = 2 * τ / (τ - (r + 1) * (2 + τ)) := rfl

private lemma asympVolPow_factored {r ω τ : ℝ} (hr : 0 < r) (hω : ω < 1) (hτ : -2 < τ) :
    asympVolPow r ω τ =
      (2 * τ + ω * ((r + 1) * (2 + τ) - τ)) / ((r + 1) * (2 + τ) * (1 - ω)) := by
  have hr1 : r + 1 ≠ 0 := by linarith
  have h2τ : 2 + τ ≠ 0 := by linarith
  have h1ω : 1 - ω ≠ 0 := by linarith
  have h2ω : 2 - ω ≠ 0 := by linarith
  rw [asympVolPow_eq hr1 h2τ h1ω h2ω]
  field_simp [hr1, h2τ, h1ω]
  ring

/-- Exact characterization of the zero-exponent locus $q(\omega, \tau) = 0$ (Eq. 58):
for $r > 0$, $\omega < 1$, and $\tau > -2$, $q(\omega, \tau) = 0$ if and only if
$\omega = \frac{2\tau}{\tau - (r+1)(2+\tau)}$. -/
theorem asympVolPow_eq_zero_iff {r ω τ : ℝ} (hr : 0 < r) (hω : ω < 1) (hτ : -2 < τ) :
    asympVolPow r ω τ = 0 ↔ ω = finiteDensityOmega r τ := by
  have hpos_den : 0 < (r + 1) * (2 + τ) * (1 - ω) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hneg : τ - (r + 1) * (2 + τ) < 0 := by nlinarith
  rw [asympVolPow_factored hr hω hτ, finiteDensityOmega_apply, div_eq_zero_iff,
    or_iff_left hpos_den.ne']
  constructor
  · intro h
    rw [eq_div_iff hneg.ne]
    linarith
  · intro h
    rw [h]
    field_simp [hneg.ne]
    ring

/-- Diverging near-piston density regime: for $r > 0$, $\omega < 1$, and $\tau > -2$,
$q(\omega, \tau) > 0$ if and only if $\omega > \frac{2\tau}{\tau - (r+1)(2+\tau)}$. -/
theorem asympVolPow_pos_iff {r ω τ : ℝ} (hr : 0 < r) (hω : ω < 1) (hτ : -2 < τ) :
    0 < asympVolPow r ω τ ↔ finiteDensityOmega r τ < ω := by
  have hpos_den : 0 < (r + 1) * (2 + τ) * (1 - ω) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hneg : τ - (r + 1) * (2 + τ) < 0 := by nlinarith
  rw [asympVolPow_factored hr hω hτ, finiteDensityOmega_apply, div_pos_iff_of_pos_right hpos_den,
    div_lt_iff_of_neg hneg]
  constructor <;> intro h <;> linarith

/-- Vanishing near-piston density regime: for $r > 0$, $\omega < 1$, and $\tau > -2$,
$q(\omega, \tau) < 0$ if and only if $\omega < \frac{2\tau}{\tau - (r+1)(2+\tau)}$. -/
theorem asympVolPow_neg_iff {r ω τ : ℝ} (hr : 0 < r) (hω : ω < 1) (hτ : -2 < τ) :
    asympVolPow r ω τ < 0 ↔ ω < finiteDensityOmega r τ := by
  have hpos_den : 0 < (r + 1) * (2 + τ) * (1 - ω) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hneg : τ - (r + 1) * (2 + τ) < 0 := by nlinarith
  rw [asympVolPow_factored hr hω hτ, finiteDensityOmega_apply, div_neg_iff,
    or_iff_right (not_and_of_not_right _ (not_lt.mpr hpos_den.le)), and_iff_left hpos_den,
    lt_div_iff_of_neg hneg]
  constructor <;> intro h <;> linarith

/-- Near-piston asymptotic ODE relation: along any solution $(V, U, P)$ of the canonical
similarity ODE satisfying $V(\xi) \ne 0$ near $0^+$, $\xi V(\xi) \to 0$, $U(\xi) \to U_0$,
and $P(\xi) \to P_0 \ne 0$ as $\xi \to 0^+$, the logarithmic derivative satisfies
$\lim_{\xi \to 0^+} \frac{\xi V'(\xi)}{V(\xi)} = q(\omega, \tau)$ (Eqs. 55–57). -/
theorem tendsto_xi_mul_deriv_div_self_eq_asympVolPow {r ω τ U₀ P₀ : ℝ}
    {V U P : ℝ → ℝ} (hr : 0 < r) (hω : ω < 1) (hτ : -2 < τ) (hP₀ : P₀ ≠ 0)
    (hV_ne : ∀ᶠ ξ in 𝓝[>] 0, V ξ ≠ 0)
    (hξV : Tendsto (fun ξ ↦ ξ * V ξ) (𝓝[>] 0) (𝓝 0))
    (hU : Tendsto U (𝓝[>] 0) (𝓝 U₀))
    (hP : Tendsto P (𝓝[>] 0) (𝓝 P₀))
    (hode : ∀ᶠ ξ in 𝓝[>] 0,
      SatisfiesCanonicalSimODE r ω τ ξ (V ξ) (U ξ) (P ξ) (deriv V ξ) (deriv U ξ) (deriv P ξ)) :
    Tendsto (fun ξ ↦ ξ * deriv V ξ / V ξ) (𝓝[>] 0) (𝓝 (asympVolPow r ω τ)) := by
  set a := odeCoeffA ω τ
  set b := odeCoeffB r ω τ
  set c1 := odeCoeffC1 ω τ
  set c2 := odeCoeffC2 ω τ
  set c3 := odeCoeffC3 r ω τ
  have hb_pos : 0 < b := odeCoeffB_pos hr hω hτ
  have hid : Tendsto (fun ξ : ℝ ↦ ξ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hξ2V : Tendsto (fun ξ ↦ ξ ^ 2 * V ξ) (𝓝[>] 0) (𝓝 0) := by
    have hmul : (fun ξ ↦ ξ ^ 2 * V ξ) = fun ξ ↦ ξ * (ξ * V ξ) := by
      ext ξ; ring
    rw [hmul]
    simpa using hid.mul hξV
  have hξU : Tendsto (fun ξ ↦ ξ * U ξ) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul hU
  have hnum : Tendsto (fun ξ ↦ -(c1 * a ^ 2 * (ξ ^ 2 * V ξ) + c2 * a * (ξ * U ξ) + c3 * P ξ))
      (𝓝[>] 0) (𝓝 (-(c3 * P₀))) := by
    have h1 : Tendsto (fun ξ ↦ c1 * a ^ 2 * (ξ ^ 2 * V ξ)) (𝓝[>] 0) (𝓝 (c1 * a ^ 2 * 0)) :=
      tendsto_const_nhds.mul hξ2V
    have h2 : Tendsto (fun ξ ↦ c2 * a * (ξ * U ξ)) (𝓝[>] 0) (𝓝 (c2 * a * 0)) :=
      tendsto_const_nhds.mul hξU
    have h3 : Tendsto (fun ξ ↦ c3 * P ξ) (𝓝[>] 0) (𝓝 (c3 * P₀)) :=
      tendsto_const_nhds.mul hP
    simpa using ((h1.add h2).add h3).neg
  have hden : Tendsto (fun ξ ↦ a ^ 3 * (ξ ^ 2 * V ξ) - b * P ξ) (𝓝[>] 0) (𝓝 (-(b * P₀))) := by
    have h1 : Tendsto (fun ξ ↦ a ^ 3 * (ξ ^ 2 * V ξ)) (𝓝[>] 0) (𝓝 (a ^ 3 * 0)) :=
      tendsto_const_nhds.mul hξ2V
    have h2 : Tendsto (fun ξ ↦ b * P ξ) (𝓝[>] 0) (𝓝 (b * P₀)) :=
      tendsto_const_nhds.mul hP
    simpa using h1.sub h2
  have hden_ne : -(b * P₀) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hb_pos.ne' hP₀)
  have hratio : Tendsto
      (fun ξ ↦ -(c1 * a ^ 2 * (ξ ^ 2 * V ξ) + c2 * a * (ξ * U ξ) + c3 * P ξ) /
        (a ^ 3 * (ξ ^ 2 * V ξ) - b * P ξ))
      (𝓝[>] 0) (𝓝 (-(c3 * P₀) / -(b * P₀))) :=
    hnum.div hden hden_ne
  have hlim_eq : -(c3 * P₀) / -(b * P₀) = asympVolPow r ω τ := by
    rw [asympVolPow_apply]
    change -(c3 * P₀) / -(b * P₀) = c3 / b
    field_simp [hb_pos.ne', hP₀]
  rw [hlim_eq] at hratio
  refine hratio.congr' ?_
  have hξ_pos : ∀ᶠ ξ : ℝ in 𝓝[>] 0, 0 < ξ := eventually_mem_nhdsWithin
  filter_upwards [hξ_pos, hV_ne, hode] with ξ hξ hVξ hcan
  have hV' : deriv V ξ = odeDet1 r ω τ ξ (V ξ) (U ξ) (P ξ) / odeDet r ω τ ξ (V ξ) (P ξ) := hcan.1
  rw [hV', odeDet1_apply, odeDet_apply]
  change -(c1 * a ^ 2 * (ξ ^ 2 * V ξ) + c2 * a * (ξ * U ξ) + c3 * P ξ) /
      (a ^ 3 * (ξ ^ 2 * V ξ) - b * P ξ) =
    ξ * (-V ξ * (c1 * a ^ 2 * ξ * V ξ + c2 * a * U ξ + (c3 / ξ) * P ξ) /
      (a ^ 3 * ξ ^ 2 * V ξ - b * P ξ)) / V ξ
  field_simp [hξ.ne', hVξ]

/-- Near-piston power-law specific volume profile $V(\xi) = A \xi^q$ (Eq. 56). -/
noncomputable def asympPowerVol (A q ξ : ℝ) : ℝ := A * ξ ^ q

/-- Definitional unfolding of `asympPowerVol`. -/
theorem asympPowerVol_def (A q ξ : ℝ) : asympPowerVol A q ξ = A * ξ ^ q := rfl

/-- Pointwise evaluation of `asympPowerVol`. -/
@[simp, grind =]
theorem asympPowerVol_apply (A q ξ : ℝ) : asympPowerVol A q ξ = A * ξ ^ q := rfl

/-- Derivative of `asympPowerVol` at $\xi > 0$. -/
theorem asympPowerVol_hasDerivAt (A q : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (asympPowerVol A q) (q * asympPowerVol A q ξ / ξ) ξ := by
  have hrp : HasDerivAt (fun x : ℝ ↦ x ^ q) (q * ξ ^ (q - 1)) ξ :=
    Real.hasDerivAt_rpow_const (Or.inl hξ.ne')
  have hmul : HasDerivAt (fun x : ℝ ↦ A * x ^ q) (A * (q * ξ ^ (q - 1))) ξ := hrp.const_mul A
  have hderiv : A * (q * ξ ^ (q - 1)) = q * asympPowerVol A q ξ / ξ := by
    rw [asympPowerVol_apply, Real.rpow_sub_one hξ.ne']
    ring
  rw [← hderiv]
  exact hmul

/-- The power-law function $V(\xi) = A \xi^q$ satisfies the asymptotic ODE
$V'(\xi) = q V(\xi) / \xi$ (Eq. 56) for $\xi > 0$. -/
theorem asympPowerVol_ode (A q : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    deriv (asympPowerVol A q) ξ = q * asympPowerVol A q ξ / ξ :=
  (asympPowerVol_hasDerivAt A q hξ).deriv

/-- When $q > 0$ and $A > 0$, the asymptotic specific volume $V(\xi) = A \xi^q$ vanishes as
$\xi \to 0^+$, so the near-piston density $\rho(\xi) = 1 / V(\xi)$ diverges to $+\infty$. -/
theorem tendsto_inv_asympPowerVol_atTop_of_pos {A q : ℝ} (hA : 0 < A) (hq : 0 < q) :
    Tendsto (fun ξ ↦ (asympPowerVol A q ξ)⁻¹) (𝓝[>] 0) atTop := by
  have hV_zero : Tendsto (asympPowerVol A q) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hpow : Tendsto (fun ξ : ℝ ↦ ξ ^ q) (𝓝[>] 0) (𝓝 (0 ^ q)) :=
        (Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).continuousWithinAt
      rw [Real.zero_rpow hq.ne'] at hpow
      have hfn : asympPowerVol A q = fun ξ ↦ A * ξ ^ q := rfl
      rw [hfn]
      simpa using (tendsto_const_nhds (x := A)).mul hpow
    · filter_upwards [eventually_mem_nhdsWithin] with ξ (hξ : 0 < ξ)
      exact mul_pos hA (Real.rpow_pos_of_pos hξ q)
  exact tendsto_inv_nhdsGT_zero.comp hV_zero

/-- When $q < 0$, the reciprocal of $V(\xi) = A \xi^q$ satisfies
$\lim_{\xi \to 0^+} (A \xi^q)^{-1} = 0$, so for $A > 0$ the near-piston density
$\rho(\xi) = 1 / V(\xi)$ vanishes. -/
theorem tendsto_inv_asympPowerVol_zero_of_neg (A : ℝ) {q : ℝ} (hq : q < 0) :
    Tendsto (fun ξ ↦ (asympPowerVol A q ξ)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun ξ : ℝ ↦ A⁻¹ * ξ ^ (-q)) (𝓝[>] 0) (𝓝 (A⁻¹ * 0 ^ (-q))) :=
    tendsto_const_nhds.mul
      (Real.continuousAt_rpow_const 0 (-q) (Or.inr (neg_pos.mpr hq).le)).continuousWithinAt
  rw [Real.zero_rpow (neg_pos.mpr hq).ne', mul_zero] at hpow
  refine hpow.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with ξ (hξ : 0 < ξ)
  rw [asympPowerVol_apply, mul_inv, Real.rpow_neg hξ.le]

end NearPistonAsymptotics

section TrivialUniformConstantCase

/-- Trivial shock similarity coordinate $\xi_s = \sqrt{\frac{r+2}{2}}$ for
$\tau = \omega = 0$ (Eq. 59). -/
noncomputable def trivialShockSimVar (r : ℝ) : ℝ := Real.sqrt ((r + 2) / 2)

/-- Definitional unfolding of `trivialShockSimVar`. -/
theorem trivialShockSimVar_def (r : ℝ) :
    trivialShockSimVar r = Real.sqrt ((r + 2) / 2) := rfl

/-- Pointwise evaluation of `trivialShockSimVar`. -/
@[simp, grind =]
theorem trivialShockSimVar_apply (r : ℝ) :
    trivialShockSimVar r = Real.sqrt ((r + 2) / 2) := rfl

/-- Trivial constant specific volume profile $V \equiv \frac{r}{r+2}$ for
$\tau = \omega = 0$ (Eq. 60). -/
noncomputable def trivialSimVol (r : ℝ) : ℝ := r / (r + 2)

/-- Definitional unfolding of `trivialSimVol`. -/
theorem trivialSimVol_def (r : ℝ) : trivialSimVol r = r / (r + 2) := rfl

/-- Pointwise evaluation of `trivialSimVol`. -/
@[simp, grind =]
theorem trivialSimVol_apply (r : ℝ) : trivialSimVol r = r / (r + 2) := rfl

/-- Trivial constant velocity profile $U \equiv \sqrt{\frac{2}{r+2}}$ for
$\tau = \omega = 0$ (Eq. 61). -/
noncomputable def trivialSimVel (r : ℝ) : ℝ := Real.sqrt (2 / (r + 2))

/-- Definitional unfolding of `trivialSimVel`. -/
theorem trivialSimVel_def (r : ℝ) : trivialSimVel r = Real.sqrt (2 / (r + 2)) := rfl

/-- Pointwise evaluation of `trivialSimVel`. -/
@[simp, grind =]
theorem trivialSimVel_apply (r : ℝ) : trivialSimVel r = Real.sqrt (2 / (r + 2)) := rfl

/-- Trivial constant pressure profile $P \equiv 1$ for $\tau = \omega = 0$ (Eq. 62). -/
def trivialSimPress : ℝ := 1

/-- Definitional unfolding of `trivialSimPress`. -/
theorem trivialSimPress_def : trivialSimPress = 1 := rfl

/-- Pointwise evaluation of `trivialSimPress`. -/
@[simp, grind =]
theorem trivialSimPress_apply : trivialSimPress = 1 := rfl

/-- All three Cramer numerators $\Delta_1, \Delta_2, \Delta_3$ vanish identically when
$\tau = \omega = 0$. -/
theorem odeDet_numerators_zero_zero (r ξ V U P : ℝ) :
    odeDet1 r 0 0 ξ V U P = 0 ∧ odeDet2 r 0 0 ξ V U P = 0 ∧ odeDet3 r 0 0 ξ V U P = 0 := by
  simp [odeDet1_apply, odeDet2_apply, odeDet3_apply, odeCoeffC1_apply, odeCoeffC2_apply,
    odeCoeffC3_apply]

/-- The constant profiles `trivialSimVol`, `trivialSimVel`, `trivialSimPress` satisfy the
coupled similarity ODE system (Eqs. 19–21) for $\tau = \omega = 0$. -/
theorem trivialSolution_satisfies_simODE (r ξ : ℝ) :
    SatisfiesMassSimODE 0 0 ξ (trivialSimVol r) 0 0 ∧
      SatisfiesMomentumSimODE 0 0 ξ (trivialSimVel r) 0 0 ∧
      SatisfiesEnergySimODE r 0 0 ξ (trivialSimVol r) 0 trivialSimPress 0 := by
  rw [satisfiesMassSimODE_def, satisfiesMomentumSimODE_def, satisfiesEnergySimODE_def]
  ring_nf
  exact ⟨trivial, trivial, trivial⟩

/-- The trivial constant profiles satisfy both the piston boundary condition $P(0) = 1$ and the
dimensionless Rankine–Hugoniot jump conditions `SatisfiesDimlessRH` at
$\xi_s = \sqrt{(r+2)/2}$ for $r > 0$. -/
theorem trivialSolution_satisfies_dimlessRH {r : ℝ} (hr : 0 < r) :
    SatisfiesDimlessRH r 0 0 (trivialShockSimVar r) (trivialSimVol r) (trivialSimVel r)
      trivialSimPress := by
  have hr2 : 0 < r + 2 := by linarith
  have hξs : 0 < trivialShockSimVar r := Real.sqrt_pos.mpr (div_pos hr2 two_pos)
  refine ((satisfiesDimlessRH_iff_closedForm hr (by norm_num) (by norm_num) hξs).mpr ?_).1
  refine ⟨?_, ?_, ?_⟩
  · rw [shockSimVol_zero_omega, trivialSimVol_apply]
  · rw [shockSimVel_zero_omega hr.ne', trivialShockSimVar_apply, trivialSimVel_apply]
    have hsq : Real.sqrt (2 / (r + 2)) = (2 / (r + 2)) * Real.sqrt ((r + 2) / 2) := by
      calc Real.sqrt (2 / (r + 2))
          = Real.sqrt ((2 / (r + 2)) ^ 2 * ((r + 2) / 2)) := by
              congr 1; field_simp [hr2.ne']
        _ = Real.sqrt ((2 / (r + 2)) ^ 2) * Real.sqrt ((r + 2) / 2) :=
              Real.sqrt_mul (sq_nonneg _) _
        _ = (2 / (r + 2)) * Real.sqrt ((r + 2) / 2) := by
              rw [Real.sqrt_sq (div_pos two_pos hr2).le]
    rw [hsq]; ring
  · rw [shockSimPress_zero_omega hr.ne' hr2.ne', trivialShockSimVar_apply,
      trivialSimPress_apply, Real.sq_sqrt (div_pos hr2 two_pos).le]
    field_simp [hr2.ne']
    ring

/-- Uniqueness of the constant solution for $\tau = \omega = 0$: if $V_s, U_s, \xi_s$ with
$\xi_s > 0$ and $U_s > 0$ satisfy the dimensionless jump conditions at pressure $P_s = 1$, then
necessarily $\xi_s = \sqrt{(r+2)/2}$, $V_s = \frac{r}{r+2}$, and $U_s = \sqrt{\frac{2}{r+2}}$. -/
theorem trivialSolution_unique {r ξs Vs Us : ℝ} (hr : 0 < r) (hξs : 0 < ξs) (hUs : 0 < Us)
    (hrh : SatisfiesDimlessRH r 0 0 ξs Vs Us 1) :
    ξs = trivialShockSimVar r ∧ Vs = trivialSimVol r ∧ Us = trivialSimVel r := by
  have hr2 : 0 < r + 2 := by linarith
  have hcf := (satisfiesDimlessRH_iff_closedForm hr (by norm_num) (by norm_num) hξs).mp
    ⟨hrh, hUs.ne'⟩
  rcases hcf with ⟨hV, hU, hP⟩
  rw [shockSimPress_zero_omega hr.ne' hr2.ne'] at hP
  have hξ_sq : ξs ^ 2 = (r + 2) / 2 := by
    field_simp [hr2.ne'] at hP
    linarith
  have hξ_eq : ξs = trivialShockSimVar r := by
    rw [trivialShockSimVar_apply, ← Real.sqrt_sq hξs.le, hξ_sq]
  refine ⟨hξ_eq, ?_, ?_⟩
  · rw [hV, shockSimVol_zero_omega, trivialSimVol_apply]
  · rw [hU, shockSimVel_zero_omega hr.ne', hξ_eq, trivialShockSimVar_apply, trivialSimVel_apply]
    symm
    calc Real.sqrt (2 / (r + 2))
        = Real.sqrt ((2 / (r + 2)) ^ 2 * ((r + 2) / 2)) := by
            congr 1; field_simp [hr2.ne']
      _ = Real.sqrt ((2 / (r + 2)) ^ 2) * Real.sqrt ((r + 2) / 2) :=
            Real.sqrt_mul (sq_nonneg _) _
      _ = (2 + 0) / (r + 2) * Real.sqrt ((r + 2) / 2) := by
            rw [Real.sqrt_sq (div_pos two_pos hr2).le]; ring

end TrivialUniformConstantCase

section SonicSingularityAnalysis

/-- Sonic-locus pressure relation $P_{\mathrm{sonic}} = \frac{a^2 \xi^2 V}{1 + r}$ arising from
vanishing Cramer denominator $\Delta(V, P) = 0$ (Section 5). -/
noncomputable def sonicPressRel (r ω τ ξ V : ℝ) : ℝ :=
  odeCoeffA ω τ ^ 2 * ξ ^ 2 * V / (1 + r)

/-- Definitional unfolding of `sonicPressRel`. -/
theorem sonicPressRel_def (r ω τ ξ V : ℝ) :
    sonicPressRel r ω τ ξ V = odeCoeffA ω τ ^ 2 * ξ ^ 2 * V / (1 + r) := rfl

/-- Pointwise evaluation of `sonicPressRel`. -/
@[simp, grind =]
theorem sonicPressRel_apply (r ω τ ξ V : ℝ) :
    sonicPressRel r ω τ ξ V = odeCoeffA ω τ ^ 2 * ξ ^ 2 * V / (1 + r) := rfl

/-- For $r > 0$, $\omega < 1$, and $\tau > -2$, the Cramer determinant vanishes if and only if
$P = \frac{a^2 \xi^2 V}{1 + r}$. -/
theorem odeDet_eq_zero_iff_sonicPressRel {r ω τ ξ V P : ℝ} (hr : 0 < r) (hω : ω < 1)
    (hτ : -2 < τ) :
    odeDet r ω τ ξ V P = 0 ↔ P = sonicPressRel r ω τ ξ V := by
  have ha : odeCoeffA ω τ ≠ 0 := (odeCoeffA_pos hω hτ).ne'
  have hr1 : 1 + r ≠ 0 := by linarith
  rw [odeDet_apply, odeCoeffB_apply, sonicPressRel_apply, sub_eq_zero]
  constructor
  · intro h
    rw [eq_div_iff hr1]
    apply mul_left_cancel₀ ha
    linear_combination h.symm
  · intro h
    rw [h]
    field_simp [hr1]

/-- Along any profile satisfying $\xi^2 V(\xi) \to 0$ and $P(\xi) \to 1$ as $\xi \to 0^+$
(from the piston boundary condition $P(0) = 1$), the Cramer denominator satisfies
$\Delta(V(\xi), P(\xi)) \to -b < 0$ near the piston, preventing sonic intersection there. -/
theorem odeDet_tendsto_neg_at_piston {r ω τ : ℝ} {V P : ℝ → ℝ}
    (hr : 0 < r) (hω : ω < 1) (hτ : -2 < τ)
    (hξ2V : Tendsto (fun ξ ↦ ξ ^ 2 * V ξ) (𝓝[>] 0) (𝓝 0))
    (hP : Tendsto P (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun ξ ↦ odeDet r ω τ ξ (V ξ) (P ξ)) (𝓝[>] 0) (𝓝 (-odeCoeffB r ω τ)) ∧
      -odeCoeffB r ω τ < 0 := by
  refine ⟨?_, neg_lt_zero.mpr (odeCoeffB_pos hr hω hτ)⟩
  have h1 : Tendsto (fun ξ ↦ odeCoeffA ω τ ^ 3 * (ξ ^ 2 * V ξ)) (𝓝[>] 0)
      (𝓝 (odeCoeffA ω τ ^ 3 * 0)) := tendsto_const_nhds.mul hξ2V
  have h2 : Tendsto (fun ξ ↦ odeCoeffB r ω τ * P ξ) (𝓝[>] 0)
      (𝓝 (odeCoeffB r ω τ * 1)) := tendsto_const_nhds.mul hP
  have hfn : (fun ξ ↦ odeDet r ω τ ξ (V ξ) (P ξ)) =
      fun ξ ↦ odeCoeffA ω τ ^ 3 * (ξ ^ 2 * V ξ) - odeCoeffB r ω τ * P ξ := by
    ext ξ; simp [odeDet_apply, mul_assoc]
  rw [hfn]
  simpa using h1.sub h2

/-- Corrected power-law exponent $l = \frac{1}{r+2}\left(\frac{\tau}{a} - 2 +
(r+1)\frac{\omega}{1-\omega}\right)$ obtained by substituting the sonic-locus relation
$P(\xi) = \frac{a^2 \xi^2 V(\xi)}{1+r}$ and $V(\xi) = B \xi^l$ into the similarity energy ODE
(Eq. 21). -/
noncomputable def sonicPowerExp (r ω τ : ℝ) : ℝ :=
  (1 / (r + 2)) * (τ / odeCoeffA ω τ - 2 + (r + 1) * (ω / (1 - ω)))

/-- Definitional unfolding of `sonicPowerExp`. -/
theorem sonicPowerExp_def (r ω τ : ℝ) :
    sonicPowerExp r ω τ =
      (1 / (r + 2)) * (τ / odeCoeffA ω τ - 2 + (r + 1) * (ω / (1 - ω))) := rfl

/-- Pointwise evaluation of `sonicPowerExp`. -/
@[simp, grind =]
theorem sonicPowerExp_apply (r ω τ : ℝ) :
    sonicPowerExp r ω τ =
      (1 / (r + 2)) * (τ / odeCoeffA ω τ - 2 + (r + 1) * (ω / (1 - ω))) := rfl

/-- Printed expression for the sonic-locus power-law exponent in Section 5 (line 583) of
`arXiv:2401.05150v1`: $l_{\mathrm{paper}} = \frac{1}{r}(2 + \tau/a) +
(1 + \frac{1}{r})\frac{\omega}{1-\omega}$. -/
noncomputable def paperSonicPowerExp (r ω τ : ℝ) : ℝ :=
  (1 / r) * (2 + τ / odeCoeffA ω τ) + (1 + 1 / r) * (ω / (1 - ω))

/-- Definitional unfolding of `paperSonicPowerExp`. -/
theorem paperSonicPowerExp_def (r ω τ : ℝ) :
    paperSonicPowerExp r ω τ =
      (1 / r) * (2 + τ / odeCoeffA ω τ) + (1 + 1 / r) * (ω / (1 - ω)) := rfl

/-- Pointwise evaluation of `paperSonicPowerExp`. -/
@[simp, grind =]
theorem paperSonicPowerExp_apply (r ω τ : ℝ) :
    paperSonicPowerExp r ω τ =
      (1 / r) * (2 + τ / odeCoeffA ω τ) + (1 + 1 / r) * (ω / (1 - ω)) := rfl

/-- Exact algebraic characterization along the sonic locus: for $r > 0$, $\omega < 1$,
$\tau > -2$, $B \ne 0$, and $\xi > 0$, substituting $V(\xi) = B \xi^l$ and
$P(\xi) = \frac{a^2 \xi^2 V(\xi)}{1 + r}$ into Eq. (21) (`SatisfiesEnergySimODE`) holds if and
only if $l = \mathrm{sonicPowerExp}\, r\, \omega\, \tau$. -/
theorem sonicPowerExp_satisfies_energySimODE_iff {r ω τ B l ξ : ℝ}
    (hr : 0 < r) (hω : ω < 1) (hτ : -2 < τ) (hB : B ≠ 0) (hξ : 0 < ξ) :
    SatisfiesEnergySimODE r ω τ ξ (asympPowerVol B l ξ) (deriv (asympPowerVol B l) ξ)
        (sonicPressRel r ω τ ξ (asympPowerVol B l ξ))
        (deriv (fun s ↦ sonicPressRel r ω τ s (asympPowerVol B l s)) ξ) ↔
      l = sonicPowerExp r ω τ := by
  have ha_pos : 0 < odeCoeffA ω τ := odeCoeffA_pos hω hτ
  have h1ω : 1 - ω ≠ 0 := by linarith
  have h2ω : 2 - ω ≠ 0 := by linarith
  have h2τ : 2 + τ ≠ 0 := by linarith
  have hr1 : 1 + r ≠ 0 := by linarith
  have hr2 : r + 2 ≠ 0 := by linarith
  have hV_deriv : deriv (asympPowerVol B l) ξ = l * asympPowerVol B l ξ / ξ :=
    asympPowerVol_ode B l hξ
  have hP_deriv : deriv (fun s ↦ sonicPressRel r ω τ s (asympPowerVol B l s)) ξ =
      (l + 2) * sonicPressRel r ω τ ξ (asympPowerVol B l ξ) / ξ := by
    have hV_ha := asympPowerVol_hasDerivAt B l hξ
    have hsq : HasDerivAt (fun s : ℝ ↦ s * s) (1 * ξ + ξ * 1) ξ :=
      (hasDerivAt_id' ξ).mul (hasDerivAt_id' ξ)
    have hmul :
        HasDerivAt (fun s : ℝ ↦ (odeCoeffA ω τ ^ 2 / (1 + r)) * ((s * s) * asympPowerVol B l s))
          ((odeCoeffA ω τ ^ 2 / (1 + r)) *
            ((1 * ξ + ξ * 1) * asympPowerVol B l ξ + (ξ * ξ) * (l * asympPowerVol B l ξ / ξ))) ξ :=
      (hsq.mul hV_ha).const_mul _
    have hfn : (fun s ↦ sonicPressRel r ω τ s (asympPowerVol B l s)) =
        fun s ↦ (odeCoeffA ω τ ^ 2 / (1 + r)) * ((s * s) * asympPowerVol B l s) := by
      ext s; simp [sonicPressRel_apply]; ring
    rw [hfn, hmul.deriv, sonicPressRel_apply]
    field_simp [hr1, hξ.ne']
    ring
  rw [hV_deriv, hP_deriv, sonicPressRel_apply, satisfiesEnergySimODE_def]
  set V := asympPowerVol B l ξ
  have hV_ne : V ≠ 0 := mul_ne_zero hB (Real.rpow_pos_of_pos hξ l).ne'
  have hfac : ((2 + τ) * (ω - 1) / (2 - ω)) * (ξ / r) * V *
        ((l + 2) * (odeCoeffA ω τ ^ 2 * ξ ^ 2 * V / (1 + r)) / ξ) +
      (τ / r) * (odeCoeffA ω τ ^ 2 * ξ ^ 2 * V / (1 + r)) * V +
      (1 + 1 / r) * ((2 + τ) / (2 - ω)) * (odeCoeffA ω τ ^ 2 * ξ ^ 2 * V / (1 + r)) *
        ((ω - 1) * ξ * (l * V / ξ) + ω * V) =
      ((odeCoeffA ω τ ^ 3 * ξ ^ 2 * V ^ 2 * (r + 2)) / (r * (1 + r))) *
        (sonicPowerExp r ω τ - l) := by
    rw [sonicPowerExp_apply, odeCoeffA_apply]
    field_simp [hr.ne', hr1, hr2, h1ω, h2ω, h2τ, hξ.ne']
    ring
  rw [hfac, mul_eq_zero]
  have hpre_ne : (odeCoeffA ω τ ^ 3 * ξ ^ 2 * V ^ 2 * (r + 2)) / (r * (1 + r)) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 ha_pos.ne')
      (pow_ne_zero 2 hξ.ne')) (pow_ne_zero 2 hV_ne)) hr2) (mul_ne_zero hr.ne' hr1)
  rw [or_iff_right hpre_ne, sub_eq_zero]
  exact eq_comm

/-- Counterexample showing that the exponent `paperSonicPowerExp` printed in Section 5 (line 583)
does not satisfy Eq. (21) along the sonic locus under the standing parameter assumptions
($r = 1$, $\omega = 0$, $\tau = 0$, $B = 1$, $\xi = 1$). -/
theorem paperSonicPowerExp_erratum_counterexample :
    ∃ r ω τ B ξ : ℝ, IsAdmissibleMedium r ω τ 1 1 ∧ B ≠ 0 ∧ 0 < ξ ∧
      ¬ SatisfiesEnergySimODE r ω τ ξ (asympPowerVol B (paperSonicPowerExp r ω τ) ξ)
        (deriv (asympPowerVol B (paperSonicPowerExp r ω τ)) ξ)
        (sonicPressRel r ω τ ξ (asympPowerVol B (paperSonicPowerExp r ω τ) ξ))
        (deriv
          (fun s ↦ sonicPressRel r ω τ s (asympPowerVol B (paperSonicPowerExp r ω τ) s)) ξ) := by
  refine ⟨1, 0, 0, 1, 1, by norm_num [isAdmissibleMedium_def], one_ne_zero, one_pos, ?_⟩
  rw [sonicPowerExp_satisfies_energySimODE_iff one_pos zero_lt_one (by norm_num)
    one_ne_zero one_pos]
  norm_num [paperSonicPowerExp_apply, sonicPowerExp_apply, odeCoeffA_apply]

end SonicSingularityAnalysis

end Papers.arxiv_2401_05150
