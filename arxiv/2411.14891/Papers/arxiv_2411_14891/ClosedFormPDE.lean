module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitay Derei, Shmuel Balberg, Shay I.
   Heizler, Elad Steinberg, Ryan G. McClarren, Menahem Krief, "The non-equilibrium Marshak wave
   problem in non-homogeneous media", arXiv:2411.14891 (v1), https://arxiv.org/abs/2411.14891v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14891.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Closed-Form PDE Equivalence, Finite-Mass Condition, and Erratum 1

Formalizes Section 2 (Eqs. `(1)`–`(16)`) and the Erratum 1 disproof/repair for
`manuscript.tex` (`arXiv:2411.14891v1`) under standard Lean axioms.

## Main declarations

- Closed-form substitutions: `tempOfEnergy_pow_four`, `tempOfEnergy_rpow`,
  `totalOpacity_eq_closed`, `diffusionCoeff_eq_closed`, `c_mul_absOpacity_eq_closed`,
  `materialEnergy_eq_closed`, `c_mul_absOpacity_div_materialEnergy_prefactor`.
- Derivative and PDE equivalence: `hasDerivAt_materialEnergy_of_U`,
  `hasDerivAt_U_of_materialEnergy`, `satisfiesPhysicalPDEAt_of_closed`,
  `satisfiesClosedPDEAt_of_physical`, `satisfiesPhysicalPDEAt_iff_closed`,
  `totalEnergyBalance_of_physicalPDE`.
- Finite mass over `[0, R]`: `densityProfile_intervalIntegrable_of_lt_one`,
  `not_intervalIntegrable_densityProfile_of_one_le`, `densityProfile_intervalIntegrable_iff`.
- Erratum 1 (`eq:Uform` at `manuscript.tex:299` and `eq:ueq` at `manuscript.tex:760`):
  `literalEqUform_rhs_eq_closed_iff`, `erratum1_eq_Uform_counterexample`,
  `erratum1_eq_ueq_exponent_mismatch`.
-/

namespace Papers.arxiv_2411_14891

public section

/-! ### 1. Closed-Form Physical Substitutions -/

/-- For a physical `MaterialModel` and positive radiation proxy `U > 0`, the recovered material
temperature `tempOfEnergy U = (U / a)^(1/4)` is positive. -/
theorem tempOfEnergy_pos {m : MaterialModel} (hm : m.IsPhysical) {U : ℝ} (hU : 0 < U) :
    0 < m.tempOfEnergy U := by
  rw [MaterialModel.tempOfEnergy_def]
  exact Real.rpow_pos_of_pos (div_pos hU hm.a_pos) _

/-- Eliminating temperature via `U = a T^4`: `(m.tempOfEnergy U)^4 = U / a`. -/
theorem tempOfEnergy_pow_four {m : MaterialModel} (hm : m.IsPhysical) {U : ℝ} (hU : 0 < U) :
    (m.tempOfEnergy U) ^ (4 : ℕ) = U / m.a := by
  have hUa : 0 ≤ U / m.a := (div_pos hU hm.a_pos).le
  rw [MaterialModel.tempOfEnergy_def, ← Real.rpow_natCast, ← Real.rpow_mul hUa]
  norm_num

/-- Arbitrary real power of the recovered temperature:
`(m.tempOfEnergy U)^r = (U / a)^(r / 4)`. -/
theorem tempOfEnergy_rpow {m : MaterialModel} (hm : m.IsPhysical) {U : ℝ} (hU : 0 < U)
    (r : ℝ) : (m.tempOfEnergy U) ^ r = (U / m.a) ^ (r / 4) := by
  have hUa : 0 ≤ U / m.a := (div_pos hU hm.a_pos).le
  rw [MaterialModel.tempOfEnergy_def, ← Real.rpow_mul hUa, one_div, inv_mul_eq_div]

private lemma densityProfile_rpow {m : MaterialModel} (hm : m.IsPhysical) {x : ℝ} (hx : 0 < x)
    (omega p : ℝ) :
    (m.densityProfile omega x) ^ p = m.rho0 ^ p * x ^ (-(omega * p)) := by
  rw [MaterialModel.densityProfile_def, Real.mul_rpow hm.rho0_pos.le (Real.rpow_pos_of_pos hx _).le,
    ← Real.rpow_mul hx.le, neg_mul]

/-- Closed-form total opacity `k_t(T(U), \rho(x))` in terms of `(x, U)` (Eqs. `(6)`, `(9)`). -/
theorem totalOpacity_eq_closed {m : MaterialModel} (hm : m.IsPhysical) (omega : ℝ) {x U : ℝ}
    (hx : 0 < x) (hU : 0 < U) :
    m.totalOpacity (m.tempOfEnergy U) (m.densityProfile omega x) =
      (1 / m.G) * m.a ^ (m.alpha / 4) * m.rho0 ^ (1 + m.lam) *
        x ^ (-(omega * (1 + m.lam))) * U ^ (-(m.alpha / 4)) := by
  rw [MaterialModel.totalOpacity_def, tempOfEnergy_rpow hm hU,
    densityProfile_rpow hm hx omega (1 + m.lam),
    Real.div_rpow hU.le hm.a_pos.le, neg_div, Real.rpow_neg hU.le,
    Real.rpow_neg hm.a_pos.le, div_inv_eq_mul]
  ring

/-- Closed-form radiation diffusion coefficient `D = c / (3 k_t)` in terms of `K`, `x`, and `U`
(Eqs. `(4)`, `(6)`, `(9)`, `(14)`). -/
theorem diffusionCoeff_eq_closed {m : MaterialModel} (hm : m.IsPhysical) (omega : ℝ) {x U : ℝ}
    (hx : 0 < x) (hU : 0 < U) :
    m.diffusionCoeff (m.tempOfEnergy U) (m.densityProfile omega x) =
      m.diffCoeffK * x ^ (omega * (1 + m.lam)) * U ^ (m.alpha / 4) := by
  rw [MaterialModel.diffusionCoeff_def, totalOpacity_eq_closed hm omega hx hU,
    MaterialModel.diffCoeffK_def]
  have ha : m.a ^ (m.alpha / 4) ≠ 0 := (Real.rpow_pos_of_pos hm.a_pos _).ne'
  have hrho : m.rho0 ^ (1 + m.lam) ≠ 0 := (Real.rpow_pos_of_pos hm.rho0_pos _).ne'
  have hxpow : x ^ (omega * (1 + m.lam)) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hUpow : U ^ (m.alpha / 4) ≠ 0 := (Real.rpow_pos_of_pos hU _).ne'
  rw [Real.rpow_neg hx.le, Real.rpow_neg hU.le, Real.rpow_neg hm.rho0_pos.le,
    Real.rpow_neg hm.a_pos.le]
  field_simp [hm.G_pos.ne', ha, hrho, hxpow, hUpow]

/-- Closed-form radiative absorption rate `c * k_a` in terms of `M`, `x`, and `U`
(Eqs. `(6)`, `(10)`, `(15)`). -/
theorem c_mul_absOpacity_eq_closed {m : MaterialModel} (hm : m.IsPhysical) (omega : ℝ)
    {x U : ℝ} (hx : 0 < x) (hU : 0 < U) :
    m.c * m.absOpacity (m.tempOfEnergy U) (m.densityProfile omega x) =
      m.absCoeffM * x ^ (-(omega * (1 + m.lam'))) * U ^ (-(m.alpha' / 4)) := by
  rw [MaterialModel.absOpacity_def, tempOfEnergy_rpow hm hU,
    densityProfile_rpow hm hx omega (1 + m.lam'),
    Real.div_rpow hU.le hm.a_pos.le, neg_div, Real.rpow_neg hU.le,
    Real.rpow_neg hm.a_pos.le, div_inv_eq_mul, MaterialModel.absCoeffM_def]
  ring

/-- Closed-form material energy density `u(T(U), \rho(x))` in terms of `x` and `U`
(Eqs. `(6)`, `(11)`). -/
theorem materialEnergy_eq_closed {m : MaterialModel} (hm : m.IsPhysical) (omega : ℝ) {x U : ℝ}
    (hx : 0 < x) (hU : 0 < U) :
    m.materialEnergy (m.tempOfEnergy U) (m.densityProfile omega x) =
      m.Fmat * m.a ^ (-(m.beta / 4)) * m.rho0 ^ (1 - m.mu) *
        x ^ (-(omega * (1 - m.mu))) * U ^ (m.beta / 4) := by
  rw [MaterialModel.materialEnergy_def, tempOfEnergy_rpow hm hU,
    densityProfile_rpow hm hx omega (1 - m.mu), Real.div_rpow hU.le hm.a_pos.le,
    div_eq_mul_inv, ← Real.rpow_neg hm.a_pos.le]
  ring

private lemma materialEnergy_prefactor_pos {m : MaterialModel} (hm : m.IsPhysical)
    (hbeta : 0 < m.beta) {x U : ℝ} (hx : 0 < x) (hU : 0 < U) (omega : ℝ) :
    0 < (m.beta / 4) * m.Fmat * m.a ^ (-(m.beta / 4)) * m.rho0 ^ (1 - m.mu) *
      x ^ (-(omega * (1 - m.mu))) * U ^ (m.beta / 4 - 1) := by
  exact mul_pos
    (mul_pos
      (mul_pos
        (mul_pos (mul_pos (div_pos hbeta (by norm_num)) hm.Fmat_pos)
          (Real.rpow_pos_of_pos hm.a_pos _))
        (Real.rpow_pos_of_pos hm.rho0_pos _))
      (Real.rpow_pos_of_pos hx _))
    (Real.rpow_pos_of_pos hU _)

private lemma materialEnergy_prefactor_mul_matCoeffP {m : MaterialModel} (hm : m.IsPhysical)
    (hbeta : 0 < m.beta) (omega : ℝ) {x U : ℝ} (hx : 0 < x) (hU : 0 < U) :
    ((m.beta / 4) * m.Fmat * m.a ^ (-(m.beta / 4)) * m.rho0 ^ (1 - m.mu) *
        x ^ (-(omega * (1 - m.mu))) * U ^ (m.beta / 4 - 1)) *
      (m.matCoeffP * x ^ (-(omega * (m.lam' + m.mu))) *
        U ^ (1 - (m.alpha' + m.beta) / 4)) =
      m.c * m.absOpacity (m.tempOfEnergy U) (m.densityProfile omega x) := by
  rw [c_mul_absOpacity_eq_closed hm omega hx hU, MaterialModel.matCoeffP_def,
    MaterialModel.absCoeffM_def]
  have ha : m.a ^ (-(m.beta / 4)) * m.a ^ ((m.alpha' + m.beta) / 4) = m.a ^ (m.alpha' / 4) := by
    rw [← Real.rpow_add hm.a_pos]
    congr 1
    ring
  have hrho : m.rho0 ^ (1 - m.mu) * m.rho0 ^ (m.lam' + m.mu) = m.rho0 ^ (1 + m.lam') := by
    rw [← Real.rpow_add hm.rho0_pos]
    congr 1
    ring
  have hxpow :
      x ^ (-(omega * (1 - m.mu))) * x ^ (-(omega * (m.lam' + m.mu))) =
        x ^ (-(omega * (1 + m.lam'))) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hUpow :
      U ^ (m.beta / 4 - 1) * U ^ (1 - (m.alpha' + m.beta) / 4) = U ^ (-(m.alpha' / 4)) := by
    rw [← Real.rpow_add hU]
    congr 1
    ring
  calc
    ((m.beta / 4) * m.Fmat * m.a ^ (-(m.beta / 4)) * m.rho0 ^ (1 - m.mu) *
        x ^ (-(omega * (1 - m.mu))) * U ^ (m.beta / 4 - 1)) *
      (4 * m.c * m.a ^ ((m.alpha' + m.beta) / 4) * m.rho0 ^ (m.lam' + m.mu) /
        (m.beta * m.G' * m.Fmat) * x ^ (-(omega * (m.lam' + m.mu))) *
        U ^ (1 - (m.alpha' + m.beta) / 4))
      = (m.beta * m.Fmat / (m.beta * m.G' * m.Fmat) * m.c) *
          (m.a ^ (-(m.beta / 4)) * m.a ^ ((m.alpha' + m.beta) / 4)) *
          (m.rho0 ^ (1 - m.mu) * m.rho0 ^ (m.lam' + m.mu)) *
          (x ^ (-(omega * (1 - m.mu))) * x ^ (-(omega * (m.lam' + m.mu)))) *
          (U ^ (m.beta / 4 - 1) * U ^ (1 - (m.alpha' + m.beta) / 4)) := by ring
    _ = (m.c / m.G') * m.a ^ (m.alpha' / 4) * m.rho0 ^ (1 + m.lam') *
          x ^ (-(omega * (1 + m.lam'))) * U ^ (-(m.alpha' / 4)) := by
        rw [ha, hrho, hxpow, hUpow]
        have h1 : m.beta * m.Fmat / (m.beta * m.G' * m.Fmat) * m.c = m.c / m.G' := by
          field_simp [hbeta.ne', hm.Fmat_pos.ne', hm.G'_pos.ne']
        rw [h1]
    _ = m.c / m.G' * m.rho0 ^ (1 + m.lam') * m.a ^ (m.alpha' / 4) *
          x ^ (-(omega * (1 + m.lam'))) * U ^ (-(m.alpha' / 4)) := by ring

/-- Ratio identity producing `matCoeffP` and the repaired exponent `1 - (\alpha' + \beta)/4` in
Eqs. `(13)` and `(16)`: dividing `c * k_a` by the chain-rule prefactor of `\partial u / \partial t`
yields `P * x^(-\omega(\lambda' + \mu)) * U^(1 - (\alpha' + \beta)/4)`. -/
theorem c_mul_absOpacity_div_materialEnergy_prefactor {m : MaterialModel} (hm : m.IsPhysical)
    (hbeta : 0 < m.beta) (omega : ℝ) {x U : ℝ} (hx : 0 < x) (hU : 0 < U) :
    m.c * m.absOpacity (m.tempOfEnergy U) (m.densityProfile omega x) /
        ((m.beta / 4) * m.Fmat * m.a ^ (-(m.beta / 4)) * m.rho0 ^ (1 - m.mu) *
          x ^ (-(omega * (1 - m.mu))) * U ^ (m.beta / 4 - 1)) =
      m.matCoeffP * x ^ (-(omega * (m.lam' + m.mu))) *
        U ^ (1 - (m.alpha' + m.beta) / 4) := by
  have hpre := (materialEnergy_prefactor_pos hm hbeta hx hU omega).ne'
  rw [div_eq_iff hpre, ← materialEnergy_prefactor_mul_matCoeffP hm hbeta omega hx hU]
  ring

/-! ### 2. Derivative Chain Rules and PDE Equivalence -/

/-- Forward time-derivative chain rule for `u(T(U(x, t)), \rho(x))` from `\partial U / \partial t`
at `(x, t)` with `0 < x` and `0 < U x t`. -/
theorem hasDerivAt_materialEnergy_of_U {m : MaterialModel} (hm : m.IsPhysical) (omega : ℝ)
    {U : ℝ → ℝ → ℝ} {Ut x t : ℝ} (hx : 0 < x) (hU : 0 < U x t)
    (hUt : HasDerivAt (fun s ↦ U x s) Ut t) :
    HasDerivAt
      (fun s ↦ m.materialEnergy (m.tempOfEnergy (U x s)) (m.densityProfile omega x))
      ((m.beta / 4) * m.Fmat * m.a ^ (-(m.beta / 4)) * m.rho0 ^ (1 - m.mu) *
        x ^ (-(omega * (1 - m.mu))) * (U x t) ^ (m.beta / 4 - 1) * Ut)
      t := by
  set C : ℝ :=
    m.Fmat * m.a ^ (-(m.beta / 4)) * m.rho0 ^ (1 - m.mu) * x ^ (-(omega * (1 - m.mu)))
  have hU_nhds : ∀ᶠ s in nhds t, 0 < U x s := hUt.continuousAt.eventually (lt_mem_nhds hU)
  have heq :
      (fun s ↦ m.materialEnergy (m.tempOfEnergy (U x s)) (m.densityProfile omega x)) =ᶠ[nhds t]
        (fun s ↦ C * (U x s) ^ (m.beta / 4)) := by
    filter_upwards [hU_nhds] with s hs
    exact materialEnergy_eq_closed hm omega hx hs
  have hpow :
      HasDerivAt (fun s ↦ C * (U x s) ^ (m.beta / 4))
        (C * (Ut * (m.beta / 4) * (U x t) ^ (m.beta / 4 - 1))) t :=
    (hUt.rpow_const (Or.inl hU.ne')).const_mul C
  refine (hpow.congr_of_eventuallyEq heq).congr_deriv ?_
  dsimp [C]
  ring

/-- Converse time-derivative chain rule recovering `\partial U / \partial t` from
`\partial u / \partial t` when `0 < m.beta`, `0 < x`, and `U x s > 0` near `t`. -/
theorem hasDerivAt_U_of_materialEnergy {m : MaterialModel} (hm : m.IsPhysical)
    (hbeta : 0 < m.beta) (omega : ℝ) {U : ℝ → ℝ → ℝ} {ut x t : ℝ} (hx : 0 < x)
    (hU_nhds : ∀ᶠ s in nhds t, 0 < U x s)
    (hut :
      HasDerivAt
        (fun s ↦ m.materialEnergy (m.tempOfEnergy (U x s)) (m.densityProfile omega x))
        ut t) :
    HasDerivAt (fun s ↦ U x s)
      (ut /
        ((m.beta / 4) * m.Fmat * m.a ^ (-(m.beta / 4)) * m.rho0 ^ (1 - m.mu) *
          x ^ (-(omega * (1 - m.mu))) * (U x t) ^ (m.beta / 4 - 1)))
      t := by
  set C : ℝ :=
    m.Fmat * m.a ^ (-(m.beta / 4)) * m.rho0 ^ (1 - m.mu) * x ^ (-(omega * (1 - m.mu)))
  have hC : 0 < C :=
    mul_pos
      (mul_pos (mul_pos hm.Fmat_pos (Real.rpow_pos_of_pos hm.a_pos _))
        (Real.rpow_pos_of_pos hm.rho0_pos _))
      (Real.rpow_pos_of_pos hx _)
  have hU_t : 0 < U x t := hU_nhds.self_of_nhds
  let uFun : ℝ → ℝ := fun s ↦
    m.materialEnergy (m.tempOfEnergy (U x s)) (m.densityProfile omega x)
  have hu_t : uFun t / C = (U x t) ^ (m.beta / 4) := by
    dsimp [uFun]
    rw [materialEnergy_eq_closed hm omega hx hU_t, mul_div_cancel_left₀ _ hC.ne']
  have hu_t_pos : 0 < uFun t / C := by
    rw [hu_t]
    exact Real.rpow_pos_of_pos hU_t _
  have heq : (fun s ↦ U x s) =ᶠ[nhds t] (fun s ↦ (uFun s / C) ^ (4 / m.beta)) := by
    filter_upwards [hU_nhds] with s hs
    have hus : uFun s / C = (U x s) ^ (m.beta / 4) := by
      dsimp [uFun]
      rw [materialEnergy_eq_closed hm omega hx hs, mul_div_cancel_left₀ _ hC.ne']
    rw [hus, ← Real.rpow_mul hs.le]
    have hexp : (m.beta / 4) * (4 / m.beta) = 1 := by field_simp [hbeta.ne']
    rw [hexp, Real.rpow_one]
  have hdiv : HasDerivAt (fun s ↦ uFun s / C) (ut / C) t := hut.div_const C
  have hpow :
      HasDerivAt (fun s ↦ (uFun s / C) ^ (4 / m.beta))
        ((ut / C) * (4 / m.beta) * (uFun t / C) ^ (4 / m.beta - 1)) t :=
    hdiv.rpow_const (Or.inl hu_t_pos.ne')
  refine (hpow.congr_of_eventuallyEq heq).congr_deriv ?_
  have hpow_t : (uFun t / C) ^ (4 / m.beta - 1) = ((U x t) ^ (m.beta / 4 - 1))⁻¹ := by
    rw [hu_t, ← Real.rpow_mul hU_t.le, ← Real.rpow_neg hU_t.le]
    congr 1
    field_simp [hbeta.ne']
    ring
  rw [hpow_t]
  have hUpow : (U x t) ^ (m.beta / 4 - 1) ≠ 0 := (Real.rpow_pos_of_pos hU_t _).ne'
  dsimp [C]
  field_simp [hbeta.ne', hC.ne', hUpow]

/-- Forward PDE equivalence (`SatisfiesClosedPDEAt → SatisfiesPhysicalPDEAt`): any pointwise
solution of the closed-form system (Eqs. `(12)` and repaired `(13)`) solves the physical
two-temperature diffusion system (Eqs. `(1)`–`(4)`). -/
theorem satisfiesPhysicalPDEAt_of_closed {m : MaterialModel} (hm : m.IsPhysical)
    (hbeta : 0 < m.beta) (omega : ℝ) {E U Ex : ℝ → ℝ → ℝ} {Et Fx_closed Ut x t : ℝ}
    (hx : 0 < x) (hUx_nhds : ∀ᶠ y in nhds x, 0 < U y t)
    (hclosed : SatisfiesClosedPDEAt m omega E U Ex Et Fx_closed Ut x t) :
    SatisfiesPhysicalPDEAt m omega E U Ex Et (-(m.diffCoeffK * Fx_closed))
      ((m.beta / 4) * m.Fmat * m.a ^ (-(m.beta / 4)) * m.rho0 ^ (1 - m.mu) *
        x ^ (-(omega * (1 - m.mu))) * (U x t) ^ (m.beta / 4 - 1) * Ut)
      x t := by
  rw [satisfiesClosedPDEAt_iff] at hclosed
  rcases hclosed with ⟨hEt, hEx, hFx, hUt, hE_eq, hU_eq⟩
  have hU : 0 < U x t := hUx_nhds.self_of_nhds
  have hflux_heq :
      (fun y ↦
        -(m.diffusionCoeff (m.tempOfEnergy (U y t)) (m.densityProfile omega y) * Ex y t)) =ᶠ[
          nhds x]
        (fun y ↦
          -(m.diffCoeffK * (y ^ (omega * (1 + m.lam)) * (U y t) ^ (m.alpha / 4) * Ex y t))) := by
    filter_upwards [lt_mem_nhds hx, hUx_nhds] with y hy hUy
    rw [diffusionCoeff_eq_closed hm omega hy hUy]
    ring
  have hflux_deriv :
      HasDerivAt
        (fun y ↦
          -(m.diffusionCoeff (m.tempOfEnergy (U y t)) (m.densityProfile omega y) * Ex y t))
        (-(m.diffCoeffK * Fx_closed)) x :=
    ((hFx.const_mul m.diffCoeffK).neg).congr_of_eventuallyEq hflux_heq
  have hu_deriv := hasDerivAt_materialEnergy_of_U hm omega hx hU hUt
  have hE_phys :
      Et + -(m.diffCoeffK * Fx_closed) =
        m.c * m.absOpacity (m.tempOfEnergy (U x t)) (m.densityProfile omega x) *
          (U x t - E x t) := by
    rw [c_mul_absOpacity_eq_closed hm omega hx hU]
    linarith
  have hu_phys :
      (m.beta / 4) * m.Fmat * m.a ^ (-(m.beta / 4)) * m.rho0 ^ (1 - m.mu) *
          x ^ (-(omega * (1 - m.mu))) * (U x t) ^ (m.beta / 4 - 1) * Ut =
        m.c * m.absOpacity (m.tempOfEnergy (U x t)) (m.densityProfile omega x) *
          (E x t - U x t) := by
    have hmul := materialEnergy_prefactor_mul_matCoeffP hm hbeta omega hx hU
    calc
      (m.beta / 4) * m.Fmat * m.a ^ (-(m.beta / 4)) * m.rho0 ^ (1 - m.mu) *
          x ^ (-(omega * (1 - m.mu))) * (U x t) ^ (m.beta / 4 - 1) * Ut
        = ((m.beta / 4) * m.Fmat * m.a ^ (-(m.beta / 4)) * m.rho0 ^ (1 - m.mu) *
            x ^ (-(omega * (1 - m.mu))) * (U x t) ^ (m.beta / 4 - 1) *
            (m.matCoeffP * x ^ (-(omega * (m.lam' + m.mu))) *
              (U x t) ^ (1 - (m.alpha' + m.beta) / 4))) * (E x t - U x t) := by
          rw [hU_eq]
          ring
      _ = m.c * m.absOpacity (m.tempOfEnergy (U x t)) (m.densityProfile omega x) *
            (E x t - U x t) := by rw [hmul]
  exact (satisfiesPhysicalPDEAt_iff ..).mpr ⟨hEt, hEx, hflux_deriv, hu_deriv, hE_phys, hu_phys⟩

/-- Converse PDE equivalence (`SatisfiesPhysicalPDEAt → SatisfiesClosedPDEAt`): assuming
`0 < m.beta`, `0 < x`, and positivity of `U` in space-time neighborhoods of `(x, t)`, any pointwise
solution of the physical system (Eqs. `(1)`–`(4)`) satisfies the closed-form system (Eqs. `(12)` and
repaired `(13)`). -/
theorem satisfiesClosedPDEAt_of_physical {m : MaterialModel} (hm : m.IsPhysical)
    (hbeta : 0 < m.beta) (omega : ℝ) {E U Ex : ℝ → ℝ → ℝ} {Et Fx ut x t : ℝ}
    (hx : 0 < x) (hUt_nhds : ∀ᶠ s in nhds t, 0 < U x s)
    (hUx_nhds : ∀ᶠ y in nhds x, 0 < U y t)
    (hpde : SatisfiesPhysicalPDEAt m omega E U Ex Et Fx ut x t) :
    SatisfiesClosedPDEAt m omega E U Ex Et (-(Fx / m.diffCoeffK))
      (ut /
        ((m.beta / 4) * m.Fmat * m.a ^ (-(m.beta / 4)) * m.rho0 ^ (1 - m.mu) *
          x ^ (-(omega * (1 - m.mu))) * (U x t) ^ (m.beta / 4 - 1)))
      x t := by
  rw [satisfiesPhysicalPDEAt_iff] at hpde
  rcases hpde with ⟨hEt, hEx, hFx, hut, hE_eq, hu_eq⟩
  have hU : 0 < U x t := hUx_nhds.self_of_nhds
  have hK : m.diffCoeffK ≠ 0 := (MaterialModel.diffCoeffK_pos hm).ne'
  have hflux_heq :
      (fun y ↦ y ^ (omega * (1 + m.lam)) * (U y t) ^ (m.alpha / 4) * Ex y t) =ᶠ[nhds x]
        (fun y ↦
          -(m.diffusionCoeff (m.tempOfEnergy (U y t)) (m.densityProfile omega y) * Ex y t) /
            (-m.diffCoeffK)) := by
    filter_upwards [lt_mem_nhds hx, hUx_nhds] with y hy hUy
    rw [diffusionCoeff_eq_closed hm omega hy hUy]
    field_simp [hK]
  have hflux_deriv :
      HasDerivAt (fun y ↦ y ^ (omega * (1 + m.lam)) * (U y t) ^ (m.alpha / 4) * Ex y t)
        (-(Fx / m.diffCoeffK)) x := by
    have h1 := (hFx.div_const (-m.diffCoeffK)).congr_of_eventuallyEq hflux_heq
    refine h1.congr_deriv ?_
    ring
  have hUt_deriv := hasDerivAt_U_of_materialEnergy hm hbeta omega hx hUt_nhds hut
  have hE_closed :
      Et =
        m.diffCoeffK * (-(Fx / m.diffCoeffK)) +
          m.absCoeffM * x ^ (-(omega * (1 + m.lam'))) * (U x t) ^ (-(m.alpha' / 4)) *
            (U x t - E x t) := by
    rw [← c_mul_absOpacity_eq_closed hm omega hx hU]
    have hKx : m.diffCoeffK * -(Fx / m.diffCoeffK) = -Fx := by
      field_simp [hK]
    linarith
  have hU_closed :
      ut /
          ((m.beta / 4) * m.Fmat * m.a ^ (-(m.beta / 4)) * m.rho0 ^ (1 - m.mu) *
            x ^ (-(omega * (1 - m.mu))) * (U x t) ^ (m.beta / 4 - 1)) =
        m.matCoeffP * x ^ (-(omega * (m.lam' + m.mu))) *
          (U x t) ^ (1 - (m.alpha' + m.beta) / 4) * (E x t - U x t) := by
    rw [hu_eq, mul_div_right_comm,
      c_mul_absOpacity_div_materialEnergy_prefactor hm hbeta omega hx hU]
  exact (satisfiesClosedPDEAt_iff ..).mpr ⟨hEt, hEx, hflux_deriv, hUt_deriv, hE_closed, hU_closed⟩

/-- Bidirectional pointwise equivalence between the physical two-temperature diffusion system
(Eqs. `(1)`–`(4)`) and the repaired closed-form PDE system (Eqs. `(12)`–`(13)`). -/
theorem satisfiesPhysicalPDEAt_iff_closed {m : MaterialModel} (hm : m.IsPhysical)
    (hbeta : 0 < m.beta) (omega : ℝ) {E U Ex : ℝ → ℝ → ℝ} {Et Fx ut x t : ℝ}
    (hx : 0 < x) (hUt_nhds : ∀ᶠ s in nhds t, 0 < U x s)
    (hUx_nhds : ∀ᶠ y in nhds x, 0 < U y t) :
    SatisfiesPhysicalPDEAt m omega E U Ex Et Fx ut x t ↔
      SatisfiesClosedPDEAt m omega E U Ex Et (-(Fx / m.diffCoeffK))
        (ut /
          ((m.beta / 4) * m.Fmat * m.a ^ (-(m.beta / 4)) * m.rho0 ^ (1 - m.mu) *
            x ^ (-(omega * (1 - m.mu))) * (U x t) ^ (m.beta / 4 - 1)))
        x t := by
  refine ⟨satisfiesClosedPDEAt_of_physical hm hbeta omega hx hUt_nhds hUx_nhds, fun hclosed ↦ ?_⟩
  have hphys := satisfiesPhysicalPDEAt_of_closed hm hbeta omega hx hUx_nhds hclosed
  have hU : 0 < U x t := hUx_nhds.self_of_nhds
  have hK : m.diffCoeffK ≠ 0 := (MaterialModel.diffCoeffK_pos hm).ne'
  have hpre :
      (m.beta / 4) * m.Fmat * m.a ^ (-(m.beta / 4)) * m.rho0 ^ (1 - m.mu) *
          x ^ (-(omega * (1 - m.mu))) * (U x t) ^ (m.beta / 4 - 1) ≠ 0 :=
    (materialEnergy_prefactor_pos hm hbeta hx hU omega).ne'
  have hFx_id : -(m.diffCoeffK * -(Fx / m.diffCoeffK)) = Fx := by field_simp [hK]
  have hut_id :
      ((m.beta / 4) * m.Fmat * m.a ^ (-(m.beta / 4)) * m.rho0 ^ (1 - m.mu) *
          x ^ (-(omega * (1 - m.mu))) * (U x t) ^ (m.beta / 4 - 1)) *
        (ut /
          ((m.beta / 4) * m.Fmat * m.a ^ (-(m.beta / 4)) * m.rho0 ^ (1 - m.mu) *
            x ^ (-(omega * (1 - m.mu))) * (U x t) ^ (m.beta / 4 - 1))) = ut :=
    mul_div_cancel₀ ut hpre
  rwa [hFx_id, hut_id] at hphys

/-- Total energy conservation law `\partial E / \partial t + \partial u / \partial t +
\partial F / \partial x = 0` implied by Eqs. `(1)`–`(2)`. -/
theorem totalEnergyBalance_of_physicalPDE {m : MaterialModel} {omega : ℝ}
    {E U Ex : ℝ → ℝ → ℝ} {Et Fx ut x t : ℝ}
    (hpde : SatisfiesPhysicalPDEAt m omega E U Ex Et Fx ut x t) :
    Et + ut + Fx = 0 := by
  rw [satisfiesPhysicalPDEAt_iff] at hpde
  linarith

/-! ### 3. Finite-Mass Condition for the Spatial Density Profile -/

/-- When `\omega < 1`, the spatial density profile `\rho(x) = \rho_0 x^{-\omega}` is interval
integrable on `[0, R]` with finite total planar mass `\rho_0 R^{1 - \omega} / (1 - \omega)`
(`manuscript.tex:232-233`). -/
theorem densityProfile_intervalIntegrable_of_lt_one {m : MaterialModel}
    {omega R : ℝ} (homega : omega < 1) :
    IntervalIntegrable (m.densityProfile omega) MeasureTheory.volume 0 R ∧
      ∫ x in (0 : ℝ)..R, m.densityProfile omega x = m.rho0 * R ^ (1 - omega) / (1 - omega) := by
  have hexp : -1 < -omega := by linarith
  have h1 : IntervalIntegrable (fun x ↦ x ^ (-omega)) MeasureTheory.volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' hexp
  have hint : IntervalIntegrable (m.densityProfile omega) MeasureTheory.volume 0 R := by
    have hfun : m.densityProfile omega = fun x ↦ m.rho0 * x ^ (-omega) := by
      funext x
      rw [MaterialModel.densityProfile_def]
    rw [hfun]
    exact h1.const_mul m.rho0
  refine ⟨hint, ?_⟩
  simp_rw [MaterialModel.densityProfile_def]
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hexp)]
  have hpos : -omega + 1 ≠ 0 := by linarith
  rw [Real.zero_rpow hpos, sub_zero]
  have h1m : -omega + 1 = 1 - omega := by ring
  rw [h1m, mul_div_assoc']

/-- When `1 \le \omega`, the spatial density profile `\rho(x) = \rho_0 x^{-\omega}` is not
interval integrable on `[0, R]` for any `0 < R` (`manuscript.tex:232-233`). -/
theorem not_intervalIntegrable_densityProfile_of_one_le {m : MaterialModel} (hm : m.IsPhysical)
    {omega R : ℝ} (homega : 1 ≤ omega) (hR : 0 < R) :
    ¬ IntervalIntegrable (m.densityProfile omega) MeasureTheory.volume 0 R := by
  intro hint
  have h1 : IntervalIntegrable (fun x ↦ x ^ (-omega)) MeasureTheory.volume 0 R := by
    have hmul := hint.const_mul (m.rho0)⁻¹
    simpa only [MaterialModel.densityProfile_def,
      inv_mul_cancel_left₀ hm.rho0_pos.ne'] using hmul
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le,
    intervalIntegral.integrableOn_Ioo_rpow_iff hR] at h1
  linarith

/-- Exact finite-mass characterization on `[0, R]` (`0 < R`): `\rho(x) = \rho_0 x^{-\omega}` is
interval integrable on `[0, R]` if and only if `\omega < 1` (`manuscript.tex:232-233`). -/
theorem densityProfile_intervalIntegrable_iff {m : MaterialModel} (hm : m.IsPhysical)
    (omega : ℝ) {R : ℝ} (hR : 0 < R) :
    IntervalIntegrable (m.densityProfile omega) MeasureTheory.volume 0 R ↔ omega < 1 := by
  refine ⟨fun hint ↦ ?_, fun homega ↦ (densityProfile_intervalIntegrable_of_lt_one homega).1⟩
  by_contra hnot
  exact not_intervalIntegrable_densityProfile_of_one_le hm (not_lt.mp hnot) hR hint

/-! ### 4. Erratum 1: Disproof and Repair of Eq. `(13)` (`eq:Uform`) and Eq. `(43)` (`eq:ueq`) -/

/-- Exact discrepancy characterization for Erratum 1 (`eq:Uform`, `manuscript.tex:299`): for a
physical model with `0 < \beta`, `0 < x`, `0 < U(x, t)`, and non-equilibrium `E(x, t) \ne U(x, t)`,
the literal printed RHS of `SatisfiesLiteralEqUformAt` (exponent `-\alpha'/4`) matches the
repaired RHS of `SatisfiesClosedPDEAt` (exponent `1 - (\alpha' + \beta)/4`) if and only if
`\beta = 4` or `U(x, t) = 1`. -/
theorem literalEqUform_rhs_eq_closed_iff {m : MaterialModel} (hm : m.IsPhysical)
    (hbeta : 0 < m.beta) (omega : ℝ) {E U : ℝ → ℝ → ℝ} {x t : ℝ} (hx : 0 < x)
    (hU : 0 < U x t) (hEU : E x t ≠ U x t) :
    m.matCoeffP * x ^ (-(omega * (m.lam' + m.mu))) * (U x t) ^ (-(m.alpha' / 4)) *
        (E x t - U x t) =
      m.matCoeffP * x ^ (-(omega * (m.lam' + m.mu))) *
        (U x t) ^ (1 - (m.alpha' + m.beta) / 4) * (E x t - U x t) ↔
      m.beta = 4 ∨ U x t = 1 := by
  have hP : m.matCoeffP ≠ 0 := (MaterialModel.matCoeffP_pos hm hbeta).ne'
  have hxpow : x ^ (-(omega * (m.lam' + m.mu))) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hsub : E x t - U x t ≠ 0 := sub_ne_zero.mpr hEU
  have hcancel :
      m.matCoeffP * x ^ (-(omega * (m.lam' + m.mu))) * (U x t) ^ (-(m.alpha' / 4)) *
          (E x t - U x t) =
        m.matCoeffP * x ^ (-(omega * (m.lam' + m.mu))) *
          (U x t) ^ (1 - (m.alpha' + m.beta) / 4) * (E x t - U x t) ↔
        (U x t) ^ (-(m.alpha' / 4)) = (U x t) ^ (1 - (m.alpha' + m.beta) / 4) := by
    constructor
    · intro h
      have h1 :
          (m.matCoeffP * x ^ (-(omega * (m.lam' + m.mu))) * (E x t - U x t)) *
            (U x t) ^ (-(m.alpha' / 4)) =
          (m.matCoeffP * x ^ (-(omega * (m.lam' + m.mu))) * (E x t - U x t)) *
            (U x t) ^ (1 - (m.alpha' + m.beta) / 4) := by linarith
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hP hxpow) hsub) h1
    · intro h
      rw [h]
  rw [hcancel]
  by_cases hU1 : U x t = 1
  · simp [hU1]
  · rw [Real.rpow_right_inj hU hU1]
    constructor
    · intro h
      left
      linarith
    · rintro (h | h)
      · linarith
      · exact absurd h hU1

/-- Counterexample for Erratum 1 (`eq:Uform`, `manuscript.tex:299`): on the physical model
`samplePhysicalModel` (`\beta = 3 \ne 4`) at `(x, t) = (1, 1)` with `E(x, t) = 1 > 0` and
`U(x, t) = 2 > 0`, both the physical system `SatisfiesPhysicalPDEAt` and the repaired closed-form
system `SatisfiesClosedPDEAt` hold, while `SatisfiesLiteralEqUformAt` fails for every derivative
value `Ut'`. -/
theorem erratum1_eq_Uform_counterexample :
    ∃ (E U Ex : ℝ → ℝ → ℝ) (Et Fx Ut ut : ℝ),
      samplePhysicalModel.IsPhysical ∧
        0 < E 1 1 ∧ 0 < U 1 1 ∧ E 1 1 ≠ U 1 1 ∧
        SatisfiesPhysicalPDEAt samplePhysicalModel samplePhysicalModel.omega
          E U Ex Et Fx ut 1 1 ∧
        SatisfiesClosedPDEAt samplePhysicalModel samplePhysicalModel.omega
          E U Ex Et Fx Ut 1 1 ∧
        (∀ Ut', ¬ SatisfiesLiteralEqUformAt samplePhysicalModel samplePhysicalModel.omega
          E U Ut' 1 1) := by
  let m := samplePhysicalModel
  have hm : m.IsPhysical := samplePhysicalModel_isPhysical.1
  have hbeta : 0 < m.beta := by
    dsimp [m]
    rw [samplePhysicalModel_def]
    norm_num
  have hbeta4 : m.beta ≠ 4 := by
    dsimp [m]
    rw [samplePhysicalModel_def]
    norm_num
  let omega := m.omega
  let Et : ℝ := m.absCoeffM * (2 : ℝ) ^ (-(m.alpha' / 4)) * (2 - 1)
  let Ut : ℝ := m.matCoeffP * (2 : ℝ) ^ (1 - (m.alpha' + m.beta) / 4) * (1 - 2)
  let ut : ℝ :=
    (m.beta / 4) * m.Fmat * m.a ^ (-(m.beta / 4)) * m.rho0 ^ (1 - m.mu) *
      (1 : ℝ) ^ (-(omega * (1 - m.mu))) * (2 : ℝ) ^ (m.beta / 4 - 1) * Ut
  let E : ℝ → ℝ → ℝ := fun _ s ↦ 1 + Et * (s - 1)
  let U : ℝ → ℝ → ℝ := fun _ s ↦ 2 + Ut * (s - 1)
  let Ex : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hE11 : E 1 1 = 1 := by simp [E]
  have hU11 : U 1 1 = 2 := by simp [U]
  have hEt_deriv : HasDerivAt (fun s ↦ E 1 s) Et 1 := by
    have h1 := ((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul Et |>.const_add 1
    simpa [E] using h1
  have hEx_deriv : HasDerivAt (fun z ↦ E z 1) (Ex 1 1) 1 := by
    simpa [E, Ex] using hasDerivAt_const (1 : ℝ) (1 : ℝ)
  have hFx_deriv :
      HasDerivAt (fun y ↦ y ^ (omega * (1 + m.lam)) * (U y 1) ^ (m.alpha / 4) * Ex y 1)
        0 1 := by
    simpa [Ex] using hasDerivAt_const (1 : ℝ) (0 : ℝ)
  have hUt_deriv : HasDerivAt (fun s ↦ U 1 s) Ut 1 := by
    have h1 := ((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul Ut |>.const_add 2
    simpa [U] using h1
  have hE_eq :
      Et =
        m.diffCoeffK * 0 +
          m.absCoeffM * (1 : ℝ) ^ (-(omega * (1 + m.lam'))) * (U 1 1) ^ (-(m.alpha' / 4)) *
            (U 1 1 - E 1 1) := by
    rw [hE11, hU11, Real.one_rpow]
    dsimp [Et]
    ring
  have hU_eq :
      Ut =
        m.matCoeffP * (1 : ℝ) ^ (-(omega * (m.lam' + m.mu))) *
          (U 1 1) ^ (1 - (m.alpha' + m.beta) / 4) * (E 1 1 - U 1 1) := by
    rw [hE11, hU11, Real.one_rpow]
    dsimp [Ut]
    ring
  have hclosed : SatisfiesClosedPDEAt m omega E U Ex Et 0 Ut 1 1 :=
    (satisfiesClosedPDEAt_iff ..).mpr ⟨hEt_deriv, hEx_deriv, hFx_deriv, hUt_deriv, hE_eq, hU_eq⟩
  have hUx_nhds : ∀ᶠ y in nhds (1 : ℝ), 0 < U y 1 := by
    refine Filter.Eventually.of_forall fun _ ↦ ?_
    dsimp [U]
    norm_num
  have hphys_raw :=
    satisfiesPhysicalPDEAt_of_closed hm hbeta omega zero_lt_one hUx_nhds hclosed
  have hK0 : -(m.diffCoeffK * 0) = 0 := by ring
  have hut_eq :
      (m.beta / 4) * m.Fmat * m.a ^ (-(m.beta / 4)) * m.rho0 ^ (1 - m.mu) *
          (1 : ℝ) ^ (-(omega * (1 - m.mu))) * (U 1 1) ^ (m.beta / 4 - 1) * Ut = ut := by
    rw [hU11]
  rw [hK0, hut_eq] at hphys_raw
  refine ⟨E, U, Ex, Et, 0, Ut, ut, hm, ?_, ?_, ?_, hphys_raw, hclosed, ?_⟩
  · rw [hE11]
    norm_num
  · rw [hU11]
    norm_num
  · rw [hE11, hU11]
    norm_num
  · intro Ut' hlit
    rw [satisfiesLiteralEqUformAt_iff] at hlit
    have huniq : Ut' = Ut := hlit.1.unique hUt_deriv
    rw [huniq, hU_eq] at hlit
    have hiff :=
      (literalEqUform_rhs_eq_closed_iff hm hbeta omega zero_lt_one
        (by rw [hU11]; norm_num) (by rw [hE11, hU11]; norm_num)).mp hlit.2.symm
    rcases hiff with h4 | h1
    · exact hbeta4 h4
    · rw [hU11] at h1
      norm_num at h1

/-- Discrepancy factor for Erratum 1 at `manuscript.tex:760`: in the repaired
closed-form PDE, the ratio of `\partial U / \partial t` to `U^{-\alpha'/4}(E - U)` carries an
extra `U^{1 - \beta/4}` dependence unless `\beta = 4`. -/
theorem erratum1_eq_ueq_exponent_mismatch {m : MaterialModel}
    (omega : ℝ) {E U Ex : ℝ → ℝ → ℝ} {Et Fx Ut x t : ℝ} (hU : 0 < U x t) (hEU : E x t ≠ U x t)
    (hclosed : SatisfiesClosedPDEAt m omega E U Ex Et Fx Ut x t) :
    Ut / ((U x t) ^ (-(m.alpha' / 4)) * (E x t - U x t)) =
      m.matCoeffP * x ^ (-(omega * (m.lam' + m.mu))) * (U x t) ^ (1 - m.beta / 4) := by
  rw [satisfiesClosedPDEAt_iff] at hclosed
  have hU_eq := hclosed.2.2.2.2.2
  have hUpow : (U x t) ^ (-(m.alpha' / 4)) ≠ 0 := (Real.rpow_pos_of_pos hU _).ne'
  have hsub : E x t - U x t ≠ 0 := sub_ne_zero.mpr hEU
  have hsplit :
      (U x t) ^ (1 - (m.alpha' + m.beta) / 4) =
        (U x t) ^ (-(m.alpha' / 4)) * (U x t) ^ (1 - m.beta / 4) := by
    rw [← Real.rpow_add hU]
    congr 1
    ring
  rw [hU_eq, hsplit]
  field_simp [hUpow, hsub]

end

end Papers.arxiv_2411_14891
